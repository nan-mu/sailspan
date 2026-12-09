"""Rebuild the machine-bound source theorem separately from the symbolic report."""
import hashlib
import json
from pathlib import Path
import re

import check_release_matrix as strict
from release_matrix import ROOT, digest, require


def check_source_kind(receipt):
    cert = receipt.get("certification")
    require(isinstance(cert, dict) and cert.get("kind") == "whole_program_rocq"
            and receipt["result"] == {"verdict": "equivalent", "obligations": []},
            "missing whole-program Rocq equivalence proof")


def check_image_theorems(candidate, receipt, symbolic, inputs):
    """The currently supported source rule checks complete unrelocated eBPF images.

    Each side reaches its first terminal action with the advertised event prefix
    and unchanged objects for every entry state and all surplus fuel. The two
    pair theorems compose these facts for the complete trace and packet.
    """
    cert = receipt["certification"]
    names = ["side0", "side1", "pair_trace", "pair_packet"]
    strict.compare(sorted(cert["theorems"]), sorted(names), "whole-program theorems")
    kernel = receipt["rocq"]
    strict.compare(kernel["instance_assumptions"].splitlines(),
                   ["Closed under the global context"] * len(names), "instance assumptions")
    lock = strict.load(Path(__file__).with_name("whole_image_v1.json"))
    strict.compare({k: v for k, v in candidate.items() if k != "sides"},
                   lock["candidate"], "source proof dependencies")
    for path, sha in lock["adapter_sources"].items():
        require(digest(ROOT / path) == sha, f"unreviewed adapter source: {path}")
    sides = candidate["sides"]
    require(len(sides) == 2, "missing theorem side")
    metadata = lock["candidate"]
    environment = {Path(path).name: sha for path, sha in lock["adapter_sources"].items()
                   if path.startswith("model/upstream/")}
    dependencies = {"theories": metadata["rules"], "generated": metadata["generated"],
                    "upstream_ebpf": metadata["upstream_ebpf"], "sail_version": metadata["sail"],
                    "sail_commit": "3df54034910b31a1e00d948ee965b2e9603d68e0",
                    "stdlib_sources_sha256": metadata["stdlib"]["source_sha256"],
                    "environment_sources": environment,
                    "support_sources": (ROOT / "proof/production/support-sources.sha256").read_text().splitlines()}
    strict.compare(cert["dependencies"], dependencies, "certified dependencies")
    strict.compare(cert["input_contract"], symbolic["contract"], "certified domain")
    require(cert["schema"] == "sailspan.first-finish.v1" and
            cert["observation"] == symbolic["observation"], "unexpected theorem schema or observation")
    strict.compare(cert["paired_claims"], ["WholeImage.same_complete_trace",
                                           "WholeImage.same_delivered_packet"], "paired claims")
    require(len(cert["sides"]) == 2, "missing certified side")
    for i, side in enumerate(("left", "right")):
        source = symbolic[side]
        require(source["model_sha256"] == lock["symbolic_ebpf_model_sha256"] and
                source["checker_sha256"] == (lock["elf_checker_sha256"] if i == 0 else None),
                f"side{i}: symbolic model and source proof versions differ")
        expected = {**source, "source": source["source"]["binding"]}
        strict.compare(sides[i]["binding"], expected, f"side{i} source binding")
        words = sides[i]["words"]
        require(isinstance(words, list) and len(words) == 2
                and all(type(word) is int and 0 <= word < 2**64 for word in words),
                f"side{i}: invalid eBPF words")
        code = b"".join(word.to_bytes(8, "little") for word in words)
        code_sha = inputs["left_xdp_sha256"] if side == "left" else inputs["right"]["sha256"]
        require(expected["source"]["isa"] == "ebpf" and hashlib.sha256(code).hexdigest() == code_sha,
                f"side{i} theorem image differs from complete machine bytes")
        # Read the image and its base independently of the candidate. The
        # currently reviewed first-finish rule covers MOV32-immediate; EXIT.
        require(words[0] & 0xffffffff == 0xb4 and words[1] == 0x95,
                f"side{i}: unsupported complete-image rule")
        action = words[0] >> 32
        offset = inputs["left_xdp_file_offset"] if side == "left" else 0
        offsets = [offset, offset + 8]
        strict.compare(sides[i]["file_offsets"], offsets, f"side{i} ELF/image offsets")
        strict.compare(sides[i]["claim"], {"rule": "constant_return", "action": action},
                       f"side{i} machine action")
        strict.compare(cert["sides"][i],
                       {"predicate": "WholeImage.first_finish", "words": words, "file_offsets": offsets,
                        "entry_pc": 0, "first_terminal_step": 2, "silent_steps": 1, "action": action,
                        "binding": expected, "terminal_trace": [[1, 0, 0, action, 0, 0]],
                        "postcondition": "entry_objects_preserved"}, f"side{i} certified proposition")
    require(cert["sides"][0]["action"] == cert["sides"][1]["action"],
            "source theorems do not establish the same action")


def check_saved_proof(proof, symbolic, inputs):
    require(set(proof) == {"candidate", "receipt"}, "incomplete source proof")
    candidate, receipt = proof["candidate"], proof["receipt"]
    check_source_kind(receipt)
    check_image_theorems(candidate, receipt, symbolic, inputs)
    components = [{key: side[key] for key in ("claim", "preconditions")} for side in candidate["sides"]]
    strict.compare(receipt["checked_components"], components, "source component instances")
    kernel = receipt["rocq"]
    summary = json.dumps(candidate, separators=(",", ":"), sort_keys=True).encode()
    require(receipt["summary_sha256"] == hashlib.sha256(summary).hexdigest() and
            kernel["instance_sha256"] == hashlib.sha256(kernel["instance_source"].encode()).hexdigest()
            and re.fullmatch("[0-9a-f]{64}", kernel["checker_binary_sha256"]),
            "invalid recorded source instance or checker identity")
    instance = receipt["instantiation"]
    require(instance["manifest_sha256"] == inputs["manifest_sha256"] and
            instance["observation"] == symbolic["observation"] == inputs["required_observation"],
            "source theorem is for another manifest or observation")
    strict.compare(instance["sources"], [symbolic[s]["source"] for s in ("left", "right")],
                   "source instantiation")
    strict.compare(instance["contract"], symbolic["contract"], "source contract")
    queries = [q for q in symbolic["result"]["queries"] if q["purpose"] == "contract satisfiability"]
    require(len(queries) == 1 and queries[0]["result"] == "sat", "missing symbolic domain query")
    strict.compare(instance["contract_queries"], queries, "source domain query")


def source_proof(binary, pair, symbolic, inputs, support, generated, timeout, solver_timeout):
    """Only trust the caller's binary and the sources that its checker authenticates."""
    require(support is not None and generated is not None,
            "source check needs --support and --generated")
    args = [binary, "summarize", pair]
    candidate = json.loads(strict.run_command(args, timeout, f"{pair.stem} summarize"),
                           object_pairs_hook=strict.unique_object)
    candidate_path = pair.with_suffix(".candidate.json")
    candidate_path.write_text(json.dumps(candidate))
    args = [binary, "verify", pair, "--check-summary", candidate_path, support, generated]
    receipt = json.loads(strict.run_command(args, timeout, f"{pair.stem} source check"),
                         object_pairs_hook=strict.unique_object)
    proof = {"candidate": candidate, "receipt": receipt}
    check_saved_proof(proof, symbolic, inputs)
    require(receipt["rocq"]["checker_binary_sha256"] == digest(binary),
            "source checker identity differs")
    strict.recheck(receipt["instantiation"]["contract_queries"], "source domain", solver_timeout,
                   {"contract satisfiability": "sat"})
    return proof
