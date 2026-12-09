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
    # This is the grammar of the reviewed instance generator, including proof
    # bodies. Match the complete token stream; comments cannot supply a claim.
    statements = ["From SailStdpp Require Import Base.", "Require Import ebpf_xdp_types.",
                  "From Sailspan.production Require WholeImage LoopIteration.", "Import ListNotations."]
    for i, side in enumerate(("left", "right")):
        source = symbolic[side]
        require(source["model_sha256"] == lock["symbolic_ebpf_model_sha256"] and
                source["checker_sha256"] == (lock["elf_checker_sha256"] if i == 0 else None),
                f"side{i}: symbolic model and source proof versions differ")
        expected = {**source, "source": source["source"]["binding"]}
        strict.compare(sides[i]["binding"], expected, f"side{i} source binding")
        words = sides[i]["words"]
        code = b"".join(word.to_bytes(8, "little") for word in words)
        code_sha = inputs["left_xdp_sha256"] if side == "left" else inputs["right"]["sha256"]
        require(expected["source"]["isa"] == "ebpf" and hashlib.sha256(code).hexdigest() == code_sha,
                f"side{i} theorem image differs from complete machine bytes")
        image = "; ".join(f'Ox"{word:016x}"' for word in words)
        action = sides[i]["claim"]["action"]
        statements.extend([
            f"Lemma side{i} : WholeImage.finishes_unchanged [{image}] {len(words)}%nat {action}%Z.",
            "Proof. intros extra regs gprs mem tags output cs. destruct regs. vm_compute. reflexivity. Qed.",
            f"Print Assumptions side{i}.",
        ])
    for name, theorem in (("pair_trace", "same_complete_trace"),
                          ("pair_packet", "same_delivered_packet")):
        statements.extend([f"Definition {name} := WholeImage.{theorem} _ _ _ _ _ side0 side1.",
                           f"Print Assumptions {name}."])
    tokens = re.compile(r'"[^"]*"|[A-Za-z0-9_]+|:=|[^\s]')
    require(tokens.findall(kernel["instance_source"]) == tokens.findall(" ".join(statements)),
            "unexpected Rocq instance declaration or proof")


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
