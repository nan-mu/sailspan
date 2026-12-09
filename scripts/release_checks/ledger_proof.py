"""Rebuild the machine-bound source theorem separately from the symbolic report."""
import hashlib
import json

import check_release_matrix as strict
from release_matrix import digest, require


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
    require(candidate["rules"].get("production/WholeImage.v") ==
            "3a7996df0b115f113229946a1d324bd4b67f3769d86d6b3ac057d715ea0fff17",
            "unrecognized whole-image theorem definitions")
    sides = candidate["sides"]
    require(len(sides) == 2, "missing theorem side")
    statements = kernel["instance_source"].splitlines()
    for i, side in enumerate(("left", "right")):
        source = symbolic[side]
        expected = {**source, "source": source["source"]["binding"]}
        strict.compare(sides[i]["binding"], expected, f"side{i} source binding")
        words = sides[i]["words"]
        code = b"".join(word.to_bytes(8, "little") for word in words)
        code_sha = inputs["left_xdp_sha256"] if side == "left" else inputs["right"]["sha256"]
        require(expected["source"]["isa"] == "ebpf" and hashlib.sha256(code).hexdigest() == code_sha,
                f"side{i} theorem image differs from complete machine bytes")
        image = "; ".join(f'Ox"{word:016x}"' for word in words)
        action = sides[i]["claim"]["action"]
        require(f"Lemma side{i} : WholeImage.finishes_unchanged [{image}] {len(words)}%nat {action}%Z."
                in statements, f"missing side{i} first-terminal theorem for the bound bytes")
    for name, theorem in (("pair_trace", "same_complete_trace"),
                          ("pair_packet", "same_delivered_packet")):
        require(f"Definition {name} := WholeImage.{theorem} _ _ _ _ _ side0 side1." in statements,
                f"missing source composition for {name}")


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
    check_source_kind(receipt)
    check_image_theorems(candidate, receipt, symbolic, inputs)
    kernel = receipt["rocq"]
    require(kernel["checker_binary_sha256"] == digest(binary) and
            kernel["instance_sha256"] == hashlib.sha256(kernel["instance_source"].encode()).hexdigest(),
            "source instance or checker identity differs")
    instance = receipt["instantiation"]
    require(instance["manifest_sha256"] == digest(pair) and
            instance["observation"] == symbolic["observation"],
            "source theorem is for another manifest or observation")
    strict.compare(instance["sources"], [symbolic[s]["source"] for s in ("left", "right")],
                   "source instantiation")
    strict.compare(instance["contract"], symbolic["contract"], "source contract")
    strict.recheck(instance["contract_queries"], "source domain", solver_timeout,
                   {"contract satisfiability": "sat"})
    return {"candidate": candidate, "receipt": receipt}
