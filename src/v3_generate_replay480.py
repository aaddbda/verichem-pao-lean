"""Generate lean_v3/V3Replay480.lean (80 valid V3PosCert + 400 negative RawGraphProposalV3)
and results/v3/replay480_audit.json from the exact V2 deterministic 480-case benchmark
(seed = 20261227, imported from src/audit_hallucinations.py).
"""

from __future__ import annotations

import collections
import json
import pathlib
import random
import re
import sys
import time
from typing import List, Tuple

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from audit_hallucinations import (  # noqa: E402
    generate_hallucination_cases,
    generate_valid_cases,
)
from verichem_mirror import OligoStep, RawProposal, SynthesisCert  # noqa: E402

SEED = 20261227

REGIME_MAP = {
    "metallocene12": ".M",
    "chainWalking": ".W",
    "quaternaryCoupling": ".Q",
}


def map_step_v3(step: OligoStep) -> Tuple[str, str]:
    """Return (V3Step_lean, UntrustedV3Step_lean)."""
    if step.kind == "insert12":
        expr = f".insert12 {step.arg}"
    elif step.kind == "insert21":
        expr = f".insert21 {step.arg}"
    elif step.kind == "chainWalk":
        expr = f".chainWalk {step.arg}"
    elif step.kind == "hydrogenate":
        expr = ".hydrogenate"
    elif step.kind == "vinylideneCouple":
        if step.frag_lean_expr and step.frag_lean_expr.startswith("dimerMacromonomer "):
            L = int(step.frag_lean_expr.split()[1])
            expr = f".coupleDimer {L} {L}"
        else:
            raise ValueError(f"Unsupported vinylideneCouple expr: {step.frag_lean_expr}")
    else:
        raise ValueError(f"Unsupported step kind: {step.kind}")
    return expr, expr


def fmt_nat_list(xs: List[int] | Tuple[int, ...]) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]"


def fmt_edge_list(es: List[Tuple[int, int]] | Tuple[Tuple[int, int], ...]) -> str:
    return "[" + ", ".join(f"({a}, {b})" for a, b in es) + "]"


def fmt_pos_cert(cid: str, cert: SynthesisCert, prop: RawProposal) -> str:
    reg = REGIME_MAP[cert.regime]
    mode = f".{cert.init_mode}"
    L0 = cert.monomer_len
    r = prop.claimed_monomers
    feedstock = [L0] * r
    steps_lean = ", ".join(map_step_v3(s)[0] for s in cert.steps)
    parents = fmt_nat_list(prop.graph.parent_order)
    n = prop.graph.num_atoms
    return (
        f"  {{ regime := {reg}, initMode := {mode}, initLen := {L0},\n"
        f"    feedstock := {fmt_nat_list(feedstock)},\n"
        f"    steps := [{steps_lean}],\n"
        f"    target := treeFromParents {parents},\n"
        f"    bij := List.range {n} }}"
    )


def fmt_neg_prop(prop: RawProposal) -> str:
    reg = REGIME_MAP[prop.regime]
    mode = f".{prop.init_mode}"
    L0 = prop.monomer_len
    r = prop.claimed_monomers
    feedstock = [L0] * r
    steps_lean = ", ".join(map_step_v3(s)[1] for s in prop.steps)
    n = prop.graph.num_atoms
    nH = prop.graph.claimed_hydrogens
    edges = fmt_edge_list(prop.graph.edges)
    return (
        f"  {{ graph := {{ numAtoms := {n}, edges := {edges}, claimedHydrogens := {nH} }},\n"
        f"    regime := {reg}, initMode := {mode}, initLen := {L0},\n"
        f"    feedstock := {fmt_nat_list(feedstock)},\n"
        f"    steps := [{steps_lean}] }}"
    )


def main() -> None:
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    valid_cases = generate_valid_cases(rng)
    neg_cases = generate_hallucination_cases(rng)
    assert len(valid_cases) == 80, f"expected 80 valid, got {len(valid_cases)}"
    assert len(neg_cases) == 400, f"expected 400 neg, got {len(neg_cases)}"

    # Group valid into 4 batches of 20
    valid_batches = [valid_cases[i : i + 20] for i in range(0, 80, 20)]

    # Group negative by H1..H8 class (50 each)
    neg_by_cls: dict[str, List[Tuple[str, str, RawProposal]]] = collections.defaultdict(list)
    for item in neg_cases:
        cls = item[1].split("_", 1)[0]  # H1..H8
        neg_by_cls[cls].append(item)
    expected_classes = [f"H{i}" for i in range(1, 9)]
    for cls in expected_classes:
        assert len(neg_by_cls[cls]) == 50, f"expected 50 for {cls}, got {len(neg_by_cls[cls])}"

    lines: List[str] = [
        "import Core",
        "import Polytope",
        "import Catalysis",
        "import SubPolytopes",
        "import V3Rules",
        "import V3CertsT3",
        "",
        "namespace VeriChemV3Replay480",
        "",
        "open VeriChemCore",
        "open VeriChemV3Rules",
        "open VeriChemV3Certs",
        "",
        "/-- Reconstruct a `CarbonTree` from its attachment parent order (vertex `i+1` attaches to `ps[i]`). -/",
        "def treeFromParents (ps : List Nat) : CarbonTree :=",
        "  ps.foldl (fun t p => .attach t p) .base",
        "",
    ]

    for b_idx, batch in enumerate(valid_batches, start=1):
        lines.append(f"def validBatch{b_idx} : List V3PosCert := [")
        entries = [fmt_pos_cert(cid, cert, prop) for cid, cert, prop in batch]
        lines.append(",\n".join(entries))
        lines.append("]")
        lines.append("")
        lines.append(f"theorem replay480_valid_batch_{b_idx} :")
        lines.append(f"    validBatch{b_idx}.all verifyPosCert = true := rfl")
        lines.append("")

    for cls in expected_classes:
        batch = neg_by_cls[cls]
        lines.append(f"def negBatch{cls} : List RawGraphProposalV3 := [")
        entries = [fmt_neg_prop(prop) for _, _, prop in batch]
        lines.append(",\n".join(entries))
        lines.append("]")
        lines.append("")
        if cls == "H3":
            lines.append("set_option maxRecDepth 16384 in")
            lines.append("set_option maxHeartbeats 1000000 in")
        lines.append(f"theorem replay480_neg_{cls} :")
        lines.append(f"    negBatch{cls}.all (fun p => !checkRawGraphProposalV3 p) = true := rfl")
        lines.append("")

    sum_expr = " + ".join(
        [f"validBatch{i}.length" for i in range(1, 5)]
        + [f"negBatch{cls}.length" for cls in expected_classes]
    )
    lines.append(f"theorem replay480_total_count : {sum_expr} = 480 := rfl")
    lines.append("")
    lines.append("end VeriChemV3Replay480")
    lines.append("")

    out_lean = ROOT / "lean_v3" / "V3Replay480.lean"
    lean_text = "\n".join(lines)
    # Hygiene check
    assert not re.search(
        r"\b(sorry|admit|native_decide|unsafe|implemented_by|axiom)\b", lean_text
    ), "forbidden token in generated V3Replay480.lean"
    out_lean.write_text(lean_text, encoding="utf-8")

    # Summary JSON (including deduplicated unique serialized counts)
    unique_valid = len({fmt_pos_cert(cid, cert, prop) for cid, cert, prop in valid_cases})
    unique_neg = len({fmt_neg_prop(prop) for _, _, prop in neg_cases})
    unique_neg_by_cls = {
        cls: len({fmt_neg_prop(prop) for _, _, prop in neg_by_cls[cls]})
        for cls in expected_classes
    }
    regime_counts_valid = collections.Counter(c.regime for _, c, _ in valid_cases)
    len_counts_valid = collections.Counter(c.monomer_len for _, c, _ in valid_cases)
    neg_counts = {cls: len(neg_by_cls[cls]) for cls in expected_classes}
    neg_full_labels = {
        cls: neg_by_cls[cls][0][1] for cls in expected_classes
    }
    audit = {
        "seed": SEED,
        "source_generator": "src/audit_hallucinations.py",
        "lean_file": "lean_v3/V3Replay480.lean",
        "valid_count": len(valid_cases),
        "valid_unique_serialized_count": unique_valid,
        "valid_verifier": "verifyPosCert (strict trace + explicit vertex bijection)",
        "valid_by_regime": dict(sorted(regime_counts_valid.items())),
        "valid_by_monomer_len": {str(k): v for k, v in sorted(len_counts_valid.items())},
        "valid_batches": 4,
        "negative_count": len(neg_cases),
        "negative_unique_serialized_count": unique_neg,
        "negative_verifier": "checkRawGraphProposalV3 (count-level candidate pre-screen, NOT strict bijection)",
        "negative_by_class": neg_counts,
        "negative_unique_by_class": unique_neg_by_cls,
        "negative_class_labels": neg_full_labels,
        "negative_batches": 8,
        "total_cases": len(valid_cases) + len(neg_cases),
        "total_unique_serialized_cases": unique_valid + unique_neg,
        "generation_time_s": round(time.perf_counter() - t0, 4),
    }
    out_json = ROOT / "results" / "v3" / "replay480_audit.json"
    out_json.parent.mkdir(parents=True, exist_ok=True)
    out_json.write_text(json.dumps(audit, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_lean.relative_to(ROOT)} ({len(lines)} lines) and {out_json.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
