"""Read-only unpruned `B1` cross-check across all 42 non-`W_adj` `D3` Grade-A cells.

Closes R2 finding N1: previously `src/v3_stage3_d3.py` executed `B2` (for M/W/Q) and
forward BFS (for W_adj) without recording `B1` results. This script runs unpruned
reverse search `B1` (`use_t1=False, use_t2=False, use_t4=False`) on all 42 non-`W_adj`
Grade-A cells and records exact per-cell verdicts, expansions, and `v3_verify` outcomes.

Output: `results/v3/d3_b1_crosscheck.json`.
"""

from __future__ import annotations

import json
import pathlib
import sys
from typing import Dict, List

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from v3_search import solve_v3_query  # noqa: E402
from v3_verify import verify_v3_certificate  # noqa: E402

RESULTS_V3 = ROOT / "results" / "v3"


def main() -> None:
    d3_certs = [
        json.loads(ln)
        for ln in (RESULTS_V3 / "d3_certificates.jsonl").read_text(encoding="utf-8").splitlines()
        if ln.strip()
    ]
    assert len(d3_certs) == 56

    rows: List[Dict[str, object]] = []
    disagreements = 0
    total_b1_exp = 0
    w_adj_skipped = 0

    for rec in d3_certs:
        reg = rec["regime"]
        if reg == "W_adj":
            w_adj_skipped += 1
            continue
        n = int(rec["nC"])
        edges = [tuple(e) for e in rec["edges"]]
        F = tuple(int(x) for x in rec["feedstock"])
        b2_verdict = str(rec["verdict"])

        res_b1 = solve_v3_query(
            n, edges, F, reg,
            mode="B1", use_t1=False, use_t2=False, use_t4=False,
            max_expansions=100_000, timeout_s=5.0,
        )
        ok_b1, err_b1 = verify_v3_certificate(n, edges, F, reg, res_b1.verdict, res_b1.cert_json)
        assert ok_b1, f"B1 verify failed on {rec['entry_id']} {F} {reg}: {err_b1}"
        agree = (res_b1.verdict == b2_verdict)
        if not agree:
            disagreements += 1
        total_b1_exp += int(res_b1.expansions)
        rows.append({
            "entry_id": rec["entry_id"],
            "feedstock": list(F),
            "regime": reg,
            "b2_archived_verdict": b2_verdict,
            "b1_verdict": res_b1.verdict,
            "b1_cert_type": res_b1.cert_type,
            "b1_verify_ok": ok_b1,
            "b1_expansions": int(res_b1.expansions),
            "agree": agree,
        })

    assert len(rows) == 42, len(rows)
    assert w_adj_skipped == 14, w_adj_skipped
    assert disagreements == 0, disagreements

    out = {
        "audit_name": "d3_grade_a_b1_crosscheck",
        "non_wadj_cells_checked": len(rows),
        "wadj_cells_forward_bfs_only": w_adj_skipped,
        "disagreements_b2_vs_b1": disagreements,
        "total_b1_expansions": total_b1_exp,
        "all_b1_certs_verified": all(bool(r["b1_verify_ok"]) for r in rows),
        "cells": rows,
    }
    out_path = RESULTS_V3 / "d3_b1_crosscheck.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"DONE d3_b1_crosscheck: {len(rows)}/42 agree, disagreements={disagreements}, total_b1_exp={total_b1_exp}")


if __name__ == "__main__":
    main()
