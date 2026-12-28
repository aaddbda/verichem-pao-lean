#!/usr/bin/env python3
"""Separate evaluation script for the isolated 60-query blind holdout (`D2_holdout`).

Never generates or modifies queries. Loads `data/v3/d2_holdout_60.jsonl`, verifies its
sealed SHA-256 against `data/v3/d2_holdout_manifest.json`, runs frozen `B1` vs `B2`
single-threaded in interleaved order, independently verifies 60/60 `B2` certificates,
and writes:
  - results/v3/d2_holdout_per_query.csv
  - results/v3/d2_holdout_certificates.jsonl
  - results/v3/d2_holdout_summary.json
"""

from __future__ import annotations

import csv
import hashlib
import json
import pathlib
import sys
import time
from typing import Dict, List

import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from v3_rules import RULES_VERSION  # noqa: E402
from v3_search import solve_v3_query, verify_v3_certificate  # noqa: E402

DATA_V3 = ROOT / "data" / "v3"
RESULTS_V3 = ROOT / "results" / "v3"
MAX_EXPANSIONS = 100_000
TIMEOUT_S = 5.0
BOOTSTRAP_RESAMPLES = 2_000
SEED = 20261228

CONFIGS = [
    ("B1", {"mode": "B1", "use_t1": False, "use_t2": False, "use_t4": False}),
    ("B2", {"mode": "B2", "use_t1": True, "use_t2": True, "use_t4": True}),
]


def _strat_boot(rows_a: List[dict], rows_b: List[dict], key: str) -> Dict[str, float]:
    rng = np.random.default_rng(SEED)
    by_st: Dict[tuple, List[int]] = {}
    for i, r in enumerate(rows_a):
        by_st.setdefault((r["regime"], r["truth"]), []).append(i)
    a = np.array([float(r[key]) for r in rows_a], dtype=np.float64)
    b = np.array([float(r[key]) for r in rows_b], dtype=np.float64)
    sa, sb = float(np.sum(a)), float(np.sum(b))
    pt = 1.0 - sb / sa if sa > 0 else 0.0
    boots = np.empty(BOOTSTRAP_RESAMPLES, dtype=np.float64)
    for k in range(BOOTSTRAP_RESAMPLES):
        idxs: List[int] = []
        for s_idxs in by_st.values():
            idxs.extend(int(x) for x in rng.choice(s_idxs, size=len(s_idxs), replace=True))
        sa_b, sb_b = float(np.sum(a[idxs])), float(np.sum(b[idxs]))
        boots[k] = 1.0 - sb_b / sa_b if sa_b > 0 else 0.0
    return {
        "sum_B1": round(sa, 6),
        "sum_B2": round(sb, 6),
        "point_reduction": round(pt, 6),
        "ci95_lo": round(float(np.percentile(boots, 2.5)), 6),
        "ci95_hi": round(float(np.percentile(boots, 97.5)), 6),
    }


def main() -> None:
    t0 = time.perf_counter()
    manifest = json.loads((DATA_V3 / "d2_holdout_manifest.json").read_text(encoding="utf-8"))
    jsonl_text = (DATA_V3 / "d2_holdout_60.jsonl").read_text(encoding="utf-8")
    actual_sha = hashlib.sha256(jsonl_text.encode("utf-8")).hexdigest()
    assert actual_sha == manifest["sha256"], "Holdout SHA-256 mismatch!"

    records = [json.loads(ln) for ln in jsonl_text.splitlines() if ln.strip()]
    assert len(records) == 60

    per_query: List[dict] = []
    by_cfg: Dict[str, List[dict]] = {"B1": [], "B2": []}
    b2_certs: List[dict] = []
    wrong_total = 0
    unknown_total = 0
    b2_verified_ok = 0

    for i, rec in enumerate(records):
        order = CONFIGS if i % 2 == 0 else list(reversed(CONFIGS))
        n = int(rec["nC"])
        edges = [tuple(e) for e in rec["edges"]]
        F = tuple(rec["feedstock"])
        reg = str(rec["regime"])
        for cname, spec in order:
            res = solve_v3_query(
                n, edges, F, reg,
                mode=str(spec["mode"]),
                use_t1=bool(spec["use_t1"]),
                use_t2=bool(spec["use_t2"]),
                use_t4=bool(spec["use_t4"]),
                max_expansions=MAX_EXPANSIONS,
                timeout_s=TIMEOUT_S,
            )
            is_def = res.verdict in ("YES", "NO")
            is_wrong = is_def and res.verdict != rec["truth"]
            if not is_def:
                unknown_total += 1
            if is_wrong:
                wrong_total += 1
            if cname == "B2":
                assert is_def, f"B2 incomplete on holdout {rec['query_id']}"
                ok_v, err_v = verify_v3_certificate(n, edges, F, reg, res.verdict, res.cert_json)
                assert ok_v, f"Independent verifier failed on holdout {rec['query_id']}: {err_v}"
                b2_verified_ok += 1
                b2_certs.append({
                    "query_id": rec["query_id"],
                    "regime": reg,
                    "truth": rec["truth"],
                    "verdict": res.verdict,
                    "cert_type": res.cert_type,
                    "verify_ok": ok_v,
                    "search_time_s": round(res.search_time_s, 6),
                    "trace_build_time_s": round(res.trace_build_time_s, 6),
                    "verify_time_s": round(res.verify_time_s, 6),
                    "total_time_s": round(res.elapsed_s, 6),
                    "cert": json.loads(res.cert_json),
                })
            row = {
                "query_id": rec["query_id"],
                "regime": reg,
                "truth": rec["truth"],
                "origin": rec["origin"],
                "r": rec["r"],
                "nC": n,
                "config": cname,
                "verdict": res.verdict,
                "completed": is_def,
                "wrong": is_wrong,
                "cert_type": res.cert_type,
                "cert_bytes": res.cert_bytes,
                "verify_ok": res.verify_ok,
                "expansions": res.expansions,
                "penalized_expansions": res.expansions if is_def else MAX_EXPANSIONS,
                "search_time_s": round(res.search_time_s, 6),
                "trace_build_time_s": round(res.trace_build_time_s, 6),
                "verify_time_s": round(res.verify_time_s, 6),
                "elapsed_s": round(res.elapsed_s, 6),
                "penalized_time_s": round(res.elapsed_s if is_def else TIMEOUT_S, 6),
            }
            per_query.append(row)
            by_cfg[cname].append(row)

    assert wrong_total == 0
    for cname in by_cfg:
        by_cfg[cname].sort(key=lambda r: r["query_id"])
    b2_certs.sort(key=lambda r: r["query_id"])

    RESULTS_V3.mkdir(parents=True, exist_ok=True)
    with (RESULTS_V3 / "d2_holdout_per_query.csv").open("w", newline="", encoding="utf-8") as fh:
        w = csv.DictWriter(fh, fieldnames=list(per_query[0].keys()))
        w.writeheader()
        w.writerows(per_query)

    (RESULTS_V3 / "d2_holdout_certificates.jsonl").write_text(
        "\n".join(json.dumps(c, separators=(",", ":")) for c in b2_certs) + "\n",
        encoding="utf-8",
    )

    b1_all, b2_all = by_cfg["B1"], by_cfg["B2"]
    summary = {
        "seed": SEED,
        "rules_version": RULES_VERSION,
        "manifest_sha256": actual_sha,
        "total_queries": len(records),
        "total_runs": len(records) * 2,
        "definitive_answers_total": len(records) * 2 - unknown_total,
        "unknown_answers_total": unknown_total,
        "wrong_definitive_answers_total": wrong_total,
        "b1_completed": sum(1 for r in b1_all if r["completed"]),
        "b2_completed": sum(1 for r in b2_all if r["completed"]),
        "b2_certificates_verified_ok": b2_verified_ok,
        "b2_vs_b1_all_expansions": _strat_boot(b1_all, b2_all, "penalized_expansions"),
        "b2_vs_b1_all_time_s": _strat_boot(b1_all, b2_all, "penalized_time_s"),
        "b2_vs_b1_wq_expansions": _strat_boot(
            [r for r in b1_all if r["regime"] in ("W", "Q")],
            [r for r in b2_all if r["regime"] in ("W", "Q")],
            "penalized_expansions",
        ),
        "b2_vs_b1_by_regime": {
            reg: {
                "expansions": _strat_boot(
                    [r for r in b1_all if r["regime"] == reg],
                    [r for r in b2_all if r["regime"] == reg],
                    "penalized_expansions",
                ),
                "time_s": _strat_boot(
                    [r for r in b1_all if r["regime"] == reg],
                    [r for r in b2_all if r["regime"] == reg],
                    "penalized_time_s",
                ),
            }
            for reg in ("M", "W", "Q")
        },
        "elapsed_s": round(time.perf_counter() - t0, 3),
    }
    (RESULTS_V3 / "d2_holdout_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "b1_completed": summary["b1_completed"],
        "b2_completed": summary["b2_completed"],
        "b2_verified_ok": b2_verified_ok,
        "wrong_total": wrong_total,
        "all_exp_red": summary["b2_vs_b1_all_expansions"],
        "wq_exp_red": summary["b2_vs_b1_wq_expansions"],
        "all_time_red": summary["b2_vs_b1_all_time_s"],
        "elapsed_s": summary["elapsed_s"],
    }, indent=2))


if __name__ == "__main__":
    main()
