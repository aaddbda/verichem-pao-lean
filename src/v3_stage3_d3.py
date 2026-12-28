"""V3 Stage 3 Step 3: D3 retrospective literature connectivity evaluation (R2 N3 rev. A).

Loads the frozen `data/v3/d3_literature_structures.csv` manifest (18 entries: A=12, B=5, C=1;
`historical_xml_only_grade_a_baseline = 7`):
  - Grade-A (12 entries: D3-A01..D3-A12; 14 feedstock pairs; 56 cell certs):
      * Parses `canonical_smiles` via RDKit -> (n, edges) and asserts exact SHA-16 match
        against `canonical_tree_sha16` recorded at curation.
      * Evaluates frozen v3.0-frozen solver (`B2` + `W_adj` forward BFS) across M, W, W_adj, Q.
      * For D3-A04 (D2H), also checks dual-source feedstock (8, 12); for D3-A07 (C30-BPAOL1),
        evaluates both (10, 10, 10) and (8, 10, 12).
      * Also computes excluding-D22h sensitivity directly from the 56 verified certs
        (11 skeletons, 13 pairs, 52 certs, 0 Q \\ W pairs).
  - Grade-B (5 entries: D3-B01..D3-B05): partial-constraint compatibility checks ONLY.
  - Grade-C (1 entry: D3-C01): mixture boundary note.

Outputs:
  - results/v3/d3_literature_eval.json
  - results/v3/d3_literature_eval_table.csv
  - results/v3/d3_certificates.jsonl
"""

from __future__ import annotations

import csv
import hashlib
import json
import pathlib
import sys
import time
from typing import Dict, List, Tuple

from rdkit import Chem

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from v3_rules import (  # noqa: E402
    RULES_VERSION,
    canonical_tree_code,
    decode_pure12_sequences,
    edges_to_adj,
    verify_trace_v3,
)
from v3_search import solve_forward_bfs, solve_v3_query, verify_v3_certificate  # noqa: E402

DATA_V3 = ROOT / "data" / "v3"
RESULTS_V3 = ROOT / "results" / "v3"


def smiles_to_tree(smiles: str) -> Tuple[int, List[Tuple[int, int]], str, str]:
    mol = Chem.MolFromSmiles(smiles)
    assert mol is not None, f"Failed to parse SMILES: {smiles}"
    n = mol.GetNumAtoms()
    edges: List[Tuple[int, int]] = []
    for b in mol.GetBonds():
        u, v = b.GetBeginAtomIdx(), b.GetEndAtomIdx()
        edges.append((max(u, v), min(u, v)))
    assert edges_to_adj(n, edges) is not None, f"Invalid alkane tree: {smiles}"
    code = canonical_tree_code(n, edges)
    sha16 = hashlib.sha256(code.encode("utf-8")).hexdigest()[:16]
    return n, edges, code, sha16


def eval_one(n: int, edges: List[Tuple[int, int]], F: Tuple[int, ...], regime: str) -> Tuple[Dict[str, object], Dict[str, object]]:
    if regime == "W_adj":
        res = solve_forward_bfs(n, edges, F, "W_adj", max_expansions=100_000, timeout_s=5.0)
    else:
        res = solve_v3_query(
            n, edges, F, regime,
            mode="B2", use_t1=True, use_t2=True, use_t4=True,
            max_expansions=100_000, timeout_s=5.0,
        )
    ok_v, err_v = verify_v3_certificate(n, edges, F, regime, res.verdict, res.cert_json)
    assert ok_v, f"D3 certificate verification failed ({F}, {regime}, {res.verdict}): {err_v}"
    summary = {
        "verdict": res.verdict,
        "cert_type": res.cert_type,
        "cert_bytes": res.cert_bytes,
        "verify_ok": ok_v,
        "expansions": res.expansions,
        "search_time_ms": round(res.search_time_s * 1000.0, 3),
        "trace_build_time_ms": round(res.trace_build_time_s * 1000.0, 3),
        "verify_time_ms": round(res.verify_time_s * 1000.0, 3),
        "elapsed_ms": round(res.elapsed_s * 1000.0, 3),
        "triggered_rules": list(res.triggered_rules),
    }
    cert_rec = {
        "feedstock": list(F),
        "regime": regime,
        "verdict": res.verdict,
        "cert_type": res.cert_type,
        "verify_ok": ok_v,
        "search_time_s": round(res.search_time_s, 6),
        "trace_build_time_s": round(res.trace_build_time_s, 6),
        "verify_time_s": round(res.verify_time_s, 6),
        "total_time_s": round(res.elapsed_s, 6),
        "cert": json.loads(res.cert_json),
    }
    return summary, cert_rec


def main() -> None:
    t0 = time.perf_counter()
    RESULTS_V3.mkdir(parents=True, exist_ok=True)
    rows = list(csv.DictReader((DATA_V3 / "d3_literature_structures.csv").open(encoding="utf-8")))

    grade_a_results: List[Dict[str, object]] = []
    grade_b_results: List[Dict[str, object]] = []
    grade_c_results: List[Dict[str, object]] = []
    table_rows: List[Dict[str, object]] = []
    d3_certs: List[Dict[str, object]] = []

    sha_matches = 0
    for row in rows:
        eid = row["entry_id"]
        grade = row["evidence_grade"]
        if grade == "A":
            n, edges, code, sha16 = smiles_to_tree(row["canonical_smiles"])
            expected_sha16 = row["canonical_tree_sha16"].strip()
            sha_ok = (sha16 == expected_sha16)
            assert sha_ok, f"SHA-16 mismatch on {eid}: got {sha16}, expected {expected_sha16}"
            sha_matches += 1

            # Determine feedstock multisets to evaluate
            fs_str = row["feedstock_multiset"].strip()
            if eid == "D3-A07":
                feedstocks_to_test: List[Tuple[int, ...]] = [(10, 10, 10), (8, 10, 12)]
            elif eid == "D3-A04":
                feedstocks_to_test = [(10, 10), (8, 12)]
            else:
                feedstocks_to_test = [tuple(int(x) for x in fs_str.split("-"))]

            reg_evals: Dict[str, Dict[str, object]] = {}
            for F in feedstocks_to_test:
                fkey = "-".join(str(x) for x in F)
                per_reg = {}
                for reg in ("M", "W", "W_adj", "Q"):
                    ev_sum, ev_cert = eval_one(n, edges, F, reg)
                    per_reg[reg] = ev_sum
                    d3_certs.append({"entry_id": eid, "nC": n, "edges": [list(e) for e in edges], **ev_cert})
                reg_evals[fkey] = per_reg
                table_rows.append({
                    "entry_id": eid,
                    "grade": "A",
                    "sample_name": row["sample_name"],
                    "feedstock_tested": fkey,
                    "nC": n,
                    "M": per_reg["M"]["verdict"],
                    "W": per_reg["W"]["verdict"],
                    "W_adj": per_reg["W_adj"]["verdict"],
                    "Q": per_reg["Q"]["verdict"],
                    "M_cert": per_reg["M"]["cert_type"],
                    "W_cert": per_reg["W"]["cert_type"],
                    "Q_cert": per_reg["Q"]["cert_type"],
                    "source_doi": row["source_doi"],
                })

            # Check T1 dual-source decoding explicitly across alphabet {4, 6, 8, 10, 12}
            t1_decoded_81012 = None
            t1_decoded_4681012 = None
            if eid == "D3-A04":
                t1_decoded_81012 = [list(s) for s in decode_pure12_sequences(n, edges, alphabet=(8, 10, 12))]
            if eid in ("D3-A04", "D3-A08", "D3-A09", "D3-A10", "D3-A11"):
                t1_decoded_4681012 = [list(s) for s in decode_pure12_sequences(n, edges, alphabet=(4, 6, 8, 10, 12))]

            grade_a_results.append({
                "entry_id": eid,
                "sample_name": row["sample_name"],
                "feedstock_chemistry": row["feedstock_chemistry"],
                "nC": n,
                "canonical_smiles": row["canonical_smiles"],
                "canonical_tree_sha16": sha16,
                "sha16_double_entry_match": sha_ok,
                "source_doi": row["source_doi"],
                "pmcid": row["pmcid"],
                "locator": row["locator"],
                "t1_decoded_sequences_8_10_12": t1_decoded_81012,
                "t1_decoded_sequences_4_6_8_10_12": t1_decoded_4681012,
                "evaluations": reg_evals,
                "notes": row["notes"],
            })

        elif grade == "B":
            # Partial constraint compatibility check ONLY (manual annotation)
            fs_raw = row["feedstock_multiset"].strip()
            L = int(row["monomer_len_L"])
            if "dimer_of_dimer" in row["feedstock_chemistry"]:
                r_expected = 4
                compat = {
                    "M": False,
                    "W": False,
                    "Q_t4_compatible": True,
                    "expected_q_ops": {"i_insert": 1, "d_dimer": 1, "t_trimer": 0, "n4": 1, "m44": 0},
                }
            elif "trisubstituted" in row["sample_name"].lower():
                r_expected = 2
                compat = {
                    "M": "incompatible_branch_rearrangement",
                    "W": "depends_on_exact_double_bond_position",
                    "Q": "no_quaternary_budget_at_r2",
                }
            else:
                r_expected = len(fs_raw.split("-"))
                compat = {
                    "M": True,
                    "W": True,
                    "Q": True,
                    "note": "Explicit Fig. 1 comb skeleton (r=5); excluded from Grade-A benchmark solely for scope (r<=4).",
                }
            grade_b_results.append({
                "entry_id": eid,
                "sample_name": row["sample_name"],
                "monomer_len_L": L,
                "r_expected": r_expected,
                "evaluation_scope": "partial_compatibility_only",
                "compatibility": compat,
                "source_doi": row["source_doi"],
                "pmcid": row["pmcid"],
            })
        else:
            grade_c_results.append({
                "entry_id": eid,
                "sample_name": row["sample_name"],
                "evaluation_scope": "mixture_boundary_only",
                "source_doi": row["source_doi"],
                "pmcid": row["pmcid"],
                "notes": row["notes"],
            })

    # Verify zero canonical-tree overlap between Grade-A D3 and D2 / D2_holdout
    d3_shas = {r["canonical_tree_sha16"] for r in grade_a_results}
    d2_shas = set()
    for fname in ("d2_blind_120.jsonl", "d2_holdout_60.jsonl"):
        for line in (DATA_V3 / fname).read_text(encoding="utf-8").splitlines():
            obj = json.loads(line)
            c = canonical_tree_code(obj["nC"], [tuple(e) for e in obj["edges"]])
            d2_shas.add(hashlib.sha256(c.encode("utf-8")).hexdigest()[:16])
    overlap_d2 = len(d3_shas & d2_shas)
    assert overlap_d2 == 0, f"Unexpected D3/D2 overlap: {d3_shas & d2_shas}"

    # Assert key chemical findings
    by_id = {r["entry_id"]: r for r in grade_a_results}
    assert by_id["D3-A01"]["evaluations"]["4-4"]["M"]["verdict"] == "YES"
    assert by_id["D3-A02"]["evaluations"]["6-6"]["M"]["verdict"] == "YES"
    assert by_id["D3-A03"]["evaluations"]["8-8"]["M"]["verdict"] == "YES"
    assert by_id["D3-A04"]["evaluations"]["10-10"]["M"]["verdict"] == "YES"
    assert by_id["D3-A04"]["evaluations"]["8-12"]["M"]["verdict"] == "YES"
    assert by_id["D3-A05"]["evaluations"]["8-8"]["M"]["verdict"] == "NO"
    assert by_id["D3-A05"]["evaluations"]["8-8"]["W"]["verdict"] == "YES"
    assert by_id["D3-A06"]["evaluations"]["6-6"]["M"]["verdict"] == "NO"
    for fkey in ("10-10-10", "8-10-12"):
        for reg in ("M", "W", "W_adj", "Q"):
            assert by_id["D3-A07"]["evaluations"][fkey][reg]["verdict"] == "NO"
    for eid, fkey in (("D3-A08", "6-6-6"), ("D3-A09", "8-8-8"), ("D3-A10", "6-6-6-6"), ("D3-A11", "8-8-8-8")):
        for reg in ("M", "W", "W_adj", "Q"):
            assert by_id[eid]["evaluations"][fkey][reg]["verdict"] == "YES", f"{eid} {reg} expected YES"
    assert by_id["D3-A12"]["evaluations"]["10-10-10-10"]["M"]["verdict"] == "NO"
    assert by_id["D3-A12"]["evaluations"]["10-10-10-10"]["W"]["verdict"] == "NO"
    assert by_id["D3-A12"]["evaluations"]["10-10-10-10"]["W_adj"]["verdict"] == "NO"
    assert by_id["D3-A12"]["evaluations"]["10-10-10-10"]["Q"]["verdict"] == "YES"

    # Write outputs
    cert_path = RESULTS_V3 / "d3_certificates.jsonl"
    cert_path.write_text(
        "\n".join(json.dumps(c, separators=(",", ":")) for c in d3_certs) + "\n",
        encoding="utf-8",
    )
    out_csv = RESULTS_V3 / "d3_literature_eval_table.csv"
    with out_csv.open("w", newline="", encoding="utf-8") as fh:
        w = csv.DictWriter(fh, fieldnames=list(table_rows[0].keys()))
        w.writeheader()
        w.writerows(table_rows)

    # Compute sensitivity excluding D3-A12 (D22h) directly from the 56 verified certificates
    def _tally_certs(certs_subset: List[Dict[str, object]]) -> Dict[str, object]:
        pairs = {(c["entry_id"], tuple(c["feedstock"])) for c in certs_subset}
        by_reg: Dict[str, Dict[str, int]] = {}
        for reg in ("M", "W", "W_adj", "Q"):
            sub = [c for c in certs_subset if c["regime"] == reg]
            by_reg[reg] = {
                "YES": sum(1 for c in sub if c["verdict"] == "YES"),
                "NO": sum(1 for c in sub if c["verdict"] == "NO"),
            }
        q_yes_w_no = sum(
            1 for eid_c, fs_c in pairs
            if any(c["entry_id"] == eid_c and tuple(c["feedstock"]) == fs_c and c["regime"] == "Q" and c["verdict"] == "YES" for c in certs_subset)
            and any(c["entry_id"] == eid_c and tuple(c["feedstock"]) == fs_c and c["regime"] == "W" and c["verdict"] == "NO" for c in certs_subset)
        )
        return {
            "grade_a_count": len({c["entry_id"] for c in certs_subset}),
            "pairs": len(pairs),
            "certificates_verified": len(certs_subset),
            "by_regime": by_reg,
            "total_yes_no": {
                "YES": sum(1 for c in certs_subset if c["verdict"] == "YES"),
                "NO": sum(1 for c in certs_subset if c["verdict"] == "NO"),
            },
            "q_yes_w_no_pairs": q_yes_w_no,
        }

    primary_tally = _tally_certs(d3_certs)
    excl_d22h_tally = _tally_certs([c for c in d3_certs if c["entry_id"] != "D3-A12"])
    assert excl_d22h_tally["grade_a_count"] == 11
    assert excl_d22h_tally["pairs"] == 13
    assert excl_d22h_tally["certificates_verified"] == 52
    assert excl_d22h_tally["by_regime"] == {
        "M": {"YES": 9, "NO": 4},
        "W": {"YES": 10, "NO": 3},
        "W_adj": {"YES": 10, "NO": 3},
        "Q": {"YES": 10, "NO": 3},
    }
    assert excl_d22h_tally["total_yes_no"] == {"YES": 39, "NO": 13}
    assert excl_d22h_tally["q_yes_w_no_pairs"] == 0

    excl_rev_tally = _tally_certs(
        [c for c in d3_certs if c["entry_id"] not in {"D3-A01", "D3-A04", "D3-A06"}]
    )
    assert excl_rev_tally["grade_a_count"] == 9
    assert excl_rev_tally["pairs"] == 10
    assert excl_rev_tally["certificates_verified"] == 40
    assert excl_rev_tally["total_yes_no"] == {"YES": 28, "NO": 12}
    assert excl_rev_tally["q_yes_w_no_pairs"] == 1

    excl_both_tally = _tally_certs(
        [c for c in d3_certs if c["entry_id"] not in {"D3-A01", "D3-A04", "D3-A06", "D3-A12"}]
    )
    assert excl_both_tally["grade_a_count"] == 8
    assert excl_both_tally["pairs"] == 9
    assert excl_both_tally["certificates_verified"] == 36
    assert excl_both_tally["by_regime"] == {
        "M": {"YES": 6, "NO": 3},
        "W": {"YES": 7, "NO": 2},
        "W_adj": {"YES": 7, "NO": 2},
        "Q": {"YES": 7, "NO": 2},
    }
    assert excl_both_tally["total_yes_no"] == {"YES": 27, "NO": 9}
    assert excl_both_tally["q_yes_w_no_pairs"] == 0

    summary = {
        "rules_version": RULES_VERSION,
        "historical_xml_only_grade_a_baseline": 7,
        "grade_a_count": len(grade_a_results),
        "grade_a_sha16_verified": sha_matches,
        "grade_a_overlap_with_d2_and_holdout": overlap_d2,
        "grade_a_cell_certificates_verified": len(d3_certs),
        "d3_certificates_file": "results/v3/d3_certificates.jsonl",
        "grade_b_count": len(grade_b_results),
        "grade_c_count": len(grade_c_results),
        "primary_tally": primary_tally,
        "sensitivity_excluding_d22h": excl_d22h_tally,
        "sensitivity_excluding_review_primary_a01_a04_a06": excl_rev_tally,
        "sensitivity_excluding_d22h_and_review_a01_a04_a06": excl_both_tally,
        "key_findings": {
            "hypothetical_L4_D3_A01_M": by_id["D3-A01"]["evaluations"]["4-4"]["M"]["verdict"],
            "experimental_L6_hexene_D3_A02_M": by_id["D3-A02"]["evaluations"]["6-6"]["M"]["verdict"],
            "experimental_L8_octene_D3_A03_M": by_id["D3-A03"]["evaluations"]["8-8"]["M"]["verdict"],
            "t1_dual_source_D3_A04_model_inferred": by_id["D3-A04"]["t1_decoded_sequences_8_10_12"],
            "t1_dual_source_H3H_Lge4": by_id["D3-A08"]["t1_decoded_sequences_4_6_8_10_12"],
            "t1_dual_source_O3H_Lge4": by_id["D3-A09"]["t1_decoded_sequences_4_6_8_10_12"],
            "t1_dual_source_H4H_Lge4": by_id["D3-A10"]["t1_decoded_sequences_4_6_8_10_12"],
            "linear_c16_projection_W_minus_M_D3_A05": {
                "M": by_id["D3-A05"]["evaluations"]["8-8"]["M"]["verdict"],
                "W": by_id["D3-A05"]["evaluations"]["8-8"]["W"]["verdict"],
                "W_adj": by_id["D3-A05"]["evaluations"]["8-8"]["W_adj"]["verdict"],
            },
            "hypothetical_6_6_negative_D3_A06": {
                "M": by_id["D3-A06"]["evaluations"]["6-6"]["M"]["verdict"],
                "W": by_id["D3-A06"]["evaluations"]["6-6"]["W"]["verdict"],
            },
            "cross_chemistry_negative_D3_A07_all_NO": True,
            "quaternary_Q_minus_W_D22h_D3_A12": {
                "M": by_id["D3-A12"]["evaluations"]["10-10-10-10"]["M"]["verdict"],
                "W": by_id["D3-A12"]["evaluations"]["10-10-10-10"]["W"]["verdict"],
                "W_adj": by_id["D3-A12"]["evaluations"]["10-10-10-10"]["W_adj"]["verdict"],
                "Q": by_id["D3-A12"]["evaluations"]["10-10-10-10"]["Q"]["verdict"],
            },
        },
        "grade_a": grade_a_results,
        "grade_b": grade_b_results,
        "grade_c": grade_c_results,
        "elapsed_s": round(time.perf_counter() - t0, 3),
    }
    (RESULTS_V3 / "d3_literature_eval.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"DONE D3: {sha_matches}/{len(grade_a_results)} Grade-A SHA-16 verified, {len(d3_certs)} certs, overlap={overlap_d2}, time={summary['elapsed_s']}s")


if __name__ == "__main__":
    main()
