"""V3 Stage 1 (G1) verification test suite for VeriChem-PAO.

Strictly validates all frozen Stage 1 invariants without modifying any V2 file.
"""

from __future__ import annotations

import csv
import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from v3_rules import (  # noqa: E402
    RULES_VERSION,
    canonical_tree_code,
    decode_pure12_sequences,
    enumerate_r2_cut_edge_t2,
    find_tree_isomorphism,
    make_y_tree,
    simulate_pure12_sequence,
    verify_tree_isomorphism,
)
from verichem_mirror import deg_counts, edge_deg_vec  # noqa: E402

DATA_V3 = ROOT / "data" / "v3"
RESULTS_V3 = ROOT / "results" / "v3"


def test_t1_360_sequences_and_edge_cases() -> None:
    audit = json.loads((RESULTS_V3 / "t1_sequence_audit.json").read_text(encoding="utf-8"))
    assert audit["rules_version"] == RULES_VERSION
    assert audit["total_ordered_sequences"] == 360
    assert audit["total_distinct_trees"] == 320
    assert audit["total_unique_source_trees"] == 280
    assert audit["total_dual_source_trees"] == 40
    assert audit["edge_cases"]["vl001_in_8_10_12"] == [[8, 12], [10, 10]]
    assert audit["edge_cases"]["vl001_in_nonclosed_8_12"] == [[8, 12]]
    assert audit["edge_cases"]["vl017_in_8_10_12"] == [[8, 12, 10], [10, 10, 10]]
    assert audit["edge_cases"]["min_len_fixed_point_4_6"] == [[4, 6]]
    assert audit["edge_cases"]["min_len_swap_4_8"] == [[4, 8], [6, 6]]
    assert audit["edge_cases"]["repeated_8_8_unrestricted"] == [[6, 10], [8, 8]]
    assert audit["edge_cases"]["repeated_8_8_in_8_10_12"] == [[8, 8]]

    with open(DATA_V3 / "t1_360_sequences.csv", encoding="utf-8") as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == 360
    assert all(r["decoder_exact_match"] == "True" for r in rows)


def test_y_tree_isocount_separation_and_d0_dimers() -> None:
    y_a = make_y_tree(1, 8, 10)
    y_b = make_y_tree(1, 7, 11)
    assert deg_counts(y_a) == deg_counts(y_b)
    assert edge_deg_vec(y_a) == edge_deg_vec(y_b)
    assert canonical_tree_code(20, y_a.edges) != canonical_tree_code(20, y_b.edges)
    assert find_tree_isomorphism(20, y_a.edges, y_b.edges) is None
    assert enumerate_r2_cut_edge_t2(20, y_a.edges, (10, 10), "M") is True
    assert enumerate_r2_cut_edge_t2(20, y_b.edges, (10, 10), "Q") is False

    audit = json.loads((RESULTS_V3 / "d0_dimer_audit.json").read_text(encoding="utf-8"))
    assert audit["d0_dimer_queries_total"] == 36
    assert audit["forward_vs_t2_symmetric_diff"] == 0
    assert audit["exhaustive_y_and_linear_checks"] >= 500

    # Verify every JSONL row agrees between forward and T2 cut-edge check
    lines = (DATA_V3 / "dimers_d0.jsonl").read_text(encoding="utf-8").splitlines()
    assert len(lines) == 36
    for ln in lines:
        r = json.loads(ln)
        assert r["answer_forward"] == r["answer_t2_cut_edge"]


def test_d0_migration_t4_and_fault_injection() -> None:
    mig = json.loads((RESULTS_V3 / "d0_migration_and_faults.json").read_text(encoding="utf-8"))
    assert mig["v2_library_migrated_ok"] == 248
    assert mig["v2_library_total"] == 248
    assert mig["t4_quaternary_checked_ok"] == 95
    counts = {(c["i"], c["d"], c["t"], c["q_n4"], c["m_m44"]): c["count"] for c in mig["t4_class_counts"]}
    assert counts == {
        (0, 1, 0, 1, 0): 32,
        (1, 1, 0, 1, 0): 36,
        (0, 2, 0, 2, 0): 8,
        (0, 0, 1, 2, 1): 19,
    }
    fc = mig["fault_injection_and_controls"]
    assert len(fc) == 6
    for item in fc:
        if item["expected"] == "REJECT":
            assert item["accepted"] is False and item["reason"] is not None
        else:
            assert item["accepted"] is True and item["reason"] is None


def test_d3_literature_curation_and_double_entry() -> None:
    audit = json.loads((RESULTS_V3 / "d3_curation_audit.json").read_text(encoding="utf-8"))
    assert audit["grade_a_count"] >= 6
    assert audit["grade_a_double_entry_verified"] == audit["grade_a_count"]
    assert len(audit["grade_a_unique_sources"]) >= 2
    assert len(audit["grade_a_alpha_olefin_monomer_lengths"]) >= 2
    assert 6 in audit["grade_a_alpha_olefin_monomer_lengths"]  # unseen L=6 1-hexene
    assert audit["all_xml_complete"] is True

    with open(DATA_V3 / "d3_literature_structures.csv", encoding="utf-8") as f:
        rows = list(csv.DictReader(f))
    grade_a = [r for r in rows if r["evidence_grade"] == "A"]
    assert len(grade_a) == audit["grade_a_count"]
    assert all(r["double_entry_verified"] == "True" and r["canonical_tree_sha16"] for r in grade_a)


def test_bijection_verifier_rejects_non_bijection() -> None:
    t = simulate_pure12_sequence((8, 10))
    n = t.num_carbons
    assert verify_tree_isomorphism(n, t.edges, t.edges, tuple(range(n))) is True
    # Duplicate vertex mapping is not a bijection
    dup = list(range(n))
    dup[1] = 0
    assert verify_tree_isomorphism(n, t.edges, t.edges, tuple(dup)) is False


def test_d22h_iupac_3way_and_no_single_isomer_strings() -> None:
    """R2 N3 rev. A: 3-way D22h IUPAC check and removal of single-isomer wording."""
    from v3_curate_d3_literature import _build_d22h_from_iupac_name, _build_d22h_tree
    t_iupac = _build_d22h_from_iupac_name()
    t_ctrl = _build_d22h_tree()
    dc = deg_counts(t_iupac)
    assert t_iupac.num_carbons == 40
    assert (dc.n1, dc.n2, dc.n3, dc.n4) == (5, 33, 1, 1)
    assert canonical_tree_code(t_iupac.num_carbons, t_iupac.edges) == canonical_tree_code(
        t_ctrl.num_carbons, t_ctrl.edges
    )
    audit = json.loads((RESULTS_V3 / "d3_curation_audit.json").read_text(encoding="utf-8"))
    assert audit["d22h_patent_evidence"]["isolated_component_purity"] == "not_reported"
    assert audit["d22h_patent_evidence"]["iupac_3way_tree_match"] is True
    for p in (DATA_V3 / "d3_literature_structures.csv", ROOT / "docs" / "V3_RULES_SPEC.md"):
        txt = p.read_text(encoding="utf-8").lower()
        assert "single-isomer" not in txt and "single isomer" not in txt, f"stale wording in {p.name}"
