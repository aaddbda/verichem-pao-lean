"""Stage 2 (G2 & G3) verification tests for VeriChem-PAO V3 Lean 4.36.0 proofs & 480-case replay."""

from __future__ import annotations

import json
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parents[1]
LEAN_V3 = ROOT / "lean_v3"
AXIOMS_FILE = ROOT / "logs" / "v3_lean_ci" / "axioms.txt"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_TOKEN_RE = re.compile(r"\b(sorry|admit|native_decide|unsafe|implemented_by|axiom)\b")

KEY_THEOREMS = {
    "VeriChemV3T1.theorem_T1_link_to_M",
    "VeriChemV3T1.theorem_T1_iff",
    "VeriChemV3T1.theorem_T1_preimage_le_two",
    "VeriChemV3T1.theorem_T1_unique_given_feedstock",
    "VeriChemV3T1.vl001_dual_source",
    "VeriChemV3T1.vl017_dual_source",
    "VeriChemV3T1.fixed_point_4_6",
    "VeriChemV3T2.theorem_T2_W_iff",
    "VeriChemV3T2.theorem_T2_equal_length_cut_edges_unique",
    "VeriChemV3T2.theorem_T2_equal_length_iff",
    "VeriChemV3T2.checkT2EqualLenW_false_imp_unreachable",
    "VeriChemV3T2.checkT2EqualLenW_converse_false_5_5",
    "VeriChemV3T2.y_1_8_10_and_y_1_7_11_same_deg_and_edgeDeg",
    "VeriChemV3T2.y_1_8_10_reachable_W_10_10",
    "VeriChemV3T2.y_1_7_11_not_reachable_W_10_10",
    "VeriChemV3T2.y_2_7_10_reachable_W_10_10",
    "VeriChemV3T4.theorem_T4",
    "VeriChemV3T4.theorem_T4_step_counts",
    "VeriChemV3T4.theorem_T4_Q_n4_zero_imp_W",
    "VeriChemV3T4.theorem_T4_inequalities",
    "VeriChemV3T4.theorem_T4_exclusion_negDimer",
    "VeriChemV3T4.theorem_T4_exclusion_negInsert",
    "VeriChemV3T4.theorem_T4_exclusion_inducedDeg",
    "VeriChemV3T4.t4_strictly_stronger_than_v2_bound",
    "VeriChemV3Certs.verifyPosCert_sound",
    "VeriChemV3Certs.checkRawProposalV3_ok_sound",
    "VeriChemV3Certs.checkRawGraphProposalStrictV3_sound",
    "VeriChemV3Certs.checkRawGraphProposalV3_requires_valid_trace",
    "VeriChemV3Certs.checkNonIso_sound",
    "VeriChemV3Certs.verifyShortNegCert_sound",
    "VeriChemV3Certs.verifyClosedSetNegCert_sound",
    "VeriChemV3Certs.exactReachableClosure_complete",
    "VeriChemV3Certs.exactReachableClosure_sound",
    "VeriChemV3Certs.theorem_T3_dichotomy",
    "VeriChemV3Certs.theorem_T3_closure_dichotomy",
    "VeriChemV3Certs.regression_Y1810_vs_Y1711_strict_rejected",
    "VeriChemV3Certs.regression_Q_monomer4_prescreen_accepted",
    "VeriChemV3Certs.regression_Q_monomer4_pos_accepted",
    "VeriChemV3Certs.fault_F1_99monomer_rejected",
    "VeriChemV3Certs.fault_F2_regime_violation_rejected",
    "VeriChemV3Certs.fault_F3_invalid_bijection_rejected",
    "VeriChemV3Certs.fault_F4_unclosed_rejected",
    "VeriChemV3Certs.fault_F4b_post_hydro_rejected",
    "VeriChemV3Certs.fault_F5_raw_fragment_667_rejected",
    "VeriChemV3Certs.control_C1_valid_Q_accepted",
    "VeriChemV3Certs.negcert_M_4_4_linearChain8_valid",
    "VeriChemV3Certs.negcert_M_4_4_linearChain8_sound",
    "VeriChemV3Certs.negcert_tampered_missing_init_rejected",
    "VeriChemV3Certs.negcert_tampered_missing_succ_rejected",
    "VeriChemV3Certs.negcert_tampered_target_hit_rejected",
    "VeriChemV3Certs.regression_cyclic_chainWalk_closed",
    "VeriChemV3Replay480.replay480_valid_batch_1",
    "VeriChemV3Replay480.replay480_valid_batch_2",
    "VeriChemV3Replay480.replay480_valid_batch_3",
    "VeriChemV3Replay480.replay480_valid_batch_4",
    "VeriChemV3Replay480.replay480_neg_H1",
    "VeriChemV3Replay480.replay480_neg_H2",
    "VeriChemV3Replay480.replay480_neg_H3",
    "VeriChemV3Replay480.replay480_neg_H4",
    "VeriChemV3Replay480.replay480_neg_H5",
    "VeriChemV3Replay480.replay480_neg_H6",
    "VeriChemV3Replay480.replay480_neg_H7",
    "VeriChemV3Replay480.replay480_neg_H8",
    "VeriChemV3Replay480.replay480_total_count",
    "VeriChemV3Reverse.theorem_T3_reverse_peel_base",
    "VeriChemV3Reverse.theorem_T3_reverse_peel_complete",
    "VeriChemV3Reverse.theorem_T3_reverse_closed_set_sound",
    "VeriChemV3Reverse.runV3_metalSite_deg_le2_or_4",
    "VeriChemV3Reverse.d22h_distinct_Q_witnesses",
    "VeriChemV3Reverse.theorem_T3_post_exhaustion_walk_eliminable",
}


def test_v3_lean_files_clean_and_single_namespace() -> None:
    files = sorted(LEAN_V3.glob("V3*.lean"))
    assert files, "expected lean_v3/V3*.lean files"
    for f in files:
        text = f.read_text(encoding="utf-8")
        assert not FORBIDDEN_TOKEN_RE.search(text), f"forbidden token in {f.name}"
        if f.stem == "V3Audit":
            continue
        ns = re.findall(r"^namespace (.*)", text, re.M)
        assert len(ns) == 1, f"expected 1 namespace in {f.name}, got {ns}"
        decl = re.findall(r"^theorem ([\w.]+)", text, re.M)
        all_t = re.findall(r"\btheorem\s+[\w.]+", text)
        assert decl and len(decl) == len(all_t), f"theorem mismatch in {f.name}"


def test_v3_axioms_standard_and_complete() -> None:
    assert AXIOMS_FILE.is_file(), "missing logs/v3_lean_ci/axioms.txt"
    audit_text = (LEAN_V3 / "V3Audit.lean").read_text(encoding="utf-8")
    printed = re.findall(r"^#print axioms ([\w.]+)$", audit_text, re.M)
    raw_axioms = re.sub(r"\n +", " ", AXIOMS_FILE.read_text(encoding="utf-8")).strip()
    verified = []
    for line in raw_axioms.splitlines():
        m = re.fullmatch(
            r"'([\w.]+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])",
            line,
        )
        assert m, f"unexpected axioms line: {line}"
        verified.append(m[1])
        if m[2]:
            axioms = set(m[2].split(", "))
            assert axioms <= ALLOWED_AXIOMS, f"non-standard axioms on {m[1]}: {axioms}"
    assert verified == printed, "axioms.txt does not match V3Audit.lean"
    missing = KEY_THEOREMS - set(verified)
    assert not missing, f"missing key theorems in axioms.txt: {sorted(missing)}"


def test_v3_no_olean_left_in_repo() -> None:
    # Exclude V2's pre-existing sealed lean/.lake/ build cache; V3 must leave zero .olean files.
    oleans = [p for p in ROOT.rglob("*.olean") if ".lake" not in p.parts]
    assert not oleans, f"found leftover V3 .olean files: {oleans}"


def test_v3_replay480_and_stage2_audit_json() -> None:
    r480 = json.loads((ROOT / "results" / "v3" / "replay480_audit.json").read_text(encoding="utf-8"))
    assert r480["valid_count"] == 80
    assert r480["valid_unique_serialized_count"] == 62
    assert r480["negative_count"] == 400
    assert r480["negative_unique_serialized_count"] == 322
    assert r480["total_cases"] == 480
    assert set(r480["negative_by_class"].keys()) == {f"H{i}" for i in range(1, 9)}
    assert all(v == 50 for v in r480["negative_by_class"].values())

    s2 = json.loads((ROOT / "results" / "v3" / "stage2_lean_audit.json").read_text(encoding="utf-8"))
    assert s2["lean_version"] == "4.36.0"
    assert set(s2["axioms_used"]) <= ALLOWED_AXIOMS
    assert s2["forbidden_token_hits"] == 0
    assert s2["olean_count"] == 0
    assert s2["replay480_total_cases"] == 480
    assert s2["total_v3_theorems"] == 289
    assert s2["theorem_counts_by_module"]["V3CertsT3.lean"] == 50
    assert s2["theorem_counts_by_module"]["V3ReversePeel.lean"] == 26
    assert s2["total_v3_theorems"] == sum(s2["theorem_counts_by_module"].values())


def test_v3_stage2_no_hardcoded_home_paths() -> None:
    forbidden = "/home/" + "canary"
    targets = (
        list(LEAN_V3.glob("*.lean"))
        + list((ROOT / "src").glob("v3_*"))
        + list((ROOT / "docs").glob("V3_*"))
        + list((ROOT / "tests").glob("test_v3_*"))
        + list((ROOT / "results" / "v3").glob("*.json"))
    )
    assert targets
    hits = [str(p.relative_to(ROOT)) for p in targets if forbidden in p.read_text(encoding="utf-8")]
    assert not hits, f"hardcoded home path found in: {hits}"
