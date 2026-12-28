"""Stage 3 (G4 & G5) verification tests for VeriChem-PAO V3."""

from __future__ import annotations

import json
import pathlib

ROOT = pathlib.Path(__file__).resolve().parents[1]
RESULTS_V3 = ROOT / "results" / "v3"
DATA_V3 = ROOT / "data" / "v3"


def test_d1_48set_exact_and_wadj_sensitivity() -> None:
    d1 = json.loads((RESULTS_V3 / "d1_48set_audit.json").read_text(encoding="utf-8"))
    assert d1["num_multisets"] == 16
    assert d1["num_sets"] == 48
    assert d1["total_sym_diff"] == 0
    assert d1["all_48_exact_match"] is True
    assert d1["solver_wrong_answers"] == 0
    assert d1["solver_negatives_checked"] >= 48

    wa = json.loads((RESULTS_V3 / "d1_wadj_sensitivity.json").read_text(encoding="utf-8"))
    assert wa["num_multisets"] == 16
    assert wa["all_wadj_subset_of_w"] is True
    assert wa["num_strict_separation_multisets"] >= 1
    assert len(wa["strict_separation_witnesses"]) >= 1


def test_d2_blind_120_zero_overlap_and_zero_wrong() -> None:
    mf = json.loads((DATA_V3 / "d2_blind_manifest.json").read_text(encoding="utf-8"))
    assert mf["total_queries"] == 120
    assert mf["unique_canonical_trees"] == 120
    assert mf["overlap_with_d0_d1_d3"] == 0
    assert mf["q_pos_with_n4_ge1"] >= 10
    for reg in ("M", "W", "Q"):
        assert mf["counts_by_regime_truth"][f"{reg}_YES"] == 20
        assert mf["counts_by_regime_truth"][f"{reg}_NO"] == 20
        assert mf["hard_neg_b0_pass_by_regime"][reg] >= 10

    s = json.loads((RESULTS_V3 / "d2_ablation_summary.json").read_text(encoding="utf-8"))
    assert s["total_queries"] == 120
    assert s["definitive_answers_total"] == 640
    assert s["unknown_answers_total"] == 200
    assert s["wrong_definitive_answers_total"] == 0
    assert s["b2_certificates_verified_ok"] == 120
    assert len(s["tamper_rejection_audit"]) == 5
    assert all(tc["rejected"] is True for tc in s["tamper_rejection_audit"])
    assert (RESULTS_V3 / "d2_b2_certificates.jsonl").is_file()
    assert len((RESULTS_V3 / "d2_b2_certificates.jsonl").read_text(encoding="utf-8").splitlines()) == 120
    ab = {r["config"]: r for r in s["ablation_table"]}
    assert ab["B2"]["completion_rate"] == 1.0
    assert ab["B2"]["completion_rate"] >= ab["B1"]["completion_rate"]
    for cfg_name, row in ab.items():
        assert row["wrong_answers"] == 0, f"wrong answer in {cfg_name}"
    assert "posthoc_sensitivity" in s
    assert s["posthoc_sensitivity"]["excl_12_t4_targeted_neg_108"]["ci95_lo"] > 0


def test_d2_holdout_60_isolated_and_verified() -> None:
    mf = json.loads((DATA_V3 / "d2_holdout_manifest.json").read_text(encoding="utf-8"))
    assert mf["total_queries"] == 60
    assert mf["overlap_with_d0_d1_d2_d3"] == 0
    assert mf["negative_construction"] == "random_single_edge_regraft_no_t4_targeting"
    s = json.loads((RESULTS_V3 / "d2_holdout_summary.json").read_text(encoding="utf-8"))
    assert s["b1_completed"] == 60
    assert s["b2_completed"] == 60
    assert s["b2_certificates_verified_ok"] == 60
    assert s["wrong_definitive_answers_total"] == 0
    assert s["b2_vs_b1_all_expansions"]["ci95_lo"] > 0
    assert len((RESULTS_V3 / "d2_holdout_certificates.jsonl").read_text(encoding="utf-8").splitlines()) == 60


def test_solver_edge_case_regressions() -> None:
    import sys
    sys.path.insert(0, str(ROOT / "src"))
    from v3_rules import V3Step, V3TraceProposal, make_y_tree, verify_trace_v3
    from v3_search import (
        _distinct_perms,
        check_t2_equal_len_w,
        solve_forward_bfs,
        solve_v3_query,
        verify_v3_certificate,
    )
    from verichem_mirror import linear_chain

    # M monomers [4], [8], [10] and Q monomer [4]
    for L in (4, 8, 10):
        t = linear_chain(L)
        r = solve_v3_query(t.num_carbons, t.edges, [L], "M", mode="B2")
        assert r.verdict == "YES" and r.verify_ok is True
    t4 = linear_chain(4)
    rq4 = solve_v3_query(t4.num_carbons, t4.edges, [4], "Q", mode="B2")
    assert rq4.verdict == "YES" and rq4.verify_ok is True

    # 4-carbon star AND linear C4 with F=[4] across ALL 4 regimes and BOTH B1 & B2
    star4 = [(0, 1), (0, 2), (0, 3)]
    lin4 = [(0, 1), (1, 2), (2, 3)]
    for reg in ("M", "W", "W_adj", "Q"):
        for use_p in (False, True):
            rs = solve_v3_query(4, star4, [4], reg, mode="B2" if use_p else "B1",
                                use_t1=use_p, use_t2=use_p, use_t4=use_p)
            assert rs.verdict == "NO" and rs.verify_ok is True, f"star4 {reg} prune={use_p}: {rs}"
            rl = solve_v3_query(4, lin4, [4], reg, mode="B2" if use_p else "B1",
                                use_t1=use_p, use_t2=use_p, use_t4=use_p)
            assert rl.verdict == "YES" and rl.verify_ok is True, f"lin4 {reg} prune={use_p}: {rl}"

    # Tiny positive timeout must return UNKNOWN (timeout), never an over-budget YES/NO
    r_to1 = solve_v3_query(4, lin4, [4], "M", mode="B2", timeout_s=1e-12)
    r_to2 = solve_v3_query(4, star4, [4, 4], "M", mode="B2", timeout_s=1e-12)
    assert r_to1.verdict == "UNKNOWN" and r_to1.unknown_reason == "timeout"
    assert r_to2.verdict == "UNKNOWN" and r_to2.unknown_reason == "timeout"

    # Non-integer feedstocks rejected cleanly as INVALID (no truncation, no exception)
    for bad_f in ([4.9], [True], ["bad"], [None], []):
        assert solve_v3_query(4, lin4, bad_f, "M", mode="B2").verdict == "INVALID"  # type: ignore[arg-type]
        assert solve_forward_bfs(4, lin4, bad_f, "W_adj").verdict == "INVALID"  # type: ignore[arg-type]

    # Non-integer JSON cert fields rejected strictly (no int() truncation)
    float_pos = json.dumps({
        "type": "positive_trace_bijection", "rules_version": "v3.0-frozen", "regime": "M",
        "feedstock": [4], "init_mode": "init12", "L0": 4.5,
        "steps": [{"kind": "hydrogenate", "args": []}], "bijection": [0.1, 1.1, 2.1, 3.1],
    })
    assert not verify_v3_certificate(4, lin4, [4], "M", "YES", float_pos)[0]
    float_bij = json.dumps({
        "type": "positive_trace_bijection", "rules_version": "v3.0-frozen", "regime": "M",
        "feedstock": [4], "init_mode": "init12", "L0": 4,
        "steps": [{"kind": "hydrogenate", "args": []}], "bijection": [0.1, 1.1, 2.1, 3.1],
    })
    assert not verify_v3_certificate(4, lin4, [4], "M", "YES", float_bij)[0]

    # Conflicting short-neg header spoofing rejected
    for spoof in (
        {"type": "short_neg_T1", "rules_version": "WRONG"},
        {"type": "short_neg_T1", "regime": "Q"},
        {"type": "short_neg_T1", "feedstock": [99]},
    ):
        assert not verify_v3_certificate(4, star4, [4], "M", "NO", json.dumps(spoof))[0]

    # Malformed null JSON fields return (False, reason) without raising TypeError
    for verdict, bad_obj in (
        ("YES", {"type": "positive_trace_bijection", "rules_version": "v3.0-frozen", "regime": "M",
                 "feedstock": None, "init_mode": "init12", "L0": 4, "steps": [], "bijection": [0, 1, 2, 3]}),
        ("NO", {"type": "short_neg_T1", "checked_perms": None}),
        ("NO", {"type": "reverse_closed_set_neg", "rules_version": "v3.0-frozen", "regime": "W",
                "feedstock": [4, 4], "states": None, "root_key": "x"}),
    ):
        ok, err = verify_v3_certificate(4, star4, [4], "M", verdict, json.dumps(bad_obj))
        assert ok is False and isinstance(err, str)

    # Multiset permutation generator avoids r! blowup on identical monomers
    assert _distinct_perms((6,) * 10) == [(6,) * 10]

    # W_adj routing & documented self-walk no-op
    y2710 = make_y_tree(2, 7, 10)
    rwa = solve_v3_query(y2710.num_carbons, y2710.edges, [10, 10], "W_adj", mode="B2")
    assert rwa.verdict == "YES" and rwa.verify_ok is True
    prop_noop = V3TraceProposal(
        rules_version="v3.0-frozen", target_n=4, target_edges=tuple(lin4),
        feedstocks=(4,), claimed_monomers=1, regime="W_adj", init_mode="init12", L0=4,
        steps=(V3Step("chainWalk", (0,)), V3Step("hydrogenate")), bijection=(0, 1, 2, 3),
    )
    ok_noop, _, _ = verify_trace_v3(prop_noop)
    assert ok_noop is True

    # Invalid regime and unified zero budget
    t8 = linear_chain(8)
    assert solve_v3_query(t8.num_carbons, t8.edges, [4, 4], "OTHER", mode="B2").verdict == "INVALID"
    for reg in ("M", "W", "W_adj", "Q"):
        rz = solve_v3_query(t8.num_carbons, t8.edges, [4, 4], reg, mode="B2", max_expansions=0, timeout_s=0.0)
        assert rz.verdict == "UNKNOWN" and rz.unknown_reason == "budget_zero"

    # midJoin55 counterexample to checkT2EqualLenW converse
    mj = [(7, 2), (9, 8), (8, 7), (7, 6), (6, 5), (4, 3), (3, 2), (2, 1), (1, 0)]
    assert check_t2_equal_len_w(10, mj, 2, 5) is True
    rmj = solve_v3_query(10, mj, [5, 5], "W", mode="B2")
    assert rmj.verdict == "NO" and rmj.cert_type == "reverse_closed_set_neg" and rmj.verify_ok is True
    obj = json.loads(rmj.cert_json)
    obj["states"] = []
    assert not verify_v3_certificate(10, mj, [5, 5], "W", "NO", json.dumps(obj))[0]

    # Round-3 regression: verify_trace_v3 strictly rejects bool/float/str inputs without TypeError
    bad_props = [
        V3TraceProposal("v3.0-frozen", 4, tuple(lin4), (4,), 1, "M", "init12", 4,
                        (V3Step("hydrogenate"),), (False, True, 2, 3)),  # type: ignore[arg-type]
        V3TraceProposal("v3.0-frozen", 4, tuple(lin4), (4,), 1, "M", "init12", 4,
                        (V3Step("hydrogenate"),), (0.0, 1.0, 2.0, 3.0)),  # type: ignore[arg-type]
        V3TraceProposal("v3.0-frozen", 4, tuple(lin4), (4,), True, "M", "init12", 4,  # type: ignore[arg-type]
                        (V3Step("hydrogenate"),), (0, 1, 2, 3)),
        V3TraceProposal("v3.0-frozen", 4, tuple(lin4), ("4",), 1, "M", "init12", 4,  # type: ignore[arg-type]
                        (V3Step("hydrogenate"),), (0, 1, 2, 3)),
    ]
    for bp in bad_props:
        ok_bp, reason_bp, _ = verify_trace_v3(bp)
        assert ok_bp is False and isinstance(reason_bp, str)

    # Round-3 regression: standalone v3_verify rejects raw_fragment, extra step keys, claimed_monomers spoofing
    import v3_verify
    valid_yes = {
        "type": "positive_trace_bijection", "rules_version": "v3.0-frozen", "regime": "M",
        "feedstock": [4], "init_mode": "init12", "L0": 4,
        "steps": [{"kind": "hydrogenate", "args": []}], "bijection": [0, 1, 2, 3],
    }
    assert v3_verify.verify_v3_certificate(4, lin4, [4], "M", "YES", json.dumps(valid_yes))[0] is True
    for bad_patch in (
        {**valid_yes, "raw_fragment": True},
        {**valid_yes, "steps": [{"kind": "hydrogenate", "args": [], "raw_fragment": 1}]},
        {**valid_yes, "steps": [{"kind": "hydrogenate", "args": [], "extra_field": 1}]},
        {**valid_yes, "claimed_monomers": 99},
    ):
        ok_b, err_b = v3_verify.verify_v3_certificate(4, lin4, [4], "M", "YES", json.dumps(bad_patch))
        assert ok_b is False and isinstance(err_b, str), f"should reject: {bad_patch}"

    # Round-3 regression: _build_verified_yes_cert failure returns UNKNOWN (verify_failed), never AssertionError
    import v3_search
    orig_builder = v3_search._build_verified_yes_cert
    try:
        v3_search._build_verified_yes_cert = lambda *a, **kw: (None, None, "injected_fail")
        r_m = solve_v3_query(4, lin4, [4], "M", mode="B2")
        assert r_m.verdict == "UNKNOWN" and r_m.cert_type == "verify_failed"
        r_w = solve_v3_query(4, lin4, [4], "W", mode="B2")
        assert r_w.verdict == "UNKNOWN" and r_w.cert_type == "verify_failed"
        r_f = solve_forward_bfs(4, lin4, [4], "W_adj")
        assert r_f.verdict == "UNKNOWN" and r_f.cert_type == "verify_failed"
    finally:
        v3_search._build_verified_yes_cert = orig_builder

    # Round-3 regression: W_adj shared deadline returns UNKNOWN (timeout) even before B0 early exit
    import time as _time
    r_wa_to = solve_v3_query(4, lin4, [4], "W_adj", mode="B2", timeout_s=1e-12)
    assert r_wa_to.verdict == "UNKNOWN" and r_wa_to.unknown_reason == "timeout"
    r_wa_exp = solve_forward_bfs(4, star4, [4], "W_adj", timeout_s=1.0, _deadline=_time.perf_counter() - 1.0)
    assert r_wa_exp.verdict == "UNKNOWN" and r_wa_exp.unknown_reason == "timeout"
    assert r_wa_exp.elapsed_s >= 1.0

    # V3.5 (PDF p. 4) verifier/solver hardening regressions (all 7 cases)
    # (1) short_neg_T1 decoded_count: -1 rejected
    assert not v3_verify.verify_v3_certificate(
        4, star4, [4], "M", "NO", json.dumps({"type": "short_neg_T1", "decoded_count": -1})
    )[0]
    # (2) reverse_closed_set_neg visited_fail_states: -1 rejected
    obj_rc = json.loads(rmj.cert_json)
    obj_rc["visited_fail_states"] = -1
    assert not v3_verify.verify_v3_certificate(10, mj, [5, 5], "W", "NO", json.dumps(obj_rc))[0]
    # (3) short_neg_T4 checked_perms: ["abc"] rejected (separate non-T1 allowlist)
    assert not v3_verify.verify_v3_certificate(
        4, star4, [4], "Q", "NO", json.dumps({"type": "short_neg_T4", "checked_perms": ["abc"]})
    )[0]
    # (4) forward_closed_set_neg illegal closed state with remaining feedstock / bad site rejected
    r_fwd = solve_forward_bfs(10, mj, [5, 5], "W_adj")
    assert r_fwd.verdict == "NO" and r_fwd.cert_type == "forward_closed_set_neg"
    obj_fc = json.loads(r_fwd.cert_json)
    bad_fc = json.loads(json.dumps(obj_fc))
    bad_fc["states"].append({
        "parents": [0, 1, 2, 3], "metal_site": 0, "rem_f": [5], "used_monomers": 1, "closed": True,
    })
    bad_fc["visited_states"] = len(bad_fc["states"])
    assert not v3_verify.verify_v3_certificate(10, mj, [5, 5], "W_adj", "NO", json.dumps(bad_fc))[0]
    bad_fc2 = json.loads(json.dumps(obj_fc))
    bad_fc2["states"][0]["metal_site"] = 999
    assert not v3_verify.verify_v3_certificate(10, mj, [5, 5], "W_adj", "NO", json.dumps(bad_fc2))[0]
    # (5) Mocked 0.25s builder rejection across all 4 regimes: strict additive segmented timing
    def _slow_fail(*a, **kw):
        _time.sleep(0.25)
        return None, None, "slow_injected_fail"
    orig_b = v3_search._build_verified_yes_cert
    try:
        v3_search._build_verified_yes_cert = _slow_fail
        for reg_i in ("M", "W", "W_adj", "Q"):
            ri = solve_v3_query(4, lin4, [4], reg_i, mode="B2")
            assert ri.verdict == "UNKNOWN" and ri.cert_type == "verify_failed"
            assert ri.verify_ok is False and ri.verify_time_s == 0.0
            assert ri.trace_build_time_s >= 0.2
            assert abs(ri.elapsed_s - (ri.search_time_s + ri.trace_build_time_s + ri.verify_time_s)) < 1e-9
    finally:
        v3_search._build_verified_yes_cert = orig_b
    # V3.6 (PDF pp. 3, 7) verifier/solver hardening regressions
    # (a) Duplicate JSON key rejected (e.g. dual `regime` key)
    dup_json = '{"type":"positive_trace_bijection","rules_version":"v3.0-frozen","regime":"Q","regime":"M","feedstock":[4],"init_mode":"init12","L0":4,"steps":[{"kind":"hydrogenate","args":[]}],"bijection":[0,1,2,3]}'
    assert not v3_verify.verify_v3_certificate(4, lin4, [4], "M", "YES", dup_json)[0]
    # (b) Extra conflicting field inside reverse_closed_set_neg & forward_closed_set_neg state rejected
    bad_rc_st = json.loads(rmj.cert_json)
    bad_rc_st["states"][0]["regime"] = "Q"
    bad_rc_st["states"][0]["claimed_monomers"] = 99
    assert not v3_verify.verify_v3_certificate(10, mj, [5, 5], "W", "NO", json.dumps(bad_rc_st))[0]
    bad_fc_st = json.loads(r_fwd.cert_json)
    bad_fc_st["states"][0]["regime"] = "Q"
    assert not v3_verify.verify_v3_certificate(10, mj, [5, 5], "W_adj", "NO", json.dumps(bad_fc_st))[0]
    # (c) short_neg_T1 mutated decoded_count rejected
    assert not v3_verify.verify_v3_certificate(
        4, star4, [4], "M", "NO", json.dumps({"type": "short_neg_T1", "decoded_count": 99})
    )[0]
    # (d) short_neg_B0 null or mismatched reason rejected (on valid C4 tree with mismatched feedstock [5])
    assert not v3_verify.verify_v3_certificate(
        4, star4, [4], "M", "NO", json.dumps({"type": "short_neg_B0", "reason": None})
    )[0]
    ok_b0_bad, err_b0_bad = v3_verify.verify_v3_certificate(
        4, lin4, [5], "M", "NO", json.dumps({"type": "short_neg_B0", "reason": "monomerNotLinear"})
    )
    assert not ok_b0_bad and err_b0_bad == "b0_reason_mismatch:monomerNotLinear"
    assert v3_verify.verify_v3_certificate(
        4, lin4, [5], "M", "NO", json.dumps({"type": "short_neg_B0", "reason": "carbonConservationViolation"})
    )[0]
    # Per-branch bogus reason checks for short_neg_T1, short_neg_T2, reverse_closed_set_neg
    ok_t1_bad, err_t1_bad = v3_verify.verify_v3_certificate(
        4, star4, [4], "M", "NO", json.dumps({"type": "short_neg_T1", "reason": "monomerNotLinear"})
    )
    assert not ok_t1_bad and err_t1_bad == "t1_reason_mismatch:monomerNotLinear"
    ok_t2_bad, err_t2_bad = v3_verify.verify_v3_certificate(
        10, mj, [5, 5], "W", "NO", json.dumps({"type": "short_neg_T2", "reason": "monomerNotLinear"})
    )
    assert not ok_t2_bad and err_t2_bad == "t2_reason_mismatch:monomerNotLinear"
    bad_rc_reason = json.loads(rmj.cert_json)
    bad_rc_reason["reason"] = "monomerNotLinear"
    ok_rc_bad, err_rc_bad = v3_verify.verify_v3_certificate(10, mj, [5, 5], "W", "NO", json.dumps(bad_rc_reason))
    assert not ok_rc_bad and err_rc_bad == "rev_closed_reason_mismatch:monomerNotLinear"
    # W_adj under B0 is a pure screen (UNKNOWN/b0_passed), while B2 routes to forward BFS (YES)
    r_wadj_b0 = solve_v3_query(4, lin4, [4], "W_adj", mode="B0")
    r_wadj_b2 = solve_v3_query(4, lin4, [4], "W_adj", mode="B2")
    assert r_wadj_b0.verdict == "UNKNOWN" and r_wadj_b0.cert_type == "b0_passed" and r_wadj_b0.expansions == 0
    assert r_wadj_b2.verdict == "YES"
    # Non-str UserString regime rejected across solve_v3_query, solve_forward_bfs, and verify_v3_certificate
    from collections import UserString
    assert solve_v3_query(4, lin4, [4], UserString("M"), mode="B2").cert_type == "invalid_regime"  # type: ignore[arg-type]
    assert v3_search.solve_forward_bfs(4, lin4, [4], UserString("M")).cert_type == "invalid_regime"  # type: ignore[arg-type]
    assert v3_verify.verify_v3_certificate(4, lin4, [4], UserString("M"), "YES", "{}") == (False, "invalid_regime")  # type: ignore[arg-type]
    # (e) mode="B1" defaults pruning off & rejects conflicting use_t* flags
    ho_q0 = json.loads((DATA_V3 / "d2_holdout_60.jsonl").read_text(encoding="utf-8").splitlines()[0])
    rb1_def = solve_v3_query(ho_q0["nC"], [tuple(e) for e in ho_q0["edges"]], ho_q0["feedstock"], ho_q0["regime"], mode="B1")
    rb2_def = solve_v3_query(ho_q0["nC"], [tuple(e) for e in ho_q0["edges"]], ho_q0["feedstock"], ho_q0["regime"], mode="B2")
    assert rb1_def.expansions == 4 and rb2_def.expansions == 1
    assert solve_v3_query(ho_q0["nC"], [tuple(e) for e in ho_q0["edges"]], ho_q0["feedstock"], ho_q0["regime"], mode="B1", use_t1=True).cert_type == "conflicting_mode_flags"
    assert solve_v3_query(4, lin4, [4], "M", mode="BOGUS").cert_type == "invalid_mode"
    assert solve_v3_query(4, lin4, [4], "M", mode=123).cert_type == "invalid_mode"  # type: ignore[arg-type]
    for _bad_mode, _bad_kw in (
        ("B1", {"use_t1": 1}),
        ("B1", {"use_t1": "false"}),
        ("B0", {"use_t2": 0}),
        ("B2", {"use_t4": "true"}),
    ):
        _rbad = solve_v3_query(ho_q0["nC"], [tuple(e) for e in ho_q0["edges"]], ho_q0["feedstock"], ho_q0["regime"], mode=_bad_mode, **_bad_kw)  # type: ignore[arg-type]
        assert _rbad.verdict == "INVALID" and _rbad.cert_type == "invalid_flag_type"

    # (6) Injected ValueError inside builder becomes UNKNOWN/verify_failed (no uncaught exception)
    def _raise_ve(*a, **kw):
        raise ValueError("boom")
    try:
        v3_search._build_verified_yes_cert = _raise_ve
        rv = solve_v3_query(4, lin4, [4], "M", mode="B2")
        assert rv.verdict == "UNKNOWN" and rv.cert_type == "verify_failed" and rv.verify_ok is False
        assert "ValueError" in (rv.verify_error or "")
    finally:
        v3_search._build_verified_yes_cert = orig_b

    # Round-3 regression: D3-A12 (D22h) admits TWO strictly distinct verified Q routes
    d3_recs = [json.loads(ln) for ln in (RESULTS_V3 / "d3_certificates.jsonl").read_text(encoding="utf-8").splitlines()]
    d22h_q = next(r for r in d3_recs if r.get("entry_id") == "D3-A12" and r["regime"] == "Q")
    d22h_n, d22h_edges, d22h_f = d22h_q["nC"], [tuple(e) for e in d22h_q["edges"]], d22h_q["feedstock"]
    route2_cert = d22h_q["cert"]
    ok_r2, err_r2 = v3_verify.verify_v3_certificate(d22h_n, d22h_edges, d22h_f, "Q", "YES", json.dumps(route2_cert))
    assert ok_r2, f"D22h Route 2 failed: {err_r2}"
    # Build Route 1: init12(10) -> insert12(10) -> coupleDimer(10,10) -> hydrogenate
    from v3_rules import find_tree_isomorphism, init_v3, step_v3_checked
    r1_steps = [V3Step("insert12", (10,)), V3Step("coupleDimer", (10, 10)), V3Step("hydrogenate")]
    s_r1 = init_v3("Q", "init12", 10, tuple(d22h_f))
    assert s_r1 is not None
    for op in r1_steps:
        s_r1, err_s = step_v3_checked(s_r1, op)
        assert s_r1 is not None and err_s is None
    bij_r1 = find_tree_isomorphism(d22h_n, s_r1.tree.edges, d22h_edges)
    assert bij_r1 is not None
    route1_cert = {
        "type": "positive_trace_bijection", "rules_version": "v3.0-frozen", "regime": "Q",
        "feedstock": list(d22h_f), "init_mode": "init12", "L0": 10,
        "steps": [{"kind": op.kind, "args": list(op.args)} for op in r1_steps],
        "bijection": list(bij_r1),
    }
    assert route1_cert["steps"] != route2_cert["steps"]
    ok_r1, err_r1 = v3_verify.verify_v3_certificate(d22h_n, d22h_edges, d22h_f, "Q", "YES", json.dumps(route1_cert))
    assert ok_r1, f"D22h Route 1 failed: {err_r1}"


def test_v3_verify_zero_imports_from_v3_search() -> None:
    """Confirm standalone `src/v3_verify.py` has ZERO imports from `v3_search`."""
    import ast
    src = (ROOT / "src" / "v3_verify.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            assert all("v3_search" not in alias.name for alias in node.names)
        elif isinstance(node, ast.ImportFrom):
            assert node.module is None or "v3_search" not in node.module


def test_replay_all_archived_certificates() -> None:
    """Live replay of ALL 236 archived certificates with first-read duplicate-key rejection."""
    import csv
    import sys
    sys.path.insert(0, str(ROOT / "src"))
    from v3_verify import _no_duplicate_keys, verify_v3_certificate

    expected_d3 = {}
    with (RESULTS_V3 / "d3_literature_eval_table.csv").open(encoding="utf-8") as fh:
        for row in csv.DictReader(fh):
            fs_t = tuple(int(x) for x in row["feedstock_tested"].split("-"))
            for reg in ("M", "W", "W_adj", "Q"):
                expected_d3[(row["entry_id"], fs_t, reg)] = row[reg]
    assert len(expected_d3) == 56

    total = 0
    for label, cert_file, data_file, expected_n in (
        ("D2", RESULTS_V3 / "d2_b2_certificates.jsonl", DATA_V3 / "d2_blind_120.jsonl", 120),
        ("D2_holdout", RESULTS_V3 / "d2_holdout_certificates.jsonl", DATA_V3 / "d2_holdout_60.jsonl", 60),
        ("D3", RESULTS_V3 / "d3_certificates.jsonl", None, 56),
    ):
        qmap = {}
        if data_file is not None:
            for ql in data_file.read_text(encoding="utf-8").splitlines():
                o = json.loads(ql, object_pairs_hook=_no_duplicate_keys)
                qmap[o["query_id"]] = (o["nC"], [tuple(e) for e in o["edges"]], o["feedstock"], o["regime"])
        lines = cert_file.read_text(encoding="utf-8").splitlines()
        assert len(lines) == expected_n, f"{label}: expected {expected_n} certs, got {len(lines)}"
        seen_ids = set()
        for ln in lines:
            rec = json.loads(ln, object_pairs_hook=_no_duplicate_keys)
            if data_file is not None:
                qid = rec["query_id"]
                assert qid not in seen_ids, f"{label}: duplicate query_id {qid}"
                seen_ids.add(qid)
                n, edges, F, reg = qmap[qid]
            else:
                dkey = (rec["entry_id"], tuple(rec["feedstock"]), rec["regime"])
                assert dkey not in seen_ids, f"{label}: duplicate key {dkey}"
                assert dkey in expected_d3, f"D3 unexpected key {dkey}"
                assert rec["verdict"] == expected_d3[dkey], f"D3 verdict mismatch on {dkey}"
                seen_ids.add(dkey)
                n, edges, F, reg = rec["nC"], [tuple(e) for e in rec["edges"]], rec["feedstock"], rec["regime"]
            ok, err = verify_v3_certificate(n, edges, F, reg, rec["verdict"], json.dumps(rec["cert"]))
            assert ok, f"{label} cert failed: {rec.get('query_id') or rec.get('entry_id')} {reg} {err}"
            total += 1
        if data_file is not None:
            assert seen_ids == set(qmap.keys()), f"{label}: query_id set mismatch"
        else:
            assert seen_ids == set(expected_d3.keys()), "D3 key set mismatch vs eval table CSV"
    assert total == 236


def test_d3_literature_eval() -> None:
    d3 = json.loads((RESULTS_V3 / "d3_literature_eval.json").read_text(encoding="utf-8"))
    assert d3["historical_xml_only_grade_a_baseline"] == 7
    assert d3["grade_a_count"] == 12
    assert d3["grade_a_sha16_verified"] == 12
    assert d3["grade_a_overlap_with_d2_and_holdout"] == 0
    assert d3["grade_a_cell_certificates_verified"] == 56
    assert len((RESULTS_V3 / "d3_certificates.jsonl").read_text(encoding="utf-8").splitlines()) == 56
    assert d3["grade_b_count"] == 5
    assert d3["grade_c_count"] == 1
    kf = d3["key_findings"]
    assert kf["hypothetical_L4_D3_A01_M"] == "YES"
    assert kf["experimental_L6_hexene_D3_A02_M"] == "YES"
    assert kf["experimental_L8_octene_D3_A03_M"] == "YES"
    assert kf["linear_c16_projection_W_minus_M_D3_A05"]["M"] == "NO"
    assert kf["linear_c16_projection_W_minus_M_D3_A05"]["W"] == "YES"
    assert kf["hypothetical_6_6_negative_D3_A06"]["M"] == "NO"
    assert kf["cross_chemistry_negative_D3_A07_all_NO"] is True
    assert kf["quaternary_Q_minus_W_D22h_D3_A12"] == {"M": "NO", "W": "NO", "W_adj": "NO", "Q": "YES"}
    sens = d3["sensitivity_excluding_d22h"]
    assert sens["grade_a_count"] == 11 and sens["pairs"] == 13 and sens["certificates_verified"] == 52
    assert sens["total_yes_no"] == {"YES": 39, "NO": 13} and sens["q_yes_w_no_pairs"] == 0
    srev = d3["sensitivity_excluding_review_primary_a01_a04_a06"]
    assert srev["grade_a_count"] == 9 and srev["pairs"] == 10 and srev["certificates_verified"] == 40
    assert srev["total_yes_no"] == {"YES": 28, "NO": 12} and srev["q_yes_w_no_pairs"] == 1
    sboth = d3["sensitivity_excluding_d22h_and_review_a01_a04_a06"]
    assert sboth["grade_a_count"] == 8 and sboth["pairs"] == 9 and sboth["certificates_verified"] == 36
    assert sboth["total_yes_no"] == {"YES": 27, "NO": 9} and sboth["q_yes_w_no_pairs"] == 0


def test_v3_5_audit_artifacts() -> None:
    """Validate all read-only V3.5–V3.7 audit JSONs."""
    r33 = json.loads((RESULTS_V3 / "reverse33_structural_audit.json").read_text(encoding="utf-8"))
    assert r33["canonicalizer_decoupled_from_v3_verify"] is True
    assert r33["total_certificates"] == 33
    assert r33["by_dataset"] == {"D2": 12, "D2_holdout": 19, "D3": 2}
    assert r33["total_archived_states"] == 179
    assert r33["archived_t2_tagged_states"] == 62
    assert r33["structural_expanded_states_without_t2_pruning"] == 180
    assert r33["extra_t4_pruned_leaves_total"] == 21
    assert r33["extra_t4_all_i_insert_eq_neg1"] is True
    assert r33["extra_non_t4_states_without_t2_pruning_total"] == 1
    assert r33["extra_non_t4_certificates"] == ["H039"]
    assert r33["total_structural_non_monomer_closed_states"] == 201
    assert r33["branched_monomer_leaves_with_t4_cutoff"] == 26
    assert r33["unpruned_non_monomer_states"] == 207
    assert r33["unpruned_branched_monomer_leaves"] == 35
    assert r33["unpruned_reachable_linear_monomers"] == 0
    assert r33["reachable_monomers_found"] == 0

    ren = json.loads((RESULTS_V3 / "renumbering_sensitivity_audit.json").read_text(encoding="utf-8"))
    assert ren["distributions"]["d2_holdout_all_60"]["tied_queries"] == 38
    assert ren["distributions"]["d2_holdout_all_60"]["median_exp_saved"] == 0.0
    assert ren["distributions"]["d2_all_120"]["saved_queries"] == 59
    assert ren["d2_holdout_m_negative_overhead"]["total_checked_perms"] == 150
    assert ren["wq_pos_20_renumbering_sensitivity"]["reversed"]["changed_vs_archived"] == 17
    mr = ren["multi_renumbering_20seeds"]
    assert mr["n_seeds"] == 20
    assert mr["d2_holdout_60"]["total_verified_solves"] == 2400 and mr["d2_holdout_60"]["total_disagreements"] == 0
    assert mr["d2_120"]["total_verified_solves"] == 4800 and mr["d2_120"]["total_disagreements"] == 0

    qp = json.loads((RESULTS_V3 / "qspr_provenance_audit.json").read_text(encoding="utf-8"))
    assert qp["kinematic_viscosity_nu"]["rho_40_source_counts"]["Ewen2026_VDNSExpansion"] == 72
    assert qp["kinematic_viscosity_nu"]["rho_100_source_counts"]["Ewen2026_VDNSExpansion"] == 72
    assert qp["kinematic_viscosity_nu"]["nu_equals_eta_over_rho_verified_rows"] == 76
    assert qp["kinematic_viscosity_nu"]["nu_equals_eta_over_rho_all_rows_both_temps"] is True
    assert qp["vi_normative_si_only"]["total_rows"] == 38
    assert qp["vi_normative_si_only"]["derived_from_fitted_density_rows"] == 38
    assert qp["vi_normative_si_only"]["c30_plus_rows"] == 8
    assert qp["set_c_3d_conformer_features"]["n_xtb_failed_exp"] == 0
    assert qp["set_c_3d_conformer_features"]["n_xtb_failed_tm"] == 0
    assert qp["melting_point_C"]["nC_le_28"] == 32 and qp["melting_point_C"]["nC_ge_30"] == 10
    assert qp["melting_point_C"]["nC_eq_29"][0]["molecule_id"] == "TM-020"
    assert qp["rdkit2d_ipc_attribution"]["log10_eta40"]["max_error_id"] == "VP-080"
    assert qp["rdkit2d_ipc_attribution"]["log10_nu40"]["max_error_id"] == "VP-079"

    b1x = json.loads((RESULTS_V3 / "d3_b1_crosscheck.json").read_text(encoding="utf-8"))
    assert b1x["non_wadj_cells_checked"] == 42
    assert b1x["wadj_cells_forward_bfs_only"] == 14
    assert b1x["disagreements_b2_vs_b1"] == 0
    assert b1x["total_b1_expansions"] == 67
    assert b1x["all_b1_certs_verified"] is True

    bs = json.loads((RESULTS_V3 / "bootstrap_sensitivity_audit.json").read_text(encoding="utf-8"))
    assert bs["n_resamples"] == 2000
    assert bs["d2_blind_120"]["excl_12_t4_neg_108"]["elapsed_s"]["ci95_lo_pct"] == -8.35
    assert bs["d2_blind_120"]["excl_12_t4_neg_108"]["elapsed_s"]["ci95_hi_pct"] == 17.6
    assert bs["d2_holdout_60"]["wq_40"]["elapsed_s"]["ci95_lo_pct"] == 2.08
    assert bs["d2_holdout_60"]["wq_40"]["elapsed_s"]["ci95_hi_pct"] == 29.04
    assert bs["d2_holdout_cluster_expansions"]["n_clusters"] == 33
    assert bs["d2_holdout_cluster_expansions"]["ci95_lo_pct"] == 13.92
    assert bs["d2_holdout_cluster_expansions"]["ci95_hi_pct"] == 33.99


def test_wp1_wp3_qspr_audit() -> None:
    q = json.loads((RESULTS_V3 / "wp1_wp3_qspr_audit.json").read_text(encoding="utf-8"))
    expected_primary = {
        "log10_eta40",
        "log10_eta100",
        "log10_nu40",
        "log10_nu100",
        "dlog10_nu",
        "melting_point_C",
    }
    assert set(q["primary_targets"]) == expected_primary
    assert q["si_only_targets"] == ["vi_normative"]
    assert q["n4_ge1_in_C30_plus"] == 0
    assert "strictly_fold_internal" in q["rdkit2d_filtering"]
    assert len(q["nested_winners_c30"]) == 7
    assert len(q["baselines_evaluated"]) == 5
    for name in (
        "wp1_nested_c30_extrapolation.csv",
        "wp1_quaternary_error_disclosure.csv",
        "wp3_strong_baselines_gkf.csv",
        "wp3_strong_baselines_c30.csv",
    ):
        assert (RESULTS_V3 / name).is_file()


def test_v3_stage3_no_hardcoded_home_paths() -> None:
    forbidden = "/home/" + "canary"
    targets = (
        list(DATA_V3.glob("*"))
        + list(RESULTS_V3.glob("*"))
        + list((ROOT / "src").glob("v3_*"))
        + list((ROOT / "docs").glob("V3_*"))
        + list((ROOT / "tests").glob("test_v3_*"))
    )
    hits = [str(p.relative_to(ROOT)) for p in targets if p.is_file() and forbidden in p.read_text(encoding="utf-8")]
    assert not hits, f"hardcoded home path found in: {hits}"
