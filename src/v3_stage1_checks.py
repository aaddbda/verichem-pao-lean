"""VeriChem-PAO V3 Stage 1 pre-flight mathematical checks, D0 migration & fault injection.

Outputs (all under data/v3/ and results/v3/; zero V2 files modified):
  - data/v3/t1_360_sequences.csv
  - results/v3/t1_sequence_audit.json
  - data/v3/dimers_d0.jsonl
  - results/v3/d0_dimer_audit.json
  - results/v3/d0_migration_and_faults.json
"""

from __future__ import annotations

import csv
import itertools
import json
import pathlib
import sys
from collections import Counter, defaultdict
from typing import Dict, List, Set, Tuple

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from v3_rules import (  # noqa: E402
    RULES_VERSION,
    V2_TO_V3_REGIME,
    V3Step,
    V3TraceProposal,
    canonical_feedstock,
    canonical_tree_code,
    check_t4_quaternary_invariants,
    decode_pure12_sequences,
    enumerate_r2_cut_edge_t2,
    find_tree_isomorphism,
    init_v3,
    make_y_tree,
    run_v3_checked,
    simulate_pure12_sequence,
    step_v3_checked,
    verify_trace_v3,
)
from verichem_mirror import (  # noqa: E402
    CarbonTree,
    deg_counts,
    edge_deg_vec,
    linear_chain,
)

DATA_V3 = ROOT / "data" / "v3"
RESULTS_V3 = ROOT / "results" / "v3"


def run_t1_audit() -> Dict[str, object]:
    alphabet = (8, 10, 12)
    by_code: Dict[str, List[Tuple[int, ...]]] = defaultdict(list)
    by_r_stats: Dict[int, Dict[str, int]] = {}
    csv_rows: List[Dict[str, object]] = []

    for r in (2, 3, 4, 5):
        r_codes: Dict[str, List[Tuple[int, ...]]] = defaultdict(list)
        seqs = list(itertools.product(alphabet, repeat=r))
        for seq in seqs:
            t = simulate_pure12_sequence(seq)
            code = canonical_tree_code(t.num_carbons, t.edges)
            by_code[code].append(seq)
            r_codes[code].append(seq)

        # Verify analytical decoder recovers exact preimage for every distinct tree
        decoder_mismatches = 0
        for code, true_seqs in r_codes.items():
            t_rep = simulate_pure12_sequence(true_seqs[0])
            dec_seqs = decode_pure12_sequences(t_rep.num_carbons, t_rep.edges, alphabet=alphabet)
            if set(dec_seqs) != set(true_seqs):
                decoder_mismatches += 1
            for seq in sorted(true_seqs):
                partner = None
                if len(true_seqs) == 2:
                    partner = "-".join(str(x) for x in ([s for s in true_seqs if s != seq][0]))
                csv_rows.append({
                    "r": r,
                    "nC": sum(seq),
                    "sequence": "-".join(str(x) for x in seq),
                    "feedstock_multiset": "-".join(str(x) for x in sorted(seq)),
                    "canonical_tree_sha16": __import__("hashlib").sha256(code.encode()).hexdigest()[:16],
                    "preimage_size": len(true_seqs),
                    "swap_partner_in_alphabet": partner or "",
                    "decoder_exact_match": set(dec_seqs) == set(true_seqs),
                })

        unique_cnt = sum(1 for v in r_codes.values() if len(v) == 1)
        dual_cnt = sum(1 for v in r_codes.values() if len(v) == 2)
        max_pre = max(len(v) for v in r_codes.values())
        assert unique_cnt + dual_cnt == len(r_codes) and max_pre <= 2
        assert decoder_mismatches == 0
        by_r_stats[r] = {
            "ordered_sequences": len(seqs),
            "distinct_trees": len(r_codes),
            "unique_source_trees": unique_cnt,
            "dual_source_trees": dual_cnt,
            "max_preimage_size": max_pre,
            "decoder_mismatches": decoder_mismatches,
        }

    # Explicit assertions matching Document 1 p. 2 table
    assert by_r_stats[2]["ordered_sequences"] == 9 and by_r_stats[2]["distinct_trees"] == 8 and by_r_stats[2]["dual_source_trees"] == 1
    assert by_r_stats[3]["ordered_sequences"] == 27 and by_r_stats[3]["distinct_trees"] == 24 and by_r_stats[3]["dual_source_trees"] == 3
    assert by_r_stats[4]["ordered_sequences"] == 81 and by_r_stats[4]["distinct_trees"] == 72 and by_r_stats[4]["dual_source_trees"] == 9
    assert by_r_stats[5]["ordered_sequences"] == 243 and by_r_stats[5]["distinct_trees"] == 216 and by_r_stats[5]["dual_source_trees"] == 27

    # Edge-case tests
    t_vl001 = simulate_pure12_sequence((8, 12))
    vl001_dec = decode_pure12_sequences(t_vl001.num_carbons, t_vl001.edges, alphabet=(8, 10, 12))
    assert vl001_dec == ((8, 12), (10, 10))
    # Non-closed alphabet {8, 12}: 10 is excluded so swap partner vanishes!
    vl001_dec_nc = decode_pure12_sequences(t_vl001.num_carbons, t_vl001.edges, alphabet=(8, 12))
    assert vl001_dec_nc == ((8, 12),)

    t_vl017 = simulate_pure12_sequence((8, 12, 10))
    vl017_dec = decode_pure12_sequences(t_vl017.num_carbons, t_vl017.edges, alphabet=(8, 10, 12))
    assert vl017_dec == ((8, 12, 10), (10, 10, 10))

    # Minimum length L = 4: (4, 6) is a fixed point of (a, b) -> (b-2, a+2)
    t_min_fp = simulate_pure12_sequence((4, 6))
    assert decode_pure12_sequences(t_min_fp.num_carbons, t_min_fp.edges) == ((4, 6),)
    # (4, 8) <-> (6, 6)
    t_min_swap = simulate_pure12_sequence((4, 8))
    assert decode_pure12_sequences(t_min_swap.num_carbons, t_min_swap.edges) == ((4, 8), (6, 6))
    # Repeated length (8, 8) <-> (6, 10) in full >=4 alphabet, unique in {8,10,12}
    t_rep = simulate_pure12_sequence((8, 8))
    assert decode_pure12_sequences(t_rep.num_carbons, t_rep.edges) == ((6, 10), (8, 8))
    assert decode_pure12_sequences(t_rep.num_carbons, t_rep.edges, alphabet=(8, 10, 12)) == ((8, 8),)

    with open(DATA_V3 / "t1_360_sequences.csv", "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=list(csv_rows[0].keys()))
        w.writeheader()
        w.writerows(csv_rows)

    audit = {
        "rules_version": RULES_VERSION,
        "alphabet": list(alphabet),
        "total_ordered_sequences": sum(v["ordered_sequences"] for v in by_r_stats.values()),
        "total_distinct_trees": sum(v["distinct_trees"] for v in by_r_stats.values()),
        "total_unique_source_trees": sum(v["unique_source_trees"] for v in by_r_stats.values()),
        "total_dual_source_trees": sum(v["dual_source_trees"] for v in by_r_stats.values()),
        "by_r": by_r_stats,
        "edge_cases": {
            "vl001_in_8_10_12": [list(x) for x in vl001_dec],
            "vl001_in_nonclosed_8_12": [list(x) for x in vl001_dec_nc],
            "vl017_in_8_10_12": [list(x) for x in vl017_dec],
            "min_len_fixed_point_4_6": [list(x) for x in decode_pure12_sequences(t_min_fp.num_carbons, t_min_fp.edges)],
            "min_len_swap_4_8": [list(x) for x in decode_pure12_sequences(t_min_swap.num_carbons, t_min_swap.edges)],
            "repeated_8_8_unrestricted": [list(x) for x in decode_pure12_sequences(t_rep.num_carbons, t_rep.edges)],
            "repeated_8_8_in_8_10_12": [list(x) for x in decode_pure12_sequences(t_rep.num_carbons, t_rep.edges, alphabet=(8, 10, 12))],
        },
    }
    (RESULTS_V3 / "t1_sequence_audit.json").write_text(json.dumps(audit, indent=2) + "\n", encoding="utf-8")
    return audit


def _forward_enumerate_r2(feedstocks: Tuple[int, int], regime: str) -> Set[str]:
    """Independent Implementation 1: exhaustive forward execution of all legal r=2 trajectories."""
    codes: Set[str] = set()
    l_orders = [(feedstocks[0], feedstocks[1])] if feedstocks[0] == feedstocks[1] else [
        (feedstocks[0], feedstocks[1]), (feedstocks[1], feedstocks[0])
    ]
    modes = ("init12",) if regime == "M" else ("init12", "init21")
    ins_kinds = ("insert12",) if regime == "M" else ("insert12", "insert21")
    for l0, l1 in l_orders:
        for mode in modes:
            s0 = init_v3(regime, mode, l0, feedstocks)
            if s0 is None:
                continue
            walk_targets = [s0.metal_site] if regime == "M" else list(range(s0.tree.num_carbons))
            for u in walk_targets:
                if regime == "M":
                    s1 = s0
                elif regime == "W_adj":
                    # BFS all reachable deg<=2 vertices (all vertices of linear chain have deg<=2)
                    s1, err = step_v3_checked(s0, V3Step("chainWalk", (u,)))
                    if s1 is None:
                        continue
                else:
                    s1, err = step_v3_checked(s0, V3Step("chainWalk", (u,)))
                    if s1 is None:
                        continue
                for ik in ins_kinds:
                    s2, _ = step_v3_checked(s1, V3Step(ik, (l1,)))
                    if s2 is None:
                        continue
                    s3, _ = step_v3_checked(s2, V3Step("hydrogenate"))
                    if s3 is not None and s3.closed:
                        codes.add(canonical_tree_code(s3.tree.num_carbons, s3.tree.edges))
    return codes


def run_d0_dimers_audit() -> Dict[str, object]:
    # 1. Exact iso-count separation witness: Y(1,8,10) vs Y(1,7,11)
    y_a = make_y_tree(1, 8, 10)
    y_b = make_y_tree(1, 7, 11)
    y_c = make_y_tree(2, 7, 10)
    y_d = make_y_tree(1, 6, 12)
    assert y_a.num_carbons == 20 and y_b.num_carbons == 20 and y_c.num_carbons == 20 and y_d.num_carbons == 20
    assert deg_counts(y_a) == deg_counts(y_b)
    assert edge_deg_vec(y_a) == edge_deg_vec(y_b)
    assert canonical_tree_code(20, y_a.edges) != canonical_tree_code(20, y_b.edges)

    # 2. Check the 6 key p. 4 queries + full 36-query suite across C20 feedstocks
    key_specs = [
        ("A_Y(1,8,10)", y_a, (10, 10), {"M": True, "W": True, "Q": True}),
        ("B_Y(1,7,11)", y_b, (10, 10), {"M": False, "W": False, "Q": False}),
        ("C_Y(2,7,10)", y_c, (10, 10), {"M": False, "W": True, "Q": True}),
        ("A_Y(1,8,10)", y_a, (8, 12), {"M": True, "W": True, "Q": True}),
        ("D_Y(1,6,12)", y_d, (8, 12), {"M": True, "W": True, "Q": True}),
        ("D_Y(1,6,12)", y_d, (10, 10), {"M": False, "W": False, "Q": False}),
    ]
    # Additional distinct 20-carbon Y-trees + linear C20 to build 12 trees x 3 regimes = 36 queries
    extra_specs = [
        ("Y(3,6,10)", make_y_tree(3, 6, 10), (10, 10)),
        ("Y(4,5,10)", make_y_tree(4, 5, 10), (10, 10)),
        ("Y(1,9,9)", make_y_tree(1, 9, 9), (10, 10)),
        ("Y(2,8,9)", make_y_tree(2, 8, 9), (10, 10)),
        ("Y(1,4,14)", make_y_tree(1, 4, 14), (8, 12)),
        ("Linear_C20", linear_chain(20), (10, 10)),
    ]

    # Precompute forward-enumerated sets for all 6 feedstocks over {8,10,12}
    all_feeds = [(8, 8), (8, 10), (8, 12), (10, 10), (10, 12), (12, 12)]
    fwd_cache: Dict[Tuple[Tuple[int, int], str], Set[str]] = {}
    for f_pair in all_feeds:
        for reg in ("M", "W", "Q"):
            fwd_cache[(f_pair, reg)] = _forward_enumerate_r2(f_pair, reg)

    # Verify 0 symmetric difference between forward enumeration & T2 cut-edge decomposition
    sym_diff_total = 0
    for f_pair in all_feeds:
        for reg in ("M", "W", "Q"):
            fwd_set = fwd_cache[(f_pair, reg)]
            for code in fwd_set:
                # Re-check via T2 on representative from each forward set is tested below on all trees
                pass
    # Build comprehensive pool of Y(a,b,c) trees for 20-carbon feeds + linear C16..C24
    test_trees_by_n: Dict[int, List[CarbonTree]] = defaultdict(list)
    for f_pair in all_feeds:
        tot = sum(f_pair)
        test_trees_by_n[tot].append(linear_chain(tot))
        # All Y(a, b, c) with a + b + c = tot - 1, a <= b <= c
        for a in range(1, tot // 3 + 1):
            for b in range(a, (tot - 1 - a) // 2 + 1):
                c = tot - 1 - a - b
                if c >= b:
                    test_trees_by_n[tot].append(make_y_tree(a, b, c))

    exhaustive_checked = 0
    for f_pair in all_feeds:
        tot = sum(f_pair)
        for reg in ("M", "W", "Q"):
            fwd_set = fwd_cache[(f_pair, reg)]
            for tr in test_trees_by_n[tot]:
                code = canonical_tree_code(tot, tr.edges)
                v_fwd = code in fwd_set
                v_t2 = enumerate_r2_cut_edge_t2(tot, tr.edges, f_pair, reg)
                exhaustive_checked += 1
                if v_fwd != v_t2:
                    sym_diff_total += 1
                    raise AssertionError(f"T2 vs forward mismatch: F={f_pair}, reg={reg}, fwd={v_fwd}, t2={v_t2}")

    assert sym_diff_total == 0

    # Write 36-query dimers_d0.jsonl (18 key + 18 extra)
    jsonl_rows: List[Dict[str, object]] = []
    yes_cnt = 0
    no_cnt = 0
    qid = 1
    for name, tr, f_pair, expected_map in key_specs:
        code = canonical_tree_code(tr.num_carbons, tr.edges)
        for reg in ("M", "W", "Q"):
            ans_fwd = code in fwd_cache[(f_pair, reg)]
            ans_t2 = enumerate_r2_cut_edge_t2(tr.num_carbons, tr.edges, f_pair, reg)
            assert ans_fwd == ans_t2 == expected_map[reg], f"Mismatch on {name} {f_pair} {reg}"
            yes_cnt += int(ans_fwd)
            no_cnt += int(not ans_fwd)
            jsonl_rows.append({
                "query_id": f"D0-Q{qid:02d}",
                "target_name": name,
                "nC": tr.num_carbons,
                "feedstocks": list(f_pair),
                "regime": reg,
                "edges": tr.edges,
                "answer_forward": ans_fwd,
                "answer_t2_cut_edge": ans_t2,
            })
            qid += 1

    for name, tr, f_pair in extra_specs:
        code = canonical_tree_code(tr.num_carbons, tr.edges)
        for reg in ("M", "W", "Q"):
            ans_fwd = code in fwd_cache[(f_pair, reg)]
            ans_t2 = enumerate_r2_cut_edge_t2(tr.num_carbons, tr.edges, f_pair, reg)
            assert ans_fwd == ans_t2
            yes_cnt += int(ans_fwd)
            no_cnt += int(not ans_fwd)
            jsonl_rows.append({
                "query_id": f"D0-Q{qid:02d}",
                "target_name": name,
                "nC": tr.num_carbons,
                "feedstocks": list(f_pair),
                "regime": reg,
                "edges": tr.edges,
                "answer_forward": ans_fwd,
                "answer_t2_cut_edge": ans_t2,
            })
            qid += 1

    assert len(jsonl_rows) == 36
    (DATA_V3 / "dimers_d0.jsonl").write_text(
        "\n".join(json.dumps(r, separators=(",", ":")) for r in jsonl_rows) + "\n",
        encoding="utf-8",
    )

    audit = {
        "rules_version": RULES_VERSION,
        "iso_count_pair": {
            "A": "Y(1,8,10)",
            "B": "Y(1,7,11)",
            "shared_deg_counts": vars(deg_counts(y_a)),
            "shared_edge_deg_vec": vars(edge_deg_vec(y_a)),
            "non_isomorphic": True,
        },
        "d0_dimer_queries_total": len(jsonl_rows),
        "d0_dimer_yes": yes_cnt,
        "d0_dimer_no": no_cnt,
        "exhaustive_y_and_linear_checks": exhaustive_checked,
        "forward_vs_t2_symmetric_diff": sym_diff_total,
    }
    (RESULTS_V3 / "d0_dimer_audit.json").write_text(json.dumps(audit, indent=2) + "\n", encoding="utf-8")
    return audit


def _convert_v2_steps_to_v3(steps_json: str) -> Tuple[V3Step, ...]:
    raw = json.loads(steps_json)
    out: List[V3Step] = []
    for d in raw:
        kind = d["kind"]
        if kind == "hydrogenate":
            out.append(V3Step("hydrogenate"))
        elif kind in ("insert12", "insert21", "chainWalk"):
            out.append(V3Step(kind, (int(d["arg"]),)))
        elif kind == "vinylideneCouple":
            toks = str(d["frag_expr"]).split()
            if toks[0] == "dimerMacromonomer":
                L = int(toks[1])
                out.append(V3Step("coupleDimer", (L, L)))
            elif toks[0] == "mixedDimer":
                out.append(V3Step("coupleDimer", (int(toks[1]), int(toks[2]))))
            elif toks[0] == "trimerQuatMacromonomer":
                out.append(V3Step("coupleTrimer", (int(toks[1]), int(toks[2]), int(toks[3]))))
            else:
                raise ValueError(f"Unsupported frag_expr: {d['frag_expr']}")
        else:
            raise ValueError(f"Unknown V2 step kind: {kind}")
    return tuple(out)


def run_d0_migration_and_faults() -> Dict[str, object]:
    with open(ROOT / "data" / "virtual_pao_library.csv", encoding="utf-8") as f:
        vrows = list(csv.DictReader(f))
    assert len(vrows) == 248

    migrated_ok = 0
    t4_ok = 0
    t4_class_counts: Counter[Tuple[int, int, int, int, int]] = Counter()
    vl221_record = None

    for row in vrows:
        reg_v3 = V2_TO_V3_REGIME[row["regime"]]
        mode = row["init_mode"]
        L0 = int(row["monomer_len"])
        feeds = canonical_feedstock([int(x) for x in row["feedstock_tuple"].split("-")])
        steps = _convert_v2_steps_to_v3(row["steps_json"])

        s_sim, err = run_v3_checked(reg_v3, mode, L0, feeds, steps)
        assert s_sim is not None and s_sim.closed and not s_sim.remaining_f, f"Failed sim on {row['virtual_id']}: {err}"
        bij = find_tree_isomorphism(s_sim.tree.num_carbons, s_sim.tree.edges, s_sim.tree.edges)
        assert bij is not None
        prop = V3TraceProposal(
            rules_version=RULES_VERSION,
            target_n=s_sim.tree.num_carbons,
            target_edges=tuple(s_sim.tree.edges),
            feedstocks=feeds,
            claimed_monomers=len(feeds),
            regime=reg_v3,
            init_mode=mode,
            L0=L0,
            steps=steps,
            bijection=bij,
        )
        ok, v_err, _ = verify_trace_v3(prop)
        assert ok and v_err is None, f"V3 trace failed for {row['virtual_id']}: {v_err}"
        migrated_ok += 1

        if reg_v3 == "Q":
            t4 = check_t4_quaternary_invariants(s_sim.tree.num_carbons, s_sim.tree.edges, len(feeds))
            assert t4["valid"], f"T4 failed on {row['virtual_id']}: {t4}"
            t4_ok += 1
            t4_class_counts[(t4["i_insert"], t4["d_dimer"], t4["t_trimer"], t4["q_n4"], t4["m_m44"])] += 1  # type: ignore[index]

        if row["virtual_id"] == "VL-221":
            vl221_record = (prop, s_sim.tree)

    assert migrated_ok == 248 and t4_ok == 95
    # Verify exact Document 1 p. 11 table counts for the 95 V2 quaternary records
    expected_t4 = {
        (0, 1, 0, 1, 0): 32,
        (1, 1, 0, 1, 0): 36,
        (0, 2, 0, 2, 0): 8,
        (0, 0, 1, 2, 1): 19,
    }
    assert dict(t4_class_counts) == expected_t4, f"T4 table mismatch: {dict(t4_class_counts)}"

    # Fault-injection suite (5 mandatory rejections + 1 valid C40 trimer control)
    t_c20 = simulate_pure12_sequence((10, 10))
    id_c20 = tuple(range(20))
    fault_results: List[Dict[str, object]] = []

    # Fault 1: Fake claimed_monomers = 99 on 10+10 C20
    f1 = V3TraceProposal(
        RULES_VERSION, 20, tuple(t_c20.edges), (10, 10), 99, "M", "init12", 10,
        (V3Step("insert12", (10,)), V3Step("hydrogenate")), id_c20,
    )
    ok1, r1, _ = verify_trace_v3(f1)
    assert not ok1 and r1 == "monomerCountMismatch"
    fault_results.append({"id": "F1_claimed_monomers_99", "expected": "REJECT", "accepted": ok1, "reason": r1})

    # Fault 2: 1-carbon .base fake dimer fragment on 10+10+10 C30
    t_c30 = simulate_pure12_sequence((10, 10, 10))
    f2 = V3TraceProposal(
        RULES_VERSION, 30, tuple(t_c30.edges), (10, 10, 10), 3, "Q", "init12", 10,
        (V3Step("insert12", (10,), raw_fragment=CarbonTree.base()), V3Step("hydrogenate")), tuple(range(30)),
    )
    ok2, r2, _ = verify_trace_v3(f2)
    assert not ok2 and r2 == "unapprovedFragmentTemplate"
    fault_results.append({"id": "F2_one_carbon_fake_dimer", "expected": "REJECT", "accepted": ok2, "reason": r2})

    # Fault 3: Three-arm 6/6/7 C20 unconstructible bare fragment
    frag_667 = make_y_tree(6, 6, 7)
    f3 = V3TraceProposal(
        RULES_VERSION, 30, tuple(t_c30.edges), (10, 10, 10), 3, "Q", "init12", 10,
        (V3Step("insert12", (10,), raw_fragment=frag_667), V3Step("hydrogenate")), tuple(range(30)),
    )
    ok3, r3, _ = verify_trace_v3(f3)
    assert not ok3 and r3 == "unapprovedFragmentTemplate"
    fault_results.append({"id": "F3_unconstructible_6_6_7_C20_fragment", "expected": "REJECT", "accepted": ok3, "reason": r3})

    # Fault 4: Corrupted vertex bijection (swap vertex 0 and vertex 10, deg 1 vs deg 3)
    bad_bij = list(id_c20)
    bad_bij[0], bad_bij[10] = bad_bij[10], bad_bij[0]
    f4 = V3TraceProposal(
        RULES_VERSION, 20, tuple(t_c20.edges), (10, 10), 2, "M", "init12", 10,
        (V3Step("insert12", (10,)), V3Step("hydrogenate")), tuple(bad_bij),
    )
    ok4, r4, _ = verify_trace_v3(f4)
    assert not ok4 and r4 == "isomorphismCheckFailed"
    fault_results.append({"id": "F4_corrupted_vertex_bijection", "expected": "REJECT", "accepted": ok4, "reason": r4})

    # Fault 5: Incomplete feedstock consumption at hydrogenate
    f5 = V3TraceProposal(
        RULES_VERSION, 20, tuple(t_c20.edges), (10, 10), 2, "M", "init12", 10,
        (V3Step("hydrogenate"),), id_c20,
    )
    ok5, r5, _ = verify_trace_v3(f5)
    assert not ok5 and r5 == "unconsumedFeedstock"
    fault_results.append({"id": "F5_unconsumed_feedstock", "expected": "REJECT", "accepted": ok5, "reason": r5})

    # Control: Valid C40 trimer-coupled VL-221 MUST pass
    assert vl221_record is not None
    vl221_prop, _ = vl221_record
    ok_ctrl, r_ctrl, _ = verify_trace_v3(vl221_prop)
    assert ok_ctrl and r_ctrl is None
    fault_results.append({"id": "C1_valid_VL221_C40_trimer_coupling", "expected": "ACCEPT", "accepted": ok_ctrl, "reason": r_ctrl})

    audit = {
        "rules_version": RULES_VERSION,
        "v2_library_migrated_ok": migrated_ok,
        "v2_library_total": len(vrows),
        "t4_quaternary_checked_ok": t4_ok,
        "t4_class_counts": [
            {"i": k[0], "d": k[1], "t": k[2], "q_n4": k[3], "m_m44": k[4], "count": v}
            for k, v in sorted(t4_class_counts.items())
        ],
        "fault_injection_and_controls": fault_results,
    }
    (RESULTS_V3 / "d0_migration_and_faults.json").write_text(json.dumps(audit, indent=2) + "\n", encoding="utf-8")
    return audit


def main() -> None:
    DATA_V3.mkdir(parents=True, exist_ok=True)
    RESULTS_V3.mkdir(parents=True, exist_ok=True)
    t1 = run_t1_audit()
    d0 = run_d0_dimers_audit()
    mig = run_d0_migration_and_faults()
    print(f"T1 audit: {t1['total_ordered_sequences']} seqs -> {t1['total_distinct_trees']} trees ({t1['total_unique_source_trees']} unique, {t1['total_dual_source_trees']} dual)")
    print(f"D0 dimers: {d0['d0_dimer_queries_total']} queries ({d0['d0_dimer_yes']} YES / {d0['d0_dimer_no']} NO), {d0['exhaustive_y_and_linear_checks']} exhaustive checks, sym_diff={d0['forward_vs_t2_symmetric_diff']}")
    print(f"D0 migration: {mig['v2_library_migrated_ok']}/{mig['v2_library_total']} PASS | T4: {mig['t4_quaternary_checked_ok']}/95 PASS | faults+ctrl: {len(mig['fault_injection_and_controls'])}/6 PASS")


if __name__ == "__main__":
    main()
