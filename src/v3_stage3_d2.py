"""V3 Stage 3 Step 2: Frozen D2 120-target blind benchmark & B0/B1/B2 ablation.

Constructs a strictly isolated 120-target-tree benchmark (`data/v3/d2_blind_120.jsonl`):
  - Every feedstock F draws from {8, 10, 12, 14} with r in {4, 5} and ALWAYS contains 14.
  - Zero canonical AHU tree overlap with D0, D1 (all 48 sets), or D3.
  - Exact stratified quotas:
      * M: 20 positive + 20 negative (>= 12 hard negatives passing B0)
      * W: 20 positive + 20 negative (>= 14 hard negatives passing B0)
      * Q: 20 positive (>= 12 with n4 >= 1, incl. both dimer and trimer templates)
           + 20 negative (>= 14 hard negatives passing B0: >= 8 T4-violating + >= 6 T4-passing)
  - Every positive is verified with `verify_trace_v3`; negative-truth provenance is explicitly
    mixed (`48` labeled via exact `T1`/`T2`/`T4` exclusion criteria overlapping `B2`, `8` `W`
    negatives labeled via unpruned reverse search `B1`, and `4` `q_neg_broken_dimer_arm` negatives
    labeled via `B2` itself). `D2` is therefore a **biased synthetic stress test**; agreements
    across `B1`/`B2` must NOT be reported as independent ground-truth error rates.

Runs:
  - 12-query dev preflight (2 pos + 2 neg per regime)
  - Full 120-query single-threaded interleaved evaluation (max_expansions=100_000, timeout_s=5.0)
    across: B0, B1, B2, B2_no_T1, B2_no_T2, B2_no_T4, B1_fwd.
  - Stratified (regime, truth) group-paired bootstrap (2,000 resamples, seed 20261227).

Outputs:
  - data/v3/d2_blind_120.jsonl
  - data/v3/d2_blind_manifest.json
  - results/v3/d2_blind_per_query.csv
  - results/v3/d2_ablation_summary.json
  - results/v3/d2_ablation_table.csv
"""

from __future__ import annotations

import csv
import hashlib
import itertools
import json
import pathlib
import random
import sys
import time
import tracemalloc
from collections import Counter
from typing import Dict, List, Optional, Sequence, Set, Tuple

import numpy as np
from rdkit import Chem

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from v3_rules import (  # noqa: E402
    RULES_VERSION,
    V3Step,
    V3TraceProposal,
    canonical_feedstock,
    canonical_tree_code,
    check_t4_quaternary_invariants,
    decode_pure12_sequences,
    edges_to_adj,
    find_tree_isomorphism,
    init_v3,
    simulate_pure12_sequence,
    step_v3_checked,
    verify_trace_v3,
)
from v3_search import (  # noqa: E402
    check_t2_equal_len_w,
    enumerate_forward_d1,
    solve_forward_bfs,
    solve_v3_query,
)
from verichem_mirror import CarbonTree, linear_chain  # noqa: E402

SEED = 20261227
DATA_V3 = ROOT / "data" / "v3"
RESULTS_V3 = ROOT / "results" / "v3"
MAX_EXPANSIONS = 100_000
TIMEOUT_S = 5.0
BOOTSTRAP_RESAMPLES = 2_000

CONFIGS: List[Tuple[str, Dict[str, object]]] = [
    ("B0", {"kind": "solver", "mode": "B0", "use_t1": False, "use_t2": False, "use_t4": False}),
    ("B1", {"kind": "solver", "mode": "B1", "use_t1": False, "use_t2": False, "use_t4": False}),
    ("B2", {"kind": "solver", "mode": "B2", "use_t1": True, "use_t2": True, "use_t4": True}),
    ("B2_no_T1", {"kind": "solver", "mode": "B2", "use_t1": False, "use_t2": True, "use_t4": True}),
    ("B2_no_T2", {"kind": "solver", "mode": "B2", "use_t1": True, "use_t2": False, "use_t4": True}),
    ("B2_no_T4", {"kind": "solver", "mode": "B2", "use_t1": True, "use_t2": True, "use_t4": False}),
    ("B1_fwd", {"kind": "fwd"}),
]


def _smiles_to_canon_code(smiles: str) -> Optional[str]:
    mol = Chem.MolFromSmiles(smiles)
    if mol is None:
        return None
    n = mol.GetNumAtoms()
    edges = []
    for b in mol.GetBonds():
        u, v = b.GetBeginAtomIdx(), b.GetEndAtomIdx()
        edges.append((max(u, v), min(u, v)))
    if edges_to_adj(n, edges) is None:
        return None
    return canonical_tree_code(n, edges)


def collect_forbidden_codes() -> Tuple[Set[str], Dict[str, int]]:
    """Gather all canonical AHU tree codes from D0, D1 (all 48 sets), and D3."""
    forb: Set[str] = set()
    counts: Dict[str, int] = {}

    # D0: dimers_d0.jsonl
    c_d0 = 0
    for line in (DATA_V3 / "dimers_d0.jsonl").read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        obj = json.loads(line)
        code = canonical_tree_code(obj["nC"], [tuple(e) for e in obj["edges"]])
        forb.add(code)
        c_d0 += 1
    counts["d0_dimers"] = c_d0

    # D0: t1_360_sequences.csv
    c_t1 = 0
    with (DATA_V3 / "t1_360_sequences.csv").open(encoding="utf-8") as fh:
        for row in csv.DictReader(fh):
            seq = tuple(int(x) for x in row["sequence"].split("-"))
            t = simulate_pure12_sequence(seq)
            forb.add(canonical_tree_code(t.num_carbons, t.edges))
            c_t1 += 1
    counts["d0_t1_360"] = c_t1

    # D0: virtual_pao_library.csv
    c_vl = 0
    with (ROOT / "data" / "virtual_pao_library.csv").open(encoding="utf-8") as fh:
        for row in csv.DictReader(fh):
            sm = row.get("canonical_smiles") or row.get("smiles")
            if sm:
                cc = _smiles_to_canon_code(sm)
                if cc:
                    forb.add(cc)
                    c_vl += 1
    counts["d0_virtual_lib"] = c_vl

    # D1: 48 sets from {8,10,12}, r in {2,3}
    d1_codes: Set[str] = set()
    for r in (2, 3):
        for ms in itertools.combinations_with_replacement((8, 10, 12), r):
            for reg in ("M", "W", "Q"):
                d1_codes.update(enumerate_forward_d1(ms, reg).keys())
    forb.update(d1_codes)
    counts["d1_48sets_unique"] = len(d1_codes)

    # D3: Grade-A literature structures
    c_d3 = 0
    with (DATA_V3 / "d3_literature_structures.csv").open(encoding="utf-8") as fh:
        for row in csv.DictReader(fh):
            sm = row.get("canonical_smiles", "").strip()
            if sm:
                cc = _smiles_to_canon_code(sm)
                if cc:
                    forb.add(cc)
                    c_d3 += 1
    counts["d3_grade_a"] = c_d3
    counts["total_forbidden_unique"] = len(forb)
    return forb, counts


def _make_c14_feedstocks() -> Tuple[List[Tuple[int, ...]], List[Tuple[int, ...]]]:
    """All feedstocks from {8, 10, 12, 14} with r in {4, 5} containing at least one 14."""
    r4 = [ms for ms in itertools.combinations_with_replacement((8, 10, 12, 14), 4) if 14 in ms]
    r5 = [ms for ms in itertools.combinations_with_replacement((8, 10, 12, 14), 5) if 14 in ms]
    return r4, r5


def _relabel_tree(t: CarbonTree, rng: random.Random) -> Tuple[int, List[Tuple[int, int]]]:
    n = t.num_carbons
    perm = list(range(n))
    rng.shuffle(perm)
    edges = [(max(perm[u], perm[v]), min(perm[u], perm[v])) for u, v in t.edges]
    rng.shuffle(edges)
    return n, edges


def _run_random_w_tree(feedstock: Tuple[int, ...], rng: random.Random, *, require_non_m: bool = True) -> Optional[Tuple[CarbonTree, str, int, List[V3Step]]]:
    seq = list(feedstock)
    rng.shuffle(seq)
    mode = rng.choice(("init12", "init21"))
    s = init_v3("W", mode, seq[0], feedstock)
    if s is None:
        return None
    steps: List[V3Step] = []
    for L in seq[1:]:
        valid_u = [u for u in range(s.tree.num_carbons) if s.tree.deg(u) <= 2]
        u = rng.choice(valid_u)
        if u != s.metal_site:
            op_w = V3Step("chainWalk", (u,))
            s2, err = step_v3_checked(s, op_w)
            if s2 is None or err is not None:
                return None
            s = s2
            steps.append(op_w)
        kind = rng.choice(("insert12", "insert21"))
        op_i = V3Step(kind, (L,))
        s2, err = step_v3_checked(s, op_i)
        if s2 is None or err is not None:
            return None
        s = s2
        steps.append(op_i)
    op_h = V3Step("hydrogenate")
    s2, err = step_v3_checked(s, op_h)
    if s2 is None or err is not None:
        return None
    s = s2
    steps.append(op_h)
    if require_non_m:
        seqs = decode_pure12_sequences(s.tree.num_carbons, s.tree.edges, alphabet=sorted(set(feedstock)))
        if any(canonical_feedstock(sq) == canonical_feedstock(feedstock) for sq in seqs):
            return None
    return s.tree, mode, seq[0], steps


def _run_random_q_tree(
    feedstock: Tuple[int, ...],
    rng: random.Random,
    template_kind: str,  # "dimer_once" | "dimer_twice" | "trimer_once"
) -> Optional[Tuple[CarbonTree, str, int, List[V3Step]]]:
    r = len(feedstock)
    seq = list(feedstock)
    rng.shuffle(seq)
    mode = rng.choice(("init12", "init21"))
    s = init_v3("Q", mode, seq[0], feedstock)
    if s is None:
        return None
    steps: List[V3Step] = []
    rem = seq[1:]

    def _walk_and_step(op: V3Step, allow_deg3: bool = False) -> bool:
        nonlocal s
        max_d = 3 if (allow_deg3 and s.used_monomers > 1) else 2
        valid_u = [u for u in range(s.tree.num_carbons) if s.tree.deg(u) <= max_d]
        if not valid_u:
            return False
        u = rng.choice(valid_u)
        if u != s.metal_site:
            op_w = V3Step("chainWalk", (u,))
            s2, err = step_v3_checked(s, op_w)
            if s2 is None or err is not None:
                return False
            s = s2
            steps.append(op_w)
        s2, err = step_v3_checked(s, op)
        if s2 is None or err is not None:
            return False
        s = s2
        steps.append(op)
        return True

    if template_kind == "trimer_once":
        if len(rem) < 3:
            return None
        if not _walk_and_step(V3Step("coupleTrimer", (rem[0], rem[1], rem[2])), allow_deg3=True):
            return None
        rem = rem[3:]
    elif template_kind == "dimer_once":
        if len(rem) < 2:
            return None
        if not _walk_and_step(V3Step("coupleDimer", (rem[0], rem[1])), allow_deg3=True):
            return None
        rem = rem[2:]
    elif template_kind == "dimer_twice":
        if r < 5 or len(rem) < 4:
            return None
        if not _walk_and_step(V3Step("coupleDimer", (rem[0], rem[1])), allow_deg3=True):
            return None
        if not _walk_and_step(V3Step("coupleDimer", (rem[2], rem[3])), allow_deg3=True):
            return None
        rem = rem[4:]
    else:
        return None

    for L in rem:
        if not _walk_and_step(V3Step(rng.choice(("insert12", "insert21")), (L,)), allow_deg3=False):
            return None

    op_h = V3Step("hydrogenate")
    s2, err = step_v3_checked(s, op_h)
    if s2 is None or err is not None:
        return None
    s = s2
    steps.append(op_h)
    return s.tree, mode, seq[0], steps


def _build_t4_violating_tree(n: int, r: int, subtype: str, rng: random.Random) -> Optional[CarbonTree]:
    """Build valid alkane tree of n carbons with n4 <= r-2 & m44 <= r-3 (passes B0)
    that strictly VIOLATES T4!
    """
    if subtype == "neg_insert_r4":
        # r=4, q=2, m=0 -> i = 4-1-4+0 = -1 (passes B0 q <= 2!)
        if r != 4:
            return None
        spine = n - 4
        t = linear_chain(spine)
        p1, p2 = sorted(rng.sample(range(2, spine - 2), 2))
        if abs(p1 - p2) <= 1:
            p2 = min(spine - 2, p1 + 3)
        if abs(p1 - p2) <= 1:
            return None
        t = t.attach(p1).attach(p1).attach(p2).attach(p2)
    elif subtype == "neg_insert_r5":
        # r=5, q=3, m=1 -> i = 5-1-6+1 = -1 (passes B0 q<=3, m<=2!)
        if r != 5:
            return None
        spine = n - 6
        t = linear_chain(spine)
        p1 = rng.randint(2, spine // 2 - 2)
        p2 = p1 + 1
        p3 = rng.randint(p2 + 3, spine - 3)
        t = t.attach(p1).attach(p1).attach(p2).attach(p2).attach(p3).attach(p3)
    elif subtype == "neg_dimer_r5":
        # r=5, q=3, m=2 (path of 3 adjacent deg-4 vertices!) -> d = q-2m = -1, ind_deg = 2 (passes B0 q<=3, m<=2!)
        if r != 5:
            return None
        spine = n - 6
        t = linear_chain(spine)
        p = rng.randint(2, spine - 5)
        for qv in (p, p + 1, p + 2):
            t = t.attach(qv).attach(qv)
    elif subtype == "ind_deg2_r5":
        # Same as neg_dimer_r5 with spaced methyls
        if r != 5:
            return None
        spine = n - 6
        t = linear_chain(spine)
        p = rng.randint(3, spine - 6)
        for qv in (p, p + 1, p + 2):
            t = t.attach(qv).attach(qv)
    else:
        return None
    if t.num_carbons != n or edges_to_adj(n, t.edges) is None:
        return None
    t4 = check_t4_quaternary_invariants(n, t.edges, r)
    if t4["valid"]:
        return None
    return t


def _build_arm_perturbed_w_neg(n: int, feedstock: Tuple[int, ...], rng: random.Random) -> Optional[CarbonTree]:
    """Build a degree<=3 alkane tree of size n that passes B0 and is unreachable under W."""
    # For homogeneous (L,...,L), move 1 methyl so no edge splits by L; for mixed, build star/Y with odd arms.
    if len(set(feedstock)) == 1:
        L = feedstock[0]
        # Build Y(1, a, b) or multi-branch with arm lengths coprime to L
        for _ in range(25):
            # Start from linear chain (n - 3) and attach 3 methyls at prime-spaced sites
            spine = n - 3
            t = linear_chain(spine)
            c1 = rng.choice([1, 2, 3])
            c2 = rng.randint(c1 + 2, spine // 2)
            c3 = rng.randint(c2 + 2, spine - 3)
            t = t.attach(c1).attach(c2).attach(c3)
            if t.num_carbons == n and not check_t2_equal_len_w(n, t.edges, len(feedstock), L):
                return t
        return None
    # Mixed feedstock: build tree with a tiny degree-3 hub having 3 short non-matching arms
    spine = n - 2
    t = linear_chain(spine)
    # Attach 2 methyls at positions 1 and 2 (creates a branch block of size 5 or 3 that breaks exact peeling)
    p1 = rng.choice([1, 2, 3])
    p2 = p1 + rng.choice([1, 2])
    if p2 >= spine - 1:
        return None
    t = t.attach(p1).attach(p2)
    return t if t.num_carbons == n and edges_to_adj(n, t.edges) is not None else None


def build_d2_benchmark(rng: random.Random, forbidden: Set[str]) -> List[Dict[str, object]]:
    r4_list, r5_list = _make_c14_feedstocks()
    all_fs = r4_list + r5_list
    used_codes: Set[str] = set(forbidden)
    records: List[Dict[str, object]] = []

    def _add_record(
        idx: int,
        regime: str,
        truth: str,
        feedstock: Tuple[int, ...],
        t: CarbonTree,
        sub_tag: str,
        truth_source: str,
        b0_pass: bool,
        pos_cert_ok: Optional[bool] = None,
    ) -> bool:
        code = canonical_tree_code(t.num_carbons, t.edges)
        if code in used_codes:
            return False
        used_codes.add(code)
        n, edges = _relabel_tree(t, rng)
        rec = {
            "query_id": f"D2-{idx:03d}",
            "group_id": f"G-{idx:03d}",
            "rules_version": RULES_VERSION,
            "regime": regime,
            "truth": truth,
            "sub_tag": sub_tag,
            "feedstock": list(feedstock),
            "r": len(feedstock),
            "nC": n,
            "edges": [list(e) for e in edges],
            "canonical_code": code,
            "b0_passes_screen": b0_pass,
            "truth_source": truth_source,
            "pos_cert_verified": pos_cert_ok,
        }
        records.append(rec)
        return True

    q_idx = 1

    # ---- 1) M: 20 positive (new C14 ordered sequences) ----
    m_pos = 0
    for _ in range(2000):
        if m_pos >= 20:
            break
        F = rng.choice(all_fs)
        seq = list(F)
        rng.shuffle(seq)
        t = simulate_pure12_sequence(seq)
        steps = [V3Step("insert12", (L,)) for L in seq[1:]] + [V3Step("hydrogenate")]
        bij = find_tree_isomorphism(t.num_carbons, t.edges, t.edges)
        assert bij is not None
        prop = V3TraceProposal(RULES_VERSION, t.num_carbons, tuple(t.edges), F, len(F), "M", "init12", seq[0], tuple(steps), bij)
        ok, _, _ = verify_trace_v3(prop)
        assert ok
        if _add_record(q_idx, "M", "YES", F, t, "m_pure12_c14", "verified_forward_trace", True, True):
            m_pos += 1
            q_idx += 1
    assert m_pos == 20, f"m_pos={m_pos}"

    # ---- 2) M: 20 negative (all hard negatives passing B0: W \ M with n4=0!) ----
    m_neg = 0
    for _ in range(5000):
        if m_neg >= 20:
            break
        F = rng.choice(all_fs)
        got = _run_random_w_tree(F, rng, require_non_m=True)
        if got is None:
            continue
        t, _, _, _ = got
        # Confirm via exact T1 decoder that no permutation of F produces t under M
        seqs = decode_pure12_sequences(t.num_carbons, t.edges, alphabet=sorted(set(F)))
        if any(canonical_feedstock(sq) == F for sq in seqs):
            continue
        if _add_record(q_idx, "M", "NO", F, t, "m_hard_w_minus_m", "t1_exact_nonmember", True, None):
            m_neg += 1
            q_idx += 1
    assert m_neg == 20, f"m_neg={m_neg}"

    # ---- 3) W: 20 positive (mix of homo C14 and mixed C14 feedstocks) ----
    w_pos = 0
    w_homo_fs = [(14, 14, 14, 14), (14, 14, 14, 14, 14)]
    for _ in range(4000):
        if w_pos >= 20:
            break
        F = w_homo_fs[w_pos % 2] if w_pos < 8 else rng.choice(all_fs)
        got = _run_random_w_tree(F, rng, require_non_m=(w_pos >= 4))
        if got is None:
            continue
        t, mode, L0, steps = got
        bij = find_tree_isomorphism(t.num_carbons, t.edges, t.edges)
        assert bij is not None
        prop = V3TraceProposal(RULES_VERSION, t.num_carbons, tuple(t.edges), F, len(F), "W", mode, L0, tuple(steps), bij)
        ok, _, _ = verify_trace_v3(prop)
        assert ok
        sub = "w_pos_homo_c14" if len(set(F)) == 1 else "w_pos_mixed_c14"
        if _add_record(q_idx, "W", "YES", F, t, sub, "verified_forward_trace", True, True):
            w_pos += 1
            q_idx += 1
    assert w_pos == 20, f"w_pos={w_pos}"

    # ---- 4) W: 20 negative (all hard negatives passing B0: >=10 homo T2-fail + mixed W-unreach) ----
    w_neg = 0
    for _ in range(6000):
        if w_neg >= 20:
            break
        if w_neg < 12:
            F = w_homo_fs[w_neg % 2]
            t = _build_arm_perturbed_w_neg(sum(F), F, rng)
            if t is None:
                continue
            if check_t2_equal_len_w(t.num_carbons, t.edges, len(F), 14):
                continue
            src = "t2_equal_len_exact_exclusion"
            sub = "w_neg_homo_t2_fail"
        else:
            F = rng.choice(all_fs)
            if len(set(F)) == 1:
                continue
            t = _build_arm_perturbed_w_neg(sum(F), F, rng)
            if t is None:
                continue
            # Double-check with oracle (unpruned B1 generous limit)
            ores = solve_v3_query(
                t.num_carbons, t.edges, F, "W",
                mode="B1", use_t1=False, use_t2=False, use_t4=False,
                max_expansions=500_000, timeout_s=10.0,
            )
            if ores.verdict != "NO":
                continue
            src = "oracle_reverse_exhaustive_no"
            sub = "w_neg_mixed_arm_perturbed"
        if _add_record(q_idx, "W", "NO", F, t, sub, src, True, None):
            w_neg += 1
            q_idx += 1
    assert w_neg == 20, f"w_neg={w_neg}"

    # ---- 5) Q: 20 positive (6 dimer_once, 6 dimer_twice r=5, 6 trimer_once, 2 W-in-Q no-quat) ----
    q_pos = 0
    q_plan = (
        ["dimer_once"] * 6
        + ["dimer_twice"] * 6
        + ["trimer_once"] * 6
        + ["no_quat"] * 2
    )
    for tkind in q_plan:
        added = False
        for _ in range(3000):
            if tkind == "dimer_twice":
                F = rng.choice(r5_list)
            else:
                F = rng.choice(all_fs)
            if tkind == "no_quat":
                got = _run_random_w_tree(F, rng, require_non_m=True)
            else:
                got = _run_random_q_tree(F, rng, tkind)
            if got is None:
                continue
            t, mode, L0, steps = got
            bij = find_tree_isomorphism(t.num_carbons, t.edges, t.edges)
            assert bij is not None
            prop = V3TraceProposal(RULES_VERSION, t.num_carbons, tuple(t.edges), F, len(F), "Q", mode, L0, tuple(steps), bij)
            ok, _, _ = verify_trace_v3(prop)
            assert ok
            if _add_record(q_idx, "Q", "YES", F, t, f"q_pos_{tkind}", "verified_forward_trace", True, True):
                q_pos += 1
                q_idx += 1
                added = True
                break
        assert added, f"Failed to build Q pos for {tkind}"
    assert q_pos == 20, f"q_pos={q_pos}"

    # ---- 6) Q: 20 negative (12 T4-violating passing B0 + 8 T4-passing arm-perturbed W/Q-unreach) ----
    q_neg = 0
    t4_plan = (
        ["neg_insert_r4"] * 4
        + ["neg_insert_r5"] * 4
        + ["neg_dimer_r5"] * 4
    )
    for sub in t4_plan:
        added = False
        for _ in range(3000):
            F = rng.choice(r4_list if sub.endswith("r4") else r5_list)
            t = _build_t4_violating_tree(sum(F), len(F), sub, rng)
            if t is None:
                continue
            # Ensure passes B0 (n4 <= r-2 and m44 <= r-3)
            degs = [t.deg(v) for v in range(t.num_carbons)]
            n4 = sum(1 for d in degs if d == 4)
            m44 = sum(1 for u, v in t.edges if degs[u] == 4 and degs[v] == 4)
            if n4 > len(F) - 2 or m44 > len(F) - 3:
                continue
            if _add_record(q_idx, "Q", "NO", F, t, f"q_neg_t4_{sub}", "t4_exact_exclusion", True, None):
                q_neg += 1
                q_idx += 1
                added = True
                break
        assert added, f"Failed to build Q T4 neg for {sub}"

    # 8 T4-passing unreachable arm-perturbed trees (n4 == 0 so T4 switches to W/T2, or n4 == 1 broken dimer!)
    for _ in range(6000):
        if q_neg >= 20:
            break
        if q_neg < 16:
            # Homo C14 n4=0 unreachable (passes B0 & T4!)
            F = w_homo_fs[q_neg % 2]
            t = _build_arm_perturbed_w_neg(sum(F), F, rng)
            if t is None or check_t2_equal_len_w(t.num_carbons, t.edges, len(F), 14):
                continue
            src = "t2_in_q_zero_quat_exclusion"
            sub = "q_neg_zero_quat_t2_fail"
        else:
            # Mixed C14 with n4=1 where the 2 small methyls cannot come from mixedDimer(L1, L2) (broken dimer arm!)
            F = rng.choice(r4_list)
            spine = sum(F) - 2
            t = linear_chain(spine)
            # Attach 2 methyls at vertex 2 (creates deg-4 vertex with arms 1, 1, 2, spine-3 -> impossible in mixedDimer since L-2 >= 2!)
            t = t.attach(2).attach(2)
            if t.num_carbons != sum(F) or edges_to_adj(t.num_carbons, t.edges) is None:
                continue
            t4 = check_t4_quaternary_invariants(t.num_carbons, t.edges, len(F))
            if not t4["valid"]:
                continue
            ores = solve_v3_query(
                t.num_carbons, t.edges, F, "Q",
                mode="B2", use_t1=True, use_t2=True, use_t4=True,
                max_expansions=500_000, timeout_s=10.0,
            )
            if ores.verdict != "NO":
                continue
            src = "oracle_reverse_exhaustive_no"
            sub = "q_neg_broken_dimer_arm"
        if _add_record(q_idx, "Q", "NO", F, t, sub, src, True, None):
            q_neg += 1
            q_idx += 1
    assert q_neg == 20, f"q_neg={q_neg}"

    assert len(records) == 120
    return records


def _run_one(cfg_name: str, cfg_spec: Dict[str, object], rec: Dict[str, object]):
    n = int(rec["nC"])
    edges = [tuple(e) for e in rec["edges"]]
    F = tuple(rec["feedstock"])
    reg = str(rec["regime"])
    tracemalloc.start()
    if cfg_spec["kind"] == "fwd":
        res = solve_forward_bfs(n, edges, F, reg, max_expansions=MAX_EXPANSIONS, timeout_s=TIMEOUT_S)
    else:
        res = solve_v3_query(
            n, edges, F, reg,
            mode=str(cfg_spec["mode"]),
            use_t1=bool(cfg_spec["use_t1"]),
            use_t2=bool(cfg_spec["use_t2"]),
            use_t4=bool(cfg_spec["use_t4"]),
            max_expansions=MAX_EXPANSIONS,
            timeout_s=TIMEOUT_S,
        )
    _, peak_bytes = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    return res, peak_bytes / 1024.0


def _stratified_bootstrap_reduction(
    rows_a: List[Dict[str, object]],  # B1 (denominator)
    rows_b: List[Dict[str, object]],  # B2 (numerator)
    metric_key: str,
    n_resamples: int = BOOTSTRAP_RESAMPLES,
    seed: int = SEED,
) -> Dict[str, float]:
    rng = np.random.default_rng(seed)
    by_stratum: Dict[Tuple[str, str], List[int]] = {}
    for i, r in enumerate(rows_a):
        st = (str(r["regime"]), str(r["truth"]))
        by_stratum.setdefault(st, []).append(i)
    a_vals = np.array([float(r[metric_key]) for r in rows_a], dtype=np.float64)
    b_vals = np.array([float(r[metric_key]) for r in rows_b], dtype=np.float64)
    sum_a = float(np.sum(a_vals))
    sum_b = float(np.sum(b_vals))
    point = 1.0 - (sum_b / sum_a) if sum_a > 0 else 0.0
    boots = np.empty(n_resamples, dtype=np.float64)
    for b in range(n_resamples):
        idxs: List[int] = []
        for st_idxs in by_stratum.values():
            pick = rng.choice(st_idxs, size=len(st_idxs), replace=True)
            idxs.extend(int(x) for x in pick)
        sa = float(np.sum(a_vals[idxs]))
        sb = float(np.sum(b_vals[idxs]))
        boots[b] = 1.0 - (sb / sa) if sa > 0 else 0.0
    return {
        "sum_B1": round(sum_a, 6),
        "sum_B2": round(sum_b, 6),
        "point_reduction": round(point, 6),
        "ci95_lo": round(float(np.percentile(boots, 2.5)), 6),
        "ci95_hi": round(float(np.percentile(boots, 97.5)), 6),
    }


def main() -> None:
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    DATA_V3.mkdir(parents=True, exist_ok=True)
    RESULTS_V3.mkdir(parents=True, exist_ok=True)

    print("Collecting forbidden tree codes from D0, D1, D3...", flush=True)
    forbidden, forb_counts = collect_forbidden_codes()
    print(f"  Forbidden unique trees: {len(forbidden)} {forb_counts}", flush=True)

    jsonl_path = DATA_V3 / "d2_blind_120.jsonl"
    manifest_path = DATA_V3 / "d2_blind_manifest.json"
    if jsonl_path.is_file() and manifest_path.is_file():
        print("Loading existing frozen D2 120-target benchmark (SHA-256 verified)...", flush=True)
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        jsonl_text = jsonl_path.read_text(encoding="utf-8")
        sha256 = hashlib.sha256(jsonl_text.encode("utf-8")).hexdigest()
        assert sha256 == manifest["sha256"], "Frozen D2 SHA-256 mismatch!"
        records = [json.loads(ln) for ln in jsonl_text.splitlines() if ln.strip()]
        overlap = sum(1 for r in records if r["canonical_code"] in forbidden)
        assert overlap == 0, f"D2 overlap detected: {overlap}"
    else:
        print("Building frozen D2 120-target blind benchmark...", flush=True)
        records = build_d2_benchmark(rng, forbidden)
        overlap = sum(1 for r in records if r["canonical_code"] in forbidden)
        assert overlap == 0, f"D2 overlap detected: {overlap}"
        jsonl_text = "\n".join(json.dumps(r, separators=(",", ":")) for r in records) + "\n"
        jsonl_path.write_text(jsonl_text, encoding="utf-8")
        sha256 = hashlib.sha256(jsonl_text.encode("utf-8")).hexdigest()
        manifest = {
            "seed": SEED,
            "rules_version": RULES_VERSION,
            "file": "data/v3/d2_blind_120.jsonl",
            "sha256": sha256,
            "total_queries": len(records),
            "unique_canonical_trees": len({r["canonical_code"] for r in records}),
            "overlap_with_d0_d1_d3": overlap,
            "forbidden_counts": forb_counts,
            "counts_by_regime_truth": {
                f"{reg}_{tr}": sum(1 for r in records if r["regime"] == reg and r["truth"] == tr)
                for reg in ("M", "W", "Q")
                for tr in ("YES", "NO")
            },
            "hard_neg_b0_pass_by_regime": {
                reg: sum(1 for r in records if r["regime"] == reg and r["truth"] == "NO" and r["b0_passes_screen"])
                for reg in ("M", "W", "Q")
            },
            "q_pos_with_n4_ge1": sum(1 for r in records if r["regime"] == "Q" and r["truth"] == "YES" and r["sub_tag"] != "q_pos_no_quat"),
        }
        manifest_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(f"  Sealed {jsonl_path.name} SHA256={sha256[:16]}... counts={manifest['counts_by_regime_truth']}", flush=True)

    # 12-query dev preflight (first 2 pos + 2 neg per regime)
    preflight: List[Dict[str, object]] = []
    for reg in ("M", "W", "Q"):
        for tr in ("YES", "NO"):
            preflight.extend([r for r in records if r["regime"] == reg and r["truth"] == tr][:2])
    assert len(preflight) == 12
    pf_t0 = time.perf_counter()
    for rec in preflight:
        for cfg_name, cfg_spec in CONFIGS[:3]:
            res, _ = _run_one(cfg_name, cfg_spec, rec)
            assert res.verdict in (rec["truth"], "UNKNOWN"), f"Preflight WRONG: {cfg_name} {rec['query_id']} {res.verdict} vs {rec['truth']}"
    print(f"  Preflight 12 queries (B0/B1/B2) PASS in {time.perf_counter() - pf_t0:.3f}s", flush=True)

    # Full 120-query single-threaded interleaved evaluation (DO NOT alter frozen 120 queries)
    per_query_rows: List[Dict[str, object]] = []
    by_cfg: Dict[str, List[Dict[str, object]]] = {name: [] for name, _ in CONFIGS}
    b2_certs: List[Dict[str, object]] = []
    wrong_total = 0
    unknown_total = 0
    b2_verified_ok = 0

    for i, rec in enumerate(records):
        # Deterministic interleaved config order
        rot = i % len(CONFIGS)
        order = CONFIGS[rot:] + CONFIGS[:rot]
        for cfg_name, cfg_spec in order:
            res, peak_kb = _run_one(cfg_name, cfg_spec, rec)
            is_def = res.verdict in ("YES", "NO")
            is_wrong = is_def and (res.verdict != rec["truth"])
            if not is_def:
                unknown_total += 1
            if is_wrong:
                wrong_total += 1
                print(
                    f"WRONG ANSWER {cfg_name} {rec['query_id']} reg={rec['regime']} sub={rec['sub_tag']} "
                    f"pred={res.verdict} truth={rec['truth']} cert={res.cert_type}",
                    flush=True,
                )
            if cfg_name == "B2":
                assert res.verify_ok is True, f"B2 cert failed independent check on {rec['query_id']}: {res.verify_error}"
                b2_verified_ok += 1
                b2_certs.append({
                    "query_id": rec["query_id"],
                    "regime": rec["regime"],
                    "truth": rec["truth"],
                    "verdict": res.verdict,
                    "cert_type": res.cert_type,
                    "verify_ok": res.verify_ok,
                    "search_time_s": round(res.search_time_s, 6),
                    "trace_build_time_s": round(res.trace_build_time_s, 6),
                    "verify_time_s": round(res.verify_time_s, 6),
                    "total_time_s": round(res.elapsed_s, 6),
                    "cert": json.loads(res.cert_json),
                })
            pen_exp = res.expansions if is_def else MAX_EXPANSIONS
            pen_time = res.elapsed_s if is_def else TIMEOUT_S
            row = {
                "query_id": rec["query_id"],
                "group_id": rec["group_id"],
                "regime": rec["regime"],
                "truth": rec["truth"],
                "sub_tag": rec["sub_tag"],
                "r": rec["r"],
                "nC": rec["nC"],
                "config": cfg_name,
                "verdict": res.verdict,
                "correct": (not is_wrong) if is_def else None,
                "completed": is_def,
                "wrong": is_wrong,
                "cert_type": res.cert_type,
                "cert_bytes": res.cert_bytes,
                "verify_ok": res.verify_ok,
                "expansions": res.expansions,
                "penalized_expansions": pen_exp,
                "search_time_s": round(res.search_time_s, 6),
                "trace_build_time_s": round(res.trace_build_time_s, 6),
                "verify_time_s": round(res.verify_time_s, 6),
                "elapsed_s": round(res.elapsed_s, 6),
                "penalized_time_s": round(pen_time, 6),
                "peak_kb": round(peak_kb, 2),
                "triggered_rules": ";".join(res.triggered_rules),
                "unknown_reason": res.unknown_reason or "",
            }
            per_query_rows.append(row)
            by_cfg[cfg_name].append(row)
        if (i + 1) % 30 == 0:
            print(f"  Evaluated {i + 1}/120 queries...", flush=True)

    # Sort by_cfg by query_id for exact pairing
    for name in by_cfg:
        by_cfg[name].sort(key=lambda r: str(r["query_id"]))
    b2_certs.sort(key=lambda r: str(r["query_id"]))

    assert wrong_total == 0, f"D2 FAILED: wrong_total={wrong_total}"
    assert b2_verified_ok == len(records)

    # Save full replayable B2 per-query certificates
    cert_path = RESULTS_V3 / "d2_b2_certificates.jsonl"
    cert_path.write_text(
        "\n".join(json.dumps(c, separators=(",", ":")) for c in b2_certs) + "\n",
        encoding="utf-8",
    )

    # Tamper-rejection audit on sampled B2 certificates (YES, short_neg_T1/T2/T4, closed-set)
    from v3_search import verify_v3_certificate
    rec_by_id = {str(r["query_id"]): r for r in records}
    tamper_checks = []
    for ctype_want in ("positive_trace_bijection", "short_neg_T1", "short_neg_T4", "short_neg_T2", "reverse_closed_set_neg"):
        sample = next((c for c in b2_certs if c["cert_type"] == ctype_want), None)
        if sample is None:
            continue
        rec = rec_by_id[str(sample["query_id"])]
        tampered = json.loads(json.dumps(sample["cert"]))
        if ctype_want == "positive_trace_bijection":
            tampered["bijection"][0], tampered["bijection"][1] = tampered["bijection"][1], tampered["bijection"][0]
        elif ctype_want == "short_neg_T1":
            tampered["checked_perms"] = tampered["checked_perms"][:-1]
        elif ctype_want == "short_neg_T4":
            # Claim T4 on a valid Q positive instead
            pos_rec = next(r for r in records if r["regime"] == "Q" and r["truth"] == "YES")
            ok_t, err_t = verify_v3_certificate(int(pos_rec["nC"]), [tuple(e) for e in pos_rec["edges"]], pos_rec["feedstock"], "Q", "NO", json.dumps(tampered))
            tamper_checks.append({"cert_type": ctype_want, "rejected": not ok_t, "reason": err_t})
            continue
        elif ctype_want == "short_neg_T2":
            pos_rec = next(r for r in records if r["regime"] == "W" and r["truth"] == "YES")
            ok_t, err_t = verify_v3_certificate(int(pos_rec["nC"]), [tuple(e) for e in pos_rec["edges"]], pos_rec["feedstock"], "W", "NO", json.dumps(tampered))
            tamper_checks.append({"cert_type": ctype_want, "rejected": not ok_t, "reason": err_t})
            continue
        elif ctype_want == "reverse_closed_set_neg":
            tampered["states"] = tampered["states"][1:]
        ok_t, err_t = verify_v3_certificate(int(rec["nC"]), [tuple(e) for e in rec["edges"]], rec["feedstock"], str(rec["regime"]), str(sample["verdict"]), json.dumps(tampered))
        tamper_checks.append({"cert_type": ctype_want, "rejected": not ok_t, "reason": err_t})
    assert all(tc["rejected"] for tc in tamper_checks), f"Tamper audit failed: {tamper_checks}"

    # Write per-query CSV
    pq_path = RESULTS_V3 / "d2_blind_per_query.csv"
    with pq_path.open("w", newline="", encoding="utf-8") as fh:
        writer = csv.DictWriter(fh, fieldnames=list(per_query_rows[0].keys()))
        writer.writeheader()
        writer.writerows(per_query_rows)

    # Ablation table per config
    ab_rows: List[Dict[str, object]] = []
    for name, _ in CONFIGS:
        rs = by_cfg[name]
        n_comp = sum(1 for r in rs if r["completed"])
        ab_rows.append({
            "config": name,
            "n_queries": len(rs),
            "completed": n_comp,
            "completion_rate": round(n_comp / len(rs), 4),
            "wrong_answers": sum(1 for r in rs if r["wrong"]),
            "sum_real_expansions": int(sum(int(r["expansions"]) for r in rs)),
            "sum_penalized_expansions": int(sum(int(r["penalized_expansions"]) for r in rs)),
            "sum_real_time_s": round(sum(float(r["elapsed_s"]) for r in rs), 4),
            "sum_search_time_s": round(sum(float(r["search_time_s"]) for r in rs), 4),
            "sum_trace_build_time_s": round(sum(float(r["trace_build_time_s"]) for r in rs), 4),
            "sum_verify_time_s": round(sum(float(r["verify_time_s"]) for r in rs), 4),
            "sum_penalized_time_s": round(sum(float(r["penalized_time_s"]) for r in rs), 4),
            "mean_cert_bytes": round(float(np.mean([int(r["cert_bytes"]) for r in rs])), 2),
            "mean_verify_time_ms": round(1000.0 * float(np.mean([float(r["verify_time_s"]) for r in rs])), 4),
            "max_peak_kb": round(max(float(r["peak_kb"]) for r in rs), 2),
        })
    ab_path = RESULTS_V3 / "d2_ablation_table.csv"
    with ab_path.open("w", newline="", encoding="utf-8") as fh:
        writer = csv.DictWriter(fh, fieldnames=list(ab_rows[0].keys()))
        writer.writeheader()
        writer.writerows(ab_rows)

    # Stratified bootstrap comparisons: B2 vs B1
    b1_all = by_cfg["B1"]
    b2_all = by_cfg["B2"]
    exp_red_all = _stratified_bootstrap_reduction(b1_all, b2_all, "penalized_expansions")
    time_red_all = _stratified_bootstrap_reduction(b1_all, b2_all, "penalized_time_s")

    wq_b1 = [r for r in b1_all if r["regime"] in ("W", "Q")]
    wq_b2 = [r for r in b2_all if r["regime"] in ("W", "Q")]
    exp_red_wq = _stratified_bootstrap_reduction(wq_b1, wq_b2, "penalized_expansions")
    time_red_wq = _stratified_bootstrap_reduction(wq_b1, wq_b2, "penalized_time_s")

    per_regime_red = {}
    for reg in ("M", "W", "Q"):
        rb1 = [r for r in b1_all if r["regime"] == reg]
        rb2 = [r for r in b2_all if r["regime"] == reg]
        per_regime_red[reg] = {
            "penalized_expansions": _stratified_bootstrap_reduction(rb1, rb2, "penalized_expansions"),
            "penalized_time_s": _stratified_bootstrap_reduction(rb1, rb2, "penalized_time_s"),
            "b1_completed": sum(1 for r in rb1 if r["completed"]),
            "b2_completed": sum(1 for r in rb2 if r["completed"]),
        }

    # Common completed subset real cost
    common_ids = [
        str(r1["query_id"])
        for r1, r2 in zip(b1_all, b2_all)
        if r1["completed"] and r2["completed"]
    ]
    c_b1 = [r for r in b1_all if str(r["query_id"]) in set(common_ids)]
    c_b2 = [r for r in b2_all if str(r["query_id"]) in set(common_ids)]
    common_exp_b1 = int(sum(int(r["expansions"]) for r in c_b1))
    common_exp_b2 = int(sum(int(r["expansions"]) for r in c_b2))
    common_time_b1 = round(sum(float(r["elapsed_s"]) for r in c_b1), 4)
    common_time_b2 = round(sum(float(r["elapsed_s"]) for r in c_b2), 4)

    # Post-hoc sensitivity analyses (transparent disclosure of T4-targeted & preflight subsets)
    pf_ids = {str(r["query_id"]) for r in preflight}
    t4_neg_ids = {str(r["query_id"]) for r in records if str(r["sub_tag"]).startswith("q_neg_t4_")}
    pos_ids = {str(r["query_id"]) for r in records if r["truth"] == "YES"}
    sensitivity = {
        "excl_12_t4_targeted_neg_108": _stratified_bootstrap_reduction(
            [r for r in b1_all if str(r["query_id"]) not in t4_neg_ids],
            [r for r in b2_all if str(r["query_id"]) not in t4_neg_ids],
            "penalized_expansions",
        ),
        "excl_12_preflight_108": _stratified_bootstrap_reduction(
            [r for r in b1_all if str(r["query_id"]) not in pf_ids],
            [r for r in b2_all if str(r["query_id"]) not in pf_ids],
            "penalized_expansions",
        ),
        "positives_only_60": _stratified_bootstrap_reduction(
            [r for r in b1_all if str(r["query_id"]) in pos_ids],
            [r for r in b2_all if str(r["query_id"]) in pos_ids],
            "penalized_expansions",
        ),
    }

    summary = {
        "seed": SEED,
        "rules_version": RULES_VERSION,
        "benchmark_role": "frozen_synthetic_stress_test",
        "manifest_sha256": sha256,
        "total_queries": len(records),
        "total_runs": len(records) * len(CONFIGS),
        "definitive_answers_total": len(records) * len(CONFIGS) - unknown_total,
        "unknown_answers_total": unknown_total,
        "b2_certificates_file": "results/v3/d2_b2_certificates.jsonl",
        "b2_certificates_verified_ok": b2_verified_ok,
        "tamper_rejection_audit": tamper_checks,
        "overlap_with_d0_d1_d3": overlap,
        "max_expansions": MAX_EXPANSIONS,
        "timeout_s": TIMEOUT_S,
        "bootstrap_resamples": BOOTSTRAP_RESAMPLES,
        "wrong_definitive_answers_total": wrong_total,
        "ablation_table": ab_rows,
        "b2_vs_b1_all_penalized_expansions": exp_red_all,
        "b2_vs_b1_all_penalized_time_s": time_red_all,
        "b2_vs_b1_wq_only_penalized_expansions": exp_red_wq,
        "b2_vs_b1_wq_only_penalized_time_s": time_red_wq,
        "b2_vs_b1_by_regime": per_regime_red,
        "posthoc_sensitivity": sensitivity,
        "common_completed_subset": {
            "n_queries": len(common_ids),
            "b1_sum_expansions": common_exp_b1,
            "b2_sum_expansions": common_exp_b2,
            "expansion_reduction": round(1.0 - (common_exp_b2 / common_exp_b1), 6) if common_exp_b1 > 0 else 0.0,
            "b1_sum_time_s": common_time_b1,
            "b2_sum_time_s": common_time_b2,
            "time_reduction": round(1.0 - (common_time_b2 / common_time_b1), 6) if common_time_b1 > 0 else 0.0,
        },
        "total_elapsed_s": round(time.perf_counter() - t0, 3),
    }
    (RESULTS_V3 / "d2_ablation_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "wrong_total": wrong_total,
        "B2_completion": next(x["completion_rate"] for x in ab_rows if x["config"] == "B2"),
        "B1_completion": next(x["completion_rate"] for x in ab_rows if x["config"] == "B1"),
        "all_exp_reduction": exp_red_all,
        "wq_exp_reduction": exp_red_wq,
        "all_time_reduction": time_red_all,
        "elapsed_s": summary["total_elapsed_s"],
    }, indent=2))


if __name__ == "__main__":
    main()
