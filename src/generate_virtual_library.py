"""Phase 2 reachable C20-C40 PAO virtual library generator & Lean 4.36.0 cert emitter.

Enumerates reachable hydrogenated PAO alkanes (20 <= nC <= 40) from real
alpha-olefin feedstocks L in {8 (1-octene), 10 (1-decene), 12 (1-dodecene)}
across all three Lean-verified catalytic regimes:
  - metallocene12       (r in {2, 3, 4}, homo + mixed co-oligomers)
  - chainWalking        (r in {2, 3, 4}, homo + mixed, distinct branch motifs)
  - quaternaryCoupling  (n4 >= 1, r in {3, 4, 5}, incl. sharp n4 = r - 2 and m44 = 1)

Every single emitted molecule is:
  1. Verified by src/verichem_mirror.py `verify_synthesis_cert`.
  2. Converted to RDKit Mol and canonicalized (isomericSmiles=False, canonical=True).
  3. Verified to satisfy P9's P^0 cone and exact stoichiometric balance.
  4. Emitted with a complete Lean 4.36.0 `:= rfl` kernel certificate in
     `lean/VirtualLibraryCerts.lean` and registered in `lean/lakefile.toml`
     and `lean/Audit.lean` (idempotent).

Outputs:
  - data/virtual_pao_library.csv
  - results/virtual_library_summary.json
  - lean/VirtualLibraryCerts.lean
"""

from __future__ import annotations

import csv
import json
import pathlib
import random
import re
import sys
from collections import Counter, defaultdict
from typing import Dict, List, Optional, Set, Tuple

from rdkit import Chem
from rdkit.Chem import Descriptors

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from verichem_mirror import (  # noqa: E402
    CarbonTree,
    DegCounts,
    EdgeDegVec,
    OligoStep,
    SynthesisCert,
    attach_chain,
    cert_to_lean,
    check_p0_cone,
    couple_at,
    deg_counts,
    dimer_macromonomer,
    edge_deg_vec,
    init_oligo,
    raw_graph_to_rdkit_mol,
    RawChemGraph,
    run_oligo,
    verify_synthesis_cert,
)

DATA_DIR = ROOT / "data"
RESULTS_DIR = ROOT / "results"
LEAN_DIR = ROOT / "lean"

SEED = 20261227
FEEDSTOCKS = (8, 10, 12)
NC_MIN = 20
NC_MAX = 40


def mixed_dimer(L1: int, L2: int) -> CarbonTree:
    """Mirror of Lean `mixedDimer`: vinylidene dimer macromonomer from L1 and L2."""
    t1 = CarbonTree.base().attach(0)
    t2 = attach_chain(t1, 0, max(0, L1 - 2))
    return attach_chain(t2, 0, L2)


def trimer_quat_macromonomer(L1: int, L2: int, L3: int) -> CarbonTree:
    """Mirror of Lean `trimerQuatMacromonomer`: nC=L1+L2+L3, deg(0)=3, n4=1, r=3."""
    t1 = CarbonTree.base().attach(0)
    t2 = attach_chain(t1, 0, max(0, L1 - 2))
    return couple_at(t2, 0, mixed_dimer(L2, L3))


def make_mixed_dimer_step(L1: int, L2: int) -> OligoStep:
    if L1 == L2:
        expr = f"dimerMacromonomer {L1}"
        frag = dimer_macromonomer(L1)
    else:
        expr = f"mixedDimer {L1} {L2}"
        frag = mixed_dimer(L1, L2)
    return OligoStep(
        kind="vinylideneCouple",
        frag=frag,
        frag_monomers=2,
        frag_lean_expr=expr,
    )


def make_trimer_quat_step(L1: int, L2: int, L3: int) -> OligoStep:
    return OligoStep(
        kind="vinylideneCouple",
        frag=trimer_quat_macromonomer(L1, L2, L3),
        frag_monomers=3,
        frag_lean_expr=f"trimerQuatMacromonomer {L1} {L2} {L3}",
    )


def tree_to_canonical_smiles(t: CarbonTree) -> Tuple[str, float]:
    g = RawChemGraph(
        num_atoms=t.num_carbons,
        edges=tuple(t.edges),
        claimed_hydrogens=t.num_hydrogens,
        parent_order=t.parents,
    )
    mol = raw_graph_to_rdkit_mol(g)
    if mol is None:
        raise ValueError("Failed to convert CarbonTree to RDKit Mol")
    smi = Chem.MolToSmiles(mol, isomericSmiles=False, canonical=True)
    mw = round(float(Descriptors.MolWt(mol)), 4)
    return smi, mw


def steps_to_json(steps: Tuple[OligoStep, ...]) -> str:
    out = []
    for op in steps:
        d: Dict[str, object] = {"kind": op.kind}
        if op.arg is not None:
            d["arg"] = op.arg
        if op.frag_monomers is not None:
            d["frag_monomers"] = op.frag_monomers
        if op.frag_lean_expr is not None:
            d["frag_expr"] = op.frag_lean_expr
        out.append(d)
    return json.dumps(out, separators=(",", ":"))


def _build_record(
    regime: str,
    init_mode: str,
    monomer_len: int,
    feedstocks_used: Tuple[int, ...],
    steps: Tuple[OligoStep, ...],
) -> Optional[Dict[str, object]]:
    s0 = init_oligo(regime, init_mode, monomer_len)
    if s0 is None:
        return None
    s = run_oligo(s0, list(steps))
    if s is None or not s.closed:
        return None
    nC = s.tree.num_carbons
    if nC < NC_MIN or nC > NC_MAX:
        return None
    if not s.tree.well_formed() or not s.tree.check_valence():
        return None
    dc = deg_counts(s.tree)
    ev = edge_deg_vec(s.tree)
    if not check_p0_cone(dc, ev):
        return None
    cert = SynthesisCert(
        regime=regime,
        init_mode=init_mode,
        monomer_len=monomer_len,
        steps=steps,
        claimed_carbons=nC,
        claimed_hydrogens=s.tree.num_hydrogens,
        claimed_degs=dc,
        claimed_edges=ev,
    )
    if not verify_synthesis_cert(cert):
        raise AssertionError(f"Cert failed mirror verification: {cert}")
    smi, mw = tree_to_canonical_smiles(s.tree)
    fs_sorted = tuple(sorted(feedstocks_used))
    assert sum(fs_sorted) == nC, f"Feedstock sum mismatch: {fs_sorted} vs {nC}"
    return {
        "regime": regime,
        "is_homooligomer": len(set(fs_sorted)) == 1,
        "feedstock_tuple": "-".join(str(x) for x in fs_sorted),
        "monomers_r": s.monomers,
        "nC": nC,
        "nH": s.tree.num_hydrogens,
        "MW": mw,
        "canonical_smiles": smi,
        "dc": dc,
        "ev": ev,
        "init_mode": init_mode,
        "monomer_len": monomer_len,
        "steps": steps,
        "cert": cert,
    }


def _distinct_deg2_sites(tree: CarbonTree, preferred: List[int]) -> List[int]:
    degs = tree.degrees()
    out: List[int] = []
    seen: Set[int] = set()
    for v in preferred:
        if 0 <= v < tree.num_carbons and degs[v] <= 2 and v not in seen:
            out.append(v)
            seen.add(v)
    return out


def enumerate_metallocene12() -> List[Dict[str, object]]:
    seen_smi: Set[str] = set()
    recs: List[Dict[str, object]] = []
    # r = 2, 3, 4 across all ordered tuples of (8, 10, 12) with 20 <= nC <= 40
    for r in (2, 3, 4):
        if r == 2:
            combos = [(a, b) for a in FEEDSTOCKS for b in FEEDSTOCKS]
        elif r == 3:
            combos = [(a, b, c) for a in FEEDSTOCKS for b in FEEDSTOCKS for c in FEEDSTOCKS]
        else:
            combos = [
                (a, b, c, d)
                for a in FEEDSTOCKS
                for b in FEEDSTOCKS
                for c in FEEDSTOCKS
                for d in FEEDSTOCKS
                if a + b + c + d <= NC_MAX
            ]
        for combo in combos:
            if not (NC_MIN <= sum(combo) <= NC_MAX):
                continue
            steps = tuple([OligoStep("insert12", L) for L in combo[1:]] + [OligoStep("hydrogenate")])
            rec = _build_record("metallocene12", "init12", combo[0], combo, steps)
            if rec is None:
                continue
            smi = str(rec["canonical_smiles"])
            if smi not in seen_smi:
                seen_smi.add(smi)
                recs.append(rec)
    return recs


def _stratified_sample(
    candidates: List[Dict[str, object]],
    target: int,
    rng: random.Random,
    key_fn,
) -> List[Dict[str, object]]:
    if len(candidates) <= target:
        return list(candidates)
    buckets: Dict[object, List[Dict[str, object]]] = defaultdict(list)
    for rec in candidates:
        buckets[key_fn(rec)].append(rec)
    for b in buckets.values():
        b.sort(key=lambda x: str(x["canonical_smiles"]))
        rng.shuffle(b)
    # Round-robin pick from sorted bucket keys (homo first via key ordering if included)
    selected: List[Dict[str, object]] = []
    keys = sorted(buckets.keys(), key=str)
    while len(selected) < target:
        progressed = False
        for k in keys:
            if buckets[k] and len(selected) < target:
                selected.append(buckets[k].pop(0))
                progressed = True
        if not progressed:
            break
    return selected


def enumerate_chain_walking(
    exclude_smiles: Set[str], target: int, rng: random.Random
) -> List[Dict[str, object]]:
    seen_smi: Set[str] = set(exclude_smiles)
    candidates: List[Dict[str, object]] = []

    def try_add(init_mode: str, fs: Tuple[int, ...], steps: Tuple[OligoStep, ...]) -> None:
        rec = _build_record("chainWalking", init_mode, fs[0], fs, steps)
        if rec is None:
            return
        smi = str(rec["canonical_smiles"])
        if smi in seen_smi:
            return
        seen_smi.add(smi)
        candidates.append(rec)

    # r = 2: init12/init21 + chainWalk to key positions + insert12/insert21
    for L1 in FEEDSTOCKS:
        for L2 in FEEDSTOCKS:
            if not (NC_MIN <= L1 + L2 <= NC_MAX):
                continue
            for mode in ("init12", "init21"):
                for ins_kind in ("insert12", "insert21"):
                    for w_site in (0, 1, 2, L1 // 2, L1 - 1):
                        if w_site < L1:
                            try_add(mode, (L1, L2), (OligoStep("chainWalk", w_site), OligoStep(ins_kind, L2), OligoStep("hydrogenate")))

    # r = 3: homooligomers and mixed co-oligomers with diverse branch topologies (m33 > 0, m13 >= 2, separated branches)
    r3_combos = [
        (L, L, L) for L in FEEDSTOCKS
    ] + [
        (8, 10, 12), (10, 8, 12), (12, 8, 10),
        (8, 8, 10), (8, 10, 8), (10, 8, 8),
        (8, 8, 12), (10, 10, 8), (10, 10, 12),
        (12, 10, 10), (12, 12, 8), (12, 12, 10),
    ]
    for L1, L2, L3 in r3_combos:
        if not (NC_MIN <= L1 + L2 + L3 <= NC_MAX):
            continue
        for mode in ("init12", "init21"):
            for ins1 in ("insert12", "insert21"):
                s0 = init_oligo("chainWalking", mode, L1)
                assert s0 is not None
                # First step: direct or walk then insert
                for w1 in (None, 0, 1, L1 // 2):
                    steps1: List[OligoStep] = []
                    cur = s0
                    if w1 is not None:
                        op_w = OligoStep("chainWalk", w1)
                        nxt = run_oligo(cur, [op_w])
                        if nxt is None:
                            continue
                        cur = nxt
                        steps1.append(op_w)
                    op_i1 = OligoStep(ins1, L2)
                    nxt = run_oligo(cur, [op_i1])
                    if nxt is None:
                        continue
                    cur = nxt
                    steps1.append(op_i1)
                    # Choose representative deg <= 2 sites for second chain-walk:
                    # branch-adjacent (L1), terminal (L1+1, L1-1), mid-chain (L1//2, L1+L2//2)
                    pref = [L1 + 1, L1 - 1, L1 + 2, L1 // 2, L1 + L2 // 2, 0, 1, L1 + L2 - 1]
                    for w2 in _distinct_deg2_sites(cur.tree, pref)[:4]:
                        for ins2 in ("insert12", "insert21"):
                            steps_full = tuple(steps1 + [OligoStep("chainWalk", w2), OligoStep(ins2, L3), OligoStep("hydrogenate")])
                            try_add(mode, (L1, L2, L3), steps_full)

    # r = 4: compact C32-C40 chain-walking tetramers (homo 8, 10 + mixed 8/10/12)
    r4_combos = [
        (8, 8, 8, 8), (10, 10, 10, 10),
        (8, 8, 8, 10), (8, 8, 10, 10), (8, 8, 8, 12), (8, 10, 10, 12),
    ]
    for L1, L2, L3, L4 in r4_combos:
        if not (NC_MIN <= L1 + L2 + L3 + L4 <= NC_MAX):
            continue
        for mode in ("init12", "init21"):
            s0 = init_oligo("chainWalking", mode, L1)
            assert s0 is not None
            cur = run_oligo(s0, [OligoStep("insert12", L2)])
            assert cur is not None
            for w1 in _distinct_deg2_sites(cur.tree, [L1 + 1, L1 // 2, 1, L1 + L2 - 1])[:2]:
                cur1 = run_oligo(cur, [OligoStep("chainWalk", w1), OligoStep("insert21", L3)])
                if cur1 is None:
                    continue
                for w2 in _distinct_deg2_sites(cur1.tree, [cur1.metal_site, L1 + L2, 0, cur1.tree.num_carbons - 1])[:2]:
                    steps_full = (
                        OligoStep("insert12", L2),
                        OligoStep("chainWalk", w1),
                        OligoStep("insert21", L3),
                        OligoStep("chainWalk", w2),
                        OligoStep("insert12", L4),
                        OligoStep("hydrogenate"),
                    )
                    try_add(mode, (L1, L2, L3, L4), steps_full)

    # Guarantee all homooligomer m33 > 0 and m13 >= 2 motifs are well represented
    def cw_bucket(rec: Dict[str, object]) -> Tuple[int, int, int, int]:
        ev: EdgeDegVec = rec["ev"]  # type: ignore[assignment]
        nC = int(rec["nC"])
        # Bucket by (carbon bin, has_m33, has_m13_ge2, is_homo)
        cbin = nC // 4
        return (cbin, int(ev.m33 > 0), int(ev.m13 >= 2), int(bool(rec["is_homooligomer"])))

    return _stratified_sample(candidates, target, rng, cw_bucket)


def enumerate_quaternary_coupling(
    exclude_smiles: Set[str], target: int, rng: random.Random
) -> List[Dict[str, object]]:
    seen_smi: Set[str] = set(exclude_smiles)
    candidates: List[Dict[str, object]] = []

    def try_add(init_mode: str, fs: Tuple[int, ...], steps: Tuple[OligoStep, ...]) -> None:
        rec = _build_record("quaternaryCoupling", init_mode, fs[0], fs, steps)
        if rec is None:
            return
        dc: DegCounts = rec["dc"]  # type: ignore[assignment]
        if dc.n4 < 1:
            return
        smi = str(rec["canonical_smiles"])
        if smi in seen_smi:
            return
        seen_smi.add(smi)
        candidates.append(rec)

    # 1) r = 3 (n4 = 1): init L1 + optional walk + couple mixed_dimer(L2, L3)
    for L1 in FEEDSTOCKS:
        for L2 in FEEDSTOCKS:
            for L3 in FEEDSTOCKS:
                if L2 > L3:
                    continue  # symmetric in L2/L3 except tail positions; keep smaller first + swapped for diversity
                if not (NC_MIN <= L1 + L2 + L3 <= NC_MAX):
                    continue
                op_c = make_mixed_dimer_step(L2, L3)
                for mode in ("init12", "init21"):
                    for w in (None, 0, 1, 2, L1 // 2, L1 - 1):
                        if w is not None and w >= L1:
                            continue
                        if w is None:
                            steps = (op_c, OligoStep("hydrogenate"))
                        else:
                            steps = (OligoStep("chainWalk", w), op_c, OligoStep("hydrogenate"))
                        try_add(mode, (L1, L2, L3), steps)
            # Also reversed order when L2 != L3 for distinct alkyl lengths around quat carbon
            for L3 in FEEDSTOCKS:
                if L2 <= L3 or not (NC_MIN <= L1 + L2 + L3 <= NC_MAX):
                    continue
                op_c = make_mixed_dimer_step(L2, L3)
                for w in (0, L1 // 2):
                    try_add("init12", (L1, L2, L3), (OligoStep("chainWalk", w), op_c, OligoStep("hydrogenate")))

    # 2) r = 4 (n4 = 1): init + insert + optional walk + couple mixed_dimer (C32..C40)
    r4_n1_combos = [
        (8, 8, 8, 8), (8, 8, 8, 10), (8, 8, 10, 10), (8, 8, 8, 12),
        (10, 8, 8, 8), (10, 10, 8, 8), (10, 10, 10, 8), (10, 10, 10, 10),
        (12, 8, 8, 8), (12, 8, 10, 10), (10, 8, 10, 12),
    ]
    for L0, L1, L2, L3 in r4_n1_combos:
        if not (NC_MIN <= L0 + L1 + L2 + L3 <= NC_MAX):
            continue
        op_c = make_mixed_dimer_step(L2, L3)
        for mode in ("init12", "init21"):
            for ins_kind in ("insert12", "insert21"):
                s0 = init_oligo("quaternaryCoupling", mode, L0)
                assert s0 is not None
                cur = run_oligo(s0, [OligoStep(ins_kind, L1)])
                if cur is None:
                    continue
                pref = [cur.metal_site, L0 // 2, L0 + L1 // 2, L0 + L1 - 1, 0]
                for w in _distinct_deg2_sites(cur.tree, pref)[:3]:
                    steps = (
                        OligoStep(ins_kind, L1),
                        OligoStep("chainWalk", w),
                        op_c,
                        OligoStep("hydrogenate"),
                    )
                    try_add(mode, (L0, L1, L2, L3), steps)
        # Also couple first, then walk to deg<=2 site, then insert
        op_c2 = make_mixed_dimer_step(L1, L2)
        s0 = init_oligo("quaternaryCoupling", "init12", L0)
        assert s0 is not None
        cur_c = run_oligo(s0, [op_c2])
        if cur_c is not None:
            for w in _distinct_deg2_sites(cur_c.tree, [L0 - 1, cur_c.tree.num_carbons - 1, L0 // 2, L0 + 1])[:2]:
                for ins_kind in ("insert12", "insert21"):
                    try_add("init12", (L0, L1, L2, L3), (op_c2, OligoStep("chainWalk", w), OligoStep(ins_kind, L3), OligoStep("hydrogenate")))

    # 3) r = 4 (sharp n4 = 2, m44 = 1): init L0 + optional walk + couple trimerQuatMacromonomer(L1, L2, L3)
    r4_n2_combos = [
        (8, 8, 8, 8), (8, 8, 8, 10), (8, 8, 10, 10), (8, 10, 10, 10),
        (8, 8, 8, 12), (8, 8, 10, 12), (10, 8, 8, 8), (10, 8, 8, 10),
        (10, 8, 10, 10), (10, 10, 10, 10), (12, 8, 8, 8), (12, 8, 8, 10),
    ]
    for L0, L1, L2, L3 in r4_n2_combos:
        if not (NC_MIN <= L0 + L1 + L2 + L3 <= NC_MAX):
            continue
        op_tq = make_trimer_quat_step(L1, L2, L3)
        for mode in ("init12", "init21"):
            for w in (None, 0, 1, L0 // 2, L0 - 1):
                if w is not None and w >= L0:
                    continue
                if w is None:
                    steps = (op_tq, OligoStep("hydrogenate"))
                else:
                    steps = (OligoStep("chainWalk", w), op_tq, OligoStep("hydrogenate"))
                try_add(mode, (L0, L1, L2, L3), steps)

    # 4) r = 5 (sharp separated n4 = 2, m44 = 0 at C40): two dimerMacromonomer(8) couplings on init 8
    op_d8 = make_mixed_dimer_step(8, 8)
    for mode in ("init12", "init21"):
        s0 = init_oligo("quaternaryCoupling", mode, 8)
        assert s0 is not None
        cur1 = run_oligo(s0, [op_d8])
        assert cur1 is not None
        for w in _distinct_deg2_sites(cur1.tree, [4, 7, 15, 23, 1, 10])[:5]:
            try_add(mode, (8, 8, 8, 8, 8), (op_d8, OligoStep("chainWalk", w), op_d8, OligoStep("hydrogenate")))

    # Stratify ensuring strong representation of sharp n4=2 (both m44=1 and m44=0) and m14/m24/m34 motifs
    def q_bucket(rec: Dict[str, object]) -> Tuple[int, int, int, int, int]:
        dc: DegCounts = rec["dc"]  # type: ignore[assignment]
        ev: EdgeDegVec = rec["ev"]  # type: ignore[assignment]
        nC = int(rec["nC"])
        return (
            dc.n4,
            int(ev.m44 > 0),
            int(ev.m14 > 0),
            int(bool(rec["is_homooligomer"])),
            nC // 4,
        )

    return _stratified_sample(candidates, target, rng, q_bucket)


def write_lean_virtual_lib(records: List[Dict[str, object]]) -> pathlib.Path:
    lines: List[str] = [
        "import Core",
        "import Polytope",
        "import Catalysis",
        "import SubPolytopes",
        "import Checker",
        "",
        "namespace VeriChemVirtualLib",
        "",
        "open VeriChemCore",
        "open VeriChemPolytope",
        "open VeriChemCatalysis",
        "open VeriChemSubPolytopes",
        "open VeriChemChecker",
        "",
        "/-- Mixed vinylidene dimer macromonomer from alpha-olefins of lengths L1 and L2. -/",
        "def mixedDimer (L1 L2 : Nat) : CarbonTree :=",
        "  let t1 := CarbonTree.attach .base 0",
        "  let t2 := attachChain t1 0 (L1 - 2)",
        "  attachChain t2 0 L2",
        "",
        "/-- Trimer quaternary-bearing macromonomer (nC = L1 + L2 + L3, deg 0 = 3, n4 = 1, r = 3). -/",
        "def trimerQuatMacromonomer (L1 L2 L3 : Nat) : CarbonTree :=",
        "  let t1 := CarbonTree.attach .base 0",
        "  let t2 := attachChain t1 0 (L1 - 2)",
        "  coupleAt t2 0 (mixedDimer L2 L3)",
        "",
    ]
    for rec in records:
        vid = str(rec["virtual_id"]).replace("-", "")
        cname = f"cert_{vid}"
        tname = f"{cname}_valid"
        rec["lean_cert_name"] = tname
        lines.append(cert_to_lean(cname, rec["cert"]))  # type: ignore[arg-type]
        lines.append(f"theorem {tname} : verifySynthesisCert {cname} = true := rfl")
        lines.append("")
    lines.append("end VeriChemVirtualLib")
    lines.append("")
    out_path = LEAN_DIR / "VirtualLibraryCerts.lean"
    out_path.write_text("\n".join(lines), encoding="utf-8")
    return out_path


def register_lean_module(records: List[Dict[str, object]]) -> None:
    # 1) Register in lean/lakefile.toml (idempotent)
    lake_path = LEAN_DIR / "lakefile.toml"
    lake_txt = lake_path.read_text(encoding="utf-8")
    if 'name = "VirtualLibraryCerts"' not in lake_txt:
        target = '[[lean_lib]]\nname = "Audit"'
        replacement = '[[lean_lib]]\nname = "VirtualLibraryCerts"\n\n[[lean_lib]]\nname = "Audit"'
        assert target in lake_txt, "Could not locate Audit lib entry in lakefile.toml"
        lake_path.write_text(lake_txt.replace(target, replacement, 1), encoding="utf-8")

    # 2) Register in lean/Audit.lean (idempotent)
    audit_path = LEAN_DIR / "Audit.lean"
    audit_lines = audit_path.read_text(encoding="utf-8").splitlines()
    # Keep existing non-VirtualLibraryCerts lines
    imports = [ln for ln in audit_lines if ln.startswith("import ") and ln.strip() != "import VirtualLibraryCerts"]
    prints = [
        ln for ln in audit_lines
        if ln.startswith("#print axioms ") and not ln.startswith("#print axioms VeriChemVirtualLib.")
    ]
    imports.append("import VirtualLibraryCerts")
    for rec in records:
        prints.append(f"#print axioms VeriChemVirtualLib.{rec['lean_cert_name']}")
    audit_path.write_text("\n".join(imports + [""] + prints) + "\n", encoding="utf-8")


def main() -> None:
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    rng = random.Random(SEED)

    m12 = enumerate_metallocene12()
    seen_after_m12 = {str(r["canonical_smiles"]) for r in m12}
    cw = enumerate_chain_walking(seen_after_m12, target=80, rng=rng)
    seen_after_cw = seen_after_m12 | {str(r["canonical_smiles"]) for r in cw}
    quat = enumerate_quaternary_coupling(seen_after_cw, target=95, rng=rng)

    all_recs = m12 + cw + quat
    # Confirm global uniqueness by canonical SMILES
    smis = [str(r["canonical_smiles"]) for r in all_recs]
    assert len(smis) == len(set(smis)), "Duplicate canonical SMILES in virtual library!"

    # Assign deterministic order: by regime, nC, feedstock_tuple, canonical_smiles
    regime_rank = {"metallocene12": 0, "chainWalking": 1, "quaternaryCoupling": 2}
    all_recs.sort(key=lambda r: (regime_rank[str(r["regime"])], int(r["nC"]), str(r["feedstock_tuple"]), str(r["canonical_smiles"])))
    for i, rec in enumerate(all_recs, start=1):
        rec["virtual_id"] = f"VL-{i:03d}"

    # Emit Lean 4.36.0 cert file & register
    lean_path = write_lean_virtual_lib(all_recs)
    register_lean_module(all_recs)

    # Check overlap with experimental tables
    exp_smis: Set[str] = set()
    with open(DATA_DIR / "pao_alkanes_verified.csv", encoding="utf-8") as f:
        for row in csv.DictReader(f):
            exp_smis.add(row["canonical_smiles"])
    ext_smis: Set[str] = set()
    with open(DATA_DIR / "quaternary_pao_mixtures_external.csv", encoding="utf-8") as f:
        for row in csv.DictReader(f):
            if row.get("reference_smiles"):
                mol = Chem.MolFromSmiles(row["reference_smiles"])
                if mol is not None:
                    ext_smis.add(Chem.MolToSmiles(mol, isomericSmiles=False, canonical=True))

    overlap_exp = sorted(
        (str(r["virtual_id"]), str(r["canonical_smiles"]), str(r["regime"]))
        for r in all_recs
        if str(r["canonical_smiles"]) in exp_smis
    )
    overlap_ext = sorted(
        (str(r["virtual_id"]), str(r["canonical_smiles"]), str(r["regime"]))
        for r in all_recs
        if str(r["canonical_smiles"]) in ext_smis
    )

    # Write data/virtual_pao_library.csv
    fieldnames = [
        "virtual_id", "regime", "is_homooligomer", "feedstock_tuple", "monomers_r",
        "nC", "nH", "MW", "canonical_smiles",
        "n1", "n2", "n3", "n4",
        "m12", "m13", "m14", "m22", "m23", "m24", "m33", "m34", "m44",
        "init_mode", "monomer_len", "steps_json", "lean_cert_name",
    ]
    out_csv = DATA_DIR / "virtual_pao_library.csv"
    with open(out_csv, "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=fieldnames)
        w.writeheader()
        for r in all_recs:
            dc: DegCounts = r["dc"]  # type: ignore[assignment]
            ev: EdgeDegVec = r["ev"]  # type: ignore[assignment]
            w.writerow({
                "virtual_id": r["virtual_id"],
                "regime": r["regime"],
                "is_homooligomer": bool(r["is_homooligomer"]),
                "feedstock_tuple": r["feedstock_tuple"],
                "monomers_r": r["monomers_r"],
                "nC": r["nC"],
                "nH": r["nH"],
                "MW": r["MW"],
                "canonical_smiles": r["canonical_smiles"],
                "n1": dc.n1, "n2": dc.n2, "n3": dc.n3, "n4": dc.n4,
                "m12": ev.m12, "m13": ev.m13, "m14": ev.m14,
                "m22": ev.m22, "m23": ev.m23, "m24": ev.m24,
                "m33": ev.m33, "m34": ev.m34, "m44": ev.m44,
                "init_mode": r["init_mode"],
                "monomer_len": r["monomer_len"],
                "steps_json": steps_to_json(r["steps"]),  # type: ignore[arg-type]
                "lean_cert_name": r["lean_cert_name"],
            })

    # Verify Lean file contains zero forbidden tokens
    lean_txt = lean_path.read_text(encoding="utf-8")
    forbidden = re.search(r"\b(sorry|admit|native_decide|unsafe|implemented_by|axiom)\b", lean_txt)
    assert forbidden is None, f"Forbidden Lean token generated: {forbidden.group(0)}"

    # Summary stats
    by_regime = Counter(str(r["regime"]) for r in all_recs)
    by_nc = dict(sorted(Counter(int(r["nC"]) for r in all_recs).items()))
    by_r = dict(sorted(Counter(int(r["monomers_r"]) for r in all_recs).items()))
    by_n4 = dict(sorted(Counter(int(r["dc"].n4) for r in all_recs).items()))  # type: ignore[union-attr]
    n_homo = sum(1 for r in all_recs if bool(r["is_homooligomer"]))
    n_cw_m33 = sum(1 for r in cw if int(r["ev"].m33) > 0)  # type: ignore[union-attr]
    n_cw_m13_ge2 = sum(1 for r in cw if int(r["ev"].m13) >= 2)  # type: ignore[union-attr]
    n_quat_m44 = sum(1 for r in quat if int(r["ev"].m44) > 0)  # type: ignore[union-attr]
    n_quat_n4_2 = sum(1 for r in quat if int(r["dc"].n4) == 2)  # type: ignore[union-attr]

    summary = {
        "seed": SEED,
        "total_virtual_molecules": len(all_recs),
        "by_regime": dict(by_regime),
        "homooligomers": n_homo,
        "mixed_co_oligomers": len(all_recs) - n_homo,
        "by_carbon_number": by_nc,
        "by_monomers_r": by_r,
        "by_n4": by_n4,
        "chain_walking_with_m33_gt_0": n_cw_m33,
        "chain_walking_with_m13_ge_2": n_cw_m13_ge2,
        "quaternary_with_n4_eq_2": n_quat_n4_2,
        "quaternary_with_m44_gt_0": n_quat_m44,
        "overlap_with_exp_verified_csv": overlap_exp,
        "overlap_with_external_mixtures_csv": overlap_ext,
        "lean_cert_file": "lean/VirtualLibraryCerts.lean",
        "lean_cert_count": len(all_recs),
    }
    (RESULTS_DIR / "virtual_library_summary.json").write_text(
        json.dumps(summary, indent=2) + "\n", encoding="utf-8"
    )
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
