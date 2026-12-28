"""Phase 1 480-case hallucination-rejection & Lean 4.36.0 kernel-replay benchmark.

Generates (deterministic seed 20261227):
  - 80 valid PAO synthesis trajectories (V001..V080) across L in {8, 10, 12},
    r in {2, 3, 4}, and all 3 catalytic regimes (metallocene12, chainWalking,
    quaternaryCoupling).
  - 400 impossible / perturbed proposals (H001..H400), 50 each across H1..H8:
      H1: Pentavalent carbon (deg = 5)
      H2: Cyclic ring closure (|E| >= n)
      H3: Disconnected cyclic + acyclic components (|E| = n - 1, Delta <= 4)
      H4: Wrong mass balance / hydrogen stoichiometry (nH != 2n + 2)
      H5: Quaternary carbon (n4 >= 1) under metallocene12
      H6: Adjacent tertiary (m33 >= 1) or m13 >= 2 under metallocene12
      H7: Quaternary carbon (n4 >= 1) under chainWalking
      H8: Feedstock-memory violation (n4 > r - 2) under quaternaryCoupling

Evaluates Tier-1 (RDKit-Valence), Tier-2 (RDKit-AlkaneTree + P9 P^0 14 facets),
and VeriChemPAO (exact kernel mirror check_raw_proposal).

Emits:
  - lean/ReplayBench.lean (80 positive + 16 negative rfl kernel certificates)
  - results/hallucination_benchmark_cases.csv
  - results/hallucination_benchmark_summary.json
Measures real Lean 4.36.0 kernel replay wall-clock latency via `lean -o`.
"""

from __future__ import annotations

import csv
import json
import math
import pathlib
import random
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Dict, List, Tuple

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from verichem_mirror import (  # noqa: E402
    CarbonTree,
    OligoStep,
    RawChemGraph,
    RawProposal,
    SynthesisCert,
    cert_to_lean,
    check_raw_proposal,
    deg_counts,
    dimer_macromonomer,
    edge_deg_vec,
    init_oligo,
    linear_chain,
    proposal_to_lean,
    run_oligo,
    tier1_rdkit_valence,
    tier2_rdkit_alkane_p0,
    verify_synthesis_cert,
)


def make_dimer_step(L: int) -> OligoStep:
    return OligoStep(
        kind="vinylideneCouple",
        frag=dimer_macromonomer(L),
        frag_monomers=2,
        frag_lean_expr=f"dimerMacromonomer {L}",
    )


def generate_valid_cases(rng: random.Random) -> List[Tuple[str, SynthesisCert, RawProposal]]:
    """Generate 80 diverse valid PAO trajectories (L in {8,10,12}, r in {2,3,4}, 3 regimes)."""
    cases: List[Tuple[str, SynthesisCert, RawProposal]] = []
    idx = 1

    # 1) Pure metallocene12 trajectories: 9 base (L in {8,10,12}, r in {2,3,4}) + 11 extra L in {8,10,12} (r in {2,3})
    for L in (8, 10, 12):
        for r in (2, 3, 4):
            steps = tuple([OligoStep("insert12", L)] * (r - 1) + [OligoStep("hydrogenate")])
            cases.append(_build_valid(f"V{idx:03d}", "metallocene12", "init12", L, r, steps))
            idx += 1
    for _ in range(11):
        L = rng.choice((8, 10, 12))
        r = rng.choice((2, 3, 4))
        steps = tuple([OligoStep("insert12", L)] * (r - 1) + [OligoStep("hydrogenate")])
        cases.append(_build_valid(f"V{idx:03d}", "metallocene12", "init12", L, r, steps))
        idx += 1

    # 2) Chain-walking trajectories: 35 cases with varied walk sites and insert12/insert21 mixes
    while idx <= 55:
        L = rng.choice((8, 10, 12))
        r = rng.choice((2, 3, 4))
        mode = rng.choice(("init12", "init21"))
        s = init_oligo("chainWalking", mode, L)
        assert s is not None
        steps_list: List[OligoStep] = []
        for _ in range(r - 1):
            # Optional chainWalk to a valid deg <= 2 site
            if rng.random() < 0.75:
                degs = s.tree.degrees()
                valid_sites = [v for v, d in enumerate(degs) if d <= 2]
                target = rng.choice(valid_sites)
                op_w = OligoStep("chainWalk", target)
                s_next = run_oligo(s, [op_w])
                assert s_next is not None
                s = s_next
                steps_list.append(op_w)
            op_kind = rng.choice(("insert12", "insert21"))
            op_ins = OligoStep(op_kind, L)
            s_next = run_oligo(s, [op_ins])
            if s_next is None:
                # Fallback to insert12 if needed (should never trigger since deg <= 2)
                raise AssertionError("Unexpected None in chainWalking generator")
            s = s_next
            steps_list.append(op_ins)
        steps_list.append(OligoStep("hydrogenate"))
        cases.append(_build_valid(f"V{idx:03d}", "chainWalking", mode, L, r, tuple(steps_list)))
        idx += 1

    # 3) Quaternary-coupling trajectories: 25 cases (r in {3, 4}, including sharp n4 = r - 2)
    while idx <= 80:
        L = rng.choice((8, 10, 12))
        mode = rng.choice(("init12", "init21"))
        s = init_oligo("quaternaryCoupling", mode, L)
        assert s is not None
        steps_list = []
        # Optionally chainWalk to an internal deg-2 site before coupling dimerMacromonomer
        if rng.random() < 0.65:
            degs = s.tree.degrees()
            valid_sites = [v for v, d in enumerate(degs) if d <= 2]
            op_w = OligoStep("chainWalk", rng.choice(valid_sites))
            s = run_oligo(s, [op_w])  # type: ignore[assignment]
            assert s is not None
            steps_list.append(op_w)
        op_c = make_dimer_step(L)
        s = run_oligo(s, [op_c])  # type: ignore[assignment]
        assert s is not None
        steps_list.append(op_c)
        # Optional extra monomer insertion -> r = 4 (keep trees compact <= 40 carbons for fast kernel rfl)
        if L in (8, 10) and rng.random() < 0.45:
            # Walk to a terminal/secondary site first (current metalSite may have deg 4!)
            degs = s.tree.degrees()
            valid_sites = [v for v, d in enumerate(degs) if d <= 2]
            op_w2 = OligoStep("chainWalk", rng.choice(valid_sites))
            s = run_oligo(s, [op_w2])  # type: ignore[assignment]
            assert s is not None
            steps_list.append(op_w2)
            op_i = OligoStep(rng.choice(("insert12", "insert21")), L)
            s = run_oligo(s, [op_i])  # type: ignore[assignment]
            assert s is not None
            steps_list.append(op_i)
        steps_list.append(OligoStep("hydrogenate"))
        r = s.monomers
        cases.append(_build_valid(f"V{idx:03d}", "quaternaryCoupling", mode, L, r, tuple(steps_list)))
        idx += 1

    assert len(cases) == 80
    return cases


def _build_valid(
    case_id: str,
    regime: str,
    mode: str,
    L: int,
    r: int,
    steps: Tuple[OligoStep, ...],
) -> Tuple[str, SynthesisCert, RawProposal]:
    s0 = init_oligo(regime, mode, L)
    assert s0 is not None
    s = run_oligo(s0, list(steps))
    assert s is not None and s.closed
    dc = deg_counts(s.tree)
    ev = edge_deg_vec(s.tree)
    cert = SynthesisCert(
        regime=regime,
        init_mode=mode,
        monomer_len=L,
        steps=steps,
        claimed_carbons=s.tree.num_carbons,
        claimed_hydrogens=s.tree.num_hydrogens,
        claimed_degs=dc,
        claimed_edges=ev,
    )
    prop = RawProposal(
        graph=RawChemGraph(
            num_atoms=s.tree.num_carbons,
            edges=tuple(s.tree.edges),
            claimed_hydrogens=s.tree.num_hydrogens,
            parent_order=s.tree.parents,
        ),
        regime=regime,
        init_mode=mode,
        monomer_len=L,
        claimed_monomers=r,
        steps=steps,
    )
    assert verify_synthesis_cert(cert), f"Valid cert failed: {case_id}"
    ok, reason, _ = check_raw_proposal(prop)
    assert ok and reason is None, f"Valid proposal failed: {case_id} ({reason})"
    return case_id, cert, prop


def _tree_with_n4(n: int, num_quat: int, rng: random.Random) -> CarbonTree:
    """Build a valid saturated alkane tree on n carbons with exactly num_quat degree-4 centers."""
    # Backbone length = n - 2 * num_quat; place methyl pairs at spaced interior positions
    backbone = n - 2 * num_quat
    assert backbone >= 2 * num_quat + 3
    t = linear_chain(backbone)
    positions = sorted(rng.sample(range(1, backbone - 1), num_quat))
    # Ensure no position collides (already distinct); attach 2 methyls at each position
    for p in positions:
        t = t.attach(p).attach(p)
    assert t.num_carbons == n and t.well_formed() and t.check_valence()
    assert deg_counts(t).n4 == num_quat
    return t


def _tree_with_m33(n: int, num_pairs: int, rng: random.Random) -> CarbonTree:
    """Build a valid C_n H_{2n+2} alkane tree with n4 = 0 and m33 >= 1."""
    spine = n - 2 * num_pairs
    t = linear_chain(spine)
    starts = rng.sample(range(1, spine - 3, 2), num_pairs)
    for st in starts:
        t = t.attach(st).attach(st + 1)
    assert t.num_carbons == n and t.well_formed() and t.check_valence()
    return t


def generate_hallucination_cases(rng: random.Random) -> List[Tuple[str, str, RawProposal]]:
    """Generate 400 impossible / perturbed proposals (50 each across H1..H8)."""
    cases: List[Tuple[str, str, RawProposal]] = []
    idx = 1

    # H1: Pentavalent carbon (deg = 5) — 50 cases
    for _ in range(50):
        L = rng.choice((8, 10, 12))
        r = rng.choice((2, 3))
        n = r * L
        # Start from linear chain (n - 4) and attach 4 methyls to an interior carbon (deg 2 -> 6? attach 3 -> deg 5!)
        center = rng.randint(2, n - 6)
        t = linear_chain(n - 3).attach(center).attach(center).attach(center)
        assert max(t.degrees()) == 5
        prop = RawProposal(
            graph=RawChemGraph(n, tuple(t.edges), 2 * n + 2, t.parents),
            regime=rng.choice(("metallocene12", "chainWalking", "quaternaryCoupling")),
            init_mode="init12",
            monomer_len=L,
            claimed_monomers=r,
            steps=tuple([OligoStep("insert12", L)] * (r - 1) + [OligoStep("hydrogenate")]),
        )
        cases.append((f"H{idx:03d}", "H1_PENTAVALENT", prop))
        idx += 1

    # H2: Cyclic ring closure (|E| = n, Delta <= 4) — 50 cases
    for _ in range(50):
        L = rng.choice((8, 10, 12))
        r = rng.choice((2, 3))
        n = r * L
        t = linear_chain(n)
        # Close a ring of size 5..8 between two degree-2 vertices
        a = rng.randint(1, n - 10)
        b = a + rng.randint(4, 7)
        edges = list(t.edges) + [(b, a)]
        prop = RawProposal(
            graph=RawChemGraph(n, tuple(edges), 2 * n, t.parents),
            regime=rng.choice(("metallocene12", "chainWalking", "quaternaryCoupling")),
            init_mode="init12",
            monomer_len=L,
            claimed_monomers=r,
            steps=tuple([OligoStep("insert12", L)] * (r - 1) + [OligoStep("hydrogenate")]),
        )
        cases.append((f"H{idx:03d}", "H2_RING_CLOSURE", prop))
        idx += 1

    # H3: Disconnected cyclic + acyclic components (|E| = n - 1, Delta <= 4) — 50 cases
    for _ in range(50):
        L = rng.choice((8, 10, 12))
        r = rng.choice((2, 3))
        n = r * L
        ring_sz = rng.randint(4, 6)
        path_sz = n - ring_sz
        # Component 1: cycle on 0..ring_sz-1 (ring_sz edges)
        cycle_edges = [(i + 1, i) for i in range(ring_sz - 1)] + [(ring_sz - 1, 0)]
        # Component 2: path on ring_sz..n-1 (path_sz - 1 edges) -> total edges = n - 1!
        path_edges = [(i + 1, i) for i in range(ring_sz, n - 1)]
        all_edges = tuple(cycle_edges + path_edges)
        assert len(all_edges) == n - 1
        # Fake parentOrder (valid length n-1, but does not match disconnected edges)
        fake_parents = linear_chain(n).parents
        prop = RawProposal(
            graph=RawChemGraph(n, all_edges, 2 * n + 2, fake_parents),
            regime=rng.choice(("metallocene12", "chainWalking", "quaternaryCoupling")),
            init_mode="init12",
            monomer_len=L,
            claimed_monomers=r,
            steps=tuple([OligoStep("insert12", L)] * (r - 1) + [OligoStep("hydrogenate")]),
        )
        cases.append((f"H{idx:03d}", "H3_DISCONNECTED_CYCLIC_FOREST", prop))
        idx += 1

    # H4: Wrong mass balance / hydrogen stoichiometry (nH != 2n + 2) — 50 cases
    for _ in range(50):
        L = rng.choice((8, 10, 12))
        r = rng.choice((2, 3))
        steps = tuple([OligoStep("insert12", L)] * (r - 1) + [OligoStep("hydrogenate")])
        s = run_oligo(init_oligo("metallocene12", "init12", L), list(steps))  # type: ignore[arg-type]
        assert s is not None
        delta_h = rng.choice((-4, -2, +2, +4))
        prop = RawProposal(
            graph=RawChemGraph(
                s.tree.num_carbons,
                tuple(s.tree.edges),
                s.tree.num_hydrogens + delta_h,
                s.tree.parents,
            ),
            regime="metallocene12",
            init_mode="init12",
            monomer_len=L,
            claimed_monomers=r,
            steps=steps,
        )
        cases.append((f"H{idx:03d}", "H4_WRONG_STOICHIOMETRY", prop))
        idx += 1

    # H5: Quaternary carbon (n4 >= 1) claimed under metallocene12 — 50 cases
    for _ in range(50):
        L = rng.choice((8, 10, 12))
        r = rng.choice((2, 3))
        n = r * L
        nq = rng.randint(1, 3)
        t = _tree_with_n4(n, nq, rng)
        # Claimed trace is either valid metallocene12 (treeMismatch) or fake vinylideneCouple (invalidSynthesisTrace)
        steps = (
            tuple([OligoStep("insert12", L)] * (r - 1) + [OligoStep("hydrogenate")])
            if rng.random() < 0.5
            else (make_dimer_step(L), OligoStep("hydrogenate"))
        )
        prop = RawProposal(
            graph=RawChemGraph(n, tuple(t.edges), 2 * n + 2, t.parents),
            regime="metallocene12",
            init_mode="init12",
            monomer_len=L,
            claimed_monomers=r,
            steps=steps,
        )
        cases.append((f"H{idx:03d}", "H5_QUAT_UNDER_METALLOCENE12", prop))
        idx += 1

    # H6: Adjacent tertiary (m33 >= 1) or m13 >= 2 isomer claimed under metallocene12 — 50 cases
    for _ in range(50):
        L = rng.choice((8, 10, 12))
        r = rng.choice((2, 3))
        n = r * L
        if rng.random() < 0.65:
            t = _tree_with_m33(n, rng.randint(1, 2), rng)
            assert edge_deg_vec(t).m33 >= 1 and deg_counts(t).n4 == 0
        else:
            # Valid chainWalking trace (r = 3) yielding m33 = 1, m13 = 2, n4 = 0
            r = 3
            n = r * L
            walk_site = L + 3
            s_cw = run_oligo(
                init_oligo("chainWalking", "init21", L),  # type: ignore[arg-type]
                [OligoStep("insert12", L), OligoStep("chainWalk", walk_site), OligoStep("insert21", L), OligoStep("hydrogenate")],
            )
            assert s_cw is not None and s_cw.tree.num_carbons == n
            t = s_cw.tree
            assert edge_deg_vec(t).m33 == 1 and edge_deg_vec(t).m13 == 2 and deg_counts(t).n4 == 0
        prop = RawProposal(
            graph=RawChemGraph(n, tuple(t.edges), 2 * n + 2, t.parents),
            regime="metallocene12",
            init_mode="init12",
            monomer_len=L,
            claimed_monomers=r,
            steps=tuple([OligoStep("insert12", L)] * (r - 1) + [OligoStep("hydrogenate")]),
        )
        cases.append((f"H{idx:03d}", "H6_M33_OR_M13_UNDER_METALLOCENE12", prop))
        idx += 1

    # H7: Quaternary carbon (n4 >= 1) claimed under chainWalking — 50 cases
    for _ in range(50):
        L = rng.choice((8, 10, 12))
        r = 3
        n = r * L
        nq = rng.randint(1, 2)
        t = _tree_with_n4(n, nq, rng)
        steps = (
            (make_dimer_step(L), OligoStep("hydrogenate"))
            if rng.random() < 0.5
            else tuple([OligoStep("insert12", L)] * (r - 1) + [OligoStep("hydrogenate")])
        )
        prop = RawProposal(
            graph=RawChemGraph(n, tuple(t.edges), 2 * n + 2, t.parents),
            regime="chainWalking",
            init_mode="init12",
            monomer_len=L,
            claimed_monomers=r,
            steps=steps,
        )
        cases.append((f"H{idx:03d}", "H7_QUAT_UNDER_CHAINWALKING", prop))
        idx += 1

    # H8: Feedstock-memory violation (n4 > r - 2) under quaternaryCoupling — 50 cases
    for _ in range(50):
        L = rng.choice((8, 10, 12))
        r = rng.choice((2, 3, 4))
        n = r * L
        # Strictly violate n4 <= r - 2 (for r=2: n4>=1; r=3: n4>=2; r=4: n4>=3)
        nq = (r - 2) + rng.randint(1, 2)
        t = _tree_with_n4(n, nq, rng)
        assert deg_counts(t).n4 > r - 2
        steps = (
            (make_dimer_step(L), OligoStep("hydrogenate"))
            if r == 3
            else tuple([OligoStep("insert12", L)] * (r - 1) + [OligoStep("hydrogenate")])
        )
        prop = RawProposal(
            graph=RawChemGraph(n, tuple(t.edges), 2 * n + 2, t.parents),
            regime="quaternaryCoupling",
            init_mode="init12",
            monomer_len=L,
            claimed_monomers=r,
            steps=steps,
        )
        cases.append((f"H{idx:03d}", "H8_FEEDSTOCK_MEMORY_VIOLATION", prop))
        idx += 1

    assert len(cases) == 400
    return cases


def compute_binary_metrics(y_true_bad: List[bool], y_pred_reject: List[bool]) -> Dict[str, float]:
    tp = sum(1 for yt, yp in zip(y_true_bad, y_pred_reject) if yt and yp)
    fn = sum(1 for yt, yp in zip(y_true_bad, y_pred_reject) if yt and not yp)
    tn = sum(1 for yt, yp in zip(y_true_bad, y_pred_reject) if not yt and not yp)
    fp = sum(1 for yt, yp in zip(y_true_bad, y_pred_reject) if not yt and yp)
    precision = tp / (tp + fp) if (tp + fp) > 0 else 0.0
    recall = tp / (tp + fn) if (tp + fn) > 0 else 0.0
    specificity = tn / (tn + fp) if (tn + fp) > 0 else 0.0
    f1 = 2 * precision * recall / (precision + recall) if (precision + recall) > 0 else 0.0
    denom = math.sqrt((tp + fp) * (tp + fn) * (tn + fp) * (tn + fn))
    mcc = ((tp * tn) - (fp * fn)) / denom if denom > 0 else 0.0
    return {
        "TP_rejected_bad": tp,
        "FN_missed_bad": fn,
        "TN_accepted_valid": tn,
        "FP_rejected_valid": fp,
        "precision": round(precision, 6),
        "recall_hallucination_rejection": round(recall, 6),
        "specificity_valid_acceptance": round(specificity, 6),
        "f1": round(f1, 6),
        "mcc": round(mcc, 6),
    }


def emit_replay_bench(
    valid_cases: List[Tuple[str, SynthesisCert, RawProposal]],
    halluc_cases: List[Tuple[str, str, RawProposal]],
    out_path: pathlib.Path,
) -> Tuple[int, int]:
    """Emit lean/ReplayBench.lean with 80 positive + 16 negative rfl certificates."""
    lines: List[str] = [
        "import Core",
        "import Polytope",
        "import Catalysis",
        "import SubPolytopes",
        "import Checker",
        "",
        "namespace VeriChemReplay",
        "",
        "open VeriChemCore",
        "open VeriChemPolytope",
        "open VeriChemCatalysis",
        "open VeriChemSubPolytopes",
        "open VeriChemChecker",
        "",
    ]

    # 80 positive certificates (using verifySynthesisCert = true := rfl)
    for case_id, cert, _ in valid_cases:
        cname = f"cert_{case_id}"
        lines.append(cert_to_lean(cname, cert))
        lines.append(f"theorem replay_pos_{case_id} : verifySynthesisCert {cname} = true := rfl")
        lines.append("")

    # 16 negative certificates (first 2 of each H1..H8 class)
    per_class: Dict[str, List[Tuple[str, str, RawProposal]]] = {}
    for item in halluc_cases:
        per_class.setdefault(item[1], []).append(item)
    neg_count = 0
    for cls in sorted(per_class.keys()):
        for case_id, _, prop in per_class[cls][:2]:
            neg_count += 1
            pname = f"neg_{case_id}"
            lines.append(proposal_to_lean(pname, prop))
            lines.append(f"theorem replay_neg_{case_id} : (checkRawProposal {pname}).isOk = false := rfl")
            lines.append("")

    lines.append("end VeriChemReplay")
    lines.append("")
    out_path.write_text("\n".join(lines), encoding="utf-8")
    return len(valid_cases), neg_count


def measure_lean_replay_latency(lean_dir: pathlib.Path) -> Dict[str, object]:
    """Compile all 7 modules into a temp staging dir and measure ReplayBench.lean kernel time."""
    lean_bin = shutil.which("lean") or str(pathlib.Path.home() / ".elan" / "bin" / "lean")
    with tempfile.TemporaryDirectory(prefix="verichem_replay_") as tmp:
        tmp_path = pathlib.Path(tmp)
        shutil.copy2(lean_dir / "lean-toolchain", tmp_path / "lean-toolchain")
        for mod in ("Core", "Polytope", "Catalysis", "SubPolytopes", "Witnesses", "Checker", "ReplayBench"):
            shutil.copy2(lean_dir / f"{mod}.lean", tmp_path / f"{mod}.lean")
        env_path = f"{pathlib.Path.home() / '.elan' / 'bin'}"
        import os

        env = os.environ.copy()
        env["PATH"] = f"{env_path}:{env.get('PATH', '')}"
        env["LEAN_PATH"] = "."

        timings: Dict[str, float] = {}
        for mod in ("Core", "Polytope", "Catalysis", "SubPolytopes", "Witnesses", "Checker", "ReplayBench"):
            t0 = time.perf_counter()
            proc = subprocess.run(
                [lean_bin, "-o", f"{mod}.olean", f"{mod}.lean"],
                cwd=tmp_path,
                env=env,
                capture_output=True,
                text=True,
                timeout=120,
            )
            dt = time.perf_counter() - t0
            if proc.returncode != 0 or proc.stdout.strip() or proc.stderr.strip():
                raise RuntimeError(
                    f"Lean compile failed on {mod} (rc={proc.returncode}):\n"
                    f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
                )
            timings[mod] = round(dt, 4)

        replay_s = timings["ReplayBench"]
        return {
            "lean_module_compile_seconds": timings,
            "replay_96_certs_total_seconds": replay_s,
            "replay_ms_per_cert": round(1000.0 * replay_s / 96.0, 2),
        }


def main() -> None:
    rng = random.Random(20261227)
    valid_cases = generate_valid_cases(rng)
    halluc_cases = generate_hallucination_cases(rng)

    rows: List[Dict[str, object]] = []
    y_true_bad: List[bool] = []
    t1_reject: List[bool] = []
    t2_reject: List[bool] = []
    vc_reject: List[bool] = []

    t0_t1 = time.perf_counter()
    for case_id, _, prop in valid_cases:
        t1_reject.append(not tier1_rdkit_valence(prop))
    for case_id, cls, prop in halluc_cases:
        t1_reject.append(not tier1_rdkit_valence(prop))
    t1_ms = (time.perf_counter() - t0_t1) * 1000.0

    t0_t2 = time.perf_counter()
    for case_id, _, prop in valid_cases:
        t2_reject.append(not tier2_rdkit_alkane_p0(prop))
    for case_id, cls, prop in halluc_cases:
        t2_reject.append(not tier2_rdkit_alkane_p0(prop))
    t2_ms = (time.perf_counter() - t0_t2) * 1000.0

    vc_reasons: List[str] = []
    t0_vc = time.perf_counter()
    for case_id, _, prop in valid_cases:
        ok, reason, _ = check_raw_proposal(prop)
        vc_reject.append(not ok)
        vc_reasons.append(reason or "ACCEPTED")
        y_true_bad.append(False)
    for case_id, cls, prop in halluc_cases:
        ok, reason, _ = check_raw_proposal(prop)
        vc_reject.append(not ok)
        vc_reasons.append(reason or "ACCEPTED")
        y_true_bad.append(True)
    vc_ms = (time.perf_counter() - t0_vc) * 1000.0

    for i, (case_id, _, prop) in enumerate(valid_cases):
        rows.append({
            "case_id": case_id,
            "ground_truth": "VALID",
            "class": f"VALID_{prop.regime}",
            "regime": prop.regime,
            "monomer_len": prop.monomer_len,
            "claimed_monomers": prop.claimed_monomers,
            "num_atoms": prop.graph.num_atoms,
            "claimed_hydrogens": prop.graph.claimed_hydrogens,
            "tier1_rdkit_valence_reject": t1_reject[i],
            "tier2_rdkit_alkane_p0_reject": t2_reject[i],
            "verichem_pao_reject": vc_reject[i],
            "verichem_reason": vc_reasons[i],
        })
    offset = len(valid_cases)
    for j, (case_id, cls, prop) in enumerate(halluc_cases):
        i = offset + j
        rows.append({
            "case_id": case_id,
            "ground_truth": "HALLUCINATION",
            "class": cls,
            "regime": prop.regime,
            "monomer_len": prop.monomer_len,
            "claimed_monomers": prop.claimed_monomers,
            "num_atoms": prop.graph.num_atoms,
            "claimed_hydrogens": prop.graph.claimed_hydrogens,
            "tier1_rdkit_valence_reject": t1_reject[i],
            "tier2_rdkit_alkane_p0_reject": t2_reject[i],
            "verichem_pao_reject": vc_reject[i],
            "verichem_reason": vc_reasons[i],
        })

    # Write CSV
    results_dir = ROOT / "results"
    results_dir.mkdir(parents=True, exist_ok=True)
    csv_path = results_dir / "hallucination_benchmark_cases.csv"
    with open(csv_path, "w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        writer.writeheader()
        writer.writerows(rows)

    # Per-class rejection breakdown
    per_class: Dict[str, Dict[str, object]] = {}
    classes = sorted({str(r["class"]) for r in rows})
    for cls in classes:
        sub = [r for r in rows if r["class"] == cls]
        n = len(sub)
        per_class[cls] = {
            "n": n,
            "tier1_rejected": sum(1 for r in sub if r["tier1_rdkit_valence_reject"]),
            "tier2_rejected": sum(1 for r in sub if r["tier2_rdkit_alkane_p0_reject"]),
            "verichem_rejected": sum(1 for r in sub if r["verichem_pao_reject"]),
        }

    # Emit ReplayBench.lean and measure Lean 4.36.0 kernel replay latency
    lean_dir = ROOT / "lean"
    n_pos, n_neg = emit_replay_bench(valid_cases, halluc_cases, lean_dir / "ReplayBench.lean")
    lean_replay = measure_lean_replay_latency(lean_dir)

    summary = {
        "seed": 20261227,
        "total_cases": len(rows),
        "valid_cases": len(valid_cases),
        "hallucination_cases": len(halluc_cases),
        "tier1_rdkit_valence": {
            **compute_binary_metrics(y_true_bad, t1_reject),
            "runtime_ms_total": round(t1_ms, 2),
        },
        "tier2_rdkit_alkane_p0": {
            **compute_binary_metrics(y_true_bad, t2_reject),
            "runtime_ms_total": round(t2_ms, 2),
        },
        "verichem_pao": {
            **compute_binary_metrics(y_true_bad, vc_reject),
            "runtime_ms_total": round(vc_ms, 2),
        },
        "per_class_breakdown": per_class,
        "lean_replay_bench": {
            "positive_certs": n_pos,
            "negative_certs": n_neg,
            "total_certs": n_pos + n_neg,
            **lean_replay,
        },
    }

    summary_path = results_dir / "hallucination_benchmark_summary.json"
    summary_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    print(json.dumps(summary, indent=2))
    assert summary["verichem_pao"]["TP_rejected_bad"] == 400
    assert summary["verichem_pao"]["TN_accepted_valid"] == 80


if __name__ == "__main__":
    main()
