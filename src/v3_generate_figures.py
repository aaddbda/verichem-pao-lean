"""Generate the 4 publication-quality vector PDF figures for VeriChem-PAO V3 (JCTC manuscript).

Strictly reads from results/v3/ and data/v3/ and writes to paper_v3/figures/.
Run with a Python environment that has matplotlib installed (e.g., ../.venv/bin/python).
"""

from __future__ import annotations

import csv
import json
import pathlib

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[1]
RESULTS_V3 = ROOT / "results" / "v3"
OUT_DIR = ROOT / "paper_v3" / "figures"

INK = "#173753"
TEAL = "#006B66"
TEAL_LIGHT = "#6DB3AC"
RUST = "#A63C1C"
RUST_LIGHT = "#E09A84"
GOLD = "#B87A14"
SLATE = "#5B7083"
GRAY_BG = "#F4F6F8"
BORDER = "#CBD5E1"

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 8.5,
    "axes.titlesize": 9.8,
    "axes.titleweight": "bold",
    "axes.labelsize": 8.8,
    "axes.edgecolor": "#475569",
    "axes.linewidth": 0.8,
    "xtick.color": "#1E293B",
    "ytick.color": "#1E293B",
    "legend.frameon": True,
    "legend.facecolor": "white",
    "legend.edgecolor": BORDER,
    "legend.fontsize": 7.6,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})


def _draw_node(ax, x, y, label="", fc="white", ec=INK, lw=1.2, r=0.14, text_color=INK, fs=6.8, z=4):
    c = mpatches.Circle((x, y), r, facecolor=fc, edgecolor=ec, linewidth=lw, zorder=z)
    ax.add_patch(c)
    if label:
        ax.text(x, y, label, ha="center", va="center", fontsize=fs, fontweight="bold", color=text_color, zorder=z + 1)


def _draw_arm(ax, x0, y0, dx, dy, label_text, color=INK, lw=1.6, cut_at=None, label_offset=0.20, prefer_up=False):
    x1, y1 = x0 + dx, y0 + dy
    ax.plot([x0, x1], [y0, y1], color=color, linewidth=lw, solid_capstyle="round", zorder=2)
    mx, my = (x0 + x1) / 2.0, (y0 + y1) / 2.0
    length = max((dx**2 + dy**2) ** 0.5, 1e-6)
    nx, ny = -dy / length, dx / length
    if prefer_up and ny < 0:
        nx, ny = -nx, -ny
    ax.text(mx + nx * label_offset, my + ny * label_offset, label_text, ha="center", va="center",
            fontsize=6.9, color=color, fontweight="bold", zorder=5)
    if cut_at is not None:
        cx = x0 + cut_at * dx
        cy = y0 + cut_at * dy
        px, py = nx * 0.16, ny * 0.16
        ax.plot([cx - px, cx + px], [cy - py, cy + py], color=RUST, linewidth=2.0, linestyle="--", zorder=6)


def make_fig1() -> None:
    t1 = json.loads((RESULTS_V3 / "t1_sequence_audit.json").read_text(encoding="utf-8"))
    rs = [2, 3, 4, 5]
    unique_cnt = [t1["by_r"][str(r)]["unique_source_trees"] for r in rs]
    dual_cnt = [t1["by_r"][str(r)]["dual_source_trees"] for r in rs]
    total_seq = [t1["by_r"][str(r)]["ordered_sequences"] for r in rs]
    total_tree = [t1["by_r"][str(r)]["distinct_trees"] for r in rs]

    fig = plt.figure(figsize=(9.4, 3.9))
    gs = fig.add_gridspec(1, 2, width_ratios=[1.02, 1.33], wspace=0.26)

    ax = fig.add_subplot(gs[0, 0])
    x = np.arange(len(rs))
    w = 0.58
    ax.bar(x, unique_cnt, width=w, color=INK, edgecolor="white", linewidth=0.6, label="Unique-source trees (1 seq)")
    ax.bar(x, dual_cnt, width=w, bottom=unique_cnt, color=RUST, edgecolor="white", linewidth=0.6, label="Dual-source trees (2 seqs)")
    ax.set_xticks(x)
    ax.set_xticklabels([f"r = {r}\n({s} seqs)" for r, s in zip(rs, total_seq)])
    ax.set_ylabel("Distinct Unlabeled Trees")
    ax.set_ylim(0, 265)
    ax.grid(axis="y", color="#E2E8F0", linewidth=0.7, zorder=0)
    ax.set_axisbelow(True)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    for i, (u, d, tot) in enumerate(zip(unique_cnt, dual_cnt, total_tree)):
        ax.text(x[i], tot + 6, f"{tot}\n({d} dual)", ha="center", va="bottom", fontsize=7.2, color=INK, fontweight="bold")
    ax.legend(loc="upper left")
    ax.set_title("(A)  T1 Enumeration: {8, 10, 12} (360→320)", loc="left", pad=8, fontsize=9.3)

    # Panel B: Schematic VL-001 and VL-017 initial-pair swap
    ax2 = fig.add_subplot(gs[0, 1])
    ax2.set_xlim(-0.25, 4.95)
    ax2.set_ylim(-0.18, 3.10)
    ax2.axis("off")

    # Box 1: VL-001
    box1 = mpatches.FancyBboxPatch((-0.15, 1.56), 4.95, 1.32, boxstyle="round,pad=0.06,rounding_size=0.10",
                                   facecolor=GRAY_BG, edgecolor=BORDER, linewidth=0.9, zorder=0)
    ax2.add_patch(box1)
    ax2.text(0.02, 2.68, "VL-001:  Y(1, 8, 10)   [10, 10]  ↔  [8, 12]", fontsize=7.9, fontweight="bold", color=INK)
    hx, hy = 1.55, 2.08
    _draw_arm(ax2, hx, hy, 0.0, 0.42, "1", color=TEAL, label_offset=-0.20)
    _draw_arm(ax2, hx, hy, -1.12, -0.22, "8 (a or b−2)", color=INK, label_offset=0.24, prefer_up=False)
    _draw_arm(ax2, hx, hy, 1.30, -0.22, "10 (b−2 or a)", color=RUST, label_offset=0.24, prefer_up=True)
    _draw_node(ax2, hx, hy, "3°", fc=TEAL_LIGHT, ec=TEAL, r=0.16)
    _draw_node(ax2, hx, hy + 0.42, "", fc=TEAL, ec=TEAL, r=0.07)
    _draw_node(ax2, hx - 1.12, hy - 0.22, "", fc=INK, ec=INK, r=0.07)
    _draw_node(ax2, hx + 1.30, hy - 0.22, "", fc=RUST, ec=RUST, r=0.07)
    ax2.text(3.92, 2.12, "a ≥ 4, b ≥ 6\n(a, b) ↔ (b−2, a+2)\nUnique if F fixed", ha="center", va="center",
             fontsize=6.8, color="#334155",
             bbox=dict(boxstyle="round,pad=0.26", facecolor="white", edgecolor=BORDER, lw=0.7))

    # Box 2: VL-017
    box2 = mpatches.FancyBboxPatch((-0.15, -0.06), 4.95, 1.40, boxstyle="round,pad=0.06,rounding_size=0.10",
                                   facecolor=GRAY_BG, edgecolor=BORDER, linewidth=0.9, zorder=0)
    ax2.add_patch(box2)
    ax2.text(0.02, 1.15, "VL-017:  C$_{30}$H$_{62}$   [10, 10, 10]  ↔  [8, 12, 10]", fontsize=7.9, fontweight="bold", color=INK)
    ax2.text(4.65, 1.15, "(same tail S = [10])", ha="right", fontsize=7.1, color=SLATE, fontweight="bold")
    t2x, t2y = 1.42, 0.64
    t3x, t3y = 3.12, 0.64
    _draw_arm(ax2, t2x, t2y, -0.98, -0.20, "8", color=INK, label_offset=0.19, prefer_up=True)
    _draw_arm(ax2, t2x, t2y, 0.0, 0.36, "10", color=RUST, label_offset=0.20)
    _draw_arm(ax2, t2x, t2y, t3x - t2x, 0.0, "2 edges", color=TEAL, label_offset=0.18)
    _draw_arm(ax2, t3x, t3y, 0.0, 0.36, "8", color=INK, label_offset=0.19)
    _draw_arm(ax2, t3x, t3y, 0.88, -0.20, "1 (leaf)", color=TEAL, label_offset=0.20, prefer_up=True)
    _draw_node(ax2, t2x, t2y, "3°", fc=TEAL_LIGHT, ec=TEAL, r=0.16)
    _draw_node(ax2, t3x, t3y, "3°", fc=TEAL_LIGHT, ec=TEAL, r=0.16)
    _draw_node(ax2, (t2x + t3x) / 2, t2y, "", fc="white", ec=TEAL, r=0.08)
    _draw_node(ax2, t2x - 0.98, t2y - 0.20, "", fc=INK, ec=INK, r=0.07)
    _draw_node(ax2, t2x, t2y + 0.36, "", fc=RUST, ec=RUST, r=0.07)
    _draw_node(ax2, t3x, t3y + 0.36, "", fc=INK, ec=INK, r=0.07)
    _draw_node(ax2, t3x + 0.88, t3y - 0.20, "", fc=TEAL, ec=TEAL, r=0.07)
    ax2.text(2.32, 0.09, "Fixed point: (4, 6) ↔ (4, 6)   |   Preimage size ≤ 2 (Theorem T1)", ha="center", va="center",
             fontsize=6.9, color="#334155")

    ax2.set_title("(B)  Initial-Pair Swap Symmetry (Lean T1)", loc="left", pad=8, fontsize=9.3)

    fig.subplots_adjust(left=0.075, right=0.985, top=0.88, bottom=0.14)
    fig.savefig(OUT_DIR / "fig1_t1_source_ambiguity.pdf", bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)


def make_fig2() -> None:
    d1 = json.loads((RESULTS_V3 / "d1_48set_audit.json").read_text(encoding="utf-8"))
    wa = json.loads((RESULTS_V3 / "d1_wadj_sensitivity.json").read_text(encoding="utf-8"))

    # Collect r=3 multisets
    r3_ms = [m["feedstock"] for m in wa["multisets"] if m["r"] == 3]
    labels = [",".join(str(v) for v in ms) for ms in r3_ms]
    m_vals, wadj_vals, w_vals, q_vals = [], [], [], []
    by_key = {(tuple(r["feedstock"]), r["regime"]): r["forward_count"] for r in d1["sets"]}
    wa_map = {tuple(r["feedstock"]): r["wadj_count"] for r in wa["multisets"]}
    for ms in r3_ms:
        t = tuple(ms)
        m_vals.append(by_key[(t, "M")])
        wadj_vals.append(wa_map[t])
        w_vals.append(by_key[(t, "W")])
        q_vals.append(by_key[(t, "Q")])

    fig = plt.figure(figsize=(9.5, 4.1))
    gs = fig.add_gridspec(1, 2, width_ratios=[1.10, 1.32], wspace=0.25)

    # Panel A: Y(1,8,10), Y(1,7,11), Y(2,7,10)
    ax = fig.add_subplot(gs[0, 0])
    ax.set_xlim(-0.1, 4.15)
    ax.set_ylim(-0.12, 3.38)
    ax.axis("off")

    cards = [
        (2.24, "A:  Y(1, 8, 10)   [10, 10]", "M: YES    W: YES    Q: YES", TEAL, (1.0, 0.34), (-0.75, -0.15), (0.85, -0.15), ("1", "8", "10"), None),
        (1.11, "B:  Y(1, 7, 11)   [10, 10]   (same v(G)!)", "M: NO     W: NO     Q: NO  (T2 refutes)", RUST, (1.0, 0.34), (-0.70, -0.15), (0.95, -0.15), ("1", "7", "11"), 0.16),
        (-0.02, "C:  Y(2, 7, 10)   [10, 10]   (W \\ M witness)", "M: NO     W: YES    Q: YES", GOLD, (1.0, 0.34), (-0.70, -0.15), (0.88, -0.15), ("2", "7", "10"), None),
    ]
    for y0, title, badge, col, a1, a2, a3, lbls, cut in cards:
        bg = mpatches.FancyBboxPatch((0.0, y0), 4.05, 0.98, boxstyle="round,pad=0.05,rounding_size=0.08",
                                     facecolor=GRAY_BG, edgecolor=col, linewidth=1.1, zorder=0)
        ax.add_patch(bg)
        ax.text(0.12, y0 + 0.80, title, fontsize=7.8, fontweight="bold", color=INK)
        ax.text(0.12, y0 + 0.10, badge, fontsize=7.2, fontweight="bold", color=col, zorder=6)
        hx, hy = 1.62, y0 + 0.48
        _draw_arm(ax, hx, hy, 0.0, a1[1] * 0.72, lbls[0], color=col, label_offset=0.18)
        _draw_arm(ax, hx, hy, a2[0], a2[1], lbls[1], color=INK, label_offset=0.19, prefer_up=True)
        _draw_arm(ax, hx, hy, a3[0], a3[1], lbls[2], color=col, cut_at=cut, label_offset=0.19, prefer_up=True)
        _draw_node(ax, hx, hy, "3°", fc="white", ec=col, r=0.13, fs=6.4)
        if cut is not None:
            ax.text(3.32, y0 + 0.48, "10-C tail cut\nleaves Y(1,1,7)\n(not a path!)", ha="center", va="center",
                    fontsize=6.8, color=RUST, bbox=dict(boxstyle="round,pad=0.22", facecolor="white", edgecolor=RUST_LIGHT, lw=0.7))
        elif "A:" in title:
            ax.text(3.32, y0 + 0.48, "deg: (3,16,1,0)\nedge: (2,1,0,14,\n2,0,0,0,0)", ha="center", va="center",
                    fontsize=6.6, color="#334155", bbox=dict(boxstyle="round,pad=0.22", facecolor="white", edgecolor=BORDER, lw=0.7))
        else:
            ax.text(3.32, y0 + 0.48, "walk to C2,\nthen 2,1-insert\n(10-C arm)", ha="center", va="center",
                    fontsize=6.8, color=GOLD, bbox=dict(boxstyle="round,pad=0.22", facecolor="white", edgecolor="#E6CE9D", lw=0.7))
    ax.set_title("(A)  Same-Count Separation (T2, Lean 4.36.0)", loc="left", pad=8, fontsize=9.3)

    # Panel B: D1 r=3 hierarchy across 10 trimer feedstocks
    ax2 = fig.add_subplot(gs[0, 1])
    y_pos = np.arange(len(labels))
    h = 0.20
    ax2.barh(y_pos + 1.5 * h, q_vals, height=h, color=RUST, label="Q (template coupling)")
    ax2.barh(y_pos + 0.5 * h, w_vals, height=h, color=INK, label="W (free chain-walking)")
    ax2.barh(y_pos - 0.5 * h, wadj_vals, height=h, color=TEAL, label=r"$W_{\mathrm{adj}}$ (adjacent walk)")
    ax2.barh(y_pos - 1.5 * h, m_vals, height=h, color=GOLD, label="M (pure 1,2-insertion)")
    ax2.set_yticks(y_pos)
    ax2.set_yticklabels([f"[{l}]" for l in labels], fontsize=7.6)
    ax2.set_xlabel("Exact Reachable Unlabeled Trees (D1, sym_diff = 0)")
    ax2.set_xlim(0, 1280)
    ax2.grid(axis="x", color="#E2E8F0", linewidth=0.7, zorder=0)
    ax2.set_axisbelow(True)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.legend(loc="lower right", fontsize=7.1)
    # Place [8,10,12] exact breakdown in open upper-right whitespace to avoid bar/label crowding
    idx_max = int(np.argmax(q_vals))
    ax2.text(0.98, 0.96,
             f"Peak [{labels[idx_max]}] counts:\n"
             f"Q: {q_vals[idx_max]}   W: {w_vals[idx_max]}\n"
             + r"$W_{\mathrm{adj}}$" + f": {wadj_vals[idx_max]}   M: {m_vals[idx_max]}",
             transform=ax2.transAxes, ha="right", va="top", fontsize=6.7, color=INK,
             bbox=dict(boxstyle="round,pad=0.30", facecolor=GRAY_BG, edgecolor=BORDER, lw=0.75))
    ax2.set_title(r"(B)  D1 $r=3$ Hierarchy: M < $W_{\mathrm{adj}}$ < W < Q", loc="left", pad=8, fontsize=9.3)

    fig.subplots_adjust(left=0.02, right=0.98, top=0.88, bottom=0.14)
    fig.savefig(OUT_DIR / "fig2_t2_t4_separations.pdf", bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)


def make_fig3() -> None:
    d2 = json.loads((RESULTS_V3 / "d2_ablation_summary.json").read_text(encoding="utf-8"))
    ab = {r["config"]: r for r in d2["ablation_table"]}

    fig = plt.figure(figsize=(10.0, 3.85))
    gs = fig.add_gridspec(1, 2, width_ratios=[1.02, 1.18], wspace=0.46)

    # Panel A: Total expansions for completed solvers
    ax = fig.add_subplot(gs[0, 0])
    order = ["B1", "B2_no_T4", "B2_no_T1", "B2_no_T2", "B2"]
    disp = ["B1 (unpruned)", "B2_no_T4", "B2_no_T1", "B2_no_T2", "B2 (T1+T2+T4)"]
    colors = [SLATE, RUST_LIGHT, GOLD, TEAL_LIGHT, TEAL]
    exps = [ab[k]["sum_real_expansions"] for k in order]
    times = [ab[k]["sum_real_time_s"] for k in order]
    y = np.arange(len(order))
    ax.barh(y, exps, height=0.58, color=colors, edgecolor="white", linewidth=0.7)
    ax.set_yticks(y)
    ax.set_yticklabels(disp, fontsize=7.9)
    ax.invert_yaxis()
    ax.set_ylim(5.85, -0.55)
    ax.set_xlabel("Total State Expansions (120 Queries, 100% Done)")
    ax.set_xlim(0, 980)
    ax.grid(axis="x", color="#E2E8F0", linewidth=0.7, zorder=0)
    ax.set_axisbelow(True)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    for yi, ex, tm in zip(y, exps, times):
        ax.text(ex + 14, yi, f"{ex} ({tm:.3f} s)", va="center", fontsize=7.1, fontweight="bold", color=INK)
    ax.text(0.98, 0.03, "Out-of-scale controls:  B0: 0/120 (0.02 s)  |  B1_fwd: 40/120 (42,128 exp, 404.9 s)\n640 definitive runs: 0/520 cross-config (0/120 B2 vs. B1)  |  200 UNKNOWN  |  V3.2 timings",
            transform=ax.transAxes, ha="right", va="bottom", fontsize=5.9, color="#334155",
            bbox=dict(boxstyle="round,pad=0.26", facecolor=GRAY_BG, edgecolor=BORDER, lw=0.7))
    ax.set_title("(A)  D2 Stress-Test Ablation: Exp. & Verified Time", loc="left", pad=8, fontsize=9.0)

    # Panel B: Forest plot of stratified bootstrap 95% CI reductions (B2 vs B1)
    ax2 = fig.add_subplot(gs[0, 1])
    rows = [
        ("All 120 (exp.)", d2["b2_vs_b1_all_penalized_expansions"], TEAL),
        ("All 120 (verif. time)", d2["b2_vs_b1_all_penalized_time_s"], INK),
        ("W + Q, 80 (exp.)", d2["b2_vs_b1_wq_only_penalized_expansions"], TEAL),
        ("M only, 40 (exp.)", d2["b2_vs_b1_by_regime"]["M"]["penalized_expansions"], GOLD),
        ("W only, 40 (exp.)", d2["b2_vs_b1_by_regime"]["W"]["penalized_expansions"], SLATE),
        ("Q only, 40 (exp.)", d2["b2_vs_b1_by_regime"]["Q"]["penalized_expansions"], RUST),
        ("Excl. T4-neg, 108", d2["posthoc_sensitivity"]["excl_12_t4_targeted_neg_108"], GOLD),
    ]
    y2 = np.arange(len(rows))
    ax2.axvline(25.0, color=RUST, linestyle="--", linewidth=1.1, label="≥25% gate", zorder=1)
    ax2.axvline(0.0, color="#64748B", linewidth=0.8, zorder=1)
    for i, (lbl, stats, col) in enumerate(rows):
        pt = 100.0 * stats["point_reduction"]
        lo = 100.0 * stats["ci95_lo"]
        hi = 100.0 * stats["ci95_hi"]
        ax2.errorbar(pt, i, xerr=[[pt - lo], [hi - pt]], fmt="o", color=col, ecolor=col,
                     elinewidth=2.0, capsize=4, markersize=6.2, zorder=4)
        tx = 27.2 if "W only" in lbl else hi + 2.2
        ax2.text(tx, i, f"{pt:.1f}% [{lo:.1f}, {hi:.1f}]", va="center", fontsize=6.7, color=INK, fontweight="bold",
                 bbox=dict(facecolor="white", edgecolor="none", pad=1.5, alpha=1.0), zorder=5)
    ax2.set_yticks(y2)
    ax2.set_yticklabels([r[0] for r in rows], fontsize=7.8)
    ax2.invert_yaxis()
    ax2.set_xlabel("Paired Reduction vs. B1 (%) with 95% CI")
    ax2.set_xlim(-3, 130)
    ax2.grid(axis="x", color="#E2E8F0", linewidth=0.7, zorder=0)
    ax2.set_axisbelow(True)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.legend(loc="lower right", fontsize=6.6)
    ax2.set_title("(B)  Paired Reductions vs. B1 (2,000 boot.)", loc="left", pad=8, fontsize=9.0)

    fig.subplots_adjust(left=0.13, right=0.985, top=0.88, bottom=0.16)
    fig.savefig(OUT_DIR / "fig3_d2_blind_ablation.pdf", bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)


def make_fig4() -> None:
    d3_rows = list(csv.DictReader((RESULTS_V3 / "d3_literature_eval_table.csv").open(encoding="utf-8")))
    wp1 = list(csv.DictReader((RESULTS_V3 / "wp1_nested_c30_extrapolation.csv").open(encoding="utf-8")))
    wp3 = list(csv.DictReader((RESULTS_V3 / "wp3_strong_baselines_c30.csv").open(encoding="utf-8")))

    fig = plt.figure(figsize=(9.8, 4.45))
    gs = fig.add_gridspec(1, 2, width_ratios=[1.10, 1.18], wspace=0.32)

    # Panel A: D3 Grade-A verdict matrix (12 skeletons, 14 rows, 56/56 verified certs)
    ax = fig.add_subplot(gs[0, 0])
    regs = ["M", "W", "W_adj", "Q"]
    row_labels = []
    mat = np.zeros((len(d3_rows), len(regs)))
    cell_txt = []
    short_names = {
        "D3-A01": "A01 C8 (4-4)†",
        "D3-A02": "A02 H2H C12 (6-6)*",
        "D3-A03": "A03 O2H C16 (8-8)",
        "D3-A04": "A04 D2H C20",
        "D3-A05": "A05 n-C16 (8-8)‡",
        "D3-A06": "A06 C12 (6-6)†",
        "D3-A07": "A07 BPAOL1",
        "D3-A08": "A08 H3H C18 (6×3)*",
        "D3-A09": "A09 O3H C24 (8×3)",
        "D3-A10": "A10 H4H C24 (6×4)*",
        "D3-A11": "A11 O4H C32 (8×4)",
        "D3-A12": "A12 D22h C40 (10×4)§",
    }
    for i, r in enumerate(d3_rows):
        eid = r["entry_id"]
        fs = r["feedstock_tested"]
        if eid == "D3-A04":
            tag = "†" if fs == "8-12" else ""
            row_labels.append(f"{short_names[eid]} ({fs}){tag}")
        elif eid == "D3-A07":
            row_labels.append(f"{short_names[eid]} ({fs})†")
        else:
            row_labels.append(short_names[eid])
        row_t = []
        for j, reg in enumerate(regs):
            v = r[reg]
            mat[i, j] = 1.0 if v == "YES" else 0.0
            row_t.append("YES" if v == "YES" else "NO")
        cell_txt.append(row_t)

    cmap = matplotlib.colors.ListedColormap(["#F3D5CC", "#BCE0DC"])
    ax.imshow(mat, aspect="auto", cmap=cmap, vmin=0, vmax=1)
    ax.set_xticks(np.arange(len(regs)))
    ax.set_xticklabels(["M", "W", r"$W_{\mathrm{adj}}$", "Q"], fontsize=8.3, fontweight="bold")
    ax.set_yticks(np.arange(len(row_labels)))
    ax.set_yticklabels(row_labels, fontsize=6.4)
    for i in range(len(d3_rows)):
        for j in range(len(regs)):
            txt = cell_txt[i][j]
            col = TEAL if txt == "YES" else RUST
            ax.text(j, i, txt, ha="center", va="center", fontsize=6.5, fontweight="bold", color=col)
    # Cell grid lines
    ax.set_xticks(np.arange(-0.5, len(regs), 1), minor=True)
    ax.set_yticks(np.arange(-0.5, len(d3_rows), 1), minor=True)
    ax.grid(which="minor", color="white", linestyle="-", linewidth=1.3)
    ax.tick_params(which="minor", bottom=False, left=False)
    for sp in ax.spines.values():
        sp.set_visible(False)
    ax.set_title("(A)  D3 Grade-A Evaluation (12/12 SHA-16)", loc="left", pad=8, fontsize=9.2)

    # Panel B: WP1/WP3 honest C30+ RMSE on 4 viscosity targets
    ax2 = fig.add_subplot(gs[0, 1])
    t_list = ["log10_eta40", "log10_eta100", "log10_nu40", "log10_nu100"]
    t_disp = ["log₁₀ η₄₀", "log₁₀ η₁₀₀", "log₁₀ ν₄₀", "log₁₀ ν₁₀₀"]
    wp1_map = {(r["target"], r["selection_scope"]): r for r in wp1}
    wp3_map = {(r["target"], r["method"]): r for r in wp3}

    methods = [
        ("VeriChem nested\n(Set_A/Ridge)", lambda t: float(wp1_map[(t, "ALL_FS_NESTED_WINNER")]["rmse"]), INK),
        ("Within-Set_B CV\n(Ridge, cov = 100%)", lambda t: float(wp1_map[(t, "PER_FS_Set_B")]["rmse"]), TEAL),
        ("MorganFP+3D", lambda t: float(wp3_map[(t, "MorganFP_plus_3D")]["rmse"]), GOLD),
        ("WL-Kernel KRR", lambda t: float(wp3_map[(t, "WL_GraphKernel_KRR")]["rmse"]), SLATE),
        ("MorganFP 2048", lambda t: float(wp3_map[(t, "MorganFP_2048")]["rmse"]), RUST),
    ]
    x = np.arange(len(t_list))
    bw = 0.155
    offsets = np.linspace(-2 * bw, 2 * bw, len(methods))
    for (lbl, fn, col), off in zip(methods, offsets):
        vals = [fn(t) for t in t_list]
        ax2.bar(x + off, vals, width=bw, color=col, edgecolor="white", linewidth=0.5, label=lbl)
    ax2.set_xticks(x)
    ax2.set_xticklabels(t_disp, fontsize=8.1)
    ax2.set_ylabel("C30+ Extrapolation RMSE (log₁₀ units)")
    ax2.set_ylim(0, 0.94)
    ax2.grid(axis="y", color="#E2E8F0", linewidth=0.7, zorder=0)
    ax2.set_axisbelow(True)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.legend(loc="upper right", fontsize=6.1, ncol=2)
    ax2.text(0.02, 0.97, "n₄ = 0 in C30+ (n = 8–10)\nNested Set_A cov: 25–50%\nRDKit2D+3D Ipc err.\n(0.87–194.6)",
             transform=ax2.transAxes, ha="left", va="top", fontsize=6.0, color="#334155",
             bbox=dict(boxstyle="round,pad=0.22", facecolor=GRAY_BG, edgecolor=BORDER, lw=0.6))
    ax2.set_title("(B)  C30+ Viscosity Audit (WP1 / WP3)", loc="left", pad=8, fontsize=9.2)

    fig.subplots_adjust(left=0.14, right=0.985, top=0.88, bottom=0.14)
    fig.savefig(OUT_DIR / "fig4_d3_and_qspr_audit.pdf", bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)


def make_toc_graphic() -> None:
    """Generate ACS JCTC compliant TOC Graphic: exactly 3.25 in x 1.75 in (300+ DPI)."""
    fig = plt.figure(figsize=(3.25, 1.75))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, 3.25)
    ax.set_ylim(0, 1.75)
    ax.axis("off")

    # Background panels (borderless outer canvas to avoid double border inside achemso tocentry)
    ax.add_patch(mpatches.Rectangle((0, 0), 3.25, 1.75, facecolor="#FFFFFF", edgecolor="none"))
    ax.add_patch(mpatches.Rectangle((0, 1.41), 3.25, 0.34, facecolor=INK, edgecolor="none"))
    ax.text(1.625, 1.58, "VeriChem-PAO V3  •  Pure-Std Lean 4.36.0", ha="center", va="center",
            fontsize=7.3, fontweight="bold", color="white")

    # Left card: Feedstock ambiguity (T1)
    ax.add_patch(mpatches.FancyBboxPatch((0.09, 0.14), 1.42, 1.15,
                                         boxstyle="round,pad=0.03,rounding_size=0.06",
                                         facecolor=GRAY_BG, edgecolor=TEAL, linewidth=0.9))
    ax.text(0.80, 1.16, "T1: Feedstock Source", ha="center", va="center", fontsize=6.6, fontweight="bold", color=TEAL)
    ax.text(0.80, 0.96, "[10, 10]   ↔   [8, 12]", ha="center", va="center", fontsize=6.9, fontweight="bold", color=INK)
    # Mini Y(1,8,10) skeleton
    hx, hy = 0.72, 0.54
    ax.plot([hx, hx], [hy, hy + 0.24], color=TEAL, lw=1.6)
    ax.plot([hx, hx - 0.44], [hy, hy - 0.11], color=INK, lw=1.6)
    ax.plot([hx, hx + 0.54], [hy, hy - 0.11], color=RUST, lw=1.6)
    ax.add_patch(mpatches.Circle((hx, hy), 0.055, facecolor=TEAL_LIGHT, edgecolor=TEAL, lw=0.9, zorder=4))
    ax.text(0.80, 0.28, "≤ 2 sequences (iff)\nunique once F fixed", ha="center", va="center",
            fontsize=6.3, color="#334155")

    # Arrow between cards
    ax.annotate("", xy=(1.74, 0.71), xytext=(1.55, 0.71),
                arrowprops=dict(arrowstyle="-|>", color=RUST, lw=1.4))

    # Right card: Certified Reachability & Exclusion (T2-T4)
    ax.add_patch(mpatches.FancyBboxPatch((1.77, 0.14), 1.39, 1.15,
                                         boxstyle="round,pad=0.03,rounding_size=0.06",
                                         facecolor=GRAY_BG, edgecolor=RUST, linewidth=0.9))
    ax.text(2.465, 1.16, "T2–T4: Certified Search", ha="center", va="center", fontsize=6.6, fontweight="bold", color=RUST)
    ax.text(2.465, 0.93, "289 Lean Theorems", ha="center", va="center", fontsize=6.5, fontweight="bold", color=INK)
    ax.text(2.465, 0.72, "YES: Trace + Bijection", ha="center", va="center", fontsize=6.2, color=TEAL, fontweight="bold")
    ax.text(2.465, 0.53, "NO: Short / Closed-Set", ha="center", va="center", fontsize=6.2, color=RUST, fontweight="bold")
    ax.text(2.465, 0.29, "236 certificates replayed\n0/222 B1 disagreements", ha="center", va="center",
            fontsize=5.9, color="#334155")

    fig.savefig(OUT_DIR / "toc_graphic.pdf")
    fig.savefig(OUT_DIR / "toc_graphic.png", dpi=300)
    plt.close(fig)


def main() -> None:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    make_fig1()
    make_fig2()
    make_fig3()
    make_fig4()
    make_toc_graphic()
    for p in sorted(OUT_DIR.glob("*")):
        print(f"Wrote {p.relative_to(ROOT)} ({p.stat().st_size:,} bytes)")


if __name__ == "__main__":
    main()
