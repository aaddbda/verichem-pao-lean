"""Read-only, canonicalizer-decoupled structural audit of all 33 archived `reverse_closed_set_neg` certs.

Zero helper imports from `v3_verify.py`: uses an independent local nested-tuple canonical tree
encoder (BFS tree-center finding + recursive sorted tuple encoding), local BFS component
extraction, local subgraph induction, and local multiset deduction.

Without modifying any frozen `*.jsonl` certificate archive, expands each of the 33 certificates
(`12 D2 + 19 D2_holdout + 2 D3`) under pure structural `RevPeelStep`:
  - First pass skips `T2` pruning and retains `T4` cutoffs (`i = r - 1 - 2*n4 + m44 == -1`):
    180 expanded states (incl. 1 extra `W` parent `H039`), 21 extra `T4` leaf parent states
    across 7 `Q` certificates (`D2-117..120, H053, H056, H059`), and 26 branched monomer leaves
    encountered under `T4`-only cutoffs (monomers are checked before `T4`).
  - Second pass removes BOTH `T2` and `T4` cutoffs: 207 non-monomer states + 35 branched monomer
    leaves, 0 reachable linear monomers.

Output: `results/v3/reverse33_structural_audit.json`.
"""

from __future__ import annotations

import json
import pathlib
import sys
from collections import Counter, deque
from typing import Dict, List, Optional, Set, Tuple

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from generate_virtual_library import mixed_dimer, trimer_quat_macromonomer  # noqa: E402
from v3_rules import check_t4_quaternary_invariants, edges_to_adj  # noqa: E402
from verichem_mirror import linear_chain  # noqa: E402

DATA_V3 = ROOT / "data" / "v3"
RESULTS_V3 = ROOT / "results" / "v3"

Feedstock = Tuple[int, ...]
CanonTree = Tuple["CanonTree", ...]
CanonState = Tuple[CanonTree, Feedstock]


def _local_adj(n: int, edges: List[Tuple[int, int]]) -> List[List[int]]:
    adj: List[List[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    return adj


def _local_deduct(rem_f: Feedstock, args: Tuple[int, ...]) -> Optional[Feedstock]:
    counts = Counter(rem_f)
    for x in args:
        if counts[x] <= 0:
            return None
        counts[x] -= 1
    out: List[int] = []
    for k in sorted(counts.keys()):
        out.extend([k] * counts[k])
    return tuple(out)


def _local_component(adj: List[List[int]], start: int, blocked: int) -> List[int]:
    visited = {start, blocked}
    stack = [start]
    comp: List[int] = []
    while stack:
        x = stack.pop()
        comp.append(x)
        for y in adj[x]:
            if y not in visited:
                visited.add(y)
                stack.append(y)
    return comp


def _local_induce(adj: List[List[int]], verts: List[int]) -> Tuple[List[List[int]], List[Tuple[int, int]], Dict[int, int]]:
    vmap = {v: i for i, v in enumerate(verts)}
    vset = set(verts)
    padj: List[List[int]] = [[] for _ in range(len(verts))]
    pedges: List[Tuple[int, int]] = []
    for v in verts:
        iv = vmap[v]
        for nb in adj[v]:
            if nb in vset:
                inb = vmap[nb]
                padj[iv].append(inb)
                if inb < iv:
                    pedges.append((iv, inb))
    return padj, pedges, vmap


def _local_rooted_tuple(adj: List[List[int]], root: int) -> CanonTree:
    """Independent iterative nested-tuple rooted tree canonicalizer."""
    parent = [-1] * len(adj)
    order: List[int] = [root]
    parent[root] = root
    for x in order:
        for y in adj[x]:
            if parent[y] == -1:
                parent[y] = x
                order.append(y)
    enc: List[CanonTree] = [()] * len(adj)
    for x in reversed(order):
        kids = [enc[y] for y in adj[x] if y != parent[x]]
        kids.sort()
        enc[x] = tuple(kids)
    return enc[root]


def _local_tree_centers(adj: List[List[int]]) -> List[int]:
    n = len(adj)
    if n <= 2:
        return list(range(n))
    deg = [len(nb) for nb in adj]
    leaves = [i for i in range(n) if deg[i] <= 1]
    remaining = n
    while remaining > 2:
        remaining -= len(leaves)
        nxt: List[int] = []
        for lf in leaves:
            deg[lf] = -1
            for nb in adj[lf]:
                if deg[nb] > 0:
                    deg[nb] -= 1
                    if deg[nb] == 1:
                        nxt.append(nb)
        leaves = nxt
    return sorted(leaves)


def _local_canon_state(adj: List[List[int]], rem_f: Feedstock) -> CanonState:
    centers = _local_tree_centers(adj)
    best = min(_local_rooted_tuple(adj, c) for c in centers)
    return (best, tuple(sorted(rem_f)))


def _pure_structural_peels(
    adj: List[List[int]],
    rem_f: Feedstock,
    regime: str,
) -> List[Tuple[List[List[int]], List[Tuple[int, int]], Feedstock]]:
    """Pure `RevPeelStep` predecessor enumeration (ZERO `T4`/`T2` pruning)."""
    n = len(adj)
    r = len(rem_f)
    lens_sorted = sorted(set(rem_f))
    c_rem = Counter(rem_f)
    tmpl_cache: Dict[Tuple[str, Tuple[int, ...]], CanonTree] = {}

    def _tmpl(kind: str, args: Tuple[int, ...]) -> CanonTree:
        k = (kind, args)
        if k not in tmpl_cache:
            if kind == "insert12":
                t = linear_chain(args[0])
                tmpl_cache[k] = _local_rooted_tuple(_local_adj(t.num_carbons, t.edges), 1)
            elif kind == "insert21":
                t = linear_chain(args[0])
                tmpl_cache[k] = _local_rooted_tuple(_local_adj(t.num_carbons, t.edges), 0)
            elif kind == "coupleDimer":
                t = mixed_dimer(args[0], args[1])
                tmpl_cache[k] = _local_rooted_tuple(_local_adj(t.num_carbons, t.edges), 0)
            else:
                t = trimer_quat_macromonomer(args[0], args[1], args[2])
                tmpl_cache[k] = _local_rooted_tuple(_local_adj(t.num_carbons, t.edges), 0)
        return tmpl_cache[k]

    dimer_by_sz: Dict[int, List[Tuple[int, int]]] = {}
    if regime == "Q" and r >= 3:
        for L1 in lens_sorted:
            for L2 in lens_sorted:
                if L1 == L2 and c_rem[L1] < 2:
                    continue
                dimer_by_sz.setdefault(L1 + L2, []).append((L1, L2))
    trimer_by_sz: Dict[int, List[Tuple[int, int, int]]] = {}
    if regime == "Q" and r >= 4:
        for L1 in lens_sorted:
            for L2 in lens_sorted:
                for L3 in lens_sorted:
                    need = Counter((L1, L2, L3))
                    if all(c_rem[kk] >= vv for kk, vv in need.items()):
                        trimer_by_sz.setdefault(L1 + L2 + L3, []).append((L1, L2, L3))

    out: List[Tuple[List[List[int]], List[Tuple[int, int]], Feedstock]] = []
    seen: Set[CanonState] = set()
    for u in range(n):
        deg_par = len(adj[u]) - 1
        if deg_par < 0 or deg_par > 2:
            continue
        if regime == "M" and deg_par != 1:
            continue
        for v in adj[u]:
            comp = _local_component(adj, v, u)
            csz = len(comp)
            if csz < 4 or csz >= n:
                continue
            cset = set(comp)
            badj, _, bmap = _local_induce(adj, comp)
            bcode = _local_rooted_tuple(badj, bmap[v])
            matched: List[Tuple[int, ...]] = []
            if csz in c_rem:
                if bcode == _tmpl("insert12", (csz,)):
                    if regime != "M":
                        matched.append((csz,))
                    elif deg_par == 1:
                        matched.append((csz,))
                if regime != "M" and bcode == _tmpl("insert21", (csz,)):
                    matched.append((csz,))
            if regime == "Q" and csz in dimer_by_sz:
                for L1, L2 in dimer_by_sz[csz]:
                    if bcode == _tmpl("coupleDimer", (L1, L2)):
                        matched.append((L1, L2))
            if regime == "Q" and csz in trimer_by_sz:
                for L1, L2, L3 in trimer_by_sz[csz]:
                    if bcode == _tmpl("coupleTrimer", (L1, L2, L3)):
                        matched.append((L1, L2, L3))
            if not matched:
                continue
            p_verts = [x for x in range(n) if x not in cset]
            padj, pedges, _ = _local_induce(adj, p_verts)
            for args in matched:
                rnext = _local_deduct(rem_f, args)
                if rnext is None:
                    continue
                sk = _local_canon_state(padj, rnext)
                if sk not in seen:
                    seen.add(sk)
                    out.append((padj, pedges, rnext))
    return out


def _audit_one(
    label: str,
    cid: str,
    n: int,
    edges: List[Tuple[int, int]],
    F: Feedstock,
    regime: str,
    cert: dict,
) -> Dict[str, object]:
    # Compute independent local canonical states for all archived certificate entries
    archived_by_canon: Dict[CanonState, dict] = {}
    for st in cert["states"]:
        sn = int(st["n"])
        ses = [(int(a), int(b)) for a, b in st["edges"]]
        srem = tuple(sorted(int(x) for x in st["rem_f"]))
        sadj = _local_adj(sn, ses)
        archived_by_canon[_local_canon_state(sadj, srem)] = st
    assert len(archived_by_canon) == len(cert["states"]), f"Canonical collision in archived states of {cid}"

    root_adj = edges_to_adj(n, edges)
    assert root_adj is not None

    # Pass 1: skip T2 pruning, retain T4 cutoffs (monomers classified before T4)
    root_ck = _local_canon_state(root_adj, F)
    q: deque[Tuple[List[List[int]], List[Tuple[int, int]], Feedstock]] = deque([(root_adj, edges, F)])
    seen_all: Set[CanonState] = {root_ck}
    expanded_keys: Set[CanonState] = set()
    extra_t4_leaves: List[Dict[str, object]] = []
    extra_non_t4_states: List[Dict[str, object]] = []
    branched_monomer_leaves = 0
    reachable_monomers = 0

    while q:
        c_adj, c_edges, c_rem = q.popleft()
        ck = _local_canon_state(c_adj, c_rem)
        cn = len(c_adj)
        if len(c_rem) == 1:
            if cn == c_rem[0] and all(len(nb) <= 2 for nb in c_adj):
                reachable_monomers += 1
            else:
                branched_monomer_leaves += 1
            continue
        if regime == "Q":
            t4 = check_t4_quaternary_invariants(cn, c_edges, len(c_rem))
            if not t4["valid"]:
                assert int(t4["i_insert"]) == -1, f"Unexpected T4 reason on {cid}: {t4}"
                if ck not in archived_by_canon:
                    extra_t4_leaves.append({
                        "nC": cn,
                        "rem_f": list(c_rem),
                        "q_n4": int(t4["q_n4"]),
                        "m_m44": int(t4["m_m44"]),
                        "i_insert": int(t4["i_insert"]),
                        "d_dimer": int(t4["d_dimer"]),
                        "t_trimer": int(t4["t_trimer"]),
                        "reason": str(t4["reason"]),
                        "edges": [[a, b] for a, b in c_edges],
                    })
                continue
        if ck not in archived_by_canon:
            extra_non_t4_states.append({
                "nC": cn,
                "rem_f": list(c_rem),
                "edges": [[a, b] for a, b in c_edges],
            })
        expanded_keys.add(ck)
        for padj, pedges, rnext in _pure_structural_peels(c_adj, c_rem, regime):
            sk = _local_canon_state(padj, rnext)
            if sk not in seen_all:
                seen_all.add(sk)
                q.append((padj, pedges, rnext))

    assert reachable_monomers == 0, f"Found reachable monomer in {cid}!"

    # Pass 2: completely unpruned traversal (no T2 and no T4 cutoffs)
    qu: deque[Tuple[List[List[int]], List[Tuple[int, int]], Feedstock]] = deque([(root_adj, edges, F)])
    seen_u: Set[CanonState] = {root_ck}
    u_non_monomer = 0
    u_branched_monomer = 0
    u_linear_monomer = 0
    while qu:
        c_adj, c_edges, c_rem = qu.popleft()
        cn = len(c_adj)
        if len(c_rem) == 1:
            if cn == c_rem[0] and all(len(nb) <= 2 for nb in c_adj):
                u_linear_monomer += 1
            else:
                u_branched_monomer += 1
            continue
        u_non_monomer += 1
        for padj, pedges, rnext in _pure_structural_peels(c_adj, c_rem, regime):
            sk = _local_canon_state(padj, rnext)
            if sk not in seen_u:
                seen_u.add(sk)
                qu.append((padj, pedges, rnext))
    assert u_linear_monomer == 0, f"Found reachable monomer in unpruned traversal of {cid}!"

    t2_archived = sum(1 for st in archived_by_canon.values() if st.get("short_neg") == "short_neg_T2")
    return {
        "dataset": label,
        "id": cid,
        "regime": regime,
        "archived_states": len(archived_by_canon),
        "archived_t2_tagged_states": t2_archived,
        "structural_expanded_states": len(expanded_keys),
        "extra_t4_leaves_count": len(extra_t4_leaves),
        "extra_non_t4_states_count": len(extra_non_t4_states),
        "branched_monomer_leaves_count": branched_monomer_leaves,
        "unpruned_non_monomer_states": u_non_monomer,
        "unpruned_branched_monomer_leaves": u_branched_monomer,
        "unpruned_reachable_linear_monomers": u_linear_monomer,
        "extra_t4_leaves": extra_t4_leaves,
        "extra_non_t4_states": extra_non_t4_states,
        "reachable_monomers": reachable_monomers,
    }


def main() -> None:
    sources = [
        ("D2", RESULTS_V3 / "d2_b2_certificates.jsonl", DATA_V3 / "d2_blind_120.jsonl"),
        ("D2_holdout", RESULTS_V3 / "d2_holdout_certificates.jsonl", DATA_V3 / "d2_holdout_60.jsonl"),
        ("D3", RESULTS_V3 / "d3_certificates.jsonl", None),
    ]
    records: List[Dict[str, object]] = []
    by_dataset: Dict[str, int] = {}

    for label, cert_file, data_file in sources:
        qmap = {}
        if data_file is not None:
            for ln in data_file.read_text(encoding="utf-8").splitlines():
                o = json.loads(ln)
                qmap[o["query_id"]] = (o["nC"], [tuple(e) for e in o["edges"]], tuple(o["feedstock"]), o["regime"])
        cnt = 0
        for ln in cert_file.read_text(encoding="utf-8").splitlines():
            rec = json.loads(ln)
            cert = rec["cert"]
            if cert.get("type") != "reverse_closed_set_neg":
                continue
            cnt += 1
            if data_file is not None:
                cid = rec["query_id"]
                n, edges, F, reg = qmap[cid]
            else:
                cid = f"{rec['entry_id']}_{'-'.join(str(x) for x in rec['feedstock'])}_{rec['regime']}"
                n, edges, F, reg = rec["nC"], [tuple(e) for e in rec["edges"]], tuple(rec["feedstock"]), rec["regime"]
            records.append(_audit_one(label, cid, n, edges, F, reg, cert))
        by_dataset[label] = cnt

    total_certs = len(records)
    total_archived = sum(int(r["archived_states"]) for r in records)
    total_t2_tagged = sum(int(r["archived_t2_tagged_states"]) for r in records)
    total_expanded = sum(int(r["structural_expanded_states"]) for r in records)
    total_extra_t4 = sum(int(r["extra_t4_leaves_count"]) for r in records)
    total_extra_non_t4 = sum(int(r["extra_non_t4_states_count"]) for r in records)
    total_branched_leaves = sum(int(r["branched_monomer_leaves_count"]) for r in records)
    total_u_non_monomer = sum(int(r["unpruned_non_monomer_states"]) for r in records)
    total_u_branched = sum(int(r["unpruned_branched_monomer_leaves"]) for r in records)
    q_extra_ids = [str(r["id"]) for r in records if int(r["extra_t4_leaves_count"]) > 0]
    w_extra_ids = [str(r["id"]) for r in records if int(r["extra_non_t4_states_count"]) > 0]

    assert total_certs == 33, total_certs
    assert by_dataset == {"D2": 12, "D2_holdout": 19, "D3": 2}, by_dataset
    assert total_archived == 179, total_archived
    assert total_t2_tagged == 62, total_t2_tagged
    assert total_extra_t4 == 21, total_extra_t4
    assert total_extra_non_t4 == 1, total_extra_non_t4
    assert total_expanded == 180, total_expanded
    assert total_expanded + total_extra_t4 == 201
    assert total_branched_leaves == 26, total_branched_leaves
    assert total_u_non_monomer == 207, total_u_non_monomer
    assert total_u_branched == 35, total_u_branched
    assert sorted(q_extra_ids) == ["D2-117", "D2-118", "D2-119", "D2-120", "H053", "H056", "H059"], q_extra_ids
    assert w_extra_ids == ["H039"], w_extra_ids

    out = {
        "audit_name": "reverse33_pure_structural_revpeelstep_audit",
        "canonicalizer_decoupled_from_v3_verify": True,
        "canonicalizer_method": "local_bfs_tree_center_nested_tuple_zero_v3_verify_imports",
        "total_certificates": total_certs,
        "by_dataset": by_dataset,
        "total_archived_states": total_archived,
        "archived_t2_tagged_states": total_t2_tagged,
        "structural_expanded_states_without_t2_pruning": total_expanded,
        "extra_t4_pruned_leaves_total": total_extra_t4,
        "extra_t4_leaf_certificates": sorted(q_extra_ids),
        "extra_t4_all_i_insert_eq_neg1": True,
        "extra_non_t4_states_without_t2_pruning_total": total_extra_non_t4,
        "extra_non_t4_certificates": w_extra_ids,
        "total_structural_non_monomer_closed_states": total_expanded + total_extra_t4,
        "total_structural_closed_states": total_expanded + total_extra_t4,
        "branched_monomer_leaves_with_t4_cutoff": total_branched_leaves,
        "branched_monomer_leaves_note": "Branched monomer leaves encountered under T4-only cutoffs (skipping T2 pruning; monomers classified prior to T4).",
        "unpruned_non_monomer_states": total_u_non_monomer,
        "unpruned_branched_monomer_leaves": total_u_branched,
        "unpruned_reachable_linear_monomers": 0,
        "reachable_monomers_found": 0,
        "certificates": records,
    }
    out_path = RESULTS_V3 / "reverse33_structural_audit.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"DONE reverse33 (decoupled): {total_certs} certs, archived={total_archived}, expanded={total_expanded}, extra_T4={total_extra_t4}, extra_non_T4={total_extra_non_t4}, branched_t4={total_branched_leaves}, unpruned={total_u_non_monomer}+{total_u_branched}")


if __name__ == "__main__":
    main()
