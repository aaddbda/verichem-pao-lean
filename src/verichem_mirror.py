"""Exact Python mirror of the pure-Std Lean 4.36.0 VeriChem-PAO kernel.

Provides:
  - 1:1 data structures matching Core, Polytope, Catalysis, and Checker modules
  - Exact execution of catalytic rewrite rules and raw-proposal auditing
  - RDKit molecule conversion & baseline Tier-1 / Tier-2 checkers
  - Compact Lean 4.36.0 certificate / proposal emitters for kernel replay
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, List, Optional, Tuple

from rdkit import Chem


# ---------------------------------------------------------------------------
# Core: CarbonTree
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class CarbonTree:
    """Immutable finite rooted carbon skeleton mirroring VeriChemCore.CarbonTree."""

    parents: Tuple[int, ...]  # parents[i] is parent of vertex (i + 1)

    @staticmethod
    def base() -> "CarbonTree":
        return CarbonTree(())

    def attach(self, parent: int) -> "CarbonTree":
        return CarbonTree(self.parents + (parent,))

    @property
    def num_carbons(self) -> int:
        return len(self.parents) + 1

    def well_formed(self) -> bool:
        for i, p in enumerate(self.parents):
            if p < 0 or p >= i + 1:
                return False
        return True

    @property
    def edges(self) -> List[Tuple[int, int]]:
        # Matches Lean ordering: newest edge first
        return [(i + 1, p) for i, p in reversed(list(enumerate(self.parents)))]

    def degrees(self) -> List[int]:
        d = [0] * self.num_carbons
        for a, b in self.edges:
            if 0 <= a < len(d):
                d[a] += 1
            if 0 <= b < len(d):
                d[b] += 1
        return d

    def deg(self, v: int) -> int:
        if v < 0 or v >= self.num_carbons:
            return 0
        cnt = 0
        for a, b in self.edges:
            if a == v:
                cnt += 1
            if b == v:
                cnt += 1
        return cnt

    def check_valence(self) -> bool:
        return all(x <= 4 for x in self.degrees())

    @property
    def num_hydrogens(self) -> int:
        return sum(max(0, 4 - x) for x in self.degrees())


# ---------------------------------------------------------------------------
# Polytope: DegCounts, EdgeDegVec, InP0Cone
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class DegCounts:
    n1: int
    n2: int
    n3: int
    n4: int


@dataclass(frozen=True)
class EdgeDegVec:
    m12: int
    m13: int
    m14: int
    m22: int
    m23: int
    m24: int
    m33: int
    m34: int
    m44: int

    @property
    def total_edges(self) -> int:
        return (
            self.m12 + self.m13 + self.m14
            + self.m22 + self.m23 + self.m24
            + self.m33 + self.m34 + self.m44
        )


def deg_counts(t: CarbonTree) -> DegCounts:
    ds = t.degrees()
    return DegCounts(
        n1=sum(1 for x in ds if x == 1),
        n2=sum(1 for x in ds if x == 2),
        n3=sum(1 for x in ds if x == 3),
        n4=sum(1 for x in ds if x == 4),
    )


def edge_deg_vec(t: CarbonTree) -> EdgeDegVec:
    ds = t.degrees()
    counts: Dict[Tuple[int, int], int] = {
        (1, 2): 0, (1, 3): 0, (1, 4): 0,
        (2, 2): 0, (2, 3): 0, (2, 4): 0,
        (3, 3): 0, (3, 4): 0, (4, 4): 0,
    }
    for a, b in t.edges:
        da, db = ds[a], ds[b]
        key = (min(da, db), max(da, db))
        if key in counts:
            counts[key] += 1
    return EdgeDegVec(
        m12=counts[(1, 2)], m13=counts[(1, 3)], m14=counts[(1, 4)],
        m22=counts[(2, 2)], m23=counts[(2, 3)], m24=counts[(2, 4)],
        m33=counts[(3, 3)], m34=counts[(3, 4)], m44=counts[(4, 4)],
    )


def check_p0_cone(c: DegCounts, v: EdgeDegVec) -> bool:
    return (
        v.m12 >= 0 and v.m13 >= 0 and v.m14 >= 0
        and v.m22 >= 0 and v.m23 >= 0 and v.m24 >= 0
        and v.m33 >= 0 and v.m34 >= 0 and v.m44 >= 0
        and v.m33 <= c.n3
        and v.m44 <= c.n4
        and v.m22 + v.m23 + v.m33 <= c.n2 + c.n3
        and v.m22 + v.m24 + v.m44 <= c.n2 + c.n4
        and v.m33 + v.m34 + v.m44 <= c.n3 + c.n4
    )


# ---------------------------------------------------------------------------
# Catalysis: Rewrite Rules
# ---------------------------------------------------------------------------


def attach_chain(t0: CarbonTree, prev: int, k: int) -> CarbonTree:
    cur = t0
    p = prev
    for _ in range(k):
        nxt = cur.num_carbons
        cur = cur.attach(p)
        p = nxt
    return cur


def linear_chain(length: int) -> CarbonTree:
    if length <= 0:
        return CarbonTree.base()
    return attach_chain(CarbonTree.base(), 0, length - 1)


def attach_monomer_at(t: CarbonTree, site: int, length: int, at_beta: bool) -> CarbonTree:
    c_a = t.num_carbons
    t1 = t.attach(site)
    t2 = t1.attach(c_a)
    tail_start = c_a if at_beta else (c_a + 1)
    return attach_chain(t2, tail_start, max(0, length - 2))


def couple_at(t0: CarbonTree, site: int, frag: CarbonTree) -> CarbonTree:
    shift = t0.num_carbons
    cur = t0.attach(site)
    for p in frag.parents:
        cur = cur.attach(p + shift)
    return cur


def dimer_macromonomer(length: int) -> CarbonTree:
    t1 = CarbonTree.base().attach(0)
    t2 = attach_chain(t1, 0, max(0, length - 2))
    return attach_chain(t2, 0, length)


REGIMES = ("metallocene12", "chainWalking", "quaternaryCoupling")
INIT_MODES = ("init12", "init21")


@dataclass(frozen=True)
class OligoStep:
    kind: str  # insert12 | insert21 | chainWalk | vinylideneCouple | hydrogenate
    arg: Optional[int] = None
    frag: Optional[CarbonTree] = None
    frag_monomers: Optional[int] = None
    frag_lean_expr: Optional[str] = None


@dataclass(frozen=True)
class OligoState:
    tree: CarbonTree
    metal_site: int
    monomers: int
    regime: str
    closed: bool


def init_oligo(regime: str, init_mode: str, length: int) -> Optional[OligoState]:
    if length < 2:
        return None
    if regime == "metallocene12" and init_mode == "init21":
        return None
    m_site = 0 if init_mode == "init12" else 1
    return OligoState(
        tree=linear_chain(length),
        metal_site=m_site,
        monomers=1,
        regime=regime,
        closed=False,
    )


def step_oligo(s: OligoState, op: OligoStep) -> Optional[OligoState]:
    if s.closed:
        return None
    if op.kind == "hydrogenate":
        return OligoState(s.tree, s.metal_site, s.monomers, s.regime, True)
    if op.kind == "insert12":
        length = op.arg or 0
        if length < 2:
            return None
        if s.tree.deg(s.metal_site) > 2:
            return None
        if s.regime == "metallocene12" and s.tree.deg(s.metal_site) != 1:
            return None
        n0 = s.tree.num_carbons
        return OligoState(
            tree=attach_monomer_at(s.tree, s.metal_site, length, True),
            metal_site=n0 + 1,
            monomers=s.monomers + 1,
            regime=s.regime,
            closed=False,
        )
    if op.kind == "insert21":
        length = op.arg or 0
        if length < 2 or s.regime == "metallocene12":
            return None
        if s.tree.deg(s.metal_site) > 2:
            return None
        n0 = s.tree.num_carbons
        return OligoState(
            tree=attach_monomer_at(s.tree, s.metal_site, length, False),
            metal_site=n0 + 1,
            monomers=s.monomers + 1,
            regime=s.regime,
            closed=False,
        )
    if op.kind == "chainWalk":
        ns = op.arg if op.arg is not None else -1
        if s.regime == "metallocene12":
            return None
        if ns < 0 or ns >= s.tree.num_carbons:
            return None
        if s.tree.deg(ns) > 2:
            return None
        return OligoState(s.tree, ns, s.monomers, s.regime, False)
    if op.kind == "vinylideneCouple":
        if s.regime != "quaternaryCoupling":
            return None
        frag = op.frag
        fm = op.frag_monomers or 0
        if frag is None or fm < 2:
            return None
        if not frag.well_formed() or not frag.check_valence():
            return None
        if frag.deg(0) > 3:
            return None
        if deg_counts(frag).n4 > fm - 2:
            return None
        if (s.monomers == 1 and s.tree.deg(s.metal_site) > 2) or s.tree.deg(s.metal_site) > 3:
            return None
        n0 = s.tree.num_carbons
        return OligoState(
            tree=couple_at(s.tree, s.metal_site, frag),
            metal_site=n0,
            monomers=s.monomers + fm,
            regime=s.regime,
            closed=False,
        )
    return None


def run_oligo(s: OligoState, steps: List[OligoStep]) -> Optional[OligoState]:
    cur: Optional[OligoState] = s
    for op in steps:
        if cur is None:
            return None
        cur = step_oligo(cur, op)
    return cur


# ---------------------------------------------------------------------------
# Checker: SynthesisCert & RawProposal
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class SynthesisCert:
    regime: str
    init_mode: str
    monomer_len: int
    steps: Tuple[OligoStep, ...]
    claimed_carbons: int
    claimed_hydrogens: int
    claimed_degs: DegCounts
    claimed_edges: EdgeDegVec


def verify_synthesis_cert(cert: SynthesisCert) -> bool:
    s0 = init_oligo(cert.regime, cert.init_mode, cert.monomer_len)
    if s0 is None:
        return False
    s = run_oligo(s0, list(cert.steps))
    if s is None:
        return False
    dc = deg_counts(s.tree)
    ev = edge_deg_vec(s.tree)
    return (
        s.closed
        and s.tree.well_formed()
        and s.tree.check_valence()
        and s.tree.num_carbons == cert.claimed_carbons
        and s.tree.num_hydrogens == cert.claimed_hydrogens
        and dc == cert.claimed_degs
        and ev == cert.claimed_edges
        and check_p0_cone(dc, ev)
    )


@dataclass(frozen=True)
class RawChemGraph:
    num_atoms: int
    edges: Tuple[Tuple[int, int], ...]
    claimed_hydrogens: int
    parent_order: Tuple[int, ...]


@dataclass(frozen=True)
class RawProposal:
    graph: RawChemGraph
    regime: str
    init_mode: str
    monomer_len: int
    claimed_monomers: int
    steps: Tuple[OligoStep, ...]


def _norm_edge(e: Tuple[int, int]) -> Tuple[int, int]:
    return (e[0], e[1]) if e[0] >= e[1] else (e[1], e[0])


def _edge_lists_match(es1: List[Tuple[int, int]], es2: List[Tuple[int, int]]) -> bool:
    n1 = [_norm_edge(e) for e in es1]
    n2 = [_norm_edge(e) for e in es2]
    if len(n1) != len(n2):
        return False
    s2 = set(n2)
    s1 = set(n1)
    return all(e in s2 for e in n1) and all(e in s1 for e in n2)


def _deg_of_edges(edges: Tuple[Tuple[int, int], ...], v: int) -> int:
    cnt = 0
    for a, b in edges:
        if a == v:
            cnt += 1
        if b == v:
            cnt += 1
    return cnt


def build_from_parents(parent_order: Tuple[int, ...]) -> Optional[CarbonTree]:
    t = CarbonTree.base()
    for p in parent_order:
        if p < 0 or p >= t.num_carbons:
            return None
        t = t.attach(p)
    return t


def check_raw_proposal(prop: RawProposal) -> Tuple[bool, Optional[str], Optional[OligoState]]:
    """Mirror of VeriChemChecker.checkRawProposal.

    Returns (accepted, rejection_reason, oligo_state).
    """
    g = prop.graph
    if g.num_atoms == 0:
        return False, "emptyGraph", None
    for a, b in g.edges:
        if not (0 <= a < g.num_atoms and 0 <= b < g.num_atoms):
            return False, "invalidEdgeEndpoint", None
    for a, b in g.edges:
        if a == b:
            return False, "selfLoop", None
    for v in range(g.num_atoms):
        if _deg_of_edges(g.edges, v) > 4:
            return False, "valenceViolation", None
    if len(g.edges) + 1 != g.num_atoms:
        return False, "wrongEdgeCountOrCycle", None
    if len(g.parent_order) + 1 != g.num_atoms:
        return False, "badTopologicalWitness", None
    t = build_from_parents(g.parent_order)
    if t is None:
        return False, "disconnectedGraph", None
    if not _edge_lists_match(list(g.edges), t.edges):
        return False, "disconnectedGraph", None
    if g.claimed_hydrogens != 2 * g.num_atoms + 2:
        return False, "stoichiometryMismatch", None
    s0 = init_oligo(prop.regime, prop.init_mode, prop.monomer_len)
    if s0 is None:
        return False, "invalidSynthesisTrace", None
    s = run_oligo(s0, list(prop.steps))
    if s is None or not s.closed:
        return False, "invalidSynthesisTrace", None
    if not _edge_lists_match(t.edges, s.tree.edges) or s.tree.num_carbons != g.num_atoms:
        return False, "treeMismatch", None
    dc = deg_counts(s.tree)
    ev = edge_deg_vec(s.tree)
    if prop.regime == "metallocene12" and dc.n4 > 0:
        return False, "regimeQuaternaryForbidden", None
    if prop.regime == "metallocene12" and (ev.m33 > 0 or ev.m13 > 1):
        return False, "regimeEdgeForbidden", None
    if prop.regime == "chainWalking" and dc.n4 > 0:
        return False, "regimeQuaternaryForbidden", None
    if prop.regime == "quaternaryCoupling" and prop.claimed_monomers >= 2 and dc.n4 > prop.claimed_monomers - 2:
        return False, "feedstockMemoryExceeded", None
    return True, None, s


# ---------------------------------------------------------------------------
# Baseline Checkers (Tier-1 RDKit-Valence, Tier-2 RDKit-AlkaneTree + P^0)
# ---------------------------------------------------------------------------


def raw_graph_to_rdkit_mol(g: RawChemGraph) -> Optional[Chem.Mol]:
    """Construct an RDKit carbon-skeleton Mol (all single bonds) without sanitizing away errors."""
    rw = Chem.RWMol()
    for _ in range(g.num_atoms):
        rw.AddAtom(Chem.Atom(6))
    seen = set()
    for a, b in g.edges:
        if not (0 <= a < g.num_atoms and 0 <= b < g.num_atoms):
            return None
        if a == b:
            return None
        key = _norm_edge((a, b))
        if key in seen:
            return None
        seen.add(key)
        rw.AddBond(a, b, Chem.BondType.SINGLE)
    mol = rw.GetMol()
    try:
        Chem.SanitizeMol(mol)
    except Exception:
        return None
    return mol


def tier1_rdkit_valence(prop: RawProposal) -> bool:
    """Tier-1 baseline: RDKit sanitization & carbon valence <= 4 only."""
    mol = raw_graph_to_rdkit_mol(prop.graph)
    if mol is None:
        return False
    # RDKit only checks graph valence (<= 4) and simple bonding
    return all(atom.GetDegree() <= 4 for atom in mol.GetAtoms())


def tier2_rdkit_alkane_p0(prop: RawProposal) -> bool:
    """Tier-2 baseline: RDKit connected acyclic C_n H_{2n+2} alkane + P9 P^0 14 facets."""
    g = prop.graph
    mol = raw_graph_to_rdkit_mol(g)
    if mol is None:
        return False
    if len(Chem.GetMolFrags(mol)) != 1:
        return False
    if mol.GetRingInfo().NumRings() != 0:
        return False
    if g.claimed_hydrogens != 2 * g.num_atoms + 2:
        return False
    # Verify actual implicit H sum matches claimed_hydrogens
    actual_h = sum(atom.GetTotalNumHs() for atom in mol.GetAtoms())
    if actual_h != g.claimed_hydrogens:
        return False
    # Verify P9 P^0 14 facets directly from RDKit graph degrees
    ds = [a.GetDegree() for a in mol.GetAtoms()]
    if any(d > 4 or (g.num_atoms >= 2 and d == 0) for d in ds):
        return False
    c = DegCounts(
        n1=sum(1 for d in ds if d == 1),
        n2=sum(1 for d in ds if d == 2),
        n3=sum(1 for d in ds if d == 3),
        n4=sum(1 for d in ds if d == 4),
    )
    counts: Dict[Tuple[int, int], int] = {
        (1, 2): 0, (1, 3): 0, (1, 4): 0,
        (2, 2): 0, (2, 3): 0, (2, 4): 0,
        (3, 3): 0, (3, 4): 0, (4, 4): 0,
    }
    for b in mol.GetBonds():
        da = b.GetBeginAtom().GetDegree()
        db = b.GetEndAtom().GetDegree()
        key = (min(da, db), max(da, db))
        if key not in counts:
            return False
        counts[key] += 1
    v = EdgeDegVec(
        m12=counts[(1, 2)], m13=counts[(1, 3)], m14=counts[(1, 4)],
        m22=counts[(2, 2)], m23=counts[(2, 3)], m24=counts[(2, 4)],
        m33=counts[(3, 3)], m34=counts[(3, 4)], m44=counts[(4, 4)],
    )
    return check_p0_cone(c, v)


def smiles_to_p9_stats(smiles: str) -> Tuple[int, int, DegCounts, EdgeDegVec, bool]:
    """Compute (nC, nH, DegCounts, EdgeDegVec, in_p0) from a saturated alkane SMILES."""
    mol = Chem.MolFromSmiles(smiles)
    if mol is None:
        raise ValueError(f"Invalid SMILES: {smiles}")
    mol_h = Chem.AddHs(mol)
    nC = sum(1 for a in mol_h.GetAtoms() if a.GetAtomicNum() == 6)
    nH = sum(1 for a in mol_h.GetAtoms() if a.GetAtomicNum() == 1)
    ds = [a.GetDegree() for a in mol.GetAtoms()]
    c = DegCounts(
        n1=sum(1 for d in ds if d == 1),
        n2=sum(1 for d in ds if d == 2),
        n3=sum(1 for d in ds if d == 3),
        n4=sum(1 for d in ds if d == 4),
    )
    counts: Dict[Tuple[int, int], int] = {
        (1, 2): 0, (1, 3): 0, (1, 4): 0,
        (2, 2): 0, (2, 3): 0, (2, 4): 0,
        (3, 3): 0, (3, 4): 0, (4, 4): 0,
    }
    for b in mol.GetBonds():
        da = b.GetBeginAtom().GetDegree()
        db = b.GetEndAtom().GetDegree()
        key = (min(da, db), max(da, db))
        if key in counts:
            counts[key] += 1
    v = EdgeDegVec(
        m12=counts[(1, 2)], m13=counts[(1, 3)], m14=counts[(1, 4)],
        m22=counts[(2, 2)], m23=counts[(2, 3)], m24=counts[(2, 4)],
        m33=counts[(3, 3)], m34=counts[(3, 4)], m44=counts[(4, 4)],
    )
    return nC, nH, c, v, check_p0_cone(c, v)


# ---------------------------------------------------------------------------
# Lean 4.36.0 Serializers
# ---------------------------------------------------------------------------


def tree_to_lean(t: CarbonTree) -> str:
    expr = ".base"
    for p in t.parents:
        expr = f"(.attach {expr} {p})"
    return expr


def step_to_lean(op: OligoStep) -> str:
    if op.kind == "hydrogenate":
        return ".hydrogenate"
    if op.kind == "insert12":
        return f".insert12 {op.arg}"
    if op.kind == "insert21":
        return f".insert21 {op.arg}"
    if op.kind == "chainWalk":
        return f".chainWalk {op.arg}"
    if op.kind == "vinylideneCouple":
        fexpr = op.frag_lean_expr if op.frag_lean_expr else tree_to_lean(op.frag)  # type: ignore[arg-type]
        return f".vinylideneCouple ({fexpr}) {op.frag_monomers}"
    raise ValueError(f"Unknown step kind: {op.kind}")


def degs_to_lean(c: DegCounts) -> str:
    return f"{{ n1 := {c.n1}, n2 := {c.n2}, n3 := {c.n3}, n4 := {c.n4} }}"


def edges_to_lean(v: EdgeDegVec) -> str:
    return (
        f"{{ m12 := {v.m12}, m13 := {v.m13}, m14 := {v.m14}, "
        f"m22 := {v.m22}, m23 := {v.m23}, m24 := {v.m24}, "
        f"m33 := {v.m33}, m34 := {v.m34}, m44 := {v.m44} }}"
    )


def nat_pair_list_to_lean(es: Tuple[Tuple[int, int], ...]) -> str:
    return "[" + ", ".join(f"({a}, {b})" for a, b in es) + "]"


def nat_list_to_lean(xs: Tuple[int, ...]) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]"


def cert_to_lean(name: str, cert: SynthesisCert) -> str:
    steps_s = "[" + ", ".join(step_to_lean(op) for op in cert.steps) + "]"
    return (
        f"def {name} : SynthesisCert :=\n"
        f"  {{ regime := .{cert.regime}, initMode := .{cert.init_mode}, monomerLen := {cert.monomer_len},\n"
        f"    steps := {steps_s},\n"
        f"    claimedCarbons := {cert.claimed_carbons}, claimedHydrogens := {cert.claimed_hydrogens},\n"
        f"    claimedDegs := {degs_to_lean(cert.claimed_degs)},\n"
        f"    claimedEdges := {edges_to_lean(cert.claimed_edges)} }}"
    )


def proposal_to_lean(name: str, prop: RawProposal) -> str:
    g = prop.graph
    steps_s = "[" + ", ".join(step_to_lean(op) for op in prop.steps) + "]"
    return (
        f"def {name} : RawProposal :=\n"
        f"  {{ graph := {{\n"
        f"      numAtoms := {g.num_atoms},\n"
        f"      edges := {nat_pair_list_to_lean(g.edges)},\n"
        f"      claimedHydrogens := {g.claimed_hydrogens},\n"
        f"      parentOrder := {nat_list_to_lean(g.parent_order)} }},\n"
        f"    regime := .{prop.regime}, initMode := .{prop.init_mode}, monomerLen := {prop.monomer_len},\n"
        f"    claimedMonomers := {prop.claimed_monomers},\n"
        f"    steps := {steps_s} }}"
    )
