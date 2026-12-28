import Core
import Polytope
import Catalysis
import SubPolytopes
import V3Rules
import V3TheoremT1
import V3TheoremT2
import V3TheoremT4

namespace VeriChemV3Certs

open VeriChemCore
open VeriChemPolytope
open VeriChemCatalysis
open VeriChemSubPolytopes
open VeriChemV3Rules
open VeriChemV3T1
open VeriChemV3T2
open VeriChemV3T4

-- ---------------------------------------------------------------------------
-- Section 1: Entry-1 positive certificates & raw-step guard
-- ---------------------------------------------------------------------------

/-- Untrusted external trace step, including `rawFragment` to model and reject
    loose V1/V2 bare-fragment inputs directly inside the kernel boundary. -/
inductive UntrustedV3Step where
  | insert12 (len : Nat)
  | insert21 (len : Nat)
  | chainWalk (newSite : Nat)
  | coupleDimer (L1 L2 : Nat)
  | coupleTrimer (L1 L2 L3 : Nat)
  | hydrogenate
  | rawFragment (frag : CarbonTree) (fragMonomers : Nat)
  deriving Repr, DecidableEq

/-- Structured rejection reasons returned by `checkRawProposalV3`. -/
inductive V3RejectReason where
  | forbiddenFragment
  | badFeedstock
  | invalidInit
  | invalidStep
  | unclosedTrace
  | leftoverFeedstock
  | malformedTarget
  | bijectionMismatch
  deriving Repr, DecidableEq

/-- Lift a trusted `V3Step` into `UntrustedV3Step`. -/
def liftStep : V3Step → UntrustedV3Step
  | .insert12 len => .insert12 len
  | .insert21 len => .insert21 len
  | .chainWalk u => .chainWalk u
  | .coupleDimer L1 L2 => .coupleDimer L1 L2
  | .coupleTrimer L1 L2 L3 => .coupleTrimer L1 L2 L3
  | .hydrogenate => .hydrogenate

/-- Validate and translate a single untrusted step into a frozen `V3Step`. -/
def translateStep : UntrustedV3Step → Except V3RejectReason V3Step
  | .insert12 len => .ok (.insert12 len)
  | .insert21 len => .ok (.insert21 len)
  | .chainWalk u => .ok (.chainWalk u)
  | .coupleDimer L1 L2 => .ok (.coupleDimer L1 L2)
  | .coupleTrimer L1 L2 L3 => .ok (.coupleTrimer L1 L2 L3)
  | .hydrogenate => .ok .hydrogenate
  | .rawFragment _ _ => .error .forbiddenFragment

/-- Validate and translate a list of untrusted steps. -/
def translateSteps : List UntrustedV3Step → Except V3RejectReason (List V3Step)
  | [] => .ok []
  | op :: rest =>
    match translateStep op with
    | .error e => .error e
    | .ok op' =>
      match translateSteps rest with
      | .error e => .error e
      | .ok rest' => .ok (op' :: rest')

/-- Entry-1 positive certificate witnessing `ReachableV3 regime feedstock target`
    with an explicit vertex bijection `bij`. -/
structure V3PosCert where
  regime : V3Regime
  initMode : InitMode
  initLen : Nat
  feedstock : List Nat
  steps : List V3Step
  target : CarbonTree
  bij : List Nat
  deriving Repr, DecidableEq

/-- Decidable kernel verifier for positive V3 reachability certificates. -/
def verifyPosCert (c : V3PosCert) : Bool :=
  if !c.target.wellFormed then false
  else
    match initV3 c.regime c.initMode c.initLen c.feedstock with
    | none => false
    | some s0 =>
      match runV3 s0 c.steps with
      | none => false
      | some s =>
        s.closed &&
        s.remainingF.isEmpty &&
        (s.tree.numCarbons == c.target.numCarbons) &&
        checkBijection s.tree.numCarbons s.tree.edges c.target.edges c.bij

/-- **Soundness of `verifyPosCert`**: every accepted positive certificate proves `ReachableV3`. -/
theorem verifyPosCert_sound {c : V3PosCert} (hok : verifyPosCert c = true) :
    ReachableV3 c.regime c.feedstock c.target := by
  unfold verifyPosCert at hok
  cases hwfT : c.target.wellFormed
  · simp [hwfT] at hok
  simp only [hwfT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  cases hinit : initV3 c.regime c.initMode c.initLen c.feedstock with
  | none => simp [hinit] at hok
  | some s0 =>
    simp only [hinit] at hok
    cases hrun : runV3 s0 c.steps with
    | none => simp [hrun] at hok
    | some s =>
      simp only [hrun, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hok
      obtain ⟨⟨⟨hcl, hrem⟩, hnc⟩, hbij⟩ := hok
      have ⟨hwf0, hval0, hs0, hm0, _, _, _, _, _, _⟩ := initV3_invariants hinit
      have hwfS := (runV3_invariants hwf0 hval0 hs0 (by omega) hrun).1
      have hiso : UnlabeledIso s.tree c.target :=
        checkBijection_sound hwfS hwfT hnc hbij
      exact ⟨c.initMode, c.initLen, c.steps, s0, s, hinit, hrun, hcl, hrem, hiso⟩

/-- External Entry-1 raw proposal guard returning structured rejection reasons. -/
def checkRawProposalV3 (reg : V3Regime) (mode : InitMode) (L0 : Nat)
    (F : List Nat) (rawSteps : List UntrustedV3Step)
    (target : CarbonTree) (bij : List Nat) : Except V3RejectReason Unit :=
  if F.isEmpty || F.any (fun x => x < 4) || L0 < 4 then .error .badFeedstock
  else if !target.wellFormed then .error .malformedTarget
  else
    match translateSteps rawSteps with
    | .error e => .error e
    | .ok steps =>
      match initV3 reg mode L0 F with
      | none => .error .invalidInit
      | some s0 =>
        match runV3 s0 steps with
        | none => .error .invalidStep
        | some s =>
          if !s.closed then .error .unclosedTrace
          else if !s.remainingF.isEmpty then .error .leftoverFeedstock
          else if (s.tree.numCarbons == target.numCarbons) &&
                  checkBijection s.tree.numCarbons s.tree.edges target.edges bij then
            .ok ()
          else .error .bijectionMismatch

/-- **Soundness of `checkRawProposalV3`**: `.ok ()` proves `ReachableV3`. -/
theorem checkRawProposalV3_ok_sound {reg : V3Regime} {mode : InitMode} {L0 : Nat}
    {F : List Nat} {rawSteps : List UntrustedV3Step}
    {target : CarbonTree} {bij : List Nat}
    (hok : checkRawProposalV3 reg mode L0 F rawSteps target bij = .ok ()) :
    ReachableV3 reg F target := by
  unfold checkRawProposalV3 at hok
  split at hok
  · contradiction
  cases hwfT : target.wellFormed
  · simp [hwfT] at hok
  simp only [hwfT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  cases htr : translateSteps rawSteps with
  | error e => simp [htr] at hok
  | ok steps =>
    simp only [htr] at hok
    cases hinit : initV3 reg mode L0 F with
    | none => simp [hinit] at hok
    | some s0 =>
      simp only [hinit] at hok
      cases hrun : runV3 s0 steps with
      | none => simp [hrun] at hok
      | some s =>
        simp only [hrun] at hok
        cases hcl : s.closed
        · simp [hcl] at hok
        simp only [hcl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        cases hrem : s.remainingF.isEmpty
        · simp [hrem] at hok
        simp only [hrem, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        split at hok
        · rename_i hokb
          simp only [Bool.and_eq_true, beq_iff_eq] at hokb
          have ⟨hwf0, hval0, hs0, hm0, _, _, _, _, _, _⟩ := initV3_invariants hinit
          have hwfS := (runV3_invariants hwf0 hval0 hs0 (by omega) hrun).1
          have hiso := checkBijection_sound hwfS hwfT hokb.1 hokb.2
          exact ⟨mode, L0, steps, s0, s, hinit, hrun, hcl,
                 List.isEmpty_iff.mp hrem, hiso⟩
        · contradiction

-- ---------------------------------------------------------------------------
-- Section 2: Raw graph proposal guard (for 400-case H1..H8 replay)
-- ---------------------------------------------------------------------------

/-- Unverified raw chemical graph with atom count, edge list, and claimed hydrogen count. -/
structure RawGraphV3 where
  numAtoms : Nat
  edges : List (Nat × Nat)
  claimedHydrogens : Nat
  deriving Repr, DecidableEq

/-- Full raw proposal pairing a raw graph with a claimed V3 synthesis trace. -/
structure RawGraphProposalV3 where
  graph : RawGraphV3
  regime : V3Regime
  initMode : InitMode
  initLen : Nat
  feedstock : List Nat
  steps : List UntrustedV3Step
  deriving Repr, DecidableEq

/-- Compute degree counts from a precomputed per-vertex degree list. -/
def degCountsFromList (degs : List Nat) : DegCounts :=
  { n1 := degs.countP (· == 1)
    n2 := degs.countP (· == 2)
    n3 := degs.countP (· == 3)
    n4 := degs.countP (· == 4) }

/-- Compute degree counts of a raw graph. -/
def degCountsRaw (g : RawGraphV3) : DegCounts :=
  degCountsFromList ((List.range g.numAtoms).map (fun v => degInEdges g.edges v))

/-- Compute 9D edge-degree counts from a precomputed per-vertex degree list. -/
def edgeDegVecFromList (degs : List Nat) (es : List (Nat × Nat)) : EdgeDegVec :=
  let d := fun v => degs.getD v 0
  { m12 := countEdgeClass d 1 2 es
    m13 := countEdgeClass d 1 3 es
    m14 := countEdgeClass d 1 4 es
    m22 := countEdgeClass d 2 2 es
    m23 := countEdgeClass d 2 3 es
    m24 := countEdgeClass d 2 4 es
    m33 := countEdgeClass d 3 3 es
    m34 := countEdgeClass d 3 4 es
    m44 := countEdgeClass d 4 4 es }

/-- Compute 9D edge-degree counts of a raw graph. -/
def edgeDegVecRaw (g : RawGraphV3) : EdgeDegVec :=
  edgeDegVecFromList ((List.range g.numAtoms).map (fun v => degInEdges g.edges v)) g.edges

/-- Fast count-level candidate pre-screen for raw graph proposals (checks alkane tree structure,
    stoichiometry, valence ≤ 4, regime degree/edge-degree invariants including `T4`,
    and trace execution matching `degCounts` and `edgeDegVec`).
    NOTE: This is ONLY a candidate pre-screen and does NOT check unlabeled graph isomorphism;
    use `checkRawGraphProposalStrictV3` or `verifyPosCert` for sound positive certification. -/
def checkRawGraphProposalV3 (p : RawGraphProposalV3) : Bool :=
  let g := p.graph
  let n := g.numAtoms
  if n == 0 || g.edges.length != n - 1 || g.claimedHydrogens != 2 * n + 2 then false
  else if n != p.feedstock.sum || p.feedstock.any (fun x => x < 4) then false
  else if !g.edges.all (fun e => e.1 < n && e.2 < n && e.1 != e.2) then false
  else
    let degs := (List.range n).map (fun v => degInEdges g.edges v)
    if !degs.all (· ≤ 4) then false
    else
      let dc := degCountsFromList degs
      let ev := edgeDegVecFromList degs g.edges
      let r := p.feedstock.length
      let regimeOk :=
        match p.regime with
        | .M => (dc.n4 == 0) && (ev.m33 == 0) && (ev.m13 ≤ 1)
        | .W | .W_adj => dc.n4 == 0
        | .Q =>
          (2 * ev.m44 ≤ dc.n4) &&
          (2 * dc.n4 + 1 ≤ r + ev.m44) &&
          (dc.n4 == 0 || dc.n4 + 2 ≤ r)
      if !regimeOk then false
      else if (bfsVis g.edges n n n [0]).length != n then false
      else
        match translateSteps p.steps with
        | .error _ => false
        | .ok steps =>
          match initV3 p.regime p.initMode p.initLen p.feedstock with
          | none => false
          | some s0 =>
            match runV3 s0 steps with
            | none => false
            | some s =>
              let sDegs := (List.range s.tree.numCarbons).map s.tree.deg
              s.closed &&
              s.remainingF.isEmpty &&
              (s.tree.numCarbons == n) &&
              (dc == degCountsFromList sDegs) &&
              (ev == edgeDegVecFromList sDegs s.tree.edges)

/-- Strict positive verifier for raw graph proposals requiring an explicit vertex bijection
    checked by `checkBijection` directly against the raw target graph's edge list. -/
def checkRawGraphProposalStrictV3 (p : RawGraphProposalV3) (bij : List Nat) : Bool :=
  let g := p.graph
  let n := g.numAtoms
  (n > 0) &&
  (g.edges.length == n - 1) &&
  (g.claimedHydrogens == 2 * n + 2) &&
  g.edges.all (fun e => e.1 < n && e.2 < n && e.1 != e.2) &&
  ((bfsVis g.edges n n n [0]).length == n) &&
  match translateSteps p.steps with
  | .error _ => false
  | .ok steps =>
    match initV3 p.regime p.initMode p.initLen p.feedstock with
    | none => false
    | some s0 =>
      match runV3 s0 steps with
      | none => false
      | some s =>
        s.closed && s.remainingF.isEmpty && (s.tree.numCarbons == n) &&
        checkBijection n s.tree.edges g.edges bij

/-- Soundness of the strict raw-graph verifier: accepting `(p, bij)` guarantees a valid
    translated `V3` trace starting at `initV3` and closing at a well-formed, valid-valence
    carbon tree whose edge list is bijectively mapped onto `p.graph.edges` by `bij`, with
    exact carbon conservation and alkane hydrogen count. -/
theorem checkRawGraphProposalStrictV3_sound {p : RawGraphProposalV3} {bij : List Nat}
    (hok : checkRawGraphProposalStrictV3 p bij = true) :
    ∃ steps s0 s,
      translateSteps p.steps = .ok steps ∧
      initV3 p.regime p.initMode p.initLen p.feedstock = some s0 ∧
      runV3 s0 steps = some s ∧
      s.closed = true ∧
      s.remainingF = [] ∧
      s.tree.wellFormed = true ∧
      s.tree.ValidValence ∧
      s.tree.numCarbons = p.graph.numAtoms ∧
      p.graph.numAtoms = p.feedstock.sum ∧
      p.graph.claimedHydrogens = 2 * p.graph.numAtoms + 2 ∧
      checkBijection p.graph.numAtoms s.tree.edges p.graph.edges bij = true := by
  unfold checkRawGraphProposalStrictV3 at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨_, _⟩, hH⟩, _⟩, _⟩, htail⟩ := hok
  cases htr : translateSteps p.steps with
  | error _ => simp [htr] at htail
  | ok steps =>
    simp only [htr] at htail
    cases hinit : initV3 p.regime p.initMode p.initLen p.feedstock with
    | none => simp [hinit] at htail
    | some s0 =>
      simp only [hinit] at htail
      cases hrun : runV3 s0 steps with
      | none => simp [hrun] at htail
      | some s =>
        simp only [hrun, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at htail
        obtain ⟨⟨⟨hcl, hrem⟩, hnc⟩, hbij⟩ := htail
        obtain ⟨hwf0, hval0, hsite0, hmono0, _, _, hsum0, _, _, _⟩ := initV3_invariants hinit
        obtain ⟨hwf, hval, _, _, _, hsum, _⟩ :=
          runV3_invariants hwf0 hval0 hsite0 (by omega) hrun
        have hsum_eq : p.graph.numAtoms = p.feedstock.sum := by
          rw [← hnc]; rw [hrem] at hsum; simp at hsum; omega
        exact ⟨steps, s0, s, rfl, rfl, hrun, hcl, hrem, hwf, hval, hnc, hsum_eq, hH, hbij⟩

theorem checkRawGraphProposalV3_requires_valid_trace {p : RawGraphProposalV3}
    (hok : checkRawGraphProposalV3 p = true) :
    ∃ steps s0 s,
      translateSteps p.steps = .ok steps ∧
      initV3 p.regime p.initMode p.initLen p.feedstock = some s0 ∧
      runV3 s0 steps = some s ∧
      s.closed = true ∧
      s.remainingF = [] ∧
      p.graph.numAtoms = p.feedstock.sum ∧
      p.graph.claimedHydrogens = 2 * p.graph.numAtoms + 2 ∧
      degCountsRaw p.graph = degCountsFromList ((List.range s.tree.numCarbons).map s.tree.deg) ∧
      edgeDegVecRaw p.graph = edgeDegVecFromList ((List.range s.tree.numCarbons).map s.tree.deg) s.tree.edges := by
  unfold checkRawGraphProposalV3 at hok
  dsimp only at hok
  split at hok; · contradiction
  rename_i hbad1
  split at hok; · contradiction
  rename_i hbad2
  split at hok; · contradiction
  split at hok; · contradiction
  have hok1 : (if (bfsVis p.graph.edges p.graph.numAtoms p.graph.numAtoms p.graph.numAtoms [0]).length != p.graph.numAtoms
      then false
      else match translateSteps p.steps with
           | .error _ => false
           | .ok steps =>
             match initV3 p.regime p.initMode p.initLen p.feedstock with
             | none => false
             | some s0 =>
               match runV3 s0 steps with
               | none => false
               | some s =>
                 let sDegs := (List.range s.tree.numCarbons).map s.tree.deg
                 s.closed && s.remainingF.isEmpty && (s.tree.numCarbons == p.graph.numAtoms) &&
                 (degCountsFromList ((List.range p.graph.numAtoms).map (fun v => degInEdges p.graph.edges v)) ==
                  degCountsFromList sDegs) &&
                 (edgeDegVecFromList ((List.range p.graph.numAtoms).map (fun v => degInEdges p.graph.edges v)) p.graph.edges ==
                  edgeDegVecFromList sDegs s.tree.edges)) = true := by
    cases hreg : p.regime <;> simp only [hreg] at hok <;> (split at hok; · contradiction) <;> exact hok
  split at hok1; · contradiction
  cases htr : translateSteps p.steps with
  | error _ => simp [htr] at hok1
  | ok steps =>
    simp only [htr] at hok1
    cases hinit : initV3 p.regime p.initMode p.initLen p.feedstock with
    | none => simp [hinit] at hok1
    | some s0 =>
      simp only [hinit] at hok1
      cases hrun : runV3 s0 steps with
      | none => simp [hrun] at hok1
      | some s =>
        simp only [hrun, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hok1
        obtain ⟨⟨⟨⟨hcl, hrem⟩, _⟩, hdc⟩, hev⟩ := hok1
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or] at hbad1 hbad2
        exact ⟨steps, s0, s, rfl, rfl, hrun, hcl, hrem,
               Classical.not_not.mp hbad2.1, Classical.not_not.mp hbad1.2, hdc, hev⟩

-- ---------------------------------------------------------------------------
-- Section 3: Sound 1-WL non-isomorphism checker
-- ---------------------------------------------------------------------------

/-- Insertion helper for deterministic ascending sort on `List Nat`. -/
def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

/-- Deterministic insertion sort on `List Nat`. -/
def sortNat : List Nat → List Nat
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

/-- Sortedness predicate on `List Nat`. -/
def IsSorted : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x ≤ y ∧ IsSorted (y :: rest)

theorem insertNat_perm (x : Nat) (xs : List Nat) :
    (insertNat x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [insertNat]
    by_cases h : x ≤ y
    · simp only [h, ↓reduceIte]; exact List.Perm.refl _
    · simp only [h, ↓reduceIte]
      exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

theorem sortNat_perm (xs : List Nat) : (sortNat xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (insertNat_perm x (sortNat xs)).trans (List.Perm.cons x ih)

theorem insertNat_mem (x a : Nat) (xs : List Nat) :
    a ∈ insertNat x xs ↔ a = x ∨ a ∈ xs := by
  simpa [List.mem_cons] using (insertNat_perm x xs).mem_iff

theorem insertNat_sorted {x : Nat} {xs : List Nat} (hs : IsSorted xs) :
    IsSorted (insertNat x xs) := by
  induction xs with
  | nil => trivial
  | cons y ys ih =>
    simp only [insertNat]
    by_cases hxy : x ≤ y
    · simp only [hxy, ↓reduceIte]; exact ⟨hxy, hs⟩
    · simp only [hxy, ↓reduceIte]
      cases ys with
      | nil => exact ⟨by omega, trivial⟩
      | cons z zs =>
        have ⟨hyz, hzs⟩ := hs
        have hih := ih hzs
        simp only [insertNat] at hih ⊢
        by_cases hxz : x ≤ z
        · simp only [hxz, ↓reduceIte] at hih ⊢; exact ⟨by omega, hih⟩
        · simp only [hxz, ↓reduceIte] at hih ⊢; exact ⟨hyz, hih⟩

theorem sortNat_sorted (xs : List Nat) : IsSorted (sortNat xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact insertNat_sorted ih

theorem sorted_head_le {x : Nat} {xs : List Nat} (hs : IsSorted (x :: xs)) :
    ∀ y ∈ xs, x ≤ y := by
  induction xs generalizing x with
  | nil => intro _ hy; cases hy
  | cons z zs ih =>
    intro y hy
    have ⟨hxz, hzs⟩ := hs
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hxz
    · exact Nat.le_trans hxz (ih hzs y hy')

theorem sorted_perm_eq {xs ys : List Nat}
    (hx : IsSorted xs) (hy : IsSorted ys) (hp : xs.Perm ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact List.Perm.nil_eq hp
  | cons x xs ih =>
    cases ys with
    | nil => exact absurd (hp.symm) (by intro h; have := List.Perm.nil_eq h; contradiction)
    | cons y ys =>
      have hxy : x = y := by
        have hx_in : x ∈ y :: ys := hp.mem_iff.mp (List.mem_cons_self ..)
        have hy_in : y ∈ x :: xs := hp.symm.mem_iff.mp (List.mem_cons_self ..)
        have h1 : y ≤ x := by
          rcases List.mem_cons.mp hx_in with rfl | h
          · exact Nat.le_refl _
          · exact sorted_head_le hy x h
        have h2 : x ≤ y := by
          rcases List.mem_cons.mp hy_in with rfl | h
          · exact Nat.le_refl _
          · exact sorted_head_le hx y h
        omega
      subst hxy
      have hxs : IsSorted xs := by
        cases xs with | nil => trivial | cons _ _ => exact hx.2
      have hys : IsSorted ys := by
        cases ys with | nil => trivial | cons _ _ => exact hy.2
      exact congrArg (x :: ·) (ih hxs hys ((List.perm_cons x).mp hp))

theorem sortNat_perm_eq {xs ys : List Nat} (hp : xs.Perm ys) :
    sortNat xs = sortNat ys :=
  sorted_perm_eq (sortNat_sorted xs) (sortNat_sorted ys)
    ((sortNat_perm xs).trans (hp.trans (sortNat_perm ys).symm))

/-- Deterministic FNV-style 1-WL color compression hash (collision soundness is not
    needed: identical graphs always produce identical hashes!). -/
def hashWL (c : Nat) (nbrColors : List Nat) : Nat :=
  let h0 := (c * 1000003 + 17) % 1000000007
  nbrColors.foldl (fun acc x => (acc * 1000033 + x + 31) % 1000000007) h0

/-- Compute the undirected neighbor list of vertex `v` in `t`. -/
def neighborsOf (t : CarbonTree) (v : Nat) : List Nat :=
  (List.range t.numCarbons).filter (fun w => adjBool t.edges v w)

/-- Iterative 1-WL vertex coloring (`k` refinement rounds starting from degree). -/
def wlColor (t : CarbonTree) : Nat → Nat → Nat
  | 0, v => t.deg v
  | k + 1, v =>
    let col := wlColor t k
    hashWL (col v) (sortNat ((neighborsOf t v).map col))

/-- Sorted 1-WL color multiset across all vertices `0..n-1`. -/
def wlSpectrum (k : Nat) (t : CarbonTree) : List Nat :=
  sortNat ((List.range t.numCarbons).map (wlColor t k))

/-- Sound 1-WL non-isomorphism test: `true` guarantees `¬ UnlabeledIso t1 t2`. -/
def checkNonIso (k : Nat) (t1 t2 : CarbonTree) : Bool :=
  wlSpectrum k t1 != wlSpectrum k t2

theorem perm_map_bijection_mn {m n : Nat} {fwd inv : Nat → Nat} {f : Nat → Nat} {g : Nat → Nat}
    (hmn : m = n)
    (hfwd : ∀ u, u < m → fwd u < n)
    (_hinv : ∀ v, v < n → inv v < m)
    (hleft : ∀ u, u < m → inv (fwd u) = u)
    (_hright : ∀ v, v < n → fwd (inv v) = v)
    (hfg : ∀ u, u < m → f u = g (fwd u)) :
    ((List.range m).map f).Perm ((List.range n).map g) := by
  have h1 : (List.range m).map f = (List.range m).map (fun u => g (fwd u)) :=
    List.map_congr_left (fun u hu => hfg u (List.mem_range.mp hu))
  rw [h1]
  have hnd1 : ((List.range m).map fwd).Nodup :=
    nodup_map_injOn List.nodup_range (fun a ha b hb heq => by
      have := congrArg inv heq
      rwa [hleft a (List.mem_range.mp ha), hleft b (List.mem_range.mp hb)] at this)
  have hperm_idx : ((List.range m).map fwd).Perm (List.range n) :=
    perm_of_nodup_subset_len hnd1 List.nodup_range
      (fun x hx => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
        exact List.mem_range.mpr (hfwd u (List.mem_range.mp hu)))
      (by simp [hmn])
  have hmapped := hperm_idx.map g
  rw [List.map_map] at hmapped
  exact hmapped

theorem iso_preserves_wlColor {t1 t2 : CarbonTree}
    (hwf1 : t1.wellFormed = true) (hwf2 : t2.wellFormed = true)
    (iso : TreeIso t1.numCarbons t1.edges t2.numCarbons t2.edges) :
    ∀ k v, v < t1.numCarbons → wlColor t1 k v = wlColor t2 k (iso.fwd v) := by
  intro k; induction k with
  | zero =>
    intro v hv
    exact iso_preserves_deg hwf1 hwf2 iso hv
  | succ k ih =>
    intro v hv
    simp only [wlColor]
    rw [ih v hv]
    have hnbr_perm :
        ((neighborsOf t1 v).map (wlColor t1 k)).Perm
        ((neighborsOf t2 (iso.fwd v)).map (wlColor t2 k)) := by
      have hnd1 : ((neighborsOf t1 v).map iso.fwd).Nodup :=
        nodup_map_injOn (List.nodup_range.filter _) (fun a ha b hb heq => by
          have ha' := List.mem_range.mp (List.mem_filter.mp ha).1
          have hb' := List.mem_range.mp (List.mem_filter.mp hb).1
          have := congrArg iso.inv heq
          rwa [iso.left_inv a ha', iso.left_inv b hb'] at this)
      have hnd2 : (neighborsOf t2 (iso.fwd v)).Nodup := List.nodup_range.filter _
      have hsub_fwd : ∀ x ∈ (neighborsOf t1 v).map iso.fwd, x ∈ neighborsOf t2 (iso.fwd v) :=
        fun x hx => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
          simp only [neighborsOf, List.mem_filter, List.mem_range] at hw ⊢
          refine ⟨iso.fwd_lt w hw.1, ?_⟩
          rw [adjBool_eq_true_iff] at hw ⊢
          exact (iso.preserves_adj v w hv hw.1).mp hw.2
      have hnd2_inv : ((neighborsOf t2 (iso.fwd v)).map iso.inv).Nodup :=
        nodup_map_injOn hnd2 (fun a ha b hb heq => by
          have ha' := List.mem_range.mp (List.mem_filter.mp ha).1
          have hb' := List.mem_range.mp (List.mem_filter.mp hb).1
          have := congrArg iso.fwd heq
          rwa [iso.right_inv a ha', iso.right_inv b hb'] at this)
      have hsub_inv : ∀ x ∈ (neighborsOf t2 (iso.fwd v)).map iso.inv, x ∈ neighborsOf t1 v :=
        fun x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          simp only [neighborsOf, List.mem_filter, List.mem_range] at hy ⊢
          have hw := iso.inv_lt y hy.1
          refine ⟨hw, ?_⟩
          rw [adjBool_eq_true_iff] at hy ⊢
          exact (iso.preserves_adj v (iso.inv y) hv hw).mpr (by rw [iso.right_inv y hy.1]; exact hy.2)
      have hcard_le : ∀ (a b : List Nat), a.Nodup → (∀ x ∈ a, x ∈ b) → a.length ≤ b.length := by
        intro a; induction a with
        | nil => intro _ _ _; simp
        | cons x rs ihr =>
          intro b hnda hsub
          have ⟨hnx, hrs⟩ := List.nodup_cons.mp hnda
          have hxb := hsub x (List.mem_cons_self ..)
          have hle := ihr (b.erase x) hrs (fun y hy =>
            (List.mem_erase_of_ne (fun heq => hnx (by rw [← heq]; exact hy))).mpr (hsub y (List.mem_cons_of_mem x hy)))
          have := List.length_erase_of_mem hxb; have := List.length_pos_of_mem hxb
          simp only [List.length_cons]; omega
      have hlen_eq : ((neighborsOf t1 v).map iso.fwd).length = (neighborsOf t2 (iso.fwd v)).length := by
        have hle1 := hcard_le _ _ hnd1 hsub_fwd
        have hle2 := hcard_le _ _ hnd2_inv hsub_inv
        rw [List.length_map] at hle1 hle2 ⊢
        omega
      have hperm_nbr : ((neighborsOf t1 v).map iso.fwd).Perm (neighborsOf t2 (iso.fwd v)) :=
        perm_of_nodup_subset_len hnd1 hnd2 hsub_fwd hlen_eq
      have hmap_eq :
          (neighborsOf t1 v).map (wlColor t1 k) =
          ((neighborsOf t1 v).map iso.fwd).map (wlColor t2 k) := by
        rw [List.map_map]
        exact List.map_congr_left (fun w hw => ih w (List.mem_range.mp (List.mem_filter.mp hw).1))
      rw [hmap_eq]
      exact hperm_nbr.map (wlColor t2 k)
    rw [sortNat_perm_eq hnbr_perm]

theorem iso_preserves_wlSpectrum {t1 t2 : CarbonTree}
    (hwf1 : t1.wellFormed = true) (hwf2 : t2.wellFormed = true)
    (k : Nat) (hiso : UnlabeledIso t1 t2) :
    wlSpectrum k t1 = wlSpectrum k t2 := by
  obtain ⟨iso⟩ := hiso
  unfold wlSpectrum
  exact sortNat_perm_eq
    (perm_map_bijection_mn iso.n_eq iso.fwd_lt iso.inv_lt iso.left_inv iso.right_inv
      (fun u hu => iso_preserves_wlColor hwf1 hwf2 iso k u hu))

/-- **Soundness of `checkNonIso`**: returning `true` proves `¬ UnlabeledIso t1 t2`. -/
theorem checkNonIso_sound {t1 t2 : CarbonTree} {k : Nat}
    (hwf1 : t1.wellFormed = true) (hwf2 : t2.wellFormed = true)
    (hdiff : checkNonIso k t1 t2 = true) :
    ¬ UnlabeledIso t1 t2 := by
  intro hiso
  unfold checkNonIso at hdiff
  rw [bne_iff_ne] at hdiff
  exact hdiff (iso_preserves_wlSpectrum hwf1 hwf2 k hiso)

-- ---------------------------------------------------------------------------
-- Section 4: Short negative certificates (mass, valence, T4, T2, M/W, M-perm)
-- ---------------------------------------------------------------------------

/-- Helper: enumerate all permutations of a list `xs`. -/
def insertEverywhere (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertEverywhere x ys).map (y :: ·)

def allPerms : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (allPerms xs).flatMap (insertEverywhere x)

theorem mem_insertEverywhere_erase {x : Nat} {zs : List Nat} (hx : x ∈ zs) :
    zs ∈ insertEverywhere x (zs.erase x) := by
  induction zs with
  | nil => cases hx
  | cons z zs ih =>
    by_cases hzx : z = x
    · subst hzx
      simp only [List.erase_cons_head]
      cases zs with
      | nil => simp [insertEverywhere]
      | cons y ys => simp [insertEverywhere]
    · have hmem : x ∈ zs := (List.mem_cons.mp hx).resolve_left (Ne.symm hzx)
      have hne : (z == x) = false := beq_eq_false_iff_ne.mpr hzx
      rw [List.erase_cons_tail (by simp [hne])]
      simp only [insertEverywhere, List.mem_cons, List.mem_map]
      exact Or.inr ⟨zs, ih hmem, rfl⟩

theorem allPerms_complete {xs zs : List Nat} (hp : zs.Perm xs) :
    zs ∈ allPerms xs := by
  induction xs generalizing zs with
  | nil =>
    have := List.Perm.nil_eq hp.symm
    subst this; simp [allPerms]
  | cons x xs ih =>
    have hx : x ∈ zs := hp.mem_iff.mpr (List.mem_cons_self ..)
    have her : (zs.erase x).Perm xs := by
      have hp1 : (x :: zs.erase x).Perm zs := (List.perm_cons_erase hx).symm
      exact (List.perm_cons x).mp (hp1.trans hp)
    exact List.mem_flatMap.mpr ⟨zs.erase x, ih her, mem_insertEverywhere_erase hx⟩

/-- Helper: every tree reachable under `M`, `W_adj`, or `W` has `n4 = 0`. -/
theorem reachableV3_MW_no_quat {reg : V3Regime} {F : List Nat} {G : CarbonTree}
    (hreg : reg = .M ∨ reg = .W_adj ∨ reg = .W)
    (hge : ∀ x ∈ F, 4 ≤ x) (hwfG : G.wellFormed = true)
    (hreach : ReachableV3 reg F G) :
    (degCounts G).n4 = 0 := by
  have hW : ReachableV3 .W F G := by
    rcases hreg with rfl | rfl | rfl
    · exact reachableV3_M_to_W hreach
    · exact reachableV3_Wadj_to_W hreach
    · exact hreach
  obtain ⟨seq, t, _, hw, hiso⟩ := (theorem_T2_W_iff hge).mp hW
  have hwfT := wbuild_wellFormed hw
  have hdeg_eq : (degCounts G).n4 = (degCounts t).n4 :=
    congrArg DegCounts.n4 (iso_preserves_degCounts hwfG hwfT (UnlabeledIso_symm hiso))
  rw [hdeg_eq]
  exact countVerts_eq_zero_of_all_false _ _ (fun v _ => by
    have := wbuild_max_deg_le_three hw v
    simp [show t.deg v ≠ 4 by omega])

/-- Short kernel-checkable refutation certificates for unreachable targets. -/
inductive V3ShortNegCert where
  | massMismatch
  | badValence
  | t4NegDimer
  | t4NegInsert
  | t4InducedDeg
  | t2EqualLen (r L : Nat)
  | mwNoQuat
  | mPermNonIso (k : Nat) (perms : List (List Nat))
  deriving Repr, DecidableEq

/-- Verify a short negative certificate against `(reg, F, G)`. -/
def verifyShortNegCert (reg : V3Regime) (F : List Nat) (G : CarbonTree)
    (cert : V3ShortNegCert) : Bool :=
  match cert with
  | .massMismatch => G.numCarbons != F.sum
  | .badValence => !(List.range G.numCarbons).all (fun v => G.deg v ≤ 4)
  | .t4NegDimer =>
    (reg == .Q) && ((degCounts G).n4 < 2 * (edgeDegVec G).m44)
  | .t4NegInsert =>
    (reg == .Q) && (F.length + (edgeDegVec G).m44 < 2 * (degCounts G).n4 + 1)
  | .t4InducedDeg =>
    (reg == .Q) && !checkInducedDeg4MaxLe1 G
  | .t2EqualLen r L =>
    ((reg == .W) || ((reg == .Q) && (degCounts G).n4 == 0)) &&
    (1 ≤ r) && (4 ≤ L) && (F == List.replicate r L) && !checkT2EqualLenW r L G
  | .mwNoQuat =>
    (reg != .Q) && !F.any (fun x => x < 4) && ((degCounts G).n4 > 0)
  | .mPermNonIso k perms =>
    (reg == .M) && !F.isEmpty && !F.any (fun x => x < 4) &&
    (allPerms F).all (fun p => perms.contains p && checkNonIso k (pure12Tree p) G)

/-- **Soundness of `verifyShortNegCert`**: returning `true` proves `¬ ReachableV3 reg F G`. -/
theorem verifyShortNegCert_sound {reg : V3Regime} {F : List Nat} {G : CarbonTree}
    {cert : V3ShortNegCert}
    (hwfG : G.wellFormed = true)
    (hok : verifyShortNegCert reg F G cert = true) :
    ¬ ReachableV3 reg F G := by
  intro hreach
  cases cert with
  | massMismatch =>
    simp only [verifyShortNegCert, bne_iff_ne] at hok
    exact hok (reachableV3_conservation hwfG hreach).1
  | badValence =>
    simp only [verifyShortNegCert, Bool.not_eq_true', List.all_eq_false, List.mem_range] at hok
    obtain ⟨v, hv, hgt⟩ := hok
    have hle := (reachableV3_conservation hwfG hreach).2.1 v hv
    exact hgt (decide_eq_true hle)
  | t4NegDimer =>
    simp only [verifyShortNegCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    rw [hok.1] at hreach
    exact theorem_T4_exclusion_negDimer hwfG hok.2 hreach
  | t4NegInsert =>
    simp only [verifyShortNegCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    rw [hok.1] at hreach
    exact theorem_T4_exclusion_negInsert hwfG hok.2 hreach
  | t4InducedDeg =>
    simp only [verifyShortNegCert, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
    rw [hok.1] at hreach
    exact theorem_T4_exclusion_inducedDeg hwfG hok.2 hreach
  | t2EqualLen r L =>
    simp only [verifyShortNegCert, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
               decide_eq_true_eq, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨⟨hreg, hr⟩, hL⟩, hF⟩, hchk⟩ := hok
    rcases hreg with hW | ⟨hQ, hn4z⟩
    · rw [hW, hF] at hreach
      exact checkT2EqualLenW_false_imp_unreachable hr hL hwfG hchk hreach
    · rw [hQ, hF] at hreach
      have hreachW := theorem_T4_Q_n4_zero_imp_W hwfG hn4z hreach
      exact checkT2EqualLenW_false_imp_unreachable hr hL hwfG hchk hreachW
  | mwNoQuat =>
    simp only [verifyShortNegCert, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true',
               List.any_eq_false, decide_eq_true_eq] at hok
    obtain ⟨⟨hneq, hge_b⟩, hpos⟩ := hok
    have hge : ∀ x ∈ F, 4 ≤ x := fun x hx => by
      have := hge_b x hx; simp at this; omega
    have hreg : reg = .M ∨ reg = .W_adj ∨ reg = .W := by
      cases reg <;> simp at hneq ⊢
    have hz := reachableV3_MW_no_quat hreg hge hwfG hreach
    omega
  | mPermNonIso k perms =>
    simp only [verifyShortNegCert, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
               List.any_eq_false, List.all_eq_true] at hok
    obtain ⟨⟨⟨hreg, hne⟩, hge_b⟩, hall⟩ := hok
    rw [hreg] at hreach
    have hne' : F ≠ [] := fun he => by simp [he] at hne
    have hge : ∀ x ∈ F, 4 ≤ x := fun x hx => by
      have := hge_b x hx; simp at this; omega
    obtain ⟨seq, hperm, hiso⟩ := (theorem_T1_link_to_M hne' hge).mp hreach
    have hmem : seq ∈ allPerms F := allPerms_complete hperm
    have ⟨_, hni⟩ := hall seq hmem
    have hge_s : ∀ x ∈ seq, 4 ≤ x := fun x hx => hge x (hperm.mem_iff.mp hx)
    have hwfS := pure12Tree_wellFormed hge_s
    exact checkNonIso_sound hwfS hwfG hni hiso

-- ---------------------------------------------------------------------------
-- Section 5: Inductive closed-set negative certs, completeness & T3 dichotomy
-- ---------------------------------------------------------------------------

/-- Remove duplicate elements from a `List Nat` while preserving membership. -/
def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs => if xs.contains x then dedupNat xs else x :: dedupNat xs

theorem mem_dedupNat_iff {x : Nat} {xs : List Nat} :
    x ∈ dedupNat xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedupNat]
  | cons y ys ih =>
    simp only [dedupNat]
    by_cases h : ys.contains y = true
    · simp only [h, ↓reduceIte, ih, List.mem_cons]
      have hy : y ∈ ys := List.contains_iff_mem.mp h
      exact ⟨Or.inr, fun hm => hm.elim (fun heq => by rwa [heq]) id⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]

/-- Remove duplicate states from a `List V3State` while preserving membership. -/
def dedupStates : List V3State → List V3State
  | [] => []
  | s :: ss => if ss.contains s then dedupStates ss else s :: dedupStates ss

theorem mem_dedupStates_iff {s : V3State} {ss : List V3State} :
    s ∈ dedupStates ss ↔ s ∈ ss := by
  induction ss with
  | nil => simp [dedupStates]
  | cons t ts ih =>
    simp only [dedupStates]
    by_cases h : ts.contains t = true
    · simp only [h, ↓reduceIte, ih, List.mem_cons]
      have ht : t ∈ ts := List.contains_iff_mem.mp h
      exact ⟨Or.inr, fun hm => hm.elim (fun heq => by rwa [heq]) id⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]

/-- Enumerate all possible initial states under `(reg, F)`. -/
def allInitStates (reg : V3Regime) (F : List Nat) : List V3State :=
  let lens := dedupNat F
  let modes : List InitMode := [.init12, .init21]
  lens.flatMap (fun L0 => modes.filterMap (fun mode => initV3 reg mode L0 F))

theorem allInitStates_complete {reg : V3Regime} {mode : InitMode} {L0 : Nat}
    {F : List Nat} {s0 : V3State} (hinit : initV3 reg mode L0 F = some s0) :
    s0 ∈ allInitStates reg F := by
  have hL0_mem : L0 ∈ F := by
    unfold initV3 at hinit
    split at hinit <;> try contradiction
    cases reg <;> cases mode <;> simp at hinit <;>
      (cases hd : deductOne L0 F with
       | none => simp [hd] at hinit
       | some rem => exact (deductOne_perm hd).symm.mem_iff.mp (List.mem_cons_self ..))
  unfold allInitStates
  refine List.mem_flatMap.mpr ⟨L0, mem_dedupNat_iff.mpr hL0_mem, ?_⟩
  refine List.mem_filterMap.mpr ⟨mode, ?_, hinit⟩
  cases mode <;> simp

/-- Enumerate all valid one-step successor states from `s`. -/
def allSuccStates (s : V3State) : List V3State :=
  if s.closed then []
  else
    let lens := dedupNat s.remainingF
    let opsHydro : List V3Step := [.hydrogenate]
    let opsIns : List V3Step :=
      lens.flatMap (fun L => [.insert12 L, .insert21 L])
    let opsWalk : List V3Step :=
      if s.regime == .M then []
      else (List.range s.tree.numCarbons).map V3Step.chainWalk
    let opsDimer : List V3Step :=
      match s.regime with
      | .Q => lens.flatMap (fun L1 => lens.map (fun L2 => .coupleDimer L1 L2))
      | _ => []
    let opsTrimer : List V3Step :=
      match s.regime with
      | .Q => lens.flatMap (fun L1 => lens.flatMap (fun L2 => lens.map (fun L3 => .coupleTrimer L1 L2 L3)))
      | _ => []
    (opsHydro ++ opsIns ++ opsWalk ++ opsDimer ++ opsTrimer).filterMap (stepV3 s)

theorem deductOne_mem_source {L : Nat} {F F' : List Nat} (h : deductOne L F = some F') :
    L ∈ F :=
  (deductOne_perm h).symm.mem_iff.mp (List.mem_cons_self ..)

theorem allSuccStates_complete {s s' : V3State} {op : V3Step}
    (hst : stepV3 s op = some s') :
    s' ∈ allSuccStates s := by
  have hnotcl : s.closed = false := by
    unfold stepV3 at hst; cases hc : s.closed <;> simp [hc] at hst ⊢
  unfold allSuccStates
  simp only [hnotcl, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap]
  refine ⟨op, ?_, hst⟩
  cases op with
  | hydrogenate => simp
  | insert12 len =>
    have hmem : len ∈ s.remainingF := by
      unfold stepV3 at hst; simp only [hnotcl, Bool.false_eq_true, ↓reduceIte] at hst
      split at hst; · contradiction
      cases hd : deductOne len s.remainingF with
      | none => simp [hd] at hst
      | some rem => exact deductOne_mem_source hd
    simp only [List.mem_append]
    left; left; left; right
    exact List.mem_flatMap.mpr ⟨len, mem_dedupNat_iff.mpr hmem, by simp⟩
  | insert21 len =>
    have hmem : len ∈ s.remainingF := by
      unfold stepV3 at hst; simp only [hnotcl, Bool.false_eq_true, ↓reduceIte] at hst
      split at hst; · contradiction
      cases hd : deductOne len s.remainingF with
      | none => simp [hd] at hst
      | some rem => exact deductOne_mem_source hd
    simp only [List.mem_append]
    left; left; left; right
    exact List.mem_flatMap.mpr ⟨len, mem_dedupNat_iff.mpr hmem, by simp⟩
  | chainWalk u =>
    unfold stepV3 at hst; simp only [hnotcl, Bool.false_eq_true, ↓reduceIte] at hst
    cases hreg : s.regime == .M
    · simp only [hreg, Bool.false_eq_true, ↓reduceIte] at hst
      by_cases hge : u ≥ s.tree.numCarbons
      · simp [hge] at hst
      simp only [List.mem_append]
      left; left; right
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_range]
      exact ⟨u, by omega, rfl⟩
    · simp [hreg] at hst
  | coupleDimer L1 L2 =>
    unfold stepV3 at hst; simp only [hnotcl, Bool.false_eq_true, ↓reduceIte] at hst
    cases hreg : s.regime with
    | Q =>
      simp only [hreg] at hst
      split at hst; · contradiction
      cases hd : deductTwo L1 L2 s.remainingF with
      | none => simp [hd] at hst
      | some rem =>
        have hp := deductTwo_perm hd
        have h1 : L1 ∈ s.remainingF := hp.symm.mem_iff.mp (List.mem_cons_self ..)
        have h2 : L2 ∈ s.remainingF := hp.symm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        simp only [List.mem_append]
        left; right
        exact List.mem_flatMap.mpr ⟨L1, mem_dedupNat_iff.mpr h1,
          List.mem_map.mpr ⟨L2, mem_dedupNat_iff.mpr h2, rfl⟩⟩
    | M | W | W_adj => simp [hreg] at hst
  | coupleTrimer L1 L2 L3 =>
    unfold stepV3 at hst; simp only [hnotcl, Bool.false_eq_true, ↓reduceIte] at hst
    cases hreg : s.regime with
    | Q =>
      simp only [hreg] at hst
      split at hst; · contradiction
      cases hd : deductThree L1 L2 L3 s.remainingF with
      | none => simp [hd] at hst
      | some rem =>
        have hp := deductThree_perm hd
        have h1 : L1 ∈ s.remainingF := hp.symm.mem_iff.mp (List.mem_cons_self ..)
        have h2 : L2 ∈ s.remainingF := hp.symm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have h3 : L3 ∈ s.remainingF :=
          hp.symm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        simp only [List.mem_append]
        right
        exact List.mem_flatMap.mpr ⟨L1, mem_dedupNat_iff.mpr h1,
          List.mem_flatMap.mpr ⟨L2, mem_dedupNat_iff.mpr h2,
            List.mem_map.mpr ⟨L3, mem_dedupNat_iff.mpr h3, rfl⟩⟩⟩
    | M | W | W_adj => simp [hreg] at hst

/-- Inductive closed-set negative certificate: proves `¬ ReachableV3 reg F G` by exhibiting
    a finite state set containing all initial states, closed under all successors, and
    excluding `G` at every closed terminal state via sound 1-WL. -/
structure V3ClosedSetNegCert where
  states : List V3State
  wlRounds : Nat
  deriving Repr, DecidableEq

/-- Boolean closure invariant check: `states` covers all initial states and is closed
    under `allSuccStates`. -/
def isClosedInv (reg : V3Regime) (F : List Nat) (states : List V3State) : Bool :=
  (allInitStates reg F).all (fun s0 => states.contains s0) &&
  states.all (fun s => (allSuccStates s).all (fun s' => states.contains s'))

/-- Verify a `V3ClosedSetNegCert` against `(reg, F, G)`. -/
def verifyClosedSetNegCert (reg : V3Regime) (F : List Nat) (G : CarbonTree)
    (cert : V3ClosedSetNegCert) : Bool :=
  isClosedInv reg F cert.states &&
  cert.states.all (fun s =>
    s.tree.wellFormed &&
    (!(s.closed && s.remainingF.isEmpty) || checkNonIso cert.wlRounds s.tree G))

theorem closedInv_runV3_mem {reg : V3Regime} {F : List Nat} {states : List V3State}
    {s : V3State} {steps : List V3Step} {s' : V3State}
    (hcl : isClosedInv reg F states = true)
    (hs : s ∈ states) (hrun : runV3 s steps = some s') :
    s' ∈ states := by
  simp only [isClosedInv, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hcl
  induction steps generalizing s with
  | nil => simp [runV3] at hrun; subst hrun; exact hs
  | cons op rest ih =>
    simp only [runV3] at hrun
    cases hst : stepV3 s op with
    | none => simp [hst] at hrun
    | some s1 =>
      simp only [hst] at hrun
      exact ih (hcl.2 s hs s1 (allSuccStates_complete hst)) hrun

/-- **Soundness of `verifyClosedSetNegCert`**: proves `¬ ReachableV3 reg F G`. -/
theorem verifyClosedSetNegCert_sound {reg : V3Regime} {F : List Nat} {G : CarbonTree}
    {cert : V3ClosedSetNegCert}
    (hwfG : G.wellFormed = true)
    (hok : verifyClosedSetNegCert reg F G cert = true) :
    ¬ ReachableV3 reg F G := by
  intro ⟨mode, L0, steps, s0, s, hinit, hrun, hclosed, hrem, hiso⟩
  unfold verifyClosedSetNegCert at hok
  simp only [Bool.and_eq_true, List.all_eq_true] at hok
  have ⟨hcl, hall⟩ := hok
  have hs0_in : s0 ∈ cert.states := by
    have hcl' := hcl
    simp only [isClosedInv, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hcl'
    exact hcl'.1 s0 (allInitStates_complete hinit)
  have hs_in : s ∈ cert.states := closedInv_runV3_mem hcl hs0_in hrun
  have hspec := hall s hs_in
  simp only [Bool.or_eq_true, Bool.not_eq_true',
             Bool.and_eq_false_iff, hclosed, hrem, List.isEmpty_nil] at hspec
  rcases hspec with ⟨hwfS, hbad | hni⟩
  · cases hbad with
    | inl h => contradiction
    | inr h => contradiction
  · exact checkNonIso_sound hwfS hwfG hni hiso

/-- Visited-set BFS closure builder with explicit fuel bound. -/
def bfsClosureLoop : Nat → List V3State → List V3State → List V3State
  | 0, _, vis => vis
  | _ + 1, [], vis => vis
  | fuel + 1, s :: frontier, vis =>
    let newSuccs := (allSuccStates s).filter (fun s' => !vis.contains s')
    let newDedup := dedupStates newSuccs
    bfsClosureLoop fuel (frontier ++ newDedup) (vis ++ newDedup)

/-- Compute the finite reachable state closure under `(reg, F)` with `fuel` BFS expansions. -/
def exactReachableClosure (reg : V3Regime) (F : List Nat) (fuel : Nat) : List V3State :=
  let init := dedupStates (allInitStates reg F)
  bfsClosureLoop fuel init init

theorem exactReachableClosure_complete {reg : V3Regime} {F : List Nat} {fuel : Nat}
    {mode : InitMode} {L0 : Nat} {steps : List V3Step} {s0 s : V3State}
    (hcl : isClosedInv reg F (exactReachableClosure reg F fuel) = true)
    (hinit : initV3 reg mode L0 F = some s0)
    (hrun : runV3 s0 steps = some s) :
    s ∈ exactReachableClosure reg F fuel := by
  have hcl' := hcl
  simp only [isClosedInv, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hcl'
  exact closedInv_runV3_mem hcl (hcl'.1 s0 (allInitStates_complete hinit)) hrun

/-- Reachable execution state predicate from `(reg, F)`. -/
def IsReachState (reg : V3Regime) (F : List Nat) (s : V3State) : Prop :=
  ∃ mode L0 steps s0, initV3 reg mode L0 F = some s0 ∧ runV3 s0 steps = some s

theorem allInitStates_sound {reg : V3Regime} {F : List Nat} {s0 : V3State}
    (hmem : s0 ∈ allInitStates reg F) : IsReachState reg F s0 := by
  unfold allInitStates at hmem
  obtain ⟨L0, _, hm⟩ := List.mem_flatMap.mp hmem
  obtain ⟨mode, _, hinit⟩ := List.mem_filterMap.mp hm
  exact ⟨mode, L0, [], s0, hinit, rfl⟩

theorem allSuccStates_sound {reg : V3Regime} {F : List Nat} {s s' : V3State}
    (hs : IsReachState reg F s) (hmem : s' ∈ allSuccStates s) :
    IsReachState reg F s' := by
  unfold allSuccStates at hmem
  by_cases hc : s.closed = true
  · simp [hc] at hmem
  simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap] at hmem
  obtain ⟨op, _, hst⟩ := hmem
  obtain ⟨mode, L0, steps, s0, hinit, hrun⟩ := hs
  exact ⟨mode, L0, steps ++ [op], s0, hinit, runV3_append hrun (by simp [runV3, hst])⟩

theorem bfsClosureLoop_sound {reg : V3Regime} {F : List Nat}
    {fuel : Nat} {frontier vis : List V3State}
    (hfront : ∀ s ∈ frontier, IsReachState reg F s)
    (hvis : ∀ s ∈ vis, IsReachState reg F s) :
    ∀ s ∈ bfsClosureLoop fuel frontier vis, IsReachState reg F s := by
  induction fuel generalizing frontier vis with
  | zero => exact hvis
  | succ fuel ih =>
    cases frontier with
    | nil => exact hvis
    | cons s rest =>
      have hs : IsReachState reg F s := hfront s (List.mem_cons_self ..)
      have hnew : ∀ s' ∈ dedupStates ((allSuccStates s).filter (fun s' => !vis.contains s')),
          IsReachState reg F s' := by
        intro s' hm
        have hf := (List.mem_filter.mp (mem_dedupStates_iff.mp hm)).1
        exact allSuccStates_sound hs hf
      apply ih
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hfront x (List.mem_cons_of_mem _ h1)
        · exact hnew x h2
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hvis x h1
        · exact hnew x h2

theorem exactReachableClosure_sound {reg : V3Regime} {F : List Nat} {fuel : Nat} {s : V3State}
    (hmem : s ∈ exactReachableClosure reg F fuel) :
    IsReachState reg F s := by
  apply bfsClosureLoop_sound
  · intro x hx; exact allInitStates_sound (mem_dedupStates_iff.mp hx)
  · intro x hx; exact allInitStates_sound (mem_dedupStates_iff.mp hx)
  · exact hmem

/-- **Theorem T3 (Self-Contained Exact Dichotomy for `exactReachableClosure`)**:
    Requires NO external reachability-soundness hypothesis — every state in
    `exactReachableClosure` is proved genuinely reachable from `initV3` via `runV3`. -/
theorem theorem_T3_closure_dichotomy {reg : V3Regime} {F : List Nat} {G : CarbonTree} {fuel : Nat}
    (hcl : isClosedInv reg F (exactReachableClosure reg F fuel) = true) :
    ReachableV3 reg F G ↔
      ∃ s ∈ exactReachableClosure reg F fuel,
        s.closed = true ∧ s.remainingF = [] ∧ UnlabeledIso s.tree G := by
  constructor
  · intro ⟨mode, L0, steps, s0, s, hinit, hrun, hclosed, hrem, hiso⟩
    exact ⟨s, exactReachableClosure_complete hcl hinit hrun, hclosed, hrem, hiso⟩
  · intro ⟨s, hmem, hclosed, hrem, hiso⟩
    obtain ⟨mode, L0, steps, s0, hinit, hrun⟩ := exactReachableClosure_sound hmem
    exact ⟨mode, L0, steps, s0, s, hinit, hrun, hclosed, hrem, hiso⟩

/-- **Theorem T3 (Exact Reachability Dichotomy over Closed State Certificates)**:
    Whenever `states` satisfies `isClosedInv reg F states = true`, target tree `G` is
    reachable under `(reg, F)` iff some closed empty-feedstock state in `states` is
    unlabeled-isomorphic to `G`. -/
theorem theorem_T3_dichotomy {reg : V3Regime} {F : List Nat} {G : CarbonTree}
    {states : List V3State}
    (hcl : isClosedInv reg F states = true)
    (hreach_sound : ∀ s ∈ states, s.closed = true → s.remainingF = [] →
      UnlabeledIso s.tree G → ReachableV3 reg F G) :
    ReachableV3 reg F G ↔
      ∃ s ∈ states, s.closed = true ∧ s.remainingF = [] ∧ UnlabeledIso s.tree G := by
  constructor
  · intro ⟨mode, L0, steps, s0, s, hinit, hrun, hclosed, hrem, hiso⟩
    have hcl' := hcl
    simp only [isClosedInv, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hcl'
    exact ⟨s, closedInv_runV3_mem hcl (hcl'.1 s0 (allInitStates_complete hinit)) hrun,
           hclosed, hrem, hiso⟩
  · intro ⟨s, hmem, hclosed, hrem, hiso⟩
    exact hreach_sound s hmem hclosed hrem hiso

-- ---------------------------------------------------------------------------
-- Section 6: `rfl` fault-injection, control, closed-set & regression suite
-- ---------------------------------------------------------------------------

/-- Fault F1: 99-monomer / feedstock-mismatch proposal is rejected. -/
theorem fault_F1_99monomer_rejected :
    checkRawProposalV3 .M .init12 8 [8, 8]
      [.insert12 8, .insert12 99, .hydrogenate]
      (pure12Tree [8, 8]) (List.range 16) = .error .invalidStep := rfl

/-- Fault F2: regime violation (`chainWalk` under `M`) is rejected. -/
theorem fault_F2_regime_violation_rejected :
    checkRawProposalV3 .M .init12 8 [8, 8]
      [.chainWalk 1, .insert12 8, .hydrogenate]
      (pure12Tree [8, 8]) (List.range 16) = .error .invalidStep := rfl

/-- Fault F3: invalid bijection (`Y(1,8,10)` → `Y(1,7,11)`) is rejected. -/
theorem fault_F3_invalid_bijection_rejected :
    checkRawProposalV3 .W .init12 10 [10, 10]
      [.chainWalk 1, .insert21 10, .hydrogenate]
      tree_Y_1_7_11
      [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] =
    .error .bijectionMismatch := rfl

/-- Fault F4: unclosed trace (missing `.hydrogenate`) is rejected. -/
theorem fault_F4_unclosed_rejected :
    checkRawProposalV3 .M .init12 8 [8, 8]
      [.insert12 8]
      (pure12Tree [8, 8]) (List.range 16) = .error .unclosedTrace := rfl

/-- Fault F4b: post-hydrogenate step is rejected. -/
theorem fault_F4b_post_hydro_rejected :
    checkRawProposalV3 .M .init12 8 [8, 8]
      [.insert12 8, .hydrogenate, .chainWalk 0]
      (pure12Tree [8, 8]) (List.range 16) = .error .invalidStep := rfl

/-- Fault F5: raw bare-fragment input (`rawFragment` `6/6/7` style) is rejected. -/
theorem fault_F5_raw_fragment_667_rejected :
    checkRawProposalV3 .Q .init12 8 [8, 8, 8]
      [.rawFragment (linearChain 6) 1, .hydrogenate]
      (linearChain 24) (List.range 24) = .error .forbiddenFragment := rfl

/-- Control C1: valid quaternary coupling `Q` `[8, 8, 8]` trace is accepted. -/
def control_C1_target : CarbonTree :=
  coupleAt (linearChain 8) 0 (mixedDimer 8 8)

theorem control_C1_valid_Q_accepted :
    checkRawProposalV3 .Q .init12 8 [8, 8, 8]
      [.coupleDimer 8 8, .hydrogenate]
      control_C1_target (List.range 24) = .ok () := rfl

/-- Valid `V3ClosedSetNegCert` proving `¬ ReachableV3 .M [4, 4] (linearChain 8)` via `rfl`. -/
def negcert_M_4_4_states : List V3State :=
  [ { tree := linearChain 4, metalSite := 0, remainingF := [4],
      usedMonomers := 1, regime := .M, closed := false },
    { tree := pure12Tree [4, 4], metalSite := 5, remainingF := [],
      usedMonomers := 2, regime := .M, closed := false },
    { tree := pure12Tree [4, 4], metalSite := 5, remainingF := [],
      usedMonomers := 2, regime := .M, closed := true } ]

def negcert_M_4_4 : V3ClosedSetNegCert :=
  { states := negcert_M_4_4_states, wlRounds := 2 }

theorem negcert_M_4_4_linearChain8_valid :
    verifyClosedSetNegCert .M [4, 4] (linearChain 8) negcert_M_4_4 = true := rfl

theorem negcert_M_4_4_linearChain8_sound :
    ¬ ReachableV3 .M [4, 4] (linearChain 8) :=
  verifyClosedSetNegCert_sound (linearChain_wellFormed 8) negcert_M_4_4_linearChain8_valid

/-- Tampered closed-set cert 1: missing initial state is rejected. -/
theorem negcert_tampered_missing_init_rejected :
    verifyClosedSetNegCert .M [4, 4] (linearChain 8)
      { states := negcert_M_4_4_states.tail, wlRounds := 2 } = false := rfl

/-- Tampered closed-set cert 2: missing successor state is rejected. -/
theorem negcert_tampered_missing_succ_rejected :
    verifyClosedSetNegCert .M [4, 4] (linearChain 8)
      { states := negcert_M_4_4_states.take 2, wlRounds := 2 } = false := rfl

/-- Tampered closed-set cert 3: non-excluded reachable target is rejected. -/
theorem negcert_tampered_target_hit_rejected :
    verifyClosedSetNegCert .M [4, 4] (pure12Tree [4, 4]) negcert_M_4_4 = false := rfl

/-- Regression: cyclic `chainWalk` under `W` with single monomer `[4]` closes cleanly
    in a finite 8-state visited set without looping. -/
theorem regression_cyclic_chainWalk_closed :
    isClosedInv .W [4] (exactReachableClosure .W [4] 16) = true := rfl

/-- Regression: strict `checkRawProposalV3` rejects `M [10,10]` trace producing `Y(1,8,10)`
    when target is the same-count non-isomorphic tree `Y(1,7,11)`. -/
theorem regression_Y1810_vs_Y1711_strict_rejected :
    checkRawProposalV3 .M .init12 10 [10, 10]
      [.insert12 10, .hydrogenate]
      tree_Y_1_7_11 (List.range 20) = .error .bijectionMismatch := rfl

/-- Regression: monomer `Q [4]` linear chain passes the fixed count-level pre-screen. -/
theorem regression_Q_monomer4_prescreen_accepted :
    checkRawGraphProposalV3
      { graph := { numAtoms := 4, edges := [(3, 2), (2, 1), (1, 0)], claimedHydrogens := 10 }
        regime := .Q, initMode := .init12, initLen := 4
        feedstock := [4], steps := [.hydrogenate] } = true := rfl

/-- Regression: monomer `Q [4]` linear chain passes strict positive certificate verification. -/
theorem regression_Q_monomer4_pos_accepted :
    verifyPosCert
      { regime := .Q, initMode := .init12, initLen := 4
        feedstock := [4], steps := [.hydrogenate]
        target := linearChain 4, bij := List.range 4 } = true := rfl

end VeriChemV3Certs
