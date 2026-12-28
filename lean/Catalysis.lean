import Core
import Polytope

namespace VeriChemCatalysis

open VeriChemCore
open VeriChemPolytope

/-- Extend `t0` by attaching a linear chain of `k` new carbons starting from `prev`. -/
def attachChain (t0 : CarbonTree) (prev : Nat) : Nat → CarbonTree
  | 0 => t0
  | k + 1 =>
    let next := t0.numCarbons
    attachChain (.attach t0 prev) next k

/-- Linear alkane chain `0 - 1 - ... - (len - 1)` for `len ≥ 1`. -/
def linearChain : Nat → CarbonTree
  | 0 => .base
  | len + 1 => attachChain .base 0 len

/-- Attach an α-olefin monomer of length `len ≥ 2` at carbon `site`.
    - `atBeta = true` (1,2-insertion): `site` bonds to internal `C'_1`, new metal sits on
      terminal `C'_0` (index `t.numCarbons + 1`, degree 1).
    - `atBeta = false` (2,1-insertion): `site` bonds to terminal `C'_0`, new metal sits on
      internal `C'_1` (index `t.numCarbons + 1`, degree 2). -/
def attachMonomerAt (t : CarbonTree) (site : Nat) (len : Nat) (atBeta : Bool) : CarbonTree :=
  let cA := t.numCarbons
  let t1 := CarbonTree.attach t site
  let t2 := CarbonTree.attach t1 cA
  let tailStart := if atBeta then cA else cA + 1
  attachChain t2 tailStart (len - 2)

/-- Shift all parent indices of `frag` by `shift` and attach root `0` of `frag` to `attachAt` in `t0`. -/
def mergeAux (t0 : CarbonTree) (shift attachAt : Nat) : CarbonTree → CarbonTree
  | .base => .attach t0 attachAt
  | .attach sub p => .attach (mergeAux t0 shift attachAt sub) (p + shift)

/-- Couple `frag` (root `0`) onto `site` of `t0`. -/
def coupleAt (t0 : CarbonTree) (site : Nat) (frag : CarbonTree) : CarbonTree :=
  mergeAux t0 t0.numCarbons site frag

/-- Minimal 1,1-disubstituted vinylidene dimer macromonomer (`r = 2`, `n = 2*L`, `L ≥ 4`)
    rooted at its degree-3 vinylidene carbon (index `0`). -/
def dimerMacromonomer (L : Nat) : CarbonTree :=
  let t1 := CarbonTree.attach .base 0
  let t2 := attachChain t1 0 (L - 2)
  attachChain t2 0 L

/-- Catalytic oligomerization regime. -/
inductive Regime where
  | metallocene12
  | chainWalking
  | quaternaryCoupling
  deriving Repr, DecidableEq

/-- Monomer initiation regioselectivity. -/
inductive InitMode where
  | init12
  | init21
  deriving Repr, DecidableEq

/-- Elementary catalytic rewrite operator. -/
inductive OligoStep where
  | insert12 (len : Nat)
  | insert21 (len : Nat)
  | chainWalk (newSite : Nat)
  | vinylideneCouple (frag : CarbonTree) (fragMonomers : Nat)
  | hydrogenate
  deriving Repr, DecidableEq

/-- State of a growing (or hydrogenated) PAO oligomer skeleton. -/
structure OligoState where
  tree : CarbonTree
  metalSite : Nat
  monomers : Nat
  regime : Regime
  closed : Bool
  deriving Repr, DecidableEq

/-- Initialize a single α-olefin monomer chain (`L ≥ 2`) under the chosen regime and mode. -/
def initOligo (reg : Regime) (mode : InitMode) (L : Nat) : Option OligoState :=
  if L < 2 then none
  else
    let mSite := match mode with
      | .init12 => 0
      | .init21 => 1
    match reg, mode with
    | .metallocene12, .init21 => none
    | _, _ =>
      some { tree := linearChain L
             metalSite := mSite
             monomers := 1
             regime := reg
             closed := false }

/-- Single checked catalytic rewrite step. -/
def stepOligo (s : OligoState) (op : OligoStep) : Option OligoState :=
  if s.closed then none
  else
    match op with
    | .hydrogenate =>
      some { s with closed := true }
    | .insert12 len =>
      if len < 2 then none
      else if s.tree.deg s.metalSite > 2 then none
      else if s.regime == .metallocene12 && s.tree.deg s.metalSite != 1 then none
      else
        let n0 := s.tree.numCarbons
        some { s with
          tree := attachMonomerAt s.tree s.metalSite len true
          metalSite := n0 + 1
          monomers := s.monomers + 1 }
    | .insert21 len =>
      if len < 2 then none
      else if s.regime == .metallocene12 then none
      else if s.tree.deg s.metalSite > 2 then none
      else
        let n0 := s.tree.numCarbons
        some { s with
          tree := attachMonomerAt s.tree s.metalSite len false
          metalSite := n0 + 1
          monomers := s.monomers + 1 }
    | .chainWalk newSite =>
      if s.regime == .metallocene12 then none
      else if newSite ≥ s.tree.numCarbons then none
      else if s.tree.deg newSite > 2 then none
      else
        some { s with metalSite := newSite }
    | .vinylideneCouple frag fragMonomers =>
      match s.regime with
      | .quaternaryCoupling =>
        if fragMonomers < 2 then none
        else if !frag.wellFormed || !frag.checkValence then none
        else if frag.deg 0 > 3 then none
        else if countVerts (fun v => frag.deg v == 4) frag.numCarbons > fragMonomers - 2 then none
        else if (s.monomers == 1 && s.tree.deg s.metalSite > 2) ||
                s.tree.deg s.metalSite > 3 then none
        else
          let n0 := s.tree.numCarbons
          let tNew := coupleAt s.tree s.metalSite frag
          some { s with
            tree := tNew
            metalSite := n0
            monomers := s.monomers + fragMonomers }
      | _ => none

/-- Execute a finite list of catalytic steps. -/
def runOligo (s : OligoState) : List OligoStep → Option OligoState
  | [] => some s
  | op :: rest =>
    match stepOligo s op with
    | none => none
    | some s' => runOligo s' rest

theorem attachChain_numCarbons (t0 : CarbonTree) (prev k : Nat) :
    (attachChain t0 prev k).numCarbons = t0.numCarbons + k := by
  induction k generalizing t0 prev with
  | zero => simp [attachChain]
  | succ k ih =>
    simp [attachChain, ih, CarbonTree.numCarbons]
    omega

theorem attachChain_wellFormed {t0 : CarbonTree} {prev : Nat} (k : Nat)
    (hwf : t0.wellFormed = true) (hp : prev < t0.numCarbons) :
    (attachChain t0 prev k).wellFormed = true := by
  induction k generalizing t0 prev with
  | zero => exact hwf
  | succ k ih =>
    simp only [attachChain]
    apply ih
    · exact (wellFormed_attach_iff t0 prev).mpr ⟨hwf, hp⟩
    · simp [CarbonTree.numCarbons]

theorem attachChain_deg (t0 : CarbonTree) (prev k v : Nat)
    (hwf : t0.wellFormed = true) (hp : prev < t0.numCarbons) :
    (attachChain t0 prev k).deg v =
      if k = 0 then t0.deg v
      else if v < t0.numCarbons then
        if v = prev then t0.deg v + 1 else t0.deg v
      else if v < t0.numCarbons + k - 1 then 2
      else if v = t0.numCarbons + k - 1 then 1
      else 0 := by
  induction k generalizing t0 prev with
  | zero => simp [attachChain]
  | succ k ih =>
    simp only [attachChain]
    have hwf1 : (CarbonTree.attach t0 prev).wellFormed = true :=
      (wellFormed_attach_iff t0 prev).mpr ⟨hwf, hp⟩
    have hn1 : t0.numCarbons < (CarbonTree.attach t0 prev).numCarbons := by
      simp [CarbonTree.numCarbons]
    rw [ih (CarbonTree.attach t0 prev) t0.numCarbons hwf1 hn1]
    have hdeg1 : (CarbonTree.attach t0 prev).deg v =
        if v = t0.numCarbons then 1
        else if v = prev then t0.deg v + 1
        else t0.deg v := deg_attach_eq t0 hwf hp
    simp only [CarbonTree.numCarbons] at ⊢
    cases k with
    | zero =>
      simp only [↓reduceIte, Nat.succ_ne_zero]
      rw [hdeg1]
      by_cases h1 : v < t0.numCarbons
      · have hne : v ≠ t0.numCarbons := by omega
        simp [h1, hne]
      · by_cases h2 : v = t0.numCarbons
        · subst h2; simp
        · have hz : t0.deg v = 0 := deg_eq_zero_of_ge hwf (by omega)
          have hnp : v ≠ prev := by omega
          simp [h1, h2, hnp, hz]
    | succ k' =>
      rw [hdeg1]
      by_cases h1 : v < t0.numCarbons
      · have hlt' : v < t0.numCarbons + 1 := by omega
        have hne : v ≠ t0.numCarbons := by omega
        simp [h1, hlt', hne]
      · by_cases h2 : v = t0.numCarbons
        · subst h2
          have hlt' : t0.numCarbons < t0.numCarbons + 1 := by omega
          simp [hlt']
        · have hge : ¬ (v < t0.numCarbons + 1) := by omega
          have heq1 : t0.numCarbons + 1 + (k' + 1) - 1 = t0.numCarbons + (k' + 1 + 1) - 1 := by omega
          simp [h1, hge, heq1]

theorem attachMonomerAt_numCarbons (t : CarbonTree) (site len : Nat) (atBeta : Bool)
    (hlen : 2 ≤ len) :
    (attachMonomerAt t site len atBeta).numCarbons = t.numCarbons + len := by
  simp only [attachMonomerAt, attachChain_numCarbons, CarbonTree.numCarbons]
  omega

theorem attachMonomerAt_wellFormed {t : CarbonTree} {site len : Nat} {atBeta : Bool}
    (hwf : t.wellFormed = true) (hsite : site < t.numCarbons) :
    (attachMonomerAt t site len atBeta).wellFormed = true := by
  simp only [attachMonomerAt]
  apply attachChain_wellFormed
  · exact (wellFormed_attach_iff _ _).mpr
      ⟨(wellFormed_attach_iff _ _).mpr ⟨hwf, hsite⟩, by simp [CarbonTree.numCarbons]⟩
  · cases atBeta <;> simp [CarbonTree.numCarbons] <;> omega

theorem attachMonomerAt_deg (t : CarbonTree) {site len v : Nat} (atBeta : Bool)
    (hwf : t.wellFormed = true) (hsite : site < t.numCarbons) (hlen : 2 ≤ len) :
    (attachMonomerAt t site len atBeta).deg v =
      if v < t.numCarbons then
        if v = site then t.deg v + 1 else t.deg v
      else if v = t.numCarbons then
        if atBeta then (if len = 2 then 2 else 3) else 2
      else if v = t.numCarbons + 1 then
        if atBeta then 1 else (if len = 2 then 1 else 2)
      else if v < t.numCarbons + len - 1 then 2
      else if v = t.numCarbons + len - 1 then 1
      else 0 := by
  simp only [attachMonomerAt]
  have hwf1 : (CarbonTree.attach t site).wellFormed = true :=
    (wellFormed_attach_iff t site).mpr ⟨hwf, hsite⟩
  have hwf2 : (CarbonTree.attach (CarbonTree.attach t site) t.numCarbons).wellFormed = true :=
    (wellFormed_attach_iff _ _).mpr ⟨hwf1, by simp [CarbonTree.numCarbons]⟩
  have htgt : (if atBeta then t.numCarbons else t.numCarbons + 1) <
      (CarbonTree.attach (CarbonTree.attach t site) t.numCarbons).numCarbons := by
    cases atBeta <;> simp [CarbonTree.numCarbons] <;> omega
  rw [attachChain_deg _ _ (len - 2) v hwf2 htgt]
  have hd2 := deg_attach_eq (CarbonTree.attach t site) (p := t.numCarbons) (v := v)
    hwf1 (by simp [CarbonTree.numCarbons])
  have hd1 := deg_attach_eq t (p := site) (v := v) hwf hsite
  simp only [CarbonTree.numCarbons] at hd2 ⊢
  rw [hd2, hd1]
  by_cases hlen2 : len = 2
  · subst hlen2
    cases atBeta <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_self]
    all_goals (
      by_cases h1 : v < t.numCarbons
      · have hne0 : v ≠ t.numCarbons := by omega
        have hne1 : v ≠ t.numCarbons + 1 := by omega
        simp [h1, hne0, hne1]
      · by_cases h2 : v = t.numCarbons
        · subst h2; simp
        · by_cases h3 : v = t.numCarbons + 1
          · subst h3; simp [h1]
          · have hz : t.deg v = 0 := deg_eq_zero_of_ge hwf (by omega)
            have hnp : v ≠ site := by omega
            have hlt' : ¬ (v < t.numCarbons + 2 - 1) := by omega
            have heq' : v ≠ t.numCarbons + 2 - 1 := by omega
            simp [h1, h2, h3, hnp, hz, show t.numCarbons + 1 ≤ v by omega])
  · have hsub_ne : len - 2 ≠ 0 := by omega
    cases atBeta <;> simp only [Bool.false_eq_true, ↓reduceIte, hsub_ne, hlen2]
    all_goals (
      by_cases h1 : v < t.numCarbons
      · have hlt2 : v < t.numCarbons + 1 + 1 := by omega
        have hne0 : v ≠ t.numCarbons := by omega
        have hne1 : v ≠ t.numCarbons + 1 := by omega
        simp [h1, hlt2, hne0, hne1]
      · by_cases h2 : v = t.numCarbons
        · subst h2
          have hlt2 : t.numCarbons < t.numCarbons + 1 + 1 := by omega
          simp [hlt2]
        · by_cases h3 : v = t.numCarbons + 1
          · subst h3
            have hlt2 : t.numCarbons + 1 < t.numCarbons + 1 + 1 := by omega
            simp [hlt2, h1]
          · have hge : ¬ (v < t.numCarbons + 1 + 1) := by omega
            simp [h1, h2, h3, hge]
            have hadd : t.numCarbons + 1 + (len - 2) = t.numCarbons + len - 1 := by omega
            rw [hadd])

theorem attachMonomerAt_validValence {t : CarbonTree} {site len : Nat} (atBeta : Bool)
    (hwf : t.wellFormed = true) (hval : t.ValidValence)
    (hsite : site < t.numCarbons) (hdeg : t.deg site ≤ 2) (hlen : 2 ≤ len) :
    (attachMonomerAt t site len atBeta).ValidValence := by
  intro v _
  rw [attachMonomerAt_deg t atBeta hwf hsite hlen]
  by_cases h1 : v < t.numCarbons
  · have hv := hval v h1
    by_cases hs : v = site
    · subst hs; simp [h1]; omega
    · simp [h1, hs, hv]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : v = t.numCarbons
    · simp only [h2, ↓reduceIte]
      cases atBeta <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · omega
      · by_cases hl : len = 2 <;> simp [hl]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : v = t.numCarbons + 1
      · simp only [h3, ↓reduceIte]
        cases atBeta <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · by_cases hl : len = 2 <;> simp [hl]
        · omega
      · simp only [h3, ↓reduceIte]
        by_cases h4 : v < t.numCarbons + len - 1
        · simp [h4]
        · simp only [h4, ↓reduceIte]
          by_cases h5 : v = t.numCarbons + len - 1 <;> simp [h5]

theorem mergeAux_numCarbons (t0 : CarbonTree) (shift attachAt : Nat) (frag : CarbonTree) :
    (mergeAux t0 shift attachAt frag).numCarbons = t0.numCarbons + frag.numCarbons := by
  induction frag with
  | base => simp [mergeAux, CarbonTree.numCarbons]
  | attach sub p ih => simp [mergeAux, CarbonTree.numCarbons, ih]; omega

theorem mergeAux_wellFormed (t0 : CarbonTree) (attachAt : Nat) (frag : CarbonTree)
    (hb : t0.wellFormed = true) (hatt : attachAt < t0.numCarbons)
    (hf : frag.wellFormed = true) :
    (mergeAux t0 t0.numCarbons attachAt frag).wellFormed = true := by
  induction frag with
  | base => exact (wellFormed_attach_iff t0 attachAt).mpr ⟨hb, hatt⟩
  | attach sub p ih =>
    have ⟨hf', hp⟩ := (wellFormed_attach_iff sub p).mp hf
    apply (wellFormed_attach_iff _ _).mpr
    refine ⟨ih hf', ?_⟩
    rw [mergeAux_numCarbons]
    omega

theorem degOfEdges_mergeAux (t0 : CarbonTree) (attachAt : Nat) (frag : CarbonTree) (v : Nat)
    (hf : frag.wellFormed = true) :
    (mergeAux t0 t0.numCarbons attachAt frag).deg v =
      t0.deg v +
      (if v = attachAt then 1 else 0) +
      (if v = t0.numCarbons then 1 else 0) +
      (if t0.numCarbons ≤ v then frag.deg (v - t0.numCarbons) else 0) := by
  induction frag with
  | base =>
    simp only [mergeAux, CarbonTree.deg, CarbonTree.edges, degOfEdges, incCount]
    by_cases h1 : v = t0.numCarbons <;> by_cases h2 : v = attachAt
    · subst h1 h2; simp; omega
    · subst h1; simp [Ne.symm h2, h2]; omega
    · subst h2; simp [Ne.symm h1, h1]; omega
    · simp [Ne.symm h1, Ne.symm h2, h1, h2]
  | attach sub p ih =>
    have ⟨hf', _⟩ := (wellFormed_attach_iff sub p).mp hf
    have ih' := ih hf'
    have hnc : (mergeAux t0 t0.numCarbons attachAt sub).numCarbons =
        t0.numCarbons + sub.numCarbons := mergeAux_numCarbons t0 t0.numCarbons attachAt sub
    simp only [mergeAux, CarbonTree.deg, CarbonTree.edges, degOfEdges, incCount, hnc] at ih' ⊢
    rw [ih']
    by_cases hge : t0.numCarbons ≤ v
    · have h1 : (t0.numCarbons + sub.numCarbons == v) = (sub.numCarbons == v - t0.numCarbons) := by
        apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq]; omega
      have h2 : (p + t0.numCarbons == v) = (p == v - t0.numCarbons) := by
        apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq]; omega
      simp [hge, h1, h2]; omega
    · have h1 : t0.numCarbons + sub.numCarbons ≠ v := by omega
      have h2 : p + t0.numCarbons ≠ v := by omega
      simp [hge, h1, h2]

theorem coupleAt_deg (t0 frag : CarbonTree) (site v : Nat)
    (hb : t0.wellFormed = true) (hsite : site < t0.numCarbons)
    (hf : frag.wellFormed = true) :
    (coupleAt t0 site frag).deg v =
      if v < t0.numCarbons then
        if v = site then t0.deg v + 1 else t0.deg v
      else if v = t0.numCarbons then frag.deg 0 + 1
      else frag.deg (v - t0.numCarbons) := by
  simp only [coupleAt]
  rw [degOfEdges_mergeAux t0 site frag v hf]
  by_cases h1 : v < t0.numCarbons
  · have hge : ¬ (t0.numCarbons ≤ v) := by omega
    have hne : v ≠ t0.numCarbons := by omega
    by_cases hvs : v = site
    · subst hvs; simp [h1, hge, hne]
    · simp [h1, hge, hne, hvs]
  · have hge : t0.numCarbons ≤ v := by omega
    have hdeg_zero : t0.deg v = 0 := deg_eq_zero_of_ge hb hge
    have hnes : v ≠ site := by omega
    by_cases h2 : v = t0.numCarbons
    · subst h2; simp [h1, hdeg_zero, hnes]; omega
    · simp [h1, hge, hdeg_zero, hnes, h2]

theorem linearChain_wellFormed (L : Nat) : (linearChain L).wellFormed = true := by
  cases L with
  | zero => rfl
  | succ k => exact attachChain_wellFormed k rfl (by simp [CarbonTree.numCarbons])

theorem linearChain_numCarbons {L : Nat} (hL : 1 ≤ L) :
    (linearChain L).numCarbons = L := by
  cases L with
  | zero => omega
  | succ k => simp [linearChain, attachChain_numCarbons, CarbonTree.numCarbons]; omega

theorem linearChain_deg {L v : Nat} (hL : 2 ≤ L) :
    (linearChain L).deg v =
      if v = 0 then 1
      else if v < L - 1 then 2
      else if v = L - 1 then 1
      else 0 := by
  cases L with
  | zero => omega
  | succ k =>
    simp only [linearChain]
    rw [attachChain_deg .base 0 k v rfl (by simp [CarbonTree.numCarbons])]
    have hk : k ≠ 0 := by omega
    simp only [CarbonTree.numCarbons, hk, ↓reduceIte]
    by_cases h0 : v = 0
    · subst h0; simp [CarbonTree.deg, CarbonTree.edges, degOfEdges]
    · have hge1 : ¬ (v < 1) := by omega
      simp [h0, hge1]

theorem linearChain_validValence {L : Nat} (hL : 2 ≤ L) : (linearChain L).ValidValence := by
  intro v _
  rw [linearChain_deg hL]
  split <;> try omega
  split <;> try omega
  split <;> omega

theorem linearChain_no_quat {L : Nat} (hL : 2 ≤ L) :
    countVerts (fun v => (linearChain L).deg v == 4) (linearChain L).numCarbons = 0 := by
  have haux : ∀ m, countVerts (fun v => (linearChain L).deg v == 4) m = 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [countVerts, sumRange, beq_iff_eq] at ih ⊢
      have hd := linearChain_deg (L := L) (v := m) hL
      have hne : (linearChain L).deg m ≠ 4 := by
        rw [hd]
        split <;> try omega
        split <;> try omega
        split <;> omega
      simp [ih, hne]
  exact haux _

theorem stepOligo_invariants {s s' : OligoState} {op : OligoStep}
    (hwf : s.tree.wellFormed = true)
    (hval : s.tree.ValidValence)
    (hsite : s.metalSite < s.tree.numCarbons)
    (hmono : 1 ≤ s.monomers)
    (hstep : stepOligo s op = some s') :
    s'.tree.wellFormed = true ∧
    s'.tree.ValidValence ∧
    s'.metalSite < s'.tree.numCarbons ∧
    1 ≤ s'.monomers := by
  simp only [stepOligo] at hstep
  split at hstep
  · contradiction
  cases op with
  | hydrogenate =>
    simp at hstep
    subst hstep
    exact ⟨hwf, hval, hsite, hmono⟩
  | insert12 len =>
    dsimp only at hstep
    split at hstep <;> try contradiction
    rename_i hlen
    split at hstep <;> try contradiction
    rename_i hdeg
    split at hstep <;> try contradiction
    simp at hstep
    subst hstep
    refine ⟨attachMonomerAt_wellFormed hwf hsite,
            attachMonomerAt_validValence true hwf hval hsite (by omega) (by omega),
            ?_, by dsimp only; omega⟩
    dsimp only
    rw [attachMonomerAt_numCarbons s.tree s.metalSite len true (by omega)]
    omega
  | insert21 len =>
    dsimp only at hstep
    split at hstep <;> try contradiction
    rename_i hlen
    split at hstep <;> try contradiction
    split at hstep <;> try contradiction
    rename_i hdeg
    simp at hstep
    subst hstep
    refine ⟨attachMonomerAt_wellFormed hwf hsite,
            attachMonomerAt_validValence false hwf hval hsite (by omega) (by omega),
            ?_, by dsimp only; omega⟩
    dsimp only
    rw [attachMonomerAt_numCarbons s.tree s.metalSite len false (by omega)]
    omega
  | chainWalk newSite =>
    dsimp only at hstep
    split at hstep <;> try contradiction
    split at hstep <;> try contradiction
    rename_i hns
    split at hstep <;> try contradiction
    simp at hstep
    subst hstep
    exact ⟨hwf, hval, by dsimp only; omega, hmono⟩
  | vinylideneCouple frag fragMonomers =>
    dsimp only at hstep
    cases hreg : s.regime <;> simp [hreg] at hstep
    obtain ⟨hfm, ⟨hfwf, hfval_b⟩, hfdeg0, _, ⟨_, hsd3⟩, hEq⟩ := hstep
    subst hEq
    have hfval : frag.ValidValence := checkValence_sound hfval_b
    have hmwf : (coupleAt s.tree s.metalSite frag).wellFormed = true :=
      mergeAux_wellFormed s.tree s.metalSite frag hwf hsite hfwf
    have hfd0 : frag.deg 0 ≤ 3 := hfdeg0
    refine ⟨hmwf, ?_, ?_, by dsimp only; omega⟩
    · intro v _
      rw [coupleAt, degOfEdges_mergeAux s.tree s.metalSite frag v hfwf]
      by_cases h1 : v < s.tree.numCarbons
      · have hv := hval v h1
        have hge : ¬ (s.tree.numCarbons ≤ v) := by omega
        have hne : v ≠ s.tree.numCarbons := by omega
        by_cases hs : v = s.metalSite
        · subst hs; simp [hge, hne]; omega
        · simp [hge, hne, hs]; exact hv
      · have hge : s.tree.numCarbons ≤ v := by omega
        have hz := deg_eq_zero_of_ge hwf hge
        have hnes : v ≠ s.metalSite := by omega
        by_cases h2 : v = s.tree.numCarbons
        · subst h2; simp [hz, hnes]; omega
        · simp [hge, hz, hnes, h2]
          by_cases hlt : v - s.tree.numCarbons < frag.numCarbons
          · exact hfval (v - s.tree.numCarbons) hlt
          · have : frag.deg (v - s.tree.numCarbons) = 0 := deg_eq_zero_of_ge hfwf (by omega)
            omega
    · simp only [coupleAt, mergeAux_numCarbons]
      have := numCarbons_pos frag
      omega

theorem runOligo_validValence {s s' : OligoState} {steps : List OligoStep}
    (hwf : s.tree.wellFormed = true)
    (hval : s.tree.ValidValence)
    (hsite : s.metalSite < s.tree.numCarbons)
    (hmono : 1 ≤ s.monomers)
    (hrun : runOligo s steps = some s') :
    s'.tree.wellFormed = true ∧ s'.tree.ValidValence ∧
    s'.metalSite < s'.tree.numCarbons ∧ 1 ≤ s'.monomers := by
  induction steps generalizing s with
  | nil =>
    simp [runOligo] at hrun
    subst hrun
    exact ⟨hwf, hval, hsite, hmono⟩
  | cons op rest ih =>
    simp [runOligo] at hrun
    cases hst : stepOligo s op with
    | none => simp [hst] at hrun
    | some s1 =>
      simp [hst] at hrun
      have ⟨h1, h2, h3, h4⟩ := stepOligo_invariants hwf hval hsite hmono hst
      exact ih h1 h2 h3 h4 hrun

theorem runOligo_homooligomer_stoichiometry {reg : Regime} {mode : InitMode}
    {L : Nat} {steps : List OligoStep} {s0 s' : OligoState}
    (hinit : initOligo reg mode L = some s0)
    (hrun : runOligo s0 steps = some s') :
    s'.tree.numHydrogens = 2 * s'.tree.numCarbons + 2 := by
  simp only [initOligo] at hinit
  by_cases hL : L < 2
  · simp [hL] at hinit
  have hL2 : 2 ≤ L := by omega
  simp [hL] at hinit
  have hwf0 : s0.tree.wellFormed = true := by
    cases reg <;> cases mode <;> simp at hinit <;> subst hinit <;> exact linearChain_wellFormed L
  have hval0 : s0.tree.ValidValence := by
    cases reg <;> cases mode <;> simp at hinit <;> subst hinit <;> exact linearChain_validValence hL2
  have hsite0 : s0.metalSite < s0.tree.numCarbons := by
    cases reg <;> cases mode <;> simp at hinit <;> subst hinit <;>
      dsimp only <;> rw [linearChain_numCarbons (by omega)] <;> omega
  have hmono0 : 1 ≤ s0.monomers := by
    cases reg <;> cases mode <;> simp at hinit <;> subst hinit <;> dsimp only <;> omega
  have ⟨hwf', hval', _, _⟩ := runOligo_validValence hwf0 hval0 hsite0 hmono0 hrun
  exact alkane_stoichiometry hwf' hval'

end VeriChemCatalysis
