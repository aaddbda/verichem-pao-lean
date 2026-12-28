import Core
import Polytope
import Catalysis

namespace VeriChemSubPolytopes

open VeriChemCore
open VeriChemPolytope
open VeriChemCatalysis

/-- Same skeleton state with its regime tag updated. -/
def withRegime (s : OligoState) (r : Regime) : OligoState :=
  { s with regime := r }

theorem stepOligo_12_to_cw {s s' : OligoState} {op : OligoStep}
    (hreg : s.regime = .metallocene12) (hstep : stepOligo s op = some s') :
    stepOligo (withRegime s .chainWalking) op = some (withRegime s' .chainWalking) := by
  simp only [stepOligo, withRegime, hreg] at hstep ⊢
  by_cases hc : s.closed = true
  · simp [hc] at hstep
  simp [hc] at hstep ⊢
  cases op with
  | hydrogenate =>
    simp only [Option.some.injEq] at hstep
    subst hstep; rfl
  | insert12 len =>
    dsimp only at hstep ⊢
    split at hstep <;> try contradiction
    rename_i hlen
    split at hstep <;> try contradiction
    rename_i hdeg
    split at hstep <;> try contradiction
    simp only [Option.some.injEq] at hstep
    subst hstep
    simp [hlen, hdeg]
  | insert21 _ => simp at hstep
  | chainWalk _ => simp at hstep
  | vinylideneCouple _ _ => simp at hstep

theorem stepOligo_cw_to_quat {s s' : OligoState} {op : OligoStep}
    (hreg : s.regime = .chainWalking) (hstep : stepOligo s op = some s') :
    stepOligo (withRegime s .quaternaryCoupling) op = some (withRegime s' .quaternaryCoupling) := by
  simp only [stepOligo, withRegime, hreg] at hstep ⊢
  by_cases hc : s.closed = true
  · simp [hc] at hstep
  simp [hc] at hstep ⊢
  cases op with
  | hydrogenate =>
    simp only [Option.some.injEq] at hstep
    subst hstep; rfl
  | insert12 len =>
    dsimp only at hstep ⊢
    split at hstep <;> try contradiction
    rename_i hlen
    split at hstep <;> try contradiction
    rename_i hdeg
    simp only [Option.some.injEq] at hstep
    subst hstep
    simp [hlen, hdeg]
  | insert21 len =>
    dsimp only at hstep ⊢
    split at hstep <;> try contradiction
    rename_i hlen
    split at hstep <;> try contradiction
    rename_i hdeg
    simp only [Option.some.injEq] at hstep
    subst hstep
    simp [hlen, hdeg]
  | chainWalk ns =>
    dsimp only at hstep ⊢
    split at hstep <;> try contradiction
    rename_i hns
    split at hstep <;> try contradiction
    rename_i hdeg
    simp only [Option.some.injEq] at hstep
    subst hstep
    simp [hns, hdeg]
  | vinylideneCouple _ _ => simp at hstep

theorem stepOligo_preserves_regime {s s' : OligoState} {op : OligoStep}
    (hstep : stepOligo s op = some s') : s'.regime = s.regime := by
  simp only [stepOligo] at hstep
  split at hstep <;> try contradiction
  cases op with
  | hydrogenate => simp only [Option.some.injEq] at hstep; subst hstep; rfl
  | insert12 _ =>
    dsimp only at hstep
    split at hstep <;> try contradiction
    split at hstep <;> try contradiction
    split at hstep <;> try contradiction
    simp only [Option.some.injEq] at hstep; subst hstep; rfl
  | insert21 _ =>
    dsimp only at hstep
    split at hstep <;> try contradiction
    split at hstep <;> try contradiction
    split at hstep <;> try contradiction
    simp only [Option.some.injEq] at hstep; subst hstep; rfl
  | chainWalk _ =>
    dsimp only at hstep
    split at hstep <;> try contradiction
    split at hstep <;> try contradiction
    split at hstep <;> try contradiction
    simp only [Option.some.injEq] at hstep; subst hstep; rfl
  | vinylideneCouple _ _ =>
    dsimp only at hstep
    cases hreg : s.regime <;> simp [hreg] at hstep
    obtain ⟨_, _, _, _, _, hEq⟩ := hstep
    subst hEq; rfl

theorem metallocene12_subset_chainWalking {s s' : OligoState} {steps : List OligoStep}
    (hreg : s.regime = .metallocene12) (hrun : runOligo s steps = some s') :
    runOligo (withRegime s .chainWalking) steps = some (withRegime s' .chainWalking) ∧
    s'.regime = .metallocene12 := by
  induction steps generalizing s with
  | nil =>
    simp [runOligo] at hrun; subst hrun; exact ⟨rfl, hreg⟩
  | cons op rest ih =>
    simp [runOligo] at hrun ⊢
    cases hst : stepOligo s op with
    | none => simp [hst] at hrun
    | some s1 =>
      simp [hst] at hrun
      have hreg1 := (stepOligo_preserves_regime hst).trans hreg
      rw [stepOligo_12_to_cw hreg hst]
      exact ih hreg1 hrun

theorem chainWalking_subset_quaternaryCoupling {s s' : OligoState} {steps : List OligoStep}
    (hreg : s.regime = .chainWalking) (hrun : runOligo s steps = some s') :
    runOligo (withRegime s .quaternaryCoupling) steps = some (withRegime s' .quaternaryCoupling) ∧
    s'.regime = .chainWalking := by
  induction steps generalizing s with
  | nil =>
    simp [runOligo] at hrun; subst hrun; exact ⟨rfl, hreg⟩
  | cons op rest ih =>
    simp [runOligo] at hrun ⊢
    cases hst : stepOligo s op with
    | none => simp [hst] at hrun
    | some s1 =>
      simp [hst] at hrun
      have hreg1 := (stepOligo_preserves_regime hst).trans hreg
      rw [stepOligo_cw_to_quat hreg hst]
      exact ih hreg1 hrun

-- ---------------------------------------------------------------------------
-- Reusable counting helpers
-- ---------------------------------------------------------------------------

theorem countVerts_eq_zero_of_all_false (p : Nat → Bool) (m : Nat)
    (h : ∀ v, v < m → p v = false) : countVerts p m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change countVerts p m + (if p m then 1 else 0) = 0
    rw [ih (fun v hv => h v (by omega)), h m (by omega)]; simp

theorem countVerts_congr (p q : Nat → Bool) (m : Nat)
    (h : ∀ v, v < m → p v = q v) : countVerts p m = countVerts q m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change countVerts p m + (if p m then 1 else 0) = countVerts q m + (if q m then 1 else 0)
    rw [ih (fun v hv => h v (by omega)), h m (by omega)]

theorem countVerts_const_true (m : Nat) (p : Nat → Bool) (h : ∀ v, v < m → p v = true) :
    countVerts p m = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change countVerts p m + (if p m then 1 else 0) = m + 1
    rw [ih (fun v hv => h v (by omega)), h m (by omega)]; simp

theorem countVerts_add_split (p : Nat → Bool) (a b : Nat) :
    countVerts p (a + b) = countVerts p a + countVerts (fun v => p (a + v)) b := by
  induction b with
  | zero => simp [countVerts, sumRange]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1]
    change countVerts p (a + b) + (if p (a + b) then 1 else 0) =
      countVerts p a + (countVerts (fun v => p (a + v)) b + (if p (a + b) then 1 else 0))
    rw [ih]; omega

theorem countVerts_update_le_add_one (p q : Nat → Bool) (m k : Nat)
    (h : ∀ v, v < m → v ≠ k → p v = q v) :
    countVerts p m ≤ countVerts q m + 1 := by
  induction m with
  | zero => simp [countVerts, sumRange]
  | succ m ih =>
    change countVerts p m + (if p m then 1 else 0) ≤
      countVerts q m + (if q m then 1 else 0) + 1
    by_cases hmk : m = k
    · subst hmk
      have heq := countVerts_congr p q m (fun v hv => h v (by omega) (by omega))
      rw [heq]; cases p m <;> cases q m <;> simp <;> omega
    · have ihm := ih (fun v hv hne => h v (by omega) hne)
      rw [h m (by omega) hmk]; omega

theorem countVerts_update_add_one (p q : Nat → Bool) (m k : Nat)
    (hk : k < m) (hp : p k = true) (hq : q k = false)
    (h : ∀ v, v < m → v ≠ k → p v = q v) :
    countVerts p m = countVerts q m + 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    change countVerts p m + (if p m then 1 else 0) =
      countVerts q m + (if q m then 1 else 0) + 1
    by_cases hmk : m = k
    · subst hmk
      rw [countVerts_congr p q m (fun v hv => h v (by omega) (by omega)), hp, hq]
      simp
    · rw [ih (by omega) (fun v hv hne => h v (by omega) hne), h m (by omega) hmk]
      cases q m <;> simp

theorem countEdgeClass_eq_zero_of_all_false (d : Nat → Nat) (i j : Nat) (es : List (Nat × Nat))
    (h : ∀ e ∈ es, isEdgeClass (d e.1) (d e.2) i j = false) :
    countEdgeClass d i j es = 0 := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    simp [countEdgeClass, h e (by simp), ih (fun e' hm => h e' (by simp [hm]))]

theorem countEdgeClass_congr (d1 d2 : Nat → Nat) (i j : Nat) (es : List (Nat × Nat))
    (h : ∀ e ∈ es, isEdgeClass (d1 e.1) (d1 e.2) i j = isEdgeClass (d2 e.1) (d2 e.2) i j) :
    countEdgeClass d1 i j es = countEdgeClass d2 i j es := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    simp [countEdgeClass, h e (by simp), ih (fun e' hm => h e' (by simp [hm]))]

theorem countEdgeClass_zero_imp (d : Nat → Nat) (i j : Nat) (es : List (Nat × Nat))
    (hz : countEdgeClass d i j es = 0) :
    ∀ e ∈ es, isEdgeClass (d e.1) (d e.2) i j = false := by
  induction es with
  | nil => intro e hm; simp at hm
  | cons hd rest ih =>
    simp only [countEdgeClass] at hz
    have hhd : isEdgeClass (d hd.1) (d hd.2) i j = false := by
      cases h : isEdgeClass (d hd.1) (d hd.2) i j
      · rfl
      · simp [h] at hz
    have hrest : countEdgeClass d i j rest = 0 := by simp [hhd] at hz; exact hz
    intro e hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm'
    · exact hhd
    · exact ih hrest e hm'

theorem linearChain_deg_le_two {L v : Nat} (hL : 2 ≤ L) : (linearChain L).deg v ≤ 2 := by
  rw [linearChain_deg hL]
  by_cases h0 : v = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : v < L - 1
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : v = L - 1 <;> simp [h2]

theorem attachChain_edges_mem (t0 : CarbonTree) (prev k : Nat) (e : Nat × Nat)
    (he : e ∈ (attachChain t0 prev k).edges) :
    e ∈ t0.edges ∨ (e.1 = t0.numCarbons ∧ e.2 = prev) ∨
      (t0.numCarbons < e.1 ∧ t0.numCarbons ≤ e.2 ∧ e.2 < e.1) := by
  induction k generalizing t0 prev with
  | zero => exact Or.inl he
  | succ k ih =>
    simp only [attachChain] at he
    rcases ih (.attach t0 prev) t0.numCarbons he with hm | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · simp only [CarbonTree.edges, List.mem_cons] at hm
      rcases hm with rfl | hm'
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl hm'
    · simp only [CarbonTree.numCarbons] at h1 h2
      exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
    · simp only [CarbonTree.numCarbons] at h1 h2
      exact Or.inr (Or.inr ⟨by omega, by omega, h3⟩)

theorem attachChain_edges_sub (t0 : CarbonTree) (prev k : Nat) (e : Nat × Nat)
    (he : e ∈ t0.edges) : e ∈ (attachChain t0 prev k).edges := by
  induction k generalizing t0 prev with
  | zero => exact he
  | succ k ih => exact ih (.attach t0 prev) t0.numCarbons (by simp [CarbonTree.edges, he])

theorem carbonTree_edges_nodup {t : CarbonTree} (hwf : t.wellFormed = true) : t.edges.Nodup := by
  induction t with
  | base => simp [CarbonTree.edges]
  | attach sub p ih =>
    have ⟨hw', _⟩ := (wellFormed_attach_iff sub p).mp hwf
    simp only [CarbonTree.edges, List.nodup_cons]
    refine ⟨?_, ih hw'⟩
    intro hm
    have ⟨_, hlt⟩ := wellFormed_edges_lt hw' (sub.numCarbons, p) hm
    omega

-- ---------------------------------------------------------------------------
-- Exact pure metallocene 1,2-homooligomer characterization
-- ---------------------------------------------------------------------------

/-- Pure metallocene 1,2-homooligomer state generator (`r ≥ 1`, monomer length `L`). -/
def pure12State (L : Nat) : Nat → OligoState
  | 0 => { tree := linearChain L, metalSite := 0, monomers := 1,
           regime := .metallocene12, closed := false }
  | 1 => { tree := linearChain L, metalSite := 0, monomers := 1,
           regime := .metallocene12, closed := false }
  | r + 2 =>
    let s := pure12State L (r + 1)
    { s with
      tree := attachMonomerAt s.tree s.metalSite L true
      metalSite := s.tree.numCarbons + 1
      monomers := s.monomers + 1 }

theorem attachMonomerAt_beta_deg (t : CarbonTree) (site L v : Nat)
    (hwf : t.wellFormed = true) (hsite : site < t.numCarbons) (hL : 4 ≤ L) :
    (attachMonomerAt t site L true).deg v =
      if v < t.numCarbons then if v = site then t.deg v + 1 else t.deg v
      else if v = t.numCarbons then 3
      else if v = t.numCarbons + 1 then 1
      else if v < t.numCarbons + L - 1 then 2
      else if v = t.numCarbons + L - 1 then 1
      else 0 := by
  rw [attachMonomerAt_deg t true hwf hsite (by omega)]
  have hne : L ≠ 2 := by omega
  simp [hne]

theorem attachMonomerAt_beta_edges_class (t : CarbonTree) (site L : Nat)
    (hwf : t.wellFormed = true) (hsite : site < t.numCarbons) (hdeg : t.deg site = 1) (hL : 4 ≤ L)
    (i j : Nat)
    (h13_ok : isEdgeClass 1 3 i j = false)
    (h23_ok : isEdgeClass 2 3 i j = false)
    (hle2_ok : ∀ a b, a ≤ 2 → b ≤ 2 → isEdgeClass a b i j = false) :
    countEdgeClass (attachMonomerAt t site L true).deg i j (attachMonomerAt t site L true).edges =
      countEdgeClass (attachMonomerAt t site L true).deg i j t.edges := by
  have hd : ∀ v, (attachMonomerAt t site L true).deg v =
      if v < t.numCarbons then if v = site then t.deg v + 1 else t.deg v
      else if v = t.numCarbons then 3
      else if v = t.numCarbons + 1 then 1
      else if v < t.numCarbons + L - 1 then 2
      else if v = t.numCarbons + L - 1 then 1
      else 0 := fun v => attachMonomerAt_beta_deg t site L v hwf hsite hL
  have hdn0 : (attachMonomerAt t site L true).deg t.numCarbons = 3 := by rw [hd]; simp
  have hdn1 : (attachMonomerAt t site L true).deg (t.numCarbons + 1) = 1 := by
    rw [hd]; simp [show ¬ (t.numCarbons + 1 < t.numCarbons) by omega]
  have hdms : (attachMonomerAt t site L true).deg site = 2 := by rw [hd]; simp [hsite, hdeg]
  have hdn2 : (attachMonomerAt t site L true).deg (t.numCarbons + 2) = 2 := by
    rw [hd]
    have h1 : ¬ (t.numCarbons + 2 < t.numCarbons) := by omega
    have h4 : t.numCarbons + 2 < t.numCarbons + L - 1 := by omega
    simp [h1, h4]
  have htle2 : ∀ v, t.numCarbons + 1 ≤ v → (attachMonomerAt t site L true).deg v ≤ 2 := by
    intro v hv; rw [hd]
    have h1 : ¬ (v < t.numCarbons) := by omega
    have h2 : v ≠ t.numCarbons := by omega
    simp only [h1, h2, ↓reduceIte]
    by_cases h3 : v = t.numCarbons + 1
    · simp [h3]
    · simp only [h3, ↓reduceIte]
      by_cases h4 : v < t.numCarbons + L - 1
      · simp [h4]
      · simp only [h4, ↓reduceIte]
        by_cases h5 : v = t.numCarbons + L - 1 <;> simp [h5]
  have hdrop : ∀ (b : CarbonTree) (p m : Nat),
      (∀ e : Nat × Nat, (e.1 = b.numCarbons ∧ e.2 = p) →
        isEdgeClass ((attachMonomerAt t site L true).deg e.1)
                    ((attachMonomerAt t site L true).deg e.2) i j = false) →
      (∀ e : Nat × Nat, b.numCarbons < e.1 → b.numCarbons ≤ e.2 → e.2 < e.1 →
        isEdgeClass ((attachMonomerAt t site L true).deg e.1)
                    ((attachMonomerAt t site L true).deg e.2) i j = false) →
      countEdgeClass (attachMonomerAt t site L true).deg i j (attachChain b p m).edges =
      countEdgeClass (attachMonomerAt t site L true).deg i j b.edges := by
    intro b p m h1 h2
    induction m generalizing b p with
    | zero => rfl
    | succ m' ih =>
      simp only [attachChain]
      have hrec := ih (.attach b p) b.numCarbons
        (fun e ⟨he1, he2⟩ => by
          simp only [CarbonTree.numCarbons] at he1
          exact h2 e (by omega) (by omega) (by omega))
        (fun e hl1 hl2 hlt => by
          simp only [CarbonTree.numCarbons] at hl1 hl2
          exact h2 e (by omega) (by omega) hlt)
      rw [hrec]
      have hhd := h1 (b.numCarbons, p) ⟨rfl, rfl⟩
      simp [CarbonTree.edges, countEdgeClass, hhd]
  change countEdgeClass _ i j
    (attachChain (.attach (.attach t site) t.numCarbons) t.numCarbons (L - 2)).edges = _
  rw [hdrop _ _ (L - 2)
    (fun e ⟨he1, he2⟩ => by
      simp only [CarbonTree.numCarbons] at he1
      rw [he1, he2, hdn2, hdn0]; exact h23_ok)
    (fun e hl1 hl2 _ => by
      simp only [CarbonTree.numCarbons] at hl1 hl2
      exact hle2_ok _ _ (htle2 e.1 (by omega)) (htle2 e.2 (by omega)))]
  have h32 : isEdgeClass 3 2 i j = false := by
    cases h : isEdgeClass 3 2 i j
    · rfl
    · simp only [isEdgeClass, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      simp only [isEdgeClass, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h23_ok
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  simp only [CarbonTree.edges, countEdgeClass, CarbonTree.numCarbons, hdn1, hdn0, hdms,
    h13_ok, h32, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]

theorem step12_m13_update (t : CarbonTree) (site L : Nat)
    (hwf : t.wellFormed = true) (hsite : site < t.numCarbons)
    (hdeg : t.deg site = 1) (hL : 4 ≤ L) :
    let t' := attachMonomerAt t site L true
    countEdgeClass t'.deg 1 3 t'.edges =
      countEdgeClass t'.deg 1 3 t.edges + 1 := by
  intro t'
  have hd : ∀ v, t'.deg v =
      if v < t.numCarbons then if v = site then t.deg v + 1 else t.deg v
      else if v = t.numCarbons then 3
      else if v = t.numCarbons + 1 then 1
      else if v < t.numCarbons + L - 1 then 2
      else if v = t.numCarbons + L - 1 then 1
      else 0 := fun v => attachMonomerAt_beta_deg t site L v hwf hsite hL
  have hdn0 : t'.deg t.numCarbons = 3 := by rw [hd]; simp
  have hdn1 : t'.deg (t.numCarbons + 1) = 1 := by
    rw [hd]; simp [show ¬ (t.numCarbons + 1 < t.numCarbons) by omega]
  have hdms : t'.deg site = 2 := by rw [hd]; simp [hsite, hdeg]
  have hdn2 : t'.deg (t.numCarbons + 2) = 2 := by
    rw [hd]
    have h1 : ¬ (t.numCarbons + 2 < t.numCarbons) := by omega
    have h4 : t.numCarbons + 2 < t.numCarbons + L - 1 := by omega
    simp [h1, h4]
  have htle2 : ∀ v, t.numCarbons + 1 ≤ v → t'.deg v ≤ 2 := by
    intro v hv; rw [hd]
    have h1 : ¬ (v < t.numCarbons) := by omega
    have h2 : v ≠ t.numCarbons := by omega
    simp only [h1, h2, ↓reduceIte]
    by_cases h3 : v = t.numCarbons + 1
    · simp [h3]
    · simp only [h3, ↓reduceIte]
      by_cases h4 : v < t.numCarbons + L - 1
      · simp [h4]
      · simp only [h4, ↓reduceIte]
        by_cases h5 : v = t.numCarbons + L - 1 <;> simp [h5]
  have hdrop : ∀ (b : CarbonTree) (p m : Nat),
      (∀ e : Nat × Nat, e.1 = b.numCarbons → e.2 = p →
        isEdgeClass (t'.deg e.1) (t'.deg e.2) 1 3 = false) →
      (∀ e : Nat × Nat, b.numCarbons < e.1 → b.numCarbons ≤ e.2 → e.2 < e.1 →
        isEdgeClass (t'.deg e.1) (t'.deg e.2) 1 3 = false) →
      countEdgeClass t'.deg 1 3 (attachChain b p m).edges =
      countEdgeClass t'.deg 1 3 b.edges := by
    intro b p m h1 h2
    induction m generalizing b p with
    | zero => rfl
    | succ m' ih =>
      simp only [attachChain]
      rw [ih (.attach b p) b.numCarbons
        (fun e he1 he2 => by simp only [CarbonTree.numCarbons] at he1; exact h2 e (by omega) (by omega) (by omega))
        (fun e hl1 hl2 hlt => by simp only [CarbonTree.numCarbons] at hl1 hl2; exact h2 e (by omega) (by omega) hlt)]
      simp [CarbonTree.edges, countEdgeClass, h1 (b.numCarbons, p) rfl rfl]
  change countEdgeClass t'.deg 1 3
    (attachChain (.attach (.attach t site) t.numCarbons) t.numCarbons (L - 2)).edges = _
  rw [hdrop _ _ (L - 2)
    (fun e he1 he2 => by
      simp only [CarbonTree.numCarbons] at he1
      rw [he1, he2, hdn2, hdn0]; decide)
    (fun e hl1 hl2 _ => by
      simp only [CarbonTree.numCarbons] at hl1 hl2
      have a1 := htle2 e.1 (by omega)
      have a2 := htle2 e.2 (by omega)
      simp [isEdgeClass]; omega)]
  have h13 : isEdgeClass 1 3 1 3 = true := by decide
  have h32 : isEdgeClass 3 2 1 3 = false := by decide
  simp only [CarbonTree.edges, countEdgeClass, CarbonTree.numCarbons, hdn1, hdn0, hdms,
    h13, h32, ↓reduceIte, Bool.false_eq_true]; omega

theorem pure12_basic (L : Nat) (hL : 4 ≤ L) (r : Nat) (hr : 1 ≤ r) :
    (pure12State L r).tree.wellFormed = true ∧
    (pure12State L r).tree.numCarbons = r * L ∧
    (pure12State L r).metalSite < (pure12State L r).tree.numCarbons ∧
    (pure12State L r).tree.deg (pure12State L r).metalSite = 1 ∧
    (pure12State L r).monomers = r ∧
    (∀ v, (pure12State L r).tree.deg v ≤ 3) ∧
    (2 ≤ r →
      (pure12State L r).tree.deg ((pure12State L r).metalSite - 1) = 3 ∧
      ((pure12State L r).metalSite, (pure12State L r).metalSite - 1) ∈ (pure12State L r).tree.edges ∧
      ∀ e ∈ (pure12State L r).tree.edges,
        (e.1 = (pure12State L r).metalSite ∨ e.2 = (pure12State L r).metalSite) →
        e = ((pure12State L r).metalSite, (pure12State L r).metalSite - 1)) := by
  induction r with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      change (linearChain L).wellFormed = true ∧ (linearChain L).numCarbons = 1 * L ∧
        0 < (linearChain L).numCarbons ∧ (linearChain L).deg 0 = 1 ∧ 1 = 1 ∧
        (∀ v, (linearChain L).deg v ≤ 3) ∧ (2 ≤ 1 → _)
      refine ⟨linearChain_wellFormed L, ?_, ?_, ?_, rfl,
              fun v => Nat.le_trans (linearChain_deg_le_two (by omega)) (by omega),
              by omega⟩
      · rw [linearChain_numCarbons (by omega), Nat.one_mul]
      · rw [linearChain_numCarbons (by omega)]; omega
      · rw [linearChain_deg (by omega)]; simp
    | succ k' =>
      obtain ⟨hwf, hnc, hms, hmd, hmono, hmax3, _⟩ := ih (by omega)
      have hnc' := attachMonomerAt_numCarbons (pure12State L (k' + 1)).tree
        (pure12State L (k' + 1)).metalSite L true (by omega)
      have hd' := fun v => attachMonomerAt_beta_deg (pure12State L (k' + 1)).tree
        (pure12State L (k' + 1)).metalSite L v hwf hms hL
      have hms_eq : (pure12State L (k' + 2)).metalSite = (pure12State L (k' + 1)).tree.numCarbons + 1 := rfl
      have htr_eq : (pure12State L (k' + 2)).tree =
        attachMonomerAt (pure12State L (k' + 1)).tree (pure12State L (k' + 1)).metalSite L true := rfl
      have hmn_eq : (pure12State L (k' + 2)).monomers = (pure12State L (k' + 1)).monomers + 1 := rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [htr_eq]; exact attachMonomerAt_wellFormed hwf hms
      · rw [htr_eq, hnc', hnc]; simp [Nat.add_mul]
      · rw [hms_eq, htr_eq, hnc']; omega
      · rw [hms_eq, htr_eq, hd']; simp [show ¬ ((pure12State L (k' + 1)).tree.numCarbons + 1 < (pure12State L (k' + 1)).tree.numCarbons) by omega]
      · rw [hmn_eq, hmono]
      · intro v; rw [htr_eq, hd']
        by_cases h1 : v < (pure12State L (k' + 1)).tree.numCarbons
        · simp only [h1, ↓reduceIte]
          by_cases hs : v = (pure12State L (k' + 1)).metalSite
          · subst hs; simp [hmd]
          · simp [hs]; exact hmax3 v
        · simp only [h1, ↓reduceIte]
          by_cases h2 : v = (pure12State L (k' + 1)).tree.numCarbons
          · simp [h2]
          · simp only [h2, ↓reduceIte]
            by_cases h3 : v = (pure12State L (k' + 1)).tree.numCarbons + 1
            · simp [h3]
            · simp only [h3, ↓reduceIte]
              by_cases h4 : v < (pure12State L (k' + 1)).tree.numCarbons + L - 1
              · simp [h4]
              · simp only [h4, ↓reduceIte]
                by_cases h5 : v = (pure12State L (k' + 1)).tree.numCarbons + L - 1 <;> simp [h5]
      · intro _
        rw [hms_eq, htr_eq]
        have hsub : (pure12State L (k' + 1)).tree.numCarbons + 1 - 1 =
            (pure12State L (k' + 1)).tree.numCarbons := by omega
        rw [hsub]
        refine ⟨by rw [hd']; simp [Nat.lt_irrefl],
                attachChain_edges_sub _ _ _ _ (by simp [CarbonTree.edges, CarbonTree.numCarbons]), ?_⟩
        intro e he hinc
        rcases attachChain_edges_mem _ _ _ e he with hm | ⟨he1, he2⟩ | ⟨hl, hpl, _⟩
        · change e ∈ ((pure12State L (k' + 1)).tree.numCarbons + 1, (pure12State L (k' + 1)).tree.numCarbons) ::
            ((pure12State L (k' + 1)).tree.numCarbons, (pure12State L (k' + 1)).metalSite) ::
            (pure12State L (k' + 1)).tree.edges at hm
          rcases List.mem_cons.mp hm with rfl | hm1
          · rfl
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · rcases hinc with h1 | h2
              · dsimp only at h1; omega
              · dsimp only at h2; omega
            · have ⟨hlt, ha⟩ := wellFormed_edges_lt hwf e hm2
              rcases hinc with h1 | h2 <;> omega
        · simp only [CarbonTree.numCarbons, ↓reduceIte] at he1 he2
          rcases hinc with h1 | h2 <;> omega
        · simp only [CarbonTree.numCarbons] at hl hpl
          rcases hinc with h1 | h2 <;> omega

theorem pure12_m33_m13_zero4 (L r : Nat) (hL : 4 ≤ L) (hr : 1 ≤ r) :
    (edgeDegVec (pure12State L r).tree).m14 = 0 ∧
    (edgeDegVec (pure12State L r).tree).m24 = 0 ∧
    (edgeDegVec (pure12State L r).tree).m34 = 0 ∧
    (edgeDegVec (pure12State L r).tree).m44 = 0 ∧
    (edgeDegVec (pure12State L r).tree).m33 = 0 ∧
    (edgeDegVec (pure12State L r).tree).m13 = (if r = 1 then 0 else 1) := by
  induction r with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hzero : ∀ i j, (3 ≤ i ∨ 3 ≤ j) →
          countEdgeClass (linearChain L).deg i j (linearChain L).edges = 0 := by
        intro i j hij
        apply countEdgeClass_eq_zero_of_all_false
        intro e _
        have h1 := linearChain_deg_le_two (L := L) (v := e.1) (by omega)
        have h2 := linearChain_deg_le_two (L := L) (v := e.2) (by omega)
        rcases hij with hi | hj <;> simp [isEdgeClass] <;> omega
      exact ⟨hzero 1 4 (Or.inr (by omega)), hzero 2 4 (Or.inr (by omega)),
             hzero 3 4 (Or.inl (by omega)), hzero 4 4 (Or.inl (by omega)),
             hzero 3 3 (Or.inl (by omega)), hzero 1 3 (Or.inr (by omega))⟩
    | succ k' =>
      obtain ⟨_, _, _, _, hm33_prev, hm13_prev⟩ := ih (by omega)
      obtain ⟨hwf, _, hms, hmd, _, hmax3, hprev_info⟩ := pure12_basic L hL (k' + 1) (by omega)
      have htr_eq : (pure12State L (k' + 2)).tree =
        attachMonomerAt (pure12State L (k' + 1)).tree (pure12State L (k' + 1)).metalSite L true := rfl
      have hmax3_new := (pure12_basic L hL (k' + 2) (by omega)).2.2.2.2.2.1
      have hd_new := fun v => attachMonomerAt_beta_deg (pure12State L (k' + 1)).tree
        (pure12State L (k' + 1)).metalSite L v hwf hms hL
      have hzero4 : ∀ i j, (i = 4 ∨ j = 4) →
          countEdgeClass (pure12State L (k' + 2)).tree.deg i j (pure12State L (k' + 2)).tree.edges = 0 := by
        intro i j hij
        apply countEdgeClass_eq_zero_of_all_false
        intro e _
        have h1 := hmax3_new e.1; have h2 := hmax3_new e.2
        rcases hij with rfl | rfl <;> simp [isEdgeClass] <;> omega
      have hm33 : (edgeDegVec (pure12State L (k' + 2)).tree).m33 = 0 := by
        change countEdgeClass _ 3 3 _ = 0
        rw [htr_eq, attachMonomerAt_beta_edges_class _ _ L hwf hms hmd hL 3 3
          (by decide) (by decide) (fun a b ha hb => by simp [isEdgeClass]; omega)]
        rw [countEdgeClass_congr _ (pure12State L (k' + 1)).tree.deg 3 3 _ (by
          intro e he
          have ⟨hlt, ha⟩ := wellFormed_edges_lt hwf e he
          have hb : e.2 < (pure12State L (k' + 1)).tree.numCarbons := by omega
          rw [hd_new e.1, hd_new e.2]; simp only [ha, hb, ↓reduceIte]
          by_cases h1 : e.1 = (pure12State L (k' + 1)).metalSite <;>
            by_cases h2 : e.2 = (pure12State L (k' + 1)).metalSite <;>
            simp [h1, h2, hmd, isEdgeClass])]
        exact hm33_prev
      have hm13 : (edgeDegVec (pure12State L (k' + 2)).tree).m13 = 1 := by
        change countEdgeClass _ 1 3 _ = 1
        rw [htr_eq, step12_m13_update _ _ L hwf hms hmd hL]
        cases k' with
        | zero =>
          have h0 : countEdgeClass (attachMonomerAt (pure12State L 1).tree
              (pure12State L 1).metalSite L true).deg 1 3 (pure12State L 1).tree.edges = 0 := by
            apply countEdgeClass_eq_zero_of_all_false
            intro e he
            have hwf1 : (pure12State L 1).tree.wellFormed = true := hwf
            have ⟨hlt, ha⟩ := wellFormed_edges_lt hwf1 e he
            have hb : e.2 < (pure12State L 1).tree.numCarbons := by omega
            have h1 := linearChain_deg_le_two (L := L) (v := e.1) (by omega)
            have h2 := linearChain_deg_le_two (L := L) (v := e.2) (by omega)
            have hd_e1 := hd_new e.1
            have hd_e2 := hd_new e.2
            change (attachMonomerAt (pure12State L 1).tree (pure12State L 1).metalSite L true).deg e.1 = _ at hd_e1
            change (attachMonomerAt (pure12State L 1).tree (pure12State L 1).metalSite L true).deg e.2 = _ at hd_e2
            rw [hd_e1, hd_e2]; simp only [ha, hb, ↓reduceIte]
            by_cases hs1 : e.1 = (pure12State L 1).metalSite <;>
              by_cases hs2 : e.2 = (pure12State L 1).metalSite <;>
              simp [hs1, hs2, isEdgeClass]
            all_goals (
              have g1 : (pure12State L 1).tree.deg e.1 ≤ 2 := h1
              have g2 : (pure12State L 1).tree.deg e.2 ≤ 2 := h2
              have gm : (pure12State L 1).tree.deg (pure12State L 1).metalSite = 1 := hmd
              omega)
          rw [h0]
        | succ k'' =>
          have hprev_eq : (k'' + 1 + 1) = (k'' + 2) := rfl
          obtain ⟨hpm_deg, hpm_mem, hpm_uniq⟩ := hprev_info (by omega)
          have hdrop : countEdgeClass (pure12State L (k'' + 2)).tree.deg 1 3
                (pure12State L (k'' + 2)).tree.edges =
              countEdgeClass (attachMonomerAt (pure12State L (k'' + 2)).tree
                (pure12State L (k'' + 2)).metalSite L true).deg 1 3
                (pure12State L (k'' + 2)).tree.edges + 1 := by
            have haux : ∀ es : List (Nat × Nat),
                (∀ e ∈ es, e.1 < (pure12State L (k'' + 2)).tree.numCarbons ∧
                           e.2 < (pure12State L (k'' + 2)).tree.numCarbons) →
                (∀ e ∈ es, (e.1 = (pure12State L (k'' + 2)).metalSite ∨
                            e.2 = (pure12State L (k'' + 2)).metalSite) →
                  e = ((pure12State L (k'' + 2)).metalSite,
                       (pure12State L (k'' + 2)).metalSite - 1)) →
                es.Nodup →
                countEdgeClass (pure12State L (k'' + 2)).tree.deg 1 3 es =
                  countEdgeClass (attachMonomerAt (pure12State L (k'' + 2)).tree
                    (pure12State L (k'' + 2)).metalSite L true).deg 1 3 es +
                  (if ((pure12State L (k'' + 2)).metalSite,
                       (pure12State L (k'' + 2)).metalSite - 1) ∈ es then 1 else 0) := by
              intro es hbd hunq hnd
              induction es with
              | nil => simp [countEdgeClass]
              | cons e rest ihr =>
                rw [List.nodup_cons] at hnd
                have ⟨ha, hb⟩ := hbd e (by simp)
                have hrec := ihr (fun x hx => hbd x (by simp [hx]))
                  (fun x hx => hunq x (by simp [hx])) hnd.2
                simp only [countEdgeClass, List.mem_cons]
                by_cases hinc : e.1 = (pure12State L (k'' + 2)).metalSite ∨
                                e.2 = (pure12State L (k'' + 2)).metalSite
                · have heq := hunq e (by simp) hinc
                  have hnot : ((pure12State L (k'' + 2)).metalSite,
                               (pure12State L (k'' + 2)).metalSite - 1) ∉ rest := by
                    rw [← heq]; exact hnd.1
                  have hlt_prev : (pure12State L (k'' + 2)).metalSite - 1 <
                      (pure12State L (k'' + 2)).tree.numCarbons := by
                    have := hbd e (by simp); rw [heq] at this; exact this.2
                  have hne_prev : (pure12State L (k'' + 2)).metalSite - 1 ≠
                      (pure12State L (k'' + 2)).metalSite := by
                    cases hms0 : (pure12State L (k'' + 2)).metalSite with
                    | zero =>
                      have hpm' : (pure12State L (k'' + 2)).tree.deg 0 = 3 := by simpa [hms0] using hpm_deg
                      have hmd' : (pure12State L (k'' + 2)).tree.deg 0 = 1 := by simpa [hms0] using hmd
                      omega
                    | succ n => omega
                  have hold_t : isEdgeClass ((pure12State L (k'' + 2)).tree.deg e.1)
                      ((pure12State L (k'' + 2)).tree.deg e.2) 1 3 = true := by
                    rw [heq, hmd, hpm_deg]; decide
                  have hnew_f : isEdgeClass
                      ((attachMonomerAt (pure12State L (k'' + 2)).tree
                        (pure12State L (k'' + 2)).metalSite L true).deg e.1)
                      ((attachMonomerAt (pure12State L (k'' + 2)).tree
                        (pure12State L (k'' + 2)).metalSite L true).deg e.2) 1 3 = false := by
                    rw [heq, hd_new, hd_new]
                    simp [hms, hlt_prev, hne_prev, hmd, hpm_deg]; decide
                  have heq' : ((pure12State L (k'' + 2)).metalSite,
                               (pure12State L (k'' + 2)).metalSite - 1) = e := heq.symm
                  rw [hold_t, hnew_f]
                  simp [hrec, heq', hnd.1]; omega
                · have hne1 : e.1 ≠ (pure12State L (k'' + 2)).metalSite := fun h => hinc (Or.inl h)
                  have hne2 : e.2 ≠ (pure12State L (k'' + 2)).metalSite := fun h => hinc (Or.inr h)
                  have hd1 : (attachMonomerAt (pure12State L (k'' + 2)).tree
                      (pure12State L (k'' + 2)).metalSite L true).deg e.1 =
                      (pure12State L (k'' + 2)).tree.deg e.1 := by rw [hd_new]; simp [ha, hne1]
                  have hd2 : (attachMonomerAt (pure12State L (k'' + 2)).tree
                      (pure12State L (k'' + 2)).metalSite L true).deg e.2 =
                      (pure12State L (k'' + 2)).tree.deg e.2 := by rw [hd_new]; simp [hb, hne2]
                  have hne' : ((pure12State L (k'' + 2)).metalSite,
                               (pure12State L (k'' + 2)).metalSite - 1) ≠ e := by
                    intro h; rw [← h] at hne1; exact hne1 rfl
                  simp only [hd1, hd2, hne', false_or]
                  rw [hrec]; omega
            have hres := haux (pure12State L (k'' + 2)).tree.edges
              (fun e he => by
                have hwf' : (pure12State L (k'' + 2)).tree.wellFormed = true := hwf
                have ⟨h1, h2⟩ := wellFormed_edges_lt hwf' e he
                exact ⟨h2, by omega⟩)
              hpm_uniq (carbonTree_edges_nodup hwf)
            simpa [hpm_mem] using hres
          have hprev1 : countEdgeClass (pure12State L (k'' + 2)).tree.deg 1 3
              (pure12State L (k'' + 2)).tree.edges = 1 := by
            simpa [edgeDegVec, hprev_eq] using hm13_prev
          have hdrop' : countEdgeClass (pure12State L (k'' + 1 + 1)).tree.deg 1 3
                (pure12State L (k'' + 1 + 1)).tree.edges =
              countEdgeClass (attachMonomerAt (pure12State L (k'' + 1 + 1)).tree
                (pure12State L (k'' + 1 + 1)).metalSite L true).deg 1 3
                (pure12State L (k'' + 1 + 1)).tree.edges + 1 := hdrop
          have hprev1' : countEdgeClass (pure12State L (k'' + 1 + 1)).tree.deg 1 3
              (pure12State L (k'' + 1 + 1)).tree.edges = 1 := hprev1
          omega
      exact ⟨hzero4 1 4 (Or.inr rfl), hzero4 2 4 (Or.inr rfl),
             hzero4 3 4 (Or.inr rfl), hzero4 4 4 (Or.inl rfl),
             hm33, by simp [hm13]⟩

theorem countVerts_deg_step12 (t : CarbonTree) (site L : Nat)
    (hwf : t.wellFormed = true) (hsite : site < t.numCarbons)
    (hdeg : t.deg site = 1) (hL : 4 ≤ L) :
    (degCounts (attachMonomerAt t site L true)).n1 = (degCounts t).n1 + 1 ∧
    (degCounts (attachMonomerAt t site L true)).n2 = (degCounts t).n2 + (L - 2) ∧
    (degCounts (attachMonomerAt t site L true)).n3 = (degCounts t).n3 + 1 ∧
    (degCounts (attachMonomerAt t site L true)).n4 = (degCounts t).n4 := by
  have hnc := attachMonomerAt_numCarbons t site L true (by omega)
  have hd := fun v => attachMonomerAt_beta_deg t site L v hwf hsite hL
  have htail : ∀ k : Nat,
      countVerts (fun v => (attachMonomerAt t site L true).deg (t.numCarbons + v) == k) L =
        match k with | 1 => 2 | 2 => L - 3 | 3 => 1 | _ => 0 := by
    intro k
    have hsplit : L = 2 + ((L - 3) + 1) := by omega
    rw [congrArg (countVerts (fun v => (attachMonomerAt t site L true).deg (t.numCarbons + v) == k)) hsplit,
        countVerts_add_split, countVerts_add_split]
    have hhead : countVerts (fun v => (attachMonomerAt t site L true).deg (t.numCarbons + v) == k) 2 =
        (if 3 == k then 1 else 0) + (if 1 == k then 1 else 0) := by
      have h0 : (attachMonomerAt t site L true).deg (t.numCarbons + 0) = 3 := by rw [hd]; simp
      have h1 : (attachMonomerAt t site L true).deg (t.numCarbons + 1) = 1 := by
        rw [hd]; simp [show ¬ (t.numCarbons + 1 < t.numCarbons) by omega]
      change (0 + (if (attachMonomerAt t site L true).deg (t.numCarbons + 0) == k then 1 else 0)) +
        (if (attachMonomerAt t site L true).deg (t.numCarbons + 1) == k then 1 else 0) = _
      rw [h0, h1]; simp
    have hmid : countVerts (fun v => (attachMonomerAt t site L true).deg (t.numCarbons + (2 + v)) == k) (L - 3) =
        if 2 == k then L - 3 else 0 := by
      have hdm : ∀ v, v < L - 3 → (attachMonomerAt t site L true).deg (t.numCarbons + (2 + v)) = 2 := by
        intro v hv; rw [hd]
        by_cases h1 : t.numCarbons + (2 + v) < t.numCarbons
        · omega
        · simp only [h1, ↓reduceIte]
          by_cases h2 : t.numCarbons + (2 + v) = t.numCarbons
          · omega
          · simp only [h2, ↓reduceIte]
            by_cases h3 : t.numCarbons + (2 + v) = t.numCarbons + 1
            · omega
            · simp only [h3, ↓reduceIte]
              by_cases h4 : t.numCarbons + (2 + v) < t.numCarbons + L - 1
              · simp [h4]
              · omega
      by_cases hk : 2 = k
      · subst hk; simp only [beq_self_eq_true, ↓reduceIte]
        apply countVerts_const_true
        intro v hv; rw [hdm v hv]; rfl
      · simp only [beq_iff_eq, hk, ↓reduceIte]
        apply countVerts_eq_zero_of_all_false
        intro v hv; rw [hdm v hv]; exact beq_false_of_ne hk
    have hlast : countVerts (fun v => (attachMonomerAt t site L true).deg (t.numCarbons + (2 + ((L - 3) + v))) == k) 1 =
        if 1 == k then 1 else 0 := by
      have hdl : (attachMonomerAt t site L true).deg (t.numCarbons + (2 + ((L - 3) + 0))) = 1 := by
        rw [hd]
        by_cases h1 : t.numCarbons + (2 + ((L - 3) + 0)) < t.numCarbons
        · omega
        · simp only [h1, ↓reduceIte]
          by_cases h2 : t.numCarbons + (2 + ((L - 3) + 0)) = t.numCarbons
          · omega
          · simp only [h2, ↓reduceIte]
            by_cases h3 : t.numCarbons + (2 + ((L - 3) + 0)) = t.numCarbons + 1
            · omega
            · simp only [h3, ↓reduceIte]
              by_cases h4 : t.numCarbons + (2 + ((L - 3) + 0)) < t.numCarbons + L - 1
              · omega
              · simp only [h4, ↓reduceIte]
                by_cases h5 : t.numCarbons + (2 + ((L - 3) + 0)) = t.numCarbons + L - 1
                · simp only [Nat.add_zero] at h5 ⊢; simp only [h5, ↓reduceIte]
                · omega
      change 0 + (if (attachMonomerAt t site L true).deg (t.numCarbons + (2 + ((L - 3) + 0))) == k then 1 else 0) = _
      rw [hdl]; simp
    rw [hhead, hmid, hlast]
    match k with
    | 0 | 1 | 2 | 3 | _ + 4 => simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h_n1 : (degCounts (attachMonomerAt t site L true)).n1 =
        countVerts (fun v => (attachMonomerAt t site L true).deg v == 1) (t.numCarbons + L) := by
      simp only [degCounts, hnc]
    rw [h_n1, countVerts_add_split, htail 1]
    have hold := countVerts_update_add_one (fun v => t.deg v == 1)
      (fun v => (attachMonomerAt t site L true).deg v == 1) t.numCarbons site hsite
      (by simp [hdeg]) (by rw [hd]; simp [hsite, hdeg])
      (fun v hv hne => by rw [hd]; simp [hv, hne])
    change countVerts (fun v => (attachMonomerAt t site L true).deg v == 1) t.numCarbons + 2 =
      countVerts (fun v => t.deg v == 1) t.numCarbons + 1
    omega
  · have h_n2 : (degCounts (attachMonomerAt t site L true)).n2 =
        countVerts (fun v => (attachMonomerAt t site L true).deg v == 2) (t.numCarbons + L) := by
      simp only [degCounts, hnc]
    rw [h_n2, countVerts_add_split, htail 2]
    have hold := countVerts_update_add_one (fun v => (attachMonomerAt t site L true).deg v == 2)
      (fun v => t.deg v == 2) t.numCarbons site hsite
      (by rw [hd]; simp [hsite, hdeg]) (by simp [hdeg])
      (fun v hv hne => by rw [hd]; simp [hv, hne])
    change countVerts (fun v => (attachMonomerAt t site L true).deg v == 2) t.numCarbons + (L - 3) =
      countVerts (fun v => t.deg v == 2) t.numCarbons + (L - 2)
    omega
  · have h_n3 : (degCounts (attachMonomerAt t site L true)).n3 =
        countVerts (fun v => (attachMonomerAt t site L true).deg v == 3) (t.numCarbons + L) := by
      simp only [degCounts, hnc]
    rw [h_n3, countVerts_add_split, htail 3]
    have hold := countVerts_congr (fun v => (attachMonomerAt t site L true).deg v == 3)
      (fun v => t.deg v == 3) t.numCarbons
      (fun v hv => by rw [hd]; by_cases hvs : v = site <;> simp [hv, hvs, hdeg, hsite])
    change countVerts (fun v => (attachMonomerAt t site L true).deg v == 3) t.numCarbons + 1 =
      countVerts (fun v => t.deg v == 3) t.numCarbons + 1
    rw [hold]
  · have h_n4 : (degCounts (attachMonomerAt t site L true)).n4 =
        countVerts (fun v => (attachMonomerAt t site L true).deg v == 4) (t.numCarbons + L) := by
      simp only [degCounts, hnc]
    rw [h_n4, countVerts_add_split, htail 4]
    have hold := countVerts_congr (fun v => (attachMonomerAt t site L true).deg v == 4)
      (fun v => t.deg v == 4) t.numCarbons
      (fun v hv => by rw [hd]; by_cases hvs : v = site <;> simp [hv, hvs, hdeg, hsite])
    change countVerts (fun v => (attachMonomerAt t site L true).deg v == 4) t.numCarbons + 0 =
      countVerts (fun v => t.deg v == 4) t.numCarbons
    rw [hold, Nat.add_zero]

theorem linearChain_degCounts (L : Nat) (hL : 4 ≤ L) :
    degCounts (linearChain L) = { n1 := 2, n2 := L - 2, n3 := 0, n4 := 0 } := by
  have hnc := linearChain_numCarbons (L := L) (by omega)
  have hcnt : ∀ c : Nat, countVerts (fun v => (linearChain L).deg v == c) L =
      match c with | 1 => 2 | 2 => L - 2 | _ => 0 := by
    intro c
    have hsplit : L = 1 + ((L - 2) + 1) := by omega
    rw [congrArg (countVerts (fun v => (linearChain L).deg v == c)) hsplit,
        countVerts_add_split, countVerts_add_split]
    have h0 : countVerts (fun v => (linearChain L).deg v == c) 1 = if 1 == c then 1 else 0 := by
      have hd0 : (linearChain L).deg 0 = 1 := by rw [linearChain_deg (by omega)]; simp
      change 0 + (if (linearChain L).deg 0 == c then 1 else 0) = _
      rw [hd0]; simp
    have hm : countVerts (fun v => (linearChain L).deg (1 + v) == c) (L - 2) =
        if 2 == c then L - 2 else 0 := by
      have hdm : ∀ v, v < L - 2 → (linearChain L).deg (1 + v) = 2 := by
        intro v hv; rw [linearChain_deg (by omega)]
        by_cases h1 : 1 + v = 0
        · omega
        · simp only [h1, ↓reduceIte]
          by_cases h2 : 1 + v < L - 1
          · simp [h2]
          · omega
      by_cases hc : 2 = c
      · subst hc; simp only [beq_self_eq_true, ↓reduceIte]
        apply countVerts_const_true
        intro v hv; rw [hdm v hv]; rfl
      · simp only [beq_iff_eq, hc, ↓reduceIte]
        apply countVerts_eq_zero_of_all_false
        intro v hv; rw [hdm v hv]; exact beq_false_of_ne hc
    have he : countVerts (fun v => (linearChain L).deg (1 + ((L - 2) + v)) == c) 1 =
        if 1 == c then 1 else 0 := by
      have hdl : (linearChain L).deg (1 + ((L - 2) + 0)) = 1 := by
        rw [linearChain_deg (by omega)]
        by_cases h1 : 1 + ((L - 2) + 0) = 0
        · omega
        · simp only [h1, ↓reduceIte]
          by_cases h2 : 1 + ((L - 2) + 0) < L - 1
          · omega
          · simp only [h2, ↓reduceIte]
            by_cases h3 : 1 + ((L - 2) + 0) = L - 1
            · simp only [h3, ↓reduceIte]
            · omega
      change 0 + (if (linearChain L).deg (1 + ((L - 2) + 0)) == c then 1 else 0) = _
      rw [hdl]; simp
    rw [h0, hm, he]
    match c with
    | 0 | 1 | 2 | _ + 3 => simp
  simp only [degCounts, hnc, hcnt]

theorem pure12_degCounts (L r : Nat) (hL : 4 ≤ L) (hr : 2 ≤ r) :
    degCounts (pure12State L r).tree =
      { n1 := r + 1, n2 := r * (L - 2), n3 := r - 1, n4 := 0 } := by
  induction r with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ k' =>
      obtain ⟨hwf, _, hms, hmd, _, _, _⟩ := pure12_basic L hL (k' + 1) (by omega)
      have hdu := countVerts_deg_step12 (pure12State L (k' + 1)).tree
        (pure12State L (k' + 1)).metalSite L hwf hms hmd hL
      have htr : (pure12State L (k' + 2)).tree =
        attachMonomerAt (pure12State L (k' + 1)).tree (pure12State L (k' + 1)).metalSite L true := rfl
      rw [htr]
      cases k' with
      | zero =>
        have hbase : degCounts (pure12State L (0 + 1)).tree = { n1 := 2, n2 := L - 2, n3 := 0, n4 := 0 } :=
          linearChain_degCounts L hL
        have hdu' :
            (degCounts (attachMonomerAt (pure12State L (0 + 1)).tree (pure12State L (0 + 1)).metalSite L true)).n1 = 3 ∧
            (degCounts (attachMonomerAt (pure12State L (0 + 1)).tree (pure12State L (0 + 1)).metalSite L true)).n2 = 2 * (L - 2) ∧
            (degCounts (attachMonomerAt (pure12State L (0 + 1)).tree (pure12State L (0 + 1)).metalSite L true)).n3 = 1 ∧
            (degCounts (attachMonomerAt (pure12State L (0 + 1)).tree (pure12State L (0 + 1)).metalSite L true)).n4 = 0 := by
          rw [hbase] at hdu; dsimp only at hdu
          exact ⟨by omega, by omega, by omega, by omega⟩
        cases hd' : degCounts (attachMonomerAt (pure12State L (0 + 1)).tree (pure12State L (0 + 1)).metalSite L true)
        rw [hd'] at hdu'; dsimp only at hdu'
        simp only [DegCounts.mk.injEq]
        exact ⟨hdu'.1, hdu'.2.1, hdu'.2.2.1, hdu'.2.2.2⟩
      | succ k'' =>
        have hprev : degCounts (pure12State L (k'' + 1 + 1)).tree =
            { n1 := k'' + 1 + 1 + 1, n2 := (k'' + 1 + 1) * (L - 2), n3 := k'' + 1 + 1 - 1, n4 := 0 } :=
          ih (by omega)
        have hdu' :
            (degCounts (attachMonomerAt (pure12State L (k'' + 1 + 1)).tree (pure12State L (k'' + 1 + 1)).metalSite L true)).n1 = k'' + 1 + 1 + 1 + 1 ∧
            (degCounts (attachMonomerAt (pure12State L (k'' + 1 + 1)).tree (pure12State L (k'' + 1 + 1)).metalSite L true)).n2 = (k'' + 1 + 1 + 1) * (L - 2) ∧
            (degCounts (attachMonomerAt (pure12State L (k'' + 1 + 1)).tree (pure12State L (k'' + 1 + 1)).metalSite L true)).n3 = k'' + 1 + 1 + 1 - 1 ∧
            (degCounts (attachMonomerAt (pure12State L (k'' + 1 + 1)).tree (pure12State L (k'' + 1 + 1)).metalSite L true)).n4 = 0 := by
          rw [hprev] at hdu; dsimp only at hdu
          refine ⟨by omega, ?_, by omega, by omega⟩
          rw [Nat.add_mul, Nat.one_mul]; omega
        cases hd' : degCounts (attachMonomerAt (pure12State L (k'' + 1 + 1)).tree (pure12State L (k'' + 1 + 1)).metalSite L true)
        rw [hd'] at hdu'; dsimp only at hdu'
        simp only [DegCounts.mk.injEq]
        exact ⟨hdu'.1, hdu'.2.1, hdu'.2.2.1, hdu'.2.2.2⟩

theorem metallocene12_exact_polytope (L r : Nat) (hL : 4 ≤ L) (hr : 2 ≤ r) :
    let t := (pure12State L r).tree
    degCounts t = { n1 := r + 1, n2 := r * (L - 2), n3 := r - 1, n4 := 0 } ∧
    edgeDegVec t = { m12 := r, m13 := 1, m14 := 0,
                     m22 := r * (L - 4) + 2, m23 := 3 * r - 4,
                     m24 := 0, m33 := 0, m34 := 0, m44 := 0 } := by
  have hd := pure12_degCounts L r hL hr
  have ⟨hwf, hnc, _, _, _, hmax3, _⟩ := pure12_basic L hL r (by omega)
  have hval : (pure12State L r).tree.ValidValence := fun v _ => by have := hmax3 v; omega
  have hn3 : 3 ≤ (pure12State L r).tree.numCarbons := by
    rw [hnc]; exact Nat.le_trans (by decide : 3 ≤ 2 * 4) (Nat.mul_le_mul hr hL)
  have ⟨hm14, hm24, hm34, hm44, hm33, hm13_if⟩ := pure12_m33_m13_zero4 L r hL (by omega)
  have hm13 : (edgeDegVec (pure12State L r).tree).m13 = 1 := by
    have hne1 : r ≠ 1 := by omega
    rw [hm13_if]; simp only [hne1, ↓reduceIte]
  have h1 := handshaking_deg1 hwf hval hn3
  have h2 := handshaking_deg2 hwf hval hn3
  have h3 := handshaking_deg3 hwf hval hn3
  rw [hd] at h1 h2 h3
  dsimp only at h1 h2 h3
  have hm12 : (edgeDegVec (pure12State L r).tree).m12 = r := by omega
  have hm23 : (edgeDegVec (pure12State L r).tree).m23 = 3 * r - 4 := by omega
  have hm22 : (edgeDegVec (pure12State L r).tree).m22 = r * (L - 4) + 2 := by
    have hsub : L - 2 = (L - 4) + 2 := by omega
    rw [hsub, Nat.mul_add] at h2
    omega
  refine ⟨hd, ?_⟩
  cases hv : edgeDegVec (pure12State L r).tree
  rw [hv] at hm12 hm13 hm14 hm22 hm23 hm24 hm33 hm34 hm44
  simp only [EdgeDegVec.mk.injEq]
  exact ⟨hm12, hm13, hm14, hm22, hm23, hm24, hm33, hm34, hm44⟩

-- ---------------------------------------------------------------------------
-- Chain-walking & quaternary-coupling bounds
-- ---------------------------------------------------------------------------

theorem stepOligo_cw_max3 {s s' : OligoState} {op : OligoStep}
    (hreg : s.regime = .chainWalking)
    (hwf : s.tree.wellFormed = true)
    (hsite : s.metalSite < s.tree.numCarbons)
    (hmax3 : ∀ v, v < s.tree.numCarbons → s.tree.deg v ≤ 3)
    (hstep : stepOligo s op = some s') :
    s'.regime = .chainWalking ∧ (∀ v, v < s'.tree.numCarbons → s'.tree.deg v ≤ 3) := by
  refine ⟨(stepOligo_preserves_regime hstep).trans hreg, ?_⟩
  simp only [stepOligo, hreg] at hstep
  split at hstep <;> try contradiction
  cases op with
  | hydrogenate => simp only [Option.some.injEq] at hstep; subst hstep; exact hmax3
  | insert12 len =>
    dsimp only at hstep
    split at hstep <;> try contradiction
    rename_i hlen
    split at hstep <;> try contradiction
    rename_i hdeg
    simp at hstep
    subst hstep; intro v _; dsimp only
    rw [attachMonomerAt_deg s.tree true hwf hsite (by omega)]
    by_cases h1 : v < s.tree.numCarbons
    · by_cases hs : v = s.metalSite
      · subst hs; simp only [h1, ↓reduceIte]; omega
      · simp only [h1, hs, ↓reduceIte]; exact hmax3 v h1
    · simp only [h1, ↓reduceIte]
      by_cases h2 : v = s.tree.numCarbons
      · simp only [h2, ↓reduceIte]; by_cases hl : len = 2 <;> simp [hl]
      · simp only [h2, ↓reduceIte]
        by_cases h3 : v = s.tree.numCarbons + 1
        · simp [h3]
        · simp only [h3, ↓reduceIte]
          by_cases h4 : v < s.tree.numCarbons + len - 1
          · simp [h4]
          · simp only [h4, ↓reduceIte]
            by_cases h5 : v = s.tree.numCarbons + len - 1 <;> simp [h5]
  | insert21 len =>
    dsimp only at hstep
    split at hstep <;> try contradiction
    rename_i hlen
    split at hstep <;> try contradiction
    split at hstep <;> try contradiction
    rename_i hdeg
    simp only [Option.some.injEq] at hstep
    subst hstep; intro v _; dsimp only
    rw [attachMonomerAt_deg s.tree false hwf hsite (by omega)]
    by_cases h1 : v < s.tree.numCarbons
    · by_cases hs : v = s.metalSite
      · subst hs; simp only [h1, ↓reduceIte]; omega
      · simp only [h1, hs, ↓reduceIte]; exact hmax3 v h1
    · simp only [h1, ↓reduceIte]
      by_cases h2 : v = s.tree.numCarbons
      · simp [h2]
      · simp only [h2, ↓reduceIte]
        by_cases h3 : v = s.tree.numCarbons + 1
        · simp only [h3, ↓reduceIte]; by_cases hl : len = 2 <;> simp [hl]
        · simp only [h3, ↓reduceIte]
          by_cases h4 : v < s.tree.numCarbons + len - 1
          · simp [h4]
          · simp only [h4, ↓reduceIte]
            by_cases h5 : v = s.tree.numCarbons + len - 1 <;> simp [h5]
  | chainWalk _ =>
    dsimp only at hstep
    split at hstep <;> try contradiction
    split at hstep <;> try contradiction
    split at hstep <;> try contradiction
    simp only [Option.some.injEq] at hstep; subst hstep; exact hmax3
  | vinylideneCouple _ _ => simp at hstep

theorem chainWalking_no_quaternary {mode : InitMode} {L : Nat}
    {steps : List OligoStep} {s0 s' : OligoState}
    (hinit : initOligo .chainWalking mode L = some s0)
    (hrun : runOligo s0 steps = some s') :
    (degCounts s'.tree).n4 = 0 ∧
    (edgeDegVec s'.tree).m14 = 0 ∧
    (edgeDegVec s'.tree).m24 = 0 ∧
    (edgeDegVec s'.tree).m34 = 0 ∧
    (edgeDegVec s'.tree).m44 = 0 := by
  simp only [initOligo] at hinit
  by_cases hL : L < 2
  · simp [hL] at hinit
  have hL2 : 2 ≤ L := by omega
  simp [hL] at hinit
  have hstart : s0.regime = .chainWalking ∧ s0.tree.wellFormed = true ∧
      s0.tree.ValidValence ∧ s0.metalSite < s0.tree.numCarbons ∧ 1 ≤ s0.monomers ∧
      (∀ v, v < s0.tree.numCarbons → s0.tree.deg v ≤ 3) := by
    cases mode <;> simp at hinit <;> subst hinit
    · refine ⟨rfl, linearChain_wellFormed L, linearChain_validValence hL2, ?_, by dsimp only; omega,
        fun v _ => Nat.le_trans (linearChain_deg_le_two hL2) (by omega)⟩
      dsimp only; rw [linearChain_numCarbons (by omega)]; omega
    · refine ⟨rfl, linearChain_wellFormed L, linearChain_validValence hL2, ?_, by dsimp only; omega,
        fun v _ => Nat.le_trans (linearChain_deg_le_two hL2) (by omega)⟩
      dsimp only; rw [linearChain_numCarbons (by omega)]; omega
  have hpres : ∀ (st : List OligoStep) (a b : OligoState),
      a.regime = .chainWalking → a.tree.wellFormed = true → a.tree.ValidValence →
      a.metalSite < a.tree.numCarbons → 1 ≤ a.monomers →
      (∀ v, v < a.tree.numCarbons → a.tree.deg v ≤ 3) →
      runOligo a st = some b →
      b.tree.wellFormed = true ∧ (∀ v, v < b.tree.numCarbons → b.tree.deg v ≤ 3) := by
    intro st; induction st with
    | nil => intro a b _ hwf _ _ _ hm h; simp [runOligo] at h; subst h; exact ⟨hwf, hm⟩
    | cons op rest ih =>
      intro a b hr hwf hval hsite hmono hm h
      simp [runOligo] at h
      cases hst : stepOligo a op with
      | none => simp [hst] at h
      | some a1 =>
        simp [hst] at h
        have ⟨hwf1, hval1, hsite1, hmono1⟩ := stepOligo_invariants hwf hval hsite hmono hst
        have ⟨hr1, hm1⟩ := stepOligo_cw_max3 hr hwf hsite hm hst
        exact ih a1 b hr1 hwf1 hval1 hsite1 hmono1 hm1 h
  have ⟨hwf', hmax3'⟩ := hpres steps s0 s' hstart.1 hstart.2.1 hstart.2.2.1
    hstart.2.2.2.1 hstart.2.2.2.2.1 hstart.2.2.2.2.2 hrun
  have hno4_v : ∀ v, s'.tree.deg v ≠ 4 := by
    intro v
    by_cases hv : v < s'.tree.numCarbons
    · have := hmax3' v hv; omega
    · have := deg_eq_zero_of_ge hwf' (by omega : s'.tree.numCarbons ≤ v); omega
  have hzero_edge : ∀ i j, (i = 4 ∨ j = 4) → countEdgeClass s'.tree.deg i j s'.tree.edges = 0 := by
    intro i j hij
    apply countEdgeClass_eq_zero_of_all_false
    intro e _
    rcases hij with rfl | rfl <;> simp [isEdgeClass, hno4_v e.1, hno4_v e.2]
  exact ⟨countVerts_eq_zero_of_all_false _ _ (fun v _ => by simp [hno4_v v]),
         hzero_edge 1 4 (Or.inr rfl),
         hzero_edge 2 4 (Or.inr rfl),
         hzero_edge 3 4 (Or.inr rfl),
         hzero_edge 4 4 (Or.inl rfl)⟩

theorem stepOligo_quat_bound {s s' : OligoState} {op : OligoStep}
    (hwf : s.tree.wellFormed = true)
    (hsite : s.metalSite < s.tree.numCarbons)
    (hmono : 1 ≤ s.monomers)
    (hinv : (s.monomers = 1 ∧ (degCounts s.tree).n4 = 0) ∨
            (2 ≤ s.monomers ∧ (degCounts s.tree).n4 ≤ s.monomers - 2))
    (hstep : stepOligo s op = some s') :
    (s'.monomers = 1 ∧ (degCounts s'.tree).n4 = 0) ∨
    (2 ≤ s'.monomers ∧ (degCounts s'.tree).n4 ≤ s'.monomers - 2) := by
  simp only [stepOligo] at hstep
  split at hstep <;> try contradiction
  cases op with
  | hydrogenate => simp only [Option.some.injEq] at hstep; subst hstep; exact hinv
  | chainWalk _ =>
    dsimp only at hstep
    split at hstep <;> try contradiction
    split at hstep <;> try contradiction
    split at hstep <;> try contradiction
    simp only [Option.some.injEq] at hstep; subst hstep; exact hinv
  | insert12 len =>
    dsimp only at hstep
    split at hstep <;> try contradiction
    rename_i hlen
    split at hstep <;> try contradiction
    rename_i hdeg
    split at hstep <;> try contradiction
    simp only [Option.some.injEq] at hstep; subst hstep; dsimp only
    have hnc := attachMonomerAt_numCarbons s.tree s.metalSite len true (by omega)
    have hsame_n4 : (degCounts (attachMonomerAt s.tree s.metalSite len true)).n4 =
        (degCounts s.tree).n4 := by
      simp only [degCounts, hnc]; rw [countVerts_add_split]
      have hnew0 : countVerts (fun v => (attachMonomerAt s.tree s.metalSite len true).deg (s.tree.numCarbons + v) == 4) len = 0 := by
        apply countVerts_eq_zero_of_all_false
        intro v _; rw [attachMonomerAt_deg s.tree true hwf hsite (by omega)]
        have h1 : ¬ (s.tree.numCarbons + v < s.tree.numCarbons) := by omega
        simp only [h1, ↓reduceIte]
        by_cases h2 : s.tree.numCarbons + v = s.tree.numCarbons
        · simp only [h2, ↓reduceIte]; by_cases hl : len = 2 <;> simp [hl]
        · simp only [h2, ↓reduceIte]
          by_cases h3 : s.tree.numCarbons + v = s.tree.numCarbons + 1
          · simp [h3]
          · simp only [h3, ↓reduceIte]
            by_cases h4 : s.tree.numCarbons + v < s.tree.numCarbons + len - 1
            · simp [h4]
            · simp only [h4, ↓reduceIte]
              by_cases h5 : s.tree.numCarbons + v = s.tree.numCarbons + len - 1 <;> simp [h5]
      rw [hnew0, Nat.add_zero]
      apply countVerts_congr; intro v hv
      rw [attachMonomerAt_deg s.tree true hwf hsite (by omega)]
      by_cases hvs : v = s.metalSite
      · subst hvs; simp only [hv, ↓reduceIte]
        apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
      · simp only [hv, hvs, ↓reduceIte]
    rw [hsame_n4]
    rcases hinv with ⟨hm1, hn4⟩ | ⟨hm2, hn4⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  | insert21 len =>
    dsimp only at hstep
    split at hstep <;> try contradiction
    rename_i hlen
    split at hstep <;> try contradiction
    split at hstep <;> try contradiction
    rename_i hdeg
    simp only [Option.some.injEq] at hstep; subst hstep; dsimp only
    have hnc := attachMonomerAt_numCarbons s.tree s.metalSite len false (by omega)
    have hsame_n4 : (degCounts (attachMonomerAt s.tree s.metalSite len false)).n4 =
        (degCounts s.tree).n4 := by
      simp only [degCounts, hnc]; rw [countVerts_add_split]
      have hnew0 : countVerts (fun v => (attachMonomerAt s.tree s.metalSite len false).deg (s.tree.numCarbons + v) == 4) len = 0 := by
        apply countVerts_eq_zero_of_all_false
        intro v _; rw [attachMonomerAt_deg s.tree false hwf hsite (by omega)]
        have h1 : ¬ (s.tree.numCarbons + v < s.tree.numCarbons) := by omega
        simp only [h1, ↓reduceIte]
        by_cases h2 : s.tree.numCarbons + v = s.tree.numCarbons
        · simp [h2]
        · simp only [h2, ↓reduceIte]
          by_cases h3 : s.tree.numCarbons + v = s.tree.numCarbons + 1
          · simp only [h3, ↓reduceIte]; by_cases hl : len = 2 <;> simp [hl]
          · simp only [h3, ↓reduceIte]
            by_cases h4 : s.tree.numCarbons + v < s.tree.numCarbons + len - 1
            · simp [h4]
            · simp only [h4, ↓reduceIte]
              by_cases h5 : s.tree.numCarbons + v = s.tree.numCarbons + len - 1 <;> simp [h5]
      rw [hnew0, Nat.add_zero]
      apply countVerts_congr; intro v hv
      rw [attachMonomerAt_deg s.tree false hwf hsite (by omega)]
      by_cases hvs : v = s.metalSite
      · subst hvs; simp only [hv, ↓reduceIte]
        apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
      · simp only [hv, hvs, ↓reduceIte]
    rw [hsame_n4]
    rcases hinv with ⟨hm1, hn4⟩ | ⟨hm2, hn4⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  | vinylideneCouple frag fm =>
    dsimp only at hstep
    cases hreg : s.regime <;> simp [hreg] at hstep
    obtain ⟨hfm, ⟨hfwf, _⟩, _, hfn4, ⟨hs1_d2, _⟩, hEq⟩ := hstep
    subst hEq; dsimp only
    have hnc : (coupleAt s.tree s.metalSite frag).numCarbons =
        s.tree.numCarbons + frag.numCarbons :=
      mergeAux_numCarbons s.tree s.tree.numCarbons s.metalSite frag
    have hsplit : (degCounts (coupleAt s.tree s.metalSite frag)).n4 =
        countVerts (fun v => (coupleAt s.tree s.metalSite frag).deg v == 4) s.tree.numCarbons +
        countVerts (fun v => (coupleAt s.tree s.metalSite frag).deg (s.tree.numCarbons + v) == 4) frag.numCarbons := by
      simp only [degCounts, hnc]; exact countVerts_add_split _ _ _
    have hleft_le :
        countVerts (fun v => (coupleAt s.tree s.metalSite frag).deg v == 4) s.tree.numCarbons ≤
        (degCounts s.tree).n4 + (if s.monomers = 1 then 0 else 1) := by
      by_cases hm1 : s.monomers = 1
      · simp only [hm1, ↓reduceIte, Nat.add_zero]
        have hsd2 : s.tree.deg s.metalSite ≤ 2 := hs1_d2 hm1
        have heq := countVerts_congr
          (fun v => (coupleAt s.tree s.metalSite frag).deg v == 4)
          (fun v => s.tree.deg v == 4) s.tree.numCarbons (fun v hv => by
            rw [coupleAt_deg s.tree frag s.metalSite v hwf hsite hfwf]
            by_cases hvs : v = s.metalSite
            · subst hvs; simp only [hv, ↓reduceIte]
              apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
            · simp only [hv, hvs, ↓reduceIte])
        rw [heq]; exact Nat.le_refl _
      · simp only [hm1, ↓reduceIte]
        exact countVerts_update_le_add_one _ _ s.tree.numCarbons s.metalSite (fun v hv hvs => by
          rw [coupleAt_deg s.tree frag s.metalSite v hwf hsite hfwf]; simp [hv, hvs])
    have hright_le :
        countVerts (fun v => (coupleAt s.tree s.metalSite frag).deg (s.tree.numCarbons + v) == 4) frag.numCarbons ≤
        countVerts (fun v => frag.deg v == 4) frag.numCarbons + 1 :=
      countVerts_update_le_add_one _ _ frag.numCarbons 0 (fun v _ hne => by
        rw [coupleAt_deg s.tree frag s.metalSite (s.tree.numCarbons + v) hwf hsite hfwf]
        have h1 : ¬ (s.tree.numCarbons + v < s.tree.numCarbons) := by omega
        have h3 : s.tree.numCarbons + v - s.tree.numCarbons = v := by omega
        simp [h1, h3, hne])
    right; refine ⟨by omega, ?_⟩; rw [hsplit]
    rcases hinv with ⟨hm1, hn4⟩ | ⟨hm2, hn4⟩
    · simp [hm1] at hleft_le; omega
    · have : s.monomers ≠ 1 := by omega
      simp [this] at hleft_le; omega

theorem quaternaryCoupling_sharp_n4_bound {mode : InitMode} {L : Nat}
    {steps : List OligoStep} {s0 s' : OligoState}
    (hinit : initOligo .quaternaryCoupling mode L = some s0)
    (hrun : runOligo s0 steps = some s')
    (hr : 2 ≤ s'.monomers) :
    (degCounts s'.tree).n4 ≤ s'.monomers - 2 := by
  simp only [initOligo] at hinit
  by_cases hL : L < 2
  · simp [hL] at hinit
  have hL2 : 2 ≤ L := by omega
  simp [hL] at hinit
  have hstart : s0.tree.wellFormed = true ∧ s0.tree.ValidValence ∧
      s0.metalSite < s0.tree.numCarbons ∧ 1 ≤ s0.monomers ∧
      ((s0.monomers = 1 ∧ (degCounts s0.tree).n4 = 0) ∨
       (2 ≤ s0.monomers ∧ (degCounts s0.tree).n4 ≤ s0.monomers - 2)) := by
    cases mode <;> simp at hinit <;> subst hinit
    · refine ⟨linearChain_wellFormed L, linearChain_validValence hL2, ?_, by dsimp only; omega,
        Or.inl ⟨rfl, linearChain_no_quat hL2⟩⟩
      dsimp only; rw [linearChain_numCarbons (by omega)]; omega
    · refine ⟨linearChain_wellFormed L, linearChain_validValence hL2, ?_, by dsimp only; omega,
        Or.inl ⟨rfl, linearChain_no_quat hL2⟩⟩
      dsimp only; rw [linearChain_numCarbons (by omega)]; omega
  have hpres : ∀ (st : List OligoStep) (a b : OligoState),
      a.tree.wellFormed = true → a.tree.ValidValence →
      a.metalSite < a.tree.numCarbons → 1 ≤ a.monomers →
      ((a.monomers = 1 ∧ (degCounts a.tree).n4 = 0) ∨
       (2 ≤ a.monomers ∧ (degCounts a.tree).n4 ≤ a.monomers - 2)) →
      runOligo a st = some b →
      (b.monomers = 1 ∧ (degCounts b.tree).n4 = 0) ∨
      (2 ≤ b.monomers ∧ (degCounts b.tree).n4 ≤ b.monomers - 2) := by
    intro st; induction st with
    | nil => intro a b _ _ _ _ hinv h; simp [runOligo] at h; subst h; exact hinv
    | cons op rest ih =>
      intro a b hwf hval hsite hmono hinv h
      simp [runOligo] at h
      cases hst : stepOligo a op with
      | none => simp [hst] at h
      | some a1 =>
        simp [hst] at h
        have ⟨hwf1, hval1, hsite1, hmono1⟩ := stepOligo_invariants hwf hval hsite hmono hst
        exact ih a1 b hwf1 hval1 hsite1 hmono1 (stepOligo_quat_bound hwf hsite hmono hinv hst) h
  rcases hpres steps s0 s' hstart.1 hstart.2.1 hstart.2.2.1 hstart.2.2.2.1 hstart.2.2.2.2 hrun with
    ⟨hm1, _⟩ | ⟨_, hbound⟩
  · omega
  · exact hbound

theorem quaternaryCoupling_edge_facets {mode : InitMode} {L : Nat}
    {steps : List OligoStep} {s0 s' : OligoState}
    (hinit : initOligo .quaternaryCoupling mode L = some s0)
    (hrun : runOligo s0 steps = some s')
    (hr : 2 ≤ s'.monomers)
    (hn3 : 3 ≤ s'.tree.numCarbons) :
    let v := edgeDegVec s'.tree
    let r := s'.monomers
    v.m14 + v.m24 + v.m34 + 2 * v.m44 ≤ 4 * (r - 2) ∧
    (3 ≤ r → v.m44 ≤ r - 3) ∧
    (s'.tree.numCarbons = r * L →
      L * (v.m14 + v.m24 + v.m34 + 2 * v.m44) + 8 * L ≤ 4 * s'.tree.numCarbons) := by
  have hwf_val : s'.tree.wellFormed = true ∧ s'.tree.ValidValence := by
    simp only [initOligo] at hinit
    by_cases hL : L < 2
    · simp [hL] at hinit
    have hL2 : 2 ≤ L := by omega
    simp [hL] at hinit
    cases mode <;> simp at hinit <;> subst hinit
    · have h := runOligo_validValence (linearChain_wellFormed L) (linearChain_validValence hL2)
        (by dsimp only; rw [linearChain_numCarbons (by omega)]; omega) (by dsimp only; omega) hrun
      exact ⟨h.1, h.2.1⟩
    · have h := runOligo_validValence (linearChain_wellFormed L) (linearChain_validValence hL2)
        (by dsimp only; rw [linearChain_numCarbons (by omega)]; omega) (by dsimp only; omega) hrun
      exact ⟨h.1, h.2.1⟩
  have hhs4 := handshaking_deg4 hwf_val.1 hwf_val.2 hn3
  have hn4 := quaternaryCoupling_sharp_n4_bound hinit hrun hr
  refine ⟨by omega, ?_, ?_⟩
  · intro hr3
    by_cases hpos : 1 ≤ (degCounts s'.tree).n4
    · have hfor := forest_subset_excess_strict hwf_val.1 (fun v => s'.tree.deg v == 4) hpos
      have heq : s'.tree.internalEdges (fun v => s'.tree.deg v == 4) = (edgeDegVec s'.tree).m44 := by
        simp only [CarbonTree.internalEdges, edgeDegVec]
        have haux : ∀ es, countSubEdges (fun v => s'.tree.deg v == 4) es =
            countEdgeClass s'.tree.deg 4 4 es := by
          intro es; induction es with
          | nil => rfl
          | cons e rest ih =>
            simp only [countSubEdges, countEdgeClass, ih]
            by_cases h1 : s'.tree.deg e.1 = 4 <;> by_cases h2 : s'.tree.deg e.2 = 4 <;>
              simp [isEdgeClass, h1, h2]
        exact haux _
      simp only [CarbonTree.cardSubset] at hfor
      rw [heq] at hfor
      simp only [degCounts] at hn4
      omega
    · have hn4_0 : (degCounts s'.tree).n4 = 0 := by omega
      omega
  · intro hhom
    have hmul : L * ((edgeDegVec s'.tree).m14 + (edgeDegVec s'.tree).m24 +
                     (edgeDegVec s'.tree).m34 + 2 * (edgeDegVec s'.tree).m44) ≤
                L * (4 * (s'.monomers - 2)) := Nat.mul_le_mul_left L (by omega)
    rw [hhom]
    have hident : L * (4 * (s'.monomers - 2)) + 8 * L = 4 * (s'.monomers * L) := by
      have hdecomp : s'.monomers = (s'.monomers - 2) + 2 := by omega
      have h1 : L * (4 * (s'.monomers - 2)) = 4 * ((s'.monomers - 2) * L) := by
        rw [← Nat.mul_assoc, Nat.mul_comm L 4, Nat.mul_assoc, Nat.mul_comm L (s'.monomers - 2)]
      calc L * (4 * (s'.monomers - 2)) + 8 * L
          = 4 * ((s'.monomers - 2) * L) + 4 * (2 * L) := by rw [h1]; omega
        _ = 4 * (((s'.monomers - 2) + 2) * L) := by rw [← Nat.mul_add, ← Nat.add_mul]
        _ = 4 * (s'.monomers * L) := by rw [← hdecomp]
    omega

end VeriChemSubPolytopes
