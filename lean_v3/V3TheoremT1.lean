import Core
import Polytope
import Catalysis
import SubPolytopes
import V3Rules

namespace VeriChemV3T1

open VeriChemCore
open VeriChemPolytope
open VeriChemCatalysis
open VeriChemSubPolytopes
open VeriChemV3Rules

-- ---------------------------------------------------------------------------
-- Section 0: Tiny self-contained list helpers (pure Std, Lean 4.36.0 safe)
-- ---------------------------------------------------------------------------

def lastNat : List Nat → Nat
  | [] => 0
  | [x] => x
  | _ :: b :: rest => lastNat (b :: rest)

theorem lastNat_le_sum {xs : List Nat} : lastNat xs ≤ xs.sum := by
  induction xs with
  | nil => simp [lastNat]
  | cons a bs ih =>
    cases bs with
    | nil => simp [lastNat]
    | cons b cs =>
      change lastNat (b :: cs) ≤ a + (b + cs.sum)
      change lastNat (b :: cs) ≤ b + cs.sum at ih
      omega

theorem lastNat_ge_four {xs : List Nat} (hne : xs ≠ []) (hge : ∀ x ∈ xs, 4 ≤ x) :
    4 ≤ lastNat xs := by
  induction xs with
  | nil => contradiction
  | cons a bs ih =>
    cases bs with
    | nil => exact hge a (List.mem_cons_self ..)
    | cons b cs =>
      exact ih (by simp) (fun x hx => hge x (List.mem_cons_of_mem a hx))

theorem lastNat_append_singleton (xs : List Nat) (x : Nat) :
    lastNat (xs ++ [x]) = x := by
  induction xs with
  | nil => rfl
  | cons a bs ih =>
    cases bs with
    | nil => rfl
    | cons b cs => exact ih

theorem list_snoc_ind {α : Type} {P : List α → Prop}
    (nil : P [])
    (snoc : ∀ xs x, P xs → P (xs ++ [x])) :
    ∀ l, P l := by
  have hrev : ∀ (r : List α), P r.reverse := by
    intro r
    induction r with
    | nil => exact nil
    | cons a rs ih =>
      rw [List.reverse_cons]
      exact snoc rs.reverse a ih
  intro l
  have := hrev l.reverse
  rwa [List.reverse_reverse] at this

-- ---------------------------------------------------------------------------
-- Section 1: Pure 1,2-insertion tree builder & exact link to ReachableV3 .M
-- ---------------------------------------------------------------------------

def pure12Build (t : CarbonTree) (site : Nat) : List Nat → CarbonTree
  | [] => t
  | L :: rest =>
    let n0 := t.numCarbons
    pure12Build (attachMonomerAt t site L true) (n0 + 1) rest

def pure12Tree : List Nat → CarbonTree
  | [] => .base
  | L0 :: rest => pure12Build (linearChain L0) 0 rest

def pure12Site : List Nat → Nat
  | [] => 0
  | [_] => 0
  | seq => seq.sum - lastNat seq + 1

theorem pure12Build_numCarbons (t : CarbonTree) (site : Nat) (rest : List Nat)
    (hge : ∀ x ∈ rest, 4 ≤ x) :
    (pure12Build t site rest).numCarbons = t.numCarbons + rest.sum := by
  induction rest generalizing t site with
  | nil => simp [pure12Build]
  | cons L rs ih =>
    have hL : 4 ≤ L := hge L (List.mem_cons_self ..)
    have hrs : ∀ x ∈ rs, 4 ≤ x := fun x hx => hge x (List.mem_cons_of_mem L hx)
    simp only [pure12Build, List.sum_cons]
    rw [ih _ _ hrs, attachMonomerAt_numCarbons t site L true (by omega)]
    omega

theorem pure12Tree_numCarbons {seq : List Nat} (hne : seq ≠ []) (hge : ∀ x ∈ seq, 4 ≤ x) :
    (pure12Tree seq).numCarbons = seq.sum := by
  cases seq with
  | nil => contradiction
  | cons L0 rest =>
    have hL0 : 4 ≤ L0 := hge L0 (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, 4 ≤ x := fun x hx => hge x (List.mem_cons_of_mem L0 hx)
    simp only [pure12Tree, List.sum_cons]
    rw [pure12Build_numCarbons _ _ rest hrest, linearChain_numCarbons (by omega)]

theorem pure12Build_wellFormed (t : CarbonTree) (site : Nat) (rest : List Nat)
    (hwf : t.wellFormed = true) (hsite : site < t.numCarbons) (hge : ∀ x ∈ rest, 4 ≤ x) :
    (pure12Build t site rest).wellFormed = true := by
  induction rest generalizing t site with
  | nil => exact hwf
  | cons L rs ih =>
    have hL : 4 ≤ L := hge L (List.mem_cons_self ..)
    have hrs : ∀ x ∈ rs, 4 ≤ x := fun x hx => hge x (List.mem_cons_of_mem L hx)
    simp only [pure12Build]
    apply ih
    · exact attachMonomerAt_wellFormed hwf hsite
    · rw [attachMonomerAt_numCarbons t site L true (by omega)]; omega
    · exact hrs

theorem pure12Tree_wellFormed {seq : List Nat} (hge : ∀ x ∈ seq, 4 ≤ x) :
    (pure12Tree seq).wellFormed = true := by
  cases seq with
  | nil => rfl
  | cons L0 rest =>
    have hL0 : 4 ≤ L0 := hge L0 (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, 4 ≤ x := fun x hx => hge x (List.mem_cons_of_mem L0 hx)
    exact pure12Build_wellFormed _ _ rest (linearChain_wellFormed L0)
      (by rw [linearChain_numCarbons (by omega)]; omega) hrest

theorem pure12Build_snoc (t : CarbonTree) (site : Nat) (xs : List Nat) (Llast : Nat)
    (hge : ∀ x ∈ xs, 4 ≤ x) :
    pure12Build t site (xs ++ [Llast]) =
      attachMonomerAt (pure12Build t site xs)
        (match xs with | [] => site | _ => t.numCarbons + xs.sum - lastNat xs + 1)
        Llast true := by
  induction xs generalizing t site with
  | nil => rfl
  | cons L rs ih =>
    have hL : 4 ≤ L := hge L (List.mem_cons_self ..)
    have hrs : ∀ x ∈ rs, 4 ≤ x := fun x hx => hge x (List.mem_cons_of_mem L hx)
    cases rs with
    | nil =>
      change attachMonomerAt (attachMonomerAt t site L true) (t.numCarbons + 1) Llast true =
        attachMonomerAt (attachMonomerAt t site L true) (t.numCarbons + (L + 0) - L + 1) Llast true
      congr 2; omega
    | cons L2 rs2 =>
      change pure12Build (attachMonomerAt t site L true) (t.numCarbons + 1)
        ((L2 :: rs2) ++ [Llast]) = _
      rw [ih (attachMonomerAt t site L true) (t.numCarbons + 1) hrs]
      have hnc := attachMonomerAt_numCarbons t site L true (by omega)
      have hle := lastNat_le_sum (xs := L2 :: rs2)
      have heq : (attachMonomerAt t site L true).numCarbons + (L2 :: rs2).sum - lastNat (L2 :: rs2) + 1 =
          t.numCarbons + (L :: L2 :: rs2).sum - lastNat (L :: L2 :: rs2) + 1 := by
        rw [hnc]; change _ = t.numCarbons + (L + (L2 :: rs2).sum) - lastNat (L2 :: rs2) + 1; omega
      exact congrArg (fun k => attachMonomerAt
        (pure12Build (attachMonomerAt t site L true) (t.numCarbons + 1) (L2 :: rs2)) k Llast true) heq

theorem pure12Tree_snoc {seq : List Nat} {Llast : Nat}
    (hne : seq ≠ []) (hge : ∀ x ∈ seq, 4 ≤ x) :
    pure12Tree (seq ++ [Llast]) =
      attachMonomerAt (pure12Tree seq) (pure12Site seq) Llast true := by
  cases seq with
  | nil => contradiction
  | cons L0 rs =>
    have hL0 : 4 ≤ L0 := hge L0 (List.mem_cons_self ..)
    have hrs : ∀ x ∈ rs, 4 ≤ x := fun x hx => hge x (List.mem_cons_of_mem L0 hx)
    cases rs with
    | nil => rfl
    | cons L1 rs1 =>
      change pure12Build (linearChain L0) 0 ((L1 :: rs1) ++ [Llast]) = _
      rw [pure12Build_snoc _ 0 (L1 :: rs1) Llast hrs]
      congr 2
      rw [linearChain_numCarbons (by omega)]
      rfl

theorem pure12Site_lt {seq : List Nat} (hne : seq ≠ []) (hge : ∀ x ∈ seq, 4 ≤ x) :
    pure12Site seq < (pure12Tree seq).numCarbons := by
  rw [pure12Tree_numCarbons hne hge]
  cases seq with
  | nil => contradiction
  | cons L0 rs =>
    have hL0 : 4 ≤ L0 := hge L0 (List.mem_cons_self ..)
    cases rs with
    | nil => simp [pure12Site]; omega
    | cons L1 rs1 =>
      have hlast_ge := lastNat_ge_four (xs := L1 :: rs1) (by simp)
        (fun x hx => hge x (List.mem_cons_of_mem L0 hx))
      have hle := lastNat_le_sum (xs := L1 :: rs1)
      change L0 + (L1 :: rs1).sum - lastNat (L1 :: rs1) + 1 < L0 + (L1 :: rs1).sum
      omega

theorem pure12Site_snoc {seq : List Nat} {Llast : Nat}
    (hne : seq ≠ []) (hge : ∀ x ∈ seq, 4 ≤ x) :
    pure12Site (seq ++ [Llast]) = (pure12Tree seq).numCarbons + 1 := by
  rw [pure12Tree_numCarbons hne hge]
  cases seq with
  | nil => contradiction
  | cons L0 rs =>
    cases rs with
    | nil => change L0 + Llast - Llast + 1 = L0 + 1; omega
    | cons L1 rs1 =>
      change (L0 :: L1 :: rs1 ++ [Llast]).sum - lastNat (L0 :: L1 :: rs1 ++ [Llast]) + 1 =
        (L0 :: L1 :: rs1).sum + 1
      rw [show L0 :: L1 :: rs1 ++ [Llast] = (L0 :: L1 :: rs1) ++ [Llast] from rfl,
          lastNat_append_singleton, List.sum_append]
      simp only [List.sum_cons, List.sum_nil]; omega

theorem pure12Site_deg1 {seq : List Nat} (hne : seq ≠ []) (hge : ∀ x ∈ seq, 4 ≤ x) :
    (pure12Tree seq).deg (pure12Site seq) = 1 := by
  cases seq with
  | nil => contradiction
  | cons L0 rs =>
    have hL0 : 4 ≤ L0 := hge L0 (List.mem_cons_self ..)
    have haux : ∀ (ys : List Nat), (∀ x ∈ ys, 4 ≤ x) →
        (pure12Tree (L0 :: ys)).deg (pure12Site (L0 :: ys)) = 1 := by
      apply list_snoc_ind
      · intro _
        change (linearChain L0).deg 0 = 1
        rw [linearChain_deg (by omega)]; simp
      · intro pref Llast _ hgp
        have hLlast : 4 ≤ Llast := hgp Llast (by simp)
        have hpref_ge : ∀ x ∈ L0 :: pref, 4 ≤ x := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hxm
          · exact hL0
          · exact hgp x (List.mem_append_left [Llast] hxm)
        have hcons : L0 :: (pref ++ [Llast]) = (L0 :: pref) ++ [Llast] := rfl
        rw [hcons, pure12Tree_snoc (by simp) hpref_ge, pure12Site_snoc (by simp) hpref_ge]
        rw [attachMonomerAt_deg _ true (pure12Tree_wellFormed hpref_ge)
              (pure12Site_lt (by simp) hpref_ge) (by omega)]
        simp [show ¬ ((pure12Tree (L0 :: pref)).numCarbons + 1 <
                        (pure12Tree (L0 :: pref)).numCarbons) by omega]
    exact haux rs (fun x hx => hge x (List.mem_cons_of_mem L0 hx))

/-- Forward simulation: running `M` from `s` always matches `pure12Build` on the inserted list. -/
theorem runV3_M_imp_pure12Build {s s' : V3State} {steps : List V3Step}
    (hreg : s.regime = .M) (hwf : s.tree.wellFormed = true)
    (hsite : s.metalSite < s.tree.numCarbons)
    (hdeg1 : s.tree.deg s.metalSite = 1)
    (hrun : runV3 s steps = some s') :
    ∃ ins,
      (∀ x ∈ ins, 4 ≤ x) ∧
      s.remainingF.Perm (ins ++ s'.remainingF) ∧
      s'.tree = pure12Build s.tree s.metalSite ins ∧
      s'.regime = .M := by
  induction steps generalizing s with
  | nil =>
    simp [runV3] at hrun; subst hrun
    exact ⟨[], by simp, List.Perm.refl _, rfl, hreg⟩
  | cons op rest ih =>
    simp only [runV3] at hrun
    cases hst : stepV3 s op with
    | none => simp [hst] at hrun
    | some s1 =>
      simp only [hst] at hrun
      unfold stepV3 at hst
      by_cases hc : s.closed = true
      · simp [hc] at hst
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at hst
      cases op with
      | hydrogenate =>
        dsimp only at hst; split at hst <;> try contradiction
        simp only [Option.some.injEq] at hst; subst hst
        have hrest_nil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons op2 _ => simp [runV3, stepV3] at hrun
        subst hrest_nil
        simp [runV3] at hrun; subst hrun
        exact ⟨[], by simp, List.Perm.refl _, rfl, hreg⟩
      | insert12 len =>
        dsimp only at hst; split at hst <;> try contradiction
        rename_i hlen
        cases hded : deductOne len s.remainingF with
        | none => simp [hded] at hst
        | some rem =>
          simp only [hded] at hst
          split at hst <;> try contradiction
          split at hst <;> try contradiction
          simp only [Option.some.injEq] at hst; subst hst
          have hwf1 : (attachMonomerAt s.tree s.metalSite len true).wellFormed = true :=
            attachMonomerAt_wellFormed hwf hsite
          have hnc1 := attachMonomerAt_numCarbons s.tree s.metalSite len true (by omega)
          have hsite1 : s.tree.numCarbons + 1 <
              (attachMonomerAt s.tree s.metalSite len true).numCarbons := by omega
          have hdeg1' : (attachMonomerAt s.tree s.metalSite len true).deg (s.tree.numCarbons + 1) = 1 := by
            rw [attachMonomerAt_deg s.tree true hwf hsite (by omega)]
            simp [show ¬ (s.tree.numCarbons + 1 < s.tree.numCarbons) by omega]
          have hclosed_eq : s.closed = false := Bool.eq_false_iff.mpr hc
          have hrun' : runV3 { s with tree := attachMonomerAt s.tree s.metalSite len true,
                                      metalSite := s.tree.numCarbons + 1,
                                      remainingF := rem,
                                      usedMonomers := s.usedMonomers + 1 } rest = some s' := by
            simpa [hclosed_eq] using hrun
          obtain ⟨ins, hins_ge, hperm, htree, hreg'⟩ :=
            ih (s := { s with tree := attachMonomerAt s.tree s.metalSite len true,
                              metalSite := s.tree.numCarbons + 1,
                              remainingF := rem,
                              usedMonomers := s.usedMonomers + 1 })
              hreg hwf1 hsite1 hdeg1' hrun'
          refine ⟨len :: ins, ?_, ?_, htree, hreg'⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · omega
            · exact hins_ge x hx'
          · exact (deductOne_perm hded).trans (List.Perm.cons len hperm)
      | insert21 _ => simp [hreg] at hst
      | chainWalk _ => simp [hreg] at hst
      | coupleDimer _ _ => simp [hreg] at hst
      | coupleTrimer _ _ _ => simp [hreg] at hst

/-- **Exact bridge between `ReachableV3 .M F G` and `pure12Tree seq`**. -/
theorem theorem_T1_link_to_M {F : List Nat} {G : CarbonTree}
    (hne : F ≠ []) (hge : ∀ x ∈ F, 4 ≤ x) :
    ReachableV3 .M F G ↔ ∃ seq, List.Perm seq F ∧ UnlabeledIso (pure12Tree seq) G := by
  constructor
  · intro ⟨mode, L0, steps, s0, s, hinit, hrun, _, hrem, hiso⟩
    have ⟨hwf0, _, hs0, _, hreg0, _, _, _, _, _⟩ := initV3_invariants hinit
    have hmode : mode = .init12 := by
      unfold initV3 at hinit; cases mode <;> simp at hinit <;> rfl
    subst hmode
    have hded : deductOne L0 F = some s0.remainingF := by
      unfold initV3 at hinit; split at hinit <;> try contradiction
      cases hd : deductOne L0 F with
      | none => simp [hd] at hinit
      | some r => simp [hd] at hinit; rw [← hinit]
    have hL0 : 4 ≤ L0 := (deductOne_all_ge hded hge).1
    have htree0 : s0.tree = linearChain L0 := by
      unfold initV3 at hinit; split at hinit <;> try contradiction
      simp [hded] at hinit; rw [← hinit]
    have hsite0 : s0.metalSite = 0 := by
      unfold initV3 at hinit; split at hinit <;> try contradiction
      simp [hded] at hinit; rw [← hinit]
    have hdeg1_0 : s0.tree.deg s0.metalSite = 1 := by
      rw [htree0, hsite0, linearChain_deg (by omega)]; simp
    obtain ⟨ins, _, hperm, htreeS, _⟩ :=
      runV3_M_imp_pure12Build hreg0 hwf0 hs0 hdeg1_0 hrun
    rw [hrem, List.append_nil] at hperm
    rw [htree0, hsite0] at htreeS
    refine ⟨L0 :: ins, (List.Perm.cons L0 hperm).symm.trans (deductOne_perm hded).symm, ?_⟩
    change UnlabeledIso (pure12Build (linearChain L0) 0 ins) G
    rwa [← htreeS]
  · intro ⟨seq, hperm, hiso⟩
    cases seq with
    | nil =>
      have hl : F.length = 0 := hperm.length_eq.symm
      exact absurd (List.eq_nil_of_length_eq_zero hl) hne
    | cons L0 ins =>
      have hL0 : 4 ≤ L0 := hge L0 (hperm.mem_iff.mp (List.mem_cons_self ..))
      have hins_ge : ∀ x ∈ ins, 4 ≤ x :=
        fun x hx => hge x (hperm.mem_iff.mp (List.mem_cons_of_mem L0 hx))
      obtain ⟨rem0, hded, hperm_rem⟩ :=
        deductOne_of_perm hperm (by simp [deductOne] : deductOne L0 (L0 :: ins) = some ins)
      have hinit : initV3 .M .init12 L0 F =
          some { tree := linearChain L0, metalSite := 0, remainingF := rem0,
                 usedMonomers := 1, regime := .M, closed := false } := by
        have hbad : (L0 < 4 || F.any (fun x => x < 4)) = false := by
          apply Bool.eq_false_iff.mpr; intro hb
          simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hb
          rcases hb with h | ⟨x, hx, hlt⟩
          · omega
          · have := hge x hx; omega
        simp [initV3, hbad, hded]
      have hdeg1_0 : (linearChain L0).deg 0 = 1 := by rw [linearChain_deg (by omega)]; simp
      have hrun_perm : ∀ (t : CarbonTree) (site : Nat) (xs ys : List Nat) (u : Nat),
          t.wellFormed = true → site < t.numCarbons → t.deg site = 1 →
          (∀ x ∈ xs, 4 ≤ x) → xs.Perm ys →
          ∃ s', runV3 { tree := t, metalSite := site, remainingF := ys,
                        usedMonomers := u, regime := .M, closed := false }
                      (xs.map V3Step.insert12) = some s' ∧
                s'.tree = pure12Build t site xs ∧ s'.remainingF = [] ∧ s'.closed = false := by
        intro t site xs ys u hwf hs hd hgx hpx
        induction xs generalizing t site ys u with
        | nil =>
          have : ys = [] := (List.Perm.nil_eq hpx).symm
          subst this; exact ⟨_, rfl, rfl, rfl, rfl⟩
        | cons L rs ih =>
          have hL : 4 ≤ L := hgx L (List.mem_cons_self ..)
          have hrs : ∀ x ∈ rs, 4 ≤ x := fun x hx => hgx x (List.mem_cons_of_mem L hx)
          obtain ⟨ys', hdy, hprs⟩ :=
            deductOne_of_perm hpx (by simp [deductOne] : deductOne L (L :: rs) = some rs)
          have hst : stepV3 { tree := t, metalSite := site, remainingF := ys,
                              usedMonomers := u, regime := .M, closed := false }
                            (.insert12 L) =
              some { tree := attachMonomerAt t site L true, metalSite := t.numCarbons + 1,
                     remainingF := ys', usedMonomers := u + 1, regime := .M, closed := false } := by
            simp [stepV3, hdy, show ¬ (L < 4) by omega, hd]
          have hwf1 : (attachMonomerAt t site L true).wellFormed = true :=
            attachMonomerAt_wellFormed hwf hs
          have hnc1 := attachMonomerAt_numCarbons t site L true (by omega)
          have hs1 : t.numCarbons + 1 < (attachMonomerAt t site L true).numCarbons := by omega
          have hd1 : (attachMonomerAt t site L true).deg (t.numCarbons + 1) = 1 := by
            rw [attachMonomerAt_deg t true hwf hs (by omega)]
            simp [show ¬ (t.numCarbons + 1 < t.numCarbons) by omega]
          obtain ⟨s', hrr, htr, hremr, hclr⟩ :=
            ih (attachMonomerAt t site L true) (t.numCarbons + 1) ys' (u + 1) hwf1 hs1 hd1 hrs hprs
          exact ⟨s', by simp [runV3, hst, hrr], htr, hremr, hclr⟩
      obtain ⟨s1, hrun1, htree1, hrem1, hcl1⟩ :=
        hrun_perm (linearChain L0) 0 ins rem0 1 (linearChain_wellFormed L0)
          (by rw [linearChain_numCarbons (by omega)]; omega) hdeg1_0 hins_ge hperm_rem
      have hrun_app : ∀ (s a b : V3State) (xs ys : List V3Step),
          runV3 s xs = some a → runV3 a ys = some b → runV3 s (xs ++ ys) = some b := by
        intro s a b xs ys h1 h2
        induction xs generalizing s with
        | nil => simp [runV3] at h1; subst h1; exact h2
        | cons op rest ih =>
          simp only [List.cons_append, runV3] at h1 ⊢
          cases hst : stepV3 s op with
          | none => simp [hst] at h1
          | some s' => simp only [hst] at h1; exact ih s' h1
      let sEnd : V3State := { s1 with closed := true }
      have hhyd : runV3 s1 [.hydrogenate] = some sEnd := by
        simp [runV3, stepV3, hcl1, hrem1, sEnd]
      refine ⟨.init12, L0, ins.map V3Step.insert12 ++ [.hydrogenate], _, sEnd,
              hinit, hrun_app _ s1 sEnd _ _ hrun1 hhyd, rfl, hrem1, ?_⟩
      change UnlabeledIso s1.tree G
      rwa [htree1]

-- ---------------------------------------------------------------------------
-- Section 2: Exact edges & Sufficiency (←) via closed-form involution
-- ---------------------------------------------------------------------------

theorem linearChain_edges_mem_iff {L : Nat} (hL : 2 ≤ L) (e : Nat × Nat) :
    e ∈ (linearChain L).edges ↔ e.1 < L ∧ e.2 + 1 = e.1 := by
  have haux : ∀ (t0 : CarbonTree) (prev k : Nat),
      (t0.edges = [] ∨ ∀ x ∈ t0.edges, x.1 < t0.numCarbons ∧ x.2 + 1 = x.1) →
      prev + 1 = t0.numCarbons →
      ∀ e', e' ∈ (attachChain t0 prev k).edges ↔
        (e' ∈ t0.edges ∨ (t0.numCarbons ≤ e'.1 ∧ e'.1 < t0.numCarbons + k ∧ e'.2 + 1 = e'.1)) := by
    intro t0 prev k
    induction k generalizing t0 prev with
    | zero => intro _ _ e'; simp [attachChain]; intro h1 h2; omega
    | succ k ih =>
      intro ht hp e'
      simp only [attachChain]
      have hp' : t0.numCarbons + 1 = (CarbonTree.attach t0 prev).numCarbons := by
        simp [CarbonTree.numCarbons]
      have ht' : (CarbonTree.attach t0 prev).edges = [] ∨
          ∀ x ∈ (CarbonTree.attach t0 prev).edges,
            x.1 < (CarbonTree.attach t0 prev).numCarbons ∧ x.2 + 1 = x.1 := by
        right; intro x hx
        simp only [CarbonTree.edges, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact ⟨by simp [CarbonTree.numCarbons], hp⟩
        · rcases ht with hnil | hall
          · rw [hnil] at hx'; simp at hx'
          · have ⟨h1, h2⟩ := hall x hx'
            exact ⟨by simp [CarbonTree.numCarbons]; omega, h2⟩
      rw [ih (.attach t0 prev) t0.numCarbons ht' hp' e']
      simp only [CarbonTree.edges, List.mem_cons, CarbonTree.numCarbons]
      constructor
      · intro h
        rcases h with (rfl | hm) | ⟨h1, h2, h3⟩
        · exact Or.inr ⟨Nat.le_refl _, by omega, hp⟩
        · exact Or.inl hm
        · exact Or.inr ⟨by omega, by omega, h3⟩
      · intro h
        rcases h with hm | ⟨h1, h2, h3⟩
        · exact Or.inl (Or.inr hm)
        · by_cases heq : e'.1 = t0.numCarbons
          · left; left; ext <;> dsimp only <;> omega
          · exact Or.inr ⟨by omega, by omega, h3⟩
  cases L with
  | zero => omega
  | succ k =>
    simp only [linearChain]
    rw [haux .base 0 k (Or.inl rfl) rfl e]
    simp [CarbonTree.edges, CarbonTree.numCarbons]; omega

theorem attachChain_edges_exact (t0 : CarbonTree) (prev k : Nat) (e : Nat × Nat) :
    e ∈ (attachChain t0 prev k).edges ↔
      e ∈ t0.edges ∨
      (k ≥ 1 ∧ e = (t0.numCarbons, prev)) ∨
      (t0.numCarbons < e.1 ∧ e.1 < t0.numCarbons + k ∧ e.2 + 1 = e.1) := by
  induction k generalizing t0 prev with
  | zero => simp [attachChain]; omega
  | succ k ih =>
    simp only [attachChain]
    rw [ih (.attach t0 prev) t0.numCarbons]
    simp only [CarbonTree.edges, List.mem_cons, CarbonTree.numCarbons]
    constructor
    · intro h
      rcases h with (rfl | hm) | ⟨_, rfl⟩ | ⟨h1, h2, h3⟩
      · right; left; exact ⟨by omega, rfl⟩
      · exact Or.inl hm
      · right; right; exact ⟨by omega, by omega, by omega⟩
      · right; right; exact ⟨by omega, by omega, h3⟩
    · intro h
      rcases h with hm | ⟨_, rfl⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl (Or.inr hm)
      · exact Or.inl (Or.inl rfl)
      · by_cases heq : e.1 = t0.numCarbons + 1
        · right; left; exact ⟨by omega, by ext <;> dsimp only <;> omega⟩
        · right; right; exact ⟨by omega, by omega, h3⟩

theorem attachMonomerAt_12_edges_exact (t : CarbonTree) (site len : Nat) (hlen : 3 ≤ len)
    (e : Nat × Nat) :
    e ∈ (attachMonomerAt t site len true).edges ↔
      e ∈ t.edges ∨
      e = (t.numCarbons, site) ∨
      e = (t.numCarbons + 1, t.numCarbons) ∨
      e = (t.numCarbons + 2, t.numCarbons) ∨
      (t.numCarbons + 2 < e.1 ∧ e.1 < t.numCarbons + len ∧ e.2 + 1 = e.1) := by
  simp only [attachMonomerAt, ↓reduceIte]
  rw [attachChain_edges_exact]
  simp only [CarbonTree.edges, List.mem_cons, CarbonTree.numCarbons]
  have hk : len - 2 ≥ 1 := by omega
  constructor
  · intro h
    rcases h with (rfl | rfl | hm) | ⟨_, rfl⟩ | ⟨h1, h2, h3⟩
    · right; right; left; rfl
    · right; left; rfl
    · exact Or.inl hm
    · right; right; right; left; rfl
    · right; right; right; right; exact ⟨by omega, by omega, h3⟩
  · intro h
    rcases h with hm | rfl | rfl | rfl | ⟨h1, h2, h3⟩
    · exact Or.inl (Or.inr (Or.inr hm))
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inl ⟨hk, rfl⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega, h3⟩)

/-- Exact closed-form involution swapping Arm 1 (`0..a-1`) and Arm 2 (`a+2..a+b-1`). -/
def swapInitFwd (a b u : Nat) : Nat :=
  if u < a then u + b
  else if u = a then b - 2
  else if u = a + 1 then b - 1
  else if u < a + b then u - (a + 2)
  else u

theorem swapInitFwd_involution {a b u : Nat} (ha : 4 ≤ a) (hb : 6 ≤ b) :
    swapInitFwd (b - 2) (a + 2) (swapInitFwd a b u) = u := by
  unfold swapInitFwd
  by_cases h1 : u < a
  · rw [ite_eq_left h1, ite_eq_right (show ¬ (u + b < b - 2) by omega),
        ite_eq_right (show u + b ≠ b - 2 by omega),
        ite_eq_right (show u + b ≠ b - 2 + 1 by omega),
        ite_eq_left (show u + b < b - 2 + (a + 2) by omega)]
    omega
  · by_cases h2 : u = a
    · rw [h2, ite_eq_right (show ¬ (a < a) by omega), ite_eq_left rfl,
          ite_eq_right (show ¬ (b - 2 < b - 2) by omega), ite_eq_left rfl]
      omega
    · by_cases h3 : u = a + 1
      · rw [h3, ite_eq_right (show ¬ (a + 1 < a) by omega),
            ite_eq_right (show a + 1 ≠ a by omega), ite_eq_left rfl,
            ite_eq_right (show ¬ (b - 1 < b - 2) by omega),
            ite_eq_right (show b - 1 ≠ b - 2 by omega),
            ite_eq_left (show b - 1 = b - 2 + 1 by omega)]
        omega
      · by_cases h4 : u < a + b
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4,
              ite_eq_left (show u - (a + 2) < b - 2 by omega)]
          omega
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
              ite_eq_right (show ¬ (u < b - 2) by omega),
              ite_eq_right (show u ≠ b - 2 by omega),
              ite_eq_right (show u ≠ b - 2 + 1 by omega),
              ite_eq_right (show ¬ (u < b - 2 + (a + 2)) by omega)]

theorem swapInitFwd_lt {a b u : Nat} (ha : 4 ≤ a) (hb : 6 ≤ b) (hu : u < a + b) :
    swapInitFwd a b u < a + b := by
  unfold swapInitFwd
  by_cases h1 : u < a
  · rw [ite_eq_left h1]; omega
  · by_cases h2 : u = a
    · rw [ite_eq_right h1, ite_eq_left h2]; omega
    · by_cases h3 : u = a + 1
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]; omega
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left hu]; omega

def pure12SwapDimerIso {a b : Nat} (ha : 4 ≤ a) (hb : 6 ≤ b) :
    TreeIso (pure12Tree [a, b]).numCarbons (pure12Tree [a, b]).edges
            (pure12Tree [b - 2, a + 2]).numCarbons (pure12Tree [b - 2, a + 2]).edges := by
  have hnc1 : (pure12Tree [a, b]).numCarbons = a + b := by
    rw [pure12Tree_numCarbons (by simp) (by simp; omega)]; simp
  have hnc2 : (pure12Tree [b - 2, a + 2]).numCarbons = a + b := by
    rw [pure12Tree_numCarbons (by simp) (by simp; omega)]; simp; omega
  have he_dir : ∀ (x y : Nat) (hx : 4 ≤ x) (hy : 4 ≤ y) (u v : Nat),
      (u, v) ∈ (pure12Tree [x, y]).edges ↔
        (u < x ∧ v + 1 = u) ∨ (u = x ∧ v = 0) ∨ (u = x + 1 ∧ v = x) ∨
        (u = x + 2 ∧ v = x) ∨ (x + 2 < u ∧ u < x + y ∧ v + 1 = u) := by
    intro x y hx hy u v
    simp only [pure12Tree, pure12Build]
    rw [attachMonomerAt_12_edges_exact _ 0 y (by omega), linearChain_edges_mem_iff (by omega),
        linearChain_numCarbons (by omega)]
    simp
  have hdir_ok : ∀ (x y : Nat) (hx : 4 ≤ x) (hy : 6 ≤ y) (p q : Nat),
      p < x + y → q < x + y →
      (p, q) ∈ (pure12Tree [x, y]).edges →
      areAdjacent (pure12Tree [y - 2, x + 2]).edges (swapInitFwd x y p) (swapInitFwd x y q) := by
    intro x y hx hy p q hp hq hm
    rw [he_dir x y hx (by omega) p q] at hm
    unfold areAdjacent
    rw [he_dir (y - 2) (x + 2) (by omega) (by omega),
        he_dir (y - 2) (x + 2) (by omega) (by omega)]
    rcases hm with ⟨h1, h2⟩ | ⟨hp_eq, hq_eq⟩ | ⟨hp_eq, hq_eq⟩ | ⟨hp_eq, hq_eq⟩ | ⟨h1, h2, h3⟩
    · left; unfold swapInitFwd
      rw [ite_eq_left h1, ite_eq_left (show q < x by omega)]; right; right; right; right; omega
    · right; unfold swapInitFwd
      rw [hp_eq, hq_eq, ite_eq_right (show ¬ (x < x) by omega), ite_eq_left rfl,
          ite_eq_left (show 0 < x by omega)]
      right; right; right; left; omega
    · left; unfold swapInitFwd
      rw [hp_eq, hq_eq, ite_eq_right (show ¬ (x + 1 < x) by omega),
          ite_eq_right (show x + 1 ≠ x by omega), ite_eq_left rfl,
          ite_eq_right (show ¬ (x < x) by omega), ite_eq_left rfl]
      right; right; left; omega
    · right; unfold swapInitFwd
      rw [hp_eq, hq_eq, ite_eq_right (show ¬ (x + 2 < x) by omega),
          ite_eq_right (show x + 2 ≠ x by omega), ite_eq_right (show x + 2 ≠ x + 1 by omega),
          ite_eq_left (show x + 2 < x + y by omega), ite_eq_right (show ¬ (x < x) by omega),
          ite_eq_left rfl]
      right; left; omega
    · left; unfold swapInitFwd
      rw [ite_eq_right (show ¬ (p < x) by omega), ite_eq_right (show p ≠ x by omega),
          ite_eq_right (show p ≠ x + 1 by omega), ite_eq_left hp,
          ite_eq_right (show ¬ (q < x) by omega), ite_eq_right (show q ≠ x by omega),
          ite_eq_right (show q ≠ x + 1 by omega), ite_eq_left hq]
      left; omega
  exact { n_eq := by rw [hnc1, hnc2]
          fwd := swapInitFwd a b
          inv := swapInitFwd (b - 2) (a + 2)
          fwd_lt := fun u hu => by rw [hnc2]; exact swapInitFwd_lt ha hb (by omega)
          inv_lt := fun v hv => by
            rw [hnc1]
            have := swapInitFwd_lt (a := b - 2) (b := a + 2) (u := v) (by omega) (by omega) (by omega)
            omega
          left_inv := fun u _ => swapInitFwd_involution ha hb
          right_inv := fun v _ => by
            have h := swapInitFwd_involution (a := b - 2) (b := a + 2) (u := v) (by omega) (by omega)
            rw [show a + 2 - 2 = a by omega, show b - 2 + 2 = b by omega] at h
            exact h
          preserves_adj := fun u v hu hv => by
            rw [hnc1] at hu hv
            constructor
            · intro hadj
              rcases hadj with hm | hm
              · exact hdir_ok a b ha hb u v hu hv hm
              · exact (hdir_ok a b ha hb v u hv hu hm).symm
            · intro hadj
              have ha' : a + 2 - 2 = a := by omega
              have hb' : b - 2 + 2 = b := by omega
              have heq_f : ∀ w, swapInitFwd (b - 2) (a + 2) (swapInitFwd a b w) = w :=
                fun _ => swapInitFwd_involution ha hb
              rcases hadj with hm | hm
              · have h := hdir_ok (b - 2) (a + 2) (by omega) (by omega)
                  (swapInitFwd a b u) (swapInitFwd a b v)
                  (by have := swapInitFwd_lt ha hb hu; omega)
                  (by have := swapInitFwd_lt ha hb hv; omega) hm
                rw [ha', hb', heq_f u, heq_f v] at h
                exact h
              · have h := hdir_ok (b - 2) (a + 2) (by omega) (by omega)
                  (swapInitFwd a b v) (swapInitFwd a b u)
                  (by have := swapInitFwd_lt ha hb hv; omega)
                  (by have := swapInitFwd_lt ha hb hu; omega) hm
                rw [ha', hb', heq_f u, heq_f v] at h
                exact h.symm }

/-- Extend a `TreeIso` fixing the active site across an `insert12 L` step. -/
theorem iso_extend_insert12 {t1 t2 : CarbonTree} {site1 site2 L : Nat}
    (hwf1 : t1.wellFormed = true) (hwf2 : t2.wellFormed = true)
    (hL : 4 ≤ L) (hsite1 : site1 < t1.numCarbons) (hsite2 : site2 < t2.numCarbons)
    (iso : TreeIso t1.numCarbons t1.edges t2.numCarbons t2.edges)
    (hfix : iso.fwd site1 = site2) :
    ∃ iso' : TreeIso (attachMonomerAt t1 site1 L true).numCarbons
                     (attachMonomerAt t1 site1 L true).edges
                     (attachMonomerAt t2 site2 L true).numCarbons
                     (attachMonomerAt t2 site2 L true).edges,
      ∀ u, t1.numCarbons ≤ u → iso'.fwd u = u := by
  have hneq := iso.n_eq
  have hnc1 := attachMonomerAt_numCarbons t1 site1 L true (by omega)
  have hnc2 := attachMonomerAt_numCarbons t2 site2 L true (by omega)
  let fwd' : Nat → Nat := fun u => if u < t1.numCarbons then iso.fwd u else u
  let inv' : Nat → Nat := fun v => if v < t2.numCarbons then iso.inv v else v
  have hfix_inv : iso.inv site2 = site1 := by rw [← hfix]; exact iso.left_inv site1 hsite1
  have hdir : ∀ {x1 x2 : CarbonTree} {s1 s2 : Nat}
      (hx1 : x1.wellFormed = true)
      (is : TreeIso x1.numCarbons x1.edges x2.numCarbons x2.edges)
      (hs1 : s1 < x1.numCarbons) (hf : is.fwd s1 = s2)
      (a b : Nat), (a, b) ∈ (attachMonomerAt x1 s1 L true).edges →
      areAdjacent (attachMonomerAt x2 s2 L true).edges
        (if a < x1.numCarbons then is.fwd a else a)
        (if b < x1.numCarbons then is.fwd b else b) := by
    intro x1 x2 s1 s2 hx1 is hs1 hf a b hm
    have hxn := is.n_eq
    rw [attachMonomerAt_12_edges_exact x1 s1 L (by omega)] at hm
    rcases hm with hold | heq | heq | heq | ⟨hgt, hlt, heq⟩
    · have ⟨hblt, halt⟩ := wellFormed_edges_lt hx1 (a, b) hold
      rw [ite_eq_left halt, ite_eq_left (show b < x1.numCarbons by omega)]
      have h := (is.preserves_adj a b halt (by omega)).mp (Or.inl hold)
      rcases h with ha1 | ha2
      · exact Or.inl ((attachMonomerAt_12_edges_exact x2 s2 L (by omega) _).mpr (Or.inl ha1))
      · exact Or.inr ((attachMonomerAt_12_edges_exact x2 s2 L (by omega) _).mpr (Or.inl ha2))
    · simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      rw [ite_eq_right (show ¬ (x1.numCarbons < x1.numCarbons) by omega), ite_eq_left hs1, hf, hxn]
      exact Or.inl ((attachMonomerAt_12_edges_exact x2 s2 L (by omega) _).mpr (Or.inr (Or.inl rfl)))
    · simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      rw [ite_eq_right (show ¬ (x1.numCarbons + 1 < x1.numCarbons) by omega),
          ite_eq_right (show ¬ (x1.numCarbons < x1.numCarbons) by omega), hxn]
      exact Or.inl ((attachMonomerAt_12_edges_exact x2 s2 L (by omega) _).mpr
        (Or.inr (Or.inr (Or.inl rfl))))
    · simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      rw [ite_eq_right (show ¬ (x1.numCarbons + 2 < x1.numCarbons) by omega),
          ite_eq_right (show ¬ (x1.numCarbons < x1.numCarbons) by omega), hxn]
      exact Or.inl ((attachMonomerAt_12_edges_exact x2 s2 L (by omega) _).mpr
        (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · rw [ite_eq_right (show ¬ (a < x1.numCarbons) by omega),
          ite_eq_right (show ¬ (b < x1.numCarbons) by omega)]
      exact Or.inl ((attachMonomerAt_12_edges_exact x2 s2 L (by omega) _).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, heq⟩)))))
  let isoInv : TreeIso t2.numCarbons t2.edges t1.numCarbons t1.edges :=
    { n_eq := hneq.symm
      fwd := iso.inv
      inv := iso.fwd
      fwd_lt := iso.inv_lt
      inv_lt := iso.fwd_lt
      left_inv := iso.right_inv
      right_inv := iso.left_inv
      preserves_adj := fun u v hu hv => by
        have h := iso.preserves_adj (iso.inv u) (iso.inv v) (iso.inv_lt u hu) (iso.inv_lt v hv)
        rw [iso.right_inv u hu, iso.right_inv v hv] at h
        exact h.symm }
  refine ⟨{ n_eq := by rw [hnc1, hnc2, hneq]
            fwd := fwd'
            inv := inv'
            fwd_lt := fun u hu => by
              change (if u < t1.numCarbons then iso.fwd u else u) < _
              rw [hnc2]
              by_cases h : u < t1.numCarbons
              · rw [ite_eq_left h]; have := iso.fwd_lt u h; omega
              · rw [ite_eq_right h]; omega
            inv_lt := fun v hv => by
              change (if v < t2.numCarbons then iso.inv v else v) < _
              rw [hnc1]
              by_cases h : v < t2.numCarbons
              · rw [ite_eq_left h]; have := iso.inv_lt v h; omega
              · rw [ite_eq_right h]; omega
            left_inv := fun u _ => by
              change inv' (fwd' u) = u; dsimp only [fwd', inv']
              by_cases h : u < t1.numCarbons
              · rw [ite_eq_left h, ite_eq_left (iso.fwd_lt u h), iso.left_inv u h]
              · rw [ite_eq_right h, ite_eq_right (show ¬ (u < t2.numCarbons) by omega)]
            right_inv := fun v _ => by
              change fwd' (inv' v) = v; dsimp only [fwd', inv']
              by_cases h : v < t2.numCarbons
              · rw [ite_eq_left h, ite_eq_left (iso.inv_lt v h), iso.right_inv v h]
              · rw [ite_eq_right h, ite_eq_right (show ¬ (v < t1.numCarbons) by omega)]
            preserves_adj := fun u v _ _ => by
              constructor
              · intro hadj
                rcases hadj with hm | hm
                · exact hdir hwf1 iso hsite1 hfix u v hm
                · exact (hdir hwf1 iso hsite1 hfix v u hm).symm
              · intro hadj
                have hback : ∀ a b, (a, b) ∈ (attachMonomerAt t2 site2 L true).edges →
                    areAdjacent (attachMonomerAt t1 site1 L true).edges (inv' a) (inv' b) :=
                  fun a b hm => hdir hwf2 isoInv hsite2 hfix_inv a b hm
                have hli : ∀ w, inv' (fwd' w) = w := by
                  intro w; dsimp only [fwd', inv']
                  by_cases h : w < t1.numCarbons
                  · rw [ite_eq_left h, ite_eq_left (iso.fwd_lt w h), iso.left_inv w h]
                  · rw [ite_eq_right h, ite_eq_right (show ¬ (w < t2.numCarbons) by omega)]
                rcases hadj with hm | hm
                · have h := hback (fwd' u) (fwd' v) hm
                  rwa [hli u, hli v] at h
                · have h := hback (fwd' v) (fwd' u) hm
                  rw [hli u, hli v] at h
                  exact h.symm }, ?_⟩
  intro u hu; dsimp only [fwd']; rw [ite_eq_right (show ¬ (u < t1.numCarbons) by omega)]

/-- **T1 Sufficiency (`←`)**: Swapping `(a, b) ↦ (b - 2, a + 2)` yields an isomorphic
    unlabeled carbon tree for ANY suffix `S` (`a ≥ 4, b ≥ 6, ∀ x ∈ S, x ≥ 4`). -/
theorem pure12_swap_init_iso {a b : Nat} {S : List Nat}
    (ha : 4 ≤ a) (hb : 6 ≤ b) (hS : ∀ x ∈ S, 4 ≤ x) :
    UnlabeledIso (pure12Tree (a :: b :: S)) (pure12Tree ((b - 2) :: (a + 2) :: S)) := by
  have hgen : ∀ (suf : List Nat), (∀ x ∈ suf, 4 ≤ x) →
      ∃ iso : TreeIso (pure12Tree (a :: b :: suf)).numCarbons
                      (pure12Tree (a :: b :: suf)).edges
                      (pure12Tree ((b - 2) :: (a + 2) :: suf)).numCarbons
                      (pure12Tree ((b - 2) :: (a + 2) :: suf)).edges,
        iso.fwd (pure12Site (a :: b :: suf)) = pure12Site ((b - 2) :: (a + 2) :: suf) := by
    apply list_snoc_ind
    · intro _
      refine ⟨pure12SwapDimerIso ha hb, ?_⟩
      change swapInitFwd a b (a + b - b + 1) = (b - 2) + (a + 2) - (a + 2) + 1
      rw [show a + b - b + 1 = a + 1 by omega,
          show (b - 2) + (a + 2) - (a + 2) + 1 = b - 1 by omega]
      unfold swapInitFwd
      rw [ite_eq_right (show ¬ (a + 1 < a) by omega),
          ite_eq_right (show a + 1 ≠ a by omega), ite_eq_left rfl]
    · intro pref Llast ih hgp
      have hL : 4 ≤ Llast := hgp Llast (by simp)
      have hpref : ∀ x ∈ pref, 4 ≤ x := fun x hx => hgp x (List.mem_append_left [Llast] hx)
      obtain ⟨iso0, hfix0⟩ := ih hpref
      have hge1 : ∀ x ∈ a :: b :: pref, 4 ≤ x := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · omega
          · exact hpref x hx''
      have hge2 : ∀ x ∈ (b - 2) :: (a + 2) :: pref, 4 ≤ x := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · omega
          · exact hpref x hx''
      have hsnoc1 : a :: b :: (pref ++ [Llast]) = (a :: b :: pref) ++ [Llast] := rfl
      have hsnoc2 : (b - 2) :: (a + 2) :: (pref ++ [Llast]) = ((b - 2) :: (a + 2) :: pref) ++ [Llast] := rfl
      rw [hsnoc1, hsnoc2, pure12Tree_snoc (by simp) hge1, pure12Tree_snoc (by simp) hge2]
      obtain ⟨iso', hge_id⟩ := iso_extend_insert12
        (pure12Tree_wellFormed hge1) (pure12Tree_wellFormed hge2) hL
        (pure12Site_lt (by simp) hge1) (pure12Site_lt (by simp) hge2) iso0 hfix0
      refine ⟨iso', ?_⟩
      have hnc1 := pure12Tree_numCarbons (by simp) hge1
      have hnc2 := pure12Tree_numCarbons (by simp) hge2
      have hsum_eq : (a :: b :: pref).sum = ((b - 2) :: (a + 2) :: pref).sum := by
        simp only [List.sum_cons]; omega
      rw [pure12Site_snoc (by simp) hge1, pure12Site_snoc (by simp) hge2,
          hge_id _ (by omega), hnc1, hnc2, hsum_eq]
  exact ⟨(hgen S hS).choose⟩

-- ---------------------------------------------------------------------------
-- Section 3: Pendant arms, exact pure12 shape & Necessity (→)
-- ---------------------------------------------------------------------------

inductive IsPendantArm (t : CarbonTree) : Nat → Nat → Nat → Prop where
  | one {prev cur : Nat} :
      cur < t.numCarbons → t.deg cur = 1 → areAdjacent t.edges prev cur →
      IsPendantArm t prev cur 1
  | step {prev cur nxt k : Nat} :
      cur < t.numCarbons → t.deg cur = 2 → areAdjacent t.edges prev cur →
      nxt ≠ prev → areAdjacent t.edges cur nxt →
      IsPendantArm t cur nxt (k + 1) →
      IsPendantArm t prev cur (k + 2)

theorem iso_preserves_pendantArm {t1 t2 : CarbonTree}
    (hwf1 : t1.wellFormed = true) (hwf2 : t2.wellFormed = true)
    (iso : TreeIso t1.numCarbons t1.edges t2.numCarbons t2.edges)
    {prev cur len : Nat} (hp : prev < t1.numCarbons) :
    IsPendantArm t1 prev cur len →
    IsPendantArm t2 (iso.fwd prev) (iso.fwd cur) len := by
  intro harm
  induction harm with
  | @one prev cur hc hd hadj =>
    apply IsPendantArm.one (iso.fwd_lt cur hc)
    · rw [← iso_preserves_deg hwf1 hwf2 iso hc]; exact hd
    · exact (iso.preserves_adj prev cur hp hc).mp hadj
  | @step prev cur nxt k hc hd hadj hne hadj2 _ ih =>
    have hn_lt : nxt < t1.numCarbons := by
      rcases hadj2 with hm | hm <;> (have ⟨h1, h2⟩ := wellFormed_edges_lt hwf1 _ hm; omega)
    apply IsPendantArm.step (iso.fwd_lt cur hc)
    · rw [← iso_preserves_deg hwf1 hwf2 iso hc]; exact hd
    · exact (iso.preserves_adj prev cur hp hc).mp hadj
    · intro heq
      have h1 := iso.left_inv nxt hn_lt
      have h2 := iso.left_inv prev hp
      exact hne (by rw [← h1, ← h2]; exact congrArg iso.inv heq)
    · exact (iso.preserves_adj cur nxt hc hn_lt).mp hadj2
    · exact ih hc

theorem unique_other_neighbor_of_deg2 {t : CarbonTree} (hwf : t.wellFormed = true)
    {u a b c : Nat} (hu : u < t.numCarbons) (hd : t.deg u = 2)
    (ha : areAdjacent t.edges u a) (hb : areAdjacent t.edges u b) (hc : areAdjacent t.edges u c)
    (hba : b ≠ a) (hca : c ≠ a) : b = c := by
  by_cases hbc : b = c
  · exact hbc
  · have hlt_a : a < t.numCarbons := by
      rcases ha with hm | hm <;> (have ⟨h1, h2⟩ := wellFormed_edges_lt hwf _ hm; omega)
    have hlt_b : b < t.numCarbons := by
      rcases hb with hm | hm <;> (have ⟨h1, h2⟩ := wellFormed_edges_lt hwf _ hm; omega)
    have hlt_c : c < t.numCarbons := by
      rcases hc with hm | hm <;> (have ⟨h1, h2⟩ := wellFormed_edges_lt hwf _ hm; omega)
    have hle : countVerts (fun v => (v == a) || (v == b) || (v == c)) t.numCarbons ≤
        countVerts (fun v => adjBool t.edges u v) t.numCarbons := by
      have hmono : ∀ (p q : Nat → Bool) m, (∀ v, v < m → p v = true → q v = true) →
          countVerts p m ≤ countVerts q m := by
        intro p q m hpq; induction m with
        | zero => simp [countVerts, sumRange]
        | succ m ihm =>
          change countVerts p m + (if p m then 1 else 0) ≤
            countVerts q m + (if q m then 1 else 0)
          have h1 := ihm (fun v hv => hpq v (by omega))
          cases hp : p m
          · simp; omega
          · rw [hpq m (by omega) hp]; simp; omega
      apply hmono; intro v _ hp
      simp only [Bool.or_eq_true, beq_iff_eq] at hp
      rcases hp with (rfl | rfl) | rfl
      · exact (adjBool_eq_true_iff _ _ _).mpr ha
      · exact (adjBool_eq_true_iff _ _ _).mpr hb
      · exact (adjBool_eq_true_iff _ _ _).mpr hc
    have hsum3 : countVerts (fun v => (v == a) || (v == b) || (v == c)) t.numCarbons = 3 := by
      have hsp : ∀ m,
          countVerts (fun v => (v == a) || (v == b) || (v == c)) m =
          countVerts (fun v => true && (v == a)) m +
          countVerts (fun v => true && (v == b)) m +
          countVerts (fun v => true && (v == c)) m := by
        intro m; induction m with
        | zero => simp [countVerts, sumRange]
        | succ m ihm =>
          change countVerts _ m + (if (m == a) || (m == b) || (m == c) then 1 else 0) =
            (countVerts _ m + (if true && (m == a) then 1 else 0)) +
            (countVerts _ m + (if true && (m == b) then 1 else 0)) +
            (countVerts _ m + (if true && (m == c) then 1 else 0))
          rw [ihm]
          by_cases h1 : m = a
          · rw [h1]; simp [Ne.symm hba, Ne.symm hca]; omega
          · by_cases h2 : m = b
            · rw [h2]; simp [hba, hbc]; omega
            · by_cases h3 : m = c
              · rw [h3]; simp [hca, Ne.symm hbc]; omega
              · simp [h1, h2, h3]
      rw [hsp t.numCarbons,
          countVerts_indicator_cond true a t.numCarbons hlt_a,
          countVerts_indicator_cond true b t.numCarbons hlt_b,
          countVerts_indicator_cond true c t.numCarbons hlt_c]
      simp
    have heq := countVerts_adjBool_eq_deg hwf hu
    omega

theorem neighbor_of_deg3_in_three {t : CarbonTree} (hwf : t.wellFormed = true)
    {u a b c w : Nat} (hu : u < t.numCarbons) (hd : t.deg u = 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : areAdjacent t.edges u a) (hb : areAdjacent t.edges u b) (hc : areAdjacent t.edges u c)
    (hw : areAdjacent t.edges u w) : w = a ∨ w = b ∨ w = c := by
  by_cases hwa : w = a; · exact Or.inl hwa
  by_cases hwb : w = b; · exact Or.inr (Or.inl hwb)
  by_cases hwc : w = c; · exact Or.inr (Or.inr hwc)
  have hlt_a : a < t.numCarbons := by
    rcases ha with hm | hm <;> (have ⟨h1, h2⟩ := wellFormed_edges_lt hwf _ hm; omega)
  have hlt_b : b < t.numCarbons := by
    rcases hb with hm | hm <;> (have ⟨h1, h2⟩ := wellFormed_edges_lt hwf _ hm; omega)
  have hlt_c : c < t.numCarbons := by
    rcases hc with hm | hm <;> (have ⟨h1, h2⟩ := wellFormed_edges_lt hwf _ hm; omega)
  have hlt_w : w < t.numCarbons := by
    rcases hw with hm | hm <;> (have ⟨h1, h2⟩ := wellFormed_edges_lt hwf _ hm; omega)
  have hle : countVerts (fun v => (v == a) || (v == b) || (v == c) || (v == w)) t.numCarbons ≤
      countVerts (fun v => adjBool t.edges u v) t.numCarbons := by
    have hmono : ∀ (p q : Nat → Bool) m, (∀ v, v < m → p v = true → q v = true) →
        countVerts p m ≤ countVerts q m := by
      intro p q m hpq; induction m with
      | zero => simp [countVerts, sumRange]
      | succ m ihm =>
        change countVerts p m + (if p m then 1 else 0) ≤ countVerts q m + (if q m then 1 else 0)
        have h1 := ihm (fun v hv => hpq v (by omega))
        cases hp : p m
        · simp; omega
        · rw [hpq m (by omega) hp]; simp; omega
    apply hmono; intro v _ hp
    simp only [Bool.or_eq_true, beq_iff_eq] at hp
    rcases hp with ((rfl | rfl) | rfl) | rfl
    · exact (adjBool_eq_true_iff _ _ _).mpr ha
    · exact (adjBool_eq_true_iff _ _ _).mpr hb
    · exact (adjBool_eq_true_iff _ _ _).mpr hc
    · exact (adjBool_eq_true_iff _ _ _).mpr hw
  have hsum4 : countVerts (fun v => (v == a) || (v == b) || (v == c) || (v == w)) t.numCarbons = 4 := by
    have hsp : ∀ m,
        countVerts (fun v => (v == a) || (v == b) || (v == c) || (v == w)) m =
        countVerts (fun v => true && (v == a)) m +
        countVerts (fun v => true && (v == b)) m +
        countVerts (fun v => true && (v == c)) m +
        countVerts (fun v => true && (v == w)) m := by
      intro m; induction m with
      | zero => simp [countVerts, sumRange]
      | succ m ihm =>
        change countVerts _ m + (if (m == a) || (m == b) || (m == c) || (m == w) then 1 else 0) =
          (countVerts _ m + (if true && (m == a) then 1 else 0)) +
          (countVerts _ m + (if true && (m == b) then 1 else 0)) +
          (countVerts _ m + (if true && (m == c) then 1 else 0)) +
          (countVerts _ m + (if true && (m == w) then 1 else 0))
        rw [ihm]
        by_cases h1 : m = a
        · rw [h1]; simp [hab, hac, Ne.symm hwa]; omega
        · by_cases h2 : m = b
          · rw [h2]; simp [Ne.symm hab, hbc, Ne.symm hwb]; omega
          · by_cases h3 : m = c
            · rw [h3]; simp [Ne.symm hac, Ne.symm hbc, Ne.symm hwc]; omega
            · by_cases h4 : m = w
              · rw [h4]; simp [hwa, hwb, hwc]; omega
              · simp [h1, h2, h3, h4]
    rw [hsp t.numCarbons,
        countVerts_indicator_cond true a t.numCarbons hlt_a,
        countVerts_indicator_cond true b t.numCarbons hlt_b,
        countVerts_indicator_cond true c t.numCarbons hlt_c,
        countVerts_indicator_cond true w t.numCarbons hlt_w]
    simp
  have heq := countVerts_adjBool_eq_deg hwf hu
  omega

theorem pendantArm_unique {t : CarbonTree} (hwf : t.wellFormed = true)
    {prev cur l1 l2 : Nat}
    (h1 : IsPendantArm t prev cur l1) (h2 : IsPendantArm t prev cur l2) : l1 = l2 := by
  induction h1 generalizing l2 with
  | @one prev cur _ hd1 _ =>
    cases h2 with
    | one _ _ _ => rfl
    | step _ hd2 _ _ _ _ => omega
  | @step prev cur nxt k hc hd1 hadj_p hne1 hadj1 _ ih =>
    cases h2 with
    | one _ hd2 _ => omega
    | @step _ _ nxt2 k2 _ _ _ hne2 hadj2 harm2 =>
      have hnxt : nxt = nxt2 := unique_other_neighbor_of_deg2 hwf hc hd1
        hadj_p.symm hadj1 hadj2 hne1 hne2
      subst hnxt
      have := ih harm2
      omega

theorem pendantArm_deg_le_two {t : CarbonTree} {prev cur len : Nat}
    (h : IsPendantArm t prev cur len) : t.deg cur ≤ 2 := by
  cases h with
  | one _ hd _ => omega
  | step _ hd _ _ _ _ => omega

theorem pendantArm_deg_eq_two {t : CarbonTree} {prev cur len : Nat}
    (h : IsPendantArm t prev cur len) (hge : 2 ≤ len) : t.deg cur = 2 := by
  cases h with
  | one _ _ _ => omega
  | step _ hd _ _ _ _ => exact hd

theorem pendantArm_step_exists {t : CarbonTree} {prev cur len : Nat}
    (h : IsPendantArm t prev cur len) (hge : 2 ≤ len) :
    ∃ nxt, nxt ≠ prev ∧ areAdjacent t.edges cur nxt ∧
      ∃ kk, IsPendantArm t cur nxt kk := by
  cases h with
  | one _ _ _ => omega
  | step _ _ _ hne hadj harm => exact ⟨_, hne, hadj, _, harm⟩

theorem linear_tail_pendantArm {t : CarbonTree} (prev start len : Nat)
    (hlen : 1 ≤ len)
    (hbounds : start + len ≤ t.numCarbons)
    (hadj0 : areAdjacent t.edges prev start)
    (hchain : ∀ j, j + 1 < len → areAdjacent t.edges (start + j) (start + j + 1))
    (hdeg2 : ∀ j, j + 1 < len → t.deg (start + j) = 2)
    (hdeg1 : t.deg (start + len - 1) = 1)
    (hne0 : start + 1 ≠ prev) :
    IsPendantArm t prev start len := by
  induction len generalizing prev start with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      apply IsPendantArm.one (by omega) (by simpa using hdeg1) hadj0
    | succ k' =>
      apply IsPendantArm.step (nxt := start + 1) (k := k')
        (by omega) (by simpa using hdeg2 0 (by omega)) hadj0 hne0 (by simpa using hchain 0 (by omega))
      apply ih start (start + 1) (by omega) (by omega) (by simpa using hchain 0 (by omega))
      · intro j hj
        have h := hchain (j + 1) (by omega)
        rwa [show start + 1 + j = start + (j + 1) by omega]
      · intro j hj
        have h := hdeg2 (j + 1) (by omega)
        rwa [show start + 1 + j = start + (j + 1) by omega]
      · rwa [show start + 1 + (k' + 1) - 1 = start + (k' + 1 + 1) - 1 by omega]
      · omega

theorem linear_rev_pendantArm {t : CarbonTree} (a : Nat) (ha : 2 ≤ a)
    (hbounds : a < t.numCarbons)
    (hadj0 : areAdjacent t.edges a 0)
    (hchain : ∀ j, j + 1 < a → areAdjacent t.edges j (j + 1))
    (hdeg2 : ∀ j, j + 1 < a → t.deg j = 2)
    (hdeg1 : t.deg (a - 1) = 1) :
    IsPendantArm t a 0 a := by
  have haux : ∀ (rem cur prev : Nat), 1 ≤ rem → cur + rem = a →
      (cur = 0 → prev = a) → (0 < cur → prev = cur - 1) →
      areAdjacent t.edges prev cur →
      IsPendantArm t prev cur rem := by
    intro rem
    induction rem with
    | zero => intro _ _ h; omega
    | succ k ih =>
      intro cur prev _ hsum h0 hpos hadj
      cases k with
      | zero =>
        apply IsPendantArm.one (by omega)
        · have : cur = a - 1 := by omega
          rw [this]; exact hdeg1
        · exact hadj
      | succ k' =>
        have hne : cur + 1 ≠ prev := by
          by_cases hc : cur = 0
          · rw [h0 hc]; omega
          · rw [hpos (by omega)]; omega
        apply IsPendantArm.step (nxt := cur + 1) (k := k') (by omega)
          (hdeg2 cur (by omega)) hadj hne (hchain cur (by omega))
        exact ih (cur + 1) cur (by omega) (by omega) (by omega) (fun _ => by omega)
          (hchain cur (by omega))
  exact haux a 0 a (by omega) (by omega) (fun _ => rfl) (by omega) hadj0

/-- Exact degree-3 count: `(degCounts (pure12Tree seq)).n3 = seq.length - 1`. -/
theorem pure12Tree_n3 {seq : List Nat} (hne : seq ≠ []) (hge : ∀ x ∈ seq, 4 ≤ x) :
    (degCounts (pure12Tree seq)).n3 = seq.length - 1 := by
  cases seq with
  | nil => contradiction
  | cons L0 rs =>
    have hL0 : 4 ≤ L0 := hge L0 (List.mem_cons_self ..)
    have haux : ∀ (ys : List Nat), (∀ x ∈ ys, 4 ≤ x) →
        (degCounts (pure12Tree (L0 :: ys))).n3 = ys.length := by
      apply list_snoc_ind
      · intro _
        simp only [pure12Tree, pure12Build, degCounts, List.length_nil]
        apply countVerts_eq_zero_of_all_false; intro v _
        have := linearChain_deg_le_two (L := L0) (v := v) (by omega)
        exact beq_eq_false_iff_ne.mpr (by omega)
      · intro pref Llast ih hgp
        have hL : 4 ≤ Llast := hgp Llast (by simp)
        have hpref : ∀ x ∈ pref, 4 ≤ x := fun x hx => hgp x (List.mem_append_left [Llast] hx)
        have hge_p : ∀ x ∈ L0 :: pref, 4 ≤ x := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hxm
          · exact hL0
          · exact hpref x hxm
        have hcons : L0 :: (pref ++ [Llast]) = (L0 :: pref) ++ [Llast] := rfl
        rw [hcons, pure12Tree_snoc (by simp) hge_p]
        let t0 := pure12Tree (L0 :: pref)
        let site0 := pure12Site (L0 :: pref)
        have hwf0 := pure12Tree_wellFormed hge_p
        have hs0 := pure12Site_lt (by simp) hge_p
        have hd0 := pure12Site_deg1 (by simp) hge_p
        have hnc := attachMonomerAt_numCarbons t0 site0 Llast true (by omega)
        change countVerts (fun v => (attachMonomerAt t0 site0 Llast true).deg v == 3)
          (attachMonomerAt t0 site0 Llast true).numCarbons = (pref ++ [Llast]).length
        rw [List.length_append, List.length_singleton, hnc, countVerts_add_split]
        have hleft : countVerts (fun v => (attachMonomerAt t0 site0 Llast true).deg v == 3) t0.numCarbons =
            countVerts (fun v => t0.deg v == 3) t0.numCarbons := by
          apply countVerts_congr; intro v hv
          rw [attachMonomerAt_deg t0 true hwf0 hs0 (by omega), ite_eq_left hv]
          by_cases hvs : v = site0
          · rw [hvs, ite_eq_left rfl, hd0]; rfl
          · rw [ite_eq_right hvs]
        have hright : countVerts (fun v => (attachMonomerAt t0 site0 Llast true).deg (t0.numCarbons + v) == 3)
            Llast = 1 := by
          have hc : ∀ v, ((attachMonomerAt t0 site0 Llast true).deg (t0.numCarbons + v) == 3) =
              (true && (v == 0)) := by
            intro v
            rw [attachMonomerAt_deg t0 true hwf0 hs0 (by omega)]
            by_cases hv0 : v = 0
            · rw [hv0]; simp [show Llast ≠ 2 by omega]
            · simp only [Bool.true_and, beq_eq_false_iff_ne.mpr hv0]
              rw [ite_eq_right (show ¬ (t0.numCarbons + v < t0.numCarbons) by omega),
                  ite_eq_right (show t0.numCarbons + v ≠ t0.numCarbons by omega)]
              by_cases hv1 : v = 1
              · rw [hv1]; simp
              · rw [ite_eq_right (show t0.numCarbons + v ≠ t0.numCarbons + 1 by omega)]
                by_cases hlt : t0.numCarbons + v < t0.numCarbons + Llast - 1
                · rw [ite_eq_left hlt]; rfl
                · rw [ite_eq_right hlt]
                  by_cases heq : t0.numCarbons + v = t0.numCarbons + Llast - 1
                  · rw [ite_eq_left heq]; rfl
                  · rw [ite_eq_right heq]; rfl
          rw [countVerts_congr _ _ _ (fun v _ => hc v)]
          exact countVerts_indicator_cond true 0 Llast (by omega)
        have hih := ih hpref
        simp only [degCounts] at hih
        rw [hleft, hright, hih]
    simpa using haux rs (fun x hx => hge x (List.mem_cons_of_mem L0 hx))

/-- Leaf-adjacent tertiary vertex predicate (isomorphism-invariant). -/
def IsLeafAdjTert (t : CarbonTree) (v : Nat) : Prop :=
  v < t.numCarbons ∧ t.deg v = 3 ∧
  ∃ leaf, leaf < t.numCarbons ∧ t.deg leaf = 1 ∧ areAdjacent t.edges v leaf

/-- Exact structural invariant of `pure12Tree seq` for `seq.length ≥ 2`:
    captures uniqueness of `lastT`, its exact 3 neighbors, and pendant arms! -/
structure Pure12Shape (a b : Nat) (suf : List Nat) (t : CarbonTree) : Prop where
  lastT_eq : t.numCarbons - lastNat (a :: b :: suf) = (a :: b :: suf).sum - lastNat (a :: b :: suf)
  unique_leaf_tert : ∀ v, IsLeafAdjTert t v ↔ v = (a :: b :: suf).sum - lastNat (a :: b :: suf)
  leaf_eq : t.deg ((a :: b :: suf).sum - lastNat (a :: b :: suf) + 1) = 1
  arm_deg2 : ∀ j, j + 1 < lastNat (a :: b :: suf) - 2 →
    t.deg ((a :: b :: suf).sum - lastNat (a :: b :: suf) + 2 + j) = 2
  arm_deg1 : t.deg ((a :: b :: suf).sum - 1) = 1
  arm_pendant : IsPendantArm t ((a :: b :: suf).sum - lastNat (a :: b :: suf))
    ((a :: b :: suf).sum - lastNat (a :: b :: suf) + 2) (lastNat (a :: b :: suf) - 2)
  prev_deg2 : t.deg (match suf with
    | [] => 0
    | _ => (a :: b :: suf).sum - lastNat (a :: b :: suf) -
           lastNat (a :: b :: suf.dropLast) + 1) = 2
  prev_adj : areAdjacent t.edges ((a :: b :: suf).sum - lastNat (a :: b :: suf))
    (match suf with
    | [] => 0
    | _ => (a :: b :: suf).sum - lastNat (a :: b :: suf) -
           lastNat (a :: b :: suf.dropLast) + 1)

theorem pure12_shape_holds {a b : Nat} (suf : List Nat)
    (ha : 4 ≤ a) (hb : 4 ≤ b) (hsuf : ∀ x ∈ suf, 4 ≤ x) :
    let seq := a :: b :: suf
    let t := pure12Tree seq
    let lastL := lastNat seq
    let lastT := seq.sum - lastL
    (∀ v, IsLeafAdjTert t v ↔ v = lastT) ∧
    (t.deg lastT = 3) ∧
    (t.deg (lastT + 1) = 1) ∧
    (IsPendantArm t lastT (lastT + 2) (lastL - 2)) ∧
    (areAdjacent t.edges lastT (lastT + 1)) ∧
    (areAdjacent t.edges lastT (lastT + 2)) ∧
    (∀ v, areAdjacent t.edges lastT v →
      v = lastT + 1 ∨ v = lastT + 2 ∨
      (suf = [] ∧ v = 0) ∨
      (suf ≠ [] ∧ t.deg v = 2 ∧ ∃ u, u < lastT ∧ t.deg u = 3 ∧ areAdjacent t.edges v u)) ∧
    (suf = [] → IsPendantArm t lastT 0 a) := by
  have haux : ∀ (s : List Nat), (∀ x ∈ s, 4 ≤ x) →
      let seq := a :: b :: s
      let t := pure12Tree seq
      let lastL := lastNat seq
      let lastT := seq.sum - lastL
      (∀ v, IsLeafAdjTert t v ↔ v = lastT) ∧
      (t.deg lastT = 3) ∧
      (t.deg (lastT + 1) = 1) ∧
      (IsPendantArm t lastT (lastT + 2) (lastL - 2)) ∧
      (areAdjacent t.edges lastT (lastT + 1)) ∧
      (areAdjacent t.edges lastT (lastT + 2)) ∧
      (∀ v, areAdjacent t.edges lastT v →
        v = lastT + 1 ∨ v = lastT + 2 ∨
        (s = [] ∧ v = 0) ∨
        (s ≠ [] ∧ t.deg v = 2 ∧ ∃ u, u < lastT ∧ t.deg u = 3 ∧ areAdjacent t.edges v u)) ∧
      (s = [] → IsPendantArm t lastT 0 a) := by
    apply list_snoc_ind
    · intro _
      have hge0 : ∀ x ∈ [a, b], 4 ≤ x := by simp; omega
      have hnc0 : (pure12Tree [a, b]).numCarbons = a + b := by
        rw [pure12Tree_numCarbons (by simp) hge0]; simp
      have hwf0 := pure12Tree_wellFormed hge0
      have hlastL : lastNat [a, b] = b := rfl
      have hlastT : [a, b].sum - lastNat [a, b] = a := by change a + b - b = a; omega
      have hdeg_pt : ∀ v, (pure12Tree [a, b]).deg v =
          if v < a then (if v = 0 then 2 else if v < a - 1 then 2 else if v = a - 1 then 1 else 0)
          else if v = a then 3
          else if v = a + 1 then 1
          else if v < a + b - 1 then 2
          else if v = a + b - 1 then 1
          else 0 := by
        intro v
        simp only [pure12Tree, pure12Build]
        rw [attachMonomerAt_deg _ true (linearChain_wellFormed a)
              (by rw [linearChain_numCarbons (by omega)]; omega) (by omega)]
        rw [linearChain_numCarbons (by omega)]
        by_cases h1 : v < a
        · rw [ite_eq_left h1, ite_eq_left h1]
          rw [linearChain_deg (by omega)]
          by_cases h0 : v = 0
          · simp [h0]
          · simp [h0]
        · rw [ite_eq_right h1, ite_eq_right h1]
          by_cases h2 : v = a
          · simp [h2, show b ≠ 2 by omega]
          · simp [h2]
      have hdeg_a : (pure12Tree [a, b]).deg a = 3 := by rw [hdeg_pt]; simp
      have hdeg_a1 : (pure12Tree [a, b]).deg (a + 1) = 1 := by
        rw [hdeg_pt]; simp [show ¬ (a + 1 < a) by omega]
      have hadj_a_a1 : areAdjacent (pure12Tree [a, b]).edges a (a + 1) := by
        right; simp only [pure12Tree, pure12Build]
        rw [attachMonomerAt_12_edges_exact _ 0 b (by omega), linearChain_numCarbons (by omega)]
        right; right; left; rfl
      have hadj_a_a2 : areAdjacent (pure12Tree [a, b]).edges a (a + 2) := by
        right; simp only [pure12Tree, pure12Build]
        rw [attachMonomerAt_12_edges_exact _ 0 b (by omega), linearChain_numCarbons (by omega)]
        right; right; right; left; rfl
      have hadj_a_0 : areAdjacent (pure12Tree [a, b]).edges a 0 := by
        left; simp only [pure12Tree, pure12Build]
        rw [attachMonomerAt_12_edges_exact _ 0 b (by omega), linearChain_numCarbons (by omega)]
        right; left; rfl
      have harm2 : IsPendantArm (pure12Tree [a, b]) a (a + 2) (b - 2) := by
        apply linear_tail_pendantArm a (a + 2) (b - 2) (by omega) (by rw [hnc0]; omega) hadj_a_a2
        · intro j hj
          right; simp only [pure12Tree, pure12Build]
          rw [attachMonomerAt_12_edges_exact _ 0 b (by omega), linearChain_numCarbons (by omega)]
          right; right; right; right; omega
        · intro j hj
          rw [hdeg_pt]
          simp [show ¬ (a + 2 + j < a) by omega, show a + 2 + j ≠ a by omega,
                show a + 2 + j ≠ a + 1 by omega, show a + 2 + j < a + b - 1 by omega]
        · rw [hdeg_pt]
          have : a + 2 + (b - 2) - 1 = a + b - 1 := by omega
          rw [this]
          simp [show ¬ (a + b - 1 < a) by omega, show a + b - 1 ≠ a by omega,
                show a + b - 1 ≠ a + 1 by omega, show ¬ (a + b - 1 < a + b - 1) by omega]
        · omega
      have harm0 : IsPendantArm (pure12Tree [a, b]) a 0 a := by
        apply linear_rev_pendantArm a (by omega) (by rw [hnc0]; omega) hadj_a_0
        · intro j hj
          right; simp only [pure12Tree, pure12Build]
          rw [attachMonomerAt_12_edges_exact _ 0 b (by omega), linearChain_edges_mem_iff (by omega),
              linearChain_numCarbons (by omega)]
          left; omega
        · intro j hj
          rw [hdeg_pt]
          rw [ite_eq_left (show j < a by omega)]
          by_cases h0 : j = 0
          · simp [h0]
          · simp [h0, show j < a - 1 by omega]
        · rw [hdeg_pt]
          simp [show a - 1 < a by omega, show a - 1 ≠ 0 by omega, show ¬ (a - 1 < a - 1) by omega]
      dsimp only
      have hlastT' : [a, b].sum - b = a := by simp only [List.sum_cons, List.sum_nil]; omega
      rw [hlastL, hlastT']
      refine ⟨?_, hdeg_a, hdeg_a1, harm2, hadj_a_a1, hadj_a_a2, ?_, fun _ => harm0⟩
      · intro v; constructor
        · intro ⟨_, hd3, _⟩
          rw [hdeg_pt] at hd3
          by_cases h1 : v < a
          · rw [ite_eq_left h1] at hd3
            by_cases h0 : v = 0
            · rw [ite_eq_left h0] at hd3; omega
            · rw [ite_eq_right h0] at hd3
              by_cases hlt : v < a - 1
              · rw [ite_eq_left hlt] at hd3; omega
              · rw [ite_eq_right hlt] at hd3
                by_cases heq : v = a - 1
                · rw [ite_eq_left heq] at hd3; omega
                · rw [ite_eq_right heq] at hd3; omega
          · rw [ite_eq_right h1] at hd3
            by_cases h2 : v = a
            · exact h2
            · rw [ite_eq_right h2] at hd3
              by_cases h3 : v = a + 1
              · rw [ite_eq_left h3] at hd3; omega
              · rw [ite_eq_right h3] at hd3
                by_cases h4 : v < a + b - 1
                · rw [ite_eq_left h4] at hd3; omega
                · rw [ite_eq_right h4] at hd3
                  by_cases h5 : v = a + b - 1
                  · rw [ite_eq_left h5] at hd3; omega
                  · rw [ite_eq_right h5] at hd3; omega
        · intro hv; rw [hv]
          exact ⟨by rw [hnc0]; omega, hdeg_a, a + 1, by rw [hnc0]; omega, hdeg_a1, hadj_a_a1⟩
      · intro v hadj
        rcases neighbor_of_deg3_in_three hwf0 (u := a) (a := a + 1) (b := a + 2) (c := 0)
            (by rw [hnc0]; omega) hdeg_a (by omega) (by omega) (by omega)
            hadj_a_a1 hadj_a_a2 hadj_a_0 hadj with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · intro p Llast ih hgp
      have hL : 4 ≤ Llast := hgp Llast (by simp)
      have hp_ge : ∀ x ∈ p, 4 ≤ x := fun x hx => hgp x (List.mem_append_left [Llast] hx)
      have hge_p : ∀ x ∈ a :: b :: p, 4 ≤ x := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · omega
          · exact hp_ge x hx''
      obtain ⟨ih_uniq, ih_d3, ih_d1, ih_arm, ih_a1, ih_a2, ih_nbrs, _⟩ := ih hp_ge
      let t0 := pure12Tree (a :: b :: p)
      let site0 := pure12Site (a :: b :: p)
      have hwf0 := pure12Tree_wellFormed hge_p
      have hs0 := pure12Site_lt (by simp) hge_p
      have hd0 := pure12Site_deg1 (by simp) hge_p
      have hnc0 := pure12Tree_numCarbons (seq := a :: b :: p) (by simp) hge_p
      have hsnoc : a :: b :: (p ++ [Llast]) = (a :: b :: p) ++ [Llast] := rfl
      have hlastL_new : lastNat (a :: b :: (p ++ [Llast])) = Llast := lastNat_append_singleton (a :: b :: p) Llast
      have hlastT_new : (a :: b :: (p ++ [Llast])).sum - lastNat (a :: b :: (p ++ [Llast])) = t0.numCarbons := by
        rw [hsnoc, lastNat_append_singleton, List.sum_append, hnc0]
        simp only [List.sum_cons, List.sum_nil]; omega
      have hold_lastT_eq : (a :: b :: p).sum - lastNat (a :: b :: p) + 1 = site0 := rfl
      have hlastT_old_lt : (a :: b :: p).sum - lastNat (a :: b :: p) < t0.numCarbons := by
        have h1 := lastNat_ge_four (xs := a :: b :: p) (by simp) hge_p
        have h2 := lastNat_le_sum (xs := a :: b :: p)
        simp only [t0] at hnc0 ⊢
        omega
      dsimp only
      rw [hlastT_new, hlastL_new, hsnoc, pure12Tree_snoc (by simp) hge_p]
      have hnc1 := attachMonomerAt_numCarbons t0 site0 Llast true (by omega)
      have hwf1 : (attachMonomerAt t0 site0 Llast true).wellFormed = true :=
        attachMonomerAt_wellFormed hwf0 hs0
      have hd_t1 : (attachMonomerAt t0 site0 Llast true).deg t0.numCarbons = 3 := by
        rw [attachMonomerAt_deg t0 true hwf0 hs0 (by omega)]; simp [show Llast ≠ 2 by omega]
      have hd_m1 : (attachMonomerAt t0 site0 Llast true).deg (t0.numCarbons + 1) = 1 := by
        rw [attachMonomerAt_deg t0 true hwf0 hs0 (by omega)]
        simp [show ¬ (t0.numCarbons + 1 < t0.numCarbons) by omega]
      have hd_site_2 : (attachMonomerAt t0 site0 Llast true).deg site0 = 2 := by
        rw [attachMonomerAt_deg t0 true hwf0 hs0 (by omega), ite_eq_left hs0, ite_eq_left rfl, hd0]
      have ha_t1_m1 : areAdjacent (attachMonomerAt t0 site0 Llast true).edges t0.numCarbons (t0.numCarbons + 1) := by
        right; rw [attachMonomerAt_12_edges_exact t0 site0 Llast (by omega)]; right; right; left; rfl
      have ha_t1_a2 : areAdjacent (attachMonomerAt t0 site0 Llast true).edges t0.numCarbons (t0.numCarbons + 2) := by
        right; rw [attachMonomerAt_12_edges_exact t0 site0 Llast (by omega)]; right; right; right; left; rfl
      have ha_t1_site : areAdjacent (attachMonomerAt t0 site0 Llast true).edges t0.numCarbons site0 := by
        left; rw [attachMonomerAt_12_edges_exact t0 site0 Llast (by omega)]; right; left; rfl
      have harm_new : IsPendantArm (attachMonomerAt t0 site0 Llast true) t0.numCarbons (t0.numCarbons + 2) (Llast - 2) := by
        apply linear_tail_pendantArm t0.numCarbons (t0.numCarbons + 2) (Llast - 2)
          (by omega) (by rw [hnc1]; omega) ha_t1_a2
        · intro j hj
          right; rw [attachMonomerAt_12_edges_exact t0 site0 Llast (by omega)]
          right; right; right; right; omega
        · intro j hj
          rw [attachMonomerAt_deg t0 true hwf0 hs0 (by omega)]
          simp [show ¬ (t0.numCarbons + 2 + j < t0.numCarbons) by omega,
                show t0.numCarbons + 2 + j ≠ t0.numCarbons by omega,
                show t0.numCarbons + 2 + j ≠ t0.numCarbons + 1 by omega,
                show t0.numCarbons + 2 + j < t0.numCarbons + Llast - 1 by omega]
        · rw [attachMonomerAt_deg t0 true hwf0 hs0 (by omega)]
          rw [show t0.numCarbons + 2 + (Llast - 2) - 1 = t0.numCarbons + Llast - 1 by omega]
          simp [show ¬ (t0.numCarbons + Llast - 1 < t0.numCarbons) by omega,
                show t0.numCarbons + Llast - 1 ≠ t0.numCarbons by omega,
                show t0.numCarbons + Llast - 1 ≠ t0.numCarbons + 1 by omega,
                show ¬ (t0.numCarbons + Llast - 1 < t0.numCarbons + Llast - 1) by omega]
        · omega
      refine ⟨?_, hd_t1, hd_m1, harm_new, ha_t1_m1, ha_t1_a2, ?_, fun h => by simp at h⟩
      · intro v; constructor
        · intro ⟨hv, hd3, leaf, hleaf_lt, hleaf_d1, hadj⟩
          by_cases hv_old : v < t0.numCarbons
          · rw [attachMonomerAt_deg t0 true hwf0 hs0 (by omega), ite_eq_left hv_old] at hd3
            have hvs_ne : v ≠ site0 := by intro heq; rw [heq, ite_eq_left rfl, hd0] at hd3; omega
            rw [ite_eq_right hvs_ne] at hd3
            have hleaf_old : leaf < t0.numCarbons := by
              by_cases hl : leaf < t0.numCarbons; · exact hl
              rcases hadj with hm | hm
              · rw [attachMonomerAt_12_edges_exact t0 site0 Llast (by omega)] at hm
                rcases hm with hold | heq | heq | heq | ⟨_, _, _⟩
                · have ⟨_, h1⟩ := wellFormed_edges_lt hwf0 _ hold; omega
                · simp at heq; omega
                · simp at heq; omega
                · simp at heq; omega
                · omega
              · rw [attachMonomerAt_12_edges_exact t0 site0 Llast (by omega)] at hm
                rcases hm with hold | heq | heq | heq | ⟨_, _, _⟩
                · have ⟨h1, _⟩ := wellFormed_edges_lt hwf0 _ hold; omega
                · simp at heq; obtain ⟨rfl, rfl⟩ := heq; contradiction
                · simp at heq; omega
                · simp at heq; omega
                · omega
            have hleaf_ne_site : leaf ≠ site0 := by
              intro heq; rw [heq, hd_site_2] at hleaf_d1; omega
            have hleaf_d1_old : t0.deg leaf = 1 := by
              rw [attachMonomerAt_deg t0 true hwf0 hs0 (by omega), ite_eq_left hleaf_old,
                  ite_eq_right hleaf_ne_site] at hleaf_d1
              exact hleaf_d1
            have hadj_old : areAdjacent t0.edges v leaf := by
              rcases hadj with hm | hm
              · rw [attachMonomerAt_12_edges_exact t0 site0 Llast (by omega)] at hm
                rcases hm with hold | heq | heq | heq | ⟨_, _, _⟩
                · exact Or.inl hold
                · simp at heq; omega
                · simp at heq; omega
                · simp at heq; omega
                · omega
              · rw [attachMonomerAt_12_edges_exact t0 site0 Llast (by omega)] at hm
                rcases hm with hold | heq | heq | heq | ⟨_, _, _⟩
                · exact Or.inr hold
                · simp at heq; omega
                · simp at heq; omega
                · simp at heq; omega
                · omega
            have hv_old_last : v = (a :: b :: p).sum - lastNat (a :: b :: p) :=
              (ih_uniq v).mp ⟨hv_old, hd3, leaf, hleaf_old, hleaf_d1_old, hadj_old⟩
            rw [hv_old_last] at hadj_old
            rcases ih_nbrs leaf hadj_old with h_s | h_a2 | ⟨_, h_0⟩ | ⟨_, h_d2, _⟩
            · exact absurd (h_s.trans hold_lastT_eq) hleaf_ne_site
            · rw [h_a2] at hleaf_d1_old
              have hlast_ge : 4 ≤ lastNat (a :: b :: p) := lastNat_ge_four (by simp) hge_p
              have hdeg2_a2 : t0.deg ((a :: b :: p).sum - lastNat (a :: b :: p) + 2) = 2 :=
                pendantArm_deg_eq_two ih_arm (by omega)
              change t0.deg ((a :: b :: p).sum - lastNat (a :: b :: p) + 2) = 1 at hleaf_d1_old
              omega
            · rw [h_0] at hleaf_d1_old
              -- deg 0 = 2 in pure12Tree (a :: b :: p)!
              have h0_deg2 : t0.deg 0 = 2 := by
                have hgen0 : ∀ (q : List Nat), (∀ x ∈ q, 4 ≤ x) →
                    (pure12Tree (a :: b :: q)).deg 0 = 2 := by
                  apply list_snoc_ind
                  · intro _
                    simp only [pure12Tree, pure12Build]
                    rw [attachMonomerAt_deg _ true (linearChain_wellFormed a)
                          (by rw [linearChain_numCarbons (by omega)]; omega) (by omega)]
                    rw [linearChain_numCarbons (by omega)]
                    rw [ite_eq_left (by omega), ite_eq_left rfl, linearChain_deg (by omega)]; simp
                  · intro q' L' ihq hgq
                    have hL' : 4 ≤ L' := hgq L' (by simp)
                    have hq' : ∀ x ∈ q', 4 ≤ x := fun x hx => hgq x (List.mem_append_left [L'] hx)
                    have hgeq : ∀ x ∈ a :: b :: q', 4 ≤ x := fun x hx => by
                      rcases List.mem_cons.mp hx with rfl | hx'
                      · omega
                      · rcases List.mem_cons.mp hx' with rfl | hx''
                        · omega
                        · exact hq' x hx''
                    rw [show a :: b :: (q' ++ [L']) = (a :: b :: q') ++ [L'] from rfl,
                        pure12Tree_snoc (by simp) hgeq]
                    rw [attachMonomerAt_deg _ true (pure12Tree_wellFormed hgeq)
                          (pure12Site_lt (by simp) hgeq) (by omega)]
                    have hpos0 : 0 < (pure12Tree (a :: b :: q')).numCarbons := numCarbons_pos _
                    have hne0 : 0 ≠ pure12Site (a :: b :: q') := by
                      have hne_aux : ∀ (ys : List Nat), 0 ≠ (ys.sum - lastNat ys) + 1 := fun _ => by omega
                      exact hne_aux (a :: b :: q')
                    rw [ite_eq_left hpos0, ite_eq_right hne0]
                    exact ihq hq'
                exact hgen0 p hp_ge
              change t0.deg 0 = 1 at hleaf_d1_old
              omega
            · change t0.deg leaf = 2 at h_d2
              omega
          · rw [attachMonomerAt_deg t0 true hwf0 hs0 (by omega), ite_eq_right hv_old] at hd3
            have hne_L : Llast ≠ 2 := by omega
            simp only [hne_L, ↓reduceIte] at hd3
            by_cases hvt : v = t0.numCarbons; · exact hvt
            rw [ite_eq_right hvt] at hd3
            by_cases h1 : v = t0.numCarbons + 1; · rw [ite_eq_left h1] at hd3; omega
            rw [ite_eq_right h1] at hd3
            by_cases h2 : v < t0.numCarbons + Llast - 1; · rw [ite_eq_left h2] at hd3; omega
            rw [ite_eq_right h2] at hd3
            by_cases h3 : v = t0.numCarbons + Llast - 1; · rw [ite_eq_left h3] at hd3; omega
            rw [ite_eq_right h3] at hd3; omega
        · intro hv; rw [hv]
          exact ⟨by change t0.numCarbons < (attachMonomerAt t0 site0 Llast true).numCarbons; omega,
                 hd_t1, t0.numCarbons + 1,
                 by change t0.numCarbons + 1 < (attachMonomerAt t0 site0 Llast true).numCarbons; omega,
                 hd_m1, ha_t1_m1⟩
      · intro v hadj
        rcases neighbor_of_deg3_in_three hwf1 (u := t0.numCarbons)
            (a := t0.numCarbons + 1) (b := t0.numCarbons + 2) (c := site0)
            (by omega) hd_t1 (by omega) (by omega) (by omega)
            ha_t1_m1 ha_t1_a2 ha_t1_site hadj with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · right; right; right
          refine ⟨by simp, hd_site_2, (a :: b :: p).sum - lastNat (a :: b :: p),
                  hlastT_old_lt, ?_, ?_⟩
          · rw [attachMonomerAt_deg t0 true hwf0 hs0 (by omega), ite_eq_left hlastT_old_lt,
                ite_eq_right (by omega)]
            exact ih_d3
          · have hsub : areAdjacent (attachMonomerAt t0 site0 Llast true).edges
                ((a :: b :: p).sum - lastNat (a :: b :: p)) site0 := by
              rcases ih_a1 with hm | hm
              · left; rw [attachMonomerAt_12_edges_exact t0 site0 Llast (by omega)]; exact Or.inl hm
              · right; rw [attachMonomerAt_12_edges_exact t0 site0 Llast (by omega)]; exact Or.inl hm
            exact hsub.symm
  exact haux suf hsuf

theorem iso_preserves_isLeafAdjTert {t1 t2 : CarbonTree}
    (hwf1 : t1.wellFormed = true) (hwf2 : t2.wellFormed = true)
    (iso : TreeIso t1.numCarbons t1.edges t2.numCarbons t2.edges) {v : Nat} :
    IsLeafAdjTert t1 v → IsLeafAdjTert t2 (iso.fwd v) := by
  intro ⟨hv, hd3, leaf, hl, hd1, hadj⟩
  refine ⟨iso.fwd_lt v hv, ?_, iso.fwd leaf, iso.fwd_lt leaf hl, ?_,
          (iso.preserves_adj v leaf hv hl).mp hadj⟩
  · rw [← iso_preserves_deg hwf1 hwf2 iso hv]; exact hd3
  · rw [← iso_preserves_deg hwf1 hwf2 iso hl]; exact hd1

/-- Follow two equal-length pendant arms under an isomorphism: every vertex along
    arm 1 maps to the corresponding vertex along arm 2! -/
theorem iso_pendantArm_linear_map {t1 t2 : CarbonTree}
    (_hwf1 : t1.wellFormed = true) (hwf2 : t2.wellFormed = true)
    (iso : TreeIso t1.numCarbons t1.edges t2.numCarbons t2.edges)
    {p1 s1 p2 s2 len : Nat}
    (hp1 : p1 < t1.numCarbons) (hs1_lt : s1 + len ≤ t1.numCarbons)
    (_hp2 : p2 < t2.numCarbons) (hs2_lt : s2 + len ≤ t2.numCarbons)
    (hfp : iso.fwd p1 = p2) (hfs : iso.fwd s1 = s2)
    (_hlen : 1 ≤ len)
    (hch1 : ∀ j, j + 1 < len → areAdjacent t1.edges (s1 + j) (s1 + j + 1))
    (_hd1 : ∀ j, j + 1 < len → t1.deg (s1 + j) = 2)
    (hch2 : ∀ j, j + 1 < len → areAdjacent t2.edges (s2 + j) (s2 + j + 1))
    (hd2 : ∀ j, j + 1 < len → t2.deg (s2 + j) = 2)
    (ha1 : areAdjacent t1.edges p1 s1) (ha2 : areAdjacent t2.edges p2 s2)
    (hne1 : s1 + 1 ≠ p1) (hne2 : s2 + 1 ≠ p2) :
    ∀ j, j < len → iso.fwd (s1 + j) = s2 + j := by
  have hstrong : ∀ j, j < len → (∀ k, k ≤ j → iso.fwd (s1 + k) = s2 + k) := by
    intro j
    induction j with
    | zero =>
      intro _ k hk
      have hk0 : k = 0 := by omega
      rw [hk0]; simpa using hfs
    | succ j ih =>
      intro hj k hk
      by_cases hle : k ≤ j
      · exact ih (by omega) k hle
      · have hkj : k = j + 1 := by omega
        rw [hkj]
        have hj0 := ih (by omega) j (Nat.le_refl j)
        have hprev : iso.fwd (if j = 0 then p1 else s1 + (j - 1)) =
            (if j = 0 then p2 else s2 + (j - 1)) := by
          cases j with
          | zero => simpa using hfp
          | succ j' =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            exact ih (by omega) j' (by omega)
        have hprev_lt : (if j = 0 then p1 else s1 + (j - 1)) < t1.numCarbons := by
          cases j with
          | zero => exact hp1
          | succ j' => simp; omega
        have hprev_adj1 : areAdjacent t1.edges (s1 + j) (if j = 0 then p1 else s1 + (j - 1)) := by
          cases j with
          | zero => exact ha1.symm
          | succ j' =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            exact (hch1 j' (by omega)).symm
        have hprev_adj2 : areAdjacent t2.edges (s2 + j) (if j = 0 then p2 else s2 + (j - 1)) := by
          cases j with
          | zero => exact ha2.symm
          | succ j' =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            exact (hch2 j' (by omega)).symm
        have hne_prev1 : s1 + j + 1 ≠ (if j = 0 then p1 else s1 + (j - 1)) := by
          cases j with
          | zero => simpa using hne1
          | succ j' => simp; omega
        have hne_prev2 : s2 + j + 1 ≠ (if j = 0 then p2 else s2 + (j - 1)) := by
          cases j with
          | zero => simpa using hne2
          | succ j' => simp; omega
        have hfwd_adj : areAdjacent t2.edges (s2 + j) (iso.fwd (s1 + j + 1)) := by
          have h := (iso.preserves_adj (s1 + j) (s1 + j + 1) (by omega) (by omega)).mp
            (hch1 j (by omega))
          rwa [hj0] at h
        have hfwd_ne : iso.fwd (s1 + j + 1) ≠ (if j = 0 then p2 else s2 + (j - 1)) := by
          intro heq
          have h1 := iso.left_inv (s1 + j + 1) (by omega)
          have h2 := iso.left_inv (if j = 0 then p1 else s1 + (j - 1)) hprev_lt
          rw [hprev] at h2
          exact hne_prev1 (by rw [← h1, heq, h2])
        have heq := unique_other_neighbor_of_deg2 hwf2 (by omega) (hd2 j (by omega))
          hprev_adj2 hfwd_adj (hch2 j (by omega)) hfwd_ne hne_prev2
        simpa [Nat.add_assoc] using heq
  intro j hj; exact hstrong j hj j (Nat.le_refl j)

theorem pure12_old_adj_iff (t : CarbonTree) (site len : Nat)
    (u v : Nat) (hu : u < t.numCarbons) (hv : v < t.numCarbons) :
    areAdjacent (attachMonomerAt t site len true).edges u v ↔ areAdjacent t.edges u v := by
  by_cases hlen : 3 ≤ len
  · constructor
    · intro hadj
      rcases hadj with hm | hm
      · rw [attachMonomerAt_12_edges_exact t site len hlen] at hm
        rcases hm with h | h | h | h | ⟨h1, _, _⟩
        · exact Or.inl h
        · simp at h; omega
        · simp at h; omega
        · simp at h; omega
        · omega
      · rw [attachMonomerAt_12_edges_exact t site len hlen] at hm
        rcases hm with h | h | h | h | ⟨h1, _, _⟩
        · exact Or.inr h
        · simp at h; omega
        · simp at h; omega
        · simp at h; omega
        · omega
    · intro hadj
      have hsub : ∀ e ∈ t.edges, e ∈ (attachMonomerAt t site len true).edges := fun e he =>
        (attachMonomerAt_12_edges_exact t site len hlen e).mpr (Or.inl he)
      rcases hadj with hm | hm
      · exact Or.inl (hsub _ hm)
      · exact Or.inr (hsub _ hm)
  · constructor
    · intro hadj
      simp only [attachMonomerAt] at hadj
      have hsub_all : ∀ e ∈ (attachMonomerAt t site len true).edges,
          e ∈ t.edges ∨ t.numCarbons ≤ e.1 := by
        intro e he
        simp only [attachMonomerAt] at he
        rcases attachChain_edges_mem _ _ _ e he with hm | ⟨h1, _⟩ | ⟨h1, _, _⟩
        · simp only [CarbonTree.edges, List.mem_cons] at hm
          rcases hm with rfl | hm'
          · exact Or.inr (by simp [CarbonTree.numCarbons])
          · rcases hm' with rfl | hm''
            · exact Or.inr (by simp)
            · exact Or.inl hm''
        · exact Or.inr (by simp [CarbonTree.numCarbons] at h1; omega)
        · exact Or.inr (by simp [CarbonTree.numCarbons] at h1; omega)
      rcases hadj with hm | hm
      · rcases hsub_all (u, v) hm with h | h
        · exact Or.inl h
        · omega
      · rcases hsub_all (v, u) hm with h | h
        · exact Or.inr h
        · omega
    · intro hadj
      have hsub : ∀ e ∈ t.edges, e ∈ (attachMonomerAt t site len true).edges := fun e he => by
        simp only [attachMonomerAt]
        exact attachChain_edges_sub _ _ _ e (by simp [CarbonTree.edges, he])
      rcases hadj with hm | hm
      · exact Or.inl (hsub _ hm)
      · exact Or.inr (hsub _ hm)

/-- **T1 Necessity (`→`)**: If `pure12Tree seq1` and `pure12Tree seq2` are isomorphic
    (both `length ≥ 2`, all `≥ 4`), then they are equal or differ by initial-pair swap. -/
theorem pure12_iso_imp :
    ∀ (r : Nat) (seq1 seq2 : List Nat),
      seq1.length = r → seq2.length = r → 2 ≤ r →
      (∀ x ∈ seq1, 4 ≤ x) → (∀ x ∈ seq2, 4 ≤ x) →
      UnlabeledIso (pure12Tree seq1) (pure12Tree seq2) →
      seq1 = seq2 ∨
      ∃ a b S, seq1 = a :: b :: S ∧ seq2 = (b - 2) :: (a + 2) :: S := by
  intro r
  induction r with
  | zero => intro _ _ _ _ h; omega
  | succ r' ih =>
    cases r' with
    | zero => intro _ _ _ _ h; omega
    | succ k =>
      intro seq1 seq2 hlen1 hlen2 _ hge1 hge2 hiso
      have hwf1 := pure12Tree_wellFormed hge1
      have hwf2 := pure12Tree_wellFormed hge2
      obtain ⟨iso⟩ := hiso
      cases k with
      | zero =>
        -- Base case r = 2: seq1 = [a1, b1], seq2 = [a2, b2]
        have hpair1 : ∃ a1 b1, seq1 = [a1, b1] := by
          cases h1 : seq1 with
          | nil => rw [h1] at hlen1; simp at hlen1
          | cons a1 r1 => cases h2 : r1 with
            | nil => rw [h1, h2] at hlen1; simp at hlen1
            | cons b1 r2 => cases h3 : r2 with
              | nil => exact ⟨a1, b1, rfl⟩
              | cons c1 r3 => rw [h1, h2, h3] at hlen1; simp at hlen1
        have hpair2 : ∃ a2 b2, seq2 = [a2, b2] := by
          cases h1 : seq2 with
          | nil => rw [h1] at hlen2; simp at hlen2
          | cons a2 r1 => cases h2 : r1 with
            | nil => rw [h1, h2] at hlen2; simp at hlen2
            | cons b2 r2 => cases h3 : r2 with
              | nil => exact ⟨a2, b2, rfl⟩
              | cons c2 r3 => rw [h1, h2, h3] at hlen2; simp at hlen2
        obtain ⟨a1, b1, hseq1_eq⟩ := hpair1
        obtain ⟨a2, b2, hseq2_eq⟩ := hpair2
        subst hseq1_eq; subst hseq2_eq
        have ha1 : 4 ≤ a1 := hge1 a1 (by simp)
        have hb1 : 4 ≤ b1 := hge1 b1 (by simp)
        have ha2 : 4 ≤ a2 := hge2 a2 (by simp)
        have hb2 : 4 ≤ b2 := hge2 b2 (by simp)
        obtain ⟨sh1_uniq, _, sh1_d1, sh1_arm, sh1_a1, sh1_a2, _, _⟩ :=
          pure12_shape_holds [] ha1 hb1 (by simp)
        obtain ⟨sh2_uniq, _, _, sh2_arm, _, _, sh2_nbrs, sh2_nil⟩ :=
          pure12_shape_holds [] ha2 hb2 (by simp)
        simp only [List.sum_cons, List.sum_nil, lastNat, Nat.add_zero,
          show a1 + b1 - b1 = a1 by omega] at sh1_uniq sh1_d1 sh1_arm sh1_a1 sh1_a2
        simp only [List.sum_cons, List.sum_nil, lastNat, Nat.add_zero,
          show a2 + b2 - b2 = a2 by omega] at sh2_uniq sh2_arm sh2_nbrs sh2_nil
        have ht_eq : iso.fwd a1 = a2 := by
          have h1 := (sh1_uniq a1).mpr rfl
          have h2 := iso_preserves_isLeafAdjTert hwf1 hwf2 iso h1
          exact (sh2_uniq (iso.fwd a1)).mp h2
        have hnc1 : (pure12Tree [a1, b1]).numCarbons = a1 + b1 := by
          rw [pure12Tree_numCarbons (by simp) hge1]; simp
        have hnc2 : (pure12Tree [a2, b2]).numCarbons = a2 + b2 := by
          rw [pure12Tree_numCarbons (by simp) hge2]; simp
        have hsum_eq : a1 + b1 = a2 + b2 := by have := iso.n_eq; omega
        have hm_eq : iso.fwd (a1 + 1) = a2 + 1 := by
          have ha := (iso.preserves_adj a1 (a1 + 1) (by rw [hnc1]; omega) (by rw [hnc1]; omega)).mp sh1_a1
          rw [ht_eq] at ha
          have hd1 : (pure12Tree [a2, b2]).deg (iso.fwd (a1 + 1)) = 1 := by
            rw [← iso_preserves_deg hwf1 hwf2 iso (by rw [hnc1]; omega)]
            exact sh1_d1
          rcases sh2_nbrs (iso.fwd (a1 + 1)) ha with h_m | h_a2 | ⟨_, h_0⟩ | ⟨hns, _⟩
          · exact h_m
          · rw [h_a2] at hd1
            have h2 : (pure12Tree [a2, b2]).deg (a2 + 2) = 2 :=
              pendantArm_deg_eq_two sh2_arm (by omega)
            omega
          · rw [h_0] at hd1
            have h2 : (pure12Tree [a2, b2]).deg 0 = 2 :=
              pendantArm_deg_eq_two (sh2_nil trivial) (by omega)
            omega
          · exact absurd rfl hns
        have hfwd_arm : IsPendantArm (pure12Tree [a2, b2]) a2 (iso.fwd (a1 + 2)) (b1 - 2) := by
          have := iso_preserves_pendantArm hwf1 hwf2 iso (by rw [hnc1]; omega) sh1_arm
          rwa [ht_eq] at this
        have ha_2 : areAdjacent (pure12Tree [a2, b2]).edges a2 (iso.fwd (a1 + 2)) := by
          have := (iso.preserves_adj a1 (a1 + 2) (by rw [hnc1]; omega) (by rw [hnc1]; omega)).mp sh1_a2
          rwa [ht_eq] at this
        rcases sh2_nbrs (iso.fwd (a1 + 2)) ha_2 with h_m | h_a2 | ⟨_, h_0⟩ | ⟨hns, _⟩
        · have h1 := iso.left_inv (a1 + 2) (by rw [hnc1]; omega)
          have h2 := iso.left_inv (a1 + 1) (by rw [hnc1]; omega)
          rw [h_m] at h1; rw [hm_eq] at h2; omega
        · rw [h_a2] at hfwd_arm
          have hb_eq : b1 - 2 = b2 - 2 := pendantArm_unique hwf2 hfwd_arm sh2_arm
          have hbeq : b1 = b2 := by omega
          have haeq : a1 = a2 := by omega
          left; rw [haeq, hbeq]
        · rw [h_0] at hfwd_arm
          have ha_eq : b1 - 2 = a2 := pendantArm_unique hwf2 hfwd_arm (sh2_nil trivial)
          have h1 : a2 = b1 - 2 := ha_eq.symm
          have h2 : b2 = a1 + 2 := by omega
          right; exact ⟨a1, b1, [], rfl, by rw [h1, h2]⟩
        · exact absurd rfl hns
      | succ k' =>
        have hdrop1 : seq1.dropLast ++ [lastNat seq1] = seq1 := by
          have haux : ∀ (xs : List Nat), xs ≠ [] → xs.dropLast ++ [lastNat xs] = xs := by
            intro xs; induction xs with
            | nil => intro h; contradiction
            | cons x rs ihr =>
              intro _; cases rs with
              | nil => rfl
              | cons y ys =>
                change x :: (y :: ys).dropLast ++ [lastNat (y :: ys)] = x :: y :: ys
                exact congrArg (x :: ·) (ihr (by simp))
          exact haux seq1 (by intro h; simp [h] at hlen1)
        have hdrop2 : seq2.dropLast ++ [lastNat seq2] = seq2 := by
          have haux : ∀ (xs : List Nat), xs ≠ [] → xs.dropLast ++ [lastNat xs] = xs := by
            intro xs; induction xs with
            | nil => intro h; contradiction
            | cons x rs ihr =>
              intro _; cases rs with
              | nil => rfl
              | cons y ys =>
                change x :: (y :: ys).dropLast ++ [lastNat (y :: ys)] = x :: y :: ys
                exact congrArg (x :: ·) (ihr (by simp))
          exact haux seq2 (by intro h; simp [h] at hlen2)
        let p1 := seq1.dropLast; let L1 := lastNat seq1
        let p2 := seq2.dropLast; let L2 := lastNat seq2
        have hplen1 : p1.length = k' + 2 := by
          have hlen_d := congrArg List.length hdrop1
          simp only [List.length_append, List.length_singleton] at hlen_d
          change p1.length + 1 = seq1.length at hlen_d; omega
        have hplen2 : p2.length = k' + 2 := by
          have hlen_d := congrArg List.length hdrop2
          simp only [List.length_append, List.length_singleton] at hlen_d
          change p2.length + 1 = seq2.length at hlen_d; omega
        have hp1_ge : ∀ x ∈ p1, 4 ≤ x := fun x hx =>
          hge1 x (by rw [← hdrop1]; exact List.mem_append_left [L1] hx)
        have hp2_ge : ∀ x ∈ p2, 4 ≤ x := fun x hx =>
          hge2 x (by rw [← hdrop2]; exact List.mem_append_left [L2] hx)
        have hL1 : 4 ≤ L1 := hge1 L1 (by rw [← hdrop1]; exact List.mem_append_right _ (by simp [L1]))
        have hL2 : 4 ≤ L2 := hge2 L2 (by rw [← hdrop2]; exact List.mem_append_right _ (by simp [L2]))
        have hsplit1 : ∃ a1 b1 s1, p1 = a1 :: b1 :: s1 := by
          cases h1 : p1 with
          | nil => rw [h1] at hplen1; simp at hplen1
          | cons a1 r1 =>
            cases h2 : r1 with
            | nil => rw [h1, h2] at hplen1; simp at hplen1
            | cons b1 s1 => exact ⟨a1, b1, s1, rfl⟩
        have hsplit2 : ∃ a2 b2 s2, p2 = a2 :: b2 :: s2 := by
          cases h1 : p2 with
          | nil => rw [h1] at hplen2; simp at hplen2
          | cons a2 r2 =>
            cases h2 : r2 with
            | nil => rw [h1, h2] at hplen2; simp at hplen2
            | cons b2 s2 => exact ⟨a2, b2, s2, rfl⟩
        obtain ⟨a1, b1, s1, p1_eq⟩ := hsplit1
        obtain ⟨a2, b2, s2, p2_eq⟩ := hsplit2
        have hs1_ge : ∀ x ∈ s1, 4 ≤ x := fun x hx =>
          hp1_ge x (by rw [p1_eq]; simp [hx])
        have hs2_ge : ∀ x ∈ s2, 4 ≤ x := fun x hx =>
          hp2_ge x (by rw [p2_eq]; simp [hx])
        have hseq1_snoc : seq1 = p1 ++ [L1] := hdrop1.symm
        have hseq2_snoc : seq2 = p2 ++ [L2] := hdrop2.symm
        have hseq1 : seq1 = a1 :: b1 :: (s1 ++ [L1]) := by
          rw [hseq1_snoc, p1_eq]; rfl
        have hseq2 : seq2 = a2 :: b2 :: (s2 ++ [L2]) := by
          rw [hseq2_snoc, p2_eq]; rfl
        let t1 := pure12Tree p1; let n1 := t1.numCarbons
        let t2 := pure12Tree p2; let n2 := t2.numCarbons
        have hn1 : n1 = p1.sum := pure12Tree_numCarbons (by rw [p1_eq]; simp) hp1_ge
        have hn2 : n2 = p2.sum := pure12Tree_numCarbons (by rw [p2_eq]; simp) hp2_ge
        have hlastL1 : lastNat (a1 :: b1 :: (s1 ++ [L1])) = L1 :=
          lastNat_append_singleton (a1 :: b1 :: s1) L1
        have hlastL2 : lastNat (a2 :: b2 :: (s2 ++ [L2])) = L2 :=
          lastNat_append_singleton (a2 :: b2 :: s2) L2
        have hlastT1 : (a1 :: b1 :: (s1 ++ [L1])).sum - L1 = n1 := by
          have hs : a1 :: b1 :: (s1 ++ [L1]) = p1 ++ [L1] := by rw [p1_eq]; rfl
          rw [hs, List.sum_append, hn1]; simp
        have hlastT2 : (a2 :: b2 :: (s2 ++ [L2])).sum - L2 = n2 := by
          have hs : a2 :: b2 :: (s2 ++ [L2]) = p2 ++ [L2] := by rw [p2_eq]; rfl
          rw [hs, List.sum_append, hn2]; simp
        obtain ⟨sh1_uniq, _, sh1_d1, sh1_arm, sh1_a1, sh1_a2, _, _⟩ :=
          pure12_shape_holds (s1 ++ [L1]) (hp1_ge a1 (by rw [p1_eq]; simp))
            (hp1_ge b1 (by rw [p1_eq]; simp))
            (fun x hx => by
              rcases List.mem_append.mp hx with h | h
              · exact hs1_ge x h
              · simp at h; omega)
        obtain ⟨sh2_uniq, _, _, sh2_arm, _, _, sh2_nbrs, _⟩ :=
          pure12_shape_holds (s2 ++ [L2]) (hp2_ge a2 (by rw [p2_eq]; simp))
            (hp2_ge b2 (by rw [p2_eq]; simp))
            (fun x hx => by
              rcases List.mem_append.mp hx with h | h
              · exact hs2_ge x h
              · simp at h; omega)
        rw [hlastL1, hlastT1, ← hseq1] at sh1_uniq sh1_d1 sh1_arm sh1_a1 sh1_a2
        rw [hlastL2, hlastT2, ← hseq2] at sh2_uniq sh2_arm sh2_nbrs
        have hnc_s1 : (pure12Tree seq1).numCarbons = n1 + L1 := by
          rw [hseq1_snoc, pure12Tree_snoc (by rw [p1_eq]; simp) hp1_ge,
              attachMonomerAt_numCarbons _ _ L1 true (by omega)]
        have hnc_s2 : (pure12Tree seq2).numCarbons = n2 + L2 := by
          rw [hseq2_snoc, pure12Tree_snoc (by rw [p2_eq]; simp) hp2_ge,
              attachMonomerAt_numCarbons _ _ L2 true (by omega)]
        -- 1. Unique leaf-adjacent tertiary vertex: iso.fwd n1 = n2
        have hfn : iso.fwd n1 = n2 := by
          have h1 : IsLeafAdjTert (pure12Tree seq1) n1 := (sh1_uniq n1).mpr rfl
          have h2 := iso_preserves_isLeafAdjTert hwf1 hwf2 iso h1
          exact (sh2_uniq (iso.fwd n1)).mp h2
        -- 2. Unique degree-1 neighbor of n1 / n2: iso.fwd (n1 + 1) = n2 + 1
        have hfm : iso.fwd (n1 + 1) = n2 + 1 := by
          have ha2 : areAdjacent (pure12Tree seq2).edges n2 (iso.fwd (n1 + 1)) := by
            have := (iso.preserves_adj n1 (n1 + 1) (by rw [hnc_s1]; omega) (by rw [hnc_s1]; omega)).mp sh1_a1
            rwa [hfn] at this
          have hd1 : (pure12Tree seq2).deg (iso.fwd (n1 + 1)) = 1 := by
            rw [← iso_preserves_deg hwf1 hwf2 iso (by rw [hnc_s1]; omega)]
            exact sh1_d1
          rcases sh2_nbrs (iso.fwd (n1 + 1)) ha2 with h_m | h_a2 | ⟨hnil, _⟩ | ⟨_, h_d2, _⟩
          · exact h_m
          · rw [h_a2] at hd1
            have h2 : (pure12Tree seq2).deg (n2 + 2) = 2 :=
              pendantArm_deg_eq_two sh2_arm (by omega)
            omega
          · simp at hnil
          · omega
        -- 3. Arm start n1 + 2 MUST map to n2 + 2
        have hfa : iso.fwd (n1 + 2) = n2 + 2 := by
          have ha2 : areAdjacent (pure12Tree seq2).edges n2 (iso.fwd (n1 + 2)) := by
            have := (iso.preserves_adj n1 (n1 + 2) (by rw [hnc_s1]; omega) (by rw [hnc_s1]; omega)).mp sh1_a2
            rwa [hfn] at this
          have hfwd_arm : IsPendantArm (pure12Tree seq2) n2 (iso.fwd (n1 + 2)) (L1 - 2) := by
            have := iso_preserves_pendantArm hwf1 hwf2 iso (by rw [hnc_s1]; omega) sh1_arm
            rwa [hfn] at this
          rcases sh2_nbrs (iso.fwd (n1 + 2)) ha2 with h_m | h_a2 | ⟨hnil, _⟩ | ⟨_, hd2_cur, u, hu_lt, hu_d3, hu_adj⟩
          · have h1 := iso.left_inv (n1 + 2) (by rw [hnc_s1]; omega)
            have h2 := iso.left_inv (n1 + 1) (by rw [hnc_s1]; omega)
            rw [h_m] at h1; rw [hfm] at h2; omega
          · exact h_a2
          · simp at hnil
          · obtain ⟨nxt, hne_n, hadj_n, kk, harm_rest⟩ :=
              pendantArm_step_exists hfwd_arm (by omega)
            have hu_ne : u ≠ n2 := by omega
            have hcur_lt : iso.fwd (n1 + 2) < (pure12Tree seq2).numCarbons := by
              rcases ha2 with hm | hm <;> (have ⟨_, h⟩ := wellFormed_edges_lt hwf2 _ hm; omega)
            have hn_eq : nxt = u :=
              unique_other_neighbor_of_deg2 hwf2 hcur_lt hd2_cur ha2.symm hadj_n hu_adj hne_n hu_ne
            rw [hn_eq] at harm_rest
            have := pendantArm_deg_le_two harm_rest
            omega
        -- 4. Hence L1 = L2
        have hL_eq : L1 = L2 := by
          have hfwd_arm : IsPendantArm (pure12Tree seq2) n2 (n2 + 2) (L1 - 2) := by
            have := iso_preserves_pendantArm hwf1 hwf2 iso (by rw [hnc_s1]; omega) sh1_arm
            rwa [hfn, hfa] at this
          have := pendantArm_unique hwf2 hfwd_arm sh2_arm
          omega
        -- 5. Hence n1 = n2 and iso.fwd maps [n1 + 2, n1 + L1) onto [n2 + 2, n2 + L2)
        have hn_eq : n1 = n2 := by have := iso.n_eq; omega
        have hch_arm : ∀ (px : List Nat) (Lx : Nat) (hpx : ∀ x ∈ px, 4 ≤ x) (hpx_ne : px ≠ [])
            (hLx : 4 ≤ Lx),
            (∀ j, j + 1 < Lx - 2 →
              areAdjacent (pure12Tree (px ++ [Lx])).edges
                ((pure12Tree px).numCarbons + 2 + j) ((pure12Tree px).numCarbons + 2 + j + 1)) ∧
            (∀ j, j + 1 < Lx - 2 →
              (pure12Tree (px ++ [Lx])).deg ((pure12Tree px).numCarbons + 2 + j) = 2) ∧
            areAdjacent (pure12Tree (px ++ [Lx])).edges
              (pure12Tree px).numCarbons ((pure12Tree px).numCarbons + 2) := by
          intro px Lx hpx hpx_ne hLx
          refine ⟨?_, ?_, ?_⟩
          · intro j hj
            rw [pure12Tree_snoc hpx_ne hpx]
            right; rw [attachMonomerAt_12_edges_exact _ _ Lx (by omega)]
            right; right; right; right; omega
          · intro j hj
            rw [pure12Tree_snoc hpx_ne hpx]
            rw [attachMonomerAt_deg _ true (pure12Tree_wellFormed hpx) (pure12Site_lt hpx_ne hpx) (by omega)]
            simp [show ¬ ((pure12Tree px).numCarbons + 2 + j < (pure12Tree px).numCarbons) by omega,
                  show (pure12Tree px).numCarbons + 2 + j ≠ (pure12Tree px).numCarbons by omega,
                  show (pure12Tree px).numCarbons + 2 + j ≠ (pure12Tree px).numCarbons + 1 by omega,
                  show (pure12Tree px).numCarbons + 2 + j < (pure12Tree px).numCarbons + Lx - 1 by omega]
          · rw [pure12Tree_snoc hpx_ne hpx]
            right; rw [attachMonomerAt_12_edges_exact _ _ Lx (by omega)]
            right; right; right; left; rfl
        obtain ⟨hca1_adj, hca1_deg, hca1_start⟩ := hch_arm p1 L1 hp1_ge (by rw [p1_eq]; simp) hL1
        obtain ⟨hca2_adj, hca2_deg, hca2_start⟩ := hch_arm p2 L2 hp2_ge (by rw [p2_eq]; simp) hL2
        have harm_map : ∀ j, j < L1 - 2 → iso.fwd (n1 + 2 + j) = n2 + 2 + j := by
          apply iso_pendantArm_linear_map hwf1 hwf2 iso (by rw [hnc_s1]; omega)
            (by rw [hnc_s1]; omega) (by rw [hnc_s2]; omega) (by rw [hnc_s2]; omega)
            hfn hfa (by omega)
          · intro j hj; rw [hseq1_snoc]; exact hca1_adj j hj
          · intro j hj; rw [hseq1_snoc]; exact hca1_deg j hj
          · intro j hj; rw [hseq2_snoc]; exact hca2_adj j (by omega)
          · intro j hj; rw [hseq2_snoc]; exact hca2_deg j (by omega)
          · rw [hseq1_snoc]; exact hca1_start
          · rw [hseq2_snoc]; exact hca2_start
          · omega
          · omega
        -- 6. Therefore iso.fwd restricts to [0, n1) ≃ [0, n2)
        have hfwd_ge_id : ∀ u, n1 ≤ u → u < n1 + L1 → n2 ≤ iso.fwd u := by
          intro u hu1 hu2
          by_cases h0 : u = n1; · rw [h0, hfn]; exact Nat.le_refl _
          by_cases h1 : u = n1 + 1; · rw [h1, hfm]; omega
          have hm := harm_map (u - (n1 + 2)) (by omega)
          rw [show n1 + 2 + (u - (n1 + 2)) = u by omega] at hm
          omega
        have hfwd_lt_old : ∀ u, u < n1 → iso.fwd u < n2 := by
          intro u hu
          by_cases hlt : iso.fwd u < n2; · exact hlt
          have hlt_tot : iso.fwd u < n2 + L2 := by have := iso.fwd_lt u (by rw [hnc_s1]; omega); omega
          by_cases h0 : iso.fwd u = n2
          · have h1 := iso.left_inv u (by rw [hnc_s1]; omega)
            have h2 := iso.left_inv n1 (by rw [hnc_s1]; omega)
            rw [h0] at h1; rw [hfn] at h2; omega
          by_cases h1 : iso.fwd u = n2 + 1
          · have h1' := iso.left_inv u (by rw [hnc_s1]; omega)
            have h2 := iso.left_inv (n1 + 1) (by rw [hnc_s1]; omega)
            rw [h1] at h1'; rw [hfm] at h2; omega
          have hj := harm_map (iso.fwd u - (n2 + 2)) (by omega)
          rw [show n2 + 2 + (iso.fwd u - (n2 + 2)) = iso.fwd u by omega] at hj
          have h1' := iso.left_inv u (by rw [hnc_s1]; omega)
          have hidx_lt : n1 + 2 + (iso.fwd u - (n2 + 2)) < (pure12Tree seq1).numCarbons := by
            have : n1 + 2 + (iso.fwd u - (n2 + 2)) < n1 + L1 := by omega
            omega
          have h2 := iso.left_inv (n1 + 2 + (iso.fwd u - (n2 + 2))) hidx_lt
          rw [hj] at h2; omega
        have hinv_lt_old : ∀ v, v < n2 → iso.inv v < n1 := by
          intro v hv
          by_cases hlt : iso.inv v < n1; · exact hlt
          have hlt_tot : iso.inv v < n1 + L1 := by have := iso.inv_lt v (by rw [hnc_s2]; omega); omega
          have hge := hfwd_ge_id (iso.inv v) (by omega) hlt_tot
          rw [iso.right_inv v (by rw [hnc_s2]; omega)] at hge
          omega
        have hold_adj : ∀ (px : List Nat) (Lx : Nat) (hpx : ∀ x ∈ px, 4 ≤ x) (hpx_ne : px ≠ [])
            (hLx : 4 ≤ Lx) (u v : Nat),
            u < (pure12Tree px).numCarbons → v < (pure12Tree px).numCarbons →
            (areAdjacent (pure12Tree (px ++ [Lx])).edges u v ↔ areAdjacent (pure12Tree px).edges u v) := by
          intro px Lx hpx hpx_ne hLx u v hu hv
          rw [pure12Tree_snoc hpx_ne hpx]
          exact pure12_old_adj_iff (pure12Tree px) (pure12Site px) Lx u v hu hv
        have hiso_prev : UnlabeledIso (pure12Tree p1) (pure12Tree p2) :=
          ⟨{ n_eq := hn_eq
             fwd := iso.fwd
             inv := iso.inv
             fwd_lt := hfwd_lt_old
             inv_lt := hinv_lt_old
             left_inv := fun u hu => iso.left_inv u (by have : u < n1 := hu; rw [hnc_s1]; omega)
             right_inv := fun v hv => iso.right_inv v (by have : v < n2 := hv; rw [hnc_s2]; omega)
             preserves_adj := fun u v hu hv => by
               have h1 := hold_adj p1 L1 hp1_ge (by rw [p1_eq]; simp) hL1 u v hu hv
               have h2 := hold_adj p2 L2 hp2_ge (by rw [p2_eq]; simp) hL2
                 (iso.fwd u) (iso.fwd v) (hfwd_lt_old u hu) (hfwd_lt_old v hv)
               have hu' : u < (pure12Tree seq1).numCarbons := by have : u < n1 := hu; omega
               have hv' : v < (pure12Tree seq1).numCarbons := by have : v < n1 := hv; omega
               have h3 := iso.preserves_adj u v hu' hv'
               rw [← hseq1_snoc] at h1
               rw [← hseq2_snoc] at h2
               exact h1.symm.trans (h3.trans h2) }⟩
        rcases ih p1 p2 hplen1 hplen2 (by omega) hp1_ge hp2_ge hiso_prev with
          heq | ⟨a, b, S, hp1_f, hp2_f⟩
        · left; rw [hseq1_snoc, hseq2_snoc, heq, hL_eq]
        · right
          refine ⟨a, b, S ++ [L1], ?_, ?_⟩
          · rw [hseq1_snoc, hp1_f]; rfl
          · rw [hseq2_snoc, hp2_f, hL_eq]; rfl

-- ---------------------------------------------------------------------------
-- Section 4: Main Theorem T1 (iff), Preimage ≤ 2, Uniqueness & Regressions
-- ---------------------------------------------------------------------------

/-- **Theorem T1 (Exact `iff` Classification for Pure 1,2-Insertion `M`)**:
    For any two valid ordered sequences `(a, b, S)` and `(a', b', S')` (all monomer lengths
    `≥ 4`), their hydrogenated carbon skeletons are isomorphic as unlabeled trees **iff**
    they are identical, or `S' = S` and `(a', b') = (b - 2, a + 2)` (with `b ≥ 6`). -/
theorem theorem_T1_iff {a b a' b' : Nat} {S S' : List Nat}
    (ha : 4 ≤ a) (hb : 4 ≤ b) (hS : ∀ x ∈ S, 4 ≤ x)
    (ha' : 4 ≤ a') (hb' : 4 ≤ b') (hS' : ∀ x ∈ S', 4 ≤ x) :
    UnlabeledIso (pure12Tree (a :: b :: S)) (pure12Tree (a' :: b' :: S')) ↔
      (a :: b :: S = a' :: b' :: S') ∨
      (S' = S ∧ a' = b - 2 ∧ b' = a + 2) := by
  have hge1 : ∀ x ∈ a :: b :: S, 4 ≤ x := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha
    · rcases List.mem_cons.mp hx' with rfl | hx''
      · exact hb
      · exact hS x hx''
  have hge2 : ∀ x ∈ a' :: b' :: S', 4 ≤ x := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha'
    · rcases List.mem_cons.mp hx' with rfl | hx''
      · exact hb'
      · exact hS' x hx''
  constructor
  · intro hiso
    have hwf1 := pure12Tree_wellFormed hge1
    have hwf2 := pure12Tree_wellFormed hge2
    have hn3_eq : (degCounts (pure12Tree (a :: b :: S))).n3 =
        (degCounts (pure12Tree (a' :: b' :: S'))).n3 :=
      congrArg DegCounts.n3 (iso_preserves_degCounts hwf1 hwf2 hiso)
    rw [pure12Tree_n3 (by simp) hge1, pure12Tree_n3 (by simp) hge2] at hn3_eq
    have hlen_eq : (a :: b :: S).length = (a' :: b' :: S').length := by
      simp at hn3_eq ⊢; omega
    rcases pure12_iso_imp (a :: b :: S).length (a :: b :: S) (a' :: b' :: S')
        rfl hlen_eq.symm (by simp) hge1 hge2 hiso with heq | ⟨x, y, T, h1, h2⟩
    · exact Or.inl heq
    · simp only [List.cons.injEq] at h1 h2
      obtain ⟨rfl, rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl, rfl⟩ := h2
      exact Or.inr ⟨rfl, rfl, rfl⟩
  · intro h
    rcases h with heq | ⟨rfl, rfl, rfl⟩
    · rw [heq]; exact UnlabeledIso_refl _
    · exact pure12_swap_init_iso ha (by omega) hS

/-- **Corollary T1a (Preimage Size ≤ 2)**:
    Every pure 1,2-insertion tree has at most two generating ordered sequences. -/
theorem theorem_T1_preimage_le_two {a b : Nat} {S seq : List Nat}
    (ha : 4 ≤ a) (hb : 4 ≤ b) (hS : ∀ x ∈ S, 4 ≤ x)
    (hlen : 2 ≤ seq.length) (hge : ∀ x ∈ seq, 4 ≤ x)
    (hiso : UnlabeledIso (pure12Tree (a :: b :: S)) (pure12Tree seq)) :
    seq = a :: b :: S ∨ seq = (b - 2) :: (a + 2) :: S := by
  match seq with
  | a' :: b' :: S' =>
    have ha' : 4 ≤ a' := hge a' (by simp)
    have hb' : 4 ≤ b' := hge b' (by simp)
    have hS' : ∀ x ∈ S', 4 ≤ x := fun x hx => hge x (by simp [hx])
    rcases (theorem_T1_iff ha hb hS ha' hb' hS').mp hiso with heq | ⟨rfl, rfl, rfl⟩
    · exact Or.inl heq.symm
    · exact Or.inr rfl
  | [] => simp at hlen
  | [_] => simp at hlen

/-- **Corollary T1b (Uniqueness Given Fixed Feedstock Multiset `F`)**:
    Once the feedstock multiset `F` is fixed (`seq1.Perm seq2`), the ordered pure
    1,2-insertion sequence generating a tree is **strictly unique**! -/
theorem theorem_T1_unique_given_feedstock {seq1 seq2 : List Nat}
    (hlen1 : 2 ≤ seq1.length)
    (hge1 : ∀ x ∈ seq1, 4 ≤ x) (hge2 : ∀ x ∈ seq2, 4 ≤ x)
    (hperm : seq1.Perm seq2)
    (hiso : UnlabeledIso (pure12Tree seq1) (pure12Tree seq2)) :
    seq1 = seq2 := by
  have hlen2 : 2 ≤ seq2.length := by rw [← hperm.length_eq]; exact hlen1
  match seq1, seq2 with
  | a :: b :: S, a' :: b' :: S' =>
    have ha : 4 ≤ a := hge1 a (by simp)
    have hb : 4 ≤ b := hge1 b (by simp)
    have hS : ∀ x ∈ S, 4 ≤ x := fun x hx => hge1 x (by simp [hx])
    have ha' : 4 ≤ a' := hge2 a' (by simp)
    have hb' : 4 ≤ b' := hge2 b' (by simp)
    have hS' : ∀ x ∈ S', 4 ≤ x := fun x hx => hge2 x (by simp [hx])
    rcases (theorem_T1_iff ha hb hS ha' hb' hS').mp hiso with heq | ⟨hS_eq, ha_eq, hb_eq⟩
    · exact heq
    · rw [hS_eq, ha_eq, hb_eq] at hperm ⊢
      have hpair : [a, b].Perm [b - 2, a + 2] := by
        have hperm' : (S ++ [a, b]).Perm (S ++ [b - 2, a + 2]) :=
          (List.perm_append_comm.trans hperm).trans List.perm_append_comm
        exact (List.perm_append_left_iff S).mp hperm'
      have hmem : a ∈ [b - 2, a + 2] := hpair.mem_iff.mp (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with hab | ha_eq'
      · have h1 : a = b - 2 := hab
        have h2 : b = a + 2 := by omega
        simp only [List.cons.injEq, and_true]
        exact ⟨h1, h2⟩
      · omega
  | [], _ => simp at hlen1
  | [_], _ => simp at hlen1
  | _, [] => simp at hlen2
  | _, [_] => simp at hlen2

-- ---------------------------------------------------------------------------
-- Section 5: Stage 1 / V2 Regression Witnesses
-- ---------------------------------------------------------------------------

/-- `VL-001` dual-source regression: `[8, 12]` and `[10, 10]` produce isomorphic `C20` trees. -/
theorem vl001_dual_source :
    UnlabeledIso (pure12Tree [8, 12]) (pure12Tree [10, 10]) :=
  (theorem_T1_iff (by omega) (by omega) (by simp) (by omega) (by omega) (by simp)).mpr
    (Or.inr ⟨rfl, by omega, by omega⟩)

/-- `VL-017` dual-source regression: `[8, 12, 10]` and `[10, 10, 10]` produce isomorphic `C30` trees. -/
theorem vl017_dual_source :
    UnlabeledIso (pure12Tree [8, 12, 10]) (pure12Tree [10, 10, 10]) :=
  (theorem_T1_iff (by omega) (by omega) (by simp) (by omega) (by omega) (by simp)).mpr
    (Or.inr ⟨rfl, by omega, by omega⟩)

/-- Fixed-point boundary regression: `(4, 6)` maps to `(6 - 2, 4 + 2) = (4, 6)`. -/
theorem fixed_point_4_6 :
    ([4, 6] : List Nat) = [6 - 2, 4 + 2] ∧
    UnlabeledIso (pure12Tree [4, 6]) (pure12Tree [6 - 2, 4 + 2]) :=
  ⟨rfl, UnlabeledIso_refl _⟩

end VeriChemV3T1
