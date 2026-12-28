import Core
import Polytope
import Catalysis
import SubPolytopes
import V3Rules
import V3TheoremT4
import V3TheoremT2
import V3CertsT3

namespace VeriChemV3Reverse

open VeriChemCore
open VeriChemPolytope
open VeriChemCatalysis
open VeriChemSubPolytopes
open VeriChemV3Rules
open VeriChemV3T4
open VeriChemV3T2
open VeriChemV3Certs

-- ---------------------------------------------------------------------------
-- Section 1: Active-site degree invariants (proving peel guard deg ≤ 2 is lossless)
-- ---------------------------------------------------------------------------

theorem initV3_metalSite_deg_le2_or_4 {reg : V3Regime} {mode : InitMode} {L0 : Nat}
    {F : List Nat} {s0 : V3State} (hinit : initV3 reg mode L0 F = some s0) :
    s0.tree.deg s0.metalSite ≤ 2 ∨ s0.tree.deg s0.metalSite = 4 :=
  Or.inl (initV3_invariants hinit).2.2.2.2.2.2.2.2.2

theorem initV3_M_metalSite_deg1 {mode : InitMode} {L0 : Nat} {F : List Nat} {s0 : V3State}
    (hinit : initV3 .M mode L0 F = some s0) : s0.tree.deg s0.metalSite = 1 := by
  unfold initV3 at hinit
  by_cases hbad : (L0 < 4 || F.any (fun x => x < 4)) = true
  · simp [hbad] at hinit
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hinit
  have hL0 : 4 ≤ L0 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad; omega
  cases mode with
  | init21 => simp at hinit
  | init12 =>
    cases hded : deductOne L0 F with
    | none => simp [hded] at hinit
    | some rem =>
      simp [hded] at hinit; subst hinit
      rw [linearChain_deg (by omega)]; simp

theorem stepV3_metalSite_deg_le2_or_4 {s s' : V3State} {op : V3Step}
    (hwf : s.tree.wellFormed = true)
    (hsite : s.metalSite < s.tree.numCarbons)
    (hinv : s.tree.deg s.metalSite ≤ 2 ∨ s.tree.deg s.metalSite = 4)
    (hstep : stepV3 s op = some s') :
    s'.tree.deg s'.metalSite ≤ 2 ∨ s'.tree.deg s'.metalSite = 4 := by
  unfold stepV3 at hstep
  split at hstep <;> try contradiction
  cases op with
  | hydrogenate =>
    dsimp only at hstep; split at hstep <;> try contradiction
    simp only [Option.some.injEq] at hstep; subst hstep; exact hinv
  | insert12 len =>
    dsimp only at hstep; split at hstep <;> try contradiction
    rename_i hbad
    have hlen : 4 ≤ len := by omega
    cases hded : deductOne len s.remainingF with
    | none => simp [hded] at hstep
    | some rem =>
      simp only [hded] at hstep
      split at hstep <;> try contradiction
      split at hstep <;> try contradiction
      simp only [Option.some.injEq] at hstep; subst hstep
      left; dsimp only
      rw [attachMonomerAt_deg s.tree true hwf hsite (by omega)]
      simp [show ¬(s.tree.numCarbons + 1 < s.tree.numCarbons) by omega]
  | insert21 len =>
    dsimp only at hstep; split at hstep <;> try contradiction
    rename_i hbad
    have hlen : 4 ≤ len := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad; omega
    cases hded : deductOne len s.remainingF with
    | none => simp [hded] at hstep
    | some rem =>
      simp only [hded] at hstep
      split at hstep <;> try contradiction
      simp only [Option.some.injEq] at hstep; subst hstep
      left; dsimp only
      rw [attachMonomerAt_deg s.tree false hwf hsite (by omega)]
      simp [show len ≠ 2 by omega, show ¬(s.tree.numCarbons + 1 < s.tree.numCarbons) by omega]
  | chainWalk u =>
    dsimp only at hstep
    split at hstep <;> try contradiction
    split at hstep <;> try contradiction
    split at hstep <;> try contradiction
    rename_i hdeg
    split at hstep <;> try contradiction
    simp only [Option.some.injEq] at hstep; subst hstep
    left; dsimp only; omega
  | coupleDimer L1 L2 =>
    dsimp only at hstep
    cases hreg : s.regime <;> simp [hreg] at hstep
    obtain ⟨⟨hL1, hL2⟩, hstep⟩ := hstep
    cases hded : deductTwo L1 L2 s.remainingF with
    | none => simp [hded] at hstep
    | some rem =>
      simp only [hded] at hstep
      split at hstep <;> try contradiction
      simp only [Option.some.injEq] at hstep; subst hstep
      right; dsimp only
      rw [coupleAt_deg s.tree _ s.metalSite s.tree.numCarbons hwf hsite (mixedDimer_wellFormed L1 L2)]
      simp [mixedDimer_deg_root (L1 := L1) (L2 := L2) (by omega) (by omega)]
  | coupleTrimer L1 L2 L3 =>
    dsimp only at hstep
    cases hreg : s.regime <;> simp [hreg] at hstep
    obtain ⟨⟨⟨hL1, hL2⟩, hL3⟩, hstep⟩ := hstep
    cases hded : deductThree L1 L2 L3 s.remainingF with
    | none => simp [hded] at hstep
    | some rem =>
      simp only [hded] at hstep
      split at hstep <;> try contradiction
      simp only [Option.some.injEq] at hstep; subst hstep
      right; dsimp only
      rw [coupleAt_deg s.tree _ s.metalSite s.tree.numCarbons hwf hsite (trimerQuat_wellFormed L1 L2 L3)]
      have hroot : (trimerQuatMacromonomer L1 L2 L3).deg 0 = 3 := by
        rw [trimerQuat_deg (by omega) (by omega) (by omega)]; simp
      simp [hroot]

theorem runV3_metalSite_deg_le2_or_4 {s s' : V3State} {steps : List V3Step}
    (hwf : s.tree.wellFormed = true)
    (hval : s.tree.ValidValence)
    (hsite : s.metalSite < s.tree.numCarbons)
    (hmono : 1 ≤ s.usedMonomers)
    (hinv : s.tree.deg s.metalSite ≤ 2 ∨ s.tree.deg s.metalSite = 4)
    (hrun : runV3 s steps = some s') :
    s'.tree.deg s'.metalSite ≤ 2 ∨ s'.tree.deg s'.metalSite = 4 := by
  induction steps generalizing s with
  | nil => simp [runV3] at hrun; subst hrun; exact hinv
  | cons op rest ih =>
    simp only [runV3] at hrun
    cases hst : stepV3 s op with
    | none => simp [hst] at hrun
    | some s1 =>
      simp only [hst] at hrun
      have ⟨h1, h2, h3, h4, _, _, _⟩ := stepV3_invariants hwf hval hsite hmono hst
      exact ih h1 h2 h3 h4 (stepV3_metalSite_deg_le2_or_4 hwf hsite hinv hst) hrun

theorem stepV3_metalSite_le2_of_le3 {s s' : V3State} {op : V3Step}
    (hwf : s.tree.wellFormed = true)
    (hsite : s.metalSite < s.tree.numCarbons)
    (hinv : s.tree.deg s.metalSite ≤ 2 ∨ s.tree.deg s.metalSite = 4)
    (hstep : stepV3 s op = some s')
    (hle3 : s'.tree.deg s'.metalSite ≤ 3) :
    s'.tree.deg s'.metalSite ≤ 2 := by
  rcases stepV3_metalSite_deg_le2_or_4 hwf hsite hinv hstep with h | h <;> omega

-- ---------------------------------------------------------------------------
-- Section 2: Unused-feedstock stripping (exact prefix reachability)
-- ---------------------------------------------------------------------------

theorem perm_append_right_cancel_rev {a b E : List Nat} (hp : (a ++ E).Perm (b ++ E)) :
    a.Perm b := by
  induction E generalizing a b with
  | nil => simpa using hp
  | cons x rest ih =>
    exact ih ((List.perm_cons x).mp (List.perm_middle.symm.trans (hp.trans List.perm_middle)))

theorem deductOne_strip_perm {L : Nat} {rem rem' rem0 E : List Nat}
    (hded : deductOne L rem = some rem')
    (hrem : rem.Perm (rem0 ++ E))
    (hsub : ∃ rem1, rem'.Perm (rem1 ++ E)) :
    ∃ rem0', deductOne L rem0 = some rem0' ∧ rem'.Perm (rem0' ++ E) := by
  obtain ⟨rem1, hrem'⟩ := hsub
  have hp : (rem0 ++ E).Perm (L :: (rem1 ++ E)) :=
    hrem.symm.trans ((deductOne_perm hded).trans (List.Perm.cons L hrem'))
  have hp' : (rem0 ++ E).Perm ((L :: rem1) ++ E) := by simpa using hp
  have hc : rem0.Perm (L :: rem1) := perm_append_right_cancel_rev hp'
  obtain ⟨rem0', h0⟩ := deductOne_of_mem (L := L) (hc.mem_iff.mpr (by simp))
  have hp0 : (L :: rem0').Perm (L :: rem1) := (deductOne_perm h0).symm.trans hc
  have h10 : rem1.Perm rem0' := (List.perm_cons L).mp hp0.symm
  exact ⟨rem0', h0, hrem'.trans (h10.append_right E)⟩

theorem deductTwo_strip_perm {L1 L2 : Nat} {rem rem' rem0 E : List Nat}
    (hded : deductTwo L1 L2 rem = some rem')
    (hrem : rem.Perm (rem0 ++ E))
    (hsub : ∃ rem1, rem'.Perm (rem1 ++ E)) :
    ∃ rem0', deductTwo L1 L2 rem0 = some rem0' ∧ rem'.Perm (rem0' ++ E) := by
  unfold deductTwo at hded ⊢
  cases h1 : deductOne L1 rem with
  | none => simp [h1] at hded
  | some r1 =>
    simp only [h1] at hded
    obtain ⟨rem1, hrem'⟩ := hsub
    have hr1_sub : ∃ u, r1.Perm (u ++ E) :=
      ⟨L2 :: rem1, by simpa using (deductOne_perm hded).trans (List.Perm.cons L2 hrem')⟩
    obtain ⟨r01, h01, hr1p⟩ := deductOne_strip_perm h1 hrem hr1_sub
    obtain ⟨r02, h02, hr2p⟩ := deductOne_strip_perm hded hr1p ⟨rem1, hrem'⟩
    exact ⟨r02, by simp [h01, h02], hr2p⟩

theorem deductThree_strip_perm {L1 L2 L3 : Nat} {rem rem' rem0 E : List Nat}
    (hded : deductThree L1 L2 L3 rem = some rem')
    (hrem : rem.Perm (rem0 ++ E))
    (hsub : ∃ rem1, rem'.Perm (rem1 ++ E)) :
    ∃ rem0', deductThree L1 L2 L3 rem0 = some rem0' ∧ rem'.Perm (rem0' ++ E) := by
  unfold deductThree at hded ⊢
  cases h1 : deductTwo L1 L2 rem with
  | none => simp [h1] at hded
  | some r2 =>
    simp only [h1] at hded
    obtain ⟨rem1, hrem'⟩ := hsub
    have hr2_sub : ∃ u, r2.Perm (u ++ E) :=
      ⟨L3 :: rem1, by simpa using (deductOne_perm hded).trans (List.Perm.cons L3 hrem')⟩
    obtain ⟨r02, h02, hr2p⟩ := deductTwo_strip_perm h1 hrem hr2_sub
    obtain ⟨r03, h03, hr3p⟩ := deductOne_strip_perm hded hr2p ⟨rem1, hrem'⟩
    exact ⟨r03, by simp [h02, h03], hr3p⟩

theorem stepV3_rem_sub {s s' : V3State} {op : V3Step} (hstep : stepV3 s op = some s') :
    ∃ used, s.remainingF.Perm (used ++ s'.remainingF) := by
  unfold stepV3 at hstep
  split at hstep <;> try contradiction
  cases op with
  | hydrogenate =>
    dsimp only at hstep; split at hstep <;> try contradiction
    simp only [Option.some.injEq] at hstep; subst hstep
    exact ⟨[], by simp⟩
  | insert12 len =>
    dsimp only at hstep; split at hstep <;> try contradiction
    cases hded : deductOne len s.remainingF with
    | none => simp [hded] at hstep
    | some rem =>
      simp only [hded] at hstep; split at hstep <;> try contradiction
      split at hstep <;> try contradiction
      simp only [Option.some.injEq] at hstep; subst hstep
      exact ⟨[len], by simpa using deductOne_perm hded⟩
  | insert21 len =>
    dsimp only at hstep; split at hstep <;> try contradiction
    cases hded : deductOne len s.remainingF with
    | none => simp [hded] at hstep
    | some rem =>
      simp only [hded] at hstep; split at hstep <;> try contradiction
      simp only [Option.some.injEq] at hstep; subst hstep
      exact ⟨[len], by simpa using deductOne_perm hded⟩
  | chainWalk u =>
    dsimp only at hstep; split at hstep <;> try contradiction
    split at hstep <;> try contradiction
    split at hstep <;> try contradiction
    split at hstep <;> try contradiction
    simp only [Option.some.injEq] at hstep; subst hstep
    exact ⟨[], by simp⟩
  | coupleDimer L1 L2 =>
    dsimp only at hstep; cases hreg : s.regime <;> simp [hreg] at hstep
    obtain ⟨_, hstep⟩ := hstep
    cases hded : deductTwo L1 L2 s.remainingF with
    | none => simp [hded] at hstep
    | some rem =>
      simp only [hded] at hstep; split at hstep <;> try contradiction
      simp only [Option.some.injEq] at hstep; subst hstep
      exact ⟨[L1, L2], by simpa using deductTwo_perm hded⟩
  | coupleTrimer L1 L2 L3 =>
    dsimp only at hstep; cases hreg : s.regime <;> simp [hreg] at hstep
    obtain ⟨_, hstep⟩ := hstep
    cases hded : deductThree L1 L2 L3 s.remainingF with
    | none => simp [hded] at hstep
    | some rem =>
      simp only [hded] at hstep; split at hstep <;> try contradiction
      simp only [Option.some.injEq] at hstep; subst hstep
      exact ⟨[L1, L2, L3], by simpa using deductThree_perm hded⟩

theorem runV3_rem_sub {s s' : V3State} {steps : List V3Step} (hrun : runV3 s steps = some s') :
    ∃ used, s.remainingF.Perm (used ++ s'.remainingF) := by
  induction steps generalizing s with
  | nil => simp [runV3] at hrun; subst hrun; exact ⟨[], by simp⟩
  | cons op rest ih =>
    simp only [runV3] at hrun
    cases hst : stepV3 s op with
    | none => simp [hst] at hrun
    | some s1 =>
      simp only [hst] at hrun
      obtain ⟨u1, h1⟩ := stepV3_rem_sub hst
      obtain ⟨u2, h2⟩ := ih hrun
      exact ⟨u1 ++ u2, by simpa [List.append_assoc] using h1.trans (h2.append_left u1)⟩

theorem stepV3_strip_unused {s s' : V3State} {op : V3Step} {rem0 E : List Nat}
    (hstep : stepV3 s op = some s')
    (hopen : s'.closed = false)
    (hrem : s.remainingF.Perm (rem0 ++ E))
    (hsub : ∃ rem1, s'.remainingF.Perm (rem1 ++ E)) :
    ∃ rem0', stepV3 { s with remainingF := rem0 } op = some { s' with remainingF := rem0' } ∧
             s'.remainingF.Perm (rem0' ++ E) := by
  unfold stepV3 at hstep ⊢
  by_cases hc : s.closed = true
  · simp [hc] at hstep
  simp only [hc, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
  cases op with
  | hydrogenate =>
    dsimp only at hstep; split at hstep <;> try contradiction
    simp only [Option.some.injEq] at hstep; subst hstep; simp at hopen
  | insert12 len =>
    dsimp only at hstep ⊢; split at hstep <;> try contradiction
    rename_i hl
    cases hded : deductOne len s.remainingF with
    | none => simp [hded] at hstep
    | some rem =>
      simp only [hded] at hstep
      split at hstep <;> try contradiction
      rename_i hd1
      split at hstep <;> try contradiction
      rename_i hd2
      simp only [Option.some.injEq] at hstep; subst hstep
      obtain ⟨rem0', h0, hp⟩ := deductOne_strip_perm hded hrem hsub
      exact ⟨rem0', by simp [hl, h0, hd1, hd2], hp⟩
  | insert21 len =>
    dsimp only at hstep ⊢; split at hstep <;> try contradiction
    rename_i hbad
    cases hded : deductOne len s.remainingF with
    | none => simp [hded] at hstep
    | some rem =>
      simp only [hded] at hstep
      split at hstep <;> try contradiction
      rename_i hd
      simp only [Option.some.injEq] at hstep; subst hstep
      obtain ⟨rem0', h0, hp⟩ := deductOne_strip_perm hded hrem hsub
      exact ⟨rem0', by simp [hbad, h0, hd], hp⟩
  | chainWalk u =>
    dsimp only at hstep ⊢
    split at hstep <;> try contradiction
    rename_i h1
    split at hstep <;> try contradiction
    rename_i h2
    split at hstep <;> try contradiction
    rename_i h3
    split at hstep <;> try contradiction
    rename_i h4
    simp only [Option.some.injEq] at hstep; subst hstep
    exact ⟨rem0, by simp [h1, h2, h3, h4], hrem⟩
  | coupleDimer L1 L2 =>
    dsimp only at hstep ⊢
    cases hreg : s.regime <;> simp [hreg] at hstep ⊢
    obtain ⟨⟨hL1, hL2⟩, hstep⟩ := hstep
    cases hded : deductTwo L1 L2 s.remainingF with
    | none => simp [hded] at hstep
    | some rem =>
      simp only [hded] at hstep
      split at hstep <;> try contradiction
      rename_i hsd
      simp only [Option.some.injEq] at hstep; subst hstep
      obtain ⟨rem0', h0, hp⟩ := deductTwo_strip_perm hded hrem hsub
      exact ⟨rem0', by simp [hL1, hL2, h0, hsd], hp⟩
  | coupleTrimer L1 L2 L3 =>
    dsimp only at hstep ⊢
    cases hreg : s.regime <;> simp [hreg] at hstep ⊢
    obtain ⟨⟨⟨hL1, hL2⟩, hL3⟩, hstep⟩ := hstep
    cases hded : deductThree L1 L2 L3 s.remainingF with
    | none => simp [hded] at hstep
    | some rem =>
      simp only [hded] at hstep
      split at hstep <;> try contradiction
      rename_i hsd
      simp only [Option.some.injEq] at hstep; subst hstep
      obtain ⟨rem0', h0, hp⟩ := deductThree_strip_perm hded hrem hsub
      exact ⟨rem0', by simp [hL1, hL2, hL3, h0, hsd], hp⟩

theorem stepV3_closed_mono {s s' : V3State} {op : V3Step}
    (hstep : stepV3 s op = some s') :
    s'.closed = false → s.closed = false := by
  unfold stepV3 at hstep
  by_cases hc : s.closed = true
  · simp [hc] at hstep
  · cases hsc : s.closed <;> simp_all

theorem runV3_closed_mono {s s' : V3State} {steps : List V3Step}
    (hrun : runV3 s steps = some s') (hopen : s'.closed = false) :
    s.closed = false := by
  induction steps generalizing s with
  | nil => simp [runV3] at hrun; subst hrun; exact hopen
  | cons op rest ih =>
    simp only [runV3] at hrun
    cases hst : stepV3 s op with
    | none => simp [hst] at hrun
    | some s1 =>
      simp only [hst] at hrun
      exact stepV3_closed_mono hst (ih hrun)

theorem runV3_strip_unused {s s' : V3State} {steps : List V3Step} {rem0 E : List Nat}
    (hrun : runV3 s steps = some s')
    (hopen : s'.closed = false)
    (hrem : s.remainingF.Perm (rem0 ++ E))
    (hrem' : s'.remainingF.Perm E) :
    runV3 { s with remainingF := rem0 } steps = some { s' with remainingF := [] } := by
  induction steps generalizing s rem0 with
  | nil =>
    simp [runV3] at hrun; subst hrun
    have : rem0 = [] := by
      have hp : (rem0 ++ E).Perm ([] ++ E) := hrem.symm.trans (by simpa using hrem')
      exact List.Perm.eq_nil (perm_append_right_cancel_rev hp)
    subst this; rfl
  | cons op rest ih =>
    simp only [runV3] at hrun ⊢
    cases hst : stepV3 s op with
    | none => simp [hst] at hrun
    | some s1 =>
      simp only [hst] at hrun
      have hopen1 : s1.closed = false := runV3_closed_mono hrun hopen
      obtain ⟨used2, hu2⟩ := runV3_rem_sub hrun
      have hsub1 : ∃ u, s1.remainingF.Perm (u ++ E) :=
        ⟨used2, hu2.trans (hrem'.append_left used2)⟩
      obtain ⟨rem0', hst0, hrem1⟩ := stepV3_strip_unused hst hopen1 hrem hsub1
      rw [hst0]
      exact ih hrun hrem1

theorem initV3_strip_unused_perm {reg : V3Regime} {mode : InitMode} {L0 : Nat}
    {F F_prev E : List Nat} {s0 : V3State}
    (hinit : initV3 reg mode L0 F = some s0)
    (hF : F.Perm (F_prev ++ E))
    (hsub : ∃ rem0, s0.remainingF.Perm (rem0 ++ E)) :
    ∃ rem0, initV3 reg mode L0 F_prev = some { s0 with remainingF := rem0 } ∧
            s0.remainingF.Perm (rem0 ++ E) := by
  unfold initV3 at hinit ⊢
  by_cases hbad : (L0 < 4 || F.any (fun x => x < 4)) = true
  · simp [hbad] at hinit
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hinit
  have hbad_prev : (L0 < 4 || F_prev.any (fun x => x < 4)) = false := by
    simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, not_or, not_exists] at hbad
    rw [Bool.or_eq_false_iff]
    refine ⟨by simp [hbad.1], ?_⟩
    rw [List.any_eq_false]
    intro x hx
    have hxF : x ∈ F := hF.mem_iff.mpr (List.mem_append_left E hx)
    simp only [decide_eq_true_eq]
    by_cases hlt : x < 4
    · exact absurd ⟨hxF, hlt⟩ (hbad.2 x)
    · simp [hlt]
  simp only [hbad_prev, Bool.false_eq_true, ↓reduceIte]
  cases reg <;> cases mode <;> simp at hinit ⊢
  all_goals
    cases hded : deductOne L0 F with
    | none => simp [hded] at hinit
    | some rem =>
      simp [hded] at hinit; subst hinit
      obtain ⟨rem0, h0, hp⟩ := deductOne_strip_perm hded hF hsub
      exact ⟨rem0, by simp [h0], hp⟩

-- ---------------------------------------------------------------------------
-- Section 3: Reverse-peeling relation, completeness & closed-set soundness
-- ---------------------------------------------------------------------------

/-- One reverse-peeling step matching the exact 4 growth operators of `v3.0-frozen`. -/
def RevPeelStep (reg : V3Regime) (G : CarbonTree) (F : List Nat)
    (P : CarbonTree) (F_prev : List Nat) : Prop :=
  (∃ u L, u < P.numCarbons ∧ 4 ≤ L ∧
    (if reg == .M then P.deg u = 1 else P.deg u ≤ 2) ∧
    F.Perm (L :: F_prev) ∧ UnlabeledIso (attachMonomerAt P u L true) G) ∨
  (reg ≠ .M ∧ ∃ u L, u < P.numCarbons ∧ 4 ≤ L ∧ P.deg u ≤ 2 ∧
    F.Perm (L :: F_prev) ∧ UnlabeledIso (attachMonomerAt P u L false) G) ∨
  (reg = .Q ∧ ∃ u L1 L2, u < P.numCarbons ∧ 4 ≤ L1 ∧ 4 ≤ L2 ∧ P.deg u ≤ 2 ∧
    F.Perm (L1 :: L2 :: F_prev) ∧ UnlabeledIso (coupleAt P u (mixedDimer L1 L2)) G) ∨
  (reg = .Q ∧ ∃ u L1 L2 L3, u < P.numCarbons ∧ 4 ≤ L1 ∧ 4 ≤ L2 ∧ 4 ≤ L3 ∧ P.deg u ≤ 2 ∧
    F.Perm (L1 :: L2 :: L3 :: F_prev) ∧
    UnlabeledIso (coupleAt P u (trimerQuatMacromonomer L1 L2 L3)) G)

def isGrowthOp : V3Step → Bool
  | .insert12 _ => true
  | .insert21 _ => true
  | .coupleDimer _ _ => true
  | .coupleTrimer _ _ _ => true
  | .chainWalk _ => false
  | .hydrogenate => false

theorem stepV3_non_growth_preserves {s s' : V3State} {op : V3Step}
    (hng : isGrowthOp op = false) (hstep : stepV3 s op = some s') :
    s'.tree = s.tree ∧ s'.remainingF = s.remainingF := by
  unfold stepV3 at hstep
  split at hstep <;> try contradiction
  cases op with
  | hydrogenate =>
    dsimp only at hstep; split at hstep <;> try contradiction
    simp only [Option.some.injEq] at hstep; subst hstep; exact ⟨rfl, rfl⟩
  | chainWalk u =>
    dsimp only at hstep; split at hstep <;> try contradiction
    split at hstep <;> try contradiction
    split at hstep <;> try contradiction
    split at hstep <;> try contradiction
    simp only [Option.some.injEq] at hstep; subst hstep; exact ⟨rfl, rfl⟩
  | insert12 _ => simp [isGrowthOp] at hng
  | insert21 _ => simp [isGrowthOp] at hng
  | coupleDimer _ _ => simp [isGrowthOp] at hng
  | coupleTrimer _ _ _ => simp [isGrowthOp] at hng

theorem runV3_no_growth_preserves {s s' : V3State} {steps : List V3Step}
    (hng : ∀ op ∈ steps, isGrowthOp op = false) (hrun : runV3 s steps = some s') :
    s'.tree = s.tree ∧ s'.remainingF = s.remainingF := by
  induction steps generalizing s with
  | nil => simp [runV3] at hrun; subst hrun; exact ⟨rfl, rfl⟩
  | cons op rest ih =>
    simp only [runV3] at hrun
    cases hst : stepV3 s op with
    | none => simp [hst] at hrun
    | some s1 =>
      simp only [hst] at hrun
      have ⟨ht1, hr1⟩ := stepV3_non_growth_preserves (hng op (by simp)) hst
      have ⟨ht2, hr2⟩ := ih (fun x hx => hng x (List.mem_cons_of_mem _ hx)) hrun
      exact ⟨ht2.trans ht1, hr2.trans hr1⟩

theorem runV3_split_last_growth {s0 s : V3State} {steps : List V3Step}
    (hrun : runV3 s0 steps = some s) :
    (s.tree = s0.tree ∧ s.remainingF = s0.remainingF) ∨
    ∃ pref op suff s_prev s_mid,
      steps = pref ++ op :: suff ∧
      isGrowthOp op = true ∧
      runV3 s0 pref = some s_prev ∧
      stepV3 s_prev op = some s_mid ∧
      runV3 s_mid suff = some s ∧
      s.tree = s_mid.tree ∧
      s.remainingF = s_mid.remainingF := by
  induction steps generalizing s0 with
  | nil => simp [runV3] at hrun; subst hrun; exact Or.inl ⟨rfl, rfl⟩
  | cons op rest ih =>
    simp only [runV3] at hrun
    cases hst : stepV3 s0 op with
    | none => simp [hst] at hrun
    | some s1 =>
      simp only [hst] at hrun
      rcases ih hrun with ⟨ht, hr⟩ | ⟨pref, op', suff, sp, sm, heq, hg, hp, hm, hs, htt, hrr⟩
      · cases hgo : isGrowthOp op with
        | true =>
          exact Or.inr ⟨[], op, rest, s0, s1, rfl, hgo, rfl, hst, hrun, ht, hr⟩
        | false =>
          have ⟨ht1, hr1⟩ := stepV3_non_growth_preserves hgo hst
          exact Or.inl ⟨ht.trans ht1, hr.trans hr1⟩
      · exact Or.inr ⟨op :: pref, op', suff, sp, sm, by simp [heq], hg,
          by simp [runV3, hst, hp], hm, hs, htt, hrr⟩

/-- Base case (`|F| = 1`): every reachable tree under `v3.0-frozen` is isomorphic to a linear chain. -/
theorem theorem_T3_reverse_peel_base {reg : V3Regime} {F : List Nat} {G : CarbonTree}
    (hlen : F.length = 1) (hreach : ReachableV3 reg F G) :
    ∃ L0, F = [L0] ∧ 4 ≤ L0 ∧ UnlabeledIso (linearChain L0) G := by
  obtain ⟨mode, L0, steps, s0, s, hinit, hrun, _, hrem, hiso⟩ := hreach
  have ⟨_, _, _, _, _, _, _, hm_eq, hrem_ge, _⟩ := initV3_invariants hinit
  have hs0_rem_nil : s0.remainingF = [] := by
    have ⟨_, _, _, hused_eq, _, _, _, hm_eq, _, _⟩ := initV3_invariants hinit
    have : s0.remainingF.length = 0 := by omega
    exact List.eq_nil_of_length_eq_zero this
  have hs_tree : s.tree = s0.tree := by
    rcases runV3_split_last_growth hrun with ⟨ht, _⟩ | ⟨_, op, _, sp, sm, _, hg, hp, hst, _, _, _⟩
    · exact ht
    · obtain ⟨_, hsub⟩ := runV3_rem_sub hp
      rw [hs0_rem_nil] at hsub
      have hsp_nil : sp.remainingF = [] := by
        have := hsub.length_eq
        simp at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      unfold stepV3 at hst; split at hst <;> try contradiction
      cases op <;> simp [isGrowthOp] at hg
      all_goals
        dsimp only at hst
        try (cases hrr : sp.regime <;> simp [hrr] at hst)
        all_goals
          simp [hsp_nil, deductOne, deductTwo, deductThree] at hst
  have ⟨hF_eq, hL0_ge, hs0_tree⟩ : F = [L0] ∧ 4 ≤ L0 ∧ s0.tree = linearChain L0 := by
    unfold initV3 at hinit
    by_cases hbad : (L0 < 4 || F.any (fun x => x < 4)) = true
    · simp [hbad] at hinit
    simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hinit
    have hL0 : 4 ≤ L0 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad; omega
    cases reg <;> cases mode <;> simp at hinit
    all_goals
      cases hded : deductOne L0 F with
      | none => simp [hded] at hinit
      | some rem =>
        simp [hded] at hinit; subst hinit
        simp only at hs0_rem_nil; subst hs0_rem_nil
        have hp := deductOne_perm hded
        exact ⟨List.Perm.eq_singleton hp, hL0, rfl⟩
  rw [hs_tree, hs0_tree] at hiso
  exact ⟨L0, hF_eq, hL0_ge, hiso⟩

/-- **Reverse-Peeling Completeness Theorem (T3d)**:
    Every reachable target `G` with `|F| ≥ 2` admits a strictly smaller reachable parent
    `(P, F_prev)` (`|F_prev| < |F|`, `P.wellFormed = true`) connected to `G` by one of the
    four `RevPeelStep` operators — proving that exhaustive reverse peeling over valid active
    sites (`deg(u) ≤ 2`, or `deg(u) = 1` under `M`) is 100% lossless in ALL regimes `M, W, W_adj, Q`. -/
theorem theorem_T3_reverse_peel_complete {reg : V3Regime} {F : List Nat} {G : CarbonTree}
    (hlen : 2 ≤ F.length) (hreach : ReachableV3 reg F G) :
    ∃ P F_prev,
      P.wellFormed = true ∧
      F_prev.length < F.length ∧
      ReachableV3 reg F_prev P ∧
      RevPeelStep reg G F P F_prev := by
  obtain ⟨mode, L0, steps, s0, s, hinit, hrun, hcl, hrem, hiso⟩ := hreach
  have ⟨hwf0, hval0, hsite0, hmono0, hreg0, _, hsum0, hm0, _, hd0⟩ := initV3_invariants hinit
  have hinv0 : s0.tree.deg s0.metalSite ≤ 2 ∨ s0.tree.deg s0.metalSite = 4 := Or.inl hd0
  rcases runV3_split_last_growth hrun with ⟨_, hrem_eq⟩ | ⟨pref, op, suff, sp, sm, _, hg, hp, hst, hsuff, htree_eq, hrem_eq⟩
  · -- Impossible: |F| ≥ 2 implies |s0.remainingF| ≥ 1, contradicting s.remainingF = []
    have : s0.remainingF.length = 0 := by rw [← hrem_eq, hrem]; rfl
    omega
  · have ⟨hwfP, hvalP, hsiteP, hmonoP, hregP, _, hmP⟩ :=
      runV3_invariants hwf0 hval0 hsite0 (by omega) hp
    have hinvP : sp.tree.deg sp.metalSite ≤ 2 ∨ sp.tree.deg sp.metalSite = 4 :=
      runV3_metalSite_deg_le2_or_4 hwf0 hval0 hsite0 (by omega) hinv0 hp
    have hsm_rem : sm.remainingF = [] := by rw [← hrem_eq, hrem]
    have hsm_iso : UnlabeledIso sm.tree G := by rwa [← htree_eq]
    have hsp_open : sp.closed = false := by
      unfold stepV3 at hst
      by_cases hc : sp.closed = true
      · simp [hc] at hst
      · cases h : sp.closed <;> simp_all
    obtain ⟨used0, hused0⟩ := runV3_rem_sub hp
    have hF_perm0 : F.Perm (L0 :: s0.remainingF) := by
      unfold initV3 at hinit
      by_cases hbad : (L0 < 4 || F.any (fun x => x < 4)) = true
      · simp [hbad] at hinit
      simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hinit
      cases reg <;> cases mode <;> simp at hinit
      all_goals
        cases hded : deductOne L0 F with
        | none => simp [hded] at hinit
        | some rem => simp [hded] at hinit; subst hinit; exact deductOne_perm hded
    -- Helper: build prefix ReachableV3 reg F_prev sp.tree given F.Perm (E ++ F_prev) and sp.remainingF.Perm E
    have mk_prev : ∀ (E : List Nat), 0 < E.length → sp.remainingF.Perm E →
        ∃ F_prev, F.Perm (E ++ F_prev) ∧ F_prev.length < F.length ∧
                  ReachableV3 reg F_prev sp.tree := by
      intro E hEpos hspE
      let F_prev := L0 :: used0
      have hF_split : F.Perm (F_prev ++ E) := by
        have h2 := hused0.trans (hspE.append_left used0)
        exact (hF_perm0.trans (List.Perm.cons L0 h2)).trans (by simp [F_prev])
      have hs0_sub : ∃ rem0, s0.remainingF.Perm (rem0 ++ E) :=
        ⟨used0, hused0.trans (hspE.append_left used0)⟩
      obtain ⟨rem0, hinit_p, hrem0_p⟩ := initV3_strip_unused_perm hinit hF_split hs0_sub
      have hrun_p : runV3 { s0 with remainingF := rem0 } pref =
          some { sp with remainingF := [] } :=
        runV3_strip_unused hp hsp_open hrem0_p hspE
      have hcl_p : stepV3 { sp with remainingF := [] } .hydrogenate =
          some { sp with remainingF := [], closed := true } := by
        simp [stepV3, hsp_open]
      have hlen_lt : F_prev.length < F.length := by
        have := hF_split.length_eq
        simp at this
        omega
      exact ⟨F_prev, hF_split.trans List.perm_append_comm, hlen_lt,
        mode, L0, pref ++ [.hydrogenate],
        { s0 with remainingF := rem0 },
        { sp with remainingF := [], closed := true },
        hinit_p, runV3_append hrun_p (by simp [runV3, hcl_p]), rfl, rfl, UnlabeledIso_refl _⟩
    -- Now case split on the growth op `op`
    unfold stepV3 at hst
    simp only [hsp_open, Bool.false_eq_true, ↓reduceIte] at hst
    cases op with
    | hydrogenate => simp [isGrowthOp] at hg
    | chainWalk _ => simp [isGrowthOp] at hg
    | insert12 L =>
      dsimp only at hst; split at hst <;> try contradiction
      rename_i hLbad; have hL : 4 ≤ L := by omega
      cases hded : deductOne L sp.remainingF with
      | none => simp [hded] at hst
      | some rem =>
        simp only [hded] at hst
        split at hst <;> try contradiction
        rename_i hd2
        split at hst <;> try contradiction
        rename_i hdM
        simp only [Option.some.injEq] at hst; subst hst
        dsimp only at hsm_rem; subst hsm_rem
        have hspE : sp.remainingF.Perm [L] := deductOne_perm hded
        obtain ⟨F_prev, hFp, hlt, hreachP⟩ := mk_prev [L] (by simp) hspE
        have hdeg_cond : (if reg == .M then sp.tree.deg sp.metalSite = 1 else sp.tree.deg sp.metalSite ≤ 2) := by
          cases hreg : reg with
          | M =>
            have : sp.regime = .M := hregP.trans hreg0 |>.trans hreg
            simp only [this, beq_self_eq_true, Bool.true_and, bne_iff_ne, ne_eq, Decidable.not_not] at hdM
            simpa using hdM
          | W => simp; omega
          | W_adj => simp; omega
          | Q => simp; omega
        exact ⟨sp.tree, F_prev, hwfP, hlt, hreachP, Or.inl ⟨sp.metalSite, L, hsiteP, hL, hdeg_cond, by simpa using hFp, hsm_iso⟩⟩
    | insert21 L =>
      dsimp only at hst; split at hst <;> try contradiction
      rename_i hbad
      have ⟨hneM_s, hL⟩ : sp.regime ≠ .M ∧ 4 ≤ L := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbad
        exact ⟨hbad.1, by omega⟩
      have hneM : reg ≠ .M := by intro h; exact hneM_s ((hregP.trans hreg0).trans h)
      cases hded : deductOne L sp.remainingF with
      | none => simp [hded] at hst
      | some rem =>
        simp only [hded] at hst
        split at hst <;> try contradiction
        rename_i hd2
        simp only [Option.some.injEq] at hst; subst hst
        dsimp only at hsm_rem; subst hsm_rem
        have hspE : sp.remainingF.Perm [L] := deductOne_perm hded
        obtain ⟨F_prev, hFp, hlt, hreachP⟩ := mk_prev [L] (by simp) hspE
        exact ⟨sp.tree, F_prev, hwfP, hlt, hreachP, Or.inr (Or.inl ⟨hneM, sp.metalSite, L, hsiteP, hL, by omega, by simpa using hFp, hsm_iso⟩)⟩
    | coupleDimer L1 L2 =>
      dsimp only at hst
      cases hreg_s : sp.regime <;> simp [hreg_s] at hst
      have hregQ : reg = .Q := by rw [← hreg0, ← hregP, hreg_s]
      obtain ⟨⟨hL1, hL2⟩, hst⟩ := hst
      cases hded : deductTwo L1 L2 sp.remainingF with
      | none => simp [hded] at hst
      | some rem =>
        simp only [hded] at hst
        split at hst <;> try contradiction
        rename_i hsd
        simp only [Option.some.injEq] at hst; subst hst
        dsimp only at hsm_rem; subst hsm_rem
        have hsd3 : sp.tree.deg sp.metalSite ≤ 3 := by simp only [not_or] at hsd; omega
        have hdeg2 : sp.tree.deg sp.metalSite ≤ 2 := by rcases hinvP with h | h <;> omega
        have hspE : sp.remainingF.Perm [L1, L2] := deductTwo_perm hded
        obtain ⟨F_prev, hFp, hlt, hreachP⟩ := mk_prev [L1, L2] (by simp) hspE
        exact ⟨sp.tree, F_prev, hwfP, hlt, hreachP,
          Or.inr (Or.inr (Or.inl ⟨hregQ, sp.metalSite, L1, L2, hsiteP, hL1, hL2, hdeg2, by simpa using hFp, hsm_iso⟩))⟩
    | coupleTrimer L1 L2 L3 =>
      dsimp only at hst
      cases hreg_s : sp.regime <;> simp [hreg_s] at hst
      have hregQ : reg = .Q := by rw [← hreg0, ← hregP, hreg_s]
      obtain ⟨⟨⟨hL1, hL2⟩, hL3⟩, hst⟩ := hst
      cases hded : deductThree L1 L2 L3 sp.remainingF with
      | none => simp [hded] at hst
      | some rem =>
        simp only [hded] at hst
        split at hst <;> try contradiction
        rename_i hsd
        simp only [Option.some.injEq] at hst; subst hst
        dsimp only at hsm_rem; subst hsm_rem
        have hsd3 : sp.tree.deg sp.metalSite ≤ 3 := by simp only [not_or] at hsd; omega
        have hdeg2 : sp.tree.deg sp.metalSite ≤ 2 := by rcases hinvP with h | h <;> omega
        have hspE : sp.remainingF.Perm [L1, L2, L3] := deductThree_perm hded
        obtain ⟨F_prev, hFp, hlt, hreachP⟩ := mk_prev [L1, L2, L3] (by simp) hspE
        exact ⟨sp.tree, F_prev, hwfP, hlt, hreachP,
          Or.inr (Or.inr (Or.inr ⟨hregQ, sp.metalSite, L1, L2, L3, hsiteP, hL1, hL2, hL3, hdeg2, by simpa using hFp, hsm_iso⟩))⟩

/-- Permutation invariance of `ReachableV3` in feedstock multiset `F`. -/
theorem reachableV3_perm_feedstock {reg : V3Regime} {F1 F2 : List Nat} {G : CarbonTree}
    (hp : F1.Perm F2) : ReachableV3 reg F1 G → ReachableV3 reg F2 G := by
  intro ⟨mode, L0, steps, s0, s, hinit, hrun, hcl, hrem, hiso⟩
  have hbad_eq : (L0 < 4 || F1.any (fun x => x < 4)) = (L0 < 4 || F2.any (fun x => x < 4)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro (h | ⟨x, hx, hl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x, hp.mem_iff.mp hx, hl⟩
    · rintro (h | ⟨x, hx, hl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x, hp.mem_iff.mpr hx, hl⟩
  have hinit2 : ∃ rem2, initV3 reg mode L0 F2 = some { s0 with remainingF := rem2 } ∧
      s0.remainingF.Perm rem2 := by
    unfold initV3 at hinit ⊢
    rw [← hbad_eq]
    by_cases hbad : (L0 < 4 || F1.any (fun x => x < 4)) = true
    · simp [hbad] at hinit
    simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hinit ⊢
    cases reg <;> cases mode <;> simp at hinit ⊢
    all_goals
      cases hded : deductOne L0 F1 with
      | none => simp [hded] at hinit
      | some r1 =>
        simp [hded] at hinit; subst hinit
        obtain ⟨r2, h2, hrp⟩ := deductOne_of_perm hp hded
        exact ⟨r2, by simp [h2], hrp⟩
  obtain ⟨rem2, hinit', hrp0⟩ := hinit2
  have hrun_perm : ∀ {a b : V3State} {xs : List V3Step} {rb : List Nat},
      runV3 a xs = some b → a.remainingF.Perm rb →
      ∃ rb', runV3 { a with remainingF := rb } xs = some { b with remainingF := rb' } ∧
             b.remainingF.Perm rb' := by
    intro a b xs
    induction xs generalizing a with
    | nil =>
      intro rb hr hp0; simp [runV3] at hr; subst hr; exact ⟨rb, rfl, hp0⟩
    | cons op rest ih =>
      intro rb hr hp0
      simp only [runV3] at hr ⊢
      cases hs : stepV3 a op with
      | none => simp [hs] at hr
      | some a1 =>
        simp only [hs] at hr
        have hopen : a1.closed = false ∨ rest = [] := by
          cases hcl1 : a1.closed with
          | false => exact Or.inl rfl
          | true =>
            cases rest with
            | nil => exact Or.inr rfl
            | cons op2 r2 =>
              simp [runV3, stepV3, hcl1] at hr
        -- Simple single-step perm transport
        have hst_p : ∃ r1, stepV3 { a with remainingF := rb } op =
            some { a1 with remainingF := r1 } ∧ a1.remainingF.Perm r1 := by
          unfold stepV3 at hs ⊢
          by_cases hc : a.closed = true
          · simp [hc] at hs
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at hs ⊢
          cases op with
          | hydrogenate =>
            dsimp only at hs; split at hs <;> try contradiction
            rename_i he; simp only [Option.some.injEq] at hs; subst hs
            have hrb : rb = [] := List.Perm.eq_nil (by simpa [List.isEmpty_iff.mp he] using hp0.symm)
            exact ⟨rb, by simp [hrb], by simpa [hrb] using hp0⟩
          | insert12 len =>
            dsimp only at hs ⊢; split at hs <;> try contradiction
            rename_i hl
            cases hd : deductOne len a.remainingF with
            | none => simp [hd] at hs
            | some r' =>
              simp only [hd] at hs; split at hs <;> try contradiction
              rename_i hd1; split at hs <;> try contradiction
              rename_i hd2; simp only [Option.some.injEq] at hs; subst hs
              obtain ⟨r1, h1, hr1⟩ := deductOne_of_perm hp0 hd
              exact ⟨r1, by simp [hl, h1, hd1, hd2], hr1⟩
          | insert21 len =>
            dsimp only at hs ⊢; split at hs <;> try contradiction
            rename_i hb
            cases hd : deductOne len a.remainingF with
            | none => simp [hd] at hs
            | some r' =>
              simp only [hd] at hs; split at hs <;> try contradiction
              rename_i hd1; simp only [Option.some.injEq] at hs; subst hs
              obtain ⟨r1, h1, hr1⟩ := deductOne_of_perm hp0 hd
              exact ⟨r1, by simp [hb, h1, hd1], hr1⟩
          | chainWalk u =>
            dsimp only at hs ⊢; split at hs <;> try contradiction
            rename_i h1; split at hs <;> try contradiction
            rename_i h2; split at hs <;> try contradiction
            rename_i h3; split at hs <;> try contradiction
            rename_i h4; simp only [Option.some.injEq] at hs; subst hs
            exact ⟨rb, by simp [h1, h2, h3, h4], hp0⟩
          | coupleDimer L1 L2 =>
            dsimp only at hs ⊢; cases hrr : a.regime <;> simp [hrr] at hs ⊢
            obtain ⟨⟨h1, h2⟩, hs⟩ := hs
            cases hd : deductTwo L1 L2 a.remainingF with
            | none => simp [hd] at hs
            | some r' =>
              simp only [hd] at hs; split at hs <;> try contradiction
              rename_i hsd; simp only [Option.some.injEq] at hs; subst hs
              have ⟨r1, hd1, hr1⟩ : ∃ r1, deductTwo L1 L2 rb = some r1 ∧ r'.Perm r1 := by
                unfold deductTwo at hd ⊢
                cases ha1 : deductOne L1 a.remainingF with
                | none => simp [ha1] at hd
                | some rm =>
                  simp only [ha1] at hd
                  obtain ⟨rm2, hm2, hmp⟩ := deductOne_of_perm hp0 ha1
                  obtain ⟨r1, hr2, h1p⟩ := deductOne_of_perm hmp hd
                  exact ⟨r1, by simp [hm2, hr2], h1p⟩
              exact ⟨r1, by simp [h1, h2, hd1, hsd], hr1⟩
          | coupleTrimer L1 L2 L3 =>
            dsimp only at hs ⊢; cases hrr : a.regime <;> simp [hrr] at hs ⊢
            obtain ⟨⟨⟨h1, h2⟩, h3⟩, hs⟩ := hs
            cases hd : deductThree L1 L2 L3 a.remainingF with
            | none => simp [hd] at hs
            | some r' =>
              simp only [hd] at hs; split at hs <;> try contradiction
              rename_i hsd; simp only [Option.some.injEq] at hs; subst hs
              have ⟨r1, hd1, hr1⟩ : ∃ r1, deductThree L1 L2 L3 rb = some r1 ∧ r'.Perm r1 := by
                unfold deductThree deductTwo at hd ⊢
                cases ha1 : deductOne L1 a.remainingF with
                | none => simp [ha1] at hd
                | some rm1 =>
                  simp only [ha1] at hd
                  cases ha2 : deductOne L2 rm1 with
                  | none => simp [ha2] at hd
                  | some rm2 =>
                    simp only [ha2] at hd
                    obtain ⟨rm1', hm1, hp1⟩ := deductOne_of_perm hp0 ha1
                    obtain ⟨rm2', hm2, hp2⟩ := deductOne_of_perm hp1 ha2
                    obtain ⟨r1, hr2, h1p⟩ := deductOne_of_perm hp2 hd
                    exact ⟨r1, by simp [hm1, hm2, hr2], h1p⟩
              exact ⟨r1, by simp [h1, h2, h3, hd1, hsd], hr1⟩
        obtain ⟨r1, hst1, hrp1⟩ := hst_p
        rw [hst1]
        exact ih hr hrp1
  obtain ⟨rem', hrun', hrp'⟩ := hrun_perm hrun hrp0
  have hrem'_nil : rem' = [] := List.Perm.eq_nil (by simpa [hrem] using hrp'.symm)
  exact ⟨mode, L0, steps, { s0 with remainingF := rem2 }, { s with remainingF := rem' },
    hinit', hrun', hcl, hrem'_nil, hiso⟩

theorem revPeelStep_transport {reg : V3Regime} {G1 G2 : CarbonTree} {F1 F2 : List Nat}
    {P : CarbonTree} {F_prev : List Nat}
    (hG : UnlabeledIso G1 G2) (hF : F1.Perm F2)
    (hstep : RevPeelStep reg G1 F1 P F_prev) :
    RevPeelStep reg G2 F2 P F_prev := by
  rcases hstep with ⟨u, L, hu, hL, hd, hp, hi⟩ |
                    ⟨hne, u, L, hu, hL, hd, hp, hi⟩ |
                    ⟨hQ, u, L1, L2, hu, h1, h2, hd, hp, hi⟩ |
                    ⟨hQ, u, L1, L2, L3, hu, h1, h2, h3, hd, hp, hi⟩
  · exact Or.inl ⟨u, L, hu, hL, hd, hF.symm.trans hp, UnlabeledIso_trans hi hG⟩
  · exact Or.inr (Or.inl ⟨hne, u, L, hu, hL, hd, hF.symm.trans hp, UnlabeledIso_trans hi hG⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hQ, u, L1, L2, hu, h1, h2, hd, hF.symm.trans hp, UnlabeledIso_trans hi hG⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hQ, u, L1, L2, L3, hu, h1, h2, h3, hd, hF.symm.trans hp, UnlabeledIso_trans hi hG⟩))

/-- **Soundness of Reverse Closed-Set Negative Certificates (T3e)**:
    If a finite set `S` of `(tree, feedstock)` pairs covers `(G, F)` up to unlabeled isomorphism
    and multiset permutation, and every entry in `S` is either refuted (short-neg / base case)
    or closed under all valid `RevPeelStep` predecessors, then `¬ ReachableV3 reg F G`. -/
theorem theorem_T3_reverse_closed_set_sound {reg : V3Regime}
    (S : List (CarbonTree × List Nat))
    (hclosed : ∀ entry ∈ S,
      (entry.2.length ≤ 1 → ¬ ReachableV3 reg entry.2 entry.1) ∧
      (2 ≤ entry.2.length →
        (¬ ReachableV3 reg entry.2 entry.1) ∨
        (∀ P F_prev, P.wellFormed = true → F_prev.length < entry.2.length →
          RevPeelStep reg entry.1 entry.2 P F_prev →
          (F_prev.length ≤ 1 → ¬ ReachableV3 reg F_prev P) ∧
          (2 ≤ F_prev.length → ∃ q ∈ S, UnlabeledIso q.1 P ∧ q.2.Perm F_prev)))) :
    ∀ k G F, F.length = k →
      (∃ p ∈ S, UnlabeledIso p.1 G ∧ p.2.Perm F) →
      ¬ ReachableV3 reg F G := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro G F hFk ⟨p, hpS, hpG, hpF⟩ hreach
    have hp_reach : ReachableV3 reg p.2 p.1 :=
      (reachableV3_relabel_invariant hpG).mpr (reachableV3_perm_feedstock hpF.symm hreach)
    have hcl_p := hclosed p hpS
    by_cases hle1 : p.2.length ≤ 1
    · exact hcl_p.1 hle1 hp_reach
    · have hge2 : 2 ≤ p.2.length := by omega
      rcases hcl_p.2 hge2 with hneg | hsucc
      · exact hneg hp_reach
      · obtain ⟨P, F_prev, hwfP, hltP, hreachP, hpeel⟩ :=
          theorem_T3_reverse_peel_complete hge2 hp_reach
        have hres := hsucc P F_prev hwfP hltP hpeel
        by_cases hp1 : F_prev.length ≤ 1
        · exact hres.1 hp1 hreachP
        · have hp2 : 2 ≤ F_prev.length := by omega
          have hlt_k : F_prev.length < k := by
            have := hpF.length_eq; omega
          exact ih F_prev.length hlt_k P F_prev rfl (hres.2 hp2) hreachP

-- ---------------------------------------------------------------------------
-- Section 4: Concrete D22h (D3-A12, C40 quaternary Q \ W) Dual-Witness Theorem
-- ---------------------------------------------------------------------------

/-- Concrete C40 quaternary carbon tree `D22h` (11-methyl-11,13-dioctyltricosane;
    `n4 = 1`, `m44 = 0`, `degCounts = (5, 33, 1, 1)`). -/
def tree_D22h : CarbonTree :=
  coupleAt (attachMonomerAt (linearChain 10) 0 10 true) 11 (mixedDimer 10 10)

/-- Route 1 (4 steps): `init12(10) -> insert12(10) -> coupleDimer(10,10) -> hydrogenate`. -/
def cert_D22h_route1 : V3PosCert where
  regime := .Q
  initMode := .init12
  initLen := 10
  feedstock := [10, 10, 10, 10]
  steps := [.insert12 10, .coupleDimer 10 10, .hydrogenate]
  target := tree_D22h
  bij := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
          20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]

/-- Route 2 (5 steps, archived in `results/v3/d3_certificates.jsonl`):
    `init12(10) -> coupleDimer(10,10) -> chainWalk(1) -> insert21(10) -> hydrogenate`. -/
def cert_D22h_route2 : V3PosCert where
  regime := .Q
  initMode := .init12
  initLen := 10
  feedstock := [10, 10, 10, 10]
  steps := [.coupleDimer 10 10, .chainWalk 1, .insert21 10, .hydrogenate]
  target := tree_D22h
  bij := [11, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
          30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

/-- **Concrete `D22h` (`D3-A12`) Dual-Witness Theorem**:
    Two strictly distinct `Q` traces both realize the exact same quaternary C40 skeleton
    `11-methyl-11,13-dioctyltricosane` (`T4` uniquely fixes counts `(i,d,t)=(1,1,0)`, NOT order),
    while `W` cannot reach `tree_D22h` because `n4 = 1`. -/
theorem d22h_distinct_Q_witnesses :
    cert_D22h_route1.steps ≠ cert_D22h_route2.steps ∧
    verifyPosCert cert_D22h_route1 = true ∧
    verifyPosCert cert_D22h_route2 = true ∧
    ReachableV3 .Q [10, 10, 10, 10] tree_D22h ∧
    ¬ ReachableV3 .W [10, 10, 10, 10] tree_D22h := by
  have hv1 : verifyPosCert cert_D22h_route1 = true := rfl
  have hv2 : verifyPosCert cert_D22h_route2 = true := rfl
  refine ⟨by decide, hv1, hv2, verifyPosCert_sound hv1, ?_⟩
  intro hW
  have hn4 := reachableV3_MW_no_quat (Or.inr (Or.inr rfl))
    (by intro x hx; simp at hx; omega) (rfl : tree_D22h.wellFormed = true) hW
  have hpos : 0 < (degCounts tree_D22h).n4 := by decide
  omega

/-- **Post-Exhaustion Walk Elimination Theorem (T3f)**:
    Once `remainingF = []` in an open state, no growth step can fire along any suffix of
    transitions, so every closing continuation leaves `tree` unchanged and immediate
    `hydrogenate` closes the identical tree directly. -/
theorem theorem_T3_post_exhaustion_walk_eliminable {s s' : V3State} {steps : List V3Step}
    (hopen : s.closed = false) (hrem : s.remainingF = [])
    (hrun : runV3 s steps = some s') :
    s'.tree = s.tree ∧ stepV3 s .hydrogenate = some { s with closed := true } := by
  refine ⟨?_, by simp [stepV3, hopen, hrem]⟩
  rcases runV3_split_last_growth hrun with ⟨ht, _⟩ | ⟨_, op, _, sp, sm, _, hg, hp, hst, _, _, _⟩
  · exact ht
  · obtain ⟨_, hsub⟩ := runV3_rem_sub hp
    rw [hrem] at hsub
    have hsp_nil : sp.remainingF = [] := by
      have hlen := hsub.length_eq
      simp at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    unfold stepV3 at hst
    split at hst <;> try contradiction
    cases op <;> simp [isGrowthOp] at hg
    all_goals
      dsimp only at hst
      try (cases hrr : sp.regime <;> simp [hrr] at hst)
      all_goals
        simp [hsp_nil, deductOne, deductTwo, deductThree] at hst

end VeriChemV3Reverse
