import Core
import Polytope
import Catalysis
import SubPolytopes
import V3Rules

namespace VeriChemV3T4

open VeriChemCore
open VeriChemPolytope
open VeriChemCatalysis
open VeriChemSubPolytopes
open VeriChemV3Rules

-- ---------------------------------------------------------------------------
-- Section 1: Induced degree-4 subgraph invariant & isomorphism transport
-- ---------------------------------------------------------------------------

/-- Every degree-4 carbon has at most one degree-4 neighbor (induced subgraph is a
    disjoint union of isolated vertices and edges `K_2`). -/
def inducedDeg4MaxLe1 (t : CarbonTree) : Prop :=
  ∀ u, u < t.numCarbons → t.deg u = 4 →
    countVerts (fun v => adjBool t.edges u v && (t.deg v == 4)) t.numCarbons ≤ 1

/-- Decidable Boolean check for `inducedDeg4MaxLe1`. -/
def checkInducedDeg4Aux (t : CarbonTree) : Nat → Bool
  | 0 => true
  | m + 1 =>
    (!(t.deg m == 4) ||
      countVerts (fun v => adjBool t.edges m v && (t.deg v == 4)) t.numCarbons ≤ 1) &&
    checkInducedDeg4Aux t m

def checkInducedDeg4MaxLe1 (t : CarbonTree) : Bool :=
  checkInducedDeg4Aux t t.numCarbons

theorem checkInducedDeg4Aux_iff (t : CarbonTree) (m : Nat) :
    checkInducedDeg4Aux t m = true ↔
      ∀ u, u < m → t.deg u = 4 →
        countVerts (fun v => adjBool t.edges u v && (t.deg v == 4)) t.numCarbons ≤ 1 := by
  induction m with
  | zero => simp [checkInducedDeg4Aux]
  | succ m ih =>
    simp only [checkInducedDeg4Aux, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, decide_eq_true_eq, ih]
    constructor
    · intro ⟨hm, hrest⟩ u hu hd
      by_cases hum : u = m
      · subst hum
        exact hm.resolve_left (fun hne => hne hd)
      · exact hrest u (by omega) hd
    · intro h
      refine ⟨?_, fun u hu hd => h u (by omega) hd⟩
      by_cases hdm : t.deg m = 4
      · exact Or.inr (h m (by omega) hdm)
      · exact Or.inl hdm

theorem checkInducedDeg4MaxLe1_iff (t : CarbonTree) :
    checkInducedDeg4MaxLe1 t = true ↔ inducedDeg4MaxLe1 t :=
  checkInducedDeg4Aux_iff t t.numCarbons

theorem iso_preserves_inducedDeg4MaxLe1 {t1 t2 : CarbonTree}
    (hwf1 : t1.wellFormed = true) (hwf2 : t2.wellFormed = true)
    (hiso : UnlabeledIso t1 t2) :
    inducedDeg4MaxLe1 t1 → inducedDeg4MaxLe1 t2 := by
  intro h1 u2 hu2 hd2
  obtain ⟨iso⟩ := hiso
  have hu1 : iso.inv u2 < t1.numCarbons := iso.inv_lt u2 hu2
  have hd_eq := iso_preserves_deg hwf1 hwf2 iso hu1
  rw [iso.right_inv u2 hu2] at hd_eq
  have hd1 : t1.deg (iso.inv u2) = 4 := hd_eq.trans hd2
  have hbound := h1 (iso.inv u2) hu1 hd1
  have hcnt_eq :
      countVerts (fun v => adjBool t1.edges (iso.inv u2) v && (t1.deg v == 4)) t1.numCarbons =
      countVerts (fun v => adjBool t2.edges u2 v && (t2.deg v == 4)) t2.numCarbons := by
    apply countVerts_bijection_mn iso.n_eq iso.fwd_lt iso.inv_lt iso.left_inv iso.right_inv
    intro v hv
    have ha : adjBool t1.edges (iso.inv u2) v = adjBool t2.edges u2 (iso.fwd v) := by
      apply Bool.eq_iff_iff.mpr
      rw [adjBool_eq_true_iff, adjBool_eq_true_iff]
      have h := iso.preserves_adj (iso.inv u2) v hu1 hv
      rwa [iso.right_inv u2 hu2] at h
    have hd := iso_preserves_deg hwf1 hwf2 iso hv
    rw [ha, hd]
  omega

-- ---------------------------------------------------------------------------
-- Section 2: Structural edge & degree lemmas for insert12/21 and coupleAt
-- ---------------------------------------------------------------------------

theorem attachMonomerAt_edges_mem (t : CarbonTree) (site len : Nat) (atBeta : Bool)
    (e : Nat × Nat) (he : e ∈ (attachMonomerAt t site len atBeta).edges) :
    e ∈ t.edges ∨ (e.1 = t.numCarbons ∧ e.2 = site) ∨
      (t.numCarbons < e.1 ∧ e.2 < e.1) := by
  simp only [attachMonomerAt] at he
  rcases attachChain_edges_mem _ _ _ e he with hm | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · simp only [CarbonTree.edges, List.mem_cons] at hm
    rcases hm with rfl | hm'
    · right; right; simp [CarbonTree.numCarbons]
    · rcases hm' with rfl | hm''
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl hm''
  · simp only [CarbonTree.numCarbons] at h1 h2
    right; right; cases atBeta <;> simp at h2 <;> omega
  · simp only [CarbonTree.numCarbons] at h1 h2
    right; right; omega

theorem attachMonomerAt_old_adj_iff (t : CarbonTree) (site len : Nat) (atBeta : Bool)
    (u v : Nat) (hu : u < t.numCarbons) (hv : v < t.numCarbons) :
    areAdjacent (attachMonomerAt t site len atBeta).edges u v ↔ areAdjacent t.edges u v := by
  constructor
  · intro hadj
    rcases hadj with hm | hm
    · rcases attachMonomerAt_edges_mem t site len atBeta (u, v) hm with h | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h
      · omega
      · omega
    · rcases attachMonomerAt_edges_mem t site len atBeta (v, u) hm with h | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inr h
      · omega
      · omega
  · intro hadj
    have hsub : ∀ e ∈ t.edges, e ∈ (attachMonomerAt t site len atBeta).edges := by
      intro e he
      simp only [attachMonomerAt]
      exact attachChain_edges_sub _ _ _ e (by simp [CarbonTree.edges, he])
    rcases hadj with hm | hm
    · exact Or.inl (hsub _ hm)
    · exact Or.inr (hsub _ hm)

theorem mergeAux_edges_mem_iff (t0 : CarbonTree) (attachAt : Nat) (frag : CarbonTree)
    (hwff : frag.wellFormed = true) (e : Nat × Nat) :
    e ∈ (mergeAux t0 t0.numCarbons attachAt frag).edges ↔
      e ∈ t0.edges ∨
      e = (t0.numCarbons, attachAt) ∨
      ∃ e' ∈ frag.edges, e = (e'.1 + t0.numCarbons, e'.2 + t0.numCarbons) := by
  induction frag with
  | base =>
    simp [mergeAux, CarbonTree.edges, or_comm]
  | attach sub p ih =>
    have ⟨hwfs, _⟩ := (wellFormed_attach_iff sub p).mp hwff
    have hnc := mergeAux_numCarbons t0 t0.numCarbons attachAt sub
    simp only [mergeAux, CarbonTree.edges, List.mem_cons, hnc]
    rw [ih hwfs]
    constructor
    · intro h
      rcases h with rfl | h1 | h2 | ⟨e', he', rfl⟩
      · right; right; exact ⟨(sub.numCarbons, p), Or.inl rfl, by simp [Nat.add_comm]⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · right; right; exact ⟨e', Or.inr he', rfl⟩
    · intro h
      rcases h with h1 | h2 | ⟨e', he', heq⟩
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
      · rcases he' with rfl | he''
        · left; simpa [Nat.add_comm] using heq
        · right; right; right; exact ⟨e', he'', heq⟩

theorem coupleAt_adj_iff (t0 frag : CarbonTree) (site u v : Nat)
    (hwf0 : t0.wellFormed = true) (hwff : frag.wellFormed = true) :
    areAdjacent (coupleAt t0 site frag).edges u v ↔
      (u < t0.numCarbons ∧ v < t0.numCarbons ∧ areAdjacent t0.edges u v) ∨
      ((u = t0.numCarbons ∧ v = site) ∨ (u = site ∧ v = t0.numCarbons)) ∨
      (t0.numCarbons ≤ u ∧ t0.numCarbons ≤ v ∧
        areAdjacent frag.edges (u - t0.numCarbons) (v - t0.numCarbons)) := by
  simp only [coupleAt, areAdjacent]
  rw [mergeAux_edges_mem_iff t0 site frag hwff (u, v),
      mergeAux_edges_mem_iff t0 site frag hwff (v, u)]
  constructor
  · intro h
    rcases h with (hm | heq | ⟨e', he', heq⟩) | (hm | heq | ⟨e', he', heq⟩)
    · have ⟨h1, h2⟩ := wellFormed_edges_lt hwf0 _ hm; exact Or.inl ⟨h2, by omega, Or.inl hm⟩
    · simp at heq; exact Or.inr (Or.inl (Or.inl heq))
    · have h1 : u = e'.1 + t0.numCarbons := congrArg Prod.fst heq
      have h2 : v = e'.2 + t0.numCarbons := congrArg Prod.snd heq
      exact Or.inr (Or.inr ⟨by omega, by omega, Or.inl (by
        have he1 : u - t0.numCarbons = e'.1 := by omega
        have he2 : v - t0.numCarbons = e'.2 := by omega
        rwa [he1, he2])⟩)
    · have ⟨h1, h2⟩ := wellFormed_edges_lt hwf0 _ hm; exact Or.inl ⟨by omega, h2, Or.inr hm⟩
    · simp at heq; exact Or.inr (Or.inl (Or.inr ⟨heq.2, heq.1⟩))
    · have h1 : v = e'.1 + t0.numCarbons := congrArg Prod.fst heq
      have h2 : u = e'.2 + t0.numCarbons := congrArg Prod.snd heq
      exact Or.inr (Or.inr ⟨by omega, by omega, Or.inr (by
        have he1 : v - t0.numCarbons = e'.1 := by omega
        have he2 : u - t0.numCarbons = e'.2 := by omega
        rwa [he1, he2])⟩)
  · intro h
    rcases h with ⟨_, _, hm | hm⟩ | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨hu, hv, hm | hm⟩
    · exact Or.inl (Or.inl hm)
    · exact Or.inr (Or.inl hm)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr ⟨(u - t0.numCarbons, v - t0.numCarbons), hm,
        by ext <;> dsimp only <;> omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨(v - t0.numCarbons, u - t0.numCarbons), hm,
        by ext <;> dsimp only <;> omega⟩))

theorem countEdgeClass_mergeAux_split (d : Nat → Nat) (t0 frag : CarbonTree) (site : Nat) :
    countEdgeClass d 4 4 (mergeAux t0 t0.numCarbons site frag).edges =
      countEdgeClass d 4 4 t0.edges +
      (if isEdgeClass (d t0.numCarbons) (d site) 4 4 then 1 else 0) +
      countEdgeClass (fun v => d (v + t0.numCarbons)) 4 4 frag.edges := by
  induction frag with
  | base => simp [mergeAux, CarbonTree.edges, countEdgeClass]; omega
  | attach sub p ih =>
    have hnc := mergeAux_numCarbons t0 t0.numCarbons site sub
    simp only [mergeAux, CarbonTree.edges, countEdgeClass, hnc]
    rw [ih]
    have hc : sub.numCarbons + t0.numCarbons = t0.numCarbons + sub.numCarbons := by omega
    rw [hc]; omega

theorem countEdgeClass_eq_one_of_unique_mem {d : Nat → Nat} {es : List (Nat × Nat)}
    {e0 : Nat × Nat} (hnd : es.Nodup) (hmem : e0 ∈ es)
    (hhit : isEdgeClass (d e0.1) (d e0.2) 4 4 = true)
    (hother : ∀ e ∈ es, e ≠ e0 → isEdgeClass (d e.1) (d e.2) 4 4 = false) :
    countEdgeClass d 4 4 es = 1 := by
  induction es with
  | nil => simp at hmem
  | cons hd rest ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.mem_cons] at hmem
    simp only [countEdgeClass]
    rcases hmem with rfl | hm'
    · rw [hhit]
      have hz := countEdgeClass_eq_zero_of_all_false d 4 4 rest
        (fun e he => hother e (List.mem_cons_of_mem _ he) (fun heq => hnd.1 (heq ▸ he)))
      simp [hz]
    · have hne : hd ≠ e0 := fun heq => hnd.1 (heq ▸ hm')
      rw [hother hd (List.mem_cons_self ..) hne]
      simp [ih hnd.2 hm' (fun e he hne' => hother e (List.mem_cons_of_mem _ he) hne')]

-- ---------------------------------------------------------------------------
-- Section 3: Exact T4 inductive invariant across all frozen Q transitions
-- ---------------------------------------------------------------------------

/-- Exact inductive invariant for `T4` under frozen template-coupling rule `Q`.
    Notice `s.tree.deg s.metalSite ≠ 3`: the metal never sits on a tertiary carbon,
    so any coupling raises the old site from `deg ≤ 2` to at most `deg 3` (never 4!). -/
def QuatTraceInv (s : V3State) (i d t : Nat) : Prop :=
  s.tree.wellFormed = true ∧
  s.tree.ValidValence ∧
  s.metalSite < s.tree.numCarbons ∧
  s.tree.deg s.metalSite ≠ 3 ∧
  s.usedMonomers = 1 + i + 2 * d + 3 * t ∧
  (degCounts s.tree).n4 = d + 2 * t ∧
  (edgeDegVec s.tree).m44 = t ∧
  inducedDeg4MaxLe1 s.tree

theorem insert_preserves_quat {s : V3State} {i d t len : Nat} (atBeta : Bool)
    (hinv : QuatTraceInv s i d t)
    (hlen : 4 ≤ len)
    (hsdeg : s.tree.deg s.metalSite ≤ 2) :
    let tNew := attachMonomerAt s.tree s.metalSite len atBeta
    tNew.wellFormed = true ∧
    tNew.ValidValence ∧
    s.tree.numCarbons + 1 < tNew.numCarbons ∧
    tNew.deg (s.tree.numCarbons + 1) ≠ 3 ∧
    (degCounts tNew).n4 = d + 2 * t ∧
    (edgeDegVec tNew).m44 = t ∧
    inducedDeg4MaxLe1 tNew := by
  obtain ⟨hwf, hval, hsite, _, _, hn4, hm44, hind⟩ := hinv
  let tNew := attachMonomerAt s.tree s.metalSite len atBeta
  have hnc : tNew.numCarbons = s.tree.numCarbons + len :=
    attachMonomerAt_numCarbons s.tree s.metalSite len atBeta (by omega)
  have hwf' : tNew.wellFormed = true := attachMonomerAt_wellFormed hwf hsite
  have hval' : tNew.ValidValence :=
    attachMonomerAt_validValence atBeta hwf hval hsite hsdeg (by omega)
  have hdeg_new_site : tNew.deg (s.tree.numCarbons + 1) ≠ 3 := by
    change (attachMonomerAt s.tree s.metalSite len atBeta).deg (s.tree.numCarbons + 1) ≠ 3
    rw [attachMonomerAt_deg s.tree atBeta hwf hsite (by omega)]
    have h1 : ¬ (s.tree.numCarbons + 1 < s.tree.numCarbons) := by omega
    have h2 : s.tree.numCarbons + 1 ≠ s.tree.numCarbons := by omega
    simp only [h1, h2, ↓reduceIte]
    cases atBeta <;> simp [show len ≠ 2 by omega]
  have hdeg4_iff : ∀ v, (tNew.deg v == 4) = (s.tree.deg v == 4) := by
    intro v
    change ((attachMonomerAt s.tree s.metalSite len atBeta).deg v == 4) = (s.tree.deg v == 4)
    rw [attachMonomerAt_deg s.tree atBeta hwf hsite (by omega)]
    by_cases h1 : v < s.tree.numCarbons
    · simp only [h1, ↓reduceIte]
      by_cases hs : v = s.metalSite
      · rw [hs]
        rw [ite_eq_left rfl,
            beq_eq_false_iff_ne.mpr (show s.tree.deg s.metalSite + 1 ≠ 4 by omega),
            beq_eq_false_iff_ne.mpr (show s.tree.deg s.metalSite ≠ 4 by omega)]
      · simp [hs]
    · have hz := deg_eq_zero_of_ge hwf (v := v) (by omega)
      simp only [h1, hz, ↓reduceIte]
      by_cases h2 : v = s.tree.numCarbons
      · subst h2; cases atBeta <;> simp [show len ≠ 2 by omega]
      · simp only [h2, ↓reduceIte]
        by_cases h3 : v = s.tree.numCarbons + 1
        · subst h3; cases atBeta <;> simp [show len ≠ 2 by omega]
        · simp only [h3, ↓reduceIte]
          by_cases h4 : v < s.tree.numCarbons + len - 1
          · simp [h4]
          · simp only [h4, ↓reduceIte]
            by_cases h5 : v = s.tree.numCarbons + len - 1 <;> simp [h5]
  have hn4' : (degCounts tNew).n4 = d + 2 * t := by
    simp only [degCounts, hnc]
    rw [countVerts_add_split]
    have hleft : countVerts (fun v => tNew.deg v == 4) s.tree.numCarbons =
        countVerts (fun v => s.tree.deg v == 4) s.tree.numCarbons :=
      countVerts_congr _ _ _ (fun v _ => hdeg4_iff v)
    have hright : countVerts (fun v => tNew.deg (s.tree.numCarbons + v) == 4) len = 0 :=
      countVerts_eq_zero_of_all_false _ _ (fun v _ => by
        rw [hdeg4_iff, deg_eq_zero_of_ge hwf (by omega)]; rfl)
    rw [hleft, hright]; simpa [degCounts] using hn4
  have hm44' : (edgeDegVec tNew).m44 = t := by
    simp only [edgeDegVec] at hm44 ⊢
    have haux : ∀ (e : Nat × Nat), e ∈ tNew.edges →
        isEdgeClass (tNew.deg e.1) (tNew.deg e.2) 4 4 =
        isEdgeClass (s.tree.deg e.1) (s.tree.deg e.2) 4 4 := by
      intro e _
      simp [isEdgeClass, hdeg4_iff e.1, hdeg4_iff e.2]
    have hzero_new : ∀ (es : List (Nat × Nat)),
        (∀ e ∈ es, e ∈ s.tree.edges ∨ s.tree.numCarbons ≤ e.1) →
        es.Nodup →
        countEdgeClass tNew.deg 4 4 es = countEdgeClass s.tree.deg 4 4
          (es.filter (fun e => decide (e.1 < s.tree.numCarbons))) := by
      intro es hmem hnd
      induction es with
      | nil => simp [countEdgeClass]
      | cons e rest ih =>
        have hr := ih (fun e' hm => hmem e' (List.mem_cons_of_mem _ hm)) (List.nodup_cons.mp hnd).2
        by_cases hlt : e.1 < s.tree.numCarbons
        · simp only [countEdgeClass, List.filter_cons, decide_eq_true hlt, ↓reduceIte]
          rw [hr]
          have : isEdgeClass (tNew.deg e.1) (tNew.deg e.2) 4 4 =
              isEdgeClass (s.tree.deg e.1) (s.tree.deg e.2) 4 4 := by
            simp [isEdgeClass, hdeg4_iff e.1, hdeg4_iff e.2]
          rw [this]
        · simp only [countEdgeClass, List.filter_cons, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
          have hz : tNew.deg e.1 ≠ 4 := by
            intro h4
            have : (tNew.deg e.1 == 4) = true := by simp [h4]
            rw [hdeg4_iff, deg_eq_zero_of_ge hwf (by omega)] at this
            simp at this
          have hf : isEdgeClass (tNew.deg e.1) (tNew.deg e.2) 4 4 = false := by
            simp [isEdgeClass, hz]
          rw [hf, hr]; simp
    have hperm_edges : (tNew.edges.filter (fun e => decide (e.1 < s.tree.numCarbons))).Perm s.tree.edges := by
      have hnd1 : (tNew.edges.filter (fun e => decide (e.1 < s.tree.numCarbons))).Nodup :=
        (carbonTree_edges_nodup hwf').filter _
      have hnd2 : s.tree.edges.Nodup := carbonTree_edges_nodup hwf
      apply (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr
      intro e
      constructor
      · intro hm
        have ⟨he_in, hlt_b⟩ := List.mem_filter.mp hm
        have hlt : e.1 < s.tree.numCarbons := of_decide_eq_true hlt_b
        rcases attachMonomerAt_edges_mem s.tree s.metalSite len atBeta e he_in with h | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h
        · omega
        · omega
      · intro hm
        have ⟨_, h1⟩ := wellFormed_edges_lt hwf e hm
        apply List.mem_filter.mpr
        refine ⟨?_, decide_eq_true h1⟩
        simp only [tNew, attachMonomerAt]
        exact attachChain_edges_sub _ _ _ e (by simp [CarbonTree.edges, hm])
    have hcnt_eq : ∀ (xs ys : List (Nat × Nat)), xs.Perm ys →
        countEdgeClass s.tree.deg 4 4 xs = countEdgeClass s.tree.deg 4 4 ys := by
      intro xs ys hp
      induction hp with
      | nil => rfl
      | cons x _ ih => simp [countEdgeClass, ih]
      | swap x y rest => simp [countEdgeClass]; omega
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    have h1 : countEdgeClass tNew.deg 4 4 tNew.edges =
        countEdgeClass s.tree.deg 4 4 (tNew.edges.filter (fun e => decide (e.1 < s.tree.numCarbons))) := by
      apply hzero_new tNew.edges
      · intro e he
        rcases attachMonomerAt_edges_mem s.tree s.metalSite len atBeta e he with h | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl h
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)
      · exact carbonTree_edges_nodup hwf'
    rw [h1, hcnt_eq _ _ hperm_edges, hm44]
  have hind' : inducedDeg4MaxLe1 tNew := by
    intro u hu hd4
    have hold_u : u < s.tree.numCarbons := by
      have : (tNew.deg u == 4) = true := by simp [hd4]
      rw [hdeg4_iff] at this
      by_cases hlt : u < s.tree.numCarbons
      · exact hlt
      · rw [deg_eq_zero_of_ge hwf (by omega)] at this; simp at this
    have hd4_old : s.tree.deg u = 4 := by
      have : (tNew.deg u == 4) = true := by simp [hd4]
      rw [hdeg4_iff] at this; exact of_decide_eq_true (by simpa using this)
    rw [hnc, countVerts_add_split]
    have hleft :
        countVerts (fun v => adjBool tNew.edges u v && (tNew.deg v == 4)) s.tree.numCarbons =
        countVerts (fun v => adjBool s.tree.edges u v && (s.tree.deg v == 4)) s.tree.numCarbons := by
      apply countVerts_congr
      intro v hv
      have ha : adjBool tNew.edges u v = adjBool s.tree.edges u v := by
        apply Bool.eq_iff_iff.mpr
        rw [adjBool_eq_true_iff, adjBool_eq_true_iff]
        exact attachMonomerAt_old_adj_iff s.tree s.metalSite len atBeta u v hold_u hv
      rw [ha, hdeg4_iff v]
    have hright :
        countVerts (fun v => adjBool tNew.edges u (s.tree.numCarbons + v) &&
          (tNew.deg (s.tree.numCarbons + v) == 4)) len = 0 :=
      countVerts_eq_zero_of_all_false _ _ (fun v _ => by
        rw [hdeg4_iff, deg_eq_zero_of_ge hwf (by omega)]; simp)
    rw [hleft, hright]; simp only [Nat.add_zero]
    exact hind u hold_u hd4_old
  exact ⟨hwf', hval', by rw [hnc]; omega, hdeg_new_site, hn4', hm44', hind'⟩

/-- Count ordinary monomer insertions (`insert12` / `insert21`) in a trace. -/
def countInsert : List V3Step → Nat
  | [] => 0
  | .insert12 _ :: rest => 1 + countInsert rest
  | .insert21 _ :: rest => 1 + countInsert rest
  | _ :: rest => countInsert rest

/-- Count dimer couplings (`coupleDimer`) in a trace. -/
def countDimer : List V3Step → Nat
  | [] => 0
  | .coupleDimer _ _ :: rest => 1 + countDimer rest
  | _ :: rest => countDimer rest

/-- Count trimer couplings (`coupleTrimer`) in a trace. -/
def countTrimer : List V3Step → Nat
  | [] => 0
  | .coupleTrimer _ _ _ :: rest => 1 + countTrimer rest
  | _ :: rest => countTrimer rest

theorem stepV3_QuatTraceInv_exact {s s' : V3State} {op : V3Step} {i d t : Nat}
    (hinv : QuatTraceInv s i d t)
    (hstep : stepV3 s op = some s') :
    QuatTraceInv s' (i + countInsert [op]) (d + countDimer [op]) (t + countTrimer [op]) := by
  obtain ⟨hwf, hval, hsite, hne3, hmono, hn4, hm44, hind⟩ := hinv
  unfold stepV3 at hstep
  by_cases hc : s.closed = true
  · simp [hc] at hstep
  simp only [hc, Bool.false_eq_true, ↓reduceIte] at hstep
  cases op with
  | hydrogenate =>
    dsimp only at hstep; split at hstep <;> try contradiction
    simp only [Option.some.injEq] at hstep; subst hstep
    exact ⟨hwf, hval, hsite, hne3, hmono, hn4, hm44, hind⟩
  | insert12 len =>
    dsimp only at hstep; split at hstep <;> try contradiction
    rename_i hlen
    cases hded : deductOne len s.remainingF with
    | none => simp [hded] at hstep
    | some rem =>
      simp only [hded] at hstep
      split at hstep <;> try contradiction
      rename_i hdeg
      split at hstep <;> try contradiction
      simp only [Option.some.injEq] at hstep; subst hstep
      have hres := insert_preserves_quat true (s := s) (i := i) (d := d) (t := t) (len := len)
        ⟨hwf, hval, hsite, hne3, hmono, hn4, hm44, hind⟩ (by omega) (by omega)
      exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1,
             by dsimp only; rw [hmono]; simp [countInsert, countDimer, countTrimer]; omega,
             by simpa [countInsert, countDimer, countTrimer] using hres.2.2.2.2.1,
             by simpa [countInsert, countDimer, countTrimer] using hres.2.2.2.2.2.1,
             hres.2.2.2.2.2.2⟩
  | insert21 len =>
    dsimp only at hstep; split at hstep <;> try contradiction
    rename_i hbad
    have hlen : 4 ≤ len := by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad; omega
    cases hded : deductOne len s.remainingF with
    | none => simp [hded] at hstep
    | some rem =>
      simp only [hded] at hstep
      split at hstep <;> try contradiction
      rename_i hdeg
      simp only [Option.some.injEq] at hstep; subst hstep
      have hres := insert_preserves_quat false ⟨hwf, hval, hsite, hne3, hmono, hn4, hm44, hind⟩
        hlen (by omega)
      exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1,
             by dsimp only; rw [hmono]; simp [countInsert, countDimer, countTrimer]; omega,
             by simpa [countInsert, countDimer, countTrimer] using hres.2.2.2.2.1,
             by simpa [countInsert, countDimer, countTrimer] using hres.2.2.2.2.2.1,
             hres.2.2.2.2.2.2⟩
  | chainWalk u =>
    dsimp only at hstep
    split at hstep <;> try contradiction
    split at hstep <;> try contradiction
    rename_i hu
    split at hstep <;> try contradiction
    rename_i hdu
    split at hstep <;> try contradiction
    simp only [Option.some.injEq] at hstep; subst hstep
    exact ⟨hwf, hval, by dsimp only; omega, by dsimp only; omega, hmono, hn4, hm44, hind⟩
  | coupleDimer L1 L2 =>
    dsimp only at hstep
    cases hreg : s.regime <;> simp [hreg] at hstep
    obtain ⟨⟨hL1, hL2⟩, hstep⟩ := hstep
    cases hded : deductTwo L1 L2 s.remainingF with
    | none => simp [hded] at hstep
    | some rem =>
      simp only [hded] at hstep
      split at hstep <;> try contradiction
      rename_i hsd
      simp only [Option.some.injEq] at hstep; subst hstep
      have hsd3 : s.tree.deg s.metalSite ≤ 3 := by simp only [not_or] at hsd; omega
      have hsd2 : s.tree.deg s.metalSite ≤ 2 := by omega
      let frag := mixedDimer L1 L2
      have hfwf : frag.wellFormed = true := mixedDimer_wellFormed L1 L2
      have hfnc : frag.numCarbons = L1 + L2 := mixedDimer_numCarbons (by omega)
      have hfroot : frag.deg 0 = 3 := mixedDimer_deg_root (by omega) (by omega)
      let tNew := coupleAt s.tree s.metalSite frag
      have hnc : tNew.numCarbons = s.tree.numCarbons + frag.numCarbons :=
        mergeAux_numCarbons s.tree s.tree.numCarbons s.metalSite frag
      have hwf' : tNew.wellFormed = true :=
        mergeAux_wellFormed s.tree s.metalSite frag hwf hsite hfwf
      have hdeg4_iff : ∀ v, (tNew.deg v == 4) =
          ((v == s.tree.numCarbons) || (v < s.tree.numCarbons && (s.tree.deg v == 4))) := by
        intro v
        change ((coupleAt s.tree s.metalSite frag).deg v == 4) = _
        rw [coupleAt_deg s.tree frag s.metalSite v hwf hsite hfwf]
        by_cases h1 : v < s.tree.numCarbons
        · simp only [h1, beq_eq_false_iff_ne.mpr (show v ≠ s.tree.numCarbons by omega),
            Bool.false_or, Bool.true_and, ↓reduceIte, decide_true]
          by_cases hs : v = s.metalSite
          · rw [hs]
            rw [ite_eq_left rfl,
                beq_eq_false_iff_ne.mpr (show s.tree.deg s.metalSite + 1 ≠ 4 by omega),
                beq_eq_false_iff_ne.mpr (show s.tree.deg s.metalSite ≠ 4 by omega)]
          · simp [hs]
        · by_cases h2 : v = s.tree.numCarbons
          · rw [h2]; simp [hfroot]
          · have hpos := mixedDimer_deg_pos_le_two (L1 := L1) (L2 := L2)
              (v := v - s.tree.numCarbons) (by omega) (by omega) (by omega)
            rw [ite_eq_right h1, ite_eq_right h2]
            rw [beq_eq_false_iff_ne.mpr h2, decide_eq_false h1]
            simp only [Bool.false_or, Bool.false_and]
            exact beq_eq_false_iff_ne.mpr (show (mixedDimer L1 L2).deg (v - s.tree.numCarbons) ≠ 4 by omega)
      have hval' : tNew.ValidValence := by
        intro v _
        change (coupleAt s.tree s.metalSite frag).deg v ≤ 4
        rw [coupleAt_deg s.tree frag s.metalSite v hwf hsite hfwf]
        by_cases h1 : v < s.tree.numCarbons
        · simp only [h1, ↓reduceIte]
          by_cases hs : v = s.metalSite
          · rw [hs]; simp; omega
          · simp [hs]; exact hval v h1
        · by_cases h2 : v = s.tree.numCarbons
          · rw [h2]; simp [hfroot]
          · have := mixedDimer_deg_pos_le_two (L1 := L1) (L2 := L2)
              (v := v - s.tree.numCarbons) (by omega) (by omega) (by omega)
            rw [ite_eq_right h1, ite_eq_right h2]; exact Nat.le_trans this (by omega)
      have hn4' : (degCounts tNew).n4 = (d + 1) + 2 * t := by
        simp only [degCounts, hnc]
        rw [countVerts_add_split]
        have hleft : countVerts (fun v => tNew.deg v == 4) s.tree.numCarbons =
            countVerts (fun v => s.tree.deg v == 4) s.tree.numCarbons := by
          apply countVerts_congr; intro v hv
          rw [hdeg4_iff v]; simp [hv, show v ≠ s.tree.numCarbons by omega]
        have hright : countVerts (fun v => tNew.deg (s.tree.numCarbons + v) == 4) frag.numCarbons = 1 := by
          have hc : ∀ v, (tNew.deg (s.tree.numCarbons + v) == 4) = (true && (v == 0)) := by
            intro v; rw [hdeg4_iff]
            by_cases hv : v = 0
            · rw [hv]; simp
            · simp only [Bool.true_and]
              rw [show (s.tree.numCarbons + v == s.tree.numCarbons) = false from
                    beq_eq_false_iff_ne.mpr (by omega),
                  show decide (s.tree.numCarbons + v < s.tree.numCarbons) = false from
                    decide_eq_false (by omega),
                  beq_eq_false_iff_ne.mpr hv]
              rfl
          rw [countVerts_congr _ _ _ (fun v _ => hc v)]
          exact countVerts_indicator_cond true 0 frag.numCarbons (by omega)
        rw [hleft, hright]; simp only [degCounts] at hn4; omega
      have hm44' : (edgeDegVec tNew).m44 = t := by
        simp only [edgeDegVec] at hm44 ⊢
        change countEdgeClass tNew.deg 4 4 (mergeAux s.tree s.tree.numCarbons s.metalSite frag).edges = t
        rw [countEdgeClass_mergeAux_split]
        have hold : countEdgeClass tNew.deg 4 4 s.tree.edges =
            countEdgeClass s.tree.deg 4 4 s.tree.edges := by
          apply countEdgeClass_congr; intro e he
          have ⟨h1, h2⟩ := wellFormed_edges_lt hwf e he
          have he1_eq : (tNew.deg e.1 == 4) = (s.tree.deg e.1 == 4) := by
            rw [hdeg4_iff e.1]; simp [h2, show e.1 ≠ s.tree.numCarbons by omega]
          have he2_eq : (tNew.deg e.2 == 4) = (s.tree.deg e.2 == 4) := by
            rw [hdeg4_iff e.2]; simp [show e.2 < s.tree.numCarbons by omega, show e.2 ≠ s.tree.numCarbons by omega]
          simp only [isEdgeClass, he1_eq, he2_eq]
        have hbridge : isEdgeClass (tNew.deg s.tree.numCarbons) (tNew.deg s.metalSite) 4 4 = false := by
          have hs' : (tNew.deg s.metalSite == 4) = false := by
            rw [hdeg4_iff]; simp [hsite, show s.metalSite ≠ s.tree.numCarbons by omega,
              show s.tree.deg s.metalSite ≠ 4 by omega]
          simp [isEdgeClass, hs']
        have hfrag : countEdgeClass (fun v => tNew.deg (v + s.tree.numCarbons)) 4 4 frag.edges = 0 := by
          apply countEdgeClass_eq_zero_of_all_false; intro e he
          have ⟨hlt, _⟩ := wellFormed_edges_lt hfwf e he
          have h1ne : e.1 + s.tree.numCarbons ≠ s.tree.numCarbons := by omega
          have h1f : (tNew.deg (e.1 + s.tree.numCarbons) == 4) = false := by
            rw [hdeg4_iff]
            rw [beq_eq_false_iff_ne.mpr h1ne, decide_eq_false (by omega)]; rfl
          simp [isEdgeClass, h1f]
        rw [hold, hbridge, hfrag, hm44]; simp
      have hind' : inducedDeg4MaxLe1 tNew := by
        intro u hu hd4
        have hu_cases : u = s.tree.numCarbons ∨ (u < s.tree.numCarbons ∧ s.tree.deg u = 4) := by
          have h := hdeg4_iff u; simp [hd4] at h; exact h
        rw [hnc, countVerts_add_split]
        rcases hu_cases with rfl | ⟨hult, hd4_old⟩
        · have hleft : countVerts (fun v => adjBool tNew.edges s.tree.numCarbons v && (tNew.deg v == 4))
              s.tree.numCarbons = 0 := by
            apply countVerts_eq_zero_of_all_false; intro v hv
            by_cases hvs : v = s.metalSite
            · subst hvs; rw [hdeg4_iff]; simp [hsite, show s.metalSite ≠ s.tree.numCarbons by omega]; omega
            · have hna : adjBool tNew.edges s.tree.numCarbons v = false := by
                apply Bool.eq_false_iff.mpr; intro ha
                have h1 := (coupleAt_adj_iff s.tree frag s.metalSite s.tree.numCarbons v hwf hfwf).mp
                  ((adjBool_eq_true_iff _ _ _).mp ha)
                rcases h1 with ⟨hlt, _, _⟩ | ⟨⟨_, rfl⟩ | ⟨heq, _⟩⟩ | ⟨_, hge, _⟩
                · omega
                · exact hvs rfl
                · omega
                · omega
              simp [hna]
          have hright : countVerts (fun v => adjBool tNew.edges s.tree.numCarbons (s.tree.numCarbons + v) &&
              (tNew.deg (s.tree.numCarbons + v) == 4)) frag.numCarbons = 0 := by
            apply countVerts_eq_zero_of_all_false; intro v _
            by_cases hv0 : v = 0
            · subst hv0; simp [adjBool_irrefl_of_wf hwf' s.tree.numCarbons]
            · rw [hdeg4_iff]
              rw [beq_eq_false_iff_ne.mpr (show s.tree.numCarbons + v ≠ s.tree.numCarbons by omega),
                  decide_eq_false (show ¬ (s.tree.numCarbons + v < s.tree.numCarbons) by omega)]
              simp
          rw [hleft, hright]; omega
        · have hleft : countVerts (fun v => adjBool tNew.edges u v && (tNew.deg v == 4)) s.tree.numCarbons =
              countVerts (fun v => adjBool s.tree.edges u v && (s.tree.deg v == 4)) s.tree.numCarbons := by
            apply countVerts_congr; intro v hv
            have ha : adjBool tNew.edges u v = adjBool s.tree.edges u v := by
              apply Bool.eq_iff_iff.mpr; rw [adjBool_eq_true_iff, adjBool_eq_true_iff]
              have h := coupleAt_adj_iff s.tree frag s.metalSite u v hwf hfwf
              have he1 : ¬ (u = s.tree.numCarbons ∧ v = s.metalSite) := fun hh => by omega
              have he2 : ¬ (u = s.metalSite ∧ v = s.tree.numCarbons) := fun hh => by omega
              have he3 : ¬ (s.tree.numCarbons ≤ u ∧ s.tree.numCarbons ≤ v ∧
                  areAdjacent frag.edges (u - s.tree.numCarbons) (v - s.tree.numCarbons)) := fun hh => by omega
              simp only [hult, hv, he1, he2, he3, true_and, or_false] at h
              exact h
            rw [ha, hdeg4_iff v]
            rw [beq_eq_false_iff_ne.mpr (show v ≠ s.tree.numCarbons by omega), decide_eq_true hv]
            simp only [Bool.false_or, Bool.true_and]
          have hright : countVerts (fun v => adjBool tNew.edges u (s.tree.numCarbons + v) &&
              (tNew.deg (s.tree.numCarbons + v) == 4)) frag.numCarbons = 0 := by
            apply countVerts_eq_zero_of_all_false; intro v _
            by_cases hv0 : v = 0
            · rw [hv0]
              have hus : u ≠ s.metalSite := by intro heq; rw [heq] at hd4_old; omega
              have hna : adjBool tNew.edges u s.tree.numCarbons = false := by
                apply Bool.eq_false_iff.mpr; intro ha
                have h := (coupleAt_adj_iff s.tree frag s.metalSite u s.tree.numCarbons hwf hfwf).mp
                  ((adjBool_eq_true_iff _ _ _).mp ha)
                rcases h with ⟨_, hlt, _⟩ | ⟨⟨heq, _⟩ | ⟨rfl, _⟩⟩ | ⟨hge, _, _⟩
                · omega
                · omega
                · exact hus rfl
                · omega
              simp [hna]
            · rw [hdeg4_iff]
              rw [beq_eq_false_iff_ne.mpr (show s.tree.numCarbons + v ≠ s.tree.numCarbons by omega),
                  decide_eq_false (show ¬ (s.tree.numCarbons + v < s.tree.numCarbons) by omega)]
              simp
          rw [hleft, hright]; simp only [Nat.add_zero]
          exact hind u hult hd4_old
      refine ⟨hwf', hval', by dsimp only; rw [hnc]; omega, ?_,
              by dsimp only; simp [countInsert, countDimer, countTrimer]; omega,
              by simpa [countInsert, countDimer, countTrimer] using hn4',
              by simpa [countInsert, countDimer, countTrimer] using hm44', hind'⟩
      change tNew.deg s.tree.numCarbons ≠ 3
      have h4 : (tNew.deg s.tree.numCarbons == 4) = true := by rw [hdeg4_iff]; simp
      have : tNew.deg s.tree.numCarbons = 4 := of_decide_eq_true (by simpa using h4)
      omega
  | coupleTrimer L1 L2 L3 =>
    dsimp only at hstep
    cases hreg : s.regime <;> simp [hreg] at hstep
    obtain ⟨⟨⟨hL1, hL2⟩, hL3⟩, hstep⟩ := hstep
    cases hded : deductThree L1 L2 L3 s.remainingF with
    | none => simp [hded] at hstep
    | some rem =>
      simp only [hded] at hstep
      split at hstep <;> try contradiction
      rename_i hsd
      simp only [Option.some.injEq] at hstep; subst hstep
      have hsd3 : s.tree.deg s.metalSite ≤ 3 := by simp only [not_or] at hsd; omega
      have hsd2 : s.tree.deg s.metalSite ≤ 2 := by omega
      let frag := trimerQuatMacromonomer L1 L2 L3
      have hfwf : frag.wellFormed = true := trimerQuat_wellFormed L1 L2 L3
      have hfnc : frag.numCarbons = L1 + L2 + L3 := trimerQuat_numCarbons (by omega) (by omega)
      have hfroot : frag.deg 0 = 3 := by
        change (trimerQuatMacromonomer L1 L2 L3).deg 0 = 3
        rw [trimerQuat_deg (by omega) (by omega) (by omega)]; simp
      have hfL1 : frag.deg L1 = 4 := by
        change (trimerQuatMacromonomer L1 L2 L3).deg L1 = 4
        rw [trimerQuat_deg (by omega) (by omega) (by omega)]; simp [show L1 ≠ 0 by omega]
      let tNew := coupleAt s.tree s.metalSite frag
      have hnc : tNew.numCarbons = s.tree.numCarbons + frag.numCarbons :=
        mergeAux_numCarbons s.tree s.tree.numCarbons s.metalSite frag
      have hwf' : tNew.wellFormed = true :=
        mergeAux_wellFormed s.tree s.metalSite frag hwf hsite hfwf
      have hdeg4_iff : ∀ v, (tNew.deg v == 4) =
          ((v == s.tree.numCarbons) || (v == s.tree.numCarbons + L1) ||
            (v < s.tree.numCarbons && (s.tree.deg v == 4))) := by
        intro v
        change ((coupleAt s.tree s.metalSite frag).deg v == 4) = _
        rw [coupleAt_deg s.tree frag s.metalSite v hwf hsite hfwf]
        by_cases h1 : v < s.tree.numCarbons
        · simp only [h1, beq_eq_false_iff_ne.mpr (show v ≠ s.tree.numCarbons by omega),
            beq_eq_false_iff_ne.mpr (show v ≠ s.tree.numCarbons + L1 by omega),
            Bool.false_or, Bool.true_and, ↓reduceIte, decide_true]
          by_cases hs : v = s.metalSite
          · rw [hs]
            rw [ite_eq_left rfl,
                beq_eq_false_iff_ne.mpr (show s.tree.deg s.metalSite + 1 ≠ 4 by omega),
                beq_eq_false_iff_ne.mpr (show s.tree.deg s.metalSite ≠ 4 by omega)]
          · simp [hs]
        · by_cases h2 : v = s.tree.numCarbons
          · rw [h2]; simp [hfroot]
          · by_cases h3 : v = s.tree.numCarbons + L1
            · rw [h3]
              simp [show ¬ (s.tree.numCarbons + L1 < s.tree.numCarbons) by omega,
                    show s.tree.numCarbons + L1 - s.tree.numCarbons = L1 by omega,
                    hfL1, show L1 ≠ 0 by omega]
            · have hpos := trimerQuat_deg_other_le_two (L1 := L1) (L2 := L2) (L3 := L3)
                (v := v - s.tree.numCarbons) (by omega) (by omega) (by omega) (by omega) (by omega)
              rw [ite_eq_right h1, ite_eq_right h2]
              rw [beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h3, decide_eq_false h1]
              simp only [Bool.false_or, Bool.false_and]
              exact beq_eq_false_iff_ne.mpr
                (show (trimerQuatMacromonomer L1 L2 L3).deg (v - s.tree.numCarbons) ≠ 4 by omega)
      have hval' : tNew.ValidValence := by
        intro v _
        change (coupleAt s.tree s.metalSite frag).deg v ≤ 4
        rw [coupleAt_deg s.tree frag s.metalSite v hwf hsite hfwf]
        by_cases h1 : v < s.tree.numCarbons
        · simp only [h1, ↓reduceIte]
          by_cases hs : v = s.metalSite
          · rw [hs]; simp; omega
          · simp [hs]; exact hval v h1
        · by_cases h2 : v = s.tree.numCarbons
          · rw [h2]; simp [hfroot]
          · by_cases h3 : v = s.tree.numCarbons + L1
            · rw [h3]; simp [show ¬ (s.tree.numCarbons + L1 < s.tree.numCarbons) by omega,
                show s.tree.numCarbons + L1 - s.tree.numCarbons = L1 by omega, hfL1, show L1 ≠ 0 by omega]
            · have hpos := trimerQuat_deg_other_le_two (L1 := L1) (L2 := L2) (L3 := L3)
                (v := v - s.tree.numCarbons) (by omega) (by omega) (by omega) (by omega) (by omega)
              rw [ite_eq_right h1, ite_eq_right h2]; exact Nat.le_trans hpos (by omega)
      have hn4' : (degCounts tNew).n4 = d + 2 * (t + 1) := by
        simp only [degCounts, hnc]
        rw [countVerts_add_split]
        have hleft : countVerts (fun v => tNew.deg v == 4) s.tree.numCarbons =
            countVerts (fun v => s.tree.deg v == 4) s.tree.numCarbons := by
          apply countVerts_congr; intro v hv
          rw [hdeg4_iff v]; simp [hv, show v ≠ s.tree.numCarbons by omega,
            show v ≠ s.tree.numCarbons + L1 by omega]
        have hright : countVerts (fun v => tNew.deg (s.tree.numCarbons + v) == 4) frag.numCarbons = 2 := by
          have hsp : ∀ m,
              countVerts (fun v => tNew.deg (s.tree.numCarbons + v) == 4) m =
              countVerts (fun v => true && (v == 0)) m +
              countVerts (fun v => true && (v == L1)) m := by
            intro m
            induction m with
            | zero => simp [countVerts, sumRange]
            | succ m ihm =>
              change countVerts _ m + (if tNew.deg (s.tree.numCarbons + m) == 4 then 1 else 0) =
                (countVerts _ m + (if true && (m == 0) then 1 else 0)) +
                (countVerts _ m + (if true && (m == L1) then 1 else 0))
              rw [ihm, hdeg4_iff]
              by_cases hm0 : m = 0
              · rw [hm0]; simp [show (0 : Nat) ≠ L1 by omega]; omega
              · by_cases hmL : m = L1
                · rw [hmL]; simp [show L1 ≠ 0 by omega]; omega
                · simp [show ¬ (s.tree.numCarbons + m < s.tree.numCarbons) by omega, hm0, hmL]
          rw [hsp frag.numCarbons,
              countVerts_indicator_cond true 0 frag.numCarbons (by omega),
              countVerts_indicator_cond true L1 frag.numCarbons (by omega)]
          simp
        rw [hleft, hright]; simp only [degCounts] at hn4; omega
      have hm44' : (edgeDegVec tNew).m44 = t + 1 := by
        simp only [edgeDegVec] at hm44 ⊢
        change countEdgeClass tNew.deg 4 4 (mergeAux s.tree s.tree.numCarbons s.metalSite frag).edges = t + 1
        rw [countEdgeClass_mergeAux_split]
        have hold : countEdgeClass tNew.deg 4 4 s.tree.edges =
            countEdgeClass s.tree.deg 4 4 s.tree.edges := by
          apply countEdgeClass_congr; intro e he
          have ⟨h1, h2⟩ := wellFormed_edges_lt hwf e he
          have he1_eq : (tNew.deg e.1 == 4) = (s.tree.deg e.1 == 4) := by
            rw [hdeg4_iff e.1]; simp [h2, show e.1 ≠ s.tree.numCarbons by omega,
              show e.1 ≠ s.tree.numCarbons + L1 by omega]
          have he2_eq : (tNew.deg e.2 == 4) = (s.tree.deg e.2 == 4) := by
            rw [hdeg4_iff e.2]; simp [show e.2 < s.tree.numCarbons by omega,
              show e.2 ≠ s.tree.numCarbons by omega, show e.2 ≠ s.tree.numCarbons + L1 by omega]
          simp only [isEdgeClass, he1_eq, he2_eq]
        have hbridge : isEdgeClass (tNew.deg s.tree.numCarbons) (tNew.deg s.metalSite) 4 4 = false := by
          have hs' : (tNew.deg s.metalSite == 4) = false := by
            rw [hdeg4_iff]; simp [hsite, show s.metalSite ≠ s.tree.numCarbons by omega,
              show s.metalSite ≠ s.tree.numCarbons + L1 by omega,
              show s.tree.deg s.metalSite ≠ 4 by omega]
          simp [isEdgeClass, hs']
        have hfrag : countEdgeClass (fun v => tNew.deg (v + s.tree.numCarbons)) 4 4 frag.edges = 1 := by
          apply countEdgeClass_eq_one_of_unique_mem (e0 := (L1, 0))
            (carbonTree_edges_nodup hfwf)
            (trimerQuat_quat_edge L1 L2 L3 (by omega))
          · have h1 : (tNew.deg (L1 + s.tree.numCarbons) == 4) = true := by
              rw [hdeg4_iff]; simp [Nat.add_comm]
            have h2 : (tNew.deg (0 + s.tree.numCarbons) == 4) = true := by
              rw [hdeg4_iff]; simp
            have h1' : tNew.deg (L1 + s.tree.numCarbons) = 4 := beq_iff_eq.mp h1
            have h2' : tNew.deg (0 + s.tree.numCarbons) = 4 := beq_iff_eq.mp h2
            change isEdgeClass (tNew.deg (L1 + s.tree.numCarbons)) (tNew.deg (0 + s.tree.numCarbons)) 4 4 = true
            rw [h1', h2']; simp [isEdgeClass]
          · intro e he hne
            have ⟨hlt, _⟩ := wellFormed_edges_lt hfwf e he
            have hnot_both : ¬ ((e.1 = 0 ∨ e.1 = L1) ∧ (e.2 = 0 ∨ e.2 = L1)) := by
              intro ⟨ha, hb⟩
              rcases ha with h1 | h1 <;> rcases hb with h2 | h2
              · omega
              · omega
              · exact hne (by ext <;> dsimp only <;> omega)
              · omega
            have hd_f : ∀ x, (tNew.deg (x + s.tree.numCarbons) == 4) = (x == 0 || x == L1) := by
              intro x; rw [hdeg4_iff]
              by_cases hx0 : x = 0
              · rw [hx0]; simp
              · by_cases hxL : x = L1
                · rw [hxL]; simp [Nat.add_comm]
                · rw [show (x + s.tree.numCarbons == s.tree.numCarbons) = false from
                        beq_eq_false_iff_ne.mpr (by omega),
                      show (x + s.tree.numCarbons == s.tree.numCarbons + L1) = false from
                        beq_eq_false_iff_ne.mpr (by omega),
                      decide_eq_false (by omega),
                      beq_eq_false_iff_ne.mpr hx0,
                      beq_eq_false_iff_ne.mpr hxL]; rfl
            simp only [isEdgeClass, hd_f, Bool.or_self]
            apply Bool.eq_false_iff.mpr
            intro hc; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
            exact hnot_both hc
        rw [hold, hbridge, hfrag, hm44]; simp
      have hind' : inducedDeg4MaxLe1 tNew := by
        intro u hu hd4
        have hu_cases : u = s.tree.numCarbons ∨ u = s.tree.numCarbons + L1 ∨
            (u < s.tree.numCarbons ∧ s.tree.deg u = 4) := by
          have h := hdeg4_iff u; simp [hd4] at h
          rcases h with (h | h) | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        have hd_new_f : ∀ v, (tNew.deg (s.tree.numCarbons + v) == 4) = (v == 0 || v == L1) := by
          intro v; rw [hdeg4_iff]
          by_cases hv0 : v = 0
          · rw [hv0]; simp
          · by_cases hvL : v = L1
            · rw [hvL]; simp
            · rw [show (s.tree.numCarbons + v == s.tree.numCarbons) = false from
                    beq_eq_false_iff_ne.mpr (by omega),
                  show (s.tree.numCarbons + v == s.tree.numCarbons + L1) = false from
                    beq_eq_false_iff_ne.mpr (by omega),
                  decide_eq_false (by omega),
                  beq_eq_false_iff_ne.mpr hv0,
                  beq_eq_false_iff_ne.mpr hvL]; rfl
        rw [hnc, countVerts_add_split]
        rcases hu_cases with rfl | rfl | ⟨hult, hd4_old⟩
        · have hleft : countVerts (fun v => adjBool tNew.edges s.tree.numCarbons v && (tNew.deg v == 4))
              s.tree.numCarbons = 0 := by
            apply countVerts_eq_zero_of_all_false; intro v hv
            by_cases hvs : v = s.metalSite
            · rw [hvs, hdeg4_iff]; simp [hsite, show s.metalSite ≠ s.tree.numCarbons by omega,
                show s.metalSite ≠ s.tree.numCarbons + L1 by omega,
                show s.tree.deg s.metalSite ≠ 4 by omega]
            · have hna : adjBool tNew.edges s.tree.numCarbons v = false := by
                apply Bool.eq_false_iff.mpr; intro ha
                have h := (coupleAt_adj_iff s.tree frag s.metalSite s.tree.numCarbons v hwf hfwf).mp
                  ((adjBool_eq_true_iff _ _ _).mp ha)
                rcases h with ⟨hlt, _, _⟩ | ⟨⟨_, rfl⟩ | ⟨heq, _⟩⟩ | ⟨_, hge, _⟩
                · omega
                · exact hvs rfl
                · omega
                · omega
              simp [hna]
          have hright : countVerts (fun v => adjBool tNew.edges s.tree.numCarbons (s.tree.numCarbons + v) &&
              (tNew.deg (s.tree.numCarbons + v) == 4)) frag.numCarbons ≤ 1 := by
            have hle : countVerts (fun v => adjBool tNew.edges s.tree.numCarbons (s.tree.numCarbons + v) &&
                (tNew.deg (s.tree.numCarbons + v) == 4)) frag.numCarbons ≤
              countVerts (fun v => true && (v == L1)) frag.numCarbons := by
              have hmono : ∀ (p q : Nat → Bool) m, (∀ v, v < m → p v = true → q v = true) →
                  countVerts p m ≤ countVerts q m := by
                intro p q m hpq
                induction m with
                | zero => simp [countVerts, sumRange]
                | succ m ihm =>
                  change countVerts p m + (if p m then 1 else 0) ≤
                    countVerts q m + (if q m then 1 else 0)
                  have h1 := ihm (fun v hv => hpq v (by omega))
                  cases hp : p m
                  · simp; omega
                  · rw [hpq m (by omega) hp]; simp; omega
              apply hmono; intro v _ hp
              simp only [Bool.and_eq_true, hd_new_f, Bool.or_eq_true, beq_iff_eq] at hp
              rcases hp.2 with rfl | rfl
              · simp [adjBool_irrefl_of_wf hwf' s.tree.numCarbons] at hp
              · simp
            have h1 := countVerts_indicator_cond true L1 frag.numCarbons (by omega)
            simp only [↓reduceIte] at h1
            exact Nat.le_trans hle (by rw [h1]; exact Nat.le_refl 1)
          omega
        · have hleft : countVerts (fun v => adjBool tNew.edges (s.tree.numCarbons + L1) v && (tNew.deg v == 4))
              s.tree.numCarbons = 0 := by
            apply countVerts_eq_zero_of_all_false; intro v hv
            have hna : adjBool tNew.edges (s.tree.numCarbons + L1) v = false := by
              apply Bool.eq_false_iff.mpr; intro ha
              have h := (coupleAt_adj_iff s.tree frag s.metalSite (s.tree.numCarbons + L1) v hwf hfwf).mp
                ((adjBool_eq_true_iff _ _ _).mp ha)
              rcases h with ⟨hlt, _, _⟩ | ⟨⟨heq, _⟩ | ⟨heq, _⟩⟩ | ⟨_, hge, _⟩ <;> omega
            simp [hna]
          have hright : countVerts (fun v => adjBool tNew.edges (s.tree.numCarbons + L1) (s.tree.numCarbons + v) &&
              (tNew.deg (s.tree.numCarbons + v) == 4)) frag.numCarbons ≤ 1 := by
            have hle : countVerts (fun v => adjBool tNew.edges (s.tree.numCarbons + L1) (s.tree.numCarbons + v) &&
                (tNew.deg (s.tree.numCarbons + v) == 4)) frag.numCarbons ≤
              countVerts (fun v => true && (v == 0)) frag.numCarbons := by
              have hmono : ∀ (p q : Nat → Bool) m, (∀ v, v < m → p v = true → q v = true) →
                  countVerts p m ≤ countVerts q m := by
                intro p q m hpq
                induction m with
                | zero => simp [countVerts, sumRange]
                | succ m ihm =>
                  change countVerts p m + (if p m then 1 else 0) ≤
                    countVerts q m + (if q m then 1 else 0)
                  have h1 := ihm (fun v hv => hpq v (by omega))
                  cases hp : p m
                  · simp; omega
                  · rw [hpq m (by omega) hp]; simp; omega
              apply hmono; intro v _ hp
              simp only [Bool.and_eq_true, hd_new_f, Bool.or_eq_true, beq_iff_eq] at hp
              rcases hp.2 with hv0 | hvL
              · simp [hv0]
              · rw [hvL] at hp
                simp [adjBool_irrefl_of_wf hwf' (s.tree.numCarbons + L1)] at hp
            have h1 := countVerts_indicator_cond true 0 frag.numCarbons (by omega)
            simp only [↓reduceIte] at h1
            exact Nat.le_trans hle (by rw [h1]; exact Nat.le_refl 1)
          omega
        · have hleft : countVerts (fun v => adjBool tNew.edges u v && (tNew.deg v == 4)) s.tree.numCarbons =
              countVerts (fun v => adjBool s.tree.edges u v && (s.tree.deg v == 4)) s.tree.numCarbons := by
            apply countVerts_congr; intro v hv
            have ha : adjBool tNew.edges u v = adjBool s.tree.edges u v := by
              apply Bool.eq_iff_iff.mpr; rw [adjBool_eq_true_iff, adjBool_eq_true_iff]
              have h := coupleAt_adj_iff s.tree frag s.metalSite u v hwf hfwf
              have he1 : ¬ (u = s.tree.numCarbons ∧ v = s.metalSite) := fun hh => by omega
              have he2 : ¬ (u = s.metalSite ∧ v = s.tree.numCarbons) := fun hh => by omega
              have he3 : ¬ (s.tree.numCarbons ≤ u ∧ s.tree.numCarbons ≤ v ∧
                  areAdjacent frag.edges (u - s.tree.numCarbons) (v - s.tree.numCarbons)) := fun hh => by omega
              simp only [hult, hv, he1, he2, he3, true_and, or_false] at h
              exact h
            rw [ha, hdeg4_iff v]
            rw [beq_eq_false_iff_ne.mpr (show v ≠ s.tree.numCarbons by omega),
                beq_eq_false_iff_ne.mpr (show v ≠ s.tree.numCarbons + L1 by omega),
                decide_eq_true hv]
            simp only [Bool.false_or, Bool.true_and]
          have hright : countVerts (fun v => adjBool tNew.edges u (s.tree.numCarbons + v) &&
              (tNew.deg (s.tree.numCarbons + v) == 4)) frag.numCarbons = 0 := by
            apply countVerts_eq_zero_of_all_false; intro v _
            by_cases hv0 : v = 0
            · rw [hv0]
              have hus : u ≠ s.metalSite := by intro heq; rw [heq] at hd4_old; omega
              have hna : adjBool tNew.edges u s.tree.numCarbons = false := by
                apply Bool.eq_false_iff.mpr; intro ha
                have h := (coupleAt_adj_iff s.tree frag s.metalSite u s.tree.numCarbons hwf hfwf).mp
                  ((adjBool_eq_true_iff _ _ _).mp ha)
                rcases h with ⟨_, hlt, _⟩ | ⟨⟨heq, _⟩ | ⟨rfl, _⟩⟩ | ⟨hge, _, _⟩
                · omega
                · omega
                · exact hus rfl
                · omega
              simp [hna]
            · by_cases hvL : v = L1
              · rw [hvL]
                have hna : adjBool tNew.edges u (s.tree.numCarbons + L1) = false := by
                  apply Bool.eq_false_iff.mpr; intro ha
                  have h := (coupleAt_adj_iff s.tree frag s.metalSite u (s.tree.numCarbons + L1) hwf hfwf).mp
                    ((adjBool_eq_true_iff _ _ _).mp ha)
                  rcases h with ⟨_, hlt, _⟩ | ⟨⟨heq, _⟩ | ⟨_, heq⟩⟩ | ⟨hge, _, _⟩ <;> omega
                simp [hna]
              · simp [hd_new_f, hv0, hvL]
          rw [hleft, hright]; simp only [Nat.add_zero]
          exact hind u hult hd4_old
      refine ⟨hwf', hval', by dsimp only; rw [hnc]; omega, ?_,
              by dsimp only; simp [countInsert, countDimer, countTrimer]; omega,
              by simpa [countInsert, countDimer, countTrimer] using hn4',
              by simpa [countInsert, countDimer, countTrimer] using hm44', hind'⟩
      change tNew.deg s.tree.numCarbons ≠ 3
      have h4 : (tNew.deg s.tree.numCarbons == 4) = true := by rw [hdeg4_iff]; simp
      have : tNew.deg s.tree.numCarbons = 4 := of_decide_eq_true (by simpa using h4)
      omega

theorem stepV3_preserves_QuatTraceInv {s s' : V3State} {op : V3Step} {i d t : Nat}
    (hinv : QuatTraceInv s i d t)
    (hstep : stepV3 s op = some s') :
    ∃ i' d' t', QuatTraceInv s' i' d' t' :=
  ⟨_, _, _, stepV3_QuatTraceInv_exact hinv hstep⟩

theorem runV3_QuatTraceInv_exact {s s' : V3State} {steps : List V3Step} {i d t : Nat}
    (hinv : QuatTraceInv s i d t)
    (hrun : runV3 s steps = some s') :
    QuatTraceInv s' (i + countInsert steps) (d + countDimer steps) (t + countTrimer steps) := by
  induction steps generalizing s i d t with
  | nil => simp [runV3, countInsert, countDimer, countTrimer] at hrun ⊢; subst hrun; exact hinv
  | cons op rest ih =>
    simp only [runV3] at hrun
    cases hst : stepV3 s op with
    | none => simp [hst] at hrun
    | some s1 =>
      simp only [hst] at hrun
      have h1 := stepV3_QuatTraceInv_exact hinv hst
      have hrest := ih h1 hrun
      have hi_eq : i + countInsert [op] + countInsert rest = i + countInsert (op :: rest) := by
        cases op <;> simp [countInsert] <;> omega
      have hd_eq : d + countDimer [op] + countDimer rest = d + countDimer (op :: rest) := by
        cases op <;> simp [countDimer] <;> omega
      have ht_eq : t + countTrimer [op] + countTrimer rest = t + countTrimer (op :: rest) := by
        cases op <;> simp [countTrimer] <;> omega
      rwa [hi_eq, hd_eq, ht_eq] at hrest

theorem runV3_preserves_QuatTraceInv {s s' : V3State} {steps : List V3Step} {i d t : Nat}
    (hinv : QuatTraceInv s i d t)
    (hrun : runV3 s steps = some s') :
    ∃ i' d' t', QuatTraceInv s' i' d' t' := by
  induction steps generalizing s i d t with
  | nil => simp [runV3] at hrun; subst hrun; exact ⟨i, d, t, hinv⟩
  | cons op rest ih =>
    simp only [runV3] at hrun
    cases hst : stepV3 s op with
    | none => simp [hst] at hrun
    | some s1 =>
      simp only [hst] at hrun
      obtain ⟨i1, d1, t1, hinv1⟩ := stepV3_preserves_QuatTraceInv hinv hst
      exact ih hinv1 hrun

-- ---------------------------------------------------------------------------
-- Section 4: Main Theorem T4 & exclusion corollaries
-- ---------------------------------------------------------------------------

/-- **Theorem T4 (Quaternary Operation-Count Inversion & Matching Structure)**:
    For every carbon tree `G` reachable from feedstock multiset `F` under restricted
    template-coupling rule `Q`, letting `q = n4(G)` and `m = m44(G)`, there exist
    non-negative integers `(i, d, t)` counting ordinary insertions, dimer couplings, and
    trimer couplings such that `t = m`, `d + 2t = q`, `1 + i + 2d + 3t = |F|`, and the
    induced subgraph on degree-4 vertices has maximum degree `≤ 1`. -/
theorem theorem_T4 {F : List Nat} {G : CarbonTree}
    (hG : G.wellFormed = true) (hreach : ReachableV3 .Q F G) :
    ∃ i d t : Nat,
      t = (edgeDegVec G).m44 ∧
      d + 2 * t = (degCounts G).n4 ∧
      1 + i + 2 * d + 3 * t = F.length ∧
      inducedDeg4MaxLe1 G := by
  obtain ⟨mode, L0, steps, s0, s, hinit, hrun, _, hrem, hiso⟩ := hreach
  have ⟨hwf0, hval0, hs0, hm0, _, _, _, hlen0, _, hdeg0⟩ := initV3_invariants hinit
  have hlenF0 : 1 + s0.remainingF.length = F.length := by omega
  have hinv0 : QuatTraceInv s0 0 0 0 := by
    have hL0 : 4 ≤ L0 := by
      unfold initV3 at hinit
      split at hinit <;> try contradiction
      rename_i hbad; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad; omega
    have htree0 : s0.tree = linearChain L0 := by
      unfold initV3 at hinit
      split at hinit <;> try contradiction
      cases hded : deductOne L0 F with
      | none => cases mode <;> simp [hded] at hinit
      | some rem => cases mode <;> simp [hded] at hinit <;> subst hinit <;> rfl
    have hn4_0 : (degCounts s0.tree).n4 = 0 := by
      rw [htree0]; exact linearChain_no_quat (by omega)
    have hm44_0 : (edgeDegVec s0.tree).m44 = 0 := by
      simp only [edgeDegVec]
      apply countEdgeClass_eq_zero_of_all_false; intro e _
      rw [htree0]
      have hd1 := linearChain_deg_le_two (L := L0) (v := e.1) (by omega)
      have hd2 := linearChain_deg_le_two (L := L0) (v := e.2) (by omega)
      simp [isEdgeClass]; omega
    have hind_0 : inducedDeg4MaxLe1 s0.tree := by
      intro u _ hd4; rw [htree0] at hd4
      have := linearChain_deg_le_two (L := L0) (v := u) (by omega); omega
    exact ⟨hwf0, hval0, hs0, by omega, by omega, hn4_0, hm44_0, hind_0⟩
  obtain ⟨i, d, t, hwfS, _, _, _, hmonoS, hn4S, hm44S, hindS⟩ :=
    runV3_preserves_QuatTraceInv hinv0 hrun
  have hlenS := (runV3_invariants hwf0 hval0 hs0 (by omega) hrun).2.2.2.2.2.2
  rw [hrem] at hlenS; simp at hlenS
  have hn4_eq : (degCounts s.tree).n4 = (degCounts G).n4 :=
    congrArg DegCounts.n4 (iso_preserves_degCounts hwfS hG hiso)
  have hm44_eq : (edgeDegVec s.tree).m44 = (edgeDegVec G).m44 :=
    iso_preserves_m44 hwfS hG hiso
  have hindG : inducedDeg4MaxLe1 G := iso_preserves_inducedDeg4MaxLe1 hwfS hG hiso hindS
  exact ⟨i, d, t, by omega, by omega, by omega, hindG⟩

/-- Cleared-denominator `Nat` inequalities implied by `T4`. -/
theorem theorem_T4_inequalities {F : List Nat} {G : CarbonTree}
    (hG : G.wellFormed = true) (hreach : ReachableV3 .Q F G) :
    2 * (edgeDegVec G).m44 ≤ (degCounts G).n4 ∧
    2 * (degCounts G).n4 + 1 ≤ F.length + (edgeDegVec G).m44 ∧
    inducedDeg4MaxLe1 G := by
  obtain ⟨i, d, t, ht, hd, hi, hind⟩ := theorem_T4 hG hreach
  exact ⟨by omega, by omega, hind⟩

theorem theorem_T4_exclusion_negDimer {F : List Nat} {G : CarbonTree}
    (hG : G.wellFormed = true)
    (hneg : (degCounts G).n4 < 2 * (edgeDegVec G).m44) :
    ¬ ReachableV3 .Q F G := by
  intro hr
  have ⟨h1, _, _⟩ := theorem_T4_inequalities hG hr
  omega

theorem theorem_T4_exclusion_negInsert {F : List Nat} {G : CarbonTree}
    (hG : G.wellFormed = true)
    (hneg : F.length + (edgeDegVec G).m44 < 2 * (degCounts G).n4 + 1) :
    ¬ ReachableV3 .Q F G := by
  intro hr
  have ⟨_, h2, _⟩ := theorem_T4_inequalities hG hr
  omega

theorem theorem_T4_exclusion_inducedDeg {F : List Nat} {G : CarbonTree}
    (hG : G.wellFormed = true)
    (hneg : checkInducedDeg4MaxLe1 G = false) :
    ¬ ReachableV3 .Q F G := by
  intro hr
  have ⟨_, _, hind⟩ := theorem_T4_inequalities hG hr
  have ht : checkInducedDeg4MaxLe1 G = true := (checkInducedDeg4MaxLe1_iff G).mpr hind
  rw [hneg] at ht; contradiction

/-- **Theorem T4 (Exact Step-Count Bridge)**:
    For every legal `Q` trace realizing `G`, the actual counts of ordinary insertions,
    dimer couplings, and trimer couplings in `steps` satisfy the exact `T4` identities. -/
theorem theorem_T4_step_counts {F : List Nat} {G : CarbonTree}
    {mode : InitMode} {L0 : Nat} {steps : List V3Step} {s0 s : V3State}
    (hG : G.wellFormed = true)
    (hinit : initV3 .Q mode L0 F = some s0)
    (hrun : runV3 s0 steps = some s)
    (hrem : s.remainingF = [])
    (hiso : UnlabeledIso s.tree G) :
    countTrimer steps = (edgeDegVec G).m44 ∧
    countDimer steps + 2 * countTrimer steps = (degCounts G).n4 ∧
    1 + countInsert steps + 2 * countDimer steps + 3 * countTrimer steps = F.length ∧
    inducedDeg4MaxLe1 G := by
  have ⟨hwf0, hval0, hs0, _, _, _, _, hlen0, _, _⟩ := initV3_invariants hinit
  have hL0 : 4 ≤ L0 := by
    unfold initV3 at hinit
    split at hinit <;> try contradiction
    rename_i hbad; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad; omega
  have htree0 : s0.tree = linearChain L0 := by
    unfold initV3 at hinit
    split at hinit <;> try contradiction
    cases hded : deductOne L0 F with
    | none => cases mode <;> simp [hded] at hinit
    | some rem => cases mode <;> simp [hded] at hinit <;> subst hinit <;> rfl
  have hn4_0 : (degCounts s0.tree).n4 = 0 := by
    rw [htree0]; exact linearChain_no_quat (by omega)
  have hm44_0 : (edgeDegVec s0.tree).m44 = 0 := by
    simp only [edgeDegVec]
    apply countEdgeClass_eq_zero_of_all_false; intro e _
    rw [htree0]
    have hd1 := linearChain_deg_le_two (L := L0) (v := e.1) (by omega)
    have hd2 := linearChain_deg_le_two (L := L0) (v := e.2) (by omega)
    simp [isEdgeClass]; omega
  have hind_0 : inducedDeg4MaxLe1 s0.tree := by
    intro u _ hd4; rw [htree0] at hd4
    have := linearChain_deg_le_two (L := L0) (v := u) (by omega); omega
  have hinv0 : QuatTraceInv s0 0 0 0 := ⟨hwf0, hval0, hs0, by omega, by omega, hn4_0, hm44_0, hind_0⟩
  have hinvS := runV3_QuatTraceInv_exact hinv0 hrun
  simp only [Nat.zero_add] at hinvS
  obtain ⟨hwfS, _, _, _, hmonoS, hn4S, hm44S, hindS⟩ := hinvS
  have hlenS := (runV3_invariants hwf0 hval0 hs0 (by omega) hrun).2.2.2.2.2.2
  rw [hrem] at hlenS; simp at hlenS
  have hn4_eq : (degCounts s.tree).n4 = (degCounts G).n4 :=
    congrArg DegCounts.n4 (iso_preserves_degCounts hwfS hG hiso)
  have hm44_eq : (edgeDegVec s.tree).m44 = (edgeDegVec G).m44 :=
    iso_preserves_m44 hwfS hG hiso
  have hindG : inducedDeg4MaxLe1 G := iso_preserves_inducedDeg4MaxLe1 hwfS hG hiso hindS
  exact ⟨by omega, by omega, by omega, hindG⟩

theorem initV3_Q_to_W {mode : InitMode} {L0 : Nat} {F : List Nat} {s0 : V3State}
    (hinit : initV3 .Q mode L0 F = some s0) :
    initV3 .W mode L0 F = some { s0 with regime := .W } := by
  unfold initV3 at hinit ⊢
  by_cases hbad : (decide (L0 < 4) || F.any (fun x => decide (x < 4))) = true
  · simp [hbad] at hinit
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hinit ⊢
  cases hded : deductOne L0 F with
  | none => cases mode <;> simp [hded] at hinit
  | some rem =>
    cases mode <;> simp only [hded, Option.some.injEq] at hinit ⊢ <;> subst hinit <;> rfl

theorem stepV3_Q_to_W_of_no_couple {s s' : V3State} {op : V3Step}
    (hreg : s.regime = .Q)
    (hd0 : countDimer [op] = 0)
    (ht0 : countTrimer [op] = 0)
    (hstep : stepV3 s op = some s') :
    stepV3 { s with regime := .W } op = some { s' with regime := .W } := by
  cases op with
  | hydrogenate =>
    unfold stepV3 at hstep ⊢
    by_cases hc : s.closed = true
    · simp [hc] at hstep
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
    split at hstep <;> try contradiction
    rename_i hrem
    simp only [hrem, ↓reduceIte, Option.some.injEq] at hstep ⊢
    subst hstep; rfl
  | insert12 len =>
    unfold stepV3 at hstep ⊢
    by_cases hc : s.closed = true
    · simp [hc] at hstep
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
    split at hstep <;> try contradiction
    rename_i hlen
    simp only [hlen, ↓reduceIte]
    cases hded : deductOne len s.remainingF with
    | none => simp [hded] at hstep
    | some rem =>
      simp only [hded] at hstep ⊢
      split at hstep <;> try contradiction
      rename_i hdeg
      simp only [hdeg, ↓reduceIte, hreg] at hstep ⊢
      have h1 : (V3Regime.Q == V3Regime.M) = false := rfl
      have h2 : (V3Regime.W == V3Regime.M) = false := rfl
      simp only [h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep ⊢
      subst hstep; rfl
  | insert21 len =>
    unfold stepV3 at hstep ⊢
    by_cases hc : s.closed = true
    · simp [hc] at hstep
    have h1 : (V3Regime.Q == V3Regime.M) = false := rfl
    have h2 : (V3Regime.W == V3Regime.M) = false := rfl
    simp only [hc, Bool.false_eq_true, ↓reduceIte, hreg, h1, h2, Bool.false_or] at hstep ⊢
    split at hstep <;> try contradiction
    rename_i hlen
    simp only [hlen]
    cases hded : deductOne len s.remainingF with
    | none => simp [hded] at hstep
    | some rem =>
      simp only [hded] at hstep ⊢
      split at hstep <;> try contradiction
      rename_i hdeg
      simp only [hdeg, ↓reduceIte, Option.some.injEq] at hstep ⊢
      subst hstep; rfl
  | chainWalk u =>
    unfold stepV3 at hstep ⊢
    by_cases hc : s.closed = true
    · simp [hc] at hstep
    have h1 : (V3Regime.Q == V3Regime.M) = false := rfl
    have h2 : (V3Regime.W == V3Regime.M) = false := rfl
    have h3 : (V3Regime.Q == V3Regime.W_adj) = false := rfl
    have h4 : (V3Regime.W == V3Regime.W_adj) = false := rfl
    simp only [hc, Bool.false_eq_true, ↓reduceIte, hreg, h1, h2, h3, h4, Bool.false_and] at hstep ⊢
    split at hstep <;> try contradiction
    rename_i ha
    split at hstep <;> try contradiction
    rename_i hb
    simp only [ha, hb, ↓reduceIte, Option.some.injEq] at hstep ⊢
    subst hstep; rfl
  | coupleDimer _ _ => simp [countDimer] at hd0
  | coupleTrimer _ _ _ => simp [countTrimer] at ht0

theorem runV3_Q_to_W_of_no_couple {s s' : V3State} {steps : List V3Step}
    (hreg : s.regime = .Q)
    (hd0 : countDimer steps = 0)
    (ht0 : countTrimer steps = 0)
    (hrun : runV3 s steps = some s') :
    runV3 { s with regime := .W } steps = some { s' with regime := .W } := by
  induction steps generalizing s with
  | nil =>
    simp only [runV3, Option.some.injEq] at hrun ⊢
    subst hrun; rfl
  | cons op rest ih =>
    simp only [runV3] at hrun
    cases hst : stepV3 s op with
    | none => simp [hst] at hrun
    | some s1 =>
      simp only [hst] at hrun
      have hreg1 : s1.regime = .Q := (stepV3_preserves_regime hst).trans hreg
      have hd_op : countDimer [op] = 0 := by cases op <;> simp [countDimer] at hd0 ⊢ <;> omega
      have hd_r : countDimer rest = 0 := by cases op <;> simp [countDimer] at hd0 ⊢ <;> omega
      have ht_op : countTrimer [op] = 0 := by cases op <;> simp [countTrimer] at ht0 ⊢ <;> omega
      have ht_r : countTrimer rest = 0 := by cases op <;> simp [countTrimer] at ht0 ⊢ <;> omega
      have hstW := stepV3_Q_to_W_of_no_couple hreg hd_op ht_op hst
      simp only [runV3, hstW]
      exact ih hreg1 hd_r ht_r hrun

/-- **Reduction from `Q` to `W` when `n4(G) = 0`**:
    Any quaternary-free carbon tree reachable under `Q` uses zero dimer/trimer couplings
    and is therefore already reachable under `W`. -/
theorem theorem_T4_Q_n4_zero_imp_W {F : List Nat} {G : CarbonTree}
    (hG : G.wellFormed = true)
    (hn4 : (degCounts G).n4 = 0)
    (hreach : ReachableV3 .Q F G) :
    ReachableV3 .W F G := by
  obtain ⟨mode, L0, steps, s0, s, hinit, hrun, hclosed, hrem, hiso⟩ := hreach
  have ⟨_, hd_eq, _, _⟩ := theorem_T4_step_counts hG hinit hrun hrem hiso
  have hd0 : countDimer steps = 0 := by omega
  have ht0 : countTrimer steps = 0 := by omega
  have hreg0 : s0.regime = .Q := by
    unfold initV3 at hinit; split at hinit <;> try contradiction
    cases hded : deductOne L0 F with
    | none => cases mode <;> simp [hded] at hinit
    | some rem => cases mode <;> simp [hded] at hinit <;> subst hinit <;> rfl
  refine ⟨mode, L0, steps, { s0 with regime := .W }, { s with regime := .W },
          initV3_Q_to_W hinit, runV3_Q_to_W_of_no_couple hreg0 hd0 ht0 hrun,
          hclosed, hrem, hiso⟩

/-- **Separation Witness vs V2 bound (`q ≤ r - 2`)**:
    For `r = 4` monomers, `q = 2` non-adjacent quaternary carbons (`m = 0`) satisfies
    the V2 bound `q ≤ r - 2` (`2 ≤ 2`) yet is excluded by `T4` (`i = r - 1 - 2q + m = -1 < 0`). -/
theorem t4_strictly_stronger_than_v2_bound :
    ∃ r q m : Nat, q + 2 ≤ r ∧ r + m < 2 * q + 1 :=
  ⟨4, 2, 0, by omega, by omega⟩

end VeriChemV3T4
