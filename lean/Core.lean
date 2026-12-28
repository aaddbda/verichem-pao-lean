namespace VeriChemCore

/-- Finite rooted carbon skeleton constructed by incremental vertex attachment.
    Vertex 0 is the root; attaching adds vertex `t.numCarbons` bonded to `parent`. -/
inductive CarbonTree where
  | base : CarbonTree
  | attach : CarbonTree → Nat → CarbonTree
  deriving Repr, DecidableEq

/-- Number of carbon atoms in the skeleton. -/
def CarbonTree.numCarbons : CarbonTree → Nat
  | .base => 1
  | .attach t _ => t.numCarbons + 1

/-- Boolean check that every attached parent index already exists in the tree. -/
def CarbonTree.wellFormed : CarbonTree → Bool
  | .base => true
  | .attach t p => t.wellFormed && (p < t.numCarbons)

/-- Directed parent-child edge list of the skeleton (`(child, parent)`). -/
def CarbonTree.edges : CarbonTree → List (Nat × Nat)
  | .base => []
  | .attach t p => (t.numCarbons, p) :: t.edges

/-- Incidence count of vertex `v` in a single edge `e`. -/
def incCount (e : Nat × Nat) (v : Nat) : Nat :=
  (if e.1 == v then 1 else 0) + (if e.2 == v then 1 else 0)

/-- Degree of vertex `v` computed over an explicit edge list. -/
def degOfEdges : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | e :: es, v => incCount e v + degOfEdges es v

/-- Degree of carbon vertex `v` in tree `t`. -/
def CarbonTree.deg (t : CarbonTree) (v : Nat) : Nat :=
  degOfEdges t.edges v

/-- Sum of `f 0 + f 1 + ... + f (m - 1)`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumRange f m + f m

/-- Weighted endpoint sum across an edge list. -/
def edgeWeightSum (w : Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | e :: es => w e.1 + w e.2 + edgeWeightSum w es

/-- Predicate asserting carbon tetravalence bound (`deg v ≤ 4`) for all vertices. -/
def CarbonTree.ValidValence (t : CarbonTree) : Prop :=
  ∀ v, v < t.numCarbons → t.deg v ≤ 4

/-- Boolean valence check for decidable kernel verification. -/
def checkValenceAux (t : CarbonTree) : Nat → Bool
  | 0 => true
  | m + 1 => (t.deg m ≤ 4) && checkValenceAux t m

/-- Decidable tetravalence check over all carbons `0 .. numCarbons - 1`. -/
def CarbonTree.checkValence (t : CarbonTree) : Bool :=
  checkValenceAux t t.numCarbons

/-- Implicit hydrogen count under saturated tetravalent carbon (`∑ (4 - deg v)`). -/
def CarbonTree.numHydrogens (t : CarbonTree) : Nat :=
  sumRange (fun v => 4 - t.deg v) t.numCarbons

/-- Undirected adjacency test over an explicit edge list. -/
def areAdjacent (es : List (Nat × Nat)) (u v : Nat) : Prop :=
  (u, v) ∈ es ∨ (v, u) ∈ es

/-- Inductive reachability (undirected walk) over an edge list. -/
inductive HasWalk (es : List (Nat × Nat)) : Nat → Nat → Prop where
  | refl (v : Nat) : HasWalk es v v
  | step {u w v : Nat} : areAdjacent es u w → HasWalk es w v → HasWalk es u v

/-- Number of vertices `< m` satisfying predicate `pred`. -/
def countVerts (pred : Nat → Bool) (m : Nat) : Nat :=
  sumRange (fun v => if pred v then 1 else 0) m

/-- Number of edges in `es` with both endpoints satisfying `pred`. -/
def countSubEdges (pred : Nat → Bool) : List (Nat × Nat) → Nat
  | [] => 0
  | e :: es => (if pred e.1 && pred e.2 then 1 else 0) + countSubEdges pred es

/-- Number of internal edges of `t` inside a vertex subset `pred`. -/
def CarbonTree.internalEdges (t : CarbonTree) (pred : Nat → Bool) : Nat :=
  countSubEdges pred t.edges

/-- Cardinality of vertex subset `pred` in `t`. -/
def CarbonTree.cardSubset (t : CarbonTree) (pred : Nat → Bool) : Nat :=
  countVerts pred t.numCarbons

theorem numCarbons_pos (t : CarbonTree) : 1 ≤ t.numCarbons := by
  induction t with
  | base => simp [CarbonTree.numCarbons]
  | attach _ _ ih => simp [CarbonTree.numCarbons]

theorem edges_length (t : CarbonTree) : t.edges.length + 1 = t.numCarbons := by
  induction t with
  | base => simp [CarbonTree.edges, CarbonTree.numCarbons]
  | attach _ _ ih => simp [CarbonTree.edges, CarbonTree.numCarbons]; omega

theorem wellFormed_attach_iff (t : CarbonTree) (p : Nat) :
    (CarbonTree.attach t p).wellFormed = true ↔ t.wellFormed = true ∧ p < t.numCarbons := by
  simp [CarbonTree.wellFormed]

theorem wellFormed_edges_lt {t : CarbonTree} (hwf : t.wellFormed = true) :
    ∀ e ∈ t.edges, e.2 < e.1 ∧ e.1 < t.numCarbons := by
  induction t with
  | base => simp [CarbonTree.edges]
  | attach sub p ih =>
    have ⟨hwf', hp⟩ := (wellFormed_attach_iff sub p).mp hwf
    intro e he
    simp [CarbonTree.edges] at he
    rcases he with rfl | hmem
    · exact ⟨hp, by simp [CarbonTree.numCarbons]⟩
    · have ⟨h1, h2⟩ := ih hwf' e hmem
      exact ⟨h1, by simp [CarbonTree.numCarbons]; omega⟩

theorem degOfEdges_eq_zero_of_not_mem {es : List (Nat × Nat)} {v : Nat}
    (h : ∀ e ∈ es, e.1 ≠ v ∧ e.2 ≠ v) : degOfEdges es v = 0 := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    have ⟨h1, h2⟩ := h e (by simp)
    have hrest := ih (fun e' hm => h e' (by simp [hm]))
    simp [degOfEdges, incCount, h1, h2, hrest]

theorem deg_eq_zero_of_ge {t : CarbonTree} (hwf : t.wellFormed = true) {v : Nat}
    (hv : t.numCarbons ≤ v) : t.deg v = 0 := by
  apply degOfEdges_eq_zero_of_not_mem
  intro e he
  have ⟨h1, h2⟩ := wellFormed_edges_lt hwf e he
  omega

theorem deg_attach_self (t : CarbonTree) {p : Nat} (hwf : t.wellFormed = true)
    (hp : p < t.numCarbons) :
    (CarbonTree.attach t p).deg t.numCarbons = 1 := by
  have hzero : degOfEdges t.edges t.numCarbons = 0 :=
    deg_eq_zero_of_ge hwf (Nat.le_refl _)
  have hne : p ≠ t.numCarbons := by omega
  simp [CarbonTree.deg, CarbonTree.edges, degOfEdges, incCount, hzero, hne]

theorem deg_attach_parent (t : CarbonTree) {p : Nat}
    (hp : p < t.numCarbons) :
    (CarbonTree.attach t p).deg p = t.deg p + 1 := by
  have hne : t.numCarbons ≠ p := by omega
  simp [CarbonTree.deg, CarbonTree.edges, degOfEdges, incCount, hne]
  omega

theorem deg_attach_other (t : CarbonTree) {p v : Nat} (hp : v ≠ p) (hn : v ≠ t.numCarbons) :
    (CarbonTree.attach t p).deg v = t.deg v := by
  have h1 : t.numCarbons ≠ v := Ne.symm hn
  have h2 : p ≠ v := Ne.symm hp
  simp [CarbonTree.deg, CarbonTree.edges, degOfEdges, incCount, h1, h2]

theorem deg_attach_eq (t : CarbonTree) {p v : Nat} (hwf : t.wellFormed = true)
    (hp : p < t.numCarbons) :
    (CarbonTree.attach t p).deg v =
      if v = t.numCarbons then 1
      else if v = p then t.deg v + 1
      else t.deg v := by
  by_cases h1 : v = t.numCarbons
  · subst h1
    simp [deg_attach_self t hwf hp]
  · by_cases h2 : v = p
    · subst h2
      simp [h1, deg_attach_parent t hp]
    · simp [h1, h2, deg_attach_other t h2 h1]

theorem deg_pos_of_two_le {t : CarbonTree} (hwf : t.wellFormed = true)
    (hn : 2 ≤ t.numCarbons) {v : Nat} (hv : v < t.numCarbons) : 1 ≤ t.deg v := by
  induction t generalizing v with
  | base => simp [CarbonTree.numCarbons] at hn
  | attach sub p ih =>
    have ⟨hwf', hp⟩ := (wellFormed_attach_iff sub p).mp hwf
    rw [deg_attach_eq sub hwf' hp]
    by_cases h1 : v = sub.numCarbons
    · simp [h1]
    · by_cases h2 : v = p
      · subst h2
        have hne : v ≠ sub.numCarbons := by omega
        simp [hne]
      · simp [h1, h2]
        have hv' : v < sub.numCarbons := by
          simp [CarbonTree.numCarbons] at hv
          omega
        by_cases hsub : 2 ≤ sub.numCarbons
        · exact ih hwf' hsub hv'
        · have hpos := numCarbons_pos sub
          have hsub1 : sub.numCarbons = 1 := by omega
          omega

theorem degOfEdges_pos_of_mem {es : List (Nat × Nat)} {e : Nat × Nat} {v : Nat}
    (he : e ∈ es) (hinc : e.1 = v ∨ e.2 = v) : 1 ≤ degOfEdges es v := by
  induction es with
  | nil => simp at he
  | cons hd rest ih =>
    simp at he
    rcases he with rfl | hmem
    · rcases hinc with h1 | h2
      · simp [degOfEdges, incCount, h1]; omega
      · simp [degOfEdges, incCount, h2]; omega
    · have := ih hmem
      simp [degOfEdges]; omega

theorem deg_ge_two_of_two_edges {es : List (Nat × Nat)} {e1 e2 : Nat × Nat} {v : Nat}
    (h1 : e1 ∈ es) (h2 : e2 ∈ es) (hne : e1 ≠ e2)
    (hv1 : e1.1 = v ∨ e1.2 = v) (hv2 : e2.1 = v ∨ e2.2 = v) :
    2 ≤ degOfEdges es v := by
  induction es with
  | nil => simp at h1
  | cons hd rest ih =>
    simp at h1 h2
    rcases h1 with rfl | hm1
    · rcases h2 with rfl | hm2
      · exact absurd rfl hne
      · have hrest : 1 ≤ degOfEdges rest v := degOfEdges_pos_of_mem hm2 hv2
        have hhd : 1 ≤ incCount e1 v := by
          rcases hv1 with ha | hb
          · simp [incCount, ha]
          · simp [incCount, hb]
        simp [degOfEdges]; omega
    · rcases h2 with rfl | hm2
      · have hrest : 1 ≤ degOfEdges rest v := degOfEdges_pos_of_mem hm1 hv1
        have hhd : 1 ≤ incCount e2 v := by
          rcases hv2 with ha | hb
          · simp [incCount, ha]
          · simp [incCount, hb]
        simp [degOfEdges]; omega
      · have := ih hm1 hm2
        simp [degOfEdges]; omega

theorem no_leaf_leaf_edge {t : CarbonTree} (hwf : t.wellFormed = true)
    (hn : 3 ≤ t.numCarbons) {e : Nat × Nat} (he : e ∈ t.edges) :
    ¬ (t.deg e.1 = 1 ∧ t.deg e.2 = 1) := by
  induction t with
  | base => simp [CarbonTree.numCarbons] at hn
  | attach sub p ih =>
    have ⟨hwf', hp⟩ := (wellFormed_attach_iff sub p).mp hwf
    simp [CarbonTree.edges] at he
    rcases he with rfl | hmem
    · intro ⟨_, hdegp⟩
      have hdegp' : (CarbonTree.attach sub p).deg p = sub.deg p + 1 :=
        deg_attach_parent sub hp
      have hsub2 : 2 ≤ sub.numCarbons := by
        simp [CarbonTree.numCarbons] at hn
        omega
      have hppos : 1 ≤ sub.deg p := deg_pos_of_two_le hwf' hsub2 hp
      dsimp only at hdegp
      omega
    · intro ⟨h1, h2⟩
      have ⟨hlt, ha⟩ := wellFormed_edges_lt hwf' e hmem
      have hne1 : e.1 ≠ sub.numCarbons := by omega
      have hne2 : e.2 ≠ sub.numCarbons := by omega
      have hdeg1 : (CarbonTree.attach sub p).deg e.1 =
          if e.1 = p then sub.deg e.1 + 1 else sub.deg e.1 := by
        rw [deg_attach_eq sub hwf' hp]; simp [hne1]
      have hdeg2 : (CarbonTree.attach sub p).deg e.2 =
          if e.2 = p then sub.deg e.2 + 1 else sub.deg e.2 := by
        rw [deg_attach_eq sub hwf' hp]; simp [hne2]
      have hsub2 : 2 ≤ sub.numCarbons := by
        simp [CarbonTree.numCarbons] at hn
        omega
      have hp1 : 1 ≤ sub.deg e.1 := deg_pos_of_two_le hwf' hsub2 ha
      have hp2 : 1 ≤ sub.deg e.2 := deg_pos_of_two_le hwf' hsub2 (by omega)
      have he1_sub : sub.deg e.1 = 1 := by
        by_cases hc : e.1 = p
        · simp [hc] at hdeg1 h1; rw [hdeg1] at h1; rw [hc] at hp1; omega
        · simp [hc] at hdeg1; rw [← hdeg1]; exact h1
      have he2_sub : sub.deg e.2 = 1 := by
        by_cases hc : e.2 = p
        · simp [hc] at hdeg2 h2; rw [hdeg2] at h2; rw [hc] at hp2; omega
        · simp [hc] at hdeg2; rw [← hdeg2]; exact h2
      by_cases hsub3 : 3 ≤ sub.numCarbons
      · exact ih hwf' hsub3 hmem ⟨he1_sub, he2_sub⟩
      · have hsub_eq : sub.numCarbons = 2 := by omega
        have he1_eq : e.1 = 1 := by omega
        have he2_eq : e.2 = 0 := by omega
        by_cases hp0 : p = 0
        · rw [he2_eq, hp0] at hdeg2 h2; simp at hdeg2; rw [he2_eq] at hp2; omega
        · have hp_eq : p = 1 := by omega
          rw [he1_eq, hp_eq] at hdeg1 h1; simp at hdeg1; rw [he1_eq] at hp1; omega

theorem sumRange_add (f g : Nat → Nat) (m : Nat) :
    sumRange (fun v => f v + g v) m = sumRange f m + sumRange g m := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih => simp [sumRange, ih]; omega

theorem sumRange_indicator (w : Nat → Nat) {k m : Nat} (hk : k < m) :
    sumRange (fun v => if k == v then w v else 0) m = w k := by
  have hzero : ∀ n, n ≤ k → sumRange (fun v => if k == v then w v else 0) n = 0 := by
    intro n hn
    induction n with
    | zero => rfl
    | succ r ihr =>
      have hne : k ≠ r := by omega
      simp only [sumRange, beq_iff_eq, hne, ↓reduceIte, Nat.add_zero]
      have h' := ihr (by omega)
      simp only [beq_iff_eq] at h'
      exact h'
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [sumRange, beq_iff_eq]
    by_cases hkm : k = m
    · subst hkm
      have hz := hzero k (Nat.le_refl k)
      simp only [beq_iff_eq] at hz
      simp [hz]
    · have hklt : k < m := by omega
      have ihm := ih hklt
      simp only [beq_iff_eq] at ihm
      simp [ihm, hkm]

theorem sum_weighted_deg (w : Nat → Nat) (es : List (Nat × Nat)) (m : Nat)
    (hbounds : ∀ e ∈ es, e.1 < m ∧ e.2 < m) :
    sumRange (fun v => w v * degOfEdges es v) m = edgeWeightSum w es := by
  induction es with
  | nil =>
    simp [degOfEdges, edgeWeightSum]
    induction m with
    | zero => rfl
    | succ m ih => simp [sumRange, ih]
  | cons e rest ih =>
    have ⟨he1, he2⟩ := hbounds e (by simp)
    have hrest := ih (fun e' hm => hbounds e' (by simp [hm]))
    have hsplit : ∀ v,
        w v * degOfEdges (e :: rest) v =
          ((if e.1 == v then w v else 0) + (if e.2 == v then w v else 0)) +
          w v * degOfEdges rest v := by
      intro v
      simp [degOfEdges, incCount, Nat.mul_add]
      by_cases h1 : e.1 = v <;> by_cases h2 : e.2 = v <;> simp [h1, h2]
    have hsum_eq :
        sumRange (fun v => w v * degOfEdges (e :: rest) v) m =
          sumRange (fun v =>
            ((if e.1 == v then w v else 0) + (if e.2 == v then w v else 0)) +
            w v * degOfEdges rest v) m := by
      congr 1; funext v; exact hsplit v
    rw [hsum_eq, sumRange_add, sumRange_add, sumRange_indicator w he1,
      sumRange_indicator w he2, hrest]
    simp [edgeWeightSum]

theorem edgeWeightSum_const_one (es : List (Nat × Nat)) :
    edgeWeightSum (fun _ => 1) es = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons _ rest ih => simp [edgeWeightSum, ih]; omega

theorem sumDeg_eq {t : CarbonTree} (hwf : t.wellFormed = true) :
    sumRange t.deg t.numCarbons = 2 * t.edges.length := by
  have hb : ∀ e ∈ t.edges, e.1 < t.numCarbons ∧ e.2 < t.numCarbons := by
    intro e he
    have ⟨h1, h2⟩ := wellFormed_edges_lt hwf e he
    exact ⟨h2, by omega⟩
  have h := sum_weighted_deg (fun _ => 1) t.edges t.numCarbons hb
  simp [edgeWeightSum_const_one] at h
  exact h

theorem sumRange_const (c m : Nat) : sumRange (fun _ => c) m = c * m := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih => simp [sumRange, ih, Nat.mul_succ]

theorem sumRange_sub_deg {t : CarbonTree} (hval : t.ValidValence) :
    sumRange (fun v => 4 - t.deg v) t.numCarbons + sumRange t.deg t.numCarbons =
      4 * t.numCarbons := by
  have haux : ∀ m, m ≤ t.numCarbons →
      sumRange (fun v => 4 - t.deg v) m + sumRange t.deg m = 4 * m := by
    intro m hm
    induction m with
    | zero => simp [sumRange]
    | succ m ih =>
      have hv : t.deg m ≤ 4 := hval m (by omega)
      have ihm := ih (by omega)
      simp [sumRange]; omega
  exact haux t.numCarbons (Nat.le_refl _)

theorem alkane_stoichiometry {t : CarbonTree} (hwf : t.wellFormed = true)
    (hval : t.ValidValence) : t.numHydrogens = 2 * t.numCarbons + 2 := by
  have h1 := sumRange_sub_deg hval
  have h2 := sumDeg_eq hwf
  have h3 := edges_length t
  simp [CarbonTree.numHydrogens]
  omega

theorem checkValenceAux_sound {t : CarbonTree} {m : Nat}
    (h : checkValenceAux t m = true) : ∀ v, v < m → t.deg v ≤ 4 := by
  induction m with
  | zero => intro v hv; omega
  | succ m ih =>
    simp [checkValenceAux] at h
    intro v hv
    by_cases hvm : v = m
    · subst hvm; exact h.1
    · exact ih h.2 v (by omega)

theorem checkValence_sound {t : CarbonTree} (h : t.checkValence = true) :
    t.ValidValence :=
  checkValenceAux_sound h

theorem hasWalk_mono {es1 es2 : List (Nat × Nat)} {u v : Nat}
    (hsub : ∀ e ∈ es1, e ∈ es2) (hw : HasWalk es1 u v) : HasWalk es2 u v := by
  induction hw with
  | refl a => exact .refl a
  | step hadj _ ih =>
    apply HasWalk.step _ ih
    rcases hadj with h1 | h2
    · exact Or.inl (hsub _ h1)
    · exact Or.inr (hsub _ h2)

theorem connected_to_root {t : CarbonTree} (hwf : t.wellFormed = true)
    {v : Nat} (hv : v < t.numCarbons) : HasWalk t.edges v 0 := by
  induction t generalizing v with
  | base =>
    simp [CarbonTree.numCarbons] at hv
    have : v = 0 := by omega
    subst this
    exact .refl 0
  | attach sub p ih =>
    have ⟨hwf', hp⟩ := (wellFormed_attach_iff sub p).mp hwf
    have hsub : ∀ e ∈ sub.edges, e ∈ (CarbonTree.attach sub p).edges := by
      intro e he; simp [CarbonTree.edges, he]
    by_cases hvn : v = sub.numCarbons
    · subst hvn
      have hpwalk : HasWalk (CarbonTree.attach sub p).edges p 0 :=
        hasWalk_mono hsub (ih hwf' hp)
      exact .step (Or.inl (by simp [CarbonTree.edges])) hpwalk
    · have hv' : v < sub.numCarbons := by
        simp [CarbonTree.numCarbons] at hv; omega
      exact hasWalk_mono hsub (ih hwf' hv')

theorem forest_subset_excess_both {t : CarbonTree} (hwf : t.wellFormed = true)
    (pred : Nat → Bool) :
    t.internalEdges pred ≤ t.cardSubset pred ∧
    (1 ≤ t.cardSubset pred → t.internalEdges pred + 1 ≤ t.cardSubset pred) := by
  induction t with
  | base =>
    simp [CarbonTree.internalEdges, CarbonTree.cardSubset, CarbonTree.edges,
      CarbonTree.numCarbons, countSubEdges, countVerts, sumRange]
  | attach sub p ih =>
    have ⟨hwf', hp⟩ := (wellFormed_attach_iff sub p).mp hwf
    have ⟨ih1, ih2⟩ := ih hwf'
    have hcard : (CarbonTree.attach sub p).cardSubset pred =
        sub.cardSubset pred + (if pred sub.numCarbons then 1 else 0) := by
      simp [CarbonTree.cardSubset, CarbonTree.numCarbons, countVerts, sumRange]
    have hedges : (CarbonTree.attach sub p).internalEdges pred =
        sub.internalEdges pred + (if pred sub.numCarbons && pred p then 1 else 0) := by
      simp [CarbonTree.internalEdges, CarbonTree.edges, countSubEdges]; omega
    rw [hcard, hedges]
    have hp_pos : pred p = true → 1 ≤ sub.cardSubset pred := by
      intro hpp
      have haux : ∀ m, p < m → 1 ≤ countVerts pred m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ihm =>
          simp [countVerts, sumRange]
          by_cases hpm : p = m
          · subst hpm; simp [hpp]
          · have := ihm (by omega); simp [countVerts] at this; omega
      exact haux sub.numCarbons hp
    cases hn : pred sub.numCarbons <;> cases hpp : pred p <;> simp
    · exact ⟨ih1, ih2⟩
    · exact ⟨ih1, ih2⟩
    · exact ⟨by omega, by omega⟩
    · have := ih2 (hp_pos hpp); exact ⟨by omega, by omega⟩

theorem forest_subset_excess {t : CarbonTree} (hwf : t.wellFormed = true)
    (pred : Nat → Bool) : t.internalEdges pred ≤ t.cardSubset pred :=
  (forest_subset_excess_both hwf pred).1

theorem forest_subset_excess_strict {t : CarbonTree} (hwf : t.wellFormed = true)
    (pred : Nat → Bool) (hnonempty : 1 ≤ t.cardSubset pred) :
    t.internalEdges pred + 1 ≤ t.cardSubset pred :=
  (forest_subset_excess_both hwf pred).2 hnonempty

end VeriChemCore
