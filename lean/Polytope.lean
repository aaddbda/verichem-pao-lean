import Core

namespace VeriChemPolytope

open VeriChemCore

/-- Vertex counts grouped by degree class (1, 2, 3, 4). -/
structure DegCounts where
  n1 : Nat
  n2 : Nat
  n3 : Nat
  n4 : Nat
  deriving Repr, DecidableEq

/-- P9 9-dimensional edge-degree count vector `(m12, m13, m14, m22, m23, m24, m33, m34, m44)`. -/
structure EdgeDegVec where
  m12 : Nat
  m13 : Nat
  m14 : Nat
  m22 : Nat
  m23 : Nat
  m24 : Nat
  m33 : Nat
  m34 : Nat
  m44 : Nat
  deriving Repr, DecidableEq

/-- Total edge count recorded in an `EdgeDegVec`. -/
def EdgeDegVec.totalEdges (v : EdgeDegVec) : Nat :=
  v.m12 + v.m13 + v.m14 + v.m22 + v.m23 + v.m24 + v.m33 + v.m34 + v.m44

/-- Total vertex count recorded in a `DegCounts`. -/
def DegCounts.totalVerts (c : DegCounts) : Nat :=
  c.n1 + c.n2 + c.n3 + c.n4

/-- Compute vertex degree counts of a `CarbonTree`. -/
def degCounts (t : CarbonTree) : DegCounts :=
  { n1 := countVerts (fun v => t.deg v == 1) t.numCarbons
    n2 := countVerts (fun v => t.deg v == 2) t.numCarbons
    n3 := countVerts (fun v => t.deg v == 3) t.numCarbons
    n4 := countVerts (fun v => t.deg v == 4) t.numCarbons }

/-- Ordered pair classification for an undirected edge `(du, dv)`. -/
def isEdgeClass (du dv i j : Nat) : Bool :=
  (du == i && dv == j) || (du == j && dv == i)

/-- Count edges of class `{i, j}` in `es` using degree function `d`. -/
def countEdgeClass (d : Nat → Nat) (i j : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | e :: es => (if isEdgeClass (d e.1) (d e.2) i j then 1 else 0) + countEdgeClass d i j es

/-- Compute the P9 9D edge-degree count vector of a `CarbonTree`. -/
def edgeDegVec (t : CarbonTree) : EdgeDegVec :=
  let d := t.deg
  let es := t.edges
  { m12 := countEdgeClass d 1 2 es
    m13 := countEdgeClass d 1 3 es
    m14 := countEdgeClass d 1 4 es
    m22 := countEdgeClass d 2 2 es
    m23 := countEdgeClass d 2 3 es
    m24 := countEdgeClass d 2 4 es
    m33 := countEdgeClass d 3 3 es
    m34 := countEdgeClass d 3 4 es
    m44 := countEdgeClass d 4 4 es }

/-- Cleared-denominator P9 `P^0` cone inequalities (the 5 subset-excess facets
    `S ∈ {{3}, {4}, {2,3}, {2,4}, {3,4}}`; non-negativity holds structurally on `Nat`). -/
def InP0Cone (c : DegCounts) (v : EdgeDegVec) : Prop :=
  v.m33 ≤ c.n3 ∧
  v.m44 ≤ c.n4 ∧
  v.m22 + v.m23 + v.m33 ≤ c.n2 + c.n3 ∧
  v.m22 + v.m24 + v.m44 ≤ c.n2 + c.n4 ∧
  v.m33 + v.m34 + v.m44 ≤ c.n3 + c.n4

/-- Decidable check for the 5 subset-excess facets of `P^0`. -/
def checkP0Cone (c : DegCounts) (v : EdgeDegVec) : Bool :=
  (v.m33 ≤ c.n3) &&
  (v.m44 ≤ c.n4) &&
  (v.m22 + v.m23 + v.m33 ≤ c.n2 + c.n3) &&
  (v.m22 + v.m24 + v.m44 ≤ c.n2 + c.n4) &&
  (v.m33 + v.m34 + v.m44 ≤ c.n3 + c.n4)

/-- Contribution of vertex degree class `k` to an edge `(a, b)` with degree `d`. -/
def edgeWeightSumDegClass (d : Nat → Nat) (k : Nat) (es : List (Nat × Nat)) : Nat :=
  edgeWeightSum (fun v => if d v == k then 1 else 0) es

theorem class_sum_aux (k : Nat) (d : Nat → Nat) (es : List (Nat × Nat))
    (hvalid : ∀ e ∈ es, 1 ≤ d e.1 ∧ d e.1 ≤ 4 ∧ 1 ≤ d e.2 ∧ d e.2 ≤ 4 ∧
      ¬ (d e.1 = 1 ∧ d e.2 = 1)) :
    edgeWeightSumDegClass d k es =
      match k with
      | 1 => countEdgeClass d 1 2 es + countEdgeClass d 1 3 es + countEdgeClass d 1 4 es
      | 2 => countEdgeClass d 1 2 es + 2 * countEdgeClass d 2 2 es +
             countEdgeClass d 2 3 es + countEdgeClass d 2 4 es
      | 3 => countEdgeClass d 1 3 es + countEdgeClass d 2 3 es +
             2 * countEdgeClass d 3 3 es + countEdgeClass d 3 4 es
      | 4 => countEdgeClass d 1 4 es + countEdgeClass d 2 4 es +
             countEdgeClass d 3 4 es + 2 * countEdgeClass d 4 4 es
      | _ => 0 := by
  induction es with
  | nil =>
    match k with
    | 0 | 1 | 2 | 3 | 4 | _ + 5 =>
      simp [edgeWeightSumDegClass, edgeWeightSum, countEdgeClass]
  | cons e rest ih =>
    have ⟨h1l, h1u, h2l, h2u, hn11⟩ := hvalid e (by simp)
    have ihr := ih (fun e' hm => hvalid e' (by simp [hm]))
    have hd1 : d e.1 = 1 ∨ d e.1 = 2 ∨ d e.1 = 3 ∨ d e.1 = 4 := by omega
    have hd2 : d e.2 = 1 ∨ d e.2 = 2 ∨ d e.2 = 3 ∨ d e.2 = 4 := by omega
    match k with
    | 1 =>
      simp only [edgeWeightSumDegClass, edgeWeightSum, countEdgeClass, beq_iff_eq] at ihr ⊢
      rcases hd1 with a | a | a | a <;> rcases hd2 with b | b | b | b
      · exact absurd ⟨a, b⟩ hn11
      all_goals simp [isEdgeClass, a, b]; omega
    | 2 =>
      simp only [edgeWeightSumDegClass, edgeWeightSum, countEdgeClass, beq_iff_eq] at ihr ⊢
      rcases hd1 with a | a | a | a <;> rcases hd2 with b | b | b | b
      · exact absurd ⟨a, b⟩ hn11
      all_goals simp [isEdgeClass, a, b]; omega
    | 3 =>
      simp only [edgeWeightSumDegClass, edgeWeightSum, countEdgeClass, beq_iff_eq] at ihr ⊢
      rcases hd1 with a | a | a | a <;> rcases hd2 with b | b | b | b
      · exact absurd ⟨a, b⟩ hn11
      all_goals simp [isEdgeClass, a, b]; omega
    | 4 =>
      simp only [edgeWeightSumDegClass, edgeWeightSum, countEdgeClass, beq_iff_eq] at ihr ⊢
      rcases hd1 with a | a | a | a <;> rcases hd2 with b | b | b | b
      · exact absurd ⟨a, b⟩ hn11
      all_goals simp [isEdgeClass, a, b]; omega
    | 0 =>
      simp only [edgeWeightSumDegClass, edgeWeightSum, beq_iff_eq] at ihr ⊢
      have ha : d e.1 ≠ 0 := by omega
      have hb : d e.2 ≠ 0 := by omega
      simp [ha, hb, ihr]
    | n + 5 =>
      simp only [edgeWeightSumDegClass, edgeWeightSum, beq_iff_eq] at ihr ⊢
      have ha : d e.1 ≠ n + 5 := by omega
      have hb : d e.2 ≠ n + 5 := by omega
      simp [ha, hb, ihr]

theorem countVerts_deg_weighted (t : CarbonTree) (hwf : t.wellFormed = true)
    (k : Nat) :
    k * countVerts (fun v => t.deg v == k) t.numCarbons =
      edgeWeightSumDegClass t.deg k t.edges := by
  have hb : ∀ e ∈ t.edges, e.1 < t.numCarbons ∧ e.2 < t.numCarbons := by
    intro e he
    have ⟨h1, h2⟩ := wellFormed_edges_lt hwf e he
    exact ⟨h2, by omega⟩
  have h := sum_weighted_deg (fun v => if t.deg v == k then 1 else 0) t.edges t.numCarbons hb
  simp only [edgeWeightSumDegClass]
  rw [← h]
  have haux : ∀ m,
      k * countVerts (fun v => t.deg v == k) m =
        sumRange (fun v => (if t.deg v == k then 1 else 0) * t.deg v) m := by
    intro m
    induction m with
    | zero => simp [countVerts, sumRange]
    | succ m ih =>
      simp only [countVerts, sumRange, Nat.mul_add] at ih ⊢
      rw [ih]
      by_cases hm : t.deg m = k
      · simp [hm]
      · simp [hm]
  exact haux t.numCarbons

theorem edge_bounds_of_valid {t : CarbonTree} (hwf : t.wellFormed = true)
    (hval : t.ValidValence) (hn : 3 ≤ t.numCarbons) :
    ∀ e ∈ t.edges, 1 ≤ t.deg e.1 ∧ t.deg e.1 ≤ 4 ∧
      1 ≤ t.deg e.2 ∧ t.deg e.2 ≤ 4 ∧ ¬ (t.deg e.1 = 1 ∧ t.deg e.2 = 1) := by
  intro e he
  have ⟨hlt, ha⟩ := wellFormed_edges_lt hwf e he
  refine ⟨deg_pos_of_two_le hwf (by omega) ha,
          hval e.1 ha,
          deg_pos_of_two_le hwf (by omega) (by omega),
          hval e.2 (by omega),
          no_leaf_leaf_edge hwf hn he⟩

theorem degCounts_sum {t : CarbonTree} (hwf : t.wellFormed = true)
    (hval : t.ValidValence) (hn : 3 ≤ t.numCarbons) :
    (degCounts t).totalVerts = t.numCarbons := by
  have haux : ∀ m, m ≤ t.numCarbons →
      countVerts (fun v => t.deg v == 1) m +
      countVerts (fun v => t.deg v == 2) m +
      countVerts (fun v => t.deg v == 3) m +
      countVerts (fun v => t.deg v == 4) m = m := by
    intro m hm
    induction m with
    | zero => simp [countVerts, sumRange]
    | succ m ih =>
      have hlo : 1 ≤ t.deg m := deg_pos_of_two_le hwf (by omega) (by omega)
      have hhi : t.deg m ≤ 4 := hval m (by omega)
      have ihm := ih (by omega)
      have hd : t.deg m = 1 ∨ t.deg m = 2 ∨ t.deg m = 3 ∨ t.deg m = 4 := by omega
      simp [countVerts, sumRange] at ihm ⊢
      rcases hd with h | h | h | h <;> simp [h] <;> omega
  simpa [DegCounts.totalVerts, degCounts] using haux t.numCarbons (Nat.le_refl _)

theorem handshaking_deg1 {t : CarbonTree} (hwf : t.wellFormed = true)
    (hval : t.ValidValence) (hn : 3 ≤ t.numCarbons) :
    (edgeDegVec t).m12 + (edgeDegVec t).m13 + (edgeDegVec t).m14 = (degCounts t).n1 := by
  have h1 := countVerts_deg_weighted t hwf 1
  have h2 := class_sum_aux 1 t.deg t.edges (edge_bounds_of_valid hwf hval hn)
  simp only [Nat.one_mul] at h1
  simp only [edgeDegVec, degCounts]
  rw [h1, h2]; rfl

theorem handshaking_deg2 {t : CarbonTree} (hwf : t.wellFormed = true)
    (hval : t.ValidValence) (hn : 3 ≤ t.numCarbons) :
    (edgeDegVec t).m12 + 2 * (edgeDegVec t).m22 + (edgeDegVec t).m23 + (edgeDegVec t).m24 =
      2 * (degCounts t).n2 := by
  have h1 := countVerts_deg_weighted t hwf 2
  have h2 := class_sum_aux 2 t.deg t.edges (edge_bounds_of_valid hwf hval hn)
  simp only [edgeDegVec, degCounts]
  rw [h1, h2]; rfl

theorem handshaking_deg3 {t : CarbonTree} (hwf : t.wellFormed = true)
    (hval : t.ValidValence) (hn : 3 ≤ t.numCarbons) :
    (edgeDegVec t).m13 + (edgeDegVec t).m23 + 2 * (edgeDegVec t).m33 + (edgeDegVec t).m34 =
      3 * (degCounts t).n3 := by
  have h1 := countVerts_deg_weighted t hwf 3
  have h2 := class_sum_aux 3 t.deg t.edges (edge_bounds_of_valid hwf hval hn)
  simp only [edgeDegVec, degCounts]
  rw [h1, h2]; rfl

theorem handshaking_deg4 {t : CarbonTree} (hwf : t.wellFormed = true)
    (hval : t.ValidValence) (hn : 3 ≤ t.numCarbons) :
    (edgeDegVec t).m14 + (edgeDegVec t).m24 + (edgeDegVec t).m34 + 2 * (edgeDegVec t).m44 =
      4 * (degCounts t).n4 := by
  have h1 := countVerts_deg_weighted t hwf 4
  have h2 := class_sum_aux 4 t.deg t.edges (edge_bounds_of_valid hwf hval hn)
  simp only [edgeDegVec, degCounts]
  rw [h1, h2]; rfl

theorem degCounts_weighted_sum {t : CarbonTree} (hwf : t.wellFormed = true)
    (hval : t.ValidValence) (hn : 3 ≤ t.numCarbons) :
    (degCounts t).n1 + 2 * (degCounts t).n2 + 3 * (degCounts t).n3 + 4 * (degCounts t).n4 =
      2 * (t.numCarbons - 1) := by
  have h1 := handshaking_deg1 hwf hval hn
  have h2 := handshaking_deg2 hwf hval hn
  have h3 := handshaking_deg3 hwf hval hn
  have h4 := handshaking_deg4 hwf hval hn
  have hs : (edgeDegVec t).totalEdges = t.edges.length := by
    have haux : ∀ es : List (Nat × Nat),
        (∀ e ∈ es, 1 ≤ t.deg e.1 ∧ t.deg e.1 ≤ 4 ∧ 1 ≤ t.deg e.2 ∧ t.deg e.2 ≤ 4 ∧
          ¬ (t.deg e.1 = 1 ∧ t.deg e.2 = 1)) →
        countEdgeClass t.deg 1 2 es + countEdgeClass t.deg 1 3 es +
        countEdgeClass t.deg 1 4 es + countEdgeClass t.deg 2 2 es +
        countEdgeClass t.deg 2 3 es + countEdgeClass t.deg 2 4 es +
        countEdgeClass t.deg 3 3 es + countEdgeClass t.deg 3 4 es +
        countEdgeClass t.deg 4 4 es = es.length := by
      intro es hes
      induction es with
      | nil => simp [countEdgeClass]
      | cons e rest ih =>
        have ⟨h1l, h1u, h2l, h2u, hn11⟩ := hes e (by simp)
        have ihr := ih (fun e' hm => hes e' (by simp [hm]))
        have hd1 : t.deg e.1 = 1 ∨ t.deg e.1 = 2 ∨ t.deg e.1 = 3 ∨ t.deg e.1 = 4 := by omega
        have hd2 : t.deg e.2 = 1 ∨ t.deg e.2 = 2 ∨ t.deg e.2 = 3 ∨ t.deg e.2 = 4 := by omega
        simp only [countEdgeClass, List.length_cons]
        rcases hd1 with a | a | a | a <;> rcases hd2 with b | b | b | b
        · exact absurd ⟨a, b⟩ hn11
        all_goals simp [isEdgeClass, a, b]; omega
    exact haux t.edges (edge_bounds_of_valid hwf hval hn)
  have hl := edges_length t
  simp only [EdgeDegVec.totalEdges] at hs
  omega

theorem edgeDegVec_totalEdges {t : CarbonTree} (hwf : t.wellFormed = true)
    (hval : t.ValidValence) (hn : 3 ≤ t.numCarbons) :
    (edgeDegVec t).totalEdges + 1 = t.numCarbons := by
  have h1 := handshaking_deg1 hwf hval hn
  have h2 := handshaking_deg2 hwf hval hn
  have h3 := handshaking_deg3 hwf hval hn
  have h4 := handshaking_deg4 hwf hval hn
  have hw := degCounts_weighted_sum hwf hval hn
  simp only [EdgeDegVec.totalEdges]
  omega

theorem p9_affine_w_eq {t : CarbonTree} (hwf : t.wellFormed = true)
    (hval : t.ValidValence) (hn : 3 ≤ t.numCarbons) :
    18 * (edgeDegVec t).m12 + 16 * (edgeDegVec t).m13 + 15 * (edgeDegVec t).m14 +
    12 * (edgeDegVec t).m22 + 10 * (edgeDegVec t).m23 +  9 * (edgeDegVec t).m24 +
     8 * (edgeDegVec t).m33 +  7 * (edgeDegVec t).m34 +  6 * (edgeDegVec t).m44 =
      12 * t.numCarbons := by
  have h1 := handshaking_deg1 hwf hval hn
  have h2 := handshaking_deg2 hwf hval hn
  have h3 := handshaking_deg3 hwf hval hn
  have h4 := handshaking_deg4 hwf hval hn
  have hs := degCounts_sum hwf hval hn
  simp only [DegCounts.totalVerts] at hs
  omega

theorem countSubEdges_eq_class_pair (d : Nat → Nat) (a b : Nat) (hab : a ≠ b)
    (es : List (Nat × Nat)) :
    countSubEdges (fun v => (d v == a) || (d v == b)) es =
      countEdgeClass d a a es + countEdgeClass d a b es + countEdgeClass d b b es := by
  induction es with
  | nil => simp [countSubEdges, countEdgeClass]
  | cons e rest ih =>
    simp only [countSubEdges, countEdgeClass]
    by_cases h1a : d e.1 = a <;> by_cases h1b : d e.1 = b <;>
      by_cases h2a : d e.2 = a <;> by_cases h2b : d e.2 = b
    all_goals (try omega)
    all_goals simp [isEdgeClass, h1a, h1b, h2a, h2b, hab, Ne.symm hab]; omega

theorem countSubEdges_eq_class_single (d : Nat → Nat) (a : Nat)
    (es : List (Nat × Nat)) :
    countSubEdges (fun v => d v == a) es = countEdgeClass d a a es := by
  induction es with
  | nil => simp [countSubEdges, countEdgeClass]
  | cons e rest ih =>
    simp only [countSubEdges, countEdgeClass]
    by_cases h1 : d e.1 = a <;> by_cases h2 : d e.2 = a <;>
      simp [isEdgeClass, h1, h2, ih]

theorem countVerts_or_disjoint (p q : Nat → Bool) (m : Nat)
    (hdisj : ∀ v, ¬ (p v = true ∧ q v = true)) :
    countVerts (fun v => p v || q v) m = countVerts p m + countVerts q m := by
  induction m with
  | zero => simp [countVerts, sumRange]
  | succ m ih =>
    simp only [countVerts, sumRange]
    rw [show sumRange (fun v => if (p v || q v) = true then 1 else 0) m =
      sumRange (fun v => if p v = true then 1 else 0) m +
      sumRange (fun v => if q v = true then 1 else 0) m from ih]
    by_cases hp : p m = true <;> by_cases hq : q m = true
    · exact absurd ⟨hp, hq⟩ (hdisj m)
    · simp [hp, hq]; omega
    · simp [hp, hq]; omega
    · simp [hp, hq]

theorem tree_in_P0Cone {t : CarbonTree} (hwf : t.wellFormed = true) :
    InP0Cone (degCounts t) (edgeDegVec t) := by
  have hs3 := forest_subset_excess hwf (fun v => t.deg v == 3)
  have hs4 := forest_subset_excess hwf (fun v => t.deg v == 4)
  have hs23 := forest_subset_excess hwf (fun v => (t.deg v == 2) || (t.deg v == 3))
  have hs24 := forest_subset_excess hwf (fun v => (t.deg v == 2) || (t.deg v == 4))
  have hs34 := forest_subset_excess hwf (fun v => (t.deg v == 3) || (t.deg v == 4))
  simp only [CarbonTree.internalEdges, CarbonTree.cardSubset] at hs3 hs4 hs23 hs24 hs34
  rw [countSubEdges_eq_class_single] at hs3 hs4
  rw [countSubEdges_eq_class_pair t.deg 2 3 (by decide)] at hs23
  rw [countSubEdges_eq_class_pair t.deg 2 4 (by decide)] at hs24
  rw [countSubEdges_eq_class_pair t.deg 3 4 (by decide)] at hs34
  rw [countVerts_or_disjoint _ _ _ (by intro v ⟨h1, h2⟩; simp at h1 h2; omega)] at hs23 hs24 hs34
  exact ⟨hs3, hs4, hs23, hs24, hs34⟩

end VeriChemPolytope
