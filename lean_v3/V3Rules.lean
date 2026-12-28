import Core
import Polytope
import Catalysis
import SubPolytopes

namespace VeriChemV3Rules

open VeriChemCore
open VeriChemPolytope
open VeriChemCatalysis
open VeriChemSubPolytopes

-- ---------------------------------------------------------------------------
-- Section 1: Undirected adjacency & explicit tree isomorphism
-- ---------------------------------------------------------------------------

/-- Boolean undirected adjacency test over an edge list. -/
def adjBool (es : List (Nat × Nat)) (u v : Nat) : Bool :=
  es.contains (u, v) || es.contains (v, u)

theorem adjBool_eq_true_iff (es : List (Nat × Nat)) (u v : Nat) :
    adjBool es u v = true ↔ areAdjacent es u v := by
  simp [adjBool, areAdjacent]

theorem adjBool_symm (es : List (Nat × Nat)) (u v : Nat) :
    adjBool es u v = adjBool es v u := by
  simp [adjBool, Bool.or_comm]

theorem adjBool_irrefl_of_wf {t : CarbonTree} (hwf : t.wellFormed = true) (u : Nat) :
    adjBool t.edges u u = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hadj := (adjBool_eq_true_iff t.edges u u).mp h
  rcases hadj with hm | hm <;> (have ⟨h1, _⟩ := wellFormed_edges_lt hwf (u, u) hm; omega)

/-- Explicit graph isomorphism witnessing two labeled trees have the same unlabeled graph. -/
structure TreeIso (n1 : Nat) (es1 : List (Nat × Nat)) (n2 : Nat) (es2 : List (Nat × Nat)) where
  n_eq : n1 = n2
  fwd : Nat → Nat
  inv : Nat → Nat
  fwd_lt : ∀ u, u < n1 → fwd u < n2
  inv_lt : ∀ v, v < n2 → inv v < n1
  left_inv : ∀ u, u < n1 → inv (fwd u) = u
  right_inv : ∀ v, v < n2 → fwd (inv v) = v
  preserves_adj : ∀ u v, u < n1 → v < n1 →
    (areAdjacent es1 u v ↔ areAdjacent es2 (fwd u) (fwd v))

/-- Unlabeled tree isomorphism between two `CarbonTree`s. -/
def UnlabeledIso (t1 t2 : CarbonTree) : Prop :=
  Nonempty (TreeIso t1.numCarbons t1.edges t2.numCarbons t2.edges)

theorem UnlabeledIso_refl (t : CarbonTree) : UnlabeledIso t t :=
  ⟨{ n_eq := rfl
     fwd := id
     inv := id
     fwd_lt := fun _ h => h
     inv_lt := fun _ h => h
     left_inv := fun _ _ => rfl
     right_inv := fun _ _ => rfl
     preserves_adj := fun _ _ _ _ => Iff.rfl }⟩

theorem UnlabeledIso_symm {t1 t2 : CarbonTree} (h : UnlabeledIso t1 t2) :
    UnlabeledIso t2 t1 := by
  obtain ⟨iso⟩ := h
  refine ⟨{ n_eq := iso.n_eq.symm
            fwd := iso.inv
            inv := iso.fwd
            fwd_lt := iso.inv_lt
            inv_lt := iso.fwd_lt
            left_inv := iso.right_inv
            right_inv := iso.left_inv
            preserves_adj := ?_ }⟩
  intro u v hu hv
  have h1 := iso.preserves_adj (iso.inv u) (iso.inv v) (iso.inv_lt u hu) (iso.inv_lt v hv)
  rw [iso.right_inv u hu, iso.right_inv v hv] at h1
  exact h1.symm

theorem UnlabeledIso_trans {t1 t2 t3 : CarbonTree}
    (h12 : UnlabeledIso t1 t2) (h23 : UnlabeledIso t2 t3) :
    UnlabeledIso t1 t3 := by
  obtain ⟨a⟩ := h12
  obtain ⟨b⟩ := h23
  refine ⟨{ n_eq := a.n_eq.trans b.n_eq
            fwd := fun u => b.fwd (a.fwd u)
            inv := fun w => a.inv (b.inv w)
            fwd_lt := fun u hu => b.fwd_lt _ (a.fwd_lt u hu)
            inv_lt := fun w hw => a.inv_lt _ (b.inv_lt w hw)
            left_inv := fun u hu => by rw [b.left_inv _ (a.fwd_lt u hu), a.left_inv u hu]
            right_inv := fun w hw => by rw [a.right_inv _ (b.inv_lt w hw), b.right_inv w hw]
            preserves_adj := fun u v hu hv =>
              (a.preserves_adj u v hu hv).trans
                (b.preserves_adj _ _ (a.fwd_lt u hu) (a.fwd_lt v hv)) }⟩

theorem UnlabeledIso_numCarbons_eq {t1 t2 : CarbonTree} (h : UnlabeledIso t1 t2) :
    t1.numCarbons = t2.numCarbons := by
  obtain ⟨iso⟩ := h
  exact iso.n_eq

-- Helper: sumRange equals list map sum, and countVerts equals countP on List.range
theorem countVerts_eq_countP_range (p : Nat → Bool) (m : Nat) :
    countVerts p m = (List.range m).countP p := by
  induction m with
  | zero => simp [countVerts, sumRange]
  | succ m ih =>
    rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
    change countVerts p m + (if p m then 1 else 0) = _
    rw [ih]
    cases p m <;> simp

theorem countVerts_eq_zero_of_lt_eq_false {p : Nat → Bool} {m : Nat}
    (h : ∀ v, v < m → p v = false) : countVerts p m = 0 :=
  countVerts_eq_zero_of_all_false p m h

theorem nodup_map_injOn {α β : Type} {xs : List α} {f : α → β}
    (hnd : xs.Nodup) (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.nodup_cons, List.map_cons] at hnd ⊢
    refine ⟨?_, ih hnd.2 (fun a ha b hb heq =>
      hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) heq)⟩
    intro hmem
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
    have heq := hinj x (List.mem_cons_self ..) y (List.mem_cons_of_mem x hy) hfy.symm
    exact hnd.1 (heq ▸ hy)

theorem perm_sum_eq {xs ys : List Nat} (hp : xs.Perm ys) : xs.sum = ys.sum := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y rest => simp; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem list_getD_eq_getElem {xs : List Nat} {i : Nat} (hi : i < xs.length) :
    xs.getD i 0 = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih (by simp at hi; omega)

theorem list_getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) :
    xs.getD i 0 ∈ xs := by
  rw [list_getD_eq_getElem hi]
  exact List.getElem_mem hi

theorem perm_of_nodup_subset_len {α : Type} [DecidableEq α] {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hlen : xs.length = ys.length) :
    xs.Perm ys := by
  have hmem_iff : ∀ a, a ∈ xs ↔ a ∈ ys := by
    have haux : ∀ (as bs : List α), as.Nodup → bs.Nodup → (∀ a ∈ as, a ∈ bs) →
        as.length = bs.length → (∀ a, a ∈ bs → a ∈ as) := by
      intro as
      induction as with
      | nil =>
        intro bs _ _ _ hl a ha
        cases bs with
        | nil => simp at ha
        | cons _ _ => simp at hl
      | cons x rest ih =>
        intro bs hnd_a hnd_b hsb hl a ha
        simp only [List.nodup_cons] at hnd_a
        have hx_in : x ∈ bs := hsb x (List.mem_cons_self ..)
        by_cases hax : a = x
        · subst hax; exact List.mem_cons_self ..
        · have hmem_er : a ∈ bs.erase x := List.mem_erase_of_ne hax |>.mpr ha
          have hsub_er : ∀ y ∈ rest, y ∈ bs.erase x := by
            intro y hy
            have hne : y ≠ x := fun heq => hnd_a.1 (heq ▸ hy)
            exact (List.mem_erase_of_ne hne).mpr (hsb y (List.mem_cons_of_mem x hy))
          have hlen_er : rest.length = (bs.erase x).length := by
            rw [List.length_erase_of_mem hx_in]; simp at hl; omega
          exact List.mem_cons_of_mem x (ih (bs.erase x) hnd_a.2 (hnd_b.erase x) hsub_er hlen_er a hmem_er)
    intro a
    exact ⟨hsub a, haux xs ys hx hy hsub hlen a⟩
  exact (List.perm_ext_iff_of_nodup hx hy).mpr hmem_iff

/-- Bijection on `[0, n)` preserves `countVerts`. -/
theorem countVerts_bijection {n : Nat} {fwd inv : Nat → Nat} {p q : Nat → Bool}
    (hfwd_lt : ∀ u, u < n → fwd u < n)
    (hinv_lt : ∀ v, v < n → inv v < n)
    (hleft : ∀ u, u < n → inv (fwd u) = u)
    (hright : ∀ v, v < n → fwd (inv v) = v)
    (hpq : ∀ u, u < n → p u = q (fwd u)) :
    countVerts p n = countVerts q n := by
  rw [countVerts_eq_countP_range, countVerts_eq_countP_range]
  have hnodup_src : ((List.range n).map fwd).Nodup :=
    nodup_map_injOn List.nodup_range (fun a ha b hb heq => by
      have h1 := hleft a (List.mem_range.mp ha)
      have h2 := hleft b (List.mem_range.mp hb)
      rw [← h1, heq, h2])
  have hmem_iff : ∀ x, x ∈ (List.range n).map fwd ↔ x ∈ List.range n := by
    intro x
    constructor
    · intro hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      exact List.mem_range.mpr (hfwd_lt u (List.mem_range.mp hu))
    · intro hx
      have hxlt := List.mem_range.mp hx
      exact List.mem_map.mpr ⟨inv x, List.mem_range.mpr (hinv_lt x hxlt), hright x hxlt⟩
  have hperm : ((List.range n).map fwd).Perm (List.range n) :=
    (List.perm_ext_iff_of_nodup hnodup_src List.nodup_range).mpr hmem_iff
  have h1 : (List.range n).countP p = ((List.range n).map fwd).countP q := by
    rw [List.countP_map]
    exact List.countP_congr (fun u hu => by simp [hpq u (List.mem_range.mp hu)])
  rw [h1]
  exact hperm.countP_eq q

theorem countVerts_bijection_mn {m n : Nat} (hmn : m = n) {fwd inv : Nat → Nat} {p q : Nat → Bool}
    (hfwd_lt : ∀ u, u < m → fwd u < n)
    (hinv_lt : ∀ v, v < n → inv v < m)
    (hleft : ∀ u, u < m → inv (fwd u) = u)
    (hright : ∀ v, v < n → fwd (inv v) = v)
    (hpq : ∀ u, u < m → p u = q (fwd u)) :
    countVerts p m = countVerts q n := by
  subst hmn
  exact countVerts_bijection hfwd_lt hinv_lt hleft hright hpq

theorem countVerts_adjBool_eq_deg {t : CarbonTree} (hwf : t.wellFormed = true) {u : Nat}
    (hu : u < t.numCarbons) :
    countVerts (fun v => adjBool t.edges u v) t.numCarbons = t.deg u := by
  induction t generalizing u with
  | base =>
    simp [CarbonTree.numCarbons, CarbonTree.edges, CarbonTree.deg, degOfEdges,
      countVerts, sumRange, adjBool]
  | attach sub p ih =>
    have ⟨hwf', hp⟩ := (wellFormed_attach_iff sub p).mp hwf
    rw [deg_attach_eq sub hwf' hp]
    have hsplit : (CarbonTree.attach sub p).numCarbons = sub.numCarbons + 1 := rfl
    change countVerts (fun v => adjBool ((sub.numCarbons, p) :: sub.edges) u v)
      (sub.numCarbons + 1) = _
    change countVerts (fun v => adjBool ((sub.numCarbons, p) :: sub.edges) u v) sub.numCarbons +
      (if adjBool ((sub.numCarbons, p) :: sub.edges) u sub.numCarbons then 1 else 0) = _
    by_cases hself : u = sub.numCarbons
    · subst hself
      have hne_sp : sub.numCarbons ≠ p := by omega
      have hno_sub : ∀ v, v < sub.numCarbons →
          adjBool ((sub.numCarbons, p) :: sub.edges) sub.numCarbons v = (v == p) := by
        intro v hv
        have hnot1 : (sub.numCarbons, v) ∉ sub.edges := by
          intro hm; have ⟨_, hlt⟩ := wellFormed_edges_lt hwf' _ hm; omega
        have hnot2 : (v, sub.numCarbons) ∉ sub.edges := by
          intro hm; have ⟨_, hlt⟩ := wellFormed_edges_lt hwf' _ hm; omega
        have hne_v : v ≠ sub.numCarbons := by omega
        by_cases hvp : v = p
        · subst hvp; simp [adjBool]
        · simp [adjBool, hnot1, hnot2, hne_v, hvp]
      have hc : countVerts (fun v => adjBool ((sub.numCarbons, p) :: sub.edges) sub.numCarbons v)
          sub.numCarbons = 1 := by
        rw [countVerts_congr _ (fun v => v == p) sub.numCarbons hno_sub]
        have haux : ∀ m, p < m → countVerts (fun v => v == p) m = 1 := by
          intro m hm
          induction m with
          | zero => omega
          | succ m ihm =>
            change countVerts (fun v => v == p) m + (if m == p then 1 else 0) = 1
            by_cases hmp : m = p
            · rw [hmp]
              rw [countVerts_eq_zero_of_all_false (fun v => v == p) p
                (fun v hv => by simp [show v ≠ p by omega])]
              simp
            · rw [ihm (by omega)]; simp [hmp]
        exact haux sub.numCarbons hp
      have hlast : adjBool ((sub.numCarbons, p) :: sub.edges) sub.numCarbons sub.numCarbons = false :=
        adjBool_irrefl_of_wf hwf sub.numCarbons
      rw [hc, hlast]
      simp
    · have hu' : u < sub.numCarbons := by
        simp [CarbonTree.numCarbons] at hu; omega
      have hlast : adjBool ((sub.numCarbons, p) :: sub.edges) u sub.numCarbons = (u == p) := by
        have hnot1 : (u, sub.numCarbons) ∉ sub.edges := by
          intro hm; have ⟨_, hlt⟩ := wellFormed_edges_lt hwf' _ hm; omega
        have hnot2 : (sub.numCarbons, u) ∉ sub.edges := by
          intro hm; have ⟨_, hlt⟩ := wellFormed_edges_lt hwf' _ hm; omega
        by_cases hup : u = p
        · rw [hup]; simp [adjBool]
        · simp [adjBool, hnot1, hnot2, hself, hup]
      have hcongr : ∀ v, v < sub.numCarbons →
          adjBool ((sub.numCarbons, p) :: sub.edges) u v = adjBool sub.edges u v := by
        intro v hv
        have h1 : (u, v) ≠ (sub.numCarbons, p) := fun heq => hself (congrArg Prod.fst heq)
        have h2 : (v, u) ≠ (sub.numCarbons, p) := fun heq => by
          have := congrArg Prod.fst heq; omega
        simp [adjBool, h1, h2]
      rw [countVerts_congr _ (fun v => adjBool sub.edges u v) sub.numCarbons hcongr,
        ih hwf' hu', hlast]
      by_cases hup : u = p
      · rw [hup]; simp [show p ≠ sub.numCarbons by omega]
      · simp [hself, hup]

theorem deg_eq_countVerts_adjBool {t : CarbonTree} (hwf : t.wellFormed = true) {u : Nat}
    (hu : u < t.numCarbons) :
    t.deg u = countVerts (fun v => adjBool t.edges u v) t.numCarbons :=
  (countVerts_adjBool_eq_deg hwf hu).symm

/-- Every tree isomorphism preserves exact vertex degrees. -/
theorem iso_preserves_deg {t1 t2 : CarbonTree} (hwf1 : t1.wellFormed = true)
    (hwf2 : t2.wellFormed = true)
    (iso : TreeIso t1.numCarbons t1.edges t2.numCarbons t2.edges)
    {u : Nat} (hu : u < t1.numCarbons) :
    t1.deg u = t2.deg (iso.fwd u) := by
  rw [deg_eq_countVerts_adjBool hwf1 hu,
      deg_eq_countVerts_adjBool hwf2 (iso.fwd_lt u hu)]
  apply countVerts_bijection_mn iso.n_eq iso.fwd_lt iso.inv_lt iso.left_inv iso.right_inv
  intro v hv
  apply Bool.eq_iff_iff.mpr
  rw [adjBool_eq_true_iff, adjBool_eq_true_iff]
  exact iso.preserves_adj u v hu hv

/-- Every tree isomorphism preserves the degree-count vector `(n1, n2, n3, n4)`. -/
theorem iso_preserves_degCounts {t1 t2 : CarbonTree} (hwf1 : t1.wellFormed = true)
    (hwf2 : t2.wellFormed = true) (hiso : UnlabeledIso t1 t2) :
    degCounts t1 = degCounts t2 := by
  obtain ⟨iso⟩ := hiso
  have hk : ∀ k,
      countVerts (fun v => t1.deg v == k) t1.numCarbons =
      countVerts (fun v => t2.deg v == k) t2.numCarbons := by
    intro k
    apply countVerts_bijection_mn iso.n_eq iso.fwd_lt iso.inv_lt iso.left_inv iso.right_inv
    intro u hu
    rw [iso_preserves_deg hwf1 hwf2 iso hu]
  simp only [degCounts]
  rw [hk 1, hk 2, hk 3, hk 4]

theorem countVerts_indicator_cond (cond : Bool) (w m : Nat) (hw : w < m) :
    countVerts (fun v => cond && (v == w)) m = if cond then 1 else 0 := by
  cases cond
  · simp [countVerts_eq_zero_of_all_false]
  · simp only [Bool.true_and, ↓reduceIte]
    induction m with
    | zero => omega
    | succ m ihm =>
      change countVerts (fun v => v == w) m + (if m == w then 1 else 0) = 1
      by_cases hmw : m = w
      · rw [hmw, countVerts_eq_zero_of_all_false (fun v => v == w) w
          (fun v hv => by simp [show v ≠ w by omega])]
        simp
      · rw [ihm (by omega)]; simp [hmw]

theorem sumRange_indicator_cond (w : Nat) (cond : Bool) (m : Nat) (hw : w < m) :
    sumRange (fun u => if u == w && cond then 1 else 0) m = if cond then 1 else 0 := by
  induction m with
  | zero => omega
  | succ m ihm =>
    simp only [sumRange]
    by_cases hmw : m = w
    · rw [hmw]
      have hz : ∀ r, r ≤ w → sumRange (fun u => if u == w && cond then 1 else 0) r = 0 := by
        intro r hr
        induction r with
        | zero => rfl
        | succ r ihr =>
          change sumRange (fun u => if u == w && cond then 1 else 0) r +
            (if r == w && cond then 1 else 0) = 0
          have hne : (r == w) = false := beq_eq_false_iff_ne.mpr (by omega)
          rw [ihr (by omega), hne]; simp
      rw [hz w (Nat.le_refl _)]; simp
    · rw [ihm (by omega)]; simp [hmw]

/-- Express `2 * countEdgeClass t.deg k k t.edges` (for equal degree class `k`) as a double
    sum of ordered adjacent pairs of degree `k`. -/
theorem countEdgeClass_diag_eq_sum {t : CarbonTree} (hwf : t.wellFormed = true) (k : Nat) :
    2 * countEdgeClass t.deg k k t.edges =
      sumRange (fun u =>
        if t.deg u == k then
          countVerts (fun v => adjBool t.edges u v && (t.deg v == k)) t.numCarbons
        else 0) t.numCarbons := by
  have hnodup := carbonTree_edges_nodup hwf
  have hb := wellFormed_edges_lt hwf
  have haux : ∀ (es : List (Nat × Nat)), es.Nodup →
      (∀ e ∈ es, e.2 < e.1 ∧ e.1 < t.numCarbons) →
      2 * countEdgeClass t.deg k k es =
        sumRange (fun u =>
          if t.deg u == k then
            countVerts (fun v => adjBool es u v && (t.deg v == k)) t.numCarbons
          else 0) t.numCarbons := by
    intro es hnd hbd
    induction es with
    | nil =>
      simp only [countEdgeClass, Nat.mul_zero]
      have hz : ∀ m, sumRange (fun u =>
          if t.deg u == k then
            countVerts (fun v => adjBool [] u v && (t.deg v == k)) t.numCarbons
          else 0) m = 0 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [sumRange, ihm, Nat.zero_add]
          split
          · exact countVerts_eq_zero_of_all_false _ _ (fun _ _ => by simp [adjBool])
          · rfl
      exact (hz t.numCarbons).symm
    | cons e rest ih =>
      simp only [List.nodup_cons] at hnd
      have ⟨he_not_mem, hnd_rest⟩ := hnd
      have ⟨he_lt, he1_lt⟩ := hbd e (by simp)
      have he2_lt : e.2 < t.numCarbons := by omega
      have hbd_rest := fun e' hm => hbd e' (List.mem_cons_of_mem e hm)
      have hrev_not_mem : (e.2, e.1) ∉ rest := by
        intro hm; have ⟨hgt, _⟩ := hbd_rest _ hm; omega
      have hstep_sum : ∀ u, u < t.numCarbons →
          countVerts (fun v => adjBool (e :: rest) u v && (t.deg v == k)) t.numCarbons =
            countVerts (fun v => adjBool rest u v && (t.deg v == k)) t.numCarbons +
            (if u == e.1 && (t.deg e.2 == k) then 1 else 0) +
            (if u == e.2 && (t.deg e.1 == k) then 1 else 0) := by
        intro u _
        have hinc_val : ∀ v,
            (if adjBool (e :: rest) u v && (t.deg v == k) then 1 else 0) =
            (if adjBool rest u v && (t.deg v == k) then 1 else 0) +
            (if u == e.1 && v == e.2 && (t.deg v == k) then 1 else 0) +
            (if u == e.2 && v == e.1 && (t.deg v == k) then 1 else 0) := by
          intro v
          by_cases h1 : u = e.1 ∧ v = e.2
          · obtain ⟨rfl, rfl⟩ := h1
            have hnr : adjBool rest e.1 e.2 = false := by
              apply Bool.eq_false_iff.mpr; intro ha
              rcases (adjBool_eq_true_iff rest e.1 e.2).mp ha with hm | hm
              · exact he_not_mem hm
              · exact hrev_not_mem hm
            have hne : e.1 ≠ e.2 := by omega
            have hne' : e.2 ≠ e.1 := by omega
            have ha1 : adjBool (e :: rest) e.1 e.2 = true := by
              apply (adjBool_eq_true_iff _ _ _).mpr; exact Or.inl (List.mem_cons_self ..)
            rw [ha1, hnr]; simp [hne, hne']
          · by_cases h2 : u = e.2 ∧ v = e.1
            · obtain ⟨rfl, rfl⟩ := h2
              have hnr : adjBool rest e.2 e.1 = false := by
                apply Bool.eq_false_iff.mpr; intro ha
                rcases (adjBool_eq_true_iff rest e.2 e.1).mp ha with hm | hm
                · exact hrev_not_mem hm
                · exact he_not_mem hm
              have hne : e.2 ≠ e.1 := by omega
              have ha2 : adjBool (e :: rest) e.2 e.1 = true := by
                apply (adjBool_eq_true_iff _ _ _).mpr; exact Or.inr (List.mem_cons_self ..)
              rw [ha2, hnr]; simp [hne, Ne.symm hne]
            · have ha_eq : adjBool (e :: rest) u v = adjBool rest u v := by
                have hc1 : (u, v) ≠ e := fun heq => h1 ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
                have hc2 : (v, u) ≠ e := fun heq => h2 ⟨congrArg Prod.snd heq, congrArg Prod.fst heq⟩
                simp [adjBool, hc1, hc2]
              have hb1 : (u == e.1 && v == e.2) = false := by
                apply Bool.eq_false_iff.mpr; intro hc; simp [beq_iff_eq] at hc; exact h1 hc
              have hb2 : (u == e.2 && v == e.1) = false := by
                apply Bool.eq_false_iff.mpr; intro hc; simp [beq_iff_eq] at hc; exact h2 hc
              simp [ha_eq, hb1, hb2]
        have hsr : ∀ m,
            countVerts (fun v => adjBool (e :: rest) u v && (t.deg v == k)) m =
            countVerts (fun v => adjBool rest u v && (t.deg v == k)) m +
            countVerts (fun v => u == e.1 && v == e.2 && (t.deg v == k)) m +
            countVerts (fun v => u == e.2 && v == e.1 && (t.deg v == k)) m := by
          intro m
          induction m with
          | zero => simp [countVerts, sumRange]
          | succ m ihm =>
            change countVerts _ m + (if adjBool (e :: rest) u m && (t.deg m == k) then 1 else 0) =
              (countVerts _ m + (if adjBool rest u m && (t.deg m == k) then 1 else 0)) +
              (countVerts _ m + (if u == e.1 && m == e.2 && (t.deg m == k) then 1 else 0)) +
              (countVerts _ m + (if u == e.2 && m == e.1 && (t.deg m == k) then 1 else 0))
            rw [ihm, hinc_val m]; omega
        rw [hsr t.numCarbons]
        have hterm1 : countVerts (fun v => u == e.1 && v == e.2 && (t.deg v == k)) t.numCarbons =
            (if u == e.1 && (t.deg e.2 == k) then 1 else 0) := by
          have hc : ∀ v, (u == e.1 && v == e.2 && (t.deg v == k)) =
              ((u == e.1 && (t.deg e.2 == k)) && (v == e.2)) := by
            intro v
            by_cases hve : v = e.2
            · rw [hve, beq_self_eq_true, Bool.and_true, Bool.and_true]
            · rw [beq_eq_false_iff_ne.mpr hve, Bool.and_false, Bool.false_and, Bool.and_false]
          rw [countVerts_congr _ _ _ (fun v _ => hc v)]
          exact countVerts_indicator_cond _ e.2 t.numCarbons he2_lt
        have hterm2 : countVerts (fun v => u == e.2 && v == e.1 && (t.deg v == k)) t.numCarbons =
            (if u == e.2 && (t.deg e.1 == k) then 1 else 0) := by
          have hc : ∀ v, (u == e.2 && v == e.1 && (t.deg v == k)) =
              ((u == e.2 && (t.deg e.1 == k)) && (v == e.1)) := by
            intro v
            by_cases hve : v = e.1
            · rw [hve, beq_self_eq_true, Bool.and_true, Bool.and_true]
            · rw [beq_eq_false_iff_ne.mpr hve, Bool.and_false, Bool.false_and, Bool.and_false]
          rw [countVerts_congr _ _ _ (fun v _ => hc v)]
          exact countVerts_indicator_cond _ e.1 t.numCarbons he1_lt
        rw [hterm1, hterm2]
      have hsr_outer : ∀ m, m ≤ t.numCarbons →
          sumRange (fun u =>
            if t.deg u == k then
              countVerts (fun v => adjBool (e :: rest) u v && (t.deg v == k)) t.numCarbons
            else 0) m =
          sumRange (fun u =>
            if t.deg u == k then
              countVerts (fun v => adjBool rest u v && (t.deg v == k)) t.numCarbons
            else 0) m +
          sumRange (fun u => if u == e.1 && (t.deg e.1 == k) && (t.deg e.2 == k) then 1 else 0) m +
          sumRange (fun u => if u == e.2 && (t.deg e.1 == k) && (t.deg e.2 == k) then 1 else 0) m := by
        intro m hm
        induction m with
        | zero => simp [sumRange]
        | succ m ihm =>
          simp only [sumRange]
          rw [ihm (by omega), hstep_sum m (by omega)]
          have hne_e : e.1 ≠ e.2 := by omega
          by_cases hme1 : m = e.1
          · rw [hme1]; cases hd1 : t.deg e.1 == k <;> cases hd2 : t.deg e.2 == k <;>
              simp [hne_e] <;> omega
          · by_cases hme2 : m = e.2
            · rw [hme2]; cases hd1 : t.deg e.1 == k <;> cases hd2 : t.deg e.2 == k <;>
                simp [Ne.symm hne_e] <;> omega
            · cases hd : t.deg m == k <;> simp [hme1, hme2] <;> omega
      rw [hsr_outer t.numCarbons (Nat.le_refl _), ← ih hnd_rest hbd_rest]
      have ho1 := sumRange_indicator_cond e.1 ((t.deg e.1 == k) && (t.deg e.2 == k)) t.numCarbons he1_lt
      have ho2 := sumRange_indicator_cond e.2 ((t.deg e.1 == k) && (t.deg e.2 == k)) t.numCarbons he2_lt
      have heq1 : (fun u => if u == e.1 && (t.deg e.1 == k) && (t.deg e.2 == k) then 1 else 0) =
          (fun u => if u == e.1 && ((t.deg e.1 == k) && (t.deg e.2 == k)) then 1 else 0) := by
        funext u; simp [Bool.and_assoc]
      have heq2 : (fun u => if u == e.2 && (t.deg e.1 == k) && (t.deg e.2 == k) then 1 else 0) =
          (fun u => if u == e.2 && ((t.deg e.1 == k) && (t.deg e.2 == k)) then 1 else 0) := by
        funext u; simp [Bool.and_assoc]
      rw [heq1, heq2, ho1, ho2]
      simp only [countEdgeClass, isEdgeClass, Bool.or_self]
      cases (t.deg e.1 == k) <;> cases (t.deg e.2 == k) <;> simp <;> omega
  exact haux t.edges hnodup hb

theorem sumRange_bijection_mn {m n : Nat} (hmn : m = n) {fwd inv : Nat → Nat} {f g : Nat → Nat}
    (hfwd_lt : ∀ u, u < m → fwd u < n)
    (hinv_lt : ∀ v, v < n → inv v < m)
    (hleft : ∀ u, u < m → inv (fwd u) = u)
    (hright : ∀ v, v < n → fwd (inv v) = v)
    (hfg : ∀ u, u < m → f u = g (fwd u)) :
    sumRange f m = sumRange g n := by
  subst hmn
  have hsum_eq : ∀ h k, sumRange h k = ((List.range k).map h).sum := by
    intro h k
    induction k with
    | zero => simp [sumRange]
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      simp [sumRange, ih]
  rw [hsum_eq f m, hsum_eq g m]
  have hnodup_src : ((List.range m).map fwd).Nodup :=
    nodup_map_injOn List.nodup_range (fun a ha b hb heq => by
      have h1 := hleft a (List.mem_range.mp ha)
      have h2 := hleft b (List.mem_range.mp hb)
      rw [← h1, heq, h2])
  have hmem_iff : ∀ x, x ∈ (List.range m).map fwd ↔ x ∈ List.range m := by
    intro x
    constructor
    · intro hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      exact List.mem_range.mpr (hfwd_lt u (List.mem_range.mp hu))
    · intro hx
      have hxlt := List.mem_range.mp hx
      exact List.mem_map.mpr ⟨inv x, List.mem_range.mpr (hinv_lt x hxlt), hright x hxlt⟩
  have hperm : ((List.range m).map fwd).Perm (List.range m) :=
    (List.perm_ext_iff_of_nodup hnodup_src List.nodup_range).mpr hmem_iff
  have h1 : (List.range m).map f = ((List.range m).map fwd).map g := by
    rw [List.map_map]
    exact List.map_congr_left (fun u hu => hfg u (List.mem_range.mp hu))
  rw [h1]
  exact perm_sum_eq (hperm.map g)

/-- Every tree isomorphism preserves `m44` (and more generally any diagonal `m_{kk}`). -/
theorem iso_preserves_m_diag {t1 t2 : CarbonTree} (hwf1 : t1.wellFormed = true)
    (hwf2 : t2.wellFormed = true) (hiso : UnlabeledIso t1 t2) (k : Nat) :
    countEdgeClass t1.deg k k t1.edges = countEdgeClass t2.deg k k t2.edges := by
  obtain ⟨iso⟩ := hiso
  have h2eq :
      2 * countEdgeClass t1.deg k k t1.edges = 2 * countEdgeClass t2.deg k k t2.edges := by
    rw [countEdgeClass_diag_eq_sum hwf1 k, countEdgeClass_diag_eq_sum hwf2 k]
    apply sumRange_bijection_mn iso.n_eq iso.fwd_lt iso.inv_lt iso.left_inv iso.right_inv
    intro u hu
    rw [iso_preserves_deg hwf1 hwf2 iso hu]
    by_cases hdu : t2.deg (iso.fwd u) == k
    · simp only [hdu, ↓reduceIte]
      apply countVerts_bijection_mn iso.n_eq iso.fwd_lt iso.inv_lt iso.left_inv iso.right_inv
      intro v hv
      have hd_v := iso_preserves_deg hwf1 hwf2 iso hv
      have ha_uv : adjBool t1.edges u v = adjBool t2.edges (iso.fwd u) (iso.fwd v) := by
        apply Bool.eq_iff_iff.mpr
        rw [adjBool_eq_true_iff, adjBool_eq_true_iff]
        exact iso.preserves_adj u v hu hv
      rw [ha_uv, hd_v]
    · simp [hdu]
  omega

/-- Every tree isomorphism preserves `(edgeDegVec t).m44`. -/
theorem iso_preserves_m44 {t1 t2 : CarbonTree} (hwf1 : t1.wellFormed = true)
    (hwf2 : t2.wellFormed = true) (hiso : UnlabeledIso t1 t2) :
    (edgeDegVec t1).m44 = (edgeDegVec t2).m44 :=
  iso_preserves_m_diag hwf1 hwf2 hiso 4

/-- Express off-diagonal `countEdgeClass t.deg i j t.edges` (`i ≠ j`) as an ordered pair sum. -/
theorem countEdgeClass_offdiag_eq_sum {t : CarbonTree} (hwf : t.wellFormed = true)
    {i j : Nat} (hij : i ≠ j) :
    countEdgeClass t.deg i j t.edges =
      sumRange (fun u =>
        if t.deg u == i then
          countVerts (fun v => adjBool t.edges u v && (t.deg v == j)) t.numCarbons
        else 0) t.numCarbons := by
  have hnodup := carbonTree_edges_nodup hwf
  have hb := wellFormed_edges_lt hwf
  have haux : ∀ (es : List (Nat × Nat)), es.Nodup →
      (∀ e ∈ es, e.2 < e.1 ∧ e.1 < t.numCarbons) →
      countEdgeClass t.deg i j es =
        sumRange (fun u =>
          if t.deg u == i then
            countVerts (fun v => adjBool es u v && (t.deg v == j)) t.numCarbons
          else 0) t.numCarbons := by
    intro es hnd hbd
    induction es with
    | nil =>
      simp only [countEdgeClass]
      have hz : ∀ m, sumRange (fun u =>
          if t.deg u == i then
            countVerts (fun v => adjBool [] u v && (t.deg v == j)) t.numCarbons
          else 0) m = 0 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [sumRange, ihm, Nat.zero_add]
          split
          · exact countVerts_eq_zero_of_all_false _ _ (fun _ _ => by simp [adjBool])
          · rfl
      exact (hz t.numCarbons).symm
    | cons e rest ih =>
      simp only [List.nodup_cons] at hnd
      have ⟨he_not_mem, hnd_rest⟩ := hnd
      have ⟨he_lt, he1_lt⟩ := hbd e (by simp)
      have he2_lt : e.2 < t.numCarbons := by omega
      have hbd_rest := fun e' hm => hbd e' (List.mem_cons_of_mem e hm)
      have hrev_not_mem : (e.2, e.1) ∉ rest := by
        intro hm; have ⟨hgt, _⟩ := hbd_rest _ hm; omega
      have hstep_sum : ∀ u, u < t.numCarbons →
          countVerts (fun v => adjBool (e :: rest) u v && (t.deg v == j)) t.numCarbons =
            countVerts (fun v => adjBool rest u v && (t.deg v == j)) t.numCarbons +
            (if u == e.1 && (t.deg e.2 == j) then 1 else 0) +
            (if u == e.2 && (t.deg e.1 == j) then 1 else 0) := by
        intro u _
        have hinc_val : ∀ v,
            (if adjBool (e :: rest) u v && (t.deg v == j) then 1 else 0) =
            (if adjBool rest u v && (t.deg v == j) then 1 else 0) +
            (if u == e.1 && v == e.2 && (t.deg v == j) then 1 else 0) +
            (if u == e.2 && v == e.1 && (t.deg v == j) then 1 else 0) := by
          intro v
          by_cases h1 : u = e.1 ∧ v = e.2
          · obtain ⟨rfl, rfl⟩ := h1
            have hnr : adjBool rest e.1 e.2 = false := by
              apply Bool.eq_false_iff.mpr; intro ha
              rcases (adjBool_eq_true_iff rest e.1 e.2).mp ha with hm | hm
              · exact he_not_mem hm
              · exact hrev_not_mem hm
            have hne : e.1 ≠ e.2 := by omega
            have hne' : e.2 ≠ e.1 := by omega
            have ha1 : adjBool (e :: rest) e.1 e.2 = true := by
              apply (adjBool_eq_true_iff _ _ _).mpr; exact Or.inl (List.mem_cons_self ..)
            rw [ha1, hnr]; simp [hne, hne']
          · by_cases h2 : u = e.2 ∧ v = e.1
            · obtain ⟨rfl, rfl⟩ := h2
              have hnr : adjBool rest e.2 e.1 = false := by
                apply Bool.eq_false_iff.mpr; intro ha
                rcases (adjBool_eq_true_iff rest e.2 e.1).mp ha with hm | hm
                · exact hrev_not_mem hm
                · exact he_not_mem hm
              have hne : e.2 ≠ e.1 := by omega
              have ha2 : adjBool (e :: rest) e.2 e.1 = true := by
                apply (adjBool_eq_true_iff _ _ _).mpr; exact Or.inr (List.mem_cons_self ..)
              rw [ha2, hnr]; simp [hne, Ne.symm hne]
            · have ha_eq : adjBool (e :: rest) u v = adjBool rest u v := by
                have hc1 : (u, v) ≠ e := fun heq => h1 ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
                have hc2 : (v, u) ≠ e := fun heq => h2 ⟨congrArg Prod.snd heq, congrArg Prod.fst heq⟩
                simp [adjBool, hc1, hc2]
              have hb1 : (u == e.1 && v == e.2) = false := by
                apply Bool.eq_false_iff.mpr; intro hc; simp [beq_iff_eq] at hc; exact h1 hc
              have hb2 : (u == e.2 && v == e.1) = false := by
                apply Bool.eq_false_iff.mpr; intro hc; simp [beq_iff_eq] at hc; exact h2 hc
              simp [ha_eq, hb1, hb2]
        have hsr : ∀ m,
            countVerts (fun v => adjBool (e :: rest) u v && (t.deg v == j)) m =
            countVerts (fun v => adjBool rest u v && (t.deg v == j)) m +
            countVerts (fun v => u == e.1 && v == e.2 && (t.deg v == j)) m +
            countVerts (fun v => u == e.2 && v == e.1 && (t.deg v == j)) m := by
          intro m
          induction m with
          | zero => simp [countVerts, sumRange]
          | succ m ihm =>
            change countVerts _ m + (if adjBool (e :: rest) u m && (t.deg m == j) then 1 else 0) =
              (countVerts _ m + (if adjBool rest u m && (t.deg m == j) then 1 else 0)) +
              (countVerts _ m + (if u == e.1 && m == e.2 && (t.deg m == j) then 1 else 0)) +
              (countVerts _ m + (if u == e.2 && m == e.1 && (t.deg m == j) then 1 else 0))
            rw [ihm, hinc_val m]; omega
        rw [hsr t.numCarbons]
        have ht1 : countVerts (fun v => u == e.1 && v == e.2 && (t.deg v == j)) t.numCarbons =
            (if u == e.1 && (t.deg e.2 == j) then 1 else 0) := by
          have hc : ∀ v, (u == e.1 && v == e.2 && (t.deg v == j)) =
              ((u == e.1 && (t.deg e.2 == j)) && (v == e.2)) := by
            intro v
            by_cases hve : v = e.2
            · rw [hve, beq_self_eq_true, Bool.and_true, Bool.and_true]
            · rw [beq_eq_false_iff_ne.mpr hve, Bool.and_false, Bool.false_and, Bool.and_false]
          rw [countVerts_congr _ _ _ (fun v _ => hc v)]
          exact countVerts_indicator_cond _ e.2 t.numCarbons he2_lt
        have ht2 : countVerts (fun v => u == e.2 && v == e.1 && (t.deg v == j)) t.numCarbons =
            (if u == e.2 && (t.deg e.1 == j) then 1 else 0) := by
          have hc : ∀ v, (u == e.2 && v == e.1 && (t.deg v == j)) =
              ((u == e.2 && (t.deg e.1 == j)) && (v == e.1)) := by
            intro v
            by_cases hve : v = e.1
            · rw [hve, beq_self_eq_true, Bool.and_true, Bool.and_true]
            · rw [beq_eq_false_iff_ne.mpr hve, Bool.and_false, Bool.false_and, Bool.and_false]
          rw [countVerts_congr _ _ _ (fun v _ => hc v)]
          exact countVerts_indicator_cond _ e.1 t.numCarbons he1_lt
        rw [ht1, ht2]
      have hsr_outer : ∀ m, m ≤ t.numCarbons →
          sumRange (fun u =>
            if t.deg u == i then
              countVerts (fun v => adjBool (e :: rest) u v && (t.deg v == j)) t.numCarbons
            else 0) m =
          sumRange (fun u =>
            if t.deg u == i then
              countVerts (fun v => adjBool rest u v && (t.deg v == j)) t.numCarbons
            else 0) m +
          sumRange (fun u => if u == e.1 && (t.deg e.1 == i) && (t.deg e.2 == j) then 1 else 0) m +
          sumRange (fun u => if u == e.2 && (t.deg e.2 == i) && (t.deg e.1 == j) then 1 else 0) m := by
        intro m hm
        induction m with
        | zero => simp [sumRange]
        | succ m ihm =>
          simp only [sumRange]
          rw [ihm (by omega), hstep_sum m (by omega)]
          have hne_e : e.1 ≠ e.2 := by omega
          by_cases hme1 : m = e.1
          · rw [hme1]; cases hd1 : t.deg e.1 == i <;> cases hd2 : t.deg e.2 == j <;>
              simp [hne_e] <;> omega
          · by_cases hme2 : m = e.2
            · rw [hme2]; cases hd1 : t.deg e.2 == i <;> cases hd2 : t.deg e.1 == j <;>
                simp [Ne.symm hne_e] <;> omega
            · cases hd : t.deg m == i <;> simp [hme1, hme2] <;> omega
      rw [hsr_outer t.numCarbons (Nat.le_refl _), ← ih hnd_rest hbd_rest]
      have ho1 := sumRange_indicator_cond e.1 ((t.deg e.1 == i) && (t.deg e.2 == j)) t.numCarbons he1_lt
      have ho2 := sumRange_indicator_cond e.2 ((t.deg e.2 == i) && (t.deg e.1 == j)) t.numCarbons he2_lt
      have heq1 : (fun u => if u == e.1 && (t.deg e.1 == i) && (t.deg e.2 == j) then 1 else 0) =
          (fun u => if u == e.1 && ((t.deg e.1 == i) && (t.deg e.2 == j)) then 1 else 0) := by
        funext u; simp [Bool.and_assoc]
      have heq2 : (fun u => if u == e.2 && (t.deg e.2 == i) && (t.deg e.1 == j) then 1 else 0) =
          (fun u => if u == e.2 && ((t.deg e.2 == i) && (t.deg e.1 == j)) then 1 else 0) := by
        funext u; simp [Bool.and_assoc]
      rw [heq1, heq2, ho1, ho2]
      simp only [countEdgeClass, isEdgeClass]
      by_cases h1i : t.deg e.1 = i <;> by_cases h1j : t.deg e.1 = j <;>
        by_cases h2i : t.deg e.2 = i <;> by_cases h2j : t.deg e.2 = j
      all_goals try (exact absurd (h1i.symm.trans h1j) hij)
      all_goals try (exact absurd (h2i.symm.trans h2j) hij)
      all_goals (simp [h1i, h1j, h2i, h2j, hij, Ne.symm hij]; try omega)
  exact haux t.edges hnodup hb

theorem iso_preserves_m_offdiag {t1 t2 : CarbonTree} (hwf1 : t1.wellFormed = true)
    (hwf2 : t2.wellFormed = true) (hiso : UnlabeledIso t1 t2) {i j : Nat} (hij : i ≠ j) :
    countEdgeClass t1.deg i j t1.edges = countEdgeClass t2.deg i j t2.edges := by
  obtain ⟨iso⟩ := hiso
  rw [countEdgeClass_offdiag_eq_sum hwf1 hij, countEdgeClass_offdiag_eq_sum hwf2 hij]
  apply sumRange_bijection_mn iso.n_eq iso.fwd_lt iso.inv_lt iso.left_inv iso.right_inv
  intro u hu
  rw [iso_preserves_deg hwf1 hwf2 iso hu]
  by_cases hdu : t2.deg (iso.fwd u) == i
  · simp only [hdu, ↓reduceIte]
    apply countVerts_bijection_mn iso.n_eq iso.fwd_lt iso.inv_lt iso.left_inv iso.right_inv
    intro v hv
    have hd_v := iso_preserves_deg hwf1 hwf2 iso hv
    have ha_uv : adjBool t1.edges u v = adjBool t2.edges (iso.fwd u) (iso.fwd v) := by
      apply Bool.eq_iff_iff.mpr
      rw [adjBool_eq_true_iff, adjBool_eq_true_iff]
      exact iso.preserves_adj u v hu hv
    rw [ha_uv, hd_v]
  · simp [hdu]

/-- Every tree isomorphism preserves the full 9D P9 edge-degree vector. -/
theorem iso_preserves_edgeDegVec {t1 t2 : CarbonTree} (hwf1 : t1.wellFormed = true)
    (hwf2 : t2.wellFormed = true) (hiso : UnlabeledIso t1 t2) :
    edgeDegVec t1 = edgeDegVec t2 := by
  simp only [edgeDegVec]
  rw [iso_preserves_m_offdiag hwf1 hwf2 hiso (by decide : 1 ≠ 2),
      iso_preserves_m_offdiag hwf1 hwf2 hiso (by decide : 1 ≠ 3),
      iso_preserves_m_offdiag hwf1 hwf2 hiso (by decide : 1 ≠ 4),
      iso_preserves_m_diag hwf1 hwf2 hiso 2,
      iso_preserves_m_offdiag hwf1 hwf2 hiso (by decide : 2 ≠ 3),
      iso_preserves_m_offdiag hwf1 hwf2 hiso (by decide : 2 ≠ 4),
      iso_preserves_m_diag hwf1 hwf2 hiso 3,
      iso_preserves_m_offdiag hwf1 hwf2 hiso (by decide : 3 ≠ 4),
      iso_preserves_m_diag hwf1 hwf2 hiso 4]

-- ---------------------------------------------------------------------------
-- Section 2: Decidable bijection checker (zero shortcuts, two-way edges)
-- ---------------------------------------------------------------------------

/-- Look up index of `v` inside list `xs`, returning `xs.length` if absent. -/
def findIdxNat (v : Nat) : List Nat → Nat
  | [] => 0
  | x :: rest => if x == v then 0 else 1 + findIdxNat v rest

theorem findIdxNat_lt_of_mem {v : Nat} {xs : List Nat} (hm : v ∈ xs) :
    findIdxNat v xs < xs.length := by
  induction xs with
  | nil => simp at hm
  | cons x rest ih =>
    simp only [findIdxNat]
    by_cases hx : x = v
    · simp [hx]
    · simp only [beq_iff_eq, hx, ↓reduceIte, List.length_cons]
      simp only [List.mem_cons] at hm
      have hrest := ih (hm.resolve_left (Ne.symm hx))
      omega

theorem getD_findIdxNat_eq_of_mem {v : Nat} {xs : List Nat} (hm : v ∈ xs) :
    xs.getD (findIdxNat v xs) 0 = v := by
  induction xs with
  | nil => simp at hm
  | cons x rest ih =>
    simp only [findIdxNat]
    by_cases hx : x = v
    · simp [hx]
    · simp only [beq_iff_eq, hx, ↓reduceIte]
      simp only [List.mem_cons] at hm
      rw [show 1 + findIdxNat v rest = (findIdxNat v rest) + 1 by omega]
      exact ih (hm.resolve_left (Ne.symm hx))

theorem findIdxNat_getD_eq_of_nodup {xs : List Nat} (hnd : xs.Nodup) {i : Nat}
    (hi : i < xs.length) :
    findIdxNat (xs.getD i 0) xs = i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    simp only [List.nodup_cons] at hnd
    cases i with
    | zero => simp [findIdxNat]
    | succ i' =>
      have hi' : i' < rest.length := by simp at hi; omega
      have hmem : rest.getD i' 0 ∈ rest := list_getD_mem hi'
      have hne : x ≠ rest.getD i' 0 := fun heq => hnd.1 (heq ▸ hmem)
      simp only [List.getD_cons_succ, findIdxNat, beq_iff_eq, hne, ↓reduceIte]
      rw [ih hnd.2 hi']; omega

theorem nodup_of_len_and_all_range_mem {n : Nat} {bij : List Nat}
    (hlen : bij.length = n) (hcovers : ∀ v, v < n → v ∈ bij) : bij.Nodup := by
  have hperm : ((List.range n).map (fun v => findIdxNat v bij)).Perm (List.range n) := by
    have hinj : ∀ a ∈ List.range n, ∀ b ∈ List.range n,
        findIdxNat a bij = findIdxNat b bij → a = b := by
      intro a ha b hb heq
      have h1 := getD_findIdxNat_eq_of_mem (hcovers a (List.mem_range.mp ha))
      have h2 := getD_findIdxNat_eq_of_mem (hcovers b (List.mem_range.mp hb))
      rw [← h1, heq, h2]
    have hnd : ((List.range n).map (fun v => findIdxNat v bij)).Nodup :=
      nodup_map_injOn List.nodup_range hinj
    apply perm_of_nodup_subset_len hnd List.nodup_range
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      have hlt := findIdxNat_lt_of_mem (hcovers a (List.mem_range.mp ha))
      exact List.mem_range.mpr (by omega)
    · simp
  have hget_inj : ∀ i j, i < bij.length → j < bij.length →
      bij.getD i 0 = bij.getD j 0 → i = j := by
    intro i j hi hj heq
    have hmem_i : i ∈ (List.range n).map (fun v => findIdxNat v bij) :=
      hperm.mem_iff.mpr (List.mem_range.mpr (by omega))
    have hmem_j : j ∈ (List.range n).map (fun v => findIdxNat v bij) :=
      hperm.mem_iff.mpr (List.mem_range.mpr (by omega))
    obtain ⟨vi, hvi, hfi⟩ := List.mem_map.mp hmem_i
    obtain ⟨vj, hvj, hfj⟩ := List.mem_map.mp hmem_j
    have hgi := getD_findIdxNat_eq_of_mem (hcovers vi (List.mem_range.mp hvi))
    have hgj := getD_findIdxNat_eq_of_mem (hcovers vj (List.mem_range.mp hvj))
    rw [hfi] at hgi
    rw [hfj] at hgj
    have hveq : vi = vj := by rw [← hgi, heq, hgj]
    rw [← hfi, hveq, hfj]
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hlt heq
  rw [← list_getD_eq_getElem hi, ← list_getD_eq_getElem hj] at heq
  have := hget_inj i j hi hj heq
  omega

/-- Check that `bij` maps every vertex `e` of `es1` to an adjacent pair in `es2`. -/
def checkEdgesMapped (bij : List Nat) (es2 : List (Nat × Nat)) : List (Nat × Nat) → Bool
  | [] => true
  | (a, b) :: rest =>
    adjBool es2 (bij.getD a 0) (bij.getD b 0) && checkEdgesMapped bij es2 rest

/-- Check that `inv` maps every vertex `e` of `es2` to an adjacent pair in `es1`. -/
def checkEdgesBackMapped (bij : List Nat) (es1 : List (Nat × Nat)) : List (Nat × Nat) → Bool
  | [] => true
  | (a, b) :: rest =>
    adjBool es1 (findIdxNat a bij) (findIdxNat b bij) && checkEdgesBackMapped bij es1 rest

/-- Check that all integers `0 .. m - 1` appear in `bij`. -/
def checkCoversRange (bij : List Nat) : Nat → Bool
  | 0 => true
  | m + 1 => bij.contains m && checkCoversRange bij m

/-- Fast, kernel-decidable tree bijection verifier: checks `bij.length == n`,
    surjectivity onto `[0, n)` (which implies bijectivity by pigeonhole), and
    two-way edge preservation under `bij` and `findIdxNat`. -/
def checkBijection (n : Nat) (es1 es2 : List (Nat × Nat)) (bij : List Nat) : Bool :=
  (bij.length == n) &&
  bij.all (fun x => x < n) &&
  checkCoversRange bij n &&
  checkEdgesMapped bij es2 es1 &&
  checkEdgesBackMapped bij es1 es2

theorem checkCoversRange_sound {bij : List Nat} {m : Nat}
    (h : checkCoversRange bij m = true) : ∀ v, v < m → v ∈ bij := by
  induction m with
  | zero => intro v hv; omega
  | succ m ih =>
    simp only [checkCoversRange, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
    intro v hv
    by_cases hvm : v = m
    · subst hvm; exact h.1
    · exact ih h.2 v (by omega)

theorem checkEdgesMapped_sound {bij : List Nat} {es2 es1 : List (Nat × Nat)}
    (h : checkEdgesMapped bij es2 es1 = true) :
    ∀ e ∈ es1, areAdjacent es2 (bij.getD e.1 0) (bij.getD e.2 0) := by
  induction es1 with
  | nil => intro e hm; simp at hm
  | cons hd rest ih =>
    obtain ⟨a, b⟩ := hd
    simp only [checkEdgesMapped, Bool.and_eq_true] at h
    intro e hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm'
    · exact (adjBool_eq_true_iff es2 _ _).mp h.1
    · exact ih h.2 e hm'

theorem checkEdgesBackMapped_sound {bij : List Nat} {es1 es2 : List (Nat × Nat)}
    (h : checkEdgesBackMapped bij es1 es2 = true) :
    ∀ e ∈ es2, areAdjacent es1 (findIdxNat e.1 bij) (findIdxNat e.2 bij) := by
  induction es2 with
  | nil => intro e hm; simp at hm
  | cons hd rest ih =>
    obtain ⟨a, b⟩ := hd
    simp only [checkEdgesBackMapped, Bool.and_eq_true] at h
    intro e hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm'
    · exact (adjBool_eq_true_iff es1 _ _).mp h.1
    · exact ih h.2 e hm'

theorem checkBijection_sound {t1 t2 : CarbonTree} {bij : List Nat}
    (_hwf1 : t1.wellFormed = true) (_hwf2 : t2.wellFormed = true)
    (hn : t1.numCarbons = t2.numCarbons)
    (hok : checkBijection t1.numCarbons t1.edges t2.edges bij = true) :
    UnlabeledIso t1 t2 := by
  unfold checkBijection at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hlen, hall_lt⟩, hcov_b⟩, hfwd_e_b⟩, hback_e_b⟩ := hok
  have hcov := checkCoversRange_sound hcov_b
  have hnd := nodup_of_len_and_all_range_mem hlen hcov
  have hfwd_e := checkEdgesMapped_sound hfwd_e_b
  have hback_e := checkEdgesBackMapped_sound hback_e_b
  let fwd : Nat → Nat := fun u => bij.getD u 0
  let inv : Nat → Nat := fun v => findIdxNat v bij
  have hfwd_lt : ∀ u, u < t1.numCarbons → fwd u < t2.numCarbons := by
    intro u hu
    have hlt_len : u < bij.length := by omega
    have hmem : bij.getD u 0 ∈ bij := list_getD_mem hlt_len
    have := hall_lt _ hmem
    change bij.getD u 0 < t2.numCarbons
    omega
  have hinv_lt : ∀ v, v < t2.numCarbons → inv v < t1.numCarbons := by
    intro v hv
    have := findIdxNat_lt_of_mem (hcov v (by omega))
    change findIdxNat v bij < t1.numCarbons
    omega
  have hleft : ∀ u, u < t1.numCarbons → inv (fwd u) = u := by
    intro u hu
    exact findIdxNat_getD_eq_of_nodup hnd (by omega)
  have hright : ∀ v, v < t2.numCarbons → fwd (inv v) = v := by
    intro v hv
    exact getD_findIdxNat_eq_of_mem (hcov v (by omega))
  refine ⟨{ n_eq := hn
            fwd := fwd
            inv := inv
            fwd_lt := hfwd_lt
            inv_lt := hinv_lt
            left_inv := hleft
            right_inv := hright
            preserves_adj := ?_ }⟩
  intro u v hu hv
  constructor
  · intro hadj
    rcases hadj with hm | hm
    · exact hfwd_e (u, v) hm
    · have h := hfwd_e (v, u) hm
      rcases h with h1 | h2
      · exact Or.inr h1
      · exact Or.inl h2
  · intro hadj
    have h1 : areAdjacent t1.edges (inv (fwd u)) (inv (fwd v)) := by
      rcases hadj with hm | hm
      · exact hback_e (fwd u, fwd v) hm
      · have h := hback_e (fwd v, fwd u) hm
        rcases h with ha | hb
        · exact Or.inr ha
        · exact Or.inl hb
    rw [hleft u hu, hleft v hv] at h1
    exact h1

-- ---------------------------------------------------------------------------
-- Section 3: Feedstock multiset operations
-- ---------------------------------------------------------------------------

/-- Remove the first occurrence of `L` from feedstock list `F`. -/
def deductOne (L : Nat) : List Nat → Option (List Nat)
  | [] => none
  | x :: rest =>
    if x == L then some rest
    else (deductOne L rest).map (x :: ·)

/-- Remove two monomers `(L1, L2)` with multiplicity from `F`. -/
def deductTwo (L1 L2 : Nat) (F : List Nat) : Option (List Nat) :=
  match deductOne L1 F with
  | none => none
  | some F1 => deductOne L2 F1

/-- Remove three monomers `(L1, L2, L3)` with multiplicity from `F`. -/
def deductThree (L1 L2 L3 : Nat) (F : List Nat) : Option (List Nat) :=
  match deductTwo L1 L2 F with
  | none => none
  | some F2 => deductOne L3 F2

theorem deductOne_perm {L : Nat} {F F' : List Nat} (h : deductOne L F = some F') :
    F.Perm (L :: F') := by
  induction F generalizing F' with
  | nil => simp [deductOne] at h
  | cons x rest ih =>
    simp only [deductOne] at h
    by_cases hx : x = L
    · subst hx; simp at h; subst h; exact List.Perm.refl _
    · simp only [beq_iff_eq, hx, ↓reduceIte] at h
      cases hd : deductOne L rest with
      | none => simp [hd] at h
      | some rest' =>
        simp [hd] at h; subst h
        exact (List.Perm.cons x (ih hd)).trans (List.Perm.swap L x rest')

theorem deductOne_length {L : Nat} {F F' : List Nat} (h : deductOne L F = some F') :
    F.length = F'.length + 1 := by
  have := (deductOne_perm h).length_eq
  simp at this; omega

theorem deductOne_sum {L : Nat} {F F' : List Nat} (h : deductOne L F = some F') :
    F.sum = L + F'.sum := by
  have := perm_sum_eq (deductOne_perm h)
  simpa using this

theorem deductOne_all_ge {L c : Nat} {F F' : List Nat}
    (h : deductOne L F = some F') (hge : ∀ x ∈ F, c ≤ x) :
    c ≤ L ∧ ∀ x ∈ F', c ≤ x := by
  have hp := deductOne_perm h
  have h1 := hge L (hp.mem_iff.mpr (by simp))
  have h2 := fun x hx => hge x (hp.mem_iff.mpr (List.mem_cons_of_mem L hx))
  exact ⟨h1, h2⟩

theorem deductOne_of_mem {L : Nat} {F : List Nat} (hm : L ∈ F) :
    ∃ F', deductOne L F = some F' := by
  induction F with
  | nil => simp at hm
  | cons x rest ih =>
    simp only [deductOne]
    by_cases hx : x = L
    · subst hx; exact ⟨rest, by simp⟩
    · simp only [beq_iff_eq, hx, ↓reduceIte]
      simp only [List.mem_cons] at hm
      obtain ⟨rest', hr⟩ := ih (hm.resolve_left (Ne.symm hx))
      exact ⟨x :: rest', by simp [hr]⟩

theorem deductOne_of_perm {L : Nat} {F1 F2 : List Nat} {F1' : List Nat}
    (hp : F1.Perm F2) (h : deductOne L F1 = some F1') :
    ∃ F2', deductOne L F2 = some F2' ∧ F1'.Perm F2' := by
  have hmem : L ∈ F2 := hp.mem_iff.mp ((deductOne_perm h).mem_iff.mpr (by simp))
  obtain ⟨F2', h2⟩ := deductOne_of_mem hmem
  have hcons : (L :: F1').Perm (L :: F2') := (deductOne_perm h).symm.trans (hp.trans (deductOne_perm h2))
  exact ⟨F2', h2, (List.perm_cons L).mp hcons⟩

theorem deductTwo_perm {L1 L2 : Nat} {F F' : List Nat} (h : deductTwo L1 L2 F = some F') :
    F.Perm (L1 :: L2 :: F') := by
  unfold deductTwo at h
  cases h1 : deductOne L1 F with
  | none => simp [h1] at h
  | some F1 =>
    simp [h1] at h
    exact (deductOne_perm h1).trans (List.Perm.cons L1 (deductOne_perm h))

theorem deductThree_perm {L1 L2 L3 : Nat} {F F' : List Nat}
    (h : deductThree L1 L2 L3 F = some F') :
    F.Perm (L1 :: L2 :: L3 :: F') := by
  unfold deductThree at h
  cases h1 : deductTwo L1 L2 F with
  | none => simp [h1] at h
  | some F2 =>
    simp [h1] at h
    exact (deductTwo_perm h1).trans (List.Perm.cons L1 (List.Perm.cons L2 (deductOne_perm h)))

-- ---------------------------------------------------------------------------
-- Section 4: Approved macromonomer templates (no arbitrary bare CarbonTree!)
-- ---------------------------------------------------------------------------

/-- Approved vinylidene dimer macromonomer from monomers `(L1, L2)` (`L1, L2 ≥ 4`).
    Root `0` has degree `3`; every other vertex has degree `≤ 2`. -/
def mixedDimer (L1 L2 : Nat) : CarbonTree :=
  let t1 := CarbonTree.attach .base 0
  let t2 := attachChain t1 0 (L1 - 2)
  attachChain t2 0 L2

/-- Approved quaternary trimer macromonomer from monomers `(L1, L2, L3)` (`L1, L2, L3 ≥ 4`).
    Root `0` has degree `3`; vertex `L1` has degree `4` and is adjacent to root `0`;
    every other vertex has degree `≤ 2`. -/
def trimerQuatMacromonomer (L1 L2 L3 : Nat) : CarbonTree :=
  let t1 := CarbonTree.attach .base 0
  let t2 := attachChain t1 0 (L1 - 2)
  coupleAt t2 0 (mixedDimer L2 L3)

theorem mixedDimer_numCarbons {L1 L2 : Nat} (h1 : 2 ≤ L1) :
    (mixedDimer L1 L2).numCarbons = L1 + L2 := by
  simp only [mixedDimer, attachChain_numCarbons, CarbonTree.numCarbons]
  omega

theorem mixedDimer_wellFormed (L1 L2 : Nat) : (mixedDimer L1 L2).wellFormed = true := by
  simp only [mixedDimer]
  apply attachChain_wellFormed
  · apply attachChain_wellFormed
    · rfl
    · simp [CarbonTree.numCarbons]
  · simp [attachChain_numCarbons, CarbonTree.numCarbons]; omega

theorem mixedDimer_deg_root {L1 L2 : Nat} (h1 : 3 ≤ L1) (h2 : 1 ≤ L2) :
    (mixedDimer L1 L2).deg 0 = 3 := by
  simp only [mixedDimer]
  have hwf1 : (CarbonTree.attach .base 0).wellFormed = true := rfl
  have hwf2 : (attachChain (.attach .base 0) 0 (L1 - 2)).wellFormed = true :=
    attachChain_wellFormed (L1 - 2) hwf1 (by simp [CarbonTree.numCarbons])
  have hpos2 : 0 < (attachChain (.attach .base 0) 0 (L1 - 2)).numCarbons := numCarbons_pos _
  rw [attachChain_deg _ 0 L2 0 hwf2 hpos2]
  rw [attachChain_deg _ 0 (L1 - 2) 0 hwf1 (by simp [CarbonTree.numCarbons])]
  have hne1 : L1 - 2 ≠ 0 := by omega
  have hne2 : L2 ≠ 0 := by omega
  have hd1 : (CarbonTree.attach .base 0).deg 0 = 1 := rfl
  rw [hd1]; simp [CarbonTree.numCarbons, hne1, hne2, show (attachChain (.attach .base 0) 0 (L1 - 2)).numCarbons ≠ 0 by omega]

theorem mixedDimer_deg_pos_le_two {L1 L2 v : Nat} (h1 : 3 ≤ L1) (h2 : 1 ≤ L2) (hv : 0 < v) :
    (mixedDimer L1 L2).deg v ≤ 2 := by
  simp only [mixedDimer]
  have hwf1 : (CarbonTree.attach .base 0).wellFormed = true := rfl
  have hwf2 : (attachChain (.attach .base 0) 0 (L1 - 2)).wellFormed = true :=
    attachChain_wellFormed (L1 - 2) hwf1 (by simp [CarbonTree.numCarbons])
  have hpos2 : 0 < (attachChain (.attach .base 0) 0 (L1 - 2)).numCarbons := numCarbons_pos _
  rw [attachChain_deg _ 0 L2 v hwf2 hpos2]
  rw [attachChain_deg _ 0 (L1 - 2) v hwf1 (by simp [CarbonTree.numCarbons])]
  have hne1 : L1 - 2 ≠ 0 := by omega
  have hne2 : L2 ≠ 0 := by omega
  have hv0 : v ≠ 0 := by omega
  have hd1 : (CarbonTree.attach .base 0).deg v = if v = 1 then 1 else 0 := by
    simp only [CarbonTree.deg, CarbonTree.edges, degOfEdges, incCount, CarbonTree.numCarbons]
    by_cases hv1 : v = 1
    · simp [hv1]
    · simp [hv1, Ne.symm hv1, Ne.symm hv0]
  simp only [hne1, hne2, hv0, ↓reduceIte, CarbonTree.numCarbons, hd1]
  by_cases c1 : v < (attachChain (.attach .base 0) 0 (L1 - 2)).numCarbons
  · simp only [c1, ↓reduceIte]
    by_cases c2 : v < 1 + 1
    · simp [c2]; split <;> omega
    · simp [c2]; split <;> try omega
      split <;> omega
  · simp only [c1, ↓reduceIte]
    split <;> try omega
    split <;> omega

theorem mixedDimer_validValence {L1 L2 : Nat} (h1 : 3 ≤ L1) (h2 : 1 ≤ L2) :
    (mixedDimer L1 L2).ValidValence := by
  intro v _
  by_cases hv : v = 0
  · subst hv; rw [mixedDimer_deg_root h1 h2]; omega
  · have := mixedDimer_deg_pos_le_two h1 h2 (v := v) (by omega); omega

theorem trimerQuat_numCarbons {L1 L2 L3 : Nat} (h1 : 2 ≤ L1) (h2 : 2 ≤ L2) :
    (trimerQuatMacromonomer L1 L2 L3).numCarbons = L1 + L2 + L3 := by
  simp only [trimerQuatMacromonomer, coupleAt, mergeAux_numCarbons,
    attachChain_numCarbons, CarbonTree.numCarbons, mixedDimer_numCarbons h2]
  omega

theorem trimerQuat_wellFormed (L1 L2 L3 : Nat) :
    (trimerQuatMacromonomer L1 L2 L3).wellFormed = true := by
  simp only [trimerQuatMacromonomer, coupleAt]
  apply mergeAux_wellFormed
  · apply attachChain_wellFormed
    · rfl
    · simp [CarbonTree.numCarbons]
  · simp [attachChain_numCarbons, CarbonTree.numCarbons]; omega
  · exact mixedDimer_wellFormed L2 L3

theorem trimerQuat_deg {L1 L2 L3 v : Nat} (h1 : 3 ≤ L1) (h2 : 3 ≤ L2) (h3 : 1 ≤ L3) :
    (trimerQuatMacromonomer L1 L2 L3).deg v =
      if v = 0 then 3
      else if v = L1 then 4
      else if v < L1 then
        (attachChain (.attach .base 0) 0 (L1 - 2)).deg v
      else (mixedDimer L2 L3).deg (v - L1) := by
  simp only [trimerQuatMacromonomer]
  have hwf1 : (CarbonTree.attach .base 0).wellFormed = true := rfl
  have hwf2 : (attachChain (.attach .base 0) 0 (L1 - 2)).wellFormed = true :=
    attachChain_wellFormed (L1 - 2) hwf1 (by simp [CarbonTree.numCarbons])
  have hnc2 : (attachChain (.attach .base 0) 0 (L1 - 2)).numCarbons = L1 := by
    simp [attachChain_numCarbons, CarbonTree.numCarbons]; omega
  rw [coupleAt_deg _ _ 0 v hwf2 (by omega) (mixedDimer_wellFormed L2 L3)]
  simp only [hnc2]
  by_cases hv0 : v = 0
  · subst hv0
    have h0lt : 0 < L1 := by omega
    rw [attachChain_deg _ 0 (L1 - 2) 0 hwf1 (by simp [CarbonTree.numCarbons])]
    have hd1 : (CarbonTree.attach .base 0).deg 0 = 1 := rfl
    rw [hd1]; simp [h0lt, show L1 - 2 ≠ 0 by omega, CarbonTree.numCarbons]
  · by_cases hvL : v = L1
    · subst hvL
      simp [hv0, mixedDimer_deg_root h2 h3]
    · by_cases hlt : v < L1
      · simp [hv0, hvL, hlt]
      · simp [hv0, hvL, hlt]

theorem trimerQuat_deg_other_le_two {L1 L2 L3 v : Nat}
    (h1 : 3 ≤ L1) (h2 : 3 ≤ L2) (h3 : 1 ≤ L3) (h0 : v ≠ 0) (hL : v ≠ L1) :
    (trimerQuatMacromonomer L1 L2 L3).deg v ≤ 2 := by
  rw [trimerQuat_deg h1 h2 h3]
  simp only [h0, hL, ↓reduceIte]
  by_cases hlt : v < L1
  · simp only [hlt, ↓reduceIte]
    rw [attachChain_deg _ 0 (L1 - 2) v rfl (by simp [CarbonTree.numCarbons])]
    have hd1 : (CarbonTree.attach .base 0).deg v = if v = 1 then 1 else 0 := by
      simp only [CarbonTree.deg, CarbonTree.edges, degOfEdges, incCount, CarbonTree.numCarbons]
      by_cases hv1 : v = 1
      · simp [hv1]
      · simp [hv1, Ne.symm hv1, Ne.symm h0]
    simp only [show L1 - 2 ≠ 0 by omega, h0, ↓reduceIte, CarbonTree.numCarbons, hd1]
    by_cases c1 : v < 1 + 1
    · simp [c1]; split <;> omega
    · simp [c1]; split <;> try omega
      split <;> omega
  · simp only [hlt, ↓reduceIte]
    exact mixedDimer_deg_pos_le_two h2 h3 (by omega)

theorem trimerQuat_validValence {L1 L2 L3 : Nat} (h1 : 3 ≤ L1) (h2 : 3 ≤ L2) (h3 : 1 ≤ L3) :
    (trimerQuatMacromonomer L1 L2 L3).ValidValence := by
  intro v _
  by_cases h0 : v = 0
  · subst h0; rw [trimerQuat_deg h1 h2 h3]; simp
  · by_cases hL : v = L1
    · subst hL; rw [trimerQuat_deg h1 h2 h3]; simp [h0]
    · have := trimerQuat_deg_other_le_two h1 h2 h3 h0 hL; omega

theorem mergeAux_root_edge (t0 : CarbonTree) (attachAt : Nat) (frag : CarbonTree) :
    (t0.numCarbons, attachAt) ∈ (mergeAux t0 t0.numCarbons attachAt frag).edges := by
  induction frag with
  | base => simp [mergeAux, CarbonTree.edges]
  | attach _ _ ih => simp [mergeAux, CarbonTree.edges, ih]

theorem coupleAt_root_edge (t0 frag : CarbonTree) (site : Nat) :
    (t0.numCarbons, site) ∈ (coupleAt t0 site frag).edges :=
  mergeAux_root_edge t0 site frag

theorem trimerQuat_quat_edge (L1 L2 L3 : Nat) (h1 : 2 ≤ L1) :
    (L1, 0) ∈ (trimerQuatMacromonomer L1 L2 L3).edges := by
  simp only [trimerQuatMacromonomer]
  have hnc2 : (attachChain (.attach .base 0) 0 (L1 - 2)).numCarbons = L1 := by
    simp [attachChain_numCarbons, CarbonTree.numCarbons]; omega
  simpa [hnc2] using coupleAt_root_edge (attachChain (.attach .base 0) 0 (L1 - 2)) (mixedDimer L2 L3) 0

-- ---------------------------------------------------------------------------
-- Section 5: Frozen V3 rules (M, W, W_adj, Q) and state transitions
-- ---------------------------------------------------------------------------

/-- Frozen V3 catalytic rule regimes (`v3.0-frozen`). -/
inductive V3Regime where
  | M
  | W
  | W_adj
  | Q
  deriving Repr, DecidableEq

/-- Frozen V3 catalytic operators. Arbitrary bare `CarbonTree` fragments are NOT
    representable here. -/
inductive V3Step where
  | insert12 (len : Nat)
  | insert21 (len : Nat)
  | chainWalk (newSite : Nat)
  | coupleDimer (L1 L2 : Nat)
  | coupleTrimer (L1 L2 L3 : Nat)
  | hydrogenate
  deriving Repr, DecidableEq

/-- 6-tuple frozen V3 oligomerization state `(tree, metalSite, remainingF, usedMonomers, regime, closed)`. -/
structure V3State where
  tree : CarbonTree
  metalSite : Nat
  remainingF : List Nat
  usedMonomers : Nat
  regime : V3Regime
  closed : Bool
  deriving Repr, DecidableEq

/-- Frozen V3 initialization (`L0 ≥ 4`, all `F_j ≥ 4`, `init21` forbidden in `M`). -/
def initV3 (reg : V3Regime) (mode : InitMode) (L0 : Nat) (F : List Nat) : Option V3State :=
  if L0 < 4 || F.any (fun x => x < 4) then none
  else
    match reg, mode with
    | .M, .init21 => none
    | _, _ =>
      match deductOne L0 F with
      | none => none
      | some rem =>
        let mSite := match mode with | .init12 => 0 | .init21 => 1
        some { tree := linearChain L0
               metalSite := mSite
               remainingF := rem
               usedMonomers := 1
               regime := reg
               closed := false }

/-- Single frozen V3 rewrite step (`v3.0-frozen`). -/
def stepV3 (s : V3State) (op : V3Step) : Option V3State :=
  if s.closed then none
  else
    match op with
    | .hydrogenate =>
      if s.remainingF.isEmpty then some { s with closed := true } else none
    | .insert12 len =>
      if len < 4 then none
      else
        match deductOne len s.remainingF with
        | none => none
        | some rem =>
          if s.tree.deg s.metalSite > 2 then none
          else if s.regime == .M && s.tree.deg s.metalSite != 1 then none
          else
            let n0 := s.tree.numCarbons
            some { s with
              tree := attachMonomerAt s.tree s.metalSite len true
              metalSite := n0 + 1
              remainingF := rem
              usedMonomers := s.usedMonomers + 1 }
    | .insert21 len =>
      if s.regime == .M || len < 4 then none
      else
        match deductOne len s.remainingF with
        | none => none
        | some rem =>
          if s.tree.deg s.metalSite > 2 then none
          else
            let n0 := s.tree.numCarbons
            some { s with
              tree := attachMonomerAt s.tree s.metalSite len false
              metalSite := n0 + 1
              remainingF := rem
              usedMonomers := s.usedMonomers + 1 }
    | .chainWalk u =>
      if s.regime == .M then none
      else if u ≥ s.tree.numCarbons then none
      else if s.tree.deg u > 2 then none
      else if s.regime == .W_adj && u != s.metalSite && !adjBool s.tree.edges s.metalSite u then none
      else some { s with metalSite := u }
    | .coupleDimer L1 L2 =>
      match s.regime with
      | .Q =>
        if L1 < 4 || L2 < 4 then none
        else
          match deductTwo L1 L2 s.remainingF with
          | none => none
          | some rem =>
            if (s.usedMonomers == 1 && s.tree.deg s.metalSite > 2) ||
               s.tree.deg s.metalSite > 3 then none
            else
              let n0 := s.tree.numCarbons
              let frag := mixedDimer L1 L2
              some { s with
                tree := coupleAt s.tree s.metalSite frag
                metalSite := n0
                remainingF := rem
                usedMonomers := s.usedMonomers + 2 }
      | _ => none
    | .coupleTrimer L1 L2 L3 =>
      match s.regime with
      | .Q =>
        if L1 < 4 || L2 < 4 || L3 < 4 then none
        else
          match deductThree L1 L2 L3 s.remainingF with
          | none => none
          | some rem =>
            if (s.usedMonomers == 1 && s.tree.deg s.metalSite > 2) ||
               s.tree.deg s.metalSite > 3 then none
            else
              let n0 := s.tree.numCarbons
              let frag := trimerQuatMacromonomer L1 L2 L3
              some { s with
                tree := coupleAt s.tree s.metalSite frag
                metalSite := n0
                remainingF := rem
                usedMonomers := s.usedMonomers + 3 }
      | _ => none

/-- Execute a finite list of frozen V3 rewrite steps. -/
def runV3 (s : V3State) : List V3Step → Option V3State
  | [] => some s
  | op :: rest =>
    match stepV3 s op with
    | none => none
    | some s' => runV3 s' rest

/-- Reachability of unlabeled target carbon tree `G` from feedstock multiset `F` under rule `reg`. -/
def ReachableV3 (reg : V3Regime) (F : List Nat) (G : CarbonTree) : Prop :=
  ∃ mode L0 steps s0 s,
    initV3 reg mode L0 F = some s0 ∧
    runV3 s0 steps = some s ∧
    s.closed = true ∧
    s.remainingF = [] ∧
    UnlabeledIso s.tree G

-- ---------------------------------------------------------------------------
-- Section 6: Conservation, valence, stoichiometry, P^0 & regime inclusions
-- ---------------------------------------------------------------------------

theorem initV3_invariants {reg : V3Regime} {mode : InitMode} {L0 : Nat} {F : List Nat}
    {s0 : V3State} (hinit : initV3 reg mode L0 F = some s0) :
    s0.tree.wellFormed = true ∧
    s0.tree.ValidValence ∧
    s0.metalSite < s0.tree.numCarbons ∧
    s0.usedMonomers = 1 ∧
    s0.regime = reg ∧
    s0.closed = false ∧
    s0.tree.numCarbons + s0.remainingF.sum = F.sum ∧
    s0.usedMonomers + s0.remainingF.length = F.length ∧
    (∀ x ∈ s0.remainingF, 4 ≤ x) ∧
    s0.tree.deg s0.metalSite ≤ 2 := by
  unfold initV3 at hinit
  by_cases hbad : (L0 < 4 || F.any (fun x => x < 4)) = true
  · simp [hbad] at hinit
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hinit
  have hL0 : 4 ≤ L0 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad; omega
  have hFge : ∀ x ∈ F, 4 ≤ x := by
    intro x hx
    simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, not_or, not_exists] at hbad
    by_cases hlt : x < 4
    · exact absurd ⟨hx, hlt⟩ (hbad.2 x)
    · omega
  cases hded : deductOne L0 F with
  | none =>
    cases reg <;> cases mode <;> simp [hded] at hinit
  | some rem =>
    have hsum := deductOne_sum hded
    have hlen := deductOne_length hded
    have hrem_ge := (deductOne_all_ge hded hFge).2
    cases reg <;> cases mode <;> simp [hded] at hinit
    all_goals (
      subst hinit
      refine ⟨linearChain_wellFormed L0, linearChain_validValence (by omega), ?_, rfl, rfl, rfl,
              ?_, ?_, hrem_ge, linearChain_deg_le_two (by omega)⟩
      · dsimp only; rw [linearChain_numCarbons (by omega)]; omega
      · dsimp only; rw [linearChain_numCarbons (by omega)]; omega
      · dsimp only; omega)

theorem stepV3_invariants {s s' : V3State} {op : V3Step}
    (hwf : s.tree.wellFormed = true)
    (hval : s.tree.ValidValence)
    (hsite : s.metalSite < s.tree.numCarbons)
    (hmono : 1 ≤ s.usedMonomers)
    (hstep : stepV3 s op = some s') :
    s'.tree.wellFormed = true ∧
    s'.tree.ValidValence ∧
    s'.metalSite < s'.tree.numCarbons ∧
    1 ≤ s'.usedMonomers ∧
    s'.regime = s.regime ∧
    s'.tree.numCarbons + s'.remainingF.sum = s.tree.numCarbons + s.remainingF.sum ∧
    s'.usedMonomers + s'.remainingF.length = s.usedMonomers + s.remainingF.length := by
  unfold stepV3 at hstep
  by_cases hc : s.closed = true
  · simp [hc] at hstep
  simp only [hc, Bool.false_eq_true, ↓reduceIte] at hstep
  cases op with
  | hydrogenate =>
    simp only at hstep
    split at hstep <;> try contradiction
    simp only [Option.some.injEq] at hstep; subst hstep
    exact ⟨hwf, hval, hsite, hmono, rfl, rfl, rfl⟩
  | insert12 len =>
    dsimp only at hstep
    split at hstep <;> try contradiction
    rename_i hlen
    cases hded : deductOne len s.remainingF with
    | none => simp [hded] at hstep
    | some rem =>
      simp only [hded] at hstep
      split at hstep <;> try contradiction
      rename_i hdeg
      split at hstep <;> try contradiction
      simp only [Option.some.injEq] at hstep; subst hstep
      have hsum := deductOne_sum hded
      have hlenF := deductOne_length hded
      refine ⟨attachMonomerAt_wellFormed hwf hsite,
              attachMonomerAt_validValence true hwf hval hsite (by omega) (by omega),
              ?_, by dsimp only; omega, rfl, ?_, ?_⟩
      · dsimp only; rw [attachMonomerAt_numCarbons s.tree s.metalSite len true (by omega)]; omega
      · dsimp only; rw [attachMonomerAt_numCarbons s.tree s.metalSite len true (by omega)]; omega
      · dsimp only; omega
  | insert21 len =>
    dsimp only at hstep
    split at hstep <;> try contradiction
    rename_i hbad
    have hlen : 4 ≤ len := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad; omega
    cases hded : deductOne len s.remainingF with
    | none => simp [hded] at hstep
    | some rem =>
      simp only [hded] at hstep
      split at hstep <;> try contradiction
      rename_i hdeg
      simp only [Option.some.injEq] at hstep; subst hstep
      have hsum := deductOne_sum hded
      have hlenF := deductOne_length hded
      refine ⟨attachMonomerAt_wellFormed hwf hsite,
              attachMonomerAt_validValence false hwf hval hsite (by omega) (by omega),
              ?_, by dsimp only; omega, rfl, ?_, ?_⟩
      · dsimp only; rw [attachMonomerAt_numCarbons s.tree s.metalSite len false (by omega)]; omega
      · dsimp only; rw [attachMonomerAt_numCarbons s.tree s.metalSite len false (by omega)]; omega
      · dsimp only; omega
  | chainWalk u =>
    dsimp only at hstep
    split at hstep <;> try contradiction
    split at hstep <;> try contradiction
    rename_i hu
    split at hstep <;> try contradiction
    split at hstep <;> try contradiction
    simp only [Option.some.injEq] at hstep; subst hstep
    exact ⟨hwf, hval, by dsimp only; omega, hmono, rfl, rfl, rfl⟩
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
      have hsd3 : s.tree.deg s.metalSite ≤ 3 := by
        simp only [not_or] at hsd
        omega
      have hperm := deductTwo_perm hded
      have hsum := perm_sum_eq hperm
      have hlenF := hperm.length_eq
      have hfwf := mixedDimer_wellFormed L1 L2
      have hfval := mixedDimer_validValence (L1 := L1) (L2 := L2) (by omega) (by omega)
      have hfroot := mixedDimer_deg_root (L1 := L1) (L2 := L2) (by omega) (by omega)
      refine ⟨mergeAux_wellFormed s.tree s.metalSite _ hwf hsite hfwf, ?_, ?_,
              by dsimp only; omega, rfl, ?_, ?_⟩
      · intro v _
        rw [coupleAt_deg s.tree _ s.metalSite v hwf hsite hfwf]
        by_cases h1 : v < s.tree.numCarbons
        · simp only [h1, ↓reduceIte]
          by_cases hs : v = s.metalSite
          · subst hs; simp; omega
          · simp [hs]; exact hval v h1
        · simp only [h1, ↓reduceIte]
          by_cases h2 : v = s.tree.numCarbons
          · subst h2; simp [hfroot]
          · simp only [h2, ↓reduceIte]
            by_cases hlt : v - s.tree.numCarbons < (mixedDimer L1 L2).numCarbons
            · exact hfval _ hlt
            · have hz := deg_eq_zero_of_ge hfwf (v := v - s.tree.numCarbons) (by omega); omega
      · dsimp only
        rw [coupleAt, mergeAux_numCarbons, mixedDimer_numCarbons (by omega)]; omega
      · dsimp only
        rw [coupleAt, mergeAux_numCarbons, mixedDimer_numCarbons (by omega)]
        simp at hsum; omega
      · dsimp only; simp at hlenF; omega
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
      have hsd3 : s.tree.deg s.metalSite ≤ 3 := by
        simp only [not_or] at hsd
        omega
      have hperm := deductThree_perm hded
      have hsum := perm_sum_eq hperm
      have hlenF := hperm.length_eq
      have hfwf := trimerQuat_wellFormed L1 L2 L3
      have hfval := trimerQuat_validValence (L1 := L1) (L2 := L2) (L3 := L3) (by omega) (by omega) (by omega)
      have hfroot : (trimerQuatMacromonomer L1 L2 L3).deg 0 = 3 := by
        rw [trimerQuat_deg (by omega) (by omega) (by omega)]; simp
      refine ⟨mergeAux_wellFormed s.tree s.metalSite _ hwf hsite hfwf, ?_, ?_,
              by dsimp only; omega, rfl, ?_, ?_⟩
      · intro v _
        rw [coupleAt_deg s.tree _ s.metalSite v hwf hsite hfwf]
        by_cases h1 : v < s.tree.numCarbons
        · simp only [h1, ↓reduceIte]
          by_cases hs : v = s.metalSite
          · subst hs; simp; omega
          · simp [hs]; exact hval v h1
        · simp only [h1, ↓reduceIte]
          by_cases h2 : v = s.tree.numCarbons
          · subst h2; simp [hfroot]
          · simp only [h2, ↓reduceIte]
            by_cases hlt : v - s.tree.numCarbons < (trimerQuatMacromonomer L1 L2 L3).numCarbons
            · exact hfval _ hlt
            · have hz := deg_eq_zero_of_ge hfwf (v := v - s.tree.numCarbons) (by omega); omega
      · dsimp only
        rw [coupleAt, mergeAux_numCarbons, trimerQuat_numCarbons (by omega) (by omega)]; omega
      · dsimp only
        rw [coupleAt, mergeAux_numCarbons, trimerQuat_numCarbons (by omega) (by omega)]
        simp at hsum; omega
      · dsimp only; simp at hlenF; omega

theorem runV3_invariants {s s' : V3State} {steps : List V3Step}
    (hwf : s.tree.wellFormed = true)
    (hval : s.tree.ValidValence)
    (hsite : s.metalSite < s.tree.numCarbons)
    (hmono : 1 ≤ s.usedMonomers)
    (hrun : runV3 s steps = some s') :
    s'.tree.wellFormed = true ∧
    s'.tree.ValidValence ∧
    s'.metalSite < s'.tree.numCarbons ∧
    1 ≤ s'.usedMonomers ∧
    s'.regime = s.regime ∧
    s'.tree.numCarbons + s'.remainingF.sum = s.tree.numCarbons + s.remainingF.sum ∧
    s'.usedMonomers + s'.remainingF.length = s.usedMonomers + s.remainingF.length := by
  induction steps generalizing s with
  | nil =>
    simp [runV3] at hrun; subst hrun
    exact ⟨hwf, hval, hsite, hmono, rfl, rfl, rfl⟩
  | cons op rest ih =>
    simp only [runV3] at hrun
    cases hst : stepV3 s op with
    | none => simp [hst] at hrun
    | some s1 =>
      simp only [hst] at hrun
      have ⟨h1, h2, h3, h4, h5, h6, h7⟩ := stepV3_invariants hwf hval hsite hmono hst
      have ⟨r1, r2, r3, r4, r5, r6, r7⟩ := ih h1 h2 h3 h4 hrun
      exact ⟨r1, r2, r3, r4, r5.trans h5, r6.trans h6, r7.trans h7⟩

/-- Every reachable PAO under `v3.0-frozen` conserves exact carbon mass balance,
    monomer count, saturated `C_n H_{2n+2}` stoichiometry, tetravalence, and P9 `P^0`. -/
theorem reachableV3_conservation {reg : V3Regime} {F : List Nat} {G : CarbonTree}
    (hG : G.wellFormed = true) (hreach : ReachableV3 reg F G) :
    G.numCarbons = F.sum ∧
    G.ValidValence ∧
    G.numHydrogens = 2 * G.numCarbons + 2 ∧
    InP0Cone (degCounts G) (edgeDegVec G) := by
  obtain ⟨mode, L0, steps, s0, s, hinit, hrun, _, hrem, hiso⟩ := hreach
  have ⟨hwf0, hval0, hs0, hm0, _, _, hsum0, _, _, _⟩ := initV3_invariants hinit
  have ⟨hwfS, hvalS, _, _, _, hsumS, _⟩ := runV3_invariants hwf0 hval0 hs0 (by omega) hrun
  have hnc_eq : s.tree.numCarbons = G.numCarbons := UnlabeledIso_numCarbons_eq hiso
  have hnc_sum : G.numCarbons = F.sum := by
    rw [hrem] at hsumS; simp at hsumS; omega
  have hvalG : G.ValidValence := by
    obtain ⟨iso⟩ := hiso
    intro v hv
    have hv_s : iso.inv v < s.tree.numCarbons := iso.inv_lt v hv
    have hdeg_eq := iso_preserves_deg hwfS hG iso hv_s
    rw [iso.right_inv v hv] at hdeg_eq
    rw [← hdeg_eq]
    exact hvalS _ hv_s
  exact ⟨hnc_sum, hvalG, alkane_stoichiometry hG hvalG, tree_in_P0Cone hG⟩

/-- Relabeling invariance: reachability depends only on the unlabeled tree isomorphism class. -/
theorem reachableV3_relabel_invariant {reg : V3Regime} {F : List Nat} {G1 G2 : CarbonTree}
    (hiso : UnlabeledIso G1 G2) :
    ReachableV3 reg F G1 ↔ ReachableV3 reg F G2 := by
  constructor
  · intro ⟨mode, L0, steps, s0, s, hinit, hrun, hcl, hrem, h1⟩
    exact ⟨mode, L0, steps, s0, s, hinit, hrun, hcl, hrem, UnlabeledIso_trans h1 hiso⟩
  · intro ⟨mode, L0, steps, s0, s, hinit, hrun, hcl, hrem, h2⟩
    exact ⟨mode, L0, steps, s0, s, hinit, hrun, hcl, hrem,
      UnlabeledIso_trans h2 (UnlabeledIso_symm hiso)⟩

-- Regime hierarchy inclusions: M ⊆ W_adj ⊆ W ⊆ Q
def withV3Regime (s : V3State) (r : V3Regime) : V3State :=
  { s with regime := r }

theorem stepV3_mono {s s' : V3State} {op : V3Step} {r2 : V3Regime}
    (hord : (s.regime = .M ∧ (r2 = .W_adj ∨ r2 = .W ∨ r2 = .Q)) ∨
            (s.regime = .W_adj ∧ (r2 = .W ∨ r2 = .Q)) ∨
            (s.regime = .W ∧ r2 = .Q))
    (hstep : stepV3 s op = some s') :
    stepV3 (withV3Regime s r2) op = some (withV3Regime s' r2) := by
  unfold stepV3 at hstep ⊢
  simp only [withV3Regime]
  by_cases hc : s.closed = true
  · simp [hc] at hstep
  simp only [hc, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
  cases op with
  | hydrogenate =>
    simp only at hstep ⊢; split at hstep <;> try contradiction
    rename_i he; simp [he] at hstep ⊢; subst hstep; simp
  | insert12 len =>
    dsimp only at hstep ⊢; split at hstep <;> try contradiction
    rename_i hl
    cases hded : deductOne len s.remainingF with
    | none => simp [hded] at hstep
    | some rem =>
      simp only [hded] at hstep ⊢
      split at hstep <;> try contradiction
      rename_i hd
      split at hstep <;> try contradiction
      simp only [Option.some.injEq] at hstep; subst hstep
      have hnotM : r2 ≠ .M := by
        rcases hord with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · rcases h with rfl | rfl | rfl <;> decide
        · rcases h with rfl | rfl <;> decide
        · subst h; decide
      simp [hl, hd, hnotM]
  | insert21 len =>
    dsimp only at hstep ⊢; split at hstep <;> try contradiction
    rename_i hb
    have hl : ¬ (len < 4) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hb; omega
    cases hded : deductOne len s.remainingF with
    | none => simp [hded] at hstep
    | some rem =>
      simp only [hded] at hstep ⊢
      split at hstep <;> try contradiction
      rename_i hd
      simp only [Option.some.injEq] at hstep; subst hstep
      have hnotM : r2 ≠ .M := by
        rcases hord with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · rcases h with rfl | rfl | rfl <;> decide
        · rcases h with rfl | rfl <;> decide
        · subst h; decide
      simp [hl, hd, hnotM]
  | chainWalk u =>
    dsimp only at hstep ⊢
    split at hstep <;> try contradiction
    rename_i hnsM
    split at hstep <;> try contradiction
    rename_i hu
    split at hstep <;> try contradiction
    rename_i hd
    split at hstep <;> try contradiction
    rename_i hadj
    simp only [Option.some.injEq] at hstep; subst hstep
    rcases hord with ⟨hm, _⟩ | ⟨hw, h⟩ | ⟨hw, h⟩
    · simp [hm] at hnsM
    · rcases h with rfl | rfl <;> simp [hu, hd]
    · subst h; simp [hu, hd]
  | coupleDimer L1 L2 =>
    dsimp only at hstep ⊢
    rcases hord with ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ <;> simp [hr] at hstep
  | coupleTrimer L1 L2 L3 =>
    dsimp only at hstep ⊢
    rcases hord with ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ <;> simp [hr] at hstep

theorem stepV3_preserves_regime {s s' : V3State} {op : V3Step}
    (hst : stepV3 s op = some s') : s'.regime = s.regime := by
  unfold stepV3 at hst
  split at hst <;> try contradiction
  cases op with
  | hydrogenate =>
    dsimp only at hst; split at hst <;> try contradiction
    simp only [Option.some.injEq] at hst; subst hst; rfl
  | insert12 len =>
    dsimp only at hst; split at hst <;> try contradiction
    cases hded : deductOne len s.remainingF with
    | none => simp [hded] at hst
    | some rem =>
      simp only [hded] at hst
      split at hst <;> try contradiction
      split at hst <;> try contradiction
      simp only [Option.some.injEq] at hst; subst hst; rfl
  | insert21 len =>
    dsimp only at hst; split at hst <;> try contradiction
    cases hded : deductOne len s.remainingF with
    | none => simp [hded] at hst
    | some rem =>
      simp only [hded] at hst
      split at hst <;> try contradiction
      simp only [Option.some.injEq] at hst; subst hst; rfl
  | chainWalk u =>
    dsimp only at hst; split at hst <;> try contradiction
    split at hst <;> try contradiction
    split at hst <;> try contradiction
    split at hst <;> try contradiction
    simp only [Option.some.injEq] at hst; subst hst; rfl
  | coupleDimer L1 L2 =>
    dsimp only at hst; cases hrr : s.regime <;> simp [hrr] at hst
    obtain ⟨_, hst⟩ := hst
    cases hded : deductTwo L1 L2 s.remainingF with
    | none => simp [hded] at hst
    | some rem =>
      simp only [hded] at hst; split at hst <;> try contradiction
      simp only [Option.some.injEq] at hst; subst hst; rfl
  | coupleTrimer L1 L2 L3 =>
    dsimp only at hst; cases hrr : s.regime <;> simp [hrr] at hst
    obtain ⟨_, hst⟩ := hst
    cases hded : deductThree L1 L2 L3 s.remainingF with
    | none => simp [hded] at hst
    | some rem =>
      simp only [hded] at hst; split at hst <;> try contradiction
      simp only [Option.some.injEq] at hst; subst hst; rfl

theorem runV3_mono {s s' : V3State} {steps : List V3Step} {r2 : V3Regime}
    (hord : (s.regime = .M ∧ (r2 = .W_adj ∨ r2 = .W ∨ r2 = .Q)) ∨
            (s.regime = .W_adj ∧ (r2 = .W ∨ r2 = .Q)) ∨
            (s.regime = .W ∧ r2 = .Q))
    (hrun : runV3 s steps = some s') :
    runV3 (withV3Regime s r2) steps = some (withV3Regime s' r2) := by
  induction steps generalizing s with
  | nil => simp [runV3] at hrun; subst hrun; rfl
  | cons op rest ih =>
    simp only [runV3] at hrun ⊢
    cases hst : stepV3 s op with
    | none => simp [hst] at hrun
    | some s1 =>
      simp only [hst] at hrun
      have hreg1 : s1.regime = s.regime := stepV3_preserves_regime hst
      rw [stepV3_mono hord hst]
      exact ih (by rwa [hreg1]) hrun

theorem reachableV3_mono {r1 r2 : V3Regime} {F : List Nat} {G : CarbonTree}
    (hord : (r1 = .M ∧ (r2 = .W_adj ∨ r2 = .W ∨ r2 = .Q)) ∨
            (r1 = .W_adj ∧ (r2 = .W ∨ r2 = .Q)) ∨
            (r1 = .W ∧ r2 = .Q))
    (h : ReachableV3 r1 F G) : ReachableV3 r2 F G := by
  obtain ⟨mode, L0, steps, s0, s, hinit, hrun, hcl, hrem, hiso⟩ := h
  have hinit2 : initV3 r2 mode L0 F = some (withV3Regime s0 r2) := by
    unfold initV3 at hinit ⊢
    by_cases hbad : (L0 < 4 || F.any (fun x => x < 4)) = true
    · simp [hbad] at hinit
    simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hinit ⊢
    cases hded : deductOne L0 F with
    | none =>
      rcases hord with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, rfl⟩
      · rcases h2 with rfl | rfl | rfl <;> cases mode <;> simp [hded] at hinit
      · rcases h2 with rfl | rfl <;> cases mode <;> simp [hded] at hinit
      · cases mode <;> simp [hded] at hinit
    | some rem =>
      rcases hord with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, rfl⟩
      · rcases h2 with rfl | rfl | rfl <;> cases mode <;> simp [hded, withV3Regime] at hinit ⊢ <;>
          (subst hinit; simp)
      · rcases h2 with rfl | rfl <;> cases mode <;> simp [hded, withV3Regime] at hinit ⊢ <;>
          (subst hinit; simp)
      · cases mode <;> simp [hded, withV3Regime] at hinit ⊢ <;>
          (subst hinit; simp)
  have hreg0 : s0.regime = r1 := (initV3_invariants hinit).2.2.2.2.1
  have hrun2 := runV3_mono (r2 := r2) (by rwa [hreg0]) hrun
  exact ⟨mode, L0, steps, withV3Regime s0 r2, withV3Regime s r2, hinit2, hrun2, hcl, hrem, hiso⟩

theorem reachableV3_M_to_Wadj {F : List Nat} {G : CarbonTree}
    (h : ReachableV3 .M F G) : ReachableV3 .W_adj F G :=
  reachableV3_mono (Or.inl ⟨rfl, Or.inl rfl⟩) h

theorem reachableV3_Wadj_to_W {F : List Nat} {G : CarbonTree}
    (h : ReachableV3 .W_adj F G) : ReachableV3 .W F G :=
  reachableV3_mono (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)) h

theorem reachableV3_W_to_Q {F : List Nat} {G : CarbonTree}
    (h : ReachableV3 .W F G) : ReachableV3 .Q F G :=
  reachableV3_mono (Or.inr (Or.inr ⟨rfl, rfl⟩)) h

theorem reachableV3_M_to_W {F : List Nat} {G : CarbonTree}
    (h : ReachableV3 .M F G) : ReachableV3 .W F G :=
  reachableV3_Wadj_to_W (reachableV3_M_to_Wadj h)

theorem reachableV3_M_to_Q {F : List Nat} {G : CarbonTree}
    (h : ReachableV3 .M F G) : ReachableV3 .Q F G :=
  reachableV3_W_to_Q (reachableV3_M_to_W h)

end VeriChemV3Rules
