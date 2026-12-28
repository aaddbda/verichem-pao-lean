import Core
import Polytope
import Catalysis
import V3Rules

namespace VeriChemV3T2

open VeriChemCore
open VeriChemPolytope
open VeriChemCatalysis
open VeriChemV3Rules

-- ---------------------------------------------------------------------------
-- Section 1: Edge-avoiding reachability, fast `bfsVis`, and iso invariance
-- ---------------------------------------------------------------------------

/-- Undirected equality of edges `{x, y} = {a, b}`. -/
def sameUndirEdge (a b x y : Nat) : Bool :=
  (x == a && y == b) || (x == b && y == a)

theorem sameUndirEdge_eq_true_iff (a b x y : Nat) :
    sameUndirEdge a b x y = true ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  simp [sameUndirEdge]

theorem sameUndirEdge_eq_false_iff (a b x y : Nat) :
    sameUndirEdge a b x y = false ↔ ¬((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
  simp [sameUndirEdge]

/-- Inductive reachability from `x` to `z` in `es` without crossing undirected edge `{a, b}`. -/
inductive ReachableWithout (es : List (Nat × Nat)) (a b : Nat) : Nat → Nat → Prop where
  | refl (x : Nat) : ReachableWithout es a b x x
  | step {x y z : Nat} :
      areAdjacent es x y →
      ¬((x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
      ReachableWithout es a b y z →
      ReachableWithout es a b x z

theorem reachableWithout_trans {es : List (Nat × Nat)} {a b x y z : Nat}
    (h1 : ReachableWithout es a b x y) (h2 : ReachableWithout es a b y z) :
    ReachableWithout es a b x z := by
  induction h1 with
  | refl _ => exact h2
  | step hadj hne _ ih => exact .step hadj hne (ih h2)

theorem reachableWithout_symm {es : List (Nat × Nat)} {a b x y : Nat}
    (h : ReachableWithout es a b x y) :
    ReachableWithout es a b y x := by
  induction h with
  | refl _ => exact .refl _
  | @step u v _ hadj hne _ ih =>
    have hne' : ¬((v = a ∧ u = b) ∨ (v = b ∧ u = a)) := fun h0 =>
      hne (by rcases h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inr ⟨h2, h1⟩
              · exact Or.inl ⟨h2, h1⟩)
    exact reachableWithout_trans ih (.step hadj.symm hne' (.refl _))

theorem reachableWithout_swap {es : List (Nat × Nat)} {a b x y : Nat}
    (h : ReachableWithout es a b x y) :
    ReachableWithout es b a x y := by
  induction h with
  | refl _ => exact .refl _
  | @step u v _ hadj hne _ ih =>
    have hne' : ¬((u = b ∧ v = a) ∨ (u = a ∧ v = b)) := fun h0 =>
      hne (by rcases h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inr ⟨h1, h2⟩
              · exact Or.inl ⟨h1, h2⟩)
    exact .step hadj hne' ih

theorem iso_preserves_reachableWithout {t1 t2 : CarbonTree}
    (hwf1 : t1.wellFormed = true)
    (iso : TreeIso t1.numCarbons t1.edges t2.numCarbons t2.edges)
    {a b x y : Nat} (ha : a < t1.numCarbons) (hb : b < t1.numCarbons)
    (hx : x < t1.numCarbons) (h : ReachableWithout t1.edges a b x y) :
    ReachableWithout t2.edges (iso.fwd a) (iso.fwd b) (iso.fwd x) (iso.fwd y) := by
  induction h with
  | refl _ => exact .refl _
  | @step u v _ hadj hne _ ih =>
    have hv : v < t1.numCarbons := by
      rcases hadj with hm | hm <;> (have ⟨h1, h2⟩ := wellFormed_edges_lt hwf1 _ hm; omega)
    have hadj2 := (iso.preserves_adj u v hx hv).mp hadj
    have hne2 : ¬((iso.fwd u = iso.fwd a ∧ iso.fwd v = iso.fwd b) ∨
                  (iso.fwd u = iso.fwd b ∧ iso.fwd v = iso.fwd a)) := by
      intro h0
      have hinj : ∀ p q, p < t1.numCarbons → q < t1.numCarbons → iso.fwd p = iso.fwd q → p = q := by
        intro p q hp hq heq
        have h1 := iso.left_inv p hp
        have h2 := iso.left_inv q hq
        rw [← h1, ← h2, heq]
      rcases h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne (Or.inl ⟨hinj u a hx ha h1, hinj v b hv hb h2⟩)
      · exact hne (Or.inr ⟨hinj u b hx hb h1, hinj v a hv ha h2⟩)
    exact .step hadj2 hne2 (ih hv)

/-- Single edge-scan expansion step for fast kernel-reducible BFS avoiding edge `{a, b}`. -/
def bfsEdgeStepFn (a b : Nat) (acc : List Nat) (e : Nat × Nat) : List Nat :=
  if sameUndirEdge a b e.1 e.2 then acc
  else
    let h1 := acc.contains e.1
    let h2 := acc.contains e.2
    if h1 && !h2 then e.2 :: acc
    else if h2 && !h1 then e.1 :: acc
    else acc

def bfsEdgeStep (es : List (Nat × Nat)) (a b : Nat) (vis : List Nat) : List Nat :=
  es.foldl (bfsEdgeStepFn a b) vis

def bfsVis (es : List (Nat × Nat)) (a b : Nat) : Nat → List Nat → List Nat
  | 0, vis => vis
  | k + 1, vis =>
    let next := bfsEdgeStep es a b vis
    if next.length == vis.length then vis else bfsVis es a b k next

/-- Fast component size of `a` when undirected edge `{a, b}` is removed. -/
def compSize (t : CarbonTree) (a b : Nat) : Nat :=
  (bfsVis t.edges a b t.numCarbons [a]).length

/-- Fast component size of `v` in an edge subset `es` (no forbidden edge since `a = b = n`). -/
def subSize (n : Nat) (es : List (Nat × Nat)) (v : Nat) : Nat :=
  (bfsVis es n n n [v]).length

theorem wf_edges_bounds {t : CarbonTree} (hwf : t.wellFormed = true) :
    ∀ e ∈ t.edges, e.1 < t.numCarbons ∧ e.2 < t.numCarbons :=
  fun e he => let ⟨h1, h2⟩ := wellFormed_edges_lt hwf e he; ⟨h2, by omega⟩

theorem bfsEdgeStepFn_subset {a b : Nat} {acc : List Nat} {e : Nat × Nat} {x : Nat}
    (hx : x ∈ acc) : x ∈ bfsEdgeStepFn a b acc e := by
  unfold bfsEdgeStepFn
  split
  · exact hx
  · dsimp only
    split
    · exact List.mem_cons_of_mem _ hx
    · split
      · exact List.mem_cons_of_mem _ hx
      · exact hx

theorem bfsEdgeStepFn_len_ge (a b : Nat) (acc : List Nat) (e : Nat × Nat) :
    acc.length ≤ (bfsEdgeStepFn a b acc e).length := by
  unfold bfsEdgeStepFn
  split
  · exact Nat.le_refl _
  · dsimp only
    split
    · simp
    · split <;> simp

theorem bfsEdgeStepFn_nodup {a b : Nat} {acc : List Nat} {e : Nat × Nat}
    (hnd : acc.Nodup) : (bfsEdgeStepFn a b acc e).Nodup := by
  unfold bfsEdgeStepFn
  split
  · exact hnd
  · dsimp only
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact List.nodup_cons.mpr ⟨fun hm => by rw [List.contains_iff_mem.mpr hm] at hc; simp at hc, hnd⟩
    · split
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        exact List.nodup_cons.mpr ⟨fun hm => by rw [List.contains_iff_mem.mpr hm] at hc; simp at hc, hnd⟩
      · exact hnd

theorem bfsEdgeStepFn_lt {n a b : Nat} {acc : List Nat} {e : Nat × Nat}
    (he1 : e.1 < n) (he2 : e.2 < n) (hacc : ∀ x ∈ acc, x < n) :
    ∀ x ∈ bfsEdgeStepFn a b acc e, x < n := by
  unfold bfsEdgeStepFn
  split
  · exact hacc
  · dsimp only
    split
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · exact he2
      · exact hacc x hx'
    · split
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact he1
        · exact hacc x hx'
      · exact hacc

theorem bfsEdgeStepFn_sound {es : List (Nat × Nat)} {a b start : Nat}
    {acc : List Nat} {e : Nat × Nat} (he : e ∈ es)
    (hacc : ∀ x ∈ acc, ReachableWithout es a b start x) :
    ∀ x ∈ bfsEdgeStepFn a b acc e, ReachableWithout es a b start x := by
  unfold bfsEdgeStepFn
  split
  · exact hacc
  · rename_i hne
    have hne' := (sameUndirEdge_eq_false_iff a b e.1 e.2).mp (Bool.eq_false_iff.mpr hne)
    dsimp only
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      have h1 : e.1 ∈ acc := List.contains_iff_mem.mp hc.1
      intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · exact reachableWithout_trans (hacc e.1 h1) (.step (Or.inl he) hne' (.refl _))
      · exact hacc x hx'
    · split
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        have h2 : e.2 ∈ acc := List.contains_iff_mem.mp hc.1
        have hne_rev : ¬((e.2 = a ∧ e.1 = b) ∨ (e.2 = b ∧ e.1 = a)) := fun h0 =>
          hne' (by rcases h0 with ⟨p, q⟩ | ⟨p, q⟩
                   · exact Or.inr ⟨q, p⟩
                   · exact Or.inl ⟨q, p⟩)
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact reachableWithout_trans (hacc e.2 h2) (.step (Or.inr he) hne_rev (.refl _))
        · exact hacc x hx'
      · exact hacc

theorem foldl_bfs_props {allEs es : List (Nat × Nat)} {n a b start : Nat}
    (hsub : ∀ e ∈ es, e ∈ allEs)
    (hlt : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    {vis : List Nat} (hnd : vis.Nodup) (hvis_lt : ∀ x ∈ vis, x < n)
    (hsnd : ∀ x ∈ vis, ReachableWithout allEs a b start x) :
    let out := es.foldl (bfsEdgeStepFn a b) vis
    (∀ x ∈ vis, x ∈ out) ∧
    vis.length ≤ out.length ∧
    out.Nodup ∧
    (∀ x ∈ out, x < n) ∧
    (∀ x ∈ out, ReachableWithout allEs a b start x) := by
  induction es generalizing vis with
  | nil => exact ⟨fun _ h => h, Nat.le_refl _, hnd, hvis_lt, hsnd⟩
  | cons e rs ih =>
    have he := hlt e (List.mem_cons_self ..)
    have hstep := ih (fun x hx => hsub x (List.mem_cons_of_mem e hx))
      (fun x hx => hlt x (List.mem_cons_of_mem e hx))
      (bfsEdgeStepFn_nodup hnd)
      (bfsEdgeStepFn_lt he.1 he.2 hvis_lt)
      (bfsEdgeStepFn_sound (hsub e (List.mem_cons_self ..)) hsnd)
    refine ⟨fun x hx => hstep.1 x (bfsEdgeStepFn_subset hx),
            Nat.le_trans (bfsEdgeStepFn_len_ge a b vis e) hstep.2.1,
            hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2⟩

theorem foldl_bfs_fixed_closed {es : List (Nat × Nat)} {a b : Nat} {vis : List Nat}
    (hlen : (es.foldl (bfsEdgeStepFn a b) vis).length = vis.length) :
    ∀ e ∈ es, ¬((e.1 = a ∧ e.2 = b) ∨ (e.1 = b ∧ e.2 = a)) →
      (e.1 ∈ vis ↔ e.2 ∈ vis) := by
  induction es generalizing vis with
  | nil => intro _ h; simp at h
  | cons e rs ih =>
    simp only [List.foldl_cons] at hlen
    have h1 := bfsEdgeStepFn_len_ge a b vis e
    have h2 : (rs.foldl (bfsEdgeStepFn a b) (bfsEdgeStepFn a b vis e)).length ≥
        (bfsEdgeStepFn a b vis e).length := by
      clear hlen h1; induction rs generalizing vis with
      | nil => exact Nat.le_refl _
      | cons e' rs' ihr =>
        simp only [List.foldl_cons]
        have := bfsEdgeStepFn_len_ge a b (bfsEdgeStepFn a b vis e) e'
        clear ihr
        let cur := bfsEdgeStepFn a b vis e
        have hgen : ∀ (xs : List (Nat × Nat)) (acc : List Nat),
            acc.length ≤ (xs.foldl (bfsEdgeStepFn a b) acc).length := by
          intro xs; induction xs with
          | nil => intro _; exact Nat.le_refl _
          | cons y ys ihy =>
            intro acc; simp only [List.foldl_cons]
            exact Nat.le_trans (bfsEdgeStepFn_len_ge a b acc y) (ihy _)
        exact hgen (e' :: rs') (bfsEdgeStepFn a b vis e)
    have hlen_step : (bfsEdgeStepFn a b vis e).length = vis.length := by omega
    have hlen_rs : (rs.foldl (bfsEdgeStepFn a b) (bfsEdgeStepFn a b vis e)).length =
        (bfsEdgeStepFn a b vis e).length := by omega
    have hsame : bfsEdgeStepFn a b vis e = vis := by
      unfold bfsEdgeStepFn at hlen_step ⊢
      by_cases hs : sameUndirEdge a b e.1 e.2 = true
      · rw [ite_eq_left hs]
      · have hsf : sameUndirEdge a b e.1 e.2 = false := Bool.eq_false_iff.mpr hs
        rw [ite_eq_right hs] at hlen_step ⊢
        dsimp only at hlen_step ⊢
        by_cases c1 : (vis.contains e.1 && !vis.contains e.2) = true
        · rw [ite_eq_left c1] at hlen_step; simp at hlen_step
        · rw [ite_eq_right c1] at hlen_step ⊢
          by_cases c2 : (vis.contains e.2 && !vis.contains e.1) = true
          · rw [ite_eq_left c2] at hlen_step; simp at hlen_step
          · rw [ite_eq_right c2]
    have he_closed : ¬((e.1 = a ∧ e.2 = b) ∨ (e.1 = b ∧ e.2 = a)) →
        (e.1 ∈ vis ↔ e.2 ∈ vis) := by
      intro hne
      have hfalse : sameUndirEdge a b e.1 e.2 = false := (sameUndirEdge_eq_false_iff a b e.1 e.2).mpr hne
      unfold bfsEdgeStepFn at hlen_step
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hlen_step
      by_cases h1m : e.1 ∈ vis <;> by_cases h2m : e.2 ∈ vis
      · simp [h1m, h2m]
      · have hc1 : vis.contains e.1 = true := List.contains_iff_mem.mpr h1m
        have hc2 : vis.contains e.2 = false := Bool.eq_false_iff.mpr (fun h => h2m (List.contains_iff_mem.mp h))
        rw [hc1, hc2] at hlen_step; simp at hlen_step
      · have hc1 : vis.contains e.1 = false := Bool.eq_false_iff.mpr (fun h => h1m (List.contains_iff_mem.mp h))
        have hc2 : vis.contains e.2 = true := List.contains_iff_mem.mpr h2m
        rw [hc1, hc2] at hlen_step; simp at hlen_step
      · simp [h1m, h2m]
    rw [hsame] at hlen_rs
    intro e' he' hne'
    rcases List.mem_cons.mp he' with rfl | hmem
    · exact he_closed hne'
    · exact ih hlen_rs e' hmem hne'

theorem nodup_lt_length_le {xs : List Nat} {n : Nat}
    (hnd : xs.Nodup) (hlt : ∀ x ∈ xs, x < n) : xs.length ≤ n := by
  have hsub : ∀ x ∈ xs, x ∈ List.range n := fun x hx => List.mem_range.mpr (hlt x hx)
  have hcard : ∀ (a b : List Nat), a.Nodup → (∀ x ∈ a, x ∈ b) → a.length ≤ b.length := by
    intro a; induction a with
    | nil => intro _ _ _; simp
    | cons x rs ih =>
      intro b hnda hsub'
      have ⟨hnx, hrs⟩ := List.nodup_cons.mp hnda
      have hxb : x ∈ b := hsub' x (List.mem_cons_self ..)
      have hle := ih (b.erase x) hrs (fun y hy =>
        (List.mem_erase_of_ne (fun heq => hnx (by rw [← heq]; exact hy))).mpr (hsub' y (List.mem_cons_of_mem x hy)))
      have hler := List.length_erase_of_mem hxb
      have hb_pos : 0 < b.length := List.length_pos_of_mem hxb
      simp only [List.length_cons]; omega
  have := hcard xs (List.range n) hnd hsub
  simpa using this

/-- **Master exactness result for `bfsVis`**:
    After `n` rounds (with `es` bounded by `n` and `start < n`),
    `bfsVis es a b n [start]` is `Nodup`, contains only vertices `< n`,
    and its membership equals `ReachableWithout es a b start`! -/
theorem bfsVis_spec {n a b start : Nat} {es : List (Nat × Nat)}
    (hs : start < n) (hlt : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    let out := bfsVis es a b n [start]
    out.Nodup ∧
    (∀ x ∈ out, x < n) ∧
    (∀ w, w ∈ out ↔ ReachableWithout es a b start w) := by
  have hgen : ∀ (k : Nat) (vis : List Nat),
      vis.Nodup → (∀ x ∈ vis, x < n) →
      (∀ x ∈ vis, ReachableWithout es a b start x) →
      n - vis.length < k →
      let out := bfsVis es a b k vis
      out.Nodup ∧
      (∀ x ∈ out, x < n) ∧
      (∀ x ∈ out, ReachableWithout es a b start x) ∧
      (∀ x ∈ vis, x ∈ out) ∧
      (∀ e ∈ es, ¬((e.1 = a ∧ e.2 = b) ∨ (e.1 = b ∧ e.2 = a)) → (e.1 ∈ out ↔ e.2 ∈ out)) := by
    intro k
    induction k with
    | zero => intro _ _ _ _ hk; omega
    | succ k ih =>
      intro vis hnd hvis_lt hsnd hk
      simp only [bfsVis]
      have hstep := foldl_bfs_props (allEs := es) (fun _ h => h) hlt hnd hvis_lt hsnd
      let next := bfsEdgeStep es a b vis
      by_cases heq : next.length = vis.length
      · have hbe : (next.length == vis.length) = true := beq_iff_eq.mpr heq
        rw [ite_eq_left hbe]
        exact ⟨hnd, hvis_lt, hsnd, fun _ h => h, foldl_bfs_fixed_closed heq⟩
      · have hgt : vis.length < next.length := by
          have := hstep.2.1; change vis.length ≤ next.length at this; omega
        have hle_n : next.length ≤ n := nodup_lt_length_le hstep.2.2.1 hstep.2.2.2.1
        have hne_b : ¬((next.length == vis.length) = true) := by rw [beq_iff_eq]; exact heq
        rw [ite_eq_right hne_b]
        have hres := ih next hstep.2.2.1 hstep.2.2.2.1 hstep.2.2.2.2 (by omega)
        exact ⟨hres.1, hres.2.1, hres.2.2.1, fun x hx => hres.2.2.2.1 x (hstep.1 x hx), hres.2.2.2.2⟩
  have hres := hgen n [start] (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)
    (fun x hx => by simp at hx; omega)
    (fun x hx => by simp at hx; rw [hx]; exact .refl start)
    (by simp; omega)
  refine ⟨hres.1, hres.2.1, fun w => ⟨hres.2.2.1 w, ?_⟩⟩
  intro hr
  have hwalk : ∀ x y, x ∈ bfsVis es a b n [start] →
      ReachableWithout es a b x y → y ∈ bfsVis es a b n [start] := by
    intro x y hx h0
    induction h0 with
    | refl _ => exact hx
    | @step u v _ hadj hne _ ihw =>
      apply ihw
      rcases hadj with hm | hm
      · exact (hres.2.2.2.2 (u, v) hm hne).mp hx
      · have hne_r : ¬((v = a ∧ u = b) ∨ (v = b ∧ u = a)) := fun h0 =>
          hne (by rcases h0 with ⟨p, q⟩ | ⟨p, q⟩
                  · exact Or.inr ⟨q, p⟩
                  · exact Or.inl ⟨q, p⟩)
        exact (hres.2.2.2.2 (v, u) hm hne_r).mpr hx
  exact hwalk start w (hres.2.2.2.1 start (List.mem_cons_self ..)) hr

theorem bfsVis_len_eq_of_iff {xs ys : List Nat}
    (h1 : xs.Nodup) (h2 : ys.Nodup) (hiff : ∀ x, x ∈ xs ↔ x ∈ ys) :
    xs.length = ys.length :=
  Nat.le_antisymm
    (by
      have hcard : ∀ (a b : List Nat), a.Nodup → (∀ x ∈ a, x ∈ b) → a.length ≤ b.length := by
        intro a; induction a with
        | nil => intro _ _ _; simp
        | cons x rs ih =>
          intro b hnda hsub
          have ⟨hnx, hrs⟩ := List.nodup_cons.mp hnda
          have hxb := hsub x (List.mem_cons_self ..)
          have hle := ih (b.erase x) hrs (fun y hy =>
            (List.mem_erase_of_ne (fun heq => hnx (by rw [← heq]; exact hy))).mpr (hsub y (List.mem_cons_of_mem x hy)))
          have hler := List.length_erase_of_mem hxb
          have hb_pos : 0 < b.length := List.length_pos_of_mem hxb
          simp only [List.length_cons]; omega
      exact hcard xs ys h1 (fun x hx => (hiff x).mp hx))
    (by
      have hcard : ∀ (a b : List Nat), a.Nodup → (∀ x ∈ a, x ∈ b) → a.length ≤ b.length := by
        intro a; induction a with
        | nil => intro _ _ _; simp
        | cons x rs ih =>
          intro b hnda hsub
          have ⟨hnx, hrs⟩ := List.nodup_cons.mp hnda
          have hxb := hsub x (List.mem_cons_self ..)
          have hle := ih (b.erase x) hrs (fun y hy =>
            (List.mem_erase_of_ne (fun heq => hnx (by rw [← heq]; exact hy))).mpr (hsub y (List.mem_cons_of_mem x hy)))
          have hler := List.length_erase_of_mem hxb
          have hb_pos : 0 < b.length := List.length_pos_of_mem hxb
          simp only [List.length_cons]; omega
      exact hcard ys xs h2 (fun x hx => (hiff x).mpr hx))

theorem bfsVis_len_map_eq {xs ys : List Nat} {fwd inv : Nat → Nat} {m n : Nat}
    (h1 : xs.Nodup) (h2 : ys.Nodup)
    (hx_lt : ∀ x ∈ xs, x < m) (hy_lt : ∀ y ∈ ys, y < n)
    (_hfwd_lt : ∀ x, x < m → fwd x < n) (hinv_lt : ∀ y, y < n → inv y < m)
    (hleft : ∀ x, x < m → inv (fwd x) = x) (hright : ∀ y, y < n → fwd (inv y) = y)
    (hiff : ∀ x, x < m → (x ∈ xs ↔ fwd x ∈ ys)) :
    xs.length = ys.length := by
  have hcard : (xs.map fwd).length = ys.length :=
    bfsVis_len_eq_of_iff
      (nodup_map_injOn h1 (fun x hx y hy heq => by
        rw [← hleft x (hx_lt x hx), ← hleft y (hx_lt y hy), heq]))
      h2
      (fun y => by
        constructor
        · intro hm; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
          exact (hiff x (hx_lt x hx)).mp hx
        · intro hy
          refine List.mem_map.mpr ⟨inv y, (hiff (inv y) (hinv_lt y (hy_lt y hy))).mpr
            (by rwa [hright y (hy_lt y hy)]), hright y (hy_lt y hy)⟩)
  simpa using hcard

theorem iso_preserves_compSize {t1 t2 : CarbonTree}
    (hwf1 : t1.wellFormed = true) (hwf2 : t2.wellFormed = true)
    (iso : TreeIso t1.numCarbons t1.edges t2.numCarbons t2.edges)
    {a b : Nat} (ha : a < t1.numCarbons) (hb : b < t1.numCarbons) :
    compSize t1 a b = compSize t2 (iso.fwd a) (iso.fwd b) := by
  unfold compSize
  have hs1 := bfsVis_spec (a := a) (b := b) ha (wf_edges_bounds hwf1)
  have hs2 := bfsVis_spec (a := iso.fwd a) (b := iso.fwd b)
    (iso.fwd_lt a ha) (wf_edges_bounds hwf2)
  let hinv_iso : TreeIso t2.numCarbons t2.edges t1.numCarbons t1.edges :=
    { n_eq := iso.n_eq.symm
      fwd := iso.inv, inv := iso.fwd
      fwd_lt := iso.inv_lt, inv_lt := iso.fwd_lt
      left_inv := iso.right_inv, right_inv := iso.left_inv
      preserves_adj := fun x y hx hy => by
        have h := iso.preserves_adj (iso.inv x) (iso.inv y) (iso.inv_lt x hx) (iso.inv_lt y hy)
        rw [iso.right_inv x hx, iso.right_inv y hy] at h; exact h.symm }
  apply bfsVis_len_map_eq hs1.1 hs2.1 hs1.2.1 hs2.2.1 iso.fwd_lt iso.inv_lt iso.left_inv iso.right_inv
  intro w hw
  rw [hs1.2.2 w, hs2.2.2 (iso.fwd w)]
  constructor
  · exact iso_preserves_reachableWithout hwf1 iso ha hb ha
  · intro hr2
    have hr1 := iso_preserves_reachableWithout hwf2 hinv_iso
      (iso.fwd_lt a ha) (iso.fwd_lt b hb) (iso.fwd_lt a ha) hr2
    simp only [hinv_iso] at hr1
    have h1 := iso.left_inv a ha
    have h2 := iso.left_inv b hb
    have h3 := iso.left_inv w hw
    rwa [h1, h2, h3] at hr1

-- ---------------------------------------------------------------------------
-- Section 2: `WBuild` equivalence (Theorem T2, general W)
-- ---------------------------------------------------------------------------

/-- Inductive construction of a tree under free chain-walking `W` from ordered monomers `seq`. -/
inductive WBuild : List Nat → CarbonTree → Prop where
  | init {L0 : Nat} (hL0 : 4 ≤ L0) : WBuild [L0] (linearChain L0)
  | snoc {seq : List Nat} {t : CarbonTree} {site L : Nat} {is12 : Bool} :
      WBuild seq t →
      site < t.numCarbons →
      t.deg site ≤ 2 →
      4 ≤ L →
      WBuild (seq ++ [L]) (attachMonomerAt t site L is12)

theorem wbuild_wellFormed {seq : List Nat} {t : CarbonTree} (h : WBuild seq t) :
    t.wellFormed = true := by
  induction h with
  | init _ => exact linearChain_wellFormed _
  | snoc _ hs _ _ ih => exact attachMonomerAt_wellFormed ih hs

theorem wbuild_numCarbons {seq : List Nat} {t : CarbonTree} (h : WBuild seq t) :
    t.numCarbons = seq.sum := by
  induction h with
  | @init L0 hL0 => rw [linearChain_numCarbons (by omega)]; simp
  | @snoc seq t site L is12 _ _ _ hL ih =>
    rw [attachMonomerAt_numCarbons t site L is12 (by omega), ih, List.sum_append]; simp

theorem wbuild_all_ge {seq : List Nat} {t : CarbonTree} (h : WBuild seq t) :
    ∀ x ∈ seq, 4 ≤ x := by
  induction h with
  | init hL0 => intro x hx; simp at hx; omega
  | snoc _ _ _ hL ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx' | hx'
    · exact ih x hx'
    · simp at hx'; omega

theorem wbuild_max_deg_le_three {seq : List Nat} {t : CarbonTree} (h : WBuild seq t) :
    ∀ v, t.deg v ≤ 3 := by
  induction h with
  | @init L0 hL0 =>
    intro v; rw [linearChain_deg (by omega)]
    by_cases h1 : v = 0; · simp [h1]
    by_cases h2 : v < L0 - 1; · simp [h1, h2]
    by_cases h3 : v = L0 - 1; · simp [h3]
    simp [h1, h2, h3]
  | @snoc seq t site L is12 hw hs hds hL ih =>
    intro v
    have hwf := wbuild_wellFormed hw
    rw [attachMonomerAt_deg t is12 hwf hs (by omega)]
    by_cases hv : v < t.numCarbons
    · rw [ite_eq_left hv]
      by_cases hvs : v = site
      · subst hvs; rw [ite_eq_left rfl]; omega
      · rw [ite_eq_right hvs]; exact ih v
    · rw [ite_eq_right hv]
      have hne2 : L ≠ 2 := by omega
      cases is12 <;> simp only [Bool.false_eq_true, ↓reduceIte, hne2]
      · by_cases h1 : v = t.numCarbons; · rw [ite_eq_left h1]; omega
        rw [ite_eq_right h1]
        by_cases h2 : v = t.numCarbons + 1; · rw [ite_eq_left h2]; omega
        rw [ite_eq_right h2]
        by_cases h3 : v < t.numCarbons + L - 1; · rw [ite_eq_left h3]; omega
        rw [ite_eq_right h3]
        by_cases h4 : v = t.numCarbons + L - 1; · rw [ite_eq_left h4]; omega
        rw [ite_eq_right h4]; omega
      · by_cases h1 : v = t.numCarbons; · rw [ite_eq_left h1]; omega
        rw [ite_eq_right h1]
        by_cases h2 : v = t.numCarbons + 1; · rw [ite_eq_left h2]; omega
        rw [ite_eq_right h2]
        by_cases h3 : v < t.numCarbons + L - 1; · rw [ite_eq_left h3]; omega
        rw [ite_eq_right h3]
        by_cases h4 : v = t.numCarbons + L - 1; · rw [ite_eq_left h4]; omega
        rw [ite_eq_right h4]; omega

theorem runV3_W_imp_wbuild {steps : List V3Step} {s s' : V3State} {seq0 : List Nat}
    (hreg : s.regime = .W)
    (hw0 : WBuild seq0 s.tree)
    (hsite : s.metalSite < s.tree.numCarbons)
    (hrun : runV3 s steps = some s') :
    ∃ ins,
      s.remainingF.Perm (ins ++ s'.remainingF) ∧
      WBuild (seq0 ++ ins) s'.tree ∧
      s'.regime = .W := by
  induction steps generalizing s seq0 with
  | nil =>
    simp [runV3] at hrun; subst hrun
    exact ⟨[], by simp, by simpa using hw0, hreg⟩
  | cons op rest ih =>
    simp only [runV3] at hrun
    cases hst : stepV3 s op with
    | none => simp [hst] at hrun
    | some s1 =>
      simp only [hst] at hrun
      unfold stepV3 at hst
      by_cases hc : s.closed = true
      · simp [hc] at hst
      have hcf : s.closed = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hst
      cases op with
      | hydrogenate =>
        dsimp only at hst; split at hst <;> try contradiction
        simp only [Option.some.injEq] at hst; subst hst
        have hnil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons op2 _ => simp [runV3, stepV3] at hrun
        subst hnil
        simp [runV3] at hrun; subst hrun
        exact ⟨[], by simp, by simpa using hw0, hreg⟩
      | insert12 len =>
        dsimp only at hst; split at hst <;> try contradiction
        rename_i hlen
        cases hded : deductOne len s.remainingF with
        | none => simp [hded] at hst
        | some rem =>
          simp only [hded] at hst
          split at hst <;> try contradiction
          rename_i hdeg
          have hcond : (s.regime == V3Regime.M && s.tree.deg s.metalSite != 1) = false := by
            rw [hreg]; rfl
          simp only [hcond, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hst
          subst hst
          have hw1 : WBuild (seq0 ++ [len]) (attachMonomerAt s.tree s.metalSite len true) :=
            .snoc hw0 hsite (by omega) (by omega)
          have hnc1 := attachMonomerAt_numCarbons s.tree s.metalSite len true (by omega)
          have hrun' : runV3 { s with tree := attachMonomerAt s.tree s.metalSite len true,
                                      metalSite := s.tree.numCarbons + 1,
                                      remainingF := rem,
                                      usedMonomers := s.usedMonomers + 1 } rest = some s' := by
            simpa [hcf] using hrun
          obtain ⟨ins, hperm, hw', hreg'⟩ :=
            ih (s := { s with tree := attachMonomerAt s.tree s.metalSite len true,
                              metalSite := s.tree.numCarbons + 1,
                              remainingF := rem,
                              usedMonomers := s.usedMonomers + 1 })
              hreg hw1 (by dsimp only; omega) hrun'
          refine ⟨len :: ins, ?_, ?_, hreg'⟩
          · exact (deductOne_perm hded).trans (List.Perm.cons len hperm)
          · simpa [List.append_assoc] using hw'
      | insert21 len =>
        dsimp only at hst
        have hcond : (s.regime == V3Regime.M || decide (len < 4)) = decide (len < 4) := by
          rw [hreg]; rfl
        simp only [hcond] at hst
        by_cases hlt : len < 4
        · simp [hlt] at hst
        simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hst
        cases hded : deductOne len s.remainingF with
        | none => simp [hded] at hst
        | some rem =>
          simp only [hded] at hst
          split at hst <;> try contradiction
          rename_i hdeg
          simp only [Option.some.injEq] at hst; subst hst
          have hw1 : WBuild (seq0 ++ [len]) (attachMonomerAt s.tree s.metalSite len false) :=
            .snoc hw0 hsite (by omega) (by omega)
          have hnc1 := attachMonomerAt_numCarbons s.tree s.metalSite len false (by omega)
          have hrun' : runV3 { s with tree := attachMonomerAt s.tree s.metalSite len false,
                                      metalSite := s.tree.numCarbons + 1,
                                      remainingF := rem,
                                      usedMonomers := s.usedMonomers + 1 } rest = some s' := by
            simpa [hcf] using hrun
          obtain ⟨ins, hperm, hw', hreg'⟩ :=
            ih (s := { s with tree := attachMonomerAt s.tree s.metalSite len false,
                              metalSite := s.tree.numCarbons + 1,
                              remainingF := rem,
                              usedMonomers := s.usedMonomers + 1 })
              hreg hw1 (by dsimp only; omega) hrun'
          refine ⟨len :: ins, ?_, ?_, hreg'⟩
          · exact (deductOne_perm hded).trans (List.Perm.cons len hperm)
          · simpa [List.append_assoc] using hw'
      | chainWalk u =>
        dsimp only at hst
        have h1 : (s.regime == V3Regime.M) = false := by rw [hreg]; rfl
        have h2 : (s.regime == V3Regime.W_adj) = false := by rw [hreg]; rfl
        simp only [h1, h2, Bool.false_eq_true, Bool.false_and, ↓reduceIte] at hst
        split at hst <;> try contradiction
        rename_i hu_lt
        split at hst <;> try contradiction
        simp only [Option.some.injEq] at hst; subst hst
        have hrun' : runV3 { s with metalSite := u } rest = some s' := by
          simpa [hcf] using hrun
        exact ih (s := { s with metalSite := u }) hreg hw0 (by dsimp only; omega) hrun'
      | coupleDimer _ _ => simp [hreg] at hst
      | coupleTrimer _ _ _ => simp [hreg] at hst

theorem runV3_append {s s1 s2 : V3State} {xs ys : List V3Step}
    (h1 : runV3 s xs = some s1) (h2 : runV3 s1 ys = some s2) :
    runV3 s (xs ++ ys) = some s2 := by
  induction xs generalizing s with
  | nil => simp [runV3] at h1; subst h1; exact h2
  | cons op rest ih =>
    simp only [runV3] at h1
    cases hst : stepV3 s op with
    | none => simp [hst] at h1
    | some sm =>
      simp only [hst] at h1
      simp only [List.cons_append, runV3, hst]
      exact ih h1

theorem wbuild_exec_W_perm {seq : List Nat} {t : CarbonTree} (hw : WBuild seq t) :
    ∀ (F rem : List Nat), (∀ x ∈ rem, 4 ≤ x) → F.Perm (seq ++ rem) →
      ∃ L0 steps s0 s,
        initV3 .W .init12 L0 F = some s0 ∧
        runV3 s0 steps = some s ∧
        s.tree = t ∧
        s.remainingF.Perm rem ∧
        s.regime = .W ∧
        s.closed = false := by
  induction hw with
  | @init L0 hL0 =>
    intro F rem hrem hperm
    have hmem : L0 ∈ F := hperm.mem_iff.mpr (by simp)
    obtain ⟨rem0, hded⟩ := deductOne_of_mem hmem
    have hperm_rem : rem0.Perm rem :=
      List.Perm.cons_inv ((deductOne_perm hded).symm.trans (by simpa using hperm))
    have hbad : (decide (L0 < 4) || F.any (fun x => decide (x < 4))) = false := by
      apply Bool.eq_false_iff.mpr; intro hb
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hb
      rcases hb with hlt | ⟨x, hx, hxlt⟩
      · omega
      · rcases List.mem_append.mp (hperm.mem_iff.mp hx) with h | h
        · simp at h; omega
        · have := hrem x h; omega
    refine ⟨L0, [], { tree := linearChain L0, metalSite := 0, remainingF := rem0,
                      usedMonomers := 1, regime := .W, closed := false },
            { tree := linearChain L0, metalSite := 0, remainingF := rem0,
              usedMonomers := 1, regime := .W, closed := false },
            ?_, rfl, rfl, hperm_rem, rfl, rfl⟩
    unfold initV3; simp [hbad, hded]
  | @snoc seq t site L is12 _ hs hds hL ih =>
    intro F rem hrem hperm
    have hperm' : F.Perm (seq ++ (L :: rem)) := by simpa [List.append_assoc] using hperm
    have hrem' : ∀ x ∈ L :: rem, 4 ≤ x := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hL
      · exact hrem x hx'
    obtain ⟨L0, steps, s0, s, hinit, hrun, htree, hsrem, hreg, hcl⟩ := ih F (L :: rem) hrem' hperm'
    have hmemL : L ∈ s.remainingF := hsrem.mem_iff.mpr (List.mem_cons_self ..)
    obtain ⟨rem1, hded⟩ := deductOne_of_mem hmemL
    have hperm_rem1 : rem1.Perm rem :=
      List.Perm.cons_inv ((deductOne_perm hded).symm.trans hsrem)
    have hwalk : stepV3 s (.chainWalk site) = some { s with metalSite := site } := by
      unfold stepV3; rw [hcl, hreg, htree]
      simp [hs, show ¬(t.deg site > 2) by omega]
    let insOp : V3Step := if is12 then .insert12 L else .insert21 L
    have hins : stepV3 { s with metalSite := site } insOp =
        some { s with tree := attachMonomerAt t site L is12,
                      metalSite := t.numCarbons + 1,
                      remainingF := rem1,
                      usedMonomers := s.usedMonomers + 1 } := by
      cases is12 <;> unfold insOp stepV3 <;>
        (rw [hcl, hreg, htree]; simp [hded, show ¬(L < 4) by omega, show ¬(t.deg site > 2) by omega])
    have hrun1 : runV3 s [.chainWalk site, insOp] =
        some { s with tree := attachMonomerAt t site L is12,
                      metalSite := t.numCarbons + 1,
                      remainingF := rem1,
                      usedMonomers := s.usedMonomers + 1 } := by
      simp [runV3, hwalk, hins]
    exact ⟨L0, steps ++ [.chainWalk site, insOp], s0, _, hinit,
           runV3_append hrun hrun1, rfl, hperm_rem1, hreg, hcl⟩

/-- **Theorem T2 (General `W` Characterization)**:
    `G` is reachable under free chain-walking `W` from feedstock multiset `F`
    iff some permutation of `F` builds an isomorphic tree via `WBuild`. -/
theorem theorem_T2_W_iff {F : List Nat} {G : CarbonTree}
    (hge : ∀ x ∈ F, 4 ≤ x) :
    ReachableV3 .W F G ↔ ∃ seq t, seq.Perm F ∧ WBuild seq t ∧ UnlabeledIso t G := by
  constructor
  · intro ⟨mode, L0, steps, s0, s, hinit, hrun, _, hrem, hiso⟩
    have ⟨_, _, hs0, _, hreg0, _, _, _, _, _⟩ := initV3_invariants hinit
    have hded : deductOne L0 F = some s0.remainingF := by
      unfold initV3 at hinit; split at hinit <;> try contradiction
      cases mode <;> simp at hinit <;>
        (cases hd : deductOne L0 F with
         | none => simp [hd] at hinit
         | some r => simp [hd] at hinit; rw [← hinit])
    have hL0 : 4 ≤ L0 := (deductOne_all_ge hded hge).1
    have htree0 : s0.tree = linearChain L0 := by
      unfold initV3 at hinit; split at hinit <;> try contradiction
      cases mode <;> simp [hded] at hinit <;> rw [← hinit]
    have hw0 : WBuild [L0] s0.tree := by rw [htree0]; exact .init hL0
    obtain ⟨ins, hperm, hw', _⟩ := runV3_W_imp_wbuild hreg0 hw0 hs0 hrun
    rw [hrem, List.append_nil] at hperm
    exact ⟨L0 :: ins, s.tree,
           (List.Perm.cons L0 hperm).symm.trans (deductOne_perm hded).symm,
           hw', hiso⟩
  · intro ⟨seq, t, hperm, hw, hiso⟩
    obtain ⟨L0, steps, s0, s, hinit, hrun, htree, hrem_p, _, hcl⟩ :=
      wbuild_exec_W_perm hw F [] (by simp) (by simpa using hperm.symm)
    have hrem_nil : s.remainingF = [] := List.Perm.eq_nil hrem_p
    have hhyd : stepV3 s .hydrogenate = some { s with closed := true } := by
      unfold stepV3; simp [hcl, hrem_nil]
    have hrun' := runV3_append hrun (by simp [runV3, hhyd] :
      runV3 s [.hydrogenate] = some { s with closed := true })
    refine ⟨.init12, L0, steps ++ [.hydrogenate], s0, { s with closed := true },
            hinit, hrun', rfl, hrem_nil, ?_⟩
    simpa [htree] using hiso

-- ---------------------------------------------------------------------------
-- Section 3: Equal-length W cut-edge uniqueness (mod L invariant)
-- ---------------------------------------------------------------------------

/-- `WBuild` restricted to equal-length feedstock `List.replicate r L`, tracking exact cut edges. -/
inductive WBuildCut (L : Nat) : Nat → CarbonTree → List (Nat × Nat) → Prop where
  | init (hL : 4 ≤ L) : WBuildCut L 1 (linearChain L) []
  | snoc {r : Nat} {t : CarbonTree} {cuts : List (Nat × Nat)} {site : Nat} {is12 : Bool} :
      WBuildCut L r t cuts →
      site < t.numCarbons →
      t.deg site ≤ 2 →
      WBuildCut L (r + 1) (attachMonomerAt t site L is12) ((t.numCarbons, site) :: cuts)

theorem wbuildCut_pos {L r : Nat} {t : CarbonTree} {cuts : List (Nat × Nat)}
    (h : WBuildCut L r t cuts) : 1 ≤ r := by
  induction h with
  | init _ => omega
  | snoc _ _ _ ih => omega

theorem replicate_succ_append (r L : Nat) :
    List.replicate (r + 1) L = List.replicate r L ++ [L] := by
  induction r with
  | zero => rfl
  | succ r' ihr =>
    change L :: List.replicate (r' + 1) L = L :: (List.replicate r' L ++ [L])
    exact congrArg (L :: ·) ihr

theorem wbuildCut_imp_wbuild {L r : Nat} {t : CarbonTree} {cuts : List (Nat × Nat)}
    (h : WBuildCut L r t cuts) : WBuild (List.replicate r L) t := by
  induction h with
  | init hL => exact .init hL
  | @snoc r t cuts site is12 hw hs hds ih =>
    rw [replicate_succ_append]
    have hpos := wbuildCut_pos hw
    have hL : 4 ≤ L := wbuild_all_ge ih L (List.mem_replicate.mpr ⟨by omega, rfl⟩)
    exact .snoc ih hs hds hL

theorem wbuild_replicate_imp_wbuildCut {L r : Nat} {t : CarbonTree}
    (h : WBuild (List.replicate r L) t) :
    ∃ cuts, WBuildCut L r t cuts := by
  have hgen : ∀ {seq : List Nat} {t' : CarbonTree}, WBuild seq t' →
      ∀ r', seq = List.replicate r' L → ∃ cuts, WBuildCut L r' t' cuts := by
    intro seq t' hw
    induction hw with
    | @init L0 hL0 =>
      intro r' heq
      cases r' with
      | zero => simp at heq
      | succ r'' =>
        cases r'' with
        | zero => simp at heq; subst heq; exact ⟨[], .init hL0⟩
        | succ _ => simp [List.replicate_succ] at heq
    | @snoc seq t site L1 is12 _ hs hds _ ih =>
      intro r' heq
      cases r' with
      | zero => simp at heq
      | succ r'' =>
        rw [replicate_succ_append] at heq
        have hlen_eq : seq.length = (List.replicate r'' L).length := by
          have hl := congrArg List.length heq
          simp only [List.length_append, List.length_singleton] at hl
          omega
        have ⟨hseq_eq, hL_eq⟩ := List.append_inj heq hlen_eq
        obtain ⟨cuts, hwc⟩ := ih r'' hseq_eq
        have : L1 = L := by simpa using hL_eq
        subst this
        exact ⟨(t.numCarbons, site) :: cuts, .snoc hwc hs hds⟩
  exact hgen h r rfl

theorem wbuildCut_length {L r : Nat} {t : CarbonTree} {cuts : List (Nat × Nat)}
    (h : WBuildCut L r t cuts) : cuts.length = r - 1 := by
  induction h with
  | init _ => rfl
  | @snoc r _ _ _ _ hw _ _ ih =>
    have hpos := wbuildCut_pos hw
    simp [ih]; omega

theorem attachChain_edges_iff (t0 : CarbonTree) (prev k : Nat) (e : Nat × Nat) :
    e ∈ (attachChain t0 prev k).edges ↔
      e ∈ t0.edges ∨
      (1 ≤ k ∧ e = (t0.numCarbons, prev)) ∨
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
      · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
      · exact Or.inl hm
      · exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega, h3⟩)
    · intro h
      rcases h with hm | ⟨_, rfl⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl (Or.inr hm)
      · exact Or.inl (Or.inl rfl)
      · by_cases heq : e.1 = t0.numCarbons + 1
        · exact Or.inr (Or.inl ⟨by omega, by ext <;> dsimp only <;> omega⟩)
        · exact Or.inr (Or.inr ⟨by omega, by omega, h3⟩)

theorem attachMonomerAt_edges_iff (t : CarbonTree) (site L : Nat) (is12 : Bool)
    (hL : 3 ≤ L) (e : Nat × Nat) :
    e ∈ (attachMonomerAt t site L is12).edges ↔
      e ∈ t.edges ∨
      e = (t.numCarbons, site) ∨
      e = (t.numCarbons + 1, t.numCarbons) ∨
      e = (t.numCarbons + 2, if is12 then t.numCarbons else t.numCarbons + 1) ∨
      (t.numCarbons + 2 < e.1 ∧ e.1 < t.numCarbons + L ∧ e.2 + 1 = e.1) := by
  simp only [attachMonomerAt]
  rw [attachChain_edges_iff]
  simp only [CarbonTree.edges, List.mem_cons, CarbonTree.numCarbons]
  have h1 : 1 ≤ L - 2 := by omega
  constructor
  · intro h
    rcases h with (rfl | rfl | hm) | ⟨_, rfl⟩ | ⟨ha, hb, hc⟩
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl hm
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, hc⟩)))
  · intro h
    rcases h with hm | rfl | rfl | rfl | ⟨ha, hb, hc⟩
    · exact Or.inl (Or.inr (Or.inr hm))
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inl ⟨h1, rfl⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega, hc⟩)

theorem linearChain_edges_iff (L : Nat) (hL : 1 ≤ L) (e : Nat × Nat) :
    e ∈ (linearChain L).edges ↔ 1 ≤ e.1 ∧ e.1 < L ∧ e.2 + 1 = e.1 := by
  cases L with
  | zero => omega
  | succ k =>
    simp only [linearChain]
    rw [attachChain_edges_iff]
    simp only [CarbonTree.edges, List.not_mem_nil, false_or, CarbonTree.numCarbons]
    constructor
    · intro h
      rcases h with ⟨_, rfl⟩ | ⟨h1, h2, h3⟩
      · exact ⟨by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, h3⟩
    · intro ⟨h1, h2, h3⟩
      by_cases he1 : e.1 = 1
      · exact Or.inl ⟨by omega, by ext <;> dsimp only <;> omega⟩
      · exact Or.inr ⟨by omega, by omega, h3⟩

theorem wbuildCut_cuts_mem_edges {L r : Nat} {t : CarbonTree} {cuts : List (Nat × Nat)}
    (h : WBuildCut L r t cuts) : ∀ e ∈ cuts, e ∈ t.edges := by
  induction h with
  | init _ => intro _ hm; simp at hm
  | @snoc r t cuts site is12 hw _ _ ih =>
    intro e he
    have hL : 4 ≤ L := wbuild_all_ge (wbuildCut_imp_wbuild hw) L
      (List.mem_replicate.mpr ⟨by have := wbuildCut_pos hw; omega, rfl⟩)
    rcases List.mem_cons.mp he with rfl | hm
    · exact (attachMonomerAt_edges_iff t site L is12 (by omega) _).mpr (Or.inr (Or.inl rfl))
    · exact (attachMonomerAt_edges_iff t site L is12 (by omega) _).mpr (Or.inl (ih e hm))

theorem wbuildCut_edges_nodup {t : CarbonTree} (hwf : t.wellFormed = true) :
    t.edges.Nodup := by
  induction t with
  | base => exact List.nodup_nil
  | attach s p ih =>
    simp only [CarbonTree.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hwf.1⟩
    have ⟨h1, _⟩ := wellFormed_edges_lt hwf.1 _ hm
    omega

theorem wbuildCut_cuts_nodup {L r : Nat} {t : CarbonTree} {cuts : List (Nat × Nat)}
    (h : WBuildCut L r t cuts) : cuts.Nodup := by
  induction h with
  | init _ => exact List.nodup_nil
  | @snoc r t cuts site is12 hw _ _ ih =>
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih⟩
    have ⟨h1, _⟩ := wellFormed_edges_lt (wbuild_wellFormed (wbuildCut_imp_wbuild hw))
      _ (wbuildCut_cuts_mem_edges hw _ hm)
    omega

theorem interval_card (lo hi : Nat) (h : lo ≤ hi) :
    ((List.range hi).filter (fun w => decide (lo ≤ w))).length = hi - lo := by
  have haux : ∀ k, ((List.range (lo + k)).filter (fun w => decide (lo ≤ w))).length = k := by
    intro k; induction k with
    | zero =>
      have : (List.range lo).filter (fun w => decide (lo ≤ w)) = [] := by
        apply List.filter_eq_nil_iff.mpr; intro x hx
        have := List.mem_range.mp hx; simp; omega
      simp [this]
    | succ k ih =>
      rw [show lo + (k + 1) = (lo + k) + 1 by omega, List.range_succ, List.filter_append]
      simp [ih, show lo ≤ lo + k by omega]
  have := haux (hi - lo)
  rwa [show lo + (hi - lo) = hi by omega] at this

theorem bfsVis_len_eq_interval {es : List (Nat × Nat)} {n a b start lo hi : Nat}
    (hs : start < n) (hlt : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hlo : lo ≤ hi) (hhi : hi ≤ n)
    (hiff : ∀ w, w < n → (ReachableWithout es a b start w ↔ lo ≤ w ∧ w < hi)) :
    (bfsVis es a b n [start]).length = hi - lo := by
  have hsp := bfsVis_spec (a := a) (b := b) hs hlt
  have hfilt_nd : ((List.range hi).filter (fun w => decide (lo ≤ w))).Nodup :=
    List.nodup_range.filter _
  have heq := bfsVis_len_eq_of_iff hsp.1 hfilt_nd (fun w => by
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · intro hm
      have hw : w < n := hsp.2.1 w hm
      have ⟨h1, h2⟩ := (hiff w hw).mp ((hsp.2.2 w).mp hm)
      exact ⟨h2, h1⟩
    · intro ⟨h2, h1⟩
      exact (hsp.2.2 w).mpr ((hiff w (by omega)).mpr ⟨h1, h2⟩))
  rw [heq, interval_card lo hi hlo]

theorem linearChain_compSize_ge {L k : Nat} (hL : 1 ≤ L) (hk1 : 1 ≤ k) (hk2 : k < L) :
    compSize (linearChain L) k (k - 1) = L - k := by
  have hwf := linearChain_wellFormed L
  have hnc := linearChain_numCarbons hL
  unfold compSize
  have := bfsVis_len_eq_interval (es := (linearChain L).edges) (n := (linearChain L).numCarbons)
    (a := k) (b := k - 1) (start := k) (lo := k) (hi := L)
    (by omega) (wf_edges_bounds hwf) (by omega) (by omega) (fun w hw => by
      constructor
      · intro hr
        have hstay : ∀ x y, k ≤ x ∧ x < L →
            ReachableWithout (linearChain L).edges k (k - 1) x y → k ≤ y ∧ y < L := by
          intro x y hx h0; induction h0 with
          | refl _ => exact hx
          | @step u v _ hadj hne _ ih =>
            apply ih; rcases hadj with hm | hm <;> rw [linearChain_edges_iff L hL] at hm
            · by_cases hu : u = k
              · exfalso; apply hne; left; omega
              · omega
            · omega
        exact hstay k w ⟨Nat.le_refl k, hk2⟩ hr
      · intro ⟨hw1, hw2⟩
        have hwalk : ∀ d, k + d < L → ReachableWithout (linearChain L).edges k (k - 1) k (k + d) := by
          intro d; induction d with
          | zero => intro _; exact .refl k
          | succ d ih =>
            intro hd
            refine reachableWithout_trans (ih (by omega)) (.step ?_ (by omega) (.refl _))
            right; rw [linearChain_edges_iff L hL]; omega
        simpa [show k + (w - k) = w by omega] using hwalk (w - k) (by omega))
  exact this

theorem attach_new_reachable_from_n0 {t : CarbonTree} {site L : Nat} {is12 : Bool}
    (hs : site < t.numCarbons) (hL : 3 ≤ L) {w : Nat} (hw1 : t.numCarbons ≤ w) (hw2 : w < t.numCarbons + L) :
    ReachableWithout (attachMonomerAt t site L is12).edges t.numCarbons site t.numCarbons w := by
  have h01 : areAdjacent (attachMonomerAt t site L is12).edges t.numCarbons (t.numCarbons + 1) :=
    Or.inr ((attachMonomerAt_edges_iff t site L is12 hL _).mpr (Or.inr (Or.inr (Or.inl rfl))))
  have htail : ∀ d, 2 + d < L →
      ReachableWithout (attachMonomerAt t site L is12).edges t.numCarbons site
        (t.numCarbons + 2) (t.numCarbons + 2 + d) := by
    intro d; induction d with
    | zero => intro _; exact .refl _
    | succ d ih =>
      intro hd
      refine reachableWithout_trans (ih (by omega)) (.step ?_ (by omega) (.refl _))
      right; rw [attachMonomerAt_edges_iff t site L is12 hL]; right; right; right; right
      exact ⟨by omega, by omega, by omega⟩
  by_cases h0 : w = t.numCarbons
  · rw [h0]; exact .refl _
  by_cases h1 : w = t.numCarbons + 1
  · rw [h1]; exact .step h01 (by omega) (.refl _)
  have hstep2 : ReachableWithout (attachMonomerAt t site L is12).edges t.numCarbons site
      t.numCarbons (t.numCarbons + 2) := by
    cases is12
    · refine .step h01 (by omega) (.step ?_ (by omega) (.refl _))
      right; exact (attachMonomerAt_edges_iff t site L false hL _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · refine .step ?_ (by omega) (.refl _)
      right; exact (attachMonomerAt_edges_iff t site L true hL _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  exact reachableWithout_trans hstep2
    (by simpa [show t.numCarbons + 2 + (w - (t.numCarbons + 2)) = w by omega] using
        htail (w - (t.numCarbons + 2)) (by omega))

theorem attach_bridge_stay_new {t : CarbonTree} (hwf : t.wellFormed = true)
    {site L : Nat} {is12 : Bool} (hL : 3 ≤ L) {x y : Nat}
    (hx : t.numCarbons ≤ x ∧ x < t.numCarbons + L)
    (hr : ReachableWithout (attachMonomerAt t site L is12).edges t.numCarbons site x y) :
    t.numCarbons ≤ y ∧ y < t.numCarbons + L := by
  induction hr with
  | refl _ => exact hx
  | @step u v _ hadj hne _ ih =>
    apply ih
    rcases hadj with hm | hm <;> rw [attachMonomerAt_edges_iff t site L is12 hL] at hm
    · rcases hm with hold | heq | heq | heq | ⟨h1, h2, h3⟩
      · have ⟨ha, _⟩ := wellFormed_edges_lt hwf _ hold; omega
      · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
        exfalso; apply hne; left; exact ⟨h1, h2⟩
      · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; omega
      · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
        cases is12 <;> simp at h2 <;> omega
      · omega
    · rcases hm with hold | heq | heq | heq | ⟨h1, h2, h3⟩
      · have ⟨_, hb⟩ := wellFormed_edges_lt hwf _ hold; omega
      · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
        exfalso; apply hne; right; exact ⟨h2, h1⟩
      · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; omega
      · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
        cases is12 <;> simp at h1 <;> omega
      · omega

theorem attach_bridge_compSize {t : CarbonTree} (hwf : t.wellFormed = true)
    {site L : Nat} {is12 : Bool} (hs : site < t.numCarbons) (hL : 3 ≤ L) :
    compSize (attachMonomerAt t site L is12) t.numCarbons site = L := by
  have hwf1 : (attachMonomerAt t site L is12).wellFormed = true :=
    attachMonomerAt_wellFormed hwf hs
  have hnc1 := attachMonomerAt_numCarbons t site L is12 (by omega)
  unfold compSize
  have := bfsVis_len_eq_interval (es := (attachMonomerAt t site L is12).edges)
    (n := (attachMonomerAt t site L is12).numCarbons)
    (a := t.numCarbons) (b := site) (start := t.numCarbons)
    (lo := t.numCarbons) (hi := t.numCarbons + L)
    (by omega) (wf_edges_bounds hwf1) (by omega) (by omega)
    (fun w _ => ⟨attach_bridge_stay_new hwf hL ⟨Nat.le_refl _, by omega⟩,
                 fun ⟨h1, h2⟩ => attach_new_reachable_from_n0 hs hL h1 h2⟩)
  omega

theorem attach_old_edge_stay_iff {t : CarbonTree} (hwf : t.wellFormed = true)
    {site L : Nat} {is12 : Bool} (hs : site < t.numCarbons) (hL : 3 ≤ L)
    {a b : Nat} (ha : a < t.numCarbons) (hb : b < t.numCarbons) :
    (∀ w, w < t.numCarbons →
      (ReachableWithout (attachMonomerAt t site L is12).edges a b a w ↔
       ReachableWithout t.edges a b a w)) ∧
    (∀ w, t.numCarbons ≤ w → w < t.numCarbons + L →
      (ReachableWithout (attachMonomerAt t site L is12).edges a b a w ↔
       ReachableWithout t.edges a b a site)) := by
  have hlift : ∀ x y, ReachableWithout t.edges a b x y →
      ReachableWithout (attachMonomerAt t site L is12).edges a b x y := by
    intro x y hr; induction hr with
    | refl _ => exact .refl _
    | @step u v _ hadj hne _ ih =>
      have hadj' : areAdjacent (attachMonomerAt t site L is12).edges u v := by
        rcases hadj with hm | hm
        · exact Or.inl ((attachMonomerAt_edges_iff t site L is12 hL _).mpr (Or.inl hm))
        · exact Or.inr ((attachMonomerAt_edges_iff t site L is12 hL _).mpr (Or.inl hm))
      exact .step hadj' hne ih
  let proj : Nat → Nat := fun v => if v < t.numCarbons then v else site
  have hplt : ∀ x, x < t.numCarbons → proj x = x := fun x hx => ite_eq_left hx
  have hpge : ∀ x, t.numCarbons ≤ x → proj x = site := fun x hx => ite_eq_right (by omega)
  have hproj : ∀ x y, ReachableWithout (attachMonomerAt t site L is12).edges a b x y →
      ReachableWithout t.edges a b (proj x) (proj y) := by
    intro x y hr; induction hr with
    | refl _ => exact .refl _
    | @step u v z hadj hne _ ih =>
      have hskip : proj u = site → proj v = site → ReachableWithout t.edges a b (proj u) (proj z) := by
        intro h1 h2; rw [h1, ← h2]; exact ih
      rcases hadj with hm | hm <;> rw [attachMonomerAt_edges_iff t site L is12 hL] at hm
      · rcases hm with hold | heq | heq | heq | ⟨h1, _, _⟩
        · have ⟨hu, hv⟩ := wf_edges_bounds hwf _ hold
          change u < t.numCarbons at hu; change v < t.numCarbons at hv
          rw [hplt u hu]; rw [hplt v hv] at ih
          exact .step (Or.inl hold) hne ih
        · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp only at h1 h2
          exact hskip (hpge u (by omega)) (by rw [h2]; exact hplt site hs)
        · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp only at h1 h2
          exact hskip (hpge u (by omega)) (hpge v (by omega))
        · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp only at h1 h2
          have hvge : t.numCarbons ≤ v := by cases is12 <;> simp at h2 <;> omega
          exact hskip (hpge u (by omega)) (hpge v hvge)
        · exact hskip (hpge u (by omega)) (hpge v (by omega))
      · rcases hm with hold | heq | heq | heq | ⟨_, h2, h3⟩
        · have ⟨hv, hu⟩ := wf_edges_bounds hwf _ hold
          change u < t.numCarbons at hu; change v < t.numCarbons at hv
          rw [hplt u hu]; rw [hplt v hv] at ih
          exact .step (Or.inr hold) hne ih
        · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp only at h1 h2
          exact hskip (by rw [h2]; exact hplt site hs) (hpge v (by omega))
        · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp only at h1 h2
          exact hskip (hpge u (by omega)) (hpge v (by omega))
        · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp only at h1 h2
          have huge : t.numCarbons ≤ u := by cases is12 <;> simp only [↓reduceIte, Bool.false_eq_true] at h2 <;> omega
          exact hskip (hpge u huge) (hpge v (by omega))
        · exact hskip (hpge u (by omega)) (hpge v (by omega))
  constructor
  · intro w hw; constructor
    · intro hr; have h := hproj a w hr; rwa [hplt a ha, hplt w hw] at h
    · exact hlift a w
  · intro w hw1 hw2; constructor
    · intro hr; have h := hproj a w hr; rwa [hplt a ha, hpge w hw1] at h
    · intro hrs
      have hbridge : areAdjacent (attachMonomerAt t site L is12).edges site t.numCarbons :=
        Or.inr ((attachMonomerAt_edges_iff t site L is12 hL _).mpr (Or.inr (Or.inl rfl)))
      have hnew_w : ReachableWithout (attachMonomerAt t site L is12).edges a b t.numCarbons w := by
        have haux : ∀ x y, t.numCarbons ≤ x → x < t.numCarbons + L →
            ReachableWithout (attachMonomerAt t site L is12).edges t.numCarbons site x y →
            ReachableWithout (attachMonomerAt t site L is12).edges a b x y := by
          intro x y hx1 hx2 h0; induction h0 with
          | refl _ => exact .refl _
          | @step u v _ hadj hne0 _ ih0 =>
            have hv := attach_bridge_stay_new hwf hL ⟨hx1, hx2⟩ (.step hadj hne0 (.refl v))
            exact .step hadj (by omega) (ih0 hv.1 hv.2)
        exact haux t.numCarbons w (Nat.le_refl _) (by omega)
          (attach_new_reachable_from_n0 hs hL hw1 hw2)
      exact reachableWithout_trans (hlift a site hrs) (.step hbridge (by omega) hnew_w)

theorem attach_old_edge_compSize_mod {t : CarbonTree} (hwf : t.wellFormed = true)
    {site L : Nat} {is12 : Bool} (hs : site < t.numCarbons) (hL : 3 ≤ L)
    {a b : Nat} (ha : a < t.numCarbons) (hb : b < t.numCarbons) :
    compSize (attachMonomerAt t site L is12) a b % L = compSize t a b % L := by
  have hwf1 : (attachMonomerAt t site L is12).wellFormed = true :=
    attachMonomerAt_wellFormed hwf hs
  have hnc1 := attachMonomerAt_numCarbons t site L is12 (by omega)
  have ⟨hold, hnew⟩ := attach_old_edge_stay_iff (is12 := is12) hwf hs hL ha hb
  have hsp0 := bfsVis_spec (a := a) (b := b) ha (wf_edges_bounds hwf)
  have hsp1 := bfsVis_spec (a := a) (b := b) (by omega : a < (attachMonomerAt t site L is12).numCarbons)
    (wf_edges_bounds hwf1)
  unfold compSize
  by_cases hsite_in : ReachableWithout t.edges a b a site
  · let newBlock := (List.range (t.numCarbons + L)).filter (fun w => decide (t.numCarbons ≤ w))
    have hnd_u : (bfsVis t.edges a b t.numCarbons [a] ++ newBlock).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hsp0.1, List.nodup_range.filter _, fun x hx y hy hxy => ?_⟩
      subst hxy
      have h1 := hsp0.2.1 x hx
      have h2 := (List.mem_filter.mp hy).2
      simp at h2; omega
    have hlen_u := bfsVis_len_eq_of_iff hsp1.1 hnd_u (fun w => by
      simp only [newBlock, List.mem_append, List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · intro hw1
        have hw_lt := hsp1.2.1 w hw1
        have hr := (hsp1.2.2 w).mp hw1
        by_cases hw0 : w < t.numCarbons
        · left; exact (hsp0.2.2 w).mpr ((hold w hw0).mp hr)
        · right; exact ⟨by omega, by omega⟩
      · rintro (hw0 | ⟨hhi, hlo⟩)
        · exact (hsp1.2.2 w).mpr ((hold w (hsp0.2.1 w hw0)).mpr ((hsp0.2.2 w).mp hw0))
        · exact (hsp1.2.2 w).mpr ((hnew w hlo (by omega)).mpr hsite_in))
    rw [hlen_u, List.length_append, interval_card t.numCarbons (t.numCarbons + L) (by omega)]
    simp
  · have hlen_eq := bfsVis_len_eq_of_iff hsp1.1 hsp0.1 (fun w => by
      constructor
      · intro hw1
        have hw_lt := hsp1.2.1 w hw1
        have hr := (hsp1.2.2 w).mp hw1
        by_cases hw0 : w < t.numCarbons
        · exact (hsp0.2.2 w).mpr ((hold w hw0).mp hr)
        · exact absurd ((hnew w (by omega) (by omega)).mp hr) hsite_in
      · intro hw0
        exact (hsp1.2.2 w).mpr ((hold w (hsp0.2.1 w hw0)).mpr ((hsp0.2.2 w).mp hw0)))
    rw [hlen_eq]

theorem attach_intra_edge_compSize_not_dvd {t : CarbonTree} (hwf : t.wellFormed = true)
    {site L : Nat} {is12 : Bool} (hs : site < t.numCarbons) (hL : 4 ≤ L) {e : Nat × Nat}
    (hnew : e = (t.numCarbons + 1, t.numCarbons) ∨
            e = (t.numCarbons + 2, if is12 then t.numCarbons else t.numCarbons + 1) ∨
            (t.numCarbons + 2 < e.1 ∧ e.1 < t.numCarbons + L ∧ e.2 + 1 = e.1)) :
    compSize (attachMonomerAt t site L is12) e.1 e.2 % L ≠ 0 := by
  have hwf1 : (attachMonomerAt t site L is12).wellFormed = true :=
    attachMonomerAt_wellFormed hwf hs
  have hnc1 := attachMonomerAt_numCarbons t site L is12 (by omega)
  have htail_len : ∀ lo prev,
      (is12 = false ∧ lo = t.numCarbons + 1 ∧ prev = t.numCarbons) ∨
      (is12 = true ∧ lo = t.numCarbons + 2 ∧ prev = t.numCarbons) ∨
      (is12 = false ∧ lo = t.numCarbons + 2 ∧ prev = t.numCarbons + 1) ∨
      (t.numCarbons + 2 < lo ∧ lo < t.numCarbons + L ∧ prev + 1 = lo) →
      compSize (attachMonomerAt t site L is12) lo prev = t.numCarbons + L - lo := by
    intro lo prev hcase
    have hlo_b : t.numCarbons < lo ∧ lo < t.numCarbons + L := by
      rcases hcase with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨h1, h2, _⟩ <;> omega
    unfold compSize
    exact bfsVis_len_eq_interval (a := lo) (b := prev) (start := lo)
      (lo := lo) (hi := t.numCarbons + L) (by omega) (wf_edges_bounds hwf1)
      (by omega) (by omega) (fun w _ => by
        constructor
        · intro hr
          have hstay : ∀ x y, lo ≤ x ∧ x < t.numCarbons + L →
              ReachableWithout (attachMonomerAt t site L is12).edges lo prev x y →
              lo ≤ y ∧ y < t.numCarbons + L := by
            intro x y hx h0; induction h0 with
            | refl _ => exact hx
            | @step u v _ hadj hne _ ih =>
              apply ih
              rcases hadj with hm | hm <;> rw [attachMonomerAt_edges_iff t site L is12 (by omega)] at hm
              · rcases hm with hold | heq | heq | heq | ⟨h1, h2, h3⟩
                · have ⟨ha, _⟩ := wellFormed_edges_lt hwf _ hold; omega
                · have h1 := congrArg Prod.fst heq; dsimp only at h1; omega
                · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp only at h1 h2
                  rcases hcase with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, _⟩
                  · exfalso; apply hne; left; exact ⟨h1, h2⟩
                  · omega
                  · omega
                  · omega
                · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp only at h1 h2
                  rcases hcase with ⟨hf, _, _⟩ | ⟨ht, rfl, rfl⟩ | ⟨hf, rfl, rfl⟩ | ⟨_, _, _⟩
                  · simp [hf] at h2; omega
                  · simp [ht] at h2; exfalso; apply hne; left; exact ⟨h1, h2⟩
                  · simp [hf] at h2; exfalso; apply hne; left; exact ⟨h1, h2⟩
                  · omega
                · by_cases hu : u = lo
                  · rcases hcase with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, hp⟩ <;> omega
                  · omega
              · rcases hm with hold | heq | heq | heq | ⟨h1, h2, h3⟩
                · have ⟨_, hb⟩ := wellFormed_edges_lt hwf _ hold; omega
                · have h2 := congrArg Prod.snd heq; dsimp only at h2; omega
                · have h2 := congrArg Prod.snd heq; dsimp only at h2; omega
                · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp only at h1 h2
                  rcases hcase with ⟨hf, rfl, rfl⟩ | ⟨ht, rfl, rfl⟩ | ⟨hf, rfl, rfl⟩ | ⟨_, _, _⟩
                  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h2; omega
                  · simp only [ht, ↓reduceIte] at h2; omega
                  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h2; omega
                  · cases is12 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2 <;> omega
                · omega
          exact hstay lo w ⟨Nat.le_refl _, hlo_b.2⟩ hr
        · intro ⟨hw1, hw2⟩
          have hwalk : ∀ d, lo + d < t.numCarbons + L →
              ReachableWithout (attachMonomerAt t site L is12).edges lo prev lo (lo + d) := by
            intro d; induction d with
            | zero => intro _; exact .refl _
            | succ d ih =>
              intro hd
              refine reachableWithout_trans (ih (by omega)) (.step ?_ ?_ (.refl _))
              · right; rw [attachMonomerAt_edges_iff t site L is12 (by omega)]
                by_cases hj : lo + d = t.numCarbons + 1
                · rcases hcase with ⟨hf, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
                  · right; right; right; left
                    exact Prod.ext (by dsimp only; omega) (by rw [hf]; dsimp only; exact hj)
                  · omega
                  · omega
                  · omega
                · right; right; right; right
                  rcases hcase with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, _⟩ <;> dsimp only <;> omega
              · rcases hcase with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, _⟩ <;> omega
          simpa [show lo + (w - lo) = w by omega] using hwalk (w - lo) (by omega))
  rcases hnew with rfl | rfl | ⟨h1, h2, h3⟩
  · cases hmode : is12
    · rw [hmode] at htail_len
      dsimp only
      rw [htail_len (t.numCarbons + 1) t.numCarbons (Or.inl ⟨rfl, rfl, rfl⟩)]
      rw [show t.numCarbons + L - (t.numCarbons + 1) = L - 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hmode] at hwf1 hnc1
      unfold compSize
      have hlen1 := bfsVis_len_eq_interval (es := (attachMonomerAt t site L true).edges)
        (n := (attachMonomerAt t site L true).numCarbons)
        (a := t.numCarbons + 1) (b := t.numCarbons) (start := t.numCarbons + 1)
        (lo := t.numCarbons + 1) (hi := t.numCarbons + 2) (by omega) (wf_edges_bounds hwf1)
        (by omega) (by omega) (fun w _ => by
          constructor
          · intro hr
            have hstay : ∀ x y, x = t.numCarbons + 1 →
                ReachableWithout (attachMonomerAt t site L true).edges (t.numCarbons + 1) t.numCarbons x y →
                y = t.numCarbons + 1 := by
              intro x y hx h0; induction h0 with
              | refl _ => exact hx
              | @step u v _ hadj hne _ ih =>
                subst hx; rcases hadj with hm | hm <;>
                  rw [attachMonomerAt_edges_iff t site L true (by omega)] at hm
                · rcases hm with hold | heq | heq | heq | ⟨ha, _, _⟩
                  · have ⟨h1, _⟩ := wellFormed_edges_lt hwf _ hold; omega
                  · have h1 := congrArg Prod.fst heq; dsimp only at h1; omega
                  · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp only at h1 h2
                    exfalso; apply hne; left; exact ⟨h1, h2⟩
                  · have h1 := congrArg Prod.fst heq; dsimp only at h1; omega
                  · omega
                · rcases hm with hold | heq | heq | heq | ⟨_, _, hc⟩
                  · have ⟨_, h2⟩ := wellFormed_edges_lt hwf _ hold; omega
                  · have h2 := congrArg Prod.snd heq; dsimp only at h2; omega
                  · have h2 := congrArg Prod.snd heq; dsimp only at h2; omega
                  · have h2 := congrArg Prod.snd heq; simp only [↓reduceIte] at h2; omega
                  · omega
            have := hstay _ w rfl hr; omega
          · intro ⟨hw1, hw2⟩; rw [show w = t.numCarbons + 1 by omega]; exact .refl _)
      rw [hlen1, show t.numCarbons + 2 - (t.numCarbons + 1) = 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega
  · cases hmode : is12
    · rw [hmode] at htail_len
      dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [htail_len (t.numCarbons + 2) (t.numCarbons + 1) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))]
      rw [show t.numCarbons + L - (t.numCarbons + 2) = L - 2 by omega, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hmode] at htail_len
      dsimp only
      simp only [↓reduceIte]
      rw [htail_len (t.numCarbons + 2) t.numCarbons (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))]
      rw [show t.numCarbons + L - (t.numCarbons + 2) = L - 2 by omega, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [htail_len e.1 e.2 (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩)))]
    rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- **Theorem T2a (Unique Equal-Length Cut Edges)**:
    In every `WBuildCut L r t cuts`, `e ∈ t.edges` has `compSize t e.1 e.2 % L = 0 ↔ e ∈ cuts`. -/
theorem theorem_T2_equal_length_cut_edges_unique {L r : Nat} {t : CarbonTree}
    {cuts : List (Nat × Nat)} (h : WBuildCut L r t cuts) :
    ∀ e ∈ t.edges, (compSize t e.1 e.2 % L = 0 ↔ e ∈ cuts) := by
  induction h with
  | init hL =>
    intro e he
    rw [linearChain_edges_iff L (by omega)] at he
    have hval := linearChain_compSize_ge (L := L) (k := e.1) (by omega) he.1 he.2.1
    rw [show e.1 - 1 = e.2 by omega] at hval
    rw [hval, Nat.mod_eq_of_lt (by omega)]
    exact ⟨fun hz => by omega, fun hc => by cases hc⟩
  | @snoc r t cuts site is12 hw hs _ ih =>
    have hL : 4 ≤ L := wbuild_all_ge (wbuildCut_imp_wbuild hw) L
      (List.mem_replicate.mpr ⟨by have := wbuildCut_pos hw; omega, rfl⟩)
    have hwf := wbuild_wellFormed (wbuildCut_imp_wbuild hw)
    intro e he
    rcases (attachMonomerAt_edges_iff t site L is12 (by omega) e).mp he with
      hold | rfl | h1 | h2 | h3
    · have ⟨ha, hb⟩ := wf_edges_bounds hwf _ hold
      rw [attach_old_edge_compSize_mod hwf hs (by omega) ha hb, ih e hold]
      simp only [List.mem_cons]
      exact ⟨Or.inr, fun h0 => h0.resolve_left (by intro heq; rw [heq] at ha; omega)⟩
    · have hbridge := attach_bridge_compSize (is12 := is12) (L := L) hwf hs (by omega)
      rw [hbridge, Nat.mod_self]; simp only [List.mem_cons, true_or]
    · exact ⟨fun h0 => absurd h0 (attach_intra_edge_compSize_not_dvd hwf hs hL (Or.inl h1)),
             fun hc => by
               rcases List.mem_cons.mp hc with heq | hmem
               · rw [h1] at heq; have := congrArg Prod.fst heq; dsimp only at this; omega
               · have ⟨ha, _⟩ := wf_edges_bounds hwf _ (wbuildCut_cuts_mem_edges hw _ hmem)
                 rw [h1] at ha; dsimp only at ha; omega⟩
    · exact ⟨fun h0 => absurd h0 (attach_intra_edge_compSize_not_dvd hwf hs hL (Or.inr (Or.inl h2))),
             fun hc => by
               rcases List.mem_cons.mp hc with heq | hmem
               · rw [h2] at heq; have := congrArg Prod.fst heq; dsimp only at this; omega
               · have ⟨ha, _⟩ := wf_edges_bounds hwf _ (wbuildCut_cuts_mem_edges hw _ hmem)
                 rw [h2] at ha; dsimp only at ha; omega⟩
    · exact ⟨fun h0 => absurd h0 (attach_intra_edge_compSize_not_dvd hwf hs hL (Or.inr (Or.inr h3))),
             fun hc => by
               rcases List.mem_cons.mp hc with heq | hmem
               · have := congrArg Prod.fst heq; omega
               · have ⟨ha, _⟩ := wellFormed_edges_lt hwf _ (wbuildCut_cuts_mem_edges hw _ hmem)
                 omega⟩

/-- Exact equal-length cut-edge block decomposition predicate. -/
def EqualLenWDecomp (r L : Nat) (G : CarbonTree) : Prop :=
  ∃ t cuts, WBuildCut L r t cuts ∧ UnlabeledIso t G

/-- **Theorem T2b (Equal-Length `W` Exact Characterization)**. -/
theorem theorem_T2_equal_length_iff {r L : Nat} {G : CarbonTree}
    (hL : 4 ≤ L) :
    ReachableV3 .W (List.replicate r L) G ↔ EqualLenWDecomp r L G := by
  have hge : ∀ x ∈ List.replicate r L, 4 ≤ x := fun x hx => by
    have := (List.mem_replicate.mp hx).2; omega
  rw [theorem_T2_W_iff hge]
  constructor
  · intro ⟨seq, t, hperm, hw, hiso⟩
    have hseq : seq = List.replicate r L :=
      List.eq_replicate_iff.mpr ⟨by simpa using hperm.length_eq,
        fun x hx => (List.mem_replicate.mp (hperm.mem_iff.mp hx)).2⟩
    subst hseq
    obtain ⟨cuts, hwc⟩ := wbuild_replicate_imp_wbuildCut hw
    exact ⟨t, cuts, hwc, hiso⟩
  · intro ⟨t, cuts, hwc, hiso⟩
    exact ⟨List.replicate r L, t, List.Perm.refl _, wbuildCut_imp_wbuild hwc, hiso⟩

-- ---------------------------------------------------------------------------
-- Section 4: Fast, isomorphism-invariant sound checker `checkT2EqualLenW`
-- ---------------------------------------------------------------------------

def divCutEdges (t : CarbonTree) (L : Nat) : List (Nat × Nat) :=
  t.edges.filter (fun e => compSize t e.1 e.2 % L == 0)

def nonCutEdges (t : CarbonTree) (L : Nat) : List (Nat × Nat) :=
  t.edges.filter (fun e => !(compSize t e.1 e.2 % L == 0))

def degInEdges (es : List (Nat × Nat)) (v : Nat) : Nat :=
  es.foldl (fun acc e => if e.1 == v || e.2 == v then acc + 1 else acc) 0

/-- **Fast computable, iso-invariant necessary checker for `ReachableV3 .W (replicate r L) t`**. -/
def checkT2EqualLenW (r L : Nat) (t : CarbonTree) : Bool :=
  1 ≤ r && 4 ≤ L && t.wellFormed && (t.numCarbons == r * L) &&
  (List.range t.numCarbons).all (fun v => t.deg v ≤ 3) &&
  ((divCutEdges t L).length == r - 1) &&
  let intra := nonCutEdges t L
  (List.range t.numCarbons).all (fun v =>
    degInEdges intra v ≤ 2 && subSize t.numCarbons intra v == L)

theorem carbonTree_all_connected {t : CarbonTree} (hwf : t.wellFormed = true)
    {x y : Nat} (hx : x < t.numCarbons) (hy : y < t.numCarbons) :
    ReachableWithout t.edges t.numCarbons t.numCarbons x y := by
  have h0 : ∀ (T0 : CarbonTree), T0.wellFormed = true →
      ∀ z, z < T0.numCarbons → ReachableWithout T0.edges T0.numCarbons T0.numCarbons 0 z := by
    intro T0; induction T0 with
    | base => intro _ z hz; simp [CarbonTree.numCarbons] at hz; subst hz; exact .refl 0
    | attach s q ih =>
      intro hw0 z hz
      simp only [CarbonTree.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hw0
      simp only [CarbonTree.numCarbons] at hz
      have hlift : ∀ u v, u < s.numCarbons →
          ReachableWithout s.edges s.numCarbons s.numCarbons u v →
          ReachableWithout (CarbonTree.attach s q).edges (s.numCarbons + 1) (s.numCarbons + 1) u v := by
        intro u v _ hr; induction hr with
        | refl _ => exact .refl _
        | @step a b _ hadj _ _ ihr =>
          have ⟨ha, hb⟩ : a < s.numCarbons ∧ b < s.numCarbons := by
            rcases hadj with hm | hm <;> (have ⟨h1, h2⟩ := wellFormed_edges_lt hw0.1 _ hm; omega)
          have hadj' : areAdjacent (CarbonTree.attach s q).edges a b := by
            rcases hadj with hm | hm
            · exact Or.inl (List.mem_cons_of_mem _ hm)
            · exact Or.inr (List.mem_cons_of_mem _ hm)
          exact .step hadj' (by omega) (ihr hb)
      have h0s : 0 < s.numCarbons := numCarbons_pos s
      by_cases hzs : z < s.numCarbons
      · exact hlift 0 z h0s (ih hw0.1 z hzs)
      · have hzeq : z = s.numCarbons := by omega
        rw [hzeq]
        exact reachableWithout_trans (hlift 0 q h0s (ih hw0.1 q hw0.2))
          (.step (Or.inr (List.mem_cons_self ..)) (by omega) (.refl _))
  exact reachableWithout_trans (reachableWithout_symm (h0 t hwf x hx)) (h0 t hwf y hy)

theorem carbonTree_edge_partition {t : CarbonTree} (hwf : t.wellFormed = true)
    {a b : Nat} (he : (a, b) ∈ t.edges) :
    (∀ w, w < t.numCarbons →
      ReachableWithout t.edges a b a w ∨ ReachableWithout t.edges a b b w) ∧
    (∀ w, w < t.numCarbons →
      ¬(ReachableWithout t.edges a b a w ∧ ReachableWithout t.edges a b b w)) := by
  induction t with
  | base => simp [CarbonTree.edges] at he
  | attach sub p ih =>
    simp only [CarbonTree.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
    have ⟨hwfS, hp⟩ := hwf
    simp only [CarbonTree.edges, List.mem_cons, CarbonTree.numCarbons] at he ⊢
    rcases he with heq | hold
    · have ha_eq : a = sub.numCarbons := congrArg Prod.fst heq
      have hb_eq : b = p := congrArg Prod.snd heq
      rw [ha_eq, hb_eq]
      have hleaf : ∀ x y, x = sub.numCarbons →
          ReachableWithout ((sub.numCarbons, p) :: sub.edges) sub.numCarbons p x y →
          y = sub.numCarbons := by
        intro x y hx hr; induction hr with
        | refl _ => exact hx
        | @step u v _ hadj hne _ _ =>
          subst hx; rcases hadj with hm | hm
          · rcases List.mem_cons.mp hm with h0 | h1
            · exfalso; apply hne; left; exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩
            · have ⟨hu, _⟩ := wellFormed_edges_lt hwfS _ h1; omega
          · rcases List.mem_cons.mp hm with h0 | h1
            · have := congrArg Prod.snd h0; omega
            · have ⟨_, hv⟩ := wellFormed_edges_lt hwfS _ h1; omega
      have hsub_stay : ∀ x y, x < sub.numCarbons →
          ReachableWithout ((sub.numCarbons, p) :: sub.edges) sub.numCarbons p x y →
          y < sub.numCarbons := by
        intro x y hx hr; induction hr with
        | refl _ => exact hx
        | @step u v _ hadj hne _ ihr =>
          apply ihr; rcases hadj with hm | hm
          · rcases List.mem_cons.mp hm with h0 | h1
            · have := congrArg Prod.fst h0; omega
            · have ⟨hv, hu⟩ := wellFormed_edges_lt hwfS _ h1; omega
          · rcases List.mem_cons.mp hm with h0 | h1
            · exfalso; apply hne; right; exact ⟨congrArg Prod.snd h0, congrArg Prod.fst h0⟩
            · have ⟨hv, hu⟩ := wellFormed_edges_lt hwfS _ h1; exact hu
      constructor
      · intro w hw
        by_cases hwn : w = sub.numCarbons
        · left; subst hwn; exact .refl _
        · right
          have hr := carbonTree_all_connected hwfS hp (by omega : w < sub.numCarbons)
          have hlift : ∀ u v, ReachableWithout sub.edges sub.numCarbons sub.numCarbons u v →
              ReachableWithout ((sub.numCarbons, p) :: sub.edges) sub.numCarbons p u v := by
            intro u v h0; induction h0 with
            | refl _ => exact .refl _
            | @step c d _ hadj _ _ ihr =>
              have ⟨hc, hd⟩ : c < sub.numCarbons ∧ d < sub.numCarbons := by
                rcases hadj with hm | hm <;> (have ⟨h1, h2⟩ := wellFormed_edges_lt hwfS _ hm; omega)
              have hadj' : areAdjacent ((sub.numCarbons, p) :: sub.edges) c d := by
                rcases hadj with hm | hm
                · exact Or.inl (List.mem_cons_of_mem _ hm)
                · exact Or.inr (List.mem_cons_of_mem _ hm)
              exact .step hadj' (by omega) ihr
          exact hlift p w hr
      · intro w _ ⟨hl, hr⟩
        have h1 := hleaf _ w rfl hl
        have h2 := hsub_stay p w hp hr
        omega
    · have ⟨ha, hb⟩ := wellFormed_edges_lt hwfS _ hold
      have ⟨hcov, hdisj⟩ := ih hwfS hold
      let proj : Nat → Nat := fun v => if v < sub.numCarbons then v else p
      have hplt : ∀ x, x < sub.numCarbons → proj x = x := fun x hx => ite_eq_left hx
      have hpge : ∀ x, sub.numCarbons ≤ x → proj x = p := fun x hx => ite_eq_right (by omega)
      have hproj : ∀ x y, ReachableWithout ((sub.numCarbons, p) :: sub.edges) a b x y →
          ReachableWithout sub.edges a b (proj x) (proj y) := by
        intro x y hr; induction hr with
        | refl _ => exact .refl _
        | @step u v _ hadj hne _ ihr =>
          rcases hadj with hm | hm
          · rcases List.mem_cons.mp hm with h0 | h1
            · have hf := congrArg Prod.fst h0; have hsnd := congrArg Prod.snd h0; dsimp only at hf hsnd
              have hpu := hpge u (by omega)
              have hpv : proj v = p := by rw [hsnd]; exact hplt p hp
              rw [hpu, ← hpv]; exact ihr
            · have ⟨hu, hv⟩ := wf_edges_bounds hwfS _ h1
              change u < sub.numCarbons at hu; change v < sub.numCarbons at hv
              rw [hplt u hu]; rw [hplt v hv] at ihr; exact .step (Or.inl h1) hne ihr
          · rcases List.mem_cons.mp hm with h0 | h1
            · have hf := congrArg Prod.fst h0; have hsnd := congrArg Prod.snd h0; dsimp only at hf hsnd
              have hpu : proj u = p := by rw [hsnd]; exact hplt p hp
              have hpv := hpge v (by omega)
              rw [hpu, ← hpv]; exact ihr
            · have ⟨hv, hu⟩ := wf_edges_bounds hwfS _ h1
              change u < sub.numCarbons at hu; change v < sub.numCarbons at hv
              rw [hplt u hu]; rw [hplt v hv] at ihr; exact .step (Or.inr h1) hne ihr
      have hlift : ∀ x y, ReachableWithout sub.edges a b x y →
          ReachableWithout ((sub.numCarbons, p) :: sub.edges) a b x y := by
        intro x y hr; induction hr with
        | refl _ => exact .refl _
        | @step u' v' z' hadj hne _ ihr =>
          have hadj' : areAdjacent ((sub.numCarbons, p) :: sub.edges) u' v' := by
            rcases hadj with hm | hm
            · exact Or.inl (List.mem_cons_of_mem _ hm)
            · exact Or.inr (List.mem_cons_of_mem _ hm)
          exact .step hadj' hne ihr
      have hp_to_n0 : ReachableWithout ((sub.numCarbons, p) :: sub.edges) a b p sub.numCarbons :=
        .step (Or.inr (List.mem_cons_self ..)) (by omega) (.refl _)
      constructor
      · intro w hw
        by_cases hwn : w < sub.numCarbons
        · rcases hcov w hwn with h | h
          · exact Or.inl (hlift a w h)
          · exact Or.inr (hlift b w h)
        · have hweq : w = sub.numCarbons := by omega
          subst hweq
          rcases hcov p hp with h | h
          · exact Or.inl (reachableWithout_trans (hlift a p h) hp_to_n0)
          · exact Or.inr (reachableWithout_trans (hlift b p h) hp_to_n0)
      · intro w _ ⟨h1, h2⟩
        have ⟨ha', hb'⟩ := wf_edges_bounds hwfS _ hold
        change a < sub.numCarbons at ha'; change b < sub.numCarbons at hb'
        have hp1 := hproj a w h1; rw [hplt a ha'] at hp1
        have hp2 := hproj b w h2; rw [hplt b hb'] at hp2
        by_cases hwn : w < sub.numCarbons
        · rw [hplt w hwn] at hp1 hp2; exact hdisj w hwn ⟨hp1, hp2⟩
        · rw [hpge w (by omega)] at hp1 hp2; exact hdisj p hp ⟨hp1, hp2⟩

theorem compSize_sum_eq_numCarbons {t : CarbonTree} (hwf : t.wellFormed = true)
    {a b : Nat} (he : (a, b) ∈ t.edges) :
    compSize t a b + compSize t b a = t.numCarbons := by
  have ⟨h1, h2⟩ := wellFormed_edges_lt hwf _ he
  have ha : a < t.numCarbons := by omega
  have hb : b < t.numCarbons := by omega
  have ⟨hcov, hdisj⟩ := carbonTree_edge_partition hwf he
  have hsp1 := bfsVis_spec (a := a) (b := b) ha (wf_edges_bounds hwf)
  have hsp2 := bfsVis_spec (a := b) (b := a) hb (wf_edges_bounds hwf)
  unfold compSize
  have hnd_u : (bfsVis t.edges a b t.numCarbons [a] ++ bfsVis t.edges b a t.numCarbons [b]).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hsp1.1, hsp2.1, fun x hx y hy hxy => ?_⟩
    subst hxy
    exact hdisj x (hsp1.2.1 x hx) ⟨(hsp1.2.2 x).mp hx, reachableWithout_swap ((hsp2.2.2 x).mp hy)⟩
  have hlen := bfsVis_len_eq_of_iff hnd_u List.nodup_range (fun w => by
    simp only [List.mem_append, List.mem_range]
    constructor
    · rintro (h | h)
      · exact hsp1.2.1 w h
      · exact hsp2.2.1 w h
    · intro hw
      rcases hcov w hw with h | h
      · left; exact (hsp1.2.2 w).mpr h
      · right; exact (hsp2.2.2 w).mpr (reachableWithout_swap h))
  rw [List.length_append, List.length_range] at hlen
  exact hlen

theorem wbuildCut_block_check {L r : Nat} {t : CarbonTree} {cuts : List (Nat × Nat)}
    (h : WBuildCut L r t cuts) :
    (divCutEdges t L).length = r - 1 ∧
    ∀ v, v < t.numCarbons →
      degInEdges (nonCutEdges t L) v ≤ 2 ∧
      subSize t.numCarbons (nonCutEdges t L) v = L := by
  have hL : 4 ≤ L := wbuild_all_ge (wbuildCut_imp_wbuild h) L
    (List.mem_replicate.mpr ⟨by have := wbuildCut_pos h; omega, rfl⟩)
  have hwf := wbuild_wellFormed (wbuildCut_imp_wbuild h)
  have hnc : t.numCarbons = r * L := by
    rw [wbuild_numCarbons (wbuildCut_imp_wbuild h)]
    have hrep_sum : ∀ k, (List.replicate k L).sum = k * L := by
      intro k; induction k with
      | zero => simp
      | succ k ihk => simp only [List.replicate_succ, List.sum_cons, ihk, Nat.add_mul, Nat.one_mul]; omega
    exact hrep_sum r
  have hiff := theorem_T2_equal_length_cut_edges_unique h
  have hdiv_len : (divCutEdges t L).length = r - 1 := by
    have hnd_d : (divCutEdges t L).Nodup := (wbuildCut_edges_nodup hwf).filter _
    have hnd_c : cuts.Nodup := wbuildCut_cuts_nodup h
    have hlen_eq : (divCutEdges t L).length = cuts.length := by
      have hcard : ∀ (a b : List (Nat × Nat)), a.Nodup → (∀ x ∈ a, x ∈ b) → a.length ≤ b.length := by
        intro a; induction a with
        | nil => intro _ _ _; simp
        | cons x rs ih =>
          intro b hnda hsub
          have ⟨hnx, hrs⟩ := List.nodup_cons.mp hnda
          have hxb := hsub x (List.mem_cons_self ..)
          have hle := ih (b.erase x) hrs (fun y hy =>
            (List.mem_erase_of_ne (fun heq => hnx (by rw [← heq]; exact hy))).mpr (hsub y (List.mem_cons_of_mem x hy)))
          have := List.length_erase_of_mem hxb; have := List.length_pos_of_mem hxb; simp; omega
      exact Nat.le_antisymm
        (hcard _ _ hnd_d (fun e he => by
          simp only [divCutEdges, List.mem_filter, beq_iff_eq] at he
          exact (hiff e he.1).mp he.2))
        (hcard _ _ hnd_c (fun e he => by
          simp only [divCutEdges, List.mem_filter, beq_iff_eq]
          exact ⟨wbuildCut_cuts_mem_edges h e he, (hiff e (wbuildCut_cuts_mem_edges h e he)).mpr he⟩))
    rw [hlen_eq, wbuildCut_length h]
  have hchar : ∀ (a : Nat) {t0 : CarbonTree} {c0 : List (Nat × Nat)},
      WBuildCut L a t0 c0 →
      ∃ m : Nat → Bool,
        ∀ e, (e ∈ t0.edges ∧ e ∉ c0) ↔
          ∃ k, k < a ∧
            (e = (k * L + 1, k * L) ∨
             e = (k * L + 2, if m k then k * L else k * L + 1) ∨
             (k * L + 2 < e.1 ∧ e.1 < k * L + L ∧ e.2 + 1 = e.1)) := by
    intro a t0 c0 hw0; induction hw0 with
    | init hL' =>
      refine ⟨fun _ => false, fun e => ?_⟩
      simp only [List.not_mem_nil, not_false_eq_true, and_true]
      rw [linearChain_edges_iff L (by omega)]
      constructor
      · intro ⟨h1, h2, h3⟩; refine ⟨0, by omega, ?_⟩
        simp only [Nat.zero_mul, Nat.zero_add, Bool.false_eq_true, ↓reduceIte]
        by_cases he1 : e.1 = 1; · left; ext <;> dsimp only <;> omega
        by_cases he2 : e.1 = 2; · right; left; ext <;> dsimp only <;> omega
        right; right; omega
      · intro ⟨k, hk, he⟩; have : k = 0 := by omega
        subst this; simp only [Nat.zero_mul, Nat.zero_add, Bool.false_eq_true, ↓reduceIte] at he
        rcases he with rfl | rfl | ⟨h1, h2, h3⟩ <;> omega
    | @snoc r0 t0 c0 site is12 hw_prev _ _ ih =>
      obtain ⟨m, hm⟩ := ih
      have hnc0 : t0.numCarbons = r0 * L := by
        rw [wbuild_numCarbons (wbuildCut_imp_wbuild hw_prev)]; simp
      have hwf0 := wbuild_wellFormed (wbuildCut_imp_wbuild hw_prev)
      refine ⟨fun k => if k = r0 then is12 else m k, fun e => ?_⟩
      rw [attachMonomerAt_edges_iff t0 site L is12 (by omega)]
      constructor
      · intro ⟨he, hncut⟩
        simp only [List.mem_cons, not_or] at hncut
        rcases he with hold | heq | h1 | h2 | h3
        · obtain ⟨k, hk, hblk⟩ := (hm e).mp ⟨hold, hncut.2⟩
          exact ⟨k, by omega, by simpa [show k ≠ r0 by omega] using hblk⟩
        · exact absurd heq hncut.1
        · exact ⟨r0, by omega, Or.inl (by rwa [hnc0] at h1)⟩
        · exact ⟨r0, by omega, Or.inr (Or.inl (by simp [hnc0] at h2 ⊢; exact h2))⟩
        · exact ⟨r0, by omega, Or.inr (Or.inr (by rwa [hnc0] at h3))⟩
      · intro ⟨k, hk, hblk⟩
        by_cases hkr : k = r0
        · subst hkr; simp only [↓reduceIte, ← hnc0] at hblk
          refine ⟨?_, fun hc => ?_⟩
          · rcases hblk with h1 | h2 | h3
            · exact Or.inr (Or.inr (Or.inl h1))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))
          · rcases List.mem_cons.mp hc with heq | hmem
            · rcases hblk with h1 | h2 | h3
              · rw [h1] at heq; have := congrArg Prod.fst heq; dsimp only at this; omega
              · rw [h2] at heq; have := congrArg Prod.fst heq; dsimp only at this; omega
              · have := congrArg Prod.fst heq; dsimp only at this; omega
            · have ⟨_, h2⟩ := wellFormed_edges_lt hwf0 _ (wbuildCut_cuts_mem_edges hw_prev _ hmem)
              rcases hblk with h1 | h2' | h3
              · rw [h1] at h2; dsimp only at h2; omega
              · rw [h2'] at h2; dsimp only at h2; omega
              · omega
        · simp only [hkr, ↓reduceIte] at hblk
          have ⟨hold, hnc0_m⟩ := (hm e).mpr ⟨k, by omega, hblk⟩
          refine ⟨Or.inl hold, fun hc => ?_⟩
          rcases List.mem_cons.mp hc with heq | hmem
          · have ⟨_, ha⟩ := wellFormed_edges_lt hwf0 _ hold; rw [heq] at ha; dsimp only at ha; omega
          · exact hnc0_m hmem
  obtain ⟨m, hm⟩ := hchar r h
  have hsub_mem : ∀ e, e ∈ nonCutEdges t L ↔
      ∃ k, k < r ∧
        (e = (k * L + 1, k * L) ∨
         e = (k * L + 2, if m k then k * L else k * L + 1) ∨
         (k * L + 2 < e.1 ∧ e.1 < k * L + L ∧ e.2 + 1 = e.1)) := by
    intro e
    simp only [nonCutEdges, List.mem_filter, Bool.not_eq_true', beq_eq_false_iff_ne]
    exact ⟨fun ⟨he, hne⟩ => (hm e).mp ⟨he, fun hc => hne ((hiff e he).mpr hc)⟩,
           fun hblk => let ⟨he, hnc'⟩ := (hm e).mpr hblk
                       ⟨he, fun hz => hnc' ((hiff e he).mp hz)⟩⟩
  refine ⟨hdiv_len, fun v hv => ?_⟩
  let b := v / L
  let base := b * L
  have hb_lt : b < r := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have hbv : base ≤ v ∧ v < base + L := by
    have hdm := Nat.div_add_mod v L
    have hmod := Nat.mod_lt v (by omega : 0 < L)
    have h1 : base = L * b := Nat.mul_comm _ _
    have h2 : v = base + v % L := by rw [h1]; exact hdm.symm
    exact ⟨by omega, by omega⟩
  have hbase_le : base + L ≤ t.numCarbons := by
    rw [hnc, ← show (b + 1) * L = base + L by dsimp only [base]; rw [Nat.add_mul, Nat.one_mul]]
    exact Nat.mul_le_mul_right L (by omega : b + 1 ≤ r)
  constructor
  · have hdeg_fold : degInEdges (nonCutEdges t L) v =
        ((nonCutEdges t L).filter (fun e => e.1 == v || e.2 == v)).length := by
      unfold degInEdges
      have haux : ∀ (acc : Nat) (es : List (Nat × Nat)),
          es.foldl (fun a e => if e.1 == v || e.2 == v then a + 1 else a) acc =
          acc + (es.filter (fun e => e.1 == v || e.2 == v)).length := by
        intro acc es; induction es generalizing acc with
        | nil => simp
        | cons e rs ih =>
          simp only [List.foldl_cons, List.filter_cons, ih]
          cases e.1 == v || e.2 == v <;> simp <;> omega
      simpa using haux 0 (nonCutEdges t L)
    rw [hdeg_fold]
    let n1 : Nat × Nat :=
      if v = base then (base + 1, base)
      else if v = base + 1 then (base + 1, base)
      else if v = base + 2 then (base + 2, if m b then base else base + 1)
      else (v, v - 1)
    let n2 : Nat × Nat :=
      if v = base then (base + 2, base)
      else if v = base + 1 then (base + 2, base + 1)
      else (v + 1, v)
    have hsub : ∀ e ∈ (nonCutEdges t L).filter (fun e => e.1 == v || e.2 == v), e ∈ [n1, n2] := by
      intro e he
      simp only [List.mem_filter, Bool.or_eq_true, beq_iff_eq] at he
      obtain ⟨k, _, hblk⟩ := (hsub_mem e).mp he.1
      have hk_step : (k + 1) * L = k * L + L := by rw [Nat.add_mul, Nat.one_mul]
      have hkb : k = b := by
        have hbv_div : v / L = b := rfl
        have hdiv_eq : ∀ u, k * L ≤ u → u < k * L + L → u / L = k := fun u h1 h2 =>
          Nat.div_eq_of_lt_le h1 (by omega : u < (k + 1) * L)
        rcases hblk with heq | heq | ⟨h1, h2, h3⟩
        · rcases he.2 with h | h <;> rw [heq] at h <;> dsimp only at h
          · have := hdiv_eq v (by omega) (by omega); omega
          · have := hdiv_eq v (by omega) (by omega); omega
        · rcases he.2 with h | h <;> rw [heq] at h <;> dsimp only at h
          · have := hdiv_eq v (by omega) (by omega); omega
          · cases hmk : m k <;> simp only [hmk, ↓reduceIte, Bool.false_eq_true] at h <;>
            (have := hdiv_eq v (by omega) (by omega); omega)
        · rcases he.2 with h | h
          · rw [h] at h1 h2; have := hdiv_eq v (by omega) (by omega); omega
          · rw [h] at h3; have := hdiv_eq v (by omega) (by omega); omega
      subst hkb
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hblk with heq | heq | ⟨h1, h2, h3⟩
      · rcases he.2 with h | h <;> rw [heq] at h ⊢ <;> dsimp only at h
        · left; dsimp only [n1, base]
          rw [ite_eq_right (by omega : v ≠ b * L), ite_eq_left h.symm]
        · left; dsimp only [n1, base]; rw [ite_eq_left h.symm]
      · rcases he.2 with h | h <;> rw [heq] at h ⊢ <;> dsimp only at h
        · left; dsimp only [n1, base]
          rw [ite_eq_right (by omega : v ≠ b * L), ite_eq_right (by omega : v ≠ b * L + 1), ite_eq_left h.symm]
        · cases hmb : m b <;> simp only [hmb, Bool.false_eq_true, ↓reduceIte] at h
          · right; dsimp only [n2, base]; rw [ite_eq_right (by omega : v ≠ b * L), ite_eq_left h.symm]; simp only [Bool.false_eq_true, ↓reduceIte]
          · right; dsimp only [n2, base]; rw [ite_eq_left h.symm]; simp only [↓reduceIte]
      · rcases he.2 with h | h
        · left; dsimp only [n1]
          simp [show v ≠ base by omega, show v ≠ base + 1 by omega, show v ≠ base + 2 by omega]
          ext <;> dsimp only <;> omega
        · right; dsimp only [n2]
          simp [show v ≠ base by omega, show v ≠ base + 1 by omega]
          ext <;> dsimp only <;> omega
    have hnd : ((nonCutEdges t L).filter (fun e => e.1 == v || e.2 == v)).Nodup :=
      ((wbuildCut_edges_nodup hwf).filter _).filter _
    have hcard : ∀ (a c : List (Nat × Nat)), a.Nodup → (∀ x ∈ a, x ∈ c) → a.length ≤ c.length := by
      intro a; induction a with
      | nil => intro _ _ _; simp
      | cons x rs ih =>
        intro c hnda hsub'
        have ⟨hnx, hrs⟩ := List.nodup_cons.mp hnda
        have hxc := hsub' x (List.mem_cons_self ..)
        have hle := ih (c.erase x) hrs (fun y hy =>
          (List.mem_erase_of_ne (fun heq => hnx (by rw [← heq]; exact hy))).mpr (hsub' y (List.mem_cons_of_mem x hy)))
        have hler := List.length_erase_of_mem hxc; have hpos := List.length_pos_of_mem hxc
        simp only [List.length_cons]; omega
    exact hcard _ [n1, n2] hnd hsub
  · unfold subSize
    have hlt_nc : ∀ e ∈ nonCutEdges t L, e.1 < t.numCarbons ∧ e.2 < t.numCarbons :=
      fun e he => wf_edges_bounds hwf e (List.mem_filter.mp he).1
    have hlen := bfsVis_len_eq_interval (es := nonCutEdges t L) (n := t.numCarbons)
      (a := t.numCarbons) (b := t.numCarbons) (start := v) (lo := base) (hi := base + L)
      hv hlt_nc (by omega) hbase_le (fun w _ => by
        constructor
        · intro hr
          have hstay : ∀ x y, base ≤ x ∧ x < base + L →
              ReachableWithout (nonCutEdges t L) t.numCarbons t.numCarbons x y →
              base ≤ y ∧ y < base + L := by
            intro x y hx h0; induction h0 with
            | refl _ => exact hx
            | @step u w' _ hadj _ _ ih =>
              apply ih
              rcases hadj with hmem | hmem <;> obtain ⟨k, _, hblk⟩ := (hsub_mem _).mp hmem
              · have hk_step : (k + 1) * L = k * L + L := by rw [Nat.add_mul, Nat.one_mul]
                have hbase_step : (b + 1) * L = base + L := by dsimp only [base]; rw [Nat.add_mul, Nat.one_mul]
                have hdiv_u : u / L = b := Nat.div_eq_of_lt_le hx.1 (by omega : u < (b + 1) * L)
                rcases hblk with heq | heq | ⟨h1, h2, h3⟩
                · have hu := congrArg Prod.fst heq; have hw' := congrArg Prod.snd heq; dsimp only at hu hw'
                  have hk_eq : u / L = k := Nat.div_eq_of_lt_le (by omega : k * L ≤ u) (by omega : u < (k + 1) * L)
                  have : k = b := hk_eq.symm.trans hdiv_u; subst this; dsimp only [base]; omega
                · have hu := congrArg Prod.fst heq; have hw' := congrArg Prod.snd heq; dsimp only at hu hw'
                  have hk_eq : u / L = k := Nat.div_eq_of_lt_le (by omega : k * L ≤ u) (by omega : u < (k + 1) * L)
                  have : k = b := hk_eq.symm.trans hdiv_u; subst this; dsimp only [base]
                  cases hmk : m b <;> simp only [hmk, Bool.false_eq_true, ↓reduceIte] at hw' <;> omega
                · have hk_eq : u / L = k := Nat.div_eq_of_lt_le (by omega : k * L ≤ u) (by omega : u < (k + 1) * L)
                  have : k = b := hk_eq.symm.trans hdiv_u; subst this; dsimp only [base]; omega
              · have hk_step : (k + 1) * L = k * L + L := by rw [Nat.add_mul, Nat.one_mul]
                have hbase_step : (b + 1) * L = base + L := by dsimp only [base]; rw [Nat.add_mul, Nat.one_mul]
                have hdiv_u : u / L = b := Nat.div_eq_of_lt_le hx.1 (by omega : u < (b + 1) * L)
                rcases hblk with heq | heq | ⟨h1, h2, h3⟩
                · have hw' := congrArg Prod.fst heq; have hu := congrArg Prod.snd heq; dsimp only at hu hw'
                  have hk_eq : u / L = k := Nat.div_eq_of_lt_le (by omega : k * L ≤ u) (by omega : u < (k + 1) * L)
                  have : k = b := hk_eq.symm.trans hdiv_u; subst this; dsimp only [base]; omega
                · have hw' := congrArg Prod.fst heq; have hu := congrArg Prod.snd heq; dsimp only at hu hw'
                  cases hmk : m k <;> simp only [hmk, Bool.false_eq_true, ↓reduceIte] at hu <;>
                  (have hk_eq : u / L = k := Nat.div_eq_of_lt_le (by omega : k * L ≤ u) (by omega : u < (k + 1) * L)
                   have : k = b := hk_eq.symm.trans hdiv_u; subst this; dsimp only [base]; omega)
                · have hk_eq : u / L = k := Nat.div_eq_of_lt_le (by omega : k * L ≤ u) (by omega : u < (k + 1) * L)
                  have : k = b := hk_eq.symm.trans hdiv_u; subst this; dsimp only [base]; omega
          exact hstay v w hbv hr
        · intro ⟨hw1, hw2⟩
          let posToV : Nat → Nat := fun i =>
            if m b then (if i = 0 then base + 1 else if i = 1 then base else base + i) else base + i
          let vToPos : Nat → Nat := fun u =>
            if m b then (if u = base + 1 then 0 else if u = base then 1 else u - base) else u - base
          have hinv : ∀ u, base ≤ u → u < base + L → posToV (vToPos u) = u := by
            intro u h1 h2; cases hmb : m b <;> simp only [posToV, vToPos, hmb, Bool.false_eq_true, ↓reduceIte]
            · omega
            · by_cases c1 : u = base + 1; · simp [c1]
              by_cases c0 : u = base; · simp [c0]
              simp [c1, c0, show u - base ≠ 0 by omega, show u - base ≠ 1 by omega]; omega
          have hplt : ∀ u, base ≤ u → u < base + L → vToPos u < L := by
            intro u h1 h2; cases hmb : m b <;> simp only [vToPos, hmb, Bool.false_eq_true, ↓reduceIte]
            · omega
            · by_cases c1 : u = base + 1; · simp [c1]; omega
              by_cases c0 : u = base; · simp [c0]; omega
              simp [c1, c0]; omega
          have hpadj : ∀ i, i + 1 < L →
              areAdjacent (nonCutEdges t L) (posToV i) (posToV (i + 1)) := by
            intro i hi; cases hmb : m b <;> simp only [posToV, hmb, Bool.false_eq_true, ↓reduceIte]
            · by_cases c0 : i = 0; · subst c0; exact Or.inr ((hsub_mem _).mpr ⟨b, hb_lt, Or.inl rfl⟩)
              by_cases c1 : i = 1; · subst c1; exact Or.inr ((hsub_mem _).mpr ⟨b, hb_lt, Or.inr (Or.inl (by simp only [hmb, Bool.false_eq_true, ↓reduceIte]; rfl))⟩)
              exact Or.inr ((hsub_mem _).mpr ⟨b, hb_lt, Or.inr (Or.inr ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩)⟩)
            · by_cases c0 : i = 0; · subst c0; exact Or.inl ((hsub_mem _).mpr ⟨b, hb_lt, Or.inl rfl⟩)
              by_cases c1 : i = 1; · subst c1; exact Or.inr ((hsub_mem _).mpr ⟨b, hb_lt, Or.inr (Or.inl (by simp only [hmb, ↓reduceIte]; rfl))⟩)
              simp only [c0, c1, show i + 1 ≠ 1 by omega, show i + 1 ≠ 0 by omega, ↓reduceIte]
              exact Or.inr ((hsub_mem _).mpr ⟨b, hb_lt, Or.inr (Or.inr ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩)⟩)
          have hpb : ∀ i, i < L → posToV i < t.numCarbons := by
            intro i hi; cases hmb : m b <;> simp only [posToV, hmb, Bool.false_eq_true, ↓reduceIte]
            · omega
            · by_cases c0 : i = 0; · simp [c0]; omega
              by_cases c1 : i = 1; · simp [c1]; omega
              simp [c0, c1]; omega
          have hup : ∀ p d, p + d < L →
              ReachableWithout (nonCutEdges t L) t.numCarbons t.numCarbons (posToV p) (posToV (p + d)) := by
            intro p d; induction d with
            | zero => intro _; exact .refl _
            | succ d ihd =>
              intro hd
              exact reachableWithout_trans (ihd (by omega))
                (.step (hpadj (p + d) (by omega)) (by have := hpb (p + d) (by omega); omega) (.refl _))
          have hdn : ∀ p d, d ≤ p → p < L →
              ReachableWithout (nonCutEdges t L) t.numCarbons t.numCarbons (posToV p) (posToV (p - d)) := by
            intro p d; induction d with
            | zero => intro _ _; exact .refl _
            | succ d ihd =>
              intro hle hlt'
              exact reachableWithout_trans (ihd (by omega) hlt')
                (.step (by
                  have hstep := (hpadj (p - (d + 1)) (by omega)).symm
                  have heq_idx : p - (d + 1) + 1 = p - d := by omega
                  rw [heq_idx] at hstep; exact hstep)
                  (by have := hpb (p - d) (by omega); omega) (.refl _))
          have hpv := hplt v hbv.1 hbv.2
          have hpw := hplt w hw1 hw2
          have hrp : ReachableWithout (nonCutEdges t L) t.numCarbons t.numCarbons
              (posToV (vToPos v)) (posToV (vToPos w)) := by
            by_cases hle : vToPos v ≤ vToPos w
            · simpa [show vToPos v + (vToPos w - vToPos v) = vToPos w by omega] using
                hup (vToPos v) (vToPos w - vToPos v) (by omega)
            · simpa [show vToPos v - (vToPos v - vToPos w) = vToPos w by omega] using
                hdn (vToPos v) (vToPos v - vToPos w) (by omega) hpv
          rwa [hinv v hbv.1 hbv.2, hinv w hw1 hw2] at hrp)
    omega

theorem equalLenWDecomp_imp_check_true {r L : Nat} {G : CarbonTree}
    (hr : 1 ≤ r) (hL : 4 ≤ L) (hwfG : G.wellFormed = true)
    (hdec : EqualLenWDecomp r L G) :
    checkT2EqualLenW r L G = true := by
  obtain ⟨t, cuts, hwc, ⟨iso⟩⟩ := hdec
  have hw := wbuildCut_imp_wbuild hwc
  have hwfT := wbuild_wellFormed hw
  have hncT : t.numCarbons = r * L := by rw [wbuild_numCarbons hw]; simp
  have hncG : G.numCarbons = r * L := by rw [← iso.n_eq, hncT]
  have hinv_iso : TreeIso G.numCarbons G.edges t.numCarbons t.edges :=
    { n_eq := iso.n_eq.symm
      fwd := iso.inv, inv := iso.fwd
      fwd_lt := iso.inv_lt, inv_lt := iso.fwd_lt
      left_inv := iso.right_inv, right_inv := iso.left_inv
      preserves_adj := fun x y hx hy => by
        have h := iso.preserves_adj (iso.inv x) (iso.inv y) (iso.inv_lt x hx) (iso.inv_lt y hy)
        rw [iso.right_inv x hx, iso.right_inv y hy] at h; exact h.symm }
  have hmod_sym : ∀ (G0 : CarbonTree) (a b : Nat), G0.wellFormed = true →
      G0.numCarbons = r * L → (a, b) ∈ G0.edges →
      (compSize G0 a b % L = 0 ↔ compSize G0 b a % L = 0) := by
    intro G0 a b hwf0 hnc0 he0
    have hsum := compSize_sum_eq_numCarbons hwf0 he0
    rw [hnc0] at hsum
    constructor <;> intro h0
    · obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
      rw [Nat.mul_comm L k] at hk
      have hkr : k ≤ r := by
        have hkl : k * L ≤ r * L := by omega
        exact Nat.le_of_mul_le_mul_right hkl (by omega : 0 < L)
      rw [show compSize G0 b a = (r - k) * L by rw [Nat.sub_mul]; omega]; exact Nat.mul_mod_left _ _
    · obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
      rw [Nat.mul_comm L k] at hk
      have hkr : k ≤ r := by
        have hkl : k * L ≤ r * L := by omega
        exact Nat.le_of_mul_le_mul_right hkl (by omega : 0 < L)
      rw [show compSize G0 a b = (r - k) * L by rw [Nat.sub_mul]; omega]; exact Nat.mul_mod_left _ _
  have hdiv_adj : ∀ u v, u < t.numCarbons → v < t.numCarbons →
      (areAdjacent (divCutEdges t L) u v ↔ areAdjacent (divCutEdges G L) (iso.fwd u) (iso.fwd v)) := by
    intro u v hu hv
    have hm : ∀ (G0 : CarbonTree) (a b : Nat), G0.wellFormed = true → G0.numCarbons = r * L →
        (areAdjacent (divCutEdges G0 L) a b ↔ areAdjacent G0.edges a b ∧ compSize G0 a b % L = 0) := by
      intro G0 a b hwf0 hnc0
      simp only [areAdjacent, divCutEdges, List.mem_filter, beq_iff_eq]
      exact ⟨fun h => h.elim (fun ⟨h1, h2⟩ => ⟨Or.inl h1, h2⟩)
                            (fun ⟨h1, h2⟩ => ⟨Or.inr h1, (hmod_sym G0 b a hwf0 hnc0 h1).mp h2⟩),
             fun ⟨h, hz⟩ => h.elim (fun h1 => Or.inl ⟨h1, hz⟩)
                                   (fun h1 => Or.inr ⟨h1, (hmod_sym G0 b a hwf0 hnc0 h1).mpr hz⟩)⟩
    rw [hm t u v hwfT hncT, hm G (iso.fwd u) (iso.fwd v) hwfG hncG,
        iso.preserves_adj u v hu hv, iso_preserves_compSize hwfT hwfG iso hu hv]
  have hnc_adj : ∀ u v, u < t.numCarbons → v < t.numCarbons →
      (areAdjacent (nonCutEdges t L) u v ↔ areAdjacent (nonCutEdges G L) (iso.fwd u) (iso.fwd v)) := by
    intro u v hu hv
    have hm : ∀ (G0 : CarbonTree) (a b : Nat), G0.wellFormed = true → G0.numCarbons = r * L →
        (areAdjacent (nonCutEdges G0 L) a b ↔ areAdjacent G0.edges a b ∧ compSize G0 a b % L ≠ 0) := by
      intro G0 a b hwf0 hnc0
      simp only [areAdjacent, nonCutEdges, List.mem_filter, Bool.not_eq_true', beq_eq_false_iff_ne]
      exact ⟨fun h => h.elim (fun ⟨h1, h2⟩ => ⟨Or.inl h1, h2⟩)
                            (fun ⟨h1, h2⟩ => ⟨Or.inr h1, fun hz => h2 ((hmod_sym G0 b a hwf0 hnc0 h1).mpr hz)⟩),
             fun ⟨h, hn⟩ => h.elim (fun h1 => Or.inl ⟨h1, hn⟩)
                                   (fun h1 => Or.inr ⟨h1, fun hz => hn ((hmod_sym G0 b a hwf0 hnc0 h1).mp hz)⟩)⟩
    rw [hm t u v hwfT hncT, hm G (iso.fwd u) (iso.fwd v) hwfG hncG,
        iso.preserves_adj u v hu hv, iso_preserves_compSize hwfT hwfG iso hu hv]
  have hdeg_eq_count : ∀ (G0 : CarbonTree) (pred : Nat × Nat → Bool) (v : Nat),
      G0.wellFormed = true → v < G0.numCarbons →
      degInEdges (G0.edges.filter pred) v =
      countVerts (fun w => adjBool (G0.edges.filter pred) v w) G0.numCarbons := by
    intro G0 pred v hwf0 _
    have htree_p : ∀ (T0 : CarbonTree), T0.wellFormed = true →
        T0.edges.Nodup ∧ (∀ e ∈ T0.edges, e.1 < T0.numCarbons ∧ e.2 < T0.numCarbons ∧ e.1 ≠ e.2) ∧
        (∀ a b, (a, b) ∈ T0.edges → (b, a) ∉ T0.edges) := by
      intro T0; induction T0 with
      | base => intro _; exact ⟨List.nodup_nil, fun _ h => by simp [CarbonTree.edges] at h, fun _ _ h => by simp [CarbonTree.edges] at h⟩
      | attach s p ih =>
        intro hw0; simp only [CarbonTree.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hw0
        have ⟨hnd, hlt, hanti⟩ := ih hw0.1
        refine ⟨List.nodup_cons.mpr ⟨fun hm => by have := (hlt _ hm).1; omega, hnd⟩, ?_, ?_⟩
        · intro e he; rcases List.mem_cons.mp he with rfl | hm
          · exact ⟨by simp [CarbonTree.numCarbons], by simp [CarbonTree.numCarbons]; omega, by omega⟩
          · have := hlt e hm; exact ⟨by simp [CarbonTree.numCarbons]; omega, by simp [CarbonTree.numCarbons]; omega, this.2.2⟩
        · intro a b h1 h2
          rcases List.mem_cons.mp h1 with h1' | h1' <;> rcases List.mem_cons.mp h2 with h2' | h2'
          · have h1 := congrArg Prod.fst h1'; have h2 := congrArg Prod.snd h2'; dsimp only at h1 h2; omega
          · have h1 := congrArg Prod.fst h1'; dsimp only at h1; have hlt2 := (hlt _ h2').2.1; dsimp only at hlt2; omega
          · have h1 := congrArg Prod.fst h2'; dsimp only at h1; have hlt1 := (hlt _ h1').2.1; dsimp only at hlt1; omega
          · exact hanti a b h1' h2'
    have ⟨hnd, hlt, hanti⟩ := htree_p G0 hwf0
    have hgen : ∀ (es : List (Nat × Nat)), es.Nodup →
        (∀ e ∈ es, e.1 < G0.numCarbons ∧ e.2 < G0.numCarbons ∧ e.1 ≠ e.2) →
        (∀ a b, (a, b) ∈ es → (b, a) ∉ es) →
        degInEdges es v = countVerts (fun w => adjBool es v w) G0.numCarbons := by
      intro es; induction es with
      | nil =>
        intro _ _ _; simp [degInEdges, adjBool]
        exact (countVerts_eq_zero_of_lt_eq_false (fun _ _ => rfl)).symm
      | cons e rs ih =>
        intro hnd' hlt' hanti'
        have ⟨hnot, hrs⟩ := List.nodup_cons.mp hnd'
        have he := hlt' e (List.mem_cons_self ..)
        have hstep : degInEdges (e :: rs) v =
            (if e.1 == v || e.2 == v then 1 else 0) + degInEdges rs v := by
          unfold degInEdges
          have haux : ∀ (acc : Nat) (xs : List (Nat × Nat)),
              xs.foldl (fun a x => if x.1 == v || x.2 == v then a + 1 else a) acc =
              acc + xs.foldl (fun a x => if x.1 == v || x.2 == v then a + 1 else a) 0 := by
            intro acc xs; induction xs generalizing acc with
            | nil => simp
            | cons x xs' ihx =>
              simp only [List.foldl_cons, Bool.or_eq_true, beq_iff_eq] at ihx ⊢
              by_cases hc : x.1 = v ∨ x.2 = v
              · simp only [hc, ↓reduceIte]; rw [ihx (acc + 1), ihx 1]; omega
              · simp only [hc, ↓reduceIte]; exact ihx acc
          simp only [List.foldl_cons]
          cases hcond : (e.1 == v || e.2 == v)
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          · simp only [↓reduceIte]; exact haux 1 rs
        rw [hstep, ih hrs (fun x hx => hlt' x (List.mem_cons_of_mem e hx))
            (fun a b ha hb => hanti' a b (List.mem_cons_of_mem e ha) (List.mem_cons_of_mem e hb))]
        have hcnt_step : ∀ m,
            countVerts (fun w => adjBool (e :: rs) v w) m =
            countVerts (fun w => adjBool rs v w) m +
            countVerts (fun w =>
              if (e.1 == v && e.2 == w) || (e.2 == v && e.1 == w) then !adjBool rs v w else false) m := by
          intro m; induction m with
          | zero => simp [countVerts, sumRange]
          | succ m ihm =>
            unfold countVerts at ihm ⊢; simp only [sumRange] at ihm ⊢
            have ha_c : adjBool (e :: rs) v m =
                (((e.1 == v && e.2 == m) || (e.2 == v && e.1 == m)) || adjBool rs v m) := by
              apply Bool.eq_iff_iff.mpr
              rw [adjBool_eq_true_iff]
              simp only [areAdjacent, List.mem_cons, Bool.or_eq_true, Bool.and_eq_true,
                         beq_iff_eq, adjBool_eq_true_iff]
              constructor
              · rintro ((h | h) | (h | h))
                · left; left; have hf := congrArg Prod.fst h; have hs := congrArg Prod.snd h; dsimp only at hf hs; exact ⟨hf.symm, hs.symm⟩
                · right; left; exact h
                · left; right; have hf := congrArg Prod.fst h; have hs := congrArg Prod.snd h; dsimp only at hf hs; exact ⟨hs.symm, hf.symm⟩
                · right; right; exact h
              · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | (h | h))
                · left; left; exact Prod.ext h1.symm h2.symm
                · right; left; exact Prod.ext h2.symm h1.symm
                · left; right; exact h
                · right; right; exact h
            have hite :
                (if (((e.1 == v && e.2 == m) || (e.2 == v && e.1 == m)) || adjBool rs v m) then 1 else 0) =
                (if adjBool rs v m then 1 else 0) +
                (if (if (e.1 == v && e.2 == m) || (e.2 == v && e.1 == m) then !adjBool rs v m else false) then 1 else 0) := by
              cases (e.1 == v && e.2 == m) || (e.2 == v && e.1 == m) <;> cases adjBool rs v m <;> rfl
            change countVerts (fun w => adjBool (e :: rs) v w) m + (if adjBool (e :: rs) v m then 1 else 0) =
              (countVerts (fun w => adjBool rs v w) m + (if adjBool rs v m then 1 else 0)) +
              (countVerts (fun w => if (e.1 == v && e.2 == w) || (e.2 == v && e.1 == w) then !adjBool rs v w else false) m +
               (if (if (e.1 == v && e.2 == m) || (e.2 == v && e.1 == m) then !adjBool rs v m else false) then 1 else 0))
            have ihm' : countVerts (fun w => adjBool (e :: rs) v w) m =
                countVerts (fun w => adjBool rs v w) m +
                countVerts (fun w => if (e.1 == v && e.2 == w) || (e.2 == v && e.1 == w) then !adjBool rs v w else false) m := ihm
            rw [ha_c, ihm', hite]; omega
        rw [hcnt_step G0.numCarbons]
        by_cases h1 : e.1 = v
        · have hnot_adj : adjBool rs v e.2 = false := Bool.eq_false_iff.mpr fun ha => by
            rcases (adjBool_eq_true_iff rs v e.2).mp ha with hm | hm
            · exact hnot (by rw [← h1] at hm; exact hm)
            · exact hanti' e.1 e.2 (List.mem_cons_self ..) (List.mem_cons_of_mem e (by rw [← h1] at hm; exact hm))
          have hs1 : countVerts (fun w =>
              if (e.1 == v && e.2 == w) || (e.2 == v && e.1 == w) then !adjBool rs v w else false)
              G0.numCarbons = 1 := by
            have hcongr : ∀ (p q : Nat → Bool) m, (∀ w, w < m → p w = q w) → countVerts p m = countVerts q m := by
              intro p q m hfg; induction m with
              | zero => rfl
              | succ m ihm =>
                unfold countVerts at ihm ⊢; simp only [sumRange] at ihm ⊢
                rw [ihm (fun w hw => hfg w (by omega)), hfg m (by omega)]
            rw [hcongr _ (fun w => true && (w == e.2)) G0.numCarbons (fun w _ => by
              by_cases hw : w = e.2
              · subst hw; simp [h1, hnot_adj]
              · simp [h1, show e.2 ≠ v by omega, hw, Ne.symm hw])]
            rw [countVerts_indicator_cond true e.2 G0.numCarbons he.2.1]; rfl
          rw [hs1]; simp only [h1, beq_self_eq_true, Bool.true_or, ↓reduceIte]; omega
        · by_cases h2 : e.2 = v
          · have hnot_adj : adjBool rs v e.1 = false := Bool.eq_false_iff.mpr fun ha => by
              rcases (adjBool_eq_true_iff rs v e.1).mp ha with hm | hm
              · exact hanti' e.1 e.2 (List.mem_cons_self ..) (List.mem_cons_of_mem e (by rw [← h2] at hm; exact hm))
              · exact hnot (by rw [← h2] at hm; exact hm)
            have hs1 : countVerts (fun w =>
                if (e.1 == v && e.2 == w) || (e.2 == v && e.1 == w) then !adjBool rs v w else false)
                G0.numCarbons = 1 := by
              have hcongr : ∀ (p q : Nat → Bool) m, (∀ w, w < m → p w = q w) → countVerts p m = countVerts q m := by
                intro p q m hfg; induction m with
                | zero => rfl
                | succ m ihm =>
                  unfold countVerts at ihm ⊢; simp only [sumRange] at ihm ⊢
                  rw [ihm (fun w hw => hfg w (by omega)), hfg m (by omega)]
              rw [hcongr _ (fun w => true && (w == e.1)) G0.numCarbons (fun w _ => by
                by_cases hw : w = e.1
                · subst hw; simp [h2, hnot_adj]
                · simp [h1, h2, hw, Ne.symm hw])]
              rw [countVerts_indicator_cond true e.1 G0.numCarbons he.1]; rfl
            rw [hs1]; simp only [h2, beq_self_eq_true, Bool.or_true, ↓reduceIte]; omega
          · have hz : countVerts (fun w =>
                if (e.1 == v && e.2 == w) || (e.2 == v && e.1 == w) then !adjBool rs v w else false)
                G0.numCarbons = 0 :=
              countVerts_eq_zero_of_lt_eq_false (fun _ _ => by simp [h1, h2])
            rw [hz]; simp only [show (e.1 == v) = false from beq_eq_false_iff_ne.mpr h1,
                       show (e.2 == v) = false from beq_eq_false_iff_ne.mpr h2,
                       Bool.false_or, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero]
    exact hgen (G0.edges.filter pred) (hnd.filter pred)
      (fun e he => hlt e (List.mem_filter.mp he).1)
      (fun a b ha hb => hanti a b (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1)
  have ⟨hdiv_t, hblk_t⟩ := wbuildCut_block_check hwc
  unfold checkT2EqualLenW
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨⟨⟨hr, hL⟩, hwfG⟩, hncG⟩, ?_⟩, ?_⟩, ?_⟩
  · intro v hv
    rw [iso_preserves_deg hwfG hwfT hinv_iso hv]
    exact wbuild_max_deg_le_three hw (hinv_iso.fwd v)
  · have hhand : ∀ (n : Nat) (es : List (Nat × Nat)),
        (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) →
        sumRange (fun v => degInEdges es v) n = 2 * es.length := by
      intro n es; induction es with
      | nil =>
        intro _; simp [degInEdges]
        have hz : ∀ m, sumRange (fun _ => 0) m = 0 := by
          intro m; induction m with | zero => rfl | succ m ih => simp [sumRange, ih]
        exact hz n
      | cons e rs ih =>
        intro hlt'
        have he := hlt' e (List.mem_cons_self ..)
        have hstep_f : ∀ v, degInEdges (e :: rs) v =
            (if v = e.1 then 1 else 0) + (if v = e.2 then 1 else 0) + degInEdges rs v := by
          intro v; unfold degInEdges
          have haux : ∀ (acc : Nat) (xs : List (Nat × Nat)),
              xs.foldl (fun a x => if x.1 == v || x.2 == v then a + 1 else a) acc =
              acc + xs.foldl (fun a x => if x.1 == v || x.2 == v then a + 1 else a) 0 := by
            intro acc xs; induction xs generalizing acc with
            | nil => simp
            | cons x xs' ihx =>
              simp only [List.foldl_cons, Bool.or_eq_true, beq_iff_eq] at ihx ⊢
              by_cases hc : x.1 = v ∨ x.2 = v
              · simp only [hc, ↓reduceIte]; rw [ihx (acc + 1), ihx 1]; omega
              · simp only [hc, ↓reduceIte]; exact ihx acc
          simp only [List.foldl_cons]
          by_cases c1 : v = e.1
          · simp only [c1, beq_self_eq_true, Bool.true_or, ↓reduceIte,
                       show e.1 ≠ e.2 from he.2.2]
            have h0 := haux 1 rs; simp only [c1] at h0; exact h0
          · by_cases c2 : v = e.2
            · simp only [c2, beq_self_eq_true, Bool.or_true, ↓reduceIte,
                         show e.2 ≠ e.1 from Ne.symm he.2.2]
              have h0 := haux 1 rs; simp only [c2] at h0; exact h0
            · simp only [c1, c2, ↓reduceIte,
                         show (e.1 == v) = false from beq_eq_false_iff_ne.mpr (Ne.symm c1),
                         show (e.2 == v) = false from beq_eq_false_iff_ne.mpr (Ne.symm c2),
                         Bool.false_or, Bool.false_eq_true, Nat.zero_add]
        have hadd : ∀ (f g : Nat → Nat) m, sumRange (fun i => f i + g i) m = sumRange f m + sumRange g m := by
          intro f g m; induction m with | zero => rfl | succ m ih => simp [sumRange, ih]; omega
        have hcongr : ∀ (f g : Nat → Nat) m, (∀ v, v < m → f v = g v) → sumRange f m = sumRange g m := by
          intro f g m hfg; induction m with | zero => rfl | succ m ih => simp [sumRange, ih (fun v hv => hfg v (by omega)), hfg m (by omega)]
        have hind : ∀ w, w < n → sumRange (fun v => if v = w then 1 else 0) n = 1 := by
          intro w hw
          have h0 : ∀ m, sumRange (fun v => if v = w then 1 else 0) m = if w < m then 1 else 0 := by
            intro m; induction m with
            | zero => simp [sumRange]
            | succ m ih =>
              simp only [sumRange, ih]
              by_cases hmw : m = w
              · subst hmw; simp
              · by_cases hltw : w < m
                · simp [hmw, hltw, show w < m + 1 by omega]
                · simp [hmw, hltw, show ¬(w < m + 1) by omega]
          simpa [hw] using h0 n
        rw [hcongr _ _ n (fun v _ => hstep_f v), hadd, hadd, hind e.1 he.1, hind e.2 he.2.1,
            ih (fun x hx => hlt' x (List.mem_cons_of_mem e hx))]
        simp; omega
    have htree_lt : ∀ (G0 : CarbonTree), G0.wellFormed = true →
        ∀ e ∈ G0.edges, e.1 < G0.numCarbons ∧ e.2 < G0.numCarbons ∧ e.1 ≠ e.2 := by
      intro G0; induction G0 with
      | base => intro _ _ h; simp [CarbonTree.edges] at h
      | attach s p ih =>
        intro hw0 e he; simp only [CarbonTree.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hw0
        rcases List.mem_cons.mp he with rfl | hm
        · exact ⟨by simp [CarbonTree.numCarbons], by simp [CarbonTree.numCarbons]; omega, by omega⟩
        · have := ih hw0.1 e hm; exact ⟨by simp [CarbonTree.numCarbons]; omega, by simp [CarbonTree.numCarbons]; omega, this.2.2⟩
    have hdeg_div : ∀ v, v < t.numCarbons →
        degInEdges (divCutEdges t L) v = degInEdges (divCutEdges G L) (iso.fwd v) := by
      intro v hv
      unfold divCutEdges
      rw [hdeg_eq_count t _ v hwfT hv, hdeg_eq_count G _ (iso.fwd v) hwfG (iso.fwd_lt v hv)]
      apply countVerts_bijection_mn iso.n_eq iso.fwd_lt iso.inv_lt iso.left_inv iso.right_inv
      intro w hw; apply Bool.eq_iff_iff.mpr
      simp only [adjBool_eq_true_iff]
      exact hdiv_adj v w hv hw
    have hs_eq := sumRange_bijection_mn iso.n_eq iso.fwd_lt iso.inv_lt iso.left_inv iso.right_inv hdeg_div
    rw [hhand t.numCarbons (divCutEdges t L) (fun e he => htree_lt t hwfT e (List.mem_filter.mp he).1),
        hhand G.numCarbons (divCutEdges G L) (fun e he => htree_lt G hwfG e (List.mem_filter.mp he).1),
        hdiv_t] at hs_eq
    omega
  · intro v hv
    have hu := iso.inv_lt v hv
    have ⟨hdeg_t, hsz_t⟩ := hblk_t (iso.inv v) hu
    constructor
    · unfold nonCutEdges
      rw [hdeg_eq_count G _ v hwfG hv]
      have hcnt : countVerts (fun w => adjBool (nonCutEdges G L) v w) G.numCarbons =
          countVerts (fun w => adjBool (nonCutEdges t L) (iso.inv v) w) t.numCarbons := by
        symm
        apply countVerts_bijection_mn iso.n_eq iso.fwd_lt iso.inv_lt iso.left_inv iso.right_inv
        intro w hw; apply Bool.eq_iff_iff.mpr
        rw [adjBool_eq_true_iff, adjBool_eq_true_iff]
        simpa [iso.right_inv v hv] using hnc_adj (iso.inv v) w hu hw
      change countVerts (fun w => adjBool (nonCutEdges G L) v w) G.numCarbons ≤ 2
      rw [hcnt]
      have hdeg_t' := hdeg_t
      unfold nonCutEdges at hdeg_t'
      rw [hdeg_eq_count t _ (iso.inv v) hwfT hu] at hdeg_t'
      exact hdeg_t'
    · have hsub_iso : subSize G.numCarbons (nonCutEdges G L) v =
          subSize t.numCarbons (nonCutEdges t L) (iso.inv v) := by
        unfold subSize
        have hltT : ∀ e ∈ nonCutEdges t L, e.1 < t.numCarbons ∧ e.2 < t.numCarbons :=
          fun e he => wf_edges_bounds hwfT e (List.mem_filter.mp he).1
        have hltG : ∀ e ∈ nonCutEdges G L, e.1 < G.numCarbons ∧ e.2 < G.numCarbons :=
          fun e he => wf_edges_bounds hwfG e (List.mem_filter.mp he).1
        have hspT := bfsVis_spec (a := t.numCarbons) (b := t.numCarbons) hu hltT
        have hspG := bfsVis_spec (a := G.numCarbons) (b := G.numCarbons) hv hltG
        have hnc_fwd : ∀ x y, x < t.numCarbons →
            ReachableWithout (nonCutEdges t L) t.numCarbons t.numCarbons x y →
            ReachableWithout (nonCutEdges G L) G.numCarbons G.numCarbons (iso.fwd x) (iso.fwd y) := by
          intro x y hx hr; induction hr with
          | refl _ => exact .refl _
          | @step c d _ hadj _ _ ihr =>
            have hd : d < t.numCarbons := by
              rcases hadj with hm | hm <;> (have := hltT _ hm; omega)
            exact .step ((hnc_adj c d hx hd).mp hadj)
              (by have h1 := iso.fwd_lt c hx; have h2 := iso.fwd_lt d hd; omega) (ihr hd)
        have hnc_inv : ∀ x y, x < G.numCarbons →
            ReachableWithout (nonCutEdges G L) G.numCarbons G.numCarbons x y →
            ReachableWithout (nonCutEdges t L) t.numCarbons t.numCarbons (iso.inv x) (iso.inv y) := by
          intro x y hx hr; induction hr with
          | refl _ => exact .refl _
          | @step c d _ hadj _ _ ihr =>
            have hd : d < G.numCarbons := by
              rcases hadj with hm | hm <;> (have := hltG _ hm; omega)
            have hadj' := (hnc_adj (iso.inv c) (iso.inv d) (iso.inv_lt c hx) (iso.inv_lt d hd)).mpr
              (by rwa [iso.right_inv c hx, iso.right_inv d hd])
            exact .step hadj' (by have h1 := iso.inv_lt c hx; have h2 := iso.inv_lt d hd; omega) (ihr hd)
        symm
        apply bfsVis_len_map_eq hspT.1 hspG.1 hspT.2.1 hspG.2.1 iso.fwd_lt iso.inv_lt iso.left_inv iso.right_inv
        intro w hw
        rw [hspT.2.2 w, hspG.2.2 (iso.fwd w)]
        exact ⟨fun hr => by have := hnc_fwd (iso.inv v) w hu hr; rwa [iso.right_inv v hv] at this,
               fun hr => by have := hnc_inv v (iso.fwd w) hv hr; rwa [iso.left_inv w hw] at this⟩
      rw [hsub_iso, hsz_t]

/-- **Soundness of `checkT2EqualLenW`**: returning `false` proves `W`-unreachability! -/
theorem checkT2EqualLenW_false_imp_unreachable {r L : Nat} {t : CarbonTree}
    (hr : 1 ≤ r) (hL : 4 ≤ L) (hwf : t.wellFormed = true)
    (hfalse : checkT2EqualLenW r L t = false) :
    ¬ ReachableV3 .W (List.replicate r L) t := by
  intro hreach
  have htrue := equalLenWDecomp_imp_check_true hr hL hwf
    ((theorem_T2_equal_length_iff hL).mp hreach)
  rw [hfalse] at htrue; contradiction

-- ---------------------------------------------------------------------------
-- Section 5: Concrete Y(1,8,10) vs Y(1,7,11) vs Y(2,7,10) separation
-- ---------------------------------------------------------------------------

/-- Build star-like `Y(a, b, c)` tree: vertex `0` has degree 3 with 3 linear arms of lengths `a, b, c`. -/
def makeY (a b c : Nat) : CarbonTree :=
  attachChain (attachChain (attachChain .base 0 a) 0 b) 0 c

def tree_Y_1_8_10 : CarbonTree := makeY 1 8 10
def tree_Y_1_7_11 : CarbonTree := makeY 1 7 11
def tree_Y_2_7_10 : CarbonTree := makeY 2 7 10

/-- `Y(1,8,10)` and `Y(1,7,11)` share identical 4D degree counts and 9D edge-degree vectors! -/
theorem y_1_8_10_and_y_1_7_11_same_deg_and_edgeDeg :
    degCounts tree_Y_1_8_10 = degCounts tree_Y_1_7_11 ∧
    edgeDegVec tree_Y_1_8_10 = edgeDegVec tree_Y_1_7_11 := by
  have hd1 : degCounts tree_Y_1_8_10 = ⟨3, 16, 1, 0⟩ := by rfl
  have hd2 : degCounts tree_Y_1_7_11 = ⟨3, 16, 1, 0⟩ := by rfl
  have he1 : edgeDegVec tree_Y_1_8_10 = ⟨2, 1, 0, 14, 2, 0, 0, 0, 0⟩ := by rfl
  have he2 : edgeDegVec tree_Y_1_7_11 = ⟨2, 1, 0, 14, 2, 0, 0, 0, 0⟩ := by rfl
  exact ⟨hd1.trans hd2.symm, he1.trans he2.symm⟩

/-- `Y(1,8,10)` IS reachable under `W` from `[10, 10]`. -/
theorem y_1_8_10_reachable_W_10_10 :
    ReachableV3 .W [10, 10] tree_Y_1_8_10 := by
  let s0 : V3State :=
    { tree := linearChain 10, metalSite := 0, remainingF := [10],
      usedMonomers := 1, regime := .W, closed := false }
  let s1 : V3State := { s0 with metalSite := 1 }
  let s2 : V3State :=
    { s1 with tree := attachMonomerAt s0.tree 1 10 false, metalSite := 11,
              remainingF := [], usedMonomers := 2 }
  let s3 : V3State := { s2 with closed := true }
  let bij : List Nat := [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
  refine ⟨.init12, 10, [.chainWalk 1, .insert21 10, .hydrogenate], s0, s3,
          rfl, rfl, rfl, rfl, ?_⟩
  exact checkBijection_sound (t1 := s3.tree) (t2 := tree_Y_1_8_10) (bij := bij) rfl rfl rfl rfl

/-- `Y(1,7,11)` is **NOT** reachable under `W` from `[10, 10]` (kernel-checked `T2` refutation!). -/
theorem y_1_7_11_not_reachable_W_10_10 :
    ¬ ReachableV3 .W [10, 10] tree_Y_1_7_11 :=
  checkT2EqualLenW_false_imp_unreachable (r := 2) (L := 10) (by omega) (by omega) rfl rfl

/-- `Y(2,7,10)` IS reachable under `W` from `[10, 10]` (witnessing `W \ M` separation!). -/
theorem y_2_7_10_reachable_W_10_10 :
    ReachableV3 .W [10, 10] tree_Y_2_7_10 := by
  let s0 : V3State :=
    { tree := linearChain 10, metalSite := 0, remainingF := [10],
      usedMonomers := 1, regime := .W, closed := false }
  let s1 : V3State := { s0 with metalSite := 2 }
  let s2 : V3State :=
    { s1 with tree := attachMonomerAt s0.tree 2 10 false, metalSite := 11,
              remainingF := [], usedMonomers := 2 }
  let s3 : V3State := { s2 with closed := true }
  let bij : List Nat := [2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
  refine ⟨.init12, 10, [.chainWalk 2, .insert21 10, .hydrogenate], s0, s3,
          rfl, rfl, rfl, rfl, ?_⟩
  exact checkBijection_sound (t1 := s3.tree) (t2 := tree_Y_2_7_10) (bij := bij) rfl rfl rfl rfl

/-- **Counterexample to the converse of `checkT2EqualLenW` (`F = [5, 5]`)**:
    Two 5-vertex linear paths `0-1-2-3-4` and `7-6-5-8-9` joined at their midpoints by edge `(5, 2)`.
    It has 10 carbons, max degree 3, exactly 1 cut edge leaving two size-5 paths, so
    `checkT2EqualLenW 2 5 midJoin55 = true`, yet it is NOT reachable under `W` from `[5, 5]`. -/
def midJoin55 : CarbonTree :=
  CarbonTree.attach (CarbonTree.attach (CarbonTree.attach
    (CarbonTree.attach (CarbonTree.attach (linearChain 5) 2) 5) 6) 5) 8

theorem checkT2EqualLenW_converse_false_5_5 :
    checkT2EqualLenW 2 5 midJoin55 = true ∧ ¬ ReachableV3 .W [5, 5] midJoin55 := by
  refine ⟨rfl, ?_⟩
  intro hreach
  obtain ⟨t, cuts, hwc, hiso⟩ := (theorem_T2_equal_length_iff (r := 2) (L := 5) (by omega)).mp hreach
  cases hwc with
  | @snoc _ _ _ site is12 hwc1 hs _ =>
    cases hwc1 with
    | init _ =>
      have hlen5 : site < 5 := by simpa [linearChain_numCarbons] using hs
      have hwfT : (attachMonomerAt (linearChain 5) site 5 is12).wellFormed = true := by
        cases is12 <;> match site, hlen5 with
          | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
      have hev := iso_preserves_edgeDegVec hwfT (by rfl : midJoin55.wellFormed = true) hiso
      have hne : edgeDegVec (attachMonomerAt (linearChain 5) site 5 is12) ≠ edgeDegVec midJoin55 := by
        cases is12 <;> match site, hlen5 with
          | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
      exact hne hev
    | snoc hwc0 _ _ =>
      have hp := wbuildCut_pos hwc0
      omega

end VeriChemV3T2