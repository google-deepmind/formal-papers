module

public import PaperLib.Combinatorics.StructuralDecomposition.ConvexDrawingGraph

/-!
# Perturbation and Segment-Disjointness Geometry for Thomassen Vertex Splitting

Provides the finite-intersection perturbation lemmas, open-polygon containment lemmas, and
straight-line segment disjointness lemmas needed to show that splitting a vertex `z` into
`x ↦ D.ν z` and `y ↦ D.ν z + ε • u` yields a valid straight-line planar drawing for all
sufficiently small `ε > 0`.

## Main declarations

* `SimpleGraph.exists_pos_forall_finset`, `SimpleGraph.eventually_pos_and`: finite intersections of
  small-`ε` witnesses.
* `SimpleGraph.interior_vertex_mem_polyOpen_outer`,
  `SimpleGraph.eventually_add_smul_mem_polyOpen_head`,
  `SimpleGraph.eventually_mem_polyOpen_split_head_yx`: open-polygon containment under vertex
  splitting.
* `SimpleGraph.eventually_disjoint_closed_segments_perturb_left`,
  `SimpleGraph.eventually_disjoint_new_edge_segment`,
  `SimpleGraph.unit_ne_of_disjoint_openSegment`,
  `SimpleGraph.eventually_disjoint_openSegment_shared_origin`,
  `SimpleGraph.disjoint_openSegment_of_cross2D_ne_zero`,
  `SimpleGraph.disjoint_openSegment_xy_ray`: segment-disjointness criteria.
* `SimpleGraph.eventually_isPlanarDrawing_split`: straight-line planarity of the perturbed split
  drawing for all sufficiently small `ε > 0`.
-/

@[expose] public section

namespace SimpleGraph

open Complex Function Set
open scoped Topology

section SmallEpsAndPolygons

variable {V : Type*}

/-- Finite intersection of small-`ε` properties over a `Finset`. -/
lemma exists_pos_forall_finset {α : Type*} (s : Finset α) (P : α → ℝ → Prop)
    (hP : ∀ a ∈ s, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → P a ε) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ a ∈ s, P a ε := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, zero_lt_one, fun _ _ _ _ ha ↦ (Finset.notMem_empty _ ha).elim⟩
  | @insert a t _ ih =>
    obtain ⟨ε₁, hε₁, h1⟩ := hP a (Finset.mem_insert_self a t)
    obtain ⟨ε₂, hε₂, h2⟩ := ih (fun b hb ↦ hP b (Finset.mem_insert_of_mem hb))
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε0 hε b hb ↦ ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbt
    · exact h1 ε hε0 (lt_of_lt_of_le hε (min_le_left _ _))
    · exact h2 ε hε0 (lt_of_lt_of_le hε (min_le_right _ _)) b hbt

/-- Conjunction of two small-`ε` properties. -/
lemma eventually_pos_and {P Q : ℝ → Prop}
    (hP : ∃ ε₁ > 0, ∀ ε, 0 < ε → ε < ε₁ → P ε)
    (hQ : ∃ ε₂ > 0, ∀ ε, 0 < ε → ε < ε₂ → Q ε) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → P ε ∧ Q ε := by
  rcases hP with ⟨ε₁, h₁, hp⟩
  rcases hQ with ⟨ε₂, h₂, hq⟩
  exact ⟨min ε₁ ε₂, lt_min h₁ h₂, fun ε h0 hlt ↦
    ⟨hp ε h0 (lt_of_lt_of_le hlt (min_le_left _ _)),
     hq ε h0 (lt_of_lt_of_le hlt (min_le_right _ _))⟩⟩

/-- Every vertex not on the outer cycle of a `ConvexDrawing` lies in the open outer polygon. -/
lemma interior_vertex_mem_polyOpen_outer {G : SimpleGraph V} (D : ConvexDrawing G)
    {z : V} (hz : z ∉ D.outer) : D.ν z ∈ polyOpen D.ν D.outer := by
  rw [mem_polyOpen_iff]
  intro i
  have hge : 0 ≤ cross2D
      (D.ν (D.outer[(i.val + 1) % D.outer.length]'(Nat.mod_lt _
        (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))) - D.ν D.outer[i.val])
      (D.ν z - D.ν D.outer[i.val]) := D.verts_in_outer z i
  refine lt_of_le_of_ne hge (Ne.symm fun h0 ↦ ?_)
  have hseg := D.outer_convex.mem_segment_of_cross2D_eq_zero (D.verts_in_outer z) i h0
  rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    rw [ha0, hb1, zero_smul, one_smul, zero_add] at hcomb
    have heq := D.planar.injective_vertex hcomb.symm
    exact hz (heq ▸ List.getElem_mem _)
  · by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith
      rw [ha1, hb0, one_smul, zero_smul, add_zero] at hcomb
      have heq := D.planar.injective_vertex hcomb.symm
      exact hz (heq ▸ List.getElem_mem _)
    · have hopen : D.ν z ∈ openSegment ℝ (D.ν D.outer[i.val])
          (D.ν (D.outer[(i.val + 1) % D.outer.length]'(Nat.mod_lt _
            (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)))) :=
        ⟨a, b, lt_of_le_of_ne ha (Ne.symm ha0), lt_of_le_of_ne hb (Ne.symm hb0), hab, hcomb⟩
      rw [← segment_image_Ioo_eq_openSegment] at hopen
      exact D.planar.vertex_notMem_image_Ioo (D.outer_cycle.2.2 i) z hopen

/-- Perturbing the head vertex `z` of a strictly convex polygon `z :: w_next :: (mid ++ [w_prev])`
along a direction `u` strictly inside the corner cone at `z` puts `ν z + ε • u` inside `polyOpen`
for all sufficiently small `ε > 0`. -/
lemma eventually_add_smul_mem_polyOpen_head {ν : V → ℂ} {z w_next w_prev : V} {mid : List V}
    (hL : IsStrictConvexPoly ν (z :: w_next :: (mid ++ [w_prev])))
    {u : ℂ} (hnext : 0 < cross2D (ν w_next - ν z) u) (hprev : 0 < cross2D u (ν w_prev - ν z)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ν z + ε • u ∈ polyOpen ν (z :: w_next :: (mid ++ [w_prev])) := by
  classical
  set L := z :: w_next :: (mid ++ [w_prev]) with hLdef
  have hlen : L.length = mid.length + 3 := by simp [hLdef]
  have hL0 : L[0]'(by omega) = z := rfl
  have hL1 : L[1]'(by omega) = w_next := rfl
  have hLlast : L[mid.length + 2]'(by omega) = w_prev := by
    simp [hLdef, List.getElem_append_right]
  have hedge : ∀ i ∈ (Finset.univ : Finset (Fin L.length)),
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
        0 < cross2D
          (ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by omega))) - ν L[i.val])
          (ν z + ε • u - ν L[i.val]) := by
    intro i _
    by_cases hi0 : i.val = 0
    · refine ⟨1, zero_lt_one, fun ε hε _ ↦ ?_⟩
      have hmod1 : (i.val + 1) % L.length = 1 := by rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
      have hLi : L[i.val] = z := by simp only [hi0, hL0]
      have hLi1 : L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by omega)) = w_next := by
        simp only [hmod1, hL1]
      rw [hLi, hLi1, add_sub_cancel_left, cross2D_smul_right]
      exact mul_pos hε hnext
    · by_cases hilast : i.val = mid.length + 2
      · refine ⟨1, zero_lt_one, fun ε hε _ ↦ ?_⟩
        have hmod0 : (i.val + 1) % L.length = 0 := by rw [hilast, ← hlen]; exact Nat.mod_self _
        have hLi : L[i.val] = w_prev := by simp only [hilast, hLlast]
        have hLi1 : L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by omega)) = z := by
          simp only [hmod0, hL0]
        rw [hLi, hLi1]
        have hcalc : cross2D (ν z - ν w_prev) (ν z + ε • u - ν w_prev) =
            ε * cross2D u (ν w_prev - ν z) := by
          have h1 : ν z + ε • u - ν w_prev = (ν z - ν w_prev) + ε • u := by abel
          rw [h1, cross2D_add_right, cross2D_self, zero_add, cross2D_smul_right,
            show ν z - ν w_prev = -(ν w_prev - ν z) by abel, cross2D_neg_left, cross2D_skew,
            neg_neg]
        rw [hcalc]
        exact mul_pos hε hprev
      · let f : ℝ → ℝ := fun ε ↦ cross2D
          (ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by omega))) - ν L[i.val])
          (ν z + ε • u - ν L[i.val])
        have hcont : Continuous f := by
          refine continuous_cross2D.comp (continuous_const.prodMk ?_)
          fun_prop
        have hpos0 : 0 < f 0 := by
          dsimp only [f]
          rw [zero_smul, add_zero]
          have hne1 : (⟨0, by omega⟩ : Fin L.length) ≠ i := fun h ↦
            hi0 (congrArg Fin.val h).symm
          have hne2 : (⟨0, by omega⟩ : Fin L.length).val ≠ (i.val + 1) % L.length := by
            have hlt : i.val + 1 < L.length := by omega
            dsimp; rw [Nat.mod_eq_of_lt hlt]; omega
          simpa only [hL0] using hL.2.2 i ⟨0, by omega⟩ hne1 hne2
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
          ((isOpen_lt continuous_const hcont).mem_nhds hpos0)
        exact ⟨δ, hδ, fun ε hε0 hεδ ↦ hball (by
          simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε0] using hεδ)⟩
  obtain ⟨ε₀, hε₀, hall⟩ := exists_pos_forall_finset Finset.univ _ hedge
  exact ⟨ε₀, hε₀, fun ε h0 hlt ↦ (mem_polyOpen_iff).mpr fun i ↦ hall ε h0 hlt i (Finset.mem_univ i)⟩

/-- Any point in `polyOpen ν (z :: w_next :: (mid ++ [w_prev]))` remains in `polyOpen` when the
head `z` is split into `y :: x` under the `eventually_split_head_yx` cone conditions. -/
lemma eventually_mem_polyOpen_split_head_yx [DecidableEq V]
    {ν ν' : V → ℂ} {z w_next w_prev x y : V} {mid : List V}
    (hL : IsStrictConvexPoly ν (z :: w_next :: (mid ++ [w_prev])))
    (hxnot : x ∉ w_next :: (mid ++ [w_prev])) (hynot : y ∉ w_next :: (mid ++ [w_prev]))
    (hxy : x ≠ y) (u : ℂ)
    (huprev : 0 < cross2D (ν w_prev - ν z) u)
    (hunext : 0 < cross2D (ν w_next - ν z) u)
    (hagree : ∀ v ∈ w_next :: (mid ++ [w_prev]), ν' v = ν v)
    {p : ℂ} (hp : p ∈ polyOpen ν (z :: w_next :: (mid ++ [w_prev]))) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      p ∈ polyOpen (Function.update (Function.update ν' x (ν z)) y (ν z + ε • u))
        (y :: x :: w_next :: (mid ++ [w_prev])) := by
  classical
  set tail := w_next :: (mid ++ [w_prev]) with htaildef
  set L := z :: tail with hLdef
  set L' := y :: x :: tail with hL'def
  have hlenL : L.length = mid.length + 3 := by simp [hLdef, htaildef]
  have hlenL' : L'.length = mid.length + 4 := by simp [hL'def, htaildef]
  have hL0 : L[0]'(by omega) = z := rfl
  have hL1 : L[1]'(by omega) = w_next := rfl
  have hLlast : L[mid.length + 2]'(by omega) = w_prev := by
    simp [hLdef, htaildef, List.getElem_append_right]
  have hp_iff := (mem_polyOpen_iff).mp hp
  have hwn_wp : 0 < cross2D (ν w_next - ν z) (ν w_prev - ν z) := by
    have hcr := hL.2.2 ⟨0, by omega⟩ ⟨mid.length + 2, by omega⟩
      (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    have hmod1 : (0 + 1) % L.length = 1 := Nat.mod_eq_of_lt (by omega)
    have heq1 : L[(0 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = w_next := by
      simp only [hmod1, hL1]
    simpa only [hL0, heq1, hLlast] using hcr
  have hp_next : 0 < cross2D (ν w_next - ν z) (p - ν z) := by
    have h0 := hp_iff ⟨0, by omega⟩
    have hmod1 : (0 + 1) % L.length = 1 := Nat.mod_eq_of_lt (by omega)
    have heq1 : L[(0 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = w_next := by
      simp only [hmod1, hL1]
    simpa only [hL0, heq1] using h0
  have hp_prev_edge : 0 < cross2D (ν z - ν w_prev) (p - ν w_prev) := by
    have hl := hp_iff ⟨mid.length + 2, by omega⟩
    have hmod0 : (mid.length + 2 + 1) % L.length = 0 := by rw [← hlenL]; exact Nat.mod_self _
    have heq0 : L[(mid.length + 2 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = z := by
      simp only [hmod0, hL0]
    simpa only [hLlast, heq0] using hl
  have hp_prev : 0 < cross2D (p - ν z) (ν w_prev - ν z) := by
    have hrew : cross2D (ν z - ν w_prev) (p - ν w_prev) = cross2D (p - ν z) (ν w_prev - ν z) := by
      have h1 : p - ν w_prev = (ν z - ν w_prev) + (p - ν z) := by abel
      rw [h1, cross2D_add_right, cross2D_self, zero_add,
        show ν z - ν w_prev = -(ν w_prev - ν z) by abel, cross2D_neg_left, cross2D_skew, neg_neg]
    linarith
  have hpu_pos : 0 < cross2D (p - ν z) u := by
    obtain ⟨α, β, hα, hβ, hcomb⟩ := exists_pos_comb_of_cross2D_pos hwn_wp hp_next hp_prev
    rw [hcomb, cross2D_add_left, cross2D_smul_left, cross2D_smul_left]
    exact add_pos (mul_pos hα hunext) (mul_pos hβ huprev)
  let νe : ℝ → V → ℂ := fun ε ↦ Function.update (Function.update ν' x (ν z)) y (ν z + ε • u)
  have hνe_x : ∀ ε, νe ε x = ν z := fun ε ↦ by
    dsimp only [νe]; rw [Function.update_of_ne hxy, Function.update_self]
  have hνe_y : ∀ ε, νe ε y = ν z + ε • u := fun ε ↦ by
    dsimp only [νe]; rw [Function.update_self]
  have hνe_tail : ∀ ε, ∀ v ∈ tail, νe ε v = ν v := fun ε v hv ↦ by
    dsimp only [νe]
    rw [Function.update_of_ne (fun h ↦ hynot (by rwa [← h])),
      Function.update_of_ne (fun h ↦ hxnot (by rwa [← h])), hagree v hv]
  have hedge : ∀ i ∈ (Finset.univ : Finset (Fin L'.length)),
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
        0 < cross2D
          (νe ε (L'[(i.val + 1) % L'.length]'(Nat.mod_lt _ (by omega))) - νe ε L'[i.val])
          (p - νe ε L'[i.val]) := by
    intro i _
    by_cases hi0 : i.val = 0
    · refine ⟨1, zero_lt_one, fun ε hε _ ↦ ?_⟩
      have hmod1 : (i.val + 1) % L'.length = 1 := by rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
      have hLi : L'[i.val] = y := by simp only [hi0]; rfl
      have hLi1 : L'[(i.val + 1) % L'.length]'(Nat.mod_lt _ (by omega)) = x := by
        simp only [hmod1]; rfl
      rw [hLi, hLi1, hνe_x, hνe_y]
      have hcalc : cross2D (ν z - (ν z + ε • u)) (p - (ν z + ε • u)) =
          ε * cross2D (p - ν z) u := by
        have h1 : ν z - (ν z + ε • u) = (-ε) • u := by rw [neg_smul]; abel
        have h2 : p - (ν z + ε • u) = (p - ν z) - ε • u := by abel
        rw [h1, h2, cross2D_sub_right, cross2D_smul_left, cross2D_smul_left, cross2D_smul_right,
          cross2D_self, mul_zero, mul_zero, sub_zero, cross2D_skew]
        ring
      rw [hcalc]
      exact mul_pos hε hpu_pos
    · by_cases hi1 : i.val = 1
      · refine ⟨1, zero_lt_one, fun ε _ _ ↦ ?_⟩
        have hmod2 : (i.val + 1) % L'.length = 2 := by rw [hi1]; exact Nat.mod_eq_of_lt (by omega)
        have hLi : L'[i.val] = x := by simp only [hi1]; rfl
        have hLi1 : L'[(i.val + 1) % L'.length]'(Nat.mod_lt _ (by omega)) = w_next := by
          simp only [hmod2]; rfl
        rw [hLi, hLi1, hνe_x, hνe_tail ε w_next (by simp [htaildef])]
        exact hp_next
      · by_cases hilast : i.val = mid.length + 3
        · let f : ℝ → ℝ := fun ε ↦ cross2D (ν z + ε • u - ν w_prev) (p - ν w_prev)
          have hcont : Continuous f := by
            refine continuous_cross2D.comp (Continuous.prodMk ?_ continuous_const)
            fun_prop
          have hpos0 : 0 < f 0 := by simpa [f] using hp_prev_edge
          obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
            ((isOpen_lt continuous_const hcont).mem_nhds hpos0)
          refine ⟨δ, hδ, fun ε hε0 hεδ ↦ ?_⟩
          have hmod0 : (i.val + 1) % L'.length = 0 := by
            rw [hilast, ← hlenL']; exact Nat.mod_self _
          have hLi : L'[i.val] = w_prev := by
            simp [hL'def, htaildef, hilast, List.getElem_append_right]
          have hLi1 : L'[(i.val + 1) % L'.length]'(Nat.mod_lt _ (by omega)) = y := by
            simp only [hmod0]; rfl
          rw [hLi, hLi1, hνe_y, hνe_tail ε w_prev (by simp [htaildef])]
          exact hball (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε0] using hεδ)
        · refine ⟨1, zero_lt_one, fun ε _ _ ↦ ?_⟩
          have htail_len : tail.length = mid.length + 2 := by simp [htaildef]
          have hL'_tail : ∀ (m : ℕ) (hm : m + 2 < L'.length),
              L'[m + 2]'hm = tail[m]'(by omega) := fun _ _ ↦ rfl
          have hL_tail : ∀ (m : ℕ) (hm : m + 1 < L.length),
              L[m + 1]'hm = tail[m]'(by omega) := fun _ _ ↦ rfl
          have hi_ge2 : 2 ≤ i.val := by omega
          have hi_lt : i.val + 1 < L'.length := by omega
          have hmod : (i.val + 1) % L'.length = i.val + 1 := Nat.mod_eq_of_lt hi_lt
          obtain ⟨k, hk⟩ : ∃ k, i.val = k + 2 := ⟨i.val - 2, by omega⟩
          have hLi_eq : L'[i.val] = tail[k]'(by omega) := by
            have : L'[i.val] = L'[k + 2]'(by omega) := by simp only [hk]
            exact this.trans (hL'_tail k (by omega))
          have hLi1_eq : L'[(i.val + 1) % L'.length]'(Nat.mod_lt _ (by omega)) =
              tail[k + 1]'(by omega) := by
            have hidx : (i.val + 1) % L'.length = (k + 1) + 2 := by rw [hmod, hk]
            have : L'[(i.val + 1) % L'.length]'(Nat.mod_lt _ (by omega)) =
                L'[(k + 1) + 2]'(by omega) := by simp only [hidx]
            exact this.trans (hL'_tail (k + 1) (by omega))
          have hi_mem : L'[i.val] ∈ tail := hLi_eq ▸ List.getElem_mem _
          have hi1_mem : L'[(i.val + 1) % L'.length]'(Nat.mod_lt _ (by omega)) ∈ tail :=
            hLi1_eq ▸ List.getElem_mem _
          rw [hνe_tail ε _ hi_mem, hνe_tail ε _ hi1_mem, hLi_eq, hLi1_eq]
          let j : Fin L.length := ⟨k + 1, by omega⟩
          have hcr := hp_iff j
          have hj_eq : L[j.val] = tail[k]'(by omega) := hL_tail k (by omega)
          have hj1_mod : (j.val + 1) % L.length = (k + 1) + 1 := by
            dsimp only [j]; exact Nat.mod_eq_of_lt (by omega)
          have hj1_eq : L[(j.val + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
              tail[k + 1]'(by omega) := by
            have : L[(j.val + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
                L[(k + 1) + 1]'(by omega) := by simp only [hj1_mod]
            exact this.trans (hL_tail (k + 1) (by omega))
          rwa [hj_eq, hj1_eq] at hcr
  obtain ⟨ε₀, hε₀, hall⟩ := exists_pos_forall_finset Finset.univ _ hedge
  exact ⟨ε₀, hε₀, fun ε h0 hlt ↦ (mem_polyOpen_iff).mpr fun i ↦ hall ε h0 hlt i (Finset.mem_univ i)⟩

end SmallEpsAndPolygons

section SegmentDisjointness

lemma segment_range_eq_segment (a b : ℂ) : Set.range (_root_.Path.segment a b) = segment ℝ a b := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨1 - (t : ℝ), (t : ℝ), sub_nonneg.mpr t.property.2, t.property.1, sub_add_cancel _ _, ?_⟩
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  · rintro ⟨r1, r2, hr1, hr2, hr12, rfl⟩
    refine ⟨⟨r2, hr2, by linarith⟩, ?_⟩
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
    have hr1_eq : 1 - r2 = r1 := by linarith
    simp only [hr1_eq]

lemma isCompact_segment_complex (a b : ℂ) : IsCompact (segment ℝ a b) := by
  rw [← segment_range_eq_segment]
  exact isCompact_range (_root_.Path.segment a b).continuous

lemma left_notMem_openSegment_of_ne {a b : ℂ} (hab : a ≠ b) : a ∉ openSegment ℝ a b := by
  rintro ⟨r1, r2, _, hr2, hr12, hcomb⟩
  have h1 : r2 • (b - a) = 0 := by
    have : r1 • a + r2 • b - a = r2 • (b - a) := by
      have hr1 : r1 = 1 - r2 := by linarith
      rw [hr1, sub_smul, one_smul, smul_sub]; abel
    rw [← this, hcomb, sub_self]
  rcases smul_eq_zero.mp h1 with h2 | hba
  · linarith
  · exact hab (sub_eq_zero.mp hba).symm

lemma right_notMem_openSegment_of_ne {a b : ℂ} (hab : a ≠ b) : b ∉ openSegment ℝ a b := by
  rw [openSegment_symm]
  exact left_notMem_openSegment_of_ne hab.symm

/-- Perturbing one endpoint of a closed segment disjoint from another closed segment preserves
disjointness for all sufficiently small `ε > 0`. -/
lemma eventually_disjoint_closed_segments_perturb_left {a b c d u : ℂ}
    (hdisj : Disjoint (segment ℝ a b) (segment ℝ c d)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      Disjoint (segment ℝ (a + ε • u) b) (segment ℝ c d) := by
  by_cases hu : u = 0
  · refine ⟨1, zero_lt_one, fun ε _ _ ↦ ?_⟩
    simpa [hu] using hdisj
  · let K : Set (ℂ × ℂ) := segment ℝ a b ×ˢ segment ℝ c d
    have hKcpt : IsCompact K :=
      (isCompact_segment_complex a b).prod (isCompact_segment_complex c d)
    have hKne : K.Nonempty := ⟨(a, c), left_mem_segment ℝ a b, left_mem_segment ℝ c d⟩
    have hcont : ContinuousOn (fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖) K :=
      (continuous_fst.sub continuous_snd).norm.continuousOn
    obtain ⟨p₀, hp₀K, hmin⟩ := hKcpt.exists_isMinOn hKne hcont
    have hm_pos : 0 < ‖p₀.1 - p₀.2‖ := by
      refine norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ ?_)
      exact Set.disjoint_left.mp hdisj hp₀K.1 (h ▸ hp₀K.2)
    have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
    refine ⟨‖p₀.1 - p₀.2‖ / ‖u‖, div_pos hm_pos hunorm, fun ε hε0 hε ↦ ?_⟩
    rw [Set.disjoint_left]
    intro z hz1 hz2
    rcases hz1 with ⟨r1, r2, hr1, hr2, hr12, hcomb⟩
    let p : ℂ := r1 • a + r2 • b
    have hp_mem : p ∈ segment ℝ a b := ⟨r1, r2, hr1, hr2, hr12, rfl⟩
    have hdiff : p - z = -(r1 • (ε • u)) := by
      dsimp only [p]; rw [← hcomb, smul_add]; abel
    have hnorm : ‖p - z‖ ≤ ε * ‖u‖ := by
      rw [hdiff, norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hr1,
        Real.norm_of_nonneg hε0.le, ← mul_assoc]
      have hr1_le : r1 ≤ 1 := by linarith
      have hr1ε : r1 * ε ≤ ε := by nlinarith
      exact mul_le_mul_of_nonneg_right hr1ε (norm_nonneg u)
    have hle : ‖p₀.1 - p₀.2‖ ≤ ‖p - z‖ := hmin (show (p, z) ∈ K from ⟨hp_mem, hz2⟩)
    have hlt : ε * ‖u‖ < ‖p₀.1 - p₀.2‖ := (lt_div_iff₀ hunorm).mp hε
    linarith

/-- If `a ∉ segment ℝ c d`, then `segment ℝ a (a + ε • u)` is disjoint from `segment ℝ c d`
for all sufficiently small `ε > 0`. -/
lemma eventually_disjoint_new_edge_segment {a c d u : ℂ} (ha : a ∉ segment ℝ c d) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      Disjoint (segment ℝ a (a + ε • u)) (segment ℝ c d) := by
  have hclosed : IsClosed (segment ℝ c d) := (isCompact_segment_complex c d).isClosed
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hclosed.isOpen_compl.mem_nhds ha)
  by_cases hu : u = 0
  · refine ⟨1, zero_lt_one, fun ε _ _ ↦ ?_⟩
    rw [Set.disjoint_left]
    intro z hz1 hz2
    rcases hz1 with ⟨r1, r2, _, _, hr12, hcomb⟩
    have hz_eq : z = a := by
      rw [← hcomb, hu, smul_zero, add_zero, ← add_smul, hr12, one_smul]
    exact ha (hz_eq ▸ hz2)
  · have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
    refine ⟨δ / ‖u‖, div_pos hδ hunorm, fun ε hε0 hε ↦ ?_⟩
    rw [Set.disjoint_left]
    intro z hz1 hz2
    rcases hz1 with ⟨r1, r2, hr1, hr2, hr12, hcomb⟩
    have hdiff : z - a = (r2 * ε) • u := by
      rw [← hcomb, smul_add, ← add_assoc, ← add_smul, hr12, one_smul, add_sub_cancel_left,
        smul_smul]
    have hdist : ‖z - a‖ < δ := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg (mul_nonneg hr2 hε0.le)]
      have hr2_le : r2 ≤ 1 := by linarith
      have hr2ε : r2 * ε ≤ ε := by nlinarith
      have hle : r2 * ε * ‖u‖ ≤ ε * ‖u‖ := mul_le_mul_of_nonneg_right hr2ε (norm_nonneg u)
      have hlt : ε * ‖u‖ < δ := (lt_div_iff₀ hunorm).mp hε
      linarith
    exact hball (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hdist)) hz2

/-- Disjoint open segments sharing an origin `c` have distinct unit direction vectors. -/
lemma unit_ne_of_disjoint_openSegment {c a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hdisj : Disjoint (openSegment ℝ c (c + a)) (openSegment ℝ c (c + b))) :
    ‖a‖⁻¹ • a ≠ ‖b‖⁻¹ • b := by
  intro heq
  have han : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hbn : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hb_eq : b = (‖b‖ / ‖a‖) • a := by
    have h1 := congrArg (fun z : ℂ ↦ ‖b‖ • z) heq
    rw [smul_smul, smul_smul, mul_inv_cancel₀ hbn.ne', one_smul] at h1
    rw [div_eq_mul_inv]; exact h1.symm
  let t₁ : ℝ := min (1 / 2) (‖b‖ / (2 * ‖a‖))
  let t₂ : ℝ := (‖a‖ / ‖b‖) * t₁
  have ht₁_pos : 0 < t₁ := lt_min (by norm_num) (div_pos hbn (by positivity))
  have ht₁_lt : t₁ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht₂_pos : 0 < t₂ := mul_pos (div_pos han hbn) ht₁_pos
  have ht₂_lt : t₂ < 1 := by
    have h1 : t₁ ≤ ‖b‖ / (2 * ‖a‖) := min_le_right _ _
    have h2 : t₂ ≤ (‖a‖ / ‖b‖) * (‖b‖ / (2 * ‖a‖)) :=
      mul_le_mul_of_nonneg_left h1 (div_nonneg han.le hbn.le)
    have h3 : (‖a‖ / ‖b‖) * (‖b‖ / (2 * ‖a‖)) = 1 / 2 := by field_simp [han.ne', hbn.ne']
    linarith
  have hpt_eq : c + t₁ • a = c + t₂ • b := by
    rw [hb_eq, smul_smul]
    congr 1; congr 1
    dsimp only [t₂]
    field_simp [han.ne', hbn.ne']
  have h1 : c + t₁ • a ∈ openSegment ℝ c (c + a) := by
    refine ⟨1 - t₁, t₁, sub_pos.mpr ht₁_lt, ht₁_pos, sub_add_cancel _ _, ?_⟩
    rw [sub_smul, one_smul, smul_add]; abel
  have h2 : c + t₁ • a ∈ openSegment ℝ c (c + b) := by
    rw [hpt_eq]
    refine ⟨1 - t₂, t₂, sub_pos.mpr ht₂_lt, ht₂_pos, sub_add_cancel _ _, ?_⟩
    rw [sub_smul, one_smul, smul_add]; abel
  exact Set.disjoint_left.mp hdisj h1 h2

/-- Two nonzero rays with distinct unit direction vectors have disjoint open segments from any
common origin `c`. -/
lemma disjoint_openSegment_of_unit_ne {c a b : ℂ}
    (hne : ‖a‖⁻¹ • a ≠ ‖b‖⁻¹ • b) :
    Disjoint (openSegment ℝ c (c + a)) (openSegment ℝ c (c + b)) := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  rcases hp1 with ⟨r1, r2, _, hr2, hr12, h1⟩
  rcases hp2 with ⟨s1, s2, _, hs2, hs12, h2⟩
  have heq1 : p - c = r2 • a := by
    rw [← h1, smul_add, ← add_assoc, ← add_smul, hr12, one_smul, add_sub_cancel_left]
  have heq2 : p - c = s2 • b := by
    rw [← h2, smul_add, ← add_assoc, ← add_smul, hs12, one_smul, add_sub_cancel_left]
  have hr2a : r2 • a = s2 • b := heq1.symm.trans heq2
  have hnorm : r2 * ‖a‖ = s2 * ‖b‖ := by
    have := congrArg norm hr2a
    rwa [norm_smul, norm_smul, Real.norm_of_nonneg hr2.le, Real.norm_of_nonneg hs2.le] at this
  have hunit : ‖a‖⁻¹ • a = ‖b‖⁻¹ • b := by
    have ha_eq : ‖a‖⁻¹ • a = (r2 * ‖a‖)⁻¹ • (r2 • a) := by
      rw [smul_smul, mul_inv, mul_comm r2⁻¹, mul_assoc, inv_mul_cancel₀ hr2.ne', mul_one]
    have hb_eq : ‖b‖⁻¹ • b = (s2 * ‖b‖)⁻¹ • (s2 • b) := by
      rw [smul_smul, mul_inv, mul_comm s2⁻¹, mul_assoc, inv_mul_cancel₀ hs2.ne', mul_one]
    rw [ha_eq, hb_eq, hnorm, hr2a]
  exact hne hunit

/-- Continuous direction families with distinct nonzero unit vectors at `0` produce disjoint open
segments from any shared origin for all sufficiently small `ε > 0`. -/
lemma eventually_disjoint_openSegment_shared_origin {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0) (hunit : ‖f 0‖⁻¹ • f 0 ≠ ‖g 0‖⁻¹ • g 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ c : ℂ, Disjoint (openSegment ℝ c (c + f ε)) (openSegment ℝ c (c + g ε)) := by
  have hcf : ContinuousAt (fun ε ↦ ‖f ε‖⁻¹ • f ε) 0 :=
    ((hf.continuousAt.norm.inv₀ (norm_ne_zero_iff.mpr hf0)).smul hf.continuousAt)
  have hcg : ContinuousAt (fun ε ↦ ‖g ε‖⁻¹ • g ε) 0 :=
    ((hg.continuousAt.norm.inv₀ (norm_ne_zero_iff.mpr hg0)).smul hg.continuousAt)
  have hnhds : {ε : ℝ | ‖f ε‖⁻¹ • f ε - ‖g ε‖⁻¹ • g ε ≠ 0} ∈ 𝓝 (0 : ℝ) :=
    (hcf.sub hcg).preimage_mem_nhds (isOpen_ne.mem_nhds (sub_ne_zero.mpr hunit))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨δ, hδ, fun ε hε0 hεδ c ↦ ?_⟩
  have hmem := hball (Metric.mem_ball.mpr (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0]; exact hεδ))
  exact disjoint_openSegment_of_unit_ne (sub_ne_zero.mp hmem)

/-- Open segments from a shared origin along non-collinear directions are disjoint. -/
lemma disjoint_openSegment_of_cross2D_ne_zero {c a b : ℂ} (h : cross2D a b ≠ 0) :
    Disjoint (openSegment ℝ c (c + a)) (openSegment ℝ c (c + b)) := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  rcases hp1 with ⟨r1, r2, _, hr2, hr12, h1⟩
  rcases hp2 with ⟨s1, s2, _, hs2, hs12, h2⟩
  have heq1 : p - c = r2 • a := by
    rw [← h1, smul_add, ← add_assoc, ← add_smul, hr12, one_smul, add_sub_cancel_left]
  have heq2 : p - c = s2 • b := by
    rw [← h2, smul_add, ← add_assoc, ← add_smul, hs12, one_smul, add_sub_cancel_left]
  have hcr : cross2D (r2 • a) (s2 • b) = 0 := by
    rw [← heq1, ← heq2, cross2D_self]
  rw [cross2D_smul_left, cross2D_smul_right] at hcr
  rcases mul_eq_zero.mp hcr with hr2_0 | hrest
  · linarith
  · rcases mul_eq_zero.mp hrest with hs2_0 | hab
    · linarith
    · exact h hab

/-- Necessary orientation condition for an open segment `a — w₁` and a perturbed open segment
`(a + ε • u) — w₂` (`ε > 0`) to intersect. -/
lemma disjoint_openSegment_xy_ray {a w₁ w₂ u : ℂ} {ε : ℝ} (hε : 0 < ε)
    (h1 : cross2D u (w₁ - a) ≠ 0)
    {p : ℂ} (hp1 : p ∈ openSegment ℝ a w₁) (hp2 : p ∈ openSegment ℝ (a + ε • u) w₂) :
    cross2D (w₁ - a) u * cross2D (w₁ - a) (w₂ - a) < 0 ∧
      0 < cross2D u (w₁ - a) * cross2D u (w₂ - a) := by
  rcases hp1 with ⟨r1, r2, hr1, hr2, hr12, hcomb1⟩
  rcases hp2 with ⟨s1, s2, hs1, hs2, hs12, hcomb2⟩
  have heq1 : p - a = r2 • (w₁ - a) := by
    have : r1 = 1 - r2 := by linarith
    rw [← hcomb1, this, sub_smul, one_smul, smul_sub]; abel
  have heq2 : p - a = (s1 * ε) • u + s2 • (w₂ - a) := by
    have : s1 = 1 - s2 := by linarith
    rw [← hcomb2, smul_add, smul_smul, this, sub_smul, one_smul, smul_sub]; abel
  have hvec : r2 • (w₁ - a) = (s1 * ε) • u + s2 • (w₂ - a) := heq1.symm.trans heq2
  have hcu : r2 * cross2D u (w₁ - a) = s2 * cross2D u (w₂ - a) := by
    have h := congrArg (cross2D u) hvec
    rw [cross2D_smul_right, cross2D_add_right, cross2D_smul_right, cross2D_self, mul_zero,
      zero_add, cross2D_smul_right] at h
    exact h
  have hcr1 : (s1 * ε) * cross2D (w₁ - a) u + s2 * cross2D (w₁ - a) (w₂ - a) = 0 := by
    have h := congrArg (cross2D (w₁ - a)) hvec
    rw [cross2D_smul_right, cross2D_self, mul_zero, cross2D_add_right, cross2D_smul_right,
      cross2D_smul_right] at h
    exact h.symm
  have hprod_u : 0 < cross2D u (w₁ - a) * cross2D u (w₂ - a) := by
    have hsq : 0 < (r2 * cross2D u (w₁ - a)) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hr2.ne' h1)
    have hmul : (r2 * s2) * (cross2D u (w₁ - a) * cross2D u (w₂ - a)) =
        (r2 * cross2D u (w₁ - a)) ^ 2 := by
      have : r2 * cross2D u (w₁ - a) * (s2 * cross2D u (w₂ - a)) =
          (r2 * cross2D u (w₁ - a)) ^ 2 := by rw [← hcu]; ring
      linarith
    have hrs : 0 < r2 * s2 := mul_pos hr2 hs2
    nlinarith
  have hprod_r1 : cross2D (w₁ - a) u * cross2D (w₁ - a) (w₂ - a) < 0 := by
    have hne : cross2D (w₁ - a) u ≠ 0 := by rw [cross2D_skew]; exact neg_ne_zero.mpr h1
    have hsq : 0 < (cross2D (w₁ - a) u) ^ 2 := sq_pos_of_ne_zero hne
    have hs1ε : 0 < s1 * ε := mul_pos hs1 hε
    have hmul : s2 * (cross2D (w₁ - a) u * cross2D (w₁ - a) (w₂ - a)) =
        -(s1 * ε) * (cross2D (w₁ - a) u) ^ 2 := by
      linear_combination cross2D (w₁ - a) u * hcr1
    nlinarith
  exact ⟨hprod_r1, hprod_u⟩

end SegmentDisjointness

section SplitPlanarDrawing

variable {V : Type*}

/-- Perturbed straight-line vertex placement obtained from a drawing of `G / s(x, y)` by keeping
`x` at `D.ν (π x)` and placing `y` at `D.ν (π x) + ε • u`. -/
noncomputable def splitVertexPos [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (D : ConvexDrawing (G.contractEdge s(x, y))) (u : ℂ) (ε : ℝ) : V → ℂ :=
  Function.update (fun v : V ↦ D.ν (contractProj s(x, y) v)) y
    (D.ν (contractProj s(x, y) x) + ε • u)

lemma splitVertexPos_y [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (D : ConvexDrawing (G.contractEdge s(x, y))) (u : ℂ) (ε : ℝ) :
    splitVertexPos D u ε y = D.ν (contractProj s(x, y) x) + ε • u :=
  Function.update_self _ _ _

lemma splitVertexPos_of_ne [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (D : ConvexDrawing (G.contractEdge s(x, y))) (u : ℂ) (ε : ℝ) {v : V} (hv : v ≠ y) :
    splitVertexPos D u ε v = D.ν (contractProj s(x, y) v) :=
  Function.update_of_ne hv _ _

private lemma contractProj_eq_z_iff {x y v : V} :
    contractProj s(x, y) v = contractProj s(x, y) x ↔ v = x ∨ v = y := by
  rw [contractProj_eq_iff, Sym2.eq_iff]
  constructor
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, _⟩)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

private lemma contractProj_adj_of_ne_edge {G : SimpleGraph V} {x y a b : V}
    (hab : G.Adj a b) (hne : s(a, b) ≠ s(x, y)) :
    (G.contractEdge s(x, y)).Adj (contractProj s(x, y) a) (contractProj s(x, y) b) := by
  rw [contractEdge_adj_iff]
  refine ⟨?_, a, b, hab, rfl, rfl⟩
  intro heq
  rw [contractProj_eq_iff] at heq
  rcases heq with rfl | hs
  · exact hab.ne rfl
  · exact hne hs

private lemma contractProj_ne_of_ne_y {x y a b : V} (ha : a ≠ y) (hb : b ≠ y) (hab : a ≠ b) :
    contractProj s(x, y) a ≠ contractProj s(x, y) b := by
  intro heq
  rw [contractProj_eq_iff] at heq
  rcases heq with rfl | hs
  · exact hab rfl
  · rcases Sym2.eq_iff.mp hs with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact hb rfl
    · exact ha rfl

private lemma eventually_vertex_notMem_openSegment_split [DecidableEq V] {G : SimpleGraph V}
    {x y : V} (hxy : G.Adj x y) (D : ConvexDrawing (G.contractEdge s(x, y)))
    {u : ℂ}
    (hcross_u : ∀ v : V, v ≠ x → v ≠ y → (G.Adj x v ∨ G.Adj y v) →
      cross2D u (D.ν (contractProj s(x, y) v) - D.ν (contractProj s(x, y) x)) ≠ 0)
    (a b w : V) (hab : G.Adj a b) (hwa : w ≠ a) (hwb : w ≠ b) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      splitVertexPos D u ε w ∉ openSegment ℝ (splitVertexPos D u ε a) (splitVertexPos D u ε b) := by
  let π := contractProj s(x, y)
  let z := π x
  have hπy : π y = z := contractProj_eq_z_iff.mpr (Or.inr rfl)
  have hxy_ne : x ≠ y := hxy.ne
  have hνe_y : ∀ ε, splitVertexPos D u ε y = D.ν z + ε • u := splitVertexPos_y D u
  have hνe_ne : ∀ ε {v}, v ≠ y → splitVertexPos D u ε v = D.ν (π v) := fun ε {_} hv ↦
    splitVertexPos_of_ne D u ε hv
  have hνe_x : ∀ ε, splitVertexPos D u ε x = D.ν z := fun ε ↦ hνe_ne ε hxy_ne
  by_cases hab_xy : s(a, b) = s(x, y)
  · have hwx : w ≠ x := fun h ↦ by
      rcases Sym2.eq_iff.mp hab_xy with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
      · exact hwa (h.trans ha'.symm)
      · exact hwb (h.trans hb'.symm)
    have hwy : w ≠ y := fun h ↦ by
      rcases Sym2.eq_iff.mp hab_xy with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
      · exact hwb (h.trans hb'.symm)
      · exact hwa (h.trans ha'.symm)
    have hπw_ne : π w ≠ z := fun h ↦ (contractProj_eq_z_iff.mp h).elim hwx hwy
    have hnot : D.ν z ∉ segment ℝ (D.ν (π w)) (D.ν (π w)) := by
      rw [segment_same, Set.mem_singleton_iff]
      exact D.planar.injective_vertex.ne hπw_ne.symm
    obtain ⟨ε₀, hε₀, hdisj⟩ := eventually_disjoint_new_edge_segment (u := u) hnot
    refine ⟨ε₀, hε₀, fun ε h0 hlt hmem ↦ ?_⟩
    rw [hνe_ne ε hwy] at hmem
    have hseg : D.ν (π w) ∈ segment ℝ (D.ν z) (D.ν z + ε • u) := by
      rcases Sym2.eq_iff.mp hab_xy with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
      · rw [ha', hb', hνe_x, hνe_y] at hmem; exact openSegment_subset_segment ℝ _ _ hmem
      · rw [ha', hb', hνe_x, hνe_y, openSegment_symm] at hmem
        exact openSegment_subset_segment ℝ _ _ hmem
    exact Set.disjoint_left.mp (hdisj ε h0 hlt) hseg (left_mem_segment ℝ _ _)
  · have hadj_c : (G.contractEdge s(x, y)).Adj (π a) (π b) :=
      contractProj_adj_of_ne_edge hab hab_xy
    by_cases hy_in : y = a ∨ y = b
    · have hcase_yv : ∀ v : V, G.Adj y v → v ≠ x → v ≠ y → w ≠ y → w ≠ v →
          ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
            splitVertexPos D u ε w ∉
              openSegment ℝ (splitVertexPos D u ε y) (splitVertexPos D u ε v) := by
        intro v hyv hvx hvy hwy hwv
        by_cases hwx : w = x
        · refine ⟨1, zero_lt_one, fun ε hε _ hmem ↦ ?_⟩
          rw [hwx, hνe_x, hνe_y, hνe_ne ε hvy] at hmem
          rcases hmem with ⟨r1, r2, hr1, hr2, hr12, hcomb⟩
          have h1 : (-r1 * ε) • u = r2 • (D.ν (π v) - D.ν z) := by
            have hr1' : r1 = 1 - r2 := by linarith
            have h2 : r1 • (D.ν z + ε • u) + r2 • D.ν (π v) - D.ν z =
                (r1 * ε) • u + r2 • (D.ν (π v) - D.ν z) := by
              rw [smul_add, smul_smul, hr1', sub_smul, one_smul, smul_sub]; abel
            have h3 : (r1 * ε) • u + r2 • (D.ν (π v) - D.ν z) = 0 := by
              rw [← h2, hcomb, sub_self]
            rw [neg_mul, neg_smul]; exact (eq_neg_of_add_eq_zero_right h3).symm
          have hcr := congrArg (cross2D u) h1
          rw [cross2D_smul_right, cross2D_self, mul_zero, cross2D_smul_right] at hcr
          exact hcross_u v hvx hvy (Or.inr hyv) ((mul_eq_zero.mp hcr.symm).resolve_left hr2.ne')
        · have hπw_ne_z : π w ≠ z := fun h ↦ (contractProj_eq_z_iff.mp h).elim hwx hwy
          have hπw_ne_v : π w ≠ π v := contractProj_ne_of_ne_y hwy hvy hwv
          have hadj_zv : (G.contractEdge s(x, y)).Adj z (π v) := by
            rw [← hπy]
            exact contractProj_adj_of_ne_edge hyv (fun h ↦ by
              rcases Sym2.eq_iff.mp h with ⟨hyx, _⟩ | ⟨_, hvx'⟩
              · exact hxy_ne hyx.symm
              · exact hvx hvx')
          have hnot : D.ν (π w) ∉ segment ℝ (D.ν z) (D.ν (π v)) := by
            rw [← segment_range_eq_segment]
            exact D.planar.vertex_notMem_range hadj_zv hπw_ne_z hπw_ne_v
          have hdisj0 : Disjoint (segment ℝ (D.ν z) (D.ν (π v)))
              (segment ℝ (D.ν (π w)) (D.ν (π w))) := by
            rw [segment_same, Set.disjoint_singleton_right]; exact hnot
          obtain ⟨ε₀, hε₀, hdisj⟩ :=
            eventually_disjoint_closed_segments_perturb_left (u := u) hdisj0
          refine ⟨ε₀, hε₀, fun ε h0 hlt hmem ↦ ?_⟩
          rw [hνe_y, hνe_ne ε hvy, hνe_ne ε hwy] at hmem
          exact Set.disjoint_left.mp (hdisj ε h0 hlt) (openSegment_subset_segment ℝ _ _ hmem)
            (left_mem_segment ℝ _ _)
      rcases hy_in with hy_a | hy_b
      · have hbx : b ≠ x := fun h ↦ hab_xy (by rw [← hy_a, h, Sym2.eq_swap])
        obtain ⟨ε₀, hε₀, hprop⟩ :=
          hcase_yv b (hy_a ▸ hab) hbx (hy_a ▸ hab.ne.symm) (hy_a ▸ hwa) hwb
        exact ⟨ε₀, hε₀, fun ε h0 hlt ↦ by
          rw [congrArg (splitVertexPos D u ε) hy_a.symm]; exact hprop ε h0 hlt⟩
      · have hax : a ≠ x := fun h ↦ hab_xy (by rw [← hy_b, h])
        obtain ⟨ε₀, hε₀, hprop⟩ :=
          hcase_yv a (hy_b ▸ hab.symm) hax (hy_b ▸ hab.ne) (hy_b ▸ hwb) hwa
        exact ⟨ε₀, hε₀, fun ε h0 hlt hmem ↦ by
          rw [congrArg (splitVertexPos D u ε) hy_b.symm, openSegment_symm] at hmem
          exact hprop ε h0 hlt hmem⟩
    · push Not at hy_in
      rcases hy_in with ⟨hya, hyb⟩
      by_cases hwy : w = y
      · by_cases hx_in : x = a ∨ x = b
        · refine ⟨1, zero_lt_one, fun ε _ _ hmem ↦ ?_⟩
          rw [hwy, hνe_y, hνe_ne ε (Ne.symm hya), hνe_ne ε (Ne.symm hyb)] at hmem
          have hcase_xv : ∀ v : V, G.Adj x v → v ≠ x → v ≠ y →
              D.ν z + ε • u ∉ openSegment ℝ (D.ν z) (D.ν (π v)) := by
            intro v hxv hvx hvy hm
            rcases hm with ⟨r1, r2, _, hr2, hr12, hcomb⟩
            have h1 : ε • u = r2 • (D.ν (π v) - D.ν z) := by
              have hr1' : r1 = 1 - r2 := by linarith
              have : r1 • D.ν z + r2 • D.ν (π v) - D.ν z = r2 • (D.ν (π v) - D.ν z) := by
                rw [hr1', sub_smul, one_smul, smul_sub]; abel
              rw [← this, hcomb, add_sub_cancel_left]
            have hcr := congrArg (cross2D u) h1
            rw [cross2D_smul_right, cross2D_self, mul_zero, cross2D_smul_right] at hcr
            exact hcross_u v hvx hvy (Or.inl hxv) ((mul_eq_zero.mp hcr.symm).resolve_left hr2.ne')
          rcases hx_in with hx_a | hx_b
          · exact hcase_xv b (hx_a ▸ hab) (hx_a ▸ hab.ne.symm) (Ne.symm hyb)
              (by rwa [← hx_a] at hmem)
          · rw [← hx_b, openSegment_symm] at hmem
            exact hcase_xv a (hx_b ▸ hab.symm) (hx_b ▸ hab.ne) (Ne.symm hya) hmem
        · push Not at hx_in
          have hz_ne_a : z ≠ π a := fun h ↦
            (contractProj_eq_z_iff.mp h.symm).elim (Ne.symm hx_in.1) (Ne.symm hya)
          have hz_ne_b : z ≠ π b := fun h ↦
            (contractProj_eq_z_iff.mp h.symm).elim (Ne.symm hx_in.2) (Ne.symm hyb)
          have hz_not : D.ν z ∉ segment ℝ (D.ν (π a)) (D.ν (π b)) := by
            rw [← segment_range_eq_segment]
            exact D.planar.vertex_notMem_range hadj_c hz_ne_a hz_ne_b
          obtain ⟨ε₀, hε₀, hdisj⟩ := eventually_disjoint_new_edge_segment (u := u) hz_not
          refine ⟨ε₀, hε₀, fun ε h0 hlt hmem ↦ ?_⟩
          rw [hwy, hνe_y, hνe_ne ε (Ne.symm hya), hνe_ne ε (Ne.symm hyb)] at hmem
          exact Set.disjoint_left.mp (hdisj ε h0 hlt) (right_mem_segment ℝ _ _)
            (openSegment_subset_segment ℝ _ _ hmem)
      · refine ⟨1, zero_lt_one, fun ε _ _ hmem ↦ ?_⟩
        rw [hνe_ne ε hwy, hνe_ne ε (Ne.symm hya), hνe_ne ε (Ne.symm hyb)] at hmem
        rw [← segment_image_Ioo_eq_openSegment] at hmem
        exact D.planar.vertex_notMem_image_Ioo hadj_c (π w) hmem

private lemma eventually_disjoint_edge_new_split [DecidableEq V] {G : SimpleGraph V}
    {x y : V} (hxy : G.Adj x y) (D : ConvexDrawing (G.contractEdge s(x, y)))
    {u : ℂ}
    (hcross_u : ∀ v : V, v ≠ x → v ≠ y → (G.Adj x v ∨ G.Adj y v) →
      cross2D u (D.ν (contractProj s(x, y) v) - D.ν (contractProj s(x, y) x)) ≠ 0)
    (c d : V) (hcd : G.Adj c d) (hne : s(c, d) ≠ s(x, y)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      Disjoint (openSegment ℝ (splitVertexPos D u ε x) (splitVertexPos D u ε y))
        (openSegment ℝ (splitVertexPos D u ε c) (splitVertexPos D u ε d)) := by
  let π := contractProj s(x, y)
  let z := π x
  have hxy_ne : x ≠ y := hxy.ne
  have hνe_y : ∀ ε, splitVertexPos D u ε y = D.ν z + ε • u := splitVertexPos_y D u
  have hνe_ne : ∀ ε {v}, v ≠ y → splitVertexPos D u ε v = D.ν (π v) := fun ε {_} hv ↦
    splitVertexPos_of_ne D u ε hv
  have hνe_x : ∀ ε, splitVertexPos D u ε x = D.ν z := fun ε ↦ hνe_ne ε hxy_ne
  have hcase_x : ∀ v : V, G.Adj x v → v ≠ x → v ≠ y →
      ∀ ε : ℝ, 0 < ε → Disjoint (openSegment ℝ (splitVertexPos D u ε x) (splitVertexPos D u ε y))
        (openSegment ℝ (splitVertexPos D u ε x) (splitVertexPos D u ε v)) := by
    intro v hxv hvx hvy ε hε
    rw [hνe_x, hνe_y, hνe_ne ε hvy]
    have hrew : openSegment ℝ (D.ν z) (D.ν (π v)) =
        openSegment ℝ (D.ν z) (D.ν z + (D.ν (π v) - D.ν z)) := by
      congr 1; abel
    rw [hrew]
    refine disjoint_openSegment_of_cross2D_ne_zero ?_
    rw [cross2D_smul_left]
    exact mul_ne_zero hε.ne' (hcross_u v hvx hvy (Or.inl hxv))
  have hcase_y : ∀ v : V, G.Adj y v → v ≠ x → v ≠ y →
      ∀ ε : ℝ, 0 < ε → Disjoint (openSegment ℝ (splitVertexPos D u ε x) (splitVertexPos D u ε y))
        (openSegment ℝ (splitVertexPos D u ε y) (splitVertexPos D u ε v)) := by
    intro v hyv hvx hvy ε hε
    rw [openSegment_symm ℝ (splitVertexPos D u ε x) (splitVertexPos D u ε y),
      hνe_x, hνe_y, hνe_ne ε hvy]
    have hrew1 : openSegment ℝ (D.ν z + ε • u) (D.ν z) =
        openSegment ℝ (D.ν z + ε • u) ((D.ν z + ε • u) + ((-ε) • u)) := by
      congr 1; rw [neg_smul]; abel
    have hrew2 : openSegment ℝ (D.ν z + ε • u) (D.ν (π v)) =
        openSegment ℝ (D.ν z + ε • u) ((D.ν z + ε • u) + (D.ν (π v) - D.ν z - ε • u)) := by
      congr 1; abel
    rw [hrew1, hrew2]
    refine disjoint_openSegment_of_cross2D_ne_zero ?_
    rw [cross2D_sub_right, cross2D_smul_left, cross2D_smul_left, cross2D_smul_right,
      cross2D_self, mul_zero, mul_zero, sub_zero]
    exact mul_ne_zero (neg_ne_zero.mpr hε.ne') (hcross_u v hvx hvy (Or.inr hyv))
  by_cases hcx : c = x
  · have hdy : d ≠ y := fun h ↦ hne (by rw [hcx, h])
    exact ⟨1, zero_lt_one, fun ε hε _ ↦ by
      rw [hcx]; exact hcase_x d (hcx ▸ hcd) (hcx ▸ hcd.ne.symm) hdy ε hε⟩
  · by_cases hdx : d = x
    · have hcy : c ≠ y := fun h ↦ hne (by rw [hdx, h, Sym2.eq_swap])
      exact ⟨1, zero_lt_one, fun ε hε _ ↦ by
        rw [hdx, openSegment_symm ℝ (splitVertexPos D u ε c) (splitVertexPos D u ε x)]
        exact hcase_x c (hdx ▸ hcd.symm) (hdx ▸ hcd.ne) hcy ε hε⟩
    · by_cases hcy : c = y
      · exact ⟨1, zero_lt_one, fun ε hε _ ↦ by
          rw [hcy]; exact hcase_y d (hcy ▸ hcd) hdx (hcy ▸ hcd.ne.symm) ε hε⟩
      · by_cases hdy : d = y
        · exact ⟨1, zero_lt_one, fun ε hε _ ↦ by
            rw [hdy, openSegment_symm ℝ (splitVertexPos D u ε c) (splitVertexPos D u ε y)]
            exact hcase_y c (hdy ▸ hcd.symm) hcx (hdy ▸ hcd.ne) ε hε⟩
        · have hadj_c := contractProj_adj_of_ne_edge hcd hne
          have hzc : z ≠ π c := fun h ↦ (contractProj_eq_z_iff.mp h.symm).elim hcx hcy
          have hzd : z ≠ π d := fun h ↦ (contractProj_eq_z_iff.mp h.symm).elim hdx hdy
          have hnot : D.ν z ∉ segment ℝ (D.ν (π c)) (D.ν (π d)) := by
            rw [← segment_range_eq_segment]
            exact D.planar.vertex_notMem_range hadj_c hzc hzd
          obtain ⟨ε₀, hε₀, hdisj⟩ := eventually_disjoint_new_edge_segment (u := u) hnot
          refine ⟨ε₀, hε₀, fun ε h0 hlt ↦ ?_⟩
          rw [hνe_x, hνe_y, hνe_ne ε hcy, hνe_ne ε hdy]
          exact (hdisj ε h0 hlt).mono (openSegment_subset_segment ℝ _ _)
            (openSegment_subset_segment ℝ _ _)

private lemma eventually_disjoint_yv_edge_split [DecidableEq V] {G : SimpleGraph V}
    {x y : V} (hxy : G.Adj x y) (D : ConvexDrawing (G.contractEdge s(x, y)))
    {u : ℂ}
    (hcross_u : ∀ v : V, v ≠ x → v ≠ y → (G.Adj x v ∨ G.Adj y v) →
      cross2D u (D.ν (contractProj s(x, y) v) - D.ν (contractProj s(x, y) x)) ≠ 0)
    (hno_cross : ∀ v₁ v₂ : V, v₁ ≠ x → v₁ ≠ y → v₂ ≠ x → v₂ ≠ y → v₁ ≠ v₂ →
      G.Adj x v₁ → G.Adj y v₂ →
      ¬ (cross2D (D.ν (contractProj s(x, y) v₁) - D.ν (contractProj s(x, y) x)) u *
           cross2D (D.ν (contractProj s(x, y) v₁) - D.ν (contractProj s(x, y) x))
             (D.ν (contractProj s(x, y) v₂) - D.ν (contractProj s(x, y) x)) < 0 ∧
         0 < cross2D u (D.ν (contractProj s(x, y) v₁) - D.ν (contractProj s(x, y) x)) *
           cross2D u (D.ν (contractProj s(x, y) v₂) - D.ν (contractProj s(x, y) x))))
    (v₁ c d : V) (hyv₁ : G.Adj y v₁) (hv₁x : v₁ ≠ x) (hv₁y : v₁ ≠ y)
    (hcd : G.Adj c d) (hcy : c ≠ y) (hdy : d ≠ y) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      Disjoint (openSegment ℝ (splitVertexPos D u ε y) (splitVertexPos D u ε v₁))
        (openSegment ℝ (splitVertexPos D u ε c) (splitVertexPos D u ε d)) := by
  let π := contractProj s(x, y)
  let z := π x
  have hπy : π y = z := contractProj_eq_z_iff.mpr (Or.inr rfl)
  have hxy_ne : x ≠ y := hxy.ne
  have hνe_y : ∀ ε, splitVertexPos D u ε y = D.ν z + ε • u := splitVertexPos_y D u
  have hνe_ne : ∀ ε {v}, v ≠ y → splitVertexPos D u ε v = D.ν (π v) := fun ε {_} hv ↦
    splitVertexPos_of_ne D u ε hv
  have hadj_zv₁ : (G.contractEdge s(x, y)).Adj z (π v₁) := by
    rw [← hπy]
    exact contractProj_adj_of_ne_edge hyv₁ (fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨hyx, _⟩ | ⟨_, hvx'⟩
      · exact hxy_ne hyx.symm
      · exact hv₁x hvx')
  have hcd_ne_xy : s(c, d) ≠ s(x, y) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, hdy'⟩ | ⟨hcy', _⟩
    · exact hdy hdy'
    · exact hcy hcy'
  have hadj_cd : (G.contractEdge s(x, y)).Adj (π c) (π d) :=
    contractProj_adj_of_ne_edge hcd hcd_ne_xy
  have hcase_xv : ∀ v₂ : V, G.Adj x v₂ → v₂ ≠ x → v₂ ≠ y →
      ∀ ε : ℝ, 0 < ε →
        Disjoint (openSegment ℝ (splitVertexPos D u ε y) (splitVertexPos D u ε v₁))
          (openSegment ℝ (splitVertexPos D u ε x) (splitVertexPos D u ε v₂)) := by
    intro v₂ hxv₂ hv₂x hv₂y ε hε
    rw [hνe_y, hνe_ne ε hv₁y, hνe_ne ε hxy_ne, hνe_ne ε hv₂y]
    by_cases hv : v₁ = v₂
    · subst hv
      rw [openSegment_symm ℝ (D.ν z + ε • u) (D.ν (π v₁)),
        openSegment_symm ℝ (D.ν z) (D.ν (π v₁))]
      have h1 : openSegment ℝ (D.ν (π v₁)) (D.ν z + ε • u) =
          openSegment ℝ (D.ν (π v₁)) (D.ν (π v₁) + (D.ν z - D.ν (π v₁) + ε • u)) := by
        congr 1; abel
      have h2 : openSegment ℝ (D.ν (π v₁)) (D.ν z) =
          openSegment ℝ (D.ν (π v₁)) (D.ν (π v₁) + (D.ν z - D.ν (π v₁))) := by
        congr 1; abel
      rw [h1, h2]
      refine disjoint_openSegment_of_cross2D_ne_zero ?_
      rw [cross2D_add_left, cross2D_self, zero_add, cross2D_smul_left,
        show D.ν z - D.ν (π v₁) = -(D.ν (π v₁) - D.ν z) by abel, cross2D_neg_right, mul_neg]
      exact neg_ne_zero.mpr (mul_ne_zero hε.ne' (hcross_u v₁ hv₁x hv₁y (Or.inr hyv₁)))
    · rw [Set.disjoint_left]
      intro p hp1 hp2
      exact hno_cross v₂ v₁ hv₂x hv₂y hv₁x hv₁y (Ne.symm hv) hxv₂ hyv₁
        (disjoint_openSegment_xy_ray hε (hcross_u v₂ hv₂x hv₂y (Or.inl hxv₂)) hp2 hp1)
  by_cases hcx : c = x
  · exact ⟨1, zero_lt_one, fun ε hε _ ↦ by
      rw [congrArg (splitVertexPos D u ε) hcx]
      exact hcase_xv d (hcx ▸ hcd) (hcx ▸ hcd.ne.symm) hdy ε hε⟩
  · by_cases hdx : d = x
    · exact ⟨1, zero_lt_one, fun ε hε _ ↦ by
        rw [congrArg (splitVertexPos D u ε) hdx,
          openSegment_symm ℝ (splitVertexPos D u ε c) (splitVertexPos D u ε x)]
        exact hcase_xv c (hdx ▸ hcd.symm) (hdx ▸ hcd.ne) hcy ε hε⟩
    · have hcase_shared_v₁ : ∀ w : V, G.Adj v₁ w → w ≠ x → w ≠ y → w ≠ v₁ →
          ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
            Disjoint (openSegment ℝ (splitVertexPos D u ε y) (splitVertexPos D u ε v₁))
              (openSegment ℝ (splitVertexPos D u ε v₁) (splitVertexPos D u ε w)) := by
        intro w hv₁w hwx hwy hwv₁
        have hadj_v₁w : (G.contractEdge s(x, y)).Adj (π v₁) (π w) :=
          contractProj_adj_of_ne_edge hv₁w (fun h ↦ by
            rcases Sym2.eq_iff.mp h with ⟨_, hwy'⟩ | ⟨hv₁y', _⟩
            · exact hwy hwy'
            · exact hv₁y hv₁y')
        have hπw_ne_z : π w ≠ z := fun h ↦ (contractProj_eq_z_iff.mp h).elim hwx hwy
        have hsne : s(π v₁, z) ≠ s(π v₁, π w) := fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨_, heq⟩ | ⟨_, heq⟩
          · exact hπw_ne_z heq.symm
          · exact hadj_zv₁.ne heq
        have hdisj0 : Disjoint (openSegment ℝ (D.ν (π v₁)) (D.ν z))
            (openSegment ℝ (D.ν (π v₁)) (D.ν (π w))) := by
          rw [← segment_image_Ioo_eq_openSegment, ← segment_image_Ioo_eq_openSegment]
          exact D.planar.disjoint_image_Ioo hadj_zv₁.symm hadj_v₁w hsne
        have hdisj0' : Disjoint (openSegment ℝ (D.ν (π v₁)) (D.ν (π v₁) + (D.ν z - D.ν (π v₁))))
            (openSegment ℝ (D.ν (π v₁)) (D.ν (π v₁) + (D.ν (π w) - D.ν (π v₁)))) := by
          simpa only [add_sub_cancel] using hdisj0
        have hunit := unit_ne_of_disjoint_openSegment
          (sub_ne_zero.mpr (D.planar.injective_vertex.ne hadj_zv₁.ne))
          (sub_ne_zero.mpr (D.planar.injective_vertex.ne hadj_v₁w.ne.symm)) hdisj0'
        obtain ⟨ε₀, hε₀, hprop⟩ := eventually_disjoint_openSegment_shared_origin
          (f := fun ε ↦ D.ν z + ε • u - D.ν (π v₁)) (g := fun _ ↦ D.ν (π w) - D.ν (π v₁))
          (by fun_prop) continuous_const
          (by simpa using sub_ne_zero.mpr (D.planar.injective_vertex.ne hadj_zv₁.ne))
          (sub_ne_zero.mpr (D.planar.injective_vertex.ne hadj_v₁w.ne.symm))
          (by simpa using hunit)
        refine ⟨ε₀, hε₀, fun ε h0 hlt ↦ ?_⟩
        rw [hνe_y, hνe_ne ε hv₁y, hνe_ne ε hwy,
          openSegment_symm ℝ (D.ν z + ε • u) (D.ν (π v₁))]
        simpa only [add_sub_cancel] using hprop ε h0 hlt (D.ν (π v₁))
      by_cases hcv₁ : c = v₁
      · exact hcv₁ ▸ hcase_shared_v₁ d (hcv₁ ▸ hcd) hdx hdy (hcv₁ ▸ hcd.ne.symm)
      · by_cases hdv₁ : d = v₁
        · obtain ⟨ε₀, hε₀, hprop⟩ := hcase_shared_v₁ c (hdv₁ ▸ hcd.symm) hcx hcy (hdv₁ ▸ hcd.ne)
          exact ⟨ε₀, hε₀, fun ε h0 hlt ↦ by
            rw [hdv₁, openSegment_symm ℝ (splitVertexPos D u ε c) (splitVertexPos D u ε v₁)]
            exact hprop ε h0 hlt⟩
        · have hsne : s(z, π v₁) ≠ s(π c, π d) := fun h ↦ by
            rcases Sym2.eq_iff.mp h with ⟨heq, _⟩ | ⟨heq, _⟩
            · exact (contractProj_eq_z_iff.mp heq.symm).elim hcx hcy
            · exact (contractProj_eq_z_iff.mp heq.symm).elim hdx hdy
          have hdisj0 : Disjoint (segment ℝ (D.ν z) (D.ν (π v₁)))
              (segment ℝ (D.ν (π c)) (D.ν (π d))) := by
            rw [← segment_range_eq_segment, ← segment_range_eq_segment, Set.disjoint_left]
            intro p hp1 hp2
            obtain ⟨h1, h2⟩ := D.planar.endpoints_of_mem_inter_range hadj_zv₁ hadj_cd hsne hp1 hp2
            rcases h1 with rfl | rfl <;> rcases h2 with heq | heq
            · exact (contractProj_eq_z_iff.mp (D.planar.injective_vertex heq).symm).elim hcx hcy
            · exact (contractProj_eq_z_iff.mp (D.planar.injective_vertex heq).symm).elim hdx hdy
            · exact hcv₁ (by_contra fun hne ↦ contractProj_ne_of_ne_y hcy hv₁y hne
                (D.planar.injective_vertex heq.symm))
            · exact hdv₁ (by_contra fun hne ↦ contractProj_ne_of_ne_y hdy hv₁y hne
                (D.planar.injective_vertex heq.symm))
          obtain ⟨ε₀, hε₀, hdisj⟩ :=
            eventually_disjoint_closed_segments_perturb_left (u := u) hdisj0
          refine ⟨ε₀, hε₀, fun ε h0 hlt ↦ ?_⟩
          rw [hνe_y, hνe_ne ε hv₁y, hνe_ne ε hcy, hνe_ne ε hdy]
          exact (hdisj ε h0 hlt).mono (openSegment_subset_segment ℝ _ _)
            (openSegment_subset_segment ℝ _ _)

private lemma eventually_disjoint_edges_split [DecidableEq V] {G : SimpleGraph V}
    {x y : V} (hxy : G.Adj x y) (D : ConvexDrawing (G.contractEdge s(x, y)))
    {u : ℂ}
    (hcross_u : ∀ v : V, v ≠ x → v ≠ y → (G.Adj x v ∨ G.Adj y v) →
      cross2D u (D.ν (contractProj s(x, y) v) - D.ν (contractProj s(x, y) x)) ≠ 0)
    (hno_cross : ∀ v₁ v₂ : V, v₁ ≠ x → v₁ ≠ y → v₂ ≠ x → v₂ ≠ y → v₁ ≠ v₂ →
      G.Adj x v₁ → G.Adj y v₂ →
      ¬ (cross2D (D.ν (contractProj s(x, y) v₁) - D.ν (contractProj s(x, y) x)) u *
           cross2D (D.ν (contractProj s(x, y) v₁) - D.ν (contractProj s(x, y) x))
             (D.ν (contractProj s(x, y) v₂) - D.ν (contractProj s(x, y) x)) < 0 ∧
         0 < cross2D u (D.ν (contractProj s(x, y) v₁) - D.ν (contractProj s(x, y) x)) *
           cross2D u (D.ν (contractProj s(x, y) v₂) - D.ν (contractProj s(x, y) x))))
    (a b c d : V) (hab : G.Adj a b) (hcd : G.Adj c d) (hne : s(a, b) ≠ s(c, d)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      Disjoint (openSegment ℝ (splitVertexPos D u ε a) (splitVertexPos D u ε b))
        (openSegment ℝ (splitVertexPos D u ε c) (splitVertexPos D u ε d)) := by
  let π := contractProj s(x, y)
  let z := π x
  have hπy : π y = z := contractProj_eq_z_iff.mpr (Or.inr rfl)
  have hνe_y : ∀ ε, splitVertexPos D u ε y = D.ν z + ε • u := splitVertexPos_y D u
  have hνe_ne : ∀ ε {v}, v ≠ y → splitVertexPos D u ε v = D.ν (π v) := fun ε {_} hv ↦
    splitVertexPos_of_ne D u ε hv
  by_cases hab_xy : s(a, b) = s(x, y)
  · obtain ⟨ε₀, hε₀, hprop⟩ :=
      eventually_disjoint_edge_new_split hxy D hcross_u c d hcd (hab_xy ▸ hne.symm)
    refine ⟨ε₀, hε₀, fun ε h0 hlt ↦ ?_⟩
    rcases Sym2.eq_iff.mp hab_xy with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    · rw [congrArg (splitVertexPos D u ε) ha', congrArg (splitVertexPos D u ε) hb']
      exact hprop ε h0 hlt
    · rw [congrArg (splitVertexPos D u ε) ha', congrArg (splitVertexPos D u ε) hb',
        openSegment_symm ℝ (splitVertexPos D u ε y) (splitVertexPos D u ε x)]
      exact hprop ε h0 hlt
  · by_cases hcd_xy : s(c, d) = s(x, y)
    · obtain ⟨ε₀, hε₀, hprop⟩ :=
        eventually_disjoint_edge_new_split hxy D hcross_u a b hab (hcd_xy ▸ hne)
      refine ⟨ε₀, hε₀, fun ε h0 hlt ↦ ?_⟩
      rcases Sym2.eq_iff.mp hcd_xy with ⟨hc', hd'⟩ | ⟨hc', hd'⟩
      · rw [congrArg (splitVertexPos D u ε) hc', congrArg (splitVertexPos D u ε) hd']
        exact (hprop ε h0 hlt).symm
      · rw [congrArg (splitVertexPos D u ε) hc', congrArg (splitVertexPos D u ε) hd',
          openSegment_symm ℝ (splitVertexPos D u ε y) (splitVertexPos D u ε x)]
        exact (hprop ε h0 hlt).symm
    · have hcase_yy : ∀ v₁ v₂ : V, G.Adj y v₁ → G.Adj y v₂ →
          v₁ ≠ x → v₁ ≠ y → v₂ ≠ x → v₂ ≠ y → v₁ ≠ v₂ →
          ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
            Disjoint (openSegment ℝ (splitVertexPos D u ε y) (splitVertexPos D u ε v₁))
              (openSegment ℝ (splitVertexPos D u ε y) (splitVertexPos D u ε v₂)) := by
        intro v₁ v₂ hyv₁ hyv₂ hv₁x hv₁y hv₂x hv₂y hv₁₂
        have hadj1 : (G.contractEdge s(x, y)).Adj z (π v₁) := by
          rw [← hπy]; exact contractProj_adj_of_ne_edge hyv₁ (fun h ↦ by
            rcases Sym2.eq_iff.mp h with ⟨hyx, _⟩ | ⟨_, hvx'⟩
            · exact hxy.ne hyx.symm
            · exact hv₁x hvx')
        have hadj2 : (G.contractEdge s(x, y)).Adj z (π v₂) := by
          rw [← hπy]; exact contractProj_adj_of_ne_edge hyv₂ (fun h ↦ by
            rcases Sym2.eq_iff.mp h with ⟨hyx, _⟩ | ⟨_, hvx'⟩
            · exact hxy.ne hyx.symm
            · exact hv₂x hvx')
        have hsne : s(z, π v₁) ≠ s(z, π v₂) := fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨_, heq⟩ | ⟨heq, _⟩
          · exact contractProj_ne_of_ne_y hv₁y hv₂y hv₁₂ heq
          · exact hadj2.ne heq
        have hdisj0 : Disjoint (openSegment ℝ (D.ν z) (D.ν (π v₁)))
            (openSegment ℝ (D.ν z) (D.ν (π v₂))) := by
          rw [← segment_image_Ioo_eq_openSegment, ← segment_image_Ioo_eq_openSegment]
          exact D.planar.disjoint_image_Ioo hadj1 hadj2 hsne
        have hdisj0' : Disjoint (openSegment ℝ (D.ν z) (D.ν z + (D.ν (π v₁) - D.ν z)))
            (openSegment ℝ (D.ν z) (D.ν z + (D.ν (π v₂) - D.ν z))) := by
          simpa only [add_sub_cancel] using hdisj0
        have hunit := unit_ne_of_disjoint_openSegment
          (sub_ne_zero.mpr (D.planar.injective_vertex.ne hadj1.ne.symm))
          (sub_ne_zero.mpr (D.planar.injective_vertex.ne hadj2.ne.symm)) hdisj0'
        obtain ⟨ε₀, hε₀, hprop⟩ := eventually_disjoint_openSegment_shared_origin
          (f := fun ε ↦ D.ν (π v₁) - (D.ν z + ε • u))
          (g := fun ε ↦ D.ν (π v₂) - (D.ν z + ε • u))
          (by fun_prop) (by fun_prop)
          (by simpa using sub_ne_zero.mpr (D.planar.injective_vertex.ne hadj1.ne.symm))
          (by simpa using sub_ne_zero.mpr (D.planar.injective_vertex.ne hadj2.ne.symm))
          (by simpa using hunit)
        refine ⟨ε₀, hε₀, fun ε h0 hlt ↦ ?_⟩
        rw [hνe_y, hνe_ne ε hv₁y, hνe_ne ε hv₂y]
        simpa only [add_sub_cancel] using hprop ε h0 hlt (D.ν z + ε • u)
      by_cases hyab : y = a ∨ y = b
      · by_cases hycd : y = c ∨ y = d
        · rcases hyab with hy_a | hy_b <;> rcases hycd with hy_c | hy_d
          · have hbx : b ≠ x := fun h ↦ hab_xy (by rw [← hy_a, h, Sym2.eq_swap])
            have hdx : d ≠ x := fun h ↦ hcd_xy (by rw [← hy_c, h, Sym2.eq_swap])
            have hbd : b ≠ d := fun h ↦ hne (by rw [← hy_a, ← hy_c, h])
            obtain ⟨ε₀, hε₀, hprop⟩ := hcase_yy b d (hy_a ▸ hab) (hy_c ▸ hcd) hbx
              (hy_a ▸ hab.ne.symm) hdx (hy_c ▸ hcd.ne.symm) hbd
            exact ⟨ε₀, hε₀, fun ε h0 hlt ↦ by
              rw [congrArg (splitVertexPos D u ε) hy_a.symm,
                congrArg (splitVertexPos D u ε) hy_c.symm]
              exact hprop ε h0 hlt⟩
          · have hbx : b ≠ x := fun h ↦ hab_xy (by rw [← hy_a, h, Sym2.eq_swap])
            have hcx : c ≠ x := fun h ↦ hcd_xy (by rw [← hy_d, h])
            have hbc : b ≠ c := fun h ↦ hne (by rw [← hy_a, ← hy_d, h, Sym2.eq_swap])
            obtain ⟨ε₀, hε₀, hprop⟩ := hcase_yy b c (hy_a ▸ hab) (hy_d ▸ hcd.symm) hbx
              (hy_a ▸ hab.ne.symm) hcx (hy_d ▸ hcd.ne) hbc
            exact ⟨ε₀, hε₀, fun ε h0 hlt ↦ by
              rw [congrArg (splitVertexPos D u ε) hy_a.symm,
                congrArg (splitVertexPos D u ε) hy_d.symm,
                openSegment_symm ℝ (splitVertexPos D u ε c) _]
              exact hprop ε h0 hlt⟩
          · have hax : a ≠ x := fun h ↦ hab_xy (by rw [← hy_b, h])
            have hdx : d ≠ x := fun h ↦ hcd_xy (by rw [← hy_c, h, Sym2.eq_swap])
            have had : a ≠ d := fun h ↦ hne (by rw [← hy_b, ← hy_c, h, Sym2.eq_swap])
            obtain ⟨ε₀, hε₀, hprop⟩ := hcase_yy a d (hy_b ▸ hab.symm) (hy_c ▸ hcd) hax
              (hy_b ▸ hab.ne) hdx (hy_c ▸ hcd.ne.symm) had
            exact ⟨ε₀, hε₀, fun ε h0 hlt ↦ by
              rw [congrArg (splitVertexPos D u ε) hy_b.symm,
                congrArg (splitVertexPos D u ε) hy_c.symm,
                openSegment_symm ℝ (splitVertexPos D u ε a) _]
              exact hprop ε h0 hlt⟩
          · have hax : a ≠ x := fun h ↦ hab_xy (by rw [← hy_b, h])
            have hcx : c ≠ x := fun h ↦ hcd_xy (by rw [← hy_d, h])
            have hac : a ≠ c := fun h ↦ hne (by rw [← hy_b, ← hy_d, h])
            obtain ⟨ε₀, hε₀, hprop⟩ := hcase_yy a c (hy_b ▸ hab.symm) (hy_d ▸ hcd.symm) hax
              (hy_b ▸ hab.ne) hcx (hy_d ▸ hcd.ne) hac
            exact ⟨ε₀, hε₀, fun ε h0 hlt ↦ by
              rw [congrArg (splitVertexPos D u ε) hy_b.symm,
                congrArg (splitVertexPos D u ε) hy_d.symm,
                openSegment_symm ℝ (splitVertexPos D u ε a) _,
                openSegment_symm ℝ (splitVertexPos D u ε c) _]
              exact hprop ε h0 hlt⟩
        · push Not at hycd
          rcases hyab with hy_a | hy_b
          · have hbx : b ≠ x := fun h ↦ hab_xy (by rw [← hy_a, h, Sym2.eq_swap])
            obtain ⟨ε₀, hε₀, hprop⟩ := eventually_disjoint_yv_edge_split hxy D hcross_u hno_cross
              b c d (hy_a ▸ hab) hbx (hy_a ▸ hab.ne.symm) hcd (Ne.symm hycd.1) (Ne.symm hycd.2)
            exact ⟨ε₀, hε₀, fun ε h0 hlt ↦ by
              rw [congrArg (splitVertexPos D u ε) hy_a.symm]; exact hprop ε h0 hlt⟩
          · have hax : a ≠ x := fun h ↦ hab_xy (by rw [← hy_b, h])
            obtain ⟨ε₀, hε₀, hprop⟩ := eventually_disjoint_yv_edge_split hxy D hcross_u hno_cross
              a c d (hy_b ▸ hab.symm) hax (hy_b ▸ hab.ne) hcd (Ne.symm hycd.1) (Ne.symm hycd.2)
            exact ⟨ε₀, hε₀, fun ε h0 hlt ↦ by
              rw [congrArg (splitVertexPos D u ε) hy_b.symm,
                openSegment_symm ℝ (splitVertexPos D u ε a) _]
              exact hprop ε h0 hlt⟩
      · push Not at hyab
        by_cases hycd : y = c ∨ y = d
        · rcases hycd with hy_c | hy_d
          · have hdx : d ≠ x := fun h ↦ hcd_xy (by rw [← hy_c, h, Sym2.eq_swap])
            obtain ⟨ε₀, hε₀, hprop⟩ := eventually_disjoint_yv_edge_split hxy D hcross_u hno_cross
              d a b (hy_c ▸ hcd) hdx (hy_c ▸ hcd.ne.symm) hab (Ne.symm hyab.1) (Ne.symm hyab.2)
            exact ⟨ε₀, hε₀, fun ε h0 hlt ↦ by
              rw [congrArg (splitVertexPos D u ε) hy_c.symm]; exact (hprop ε h0 hlt).symm⟩
          · have hcx : c ≠ x := fun h ↦ hcd_xy (by rw [← hy_d, h])
            obtain ⟨ε₀, hε₀, hprop⟩ := eventually_disjoint_yv_edge_split hxy D hcross_u hno_cross
              c a b (hy_d ▸ hcd.symm) hcx (hy_d ▸ hcd.ne) hab (Ne.symm hyab.1) (Ne.symm hyab.2)
            exact ⟨ε₀, hε₀, fun ε h0 hlt ↦ by
              rw [congrArg (splitVertexPos D u ε) hy_d.symm,
                openSegment_symm ℝ (splitVertexPos D u ε c) _]
              exact (hprop ε h0 hlt).symm⟩
        · push Not at hycd
          refine ⟨1, zero_lt_one, fun ε _ _ ↦ ?_⟩
          rw [hνe_ne ε (Ne.symm hyab.1), hνe_ne ε (Ne.symm hyab.2),
            hνe_ne ε (Ne.symm hycd.1), hνe_ne ε (Ne.symm hycd.2),
            ← segment_image_Ioo_eq_openSegment, ← segment_image_Ioo_eq_openSegment]
          have hsne : s(π a, π b) ≠ s(π c, π d) := fun h ↦ by
            rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have ha' : a = c := by_contra fun hn ↦
                contractProj_ne_of_ne_y (Ne.symm hyab.1) (Ne.symm hycd.1) hn h1
              have hb' : b = d := by_contra fun hn ↦
                contractProj_ne_of_ne_y (Ne.symm hyab.2) (Ne.symm hycd.2) hn h2
              exact hne (by rw [ha', hb'])
            · have ha' : a = d := by_contra fun hn ↦
                contractProj_ne_of_ne_y (Ne.symm hyab.1) (Ne.symm hycd.2) hn h1
              have hb' : b = c := by_contra fun hn ↦
                contractProj_ne_of_ne_y (Ne.symm hyab.2) (Ne.symm hycd.1) hn h2
              exact hne (by rw [ha', hb', Sym2.eq_swap])
          exact D.planar.disjoint_image_Ioo (contractProj_adj_of_ne_edge hab hab_xy)
            (contractProj_adj_of_ne_edge hcd hcd_xy) hsne

/-- **Perturbed Split Planarity Theorem**: Given a convex drawing `D` of `G / s(x, y)` and a
nonzero split direction `u` avoiding all neighbor rays from `z = π x` and avoiding the crossing
configuration for all `(v₁, v₂)` with `G.Adj x v₁`, `G.Adj y v₂`, `v₁ ≠ v₂`, the perturbed
straight-line placement `splitVertexPos D u ε` defines a valid straight-line planar drawing of `G`
for all sufficiently small `ε > 0`. -/
theorem eventually_isPlanarDrawing_split [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {x y : V} (hxy : G.Adj x y) (D : ConvexDrawing (G.contractEdge s(x, y)))
    {u : ℂ} (hu : u ≠ 0)
    (hcross_u : ∀ v : V, v ≠ x → v ≠ y → (G.Adj x v ∨ G.Adj y v) →
      cross2D u (D.ν (contractProj s(x, y) v) - D.ν (contractProj s(x, y) x)) ≠ 0)
    (hno_cross : ∀ v₁ v₂ : V, v₁ ≠ x → v₁ ≠ y → v₂ ≠ x → v₂ ≠ y → v₁ ≠ v₂ →
      G.Adj x v₁ → G.Adj y v₂ →
      ¬ (cross2D (D.ν (contractProj s(x, y) v₁) - D.ν (contractProj s(x, y) x)) u *
           cross2D (D.ν (contractProj s(x, y) v₁) - D.ν (contractProj s(x, y) x))
             (D.ν (contractProj s(x, y) v₂) - D.ν (contractProj s(x, y) x)) < 0 ∧
         0 < cross2D u (D.ν (contractProj s(x, y) v₁) - D.ν (contractProj s(x, y) x)) *
           cross2D u (D.ν (contractProj s(x, y) v₂) - D.ν (contractProj s(x, y) x)))) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      let ν_ε := splitVertexPos D u ε
      G.IsPlanarDrawing ν_ε (fun a b _ ↦ _root_.Path.segment (ν_ε a) (ν_ε b)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let π := contractProj s(x, y)
  let z := π x
  have hνe_y : ∀ ε, splitVertexPos D u ε y = D.ν z + ε • u := splitVertexPos_y D u
  have hνe_ne : ∀ ε {v}, v ≠ y → splitVertexPos D u ε v = D.ν (π v) := fun ε {_} hv ↦
    splitVertexPos_of_ne D u ε hv
  have hinj_ev : ∃ ε₁ > 0, ∀ ε, 0 < ε → ε < ε₁ → Injective (splitVertexPos D u ε) := by
    have hper : ∀ v ∈ (Finset.univ : Finset V), ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
        v ≠ y → splitVertexPos D u ε v ≠ splitVertexPos D u ε y := by
      intro v _
      by_cases hvy : v = y
      · exact ⟨1, zero_lt_one, fun _ _ _ h ↦ (h hvy).elim⟩
      · by_cases hvx : v = x
        · refine ⟨1, zero_lt_one, fun ε hε _ _ ↦ ?_⟩
          rw [hvx, hνe_ne ε hxy.ne, hνe_y]
          intro heq
          have : ε • u = 0 := by linear_combination -heq
          exact (smul_ne_zero hε.ne' hu) this
        · have hπv_ne : π v ≠ z := fun h ↦ (contractProj_eq_z_iff.mp h).elim hvx hvy
          have hpos : 0 < ‖D.ν (π v) - D.ν z‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr (D.planar.injective_vertex.ne hπv_ne))
          refine ⟨‖D.ν (π v) - D.ν z‖ / ‖u‖, div_pos hpos (norm_pos_iff.mpr hu),
            fun ε hε0 hε _ heq ↦ ?_⟩
          rw [hνe_ne ε hvy, hνe_y] at heq
          have h1 : ε • u = D.ν (π v) - D.ν z := by linear_combination -heq
          have h2 : ‖ε • u‖ = ‖D.ν (π v) - D.ν z‖ := congrArg norm h1
          rw [norm_smul, Real.norm_of_nonneg hε0.le] at h2
          have hlt : ε * ‖u‖ < ‖D.ν (π v) - D.ν z‖ := (lt_div_iff₀ (norm_pos_iff.mpr hu)).mp hε
          linarith
    obtain ⟨ε₁, hε₁, hall⟩ := exists_pos_forall_finset Finset.univ _ hper
    refine ⟨ε₁, hε₁, fun ε h0 hlt a b hab ↦ ?_⟩
    by_cases hay : a = y
    · by_cases hby : b = y
      · exact hay.trans hby.symm
      · exact ((hall ε h0 hlt b (Finset.mem_univ b) hby)
          (hab.symm.trans (congrArg (splitVertexPos D u ε) hay))).elim
    · by_cases hby : b = y
      · exact ((hall ε h0 hlt a (Finset.mem_univ a) hay)
          (hab.trans (congrArg (splitVertexPos D u ε) hby))).elim
      · rw [hνe_ne ε hay, hνe_ne ε hby] at hab
        exact by_contra fun hne ↦
          contractProj_ne_of_ne_y hay hby hne (D.planar.injective_vertex hab)
  have hv_ev : ∃ ε₂ > 0, ∀ ε, 0 < ε → ε < ε₂ →
      ∀ (a b : V), G.Adj a b → ∀ w : V, w ≠ a → w ≠ b →
        splitVertexPos D u ε w ∉
          openSegment ℝ (splitVertexPos D u ε a) (splitVertexPos D u ε b) := by
    let S3 : Finset (V × V × V) :=
      Finset.univ.filter fun t ↦ G.Adj t.1 t.2.1 ∧ t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1
    have hper : ∀ t ∈ S3, ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
        splitVertexPos D u ε t.2.2 ∉
          openSegment ℝ (splitVertexPos D u ε t.1) (splitVertexPos D u ε t.2.1) := fun t ht ↦ by
      have h := (Finset.mem_filter.mp ht).2
      exact eventually_vertex_notMem_openSegment_split hxy D hcross_u
        t.1 t.2.1 t.2.2 h.1 h.2.1 h.2.2
    obtain ⟨ε₂, hε₂, hall⟩ := exists_pos_forall_finset S3 _ hper
    exact ⟨ε₂, hε₂, fun ε h0 hlt a b hab w hwa hwb ↦
      hall ε h0 hlt (a, b, w) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hwa, hwb⟩)⟩
  have he_ev : ∃ ε₃ > 0, ∀ ε, 0 < ε → ε < ε₃ →
      ∀ (a b c d : V), G.Adj a b → G.Adj c d → s(a, b) ≠ s(c, d) →
        Disjoint (openSegment ℝ (splitVertexPos D u ε a) (splitVertexPos D u ε b))
          (openSegment ℝ (splitVertexPos D u ε c) (splitVertexPos D u ε d)) := by
    let S4 : Finset (V × V × V × V) :=
      Finset.univ.filter fun t ↦ G.Adj t.1 t.2.1 ∧ G.Adj t.2.2.1 t.2.2.2 ∧
        s(t.1, t.2.1) ≠ s(t.2.2.1, t.2.2.2)
    have hper : ∀ t ∈ S4, ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
        Disjoint (openSegment ℝ (splitVertexPos D u ε t.1) (splitVertexPos D u ε t.2.1))
          (openSegment ℝ (splitVertexPos D u ε t.2.2.1) (splitVertexPos D u ε t.2.2.2)) :=
      fun t ht ↦ by
        have h := (Finset.mem_filter.mp ht).2
        exact eventually_disjoint_edges_split hxy D hcross_u hno_cross
          t.1 t.2.1 t.2.2.1 t.2.2.2 h.1 h.2.1 h.2.2
    obtain ⟨ε₃, hε₃, hall⟩ := exists_pos_forall_finset S4 _ hper
    exact ⟨ε₃, hε₃, fun ε h0 hlt a b c d hab hcd hne ↦
      hall ε h0 hlt (a, b, c, d) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hcd, hne⟩)⟩
  obtain ⟨ε₀, hε₀, hall⟩ := eventually_pos_and hinj_ev (eventually_pos_and hv_ev he_ev)
  refine ⟨ε₀, hε₀, fun ε h0 hlt ↦ ?_⟩
  obtain ⟨hinj, hv, he⟩ := hall ε h0 hlt
  refine isPlanarDrawing_iff.mpr ⟨hinj, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact _root_.Path.segment_injective_of_ne (hinj.ne hab.ne)
  · intro a b _
    rw [segment_range_eq_segment, segment_range_eq_segment, segment_symm]
  · intro a b hab w
    rw [segment_image_Ioo_eq_openSegment]
    by_cases hwa : w = a
    · rw [hwa]; exact left_notMem_openSegment_of_ne (hinj.ne hab.ne)
    · by_cases hwb : w = b
      · rw [hwb]; exact right_notMem_openSegment_of_ne (hinj.ne hab.ne)
      · exact hv a b hab w hwa hwb
  · intro a b c d hab hcd hne
    rw [segment_image_Ioo_eq_openSegment, segment_image_Ioo_eq_openSegment]
    exact he a b c d hab hcd hne

end SplitPlanarDrawing

end SimpleGraph
