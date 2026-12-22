/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith

/-!
# Linear Extrema on Finite Convex Hulls and Polytope Half-Space Truncation

Reusable convex-geometry infrastructure for linear optimization over finite convex hulls and
vertex truncation of convex polytopes by a single closed half-space:

1. **Linear functional extrema and exposedness on finite convex hulls**:
   minimization of a linear functional on `convexHull ℝ (S : Set E)` is attained at a vertex of
   `S`, strictly unique vertex minimizers remain uniquely minimizing on the hull and are extreme
   points (with the dual corollary for strict maximizers), and strict lower bounds or strictly
   better vertices certify strict inequalities or non-minimality on the hull.
2. **Vertex truncation of a convex polytope by a closed half-space**:
   given a finite base `B : Finset E`, an apex `v : E`, and a linear functional `g : E →ₗ[ℝ] ℝ`
   with `∀ b ∈ B, g b ≤ r` and `r < g v`, the edge cut point `edgeCutPoint g r v b` is the unique
   point on the closed segment `[b, v]` where `g` equals `r`. Intersecting
   `convexHull ℝ (insert v (B : Set E))` with `{x | g x ≤ r}` equals the convex hull of
   `(B : Set E) ∪ (edgeCutPoint g r v '' (B : Set E))`, intersecting with `{x | g x = r}` equals
   the convex hull of `edgeCutPoint g r v '' (B : Set E)`, and all extreme points of the truncated
   polytope lie in `(B : Set E) ∪ (edgeCutPoint g r v '' (B : Set E))`.
3. **Concrete planar example**:
   a non-degenerate planar triangle truncation on `Fin 2 → ℝ` slicing off the apex `![0, 1]` at
   height `1 / 2`.

## Main definitions

- `Optimization.edgeCutPoint`: intersection point of the affine line through `b` and `v` with the
  level hyperplane `{x | g x = r}`.

## Main results

- `Optimization.convexHull_finset_min`, `Optimization.convexHull_finset_unique_min`,
  `Optimization.convexHull_finset_strict_gt`,
  `Optimization.convexHull_finset_not_min_of_exists_lt`,
  `Optimization.mem_extremePoints_convexHull_of_strict_min`,
  `Optimization.mem_extremePoints_convexHull_of_strict_max`.
- `Optimization.edgeCutPoint_def`, `Optimization.edgeCutPoint_eq_self_of_eq`,
  `Optimization.map_edgeCutPoint`, `Optimization.edgeCutPoint_mem_segment`.
- `Optimization.convexHull_insert_inter_halfspace_eq`,
  `Optimization.convexHull_insert_inter_hyperplane_eq`,
  `Optimization.extremePoints_convexHull_insert_inter_halfspace_subset`.
- `Optimization.unitTriangle_truncate_half`.

## References

- R. T. Rockafellar, *Convex Analysis* (1970), Princeton Mathematical Series 28, Sections 2, 18, and
  19, doi:10.1515/9781400873173, ISBN 0-691-08069-0.
- [S. P. Boyd and L. Vandenberghe, *Convex Optimization*][boydVandenberghe2004] (2004), Cambridge
  University Press, Ch. 2, doi:10.1017/cbo9780511804441, ISBN 978-0-521-83378-3.
- A. Schrijver, *Theory of Linear and Integer Programming* (1986), John Wiley & Sons, Chapters 7–8
  and 17, ISBN 0-471-90854-1.
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming* (2014), Graduate Texts in
  Mathematics 271, Springer, Chapters 1 and 5, ISBN 978-3-319-11007-3.
* Mark Turner, Thorsten Koch, Felipe Serrano, Michael Winkler, *Adaptive Cut Selection in
  Mixed-Integer Linear Programming*, arXiv:2202.10962 (2022) (source licensed under CC BY 4.0).

## Tags

convex hull, linear optimization, extreme point, half-space truncation, cutting plane
-/

public section

namespace Optimization

section LinearExtrema

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma map_finset_sum_smul (S : Finset E) (w : E → ℝ) (f : E →ₗ[ℝ] ℝ) :
    f (∑ u ∈ S, w u • u) = ∑ u ∈ S, w u * f u := by
  simp [map_sum, smul_eq_mul]

/-- If a vertex `v ∈ S` minimizes a linear functional `f` over a finite set `S`, then `v`
minimizes `f` over `convexHull ℝ (S : Set E)`. -/
theorem convexHull_finset_min {S : Finset E} {f : E →ₗ[ℝ] ℝ} {v : E}
    (hv : v ∈ S) (hmin : ∀ u ∈ S, f v ≤ f u) :
    ∀ x ∈ convexHull ℝ (S : Set E), f v ≤ f x := by
  classical
  intro x hx
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.mp hx
  have hle_erase : ∑ u ∈ S.erase v, w u * f v ≤ ∑ u ∈ S.erase v, w u * f u :=
    Finset.sum_le_sum fun u hu ↦
      mul_le_mul_of_nonneg_left (hmin u (Finset.mem_of_mem_erase hu))
        (hw0 u (Finset.mem_of_mem_erase hu))
  have hle : ∑ u ∈ S, w u * f v ≤ ∑ u ∈ S, w u * f u := by
    rw [← Finset.add_sum_erase S (fun u ↦ w u * f v) hv,
      ← Finset.add_sum_erase S (fun u ↦ w u * f u) hv]
    linarith
  have hfv : ∑ u ∈ S, w u * f v = f v := by
    rw [← Finset.sum_mul, hw1, one_mul]
  have hf := map_finset_sum_smul S w f
  linarith

/-- If `v ∈ S` strictly minimizes a linear functional `f` over `S \ {v}`, then `v` is the unique
minimizer of `f` on `convexHull ℝ (S : Set E)`. -/
theorem convexHull_finset_unique_min {S : Finset E} {f : E →ₗ[ℝ] ℝ} {v : E}
    (hv : v ∈ S) (hstrict : ∀ u ∈ S, u ≠ v → f v < f u) :
    ∀ x ∈ convexHull ℝ (S : Set E), f v ≤ f x ∧ (f x = f v ↔ x = v) := by
  classical
  intro x hx
  have hmin : ∀ u ∈ S, f v ≤ f u := fun u hu ↦ by
    by_cases huv : u = v
    · subst huv; exact le_rfl
    · exact le_of_lt (hstrict u hu huv)
  refine ⟨convexHull_finset_min hv hmin x hx, ⟨?_, fun hxv ↦ hxv ▸ rfl⟩⟩
  intro hfx
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.mp hx
  have hsum_eq : ∑ u ∈ S, w u * (f u - f v) = 0 := by
    have h1 := map_finset_sum_smul S w f
    have h2 : ∑ u ∈ S, w u * (f u - f v) = (∑ u ∈ S, w u * f u) - (∑ u ∈ S, w u) * f v := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [hw1, one_mul] at h2
    linarith
  have hterm_zero : ∀ u ∈ S, w u * (f u - f v) = 0 := by
    have hnonneg : ∀ u ∈ S, 0 ≤ w u * (f u - f v) := fun u hu ↦
      mul_nonneg (hw0 u hu) (sub_nonneg.mpr (hmin u hu))
    exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_eq
  have hw_other : ∀ u ∈ S, u ≠ v → w u = 0 := fun u hu huv ↦ by
    have hpos : 0 < f u - f v := sub_pos.mpr (hstrict u hu huv)
    rcases mul_eq_zero.mp (hterm_zero u hu) with hwu | hdiff
    · exact hwu
    · linarith
  have hwv : w v = 1 := by
    have hsingle : ∑ u ∈ S, w u = w v :=
      Finset.sum_eq_single v (fun u hu huv ↦ hw_other u hu huv) (fun h ↦ absurd hv h)
    linarith
  calc
    ∑ u ∈ S, w u • u = w v • v :=
      Finset.sum_eq_single v (fun u hu huv ↦ by simp [hw_other u hu huv]) (fun h ↦ absurd hv h)
    _ = v := by simp [hwv]

/-- If a linear functional `f` is strictly greater than `r` at every vertex of a nonempty finite
set `S`, then `r < f x` for every `x ∈ convexHull ℝ (S : Set E)`. -/
theorem convexHull_finset_strict_gt {S : Finset E} (hS : S.Nonempty)
    {f : E →ₗ[ℝ] ℝ} {r : ℝ} (hgt : ∀ u ∈ S, r < f u) :
    ∀ x ∈ convexHull ℝ (S : Set E), r < f x := by
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image S f hS
  intro x hx
  exact lt_of_lt_of_le (hgt v hv) (convexHull_finset_min hv hmin x hx)

/-- If `w ∈ S` satisfies `f w < f y`, then `y` does not minimize `f` on
`convexHull ℝ (S : Set E)`. -/
theorem convexHull_finset_not_min_of_exists_lt {S : Finset E} {f : E →ₗ[ℝ] ℝ} {w y : E}
    (hw : w ∈ S) (hlt : f w < f y) :
    ¬ ∀ x ∈ convexHull ℝ (S : Set E), f y ≤ f x := by
  intro hmin
  have hle : f y ≤ f w := hmin w (subset_convexHull ℝ (S : Set E) hw)
  linarith

/-- A vertex `v ∈ S` that strictly minimizes a linear functional `f` over `S \ {v}` is an extreme
point of `convexHull ℝ (S : Set E)`. -/
theorem mem_extremePoints_convexHull_of_strict_min {S : Finset E} {v : E} {f : E →ₗ[ℝ] ℝ}
    (hv : v ∈ S) (hstrict : ∀ u ∈ S, u ≠ v → f v < f u) :
    v ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set E)) := by
  refine ⟨subset_convexHull ℝ (S : Set E) hv, ?_⟩
  intro x₁ hx₁ x₂ hx₂ hv_seg
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hv_seg
  have h1 := convexHull_finset_unique_min hv hstrict x₁ hx₁
  have h2 := convexHull_finset_unique_min hv hstrict x₂ hx₂
  have hfcomb : a * f x₁ + b * f x₂ = f v := by
    have := congrArg f hcomb
    simpa [map_add, map_smul, smul_eq_mul] using this
  have hfx₁ : f x₁ = f v := by
    by_contra hne
    have hlt : f v < f x₁ := lt_of_le_of_ne h1.1 (Ne.symm hne)
    have h1' : a * f v < a * f x₁ := mul_lt_mul_of_pos_left hlt ha
    have h2' : b * f v ≤ b * f x₂ := mul_le_mul_of_nonneg_left h2.1 (le_of_lt hb)
    have hsum_fv : a * f v + b * f v = f v := by
      rw [← add_mul, hab, one_mul]
    linarith
  exact h1.2.mp hfx₁

/-- A vertex `v ∈ S` that strictly maximizes a linear functional `f` over `S \ {v}` is an extreme
point of `convexHull ℝ (S : Set E)`. -/
theorem mem_extremePoints_convexHull_of_strict_max {S : Finset E} {v : E} {f : E →ₗ[ℝ] ℝ}
    (hv : v ∈ S) (hstrict : ∀ u ∈ S, u ≠ v → f u < f v) :
    v ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set E)) := by
  apply mem_extremePoints_convexHull_of_strict_min (f := -f) hv
  intro u hu huv
  simp only [LinearMap.neg_apply, neg_lt_neg_iff]
  exact hstrict u hu huv

end LinearExtrema

section HalfspaceTruncation

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The point on the affine line through `b` and `v` where the linear functional `g` attains the
value `r` when `g b ≠ g v`. When `g b ≤ r < g v`, this is the unique intersection of the closed
segment `[b, v]` with the hyperplane `{x | g x = r}`. -/
noncomputable def edgeCutPoint (g : E →ₗ[ℝ] ℝ) (r : ℝ) (v b : E) : E :=
  ((g v - r) / (g v - g b)) • b + ((r - g b) / (g v - g b)) • v

/-- Explicit affine-combination formula for `edgeCutPoint g r v b`. -/
lemma edgeCutPoint_def (g : E →ₗ[ℝ] ℝ) (r : ℝ) (v b : E) :
    edgeCutPoint g r v b = ((g v - r) / (g v - g b)) • b + ((r - g b) / (g v - g b)) • v := by
  rfl

/-- If `b` already lies on the hyperplane `g b = r` and `r < g v`, then `edgeCutPoint g r v b`
equals `b`. -/
@[simp, grind =]
theorem edgeCutPoint_eq_self_of_eq {g : E →ₗ[ℝ] ℝ} {r : ℝ} {v b : E}
    (hb : g b = r) (hv : r < g v) :
    edgeCutPoint g r v b = b := by
  rw [edgeCutPoint_def, hb, sub_self, zero_div, zero_smul, add_zero]
  have hne : g v - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hv)
  rw [div_self hne, one_smul]

/-- The linear functional `g` evaluates to `r` at `edgeCutPoint g r v b` whenever
`g b ≤ r < g v`. -/
@[simp, grind =]
theorem map_edgeCutPoint {g : E →ₗ[ℝ] ℝ} {r : ℝ} {v b : E}
    (hb : g b ≤ r) (hv : r < g v) :
    g (edgeCutPoint g r v b) = r := by
  rw [edgeCutPoint_def, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hne : g v - g b ≠ 0 := by linarith
  field_simp [hne]
  ring

/-- Whenever `g b ≤ r < g v`, `edgeCutPoint g r v b` lies on the closed segment between `b` and
`v`. -/
theorem edgeCutPoint_mem_segment {g : E →ₗ[ℝ] ℝ} {r : ℝ} {v b : E}
    (hb : g b ≤ r) (hv : r < g v) :
    edgeCutPoint g r v b ∈ segment ℝ b v := by
  refine ⟨(g v - r) / (g v - g b), (r - g b) / (g v - g b), ?_, ?_, ?_, (edgeCutPoint_def ..).symm⟩
  · exact div_nonneg (by linarith) (by linarith)
  · exact div_nonneg (by linarith) (by linarith)
  · have hne : g v - g b ≠ 0 := by linarith
    field_simp [hne]
    ring

/-- **Polytope vertex truncation by a closed half-space**: if `B` is a finite set in `{x | g x ≤ r}`
and `v` satisfies `r < g v`, then intersecting `convexHull ℝ (insert v (B : Set E))` with the
closed half-space `{x | g x ≤ r}` equals the convex hull of `B` together with the edge cut points
`edgeCutPoint g r v b` for `b ∈ B`. -/
theorem convexHull_insert_inter_halfspace_eq {B : Finset E} {v : E} {g : E →ₗ[ℝ] ℝ} {r : ℝ}
    (hB : ∀ b ∈ B, g b ≤ r) (hv : r < g v) :
    convexHull ℝ (insert v (B : Set E)) ∩ {x | g x ≤ r} =
      convexHull ℝ ((B : Set E) ∪ (edgeCutPoint g r v '' (B : Set E))) := by
  classical
  set G : Set E := (B : Set E) ∪ (edgeCutPoint g r v '' (B : Set E))
  apply Set.Subset.antisymm
  · -- Step 1: decompose `x ∈ conv({v} ∪ B) ∩ {g ≤ r}` into weights on `v` and `B`.
    intro x ⟨hx_hull, hx_le⟩
    have hv_not_mem : v ∉ B := fun hmem ↦ by linarith [hB v hmem]
    have hcoe : (insert v (B : Set E)) = ((insert v B : Finset E) : Set E) := by simp
    rw [hcoe, Finset.mem_convexHull'] at hx_hull
    obtain ⟨w, hw0, hw1, hx_eq⟩ := hx_hull
    have hwv0 : 0 ≤ w v := hw0 v (Finset.mem_insert_self v B)
    have hwb0 : ∀ b ∈ B, 0 ≤ w b := fun b hb ↦ hw0 b (Finset.mem_insert_of_mem hb)
    have hw1' : w v + ∑ b ∈ B, w b = 1 := by simpa [Finset.sum_insert hv_not_mem] using hw1
    have hx_eq' : w v • v + ∑ b ∈ B, w b • b = x := by
      simpa [Finset.sum_insert hv_not_mem] using hx_eq
    rcases eq_or_lt_of_le hwv0 with hwv_zero | hwv_pos
    · -- Case `w v = 0`: `x` already lies in `conv(B) ⊆ conv(G)`.
      have hwb1 : ∑ b ∈ B, w b = 1 := by linarith
      have hx_B : ∑ b ∈ B, w b • b = x := by simpa [← hwv_zero] using hx_eq'
      have hx_mem_B : x ∈ convexHull ℝ (B : Set E) :=
        Finset.mem_convexHull'.mpr ⟨w, hwb0, hwb1, hx_B⟩
      exact convexHull_mono Set.subset_union_left hx_mem_B
    · -- Step 2: when `w v > 0`, define the reweighting parameter `θ ∈ (0, 1]`.
      set S : ℝ := ∑ b ∈ B, w b * (r - g b)
      have hgx : g x = w v * g v + ∑ b ∈ B, w b * g b := by
        rw [← hx_eq', map_add, map_smul, map_sum, smul_eq_mul]
        congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [map_smul, smul_eq_mul]
      have hS_ge : w v * (g v - r) ≤ S := by
        have hgx_le : g x ≤ r := hx_le
        have hS_expand : S = (∑ b ∈ B, w b) * r - ∑ b ∈ B, w b * g b := by
          simp only [S, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        have hsum_B : ∑ b ∈ B, w b = 1 - w v := by linarith
        rw [hsum_B] at hS_expand; linarith
      have hnum_pos : 0 < w v * (g v - r) := mul_pos hwv_pos (sub_pos.mpr hv)
      have hS_pos : 0 < S := lt_of_lt_of_le hnum_pos hS_ge
      set θ : ℝ := w v * (g v - r) / S
      have hθ_pos : 0 < θ := div_pos hnum_pos hS_pos
      have hθ_le : θ ≤ 1 := (div_le_one hS_pos).mpr hS_ge
      have hne_vr : g v - r ≠ 0 := by linarith
      have hS_ne : S ≠ 0 := ne_of_gt hS_pos
      have hS_term : θ / (g v - r) * S = w v := by
        simp only [θ]
        field_simp [hne_vr, hS_ne]
      -- Step 3: construct nonnegative weights on `B ⊕ B` summing to `1` and reproducing `x`.
      let wt : (B ⊕ B) → ℝ := Sum.elim
        (fun b ↦ (1 - θ) * w b.val)
        (fun b ↦ θ * w b.val * (g v - g b.val) / (g v - r))
      let pt : (B ⊕ B) → E := Sum.elim (fun b ↦ b.val) (fun b ↦ edgeCutPoint g r v b.val)
      have hwt_nonneg : ∀ i, 0 ≤ wt i := by
        rintro (b | b)
        · exact mul_nonneg (sub_nonneg.mpr hθ_le) (hwb0 b.val b.property)
        · have h1 : 0 ≤ θ * w b.val * (g v - g b.val) :=
            mul_nonneg (mul_nonneg (le_of_lt hθ_pos) (hwb0 b.val b.property))
              (by linarith [hB b.val b.property])
          exact div_nonneg h1 (by linarith)
      have hsum_left : ∑ b : B, (1 - θ) * w b.val = (1 - θ) * ∑ b ∈ B, w b := by
        rw [← Finset.mul_sum, Finset.sum_coe_sort B w]
      have hsum_right :
          ∑ b : B, θ * w b.val * (g v - g b.val) / (g v - r) = θ * ∑ b ∈ B, w b + w v := by
        have hterm : ∀ b : B,
            θ * w b.val * (g v - g b.val) / (g v - r) =
              θ * w b.val + (θ / (g v - r)) * (w b.val * (r - g b.val)) := fun b ↦ by
          field_simp [hne_vr]; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [Finset.sum_coe_sort B w, Finset.sum_coe_sort B (fun b ↦ w b * (r - g b)), hS_term]
      have hwt_sum : ∑ i : B ⊕ B, wt i = 1 := by
        rw [Fintype.sum_sum_type]; simp only [wt, Sum.elim_inl, Sum.elim_inr]
        rw [hsum_left, hsum_right]; linarith
      have hpt_mem : ∀ i : B ⊕ B, pt i ∈ G := by
        rintro (b | b)
        · exact Or.inl b.property
        · exact Or.inr ⟨b.val, b.property, rfl⟩
      have hcomb_eq : ∑ i : B ⊕ B, wt i • pt i = x := by
        rw [Fintype.sum_sum_type]; simp only [wt, pt, Sum.elim_inl, Sum.elim_inr]
        have hcut_smul : ∀ b : B,
            (θ * w b.val * (g v - g b.val) / (g v - r)) • edgeCutPoint g r v b.val =
              (θ * w b.val) • b.val +
                ((θ / (g v - r)) * (w b.val * (r - g b.val))) • v := fun b ↦ by
          rw [edgeCutPoint_def, smul_add, smul_smul, smul_smul]
          have hne_vb : g v - g b.val ≠ 0 := by linarith [hB b.val b.property]
          congr 1 <;> (congr 1; field_simp [hne_vr, hne_vb])
        simp_rw [hcut_smul, Finset.sum_add_distrib, ← Finset.sum_smul]
        have hcombine_b :
            (∑ b : B, ((1 - θ) * w b.val) • b.val) + ∑ b : B, (θ * w b.val) • b.val =
              ∑ b ∈ B, w b • b := by
          rw [← Finset.sum_add_distrib]
          have hterm_b : ∀ b : B, ((1 - θ) * w b.val) • b.val + (θ * w b.val) • b.val =
            w b.val • b.val :=
            fun b ↦ by rw [← add_smul]; congr 1; ring
          simp_rw [hterm_b]
          exact Finset.sum_coe_sort B (fun b ↦ w b • b)
        have hcoeff_v : (∑ b : B, θ / (g v - r) * (w b.val * (r - g b.val))) = w v := by
          rw [← Finset.mul_sum, Finset.sum_coe_sort B (fun b ↦ w b * (r - g b))]
          exact hS_term
        rw [← add_assoc, hcombine_b, hcoeff_v, add_comm, hx_eq']
      exact mem_convexHull_of_exists_fintype wt pt hwt_nonneg hwt_sum hpt_mem hcomb_eq
  · -- Step 4: conversely, `B` and each `edgeCutPoint g r v b` lie in `conv({v} ∪ B) ∩ {g ≤ r}`.
    refine convexHull_min ?_ ((convex_convexHull ℝ _).inter (convex_halfSpace_le g.isLinear r))
    rintro y (hy | ⟨b, hb, rfl⟩)
    · refine ⟨subset_convexHull ℝ _ (Set.mem_insert_of_mem v hy), hB y hy⟩
    · refine ⟨?_, le_of_eq (map_edgeCutPoint (hB b hb) hv)⟩
      have hseg := edgeCutPoint_mem_segment (hB b hb) hv
      exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (Set.mem_insert_of_mem v hb))
        (subset_convexHull ℝ _ (Set.mem_insert v _)) hseg

/-- **Truncation-face identity**: if `B` is a finite set in `{x | g x ≤ r}` and `r < g v`, then
intersecting `convexHull ℝ (insert v (B : Set E))` with the hyperplane `{x | g x = r}` equals the
convex hull of `edgeCutPoint g r v '' (B : Set E)`. -/
theorem convexHull_insert_inter_hyperplane_eq {B : Finset E} {v : E} {g : E →ₗ[ℝ] ℝ} {r : ℝ}
    (hB : ∀ b ∈ B, g b ≤ r) (hv : r < g v) :
    convexHull ℝ (insert v (B : Set E)) ∩ {x | g x = r} =
      convexHull ℝ (edgeCutPoint g r v '' (B : Set E)) := by
  classical
  have hhalf : convexHull ℝ (insert v (B : Set E)) ∩ {x | g x = r} =
      (convexHull ℝ (insert v (B : Set E)) ∩ {x | g x ≤ r}) ∩ {x | g x = r} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hx, heq⟩ ↦ ⟨⟨hx, heq.le⟩, heq⟩, fun ⟨⟨hx, _⟩, heq⟩ ↦ ⟨hx, heq⟩⟩
  rw [hhalf, convexHull_insert_inter_halfspace_eq hB hv]
  apply Set.Subset.antisymm
  · intro x ⟨hx, hgx⟩
    let S : Finset E := B ∪ B.image (edgeCutPoint g r v)
    have hS : ((B : Set E) ∪ (edgeCutPoint g r v '' (B : Set E))) = (S : Set E) := by simp [S]
    rw [hS, Finset.mem_convexHull'] at hx
    obtain ⟨w, hw0, hw1, rfl⟩ := hx
    have hgx' : g (∑ u ∈ S, w u • u) = r := hgx
    have hgu_le : ∀ u ∈ S, g u ≤ r := fun u hu ↦ by
      rcases Finset.mem_union.mp hu with huB | huC
      · exact hB u huB
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp huC
        exact (map_edgeCutPoint (hB b hb) hv).le
    have hsum_zero : ∑ u ∈ S, w u * (r - g u) = 0 := by
      have h1 := map_finset_sum_smul S w g
      have h2 : ∑ u ∈ S, w u * (r - g u) = (∑ u ∈ S, w u) * r - ∑ u ∈ S, w u * g u := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [hw1, one_mul] at h2; linarith
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun u hu ↦
      mul_nonneg (hw0 u hu) (sub_nonneg.mpr (hgu_le u hu))).mp hsum_zero
    let F : Finset E := B.image (edgeCutPoint g r v)
    have hFS : F ⊆ S := Finset.subset_union_right
    have hw_zero : ∀ u ∈ S, u ∉ F → w u = 0 := fun u hu huF ↦ by
      rcases Finset.mem_union.mp hu with huB | huC
      · have hne : g u ≠ r := fun heq ↦ huF (Finset.mem_image.mpr
          ⟨u, huB, edgeCutPoint_eq_self_of_eq heq hv⟩)
        have hlt : g u < r := lt_of_le_of_ne (hB u huB) hne
        rcases mul_eq_zero.mp (hterm u hu) with h0 | hdiff
        · exact h0
        · linarith
      · exact absurd huC huF
    have hmemF : ∑ u ∈ S, w u • u ∈ convexHull ℝ (F : Set E) :=
      Finset.mem_convexHull'.mpr ⟨w, fun u hu ↦ hw0 u (hFS hu),
        by rw [Finset.sum_subset hFS hw_zero, hw1],
        Finset.sum_subset hFS fun u hu huF ↦ by rw [hw_zero u hu huF, zero_smul]⟩
    simpa [F] using hmemF
  · have hconv_eq : Convex ℝ {x : E | g x = r} := by
      have hset : {x : E | g x = r} = {x : E | g x ≤ r} ∩ {x : E | r ≤ g x} := by
        ext x; exact le_antisymm_iff
      rw [hset]
      exact (convex_halfSpace_le g.isLinear r).inter (convex_halfSpace_ge g.isLinear r)
    refine convexHull_min ?_ ((convex_convexHull ℝ _).inter hconv_eq)
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨subset_convexHull ℝ _ (Or.inr ⟨b, hb, rfl⟩), map_edgeCutPoint (hB b hb) hv⟩

/-- Every extreme point of the truncated polytope
`convexHull ℝ (insert v (B : Set E)) ∩ {x | g x ≤ r}` lies in
`(B : Set E) ∪ (edgeCutPoint g r v '' (B : Set E))`. -/
theorem extremePoints_convexHull_insert_inter_halfspace_subset
    {B : Finset E} {v : E} {g : E →ₗ[ℝ] ℝ} {r : ℝ}
    (hB : ∀ b ∈ B, g b ≤ r) (hv : r < g v) :
    Set.extremePoints ℝ (convexHull ℝ (insert v (B : Set E)) ∩ {x | g x ≤ r}) ⊆
      (B : Set E) ∪ (edgeCutPoint g r v '' (B : Set E)) := by
  rw [convexHull_insert_inter_halfspace_eq hB hv]
  exact extremePoints_convexHull_subset

end HalfspaceTruncation

section Examples

/-- Concrete planar example: truncating the unit right triangle
`convexHull ℝ {![0, 0], ![1, 0], ![0, 1]}` in `Fin 2 → ℝ` by the closed half-space
`{x | x 1 ≤ 1 / 2}` yields the trapezoid
`convexHull ℝ {![0, 0], ![1, 0], ![0, 1 / 2], ![1 / 2, 1 / 2]}`. -/
theorem unitTriangle_truncate_half :
    convexHull ℝ ({![(0 : ℝ), 0], ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)) ∩
        {x | x 1 ≤ (1 : ℝ) / 2} =
      convexHull ℝ ({![(0 : ℝ), 0], ![1, 0], ![0, 1 / 2], ![1 / 2, 1 / 2]} : Set (Fin 2 → ℝ)) := by
  let B : Finset (Fin 2 → ℝ) := {![(0 : ℝ), 0], ![1, 0]}
  let v : Fin 2 → ℝ := ![0, 1]
  let g : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (1 : Fin 2)
  have hB : ∀ b ∈ B, g b ≤ (1 : ℝ) / 2 := by
    intro b hb
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> norm_num [g]
  have hv : (1 : ℝ) / 2 < g v := by norm_num [g, v]
  have htrunc := convexHull_insert_inter_halfspace_eq
    (B := B) (v := v) (g := g) (r := 1 / 2) hB hv
  have hcut0 : edgeCutPoint g (1 / 2) v ![(0 : ℝ), 0] = ![(0 : ℝ), 1 / 2] := by
    ext i; fin_cases i <;> norm_num [edgeCutPoint_def, g, v]
  have hcut1 : edgeCutPoint g (1 / 2) v ![(1 : ℝ), 0] = ![(1 : ℝ) / 2, 1 / 2] := by
    ext i; fin_cases i <;> norm_num [edgeCutPoint_def, g, v]
  have hlhs : insert v (B : Set (Fin 2 → ℝ)) = {![(0 : ℝ), 0], ![1, 0], ![0, 1]} := by
    ext x
    simp only [B, v, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    tauto
  have hrhs : (B : Set (Fin 2 → ℝ)) ∪ (edgeCutPoint g (1 / 2) v '' (B : Set (Fin 2 → ℝ))) =
      {![(0 : ℝ), 0], ![1, 0], ![0, 1 / 2], ![1 / 2, 1 / 2]} := by
    ext x
    simp only [B, Finset.coe_insert, Finset.coe_singleton, Set.mem_union, Set.mem_image,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((rfl | rfl) | ⟨b, rfl | rfl, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl hcut0))
      · exact Or.inr (Or.inr (Or.inr hcut1))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨![(0 : ℝ), 0], Or.inl rfl, hcut0⟩
      · exact Or.inr ⟨![(1 : ℝ), 0], Or.inr rfl, hcut1⟩
  have hhalf : {x : Fin 2 → ℝ | g x ≤ (1 : ℝ) / 2} = {x | x 1 ≤ (1 : ℝ) / 2} := rfl
  rw [← hlhs, ← hhalf, ← hrhs]
  exact htrunc

end Examples

end Optimization
