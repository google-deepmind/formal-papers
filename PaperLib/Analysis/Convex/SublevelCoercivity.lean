/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Convex.HessianTaylor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv

/-!
# Sublevel Coercivity of Locally Strictly Convex Functions at a Critical Point

This module establishes global sublevel compactness and coercivity at infinity for convex (and
concave) functions on finite-dimensional real normed spaces from purely local strict convexity (or
Hessian definiteness) around a critical point or global extremum:

1. **Supporting tangent hyperplane and critical global extrema**:
   - On any real normed space `E`, if `f : E → ℝ` is convex on `Ω` and has Fréchet derivative `g`
     at `x₀ ∈ Ω`, then `f x₀ + g (y - x₀) ≤ f y` for all `y ∈ Ω`
     (`ConvexOn.add_apply_sub_le_of_hasFDerivAt`); in particular, `HasFDerivAt f 0 x₀` implies
     `IsMinOn f Ω x₀` (`ConvexOn.isMinOn_of_hasFDerivAt_zero`,
     `ConvexOn.isMinOn_univ_of_hasFDerivAt_zero`), with concave duals
     `ConcaveOn.isMaxOn_of_hasFDerivAt_zero` and `ConcaveOn.isMaxOn_univ_of_hasFDerivAt_zero`.

2. **Radial linear growth, compact sublevels, and cocompact coercivity**:
   - If `f` attains a minimum on `Ω ⊇ Metric.ball x₀ r` at `x₀` and is strictly convex on
     `Metric.ball x₀ r`, then `f x₀ < f y` on every sphere `Metric.sphere x₀ s` (`0 < s < r`).
   - In finite dimension, compactness of `Metric.sphere x₀ (r / 2)` upgrades this strict gap to a
     uniform radial linear lower bound `f x₀ + c * ‖x - x₀‖ ≤ f x` (`c > 0`) outside a small ball,
     yielding compactness of all sublevel sets `{x : E | f x ≤ C}`, norm coercivity
     `∀ M, ∃ R, ∀ x, R ≤ ‖x‖ → M ≤ f x`, and `Filter.Tendsto f (Filter.cocompact E) Filter.atTop`,
     together with `C²` strictly positive-definite Hessian specializations via
     `Convex.strictConvexOn_of_hessian_pos`.

3. **Affine-subspace specializations and concave duals**:
   - Restricting to an affine subspace `x₀ + V` (`V : Submodule ℝ E`) on which the directional
     derivative at `x₀` vanishes and `f` is locally strictly convex (or `C²` with positive-definite
     Hessian along `V \ {0}`) yields compact affine sublevels `{x : E | x - x₀ ∈ V ∧ f x ≤ C}` and
     norm coercivity along `x₀ + V`.
   - Dual statements give compact superlevel sets `{x : E | C ≤ f x}` (and affine superlevels) and
     `Filter.Tendsto f (Filter.cocompact E) Filter.atBot` for globally concave functions.

4. **Non-vacuity and hypothesis-sharpness witnesses**:
   - Strict convexity of `x ↦ ‖x‖ ^ 2` on any real inner product space, compact sublevels of
     `x ↦ ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin 2)`, non-compactness of `{x | (x 0) ^ 2 ≤ 0}` on
     `EuclideanSpace ℝ (Fin 2)` when local strict convexity is dropped, and non-compactness of
     `{x : ℝ | Real.exp x ≤ 1}` when the critical global minimizer is dropped.

## Main declarations

* `ConvexOn.add_apply_sub_le_of_hasFDerivAt`, `ConvexOn.isMinOn_of_hasFDerivAt_zero`,
  `ConvexOn.isMinOn_univ_of_hasFDerivAt_zero`, `ConcaveOn.isMaxOn_of_hasFDerivAt_zero`,
  `ConcaveOn.isMaxOn_univ_of_hasFDerivAt_zero`
* `Convex.lt_on_sphere_of_isMinOn_of_strictConvexOn`,
  `Convex.exists_radial_linear_lower_bound_on_convex_of_isMinOn_of_strictConvexOn`,
  `Convex.exists_radial_linear_lower_bound_of_isMinOn_of_strictConvexOn`
* `Convex.isBounded_sublevel_on_convex_of_hasFDerivAt_zero_of_strictConvexOn`,
  `Convex.isCompact_sublevel_of_isMinOn_of_strictConvexOn`,
  `Convex.isCompact_sublevel_of_hasFDerivAt_zero_of_strictConvexOn`,
  `Convex.exists_norm_le_le_of_hasFDerivAt_zero_of_strictConvexOn`,
  `Convex.tendsto_cocompact_atTop_of_hasFDerivAt_zero_of_strictConvexOn`
* `Convex.isCompact_sublevel_of_hasFDerivAt_zero_of_hessian_pos`,
  `Convex.exists_norm_le_le_of_hasFDerivAt_zero_of_hessian_pos`,
  `Convex.tendsto_cocompact_atTop_of_hasFDerivAt_zero_of_hessian_pos`
* `Convex.isCompact_sublevel_inter_affine_of_hasFDerivAt_zero_on_submodule`,
  `Convex.exists_norm_le_le_inter_affine_of_hasFDerivAt_zero_on_submodule`,
  `Convex.isCompact_sublevel_inter_affine_of_hasFDerivAt_zero_of_hessian_pos_on_submodule`,
  `Convex.exists_norm_le_le_inter_affine_of_hasFDerivAt_zero_of_hessian_pos_on_submodule`
* `Convex.isCompact_superlevel_of_hasFDerivAt_zero_of_strictConcaveOn`,
  `Convex.tendsto_cocompact_atBot_of_hasFDerivAt_zero_of_strictConcaveOn`,
  `Convex.isCompact_superlevel_of_hasFDerivAt_zero_of_hessian_neg`,
  `Convex.tendsto_cocompact_atBot_of_hasFDerivAt_zero_of_hessian_neg`,
  `Convex.isCompact_superlevel_inter_affine_of_hasFDerivAt_zero_on_submodule`,
  `Convex.isCompact_superlevel_inter_affine_of_hasFDerivAt_zero_of_hessian_neg_on_submodule`
* `Convex.strictConvexOn_univ_norm_sq`, `Convex.isCompact_sublevel_norm_sq`,
  `Convex.not_isCompact_sublevel_coord_sq`, `Convex.not_isCompact_sublevel_exp`

## References

* Xu Xu, *Deformation of discrete conformal structures on surfaces*, arXiv:2312.02484 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

/-! ### Critical points and tangent supporting hyperplanes of convex functions -/

section CriticalGlobalExtrema

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order supporting hyperplane inequality: if `f : E → ℝ` is convex on `Ω` and has Fréchet
derivative `g` at `x₀ ∈ Ω`, then `f x₀ + g (y - x₀) ≤ f y` for every `y ∈ Ω`. -/
theorem _root_.ConvexOn.add_apply_sub_le_of_hasFDerivAt {Ω : Set E} {f : E → ℝ}
    {g : E →L[ℝ] ℝ} {x₀ y : E} (hf : ConvexOn ℝ Ω f) (hx₀ : x₀ ∈ Ω)
    (hf' : HasFDerivAt f g x₀) (hy : y ∈ Ω) : f x₀ + g (y - x₀) ≤ f y := by
  let φ : ℝ → ℝ := f ∘ fun t ↦ x₀ + t • (y - x₀)
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) φ := ⟨convex_Icc 0 1, fun s hs t ht a b ha hb hab ↦ by
    change f (x₀ + (a * s + b * t) • (y - x₀)) ≤
      a • f (x₀ + s • (y - x₀)) + b • f (x₀ + t • (y - x₀))
    have hpt : x₀ + (a * s + b * t) • (y - x₀) =
        a • (x₀ + s • (y - x₀)) + b • (x₀ + t • (y - x₀)) := by
      calc x₀ + (a * s + b * t) • (y - x₀)
          = (a + b) • x₀ + (a * s + b * t) • (y - x₀) := by rw [hab, one_smul]
        _ = a • (x₀ + s • (y - x₀)) + b • (x₀ + t • (y - x₀)) := by module
    have hmem : ∀ u ∈ Icc (0 : ℝ) 1, x₀ + u • (y - x₀) ∈ Ω := fun u hu ↦
      hf.1.segment_subset hx₀ hy ⟨1 - u, u, sub_nonneg.mpr hu.2, hu.1, sub_add_cancel 1 u,
        by module⟩
    rw [hpt]; exact hf.2 (hmem s hs) (hmem t ht) ha hb hab⟩
  have hγ : HasDerivAt (fun t : ℝ ↦ x₀ + t • (y - x₀)) (y - x₀) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x₀)).const_add x₀
  have hf0 : HasFDerivAt f g (x₀ + (0 : ℝ) • (y - x₀)) := by simpa using hf'
  have hderiv : HasDerivAt φ (g (y - x₀)) 0 := hf0.comp_hasDerivAt (0 : ℝ) hγ
  have hslope := hconv.le_slope_of_hasDerivAt (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one hderiv
  rw [slope_def_field, sub_zero, div_one] at hslope
  have hφ0 : φ 0 = f x₀ := by simp [φ]
  have hφ1 : φ 1 = f y := by simp [φ]
  linarith

/-- A critical point `x₀ ∈ Ω` of a convex function on a convex set `Ω` is a global minimizer on
`Ω`. -/
theorem _root_.ConvexOn.isMinOn_of_hasFDerivAt_zero {Ω : Set E} {f : E → ℝ} {x₀ : E}
    (hf : ConvexOn ℝ Ω f) (hx₀ : x₀ ∈ Ω) (hf' : HasFDerivAt f (0 : E →L[ℝ] ℝ) x₀) :
    IsMinOn f Ω x₀ :=
  fun y hy ↦ by simpa using hf.add_apply_sub_le_of_hasFDerivAt hx₀ hf' hy

/-- A critical point of a globally convex function on a real normed space is a global minimizer. -/
theorem _root_.ConvexOn.isMinOn_univ_of_hasFDerivAt_zero {f : E → ℝ} {x₀ : E}
    (hf : ConvexOn ℝ Set.univ f) (hf' : HasFDerivAt f (0 : E →L[ℝ] ℝ) x₀) :
    IsMinOn f Set.univ x₀ :=
  hf.isMinOn_of_hasFDerivAt_zero (mem_univ x₀) hf'

/-- A critical point `x₀ ∈ Ω` of a concave function on a convex set `Ω` is a global maximizer on
`Ω`. -/
theorem _root_.ConcaveOn.isMaxOn_of_hasFDerivAt_zero {Ω : Set E} {f : E → ℝ} {x₀ : E}
    (hf : ConcaveOn ℝ Ω f) (hx₀ : x₀ ∈ Ω) (hf' : HasFDerivAt f (0 : E →L[ℝ] ℝ) x₀) :
    IsMaxOn f Ω x₀ := fun _ hy ↦
  neg_le_neg_iff.mp (hf.neg.isMinOn_of_hasFDerivAt_zero hx₀ (by simpa using hf'.neg) hy)

/-- A critical point of a globally concave function on a real normed space is a global maximizer. -/
theorem _root_.ConcaveOn.isMaxOn_univ_of_hasFDerivAt_zero {f : E → ℝ} {x₀ : E}
    (hf : ConcaveOn ℝ Set.univ f) (hf' : HasFDerivAt f (0 : E →L[ℝ] ℝ) x₀) :
    IsMaxOn f Set.univ x₀ :=
  hf.isMaxOn_of_hasFDerivAt_zero (mem_univ x₀) hf'

end CriticalGlobalExtrema

namespace Convex

/-! ### Coercivity at infinity and compact sublevels from local strict convexity -/

section CoercivityAndCompactSublevels

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `f : E → ℝ` attains a minimum on `Ω ⊇ Metric.ball x₀ r` at `x₀` and is strictly convex on
`Metric.ball x₀ r`, then `f x₀ < f y` for every `y ∈ Metric.sphere x₀ s` with `0 < s < r`. -/
theorem lt_on_sphere_of_isMinOn_of_strictConvexOn {Ω : Set E} {f : E → ℝ} {x₀ : E} {r s : ℝ}
    (hball : Metric.ball x₀ r ⊆ Ω) (hmin : IsMinOn f Ω x₀)
    (hstrict : StrictConvexOn ℝ (Metric.ball x₀ r) f)
    (hs₀ : 0 < s) (hsr : s < r) {y : E} (hy : y ∈ Metric.sphere x₀ s) : f x₀ < f y := by
  have hx₀_ball : x₀ ∈ Metric.ball x₀ r := Metric.mem_ball_self (hs₀.trans hsr)
  have hy_ball : y ∈ Metric.ball x₀ r := by
    rw [Metric.mem_sphere] at hy; rw [Metric.mem_ball, hy]; exact hsr
  have hne : x₀ ≠ y := fun h ↦ by rw [← h, Metric.mem_sphere, dist_self] at hy; linarith
  have hmid : f ((1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • y) < (1 / 2 : ℝ) • f x₀ + (1 / 2 : ℝ) • f y :=
    hstrict.2 hx₀_ball hy_ball hne (by norm_num) (by norm_num) (by norm_num)
  have hmin_mid : f x₀ ≤ f ((1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • y) :=
    hmin (hball ((convex_ball x₀ r) hx₀_ball hy_ball (by norm_num) (by norm_num) (by norm_num)))
  simp only [smul_eq_mul] at hmid; linarith

/-- Radial linear lower bound on a convex set `Ω ⊇ Metric.ball x₀ r` in a nontrivial
finite-dimensional space from a global minimum on `Ω` at `x₀` and strict convexity on
`Metric.ball x₀ r`. -/
theorem exists_radial_linear_lower_bound_on_convex_of_isMinOn_of_strictConvexOn
    [FiniteDimensional ℝ E] [Nontrivial E] {Ω : Set E} {f : E → ℝ} {x₀ : E} {r : ℝ}
    (hf : ConvexOn ℝ Ω f) (hball : Metric.ball x₀ r ⊆ Ω) (hmin : IsMinOn f Ω x₀)
    (hr : 0 < r) (hstrict : StrictConvexOn ℝ (Metric.ball x₀ r) f) :
    ∃ c > 0, ∃ s > 0, ∀ x ∈ Ω, s ≤ ‖x - x₀‖ → f x₀ + c * ‖x - x₀‖ ≤ f x := by
  set s : ℝ := r / 2
  have hs₀ : 0 < s := half_pos hr
  have hs_sub : Metric.sphere x₀ s ⊆ Metric.ball x₀ r := fun y hy ↦ by
    rw [Metric.mem_sphere] at hy; rw [Metric.mem_ball, hy]; exact half_lt_self hr
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := (isCompact_sphere x₀ s).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hs₀.le)
    (((hf.subset hball (convex_ball x₀ r)).continuousOn Metric.isOpen_ball).mono hs_sub)
  set δ : ℝ := f y₀ - f x₀
  have hδ : 0 < δ := sub_pos.mpr
    (lt_on_sphere_of_isMinOn_of_strictConvexOn hball hmin hstrict hs₀ (half_lt_self hr) hy₀_mem)
  refine ⟨δ / s, div_pos hδ hs₀, s, hs₀, fun x hxΩ hx ↦ ?_⟩
  have hL : 0 < ‖x - x₀‖ := hs₀.trans_le hx
  set t : ℝ := s / ‖x - x₀‖
  have ht₀ : 0 < t := div_pos hs₀ hL
  have ht₁ : t ≤ 1 := (div_le_one hL).mpr hx
  set u : E := (1 - t) • x₀ + t • x
  have hu_sphere : u ∈ Metric.sphere x₀ s := by
    rw [Metric.mem_sphere, dist_eq_norm, show u - x₀ = t • (x - x₀) by simp [u]; module,
      norm_smul, Real.norm_of_nonneg ht₀.le]
    exact div_mul_cancel₀ s hL.ne'
  have hy₀_le : f y₀ ≤ f u := hy₀_min hu_sphere
  have hconv_u : f u ≤ (1 - t) * f x₀ + t * f x := by
    simpa [u, smul_eq_mul] using
      hf.2 (hball (Metric.mem_ball_self hr)) hxΩ (sub_nonneg.mpr ht₁) ht₀.le (sub_add_cancel 1 t)
  have hdiv : δ * ‖x - x₀‖ ≤ s * (f x - f x₀) := by
    have h1 := mul_le_mul_of_nonneg_right (show δ ≤ t * (f x - f x₀) by linarith) hL.le
    rwa [show t * (f x - f x₀) * ‖x - x₀‖ = s * (f x - f x₀) by
      dsimp [t]; field_simp [hL.ne']] at h1
  have h2 : δ / s * ‖x - x₀‖ ≤ f x - f x₀ := by rw [div_mul_eq_mul_div, div_le_iff₀ hs₀]; linarith
  linarith

/-- Radial linear lower bound outside a small sphere for a globally convex function on a
nontrivial finite-dimensional space with a global minimum at `x₀` and strict convexity on
`Metric.ball x₀ r`. -/
theorem exists_radial_linear_lower_bound_of_isMinOn_of_strictConvexOn [FiniteDimensional ℝ E]
    [Nontrivial E] {f : E → ℝ} {x₀ : E} {r : ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hmin : IsMinOn f Set.univ x₀) (hr : 0 < r) (hstrict : StrictConvexOn ℝ (Metric.ball x₀ r) f) :
    ∃ c > 0, ∃ s > 0, ∀ x : E, s ≤ ‖x - x₀‖ → f x₀ + c * ‖x - x₀‖ ≤ f x := by
  obtain ⟨c, hc, s, hs, hb⟩ :=
    exists_radial_linear_lower_bound_on_convex_of_isMinOn_of_strictConvexOn hf (subset_univ _)
      hmin hr hstrict
  exact ⟨c, hc, s, hs, fun x hx ↦ hb x (mem_univ x) hx⟩

/-- Boundedness of every sublevel set `{x ∈ Ω | f x ≤ C}` for a convex function `f` on a convex set
`Ω ⊇ Metric.ball x₀ r` in a finite-dimensional space with `HasFDerivAt f 0 x₀` and local strict
convexity on `Metric.ball x₀ r`. -/
theorem isBounded_sublevel_on_convex_of_hasFDerivAt_zero_of_strictConvexOn [FiniteDimensional ℝ E]
    {Ω : Set E} {f : E → ℝ} {x₀ : E} {r : ℝ} (hf : ConvexOn ℝ Ω f) (hball : Metric.ball x₀ r ⊆ Ω)
    (hf' : HasFDerivAt f (0 : E →L[ℝ] ℝ) x₀) (hr : 0 < r)
    (hstrict : StrictConvexOn ℝ (Metric.ball x₀ r) f) (C : ℝ) :
    Bornology.IsBounded {x ∈ Ω | f x ≤ C} := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · exact (Set.Subsingleton.isCompact subsingleton_of_subsingleton).isBounded
  obtain ⟨c, hc, s, _, hbound⟩ :=
    exists_radial_linear_lower_bound_on_convex_of_isMinOn_of_strictConvexOn hf hball
      (hf.isMinOn_of_hasFDerivAt_zero (hball (Metric.mem_ball_self hr)) hf') hr hstrict
  rw [Metric.isBounded_iff_subset_closedBall x₀]
  refine ⟨max s ((C - f x₀) / c), fun x ⟨hxΩ, hfx⟩ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_cases hxs : ‖x - x₀‖ ≤ s
  · exact hxs.trans (le_max_left _ _)
  · push Not at hxs
    have hle : f x₀ + c * ‖x - x₀‖ ≤ C := (hbound x hxΩ hxs.le).trans hfx
    exact ((le_div_iff₀ hc).mpr (by linarith)).trans (le_max_right _ _)

/-- Every sublevel set `{x : E | f x ≤ C}` is compact when `f : E → ℝ` is globally convex on a
finite-dimensional real normed space, attains a global minimum at `x₀`, and is strictly convex on
`Metric.ball x₀ r` (`0 < r`). -/
theorem isCompact_sublevel_of_isMinOn_of_strictConvexOn [FiniteDimensional ℝ E]
    {f : E → ℝ} {x₀ : E} {r : ℝ} (hf : ConvexOn ℝ Set.univ f) (hmin : IsMinOn f Set.univ x₀)
    (hr : 0 < r) (hstrict : StrictConvexOn ℝ (Metric.ball x₀ r) f) (C : ℝ) :
    IsCompact {x : E | f x ≤ C} := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · exact Set.Subsingleton.isCompact subsingleton_of_subsingleton
  have hcont : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  obtain ⟨c, hc, s, _, hbound⟩ :=
    exists_radial_linear_lower_bound_of_isMinOn_of_strictConvexOn hf hmin hr hstrict
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le hcont continuous_const) ?_
  rw [Metric.isBounded_iff_subset_closedBall x₀]
  refine ⟨max s ((C - f x₀) / c), fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_cases hxs : ‖x - x₀‖ ≤ s
  · exact hxs.trans (le_max_left _ _)
  · push Not at hxs
    have hfx : f x₀ + c * ‖x - x₀‖ ≤ C := (hbound x hxs.le).trans hx
    exact ((le_div_iff₀ hc).mpr (by linarith)).trans (le_max_right _ _)

/-- Every sublevel set `{x : E | f x ≤ C}` is compact when `f : E → ℝ` is globally convex on a
finite-dimensional space, has `HasFDerivAt f 0 x₀`, and is strictly convex on `Metric.ball x₀ r`. -/
theorem isCompact_sublevel_of_hasFDerivAt_zero_of_strictConvexOn [FiniteDimensional ℝ E]
    {f : E → ℝ} {x₀ : E} {r : ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hf' : HasFDerivAt f (0 : E →L[ℝ] ℝ) x₀)
    (hr : 0 < r) (hstrict : StrictConvexOn ℝ (Metric.ball x₀ r) f) (C : ℝ) :
    IsCompact {x : E | f x ≤ C} :=
  isCompact_sublevel_of_isMinOn_of_strictConvexOn hf (hf.isMinOn_univ_of_hasFDerivAt_zero hf')
    hr hstrict C

/-- Coercivity in norm (`∀ M, ∃ R, ∀ x, R ≤ ‖x‖ → M ≤ f x`) from global convexity,
`HasFDerivAt f 0 x₀`, and local strict convexity on `Metric.ball x₀ r`. -/
theorem exists_norm_le_le_of_hasFDerivAt_zero_of_strictConvexOn [FiniteDimensional ℝ E]
    {f : E → ℝ} {x₀ : E} {r : ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hf' : HasFDerivAt f (0 : E →L[ℝ] ℝ) x₀)
    (hr : 0 < r) (hstrict : StrictConvexOn ℝ (Metric.ball x₀ r) f) (M : ℝ) :
    ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → M ≤ f x := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp
    (isCompact_sublevel_of_hasFDerivAt_zero_of_strictConvexOn hf hf' hr hstrict M).isBounded
  refine ⟨R + 1, fun x hx ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hmem : x ∈ Metric.closedBall (0 : E) R := hR hlt.le
  rw [Metric.mem_closedBall, dist_zero_right] at hmem; linarith

/-- Coercivity along the cocompact filter (`Filter.Tendsto f (Filter.cocompact E) Filter.atTop`)
from global convexity, `HasFDerivAt f 0 x₀`, and local strict convexity on `Metric.ball x₀ r`. -/
theorem tendsto_cocompact_atTop_of_hasFDerivAt_zero_of_strictConvexOn [FiniteDimensional ℝ E]
    {f : E → ℝ} {x₀ : E} {r : ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hf' : HasFDerivAt f (0 : E →L[ℝ] ℝ) x₀)
    (hr : 0 < r) (hstrict : StrictConvexOn ℝ (Metric.ball x₀ r) f) :
    Tendsto f (cocompact E) atTop := by
  rw [tendsto_atTop]
  exact fun C ↦ Filter.mem_of_superset
    (isCompact_sublevel_of_hasFDerivAt_zero_of_strictConvexOn hf hf' hr hstrict
      C).compl_mem_cocompact fun _ hx ↦ (lt_of_not_ge hx).le

/-- `C²` positive-definite Hessian specialization: compact sublevel sets from global convexity,
`HasFDerivAt f 0 x₀`, and positive-definite Hessian on `Metric.ball x₀ r`. -/
theorem isCompact_sublevel_of_hasFDerivAt_zero_of_hessian_pos [FiniteDimensional ℝ E]
    {f : E → ℝ} {x₀ : E} {r : ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hf' : HasFDerivAt f (0 : E →L[ℝ] ℝ) x₀)
    (hr : 0 < r) (hf2 : ContDiffOn ℝ 2 f (Metric.ball x₀ r))
    (hpos : ∀ z ∈ Metric.ball x₀ r, ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) z v v) (C : ℝ) :
    IsCompact {x : E | f x ≤ C} :=
  isCompact_sublevel_of_hasFDerivAt_zero_of_strictConvexOn hf hf' hr
    (strictConvexOn_of_hessian_pos Metric.isOpen_ball (convex_ball x₀ r) hf2 hpos) C

/-- `C²` positive-definite Hessian specialization: norm coercivity from global convexity,
`HasFDerivAt f 0 x₀`, and positive-definite Hessian on `Metric.ball x₀ r`. -/
theorem exists_norm_le_le_of_hasFDerivAt_zero_of_hessian_pos [FiniteDimensional ℝ E]
    {f : E → ℝ} {x₀ : E} {r : ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hf' : HasFDerivAt f (0 : E →L[ℝ] ℝ) x₀)
    (hr : 0 < r) (hf2 : ContDiffOn ℝ 2 f (Metric.ball x₀ r))
    (hpos : ∀ z ∈ Metric.ball x₀ r, ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) z v v) (M : ℝ) :
    ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → M ≤ f x :=
  exists_norm_le_le_of_hasFDerivAt_zero_of_strictConvexOn hf hf' hr
    (strictConvexOn_of_hessian_pos Metric.isOpen_ball (convex_ball x₀ r) hf2 hpos) M

/-- `C²` positive-definite Hessian specialization: cocompact coercivity
`Tendsto f (cocompact E) atTop`. -/
theorem tendsto_cocompact_atTop_of_hasFDerivAt_zero_of_hessian_pos [FiniteDimensional ℝ E]
    {f : E → ℝ} {x₀ : E} {r : ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hf' : HasFDerivAt f (0 : E →L[ℝ] ℝ) x₀)
    (hr : 0 < r) (hf2 : ContDiffOn ℝ 2 f (Metric.ball x₀ r))
    (hpos : ∀ z ∈ Metric.ball x₀ r, ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) z v v) :
    Tendsto f (cocompact E) atTop :=
  tendsto_cocompact_atTop_of_hasFDerivAt_zero_of_strictConvexOn hf hf' hr
    (strictConvexOn_of_hessian_pos Metric.isOpen_ball (convex_ball x₀ r) hf2 hpos)

/-! ### Affine-subspace coercivity and compact sublevels -/

/-- Compactness of affine-restricted sublevel sets `{x : E | x - x₀ ∈ V ∧ f x ≤ C}` when `f` is
globally convex, critical along `V` at `x₀`, and strictly convex on
`Metric.ball x₀ r ∩ {x | x - x₀ ∈ V}`. -/
theorem isCompact_sublevel_inter_affine_of_hasFDerivAt_zero_on_submodule [FiniteDimensional ℝ E]
    {f : E → ℝ} {g : E →L[ℝ] ℝ} {x₀ : E} {r : ℝ} (V : Submodule ℝ E)
    (hf : ConvexOn ℝ Set.univ f) (hf' : HasFDerivAt f g x₀) (hgV : ∀ v ∈ V, g v = 0)
    (hr : 0 < r) (hstrict : StrictConvexOn ℝ (Metric.ball x₀ r ∩ {x : E | x - x₀ ∈ V}) f)
    (C : ℝ) : IsCompact {x : E | x - x₀ ∈ V ∧ f x ≤ C} := by
  let ι : V → E := fun v ↦ x₀ + (v : E)
  have hι_aff : ∀ (v₁ v₂ : V) (a b : ℝ), a + b = 1 →
      ι (a • v₁ + b • v₂) = a • ι v₁ + b • ι v₂ := fun v₁ v₂ a b hab ↦ by
    change x₀ + (a • (v₁ : E) + b • (v₂ : E)) = a • (x₀ + (v₁ : E)) + b • (x₀ + (v₂ : E))
    calc x₀ + (a • (v₁ : E) + b • (v₂ : E))
        = (a + b) • x₀ + (a • (v₁ : E) + b • (v₂ : E)) := by rw [hab, one_smul]
      _ = a • (x₀ + (v₁ : E)) + b • (x₀ + (v₂ : E)) := by module
  have hconvV : ConvexOn ℝ Set.univ (f ∘ ι) := ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab ↦ by
    change f (ι (a • v₁ + b • v₂)) ≤ a • f (ι v₁) + b • f (ι v₂)
    rw [hι_aff v₁ v₂ a b hab]; exact hf.2 (mem_univ _) (mem_univ _) ha hb hab⟩
  have hf'V : HasFDerivAt (f ∘ ι) (0 : V →L[ℝ] ℝ) (0 : V) := by
    have hcomp : HasFDerivAt (f ∘ ι) (g.comp V.subtypeL) (0 : V) :=
      (show HasFDerivAt f g (ι 0) by simpa [ι] using hf').comp (0 : V)
        (by simpa [ι] using V.subtypeL.hasFDerivAt.const_add x₀)
    rwa [show g.comp V.subtypeL = 0 by ext v; exact hgV v v.property] at hcomp
  have hstrictV : StrictConvexOn ℝ (Metric.ball (0 : V) r) (f ∘ ι) :=
    ⟨convex_ball (0 : V) r, fun v₁ hv₁ v₂ hv₂ hne a b ha hb hab ↦ by
      have hv₁' : ι v₁ ∈ Metric.ball x₀ r ∩ {x : E | x - x₀ ∈ V} :=
        ⟨by rw [Metric.mem_ball, dist_eq_norm] at hv₁ ⊢; simpa [ι] using hv₁, by simp [ι]⟩
      have hv₂' : ι v₂ ∈ Metric.ball x₀ r ∩ {x : E | x - x₀ ∈ V} :=
        ⟨by rw [Metric.mem_ball, dist_eq_norm] at hv₂ ⊢; simpa [ι] using hv₂, by simp [ι]⟩
      change f (ι (a • v₁ + b • v₂)) < a • f (ι v₁) + b • f (ι v₂)
      rw [hι_aff v₁ v₂ a b hab]
      exact hstrict.2 hv₁' hv₂' (fun h ↦ hne <| Subtype.ext <| add_left_cancel h) ha hb hab⟩
  have hKV := isCompact_sublevel_of_hasFDerivAt_zero_of_strictConvexOn hconvV hf'V hr hstrictV C
  have himg : ι '' {v : V | (f ∘ ι) v ≤ C} = {x : E | x - x₀ ∈ V ∧ f x ≤ C} := by
    ext x; constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨by simp [ι], hv⟩
    · rintro ⟨hxV, hfx⟩
      exact ⟨⟨x - x₀, hxV⟩, by simpa [Function.comp_def, ι] using hfx, by simp [ι]⟩
  rw [← himg]; exact hKV.image (continuous_const.add continuous_subtypeVal)

/-- Norm coercivity along an affine subspace `x₀ + V` when `f` is globally convex, critical along
`V` at `x₀`, and strictly convex on `Metric.ball x₀ r ∩ {x | x - x₀ ∈ V}`. -/
theorem exists_norm_le_le_inter_affine_of_hasFDerivAt_zero_on_submodule [FiniteDimensional ℝ E]
    {f : E → ℝ} {g : E →L[ℝ] ℝ} {x₀ : E} {r : ℝ} (V : Submodule ℝ E)
    (hf : ConvexOn ℝ Set.univ f) (hf' : HasFDerivAt f g x₀) (hgV : ∀ v ∈ V, g v = 0)
    (hr : 0 < r) (hstrict : StrictConvexOn ℝ (Metric.ball x₀ r ∩ {x : E | x - x₀ ∈ V}) f)
    (M : ℝ) : ∃ R : ℝ, ∀ x : E, x - x₀ ∈ V → R ≤ ‖x‖ → M ≤ f x := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp
    (isCompact_sublevel_inter_affine_of_hasFDerivAt_zero_on_submodule V hf hf' hgV hr
      hstrict M).isBounded
  refine ⟨R + 1, fun x hxV hx ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hmem : x ∈ Metric.closedBall (0 : E) R := hR ⟨hxV, hlt.le⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hmem; linarith

/-- `C²` Hessian-on-submodule specialization: compact affine sublevels when `f` is `C²` on
`Metric.ball x₀ r` and its Hessian is strictly positive-definite along `V \ {0}`. -/
theorem isCompact_sublevel_inter_affine_of_hasFDerivAt_zero_of_hessian_pos_on_submodule
    [FiniteDimensional ℝ E] {f : E → ℝ} {g : E →L[ℝ] ℝ} {x₀ : E} {r : ℝ} (V : Submodule ℝ E)
    (hf : ConvexOn ℝ Set.univ f) (hf' : HasFDerivAt f g x₀) (hgV : ∀ v ∈ V, g v = 0)
    (hr : 0 < r) (hf2 : ContDiffOn ℝ 2 f (Metric.ball x₀ r))
    (hpos : ∀ z ∈ Metric.ball x₀ r, z - x₀ ∈ V → ∀ v ∈ V, v ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ f) z v v) (C : ℝ) :
    IsCompact {x : E | x - x₀ ∈ V ∧ f x ≤ C} := by
  refine isCompact_sublevel_inter_affine_of_hasFDerivAt_zero_on_submodule V hf hf' hgV hr ?_ C
  have hconv_set : Convex ℝ (Metric.ball x₀ r ∩ {x : E | x - x₀ ∈ V}) :=
    (convex_ball x₀ r).inter fun x hx y hy a b _ _ hab ↦ by
      change (a • x + b • y) - x₀ ∈ V
      rw [show (a • x + b • y) - x₀ = a • (x - x₀) + b • (y - x₀) by
        calc (a • x + b • y) - x₀ = (a • x + b • y) - (a + b) • x₀ := by rw [hab, one_smul]
          _ = a • (x - x₀) + b • (y - x₀) := by module]
      exact V.add_mem (V.smul_mem a hx) (V.smul_mem b hy)
  refine ⟨hconv_set, fun y hy x hx hne a b ha hb hab ↦ ?_⟩
  let v : E := x - y
  have hvV : v ∈ V := by
    change x - y ∈ V; rw [show x - y = (x - x₀) - (y - x₀) by abel]; exact V.sub_mem hx.2 hy.2
  let D : Set ℝ := (fun t : ℝ ↦ y + t • v) ⁻¹' Metric.ball x₀ r
  have hD_open : IsOpen D := Metric.isOpen_ball.preimage (by fun_prop)
  have hD_conv : Convex ℝ D := by
    rw [show D = AffineMap.lineMap y x ⁻¹' Metric.ball x₀ r by
      ext t; simp only [D, mem_preimage, v, AffineMap.lineMap_apply_module]
      exact iff_of_eq (congrArg (· ∈ Metric.ball x₀ r) (by module))]
    exact (convex_ball x₀ r).affine_preimage _
  have hline1 : ∀ t ∈ D, HasDerivAt (fun s : ℝ ↦ f (y + s • v)) (fderiv ℝ f (y + t • v) v) t :=
    fun t ht ↦ ((hf2.contDiffAt (Metric.isOpen_ball.mem_nhds ht)).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      (by simpa using ((hasDerivAt_id t).smul_const v).const_add y)
  have hline2 : ∀ t ∈ D, HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (y + s • v) v)
      (fderiv ℝ (fderiv ℝ f) (y + t • v) v v) t := fun t ht ↦ by
    simpa [Function.comp_def] using (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t
      ((((hf2.contDiffAt (Metric.isOpen_ball.mem_nhds ht)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
        (by simpa using ((hasDerivAt_id t).smul_const v).const_add y))
  have hsc : StrictConvexOn ℝ D (fun t : ℝ ↦ f (y + t • v)) :=
    strictConvexOn_of_deriv2_pos' hD_conv
      (fun t ht ↦ (hline1 t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
        have hev : deriv (fun s : ℝ ↦ f (y + s • v)) =ᶠ[𝓝 t] fun s ↦ fderiv ℝ f (y + s • v) v := by
          filter_upwards [hD_open.mem_nhds ht] with s hs using (hline1 s hs).deriv
        change 0 < deriv (deriv (fun s : ℝ ↦ f (y + s • v))) t
        rw [hev.deriv_eq, (hline2 t ht).deriv]
        have hmemV : (y + t • v) - x₀ ∈ V := by
          rw [show (y + t • v) - x₀ = (y - x₀) + t • v by abel]
          exact V.add_mem hy.2 (V.smul_mem t hvV)
        exact hpos (y + t • v) ht hmemV v hvV (sub_ne_zero.mpr hne.symm)
  have hcomb : y + b • v = a • y + b • x := by
    dsimp [v]; rw [show a = 1 - b by linarith]; module
  have hxv : y + v = x := add_sub_cancel y x
  simpa [hcomb, hxv] using
    hsc.2 (by simpa [D] using hy.1) (by simpa [D, v] using hx.1) zero_ne_one ha hb hab

/-- `C²` Hessian-on-submodule specialization: norm coercivity along `x₀ + V`. -/
theorem exists_norm_le_le_inter_affine_of_hasFDerivAt_zero_of_hessian_pos_on_submodule
    [FiniteDimensional ℝ E] {f : E → ℝ} {g : E →L[ℝ] ℝ} {x₀ : E} {r : ℝ} (V : Submodule ℝ E)
    (hf : ConvexOn ℝ Set.univ f) (hf' : HasFDerivAt f g x₀) (hgV : ∀ v ∈ V, g v = 0)
    (hr : 0 < r) (hf2 : ContDiffOn ℝ 2 f (Metric.ball x₀ r))
    (hpos : ∀ z ∈ Metric.ball x₀ r, z - x₀ ∈ V → ∀ v ∈ V, v ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ f) z v v) (M : ℝ) :
    ∃ R : ℝ, ∀ x : E, x - x₀ ∈ V → R ≤ ‖x‖ → M ≤ f x := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp
    (isCompact_sublevel_inter_affine_of_hasFDerivAt_zero_of_hessian_pos_on_submodule V hf
      hf' hgV hr hf2 hpos M).isBounded
  refine ⟨R + 1, fun x hxV hx ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hmem : x ∈ Metric.closedBall (0 : E) R := hR ⟨hxV, hlt.le⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hmem; linarith

/-! ### Concave duals (compact superlevels and decay at infinity) -/

/-- Compact superlevel sets `{x : E | C ≤ f x}` for a globally concave function with
`HasFDerivAt f 0 x₀` and local strict concavity on `Metric.ball x₀ r`. -/
theorem isCompact_superlevel_of_hasFDerivAt_zero_of_strictConcaveOn [FiniteDimensional ℝ E]
    {f : E → ℝ} {x₀ : E} {r : ℝ} (hf : ConcaveOn ℝ Set.univ f)
    (hf' : HasFDerivAt f (0 : E →L[ℝ] ℝ) x₀)
    (hr : 0 < r) (hstrict : StrictConcaveOn ℝ (Metric.ball x₀ r) f) (C : ℝ) :
    IsCompact {x : E | C ≤ f x} := by
  convert isCompact_sublevel_of_hasFDerivAt_zero_of_strictConvexOn hf.neg
    (by simpa using hf'.neg) hr hstrict.neg (-C) using 1
  ext x; simp

/-- Decay to `-∞` along `cocompact E` for a globally concave function with `HasFDerivAt f 0 x₀` and
local strict concavity on `Metric.ball x₀ r`. -/
theorem tendsto_cocompact_atBot_of_hasFDerivAt_zero_of_strictConcaveOn [FiniteDimensional ℝ E]
    {f : E → ℝ} {x₀ : E} {r : ℝ} (hf : ConcaveOn ℝ Set.univ f)
    (hf' : HasFDerivAt f (0 : E →L[ℝ] ℝ) x₀)
    (hr : 0 < r) (hstrict : StrictConcaveOn ℝ (Metric.ball x₀ r) f) :
    Tendsto f (cocompact E) atBot := by
  rw [tendsto_atBot]
  exact fun C ↦ Filter.mem_of_superset
    (isCompact_superlevel_of_hasFDerivAt_zero_of_strictConcaveOn hf hf' hr hstrict
      C).compl_mem_cocompact fun _ hx ↦ (lt_of_not_ge hx).le

private lemma hessian_neg_fn {f : E → ℝ} (z v : E) :
    fderiv ℝ (fderiv ℝ (fun x ↦ -f x)) z v v = -(fderiv ℝ (fderiv ℝ f) z v v) := by
  have h1 : fderiv ℝ (fun x ↦ -f x) = -(fderiv ℝ f) := by
    ext y w; simp
  rw [h1, fderiv_neg]; rfl

/-- `C²` negative-definite Hessian specialization: compact superlevels `{x : E | C ≤ f x}`. -/
theorem isCompact_superlevel_of_hasFDerivAt_zero_of_hessian_neg [FiniteDimensional ℝ E]
    {f : E → ℝ} {x₀ : E} {r : ℝ} (hf : ConcaveOn ℝ Set.univ f)
    (hf' : HasFDerivAt f (0 : E →L[ℝ] ℝ) x₀)
    (hr : 0 < r) (hf2 : ContDiffOn ℝ 2 f (Metric.ball x₀ r))
    (hneg : ∀ z ∈ Metric.ball x₀ r, ∀ v : E, v ≠ 0 → fderiv ℝ (fderiv ℝ f) z v v < 0) (C : ℝ) :
    IsCompact {x : E | C ≤ f x} := by
  have hpos : ∀ z ∈ Metric.ball x₀ r, ∀ v : E, v ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (fun x ↦ -f x)) z v v := fun z hz v hv ↦ by
    rw [hessian_neg_fn]; exact neg_pos.mpr (hneg z hz v hv)
  convert isCompact_sublevel_of_hasFDerivAt_zero_of_hessian_pos hf.neg
    (by simpa using hf'.neg) hr hf2.neg hpos (-C) using 1
  ext x; simp

/-- `C²` negative-definite Hessian specialization: `Tendsto f (cocompact E) atBot`. -/
theorem tendsto_cocompact_atBot_of_hasFDerivAt_zero_of_hessian_neg [FiniteDimensional ℝ E]
    {f : E → ℝ} {x₀ : E} {r : ℝ} (hf : ConcaveOn ℝ Set.univ f)
    (hf' : HasFDerivAt f (0 : E →L[ℝ] ℝ) x₀)
    (hr : 0 < r) (hf2 : ContDiffOn ℝ 2 f (Metric.ball x₀ r))
    (hneg : ∀ z ∈ Metric.ball x₀ r, ∀ v : E, v ≠ 0 → fderiv ℝ (fderiv ℝ f) z v v < 0) :
    Tendsto f (cocompact E) atBot := by
  rw [tendsto_atBot]
  exact fun C ↦ Filter.mem_of_superset
    (isCompact_superlevel_of_hasFDerivAt_zero_of_hessian_neg hf hf' hr hf2 hneg
      C).compl_mem_cocompact fun _ hx ↦ (lt_of_not_ge hx).le

/-- Affine-subspace concave dual: compactness of `{x : E | x - x₀ ∈ V ∧ C ≤ f x}` from global
concavity, vanishing directional derivative along `V` at `x₀`, and strict concavity on
`Metric.ball x₀ r ∩ {x | x - x₀ ∈ V}`. -/
theorem isCompact_superlevel_inter_affine_of_hasFDerivAt_zero_on_submodule [FiniteDimensional ℝ E]
    {f : E → ℝ} {g : E →L[ℝ] ℝ} {x₀ : E} {r : ℝ} (V : Submodule ℝ E)
    (hf : ConcaveOn ℝ Set.univ f) (hf' : HasFDerivAt f g x₀) (hgV : ∀ v ∈ V, g v = 0)
    (hr : 0 < r) (hstrict : StrictConcaveOn ℝ (Metric.ball x₀ r ∩ {x : E | x - x₀ ∈ V}) f)
    (C : ℝ) : IsCompact {x : E | x - x₀ ∈ V ∧ C ≤ f x} := by
  convert isCompact_sublevel_inter_affine_of_hasFDerivAt_zero_on_submodule V hf.neg hf'.neg
    (fun v hv ↦ by simp [hgV v hv]) hr hstrict.neg (-C) using 1
  ext x; simp

/-- Affine-subspace `C²` negative-definite Hessian specialization: compactness of
`{x : E | x - x₀ ∈ V ∧ C ≤ f x}`. -/
theorem isCompact_superlevel_inter_affine_of_hasFDerivAt_zero_of_hessian_neg_on_submodule
    [FiniteDimensional ℝ E] {f : E → ℝ} {g : E →L[ℝ] ℝ} {x₀ : E} {r : ℝ} (V : Submodule ℝ E)
    (hf : ConcaveOn ℝ Set.univ f) (hf' : HasFDerivAt f g x₀) (hgV : ∀ v ∈ V, g v = 0)
    (hr : 0 < r) (hf2 : ContDiffOn ℝ 2 f (Metric.ball x₀ r))
    (hneg : ∀ z ∈ Metric.ball x₀ r, z - x₀ ∈ V → ∀ v ∈ V, v ≠ 0 →
      fderiv ℝ (fderiv ℝ f) z v v < 0) (C : ℝ) :
    IsCompact {x : E | x - x₀ ∈ V ∧ C ≤ f x} := by
  have hpos : ∀ z ∈ Metric.ball x₀ r, z - x₀ ∈ V → ∀ v ∈ V, v ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (fun x ↦ -f x)) z v v := fun z hz hzV v hvV hv ↦ by
    rw [hessian_neg_fn]; exact neg_pos.mpr (hneg z hz hzV v hvV hv)
  convert isCompact_sublevel_inter_affine_of_hasFDerivAt_zero_of_hessian_pos_on_submodule V hf.neg
    hf'.neg (fun v hv ↦ by simp [hgV v hv]) hr hf2.neg hpos (-C) using 1
  ext x; simp

end CoercivityAndCompactSublevels

/-! ### Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

open scoped InnerProductSpace

/-- On any real inner product space `F`, the squared norm `x ↦ ‖x‖ ^ 2` is globally strictly
convex. -/
theorem strictConvexOn_univ_norm_sq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    StrictConvexOn ℝ Set.univ (fun x : F ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hid : ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
    have h1 := norm_add_sq_real (a • x) (b • y)
    have h2 := norm_sub_sq_real x y
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le,
      real_inner_smul_left, real_inner_smul_right] at h1
    calc ‖a • x + b • y‖ ^ 2
        = (a * ‖x‖) ^ 2 + 2 * (a * (b * ⟪x, y⟫_ℝ)) + (b * ‖y‖) ^ 2 := h1
      _ = a * (a + b) * ‖x‖ ^ 2 + b * (a + b) * ‖y‖ ^ 2 -
            a * b * (‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2) := by ring
      _ = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by rw [hab, h2]; ring
  have hpos : 0 < a * b * ‖x - y‖ ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)))
  simp only [smul_eq_mul]; linarith

/-- Active `[Nontrivial]` coercivity witness: on `EuclideanSpace ℝ (Fin 2)`, every sublevel set of
`x ↦ ‖x‖ ^ 2` is compact via `isCompact_sublevel_of_hasFDerivAt_zero_of_strictConvexOn`. -/
theorem isCompact_sublevel_norm_sq (C : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ^ 2 ≤ C} := by
  have hstrict := strictConvexOn_univ_norm_sq (F := EuclideanSpace ℝ (Fin 2))
  have hf0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) hε] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hval : ‖(‖(0 : EuclideanSpace ℝ (Fin 2)) + h‖ ^ 2 -
        ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 -
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) h)‖ = ‖h‖ * ‖h‖ := by
      simp [zero_apply, sq]
    rw [hval]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  exact isCompact_sublevel_of_hasFDerivAt_zero_of_strictConvexOn hstrict.convexOn hf0 one_pos
    (hstrict.subset (subset_univ _) (convex_ball 0 1)) C

/-- Hypothesis-sharpness witness for local strict convexity: on `EuclideanSpace ℝ (Fin 2)`, the
smooth globally convex function `x ↦ (x.ofLp 0) ^ 2` has `HasFDerivAt · 0 0`, yet its `0`-sublevel
set is noncompact because local strict convexity fails along the second coordinate axis. -/
theorem not_isCompact_sublevel_coord_sq :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x.ofLp 0) ^ 2) ∧
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x.ofLp 0) ^ 2)
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 ∧
      ¬ IsCompact {x : EuclideanSpace ℝ (Fin 2) | (x.ofLp 0) ^ 2 ≤ 0} := by
  have hconv : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x.ofLp 0) ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hdiff : a * (x.ofLp 0) ^ 2 + b * (y.ofLp 0) ^ 2 -
        (a * x.ofLp 0 + b * y.ofLp 0) ^ 2 = a * b * (x.ofLp 0 - y.ofLp 0) ^ 2 := by
      calc a * (x.ofLp 0) ^ 2 + b * (y.ofLp 0) ^ 2 - (a * x.ofLp 0 + b * y.ofLp 0) ^ 2
          = a * (a + b) * (x.ofLp 0) ^ 2 + b * (a + b) * (y.ofLp 0) ^ 2 -
              (a * x.ofLp 0 + b * y.ofLp 0) ^ 2 := by rw [hab, mul_one, mul_one]
        _ = a * b * (x.ofLp 0 - y.ofLp 0) ^ 2 := by ring
    have hnn : 0 ≤ a * b * (x.ofLp 0 - y.ofLp 0) ^ 2 := by positivity
    have happ : (a • x + b • y).ofLp 0 = a * x.ofLp 0 + b * y.ofLp 0 := rfl
    rw [happ]; linarith
  have hf0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x.ofLp 0) ^ 2)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) hε] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hcoord : |h.ofLp 0| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h 0
    have h0 : ((0 : EuclideanSpace ℝ (Fin 2)).ofLp 0) = 0 := rfl
    have hval : ‖(((0 : EuclideanSpace ℝ (Fin 2)) + h).ofLp 0) ^ 2 -
        ((0 : EuclideanSpace ℝ (Fin 2)).ofLp 0) ^ 2 -
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) h‖ = |h.ofLp 0| * |h.ofLp 0| := by
      rw [zero_add, h0, zero_apply, sub_zero, show (0 : ℝ) ^ 2 = 0 by ring, sub_zero,
        Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, sq]
    rw [hval]
    exact (mul_self_le_mul_self (abs_nonneg _) hcoord).trans
      (mul_le_mul_of_nonneg_right hh.le (norm_nonneg h))
  refine ⟨hconv, hf0, fun hK ↦ ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, max R 0 + 1]
  have hx_mem : x ∈ {y : EuclideanSpace ℝ (Fin 2) | (y.ofLp 0) ^ 2 ≤ 0} := by
    change (x.ofLp 0) ^ 2 ≤ 0; simp [x]
  have hx_le : ‖x‖ ≤ R := hR x hx_mem
  have hx1 : max R 0 + 1 ≤ ‖x‖ := by
    have hle := PiLp.norm_apply_le x 1
    simpa [x, Real.norm_eq_abs, abs_of_pos (show 0 < max R 0 + 1 by positivity)] using hle
  linarith [le_max_left R 0]

/-- Hypothesis-sharpness witness for the critical global minimizer: on `ℝ`, `Real.exp` is globally
strictly convex, yet `{x : ℝ | Real.exp x ≤ 1}` is noncompact because `Real.exp` has no critical
point or global minimum. -/
theorem not_isCompact_sublevel_exp :
    StrictConvexOn ℝ Set.univ Real.exp ∧ ¬ IsCompact {x : ℝ | Real.exp x ≤ 1} := by
  refine ⟨strictConvexOn_exp, fun hK ↦ ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  let x : ℝ := -(max R 0 + 1)
  have hx_mem : x ∈ {y : ℝ | Real.exp y ≤ 1} := by
    change Real.exp x ≤ 1
    exact Real.exp_le_one_iff.mpr (by dsimp [x]; linarith [le_max_right R 0])
  have hx_le : ‖x‖ ≤ R := hR x hx_mem
  rw [Real.norm_eq_abs, show |x| = max R 0 + 1 by
    dsimp [x]; rw [abs_neg, abs_of_pos (by positivity)]] at hx_le
  linarith [le_max_left R 0]

end Witnesses

end Convex
