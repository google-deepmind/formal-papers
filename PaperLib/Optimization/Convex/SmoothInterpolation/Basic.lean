/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.Conic.SemidefiniteCone

import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Smooth and Strongly Convex Interpolation

Exact finite-point interpolation conditions of Taylor–Hendrickx–Glineur for globally convex
`L`-smooth functions and `μ`-strongly convex `L`-smooth functions on arbitrary real inner product
spaces (without completeness or finite-dimensionality assumptions), proved via Hilbert-space
Moreau–Yosida regularization and orthogonal subspace projection, together with Gram-matrix
positive-semidefinite reformulations and `[Nontrivial]` non-vacuity and sharpness witnesses.

## Main definitions

* `PaperLib.Optimization.IsSmoothConvexInterpolable`: Taylor–Hendrickx–Glineur `L`-smooth convex
  interpolation predicate on a real inner product space.
* `PaperLib.Optimization.IsSmoothStronglyConvexInterpolable`: Taylor–Hendrickx–Glineur
  `(μ, L)`-smooth strongly convex interpolation predicate on a real inner product space.

## Main results

* `PaperLib.Optimization.eq_of_isSmoothConvexInterpolable`,
  `PaperLib.Optimization.isSmoothStronglyConvexInterpolable_zero_iff`,
  `PaperLib.Optimization.isSmoothStronglyConvexInterpolable_iff_shift`,
  `PaperLib.Optimization.eq_of_isSmoothStronglyConvexInterpolable`,
  `PaperLib.Optimization.isSmoothStronglyConvexInterpolable_iff_expanded`, and parameter
  monotonicity / affine, scaling, reindexing, and isometry invariances.
* `PaperLib.Optimization.isSmoothConvexInterpolable_of_convexOn_hasLipschitzGrad`,
  `PaperLib.Optimization.isSmoothStronglyConvexInterpolable_of_strongConvexOn_hasLipschitzGrad`:
  necessity on arbitrary real inner product spaces.
* `exists_convexOn_hasLipschitzGrad_of_isSmoothConvexInterpolable`,
  `exists_strongConvexOn_hasLipschitzGrad_of_isSmoothStronglyConvexInterpolable`,
  `isSmoothConvexInterpolable_iff_exists_convexOn_hasLipschitzGrad`,
  `isSmoothStronglyConvexInterpolable_iff_exists_strongConvexOn_hasLipschitzGrad` (in
  `PaperLib.Optimization`): sufficiency and exact `_iff` extension characterizations.
* `PaperLib.Optimization.isSmoothConvexInterpolable_gram_iff`,
  `PaperLib.Optimization.isSmoothStronglyConvexInterpolable_gram_iff`.
* `PaperLib.Optimization.exists_nontrivial_isSmoothConvexInterpolable`,
  `PaperLib.Optimization.exists_nontrivial_isSmoothStronglyConvexInterpolable`,
  `PaperLib.Optimization.exists_nontrivial_cocoercive_not_isSmoothConvexInterpolable`,
  `PaperLib.Optimization.exists_nontrivial_not_isSmoothStronglyConvexInterpolable`.

## References

* A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Smooth strongly convex interpolation and exact
  worst-case performance of first-order methods", *Mathematical Programming* 161 (2017), 307–345.
  `doi:10.1007/s10107-016-1009-3`
* Y. Drori and M. Teboulle, "Performance of first-order methods for smooth convex minimization:
  a novel approach", *Mathematical Programming* 145 (2014), 451–482.
  `doi:10.1007/s10107-013-0653-0`
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017. `doi:10.1007/978-3-319-48311-5`
* Y. Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer, 2018.
  `doi:10.1007/978-3-319-91578-4`
* Baptiste Goujaud, Aymeric Dieuleveut, Adrien Taylor, *Counter-examples in first-order
  optimization: a constructive approach*, arXiv:2303.10503 (2023) (source licensed under CC0
  1.0).
-/

public section

open Set
open scoped InnerProductSpace NNReal

namespace PaperLib.Optimization

/-! ### Interpolation predicates, algebraic equivalences, and invariances -/

section Definitions

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Taylor–Hendrickx–Glineur `L`-smooth convex interpolation condition for points `x`, gradients
`g`, and function values `fVal` on a real inner product space: for all `i, j : ι`,
`fVal j + ⟪g j, x i - x j⟫_ℝ + 1 / (2 * L) * ‖g i - g j‖ ^ 2 ≤ fVal i`. -/
def IsSmoothConvexInterpolable (L : ℝ) (x g : ι → E) (fVal : ι → ℝ) : Prop :=
  ∀ i j : ι, fVal j + ⟪g j, x i - x j⟫_ℝ + 1 / (2 * L) * ‖g i - g j‖ ^ 2 ≤ fVal i

/-- Definitional equality for `PaperLib.Optimization.IsSmoothConvexInterpolable`. -/
theorem isSmoothConvexInterpolable_def (L : ℝ) (x g : ι → E) (fVal : ι → ℝ) :
    IsSmoothConvexInterpolable L x g fVal =
      (∀ i j : ι, fVal j + ⟪g j, x i - x j⟫_ℝ + 1 / (2 * L) * ‖g i - g j‖ ^ 2 ≤ fVal i) := by
  rfl

/-- Logical characterization of `PaperLib.Optimization.IsSmoothConvexInterpolable`. -/
@[grind =]
theorem isSmoothConvexInterpolable_iff {L : ℝ} {x g : ι → E} {fVal : ι → ℝ} :
    IsSmoothConvexInterpolable L x g fVal ↔
      ∀ i j : ι, fVal j + ⟪g j, x i - x j⟫_ℝ + 1 / (2 * L) * ‖g i - g j‖ ^ 2 ≤ fVal i :=
  Iff.rfl

/-- Taylor–Hendrickx–Glineur `(μ, L)`-smooth strongly convex interpolation condition for points `x`,
gradients `g`, and function values `fVal` on a real inner product space: for all `i, j : ι`,
`fVal j + ⟪g j, x i - x j⟫_ℝ + μ / 2 * ‖x i - x j‖ ^ 2 +
1 / (2 * (L - μ)) * ‖(g i - g j) - μ • (x i - x j)‖ ^ 2 ≤ fVal i`. -/
def IsSmoothStronglyConvexInterpolable (μ L : ℝ) (x g : ι → E) (fVal : ι → ℝ) : Prop :=
  ∀ i j : ι,
    fVal j + ⟪g j, x i - x j⟫_ℝ + μ / 2 * ‖x i - x j‖ ^ 2 +
      1 / (2 * (L - μ)) * ‖(g i - g j) - μ • (x i - x j)‖ ^ 2 ≤ fVal i

/-- Definitional equality for `PaperLib.Optimization.IsSmoothStronglyConvexInterpolable`. -/
theorem isSmoothStronglyConvexInterpolable_def (μ L : ℝ) (x g : ι → E) (fVal : ι → ℝ) :
    IsSmoothStronglyConvexInterpolable μ L x g fVal =
      (∀ i j : ι,
        fVal j + ⟪g j, x i - x j⟫_ℝ + μ / 2 * ‖x i - x j‖ ^ 2 +
          1 / (2 * (L - μ)) * ‖(g i - g j) - μ • (x i - x j)‖ ^ 2 ≤ fVal i) := by
  rfl

/-- Logical characterization of `PaperLib.Optimization.IsSmoothStronglyConvexInterpolable`. -/
@[grind =]
theorem isSmoothStronglyConvexInterpolable_iff {μ L : ℝ} {x g : ι → E} {fVal : ι → ℝ} :
    IsSmoothStronglyConvexInterpolable μ L x g fVal ↔
      ∀ i j : ι,
        fVal j + ⟪g j, x i - x j⟫_ℝ + μ / 2 * ‖x i - x j‖ ^ 2 +
          1 / (2 * (L - μ)) * ‖(g i - g j) - μ • (x i - x j)‖ ^ 2 ≤ fVal i :=
  Iff.rfl

end Definitions

section AlgebraAndInvariances

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Point consistency for `L`-smooth convex interpolation (`0 < L`): coinciding sample points
force coinciding gradients and function values. -/
theorem eq_of_isSmoothConvexInterpolable {L : ℝ} (hL : 0 < L) {x g : ι → E} {fVal : ι → ℝ}
    (h : IsSmoothConvexInterpolable L x g fVal) {i j : ι} (hx : x i = x j) :
    g i = g j ∧ fVal i = fVal j := by
  have h1 := h i j
  have h2 := h j i
  rw [hx, sub_self, inner_zero_right, add_zero] at h1 h2
  rw [norm_sub_rev (g j) (g i)] at h2
  have hpos : 0 < 1 / (2 * L) := by positivity
  have hnorm_le : 1 / (2 * L) * ‖g i - g j‖ ^ 2 ≤ 0 := by linarith
  have hsq_le : ‖g i - g j‖ ^ 2 ≤ 0 :=
    le_of_mul_le_mul_left (by simpa only [mul_zero] using hnorm_le) hpos
  have hg : g i = g j := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm hsq_le (sq_nonneg _))))
  rw [hg, sub_self, norm_zero, sq, mul_zero, mul_zero, add_zero] at h1 h2
  exact ⟨hg, le_antisymm h2 h1⟩

/-- Precomposition preserves `PaperLib.Optimization.IsSmoothConvexInterpolable`. -/
theorem isSmoothConvexInterpolable_comp {ι' : Type*} {L : ℝ} {x g : ι → E} {fVal : ι → ℝ}
    (h : IsSmoothConvexInterpolable L x g fVal) (φ : ι' → ι) :
    IsSmoothConvexInterpolable L (x ∘ φ) (g ∘ φ) (fVal ∘ φ) :=
  fun i j ↦ h (φ i) (φ j)

/-- Reindexing by an equivalence preserves `PaperLib.Optimization.IsSmoothConvexInterpolable`. -/
theorem isSmoothConvexInterpolable_comp_equiv_iff {ι' : Type*} {L : ℝ} {x g : ι → E}
    {fVal : ι → ℝ} (e : ι' ≃ ι) :
    IsSmoothConvexInterpolable L (x ∘ e) (g ∘ e) (fVal ∘ e) ↔
      IsSmoothConvexInterpolable L x g fVal :=
  ⟨fun h i j ↦ by simpa [Function.comp_apply] using h (e.symm i) (e.symm j),
    fun h ↦ isSmoothConvexInterpolable_comp h e⟩

/-- Monotonicity of `PaperLib.Optimization.IsSmoothConvexInterpolable` in `L` (`0 < L ≤ L'`). -/
theorem isSmoothConvexInterpolable_mono {L L' : ℝ} (hL : 0 < L) (hLL' : L ≤ L')
    {x g : ι → E} {fVal : ι → ℝ} (h : IsSmoothConvexInterpolable L x g fVal) :
    IsSmoothConvexInterpolable L' x g fVal := by
  intro i j
  have hcoef : 1 / (2 * L') ≤ 1 / (2 * L) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have hterm : 1 / (2 * L') * ‖g i - g j‖ ^ 2 ≤ 1 / (2 * L) * ‖g i - g j‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  linarith [h i j]

/-- Full affine invariance of `PaperLib.Optimization.IsSmoothConvexInterpolable`: translating
inputs by `x₀`, shifting gradients by `v₀`, and tilting values by `i ↦ ⟪v₀, x i⟫_ℝ + c₀`. -/
theorem isSmoothConvexInterpolable_add_affine_iff (L : ℝ) (x g : ι → E) (fVal : ι → ℝ)
    (x₀ v₀ : E) (c₀ : ℝ) :
    IsSmoothConvexInterpolable L (fun i ↦ x i + x₀) (fun i ↦ g i + v₀)
      (fun i ↦ fVal i + ⟪v₀, x i⟫_ℝ + c₀) ↔ IsSmoothConvexInterpolable L x g fVal := by
  refine forall₂_congr fun i j ↦ ?_
  rw [show (x i + x₀) - (x j + x₀) = x i - x j by abel,
    show (g i + v₀) - (g j + v₀) = g i - g j by abel,
    show ⟪g j + v₀, x i - x j⟫_ℝ = ⟪g j, x i - x j⟫_ℝ + ⟪v₀, x i⟫_ℝ - ⟪v₀, x j⟫_ℝ by
      simp only [inner_add_left, inner_sub_right]; ring]
  constructor <;> intro h <;> linarith

/-- Positive vertical scaling invariance of `PaperLib.Optimization.IsSmoothConvexInterpolable`. -/
theorem isSmoothConvexInterpolable_smul_pos_iff {c : ℝ} (hc : 0 < c) (L : ℝ) (x g : ι → E)
    (fVal : ι → ℝ) :
    IsSmoothConvexInterpolable (c * L) x (fun i ↦ c • g i) (fun i ↦ c * fVal i) ↔
      IsSmoothConvexInterpolable L x g fVal := by
  refine forall₂_congr fun i j ↦ ?_
  have hin : ⟪c • g j, x i - x j⟫_ℝ = c * ⟪g j, x i - x j⟫_ℝ := real_inner_smul_left (g j) _ c
  have hnorm : 1 / (2 * (c * L)) * ‖c • g i - c • g j‖ ^ 2 =
      c * (1 / (2 * L) * ‖g i - g j‖ ^ 2) := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, mul_pow]
    by_cases hL : L = 0
    · simp [hL]
    · field_simp [hc.ne', hL]
  rw [hin, hnorm, show c * fVal j + c * ⟪g j, x i - x j⟫_ℝ + c * (1 / (2 * L) * ‖g i - g j‖ ^ 2) =
    c * (fVal j + ⟪g j, x i - x j⟫_ℝ + 1 / (2 * L) * ‖g i - g j‖ ^ 2) by ring]
  exact mul_le_mul_iff_right₀ hc

/-- Nonzero domain rescaling invariance of `PaperLib.Optimization.IsSmoothConvexInterpolable`. -/
theorem isSmoothConvexInterpolable_domain_smul_iff {a : ℝ} (ha : a ≠ 0) (L : ℝ) (x g : ι → E)
    (fVal : ι → ℝ) :
    IsSmoothConvexInterpolable (L / a ^ 2) (fun i ↦ a • x i) (fun i ↦ a⁻¹ • g i) fVal ↔
      IsSmoothConvexInterpolable L x g fVal := by
  refine forall₂_congr fun i j ↦ ?_
  have hin : ⟪a⁻¹ • g j, a • x i - a • x j⟫_ℝ = ⟪g j, x i - x j⟫_ℝ := by
    rw [← smul_sub, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      inv_mul_cancel₀ ha, one_mul]
  have hnorm : 1 / (2 * (L / a ^ 2)) * ‖a⁻¹ • g i - a⁻¹ • g j‖ ^ 2 =
      1 / (2 * L) * ‖g i - g j‖ ^ 2 := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    by_cases hL : L = 0
    · simp [hL]
    · field_simp [ha, hL]
  rw [hin, hnorm]

/-- Linear-isometry invariance of `PaperLib.Optimization.IsSmoothConvexInterpolable`. -/
theorem isSmoothConvexInterpolable_linearIsometry_iff {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (T : E →ₗᵢ[ℝ] F) (L : ℝ) (x g : ι → E) (fVal : ι → ℝ) :
    IsSmoothConvexInterpolable L (fun i ↦ T (x i)) (fun i ↦ T (g i)) fVal ↔
      IsSmoothConvexInterpolable L x g fVal := by
  refine forall₂_congr fun i j ↦ ?_
  rw [← map_sub, ← map_sub, T.inner_map_map, T.norm_map]

/-- At `μ = 0`, `PaperLib.Optimization.IsSmoothStronglyConvexInterpolable` reduces to
`PaperLib.Optimization.IsSmoothConvexInterpolable`. -/
theorem isSmoothStronglyConvexInterpolable_zero_iff (L : ℝ) (x g : ι → E) (fVal : ι → ℝ) :
    IsSmoothStronglyConvexInterpolable 0 L x g fVal ↔ IsSmoothConvexInterpolable L x g fVal := by
  simp [IsSmoothStronglyConvexInterpolable, IsSmoothConvexInterpolable]

/-- Quadratic shift equivalence: `(μ, L)`-smooth strongly convex interpolability of `(x, g, fVal)`
is equivalent to `(L - μ)`-smooth convex interpolability of the quadratically shifted data
`(x, g - μ • x, fVal - (μ / 2) * ‖x‖ ^ 2)`. -/
theorem isSmoothStronglyConvexInterpolable_iff_shift (μ L : ℝ) (x g : ι → E) (fVal : ι → ℝ) :
    IsSmoothStronglyConvexInterpolable μ L x g fVal ↔
      IsSmoothConvexInterpolable (L - μ) x (fun i ↦ g i - μ • x i)
        (fun i ↦ fVal i - μ / 2 * ‖x i‖ ^ 2) := by
  refine forall₂_congr fun i j ↦ ?_
  have hdg : (g i - μ • x i) - (g j - μ • x j) = (g i - g j) - μ • (x i - x j) := by
    rw [smul_sub]; abel
  have hin : ⟪g j - μ • x j, x i - x j⟫_ℝ = ⟪g j, x i - x j⟫_ℝ - μ * ⟪x j, x i - x j⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left]
  have hnsq : ‖x i‖ ^ 2 = ‖x j‖ ^ 2 + 2 * ⟪x j, x i - x j⟫_ℝ + ‖x i - x j‖ ^ 2 := by
    simpa only [add_sub_cancel] using norm_add_sq_real (x j) (x i - x j)
  dsimp only
  rw [hdg, hin, hnsq]
  constructor <;> intro h <;> linarith

/-- Point consistency for `(μ, L)`-smooth strongly convex interpolation (`μ < L`): coinciding
sample points force coinciding gradients and function values. -/
theorem eq_of_isSmoothStronglyConvexInterpolable {μ L : ℝ} (hμL : μ < L) {x g : ι → E}
    {fVal : ι → ℝ} (h : IsSmoothStronglyConvexInterpolable μ L x g fVal) {i j : ι}
    (hx : x i = x j) : g i = g j ∧ fVal i = fVal j := by
  have hshift := (isSmoothStronglyConvexInterpolable_iff_shift μ L x g fVal).1 h
  obtain ⟨hg, hf⟩ := eq_of_isSmoothConvexInterpolable (sub_pos.2 hμL) hshift hx
  have hg' : g i = g j := by simpa [hx] using congrArg (· + μ • x i) hg
  have hf' : fVal i = fVal j := by rw [hx] at hf; linarith
  exact ⟨hg', hf'⟩

/-- Expanded Taylor–Hendrickx–Glineur characterization for `0 ≤ μ < L`:
`IsSmoothStronglyConvexInterpolable μ L x g fVal` holds iff for all `i, j : ι`,
`fVal j + ⟪g j, x i - x j⟫_ℝ + 1 / (2 * L) * ‖g i - g j‖ ^ 2 +
μ / (2 * (1 - μ / L)) * ‖(x i - x j) - L⁻¹ • (g i - g j)‖ ^ 2 ≤ fVal i`. -/
theorem isSmoothStronglyConvexInterpolable_iff_expanded {μ L : ℝ} (hμ : 0 ≤ μ) (hμL : μ < L)
    (x g : ι → E) (fVal : ι → ℝ) :
    IsSmoothStronglyConvexInterpolable μ L x g fVal ↔
      ∀ i j : ι,
        fVal j + ⟪g j, x i - x j⟫_ℝ + 1 / (2 * L) * ‖g i - g j‖ ^ 2 +
          μ / (2 * (1 - μ / L)) * ‖(x i - x j) - L⁻¹ • (g i - g j)‖ ^ 2 ≤ fVal i := by
  have hL : 0 < L := hμ.trans_lt hμL
  have hLm : L - μ ≠ 0 := (sub_pos.2 hμL).ne'
  have h1m : 1 - μ / L ≠ 0 := (sub_ne_zero.2 ((div_lt_one hL).2 hμL).ne')
  refine forall₂_congr fun i j ↦ ?_
  set dx : E := x i - x j
  set dg : E := g i - g j
  have hnorm1 : ‖dg - μ • dx‖ ^ 2 = ‖dg‖ ^ 2 - 2 * μ * ⟪dg, dx⟫_ℝ + μ ^ 2 * ‖dx‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hμ, real_inner_smul_right, mul_pow]; ring
  have hnorm2 : ‖dx - L⁻¹ • dg‖ ^ 2 =
      ‖dx‖ ^ 2 - 2 * L⁻¹ * ⟪dg, dx⟫_ℝ + (L⁻¹) ^ 2 * ‖dg‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL.le),
      real_inner_smul_right, real_inner_comm dx dg, mul_pow]; ring
  have hid : μ / 2 * ‖dx‖ ^ 2 + 1 / (2 * (L - μ)) * ‖dg - μ • dx‖ ^ 2 =
      1 / (2 * L) * ‖dg‖ ^ 2 + μ / (2 * (1 - μ / L)) * ‖dx - L⁻¹ • dg‖ ^ 2 := by
    rw [hnorm1, hnorm2]; field_simp [hL.ne', hLm, h1m]; ring
  rw [add_assoc (fVal j + ⟪g j, dx⟫_ℝ), add_assoc (fVal j + ⟪g j, dx⟫_ℝ), hid]

/-- Parameter monotonicity for `PaperLib.Optimization.IsSmoothStronglyConvexInterpolable`:
weakening strong convexity (`μ' ≤ μ`) and enlarging smoothness (`L ≤ L'`) preserves
interpolability when `μ < L`. -/
theorem isSmoothStronglyConvexInterpolable_mono {μ' μ L L' : ℝ} (hμ : μ' ≤ μ) (hμL : μ < L)
    (hLL' : L ≤ L') {x g : ι → E} {fVal : ι → ℝ}
    (h : IsSmoothStronglyConvexInterpolable μ L x g fVal) :
    IsSmoothStronglyConvexInterpolable μ' L' x g fVal := by
  intro i j
  set dx : E := x i - x j
  set dg : E := g i - g j
  have hLm : 0 < L - μ := sub_pos.2 hμL
  have hLm' : 0 < L - μ' := by linarith
  have hstepL :
      1 / (2 * (L' - μ')) * ‖dg - μ' • dx‖ ^ 2 ≤ 1 / (2 * (L - μ')) * ‖dg - μ' • dx‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) (by linarith))
      (sq_nonneg _)
  have hnorm_sub (c : ℝ) :
      ‖dg - c • dx‖ ^ 2 = ‖dg‖ ^ 2 - 2 * c * ⟪dg, dx⟫_ℝ + c ^ 2 * ‖dx‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right, mul_pow, sq_abs]; ring
  have hdiff_mu :
      (μ / 2 * ‖dx‖ ^ 2 + 1 / (2 * (L - μ)) * ‖dg - μ • dx‖ ^ 2) -
        (μ' / 2 * ‖dx‖ ^ 2 + 1 / (2 * (L - μ')) * ‖dg - μ' • dx‖ ^ 2) =
      (μ - μ') / (2 * (L - μ) * (L - μ')) * ‖L • dx - dg‖ ^ 2 := by
    have h3 : ‖L • dx - dg‖ ^ 2 = L ^ 2 * ‖dx‖ ^ 2 - 2 * L * ⟪dg, dx⟫_ℝ + ‖dg‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_left,
        real_inner_comm dx dg, mul_pow, sq_abs]; ring
    rw [hnorm_sub μ, hnorm_sub μ', h3]; field_simp [hLm.ne', hLm'.ne']; ring
  have hnn : 0 ≤ (μ - μ') / (2 * (L - μ) * (L - μ')) * ‖L • dx - dg‖ ^ 2 :=
    mul_nonneg (div_nonneg (sub_nonneg.2 hμ) (by positivity)) (sq_nonneg _)
  linarith [h i j]

/-- Precomposition preserves `PaperLib.Optimization.IsSmoothStronglyConvexInterpolable`. -/
theorem isSmoothStronglyConvexInterpolable_comp {ι' : Type*} {μ L : ℝ} {x g : ι → E}
    {fVal : ι → ℝ} (h : IsSmoothStronglyConvexInterpolable μ L x g fVal) (φ : ι' → ι) :
    IsSmoothStronglyConvexInterpolable μ L (x ∘ φ) (g ∘ φ) (fVal ∘ φ) :=
  fun i j ↦ h (φ i) (φ j)

/-- Reindexing by an equivalence preserves
`PaperLib.Optimization.IsSmoothStronglyConvexInterpolable`. -/
theorem isSmoothStronglyConvexInterpolable_comp_equiv_iff {ι' : Type*} {μ L : ℝ} {x g : ι → E}
    {fVal : ι → ℝ} (e : ι' ≃ ι) :
    IsSmoothStronglyConvexInterpolable μ L (x ∘ e) (g ∘ e) (fVal ∘ e) ↔
      IsSmoothStronglyConvexInterpolable μ L x g fVal :=
  ⟨fun h i j ↦ by simpa [Function.comp_apply] using h (e.symm i) (e.symm j),
    fun h ↦ isSmoothStronglyConvexInterpolable_comp h e⟩

/-- Full affine invariance of `PaperLib.Optimization.IsSmoothStronglyConvexInterpolable`:
translating inputs by `x₀`, shifting gradients by `v₀`, and tilting values by
`i ↦ ⟪v₀, x i⟫_ℝ + c₀`. -/
theorem isSmoothStronglyConvexInterpolable_add_affine_iff (μ L : ℝ) (x g : ι → E) (fVal : ι → ℝ)
    (x₀ v₀ : E) (c₀ : ℝ) :
    IsSmoothStronglyConvexInterpolable μ L (fun i ↦ x i + x₀) (fun i ↦ g i + v₀)
      (fun i ↦ fVal i + ⟪v₀, x i⟫_ℝ + c₀) ↔ IsSmoothStronglyConvexInterpolable μ L x g fVal := by
  refine forall₂_congr fun i j ↦ ?_
  rw [show (x i + x₀) - (x j + x₀) = x i - x j by abel,
    show (g i + v₀) - (g j + v₀) = g i - g j by abel,
    show ⟪g j + v₀, x i - x j⟫_ℝ = ⟪g j, x i - x j⟫_ℝ + ⟪v₀, x i⟫_ℝ - ⟪v₀, x j⟫_ℝ by
      simp only [inner_add_left, inner_sub_right]; ring]
  constructor <;> intro h <;> linarith

/-- Positive vertical scaling invariance of
`PaperLib.Optimization.IsSmoothStronglyConvexInterpolable`. -/
theorem isSmoothStronglyConvexInterpolable_smul_pos_iff {c : ℝ} (hc : 0 < c) (μ L : ℝ)
    (x g : ι → E) (fVal : ι → ℝ) :
    IsSmoothStronglyConvexInterpolable (c * μ) (c * L) x (fun i ↦ c • g i)
      (fun i ↦ c * fVal i) ↔ IsSmoothStronglyConvexInterpolable μ L x g fVal := by
  rw [isSmoothStronglyConvexInterpolable_iff_shift, isSmoothStronglyConvexInterpolable_iff_shift,
    show c * L - c * μ = c * (L - μ) by ring,
    show (fun i ↦ c • g i - (c * μ) • x i) = fun i ↦ c • (g i - μ • x i) by
      ext i; rw [smul_sub, mul_smul],
    show (fun i ↦ c * fVal i - c * μ / 2 * ‖x i‖ ^ 2) =
      fun i ↦ c * (fVal i - μ / 2 * ‖x i‖ ^ 2) by ext i; ring]
  exact isSmoothConvexInterpolable_smul_pos_iff hc (L - μ) x _ _

/-- Linear-isometry invariance of `PaperLib.Optimization.IsSmoothStronglyConvexInterpolable`. -/
theorem isSmoothStronglyConvexInterpolable_linearIsometry_iff {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (T : E →ₗᵢ[ℝ] F) (μ L : ℝ) (x g : ι → E) (fVal : ι → ℝ) :
    IsSmoothStronglyConvexInterpolable μ L (fun i ↦ T (x i)) (fun i ↦ T (g i)) fVal ↔
      IsSmoothStronglyConvexInterpolable μ L x g fVal := by
  refine forall₂_congr fun i j ↦ ?_
  rw [← map_sub, ← map_sub, ← map_smul, ← map_sub, T.inner_map_map, T.norm_map, T.norm_map]

end AlgebraAndInvariances

/-! ### Necessity of smooth and strongly convex interpolation -/

section Necessity

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Necessity of `L`-smooth convex interpolation**: evaluating any globally convex `L`-smooth
potential `f` (`0 < L`) with gradient `g` along any family `x : ι → E` yields `L`-smooth convex
interpolable data on an arbitrary real inner product space. -/
theorem isSmoothConvexInterpolable_of_convexOn_hasLipschitzGrad {L : ℝ} (hL : 0 < L)
    {f : E → ℝ} {g : E → E} (hf : ConvexOn ℝ Set.univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x : ι → E) :
    IsSmoothConvexInterpolable L x (fun i ↦ g (x i)) (fun i ↦ f (x i)) := by
  intro i j
  have hbr := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hL hf hsmooth.hasFDerivAt
    hsmooth.apply_le_add_inner_add_div_norm_sq (x j) (x i)
  linarith

/-- **Necessity of `(μ, L)`-smooth strongly convex interpolation**: evaluating any globally
`μ`-strongly convex `L`-smooth potential `f` (`μ < L`) with gradient `g` along any family
`x : ι → E` yields `(μ, L)`-smooth strongly convex interpolable data on an arbitrary real inner
product space. -/
theorem isSmoothStronglyConvexInterpolable_of_strongConvexOn_hasLipschitzGrad {μ L : ℝ}
    (hμL : μ < L) {f : E → ℝ} {g : E → E} (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x : ι → E) :
    IsSmoothStronglyConvexInterpolable μ L x (fun i ↦ g (x i)) (fun i ↦ f (x i)) := by
  rw [isSmoothStronglyConvexInterpolable_iff_shift]
  set fHat : E → ℝ := fun z ↦ f z - μ / 2 * ‖z‖ ^ 2
  set gHat : E → E := fun z ↦ g z - μ • z
  have hconv : ConvexOn ℝ Set.univ fHat := TauCeti.strongConvexOn_sub_half_norm_sq_convexOn hf
  have hderiv : ∀ z : E, HasFDerivAt fHat (innerSL ℝ (gHat z)) z := fun z ↦
    TauCeti.hasFDerivAt_sub_half_mul_norm_sq (hsmooth.hasFDerivAt z)
  have hub : ∀ u v : E, fHat v ≤ fHat u + ⟪gHat u, v - u⟫_ℝ + (L - μ) / 2 * ‖v - u‖ ^ 2 := by
    intro u v
    have hfu := hsmooth.apply_le_add_inner_add_div_norm_sq u v
    have hnsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v - u⟫_ℝ + ‖v - u‖ ^ 2 := by
      simpa only [add_sub_cancel] using norm_add_sq_real u (v - u)
    have hgu : ⟪gHat u, v - u⟫_ℝ = ⟪g u, v - u⟫_ℝ - μ * ⟪u, v - u⟫_ℝ := by
      dsimp only [gHat]; rw [inner_sub_left, real_inner_smul_left]
    dsimp only [fHat]; rw [hnsq, hgu]; linarith
  intro i j
  have hbr := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman (sub_pos.2 hμL) hconv hderiv hub
    (x j) (x i)
  dsimp only [fHat, gHat] at hbr
  linarith

end Necessity

/-! ### Sufficiency via Moreau–Yosida regularization and orthogonal subspace projection -/

section Sufficiency

private lemma hasLipschitzGrad_half_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ} (hc : 0 ≤ c) :
    TauCeti.HasLipschitzGrad c (fun x : E ↦ c / 2 * ‖x‖ ^ 2) (fun x : E ↦ c • x) := by
  refine ⟨hc, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd := ((TauCeti.hasLipschitzGrad_half_norm_sq (E := E)).hasFDerivAt x).const_mul c
    have hfun : (fun z : E ↦ c * (‖z‖ ^ 2 / 2)) = fun z ↦ c / 2 * ‖z‖ ^ 2 := by ext z; ring
    have hderiv : c • innerSL ℝ (id x) = innerSL ℝ (c • x) := by ext w; simp
    rwa [hfun, hderiv] at hd
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc]

private lemma exists_convexOn_hasLipschitzGrad_of_isSmoothConvexInterpolable_complete
    {ι H : Type*} [Finite ι] [Nonempty ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {L : ℝ} (hL : 0 < L) {x g : ι → H} {fVal : ι → ℝ}
    (h : IsSmoothConvexInterpolable L x g fVal) :
    ∃ (f : H → ℝ) (gExt : H → H),
      ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad L f gExt ∧
      (∀ i : ι, f (x i) = fVal i) ∧ (∀ i : ι, gExt (x i) = g i) := by
  have := Fintype.ofFinite ι
  let ψj : ι → H → ℝ := fun j y ↦ fVal j + ⟪g j, y - x j⟫_ℝ + (2 * L)⁻¹ * ‖g j‖ ^ 2
  let ψ : H → ℝ := fun y ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ψj j y)
  let φ : H → EReal := fun y ↦ (ψ y : EReal)
  have hψ_cont : Continuous ψ :=
    Continuous.finset_sup'_apply (f := ψj) Finset.univ_nonempty fun j _ ↦
      (continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const))).add
        continuous_const
  have hψ_conv : ConvexOn ℝ Set.univ ψ := by
    refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, ψ]
    refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
    have hj_eq : ψj j (a • y₁ + b • y₂) = a * ψj j y₁ + b * ψj j y₂ := by
      have hcomb : a • y₁ + b • y₂ - x j = a • (y₁ - x j) + b • (y₂ - x j) := by
        calc a • y₁ + b • y₂ - x j = a • y₁ + b • y₂ - (a + b) • x j := by rw [hab, one_smul]
          _ = a • (y₁ - x j) + b • (y₂ - x j) := by rw [add_smul, smul_sub, smul_sub]; abel
      dsimp only [ψj]
      rw [hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      linear_combination (fVal j + (2 * L)⁻¹ * ‖g j‖ ^ 2) * hab.symm
    have h1 := Finset.le_sup' (fun k ↦ ψj k y₁) (Finset.mem_univ j)
    have h2 := Finset.le_sup' (fun k ↦ ψj k y₂) (Finset.mem_univ j)
    nlinarith
  have hφ_prop : VariationalAnalysis.IsProperPotential φ :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, Classical.arbitrary H, EReal.coe_ne_top _⟩
  have hφ_conv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2} := by
    convert hψ_conv.convex_epigraph using 1
    ext ⟨y, r⟩; simp [φ, EReal.coe_le_coe_iff]
  have hφ_lsc : LowerSemicontinuous φ :=
    (continuous_coe_real_ereal.comp hψ_cont).lowerSemicontinuous
  let τ : ℝ≥0 := ⟨L⁻¹, inv_nonneg.2 hL.le⟩
  have hτ : 0 < τ := NNReal.coe_pos.1 (inv_pos.2 hL)
  have hτ_val : (τ : ℝ) = L⁻¹ := rfl
  have hτ_inv : (τ : ℝ)⁻¹ = L := by simp [hτ_val]
  let f : H → ℝ := fun z ↦ (TauCeti.moreauYosida φ τ z).toReal
  let gExt : H → H := gradient f
  have hf_conv : ConvexOn ℝ Set.univ f :=
    VariationalAnalysis.convexOn_toReal_moreauYosida hφ_prop hφ_conv hφ_lsc hτ
  have hf_grad : ∀ z : H, HasGradientAt f (gExt z) z := fun z ↦ by
    dsimp only [f, gExt]
    rw [VariationalAnalysis.gradient_toReal_moreauYosida hφ_prop hφ_conv hφ_lsc hτ z]
    exact VariationalAnalysis.hasGradientAt_toReal_moreauYosida hφ_prop hφ_conv hφ_lsc hτ z
  have hf_deriv : ∀ z : H, HasFDerivAt f (innerSL ℝ (gExt z)) z := fun z ↦ by
    have hd := (hf_grad z).hasFDerivAt
    have hdual : InnerProductSpace.toDual ℝ H (gExt z) = innerSL ℝ (gExt z) := by ext w; simp
    rwa [hdual] at hd
  have hlip : LipschitzWith τ⁻¹ gExt :=
    VariationalAnalysis.lipschitzWith_gradient_toReal_moreauYosida hφ_prop hφ_conv hφ_lsc hτ
  have hf_smooth : TauCeti.HasLipschitzGrad L f gExt := by
    refine ⟨hL.le, hf_deriv, fun u v ↦ ?_⟩
    have hdist := hlip.dist_le_mul u v
    rwa [dist_eq_norm, dist_eq_norm, NNReal.coe_inv, hτ_inv] at hdist
  have hψ_at (i : ι) : ψ (x i - L⁻¹ • g i) = fVal i - (2 * L)⁻¹ * ‖g i‖ ^ 2 := by
    set p : H := x i - L⁻¹ • g i
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_) ?_
    · have hsub : ⟪g j, p - x j⟫_ℝ = ⟪g j, x i - x j⟫_ℝ - L⁻¹ * ⟪g j, g i⟫_ℝ := by
        rw [show p - x j = (x i - x j) - L⁻¹ • g i by dsimp [p]; abel, inner_sub_right,
          real_inner_smul_right]
      have hsq : ‖g i - g j‖ ^ 2 = ‖g i‖ ^ 2 - 2 * ⟪g j, g i⟫_ℝ + ‖g j‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_comm]
      have hij := h i j; rw [one_div] at hij; dsimp only [ψj]; rw [hsub]
      have halg : (2 * L)⁻¹ * ‖g i - g j‖ ^ 2 =
          (2 * L)⁻¹ * ‖g i‖ ^ 2 - L⁻¹ * ⟪g j, g i⟫_ℝ + (2 * L)⁻¹ * ‖g j‖ ^ 2 := by
        rw [hsq]; field_simp [hL.ne']
      linarith
    · have hψi_eq : ψj i p = fVal i - (2 * L)⁻¹ * ‖g i‖ ^ 2 := by
        dsimp only [ψj]
        rw [show p - x i = -(L⁻¹ • g i) by dsimp [p]; abel, inner_neg_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        field_simp [hL.ne']; ring
      exact hψi_eq ▸ Finset.le_sup' (fun j ↦ ψj j p) (Finset.mem_univ i)
  have hprox_at (i : ι) : VariationalAnalysis.proximalOp φ τ (x i) = x i - L⁻¹ • g i := by
    symm
    refine (VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hφ_prop hφ_conv hφ_lsc hτ).2
      ?_
    set p : H := x i - L⁻¹ • g i
    rw [show (τ : ℝ)⁻¹ • (x i - p) = g i by
      rw [hτ_inv, show x i - p = L⁻¹ • g i by dsimp [p]; abel, smul_smul,
        mul_inv_cancel₀ hL.ne', one_smul]]
    refine (TauCeti.mem_subdifferential_coe_iff (innerₗ H) ψ).2 fun y ↦ ?_
    have hin : innerₗ H (y - p) (g i) = ⟪g i, y - x i⟫_ℝ + L⁻¹ * ‖g i‖ ^ 2 := by
      rw [innerₗ_apply_apply, real_inner_comm,
        show y - p = (y - x i) + L⁻¹ • g i by dsimp [p]; abel, inner_add_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hψy_ge : ψj i y ≤ ψ y := Finset.le_sup' (fun j ↦ ψj j y) (Finset.mem_univ i)
    rw [hψ_at i, hin]
    have hmid : fVal i - (2 * L)⁻¹ * ‖g i‖ ^ 2 + (⟪g i, y - x i⟫_ℝ + L⁻¹ * ‖g i‖ ^ 2) =
        ψj i y := by
      dsimp only [ψj]; field_simp [hL.ne']; ring
    linarith
  refine ⟨f, gExt, hf_conv, hf_smooth, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hmy := VariationalAnalysis.toReal_moreauYosida_eq hφ_prop hφ_conv hφ_lsc hτ (x i)
    have hψp : (φ (VariationalAnalysis.proximalOp φ τ (x i))).toReal =
        ψ (x i - L⁻¹ • g i) := by rw [hprox_at i]; rfl
    have hpen : ‖x i - VariationalAnalysis.proximalOp φ τ (x i)‖ ^ 2 / (2 * (τ : ℝ)) =
        (2 * L)⁻¹ * ‖g i‖ ^ 2 := by
      rw [hprox_at i, show x i - (x i - L⁻¹ • g i) = L⁻¹ • g i by abel, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hL.le), mul_pow, hτ_val]
      field_simp [hL.ne']
    dsimp only [f]; rw [hmy, hψp, hpen, hψ_at i]; ring
  · dsimp only [gExt, f]
    rw [VariationalAnalysis.gradient_toReal_moreauYosida hφ_prop hφ_conv hφ_lsc hτ (x i),
      hprox_at i, hτ_inv, show x i - (x i - L⁻¹ • g i) = L⁻¹ • g i by abel, smul_smul,
      mul_inv_cancel₀ hL.ne', one_smul]

/-- **Sufficiency of `L`-smooth convex interpolation (Taylor–Hendrickx–Glineur)** on an arbitrary
real inner product space `E` (without completeness or finite-dimensionality assumptions): any
nonempty finite `L`-smooth convex interpolable family (`0 < L`) admits a globally convex
`L`-smooth extension `(f, gExt)` on `E`. -/
theorem exists_convexOn_hasLipschitzGrad_of_isSmoothConvexInterpolable
    {ι E : Type*} [Finite ι] [Nonempty ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} (hL : 0 < L) {x g : ι → E} {fVal : ι → ℝ}
    (h : IsSmoothConvexInterpolable L x g fVal) :
    ∃ (f : E → ℝ) (gExt : E → E),
      ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad L f gExt ∧
      (∀ i : ι, f (x i) = fVal i) ∧ (∀ i : ι, gExt (x i) = g i) := by
  let V : Submodule ℝ E := Submodule.span ℝ (Set.range x ∪ Set.range g)
  have hV_fin : FiniteDimensional ℝ V :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range x).union (Set.finite_range g))
  have hV_comp : CompleteSpace V := inferInstance
  have hV_proj : V.HasOrthogonalProjection := inferInstance
  let xV : ι → V := fun i ↦ ⟨x i, Submodule.subset_span (Or.inl ⟨i, rfl⟩)⟩
  let gV : ι → V := fun i ↦ ⟨g i, Submodule.subset_span (Or.inr ⟨i, rfl⟩)⟩
  obtain ⟨fV, gVExt, hfV_conv, hfV_smooth, hfV_val, hgV_val⟩ :=
    exists_convexOn_hasLipschitzGrad_of_isSmoothConvexInterpolable_complete hL (x := xV) (g := gV)
      (fun i j ↦ h i j)
  let projV : E →L[ℝ] V := V.starProjection.codRestrict V V.starProjection_apply_mem
  let f : E → ℝ := fun z ↦ fV (projV z)
  let gExt : E → E := fun z ↦ (gVExt (projV z) : E)
  have hp (i : ι) : projV (x i) = xV i := Subtype.ext <|
    V.starProjection_eq_self_iff.2 (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
  refine ⟨f, gExt, hfV_conv.comp_linearMap projV.toLinearMap, ⟨hL.le, fun z ↦ ?_, fun u v ↦ ?_⟩,
    fun i ↦ by simp only [f, hp i, hfV_val], fun i ↦ by simp only [gExt, hp i, hgV_val]; rfl⟩
  · refine ((hfV_smooth.hasFDerivAt (projV z)).comp z projV.hasFDerivAt).congr_fderiv ?_
    ext w
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, Submodule.coe_inner, gExt]
    change ⟪(gVExt (projV z) : E), V.starProjection w⟫_ℝ = ⟪(gVExt (projV z) : E), w⟫_ℝ
    have horth := V.starProjection_inner_eq_zero w (gVExt (projV z) : E) (Submodule.coe_mem _)
    rw [inner_sub_left] at horth
    have hcomm1 := real_inner_comm (gVExt (projV z) : E) (V.starProjection w)
    have hcomm2 := real_inner_comm (gVExt (projV z) : E) w
    linarith
  · calc ‖gExt u - gExt v‖ = ‖gVExt (projV u) - gVExt (projV v)‖ := rfl
      _ ≤ L * ‖projV u - projV v‖ := hfV_smooth.lipschitz _ _
      _ = L * ‖V.starProjection (u - v)‖ := by
          congr 1; change ‖V.starProjection u - V.starProjection v‖ = _; rw [map_sub]
      _ ≤ L * ‖u - v‖ := mul_le_mul_of_nonneg_left (V.norm_starProjection_apply_le _) hL.le

/-- **Sufficiency of `(μ, L)`-smooth strongly convex interpolation (Taylor–Hendrickx–Glineur)** on
an arbitrary real inner product space `E` (without completeness or finite-dimensionality
assumptions): any nonempty finite `(μ, L)`-smooth strongly convex interpolable family (`0 ≤ μ < L`)
admits a globally `μ`-strongly convex `L`-smooth extension `(f, gExt)` on `E`. -/
theorem exists_strongConvexOn_hasLipschitzGrad_of_isSmoothStronglyConvexInterpolable
    {ι E : Type*} [Finite ι] [Nonempty ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L : ℝ} (hμ : 0 ≤ μ) (hμL : μ < L) {x g : ι → E} {fVal : ι → ℝ}
    (h : IsSmoothStronglyConvexInterpolable μ L x g fVal) :
    ∃ (f : E → ℝ) (gExt : E → E),
      StrongConvexOn Set.univ μ f ∧ TauCeti.HasLipschitzGrad L f gExt ∧
      (∀ i : ι, f (x i) = fVal i) ∧ (∀ i : ι, gExt (x i) = g i) := by
  have hshift := (isSmoothStronglyConvexInterpolable_iff_shift μ L x g fVal).1 h
  obtain ⟨f0, g0, hf0_conv, hf0_smooth, hf0_val, hg0_val⟩ :=
    exists_convexOn_hasLipschitzGrad_of_isSmoothConvexInterpolable (sub_pos.2 hμL) hshift
  let f : E → ℝ := fun z ↦ f0 z + μ / 2 * ‖z‖ ^ 2
  let gExt : E → E := fun z ↦ g0 z + μ • z
  refine ⟨f, gExt, ?_, ⟨(hμ.trans_lt hμL).le, fun z ↦ ?_, fun u v ↦ ?_⟩, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [strongConvexOn_iff_convex]
    simpa only [f, add_sub_cancel_right] using hf0_conv
  · have hq := hasLipschitzGrad_half_mul_norm_sq (E := E) hμ
    refine ((hf0_smooth.hasFDerivAt z).add (hq.hasFDerivAt z)).congr_fderiv ?_
    ext w; simp [gExt]
  · calc ‖gExt u - gExt v‖
      _ = ‖(g0 u - g0 v) + μ • (u - v)‖ := by dsimp only [gExt]; rw [smul_sub]; congr 1; abel
      _ ≤ ‖g0 u - g0 v‖ + ‖μ • (u - v)‖ := norm_add_le _ _
      _ ≤ (L - μ) * ‖u - v‖ + μ * ‖u - v‖ := by
          gcongr
          · exact hf0_smooth.lipschitz u v
          · rw [norm_smul, Real.norm_of_nonneg hμ]
      _ = L * ‖u - v‖ := by ring
  · dsimp only [f]; rw [hf0_val i]; ring
  · dsimp only [gExt]; rw [hg0_val i]; abel

/-- **Taylor–Hendrickx–Glineur characterization of `L`-smooth convex interpolation** (`0 < L`,
`[Finite ι] [Nonempty ι]`) on an arbitrary real inner product space `E`. -/
theorem isSmoothConvexInterpolable_iff_exists_convexOn_hasLipschitzGrad
    {ι E : Type*} [Finite ι] [Nonempty ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} (hL : 0 < L) (x g : ι → E) (fVal : ι → ℝ) :
    IsSmoothConvexInterpolable L x g fVal ↔
      ∃ (f : E → ℝ) (gExt : E → E),
        ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad L f gExt ∧
        (∀ i : ι, f (x i) = fVal i) ∧ (∀ i : ι, gExt (x i) = g i) := by
  refine ⟨exists_convexOn_hasLipschitzGrad_of_isSmoothConvexInterpolable hL, ?_⟩
  rintro ⟨f, gExt, hf, hsmooth, hf_eq, hg_eq⟩
  have hinterp := isSmoothConvexInterpolable_of_convexOn_hasLipschitzGrad hL hf hsmooth x
  rwa [show (fun i ↦ gExt (x i)) = g from funext hg_eq,
    show (fun i ↦ f (x i)) = fVal from funext hf_eq] at hinterp

/-- **Taylor–Hendrickx–Glineur characterization of `(μ, L)`-smooth strongly convex interpolation**
(`0 ≤ μ < L`, `[Finite ι] [Nonempty ι]`) on an arbitrary real inner product space `E`. -/
theorem isSmoothStronglyConvexInterpolable_iff_exists_strongConvexOn_hasLipschitzGrad
    {ι E : Type*} [Finite ι] [Nonempty ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L : ℝ} (hμ : 0 ≤ μ) (hμL : μ < L) (x g : ι → E) (fVal : ι → ℝ) :
    IsSmoothStronglyConvexInterpolable μ L x g fVal ↔
      ∃ (f : E → ℝ) (gExt : E → E),
        StrongConvexOn Set.univ μ f ∧ TauCeti.HasLipschitzGrad L f gExt ∧
        (∀ i : ι, f (x i) = fVal i) ∧ (∀ i : ι, gExt (x i) = g i) := by
  refine ⟨exists_strongConvexOn_hasLipschitzGrad_of_isSmoothStronglyConvexInterpolable hμ hμL, ?_⟩
  rintro ⟨f, gExt, hf, hsmooth, hf_eq, hg_eq⟩
  have hinterp :=
    isSmoothStronglyConvexInterpolable_of_strongConvexOn_hasLipschitzGrad hμL hf hsmooth x
  rwa [show (fun i ↦ gExt (x i)) = g from funext hg_eq,
    show (fun i ↦ f (x i)) = fVal from funext hf_eq] at hinterp

end Sufficiency

/-! ### Gram-matrix realizations and semidefinite programming reformulations -/

section GramRealization

private lemma gram_norm_sub_sq_eq {n E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : n → E) (G : Matrix.SymmFrobenius n) (hG : ∀ a b : n, ⟪v a, v b⟫_ℝ = G.toMatrix a b)
    (a b : n) :
    ‖v a - v b‖ ^ 2 = G.toMatrix a a - 2 * G.toMatrix a b + G.toMatrix b b := by
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    hG a a, hG a b, hG b b]

private lemma gram_inner_sub_right_eq {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x g : ι → E) (G : Matrix.SymmFrobenius (ι ⊕ ι))
    (hG : ∀ a b : ι ⊕ ι, ⟪Sum.elim x g a, Sum.elim x g b⟫_ℝ = G.toMatrix a b) (i j : ι) :
    ⟪g j, x i - x j⟫_ℝ = G.toMatrix (.inr j) (.inl i) - G.toMatrix (.inr j) (.inl j) := by
  rw [inner_sub_right]
  simpa only [Sum.elim_inr, Sum.elim_inl] using
    congrArg₂ (· - ·) (hG (.inr j) (.inl i)) (hG (.inr j) (.inl j))

private lemma gram_inner_sub_sub_eq {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x g : ι → E) (G : Matrix.SymmFrobenius (ι ⊕ ι))
    (hG : ∀ a b : ι ⊕ ι, ⟪Sum.elim x g a, Sum.elim x g b⟫_ℝ = G.toMatrix a b) (i j : ι) :
    ⟪g i - g j, x i - x j⟫_ℝ = G.toMatrix (.inr i) (.inl i) - G.toMatrix (.inr i) (.inl j) -
      G.toMatrix (.inr j) (.inl i) + G.toMatrix (.inr j) (.inl j) := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  have h1 := hG (.inr i) (.inl i); have h2 := hG (.inr i) (.inl j)
  have h3 := hG (.inr j) (.inl i); have h4 := hG (.inr j) (.inl j)
  simp only [Sum.elim_inr, Sum.elim_inl] at h1 h2 h3 h4
  linarith

private lemma exists_euclideanSpace_elim_of_psd {ι : Type*} [Fintype ι]
    {G : Matrix.SymmFrobenius (ι ⊕ ι)} (hpsd : G ∈ ProperCone.psdCone (ι ⊕ ι)) :
    ∃ x g : ι → EuclideanSpace ℝ (Fin (Fintype.card (ι ⊕ ι))),
      ∀ a b : ι ⊕ ι, ⟪Sum.elim x g a, Sum.elim x g b⟫_ℝ = G.toMatrix a b := by
  rw [ProperCone.mem_psdCone_iff] at hpsd
  obtain ⟨v, hv⟩ := (Matrix.posSemidef_and_rank_le_iff_eq_gram
    (m := Fin (Fintype.card (ι ⊕ ι)))).mp
    ⟨hpsd, by simpa only [Fintype.card_fin] using G.toMatrix.rank_le_card_height⟩
  refine ⟨fun i ↦ v (.inl i), fun i ↦ v (.inr i), fun a b ↦ ?_⟩
  have hgab := congrFun (congrFun hv a) b
  cases a <;> cases b <;> exact hgab.symm

private lemma smoothConvex_gram_iff_of_inner {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (L : ℝ) (x g : ι → E) (fVal : ι → ℝ)
    (G : Matrix.SymmFrobenius (ι ⊕ ι))
    (hG : ∀ a b : ι ⊕ ι, ⟪Sum.elim x g a, Sum.elim x g b⟫_ℝ = G.toMatrix a b) :
    IsSmoothConvexInterpolable L x g fVal ↔
      ∀ i j : ι,
        fVal j + (G.toMatrix (.inr j) (.inl i) - G.toMatrix (.inr j) (.inl j)) +
          1 / (2 * L) *
            (G.toMatrix (.inr i) (.inr i) - 2 * G.toMatrix (.inr i) (.inr j) +
              G.toMatrix (.inr j) (.inr j)) ≤ fVal i := by
  refine forall₂_congr fun i j ↦ ?_
  have hnorm : ‖g i - g j‖ ^ 2 = G.toMatrix (.inr i) (.inr i) - 2 * G.toMatrix (.inr i) (.inr j) +
      G.toMatrix (.inr j) (.inr j) := by
    simpa only [Sum.elim_inr] using gram_norm_sub_sq_eq (Sum.elim x g) G hG (.inr i) (.inr j)
  rw [gram_inner_sub_right_eq x g G hG i j, hnorm]

private lemma smoothStronglyConvex_gram_iff_of_inner {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ L : ℝ) (x g : ι → E) (fVal : ι → ℝ)
    (G : Matrix.SymmFrobenius (ι ⊕ ι))
    (hG : ∀ a b : ι ⊕ ι, ⟪Sum.elim x g a, Sum.elim x g b⟫_ℝ = G.toMatrix a b) :
    IsSmoothStronglyConvexInterpolable μ L x g fVal ↔
      ∀ i j : ι,
        fVal j + (G.toMatrix (.inr j) (.inl i) - G.toMatrix (.inr j) (.inl j)) +
          μ / 2 *
            (G.toMatrix (.inl i) (.inl i) - 2 * G.toMatrix (.inl i) (.inl j) +
              G.toMatrix (.inl j) (.inl j)) +
          1 / (2 * (L - μ)) *
            ((G.toMatrix (.inr i) (.inr i) - 2 * G.toMatrix (.inr i) (.inr j) +
              G.toMatrix (.inr j) (.inr j)) -
              2 * μ * (G.toMatrix (.inr i) (.inl i) - G.toMatrix (.inr i) (.inl j) -
                G.toMatrix (.inr j) (.inl i) + G.toMatrix (.inr j) (.inl j)) +
              μ ^ 2 * (G.toMatrix (.inl i) (.inl i) - 2 * G.toMatrix (.inl i) (.inl j) +
                G.toMatrix (.inl j) (.inl j))) ≤ fVal i := by
  refine forall₂_congr fun i j ↦ ?_
  have hnx : ‖x i - x j‖ ^ 2 = G.toMatrix (.inl i) (.inl i) - 2 * G.toMatrix (.inl i) (.inl j) +
      G.toMatrix (.inl j) (.inl j) := by
    simpa only [Sum.elim_inl] using gram_norm_sub_sq_eq (Sum.elim x g) G hG (.inl i) (.inl j)
  have hng : ‖g i - g j‖ ^ 2 = G.toMatrix (.inr i) (.inr i) - 2 * G.toMatrix (.inr i) (.inr j) +
      G.toMatrix (.inr j) (.inr j) := by
    simpa only [Sum.elim_inr] using gram_norm_sub_sq_eq (Sum.elim x g) G hG (.inr i) (.inr j)
  have hcomb : ‖(g i - g j) - μ • (x i - x j)‖ ^ 2 =
      ‖g i - g j‖ ^ 2 - 2 * μ * ⟪g i - g j, x i - x j⟫_ℝ + μ ^ 2 * ‖x i - x j‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right, mul_pow, sq_abs]; ring
  rw [gram_inner_sub_right_eq x g G hG i j, hcomb, hnx, hng, gram_inner_sub_sub_eq x g G hG i j]

/-- **Semidefinite Gram-matrix reformulation of `L`-smooth convex interpolation**: for `[Fintype ι]
[Nonempty ι]` and `0 < L`, a pair `(G, fVal)` in `Matrix.SymmFrobenius (ι ⊕ ι) × (ι → ℝ)` is
realized by Euclidean points/gradients `(x, g)` and an `L`-smooth convex interpolant `(f, gExt)`
if and only if `G ∈ ProperCone.psdCone (ι ⊕ ι)` and `(G, fVal)` satisfies the linear
interpolation inequalities. -/
theorem isSmoothConvexInterpolable_gram_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {L : ℝ} (hL : 0 < L) (G : Matrix.SymmFrobenius (ι ⊕ ι)) (fVal : ι → ℝ) :
    (∃ (d : ℕ) (x g : ι → EuclideanSpace ℝ (Fin d))
      (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (gExt : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      (∀ a b : ι ⊕ ι, ⟪Sum.elim x g a, Sum.elim x g b⟫_ℝ = G.toMatrix a b) ∧
      ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad L f gExt ∧
      (∀ i : ι, f (x i) = fVal i) ∧ (∀ i : ι, gExt (x i) = g i)) ↔
    G ∈ ProperCone.psdCone (ι ⊕ ι) ∧
      ∀ i j : ι,
        fVal j + (G.toMatrix (.inr j) (.inl i) - G.toMatrix (.inr j) (.inl j)) +
          1 / (2 * L) *
            (G.toMatrix (.inr i) (.inr i) - 2 * G.toMatrix (.inr i) (.inr j) +
              G.toMatrix (.inr j) (.inr j)) ≤ fVal i := by
  constructor
  · rintro ⟨d, x, g, f, gExt, hG, hf_conv, hf_smooth, hf_val, hg_val⟩
    have hpsd : G ∈ ProperCone.psdCone (ι ⊕ ι) := by
      rw [ProperCone.mem_psdCone_iff]
      have hgram : G.toMatrix = Matrix.gram ℝ (Sum.elim x g) := by
        ext a b
        exact (hG a b).symm
      exact hgram ▸ Matrix.posSemidef_gram ℝ (Sum.elim x g)
    have hinterp := (isSmoothConvexInterpolable_iff_exists_convexOn_hasLipschitzGrad hL x g fVal).2
      ⟨f, gExt, hf_conv, hf_smooth, hf_val, hg_val⟩
    exact ⟨hpsd, (smoothConvex_gram_iff_of_inner L x g fVal G hG).1 hinterp⟩
  · rintro ⟨hpsd, hlin⟩
    obtain ⟨x, g, hG⟩ := exists_euclideanSpace_elim_of_psd hpsd
    obtain ⟨f, gExt, hf_conv, hf_smooth, hf_val, hg_val⟩ :=
      exists_convexOn_hasLipschitzGrad_of_isSmoothConvexInterpolable hL
        ((smoothConvex_gram_iff_of_inner L x g fVal G hG).2 hlin)
    exact ⟨Fintype.card (ι ⊕ ι), x, g, f, gExt, hG, hf_conv, hf_smooth, hf_val, hg_val⟩

/-- **Semidefinite Gram-matrix reformulation of `(μ, L)`-smooth strongly convex interpolation**:
for `[Fintype ι] [Nonempty ι]` and `0 ≤ μ < L`, a pair `(G, fVal)` in
`Matrix.SymmFrobenius (ι ⊕ ι) × (ι → ℝ)` is realized by Euclidean points/gradients `(x, g)` and
a `μ`-strongly convex `L`-smooth interpolant `(f, gExt)` if and only if
`G ∈ ProperCone.psdCone (ι ⊕ ι)` and `(G, fVal)` satisfies the linear interpolation inequalities. -/
theorem isSmoothStronglyConvexInterpolable_gram_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {μ L : ℝ} (hμ : 0 ≤ μ) (hμL : μ < L) (G : Matrix.SymmFrobenius (ι ⊕ ι)) (fVal : ι → ℝ) :
    (∃ (d : ℕ) (x g : ι → EuclideanSpace ℝ (Fin d))
      (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (gExt : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      (∀ a b : ι ⊕ ι, ⟪Sum.elim x g a, Sum.elim x g b⟫_ℝ = G.toMatrix a b) ∧
      StrongConvexOn Set.univ μ f ∧ TauCeti.HasLipschitzGrad L f gExt ∧
      (∀ i : ι, f (x i) = fVal i) ∧ (∀ i : ι, gExt (x i) = g i)) ↔
    G ∈ ProperCone.psdCone (ι ⊕ ι) ∧
      ∀ i j : ι,
        fVal j + (G.toMatrix (.inr j) (.inl i) - G.toMatrix (.inr j) (.inl j)) +
          μ / 2 *
            (G.toMatrix (.inl i) (.inl i) - 2 * G.toMatrix (.inl i) (.inl j) +
              G.toMatrix (.inl j) (.inl j)) +
          1 / (2 * (L - μ)) *
            ((G.toMatrix (.inr i) (.inr i) - 2 * G.toMatrix (.inr i) (.inr j) +
              G.toMatrix (.inr j) (.inr j)) -
              2 * μ * (G.toMatrix (.inr i) (.inl i) - G.toMatrix (.inr i) (.inl j) -
                G.toMatrix (.inr j) (.inl i) + G.toMatrix (.inr j) (.inl j)) +
              μ ^ 2 * (G.toMatrix (.inl i) (.inl i) - 2 * G.toMatrix (.inl i) (.inl j) +
                G.toMatrix (.inl j) (.inl j))) ≤ fVal i := by
  constructor
  · rintro ⟨d, x, g, f, gExt, hG, hf_sc, hf_smooth, hf_val, hg_val⟩
    have hpsd : G ∈ ProperCone.psdCone (ι ⊕ ι) := by
      rw [ProperCone.mem_psdCone_iff]
      have hgram : G.toMatrix = Matrix.gram ℝ (Sum.elim x g) := by
        ext a b
        exact (hG a b).symm
      exact hgram ▸ Matrix.posSemidef_gram ℝ (Sum.elim x g)
    have hinterp :=
      (isSmoothStronglyConvexInterpolable_iff_exists_strongConvexOn_hasLipschitzGrad
        hμ hμL x g fVal).2 ⟨f, gExt, hf_sc, hf_smooth, hf_val, hg_val⟩
    exact ⟨hpsd, (smoothStronglyConvex_gram_iff_of_inner μ L x g fVal G hG).1 hinterp⟩
  · rintro ⟨hpsd, hlin⟩
    obtain ⟨x, g, hG⟩ := exists_euclideanSpace_elim_of_psd hpsd
    obtain ⟨f, gExt, hf_sc, hf_smooth, hf_val, hg_val⟩ :=
      exists_strongConvexOn_hasLipschitzGrad_of_isSmoothStronglyConvexInterpolable hμ hμL
        ((smoothStronglyConvex_gram_iff_of_inner μ L x g fVal G hG).2 hlin)
    exact ⟨Fintype.card (ι ⊕ ι), x, g, f, gExt, hG, hf_sc, hf_smooth, hf_val, hg_val⟩

end GramRealization

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma isSmoothConvexInterpolable_quad_fin2 (v : E) :
    IsSmoothConvexInterpolable 1 (![0, v] : Fin 2 → E) ![0, v] ![0, 1 / 2 * ‖v‖ ^ 2] := by
  rw [isSmoothConvexInterpolable_iff, Fin.forall_fin_two]
  refine ⟨Fin.forall_fin_two.2 ⟨by simp, ?_⟩, Fin.forall_fin_two.2 ⟨?_, by simp⟩⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, inner_neg_right,
      real_inner_self_eq_norm_sq, norm_neg, mul_one, one_div]; linarith
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero, inner_zero_left, add_zero,
      zero_add, mul_one, one_div, le_refl]

/-- **Positive non-vacuity witness** on any nontrivial real inner product space `E`: there exist
distinct points `x 0 ≠ x 1` with `g 0 ≠ g 1` and `fVal 0 ≠ fVal 1` that are `1`-smooth convex
interpolable (and fail `L'`-smooth convex interpolability for every `0 < L' < 1`). -/
theorem exists_nontrivial_isSmoothConvexInterpolable [Nontrivial E] :
    ∃ (x g : Fin 2 → E) (fVal : Fin 2 → ℝ),
      x 0 ≠ x 1 ∧ g 0 ≠ g 1 ∧ fVal 0 ≠ fVal 1 ∧
      IsSmoothConvexInterpolable 1 x g fVal ∧
      ∀ L' : ℝ, 0 < L' → L' < 1 → ¬ IsSmoothConvexInterpolable L' x g fVal := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let x : Fin 2 → E := ![0, v]
  let g : Fin 2 → E := ![0, v]
  let fVal : Fin 2 → ℝ := ![0, 1 / 2 * ‖v‖ ^ 2]
  have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
  refine ⟨x, g, fVal, hv.symm, hv.symm, (mul_pos (by norm_num) hv2).ne,
    isSmoothConvexInterpolable_quad_fin2 v, fun L' hL' hL'1 hinterp ↦ ?_⟩
  have h10 := hinterp 1 0
  simp only [x, g, fVal, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero, inner_zero_left,
    add_zero, zero_add] at h10
  have hgt : 1 / 2 * ‖v‖ ^ 2 < 1 / (2 * L') * ‖v‖ ^ 2 :=
    mul_lt_mul_of_pos_right (one_div_lt_one_div_of_lt (by positivity) (by linarith)) hv2
  linarith

/-- **Positive strongly convex non-vacuity witness** on any nontrivial real inner product space
`E`: for every `0 ≤ μ < L`, there exist distinct points `x 0 ≠ x 1` satisfying `(μ, L)`-smooth
strongly convex interpolability. -/
theorem exists_nontrivial_isSmoothStronglyConvexInterpolable [Nontrivial E]
    {μ L : ℝ} (hμ : 0 ≤ μ) (hμL : μ < L) :
    ∃ (x g : Fin 2 → E) (fVal : Fin 2 → ℝ),
      x 0 ≠ x 1 ∧ IsSmoothStronglyConvexInterpolable μ L x g fVal := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let c : ℝ := (μ + L) / 2
  let f : E → ℝ := fun z ↦ c / 2 * ‖z‖ ^ 2
  let gExt : E → E := fun z ↦ c • z
  have hfc : StrongConvexOn Set.univ μ f :=
    (TauCeti.strongConvexOn_half_mul_norm_sq c).mono (by dsimp [c]; linarith)
  have hsm : TauCeti.HasLipschitzGrad L f gExt :=
    (hasLipschitzGrad_half_mul_norm_sq (E := E) (by dsimp [c]; linarith)).mono
      (by dsimp [c]; linarith)
  exact ⟨![0, v], fun i ↦ gExt (![0, v] i), fun i ↦ f (![0, v] i), hv.symm,
    isSmoothStronglyConvexInterpolable_of_strongConvexOn_hasLipschitzGrad hμL hfc hsm ![0, v]⟩

/-- **Sharpness witness against naive pairwise conditions** on any nontrivial real inner product
space `E`: there exist distinct points `x 0 ≠ x 1`, gradients `g`, and values `fVal` satisfying
pairwise convexity, the pairwise `1`-quadratic upper bound, `1`-cocoercivity, and `1`-Lipschitz
continuity of `g`, yet failing `1`-smooth convex interpolability (and hence admitting no convex
`1`-smooth interpolant on `E`). -/
theorem exists_nontrivial_cocoercive_not_isSmoothConvexInterpolable [Nontrivial E] :
    ∃ (x g : Fin 2 → E) (fVal : Fin 2 → ℝ),
      x 0 ≠ x 1 ∧
      (∀ i j : Fin 2, fVal j + ⟪g j, x i - x j⟫_ℝ ≤ fVal i) ∧
      (∀ i j : Fin 2, fVal i ≤ fVal j + ⟪g j, x i - x j⟫_ℝ + 1 / 2 * ‖x i - x j‖ ^ 2) ∧
      (∀ i j : Fin 2, ‖g i - g j‖ ^ 2 ≤ 1 * ⟪g i - g j, x i - x j⟫_ℝ) ∧
      (∀ i j : Fin 2, ‖g i - g j‖ ≤ 1 * ‖x i - x j‖) ∧
      ¬ IsSmoothConvexInterpolable 1 x g fVal := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let x : Fin 2 → E := ![0, v]
  let g : Fin 2 → E := ![0, (1 / 2 : ℝ) • v]
  let fVal : Fin 2 → ℝ := ![0, 0]
  have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
  refine ⟨x, g, fVal, hv.symm, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [x, g, fVal, real_inner_smul_left]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [x, g, fVal, real_inner_smul_left]
  · rw [Fin.forall_fin_two]
    refine ⟨Fin.forall_fin_two.2 ⟨by simp, ?_⟩, Fin.forall_fin_two.2 ⟨?_, by simp⟩⟩
    · simp only [x, g, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, norm_neg, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow, one_mul, inner_neg_left,
        inner_neg_right, neg_neg, real_inner_smul_left, real_inner_self_eq_norm_sq]
      linarith
    · simp only [x, g, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow, one_mul,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
      linarith
  · rw [Fin.forall_fin_two]
    refine ⟨Fin.forall_fin_two.2 ⟨by simp, ?_⟩, Fin.forall_fin_two.2 ⟨?_, by simp⟩⟩
    · simp only [x, g, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, norm_neg, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), one_mul]
      linarith [norm_nonneg v]
    · simp only [x, g, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), one_mul]
      linarith [norm_nonneg v]
  · intro hinterp
    have h10 := hinterp 1 0
    simp only [x, g, fVal, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero, inner_zero_left,
      add_zero, zero_add, mul_one, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      mul_pow] at h10
    linarith

/-- **Strongly convex threshold sharpness witness** on any nontrivial real inner product space `E`:
the quadratic pair `x = ![0, v]`, `g = ![0, v]`, `fVal = ![0, 1 / 2 * ‖v‖ ^ 2]` fails
`IsSmoothStronglyConvexInterpolable μ L x g fVal` whenever `μ < L` and `0 < (μ - 1) * (L - 1)`
(for example when `0 ≤ μ < L < 1` or `1 < μ < L`). -/
theorem exists_nontrivial_not_isSmoothStronglyConvexInterpolable [Nontrivial E]
    {μ L : ℝ} (hμL : μ < L) (hsharp : 0 < (μ - 1) * (L - 1)) :
    ∃ (x g : Fin 2 → E) (fVal : Fin 2 → ℝ),
      x 0 ≠ x 1 ∧ IsSmoothConvexInterpolable 1 x g fVal ∧
      ¬ IsSmoothStronglyConvexInterpolable μ L x g fVal := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let x : Fin 2 → E := ![0, v]
  let g : Fin 2 → E := ![0, v]
  let fVal : Fin 2 → ℝ := ![0, 1 / 2 * ‖v‖ ^ 2]
  have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
  refine ⟨x, g, fVal, hv.symm, isSmoothConvexInterpolable_quad_fin2 v, fun hinterp ↦ ?_⟩
  have h10 := hinterp 1 0
  simp only [x, g, fVal, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero, inner_zero_left,
    add_zero, zero_add] at h10
  have hvec : v - μ • v = (1 - μ) • v := by rw [sub_smul, one_smul]
  rw [hvec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h10
  have hLm : 0 < L - μ := sub_pos.2 hμL
  have hmul := mul_le_mul_of_nonneg_left h10 hLm.le
  have hlhs : (L - μ) * (μ / 2 * ‖v‖ ^ 2 + 1 / (2 * (L - μ)) * ((1 - μ) ^ 2 * ‖v‖ ^ 2)) =
      ((L - μ) * μ / 2 + (1 - μ) ^ 2 / 2) * ‖v‖ ^ 2 := by
    field_simp [hLm.ne']
  rw [hlhs] at hmul
  have hid : (L - μ) * μ / 2 + (1 - μ) ^ 2 / 2 - (L - μ) * (1 / 2) = (μ - 1) * (L - 1) / 2 := by
    ring
  have hpos : 0 < ((L - μ) * μ / 2 + (1 - μ) ^ 2 / 2 - (L - μ) * (1 / 2)) * ‖v‖ ^ 2 := by
    rw [hid]; exact mul_pos (half_pos hsharp) hv2
  linarith

end Witnesses

end PaperLib.Optimization
