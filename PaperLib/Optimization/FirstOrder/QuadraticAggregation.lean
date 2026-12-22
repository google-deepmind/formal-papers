/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Dual

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Quadratic Aggregation, Completing the Square, and Primal–Dual Step Weights

Curated infrastructure for strongly convex quadratic lower-bound aggregation, completing the
square, two-quadratic aggregation, and primal–dual step-weight telescoping identities on real inner
product spaces:

1. **Centered isotropic quadratics (`Optimization.quadAnchor`)**:
   `a + (b / 2) * ‖z - z₀‖ ^ 2`, evaluation/algebraic `@[simp]` laws, Fréchet derivatives, exact
   `StrongConvexOn` for any curvature `b : ℝ`, unique global minimization (`IsMinOn`) when `0 < b`,
   and range infimum `sInf (Set.range _) = a`.
2. **Tilted and minorant quadratics (`Optimization.quadTilted`, `Optimization.quadMinorant`)**:
   `c + ⟪d, z⟫ + (b / 2) * ‖z - xHat‖ ^ 2` and `c + ⟪g, z - x⟫ + (μ / 2) * ‖z - x‖ ^ 2`,
   exact completing-the-square reductions to `quadAnchor` (`quadTilted_eq_quadAnchor`,
   `quadMinorant_eq_quadAnchor`, `quadMinorant_add_linear_eq_quadAnchor`), canonical representation
   `Q z = sInf (Set.range Q) + (b / 2) * ‖z - (xHat - b⁻¹ • d)‖ ^ 2`, and unique minimizer
   characterizations.
3. **Sum of two anchor quadratics (`quadAnchor_add_quadAnchor`)**:
   exact algebraic combination of `quadAnchor a₁ b₁ z₁ + quadAnchor a₂ b₂ z₂` into a single
   `quadAnchor` with curvature `b₁ + b₂`, barycenter
   `(b₁ / (b₁ + b₂)) • z₁ + (b₂ / (b₁ + b₂)) • z₂`, and minimum
   `a₁ + a₂ + b₁ * b₂ / (2 * (b₁ + b₂)) * ‖z₁ - z₂‖ ^ 2` whenever `b₁ + b₂ ≠ 0`, plus range
   infimum and unique minimizer equivalence for `0 < b₁ + b₂`.
4. **Finite sums of minorant quadratics**:
   reduction of `∑ i ∈ s, quadMinorant (c i) (μ i) (x i) (g i)` to `quadTilted`, Fréchet
   differentiability, `StrongConvexOn` with total curvature `∑ i ∈ s, μ i`, characterization of the
   unique global minimizer via vanishing aggregate gradient `∑ i ∈ s, (g i + μ i • (z - x i)) = 0`,
   and canonical anchor expansion `∑ ... = sInf (Set.range _) + (∑ μ / 2) * ‖z - zStar‖ ^ 2`.
5. **Primal–dual step-weight telescoping and scalar recurrences**:
   the vector aggregation identity `primalDual_stepSum_eq`, recursive step-weight inversion
   (`stepWeight_inv_recurrence`, `stepWeight_prod_formula`), and the exponential/affine growth
   bound (`affine_recurrence_le_pow`).
6. **Non-vacuity and sharpness witnesses**:
   nontrivial `[Nontrivial H]` witnesses for completing the square, strict excess minimum in
   two-quadratic aggregation when `z₁ ≠ z₂`, and non-zero telescoping identities, together with
   counterexamples showing non-uniqueness at zero curvature `b = 0`, unboundedness below at
   `b = -1`, and failure of telescoping when step weights violate `(μ * ∑ λ + βbar) * α = λ`.

## Main declarations

- **Centered quadratics (`quadAnchor`)**:
  `Optimization.quadAnchor`, `Optimization.quadAnchor_def`, `Optimization.quadAnchor_self`,
  `Optimization.quadAnchor_zero_curv`, `Optimization.quadAnchor_const_add`,
  `Optimization.quadAnchor_add_const`, `Optimization.mul_quadAnchor`,
  `Optimization.le_quadAnchor`, `Optimization.lt_quadAnchor_of_ne`,
  `Optimization.bddBelow_range_quadAnchor`, `Optimization.isMinOn_quadAnchor_self`,
  `Optimization.isMinOn_quadAnchor_iff`, `Optimization.isLeast_range_quadAnchor`,
  `Optimization.sInf_range_quadAnchor`, `Optimization.iInf_quadAnchor`,
  `Optimization.hasFDerivAt_quadAnchor`, `Optimization.strongConvexOn_quadAnchor`,
  `Optimization.convexOn_quadAnchor`.
- **Tilted and minorant quadratics (`quadTilted`, `quadMinorant`)**:
  `Optimization.quadTilted`, `Optimization.quadTilted_def`, `Optimization.quadTilted_zero_linear`,
  `Optimization.quadMinorant`, `Optimization.quadMinorant_def`, `Optimization.quadMinorant_self`,
  `Optimization.quadMinorant_eq_quadTilted`, `Optimization.mul_quadMinorant`,
  `Optimization.quadTilted_eq_quadTilted_zero`, `Optimization.quadMinorant_eq_quadTilted_zero`,
  `Optimization.quadTilted_eq_quadAnchor`, `Optimization.quadMinorant_eq_quadAnchor`,
  `Optimization.quadMinorant_add_linear_eq_quadAnchor`,
  `Optimization.hasFDerivAt_quadTilted`, `Optimization.hasFDerivAt_quadMinorant`,
  `Optimization.strongConvexOn_quadTilted`, `Optimization.strongConvexOn_quadMinorant`,
  `Optimization.isMinOn_quadTilted_iff`, `Optimization.sInf_range_quadTilted`,
  `Optimization.quadTilted_eq_sInf_add_half_norm_sq`, `Optimization.isMinOn_quadMinorant_iff`,
  `Optimization.sInf_range_quadMinorant`.
- **Two-quadratic and finite-sum aggregation**:
  `Optimization.quadAnchor_add_quadAnchor`, `Optimization.isMinOn_quadAnchor_add_quadAnchor_iff`,
  `Optimization.sInf_range_quadAnchor_add_quadAnchor`,
  `Optimization.sum_quadMinorant_eq_quadTilted_zero`, `Optimization.hasFDerivAt_sum_quadMinorant`,
  `Optimization.strongConvexOn_sum_quadMinorant`, `Optimization.sum_quadMinorant_grad_eq_zero_iff`,
  `Optimization.sum_quadMinorant_eq_quadAnchor_of_grad_eq_zero`,
  `Optimization.isMinOn_sum_quadMinorant_iff_grad_eq_zero`,
  `Optimization.existsUnique_isMinOn_sum_quadMinorant`.
- **Step-weight telescoping and scalar recurrences**:
  `Optimization.primalDual_stepSum_eq`, `Optimization.stepWeight_inv_recurrence`,
  `Optimization.stepWeight_prod_formula`, `Optimization.affine_recurrence_le_exact`,
  `Optimization.affine_recurrence_le_pow`.
- **Witnesses and counterexamples**:
  `Optimization.exists_quadAnchor_add_strict_excess_witness`,
  `Optimization.exists_quadAnchor_zero_curv_nonunique`,
  `Optimization.exists_quadAnchor_neg_curv_not_bddBelow`,
  `Optimization.exists_stepSum_ne_of_weight_mismatch`.

## References

* Benjamin Grimmer, Danlin Li, *Some Primal-Dual Theory for Subgradient Methods for Strongly
  Convex Optimization*, arXiv:2305.17323 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Set BigOperators
open scoped RealInnerProductSpace

namespace Optimization

/-! ### 1. Centered isotropic quadratics `quadAnchor` -/

section QuadAnchor

variable {H : Type*} [NormedAddCommGroup H]

/-- Centered isotropic quadratic `a + (b / 2) * ‖z - z₀‖ ^ 2` with constant offset `a`,
curvature `b`, and center `z₀`. -/
def quadAnchor (a b : ℝ) (z₀ z : H) : ℝ :=
  a + b / 2 * ‖z - z₀‖ ^ 2

/-- Definitional unfolding of `Optimization.quadAnchor`. -/
theorem quadAnchor_def (a b : ℝ) (z₀ z : H) :
    quadAnchor a b z₀ z = a + b / 2 * ‖z - z₀‖ ^ 2 := rfl

/-- Evaluating `quadAnchor a b z₀` at its center `z₀` gives `a`. -/
@[simp, grind =]
theorem quadAnchor_self (a b : ℝ) (z₀ : H) : quadAnchor a b z₀ z₀ = a := by
  simp [quadAnchor_def]

/-- Evaluating `quadAnchor a 0 z₀ z` with zero curvature gives `a`. -/
@[simp, grind =]
theorem quadAnchor_zero_curv (a : ℝ) (z₀ z : H) : quadAnchor a 0 z₀ z = a := by
  simp [quadAnchor_def]

/-- Adding a constant on the left shifts the constant offset of `quadAnchor`. -/
@[simp, grind =]
theorem quadAnchor_const_add (c a b : ℝ) (z₀ z : H) :
    c + quadAnchor a b z₀ z = quadAnchor (c + a) b z₀ z := by
  simp only [quadAnchor_def]; ring

/-- Adding a constant on the right shifts the constant offset of `quadAnchor`. -/
@[simp, grind =]
theorem quadAnchor_add_const (a b c : ℝ) (z₀ z : H) :
    quadAnchor a b z₀ z + c = quadAnchor (a + c) b z₀ z := by
  simp only [quadAnchor_def]; ring

/-- Scaling `quadAnchor a b z₀ z` by `c` scales both the constant offset and curvature. -/
theorem mul_quadAnchor (c a b : ℝ) (z₀ z : H) :
    c * quadAnchor a b z₀ z = quadAnchor (c * a) (c * b) z₀ z := by
  simp only [quadAnchor_def]; ring

/-- For nonnegative curvature `0 ≤ b`, `a ≤ quadAnchor a b z₀ z` for every `z`. -/
theorem le_quadAnchor {a b : ℝ} (hb : 0 ≤ b) (z₀ z : H) : a ≤ quadAnchor a b z₀ z := by
  rw [quadAnchor_def]
  have hnn : 0 ≤ b / 2 * ‖z - z₀‖ ^ 2 := by positivity
  linarith

/-- For strictly positive curvature `0 < b`, `a < quadAnchor a b z₀ z` whenever `z ≠ z₀`. -/
theorem lt_quadAnchor_of_ne {a b : ℝ} (hb : 0 < b) {z₀ z : H} (hz : z ≠ z₀) :
    a < quadAnchor a b z₀ z := by
  rw [quadAnchor_def]
  have hpos : 0 < ‖z - z₀‖ := norm_sub_pos_iff.mpr hz
  have hterm : 0 < b / 2 * ‖z - z₀‖ ^ 2 := by positivity
  linarith

/-- When `0 ≤ b`, the range of `quadAnchor a b z₀` is bounded below by `a`. -/
theorem bddBelow_range_quadAnchor {a b : ℝ} (hb : 0 ≤ b) (z₀ : H) :
    BddBelow (Set.range (quadAnchor a b z₀)) := by
  refine ⟨a, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact le_quadAnchor hb z₀ z

/-- When `0 ≤ b`, the center `z₀` is a global minimizer of `quadAnchor a b z₀`. -/
theorem isMinOn_quadAnchor_self {a b : ℝ} (hb : 0 ≤ b) (z₀ : H) :
    IsMinOn (quadAnchor a b z₀) Set.univ z₀ :=
  isMinOn_univ_iff.2 fun z ↦ by
    rw [quadAnchor_self]
    exact le_quadAnchor hb z₀ z

/-- When `0 < b`, `z` globally minimizes `quadAnchor a b z₀` if and only if `z = z₀`. -/
theorem isMinOn_quadAnchor_iff {a b : ℝ} (hb : 0 < b) (z₀ z : H) :
    IsMinOn (quadAnchor a b z₀) Set.univ z ↔ z = z₀ := by
  constructor
  · intro hmin
    by_contra hne
    have hlt : a < quadAnchor a b z₀ z := lt_quadAnchor_of_ne hb hne
    have hle := isMinOn_univ_iff.1 hmin z₀
    rw [quadAnchor_self] at hle
    linarith
  · intro hz
    rw [hz]
    exact isMinOn_quadAnchor_self hb.le z₀

/-- When `0 ≤ b`, `a` is the least element of `Set.range (quadAnchor a b z₀)`. -/
theorem isLeast_range_quadAnchor {a b : ℝ} (hb : 0 ≤ b) (z₀ : H) :
    IsLeast (Set.range (quadAnchor a b z₀)) a := by
  refine ⟨⟨z₀, quadAnchor_self a b z₀⟩, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact le_quadAnchor hb z₀ z

/-- When `0 ≤ b`, `sInf (Set.range (quadAnchor a b z₀)) = a`. -/
theorem sInf_range_quadAnchor {a b : ℝ} (hb : 0 ≤ b) (z₀ : H) :
    sInf (Set.range (quadAnchor a b z₀)) = a :=
  (isLeast_range_quadAnchor hb z₀).csInf_eq

/-- When `0 ≤ b`, `⨅ z : H, quadAnchor a b z₀ z = a`. -/
theorem iInf_quadAnchor {a b : ℝ} (hb : 0 ≤ b) (z₀ : H) :
    (⨅ z : H, quadAnchor a b z₀ z) = a := by
  rw [iInf, sInf_range_quadAnchor hb z₀]

end QuadAnchor

section QuadAnchorInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_affine_sq_eq {u v : H} {a b : ℝ} (hab : a + b = 1) :
    ‖a • u + b • v‖ ^ 2 = a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - a * b * ‖u - v‖ ^ 2 := by
  have h1 : ‖a • u + b • v‖ ^ 2 = a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * ⟪u, v⟫ + b ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  have h2 := norm_sub_sq_real u v
  have ha : a ^ 2 = a - a * b := by rw [show b = 1 - a by linarith]; ring
  have hb : b ^ 2 = b - a * b := by rw [show a = 1 - b by linarith]; ring
  nlinarith

/-- Fréchet derivative of `quadAnchor a b z₀` at `z`: `innerSL ℝ (b • (z - z₀))`. -/
theorem hasFDerivAt_quadAnchor (a b : ℝ) (z₀ z : H) :
    HasFDerivAt (quadAnchor a b z₀) (innerSL ℝ (b • (z - z₀))) z := by
  have hsub : HasFDerivAt (fun w : H ↦ w - z₀) (ContinuousLinearMap.id ℝ H) z :=
    (hasFDerivAt_id z).sub_const z₀
  have hquad := ((hsub.norm_sq).const_mul (b / 2)).const_add a
  refine hquad.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul,
    real_inner_smul_left]
  ring

/-- `quadAnchor a b z₀` is globally `b`-strongly convex for every `b : ℝ`. -/
theorem strongConvexOn_quadAnchor (a b : ℝ) (z₀ : H) :
    StrongConvexOn Set.univ b (quadAnchor a b z₀) := by
  refine ⟨convex_univ, fun x _ y _ s t _ _ hst ↦ ?_⟩
  simp only [quadAnchor_def, smul_eq_mul]
  have hvec : (s • x + t • y) - z₀ = s • (x - z₀) + t • (y - z₀) := by
    have h1 : z₀ = (s + t) • z₀ := by rw [hst, one_smul]
    calc (s • x + t • y) - z₀ = (s • x + t • y) - (s + t) • z₀ := by rw [← h1]
      _ = s • (x - z₀) + t • (y - z₀) := by module
  have hdiff : (x - z₀) - (y - z₀) = x - y := by abel
  rw [hvec, norm_affine_sq_eq hst, hdiff]
  refine le_of_eq ?_
  conv_lhs => rw [← one_mul a, ← hst]
  ring

/-- When `0 ≤ b`, `quadAnchor a b z₀` is convex on `Set.univ`. -/
theorem convexOn_quadAnchor {a b : ℝ} (hb : 0 ≤ b) (z₀ : H) :
    ConvexOn ℝ Set.univ (quadAnchor a b z₀) :=
  strongConvexOn_zero.1 ((strongConvexOn_quadAnchor a b z₀).mono hb)

end QuadAnchorInner

/-! ### 2. Tilted and minorant quadratics and completing the square -/

section QuadTiltedMinorant

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Tilted quadratic function `c + ⟪d, z⟫ + (b / 2) * ‖z - xHat‖ ^ 2`. -/
def quadTilted (c b : ℝ) (d xHat z : H) : ℝ :=
  c + ⟪d, z⟫ + b / 2 * ‖z - xHat‖ ^ 2

/-- Definitional unfolding of `Optimization.quadTilted`. -/
theorem quadTilted_def (c b : ℝ) (d xHat z : H) :
    quadTilted c b d xHat z = c + ⟪d, z⟫ + b / 2 * ‖z - xHat‖ ^ 2 := rfl

/-- When `d = 0`, `quadTilted c b 0 xHat z` reduces to `quadAnchor c b xHat z`. -/
@[simp, grind =]
theorem quadTilted_zero_linear (c b : ℝ) (xHat z : H) :
    quadTilted c b 0 xHat z = quadAnchor c b xHat z := by
  simp [quadTilted_def, quadAnchor_def]

/-- Strongly convex subgradient minorant quadratic `c + ⟪g, z - x⟫ + (μ / 2) * ‖z - x‖ ^ 2`. -/
def quadMinorant (c μ : ℝ) (x g z : H) : ℝ :=
  c + ⟪g, z - x⟫ + μ / 2 * ‖z - x‖ ^ 2

/-- Definitional unfolding of `Optimization.quadMinorant`. -/
theorem quadMinorant_def (c μ : ℝ) (x g z : H) :
    quadMinorant c μ x g z = c + ⟪g, z - x⟫ + μ / 2 * ‖z - x‖ ^ 2 := rfl

/-- Evaluating `quadMinorant c μ x g` at its base point `x` gives `c`. -/
@[simp, grind =]
theorem quadMinorant_self (c μ : ℝ) (x g : H) : quadMinorant c μ x g x = c := by
  simp [quadMinorant_def]

/-- Rewriting `quadMinorant` as a `quadTilted` quadratic. -/
theorem quadMinorant_eq_quadTilted (c μ : ℝ) (x g z : H) :
    quadMinorant c μ x g z = quadTilted (c - ⟪g, x⟫) μ g x z := by
  simp only [quadMinorant_def, quadTilted_def, inner_sub_right]
  ring

/-- Scaling `quadMinorant c μ x g z` by `lam` scales all coefficients cleanly. -/
theorem mul_quadMinorant (lam c μ : ℝ) (x g z : H) :
    lam * quadMinorant c μ x g z = quadMinorant (lam * c) (lam * μ) x (lam • g) z := by
  simp only [quadMinorant_def, real_inner_smul_left]
  ring

/-- Re-centering a `quadTilted` quadratic around the origin `0`. -/
theorem quadTilted_eq_quadTilted_zero (c b : ℝ) (d xHat z : H) :
    quadTilted c b d xHat z =
      quadTilted (c + b / 2 * ‖xHat‖ ^ 2) b (d - b • xHat) 0 z := by
  simp only [quadTilted_def, sub_zero, norm_sub_sq_real, inner_sub_left, real_inner_smul_left]
  rw [real_inner_comm xHat z]
  ring

/-- Expanding `quadMinorant` around the origin `0` as a `quadTilted` quadratic. -/
theorem quadMinorant_eq_quadTilted_zero (c μ : ℝ) (x g z : H) :
    quadMinorant c μ x g z =
      quadTilted (c - ⟪g, x⟫ + μ / 2 * ‖x‖ ^ 2) μ (g - μ • x) 0 z := by
  rw [quadMinorant_eq_quadTilted, quadTilted_eq_quadTilted_zero]

/-- **Completing the square (`quadTilted`)**: for any `b ≠ 0`,
`c + ⟪d, z⟫ + (b / 2) * ‖z - xHat‖ ^ 2` equals
`quadAnchor (c + ⟪d, xHat⟫ - ‖d‖ ^ 2 / (2 * b)) b (xHat - b⁻¹ • d) z`. -/
theorem quadTilted_eq_quadAnchor {c b : ℝ} (hb : b ≠ 0) (d xHat z : H) :
    quadTilted c b d xHat z =
      quadAnchor (c + ⟪d, xHat⟫ - ‖d‖ ^ 2 / (2 * b)) b (xHat - b⁻¹ • d) z := by
  simp only [quadTilted_def, quadAnchor_def]
  have hvec : z - (xHat - b⁻¹ • d) = (z - xHat) + b⁻¹ • d := by abel
  rw [hvec, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right, inner_sub_left, real_inner_comm z d, real_inner_comm xHat d]
  field_simp [hb]
  ring

/-- **Completing the square (`quadMinorant`)**: for any `μ ≠ 0`,
`c + ⟪g, z - x⟫ + (μ / 2) * ‖z - x‖ ^ 2` equals
`quadAnchor (c - ‖g‖ ^ 2 / (2 * μ)) μ (x - μ⁻¹ • g) z`. -/
theorem quadMinorant_eq_quadAnchor {c μ : ℝ} (hμ : μ ≠ 0) (x g z : H) :
    quadMinorant c μ x g z =
      quadAnchor (c - ‖g‖ ^ 2 / (2 * μ)) μ (x - μ⁻¹ • g) z := by
  rw [quadMinorant_eq_quadTilted, quadTilted_eq_quadAnchor hμ]
  simp only [sub_add_cancel]

/-- Adding an affine term `l + ⟪n, z - y⟫` to `quadMinorant c μ x g z` preserves strong
convexity and completes the square for `μ ≠ 0`. -/
theorem quadMinorant_add_linear_eq_quadAnchor {c l μ : ℝ} (hμ : μ ≠ 0) (x y g n z : H) :
    quadMinorant c μ x g z + (l + ⟪n, z - y⟫) =
      quadAnchor (c + l + ⟪n, x - y⟫ - ‖g + n‖ ^ 2 / (2 * μ)) μ (x - μ⁻¹ • (g + n)) z := by
  have hlin : quadMinorant c μ x g z + (l + ⟪n, z - y⟫) =
      quadMinorant (c + l + ⟪n, x - y⟫) μ x (g + n) z := by
    simp only [quadMinorant_def, inner_add_left, inner_sub_right]
    have hx : ⟪n, x - y⟫ = ⟪n, x⟫ - ⟪n, y⟫ := inner_sub_right n x y
    linarith
  rw [hlin, quadMinorant_eq_quadAnchor hμ]

/-- Fréchet derivative of `quadTilted c b d xHat` at `z`. -/
theorem hasFDerivAt_quadTilted (c b : ℝ) (d xHat z : H) :
    HasFDerivAt (quadTilted c b d xHat) (innerSL ℝ (d + b • (z - xHat))) z := by
  have hc : HasFDerivAt (fun w : H ↦ c + ⟪d, w⟫) (innerSL ℝ d) z := by
    have h0 := (innerSL ℝ d).hasFDerivAt (x := z)
    simpa only [innerSL_apply_apply] using h0.const_add c
  have hsum := hc.add (hasFDerivAt_quadAnchor (0 : ℝ) b xHat z)
  have hfun : (fun w : H ↦ c + ⟪d, w⟫ + quadAnchor 0 b xHat w) = quadTilted c b d xHat := by
    ext w
    simp [quadTilted_def, quadAnchor_def]
  rw [← hfun]
  refine hsum.congr_fderiv ?_
  ext v
  simp only [add_apply, innerSL_apply_apply, inner_add_left]

/-- Fréchet derivative of `quadMinorant c μ x g` at `z`. -/
theorem hasFDerivAt_quadMinorant (c μ : ℝ) (x g z : H) :
    HasFDerivAt (quadMinorant c μ x g) (innerSL ℝ (g + μ • (z - x))) z := by
  rw [show (quadMinorant c μ x g) = quadTilted (c - ⟪g, x⟫) μ g x from
    funext fun z ↦ quadMinorant_eq_quadTilted c μ x g z]
  exact hasFDerivAt_quadTilted (c - ⟪g, x⟫) μ g x z

/-- `quadTilted c b d xHat` is globally `b`-strongly convex whenever `b ≠ 0` or `b = 0`. -/
theorem strongConvexOn_quadTilted (c b : ℝ) (d xHat : H) :
    StrongConvexOn Set.univ b (quadTilted c b d xHat) := by
  rw [show (quadTilted c b d xHat) =
      quadTilted (c + b / 2 * ‖xHat‖ ^ 2) b (d - b • xHat) 0 from
    funext fun z ↦ quadTilted_eq_quadTilted_zero c b d xHat z]
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
  have hanc := (strongConvexOn_quadAnchor (c + b / 2 * ‖xHat‖ ^ 2) b (0 : H)).2
    (mem_univ x) (mem_univ y) hs ht hst
  simp only [quadAnchor_def, sub_zero] at hanc
  have hlin : ⟪d - b • xHat, s • x + t • y⟫ =
      s * ⟪d - b • xHat, x⟫ + t * ⟪d - b • xHat, y⟫ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  simp only [quadTilted_def, sub_zero, smul_eq_mul] at hanc ⊢
  linarith

/-- `quadMinorant c μ x g` is globally `μ`-strongly convex for every `μ : ℝ`. -/
theorem strongConvexOn_quadMinorant (c μ : ℝ) (x g : H) :
    StrongConvexOn Set.univ μ (quadMinorant c μ x g) := by
  rw [show (quadMinorant c μ x g) = quadTilted (c - ⟪g, x⟫) μ g x from
    funext fun z ↦ quadMinorant_eq_quadTilted c μ x g z]
  exact strongConvexOn_quadTilted (c - ⟪g, x⟫) μ g x

/-- When `0 < b`, `z` globally minimizes `quadTilted c b d xHat` iff `z = xHat - b⁻¹ • d`. -/
theorem isMinOn_quadTilted_iff {c b : ℝ} (hb : 0 < b) (d xHat z : H) :
    IsMinOn (quadTilted c b d xHat) Set.univ z ↔ z = xHat - b⁻¹ • d := by
  have heq : quadTilted c b d xHat =
      quadAnchor (c + ⟪d, xHat⟫ - ‖d‖ ^ 2 / (2 * b)) b (xHat - b⁻¹ • d) :=
    funext fun w ↦ quadTilted_eq_quadAnchor hb.ne' d xHat w
  rw [heq]
  exact isMinOn_quadAnchor_iff hb (xHat - b⁻¹ • d) z

/-- When `0 < b`, the global minimum of `quadTilted c b d xHat` is
`c + ⟪d, xHat⟫ - ‖d‖ ^ 2 / (2 * b)`. -/
theorem sInf_range_quadTilted {c b : ℝ} (hb : 0 < b) (d xHat : H) :
    sInf (Set.range (quadTilted c b d xHat)) = c + ⟪d, xHat⟫ - ‖d‖ ^ 2 / (2 * b) := by
  have heq : quadTilted c b d xHat =
      quadAnchor (c + ⟪d, xHat⟫ - ‖d‖ ^ 2 / (2 * b)) b (xHat - b⁻¹ • d) :=
    funext fun w ↦ quadTilted_eq_quadAnchor hb.ne' d xHat w
  rw [heq]
  exact sInf_range_quadAnchor hb.le (xHat - b⁻¹ • d)

/-- Standard quadratic form decomposition: when `0 < b`, any tilted quadratic
`Q(z) = c + ⟪d, z⟫ + (b / 2) * ‖z - xHat‖ ^ 2` equals
`sInf (Set.range Q) + (b / 2) * ‖z - (xHat - b⁻¹ • d)‖ ^ 2`. -/
theorem quadTilted_eq_sInf_add_half_norm_sq {c b : ℝ} (hb : 0 < b) (d xHat z : H) :
    quadTilted c b d xHat z =
      sInf (Set.range (quadTilted c b d xHat)) + b / 2 * ‖z - (xHat - b⁻¹ • d)‖ ^ 2 := by
  rw [sInf_range_quadTilted hb d xHat]
  exact quadTilted_eq_quadAnchor hb.ne' d xHat z

/-- When `0 < μ`, `z` globally minimizes `quadMinorant c μ x g` iff `z = x - μ⁻¹ • g`. -/
theorem isMinOn_quadMinorant_iff {c μ : ℝ} (hμ : 0 < μ) (x g z : H) :
    IsMinOn (quadMinorant c μ x g) Set.univ z ↔ z = x - μ⁻¹ • g := by
  have heq : quadMinorant c μ x g = quadAnchor (c - ‖g‖ ^ 2 / (2 * μ)) μ (x - μ⁻¹ • g) :=
    funext fun w ↦ quadMinorant_eq_quadAnchor hμ.ne' x g w
  rw [heq]
  exact isMinOn_quadAnchor_iff hμ (x - μ⁻¹ • g) z

/-- When `0 < μ`, `sInf (Set.range (quadMinorant c μ x g)) = c - ‖g‖ ^ 2 / (2 * μ)`. -/
theorem sInf_range_quadMinorant {c μ : ℝ} (hμ : 0 < μ) (x g : H) :
    sInf (Set.range (quadMinorant c μ x g)) = c - ‖g‖ ^ 2 / (2 * μ) := by
  have heq : quadMinorant c μ x g = quadAnchor (c - ‖g‖ ^ 2 / (2 * μ)) μ (x - μ⁻¹ • g) :=
    funext fun w ↦ quadMinorant_eq_quadAnchor hμ.ne' x g w
  rw [heq]
  exact sInf_range_quadAnchor hμ.le (x - μ⁻¹ • g)

end QuadTiltedMinorant

/-! ### 3. Sum of two anchor quadratics -/

section QuadAnchorAdd

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Two-quadratic aggregation identity**: whenever `b₁ + b₂ ≠ 0`,
`quadAnchor a₁ b₁ z₁ z + quadAnchor a₂ b₂ z₂ z` equals `quadAnchor a₁₂ (b₁ + b₂) z₁₂ z`, where
`a₁₂ = a₁ + a₂ + (b₁ * b₂) / (2 * (b₁ + b₂)) * ‖z₁ - z₂‖ ^ 2` and
`z₁₂ = (b₁ / (b₁ + b₂)) • z₁ + (b₂ / (b₁ + b₂)) • z₂`. -/
theorem quadAnchor_add_quadAnchor {a₁ b₁ a₂ b₂ : ℝ} (hb : b₁ + b₂ ≠ 0) (z₁ z₂ z : H) :
    quadAnchor a₁ b₁ z₁ z + quadAnchor a₂ b₂ z₂ z =
      quadAnchor (a₁ + a₂ + b₁ * b₂ / (2 * (b₁ + b₂)) * ‖z₁ - z₂‖ ^ 2) (b₁ + b₂)
        ((b₁ / (b₁ + b₂)) • z₁ + (b₂ / (b₁ + b₂)) • z₂) z := by
  set B : ℝ := b₁ + b₂
  set z₁₂ : H := (b₁ / B) • z₁ + (b₂ / B) • z₂
  have hB : B ≠ 0 := hb
  have hsplit₁ : z - z₁ = (z - z₁₂) + (b₂ / B) • (z₂ - z₁) := by
    apply smul_right_injective H hB
    dsimp only [z₁₂]
    rw [smul_add, smul_sub, smul_sub, smul_add, smul_smul, smul_smul, smul_smul,
      mul_div_cancel₀ b₁ hB, mul_div_cancel₀ b₂ hB]
    have hz : B • z = (b₁ + b₂) • z := rfl
    rw [hz]
    module
  have hsplit₂ : z - z₂ = (z - z₁₂) - (b₁ / B) • (z₂ - z₁) := by
    apply smul_right_injective H hB
    dsimp only [z₁₂]
    rw [smul_sub, smul_sub, smul_sub, smul_add, smul_smul, smul_smul, smul_smul,
      mul_div_cancel₀ b₁ hB, mul_div_cancel₀ b₂ hB]
    have hz : B • z = (b₁ + b₂) • z := rfl
    rw [hz]
    module
  have hn₁ : ‖z - z₁‖ ^ 2 =
      ‖z - z₁₂‖ ^ 2 + 2 * (b₂ / B) * ⟪z - z₁₂, z₂ - z₁⟫ + (b₂ / B) ^ 2 * ‖z₂ - z₁‖ ^ 2 := by
    rw [hsplit₁, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right]
    ring
  have hn₂ : ‖z - z₂‖ ^ 2 =
      ‖z - z₁₂‖ ^ 2 - 2 * (b₁ / B) * ⟪z - z₁₂, z₂ - z₁⟫ + (b₁ / B) ^ 2 * ‖z₂ - z₁‖ ^ 2 := by
    rw [hsplit₂, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right]
    ring
  simp only [quadAnchor_def]
  rw [hn₁, hn₂, norm_sub_rev z₁ z₂]
  have hinner_cancel : b₁ / 2 * (2 * (b₂ / B) * ⟪z - z₁₂, z₂ - z₁⟫) -
      b₂ / 2 * (2 * (b₁ / B) * ⟪z - z₁₂, z₂ - z₁⟫) = 0 := by ring
  have hmain : b₁ / 2 * ‖z - z₁₂‖ ^ 2 + b₂ / 2 * ‖z - z₁₂‖ ^ 2 =
      (b₁ + b₂) / 2 * ‖z - z₁₂‖ ^ 2 := by ring
  have hcross : b₁ / 2 * ((b₂ / B) ^ 2 * ‖z₂ - z₁‖ ^ 2) +
      b₂ / 2 * ((b₁ / B) ^ 2 * ‖z₂ - z₁‖ ^ 2) =
      b₁ * b₂ / (2 * B) * ‖z₂ - z₁‖ ^ 2 := by
    have hB_def : B = b₁ + b₂ := rfl
    field_simp [hB]
    rw [hB_def]
    ring
  linarith

/-- When `0 < b₁ + b₂`, `z` globally minimizes `quadAnchor a₁ b₁ z₁ + quadAnchor a₂ b₂ z₂`
if and only if `z = (b₁ / (b₁ + b₂)) • z₁ + (b₂ / (b₁ + b₂)) • z₂`. -/
theorem isMinOn_quadAnchor_add_quadAnchor_iff {a₁ b₁ a₂ b₂ : ℝ} (hb : 0 < b₁ + b₂) (z₁ z₂ z : H) :
    IsMinOn (fun w : H ↦ quadAnchor a₁ b₁ z₁ w + quadAnchor a₂ b₂ z₂ w) Set.univ z ↔
      z = (b₁ / (b₁ + b₂)) • z₁ + (b₂ / (b₁ + b₂)) • z₂ := by
  have heq : (fun w : H ↦ quadAnchor a₁ b₁ z₁ w + quadAnchor a₂ b₂ z₂ w) =
      quadAnchor (a₁ + a₂ + b₁ * b₂ / (2 * (b₁ + b₂)) * ‖z₁ - z₂‖ ^ 2) (b₁ + b₂)
        ((b₁ / (b₁ + b₂)) • z₁ + (b₂ / (b₁ + b₂)) • z₂) :=
    funext fun w ↦ quadAnchor_add_quadAnchor hb.ne' z₁ z₂ w
  rw [heq]
  exact isMinOn_quadAnchor_iff hb _ z

/-- When `0 < b₁ + b₂`, the infimum of `quadAnchor a₁ b₁ z₁ + quadAnchor a₂ b₂ z₂` equals
`a₁ + a₂ + (b₁ * b₂) / (2 * (b₁ + b₂)) * ‖z₁ - z₂‖ ^ 2`. -/
theorem sInf_range_quadAnchor_add_quadAnchor {a₁ b₁ a₂ b₂ : ℝ} (hb : 0 < b₁ + b₂) (z₁ z₂ : H) :
    sInf (Set.range (fun z : H ↦ quadAnchor a₁ b₁ z₁ z + quadAnchor a₂ b₂ z₂ z)) =
      a₁ + a₂ + b₁ * b₂ / (2 * (b₁ + b₂)) * ‖z₁ - z₂‖ ^ 2 := by
  have heq : (fun w : H ↦ quadAnchor a₁ b₁ z₁ w + quadAnchor a₂ b₂ z₂ w) =
      quadAnchor (a₁ + a₂ + b₁ * b₂ / (2 * (b₁ + b₂)) * ‖z₁ - z₂‖ ^ 2) (b₁ + b₂)
        ((b₁ / (b₁ + b₂)) • z₁ + (b₂ / (b₁ + b₂)) • z₂) :=
    funext fun w ↦ quadAnchor_add_quadAnchor hb.ne' z₁ z₂ w
  rw [heq]
  exact sInf_range_quadAnchor hb.le _

end QuadAnchorAdd

/-! ### 4. Finite sums of minorant quadratics and aggregate optimality -/

section SumQuadMinorant

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every finite sum of `quadMinorant` quadratics coincides with a single `quadTilted` quadratic
centered at the origin. -/
theorem sum_quadMinorant_eq_quadTilted_zero (s : Finset ι) (c μ : ι → ℝ) (x g : ι → H) (z : H) :
    (∑ i ∈ s, quadMinorant (c i) (μ i) (x i) (g i) z) =
      quadTilted (∑ i ∈ s, (c i - ⟪g i, x i⟫ + μ i / 2 * ‖x i‖ ^ 2)) (∑ i ∈ s, μ i)
        (∑ i ∈ s, (g i - μ i • x i)) 0 z := by
  simp only [quadMinorant_eq_quadTilted_zero, quadTilted_def, sub_zero,
    Finset.sum_add_distrib]
  rw [← sum_inner, ← Finset.sum_mul, ← Finset.sum_div]

/-- Fréchet derivative of a finite sum of `quadMinorant` quadratics at `z`. -/
theorem hasFDerivAt_sum_quadMinorant (s : Finset ι) (c μ : ι → ℝ) (x g : ι → H) (z : H) :
    HasFDerivAt (fun w : H ↦ ∑ i ∈ s, quadMinorant (c i) (μ i) (x i) (g i) w)
      (innerSL ℝ (∑ i ∈ s, (g i + μ i • (z - x i)))) z := by
  have hderiv : HasFDerivAt
      (quadTilted (∑ i ∈ s, (c i - ⟪g i, x i⟫ + μ i / 2 * ‖x i‖ ^ 2)) (∑ i ∈ s, μ i)
        (∑ i ∈ s, (g i - μ i • x i)) 0)
      (innerSL ℝ ((∑ i ∈ s, (g i - μ i • x i)) + (∑ i ∈ s, μ i) • (z - 0))) z :=
    hasFDerivAt_quadTilted _ _ _ 0 z
  have hfun : (fun w : H ↦ ∑ i ∈ s, quadMinorant (c i) (μ i) (x i) (g i) w) =
      quadTilted (∑ i ∈ s, (c i - ⟪g i, x i⟫ + μ i / 2 * ‖x i‖ ^ 2)) (∑ i ∈ s, μ i)
        (∑ i ∈ s, (g i - μ i • x i)) 0 :=
    funext fun w ↦ sum_quadMinorant_eq_quadTilted_zero s c μ x g w
  rw [hfun]
  refine hderiv.congr_fderiv ?_
  congr 1
  simp only [sub_zero, Finset.sum_smul, ← Finset.sum_add_distrib, smul_sub]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  abel

/-- Global `(∑ i ∈ s, μ i)`-strong convexity of a finite sum of `quadMinorant` quadratics. -/
theorem strongConvexOn_sum_quadMinorant (s : Finset ι) (c μ : ι → ℝ) (x g : ι → H) :
    StrongConvexOn Set.univ (∑ i ∈ s, μ i)
      (fun w : H ↦ ∑ i ∈ s, quadMinorant (c i) (μ i) (x i) (g i) w) := by
  have hfun : (fun w : H ↦ ∑ i ∈ s, quadMinorant (c i) (μ i) (x i) (g i) w) =
      quadTilted (∑ i ∈ s, (c i - ⟪g i, x i⟫ + μ i / 2 * ‖x i‖ ^ 2)) (∑ i ∈ s, μ i)
        (∑ i ∈ s, (g i - μ i • x i)) 0 :=
    funext fun w ↦ sum_quadMinorant_eq_quadTilted_zero s c μ x g w
  rw [hfun]
  exact strongConvexOn_quadTilted _ _ _ 0

/-- Equivalence between vanishing aggregate gradient and the closed-form stationary point of a
finite sum of `quadMinorant` quadratics when `∑ i ∈ s, μ i ≠ 0`. -/
theorem sum_quadMinorant_grad_eq_zero_iff (s : Finset ι) {μ : ι → ℝ} (hμ : ∑ i ∈ s, μ i ≠ 0)
    (x g : ι → H) (z : H) :
    (∑ i ∈ s, (g i + μ i • (z - x i))) = 0 ↔
      z = -(∑ i ∈ s, μ i)⁻¹ • ∑ i ∈ s, (g i - μ i • x i) := by
  have hdecomp : (∑ i ∈ s, (g i + μ i • (z - x i))) =
      (∑ i ∈ s, (g i - μ i • x i)) + (∑ i ∈ s, μ i) • z := by
    simp only [smul_sub, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    abel
  rw [hdecomp]
  constructor
  · intro h0
    apply smul_right_injective H hμ
    dsimp only
    rw [neg_smul, smul_neg, smul_inv_smul₀ hμ]
    exact eq_neg_of_add_eq_zero_right h0
  · intro hz
    rw [hz, neg_smul, smul_neg, smul_inv_smul₀ hμ, add_neg_cancel]

/-- Canonical `quadAnchor` identity around any stationary point `zStar` where the aggregate gradient
`∑ i ∈ s, (g i + μ i • (zStar - x i))` vanishes (with no positivity condition needed on `∑ μ`). -/
theorem sum_quadMinorant_eq_quadAnchor_of_grad_eq_zero (s : Finset ι) (c μ : ι → ℝ) (x g : ι → H)
    {zStar : H} (hz : (∑ i ∈ s, (g i + μ i • (zStar - x i))) = 0) (z : H) :
    (∑ i ∈ s, quadMinorant (c i) (μ i) (x i) (g i) z) =
      quadAnchor (∑ i ∈ s, quadMinorant (c i) (μ i) (x i) (g i) zStar)
        (∑ i ∈ s, μ i) zStar z := by
  set D : H := ∑ i ∈ s, (g i - μ i • x i)
  set B : ℝ := ∑ i ∈ s, μ i
  have hDB : D + B • zStar = 0 := by
    rw [← hz]
    simp only [D, B, smul_sub, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    abel
  have hD : (∑ i ∈ s, (g i - μ i • x i)) = -((∑ i ∈ s, μ i) • zStar) :=
    eq_neg_of_add_eq_zero_left hDB
  rw [sum_quadMinorant_eq_quadTilted_zero, sum_quadMinorant_eq_quadTilted_zero]
  simp only [quadTilted_def, quadAnchor_def, sub_zero]
  rw [hD, inner_neg_left, inner_neg_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm z zStar]
  ring

/-- When `0 < ∑ i ∈ s, μ i`, `zStar` globally minimizes
`∑ i ∈ s, quadMinorant (c i) (μ i) (x i) (g i)` if and only if its aggregate gradient vanishes at
`zStar`. -/
theorem isMinOn_sum_quadMinorant_iff_grad_eq_zero (s : Finset ι) (c : ι → ℝ) {μ : ι → ℝ}
    (hμ : 0 < ∑ i ∈ s, μ i) (x g : ι → H) (zStar : H) :
    IsMinOn (fun w : H ↦ ∑ i ∈ s, quadMinorant (c i) (μ i) (x i) (g i) w) Set.univ zStar ↔
      (∑ i ∈ s, (g i + μ i • (zStar - x i))) = 0 := by
  have hfun : (fun w : H ↦ ∑ i ∈ s, quadMinorant (c i) (μ i) (x i) (g i) w) =
      quadTilted (∑ i ∈ s, (c i - ⟪g i, x i⟫ + μ i / 2 * ‖x i‖ ^ 2)) (∑ i ∈ s, μ i)
        (∑ i ∈ s, (g i - μ i • x i)) 0 :=
    funext fun w ↦ sum_quadMinorant_eq_quadTilted_zero s c μ x g w
  rw [hfun, isMinOn_quadTilted_iff hμ, zero_sub,
    sum_quadMinorant_grad_eq_zero_iff s hμ.ne' x g zStar, neg_smul]

/-- Existence and uniqueness of the global minimizer of
`∑ i ∈ s, quadMinorant (c i) (μ i) (x i) (g i)` whenever `0 < ∑ i ∈ s, μ i`. -/
theorem existsUnique_isMinOn_sum_quadMinorant (s : Finset ι) (c : ι → ℝ) {μ : ι → ℝ}
    (hμ : 0 < ∑ i ∈ s, μ i) (x g : ι → H) :
    ∃! zStar : H,
      IsMinOn (fun w : H ↦ ∑ i ∈ s, quadMinorant (c i) (μ i) (x i) (g i) w) Set.univ zStar := by
  refine ⟨-(∑ i ∈ s, μ i)⁻¹ • ∑ i ∈ s, (g i - μ i • x i), ?_, fun y hy ↦ ?_⟩
  · dsimp only
    rw [isMinOn_sum_quadMinorant_iff_grad_eq_zero s c hμ x g,
      sum_quadMinorant_grad_eq_zero_iff s hμ.ne' x g]
  · dsimp only at hy
    rw [isMinOn_sum_quadMinorant_iff_grad_eq_zero s c hμ x g,
      sum_quadMinorant_grad_eq_zero_iff s hμ.ne' x g] at hy
    exact hy

end SumQuadMinorant

/-! ### 5. Primal–dual step-weight telescoping and scalar recurrences -/

section StepTelescoping

/-- **Primal–dual step-weight telescoping identity** on any real vector space `E`: if
`(μ * ∑ s ≤ t, λ s + βbar) * α t = λ t` for all `t ≤ k`, then subtracting the weighted vector
sum from the curvature-weighted cumulative displacement sum yields exact scaling by
`μ * ∑ i ≤ k, λ i + βbar`. -/
theorem primalDual_stepSum_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (lam α : ℕ → ℝ) (μ βbar : ℝ) (v : ℕ → E) (k : ℕ)
    (hstep : ∀ t ≤ k, (μ * (∑ s ∈ Finset.range (t + 1), lam s) + βbar) * α t = lam t) :
    (∑ i ∈ Finset.range (k + 1), (lam i * μ) • (-∑ t ∈ Finset.range i, α t • v t)) -
        (∑ i ∈ Finset.range (k + 1), lam i • v i) =
      (μ * (∑ i ∈ Finset.range (k + 1), lam i) + βbar) •
        (-∑ t ∈ Finset.range (k + 1), α t • v t) := by
  induction k with
  | zero =>
    have h0 : (μ * lam 0 + βbar) * α 0 = lam 0 := by
      simpa only [zero_add, Finset.range_one, Finset.sum_singleton] using hstep 0 (le_refl 0)
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
      Finset.sum_empty, neg_zero, smul_zero, zero_sub, smul_neg, smul_smul, h0]
  | succ m ih =>
    have ihm := ih fun t ht ↦ hstep t (Nat.le_succ_of_le ht)
    have hm1 := hstep (m + 1) (le_refl (m + 1))
    rw [Finset.sum_range_succ (fun i ↦ (lam i * μ) • (-∑ t ∈ Finset.range i, α t • v t)) (m + 1),
      Finset.sum_range_succ (fun i ↦ lam i • v i) (m + 1)]
    have hsub :
        ((∑ i ∈ Finset.range (m + 1), (lam i * μ) • (-∑ t ∈ Finset.range i, α t • v t)) +
            (lam (m + 1) * μ) • (-∑ t ∈ Finset.range (m + 1), α t • v t)) -
          ((∑ i ∈ Finset.range (m + 1), lam i • v i) + lam (m + 1) • v (m + 1)) =
        ((∑ i ∈ Finset.range (m + 1), (lam i * μ) • (-∑ t ∈ Finset.range i, α t • v t)) -
            ∑ i ∈ Finset.range (m + 1), lam i • v i) +
          (lam (m + 1) * μ) • (-∑ t ∈ Finset.range (m + 1), α t • v t) -
          lam (m + 1) • v (m + 1) := by abel
    rw [hsub, ihm, ← add_smul]
    have hweight :
        μ * (∑ i ∈ Finset.range (m + 1), lam i) + βbar + lam (m + 1) * μ =
          μ * (∑ i ∈ Finset.range (m + 2), lam i) + βbar := by
      rw [Finset.sum_range_succ (fun i ↦ lam i) (m + 1)]
      ring
    rw [hweight, Finset.sum_range_succ (fun t ↦ α t • v t) (m + 1), neg_add, smul_add,
      ← hm1]
    simp only [smul_neg, ← smul_smul, sub_eq_add_neg]

/-- **Dual-weight inversion recurrence**: if `(μ * lam 0 + βbar) * α 0 = lam 0` and
`lam (k + 1) = (α (k + 1) / (1 - μ * α (k + 1))) * (lam k / α k)` with `α k ≠ 0` and
`1 - μ * α (k + 1) ≠ 0`, then `(μ * ∑ i ≤ k, lam i + βbar) * α k = lam k` for every `k : ℕ`. -/
theorem stepWeight_inv_recurrence {μ βbar : ℝ} {α lam : ℕ → ℝ}
    (h0 : (μ * lam 0 + βbar) * α 0 = lam 0)
    (hrec : ∀ k, lam (k + 1) = (α (k + 1) / (1 - μ * α (k + 1))) * (lam k / α k))
    (hα_ne : ∀ k, α k ≠ 0) (hone : ∀ k, 1 - μ * α (k + 1) ≠ 0) (k : ℕ) :
    (μ * (∑ i ∈ Finset.range (k + 1), lam i) + βbar) * α k = lam k := by
  induction k with
  | zero =>
    simpa only [zero_add, Finset.range_one, Finset.sum_singleton] using h0
  | succ m ih =>
    have hsum_eq : μ * (∑ i ∈ Finset.range (m + 2), lam i) + βbar =
        (μ * (∑ i ∈ Finset.range (m + 1), lam i) + βbar) + μ * lam (m + 1) := by
      rw [Finset.sum_range_succ lam (m + 1)]
      ring
    have hW_eq : μ * (∑ i ∈ Finset.range (m + 1), lam i) + βbar = lam m / α m :=
      (eq_div_iff (hα_ne m)).mpr ih
    have hm_rec := hrec m
    have h1 := hone m
    rw [hsum_eq, hW_eq]
    rw [hm_rec]
    field_simp [h1, hα_ne m]
    ring

/-- **Closed-form dual-weight product formula**: under
`lam (k + 1) = (α (k + 1) / (1 - μ * α (k + 1))) * (lam k / α k)`,
`lam T = (α T / ∏ k ∈ Finset.Icc 1 T, (1 - μ * α k)) * (lam 0 / α 0)`. -/
theorem stepWeight_prod_formula {μ : ℝ} {α lam : ℕ → ℝ}
    (hrec : ∀ k, lam (k + 1) = (α (k + 1) / (1 - μ * α (k + 1))) * (lam k / α k))
    (hα_ne : ∀ k, α k ≠ 0) (hone : ∀ k, 1 - μ * α (k + 1) ≠ 0) (T : ℕ) :
    lam T = (α T / ∏ k ∈ Finset.Icc 1 T, (1 - μ * α k)) * (lam 0 / α 0) := by
  induction T with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.prod_empty, div_one]
    exact (mul_div_cancel₀ (lam 0) (hα_ne 0)).symm
  | succ m ih =>
    rw [hrec m, ih]
    have hprod : ∏ k ∈ Finset.Icc 1 (m + 1), (1 - μ * α k) =
        (∏ k ∈ Finset.Icc 1 m, (1 - μ * α k)) * (1 - μ * α (m + 1)) := by
      rw [Finset.prod_Icc_succ_top (by omega)]
    have hprod_ne : (∏ k ∈ Finset.Icc 1 m, (1 - μ * α k)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.1 hj).1
      rw [hr]
      simpa only [Nat.add_comm 1 r] using hone r
    rw [hprod]
    field_simp [hα_ne 0, hα_ne m, hone m, hprod_ne]

/-- **Exact affine recurrence unrolling**: if `a (k + 1) ≤ b * a k + c` for all `k` with `b ≥ 0`
and `b ≠ 1`, then `a T ≤ b ^ T * a 0 + c * (b ^ T - 1) / (b - 1)`. -/
theorem affine_recurrence_le_exact {a : ℕ → ℝ} {b c : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≠ 1)
    (hrec : ∀ k, a (k + 1) ≤ b * a k + c) (T : ℕ) :
    a T ≤ b ^ T * a 0 + c * (b ^ T - 1) / (b - 1) := by
  induction T with
  | zero => simp
  | succ m ih =>
    have hsub : b - 1 ≠ 0 := sub_ne_zero.2 hb1
    have hstep : a (m + 1) ≤ b * (b ^ m * a 0 + c * (b ^ m - 1) / (b - 1)) + c :=
      calc a (m + 1) ≤ b * a m + c := hrec m
        _ ≤ b * (b ^ m * a 0 + c * (b ^ m - 1) / (b - 1)) + c := by gcongr
    refine hstep.trans_eq ?_
    rw [pow_succ']
    field_simp [hsub]
    ring

/-- **Exponential-envelope affine recurrence bound**: if `1 < b`, `0 ≤ c`, and
`a (k + 1) ≤ b * a k + c` for all `k`, then `a T ≤ b ^ T * (a 0 + c / (b - 1))`. -/
theorem affine_recurrence_le_pow {a : ℕ → ℝ} {b c : ℝ} (hb : 1 < b) (hc : 0 ≤ c)
    (hrec : ∀ k, a (k + 1) ≤ b * a k + c) (T : ℕ) :
    a T ≤ b ^ T * (a 0 + c / (b - 1)) := by
  refine (affine_recurrence_le_exact (zero_le_one.trans hb.le) hb.ne' hrec T).trans ?_
  have hb_sub : 0 < b - 1 := sub_pos.2 hb
  have hdiv : c * (b ^ T - 1) / (b - 1) ≤ b ^ T * (c / (b - 1)) := by
    calc c * (b ^ T - 1) / (b - 1) ≤ c * b ^ T / (b - 1) := by
          gcongr
          linarith
      _ = b ^ T * (c / (b - 1)) := by ring
  nlinarith

end StepTelescoping

/-! ### 6. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- On any nontrivial real inner product space `H`, there exist distinct centers `z₁ ≠ z₂`, positive
curvatures `b₁, b₂ > 0`, and non-zero step data exhibiting strict excess in two-quadratic
aggregation, exact completing the square, and non-zero step-weight telescoping. -/
theorem exists_quadAnchor_add_strict_excess_witness (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (z₁ z₂ : H) (a₁ a₂ b₁ b₂ : ℝ),
      0 < b₁ ∧ 0 < b₂ ∧ z₁ ≠ z₂ ∧
        a₁ + a₂ < sInf (Set.range (fun z : H ↦ quadAnchor a₁ b₁ z₁ z + quadAnchor a₂ b₂ z₂ z)) ∧
        IsMinOn (fun z : H ↦ quadAnchor a₁ b₁ z₁ z + quadAnchor a₂ b₂ z₂ z) Set.univ
          ((b₁ / (b₁ + b₂)) • z₁ + (b₂ / (b₁ + b₂)) • z₂) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨0, v, 0, 0, 1, 1, one_pos, one_pos, hv.symm, ?_, ?_⟩
  · rw [sInf_range_quadAnchor_add_quadAnchor (by norm_num) 0 v]
    have hnorm : 0 < ‖(0 : H) - v‖ ^ 2 := by
      have : ‖(0 : H) - v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hv.symm)
      positivity
    linarith
  · exact (isMinOn_quadAnchor_add_quadAnchor_iff (by norm_num) 0 v _).2 rfl

/-- Sharpness of `0 < b` for unique minimization of `quadAnchor`: at `b = 0` on any nontrivial
space `H`, every point is a global minimizer, refuting uniqueness. -/
theorem exists_quadAnchor_zero_curv_nonunique (H : Type*)
    [NormedAddCommGroup H] [Nontrivial H] (a : ℝ) (z₀ : H) :
    ∃ z₁ : H, z₁ ≠ z₀ ∧ IsMinOn (quadAnchor a 0 z₀) Set.univ z₁ := by
  obtain ⟨z₁, hz₁⟩ := exists_ne z₀
  exact ⟨z₁, hz₁, isMinOn_univ_iff.2 fun z ↦ by simp⟩

/-- Sharpness of `0 ≤ b` for boundedness below of `quadAnchor`: at `b = -1` on any nontrivial
real normed space `H`, `Set.range (quadAnchor a (-1) z₀)` is unbounded below. -/
theorem exists_quadAnchor_neg_curv_not_bddBelow (H : Type*)
    [NormedAddCommGroup H] [NormedSpace ℝ H] [Nontrivial H] (a : ℝ) (z₀ : H) :
    ¬ BddBelow (Set.range (quadAnchor a (-1) z₀)) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  rintro ⟨m, hm⟩
  have hex : ∃ n : ℕ, 2 * (a - m) < ((n : ℝ) * ‖v‖) ^ 2 := by
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.sqrt (max (2 * (a - m)) 0) / ‖v‖)
    refine ⟨n, ?_⟩
    have h1 : Real.sqrt (max (2 * (a - m)) 0) < (n : ℝ) * ‖v‖ := (div_lt_iff₀ hv_pos).1 hn
    have hsq := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rw [Real.sq_sqrt (le_max_right _ _)] at hsq
    exact lt_of_le_of_lt (le_max_left _ _) hsq
  obtain ⟨n, hn⟩ := hex
  have hle := hm ⟨z₀ + (n : ℝ) • v, rfl⟩
  rw [quadAnchor_def, add_sub_cancel_left, norm_smul, Real.norm_natCast] at hle
  linarith

/-- Sharpness of the step-weight coupling hypothesis `(μ * ∑ λ + βbar) * α = λ` in
`primalDual_stepSum_eq`: violating it breaks the identity even on `ℝ`. -/
theorem exists_stepSum_ne_of_weight_mismatch :
    ∃ (lam α : ℕ → ℝ) (μ βbar : ℝ) (v : ℕ → ℝ) (k : ℕ),
      (∑ i ∈ Finset.range (k + 1), (lam i * μ) * (-∑ t ∈ Finset.range i, α t * v t)) -
          (∑ i ∈ Finset.range (k + 1), lam i * v i) ≠
        (μ * (∑ i ∈ Finset.range (k + 1), lam i) + βbar) *
          (-∑ t ∈ Finset.range (k + 1), α t * v t) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, 1, 0, fun _ ↦ 1, 1, ?_⟩
  norm_num [Finset.sum_range_succ]

end Witnesses

end Optimization

end
