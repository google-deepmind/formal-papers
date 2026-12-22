module

public import PaperLib.NumericalAnalysis.Interpolation.CubicHermiteBasis

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.ComputeDegree

/-!
# Hermite Cubic Basis Polynomials and Two-Point Piecewise Cubic Interpolation

Local polynomial and calculus foundations of Hermite cubic spline interpolation in an arbitrary
real normed vector space `E`, built on the canonical scalar Hermite basis functions
`NumericalAnalysis.hermiteH00`..`NumericalAnalysis.hermiteH11` and their derivative profiles
`NumericalAnalysis.hermiteH00Deriv`..`NumericalAnalysis.hermiteH11Deriv`: reference Hermite cubic
basis polynomials in `ℝ[X]` with exact degrees, formal derivatives, linear independence, and
`natDegree ≤ 3` basis expansion; cubic vector-valued polynomials `IsCubicVecPoly` with basepoint
re-centering and two-point homogeneous vanishing; the two-point Hermite cubic interpolant
`hermiteCubicPiece` (definitionally bridged to `NumericalAnalysis.cubicHermite a (b - a)`) and
derivative profile `hermiteCubicPieceDeriv` with exact global and `Set.Icc` calculus and two-point
uniqueness; and cubic reproduction and quartic non-reproduction examples on `ℝ`.

## Main declarations

* `NumericalAnalysis.hermiteH00Poly`, `NumericalAnalysis.hermiteH10Poly`,
  `NumericalAnalysis.hermiteH01Poly`, `NumericalAnalysis.hermiteH11Poly`,
  `NumericalAnalysis.linearIndependent_hermiteBasisPoly`,
  `NumericalAnalysis.eq_hermiteBasisPoly_of_natDegree_le_three`.
* `HermiteSpline.IsCubicVecPoly`, `HermiteSpline.isCubicVecPoly_iff_sub`,
  `HermiteSpline.IsCubicVecPoly.eq_zero_of_endpoints`.
* `HermiteSpline.hermiteCubicPiece`, `HermiteSpline.hermiteCubicPiece_eq_cubicHermite`,
  `HermiteSpline.hermiteCubicPieceDeriv`, `HermiteSpline.hasDerivAt_hermiteCubicPiece`,
  `HermiteSpline.derivWithin_hermiteCubicPiece_Icc`,
  `HermiteSpline.eq_hermiteCubicPiece_of_isCubicVecPoly`,
  `HermiteSpline.eqOn_hermiteCubicPiece_of_isCubicVecPoly`,
  `HermiteSpline.not_isCubicVecPoly_pow_four`.

## References

* Wenqiang Yang, Wenyuan Wu, Robert M. Corless, *Optimal Solution of Linear Ordinary
  Differential Equations by Conjugate Gradient Method*, arXiv:1805.01085 (2018) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section
open scoped Polynomial

namespace NumericalAnalysis

/-! ### 1. Reference Hermite Cubic Polynomials in `ℝ[X]` -/

section BasisPolys

open Polynomial

/-- Left-value reference Hermite cubic polynomial `2 X³ - 3 X² + 1 ∈ ℝ[X]`. -/
@[expose] def hermiteH00Poly : ℝ[X] := 2 * X ^ 3 - 3 * X ^ 2 + 1

/-- Left-slope reference Hermite cubic polynomial `X³ - 2 X² + X ∈ ℝ[X]`. -/
@[expose] def hermiteH10Poly : ℝ[X] := X ^ 3 - 2 * X ^ 2 + X

/-- Right-value reference Hermite cubic polynomial `-2 X³ + 3 X² ∈ ℝ[X]`. -/
@[expose] def hermiteH01Poly : ℝ[X] := -2 * X ^ 3 + 3 * X ^ 2

/-- Right-slope reference Hermite cubic polynomial `X³ - X² ∈ ℝ[X]`. -/
@[expose] def hermiteH11Poly : ℝ[X] := X ^ 3 - X ^ 2

/-- Unfolding of `hermiteH00Poly`. -/
theorem hermiteH00Poly_def : hermiteH00Poly = 2 * X ^ 3 - 3 * X ^ 2 + 1 := rfl

/-- Unfolding of `hermiteH10Poly`. -/
theorem hermiteH10Poly_def : hermiteH10Poly = X ^ 3 - 2 * X ^ 2 + X := rfl

/-- Unfolding of `hermiteH01Poly`. -/
theorem hermiteH01Poly_def : hermiteH01Poly = -2 * X ^ 3 + 3 * X ^ 2 := rfl

/-- Unfolding of `hermiteH11Poly`. -/
theorem hermiteH11Poly_def : hermiteH11Poly = X ^ 3 - X ^ 2 := rfl

/-- Exact `natDegree` of `hermiteH00Poly`. -/
@[simp, grind =] theorem natDegree_hermiteH00Poly : hermiteH00Poly.natDegree = 3 := by
  rw [hermiteH00Poly_def]; compute_degree!

/-- Exact `natDegree` of `hermiteH10Poly`. -/
@[simp, grind =] theorem natDegree_hermiteH10Poly : hermiteH10Poly.natDegree = 3 := by
  rw [hermiteH10Poly_def]; compute_degree!

/-- Exact `natDegree` of `hermiteH01Poly`. -/
@[simp, grind =] theorem natDegree_hermiteH01Poly : hermiteH01Poly.natDegree = 3 := by
  rw [hermiteH01Poly_def]; compute_degree!

/-- Exact `natDegree` of `hermiteH11Poly`. -/
@[simp, grind =] theorem natDegree_hermiteH11Poly : hermiteH11Poly.natDegree = 3 := by
  rw [hermiteH11Poly_def]; compute_degree!

/-- Exact `degree` of `hermiteH00Poly`. -/
@[simp, grind =] theorem degree_hermiteH00Poly : hermiteH00Poly.degree = 3 := by
  rw [hermiteH00Poly_def]; compute_degree!

/-- Exact `degree` of `hermiteH10Poly`. -/
@[simp, grind =] theorem degree_hermiteH10Poly : hermiteH10Poly.degree = 3 := by
  rw [hermiteH10Poly_def]; compute_degree!

/-- Exact `degree` of `hermiteH01Poly`. -/
@[simp, grind =] theorem degree_hermiteH01Poly : hermiteH01Poly.degree = 3 := by
  rw [hermiteH01Poly_def]; compute_degree!

/-- Exact `degree` of `hermiteH11Poly`. -/
@[simp, grind =] theorem degree_hermiteH11Poly : hermiteH11Poly.degree = 3 := by
  rw [hermiteH11Poly_def]; compute_degree!

/-- `hermiteH00Poly` has polynomial degree at most `3`. -/
theorem degree_hermiteH00Poly_le_three : hermiteH00Poly.degree ≤ 3 := degree_hermiteH00Poly.le

/-- `hermiteH10Poly` has polynomial degree at most `3`. -/
theorem degree_hermiteH10Poly_le_three : hermiteH10Poly.degree ≤ 3 := degree_hermiteH10Poly.le

/-- `hermiteH01Poly` has polynomial degree at most `3`. -/
theorem degree_hermiteH01Poly_le_three : hermiteH01Poly.degree ≤ 3 := degree_hermiteH01Poly.le

/-- `hermiteH11Poly` has polynomial degree at most `3`. -/
theorem degree_hermiteH11Poly_le_three : hermiteH11Poly.degree ≤ 3 := degree_hermiteH11Poly.le

/-- Formal polynomial derivative of `hermiteH00Poly`. -/
@[simp, grind =]
theorem derivative_hermiteH00Poly : derivative hermiteH00Poly = 6 * X ^ 2 - 6 * X := by
  rw [hermiteH00Poly_def]
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_ofNat, derivative_one,
    derivative_X_pow, Nat.cast_ofNat, map_ofNat, zero_mul, zero_add, add_zero]; ring

/-- Formal polynomial derivative of `hermiteH10Poly`. -/
@[simp, grind =]
theorem derivative_hermiteH10Poly : derivative hermiteH10Poly = 3 * X ^ 2 - 4 * X + 1 := by
  rw [hermiteH10Poly_def]
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_ofNat, derivative_X_pow,
    derivative_X, Nat.cast_ofNat, map_ofNat, zero_mul, zero_add]; ring

/-- Formal polynomial derivative of `hermiteH01Poly`. -/
@[simp, grind =]
theorem derivative_hermiteH01Poly : derivative hermiteH01Poly = -6 * X ^ 2 + 6 * X := by
  rw [hermiteH01Poly_def]
  simp only [derivative_add, derivative_neg, derivative_mul, derivative_ofNat, derivative_X_pow,
    Nat.cast_ofNat, map_ofNat, zero_mul, zero_add]; ring

/-- Formal polynomial derivative of `hermiteH11Poly`. -/
@[simp, grind =]
theorem derivative_hermiteH11Poly : derivative hermiteH11Poly = 3 * X ^ 2 - 2 * X := by
  rw [hermiteH11Poly_def]
  simp only [derivative_sub, derivative_X_pow, Nat.cast_ofNat, map_ofNat]; ring

/-- Evaluating `hermiteH00Poly` at `τ` agrees with `hermiteH00 τ`. -/
@[simp, grind =] theorem eval_hermiteH00Poly (τ : ℝ) : hermiteH00Poly.eval τ = hermiteH00 τ := by
  simp [hermiteH00Poly_def]

/-- Evaluating `hermiteH10Poly` at `τ` agrees with `hermiteH10 τ`. -/
@[simp, grind =] theorem eval_hermiteH10Poly (τ : ℝ) : hermiteH10Poly.eval τ = hermiteH10 τ := by
  simp [hermiteH10Poly_def]

/-- Evaluating `hermiteH01Poly` at `τ` agrees with `hermiteH01 τ`. -/
@[simp, grind =] theorem eval_hermiteH01Poly (τ : ℝ) : hermiteH01Poly.eval τ = hermiteH01 τ := by
  simp [hermiteH01Poly_def]

/-- Evaluating `hermiteH11Poly` at `τ` agrees with `hermiteH11 τ`. -/
@[simp, grind =] theorem eval_hermiteH11Poly (τ : ℝ) : hermiteH11Poly.eval τ = hermiteH11 τ := by
  simp [hermiteH11Poly_def]

/-- Evaluating `derivative hermiteH00Poly` at `τ` agrees with `hermiteH00Deriv τ`. -/
theorem eval_derivative_hermiteH00Poly (τ : ℝ) :
    (derivative hermiteH00Poly).eval τ = hermiteH00Deriv τ := by simp

/-- Evaluating `derivative hermiteH10Poly` at `τ` agrees with `hermiteH10Deriv τ`. -/
theorem eval_derivative_hermiteH10Poly (τ : ℝ) :
    (derivative hermiteH10Poly).eval τ = hermiteH10Deriv τ := by simp

/-- Evaluating `derivative hermiteH01Poly` at `τ` agrees with `hermiteH01Deriv τ`. -/
theorem eval_derivative_hermiteH01Poly (τ : ℝ) :
    (derivative hermiteH01Poly).eval τ = hermiteH01Deriv τ := by simp

/-- Evaluating `derivative hermiteH11Poly` at `τ` agrees with `hermiteH11Deriv τ`. -/
theorem eval_derivative_hermiteH11Poly (τ : ℝ) :
    (derivative hermiteH11Poly).eval τ = hermiteH11Deriv τ := by simp

/-- The four reference Hermite cubic basis polynomials
`![hermiteH00Poly, hermiteH10Poly, hermiteH01Poly, hermiteH11Poly]` are linearly independent over
`ℝ` in `ℝ[X]`. -/
theorem linearIndependent_hermiteBasisPoly :
    LinearIndependent ℝ
      (![hermiteH00Poly, hermiteH10Poly, hermiteH01Poly, hermiteH11Poly] : Fin 4 → ℝ[X]) := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  let q : ℝ[X] := C (g 0) * hermiteH00Poly + C (g 1) * hermiteH10Poly +
    C (g 2) * hermiteH01Poly + C (g 3) * hermiteH11Poly
  have hsum : q = 0 := by simpa [q, Fin.sum_univ_four, Polynomial.smul_eq_C_mul, add_assoc] using hg
  have hev0 : q.eval 0 = 0 := by rw [hsum, eval_zero]
  have hev1 : q.eval 1 = 0 := by rw [hsum, eval_zero]
  have hdev0 : (derivative q).eval 0 = 0 := by rw [hsum, derivative_zero, eval_zero]
  have hdev1 : (derivative q).eval 1 = 0 := by rw [hsum, derivative_zero, eval_zero]
  simp only [q, eval_add, eval_mul, eval_C, eval_hermiteH00Poly, eval_hermiteH10Poly,
    eval_hermiteH01Poly, eval_hermiteH11Poly, hermiteH00_zero, hermiteH10_zero, hermiteH01_zero,
    hermiteH11_zero, hermiteH00_one, hermiteH10_one, hermiteH01_one, hermiteH11_one,
    derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
    eval_derivative_hermiteH00Poly, eval_derivative_hermiteH10Poly,
    eval_derivative_hermiteH01Poly, eval_derivative_hermiteH11Poly,
    hermiteH00Deriv_zero, hermiteH10Deriv_zero, hermiteH01Deriv_zero, hermiteH11Deriv_zero,
    hermiteH00Deriv_one, hermiteH10Deriv_one, hermiteH01Deriv_one, hermiteH11Deriv_one]
    at hev0 hev1 hdev0 hdev1
  rintro ⟨_ | _ | _ | _ | i, hi⟩
  · change g 0 = 0; linarith
  · change g 1 = 0; linarith
  · change g 2 = 0; linarith
  · change g 3 = 0; linarith
  · omega

/-- Every real polynomial `p ∈ ℝ[X]` of `natDegree ≤ 3` equals its Hermite cubic basis expansion
determined by `p(0)`, `p'(0)`, `p(1)`, and `p'(1)`. -/
theorem eq_hermiteBasisPoly_of_natDegree_le_three {p : ℝ[X]} (hp : p.natDegree ≤ 3) :
    p = C (p.eval 0) * hermiteH00Poly + C ((derivative p).eval 0) * hermiteH10Poly +
      C (p.eval 1) * hermiteH01Poly + C ((derivative p).eval 1) * hermiteH11Poly := by
  have hlt : p.natDegree < 4 := Nat.lt_succ_of_le hp
  have hp_expand : p = C (p.coeff 0) + C (p.coeff 1) * X +
      C (p.coeff 2) * X ^ 2 + C (p.coeff 3) * X ^ 3 := by
    conv_lhs => rw [as_sum_range_C_mul_X_pow' p hlt]
    simp [Finset.sum_range_succ, pow_zero]
  have he0 : p.eval 0 = p.coeff 0 := by conv_lhs => rw [hp_expand]; simp
  have he1 : p.eval 1 = p.coeff 0 + p.coeff 1 + p.coeff 2 + p.coeff 3 := by
    conv_lhs => rw [hp_expand]
    simp
  have hdp : derivative p =
      C (p.coeff 1) + C (2 * p.coeff 2) * X + C (3 * p.coeff 3) * X ^ 2 := by
    conv_lhs => rw [hp_expand]
    simp only [derivative_add, derivative_C, derivative_mul, derivative_X, derivative_X_pow,
      Nat.cast_ofNat, zero_mul, zero_add, mul_one, map_mul, map_ofNat]; ring
  have hde0 : (derivative p).eval 0 = p.coeff 1 := by rw [hdp]; simp
  have hde1 : (derivative p).eval 1 = p.coeff 1 + 2 * p.coeff 2 + 3 * p.coeff 3 := by rw [hdp]; simp
  rw [he0, hde0, he1, hde1]
  conv_lhs => rw [hp_expand]
  rw [hermiteH00Poly_def, hermiteH10Poly_def, hermiteH01Poly_def, hermiteH11Poly_def]
  simp only [map_add, map_mul, map_ofNat]; ring

end BasisPolys

end NumericalAnalysis

namespace HermiteSpline

open NumericalAnalysis

/-! ### 2. Cubic Vector-Valued Polynomials in Real Normed Spaces -/

section CubicVecPoly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `f : ℝ → E` into a real normed space `E` is a cubic vector-valued polynomial if there
exist vectors `c₀, c₁, c₂, c₃ : E` such that `f t = c₀ + t • c₁ + t ^ 2 • c₂ + t ^ 3 • c₃` for all
`t : ℝ`. -/
@[expose] def IsCubicVecPoly (f : ℝ → E) : Prop :=
  ∃ c₀ c₁ c₂ c₃ : E, ∀ t : ℝ, f t = c₀ + t • c₁ + t ^ 2 • c₂ + t ^ 3 • c₃

/-- Unfolding of `IsCubicVecPoly`. -/
theorem isCubicVecPoly_def (f : ℝ → E) :
    IsCubicVecPoly f =
      (∃ c₀ c₁ c₂ c₃ : E, ∀ t : ℝ, f t = c₀ + t • c₁ + t ^ 2 • c₂ + t ^ 3 • c₃) := rfl

/-- Characterization of `IsCubicVecPoly`. -/
theorem isCubicVecPoly_iff {f : ℝ → E} :
    IsCubicVecPoly f ↔
      ∃ c₀ c₁ c₂ c₃ : E, ∀ t : ℝ, f t = c₀ + t • c₁ + t ^ 2 • c₂ + t ^ 3 • c₃ := Iff.rfl

/-- Constant maps `t ↦ v` are cubic vector-valued polynomials. -/
theorem IsCubicVecPoly.const (v : E) : IsCubicVecPoly (fun _ : ℝ ↦ v) :=
  ⟨v, 0, 0, 0, fun _ ↦ by simp⟩

/-- The zero curve `0 : ℝ → E` is a cubic vector-valued polynomial. -/
theorem IsCubicVecPoly.zero : IsCubicVecPoly (0 : ℝ → E) := ⟨0, 0, 0, 0, fun _ ↦ by simp⟩

/-- Pointwise sum of two cubic vector-valued polynomials is a cubic vector-valued polynomial. -/
theorem IsCubicVecPoly.add {f g : ℝ → E} (hf : IsCubicVecPoly f) (hg : IsCubicVecPoly g) :
    IsCubicVecPoly (fun t ↦ f t + g t) := by
  rcases hf with ⟨c₀, c₁, c₂, c₃, hf⟩; rcases hg with ⟨d₀, d₁, d₂, d₃, hg⟩
  refine ⟨c₀ + d₀, c₁ + d₁, c₂ + d₂, c₃ + d₃, fun t ↦ ?_⟩; dsimp only; rw [hf t, hg t]; module

/-- Pointwise negation of a cubic vector-valued polynomial is a cubic vector-valued polynomial. -/
theorem IsCubicVecPoly.neg {f : ℝ → E} (hf : IsCubicVecPoly f) :
    IsCubicVecPoly (fun t ↦ -f t) := by
  rcases hf with ⟨c₀, c₁, c₂, c₃, hf⟩
  refine ⟨-c₀, -c₁, -c₂, -c₃, fun t ↦ ?_⟩; dsimp only; rw [hf t]; module

/-- Pointwise difference of two cubic vector-valued polynomials is a cubic vector-valued
polynomial. -/
theorem IsCubicVecPoly.sub {f g : ℝ → E} (hf : IsCubicVecPoly f) (hg : IsCubicVecPoly g) :
    IsCubicVecPoly (fun t ↦ f t - g t) := by
  rcases hf with ⟨c₀, c₁, c₂, c₃, hf⟩; rcases hg with ⟨d₀, d₁, d₂, d₃, hg⟩
  refine ⟨c₀ - d₀, c₁ - d₁, c₂ - d₂, c₃ - d₃, fun t ↦ ?_⟩; dsimp only; rw [hf t, hg t]; module

/-- Real scalar multiple of a cubic vector-valued polynomial is a cubic vector-valued
polynomial. -/
theorem IsCubicVecPoly.smul {f : ℝ → E} (c : ℝ) (hf : IsCubicVecPoly f) :
    IsCubicVecPoly (fun t ↦ c • f t) := by
  rcases hf with ⟨c₀, c₁, c₂, c₃, hf⟩
  refine ⟨c • c₀, c • c₁, c • c₂, c • c₃, fun t ↦ ?_⟩; dsimp only; rw [hf t]; module

/-- Every cubic vector-valued polynomial is globally `C^∞` (`ContDiff ℝ ⊤`). -/
theorem IsCubicVecPoly.contDiff {f : ℝ → E} (hf : IsCubicVecPoly f) : ContDiff ℝ ⊤ f := by
  rcases hf with ⟨c₀, c₁, c₂, c₃, hf⟩
  rw [show f = fun t : ℝ ↦ c₀ + t • c₁ + t ^ 2 • c₂ + t ^ 3 • c₃ from funext hf]; fun_prop

/-- Every cubic vector-valued polynomial is globally differentiable on `ℝ`. -/
theorem IsCubicVecPoly.differentiable {f : ℝ → E} (hf : IsCubicVecPoly f) :
    Differentiable ℝ f := hf.contDiff.differentiable (by simp)

/-- Basepoint shift re-centering equivalence: `f : ℝ → E` is a cubic vector-valued polynomial if
and only if it can be expanded in powers of `t - a` around `a : ℝ`. -/
theorem isCubicVecPoly_iff_sub {f : ℝ → E} (a : ℝ) :
    IsCubicVecPoly f ↔ ∃ d₀ d₁ d₂ d₃ : E,
      ∀ t : ℝ, f t = d₀ + (t - a) • d₁ + (t - a) ^ 2 • d₂ + (t - a) ^ 3 • d₃ := by
  constructor
  · rintro ⟨c₀, c₁, c₂, c₃, hf⟩
    refine ⟨c₀ + a • c₁ + a ^ 2 • c₂ + a ^ 3 • c₃, c₁ + (2 * a) • c₂ + (3 * a ^ 2) • c₃,
      c₂ + (3 * a) • c₃, c₃, fun t ↦ ?_⟩; rw [hf t]; module
  · rintro ⟨d₀, d₁, d₂, d₃, hf⟩
    refine ⟨d₀ - a • d₁ + a ^ 2 • d₂ - a ^ 3 • d₃, d₁ - (2 * a) • d₂ + (3 * a ^ 2) • d₃,
      d₂ - (3 * a) • d₃, d₃, fun t ↦ ?_⟩; rw [hf t]; module

private lemma hasDerivAt_shifted_cubic (a : ℝ) (d₀ d₁ d₂ d₃ : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ d₀ + (s - a) • d₁ + (s - a) ^ 2 • d₂ + (s - a) ^ 3 • d₃)
      (d₁ + (2 * (t - a)) • d₂ + (3 * (t - a) ^ 2) • d₃) t := by
  have hsub : HasDerivAt (fun s : ℝ ↦ s - a) 1 t := (hasDerivAt_id' t).sub_const a
  have h0 : HasDerivAt (fun _ : ℝ ↦ d₀) 0 t := hasDerivAt_const t d₀
  have h1 : HasDerivAt (fun s : ℝ ↦ (s - a) • d₁) d₁ t :=
    (hsub.smul_const d₁).congr_deriv (one_smul ℝ d₁)
  have h2 : HasDerivAt (fun s : ℝ ↦ (s - a) ^ 2 • d₂) ((2 * (t - a)) • d₂) t :=
    ((hsub.pow 2).congr_deriv (by ring)).smul_const d₂
  have h3 : HasDerivAt (fun s : ℝ ↦ (s - a) ^ 3 • d₃) ((3 * (t - a) ^ 2) • d₃) t :=
    ((hsub.pow 3).congr_deriv (by ring)).smul_const d₃
  exact (((h0.add h1).add h2).add h3).congr_deriv (by simp [add_assoc])

/-- Homogeneous two-point Hermite vanishing: a cubic vector-valued polynomial `f : ℝ → E` whose
values and first derivatives vanish at two distinct points `a < b` vanishes identically on `ℝ`. -/
theorem IsCubicVecPoly.eq_zero_of_endpoints {f : ℝ → E} (hf : IsCubicVecPoly f) {a b : ℝ}
    (hab : a < b) (hfa : f a = 0) (hdfa : deriv f a = 0) (hfb : f b = 0)
    (hdfb : deriv f b = 0) (t : ℝ) : f t = 0 := by
  obtain ⟨d₀, d₁, d₂, d₃, hdf⟩ := (isCubicVecPoly_iff_sub a).mp hf
  have hfeq : f = fun s : ℝ ↦ d₀ + (s - a) • d₁ + (s - a) ^ 2 • d₂ + (s - a) ^ 3 • d₃ :=
    funext hdf
  have hderiv : ∀ s : ℝ, deriv f s = d₁ + (2 * (s - a)) • d₂ + (3 * (s - a) ^ 2) • d₃ := by
    intro s; rw [hfeq]; exact (hasDerivAt_shifted_cubic a d₀ d₁ d₂ d₃ s).deriv
  have hd₀ : d₀ = 0 := by have := hdf a; rw [hfa] at this; simpa using this.symm
  have hd₁ : d₁ = 0 := by have := hderiv a; rw [hdfa] at this; simpa using this.symm
  let h : ℝ := b - a
  have hh_ne : h ≠ 0 := sub_ne_zero.mpr hab.ne'
  have eq1 : h ^ 2 • d₂ + h ^ 3 • d₃ = 0 := by
    have := hdf b; rw [hfb, hd₀, hd₁] at this; simpa [h] using this.symm
  have eq2 : (2 * h) • d₂ + (3 * h ^ 2) • d₃ = 0 := by
    have := hderiv b; rw [hdfb, hd₁] at this; simpa [h] using this.symm
  have hd₂_scaled : h ^ 2 • d₂ = 0 := by
    calc h ^ 2 • d₂
        = (3 : ℝ) • (h ^ 2 • d₂ + h ^ 3 • d₃) - h • ((2 * h) • d₂ + (3 * h ^ 2) • d₃) := by
          module
      _ = (3 : ℝ) • (0 : E) - h • (0 : E) := by rw [eq1, eq2]
      _ = 0 := by simp
  have hd₂ : d₂ = 0 := (smul_eq_zero.mp hd₂_scaled).resolve_left (pow_ne_zero 2 hh_ne)
  have hd₃_scaled : h ^ 3 • d₃ = 0 := by simpa [hd₂] using eq1
  have hd₃ : d₃ = 0 := (smul_eq_zero.mp hd₃_scaled).resolve_left (pow_ne_zero 3 hh_ne)
  rw [hdf t, hd₀, hd₁, hd₂, hd₃]; simp

end CubicVecPoly

/-! ### 3. Two-Point Hermite Cubic Interpolant on `[a, b]` -/

section HermiteCubicPiece

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two-point Hermite cubic interpolant on `[a, b]` in a real normed vector space `E` associated
with left endpoint data `(xa, dxa)` and right endpoint data `(xb, dxb)`, built directly from the
canonical basis `NumericalAnalysis.hermiteH00`..`NumericalAnalysis.hermiteH11`. -/
@[expose] def hermiteCubicPiece (a b : ℝ) (xa dxa xb dxb : E) (t : ℝ) : E :=
  let h := b - a; let τ := (t - a) / h
  hermiteH00 τ • xa + (h * hermiteH10 τ) • dxa + hermiteH01 τ • xb + (h * hermiteH11 τ) • dxb

/-- Definitional bridge equating `hermiteCubicPiece a b` with
`NumericalAnalysis.cubicHermite a (b - a)`. -/
theorem hermiteCubicPiece_eq_cubicHermite (a b : ℝ) (xa dxa xb dxb : E) :
    hermiteCubicPiece a b xa dxa xb dxb = cubicHermite a (b - a) xa dxa xb dxb := rfl

/-- Analytic first-derivative profile of `hermiteCubicPiece` on `[a, b]`. -/
@[expose] def hermiteCubicPieceDeriv (a b : ℝ) (xa dxa xb dxb : E) (t : ℝ) : E :=
  let h := b - a; let τ := (t - a) / h
  (hermiteH00Deriv τ / h) • xa + hermiteH10Deriv τ • dxa +
    (hermiteH01Deriv τ / h) • xb + hermiteH11Deriv τ • dxb

/-- Pointwise unfolding of `hermiteCubicPiece`. -/
theorem hermiteCubicPiece_def (a b : ℝ) (xa dxa xb dxb : E) (t : ℝ) :
    hermiteCubicPiece a b xa dxa xb dxb t =
      let h := b - a; let τ := (t - a) / h
      hermiteH00 τ • xa + (h * hermiteH10 τ) • dxa +
        hermiteH01 τ • xb + (h * hermiteH11 τ) • dxb := rfl

/-- Pointwise unfolding of `hermiteCubicPieceDeriv`. -/
theorem hermiteCubicPieceDeriv_def (a b : ℝ) (xa dxa xb dxb : E) (t : ℝ) :
    hermiteCubicPieceDeriv a b xa dxa xb dxb t =
      let h := b - a; let τ := (t - a) / h
      (hermiteH00Deriv τ / h) • xa + hermiteH10Deriv τ • dxa +
        (hermiteH01Deriv τ / h) • xb + hermiteH11Deriv τ • dxb := rfl

/-- Evaluating `hermiteCubicPiece` at the left endpoint `a` recovers `xa`. -/
@[simp, grind =] theorem hermiteCubicPiece_left (a b : ℝ) (xa dxa xb dxb : E) :
    hermiteCubicPiece a b xa dxa xb dxb a = xa := cubicHermite_left a (b - a) xa dxa xb dxb

/-- Evaluating `hermiteCubicPiece` at the right endpoint `b` (`a < b`) recovers `xb`. -/
theorem hermiteCubicPiece_right {a b : ℝ} (hab : a < b) (xa dxa xb dxb : E) :
    hermiteCubicPiece a b xa dxa xb dxb b = xb := by
  simpa only [hermiteCubicPiece_eq_cubicHermite, add_sub_cancel] using
    cubicHermite_right (t₀ := a) (sub_ne_zero.mpr hab.ne') xa dxa xb dxb

/-- Evaluating `hermiteCubicPieceDeriv` at the left endpoint `a` recovers `dxa`. -/
@[simp, grind =] theorem hermiteCubicPieceDeriv_left (a b : ℝ) (xa dxa xb dxb : E) :
    hermiteCubicPieceDeriv a b xa dxa xb dxb a = dxa := by simp [hermiteCubicPieceDeriv_def]

/-- Evaluating `hermiteCubicPieceDeriv` at the right endpoint `b` (`a < b`) recovers `dxb`. -/
theorem hermiteCubicPieceDeriv_right {a b : ℝ} (hab : a < b) (xa dxa xb dxb : E) :
    hermiteCubicPieceDeriv a b xa dxa xb dxb b = dxb := by
  rw [hermiteCubicPieceDeriv_def]
  simp only [div_self (sub_ne_zero.mpr hab.ne'), hermiteH00Deriv_one, hermiteH10Deriv_one,
    hermiteH01Deriv_one, hermiteH11Deriv_one, zero_div, zero_smul, one_smul, zero_add]

/-- Exact `HasDerivAt` formula for `hermiteCubicPiece` on a nondegenerate interval `a < b`. -/
theorem hasDerivAt_hermiteCubicPiece {a b : ℝ} (hab : a < b) (xa dxa xb dxb : E) (t : ℝ) :
    HasDerivAt (hermiteCubicPiece a b xa dxa xb dxb)
      (hermiteCubicPieceDeriv a b xa dxa xb dxb t) t :=
  hasDerivAt_cubicHermite (t₀ := a) (sub_ne_zero.mpr hab.ne') xa dxa xb dxb t

/-- Pointwise global derivative formula for `hermiteCubicPiece` when `a < b`. -/
theorem deriv_hermiteCubicPiece {a b : ℝ} (hab : a < b) (xa dxa xb dxb : E) (t : ℝ) :
    deriv (hermiteCubicPiece a b xa dxa xb dxb) t =
      hermiteCubicPieceDeriv a b xa dxa xb dxb t :=
  (hasDerivAt_hermiteCubicPiece hab xa dxa xb dxb t).deriv

/-- Left-endpoint derivative interpolation `deriv (hermiteCubicPiece ...) a = dxa` when `a < b`. -/
theorem deriv_hermiteCubicPiece_left {a b : ℝ} (hab : a < b) (xa dxa xb dxb : E) :
    deriv (hermiteCubicPiece a b xa dxa xb dxb) a = dxa := by
  rw [deriv_hermiteCubicPiece hab, hermiteCubicPieceDeriv_left]

/-- Right-endpoint derivative interpolation `deriv (hermiteCubicPiece ...) b = dxb` when `a < b`. -/
theorem deriv_hermiteCubicPiece_right {a b : ℝ} (hab : a < b) (xa dxa xb dxb : E) :
    deriv (hermiteCubicPiece a b xa dxa xb dxb) b = dxb := by
  rw [deriv_hermiteCubicPiece hab, hermiteCubicPieceDeriv_right hab]

/-- Relative derivative `derivWithin` on `Set.Icc a b` (`a < b`) agrees with
`hermiteCubicPieceDeriv` at every `t ∈ Set.Icc a b`. -/
theorem derivWithin_hermiteCubicPiece_Icc {a b : ℝ} (hab : a < b) (xa dxa xb dxb : E) {t : ℝ}
    (ht : t ∈ Set.Icc a b) :
    derivWithin (hermiteCubicPiece a b xa dxa xb dxb) (Set.Icc a b) t =
      hermiteCubicPieceDeriv a b xa dxa xb dxb t :=
  (hasDerivAt_hermiteCubicPiece hab xa dxa xb dxb t).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hab t ht)

/-- Left-endpoint relative derivative on `Set.Icc a b` (`a < b`) equals `dxa`. -/
theorem derivWithin_hermiteCubicPiece_Icc_left {a b : ℝ} (hab : a < b) (xa dxa xb dxb : E) :
    derivWithin (hermiteCubicPiece a b xa dxa xb dxb) (Set.Icc a b) a = dxa := by
  rw [derivWithin_hermiteCubicPiece_Icc hab xa dxa xb dxb (Set.left_mem_Icc.mpr hab.le),
    hermiteCubicPieceDeriv_left]

/-- Right-endpoint relative derivative on `Set.Icc a b` (`a < b`) equals `dxb`. -/
theorem derivWithin_hermiteCubicPiece_Icc_right {a b : ℝ} (hab : a < b) (xa dxa xb dxb : E) :
    derivWithin (hermiteCubicPiece a b xa dxa xb dxb) (Set.Icc a b) b = dxb := by
  rw [derivWithin_hermiteCubicPiece_Icc hab xa dxa xb dxb (Set.right_mem_Icc.mpr hab.le),
    hermiteCubicPieceDeriv_right hab]

/-- Smoothness (`ContDiff ℝ n`) of `hermiteCubicPiece` of arbitrary order `n`. -/
@[fun_prop] theorem contDiff_hermiteCubicPiece {n : WithTop ℕ∞} (a b : ℝ) (xa dxa xb dxb : E) :
    ContDiff ℝ n (hermiteCubicPiece a b xa dxa xb dxb) :=
  contDiff_cubicHermite a (b - a) xa dxa xb dxb n

/-- Smoothness (`ContDiff ℝ n`) of `hermiteCubicPieceDeriv` of arbitrary order `n`. -/
@[fun_prop] theorem contDiff_hermiteCubicPieceDeriv {n : WithTop ℕ∞} (a b : ℝ)
    (xa dxa xb dxb : E) : ContDiff ℝ n (hermiteCubicPieceDeriv a b xa dxa xb dxb) := by
  have haff : ContDiff ℝ n (fun t : ℝ ↦ (t - a) / (b - a)) := by fun_prop
  unfold hermiteCubicPieceDeriv
  exact ((((((contDiff_hermiteH00Deriv n).comp haff).div_const _).smul contDiff_const).add
    (((contDiff_hermiteH10Deriv n).comp haff).smul contDiff_const)).add
    ((((contDiff_hermiteH01Deriv n).comp haff).div_const _).smul contDiff_const)).add
    (((contDiff_hermiteH11Deriv n).comp haff).smul contDiff_const)

/-- Every `hermiteCubicPiece` is a cubic vector-valued polynomial in `E`. -/
theorem isCubicVecPoly_hermiteCubicPiece (a b : ℝ) (xa dxa xb dxb : E) :
    IsCubicVecPoly (hermiteCubicPiece a b xa dxa xb dxb) := by
  rw [isCubicVecPoly_iff_sub a]; let h := b - a
  refine ⟨xa, (h * h⁻¹) • dxa,
    ((-3 : ℝ) * (h⁻¹) ^ 2) • xa + ((-2 : ℝ) * h * (h⁻¹) ^ 2) • dxa +
      ((3 : ℝ) * (h⁻¹) ^ 2) • xb + (-h * (h⁻¹) ^ 2) • dxb,
    ((2 : ℝ) * (h⁻¹) ^ 3) • xa + (h * (h⁻¹) ^ 3) • dxa +
      ((-2 : ℝ) * (h⁻¹) ^ 3) • xb + (h * (h⁻¹) ^ 3) • dxb, fun t ↦ ?_⟩
  simp only [hermiteCubicPiece_def, hermiteH00_apply, hermiteH10_apply, hermiteH01_apply,
    hermiteH11_apply, h, div_eq_mul_inv]; module

/-- Zero endpoint data maps to the identically zero function under `hermiteCubicPiece`. -/
@[grind =] theorem hermiteCubicPiece_zero (a b : ℝ) (t : ℝ) :
    hermiteCubicPiece a b (0 : E) 0 0 0 t = 0 := by simp [hermiteCubicPiece_def]

/-- Zero endpoint data maps to the identically zero function under `hermiteCubicPieceDeriv`. -/
@[simp, grind =] theorem hermiteCubicPieceDeriv_zero (a b : ℝ) (t : ℝ) :
    hermiteCubicPieceDeriv a b (0 : E) 0 0 0 t = 0 := by simp [hermiteCubicPieceDeriv_def]

/-- Additivity of `hermiteCubicPiece` in the endpoint data `(xa, dxa, xb, dxb)`. -/
theorem hermiteCubicPiece_add (a b : ℝ) (xa₁ dxa₁ xb₁ dxb₁ xa₂ dxa₂ xb₂ dxb₂ : E) (t : ℝ) :
    hermiteCubicPiece a b (xa₁ + xa₂) (dxa₁ + dxa₂) (xb₁ + xb₂) (dxb₁ + dxb₂) t =
      hermiteCubicPiece a b xa₁ dxa₁ xb₁ dxb₁ t +
        hermiteCubicPiece a b xa₂ dxa₂ xb₂ dxb₂ t := by simp only [hermiteCubicPiece_def]; module

/-- Additivity of `hermiteCubicPieceDeriv` in the endpoint data `(xa, dxa, xb, dxb)`. -/
theorem hermiteCubicPieceDeriv_add (a b : ℝ) (xa₁ dxa₁ xb₁ dxb₁ xa₂ dxa₂ xb₂ dxb₂ : E) (t : ℝ) :
    hermiteCubicPieceDeriv a b (xa₁ + xa₂) (dxa₁ + dxa₂) (xb₁ + xb₂) (dxb₁ + dxb₂) t =
      hermiteCubicPieceDeriv a b xa₁ dxa₁ xb₁ dxb₁ t +
        hermiteCubicPieceDeriv a b xa₂ dxa₂ xb₂ dxb₂ t := by
  simp only [hermiteCubicPieceDeriv_def]; module

/-- Negation preservation of `hermiteCubicPiece` in the endpoint data. -/
theorem hermiteCubicPiece_neg (a b : ℝ) (xa dxa xb dxb : E) (t : ℝ) :
    hermiteCubicPiece a b (-xa) (-dxa) (-xb) (-dxb) t =
      -hermiteCubicPiece a b xa dxa xb dxb t := by simp only [hermiteCubicPiece_def]; module

/-- Subtraction preservation of `hermiteCubicPiece` in the endpoint data. -/
theorem hermiteCubicPiece_sub (a b : ℝ) (xa₁ dxa₁ xb₁ dxb₁ xa₂ dxa₂ xb₂ dxb₂ : E) (t : ℝ) :
    hermiteCubicPiece a b (xa₁ - xa₂) (dxa₁ - dxa₂) (xb₁ - xb₂) (dxb₁ - dxb₂) t =
      hermiteCubicPiece a b xa₁ dxa₁ xb₁ dxb₁ t -
        hermiteCubicPiece a b xa₂ dxa₂ xb₂ dxb₂ t := by simp only [hermiteCubicPiece_def]; module

/-- Subtraction preservation of `hermiteCubicPieceDeriv` in the endpoint data. -/
theorem hermiteCubicPieceDeriv_sub (a b : ℝ) (xa₁ dxa₁ xb₁ dxb₁ xa₂ dxa₂ xb₂ dxb₂ : E) (t : ℝ) :
    hermiteCubicPieceDeriv a b (xa₁ - xa₂) (dxa₁ - dxa₂) (xb₁ - xb₂) (dxb₁ - dxb₂) t =
      hermiteCubicPieceDeriv a b xa₁ dxa₁ xb₁ dxb₁ t -
        hermiteCubicPieceDeriv a b xa₂ dxa₂ xb₂ dxb₂ t := by
  simp only [hermiteCubicPieceDeriv_def]; module

/-- Real scalar homogeneity of `hermiteCubicPiece` in the endpoint data. -/
theorem hermiteCubicPiece_smul (a b : ℝ) (c : ℝ) (xa dxa xb dxb : E) (t : ℝ) :
    hermiteCubicPiece a b (c • xa) (c • dxa) (c • xb) (c • dxb) t =
      c • hermiteCubicPiece a b xa dxa xb dxb t := by simp only [hermiteCubicPiece_def]; module

/-- Real scalar homogeneity of `hermiteCubicPieceDeriv` in the endpoint data. -/
theorem hermiteCubicPieceDeriv_smul (a b : ℝ) (c : ℝ) (xa dxa xb dxb : E) (t : ℝ) :
    hermiteCubicPieceDeriv a b (c • xa) (c • dxa) (c • xb) (c • dxb) t =
      c • hermiteCubicPieceDeriv a b xa dxa xb dxb t := by
  simp only [hermiteCubicPieceDeriv_def]; module

/-- Constant reproduction: `hermiteCubicPiece a b v 0 v 0` evaluates identically to `v`. -/
@[simp, grind =] theorem hermiteCubicPiece_const (a b : ℝ) (v : E) (t : ℝ) :
    hermiteCubicPiece a b v 0 v 0 t = v := cubicHermite_const a (b - a) v t

/-- Affine reproduction: on a nondegenerate interval `a < b`, the Hermite cubic interpolant
matching `t ↦ v + (t - a) • w` at `a` and `b` reproduces `v + (t - a) • w` identically. -/
theorem hermiteCubicPiece_affine {a b : ℝ} (hab : a < b) (v w : E) (t : ℝ) :
    hermiteCubicPiece a b v w (v + (b - a) • w) w t = v + (t - a) • w := by
  let h := b - a; have hh : h ≠ 0 := sub_ne_zero.mpr hab.ne'; let τ := (t - a) / h
  have hlin :
      hermiteH00 τ • v + (h * hermiteH10 τ) • w +
          hermiteH01 τ • (v + h • w) + (h * hermiteH11 τ) • w =
        (hermiteH00 τ + hermiteH01 τ) • v +
          (h * (hermiteH01 τ + hermiteH10 τ + hermiteH11 τ)) • w := by module
  change hermiteH00 τ • v + (h * hermiteH10 τ) • w +
      hermiteH01 τ • (v + h • w) + (h * hermiteH11 τ) • w = v + (t - a) • w
  rw [hlin, hermiteH00_add_hermiteH01, hermiteH01_add_hermiteH10_add_hermiteH11, one_smul,
    mul_div_cancel₀ (t - a) hh]

/-- **Two-point Hermite cubic uniqueness (global form)**: every cubic vector-valued polynomial
`p : ℝ → E` coincides globally on `ℝ` with its two-point Hermite cubic interpolant on any
nondegenerate interval `a < b`. -/
theorem eq_hermiteCubicPiece_of_isCubicVecPoly {a b : ℝ} (hab : a < b) {p : ℝ → E}
    (hp : IsCubicVecPoly p) (t : ℝ) :
    p t = hermiteCubicPiece a b (p a) (deriv p a) (p b) (deriv p b) t := by
  let q : ℝ → E := hermiteCubicPiece a b (p a) (deriv p a) (p b) (deriv p b)
  have hq : IsCubicVecPoly q :=
    isCubicVecPoly_hermiteCubicPiece a b (p a) (deriv p a) (p b) (deriv p b)
  have hp_diff : Differentiable ℝ p := hp.differentiable
  have hq_diff : Differentiable ℝ q := hq.differentiable
  have hfa : p a - q a = 0 := by simp [q]
  have hfb : p b - q b = 0 := by simp [q, hermiteCubicPiece_right hab]
  have hdfa : deriv (fun s ↦ p s - q s) a = 0 := by
    change deriv (p - q) a = 0
    rw [((hp_diff a).hasDerivAt.sub (hq_diff a).hasDerivAt).deriv]
    simp [q, deriv_hermiteCubicPiece_left hab]
  have hdfb : deriv (fun s ↦ p s - q s) b = 0 := by
    change deriv (p - q) b = 0
    rw [((hp_diff b).hasDerivAt.sub (hq_diff b).hasDerivAt).deriv]
    simp [q, deriv_hermiteCubicPiece_right hab]
  exact sub_eq_zero.mp ((hp.sub hq).eq_zero_of_endpoints hab hfa hdfa hfb hdfb t)

/-- **Two-point Hermite cubic uniqueness on `[a, b]`**: if `f : ℝ → E` agrees on `Set.Icc a b`
(`a < b`) with some cubic vector-valued polynomial `p` and satisfies the endpoint value and
`derivWithin` conditions `(xa, dxa, xb, dxb)` on `Set.Icc a b`, then `f` agrees on `Set.Icc a b`
with `hermiteCubicPiece a b xa dxa xb dxb`. -/
theorem eqOn_hermiteCubicPiece_of_isCubicVecPoly {a b : ℝ} (hab : a < b) {f p : ℝ → E}
    {xa dxa xb dxb : E} (hp : IsCubicVecPoly p) (hfp : Set.EqOn f p (Set.Icc a b))
    (hxa : f a = xa) (hdxa : derivWithin f (Set.Icc a b) a = dxa)
    (hxb : f b = xb) (hdxb : derivWithin f (Set.Icc a b) b = dxb) :
    Set.EqOn f (hermiteCubicPiece a b xa dxa xb dxb) (Set.Icc a b) := by
  have ha_mem : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab.le
  have hb_mem : b ∈ Set.Icc a b := Set.right_mem_Icc.mpr hab.le
  have hpa : p a = xa := (hfp ha_mem).symm.trans hxa
  have hpb : p b = xb := (hfp hb_mem).symm.trans hxb
  have hp_diff : Differentiable ℝ p := hp.differentiable
  have hdpa : deriv p a = dxa := by
    rw [← (hp_diff a).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab a ha_mem),
      ← derivWithin_congr hfp (hfp ha_mem), hdxa]
  have hdpb : deriv p b = dxb := by
    rw [← (hp_diff b).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab b hb_mem),
      ← derivWithin_congr hfp (hfp hb_mem), hdxb]
  intro t ht
  rw [hfp ht, eq_hermiteCubicPiece_of_isCubicVecPoly hab hp t, hpa, hdpa, hpb, hdpb]

end HermiteCubicPiece

/-! ### 4. Concrete Cubic Reproduction and Quartic Non-Reproduction Examples on `ℝ` -/

/-- The scalar cubic monomial `t ↦ t ^ 3` is a cubic vector-valued polynomial. -/
theorem isCubicVecPoly_pow_three : IsCubicVecPoly (fun t : ℝ ↦ t ^ 3) :=
  ⟨0, 0, 0, 1, fun t ↦ by simp⟩

/-- Exact Hermite cubic reproduction of `t ↦ t ^ 3` on `[0, 1]`. -/
theorem hermiteCubicPiece_pow_three (t : ℝ) :
    hermiteCubicPiece 0 1 (0 : ℝ) 0 1 3 t = t ^ 3 := by
  simp only [hermiteCubicPiece_def, hermiteH00_apply, hermiteH10_apply, hermiteH01_apply,
    hermiteH11_apply, smul_eq_mul]; ring

/-- On `[0, 1]`, the two-point Hermite cubic interpolant of the quartic monomial `t ↦ t ^ 4`
evaluates to `0` at the midpoint `t = 1 / 2`, strictly differing from `(1 / 2) ^ 4 = 1 / 16`. -/
theorem hermiteCubicPiece_pow_four_half_ne :
    hermiteCubicPiece 0 1 ((0 : ℝ) ^ 4) (deriv (fun t : ℝ ↦ t ^ 4) 0)
      ((1 : ℝ) ^ 4) (deriv (fun t : ℝ ↦ t ^ 4) 1) (1 / 2) ≠ (1 / 2 : ℝ) ^ 4 := by
  have hd0 : deriv (fun t : ℝ ↦ t ^ 4) 0 = 0 :=
    ((hasDerivAt_pow 4 (0 : ℝ)).congr_deriv (by norm_num)).deriv
  have hd1 : deriv (fun t : ℝ ↦ t ^ 4) 1 = 4 :=
    ((hasDerivAt_pow 4 (1 : ℝ)).congr_deriv (by norm_num)).deriv
  rw [hd0, hd1]
  norm_num [hermiteCubicPiece_def]

/-- The scalar quartic monomial `t ↦ t ^ 4` is not a cubic vector-valued polynomial
(`¬ IsCubicVecPoly (fun t : ℝ ↦ t ^ 4)`). -/
theorem not_isCubicVecPoly_pow_four : ¬ IsCubicVecPoly (fun t : ℝ ↦ t ^ 4) := by
  intro hq
  exact hermiteCubicPiece_pow_four_half_ne
    (eq_hermiteCubicPiece_of_isCubicVecPoly zero_lt_one hq (1 / 2)).symm

end HermiteSpline

end
