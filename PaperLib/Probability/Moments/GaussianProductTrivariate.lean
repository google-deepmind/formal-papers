module

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

/-!
# Strong Three-Dimensional Gaussian Product Inequality

This module establishes the strong three-dimensional Gaussian product inequality (GPI) for
arbitrary centered trivariate Gaussian distributions and centered `EuclideanSpace ℝ (Fin 3)`
Gaussian random vectors, unconditionally under standard Lean axioms. For any positive
semidefinite covariance matrix `S : Matrix (Fin 3) (Fin 3) ℝ` and any `m₁ m₂ m₃ : ℕ`,
```
  (∫ x, (x 0) ^ (2 * m₁) ∂μ) * (∫ x, (x 1) ^ (2 * m₂) ∂μ) * (∫ x, (x 2) ^ (2 * m₃) ∂μ)
    ≤ ∫ x, (x 0) ^ (2 * m₁) * (x 1) ^ (2 * m₂) * (x 2) ^ (2 * m₃) ∂μ,
```
where `μ = multivariateGaussian 0 S`, together with the corresponding two-dimensional inequality
on `Fin 2`.

## Proof strategy

1. Establish supermultiplicativity of odd double factorials
   `(2 * m₁ - 1)‼ * (2 * m₂ - 1)‼ ≤ (2 * (m₁ + m₂) - 1)‼` and polynomial Stein identities for
   the standard bivariate Gaussian measure `γ₂ = (gaussianReal 0 1).prod (gaussianReal 0 1)`.
2. Prove the two-dimensional unit-variance product inequality via rotational invariance of `γ₂`
   and termwise comparison using double-factorial supermultiplicativity.
3. Prove the three-factor planar unit-variance inequality for
   `X_j(u, v) = cos θ_j * u + sin θ_j * v` by strong induction on `m₁ + m₂ + m₃`, analyzing a
   global minimizer `(θ₁*, θ₂*, θ₃*)` on `[0, 2π]³` via first-order stationarity, two-dimensional
   Stein integration by parts, and the trigonometric syzygy
   `sin (θ₃ - θ₂) * X₁ - sin (θ₃ - θ₁) * X₂ + sin (θ₂ - θ₁) * X₃ = 0`.
4. Scale homogeneously to arbitrary planar linear forms, factor any `3 × 3` positive semidefinite
   matrix `S` via lower-triangular Cholesky decomposition `S = L * Lᵀ`, integrate out the third
   independent Gaussian coordinate, and lift to general centered `HasGaussianLaw` vectors via
   `TauCeti.covMatrix`.

## Main declarations

- `ProbabilityTheory.doubleFactorial_two_mul_sub_one_mul_le`: supermultiplicativity of odd
  double factorials.
- `ProbabilityTheory.integral_pow_two_mul_two_ge_prod_multivariateGaussian`: strong 2D Gaussian
  product inequality for centered bivariate Gaussian measures.
- `ProbabilityTheory.HasGaussianLaw.integral_pow_two_mul_two_ge_prod`: strong 2D Gaussian
  product inequality for centered Gaussian random vectors.
- `ProbabilityTheory.integral_pow_two_mul_three_ge_prod_multivariateGaussian`: strong 3D Gaussian
  product inequality for centered trivariate Gaussian measures.
- `ProbabilityTheory.HasGaussianLaw.integral_pow_two_mul_three_ge_prod`: strong 3D Gaussian
  product inequality for centered Gaussian random vectors.
-/

@[expose] public section

open Finset MeasureTheory Matrix WithLp
open scoped BigOperators Nat NNReal Real RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Double-Factorial Supermultiplicativity -/

private theorem doubleFactorial_two_mul_add_one_eq (k : ℕ) :
    (2 * k + 1)‼ = (2 * k + 1) * (2 * k - 1)‼ := by
  cases k with
  | zero => decide
  | succ n =>
    have h1 : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
    have h2 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    rw [h1, h2, Nat.doubleFactorial_add_two]

/-- Supermultiplicativity of odd double factorials:
`(2 * m₁ - 1)‼ * (2 * m₂ - 1)‼ ≤ (2 * (m₁ + m₂) - 1)‼` for all natural numbers `m₁, m₂`. -/
theorem doubleFactorial_two_mul_sub_one_mul_le (m₁ m₂ : ℕ) :
    (2 * m₁ - 1)‼ * (2 * m₂ - 1)‼ ≤ (2 * (m₁ + m₂) - 1)‼ := by
  induction m₁ with
  | zero => simp
  | succ k ih =>
    have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have h2 : 2 * (k + 1 + m₂) - 1 = 2 * (k + m₂) + 1 := by omega
    rw [h1, h2, doubleFactorial_two_mul_add_one_eq k,
      doubleFactorial_two_mul_add_one_eq (k + m₂), mul_assoc]
    exact Nat.mul_le_mul (by omega) ih

/-! ### 2. Standard Gaussian Moments and Polynomial Stein Identities -/

private noncomputable abbrev stdGauss1 : Measure ℝ := gaussianReal 0 1

private noncomputable abbrev stdGauss2 : Measure (ℝ × ℝ) := stdGauss1.prod stdGauss1

private noncomputable abbrev stdGauss3 : Measure ((ℝ × ℝ) × ℝ) := stdGauss2.prod stdGauss1

private theorem integral_pow_two_mul_stdGauss1 (n : ℕ) :
    ∫ x, x ^ (2 * n) ∂stdGauss1 = ((2 * n - 1 : ℕ)‼ : ℝ) := by
  simpa [stdGauss1] using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 n

private theorem integral_pow_two_mul_add_one_stdGauss1 (n : ℕ) :
    ∫ x, x ^ (2 * n + 1) ∂stdGauss1 = 0 := by
  have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 n
  simpa [stdGauss1, centralMoment, integral_id_gaussianReal] using h

private theorem integrable_pow_stdGauss1 (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) stdGauss1 := by
  cases k with
  | zero => simp
  | succ n =>
    have hmem : MemLp id ((n + 1 : ℕ) : ℝ≥0) stdGauss1 :=
      memLp_id_gaussianReal ((n + 1 : ℕ) : ℝ≥0)
    have hnorm := hmem.integrable_norm_pow (Nat.succ_ne_zero n)
    refine hnorm.mono' (aestronglyMeasurable_id.pow _) (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [Real.norm_eq_abs]

private theorem integrable_abs_pow_stdGauss1 (k : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ k) stdGauss1 := by
  simpa [Real.norm_eq_abs, abs_pow] using (integrable_pow_stdGauss1 k).norm

private theorem integrable_eval_poly_stdGauss1 (P : Polynomial ℝ) :
    Integrable (fun x : ℝ ↦ P.eval x) stdGauss1 := by
  refine Polynomial.induction_on' P ?_ ?_
  · intro p q hp hq
    have hEq : (fun x : ℝ ↦ (p + q).eval x) = (fun x ↦ p.eval x) + (fun x ↦ q.eval x) := by
      ext x; simp
    rw [hEq]
    exact hp.add hq
  · intro n a
    simpa [Polynomial.eval_monomial] using (integrable_pow_stdGauss1 n).const_mul a

private theorem integral_mul_pow_stdGauss1 (k : ℕ) :
    ∫ x, x * x ^ k ∂stdGauss1 = (k : ℝ) * ∫ x, x ^ (k - 1) ∂stdGauss1 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · cases m with
    | zero => simp [stdGauss1, integral_id_gaussianReal]
    | succ r =>
      have h1 : ∀ x : ℝ, x * x ^ (r + 1 + (r + 1)) = x ^ (2 * (r + 1) + 1) := fun x ↦ by ring
      have h2 : r + 1 + (r + 1) - 1 = 2 * r + 1 := by omega
      simp_rw [h1, h2]
      rw [integral_pow_two_mul_add_one_stdGauss1 (r + 1),
        integral_pow_two_mul_add_one_stdGauss1 r, mul_zero]
  · have h1 : ∀ x : ℝ, x * x ^ (2 * m + 1) = x ^ (2 * (m + 1)) := fun x ↦ by ring
    have h2 : 2 * m + 1 - 1 = 2 * m := by omega
    simp_rw [h1, h2]
    rw [integral_pow_two_mul_stdGauss1 (m + 1), integral_pow_two_mul_stdGauss1 m]
    have h3 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [h3, doubleFactorial_two_mul_add_one_eq m]
    push_cast; ring

private theorem integral_mul_eval_poly_stdGauss1 (P : Polynomial ℝ) :
    ∫ x, x * P.eval x ∂stdGauss1 = ∫ x, P.derivative.eval x ∂stdGauss1 := by
  refine Polynomial.induction_on' P ?_ ?_
  · intro p q hp hq
    have hmul (R : Polynomial ℝ) : Integrable (fun x : ℝ ↦ x * R.eval x) stdGauss1 := by
      have hEq : (fun x : ℝ ↦ x * R.eval x) = fun x ↦ (Polynomial.X * R).eval x := by
        ext x; simp
      rw [hEq]; exact integrable_eval_poly_stdGauss1 _
    calc
      ∫ x, x * (p + q).eval x ∂stdGauss1
          = ∫ x, (x * p.eval x + x * q.eval x) ∂stdGauss1 := by
            congr 1; ext x; simp [mul_add]
      _ = (∫ x, x * p.eval x ∂stdGauss1) + ∫ x, x * q.eval x ∂stdGauss1 :=
            integral_add (hmul p) (hmul q)
      _ = (∫ x, p.derivative.eval x ∂stdGauss1) + ∫ x, q.derivative.eval x ∂stdGauss1 := by
            rw [hp, hq]
      _ = ∫ x, (p + q).derivative.eval x ∂stdGauss1 := by
            rw [← integral_add (integrable_eval_poly_stdGauss1 _)
              (integrable_eval_poly_stdGauss1 _)]
            congr 1; ext x; simp
  · intro n a
    calc
      ∫ x, x * (Polynomial.monomial n a).eval x ∂stdGauss1
          = a * ∫ x, x * x ^ n ∂stdGauss1 := by
            rw [← integral_const_mul]; congr 1; ext x; simp [Polynomial.eval_monomial]; ring
      _ = a * ((n : ℝ) * ∫ x, x ^ (n - 1) ∂stdGauss1) := by
            rw [integral_mul_pow_stdGauss1 n]
      _ = ∫ x, (Polynomial.monomial n a).derivative.eval x ∂stdGauss1 := by
            rw [← mul_assoc, ← integral_const_mul]
            congr 1; ext x
            simp [Polynomial.derivative_monomial, Polynomial.eval_monomial]

private theorem integrable_lin4_stdGauss2 (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (k₀ k₁ k₂ k₃ : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦
      (a₀ * p.1 + b₀ * p.2) ^ k₀ * (a₁ * p.1 + b₁ * p.2) ^ k₁ *
      (a₂ * p.1 + b₂ * p.2) ^ k₂ * (a₃ * p.1 + b₃ * p.2) ^ k₃) stdGauss2 := by
  set C : ℝ := (|a₀| + |b₀|) ^ k₀ * (|a₁| + |b₁|) ^ k₁ *
    (|a₂| + |b₂|) ^ k₂ * (|a₃| + |b₃|) ^ k₃
  set N : ℕ := k₀ + k₁ + k₂ + k₃
  have hdom : Integrable (fun p : ℝ × ℝ ↦ C * (|p.1| ^ N + |p.2| ^ N)) stdGauss2 := by
    have h1 : Integrable (fun p : ℝ × ℝ ↦ |p.1| ^ N) stdGauss2 := by
      simpa using (integrable_abs_pow_stdGauss1 N).mul_prod (integrable_const (1 : ℝ))
    have h2 : Integrable (fun p : ℝ × ℝ ↦ |p.2| ^ N) stdGauss2 := by
      simpa using (integrable_const (1 : ℝ)).mul_prod (integrable_abs_pow_stdGauss1 N)
    have hsum : Integrable (fun p : ℝ × ℝ ↦ |p.1| ^ N + |p.2| ^ N) stdGauss2 := h1.add h2
    exact hsum.const_mul C
  have hcont : Continuous (fun p : ℝ × ℝ ↦
      (a₀ * p.1 + b₀ * p.2) ^ k₀ * (a₁ * p.1 + b₁ * p.2) ^ k₁ *
      (a₂ * p.1 + b₂ * p.2) ^ k₂ * (a₃ * p.1 + b₃ * p.2) ^ k₃) := by fun_prop
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  have hM : 0 ≤ max |p.1| |p.2| := le_trans (abs_nonneg _) (le_max_left _ _)
  have hb (a b : ℝ) (k : ℕ) :
      |(a * p.1 + b * p.2) ^ k| ≤ (|a| + |b|) ^ k * (max |p.1| |p.2|) ^ k := by
    rw [abs_pow, ← mul_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
    calc
      |a * p.1 + b * p.2| ≤ |a| * |p.1| + |b| * |p.2| := by
        simpa [abs_mul] using abs_add_le (a * p.1) (b * p.2)
      _ ≤ |a| * max |p.1| |p.2| + |b| * max |p.1| |p.2| := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
      _ = (|a| + |b|) * max |p.1| |p.2| := by ring
  have hmax : (max |p.1| |p.2|) ^ N ≤ |p.1| ^ N + |p.2| ^ N := by
    rcases le_total |p.1| |p.2| with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg p.1) N]
    · rw [max_eq_left h]; linarith [pow_nonneg (abs_nonneg p.2) N]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
  calc
    |(a₀ * p.1 + b₀ * p.2) ^ k₀| * |(a₁ * p.1 + b₁ * p.2) ^ k₁| *
        |(a₂ * p.1 + b₂ * p.2) ^ k₂| * |(a₃ * p.1 + b₃ * p.2) ^ k₃|
        ≤ ((|a₀| + |b₀|) ^ k₀ * (max |p.1| |p.2|) ^ k₀) *
          ((|a₁| + |b₁|) ^ k₁ * (max |p.1| |p.2|) ^ k₁) *
          ((|a₂| + |b₂|) ^ k₂ * (max |p.1| |p.2|) ^ k₂) *
          ((|a₃| + |b₃|) ^ k₃ * (max |p.1| |p.2|) ^ k₃) := by
          gcongr <;> exact hb _ _ _
    _ = C * (max |p.1| |p.2|) ^ N := by simp only [C, N, pow_add]; ring
    _ ≤ C * (|p.1| ^ N + |p.2| ^ N) := by gcongr

private theorem integrable_lin3_stdGauss2 (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (k₁ k₂ k₃ : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦
      (a₁ * p.1 + b₁ * p.2) ^ k₁ * (a₂ * p.1 + b₂ * p.2) ^ k₂ *
      (a₃ * p.1 + b₃ * p.2) ^ k₃) stdGauss2 := by
  simpa using integrable_lin4_stdGauss2 0 0 a₁ b₁ a₂ b₂ a₃ b₃ 0 k₁ k₂ k₃

private theorem stein_fst_lin3_stdGauss2 (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (k₁ k₂ k₃ : ℕ) :
    ∫ p : ℝ × ℝ, p.1 * ((a₁ * p.1 + b₁ * p.2) ^ k₁ *
      (a₂ * p.1 + b₂ * p.2) ^ k₂ * (a₃ * p.1 + b₃ * p.2) ^ k₃) ∂stdGauss2 =
      (k₁ : ℝ) * a₁ * (∫ p : ℝ × ℝ, (a₁ * p.1 + b₁ * p.2) ^ (k₁ - 1) *
        (a₂ * p.1 + b₂ * p.2) ^ k₂ * (a₃ * p.1 + b₃ * p.2) ^ k₃ ∂stdGauss2) +
      (k₂ : ℝ) * a₂ * (∫ p : ℝ × ℝ, (a₁ * p.1 + b₁ * p.2) ^ k₁ *
        (a₂ * p.1 + b₂ * p.2) ^ (k₂ - 1) * (a₃ * p.1 + b₃ * p.2) ^ k₃ ∂stdGauss2) +
      (k₃ : ℝ) * a₃ * (∫ p : ℝ × ℝ, (a₁ * p.1 + b₁ * p.2) ^ k₁ *
        (a₂ * p.1 + b₂ * p.2) ^ k₂ * (a₃ * p.1 + b₃ * p.2) ^ (k₃ - 1) ∂stdGauss2) := by
  let f₁ : ℝ × ℝ → ℝ := fun p ↦
    (k₁ : ℝ) * a₁ * ((a₁ * p.1 + b₁ * p.2) ^ (k₁ - 1) *
      (a₂ * p.1 + b₂ * p.2) ^ k₂ * (a₃ * p.1 + b₃ * p.2) ^ k₃)
  let f₂ : ℝ × ℝ → ℝ := fun p ↦
    (k₂ : ℝ) * a₂ * ((a₁ * p.1 + b₁ * p.2) ^ k₁ *
      (a₂ * p.1 + b₂ * p.2) ^ (k₂ - 1) * (a₃ * p.1 + b₃ * p.2) ^ k₃)
  let f₃ : ℝ × ℝ → ℝ := fun p ↦
    (k₃ : ℝ) * a₃ * ((a₁ * p.1 + b₁ * p.2) ^ k₁ *
      (a₂ * p.1 + b₂ * p.2) ^ k₂ * (a₃ * p.1 + b₃ * p.2) ^ (k₃ - 1))
  have hintL : Integrable (fun p : ℝ × ℝ ↦ p.1 * ((a₁ * p.1 + b₁ * p.2) ^ k₁ *
      (a₂ * p.1 + b₂ * p.2) ^ k₂ * (a₃ * p.1 + b₃ * p.2) ^ k₃)) stdGauss2 := by
    simpa [mul_assoc] using integrable_lin4_stdGauss2 1 0 a₁ b₁ a₂ b₂ a₃ b₃ 1 k₁ k₂ k₃
  have hf₁ : Integrable f₁ stdGauss2 :=
    (integrable_lin3_stdGauss2 a₁ b₁ a₂ b₂ a₃ b₃ (k₁ - 1) k₂ k₃).const_mul _
  have hf₂ : Integrable f₂ stdGauss2 :=
    (integrable_lin3_stdGauss2 a₁ b₁ a₂ b₂ a₃ b₃ k₁ (k₂ - 1) k₃).const_mul _
  have hf₃ : Integrable f₃ stdGauss2 :=
    (integrable_lin3_stdGauss2 a₁ b₁ a₂ b₂ a₃ b₃ k₁ k₂ (k₃ - 1)).const_mul _
  have hinner : ∀ v : ℝ,
      ∫ u, u * ((a₁ * u + b₁ * v) ^ k₁ * (a₂ * u + b₂ * v) ^ k₂ *
        (a₃ * u + b₃ * v) ^ k₃) ∂stdGauss1 =
      ∫ u, (f₁ (u, v) + f₂ (u, v) + f₃ (u, v)) ∂stdGauss1 := by
    intro v
    let P (a b : ℝ) : Polynomial ℝ := Polynomial.C a * Polynomial.X + Polynomial.C (b * v)
    have hP := integral_mul_eval_poly_stdGauss1 (P a₁ b₁ ^ k₁ * P a₂ b₂ ^ k₂ * P a₃ b₃ ^ k₃)
    have hevL (u : ℝ) : (P a₁ b₁ ^ k₁ * P a₂ b₂ ^ k₂ * P a₃ b₃ ^ k₃).eval u =
        (a₁ * u + b₁ * v) ^ k₁ * (a₂ * u + b₂ * v) ^ k₂ * (a₃ * u + b₃ * v) ^ k₃ := by
      simp [P]
    have hderP (a b : ℝ) (k : ℕ) (u : ℝ) :
        ((P a b ^ k).derivative).eval u = (k : ℝ) * a * (a * u + b * v) ^ (k - 1) := by
      simp [P, Polynomial.derivative_pow]; ring
    have hevR (u : ℝ) : (P a₁ b₁ ^ k₁ * P a₂ b₂ ^ k₂ * P a₃ b₃ ^ k₃).derivative.eval u =
        f₁ (u, v) + f₂ (u, v) + f₃ (u, v) := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_mul]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, hderP]
      simp only [P, f₁, f₂, f₃, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      ring
    simpa only [hevL, hevR] using hP
  have hf12 : Integrable (fun p : ℝ × ℝ ↦ f₁ p + f₂ p) stdGauss2 := hf₁.add hf₂
  have hf123 : Integrable (fun p : ℝ × ℝ ↦ f₁ p + f₂ p + f₃ p) stdGauss2 := hf12.add hf₃
  rw [integral_prod_symm _ hintL]
  simp_rw [hinner]
  rw [← integral_prod_symm (fun p : ℝ × ℝ ↦ f₁ p + f₂ p + f₃ p) hf123,
    integral_add hf12 hf₃, integral_add hf₁ hf₂]
  simp only [f₁, f₂, f₃, integral_const_mul]

private theorem stein_snd_lin3_stdGauss2 (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (k₁ k₂ k₃ : ℕ) :
    ∫ p : ℝ × ℝ, p.2 * ((a₁ * p.1 + b₁ * p.2) ^ k₁ *
      (a₂ * p.1 + b₂ * p.2) ^ k₂ * (a₃ * p.1 + b₃ * p.2) ^ k₃) ∂stdGauss2 =
      (k₁ : ℝ) * b₁ * (∫ p : ℝ × ℝ, (a₁ * p.1 + b₁ * p.2) ^ (k₁ - 1) *
        (a₂ * p.1 + b₂ * p.2) ^ k₂ * (a₃ * p.1 + b₃ * p.2) ^ k₃ ∂stdGauss2) +
      (k₂ : ℝ) * b₂ * (∫ p : ℝ × ℝ, (a₁ * p.1 + b₁ * p.2) ^ k₁ *
        (a₂ * p.1 + b₂ * p.2) ^ (k₂ - 1) * (a₃ * p.1 + b₃ * p.2) ^ k₃ ∂stdGauss2) +
      (k₃ : ℝ) * b₃ * (∫ p : ℝ × ℝ, (a₁ * p.1 + b₁ * p.2) ^ k₁ *
        (a₂ * p.1 + b₂ * p.2) ^ k₂ * (a₃ * p.1 + b₃ * p.2) ^ (k₃ - 1) ∂stdGauss2) := by
  have hswap : stdGauss2.map Prod.swap = stdGauss2 := Measure.prod_swap
  have hpull (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
      ∫ p : ℝ × ℝ, f p ∂stdGauss2 = ∫ p : ℝ × ℝ, f (p.2, p.1) ∂stdGauss2 := by
    conv_lhs => rw [← hswap]
    exact integral_map measurable_swap.aemeasurable hf.aestronglyMeasurable
  have h1 := stein_fst_lin3_stdGauss2 b₁ a₁ b₂ a₂ b₃ a₃ k₁ k₂ k₃
  have heq0 :
      ∫ p : ℝ × ℝ, p.2 * ((a₁ * p.1 + b₁ * p.2) ^ k₁ *
        (a₂ * p.1 + b₂ * p.2) ^ k₂ * (a₃ * p.1 + b₃ * p.2) ^ k₃) ∂stdGauss2 =
      ∫ p : ℝ × ℝ, p.1 * ((b₁ * p.1 + a₁ * p.2) ^ k₁ *
        (b₂ * p.1 + a₂ * p.2) ^ k₂ * (b₃ * p.1 + a₃ * p.2) ^ k₃) ∂stdGauss2 := by
    rw [hpull _ (by fun_prop)]; congr 1; ext p; ring
  have heqI (j₁ j₂ j₃ : ℕ) :
      ∫ p : ℝ × ℝ, (a₁ * p.1 + b₁ * p.2) ^ j₁ *
        (a₂ * p.1 + b₂ * p.2) ^ j₂ * (a₃ * p.1 + b₃ * p.2) ^ j₃ ∂stdGauss2 =
      ∫ p : ℝ × ℝ, (b₁ * p.1 + a₁ * p.2) ^ j₁ *
        (b₂ * p.1 + a₂ * p.2) ^ j₂ * (b₃ * p.1 + a₃ * p.2) ^ j₃ ∂stdGauss2 := by
    rw [hpull _ (by fun_prop)]; congr 1; ext p; ring
  rw [heq0, heqI (k₁ - 1) k₂ k₃, heqI k₁ (k₂ - 1) k₃, heqI k₁ k₂ (k₃ - 1)]
  exact h1

private theorem stein_lin3_stdGauss2 (c d a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (k₁ k₂ k₃ : ℕ) :
    ∫ p : ℝ × ℝ, (c * p.1 + d * p.2) * ((a₁ * p.1 + b₁ * p.2) ^ k₁ *
      (a₂ * p.1 + b₂ * p.2) ^ k₂ * (a₃ * p.1 + b₃ * p.2) ^ k₃) ∂stdGauss2 =
      (k₁ : ℝ) * (c * a₁ + d * b₁) * (∫ p : ℝ × ℝ, (a₁ * p.1 + b₁ * p.2) ^ (k₁ - 1) *
        (a₂ * p.1 + b₂ * p.2) ^ k₂ * (a₃ * p.1 + b₃ * p.2) ^ k₃ ∂stdGauss2) +
      (k₂ : ℝ) * (c * a₂ + d * b₂) * (∫ p : ℝ × ℝ, (a₁ * p.1 + b₁ * p.2) ^ k₁ *
        (a₂ * p.1 + b₂ * p.2) ^ (k₂ - 1) * (a₃ * p.1 + b₃ * p.2) ^ k₃ ∂stdGauss2) +
      (k₃ : ℝ) * (c * a₃ + d * b₃) * (∫ p : ℝ × ℝ, (a₁ * p.1 + b₁ * p.2) ^ k₁ *
        (a₂ * p.1 + b₂ * p.2) ^ k₂ * (a₃ * p.1 + b₃ * p.2) ^ (k₃ - 1) ∂stdGauss2) := by
  have h1 : Integrable (fun p : ℝ × ℝ ↦ c * (p.1 * ((a₁ * p.1 + b₁ * p.2) ^ k₁ *
      (a₂ * p.1 + b₂ * p.2) ^ k₂ * (a₃ * p.1 + b₃ * p.2) ^ k₃))) stdGauss2 := by
    simpa [mul_assoc] using
      (integrable_lin4_stdGauss2 1 0 a₁ b₁ a₂ b₂ a₃ b₃ 1 k₁ k₂ k₃).const_mul c
  have h2 : Integrable (fun p : ℝ × ℝ ↦ d * (p.2 * ((a₁ * p.1 + b₁ * p.2) ^ k₁ *
      (a₂ * p.1 + b₂ * p.2) ^ k₂ * (a₃ * p.1 + b₃ * p.2) ^ k₃))) stdGauss2 := by
    simpa [mul_assoc] using
      (integrable_lin4_stdGauss2 0 1 a₁ b₁ a₂ b₂ a₃ b₃ 1 k₁ k₂ k₃).const_mul d
  have hsplit : (fun p : ℝ × ℝ ↦ (c * p.1 + d * p.2) * ((a₁ * p.1 + b₁ * p.2) ^ k₁ *
      (a₂ * p.1 + b₂ * p.2) ^ k₂ * (a₃ * p.1 + b₃ * p.2) ^ k₃)) =
      fun p : ℝ × ℝ ↦ c * (p.1 * ((a₁ * p.1 + b₁ * p.2) ^ k₁ *
        (a₂ * p.1 + b₂ * p.2) ^ k₂ * (a₃ * p.1 + b₃ * p.2) ^ k₃)) +
      d * (p.2 * ((a₁ * p.1 + b₁ * p.2) ^ k₁ *
        (a₂ * p.1 + b₂ * p.2) ^ k₂ * (a₃ * p.1 + b₃ * p.2) ^ k₃)) := by ext p; ring
  rw [hsplit, integral_add h1 h2, integral_const_mul, integral_const_mul,
    stein_fst_lin3_stdGauss2, stein_snd_lin3_stdGauss2]
  ring

/-! ### 3. Rotational Invariance and Two-Dimensional Unit-Variance GPI -/

private theorem integral_cexp_stdGauss1 (r : ℝ) :
    ∫ x : ℝ, Complex.exp ((r : ℂ) * (x : ℂ) * Complex.I) ∂stdGauss1 =
      Complex.exp (- ((r : ℂ) ^ 2 / 2)) := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) r
  rw [charFun_apply_real] at h
  simpa [stdGauss1] using h

private theorem integral_cexp_lin_stdGauss2 (a b : ℝ) :
    ∫ p : ℝ × ℝ, Complex.exp (((a * p.1 + b * p.2 : ℝ) : ℂ) * Complex.I) ∂stdGauss2 =
      Complex.exp (- (((a ^ 2 + b ^ 2 : ℝ) : ℂ) / 2)) := by
  have heq : (fun p : ℝ × ℝ ↦ Complex.exp (((a * p.1 + b * p.2 : ℝ) : ℂ) * Complex.I)) =
      fun p : ℝ × ℝ ↦ Complex.exp ((a : ℂ) * (p.1 : ℂ) * Complex.I) *
        Complex.exp ((b : ℂ) * (p.2 : ℂ) * Complex.I) := by
    ext p; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hpm := integral_prod_mul (L := ℂ) (μ := stdGauss1) (ν := stdGauss1)
    (fun u : ℝ ↦ Complex.exp ((a : ℂ) * (u : ℂ) * Complex.I))
    (fun v : ℝ ↦ Complex.exp ((b : ℂ) * (v : ℂ) * Complex.I))
  rw [heq]
  change ∫ p : ℝ × ℝ, Complex.exp ((a : ℂ) * (p.1 : ℂ) * Complex.I) *
    Complex.exp ((b : ℂ) * (p.2 : ℂ) * Complex.I) ∂stdGauss1.prod stdGauss1 = _
  rw [hpm, integral_cexp_stdGauss1 a, integral_cexp_stdGauss1 b, ← Complex.exp_add]
  congr 1; push_cast; ring

private theorem integral_cexp_lin_stdGauss3 (a b c : ℝ) :
    ∫ q : (ℝ × ℝ) × ℝ,
        Complex.exp (((a * q.1.1 + b * q.1.2 + c * q.2 : ℝ) : ℂ) * Complex.I) ∂stdGauss3 =
      Complex.exp (- (((a ^ 2 + b ^ 2 + c ^ 2 : ℝ) : ℂ) / 2)) := by
  have heq : (fun q : (ℝ × ℝ) × ℝ ↦
        Complex.exp (((a * q.1.1 + b * q.1.2 + c * q.2 : ℝ) : ℂ) * Complex.I)) =
      fun q : (ℝ × ℝ) × ℝ ↦
        Complex.exp (((a * q.1.1 + b * q.1.2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((c : ℂ) * (q.2 : ℂ) * Complex.I) := by
    ext q; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hpm := integral_prod_mul (L := ℂ) (μ := stdGauss2) (ν := stdGauss1)
    (fun p : ℝ × ℝ ↦ Complex.exp (((a * p.1 + b * p.2 : ℝ) : ℂ) * Complex.I))
    (fun w : ℝ ↦ Complex.exp ((c : ℂ) * (w : ℂ) * Complex.I))
  rw [heq]
  change ∫ q : (ℝ × ℝ) × ℝ, Complex.exp (((a * q.1.1 + b * q.1.2 : ℝ) : ℂ) * Complex.I) *
    Complex.exp ((c : ℂ) * (q.2 : ℂ) * Complex.I) ∂stdGauss2.prod stdGauss1 = _
  rw [hpm, integral_cexp_lin_stdGauss2 a b, integral_cexp_stdGauss1 c, ← Complex.exp_add]
  congr 1; push_cast; ring

private noncomputable def rot2D (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * p.1 + Real.sin θ * p.2, -Real.sin θ * p.1 + Real.cos θ * p.2)

private theorem map_rot2D_stdGauss2 (θ : ℝ) :
    stdGauss2.map (rot2D θ) = stdGauss2 := by
  have hrot_meas : Measurable (rot2D θ) := by unfold rot2D; fun_prop
  have htoLp_meas : Measurable (WithLp.toLp 2 : ℝ × ℝ → WithLp 2 (ℝ × ℝ)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous.measurable
  have hofLp_meas : Measurable (WithLp.ofLp : WithLp 2 (ℝ × ℝ) → ℝ × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous.measurable
  have hmap : (stdGauss2.map (rot2D θ)).map (WithLp.toLp 2) = stdGauss2.map (WithLp.toLp 2) := by
    refine Measure.ext_of_charFun ?_
    ext t
    rw [Measure.map_map htoLp_meas hrot_meas, charFun_apply, charFun_apply,
      integral_map (htoLp_meas.comp hrot_meas).aemeasurable (by fun_prop),
      integral_map htoLp_meas.aemeasurable (by fun_prop)]
    have hinner1 (p : ℝ × ℝ) :
        ⟪(WithLp.toLp 2 ∘ rot2D θ) p, t⟫ =
          (Real.cos θ * (WithLp.ofLp t).1 - Real.sin θ * (WithLp.ofLp t).2) * p.1 +
          (Real.sin θ * (WithLp.ofLp t).1 + Real.cos θ * (WithLp.ofLp t).2) * p.2 := by
      simp only [Function.comp_apply, WithLp.prod_inner_apply, rot2D, RCLike.inner_apply,
        conj_trivial]
      ring
    have hinner2 (p : ℝ × ℝ) :
        ⟪WithLp.toLp 2 p, t⟫ = (WithLp.ofLp t).1 * p.1 + (WithLp.ofLp t).2 * p.2 := by
      simp only [WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]
    simp_rw [hinner1, hinner2]
    rw [integral_cexp_lin_stdGauss2, integral_cexp_lin_stdGauss2]
    congr 4
    have hcs := Real.cos_sq_add_sin_sq θ
    linear_combination ((WithLp.ofLp t).1 ^ 2 + (WithLp.ofLp t).2 ^ 2) * hcs
  have hback := congrArg (Measure.map (WithLp.ofLp : WithLp 2 (ℝ × ℝ) → ℝ × ℝ)) hmap
  rw [Measure.map_map hofLp_meas htoLp_meas, Measure.map_map hofLp_meas htoLp_meas] at hback
  simpa [Function.comp_def] using hback

private theorem integral_trig_pow_two_mul_stdGauss2 (θ : ℝ) (m : ℕ) :
    ∫ p : ℝ × ℝ, (Real.cos θ * p.1 + Real.sin θ * p.2) ^ (2 * m) ∂stdGauss2 =
      ((2 * m - 1 : ℕ)‼ : ℝ) := by
  have hmeas : Measurable (rot2D θ) := by unfold rot2D; fun_prop
  have h1 : ∫ p : ℝ × ℝ, p.1 ^ (2 * m) ∂(stdGauss2.map (rot2D θ)) =
      ∫ p : ℝ × ℝ, (Real.cos θ * p.1 + Real.sin θ * p.2) ^ (2 * m) ∂stdGauss2 := by
    rw [integral_map hmeas.aemeasurable (by fun_prop)]; rfl
  rw [← h1, map_rot2D_stdGauss2]
  have h2 := integral_prod_mul (L := ℝ) (μ := stdGauss1) (ν := stdGauss1)
    (fun u : ℝ ↦ u ^ (2 * m)) (fun _ : ℝ ↦ (1 : ℝ))
  simpa [stdGauss2, integral_pow_two_mul_stdGauss1] using h2

private theorem integral_trig_two_ge_prod_stdGauss2 (m₁ m₂ : ℕ) (θ₁ θ₂ : ℝ) :
    ((2 * m₁ - 1 : ℕ)‼ : ℝ) * ((2 * m₂ - 1 : ℕ)‼ : ℝ) ≤
      ∫ p : ℝ × ℝ, (Real.cos θ₁ * p.1 + Real.sin θ₁ * p.2) ^ (2 * m₁) *
        (Real.cos θ₂ * p.1 + Real.sin θ₂ * p.2) ^ (2 * m₂) ∂stdGauss2 := by
  set α : ℝ := θ₂ - θ₁
  have hrot (p : ℝ × ℝ) :
      Real.cos α * (rot2D θ₁ p).1 + Real.sin α * (rot2D θ₁ p).2 =
        Real.cos θ₂ * p.1 + Real.sin θ₂ * p.2 := by
    simp only [rot2D, α, Real.cos_sub, Real.sin_sub]
    linear_combination (Real.cos θ₂ * p.1 + Real.sin θ₂ * p.2) * Real.cos_sq_add_sin_sq θ₁
  have hmeas : Measurable (rot2D θ₁) := by unfold rot2D; fun_prop
  have hchange :
      ∫ p : ℝ × ℝ, (Real.cos θ₁ * p.1 + Real.sin θ₁ * p.2) ^ (2 * m₁) *
          (Real.cos θ₂ * p.1 + Real.sin θ₂ * p.2) ^ (2 * m₂) ∂stdGauss2 =
        ∫ p : ℝ × ℝ, p.1 ^ (2 * m₁) *
          (Real.cos α * p.1 + Real.sin α * p.2) ^ (2 * m₂) ∂stdGauss2 := by
    conv_rhs => rw [← map_rot2D_stdGauss2 θ₁]
    rw [integral_map hmeas.aemeasurable (by fun_prop)]
    congr 1; ext p; rw [hrot p]; rfl
  rw [hchange]
  have hexpand (r : ℕ) :
      ∫ p : ℝ × ℝ, p.1 ^ (2 * r) * (Real.cos α * p.1 + Real.sin α * p.2) ^ (2 * m₂) ∂stdGauss2 =
      ∑ j ∈ range (2 * m₂ + 1),
        ((2 * m₂).choose j : ℝ) * Real.cos α ^ j * Real.sin α ^ (2 * m₂ - j) *
        (∫ u, u ^ (2 * r + j) ∂stdGauss1) * (∫ v, v ^ (2 * m₂ - j) ∂stdGauss1) := by
    have hpt (p : ℝ × ℝ) :
        p.1 ^ (2 * r) * (Real.cos α * p.1 + Real.sin α * p.2) ^ (2 * m₂) =
        ∑ j ∈ range (2 * m₂ + 1),
          (((2 * m₂).choose j : ℝ) * Real.cos α ^ j * Real.sin α ^ (2 * m₂ - j)) *
          (p.1 ^ (2 * r + j) * p.2 ^ (2 * m₂ - j)) := by
      rw [add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, mul_pow, pow_add]; ring
    simp_rw [hpt]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul]
      have hpm := integral_prod_mul (L := ℝ) (μ := stdGauss1) (ν := stdGauss1)
        (fun u : ℝ ↦ u ^ (2 * r + j)) (fun v : ℝ ↦ v ^ (2 * m₂ - j))
      change _ * (∫ p : ℝ × ℝ, p.1 ^ (2 * r + j) * p.2 ^ (2 * m₂ - j)
        ∂stdGauss1.prod stdGauss1) = _
      rw [hpm]; ring
    · intro j _
      exact ((integrable_pow_stdGauss1 _).mul_prod (integrable_pow_stdGauss1 _)).const_mul _
  have hlhs : ((2 * m₁ - 1 : ℕ)‼ : ℝ) * ((2 * m₂ - 1 : ℕ)‼ : ℝ) =
      ∑ j ∈ range (2 * m₂ + 1),
        ((2 * m₁ - 1 : ℕ)‼ : ℝ) * (((2 * m₂).choose j : ℝ) * Real.cos α ^ j *
        Real.sin α ^ (2 * m₂ - j) *
        (∫ u, u ^ j ∂stdGauss1) * (∫ v, v ^ (2 * m₂ - j) ∂stdGauss1)) := by
    rw [← Finset.mul_sum]; congr 1
    have h0 := hexpand 0
    simp only [mul_zero, pow_zero, one_mul, zero_add] at h0
    rw [← h0, integral_trig_pow_two_mul_stdGauss2 α m₂]
  rw [hlhs, hexpand m₁]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjle : j ≤ 2 * m₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by ring
    have hrem : 2 * m₂ - 2 * k = 2 * (m₂ - k) := by omega
    have hadd : 2 * m₁ + 2 * k = 2 * (m₁ + k) := by ring
    rw [h2k, hrem, hadd, integral_pow_two_mul_stdGauss1, integral_pow_two_mul_stdGauss1,
      integral_pow_two_mul_stdGauss1]
    have hcs_nn : 0 ≤ ((2 * m₂).choose (2 * k) : ℝ) * Real.cos α ^ (2 * k) *
        Real.sin α ^ (2 * (m₂ - k)) := by
      have hc : 0 ≤ Real.cos α ^ (2 * k) := by rw [pow_mul]; positivity
      have hs : 0 ≤ Real.sin α ^ (2 * (m₂ - k)) := by rw [pow_mul]; positivity
      positivity
    have hdf : ((2 * m₁ - 1 : ℕ)‼ : ℝ) * ((2 * k - 1 : ℕ)‼ : ℝ) ≤
        ((2 * (m₁ + k) - 1 : ℕ)‼ : ℝ) := by
      exact_mod_cast doubleFactorial_two_mul_sub_one_mul_le m₁ k
    have hv_nn : 0 ≤ ((2 * (m₂ - k) - 1 : ℕ)‼ : ℝ) := by positivity
    calc
      ((2 * m₁ - 1 : ℕ)‼ : ℝ) * (((2 * m₂).choose (2 * k) : ℝ) * Real.cos α ^ (2 * k) *
          Real.sin α ^ (2 * (m₂ - k)) * ((2 * k - 1 : ℕ)‼ : ℝ) *
          ((2 * (m₂ - k) - 1 : ℕ)‼ : ℝ))
          = (((2 * m₂).choose (2 * k) : ℝ) * Real.cos α ^ (2 * k) *
              Real.sin α ^ (2 * (m₂ - k))) *
            (((2 * m₁ - 1 : ℕ)‼ : ℝ) * ((2 * k - 1 : ℕ)‼ : ℝ)) *
            ((2 * (m₂ - k) - 1 : ℕ)‼ : ℝ) := by ring
      _ ≤ (((2 * m₂).choose (2 * k) : ℝ) * Real.cos α ^ (2 * k) *
              Real.sin α ^ (2 * (m₂ - k))) *
            ((2 * (m₁ + k) - 1 : ℕ)‼ : ℝ) * ((2 * (m₂ - k) - 1 : ℕ)‼ : ℝ) := by gcongr
      _ = _ := by ring
  · have hodd : 2 * m₁ + (2 * k + 1) = 2 * (m₁ + k) + 1 := by ring
    rw [hodd, integral_pow_two_mul_add_one_stdGauss1, integral_pow_two_mul_add_one_stdGauss1]
    simp

/-! ### 4. Planar Three-Factor Strong Gaussian Product Inequality -/

private noncomputable def planarMoment3 (m₁ m₂ m₃ : ℕ) (θ₁ θ₂ θ₃ : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ,
    (Real.cos θ₁ * p.1 + Real.sin θ₁ * p.2) ^ (2 * m₁) *
    (Real.cos θ₂ * p.1 + Real.sin θ₂ * p.2) ^ (2 * m₂) *
    (Real.cos θ₃ * p.1 + Real.sin θ₃ * p.2) ^ (2 * m₃) ∂stdGauss2

private theorem continuous_planarMoment3 (m₁ m₂ m₃ : ℕ) :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ planarMoment3 m₁ m₂ m₃ q.1 q.2.1 q.2.2) := by
  have hsum (q : ℝ × ℝ × ℝ) :
      planarMoment3 m₁ m₂ m₃ q.1 q.2.1 q.2.2 =
      ∑ i ∈ range (2 * m₁ + 1), ∑ j ∈ range (2 * m₂ + 1), ∑ k ∈ range (2 * m₃ + 1),
        (((2 * m₁).choose i : ℝ) * ((2 * m₂).choose j : ℝ) * ((2 * m₃).choose k : ℝ) *
          Real.cos q.1 ^ i * Real.sin q.1 ^ (2 * m₁ - i) *
          Real.cos q.2.1 ^ j * Real.sin q.2.1 ^ (2 * m₂ - j) *
          Real.cos q.2.2 ^ k * Real.sin q.2.2 ^ (2 * m₃ - k)) *
        ∫ p : ℝ × ℝ, p.1 ^ (i + j + k) *
          p.2 ^ ((2 * m₁ - i) + (2 * m₂ - j) + (2 * m₃ - k)) ∂stdGauss2 := by
    unfold planarMoment3
    have hpt (p : ℝ × ℝ) :
        (Real.cos q.1 * p.1 + Real.sin q.1 * p.2) ^ (2 * m₁) *
        (Real.cos q.2.1 * p.1 + Real.sin q.2.1 * p.2) ^ (2 * m₂) *
        (Real.cos q.2.2 * p.1 + Real.sin q.2.2 * p.2) ^ (2 * m₃) =
        ∑ i ∈ range (2 * m₁ + 1), ∑ j ∈ range (2 * m₂ + 1), ∑ k ∈ range (2 * m₃ + 1),
          (((2 * m₁).choose i : ℝ) * ((2 * m₂).choose j : ℝ) * ((2 * m₃).choose k : ℝ) *
            Real.cos q.1 ^ i * Real.sin q.1 ^ (2 * m₁ - i) *
            Real.cos q.2.1 ^ j * Real.sin q.2.1 ^ (2 * m₂ - j) *
            Real.cos q.2.2 ^ k * Real.sin q.2.2 ^ (2 * m₃ - k)) *
          (p.1 ^ (i + j + k) *
            p.2 ^ ((2 * m₁ - i) + (2 * m₂ - j) + (2 * m₃ - k))) := by
      rw [add_pow, add_pow, add_pow, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => arg 1; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [mul_pow, pow_add]; ring
    simp_rw [hpt]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
        · intro k _
          exact ((integrable_pow_stdGauss1 _).mul_prod (integrable_pow_stdGauss1 _)).const_mul _
      · intro j _
        exact integrable_finsetSum _ fun k _ ↦
          ((integrable_pow_stdGauss1 _).mul_prod (integrable_pow_stdGauss1 _)).const_mul _
    · intro i _
      exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
        ((integrable_pow_stdGauss1 _).mul_prod (integrable_pow_stdGauss1 _)).const_mul _
  rw [funext hsum]
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    continuous_finsetSum _ fun k _ ↦ by fun_prop

private theorem exists_angle_mem_Icc_two_pi (θ : ℝ) :
    ∃ θ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      Real.cos θ' = Real.cos θ ∧ Real.sin θ' = Real.sin θ := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊θ / (2 * Real.pi)⌋
  refine ⟨θ - (k : ℝ) * (2 * Real.pi), ?_, Real.cos_sub_int_mul_two_pi θ k,
    Real.sin_sub_int_mul_two_pi θ k⟩
  constructor
  · have hmul := mul_le_mul_of_nonneg_right (Int.floor_le (θ / (2 * Real.pi))) h2pi.le
    rw [div_mul_cancel₀ _ h2pi.ne'] at hmul; linarith
  · have hmul := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (θ / (2 * Real.pi))) h2pi
    rw [div_mul_cancel₀ _ h2pi.ne'] at hmul; linarith

private theorem exists_global_min_planarMoment3 (m₁ m₂ m₃ : ℕ) :
    ∃ θ₁ θ₂ θ₃ : ℝ, ∀ t₁ t₂ t₃ : ℝ,
      planarMoment3 m₁ m₂ m₃ θ₁ θ₂ θ₃ ≤ planarMoment3 m₁ m₂ m₃ t₁ t₂ t₃ := by
  let I : Set ℝ := Set.Icc 0 (2 * Real.pi)
  let K : Set (ℝ × ℝ × ℝ) := I ×ˢ (I ×ˢ I)
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, mul_nonneg (by norm_num) Real.pi_pos.le⟩
  obtain ⟨⟨θ₁, θ₂, θ₃⟩, _, hmin⟩ := hK_comp.exists_isMinOn ⟨(0, 0, 0), h0I, h0I, h0I⟩
    (continuous_planarMoment3 m₁ m₂ m₃).continuousOn
  refine ⟨θ₁, θ₂, θ₃, fun t₁ t₂ t₃ ↦ ?_⟩
  obtain ⟨t₁', ht₁', hc₁, hs₁⟩ := exists_angle_mem_Icc_two_pi t₁
  obtain ⟨t₂', ht₂', hc₂, hs₂⟩ := exists_angle_mem_Icc_two_pi t₂
  obtain ⟨t₃', ht₃', hc₃, hs₃⟩ := exists_angle_mem_Icc_two_pi t₃
  have hval : planarMoment3 m₁ m₂ m₃ t₁' t₂' t₃' = planarMoment3 m₁ m₂ m₃ t₁ t₂ t₃ := by
    dsimp only [planarMoment3]
    simp_rw [hc₁, hs₁, hc₂, hs₂, hc₃, hs₃]
  rw [← hval]
  exact isMinOn_iff.mp hmin (t₁', t₂', t₃') ⟨ht₁', ht₂', ht₃'⟩

private theorem hasDerivAt_integral_trig_pow_mul (n : ℕ) (a₂ b₂ a₃ b₃ : ℝ) (k₂ k₃ : ℕ) (θ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ p : ℝ × ℝ,
        (Real.cos t * p.1 + Real.sin t * p.2) ^ n *
        ((a₂ * p.1 + b₂ * p.2) ^ k₂ * (a₃ * p.1 + b₃ * p.2) ^ k₃) ∂stdGauss2)
      (∫ p : ℝ × ℝ,
        ((n : ℝ) * (-Real.sin θ * p.1 + Real.cos θ * p.2) *
          (Real.cos θ * p.1 + Real.sin θ * p.2) ^ (n - 1)) *
        ((a₂ * p.1 + b₂ * p.2) ^ k₂ * (a₃ * p.1 + b₃ * p.2) ^ k₃) ∂stdGauss2) θ := by
  let g : ℝ × ℝ → ℝ := fun p ↦ (a₂ * p.1 + b₂ * p.2) ^ k₂ * (a₃ * p.1 + b₃ * p.2) ^ k₃
  let dcoeff (j : ℕ) : ℝ :=
    (j : ℝ) * Real.cos θ ^ (j - 1) * (-Real.sin θ) * Real.sin θ ^ (n - j) +
    Real.cos θ ^ j * (((n - j : ℕ) : ℝ) * Real.sin θ ^ (n - j - 1) * Real.cos θ)
  have hd_trig (j : ℕ) :
      HasDerivAt (fun t : ℝ ↦ Real.cos t ^ j * Real.sin t ^ (n - j)) (dcoeff j) θ := by
    have h1 := ((Real.hasDerivAt_cos θ).pow j).mul ((Real.hasDerivAt_sin θ).pow (n - j))
    have hfun : (Real.cos ^ j * Real.sin ^ (n - j)) =
        fun t : ℝ ↦ Real.cos t ^ j * Real.sin t ^ (n - j) := by ext t; simp
    rw [hfun] at h1
    convert h1 using 1
  have hint_g (j : ℕ) : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ j * p.2 ^ (n - j) * g p) stdGauss2 := by
    simpa [g, mul_assoc] using integrable_lin4_stdGauss2 1 0 0 1 a₂ b₂ a₃ b₃ j (n - j) k₂ k₃
  have hfun_eq : (fun t : ℝ ↦ ∫ p : ℝ × ℝ,
      (Real.cos t * p.1 + Real.sin t * p.2) ^ n * g p ∂stdGauss2) =
      fun t : ℝ ↦ ∑ j ∈ range (n + 1),
        (Real.cos t ^ j * Real.sin t ^ (n - j)) *
        ((n.choose j : ℝ) * ∫ p : ℝ × ℝ, p.1 ^ j * p.2 ^ (n - j) * g p ∂stdGauss2) := by
    ext t
    have hpt (p : ℝ × ℝ) :
        (Real.cos t * p.1 + Real.sin t * p.2) ^ n * g p =
        ∑ j ∈ range (n + 1),
          ((Real.cos t ^ j * Real.sin t ^ (n - j)) * (n.choose j : ℝ)) *
          (p.1 ^ j * p.2 ^ (n - j) * g p) := by
      rw [add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, mul_pow]; ring
    simp_rw [hpt]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul]; ring
    · intro j _; exact (hint_g j).const_mul _
  have hd_sum :
      HasDerivAt
        (fun t : ℝ ↦ ∑ j ∈ range (n + 1),
          (Real.cos t ^ j * Real.sin t ^ (n - j)) *
          ((n.choose j : ℝ) * ∫ p : ℝ × ℝ, p.1 ^ j * p.2 ^ (n - j) * g p ∂stdGauss2))
        (∑ j ∈ range (n + 1),
          dcoeff j * ((n.choose j : ℝ) *
            ∫ p : ℝ × ℝ, p.1 ^ j * p.2 ^ (n - j) * g p ∂stdGauss2)) θ :=
    HasDerivAt.fun_sum fun j _ ↦ (hd_trig j).mul_const _
  have hderiv_pt (p : ℝ × ℝ) :
      ∑ j ∈ range (n + 1), dcoeff j * ((n.choose j : ℝ) * (p.1 ^ j * p.2 ^ (n - j))) =
      (n : ℝ) * (-Real.sin θ * p.1 + Real.cos θ * p.2) *
        (Real.cos θ * p.1 + Real.sin θ * p.2) ^ (n - 1) := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ (Real.cos t * p.1 + Real.sin t * p.2) ^ n)
        ((n : ℝ) * (Real.cos θ * p.1 + Real.sin θ * p.2) ^ (n - 1) *
          (-Real.sin θ * p.1 + Real.cos θ * p.2)) θ := by
      have hlin : HasDerivAt (fun t : ℝ ↦ Real.cos t * p.1 + Real.sin t * p.2)
          (-Real.sin θ * p.1 + Real.cos θ * p.2) θ :=
        ((Real.hasDerivAt_cos θ).mul_const p.1).add ((Real.hasDerivAt_sin θ).mul_const p.2)
      have hp := hlin.pow n
      have hEq : (fun t : ℝ ↦ Real.cos t * p.1 + Real.sin t * p.2) ^ n =
          fun t : ℝ ↦ (Real.cos t * p.1 + Real.sin t * p.2) ^ n := by ext t; simp
      rw [hEq] at hp; exact hp
    have hd2 : HasDerivAt
        (fun t : ℝ ↦ ∑ j ∈ range (n + 1),
          (Real.cos t ^ j * Real.sin t ^ (n - j)) *
          ((n.choose j : ℝ) * (p.1 ^ j * p.2 ^ (n - j))))
        (∑ j ∈ range (n + 1),
          dcoeff j * ((n.choose j : ℝ) * (p.1 ^ j * p.2 ^ (n - j)))) θ :=
      HasDerivAt.fun_sum fun j _ ↦ (hd_trig j).mul_const _
    have hfunp : (fun t : ℝ ↦ (Real.cos t * p.1 + Real.sin t * p.2) ^ n) =
        fun t : ℝ ↦ ∑ j ∈ range (n + 1),
          (Real.cos t ^ j * Real.sin t ^ (n - j)) *
          ((n.choose j : ℝ) * (p.1 ^ j * p.2 ^ (n - j))) := by
      ext t; rw [add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, mul_pow]; ring
    rw [hfunp] at hd1
    linarith [hd2.unique hd1]
  have hderiv_eq :
      ∑ j ∈ range (n + 1),
        dcoeff j * ((n.choose j : ℝ) * ∫ p : ℝ × ℝ, p.1 ^ j * p.2 ^ (n - j) * g p ∂stdGauss2) =
      ∫ p : ℝ × ℝ,
        ((n : ℝ) * (-Real.sin θ * p.1 + Real.cos θ * p.2) *
          (Real.cos θ * p.1 + Real.sin θ * p.2) ^ (n - 1)) * g p ∂stdGauss2 := by
    have h1 : ∀ j ∈ range (n + 1),
        dcoeff j * ((n.choose j : ℝ) * ∫ p : ℝ × ℝ, p.1 ^ j * p.2 ^ (n - j) * g p ∂stdGauss2) =
        ∫ p : ℝ × ℝ,
          (dcoeff j * ((n.choose j : ℝ) * (p.1 ^ j * p.2 ^ (n - j)))) * g p ∂stdGauss2 := by
      intro j _; rw [← mul_assoc, ← integral_const_mul]; congr 1; ext p; ring
    rw [Finset.sum_congr rfl h1, ← integral_finsetSum]
    · congr 1; ext p; rw [← Finset.sum_mul, hderiv_pt p]
    · intro j _
      simpa [mul_assoc] using (hint_g j).const_mul (dcoeff j * (n.choose j : ℝ))
  rw [hfun_eq, ← hderiv_eq]
  exact hd_sum

private theorem pow_two_mul_eq_of_sin_sub_eq_zero {α β : ℝ} (hsin : Real.sin (β - α) = 0)
    (k : ℕ) (p : ℝ × ℝ) :
    (Real.cos β * p.1 + Real.sin β * p.2) ^ (2 * k) =
      (Real.cos α * p.1 + Real.sin α * p.2) ^ (2 * k) := by
  have hcos : Real.cos β = Real.cos (β - α) * Real.cos α := by
    have h := Real.cos_add (β - α) α
    rw [sub_add_cancel, hsin, zero_mul, sub_zero] at h; exact h
  have hsin' : Real.sin β = Real.cos (β - α) * Real.sin α := by
    have h := Real.sin_add (β - α) α
    rw [sub_add_cancel, hsin, zero_mul, zero_add] at h; exact h
  have hlin : Real.cos β * p.1 + Real.sin β * p.2 =
      Real.cos (β - α) * (Real.cos α * p.1 + Real.sin α * p.2) := by
    rw [hcos, hsin']; ring
  have hcs : Real.cos (β - α) ^ 2 = 1 := by
    have h := Real.cos_sq_add_sin_sq (β - α); rw [hsin] at h; linarith
  rw [hlin, mul_pow, pow_mul, hcs, one_pow, one_mul]

private theorem planarMoment3_ge_of_sin12_zero {m₁ m₂ m₃ : ℕ} {α₁ α₂ α₃ : ℝ}
    (hsin : Real.sin (α₂ - α₁) = 0) :
    ((2 * m₁ - 1 : ℕ)‼ : ℝ) * ((2 * m₂ - 1 : ℕ)‼ : ℝ) * ((2 * m₃ - 1 : ℕ)‼ : ℝ) ≤
      planarMoment3 m₁ m₂ m₃ α₁ α₂ α₃ := by
  have hcol : planarMoment3 m₁ m₂ m₃ α₁ α₂ α₃ =
      ∫ p : ℝ × ℝ, (Real.cos α₁ * p.1 + Real.sin α₁ * p.2) ^ (2 * (m₁ + m₂)) *
        (Real.cos α₃ * p.1 + Real.sin α₃ * p.2) ^ (2 * m₃) ∂stdGauss2 := by
    unfold planarMoment3; congr 1; ext p
    rw [pow_two_mul_eq_of_sin_sub_eq_zero hsin m₂ p, ← pow_add, ← mul_add]
  rw [hcol]
  have hdf : ((2 * m₁ - 1 : ℕ)‼ : ℝ) * ((2 * m₂ - 1 : ℕ)‼ : ℝ) ≤
      ((2 * (m₁ + m₂) - 1 : ℕ)‼ : ℝ) := by
    exact_mod_cast doubleFactorial_two_mul_sub_one_mul_le m₁ m₂
  exact le_trans (mul_le_mul_of_nonneg_right hdf (by positivity))
    (integral_trig_two_ge_prod_stdGauss2 (m₁ + m₂) m₃ α₁ α₃)

private theorem planarMoment3_ge_prod (m₁ m₂ m₃ : ℕ) (θ₁ θ₂ θ₃ : ℝ) :
    ((2 * m₁ - 1 : ℕ)‼ : ℝ) * ((2 * m₂ - 1 : ℕ)‼ : ℝ) * ((2 * m₃ - 1 : ℕ)‼ : ℝ) ≤
      planarMoment3 m₁ m₂ m₃ θ₁ θ₂ θ₃ := by
  suffices h : ∀ N : ℕ, ∀ m₁ m₂ m₃ : ℕ, m₁ + m₂ + m₃ = N → ∀ θ₁ θ₂ θ₃ : ℝ,
      ((2 * m₁ - 1 : ℕ)‼ : ℝ) * ((2 * m₂ - 1 : ℕ)‼ : ℝ) * ((2 * m₃ - 1 : ℕ)‼ : ℝ) ≤
        planarMoment3 m₁ m₂ m₃ θ₁ θ₂ θ₃ from
    h (m₁ + m₂ + m₃) m₁ m₂ m₃ rfl θ₁ θ₂ θ₃
  intro N
  refine Nat.strong_induction_on N fun N ih m₁ m₂ m₃ hsum θ₁ θ₂ θ₃ ↦ ?_
  by_cases hm₁ : m₁ = 0
  · subst hm₁; simpa [planarMoment3] using integral_trig_two_ge_prod_stdGauss2 m₂ m₃ θ₂ θ₃
  by_cases hm₂ : m₂ = 0
  · subst hm₂; simpa [planarMoment3] using integral_trig_two_ge_prod_stdGauss2 m₁ m₃ θ₁ θ₃
  by_cases hm₃ : m₃ = 0
  · subst hm₃; simpa [planarMoment3] using integral_trig_two_ge_prod_stdGauss2 m₁ m₂ θ₁ θ₂
  obtain ⟨α₁, α₂, α₃, hmin⟩ := exists_global_min_planarMoment3 m₁ m₂ m₃
  refine le_trans ?_ (hmin θ₁ θ₂ θ₃)
  set s₁₂ : ℝ := Real.sin (α₂ - α₁)
  set s₁₃ : ℝ := Real.sin (α₃ - α₁)
  set s₂₃ : ℝ := Real.sin (α₃ - α₂)
  by_cases hs₁₂ : s₁₂ = 0
  · exact planarMoment3_ge_of_sin12_zero hs₁₂
  by_cases hs₁₃ : s₁₃ = 0
  · have hperm : planarMoment3 m₁ m₂ m₃ α₁ α₂ α₃ = planarMoment3 m₁ m₃ m₂ α₁ α₃ α₂ := by
      unfold planarMoment3; congr 1; ext p; ring
    rw [hperm]
    linarith [planarMoment3_ge_of_sin12_zero (m₁ := m₁) (m₂ := m₃) (m₃ := m₂) (α₃ := α₂) hs₁₃]
  by_cases hs₂₃ : s₂₃ = 0
  · have hperm : planarMoment3 m₁ m₂ m₃ α₁ α₂ α₃ = planarMoment3 m₂ m₃ m₁ α₂ α₃ α₁ := by
      unfold planarMoment3; congr 1; ext p; ring
    rw [hperm]
    linarith [planarMoment3_ge_of_sin12_zero (m₁ := m₂) (m₂ := m₃) (m₃ := m₁) (α₃ := α₁) hs₂₃]
  let X₁ : ℝ × ℝ → ℝ := fun p ↦ Real.cos α₁ * p.1 + Real.sin α₁ * p.2
  let X₂ : ℝ × ℝ → ℝ := fun p ↦ Real.cos α₂ * p.1 + Real.sin α₂ * p.2
  let X₃ : ℝ × ℝ → ℝ := fun p ↦ Real.cos α₃ * p.1 + Real.sin α₃ * p.2
  set I₁₂ : ℝ :=
    ∫ p : ℝ × ℝ, X₁ p ^ (2 * m₁ - 1) * X₂ p ^ (2 * m₂ - 1) * X₃ p ^ (2 * m₃) ∂stdGauss2
  set I₁₃ : ℝ :=
    ∫ p : ℝ × ℝ, X₁ p ^ (2 * m₁ - 1) * X₂ p ^ (2 * m₂) * X₃ p ^ (2 * m₃ - 1) ∂stdGauss2
  set I₂₃ : ℝ :=
    ∫ p : ℝ × ℝ, X₁ p ^ (2 * m₁) * X₂ p ^ (2 * m₂ - 1) * X₃ p ^ (2 * m₃ - 1) ∂stdGauss2
  have hd1 : HasDerivAt (fun t : ℝ ↦ planarMoment3 m₁ m₂ m₃ t α₂ α₃)
      (((2 * m₁ : ℕ) : ℝ) * ∫ p : ℝ × ℝ, (-Real.sin α₁ * p.1 + Real.cos α₁ * p.2) *
        (X₁ p ^ (2 * m₁ - 1) * X₂ p ^ (2 * m₂) * X₃ p ^ (2 * m₃)) ∂stdGauss2) α₁ := by
    have h0 := hasDerivAt_integral_trig_pow_mul (2 * m₁)
      (Real.cos α₂) (Real.sin α₂) (Real.cos α₃) (Real.sin α₃) (2 * m₂) (2 * m₃) α₁
    have hfun : (fun t : ℝ ↦ planarMoment3 m₁ m₂ m₃ t α₂ α₃) =
        fun t : ℝ ↦ ∫ p : ℝ × ℝ, (Real.cos t * p.1 + Real.sin t * p.2) ^ (2 * m₁) *
          ((Real.cos α₂ * p.1 + Real.sin α₂ * p.2) ^ (2 * m₂) *
          (Real.cos α₃ * p.1 + Real.sin α₃ * p.2) ^ (2 * m₃)) ∂stdGauss2 := by
      ext t; unfold planarMoment3; congr 1; ext p; ring
    rw [hfun]; convert h0 using 1
    rw [← integral_const_mul]; congr 1; ext p; simp only [X₁, X₂, X₃]; ring
  have hd2 : HasDerivAt (fun t : ℝ ↦ planarMoment3 m₁ m₂ m₃ α₁ t α₃)
      (((2 * m₂ : ℕ) : ℝ) * ∫ p : ℝ × ℝ, (-Real.sin α₂ * p.1 + Real.cos α₂ * p.2) *
        (X₁ p ^ (2 * m₁) * X₂ p ^ (2 * m₂ - 1) * X₃ p ^ (2 * m₃)) ∂stdGauss2) α₂ := by
    have h0 := hasDerivAt_integral_trig_pow_mul (2 * m₂)
      (Real.cos α₁) (Real.sin α₁) (Real.cos α₃) (Real.sin α₃) (2 * m₁) (2 * m₃) α₂
    have hfun : (fun t : ℝ ↦ planarMoment3 m₁ m₂ m₃ α₁ t α₃) =
        fun t : ℝ ↦ ∫ p : ℝ × ℝ, (Real.cos t * p.1 + Real.sin t * p.2) ^ (2 * m₂) *
          ((Real.cos α₁ * p.1 + Real.sin α₁ * p.2) ^ (2 * m₁) *
          (Real.cos α₃ * p.1 + Real.sin α₃ * p.2) ^ (2 * m₃)) ∂stdGauss2 := by
      ext t; unfold planarMoment3; congr 1; ext p; ring
    rw [hfun]; convert h0 using 1
    rw [← integral_const_mul]; congr 1; ext p; simp only [X₁, X₂, X₃]; ring
  have hmin1 : IsLocalMin (fun t : ℝ ↦ planarMoment3 m₁ m₂ m₃ t α₂ α₃) α₁ :=
    Filter.Eventually.of_forall fun t ↦ hmin t α₂ α₃
  have hmin2 : IsLocalMin (fun t : ℝ ↦ planarMoment3 m₁ m₂ m₃ α₁ t α₃) α₂ :=
    Filter.Eventually.of_forall fun t ↦ hmin α₁ t α₃
  have hzero1 : ∫ p : ℝ × ℝ, (-Real.sin α₁ * p.1 + Real.cos α₁ * p.2) *
      (X₁ p ^ (2 * m₁ - 1) * X₂ p ^ (2 * m₂) * X₃ p ^ (2 * m₃)) ∂stdGauss2 = 0 := by
    have hdz := hmin1.deriv_eq_zero; rw [hd1.deriv] at hdz
    exact (mul_eq_zero.mp hdz).resolve_left (by positivity)
  have hzero2 : ∫ p : ℝ × ℝ, (-Real.sin α₂ * p.1 + Real.cos α₂ * p.2) *
      (X₁ p ^ (2 * m₁) * X₂ p ^ (2 * m₂ - 1) * X₃ p ^ (2 * m₃)) ∂stdGauss2 = 0 := by
    have hdz := hmin2.deriv_eq_zero; rw [hd2.deriv] at hdz
    exact (mul_eq_zero.mp hdz).resolve_left (by positivity)
  have hdot_orth (u v : ℝ) : -Real.sin u * Real.cos v + Real.cos u * Real.sin v =
      Real.sin (v - u) := by rw [Real.sin_sub]; ring
  have hdot_self (u : ℝ) : -Real.sin u * Real.cos u + Real.cos u * Real.sin u = 0 := by ring
  have heq1 : (m₂ : ℝ) * s₁₂ * I₁₂ + (m₃ : ℝ) * s₁₃ * I₁₃ = 0 := by
    have hs := stein_lin3_stdGauss2 (-Real.sin α₁) (Real.cos α₁)
      (Real.cos α₁) (Real.sin α₁) (Real.cos α₂) (Real.sin α₂) (Real.cos α₃) (Real.sin α₃)
      (2 * m₁ - 1) (2 * m₂) (2 * m₃)
    rw [hdot_self, hdot_orth, hdot_orth] at hs
    change ∫ p : ℝ × ℝ, (-Real.sin α₁ * p.1 + Real.cos α₁ * p.2) *
      (X₁ p ^ (2 * m₁ - 1) * X₂ p ^ (2 * m₂) * X₃ p ^ (2 * m₃)) ∂stdGauss2 = _ at hs
    rw [hzero1] at hs
    change (0 : ℝ) = _ * 0 * _ + ((2 * m₂ : ℕ) : ℝ) * s₁₂ * I₁₂ +
      ((2 * m₃ : ℕ) : ℝ) * s₁₃ * I₁₃ at hs
    push_cast at hs; linarith
  have heq2 : -(m₁ : ℝ) * s₁₂ * I₁₂ + (m₃ : ℝ) * s₂₃ * I₂₃ = 0 := by
    have hs := stein_lin3_stdGauss2 (-Real.sin α₂) (Real.cos α₂)
      (Real.cos α₁) (Real.sin α₁) (Real.cos α₂) (Real.sin α₂) (Real.cos α₃) (Real.sin α₃)
      (2 * m₁) (2 * m₂ - 1) (2 * m₃)
    rw [hdot_orth, hdot_self, hdot_orth,
      show Real.sin (α₁ - α₂) = -s₁₂ by simp only [s₁₂]; rw [← Real.sin_neg, neg_sub]] at hs
    change ∫ p : ℝ × ℝ, (-Real.sin α₂ * p.1 + Real.cos α₂ * p.2) *
      (X₁ p ^ (2 * m₁) * X₂ p ^ (2 * m₂ - 1) * X₃ p ^ (2 * m₃)) ∂stdGauss2 = _ at hs
    rw [hzero2] at hs
    change (0 : ℝ) = ((2 * m₁ : ℕ) : ℝ) * (-s₁₂) * I₁₂ + _ * 0 * _ +
      ((2 * m₃ : ℕ) : ℝ) * s₂₃ * I₂₃ at hs
    push_cast at hs; linarith
  have hsyz_int : s₂₃ * I₂₃ - s₁₃ * I₁₃ + s₁₂ * I₁₂ = 0 := by
    have hsyz_pt (p : ℝ × ℝ) : s₂₃ * X₁ p - s₁₃ * X₂ p + s₁₂ * X₃ p = 0 := by
      simp only [s₁₂, s₁₃, s₂₃, X₁, X₂, X₃, Real.sin_sub]; ring
    have hpow (x : ℝ) {k : ℕ} (hk : k ≠ 0) : x * x ^ (2 * k - 1) = x ^ (2 * k) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hint12 : Integrable (fun p : ℝ × ℝ ↦
        s₁₂ * (X₁ p ^ (2 * m₁ - 1) * X₂ p ^ (2 * m₂ - 1) * X₃ p ^ (2 * m₃))) stdGauss2 :=
      (integrable_lin3_stdGauss2 (Real.cos α₁) (Real.sin α₁) (Real.cos α₂) (Real.sin α₂)
        (Real.cos α₃) (Real.sin α₃) (2 * m₁ - 1) (2 * m₂ - 1) (2 * m₃)).const_mul s₁₂
    have hint13 : Integrable (fun p : ℝ × ℝ ↦
        s₁₃ * (X₁ p ^ (2 * m₁ - 1) * X₂ p ^ (2 * m₂) * X₃ p ^ (2 * m₃ - 1))) stdGauss2 :=
      (integrable_lin3_stdGauss2 (Real.cos α₁) (Real.sin α₁) (Real.cos α₂) (Real.sin α₂)
        (Real.cos α₃) (Real.sin α₃) (2 * m₁ - 1) (2 * m₂) (2 * m₃ - 1)).const_mul s₁₃
    have hint23 : Integrable (fun p : ℝ × ℝ ↦
        s₂₃ * (X₁ p ^ (2 * m₁) * X₂ p ^ (2 * m₂ - 1) * X₃ p ^ (2 * m₃ - 1))) stdGauss2 :=
      (integrable_lin3_stdGauss2 (Real.cos α₁) (Real.sin α₁) (Real.cos α₂) (Real.sin α₂)
        (Real.cos α₃) (Real.sin α₃) (2 * m₁) (2 * m₂ - 1) (2 * m₃ - 1)).const_mul s₂₃
    have hzero : ∫ p : ℝ × ℝ,
        (s₂₃ * (X₁ p ^ (2 * m₁) * X₂ p ^ (2 * m₂ - 1) * X₃ p ^ (2 * m₃ - 1)) -
         s₁₃ * (X₁ p ^ (2 * m₁ - 1) * X₂ p ^ (2 * m₂) * X₃ p ^ (2 * m₃ - 1)) +
         s₁₂ * (X₁ p ^ (2 * m₁ - 1) * X₂ p ^ (2 * m₂ - 1) * X₃ p ^ (2 * m₃))) ∂stdGauss2 = 0 := by
      have hintegrand (p : ℝ × ℝ) :
          s₂₃ * (X₁ p ^ (2 * m₁) * X₂ p ^ (2 * m₂ - 1) * X₃ p ^ (2 * m₃ - 1)) -
          s₁₃ * (X₁ p ^ (2 * m₁ - 1) * X₂ p ^ (2 * m₂) * X₃ p ^ (2 * m₃ - 1)) +
          s₁₂ * (X₁ p ^ (2 * m₁ - 1) * X₂ p ^ (2 * m₂ - 1) * X₃ p ^ (2 * m₃)) = 0 := by
        rw [← hpow (X₁ p) hm₁, ← hpow (X₂ p) hm₂, ← hpow (X₃ p) hm₃]
        linear_combination (X₁ p ^ (2 * m₁ - 1) * X₂ p ^ (2 * m₂ - 1) * X₃ p ^ (2 * m₃ - 1)) *
          hsyz_pt p
      simp_rw [hintegrand]; exact integral_zero _ _
    have hsub : Integrable (fun p : ℝ × ℝ ↦
        s₂₃ * (X₁ p ^ (2 * m₁) * X₂ p ^ (2 * m₂ - 1) * X₃ p ^ (2 * m₃ - 1)) -
        s₁₃ * (X₁ p ^ (2 * m₁ - 1) * X₂ p ^ (2 * m₂) * X₃ p ^ (2 * m₃ - 1))) stdGauss2 :=
      hint23.sub hint13
    rw [integral_add hsub hint12, integral_sub hint23 hint13,
      integral_const_mul, integral_const_mul, integral_const_mul] at hzero
    exact hzero
  have hsum_pos : 0 < (m₁ : ℝ) + (m₂ : ℝ) + (m₃ : ℝ) := by positivity
  have hprod_zero : ((m₁ : ℝ) + (m₂ : ℝ) + (m₃ : ℝ)) * ((m₁ : ℝ) * (m₂ : ℝ) * s₁₂ * I₁₂) = 0 := by
    linear_combination ((m₁ : ℝ) * (m₂ : ℝ) * (m₃ : ℝ)) * hsyz_int +
      ((m₁ : ℝ) * (m₂ : ℝ)) * heq1 - ((m₁ : ℝ) * (m₂ : ℝ)) * heq2
  have hI₁₂ : I₁₂ = 0 := by
    have h1 := (mul_eq_zero.mp hprod_zero).resolve_left hsum_pos.ne'
    have hm12 : (m₁ : ℝ) * (m₂ : ℝ) * s₁₂ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hm₁) (Nat.cast_ne_zero.mpr hm₂)) hs₁₂
    exact (mul_eq_zero.mp h1).resolve_left hm12
  have hI₁₃ : I₁₃ = 0 := by
    rw [hI₁₂, mul_zero, zero_add] at heq1
    exact (mul_eq_zero.mp heq1).resolve_left (mul_ne_zero (Nat.cast_ne_zero.mpr hm₃) hs₁₃)
  have hred : planarMoment3 m₁ m₂ m₃ α₁ α₂ α₃ =
      ((2 * m₁ - 1 : ℕ) : ℝ) * planarMoment3 (m₁ - 1) m₂ m₃ α₁ α₂ α₃ := by
    have hstein := stein_lin3_stdGauss2 (Real.cos α₁) (Real.sin α₁)
      (Real.cos α₁) (Real.sin α₁) (Real.cos α₂) (Real.sin α₂) (Real.cos α₃) (Real.sin α₃)
      (2 * m₁ - 1) (2 * m₂) (2 * m₃)
    have hlhs : planarMoment3 m₁ m₂ m₃ α₁ α₂ α₃ =
        ∫ p : ℝ × ℝ, (Real.cos α₁ * p.1 + Real.sin α₁ * p.2) *
          ((Real.cos α₁ * p.1 + Real.sin α₁ * p.2) ^ (2 * m₁ - 1) *
           (Real.cos α₂ * p.1 + Real.sin α₂ * p.2) ^ (2 * m₂) *
           (Real.cos α₃ * p.1 + Real.sin α₃ * p.2) ^ (2 * m₃)) ∂stdGauss2 := by
      unfold planarMoment3; congr 1; ext p
      have hpow : (Real.cos α₁ * p.1 + Real.sin α₁ * p.2) *
          (Real.cos α₁ * p.1 + Real.sin α₁ * p.2) ^ (2 * m₁ - 1) =
          (Real.cos α₁ * p.1 + Real.sin α₁ * p.2) ^ (2 * m₁) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [← mul_assoc, ← mul_assoc, hpow]
    have hdot1 : Real.cos α₁ * Real.cos α₁ + Real.sin α₁ * Real.sin α₁ = 1 := by
      simpa [sq] using Real.cos_sq_add_sin_sq α₁
    have hsub : 2 * m₁ - 1 - 1 = 2 * (m₁ - 1) := by omega
    rw [hlhs, hstein, hdot1, mul_one, hsub]
    change ((2 * m₁ - 1 : ℕ) : ℝ) * planarMoment3 (m₁ - 1) m₂ m₃ α₁ α₂ α₃ +
      _ * I₁₂ + _ * I₁₃ = _
    rw [hI₁₂, hI₁₃, mul_zero, mul_zero, add_zero, add_zero]
  rw [hred]
  have hih := ih (m₁ - 1 + m₂ + m₃) (by omega) (m₁ - 1) m₂ m₃ rfl α₁ α₂ α₃
  have hfac : ((2 * m₁ - 1 : ℕ) : ℝ) * ((2 * (m₁ - 1) - 1 : ℕ)‼ : ℝ) =
      ((2 * m₁ - 1 : ℕ)‼ : ℝ) := by
    have hk : 2 * m₁ - 1 = 2 * (m₁ - 1) + 1 := by omega
    rw [hk, doubleFactorial_two_mul_add_one_eq (m₁ - 1)]; push_cast; rfl
  calc
    ((2 * m₁ - 1 : ℕ)‼ : ℝ) * ((2 * m₂ - 1 : ℕ)‼ : ℝ) * ((2 * m₃ - 1 : ℕ)‼ : ℝ)
        = ((2 * m₁ - 1 : ℕ) : ℝ) *
          (((2 * (m₁ - 1) - 1 : ℕ)‼ : ℝ) * ((2 * m₂ - 1 : ℕ)‼ : ℝ) *
            ((2 * m₃ - 1 : ℕ)‼ : ℝ)) := by rw [← hfac]; ring
    _ ≤ ((2 * m₁ - 1 : ℕ) : ℝ) * planarMoment3 (m₁ - 1) m₂ m₃ α₁ α₂ α₃ :=
          mul_le_mul_of_nonneg_left hih (by positivity)

/-! ### 5. Homogeneous Planar Scaling and Explicit Cholesky Factorizations -/

private theorem exists_polar_coords (a b : ℝ) :
    ∃ θ : ℝ, a = √(a ^ 2 + b ^ 2) * Real.cos θ ∧ b = √(a ^ 2 + b ^ 2) * Real.sin θ := by
  by_cases h0 : a ^ 2 + b ^ 2 = 0
  · exact ⟨0, by simp [show a = 0 by nlinarith, show b = 0 by nlinarith],
      by simp [show a = 0 by nlinarith, show b = 0 by nlinarith]⟩
  · have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    set r : ℝ := √(a ^ 2 + b ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
    have hunit : (a / r) ^ 2 + (b / r) ^ 2 = 1 := by field_simp [hr_pos.ne']; linarith
    have ha_le : -1 ≤ a / r ∧ a / r ≤ 1 := by
      have hsq : (a / r) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (b / r)]
      exact ⟨by nlinarith, by nlinarith⟩
    let ψ : ℝ := Real.arccos (a / r)
    have hcosψ : Real.cos ψ = a / r := Real.cos_arccos ha_le.1 ha_le.2
    have hsinψ : Real.sin ψ = |b / r| := by
      rw [Real.sin_arccos, show 1 - (a / r) ^ 2 = (b / r) ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    by_cases hb : 0 ≤ b
    · exact ⟨ψ, by rw [hcosψ, mul_div_cancel₀ _ hr_pos.ne'],
        by rw [hsinψ, abs_of_nonneg (div_nonneg hb hr_pos.le), mul_div_cancel₀ _ hr_pos.ne']⟩
    · refine ⟨-ψ, by rw [Real.cos_neg, hcosψ, mul_div_cancel₀ _ hr_pos.ne'], ?_⟩
      rw [Real.sin_neg, hsinψ, abs_of_neg (div_neg_of_neg_of_pos (lt_of_not_ge hb) hr_pos)]
      field_simp [hr_pos.ne']

private theorem lin_pow_two_mul_polar (a b : ℝ) (m : ℕ) {θ : ℝ}
    (ha : a = √(a ^ 2 + b ^ 2) * Real.cos θ) (hb : b = √(a ^ 2 + b ^ 2) * Real.sin θ)
    (p : ℝ × ℝ) :
    (a * p.1 + b * p.2) ^ (2 * m) =
      (a ^ 2 + b ^ 2) ^ m * (Real.cos θ * p.1 + Real.sin θ * p.2) ^ (2 * m) := by
  have hlin : a * p.1 + b * p.2 = √(a ^ 2 + b ^ 2) * (Real.cos θ * p.1 + Real.sin θ * p.2) := by
    calc
      a * p.1 + b * p.2
          = (√(a ^ 2 + b ^ 2) * Real.cos θ) * p.1 + (√(a ^ 2 + b ^ 2) * Real.sin θ) * p.2 := by
            rw [← ha, ← hb]
      _ = √(a ^ 2 + b ^ 2) * (Real.cos θ * p.1 + Real.sin θ * p.2) := by ring
  rw [hlin, mul_pow, show √(a ^ 2 + b ^ 2) ^ (2 * m) = (a ^ 2 + b ^ 2) ^ m by
    rw [pow_mul, Real.sq_sqrt (by positivity)]]

private theorem integral_lin_pow_two_mul_stdGauss2 (a b : ℝ) (m : ℕ) :
    ∫ p : ℝ × ℝ, (a * p.1 + b * p.2) ^ (2 * m) ∂stdGauss2 =
      (a ^ 2 + b ^ 2) ^ m * ((2 * m - 1 : ℕ)‼ : ℝ) := by
  obtain ⟨θ, ha, hb⟩ := exists_polar_coords a b
  simp_rw [lin_pow_two_mul_polar a b m ha hb]
  rw [integral_const_mul, integral_trig_pow_two_mul_stdGauss2]

private theorem integral_lin_two_ge_prod_stdGauss2 (a₁ b₁ a₂ b₂ : ℝ) (m₁ m₂ : ℕ) :
    ((a₁ ^ 2 + b₁ ^ 2) ^ m₁ * ((2 * m₁ - 1 : ℕ)‼ : ℝ)) *
      ((a₂ ^ 2 + b₂ ^ 2) ^ m₂ * ((2 * m₂ - 1 : ℕ)‼ : ℝ)) ≤
    ∫ p : ℝ × ℝ, (a₁ * p.1 + b₁ * p.2) ^ (2 * m₁) *
      (a₂ * p.1 + b₂ * p.2) ^ (2 * m₂) ∂stdGauss2 := by
  obtain ⟨θ₁, ha₁, hb₁⟩ := exists_polar_coords a₁ b₁
  obtain ⟨θ₂, ha₂, hb₂⟩ := exists_polar_coords a₂ b₂
  have hpt (p : ℝ × ℝ) :
      (a₁ * p.1 + b₁ * p.2) ^ (2 * m₁) * (a₂ * p.1 + b₂ * p.2) ^ (2 * m₂) =
      ((a₁ ^ 2 + b₁ ^ 2) ^ m₁ * (a₂ ^ 2 + b₂ ^ 2) ^ m₂) *
      ((Real.cos θ₁ * p.1 + Real.sin θ₁ * p.2) ^ (2 * m₁) *
       (Real.cos θ₂ * p.1 + Real.sin θ₂ * p.2) ^ (2 * m₂)) := by
    rw [lin_pow_two_mul_polar a₁ b₁ m₁ ha₁ hb₁ p, lin_pow_two_mul_polar a₂ b₂ m₂ ha₂ hb₂ p]; ring
  simp_rw [hpt]
  rw [integral_const_mul]
  have hbase := integral_trig_two_ge_prod_stdGauss2 m₁ m₂ θ₁ θ₂
  have hnn : 0 ≤ (a₁ ^ 2 + b₁ ^ 2) ^ m₁ * (a₂ ^ 2 + b₂ ^ 2) ^ m₂ := by positivity
  calc
    ((a₁ ^ 2 + b₁ ^ 2) ^ m₁ * ((2 * m₁ - 1 : ℕ)‼ : ℝ)) *
        ((a₂ ^ 2 + b₂ ^ 2) ^ m₂ * ((2 * m₂ - 1 : ℕ)‼ : ℝ))
        = ((a₁ ^ 2 + b₁ ^ 2) ^ m₁ * (a₂ ^ 2 + b₂ ^ 2) ^ m₂) *
          (((2 * m₁ - 1 : ℕ)‼ : ℝ) * ((2 * m₂ - 1 : ℕ)‼ : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbase hnn

private theorem integral_lin_three_ge_prod_stdGauss2 (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (m₁ m₂ m₃ : ℕ) :
    ((a₁ ^ 2 + b₁ ^ 2) ^ m₁ * ((2 * m₁ - 1 : ℕ)‼ : ℝ)) *
      ((a₂ ^ 2 + b₂ ^ 2) ^ m₂ * ((2 * m₂ - 1 : ℕ)‼ : ℝ)) *
      ((a₃ ^ 2 + b₃ ^ 2) ^ m₃ * ((2 * m₃ - 1 : ℕ)‼ : ℝ)) ≤
    ∫ p : ℝ × ℝ, (a₁ * p.1 + b₁ * p.2) ^ (2 * m₁) *
      (a₂ * p.1 + b₂ * p.2) ^ (2 * m₂) * (a₃ * p.1 + b₃ * p.2) ^ (2 * m₃) ∂stdGauss2 := by
  obtain ⟨θ₁, ha₁, hb₁⟩ := exists_polar_coords a₁ b₁
  obtain ⟨θ₂, ha₂, hb₂⟩ := exists_polar_coords a₂ b₂
  obtain ⟨θ₃, ha₃, hb₃⟩ := exists_polar_coords a₃ b₃
  have hpt (p : ℝ × ℝ) :
      (a₁ * p.1 + b₁ * p.2) ^ (2 * m₁) * (a₂ * p.1 + b₂ * p.2) ^ (2 * m₂) *
      (a₃ * p.1 + b₃ * p.2) ^ (2 * m₃) =
      ((a₁ ^ 2 + b₁ ^ 2) ^ m₁ * (a₂ ^ 2 + b₂ ^ 2) ^ m₂ * (a₃ ^ 2 + b₃ ^ 2) ^ m₃) *
      ((Real.cos θ₁ * p.1 + Real.sin θ₁ * p.2) ^ (2 * m₁) *
       (Real.cos θ₂ * p.1 + Real.sin θ₂ * p.2) ^ (2 * m₂) *
       (Real.cos θ₃ * p.1 + Real.sin θ₃ * p.2) ^ (2 * m₃)) := by
    rw [lin_pow_two_mul_polar a₁ b₁ m₁ ha₁ hb₁ p, lin_pow_two_mul_polar a₂ b₂ m₂ ha₂ hb₂ p,
      lin_pow_two_mul_polar a₃ b₃ m₃ ha₃ hb₃ p]; ring
  simp_rw [hpt]
  rw [integral_const_mul]
  have hbase := planarMoment3_ge_prod m₁ m₂ m₃ θ₁ θ₂ θ₃
  have hnn : 0 ≤ (a₁ ^ 2 + b₁ ^ 2) ^ m₁ * (a₂ ^ 2 + b₂ ^ 2) ^ m₂ * (a₃ ^ 2 + b₃ ^ 2) ^ m₃ := by
    positivity
  calc
    ((a₁ ^ 2 + b₁ ^ 2) ^ m₁ * ((2 * m₁ - 1 : ℕ)‼ : ℝ)) *
        ((a₂ ^ 2 + b₂ ^ 2) ^ m₂ * ((2 * m₂ - 1 : ℕ)‼ : ℝ)) *
        ((a₃ ^ 2 + b₃ ^ 2) ^ m₃ * ((2 * m₃ - 1 : ℕ)‼ : ℝ))
        = ((a₁ ^ 2 + b₁ ^ 2) ^ m₁ * (a₂ ^ 2 + b₂ ^ 2) ^ m₂ * (a₃ ^ 2 + b₃ ^ 2) ^ m₃) *
          (((2 * m₁ - 1 : ℕ)‼ : ℝ) * ((2 * m₂ - 1 : ℕ)‼ : ℝ) * ((2 * m₃ - 1 : ℕ)‼ : ℝ)) := by
          ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbase hnn

private theorem sq_le_mul_of_quad_nonneg {A B C : ℝ}
    (h : ∀ x y : ℝ, 0 ≤ A * x ^ 2 + 2 * B * x * y + C * y ^ 2) :
    B ^ 2 ≤ A * C := by
  have hA : 0 ≤ A := by simpa using h 1 0
  by_cases hA0 : A = 0
  · subst hA0
    have hB : B = 0 := by
      by_contra hB
      have h1 := h (-(C + 1) / (2 * B)) 1
      have hcalc : 0 * (-(C + 1) / (2 * B)) ^ 2 + 2 * B * (-(C + 1) / (2 * B)) * 1 + C * 1 ^ 2 =
          -1 := by field_simp [hB]; ring
      linarith
    simp [hB]
  · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    nlinarith [h (-B) A]

private theorem exists_cholesky2 {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) :
    ∃ L₀₀ L₁₀ L₁₁ : ℝ,
      L₀₀ ^ 2 = S 0 0 ∧ L₀₀ * L₁₀ = S 0 1 ∧ L₁₀ ^ 2 + L₁₁ ^ 2 = S 1 1 := by
  have hsym : S 1 0 = S 0 1 := by simpa using congrFun (congrFun hS.isHermitian.eq 0) 1
  have hquad (x y : ℝ) : 0 ≤ S 0 0 * x ^ 2 + 2 * S 0 1 * x * y + S 1 1 * y ^ 2 := by
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS).2 ![x, y]
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, hsym] at hq
    linarith
  have h00 : 0 ≤ S 0 0 := by simpa using hquad 1 0
  have h11 : 0 ≤ S 1 1 := by simpa using hquad 0 1
  have hcs : S 0 1 ^ 2 ≤ S 0 0 * S 1 1 := sq_le_mul_of_quad_nonneg hquad
  let L₀₀ : ℝ := √(S 0 0)
  let L₁₀ : ℝ := S 0 1 / L₀₀
  have hL00 : L₀₀ ^ 2 = S 0 0 := Real.sq_sqrt h00
  have hL01 : L₀₀ * L₁₀ = S 0 1 := by
    by_cases h0 : S 0 0 = 0
    · have hS01 : S 0 1 = 0 := by rw [h0, zero_mul] at hcs; nlinarith
      simp [L₀₀, L₁₀, h0, hS01]
    · simp [L₁₀, mul_div_cancel₀ _ (fun hz : L₀₀ = 0 ↦ h0 (by rw [← hL00, hz]; norm_num))]
  have hrem : 0 ≤ S 1 1 - L₁₀ ^ 2 := by
    by_cases h0 : S 0 0 = 0
    · simp [L₀₀, L₁₀, h0, h11]
    · have hpos : 0 < S 0 0 := lt_of_le_of_ne h00 (Ne.symm h0)
      rw [show L₁₀ ^ 2 = S 0 1 ^ 2 / S 0 0 by simp only [L₁₀, div_pow, hL00],
        sub_nonneg, div_le_iff₀ hpos]
      linarith
  exact ⟨L₀₀, L₁₀, √(S 1 1 - L₁₀ ^ 2), hL00, hL01, by rw [Real.sq_sqrt hrem]; ring⟩

private theorem exists_cholesky3 {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosSemidef) :
    ∃ L₀₀ L₁₀ L₁₁ L₂₀ L₂₁ L₂₂ : ℝ,
      L₀₀ ^ 2 = S 0 0 ∧ L₀₀ * L₁₀ = S 0 1 ∧ L₁₀ ^ 2 + L₁₁ ^ 2 = S 1 1 ∧
      L₀₀ * L₂₀ = S 0 2 ∧ L₁₀ * L₂₀ + L₁₁ * L₂₁ = S 1 2 ∧
      L₂₀ ^ 2 + L₂₁ ^ 2 + L₂₂ ^ 2 = S 2 2 := by
  have hsym (i j : Fin 3) : S j i = S i j := by
    simpa using congrFun (congrFun hS.isHermitian.eq i) j
  have hquad3 (x y z : ℝ) :
      0 ≤ S 0 0 * x ^ 2 + S 1 1 * y ^ 2 + S 2 2 * z ^ 2 +
        2 * S 0 1 * x * y + 2 * S 0 2 * x * z + 2 * S 1 2 * y * z := by
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS).2 ![x, y, z]
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      hsym 0 1, hsym 0 2, hsym 1 2] at hq
    linarith
  have h00 : 0 ≤ S 0 0 := by linarith [hquad3 1 0 0]
  have hcs01 : S 0 1 ^ 2 ≤ S 0 0 * S 1 1 :=
    sq_le_mul_of_quad_nonneg fun x y ↦ by linarith [hquad3 x y 0]
  have hcs02 : S 0 2 ^ 2 ≤ S 0 0 * S 2 2 :=
    sq_le_mul_of_quad_nonneg fun x z ↦ by linarith [hquad3 x 0 z]
  let L₀₀ : ℝ := √(S 0 0)
  let L₁₀ : ℝ := S 0 1 / L₀₀
  let L₂₀ : ℝ := S 0 2 / L₀₀
  have hL00 : L₀₀ ^ 2 = S 0 0 := Real.sq_sqrt h00
  have hL01 : L₀₀ * L₁₀ = S 0 1 := by
    by_cases h0 : S 0 0 = 0
    · have hS01 : S 0 1 = 0 := by rw [h0, zero_mul] at hcs01; nlinarith
      simp [L₀₀, L₁₀, h0, hS01]
    · simp [L₁₀, mul_div_cancel₀ _ (fun hz : L₀₀ = 0 ↦ h0 (by rw [← hL00, hz]; norm_num))]
  have hL02 : L₀₀ * L₂₀ = S 0 2 := by
    by_cases h0 : S 0 0 = 0
    · have hS02 : S 0 2 = 0 := by rw [h0, zero_mul] at hcs02; nlinarith
      simp [L₀₀, L₂₀, h0, hS02]
    · simp [L₂₀, mul_div_cancel₀ _ (fun hz : L₀₀ = 0 ↦ h0 (by rw [← hL00, hz]; norm_num))]
  have hschur (y z : ℝ) :
      0 ≤ (S 1 1 - L₁₀ ^ 2) * y ^ 2 + 2 * (S 1 2 - L₁₀ * L₂₀) * y * z +
        (S 2 2 - L₂₀ ^ 2) * z ^ 2 := by
    have hx := hquad3 (-(L₁₀ * y + L₂₀ * z) / L₀₀) y z
    have hcancel : L₀₀ * (-(L₁₀ * y + L₂₀ * z) / L₀₀) + L₁₀ * y + L₂₀ * z = 0 := by
      by_cases h0 : L₀₀ = 0
      · simp [L₁₀, L₂₀, h0]
      · field_simp [h0]; ring
    have hsplit :
        S 0 0 * (-(L₁₀ * y + L₂₀ * z) / L₀₀) ^ 2 + S 1 1 * y ^ 2 + S 2 2 * z ^ 2 +
          2 * S 0 1 * (-(L₁₀ * y + L₂₀ * z) / L₀₀) * y +
          2 * S 0 2 * (-(L₁₀ * y + L₂₀ * z) / L₀₀) * z + 2 * S 1 2 * y * z =
        (L₀₀ * (-(L₁₀ * y + L₂₀ * z) / L₀₀) + L₁₀ * y + L₂₀ * z) ^ 2 +
          (S 1 1 - L₁₀ ^ 2) * y ^ 2 + 2 * (S 1 2 - L₁₀ * L₂₀) * y * z +
          (S 2 2 - L₂₀ ^ 2) * z ^ 2 := by
      rw [← hL00, ← hL01, ← hL02]; ring
    rw [hsplit, hcancel] at hx; linarith
  have hrem1 : 0 ≤ S 1 1 - L₁₀ ^ 2 := by linarith [hschur 1 0]
  have hrem20 : 0 ≤ S 2 2 - L₂₀ ^ 2 := by linarith [hschur 0 1]
  have hcs12 : (S 1 2 - L₁₀ * L₂₀) ^ 2 ≤ (S 1 1 - L₁₀ ^ 2) * (S 2 2 - L₂₀ ^ 2) :=
    sq_le_mul_of_quad_nonneg hschur
  let L₁₁ : ℝ := √(S 1 1 - L₁₀ ^ 2)
  let L₂₁ : ℝ := (S 1 2 - L₁₀ * L₂₀) / L₁₁
  have hL11 : L₁₁ ^ 2 = S 1 1 - L₁₀ ^ 2 := Real.sq_sqrt hrem1
  have hL12 : L₁₁ * L₂₁ = S 1 2 - L₁₀ * L₂₀ := by
    by_cases h0 : S 1 1 - L₁₀ ^ 2 = 0
    · have hS12 : S 1 2 - L₁₀ * L₂₀ = 0 := by rw [h0, zero_mul] at hcs12; nlinarith
      simp [L₁₁, L₂₁, h0, hS12]
    · simp [L₂₁, mul_div_cancel₀ _ (fun hz : L₁₁ = 0 ↦ h0 (by rw [← hL11, hz]; norm_num))]
  have hrem2 : 0 ≤ S 2 2 - L₂₀ ^ 2 - L₂₁ ^ 2 := by
    by_cases h0 : S 1 1 - L₁₀ ^ 2 = 0
    · simp [L₁₁, L₂₁, h0, hrem20]
    · have hpos : 0 < S 1 1 - L₁₀ ^ 2 := lt_of_le_of_ne hrem1 (Ne.symm h0)
      rw [show L₂₁ ^ 2 = (S 1 2 - L₁₀ * L₂₀) ^ 2 / (S 1 1 - L₁₀ ^ 2) by
        simp only [L₂₁, div_pow, hL11], sub_nonneg, div_le_iff₀ hpos]
      linarith
  exact ⟨L₀₀, L₁₀, L₁₁, L₂₀, L₂₁, √(S 2 2 - L₂₀ ^ 2 - L₂₁ ^ 2),
    hL00, hL01, by linarith, hL02, by linarith, by rw [Real.sq_sqrt hrem2]; ring⟩

/-! ### 6. Two-Dimensional and Three-Dimensional Strong Gaussian Product Inequalities -/

private theorem integral_eval_pow_two_mul_multivariateGaussian {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (i : Fin n) (m : ℕ) :
    ∫ x, (x i) ^ (2 * m) ∂multivariateGaussian 0 S =
      (S i i) ^ m * ((2 * m - 1 : ℕ)‼ : ℝ) := by
  have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i)
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
    (EuclideanSpace.proj i).continuous.measurable
  have h1 : ∫ x, (x i) ^ (2 * m) ∂multivariateGaussian 0 S =
      ∫ y, y ^ (2 * m) ∂gaussianReal 0 (S i i).toNNReal := by
    have hi := integral_map (μ := multivariateGaussian 0 S) hmeas.aemeasurable
      (f := fun y : ℝ ↦ y ^ (2 * m)) (by fun_prop)
    simpa [hmp.map_eq] using hi.symm
  rw [h1]
  have hmom := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 (S i i).toNNReal m
  simpa [Real.coe_toNNReal _ hS.diag_nonneg] using hmom

private theorem map_eq_multivariateGaussian_zero {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : HasGaussianLaw X P)
    (hmean : ∫ ω, X ω ∂P = 0) :
    P.map X = multivariateGaussian 0 (TauCeti.covMatrix (P.map X)) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have : IsGaussian (P.map X) := hX.isGaussian_map
  have hmem : MemLp id 2 (P.map X) := (IsGaussian.hasGaussianLaw_id (μ := P.map X)).memLp_two
  have hS : (TauCeti.covMatrix (P.map X)).PosSemidef :=
    TauCeti.posSemidef_covMatrix (P.map X) hmem
  refine IsGaussian.ext ?_ ?_
  · rw [integral_id_multivariateGaussian', integral_map hX.aemeasurable aestronglyMeasurable_id]
    exact hmean
  · ext x y
    rw [TauCeti.covarianceBilin_eq_covMatrix (P.map X) hmem x y,
      covarianceBilin_multivariateGaussian hS x y]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    exact dotProduct_comm _ _

/-- **Strong two-dimensional Gaussian product inequality** for centered bivariate Gaussian
measures: for any positive semidefinite `S : Matrix (Fin 2) (Fin 2) ℝ` and any `m₁ m₂ : ℕ`,
`(∫ x, (x 0)^(2m₁)) * (∫ x, (x 1)^(2m₂)) ≤ ∫ x, (x 0)^(2m₁) * (x 1)^(2m₂)`. -/
theorem integral_pow_two_mul_two_ge_prod_multivariateGaussian
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) (m₁ m₂ : ℕ) :
    (∫ x, (x 0) ^ (2 * m₁) ∂multivariateGaussian 0 S) *
      (∫ x, (x 1) ^ (2 * m₂) ∂multivariateGaussian 0 S) ≤
    ∫ x, (x 0) ^ (2 * m₁) * (x 1) ^ (2 * m₂) ∂multivariateGaussian 0 S := by
  obtain ⟨L₀₀, L₁₀, L₁₁, h00, h01, h11⟩ := exists_cholesky2 hS
  have hsym : S 1 0 = S 0 1 := by simpa using congrFun (congrFun hS.isHermitian.eq 0) 1
  let T : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ WithLp.toLp 2 ![L₀₀ * p.1, L₁₀ * p.1 + L₁₁ * p.2]
  have hT_cont : Continuous T := by
    refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)).comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i <;> fun_prop
  have hlaw : multivariateGaussian 0 S = stdGauss2.map T := by
    refine Measure.ext_of_charFun ?_
    ext t
    rw [charFun_multivariateGaussian hS t, charFun_apply,
      integral_map hT_cont.measurable.aemeasurable (by fun_prop)]
    have hinner (p : ℝ × ℝ) :
        ⟪T p, t⟫ = (L₀₀ * t 0 + L₁₀ * t 1) * p.1 + (L₁₁ * t 1) * p.2 := by
      simp only [T, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    simp_rw [hinner]
    rw [integral_cexp_lin_stdGauss2]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    congr 4
    simp only [dotProduct, mulVec, Fin.sum_univ_two, hsym, ← h00, ← h01, ← h11]
    ring
  rw [integral_eval_pow_two_mul_multivariateGaussian hS 0 m₁,
    integral_eval_pow_two_mul_multivariateGaussian hS 1 m₂,
    hlaw, integral_map hT_cont.measurable.aemeasurable (by fun_prop),
    show S 0 0 = L₀₀ ^ 2 + 0 ^ 2 by linarith, ← h11]
  simpa [T] using integral_lin_two_ge_prod_stdGauss2 L₀₀ 0 L₁₀ L₁₁ m₁ m₂

/-- **Strong two-dimensional Gaussian product inequality** for any centered `Fin 2` Gaussian
random vector `X : Ω → EuclideanSpace ℝ (Fin 2)`. -/
theorem HasGaussianLaw.integral_pow_two_mul_two_ge_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin 2)} (hX : HasGaussianLaw X P)
    (hmean : ∫ ω, X ω ∂P = 0) (m₁ m₂ : ℕ) :
    (∫ ω, (X ω 0) ^ (2 * m₁) ∂P) * (∫ ω, (X ω 1) ^ (2 * m₂) ∂P) ≤
      ∫ ω, (X ω 0) ^ (2 * m₁) * (X ω 1) ^ (2 * m₂) ∂P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have : IsGaussian (P.map X) := hX.isGaussian_map
  have hS : (TauCeti.covMatrix (P.map X)).PosSemidef :=
    TauCeti.posSemidef_covMatrix (P.map X) (IsGaussian.hasGaussianLaw_id (μ := P.map X)).memLp_two
  have hlaw := map_eq_multivariateGaussian_zero hX hmean
  have hpush (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : Continuous f) :
      ∫ ω, f (X ω) ∂P = ∫ x, f x ∂multivariateGaussian 0 (TauCeti.covMatrix (P.map X)) := by
    rw [← hlaw, integral_map hX.aemeasurable hf.aestronglyMeasurable]
  rw [hpush (fun x ↦ (x 0) ^ (2 * m₁)) (by fun_prop),
    hpush (fun x ↦ (x 1) ^ (2 * m₂)) (by fun_prop),
    hpush (fun x ↦ (x 0) ^ (2 * m₁) * (x 1) ^ (2 * m₂)) (by fun_prop)]
  exact integral_pow_two_mul_two_ge_prod_multivariateGaussian hS m₁ m₂

/-- **Strong three-dimensional Gaussian product inequality** for centered trivariate Gaussian
measures: for any positive semidefinite `S : Matrix (Fin 3) (Fin 3) ℝ` and any `m₁ m₂ m₃ : ℕ`,
`(∫ x, (x 0)^(2m₁)) * (∫ x, (x 1)^(2m₂)) * (∫ x, (x 2)^(2m₃)) ≤
  ∫ x, (x 0)^(2m₁) * (x 1)^(2m₂) * (x 2)^(2m₃)`. -/
theorem integral_pow_two_mul_three_ge_prod_multivariateGaussian
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosSemidef) (m₁ m₂ m₃ : ℕ) :
    (∫ x, (x 0) ^ (2 * m₁) ∂multivariateGaussian 0 S) *
      (∫ x, (x 1) ^ (2 * m₂) ∂multivariateGaussian 0 S) *
      (∫ x, (x 2) ^ (2 * m₃) ∂multivariateGaussian 0 S) ≤
    ∫ x, (x 0) ^ (2 * m₁) * (x 1) ^ (2 * m₂) * (x 2) ^ (2 * m₃)
      ∂multivariateGaussian 0 S := by
  obtain ⟨L₀₀, L₁₀, L₁₁, L₂₀, L₂₁, L₂₂, h00, h01, h11, h02, h12, h22⟩ := exists_cholesky3 hS
  have hsym (i j : Fin 3) : S j i = S i j := by
    simpa using congrFun (congrFun hS.isHermitian.eq i) j
  let T : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun q ↦ WithLp.toLp 2
      ![L₀₀ * q.1.1, L₁₀ * q.1.1 + L₁₁ * q.1.2, L₂₀ * q.1.1 + L₂₁ * q.1.2 + L₂₂ * q.2]
  have hT_cont : Continuous T := by
    refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 3 ↦ ℝ)).comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i <;> fun_prop
  have hlaw : multivariateGaussian 0 S = stdGauss3.map T := by
    refine Measure.ext_of_charFun ?_
    ext t
    rw [charFun_multivariateGaussian hS t, charFun_apply,
      integral_map hT_cont.measurable.aemeasurable (by fun_prop)]
    have hinner (q : (ℝ × ℝ) × ℝ) :
        ⟪T q, t⟫ =
          (L₀₀ * t 0 + L₁₀ * t 1 + L₂₀ * t 2) * q.1.1 +
          (L₁₁ * t 1 + L₂₁ * t 2) * q.1.2 + (L₂₂ * t 2) * q.2 := by
      simp only [T, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    simp_rw [hinner]
    rw [integral_cexp_lin_stdGauss3]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    congr 4
    simp only [dotProduct, mulVec, Fin.sum_univ_three, hsym 0 1, hsym 0 2, hsym 1 2,
      ← h00, ← h01, ← h11, ← h02, ← h12, ← h22]
    ring
  let Z₁ : ℝ × ℝ → ℝ := fun p ↦ L₀₀ * p.1 + 0 * p.2
  let Z₂ : ℝ × ℝ → ℝ := fun p ↦ L₁₀ * p.1 + L₁₁ * p.2
  let Z₃ : ℝ × ℝ → ℝ := fun p ↦ L₂₀ * p.1 + L₂₁ * p.2
  have hM1 : ∫ x, (x 0) ^ (2 * m₁) ∂multivariateGaussian 0 S =
      (L₀₀ ^ 2 + 0 ^ 2) ^ m₁ * ((2 * m₁ - 1 : ℕ)‼ : ℝ) := by
    rw [integral_eval_pow_two_mul_multivariateGaussian hS 0 m₁, ← h00]; simp
  have hM2 : ∫ x, (x 1) ^ (2 * m₂) ∂multivariateGaussian 0 S =
      (L₁₀ ^ 2 + L₁₁ ^ 2) ^ m₂ * ((2 * m₂ - 1 : ℕ)‼ : ℝ) := by
    rw [integral_eval_pow_two_mul_multivariateGaussian hS 1 m₂, ← h11]
  have hexp3 (r₁ r₂ : ℕ) :
      ∫ q : (ℝ × ℝ) × ℝ,
          Z₁ q.1 ^ (2 * r₁) * Z₂ q.1 ^ (2 * r₂) * (Z₃ q.1 + L₂₂ * q.2) ^ (2 * m₃) ∂stdGauss3 =
      ∑ j ∈ range (2 * m₃ + 1),
        ((2 * m₃).choose j : ℝ) * L₂₂ ^ (2 * m₃ - j) *
        (∫ p : ℝ × ℝ, Z₁ p ^ (2 * r₁) * Z₂ p ^ (2 * r₂) * Z₃ p ^ j ∂stdGauss2) *
        (∫ w : ℝ, w ^ (2 * m₃ - j) ∂stdGauss1) := by
    have hpt (q : (ℝ × ℝ) × ℝ) :
        Z₁ q.1 ^ (2 * r₁) * Z₂ q.1 ^ (2 * r₂) * (Z₃ q.1 + L₂₂ * q.2) ^ (2 * m₃) =
        ∑ j ∈ range (2 * m₃ + 1),
          (((2 * m₃).choose j : ℝ) * L₂₂ ^ (2 * m₃ - j)) *
          ((Z₁ q.1 ^ (2 * r₁) * Z₂ q.1 ^ (2 * r₂) * Z₃ q.1 ^ j) * q.2 ^ (2 * m₃ - j)) := by
      rw [add_pow (Z₃ q.1) (L₂₂ * q.2), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow]; ring
    simp_rw [hpt]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul]
      have hpm := integral_prod_mul (L := ℝ) (μ := stdGauss2) (ν := stdGauss1)
        (fun p : ℝ × ℝ ↦ Z₁ p ^ (2 * r₁) * Z₂ p ^ (2 * r₂) * Z₃ p ^ j)
        (fun w : ℝ ↦ w ^ (2 * m₃ - j))
      change _ * (∫ q : (ℝ × ℝ) × ℝ,
        (Z₁ q.1 ^ (2 * r₁) * Z₂ q.1 ^ (2 * r₂) * Z₃ q.1 ^ j) * q.2 ^ (2 * m₃ - j)
          ∂stdGauss2.prod stdGauss1) = _
      rw [hpm]; ring
    · intro j _
      exact ((integrable_lin3_stdGauss2 L₀₀ 0 L₁₀ L₁₁ L₂₀ L₂₁ (2 * r₁) (2 * r₂) j).mul_prod
        (integrable_pow_stdGauss1 _)).const_mul _
  have hM3 : ∫ x, (x 2) ^ (2 * m₃) ∂multivariateGaussian 0 S =
      ∑ j ∈ range (2 * m₃ + 1),
        ((2 * m₃).choose j : ℝ) * L₂₂ ^ (2 * m₃ - j) *
        (∫ p : ℝ × ℝ, Z₃ p ^ j ∂stdGauss2) * (∫ w : ℝ, w ^ (2 * m₃ - j) ∂stdGauss1) := by
    rw [hlaw, integral_map hT_cont.measurable.aemeasurable (by fun_prop)]
    have h0 := hexp3 0 0
    simp only [mul_zero, pow_zero, one_mul] at h0
    simpa [T, Z₃] using h0
  have hRHS : ∫ x, (x 0) ^ (2 * m₁) * (x 1) ^ (2 * m₂) * (x 2) ^ (2 * m₃)
        ∂multivariateGaussian 0 S =
      ∑ j ∈ range (2 * m₃ + 1),
        ((2 * m₃).choose j : ℝ) * L₂₂ ^ (2 * m₃ - j) *
        (∫ p : ℝ × ℝ, Z₁ p ^ (2 * m₁) * Z₂ p ^ (2 * m₂) * Z₃ p ^ j ∂stdGauss2) *
        (∫ w : ℝ, w ^ (2 * m₃ - j) ∂stdGauss1) := by
    rw [hlaw, integral_map hT_cont.measurable.aemeasurable (by fun_prop)]
    simpa [T, Z₁, Z₂, Z₃] using hexp3 m₁ m₂
  rw [hM1, hM2, hM3, hRHS, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjle : j ≤ 2 * m₃ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by ring
    have hrem : 2 * m₃ - 2 * k = 2 * (m₃ - k) := by omega
    rw [h2k, hrem, integral_pow_two_mul_stdGauss1 (m₃ - k),
      integral_lin_pow_two_mul_stdGauss2 L₂₀ L₂₁ k]
    have h3 := integral_lin_three_ge_prod_stdGauss2 L₀₀ 0 L₁₀ L₁₁ L₂₀ L₂₁ m₁ m₂ k
    have hL22 : 0 ≤ L₂₂ ^ (2 * (m₃ - k)) := by rw [pow_mul]; positivity
    have hcoeff : 0 ≤ ((2 * m₃).choose (2 * k) : ℝ) * L₂₂ ^ (2 * (m₃ - k)) := by positivity
    have hw : 0 ≤ ((2 * (m₃ - k) - 1 : ℕ)‼ : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hcoeff) hw
    linarith [hmul]
  · have hodd : 2 * m₃ - (2 * k + 1) = 2 * (m₃ - k - 1) + 1 := by omega
    rw [hodd, integral_pow_two_mul_add_one_stdGauss1]; simp

/-- **Strong three-dimensional Gaussian product inequality** for any centered `Fin 3` Gaussian
random vector `X : Ω → EuclideanSpace ℝ (Fin 3)`. -/
theorem HasGaussianLaw.integral_pow_two_mul_three_ge_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin 3)} (hX : HasGaussianLaw X P)
    (hmean : ∫ ω, X ω ∂P = 0) (m₁ m₂ m₃ : ℕ) :
    (∫ ω, (X ω 0) ^ (2 * m₁) ∂P) * (∫ ω, (X ω 1) ^ (2 * m₂) ∂P) *
      (∫ ω, (X ω 2) ^ (2 * m₃) ∂P) ≤
    ∫ ω, (X ω 0) ^ (2 * m₁) * (X ω 1) ^ (2 * m₂) * (X ω 2) ^ (2 * m₃) ∂P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have : IsGaussian (P.map X) := hX.isGaussian_map
  have hS : (TauCeti.covMatrix (P.map X)).PosSemidef :=
    TauCeti.posSemidef_covMatrix (P.map X) (IsGaussian.hasGaussianLaw_id (μ := P.map X)).memLp_two
  have hlaw := map_eq_multivariateGaussian_zero hX hmean
  have hpush (f : EuclideanSpace ℝ (Fin 3) → ℝ) (hf : Continuous f) :
      ∫ ω, f (X ω) ∂P = ∫ x, f x ∂multivariateGaussian 0 (TauCeti.covMatrix (P.map X)) := by
    rw [← hlaw, integral_map hX.aemeasurable hf.aestronglyMeasurable]
  rw [hpush (fun x ↦ (x 0) ^ (2 * m₁)) (by fun_prop),
    hpush (fun x ↦ (x 1) ^ (2 * m₂)) (by fun_prop),
    hpush (fun x ↦ (x 2) ^ (2 * m₃)) (by fun_prop),
    hpush (fun x ↦ (x 0) ^ (2 * m₁) * (x 1) ^ (2 * m₂) * (x 2) ^ (2 * m₃)) (by fun_prop)]
  exact integral_pow_two_mul_three_ge_prod_multivariateGaussian hS m₁ m₂ m₃

end ProbabilityTheory
