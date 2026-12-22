module

public import PaperLib.Analysis.OrthogonalPolynomials.Hermite
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic

import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz.Complex
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz.Seminorm

/-!
# Scaled 1D Quantum Harmonic Oscillator Eigenfunctions

This module develops the scaled one-dimensional quantum harmonic oscillator eigenproblem
$$-w''(\zeta) + \kappa \zeta^2 w(\zeta) = \mu w(\zeta) \qquad (\kappa > 0, \ \zeta \in \mathbb{R})$$
directly on top of `TauCeti.hermiteFunction` (`TauCeti.Analysis.SpecialFunctions.Hermite.Function`)
and `PaperLib.Polynomial.physicistsHermite` (`PaperLib.Analysis.OrthogonalPolynomials.Hermite`).

For $\kappa > 0$ and $n \in \mathbb{N}$, the $n$-th eigenvalue and $L^2(\mathbb{R})$-normalized
eigenfunction are
$$\mu_n(\kappa) = \kappa^{1/2}(2n + 1), \qquad
  w_n(\kappa; \zeta) = \kappa^{1/8} \psi_n(\kappa^{1/4} \zeta),$$
where $\psi_n$ is the $n$-th standard Hermite function.

## Main declarations

* `Real.harmonicOscillatorEigenvalue`, `Real.harmonicOscillatorEigenvalue_def`,
  `Real.harmonicOscillatorEigenvalue_pos`, `Real.strictMono_harmonicOscillatorEigenvalue`,
  `Real.tendsto_harmonicOscillatorEigenvalue_atTop`: eigenvalues $\kappa^{1/2}(2n+1)$, positivity,
  strict monotonicity, and divergence to $+\infty$.
* `Real.harmonicOscillatorEigenfun`, `Real.harmonicOscillatorEigenfun_def`,
  `Real.harmonicOscillatorEigenfun_eq_physicistsHermite`: scaled eigenfunctions and their explicit
  representation in terms of `PaperLib.Polynomial.physicistsHermite`.
* `Real.contDiff_harmonicOscillatorEigenfun`, `Real.continuous_harmonicOscillatorEigenfun`,
  `Real.differentiable_harmonicOscillatorEigenfun`, `Real.deriv_harmonicOscillatorEigenfun`,
  `Real.continuous_deriv_harmonicOscillatorEigenfun`: smoothness and derivative formula.
* `Real.harmonicOscillatorEigenfun_neg`, `Real.harmonicOscillatorEigenfun_odd_of_odd`,
  `Real.harmonicOscillatorEigenfun_even_of_even`, `Real.harmonicOscillatorEigenfun_zero_of_odd`:
  parity properties and vanishing of odd modes at the origin.
* `Real.harmonicOscillatorEigenfun_ode`: exact Schrödinger eigenvalue ODE
  $-w_n''(\zeta) + \kappa \zeta^2 w_n(\zeta) = \mu_n(\kappa) w_n(\zeta)$.
* `Real.integral_harmonicOscillatorEigenfun_mul`,
  `Real.integral_harmonicOscillatorEigenfun_sq`: $L^2(\mathbb{R})$-orthonormality.
* `Real.integrable_abs_pow_mul_harmonicOscillatorEigenfun_mul`,
  `Real.integrable_harmonicOscillatorEigenfun_mul`,
  `Real.integrable_abs_pow_mul_deriv_harmonicOscillatorEigenfun_sq`,
  `Real.integrable_deriv_harmonicOscillatorEigenfun_sq`: polynomial-weighted integrability via
  `TauCeti.hermiteSchwartzMap`.
* `Real.integral_deriv_harmonicOscillatorEigenfun_sq_add`,
  `Real.integral_deriv_harmonicOscillatorEigenfun_sq_le`: Dirichlet energy identity and upper bound.
* `Real.exists_abs_intervalIntegral_harmonicOscillatorEigenfun_sub_le`: rapid polynomial tail decay
  of truncated inner products on $[-L, L]$.
* `Real.harmonicOscillatorEigenfun_one_zero_zero_pos`,
  `Real.harmonicOscillatorEigenfun_one_one_zero`,
  `Real.deriv_harmonicOscillatorEigenfun_one_one_zero_ne_zero`: non-vacuity and sharpness witnesses.
-/

public section

open PaperLib.Polynomial

open Filter MeasureTheory Polynomial Set
open scoped SchwartzMap

namespace Real

/-! ### 1. Eigenvalues and Eigenfunctions -/

/-- The `n`-th eigenvalue `κ ^ (1 / 2) * (2 * n + 1)` of the scaled 1D quantum harmonic oscillator
`-w'' + κ * ζ ^ 2 * w = μ * w`. -/
noncomputable def harmonicOscillatorEigenvalue (κ : ℝ) (n : ℕ) : ℝ :=
  κ ^ (1 / 2 : ℝ) * (2 * (n : ℝ) + 1)

/-- Defining equation for `Real.harmonicOscillatorEigenvalue`. -/
theorem harmonicOscillatorEigenvalue_def (κ : ℝ) (n : ℕ) :
    harmonicOscillatorEigenvalue κ n = κ ^ (1 / 2 : ℝ) * (2 * (n : ℝ) + 1) :=
  harmonicOscillatorEigenvalue.eq_1 κ n

@[simp, grind =]
theorem harmonicOscillatorEigenvalue_zero (κ : ℝ) :
    harmonicOscillatorEigenvalue κ 0 = κ ^ (1 / 2 : ℝ) := by
  rw [harmonicOscillatorEigenvalue_def]; simp

@[simp, grind =]
theorem harmonicOscillatorEigenvalue_one_left (n : ℕ) :
    harmonicOscillatorEigenvalue 1 n = 2 * (n : ℝ) + 1 := by
  rw [harmonicOscillatorEigenvalue_def, one_rpow, one_mul]

/-- The `n`-th `L²(ℝ)`-normalized eigenfunction
`w_n(ζ) = κ ^ (1 / 8) * ψ_n(κ ^ (1 / 4) * ζ)` of the scaled 1D quantum harmonic oscillator
`-w'' + κ * ζ ^ 2 * w = μ * w`, built directly from `TauCeti.hermiteFunction`. -/
noncomputable def harmonicOscillatorEigenfun (κ : ℝ) (n : ℕ) (ζ : ℝ) : ℝ :=
  κ ^ (1 / 8 : ℝ) * TauCeti.hermiteFunction n (κ ^ (1 / 4 : ℝ) * ζ)

/-- Defining equation for `Real.harmonicOscillatorEigenfun`. -/
theorem harmonicOscillatorEigenfun_def (κ : ℝ) (n : ℕ) (ζ : ℝ) :
    harmonicOscillatorEigenfun κ n ζ =
      κ ^ (1 / 8 : ℝ) * TauCeti.hermiteFunction n (κ ^ (1 / 4 : ℝ) * ζ) :=
  harmonicOscillatorEigenfun.eq_1 κ n ζ

@[simp, grind =]
theorem harmonicOscillatorEigenfun_one_left (n : ℕ) (ζ : ℝ) :
    harmonicOscillatorEigenfun 1 n ζ = TauCeti.hermiteFunction n ζ := by
  rw [harmonicOscillatorEigenfun_def, one_rpow, one_rpow, one_mul, one_mul]

/-- Every eigenvalue of the scaled 1D quantum harmonic oscillator with `κ > 0` is positive. -/
theorem harmonicOscillatorEigenvalue_pos {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    0 < harmonicOscillatorEigenvalue κ n := by
  rw [harmonicOscillatorEigenvalue_def]; exact mul_pos (rpow_pos_of_pos hκ _) (by positivity)

/-- For `κ > 0`, the eigenvalues `n ↦ harmonicOscillatorEigenvalue κ n` are strictly increasing. -/
theorem strictMono_harmonicOscillatorEigenvalue {κ : ℝ} (hκ : 0 < κ) :
    StrictMono (harmonicOscillatorEigenvalue κ) := fun m n hmn ↦ by
  rw [harmonicOscillatorEigenvalue_def, harmonicOscillatorEigenvalue_def]
  have hlt : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
  exact mul_lt_mul_of_pos_left (by linarith) (rpow_pos_of_pos hκ _)

/-- For `κ > 0`, the eigenvalues `harmonicOscillatorEigenvalue κ n` diverge to `+∞` as
`n → ∞`. -/
theorem tendsto_harmonicOscillatorEigenvalue_atTop {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (harmonicOscillatorEigenvalue κ) atTop atTop := by
  have h_lin : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
  rw [show harmonicOscillatorEigenvalue κ = _ from funext (harmonicOscillatorEigenvalue_def κ)]
  exact h_lin.const_mul_atTop (rpow_pos_of_pos hκ (1 / 2 : ℝ))

/-! ### 2. Explicit Physicists' Hermite Representation -/

private lemma rpow_eighth_mul_self {κ : ℝ} (hκ : 0 < κ) :
    κ ^ (1 / 8 : ℝ) * κ ^ (1 / 8 : ℝ) = κ ^ (1 / 4 : ℝ) := by
  rw [← rpow_add hκ]; norm_num

private lemma rpow_quarter_sq {κ : ℝ} (hκ : 0 < κ) :
    (κ ^ (1 / 4 : ℝ)) ^ 2 = κ ^ (1 / 2 : ℝ) := by
  rw [← rpow_natCast (κ ^ (1 / 4 : ℝ)) 2, ← rpow_mul hκ.le]; norm_num

private lemma rpow_half_sq {κ : ℝ} (hκ : 0 < κ) :
    (κ ^ (1 / 2 : ℝ)) ^ 2 = κ := by
  rw [← rpow_natCast (κ ^ (1 / 2 : ℝ)) 2, ← rpow_mul hκ.le]; norm_num

/-- Explicit representation of `harmonicOscillatorEigenfun κ n` for `κ > 0` in terms of
`PaperLib.Polynomial.physicistsHermite`:
`w_n(ζ) = (2^n n! √π)^(-1/2) κ^(1/8) exp(-κ^(1/2) ζ² / 2) H_n(κ^(1/4) ζ)`. -/
theorem harmonicOscillatorEigenfun_eq_physicistsHermite {κ : ℝ} (hκ : 0 < κ) (n : ℕ) (ζ : ℝ) :
    harmonicOscillatorEigenfun κ n ζ =
      (2 ^ n * (n.factorial : ℝ) * Real.sqrt Real.pi) ^ (-1 / 2 : ℝ) * κ ^ (1 / 8 : ℝ) *
        Real.exp (-(κ ^ (1 / 2 : ℝ) * ζ ^ 2 / 2)) *
        Polynomial.aeval (κ ^ (1 / 4 : ℝ) * ζ) (PaperLib.Polynomial.physicistsHermite n) := by
  rw [harmonicOscillatorEigenfun_def, TauCeti.hermiteFunction_def]
  have hsq : (κ ^ (1 / 4 : ℝ) * ζ) ^ 2 = κ ^ (1 / 2 : ℝ) * ζ ^ 2 := by
    rw [mul_pow, rpow_quarter_sq hκ]
  have hH : Polynomial.aeval (κ ^ (1 / 4 : ℝ) * ζ) (PaperLib.Polynomial.physicistsHermite n) =
      (Real.sqrt 2) ^ n * Polynomial.aeval (κ ^ (1 / 4 : ℝ) * ζ * Real.sqrt 2)
        (Polynomial.hermite n) := by
    rw [PaperLib.Polynomial.aeval_physicistsHermite_eq_hermite_real, mul_comm (Real.sqrt 2)]
  have hsqrt_pow : Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2) ^ n := by
    rw [sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_natCast (2 : ℝ) n, ← rpow_mul zero_le_two,
      ← rpow_natCast (2 ^ (1 / 2 : ℝ)) n, ← rpow_mul zero_le_two, mul_comm]
  have hnorm : (2 ^ n * (n.factorial : ℝ) * Real.sqrt Real.pi) ^ (-1 / 2 : ℝ) =
      ((Real.sqrt 2) ^ n * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, rpow_neg (by positivity), ← sqrt_eq_rpow,
      mul_assoc, sqrt_mul (by positivity), hsqrt_pow]
  have hs2 : (Real.sqrt 2) ^ n ≠ 0 := pow_ne_zero n (sqrt_pos.mpr zero_lt_two).ne'
  have hfac : Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) ≠ 0 :=
    TauCeti.sqrt_factorial_mul_sqrt_pi_ne_zero n
  rw [hsq, hH, hnorm]; field_simp

/-! ### 3. Regularity, Derivatives, and Parity -/

/-- Every scaled harmonic oscillator eigenfunction is smooth (`C^∞`). -/
theorem contDiff_harmonicOscillatorEigenfun (κ : ℝ) (n : ℕ) :
    ContDiff ℝ ⊤ (harmonicOscillatorEigenfun κ n) :=
  contDiff_const.mul ((TauCeti.contDiff_hermiteFunction n).comp (contDiff_const.mul contDiff_id))

/-- Every scaled harmonic oscillator eigenfunction is continuous. -/
theorem continuous_harmonicOscillatorEigenfun (κ : ℝ) (n : ℕ) :
    Continuous (harmonicOscillatorEigenfun κ n) :=
  (contDiff_harmonicOscillatorEigenfun κ n).continuous

/-- Every scaled harmonic oscillator eigenfunction is differentiable everywhere. -/
theorem differentiable_harmonicOscillatorEigenfun (κ : ℝ) (n : ℕ) :
    Differentiable ℝ (harmonicOscillatorEigenfun κ n) :=
  (contDiff_harmonicOscillatorEigenfun κ n).differentiable (by simp)

/-- Pointwise derivative of `harmonicOscillatorEigenfun κ n`. -/
theorem deriv_harmonicOscillatorEigenfun (κ : ℝ) (n : ℕ) (ζ : ℝ) :
    deriv (harmonicOscillatorEigenfun κ n) ζ =
      κ ^ (1 / 8 : ℝ) * κ ^ (1 / 4 : ℝ) *
        deriv (TauCeti.hermiteFunction n) (κ ^ (1 / 4 : ℝ) * ζ) := by
  have hfun : harmonicOscillatorEigenfun κ n =
      fun y ↦ κ ^ (1 / 8 : ℝ) * TauCeti.hermiteFunction n (κ ^ (1 / 4 : ℝ) * y) :=
    funext (harmonicOscillatorEigenfun_def κ n)
  rw [hfun, deriv_const_mul_field']; dsimp only; rw [deriv_comp_mul_left, smul_eq_mul]; ring

/-- The derivative of every scaled harmonic oscillator eigenfunction is continuous. -/
theorem continuous_deriv_harmonicOscillatorEigenfun (κ : ℝ) (n : ℕ) :
    Continuous (deriv (harmonicOscillatorEigenfun κ n)) :=
  (contDiff_harmonicOscillatorEigenfun κ n).continuous_deriv (by simp)

/-- Parity of scaled harmonic oscillator eigenfunctions:
`w_n(-ζ) = (-1)^n w_n(ζ)`. -/
@[simp]
theorem harmonicOscillatorEigenfun_neg (κ : ℝ) (n : ℕ) (ζ : ℝ) :
    harmonicOscillatorEigenfun κ n (-ζ) = (-1) ^ n * harmonicOscillatorEigenfun κ n ζ := by
  rw [harmonicOscillatorEigenfun_def, harmonicOscillatorEigenfun_def, mul_neg,
    TauCeti.hermiteFunction_neg]; ring

/-- Odd-indexed scaled harmonic oscillator eigenfunctions are odd functions. -/
theorem harmonicOscillatorEigenfun_odd_of_odd (κ : ℝ) {n : ℕ} (hn : Odd n) (ζ : ℝ) :
    harmonicOscillatorEigenfun κ n (-ζ) = -harmonicOscillatorEigenfun κ n ζ := by
  rw [harmonicOscillatorEigenfun_neg, hn.neg_one_pow, neg_one_mul]

/-- Even-indexed scaled harmonic oscillator eigenfunctions are even functions. -/
theorem harmonicOscillatorEigenfun_even_of_even (κ : ℝ) {n : ℕ} (hn : Even n) (ζ : ℝ) :
    harmonicOscillatorEigenfun κ n (-ζ) = harmonicOscillatorEigenfun κ n ζ := by
  rw [harmonicOscillatorEigenfun_neg, hn.neg_one_pow, one_mul]

/-- Odd-indexed scaled harmonic oscillator eigenfunctions vanish at `0`. -/
theorem harmonicOscillatorEigenfun_zero_of_odd (κ : ℝ) {n : ℕ} (hn : Odd n) :
    harmonicOscillatorEigenfun κ n 0 = 0 := by
  have h := harmonicOscillatorEigenfun_odd_of_odd κ hn 0
  rw [neg_zero] at h; linarith

/-! ### 4. Schrödinger Eigenvalue ODE and `L²(ℝ)`-Orthonormality -/

/-- **Schrödinger eigenvalue equation.** For `κ > 0`, `harmonicOscillatorEigenfun κ n` solves
`-w''(ζ) + κ * ζ² * w(ζ) = harmonicOscillatorEigenvalue κ n * w(ζ)`. -/
theorem harmonicOscillatorEigenfun_ode {κ : ℝ} (hκ : 0 < κ) (n : ℕ) (ζ : ℝ) :
    -deriv (deriv (harmonicOscillatorEigenfun κ n)) ζ +
        κ * ζ ^ 2 * harmonicOscillatorEigenfun κ n ζ =
      harmonicOscillatorEigenvalue κ n * harmonicOscillatorEigenfun κ n ζ := by
  set c : ℝ := κ ^ (1 / 4 : ℝ)
  have hc2 : c ^ 2 = κ ^ (1 / 2 : ℝ) := rpow_quarter_sq hκ
  have hc4 : (c ^ 2) ^ 2 = κ := by rw [hc2, rpow_half_sq hκ]
  have hd2 : deriv (deriv (harmonicOscillatorEigenfun κ n)) ζ =
      κ ^ (1 / 8 : ℝ) * deriv (deriv fun y ↦ TauCeti.hermiteFunction n (c * y)) ζ := by
    have hd1 : deriv (harmonicOscillatorEigenfun κ n) =
        fun y ↦ κ ^ (1 / 8 : ℝ) * deriv (fun t ↦ TauCeti.hermiteFunction n (c * t)) y := by
      rw [show harmonicOscillatorEigenfun κ n = _ from funext (harmonicOscillatorEigenfun_def κ n)]
      exact deriv_const_mul_field' (κ ^ (1 / 8 : ℝ))
    rw [hd1, deriv_const_mul_field']
  have hosc := congrArg (κ ^ (1 / 8 : ℝ) * ·) (TauCeti.hermiteFunction_comp_mul_oscillator n c ζ)
  rw [hd2, harmonicOscillatorEigenvalue_def, harmonicOscillatorEigenfun_def]
  linear_combination hosc -
    (ζ ^ 2 * (κ ^ (1 / 8 : ℝ) * TauCeti.hermiteFunction n (c * ζ))) * hc4 +
    ((2 * (n : ℝ) + 1) * (κ ^ (1 / 8 : ℝ) * TauCeti.hermiteFunction n (c * ζ))) * hc2

/-- **`L²(ℝ)`-orthonormality.** For `κ > 0`, the scaled harmonic oscillator eigenfunctions satisfy
`∫ ζ, w_j(ζ) * w_k(ζ) = if j = k then 1 else 0`. -/
theorem integral_harmonicOscillatorEigenfun_mul {κ : ℝ} (hκ : 0 < κ) (j k : ℕ) :
    ∫ ζ : ℝ, harmonicOscillatorEigenfun κ j ζ * harmonicOscillatorEigenfun κ k ζ =
      if j = k then 1 else 0 := by
  set c : ℝ := κ ^ (1 / 4 : ℝ)
  have hc_pos : 0 < c := rpow_pos_of_pos hκ _
  have hpt : ∀ ζ : ℝ, harmonicOscillatorEigenfun κ j ζ * harmonicOscillatorEigenfun κ k ζ =
      c * (TauCeti.hermiteFunction j (c * ζ) * TauCeti.hermiteFunction k (c * ζ)) := fun ζ ↦ by
    rw [harmonicOscillatorEigenfun_def, harmonicOscillatorEigenfun_def]
    linear_combination
      (TauCeti.hermiteFunction j (c * ζ) * TauCeti.hermiteFunction k (c * ζ)) *
        rpow_eighth_mul_self hκ
  simp only [hpt]
  rw [integral_const_mul,
    Measure.integral_comp_mul_left
      (fun u : ℝ ↦ TauCeti.hermiteFunction j u * TauCeti.hermiteFunction k u) c,
    smul_eq_mul, abs_of_pos (inv_pos.mpr hc_pos), ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul,
    TauCeti.integral_hermiteFunction_mul_hermiteFunction]

/-- Every scaled harmonic oscillator eigenfunction with `κ > 0` has unit `L²(ℝ)` norm. -/
theorem integral_harmonicOscillatorEigenfun_sq {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    ∫ ζ : ℝ, (harmonicOscillatorEigenfun κ n ζ) ^ 2 = 1 := by
  simpa only [pow_two, ite_true] using integral_harmonicOscillatorEigenfun_mul hκ n n

/-! ### 5. Schwartz Moment Integrability and Dirichlet Energy -/

private lemma integrable_abs_pow_mul_schwartz_mul (f g : 𝓢(ℝ, ℝ)) (p : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ p * (f x * g x)) := by
  have h1 : Integrable (fun x : ℝ ↦ SchwartzMap.seminorm ℝ 0 0 g * (‖x‖ ^ p * ‖f x‖)) :=
    (f.integrable_pow_mul volume p).const_mul _
  refine h1.mono'
    ((continuous_abs.pow p).mul (f.continuous.mul g.continuous)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hg : ‖g x‖ ≤ SchwartzMap.seminorm ℝ 0 0 g := by
    simpa using SchwartzMap.le_seminorm ℝ 0 0 g x
  rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, abs_abs]
  calc
    |x| ^ p * (‖f x‖ * ‖g x‖)
      = ‖g x‖ * (‖x‖ ^ p * ‖f x‖) := by simp only [Real.norm_eq_abs]; ring
    _ ≤ SchwartzMap.seminorm ℝ 0 0 g * (‖x‖ ^ p * ‖f x‖) :=
        mul_le_mul_of_nonneg_right hg (by positivity)

private lemma integrable_abs_pow_mul_comp_mul {h : ℝ → ℝ} {c : ℝ} (hc : 0 < c) {p : ℕ}
    (hh : Integrable (fun u : ℝ ↦ |u| ^ p * h u)) :
    Integrable (fun ζ : ℝ ↦ |ζ| ^ p * h (c * ζ)) := by
  have hEq : (fun ζ : ℝ ↦ |ζ| ^ p * h (c * ζ)) =
      fun ζ : ℝ ↦ (c ^ p)⁻¹ * (|c * ζ| ^ p * h (c * ζ)) := by
    ext ζ
    rw [abs_mul, abs_of_pos hc, mul_pow, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero p hc.ne'), one_mul]
  rw [hEq]
  exact (hh.comp_mul_left' hc.ne').const_mul _

/-- Polynomial-weighted integrability of products of scaled harmonic oscillator eigenfunctions
for every exponent `p : ℕ`. -/
theorem integrable_abs_pow_mul_harmonicOscillatorEigenfun_mul {κ : ℝ} (hκ : 0 < κ) (p j k : ℕ) :
    Integrable (fun ζ : ℝ ↦
      |ζ| ^ p * (harmonicOscillatorEigenfun κ j ζ * harmonicOscillatorEigenfun κ k ζ)) := by
  have hbase : Integrable (fun u : ℝ ↦
      |u| ^ p * (TauCeti.hermiteFunction j u * TauCeti.hermiteFunction k u)) := by
    simpa only [TauCeti.hermiteSchwartzMap_apply] using
      integrable_abs_pow_mul_schwartz_mul (TauCeti.hermiteSchwartzMap j)
        (TauCeti.hermiteSchwartzMap k) p
  have hEq : (fun ζ : ℝ ↦
      |ζ| ^ p * (harmonicOscillatorEigenfun κ j ζ * harmonicOscillatorEigenfun κ k ζ)) =
      fun ζ : ℝ ↦ (κ ^ (1 / 8 : ℝ) * κ ^ (1 / 8 : ℝ)) *
        (|ζ| ^ p * (TauCeti.hermiteFunction j (κ ^ (1 / 4 : ℝ) * ζ) *
          TauCeti.hermiteFunction k (κ ^ (1 / 4 : ℝ) * ζ))) := by
    ext ζ; rw [harmonicOscillatorEigenfun_def, harmonicOscillatorEigenfun_def]; ring
  rw [hEq]
  exact (integrable_abs_pow_mul_comp_mul (rpow_pos_of_pos hκ (1 / 4 : ℝ)) hbase).const_mul _

/-- Products of scaled harmonic oscillator eigenfunctions are Lebesgue integrable on `ℝ`. -/
theorem integrable_harmonicOscillatorEigenfun_mul {κ : ℝ} (hκ : 0 < κ) (j k : ℕ) :
    Integrable (fun ζ : ℝ ↦
      harmonicOscillatorEigenfun κ j ζ * harmonicOscillatorEigenfun κ k ζ) := by
  simpa only [pow_zero, one_mul] using
    integrable_abs_pow_mul_harmonicOscillatorEigenfun_mul hκ 0 j k

/-- Polynomial-weighted integrability of the squared derivative of every scaled harmonic
oscillator eigenfunction for every exponent `p : ℕ`. -/
theorem integrable_abs_pow_mul_deriv_harmonicOscillatorEigenfun_sq {κ : ℝ} (hκ : 0 < κ)
    (p n : ℕ) :
    Integrable (fun ζ : ℝ ↦ |ζ| ^ p * (deriv (harmonicOscillatorEigenfun κ n) ζ) ^ 2) := by
  let df : 𝓢(ℝ, ℝ) := SchwartzMap.derivCLM ℝ ℝ (TauCeti.hermiteSchwartzMap n)
  have hdf : ∀ u : ℝ, df u = deriv (TauCeti.hermiteFunction n) u := fun u ↦ by simp [df]
  have hbase : Integrable (fun u : ℝ ↦ |u| ^ p * (deriv (TauCeti.hermiteFunction n) u) ^ 2) := by
    simpa only [hdf, pow_two] using integrable_abs_pow_mul_schwartz_mul df df p
  have hEq : (fun ζ : ℝ ↦ |ζ| ^ p * (deriv (harmonicOscillatorEigenfun κ n) ζ) ^ 2) =
      fun ζ : ℝ ↦ (κ ^ (1 / 8 : ℝ) * κ ^ (1 / 4 : ℝ)) ^ 2 *
        (|ζ| ^ p * (deriv (TauCeti.hermiteFunction n) (κ ^ (1 / 4 : ℝ) * ζ)) ^ 2) := by
    ext ζ; rw [deriv_harmonicOscillatorEigenfun]; ring
  rw [hEq]
  exact (integrable_abs_pow_mul_comp_mul (rpow_pos_of_pos hκ (1 / 4 : ℝ)) hbase).const_mul _

/-- The squared derivative of every scaled harmonic oscillator eigenfunction is Lebesgue
integrable on `ℝ`. -/
theorem integrable_deriv_harmonicOscillatorEigenfun_sq {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    Integrable (fun ζ : ℝ ↦ (deriv (harmonicOscillatorEigenfun κ n) ζ) ^ 2) := by
  simpa only [pow_zero, one_mul] using
    integrable_abs_pow_mul_deriv_harmonicOscillatorEigenfun_sq hκ 0 n

/-- **Dirichlet energy identity.** For `κ > 0`, the kinetic plus potential energy of the `n`-th
scaled harmonic oscillator eigenfunction equals its eigenvalue:
`∫ (w_n')² + κ ∫ ζ² w_n² = harmonicOscillatorEigenvalue κ n`. -/
theorem integral_deriv_harmonicOscillatorEigenfun_sq_add {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    (∫ ζ : ℝ, (deriv (harmonicOscillatorEigenfun κ n) ζ) ^ 2) +
        κ * (∫ ζ : ℝ, ζ ^ 2 * (harmonicOscillatorEigenfun κ n ζ) ^ 2) =
      harmonicOscillatorEigenvalue κ n := by
  set c : ℝ := κ ^ (1 / 4 : ℝ)
  have hc_pos : 0 < c := rpow_pos_of_pos hκ _
  have hc2 : c ^ 2 = κ ^ (1 / 2 : ℝ) := rpow_quarter_sq hκ
  have hc4 : c ^ 4 = κ := by rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc2, rpow_half_sq hκ]
  have hint_pot : Integrable (fun ζ : ℝ ↦ ζ ^ 2 * (harmonicOscillatorEigenfun κ n ζ) ^ 2) := by
    simpa only [pow_two, abs_mul_abs_self] using
      integrable_abs_pow_mul_harmonicOscillatorEigenfun_mul hκ 2 n n
  rw [← integral_const_mul,
    ← integral_add (integrable_deriv_harmonicOscillatorEigenfun_sq hκ n) (hint_pot.const_mul κ)]
  have hpt : ∀ ζ : ℝ,
      (deriv (harmonicOscillatorEigenfun κ n) ζ) ^ 2 +
          κ * (ζ ^ 2 * (harmonicOscillatorEigenfun κ n ζ) ^ 2) =
        c ^ 3 * (((n : ℝ) + 1) * (TauCeti.hermiteFunction (n + 1) (c * ζ)) ^ 2 +
          (n : ℝ) * (TauCeti.hermiteFunction (n - 1) (c * ζ)) ^ 2) := fun ζ ↦ by
    have hsum : (deriv (TauCeti.hermiteFunction n) (c * ζ)) ^ 2 +
        (c * ζ * TauCeti.hermiteFunction n (c * ζ)) ^ 2 =
        ((n : ℝ) + 1) * (TauCeti.hermiteFunction (n + 1) (c * ζ)) ^ 2 +
          (n : ℝ) * (TauCeti.hermiteFunction (n - 1) (c * ζ)) ^ 2 := by
      rw [TauCeti.deriv_hermiteFunction, TauCeti.mul_hermiteFunction]
      linear_combination
        2 * (TauCeti.hermiteFunction (n + 1) (c * ζ)) ^ 2 *
            sq_sqrt (by positivity : 0 ≤ ((n : ℝ) + 1) / 2) +
          2 * (TauCeti.hermiteFunction (n - 1) (c * ζ)) ^ 2 *
            sq_sqrt (by positivity : 0 ≤ (n : ℝ) / 2)
    rw [deriv_harmonicOscillatorEigenfun, harmonicOscillatorEigenfun_def]
    linear_combination
      c ^ 3 * hsum +
        (c ^ 2 * (deriv (TauCeti.hermiteFunction n) (c * ζ)) ^ 2 +
          c ^ 4 * ζ ^ 2 * (TauCeti.hermiteFunction n (c * ζ)) ^ 2) * rpow_eighth_mul_self hκ -
        (ζ ^ 2 * (κ ^ (1 / 8 : ℝ) * TauCeti.hermiteFunction n (c * ζ)) ^ 2) * hc4
  simp only [hpt]
  rw [integral_const_mul,
    Measure.integral_comp_mul_left
      (fun u : ℝ ↦ ((n : ℝ) + 1) * (TauCeti.hermiteFunction (n + 1) u) ^ 2 +
        (n : ℝ) * (TauCeti.hermiteFunction (n - 1) u) ^ 2) c,
    smul_eq_mul, abs_of_pos (inv_pos.mpr hc_pos)]
  have hint_sq : ∀ m : ℕ, Integrable (fun u : ℝ ↦ (TauCeti.hermiteFunction m u) ^ 2) := fun m ↦ by
    simpa only [pow_zero, one_mul, pow_two, TauCeti.hermiteSchwartzMap_apply] using
      integrable_abs_pow_mul_schwartz_mul (TauCeti.hermiteSchwartzMap m)
        (TauCeti.hermiteSchwartzMap m) 0
  have hnorm_sq : ∀ m : ℕ, ∫ u : ℝ, (TauCeti.hermiteFunction m u) ^ 2 = 1 := fun m ↦ by
    simpa only [pow_two, ite_true] using TauCeti.integral_hermiteFunction_mul_hermiteFunction m m
  rw [integral_add ((hint_sq (n + 1)).const_mul _) ((hint_sq (n - 1)).const_mul _),
    integral_const_mul, integral_const_mul, hnorm_sq (n + 1), hnorm_sq (n - 1),
    harmonicOscillatorEigenvalue_def, ← hc2]
  have hc_ne : c ≠ 0 := hc_pos.ne'
  field_simp; ring

/-- Upper bound on the Dirichlet energy of the `n`-th scaled harmonic oscillator eigenfunction:
`∫ (w_n')² ≤ harmonicOscillatorEigenvalue κ n`. -/
theorem integral_deriv_harmonicOscillatorEigenfun_sq_le {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    ∫ ζ : ℝ, (deriv (harmonicOscillatorEigenfun κ n) ζ) ^ 2 ≤
      harmonicOscillatorEigenvalue κ n := by
  have hpot : 0 ≤ κ * ∫ ζ : ℝ, ζ ^ 2 * (harmonicOscillatorEigenfun κ n ζ) ^ 2 :=
    mul_nonneg hκ.le (integral_nonneg fun ζ ↦ by positivity)
  linarith [integral_deriv_harmonicOscillatorEigenfun_sq_add hκ n]

/-! ### 6. Rapid Tail Decay of Truncated Inner Products -/

private lemma abs_intervalIntegral_harmonicOscillatorEigenfun_sub_le {κ : ℝ} (hκ : 0 < κ)
    (p j k : ℕ) {L : ℝ} (hL : 0 < L) :
    |((∫ ζ in (-L)..L, harmonicOscillatorEigenfun κ j ζ * harmonicOscillatorEigenfun κ k ζ) -
        if j = k then 1 else 0)| ≤
      (∫ ζ : ℝ, |ζ| ^ p * |harmonicOscillatorEigenfun κ j ζ * harmonicOscillatorEigenfun κ k ζ|) /
        L ^ p := by
  set f : ℝ → ℝ := fun ζ ↦ harmonicOscillatorEigenfun κ j ζ * harmonicOscillatorEigenfun κ k ζ
  have hf : Integrable f := integrable_harmonicOscillatorEigenfun_mul hκ j k
  have hmom : Integrable (fun ζ : ℝ ↦ |ζ| ^ p * |f ζ|) :=
    (integrable_abs_pow_mul_harmonicOscillatorEigenfun_mul hκ p j k).norm.congr
      (Filter.Eventually.of_forall fun ζ ↦ by simp [f])
  have hsplit : (∫ ζ in Set.Ioc (-L) L, f ζ) + (∫ ζ in (Set.Ioc (-L) L)ᶜ, f ζ) = ∫ ζ : ℝ, f ζ :=
    integral_add_compl measurableSet_Ioc hf
  have hsub : (∫ ζ in (-L)..L, f ζ) - (if j = k then 1 else 0) =
      -(∫ ζ in (Set.Ioc (-L) L)ᶜ, f ζ) := by
    rw [intervalIntegral.integral_of_le (by linarith),
      ← integral_harmonicOscillatorEigenfun_mul hκ j k]; linarith
  rw [hsub, abs_neg]
  have hle1 : |∫ ζ in (Set.Ioc (-L) L)ᶜ, f ζ| ≤ ∫ ζ in (Set.Ioc (-L) L)ᶜ, |f ζ| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := f)
  have hle2 : ∫ ζ in (Set.Ioc (-L) L)ᶜ, |f ζ| ≤
      ∫ ζ in (Set.Ioc (-L) L)ᶜ, |ζ| ^ p * |f ζ| / L ^ p := by
    refine setIntegral_mono_on hf.norm.integrableOn (hmom.div_const (L ^ p)).integrableOn
      measurableSet_Ioc.compl fun ζ hζ ↦ ?_
    have hL_le : L ≤ |ζ| := by
      simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hζ
      rcases hζ with h1 | h2
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [le_div_iff₀ (pow_pos hL p), mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL.le hL_le p) (abs_nonneg _)
  have hle3 : ∫ ζ in (Set.Ioc (-L) L)ᶜ, |ζ| ^ p * |f ζ| / L ^ p ≤
      ∫ ζ : ℝ, |ζ| ^ p * |f ζ| / L ^ p :=
    setIntegral_le_integral (hmom.div_const (L ^ p))
      (Filter.Eventually.of_forall fun ζ ↦ by positivity)
  exact hle1.trans (hle2.trans (hle3.trans_eq (integral_div _ _)))

/-- **Rapid tail decay of truncated inner products.** For `κ > 0`, any mode cutoff `N`, and any
polynomial decay order `p`, there exists `C > 0` such that the truncated inner products on
`[-L, L]` (`L ≥ 1`) of modes `j, k < N` agree with `δ_{jk}` up to `C / L ^ p`. -/
theorem exists_abs_intervalIntegral_harmonicOscillatorEigenfun_sub_le {κ : ℝ} (hκ : 0 < κ)
    (N p : ℕ) :
    ∃ C > 0, ∀ j < N, ∀ k < N, ∀ L ≥ 1,
      |((∫ ζ in (-L)..L, harmonicOscillatorEigenfun κ j ζ * harmonicOscillatorEigenfun κ k ζ) -
          if j = k then 1 else 0)| ≤ C / L ^ p := by
  let M : ℕ → ℕ → ℝ := fun j k ↦
    ∫ ζ : ℝ, |ζ| ^ p * |harmonicOscillatorEigenfun κ j ζ * harmonicOscillatorEigenfun κ k ζ|
  have hM_nonneg : ∀ j k : ℕ, 0 ≤ M j k := fun j k ↦ integral_nonneg fun ζ ↦ by positivity
  refine ⟨1 + ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, M j k,
    add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ hM_nonneg j k), ?_⟩
  intro j hj k hk L hL
  have hL_pos : 0 < L := by linarith
  have hle_inner : M j k ≤ ∑ k' ∈ Finset.range N, M j k' :=
    Finset.single_le_sum (fun k' _ ↦ hM_nonneg j k') (Finset.mem_range.mpr hk)
  have hle_outer : ∑ k' ∈ Finset.range N, M j k' ≤
      ∑ j' ∈ Finset.range N, ∑ k' ∈ Finset.range N, M j' k' :=
    Finset.single_le_sum
      (fun j' _ ↦ Finset.sum_nonneg fun k' _ ↦ hM_nonneg j' k') (Finset.mem_range.mpr hj)
  exact (abs_intervalIntegral_harmonicOscillatorEigenfun_sub_le hκ p j k hL_pos).trans
    (div_le_div_of_nonneg_right (by linarith) (pow_nonneg hL_pos.le p))

/-! ### 7. Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness: the ground-state eigenfunction at `κ = 1` is strictly positive at `0`. -/
theorem harmonicOscillatorEigenfun_one_zero_zero_pos :
    0 < harmonicOscillatorEigenfun 1 0 0 := by
  rw [harmonicOscillatorEigenfun_one_left, TauCeti.hermiteFunction_zero]; positivity

/-- Parity sharpness witness: the first excited eigenfunction at `κ = 1` vanishes at `0`. -/
theorem harmonicOscillatorEigenfun_one_one_zero :
    harmonicOscillatorEigenfun 1 1 0 = 0 :=
  harmonicOscillatorEigenfun_zero_of_odd 1 odd_one

/-- Non-degeneracy witness: the first excited eigenfunction at `κ = 1` has nonzero derivative
at `0`. -/
theorem deriv_harmonicOscillatorEigenfun_one_one_zero_ne_zero :
    deriv (harmonicOscillatorEigenfun 1 1) 0 ≠ 0 := by
  have h1 : deriv (harmonicOscillatorEigenfun 1 1) 0 = deriv (TauCeti.hermiteFunction 1) 0 := by
    rw [deriv_harmonicOscillatorEigenfun, one_rpow, one_rpow, one_mul, one_mul, one_mul]
  rw [h1, TauCeti.deriv_hermiteFunction, TauCeti.hermiteFunction_zero, TauCeti.hermiteFunction_two]
  norm_num; rw [neg_div, sub_neg_eq_add]; positivity

end Real
