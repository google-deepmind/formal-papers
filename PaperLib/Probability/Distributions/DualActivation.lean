module

public import PaperLib.Probability.Distributions.HermiteCovariance
public import PaperLib.Probability.Distributions.HermiteLpNorm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.Malliavin.IsonormalChaos.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Gaussian Dual Activation and Normalized Hermite Series

Normalized probabilists' Hermite coefficients `ProbabilityTheory.normHermiteCoeff` and the
Gaussian dual activation power series `ProbabilityTheory.dualActivation` on top of
`ProbabilityTheory.normHermite`, `ProbabilityTheory.gaussianHermiteCoeff`, and
`ProbabilityTheory.hasLaw_pair_inner_stdGaussian`.

## Main declarations

* `ProbabilityTheory.normHermite_two`, `ProbabilityTheory.normHermite_three`,
  `ProbabilityTheory.integral_normHermite_gaussianReal`: low-degree closed forms and
  expectation of `ProbabilityTheory.normHermite`.
* `ProbabilityTheory.normHermiteCoeff` (`_def`, `_apply`, `_eq_gaussianHermiteCoeff_div_sqrt`,
  `_normHermite`, `_eq_zero_of_even_odd`, `_eq_zero_of_odd_even`,
  `summable_sq_normHermiteCoeff`, `summable_normHermiteCoeff_mul`): normalized Hermite
  coefficients $a_p(\sigma) = \int \sigma(x) h_p(x)\,\mathrm{d}\mathcal{N}(0, 1)(x)$.
* `ProbabilityTheory.dualActivation` (`_def`, `_apply`, `_eq_tsum_gaussianHermiteCoeff`,
  `summable_dualActivation_term`, `integral_comp_inner_stdGaussian_eq_dualActivation`,
  `hasDerivAt_dualActivation`, `dualActivation_normHermite_right`,
  `dualActivation_normHermite_left`, `dualActivation_normHermite_self`,
  `dualActivation_normHermite_ne`): dual activation power series
  $g_{\sigma, \sigma'}(u) = \sum_{p=0}^\infty a_p(\sigma) a_p(\sigma') u^p$, two-point
  standard Gaussian correlation identity, and term-by-term differentiability.

## References

* Berfin Şimşek, Amire Bendjeddou, Daniel Hsu, *Learning Gaussian Multi-Index Models with
  Gradient Flow: Time Complexity and Directional Convergence*, arXiv:2411.08798 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open MeasureTheory Polynomial Real
open scoped Nat InnerProductSpace

/-! ### Normalized Hermite Low-Degree Formulas -/

/-- Closed form for the second normalized Hermite polynomial: `(x ^ 2 - 1) / √2`. -/
theorem normHermite_two (x : ℝ) : normHermite 2 x = (x ^ 2 - 1) / Real.sqrt 2 := by
  rw [normHermite_def, Polynomial.hermite_succ 1, Polynomial.hermite_one]
  simp only [Polynomial.derivative_X, map_sub, map_mul, aeval_X, map_one, Nat.factorial_two,
    Nat.cast_ofNat]
  ring

/-- Closed form for the third normalized Hermite polynomial: `(x ^ 3 - 3 * x) / √6`. -/
theorem normHermite_three (x : ℝ) : normHermite 3 x = (x ^ 3 - 3 * x) / Real.sqrt 6 := by
  rw [normHermite_def]
  have haeval : Polynomial.aeval x (Polynomial.hermite 3) = x ^ 3 - 3 * x := by
    simp [Polynomial.hermite_succ]
    ring
  have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  rw [haeval, hfac]

/-- Expectation of a single normalized Hermite polynomial under $\mathcal{N}(0, 1)$. -/
theorem integral_normHermite_gaussianReal (n : ℕ) :
    (∫ x, normHermite n x ∂(gaussianReal 0 1)) = if n = 0 then 1 else 0 := by
  simpa only [normHermite_zero, one_mul, eq_comm] using
    integral_normHermite_mul_normHermite_gaussianReal 0 n

/-! ### Normalized Hermite Coefficients -/

/-- The $p$-th normalized Gaussian Hermite coefficient of $\sigma : \mathbb{R} \to \mathbb{R}$,
given by $a_p(\sigma) = \int_{\mathbb{R}} \sigma(x) h_p(x)\,\mathrm{d}\mathcal{N}(0, 1)(x)$. -/
@[expose]
noncomputable def normHermiteCoeff (σ : ℝ → ℝ) (p : ℕ) : ℝ :=
  ∫ x, σ x * normHermite p x ∂(gaussianReal 0 1)

/-- Definitional expansion of `ProbabilityTheory.normHermiteCoeff`. -/
theorem normHermiteCoeff_def (σ : ℝ → ℝ) :
    normHermiteCoeff σ = fun p ↦ ∫ x, σ x * normHermite p x ∂(gaussianReal 0 1) :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.normHermiteCoeff`. -/
@[grind =]
theorem normHermiteCoeff_apply (σ : ℝ → ℝ) (p : ℕ) :
    normHermiteCoeff σ p = ∫ x, σ x * normHermite p x ∂(gaussianReal 0 1) :=
  rfl

/-- Bridge between normalized and unnormalized Gaussian Hermite coefficients:
`normHermiteCoeff σ p = gaussianHermiteCoeff σ p / √(p!)`. -/
theorem normHermiteCoeff_eq_gaussianHermiteCoeff_div_sqrt (σ : ℝ → ℝ) (p : ℕ) :
    normHermiteCoeff σ p = gaussianHermiteCoeff σ p / Real.sqrt (p.factorial : ℝ) := by
  rw [normHermiteCoeff_apply, gaussianHermiteCoeff_apply, ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [normHermite_def, mul_div_assoc]

/-- The $n$-th normalized Hermite coefficient of `normHermite m` is `1` if `m = n` and `0`
otherwise. -/
@[simp]
theorem normHermiteCoeff_normHermite (m n : ℕ) :
    normHermiteCoeff (normHermite m) n = if m = n then 1 else 0 :=
  integral_normHermite_mul_normHermite_gaussianReal m n

/-- Parity selection rule: the odd-order normalized Hermite coefficients of an even function
vanish. -/
theorem normHermiteCoeff_eq_zero_of_even_odd {σ : ℝ → ℝ} (heven : ∀ x, σ (-x) = σ x)
    {p : ℕ} (hp : Odd p) : normHermiteCoeff σ p = 0 := by
  rw [normHermiteCoeff_eq_gaussianHermiteCoeff_div_sqrt,
    gaussianHermiteCoeff_eq_zero_of_even_odd heven hp, zero_div]

/-- Parity selection rule: the even-order normalized Hermite coefficients of an odd function
vanish. -/
theorem normHermiteCoeff_eq_zero_of_odd_even {σ : ℝ → ℝ} (hodd : ∀ x, σ (-x) = -σ x)
    {p : ℕ} (hp : Even p) : normHermiteCoeff σ p = 0 := by
  rw [normHermiteCoeff_apply]
  have hfn : Function.Odd (fun x : ℝ ↦ σ x * normHermite p x) := fun x ↦ by
    dsimp only
    rw [hodd x, normHermite_neg, hp.neg_one_pow, one_mul, neg_mul]
  simpa [integral_id_gaussianReal] using
    IsGaussian.integral_comp_sub_eq_zero_of_odd (gaussianReal 0 1) hfn

/-- Square-summability of the normalized Hermite coefficients of any
$\sigma \in L^2(\mathcal{N}(0, 1))$. -/
theorem summable_sq_normHermiteCoeff {σ : ℝ → ℝ} (hσ : MemLp σ 2 (gaussianReal 0 1)) :
    Summable fun p : ℕ ↦ normHermiteCoeff σ p ^ 2 := by
  have h := summable_gaussianHermiteCoeff_sq_div_factorial hσ
  refine h.congr fun p ↦ ?_
  rw [normHermiteCoeff_eq_gaussianHermiteCoeff_div_sqrt, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Absolute summability of the pairwise product of normalized Hermite coefficients for
$\sigma, \sigma' \in L^2(\mathcal{N}(0, 1))$. -/
theorem summable_normHermiteCoeff_mul {σ σ' : ℝ → ℝ}
    (hσ : MemLp σ 2 (gaussianReal 0 1)) (hσ' : MemLp σ' 2 (gaussianReal 0 1)) :
    Summable fun p : ℕ ↦ ‖normHermiteCoeff σ p * normHermiteCoeff σ' p‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    (((summable_sq_normHermiteCoeff hσ).add (summable_sq_normHermiteCoeff hσ')).div_const 2)
  rw [Real.norm_eq_abs, abs_mul]
  have h2 := two_mul_le_add_sq |normHermiteCoeff σ p| |normHermiteCoeff σ' p|
  rw [sq_abs, sq_abs] at h2
  linarith

/-! ### Dual Activation Series and Two-Point Gaussian Expectation -/

/-- The dual activation function
$g_{\sigma, \sigma'}(u) = \sum_{p=0}^\infty a_p(\sigma) a_p(\sigma') u^p$ associated with
$\sigma, \sigma' : \mathbb{R} \to \mathbb{R}$. -/
@[expose]
noncomputable def dualActivation (σ σ' : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∑' p : ℕ, normHermiteCoeff σ p * normHermiteCoeff σ' p * u ^ p

/-- Definitional expansion of `ProbabilityTheory.dualActivation`. -/
theorem dualActivation_def (σ σ' : ℝ → ℝ) :
    dualActivation σ σ' =
      fun u ↦ ∑' p : ℕ, normHermiteCoeff σ p * normHermiteCoeff σ' p * u ^ p :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.dualActivation`. -/
@[grind =]
theorem dualActivation_apply (σ σ' : ℝ → ℝ) (u : ℝ) :
    dualActivation σ σ' u = ∑' p : ℕ, normHermiteCoeff σ p * normHermiteCoeff σ' p * u ^ p :=
  rfl

/-- Unnormalized Hermite series representation of `ProbabilityTheory.dualActivation`. -/
theorem dualActivation_eq_tsum_gaussianHermiteCoeff (σ σ' : ℝ → ℝ) (u : ℝ) :
    dualActivation σ σ' u =
      ∑' p : ℕ, gaussianHermiteCoeff σ p * gaussianHermiteCoeff σ' p / (p.factorial : ℝ) * u ^ p :=
  tsum_congr fun p ↦ by
    rw [normHermiteCoeff_eq_gaussianHermiteCoeff_div_sqrt,
      normHermiteCoeff_eq_gaussianHermiteCoeff_div_sqrt, div_mul_div_comm,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- Summability of the dual activation power series on `[-1, 1]` for
$\sigma, \sigma' \in L^2(\mathcal{N}(0, 1))$. -/
theorem summable_dualActivation_term {σ σ' : ℝ → ℝ}
    (hσ : MemLp σ 2 (gaussianReal 0 1)) (hσ' : MemLp σ' 2 (gaussianReal 0 1))
    {u : ℝ} (hu : |u| ≤ 1) :
    Summable fun p : ℕ ↦ normHermiteCoeff σ p * normHermiteCoeff σ' p * u ^ p := by
  refine Summable.of_norm_bounded (summable_normHermiteCoeff_mul hσ hσ') fun p ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  simpa only [Real.norm_eq_abs] using
    mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg u) hu)

/-- Two-point Gaussian expectation identity: for unit vectors $w, v \in E$ and
$\sigma, \sigma' \in L^2(\mathcal{N}(0, 1))$,
$\mathbb{E}_{X \sim \mathcal{N}(0, I_E)}[\sigma(\langle w, X \rangle)\sigma'(\langle v, X \rangle)]
= g_{\sigma, \sigma'}(\langle w, v \rangle)$. -/
theorem integral_comp_inner_stdGaussian_eq_dualActivation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {σ σ' : ℝ → ℝ} (hσ : MemLp σ 2 (gaussianReal 0 1)) (hσ' : MemLp σ' 2 (gaussianReal 0 1))
    {w v : E} (hw : ‖w‖ = 1) (hv : ‖v‖ = 1) :
    (∫ x, σ ⟪w, x⟫_ℝ * σ' ⟪v, x⟫_ℝ ∂(stdGaussian E)) = dualActivation σ σ' ⟪w, v⟫_ℝ := by
  have hlaw : HasLaw (fun x : E ↦ (⟪w, x⟫_ℝ, ⟪v, x⟫_ℝ))
      (bivariateStdGaussian ⟪w, v⟫_ℝ) (stdGaussian E) := by
    rw [bivariateStdGaussian_def]
    exact hasLaw_pair_inner_stdGaussian hw hv
  have hρ : ⟪w, v⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 := by
    refine abs_le.mp ?_
    calc |⟪w, v⟫_ℝ| ≤ ‖w‖ * ‖v‖ := abs_real_inner_le_norm w v
      _ = 1 := by rw [hw, hv, mul_one]
  rw [hlaw.integral_mul_eq_tsum_gaussianHermiteCoeff hρ hσ hσ',
    dualActivation_eq_tsum_gaussianHermiteCoeff]

/-- Term-by-term differentiability of the dual activation power series inside `(-R, R)`. -/
theorem hasDerivAt_dualActivation (σ σ' : ℝ → ℝ) {R : ℝ} (hR : 0 < R)
    (hsum : Summable fun p : ℕ ↦ ‖normHermiteCoeff σ p * normHermiteCoeff σ' p * p‖ * R ^ (p - 1))
    {u : ℝ} (hu : |u| < R) :
    HasDerivAt (dualActivation σ σ')
      (∑' p : ℕ, normHermiteCoeff σ p * normHermiteCoeff σ' p * p * u ^ (p - 1)) u := by
  let g : ℕ → ℝ → ℝ := fun p z ↦ normHermiteCoeff σ p * normHermiteCoeff σ' p * z ^ p
  let g' : ℕ → ℝ → ℝ := fun p z ↦ normHermiteCoeff σ p * normHermiteCoeff σ' p * p * z ^ (p - 1)
  have h0 : Summable fun p : ℕ ↦ g p 0 := by
    refine summable_of_ne_finset_zero (s := {0}) fun p hp ↦ ?_
    have hp0 : p ≠ 0 := Finset.notMem_singleton.mp hp
    simp only [g, zero_pow hp0, mul_zero]
  have hderiv : ∀ p : ℕ, ∀ z ∈ Metric.ball (0 : ℝ) R, HasDerivAt (g p) (g' p z) z := fun p z _ ↦
    ((hasDerivAt_pow p z).const_mul (normHermiteCoeff σ p * normHermiteCoeff σ' p)).congr_deriv
      (by ring)
  have hbound : ∀ p : ℕ, ∀ z ∈ Metric.ball (0 : ℝ) R,
      ‖g' p z‖ ≤ ‖normHermiteCoeff σ p * normHermiteCoeff σ' p * p‖ * R ^ (p - 1) := by
    intro p z hz
    have hzR : |z| ≤ R := (mem_ball_zero_iff.mp hz).le
    rw [show g' p z = (normHermiteCoeff σ p * normHermiteCoeff σ' p * p) * z ^ (p - 1) from by ring,
      norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hzR (p - 1)) (abs_nonneg _)
  have hres := hasDerivAt_tsum_of_isPreconnected hsum Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected hderiv hbound (Metric.mem_ball_self hR) h0
    (mem_ball_zero_iff.mpr hu)
  have hfun : dualActivation σ σ' =
      fun z ↦ ∑' p : ℕ, normHermiteCoeff σ p * normHermiteCoeff σ' p * z ^ p :=
    dualActivation_def σ σ'
  rw [hfun]
  exact hres

/-- Specialization of `dualActivation` when the right-hand activation is `normHermite p`. -/
theorem dualActivation_normHermite_right (σ : ℝ → ℝ) (p : ℕ) (u : ℝ) :
    dualActivation σ (normHermite p) u = normHermiteCoeff σ p * u ^ p := by
  rw [dualActivation_apply]
  have hcoeff : ∀ q : ℕ,
      normHermiteCoeff σ q * normHermiteCoeff (normHermite p) q * u ^ q =
        if q = p then normHermiteCoeff σ p * u ^ p else 0 := fun q ↦ by
    rw [normHermiteCoeff_normHermite p q]
    by_cases hqp : q = p
    · subst hqp; simp
    · simp [hqp, Ne.symm hqp]
  rw [tsum_congr hcoeff, tsum_ite_eq]

/-- Specialization of `dualActivation` when the left-hand activation is `normHermite p`. -/
theorem dualActivation_normHermite_left (p : ℕ) (σ' : ℝ → ℝ) (u : ℝ) :
    dualActivation (normHermite p) σ' u = normHermiteCoeff σ' p * u ^ p := by
  rw [dualActivation_apply]
  have hcoeff : ∀ q : ℕ,
      normHermiteCoeff (normHermite p) q * normHermiteCoeff σ' q * u ^ q =
        if q = p then normHermiteCoeff σ' p * u ^ p else 0 := fun q ↦ by
    rw [normHermiteCoeff_normHermite p q]
    by_cases hqp : q = p
    · subst hqp; simp
    · simp [hqp, Ne.symm hqp]
  rw [tsum_congr hcoeff, tsum_ite_eq]

/-- Self dual activation of `normHermite p` is `u ^ p`. -/
theorem dualActivation_normHermite_self (p : ℕ) (u : ℝ) :
    dualActivation (normHermite p) (normHermite p) u = u ^ p := by
  rw [dualActivation_normHermite_right]
  simp

/-- Orthogonal dual activation of distinct normalized Hermite polynomials vanishes identically. -/
theorem dualActivation_normHermite_ne {p q : ℕ} (hpq : p ≠ q) (u : ℝ) :
    dualActivation (normHermite p) (normHermite q) u = 0 := by
  rw [dualActivation_normHermite_right]
  simp [hpq]

end ProbabilityTheory
