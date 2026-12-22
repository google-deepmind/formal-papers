module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Real Kummer Confluent Hypergeometric Asymptotics and Bessel Negative-Moment Kernels

This module develops the real-variable analytic theory and large-negative-argument asymptotics of
Kummer's confluent hypergeometric function `Real.kummerM`, together with the two-parameter Bessel
negative-moment kernel `Real.besselNegMoment`:

1. **Real Kummer confluent hypergeometric function (`Real.kummerM`)**: real-axis reality
   `Real.complex_kummerM_ofReal`, special values, Kummer's first transformation, derivatives,
   smoothness (`ContDiff ℝ ∞`), Kummer's confluent differential equation, Euler's Beta integral
   representation (`0 < a < b`), strict positivity on `ℝ`, and the unit upper bound on `(-∞, 0]`.
2. **Large-negative-argument asymptotics and two-sided algebraic bounds**: exact Laplace-type
   asymptotic `u ^ a * Real.kummerM a b (-u) → Real.Gamma b / Real.Gamma (b - a)` as `u → ∞` for
   `0 < a < b`, and uniform global two-sided comparison bounds against `(1 + u) ^ (-a)` on `[0, ∞)`.
3. **Bessel negative-moment kernel (`Real.besselNegMoment`)**: closed-form confluent
   hypergeometric expression for negative moments of Bessel processes, global two-sided comparison
   bounds against `(s + z ^ 2) ^ (-(η / 2))`, spatial and temporal derivative recurrences,
   the backward Kolmogorov PDE `∂_s U = (δ - 1) / (2 z) ∂_z U + (1 / 2) ∂_z^2 U`, time-derivative
   domination by the spatial derivative, uniform-in-`s` tail derivative bounds on `[R, ∞)`, and
   explicit positive and boundary-sharpness witnesses.

## Main declarations

* `Real.kummerM`, `Real.kummerM_def`, `Real.complex_kummerM_ofReal`, `Real.kummerM_zero_right`,
  `Real.kummerM_zero_left`, `Real.kummerM_self`, `Real.kummerM_kummer_transform`,
  `Real.hasDerivAt_kummerM`, `Real.deriv_kummerM`, `Real.contDiff_kummerM`,
  `Real.continuous_kummerM`, `Real.kummerM_ode`, `Real.kummerM_eq_euler_integral`,
  `Real.kummerM_pos`, `Real.kummerM_le_one`.
* `Real.tendsto_rpow_mul_kummerM_neg`, `Real.exists_bounds_kummerM_neg`.
* `Real.besselNegMoment`, `Real.besselNegMoment_def`, `Real.besselNegMoment_zero_right`,
  `Real.besselNegMoment_neg_right`, `Real.besselNegMoment_pos`,
  `Real.exists_bounds_besselNegMoment`, `Real.hasDerivAt_besselNegMoment_right`,
  `Real.deriv_besselNegMoment_right`, `Real.hasDerivAt_deriv_besselNegMoment_right`,
  `Real.deriv_deriv_besselNegMoment_right`, `Real.hasDerivAt_besselNegMoment_left`,
  `Real.deriv_besselNegMoment_left`, `Real.deriv_besselNegMoment_left_eq_pde`,
  `Real.contDiff_besselNegMoment_right`, `Real.exists_abs_deriv_besselNegMoment_left_le`,
  `Real.exists_uniform_deriv_bounds_besselNegMoment`.
* `Real.besselNegMoment_witness_pos`, `Real.kummerM_self_neg_tendsto_zero`.

## References

* Kalyan Chakraborty, Takao Komatsu, *Generalized hypergeometric Bernoulli numbers*,
  arXiv:2103.16124 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Topology
open scoped ContDiff Interval Nat

namespace Real

/-! ### Real Kummer Confluent Hypergeometric Function -/

/-- Real Kummer confluent hypergeometric function
`M(a, b, x) = Re(Complex.kummerM a b x)`. -/
def kummerM (a b x : ℝ) : ℝ :=
  (Complex.kummerM (a : ℂ) (b : ℂ) (x : ℂ)).re

/-- Defining formula for `Real.kummerM`. -/
theorem kummerM_def (a b x : ℝ) :
    kummerM a b x = (Complex.kummerM (a : ℂ) (b : ℂ) (x : ℂ)).re :=
  (rfl)

private lemma ofReal_ascPochhammer_eval (a : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (a : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_eval, ih]

private lemma ofReal_add_natCast_ne_zero {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (n : ℕ) :
    (b : ℂ) + n ≠ 0 := by
  exact_mod_cast hb n

private lemma add_natCast_ne_zero_of_pos {b : ℝ} (hb : 0 < b) (n : ℕ) : b + n ≠ 0 := by
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Every real-parameter, real-argument value of `Complex.kummerM` is real and coincides with
`(Real.kummerM a b x : ℂ)`. -/
theorem complex_kummerM_ofReal (a b x : ℝ) :
    Complex.kummerM (a : ℂ) (b : ℂ) (x : ℂ) = (kummerM a b x : ℂ) := by
  have hterm :
      (fun n : ℕ ↦ (ascPochhammer ℂ n).eval (a : ℂ) /
        ((ascPochhammer ℂ n).eval (b : ℂ) * (n ! : ℂ)) * (x : ℂ) ^ n) =
      fun n : ℕ ↦ ((((ascPochhammer ℝ n).eval a /
        ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * x ^ n : ℝ)) : ℂ) := by
    ext n; simp [ofReal_ascPochhammer_eval]
  have heq : Complex.kummerM (a : ℂ) (b : ℂ) (x : ℂ) =
      ((∑' n : ℕ, (ascPochhammer ℝ n).eval a /
        ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * x ^ n : ℝ) : ℂ) := by
    rw [Complex.kummerM_def, hterm, Complex.ofReal_tsum]
  rw [kummerM_def, heq, Complex.ofReal_re]

/-- Origin evaluation `Real.kummerM a b 0 = 1`. -/
@[simp, grind =]
theorem kummerM_zero_right (a b : ℝ) : kummerM a b 0 = 1 := by
  simp [kummerM_def]

/-- Zero first-parameter evaluation `Real.kummerM 0 b x = 1`. -/
@[simp, grind =]
theorem kummerM_zero_left (b x : ℝ) : kummerM 0 b x = 1 := by
  simp [kummerM_def]

/-- Diagonal evaluation `Real.kummerM b b x = Real.exp x` whenever `b + n ≠ 0` for all `n : ℕ`. -/
theorem kummerM_self {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (x : ℝ) :
    kummerM b b x = exp x := by
  rw [kummerM_def, Complex.kummerM_self (ofReal_add_natCast_ne_zero hb), ← Complex.ofReal_exp,
    Complex.ofReal_re]

/-- **Kummer's first transformation** on `ℝ`: `M(a, b, x) = exp x * M(b - a, b, -x)` whenever
`b + n ≠ 0` for all `n : ℕ`. -/
theorem kummerM_kummer_transform (a : ℝ) {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (x : ℝ) :
    kummerM a b x = exp x * kummerM (b - a) b (-x) := by
  have h := Complex.kummerM_kummer_transform (a : ℂ) (ofReal_add_natCast_ne_zero hb) (x : ℂ)
  rw [complex_kummerM_ofReal, ← Complex.ofReal_sub, ← Complex.ofReal_neg,
    complex_kummerM_ofReal, ← Complex.ofReal_exp, ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

/-- Derivative of `Real.kummerM a b` in `HasDerivAt` form when `b + n ≠ 0` for all `n : ℕ`. -/
theorem hasDerivAt_kummerM (a : ℝ) {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (x : ℝ) :
    HasDerivAt (kummerM a b) (a / b * kummerM (a + 1) (b + 1) x) x := by
  have hc : HasDerivAt (fun t : ℝ ↦ Complex.kummerM (a : ℂ) (b : ℂ) (t : ℂ))
      ((a : ℂ) / (b : ℂ) * Complex.kummerM ((a : ℂ) + 1) ((b : ℂ) + 1) (x : ℂ)) x := by
    simpa [mul_one] using
      (Complex.hasDerivAt_kummerM (a : ℂ) (ofReal_add_natCast_ne_zero hb) (x : ℂ)).comp_ofReal
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc).congr_deriv ?_
  change (((a : ℂ) / (b : ℂ) *
    Complex.kummerM ((a : ℂ) + 1) ((b : ℂ) + 1) (x : ℂ)).re) = _
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_add,
    complex_kummerM_ofReal, ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Derivative formula `deriv (Real.kummerM a b) x = a / b * Real.kummerM (a + 1) (b + 1) x`
when `b + n ≠ 0` for all `n : ℕ`. -/
theorem deriv_kummerM (a : ℝ) {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (x : ℝ) :
    deriv (kummerM a b) x = a / b * kummerM (a + 1) (b + 1) x :=
  (hasDerivAt_kummerM a hb x).deriv

/-- `Real.kummerM a b` is `C^∞`-smooth on `ℝ` whenever `b + n ≠ 0` for all `n : ℕ`. -/
theorem contDiff_kummerM (a : ℝ) {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) :
    ContDiff ℝ ∞ (kummerM a b) := by
  have hc : ContDiff ℝ ∞ (Complex.kummerM (a : ℂ) (b : ℂ)) :=
    ((Complex.analyticOnNhd_kummerM (a : ℂ) (ofReal_add_natCast_ne_zero hb)).contDiff
      (n := ∞)).restrict_scalars ℝ
  exact Complex.reCLM.contDiff.comp (hc.comp Complex.ofRealCLM.contDiff)

/-- `Real.kummerM a b` is continuous on `ℝ` whenever `b + n ≠ 0` for all `n : ℕ`. -/
theorem continuous_kummerM (a : ℝ) {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) :
    Continuous (kummerM a b) :=
  (contDiff_kummerM a hb).continuous

/-- **Kummer's confluent differential equation** on `ℝ`:
`x * M''(x) + (b - x) * M'(x) - a * M(x) = 0` whenever `b + n ≠ 0` for all `n : ℕ`. -/
theorem kummerM_ode (a : ℝ) {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (x : ℝ) :
    x * deriv (deriv (kummerM a b)) x + (b - x) * deriv (kummerM a b) x -
      a * kummerM a b x = 0 := by
  have hb1 : ∀ n : ℕ, (b + 1) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using hb (n + 1)
  have hd1 : deriv (kummerM a b) x = a / b * kummerM (a + 1) (b + 1) x :=
    deriv_kummerM a hb x
  have hd2 : deriv (deriv (kummerM a b)) x =
      a / b * ((a + 1) / (b + 1) * kummerM (a + 2) (b + 2) x) := by
    rw [funext (deriv_kummerM a hb),
      deriv_const_mul _ (hasDerivAt_kummerM (a + 1) hb1 x).differentiableAt,
      deriv_kummerM (a + 1) hb1 x]
    ring_nf
  have hodeC := Complex.kummerM_ode (a : ℂ) (ofReal_add_natCast_ne_zero hb) (x : ℂ)
  have hb1C : ∀ n : ℕ, ((b : ℂ) + 1) + n ≠ 0 := fun n ↦ by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact ofReal_add_natCast_ne_zero hb1 n
  have hd1C : deriv (Complex.kummerM (a : ℂ) (b : ℂ)) (x : ℂ) =
      (a : ℂ) / (b : ℂ) * Complex.kummerM ((a : ℂ) + 1) ((b : ℂ) + 1) (x : ℂ) :=
    Complex.deriv_kummerM (a : ℂ) (ofReal_add_natCast_ne_zero hb) (x : ℂ)
  have hd2C : deriv (deriv (Complex.kummerM (a : ℂ) (b : ℂ))) (x : ℂ) =
      (a : ℂ) / (b : ℂ) *
        (((a : ℂ) + 1) / ((b : ℂ) + 1) *
          Complex.kummerM ((a : ℂ) + 2) ((b : ℂ) + 2) (x : ℂ)) := by
    rw [funext (Complex.deriv_kummerM (a : ℂ) (ofReal_add_natCast_ne_zero hb)),
      deriv_const_mul _ (Complex.hasDerivAt_kummerM ((a : ℂ) + 1) hb1C (x : ℂ)).differentiableAt,
      Complex.deriv_kummerM ((a : ℂ) + 1) hb1C (x : ℂ)]
    ring_nf
  rw [hd2C, hd1C] at hodeC
  have hcast :
      (((x * (a / b * ((a + 1) / (b + 1) * kummerM (a + 2) (b + 2) x)) +
        (b - x) * (a / b * kummerM (a + 1) (b + 1) x) -
        a * kummerM a b x : ℝ)) : ℂ) = 0 := by
    push_cast
    rw [← complex_kummerM_ofReal, ← complex_kummerM_ofReal, ← complex_kummerM_ofReal]
    push_cast
    exact hodeC
  rw [hd2, hd1]
  exact Complex.ofReal_injective (by simpa using hcast)

/-- **Euler's integral representation** for `Real.kummerM` when `0 < a` and `a < b`:
`M(a, b, x) = Γ(b) / (Γ(a) * Γ(b - a)) *`
`∫ t in 0..1, exp (x * t) * t ^ (a - 1) * (1 - t) ^ (b - a - 1)`. -/
theorem kummerM_eq_euler_integral {a b : ℝ} (ha : 0 < a) (hab : a < b) (x : ℝ) :
    kummerM a b x =
      Gamma b / (Gamma a * Gamma (b - a)) *
        ∫ t in (0 : ℝ)..1, exp (x * t) * t ^ (a - 1) * (1 - t) ^ (b - a - 1) := by
  have hC := Complex.kummerM_eq_euler_integral ha hab (x : ℂ)
  rw [complex_kummerM_ofReal] at hC
  have hcongr : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
      Complex.exp ((x : ℂ) * (t : ℂ)) * (t : ℂ) ^ ((a : ℂ) - 1) *
        (1 - (t : ℂ)) ^ ((b - a : ℝ) - 1 : ℂ) =
      (((exp (x * t) * t ^ (a - 1) * (1 - t) ^ (b - a - 1) : ℝ)) : ℂ) := by
    rw [Set.uIoc_of_le zero_le_one]
    filter_upwards with t ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hcp1 : (t : ℂ) ^ ((a : ℂ) - 1) = ((t ^ (a - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow ht0]
    have hcp2 : (1 - (t : ℂ)) ^ ((b - a : ℝ) - 1 : ℂ) = (((1 - t) ^ (b - a - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
        Complex.ofReal_cpow ht1]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, hcp1, hcp2]
    push_cast; rfl
  rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_ofReal] at hC
  rw [← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_mul] at hC
  exact Complex.ofReal_injective hC

private lemma intervalIntegrable_exp_mul_beta {a q : ℝ} (ha : 0 < a) (hq : 0 < q) (x : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ exp (x * t) * t ^ (a - 1) * (1 - t) ^ (q - 1)) volume 0 1 := by
  have hw : IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (q - 1)) volume 0 1 :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hq
  have hcont : ContinuousOn (fun t : ℝ ↦ exp (x * t)) (Set.uIcc 0 1) :=
    (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  simpa only [mul_assoc] using hw.continuousOn_mul hcont

/-- Strict positivity `0 < Real.kummerM a b x` for all `0 < a < b` and all `x : ℝ`. -/
theorem kummerM_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) (x : ℝ) : 0 < kummerM a b x := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hb : 0 < b := ha.trans hab
  rw [kummerM_eq_euler_integral ha hab x]
  refine mul_pos (div_pos (Gamma_pos_of_pos hb)
    (mul_pos (Gamma_pos_of_pos ha) (Gamma_pos_of_pos hba))) ?_
  have hint := intervalIntegrable_exp_mul_beta ha hba x
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_pos_iff_support_of_nonneg_ae ?_ hint.1 |>.mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    positivity
  · have hsub : Set.Ioo (0 : ℝ) 1 ⊆
        Function.support (fun t : ℝ ↦ exp (x * t) * t ^ (a - 1) * (1 - t) ^ (b - a - 1)) ∩
          Set.Ioc 0 1 := by
      intro t ht
      refine ⟨?_, ht.1, ht.2.le⟩
      have hpos : 0 < exp (x * t) * t ^ (a - 1) * (1 - t) ^ (b - a - 1) :=
        mul_pos (mul_pos (exp_pos _) (rpow_pos_of_pos ht.1 _))
          (rpow_pos_of_pos (sub_pos.mpr ht.2) _)
      exact hpos.ne'
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)

/-- On `(-∞, 0]`, `Real.kummerM a b x ≤ 1` for all `0 < a < b`. -/
theorem kummerM_le_one {a b : ℝ} (ha : 0 < a) (hab : a < b) {x : ℝ} (hx : x ≤ 0) :
    kummerM a b x ≤ 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hb : 0 < b := ha.trans hab
  have hpref_pos : 0 < Gamma b / (Gamma a * Gamma (b - a)) :=
    div_pos (Gamma_pos_of_pos hb) (mul_pos (Gamma_pos_of_pos ha) (Gamma_pos_of_pos hba))
  have hint_exp := intervalIntegrable_exp_mul_beta ha hba x
  have hint_beta :
      IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - a - 1)) volume 0 1 :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hba
  have hle : ∫ t in (0 : ℝ)..1, exp (x * t) * t ^ (a - 1) * (1 - t) ^ (b - a - 1) ≤
      ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - a - 1) := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_exp hint_beta fun t ht ↦ ?_
    have hxt : exp (x * t) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hx ht.1)
    have hw : 0 ≤ t ^ (a - 1) * (1 - t) ^ (b - a - 1) :=
      mul_nonneg (rpow_nonneg ht.1 _) (rpow_nonneg (sub_nonneg.mpr ht.2) _)
    rw [mul_assoc]
    exact mul_le_of_le_one_left hw hxt
  rw [kummerM_eq_euler_integral ha hab x]
  calc Gamma b / (Gamma a * Gamma (b - a)) *
        ∫ t in (0 : ℝ)..1, exp (x * t) * t ^ (a - 1) * (1 - t) ^ (b - a - 1)
      ≤ Gamma b / (Gamma a * Gamma (b - a)) *
          ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - a - 1) :=
        mul_le_mul_of_nonneg_left hle hpref_pos.le
    _ = Gamma b / (Gamma a * Gamma (b - a)) * ProbabilityTheory.beta a (b - a) := by
        rw [TauCeti.integral_rpow_mul_one_sub_rpow ha hba]
    _ = 1 := by
        rw [ProbabilityTheory.beta, show a + (b - a) = b by ring]
        have hGa : Gamma a ≠ 0 := (Gamma_pos_of_pos ha).ne'
        have hGba : Gamma (b - a) ≠ 0 := (Gamma_pos_of_pos hba).ne'
        have hGb : Gamma b ≠ 0 := (Gamma_pos_of_pos hb).ne'
        field_simp [hGa, hGba, hGb]

/-! ### Large-Negative-Argument Asymptotics and Two-Sided Bounds -/

private lemma tendsto_rpow_mul_euler_first_half {a b : ℝ} (ha : 0 < a) :
    Tendsto
      (fun u : ℝ ↦ u ^ a * ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
        exp (-u * t) * t ^ (a - 1) * (1 - t) ^ (b - a - 1))
      atTop (𝓝 (Gamma a)) := by
  let C : ℝ := max 1 ((1 / 2 : ℝ) ^ (b - a - 1))
  let F : ℝ → ℝ → ℝ := fun u v ↦
    (Set.Ioc (0 : ℝ) (u / 2)).indicator
      (fun v ↦ exp (-v) * v ^ (a - 1) * (1 - v / u) ^ (b - a - 1)) v
  let bound : ℝ → ℝ := fun v ↦ C * (exp (-v) * v ^ (a - 1))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hF_eq : ∀ᶠ u : ℝ in atTop,
      u ^ a * ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
        exp (-u * t) * t ^ (a - 1) * (1 - t) ^ (b - a - 1) =
      ∫ v in Set.Ioi (0 : ℝ), F u v := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hu_ne : u ≠ 0 := hu.ne'
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun v : ℝ ↦ exp (-v) * v ^ (a - 1) * (1 - v / u) ^ (b - a - 1))
      (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) hu_ne
    have hmul0 : u * (0 : ℝ) = 0 := mul_zero u
    have hmul1 : u * (1 / 2 : ℝ) = u / 2 := by ring
    rw [hmul0, hmul1] at hcomp
    have hcongr : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) (1 / 2 : ℝ) →
        u ^ a * (exp (-u * t) * t ^ (a - 1) * (1 - t) ^ (b - a - 1)) =
        u * (exp (-(u * t)) * (u * t) ^ (a - 1) * (1 - (u * t) / u) ^ (b - a - 1)) := by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      filter_upwards with t ht
      have ht0 : 0 < t := ht.1
      rw [mul_rpow hu.le ht0.le, mul_div_cancel_left₀ t hu_ne, show -u * t = -(u * t) by ring]
      have hpow : u * u ^ (a - 1) = u ^ a := by
        rw [← rpow_one_add' hu.le (by linarith : (1 : ℝ) + (a - 1) ≠ 0),
          show 1 + (a - 1) = a by ring]
      calc u ^ a * (exp (-(u * t)) * t ^ (a - 1) * (1 - t) ^ (b - a - 1))
          = (u * u ^ (a - 1)) * (exp (-(u * t)) * t ^ (a - 1) * (1 - t) ^ (b - a - 1)) := by
            rw [hpow]
        _ = u * (exp (-(u * t)) * (u ^ (a - 1) * t ^ (a - 1)) * (1 - t) ^ (b - a - 1)) := by ring
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_congr_ae hcongr,
      intervalIntegral.integral_const_mul, hcomp, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hu_ne, one_mul,
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ u / 2)]
    have hsub : Set.Ioc (0 : ℝ) (u / 2) ⊆ Set.Ioi (0 : ℝ) := fun v hv ↦ hv.1
    dsimp only [F]
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
  refine (Tendsto.congr' (hF_eq.mono fun _ h ↦ h.symm) ?_)
  rw [Gamma_eq_integral ha]
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun u ↦ ?_
    have hmeas : Measurable (fun v : ℝ ↦ exp (-v) * v ^ (a - 1) * (1 - v / u) ^ (b - a - 1)) := by
      fun_prop
    exact (hmeas.indicator measurableSet_Ioc).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    dsimp only [F, bound]
    by_cases hmem : v ∈ Set.Ioc (0 : ℝ) (u / 2)
    · rw [Set.indicator_of_mem hmem]
      have hvu_le : v / u ≤ 1 / 2 := (div_le_iff₀ hu).mpr (by linarith [hmem.2])
      have hvu_nn : 0 ≤ v / u := div_nonneg hv.le hu.le
      have hbase_lo : (1 / 2 : ℝ) ≤ 1 - v / u := by linarith
      have hbase_hi : 1 - v / u ≤ 1 := by linarith
      have hrpow_le : (1 - v / u) ^ (b - a - 1) ≤ C := by
        rcases le_or_gt 0 (b - a - 1) with hexp | hexp
        · exact (rpow_le_one (by linarith) hbase_hi hexp).trans (le_max_left _ _)
        · exact (rpow_le_rpow_of_nonpos (by norm_num) hbase_lo hexp.le).trans (le_max_right _ _)
      have hnn : 0 ≤ exp (-v) * v ^ (a - 1) * (1 - v / u) ^ (b - a - 1) :=
        mul_nonneg (mul_nonneg (exp_pos _).le (rpow_nonneg hv.le _))
          (rpow_nonneg (by linarith) _)
      rw [Real.norm_of_nonneg hnn, mul_comm C]
      exact mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg (exp_pos _).le (rpow_nonneg hv.le _))
    · rw [Set.indicator_of_notMem hmem, norm_zero]
      exact mul_nonneg hC_pos.le (mul_nonneg (exp_pos _).le (rpow_nonneg hv.le _))
  · exact (GammaIntegral_convergent ha).const_mul C
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hmem_ev : ∀ᶠ u : ℝ in atTop, v ∈ Set.Ioc (0 : ℝ) (u / 2) := by
      filter_upwards [eventually_ge_atTop (2 * v)] with u hu
      exact ⟨hv, by linarith⟩
    have hev : ∀ᶠ u : ℝ in atTop,
        F u v = exp (-v) * v ^ (a - 1) * (1 - v / u) ^ (b - a - 1) := by
      filter_upwards [hmem_ev] with u hu
      exact Set.indicator_of_mem hu _
    refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
    have hdiv : Tendsto (fun u : ℝ ↦ v / u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hsub : Tendsto (fun u : ℝ ↦ 1 - v / u) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hdiv
    have hrpow : Tendsto (fun u : ℝ ↦ (1 - v / u) ^ (b - a - 1)) atTop (𝓝 1) := by
      have h :=
        (continuousAt_rpow_const (1 : ℝ) (b - a - 1) (Or.inl one_ne_zero)).tendsto.comp hsub
      simpa only [Function.comp_def, one_rpow] using h
    simpa using tendsto_const_nhds.mul hrpow

private lemma tendsto_rpow_mul_euler_second_half {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto
      (fun u : ℝ ↦ u ^ a * ∫ t in (1 / 2 : ℝ)..1,
        exp (-u * t) * t ^ (a - 1) * (1 - t) ^ (b - a - 1))
      atTop (𝓝 0) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hw_int : IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - a - 1))
      volume (1 / 2 : ℝ) 1 :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hba
  let I : ℝ := ∫ t in (1 / 2 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - a - 1)
  have hupper : Tendsto (fun u : ℝ ↦ (u ^ a * exp (-(1 / 2 : ℝ) * u)) * I) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a (1 / 2) (by norm_num)).mul_const I
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    refine mul_nonneg (rpow_nonneg hu _) ?_
    refine intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦ ?_
    exact mul_nonneg (mul_nonneg (exp_pos _).le (rpow_nonneg (by linarith [ht.1]) _))
      (rpow_nonneg (sub_nonneg.mpr ht.2) _)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    have hint_exp : IntervalIntegrable
        (fun t : ℝ ↦ exp (-u * t) * t ^ (a - 1) * (1 - t) ^ (b - a - 1)) volume (1 / 2 : ℝ) 1 := by
      have hcont : ContinuousOn (fun t : ℝ ↦ exp (-u * t)) (Set.uIcc (1 / 2 : ℝ) 1) :=
        (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      simpa only [mul_assoc] using hw_int.continuousOn_mul hcont
    have hle : ∫ t in (1 / 2 : ℝ)..1, exp (-u * t) * t ^ (a - 1) * (1 - t) ^ (b - a - 1) ≤
        exp (-(1 / 2 : ℝ) * u) * I := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by norm_num) hint_exp (hw_int.const_mul _)
        fun t ht ↦ ?_
      have hexp_le : exp (-u * t) ≤ exp (-(1 / 2 : ℝ) * u) :=
        exp_le_exp.mpr (by nlinarith [ht.1])
      have hw_nn : 0 ≤ t ^ (a - 1) * (1 - t) ^ (b - a - 1) :=
        mul_nonneg (rpow_nonneg (by linarith [ht.1]) _) (rpow_nonneg (sub_nonneg.mpr ht.2) _)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hexp_le hw_nn
    calc u ^ a * ∫ t in (1 / 2 : ℝ)..1, exp (-u * t) * t ^ (a - 1) * (1 - t) ^ (b - a - 1)
        ≤ u ^ a * (exp (-(1 / 2 : ℝ) * u) * I) := mul_le_mul_of_nonneg_left hle (rpow_nonneg hu _)
      _ = (u ^ a * exp (-(1 / 2 : ℝ) * u)) * I := by ring

/-- **Large-negative-argument asymptotic** for `Real.kummerM`: for `0 < a < b`,
`u ^ a * Real.kummerM a b (-u) → Real.Gamma b / Real.Gamma (b - a)` as `u → ∞`. -/
theorem tendsto_rpow_mul_kummerM_neg {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun u : ℝ ↦ u ^ a * kummerM a b (-u)) atTop (𝓝 (Gamma b / Gamma (b - a))) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h1 := tendsto_rpow_mul_euler_first_half (b := b) ha
  have h2 := tendsto_rpow_mul_euler_second_half ha hab
  have hsum : Tendsto
      (fun u : ℝ ↦ Gamma b / (Gamma a * Gamma (b - a)) *
        ((u ^ a * ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
            exp (-u * t) * t ^ (a - 1) * (1 - t) ^ (b - a - 1)) +
          u ^ a * ∫ t in (1 / 2 : ℝ)..1,
            exp (-u * t) * t ^ (a - 1) * (1 - t) ^ (b - a - 1)))
      atTop (𝓝 (Gamma b / (Gamma a * Gamma (b - a)) * (Gamma a + 0))) :=
    (h1.add h2).const_mul _
  have hlim : Gamma b / (Gamma a * Gamma (b - a)) * (Gamma a + 0) = Gamma b / Gamma (b - a) := by
    have hGa : Gamma a ≠ 0 := (Gamma_pos_of_pos ha).ne'
    have hGba : Gamma (b - a) ≠ 0 := (Gamma_pos_of_pos hba).ne'
    rw [add_zero]
    field_simp [hGa, hGba]
  rw [hlim] at hsum
  refine hsum.congr fun u ↦ ?_
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ exp (-u * t) * t ^ (a - 1) * (1 - t) ^ (b - a - 1)) volume 0 (1 / 2 : ℝ) := by
    have hw : IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - a - 1))
        volume (0 : ℝ) (1 / 2 : ℝ) :=
      TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hba
    have hcont : ContinuousOn (fun t : ℝ ↦ exp (-u * t)) (Set.uIcc (0 : ℝ) (1 / 2 : ℝ)) :=
      (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    simpa only [mul_assoc] using hw.continuousOn_mul hcont
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ exp (-u * t) * t ^ (a - 1) * (1 - t) ^ (b - a - 1)) volume (1 / 2 : ℝ) 1 := by
    have hw : IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - a - 1))
        volume (1 / 2 : ℝ) 1 :=
      TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hba
    have hcont : ContinuousOn (fun t : ℝ ↦ exp (-u * t)) (Set.uIcc (1 / 2 : ℝ) 1) :=
      (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    simpa only [mul_assoc] using hw.continuousOn_mul hcont
  rw [kummerM_eq_euler_integral ha hab (-u), ← mul_add,
    intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  ring

/-- **Global two-sided algebraic bounds** for `Real.kummerM a b (-u)` on `[0, ∞)` when `0 < a < b`:
there exist constants `c, C > 0` such that
`c * (1 + u) ^ (-a) ≤ Real.kummerM a b (-u) ≤ C * (1 + u) ^ (-a)` for all `u ≥ 0`. -/
theorem exists_bounds_kummerM_neg {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ c > 0, ∃ C > 0, ∀ u ≥ 0,
      c * (1 + u) ^ (-a) ≤ kummerM a b (-u) ∧ kummerM a b (-u) ≤ C * (1 + u) ^ (-a) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hb : 0 < b := ha.trans hab
  let L : ℝ := Gamma b / Gamma (b - a)
  have hL_pos : 0 < L := div_pos (Gamma_pos_of_pos hb) (Gamma_pos_of_pos hba)
  let g : ℝ → ℝ := fun u ↦ (1 + u) ^ a * kummerM a b (-u)
  have hg_tendsto : Tendsto g atTop (𝓝 L) := by
    have hratio : Tendsto (fun u : ℝ ↦ ((1 + u) / u) ^ a) atTop (𝓝 1) := by
      have h1 : Tendsto (fun u : ℝ ↦ 1 + u⁻¹) atTop (𝓝 (1 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
      have h2 : Tendsto (fun u : ℝ ↦ (1 + u⁻¹) ^ a) atTop (𝓝 1) := by
        have h := (continuousAt_rpow_const (1 : ℝ) a (Or.inl one_ne_zero)).tendsto.comp h1
        simpa only [Function.comp_def, one_rpow] using h
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      congr 1; field_simp [hu.ne']; ring
    have hprod : Tendsto (fun u : ℝ ↦ ((1 + u) / u) ^ a * (u ^ a * kummerM a b (-u)))
        atTop (𝓝 (1 * L)) :=
      hratio.mul (tendsto_rpow_mul_kummerM_neg ha hab)
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    dsimp only [g]
    rw [div_rpow (by linarith) hu.le, ← mul_assoc, div_mul_cancel₀ _ (rpow_pos_of_pos hu a).ne']
  have hev : ∀ᶠ u : ℝ in atTop, L / 2 ≤ g u ∧ g u ≤ 2 * L := by
    have hlo : ∀ᶠ u : ℝ in atTop, L / 2 < g u :=
      hg_tendsto.eventually (Ioi_mem_nhds (by linarith))
    have hhi : ∀ᶠ u : ℝ in atTop, g u < 2 * L :=
      hg_tendsto.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [hlo, hhi] with u h1 h2 using ⟨h1.le, h2.le⟩
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hev
  let R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  have hcont_g : ContinuousOn g (Set.Icc 0 R) := by
    have h1 : ContinuousOn (fun u : ℝ ↦ (1 + u) ^ a) (Set.Icc 0 R) := by
      refine ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn ?_
      intro u hu; left; linarith [hu.1]
    have h2 : ContinuousOn (fun u : ℝ ↦ kummerM a b (-u)) (Set.Icc 0 R) :=
      ((continuous_kummerM a (add_natCast_ne_zero_of_pos hb)).comp continuous_neg).continuousOn
    exact h1.mul h2
  have hne : (Set.Icc (0 : ℝ) R).Nonempty := ⟨0, le_rfl, hR_nn⟩
  obtain ⟨u_min, hu_min_mem, hu_min⟩ := isCompact_Icc.exists_isMinOn hne hcont_g
  obtain ⟨u_max, hu_max_mem, hu_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont_g
  have hmin_pos : 0 < g u_min :=
    mul_pos (rpow_pos_of_pos (by linarith [hu_min_mem.1]) a) (kummerM_pos ha hab (-u_min))
  have hmax_pos : 0 < g u_max :=
    mul_pos (rpow_pos_of_pos (by linarith [hu_max_mem.1]) a) (kummerM_pos ha hab (-u_max))
  refine ⟨min (g u_min) (L / 2), lt_min hmin_pos (by positivity),
    max (g u_max) (2 * L), lt_of_lt_of_le hmax_pos (le_max_left _ _), fun u hu ↦ ?_⟩
  have h1u : 0 < 1 + u := by linarith
  have hpow_pos : 0 < (1 + u) ^ a := rpow_pos_of_pos h1u a
  have hinv : (1 + u) ^ (-a) = ((1 + u) ^ a)⁻¹ := rpow_neg h1u.le a
  have hbounds : min (g u_min) (L / 2) ≤ g u ∧ g u ≤ max (g u_max) (2 * L) := by
    rcases le_or_gt u R with huR | huR
    · exact ⟨(min_le_left _ _).trans (hu_min ⟨hu, huR⟩),
        (hu_max ⟨hu, huR⟩).trans (le_max_left _ _)⟩
    · have huR₀ : R₀ ≤ u := (le_max_left _ _).trans huR.le
      exact ⟨(min_le_right _ _).trans (hR₀ u huR₀).1,
        (hR₀ u huR₀).2.trans (le_max_right _ _)⟩
  rw [hinv]
  constructor
  · calc min (g u_min) (L / 2) * ((1 + u) ^ a)⁻¹
        ≤ g u * ((1 + u) ^ a)⁻¹ := mul_le_mul_of_nonneg_right hbounds.1 (inv_nonneg.mpr hpow_pos.le)
      _ = kummerM a b (-u) := by
          dsimp only [g]; rw [mul_comm ((1 + u) ^ a), mul_assoc, mul_inv_cancel₀ hpow_pos.ne',
            mul_one]
  · calc kummerM a b (-u)
        = g u * ((1 + u) ^ a)⁻¹ := by
          dsimp only [g]; rw [mul_comm ((1 + u) ^ a), mul_assoc, mul_inv_cancel₀ hpow_pos.ne',
            mul_one]
      _ ≤ max (g u_max) (2 * L) * ((1 + u) ^ a)⁻¹ :=
          mul_le_mul_of_nonneg_right hbounds.2 (inv_nonneg.mpr hpow_pos.le)

/-! ### Bessel Negative-Moment Kernel -/

/-- Closed-form negative-moment kernel for a `δ`-dimensional Bessel process of negative exponent
`η` at time `s` and starting radius `z`:
`besselNegMoment δ η s z = (2 ^ (-(η / 2)) * Γ((δ - η) / 2) / Γ(δ / 2)) * s ^ (-(η / 2)) *`
`M(η / 2, δ / 2, -z ^ 2 / (2 * s))`. -/
def besselNegMoment (δ η s z : ℝ) : ℝ :=
  (2 ^ (-(η / 2)) * Gamma ((δ - η) / 2) / Gamma (δ / 2)) *
    s ^ (-(η / 2)) * kummerM (η / 2) (δ / 2) (-(z ^ 2) / (2 * s))

/-- Defining formula for `Real.besselNegMoment`. -/
theorem besselNegMoment_def (δ η s z : ℝ) :
    besselNegMoment δ η s z =
      (2 ^ (-(η / 2)) * Gamma ((δ - η) / 2) / Gamma (δ / 2)) *
        s ^ (-(η / 2)) * kummerM (η / 2) (δ / 2) (-(z ^ 2) / (2 * s)) :=
  (rfl)

/-- Origin spatial evaluation `besselNegMoment δ η s 0`. -/
@[simp, grind =]
theorem besselNegMoment_zero_right (δ η s : ℝ) :
    besselNegMoment δ η s 0 =
      (2 ^ (-(η / 2)) * Gamma ((δ - η) / 2) / Gamma (δ / 2)) * s ^ (-(η / 2)) := by
  simp [besselNegMoment_def]

/-- Even symmetry in the spatial coordinate `z`. -/
@[simp, grind =]
theorem besselNegMoment_neg_right (δ η s z : ℝ) :
    besselNegMoment δ η s (-z) = besselNegMoment δ η s z := by
  simp [besselNegMoment_def]

/-- Strict positivity `0 < Real.besselNegMoment δ η s z` for `0 < η < δ`, `0 < s`, and `z : ℝ`. -/
theorem besselNegMoment_pos {δ η s : ℝ} (hη : 0 < η) (hηδ : η < δ) (hs : 0 < s) (z : ℝ) :
    0 < besselNegMoment δ η s z := by
  have hδ : 0 < δ := hη.trans hηδ
  rw [besselNegMoment_def]
  refine mul_pos (mul_pos (div_pos (mul_pos (rpow_pos_of_pos zero_lt_two _)
    (Gamma_pos_of_pos (by linarith))) (Gamma_pos_of_pos (by linarith)))
    (rpow_pos_of_pos hs _)) ?_
  exact kummerM_pos (by linarith) (by linarith) _

/-- **Two-sided global comparison bounds** for `Real.besselNegMoment δ η s z`: for `0 < η < δ`,
there exist constants `c, C > 0` such that
`c * (s + z ^ 2) ^ (-(η / 2)) ≤ besselNegMoment δ η s z ≤ C * (s + z ^ 2) ^ (-(η / 2))`
for all `s > 0` and `z : ℝ`. -/
theorem exists_bounds_besselNegMoment {δ η : ℝ} (hη : 0 < η) (hηδ : η < δ) :
    ∃ c > 0, ∃ C > 0, ∀ s > 0, ∀ z : ℝ,
      c * (s + z ^ 2) ^ (-(η / 2)) ≤ besselNegMoment δ η s z ∧
        besselNegMoment δ η s z ≤ C * (s + z ^ 2) ^ (-(η / 2)) := by
  have hδ : 0 < δ := hη.trans hηδ
  obtain ⟨c₀, hc₀, C₀, hC₀, hbounds⟩ :=
    exists_bounds_kummerM_neg (a := η / 2) (b := δ / 2) (by linarith) (by linarith)
  let K : ℝ := 2 ^ (-(η / 2)) * Gamma ((δ - η) / 2) / Gamma (δ / 2)
  have hK_pos : 0 < K :=
    div_pos (mul_pos (rpow_pos_of_pos zero_lt_two _) (Gamma_pos_of_pos (by linarith)))
      (Gamma_pos_of_pos (by linarith))
  have h2_pos : 0 < (2 : ℝ) ^ (η / 2) := rpow_pos_of_pos zero_lt_two _
  refine ⟨K * c₀, mul_pos hK_pos hc₀, K * C₀ * 2 ^ (η / 2),
    mul_pos (mul_pos hK_pos hC₀) h2_pos, fun s hs z ↦ ?_⟩
  let u : ℝ := z ^ 2 / (2 * s)
  have hu : 0 ≤ u := by positivity
  obtain ⟨hlo, hhi⟩ := hbounds u hu
  have harg : -(z ^ 2) / (2 * s) = -u := by dsimp only [u]; ring
  have hsz_pos : 0 < s + z ^ 2 := by positivity
  have h1u_pos : 0 < 1 + u := by linarith
  have hscale : s * (1 + u) = s + z ^ 2 / 2 := by dsimp only [u]; field_simp [hs.ne']
  have hmul_pow : s ^ (-(η / 2)) * (1 + u) ^ (-(η / 2)) = (s + z ^ 2 / 2) ^ (-(η / 2)) := by
    rw [← mul_rpow hs.le h1u_pos.le, hscale]
  have hhalf_lo : (s + z ^ 2) / 2 ≤ s + z ^ 2 / 2 := by linarith
  have hhalf_hi : s + z ^ 2 / 2 ≤ s + z ^ 2 := by nlinarith [sq_nonneg z]
  have hpow_lo : (s + z ^ 2) ^ (-(η / 2)) ≤ (s + z ^ 2 / 2) ^ (-(η / 2)) :=
    rpow_le_rpow_of_nonpos (by positivity) hhalf_hi (by linarith)
  have hpow_hi : (s + z ^ 2 / 2) ^ (-(η / 2)) ≤ 2 ^ (η / 2) * (s + z ^ 2) ^ (-(η / 2)) := by
    have h1 : (s + z ^ 2 / 2) ^ (-(η / 2)) ≤ ((s + z ^ 2) / 2) ^ (-(η / 2)) :=
      rpow_le_rpow_of_nonpos (by positivity) hhalf_lo (by linarith)
    have h2 : ((s + z ^ 2) / 2) ^ (-(η / 2)) = 2 ^ (η / 2) * (s + z ^ 2) ^ (-(η / 2)) := by
      rw [div_rpow hsz_pos.le zero_le_two, rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
    exact h1.trans_eq h2
  rw [besselNegMoment_def, harg]
  have hs_pow_pos : 0 < s ^ (-(η / 2)) := rpow_pos_of_pos hs _
  constructor
  · calc K * c₀ * (s + z ^ 2) ^ (-(η / 2))
        ≤ K * c₀ * (s + z ^ 2 / 2) ^ (-(η / 2)) :=
          mul_le_mul_of_nonneg_left hpow_lo (mul_pos hK_pos hc₀).le
      _ = K * s ^ (-(η / 2)) * (c₀ * (1 + u) ^ (-(η / 2))) := by rw [← hmul_pow]; ring
      _ ≤ K * s ^ (-(η / 2)) * kummerM (η / 2) (δ / 2) (-u) :=
          mul_le_mul_of_nonneg_left hlo (mul_pos hK_pos hs_pow_pos).le
  · calc K * s ^ (-(η / 2)) * kummerM (η / 2) (δ / 2) (-u)
        ≤ K * s ^ (-(η / 2)) * (C₀ * (1 + u) ^ (-(η / 2))) :=
          mul_le_mul_of_nonneg_left hhi (mul_pos hK_pos hs_pow_pos).le
      _ = K * C₀ * (s + z ^ 2 / 2) ^ (-(η / 2)) := by rw [← hmul_pow]; ring
      _ ≤ K * C₀ * (2 ^ (η / 2) * (s + z ^ 2) ^ (-(η / 2))) :=
          mul_le_mul_of_nonneg_left hpow_hi (mul_pos hK_pos hC₀).le
      _ = K * C₀ * 2 ^ (η / 2) * (s + z ^ 2) ^ (-(η / 2)) := by ring

private lemma besselNegMoment_shift_const {δ η : ℝ} (hδ : 0 < δ) :
    (2 ^ (-(η / 2)) * Gamma ((δ - η) / 2) / Gamma (δ / 2)) * (η / 2 / (δ / 2)) =
      η * (2 ^ (-((η + 2) / 2)) * Gamma (((δ + 2) - (η + 2)) / 2) / Gamma ((δ + 2) / 2)) := by
  have hG : Gamma ((δ + 2) / 2) = (δ / 2) * Gamma (δ / 2) := by
    rw [show (δ + 2) / 2 = δ / 2 + 1 by ring, Gamma_add_one (by linarith)]
  have h2pow : (2 : ℝ) ^ (-((η + 2) / 2)) = (2 : ℝ) ^ (-(η / 2)) * 2⁻¹ := by
    rw [show -((η + 2) / 2) = -(η / 2) + (-1) by ring, rpow_add zero_lt_two, rpow_neg_one]
  have hGδ : Gamma (δ / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hsub : ((δ + 2) - (η + 2)) / 2 = (δ - η) / 2 := by ring
  rw [hsub, hG, h2pow]
  field_simp [hδ.ne', hGδ]

/-- First spatial derivative of `Real.besselNegMoment δ η s`:
`∂_z U_{δ, η}(s, z) = -η * z * U_{δ + 2, η + 2}(s, z)` for `0 < δ`, `0 < s`, and all `z : ℝ`. -/
theorem hasDerivAt_besselNegMoment_right {δ : ℝ} (hδ : 0 < δ) (η : ℝ) {s : ℝ} (hs : 0 < s)
    (z : ℝ) :
    HasDerivAt (besselNegMoment δ η s) (-η * z * besselNegMoment (δ + 2) (η + 2) s z) z := by
  have harg : HasDerivAt (fun w : ℝ ↦ -(w ^ 2) / (2 * s)) (-z / s) z := by
    have hsq : HasDerivAt (fun w : ℝ ↦ -(w ^ 2)) (-(2 * z)) z := by
      have h := (hasDerivAt_pow 2 z).neg
      simpa only [Pi.neg_def, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using h
    convert hsq.div_const (2 * s) using 1
    field_simp [hs.ne']
  have hM : HasDerivAt (fun w : ℝ ↦ kummerM (η / 2) (δ / 2) (-(w ^ 2) / (2 * s)))
      ((η / 2 / (δ / 2) * kummerM (η / 2 + 1) (δ / 2 + 1) (-(z ^ 2) / (2 * s))) * (-z / s)) z :=
    (hasDerivAt_kummerM (η / 2) (add_natCast_ne_zero_of_pos (by linarith)) _).comp z harg
  have hU : HasDerivAt (besselNegMoment δ η s)
      (((2 ^ (-(η / 2)) * Gamma ((δ - η) / 2) / Gamma (δ / 2)) * s ^ (-(η / 2))) *
        ((η / 2 / (δ / 2) * kummerM (η / 2 + 1) (δ / 2 + 1) (-(z ^ 2) / (2 * s))) *
          (-z / s))) z := by
    have heq : besselNegMoment δ η s =
        fun w : ℝ ↦ ((2 ^ (-(η / 2)) * Gamma ((δ - η) / 2) / Gamma (δ / 2)) * s ^ (-(η / 2))) *
          kummerM (η / 2) (δ / 2) (-(w ^ 2) / (2 * s)) :=
      funext fun w ↦ besselNegMoment_def δ η s w
    rw [heq]
    exact hM.const_mul _
  refine hU.congr_deriv ?_
  rw [besselNegMoment_def]
  have hspow : s ^ (-((η + 2) / 2)) = s ^ (-(η / 2)) * s⁻¹ := by
    rw [show -((η + 2) / 2) = -(η / 2) + (-1) by ring, rpow_add hs, rpow_neg_one]
  have hη1 : η / 2 + 1 = (η + 2) / 2 := by ring
  have hδ1 : δ / 2 + 1 = (δ + 2) / 2 := by ring
  rw [hη1, hδ1, hspow]
  have hconst := besselNegMoment_shift_const (η := η) hδ
  have hmul :
      (2 ^ (-(η / 2)) * Gamma ((δ - η) / 2) / Gamma (δ / 2)) * s ^ (-(η / 2)) *
        (η / 2 / (δ / 2) * kummerM ((η + 2) / 2) ((δ + 2) / 2) (-(z ^ 2) / (2 * s)) * (-z / s)) =
      -((2 ^ (-(η / 2)) * Gamma ((δ - η) / 2) / Gamma (δ / 2)) * (η / 2 / (δ / 2))) * z *
        (s ^ (-(η / 2)) * s⁻¹) * kummerM ((η + 2) / 2) ((δ + 2) / 2) (-(z ^ 2) / (2 * s)) := by
    field_simp [hs.ne']
  rw [hmul, hconst]
  ring

/-- First spatial derivative formula
`deriv (besselNegMoment δ η s) z = -η * z * besselNegMoment (δ + 2) (η + 2) s z`. -/
theorem deriv_besselNegMoment_right {δ : ℝ} (hδ : 0 < δ) (η : ℝ) {s : ℝ} (hs : 0 < s) (z : ℝ) :
    deriv (besselNegMoment δ η s) z = -η * z * besselNegMoment (δ + 2) (η + 2) s z :=
  (hasDerivAt_besselNegMoment_right hδ η hs z).deriv

/-- Second spatial derivative of `Real.besselNegMoment δ η s`:
`∂_z^2 U_{δ, η}(s, z) = -η * U_{δ + 2, η + 2}(s, z) +`
`η * (η + 2) * z ^ 2 * U_{δ + 4, η + 4}(s, z)`. -/
theorem hasDerivAt_deriv_besselNegMoment_right {δ : ℝ} (hδ : 0 < δ) (η : ℝ) {s : ℝ} (hs : 0 < s)
    (z : ℝ) :
    HasDerivAt (fun w ↦ deriv (besselNegMoment δ η s) w)
      (-η * besselNegMoment (δ + 2) (η + 2) s z +
        η * (η + 2) * z ^ 2 * besselNegMoment (δ + 4) (η + 4) s z) z := by
  have heq : (fun w ↦ deriv (besselNegMoment δ η s) w) =
      fun w ↦ (-η * w) * besselNegMoment (δ + 2) (η + 2) s w :=
    funext fun w ↦ by rw [deriv_besselNegMoment_right hδ η hs w]
  rw [heq]
  have h1 : HasDerivAt (fun w : ℝ ↦ -η * w) (-η) z := by
    simpa using (hasDerivAt_id z).const_mul (-η)
  have h2 := hasDerivAt_besselNegMoment_right (by linarith : 0 < δ + 2) (η + 2) hs z
  refine (h1.mul h2).congr_deriv ?_
  rw [show δ + 2 + 2 = δ + 4 by ring, show η + 2 + 2 = η + 4 by ring]
  ring

/-- Second spatial derivative formula for `Real.besselNegMoment δ η s`. -/
theorem deriv_deriv_besselNegMoment_right {δ : ℝ} (hδ : 0 < δ) (η : ℝ) {s : ℝ} (hs : 0 < s)
    (z : ℝ) :
    deriv (deriv (besselNegMoment δ η s)) z =
      -η * besselNegMoment (δ + 2) (η + 2) s z +
        η * (η + 2) * z ^ 2 * besselNegMoment (δ + 4) (η + 4) s z :=
  (hasDerivAt_deriv_besselNegMoment_right hδ η hs z).deriv

/-- Temporal derivative of `Real.besselNegMoment δ η · z` (singularity-free for all `z : ℝ`):
`∂_s U_{δ, η}(s, z) = -(η / 2) * δ * U_{δ + 2, η + 2}(s, z) +`
`(1 / 2) * η * (η + 2) * z ^ 2 * U_{δ + 4, η + 4}(s, z)`. -/
theorem hasDerivAt_besselNegMoment_left {δ : ℝ} (hδ : 0 < δ) (η : ℝ) {s : ℝ} (hs : 0 < s)
    (z : ℝ) :
    HasDerivAt (fun t ↦ besselNegMoment δ η t z)
      (-(η / 2) * δ * besselNegMoment (δ + 2) (η + 2) s z +
        (1 / 2) * η * (η + 2) * z ^ 2 * besselNegMoment (δ + 4) (η + 4) s z) s := by
  let K : ℝ := 2 ^ (-(η / 2)) * Gamma ((δ - η) / 2) / Gamma (δ / 2)
  let x : ℝ := -(z ^ 2) / (2 * s)
  have hspow : HasDerivAt (fun t : ℝ ↦ t ^ (-(η / 2))) (-(η / 2) * s ^ (-(η / 2) - 1)) s :=
    hasDerivAt_rpow_const (Or.inl hs.ne')
  have harg : HasDerivAt (fun t : ℝ ↦ -(z ^ 2) / (2 * t)) (z ^ 2 / (2 * s ^ 2)) s := by
    have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(s ^ 2)⁻¹) s := hasDerivAt_inv hs.ne'
    have hmul := hinv.const_mul (-(z ^ 2) / 2)
    have hfun : (fun t : ℝ ↦ -(z ^ 2) / 2 * t⁻¹) = fun t : ℝ ↦ -(z ^ 2) / (2 * t) := by
      ext t; ring
    rw [hfun] at hmul
    refine hmul.congr_deriv ?_
    field_simp [hs.ne']
  have hb : ∀ n : ℕ, δ / 2 + n ≠ 0 := add_natCast_ne_zero_of_pos (by linarith)
  have hb1 : ∀ n : ℕ, (δ / 2 + 1) + n ≠ 0 := add_natCast_ne_zero_of_pos (by linarith)
  have hM : HasDerivAt (fun t : ℝ ↦ kummerM (η / 2) (δ / 2) (-(z ^ 2) / (2 * t)))
      (deriv (kummerM (η / 2) (δ / 2)) x * (z ^ 2 / (2 * s ^ 2))) s := by
    have hd := hasDerivAt_kummerM (η / 2) hb x
    rw [← deriv_kummerM (η / 2) hb x] at hd
    exact hd.comp s harg
  have hU : HasDerivAt (fun t : ℝ ↦ besselNegMoment δ η t z)
      (K * (-(η / 2) * s ^ (-(η / 2) - 1) * kummerM (η / 2) (δ / 2) x +
        s ^ (-(η / 2)) * (deriv (kummerM (η / 2) (δ / 2)) x * (z ^ 2 / (2 * s ^ 2))))) s := by
    have heq : (fun t : ℝ ↦ besselNegMoment δ η t z) =
        fun t : ℝ ↦ K * (t ^ (-(η / 2)) * kummerM (η / 2) (δ / 2) (-(z ^ 2) / (2 * t))) := by
      ext t; simp [besselNegMoment_def, K, mul_assoc]
    rw [heq]
    exact (hspow.mul hM).const_mul K
  refine hU.congr_deriv ?_
  have hode := kummerM_ode (η / 2) hb x
  have hM1 : deriv (kummerM (η / 2) (δ / 2)) x =
      (η / 2) / (δ / 2) * kummerM ((η + 2) / 2) ((δ + 2) / 2) x := by
    rw [deriv_kummerM (η / 2) hb x, show η / 2 + 1 = (η + 2) / 2 by ring,
      show δ / 2 + 1 = (δ + 2) / 2 by ring]
  have hM2 : deriv (deriv (kummerM (η / 2) (δ / 2))) x =
      (η / 2) / (δ / 2) * (((η + 2) / 2) / ((δ + 2) / 2) *
        kummerM ((η + 4) / 2) ((δ + 4) / 2) x) := by
    rw [funext (deriv_kummerM (η / 2) hb),
      deriv_const_mul _ (hasDerivAt_kummerM (η / 2 + 1) hb1 x).differentiableAt,
      deriv_kummerM (η / 2 + 1) hb1 x, show η / 2 + 1 = (η + 2) / 2 by ring,
      show δ / 2 + 1 = (δ + 2) / 2 by ring, show (η + 2) / 2 + 1 = (η + 4) / 2 by ring,
      show (δ + 2) / 2 + 1 = (δ + 4) / 2 by ring]
  have hspow1 : s ^ (-(η / 2) - 1) = s ^ (-(η / 2)) * s⁻¹ := by
    rw [sub_eq_add_neg, rpow_add hs, rpow_neg_one]
  have hspow2 : s ^ (-((η + 2) / 2)) = s ^ (-(η / 2)) * s⁻¹ := by
    rw [show -((η + 2) / 2) = -(η / 2) + (-1) by ring, rpow_add hs, rpow_neg_one]
  have hspow4 : s ^ (-((η + 4) / 2)) = s ^ (-(η / 2)) * (s ^ 2)⁻¹ := by
    rw [show -((η + 4) / 2) = -(η / 2) + (-(2 : ℝ)) by ring, rpow_add hs,
      rpow_neg hs.le (2 : ℝ), rpow_two]
  have hstep1 : K * ((η / 2) / (δ / 2)) =
      η * (2 ^ (-((η + 2) / 2)) * Gamma (((δ + 2) - (η + 2)) / 2) / Gamma ((δ + 2) / 2)) :=
    besselNegMoment_shift_const hδ
  have hstep2 :
      (2 ^ (-((η + 2) / 2)) * Gamma (((δ + 2) - (η + 2)) / 2) / Gamma ((δ + 2) / 2)) *
        (((η + 2) / 2) / ((δ + 2) / 2)) =
      (η + 2) * (2 ^ (-((η + 4) / 2)) * Gamma (((δ + 4) - (η + 4)) / 2) / Gamma ((δ + 4) / 2)) := by
    have h := besselNegMoment_shift_const (η := η + 2) (by linarith : 0 < δ + 2)
    simpa only [show δ + 2 + 2 = δ + 4 by ring, show η + 2 + 2 = η + 4 by ring] using h
  have hK2 : K * ((η / 2) / (δ / 2) * (((η + 2) / 2) / ((δ + 2) / 2))) =
      η * (η + 2) * (2 ^ (-((η + 4) / 2)) * Gamma (((δ + 4) - (η + 4)) / 2) /
        Gamma ((δ + 4) / 2)) := by
    rw [← mul_assoc, hstep1, mul_assoc, hstep2]; ring
  -- Eliminate `-(η / 2) * M(x)` using Kummer's ODE `x M'' + (δ / 2 - x) M' - (η / 2) M = 0`.
  have hcomb :
      -(η / 2) * s ^ (-(η / 2) - 1) * kummerM (η / 2) (δ / 2) x +
        s ^ (-(η / 2)) * (deriv (kummerM (η / 2) (δ / 2)) x * (z ^ 2 / (2 * s ^ 2))) =
      s ^ (-(η / 2)) * s⁻¹ * (-(δ / 2) * deriv (kummerM (η / 2) (δ / 2)) x +
        (z ^ 2 / (2 * s)) * deriv (deriv (kummerM (η / 2) (δ / 2))) x) := by
    rw [hspow1]
    have hxdef : x = -(z ^ 2 / (2 * s)) := by dsimp only [x]; ring
    have hode' : -(η / 2) * kummerM (η / 2) (δ / 2) x =
        -x * deriv (deriv (kummerM (η / 2) (δ / 2))) x -
          (δ / 2 - x) * deriv (kummerM (η / 2) (δ / 2)) x := by
      linarith
    calc -(η / 2) * (s ^ (-(η / 2)) * s⁻¹) * kummerM (η / 2) (δ / 2) x +
          s ^ (-(η / 2)) * (deriv (kummerM (η / 2) (δ / 2)) x * (z ^ 2 / (2 * s ^ 2)))
        = s ^ (-(η / 2)) * s⁻¹ * (-(η / 2) * kummerM (η / 2) (δ / 2) x +
            (z ^ 2 / (2 * s)) * deriv (kummerM (η / 2) (δ / 2)) x) := by
          field_simp [hs.ne']
      _ = s ^ (-(η / 2)) * s⁻¹ * (-(δ / 2) * deriv (kummerM (η / 2) (δ / 2)) x +
            (z ^ 2 / (2 * s)) * deriv (deriv (kummerM (η / 2) (δ / 2))) x) := by
          rw [hode', hxdef]; ring
  rw [hcomb, hM1, hM2, besselNegMoment_def (δ + 2), besselNegMoment_def (δ + 4),
    hspow2, hspow4]
  calc K * (s ^ (-(η / 2)) * s⁻¹ *
        (-(δ / 2) * ((η / 2) / (δ / 2) * kummerM ((η + 2) / 2) ((δ + 2) / 2) x) +
          z ^ 2 / (2 * s) * ((η / 2) / (δ / 2) *
            (((η + 2) / 2) / ((δ + 2) / 2) * kummerM ((η + 4) / 2) ((δ + 4) / 2) x))))
      = -(δ / 2) * (K * ((η / 2) / (δ / 2))) * (s ^ (-(η / 2)) * s⁻¹) *
          kummerM ((η + 2) / 2) ((δ + 2) / 2) x +
        (1 / 2) * z ^ 2 * (K * ((η / 2) / (δ / 2) * (((η + 2) / 2) / ((δ + 2) / 2)))) *
          (s ^ (-(η / 2)) * (s ^ 2)⁻¹) * kummerM ((η + 4) / 2) ((δ + 4) / 2) x := by
        field_simp [hs.ne']
    _ = _ := by
        rw [hstep1, hK2]; dsimp only [x]; ring

/-- Temporal derivative formula for `Real.besselNegMoment`. -/
theorem deriv_besselNegMoment_left {δ : ℝ} (hδ : 0 < δ) (η : ℝ) {s : ℝ} (hs : 0 < s) (z : ℝ) :
    deriv (fun t ↦ besselNegMoment δ η t z) s =
      -(η / 2) * δ * besselNegMoment (δ + 2) (η + 2) s z +
        (1 / 2) * η * (η + 2) * z ^ 2 * besselNegMoment (δ + 4) (η + 4) s z :=
  (hasDerivAt_besselNegMoment_left hδ η hs z).deriv

/-- **Backward Kolmogorov PDE** for the Bessel negative-moment kernel: for `0 < δ`, `0 < s`,
and `z ≠ 0`, `∂_s U = (δ - 1) / (2 z) * ∂_z U + (1 / 2) * ∂_z^2 U`. -/
theorem deriv_besselNegMoment_left_eq_pde {δ : ℝ} (hδ : 0 < δ) (η : ℝ) {s : ℝ} (hs : 0 < s)
    {z : ℝ} (hz : z ≠ 0) :
    deriv (fun t ↦ besselNegMoment δ η t z) s =
      (δ - 1) / (2 * z) * deriv (besselNegMoment δ η s) z +
        (1 / 2) * deriv (deriv (besselNegMoment δ η s)) z := by
  rw [deriv_besselNegMoment_left hδ η hs z, deriv_besselNegMoment_right hδ η hs z,
    deriv_deriv_besselNegMoment_right hδ η hs z]
  field_simp [hz]
  ring

/-- For `0 < δ` and `s : ℝ`, `Real.besselNegMoment δ η s` is `C^2`-smooth on `ℝ`. -/
theorem contDiff_besselNegMoment_right {δ : ℝ} (hδ : 0 < δ) (η s : ℝ) :
    ContDiff ℝ 2 (besselNegMoment δ η s) := by
  have heq : besselNegMoment δ η s =
      fun z : ℝ ↦ ((2 ^ (-(η / 2)) * Gamma ((δ - η) / 2) / Gamma (δ / 2)) * s ^ (-(η / 2))) *
        kummerM (η / 2) (δ / 2) (-(z ^ 2) / (2 * s)) :=
    funext fun z ↦ besselNegMoment_def δ η s z
  have hM : ContDiff ℝ 2 (kummerM (η / 2) (δ / 2)) :=
    (contDiff_kummerM (η / 2) (add_natCast_ne_zero_of_pos (by linarith))).of_le (by simp)
  have harg : ContDiff ℝ 2 (fun z : ℝ ↦ -(z ^ 2) / (2 * s)) :=
    (contDiff_id.pow 2).neg.div_const (2 * s)
  rw [heq]
  exact contDiff_const.mul (hM.comp harg)

private lemma abs_neg_mul_besselNegMoment_add_le {δ η s z a₁ a₂ C₂ C₄ : ℝ}
    (hη : 0 < η) (hηδ : η < δ) (hs : 0 < s) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hC₂ : besselNegMoment (δ + 2) (η + 2) s z ≤ C₂ * (s + z ^ 2) ^ (-((η + 2) / 2)))
    (hC₄ : besselNegMoment (δ + 4) (η + 4) s z ≤ C₄ * (s + z ^ 2) ^ (-((η + 4) / 2))) :
    |-a₁ * besselNegMoment (δ + 2) (η + 2) s z +
        a₂ * z ^ 2 * besselNegMoment (δ + 4) (η + 4) s z| ≤
      (a₁ * C₂ + a₂ * C₄) * (s + z ^ 2) ^ (-((η + 2) / 2)) := by
  have hU₂ : 0 ≤ besselNegMoment (δ + 2) (η + 2) s z :=
    (besselNegMoment_pos (by linarith) (by linarith) hs z).le
  have hU₄ : 0 ≤ besselNegMoment (δ + 4) (η + 4) s z :=
    (besselNegMoment_pos (by linarith) (by linarith) hs z).le
  have hsz_pos : 0 < s + z ^ 2 := by positivity
  have hC₄_nn : 0 ≤ C₄ := by
    have hpow : 0 < (s + z ^ 2) ^ (-((η + 4) / 2)) := rpow_pos_of_pos hsz_pos _
    nlinarith
  have hpow_step : z ^ 2 * (s + z ^ 2) ^ (-((η + 4) / 2)) ≤ (s + z ^ 2) ^ (-((η + 2) / 2)) := by
    have hsplit : (s + z ^ 2) ^ (-((η + 4) / 2)) =
        (s + z ^ 2) ^ (-((η + 2) / 2)) * (s + z ^ 2)⁻¹ := by
      rw [show -((η + 4) / 2) = -((η + 2) / 2) + (-1) by ring, rpow_add hsz_pos, rpow_neg_one]
    rw [hsplit, ← mul_assoc, mul_comm (z ^ 2), mul_assoc]
    have hfrac : z ^ 2 * (s + z ^ 2)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hsz_pos, one_mul]; linarith
    exact mul_le_of_le_one_right (rpow_nonneg hsz_pos.le _) hfrac
  calc |-a₁ * besselNegMoment (δ + 2) (η + 2) s z +
          a₂ * z ^ 2 * besselNegMoment (δ + 4) (η + 4) s z|
      ≤ |-a₁ * besselNegMoment (δ + 2) (η + 2) s z| +
        |a₂ * z ^ 2 * besselNegMoment (δ + 4) (η + 4) s z| := abs_add_le _ _
    _ = a₁ * besselNegMoment (δ + 2) (η + 2) s z +
        a₂ * z ^ 2 * besselNegMoment (δ + 4) (η + 4) s z := by
        rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg ha₁ hU₂),
          abs_of_nonneg (by positivity)]
    _ ≤ a₁ * (C₂ * (s + z ^ 2) ^ (-((η + 2) / 2))) +
        a₂ * z ^ 2 * (C₄ * (s + z ^ 2) ^ (-((η + 4) / 2))) := by
        gcongr
    _ = a₁ * C₂ * (s + z ^ 2) ^ (-((η + 2) / 2)) +
        a₂ * C₄ * (z ^ 2 * (s + z ^ 2) ^ (-((η + 4) / 2))) := by ring
    _ ≤ a₁ * C₂ * (s + z ^ 2) ^ (-((η + 2) / 2)) +
        a₂ * C₄ * (s + z ^ 2) ^ (-((η + 2) / 2)) := by gcongr
    _ = (a₁ * C₂ + a₂ * C₄) * (s + z ^ 2) ^ (-((η + 2) / 2)) := by ring

/-- **Time-derivative domination by spatial derivative**: for `0 < η < δ`, there exists `C > 0`
such that `|∂_s U_{δ, η}(s, z)| ≤ C * z⁻¹ * |∂_z U_{δ, η}(s, z)|` for all `s > 0` and `z > 0`. -/
theorem exists_abs_deriv_besselNegMoment_left_le {δ η : ℝ} (hη : 0 < η) (hηδ : η < δ) :
    ∃ C > 0, ∀ s > 0, ∀ z > 0,
      |deriv (fun t ↦ besselNegMoment δ η t z) s| ≤
        C * z⁻¹ * |deriv (besselNegMoment δ η s) z| := by
  have hδ : 0 < δ := hη.trans hηδ
  obtain ⟨c₂, hc₂, C₂, hC₂, hb₂⟩ :=
    exists_bounds_besselNegMoment (δ := δ + 2) (η := η + 2) (by linarith) (by linarith)
  obtain ⟨_, _, C₄, hC₄, hb₄⟩ :=
    exists_bounds_besselNegMoment (δ := δ + 4) (η := η + 4) (by linarith) (by linarith)
  let A : ℝ := (η / 2 * δ) * C₂ + (1 / 2 * η * (η + 2)) * C₄
  have hA_pos : 0 < A := by positivity
  refine ⟨A / (η * c₂), div_pos hA_pos (mul_pos hη hc₂), fun s hs z hz ↦ ?_⟩
  rw [deriv_besselNegMoment_left hδ η hs z, deriv_besselNegMoment_right hδ η hs z]
  have hts_le :
      |-(η / 2) * δ * besselNegMoment (δ + 2) (η + 2) s z +
        (1 / 2) * η * (η + 2) * z ^ 2 * besselNegMoment (δ + 4) (η + 4) s z| ≤
      A * (s + z ^ 2) ^ (-((η + 2) / 2)) := by
    simpa only [neg_mul, mul_assoc, A] using
      abs_neg_mul_besselNegMoment_add_le hη hηδ hs (a₁ := η / 2 * δ) (a₂ := 1 / 2 * η * (η + 2))
        (by positivity) (by positivity) (hb₂ s hs z).2 (hb₄ s hs z).2
  have hU₂_pos : 0 < besselNegMoment (δ + 2) (η + 2) s z :=
    besselNegMoment_pos (by linarith) (by linarith) hs z
  have hsp_ge :
      η * c₂ * (s + z ^ 2) ^ (-((η + 2) / 2)) ≤
        z⁻¹ * |-η * z * besselNegMoment (δ + 2) (η + 2) s z| := by
    have hrew : z⁻¹ * (η * z * besselNegMoment (δ + 2) (η + 2) s z) =
        η * besselNegMoment (δ + 2) (η + 2) s z := by field_simp [hz.ne']
    rw [show -η * z * besselNegMoment (δ + 2) (η + 2) s z =
        -(η * z * besselNegMoment (δ + 2) (η + 2) s z) by ring, abs_neg,
      abs_of_pos (by positivity), hrew]
    calc η * c₂ * (s + z ^ 2) ^ (-((η + 2) / 2))
        = η * (c₂ * (s + z ^ 2) ^ (-((η + 2) / 2))) := by ring
      _ ≤ η * besselNegMoment (δ + 2) (η + 2) s z :=
          mul_le_mul_of_nonneg_left (hb₂ s hs z).1 hη.le
  calc |-(η / 2) * δ * besselNegMoment (δ + 2) (η + 2) s z +
          (1 / 2) * η * (η + 2) * z ^ 2 * besselNegMoment (δ + 4) (η + 4) s z|
      ≤ A * (s + z ^ 2) ^ (-((η + 2) / 2)) := hts_le
    _ = (A / (η * c₂)) * (η * c₂ * (s + z ^ 2) ^ (-((η + 2) / 2))) := by
        field_simp [hη.ne', hc₂.ne']
    _ ≤ (A / (η * c₂)) * (z⁻¹ * |-η * z * besselNegMoment (δ + 2) (η + 2) s z|) :=
        mul_le_mul_of_nonneg_left hsp_ge (div_pos hA_pos (mul_pos hη hc₂)).le
    _ = A / (η * c₂) * z⁻¹ * |-η * z * besselNegMoment (δ + 2) (η + 2) s z| := by ring

/-- **Uniform-in-`s` tail derivative bounds** on `[R, ∞)`: for `0 < η < δ` and `R > 0`, there
exists `C > 0` such that for all `s > 0` and `z ≥ R`,
`|∂_z U| ≤ C * R ^ (-(η + 1))`, `|∂_z^2 U| ≤ C * R ^ (-(η + 2))`, and
`|∂_s U| ≤ C * R ^ (-(η + 2))`. -/
theorem exists_uniform_deriv_bounds_besselNegMoment {δ η R : ℝ} (hη : 0 < η) (hηδ : η < δ)
    (hR : 0 < R) :
    ∃ C > 0, ∀ s > 0, ∀ z ≥ R,
      |deriv (besselNegMoment δ η s) z| ≤ C * R ^ (-(η + 1)) ∧
        |deriv (deriv (besselNegMoment δ η s)) z| ≤ C * R ^ (-(η + 2)) ∧
        |deriv (fun t ↦ besselNegMoment δ η t z) s| ≤ C * R ^ (-(η + 2)) := by
  have hδ : 0 < δ := hη.trans hηδ
  obtain ⟨_, _, C₂, hC₂, hb₂⟩ :=
    exists_bounds_besselNegMoment (δ := δ + 2) (η := η + 2) (by linarith) (by linarith)
  obtain ⟨_, _, C₄, hC₄, hb₄⟩ :=
    exists_bounds_besselNegMoment (δ := δ + 4) (η := η + 4) (by linarith) (by linarith)
  let C : ℝ := η * C₂ + (η / 2) * δ * C₂ + η * (η + 2) * C₄
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun s hs z hzR ↦ ?_⟩
  have hz : 0 < z := lt_of_lt_of_le hR hzR
  have hU₂_pos : 0 < besselNegMoment (δ + 2) (η + 2) s z :=
    besselNegMoment_pos (by linarith) (by linarith) hs z
  have hsq : (z ^ 2) ^ (-((η + 2) / 2)) = z ^ (-(η + 2)) := by
    rw [← rpow_natCast z 2, ← rpow_mul hz.le]; congr 1; ring
  have hsz_le_z2 : (s + z ^ 2) ^ (-((η + 2) / 2)) ≤ z ^ (-(η + 2)) :=
    (rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)).trans_eq hsq
  have hpow_z2 : (s + z ^ 2) ^ (-((η + 2) / 2)) ≤ R ^ (-(η + 2)) :=
    hsz_le_z2.trans (rpow_le_rpow_of_nonpos hR hzR (by linarith))
  have hpow_z1 : z * (s + z ^ 2) ^ (-((η + 2) / 2)) ≤ R ^ (-(η + 1)) := by
    have hmul : z * z ^ (-(η + 2)) = z ^ (-(η + 1)) := by
      rw [← rpow_one_add' hz.le (by linarith : (1 : ℝ) + -(η + 2) ≠ 0)]; congr 1; ring
    exact ((mul_le_mul_of_nonneg_left hsz_le_z2 hz.le).trans_eq hmul).trans
      (rpow_le_rpow_of_nonpos hR hzR (by linarith))
  refine ⟨?_, ?_, ?_⟩
  · rw [deriv_besselNegMoment_right hδ η hs z,
      show -η * z * besselNegMoment (δ + 2) (η + 2) s z =
        -(η * z * besselNegMoment (δ + 2) (η + 2) s z) by ring, abs_neg,
      abs_of_pos (by positivity)]
    calc η * z * besselNegMoment (δ + 2) (η + 2) s z
        ≤ η * z * (C₂ * (s + z ^ 2) ^ (-((η + 2) / 2))) :=
          mul_le_mul_of_nonneg_left (hb₂ s hs z).2 (by positivity)
      _ = η * C₂ * (z * (s + z ^ 2) ^ (-((η + 2) / 2))) := by ring
      _ ≤ η * C₂ * R ^ (-(η + 1)) := mul_le_mul_of_nonneg_left hpow_z1 (by positivity)
      _ ≤ C * R ^ (-(η + 1)) := mul_le_mul_of_nonneg_right
          (by dsimp only [C]; linarith [show 0 ≤ (η / 2) * δ * C₂ by positivity,
            show 0 ≤ η * (η + 2) * C₄ by positivity]) (rpow_nonneg hR.le _)
  · rw [deriv_deriv_besselNegMoment_right hδ η hs z]
    have h := abs_neg_mul_besselNegMoment_add_le hη hηδ hs (a₁ := η) (a₂ := η * (η + 2))
      hη.le (by positivity) (hb₂ s hs z).2 (hb₄ s hs z).2
    calc |-η * besselNegMoment (δ + 2) (η + 2) s z +
            η * (η + 2) * z ^ 2 * besselNegMoment (δ + 4) (η + 4) s z|
        ≤ (η * C₂ + η * (η + 2) * C₄) * (s + z ^ 2) ^ (-((η + 2) / 2)) := h
      _ ≤ (η * C₂ + η * (η + 2) * C₄) * R ^ (-(η + 2)) :=
          mul_le_mul_of_nonneg_left hpow_z2 (by positivity)
      _ ≤ C * R ^ (-(η + 2)) := mul_le_mul_of_nonneg_right
          (by dsimp only [C]; linarith [show 0 ≤ (η / 2) * δ * C₂ by positivity])
          (rpow_nonneg hR.le _)
  · rw [deriv_besselNegMoment_left hδ η hs z]
    have h := abs_neg_mul_besselNegMoment_add_le hη hηδ hs
      (a₁ := η / 2 * δ) (a₂ := 1 / 2 * η * (η + 2))
      (by positivity) (by positivity) (hb₂ s hs z).2 (hb₄ s hs z).2
    have h' : |-(η / 2) * δ * besselNegMoment (δ + 2) (η + 2) s z +
        (1 / 2) * η * (η + 2) * z ^ 2 * besselNegMoment (δ + 4) (η + 4) s z| ≤
        (η / 2 * δ * C₂ + 1 / 2 * η * (η + 2) * C₄) * (s + z ^ 2) ^ (-((η + 2) / 2)) := by
      simpa only [neg_mul, mul_assoc] using h
    calc |-(η / 2) * δ * besselNegMoment (δ + 2) (η + 2) s z +
            (1 / 2) * η * (η + 2) * z ^ 2 * besselNegMoment (δ + 4) (η + 4) s z|
        ≤ (η / 2 * δ * C₂ + 1 / 2 * η * (η + 2) * C₄) * (s + z ^ 2) ^ (-((η + 2) / 2)) := h'
      _ ≤ (η / 2 * δ * C₂ + 1 / 2 * η * (η + 2) * C₄) * R ^ (-(η + 2)) :=
          mul_le_mul_of_nonneg_left hpow_z2 (by positivity)
      _ ≤ C * R ^ (-(η + 2)) := mul_le_mul_of_nonneg_right
          (by dsimp only [C]; linarith [show 0 ≤ η * C₂ by positivity,
            show 0 ≤ 1 / 2 * η * (η + 2) * C₄ by positivity]) (rpow_nonneg hR.le _)

/-! ### Non-Vacuity and Boundary-Sharpness Witnesses -/

/-- Concrete positive witness: at `δ = 4`, `η = 2`, `s = 1`, `z = 0`,
`Real.besselNegMoment 4 2 1 0 = 1 / 2 > 0`. -/
theorem besselNegMoment_witness_pos : besselNegMoment 4 2 1 0 = 1 / 2 := by
  rw [besselNegMoment_zero_right]
  norm_num [Gamma_one, Gamma_two]

/-- Boundary-sharpness witness at `a = b = 1`: `Real.kummerM 1 1 (-u) = Real.exp (-u)` decays
exponentially faster than `(1 + u) ^ (-1)`, so no positive constant `c > 0` can satisfy
`c * (1 + u) ^ (-1) ≤ Real.kummerM 1 1 (-u)` for all `u ≥ 0`. -/
theorem kummerM_self_neg_tendsto_zero :
    Tendsto (fun u : ℝ ↦ (1 + u) * kummerM 1 1 (-u)) atTop (𝓝 0) ∧
      ¬ ∃ c > 0, ∀ u ≥ 0, c * (1 + u) ^ (-(1 : ℝ)) ≤ kummerM 1 1 (-u) := by
  have hM : ∀ u : ℝ, kummerM 1 1 (-u) = exp (-u) := fun u ↦
    kummerM_self (add_natCast_ne_zero_of_pos one_pos) (-u)
  have htend : Tendsto (fun u : ℝ ↦ (1 + u) * kummerM 1 1 (-u)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ exp (-u)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h2 : Tendsto (fun u : ℝ ↦ u * exp (-u)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 one_pos
    simpa [hM, add_mul] using h1.add h2
  refine ⟨htend, ?_⟩
  rintro ⟨c, hc, hbound⟩
  have hge : ∀ᶠ u : ℝ in atTop, c ≤ (1 + u) * kummerM 1 1 (-u) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    have h1u : 0 < 1 + u := by linarith
    have hb := hbound u hu
    rw [rpow_neg_one] at hb
    have hmul := mul_le_mul_of_nonneg_left hb h1u.le
    rwa [← mul_assoc, mul_comm (1 + u) c, mul_assoc, mul_inv_cancel₀ h1u.ne', mul_one] at hmul
  have hle : c ≤ 0 := ge_of_tendsto htend hge
  linarith

end Real

end
