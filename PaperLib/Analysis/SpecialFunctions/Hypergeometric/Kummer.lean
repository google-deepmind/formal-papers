module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.EulerIntegral
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Transformation
public import TauCeti.RingTheory.Polynomial.Pochhammer

import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# Kummer's Confluent Hypergeometric Function and Pochhammer–Beta Identities

This module establishes the Chu–Vandermonde rising-factorial binomial identity over commutative
semirings, termwise Euler Beta integration of Banach-space-valued power series, and the classical
complex theory of Kummer's confluent hypergeometric function `₁F₁(a; b; z)`, building on
`TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer`:

1. **Rising-factorial and Beta power-series identities**: Chu–Vandermonde's rising-factorial
   binomial identity `ascPochhammer_eval_add_eq_sum` over commutative semirings and dominated
   termwise Euler Beta integration `hasSum_beta_power_series` in general real Banach spaces.
2. **Kummer's confluent hypergeometric function** (`Complex.kummerM`, `₁F₁`): special values,
   Gamma bridge to `Complex.regularizedHGFun {a} {b}`, entireness, termwise differentiation,
   Kummer's confluent differential equation, Euler's Beta integral (`0 < a < b`), and Kummer's
   first transformation `M(a, b, z) = exp z * M(b - a, b, -z)`.

## Main declarations

* `ascPochhammer_eval_add_eq_sum`, `hasSum_beta_power_series`.
* `Complex.kummerM`, `Complex.kummerM_def`, `Complex.kummerM_zero_right`,
  `Complex.kummerM_zero_left`, `Complex.hasSum_kummerM`,
  `Complex.kummerM_eq_Gamma_mul_regularizedHGFun`, `Complex.kummerM_self`.
* `Complex.analyticOnNhd_regularizedHGFun_singleton`, `Complex.analyticOnNhd_kummerM`,
  `Complex.hasDerivAt_kummerM`, `Complex.deriv_kummerM`, `Complex.kummerM_ode`.
* `Complex.kummerM_eq_euler_integral`, `Complex.kummerM_kummer_transform`.

## References

* Sachin Bhalekar, Jayvant Patade, *Novel Special Function Obtained from a Delay Differential
  Equation*, arXiv:1608.03959 (2016) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial
open scoped Interval Nat

section Helpers

private lemma sum_choose_mul {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ k ∈ range (n + 2), (n + 1).choose k • f k =
      (∑ k ∈ range (n + 1), n.choose k • f k) + ∑ k ∈ range (n + 1), n.choose k • f (k + 1) := by
  rw [sum_range_succ' (fun k ↦ (n + 1).choose k • f k) (n + 1)]
  simp only [Nat.choose_succ_succ, Nat.choose_zero_right, add_smul, sum_add_distrib, one_smul]
  rw [sum_range_succ (fun k ↦ n.choose (k + 1) • f (k + 1)) n]
  simp only [Nat.choose_succ_self, zero_smul, add_zero]
  rw [sum_range_succ' (fun k ↦ n.choose k • f k) n]
  simp only [Nat.choose_zero_right, one_smul]; ac_rfl

/-- **Chu–Vandermonde rising-factorial binomial identity**: in any commutative semiring,
`(a + b)_n = ∑ k ∈ range (n + 1), n.choose k * (a)_k * (b)_{n - k}`. -/
theorem ascPochhammer_eval_add_eq_sum {R : Type*} [CommSemiring R] (a b : R) (n : ℕ) :
    (ascPochhammer R n).eval (a + b) =
      ∑ k ∈ range (n + 1), (n.choose k : R) *
        (ascPochhammer R k).eval a * (ascPochhammer R (n - k)).eval b := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    have hsplit := sum_choose_mul n
      (fun k ↦ (ascPochhammer R k).eval a * (ascPochhammer R (n + 1 - k)).eval b)
    simp only [nsmul_eq_mul, mul_assoc] at hsplit ⊢; rw [hsplit]
    have h1 : ∑ k ∈ range (n + 1), (n.choose k : R) *
        ((ascPochhammer R k).eval a * (ascPochhammer R (n + 1 - k)).eval b) =
        b * (ascPochhammer R n).eval (a + (b + 1)) := by
      rw [ih a (b + 1), mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
      have hk' := mem_range.mp hk
      rw [show n + 1 - k = (n - k) + 1 by omega, TauCeti.ascPochhammer_succ_eval_left]; ring
    have h2 : ∑ k ∈ range (n + 1), (n.choose k : R) *
        ((ascPochhammer R (k + 1)).eval a * (ascPochhammer R (n + 1 - (k + 1))).eval b) =
        a * (ascPochhammer R n).eval ((a + 1) + b) := by
      rw [ih (a + 1) b, mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [Nat.add_sub_add_right, TauCeti.ascPochhammer_succ_eval_left]; ring
    rw [h1, h2, show (a + 1) + b = a + b + 1 by ring, show a + (b + 1) = a + b + 1 by ring,
      TauCeti.ascPochhammer_succ_eval_left]; ring

/-- **Termwise Euler Beta integration of a power series**: for a Banach space `E` over `ℝ`,
positive parameters `a, q > 0`, and absolutely summable coefficients `c : ℕ → E`, integrating the
Beta-weighted power series `t ↦ ∑' n, (t ^ n * t ^ (a - 1) * (1 - t) ^ (q - 1)) • c n` over
`0..1` exchanges sum and integral to give `∑' n, ProbabilityTheory.beta (a + n) q • c n`. -/
theorem hasSum_beta_power_series {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a q : ℝ} (ha : 0 < a) (hq : 0 < q) {c : ℕ → E}
    (hc : Summable (fun n ↦ ‖c n‖)) {f : ℝ → E}
    (hf : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasSum (fun n : ℕ ↦ (t ^ n * (t ^ (a - 1) * (1 - t) ^ (q - 1))) • c n) (f t)) :
    HasSum (fun n : ℕ ↦ ProbabilityTheory.beta (a + n) q • c n) (∫ t in (0 : ℝ)..1, f t) := by
  let w : ℝ → ℝ := fun t ↦ t ^ (a - 1) * (1 - t) ^ (q - 1)
  have hw_int : IntervalIntegrable w volume 0 1 :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hq
  let F : ℕ → ℝ → E := fun n t ↦ (t ^ n * w t) • c n
  let B : ℕ → ℝ → ℝ := fun n t ↦ ‖c n‖ * w t
  have h_ae : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → t ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [Set.uIoc_of_le zero_le_one]
    filter_upwards [ae_iff.mpr (show volume {t : ℝ | ¬ t ≠ 1} = 0 by simp)] with t ht1 ht
    exact ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
  have hw_meas : AEStronglyMeasurable w (volume.restrict (Ι (0 : ℝ) 1)) := by
    rw [Set.uIoc_of_le zero_le_one]; exact hw_int.1.aestronglyMeasurable
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Ι (0 : ℝ) 1)) := fun n ↦
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul hw_meas).smul_const (c n)
  have h_bound : ∀ n, ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ‖F n t‖ ≤ B n t := fun n ↦ by
    filter_upwards [h_ae] with t ht hmem
    obtain ⟨ht0, ht1⟩ := ht hmem
    have hw_nn : 0 ≤ w t := by dsimp only [w]; positivity
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht0.le n) hw_nn), mul_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hw_nn (pow_le_one₀ ht0.le ht1.le))
      (norm_nonneg _)
  have h_sum_B : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → Summable (fun n ↦ B n t) :=
    Eventually.of_forall fun t _ ↦ hc.mul_right (w t)
  have h_int_B : IntervalIntegrable (fun t ↦ ∑' n, B n t) volume 0 1 := by
    have heq : (fun t ↦ ∑' n, B n t) = fun t ↦ (∑' n, ‖c n‖) * w t := funext fun _ ↦ tsum_mul_right
    rw [heq]; exact hw_int.const_mul _
  have h_lim : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → HasSum (fun n ↦ F n t) (f t) := by
    filter_upwards [h_ae] with t ht hmem using hf t (ht hmem)
  refine (intervalIntegral.hasSum_integral_of_dominated_convergence B hF_meas h_bound h_sum_B
    h_int_B h_lim).congr_fun fun n ↦ ?_
  have hcongr : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
      F n t = (t ^ (a + n - 1) * (1 - t) ^ (q - 1)) • c n := by
    filter_upwards [h_ae] with t ht hmem
    obtain ⟨ht0, _⟩ := ht hmem; dsimp only [F, w]
    rw [← mul_assoc, ← Real.rpow_natCast t n, ← Real.rpow_add ht0,
      show (n : ℝ) + (a - 1) = a + n - 1 by ring]
  rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_smul_const,
    TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) hq]

end Helpers

namespace Complex

/-- Kummer's confluent hypergeometric function
`₁F₁(a; b; z) = ∑' n, (a)_n / ((b)_n * n!) * z ^ n`. -/
def kummerM (a b z : ℂ) : ℂ :=
  ∑' n : ℕ, (ascPochhammer ℂ n).eval a / ((ascPochhammer ℂ n).eval b * (n ! : ℂ)) * z ^ n

/-- Defining series formula for `Complex.kummerM`. -/
theorem kummerM_def (a b z : ℂ) :
    kummerM a b z =
      ∑' n : ℕ, (ascPochhammer ℂ n).eval a / ((ascPochhammer ℂ n).eval b * (n ! : ℂ)) * z ^ n :=
  (rfl)

/-- Origin evaluation `Complex.kummerM a b 0 = 1`. -/
@[simp, grind =]
theorem kummerM_zero_right (a b : ℂ) : kummerM a b 0 = 1 := by
  rw [kummerM_def, tsum_eq_single 0]; · simp
  intro n hn; simp [zero_pow hn]

/-- Zero first-parameter evaluation `Complex.kummerM 0 b z = 1`. -/
@[simp, grind =]
theorem kummerM_zero_left (b z : ℂ) : kummerM 0 b z = 1 := by
  rw [kummerM_def, tsum_eq_single 0]; · simp
  intro n hn; simp [ascPochhammer_ne_zero_eval_zero ℂ hn]

private lemma Gamma_mul_regularizedHGFunCoeff_singleton (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0)
    (n : ℕ) :
    Gamma b * regularizedHGFunCoeff {a} {b} n =
      (ascPochhammer ℂ n).eval a / ((ascPochhammer ℂ n).eval b * (n ! : ℂ)) := by
  have hb' : ∀ k : ℕ, b ≠ -k := fun k hk ↦ hb k (by linear_combination hk)
  have hΓ : Gamma b ≠ 0 := Gamma_ne_zero hb'
  have hbn : Gamma (b + n) = (ascPochhammer ℂ n).eval b * Gamma b :=
    (div_eq_iff hΓ).mp (Gamma_add_nat_div_Gamma_eq (n := n) b hb')
  rw [regularizedHGFunCoeff_singleton, hbn]; field_simp [hΓ]

/-- When `b + n ≠ 0` for all `n : ℕ`, Kummer's power series converges to `Complex.kummerM a b z`. -/
theorem hasSum_kummerM (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (z : ℂ) :
    HasSum (fun n : ℕ ↦
      (ascPochhammer ℂ n).eval a / ((ascPochhammer ℂ n).eval b * (n ! : ℂ)) * z ^ n)
      (kummerM a b z) := by
  have hreg := ((hasSum_regularizedHGFun (a := {a}) (b := {b}) (by simp) z).mul_left
    (Gamma b)).congr_fun fun n ↦ by
      rw [← mul_assoc, Gamma_mul_regularizedHGFunCoeff_singleton a hb n]
  rw [kummerM_def]; exact hreg.summable.hasSum

/-- Gamma bridge `Complex.kummerM a b z = Complex.Gamma b * Complex.regularizedHGFun {a} {b} z`
whenever `b + n ≠ 0` for all `n : ℕ`. -/
theorem kummerM_eq_Gamma_mul_regularizedHGFun (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (z : ℂ) :
    kummerM a b z = Gamma b * regularizedHGFun {a} {b} z :=
  (hasSum_kummerM a hb z).unique
    (((hasSum_regularizedHGFun (a := {a}) (b := {b}) (by simp) z).mul_left (Gamma b)).congr_fun
      fun n ↦ by rw [← mul_assoc, Gamma_mul_regularizedHGFunCoeff_singleton a hb n])

/-- Diagonal evaluation `Complex.kummerM b b z = Complex.exp z` when `b + n ≠ 0` for all `n : ℕ`. -/
theorem kummerM_self {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (z : ℂ) : kummerM b b z = exp z := by
  have hb' : ∀ k : ℕ, b ≠ -k := fun k hk ↦ hb k (by linear_combination hk)
  rw [kummerM_eq_Gamma_mul_regularizedHGFun b hb z, regularizedHGFun_singleton_self,
    mul_div_cancel₀ _ (Gamma_ne_zero hb')]

/-- `Complex.regularizedHGFun {a} {b}` is entire on `ℂ` for all `a, b : ℂ`. -/
theorem analyticOnNhd_regularizedHGFun_singleton (a b : ℂ) :
    AnalyticOnNhd ℂ (regularizedHGFun {a} {b}) Set.univ :=
  analyticOnNhd_regularizedHGFun_of_card_le (by simp)

/-- `Complex.kummerM a b` is entire on `ℂ` whenever `b + n ≠ 0` for all `n : ℕ`. -/
theorem analyticOnNhd_kummerM (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) :
    AnalyticOnNhd ℂ (kummerM a b) Set.univ := by
  rw [funext (kummerM_eq_Gamma_mul_regularizedHGFun a hb)]
  exact analyticOnNhd_const.mul (analyticOnNhd_regularizedHGFun_singleton a b)

/-- Derivative of `Complex.kummerM a b` in `HasDerivAt` form when `b + n ≠ 0` for all `n : ℕ`. -/
theorem hasDerivAt_kummerM (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (z : ℂ) :
    HasDerivAt (kummerM a b) (a / b * kummerM (a + 1) (b + 1) z) z := by
  have hb0 : b ≠ 0 := by simpa using hb 0
  have hb1 : ∀ n : ℕ, b + 1 + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hb (n + 1)
  rw [funext (kummerM_eq_Gamma_mul_regularizedHGFun a hb)]
  refine ((hasDerivAt_regularizedHGFun_singleton a b z).const_mul (Gamma b)).congr_deriv ?_
  rw [kummerM_eq_Gamma_mul_regularizedHGFun (a + 1) hb1 z, Gamma_add_one b hb0]; field_simp [hb0]

/-- Derivative formula `deriv (Complex.kummerM a b) z = a / b * Complex.kummerM (a + 1) (b + 1) z`
when `b + n ≠ 0` for all `n : ℕ`. -/
theorem deriv_kummerM (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (z : ℂ) :
    deriv (kummerM a b) z = a / b * kummerM (a + 1) (b + 1) z :=
  (hasDerivAt_kummerM a hb z).deriv

/-- **Kummer's confluent differential equation** when `b + n ≠ 0` for all `n : ℕ`. -/
theorem kummerM_ode (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (z : ℂ) :
    z * deriv (deriv (kummerM a b)) z + (b - z) * deriv (kummerM a b) z -
      a * kummerM a b z = 0 := by
  have hd1 : deriv (kummerM a b) = fun w ↦ Gamma b * deriv (regularizedHGFun {a} {b}) w := by
    ext w; rw [funext (kummerM_eq_Gamma_mul_regularizedHGFun a hb), deriv_const_mul _
      (analyticOnNhd_regularizedHGFun_singleton a b w (Set.mem_univ w)).differentiableAt]
  have hd2 : deriv (deriv (kummerM a b)) z =
      Gamma b * deriv (deriv (regularizedHGFun {a} {b})) z := by
    rw [hd1, deriv_const_mul]; rw [deriv_regularizedHGFun_singleton a b]
    exact ((analyticOnNhd_regularizedHGFun_singleton (a + 1) (b + 1) z
      (Set.mem_univ z)).differentiableAt).const_mul a
  have hode : z * deriv (deriv (regularizedHGFun {a} {b})) z +
      (b - z) * deriv (regularizedHGFun {a} {b}) z - a * regularizedHGFun {a} {b} z = 0 :=
    regularizedHGFun_singleton_ode a b z
  rw [hd2, congr_fun hd1 z, kummerM_eq_Gamma_mul_regularizedHGFun a hb z]
  linear_combination Gamma b * hode

/-- **Euler's integral representation** for `Complex.kummerM` when `0 < a` and `a < b`. -/
theorem kummerM_eq_euler_integral {a b : ℝ} (ha : 0 < a) (hab : a < b) (z : ℂ) :
    kummerM (a : ℂ) (b : ℂ) z =
      (Real.Gamma b / (Real.Gamma a * Real.Gamma (b - a)) : ℂ) *
        ∫ t in (0 : ℝ)..1,
          exp (z * t) * (t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((b - a : ℝ) - 1 : ℂ) := by
  have hb_pos : 0 < b := ha.trans hab
  have hb : ∀ n : ℕ, (b : ℂ) + n ≠ 0 := fun n h ↦ by
    have hre := congr_arg Complex.re h
    simp only [add_re, ofReal_re, natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hint := regularizedHGFun_singleton_eq_integral (a := (a : ℂ)) (b := (b : ℂ))
    (by simpa using ha) (by simpa using hab) z
  rw [kummerM_eq_Gamma_mul_regularizedHGFun (a : ℂ) hb z, hint]
  have hfun : (fun t : ℝ ↦ (t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((b : ℂ) - (a : ℂ) - 1) *
      exp (z * (t : ℂ))) =
      fun t : ℝ ↦ exp (z * t) * (t : ℂ) ^ ((a : ℂ) - 1) *
        (1 - (t : ℂ)) ^ ((b - a : ℝ) - 1 : ℂ) := by
    ext t; push_cast; ring
  rw [hfun, ← ofReal_sub, Gamma_ofReal, Gamma_ofReal, Gamma_ofReal]
  push_cast; ring

/-- **Kummer's first transformation** when `b + n ≠ 0` for all `n : ℕ`. -/
theorem kummerM_kummer_transform (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (z : ℂ) :
    kummerM a b z = exp z * kummerM (b - a) b (-z) := by
  rw [kummerM_eq_Gamma_mul_regularizedHGFun a hb z,
    kummerM_eq_Gamma_mul_regularizedHGFun (b - a) hb (-z),
    regularizedHGFun_singleton_eq_exp_mul a b z]; ring

end Complex

end
