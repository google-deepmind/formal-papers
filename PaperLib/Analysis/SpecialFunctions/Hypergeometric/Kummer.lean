module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Mathlib.Probability.Distributions.Beta

import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Kummer's Confluent Hypergeometric Function and Pochhammer–Beta Identities

This module establishes shared rising-factorial (Pochhammer) binomial identities, termwise Euler
Beta integration of power series, and the classical complex theory of Kummer's confluent
hypergeometric function `₁F₁(a; b; z)` alongside its regularized counterpart
`Complex.regularizedHGFun {a} {b} z`:

1. **Rising-factorial and Beta power-series identities**: Chu–Vandermonde's rising-factorial
   binomial identity `ascPochhammer_eval_add_eq_sum`, its alternating Kummer-transformation
   counterpart `sum_choose_neg_one_pow_ascPochhammer`, and dominated termwise Euler Beta
   integration `hasSum_beta_power_series`.
2. **Kummer's confluent hypergeometric function** (`Complex.kummerM`, `₁F₁`): special values,
   Gamma bridge to `Complex.regularizedHGFun {a} {b}`, entireness, termwise differentiation,
   Kummer's confluent differential equation, Euler's Beta integral (`0 < a < b`), and Kummer's
   first transformation `M(a, b, z) = exp z * M(b - a, b, -z)`.

## Main declarations

* `ascPochhammer_eval_add_eq_sum`, `sum_choose_neg_one_pow_ascPochhammer`,
  `hasSum_beta_power_series`.
* `Complex.kummerM`, `Complex.kummerM_def`, `Complex.kummerM_zero_right`,
  `Complex.kummerM_zero_left`, `Complex.hasSum_kummerM`,
  `Complex.kummerM_eq_Gamma_mul_regularizedHGFun`, `Complex.kummerM_self`.
* `Complex.analyticOnNhd_regularizedHGFun_singleton`, `Complex.analyticOnNhd_kummerM`,
  `Complex.hasDerivAt_regularizedHGFun_singleton`, `Complex.deriv_regularizedHGFun_singleton`,
  `Complex.hasDerivAt_kummerM`, `Complex.deriv_kummerM`,
  `Complex.regularizedHGFun_singleton_ode`, `Complex.kummerM_ode`.
* `Complex.regularizedHGFun_singleton_eq_euler_integral`, `Complex.kummerM_eq_euler_integral`,
  `Complex.regularizedHGFun_singleton_kummer_transform`, `Complex.kummerM_kummer_transform`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial
open scoped Interval Nat

section Helpers

private lemma eval_ascPochhammer_succ_left {R : Type*} [CommSemiring R] (n : ℕ) (a : R) :
    (ascPochhammer R (n + 1)).eval a = a * (ascPochhammer R n).eval (a + 1) := by
  have h1 : (X + 1 : R[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ R) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp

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
      rw [show n + 1 - k = (n - k) + 1 by omega, eval_ascPochhammer_succ_left]; ring
    have h2 : ∑ k ∈ range (n + 1), (n.choose k : R) *
        ((ascPochhammer R (k + 1)).eval a * (ascPochhammer R (n + 1 - (k + 1))).eval b) =
        a * (ascPochhammer R n).eval ((a + 1) + b) := by
      rw [ih (a + 1) b, mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [Nat.add_sub_add_right, eval_ascPochhammer_succ_left]; ring
    rw [h1, h2, show (a + 1) + b = a + b + 1 by ring, show a + (b + 1) = a + b + 1 by ring,
      eval_ascPochhammer_succ_left]; ring

/-- **Alternating Pochhammer binomial identity**: in any commutative ring,
`∑ k ∈ range (n + 1), n.choose k * (-1) ^ k * (b - a)_k * (b + k)_{n - k} = (a)_n`. -/
theorem sum_choose_neg_one_pow_ascPochhammer {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : R) * (-1 : R) ^ k *
      (ascPochhammer R k).eval (b - a) * (ascPochhammer R (n - k)).eval (b + k) =
      (ascPochhammer R n).eval a := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    have hsplit := sum_choose_mul n (fun k ↦ (-1 : R) ^ k *
      (ascPochhammer R k).eval (b - a) * (ascPochhammer R (n + 1 - k)).eval (b + k))
    simp only [nsmul_eq_mul, mul_assoc] at hsplit ⊢; rw [hsplit]
    have h1 : ∑ k ∈ range (n + 1), (n.choose k : R) * ((-1 : R) ^ k *
        ((ascPochhammer R k).eval (b - a) * (ascPochhammer R (n + 1 - k)).eval (b + k))) =
        (b + n) * (ascPochhammer R n).eval a := by
      rw [← ih a b, mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [show n + 1 - k = (n - k) + 1 by omega, ascPochhammer_succ_eval,
        show b + (k : R) + ((n - k : ℕ) : R) = b + n by rw [Nat.cast_sub hkn]; ring]; ring
    have h2 : ∑ k ∈ range (n + 1), (n.choose k : R) * ((-1 : R) ^ (k + 1) *
        ((ascPochhammer R (k + 1)).eval (b - a) *
          (ascPochhammer R (n + 1 - (k + 1))).eval (b + (k + 1 : ℕ)))) =
        -(b - a) * (ascPochhammer R n).eval a := by
      rw [← ih a (b + 1), mul_sum]; refine sum_congr rfl fun k _ ↦ ?_
      rw [Nat.add_sub_add_right, eval_ascPochhammer_succ_left, pow_succ,
        show b - a + 1 = (b + 1) - a by ring, Nat.cast_succ,
        show b + ((k : R) + 1) = (b + 1) + k by ring]; ring
    rw [h1, h2, ascPochhammer_succ_eval]; ring

private lemma ascPochhammer_eval_ne_zero {K : Type*} [Field K] {c : K} {n : ℕ}
    (hc : ∀ k < n, c + k ≠ 0) : (ascPochhammer K n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, hk, hkc⟩
  exact hc k hk (by linear_combination hkc)

private lemma choose_eq_factorial_mul_inv {K : Type*} [Field K] [CharZero K] {n k : ℕ}
    (hkn : k ≤ n) : (n.choose k : K) = (n ! : K) * ((k ! : K)⁻¹ * ((n - k)! : K)⁻¹) := by
  have hcast : ((n.choose k * k ! * (n - k)! : ℕ) : K) = (n ! : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  push_cast at hcast
  have hk_ne : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnk_ne : ((n - k)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  rw [← hcast]; field_simp [hk_ne, hnk_ne]

private lemma sum_range_mul_swap {R : Type*} [Semiring R] (f g : ℕ → R) (n : ℕ) :
    ∑ j ∈ range (n + 1), f j * g (n - j) = ∑ k ∈ range (n + 1), f (n - k) * g k := by
  rw [← sum_range_reflect (fun k ↦ f (n - k) * g k) (n + 1)]
  simp only [Nat.add_succ_sub_one, add_zero]
  exact sum_congr rfl fun j hj ↦ by rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (mem_range.mp hj))]

private lemma hasSum_mul_pow_shift₁ {𝕂 : Type*} [RCLike 𝕂] (g : ℕ → 𝕂) (z S : 𝕂)
    (hg : HasSum (fun m : ℕ ↦ g m * z ^ m) S) :
    HasSum (fun n : ℕ ↦ if n = 0 then 0 else g (n - 1) * z ^ n) (z * S) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, ↓reduceIte, sub_zero, Nat.add_one_ne_zero,
    Nat.add_sub_cancel]
  exact (hg.mul_left z).congr_fun fun m ↦ by rw [pow_succ]; ring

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
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hq ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩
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

private lemma regularizedHGFunCoeff_singleton (a b : ℂ) (n : ℕ) :
    regularizedHGFunCoeff {a} {b} n = (ascPochhammer ℂ n).eval a / (n ! * Gamma (b + n)) := by
  simp [regularizedHGFunCoeff]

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
  rw [kummerM_def, exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  refine tsum_congr fun n ↦ ?_
  have hne : (ascPochhammer ℂ n).eval b ≠ 0 := ascPochhammer_eval_ne_zero fun k _ ↦ hb k
  simp only [smul_eq_mul]; field_simp [hne]

/-- `Complex.regularizedHGFun {a} {b}` is entire on `ℂ` for all `a, b : ℂ`. -/
theorem analyticOnNhd_regularizedHGFun_singleton (a b : ℂ) :
    AnalyticOnNhd ℂ (regularizedHGFun {a} {b}) Set.univ :=
  analyticOnNhd_regularizedHGFun_of_card_le (by simp)

/-- `Complex.kummerM a b` is entire on `ℂ` whenever `b + n ≠ 0` for all `n : ℕ`. -/
theorem analyticOnNhd_kummerM (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) :
    AnalyticOnNhd ℂ (kummerM a b) Set.univ := by
  rw [funext (kummerM_eq_Gamma_mul_regularizedHGFun a hb)]
  exact analyticOnNhd_const.mul (analyticOnNhd_regularizedHGFun_singleton a b)

private lemma mul_succ_regularizedHGFunCoeff_singleton (a b : ℂ) (n : ℕ) :
    ((n : ℂ) + 1) * regularizedHGFunCoeff {a} {b} (n + 1) =
      a * regularizedHGFunCoeff {a + 1} {b + 1} n := by
  rw [regularizedHGFunCoeff_singleton, regularizedHGFunCoeff_singleton,
    eval_ascPochhammer_succ_left,
    Nat.factorial_succ, Nat.cast_succ, show b + ((n : ℂ) + 1) = b + 1 + n by ring]
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by norm_cast
  push_cast; field_simp [hn1]

/-- Termwise derivative of `Complex.regularizedHGFun {a} {b}` for all `a, b, z : ℂ`. -/
theorem hasDerivAt_regularizedHGFun_singleton (a b z : ℂ) :
    HasDerivAt (regularizedHGFun {a} {b}) (a * regularizedHGFun {a + 1} {b + 1} z) z := by
  have hdiff := (analyticOnNhd_regularizedHGFun_singleton a b z (Set.mem_univ z)).differentiableAt
  have hd := hasSum_deriv_regularizedHGFun (a := {a}) (b := {b}) (by simp) z
  have hrhs := (hasSum_regularizedHGFun (a := {a + 1}) (b := {b + 1}) (by simp) z).mul_left a
  have hval : deriv (regularizedHGFun {a} {b}) z = a * regularizedHGFun {a + 1} {b + 1} z :=
    hd.unique (hrhs.congr_fun fun n ↦ by
      rw [← mul_assoc, mul_succ_regularizedHGFunCoeff_singleton])
  exact hval ▸ hdiff.hasDerivAt

/-- Derivative formula
`deriv (Complex.regularizedHGFun {a} {b}) z = a * Complex.regularizedHGFun {a + 1} {b + 1} z`. -/
theorem deriv_regularizedHGFun_singleton (a b z : ℂ) :
    deriv (regularizedHGFun {a} {b}) z = a * regularizedHGFun {a + 1} {b + 1} z :=
  (hasDerivAt_regularizedHGFun_singleton a b z).deriv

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

private lemma kummer_coeff_recurrence (a b : ℂ) (n : ℕ) :
    (b + n) * (((n : ℂ) + 1) * regularizedHGFunCoeff {a} {b} (n + 1)) =
      (a + n) * regularizedHGFunCoeff {a} {b} n := by
  have hinv := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (b + n)
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by norm_cast
  rw [regularizedHGFunCoeff_singleton, regularizedHGFunCoeff_singleton, ascPochhammer_succ_eval,
    Nat.factorial_succ, Nat.cast_succ, ← add_assoc]
  push_cast; simp only [div_eq_mul_inv, mul_inv]
  calc (b + ↑n) * (((n : ℂ) + 1) *
        ((ascPochhammer ℂ n).eval a * (a + ↑n) *
          ((((n : ℂ) + 1)⁻¹ * (n ! : ℂ)⁻¹) * (Gamma (b + ↑n + 1))⁻¹)))
      = (ascPochhammer ℂ n).eval a * (a + ↑n) * (n ! : ℂ)⁻¹ *
          ((b + ↑n) * (Gamma (b + ↑n + 1))⁻¹ * (((n : ℂ) + 1) * ((n : ℂ) + 1)⁻¹)) := by ring
    _ = (a + ↑n) * ((ascPochhammer ℂ n).eval a * ((n ! : ℂ)⁻¹ * (Gamma (b + ↑n))⁻¹)) := by
        rw [← hinv, mul_inv_cancel₀ hn1, mul_one]; ring

/-- **Kummer's confluent differential equation (regularized form)** for all `a, b, z : ℂ`. -/
theorem regularizedHGFun_singleton_ode (a b z : ℂ) :
    z * deriv (deriv (regularizedHGFun {a} {b})) z +
      (b - z) * deriv (regularizedHGFun {a} {b}) z -
      a * regularizedHGFun {a} {b} z = 0 := by
  let f := regularizedHGFun {a} {b}
  let c := regularizedHGFunCoeff {a} {b}
  have hf0 : HasSum (fun n : ℕ ↦ c n * z ^ n) (f z) := hasSum_regularizedHGFun (by simp) z
  have hf1 : HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) * c (n + 1) * z ^ n) (deriv f z) :=
    hasSum_deriv_regularizedHGFun (by simp) z
  have hf2 : HasSum (fun m : ℕ ↦ ((m : ℂ) + 2) * ((m : ℂ) + 1) * c (m + 2) * z ^ m)
      (deriv (deriv f) z) := by
    rw [funext (deriv_regularizedHGFun_singleton a b), deriv_const_mul _
      (analyticOnNhd_regularizedHGFun_singleton (a + 1) (b + 1) z
        (Set.mem_univ z)).differentiableAt]
    refine ((hasSum_deriv_regularizedHGFun (a := {a + 1}) (b := {b + 1}) (by simp) z).mul_left
      a).congr_fun fun m ↦ ?_
    have hstep := mul_succ_regularizedHGFunCoeff_singleton a b (m + 1)
    dsimp only [c]; push_cast at hstep ⊢; linear_combination ((m : ℂ) + 1) * z ^ m * hstep
  have hzf2 : HasSum (fun n : ℕ ↦ (n : ℂ) * ((n : ℂ) + 1) * c (n + 1) * z ^ n)
      (z * deriv (deriv f) z) :=
    (hasSum_mul_pow_shift₁ _ z _ hf2).congr_fun fun n ↦ by
      cases n with
      | zero => simp
      | succ m => simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; push_cast; ring
  have hzf1 : HasSum (fun n : ℕ ↦ (n : ℂ) * c n * z ^ n) (z * deriv f z) :=
    (hasSum_mul_pow_shift₁ _ z _ hf1).congr_fun fun n ↦ by
      cases n with
      | zero => simp
      | succ m => simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; push_cast; ring
  have hcomb := (hzf2.add (hf1.mul_left b)).sub (hzf1.add (hf0.mul_left a))
  have heq := hcomb.unique ((hasSum_zero (α := ℂ)).congr_fun fun n ↦ by
    dsimp only [c]; linear_combination z ^ n * kummer_coeff_recurrence a b n)
  linear_combination heq

/-- **Kummer's confluent differential equation** when `b + n ≠ 0` for all `n : ℕ`. -/
theorem kummerM_ode (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (z : ℂ) :
    z * deriv (deriv (kummerM a b)) z + (b - z) * deriv (kummerM a b) z -
      a * kummerM a b z = 0 := by
  have hd1 : deriv (kummerM a b) = fun w ↦ Gamma b * deriv (regularizedHGFun {a} {b}) w := by
    ext w; rw [funext (kummerM_eq_Gamma_mul_regularizedHGFun a hb), deriv_const_mul _
      (analyticOnNhd_regularizedHGFun_singleton a b w (Set.mem_univ w)).differentiableAt]
  have hd2 : deriv (deriv (kummerM a b)) z =
      Gamma b * deriv (deriv (regularizedHGFun {a} {b})) z := by
    rw [hd1, deriv_const_mul]; rw [funext (deriv_regularizedHGFun_singleton a b)]
    exact ((analyticOnNhd_regularizedHGFun_singleton (a + 1) (b + 1) z
      (Set.mem_univ z)).differentiableAt).const_mul a
  rw [hd2, congr_fun hd1 z, kummerM_eq_Gamma_mul_regularizedHGFun a hb z]
  linear_combination Gamma b * regularizedHGFun_singleton_ode a b z

/-- **Euler's integral representation** for `Complex.regularizedHGFun {a} {b} z` (`0 < a < b`). -/
theorem regularizedHGFun_singleton_eq_euler_integral {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (z : ℂ) :
    regularizedHGFun {(a : ℂ)} {(b : ℂ)} z =
      (Real.Gamma a * Real.Gamma (b - a) : ℂ)⁻¹ *
        ∫ t in (0 : ℝ)..1,
          exp (z * t) * (t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((b - a : ℝ) - 1 : ℂ) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hc_norm : Summable (fun n : ℕ ↦ ‖z ^ n / (n ! : ℂ)‖) :=
    (Real.summable_pow_div_factorial ‖z‖).congr fun n ↦ by simp
  have hbeta := hasSum_beta_power_series ha hba hc_norm
    (f := fun t ↦ exp (z * t) * (t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((b - a : ℝ) - 1 : ℂ))
    fun t ⟨ht0, ht1⟩ ↦ by
      have hcpow1 : (t : ℂ) ^ ((a : ℂ) - 1) = ((t ^ (a - 1) : ℝ) : ℂ) := by
        rw [← ofReal_one, ← ofReal_sub, ofReal_cpow ht0.le]
      have hcpow2 : (1 - (t : ℂ)) ^ ((b - a : ℝ) - 1 : ℂ) =
          (((1 - t) ^ (b - a - 1) : ℝ) : ℂ) := by
        rw [← ofReal_one, ← ofReal_sub, ← ofReal_sub, ofReal_cpow (sub_pos.mpr ht1).le]
      have hexp : HasSum (fun n : ℕ ↦ (z * t) ^ n / (n ! : ℂ)) (exp (z * t)) := by
        rw [exp_eq_exp_ℂ]
        simpa only [div_eq_inv_mul, smul_eq_mul] using NormedSpace.expSeries_div_hasSum_exp (z * t)
      rw [hcpow1, hcpow2, mul_assoc, ← ofReal_mul]
      refine (hexp.mul_right ((t ^ (a - 1) * (1 - t) ^ (b - a - 1) : ℝ) : ℂ)).congr_fun fun n ↦ ?_
      rw [Complex.real_smul]; push_cast [mul_pow]; ring
  refine (hasSum_regularizedHGFun (a := {(a : ℂ)}) (b := {(b : ℂ)}) (by simp) z).unique
    ((hbeta.mul_left (Real.Gamma a * Real.Gamma (b - a) : ℂ)⁻¹).congr_fun fun n ↦ ?_)
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGba : Real.Gamma (b - a) ≠ 0 := (Real.Gamma_pos_of_pos hba).ne'
  have hGan : Real.Gamma (a + n) = (ascPochhammer ℝ n).eval a * Real.Gamma a :=
    (div_eq_iff hGa).mp
      (Real.Gamma_add_nat_div_Gamma_eq a fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hpochC : (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (a : ℂ) := by
    clear * -
    induction n with
    | zero => simp
    | succ k ih => simp [ascPochhammer_succ_eval, ih]
  rw [Complex.real_smul, ProbabilityTheory.beta, regularizedHGFunCoeff_singleton,
    show a + (n : ℝ) + (b - a) = b + n by ring, hGan]
  push_cast [← Gamma_ofReal, hpochC]
  have hGaC : Gamma (a : ℂ) ≠ 0 := by rw [Gamma_ofReal]; exact ofReal_ne_zero.mpr hGa
  have hGbaC : Gamma ((b : ℂ) - a) ≠ 0 := by
    rw [← ofReal_sub, Gamma_ofReal]; exact ofReal_ne_zero.mpr hGba
  field_simp [hGaC, hGbaC]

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
  rw [kummerM_eq_Gamma_mul_regularizedHGFun (a : ℂ) hb z,
    regularizedHGFun_singleton_eq_euler_integral ha hab z, Gamma_ofReal]
  push_cast; ring

/-- **Kummer's first transformation (regularized form)**: for all `a, b, z : ℂ`,
`regularizedHGFun {a} {b} z = exp z * regularizedHGFun {b - a} {b} (-z)`. -/
theorem regularizedHGFun_singleton_kummer_transform (a b z : ℂ) :
    regularizedHGFun {a} {b} z = exp z * regularizedHGFun {b - a} {b} (-z) := by
  let f : ℕ → ℂ := fun j ↦ z ^ j / (j ! : ℂ)
  let g : ℕ → ℂ := fun k ↦ regularizedHGFunCoeff {b - a} {b} k * (-z) ^ k
  have hf_norm : Summable (fun j ↦ ‖f j‖) :=
    (Real.summable_pow_div_factorial ‖z‖).congr fun j ↦ by simp [f]
  have hg_norm : Summable (fun k ↦ ‖g k‖) :=
    summable_norm_regularizedHGFun (a := {b - a}) (b := {b}) (by simp) (-z)
  have hexp : exp z = ∑' j, f j := by
    rw [exp_eq_exp_ℂ]
    simpa only [f, div_eq_inv_mul, smul_eq_mul] using
      (NormedSpace.expSeries_div_hasSum_exp z).tsum_eq.symm
  rw [hexp, (hasSum_regularizedHGFun (a := {b - a}) (b := {b}) (by simp) (-z)).tsum_eq.symm,
    (hasSum_regularizedHGFun (a := {a}) (b := {b}) (by simp) z).tsum_eq.symm,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm hg_norm]
  refine tsum_congr fun n ↦ ?_
  rw [sum_range_mul_swap]
  have hterm : ∀ k ∈ range (n + 1), f (n - k) * g k =
      ((n ! : ℂ)⁻¹ * (Gamma (b + n))⁻¹ * z ^ n) *
        ((n.choose k : ℂ) * (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (b - a) *
          (ascPochhammer ℂ (n - k)).eval (b + k)) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hG := Complex.inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add (b + k) (n - k)
    rw [show b + (k : ℂ) + ((n - k : ℕ) : ℂ) = b + n by rw [Nat.cast_sub hkn]; ring] at hG
    have hzpow : z ^ (n - k) * (-z) ^ k = (-1 : ℂ) ^ k * z ^ n := by
      rw [neg_eq_neg_one_mul z, mul_pow, mul_left_comm, ← pow_add, Nat.sub_add_cancel hkn]
    have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    simp only [f, g, regularizedHGFunCoeff_singleton, div_eq_mul_inv, mul_inv]
    calc z ^ (n - k) * ((n - k)! : ℂ)⁻¹ *
          ((ascPochhammer ℂ k).eval (b - a) * ((k ! : ℂ)⁻¹ * (Gamma (b + k))⁻¹) * (-z) ^ k)
        = (z ^ (n - k) * (-z) ^ k) * (((k ! : ℂ)⁻¹ * ((n - k)! : ℂ)⁻¹) *
            (Gamma (b + k))⁻¹ * (ascPochhammer ℂ k).eval (b - a)) := by ring
      _ = _ := by rw [hzpow, choose_eq_factorial_mul_inv hkn, hG]; field_simp [hn_ne]
  rw [sum_congr rfl hterm, ← mul_sum, sum_choose_neg_one_pow_ascPochhammer a b n,
    regularizedHGFunCoeff_singleton]; ring

/-- **Kummer's first transformation** when `b + n ≠ 0` for all `n : ℕ`. -/
theorem kummerM_kummer_transform (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (z : ℂ) :
    kummerM a b z = exp z * kummerM (b - a) b (-z) := by
  rw [kummerM_eq_Gamma_mul_regularizedHGFun a hb z,
    kummerM_eq_Gamma_mul_regularizedHGFun (b - a) hb (-z),
    regularizedHGFun_singleton_kummer_transform a b z]; ring

end Complex

end
