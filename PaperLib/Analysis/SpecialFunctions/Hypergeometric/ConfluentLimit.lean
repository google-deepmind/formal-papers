module

public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer

import PaperLib.Analysis.SpecialFunctions.Airy
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Confluent Hypergeometric Limit Function `₀F₁` and Kummer Limit

This module develops the classical complex and real theory of the confluent hypergeometric limit
function `₀F₁(; b; z) = ∑' n, z ^ n / ((b)_n * n!)` (`Complex.hypergeometric0F1`), its confluent
limit from Kummer's function `₁F₁(a; b; z / a)` as `‖a‖ → ∞`, its connection to Bessel functions
of the first kind, and its small-argument asymptotic expansion:

1. **Definition, convergence, and analyticity**: `Complex.hypergeometric0F1`, its Gamma bridge to
   `Complex.regularizedHGFun 0 {b}`, entireness on `ℂ`, termwise differentiation, the confluent
   limit differential equation `z w'' + b w' - w = 0` (both regularized and unregularized), and
   real-axis reality and series expansion.
2. **Confluent limit from Kummer's `₁F₁`**: dominated convergence along `comap norm atTop` on `ℂ`
   and along `atTop` on `ℝ` showing `kummerM a b (z / a) → hypergeometric0F1 b z`.
3. **Bessel function connection**: complex and real formulas linking `besselJ ν` and
   `hypergeometric0F1 (ν + 1) (-(z / 2) ^ 2)`.
4. **Small-argument asymptotics and closed-form witness**: `₀F₁(; b; z) = 1 + z / b + O(z ^ 2)`
   near `0` (complex and real) and the cosine specialization `₀F₁(; 1/2; -z^2 / 4) = cos z`.

## Main declarations

* `Complex.hypergeometric0F1`, `Complex.hypergeometric0F1_def`,
  `Complex.hypergeometric0F1_zero_right`, `Complex.hasSum_hypergeometric0F1`,
  `Complex.hypergeometric0F1_eq_Gamma_mul_regularizedHGFun`,
  `Complex.hypergeometric0F1_ofReal_im`, `Complex.hasSum_hypergeometric0F1_ofReal`.
* `Complex.analyticOnNhd_hypergeometric0F1`, `Complex.hasDerivAt_hypergeometric0F1`,
  `Complex.deriv_hypergeometric0F1`, `Complex.regularizedHGFun_zero_singleton_ode`,
  `Complex.hypergeometric0F1_ode`.
* `Complex.tendsto_kummerM_div_param`, `Complex.tendsto_kummerM_ofReal_div_atTop`.
* `Complex.besselJ_eq_cpow_mul_hypergeometric0F1_div_Gamma`,
  `Complex.hypergeometric0F1_neg_sq_div_four_eq_Gamma_mul_besselJ`,
  `Real.besselJ_eq_rpow_mul_hypergeometric0F1_div_Gamma`,
  `Real.hypergeometric0F1_re_neg_sq_div_four_eq_Gamma_mul_besselJ`.
* `Complex.hypergeometric0F1_isBigO_sub_one_add`,
  `Complex.hypergeometric0F1_re_isBigO_sub_one_add`,
  `Complex.hypergeometric0F1_one_half_neg_sq`.

## References

* Amin Aboubrahim, Anastasiia Minenkova, Tomas Yonkers, *Hypergeometric solutions to coupled
  Klein-Gordon equations in cosmology with small-field excursions*, arXiv:2610.18586 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Polynomial
open scoped Nat Topology

namespace Complex

/-! ### Definition, convergence, and Gamma bridge -/

/-- The confluent hypergeometric limit function
`₀F₁(; b; z) = ∑' n, z ^ n / ((b)_n * n!)`. -/
def hypergeometric0F1 (b z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ n / ((ascPochhammer ℂ n).eval b * (n ! : ℂ))

/-- Defining series formula for `Complex.hypergeometric0F1`. -/
theorem hypergeometric0F1_def (b z : ℂ) :
    hypergeometric0F1 b z = ∑' n : ℕ, z ^ n / ((ascPochhammer ℂ n).eval b * (n ! : ℂ)) :=
  (rfl)

/-- Origin evaluation `Complex.hypergeometric0F1 b 0 = 1`. -/
@[simp, grind =]
theorem hypergeometric0F1_zero_right (b : ℂ) : hypergeometric0F1 b 0 = 1 := by
  rw [hypergeometric0F1_def, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

private lemma ofReal_add_nat_ne_zero {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (n : ℕ) :
    (b : ℂ) + n ≠ 0 := by
  rw [← ofReal_natCast, ← ofReal_add]
  exact ofReal_ne_zero.mpr (hb n)

private lemma ofReal_ascPochhammer_eval (b : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval b : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (b : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_eval, ih]

private lemma Gamma_mul_regularizedHGFunCoeff_zero_singleton {b : ℂ}
    (hb : ∀ n : ℕ, b + n ≠ 0) (n : ℕ) :
    Gamma b * regularizedHGFunCoeff 0 {b} n =
      ((ascPochhammer ℂ n).eval b * (n ! : ℂ))⁻¹ := by
  have hb' : ∀ k : ℕ, b ≠ -k := fun k hk ↦ hb k (by linear_combination hk)
  have hΓ : Gamma b ≠ 0 := Gamma_ne_zero hb'
  have hbn : Gamma (b + n) = (ascPochhammer ℂ n).eval b * Gamma b :=
    (div_eq_iff hΓ).mp (Gamma_add_nat_div_Gamma_eq (n := n) b hb')
  rw [regularizedHGFunCoeff_zero_singleton, hbn]
  field_simp [hΓ]

/-- When `b + n ≠ 0` for all `n : ℕ`, the defining power series converges to
`Complex.hypergeometric0F1 b z`. -/
theorem hasSum_hypergeometric0F1 {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (z : ℂ) :
    HasSum (fun n : ℕ ↦ z ^ n / ((ascPochhammer ℂ n).eval b * (n ! : ℂ)))
      (hypergeometric0F1 b z) := by
  have hreg := ((hasSum_regularizedHGFun (a := 0) (b := {b}) (by simp) z).mul_left
    (Gamma b)).congr_fun fun n ↦ by
      rw [← mul_assoc, Gamma_mul_regularizedHGFunCoeff_zero_singleton hb n, ← div_eq_inv_mul]
  rw [hypergeometric0F1_def]
  exact hreg.summable.hasSum

/-- Gamma bridge `Complex.hypergeometric0F1 b z = Gamma b * Complex.regularizedHGFun 0 {b} z`
whenever `b + n ≠ 0` for all `n : ℕ`. -/
theorem hypergeometric0F1_eq_Gamma_mul_regularizedHGFun {b : ℂ}
    (hb : ∀ n : ℕ, b + n ≠ 0) (z : ℂ) :
    hypergeometric0F1 b z = Gamma b * regularizedHGFun 0 {b} z :=
  (hasSum_hypergeometric0F1 hb z).unique
    (((hasSum_regularizedHGFun (a := 0) (b := {b}) (by simp) z).mul_left (Gamma b)).congr_fun
      fun n ↦ by
        rw [← mul_assoc, Gamma_mul_regularizedHGFunCoeff_zero_singleton hb n, ← div_eq_inv_mul])

/-! ### Analyticity, derivatives, and differential equation -/

/-- `Complex.hypergeometric0F1 b` is entire on `ℂ` whenever `b + n ≠ 0` for all `n : ℕ`. -/
theorem analyticOnNhd_hypergeometric0F1 {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) :
    AnalyticOnNhd ℂ (hypergeometric0F1 b) Set.univ := by
  rw [funext (hypergeometric0F1_eq_Gamma_mul_regularizedHGFun hb)]
  exact analyticOnNhd_const.mul analyticOnNhd_regularizedHGFun_zero

/-- Termwise derivative of `Complex.hypergeometric0F1 b` when `b + n ≠ 0` for all `n : ℕ`. -/
theorem hasDerivAt_hypergeometric0F1 {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (z : ℂ) :
    HasDerivAt (hypergeometric0F1 b) (b⁻¹ * hypergeometric0F1 (b + 1) z) z := by
  have hb0 : b ≠ 0 := by simpa using hb 0
  have hb1 : ∀ n : ℕ, b + 1 + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hb (n + 1)
  rw [funext (hypergeometric0F1_eq_Gamma_mul_regularizedHGFun hb)]
  refine ((hasDerivAt_regularizedHGFun_zero_singleton b z).const_mul (Gamma b)).congr_deriv ?_
  rw [hypergeometric0F1_eq_Gamma_mul_regularizedHGFun hb1 z, Gamma_add_one b hb0]
  field_simp [hb0]

/-- Derivative formula
`deriv (Complex.hypergeometric0F1 b) z = b⁻¹ * Complex.hypergeometric0F1 (b + 1) z`
when `b + n ≠ 0` for all `n : ℕ`. -/
theorem deriv_hypergeometric0F1 {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (z : ℂ) :
    deriv (hypergeometric0F1 b) z = b⁻¹ * hypergeometric0F1 (b + 1) z :=
  (hasDerivAt_hypergeometric0F1 hb z).deriv

/-- **Confluent limit differential equation (regularized form)**: for all `b, z : ℂ`,
`z * F''(z) + b * F'(z) - F(z) = 0` where `F = Complex.regularizedHGFun 0 {b}`. -/
theorem regularizedHGFun_zero_singleton_ode (b z : ℂ) :
    z * deriv (deriv (regularizedHGFun 0 {b})) z +
      b * deriv (regularizedHGFun 0 {b}) z - regularizedHGFun 0 {b} z = 0 := by
  have hd1 : deriv (regularizedHGFun 0 {b}) = regularizedHGFun 0 {b + 1} :=
    funext (deriv_regularizedHGFun_zero_singleton b)
  rw [hd1, deriv_regularizedHGFun_zero_singleton (b + 1) z, show b + 1 + 1 = b + 2 by ring]
  linear_combination -regularizedHGFun_zero_singleton_eq_mul_add_mul b z

/-- **Confluent limit differential equation**: when `b + n ≠ 0` for all `n : ℕ`,
`z * w''(z) + b * w'(z) - w(z) = 0` for `w = Complex.hypergeometric0F1 b`. -/
theorem hypergeometric0F1_ode {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (z : ℂ) :
    z * deriv (deriv (hypergeometric0F1 b)) z +
      b * deriv (hypergeometric0F1 b) z - hypergeometric0F1 b z = 0 := by
  have hd1 : deriv (hypergeometric0F1 b) =
      fun w ↦ Gamma b * deriv (regularizedHGFun 0 {b}) w := by
    ext w
    rw [funext (hypergeometric0F1_eq_Gamma_mul_regularizedHGFun hb),
      deriv_const_mul _ (analyticAt_regularizedHGFun_zero w).differentiableAt]
  have hd2 : deriv (deriv (hypergeometric0F1 b)) z =
      Gamma b * deriv (deriv (regularizedHGFun 0 {b})) z := by
    rw [hd1, deriv_const_mul _ (by
      rw [funext (deriv_regularizedHGFun_zero_singleton b)]
      exact (analyticAt_regularizedHGFun_zero z).differentiableAt)]
  rw [hd2, congr_fun hd1 z, hypergeometric0F1_eq_Gamma_mul_regularizedHGFun hb z]
  linear_combination Gamma b * regularizedHGFun_zero_singleton_ode b z

/-! ### Real-axis reality and series expansion -/

/-- For real `b` with `b + n ≠ 0` for all `n : ℕ` and real `x`, `hypergeometric0F1 b x` is real. -/
theorem hypergeometric0F1_ofReal_im {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (x : ℝ) :
    (hypergeometric0F1 (b : ℂ) (x : ℂ)).im = 0 := by
  rw [hypergeometric0F1_eq_Gamma_mul_regularizedHGFun (ofReal_add_nat_ne_zero hb) (x : ℂ),
    Gamma_ofReal, mul_im, ofReal_im, regularizedHGFun_zero_singleton_ofReal_im b x]
  ring

/-- For real `b` with `b + n ≠ 0` for all `n : ℕ` and real `x`, the real series
`∑ x ^ n / ((b)_n * n!)` sums to `(Complex.hypergeometric0F1 b x).re`. -/
theorem hasSum_hypergeometric0F1_ofReal {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)))
      (hypergeometric0F1 (b : ℂ) (x : ℂ)).re := by
  have h := hasSum_re (hasSum_hypergeometric0F1 (ofReal_add_nat_ne_zero hb) (x : ℂ))
  refine h.congr_fun fun n ↦ ?_
  have heq : (x : ℂ) ^ n / ((ascPochhammer ℂ n).eval (b : ℂ) * (n ! : ℂ)) =
      ((x ^ n / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) : ℝ) : ℂ) := by
    push_cast [ofReal_ascPochhammer_eval]; rfl
  rw [heq, ofReal_re]

/-! ### Confluent limit from Kummer's `₁F₁` -/

private lemma norm_ascPochhammer_eval_le_factorial_mul_pow {a : ℂ} (ha : 1 ≤ ‖a‖) (n : ℕ) :
    ‖(ascPochhammer ℂ n).eval a‖ ≤ (n ! : ℝ) * ‖a‖ ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, norm_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      pow_succ]
    have hstep : ‖a + (k : ℂ)‖ ≤ ((k : ℝ) + 1) * ‖a‖ := by
      have hk : (k : ℝ) ≤ (k : ℝ) * ‖a‖ := le_mul_of_one_le_right (Nat.cast_nonneg k) ha
      calc ‖a + (k : ℂ)‖ ≤ ‖a‖ + ‖(k : ℂ)‖ := norm_add_le a (k : ℂ)
        _ = ‖a‖ + (k : ℝ) := by rw [Complex.norm_natCast]
        _ ≤ ‖a‖ + (k : ℝ) * ‖a‖ := by linarith
        _ = ((k : ℝ) + 1) * ‖a‖ := by ring
    calc ‖(ascPochhammer ℂ k).eval a‖ * ‖a + (k : ℂ)‖
        ≤ ((k ! : ℝ) * ‖a‖ ^ k) * (((k : ℝ) + 1) * ‖a‖) :=
          mul_le_mul ih hstep (norm_nonneg _) (by positivity)
      _ = ((k : ℝ) + 1) * (k ! : ℝ) * (‖a‖ ^ k * ‖a‖) := by ring

private lemma ascPochhammer_eval_div_pow {a : ℂ} (ha : a ≠ 0) (n : ℕ) :
    (ascPochhammer ℂ n).eval a / a ^ n = ∏ k ∈ range n, (1 + (k : ℂ) / a) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, pow_succ, prod_range_succ, ← ih, mul_div_mul_comm]
    congr 1
    field_simp [ha]

/-- **Confluent limit of Kummer's `₁F₁`**: when `b + n ≠ 0` for all `n : ℕ`,
`Complex.kummerM a b (z / a) → Complex.hypergeometric0F1 b z` as `‖a‖ → ∞`. -/
theorem tendsto_kummerM_div_param {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (z : ℂ) :
    Tendsto (fun a : ℂ ↦ kummerM a b (z / a)) (comap norm atTop)
      (𝓝 (hypergeometric0F1 b z)) := by
  simp_rw [kummerM_def, hypergeometric0F1_def]
  have hb' : ∀ k : ℕ, b ≠ -k := fun k hk ↦ hb k (by linear_combination hk)
  have hΓ : Gamma b ≠ 0 := Gamma_ne_zero hb'
  have hbound_sum : Summable (fun n : ℕ ↦ ‖z‖ ^ n / ‖(ascPochhammer ℂ n).eval b‖) := by
    refine ((summable_norm_regularizedHGFun (a := {1}) (b := {b}) (by simp) z).mul_left
      ‖Gamma b‖).congr fun n ↦ ?_
    have hbn : Gamma (b + n) = (ascPochhammer ℂ n).eval b * Gamma b :=
      (div_eq_iff hΓ).mp (Gamma_add_nat_div_Gamma_eq (n := n) b hb')
    rw [regularizedHGFunCoeff_one_singleton, norm_mul, norm_inv, norm_pow, hbn, norm_mul,
      mul_inv]
    have hΓn : ‖Gamma b‖ ≠ 0 := norm_ne_zero_iff.mpr hΓ
    field_simp [hΓn]
  have hnorm_atTop : Tendsto (norm : ℂ → ℝ) (comap norm atTop) atTop := tendsto_comap
  have hinv_zero : Tendsto (fun a : ℂ ↦ a⁻¹) (comap norm atTop) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_inv, Function.comp_def] using tendsto_inv_atTop_zero.comp hnorm_atTop
  refine tendsto_tsum_of_dominated_convergence hbound_sum (fun n ↦ ?_) ?_
  · have hprod : Tendsto (fun a : ℂ ↦ ∏ k ∈ range n, (1 + (k : ℂ) / a))
        (comap norm atTop) (𝓝 1) := by
      induction n with
      | zero => simp
      | succ m ih =>
        have hm : Tendsto (fun a : ℂ ↦ 1 + (m : ℂ) / a) (comap norm atTop) (𝓝 1) := by
          simpa only [div_eq_mul_inv, mul_zero, add_zero] using
            (hinv_zero.const_mul (m : ℂ)).const_add 1
        simpa only [prod_range_succ, mul_one] using ih.mul hm
    have hlim : Tendsto (fun a : ℂ ↦
        (∏ k ∈ range n, (1 + (k : ℂ) / a)) * (z ^ n / ((ascPochhammer ℂ n).eval b * (n ! : ℂ))))
        (comap norm atTop) (𝓝 (z ^ n / ((ascPochhammer ℂ n).eval b * (n ! : ℂ)))) := by
      simpa only [one_mul] using hprod.mul_const _
    refine hlim.congr' ?_
    filter_upwards [hnorm_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with a ha
    have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    rw [← ascPochhammer_eval_div_pow ha0 n, div_pow]
    ring
  · filter_upwards [hnorm_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with a ha n
    have ha_pos : 0 < ‖a‖ := by linarith
    have hn_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
    rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, norm_pow, norm_div]
    calc ‖(ascPochhammer ℂ n).eval a‖ / (‖(ascPochhammer ℂ n).eval b‖ * (n ! : ℝ)) *
          (‖z‖ / ‖a‖) ^ n
        ≤ ((n ! : ℝ) * ‖a‖ ^ n) / (‖(ascPochhammer ℂ n).eval b‖ * (n ! : ℝ)) *
          (‖z‖ / ‖a‖) ^ n := by
            gcongr
            exact norm_ascPochhammer_eval_le_factorial_mul_pow ha n
      _ = ‖z‖ ^ n / ‖(ascPochhammer ℂ n).eval b‖ := by
            rw [div_pow]
            have hap : ‖a‖ ^ n ≠ 0 := pow_ne_zero n ha_pos.ne'
            field_simp [hn_pos.ne', hap]

/-- **Real-parameter confluent limit of Kummer's `₁F₁`**: when `b + n ≠ 0` for all `n : ℕ`,
`Complex.kummerM (a : ℂ) b (z / a) → Complex.hypergeometric0F1 b z` as `a → ∞` in `ℝ`. -/
theorem tendsto_kummerM_ofReal_div_atTop {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (z : ℂ) :
    Tendsto (fun a : ℝ ↦ kummerM (a : ℂ) b (z / a)) atTop (𝓝 (hypergeometric0F1 b z)) := by
  refine (tendsto_kummerM_div_param hb z).comp ?_
  rw [tendsto_comap_iff]
  refine tendsto_id.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
  simp [Real.norm_of_nonneg ha]

/-! ### Bessel function connection (complex) -/

/-- Complex Bessel–`₀F₁` representation: when `ν + 1 + n ≠ 0` for all `n : ℕ`,
`J_ν(z) = (z / 2)^ν / Γ(ν + 1) * ₀F₁(; ν + 1; -(z / 2)^2)`. -/
theorem besselJ_eq_cpow_mul_hypergeometric0F1_div_Gamma {ν : ℂ}
    (hν : ∀ n : ℕ, ν + 1 + n ≠ 0) (z : ℂ) :
    besselJ ν z = (z / 2) ^ ν / Gamma (ν + 1) * hypergeometric0F1 (ν + 1) (-(z / 2) ^ 2) := by
  have hΓ : Gamma (ν + 1) ≠ 0 :=
    Gamma_ne_zero fun k hk ↦ hν k (by linear_combination hk)
  rw [besselJ_def, hypergeometric0F1_eq_Gamma_mul_regularizedHGFun hν (-(z / 2) ^ 2)]
  field_simp [hΓ]

/-- Inverse complex Bessel–`₀F₁` representation: when `ν + 1 + n ≠ 0` for all `n : ℕ` and `z ≠ 0`,
`₀F₁(; ν + 1; -z^2 / 4) = Γ(ν + 1) * (z / 2)^(-ν) * J_ν(z)`. -/
theorem hypergeometric0F1_neg_sq_div_four_eq_Gamma_mul_besselJ {ν : ℂ}
    (hν : ∀ n : ℕ, ν + 1 + n ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    hypergeometric0F1 (ν + 1) (-(z ^ 2 / 4)) = Gamma (ν + 1) * (z / 2) ^ (-ν) * besselJ ν z := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have hΓ : Gamma (ν + 1) ≠ 0 :=
    Gamma_ne_zero fun k hk ↦ hν k (by linear_combination hk)
  rw [besselJ_eq_cpow_mul_hypergeometric0F1_div_Gamma hν z,
    show -(z ^ 2 / 4) = -(z / 2) ^ 2 by ring,
    show Gamma (ν + 1) * (z / 2) ^ (-ν) *
      ((z / 2) ^ ν / Gamma (ν + 1) * hypergeometric0F1 (ν + 1) (-(z / 2) ^ 2)) =
      (Gamma (ν + 1) / Gamma (ν + 1)) * ((z / 2) ^ (-ν) * (z / 2) ^ ν) *
        hypergeometric0F1 (ν + 1) (-(z / 2) ^ 2) by ring,
    div_self hΓ, ← cpow_add _ _ hz2, neg_add_cancel, cpow_zero, one_mul, one_mul]

/-! ### Small-argument asymptotic expansion and cosine witness -/

/-- Small-argument quadratic remainder bound: when `b + n ≠ 0` for all `n : ℕ`,
`₀F₁(; b; z) - (1 + z / b) = O(z ^ 2)` as `z → 0`. -/
theorem hypergeometric0F1_isBigO_sub_one_add {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) :
    (fun z : ℂ ↦ hypergeometric0F1 b z - (1 + z / b)) =O[𝓝 0] (fun z : ℂ ↦ z ^ 2) := by
  have hsum_norm : ∀ w : ℂ,
      Summable (fun n : ℕ ↦ ‖w ^ n / ((ascPochhammer ℂ n).eval b * (n ! : ℂ))‖) := fun w ↦ by
    refine ((summable_norm_regularizedHGFun (a := 0) (b := {b}) (by simp) w).mul_left
      ‖Gamma b‖).congr fun n ↦ ?_
    rw [← norm_mul, ← mul_assoc, Gamma_mul_regularizedHGFunCoeff_zero_singleton hb n,
      ← div_eq_inv_mul]
  let C : ℝ := ∑' n : ℕ, ‖(1 : ℂ) ^ (n + 2) / ((ascPochhammer ℂ (n + 2)).eval b * ((n + 2)! : ℂ))‖
  have hC_sum : Summable
      (fun n : ℕ ↦ ‖(1 : ℂ) ^ (n + 2) / ((ascPochhammer ℂ (n + 2)).eval b * ((n + 2)! : ℂ))‖) :=
    (hsum_norm 1).comp_injective (add_left_injective 2)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one] with z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hsplit := ((hasSum_hypergeometric0F1 hb z).summable.sum_add_tsum_nat_add 2).symm
  rw [(hasSum_hypergeometric0F1 hb z).tsum_eq] at hsplit
  have hhead : ∑ i ∈ range 2, z ^ i / ((ascPochhammer ℂ i).eval b * (i ! : ℂ)) = 1 + z / b := by
    simp [sum_range_succ]
  have hsub : hypergeometric0F1 b z - (1 + z / b) =
      ∑' n : ℕ, z ^ (n + 2) / ((ascPochhammer ℂ (n + 2)).eval b * ((n + 2)! : ℂ)) := by
    rw [hsplit, hhead, add_sub_cancel_left]
  have htail_sum : Summable
      (fun n : ℕ ↦ ‖z ^ (n + 2) / ((ascPochhammer ℂ (n + 2)).eval b * ((n + 2)! : ℂ))‖) :=
    (hsum_norm z).comp_injective (add_left_injective 2)
  have hterm_le : ∀ n : ℕ,
      ‖z ^ (n + 2) / ((ascPochhammer ℂ (n + 2)).eval b * ((n + 2)! : ℂ))‖ ≤
        ‖z ^ 2‖ * ‖(1 : ℂ) ^ (n + 2) / ((ascPochhammer ℂ (n + 2)).eval b * ((n + 2)! : ℂ))‖ := by
    intro n
    simp only [one_pow, norm_div, norm_pow, norm_one]
    have hzn : ‖z‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
    calc ‖z‖ ^ (n + 2) / ‖(ascPochhammer ℂ (n + 2)).eval b * ((n + 2)! : ℂ)‖
        = ‖z‖ ^ 2 * (‖z‖ ^ n / ‖(ascPochhammer ℂ (n + 2)).eval b * ((n + 2)! : ℂ)‖) := by
          rw [pow_add]; ring
      _ ≤ ‖z‖ ^ 2 * (1 / ‖(ascPochhammer ℂ (n + 2)).eval b * ((n + 2)! : ℂ)‖) := by gcongr
  rw [hsub]
  calc ‖∑' n : ℕ, z ^ (n + 2) / ((ascPochhammer ℂ (n + 2)).eval b * ((n + 2)! : ℂ))‖
      ≤ ∑' n : ℕ, ‖z ^ (n + 2) / ((ascPochhammer ℂ (n + 2)).eval b * ((n + 2)! : ℂ))‖ :=
        norm_tsum_le_tsum_norm htail_sum
    _ ≤ ∑' n : ℕ, ‖z ^ 2‖ *
          ‖(1 : ℂ) ^ (n + 2) / ((ascPochhammer ℂ (n + 2)).eval b * ((n + 2)! : ℂ))‖ :=
        htail_sum.tsum_le_tsum hterm_le (hC_sum.mul_left _)
    _ = C * ‖z ^ 2‖ := by rw [tsum_mul_left, mul_comm]

/-- Real small-argument quadratic remainder bound: when `b + n ≠ 0` for all `n : ℕ`,
`(₀F₁(; b; x)).re - (1 + x / b) = O(x ^ 2)` as `x → 0` in `ℝ`. -/
theorem hypergeometric0F1_re_isBigO_sub_one_add {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) :
    (fun x : ℝ ↦ (hypergeometric0F1 (b : ℂ) (x : ℂ)).re - (1 + x / b)) =O[𝓝 0]
      (fun x : ℝ ↦ x ^ 2) := by
  have hC := (hypergeometric0F1_isBigO_sub_one_add (ofReal_add_nat_ne_zero hb)).comp_tendsto
    (show Tendsto (Complex.ofReal : ℝ → ℂ) (𝓝 0) (𝓝 0) by
      simpa using Complex.continuous_ofReal.tendsto (0 : ℝ))
  obtain ⟨c, hc⟩ := hC.bound
  refine Asymptotics.IsBigO.of_bound c ?_
  filter_upwards [hc] with x hx
  have hre : (hypergeometric0F1 (b : ℂ) (x : ℂ)).re - (1 + x / b) =
      (hypergeometric0F1 (b : ℂ) (x : ℂ) - (1 + (x : ℂ) / (b : ℂ))).re := by
    have h1 : (1 + (x : ℂ) / (b : ℂ)) = ((1 + x / b : ℝ) : ℂ) := by push_cast; rfl
    rw [sub_re, h1, ofReal_re]
  rw [hre, Real.norm_eq_abs]
  calc |(hypergeometric0F1 (b : ℂ) (x : ℂ) - (1 + (x : ℂ) / (b : ℂ))).re|
      ≤ ‖hypergeometric0F1 (b : ℂ) (x : ℂ) - (1 + (x : ℂ) / (b : ℂ))‖ := abs_re_le_norm _
    _ ≤ c * ‖(x : ℂ) ^ 2‖ := hx
    _ = c * ‖x ^ 2‖ := by rw [norm_pow, Complex.norm_real, norm_pow]

/-- Concrete closed-form witness: `Complex.hypergeometric0F1 (1 / 2) (-(z ^ 2 / 4)) = Complex.cos z`
for all `z : ℂ`. -/
theorem hypergeometric0F1_one_half_neg_sq (z : ℂ) :
    hypergeometric0F1 (1 / 2) (-(z ^ 2 / 4)) = cos z := by
  have hb : ∀ n : ℕ, (1 / 2 : ℂ) + n ≠ 0 := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [add_re, div_ofNat_re, one_re, natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpoch : ∀ n : ℕ,
      (ascPochhammer ℂ n).eval (1 / 2) * (n ! : ℂ) * 4 ^ n = ((2 * n)! : ℂ) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, Nat.factorial_succ, pow_succ,
        show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      linear_combination (2 * (k : ℂ) + 2) * (2 * (k : ℂ) + 1) * ih
  refine (hasSum_hypergeometric0F1 hb (-(z ^ 2 / 4))).unique
    ((hasSum_cos z).congr_fun fun n ↦ ?_)
  have h4 : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hfac : ((2 * n)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * n).factorial_ne_zero
  rw [← hpoch n, show -(z ^ 2 / 4) = (-1 : ℂ) * z ^ 2 / 4 by ring, div_pow, mul_pow, ← pow_mul]
  field_simp [h4, hfac]

end Complex

/-! ### Bessel function connection (real) -/

namespace Real

/-- Real Bessel–`₀F₁` representation: when `ν + 1 + n ≠ 0` for all `n : ℕ`,
`J_ν(x) = (x / 2)^ν / Γ(ν + 1) * (₀F₁(; ν + 1; -(x / 2)^2)).re`. -/
theorem besselJ_eq_rpow_mul_hypergeometric0F1_div_Gamma {ν : ℝ}
    (hν : ∀ n : ℕ, ν + 1 + n ≠ 0) (x : ℝ) :
    besselJ ν x =
      (x / 2) ^ ν / Gamma (ν + 1) *
        (Complex.hypergeometric0F1 ((ν + 1 : ℝ) : ℂ) ((-(x / 2) ^ 2 : ℝ) : ℂ)).re := by
  have hνC : ∀ n : ℕ, ((ν + 1 : ℝ) : ℂ) + n ≠ 0 := fun n ↦ by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (hν n)
  have hΓ : Gamma (ν + 1) ≠ 0 :=
    Gamma_ne_zero fun k hk ↦ hν k (by linear_combination hk)
  rw [besselJ_eq_rpow_mul,
    Complex.hypergeometric0F1_eq_Gamma_mul_regularizedHGFun hνC ((-(x / 2) ^ 2 : ℝ) : ℂ),
    Complex.Gamma_ofReal, Complex.re_ofReal_mul]
  field_simp [hΓ]

/-- Inverse real Bessel–`₀F₁` representation: when `ν + 1 + n ≠ 0` for all `n : ℕ` and `0 < x`,
`(₀F₁(; ν + 1; -x^2 / 4)).re = Γ(ν + 1) * (x / 2)^(-ν) * J_ν(x)`. -/
theorem hypergeometric0F1_re_neg_sq_div_four_eq_Gamma_mul_besselJ {ν : ℝ}
    (hν : ∀ n : ℕ, ν + 1 + n ≠ 0) {x : ℝ} (hx : 0 < x) :
    (Complex.hypergeometric0F1 ((ν + 1 : ℝ) : ℂ) ((-(x ^ 2 / 4) : ℝ) : ℂ)).re =
      Gamma (ν + 1) * (x / 2) ^ (-ν) * besselJ ν x := by
  have hx2 : 0 < x / 2 := half_pos hx
  have hΓ : Gamma (ν + 1) ≠ 0 :=
    Gamma_ne_zero fun k hk ↦ hν k (by linear_combination hk)
  rw [besselJ_eq_rpow_mul_hypergeometric0F1_div_Gamma hν x,
    show -(x ^ 2 / 4) = -(x / 2) ^ 2 by ring,
    show Gamma (ν + 1) * (x / 2) ^ (-ν) *
      ((x / 2) ^ ν / Gamma (ν + 1) *
        (Complex.hypergeometric0F1 ((ν + 1 : ℝ) : ℂ) ((-(x / 2) ^ 2 : ℝ) : ℂ)).re) =
      (Gamma (ν + 1) / Gamma (ν + 1)) * ((x / 2) ^ (-ν) * (x / 2) ^ ν) *
        (Complex.hypergeometric0F1 ((ν + 1 : ℝ) : ℂ) ((-(x / 2) ^ 2 : ℝ) : ℂ)).re by ring,
    div_self hΓ, ← rpow_add hx2, neg_add_cancel, rpow_zero, one_mul, one_mul]

end Real

end
