module

public import PaperLib.Probability.GaussianTail.LogConcavity
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotics, Log-Calculus, and Integrability of the Complementary Error Function

Arbitrary-order integration-by-parts asymptotics for `TauCeti.Real.erfc`, the `O(1 / x ^ 8)`
logarithmic expansion of `Real.log (erfc x / 2)` on `[x₀, ∞)`, negative-axis tail asymptotics,
`C^∞` smoothness, strict log-concavity, uniform derivative bounds, and `I₁` integrability.

## Main declarations

- `TauCeti.Real.erfc_eq_two_mul_gaussianQ`, `TauCeti.Real.erfc_div_two_eq_gaussianQ`,
  `TauCeti.Real.integral_Ioi_exp_neg_sq`: Gaussian tail bridge and improper integral identity.
- `TauCeti.Real.erfcAsympCoeff`, `TauCeti.Real.erfcAsympSum`,
  `TauCeti.Real.erfc_eq_erfcAsympSum_add_remainder`, `TauCeti.Real.abs_erfc_sub_erfcAsympSum_lt`,
  `TauCeti.Real.isBigO_erfc_sub_erfcAsympSum`: arbitrary-order integration-by-parts asymptotics
  with alternating enveloping remainders.
- `TauCeti.Real.abs_log_erfc_div_two_sub_asymp_le_of_three_le`,
  `TauCeti.Real.exists_bound_log_erfc_div_two_sub_asymp8`,
  `TauCeti.Real.isBigO_log_erfc_div_two_sub_asymp8`: quantitative and big-`O` logarithmic
  expansions of `Real.log (erfc x / 2)` on `[x₀, ∞)`.
- `TauCeti.Real.abs_log_erfc_neg_div_two_add_erfc_div_two_le`,
  `TauCeti.Real.abs_log_erfc_neg_div_two_lt_of_pos`: negative-axis tail asymptotics.
- `TauCeti.Real.contDiff_log_erfc_div_two`, `TauCeti.Real.deriv_log_erfc_neg`,
  `TauCeti.Real.deriv_log_erfc_div_two_neg`, `TauCeti.Real.strictConcaveOn_log_erfc_div_two`,
  `TauCeti.Real.abs_deriv2_log_erfc_div_two_lt_two`,
  `TauCeti.Real.exists_abs_deriv3_log_erfc_div_two_le`: smoothness, strict log-concavity, and
  uniform derivative bounds.
- `TauCeti.Real.integrableOn_log_erfc_div_two_Iic_zero`,
  `TauCeti.Real.integrableOn_log_erfc_div_two_sub_asymp_Ioi_zero`: `I₁` integrability on
  `(-∞, 0]` and `(0, ∞)`.

## References

* Yang Qi, *An efficient numerical algorithm for the moment neural activation*, arXiv:2212.01480
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped ContDiff Nat Topology

namespace TauCeti.Real

/-! ### Gaussian tail bridge and improper integral representation -/

/-- Bridge between `erfc` and `gaussianQ`: `erfc x = 2 * gaussianQ (√2 * x)`. -/
theorem erfc_eq_two_mul_gaussianQ (x : ℝ) :
    erfc x = 2 * ProbabilityTheory.gaussianQ (Real.sqrt 2 * x) := by
  rw [ProbabilityTheory.gaussianQ_eq_erfc_div_two,
    mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr two_pos)]; ring

/-- Half-complementary error function as a rescaled Gaussian tail:
`erfc x / 2 = gaussianQ (√2 * x)`. -/
theorem erfc_div_two_eq_gaussianQ (x : ℝ) :
    erfc x / 2 = ProbabilityTheory.gaussianQ (Real.sqrt 2 * x) := by
  rw [erfc_eq_two_mul_gaussianQ, mul_div_cancel_left₀ _ two_ne_zero]

/-- Improper integral representation `∫ t in Set.Ioi x, exp (-t ^ 2) = (√π / 2) * erfc x`. -/
theorem integral_Ioi_exp_neg_sq (x : ℝ) :
    ∫ t in Set.Ioi x, Real.exp (-t ^ 2) = Real.sqrt Real.pi / 2 * erfc x := by
  let F : ℝ → ℝ := fun t ↦ -(Real.sqrt Real.pi / 2) * erfc t
  have hderiv : ∀ t ∈ Set.Ici x, HasDerivAt F (Real.exp (-t ^ 2)) t := fun t _ ↦ by
    refine ((hasDerivAt_erfc t).const_mul (-(Real.sqrt Real.pi / 2))).congr_deriv ?_
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2)) (Set.Ioi x) := by
    simpa using (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn
  have htop : Tendsto F atTop (𝓝 0) := by
    simpa [F] using tendsto_erfc_atTop.const_mul (-(Real.sqrt Real.pi / 2))
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop]; dsimp [F]; ring

/-! ### Arbitrary-order integration-by-parts asymptotic expansion of `erfc` -/

/-- Unsigned `m`-th coefficient `(2m - 1)!! / 2^m` (`(-1)!! := 1`) in `erfc` asymptotics. -/
def erfcAsympCoeff (m : ℕ) : ℝ := ((2 * m - 1)‼ : ℝ) / (2 : ℝ) ^ m

/-- Defining formula for `erfcAsympCoeff`. -/
theorem erfcAsympCoeff_def (m : ℕ) :
    erfcAsympCoeff m = ((2 * m - 1)‼ : ℝ) / (2 : ℝ) ^ m := rfl

/-- At `m = 0`, `erfcAsympCoeff 0 = 1`. -/
@[simp, grind =]
theorem erfcAsympCoeff_zero : erfcAsympCoeff 0 = 1 := by simp [erfcAsympCoeff_def]

/-- Recurrence `erfcAsympCoeff (m + 1) = erfcAsympCoeff m * (2 * m + 1) / 2`. -/
theorem erfcAsympCoeff_succ (m : ℕ) :
    erfcAsympCoeff (m + 1) = erfcAsympCoeff m * (2 * m + 1) / 2 := by
  rw [erfcAsympCoeff_def, erfcAsympCoeff_def, show (2 * (m + 1) - 1)‼ =
    (2 * m + 1) * (2 * m - 1)‼ by cases m with | zero => simp | succ k =>
      rw [show 2 * (k + 1 + 1) - 1 = (2 * (k + 1) - 1) + 2 by omega, Nat.doubleFactorial_add_two,
        show (2 * (k + 1) - 1) + 2 = 2 * (k + 1) + 1 by omega]]
  push_cast; rw [pow_succ]; ring

/-- Positivity of `erfcAsympCoeff m` for all `m : ℕ`. -/
theorem erfcAsympCoeff_pos (m : ℕ) : 0 < erfcAsympCoeff m := by
  rw [erfcAsympCoeff_def]; positivity

private lemma erfcAsympCoeff_val :
    erfcAsympCoeff 1 = 1 / 2 ∧ erfcAsympCoeff 2 = 3 / 4 ∧ erfcAsympCoeff 3 = 15 / 8 ∧
      erfcAsympCoeff 4 = 105 / 16 ∧ erfcAsympCoeff 5 = 945 / 32 := by
  simp only [erfcAsympCoeff_succ, erfcAsympCoeff_zero]; norm_num

/-- The `M`-term asymptotic partial sum of `erfc x`. -/
def erfcAsympSum (M : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x) *
    ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * erfcAsympCoeff m / x ^ (2 * m)

/-- Defining formula for `erfcAsympSum`. -/
theorem erfcAsympSum_def (M : ℕ) (x : ℝ) :
    erfcAsympSum M x = Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x) *
      ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * erfcAsympCoeff m / x ^ (2 * m) := rfl

/-- The zero-term asymptotic partial sum vanishes identically. -/
@[simp, grind =]
theorem erfcAsympSum_zero (x : ℝ) : erfcAsympSum 0 x = 0 := by simp [erfcAsympSum_def]

/-- Step recurrence for `erfcAsympSum`. -/
theorem erfcAsympSum_succ (M : ℕ) (x : ℝ) :
    erfcAsympSum (M + 1) x = erfcAsympSum M x +
      Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x) *
        ((-1 : ℝ) ^ M * erfcAsympCoeff M / x ^ (2 * M)) := by
  simp only [erfcAsympSum_def, Finset.sum_range_succ, mul_add]

/-- Explicit 5-term algebraic formula for `erfcAsympSum 5 x`. -/
theorem erfcAsympSum_five (x : ℝ) :
    erfcAsympSum 5 x = Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x) *
      (1 - 1 / (2 * x ^ 2) + 3 / (4 * x ^ 4) - 15 / (8 * x ^ 6) + 105 / (16 * x ^ 8)) := by
  simp only [erfcAsympSum_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, erfcAsympCoeff_zero, erfcAsympCoeff_val.1, erfcAsympCoeff_val.2.1,
    erfcAsympCoeff_val.2.2.1, erfcAsympCoeff_val.2.2.2.1]; ring

private def erfcTailIntegral (m : ℕ) (x : ℝ) : ℝ :=
  ∫ t in Set.Ioi x, (t ^ (2 * m))⁻¹ * Real.exp (-t ^ 2)

private lemma integrableOn_inv_pow_mul_exp_neg_sq (m : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ (t ^ (2 * m))⁻¹ * Real.exp (-t ^ 2)) (Set.Ioi x) := by
  have hg : IntegrableOn (fun t : ℝ ↦ (x ^ (2 * m))⁻¹ * Real.exp (-t ^ 2)) (Set.Ioi x) := by
    simpa using ((integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul _).integrableOn
  refine hg.mono' (((ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ pow_ne_zero _
    (hx.trans ht).ne').mul (Continuous.continuousOn (by fun_prop))).aestronglyMeasurable
    measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x < t)
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg (hx.trans ht).le _))
    (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos hx _) (pow_le_pow_left₀ hx.le ht.le _))
    (Real.exp_pos _).le

private lemma erfcTailIntegral_pos (m : ℕ) {x : ℝ} (hx : 0 < x) : 0 < erfcTailIntegral m x := by
  let c : ℝ := ((x + 1) ^ (2 * m))⁻¹ * Real.exp (-(x + 1) ^ 2)
  have hint := integrableOn_inv_pow_mul_exp_neg_sq m hx
  have h_ioc := MeasureTheory.setIntegral_ge_of_const_le_real (c := c) measurableSet_Ioc
    measure_Ioc_lt_top.ne (fun t ht ↦ mul_le_mul (inv_anti₀ (pow_pos (hx.trans ht.1) _)
      (pow_le_pow_left₀ (hx.trans ht.1).le ht.2 _)) (Real.exp_le_exp.mpr (by nlinarith [ht.1,
        ht.2])) (Real.exp_pos _).le (inv_nonneg.mpr (pow_nonneg (hx.trans ht.1).le _)))
    (hint.mono_set Set.Ioc_subset_Ioi_self)
  rw [Real.volume_real_Ioc_of_le (by linarith), show x + 1 - x = 1 by ring, mul_one] at h_ioc
  have h_le : (∫ t in Set.Ioc x (x + 1), (t ^ (2 * m))⁻¹ * Real.exp (-t ^ 2)) ≤
      erfcTailIntegral m x :=
    MeasureTheory.setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi
      fun t (ht : x < t) ↦ mul_nonneg (inv_nonneg.mpr (pow_nonneg (hx.trans ht).le _))
        (Real.exp_pos _).le) Set.Ioc_subset_Ioi_self.eventuallySubset
  exact lt_of_lt_of_le (lt_of_lt_of_le (by dsimp [c]; positivity) h_ioc) h_le

private lemma erfcTailIntegral_ibp (m : ℕ) {x : ℝ} (hx : 0 < x) :
    erfcTailIntegral m x = (1 / 2 : ℝ) * (x ^ (2 * m + 1))⁻¹ * Real.exp (-x ^ 2) -
      ((2 * m + 1 : ℝ) / 2) * erfcTailIntegral (m + 1) x := by
  let F : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * ((t ^ (2 * m + 1))⁻¹ * Real.exp (-t ^ 2))
  let f : ℝ → ℝ := fun t ↦ (t ^ (2 * m))⁻¹ * Real.exp (-t ^ 2) +
    ((2 * m + 1 : ℝ) / 2) * ((t ^ (2 * (m + 1)))⁻¹ * Real.exp (-t ^ 2))
  have hderiv : ∀ t ∈ Set.Ici x, HasDerivAt F (f t) t := fun t ht ↦ by
    have ht_ne : t ≠ 0 := (hx.trans_le ht).ne'
    refine ((((hasDerivAt_pow (2 * m + 1) t).inv (pow_ne_zero _ ht_ne)).mul
      (((hasDerivAt_pow 2 t).neg).exp)).const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
    dsimp [f]; push_cast; rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_succ t (2 * m),
      pow_add t (2 * m) 2]; field_simp [ht_ne]; ring
  have hint1 := integrableOn_inv_pow_mul_exp_neg_sq m hx
  have hint2 := integrableOn_inv_pow_mul_exp_neg_sq (m + 1) hx
  have htop : Tendsto F atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-t ^ 2)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (n := 2) (by norm_num)))).const_mul _
    refine squeeze_zero_norm' ?_ hexp
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have h1 : (t ^ (2 * m + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ht)
    dsimp [F]; rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))]
    nlinarith [Real.exp_pos (-t ^ 2)]
  have heq := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (hint1.add (hint2.const_mul _)) htop
  rw [MeasureTheory.integral_add hint1 (hint2.const_mul _), MeasureTheory.integral_const_mul] at heq
  dsimp [erfcTailIntegral]
  linarith [show 0 - F x = (1 / 2 : ℝ) * (x ^ (2 * m + 1))⁻¹ * Real.exp (-x ^ 2) by
    dsimp [F]; ring]

/-- Exact integration-by-parts asymptotic formula with explicit integral remainder for `erfc x`
at every order `M : ℕ` and `x > 0`. -/
theorem erfc_eq_erfcAsympSum_add_remainder (M : ℕ) {x : ℝ} (hx : 0 < x) :
    erfc x = erfcAsympSum M x +
      (-1 : ℝ) ^ M * (2 / Real.sqrt Real.pi) * erfcAsympCoeff M *
        ∫ t in Set.Ioi x, (t ^ (2 * M))⁻¹ * Real.exp (-t ^ 2) := by
  change erfc x = erfcAsympSum M x +
    (-1 : ℝ) ^ M * (2 / Real.sqrt Real.pi) * erfcAsympCoeff M * erfcTailIntegral M x
  induction M with
  | zero =>
    rw [erfcAsympSum_zero, zero_add, pow_zero, one_mul, erfcAsympCoeff_zero, mul_one,
      show erfcTailIntegral 0 x = Real.sqrt Real.pi / 2 * erfc x by
        simpa [erfcTailIntegral] using integral_Ioi_exp_neg_sq x]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  | succ k ih =>
    rw [ih, erfcTailIntegral_ibp k hx, erfcAsympSum_succ, erfcAsympCoeff_succ,
      show x ^ (2 * k + 1) = x * x ^ (2 * k) by rw [pow_succ]; ring, mul_inv, pow_succ (-1 : ℝ) k]
    ring

/-- Alternating remainder sign for `erfc x` at every order `M : ℕ` and `x > 0`. -/
theorem neg_one_pow_mul_erfc_sub_erfcAsympSum_pos (M : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < (-1 : ℝ) ^ M * (erfc x - erfcAsympSum M x) := by
  rw [erfc_eq_erfcAsympSum_add_remainder M hx, add_sub_cancel_left]
  change 0 < (-1 : ℝ) ^ M *
    ((-1 : ℝ) ^ M * (2 / Real.sqrt Real.pi) * erfcAsympCoeff M * erfcTailIntegral M x)
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_pow,
    show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, one_mul]
  exact mul_pos (mul_pos (by positivity) (erfcAsympCoeff_pos M)) (erfcTailIntegral_pos M hx)

/-- Alternating enveloping bound at every order `M : ℕ` and `x > 0`: the error of the `M`-term
partial sum is strictly bounded by the magnitude of the `(M + 1)`-th term. -/
theorem abs_erfc_sub_erfcAsympSum_lt (M : ℕ) {x : ℝ} (hx : 0 < x) :
    |erfc x - erfcAsympSum M x| <
      Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x) * (erfcAsympCoeff M / x ^ (2 * M)) := by
  have hrem := erfc_eq_erfcAsympSum_add_remainder M hx
  have hibp := erfcTailIntegral_ibp M hx
  have hbound : erfcTailIntegral M x < (1 / 2 : ℝ) * (x ^ (2 * M + 1))⁻¹ * Real.exp (-x ^ 2) := by
    linarith [mul_pos (by positivity : 0 < (2 * (M : ℝ) + 1) / 2)
      (erfcTailIntegral_pos (M + 1) hx)]
  rw [show erfc x - erfcAsympSum M x = (-1 : ℝ) ^ M * (2 / Real.sqrt Real.pi) * erfcAsympCoeff M *
      erfcTailIntegral M x by dsimp [erfcTailIntegral] at hrem ⊢; linarith,
    abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (by positivity : 0 < 2 / Real.sqrt Real.pi),
    abs_of_pos (erfcAsympCoeff_pos M), abs_of_pos (erfcTailIntegral_pos M hx)]
  refine (mul_lt_mul_of_pos_left hbound (mul_pos (by positivity) (erfcAsympCoeff_pos M))).trans_eq
    (by rw [show x ^ (2 * M + 1) = x * x ^ (2 * M) by rw [pow_succ]; ring, mul_inv]; ring)

/-- Even-order asymptotic partial sums bound `erfc x` strictly from below for `x > 0`. -/
theorem erfcAsympSum_even_lt_erfc (k : ℕ) {x : ℝ} (hx : 0 < x) :
    erfcAsympSum (2 * k) x < erfc x := by
  have h := neg_one_pow_mul_erfc_sub_erfcAsympSum_pos (2 * k) hx
  simpa [pow_mul] using h

/-- Odd-order asymptotic partial sums bound `erfc x` strictly from above for `x > 0`. -/
theorem erfc_lt_erfcAsympSum_odd (k : ℕ) {x : ℝ} (hx : 0 < x) :
    erfc x < erfcAsympSum (2 * k + 1) x := by
  have h := neg_one_pow_mul_erfc_sub_erfcAsympSum_pos (2 * k + 1) hx
  rw [show (-1 : ℝ) ^ (2 * k + 1) = -1 by simp [pow_add, pow_mul]] at h; linarith

/-- Arbitrary-order big-`O` asymptotic expansion of `erfc x` as `x → +∞`. -/
theorem isBigO_erfc_sub_erfcAsympSum (M : ℕ) :
    (fun x ↦ erfc x - erfcAsympSum M x) =O[atTop]
      (fun x ↦ Real.exp (-x ^ 2) / x ^ (2 * M + 1)) := by
  refine Asymptotics.isBigO_iff.2 ⟨erfcAsympCoeff M / Real.sqrt Real.pi, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact (abs_erfc_sub_erfcAsympSum_lt M hx).le.trans_eq
    (by rw [show x ^ (2 * M + 1) = x * x ^ (2 * M) by rw [pow_succ]; ring]; ring)

/-- Explicit 5-term quantitative asymptotic error bound for `erfc x` on `(0, ∞)`. -/
theorem abs_erfc_sub_five_terms_lt {x : ℝ} (hx : 0 < x) :
    |erfc x - Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x) *
        (1 - 1 / (2 * x ^ 2) + 3 / (4 * x ^ 4) - 15 / (8 * x ^ 6) + 105 / (16 * x ^ 8))| <
      945 / (32 * Real.sqrt Real.pi) * (Real.exp (-x ^ 2) / x ^ 11) := by
  rw [← erfcAsympSum_five]
  exact (abs_erfc_sub_erfcAsympSum_lt 5 hx).trans_eq (by rw [erfcAsympCoeff_val.2.2.2.2]; ring)

/-- Explicit 5-term big-`O` asymptotic expansion of `erfc x` as `x → +∞`. -/
theorem isBigO_erfc_sub_five_terms :
    (fun x ↦ erfc x - Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x) *
        (1 - 1 / (2 * x ^ 2) + 3 / (4 * x ^ 4) - 15 / (8 * x ^ 6) + 105 / (16 * x ^ 8))) =O[atTop]
      (fun x ↦ Real.exp (-x ^ 2) / x ^ 11) := by
  simpa only [← erfcAsympSum_five] using isBigO_erfc_sub_erfcAsympSum 5

/-! ### Exact logarithmic asymptotic expansion of `log (erfc x / 2)` for `x ≥ x₀ > 0` -/

/-- Explicit quantitative logarithmic asymptotic bound for `Real.log (erfc x / 2)` on `[3, ∞)`
up to `O(x ^ (-8))`. -/
theorem abs_log_erfc_div_two_sub_asymp_le_of_three_le {x : ℝ} (hx : 3 ≤ x) :
    |Real.log (erfc x / 2) - (-x ^ 2 - Real.log x - Real.log (2 * Real.sqrt Real.pi) -
        1 / (2 * x ^ 2) + 5 / (8 * x ^ 4) - 37 / (24 * x ^ 6))| ≤ 25 / x ^ 8 := by
  have hx_pos : 0 < x := by linarith
  let P : ℝ := Real.exp (-x ^ 2) / (2 * Real.sqrt Real.pi * x)
  let δ : ℝ := (erfc x / 2) / P - 1
  have hP_pos : 0 < P := by positivity
  have h1δ : 0 < 1 + δ := by
    rw [show 1 + δ = (erfc x / 2) / P by dsimp [δ]; ring]; have := erfc_pos x; positivity
  have hlog_eq : Real.log (erfc x / 2) =
      -x ^ 2 - Real.log x - Real.log (2 * Real.sqrt Real.pi) + Real.log (1 + δ) := by
    rw [show erfc x / 2 = P * (1 + δ) by dsimp [δ]; field_simp [hP_pos.ne']; ring,
      Real.log_mul hP_pos.ne' h1δ.ne']
    dsimp [P]; rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      Real.log_mul (by positivity) hx_pos.ne']; ring
  let u : ℝ := 1 / (2 * x ^ 2); have hu_pos : 0 < u := by positivity
  have hu_le : u ≤ 1 / 18 := by
    dsimp [u]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  let p : ℝ := -u + 3 * u ^ 2 - 15 * u ^ 3; let r : ℝ := δ - p
  have hr_lt : |r| < 105 * u ^ 4 := by
    have hsum4 : erfcAsympSum 4 x = 2 * P * (1 + p) := by
      simp only [erfcAsympSum_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, erfcAsympCoeff_zero, erfcAsympCoeff_val.1, erfcAsympCoeff_val.2.1,
        erfcAsympCoeff_val.2.2.1]
      dsimp [P, p, u]; field_simp [hx_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']; ring
    have hlt4 := abs_erfc_sub_erfcAsympSum_lt 4 hx_pos
    rw [erfcAsympCoeff_val.2.2.2.1, hsum4, show erfc x - 2 * P * (1 + p) = 2 * P * r by
      dsimp [r, δ]; field_simp [hP_pos.ne']; ring, abs_mul, abs_of_pos (mul_pos two_pos hP_pos),
      show Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x) * (105 / 16 / x ^ (2 * 4)) =
        2 * P * (105 * u ^ 4) by
        dsimp [P, u]; field_simp [hx_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']; ring] at hlt4
    exact lt_of_mul_lt_mul_left hlt4 (mul_pos two_pos hP_pos).le
  have hu2 : u ^ 2 ≤ 1 / 324 := (pow_le_pow_left₀ hu_pos.le hu_le 2).trans_eq (by norm_num)
  have hu3 : u ^ 3 ≤ 1 / 5832 := (pow_le_pow_left₀ hu_pos.le hu_le 3).trans_eq (by norm_num)
  have hr_le_u : |r| ≤ u := hr_lt.le.trans (by nlinarith [hu_pos])
  have hp_le_u : |p| ≤ u := abs_le.mpr
    ⟨by nlinarith [sq_nonneg u], by nlinarith [sq_nonneg u, pow_pos hu_pos 2]⟩
  have hδ_le_2u : |δ| ≤ 2 * u := by
    rw [show δ = p + r by dsimp [r]; ring]; exact (abs_add_le p r).trans (by linarith)
  have h_log_tail : |Real.log (1 + δ) - (δ - δ ^ 2 / 2 + δ ^ 3 / 3)| ≤ 32 * u ^ 4 := by
    have hb := Real.abs_log_sub_add_sum_range_le (x := -δ) (by rw [abs_neg]; linarith) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, sub_neg_eq_add,
      abs_neg] at hb
    rw [show ((-δ) ^ (0 + 1) / ((0 : ℕ) + 1) + (-δ) ^ (1 + 1) / ((1 : ℕ) + 1) +
        (-δ) ^ (2 + 1) / ((2 : ℕ) + 1)) + Real.log (1 + δ) =
      Real.log (1 + δ) - (δ - δ ^ 2 / 2 + δ ^ 3 / 3) by push_cast; ring] at hb
    have hdiv : |δ| ^ 4 / (1 - |δ|) ≤ 2 * |δ| ^ 4 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg (abs_nonneg δ) 4]
    linarith [pow_le_pow_left₀ (abs_nonneg δ) hδ_le_2u 4,
      show 2 * (2 * u) ^ 4 = 32 * u ^ 4 by ring]
  have hr_part :
      |(δ - δ ^ 2 / 2 + δ ^ 3 / 3) - (p - p ^ 2 / 2 + p ^ 3 / 3)| ≤ 315 * u ^ 4 := by
    rw [show (δ - δ ^ 2 / 2 + δ ^ 3 / 3) - (p - p ^ 2 / 2 + p ^ 3 / 3) =
      r * (1 - p - r / 2 + p ^ 2 + p * r + r ^ 2 / 3) by dsimp [r]; ring, abs_mul]
    have hinner : |1 - p - r / 2 + p ^ 2 + p * r + r ^ 2 / 3| ≤ 3 := abs_le.mpr
      ⟨by nlinarith [abs_le.mp hp_le_u, abs_le.mp hr_le_u],
       by nlinarith [abs_le.mp hp_le_u, abs_le.mp hr_le_u]⟩
    exact (mul_le_mul hr_lt.le hinner (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hp_part : |(p - p ^ 2 / 2 + p ^ 3 / 3) - (-u + 5 / 2 * u ^ 2 - 37 / 3 * u ^ 3)| ≤
      30 * u ^ 4 := by
    rw [show (p - p ^ 2 / 2 + p ^ 3 / 3) - (-u + 5 / 2 * u ^ 2 - 37 / 3 * u ^ 3) = u ^ 4 *
      (-33 / 2 + 21 * u - 27 / 2 * u ^ 2 - 360 * u ^ 3 + 675 * u ^ 4 - 1125 * u ^ 5) by
        dsimp [p]; ring, abs_mul, abs_of_pos (pow_pos hu_pos 4)]
    have hu4 : u ^ 4 ≤ 1 / 104976 := (pow_le_pow_left₀ hu_pos.le hu_le 4).trans_eq (by norm_num)
    have hu5 : u ^ 5 ≤ 1 / 1889568 := (pow_le_pow_left₀ hu_pos.le hu_le 5).trans_eq (by norm_num)
    have hpoly : |-33 / 2 + 21 * u - 27 / 2 * u ^ 2 - 360 * u ^ 3 + 675 * u ^ 4 - 1125 * u ^ 5| ≤
        30 := abs_le.mpr
      ⟨by linarith [hu_pos, pow_pos hu_pos 4],
       by linarith [pow_pos hu_pos 2, pow_pos hu_pos 3, pow_pos hu_pos 5]⟩
    exact (mul_le_mul_of_nonneg_left hpoly (pow_pos hu_pos 4).le).trans_eq (by ring)
  have hsplit : Real.log (erfc x / 2) - (-x ^ 2 - Real.log x - Real.log (2 * Real.sqrt Real.pi) -
      1 / (2 * x ^ 2) + 5 / (8 * x ^ 4) - 37 / (24 * x ^ 6)) = (Real.log (1 + δ) -
        (δ - δ ^ 2 / 2 + δ ^ 3 / 3)) + ((δ - δ ^ 2 / 2 + δ ^ 3 / 3) -
          (p - p ^ 2 / 2 + p ^ 3 / 3)) +
        ((p - p ^ 2 / 2 + p ^ 3 / 3) - (-u + 5 / 2 * u ^ 2 - 37 / 3 * u ^ 3)) := by
    rw [hlog_eq]; dsimp [u]; ring
  rw [hsplit]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  have hu8 : 377 * u ^ 4 = (377 / 16) / x ^ 8 := by dsimp [u]; ring
  linarith [div_le_div_of_nonneg_right (by norm_num : (377 / 16 : ℝ) ≤ 25)
    (pow_nonneg hx_pos.le 8)]

private lemma exists_bound_of_compact_and_tail {x₀ X₁ : ℝ} (hx₀ : 0 < x₀) {C₁ : ℝ}
    (hC₁ : 0 < C₁) {k : ℕ} {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ici x₀))
    (hf_tail : ∀ {x : ℝ}, X₁ ≤ x → |f x| ≤ C₁ / x ^ k) :
    ∃ C > 0, ∀ {x : ℝ}, x₀ ≤ x → |f x| ≤ C / x ^ k := by
  by_cases hcmp : X₁ ≤ x₀
  · exact ⟨C₁, hC₁, fun hx ↦ hf_tail (hcmp.trans hx)⟩
  · obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
      ((hf_cont.mono Set.Icc_subset_Ici_self).abs.mul (continuous_pow k).continuousOn)
    refine ⟨max C₁ (max M 1), by positivity, fun {x} hx ↦ ?_⟩
    rcases le_or_gt X₁ x with hxt | hxt
    · exact (hf_tail hxt).trans (div_le_div_of_nonneg_right (le_max_left _ _)
        (pow_nonneg (hx₀.trans_le hx).le k))
    · exact (le_div_iff₀ (pow_pos (hx₀.trans_le hx) k)).mpr ((hM (Set.mem_image_of_mem _
        ⟨hx, hxt.le⟩)).trans ((le_max_left M 1).trans (le_max_right C₁ _)))

/-- Quantitative `O(1 / x ^ 8)` logarithmic asymptotic expansion of `Real.log (erfc x / 2)` valid on
`[x₀, ∞)` for any `x₀ > 0`. -/
theorem exists_bound_log_erfc_div_two_sub_asymp8 {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ C > 0, ∀ {x : ℝ}, x₀ ≤ x →
      |Real.log (erfc x / 2) - (-x ^ 2 - Real.log x - Real.log (2 * Real.sqrt Real.pi) -
          1 / (2 * x ^ 2) + 5 / (8 * x ^ 4) - 37 / (24 * x ^ 6))| ≤ C / x ^ 8 := by
  refine exists_bound_of_compact_and_tail hx₀ (by norm_num : (0 : ℝ) < 25) (fun x hx ↦ ?_)
    (fun hx ↦ abs_log_erfc_div_two_sub_asymp_le_of_three_le hx)
  have hx_pos : 0 < x := hx₀.trans_le hx
  exact (((continuous_erfc.continuousAt.div_const 2).log (div_pos (erfc_pos x) two_pos).ne').sub
    (by fun_prop (disch := positivity))).continuousWithinAt

private lemma div_pow_le_div_pow {x₀ x c : ℝ} {m n : ℕ} (hx₀ : 0 < x₀) (hx : x₀ ≤ x)
    (hc : 0 ≤ c) (hmn : m ≤ n) : c / x ^ n ≤ (c / x₀ ^ (n - m)) / x ^ m := by
  have hmn' : m + (n - m) = n := by omega
  conv_lhs => rw [← hmn', pow_add, ← div_div, div_right_comm]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hc (pow_pos hx₀ _)
    (pow_le_pow_left₀ hx₀.le hx _)) (pow_nonneg (hx₀.trans_le hx).le m)

/-- Quantitative `O(1 / x ^ 4)` logarithmic asymptotic expansion of `Real.log (erfc x / 2)` valid on
`[x₀, ∞)` for any `x₀ > 0`. -/
theorem exists_bound_log_erfc_div_two_sub_asymp4 {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ C > 0, ∀ {x : ℝ}, x₀ ≤ x →
      |Real.log (erfc x / 2) - (-x ^ 2 - Real.log x - Real.log (2 * Real.sqrt Real.pi) -
          1 / (2 * x ^ 2))| ≤ C / x ^ 4 := by
  obtain ⟨C₈, hC₈, hbound⟩ := exists_bound_log_erfc_div_two_sub_asymp8 hx₀
  refine ⟨C₈ / x₀ ^ 4 + 5 / 8 + 37 / (24 * x₀ ^ 2), by positivity, fun {x} hx ↦ ?_⟩
  have h1 := div_pow_le_div_pow hx₀ hx hC₈.le (by norm_num : 4 ≤ 8)
  have h2 := div_pow_le_div_pow hx₀ hx (by norm_num : (0 : ℝ) ≤ 37 / 24)
    (m := 4) (n := 6) (by omega)
  have h8 := abs_le.mp (hbound hx); have hx_pos : 0 < x := hx₀.trans_le hx; norm_num at h1 h2
  have h2' : 37 / (24 * x ^ 6) ≤ 37 / (24 * x₀ ^ 2) / x ^ 4 := by
    convert h2 using 1 <;> ring
  rw [abs_le]; constructor <;> linarith [show 0 < 5 / (8 * x ^ 4) by positivity,
    show 0 < 37 / (24 * x ^ 6) by positivity,
    show (C₈ / x₀ ^ 4 + 5 / 8 + 37 / (24 * x₀ ^ 2)) / x ^ 4 =
      C₈ / x₀ ^ 4 / x ^ 4 + 5 / (8 * x ^ 4) + 37 / (24 * x₀ ^ 2) / x ^ 4 by ring]

/-- Quantitative `O(1 / x ^ 2)` logarithmic asymptotic expansion of `Real.log (erfc x / 2)` valid on
`[x₀, ∞)` for any `x₀ > 0`. -/
theorem exists_bound_log_erfc_div_two_sub_asymp2 {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ C > 0, ∀ {x : ℝ}, x₀ ≤ x →
      |Real.log (erfc x / 2) - (-x ^ 2 - Real.log x - Real.log (2 * Real.sqrt Real.pi))| ≤
        C / x ^ 2 := by
  obtain ⟨C₄, hC₄, hbound⟩ := exists_bound_log_erfc_div_two_sub_asymp4 hx₀
  refine ⟨C₄ / x₀ ^ 2 + 1 / 2, by positivity, fun {x} hx ↦ ?_⟩
  have h1 := div_pow_le_div_pow hx₀ hx hC₄.le (by norm_num : 2 ≤ 4)
  have h4 := abs_le.mp (hbound hx); have hx_pos : 0 < x := hx₀.trans_le hx; norm_num at h1
  rw [abs_le]; constructor <;> linarith [show 0 < 1 / (2 * x ^ 2) by positivity,
    show (C₄ / x₀ ^ 2 + 1 / 2) / x ^ 2 = C₄ / x₀ ^ 2 / x ^ 2 + 1 / (2 * x ^ 2) by ring]

private lemma isBigO_of_bound_at_three {k : ℕ} {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ {x : ℝ}, 3 ≤ x → |f x| ≤ C / x ^ k) :
    f =O[atTop] (fun x : ℝ ↦ (1 : ℝ) / x ^ k) := by
  refine Asymptotics.isBigO_iff.2 ⟨max C 0, ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), mul_one_div]
  exact (hf hx).trans (div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg (by linarith) k))

/-- Big-`O` logarithmic asymptotic expansion of `Real.log (erfc x / 2)` to order `x ^ (-8)`. -/
theorem isBigO_log_erfc_div_two_sub_asymp8 :
    (fun x ↦ Real.log (erfc x / 2) - (-x ^ 2 - Real.log x - Real.log (2 * Real.sqrt Real.pi) -
        1 / (2 * x ^ 2) + 5 / (8 * x ^ 4) - 37 / (24 * x ^ 6))) =O[atTop]
      (fun x ↦ (1 : ℝ) / x ^ 8) :=
  isBigO_of_bound_at_three (fun hx ↦ abs_log_erfc_div_two_sub_asymp_le_of_three_le hx)

/-- Big-`O` logarithmic asymptotic expansion of `Real.log (erfc x / 2)` to order `x ^ (-4)`. -/
theorem isBigO_log_erfc_div_two_sub_asymp4 :
    (fun x ↦ Real.log (erfc x / 2) - (-x ^ 2 - Real.log x - Real.log (2 * Real.sqrt Real.pi) -
        1 / (2 * x ^ 2))) =O[atTop] (fun x ↦ (1 : ℝ) / x ^ 4) :=
  let ⟨_, _, hC⟩ := exists_bound_log_erfc_div_two_sub_asymp4 (x₀ := 3) (by norm_num)
  isBigO_of_bound_at_three hC

/-- Big-`O` logarithmic asymptotic expansion of `Real.log (erfc x / 2)` to order `x ^ (-2)`. -/
theorem isBigO_log_erfc_div_two_sub_asymp2 :
    (fun x ↦ Real.log (erfc x / 2) - (-x ^ 2 - Real.log x - Real.log (2 * Real.sqrt Real.pi)))
      =O[atTop] (fun x ↦ (1 : ℝ) / x ^ 2) :=
  let ⟨_, _, hC⟩ := exists_bound_log_erfc_div_two_sub_asymp2 (x₀ := 3) (by norm_num)
  isBigO_of_bound_at_three hC

/-! ### Negative-axis tail asymptotics, log-concavity, and uniform derivative bounds -/

private lemma erfc_div_two_le_half_of_nonneg {t : ℝ} (ht : 0 ≤ t) : erfc t / 2 ≤ 1 / 2 := by
  have hle : erfc t ≤ erfc 0 := strictAnti_erfc.antitone ht; rw [erfc_zero] at hle; linarith

/-- Quantitative negative-axis logarithmic tail bound: for `t ≥ 0`,
`|log (erfc (-t) / 2) + erfc t / 2| ≤ erfc t ^ 2 / 4`. -/
theorem abs_log_erfc_neg_div_two_add_erfc_div_two_le {t : ℝ} (ht : 0 ≤ t) :
    |Real.log (erfc (-t) / 2) + erfc t / 2| ≤ erfc t ^ 2 / 4 := by
  let p : ℝ := erfc t / 2
  have hp_pos : 0 < p := div_pos (erfc_pos t) two_pos
  have hp_le : p ≤ 1 / 2 := erfc_div_two_le_half_of_nonneg ht
  have hint : IntervalIntegrable (fun s : ℝ ↦ -s / (1 - s)) volume 0 p :=
    ContinuousOn.intervalIntegrable ((continuousOn_id.neg).div
      (continuousOn_const.sub continuousOn_id) fun s hs ↦ by
        rw [Set.uIcc_of_le hp_pos.le] at hs; linarith [hs.2])
  have hlog : Real.log (1 - p) + p = ∫ s in (0 : ℝ)..p, -s / (1 - s) := by
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u ↦ Real.log (1 - u) + u) (fun s hs ↦ by
        rw [Set.uIcc_of_le hp_pos.le] at hs; have h1s : 1 - s ≠ 0 := by linarith [hs.2]
        refine ((((hasDerivAt_id s).const_sub 1).log h1s).add (hasDerivAt_id s)).congr_deriv ?_
        dsimp; field_simp [h1s]; ring) hint).symm
  have hmono : (∫ s in (0 : ℝ)..p, ‖-s / (1 - s)‖) ≤ ∫ s in (0 : ℝ)..p, 2 * s :=
    intervalIntegral.integral_mono_on hp_pos.le hint.norm
      (Continuous.intervalIntegrable (by fun_prop) 0 p) fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg hs.1, abs_of_pos (by linarith [hs.2])]
      exact (div_le_div_of_nonneg_left hs.1 (by norm_num : (0 : ℝ) < 1 / 2)
        (by linarith [hs.2])).trans_eq (by ring)
  rw [erfc_neg, show (2 - erfc t) / 2 = 1 - p by dsimp [p]; ring,
    show erfc t / 2 = p from rfl, hlog, ← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_integral_norm hp_pos.le).trans (hmono.trans_eq (by
    rw [intervalIntegral.integral_const_mul, integral_id]; dsimp [p]; ring))

/-- Negative-axis asymptotic expansion `log (erfc (-t) / 2) + erfc t / 2 = O((erfc t)^2)`. -/
theorem isBigO_log_erfc_neg_div_two_add_erfc_div_two :
    (fun t ↦ Real.log (erfc (-t) / 2) + erfc t / 2) =O[atTop] (fun t ↦ erfc t ^ 2) :=
  Asymptotics.isBigO_iff.2 ⟨1 / 4, by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
    exact (abs_log_erfc_neg_div_two_add_erfc_div_two_le ht).trans_eq (by ring)⟩

/-- Uniform negative-axis decay bound `|log (erfc (-t) / 2)| ≤ erfc t` for all `t ≥ 0`. -/
theorem abs_log_erfc_neg_div_two_le {t : ℝ} (ht : 0 ≤ t) :
    |Real.log (erfc (-t) / 2)| ≤ erfc t := by
  have hp_pos : 0 < erfc t / 2 := div_pos (erfc_pos t) two_pos
  have hp_le : erfc t / 2 ≤ 1 / 2 := erfc_div_two_le_half_of_nonneg ht
  have h := Real.abs_log_sub_add_sum_range_le
    (by rw [abs_of_pos hp_pos]; linarith : |erfc t / 2| < 1) 0
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_one, abs_of_pos hp_pos] at h
  rw [erfc_neg, show (2 - erfc t) / 2 = 1 - erfc t / 2 by ring]
  exact h.trans (by rw [div_le_iff₀ (by linarith)]; nlinarith)

/-- Exponential negative-axis decay bound `|log (erfc (-t) / 2)| < exp (-t ^ 2) / (√π * t)` for
all `t > 0`. -/
theorem abs_log_erfc_neg_div_two_lt_of_pos {t : ℝ} (ht : 0 < t) :
    |Real.log (erfc (-t) / 2)| < Real.exp (-t ^ 2) / (Real.sqrt Real.pi * t) := by
  have h2 := erfc_lt_erfcAsympSum_odd 0 ht
  simp only [mul_zero, zero_add, erfcAsympSum_def, Finset.sum_range_one, pow_zero,
    erfcAsympCoeff_zero, div_one, mul_one] at h2
  exact (abs_log_erfc_neg_div_two_le ht.le).trans_lt h2

/-- First derivative of `t ↦ Real.log (erfc t)`. -/
theorem hasDerivAt_log_erfc (t : ℝ) :
    HasDerivAt (fun u ↦ Real.log (erfc u)) (-(2 / Real.sqrt Real.pi * Real.exp (-t ^ 2)) / erfc t)
      t :=
  (hasDerivAt_erfc t).log (erfc_pos t).ne'

/-- First derivative of `t ↦ Real.log (erfc t / 2)`. -/
theorem hasDerivAt_log_erfc_div_two (t : ℝ) :
    HasDerivAt (fun u ↦ Real.log (erfc u / 2))
      (-(2 / Real.sqrt Real.pi * Real.exp (-t ^ 2)) / erfc t) t := by
  refine (((hasDerivAt_erfc t).div_const 2).log (div_pos (erfc_pos t) two_pos).ne').congr_deriv ?_
  field_simp [(erfc_pos t).ne']

/-- Pointwise `deriv` formula for `t ↦ Real.log (erfc t)`. -/
theorem deriv_log_erfc (t : ℝ) :
    deriv (fun u ↦ Real.log (erfc u)) t = -(2 / Real.sqrt Real.pi * Real.exp (-t ^ 2)) / erfc t :=
  (hasDerivAt_log_erfc t).deriv

/-- Pointwise `deriv` formula for `t ↦ Real.log (erfc t / 2)`. -/
theorem deriv_log_erfc_div_two (t : ℝ) :
    deriv (fun u ↦ Real.log (erfc u / 2)) t =
      -(2 / Real.sqrt Real.pi * Real.exp (-t ^ 2)) / erfc t :=
  (hasDerivAt_log_erfc_div_two t).deriv

/-- Strict negativity of the first derivative of `t ↦ Real.log (erfc t)` on `ℝ`. -/
theorem deriv_log_erfc_neg (t : ℝ) : deriv (fun u ↦ Real.log (erfc u)) t < 0 := by
  rw [deriv_log_erfc, neg_div, neg_lt_zero]; have := erfc_pos t; positivity

/-- Strict negativity of the first derivative of `t ↦ Real.log (erfc t / 2)` on `ℝ`. -/
theorem deriv_log_erfc_div_two_neg (t : ℝ) : deriv (fun u ↦ Real.log (erfc u / 2)) t < 0 := by
  simpa only [deriv_log_erfc_div_two, ← deriv_log_erfc] using deriv_log_erfc_neg t

/-- Smoothness (`C^n` for every `n : ℕ∞`) of `t ↦ Real.log (erfc t / 2)` on `ℝ`. -/
@[fun_prop]
theorem contDiff_log_erfc_div_two {n : ℕ∞} :
    ContDiff ℝ n (fun t ↦ Real.log (erfc t / 2)) := by
  rw [show (fun t : ℝ ↦ Real.log (erfc t / 2)) = fun t ↦ Real.log
    (ProbabilityTheory.gaussianQ (Real.sqrt 2 * t)) by ext t; rw [erfc_div_two_eq_gaussianQ]]
  exact ((ProbabilityTheory.contDiff_gaussianQ (n := n)).comp
    (contDiff_const.mul contDiff_id)).log fun t ↦ (ProbabilityTheory.gaussianQ_pos _).ne'

/-- Smoothness (`C^n` for every `n : ℕ∞`) of `t ↦ Real.log (erfc t)` on `ℝ`. -/
@[fun_prop]
theorem contDiff_log_erfc {n : ℕ∞} : ContDiff ℝ n (fun t ↦ Real.log (erfc t)) := by
  rw [show (fun t : ℝ ↦ Real.log (erfc t)) = fun t ↦ Real.log (erfc t / 2) + Real.log 2 by
    ext t; rw [Real.log_div (erfc_pos t).ne' two_ne_zero]; ring]
  exact contDiff_log_erfc_div_two.add contDiff_const

private lemma deriv_log_erfc_eq_scale (t : ℝ) :
    deriv (fun u ↦ Real.log (erfc u / 2)) t =
      Real.sqrt 2 * ProbabilityTheory.logGaussianQDeriv (Real.sqrt 2 * t) := by
  rw [show (fun u : ℝ ↦ Real.log (erfc u / 2)) = fun u ↦ ProbabilityTheory.logGaussianQ
    (Real.sqrt 2 * u) by ext u; rw [ProbabilityTheory.logGaussianQ_def, erfc_div_two_eq_gaussianQ]]
  simpa [Function.comp_def, mul_comm] using
    ((ProbabilityTheory.hasDerivAt_logGaussianQ (Real.sqrt 2 * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul (Real.sqrt 2))).deriv

/-- Second derivative identity for `t ↦ Real.log (erfc t / 2)` via `logGaussianQSecondDeriv`. -/
theorem deriv2_log_erfc_div_two_eq (t : ℝ) :
    deriv^[2] (fun u ↦ Real.log (erfc u / 2)) t =
      2 * ProbabilityTheory.logGaussianQSecondDeriv (Real.sqrt 2 * t) := by
  rw [Function.iterate_succ_apply', Function.iterate_one, funext deriv_log_erfc_eq_scale]
  have hd := ((ProbabilityTheory.hasDerivAt_logGaussianQDeriv (Real.sqrt 2 * t)).comp t
    (by simpa using (hasDerivAt_id t).const_mul (Real.sqrt 2))).const_mul (Real.sqrt 2)
  change deriv (fun y ↦ Real.sqrt 2 * (ProbabilityTheory.logGaussianQDeriv ∘ fun u ↦
    Real.sqrt 2 * u) y) t = _
  rw [hd.deriv, ← mul_assoc, mul_right_comm (Real.sqrt 2), Real.mul_self_sqrt zero_le_two]

/-- Second derivative identity for `t ↦ Real.log (erfc t)` via `logGaussianQSecondDeriv`. -/
theorem deriv2_log_erfc_eq (t : ℝ) :
    deriv^[2] (fun u ↦ Real.log (erfc u)) t =
      2 * ProbabilityTheory.logGaussianQSecondDeriv (Real.sqrt 2 * t) := by
  rw [Function.iterate_succ_apply', Function.iterate_one, show deriv (fun u ↦ Real.log (erfc u)) =
    deriv (fun u ↦ Real.log (erfc u / 2)) from funext fun u ↦
      (deriv_log_erfc u).trans (deriv_log_erfc_div_two u).symm]
  simpa [Function.iterate_succ_apply', Function.iterate_one] using deriv2_log_erfc_div_two_eq t

/-- Global strict lower bound `-2 < (log erfc)''(t)` on `ℝ`. -/
theorem neg_two_lt_deriv2_log_erfc (t : ℝ) : -2 < deriv^[2] (fun u ↦ Real.log (erfc u)) t := by
  rw [deriv2_log_erfc_eq]
  linarith [ProbabilityTheory.neg_one_lt_logGaussianQSecondDeriv (Real.sqrt 2 * t)]

/-- Global strict negativity `(log erfc)''(t) < 0` on `ℝ`. -/
theorem deriv2_log_erfc_neg (t : ℝ) : deriv^[2] (fun u ↦ Real.log (erfc u)) t < 0 := by
  rw [deriv2_log_erfc_eq]
  linarith [ProbabilityTheory.logGaussianQSecondDeriv_neg (Real.sqrt 2 * t)]

/-- Global uniform second-derivative bound `|(log (erfc · / 2))''(t)| < 2` on `ℝ`. -/
theorem abs_deriv2_log_erfc_div_two_lt_two (t : ℝ) :
    |deriv^[2] (fun u ↦ Real.log (erfc u / 2)) t| < 2 := by
  rw [deriv2_log_erfc_div_two_eq, abs_lt]
  constructor <;> linarith [ProbabilityTheory.neg_one_lt_logGaussianQSecondDeriv (Real.sqrt 2 * t),
    ProbabilityTheory.logGaussianQSecondDeriv_neg (Real.sqrt 2 * t)]

/-- Strict concavity of `t ↦ Real.log (erfc t / 2)` on `ℝ`. -/
theorem strictConcaveOn_log_erfc_div_two :
    StrictConcaveOn ℝ Set.univ (fun t ↦ Real.log (erfc t / 2)) := by
  rw [show (fun t : ℝ ↦ Real.log (erfc t / 2)) = fun t ↦ ProbabilityTheory.logGaussianQ
    (Real.sqrt 2 * t) by ext t; rw [ProbabilityTheory.logGaussianQ_def, erfc_div_two_eq_gaussianQ]]
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hsc := ProbabilityTheory.strictConcaveOn_logGaussianQ.2 (Set.mem_univ _) (Set.mem_univ _)
    ((mul_right_injective₀ (Real.sqrt_ne_zero'.mpr two_pos)).ne hxy) ha hb hab
  simp only [smul_eq_mul] at hsc ⊢; simpa only [mul_add, mul_left_comm] using hsc

/-- Strict concavity of `t ↦ Real.log (erfc t)` on `ℝ`. -/
theorem strictConcaveOn_log_erfc : StrictConcaveOn ℝ Set.univ (fun t ↦ Real.log (erfc t)) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hsc := strictConcaveOn_log_erfc_div_two.2 (Set.mem_univ x) (Set.mem_univ y) hxy ha hb hab
  simp only [smul_eq_mul, show ∀ u, Real.log (erfc u) = Real.log (erfc u / 2) + Real.log 2 by
    intro u; rw [Real.log_div (erfc_pos u).ne' two_ne_zero]; ring] at hsc ⊢
  linarith [show a * Real.log 2 + b * Real.log 2 = Real.log 2 by rw [← add_mul, hab, one_mul]]

/-- Uniform bound on `(-∞, 0]` for the first derivative of `t ↦ Real.log (erfc t / 2)`:
`|(log (erfc · / 2))'(t)| ≤ 2 / √π`. -/
theorem abs_deriv_log_erfc_div_two_le_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    |deriv (fun u ↦ Real.log (erfc u / 2)) t| ≤ 2 / Real.sqrt Real.pi := by
  rw [deriv_log_erfc_div_two, abs_div, abs_neg, abs_of_pos (erfc_pos t),
    abs_of_pos (by positivity : 0 < 2 / Real.sqrt Real.pi * Real.exp (-t ^ 2))]
  refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])) (by positivity)) one_pos
    (by rw [← erfc_zero]; exact strictAnti_erfc.antitone ht)).trans_eq (by ring)

/-- Sharp lower bound `2 * t < -(log (erfc · / 2))'(t)` for every `t : ℝ`. -/
theorem two_mul_lt_neg_deriv_log_erfc_div_two (t : ℝ) :
    2 * t < -deriv (fun u ↦ Real.log (erfc u / 2)) t := by
  rw [deriv_log_erfc_eq_scale, ProbabilityTheory.logGaussianQDeriv_eq_neg_inv_millsRatio]
  have h1 : Real.sqrt 2 * t < (ProbabilityTheory.millsRatio (Real.sqrt 2 * t))⁻¹ := by
    rw [← one_div, lt_div_iff₀ (ProbabilityTheory.millsRatio_pos _)]
    exact ProbabilityTheory.mul_millsRatio_lt_one _
  exact lt_of_eq_of_lt (by rw [← mul_assoc, Real.mul_self_sqrt zero_le_two])
    (lt_of_lt_of_eq (mul_lt_mul_of_pos_left h1 (Real.sqrt_pos.mpr two_pos)) (by ring))

/-- Sharp strict linear upper bound `-(log (erfc · / 2))'(t) < 2 * t + 2 / √π`
for all `t > 0`. -/
theorem neg_deriv_log_erfc_div_two_lt_of_pos {t : ℝ} (ht : 0 < t) :
    -deriv (fun u ↦ Real.log (erfc u / 2)) t < 2 * t + 2 / Real.sqrt Real.pi := by
  let g : ℝ → ℝ := fun u ↦ -deriv (fun v ↦ Real.log (erfc v / 2)) u - 2 * u
  have hg_anti : StrictAnti g := strictAnti_of_deriv_neg fun u ↦ by
    have h2 : HasDerivAt (deriv (fun v ↦ Real.log (erfc v / 2)))
        (deriv^[2] (fun v ↦ Real.log (erfc v / 2)) u) u := by
      rw [Function.iterate_succ_apply', Function.iterate_one]
      exact (((contDiff_log_erfc_div_two (n := (⊤ : ℕ∞))).iterate_deriv 1).differentiable
        (by simp) u).hasDerivAt
    rw [show deriv g u = -deriv^[2] (fun v ↦ Real.log (erfc v / 2)) u - 2 from
        (h2.neg.sub (by simpa using (hasDerivAt_id u).const_mul 2)).deriv,
      deriv2_log_erfc_div_two_eq]
    linarith [ProbabilityTheory.neg_one_lt_logGaussianQSecondDeriv (Real.sqrt 2 * u)]
  have hg0 : g 0 = 2 / Real.sqrt Real.pi := by simp [g, deriv_log_erfc_div_two, erfc_zero]
  have hlt := hg_anti ht; rw [hg0] at hlt; dsimp [g] at hlt; linarith

/-- Sharp non-strict linear upper bound `-(log (erfc · / 2))'(t) ≤ 2 * t + 2 / √π`
for `t ≥ 0`. -/
theorem neg_deriv_log_erfc_div_two_le_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    -deriv (fun u ↦ Real.log (erfc u / 2)) t ≤ 2 * t + 2 / Real.sqrt Real.pi := by
  rcases ht.eq_or_lt with rfl | h
  · simp [deriv_log_erfc_div_two]
  · exact (neg_deriv_log_erfc_div_two_lt_of_pos h).le

private lemma hasDerivAt_logErfcNegDeriv (u : ℝ) :
    HasDerivAt (fun v ↦ 2 / Real.sqrt Real.pi * Real.exp (-v ^ 2) / erfc v)
      ((2 / Real.sqrt Real.pi * Real.exp (-u ^ 2) / erfc u) ^ 2 -
        2 * u * (2 / Real.sqrt Real.pi * Real.exp (-u ^ 2) / erfc u)) u := by
  refine ((((((hasDerivAt_pow 2 u).neg).exp).const_mul (2 / Real.sqrt Real.pi)).div
    (hasDerivAt_erfc u) (erfc_pos u).ne')).congr_deriv ?_
  dsimp; field_simp [(erfc_pos u).ne']; ring

private lemma deriv3_log_erfc_div_two_formula (t : ℝ) :
    deriv^[3] (fun u ↦ Real.log (erfc u / 2)) t =
      let g := 2 / Real.sqrt Real.pi * Real.exp (-t ^ 2) / erfc t
      2 * g * (1 - (g - t) * (g - 2 * t)) := by
  let g : ℝ → ℝ := fun u ↦ 2 / Real.sqrt Real.pi * Real.exp (-u ^ 2) / erfc u
  have h2 : deriv^[2] (fun u ↦ Real.log (erfc u / 2)) = fun u ↦ 2 * u * g u - g u ^ 2 := by
    ext u; rw [Function.iterate_succ_apply', Function.iterate_one,
      show deriv (fun u ↦ Real.log (erfc u / 2)) = fun u ↦ -g u by
        ext v; rw [deriv_log_erfc_div_two]; ring]
    simpa using (hasDerivAt_logErfcNegDeriv u).neg.deriv.trans (by ring)
  rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply', h2]
  exact ((((hasDerivAt_id t).const_mul 2).mul (hasDerivAt_logErfcNegDeriv t)).sub
    ((hasDerivAt_logErfcNegDeriv t).pow 2)).deriv.trans (by dsimp [g]; simp only [pow_one]; ring)

private lemma abs_deriv3_log_erfc_div_two_le_of_nonpos {t : ℝ} (ht0 : t ≤ 0) :
    |deriv^[3] (fun u ↦ Real.log (erfc u / 2)) t| ≤
      6 * (2 / Real.sqrt Real.pi) + 2 * (2 / Real.sqrt Real.pi) ^ 3 +
        6 * (2 / Real.sqrt Real.pi) ^ 2 := by
  let c₀ : ℝ := 2 / Real.sqrt Real.pi; let g : ℝ := c₀ * Real.exp (-t ^ 2) / erfc t
  have hg_pos : 0 < g := div_pos (mul_pos (by positivity) (Real.exp_pos _)) (erfc_pos t)
  have herfc : 1 ≤ erfc t := by rw [← erfc_zero]; exact strictAnti_erfc.antitone ht0
  have hg_le : g ≤ c₀ := (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])) (by positivity))
    one_pos herfc).trans_eq (by ring)
  have hmg : ∀ {a : ℝ}, 0 ≤ a → a ≤ t ^ 2 + 1 → a * g ≤ c₀ := fun {a} ha ha2 ↦ by
    have hme : a * Real.exp (-t ^ 2) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact ha2.trans (by linarith [Real.add_one_le_exp (t ^ 2)])
    have hc₀ : 0 ≤ c₀ * Real.exp (-t ^ 2) := by dsimp [c₀]; positivity
    nlinarith [mul_le_mul_of_nonneg_left (div_le_self hc₀ herfc) ha]
  have htg' := abs_le.mp (show |t * g| ≤ c₀ by
    rw [abs_mul, abs_of_pos hg_pos]
    exact hmg (abs_nonneg t) (by rw [abs_of_nonpos ht0]; nlinarith [sq_nonneg (t + 1 / 2)]))
  have ht2g : t ^ 2 * g ≤ c₀ := hmg (sq_nonneg t) (by linarith)
  have hg3 : g ^ 3 ≤ c₀ ^ 3 := pow_le_pow_left₀ hg_pos.le hg_le 3
  rw [deriv3_log_erfc_div_two_formula, show 2 * g * (1 - (g - t) * (g - 2 * t)) =
    2 * g - 2 * g ^ 3 + 6 * g * (t * g) - 4 * (t ^ 2 * g) by ring, abs_le]
  constructor <;> dsimp [c₀] at * <;> nlinarith [pow_pos hg_pos 3]

private lemma abs_deriv3_log_erfc_div_two_le_of_two_lt {t : ℝ} (ht2 : 2 < t) :
    |deriv^[3] (fun u ↦ Real.log (erfc u / 2)) t| ≤ 100 := by
  have ht_pos : 0 < t := by linarith
  let g : ℝ := 2 / Real.sqrt Real.pi * Real.exp (-t ^ 2) / erfc t
  have hg_pos : 0 < g := div_pos (mul_pos (by positivity) (Real.exp_pos _)) (erfc_pos t)
  have hlb := erfcAsympSum_even_lt_erfc 1 ht_pos; have hub := erfc_lt_erfcAsympSum_odd 1 ht_pos
  simp only [erfcAsympSum_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, erfcAsympCoeff_zero, erfcAsympCoeff_val.1, erfcAsympCoeff_val.2.1] at hlb hub
  let P₀ : ℝ := Real.exp (-t ^ 2) / (Real.sqrt Real.pi * t); let u : ℝ := 1 / (2 * t ^ 2)
  have hu_pos : 0 < u := by positivity
  have hu_le : u ≤ 1 / 8 := by
    dsimp [u]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h_scale : g = 2 * t * (P₀ / erfc t) := by
    dsimp [g, P₀]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', ht_pos.ne']
  let η : ℝ := g - (2 * t + 1 / t)
  have hη_abs : |η| ≤ 3 / (2 * t ^ 3) := by
    have hrub : P₀ / erfc t < 1 + u + 2 * u ^ 2 :=
      ((div_lt_div_iff₀ (erfc_pos t) (by linarith : 0 < 1 - u)).mpr (by
        rw [one_mul]; convert hlb using 1; dsimp [P₀, u]; ring)).trans_le
        ((div_le_iff₀ (by linarith : 0 < 1 - u)).mpr (by nlinarith [sq_nonneg u]))
    have hrlb : 1 + u - 3 * u ^ 2 < P₀ / erfc t := by
      have hpos : 0 < 1 + u - 3 * u ^ 2 := by nlinarith [sq_nonneg u, hu_pos]
      have h2 : erfc t < P₀ * (1 - u + 3 * u ^ 2) := by convert hub using 1; dsimp [P₀, u]; ring
      rw [lt_div_iff₀ (erfc_pos t)]
      nlinarith [mul_lt_mul_of_pos_left h2 hpos, sq_nonneg (u - 3 * u ^ 2),
        show (0 : ℝ) < P₀ by positivity]
    have habs : |P₀ / erfc t - (1 + u)| ≤ 3 * u ^ 2 := abs_le.mpr
      ⟨by linarith [sq_nonneg u], by linarith [sq_nonneg u]⟩
    rw [show η = 2 * t * (P₀ / erfc t - (1 + u)) by
        dsimp [η, u]; rw [h_scale]; field_simp [ht_pos.ne'],
      abs_mul, abs_of_pos (by positivity : 0 < 2 * t)]
    exact (mul_le_mul_of_nonneg_left habs (by positivity)).trans_eq
      (by dsimp [u]; field_simp [ht_pos.ne'])
  have ht2sq : 4 ≤ t ^ 2 := by nlinarith
  have hg_le : g ≤ 3 * t := by
    have : 3 / (2 * t ^ 3) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
    have : 1 / t ≤ 1 := (div_le_one ht_pos).mpr (by linarith)
    have hη' := abs_le.mp hη_abs; dsimp [η] at hη'; linarith
  have hηt3 : |t ^ 3 * η| ≤ 3 / 2 := by
    rw [abs_mul, abs_of_pos (pow_pos ht_pos 3)]
    exact (mul_le_mul_of_nonneg_left hη_abs (pow_pos ht_pos 3).le).trans_eq
      (by field_simp [ht_pos.ne'])
  have hηt : |t * η| ≤ 1 := by
    rw [abs_mul, abs_of_pos (pow_pos ht_pos 3)] at hηt3; rw [abs_mul, abs_of_pos ht_pos]; nlinarith
  have hinner_abs : |t ^ 2 * (1 - (g - t) * (g - 2 * t))| ≤ 8 := by
    rw [show t ^ 2 * (1 - (g - t) * (g - 2 * t)) =
      -(1 + t ^ 3 * η + 2 * (t * η) + (t * η) ^ 2) by
        have : g = 2 * t + 1 / t + η := by dsimp [η]; ring
        rw [this]; field_simp [ht_pos.ne']; ring, abs_neg, abs_le]
    have h1 := abs_le.mp hηt3; have h2 := abs_le.mp hηt
    constructor <;> nlinarith [sq_nonneg (t * η)]
  rw [deriv3_log_erfc_div_two_formula, abs_mul, abs_of_pos (mul_pos two_pos hg_pos)]
  rw [abs_mul, abs_of_pos (sq_pos_of_pos ht_pos)] at hinner_abs
  have hbound : 2 * g * |1 - (g - t) * (g - 2 * t)| ≤ 6 * t * |1 - (g - t) * (g - 2 * t)| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  exact le_of_mul_le_mul_left (by nlinarith : t * (2 * g * |1 - (g - t) * (g - 2 * t)|) ≤ t * 100)
    ht_pos

/-- Global uniform bound on the third derivative `(log (erfc · / 2))'''` on `ℝ`. -/
theorem exists_abs_deriv3_log_erfc_div_two_le :
    ∃ C > 0, ∀ t : ℝ, |deriv^[3] (fun u ↦ Real.log (erfc u / 2)) t| ≤ C := by
  have hcont := ((contDiff_log_erfc_div_two (n := (⊤ : ℕ∞))).iterate_deriv 3).continuous
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 2)).bddAbove_image hcont.abs.continuousOn
  let C_neg : ℝ := 6 * (2 / Real.sqrt Real.pi) + 2 * (2 / Real.sqrt Real.pi) ^ 3 +
    6 * (2 / Real.sqrt Real.pi) ^ 2
  refine ⟨max (max M₀ 1) (max C_neg 100), by positivity, fun t ↦ ?_⟩
  rcases le_or_gt t 0 with ht0 | ht_pos
  · exact (abs_deriv3_log_erfc_div_two_le_of_nonpos ht0).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · rcases le_or_gt t 2 with ht2 | ht2
    · exact (hM₀ (Set.mem_image_of_mem _ ⟨ht_pos.le, ht2⟩)).trans
        ((le_max_left M₀ 1).trans (le_max_left _ _))
    · exact (abs_deriv3_log_erfc_div_two_le_of_two_lt ht2).trans
        ((le_max_right C_neg 100).trans (le_max_right _ _))

/-! ### Integrability of the `I₁` integrands and non-vacuity / sharpness witnesses -/

/-- The negative-half-line `I₁` integrand `t ↦ Real.log (erfc t / 2)` is integrable on
`(-∞, 0]`. -/
theorem integrableOn_log_erfc_div_two_Iic_zero :
    IntegrableOn (fun t ↦ Real.log (erfc t / 2)) (Set.Iic 0) := by
  have hcont : Continuous fun t : ℝ ↦ Real.log (erfc t / 2) :=
    (contDiff_log_erfc_div_two (n := (0 : ℕ))).continuous
  have h_tail_pos : IntegrableOn (fun s ↦ Real.log (erfc (-s) / 2)) (Set.Ici 1) := by
    refine (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn.mono'
      ((hcont.comp continuous_neg).continuousOn.aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s (hs : (1 : ℝ) ≤ s)
    have hpi : 1 ≤ Real.sqrt Real.pi := by rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
    simpa [Real.norm_eq_abs] using (abs_log_erfc_neg_div_two_lt_of_pos
      (zero_lt_one.trans_le hs)).le.trans (div_le_self (Real.exp_pos _).le (by nlinarith))
  have h_tail_neg : IntegrableOn (fun t ↦ Real.log (erfc t / 2)) (Set.Iic (-1)) :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun t ↦ Real.log (erfc t / 2))
      (s := Set.Iic (-1 : ℝ))).mp (by
        simpa [Function.comp_def, show (MeasurableEquiv.neg ℝ : ℝ → ℝ) ⁻¹' Set.Iic (-1 : ℝ) =
          Set.Ici 1 from Set.ext fun _ ↦ by simp] using h_tail_pos)
  exact (h_tail_neg.union (hcont.continuousOn.integrableOn_Icc (μ := volume) (a := (-1 : ℝ))
    (b := 0))).mono_set fun t (ht : t ≤ 0) ↦ by
      rcases le_or_gt t (-1) with ht1 | ht1 <;> [exact Or.inl ht1; exact Or.inr ⟨ht1.le, ht⟩]

/-- The positive-half-line regularized `I₁` integrand
`t ↦ Real.log (erfc t / 2) + t ^ 2 + Real.log t + Real.log (2 * √π)`
is integrable on `(0, ∞)`. -/
theorem integrableOn_log_erfc_div_two_sub_asymp_Ioi_zero :
    IntegrableOn
      (fun t ↦ Real.log (erfc t / 2) + t ^ 2 + Real.log t + Real.log (2 * Real.sqrt Real.pi))
      (Set.Ioi 0) := by
  let f : ℝ → ℝ := fun t ↦
    Real.log (erfc t / 2) + t ^ 2 + Real.log t + Real.log (2 * Real.sqrt Real.pi)
  let f₁ : ℝ → ℝ :=
    fun t ↦ Real.log (erfc t / 2) + t ^ 2 + Real.log (2 * Real.sqrt Real.pi)
  have hf₁_cont : Continuous f₁ :=
    ((contDiff_log_erfc_div_two (n := (0 : ℕ))).continuous.add (by fun_prop)).add continuous_const
  have h_ioc : IntegrableOn f (Set.Ioc 0 1) := by
    rw [show f = fun t ↦ f₁ t + Real.log t by ext t; dsimp [f, f₁]; ring]
    exact (hf₁_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).add
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        intervalIntegral.intervalIntegrable_log')
  have h_tail : IntegrableOn f (Set.Ioi 1) := by
    obtain ⟨C, _, hC⟩ := exists_bound_log_erfc_div_two_sub_asymp2 (x₀ := 1) one_pos
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos).const_mul C).mono'
      (((hf₁_cont.continuousOn.add (Real.continuousOn_log.mono fun t
        (ht : t ∈ Set.Ioi (1 : ℝ)) ↦ (zero_lt_one.trans ht).ne')).congr fun t _ ↦ by
          dsimp [Pi.add_apply, f, f₁]; ring).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    rw [Real.norm_eq_abs, show f t = Real.log (erfc t / 2) -
      (-t ^ 2 - Real.log t - Real.log (2 * Real.sqrt Real.pi)) by dsimp [f]; ring]
    exact (hC ht.le).trans_eq (by rw [Real.rpow_neg (zero_lt_one.trans ht).le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring)
  exact (h_ioc.union h_tail).mono_set fun t (ht : 0 < t) ↦ by
    rcases le_or_gt t 1 with ht1 | ht1 <;> [exact Or.inl ⟨ht, ht1⟩; exact Or.inr ht1]

/-- Evaluation witness at the origin: `Real.log (erfc 0 / 2) = -Real.log 2`. -/
theorem log_erfc_div_two_zero : Real.log (erfc 0 / 2) = -Real.log 2 := by
  rw [erfc_zero, one_div, Real.log_inv]

/-- Sharpness witness for the logarithmic term: omitting `-Real.log x` from the asymptotic
expansion of `Real.log (erfc x / 2)` causes divergence to `-∞` as `x → +∞`. -/
theorem tendsto_log_erfc_div_two_without_log_atTop :
    Tendsto (fun x ↦ Real.log (erfc x / 2) + x ^ 2 + Real.log (2 * Real.sqrt Real.pi))
      atTop atBot := by
  obtain ⟨C, hC_pos, hC⟩ := exists_bound_log_erfc_div_two_sub_asymp2 (x₀ := 1) one_pos
  have h_le : ∀ᶠ x in atTop,
      Real.log (erfc x / 2) + x ^ 2 + Real.log (2 * Real.sqrt Real.pi) ≤ C - Real.log x := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    linarith [(abs_le.mp (hC hx)).2, div_le_self hC_pos.le (one_le_pow₀ (n := 2) hx)]
  exact tendsto_atBot_mono' _ h_le (by simpa [sub_eq_add_neg] using
    (tendsto_const_nhds (x := C)).add_atBot (tendsto_neg_atTop_atBot.comp Real.tendsto_log_atTop))

/-- Sharpness witness for integrability on `(0, ∞)`: omitting `Real.log t` from the regularized
`I₁` integrand destroys integrability on `(0, ∞)`. -/
theorem not_integrableOn_log_erfc_div_two_without_log_Ioi_zero :
    ¬ IntegrableOn (fun t ↦ Real.log (erfc t / 2) + t ^ 2 + Real.log (2 * Real.sqrt Real.pi))
      (Set.Ioi 0) := by
  intro hint
  have h_log : IntegrableOn Real.log (Set.Ioi 1) :=
    ((integrableOn_log_erfc_div_two_sub_asymp_Ioi_zero.mono_set (Set.Ioi_subset_Ioi
      zero_le_one)).sub (hint.mono_set (Set.Ioi_subset_Ioi zero_le_one))).congr_fun
      (fun t _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have h_one_le : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi (Real.exp 1)) := by
    refine (h_log.mono_set (Set.Ioi_subset_Ioi (by linarith [Real.add_one_le_exp (1 : ℝ)]))).mono'
      measurable_const.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : Real.exp 1 < t)
    rw [norm_one]; exact (Real.le_log_iff_exp_le (lt_trans (Real.exp_pos 1) ht)).mpr ht.le
  rw [integrableOn_const_iff] at h_one_le
  rcases h_one_le with h0 | hfin <;> [simp at h0; exact absurd hfin (by simp [Real.volume_Ioi])]

/-- Negative-axis domain sharpness witness: at `x = -1 < 0`, the leading asymptotic term
`erfcAsympSum 1 (-1)` is strictly negative whereas `erfc (-1) > 1`. -/
theorem not_erfc_asymptotic_one_neg_one : erfcAsympSum 1 (-1) < 0 ∧ 1 < erfc (-1) := by
  refine ⟨?_, ?_⟩
  · rw [erfcAsympSum_def, Finset.sum_range_one, pow_zero, erfcAsympCoeff_zero, one_mul, div_one,
      mul_one, mul_neg_one, div_neg, neg_lt_zero]
    positivity
  · rw [erfc_neg]
    have h := erfc_lt_erfcAsympSum_odd 0 one_pos
    simp [erfcAsympSum_def] at h
    have hpi : 1 < Real.sqrt Real.pi := by
      rw [Real.lt_sqrt (by norm_num)]; linarith [Real.pi_gt_three]
    have : Real.exp (-1) < Real.sqrt Real.pi :=
      (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)).trans hpi
    linarith [(div_lt_one (Real.sqrt_pos.mpr Real.pi_pos)).mpr this]

end TauCeti.Real

end
