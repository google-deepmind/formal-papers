module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import PaperLib.Analysis.SpecialFunctions.ArctanResolvent
import PaperLib.Analysis.SpecialFunctions.CentralBinom
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Hypergeometric

/-!
# Wallis Central Binomial Bounds, Logarithmic Elliptic Bounds, and Biquadratic Resolvent Integrals

Reusable analytical inequalities and improper integral evaluations connecting the Wallis product,
central binomial coefficients, Legendre's complete elliptic integral of the first kind `K(k)`,
biquadratic inverse-square-root integrals, and complex quadratic resolvent norms:

* `Real.wallis_centralBinom_sq_lt` and `Real.wallis_centralBinom_sq_le`: the sharp Wallis upper
  bound `((Nat.centralBinom m : ℝ) / 4 ^ m) ^ 2 < 1 / (π * m)` for `1 ≤ m`, derived from strict
  monotonicity of `k * ((Nat.centralBinom k : ℝ) / 4 ^ k) ^ 2` and `Real.tendsto_prod_pi_div_two`.
* `Real.legendreK_lt_pi_div_two_mul_one_sub_log` and `Real.legendreK_le_pi_div_two_mul_one_sub_log`:
  the logarithmic upper bound `TauCeti.Real.legendreK k ≤ π / 2 * (1 - Real.log (1 - k ^ 2) / π)`
  on `k ^ 2 < 1`, with strict inequality for `0 < k ^ 2 < 1`.
* `Real.integrableOn_Ioi_zero_inv_sqrt_biquadratic` and
  `Real.integral_Ioi_zero_inv_sqrt_biquadratic`: integrability for `|c| < a ^ 2` and the exact
  evaluation
  `∫ x in Set.Ioi 0, (Real.sqrt (x ^ 4 + 2 * c * x ^ 2 + a ^ 4))⁻¹ =`
  `a⁻¹ * K (√(a ^ 2 - c) / (a * √2))`
  for `0 < a` and `|c| ≤ a ^ 2`, including the singular boundary case `c = -a ^ 2` where both sides
  equal `0`.
* `Real.integrable_inv_norm_sq_add_sq`, `Real.integral_inv_norm_sq_add_sq`,
  `Real.integrableOn_Ioi_zero_inv_norm_sq_add_sq`, and `Real.integral_Ioi_zero_inv_norm_sq_add_sq`:
  exact evaluation of `∫ (‖(t : ℂ) ^ 2 + lam ^ 2‖ ^ 2)⁻¹` over `ℝ` and `(0, ∞)` for `lam.re ≠ 0`.
* `Real.integrableOn_Ioi_zero_inv_norm_add_sq`, `Real.integral_Ioi_zero_inv_norm_add_sq`, and
  `Real.integral_Ioi_zero_inv_norm_add_sq_le`: exact evaluation of
  `∫ t in Set.Ioi 0, (‖(t : ℂ) ^ 2 + lam ^ 2‖)⁻¹` in terms of `TauCeti.Real.legendreK` and its
  explicit logarithmic upper bound for `lam.re ≠ 0`.

## References

* Tomoya Miyashita, Shuhei Kudo, Yusaku Yamamoto, *Roundoff error analysis of the double
  exponential formula-based method for the matrix sign function*, arXiv:2309.17228 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory Set Topology
open scoped Nat

namespace Real

/-! ### Wallis product identity and sharp central binomial upper bound -/

section WallisCentralBinom

private lemma wallis_prod_eq_inv_mul_centralBinomHalf_sq (k : ℕ) :
    (∏ i ∈ range k, ((2 : ℝ) * i + 2) / (2 * i + 1) * ((2 * i + 2) / (2 * i + 3))) =
      ((2 * (k : ℝ) + 1) * centralBinomHalf k ^ 2)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ih, centralBinomHalf_succ]
    have h1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * ((k + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have h3 : (2 * ((k : ℝ) + 1)) ≠ 0 := by positivity
    have hc : centralBinomHalf k ≠ 0 := (centralBinomHalf_pos k).ne'
    push_cast
    field_simp [h1, h2, h3, hc]
    ring

private lemma strictMono_nat_mul_centralBinomHalf_sq :
    StrictMono (fun k : ℕ ↦ (k : ℝ) * centralBinomHalf k ^ 2) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [centralBinomHalf_succ]
  have hc2 : 0 < centralBinomHalf k ^ 2 := sq_pos_of_pos (centralBinomHalf_pos k)
  have hdiff : ((k + 1 : ℕ) : ℝ) * (((2 * (k : ℝ) + 1) / (2 * (k + 1 : ℝ))) *
      centralBinomHalf k) ^ 2 - (k : ℝ) * centralBinomHalf k ^ 2 =
      centralBinomHalf k ^ 2 / (4 * ((k : ℝ) + 1)) := by
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hk1]
    ring
  linarith [div_pos hc2 (by positivity : (0 : ℝ) < 4 * ((k : ℝ) + 1))]

private lemma tendsto_nat_mul_centralBinomHalf_sq_atTop :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * centralBinomHalf k ^ 2) atTop (𝓝 (1 / π)) := by
  have hpi_ne : π ≠ 0 := pi_ne_zero
  have hwallis_inv : Tendsto
      (fun k : ℕ ↦ (2 * (k : ℝ) + 1) * centralBinomHalf k ^ 2) atTop (𝓝 (2 / π)) := by
    have hinv := Real.tendsto_prod_pi_div_two.inv₀ (by positivity : π / 2 ≠ 0)
    have heq : (fun k : ℕ ↦ (∏ i ∈ range k,
        ((2 : ℝ) * i + 2) / (2 * i + 1) * ((2 * i + 2) / (2 * i + 3)))⁻¹) =
        fun k : ℕ ↦ (2 * (k : ℝ) + 1) * centralBinomHalf k ^ 2 := by
      ext k; rw [wallis_prod_eq_inv_mul_centralBinomHalf_sq, inv_inv]
    rw [heq] at hinv
    simpa [inv_div] using hinv
  have hratio : Tendsto (fun k : ℕ ↦ (k : ℝ) / (2 * (k : ℝ) + 1)) atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (2 + (k : ℝ)⁻¹)) atTop (𝓝 (1 / (2 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)) (by norm_num)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hk_ne]
  have hprod := hratio.mul hwallis_inv
  have hcongr : (fun k : ℕ ↦ ((k : ℝ) / (2 * (k : ℝ) + 1)) *
      ((2 * (k : ℝ) + 1) * centralBinomHalf k ^ 2)) =
      fun k : ℕ ↦ (k : ℝ) * centralBinomHalf k ^ 2 := by
    ext k
    have hden : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hden]
  rw [hcongr] at hprod
  convert hprod using 1
  field_simp [hpi_ne]

/-- Sharp Wallis upper bound: for `1 ≤ m`,
`((Nat.centralBinom m : ℝ) / 4 ^ m) ^ 2 < 1 / (π * m)`. -/
theorem wallis_centralBinom_sq_lt {m : ℕ} (hm : 1 ≤ m) :
    ((Nat.centralBinom m : ℝ) / 4 ^ m) ^ 2 < 1 / (π * m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlt : (m : ℝ) * centralBinomHalf m ^ 2 < 1 / π := by
    have hstep : (m : ℝ) * centralBinomHalf m ^ 2 <
        ((m + 1 : ℕ) : ℝ) * centralBinomHalf (m + 1) ^ 2 :=
      strictMono_nat_mul_centralBinomHalf_sq (Nat.lt_succ_self m)
    have hle : ((m + 1 : ℕ) : ℝ) * centralBinomHalf (m + 1) ^ 2 ≤ 1 / π :=
      ge_of_tendsto tendsto_nat_mul_centralBinomHalf_sq_atTop
        ((eventually_ge_atTop (m + 1)).mono fun _ hk ↦
          strictMono_nat_mul_centralBinomHalf_sq.monotone hk)
    exact hstep.trans_le hle
  rw [← centralBinomHalf_def]
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < π * m)]
  calc
    centralBinomHalf m ^ 2 * (π * m) = π * ((m : ℝ) * centralBinomHalf m ^ 2) := by ring
    _ < π * (1 / π) := mul_lt_mul_of_pos_left hlt pi_pos
    _ = 1 := mul_one_div_cancel pi_ne_zero

/-- Sharp Wallis non-strict upper bound: for `1 ≤ m`,
`((Nat.centralBinom m : ℝ) / 4 ^ m) ^ 2 ≤ 1 / (π * m)`. -/
theorem wallis_centralBinom_sq_le {m : ℕ} (hm : 1 ≤ m) :
    ((Nat.centralBinom m : ℝ) / 4 ^ m) ^ 2 ≤ 1 / (π * m) :=
  (wallis_centralBinom_sq_lt hm).le

end WallisCentralBinom

/-! ### Logarithmic upper bound for Legendre's complete elliptic integral `K(k)` -/

section LegendreKLogBound

private lemma hypergeometric_half_half_one_coeff (n : ℕ) :
    ((n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) *
      (ascPochhammer ℝ n).eval (1 / 2 : ℝ) *
      ((ascPochhammer ℝ n).eval (1 : ℝ))⁻¹) =
      ((Nat.centralBinom n : ℝ) / 4 ^ n) ^ 2 := by
  rw [ascPochhammer_eval_one, ← centralBinomHalf_def,
    centralBinomHalf_eq_ascPochhammer_div_factorial]
  ring

/-- Strict logarithmic upper bound on Legendre's complete elliptic integral of the first kind:
for `0 < k ^ 2` and `k ^ 2 < 1`,
`TauCeti.Real.legendreK k < π / 2 * (1 - Real.log (1 - k ^ 2) / π)`. -/
theorem legendreK_lt_pi_div_two_mul_one_sub_log {k : ℝ} (hk₀ : 0 < k ^ 2) (hk₁ : k ^ 2 < 1) :
    TauCeti.Real.legendreK k < π / 2 * (1 - log (1 - k ^ 2) / π) := by
  have habs : |k ^ 2| < 1 := by rwa [abs_of_nonneg (sq_nonneg k)]
  have hlog_sum : HasSum (fun m : ℕ ↦ (1 / π) * ((k ^ 2) ^ (m + 1) / ((m : ℝ) + 1)))
      (-log (1 - k ^ 2) / π) := by
    simpa [div_eq_inv_mul, mul_comm] using
      (hasSum_pow_div_log_of_abs_lt_one habs).mul_left (1 / π)
  have hterm_lt : ∀ m : ℕ, ((Nat.centralBinom (m + 1) : ℝ) / 4 ^ (m + 1)) ^ 2 * (k ^ 2) ^ (m + 1) <
      (1 / π) * ((k ^ 2) ^ (m + 1) / ((m : ℝ) + 1)) := fun m ↦ by
    have hw := wallis_centralBinom_sq_lt (Nat.succ_pos m)
    have hpow : 0 < (k ^ 2) ^ (m + 1) := pow_pos hk₀ (m + 1)
    have hmul := mul_lt_mul_of_pos_right hw hpow
    convert hmul using 1
    simp only [Nat.succ_eq_add_one]
    push_cast
    field_simp [pi_ne_zero]
  have hsum_cb : Summable (fun n : ℕ ↦
      ((Nat.centralBinom n : ℝ) / 4 ^ n) ^ 2 * (k ^ 2) ^ n) :=
    (summable_nat_add_iff 1).mp <|
      hlog_sum.summable.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ (hterm_lt m).le
  have htail_lt : (∑' m : ℕ, ((Nat.centralBinom (m + 1) : ℝ) / 4 ^ (m + 1)) ^ 2 *
      (k ^ 2) ^ (m + 1)) < -log (1 - k ^ 2) / π := by
    rw [← hlog_sum.tsum_eq]
    exact Summable.tsum_lt_tsum (fun m ↦ (hterm_lt m).le) (i := 0) (hterm_lt 0)
      ((summable_nat_add_iff 1).mpr hsum_cb) hlog_sum.summable
  have hsplit : (∑' n : ℕ, ((Nat.centralBinom n : ℝ) / 4 ^ n) ^ 2 * (k ^ 2) ^ n) =
      1 + ∑' m : ℕ, ((Nat.centralBinom (m + 1) : ℝ) / 4 ^ (m + 1)) ^ 2 * (k ^ 2) ^ (m + 1) := by
    rw [hsum_cb.tsum_eq_zero_add]
    simp
  rw [TauCeti.Real.legendreK_eq_ordinaryHypergeometric hk₁, ordinaryHypergeometric_eq_tsum]
  simp only [smul_eq_mul]
  have hcongr : (∑' n : ℕ, ((n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) *
      (ascPochhammer ℝ n).eval (1 / 2 : ℝ) *
      ((ascPochhammer ℝ n).eval (1 : ℝ))⁻¹) * (k ^ 2) ^ n) =
      ∑' n : ℕ, ((Nat.centralBinom n : ℝ) / 4 ^ n) ^ 2 * (k ^ 2) ^ n := by
    congr 1; ext n; rw [hypergeometric_half_half_one_coeff]
  rw [hcongr, hsplit]
  have hpi2 : 0 < π / 2 := half_pos pi_pos
  have hsub : 1 - log (1 - k ^ 2) / π = 1 + (-log (1 - k ^ 2) / π) := by ring
  rw [hsub]
  exact mul_lt_mul_of_pos_left (by linarith) hpi2

/-- Logarithmic upper bound on Legendre's complete elliptic integral of the first kind:
for `k ^ 2 < 1`, `TauCeti.Real.legendreK k ≤ π / 2 * (1 - Real.log (1 - k ^ 2) / π)`. -/
theorem legendreK_le_pi_div_two_mul_one_sub_log {k : ℝ} (hk : k ^ 2 < 1) :
    TauCeti.Real.legendreK k ≤ π / 2 * (1 - log (1 - k ^ 2) / π) := by
  by_cases hk₀ : k = 0
  · subst hk₀
    simp [TauCeti.Real.legendreK_zero]
  · exact (legendreK_lt_pi_div_two_mul_one_sub_log (sq_pos_of_ne_zero hk₀) hk).le

end LegendreKLogBound

/-! ### Improper biquadratic integral and reduction to `TauCeti.Real.legendreK` -/

section BiquadraticEllipticIntegral

private lemma biquadratic_pos {a c : ℝ} (ha : 0 < a) (hc : -a ^ 2 < c) (x : ℝ) :
    0 < x ^ 4 + 2 * c * x ^ 2 + a ^ 4 := by
  by_cases hx : x = 0
  · subst hx
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      zero_add]
    positivity
  · have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    have hsq : 0 ≤ (x ^ 2 - a ^ 2) ^ 2 := sq_nonneg _
    nlinarith

private lemma sin_pi_sub_two_mul_arctan_div {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    sin (π - 2 * arctan (x / a)) = 2 * a * x / (x ^ 2 + a ^ 2) := by
  rw [sin_pi_sub, sin_two_mul, sin_arctan, cos_arctan]
  have hden : 0 < x ^ 2 + a ^ 2 := by positivity
  have h1 : 1 + (x / a) ^ 2 = (x ^ 2 + a ^ 2) / a ^ 2 := by field_simp [ha]; ring
  rw [h1, mul_assoc, div_mul_div_comm, mul_one, mul_self_sqrt (by positivity)]
  field_simp [ha, hden.ne']

private lemma one_sub_biquadratic_mod_sq_mul_sin_sq {a c : ℝ} (ha : a ≠ 0) (x : ℝ) :
    1 - ((a ^ 2 - c) / (2 * a ^ 2)) * sin (π - 2 * arctan (x / a)) ^ 2 =
      (x ^ 4 + 2 * c * x ^ 2 + a ^ 4) / (x ^ 2 + a ^ 2) ^ 2 := by
  rw [sin_pi_sub_two_mul_arctan_div ha x]
  have hden : 0 < x ^ 2 + a ^ 2 := by positivity
  field_simp [ha, hden.ne']
  ring

private lemma hasDerivAt_pi_sub_two_mul_arctan_div {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ π - 2 * arctan (t / a)) (-2 * a / (x ^ 2 + a ^ 2)) x := by
  convert ((hasDerivAt_arctan_div ha x).const_mul 2).const_sub π using 1
  ring

private lemma legendreK_eq_half_integral_zero_pi {k : ℝ} :
    TauCeti.Real.legendreK k =
      (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..π, (1 - k ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
  have h := TauCeti.Real.legendreF_int_mul_pi k 1
  rw [TauCeti.Real.legendreF_def, Int.cast_one, one_mul, mul_one] at h
  linarith

private lemma intervalIntegral_inv_sqrt_biquadratic {a c : ℝ} (ha : 0 < a) (hc_lo : -a ^ 2 < c)
    (hc_hi : c ≤ a ^ 2) (L : ℝ) :
    (∫ x in (0 : ℝ)..L, (Real.sqrt (x ^ 4 + 2 * c * x ^ 2 + a ^ 4))⁻¹) =
      (2 * a)⁻¹ * ∫ θ in (π - 2 * arctan (L / a))..π,
        (1 - (Real.sqrt (a ^ 2 - c) / (a * Real.sqrt 2)) ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
  have hac_nonneg : 0 ≤ a ^ 2 - c := sub_nonneg.mpr hc_hi
  set k : ℝ := Real.sqrt (a ^ 2 - c) / (a * Real.sqrt 2)
  have hk_sq : k ^ 2 = (a ^ 2 - c) / (2 * a ^ 2) := by
    dsimp [k]
    rw [div_pow, mul_pow, Real.sq_sqrt hac_nonneg, Real.sq_sqrt (by norm_num)]
    ring
  have hk_lt : k ^ 2 < 1 := by
    rw [hk_sq, div_lt_one (by positivity)]
    linarith
  let θ : ℝ → ℝ := fun x ↦ π - 2 * arctan (x / a)
  have hθ_deriv : ∀ x ∈ uIcc (0 : ℝ) L, HasDerivAt θ (-2 * a / (x ^ 2 + a ^ 2)) x :=
    fun x _ ↦ hasDerivAt_pi_sub_two_mul_arctan_div ha.ne' x
  have hθ_cont : ContinuousOn (fun x : ℝ ↦ -2 * a / (x ^ 2 + a ^ 2)) (uIcc (0 : ℝ) L) :=
    (continuous_const.div ((continuous_pow 2).add continuous_const)
      fun x ↦ (by positivity : (0 : ℝ) < x ^ 2 + a ^ 2).ne').continuousOn
  have hcomp := intervalIntegral.integral_comp_mul_deriv hθ_deriv hθ_cont
    (TauCeti.Real.continuous_legendreF_integrand hk_lt)
  have hθ0 : θ 0 = π := by simp [θ]
  have hθL : θ L = π - 2 * arctan (L / a) := rfl
  rw [hθ0, hθL, intervalIntegral.integral_symm (π - 2 * arctan (L / a)) π] at hcomp
  have hint_eq : (∫ x in (0 : ℝ)..L,
      ((fun u ↦ (1 - k ^ 2 * sin u ^ 2) ^ (-1 / 2 : ℝ)) ∘ θ) x * (-2 * a / (x ^ 2 + a ^ 2))) =
      ∫ x in (0 : ℝ)..L, -(2 * a * (Real.sqrt (x ^ 4 + 2 * c * x ^ 2 + a ^ 4))⁻¹) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp [θ, Function.comp_def]
    rw [hk_sq, one_sub_biquadratic_mod_sq_mul_sin_sq ha.ne' x]
    have hnum_pos : 0 < x ^ 4 + 2 * c * x ^ 2 + a ^ 4 := biquadratic_pos ha hc_lo x
    have hden_pos : 0 < x ^ 2 + a ^ 2 := by positivity
    have hrpow : ((x ^ 4 + 2 * c * x ^ 2 + a ^ 4) / (x ^ 2 + a ^ 2) ^ 2) ^ (-1 / 2 : ℝ) =
        (Real.sqrt ((x ^ 4 + 2 * c * x ^ 2 + a ^ 4) / (x ^ 2 + a ^ 2) ^ 2))⁻¹ := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
        ← Real.sqrt_eq_rpow]
    rw [hrpow, Real.sqrt_div hnum_pos.le, Real.sqrt_sq hden_pos.le]
    field_simp [ha.ne', hden_pos.ne', (Real.sqrt_pos.mpr hnum_pos).ne']
  rw [hint_eq, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hcomp
  have ha2 : 2 * a ≠ 0 := by positivity
  exact ((inv_mul_eq_iff_eq_mul₀ ha2).mpr (neg_injective hcomp).symm).symm

private lemma integrableOn_and_integral_Ioi_zero_inv_sqrt_biquadratic_of_gt {a c : ℝ}
    (ha : 0 < a) (hc_lo : -a ^ 2 < c) (hc_hi : c ≤ a ^ 2) :
    IntegrableOn (fun x : ℝ ↦ (Real.sqrt (x ^ 4 + 2 * c * x ^ 2 + a ^ 4))⁻¹) (Ioi 0) volume ∧
      (∫ x in Ioi (0 : ℝ), (Real.sqrt (x ^ 4 + 2 * c * x ^ 2 + a ^ 4))⁻¹) =
        a⁻¹ * TauCeti.Real.legendreK (Real.sqrt (a ^ 2 - c) / (a * Real.sqrt 2)) := by
  have hac_nonneg : 0 ≤ a ^ 2 - c := sub_nonneg.mpr hc_hi
  set k : ℝ := Real.sqrt (a ^ 2 - c) / (a * Real.sqrt 2)
  have hk_sq : k ^ 2 = (a ^ 2 - c) / (2 * a ^ 2) := by
    dsimp [k]
    rw [div_pow, mul_pow, Real.sq_sqrt hac_nonneg, Real.sq_sqrt (by norm_num)]
    ring
  have hk_lt : k ^ 2 < 1 := by
    rw [hk_sq, div_lt_one (by positivity)]
    linarith
  let f : ℝ → ℝ := fun x ↦ (Real.sqrt (x ^ 4 + 2 * c * x ^ 2 + a ^ 4))⁻¹
  let F : ℝ → ℝ := fun L ↦ ∫ x in (0 : ℝ)..L, f x
  have hf_cont : Continuous f := by
    refine Continuous.inv₀ (Real.continuous_sqrt.comp (by fun_prop)) fun x ↦ ?_
    exact (Real.sqrt_pos.mpr (biquadratic_pos ha hc_lo x)).ne'
  have hF_deriv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (f x) x := fun x _ ↦
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 x)
      (hf_cont.stronglyMeasurableAtFilter _ _) hf_cont.continuousAt
  have hθ_lim : Tendsto (fun L : ℝ ↦ π - 2 * arctan (L / a)) atTop (𝓝 0) := by
    have hat : Tendsto (fun L : ℝ ↦ arctan (L / a)) atTop (𝓝 (π / 2)) :=
      (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const ha)
    have h0 : π - 2 * (π / 2) = 0 := by ring
    rw [← h0]
    exact tendsto_const_nhds.sub (hat.const_mul 2)
  let g : ℝ → ℝ := fun u ↦ (1 - k ^ 2 * sin u ^ 2) ^ (-1 / 2 : ℝ)
  have hg_cont : Continuous g := TauCeti.Real.continuous_legendreF_integrand hk_lt
  have hG_cont : Continuous (fun y : ℝ ↦ ∫ u in y..π, g u) := by
    have h1 : ∀ y : ℝ, (∫ u in y..π, g u) = (∫ u in (0 : ℝ)..π, g u) - ∫ u in (0 : ℝ)..y, g u :=
      fun y ↦ by
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable (μ := volume) 0 y)
          (hg_cont.intervalIntegrable (μ := volume) y π)
        linarith
    have hfn : (fun y : ℝ ↦ ∫ u in y..π, g u) =
        fun y : ℝ ↦ (∫ u in (0 : ℝ)..π, g u) - ∫ u in (0 : ℝ)..y, g u := funext h1
    rw [hfn]
    refine continuous_const.sub (continuous_iff_continuousAt.mpr fun y ↦ ?_)
    exact (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 y)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt).continuousAt
  have hF_lim : Tendsto F atTop (𝓝 (a⁻¹ * TauCeti.Real.legendreK k)) := by
    have hcongr : F = fun L : ℝ ↦ (2 * a)⁻¹ * ∫ u in (π - 2 * arctan (L / a))..π, g u :=
      funext (intervalIntegral_inv_sqrt_biquadratic ha hc_lo hc_hi)
    rw [hcongr]
    have hlim := (hG_cont.continuousAt.tendsto.comp hθ_lim).const_mul (2 * a)⁻¹
    have hval : (2 * a)⁻¹ * ∫ u in (0 : ℝ)..π, g u = a⁻¹ * TauCeti.Real.legendreK k := by
      dsimp [g]
      rw [legendreK_eq_half_integral_zero_pi]
      have ha_ne : a ≠ 0 := ha.ne'
      field_simp [ha_ne]
    rwa [hval] at hlim
  have hint : IntegrableOn f (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hF_deriv (fun x _ ↦ by dsimp [f]; positivity) hF_lim
  refine ⟨hint, ?_⟩
  have heval := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hint hF_lim
  simpa [F] using heval

/-- For `0 < a` and `|c| < a ^ 2`, `x ↦ (Real.sqrt (x ^ 4 + 2 * c * x ^ 2 + a ^ 4))⁻¹` is
Lebesgue integrable on `Set.Ioi 0`. -/
theorem integrableOn_Ioi_zero_inv_sqrt_biquadratic {a c : ℝ} (ha : 0 < a) (hc : |c| < a ^ 2) :
    IntegrableOn (fun x : ℝ ↦ (Real.sqrt (x ^ 4 + 2 * c * x ^ 2 + a ^ 4))⁻¹) (Ioi 0) volume :=
  (integrableOn_and_integral_Ioi_zero_inv_sqrt_biquadratic_of_gt ha
    (abs_lt.mp hc).1 (abs_lt.mp hc).2.le).1

private lemma not_integrableOn_Ioi_zero_inv_sqrt_biquadratic_neg_sq {a : ℝ} (ha : 0 < a) :
    ¬ IntegrableOn (fun x : ℝ ↦ (Real.sqrt (x ^ 4 + 2 * (-a ^ 2) * x ^ 2 + a ^ 4))⁻¹)
      (Ioi 0) volume := by
  intro hint
  have hsub : Ioo a (a + 1) ⊆ Ioi (0 : ℝ) := fun x hx ↦ ha.trans hx.1
  have hint_Ioo : IntegrableOn
      (fun x : ℝ ↦ (Real.sqrt (x ^ 4 + 2 * (-a ^ 2) * x ^ 2 + a ^ 4))⁻¹)
      (Ioo a (a + 1)) volume := hint.mono_set hsub
  have hlow : IntegrableOn (fun x : ℝ ↦ (2 * a + 1)⁻¹ * (x - a) ^ (-1 : ℝ))
      (Ioo a (a + 1)) volume := by
    refine hint_Ioo.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hxa : 0 < x - a := sub_pos.mpr hx.1
    have hxa1 : x - a < 1 := by linarith [hx.2]
    have hfac : x ^ 4 + 2 * (-a ^ 2) * x ^ 2 + a ^ 4 = (x ^ 2 - a ^ 2) ^ 2 := by ring
    have hsq_pos : 0 < x ^ 2 - a ^ 2 := by nlinarith [hx.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), rpow_neg_one, hfac,
      Real.sqrt_sq hsq_pos.le, inv_mul_eq_div, div_le_iff₀ (by positivity)]
    have hprod_le : x ^ 2 - a ^ 2 ≤ (x - a) * (2 * a + 1) := by nlinarith [hx.1, hx.2]
    calc
      (x - a)⁻¹ = ((x - a) * (2 * a + 1))⁻¹ * (2 * a + 1) := by
        rw [mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity : (2 * a + 1 : ℝ) ≠ 0), mul_one]
      _ ≤ (x ^ 2 - a ^ 2)⁻¹ * (2 * a + 1) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hsq_pos hprod_le) (by positivity)
  have hmul : IntegrableOn (fun x : ℝ ↦ (2 * a + 1) * ((2 * a + 1)⁻¹ * (x - a) ^ (-1 : ℝ)))
      (Ioo a (a + 1)) volume := hlow.const_mul (2 * a + 1)
  have h1 : IntegrableOn (fun x : ℝ ↦ (x - a) ^ (-1 : ℝ)) (Ioo a (a + 1)) volume := by
    refine hmul.congr_fun (fun x _ ↦ ?_) measurableSet_Ioo
    dsimp only
    have hne : (2 * a + 1 : ℝ) ≠ 0 := by positivity
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hint_ab : IntervalIntegrable (fun x : ℝ ↦ (x - a) ^ (-1 : ℝ)) volume a (a + 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mpr h1
  have hint_01 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-1 : ℝ)) volume 0 1 := by
    simpa using hint_ab.comp_add_right a
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one,
    intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hint_01
  linarith

private lemma legendreK_one_eq_zero : TauCeti.Real.legendreK 1 = 0 := by
  rw [TauCeti.Real.legendreK_def, TauCeti.Real.legendreF_def, intervalIntegral.integral_undef]
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity : (0 : ℝ) ≤ π / 2)]
  intro hint
  have hlow : IntegrableOn (fun θ : ℝ ↦ (π / 2 - θ) ^ (-1 : ℝ)) (Ioo (0 : ℝ) (π / 2)) volume := by
    refine hint.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hrem : 0 < π / 2 - θ := sub_pos.mpr hθ.2
    have hcos_pos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
    have hcos_le : cos θ ≤ π / 2 - θ := by
      rw [← sin_pi_div_two_sub]
      exact sin_le hrem.le
    have hrpow : ((1 - 1 ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ)) = (cos θ)⁻¹ := by
      rw [one_pow, one_mul, ← cos_sq', show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq hcos_pos.le]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), rpow_neg_one, hrpow]
    exact inv_anti₀ hcos_pos hcos_le
  have hcomp := (Measure.measurePreserving_sub_left volume (π / 2)).integrableOn_comp_preimage
    (Homeomorph.subLeft (π / 2)).measurableEmbedding |>.mpr hlow
  have hpre : (π / 2 - ·) ⁻¹' Ioo (0 : ℝ) (π / 2) = Ioo (0 : ℝ) (π / 2) := by
    ext t; simp
  rw [hpre] at hcomp
  have hpow : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioo (0 : ℝ) (π / 2)) volume :=
    hcomp.congr_fun (fun t _ ↦ by simp) measurableSet_Ioo
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff (half_pos pi_pos)] at hpow
  linarith

/-- For `0 < a` and `|c| ≤ a ^ 2`,
`∫ x in Set.Ioi (0 : ℝ), (Real.sqrt (x ^ 4 + 2 * c * x ^ 2 + a ^ 4))⁻¹` equals
`a⁻¹ * TauCeti.Real.legendreK (Real.sqrt (a ^ 2 - c) / (a * Real.sqrt 2))`.
At the singular endpoint `c = -a ^ 2`, both sides equal `0`. -/
theorem integral_Ioi_zero_inv_sqrt_biquadratic {a c : ℝ} (ha : 0 < a) (hc : |c| ≤ a ^ 2) :
    (∫ x in Ioi (0 : ℝ), (Real.sqrt (x ^ 4 + 2 * c * x ^ 2 + a ^ 4))⁻¹) =
      a⁻¹ * TauCeti.Real.legendreK (Real.sqrt (a ^ 2 - c) / (a * Real.sqrt 2)) := by
  rcases eq_or_lt_of_le (abs_le.mp hc).1 with hce | hc_lo
  · have hc_eq : c = -a ^ 2 := hce.symm
    subst hc_eq
    rw [MeasureTheory.integral_undef (not_integrableOn_Ioi_zero_inv_sqrt_biquadratic_neg_sq ha)]
    have hk1 : Real.sqrt (a ^ 2 - -a ^ 2) / (a * Real.sqrt 2) = 1 := by
      have h2a : a ^ 2 - -a ^ 2 = (a * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
      rw [h2a, Real.sqrt_sq (by positivity), div_self (by positivity)]
    rw [hk1, legendreK_one_eq_zero, mul_zero]
  · exact (integrableOn_and_integral_Ioi_zero_inv_sqrt_biquadratic_of_gt ha hc_lo
      (abs_le.mp hc).2).2

end BiquadraticEllipticIntegral

/-! ### Complex quadratic resolvent integrals -/

section ComplexQuadraticResolvent

private lemma norm_sq_ofReal_sq_add_sq (lam : ℂ) (t : ℝ) :
    ‖(t : ℂ) ^ 2 + lam ^ 2‖ ^ 2 =
      ((t + lam.im) ^ 2 + lam.re ^ 2) * ((t - lam.im) ^ 2 + lam.re ^ 2) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, sq, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma partial_fraction_biquadratic {μ ν : ℝ} (hμ : μ ≠ 0) (hν : ν ≠ 0) (t : ℝ) :
    (((t + ν) ^ 2 + μ ^ 2) * ((t - ν) ^ 2 + μ ^ 2))⁻¹ =
      1 / (8 * ν * (μ ^ 2 + ν ^ 2)) *
        (2 * (t + ν) / ((t + ν) ^ 2 + μ ^ 2) - 2 * (t - ν) / ((t - ν) ^ 2 + μ ^ 2)) +
      1 / (4 * (μ ^ 2 + ν ^ 2)) *
        (1 / ((t + ν) ^ 2 + μ ^ 2) + 1 / ((t - ν) ^ 2 + μ ^ 2)) := by
  have h1 : (t + ν) ^ 2 + μ ^ 2 ≠ 0 := by positivity
  have h2 : (t - ν) ^ 2 + μ ^ 2 ≠ 0 := by positivity
  have h3 : μ ^ 2 + ν ^ 2 ≠ 0 := by positivity
  field_simp [hμ, hν, h1, h2, h3]
  ring

private lemma integrableOn_and_integral_Ioi_zero_inv_norm_sq_add_sq {lam : ℂ}
    (hre : lam.re ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ (‖(t : ℂ) ^ 2 + lam ^ 2‖ ^ 2)⁻¹) (Ioi 0) volume ∧
      (∫ t in Ioi (0 : ℝ), (‖(t : ℂ) ^ 2 + lam ^ 2‖ ^ 2)⁻¹) =
        π / (4 * ‖lam‖ ^ 2 * |lam.re|) := by
  set μ : ℝ := lam.re
  set ν : ℝ := lam.im
  have hμ_sq : 0 < μ ^ 2 := sq_pos_of_ne_zero hre
  have habs_μ : 0 < |μ| := abs_pos.mpr hre
  have hlam_sq : ‖lam‖ ^ 2 = μ ^ 2 + ν ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [μ, ν]; ring
  have hcongr : (fun t : ℝ ↦ (‖(t : ℂ) ^ 2 + lam ^ 2‖ ^ 2)⁻¹) =
      fun t : ℝ ↦ (((t + ν) ^ 2 + μ ^ 2) * ((t - ν) ^ 2 + μ ^ 2))⁻¹ :=
    funext fun t ↦ by rw [norm_sq_ofReal_sq_add_sq]
  rw [hcongr, hlam_sq]
  by_cases hν : ν = 0
  · let F₀ : ℝ → ℝ := fun t ↦
      t / (2 * μ ^ 2 * (t ^ 2 + μ ^ 2)) + (2 * μ ^ 2 * |μ|)⁻¹ * arctan (t / |μ|)
    have hF₀_deriv : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt F₀ (((t + ν) ^ 2 + μ ^ 2) * ((t - ν) ^ 2 + μ ^ 2))⁻¹ t := fun t _ ↦ by
      have hden : 0 < t ^ 2 + μ ^ 2 := by positivity
      have hd1 : HasDerivAt (fun s : ℝ ↦ s / (2 * μ ^ 2 * (s ^ 2 + μ ^ 2)))
          ((1 * (2 * μ ^ 2 * (t ^ 2 + μ ^ 2)) - t * (2 * μ ^ 2 * (2 * t))) /
            (2 * μ ^ 2 * (t ^ 2 + μ ^ 2)) ^ 2) t := by
        refine (hasDerivAt_id' t).div ?_ (by positivity)
        convert (((hasDerivAt_pow 2 t).add_const (μ ^ 2)).const_mul (2 * μ ^ 2)) using 1
        ring
      have hd2 := (hasDerivAt_arctan_div habs_μ.ne' t).const_mul (2 * μ ^ 2 * |μ|)⁻¹
      convert hd1.add hd2 using 1
      rw [hν, add_zero, sub_zero, sq_abs]
      field_simp [hre, habs_μ.ne', hden.ne']
      ring
    have hF₀_lim : Tendsto F₀ atTop (𝓝 (π / (4 * (μ ^ 2 + ν ^ 2) * |μ|))) := by
      have hlim1 : Tendsto (fun t : ℝ ↦ t / (2 * μ ^ 2 * (t ^ 2 + μ ^ 2))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ ↦ (1 : ℝ) / (2 * μ ^ 2 * (t + μ ^ 2 * t⁻¹))) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (((tendsto_id.atTop_add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)).const_mul_atTop
              (by positivity)))
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with t ht
        field_simp [ht.ne', hre]
      have hlim2 : Tendsto (fun t : ℝ ↦ (2 * μ ^ 2 * |μ|)⁻¹ * arctan (t / |μ|))
          atTop (𝓝 ((2 * μ ^ 2 * |μ|)⁻¹ * (π / 2))) :=
        ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
          (tendsto_id.atTop_div_const habs_μ)).const_mul _
      have hsum := hlim1.add hlim2
      rw [zero_add] at hsum
      convert hsum using 2
      simp only [hν]
      field_simp [hre, habs_μ.ne']
      ring
    have hint := integrableOn_Ioi_deriv_of_nonneg' hF₀_deriv (fun t _ ↦ by positivity) hF₀_lim
    refine ⟨hint, ?_⟩
    have heval := integral_Ioi_of_hasDerivAt_of_tendsto' hF₀_deriv hint hF₀_lim
    have hF₀0 : F₀ 0 = 0 := by simp [F₀]
    rwa [hF₀0, sub_zero] at heval
  · let F₁ : ℝ → ℝ := fun t ↦
      1 / (8 * ν * (μ ^ 2 + ν ^ 2)) * log (((t + ν) ^ 2 + μ ^ 2) / ((t - ν) ^ 2 + μ ^ 2)) +
      1 / (4 * (μ ^ 2 + ν ^ 2) * |μ|) * (arctan ((t + ν) / |μ|) + arctan ((t - ν) / |μ|))
    have hF₁_deriv : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt F₁ (((t + ν) ^ 2 + μ ^ 2) * ((t - ν) ^ 2 + μ ^ 2))⁻¹ t := fun t _ ↦ by
      have hd_plus : HasDerivAt (fun s : ℝ ↦ (s + ν) ^ 2 + μ ^ 2) (2 * (t + ν)) t := by
        convert ((hasDerivAt_id' t).add_const ν).pow 2 |>.add_const (μ ^ 2) using 1; ring
      have hd_minus : HasDerivAt (fun s : ℝ ↦ (s - ν) ^ 2 + μ ^ 2) (2 * (t - ν)) t := by
        convert ((hasDerivAt_id' t).sub_const ν).pow 2 |>.add_const (μ ^ 2) using 1; ring
      have hd_quot := hd_plus.div hd_minus (by positivity)
      have hquot_ne : ((t + ν) ^ 2 + μ ^ 2) / ((t - ν) ^ 2 + μ ^ 2) ≠ 0 :=
        ne_of_gt (div_pos (by positivity) (by positivity))
      have hd_log := (hd_quot.log hquot_ne).const_mul (1 / (8 * ν * (μ ^ 2 + ν ^ 2)))
      have hd_at1 := (hasDerivAt_arctan_div habs_μ.ne' (t + ν)).comp t
        ((hasDerivAt_id' t).add_const ν)
      have hd_at2 := (hasDerivAt_arctan_div habs_μ.ne' (t - ν)).comp t
        ((hasDerivAt_id' t).sub_const ν)
      have hd_at := (hd_at1.add hd_at2).const_mul (1 / (4 * (μ ^ 2 + ν ^ 2) * |μ|))
      refine (hd_log.add hd_at).congr_deriv ?_
      dsimp only [Pi.div_apply, Pi.add_apply, Function.comp_def]
      rw [partial_fraction_biquadratic hre hν t, sq_abs]
      have h1 : (t + ν) ^ 2 + μ ^ 2 ≠ 0 := by positivity
      have h2 : (t - ν) ^ 2 + μ ^ 2 ≠ 0 := by positivity
      have h3 : μ ^ 2 + ν ^ 2 ≠ 0 := by positivity
      field_simp [hre, habs_μ.ne', hν, h1, h2, h3]
    have hF₁_lim : Tendsto F₁ atTop (𝓝 (π / (4 * (μ ^ 2 + ν ^ 2) * |μ|))) := by
      have hquot_lim : Tendsto (fun t : ℝ ↦ ((t + ν) ^ 2 + μ ^ 2) / ((t - ν) ^ 2 + μ ^ 2))
          atTop (𝓝 1) := by
        have h1 : Tendsto (fun t : ℝ ↦
            ((1 + ν * t⁻¹) ^ 2 + μ ^ 2 * t⁻¹ ^ 2) / ((1 - ν * t⁻¹) ^ 2 + μ ^ 2 * t⁻¹ ^ 2))
            atTop (𝓝 (((1 + ν * 0) ^ 2 + μ ^ 2 * 0 ^ 2) /
              ((1 - ν * 0) ^ 2 + μ ^ 2 * 0 ^ 2))) :=
          ((((tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)).pow 2).add
            (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.pow 2))).div
            (((tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_atTop_zero)).pow 2).add
            (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.pow 2))) (by norm_num))
        have h1' : Tendsto (fun t : ℝ ↦
            ((1 + ν * t⁻¹) ^ 2 + μ ^ 2 * t⁻¹ ^ 2) / ((1 - ν * t⁻¹) ^ 2 + μ ^ 2 * t⁻¹ ^ 2))
            atTop (𝓝 1) := by simpa using h1
        refine h1'.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with t ht
        field_simp [ht.ne']
      have hlog_lim : Tendsto (fun t : ℝ ↦
          1 / (8 * ν * (μ ^ 2 + ν ^ 2)) * log (((t + ν) ^ 2 + μ ^ 2) / ((t - ν) ^ 2 + μ ^ 2)))
          atTop (𝓝 0) := by
        simpa using ((continuousAt_log one_ne_zero).tendsto.comp hquot_lim).const_mul _
      have hat1_lim : Tendsto (fun t : ℝ ↦ arctan ((t + ν) / |μ|)) atTop (𝓝 (π / 2)) :=
        (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
          ((tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const habs_μ)
      have hat2_lim : Tendsto (fun t : ℝ ↦ arctan ((t - ν) / |μ|)) atTop (𝓝 (π / 2)) :=
        (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
          ((tendsto_atTop_add_const_right atTop (-ν) tendsto_id).atTop_div_const habs_μ)
      have hsum := hlog_lim.add
        ((hat1_lim.add hat2_lim).const_mul (1 / (4 * (μ ^ 2 + ν ^ 2) * |μ|)))
      convert hsum using 2
      have h3 : μ ^ 2 + ν ^ 2 ≠ 0 := by positivity
      field_simp [habs_μ.ne', h3]
      ring
    have hint := integrableOn_Ioi_deriv_of_nonneg' hF₁_deriv (fun t _ ↦ by positivity) hF₁_lim
    refine ⟨hint, ?_⟩
    have heval := integral_Ioi_of_hasDerivAt_of_tendsto' hF₁_deriv hint hF₁_lim
    have hF₁0 : F₁ 0 = 0 := by
      dsimp [F₁]
      have hq0 : ((0 + ν) ^ 2 + μ ^ 2) / ((0 - ν) ^ 2 + μ ^ 2) = 1 := by
        have hden : (0 - ν) ^ 2 + μ ^ 2 ≠ 0 := by positivity
        field_simp [hden]; ring
      have ha0 : (0 - ν) / |μ| = -((0 + ν) / |μ|) := by ring
      rw [hq0, log_one, ha0, arctan_neg]
      ring
    rwa [hF₁0, sub_zero] at heval

/-- For `lam : ℂ` with `lam.re ≠ 0`, `t ↦ (‖(t : ℂ) ^ 2 + lam ^ 2‖ ^ 2)⁻¹` is integrable on
`Set.Ioi 0`. -/
theorem integrableOn_Ioi_zero_inv_norm_sq_add_sq {lam : ℂ} (hre : lam.re ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ (‖(t : ℂ) ^ 2 + lam ^ 2‖ ^ 2)⁻¹) (Ioi 0) volume :=
  (integrableOn_and_integral_Ioi_zero_inv_norm_sq_add_sq hre).1

/-- For `lam : ℂ` with `lam.re ≠ 0`,
`∫ t in Set.Ioi (0 : ℝ), (‖(t : ℂ) ^ 2 + lam ^ 2‖ ^ 2)⁻¹ = π / (4 * ‖lam‖ ^ 2 * |lam.re|)`. -/
theorem integral_Ioi_zero_inv_norm_sq_add_sq {lam : ℂ} (hre : lam.re ≠ 0) :
    (∫ t in Ioi (0 : ℝ), (‖(t : ℂ) ^ 2 + lam ^ 2‖ ^ 2)⁻¹) =
      π / (4 * ‖lam‖ ^ 2 * |lam.re|) :=
  (integrableOn_and_integral_Ioi_zero_inv_norm_sq_add_sq hre).2

private lemma norm_sq_ofReal_sq_add_sq_even (lam : ℂ) (t : ℝ) :
    (‖((-t : ℝ) : ℂ) ^ 2 + lam ^ 2‖ ^ 2)⁻¹ = (‖(t : ℂ) ^ 2 + lam ^ 2‖ ^ 2)⁻¹ := by
  simp [norm_sq_ofReal_sq_add_sq]

/-- For `lam : ℂ` with `lam.re ≠ 0`, `t ↦ (‖(t : ℂ) ^ 2 + lam ^ 2‖ ^ 2)⁻¹` is integrable on `ℝ`. -/
theorem integrable_inv_norm_sq_add_sq {lam : ℂ} (hre : lam.re ≠ 0) :
    Integrable (fun t : ℝ ↦ (‖(t : ℂ) ^ 2 + lam ^ 2‖ ^ 2)⁻¹) volume := by
  let f : ℝ → ℝ := fun t ↦ (‖(t : ℂ) ^ 2 + lam ^ 2‖ ^ 2)⁻¹
  have hpos : IntegrableOn f (Set.Ioi 0) volume := integrableOn_Ioi_zero_inv_norm_sq_add_sq hre
  have hpos_ici : IntegrableOn f (Set.Ici 0) volume := by
    have hici : Set.Ici (0 : ℝ) = {0} ∪ Set.Ioi 0 := by ext x; simp [le_iff_eq_or_lt]
    rw [hici, integrableOn_union]
    exact ⟨integrableOn_singleton (hx := by simp), hpos⟩
  have hneg : IntegrableOn f (Set.Iic 0) volume := by
    have hcomp := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hpos_ici
    have hpre : Neg.neg ⁻¹' Set.Ici (0 : ℝ) = Set.Iic 0 := by ext t; simp
    have heven : f ∘ Neg.neg = f := funext (norm_sq_ofReal_sq_add_sq_even lam)
    rwa [hpre, heven] at hcomp
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi]
  exact hneg.union hpos

/-- For `lam : ℂ` with `lam.re ≠ 0`,
`∫ t : ℝ, (‖(t : ℂ) ^ 2 + lam ^ 2‖ ^ 2)⁻¹ = π / (2 * ‖lam‖ ^ 2 * |lam.re|)`. -/
theorem integral_inv_norm_sq_add_sq {lam : ℂ} (hre : lam.re ≠ 0) :
    (∫ t : ℝ, (‖(t : ℂ) ^ 2 + lam ^ 2‖ ^ 2)⁻¹) = π / (2 * ‖lam‖ ^ 2 * |lam.re|) := by
  let f : ℝ → ℝ := fun t ↦ (‖(t : ℂ) ^ 2 + lam ^ 2‖ ^ 2)⁻¹
  have hpos : IntegrableOn f (Set.Ioi 0) volume := integrableOn_Ioi_zero_inv_norm_sq_add_sq hre
  have hpos_ici : IntegrableOn f (Set.Ici 0) volume := by
    have hici : Set.Ici (0 : ℝ) = {0} ∪ Set.Ioi 0 := by ext x; simp [le_iff_eq_or_lt]
    rw [hici, integrableOn_union]
    exact ⟨integrableOn_singleton (hx := by simp), hpos⟩
  have hneg : IntegrableOn f (Set.Iic 0) volume := by
    have hcomp := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hpos_ici
    have hpre : Neg.neg ⁻¹' Set.Ici (0 : ℝ) = Set.Iic 0 := by ext t; simp
    have heven : f ∘ Neg.neg = f := funext (norm_sq_ofReal_sq_add_sq_even lam)
    rwa [hpre, heven] at hcomp
  have hint_neg : (∫ t in Set.Iic (0 : ℝ), f t) = ∫ t in Set.Ioi (0 : ℝ), f t := by
    have hmp := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding f (Set.Ici 0)
    have hpre : Neg.neg ⁻¹' Set.Ici (0 : ℝ) = Set.Iic 0 := by ext t; simp
    have heven : ∀ t, f (-t) = f t := norm_sq_ofReal_sq_add_sq_even lam
    rw [hpre] at hmp
    simpa [heven, MeasureTheory.integral_Ici_eq_integral_Ioi] using hmp
  have hsum :=
    MeasureTheory.integral_add_compl (measurableSet_Ioi (a := (0 : ℝ)))
      (integrable_inv_norm_sq_add_sq hre)
  rw [Set.compl_Ioi, hint_neg] at hsum
  change ∫ t : ℝ, f t = _
  rw [← hsum, integral_Ioi_zero_inv_norm_sq_add_sq hre]
  have hlam : ‖lam‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ hre (by simp [h])
  field_simp [hlam, abs_ne_zero.mpr hre]
  ring

private lemma norm_ofReal_sq_add_sq_eq_sqrt_biquadratic (lam : ℂ) (t : ℝ) :
    ‖(t : ℂ) ^ 2 + lam ^ 2‖ =
      Real.sqrt (t ^ 4 + 2 * (lam.re ^ 2 - lam.im ^ 2) * t ^ 2 + ‖lam‖ ^ 4) := by
  have hsq : ‖(t : ℂ) ^ 2 + lam ^ 2‖ ^ 2 =
      t ^ 4 + 2 * (lam.re ^ 2 - lam.im ^ 2) * t ^ 2 + ‖lam‖ ^ 4 := by
    rw [norm_sq_ofReal_sq_add_sq,
      show ‖lam‖ ^ 4 = (‖lam‖ ^ 2) ^ 2 by ring, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- For `lam : ℂ` with `lam.re ≠ 0`, `t ↦ (‖(t : ℂ) ^ 2 + lam ^ 2‖)⁻¹` is integrable on
`Set.Ioi 0`. -/
theorem integrableOn_Ioi_zero_inv_norm_add_sq {lam : ℂ} (hre : lam.re ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ (‖(t : ℂ) ^ 2 + lam ^ 2‖)⁻¹) (Ioi 0) volume := by
  by_cases him : lam.im = 0
  · have hcongr : (fun t : ℝ ↦ (‖(t : ℂ) ^ 2 + lam ^ 2‖)⁻¹) =
        fun t : ℝ ↦ 1 / (t ^ 2 + |lam.re| ^ 2) := by
      ext t
      rw [norm_ofReal_sq_add_sq_eq_sqrt_biquadratic, him,
        show ‖lam‖ ^ 4 = (‖lam‖ ^ 2) ^ 2 by ring, Complex.sq_norm, Complex.normSq_apply, him]
      have hfac : t ^ 4 + 2 * (lam.re ^ 2 - 0 ^ 2) * t ^ 2 + (lam.re * lam.re + 0 * 0) ^ 2 =
          (t ^ 2 + |lam.re| ^ 2) ^ 2 := by rw [sq_abs]; ring
      rw [hfac, Real.sqrt_sq (by positivity), one_div]
    rw [hcongr]
    exact integrableOn_Ioi_one_div_sq_add_sq (abs_pos.mpr hre) 0
  · have hnorm_pos : 0 < ‖lam‖ := norm_pos_iff.mpr fun h ↦ hre (by simp [h])
    have hc : |lam.re ^ 2 - lam.im ^ 2| < ‖lam‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, abs_lt]
      have hre2 : 0 < lam.re ^ 2 := sq_pos_of_ne_zero hre
      have him2 : 0 < lam.im ^ 2 := sq_pos_of_ne_zero him
      constructor <;> nlinarith
    simpa only [norm_ofReal_sq_add_sq_eq_sqrt_biquadratic] using
      integrableOn_Ioi_zero_inv_sqrt_biquadratic hnorm_pos hc

/-- For `lam : ℂ` with `lam.re ≠ 0`,
`∫ t in Set.Ioi (0 : ℝ), (‖(t : ℂ) ^ 2 + lam ^ 2‖)⁻¹` equals
`‖lam‖⁻¹ * TauCeti.Real.legendreK (|lam.im| / ‖lam‖)`. -/
theorem integral_Ioi_zero_inv_norm_add_sq {lam : ℂ} (hre : lam.re ≠ 0) :
    (∫ t in Ioi (0 : ℝ), (‖(t : ℂ) ^ 2 + lam ^ 2‖)⁻¹) =
      ‖lam‖⁻¹ * TauCeti.Real.legendreK (|lam.im| / ‖lam‖) := by
  have hnorm_pos : 0 < ‖lam‖ := norm_pos_iff.mpr fun h ↦ hre (by simp [h])
  have hc : |lam.re ^ 2 - lam.im ^ 2| ≤ ‖lam‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, abs_le]
    have hre2 : 0 ≤ lam.re ^ 2 := sq_nonneg _
    have him2 : 0 ≤ lam.im ^ 2 := sq_nonneg _
    simp only [← sq] at *
    constructor <;> linarith
  have hk : Real.sqrt (‖lam‖ ^ 2 - (lam.re ^ 2 - lam.im ^ 2)) / (‖lam‖ * Real.sqrt 2) =
      |lam.im| / ‖lam‖ := by
    have hsub : ‖lam‖ ^ 2 - (lam.re ^ 2 - lam.im ^ 2) = (|lam.im| * Real.sqrt 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, sq_abs, Real.sq_sqrt (by norm_num)]
      ring
    rw [hsub, Real.sqrt_sq (by positivity)]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h2, hnorm_pos.ne']
  simp_rw [norm_ofReal_sq_add_sq_eq_sqrt_biquadratic]
  rw [integral_Ioi_zero_inv_sqrt_biquadratic hnorm_pos hc, hk]

/-- Logarithmic upper bound on the resolvent norm integral: for `lam : ℂ` with `lam.re ≠ 0`,
`∫ t in Set.Ioi (0 : ℝ), (‖(t : ℂ) ^ 2 + lam ^ 2‖)⁻¹` is at most
`π / (2 * ‖lam‖) * (1 - 2 / π * Real.log (|lam.re| / ‖lam‖))`. -/
theorem integral_Ioi_zero_inv_norm_add_sq_le {lam : ℂ} (hre : lam.re ≠ 0) :
    (∫ t in Ioi (0 : ℝ), (‖(t : ℂ) ^ 2 + lam ^ 2‖)⁻¹) ≤
      π / (2 * ‖lam‖) * (1 - 2 / π * log (|lam.re| / ‖lam‖)) := by
  have hnorm_pos : 0 < ‖lam‖ := norm_pos_iff.mpr fun h ↦ hre (by simp [h])
  have habs_re : 0 < |lam.re| := abs_pos.mpr hre
  have h1sub : 1 - (|lam.im| / ‖lam‖) ^ 2 = (|lam.re| / ‖lam‖) ^ 2 := by
    rw [div_pow, div_pow, sq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]
    have hden : lam.re ^ 2 + lam.im ^ 2 ≠ 0 := by positivity
    field_simp [hden]
    ring
  have hk_lt : (|lam.im| / ‖lam‖) ^ 2 < 1 := by
    have hpos : 0 < (|lam.re| / ‖lam‖) ^ 2 := sq_pos_of_pos (div_pos habs_re hnorm_pos)
    linarith
  rw [integral_Ioi_zero_inv_norm_add_sq hre]
  calc
    ‖lam‖⁻¹ * TauCeti.Real.legendreK (|lam.im| / ‖lam‖)
        ≤ ‖lam‖⁻¹ * (π / 2 * (1 - log (1 - (|lam.im| / ‖lam‖) ^ 2) / π)) :=
      mul_le_mul_of_nonneg_left (legendreK_le_pi_div_two_mul_one_sub_log hk_lt) (by positivity)
    _ = ‖lam‖⁻¹ * (π / 2 * (1 - (2 * log (|lam.re| / ‖lam‖)) / π)) := by
      rw [h1sub, log_pow, Nat.cast_ofNat]
    _ = π / (2 * ‖lam‖) * (1 - 2 / π * log (|lam.re| / ‖lam‖)) := by
      field_simp [hnorm_pos.ne', pi_ne_zero]

end ComplexQuadraticResolvent

end Real
