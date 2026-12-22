module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import PaperLib.Analysis.SpecialFunctions.GammaBinet
import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import TauCeti.Analysis.SpecialFunctions.Gamma.Log
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor

/-!
# Refined Batir Bounds and Boyd's Complex Stirling Remainder Bound for Gamma

This module establishes two families of uniform effective Stirling bounds under standard Lean
axioms:

1. In `namespace Real`, Batir's square-root upper and lower bounds for `Real.Gamma (x + 1)` on
   `1 ≤ x`, refining the square-root shift from `x + 1 / 6` (lower bound) to
   `x + Real.exp 1 ^ 2 / (2 * Real.pi) - 1` (upper bound, sharp at `x = 1`), together with the
   numerical estimate `Real.exp 1 ^ 2 / (2 * Real.pi) - 1 < 177 / 1000`.
2. In `namespace Complex`, the principal Stirling main term `Complex.stirlingMain` and Boyd's
   multiplicative Gamma remainder `Complex.boydGammaRem z = Complex.Gamma z / stirlingMain z - 1`
   on the open right half-plane `0 < z.re`, together with explicit vertical-line modulus formulas
   and Boyd's uniform remainder bound `‖boydGammaRem z‖ ≤ 3 / (2 * Real.pi ^ 2 * ‖z‖)`.

## Main declarations

* `Real.batir_sqrt_le_Gamma`:
  `√(2 * π * (x + 1 / 6)) * (x / exp 1) ^ x ≤ Gamma (x + 1)` for `1 ≤ x`.
* `Real.Gamma_le_batir_sqrt`:
  `Gamma (x + 1) ≤ √(2 * π * (x + exp 1 ^ 2 / (2 * π) - 1)) * (x / exp 1) ^ x` for `1 ≤ x`.
* `Real.exp_sq_div_two_pi_sub_one_lt`:
  `exp 1 ^ 2 / (2 * π) - 1 < 177 / 1000`.
* `Complex.stirlingMain`, `Complex.stirlingMain_def`, `Complex.stirlingMain_eq_exp`,
  `Complex.norm_stirlingMain`, `Complex.norm_stirlingMain_sub_mul_I`: principal Stirling main
  term and its modulus on vertical lines `x ± i * y` (`0 < x`).
* `Complex.boydGammaRem`, `Complex.boydGammaRem_def`,
  `Complex.norm_Gamma_eq_stirling_mul_one_add_boydRem`, `Complex.norm_boydGammaRem_le`,
  `Complex.norm_boydGammaRem_le_of_one_le_re`: Boyd's multiplicative Stirling remainder and its
  uniform `O(‖z‖⁻¹)` bound on `0 < z.re`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology intervalIntegral

namespace Real

/-! ### Batir's square-root Gamma bounds for `1 ≤ x` -/

private theorem log_one_add_le_cubic {u : ℝ} (hu : 0 ≤ u) :
    log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := by
  let f : ℝ → ℝ := fun t ↦ t - t ^ 2 / 2 + t ^ 3 / 3 - log (1 + t)
  have hf_cont : ContinuousOn f (Ici 0) := by
    refine (((continuous_id.sub ((continuous_id.pow 2).div_const 2)).add
      ((continuous_id.pow 3).div_const 3)).continuousOn).sub ?_
    refine ContinuousOn.log (continuous_const.add continuous_id).continuousOn ?_
    intro t (ht : 0 ≤ t)
    linarith
  have hf_deriv : ∀ t ∈ interior (Ici (0 : ℝ)),
      HasDerivWithinAt f (t ^ 3 / (1 + t)) (interior (Ici (0 : ℝ))) t := by
    intro t ht
    rw [interior_Ici] at ht
    have ht0 : 0 < t := ht
    have h1t : (1 : ℝ) + t ≠ 0 := by linarith
    have hpoly : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2 + s ^ 3 / 3) (1 - t + t ^ 2) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_id t).pow 2).div_const 2
      have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
        simpa using ((hasDerivAt_id t).pow 3).div_const 3
      exact ((h1.sub h2).add h3).congr_deriv (by ring)
    have hlog : HasDerivAt (fun s : ℝ ↦ log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h1t
    refine ((hpoly.sub hlog).congr_deriv ?_).hasDerivWithinAt
    field_simp [h1t]; ring
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ)) hf_cont hf_deriv
    fun t ht ↦ by rw [interior_Ici] at ht; have ht0 : 0 < t := ht; positivity
  have hle := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
  simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, zero_div,
    add_zero, log_one] at hle
  linarith

private theorem one_div_twelve_sub_inv_360_lt_binetMu {x : ℝ} (hx : 0 < x) :
    1 / (12 * x) - 1 / (360 * x ^ 3) < binetMu x := by
  have h2 := neg_one_pow_mul_binetMu_sub_sum_pos hx 2
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_four]
    norm_num
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    mul_zero, mul_one, Nat.reduceAdd, Nat.reduceMul, pow_one, bernoulli_two, hb4] at h2
  norm_num at h2
  have heq : 1 / 6 / (2 * x) + -(1 / 30) / (12 * x ^ 3) = 1 / (12 * x) - 1 / (360 * x ^ 3) := by
    ring
  linarith

private theorem exp_batir_sqrt_eq {x c : ℝ} (hx : 0 < x) (hc : 0 < x + c) :
    exp ((x + 1 / 2) * log x - x + log (2 * Real.pi) / 2 + log (1 + c / x) / 2) =
      Real.sqrt (2 * Real.pi * (x + c)) * (x / exp 1) ^ x := by
  have hx0 : x ≠ 0 := hx.ne'
  have h1c : 1 + c / x = (x + c) / x := by field_simp [hx0]
  have hlog1 : log (2 * Real.pi) / 2 + log x / 2 + log (1 + c / x) / 2 =
      log (2 * Real.pi * (x + c)) / 2 := by
    rw [h1c, log_div hc.ne' hx0, log_mul (by positivity) hc.ne']
    ring
  have hsqrt : exp (log (2 * Real.pi * (x + c)) / 2) = Real.sqrt (2 * Real.pi * (x + c)) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos (by positivity)]
    congr 1; ring
  have hrpow : exp (x * log x - x) = (x / exp 1) ^ x := by
    rw [rpow_def_of_pos (div_pos hx (exp_pos 1)), log_div hx0 (exp_pos 1).ne', log_exp]
    congr 1; ring
  have hsplit : (x + 1 / 2) * log x - x + log (2 * Real.pi) / 2 + log (1 + c / x) / 2 =
      log (2 * Real.pi * (x + c)) / 2 + (x * log x - x) := by
    linarith [hlog1]
  rw [hsplit, exp_add, hsqrt, hrpow]

/-- **Batir's lower square-root bound** for `Real.Gamma (x + 1)` on `1 ≤ x`:
`√(2 * π * (x + 1 / 6)) * (x / e) ^ x ≤ Γ(x + 1)`. -/
theorem batir_sqrt_le_Gamma {x : ℝ} (hx : 1 ≤ x) :
    Real.sqrt (2 * Real.pi * (x + 1 / 6)) * (x / Real.exp 1) ^ x ≤ Real.Gamma (x + 1) := by
  have hxpos : 0 < x := by linarith
  have hgam : log (Gamma (x + 1)) =
      (x + 1 / 2) * log x - x + log (2 * Real.pi) / 2 + binetMu x := by
    rw [Gamma_add_one hxpos.ne', log_mul hxpos.ne' (Gamma_pos_of_pos hxpos).ne',
      log_Gamma_eq_binetMu hxpos]
    ring
  have hlog_ub := log_one_add_le_cubic (show (0 : ℝ) ≤ 1 / (6 * x) by positivity)
  have hmu_lb := one_div_twelve_sub_inv_360_lt_binetMu hxpos
  have hpoly : (1 / (6 * x) - (1 / (6 * x)) ^ 2 / 2 + (1 / (6 * x)) ^ 3 / 3) / 2 <
      1 / (12 * x) - 1 / (360 * x ^ 3) := by
    have hdiff : (1 / (12 * x) - 1 / (360 * x ^ 3)) -
        (1 / (6 * x) - (1 / (6 * x)) ^ 2 / 2 + (1 / (6 * x)) ^ 3 / 3) / 2 =
        (45 * x - 23) / (6480 * x ^ 3) := by
      field_simp [hxpos.ne']
      ring
    have hpos : 0 < (45 * x - 23) / (6480 * x ^ 3) := by
      exact div_pos (by linarith) (by positivity)
    linarith
  have hineq : (x + 1 / 2) * log x - x + log (2 * Real.pi) / 2 +
      log (1 + (1 / 6) / x) / 2 ≤ log (Gamma (x + 1)) := by
    rw [hgam]
    have h16 : (1 / 6 : ℝ) / x = 1 / (6 * x) := by ring
    rw [h16]
    linarith
  have hexp := exp_le_exp.mpr hineq
  rw [exp_batir_sqrt_eq hxpos (by positivity),
    exp_log (Gamma_pos_of_pos (by positivity))] at hexp
  exact hexp

private theorem exp_sq_div_two_pi_sub_one_bounds :
    176 / 1000 < Real.exp 1 ^ 2 / (2 * Real.pi) - 1 ∧
      Real.exp 1 ^ 2 / (2 * Real.pi) - 1 < 17605 / 100000 := by
  have he_lo : (2.7182818283 : ℝ) < exp 1 := exp_one_gt_d9
  have he_hi : exp 1 < (2.7182818286 : ℝ) := exp_one_lt_d9
  have hpi_lo : (3.1415 : ℝ) < Real.pi := pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := pi_lt_d4
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
    nlinarith

/-- Numerical upper bound `exp 1 ^ 2 / (2 * π) - 1 < 177 / 1000`. -/
theorem exp_sq_div_two_pi_sub_one_lt :
    Real.exp 1 ^ 2 / (2 * Real.pi) - 1 < 177 / 1000 :=
  lt_trans exp_sq_div_two_pi_sub_one_bounds.2 (by norm_num)

private theorem integrableOn_exp_neg_mul_Ioi' {w : ℝ} (hw : 0 < w) :
    IntegrableOn (fun t : ℝ ↦ exp (-w * t)) (Ioi 0) := by
  simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hw) 0

private theorem integral_exp_neg_mul_Ioi' {w : ℝ} (hw : 0 < w) :
    ∫ t in Ioi (0 : ℝ), exp (-w * t) = 1 / w := by
  have h := integral_exp_mul_Ioi (neg_lt_zero.mpr hw) 0
  simp only [mul_zero, exp_zero, neg_div, one_div] at h
  simpa [neg_mul, one_div] using h

private theorem integrableOn_sq_mul_exp_neg_mul_Ioi {w : ℝ} (hw : 0 < w) :
    IntegrableOn (fun t : ℝ ↦ t ^ 2 * exp (-w * t)) (Ioi 0) := by
  have hbase : IntegrableOn (fun t : ℝ ↦ (8 / w ^ 2) * exp (-(w / 2) * t)) (Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi' (half_pos hw)).const_mul _
  refine hbase.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
  have ht0 : 0 < t := ht
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hexp : (w / 2 * t) ^ 2 / 2 ≤ exp (w / 2 * t) := by
    have h1 := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ w / 2 * t) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at h1
    linarith [show (0 : ℝ) ≤ w / 2 * t by positivity]
  have hmul : t ^ 2 * exp (-(w / 2 * t)) ≤ 8 / w ^ 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    have hsq : t ^ 2 = (8 / w ^ 2) * ((w / 2 * t) ^ 2 / 2) := by field_simp [hw.ne']; ring
    rw [hsq]
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  calc t ^ 2 * exp (-w * t)
      = (t ^ 2 * exp (-(w / 2 * t))) * exp (-(w / 2) * t) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ (8 / w ^ 2) * exp (-(w / 2) * t) := mul_le_mul_of_nonneg_right hmul (exp_pos _).le

private theorem integral_sq_mul_exp_neg_mul_Ioi {w : ℝ} (hw : 0 < w) :
    ∫ t in Ioi (0 : ℝ), t ^ 2 * exp (-w * t) = 2 / w ^ 3 := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := (3 : ℝ)) (by norm_num) hw
  have hcongr : ∫ t in Ioi (0 : ℝ), t ^ 2 * exp (-w * t) =
      ∫ t in Ioi (0 : ℝ), t ^ ((3 : ℝ) - 1) * exp (-(w * t)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, rpow_natCast, neg_mul]
  rw [hcongr, h]
  have hg : Gamma 3 = 2 := by
    rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial]
    norm_num
  rw [hg, one_div, inv_rpow hw.le,
    show w ^ (3 : ℝ) = w ^ 3 by exact_mod_cast rpow_natCast w 3]
  ring

private theorem binetKernel_gt_twelve_sub {t : ℝ} (ht : 0 < t) :
    1 / 12 - t ^ 2 / 720 < binetKernel t := by
  have h := neg_one_pow_mul_binetKernelRem_lt 1 ht
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_four]
    norm_num
  have hf4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  simp only [pow_one, binetKernelRem_def, Finset.sum_range_one, mul_zero, pow_zero, mul_one,
    zero_add, Nat.reduceAdd, Nat.reduceMul, bernoulli_two, Nat.factorial_two, hf4, hb4] at h
  norm_num at h
  linarith

private theorem binetMu_one_sub_le {x : ℝ} (hx : 1 ≤ x) :
    (1 / 12 - 1 / 360) - (1 / (12 * x) - 1 / (360 * x ^ 3)) ≤ binetMu 1 - binetMu x := by
  have hxpos : 0 < x := by linarith
  have hlow_int (w : ℝ) (hw : 0 < w) :
      IntegrableOn (fun t : ℝ ↦ (1 / 12 - t ^ 2 / 720) * exp (-w * t)) (Ioi 0) ∧
        ∫ t in Ioi (0 : ℝ), (1 / 12 - t ^ 2 / 720) * exp (-w * t) =
          1 / (12 * w) - 1 / (360 * w ^ 3) := by
    have h1 := (integrableOn_exp_neg_mul_Ioi' hw).const_mul (1 / 12 : ℝ)
    have h2 := (integrableOn_sq_mul_exp_neg_mul_Ioi hw).const_mul (1 / 720 : ℝ)
    refine ⟨Integrable.congr (h1.sub h2) (ae_of_all _ fun _ ↦ by dsimp; ring), ?_⟩
    have hcongr : ∫ t in Ioi (0 : ℝ), (1 / 12 - t ^ 2 / 720) * exp (-w * t) =
        ∫ t in Ioi (0 : ℝ), ((1 / 12 : ℝ) * exp (-w * t) -
          (1 / 720 : ℝ) * (t ^ 2 * exp (-w * t))) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    rw [hcongr, integral_sub h1 h2, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul,
      integral_exp_neg_mul_Ioi' hw, integral_sq_mul_exp_neg_mul_Ioi hw]
    ring
  have h1 := hlow_int 1 zero_lt_one
  have hx_int := hlow_int x hxpos
  have hint_lhs : IntegrableOn
      (fun t : ℝ ↦ (1 / 12 - t ^ 2 / 720) * (exp (-t) - exp (-x * t))) (Ioi 0) := by
    have hcongr : EqOn (fun t : ℝ ↦ (1 / 12 - t ^ 2 / 720) * (exp (-t) - exp (-x * t)))
        (fun t : ℝ ↦ (1 / 12 - t ^ 2 / 720) * exp (-1 * t) -
          (1 / 12 - t ^ 2 / 720) * exp (-x * t)) (Ioi 0) := by
      intro t _
      simp only [neg_mul, one_mul]
      ring
    exact (h1.1.sub hx_int.1).congr_fun hcongr.symm measurableSet_Ioi
  have hint_rhs : IntegrableOn
      (fun t : ℝ ↦ binetKernel t * (exp (-t) - exp (-x * t))) (Ioi 0) := by
    have hcongr : EqOn (fun t : ℝ ↦ binetKernel t * (exp (-t) - exp (-x * t)))
        (fun t : ℝ ↦ binetKernel t * exp (-1 * t) - binetKernel t * exp (-x * t)) (Ioi 0) := by
      intro t _
      simp only [neg_mul, one_mul]
      ring
    exact ((integrableOn_binetKernel_mul_exp zero_lt_one).sub
      (integrableOn_binetKernel_mul_exp hxpos)).congr_fun hcongr.symm measurableSet_Ioi
  have hmono : ∫ t in Ioi (0 : ℝ), (1 / 12 - t ^ 2 / 720) * (exp (-t) - exp (-x * t)) ≤
      ∫ t in Ioi (0 : ℝ), binetKernel t * (exp (-t) - exp (-x * t)) := by
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hexp : 0 ≤ exp (-t) - exp (-x * t) :=
      sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith))
    exact mul_le_mul_of_nonneg_right (binetKernel_gt_twelve_sub ht).le hexp
  have hlhs_eq : ∫ t in Ioi (0 : ℝ), (1 / 12 - t ^ 2 / 720) * (exp (-t) - exp (-x * t)) =
      (1 / 12 - 1 / 360) - (1 / (12 * x) - 1 / (360 * x ^ 3)) := by
    have hsplit : ∫ t in Ioi (0 : ℝ), (1 / 12 - t ^ 2 / 720) * (exp (-t) - exp (-x * t)) =
        (∫ t in Ioi (0 : ℝ), (1 / 12 - t ^ 2 / 720) * exp (-1 * t)) -
          ∫ t in Ioi (0 : ℝ), (1 / 12 - t ^ 2 / 720) * exp (-x * t) := by
      rw [← integral_sub h1.1 hx_int.1]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp only [neg_mul, one_mul]
      ring
    rw [hsplit, h1.2, hx_int.2]
    ring
  have hrhs_eq : ∫ t in Ioi (0 : ℝ), binetKernel t * (exp (-t) - exp (-x * t)) =
      binetMu 1 - binetMu x := by
    rw [binetMu_def 1, binetMu_def x,
      ← integral_sub (integrableOn_binetKernel_mul_exp zero_lt_one)
        (integrableOn_binetKernel_mul_exp hxpos)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [neg_mul, one_mul]
    ring
  linarith

private theorem binetMu_le_half_log_one_add_of_le_eight_fifths {x : ℝ}
    (hx1 : 1 ≤ x) (hx2 : x ≤ 8 / 5) :
    binetMu x ≤ log (1 + (exp 1 ^ 2 / (2 * Real.pi) - 1) / x) / 2 := by
  let c : ℝ := exp 1 ^ 2 / (2 * Real.pi) - 1
  have hc_lo : 176 / 1000 < c := exp_sq_div_two_pi_sub_one_bounds.1
  have hc_hi : c < 17605 / 100000 := exp_sq_div_two_pi_sub_one_bounds.2
  have hc_pos : 0 < c := by linarith
  have hmu1 : binetMu 1 = log (1 + c) / 2 := by
    have hG := log_Gamma_eq_binetMu zero_lt_one
    rw [Gamma_one, log_one] at hG
    have h1c : 1 + c = exp 1 ^ 2 / (2 * Real.pi) := by dsimp only [c]; ring
    rw [h1c, log_div (by positivity) (by positivity), log_pow, log_exp]
    linarith
  have hstep := binetMu_one_sub_le hx1
  let phi : ℝ → ℝ := fun u ↦
    log (1 + c / u) / 2 - log (1 + c) / 2 + (1 / 12 - 1 / 360) -
      (1 / (12 * u) - 1 / (360 * u ^ 3))
  have hphi_cont : ContinuousOn phi (Icc 1 (8 / 5)) := by
    have hu_ne : ∀ u ∈ Icc (1 : ℝ) (8 / 5), u ≠ 0 := fun u hu ↦ by linarith [hu.1]
    refine (((ContinuousOn.log (continuousOn_const.add (continuousOn_const.div
      continuousOn_id hu_ne))
      (fun u hu ↦ by
        have hu0 : 0 < u := by linarith [hu.1]
        change (1 : ℝ) + c / u ≠ 0; positivity)).div_const 2).sub
      continuousOn_const).add continuousOn_const |>.sub ?_
    refine (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      (fun u hu ↦ by
        have hu0 : 0 < u := by linarith [hu.1]
        change (12 : ℝ) * u ≠ 0; positivity)).sub ?_
    exact continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 3))
      (fun u hu ↦ by
        have hu0 : 0 < u := by linarith [hu.1]
        change (360 : ℝ) * u ^ 3 ≠ 0; positivity)
  have hphi_deriv : ∀ u ∈ interior (Icc (1 : ℝ) (8 / 5)),
      HasDerivWithinAt phi
        (-c / (2 * u * (u + c)) + 1 / (12 * u ^ 2) - 1 / (120 * u ^ 4))
        (interior (Icc (1 : ℝ) (8 / 5))) u := by
    intro u hu
    rw [interior_Icc] at hu
    have hu_pos : 0 < u := by linarith [hu.1]
    have huc_pos : 0 < u + c := by linarith
    have h1cu_ne : 1 + c / u ≠ 0 := by positivity
    have hdiv : HasDerivAt (fun s : ℝ ↦ 1 + c / s) (-c / u ^ 2) u := by
      have h := ((hasDerivAt_inv hu_pos.ne').const_mul c).const_add 1
      refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        simp [div_eq_mul_inv])).congr_deriv ?_
      ring
    have hlog : HasDerivAt (fun s : ℝ ↦ log (1 + c / s) / 2)
        ((-c / u ^ 2) / (1 + c / u) / 2) u :=
      (hdiv.log h1cu_ne).div_const 2
    have hinv1 : HasDerivAt (fun s : ℝ ↦ 1 / (12 * s)) (-1 / (12 * u ^ 2)) u := by
      have h := (hasDerivAt_inv hu_pos.ne').const_mul (1 / 12 : ℝ)
      refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        ring)).congr_deriv ?_
      ring
    have hinv3 : HasDerivAt (fun s : ℝ ↦ 1 / (360 * s ^ 3)) (-1 / (120 * u ^ 4)) u := by
      have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * u ^ 2) u := by
        simpa using hasDerivAt_pow 3 u
      have h := (hpow.inv (pow_ne_zero 3 hu_pos.ne')).const_mul (1 / 360 : ℝ)
      refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        simp; ring)).congr_deriv ?_
      field_simp [hu_pos.ne']
      ring
    have htot := ((hlog.sub (hasDerivAt_const u (log (1 + c) / 2))).add
      (hasDerivAt_const u (1 / 12 - 1 / 360))).sub (hinv1.sub hinv3)
    refine (htot.congr_deriv ?_).hasDerivWithinAt
    field_simp [hu_pos.ne', huc_pos.ne']; ring
  have hphi_nonneg : ∀ u ∈ interior (Icc (1 : ℝ) (8 / 5)),
      0 ≤ -c / (2 * u * (u + c)) + 1 / (12 * u ^ 2) - 1 / (120 * u ^ 4) := by
    intro u hu
    rw [interior_Icc] at hu
    have hu_pos : 0 < u := by linarith [hu.1]
    have huc_pos : 0 < u + c := by linarith
    have heq : -c / (2 * u * (u + c)) + 1 / (12 * u ^ 2) - 1 / (120 * u ^ 4) =
        ((10 - 60 * c) * u ^ 3 + 10 * c * u ^ 2 - u - c) / (120 * u ^ 4 * (u + c)) := by
      field_simp [hu_pos.ne', huc_pos.ne']
      ring
    rw [heq]
    refine div_nonneg ?_ (by positivity)
    let t : ℝ := u - 1
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith [hu.1]
    have ht1 : t ≤ 3 / 5 := by dsimp only [t]; linarith [hu.2]
    have hpoly : (10 - 60 * c) * u ^ 3 + 10 * c * u ^ 2 - u - c =
        (9 - 51 * c) + t * ((29 - 160 * c) + (30 - 170 * c) * t + (10 - 60 * c) * t ^ 2) := by
      dsimp only [t]
      ring
    rw [hpoly]
    have hconst : 0 ≤ 9 - 51 * c := by linarith
    have hquad : 0 ≤ (29 - 160 * c) + (30 - 170 * c) * t + (10 - 60 * c) * t ^ 2 := by
      have hc1 : 0 ≤ 29 - 160 * c := by linarith
      have hc2 : 0 ≤ 30 - 170 * c := by linarith
      have ht2 : t ^ 2 ≤ 9 / 25 := by nlinarith
      nlinarith
    exact add_nonneg hconst (mul_nonneg ht0 hquad)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (1 : ℝ) (8 / 5))
    hphi_cont hphi_deriv hphi_nonneg
  have hphi_ge := hmono ⟨le_rfl, by norm_num⟩ ⟨hx1, hx2⟩ hx1
  have hphi1 : phi 1 = 0 := by simp [phi]
  rw [hphi1] at hphi_ge
  dsimp only [phi] at hphi_ge
  linarith

/-- **Batir's upper square-root bound** for `Real.Gamma (x + 1)` on `1 ≤ x`:
`Γ(x + 1) ≤ √(2 * π * (x + exp 1 ^ 2 / (2 * π) - 1)) * (x / e) ^ x`. -/
theorem Gamma_le_batir_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.Gamma (x + 1) ≤
      Real.sqrt (2 * Real.pi * (x + Real.exp 1 ^ 2 / (2 * Real.pi) - 1)) *
        (x / Real.exp 1) ^ x := by
  have hxpos : 0 < x := by linarith
  let c : ℝ := exp 1 ^ 2 / (2 * Real.pi) - 1
  have hc_lo : 176 / 1000 < c := exp_sq_div_two_pi_sub_one_bounds.1
  have hc_hi : c < 17605 / 100000 := exp_sq_div_two_pi_sub_one_bounds.2
  have hc_pos : 0 < c := by linarith
  have hmu_le : binetMu x ≤ log (1 + c / x) / 2 := by
    rcases le_or_gt x (8 / 5) with hx2 | hx2
    · exact binetMu_le_half_log_one_add_of_le_eight_fifths hx hx2
    · have hmu_lt := binetMu_lt_inv_twelve_mul hxpos
      have hlog_lb := le_log_one_add_of_nonneg (show (0 : ℝ) ≤ c / x by positivity)
      have halg : 1 / (6 * x) ≤ 2 * (c / x) / (c / x + 2) := by
        have hrew : 2 * (c / x) / (c / x + 2) - 1 / (6 * x) =
            ((12 * c - 2) * x - c) / (6 * x * (c + 2 * x)) := by
          have hc2x : c + 2 * x ≠ 0 := by positivity
          field_simp [hxpos.ne', hc2x]
          ring
        rw [← sub_nonneg, hrew]
        refine div_nonneg ?_ (by positivity)
        have h12c : 14 / 125 < 12 * c - 2 := by linarith
        nlinarith
      have heq : 1 / (12 * x) = (1 / (6 * x)) / 2 := by ring
      linarith
  have hgam : log (Gamma (x + 1)) =
      (x + 1 / 2) * log x - x + log (2 * Real.pi) / 2 + binetMu x := by
    rw [Gamma_add_one hxpos.ne', log_mul hxpos.ne' (Gamma_pos_of_pos hxpos).ne',
      log_Gamma_eq_binetMu hxpos]
    ring
  have hineq : log (Gamma (x + 1)) ≤
      (x + 1 / 2) * log x - x + log (2 * Real.pi) / 2 + log (1 + c / x) / 2 := by
    rw [hgam]
    linarith
  have hexp := exp_le_exp.mpr hineq
  rw [exp_log (Gamma_pos_of_pos (by positivity)),
    exp_batir_sqrt_eq hxpos (by positivity)] at hexp
  simpa only [c, add_sub_assoc] using hexp

end Real

namespace Complex

/-! ### Principal Stirling main term and Boyd remainder -/

/-- The principal Stirling main term `((2 * π : ℂ) / z) ^ (1 / 2 : ℂ) * (z / exp 1) ^ z` for
Euler's complex Gamma function. -/
def stirlingMain (z : ℂ) : ℂ :=
  ((2 * Real.pi : ℂ) / z) ^ (1 / 2 : ℂ) * (z / (Real.exp 1 : ℂ)) ^ z

/-- Definitional unfolding of `Complex.stirlingMain`. -/
theorem stirlingMain_def (z : ℂ) :
    stirlingMain z = ((2 * Real.pi : ℂ) / z) ^ (1 / 2 : ℂ) * (z / (Real.exp 1 : ℂ)) ^ z := by
  rfl

private theorem ne_zero_of_re_pos' {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by
  intro h
  rw [h, zero_re] at hz
  exact lt_irrefl 0 hz

private theorem arg_ne_pi_of_re_pos {z : ℂ} (hz : 0 < z.re) : z.arg ≠ Real.pi := by
  have h := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  linarith [abs_lt.mp h, Real.pi_pos]

private theorem arg_eq_arctan_div {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have hlt := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  rw [← Complex.tan_arg, Real.arctan_tan hlt.1 hlt.2]

/-- Exponential representation of `Complex.stirlingMain` on the open right half-plane `0 < z.re`:
`stirlingMain z = exp ((z - 1 / 2) * log z - z + (Real.log (2 * π) / 2 : ℝ))`. -/
theorem stirlingMain_eq_exp {z : ℂ} (hz : 0 < z.re) :
    stirlingMain z =
      Complex.exp ((z - 1 / 2) * Complex.log z - z + (Real.log (2 * Real.pi) / 2 : ℝ)) := by
  have hz0 : z ≠ 0 := ne_zero_of_re_pos' hz
  have hz_arg : z.arg ≠ Real.pi := arg_ne_pi_of_re_pos hz
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hdiv1_ne : (2 * Real.pi : ℂ) / z ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hz0
  have hdiv2_ne : z / (Real.exp 1 : ℂ) ≠ 0 :=
    div_ne_zero hz0 (Complex.ofReal_ne_zero.mpr he_pos.ne')
  have hlog1 : Complex.log ((2 * Real.pi : ℂ) / z) =
      (Real.log (2 * Real.pi) : ℂ) - Complex.log z := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      div_eq_mul_inv, Complex.log_ofReal_mul h2pi_pos (inv_ne_zero hz0),
      Complex.log_inv z hz_arg]
    ring
  have hlog2 : Complex.log (z / (Real.exp 1 : ℂ)) = Complex.log z - 1 := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv,
      Complex.log_mul_ofReal _ (inv_pos.mpr he_pos) z hz0, Real.log_inv, Real.log_exp]
    push_cast; ring
  rw [stirlingMain_def, Complex.cpow_def_of_ne_zero hdiv1_ne,
    Complex.cpow_def_of_ne_zero hdiv2_ne, ← Complex.exp_add, hlog1, hlog2]
  congr 1
  push_cast
  ring

/-- Modulus of `Complex.stirlingMain (x + y * I)` for `0 < x`. -/
theorem norm_stirlingMain {x y : ℝ} (hx : 0 < x) :
    ‖stirlingMain ((x : ℂ) + (y : ℂ) * Complex.I)‖ =
      Real.sqrt (2 * Real.pi / Real.sqrt (x ^ 2 + y ^ 2)) *
        (Real.sqrt (x ^ 2 + y ^ 2) / Real.exp 1) ^ x * Real.exp (-y * Real.arctan (y / x)) := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hz : 0 < z.re := by simp [z, hx]
  have hz_re : z.re = x := by simp [z]
  have hz_im : z.im = y := by simp [z]
  have hnorm : ‖z‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply, hz_re, hz_im]
    ring_nf
  have hr_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have harg : z.arg = Real.arctan (y / x) := by
    rw [arg_eq_arctan_div hz, hz_re, hz_im]
  rw [stirlingMain_eq_exp hz, Complex.norm_exp]
  have hre : ((z - 1 / 2) * Complex.log z - z + (Real.log (2 * Real.pi) / 2 : ℝ)).re =
      Real.log (2 * Real.pi / Real.sqrt (x ^ 2 + y ^ 2)) / 2 +
        x * Real.log (Real.sqrt (x ^ 2 + y ^ 2) / Real.exp 1) +
        (-y * Real.arctan (y / x)) := by
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.div_ofNat_re, Complex.one_re, Complex.sub_im, Complex.div_ofNat_im,
      Complex.one_im, Complex.log_re, Complex.log_im, hz_re, hz_im, hnorm, harg]
    rw [Real.log_div (by positivity) hr_pos.ne', Real.log_div hr_pos.ne' (Real.exp_pos 1).ne',
      Real.log_exp]
    ring
  rw [hre, Real.exp_add, Real.exp_add]
  have h1 : Real.exp (Real.log (2 * Real.pi / Real.sqrt (x ^ 2 + y ^ 2)) / 2) =
      Real.sqrt (2 * Real.pi / Real.sqrt (x ^ 2 + y ^ 2)) := by
    have hpos : 0 < 2 * Real.pi / Real.sqrt (x ^ 2 + y ^ 2) := by positivity
    conv_rhs => rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]
    rw [div_eq_mul_inv, one_div]
  have h2 : Real.exp (x * Real.log (Real.sqrt (x ^ 2 + y ^ 2) / Real.exp 1)) =
      (Real.sqrt (x ^ 2 + y ^ 2) / Real.exp 1) ^ x := by
    rw [Real.rpow_def_of_pos (div_pos hr_pos (Real.exp_pos 1))]
    congr 1; ring
  rw [h1, h2]

/-- Modulus of `Complex.stirlingMain (x - y * I)` for `0 < x`. -/
theorem norm_stirlingMain_sub_mul_I {x y : ℝ} (hx : 0 < x) :
    ‖stirlingMain ((x : ℂ) - (y : ℂ) * Complex.I)‖ =
      Real.sqrt (2 * Real.pi / Real.sqrt (x ^ 2 + y ^ 2)) *
        (Real.sqrt (x ^ 2 + y ^ 2) / Real.exp 1) ^ x * Real.exp (-y * Real.arctan (y / x)) := by
  have heq : (x : ℂ) - (y : ℂ) * Complex.I = (x : ℂ) + ((-y : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, norm_stirlingMain hx]
  simp [neg_div, Real.arctan_neg]

/-- Boyd's multiplicative remainder for Euler's complex Gamma function:
`boydGammaRem z = Complex.Gamma z / stirlingMain z - 1`. -/
def boydGammaRem (z : ℂ) : ℂ :=
  Complex.Gamma z / stirlingMain z - 1

/-- Definitional unfolding of `Complex.boydGammaRem`. -/
theorem boydGammaRem_def (z : ℂ) :
    boydGammaRem z = Complex.Gamma z / stirlingMain z - 1 := by
  rfl

/-- Exact factorization `‖Complex.Gamma z‖ = ‖stirlingMain z‖ * ‖1 + boydGammaRem z‖` on the
open right half-plane `0 < z.re`. -/
theorem norm_Gamma_eq_stirling_mul_one_add_boydRem {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ = ‖stirlingMain z‖ * ‖1 + boydGammaRem z‖ := by
  have hst_ne : stirlingMain z ≠ 0 := by
    rw [stirlingMain_eq_exp hz]
    exact Complex.exp_ne_zero _
  have hid : Complex.Gamma z = stirlingMain z * (1 + boydGammaRem z) := by
    rw [boydGammaRem_def]
    field_simp [hst_ne]; ring
  conv_lhs => rw [hid, norm_mul]

/-! ### Uniform bound on Boyd's remainder for `0 < z.re` -/

private theorem norm_exp_sub_one_le' (w : ℂ) : ‖Complex.exp w - 1‖ ≤ Real.exp ‖w‖ - 1 := by
  simpa using Complex.norm_exp_sub_sum_le_exp_norm_sub_sum w 1

private theorem one_add_boydGammaRem_eq_exp {z : ℂ} (hz : 0 < z.re) :
    1 + boydGammaRem z = Complex.exp ((12 * z)⁻¹ + stirlingRemainder₂ z) := by
  have hz_slit : z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hz)
  have hG : Complex.Gamma z = Complex.exp (TauCeti.logGamma z) :=
    (TauCeti.exp_logGamma hz_slit).symm
  rw [boydGammaRem_def]
  have h1 : 1 + (Complex.Gamma z / stirlingMain z - 1) = Complex.Gamma z / stirlingMain z := by
    ring
  rw [h1, hG, stirlingMain_eq_exp hz, ← Complex.exp_sub]
  congr 1
  rw [stirlingRemainder₂_def]
  ring

private theorem antitoneOn_mul_exp_cube_sub_one {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) :
    AntitoneOn (fun r : ℝ ↦ r * (Real.exp (a / r + b / r ^ 3) - 1)) (Ioi 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi (0 : ℝ))
    (f' := fun r ↦ (Real.exp (a / r + b / r ^ 3) - 1) +
      r * (Real.exp (a / r + b / r ^ 3) * (-a / r ^ 2 - 3 * b / r ^ 4))) ?_ ?_ ?_
  · refine ContinuousOn.mul continuousOn_id ((ContinuousOn.comp Real.continuous_exp.continuousOn
      ((continuousOn_const.div continuousOn_id (fun r (hr : 0 < r) ↦ hr.ne')).add
      (continuousOn_const.div (continuousOn_id.pow 3) (fun r (hr : 0 < r) ↦ pow_ne_zero 3 hr.ne')))
      (fun _ _ ↦ Set.mem_univ _)).sub continuousOn_const)
  · intro r hr
    rw [interior_Ioi] at hr
    have hr0 : r ≠ 0 := hr.ne'
    have h1 : HasDerivAt (fun s : ℝ ↦ a / s) (-a / r ^ 2) r := by
      simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hr0).const_mul a
    have h2 : HasDerivAt (fun s : ℝ ↦ b / s ^ 3) (-3 * b / r ^ 4) r := by
      have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * r ^ 2) r := by
        simpa using hasDerivAt_pow 3 r
      have hinv := (hpow.inv (pow_ne_zero 3 hr0)).const_mul b
      refine (hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        simp; ring)).congr_deriv ?_
      field_simp [hr0]
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (a / s + b / s ^ 3) - 1)
        (Real.exp (a / r + b / r ^ 3) * (-a / r ^ 2 - 3 * b / r ^ 4)) r :=
      (((h1.add h2).exp).sub_const 1).congr_deriv (by dsimp only [Pi.add_apply]; ring)
    have hmul := (hasDerivAt_id r).mul hexp
    refine (hmul.congr_deriv ?_).hasDerivWithinAt
    simp only [id]; ring
  · intro r hr
    rw [interior_Ioi] at hr
    have hr_pos : 0 < r := hr
    have hr0 : r ≠ 0 := hr_pos.ne'
    let u : ℝ := a / r + b / r ^ 3
    have hu1 : 1 - (a / r + 3 * b / r ^ 3) ≤ 1 - u := by
      have hbr : 0 ≤ b / r ^ 3 := by positivity
      have h3 : 3 * b / r ^ 3 = 3 * (b / r ^ 3) := by ring
      dsimp only [u]; linarith
    have hu2 : (1 - u) * Real.exp u ≤ 1 := by
      calc
        (1 - u) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
          mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg u) (Real.exp_pos u).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hle : (1 - (a / r + 3 * b / r ^ 3)) * Real.exp u - 1 ≤ 0 := by
      have : 0 ≤ Real.exp u := (Real.exp_pos u).le
      nlinarith
    have hrhs : (Real.exp (a / r + b / r ^ 3) - 1) +
        r * (Real.exp (a / r + b / r ^ 3) * (-a / r ^ 2 - 3 * b / r ^ 4)) =
        (1 - (a / r + 3 * b / r ^ 3)) * Real.exp u - 1 := by
      dsimp only [u]
      field_simp [hr0]; ring
    linarith [hle, hrhs]

private theorem boyd_bound_large {z : ℂ} (hz : 0 < z.re) (hr : 13 / 25 ≤ ‖z‖) :
    ‖boydGammaRem z‖ ≤ 3 / (2 * Real.pi ^ 2 * ‖z‖) := by
  have hz_pos : 0 < ‖z‖ := by linarith
  have hw_eq : boydGammaRem z = Complex.exp ((12 * z)⁻¹ + stirlingRemainder₂ z) - 1 := by
    have h := one_add_boydGammaRem_eq_exp hz
    linear_combination h
  have hw_norm : ‖(12 * z)⁻¹ + stirlingRemainder₂ z‖ ≤
      1 / (12 * ‖z‖) + Real.pi / (256 * ‖z‖ ^ 3) := by
    calc
      ‖(12 * z)⁻¹ + stirlingRemainder₂ z‖
          ≤ ‖(12 * z)⁻¹‖ + ‖stirlingRemainder₂ z‖ := norm_add_le _ _
      _ ≤ 1 / (12 * ‖z‖) + Real.pi / (256 * ‖z‖ ^ 3) := by
          gcongr
          · rw [norm_inv, norm_mul, Complex.norm_ofNat, one_div]
          · exact norm_stirlingRemainder₂_le hz
  have hexp_le : ‖boydGammaRem z‖ ≤
      Real.exp ((1 / 12) / ‖z‖ + (Real.pi / 256) / ‖z‖ ^ 3) - 1 := by
    rw [hw_eq]
    refine (norm_exp_sub_one_le' _).trans (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)
    convert hw_norm using 1; ring
  have hmono := antitoneOn_mul_exp_cube_sub_one (a := 1 / 12) (b := Real.pi / 256)
    (by norm_num) (by positivity)
  have hle_at := hmono (by norm_num : (13 / 25 : ℝ) ∈ Ioi 0) hz_pos hr
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have h13 : (13 / 25 : ℝ) *
      (Real.exp ((1 / 12 : ℝ) / (13 / 25) + (Real.pi / 256) / (13 / 25) ^ 3) - 1) ≤
      3 / (2 * Real.pi ^ 2) := by
    have hu : (1 / 12 : ℝ) / (13 / 25) + (Real.pi / 256) / (13 / 25) ^ 3 ≤ 248 / 1000 := by
      have h1 : (1 / 12 : ℝ) / (13 / 25) = 25 / 156 := by norm_num
      have h2 : (Real.pi / 256) / (13 / 25) ^ 3 = 15625 / 562432 * Real.pi := by ring
      rw [h1, h2]; linarith
    have hexp_bd := Real.exp_bound' (x := (248 / 1000 : ℝ)) (by norm_num) (by norm_num)
      (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.cast_ofNat, Nat.reduceAdd,
      Nat.factorial_succ, Nat.reduceMul] at hexp_bd
    have hexp_num := (Real.exp_le_exp.mpr hu).trans hexp_bd
    have hnum_lt : (13 / 25 : ℝ) *
        (Real.exp ((1 / 12 : ℝ) / (13 / 25) + (Real.pi / 256) / (13 / 25) ^ 3) - 1) ≤
        3 / (2 * (3.1416 : ℝ) ^ 2) := by
      norm_num at hexp_num ⊢
      linarith
    have hdiv_lt : 3 / (2 * (3.1416 : ℝ) ^ 2) ≤ 3 / (2 * Real.pi ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [Real.pi_pos])
    linarith
  have hprod : ‖z‖ * ‖boydGammaRem z‖ ≤ 3 / (2 * Real.pi ^ 2) :=
    (mul_le_mul_of_nonneg_left hexp_le hz_pos.le).trans (hle_at.trans h13)
  rw [le_div_iff₀ (by positivity)]
  calc
    ‖boydGammaRem z‖ * (2 * Real.pi ^ 2 * ‖z‖)
        = (‖z‖ * ‖boydGammaRem z‖) * (2 * Real.pi ^ 2) := by ring
    _ ≤ (3 / (2 * Real.pi ^ 2)) * (2 * Real.pi ^ 2) := by gcongr
    _ = 3 := by field_simp [Real.pi_ne_zero]

private theorem sq_norm_add_sq_le_sq_norm_add_ofReal {s : ℂ} (hs : 0 < s.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖s‖ ^ 2 + t ^ 2 ≤ ‖s + (t : ℂ)‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero]
  nlinarith

private theorem add_ofReal_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) {t : ℝ} (ht : 0 ≤ t) :
    s + (t : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp only [add_re, ofReal_re, zero_re] at this
  linarith

private theorem log_shift_sub_one_eq_integral {z : ℂ} (hz : 0 < z.re) :
    (z + 1 / 2) * (Complex.log (z + 1) - Complex.log z) - 1 =
      (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..1, ((t * (1 - t) : ℝ) : ℂ) / (z + (t : ℂ)) ^ 2 := by
  let F : ℝ → ℂ := fun t ↦
    (z + 1 / 2) * Complex.log (z + (t : ℂ)) - (t : ℂ) -
      ((t * (1 - t) / 2 : ℝ) : ℂ) / (z + (t : ℂ))
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F ((1 / 2 : ℂ) * (((t * (1 - t) : ℝ) : ℂ) / (z + (t : ℂ)) ^ 2)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hst_re : 0 < (z + (t : ℂ)).re := by simp only [add_re, ofReal_re]; linarith [ht.1]
    have hst_slit : z + (t : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hst_re)
    have hst_ne : z + (t : ℂ) ≠ 0 := add_ofReal_ne_zero_of_re_pos hz ht.1
    have h_ofR : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := (hasDerivAt_id (t : ℂ)).comp_ofReal
    have h_addC : HasDerivAt (fun w : ℂ ↦ z + w) 1 (t : ℂ) := (hasDerivAt_id (t : ℂ)).const_add z
    have h_log : HasDerivAt (fun u : ℝ ↦ Complex.log (z + (u : ℂ))) ((z + (t : ℂ))⁻¹) t := by
      simpa using ((Complex.hasDerivAt_log hst_slit).comp (t : ℂ) h_addC).comp_ofReal
    have h_num : HasDerivAt (fun u : ℝ ↦ ((u * (1 - u) / 2 : ℝ) : ℂ))
        ((1 / 2 - t : ℝ) : ℂ) t := by
      have hp : HasDerivAt (fun u : ℝ ↦ u * (1 - u) / 2) (1 / 2 - t) t := by
        have h :=
          ((hasDerivAt_id t).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))).div_const 2
        refine h.congr_deriv ?_
        dsimp only [Pi.sub_apply, id_eq]
        ring
      exact hp.ofReal_comp
    have h_quo := h_num.div (h_addC.comp_ofReal) hst_ne
    refine (((h_log.const_mul (z + 1 / 2)).sub h_ofR).sub h_quo).congr_deriv ?_
    push_cast
    field_simp [hst_ne]; ring
  have hcont : ContinuousOn
      (fun t : ℝ ↦ (1 / 2 : ℂ) * (((t * (1 - t) : ℝ) : ℂ) / (z + (t : ℂ)) ^ 2)) (Icc 0 1) := by
    refine continuousOn_const.mul ((continuous_ofReal.comp (by fun_prop)).continuousOn.div
      ((continuousOn_const.add continuous_ofReal.continuousOn).pow 2) ?_)
    intro t ht
    exact pow_ne_zero 2 (add_ofReal_ne_zero_of_re_pos hz ht.1)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_const_mul] at hint
  rw [hint]
  simp [F]; ring

private theorem norm_log_shift_sub_one_le {z : ℂ} (hz : 0 < z.re) :
    ‖(z + 1 / 2) * (Complex.log (z + 1) - Complex.log z) - 1‖ ≤
      Real.log (1 + 1 / ‖z‖ ^ 2) / 4 - 1 / 2 + ‖z‖ * Real.arctan (1 / ‖z‖) / 2 := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr (ne_zero_of_re_pos' hz)
  rw [log_shift_sub_one_eq_integral hz, norm_mul, norm_div, norm_one, Complex.norm_ofNat]
  have hint_norm : ‖∫ t in (0 : ℝ)..1, ((t * (1 - t) : ℝ) : ℂ) / (z + (t : ℂ)) ^ 2‖ ≤
      ∫ t in (0 : ℝ)..1, (t * (1 - t)) / (‖z‖ ^ 2 + t ^ 2) := by
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
      (intervalIntegral.integral_mono_on zero_le_one ?_ ?_ ?_)
    · refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
      refine ContinuousOn.norm ((continuous_ofReal.comp (by fun_prop)).continuousOn.div
        ((continuousOn_const.add continuous_ofReal.continuousOn).pow 2) ?_)
      intro t ht
      exact pow_ne_zero 2 (add_ofReal_ne_zero_of_re_pos hz ht.1)
    · refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
      exact (by fun_prop : Continuous (fun t : ℝ ↦ t * (1 - t))).continuousOn.div
        (by fun_prop) fun t _ ↦ by positivity
    · intro t ht
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))]
      exact div_le_div_of_nonneg_left (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (by positivity)
        (sq_norm_add_sq_le_sq_norm_add_ofReal hz ht.1)
  have hint_val : ∫ t in (0 : ℝ)..1, (t * (1 - t)) / (‖z‖ ^ 2 + t ^ 2) =
      Real.log (1 + 1 / ‖z‖ ^ 2) / 2 - 1 + ‖z‖ * Real.arctan (1 / ‖z‖) := by
    let J : ℝ → ℝ := fun t ↦ Real.log (‖z‖ ^ 2 + t ^ 2) / 2 - t + ‖z‖ * Real.arctan (t / ‖z‖)
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt J ((t * (1 - t)) / (‖z‖ ^ 2 + t ^ 2)) t := by
      intro t _
      have hden : ‖z‖ ^ 2 + t ^ 2 ≠ 0 := by positivity
      have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (‖z‖ ^ 2 + u ^ 2) / 2)
          (t / (‖z‖ ^ 2 + t ^ 2)) t := by
        have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        refine (((hsq.const_add (‖z‖ ^ 2)).log hden).div_const 2).congr_deriv ?_
        ring
      have hat : HasDerivAt (fun u : ℝ ↦ ‖z‖ * Real.arctan (u / ‖z‖))
          (‖z‖ ^ 2 / (‖z‖ ^ 2 + t ^ 2)) t := by
        refine ((((hasDerivAt_id t).div_const ‖z‖).arctan).const_mul ‖z‖).congr_deriv ?_
        simp only [id]
        field_simp [hz0.ne', hden]
      refine ((hlog.sub (hasDerivAt_id t)).add hat).congr_deriv ?_
      field_simp [hden]; ring
    have hcont : ContinuousOn (fun t : ℝ ↦ (t * (1 - t)) / (‖z‖ ^ 2 + t ^ 2)) (Icc 0 1) :=
      (by fun_prop : Continuous (fun t : ℝ ↦ t * (1 - t))).continuousOn.div
        (by fun_prop) fun t _ ↦ by positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable_of_Icc zero_le_one)]
    simp only [J, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sub_zero,
      zero_div, Real.arctan_zero, mul_zero, one_pow]
    have hlog_div : Real.log (‖z‖ ^ 2 + 1) / 2 - Real.log (‖z‖ ^ 2) / 2 =
        Real.log (1 + 1 / ‖z‖ ^ 2) / 2 := by
      rw [← sub_div, ← Real.log_div (by positivity) (by positivity)]
      congr 2
      field_simp [hz0.ne']
    linarith [hlog_div]
  have h12 :=
    mul_le_mul_of_nonneg_left (hint_norm.trans_eq hint_val) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  linarith

private def shiftRemG (r : ℝ) : ℝ :=
  -1 / 2 + r * Real.arctan (1 / r) / 2 + 1 / (12 * Real.sqrt (1 + r ^ 2)) +
    Real.pi / (256 * (1 + r ^ 2) * Real.sqrt (1 + r ^ 2))

private theorem one_add_boydGammaRem_shift_le {z : ℂ} (hz : 0 < z.re) :
    ‖boydGammaRem z‖ ≤
      Real.sqrt ‖z‖⁻¹ * (1 + ‖z‖ ^ 2) ^ (1 / 4 : ℝ) * Real.exp (shiftRemG ‖z‖) - 1 := by
  have hz0 : z ≠ 0 := ne_zero_of_re_pos' hz
  have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hz1_re : 0 < (z + 1).re := by simp only [add_re, one_re]; linarith
  have hz1_slit : z + 1 ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hz1_re)
  have hw_eq : 1 + boydGammaRem z =
      Complex.exp (((z + 1 / 2) * (Complex.log (z + 1) - Complex.log z) - 1) +
        (12 * (z + 1))⁻¹ + stirlingRemainder₂ (z + 1)) := by
    have hG : Complex.Gamma z = Complex.Gamma (z + 1) / z := by
      rw [Complex.Gamma_add_one z hz0]; field_simp [hz0]
    have hlogG : Complex.Gamma (z + 1) = Complex.exp (TauCeti.logGamma (z + 1)) :=
      (TauCeti.exp_logGamma hz1_slit).symm
    have h1 : 1 + boydGammaRem z = Complex.Gamma z / stirlingMain z := by
      rw [boydGammaRem_def]; ring
    have hz_exp : Complex.Gamma (z + 1) / z =
        Complex.exp (TauCeti.logGamma (z + 1) - Complex.log z) := by
      rw [hlogG, Complex.exp_sub, Complex.exp_log hz0]
    rw [h1, hG, hz_exp, stirlingMain_eq_exp hz, ← Complex.exp_sub]
    congr 1; rw [stirlingRemainder₂_def (z + 1)]; ring
  have hr1_lb : Real.sqrt (1 + ‖z‖ ^ 2) ≤ ‖z + 1‖ := by
    refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [add_re, one_re, add_im, one_im, add_zero]; nlinarith
  have hr1_pos : 0 < Real.sqrt (1 + ‖z‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hw_norm : ‖((z + 1 / 2) * (Complex.log (z + 1) - Complex.log z) - 1) +
        (12 * (z + 1))⁻¹ + stirlingRemainder₂ (z + 1)‖ ≤
      Real.log (1 + 1 / ‖z‖ ^ 2) / 4 + shiftRemG ‖z‖ := by
    have htri := (norm_add_le
      (((z + 1 / 2) * (Complex.log (z + 1) - Complex.log z) - 1) + (12 * (z + 1))⁻¹)
      (stirlingRemainder₂ (z + 1))).trans (add_le_add (norm_add_le _ _) le_rfl)
    have h1 := norm_log_shift_sub_one_le hz
    have h2 : ‖(12 * (z + 1))⁻¹‖ ≤ 1 / (12 * Real.sqrt (1 + ‖z‖ ^ 2)) := by
      rw [norm_inv, norm_mul, Complex.norm_ofNat, one_div]
      exact inv_anti₀ (by positivity) (by nlinarith)
    have h3 : ‖stirlingRemainder₂ (z + 1)‖ ≤
        Real.pi / (256 * (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖z‖ ^ 2)) := by
      refine (norm_stirlingRemainder₂_le hz1_re).trans ?_
      have hcube : (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖z‖ ^ 2) ≤ ‖z + 1‖ ^ 3 := by
        have hsq : Real.sqrt (1 + ‖z‖ ^ 2) ^ 2 = 1 + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
        have h3eq : (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖z‖ ^ 2) = Real.sqrt (1 + ‖z‖ ^ 2) ^ 3 := by
          conv_rhs => rw [pow_succ, hsq]
        rw [h3eq]
        exact pow_le_pow_left₀ hr1_pos.le hr1_lb 3
      exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
    dsimp only [shiftRemG]; linarith
  have hbd : ‖boydGammaRem z‖ ≤ Real.exp (Real.log (1 + 1 / ‖z‖ ^ 2) / 4 + shiftRemG ‖z‖) - 1 := by
    have hsub : boydGammaRem z = Complex.exp (((z + 1 / 2) * (Complex.log (z + 1) -
        Complex.log z) - 1) + (12 * (z + 1))⁻¹ + stirlingRemainder₂ (z + 1)) - 1 := by
      linear_combination hw_eq
    rw [hsub]
    exact (norm_exp_sub_one_le' _).trans (sub_le_sub_right (Real.exp_le_exp.mpr hw_norm) 1)
  have hexp_split : Real.exp (Real.log (1 + 1 / ‖z‖ ^ 2) / 4 + shiftRemG ‖z‖) =
      Real.sqrt ‖z‖⁻¹ * (1 + ‖z‖ ^ 2) ^ (1 / 4 : ℝ) * Real.exp (shiftRemG ‖z‖) := by
    rw [Real.exp_add]; congr 1
    have hlog_eq : Real.log (1 + 1 / ‖z‖ ^ 2) / 4 =
        ((1 / 4 : ℝ) * Real.log (1 + ‖z‖ ^ 2)) + ((1 / 2 : ℝ) * Real.log ‖z‖⁻¹) := by
      have h1 : 1 + 1 / ‖z‖ ^ 2 = (1 + ‖z‖ ^ 2) / ‖z‖ ^ 2 := by field_simp [hr_pos.ne']; ring
      rw [h1, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_inv]
      push_cast; ring
    rw [hlog_eq, Real.exp_add, Real.rpow_def_of_pos (by positivity), mul_comm (Real.sqrt ‖z‖⁻¹),
      Real.sqrt_eq_rpow, Real.rpow_def_of_pos (inv_pos.mpr hr_pos)]
    congr 1 <;> ring_nf
  linarith [hbd, hexp_split]

private theorem arctan_lower_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 ≤ Real.arctan x := by
  let f : ℝ → ℝ := fun t ↦ Real.arctan t - (t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7)
  have hf_cont : ContinuousOn f (Icc 0 1) := by dsimp only [f]; fun_prop
  have hf_deriv : ∀ t ∈ interior (Icc (0 : ℝ) 1),
      HasDerivWithinAt f (t ^ 8 / (1 + t ^ 2)) (interior (Icc (0 : ℝ) 1)) t := by
    intro t _
    have h1 := Real.hasDerivAt_arctan t
    have h2 : HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 3 + s ^ 5 / 5 - s ^ 7 / 7)
        (1 - t ^ 2 + t ^ 4 - t ^ 6) t := by
      exact ((((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 3).div_const 3)).add
        (((hasDerivAt_id t).pow 5).div_const 5)).sub
        (((hasDerivAt_id t).pow 7).div_const 7)).congr_deriv (by simp only [id]; ring)
    refine ((h1.sub h2).congr_deriv ?_).hasDerivWithinAt
    have hpos : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp [hpos]; ring
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1) hf_cont hf_deriv
    fun t _ ↦ by positivity
  have hle := hmono ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩ hx0
  simp only [f, Real.arctan_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_zero, add_zero] at hle
  linarith

private theorem monotoneOn_mul_arctan_inv :
    MonotoneOn (fun r : ℝ ↦ r * Real.arctan (1 / r)) (Ioi 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi (0 : ℝ))
    (f' := fun r ↦ Real.arctan (1 / r) - r / (1 + r ^ 2)) ?_ ?_ ?_
  · exact continuousOn_id.mul (Real.continuous_arctan.continuousOn.comp
      (continuousOn_const.div continuousOn_id (fun r hr ↦ hr.ne')) (fun _ _ ↦ Set.mem_univ _))
  · intro r hr
    rw [interior_Ioi] at hr
    have hat : HasDerivAt (fun s : ℝ ↦ Real.arctan (1 / s)) (-(1 + r ^ 2)⁻¹) r := by
      have hdiv : HasDerivAt (fun s : ℝ ↦ 1 / s) (-1 / r ^ 2) r := by
        simpa [div_eq_mul_inv, neg_div] using hasDerivAt_inv hr.ne'
      refine (hdiv.arctan).congr_deriv ?_
      have hr2 : 1 + (1 / r) ^ 2 ≠ 0 := by positivity
      have h1r2 : 1 + r ^ 2 ≠ 0 := by positivity
      field_simp [hr.ne', hr2, h1r2]; ring
    refine (((hasDerivAt_id r).mul hat).congr_deriv ?_).hasDerivWithinAt
    simp only [id]
    ring
  · intro r hr
    rw [interior_Ioi] at hr
    have h1u : ∀ u : ℝ, 0 < u → u / (1 + u ^ 2) < Real.arctan u := by
      intro u hu
      let k : ℝ → ℝ := fun s ↦ Real.arctan s - s / (1 + s ^ 2)
      have hk_cont : ContinuousOn k (Ici 0) :=
        Real.continuous_arctan.continuousOn.sub
          (continuousOn_id.div (by fun_prop) fun s _ ↦ by positivity)
      have hk_deriv : ∀ s ∈ interior (Ici (0 : ℝ)),
          HasDerivWithinAt k (2 * s ^ 2 / (1 + s ^ 2) ^ 2) (interior (Ici (0 : ℝ))) s := by
        intro s _
        have h1 := Real.hasDerivAt_arctan s
        have hden : HasDerivAt (fun v : ℝ ↦ 1 + v ^ 2) (2 * s) s := by
          simpa using ((hasDerivAt_id s).pow 2).const_add 1
        refine ((h1.sub ((hasDerivAt_id s).div hden (by positivity))).congr_deriv
          ?_).hasDerivWithinAt
        have hpos : 1 + s ^ 2 ≠ 0 := by positivity
        simp only [id]
        field_simp [hpos]
        ring
      have hk_lt := (strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (0 : ℝ)) hk_cont hk_deriv
        fun s hs ↦ by rw [interior_Ici] at hs; have hs0 : 0 < s := hs; positivity)
        (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu.le) hu
      simp only [k, Real.arctan_zero, zero_div, sub_self] at hk_lt
      linarith
    have hinv := h1u (1 / r) (one_div_pos.mpr hr)
    have hr_lt : r / (1 + r ^ 2) < Real.arctan (1 / r) := by
      have heq : (1 / r) / (1 + (1 / r) ^ 2) = r / (1 + r ^ 2) := by field_simp [hr.ne']; ring
      linarith [hinv]
    have : r * -(1 + r ^ 2)⁻¹ = -(r / (1 + r ^ 2)) := by ring
    linarith

private theorem exp_neg_le_inv_cubic {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ (1 + y + y ^ 2 / 2 + y ^ 3 / 6)⁻¹ := by
  have hs := Real.sum_le_exp_of_nonneg hy 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.cast_ofNat, Nat.reduceAdd,
    Nat.factorial_succ, Nat.reduceMul] at hs
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity) (by linarith)

private theorem rpow_quarter_le_linear {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ (1 / 4 : ℝ) ≤ 1 + t / 4 := by
  have h4 : ((1 + t) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ (1 + t / 4) ^ (4 : ℕ) := by
    have h1 : ((1 + t) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 1 + t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    rw [h1]
    nlinarith [sq_nonneg t]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by linarith) h4

private theorem rpow_quarter_le_deg6 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 28 / 100) :
    (1 + t) ^ (1 / 4 : ℝ) ≤ 1 + t / 4 - 3 / 32 * t ^ 2 + 7 / 128 * t ^ 3 := by
  have hnonneg : 0 ≤ 1 + t / 4 - 3 / 32 * t ^ 2 + 7 / 128 * t ^ 3 := by nlinarith
  have h4 : ((1 + t) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤
      (1 + t / 4 - 3 / 32 * t ^ 2 + 7 / 128 * t ^ 3) ^ (4 : ℕ) := by
    have h1 : ((1 + t) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 1 + t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    rw [h1, ← sub_nonneg]
    have hfac : (1 + t / 4 - 3 / 32 * t ^ 2 + 7 / 128 * t ^ 3) ^ 4 - (1 + t) =
        t ^ 4 * ((77 / 512 - 77 / 8192 * t ^ 2 - 385 / 1048576 * t ^ 5 -
          759 / 1048576 * t ^ 4 - 1029 / 16777216 * t ^ 7) +
          (165 / 16384 * t ^ 3 + 2695 / 8388608 * t ^ 6 + 2401 / 268435456 * t ^ 8)) := by
      ring
    have hpos1 : 0 ≤ 77 / 512 - 77 / 8192 * t ^ 2 - 385 / 1048576 * t ^ 5 -
        759 / 1048576 * t ^ 4 - 1029 / 16777216 * t ^ 7 := by
      have ht2 : t ^ 2 ≤ 1 / 10 := by nlinarith
      have ht4 : t ^ 4 ≤ 1 / 100 := by nlinarith
      have ht5 : t ^ 5 ≤ 1 / 100 := by nlinarith
      have ht7 : t ^ 7 ≤ 1 / 100 := by nlinarith
      linarith
    have hpos2 : 0 ≤ 165 / 16384 * t ^ 3 + 2695 / 8388608 * t ^ 6 +
        2401 / 268435456 * t ^ 8 := by positivity
    rw [hfac]
    exact mul_nonneg (pow_nonneg ht0 4) (add_nonneg hpos1 hpos2)
  exact le_of_pow_le_pow_left₀ (by norm_num) hnonneg h4

private theorem inv_sqrt_one_add_le {t : ℝ} (ht : 0 ≤ t) :
    (Real.sqrt (1 + t))⁻¹ ≤ 1 - t / 2 + 3 / 8 * t ^ 2 := by
  have h1 : 0 ≤ 1 - t / 2 + 3 / 8 * t ^ 2 := by nlinarith [sq_nonneg (3 * t - 2)]
  have hsq : 1 ≤ (1 + t) * (1 - t / 2 + 3 / 8 * t ^ 2) ^ 2 := by
    have hid : (1 + t) * (1 - t / 2 + 3 / 8 * t ^ 2) ^ 2 - 1 =
        t ^ 3 * ((3 * t - 5 / 2) ^ 2 + 135 / 4) / 64 := by ring
    have hpos : 0 ≤ t ^ 3 * ((3 * t - 5 / 2) ^ 2 + 135 / 4) / 64 := by
      exact div_nonneg (mul_nonneg (pow_nonneg ht 3) (by positivity)) (by norm_num)
    linarith
  have hrt : 1 ≤ Real.sqrt (1 + t) * (1 - t / 2 + 3 / 8 * t ^ 2) := by
    have hsq' : 1 ^ 2 ≤ (Real.sqrt (1 + t) * (1 - t / 2 + 3 / 8 * t ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      linarith
    exact le_of_sq_le_sq hsq' (mul_nonneg (Real.sqrt_nonneg _) h1)
  rw [inv_le_iff_one_le_mul₀' (Real.sqrt_pos.mpr (by linarith))]
  exact hrt

private theorem inv_pow_three_halves_one_add_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 + t) * Real.sqrt (1 + t))⁻¹ ≤ 1 - 3 / 2 * t + 15 / 8 * t ^ 2 := by
  have h1 : 0 ≤ 1 - 3 / 2 * t + 15 / 8 * t ^ 2 := by
    nlinarith [sq_nonneg (5 * t - 2)]
  have hsq : 1 ≤ (1 + t) ^ 3 * (1 - 3 / 2 * t + 15 / 8 * t ^ 2) ^ 2 := by
    have hid : (1 + t) ^ 3 * (1 - 3 / 2 * t + 15 / 8 * t ^ 2) ^ 2 - 1 =
        t ^ 3 * (225 * t ^ 4 + 315 * t ^ 3 + 21 * t * (5 - t) + 280) / 64 := by ring
    have hpos : 0 ≤ t ^ 3 * (225 * t ^ 4 + 315 * t ^ 3 + 21 * t * (5 - t) + 280) / 64 := by
      have : 0 ≤ 21 * t * (5 - t) := mul_nonneg (by linarith) (by linarith)
      exact div_nonneg (mul_nonneg (pow_nonneg ht0 3) (by positivity)) (by norm_num)
    linarith
  have hrt : 1 ≤ ((1 + t) * Real.sqrt (1 + t)) * (1 - 3 / 2 * t + 15 / 8 * t ^ 2) := by
    have hsq' : 1 ^ 2 ≤ (((1 + t) * Real.sqrt (1 + t)) * (1 - 3 / 2 * t + 15 / 8 * t ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
      linarith
    exact le_of_sq_le_sq hsq' (mul_nonneg (by positivity) h1)
  rw [inv_le_iff_one_le_mul₀' (mul_pos (by linarith) (Real.sqrt_pos.mpr (by linarith)))]
  exact hrt

private def shiftPolyG (r : ℝ) : ℝ :=
  r ^ 8 / 14 - r ^ 6 / 10 + 339343 / 1536000 * r ^ 4 -
    1075343 / 1920000 * r ^ 2 + 3927 / 5000 * r - 388219 / 960000

private theorem shiftRemG_le_shiftPolyG {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    shiftRemG r ≤ shiftPolyG r := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hat_inv : Real.arctan (1 / r) = Real.pi / 2 - Real.arctan r := by
    simpa [one_div] using Real.arctan_inv_of_pos hr0
  have hat_lb := arctan_lower_bound hr0.le hr1
  have hr1_le := inv_sqrt_one_add_le (sq_nonneg r)
  have hr3_le := inv_pow_three_halves_one_add_le (sq_nonneg r) (by nlinarith)
  have hterm1 : r * Real.arctan (1 / r) / 2 ≤
      (3.1416 / 2 * r - r * (r - r ^ 3 / 3 + r ^ 5 / 5 - r ^ 7 / 7)) / 2 := by
    rw [hat_inv]
    nlinarith
  have hterm2 : 1 / (12 * Real.sqrt (1 + r ^ 2)) ≤ (1 - r ^ 2 / 2 + 3 / 8 * r ^ 4) / 12 := by
    rw [one_div, mul_inv, mul_comm (12 : ℝ)⁻¹]
    have := mul_le_mul_of_nonneg_right hr1_le (by norm_num : (0 : ℝ) ≤ 1 / 12)
    linarith
  have hterm3 : Real.pi / (256 * (1 + r ^ 2) * Real.sqrt (1 + r ^ 2)) ≤
      3.1416 / 256 * (1 - 3 / 2 * r ^ 2 + 15 / 8 * r ^ 4) := by
    have hnonneg : 0 ≤ ((1 + r ^ 2) * Real.sqrt (1 + r ^ 2))⁻¹ := by positivity
    have heq : Real.pi / (256 * (1 + r ^ 2) * Real.sqrt (1 + r ^ 2)) =
        (Real.pi / 256) * ((1 + r ^ 2) * Real.sqrt (1 + r ^ 2))⁻¹ := by
      have hs : 0 < (1 + r ^ 2) * Real.sqrt (1 + r ^ 2) := by positivity
      field_simp [hs.ne']
    have hr3' : ((1 + r ^ 2) * Real.sqrt (1 + r ^ 2))⁻¹ ≤ 1 - 3 / 2 * r ^ 2 + 15 / 8 * r ^ 4 := by
      linarith [hr3_le, show (r ^ 2) ^ 2 = r ^ 4 by ring]
    rw [heq]
    exact mul_le_mul (by linarith) hr3' hnonneg (by norm_num)
  have hpoly : -1 / 2 + (3.1416 / 2 * r - r * (r - r ^ 3 / 3 + r ^ 5 / 5 - r ^ 7 / 7)) / 2 +
      (1 - r ^ 2 / 2 + 3 / 8 * r ^ 4) / 12 +
      3.1416 / 256 * (1 - 3 / 2 * r ^ 2 + 15 / 8 * r ^ 4) = shiftPolyG r := by
    dsimp only [shiftPolyG]; ring
  dsimp only [shiftRemG]; linarith

private theorem boyd_bound_tiny {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 3 / 25) :
    Real.sqrt r * (1 + r ^ 2) ^ (1 / 4 : ℝ) * Real.exp (shiftRemG r) - r ≤
      3 / (2 * Real.pi ^ 2) := by
  have h1 : (1 + r ^ 2) ^ (1 / 4 : ℝ) ≤ 2509 / 2500 := by
    have hle := rpow_quarter_le_linear (sq_nonneg r); nlinarith
  have hg : shiftRemG r ≤ -(3101 / 10000) := by
    have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    have hat : r * Real.arctan (1 / r) ≤ (3 / 25) * (Real.pi / 2) := by
      have hm := Real.arctan_lt_pi_div_two (1 / r)
      have hm0 : 0 ≤ Real.arctan (1 / r) := Real.arctan_nonneg.mpr (by positivity)
      nlinarith [Real.pi_pos]
    have hsq1 : 1 ≤ Real.sqrt (1 + r ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg r])
    have hinv1 : 1 / (12 * Real.sqrt (1 + r ^ 2)) ≤ 1 / 12 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have hinv3 : Real.pi / (256 * (1 + r ^ 2) * Real.sqrt (1 + r ^ 2)) ≤ 3.1416 / 256 :=
      div_le_div₀ (by norm_num) hpi.le (by positivity) (by nlinarith [sq_nonneg r])
    dsimp only [shiftRemG]; linarith
  have hexp : Real.exp (shiftRemG r) ≤
      (1 + 3101 / 10000 + (3101 / 10000) ^ 2 / 2 + (3101 / 10000) ^ 3 / 6 : ℝ)⁻¹ :=
    (Real.exp_le_exp.mpr hg).trans (exp_neg_le_inv_cubic (y := 3101 / 10000) (by norm_num))
  let C : ℝ :=
    (2509 / 2500 : ℝ) * (1 + 3101 / 10000 + (3101 / 10000) ^ 2 / 2 + (3101 / 10000) ^ 3 / 6)⁻¹
  have hquad : Real.sqrt r * C - r ≤ C ^ 2 / 4 := by
    nlinarith [sq_nonneg (Real.sqrt r - C / 2), Real.sq_sqrt hr0.le]
  have hprod : Real.sqrt r * (1 + r ^ 2) ^ (1 / 4 : ℝ) * Real.exp (shiftRemG r) - r ≤
      Real.sqrt r * C - r := by
    have hA : (1 + r ^ 2) ^ (1 / 4 : ℝ) * Real.exp (shiftRemG r) ≤ C :=
      mul_le_mul h1 hexp (Real.exp_pos _).le (by norm_num)
    nlinarith [Real.sqrt_nonneg r]
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hC2 : C ^ 2 / 4 ≤ 3 / (2 * (3.1416 : ℝ) ^ 2) := by dsimp only [C]; norm_num
  have hdiv : 3 / (2 * (3.1416 : ℝ) ^ 2) ≤ 3 / (2 * Real.pi ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [Real.pi_pos])
  linarith [hprod, hquad, hC2, hdiv]

private theorem boyd_bound_low {r : ℝ} (hr0 : 3 / 25 ≤ r) (hr1 : r ≤ 1 / 5) :
    Real.sqrt r * (1 + r ^ 2) ^ (1 / 4 : ℝ) * Real.exp (shiftRemG r) - r ≤
      3 / (2 * Real.pi ^ 2) := by
  have h1 : (1 + r ^ 2) ^ (1 / 4 : ℝ) ≤ 101 / 100 := by
    have hle := rpow_quarter_le_linear (sq_nonneg r); nlinarith
  have hg : shiftRemG r ≤ -(2678 / 10000) := by
    have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    have hat_mono := monotoneOn_mul_arctan_inv (by positivity : (0 : ℝ) < r)
      (by norm_num : (0 : ℝ) < 1 / 5) hr1
    dsimp only at hat_mono
    have hat_inv : Real.arctan 5 = Real.pi / 2 - Real.arctan (1 / 5) := by
      simpa [one_div] using Real.arctan_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 5)
    have hat_lb := arctan_lower_bound (x := 1 / 5) (by norm_num) (by norm_num)
    have hat_ub : r * Real.arctan (1 / r) ≤ (1 / 5) * (3.1416 / 2 - 74 / 375) := by
      have h15 : (1 / (1 / 5 : ℝ)) = 5 := by norm_num
      rw [h15, hat_inv] at hat_mono
      have h74 : (74 / 375 : ℝ) ≤ Real.arctan (1 / 5) := by norm_num at hat_lb; linarith
      nlinarith
    have hr1_lb : 1007 / 1000 ≤ Real.sqrt (1 + r ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
    have hinv1 : 1 / (12 * Real.sqrt (1 + r ^ 2)) ≤ 1 / (12 * (1007 / 1000)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have hinv3 : Real.pi / (256 * (1 + r ^ 2) * Real.sqrt (1 + r ^ 2)) ≤
        3.1416 / (256 * (1 + (3 / 25 : ℝ) ^ 2) * (1007 / 1000)) := by
      have hden : 256 * (1 + (3 / 25 : ℝ) ^ 2) * (1007 / 1000) ≤
          256 * (1 + r ^ 2) * Real.sqrt (1 + r ^ 2) := by
        have := mul_le_mul (show 1 + (3 / 25 : ℝ) ^ 2 ≤ 1 + r ^ 2 by nlinarith)
          hr1_lb (by norm_num) (by positivity)
        nlinarith
      exact div_le_div₀ (by norm_num) hpi.le (by positivity) hden
    dsimp only [shiftRemG]; norm_num at hat_ub hinv1 hinv3 ⊢; linarith
  have hexp : Real.exp (shiftRemG r) ≤
      (1 + 2678 / 10000 + (2678 / 10000) ^ 2 / 2 + (2678 / 10000) ^ 3 / 6 : ℝ)⁻¹ :=
    (Real.exp_le_exp.mpr hg).trans (exp_neg_le_inv_cubic (y := 2678 / 10000) (by norm_num))
  let C : ℝ :=
    (101 / 100 : ℝ) * (1 + 2678 / 10000 + (2678 / 10000) ^ 2 / 2 + (2678 / 10000) ^ 3 / 6)⁻¹
  have hquad : Real.sqrt r * C - r ≤ C ^ 2 / 4 := by
    nlinarith [sq_nonneg (Real.sqrt r - C / 2), Real.sq_sqrt (by linarith : 0 ≤ r)]
  have hprod : Real.sqrt r * (1 + r ^ 2) ^ (1 / 4 : ℝ) * Real.exp (shiftRemG r) - r ≤
      Real.sqrt r * C - r := by
    have hA : (1 + r ^ 2) ^ (1 / 4 : ℝ) * Real.exp (shiftRemG r) ≤ C :=
      mul_le_mul h1 hexp (Real.exp_pos _).le (by norm_num)
    nlinarith [Real.sqrt_nonneg r]
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hC2 : C ^ 2 / 4 ≤ 3 / (2 * (3.1416 : ℝ) ^ 2) := by dsimp only [C]; norm_num
  have hdiv : 3 / (2 * (3.1416 : ℝ) ^ 2) ≤ 3 / (2 * Real.pi ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [Real.pi_pos])
  linarith [hprod, hquad, hC2, hdiv]

private theorem exp_shiftPolyG_tangent {r r0 E0 gp : ℝ}
    (_hr0 : 0 ≤ r) (_hr1 : r ≤ 13 / 25) (_hr0_mem : 0 ≤ r0 ∧ r0 ≤ 13 / 25)
    (htan : shiftPolyG r ≤ shiftPolyG r0 + gp * (r - r0))
    (hE0 : Real.exp (shiftPolyG r0) ≤ E0)
    (hu : |gp * (r - r0)| ≤ 1 / 10) :
    Real.exp (shiftPolyG r) ≤ E0 * (1 + gp * (r - r0) + 13 / 25 * (gp * (r - r0)) ^ 2) := by
  let u : ℝ := gp * (r - r0)
  have hexp_u : Real.exp u ≤ 1 + u + 13 / 25 * u ^ 2 := by
    rcases le_or_gt u 0 with hu0 | hu0
    · have hquad : Real.exp u ≤ 1 + u + u ^ 2 / 2 := by
        let k : ℝ → ℝ := fun v ↦ 1 + v + v ^ 2 / 2 - Real.exp v
        have hk_anti : AntitoneOn k (Icc u 0) := by
          refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u 0)
            (f' := fun v ↦ 1 + v - Real.exp v) (by dsimp only [k]; fun_prop) (fun v _ ↦ ?_)
            (fun v _ ↦ by linarith [Real.add_one_le_exp v])
          have hd := (((hasDerivAt_const v (1 : ℝ)).add (hasDerivAt_id v)).add
            (((hasDerivAt_id v).pow 2).div_const 2)).sub (Real.hasDerivAt_exp v)
          exact (hd.congr_deriv (by simp only [id]; ring)).hasDerivWithinAt
        have hge := hk_anti ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
        simp only [k, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_div, Real.exp_zero, sub_self] at hge
        linarith
      nlinarith [sq_nonneg u]
    · have hu1 : u ≤ 1 / 10 := by linarith [abs_le.mp hu]
      have hbd := Real.exp_bound' hu0.le (by linarith) (n := 4) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.cast_ofNat, Nat.reduceAdd,
        Nat.factorial_succ, Nat.reduceMul] at hbd
      have h3 : u ^ 3 / 6 + u ^ 4 * (4 + 1) / (24 * 4) ≤ 1 / 50 * u ^ 2 := by
        nlinarith [sq_nonneg u, pow_le_pow_left₀ hu0.le hu1 2]
      linarith
  have hE0_nn : 0 ≤ E0 := (Real.exp_pos _).le.trans hE0
  calc Real.exp (shiftPolyG r)
      ≤ Real.exp (shiftPolyG r0 + u) := Real.exp_le_exp.mpr htan
    _ = Real.exp (shiftPolyG r0) * Real.exp u := Real.exp_add _ _
    _ ≤ E0 * (1 + u + 13 / 25 * u ^ 2) := mul_le_mul hE0 hexp_u (Real.exp_pos _).le hE0_nn

private def midA0 (rmid h : ℝ) : ℝ :=
  (1 + rmid ^ 2 / 4 - 3 / 32 * rmid ^ 4 + 7 / 128 * rmid ^ 6) +
    (|1 / 4 - 9 / 16 * rmid ^ 2 + 105 / 128 * rmid ^ 4| * h ^ 2 +
      |-3 / 8 * rmid + 35 / 32 * rmid ^ 3| * h ^ 3 +
      |-3 / 32 + 105 / 128 * rmid ^ 2| * h ^ 4 + |21 / 64 * rmid| * h ^ 5 + 7 / 128 * h ^ 6)

private def midA1 (rmid : ℝ) : ℝ := rmid / 2 - 3 / 8 * rmid ^ 3 + 21 / 64 * rmid ^ 5

private def midB0 (r0 E0 gp rmid h : ℝ) : ℝ :=
  E0 * (1 + gp * (rmid - r0) + 13 / 25 * (gp * (rmid - r0)) ^ 2) +
    |E0 * (13 / 25 * gp ^ 2)| * h ^ 2

private def midB1 (r0 E0 gp rmid : ℝ) : ℝ := E0 * (gp + 26 / 25 * gp ^ 2 * (rmid - r0))

private theorem boyd_mid_algebra {r rmid h A0 A1 B0 B1 P0 P1 X Y : ℝ}
    (hr_pos : 0 < r) (hd_le : |r - rmid| ≤ h)
    (_hX_nn : 0 ≤ X) (hY_nn : 0 ≤ Y) (hXA : X ≤ A0 + A1 * (r - rmid))
    (hYB : Y ≤ B0 + B1 * (r - rmid)) (hA0_pos : 0 ≤ A0 + A1 * (r - rmid))
    (hP_match : A0 * B0 + |A1 * B1| * h ^ 2 + |P1 - (A0 * B1 + B0 * A1)| * h ≤ P0)
    (_hP_nonneg : 0 ≤ P0 + P1 * (r - rmid))
    (hcub : rmid * P0 ^ 2 - (rmid + 15198 / 100000) ^ 2 +
      |P0 ^ 2 + 2 * rmid * P0 * P1 - 2 * (rmid + 15198 / 100000)| * h +
      |2 * P0 * P1 + rmid * P1 ^ 2 - 1| * h ^ 2 + |P1 ^ 2| * h ^ 3 ≤ 0) :
    Real.sqrt r * X * Y - r ≤ 3 / (2 * Real.pi ^ 2) := by
  let d : ℝ := r - rmid
  have hterm (c : ℝ) (k : ℕ) : c * d ^ k ≤ |c| * h ^ k :=
    (le_abs_self _).trans ((abs_mul c (d ^ k)).le.trans (by
      gcongr; rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg d) hd_le k))
  have hprod_AB : X * Y ≤ P0 + P1 * d := by
    have h2 := mul_le_mul hXA hYB hY_nn hA0_pos
    have hexp_prod : (A0 + A1 * d) * (B0 + B1 * d) =
        A0 * B0 + (A0 * B1 + B0 * A1) * d + (A1 * B1) * d ^ 2 := by ring
    have hq1 := hterm (A1 * B1) 2
    have hq2 : (A0 * B1 + B0 * A1 - P1) * d ≤ |P1 - (A0 * B1 + B0 * A1)| * h := by
      simpa only [pow_one, abs_sub_comm] using hterm (A0 * B1 + B0 * A1 - P1) 1
    linarith
  have hcubic : Real.sqrt r * (P0 + P1 * d) - r ≤ 3 / (2 * Real.pi ^ 2) := by
    have hexp : r * (P0 + P1 * d) ^ 2 - (r + 15198 / 100000) ^ 2 =
        (rmid * P0 ^ 2 - (rmid + 15198 / 100000) ^ 2) +
          (P0 ^ 2 + 2 * rmid * P0 * P1 - 2 * (rmid + 15198 / 100000)) * d +
          (2 * P0 * P1 + rmid * P1 ^ 2 - 1) * d ^ 2 + P1 ^ 2 * d ^ 3 := by
      dsimp only [d]; ring
    have h1c : (P0 ^ 2 + 2 * rmid * P0 * P1 - 2 * (rmid + 15198 / 100000)) * d ≤
        |P0 ^ 2 + 2 * rmid * P0 * P1 - 2 * (rmid + 15198 / 100000)| * h := by
      simpa only [pow_one] using hterm (P0 ^ 2 + 2 * rmid * P0 * P1 - 2 * (rmid + 15198 / 100000)) 1
    have h2c := hterm (2 * P0 * P1 + rmid * P1 ^ 2 - 1) 2
    have h3c := hterm (P1 ^ 2) 3
    have hsq_le : (Real.sqrt r * (P0 + P1 * d)) ^ 2 ≤ (r + 15198 / 100000) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hr_pos.le]; linarith
    have hle_C : Real.sqrt r * (P0 + P1 * d) - r ≤ 15198 / 100000 :=
      by linarith [le_of_sq_le_sq hsq_le (by linarith : 0 ≤ r + 15198 / 100000)]
    have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    have hC_lt : (15198 / 100000 : ℝ) ≤ 3 / (2 * (3.1416 : ℝ) ^ 2) := by norm_num
    have hdiv : 3 / (2 * (3.1416 : ℝ) ^ 2) ≤ 3 / (2 * Real.pi ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [Real.pi_pos])
    linarith
  have hmul : Real.sqrt r * (X * Y) ≤ Real.sqrt r * (P0 + P1 * d) :=
    mul_le_mul_of_nonneg_left hprod_AB (Real.sqrt_nonneg r)
  linarith [show Real.sqrt r * X * Y = Real.sqrt r * (X * Y) by ring]

private theorem boyd_mid_piece {r r0 E0 gp rmid h P0 P1 : ℝ}
    (hr_pos : 0 < r) (hr_hi : r ≤ 13 / 25) (hd_le : |r - rmid| ≤ h)
    (hr0_mem : 0 ≤ r0 ∧ r0 ≤ 13 / 25)
    (htan : shiftPolyG r ≤ shiftPolyG r0 + gp * (r - r0))
    (hE0 : Real.exp (shiftPolyG r0) ≤ E0) (_hE0_pos : 0 ≤ E0)
    (hu_bd : |gp * (r - r0)| ≤ 1 / 10)
    (hA0_pos : 0 ≤ midA0 rmid h + midA1 rmid * (r - rmid))
    (_hB0_pos : 0 ≤ midB0 r0 E0 gp rmid h + midB1 r0 E0 gp rmid * (r - rmid))
    (hP_match : midA0 rmid h * midB0 r0 E0 gp rmid h + |midA1 rmid * midB1 r0 E0 gp rmid| * h ^ 2 +
      |P1 - (midA0 rmid h * midB1 r0 E0 gp rmid + midB0 r0 E0 gp rmid h * midA1 rmid)| * h ≤ P0)
    (hP_nonneg : 0 ≤ P0 + P1 * (r - rmid))
    (hcub : rmid * P0 ^ 2 - (rmid + 15198 / 100000) ^ 2 +
      |P0 ^ 2 + 2 * rmid * P0 * P1 - 2 * (rmid + 15198 / 100000)| * h +
      |2 * P0 * P1 + rmid * P1 ^ 2 - 1| * h ^ 2 + |P1 ^ 2| * h ^ 3 ≤ 0) :
    Real.sqrt r * (1 + r ^ 2) ^ (1 / 4 : ℝ) * Real.exp (shiftRemG r) - r ≤
      3 / (2 * Real.pi ^ 2) := by
  let d : ℝ := r - rmid
  have h14 : (1 + r ^ 2) ^ (1 / 4 : ℝ) ≤ 1 + r ^ 2 / 4 - 3 / 32 * r ^ 4 + 7 / 128 * r ^ 6 := by
    have h := rpow_quarter_le_deg6 (sq_nonneg r) (by nlinarith)
    linarith [show (r ^ 2) ^ 2 = r ^ 4 by ring, show (r ^ 2) ^ 3 = r ^ 6 by ring]
  have hg_exp : Real.exp (shiftRemG r) ≤
      E0 * (1 + gp * (r - r0) + 13 / 25 * (gp * (r - r0)) ^ 2) :=
    (Real.exp_le_exp.mpr (shiftRemG_le_shiftPolyG hr_pos (by linarith))).trans
      (exp_shiftPolyG_tangent hr_pos.le hr_hi hr0_mem htan hE0 hu_bd)
  have hterm (c : ℝ) (k : ℕ) : c * d ^ k ≤ |c| * h ^ k :=
    (le_abs_self _).trans ((abs_mul c (d ^ k)).le.trans (by
      gcongr; rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg d) hd_le k))
  have hA_le : (1 + r ^ 2) ^ (1 / 4 : ℝ) ≤ midA0 rmid h + midA1 rmid * d := by
    refine h14.trans ?_
    have hA_eq : 1 + r ^ 2 / 4 - 3 / 32 * r ^ 4 + 7 / 128 * r ^ 6 =
        (1 + rmid ^ 2 / 4 - 3 / 32 * rmid ^ 4 + 7 / 128 * rmid ^ 6) +
        midA1 rmid * d + (1 / 4 - 9 / 16 * rmid ^ 2 + 105 / 128 * rmid ^ 4) * d ^ 2 +
        (-3 / 8 * rmid + 35 / 32 * rmid ^ 3) * d ^ 3 +
        (-3 / 32 + 105 / 128 * rmid ^ 2) * d ^ 4 + (21 / 64 * rmid) * d ^ 5 + 7 / 128 * d ^ 6 := by
      dsimp only [midA1, d]
      have : r = rmid + (r - rmid) := by ring
      conv_lhs => rw [this]
      ring
    rw [hA_eq, midA0]
    have h6 : 7 / 128 * d ^ 6 ≤ 7 / 128 * h ^ 6 := by
      simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 7 / 128)] using hterm (7 / 128) 6
    linarith [hterm (1 / 4 - 9 / 16 * rmid ^ 2 + 105 / 128 * rmid ^ 4) 2,
      hterm (-3 / 8 * rmid + 35 / 32 * rmid ^ 3) 3, hterm (-3 / 32 + 105 / 128 * rmid ^ 2) 4,
      hterm (21 / 64 * rmid) 5, h6]
  have hB_le : Real.exp (shiftRemG r) ≤ midB0 r0 E0 gp rmid h + midB1 r0 E0 gp rmid * d := by
    refine hg_exp.trans ?_
    have hB_eq : E0 * (1 + gp * (r - r0) + 13 / 25 * (gp * (r - r0)) ^ 2) =
        E0 * (1 + gp * (rmid - r0) + 13 / 25 * (gp * (rmid - r0)) ^ 2) +
        midB1 r0 E0 gp rmid * d + (E0 * (13 / 25 * gp ^ 2)) * d ^ 2 := by
      dsimp only [midB1, d]
      have : r - r0 = (rmid - r0) + (r - rmid) := by ring
      rw [this]; ring
    rw [hB_eq, midB0]; linarith [hterm (E0 * (13 / 25 * gp ^ 2)) 2]
  exact boyd_mid_algebra hr_pos hd_le (by positivity) (Real.exp_pos _).le hA_le hB_le hA0_pos
    hP_match hP_nonneg hcub

private theorem shiftPolyG_tan_34 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 19 / 50) :
    shiftPolyG r ≤
      shiftPolyG (17 / 50) + (458699358741989 / 1050000000000000 : ℝ) * (r - 17 / 50) := by
  have hfac : shiftPolyG r -
      (shiftPolyG (17 / 50) + (458699358741989 / 1050000000000000 : ℝ) * (r - 17 / 50)) =
      (r - 17 / 50) ^ 2 * (r ^ 6 / 14 + 17 / 350 * r ^ 5 - 2633 / 35000 * r ^ 4 -
        24837 / 437500 * r ^ 3 + 1283648089 / 6720000000 * r ^ 2 +
        114622709389 / 840000000000 * r - 5872397642879 / 12000000000000) := by
    dsimp only [shiftPolyG]; ring
  have hQ : r ^ 6 / 14 + 17 / 350 * r ^ 5 - 2633 / 35000 * r ^ 4 -
      24837 / 437500 * r ^ 3 + 1283648089 / 6720000000 * r ^ 2 +
      114622709389 / 840000000000 * r - 5872397642879 / 12000000000000 ≤ 0 := by
    have hr2 : r ^ 2 ≤ (19 / 50) ^ 2 := by nlinarith
    have hr3 : 0 ≤ r ^ 3 := pow_nonneg hr0 3
    have hr4 : 0 ≤ r ^ 4 := pow_nonneg hr0 4
    have hr5 : r ^ 5 ≤ (19 / 50) ^ 5 := pow_le_pow_left₀ hr0 hr1 5
    have hr6 : r ^ 6 ≤ (19 / 50) ^ 6 := pow_le_pow_left₀ hr0 hr1 6
    linarith
  linarith [hfac, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (r - 17 / 50)) hQ]

private theorem shiftPolyG_tan_42 {r : ℝ} (hr0 : 19 / 50 ≤ r) (hr1 : r ≤ 9 / 20) :
    shiftPolyG r ≤
      shiftPolyG (21 / 50) + (18694266063053 / 50000000000000 : ℝ) * (r - 21 / 50) := by
  have hfac : shiftPolyG r -
      (shiftPolyG (21 / 50) + (18694266063053 / 50000000000000 : ℝ) * (r - 21 / 50)) =
      (r - 21 / 50) ^ 2 * (r ^ 6 / 14 + 3 / 50 * r ^ 5 - 311 / 5000 * r ^ 4 -
        3927 / 62500 * r ^ 3 + 171954847 / 960000000 * r ^ 2 +
        6461762237 / 40000000000 * r - 5471690103911 / 12000000000000) := by
    dsimp only [shiftPolyG]; ring
  have hQ : r ^ 6 / 14 + 3 / 50 * r ^ 5 - 311 / 5000 * r ^ 4 -
      3927 / 62500 * r ^ 3 + 171954847 / 960000000 * r ^ 2 +
      6461762237 / 40000000000 * r - 5471690103911 / 12000000000000 ≤ 0 := by
    have hr_pos : 0 ≤ r := by linarith
    have hr2 : r ^ 2 ≤ (9 / 20) ^ 2 := by nlinarith
    have hr3 : (19 / 50) ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by norm_num) hr0 3
    have hr4 : (19 / 50) ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (by norm_num) hr0 4
    have hr5 : r ^ 5 ≤ (9 / 20) ^ 5 := pow_le_pow_left₀ hr_pos hr1 5
    have hr6 : r ^ 6 ≤ (9 / 20) ^ 6 := pow_le_pow_left₀ hr_pos hr1 6
    linarith
  linarith [hfac, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (r - 21 / 50)) hQ]

private theorem shiftPolyG_tan_45 {r : ℝ} (hr0 : 9 / 20 ≤ r) (hr1 : r ≤ 13 / 25) :
    shiftPolyG r ≤
      shiftPolyG (9 / 20) + (12648804039 / 35840000000 : ℝ) * (r - 9 / 20) := by
  have hfac : shiftPolyG r -
      (shiftPolyG (9 / 20) + (12648804039 / 35840000000 : ℝ) * (r - 9 / 20)) =
      (r - 9 / 20) ^ 2 * (r ^ 6 / 14 + 9 / 140 * r ^ 5 - 317 / 5600 * r ^ 4 -
        1791 / 28000 * r ^ 3 + 1879681 / 10752000 * r ^ 2 +
        30516351 / 179200000 * r - 1358478071 / 3072000000) := by
    dsimp only [shiftPolyG]; ring
  have hQ : r ^ 6 / 14 + 9 / 140 * r ^ 5 - 317 / 5600 * r ^ 4 -
      1791 / 28000 * r ^ 3 + 1879681 / 10752000 * r ^ 2 +
      30516351 / 179200000 * r - 1358478071 / 3072000000 ≤ 0 := by
    have hr_pos : 0 ≤ r := by linarith
    have hr2 : r ^ 2 ≤ (13 / 25) ^ 2 := by nlinarith
    have hr3 : (9 / 20) ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by norm_num) hr0 3
    have hr4 : (9 / 20) ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (by norm_num) hr0 4
    have hr5 : r ^ 5 ≤ (13 / 25) ^ 5 := pow_le_pow_left₀ hr_pos hr1 5
    have hr6 : r ^ 6 ≤ (13 / 25) ^ 6 := pow_le_pow_left₀ hr_pos hr1 6
    linarith
  linarith [hfac, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (r - 9 / 20)) hQ]

private theorem exp_shiftPolyG_val_bound {r0 y E0 : ℝ} (hval : shiftPolyG r0 = -y) (hy : 0 ≤ y)
    (hinv : (1 + y + y ^ 2 / 2 + y ^ 3 / 6)⁻¹ ≤ E0) : Real.exp (shiftPolyG r0) ≤ E0 := by
  rw [hval]; exact (exp_neg_le_inv_cubic hy).trans hinv

private theorem boyd_bound_mid {r : ℝ} (hr0 : 1 / 5 ≤ r) (hr1 : r ≤ 13 / 25) :
    Real.sqrt r * (1 + r ^ 2) ^ (1 / 4 : ℝ) * Real.exp (shiftRemG r) - r ≤
      3 / (2 * Real.pi ^ 2) := by
  have hr_pos : 0 < r := by linarith
  have hE34 : Real.exp (shiftPolyG (17 / 50)) ≤ 4097 / 5000 :=
    exp_shiftPolyG_val_bound (y := -shiftPolyG (17 / 50)) (by ring)
      (by dsimp only [shiftPolyG]; norm_num) (by dsimp only [shiftPolyG]; norm_num)
  have hE42 : Real.exp (shiftPolyG (21 / 50)) ≤ 8463 / 10000 :=
    exp_shiftPolyG_val_bound (y := -shiftPolyG (21 / 50)) (by ring)
      (by dsimp only [shiftPolyG]; norm_num) (by dsimp only [shiftPolyG]; norm_num)
  have hE45 : Real.exp (shiftPolyG (9 / 20)) ≤ 2139 / 2500 :=
    exp_shiftPolyG_val_bound (y := -shiftPolyG (9 / 20)) (by ring)
      (by dsimp only [shiftPolyG]; norm_num) (by dsimp only [shiftPolyG]; norm_num)
  rcases le_or_gt r (27 / 100) with h27 | h27
  · refine boyd_mid_piece (r0 := 17 / 50) (E0 := 4097 / 5000) (gp := 273 / 625)
      (rmid := 47 / 200) (h := 7 / 200) (P0 := 7937 / 10000) (P1 := 217 / 500) hr_pos hr1
      (abs_le.mpr ⟨by linarith, by linarith⟩) ⟨by norm_num, by norm_num⟩
      (by have := shiftPolyG_tan_34 hr_pos.le (by linarith); linarith)
      hE34 (by norm_num) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (by simp only [midA0, midA1]; norm_num; linarith)
      (by simp only [midB0, midB1]; norm_num; linarith)
      (by simp only [midA0, midA1, midB0, midB1]; norm_num) (by linarith) (by norm_num)
  · rcases le_or_gt r (17 / 50) with h34 | h34
    · refine boyd_mid_piece (r0 := 17 / 50) (E0 := 4097 / 5000) (gp := 273 / 625)
        (rmid := 61 / 200) (h := 7 / 200) (P0 := 516 / 625) (P1 := 19 / 40) hr_pos hr1
        (abs_le.mpr ⟨by linarith, by linarith⟩) ⟨by norm_num, by norm_num⟩
        (by have := shiftPolyG_tan_34 hr_pos.le (by linarith); linarith)
        hE34 (by norm_num) (abs_le.mpr ⟨by linarith, by linarith⟩)
        (by simp only [midA0, midA1]; norm_num; linarith)
        (by simp only [midB0, midB1]; norm_num; linarith)
        (by simp only [midA0, midA1, midB0, midB1]; norm_num) (by linarith) (by norm_num)
    · rcases le_or_gt r (19 / 50) with h38 | h38
      · refine boyd_mid_piece (r0 := 17 / 50) (E0 := 4097 / 5000) (gp := 4369 / 10000)
          (rmid := 9 / 25) (h := 1 / 50) (P0 := 2131 / 2500) (P1 := 127 / 250) hr_pos hr1
          (abs_le.mpr ⟨by linarith, by linarith⟩) ⟨by norm_num, by norm_num⟩
          (by have := shiftPolyG_tan_34 hr_pos.le h38; linarith)
          hE34 (by norm_num) (abs_le.mpr ⟨by linarith, by linarith⟩)
          (by simp only [midA0, midA1]; norm_num; linarith)
          (by simp only [midB0, midB1]; norm_num; linarith)
          (by simp only [midA0, midA1, midB0, midB1]; norm_num) (by linarith) (by norm_num)
      · rcases le_or_gt r (21 / 50) with h42 | h42
        · refine boyd_mid_piece (r0 := 21 / 50) (E0 := 8463 / 10000) (gp := 1869 / 5000)
            (rmid := 2 / 5) (h := 1 / 50) (P0 := 8719 / 10000) (P1 := 119 / 250) hr_pos hr1
            (abs_le.mpr ⟨by linarith, by linarith⟩) ⟨by norm_num, by norm_num⟩
            (by have := shiftPolyG_tan_42 h38.le (by linarith); linarith)
            hE42 (by norm_num) (abs_le.mpr ⟨by linarith, by linarith⟩)
            (by simp only [midA0, midA1]; norm_num; linarith)
            (by simp only [midB0, midB1]; norm_num; linarith)
            (by simp only [midA0, midA1, midB0, midB1]; norm_num) (by linarith) (by norm_num)
        · rcases le_or_gt r (9 / 20) with h45 | h45
          · refine boyd_mid_piece (r0 := 21 / 50) (E0 := 8463 / 10000) (gp := 3739 / 10000)
              (rmid := 87 / 200) (h := 3 / 200) (P0 := 8889 / 10000) (P1 := 62 / 125) hr_pos hr1
              (abs_le.mpr ⟨by linarith, by linarith⟩) ⟨by norm_num, by norm_num⟩
              (by have := shiftPolyG_tan_42 h38.le h45; linarith)
              hE42 (by norm_num) (abs_le.mpr ⟨by linarith, by linarith⟩)
              (by simp only [midA0, midA1]; norm_num; linarith)
              (by simp only [midB0, midB1]; norm_num; linarith)
              (by simp only [midA0, midA1, midB0, midB1]; norm_num) (by linarith) (by norm_num)
          · refine boyd_mid_piece (r0 := 9 / 20) (E0 := 2139 / 2500) (gp := 353 / 1000)
              (rmid := 97 / 200) (h := 7 / 200) (P0 := 9137 / 10000) (P1 := 503 / 1000) hr_pos hr1
              (abs_le.mpr ⟨by linarith, by linarith⟩) ⟨by norm_num, by norm_num⟩
              (by have := shiftPolyG_tan_45 h45.le hr1; linarith)
              hE45 (by norm_num) (abs_le.mpr ⟨by linarith, by linarith⟩)
              (by simp only [midA0, midA1]; norm_num; linarith)
              (by simp only [midB0, midB1]; norm_num; linarith)
              (by simp only [midA0, midA1, midB0, midB1]; norm_num) (by linarith) (by norm_num)

private theorem boyd_bound_small {z : ℂ} (hz : 0 < z.re) (hr : ‖z‖ ≤ 13 / 25) :
    ‖boydGammaRem z‖ ≤ 3 / (2 * Real.pi ^ 2 * ‖z‖) := by
  have hz0 : z ≠ 0 := ne_zero_of_re_pos' hz; have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hmul : ‖z‖ * ‖boydGammaRem z‖ ≤
      Real.sqrt ‖z‖ * (1 + ‖z‖ ^ 2) ^ (1 / 4 : ℝ) * Real.exp (shiftRemG ‖z‖) - ‖z‖ := by
    have hsqrt : ‖z‖ * Real.sqrt ‖z‖⁻¹ = Real.sqrt ‖z‖ := by
      rw [Real.sqrt_inv, mul_inv_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hr_pos).ne',
        Real.mul_self_sqrt hr_pos.le]
    have h1 := mul_le_mul_of_nonneg_left (one_add_boydGammaRem_shift_le hz) hr_pos.le
    calc ‖z‖ * ‖boydGammaRem z‖
        ≤ ‖z‖ * (Real.sqrt ‖z‖⁻¹ * (1 + ‖z‖ ^ 2) ^ (1 / 4 : ℝ) *
            Real.exp (shiftRemG ‖z‖) - 1) := h1
      _ = Real.sqrt ‖z‖ * (1 + ‖z‖ ^ 2) ^ (1 / 4 : ℝ) * Real.exp (shiftRemG ‖z‖) - ‖z‖ := by
          rw [mul_sub, mul_one, ← mul_assoc, ← mul_assoc, hsqrt]
  have hbound : Real.sqrt ‖z‖ * (1 + ‖z‖ ^ 2) ^ (1 / 4 : ℝ) * Real.exp (shiftRemG ‖z‖) - ‖z‖ ≤
      3 / (2 * Real.pi ^ 2) := by
    if h12 : ‖z‖ ≤ 3 / 25 then exact boyd_bound_tiny hr_pos h12
    else if h20 : ‖z‖ ≤ 1 / 5 then exact boyd_bound_low (not_le.mp h12).le h20
    else exact boyd_bound_mid (not_le.mp h20).le hr
  have hprod : ‖z‖ * ‖boydGammaRem z‖ ≤ 3 / (2 * Real.pi ^ 2) := hmul.trans hbound
  rw [le_div_iff₀ (by positivity)]
  calc ‖boydGammaRem z‖ * (2 * Real.pi ^ 2 * ‖z‖)
      = (‖z‖ * ‖boydGammaRem z‖) * (2 * Real.pi ^ 2) := by ring
    _ ≤ (3 / (2 * Real.pi ^ 2)) * (2 * Real.pi ^ 2) := by gcongr
    _ = 3 := by field_simp [Real.pi_ne_zero]

/-- **Boyd's uniform complex Stirling remainder bound** on the open right half-plane `0 < z.re`:
`‖boydGammaRem z‖ ≤ 3 / (2 * π ^ 2 * ‖z‖)`. -/
theorem norm_boydGammaRem_le {z : ℂ} (hz : 0 < z.re) :
    ‖boydGammaRem z‖ ≤ 3 / (2 * Real.pi ^ 2 * ‖z‖) :=
  (le_or_gt ‖z‖ (13 / 25)).elim (boyd_bound_small hz) fun hr ↦ boyd_bound_large hz hr.le

/-- Corollary of `Complex.norm_boydGammaRem_le` on the closed half-plane `1 ≤ z.re`. -/
theorem norm_boydGammaRem_le_of_one_le_re {z : ℂ} (hz : 1 ≤ z.re) :
    ‖boydGammaRem z‖ ≤ 3 / (2 * Real.pi ^ 2 * ‖z‖) :=
  norm_boydGammaRem_le (by linarith)

end Complex
