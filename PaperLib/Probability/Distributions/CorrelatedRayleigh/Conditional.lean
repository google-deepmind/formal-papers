/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentLimit
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Conditional Bessel–Exponential Density for Rank-One Correlated Mixtures

This module develops the one-dimensional conditional Bessel–exponential density
`ProbabilityTheory.besselExpCondPDFReal c w t x`, given for `x ≥ 0` by
`(1 / w) * Real.exp (-c * t - x / w) * (₀F₁(; 1; c * t * x / w)).re` and `0` for `x < 0`.

Conditioned on a unit-rate exponential latent variable `T ~ Exp(1)`, independent draws with
density `besselExpCondPDFReal (c k) (w k) t` generate the Beaulieu–Hemachandra multivariate
correlated exponential and Rayleigh distributions.

## Main declarations

* `ProbabilityTheory.besselExpCondPDFReal`, `ProbabilityTheory.besselExpCondPDFReal_def`,
  `ProbabilityTheory.besselExpCondPDFReal_of_nonneg`,
  `ProbabilityTheory.besselExpCondPDFReal_of_neg`,
  `ProbabilityTheory.ofReal_besselExpCondPDFReal_zero_left`.
* `ProbabilityTheory.measurable_uncurry_besselExpCondPDFReal`,
  `ProbabilityTheory.measurable_besselExpCondPDFReal`,
  `ProbabilityTheory.besselExpCondPDFReal_nonneg`,
  `ProbabilityTheory.besselExpCondPDFReal_pos`,
  `ProbabilityTheory.besselExpCondPDFReal_le_exp_mul`,
  `ProbabilityTheory.besselExpCondPDFReal_scale`.
* `ProbabilityTheory.lintegral_exp_mul_besselExpCondPDFReal`,
  `ProbabilityTheory.lintegral_besselExpCondPDFReal_eq_one`,
  `ProbabilityTheory.integral_besselExpCondPDFReal_eq_one`,
  `ProbabilityTheory.lintegral_mul_besselExpCondPDFReal`,
  `ProbabilityTheory.integral_mul_besselExpCondPDFReal`,
  `ProbabilityTheory.lintegral_exp_neg_mul_besselExpCondPDFReal`.

## References

* Zheng Shi, Haichuan Ding, Shaodan Ma, Kam-Weng Tam, *Analysis of HARQ-IR over Time-Correlated
  Rayleigh Fading Channels*, arXiv:2209.14767 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal Nat Topology

namespace ProbabilityTheory

/-! ### 1. Definition, Regularity, and Pointwise Bounds -/

section DefinitionAndBounds

/-- One-dimensional conditional Bessel–exponential density with noncentrality rate `c`, conditional
scale `w`, latent variable `t`, and sample point `x`. -/
def besselExpCondPDFReal (c w t x : ℝ) : ℝ :=
  if 0 ≤ x then (1 / w) * Real.exp (-c * t - x / w) *
    (Complex.hypergeometric0F1 (1 : ℂ) ((c * t * x / w : ℝ) : ℂ)).re
  else 0

/-- Unfolding identity for `besselExpCondPDFReal`. -/
theorem besselExpCondPDFReal_def (c w t x : ℝ) :
    besselExpCondPDFReal c w t x = if 0 ≤ x then (1 / w) * Real.exp (-c * t - x / w) *
      (Complex.hypergeometric0F1 (1 : ℂ) ((c * t * x / w : ℝ) : ℂ)).re else 0 := by rfl

/-- Evaluation of `besselExpCondPDFReal` on `[0, ∞)`. -/
theorem besselExpCondPDFReal_of_nonneg (c w t : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    besselExpCondPDFReal c w t x = (1 / w) * Real.exp (-c * t - x / w) *
      (Complex.hypergeometric0F1 (1 : ℂ) ((c * t * x / w : ℝ) : ℂ)).re := by
  rw [besselExpCondPDFReal_def, ite_eq_left hx]

/-- Vanishing of `besselExpCondPDFReal` on `(-∞, 0)`. -/
@[simp, grind =]
theorem besselExpCondPDFReal_of_neg (c w t : ℝ) {x : ℝ} (hx : x < 0) :
    besselExpCondPDFReal c w t x = 0 := by
  rw [besselExpCondPDFReal_def, ite_eq_right (not_le.mpr hx)]

/-- At zero noncentrality `c = 0`, `ENNReal.ofReal (besselExpCondPDFReal 0 w t x)` reduces to
`exponentialPDF w⁻¹ x` independently of `t`. -/
@[simp, grind =]
theorem ofReal_besselExpCondPDFReal_zero_left (w t x : ℝ) :
    ENNReal.ofReal (besselExpCondPDFReal 0 w t x) = exponentialPDF w⁻¹ x := by
  rw [exponentialPDF_eq]
  by_cases hx : 0 ≤ x
  · rw [besselExpCondPDFReal_of_nonneg 0 w t hx, ite_eq_left hx]; simp [div_eq_mul_inv, mul_comm]
  · rw [besselExpCondPDFReal_of_neg 0 w t (not_le.mp hx), ite_eq_right hx]

private lemma ascPochhammer_eval_one (n : ℕ) : (ascPochhammer ℝ n).eval (1 : ℝ) = (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring

private lemma hasSum_hypergeometric0F1_one (z : ℝ) :
    HasSum (fun n : ℕ ↦ z ^ n / (n ! : ℝ) ^ 2)
      (Complex.hypergeometric0F1 (1 : ℂ) (z : ℂ)).re := by
  refine (Complex.hasSum_hypergeometric0F1_ofReal (fun n ↦ by positivity) z).congr_fun fun n ↦ ?_
  rw [ascPochhammer_eval_one]; ring

private lemma one_le_hypergeometric0F1_one {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ (Complex.hypergeometric0F1 (1 : ℂ) (z : ℂ)).re := by
  have hsum := hasSum_hypergeometric0F1_one z
  have h0 : (1 : ℝ) = ∑ i ∈ ({0} : Finset ℕ), z ^ i / (i ! : ℝ) ^ 2 := by simp
  exact h0 ▸ (hsum.summable.sum_le_tsum _ fun n _ ↦ by positivity).trans_eq hsum.tsum_eq

private lemma hypergeometric0F1_one_le_exp_two_mul_sqrt {z : ℝ} (hz : 0 ≤ z) :
    (Complex.hypergeometric0F1 (1 : ℂ) (z : ℂ)).re ≤ Real.exp (2 * √z) := by
  have hsum_f := hasSum_hypergeometric0F1_one z
  have hsum_e : HasSum (fun m : ℕ ↦ (2 * √z) ^ m / (m ! : ℝ)) (Real.exp (2 * √z)) :=
    Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp (2 * √z)
  have hle_even : ∀ n : ℕ, z ^ n / (n ! : ℝ) ^ 2 ≤ (2 * √z) ^ (2 * n) / ((2 * n)! : ℝ) :=
    fun n ↦ by
      have hsq : (2 * √z) ^ (2 * n) = (4 : ℝ) ^ n * z ^ n := by
        rw [pow_mul, mul_pow, Real.sq_sqrt hz, mul_pow]; norm_num
      have hchoose : ((2 * n).choose n : ℝ) ≤ (4 : ℝ) ^ n := by
        have hc : (2 * n).choose n ≤ 2 ^ (2 * n) :=
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_range.mpr (by omega))).trans_eq (Nat.sum_range_choose (2 * n))
        calc ((2 * n).choose n : ℝ) ≤ (2 ^ (2 * n) : ℕ) := by exact_mod_cast hc
          _ = (4 : ℝ) ^ n := by push_cast; rw [pow_mul]; norm_num
      have hfacR : ((2 * n)! : ℝ) = ((2 * n).choose n : ℝ) * (n ! : ℝ) ^ 2 := by
        have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
        rw [show 2 * n - n = n by omega, mul_assoc] at this
        exact_mod_cast (by simpa [sq] using this.symm)
      rw [hsq, div_le_div_iff₀ (by positivity) (by positivity), hfacR]
      calc z ^ n * (((2 * n).choose n : ℝ) * (n ! : ℝ) ^ 2)
          ≤ z ^ n * ((4 : ℝ) ^ n * (n ! : ℝ) ^ 2) := by gcongr
        _ = (4 : ℝ) ^ n * z ^ n * (n ! : ℝ) ^ 2 := by ring
  have hse : Summable (fun n : ℕ ↦ (2 * √z) ^ (2 * n) / ((2 * n)! : ℝ)) :=
    hsum_e.summable.comp_injective fun _ _ h ↦ Nat.mul_left_cancel two_pos h
  calc (Complex.hypergeometric0F1 (1 : ℂ) (z : ℂ)).re
      = ∑' n : ℕ, z ^ n / (n ! : ℝ) ^ 2 := hsum_f.tsum_eq.symm
    _ ≤ ∑' n : ℕ, (2 * √z) ^ (2 * n) / ((2 * n)! : ℝ) := hsum_f.summable.tsum_le_tsum hle_even hse
    _ ≤ ∑' m : ℕ, (2 * √z) ^ m / (m ! : ℝ) :=
        hse.tsum_le_tsum_of_inj (fun n ↦ 2 * n) (fun _ _ h ↦ Nat.mul_left_cancel two_pos h)
          (fun m _ ↦ by positivity) (fun n ↦ le_rfl) hsum_e.summable
    _ = Real.exp (2 * √z) := hsum_e.tsum_eq

private lemma continuous_hypergeometric0F1_one :
    Continuous (Complex.hypergeometric0F1 (1 : ℂ)) :=
  continuousOn_univ.mp (Complex.analyticOnNhd_hypergeometric0F1 fun n hn ↦ by
    have hre := congrArg Complex.re hn; simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]).continuousOn

/-- Joint Borel measurability of `(t, x) ↦ besselExpCondPDFReal c w t x`. -/
@[fun_prop]
theorem measurable_uncurry_besselExpCondPDFReal (c w : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ besselExpCondPDFReal c w p.1 p.2 := by
  have hcont : Continuous fun p : ℝ × ℝ ↦ (1 / w) * Real.exp (-c * p.1 - p.2 / w) *
      (Complex.hypergeometric0F1 (1 : ℂ) ((c * p.1 * p.2 / w : ℝ) : ℂ)).re :=
    Continuous.mul (by fun_prop) (Complex.continuous_re.comp
      (continuous_hypergeometric0F1_one.comp (Complex.continuous_ofReal.comp (by fun_prop))))
  have heq : (fun p : ℝ × ℝ ↦ besselExpCondPDFReal c w p.1 p.2) = fun p : ℝ × ℝ ↦
      if p.2 ∈ Set.Ici (0 : ℝ) then (1 / w) * Real.exp (-c * p.1 - p.2 / w) *
        (Complex.hypergeometric0F1 (1 : ℂ) ((c * p.1 * p.2 / w : ℝ) : ℂ)).re else 0 := by
    ext p; simp [besselExpCondPDFReal_def]
  rw [heq]; exact Measurable.ite (measurableSet_Ici.preimage measurable_snd) hcont.measurable
    measurable_const

/-- Borel measurability of `x ↦ besselExpCondPDFReal c w t x`. -/
@[fun_prop]
theorem measurable_besselExpCondPDFReal (c w t : ℝ) : Measurable (besselExpCondPDFReal c w t) :=
  (measurable_uncurry_besselExpCondPDFReal c w).comp (measurable_const.prodMk measurable_id)

/-- Nonnegativity of `besselExpCondPDFReal c w t x` when `0 < w`, `0 ≤ c`, and `0 ≤ t`. -/
theorem besselExpCondPDFReal_nonneg {c w t : ℝ} (hw : 0 < w) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (x : ℝ) : 0 ≤ besselExpCondPDFReal c w t x := by
  by_cases hx : 0 ≤ x
  · rw [besselExpCondPDFReal_of_nonneg c w t hx]
    have := zero_le_one.trans (one_le_hypergeometric0F1_one (by positivity : 0 ≤ c * t * x / w))
    positivity
  · rw [besselExpCondPDFReal_of_neg c w t (not_le.mp hx)]

/-- Strict positivity of `besselExpCondPDFReal c w t x` when `0 < w`, `0 ≤ c`, `0 ≤ t`, and
`0 ≤ x`. -/
theorem besselExpCondPDFReal_pos {c w t x : ℝ} (hw : 0 < w) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hx : 0 ≤ x) : 0 < besselExpCondPDFReal c w t x := by
  rw [besselExpCondPDFReal_of_nonneg c w t hx]
  have hhg : 0 < (Complex.hypergeometric0F1 (1 : ℂ) ((c * t * x / w : ℝ) : ℂ)).re :=
    zero_lt_one.trans_le (one_le_hypergeometric0F1_one
      (div_nonneg (mul_nonneg (mul_nonneg hc ht) hx) hw.le))
  positivity

/-- Sub-exponential growth bound in `t` for `besselExpCondPDFReal c w t x`: for any `ε > 0`,
`besselExpCondPDFReal c w t x ≤ (w⁻¹ * exp (c * x / (w * ε))) * exp (ε * t)`. -/
theorem besselExpCondPDFReal_le_exp_mul {c w t x ε : ℝ} (hw : 0 < w) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hε : 0 < ε) :
    besselExpCondPDFReal c w t x ≤ (w⁻¹ * Real.exp (c * x / (w * ε))) * Real.exp (ε * t) := by
  let A : ℝ := c * x / w
  have hA : 0 ≤ A := div_nonneg (mul_nonneg hc hx) hw.le
  rw [besselExpCondPDFReal_of_nonneg c w t hx]
  have hexp_le : Real.exp (-c * t - x / w) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [mul_nonneg hc ht, div_nonneg hx hw.le])
  have hamgm : 2 * √(A * t) ≤ ε * t + A / ε := by
    have h1 : √(ε * t) * √(A / ε) = √(A * t) := by
      rw [← Real.sqrt_mul (mul_nonneg hε.le ht)]; congr 1; field_simp [hε.ne']
    nlinarith [sq_nonneg (√(ε * t) - √(A / ε)),
      Real.mul_self_sqrt (mul_nonneg hε.le ht), Real.mul_self_sqrt (div_nonneg hA hε.le), h1]
  have hhg_le : (Complex.hypergeometric0F1 (1 : ℂ) ((c * t * x / w : ℝ) : ℂ)).re ≤
      Real.exp (A / ε) * Real.exp (ε * t) := by
    rw [show c * t * x / w = A * t by dsimp only [A]; ring, ← Real.exp_add, add_comm]
    exact (hypergeometric0F1_one_le_exp_two_mul_sqrt (mul_nonneg hA ht)).trans
      (Real.exp_le_exp.mpr hamgm)
  have hhg_nn : 0 ≤ (Complex.hypergeometric0F1 (1 : ℂ) ((c * t * x / w : ℝ) : ℂ)).re :=
    zero_le_one.trans (one_le_hypergeometric0F1_one
      (div_nonneg (mul_nonneg (mul_nonneg hc ht) hx) hw.le))
  calc (1 / w) * Real.exp (-c * t - x / w) *
        (Complex.hypergeometric0F1 (1 : ℂ) ((c * t * x / w : ℝ) : ℂ)).re
      ≤ (1 / w) * 1 * (Real.exp (A / ε) * Real.exp (ε * t)) := by gcongr
    _ = (w⁻¹ * Real.exp (c * x / (w * ε))) * Real.exp (ε * t) := by
        dsimp only [A]; rw [div_div, one_div, mul_one]; ring

/-- Scaling identity under `x ↦ a * x ^ 2` for `0 < a` and `0 < w`. -/
theorem besselExpCondPDFReal_scale {a w c t x : ℝ} (ha : 0 < a) (hw : 0 < w) :
    (2 * a * x) * besselExpCondPDFReal c (a * w) t (a * x ^ 2) =
      (2 * x) * besselExpCondPDFReal c w t (x ^ 2) := by
  rw [besselExpCondPDFReal_of_nonneg c (a * w) t (mul_nonneg ha.le (sq_nonneg x)),
    besselExpCondPDFReal_of_nonneg c w t (sq_nonneg x),
    show -c * t - a * x ^ 2 / (a * w) = -c * t - x ^ 2 / w by
      congr 1; exact mul_div_mul_left (x ^ 2) w ha.ne',
    show c * t * (a * x ^ 2) / (a * w) = c * t * x ^ 2 / w by field_simp [ha.ne', hw.ne']]
  field_simp [ha.ne', hw.ne']

end DefinitionAndBounds

/-! ### 2. Normalization, Moments, MGF, and Marginal Exponential Integral -/

section Integrals

private lemma integrableOn_pow_mul_exp_neg_mul_Ioi (n : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-(r * x))) (Set.Ioi 0) :=
  IntegrableOn.congr_fun (((TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr
    (fun x : ℝ ↦ x ^ n)).mp (TauCeti.Probability.integrable_pow_expMeasure hr n)).const_mul r⁻¹)
    (fun x _ ↦ by simp only [smul_eq_mul]; field_simp [hr.ne']) measurableSet_Ioi

private lemma integral_pow_mul_exp_neg_mul_Ioi (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-(r * x)) = (n ! : ℝ) / r ^ (n + 1) := by
  have h := TauCeti.Probability.integral_pow_expMeasure hr n
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr] at h
  simp only [smul_eq_mul] at h
  have h1 : r * ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-(r * x)) = (n ! : ℝ) / r ^ n := by
    rw [← integral_const_mul, ← h]; exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
  rw [eq_div_iff (pow_ne_zero (n + 1) hr.ne')]
  calc (∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-(r * x))) * r ^ (n + 1)
      = (r * ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-(r * x))) * r ^ n := by
          rw [pow_succ]; ring
    _ = (n ! : ℝ) := by rw [h1, div_mul_cancel₀ _ (pow_ne_zero n hr.ne')]

private lemma lintegral_Ioi_eq_lintegral_of_neg_eq_zero {f : ℝ → ℝ≥0∞}
    (hneg : ∀ x < 0, f x = 0) : ∫⁻ x : ℝ, f x = ∫⁻ x in Set.Ioi (0 : ℝ), f x := by
  have hzero : ∫⁻ x in (Set.Ici (0 : ℝ))ᶜ, f x = 0 :=
    (setLIntegral_congr_fun measurableSet_Ici.compl fun x hx ↦ hneg x (not_le.mp hx)).trans
      (by simp)
  rw [← lintegral_add_compl (μ := volume) f (measurableSet_Ici (a := (0 : ℝ))), hzero, add_zero,
    setLIntegral_congr Ioi_ae_eq_Ici.symm]

private lemma lintegral_Ioi_ofReal_const_mul_pow_exp_neg (n : ℕ) {a r : ℝ} (ha : 0 ≤ a)
    (hr : 0 < r) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (a * (t ^ n * Real.exp (-(r * t)))) =
      ENNReal.ofReal (a * ((n ! : ℝ) / r ^ (n + 1))) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t : ℝ ↦ a * (t ^ n * Real.exp (-(r * t))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_pow_mul_exp_neg_mul_Ioi n hr).const_mul a) hnn,
    integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi n hr]

private lemma lintegral_Ioi_const_mul_pow_exp_hypergeometric0F1_one (m : ℕ)
    {C r A : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (hA : 0 ≤ A)
    {g : ℕ → ℝ} {S : ℝ} (hgnn : ∀ n, 0 ≤ g n) (hsum : HasSum g S)
    (hterm : ∀ n : ℕ, C * ((A ^ n / (n ! : ℝ) ^ 2) * (((m + n)! : ℝ) / r ^ (m + n + 1))) = g n) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal C * ENNReal.ofReal (t ^ m * Real.exp (-(r * t)) *
        (Complex.hypergeometric0F1 (1 : ℂ) ((A * t : ℝ) : ℂ)).re) = ENNReal.ofReal S := by
  let term : ℕ → ℝ → ℝ := fun n x ↦ (A ^ n / (n ! : ℝ) ^ 2) * (x ^ (m + n) * Real.exp (-(r * x)))
  have hterm_eq : ∀ x ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (x ^ m * Real.exp (-(r * x)) *
        (Complex.hypergeometric0F1 (1 : ℂ) ((A * x : ℝ) : ℂ)).re) =
      ∑' n : ℕ, ENNReal.ofReal (term n x) := fun x hx ↦ by
    have hsum_x : HasSum (fun n : ℕ ↦ term n x) (x ^ m * Real.exp (-(r * x)) *
        (Complex.hypergeometric0F1 (1 : ℂ) ((A * x : ℝ) : ℂ)).re) :=
      ((hasSum_hypergeometric0F1_one (A * x)).mul_left _).congr_fun fun n ↦ by
        dsimp only [term]; rw [mul_pow, pow_add]; ring
    have hx0 : 0 ≤ x := le_of_lt hx
    rw [← hsum_x.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by dsimp [term]; positivity) hsum_x.summable]
  have hm : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ m * Real.exp (-(r * t)) *
      (Complex.hypergeometric0F1 (1 : ℂ) ((A * t : ℝ) : ℂ)).re) :=
    (Measurable.mul (by fun_prop) (Complex.continuous_re.comp
      (continuous_hypergeometric0F1_one.comp (Complex.continuous_ofReal.comp
        (by fun_prop)))).measurable).ennreal_ofReal
  rw [lintegral_const_mul _ hm, setLIntegral_congr_fun measurableSet_Ioi hterm_eq,
    lintegral_tsum fun n ↦ (by dsimp only [term]; fun_prop : Measurable _).aemeasurable,
    ← ENNReal.tsum_mul_left]
  refine (tsum_congr fun n ↦ ?_).trans
    (by rw [← ENNReal.ofReal_tsum_of_nonneg hgnn hsum.summable, hsum.tsum_eq])
  rw [lintegral_Ioi_ofReal_const_mul_pow_exp_neg (m + n) (by positivity) hr,
    ← ENNReal.ofReal_mul hC, hterm n]

private lemma integrable_and_integral_eq_of_lintegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hm : Measurable f) (hnn : ∀ x, 0 ≤ f x) {r : ℝ} (hr : 0 ≤ r)
    (hlint : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ENNReal.ofReal r) :
    Integrable f μ ∧ ∫ x, f x ∂μ = r := by
  have hint : Integrable f μ := ⟨hm.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_norm, show (fun x ↦ ENNReal.ofReal ‖f x‖) =
      fun x ↦ ENNReal.ofReal (f x) from funext fun x ↦ by rw [Real.norm_of_nonneg (hnn x)], hlint]
    exact ENNReal.ofReal_lt_top⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)
  rw [hlint] at hof; exact ⟨hint, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn) hr).mp hof⟩

/-- Conditional moment-generating Lebesgue integral of `besselExpCondPDFReal`. -/
theorem lintegral_exp_mul_besselExpCondPDFReal {c w t s : ℝ} (hw : 0 < w) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (hs : s < w⁻¹) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (s * x) * besselExpCondPDFReal c w t x) =
      ENNReal.ofReal ((1 - s * w)⁻¹ * Real.exp (s * w * c * t / (1 - s * w))) := by
  have hr : 0 < w⁻¹ - s := sub_pos.mpr hs
  have h1sw : 0 < 1 - s * w := by
    calc 0 < w * (w⁻¹ - s) := mul_pos hw hr
      _ = 1 - s * w := by field_simp [hw.ne']
  let C : ℝ := (1 / w) * Real.exp (-c * t)
  have hcongr : ∀ x ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (s * x) * besselExpCondPDFReal c w t x) = ENNReal.ofReal C *
        ENNReal.ofReal (x ^ 0 * Real.exp (-((w⁻¹ - s) * x)) *
          (Complex.hypergeometric0F1 (1 : ℂ) (((c * t / w) * x : ℝ) : ℂ)).re) := fun x hx ↦ by
    rw [besselExpCondPDFReal_of_nonneg c w t (le_of_lt hx), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp only [C]
    have hexp : Real.exp (s * x) * Real.exp (-c * t - x / w) =
        Real.exp (-c * t) * Real.exp (-((w⁻¹ - s) * x)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [pow_zero, one_mul, show c * t * x / w = (c * t / w) * x by ring,
      show Real.exp (s * x) * ((1 / w) * Real.exp (-c * t - x / w) *
        (Complex.hypergeometric0F1 (1 : ℂ) (((c * t / w) * x : ℝ) : ℂ)).re) =
        (1 / w) * (Real.exp (s * x) * Real.exp (-c * t - x / w)) *
          (Complex.hypergeometric0F1 (1 : ℂ) (((c * t / w) * x : ℝ) : ℂ)).re by ring, hexp]
    ring
  have hsum_res : HasSum (fun n : ℕ ↦
      (1 - s * w)⁻¹ * Real.exp (-c * t) * ((c * t / (1 - s * w)) ^ n / (n ! : ℝ)))
      ((1 - s * w)⁻¹ * Real.exp (s * w * c * t / (1 - s * w))) := by
    have heq : (1 - s * w)⁻¹ * Real.exp (-c * t) * Real.exp (c * t / (1 - s * w)) =
        (1 - s * w)⁻¹ * Real.exp (s * w * c * t / (1 - s * w)) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp [h1sw.ne']; ring
    exact heq ▸ ((Real.exp_eq_exp_ℝ ▸
      NormedSpace.expSeries_div_hasSum_exp (c * t / (1 - s * w))).mul_left _)
  rw [lintegral_Ioi_eq_lintegral_of_neg_eq_zero (fun x hx ↦ by
      simp [besselExpCondPDFReal_of_neg c w t hx]), setLIntegral_congr_fun measurableSet_Ioi hcongr]
  refine lintegral_Ioi_const_mul_pow_exp_hypergeometric0F1_one 0 (by positivity) hr (by positivity)
    (fun _ ↦ by positivity) hsum_res fun n ↦ ?_
  dsimp only [C]; have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [show w⁻¹ - s = (1 - s * w) / w by field_simp [hw.ne']]
  simp only [zero_add, div_pow, pow_succ]; field_simp [hw.ne', h1sw.ne', hfac]

/-- Total Lebesgue integral of `ENNReal.ofReal (besselExpCondPDFReal c w t x)` is `1` when
`0 < w`, `0 ≤ c`, and `0 ≤ t`. -/
theorem lintegral_besselExpCondPDFReal_eq_one {c w t : ℝ} (hw : 0 < w) (hc : 0 ≤ c)
    (ht : 0 ≤ t) : ∫⁻ x : ℝ, ENNReal.ofReal (besselExpCondPDFReal c w t x) = 1 := by
  simpa using lintegral_exp_mul_besselExpCondPDFReal hw hc ht (s := 0) (inv_pos.mpr hw)

/-- Total Bochner integral of `besselExpCondPDFReal c w t` is `1` when `0 < w`, `0 ≤ c`, and
`0 ≤ t`. -/
theorem integral_besselExpCondPDFReal_eq_one {c w t : ℝ} (hw : 0 < w) (hc : 0 ≤ c)
    (ht : 0 ≤ t) : ∫ x : ℝ, besselExpCondPDFReal c w t x = 1 :=
  (integrable_and_integral_eq_of_lintegral (measurable_besselExpCondPDFReal c w t)
    (besselExpCondPDFReal_nonneg hw hc ht) zero_le_one
    (by rw [lintegral_besselExpCondPDFReal_eq_one hw hc ht, ENNReal.ofReal_one])).2

/-- Conditional first-moment Lebesgue integral of `besselExpCondPDFReal`. -/
theorem lintegral_mul_besselExpCondPDFReal {c w t : ℝ} (hw : 0 < w) (hc : 0 ≤ c)
    (ht : 0 ≤ t) :
    ∫⁻ x : ℝ, ENNReal.ofReal (x * besselExpCondPDFReal c w t x) =
      ENNReal.ofReal (w * (1 + c * t)) := by
  let C : ℝ := (1 / w) * Real.exp (-c * t)
  have hcongr : ∀ x ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (x * besselExpCondPDFReal c w t x) = ENNReal.ofReal C *
        ENNReal.ofReal (x ^ 1 * Real.exp (-(w⁻¹ * x)) *
          (Complex.hypergeometric0F1 (1 : ℂ) (((c * t / w) * x : ℝ) : ℂ)).re) := fun x hx ↦ by
    rw [besselExpCondPDFReal_of_nonneg c w t (le_of_lt hx), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp only [C]
    rw [pow_one, show c * t * x / w = (c * t / w) * x by ring,
      show Real.exp (-c * t - x / w) = Real.exp (-c * t) * Real.exp (-(w⁻¹ * x)) by
        rw [← Real.exp_add]; congr 1; ring]; ring
  have hsum_exp : HasSum (fun n : ℕ ↦ (c * t) ^ n / (n ! : ℝ)) (Real.exp (c * t)) :=
    Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp (c * t)
  have hsum_n_exp : HasSum (fun n : ℕ ↦ (n : ℝ) * (c * t) ^ n / (n ! : ℝ))
      (c * t * Real.exp (c * t)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, zero_div, sub_zero]
    refine (hsum_exp.mul_left (c * t)).congr_fun fun m ↦ ?_
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]
  have hsum_res : HasSum (fun n : ℕ ↦
      w * Real.exp (-c * t) * (((n : ℝ) + 1) * (c * t) ^ n / (n ! : ℝ))) (w * (1 + c * t)) := by
    have heq : w * Real.exp (-c * t) * ((1 + c * t) * Real.exp (c * t)) = w * (1 + c * t) := by
      rw [mul_left_comm (w * Real.exp (-c * t)), mul_assoc, ← Real.exp_add]; simp; ring
    exact heq ▸ (((show c * t * Real.exp (c * t) + Real.exp (c * t) =
      (1 + c * t) * Real.exp (c * t) by ring) ▸ hsum_n_exp.add hsum_exp).congr_fun
      fun n ↦ by ring).mul_left (w * Real.exp (-c * t))
  rw [lintegral_Ioi_eq_lintegral_of_neg_eq_zero (fun x hx ↦ by
      simp [besselExpCondPDFReal_of_neg c w t hx]), setLIntegral_congr_fun measurableSet_Ioi hcongr]
  refine lintegral_Ioi_const_mul_pow_exp_hypergeometric0F1_one 1 (by positivity) (inv_pos.mpr hw)
    (by positivity) (fun _ ↦ by positivity) hsum_res fun n ↦ ?_
  dsimp only [C]; have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [add_comm 1 n, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, div_pow, inv_pow,
    show n + 1 + 1 = n + 2 by ring, pow_add]; field_simp [hw.ne', hfac]

/-- Conditional first moment of `besselExpCondPDFReal`: for `0 < w`, `0 ≤ c`, and `0 ≤ t`,
`∫ x, x * besselExpCondPDFReal c w t x = w * (1 + c * t)`. -/
theorem integral_mul_besselExpCondPDFReal {c w t : ℝ} (hw : 0 < w) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    ∫ x : ℝ, x * besselExpCondPDFReal c w t x = w * (1 + c * t) :=
  (integrable_and_integral_eq_of_lintegral
    (by fun_prop : Measurable fun x : ℝ ↦ x * besselExpCondPDFReal c w t x)
    (fun x ↦ by
      by_cases hx : 0 ≤ x
      · exact mul_nonneg hx (besselExpCondPDFReal_nonneg hw hc ht x)
      · rw [besselExpCondPDFReal_of_neg c w t (not_le.mp hx), mul_zero])
    (by positivity) (lintegral_mul_besselExpCondPDFReal hw hc ht)).2

/-- Mixing `besselExpCondPDFReal` over `t ~ Exp(1)` produces the marginal `exponentialPDF μ⁻¹ u`.
-/
theorem lintegral_exp_neg_mul_besselExpCondPDFReal {μ l u : ℝ} (hμ : 0 < μ) (hl : |l| < 1)
    (hu : 0 ≤ u) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t) *
        besselExpCondPDFReal (l ^ 2 / (1 - l ^ 2)) (μ * (1 - l ^ 2)) t u) =
      exponentialPDF μ⁻¹ u := by
  have h1l : 0 < 1 - l ^ 2 := by rw [← sq_abs l]; nlinarith [abs_nonneg l]
  let q := 1 - l ^ 2
  let c := l ^ 2 / q; let w := μ * q; let C := (1 / w) * Real.exp (-u / w)
  have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-t) * besselExpCondPDFReal c w t u) = ENNReal.ofReal C *
        ENNReal.ofReal (t ^ 0 * Real.exp (-(q⁻¹ * t)) *
          (Complex.hypergeometric0F1 (1 : ℂ) (((c * u / w) * t : ℝ) : ℂ)).re) := fun t _ ↦ by
    rw [besselExpCondPDFReal_of_nonneg c w t hu, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp only [C]
    have htc : -t - c * t = -(q⁻¹ * t) := by dsimp only [c, q]; field_simp [h1l.ne']; ring
    have hexp : Real.exp (-t) * Real.exp (-c * t - u / w) =
        Real.exp (-u / w) * Real.exp (-(q⁻¹ * t)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← htc]; congr 1; ring
    rw [pow_zero, one_mul, show c * t * u / w = (c * u / w) * t by ring,
      show Real.exp (-t) * ((1 / w) * Real.exp (-c * t - u / w) *
        (Complex.hypergeometric0F1 (1 : ℂ) (((c * u / w) * t : ℝ) : ℂ)).re) =
        (1 / w) * (Real.exp (-t) * Real.exp (-c * t - u / w)) *
          (Complex.hypergeometric0F1 (1 : ℂ) (((c * u / w) * t : ℝ) : ℂ)).re by ring, hexp]
    ring
  have hsum_res : HasSum (fun n : ℕ ↦ μ⁻¹ * Real.exp (-u / w) * ((l ^ 2 * u / w) ^ n / (n ! : ℝ)))
      (μ⁻¹ * Real.exp (-(μ⁻¹ * u))) := by
    have heq : μ⁻¹ * Real.exp (-u / w) * Real.exp (l ^ 2 * u / w) =
        μ⁻¹ * Real.exp (-(μ⁻¹ * u)) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [w, q]; field_simp [hμ.ne', h1l.ne']; ring
    exact heq ▸ ((Real.exp_eq_exp_ℝ ▸
      NormedSpace.expSeries_div_hasSum_exp (l ^ 2 * u / w)).mul_left _)
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
  refine (lintegral_Ioi_const_mul_pow_exp_hypergeometric0F1_one 0 (by positivity) (inv_pos.mpr h1l)
    (by positivity) (fun _ ↦ by positivity) hsum_res fun n ↦ ?_).trans
    (by rw [exponentialPDF_eq, ite_eq_left hu])
  dsimp only [C, c, w, q]; have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  simp only [zero_add, inv_pow, pow_succ', div_pow, mul_pow]; field_simp [hμ.ne', h1l.ne', hfac]

end Integrals

end ProbabilityTheory
