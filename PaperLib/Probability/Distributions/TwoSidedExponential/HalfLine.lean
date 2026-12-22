/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Distributions.TwoSidedExponential.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Two-Sided Exponential Family: Half-Line Moment Identities and `L_p` API

Definitional unfolding APIs for `twoSidedExpNormFactor`, `normTwoSidedExpAbsPDFReal`,
`measureLpNorm`, and `expLpConst`, half-line `(0, ∞)` moment representation of `|bar E_t|^p`,
unit-`L₁` and unit-mass identities on `(0, ∞)`, and continuity of `q ↦ ‖bar E_t‖_q` in the
moment exponent `q > 0`.

## Main declarations

- `ProbabilityTheory.twoSidedExpNormFactor_def`, `ProbabilityTheory.measureLpNorm_def`,
  `ProbabilityTheory.measureLpNorm_of_ne_zero`, `ProbabilityTheory.measureLpNorm_zero`,
  `ProbabilityTheory.expLpConst_def`, `ProbabilityTheory.expLpConst_of_ne_zero`,
  `ProbabilityTheory.expLpConst_pos`: definitional and positivity APIs.
- `ProbabilityTheory.measurable_normTwoSidedExpAbsPDFReal`,
  `ProbabilityTheory.integrableOn_normTwoSidedExpAbsPDFReal_mul_rpow_Ioi`,
  `ProbabilityTheory.integral_Ioi_normTwoSidedExpAbsPDFReal_mul_rpow`: half-line `(0, ∞)`
  representation `∫ x in Ioi 0, f_t(x) * x ^ p = E|bar E_t|^p` for `-1 < p`.
- `ProbabilityTheory.integral_Ioi_normTwoSidedExpAbsPDFReal_eq_one`,
  `ProbabilityTheory.integral_Ioi_mul_normTwoSidedExpAbsPDFReal_eq_one`: unit mass and unit first
  moment of `f_t` on `(0, ∞)`.
- `ProbabilityTheory.measureLpNorm_normTwoSidedExpMeasure_one_one`,
  `ProbabilityTheory.measureLpNorm_normTwoSidedExpMeasure_one_two`,
  `ProbabilityTheory.measureLpNorm_normTwoSidedExpMeasure_one_three`: explicit reference values
  at `t = 1` for `p = 1, 2, 3`.
- `ProbabilityTheory.continuousOn_integral_abs_rpow_normTwoSidedExpMeasure_exp`,
  `ProbabilityTheory.continuousOn_measureLpNorm_normTwoSidedExpMeasure_exp`: continuity of
  `q ↦ E|bar E_t|^q` and `q ↦ ‖bar E_t‖_q` on compact positive intervals `[a, b]`.

## References

* James Melbourne, Michael Roysdon, Colin Tang, Tomasz Tkocz, *From simplex slicing to sharp
  reverse Hölder inequalities*, arXiv:2505.00944 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-- Definitional unfolding identity for `twoSidedExpNormFactor`. -/
theorem twoSidedExpNormFactor_def (t : ℝ) :
    twoSidedExpNormFactor t = 2 * Real.exp (t - 1) / (1 + t) := rfl

/-- Definitional unfolding identity for `normTwoSidedExpAbsPDFReal`. -/
theorem normTwoSidedExpAbsPDFReal_def (t x : ℝ) :
    normTwoSidedExpAbsPDFReal t x =
      if 0 ≤ x then
        twoSidedExpNormFactor t *
          (twoSidedExpPDFReal 1 t (twoSidedExpNormFactor t * x) +
            twoSidedExpPDFReal 1 t (-(twoSidedExpNormFactor t * x)))
      else 0 := rfl

/-- Definitional unfolding identity for `measureLpNorm`. -/
theorem measureLpNorm_def (μ : Measure ℝ) (p : ℝ) :
    measureLpNorm μ p =
      if p = 0 then Real.exp (∫ x, Real.log |x| ∂μ) else (∫ x, |x| ^ p ∂μ) ^ (1 / p) := rfl

/-- Evaluation of `measureLpNorm μ p` for nonzero `p`. -/
theorem measureLpNorm_of_ne_zero (μ : Measure ℝ) {p : ℝ} (hp : p ≠ 0) :
    measureLpNorm μ p = (∫ x, |x| ^ p ∂μ) ^ (1 / p) :=
  ite_eq_right hp

/-- Evaluation of `measureLpNorm μ 0`. -/
@[simp]
theorem measureLpNorm_zero (μ : Measure ℝ) :
    measureLpNorm μ 0 = Real.exp (∫ x, Real.log |x| ∂μ) :=
  ite_eq_left rfl

/-- Definitional unfolding identity for `expLpConst`. -/
theorem expLpConst_def (p : ℝ) :
    expLpConst p =
      if p = 0 then Real.exp (-Real.eulerMascheroniConstant) else Real.Gamma (p + 1) ^ (1 / p) :=
  rfl

/-- Evaluation of `expLpConst p` for nonzero `p`. -/
theorem expLpConst_of_ne_zero {p : ℝ} (hp : p ≠ 0) :
    expLpConst p = Real.Gamma (p + 1) ^ (1 / p) :=
  ite_eq_right hp

/-- Evaluation of `expLpConst 0`. -/
@[simp]
theorem expLpConst_zero :
    expLpConst 0 = Real.exp (-Real.eulerMascheroniConstant) :=
  ite_eq_left rfl

/-- Positivity of `expLpConst p` for all `-1 < p`. -/
theorem expLpConst_pos {p : ℝ} (hp : -1 < p) : 0 < expLpConst p := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [Real.exp_pos]
  · rw [expLpConst_of_ne_zero hp0]
    exact Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by linarith)) _

/-- Measurability of `normTwoSidedExpAbsPDFReal t`. -/
@[fun_prop]
theorem measurable_normTwoSidedExpAbsPDFReal (t : ℝ) :
    Measurable (normTwoSidedExpAbsPDFReal t) := by
  have hfn : normTwoSidedExpAbsPDFReal t = fun x : ℝ ↦
      if 0 ≤ x then
        twoSidedExpNormFactor t *
          (twoSidedExpPDFReal 1 t (twoSidedExpNormFactor t * x) +
            twoSidedExpPDFReal 1 t (-(twoSidedExpNormFactor t * x)))
      else 0 := funext fun x ↦ normTwoSidedExpAbsPDFReal_def t x
  rw [hfn]
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

/-- For `t ∈ [0, 1]` and `-1 < p`, `x ↦ f_t(x) * x ^ p` is integrable on `(0, ∞)`. -/
theorem integrableOn_normTwoSidedExpAbsPDFReal_mul_rpow_Ioi {t p : ℝ}
    (ht : t ∈ Icc 0 1) (hp : -1 < p) :
    IntegrableOn (fun x : ℝ ↦ normTwoSidedExpAbsPDFReal t x * x ^ p) (Ioi 0) := by
  have hint : Integrable (fun x : ℝ ↦ |x| ^ p) (normTwoSidedExpMeasure t) :=
    integrable_abs_rpow_normTwoSidedExpMeasure ht hp
  have hint_map : Integrable (fun y : ℝ ↦ y ^ p) ((normTwoSidedExpMeasure t).map abs) :=
    (integrable_map_measure (continuous_id.measurable.pow_const p).aestronglyMeasurable
      (by fun_prop)).2 hint
  rw [map_abs_normTwoSidedExpMeasure_eq_withDensity ht.1,
    TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
      (measurable_normTwoSidedExpAbsPDFReal t).aemeasurable
      (ae_of_all _ (normTwoSidedExpAbsPDFReal_nonneg t))] at hint_map
  simpa [smul_eq_mul] using hint_map.integrableOn

/-- Half-line moment identity: for `t ∈ [0, 1]` and `-1 < p`,
`∫ x in Ioi 0, f_t(x) * x ^ p = E|bar E_t|^p`. -/
theorem integral_Ioi_normTwoSidedExpAbsPDFReal_mul_rpow {t p : ℝ}
    (ht : t ∈ Icc 0 1) (hp : -1 < p) :
    ∫ x in Ioi 0, normTwoSidedExpAbsPDFReal t x * x ^ p =
      ∫ x, |x| ^ p ∂normTwoSidedExpMeasure t := by
  have hint_all : Integrable (fun x : ℝ ↦ normTwoSidedExpAbsPDFReal t x * x ^ p) := by
    have hint := integrable_abs_rpow_normTwoSidedExpMeasure ht hp
    have hint_map : Integrable (fun y : ℝ ↦ y ^ p) ((normTwoSidedExpMeasure t).map abs) :=
      (integrable_map_measure (continuous_id.measurable.pow_const p).aestronglyMeasurable
        (by fun_prop)).2 hint
    rw [map_abs_normTwoSidedExpMeasure_eq_withDensity ht.1,
      TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
        (measurable_normTwoSidedExpAbsPDFReal t).aemeasurable
        (ae_of_all _ (normTwoSidedExpAbsPDFReal_nonneg t))] at hint_map
    simpa [smul_eq_mul] using hint_map
  have heq : ∫ x, |x| ^ p ∂normTwoSidedExpMeasure t =
      ∫ y, normTwoSidedExpAbsPDFReal t y * y ^ p := by
    rw [← integral_map (φ := abs) (f := fun y : ℝ ↦ y ^ p) (by fun_prop)
        (continuous_id.measurable.pow_const p).aestronglyMeasurable,
      map_abs_normTwoSidedExpMeasure_eq_withDensity ht.1,
      TauCeti.MeasureTheory.integral_withDensity_ofReal
        (measurable_normTwoSidedExpAbsPDFReal t).aemeasurable
        (ae_of_all _ (normTwoSidedExpAbsPDFReal_nonneg t))]
    simp [smul_eq_mul]
  rw [heq, ← integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hint_all, compl_Iic]
  have hIic : ∫ x in Iic (0 : ℝ), normTwoSidedExpAbsPDFReal t x * x ^ p = 0 := by
    rw [Measure.restrict_congr_set (Iio_ae_eq_Iic (μ := volume)).symm]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [normTwoSidedExpAbsPDFReal_of_neg (mem_Iio.mp hx), zero_mul]
  rw [hIic, zero_add]

/-- Normalization of `f_t`: `∫ x in Ioi 0, f_t(x) = 1` for `t ∈ [0, 1]`. -/
theorem integral_Ioi_normTwoSidedExpAbsPDFReal_eq_one {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∫ x in Ioi 0, normTwoSidedExpAbsPDFReal t x = 1 := by
  have h := integral_Ioi_normTwoSidedExpAbsPDFReal_mul_rpow (p := 0) ht (by norm_num)
  simpa using h

/-- First moment of `f_t`: `∫ x in Ioi 0, f_t(x) * x = 1` for `t ∈ [0, 1]`. -/
theorem integral_Ioi_mul_normTwoSidedExpAbsPDFReal_eq_one {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∫ x in Ioi 0, normTwoSidedExpAbsPDFReal t x * x = 1 := by
  have h := integral_Ioi_normTwoSidedExpAbsPDFReal_mul_rpow ht (by norm_num : (-1 : ℝ) < 1)
  simp only [Real.rpow_one] at h
  rw [h, integral_abs_normTwoSidedExpMeasure ht]

/-- `L₁` norm of `normTwoSidedExpMeasure 1` is `1`. -/
theorem measureLpNorm_normTwoSidedExpMeasure_one_one :
    measureLpNorm (normTwoSidedExpMeasure 1) 1 = 1 :=
  measureLpNorm_normTwoSidedExpMeasure_one_apply.1

/-- `L₂` norm of `normTwoSidedExpMeasure 1` is `√2`. -/
theorem measureLpNorm_normTwoSidedExpMeasure_one_two :
    measureLpNorm (normTwoSidedExpMeasure 1) 2 = √2 :=
  measureLpNorm_normTwoSidedExpMeasure_one_apply.2.1

/-- `L₃` norm of `normTwoSidedExpMeasure 1` is `6 ^ (1 / 3)`. -/
theorem measureLpNorm_normTwoSidedExpMeasure_one_three :
    measureLpNorm (normTwoSidedExpMeasure 1) 3 = (6 : ℝ) ^ (1 / 3 : ℝ) :=
  measureLpNorm_normTwoSidedExpMeasure_one_apply.2.2

/-- For `t ∈ [0, 1]` and `0 < a ≤ b`, the moment function `q ↦ E|bar E_t|^q` is continuous on
`[a, b]`. -/
theorem continuousOn_integral_abs_rpow_normTwoSidedExpMeasure_exp {t a b : ℝ}
    (ht : t ∈ Icc 0 1) (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun q : ℝ ↦ ∫ x, |x| ^ q ∂normTwoSidedExpMeasure t) (Icc a b) := by
  refine continuousOn_of_dominated (μ := normTwoSidedExpMeasure t)
    (bound := fun x : ℝ ↦ |x| ^ a + |x| ^ b) ?_ ?_ ?_ ?_
  · intro q _
    exact (continuous_abs.measurable.pow_const q).aestronglyMeasurable
  · intro q hq
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
    rcases le_total |x| 1 with hx1 | hx1
    · have hle : |x| ^ q ≤ |x| ^ a :=
        Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg x) hx1 ha.le hq.1
      linarith [Real.rpow_nonneg (abs_nonneg x) b]
    · have hle : |x| ^ q ≤ |x| ^ b := Real.rpow_le_rpow_of_exponent_le hx1 hq.2
      linarith [Real.rpow_nonneg (abs_nonneg x) a]
  · exact (integrable_abs_rpow_normTwoSidedExpMeasure ht (by linarith)).add
      (integrable_abs_rpow_normTwoSidedExpMeasure ht (by linarith))
  · refine ae_of_all _ fun x ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · refine (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc a b)).congr
        fun q hq ↦ ?_
      simp [Real.zero_rpow (by linarith [hq.1] : q ≠ 0)]
    · exact continuousOn_const.rpow continuousOn_id fun _ _ ↦ Or.inl (abs_pos.mpr hx).ne'

/-- For `t ∈ [0, 1]` and `0 < a ≤ b`, the `L_q` norm `q ↦ ‖bar E_t‖_q` is continuous on `[a, b]`. -/
theorem continuousOn_measureLpNorm_normTwoSidedExpMeasure_exp {t a b : ℝ}
    (ht : t ∈ Icc 0 1) (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun q : ℝ ↦ measureLpNorm (normTwoSidedExpMeasure t) q) (Icc a b) := by
  have hcongr : EqOn (fun q : ℝ ↦ measureLpNorm (normTwoSidedExpMeasure t) q)
      (fun q : ℝ ↦ (∫ x, |x| ^ q ∂normTwoSidedExpMeasure t) ^ (1 / q)) (Icc a b) :=
    fun q hq ↦ measureLpNorm_of_ne_zero _ (by linarith [hq.1])
  refine ContinuousOn.congr ?_ hcongr
  refine (continuousOn_integral_abs_rpow_normTwoSidedExpMeasure_exp ht ha hab).rpow
    (continuousOn_const.div continuousOn_id fun q hq ↦ by linarith [hq.1]) fun q hq ↦ ?_
  right
  exact div_pos one_pos (by linarith [hq.1])

end ProbabilityTheory

end
