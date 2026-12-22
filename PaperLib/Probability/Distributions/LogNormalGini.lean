module

public import PaperLib.Statistics.Survival.GiniMeanDiff
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.LogNormal.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.LogNormal.Scaling

/-!
# Gini Mean Difference and Gini Index of Log-Normal Distributions

This module establishes the exact closed-form Gini mean difference, relative Gini mean difference,
and Gini index for the log-normal distribution `TauCeti.Probability.logNormalMeasure m v`
(`m : ℝ`, `v : ℝ≥0`) under standard Lean axioms, unifying `ProbabilityTheory.giniMeanDiff` and
`ProbabilityTheory.giniIndex` with `TauCeti.Probability.logNormalMeasure` and the standard
Gaussian cumulative distribution function `Φ = cdf (gaussianReal 0 1)`.

For all `m : ℝ` and `v : ℝ≥0` (including the Dirac boundary `v = 0`),
$$\mathrm{GMD}(\mathrm{Lognormal}(m, v))
  = 2 e^{m + v / 2}\bigl(2\Phi(\sqrt{v / 2}) - 1\bigr)$$
and
$$\mathrm{G}(\mathrm{Lognormal}(m, v))
  = 2\Phi(\sqrt{v / 2}) - 1
  = \mathrm{erf}\bigl(\sqrt{v} / 2\bigr).$$
In particular, the log-normal Gini index is location-invariant in `m`, vanishes at `v = 0`, lies
in `[0, 1)` (and `(0, 1)` for `v ≠ 0`), and is strictly increasing in the log-variance `v`.

## Main declarations

- `ProbabilityTheory.giniMeanDiff_logNormalMeasure`,
  `ProbabilityTheory.giniMeanDiff_logNormalMeasure_zero_var`,
  `ProbabilityTheory.giniMeanDiff_logNormalMeasure_eq_erf`,
  `ProbabilityTheory.giniMeanDiff_logNormalMeasure_pos`: closed-form Gini mean difference for the
  log-normal distribution, Dirac boundary, error-function form, and strict positivity for `v ≠ 0`.
- `ProbabilityTheory.relGiniMeanDiff_logNormalMeasure`,
  `ProbabilityTheory.relGiniMeanDiff_logNormalMeasure_eq_erf`: closed-form relative Gini mean
  difference.
- `ProbabilityTheory.giniIndex_logNormalMeasure`,
  `ProbabilityTheory.giniIndex_logNormalMeasure_zero_var`,
  `ProbabilityTheory.giniIndex_logNormalMeasure_eq_erf`,
  `ProbabilityTheory.giniIndex_logNormalMeasure_nonneg`,
  `ProbabilityTheory.giniIndex_logNormalMeasure_lt_one`,
  `ProbabilityTheory.giniIndex_logNormalMeasure_pos`,
  `ProbabilityTheory.giniIndex_logNormalMeasure_strictMono_v`,
  `ProbabilityTheory.giniIndex_logNormalMeasure_location_invariant`: closed-form Gini index, range
  and boundary properties, strict monotonicity in `v`, and location invariance in `m`.
- `ProbabilityTheory.giniIndex_logNormalMeasure_witness`: non-vacuity witness at `m = 0`, `v = 2`.

## References

* Scott A. McKinley, Gary A. Hoover, *Inequality and Mobility in a Minimal Model for Evolving
  Income Distributions*, arXiv:2503.17375 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Private computation helpers for the centered log-normal GMD -/

private theorem giniMeanDiff_logNormalMeasure_eq_exp_mul (m : ℝ) (v : ℝ≥0) :
    giniMeanDiff (logNormalMeasure m v) = Real.exp m * giniMeanDiff (logNormalMeasure 0 v) := by
  have hmap :
      logNormalMeasure m v = (logNormalMeasure 0 v).map (fun x ↦ Real.exp m * x) := by
    rw [logNormalMeasure_map_const_mul (Real.exp_pos m) 0 v, Real.log_exp, zero_add]
  rw [hmap]
  exact giniMeanDiff_map_mul_left (logNormalMeasure 0 v) (Real.exp_pos m)

private theorem integral_gaussianReal_exp_mul_cdf {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, Real.exp x * cdf (gaussianReal 0 v) x ∂(gaussianReal 0 v) =
      Real.exp ((v : ℝ) / 2) * ∫ x, cdf (gaussianReal 0 v) x ∂(gaussianReal (v : ℝ) v) := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have hdens : ∀ x : ℝ,
      gaussianPDFReal 0 v x * Real.exp x =
        Real.exp ((v : ℝ) / 2) * gaussianPDFReal (v : ℝ) v x := by
    intro x
    simp only [gaussianPDFReal_def]
    rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
    congr 2
    field_simp
    ring
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [smul_eq_mul]
  calc
    gaussianPDFReal 0 v x * (Real.exp x * cdf (gaussianReal 0 v) x)
        = (gaussianPDFReal 0 v x * Real.exp x) * cdf (gaussianReal 0 v) x := by ring
    _ = (Real.exp ((v : ℝ) / 2) * gaussianPDFReal (v : ℝ) v x) *
          cdf (gaussianReal 0 v) x := by rw [hdens x]
    _ = Real.exp ((v : ℝ) / 2) * (gaussianPDFReal (v : ℝ) v x * cdf (gaussianReal 0 v) x) := by
          ring

private theorem integral_cdf_gaussianReal_zero_eq {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, cdf (gaussianReal 0 v) x ∂(gaussianReal (v : ℝ) v) =
      cdf (gaussianReal 0 1) (√((v : ℝ) / 2)) := by
  let μ : Measure ℝ := gaussianReal (v : ℝ) v
  let ν : Measure ℝ := gaussianReal 0 1
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsqrt_pos : 0 < √(v : ℝ) := Real.sqrt_pos.mpr hv_pos
  let E : Set (ℝ × ℝ) := {p | √(v : ℝ) * p.2 - p.1 ≤ 0}
  have hE_meas : MeasurableSet E :=
    measurableSet_le ((measurable_const.mul measurable_snd).sub measurable_fst) measurable_const
  have hint : Integrable (E.indicator (fun _ ↦ (1 : ℝ))) (μ.prod ν) :=
    (integrable_const (1 : ℝ)).indicator hE_meas
  have hinner : ∀ x : ℝ,
      cdf (gaussianReal 0 v) x =
        ∫ y, E.indicator (fun _ ↦ (1 : ℝ)) (x, y) ∂ν := by
    intro x
    rw [cdf_gaussianReal_eq_cdf_zero_one 0 hv x, sub_zero]
    change cdf ν (x / √(v : ℝ)) = _
    rw [cdf_eq_real, ← integral_indicator_one measurableSet_Iic]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hmem : y ∈ Set.Iic (x / √(v : ℝ)) ↔ (x, y) ∈ E := by
      simp only [E, Set.mem_Iic, Set.mem_ofPred_eq, sub_nonpos, le_div_iff₀' hsqrt_pos, mul_comm]
    simp only [Set.indicator_apply, Pi.one_apply, hmem]
  have hprob :
      ∫ x, cdf (gaussianReal 0 v) x ∂μ = (μ.prod ν).real E := by
    calc
      ∫ x, cdf (gaussianReal 0 v) x ∂μ
          = ∫ x, ∫ y, E.indicator (fun _ ↦ (1 : ℝ)) (x, y) ∂ν ∂μ := by
            refine integral_congr_ae (ae_of_all _ hinner)
      _ = ∫ p, E.indicator (fun _ ↦ (1 : ℝ)) p ∂(μ.prod ν) := (integral_prod _ hint).symm
      _ = (μ.prod ν).real E := integral_indicator_one hE_meas
  have hfst : HasLaw (Prod.fst : ℝ × ℝ → ℝ) μ (μ.prod ν) :=
    ⟨measurable_fst.aemeasurable, by simp⟩
  have hsnd : HasLaw (Prod.snd : ℝ × ℝ → ℝ) ν (μ.prod ν) :=
    ⟨measurable_snd.aemeasurable, by simp⟩
  have hX₁ : HasLaw (fun p : ℝ × ℝ ↦ -p.1) (gaussianReal (-(v : ℝ)) v) (μ.prod ν) :=
    gaussianReal_neg hfst
  have hX₂ : HasLaw (fun p : ℝ × ℝ ↦ √(v : ℝ) * p.2) (gaussianReal 0 v) (μ.prod ν) := by
    have hmul := gaussianReal_const_mul hsnd √(v : ℝ)
    have hv_eq : NNReal.mk (√(v : ℝ) ^ 2) (sq_nonneg _) * (1 : ℝ≥0) = v := by
      rw [mul_one]
      ext
      exact Real.sq_sqrt hv_pos.le
    rw [mul_zero, hv_eq] at hmul
    exact hmul
  have hindep :
      (fun p : ℝ × ℝ ↦ -p.1) ⟂ᵢ[μ.prod ν] (fun p : ℝ × ℝ ↦ √(v : ℝ) * p.2) :=
    indepFun_prod measurable_neg (measurable_const_mul √(v : ℝ))
  have hsum :
      (μ.prod ν).map (fun p : ℝ × ℝ ↦ -p.1 + √(v : ℝ) * p.2) =
        gaussianReal (-(v : ℝ)) (v + v) := by
    have hadd := gaussianReal_add_gaussianReal_of_indepFun hindep hX₁ hX₂
    simpa only [Pi.add_def, add_zero] using hadd
  have hpre : (fun p : ℝ × ℝ ↦ -p.1 + √(v : ℝ) * p.2) ⁻¹' Set.Iic 0 = E := by
    ext p
    simp only [E, Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
    constructor <;> intro hp <;> linarith
  have h2v : v + v ≠ 0 := by positivity
  have harg : (0 - -(v : ℝ)) / √((v + v : ℝ≥0) : ℝ) = √((v : ℝ) / 2) := by
    have hsqrt_v_ne : √(v : ℝ) ≠ 0 := hsqrt_pos.ne'
    have hsqrt_2_ne : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have h2 : ((v + v : ℝ≥0) : ℝ) = 2 * (v : ℝ) := by
      push_cast
      ring
    rw [sub_neg_eq_add, zero_add, h2, Real.sqrt_mul zero_le_two,
      Real.sqrt_div hv_pos.le 2, div_eq_div_iff (mul_ne_zero hsqrt_2_ne hsqrt_v_ne) hsqrt_2_ne]
    calc
      (v : ℝ) * √2 = (√(v : ℝ) * √(v : ℝ)) * √2 := by rw [Real.mul_self_sqrt hv_pos.le]
      _ = √(v : ℝ) * (√2 * √(v : ℝ)) := by ring
  rw [hprob, ← hpre, ← map_measureReal_apply (by fun_prop) measurableSet_Iic, hsum,
    ← cdf_eq_real, cdf_gaussianReal_eq_cdf_zero_one (-(v : ℝ)) h2v 0, harg]

private theorem giniMeanDiff_logNormalMeasure_zero_of_ne_zero {v : ℝ≥0} (hv : v ≠ 0) :
    giniMeanDiff (logNormalMeasure 0 v) =
      2 * Real.exp ((v : ℝ) / 2) * (2 * cdf (gaussianReal 0 1) (√((v : ℝ) / 2)) - 1) := by
  let γ : Measure ℝ := gaussianReal 0 v
  have : NullSingletonClass γ := nullSingletonClass_gaussianReal hv
  have hg :
      giniMeanDiff (logNormalMeasure 0 v) =
        ∫ p : ℝ × ℝ, |Real.exp p.1 - Real.exp p.2| ∂(γ.prod γ) := by
    rw [← integral_abs_sub_prod_self (logNormalMeasure 0 v), logNormalMeasure_map_exp,
      Measure.map_prod_map γ γ Real.measurable_exp Real.measurable_exp,
      integral_map (Real.measurable_exp.prodMap Real.measurable_exp).aemeasurable
        (by fun_prop)]
    simp only [Prod.map_fst, Prod.map_snd]
  have hexp : Integrable Real.exp γ := by
    simpa only [one_mul] using integrable_exp_mul_gaussianReal (μ := 0) (v := v) 1
  have hf₁ : Integrable (fun p : ℝ × ℝ ↦ Real.exp p.1) (γ.prod γ) := by
    have hmap : Integrable Real.exp ((γ.prod γ).map Prod.fst) := by
      simpa [Measure.map_fst_prod] using hexp
    exact (integrable_map_measure hmap.aestronglyMeasurable measurable_fst.aemeasurable).mp hmap
  have hf₂ : Integrable (fun p : ℝ × ℝ ↦ Real.exp p.2) (γ.prod γ) := by
    have hmap : Integrable Real.exp ((γ.prod γ).map Prod.snd) := by
      simpa [Measure.map_snd_prod] using hexp
    exact (integrable_map_measure hmap.aestronglyMeasurable measurable_snd.aemeasurable).mp hmap
  let S₁ : Set (ℝ × ℝ) := {p | p.2 < p.1}
  let S₂ : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hS₁ : MeasurableSet S₁ := measurableSet_lt measurable_snd measurable_fst
  have hS₂ : MeasurableSet S₂ := measurableSet_lt measurable_fst measurable_snd
  have hI₁ :
      Integrable (S₁.indicator (fun p : ℝ × ℝ ↦ Real.exp p.1 - Real.exp p.2)) (γ.prod γ) :=
    (hf₁.sub hf₂).indicator hS₁
  have hI₂ :
      Integrable (S₂.indicator (fun p : ℝ × ℝ ↦ Real.exp p.2 - Real.exp p.1)) (γ.prod γ) :=
    (hf₂.sub hf₁).indicator hS₂
  have hsplit : ∀ p : ℝ × ℝ,
      |Real.exp p.1 - Real.exp p.2| =
        S₁.indicator (fun p : ℝ × ℝ ↦ Real.exp p.1 - Real.exp p.2) p +
          S₂.indicator (fun p : ℝ × ℝ ↦ Real.exp p.2 - Real.exp p.1) p := by
    intro p
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · have hp₁ : p ∉ S₁ := not_lt.mpr h.le
      have hp₂ : p ∈ S₂ := h
      rw [Set.indicator_of_notMem hp₁, Set.indicator_of_mem hp₂, zero_add,
        abs_of_neg (sub_neg.mpr (Real.exp_lt_exp.mpr h)), neg_sub]
    · simp [S₁, S₂, h]
    · have hp₁ : p ∈ S₁ := h
      have hp₂ : p ∉ S₂ := not_lt.mpr h.le
      rw [Set.indicator_of_mem hp₁, Set.indicator_of_notMem hp₂, add_zero,
        abs_of_pos (sub_pos.mpr (Real.exp_lt_exp.mpr h))]
  have hswap :
      ∫ p : ℝ × ℝ, S₂.indicator (fun q ↦ Real.exp q.2 - Real.exp q.1) p ∂(γ.prod γ) =
        ∫ p : ℝ × ℝ, S₁.indicator (fun q ↦ Real.exp q.1 - Real.exp q.2) p ∂(γ.prod γ) := by
    rw [← integral_prod_swap
      (f := S₂.indicator (fun q : ℝ × ℝ ↦ Real.exp q.2 - Real.exp q.1)) (μ := γ) (ν := γ)]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    have hmem : p.swap ∈ S₂ ↔ p ∈ S₁ := Iff.rfl
    simp only [Set.indicator_apply, hmem, Prod.fst_swap, Prod.snd_swap]
  have hJ₁ : Integrable (S₁.indicator (fun p : ℝ × ℝ ↦ Real.exp p.1)) (γ.prod γ) :=
    hf₁.indicator hS₁
  have hJ₂ : Integrable (S₁.indicator (fun p : ℝ × ℝ ↦ Real.exp p.2)) (γ.prod γ) :=
    hf₂.indicator hS₁
  have hsub_ind :
      S₁.indicator (fun p : ℝ × ℝ ↦ Real.exp p.1 - Real.exp p.2) =
        fun p ↦ S₁.indicator (fun q ↦ Real.exp q.1) p -
          S₁.indicator (fun q ↦ Real.exp q.2) p := by
    ext p
    by_cases hp : p ∈ S₁ <;> simp [hp]
  have hterm₁ :
      ∫ p : ℝ × ℝ, S₁.indicator (fun q ↦ Real.exp q.1) p ∂(γ.prod γ) =
        ∫ x, Real.exp x * cdf γ x ∂γ := by
    rw [integral_prod _ hJ₁]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have heq : (fun y : ℝ ↦ S₁.indicator (fun q ↦ Real.exp q.1) (x, y)) =
        (Set.Iio x).indicator (fun _ ↦ Real.exp x) := by
      ext y
      simp [S₁, Set.indicator_apply]
    rw [heq, integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul,
      measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real, mul_comm]
  have hterm₂ :
      ∫ p : ℝ × ℝ, S₁.indicator (fun q ↦ Real.exp q.2) p ∂(γ.prod γ) =
        ∫ y, Real.exp y * (1 - cdf γ y) ∂γ := by
    rw [integral_prod_symm _ hJ₂]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have heq : (fun x : ℝ ↦ S₁.indicator (fun q ↦ Real.exp q.2) (x, y)) =
        (Set.Ioi y).indicator (fun _ ↦ Real.exp y) := by
      ext x
      simp [S₁, Set.indicator_apply]
    rw [heq, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul,
      ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real, mul_comm]
  have hcdf_int : Integrable (fun x : ℝ ↦ Real.exp x * cdf γ x) γ := by
    refine hexp.mono'
      (Real.measurable_exp.mul (monotone_cdf γ).measurable).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos x).le (cdf_nonneg γ x))]
    exact mul_le_of_le_one_right (Real.exp_pos x).le (cdf_le_one γ x)
  have hmean : ∫ x : ℝ, Real.exp x ∂γ = Real.exp ((v : ℝ) / 2) := by
    have hmgf := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) 1
    simpa [mgf, γ] using hmgf
  have hterm₂' :
      ∫ y, Real.exp y * (1 - cdf γ y) ∂γ =
        Real.exp ((v : ℝ) / 2) - ∫ x, Real.exp x * cdf γ x ∂γ := by
    have hrew : (fun y : ℝ ↦ Real.exp y * (1 - cdf γ y)) =
        fun y ↦ Real.exp y - Real.exp y * cdf γ y := by
      ext y
      ring
    rw [hrew, integral_sub hexp hcdf_int, hmean]
  calc
    giniMeanDiff (logNormalMeasure 0 v)
        = ∫ p : ℝ × ℝ,
            (S₁.indicator (fun p ↦ Real.exp p.1 - Real.exp p.2) p +
              S₂.indicator (fun p ↦ Real.exp p.2 - Real.exp p.1) p) ∂(γ.prod γ) := by
          rw [hg]
          exact integral_congr_ae (ae_of_all _ hsplit)
    _ = 2 * ∫ p : ℝ × ℝ, S₁.indicator (fun q ↦ Real.exp q.1 - Real.exp q.2) p ∂(γ.prod γ) := by
          rw [integral_add hI₁ hI₂, hswap, two_mul]
    _ = 2 * ((∫ p : ℝ × ℝ, S₁.indicator (fun q ↦ Real.exp q.1) p ∂(γ.prod γ)) -
          ∫ p : ℝ × ℝ, S₁.indicator (fun q ↦ Real.exp q.2) p ∂(γ.prod γ)) := by
          rw [hsub_ind, integral_sub hJ₁ hJ₂]
    _ = 2 * (2 * (∫ x, Real.exp x * cdf γ x ∂γ) - Real.exp ((v : ℝ) / 2)) := by
          rw [hterm₁, hterm₂, hterm₂']
          ring_nf
    _ = 2 * Real.exp ((v : ℝ) / 2) * (2 * cdf (gaussianReal 0 1) (√((v : ℝ) / 2)) - 1) := by
          rw [integral_gaussianReal_exp_mul_cdf hv, integral_cdf_gaussianReal_zero_eq hv]
          ring

/-! ### Closed-form Gini mean difference and Gini index for log-normal laws -/

/-- Closed-form Gini mean difference of `logNormalMeasure m v` for all `m : ℝ` and `v : ℝ≥0`
(including the Dirac boundary `v = 0`):
`giniMeanDiff (logNormalMeasure m v) = 2 * Real.exp (m + v / 2) * (2 * Φ(√(v / 2)) - 1)`. -/
theorem giniMeanDiff_logNormalMeasure (m : ℝ) (v : ℝ≥0) :
    giniMeanDiff (logNormalMeasure m v) =
      2 * Real.exp (m + (v : ℝ) / 2) *
        (2 * cdf (gaussianReal 0 1) (√((v : ℝ) / 2)) - 1) := by
  by_cases hv : v = 0
  · subst hv
    rw [logNormalMeasure_zero_var, giniMeanDiff_dirac]
    simp [cdf_gaussianReal_self 0 one_ne_zero]
  · rw [giniMeanDiff_logNormalMeasure_eq_exp_mul,
      giniMeanDiff_logNormalMeasure_zero_of_ne_zero hv,
      ← mul_assoc, ← mul_assoc, mul_comm (Real.exp m) 2, mul_assoc 2 (Real.exp m),
      ← Real.exp_add]

/-- At the singular boundary `v = 0`, the Gini mean difference of `logNormalMeasure m 0` vanishes.
-/
theorem giniMeanDiff_logNormalMeasure_zero_var (m : ℝ) :
    giniMeanDiff (logNormalMeasure m 0) = 0 := by
  rw [logNormalMeasure_zero_var, giniMeanDiff_dirac]

/-- Error-function form of the log-normal Gini mean difference:
`giniMeanDiff (logNormalMeasure m v) = 2 * Real.exp (m + v / 2) * TauCeti.Real.erf (√v / 2)`. -/
theorem giniMeanDiff_logNormalMeasure_eq_erf (m : ℝ) (v : ℝ≥0) :
    giniMeanDiff (logNormalMeasure m v) =
      2 * Real.exp (m + (v : ℝ) / 2) * TauCeti.Real.erf (√(v : ℝ) / 2) := by
  have hsqrt : √((v : ℝ) / 2) / √2 = √(v : ℝ) / 2 := by
    rw [Real.sqrt_div v.coe_nonneg 2, div_div, Real.mul_self_sqrt zero_le_two]
  rw [giniMeanDiff_logNormalMeasure m v, cdf_gaussianReal_zero_one, hsqrt]
  ring

/-- For nonzero log-variance `v ≠ 0`, the Gini mean difference of `logNormalMeasure m v` is
strictly positive. -/
theorem giniMeanDiff_logNormalMeasure_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    0 < giniMeanDiff (logNormalMeasure m v) := by
  rw [giniMeanDiff_logNormalMeasure_eq_erf]
  have hv_pos : (0 : ℝ) < √(v : ℝ) / 2 :=
    div_pos (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))) two_pos
  exact mul_pos (mul_pos two_pos (Real.exp_pos _)) (TauCeti.Real.erf_pos hv_pos)

/-- Closed-form Gini index of `logNormalMeasure m v` for all `m : ℝ` and `v : ℝ≥0`:
`giniIndex (logNormalMeasure m v) = 2 * cdf (gaussianReal 0 1) (√(v / 2)) - 1`. -/
theorem giniIndex_logNormalMeasure (m : ℝ) (v : ℝ≥0) :
    giniIndex (logNormalMeasure m v) =
      2 * cdf (gaussianReal 0 1) (√((v : ℝ) / 2)) - 1 := by
  rw [giniIndex_def, giniMeanDiff_logNormalMeasure m v, integral_id_logNormalMeasure m v]
  have hne : 2 * Real.exp (m + (v : ℝ) / 2) ≠ 0 := by positivity
  rw [mul_comm (2 * Real.exp (m + (v : ℝ) / 2)) _,
    mul_div_cancel_right₀ _ hne]

/-- Closed-form relative Gini mean difference of `logNormalMeasure m v`:
`relGiniMeanDiff (logNormalMeasure m v) = 2 * (2 * cdf (gaussianReal 0 1) (√(v / 2)) - 1)`. -/
theorem relGiniMeanDiff_logNormalMeasure (m : ℝ) (v : ℝ≥0) :
    relGiniMeanDiff (logNormalMeasure m v) =
      2 * (2 * cdf (gaussianReal 0 1) (√((v : ℝ) / 2)) - 1) := by
  have h := giniIndex_eq_relGiniMeanDiff_div_two (logNormalMeasure m v)
  rw [giniIndex_logNormalMeasure] at h
  linarith

/-- Error-function form of the log-normal relative Gini mean difference:
`relGiniMeanDiff (logNormalMeasure m v) = 2 * TauCeti.Real.erf (√v / 2)`. -/
theorem relGiniMeanDiff_logNormalMeasure_eq_erf (m : ℝ) (v : ℝ≥0) :
    relGiniMeanDiff (logNormalMeasure m v) = 2 * TauCeti.Real.erf (√(v : ℝ) / 2) := by
  have h := giniIndex_eq_relGiniMeanDiff_div_two (logNormalMeasure m v)
  have hsqrt : √((v : ℝ) / 2) / √2 = √(v : ℝ) / 2 := by
    rw [Real.sqrt_div v.coe_nonneg 2, div_div, Real.mul_self_sqrt zero_le_two]
  rw [giniIndex_logNormalMeasure, cdf_gaussianReal_zero_one, hsqrt] at h
  linarith

/-- At zero log-variance `v = 0`, the Gini index of `logNormalMeasure m 0` is `0`. -/
theorem giniIndex_logNormalMeasure_zero_var (m : ℝ) :
    giniIndex (logNormalMeasure m 0) = 0 := by
  rw [giniIndex_logNormalMeasure]
  simp [cdf_gaussianReal_self 0 one_ne_zero]

/-- Error-function form of the log-normal Gini index:
`giniIndex (logNormalMeasure m v) = TauCeti.Real.erf (√v / 2)`. -/
theorem giniIndex_logNormalMeasure_eq_erf (m : ℝ) (v : ℝ≥0) :
    giniIndex (logNormalMeasure m v) = TauCeti.Real.erf (√(v : ℝ) / 2) := by
  have hsqrt : √((v : ℝ) / 2) / √2 = √(v : ℝ) / 2 := by
    rw [Real.sqrt_div v.coe_nonneg 2, div_div, Real.mul_self_sqrt zero_le_two]
  rw [giniIndex_logNormalMeasure, cdf_gaussianReal_zero_one, hsqrt]
  ring

/-- Nonnegativity of the log-normal Gini index for all `m : ℝ` and `v : ℝ≥0`. -/
theorem giniIndex_logNormalMeasure_nonneg (m : ℝ) (v : ℝ≥0) :
    0 ≤ giniIndex (logNormalMeasure m v) := by
  rw [giniIndex_logNormalMeasure_eq_erf]
  exact TauCeti.Real.erf_nonneg (by positivity)

/-- Strict upper bound `giniIndex (logNormalMeasure m v) < 1` for all `m : ℝ` and `v : ℝ≥0`. -/
theorem giniIndex_logNormalMeasure_lt_one (m : ℝ) (v : ℝ≥0) :
    giniIndex (logNormalMeasure m v) < 1 := by
  rw [giniIndex_logNormalMeasure_eq_erf]
  exact TauCeti.Real.erf_lt_one _

/-- For nonzero log-variance `v ≠ 0`, the Gini index of `logNormalMeasure m v` is strictly
positive. -/
theorem giniIndex_logNormalMeasure_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    0 < giniIndex (logNormalMeasure m v) := by
  rw [giniIndex_logNormalMeasure_eq_erf]
  exact TauCeti.Real.erf_pos
    (div_pos (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))) two_pos)

/-- For every fixed log-mean `m`, the Gini index of `logNormalMeasure m v` is strictly increasing
in the log-variance `v : ℝ≥0`. -/
theorem giniIndex_logNormalMeasure_strictMono_v (m : ℝ) :
    StrictMono (fun v : ℝ≥0 ↦ giniIndex (logNormalMeasure m v)) := by
  intro v₁ v₂ hv
  dsimp only
  rw [giniIndex_logNormalMeasure_eq_erf, giniIndex_logNormalMeasure_eq_erf]
  have hlt : √(v₁ : ℝ) / 2 < √(v₂ : ℝ) / 2 :=
    div_lt_div_of_pos_right (Real.sqrt_lt_sqrt v₁.coe_nonneg (NNReal.coe_lt_coe.mpr hv)) two_pos
  exact TauCeti.Real.strictMono_erf hlt

/-- Location invariance of the log-normal Gini index: `giniIndex (logNormalMeasure m v)` is
independent of the log-mean `m`. -/
theorem giniIndex_logNormalMeasure_location_invariant (m₁ m₂ : ℝ) (v : ℝ≥0) :
    giniIndex (logNormalMeasure m₁ v) = giniIndex (logNormalMeasure m₂ v) := by
  rw [giniIndex_logNormalMeasure, giniIndex_logNormalMeasure]

/-- Concrete non-vacuity witness at `m = 0` and `v = 2`:
`giniIndex (logNormalMeasure 0 2) = 2 * Φ(1) - 1 = erf (1 / √2) ∈ (0, 1)`. -/
theorem giniIndex_logNormalMeasure_witness :
    giniIndex (logNormalMeasure 0 2) = 2 * cdf (gaussianReal 0 1) 1 - 1 ∧
      giniIndex (logNormalMeasure 0 2) = TauCeti.Real.erf (1 / √2) ∧
      0 < giniIndex (logNormalMeasure 0 2) ∧
      giniIndex (logNormalMeasure 0 2) < 1 := by
  have h1 : giniIndex (logNormalMeasure 0 2) = 2 * cdf (gaussianReal 0 1) 1 - 1 := by
    rw [giniIndex_logNormalMeasure]
    norm_num
  have h2 : giniIndex (logNormalMeasure 0 2) = TauCeti.Real.erf (1 / √2) := by
    rw [giniIndex_logNormalMeasure_eq_erf]
    congr 1
    have hsqrt2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    rw [NNReal.coe_ofNat, div_eq_div_iff two_ne_zero hsqrt2, one_mul,
      Real.mul_self_sqrt zero_le_two]
  exact ⟨h1, h2, giniIndex_logNormalMeasure_pos 0 two_ne_zero,
    giniIndex_logNormalMeasure_lt_one 0 2⟩

end ProbabilityTheory
