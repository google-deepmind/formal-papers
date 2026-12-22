module

public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Gauss's Unimodal Tail Inequality, Wintner Convolution, and Second-Order Cone Halfspaces

This module formalizes Gauss's inequality (1823) for centered symmetric unimodal probability
distributions on `ℝ`, Wintner's convolution theorem (1938) for symmetric unimodal laws about `0`,
and the resulting `(2 / 9)` one-sided tail and second-order cone affine halfspace chance-constraint
bounds on product spaces under standard Lean axioms:

1. **Centered symmetric unimodal laws (`IsSymmetricUnimodalZero`)**: covering `Measure.dirac 0` and
   even Lebesgue probability densities nondecreasing on `(-∞, 0]` and nonincreasing on `[0, ∞)`
   (Dirac, Laplace, Gaussian, and symmetric uniform laws).
2. **Wintner's symmetric unimodal convolution theorem and linear closure**: `symmConvDensity`,
   and closure of `IsSymmetricUnimodalZero` under scaling, independent sums, and linear functionals
   on finite `Measure.pi` spaces.
3. **Gauss's `(4 / 9)` two-sided and `(2 / 9)` symmetric one-sided tail inequalities**:
   `gauss_twoSided_tail_le`, `gauss_oneSided_Ici_le`, and `gauss_oneSided_tail_le`.
4. **Gauss safety factor and second-order cone halfspace guarantees**:
   `gaussSafetyFactor η = √(2 / (9 * η))`, comparison against Cantelli's factor `√((1 - η) / η)`
   on `(0, 7 / 9)` (including `(0, 1 / 6]`), scalar and `Measure.pi` halfspace guarantees, and
   multivariate Laplace specializations.
5. **Exact uniform attainment and zero-risk boundary refutation**: simultaneous attainment on
   `TauCeti.Probability.uniformMeasure (-1) 1` at `t = 2 / 3` (`η = 1 / 6`), and refutation at
   `η = 0` on `TauCeti.Probability.laplaceMeasure 0 1`.

## Main declarations

- `PaperLib.ProbabilityTheory.IsSymmetricUnimodalZero`,
  `PaperLib.ProbabilityTheory.IsSymmetricUnimodalZero.dirac_zero`,
  `PaperLib.ProbabilityTheory.IsSymmetricUnimodalZero.of_laplaceMeasure`,
  `PaperLib.ProbabilityTheory.IsSymmetricUnimodalZero.of_gaussianReal`,
  `PaperLib.ProbabilityTheory.IsSymmetricUnimodalZero.of_uniformMeasure`.
- `PaperLib.ProbabilityTheory.symmConvDensity`,
  `PaperLib.ProbabilityTheory.IsSymmetricUnimodalZero.map_const_mul`,
  `PaperLib.ProbabilityTheory.IsSymmetricUnimodalZero.map_add_prod`,
  `PaperLib.ProbabilityTheory.IsSymmetricUnimodalZero.map_sum_mul_of_iIndepFun`,
  `PaperLib.ProbabilityTheory.IsSymmetricUnimodalZero.map_linear_pi`.
- `PaperLib.ProbabilityTheory.gauss_twoSided_tail_le`,
  `PaperLib.ProbabilityTheory.gauss_oneSided_Ici_le`,
  `PaperLib.ProbabilityTheory.gauss_oneSided_tail_le`.
- `PaperLib.ProbabilityTheory.gaussSafetyFactor`,
  `PaperLib.ProbabilityTheory.gaussSafetyFactor_lt_cantelli`,
  `PaperLib.ProbabilityTheory.IsSymmetricUnimodalZero.measureReal_Iic_ge_of_gaussSafetyFactor`,
  `PaperLib.ProbabilityTheory.measureReal_halfspace_pi_ge_of_gaussSafetyFactor`,
  `PaperLib.ProbabilityTheory.measureReal_halfspace_laplace_pi_ge_of_gaussSafetyFactor`,
  `PaperLib.ProbabilityTheory.measureReal_halfspace_laplacePiMeasure_ge_of_gaussSafetyFactor`.
- `PaperLib.ProbabilityTheory.gauss_sharpness_uniformMeasure_neg_one_one`,
  `PaperLib.ProbabilityTheory.not_measureReal_Iic_ge_one_laplaceMeasure_at_eta_zero`.

## References

* Vladimir Dvorkin, Ferdinando Fioretto, Pascal Van Hentenryck, Jalal Kazempour, Pierre Pinson,
  *Differentially Private Convex Optimization with Feasibility Guarantees*, arXiv:2006.12338
  (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Centered symmetric unimodal measures -/

private abbrev SymmPDF (f : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ Integrable f ∧ (∫ x, f x = 1) ∧
    MonotoneOn f (Set.Iic 0) ∧ AntitoneOn f (Set.Ici 0) ∧ ∀ x, f (-x) = f x

private lemma measurable_of_monotone_antitone {f : ℝ → ℝ}
    (hmono : MonotoneOn f (Set.Iic 0)) (hanti : AntitoneOn f (Set.Ici 0)) : Measurable f := by
  refine measurable_of_Ici fun r ↦ Set.OrdConnected.measurableSet ⟨fun x hx y hy z hz ↦ ?_⟩
  rcases le_total z 0 with hz0 | hz0
  · rcases le_total x 0 with hx0 | hx0
    · exact le_trans hx (hmono hx0 hz0 hz.1)
    · rw [show z = x by linarith [hz.1]]; exact hx
  · rcases le_total y 0 with hy0 | hy0
    · rw [show z = y by linarith [hz.2]]; exact hy
    · exact le_trans hy (hanti hz0 hy0 hz.2)

private lemma symmPDF_measurable {f : ℝ → ℝ} (hf : SymmPDF f) : Measurable f :=
  measurable_of_monotone_antitone hf.2.2.2.1 hf.2.2.2.2.1

private lemma symmPDF_le_zero {f : ℝ → ℝ} (hf : SymmPDF f) (x : ℝ) : f x ≤ f 0 := by
  rcases le_total x 0 with hx | hx
  · exact hf.2.2.2.1 hx (Set.mem_Iic.mpr le_rfl) hx
  · exact hf.2.2.2.2.1 (Set.mem_Ici.mpr le_rfl) hx hx

private lemma symmPDF_apply_abs {f : ℝ → ℝ} (hf : SymmPDF f) (x : ℝ) : f |x| = f x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, hf.2.2.2.2.2]

private lemma symmPDF_isProb {f : ℝ → ℝ} (hf : SymmPDF f) :
    IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.2.1 (Eventually.of_forall hf.1), hf.2.2.1,
    ENNReal.ofReal_one]

private lemma map_withDensity_mul (f : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).map (fun x ↦ c * x) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (|c|⁻¹ * f (y / c))) := by
  have hm : Measurable (fun x : ℝ ↦ c * x) := measurable_const.mul measurable_id
  ext s hs
  rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), withDensity_apply _ hs,
    ← lintegral_indicator (hm hs), ← lintegral_indicator hs]
  have h1 := MeasureTheory.Measure.lintegral_comp_smul (μ := (volume : Measure ℝ))
    (fun y : ℝ ↦ s.indicator (fun z ↦ ENNReal.ofReal (f (z / c))) y) hc
  simp only [Module.finrank_self, pow_one, smul_eq_mul, abs_inv] at h1
  have h2 : ∫⁻ x, ((fun t ↦ c * t) ⁻¹' s).indicator (fun a ↦ ENNReal.ofReal (f a)) x =
      ∫⁻ x, s.indicator (fun z ↦ ENNReal.ofReal (f (z / c))) (c * x) :=
    lintegral_congr fun x ↦ by
      by_cases hx : c * x ∈ s
      · rw [indicator_of_mem (show x ∈ (fun t ↦ c * t) ⁻¹' s from hx), indicator_of_mem hx,
          mul_div_cancel_left₀ x hc]
      · rw [indicator_of_notMem (show x ∉ (fun t ↦ c * t) ⁻¹' s from hx), indicator_of_notMem hx]
  rw [h2, h1, ← lintegral_const_mul']
  · refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ s
    · rw [indicator_of_mem hy, indicator_of_mem hy,
        ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg c))]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]
  · exact ENNReal.ofReal_ne_top

private lemma symmPDF_scale {f : ℝ → ℝ} (hf : SymmPDF f) {c : ℝ} (hc : c ≠ 0) :
    SymmPDF (fun y ↦ |c|⁻¹ * f (y / c)) := by
  have hnn : ∀ y, 0 ≤ |c|⁻¹ * f (y / c) := fun y ↦ mul_nonneg (by positivity) (hf.1 _)
  have heven : ∀ y, |c|⁻¹ * f (-y / c) = |c|⁻¹ * f (y / c) := fun y ↦ by
    rw [neg_div, hf.2.2.2.2.2]
  have hanti : AntitoneOn (fun y ↦ |c|⁻¹ * f (y / c)) (Set.Ici 0) := by
    intro x hx y hy hxy
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases lt_or_gt_of_ne hc with hc' | hc'
    · rw [← hf.2.2.2.2.2 (x / c), ← hf.2.2.2.2.2 (y / c), ← neg_div, ← neg_div]
      exact hf.2.2.2.2.1 (Set.mem_Ici.mpr (div_nonneg_of_nonpos (by linarith [hx.out]) hc'.le))
        (Set.mem_Ici.mpr (div_nonneg_of_nonpos (by linarith [hy.out]) hc'.le))
        (by rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_of_nonpos_right (by linarith) (inv_nonpos.mpr hc'.le))
    · exact hf.2.2.2.2.1 (Set.mem_Ici.mpr (div_nonneg hx.out hc'.le))
        (Set.mem_Ici.mpr (div_nonneg hy.out hc'.le))
        (div_le_div_of_nonneg_right hxy hc'.le)
  have hmono : MonotoneOn (fun y ↦ |c|⁻¹ * f (y / c)) (Set.Iic 0) :=
    fun x hx y hy hxy ↦ by
      dsimp only; rw [← heven x, ← heven y]
      exact hanti (neg_nonneg.mpr hy.out) (neg_nonneg.mpr hx.out) (neg_le_neg hxy)
  have hint : Integrable (fun y ↦ |c|⁻¹ * f (y / c)) := (hf.2.1.comp_div hc).const_mul |c|⁻¹
  have hval : ∫ y, |c|⁻¹ * f (y / c) = 1 := by
    rw [integral_const_mul, Measure.integral_comp_div f c, smul_eq_mul, hf.2.2.1, mul_one,
      inv_mul_cancel₀ (abs_ne_zero.mpr hc)]
  exact ⟨hnn, hint, hval, hmono, hanti, heven⟩

/-- A Borel probability measure `μ` on `ℝ` is **symmetric and unimodal about `0`** if it is
either `Measure.dirac 0` or admits an even Lebesgue probability density nondecreasing on `(-∞, 0]`
and nonincreasing on `[0, ∞)`. -/
def IsSymmetricUnimodalZero (μ : Measure ℝ) : Prop :=
  μ = Measure.dirac 0 ∨
    ∃ f : ℝ → ℝ, (∀ x, 0 ≤ f x) ∧ Integrable f ∧ (∫ x, f x = 1) ∧
      MonotoneOn f (Set.Iic 0) ∧ AntitoneOn f (Set.Ici 0) ∧ (∀ x, f (-x) = f x) ∧
      μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsSymmetricUnimodalZero`. -/
theorem isSymmetricUnimodalZero_def (μ : Measure ℝ) :
    IsSymmetricUnimodalZero μ =
      (μ = Measure.dirac 0 ∨
        ∃ f : ℝ → ℝ, (∀ x, 0 ≤ f x) ∧ Integrable f ∧ (∫ x, f x = 1) ∧
          MonotoneOn f (Set.Iic 0) ∧ AntitoneOn f (Set.Ici 0) ∧ (∀ x, f (-x) = f x) ∧
          μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by rfl

@[grind =]
theorem isSymmetricUnimodalZero_iff {μ : Measure ℝ} :
    IsSymmetricUnimodalZero μ ↔
      μ = Measure.dirac 0 ∨
        ∃ f : ℝ → ℝ, (∀ x, 0 ≤ f x) ∧ Integrable f ∧ (∫ x, f x = 1) ∧
          MonotoneOn f (Set.Iic 0) ∧ AntitoneOn f (Set.Ici 0) ∧ (∀ x, f (-x) = f x) ∧
          μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by rfl

/-- `Measure.dirac 0` is symmetric unimodal about `0`. -/
theorem IsSymmetricUnimodalZero.dirac_zero :
    IsSymmetricUnimodalZero (Measure.dirac 0) := Or.inl rfl

private lemma isSymmetricUnimodalZero_of_symmPDF {f : ℝ → ℝ} (hf : SymmPDF f) :
    IsSymmetricUnimodalZero (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :=
  Or.inr ⟨f, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2, rfl⟩

/-- Every measure satisfying `IsSymmetricUnimodalZero` is a probability measure. -/
theorem IsSymmetricUnimodalZero.isProbabilityMeasure {μ : Measure ℝ}
    (hμ : IsSymmetricUnimodalZero μ) : IsProbabilityMeasure μ := by
  rcases hμ with rfl | ⟨f, h1, h2, h3, h4, h5, h6, rfl⟩
  · infer_instance
  · exact symmPDF_isProb ⟨h1, h2, h3, h4, h5, h6⟩

/-- Every measure satisfying `IsSymmetricUnimodalZero` is invariant under negation. -/
theorem IsSymmetricUnimodalZero.map_neg {μ : Measure ℝ}
    (hμ : IsSymmetricUnimodalZero μ) : μ.map Neg.neg = μ := by
  rcases hμ with rfl | ⟨f, _, _, _, _, _, heven, rfl⟩
  · simp
  · rw [show (Neg.neg : ℝ → ℝ) = fun x ↦ (-1 : ℝ) * x by ext x; ring,
      map_withDensity_mul f (by norm_num : (-1 : ℝ) ≠ 0)]
    congr 1; ext y; simp [div_neg, heven]

/-- Every measure satisfying `IsSymmetricUnimodalZero` has vanishing first Bochner moment. -/
theorem IsSymmetricUnimodalZero.integral_id_eq_zero {μ : Measure ℝ}
    (hμ : IsSymmetricUnimodalZero μ) : ∫ x, x ∂μ = 0 := by
  have h1 : ∫ x, x ∂μ = ∫ x, (-x) ∂μ := by
    conv_lhs => rw [← hμ.map_neg]
    exact integral_map measurable_neg.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
  rw [integral_neg] at h1; linarith

/-- For `μ` satisfying `IsSymmetricUnimodalZero` with `MemLp id 2 μ`, `Var[id; μ]` equals the
raw second moment `∫ x, x ^ 2 ∂μ`. -/
theorem IsSymmetricUnimodalZero.variance_id_eq_integral_sq {μ : Measure ℝ}
    (hμ : IsSymmetricUnimodalZero μ) (hLp : MemLp id 2 μ) :
    Var[id; μ] = ∫ x, x ^ 2 ∂μ := by
  have := hμ.isProbabilityMeasure
  rw [variance_eq_integral hLp.aemeasurable]
  simp [hμ.integral_id_eq_zero]

/-- Centered Laplace laws `TauCeti.Probability.laplaceMeasure 0 b` (`0 < b`) satisfy
`IsSymmetricUnimodalZero`. -/
theorem IsSymmetricUnimodalZero.of_laplaceMeasure {b : ℝ} (hb : 0 < b) :
    IsSymmetricUnimodalZero (TauCeti.Probability.laplaceMeasure 0 b) := by
  refine Or.inr ⟨TauCeti.Probability.laplacePDFReal 0 b,
    TauCeti.Probability.laplacePDFReal_nonneg 0 b,
    TauCeti.Probability.integrable_laplacePDFReal 0,
    TauCeti.Probability.integral_laplacePDFReal hb 0, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [TauCeti.Probability.laplacePDFReal_of_pos hb,
      TauCeti.Probability.laplacePDFReal_of_pos hb]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [sub_zero, sub_zero, abs_of_nonpos hx.out, abs_of_nonpos hy.out]
    exact div_le_div_of_nonneg_right (by linarith) hb.le
  · intro x hx y hy hxy
    rw [TauCeti.Probability.laplacePDFReal_of_pos hb,
      TauCeti.Probability.laplacePDFReal_of_pos hb]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [sub_zero, sub_zero, abs_of_nonneg hx.out, abs_of_nonneg hy.out]
    exact div_le_div_of_nonneg_right (by linarith) hb.le
  · intro x
    rw [TauCeti.Probability.laplacePDFReal_of_pos hb,
      TauCeti.Probability.laplacePDFReal_of_pos hb, sub_zero, sub_zero, abs_neg]
  · rw [TauCeti.Probability.laplaceMeasure_eq_withDensity]
    congr 1; ext x; exact TauCeti.Probability.laplacePDF_eq_ofReal 0 b x

/-- Centered Gaussian laws `gaussianReal 0 v` (`v : ℝ≥0`, including `v = 0`) satisfy
`IsSymmetricUnimodalZero`. -/
theorem IsSymmetricUnimodalZero.of_gaussianReal (v : ℝ≥0) :
    IsSymmetricUnimodalZero (gaussianReal 0 v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [IsSymmetricUnimodalZero.dirac_zero]
  · have hv' : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    refine Or.inr ⟨gaussianPDFReal 0 v, gaussianPDFReal_nonneg 0 v,
      integrable_gaussianPDFReal 0 v, integral_gaussianPDFReal_eq_one 0 hv, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      simp only [gaussianPDFReal, sub_zero]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      exact div_le_div_of_nonneg_right (by nlinarith [hx.out, hy.out]) (by positivity)
    · intro x hx y hy hxy
      simp only [gaussianPDFReal, sub_zero]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      exact div_le_div_of_nonneg_right (by nlinarith [hx.out, hy.out]) (by positivity)
    · intro x; simp [gaussianPDFReal]
    · rw [gaussianReal_of_var_ne_zero 0 hv, gaussianPDF_def]

/-- Symmetric uniform laws `TauCeti.Probability.uniformMeasure (-a) a` (`0 < a`) satisfy
`IsSymmetricUnimodalZero`. -/
theorem IsSymmetricUnimodalZero.of_uniformMeasure {a : ℝ} (ha : 0 < a) :
    IsSymmetricUnimodalZero (TauCeti.Probability.uniformMeasure (-a) a) := by
  let f : ℝ → ℝ := (Set.Icc (-a) a).indicator (fun _ ↦ (a - -a)⁻¹)
  have hc : 0 ≤ (a - -a)⁻¹ := inv_nonneg.mpr (by linarith)
  refine Or.inr ⟨f, fun x ↦ indicator_nonneg (fun _ _ ↦ hc) x,
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_Icc, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [f]
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    field_simp
  · intro x hx y hy hxy
    dsimp only [f]
    by_cases hxm : x ∈ Set.Icc (-a) a
    · have hym : y ∈ Set.Icc (-a) a := ⟨hxm.1.trans hxy, hy.out.trans ha.le⟩
      rw [indicator_of_mem hxm, indicator_of_mem hym]
    · rw [indicator_of_notMem hxm]; exact indicator_nonneg (fun _ _ ↦ hc) y
  · intro x hx y hy hxy
    dsimp only [f]
    by_cases hym : y ∈ Set.Icc (-a) a
    · have hxm : x ∈ Set.Icc (-a) a := ⟨(by linarith : -a ≤ 0).trans hx.out, hxy.trans hym.2⟩
      rw [indicator_of_mem hym, indicator_of_mem hxm]
    · rw [indicator_of_notMem hym]; exact indicator_nonneg (fun _ _ ↦ hc) x
  · intro x
    dsimp only [f]
    have hmem : -x ∈ Set.Icc (-a) a ↔ x ∈ Set.Icc (-a) a := by
      simp only [Set.mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    by_cases hx : x ∈ Set.Icc (-a) a
    · rw [indicator_of_mem (hmem.mpr hx), indicator_of_mem hx]
    · rw [indicator_of_notMem (mt hmem.mp hx), indicator_of_notMem hx]
  · rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (-a)] with x hxa
    rw [TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal]
    refine congr_arg ENNReal.ofReal ?_
    dsimp only [f]
    by_cases hx : x ∈ Set.Ioc (-a) a
    · have hx_cc : x ∈ Set.Icc (-a) a := ⟨hx.1.le, hx.2⟩
      rw [TauCeti.Probability.uniformPDFReal_of_mem hx, indicator_of_mem hx_cc]
    · rw [TauCeti.Probability.uniformPDFReal_of_notMem hx, indicator_of_notMem]
      exact fun ⟨h1, h2⟩ ↦ hx ⟨lt_of_le_of_ne h1 (Ne.symm hxa), h2⟩

/-! ### Wintner's convolution theorem and linear closure on product spaces -/

/-- The additive **convolution density** `(f ⋆ g)(z) = ∫ y, f (z - y) * g y` on `ℝ`. -/
def symmConvDensity (f g : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ y, f (z - y) * g y

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.symmConvDensity`. -/
theorem symmConvDensity_def (f g : ℝ → ℝ) :
    symmConvDensity f g = fun z ↦ ∫ y, f (z - y) * g y := by rfl

@[simp, grind =]
theorem symmConvDensity_apply (f g : ℝ → ℝ) (z : ℝ) :
    symmConvDensity f g z = ∫ y, f (z - y) * g y := by rfl

private lemma integrable_mul_symmConv {f g : ℝ → ℝ}
    (hf : SymmPDF f) (hg : SymmPDF g) (z : ℝ) :
    Integrable (fun y ↦ f (z - y) * g y) := by
  refine (hg.2.1.const_mul (f 0)).mono'
    ((((symmPDF_measurable hf).comp (measurable_const.sub measurable_id)).mul
      (symmPDF_measurable hg)).aestronglyMeasurable) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf.1 _) (hg.1 y))]
  exact mul_le_mul_of_nonneg_right (symmPDF_le_zero hf (z - y)) (hg.1 y)

private lemma map_add_prod_eq_withDensity_symmPDF {f g : ℝ → ℝ}
    (hf : SymmPDF f) (hg : SymmPDF g) {μ ν : Measure ℝ}
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hν : ν = volume.withDensity (fun y ↦ ENNReal.ofReal (g y))) :
    (μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 + p.2) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (symmConvDensity f g z)) := by
  subst hμ hν
  set ρf : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
  set ρg : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (g y)
  have hρf : Measurable ρf := (symmPDF_measurable hf).ennreal_ofReal
  have hρg : Measurable ρg := (symmPDF_measurable hg).ennreal_ofReal
  have hadd : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := measurable_fst.add measurable_snd
  have : IsProbabilityMeasure (volume.withDensity ρf) := symmPDF_isProb hf
  have : IsProbabilityMeasure (volume.withDensity ρg) := symmPDF_isProb hg
  ext s hs
  rw [Measure.map_apply hadd hs, withDensity_apply _ hs, ← lintegral_indicator hs,
    ← lintegral_indicator_one (hadd hs),
    lintegral_prod_symm _ (measurable_one.indicator (hadd hs)).aemeasurable]
  have hinner : ∀ y : ℝ,
      (∫⁻ x, ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s).indicator 1 (x, y)
          ∂volume.withDensity ρf) = ∫⁻ z, s.indicator 1 z * ρf (z - y) := fun y ↦ by
    have hm_x : Measurable (fun x : ℝ ↦
        ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s).indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y)) :=
      (measurable_one.indicator (hadd hs)).comp (measurable_id.prodMk measurable_const)
    rw [lintegral_withDensity_eq_lintegral_mul₀ hρf.aemeasurable hm_x.aemeasurable]
    simp only [Pi.mul_apply]
    have hpre : (∫⁻ x, ρf x *
        ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s).indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y)) =
          ∫⁻ x, s.indicator 1 (x + y) * ρf x :=
      lintegral_congr fun x ↦ by by_cases hxy : x + y ∈ s <;> simp [hxy, mul_comm]
    rw [hpre, ← lintegral_sub_right_eq_self (μ := volume)
      (fun x : ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) (x + y) * ρf x) y]
    exact lintegral_congr fun z ↦ by simp [sub_add_cancel]
  simp_rw [hinner]
  have hm_y : Measurable (fun y : ℝ ↦ ∫⁻ z, s.indicator 1 z * ρf (z - y)) :=
    (((measurable_one.indicator hs).comp measurable_snd).mul
      (hρf.comp (measurable_snd.sub measurable_fst))).lintegral_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul₀ hρg.aemeasurable hm_y.aemeasurable]
  simp only [Pi.mul_apply]
  have hpush : ∀ y : ℝ, ρg y * (∫⁻ z, s.indicator 1 z * ρf (z - y)) =
      ∫⁻ z, s.indicator 1 z * (ρf (z - y) * ρg y) := fun y ↦ by
    have hm_z : Measurable (fun z : ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) z * ρf (z - y)) :=
      (measurable_one.indicator hs).mul (hρf.comp (measurable_id.sub measurable_const))
    rw [← lintegral_const_mul (ρg y) hm_z]
    exact lintegral_congr fun z ↦ by ring
  simp_rw [hpush]
  have hjoint : Measurable (Function.uncurry fun y z : ℝ ↦
      s.indicator 1 z * (ρf (z - y) * ρg y)) :=
    ((measurable_one.indicator hs).comp measurable_snd).mul
      ((hρf.comp (measurable_snd.sub measurable_fst)).mul (hρg.comp measurable_fst))
  rw [lintegral_lintegral_swap hjoint.aemeasurable]
  refine lintegral_congr fun z ↦ ?_
  by_cases hzs : z ∈ s
  · simp only [hzs, indicator_of_mem, Pi.one_apply, one_mul, symmConvDensity_apply,
      ofReal_integral_eq_lintegral_ofReal (integrable_mul_symmConv hf hg z)
        (Eventually.of_forall fun y ↦ mul_nonneg (hf.1 _) (hg.1 y))]
    exact lintegral_congr fun y ↦ (ENNReal.ofReal_mul (hf.1 _)).symm
  · simp [hzs]

private lemma sub_nonneg_of_symmUnimodal {k : ℝ → ℝ} (hk : SymmPDF k)
    {y a : ℝ} (hy : 0 ≤ y) (ha : 0 ≤ a) : 0 ≤ k (y - a) - k (y + a) := by
  have hle := hk.2.2.2.2.1 (abs_nonneg _) (Set.mem_Ici.mpr (by linarith))
    (abs_le.mpr ⟨by linarith, by linarith⟩ : |y - a| ≤ y + a)
  rw [symmPDF_apply_abs hk] at hle; linarith

private lemma symmPDF_symmConvDensity {f g : ℝ → ℝ} (hf : SymmPDF f) (hg : SymmPDF g) :
    SymmPDF (symmConvDensity f g) := by
  have hnn : ∀ z, 0 ≤ symmConvDensity f g z := fun z ↦
    integral_nonneg fun y ↦ mul_nonneg (hf.1 _) (hg.1 y)
  have heven : ∀ z, symmConvDensity f g (-z) =
      symmConvDensity f g z := fun z ↦ by
    simp only [symmConvDensity_apply]
    rw [← integral_neg_eq_self (fun y ↦ f (-z - y) * g y) volume]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [show -z - -y = -(z - y) by ring, hf.2.2.2.2.2, hg.2.2.2.2.2]
  have hanti : AntitoneOn (symmConvDensity f g) (Set.Ici 0) := by
    intro z₁ hz₁ z₂ hz₂ hz₁₂
    set m := (z₁ + z₂) / 2
    set h := (z₂ - z₁) / 2
    have hm : 0 ≤ m := by dsimp [m]; linarith [show 0 ≤ z₁ from hz₁]
    have hh : 0 ≤ h := by dsimp [h]; linarith
    set φ : ℝ → ℝ := fun y ↦ (f (y + h) - f (y - h)) * g (y + m)
    have hdiff : symmConvDensity f g z₁ -
        symmConvDensity f g z₂ = ∫ y, φ y := by
      rw [symmConvDensity_apply, symmConvDensity_apply,
        ← integral_sub (integrable_mul_symmConv hf hg z₁) (integrable_mul_symmConv hf hg z₂),
        ← integral_add_right_eq_self (fun y ↦ f (z₁ - y) * g y - f (z₂ - y) * g y) m]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp [φ]
      rw [show z₁ - (y + m) = -(y + h) by dsimp [m, h]; ring,
        show z₂ - (y + m) = -(y - h) by dsimp [m, h]; ring, hf.2.2.2.2.2, hf.2.2.2.2.2, sub_mul]
    have hφ_int : Integrable φ := by
      refine ((hg.2.1.comp_add_right m).const_mul (2 * f 0)).mono'
        (((((symmPDF_measurable hf).comp (measurable_id.add_const h)).sub
          ((symmPDF_measurable hf).comp (measurable_id.sub_const h))).mul
          ((symmPDF_measurable hg).comp (measurable_id.add_const m))).aestronglyMeasurable) ?_
      filter_upwards with y
      rw [Real.norm_eq_abs]; dsimp only [φ]; rw [abs_mul, abs_of_nonneg (hg.1 _)]
      exact mul_le_mul_of_nonneg_right
        (abs_le.mpr ⟨by linarith [hf.1 (y + h), symmPDF_le_zero hf (y - h), hf.1 0],
          by linarith [symmPDF_le_zero hf (y + h), hf.1 (y - h), hf.1 0]⟩) (hg.1 _)
    have h2 : 2 * ∫ y, φ y = ∫ y, (φ y + φ (-y)) := by
      rw [integral_add hφ_int hφ_int.comp_neg, integral_neg_eq_self φ volume]; ring
    have hsum_nn : 0 ≤ ∫ y, (φ y + φ (-y)) := by
      refine integral_nonneg fun y ↦ ?_
      have hident : φ y + φ (-y) = (f (y - h) - f (y + h)) * (g (y - m) - g (y + m)) := by
        dsimp [φ]
        rw [show -y + h = -(y - h) by ring, show -y - h = -(y + h) by ring,
          show -y + m = -(y - m) by ring, hf.2.2.2.2.2, hf.2.2.2.2.2, hg.2.2.2.2.2]; ring
      rw [hident]
      rcases le_or_gt 0 y with hy | hy
      · exact mul_nonneg (sub_nonneg_of_symmUnimodal hf hy hh)
          (sub_nonneg_of_symmUnimodal hg hy hm)
      · have hy' : 0 ≤ -y := by linarith
        have hfh : f (y - h) - f (y + h) ≤ 0 := by
          have := sub_nonneg_of_symmUnimodal hf hy' hh
          rw [show -y - h = -(y + h) by ring, show -y + h = -(y - h) by ring,
            hf.2.2.2.2.2, hf.2.2.2.2.2] at this; linarith
        have hgm : g (y - m) - g (y + m) ≤ 0 := by
          have := sub_nonneg_of_symmUnimodal hg hy' hm
          rw [show -y - m = -(y + m) by ring, show -y + m = -(y - m) by ring,
            hg.2.2.2.2.2, hg.2.2.2.2.2] at this; linarith
        exact mul_nonneg_of_nonpos_of_nonpos hfh hgm
    linarith
  have hmono : MonotoneOn (symmConvDensity f g) (Set.Iic 0) :=
    fun z₁ hz₁ z₂ hz₂ hz₁₂ ↦ by
      rw [← heven z₁, ← heven z₂]
      exact hanti (neg_nonneg.mpr hz₂) (neg_nonneg.mpr hz₁) (neg_le_neg hz₁₂)
  have hmeas := measurable_of_monotone_antitone hmono hanti
  have hl : ∫⁻ z, ENNReal.ofReal (symmConvDensity f g z) = 1 := by
    have : IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :=
      symmPDF_isProb hf
    have : IsProbabilityMeasure (volume.withDensity (fun y ↦ ENNReal.ofReal (g y))) :=
      symmPDF_isProb hg
    have hmap := congr_arg (fun κ : Measure ℝ ↦ κ Set.univ)
      (map_add_prod_eq_withDensity_symmPDF hf hg rfl rfl)
    rw [Measure.map_apply (f := fun p : ℝ × ℝ ↦ p.1 + p.2)
      (measurable_fst.add measurable_snd) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at hmap
    exact hmap.symm
  exact ⟨hnn, ⟨hmeas.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn), hl]; exact ENNReal.one_lt_top⟩,
    by rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn)
      hmeas.aestronglyMeasurable, hl, ENNReal.toReal_one], hmono, hanti, heven⟩

/-- `IsSymmetricUnimodalZero` is closed under scalar multiplication `x ↦ c * x` for all
`c : ℝ` (including `c = 0`). -/
theorem IsSymmetricUnimodalZero.map_const_mul {μ : Measure ℝ}
    (hμ : IsSymmetricUnimodalZero μ) (c : ℝ) :
    IsSymmetricUnimodalZero (μ.map (fun x ↦ c * x)) := by
  have := hμ.isProbabilityMeasure
  rcases eq_or_ne c 0 with rfl | hc
  · rw [show (fun x : ℝ ↦ (0 : ℝ) * x) = fun _ ↦ (0 : ℝ) by ext x; ring,
      Measure.map_const, measure_univ, one_smul]
    exact IsSymmetricUnimodalZero.dirac_zero
  · rcases hμ with rfl | ⟨f, h1, h2, h3, h4, h5, h6, rfl⟩
    · simp [IsSymmetricUnimodalZero.dirac_zero]
    · rw [map_withDensity_mul f hc]
      exact isSymmetricUnimodalZero_of_symmPDF (symmPDF_scale ⟨h1, h2, h3, h4, h5, h6⟩ hc)

/-- `IsSymmetricUnimodalZero` is closed under independent addition
`(μ.prod ν).map (fun p ↦ p.1 + p.2)`. -/
theorem IsSymmetricUnimodalZero.map_add_prod {μ ν : Measure ℝ}
    (hμ : IsSymmetricUnimodalZero μ) (hν : IsSymmetricUnimodalZero ν) :
    IsSymmetricUnimodalZero ((μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 + p.2)) := by
  have := hμ.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  rcases hμ with rfl | ⟨f, hf1, hf2, hf3, hf4, hf5, hf6, rfl⟩
  · rw [Measure.dirac_prod, Measure.map_map (g := fun p : ℝ × ℝ ↦ p.1 + p.2)
      (f := Prod.mk (0 : ℝ)) (measurable_fst.add measurable_snd)
      (measurable_const.prodMk measurable_id)]
    simpa [Function.comp_def] using hν
  · have hf : SymmPDF f := ⟨hf1, hf2, hf3, hf4, hf5, hf6⟩
    rcases hν with rfl | ⟨g, hg1, hg2, hg3, hg4, hg5, hg6, rfl⟩
    · rw [Measure.prod_dirac, Measure.map_map (g := fun p : ℝ × ℝ ↦ p.1 + p.2)
        (f := fun x : ℝ ↦ (x, (0 : ℝ))) (measurable_fst.add measurable_snd)
        (measurable_id.prodMk measurable_const)]
      simpa [Function.comp_def] using isSymmetricUnimodalZero_of_symmPDF hf
    · have hg : SymmPDF g := ⟨hg1, hg2, hg3, hg4, hg5, hg6⟩
      rw [map_add_prod_eq_withDensity_symmPDF hf hg rfl rfl]
      exact isSymmetricUnimodalZero_of_symmPDF (symmPDF_symmConvDensity hf hg)

/-- Any finite linear combination `ω ↦ ∑ i ∈ s, w i * X i ω` of mutually independent random
variables with `IsSymmetricUnimodalZero` marginals again has law satisfying
`IsSymmetricUnimodalZero`. -/
theorem IsSymmetricUnimodalZero.map_sum_mul_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hind : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i))
    (hX : ∀ i, IsSymmetricUnimodalZero (P.map (X i))) (w : ι → ℝ) (s : Finset ι) :
    IsSymmetricUnimodalZero (P.map (fun ω ↦ ∑ i ∈ s, w i * X i ω)) := by
  induction s using Finset.cons_induction with
  | empty => simp [Measure.map_const, IsSymmetricUnimodalZero.dirac_zero]
  | cons a s has ih =>
    simp_rw [Finset.sum_cons]
    set U : Ω → ℝ := fun ω ↦ w a * X a ω
    set V : Ω → ℝ := fun ω ↦ ∑ i ∈ s, w i * X i ω
    have hU_meas : Measurable U := measurable_const.mul (hX_meas a)
    have hV_meas : Measurable V :=
      Finset.measurable_sum s fun i _ ↦ measurable_const.mul (hX_meas i)
    set φU : (({a} : Finset ι) → ℝ) → ℝ := fun u ↦ w a * u ⟨a, Finset.mem_singleton_self a⟩
    set φV : (s → ℝ) → ℝ := fun v ↦ ∑ i : s, w i.val * v i
    have hφU : Measurable φU := measurable_const.mul (measurable_pi_apply _)
    have hφV : Measurable φV :=
      Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
    have hind_UV : IndepFun U V P := by
      have hc := (hind.indepFun_finset ({a} : Finset ι) s
        (Finset.disjoint_singleton_left.mpr has) hX_meas).comp hφU hφV
      have heqU : (φU ∘ fun ω (i : ({a} : Finset ι)) ↦ X i.val ω) = U := rfl
      have heqV : (φV ∘ fun ω (i : s) ↦ X i.val ω) = V := by
        ext ω; exact Finset.sum_attach s fun i ↦ w i * X i ω
      rwa [heqU, heqV] at hc
    have hprod : P.map (fun ω ↦ (U ω, V ω)) = (P.map U).prod (P.map V) :=
      (indepFun_iff_map_prod_eq_prod_map_map hU_meas.aemeasurable hV_meas.aemeasurable).mp hind_UV
    rw [show P.map (fun ω ↦ U ω + V ω) =
        ((P.map U).prod (P.map V)).map (fun p : ℝ × ℝ ↦ p.1 + p.2) by
      rw [← hprod, Measure.map_map (g := fun p : ℝ × ℝ ↦ p.1 + p.2)
        (measurable_fst.add measurable_snd) (hU_meas.prodMk hV_meas)]; rfl]
    refine IsSymmetricUnimodalZero.map_add_prod ?_ ih
    rw [show P.map U = (P.map (X a)).map (fun x ↦ w a * x) from
      (Measure.map_map (g := fun x : ℝ ↦ w a * x)
        (measurable_const.mul measurable_id) (hX_meas a)).symm]
    exact (hX a).map_const_mul (w a)

/-- Under a finite product measure `Measure.pi μ` whose coordinates satisfy
`IsSymmetricUnimodalZero`, every linear functional `ξ ↦ ∑ i, w i * ξ i` has pushforward law
satisfying `IsSymmetricUnimodalZero`. -/
theorem IsSymmetricUnimodalZero.map_linear_pi {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    (hμ : ∀ i, IsSymmetricUnimodalZero (μ i)) (w : ι → ℝ) :
    IsSymmetricUnimodalZero ((Measure.pi μ).map (fun ξ ↦ ∑ i, w i * ξ i)) := by
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ (hμ i).isProbabilityMeasure
  refine IsSymmetricUnimodalZero.map_sum_mul_of_iIndepFun
    (iIndepFun_pi fun _ ↦ aemeasurable_id) (fun i ↦ measurable_pi_apply i) (fun i ↦ ?_)
    w Finset.univ
  change IsSymmetricUnimodalZero ((Measure.pi μ).map (Function.eval i))
  rw [(measurePreserving_eval μ i).map_eq]; exact hμ i

/-! ### Classical Gauss inequality (two-sided `(4 / 9)` and symmetric one-sided `(2 / 9)`) -/

private lemma gauss_halfline_antitone {g : ℝ → ℝ}
    (hg_nn : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ g x) (hg_anti : AntitoneOn g (Set.Ici 0))
    (hg_int : IntegrableOn g (Set.Ici 0))
    (hg_int_sq : IntegrableOn (fun x ↦ x ^ 2 * g x) (Set.Ici 0)) {t : ℝ} (ht : 0 < t) :
    9 * t ^ 2 * (∫ x in Set.Ioi t, g x) ≤ 4 * ∫ x in Set.Ici 0, x ^ 2 * g x := by
  set p := ∫ x in Set.Ioi t, g x
  have hI2_nn : 0 ≤ ∫ x in Set.Ici 0, x ^ 2 * g x :=
    setIntegral_nonneg measurableSet_Ici fun x hx ↦ mul_nonneg (sq_nonneg x) (hg_nn x hx)
  rcases le_or_gt p 0 with hp | hp
  · linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 9 * t ^ 2) hp]
  · set M := g t
    have hM_pos : 0 < M := by
      by_contra! hM_le
      refine hp.ne' ((setIntegral_eq_zero_iff_of_nonneg_ae
        (eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun x hx ↦
          hg_nn x (ht.le.trans hx.le))
        (hg_int.mono_set (Set.Ioi_subset_Ici ht.le))).mpr ?_)
      exact eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun x hx ↦
        le_antisymm ((hg_anti ht.le (ht.le.trans hx.le) hx.le).trans hM_le)
          (hg_nn x (ht.le.trans hx.le))
    set b := t + p / M
    have htb : t < b := by dsimp [b]; linarith [div_pos hp hM_pos]
    have hb_pos : 0 < b := ht.trans htb
    set h : ℝ → ℝ := (Set.Ioc t b).indicator (fun _ ↦ M)
    have hh_int : IntegrableOn h (Set.Ioi t) := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc]
      refine integrableOn_const (hs := ?_)
      rw [Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self, Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top
    have hh_sq_eq : (fun x ↦ x ^ 2 * h x) = (Set.Ioc t b).indicator (fun x ↦ x ^ 2 * M) := by
      ext x; by_cases hx : x ∈ Set.Ioc t b <;> simp [h, hx]
    have hh_sq_int : IntegrableOn (fun x ↦ x ^ 2 * h x) (Set.Ioi t) := by
      rw [hh_sq_eq, IntegrableOn, integrable_indicator_iff measurableSet_Ioc]
      exact (ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop)).mono
        Set.Ioc_subset_Icc_self Measure.restrict_le_self
    have hint_h : ∫ x in Set.Ioi t, h x = p := by
      dsimp [h]
      rw [setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self, setIntegral_const,
        Real.volume_real_Ioc_of_le htb.le, smul_eq_mul]
      dsimp [b]; field_simp [hM_pos.ne']; ring
    have hg_ioi : IntegrableOn g (Set.Ioi t) := hg_int.mono_set (Set.Ioi_subset_Ici ht.le)
    have hsub_int : IntegrableOn (fun x ↦ g x - h x) (Set.Ioi t) := hg_ioi.sub hh_int
    have htail_sq : ∫ x in Set.Ioc t b, x ^ 2 * M ≤ ∫ x in Set.Ioi t, x ^ 2 * g x := by
      have hlhs_eq : ∫ x in Set.Ioc t b, x ^ 2 * M =
          ∫ x in Set.Ioi t, (x ^ 2 * h x + b ^ 2 * (g x - h x)) := by
        rw [integral_add hh_sq_int (hsub_int.const_mul (b ^ 2)), integral_const_mul,
          integral_sub hg_ioi hh_int, hint_h, sub_self, mul_zero, add_zero, hh_sq_eq,
          setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self]
      rw [hlhs_eq]
      refine setIntegral_mono_on (hh_sq_int.add (hsub_int.const_mul (b ^ 2)))
        (hg_int_sq.mono_set (Set.Ioi_subset_Ici ht.le)) measurableSet_Ioi fun x hx ↦ ?_
      have hdiff_nn : 0 ≤ (x ^ 2 - b ^ 2) * (g x - h x) := by
        by_cases hxb : x ≤ b
        · have hmem : x ∈ Set.Ioc t b := ⟨hx, hxb⟩
          dsimp only [h]; rw [indicator_of_mem hmem]
          exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith [ht.trans hx])
            (sub_nonpos.mpr (hg_anti ht.le (ht.le.trans hx.le) hx.le))
        · push Not at hxb
          have hnmem : x ∉ Set.Ioc t b := fun hm ↦ hxb.not_ge hm.2
          dsimp only [h]; rw [indicator_of_notMem hnmem, sub_zero]
          exact mul_nonneg (by nlinarith [hb_pos]) (hg_nn x (ht.le.trans hx.le))
      linarith
    have hIoc_sub : Set.Ioc 0 t ⊆ Set.Ici (0 : ℝ) := fun x hx ↦ hx.1.le
    have hm_int_0b : IntegrableOn (fun x : ℝ ↦ x ^ 2 * M) (Set.Ioc 0 b) :=
      (ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop)).mono_set
        Set.Ioc_subset_Icc_self
    have hhead_sq : ∫ x in Set.Ioc 0 t, x ^ 2 * M ≤ ∫ x in Set.Ioc 0 t, x ^ 2 * g x :=
      setIntegral_mono_on (hm_int_0b.mono_set (Set.Ioc_subset_Ioc_right htb.le))
        (hg_int_sq.mono_set hIoc_sub) measurableSet_Ioc fun x hx ↦
        mul_le_mul_of_nonneg_left (hg_anti hx.1.le ht.le hx.2) (sq_nonneg x)
    have hlhs_0b : (∫ x in Set.Ioc 0 t, x ^ 2 * M) + ∫ x in Set.Ioc t b, x ^ 2 * M =
        M * b ^ 3 / 3 := by
      rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hm_int_0b.mono_set (Set.Ioc_subset_Ioc_right htb.le))
        (hm_int_0b.mono_set (Set.Ioc_subset_Ioc_left ht.le)),
        Set.Ioc_union_Ioc_eq_Ioc ht.le htb.le, integral_mul_const,
        ← intervalIntegral.integral_of_le hb_pos.le, integral_pow]; ring
    have hrhs_le : (∫ x in Set.Ioc 0 t, x ^ 2 * g x) + ∫ x in Set.Ioi t, x ^ 2 * g x ≤
        ∫ x in Set.Ici 0, x ^ 2 * g x := by
      rw [← setIntegral_union (Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ ↦ h1.2.not_gt h2)
        measurableSet_Ioi (hg_int_sq.mono_set hIoc_sub)
        (hg_int_sq.mono_set (Set.Ioi_subset_Ici ht.le)), Set.Ioc_union_Ioi_eq_Ioi ht.le]
      exact setIntegral_mono_set hg_int_sq
        (eventually_of_mem (self_mem_ae_restrict measurableSet_Ici) fun x hx ↦
          mul_nonneg (sq_nonneg x) (hg_nn x hx))
        (Eventually.of_forall fun x (hx : 0 < x) ↦ hx.le)
    have hMb3 : M * b ^ 3 / 3 ≤ ∫ x in Set.Ici 0, x ^ 2 * g x := by linarith
    set u := M * t
    have hu_pos : 0 < u := mul_pos hM_pos ht
    have hcube : M ^ 2 * (M * b ^ 3) = (u + p) ^ 3 := by
      have hMb : M * b = u + p := by dsimp [b, u]; field_simp [hM_pos.ne']
      calc M ^ 2 * (M * b ^ 3) = (M * b) ^ 3 := by ring
        _ = (u + p) ^ 3 := by rw [hMb]
    have hpoly : (27 / 4) * p * u ^ 2 ≤ (u + p) ^ 3 := by
      linarith [mul_nonneg (sq_nonneg (u - 2 * p)) (by positivity : 0 ≤ u + p / 4)]
    refine le_of_mul_le_mul_right (a := M ^ 2) ?_ (pow_pos hM_pos 2)
    have h1 : 9 * t ^ 2 * p * M ^ 2 = 4 * ((27 / 4) * p * u ^ 2) / 3 := by dsimp [u]; ring
    have h2 := mul_le_mul_of_nonneg_left hMb3 (sq_nonneg M)
    linarith

private lemma withDensity_real_eq_setIntegral {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f) {s : Set ℝ} (hs : MeasurableSet s) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).real s = ∫ x in s, f x := by
  rw [measureReal_def, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (Eventually.of_forall hf_nn),
    ENNReal.toReal_ofReal (setIntegral_nonneg hs fun x _ ↦ hf_nn x)]

private lemma nine_mul_sq_mul_measureReal_ge_le_symmPDF {f : ℝ → ℝ} (hf : SymmPDF f)
    (hLp : MemLp id 2 (volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))) {t : ℝ} (ht : 0 < t) :
    9 * t ^ 2 * (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).real {x | t ≤ |x|} ≤
      4 * ∫ x, x ^ 2 ∂volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
  set g : ℝ → ℝ := fun y ↦ f y + f (-y)
  have hg_nn : ∀ y ∈ Set.Ici (0 : ℝ), 0 ≤ g y := fun y _ ↦ add_nonneg (hf.1 _) (hf.1 _)
  have hg_anti : AntitoneOn g (Set.Ici 0) := fun y₁ hy₁ y₂ hy₂ hy₁₂ ↦
    add_le_add (hf.2.2.2.2.1 hy₁ hy₂ hy₁₂)
      (hf.2.2.2.1 (Set.mem_Iic.mpr (by linarith [hy₂.out]))
        (Set.mem_Iic.mpr (by linarith [hy₁.out])) (by linarith))
  have hg_int_all : Integrable g := hf.2.1.add hf.2.1.comp_neg
  have hsq_int_with : Integrable (fun x : ℝ ↦ x ^ 2)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) := hLp.integrable_sq
  have hsq_int_f : Integrable (fun x : ℝ ↦ f x * x ^ 2) := by
    rw [integrable_withDensity_iff (symmPDF_measurable hf).ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hsq_int_with
    exact hsq_int_with.congr (Eventually.of_forall fun x ↦ by
      simp [ENNReal.toReal_ofReal (hf.1 x), mul_comm])
  have h2_sq : Integrable (fun y : ℝ ↦ f (-y) * y ^ 2) :=
    hsq_int_f.comp_neg.congr (Eventually.of_forall fun y ↦ by dsimp only; ring_nf)
  have hg_sq_all : Integrable (fun y : ℝ ↦ y ^ 2 * g y) :=
    (hsq_int_f.add h2_sq).congr (Eventually.of_forall fun y ↦ by dsimp [g]; ring)
  have htail_eq : (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).real {x | t ≤ |x|} =
      ∫ y in Set.Ioi t, g y := by
    have hset : {x : ℝ | t ≤ |x|} = Set.Iic (-t) ∪ Set.Ici t := by
      ext x; simp only [Set.mem_ofPred, le_abs, Set.mem_union, Set.mem_Iic, Set.mem_Ici]
      constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith
    rw [hset,
      withDensity_real_eq_setIntegral hf.1 hf.2.1 (measurableSet_Iic.union measurableSet_Ici),
      setIntegral_union (Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ ↦ by linarith [h1.out, h2.out])
        measurableSet_Ici hf.2.1.integrableOn hf.2.1.integrableOn,
      ← setIntegral_congr_set Iio_ae_eq_Iic, ← setIntegral_congr_set Ioi_ae_eq_Ici]
    have hl : ∫ x in Set.Iio (-t), f x = ∫ y in Set.Ioi t, f (-y) := by
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
        ← integral_neg_eq_self (fun x ↦ (Set.Iio (-t)).indicator f x) volume]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      by_cases hy : t < y
      · rw [indicator_of_mem (Set.mem_Iio.mpr (by linarith)), indicator_of_mem hy]
      · rw [indicator_of_notMem (fun h ↦ hy (by linarith [h.out])), indicator_of_notMem hy]
    rw [hl, ← integral_add hf.2.1.comp_neg.integrableOn hf.2.1.integrableOn]
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ add_comm _ _
  have hmom_eq : (∫ x, x ^ 2 ∂volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) =
      ∫ y in Set.Ici 0, y ^ 2 * g y := by
    rw [integral_withDensity_eq_integral_toReal_smul (symmPDF_measurable hf).ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (g := fun x : ℝ ↦ x ^ 2)]
    have hcongr : (∫ x, (ENNReal.ofReal (f x)).toReal • x ^ 2) = ∫ u, f u * u ^ 2 :=
      integral_congr_ae (Eventually.of_forall fun u ↦ by simp [ENNReal.toReal_ofReal (hf.1 u)])
    rw [hcongr, ← integral_add_compl (s := Set.Ici (0 : ℝ)) measurableSet_Ici hsq_int_f,
      Set.compl_Ici]
    have hneg_half : ∫ u in Set.Iio 0, f u * u ^ 2 = ∫ y in Set.Ici 0, f (-y) * y ^ 2 := by
      rw [← setIntegral_congr_set Ioi_ae_eq_Ici, ← integral_indicator measurableSet_Iio,
        ← integral_indicator measurableSet_Ioi,
        ← integral_neg_eq_self (fun u ↦ (Set.Iio (0 : ℝ)).indicator (fun x ↦ f x * x ^ 2) u) volume]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      by_cases hy : 0 < y
      · rw [indicator_of_mem (Set.mem_Iio.mpr (neg_lt_zero.mpr hy)), indicator_of_mem hy]; ring_nf
      · rw [indicator_of_notMem (fun h ↦ hy (neg_lt_zero.mp h)), indicator_of_notMem hy]
    rw [hneg_half, ← integral_add hsq_int_f.integrableOn h2_sq.integrableOn]
    exact setIntegral_congr_fun measurableSet_Ici fun y _ ↦ by dsimp [g]; ring
  rw [htail_eq, hmom_eq]
  exact gauss_halfline_antitone hg_nn hg_anti hg_int_all.integrableOn hg_sq_all.integrableOn ht

/-- **Two-sided Gauss inequality** for centered symmetric unimodal measures
(`IsSymmetricUnimodalZero μ`, including `Measure.dirac 0`): for `0 < t` and `MemLp id 2 μ`,
`μ.real {x | t ≤ |x|} ≤ 4 * (∫ x, x ^ 2 ∂μ) / (9 * t ^ 2)`. -/
theorem gauss_twoSided_tail_le {μ : Measure ℝ} (hμ : IsSymmetricUnimodalZero μ)
    (hLp : MemLp id 2 μ) {t : ℝ} (ht : 0 < t) :
    μ.real {x | t ≤ |x|} ≤ 4 * (∫ x, x ^ 2 ∂μ) / (9 * t ^ 2) := by
  rcases hμ with rfl | ⟨f, h1, h2, h3, h4, h5, h6, rfl⟩
  · have hnot : (0 : ℝ) ∉ {x : ℝ | t ≤ |x|} := by simp [ht.not_ge]
    simp [measureReal_def, indicator_of_notMem hnot]
  · rw [le_div_iff₀ (by positivity)]
    linarith [nine_mul_sq_mul_measureReal_ge_le_symmPDF ⟨h1, h2, h3, h4, h5, h6⟩ hLp ht]

/-- **Symmetric one-sided Gauss inequality** (closed excursion `{x | t ≤ x}`): for
`IsSymmetricUnimodalZero μ`, `MemLp id 2 μ`, and `0 < t`,
`μ.real {x | t ≤ x} ≤ 2 * (∫ x, x ^ 2 ∂μ) / (9 * t ^ 2)`. -/
theorem gauss_oneSided_Ici_le {μ : Measure ℝ} (hμ : IsSymmetricUnimodalZero μ)
    (hLp : MemLp id 2 μ) {t : ℝ} (ht : 0 < t) :
    μ.real {x | t ≤ x} ≤ 2 * (∫ x, x ^ 2 ∂μ) / (9 * t ^ 2) := by
  have := hμ.isProbabilityMeasure
  have hset : {x : ℝ | t ≤ |x|} = Set.Iic (-t) ∪ Set.Ici t := by
    ext x; simp only [Set.mem_ofPred, le_abs, Set.mem_union, Set.mem_Iic, Set.mem_Ici]
    constructor
    · rintro (h | h) <;> [right; left] <;> linarith
    · rintro (h | h) <;> [right; left] <;> linarith
  have hdisj : Disjoint (Set.Iic (-t)) (Set.Ici t) :=
    Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ ↦ by linarith [h1.out, h2.out]
  have hsymm : μ.real (Set.Iic (-t)) = μ.real (Set.Ici t) := by
    conv_lhs => rw [← hμ.map_neg]
    rw [measureReal_def, Measure.map_apply measurable_neg measurableSet_Iic]
    have hpre : Neg.neg ⁻¹' Set.Iic (-t) = Set.Ici t := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]; constructor <;>
        intro h <;> linarith
    rw [hpre, ← measureReal_def]
  have htwo := gauss_twoSided_tail_le hμ hLp ht
  rw [hset, measureReal_union hdisj measurableSet_Ici, hsymm] at htwo
  have hhalf : 4 * (∫ x, x ^ 2 ∂μ) / (9 * t ^ 2) =
      2 * (2 * (∫ x, x ^ 2 ∂μ) / (9 * t ^ 2)) := by ring
  change μ.real (Set.Ici t) ≤ 2 * (∫ x, x ^ 2 ∂μ) / (9 * t ^ 2)
  linarith

/-- **Symmetric one-sided Gauss inequality** (strict excursion `{x | t < x}`): for
`IsSymmetricUnimodalZero μ`, `MemLp id 2 μ`, and `0 < t`,
`μ.real {x | t < x} ≤ 2 * (∫ x, x ^ 2 ∂μ) / (9 * t ^ 2)`. -/
theorem gauss_oneSided_tail_le {μ : Measure ℝ} (hμ : IsSymmetricUnimodalZero μ)
    (hLp : MemLp id 2 μ) {t : ℝ} (ht : 0 < t) :
    μ.real {x | t < x} ≤ 2 * (∫ x, x ^ 2 ∂μ) / (9 * t ^ 2) := by
  have := hμ.isProbabilityMeasure
  exact (measureReal_mono (s₁ := Set.Ioi t) (s₂ := Set.Ici t) Set.Ioi_subset_Ici_self
    (measure_ne_top μ _)).trans (gauss_oneSided_Ici_le hμ hLp ht)

/-! ### Gauss safety factor and second-order cone affine halfspaces -/

/-- The **Gauss unimodal safety factor** `κ_{\mathrm{Gauss}}(η) = √(2 / (9 * η))` associated
with one-sided violation risk `η`. -/
def gaussSafetyFactor (η : ℝ) : ℝ :=
  Real.sqrt (2 / (9 * η))

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.gaussSafetyFactor`. -/
theorem gaussSafetyFactor_def :
    gaussSafetyFactor = fun η ↦ Real.sqrt (2 / (9 * η)) := by rfl

@[simp, grind =]
theorem gaussSafetyFactor_apply (η : ℝ) :
    gaussSafetyFactor η = Real.sqrt (2 / (9 * η)) := by rfl

/-- `gaussSafetyFactor η` is strictly positive for every `0 < η`. -/
theorem gaussSafetyFactor_pos {η : ℝ} (hη : 0 < η) : 0 < gaussSafetyFactor η := by
  rw [gaussSafetyFactor_apply]; positivity

/-- `gaussSafetyFactor` is strictly antitone on `(0, ∞)`. -/
theorem strictAntiOn_gaussSafetyFactor : StrictAntiOn gaussSafetyFactor (Set.Ioi 0) := by
  intro η₁ h₁ η₂ h₂ hlt
  have h1' : 0 < η₁ := h₁
  have h2' : 0 < η₂ := h₂
  rw [gaussSafetyFactor_apply, gaussSafetyFactor_apply]
  exact Real.sqrt_lt_sqrt (by positivity)
    (div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith))

/-- For every `0 < η < 7 / 9`, `gaussSafetyFactor η` is strictly smaller than Cantelli's
distributionally robust safety factor `√((1 - η) / η)`. -/
theorem gaussSafetyFactor_lt_cantelli {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 7 / 9) :
    gaussSafetyFactor η < Real.sqrt ((1 - η) / η) := by
  rw [gaussSafetyFactor_apply]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  rw [div_lt_div_iff₀ (by positivity) hη₀]
  nlinarith

/-- On the canonical unimodal tail regime `0 < η ≤ 1 / 6`, `gaussSafetyFactor η` is bounded
above by Cantelli's safety factor `√((1 - η) / η)`. -/
theorem gaussSafetyFactor_le_cantelli_of_le_one_sixth {η : ℝ} (hη₀ : 0 < η)
    (hη₁ : η ≤ 1 / 6) : gaussSafetyFactor η ≤ Real.sqrt ((1 - η) / η) :=
  (gaussSafetyFactor_lt_cantelli hη₀ (by linarith)).le

/-- **Scalar halfspace chance-constraint guarantee**: if `IsSymmetricUnimodalZero μ`,
`MemLp id 2 μ`, `0 < η`, `0 ≤ σ`, `∫ x, x ^ 2 ∂μ ≤ σ ^ 2`, and
`c + gaussSafetyFactor η * σ ≤ 0`, then `1 - η ≤ μ.real {x | c + x ≤ 0}`. -/
theorem IsSymmetricUnimodalZero.measureReal_Iic_ge_of_gaussSafetyFactor {μ : Measure ℝ}
    (hμ : IsSymmetricUnimodalZero μ) (hLp : MemLp id 2 μ) {c η σ : ℝ}
    (hη : 0 < η) (hσ : 0 ≤ σ) (hmom : ∫ x, x ^ 2 ∂μ ≤ σ ^ 2)
    (hsocp : c + gaussSafetyFactor η * σ ≤ 0) :
    1 - η ≤ μ.real {x | c + x ≤ 0} := by
  have := hμ.isProbabilityMeasure
  have hκ : 0 < gaussSafetyFactor η := gaussSafetyFactor_pos hη
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hc : c ≤ 0 := by linarith
    have hzero : ∫ x, x ^ 2 ∂μ = 0 :=
      le_antisymm (by simpa using hmom) (integral_nonneg fun x ↦ sq_nonneg x)
    have hae : ∀ᵐ x ∂μ, x ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x ↦ sq_nonneg x)
        hLp.integrable_sq).mp hzero
    have huniv : μ {x | c + x ≤ 0} = 1 := by
      rw [← measure_univ (μ := μ)]
      refine measure_congr (ae_eq_univ.mpr ?_)
      filter_upwards [hae] with x hx
      have hx0 : x = 0 := sq_eq_zero_iff.mp hx
      simp [hx0, hc]
    rw [measureReal_def, huniv, ENNReal.toReal_one]
    linarith
  · set t := -c
    have ht_ge : gaussSafetyFactor η * σ ≤ t := by dsimp [t]; linarith
    have ht_pos : 0 < t := lt_of_lt_of_le (mul_pos hκ hσ_pos) ht_ge
    have hcompl : {x : ℝ | c + x ≤ 0} = (Set.Ioi t)ᶜ := by
      ext x; simp only [Set.mem_ofPred, Set.mem_compl_iff, Set.mem_Ioi, not_lt, t]
      constructor <;> intro h <;> linarith
    rw [hcompl, probReal_compl_eq_one_sub measurableSet_Ioi]
    have htail := gauss_oneSided_tail_le hμ hLp ht_pos
    have hstep : 2 * (∫ x, x ^ 2 ∂μ) / (9 * t ^ 2) ≤ η := by
      have hsq : (gaussSafetyFactor η * σ) ^ 2 ≤ t ^ 2 :=
        pow_le_pow_left₀ (by positivity) ht_ge 2
      have hden : 9 * ((2 / (9 * η)) * σ ^ 2) ≤ 9 * t ^ 2 := by
        rw [gaussSafetyFactor_apply, mul_pow, Real.sq_sqrt (by positivity)] at hsq
        linarith
      calc 2 * (∫ x, x ^ 2 ∂μ) / (9 * t ^ 2)
          ≤ 2 * σ ^ 2 / (9 * t ^ 2) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 2 * σ ^ 2 / (9 * ((2 / (9 * η)) * σ ^ 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = η := by field_simp [hη.ne', hσ_pos.ne']
    change 1 - η ≤ 1 - μ.real {x | t < x}
    linarith

private lemma memLp_finset_sum_fun_local {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- **Product-space second-order cone halfspace guarantee**: for any finite product measure
`Measure.pi μ` with `IsSymmetricUnimodalZero (μ i)` and `MemLp id 2 (μ i)` for every `i`, any
`0 < η`, and any weights `w : ι → ℝ` satisfying
`c + gaussSafetyFactor η * √(∑ i, w i ^ 2 * ∫ x, x ^ 2 ∂μ i) ≤ 0`, one has
`1 - η ≤ (Measure.pi μ).real {ξ | c + ∑ i, w i * ξ i ≤ 0}`. -/
theorem measureReal_halfspace_pi_ge_of_gaussSafetyFactor {ι : Type*} [Fintype ι]
    {μ : ι → Measure ℝ} (hμ : ∀ i, IsSymmetricUnimodalZero (μ i))
    (hLp : ∀ i, MemLp id 2 (μ i)) (w : ι → ℝ) {c η : ℝ} (hη : 0 < η)
    (hsocp : c + gaussSafetyFactor η * Real.sqrt (∑ i, w i ^ 2 * ∫ x, x ^ 2 ∂μ i) ≤ 0) :
    1 - η ≤ (Measure.pi μ).real {ξ | c + ∑ i, w i * ξ i ≤ 0} := by
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ (hμ i).isProbabilityMeasure
  set L : (ι → ℝ) → ℝ := fun ξ ↦ ∑ i, w i * ξ i
  have hL_meas : Measurable L :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
  have hL_Lp_pi : MemLp L 2 (Measure.pi μ) :=
    memLp_finset_sum_fun_local Finset.univ fun i _ ↦
      ((hLp i).comp_measurePreserving (measurePreserving_eval μ i)).const_mul (w i)
  have hL_Lp_map : MemLp id 2 ((Measure.pi μ).map L) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hL_meas.aemeasurable).mpr hL_Lp_pi
  have hL_law : IsSymmetricUnimodalZero ((Measure.pi μ).map L) :=
    IsSymmetricUnimodalZero.map_linear_pi hμ w
  have hsum_nn : 0 ≤ ∑ i, w i ^ 2 * ∫ x, x ^ 2 ∂μ i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (integral_nonneg fun x ↦ sq_nonneg x)
  have hmom : ∫ x, x ^ 2 ∂((Measure.pi μ).map L) = ∑ i, w i ^ 2 * ∫ x, x ^ 2 ∂μ i := by
    rw [← hL_law.variance_id_eq_integral_sq hL_Lp_map,
      variance_map aemeasurable_id hL_meas.aemeasurable]
    have hfn : (id ∘ L) = ∑ i : ι, fun ξ : ι → ℝ ↦ w i * ξ i := by
      ext ξ; simp [L, Finset.sum_apply]
    rw [hfn, variance_sum_pi (X := fun i x ↦ w i * x) fun i ↦ (hLp i).const_mul (w i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (fun x : ℝ ↦ w i * x) = fun x ↦ w i * id x from rfl,
      variance_const_mul (w i) id (μ i), (hμ i).variance_id_eq_integral_sq (hLp i)]
  have hstep := hL_law.measureReal_Iic_ge_of_gaussSafetyFactor hL_Lp_map hη (Real.sqrt_nonneg _)
    (by rw [hmom, Real.sq_sqrt hsum_nn]) hsocp
  have hset_meas : MeasurableSet {x : ℝ | c + x ≤ 0} :=
    measurableSet_Iic.preimage (measurable_const.add measurable_id)
  rwa [measureReal_def, Measure.map_apply hL_meas hset_meas, ← measureReal_def] at hstep

/-- **Heterogeneous centered Laplace halfspace guarantee**: if `0 < b i` for all `i`, `0 < η`,
and `c + gaussSafetyFactor η * √(∑ i, 2 * b i ^ 2 * w i ^ 2) ≤ 0`, then
`1 - η ≤ (Measure.pi fun i ↦ TauCeti.Probability.laplaceMeasure 0 (b i)).real
{ξ | c + ∑ i, w i * ξ i ≤ 0}`. -/
theorem measureReal_halfspace_laplace_pi_ge_of_gaussSafetyFactor {ι : Type*} [Fintype ι]
    {b : ι → ℝ} (hb : ∀ i, 0 < b i) (w : ι → ℝ) {c η : ℝ} (hη : 0 < η)
    (hsocp : c + gaussSafetyFactor η * Real.sqrt (∑ i, 2 * b i ^ 2 * w i ^ 2) ≤ 0) :
    1 - η ≤ (Measure.pi fun i ↦ TauCeti.Probability.laplaceMeasure 0 (b i)).real
      {ξ | c + ∑ i, w i * ξ i ≤ 0} := by
  have hLp : ∀ i, MemLp id 2 (TauCeti.Probability.laplaceMeasure 0 (b i)) := fun i ↦ by
    refine (memLp_two_iff_integrable_sq
      (TauCeti.Probability.integrable_id_laplaceMeasure 0).aestronglyMeasurable).mpr ?_
    simpa using TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := b i) 0 2
  refine measureReal_halfspace_pi_ge_of_gaussSafetyFactor
    (fun i ↦ IsSymmetricUnimodalZero.of_laplaceMeasure (hb i)) hLp w hη ?_
  have hsum : (∑ i, w i ^ 2 * ∫ x, x ^ 2 ∂TauCeti.Probability.laplaceMeasure 0 (b i)) =
      ∑ i, 2 * b i ^ 2 * w i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmom := InformationTheory.integral_sq_sub_laplaceMeasure (hb i) 0
    simp only [sub_zero] at hmom
    rw [hmom]; ring
  rwa [hsum]

/-- **Multivariate `laplacePiMeasure` halfspace guarantee**: for location `m : ι → ℝ`, scale
`0 < b`, risk `0 < η`, and weights `w : ι → ℝ`, if
`c + (∑ i, w i * m i) + gaussSafetyFactor η * (√2 * b * √(∑ i, w i ^ 2)) ≤ 0`, then
`1 - η ≤ (InformationTheory.laplacePiMeasure m b).real {ξ | c + ∑ i, w i * ξ i ≤ 0}`. -/
theorem measureReal_halfspace_laplacePiMeasure_ge_of_gaussSafetyFactor {ι : Type*} [Fintype ι]
    (m w : ι → ℝ) {b η c : ℝ} (hb : 0 < b) (hη : 0 < η)
    (hsocp : c + (∑ i, w i * m i) +
      gaussSafetyFactor η * (Real.sqrt 2 * b * Real.sqrt (∑ i, w i ^ 2)) ≤ 0) :
    1 - η ≤ (InformationTheory.laplacePiMeasure m b).real {ξ | c + ∑ i, w i * ξ i ≤ 0} := by
  have hshift : InformationTheory.laplacePiMeasure m b =
      (InformationTheory.laplacePiMeasure 0 b).map (· + m) := by
    rw [InformationTheory.laplacePiMeasure_map_add_const, zero_add]
  have hmeas_add : Measurable (fun ξ : ι → ℝ ↦ ξ + m) := measurable_id.add measurable_const
  have hmeas_set : MeasurableSet {ξ : ι → ℝ | c + ∑ i, w i * ξ i ≤ 0} :=
    measurableSet_Iic.preimage (measurable_const.add
      (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)))
  rw [hshift, measureReal_def, Measure.map_apply hmeas_add hmeas_set, ← measureReal_def,
    InformationTheory.laplacePiMeasure_def]
  have hpre : (fun ξ : ι → ℝ ↦ ξ + m) ⁻¹' {ξ | c + ∑ i, w i * ξ i ≤ 0} =
      {ξ | (c + ∑ i, w i * m i) + ∑ i, w i * ξ i ≤ 0} := by
    ext ξ; simp only [Set.mem_preimage, Set.mem_ofPred, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    constructor <;> intro h <;> linarith
  rw [hpre]
  refine measureReal_halfspace_laplace_pi_ge_of_gaussSafetyFactor (fun _ ↦ hb) w hη ?_
  have hrad : Real.sqrt (∑ i, 2 * b ^ 2 * w i ^ 2) =
      Real.sqrt 2 * b * Real.sqrt (∑ i, w i ^ 2) := by
    rw [← Finset.mul_sum, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      Real.sqrt_sq hb.le]
  rwa [hrad]

/-! ### Exact uniform sharpness and zero-risk boundary refutation -/

/-- **Simultaneous exact sharpness of Gauss's inequality** on
`TauCeti.Probability.uniformMeasure (-1) 1`: at `t = 2 / 3` and `η = 1 / 6`, the second moment
is `1 / 3`, the two-sided `(4 / 9)` bound holds with equality (`1 / 3`), the one-sided `(2 / 9)`
bound holds with equality (`1 / 6`), and the `gaussSafetyFactor (1 / 6)` halfspace threshold holds
with equality (`5 / 6 = 1 - 1 / 6`). -/
theorem gauss_sharpness_uniformMeasure_neg_one_one :
    let μ := TauCeti.Probability.uniformMeasure (-1) 1
    IsSymmetricUnimodalZero μ ∧ (∫ x, x ^ 2 ∂μ) = 1 / 3 ∧
      μ.real {x | (2 / 3 : ℝ) ≤ |x|} = 4 * (∫ x, x ^ 2 ∂μ) / (9 * (2 / 3) ^ 2) ∧
      μ.real {x | (2 / 3 : ℝ) ≤ x} = 2 * (∫ x, x ^ 2 ∂μ) / (9 * (2 / 3) ^ 2) ∧
      -(2 / 3 : ℝ) + gaussSafetyFactor (1 / 6) * Real.sqrt (∫ x, x ^ 2 ∂μ) = 0 ∧
      μ.real {x | -(2 / 3 : ℝ) + x ≤ 0} = 1 - 1 / 6 := by
  intro μ
  have hsymm : IsSymmetricUnimodalZero μ := IsSymmetricUnimodalZero.of_uniformMeasure one_pos
  have := hsymm.isProbabilityMeasure
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hLp : MemLp id 2 μ := by
    refine (memLp_two_iff_integrable_sq
      (TauCeti.Probability.integrable_uniformMeasure
        ((continuousOn_id).integrableOn_compact isCompact_Icc |>.mono_set
          Set.Ioc_subset_Icc_self)).aestronglyMeasurable).mpr ?_
    exact TauCeti.Probability.integrable_uniformMeasure
      (((continuous_pow 2).continuousOn).integrableOn_compact isCompact_Icc |>.mono_set
        Set.Ioc_subset_Icc_self)
  have hmom : (∫ x, x ^ 2 ∂μ) = 1 / 3 := by
    rw [← hsymm.variance_id_eq_integral_sq hLp,
      TauCeti.Probability.variance_id_uniformMeasure hab.le]
    norm_num
  have h1 : μ.real {x | (2 / 3 : ℝ) ≤ x} = 1 / 6 := by
    change μ.real (Set.Ici (2 / 3)) = 1 / 6
    rw [measureReal_def, TauCeti.Probability.uniformMeasure_Ici hab (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have h2 : μ.real {x | (2 / 3 : ℝ) ≤ |x|} = 1 / 3 := by
    have hset : {x : ℝ | (2 / 3 : ℝ) ≤ |x|} = Set.Iic (-2 / 3) ∪ Set.Ici (2 / 3) := by
      ext x; simp only [Set.mem_ofPred, le_abs, Set.mem_union, Set.mem_Iic, Set.mem_Ici]
      constructor
      · rintro (h | h) <;> [right; left] <;> linarith
      · rintro (h | h) <;> [right; left] <;> linarith
    have hleft : μ.real (Set.Iic (-2 / 3)) = μ.real (Set.Ici (2 / 3)) := by
      conv_lhs => rw [← hsymm.map_neg]
      rw [measureReal_def, Measure.map_apply measurable_neg measurableSet_Iic]
      have hpre : Neg.neg ⁻¹' Set.Iic (-2 / 3 : ℝ) = Set.Ici (2 / 3) := by
        ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]; constructor <;>
          intro h <;> linarith
      rw [hpre, ← measureReal_def]
    rw [hset, measureReal_union (Set.disjoint_iff.mpr fun x ⟨ha, hb⟩ ↦ by linarith [ha.out, hb.out])
      measurableSet_Ici, hleft]
    change μ.real {x | (2 / 3 : ℝ) ≤ x} + μ.real {x | (2 / 3 : ℝ) ≤ x} = 1 / 3
    linarith [h1]
  have hmargin : -(2 / 3 : ℝ) + gaussSafetyFactor (1 / 6) * Real.sqrt (1 / 3) = 0 := by
    rw [gaussSafetyFactor_apply, ← Real.sqrt_mul (by norm_num),
      show (2 / (9 * (1 / 6)) * (1 / 3) : ℝ) = (2 / 3) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hhalf : μ.real {x | -(2 / 3 : ℝ) + x ≤ 0} = 1 - 1 / 6 := by
    have hset : {x : ℝ | -(2 / 3 : ℝ) + x ≤ 0} = (Set.Ioi (2 / 3))ᶜ := by
      ext x; simp only [Set.mem_ofPred, Set.mem_compl_iff, Set.mem_Ioi, not_lt]
      constructor <;> intro h <;> linarith
    have : NullSingletonClass μ := ⟨fun x ↦ by
      dsimp only [μ]; rw [TauCeti.Probability.uniformMeasure_eq_withDensity,
        withDensity_apply _ (measurableSet_singleton x)]; simp⟩
    have hioi : μ.real (Set.Ioi (2 / 3)) = 1 / 6 := by
      rw [measureReal_def, measure_congr Ioi_ae_eq_Ici, ← measureReal_def]; exact h1
    rw [hset, probReal_compl_eq_one_sub measurableSet_Ioi, hioi]
  refine ⟨hsymm, hmom, ?_, ?_, ?_, hhalf⟩
  · rw [h2, hmom]; norm_num
  · rw [h1, hmom]; norm_num
  · rw [hmom]; exact hmargin

/-- **Boundary failure at `η = 0`**: under `Real.sqrt (2 / (9 * 0)) = 0`, the condition `0 < η`
in `measureReal_Iic_ge_of_gaussSafetyFactor` cannot be relaxed to `0 ≤ η`, as witnessed by
`TauCeti.Probability.laplaceMeasure 0 1` at `c = 0` where `{x | 0 + x ≤ 0}` has measure
`1 / 2 < 1`. -/
theorem not_measureReal_Iic_ge_one_laplaceMeasure_at_eta_zero :
    (0 : ℝ) + gaussSafetyFactor 0 *
        Real.sqrt (∫ x, x ^ 2 ∂TauCeti.Probability.laplaceMeasure 0 1) ≤ 0 ∧
      (TauCeti.Probability.laplaceMeasure 0 1).real {x | (0 : ℝ) + x ≤ 0} < 1 - 0 := by
  refine ⟨by simp [gaussSafetyFactor_apply], ?_⟩
  have heq : {x : ℝ | (0 : ℝ) + x ≤ 0} = Set.Iic 0 := by ext x; simp
  rw [heq, TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le one_pos le_rfl]
  norm_num

end PaperLib.ProbabilityTheory
