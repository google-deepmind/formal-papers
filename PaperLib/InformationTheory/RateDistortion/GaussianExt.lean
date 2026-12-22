module

public import PaperLib.InformationTheory.RateDistortion.BasicExtra
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Rate–Distortion Theory for Multivariate Gaussian Sources

Exact rate–distortion theory of univariate and multivariate Gaussian sources under squared
Euclidean distortion $\rho(x, \hat{x}) = \|x - \hat{x}\|^2$.

## Main declarations
- `InformationTheory.RateDistortion.squaredEuclideanDistortion`,
  `InformationTheory.RateDistortion.waterFillDistortion`,
  `InformationTheory.RateDistortion.waterFillLevel`.
- `InformationTheory.RateDistortion.mutualInfo_gaussianReal_backwardCoupling`,
  `InformationTheory.RateDistortion.rateDistortion_gaussianReal` (and zero-variance /
  zero-distortion cases).
- `InformationTheory.RateDistortion.rateDistortion_multivariateGaussian_eq_rateDistortion_pi`,
  `InformationTheory.RateDistortion.rateDistortion_multivariateGaussian_of_waterFill`,
  `InformationTheory.RateDistortion.rateDistortion_multivariateGaussian`,
  `InformationTheory.RateDistortion.rateDistortion_multivariateGaussian_of_div_le`,
  `InformationTheory.RateDistortion.rateDistortion_multivariateGaussian_of_div_le_det`.
- `InformationTheory.RateDistortion.rateDistortion_multivariateGaussian_mono` and `Fin 2` regime
  witnesses.

## References

* Eric Wendel, John Baillieul, Joseph Hollmann, *On the complexity of linear systems: an
  approach via rate distortion theory and emulating systems*, arXiv:2306.02435 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace InformationTheory

namespace RateDistortion

/-! ### 1. Squared Euclidean distortion and positive logarithm -/

section DistortionAndPosLog

/-- Squared Euclidean (or seminorm) distortion `‖x - y‖ ^ 2`. -/
def squaredEuclideanDistortion {E : Type*} [SeminormedAddCommGroup E] (x y : E) : ℝ := ‖x - y‖ ^ 2

/-- Unapplied definitional equality for `squaredEuclideanDistortion`. -/
theorem squaredEuclideanDistortion_def {E : Type*} [SeminormedAddCommGroup E] :
    (squaredEuclideanDistortion (E := E)) = fun x y ↦ ‖x - y‖ ^ 2 := (rfl)

/-- Pointwise evaluation of `squaredEuclideanDistortion`. -/
@[simp, grind =] theorem squaredEuclideanDistortion_apply {E : Type*} [SeminormedAddCommGroup E]
    (x y : E) : squaredEuclideanDistortion x y = ‖x - y‖ ^ 2 := (rfl)

/-- Squared Euclidean distortion is everywhere nonnegative. -/
theorem squaredEuclideanDistortion_nonneg {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    0 ≤ squaredEuclideanDistortion x y := sq_nonneg _

/-- Squared Euclidean distortion is symmetric. -/
theorem squaredEuclideanDistortion_comm {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    squaredEuclideanDistortion x y = squaredEuclideanDistortion y x := by
  simp only [squaredEuclideanDistortion_apply, norm_sub_rev]

/-- Squared Euclidean distortion vanishes on the diagonal. -/
theorem squaredEuclideanDistortion_self {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    squaredEuclideanDistortion x x = 0 := by simp [squaredEuclideanDistortion_apply]

/-- On `ℝ`, squared Euclidean distortion coincides with `(x - y) ^ 2`. -/
theorem squaredEuclideanDistortion_real (x y : ℝ) :
    squaredEuclideanDistortion x y = (x - y) ^ 2 := by simp [squaredEuclideanDistortion_apply]

/-- On `EuclideanSpace ℝ ι`, squared Euclidean distortion equals the coordinate sum of squares. -/
theorem squaredEuclideanDistortion_euclideanSpace {ι : Type*} [Fintype ι]
    (x y : EuclideanSpace ℝ ι) :
    squaredEuclideanDistortion x y = ∑ i : ι, (x i - y i) ^ 2 := by
  rw [squaredEuclideanDistortion_apply, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Squared Euclidean distortion is jointly measurable on second-countable Borel spaces. -/
theorem measurable_squaredEuclideanDistortion {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] :
    Measurable (Function.uncurry (squaredEuclideanDistortion (E := E))) :=
  ((continuous_fst.sub continuous_snd).norm.pow 2).measurable

/-- Squared Euclidean distortion is preserved by isometric equivalences. -/
theorem squaredEuclideanDistortion_map_isometry {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (e : E ≃ᵢ F) (x y : E) :
    squaredEuclideanDistortion (e x) (e y) = squaredEuclideanDistortion x y := by
  simp only [squaredEuclideanDistortion_apply, ← dist_eq_norm, e.dist_eq]

private lemma posLog_div_self (x : ℝ) : Real.posLog (x / x) = 0 := by
  by_cases h : x = 0 <;> simp [h, Real.posLog_zero, Real.posLog_one]

end DistortionAndPosLog

/-! ### 2. Scalar Gaussian rate–distortion function -/

section ScalarGaussian

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν :=
  le_antisymm (klDiv_map_le μ ν e.measurable) (by
    have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
    rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h)

private lemma isProbabilityMeasure_map_of_measurable {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → Y} (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma measurable_sub_sq_real :
    Measurable (Function.uncurry fun x y : ℝ ↦ (x - y) ^ 2) :=
  (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2).measurable

private lemma measurable_ofReal_sub_sq :
    Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal ((p.1 - p.2) ^ 2) :=
  ENNReal.measurable_ofReal.comp measurable_sub_sq_real

private lemma measurable_gaussianPDF_snd_fst (v : ℝ≥0) :
    Measurable fun p : ℝ × ℝ ↦ gaussianPDF p.2 v p.1 :=
  (by simp only [gaussianPDFReal]; fun_prop :
    Continuous fun p : ℝ × ℝ ↦ gaussianPDFReal p.2 v p.1).measurable.ennreal_ofReal

private lemma lintegral_sq_gaussianReal_zero (v : ℝ≥0) :
    ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂gaussianReal 0 v = ENNReal.ofReal (v : ℝ) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
      (by simpa only [id_eq] using (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
    integral_sq_gaussianReal, zero_pow (by norm_num : 2 ≠ 0), add_zero]

private lemma integrable_sub_sq_of_expectedDistortion_ne_top {π : Measure (ℝ × ℝ)}
    (hfin : expectedDistortion (fun x y : ℝ ↦ (x - y) ^ 2) π ≠ ∞) :
    Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) π := by
  refine ⟨(by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2).aestronglyMeasurable, ?_⟩
  have hlt := hfin.lt_top; rw [expectedDistortion_def] at hlt
  exact (lintegral_mono fun p ↦ by rw [Real.eNorm_eq_ofReal (sq_nonneg _)]).trans_lt hlt

private noncomputable def scalarQuadLogRatio (m : ℝ) (v w : ℝ≥0) (p : ℝ × ℝ) : ℝ :=
  2⁻¹ * Real.log ((w : ℝ) / v) - (p.1 - m) ^ 2 / (2 * v) + (p.1 - p.2) ^ 2 / (2 * w)

private noncomputable def reverseGaussRef (w : ℝ≥0) (π : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  (volume.prod π.snd).withDensity fun p ↦ gaussianPDF p.2 w p.1

private lemma measurable_scalarQuadLogRatio (m : ℝ) (v w : ℝ≥0) :
    Measurable (scalarQuadLogRatio m v w) := by unfold scalarQuadLogRatio; fun_prop

private lemma gaussianPDF_eq_mul_exp_scalar (m : ℝ) {v w : ℝ≥0} (hv : v ≠ 0) (hw : w ≠ 0)
    (p : ℝ × ℝ) :
    gaussianPDF m v p.1 =
      gaussianPDF p.2 w p.1 * ENNReal.ofReal (Real.exp (scalarQuadLogRatio m v w p)) := by
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hw' : (0 : ℝ) < w := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hw)
  simp only [gaussianPDF, scalarQuadLogRatio]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]; congr 1
  rw [gaussianPDFReal, gaussianPDFReal, Real.exp_add, Real.exp_sub, mul_comm (2⁻¹ : ℝ),
    ← Real.rpow_def_of_pos (div_pos hw' hv'), show (2⁻¹ : ℝ) = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, Real.sqrt_div hw'.le,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    neg_div, Real.exp_neg, neg_div, Real.exp_neg]
  field_simp [show Real.sqrt (2 * Real.pi) ≠ 0 by positivity,
    show Real.sqrt (w : ℝ) ≠ 0 by positivity, show Real.sqrt (v : ℝ) ≠ 0 by positivity,
    Real.exp_ne_zero]

private lemma reverse_gaussian_ref {m : ℝ} {v w : ℝ≥0} (hv : v ≠ 0) (hw : w ≠ 0)
    (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π] (hfst : π.fst = gaussianReal m v) :
    IsProbabilityMeasure (reverseGaussRef w π) ∧
      π.fst.prod π.snd = (reverseGaussRef w π).withDensity
        (fun p ↦ ENNReal.ofReal (Real.exp (scalarQuadLogRatio m v w p))) ∧
      reverseGaussRef w π = (π.fst.prod π.snd).withDensity
        (fun p ↦ ENNReal.ofReal (Real.exp (-scalarQuadLogRatio m v w p))) := by
  have hg := measurable_gaussianPDF_snd_fst w
  have hexp : Measurable fun p ↦ ENNReal.ofReal (Real.exp (scalarQuadLogRatio m v w p)) :=
    (Real.continuous_exp.measurable.comp (measurable_scalarQuadLogRatio m v w)).ennreal_ofReal
  have hexp' : Measurable fun p ↦ ENNReal.ofReal (Real.exp (-scalarQuadLogRatio m v w p)) :=
    (Real.continuous_exp.measurable.comp (measurable_scalarQuadLogRatio m v w).neg).ennreal_ofReal
  have hμ_Q : π.fst.prod π.snd = (reverseGaussRef w π).withDensity
      fun p ↦ ENNReal.ofReal (Real.exp (scalarQuadLogRatio m v w p)) := by
    rw [reverseGaussRef, hfst, gaussianReal_of_var_ne_zero m hv,
      MeasureTheory.prod_withDensity_left (measurable_gaussianPDF m v),
      show (fun p : ℝ × ℝ ↦ gaussianPDF m v p.1) = (fun p ↦ gaussianPDF p.2 w p.1) *
          fun p ↦ ENNReal.ofReal (Real.exp (scalarQuadLogRatio m v w p)) from
        funext (gaussianPDF_eq_mul_exp_scalar m hv hw),
      MeasureTheory.withDensity_mul (volume.prod π.snd) hg hexp]
  refine ⟨⟨by
    rw [reverseGaussRef, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_prod_symm _ hg.aemeasurable]
    simp [lintegral_gaussianPDF_eq_one _ hw, measure_univ]⟩, hμ_Q, ?_⟩
  rw [hμ_Q, ← MeasureTheory.withDensity_mul _ hexp hexp',
    show ((fun p ↦ ENNReal.ofReal (Real.exp (scalarQuadLogRatio m v w p))) *
        fun p ↦ ENNReal.ofReal (Real.exp (-scalarQuadLogRatio m v w p))) = 1 from funext fun p ↦ by
      simp [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add], withDensity_one]

private lemma integrable_and_integral_quad_scalar {m : ℝ} {v w : ℝ≥0} (hv : v ≠ 0) (hw : w ≠ 0)
    {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π] (hfst : π.fst = gaussianReal m v)
    (hint_xy : Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) π) :
    Integrable (scalarQuadLogRatio m v w) π ∧
      ∫ p, scalarQuadLogRatio m v w p ∂π =
        -(2⁻¹ * Real.log ((v : ℝ) / w) + ((w : ℝ) - ∫ p, (p.1 - p.2) ^ 2 ∂π) / (2 * w)) := by
  have hint_x : Integrable (fun p : ℝ × ℝ ↦ (p.1 - m) ^ 2) π :=
    ((show Integrable (fun x : ℝ ↦ (x - m) ^ 2) (π.map Prod.fst) by
      rw [← Measure.fst, hfst]; exact integrable_sub_sq_of_memLp_two (memLp_id_gaussianReal 2) m
    ).comp_measurable measurable_fst)
  have hint_x_eq : ∫ p, (p.1 - m) ^ 2 ∂π = (v : ℝ) := by
    rw [show ∫ p, (p.1 - m) ^ 2 ∂π = ∫ x, (x - m) ^ 2 ∂π.fst from
        (integral_map measurable_fst.aemeasurable
          (by fun_prop : Continuous fun x : ℝ ↦ (x - m) ^ 2).aestronglyMeasurable).symm,
      hfst, integral_sub_sq_eq_variance_add_sq (memLp_id_gaussianReal 2) m,
      variance_id_gaussianReal, integral_id_gaussianReal]; ring
  have hsub : Integrable
      (fun p : ℝ × ℝ ↦ 2⁻¹ * Real.log ((w : ℝ) / v) - (p.1 - m) ^ 2 / (2 * v)) π :=
    (integrable_const _).sub (hint_x.div_const _)
  refine ⟨hsub.add (hint_xy.div_const _), ?_⟩
  change ∫ p, ((2⁻¹ * Real.log ((w : ℝ) / v) - (p.1 - m) ^ 2 / (2 * v)) +
      (p.1 - p.2) ^ 2 / (2 * w)) ∂π = _
  rw [integral_add hsub (hint_xy.div_const _),
    integral_sub (integrable_const _) (hint_x.div_const _), integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_div, integral_div, hint_x_eq,
    show Real.log ((w : ℝ) / v) = -Real.log ((v : ℝ) / w) by rw [← Real.log_inv, inv_div]]
  field_simp [NNReal.coe_ne_zero.mpr hv, NNReal.coe_ne_zero.mpr hw]; ring

private lemma scalar_mutualInfo_lower_bound {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {θ : ℝ} (hθ : 0 < θ)
    (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π] (hfst : π.fst = gaussianReal m v)
    (hfin_dist : expectedDistortion (fun x y : ℝ ↦ (x - y) ^ 2) π ≠ ∞)
    (hfin_mi : mutualInfo π ≠ ∞) :
    2⁻¹ * Real.log ((v : ℝ) / θ) + (θ - ∫ p, (p.1 - p.2) ^ 2 ∂π) / (2 * θ) ≤
      (mutualInfo π).toReal := by
  let w : ℝ≥0 := Real.toNNReal θ
  have hw_coe : (w : ℝ) = θ := Real.coe_toNNReal θ hθ.le
  have hw : w ≠ 0 := NNReal.coe_ne_zero.mp (hw_coe.symm ▸ hθ.ne')
  obtain ⟨_, hμ_Q, _⟩ := reverse_gaussian_ref hv hw π hfst
  obtain ⟨hπ_ac_μ, hllr_πμ_int⟩ :=
    klDiv_ne_top_iff.mp (show klDiv π (π.fst.prod π.snd) ≠ ∞ by rwa [← mutualInfo_def])
  have hπ_ac_Q : π ≪ reverseGaussRef w π :=
    hπ_ac_μ.trans (by rw [hμ_Q]; exact withDensity_absolutelyContinuous _ _)
  have hllr_μQ_π : llr (π.fst.prod π.snd) (reverseGaussRef w π) =ᵐ[π] scalarQuadLogRatio m v w :=
    hπ_ac_Q.ae_le (by
      rw [hμ_Q]
      exact TauCeti.llr_withDensity_exp (measurable_scalarQuadLogRatio m v w).aemeasurable)
  have hadd := TauCeti.llr_add_llr hπ_ac_μ hπ_ac_Q
  obtain ⟨hint_φ, hint_φ_eq⟩ := integrable_and_integral_quad_scalar hv hw hfst
    (integrable_sub_sq_of_expectedDistortion_ne_top hfin_dist)
  have hint_μQ := (integrable_congr hllr_μQ_π).mpr hint_φ
  have hkl : 0 ≤ (klDiv π (reverseGaussRef w π)).toReal := ENNReal.toReal_nonneg
  rw [toReal_klDiv hπ_ac_Q ((integrable_congr hadd).mp (hllr_πμ_int.add hint_μQ)), probReal_univ,
    probReal_univ, add_sub_cancel_right, ← integral_congr_ae hadd] at hkl
  simp_rw [Pi.add_apply] at hkl
  rw [integral_add hllr_πμ_int hint_μQ, integral_congr_ae hllr_μQ_π, hint_φ_eq, hw_coe,
    show ∫ p, llr π (π.fst.prod π.snd) p ∂π = (mutualInfo π).toReal from by
      rw [mutualInfo_def, toReal_klDiv hπ_ac_μ hllr_πμ_int]; simp] at hkl
  linarith

private lemma map_add_fst_eq_withDensity (m : ℝ) (w : ℝ≥0) {dNN : ℝ≥0} (hdNN : dNN ≠ 0) :
    ((gaussianReal m w).prod (gaussianReal 0 dNN)).map (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1)) =
      (volume.prod (gaussianReal m w)).withDensity fun p ↦ gaussianPDF p.2 dNN p.1 := by
  have hf : Measurable fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1) := by fun_prop
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.map_apply hf (hA.prod hB), Measure.prod_apply (hf (hA.prod hB)),
    withDensity_apply _ (hA.prod hB),
    setLIntegral_prod_symm _ (measurable_gaussianPDF_snd_fst dNN).aemeasurable,
    ← lintegral_indicator hB]; refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ B
  · rw [Set.indicator_of_mem hy,
      show Prod.mk y ⁻¹' ((fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1)) ⁻¹' (A ×ˢ B)) = (y + ·) ⁻¹' A by
        ext z; simp [hy],
      ← Measure.map_apply (measurable_const_add y) hA, gaussianReal_map_const_add, zero_add,
      gaussianReal_of_var_ne_zero y hdNN, withDensity_apply _ hA]
  · simp [hy, show Prod.mk y ⁻¹' ((fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1)) ⁻¹' (A ×ˢ B)) = ∅ by
      ext z; simp [hy]]

/-- Exact mutual information of the additive Gaussian backward test-channel coupling
`((gaussianReal m w).prod (gaussianReal 0 d)).map (fun p ↦ (p.1 + p.2, p.1))`: for any mean `m`,
reconstruction variance `w`, and positive distortion variance `d ≠ 0`,
`mutualInfo π = ENNReal.ofReal (2⁻¹ * Real.log (((w + d : ℝ≥0) : ℝ) / d))`. -/
theorem mutualInfo_gaussianReal_backwardCoupling (m : ℝ) (w : ℝ≥0) {d : ℝ≥0} (hd : d ≠ 0) :
    mutualInfo (((gaussianReal m w).prod (gaussianReal 0 d)).map
      fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1)) =
      ENNReal.ofReal (2⁻¹ * Real.log (((w + d : ℝ≥0) : ℝ) / (d : ℝ))) := by
  set v : ℝ≥0 := w + d
  have hv : v ≠ 0 := by simp [v, hd]
  have hd_pos : (0 : ℝ) < d := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hd)
  have hf : Measurable fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1) := by fun_prop
  set π := ((gaussianReal m w).prod (gaussianReal 0 d)).map fun p ↦ (p.1 + p.2, p.1)
  have hπ_prob : IsProbabilityMeasure π := isProbabilityMeasure_map_of_measurable hf
  have hπ_fst : π.fst = gaussianReal m v := by
    rw [Measure.fst, Measure.map_map measurable_fst hf]
    change (gaussianReal m w) ∗ (gaussianReal 0 d) = gaussianReal m v
    rw [gaussianReal_conv_gaussianReal, add_zero]
  have hπ_snd : π.snd = gaussianReal m w := by
    rw [Measure.snd, Measure.map_map measurable_snd hf]
    change ((gaussianReal m w).prod (gaussianReal 0 d)).map Prod.fst = _
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hdist_eq : expectedDistortion (fun x y : ℝ ↦ (x - y) ^ 2) π = ENNReal.ofReal (d : ℝ) := by
    rw [expectedDistortion_def, lintegral_map measurable_ofReal_sub_sq hf]
    simp only [add_sub_cancel_left]
    rw [lintegral_prod_symm (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 ^ 2))
      (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const 2)).aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one, lintegral_sq_gaussianReal_zero]
  have hdist_ne_top := hdist_eq ▸ ENNReal.ofReal_ne_top; set μref := π.fst.prod π.snd
  obtain ⟨_, _, hQ_μ⟩ := reverse_gaussian_ref hv hd π hπ_fst
  have hπ_eq_μ : π = μref.withDensity
      fun p ↦ ENNReal.ofReal (Real.exp (-scalarQuadLogRatio m v d p)) := by
    rw [show μref = π.fst.prod π.snd from rfl, ← hQ_μ, reverseGaussRef, hπ_snd]
    exact map_add_fst_eq_withDensity m w hd
  have hπ_ac : π ≪ μref := by rw [hπ_eq_μ]; exact withDensity_absolutelyContinuous _ _
  have hllr : llr π μref =ᵐ[π] fun p ↦ -scalarQuadLogRatio m v d p := hπ_ac.ae_le (by
    rw [hπ_eq_μ]; exact TauCeti.llr_withDensity_exp
      (measurable_scalarQuadLogRatio m v d).neg.aemeasurable)
  obtain ⟨hint_φ, hint_φ_eq⟩ := integrable_and_integral_quad_scalar hv hd hπ_fst
    (integrable_sub_sq_of_expectedDistortion_ne_top hdist_ne_top)
  have hint_llr : Integrable (llr π μref) π := (integrable_congr hllr).mpr hint_φ.neg
  have hmi_ne_top : mutualInfo π ≠ ∞ := by rw [mutualInfo_def]; exact klDiv_ne_top hπ_ac hint_llr
  rw [← ENNReal.ofReal_toReal hmi_ne_top, mutualInfo_def, show π.fst.prod π.snd = μref from rfl,
    toReal_klDiv hπ_ac hint_llr, probReal_univ, probReal_univ, add_sub_cancel_right,
    integral_congr_ae hllr, integral_neg, hint_φ_eq,
    show ∫ p, (p.1 - p.2) ^ 2 ∂π = (d : ℝ) by
      rw [← toReal_expectedDistortion_of_integrable (fun _ _ ↦ sq_nonneg _)
        (integrable_sub_sq_of_expectedDistortion_ne_top hdist_ne_top),
        hdist_eq, ENNReal.toReal_ofReal hd_pos.le]]
  simp [v]

private lemma scalar_backward_coupling {m : ℝ} {v : ℝ≥0} {D : ℝ} (hD : 0 < D) (hDv : D < v) :
    ∃ π : Measure (ℝ × ℝ), IsProbabilityMeasure π ∧ π.fst = gaussianReal m v ∧
      expectedDistortion (fun x y : ℝ ↦ (x - y) ^ 2) π ≤ ENNReal.ofReal D ∧
      mutualInfo π = ENNReal.ofReal (2⁻¹ * Real.log ((v : ℝ) / D)) := by
  set dNN : ℝ≥0 := Real.toNNReal D; set w : ℝ≥0 := Real.toNNReal ((v : ℝ) - D)
  have hdNN_coe : (dNN : ℝ) = D := Real.coe_toNNReal D hD.le
  have hdNN_ne : dNN ≠ 0 := NNReal.coe_ne_zero.mp (hdNN_coe.symm ▸ hD.ne')
  have hwd : w + dNN = v := NNReal.coe_injective (by
    simp [w, Real.coe_toNNReal _ (by linarith : 0 ≤ (v : ℝ) - D), hdNN_coe])
  have hf : Measurable fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1) := by fun_prop
  set π := ((gaussianReal m w).prod (gaussianReal 0 dNN)).map fun p ↦ (p.1 + p.2, p.1)
  refine ⟨π, isProbabilityMeasure_map_of_measurable hf, ?_, ?_, ?_⟩
  · rw [Measure.fst, Measure.map_map measurable_fst hf]
    change (gaussianReal m w) ∗ (gaussianReal 0 dNN) = gaussianReal m v
    rw [gaussianReal_conv_gaussianReal, add_zero, hwd]
  · rw [expectedDistortion_def, lintegral_map measurable_ofReal_sub_sq hf]
    simp only [add_sub_cancel_left]
    rw [lintegral_prod_symm (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 ^ 2))
      (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const 2)).aemeasurable]
    simp [lintegral_sq_gaussianReal_zero, hdNN_coe]
  · simpa only [hwd, hdNN_coe] using mutualInfo_gaussianReal_backwardCoupling m w hdNN_ne

/-- A degenerate univariate Gaussian (`v = 0`) is a Dirac mass and has rate–distortion `0` for
every distortion threshold `D`. -/
theorem rateDistortion_gaussianReal_zero_var (m D : ℝ) :
    rateDistortion (gaussianReal m 0) (fun x y : ℝ ↦ (x - y) ^ 2) D = 0 := by
  refine rateDistortion_eq_zero_of_const_le measurable_sub_sq_real m ?_
  have hm : Measurable fun x : ℝ ↦ ENNReal.ofReal ((x - m) ^ 2) :=
    ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun x : ℝ ↦ (x - m) ^ 2).measurable
  rw [gaussianReal_zero_var, lintegral_dirac' m hm]; simp

/-- A nondegenerate univariate Gaussian (`v ≠ 0`) requires infinite rate at zero distortion. -/
theorem rateDistortion_gaussianReal_zero (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    rateDistortion (gaussianReal m v) (fun x y : ℝ ↦ (x - y) ^ 2) 0 = ∞ := by
  rw [← top_le_iff, le_rateDistortion_iff]; intro π hprob hfst hdist
  rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero, expectedDistortion_def] at hdist
  let Δ : Set (ℝ × ℝ) := {p | p.1 = p.2}
  have hΔ : MeasurableSet Δ := (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hπ_Δ : π Δ = 1 := by
    have hcompl : π Δᶜ = 0 := ae_iff.mp (by
      filter_upwards [(lintegral_eq_zero_iff measurable_ofReal_sub_sq).mp hdist] with p hp
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm (ENNReal.ofReal_eq_zero.mp hp) (sq_nonneg _))))
    have h1 := measure_add_measure_compl (μ := π) hΔ; rwa [hcompl, add_zero, measure_univ] at h1
  have hprod_Δ : (π.fst.prod π.snd) Δ = 0 := by
    rw [Measure.prod_apply_symm hΔ]; simp [fun y : ℝ ↦ show π.fst ((·, y) ⁻¹' Δ) = 0 by
      rw [show ((·, y) ⁻¹' Δ) = {y} by ext x; simp [Δ], hfst]
      exact gaussianReal_absolutelyContinuous m hv (by simp : volume ({y} : Set ℝ) = 0)]
  rw [mutualInfo_def, klDiv_of_not_ac fun hac ↦ one_ne_zero (hπ_Δ.symm.trans (hac hprod_Δ))]

/-- **Scalar Gaussian rate–distortion theorem**: for any mean `m : ℝ`, variance `v : ℝ≥0`, and
positive distortion threshold `D > 0`,
`rateDistortion (gaussianReal m v) (fun x y ↦ (x - y) ^ 2) D =
  ENNReal.ofReal (2⁻¹ * Real.posLog (v / D))`. -/
theorem rateDistortion_gaussianReal (m : ℝ) (v : ℝ≥0) {D : ℝ} (hD : 0 < D) :
    rateDistortion (gaussianReal m v) (fun x y : ℝ ↦ (x - y) ^ 2) D =
      ENNReal.ofReal (2⁻¹ * Real.posLog ((v : ℝ) / D)) := by
  by_cases hDv : (v : ℝ) ≤ D
  · rw [(Real.posLog_eq_zero_iff _).mpr
        (by rw [abs_of_nonneg (div_nonneg v.coe_nonneg hD.le)]; exact (div_le_one hD).mpr hDv),
      mul_zero, ENNReal.ofReal_zero]
    refine rateDistortion_eq_zero_of_const_le measurable_sub_sq_real m ?_
    rw [← ofReal_integral_eq_lintegral_ofReal
        (integrable_sub_sq_of_memLp_two (memLp_id_gaussianReal 2) m)
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
      integral_sub_sq_eq_variance_add_sq (memLp_id_gaussianReal 2) m,
      variance_id_gaussianReal, integral_id_gaussianReal]; simpa using ENNReal.ofReal_le_ofReal hDv
  · have hDv' := not_le.mp hDv; have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (hD.trans hDv').ne'
    rw [Real.posLog_eq_log (le_trans ((one_le_div hD).mpr hDv'.le) (le_abs_self _))]
    refine le_antisymm ?_ (le_rateDistortion_iff.mpr fun π hprob hfst hdist ↦ ?_)
    · obtain ⟨π, _, hfst, hdist, hmi⟩ := scalar_backward_coupling (m := m) hD hDv'
      exact (rateDistortion_le_of_coupling π hfst hdist).trans hmi.le
    · by_cases htop : mutualInfo π = ∞; · simp [htop]
      have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdist
      have hd_le : ∫ p, (p.1 - p.2) ^ 2 ∂π ≤ D := by
        have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist
        rwa [toReal_expectedDistortion_of_integrable (fun _ _ ↦ sq_nonneg _)
          (integrable_sub_sq_of_expectedDistortion_ne_top hfin), ENNReal.toReal_ofReal hD.le] at hto
      rw [← ENNReal.ofReal_toReal htop]
      exact ENNReal.ofReal_le_ofReal (by
        linarith [scalar_mutualInfo_lower_bound hv hD π hfst hfin htop,
          show 0 ≤ (D - ∫ p, (p.1 - p.2) ^ 2 ∂π) / (2 * D) from
            div_nonneg (sub_nonneg.mpr hd_le) (by positivity)])

/-- Scalar Gaussian rate–distortion theorem stated with `squaredEuclideanDistortion`. -/
theorem rateDistortion_gaussianReal_squaredEuclidean (m : ℝ) (v : ℝ≥0) {D : ℝ} (hD : 0 < D) :
    rateDistortion (gaussianReal m v) squaredEuclideanDistortion D =
      ENNReal.ofReal (2⁻¹ * Real.posLog ((v : ℝ) / D)) := by
  rw [show (squaredEuclideanDistortion (E := ℝ)) = fun x y : ℝ ↦ (x - y) ^ 2 from
    funext₂ squaredEuclideanDistortion_real]; exact rateDistortion_gaussianReal m v hD

end ScalarGaussian

/-! ### 3. Reverse water-filling level and distortion allocation -/

section WaterFilling

/-- Reverse water-filling coordinate distortion `min θ (σSq i)` at level `θ`. -/
def waterFillDistortion {ι : Type*} (σSq : ι → ℝ) (θ : ℝ) (i : ι) : ℝ := min θ (σSq i)

/-- Unapplied definitional equality for `waterFillDistortion`. -/
theorem waterFillDistortion_def {ι : Type*} (σSq : ι → ℝ) (θ : ℝ) :
    waterFillDistortion σSq θ = fun i ↦ min θ (σSq i) := (rfl)

/-- Pointwise evaluation of `waterFillDistortion`. -/
@[simp, grind =] theorem waterFillDistortion_apply {ι : Type*} (σSq : ι → ℝ) (θ : ℝ) (i : ι) :
    waterFillDistortion σSq θ i = min θ (σSq i) := (rfl)

variable {ι : Type*} [Fintype ι]

/-- Existence of a nonnegative reverse water-filling level `θ` achieving total distortion `D`
whenever `0 ≤ D ≤ ∑ i, σSq i` for nonnegative variances `σSq`. -/
theorem exists_waterFillLevel {σSq : ι → ℝ} (hσ : ∀ i, 0 ≤ σSq i) {D : ℝ}
    (hD0 : 0 ≤ D) (hDS : D ≤ ∑ i, σSq i) :
    ∃ θ : ℝ, 0 ≤ θ ∧ ∑ i, waterFillDistortion σSq θ i = D := by
  have hc : Continuous fun θ : ℝ ↦ ∑ i, waterFillDistortion σSq θ i := by
    simp only [waterFillDistortion_apply]; fun_prop
  obtain ⟨θ, hθ, heq⟩ := intermediate_value_Icc (b := ∑ i, σSq i) (Finset.sum_nonneg fun i _ ↦ hσ i)
    hc.continuousOn (by
      simp only [waterFillDistortion_apply]
      rw [Finset.sum_eq_zero fun i _ ↦ min_eq_left (hσ i), Finset.sum_congr rfl fun i _ ↦
        min_eq_right (Finset.single_le_sum (fun j _ ↦ hσ j) (Finset.mem_univ i))]
      exact ⟨hD0, hDS⟩)
  exact ⟨θ, hθ.1, heq⟩

/-- Canonical reverse water-filling level `θ ≥ 0` solving
`∑ i, min θ (σSq i) = min (max D 0) (∑ i, σSq i)`. -/
noncomputable def waterFillLevel (σSq : ι → ℝ) (D : ℝ) : ℝ := by
  classical
  exact if h : ∃ θ, 0 ≤ θ ∧ ∑ i, waterFillDistortion σSq θ i = min (max D 0) (∑ i, σSq i)
    then Classical.choose h else 0

/-- `waterFillLevel` is always nonnegative. -/
theorem waterFillLevel_nonneg (σSq : ι → ℝ) (D : ℝ) : 0 ≤ waterFillLevel σSq D := by
  rw [waterFillLevel]; split_ifs with h; exacts [(Classical.choose_spec h).1, le_rfl]

private lemma sum_waterFillDistortion_waterFillLevel_clamped {σSq : ι → ℝ} (hσ : ∀ i, 0 ≤ σSq i)
    (D : ℝ) :
    ∑ i, waterFillDistortion σSq (waterFillLevel σSq D) i = min (max D 0) (∑ i, σSq i) := by
  rw [waterFillLevel]; split_ifs with h
  · exact (Classical.choose_spec h).2
  · exact False.elim (h (exists_waterFillLevel hσ
      (le_min (le_max_right D 0) (Finset.sum_nonneg fun i _ ↦ hσ i)) (min_le_right _ _)))

/-- For `0 ≤ D ≤ ∑ i, σSq i`, the canonical water-filling level achieves total distortion `D`. -/
theorem sum_waterFillDistortion_waterFillLevel {σSq : ι → ℝ} (hσ : ∀ i, 0 ≤ σSq i) {D : ℝ}
    (hD0 : 0 ≤ D) (hDS : D ≤ ∑ i, σSq i) :
    ∑ i, waterFillDistortion σSq (waterFillLevel σSq D) i = D := by
  rw [sum_waterFillDistortion_waterFillLevel_clamped hσ D, max_eq_left hD0, min_eq_left hDS]

/-- When `D > 0` and `∑ i, σSq i > 0`, the canonical water-filling level is strictly positive. -/
theorem waterFillLevel_pos {σSq : ι → ℝ} (hσ : ∀ i, 0 ≤ σSq i) {D : ℝ}
    (hD : 0 < D) (hS : 0 < ∑ i, σSq i) : 0 < waterFillLevel σSq D := by
  by_contra hle; push Not at hle
  linarith [sum_waterFillDistortion_waterFillLevel_clamped hσ D,
    Finset.sum_nonpos (s := Finset.univ) fun i _ ↦
      show waterFillDistortion σSq (waterFillLevel σSq D) i ≤ 0 from (min_le_left _ _).trans hle,
    lt_min (lt_of_lt_of_le hD (le_max_left D 0)) hS]

/-- Uniqueness of the reverse water-filling level in the nontrivial regime `0 ≤ D < ∑ i, σSq i`. -/
theorem waterFillLevel_eq_of_sum_eq {σSq : ι → ℝ} (hσ : ∀ i, 0 ≤ σSq i) {D θ : ℝ}
    (hD0 : 0 ≤ D) (hDS : D < ∑ i, σSq i) (hsum : ∑ i, waterFillDistortion σSq θ i = D) :
    waterFillLevel σSq D = θ := by
  have hsum0 := sum_waterFillDistortion_waterFillLevel hσ hD0 hDS.le; set θ₀ := waterFillLevel σSq D
  have hstrict : ∀ a b : ℝ, a < b → ∑ i, waterFillDistortion σSq a i < ∑ i, σSq i →
      ∑ i, waterFillDistortion σSq a i < ∑ i, waterFillDistortion σSq b i := fun a b hab hlt ↦ by
    obtain ⟨i₀, hi₀⟩ : ∃ i, a < σSq i := by
      by_contra hall; push Not at hall
      linarith [show ∑ i, waterFillDistortion σSq a i = ∑ i, σSq i from
        Finset.sum_congr rfl fun i _ ↦ min_eq_right (hall i)]
    refine Finset.sum_lt_sum (fun i _ ↦ min_le_min_right _ hab.le) ⟨i₀, Finset.mem_univ _, ?_⟩
    simp only [waterFillDistortion_apply, min_eq_left hi₀.le, lt_min_iff]; exact ⟨hab, hi₀⟩
  rcases lt_trichotomy θ₀ θ with hlt | heq | hgt
  · exact False.elim (ne_of_lt (hstrict θ₀ θ hlt (hsum0.symm ▸ hDS)) (hsum0.trans hsum.symm))
  · exact heq
  · exact False.elim (ne_of_lt (hstrict θ θ₀ hgt (hsum.symm ▸ hDS)) (hsum.trans hsum0.symm))

/-- Above total variance (`∑ i, σSq i ≤ D`), every coordinate distortion saturates at `σSq i`. -/
theorem waterFillDistortion_waterFillLevel_eq_self {σSq : ι → ℝ} (hσ : ∀ i, 0 ≤ σSq i) {D : ℝ}
    (hSD : ∑ i, σSq i ≤ D) (i : ι) :
    waterFillDistortion σSq (waterFillLevel σSq D) i = σSq i := by
  have hsum := sum_waterFillDistortion_waterFillLevel_clamped hσ D
  rw [max_eq_left ((Finset.sum_nonneg fun j _ ↦ hσ j).trans hSD), min_eq_right hSD] at hsum
  linarith [(Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (min_le_right _ _)).mp
    (show ∑ j, (σSq j - waterFillDistortion σSq (waterFillLevel σSq D) j) = 0 by
      rw [Finset.sum_sub_distrib, hsum, sub_self]) i (Finset.mem_univ i)]

end WaterFilling

/-! ### 4. Diagonal reduction and multivariate Gaussian reverse water-filling -/

section MultivariateGaussian

private def euclideanMeasurableEquiv (ι : Type*) [Fintype ι] :
    EuclideanSpace ℝ ι ≃ᵐ (ι → ℝ) where
  toEquiv := WithLp.equiv 2 (ι → ℝ)
  measurable_toFun := (PiLp.continuous_ofLp 2 fun _ : ι ↦ ℝ).measurable
  measurable_invFun := (PiLp.continuous_toLp 2 fun _ : ι ↦ ℝ).measurable

private lemma measurable_sum_sub_sq {ι : Type*} [Fintype ι] :
    Measurable (Function.uncurry fun x y : ι → ℝ ↦ ∑ i : ι, (x i - y i) ^ 2) :=
  (by fun_prop : Continuous fun p : (ι → ℝ) × (ι → ℝ) ↦ ∑ i : ι, (p.1 i - p.2 i) ^ 2).measurable

private lemma expectedDistortion_sum_eq {ι : Type*} [Fintype ι]
    (π : Measure ((ι → ℝ) × (ι → ℝ))) :
    expectedDistortion (fun x y : ι → ℝ ↦ ∑ i : ι, (x i - y i) ^ 2) π =
      ∑ i : ι, expectedDistortion (fun x y : ℝ ↦ (x - y) ^ 2) (π.map fun p ↦ (p.1 i, p.2 i)) := by
  rw [expectedDistortion_def,
    show (fun p : (ι → ℝ) × (ι → ℝ) ↦ ENNReal.ofReal (∑ i, (p.1 i - p.2 i) ^ 2)) =
        fun p ↦ ∑ i, ENNReal.ofReal ((p.1 i - p.2 i) ^ 2) from
      funext fun p ↦ ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _,
    MeasureTheory.lintegral_finsetSum (f := fun i (p : (ι → ℝ) × (ι → ℝ)) ↦
      ENNReal.ofReal ((p.1 i - p.2 i) ^ 2)) _ fun i _ ↦
      ((((measurable_pi_apply i).comp measurable_fst).sub
        ((measurable_pi_apply i).comp measurable_snd)).pow_const 2).ennreal_ofReal]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [expectedDistortion_def, lintegral_map measurable_ofReal_sub_sq (by fun_prop)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma map_toLp_pi_gaussianReal (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) :
    multivariateGaussian (0 : EuclideanSpace ℝ ι) (Matrix.diagonal d) =
      (Measure.pi fun i : ι ↦ gaussianReal 0 (Real.toNNReal (d i))).map (WithLp.toLp 2) := by
  let L : Matrix ι ι ℝ := Matrix.diagonal fun i ↦ Real.sqrt (d i)
  have haff := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one L 0
  have hcov : L * (1 : Matrix ι ι ℝ) * Lᵀ = Matrix.diagonal d := by
    rw [Matrix.mul_one, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i ↦ Real.mul_self_sqrt (hd i))
  simp only [map_zero, add_zero, hcov] at haff
  rw [← haff, multivariateGaussian_one_eq_map_pi, Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [PiLp.zero_apply]
  rw [show ((fun x : EuclideanSpace ℝ ι ↦ L.toEuclideanLin x) ∘ WithLp.toLp 2) =
        WithLp.toLp 2 ∘ fun x i ↦ Real.sqrt (d i) * x i by
      ext x i; simp [L, Matrix.mulVec_diagonal],
    ← Measure.map_map (by fun_prop) (by fun_prop), Measure.pi_map_pi (fun _ ↦ by fun_prop)]
  congr 1; refine congrArg Measure.pi (funext fun i ↦ ?_)
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  exact congrArg (gaussianReal 0) (NNReal.coe_injective (by
    simp [Real.sq_sqrt (hd i), Real.coe_toNNReal (d i) (hd i)]))

private lemma eigenvectorBasis_repr_eq_transpose_toEuclideanLin {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) (x : EuclideanSpace ℝ ι) :
    hS.eigenvectorBasis.repr x = (hS.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ.toEuclideanLin x := by
  ext i; rw [hS.eigenvectorBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, star_trivial, hS.eigenvectorUnitary_apply]
  simp [Finset.sum_apply, Pi.single_apply, mul_comm]

omit [DecidableEq ι] in
private lemma fst_map_eval_pair {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {π : Measure ((ι → ℝ) × (ι → ℝ))} (hfst : π.fst = Measure.pi μ) (i : ι) :
    (π.map fun p ↦ (p.1 i, p.2 i)).fst = μ i := by
  rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop),
    show (Prod.fst ∘ fun p : (ι → ℝ) × (ι → ℝ) ↦ (p.1 i, p.2 i)) =
      Function.eval i ∘ Prod.fst from rfl,
    ← Measure.map_map (measurable_pi_apply i) measurable_fst, ← Measure.fst, hfst]
  exact (measurePreserving_eval μ i).map_eq

/-- **Diagonal reduction for multivariate Gaussian rate–distortion**: for any mean `μ`,
positive-semidefinite covariance matrix `S`, and distortion threshold `D`, the rate–distortion
function of `multivariateGaussian μ S` under squared Euclidean distortion equals that of the
independent zero-mean coordinate Gaussian product with variances `hS.isHermitian.eigenvalues`. -/
theorem rateDistortion_multivariateGaussian_eq_rateDistortion_pi
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (D : ℝ) :
    rateDistortion (multivariateGaussian μ S) squaredEuclideanDistortion D =
      rateDistortion
        (Measure.pi fun i : ι ↦ gaussianReal 0 (Real.toNNReal (hS.isHermitian.eigenvalues i)))
        (fun x y : ι → ℝ ↦ ∑ i : ι, (x i - y i) ^ 2) D := by
  let U : Matrix ι ι ℝ := (hS.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  let eAff : EuclideanSpace ℝ ι ≃ᵐ EuclideanSpace ℝ ι :=
    ((IsometryEquiv.addRight (-μ)).toHomeomorph.toMeasurableEquiv).trans
      hS.isHermitian.eigenvectorBasis.repr.toMeasurableEquiv
  let eAll := eAff.trans (euclideanMeasurableEquiv ι)
  have hdiag : Uᵀ * S * U = Matrix.diagonal hS.isHermitian.eigenvalues := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have haff := map_affine_multivariateGaussian μ hS Uᵀ (-Uᵀ.toEuclideanLin μ)
  simp only [add_neg_cancel, Matrix.transpose_transpose, hdiag] at haff
  have hall_map : (multivariateGaussian μ S).map eAll =
      Measure.pi fun i : ι ↦ gaussianReal 0 (Real.toNNReal (hS.isHermitian.eigenvalues i)) := by
    change (multivariateGaussian μ S).map ((euclideanMeasurableEquiv ι) ∘ eAff) = _
    rw [← Measure.map_map (euclideanMeasurableEquiv ι).measurable eAff.measurable,
      show (eAff : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =
          fun x ↦ Uᵀ.toEuclideanLin x + -Uᵀ.toEuclideanLin μ from funext fun x ↦ by
        change hS.isHermitian.eigenvectorBasis.repr (x + -μ) = _
        rw [eigenvectorBasis_repr_eq_transpose_toEuclideanLin hS.isHermitian, map_add, map_neg],
      haff, map_toLp_pi_gaussianReal _ hS.eigenvalues_nonneg,
      Measure.map_map (euclideanMeasurableEquiv ι).measurable (by fun_prop),
      show ((euclideanMeasurableEquiv ι : EuclideanSpace ℝ ι → (ι → ℝ)) ∘ WithLp.toLp 2) = id by
        ext x i; rfl, Measure.map_id]
  rw [← hall_map]
  refine (rateDistortion_map _ eAll eAll squaredEuclideanDistortion
    measurable_squaredEuclideanDistortion _ (fun x y ↦ ?_) D).symm
  change ∑ i, (hS.isHermitian.eigenvectorBasis.repr (x + -μ) i -
      hS.isHermitian.eigenvectorBasis.repr (y + -μ) i) ^ 2 = squaredEuclideanDistortion x y
  rw [← squaredEuclideanDistortion_euclideanSpace, squaredEuclideanDistortion_apply, ← map_sub,
    LinearIsometryEquiv.norm_map, add_sub_add_right_eq_sub, squaredEuclideanDistortion_apply]

omit [DecidableEq ι] in
private lemma rateDistortion_pi_gaussianReal_of_waterFill
    (σSq : ι → ℝ) (hσ : ∀ i, 0 ≤ σSq i) {D θ : ℝ} (hD : 0 < D)
    (hθ : ∑ i, waterFillDistortion σSq θ i = D) :
    rateDistortion (Measure.pi fun i : ι ↦ gaussianReal 0 (Real.toNNReal (σSq i)))
        (fun x y : ι → ℝ ↦ ∑ i : ι, (x i - y i) ^ 2) D =
      ENNReal.ofReal (2⁻¹ * ∑ i : ι, Real.posLog (σSq i / waterFillDistortion σSq θ i)) := by
  set Dwf := waterFillDistortion σSq θ; set v : ι → ℝ≥0 := fun i ↦ Real.toNNReal (σSq i)
  have hv_coe : ∀ i, (v i : ℝ) = σSq i := fun i ↦ Real.coe_toNNReal _ (hσ i)
  have hθ_pos : 0 < θ := by
    by_contra hle; push Not at hle
    linarith [Finset.sum_nonpos (s := Finset.univ) fun i _ ↦
      show Dwf i ≤ 0 from (min_le_left θ (σSq i)).trans hle]
  refine le_antisymm ?_ (le_rateDistortion_iff.mpr fun π hprob hfst hdist ↦ ?_)
  · have hcoord : ∀ i, ∃ πi : Measure (ℝ × ℝ), IsProbabilityMeasure πi ∧
        πi.fst = gaussianReal 0 (v i) ∧
        expectedDistortion (fun x y : ℝ ↦ (x - y) ^ 2) πi ≤ ENNReal.ofReal (Dwf i) ∧
        mutualInfo πi = ENNReal.ofReal (2⁻¹ * Real.posLog (σSq i / Dwf i)) := fun i ↦ by
      by_cases hact : θ < σSq i
      · have hDi : Dwf i = θ := min_eq_left hact.le
        obtain ⟨πi, hprob, hfst, hdist, hmi⟩ :=
          scalar_backward_coupling (m := 0) (v := v i) hθ_pos (by rwa [hv_coe])
        refine ⟨πi, hprob, hfst, by rwa [hDi], ?_⟩
        rw [hDi, Real.posLog_eq_log (le_trans ((one_le_div hθ_pos).mpr hact.le) (le_abs_self _))]
        simpa [hv_coe] using hmi
      · have hDi : Dwf i = σSq i := min_eq_right (not_lt.mp hact)
        refine ⟨(gaussianReal 0 (v i)).prod (Measure.dirac 0), inferInstance,
          by rw [Measure.fst, Measure.map_fst_prod, measure_univ, one_smul],
          by rw [expectedDistortion_prod_dirac _ _ (0 : ℝ) measurable_sub_sq_real, hDi]
             simp only [sub_zero, lintegral_sq_gaussianReal_zero, hv_coe, le_rfl],
          by rw [hDi, posLog_div_self, mul_zero, ENNReal.ofReal_zero]; exact mutualInfo_prod _ _⟩
    choose πi hprob_i hfst_i hdist_i hmi_i using hcoord
    let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι
    let ρ : Measure ((ι → ℝ) × (ι → ℝ)) := (Measure.pi πi).map e
    have : IsProbabilityMeasure ρ := isProbabilityMeasure_map_of_measurable e.measurable
    have hρ_fst : ρ.fst = Measure.pi fun i ↦ gaussianReal 0 (v i) := by
      rw [Measure.fst, Measure.map_map measurable_fst e.measurable]
      change (Measure.pi πi).map (fun f i ↦ (f i).1) = _
      rw [Measure.pi_map_pi (fun _ ↦ measurable_fst.aemeasurable)]
      exact congrArg Measure.pi (funext hfst_i)
    have hρ_prod : ρ.fst.prod ρ.snd = (Measure.pi fun i ↦ (πi i).fst.prod (πi i).snd).map e := by
      have hρ_snd : ρ.snd = Measure.pi fun i ↦ (πi i).snd := by
        rw [Measure.snd, Measure.map_map measurable_snd e.measurable]
        change (Measure.pi πi).map (fun f i ↦ (f i).2) = _
        rw [Measure.pi_map_pi (fun _ ↦ measurable_snd.aemeasurable)]; rfl
      rw [hρ_fst, hρ_snd, show (fun i ↦ gaussianReal 0 (v i)) = fun i ↦ (πi i).fst from
        funext fun i ↦ (hfst_i i).symm]
      exact (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
        (fun i ↦ (πi i).fst) (fun i ↦ (πi i).snd)).map_eq.symm
    refine (rateDistortion_le_of_coupling ρ hρ_fst ?_).trans (le_of_eq ?_)
    · rw [expectedDistortion_sum_eq, Finset.sum_congr rfl fun i _ ↦ by
        rw [Measure.map_map (by fun_prop) e.measurable,
          show ((fun p : (ι → ℝ) × (ι → ℝ) ↦ (p.1 i, p.2 i)) ∘ e) = Function.eval i from rfl,
          (measurePreserving_eval πi i).map_eq]]
      exact (Finset.sum_le_sum fun i _ ↦ hdist_i i).trans_eq
        (by rw [← ENNReal.ofReal_sum_of_nonneg (f := Dwf) (fun i _ ↦ le_min hθ_pos.le (hσ i)), hθ])
    · rw [mutualInfo_def, hρ_prod, klDiv_map_measurableEquiv _ _ e, klDiv_pi_eq_multiInfo_add_sum,
        multiInfo_pi, zero_add, Finset.sum_congr rfl fun i _ ↦ by
          rw [(measurePreserving_eval πi i).map_eq, ← mutualInfo_def]]
      simp_rw [hmi_i]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (by positivity) Real.posLog_nonneg),
        ← Finset.mul_sum]
  · by_cases htop : mutualInfo π = ∞; · simp [htop]
    let πi : ι → Measure (ℝ × ℝ) := fun i ↦ π.map fun p ↦ (p.1 i, p.2 i)
    have hsup := sum_mutualInfo_map_eval_le (fun i ↦ gaussianReal 0 (v i)) π hfst
    have hmi_i : ∀ i, mutualInfo (πi i) ≠ ∞ := fun i ↦ ne_top_of_le_ne_top htop
      ((Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ i)).trans hsup)
    have hdist_i : ∀ i, expectedDistortion (fun x y : ℝ ↦ (x - y) ^ 2) (πi i) ≠ ∞ := fun i ↦
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (((Finset.single_le_sum (fun _ _ ↦ bot_le)
        (Finset.mem_univ i)).trans (expectedDistortion_sum_eq π).symm.le).trans hdist)
    let d : ι → ℝ := fun i ↦ ∫ p, (p.1 - p.2) ^ 2 ∂πi i
    have hd_eq : ∀ i, (expectedDistortion (fun x y : ℝ ↦ (x - y) ^ 2) (πi i)).toReal = d i :=
      fun i ↦ toReal_expectedDistortion_of_integrable (fun _ _ ↦ sq_nonneg _)
        (integrable_sub_sq_of_expectedDistortion_ne_top (hdist_i i))
    have hsum_d_le : ∑ i, d i ≤ D := by
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((expectedDistortion_sum_eq π).symm.le.trans hdist)
      rw [ENNReal.toReal_sum (fun i _ ↦ hdist_i i), ENNReal.toReal_ofReal hD.le] at hto
      simpa only [hd_eq] using hto
    have hcoord_lb : ∀ i, 2⁻¹ * Real.posLog (σSq i / Dwf i) + (Dwf i - d i) / (2 * θ) ≤
        (mutualInfo (πi i)).toReal := fun i ↦ by
      have : IsProbabilityMeasure (πi i) := isProbabilityMeasure_map_of_measurable (by fun_prop)
      have hfst_i := fst_map_eval_pair hfst i
      by_cases hact : θ < σSq i
      · have hlb := scalar_mutualInfo_lower_bound
          (NNReal.coe_ne_zero.mp ((hv_coe i).symm ▸ (hθ_pos.trans hact).ne')) hθ_pos (πi i) hfst_i
          (hdist_i i) (hmi_i i)
        rw [hv_coe] at hlb
        rwa [show Dwf i = θ from min_eq_left hact.le,
          Real.posLog_eq_log (le_trans ((one_le_div hθ_pos).mpr hact.le) (le_abs_self _))]
      · rw [show Dwf i = σSq i from min_eq_right (not_lt.mp hact), posLog_div_self, mul_zero,
          zero_add]
        by_cases hd_le : d i < σSq i
        · have hσ_pos : 0 < σSq i :=
            (show 0 ≤ d i by rw [← hd_eq i]; exact ENNReal.toReal_nonneg).trans_lt hd_le
          have hlb := scalar_mutualInfo_lower_bound
            (NNReal.coe_ne_zero.mp ((hv_coe i).symm ▸ hσ_pos.ne')) hσ_pos (πi i) hfst_i
            (hdist_i i) (hmi_i i)
          rw [hv_coe, div_self hσ_pos.ne', Real.log_one, mul_zero, zero_add] at hlb
          exact (div_le_div_of_nonneg_left (sub_nonneg.mpr hd_le.le) (by positivity)
            (by linarith [not_lt.mp hact])).trans hlb
        · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans
            ENNReal.toReal_nonneg
    have hsup_real : ∑ i, (mutualInfo (πi i)).toReal ≤ (mutualInfo π).toReal := by
      rw [← ENNReal.toReal_sum (fun i _ ↦ hmi_i i)]; exact ENNReal.toReal_mono htop hsup
    have hsum_coord := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord_lb i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib,
      hθ] at hsum_coord
    rw [← ENNReal.ofReal_toReal htop]
    exact ENNReal.ofReal_le_ofReal (by
      linarith [show 0 ≤ (D - ∑ i, d i) / (2 * θ) from
        div_nonneg (sub_nonneg.mpr hsum_d_le) (by positivity)])

/-- Above total variance (`S.trace ≤ D`), the multivariate Gaussian rate–distortion function
vanishes. -/
theorem rateDistortion_multivariateGaussian_eq_zero_of_trace_le
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {D : ℝ} (hD : S.trace ≤ D) :
    rateDistortion (multivariateGaussian μ S) squaredEuclideanDistortion D = 0 := by
  refine rateDistortion_eq_zero_of_const_le measurable_squaredEuclideanDistortion μ ?_
  have hmem : MemLp id 2 (multivariateGaussian μ S) := IsGaussian.memLp_two_id
  simp only [squaredEuclideanDistortion_apply]
  rw [← ofReal_integral_eq_lintegral_ofReal
      (by simpa using (hmem.sub (memLp_const μ)).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
    TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix _ hmem μ,
    integral_id_multivariateGaussian, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
    zero_add, covMatrix_multivariateGaussian μ hS]
  exact ENNReal.ofReal_le_ofReal hD

/-- Any nonzero positive-semidefinite multivariate Gaussian requires infinite rate at zero
distortion. -/
theorem rateDistortion_multivariateGaussian_zero_of_ne_zero
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hne : S ≠ 0) :
    rateDistortion (multivariateGaussian μ S) squaredEuclideanDistortion 0 = ∞ := by
  rw [rateDistortion_multivariateGaussian_eq_rateDistortion_pi μ hS 0]
  obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < hS.isHermitian.eigenvalues i := by
    by_contra hall; push Not at hall
    have hspec := hS.isHermitian.spectral_theorem
    rw [show Matrix.diagonal (RCLike.ofReal ∘ hS.isHermitian.eigenvalues) = (0 : Matrix ι ι ℝ) by
      ext i j; simp [Matrix.diagonal, fun i ↦ le_antisymm (hall i) (hS.eigenvalues_nonneg i)],
      map_zero] at hspec; exact hne hspec
  have hv_ne : Real.toNNReal (hS.isHermitian.eigenvalues i₀) ≠ 0 :=
    NNReal.coe_ne_zero.mp (by rw [Real.coe_toNNReal _ hi₀.le]; exact hi₀.ne')
  rw [← top_le_iff, le_rateDistortion_iff]; intro π hprob hfst hdist
  let π₀ := π.map fun p ↦ (p.1 i₀, p.2 i₀)
  have : IsProbabilityMeasure π₀ := isProbabilityMeasure_map_of_measurable (by fun_prop)
  exact ((rateDistortion_gaussianReal_zero 0 hv_ne ▸ rateDistortion_le_of_coupling π₀
      (fst_map_eval_pair hfst i₀) ((Finset.single_le_sum (fun _ _ ↦ bot_le)
        (Finset.mem_univ i₀)).trans (by rwa [expectedDistortion_sum_eq] at hdist)))).trans
    ((Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ i₀)).trans
      (sum_mutualInfo_map_eval_le _ π hfst))

/-- Every nondegenerate multivariate Gaussian on a nonempty index set requires infinite rate at
zero distortion. -/
theorem rateDistortion_multivariateGaussian_zero [Nonempty ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    rateDistortion (multivariateGaussian μ S) squaredEuclideanDistortion 0 = ∞ :=
  rateDistortion_multivariateGaussian_zero_of_ne_zero μ hS.posSemidef fun h0 ↦ by
    have htr : S.trace = ∑ i, hS.isHermitian.eigenvalues i := by
      simpa using hS.isHermitian.trace_eq_sum_eigenvalues
    linarith [h0 ▸ Matrix.trace_zero (n := ι) (R := ℝ),
      Finset.sum_pos (s := Finset.univ) (fun i _ ↦ hS.eigenvalues_pos i) Finset.univ_nonempty]

/-- **Multivariate Gaussian reverse water-filling theorem** (explicit level): for mean `μ`,
positive-semidefinite covariance `S`, `D > 0`, and `∑ i, min θ (λ_i(S)) = D`,
`R(D) = ENNReal.ofReal (2⁻¹ * ∑ i, Real.posLog (λ_i(S) / min θ (λ_i(S))))`. -/
theorem rateDistortion_multivariateGaussian_of_waterFill
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {D θ : ℝ}
    (hD : 0 < D) (hθ : ∑ i, waterFillDistortion hS.isHermitian.eigenvalues θ i = D) :
    rateDistortion (multivariateGaussian μ S) squaredEuclideanDistortion D =
      ENNReal.ofReal (2⁻¹ * ∑ i : ι, Real.posLog (hS.isHermitian.eigenvalues i /
        waterFillDistortion hS.isHermitian.eigenvalues θ i)) := by
  rw [rateDistortion_multivariateGaussian_eq_rateDistortion_pi μ hS D]
  exact rateDistortion_pi_gaussianReal_of_waterFill
    hS.isHermitian.eigenvalues hS.eigenvalues_nonneg hD hθ

/-- **Multivariate Gaussian reverse water-filling theorem** (canonical level, valid for all
`D > 0`), evaluated at `θ = waterFillLevel (λ(S)) D`. -/
theorem rateDistortion_multivariateGaussian
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {D : ℝ} (hD : 0 < D) :
    rateDistortion (multivariateGaussian μ S) squaredEuclideanDistortion D =
      ENNReal.ofReal (2⁻¹ * ∑ i : ι, Real.posLog (hS.isHermitian.eigenvalues i /
        waterFillDistortion hS.isHermitian.eigenvalues
          (waterFillLevel hS.isHermitian.eigenvalues D) i)) := by
  by_cases hle : D ≤ ∑ i, hS.isHermitian.eigenvalues i
  · exact rateDistortion_multivariateGaussian_of_waterFill μ hS hD
      (sum_waterFillDistortion_waterFillLevel hS.eigenvalues_nonneg hD.le hle)
  · have hle' := not_le.mp hle
    rw [rateDistortion_multivariateGaussian_eq_zero_of_trace_le μ hS
        (by rw [hS.isHermitian.trace_eq_sum_eigenvalues]; exact hle'.le),
      Finset.sum_eq_zero fun i _ ↦ by
        rw [waterFillDistortion_waterFillLevel_eq_self hS.eigenvalues_nonneg hle'.le i]
        exact posLog_div_self _, mul_zero, ENNReal.ofReal_zero]

/-- **Small-distortion log-determinant formula**: when `S` is positive-definite on a nonempty index
set `ι`, `0 < D`, and `D / |ι| ≤ λ_i(S)` for every eigenvalue,
`R(D) = ENNReal.ofReal (2⁻¹ * (Real.log S.det - |ι| * Real.log (D / |ι|)))`. -/
theorem rateDistortion_multivariateGaussian_of_div_le [Nonempty ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) {D : ℝ} (hD : 0 < D)
    (hsmall : ∀ i : ι, D / (Fintype.card ι : ℝ) ≤ hS.isHermitian.eigenvalues i) :
    rateDistortion (multivariateGaussian μ S) squaredEuclideanDistortion D =
      ENNReal.ofReal (2⁻¹ *
        (Real.log S.det - (Fintype.card ι : ℝ) * Real.log (D / (Fintype.card ι : ℝ)))) := by
  have hc : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let θ : ℝ := D / (Fintype.card ι : ℝ); have hθ : 0 < θ := div_pos hD hc
  have hmin : ∀ i, waterFillDistortion hS.isHermitian.eigenvalues θ i = θ := fun i ↦
    min_eq_left (hsmall i)
  rw [rateDistortion_multivariateGaussian_of_waterFill (θ := θ) μ hS.posSemidef hD (by
    simp_rw [hmin]; simp [θ, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne'])]
  congr 2
  simp_rw [fun i ↦ show Real.posLog (hS.isHermitian.eigenvalues i /
      waterFillDistortion hS.isHermitian.eigenvalues θ i) =
      Real.log (hS.isHermitian.eigenvalues i) - Real.log θ by
    rw [hmin i, Real.posLog_eq_log (le_trans ((one_le_div hθ).mpr (hsmall i)) (le_abs_self _)),
      Real.log_div (hS.eigenvalues_pos i).ne' hθ.ne']]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Real.log_prod (fun i _ ↦ (hS.eigenvalues_pos i).ne'),
    show (∏ i, hS.isHermitian.eigenvalues i) = S.det by
      simpa using hS.isHermitian.det_eq_prod_eigenvalues.symm]

/-- Determinant-difference form of the small-distortion Gaussian rate–distortion formula:
`R(D) = ENNReal.ofReal (2⁻¹ * Real.log S.det - 2⁻¹ * Real.log (((D / |ι|) • 1).det))`. -/
theorem rateDistortion_multivariateGaussian_of_div_le_det [Nonempty ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) {D : ℝ} (hD : 0 < D)
    (hsmall : ∀ i : ι, D / (Fintype.card ι : ℝ) ≤ hS.isHermitian.eigenvalues i) :
    rateDistortion (multivariateGaussian μ S) squaredEuclideanDistortion D =
      ENNReal.ofReal (2⁻¹ * Real.log S.det -
        2⁻¹ * Real.log (((D / (Fintype.card ι : ℝ)) • (1 : Matrix ι ι ℝ)).det)) := by
  rw [rateDistortion_multivariateGaussian_of_div_le μ hS hD hsmall, Matrix.det_smul,
    Matrix.det_one, mul_one, Real.log_pow]; ring_nf

end MultivariateGaussian

/-! ### 5. Loewner-order monotonicity -/

section LoewnerMonotonicity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma eigenvalues₀_le_of_posSemidef_sub {S₁ S₂ : Matrix ι ι ℝ}
    (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) (hle : (S₂ - S₁).PosSemidef)
    (k : Fin (Fintype.card ι)) :
    h₁.isHermitian.eigenvalues₀ k ≤ h₂.isHermitian.eigenvalues₀ k := by
  refine LinearMap.IsSymmetric.eigenvalue_mono
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr h₁.isHermitian)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr h₂.isHermitian) finrank_euclideanSpace (fun x ↦ ?_) k
  have hmul : ∀ M : Matrix ι ι ℝ, WithLp.ofLp (M.toEuclideanLin x) = M *ᵥ x.ofLp := fun M ↦ by
    ext j; simp [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_apply, Finset.sum_apply,
      Pi.single_apply]; rfl
  have hq := hle.dotProduct_mulVec_nonneg x.ofLp
  simp only [RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct, hmul, star_trivial]
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hq; linarith

private lemma rateDistortion_pi_gaussianReal_mono {m : ℕ} {v₁ v₂ : Fin m → ℝ≥0}
    (hv : ∀ k, v₁ k ≤ v₂ k) (D : ℝ) :
    rateDistortion (Measure.pi fun k : Fin m ↦ gaussianReal 0 (v₁ k))
        (fun x y : Fin m → ℝ ↦ ∑ k : Fin m, (x k - y k) ^ 2) D ≤
      rateDistortion (Measure.pi fun k : Fin m ↦ gaussianReal 0 (v₂ k))
        (fun x y : Fin m → ℝ ↦ ∑ k : Fin m, (x k - y k) ^ 2) D := by
  let α : Fin m → ℝ := fun k ↦ if v₂ k = 0 then 0 else Real.sqrt ((v₁ k : ℝ) / (v₂ k : ℝ))
  have hα : ∀ k, α k ^ 2 ≤ 1 ∧ NNReal.mk (α k ^ 2) (sq_nonneg _) * v₂ k = v₁ k := fun k ↦ by
    dsimp only [α]; split_ifs with h0
    · exact ⟨by norm_num,
        NNReal.coe_injective (by simp [h0, le_antisymm ((hv k).trans h0.le) bot_le])⟩
    · have hv2 : (0 : ℝ) < v₂ k := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h0)
      have hsq := Real.sq_sqrt (div_nonneg (v₁ k).coe_nonneg hv2.le)
      exact ⟨hsq.symm ▸ (div_le_one hv2).mpr (NNReal.coe_le_coe.mpr (hv k)), NNReal.coe_injective
        (by rw [NNReal.coe_mul, NNReal.coe_mk, hsq, div_mul_cancel₀ _ hv2.ne'])⟩
  let T : (Fin m → ℝ) → (Fin m → ℝ) := fun x k ↦ α k * x k
  have hT : Measurable T := by fun_prop
  have hT_map : (Measure.pi fun k ↦ gaussianReal 0 (v₂ k)).map T =
      Measure.pi fun k ↦ gaussianReal 0 (v₁ k) := by
    rw [Measure.pi_map_pi (fun _ ↦ by fun_prop)]
    exact congrArg Measure.pi (funext fun k ↦ by simp [gaussianReal_map_const_mul, (hα k).2])
  rw [le_rateDistortion_iff]; intro π hprob hfst hdist
  let π' := π.map (Prod.map T T)
  have : IsProbabilityMeasure π' := isProbabilityMeasure_map_of_measurable (hT.prodMap hT)
  have hfst' : π'.fst = Measure.pi fun k ↦ gaussianReal 0 (v₁ k) := by
    rw [Measure.fst, Measure.map_map measurable_fst (hT.prodMap hT),
      show Prod.fst ∘ Prod.map T T = T ∘ Prod.fst from rfl,
      ← Measure.map_map hT measurable_fst, ← Measure.fst, hfst, hT_map]
  refine (rateDistortion_le_of_coupling π' hfst' ?_).trans (mutualInfo_map_prodMap_le π hT hT)
  rw [expectedDistortion_map π hT hT measurable_sum_sub_sq]
  refine (expectedDistortion_mono_cost (fun x y ↦ Finset.sum_le_sum fun k _ ↦ ?_) π).trans hdist
  rw [show (α k * x k - α k * y k) ^ 2 = α k ^ 2 * (x k - y k) ^ 2 by ring]
  exact mul_le_of_le_one_left (sq_nonneg _) (hα k).1

/-- **Loewner-order monotonicity** of the multivariate Gaussian rate–distortion function: if
`0 ⪯ S₁ ⪯ S₂`, then for any means `μ₁, μ₂` and any distortion threshold `D : ℝ`,
`rateDistortion (multivariateGaussian μ₁ S₁) squaredEuclideanDistortion D ≤
  rateDistortion (multivariateGaussian μ₂ S₂) squaredEuclideanDistortion D`. -/
theorem rateDistortion_multivariateGaussian_mono
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) (hle : (S₂ - S₁).PosSemidef) (D : ℝ) :
    rateDistortion (multivariateGaussian μ₁ S₁) squaredEuclideanDistortion D ≤
      rateDistortion (multivariateGaussian μ₂ S₂) squaredEuclideanDistortion D := by
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let ePi : (ι → ℝ) ≃ᵐ (Fin (Fintype.card ι) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e.symm
  have hreindex : ∀ (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef),
      rateDistortion (multivariateGaussian μ S) squaredEuclideanDistortion D =
        rateDistortion (Measure.pi fun k : Fin (Fintype.card ι) ↦
            gaussianReal 0 (Real.toNNReal (hS.isHermitian.eigenvalues₀ k)))
          (fun x y : Fin (Fintype.card ι) → ℝ ↦ ∑ k, (x k - y k) ^ 2) D := fun μ S hS ↦ by
    rw [rateDistortion_multivariateGaussian_eq_rateDistortion_pi μ hS D,
      show (Measure.pi fun k : Fin (Fintype.card ι) ↦
          gaussianReal 0 (Real.toNNReal (hS.isHermitian.eigenvalues₀ k))) =
        (Measure.pi fun i : ι ↦
          gaussianReal 0 (Real.toNNReal (hS.isHermitian.eigenvalues i))).map ePi by
        rw [show (fun i : ι ↦ gaussianReal 0 (Real.toNNReal (hS.isHermitian.eigenvalues i))) =
            fun i ↦ gaussianReal 0 (Real.toNNReal (hS.isHermitian.eigenvalues₀ (e.symm i))) from
          rfl]
        exact (Measure.pi_map_piCongrLeft e.symm _).symm]
    refine (rateDistortion_map _ ePi ePi _ measurable_sum_sub_sq _ (fun x y ↦
      Fintype.sum_equiv e (fun k ↦ (ePi x k - ePi y k) ^ 2) (fun i ↦ (x i - y i) ^ 2)
        fun k ↦ by simp [ePi, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]) D).symm
  rw [hreindex μ₁ h₁, hreindex μ₂ h₂]
  exact rateDistortion_pi_gaussianReal_mono
    (fun k ↦ Real.toNNReal_le_toNNReal (eigenvalues₀_le_of_posSemidef_sub h₁ h₂ hle k)) D

end LoewnerMonotonicity

/-! ### 6. Non-vacuity and regime-separation witnesses on `Fin 2` -/

section Witnesses

private lemma posDef_diag_four_one : (Matrix.diagonal ![(4 : ℝ), 1]).PosDef := by
  rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num

private lemma sum_posLog_waterFill_diag_four_one (θ : ℝ) :
    (∑ i : Fin 2, waterFillDistortion posDef_diag_four_one.isHermitian.eigenvalues θ i =
        min θ 4 + min θ 1) ∧
      (∑ i : Fin 2, Real.posLog (posDef_diag_four_one.isHermitian.eigenvalues i /
          waterFillDistortion posDef_diag_four_one.isHermitian.eigenvalues θ i) =
        Real.posLog (4 / min θ 4) + Real.posLog (1 / min θ 1)) := by
  set ev := posDef_diag_four_one.isHermitian.eigenvalues
  have htr : ev 0 + ev 1 = 4 + 1 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using
      posDef_diag_four_one.isHermitian.trace_eq_sum_eigenvalues.symm
  have hdet : ev 0 * ev 1 = 4 := by
    simpa [Matrix.det_diagonal, Fin.prod_univ_two] using
      posDef_diag_four_one.isHermitian.det_eq_prod_eigenvalues.symm
  rcases mul_eq_zero.mp (show (ev 0 - 4) * (ev 0 - 1) = 0 by
      linear_combination ev 0 * htr - hdet) with h0 | h1
  · constructor <;> simp [Fin.sum_univ_two, show ev 0 = 4 by linarith, show ev 1 = 1 by linarith]
  · constructor <;>
      simp [Fin.sum_univ_two, show ev 0 = 1 by linarith, show ev 1 = 4 by linarith, add_comm]

/-- Non-vacuity witness for the anisotropic active/inactive reverse water-filling regime on
`Fin 2`: for `S = diag(4, 1)` at `D = 3`, `θ = 2` and `R(3) = ENNReal.ofReal (2⁻¹ * log 2)`. -/
theorem rateDistortion_multivariateGaussian_diag_two_active_inactive
    (μ : EuclideanSpace ℝ (Fin 2)) :
    rateDistortion (multivariateGaussian μ (Matrix.diagonal ![(4 : ℝ), 1]))
        squaredEuclideanDistortion 3 = ENNReal.ofReal (2⁻¹ * Real.log 2) := by
  obtain ⟨hsum, hrate⟩ := sum_posLog_waterFill_diag_four_one 2
  rw [rateDistortion_multivariateGaussian_of_waterFill (θ := 2) μ posDef_diag_four_one.posSemidef
      (by norm_num) (by rw [hsum]; norm_num),
    hrate, show (4 : ℝ) / min 2 4 = 2 by norm_num, Real.posLog_eq_log (by norm_num),
    show (1 : ℝ) / min 2 1 = 1 by norm_num, Real.posLog_one, add_zero]

/-- Non-vacuity witness for the small-distortion log-determinant regime on `Fin 2`: for
`S = diag(4, 1)` at `D = 1` (`θ = 1/2`), both modes are active and
`R(1) = ENNReal.ofReal (2 * Real.log 2)`. -/
theorem rateDistortion_multivariateGaussian_diag_two_small
    (μ : EuclideanSpace ℝ (Fin 2)) :
    rateDistortion (multivariateGaussian μ (Matrix.diagonal ![(4 : ℝ), 1]))
        squaredEuclideanDistortion 1 = ENNReal.ofReal (2 * Real.log 2) := by
  obtain ⟨hsum, hrate⟩ := sum_posLog_waterFill_diag_four_one (2⁻¹ : ℝ)
  rw [rateDistortion_multivariateGaussian_of_waterFill (θ := (2⁻¹ : ℝ)) μ
      posDef_diag_four_one.posSemidef (by norm_num) (by rw [hsum]; norm_num),
    hrate, show (4 : ℝ) / min (2⁻¹ : ℝ) 4 = 8 by norm_num, Real.posLog_eq_log (by norm_num),
    show (1 : ℝ) / min (2⁻¹ : ℝ) 1 = 2 by norm_num, Real.posLog_eq_log (by norm_num),
    show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
  congr 1; push_cast; ring

/-- Non-vacuity witness for the zero-rate regime on `Fin 2`: for `S = diag(4, 1)` at `D = 5`
(`D = S.trace`), `R(5) = 0`. -/
theorem rateDistortion_multivariateGaussian_diag_two_zero
    (μ : EuclideanSpace ℝ (Fin 2)) :
    rateDistortion (multivariateGaussian μ (Matrix.diagonal ![(4 : ℝ), 1]))
        squaredEuclideanDistortion 5 = 0 :=
  rateDistortion_multivariateGaussian_eq_zero_of_trace_le μ posDef_diag_four_one.posSemidef (by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num)

end Witnesses

end RateDistortion

end InformationTheory
