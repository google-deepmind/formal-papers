module

public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Analysis.Complex.Herglotz.Basic
public import TauCeti.Analysis.Complex.Herglotz.WeakConvergence
public import TauCeti.MeasureTheory.Group.Circle

import PaperLib.Analysis.OrthogonalPolynomials.UnitCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Normalized Haar Measure and Poisson Kernel Identities on `Circle`

Develops the normalized Haar (arc-length) probability measure `circleLebesgueMeasure` on `Circle`,
its translation and inversion invariance, exact arc-length and closed-ball measure bounds, and
basic `Circle` identities for the Poisson and Herglotz kernels.

## Main declarations

* Normalized Haar measure on `Circle` (`MeasureTheory`):
  `MeasureTheory.circleLebesgueMeasure`, `MeasureTheory.circleLebesgueMeasure_def`,
  `MeasureTheory.instIsProbabilityMeasureCircleLebesgueMeasure`,
  `MeasureTheory.support_circleLebesgueMeasure`,
  `MeasureTheory.infinite_support_circleLebesgueMeasure`,
  `MeasureTheory.integral_circleLebesgueMeasure_eq_circleAverage`,
  `MeasureTheory.measurePreserving_mul_circleLebesgueMeasure`,
  `MeasureTheory.measurePreserving_inv_circleLebesgueMeasure`,
  `MeasureTheory.circleLebesgueMeasure_eq_map_exp_Ioc`,
  `MeasureTheory.circleLebesgueMeasure_exp_image_Icc`,
  `MeasureTheory.circleLebesgueMeasure_closedBall_ge`,
  `MeasureTheory.circleLebesgueMeasure_closedBall_le`.
* Poisson kernel identities (`Complex`, `MeasureTheory`):
  `Complex.norm_circleExp_sub_one`, `Complex.poissonKernel_circle_eq_re_herglotz`,
  `Complex.norm_sub_r_smul_sq`, `MeasureTheory.integral_poissonKernel_circleLebesgueMeasure`.

## References

* Roman Bessonov, *On rate of convergence for universality limits*, arXiv:2306.13722 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal

namespace Complex

/-- Chord-length identity on `Circle`: `‖(Circle.exp θ : ℂ) - 1‖ = 2 * |Real.sin (θ / 2)|`. -/
theorem norm_circleExp_sub_one (θ : ℝ) :
    ‖(Circle.exp θ : ℂ) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  have hnormSq : Complex.normSq ((Circle.exp θ : ℂ) - 1) = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [Circle.coe_exp, Complex.exp_mul_I, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
      mul_one, sub_zero, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im,
      Complex.cos_ofReal_im, Complex.mul_im, add_im, Complex.one_im]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  have h1 : ‖(Circle.exp θ : ℂ) - 1‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, hnormSq, mul_pow, mul_pow, sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h1

/-- On `Circle`, the Poisson kernel `poissonKernel 0 z (ξ : ℂ)` equals the real part of the
Herglotz kernel `((ξ + z) / (ξ - z)).re`. -/
theorem poissonKernel_circle_eq_re_herglotz (z : ℂ) (ξ : Circle) :
    poissonKernel 0 z (ξ : ℂ) = (((ξ : ℂ) + z) / ((ξ : ℂ) - z)).re := by
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  simp [herglotzRieszKernel_def]

/-- Distance-squared decomposition on `Circle`:
`‖(u : ℂ) - r * (ξ : ℂ)‖^2 = (1 - r)^2 + r * ‖(u : ℂ) - (ξ : ℂ)‖^2`. -/
theorem norm_sub_r_smul_sq (u ξ : Circle) (r : ℝ) :
    ‖(u : ℂ) - (r : ℂ) * (ξ : ℂ)‖ ^ 2 = (1 - r) ^ 2 + r * ‖(u : ℂ) - (ξ : ℂ)‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
    Complex.normSq_sub, Complex.normSq_eq_norm_sq (u : ℂ), Complex.normSq_eq_norm_sq (ξ : ℂ),
    Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq (ξ : ℂ),
    Circle.norm_coe, Circle.norm_coe]
  have hre : ((u : ℂ) * starRingEnd ℂ ((r : ℂ) * (ξ : ℂ))).re =
      r * ((u : ℂ) * starRingEnd ℂ (ξ : ℂ)).re := by
    rw [map_mul, Complex.conj_ofReal]
    rw [show (u : ℂ) * ((r : ℂ) * starRingEnd ℂ (ξ : ℂ)) =
      (r : ℂ) * ((u : ℂ) * starRingEnd ℂ (ξ : ℂ)) by ring]
    exact Complex.re_ofReal_mul _ _
  rw [hre]
  ring

end Complex

namespace MeasureTheory

/-- The normalized Haar (arc-length) probability measure on `Circle`. -/
def circleLebesgueMeasure : Measure Circle :=
  TauCeti.circleDensityMeasure (fun _ ↦ 1)

/-- Definitional unfolding of `MeasureTheory.circleLebesgueMeasure`. -/
theorem circleLebesgueMeasure_def :
    circleLebesgueMeasure = TauCeti.circleDensityMeasure (fun _ ↦ 1) :=
  rfl

/-- Pushforward representation of `circleLebesgueMeasure` along `Circle.exp` from any half-open
period interval `(t, t + 2π]`. -/
theorem circleLebesgueMeasure_eq_map_exp_Ioc (t : ℝ) :
    circleLebesgueMeasure =
      (ENNReal.ofReal (2 * π)⁻¹ • volume.restrict (Ioc t (t + 2 * π))).map Circle.exp := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have hwd : (volume.restrict (Ioc 0 (2 * π))).withDensity
      (fun _ ↦ ENNReal.ofReal ((2 * π)⁻¹ * 1)) =
      ENNReal.ofReal (2 * π)⁻¹ • volume.restrict (Ioc 0 (2 * π)) := by
    ext s hs
    rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, mul_one, setLIntegral_const,
      Measure.restrict_apply hs]
  have hcirc : (Circle.exp : ℝ → Circle) =
      AddCircle.homeomorphCircle' ∘ ((↑) : ℝ → AddCircle (2 * π)) := by
    ext θ; rfl
  have hmap_eq : ∀ a : ℝ,
      (ENNReal.ofReal (2 * π)⁻¹ • (volume.restrict (Ioc a (a + 2 * π)) : Measure ℝ)).map
          Circle.exp =
        (ENNReal.ofReal (2 * π)⁻¹ • (volume : Measure (AddCircle (2 * π)))).map
          AddCircle.homeomorphCircle' := fun a ↦ by
    have hmka : (volume.restrict (Ioc a (a + 2 * π)) : Measure ℝ).map
        ((↑) : ℝ → AddCircle (2 * π)) = (volume : Measure (AddCircle (2 * π))) :=
      (AddCircle.measurePreserving_mk (2 * π) a).map_eq
    have hmk_meas : AEMeasurable ((↑) : ℝ → AddCircle (2 * π))
        (volume.restrict (Ioc a (a + 2 * π))) := AddCircle.measurable_mk'.aemeasurable
    have hsmul_mk :
        ((ENNReal.ofReal (2 * π)⁻¹ • (volume.restrict (Ioc a (a + 2 * π)) : Measure ℝ)).map
          ((↑) : ℝ → AddCircle (2 * π))) =
          ENNReal.ofReal (2 * π)⁻¹ • (volume : Measure (AddCircle (2 * π))) := by
      calc
        ((ENNReal.ofReal (2 * π)⁻¹ • (volume.restrict (Ioc a (a + 2 * π)) : Measure ℝ)).map
            ((↑) : ℝ → AddCircle (2 * π)))
            = ENNReal.ofReal (2 * π)⁻¹ •
                ((volume.restrict (Ioc a (a + 2 * π)) : Measure ℝ).map
                  ((↑) : ℝ → AddCircle (2 * π))) :=
              Measure.map_smul (ENNReal.ofReal (2 * π)⁻¹) hmk_meas
        _ = ENNReal.ofReal (2 * π)⁻¹ • (volume : Measure (AddCircle (2 * π))) := by rw [hmka]
    rw [hcirc, ← Measure.map_map AddCircle.homeomorphCircle'.continuous.measurable
      AddCircle.measurable_mk', hsmul_mk]
  rw [hmap_eq t, ← hmap_eq 0, zero_add, ← hwd]
  have : IsFiniteMeasure circleLebesgueMeasure := by
    rw [circleLebesgueMeasure_def]
    exact TauCeti.isFiniteMeasure_circleDensityMeasure (circleIntegrable_const 1 0 1)
  have : IsFiniteMeasure ((volume.restrict (Ioc 0 (2 * π))).withDensity
      fun _ ↦ ENNReal.ofReal ((2 * π)⁻¹ * 1)) := by
    rw [hwd]
    have hfin : (volume.restrict (Ioc 0 (2 * π))) Set.univ < ⊤ := by
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc, sub_zero]
      exact ENNReal.ofReal_lt_top
    exact ⟨by simp [ENNReal.mul_lt_top]⟩
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  have heq_l : ∫ z : Circle, f z ∂circleLebesgueMeasure =
      Real.circleAverage (fun ζ : ℂ ↦
        if h : ‖ζ‖ = 1 then f ⟨ζ, mem_sphere_zero_iff_norm.mpr h⟩ else 0) 0 1 := by
    rw [circleLebesgueMeasure_def]
    have hI := TauCeti.integral_circleDensityMeasure (E := ℝ)
      aestronglyMeasurable_const (fun _ _ ↦ zero_le_one)
      (fun ζ : ℂ ↦ if h : ‖ζ‖ = 1 then f ⟨ζ, mem_sphere_zero_iff_norm.mpr h⟩ else 0)
    have hcongr : ∫ z : Circle, f z ∂TauCeti.circleDensityMeasure (fun _ ↦ 1) =
        ∫ z : Circle, (if h : ‖(z : ℂ)‖ = 1 then
          f ⟨(z : ℂ), mem_sphere_zero_iff_norm.mpr h⟩ else 0)
          ∂TauCeti.circleDensityMeasure (fun _ ↦ 1) :=
      integral_congr_ae (Eventually.of_forall fun z ↦ by
        simp only [Circle.norm_coe z, dite_true]; rfl)
    rw [hcongr]
    simpa only [one_smul] using hI
  rw [heq_l]
  have hν : ((volume.restrict (Ioc 0 (2 * π))).withDensity
      fun _ ↦ ENNReal.ofReal ((2 * π)⁻¹ * 1)).restrict (Ioc 0 (0 + 2 * π)) =
      (volume.restrict (Ioc 0 (2 * π))).withDensity
        fun _ ↦ ENNReal.ofReal ((2 * π)⁻¹ * 1) := by
    rw [zero_add, restrict_withDensity measurableSet_Ioc,
      Measure.restrict_restrict_of_subset subset_rfl]
  rw [TauCeti.integral_map_circleExp_of_restrict_Ioc hν (fun z ↦ f z),
    integral_withDensity_eq_integral_toReal_smul₀ aemeasurable_const
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    Real.circleAverage_def, intervalIntegral.integral_of_le (by positivity), ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  have hcm : ‖circleMap 0 1 θ‖ = 1 := by simp [circleMap]
  have hce : (⟨circleMap 0 1 θ, mem_sphere_zero_iff_norm.mpr hcm⟩ : Circle) = Circle.exp θ := by
    ext; simp [Circle.coe_exp, circleMap]
  have h0 : 0 ≤ (2 * π)⁻¹ := by positivity
  simp only [hcm, dite_true, hce, ENNReal.toReal_ofReal h0, mul_one, smul_eq_mul]

private lemma circleLebesgueMeasure_eq_map_addCircle (h2pi : Fact (0 < 2 * π)) :
    circleLebesgueMeasure =
      (ENNReal.ofReal (2 * π)⁻¹ •
        (volume : Measure (AddCircle (2 * π)))).map AddCircle.homeomorphCircle' := by
  have hcirc : (Circle.exp : ℝ → Circle) =
      AddCircle.homeomorphCircle' ∘ ((↑) : ℝ → AddCircle (2 * π)) := by
    ext θ; rfl
  have hmk_meas : AEMeasurable ((↑) : ℝ → AddCircle (2 * π))
      (volume.restrict (Ioc 0 (2 * π))) := AddCircle.measurable_mk'.aemeasurable
  have hmk0 : Measure.map ((↑) : ℝ → AddCircle (2 * π)) (volume.restrict (Ioc 0 (2 * π))) =
      volume := by
    simpa only [zero_add] using (AddCircle.measurePreserving_mk (2 * π) 0).map_eq
  rw [circleLebesgueMeasure_eq_map_exp_Ioc 0, zero_add, hcirc,
    ← Measure.map_map AddCircle.homeomorphCircle'.continuous.measurable
      AddCircle.measurable_mk', Measure.map_smul (ENNReal.ofReal (2 * π)⁻¹) hmk_meas, hmk0]

/-- `circleLebesgueMeasure` is a probability measure on `Circle`. -/
instance instIsProbabilityMeasureCircleLebesgueMeasure :
    IsProbabilityMeasure circleLebesgueMeasure where
  measure_univ := by
    have h2pi : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
    rw [circleLebesgueMeasure_eq_map_addCircle h2pi,
      Measure.map_apply AddCircle.homeomorphCircle'.continuous.measurable MeasurableSet.univ,
      preimage_univ, smul_apply, smul_eq_mul, AddCircle.measure_univ,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one]

/-- The topological support of `circleLebesgueMeasure` is all of `Circle`. -/
theorem support_circleLebesgueMeasure : circleLebesgueMeasure.support = Set.univ :=
  support_circleDensityMeasure_eq_univ continuous_const (fun _ _ ↦ zero_lt_one)

/-- The topological support of `circleLebesgueMeasure` is infinite. -/
theorem infinite_support_circleLebesgueMeasure : circleLebesgueMeasure.support.Infinite :=
  infinite_support_circleDensityMeasure continuous_const (fun _ _ ↦ zero_lt_one)

/-- Integration against `circleLebesgueMeasure` equals `Real.circleAverage` on the unit circle. -/
theorem integral_circleLebesgueMeasure_eq_circleAverage {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℂ → E) :
    ∫ z : Circle, f (z : ℂ) ∂circleLebesgueMeasure = Real.circleAverage f 0 1 := by
  rw [circleLebesgueMeasure_def]
  have h := TauCeti.integral_circleDensityMeasure (E := E)
    (aestronglyMeasurable_const) (fun _ _ ↦ zero_le_one) f
  simpa only [one_smul] using h

/-- Left multiplication by any `ζ : Circle` preserves `circleLebesgueMeasure`. -/
theorem measurePreserving_mul_circleLebesgueMeasure (ζ : Circle) :
    MeasurePreserving (fun z : Circle ↦ ζ * z) circleLebesgueMeasure circleLebesgueMeasure := by
  have h2pi : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  obtain ⟨a, ha⟩ := AddCircle.homeomorphCircle'.surjective ζ
  have heq : (fun z : Circle ↦ ζ * z) ∘ AddCircle.homeomorphCircle' =
      AddCircle.homeomorphCircle' ∘ (fun x : AddCircle (2 * π) ↦ a + x) := by
    ext x
    simp only [Function.comp_apply, ← ha]
    apply congrArg (fun z : Circle ↦ (z : ℂ))
    induction a using QuotientAddGroup.induction_on with | H θ =>
    induction x using QuotientAddGroup.induction_on with | H φ =>
    change AddCircle.homeomorphCircle' (θ : AddCircle (2 * π)) *
        AddCircle.homeomorphCircle' (φ : AddCircle (2 * π)) =
      AddCircle.homeomorphCircle' ((θ + φ : ℝ) : AddCircle (2 * π))
    rw [AddCircle.homeomorphCircle'_apply_mk, AddCircle.homeomorphCircle'_apply_mk,
      AddCircle.homeomorphCircle'_apply_mk, Circle.exp_add]
  have hmp_add : MeasurePreserving (fun x : AddCircle (2 * π) ↦ a + x)
      (ENNReal.ofReal (2 * π)⁻¹ • (volume : Measure (AddCircle (2 * π))))
      (ENNReal.ofReal (2 * π)⁻¹ • (volume : Measure (AddCircle (2 * π)))) :=
    (MeasureTheory.measurePreserving_add_left
      (volume : Measure (AddCircle (2 * π))) a).smul_measure _
  have hm : Measurable (fun z : Circle ↦ ζ * z) :=
    (continuous_const.mul continuous_id).measurable
  have hm_add : Measurable (fun x : AddCircle (2 * π) ↦ a + x) :=
    (continuous_const_add a).measurable
  refine ⟨hm, ?_⟩
  rw [circleLebesgueMeasure_eq_map_addCircle h2pi,
    Measure.map_map hm AddCircle.homeomorphCircle'.continuous.measurable, heq,
    ← Measure.map_map AddCircle.homeomorphCircle'.continuous.measurable hm_add, hmp_add.map_eq]

/-- Inversion `z ↦ z⁻¹` (complex conjugation on `Circle`) preserves `circleLebesgueMeasure`. -/
theorem measurePreserving_inv_circleLebesgueMeasure :
    MeasurePreserving (fun z : Circle ↦ z⁻¹) circleLebesgueMeasure circleLebesgueMeasure := by
  have h2pi : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have heq : (fun z : Circle ↦ z⁻¹) ∘ AddCircle.homeomorphCircle' =
      AddCircle.homeomorphCircle' ∘ (fun x : AddCircle (2 * π) ↦ -x) := by
    ext x
    simp only [Function.comp_apply]
    apply congrArg (fun z : Circle ↦ (z : ℂ))
    induction x using QuotientAddGroup.induction_on with | H θ =>
    change (AddCircle.homeomorphCircle' (θ : AddCircle (2 * π)))⁻¹ =
      AddCircle.homeomorphCircle' ((-θ : ℝ) : AddCircle (2 * π))
    rw [AddCircle.homeomorphCircle'_apply_mk, AddCircle.homeomorphCircle'_apply_mk, Circle.exp_neg]
  have hmp_neg : MeasurePreserving (fun x : AddCircle (2 * π) ↦ -x)
      (ENNReal.ofReal (2 * π)⁻¹ • (volume : Measure (AddCircle (2 * π))))
      (ENNReal.ofReal (2 * π)⁻¹ • (volume : Measure (AddCircle (2 * π)))) :=
    (Measure.measurePreserving_neg
      (volume : Measure (AddCircle (2 * π)))).smul_measure _
  have hm : Measurable (fun z : Circle ↦ z⁻¹) := continuous_inv.measurable
  refine ⟨hm, ?_⟩
  rw [circleLebesgueMeasure_eq_map_addCircle h2pi,
    Measure.map_map hm AddCircle.homeomorphCircle'.continuous.measurable, heq,
    ← Measure.map_map AddCircle.homeomorphCircle'.continuous.measurable
      continuous_neg.measurable, hmp_neg.map_eq]

private lemma exp_image_Icc_neg_pi_pi :
    Circle.exp '' Icc (-π) π = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
  refine ⟨Complex.arg (z : ℂ), ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩,
    Circle.exp_arg z⟩

/-- The normalized arc-length measure of the centered closed arc `Circle.exp '' Icc (-δ) δ` is
`ENNReal.ofReal (δ / π)` for every `0 ≤ δ ≤ π`. -/
theorem circleLebesgueMeasure_exp_image_Icc {δ : ℝ} (hδ0 : 0 ≤ δ) (hδπ : δ ≤ π) :
    circleLebesgueMeasure (Circle.exp '' Icc (-δ) δ) = ENNReal.ofReal (δ / π) := by
  rcases eq_or_lt_of_le hδπ with rfl | hlt
  · rw [exp_image_Icc_neg_pi_pi, measure_univ, div_self Real.pi_pos.ne', ENNReal.ofReal_one]
  · have hmeas : MeasurableSet (Circle.exp '' Icc (-δ) δ) :=
      (isCompact_Icc.image Circle.exp.continuous).isClosed.measurableSet
    rw [circleLebesgueMeasure_eq_map_exp_Ioc (-π),
      Measure.map_apply Circle.exp.continuous.measurable hmeas, smul_apply, smul_eq_mul,
      Measure.restrict_apply (hmeas.preimage Circle.exp.continuous.measurable)]
    have hpre : Circle.exp ⁻¹' (Circle.exp '' Icc (-δ) δ) ∩ Ioc (-π) π = Icc (-δ) δ := by
      ext t
      refine ⟨fun ⟨⟨s, hs, hse⟩, ht⟩ ↦ ?_, fun ht ↦ ⟨⟨t, ht, rfl⟩, ?_⟩⟩
      · have hs_ioc : s ∈ Ioc (-π) π := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hst := Circle.exp_injOn_Ioc (by linarith) hs_ioc ht hse
        rwa [← hst]
      · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [show -π + 2 * π = π by ring, hpre, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [Real.pi_pos.ne']
    ring

/-- Lower bound on the normalized arc-length measure of a closed ball on `Circle`:
`ENNReal.ofReal (r / π) ≤ circleLebesgueMeasure (closedBall ζ r)` for `0 ≤ r ≤ 2`. -/
theorem circleLebesgueMeasure_closedBall_ge {ζ : Circle} {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    ENNReal.ofReal (r / π) ≤ circleLebesgueMeasure (Metric.closedBall ζ r) := by
  have hsub : (fun z : Circle ↦ ζ * z) '' (Circle.exp '' Icc (-r) r) ⊆ Metric.closedBall ζ r := by
    rintro _ ⟨w, ⟨θ, hθ, rfl⟩, rfl⟩
    change dist (ζ * Circle.exp θ) ζ ≤ r
    change dist ((ζ * Circle.exp θ : Circle) : ℂ) (ζ : ℂ) ≤ r
    rw [Complex.dist_eq, Circle.coe_mul,
      show (ζ : ℂ) * (Circle.exp θ : ℂ) - (ζ : ℂ) = (ζ : ℂ) * ((Circle.exp θ : ℂ) - 1) by ring,
      norm_mul, Circle.norm_coe, one_mul, Complex.norm_circleExp_sub_one]
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have habs : |θ| ≤ r := abs_le.mpr hθ
    rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at hsin
    linarith
  have hpre : Circle.exp '' Icc (-r) r ⊆ (fun z : Circle ↦ ζ * z) ⁻¹' Metric.closedBall ζ r :=
    Set.image_subset_iff.mp hsub
  have hrπ : r ≤ π := hr2.trans (by linarith [Real.two_le_pi])
  calc
    ENNReal.ofReal (r / π) = circleLebesgueMeasure (Circle.exp '' Icc (-r) r) :=
      (circleLebesgueMeasure_exp_image_Icc hr0 hrπ).symm
    _ ≤ circleLebesgueMeasure ((fun z : Circle ↦ ζ * z) ⁻¹' Metric.closedBall ζ r) :=
      measure_mono hpre
    _ = circleLebesgueMeasure (Metric.closedBall ζ r) :=
      (measurePreserving_mul_circleLebesgueMeasure ζ).measure_preimage
        measurableSet_closedBall.nullMeasurableSet

/-- Upper bound on the normalized arc-length measure of a closed ball on `Circle`:
`circleLebesgueMeasure (closedBall ζ r) ≤ ENNReal.ofReal (r / 2)` for `0 ≤ r ≤ 2`. -/
theorem circleLebesgueMeasure_closedBall_le {ζ : Circle} {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    circleLebesgueMeasure (Metric.closedBall ζ r) ≤ ENNReal.ofReal (r / 2) := by
  have hsub : (fun z : Circle ↦ ζ * z) ⁻¹' Metric.closedBall ζ r ⊆
      Circle.exp '' Icc (-(π / 2 * r)) (π / 2 * r) := by
    intro w hw
    have hw' : ‖(w : ℂ) - 1‖ ≤ r := by
      have hmem : ζ * w ∈ Metric.closedBall ζ r := hw
      change dist ((ζ * w : Circle) : ℂ) (ζ : ℂ) ≤ r at hmem
      rw [Complex.dist_eq, Circle.coe_mul,
        show (ζ : ℂ) * (w : ℂ) - (ζ : ℂ) = (ζ : ℂ) * ((w : ℂ) - 1) by ring,
        norm_mul, Circle.norm_coe, one_mul] at hmem
      exact hmem
    let θ : ℝ := Complex.arg (w : ℂ)
    have hθ_range : θ ∈ Ioc (-π) π := ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    have hθ_half : |θ / 2| ≤ π / 2 := by
      rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨hθ_range.1.le, hθ_range.2⟩) zero_le_two
    have hsin_lower : 2 / π * |θ / 2| ≤ |Real.sin (θ / 2)| := by
      rcases le_total 0 (θ / 2) with hpos | hneg
      · rw [abs_of_nonneg hpos, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hpos
          (by linarith [abs_of_nonneg hpos, Real.pi_pos]))]
        exact Real.mul_le_sin hpos (by rwa [abs_of_nonneg hpos] at hθ_half)
      · have hneg' : 0 ≤ -(θ / 2) := neg_nonneg.mpr hneg
        have hsin_le' := Real.mul_le_sin hneg' (by rwa [abs_of_nonpos hneg] at hθ_half)
        rw [Real.sin_neg] at hsin_le'
        rw [abs_of_nonpos hneg, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le hneg
          (by linarith [abs_of_nonpos hneg, Real.pi_pos]))]
        exact hsin_le'
    have hnorm : 2 * |Real.sin (θ / 2)| ≤ r := by
      rw [← Complex.norm_circleExp_sub_one θ, Circle.exp_arg w]
      exact hw'
    have habs_theta : |θ| ≤ π / 2 * r := by
      have h1 : 2 / π * |θ| ≤ r := by
        have h2 : 2 * (2 / π * (|θ| / 2)) = 2 / π * |θ| := by ring
        rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at hsin_lower
        linarith
      have hpi : 0 < π := Real.pi_pos
      calc
        |θ| = π / 2 * (2 / π * |θ|) := by field_simp [hpi.ne']
        _ ≤ π / 2 * r := mul_le_mul_of_nonneg_left h1 (by positivity)
    exact ⟨θ, abs_le.mp habs_theta, Circle.exp_arg w⟩
  have hδ0 : 0 ≤ π / 2 * r := by positivity
  have hδπ : π / 2 * r ≤ π := by nlinarith [Real.pi_pos]
  calc
    circleLebesgueMeasure (Metric.closedBall ζ r)
        = circleLebesgueMeasure ((fun z : Circle ↦ ζ * z) ⁻¹' Metric.closedBall ζ r) :=
      ((measurePreserving_mul_circleLebesgueMeasure ζ).measure_preimage
        measurableSet_closedBall.nullMeasurableSet).symm
    _ ≤ circleLebesgueMeasure (Circle.exp '' Icc (-(π / 2 * r)) (π / 2 * r)) :=
      measure_mono hsub
    _ = ENNReal.ofReal (π / 2 * r / π) := circleLebesgueMeasure_exp_image_Icc hδ0 hδπ
    _ = ENNReal.ofReal (r / 2) := by
      congr 1; field_simp [Real.pi_pos.ne']

/-- On `Circle`, the Poisson kernel `poissonKernel 0 z` integrates to `1` against
`circleLebesgueMeasure` for every `‖z‖ < 1`. -/
theorem integral_poissonKernel_circleLebesgueMeasure {z : ℂ} (hz : ‖z‖ < 1) :
    ∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) ∂circleLebesgueMeasure = 1 := by
  rw [integral_circleLebesgueMeasure_eq_circleAverage]
  simpa using TauCeti.circleAverage_poissonKernel (c := 0) (R := 1) (w := z) (by simpa)

end MeasureTheory
