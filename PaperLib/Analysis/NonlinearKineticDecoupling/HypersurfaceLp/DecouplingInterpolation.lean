module

public import PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceLp.WeightedBernstein
public import TauCeti.MeasureTheory.Integral.RieszThorin

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# Multi-Piece Fourier Multiplier Riesz–Thorin and Decoupling Interpolation

standard Lean axioms Riesz–Thorin interpolation for multi-piece Fourier multiplier operators on
`(Fin k × ℝ^d, count.prod volume) → (ℝ^d, volume)`.

## Main declarations

* `unitSmoothBump`, `unitSmoothKernel`, `affineReproKernel`: affine frequency
  reproducing kernels with `L¹` norm independent of the affine equivalence `A` and center `ξ₀`.
* `eLpNorm_multiConvFun_riesz_thorin`: multi-piece Riesz–Thorin interpolation lifting `L²` and
  `L^{p₁}` (`2 < p₁ ≤ ∞`) bounds on simple functions to Schwartz tuples at `2 < p < p₁`.
* `flat_ellp_lp_decoupling`: flat `ℓ^p(L^p)` decoupling for finite ellipsoid families with
  bounded `2`-dilation overlap.
* `decoupling_interpolate_ellp_lp`: sharp `ℓ^p(L^p)` decoupling interpolation between `p = 2`
  and `p = p₁` preserving the `(#s)^(1/2 - 1/p)` exponent for all `2 ≤ p ≤ p₁`.
-/

@[expose] public section

namespace MeasureTheory

open PaperLib.MeasureTheory

open scoped ENNReal NNReal ContDiff FourierTransform RealInnerProductSpace Convolution Pointwise
open scoped SchwartzMap
open Complex Real Filter Topology

section AffineMultiplierKernels

variable {d : ℕ}

/-- Fixed smooth radial cutoff on `ℝ^d` equal to `1` on `closedBall 0 1`, supported in
`closedBall 0 2`, with values in `[0, 1]`. -/
noncomputable def unitSmoothBump (d : ℕ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  let χ := bourgainDemeterRadialBump d (by norm_num : (0 : ℝ) < 4)
  let Φ : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦ (χ ξ : ℂ)
  have hΦ_supp : HasCompactSupport Φ := χ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hΦ_sm : ContDiff ℝ ∞ Φ :=
    Complex.ofRealCLM.contDiff.comp (χ.contDiff (n := (⊤ : ℕ∞)))
  hΦ_supp.toSchwartzMap hΦ_sm

/-- `unitSmoothBump d` equals `1` on the closed unit ball `‖ξ‖ ≤ 1`. -/
lemma unitSmoothBump_eq_one {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ ≤ 1) :
    unitSmoothBump d ξ = 1 := by
  let χ := bourgainDemeterRadialBump d (by norm_num : (0 : ℝ) < 4)
  have hmem : ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) χ.rIn := by
    rw [Metric.mem_closedBall, dist_zero_right, bourgainDemeterRadialBump_rIn]
    linarith
  change ((χ ξ : ℝ) : ℂ) = 1
  simp [χ.one_of_mem_closedBall hmem]

/-- `unitSmoothBump d` vanishes outside the closed ball of radius `2`. -/
lemma unitSmoothBump_eq_zero {ξ : EuclideanSpace ℝ (Fin d)} (hξ : 2 < ‖ξ‖) :
    unitSmoothBump d ξ = 0 := by
  let χ := bourgainDemeterRadialBump d (by norm_num : (0 : ℝ) < 4)
  have hnot : ξ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) χ.rOut := by
    rw [Metric.mem_ball, dist_zero_right, bourgainDemeterRadialBump_rOut]
    linarith
  have hnot' : ξ ∉ Function.support (χ : EuclideanSpace ℝ (Fin d) → ℝ) := by
    intro hm
    exact hnot (χ.support_eq ▸ hm)
  change ((χ ξ : ℝ) : ℂ) = 0
  rw [Function.notMem_support.mp hnot', Complex.ofReal_zero]

/-- Pointwise norm bound `‖unitSmoothBump d ξ‖ ≤ 1`. -/
lemma norm_unitSmoothBump_le_one (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖unitSmoothBump d ξ‖ ≤ 1 := by
  let χ := bourgainDemeterRadialBump d (by norm_num : (0 : ℝ) < 4)
  change ‖((χ ξ : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_of_nonneg (χ.nonneg' ξ)]
  exact χ.le_one

/-- Unit smooth Fourier reproducing kernel `Ψ₁ = 𝓕⁻ (unitSmoothBump d) ∈ 𝓢(ℝ^d, ℂ)`. -/
noncomputable def unitSmoothKernel (d : ℕ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  𝓕⁻ (unitSmoothBump d)

/-- Fourier transform of `unitSmoothKernel d` recovers `unitSmoothBump d`. -/
lemma fourier_unitSmoothKernel (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (unitSmoothKernel d : EuclideanSpace ℝ (Fin d) → ℂ) ξ = unitSmoothBump d ξ := by
  rw [← SchwartzMap.fourier_coe]
  change (𝓕 (𝓕⁻ (unitSmoothBump d) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))) ξ = unitSmoothBump d ξ
  rw [FourierTransform.fourier_fourierInv_eq]

/-- Affine frequency-space reproducing kernel adapted to `A '' closedBall 0 1 + ξ₀`.
Its Fourier transform equals `unitSmoothBump d (A.symm (ξ - ξ₀))`, and its `L¹` norm equals
`∫ u, ‖unitSmoothKernel d u‖` independently of `A` and `ξ₀`. -/
noncomputable def affineReproKernel
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (ξ₀ : EuclideanSpace ℝ (Fin d)) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  ((|(cleAdjoint A).toLinearEquiv.toLinearMap.det| : ℝ) : ℂ) •
    schwartzFreqAffine A ξ₀ (unitSmoothKernel d)

/-- Fourier transform of `affineReproKernel A ξ₀` at `ξ` equals `unitSmoothBump d (A⁻¹(ξ - ξ₀))`. -/
lemma fourier_affineReproKernel
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (ξ₀ ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (affineReproKernel A ξ₀ : EuclideanSpace ℝ (Fin d) → ℂ) ξ =
      unitSmoothBump d (A.symm (ξ - ξ₀)) := by
  set J : ℝ := |(cleAdjoint A).toLinearEquiv.toLinearMap.det|
  have hJ_pos : 0 < J := abs_pos.mpr (cleAdjoint A).toLinearEquiv.isUnit_det'.ne_zero
  have hsmul : 𝓕 (affineReproKernel A ξ₀ : EuclideanSpace ℝ (Fin d) → ℂ) ξ =
      (J : ℂ) * 𝓕 (schwartzFreqAffine A ξ₀ (unitSmoothKernel d) :
        EuclideanSpace ℝ (Fin d) → ℂ) ξ := by
    simp only [affineReproKernel, Real.fourier_eq]
    simp_rw [smul_apply, smul_eq_mul, Circle.smul_def, smul_eq_mul]
    rw [← integral_const_mul]
    congr 1; ext x; ring
  rw [hsmul, fourier_schwartzFreqAffine, fourier_unitSmoothKernel]
  change (J : ℂ) * (((J⁻¹ : ℝ) : ℂ) • unitSmoothBump d (A.symm (ξ - ξ₀))) = _
  rw [smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hJ_pos.ne',
    Complex.ofReal_one, one_mul]

/-- Uniform `L^∞` bound `‖𝓕 (affineReproKernel A ξ₀) ξ‖ ≤ 1`. -/
lemma norm_fourier_affineReproKernel_le_one
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (ξ₀ ξ : EuclideanSpace ℝ (Fin d)) :
    ‖𝓕 (affineReproKernel A ξ₀ : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ ≤ 1 := by
  rw [fourier_affineReproKernel]
  exact norm_unitSmoothBump_le_one _

/-- `𝓕 (affineReproKernel A ξ₀)` equals `1` on the affine ellipsoid `‖A⁻¹(ξ - ξ₀)‖ ≤ 1`. -/
lemma fourier_affineReproKernel_eq_one
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (ξ₀ ξ : EuclideanSpace ℝ (Fin d)) (hξ : ‖A.symm (ξ - ξ₀)‖ ≤ 1) :
    𝓕 (affineReproKernel A ξ₀ : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 1 := by
  rw [fourier_affineReproKernel]
  exact unitSmoothBump_eq_one hξ

/-- Frequency support of `affineReproKernel A ξ₀` lies in the `2`-dilated ellipsoid. -/
lemma tsupport_fourier_affineReproKernel_subset
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (ξ₀ : EuclideanSpace ℝ (Fin d)) :
    tsupport (𝓕 (affineReproKernel A ξ₀ : EuclideanSpace ℝ (Fin d) → ℂ)) ⊆
      {ξ | ‖A.symm (ξ - ξ₀)‖ ≤ 2} := by
  have hclosed : IsClosed {ξ : EuclideanSpace ℝ (Fin d) | ‖A.symm (ξ - ξ₀)‖ ≤ 2} :=
    isClosed_le (by fun_prop) continuous_const
  refine closure_minimal (fun ξ hξ ↦ ?_) hclosed
  change ‖A.symm (ξ - ξ₀)‖ ≤ 2
  by_contra hlt
  have hzero : 𝓕 (affineReproKernel A ξ₀ : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 0 := by
    rw [fourier_affineReproKernel]
    exact unitSmoothBump_eq_zero (lt_of_not_ge hlt)
  exact hξ hzero

/-- Scale- and translation-invariance of the `L¹` norm of `affineReproKernel A ξ₀`. -/
lemma integral_norm_affineReproKernel
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (ξ₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ u : EuclideanSpace ℝ (Fin d), ‖affineReproKernel A ξ₀ u‖ =
      ∫ u : EuclideanSpace ℝ (Fin d), ‖unitSmoothKernel d u‖ := by
  set J : ℝ := |(cleAdjoint A).toLinearEquiv.toLinearMap.det|
  have hJ_pos : 0 < J := abs_pos.mpr (cleAdjoint A).toLinearEquiv.isUnit_det'.ne_zero
  have hdet : (cleAdjoint A).toLinearEquiv.toLinearMap.det ≠ 0 :=
    (cleAdjoint A).toLinearEquiv.isUnit_det'.ne_zero
  have hpt : ∀ u : EuclideanSpace ℝ (Fin d),
      ‖affineReproKernel A ξ₀ u‖ = J * ‖unitSmoothKernel d (cleAdjoint A u)‖ := fun u ↦ by
    simp only [affineReproKernel, smul_apply, schwartzFreqAffine_apply, smul_eq_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_abs, Circle.norm_smul, J]
  simp_rw [hpt]
  rw [integral_const_mul]
  have hmap : Measure.map (cleAdjoint A) (volume : Measure (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal J⁻¹ • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    simpa [J] using Measure.map_linearMap_addHaar_eq_smul_addHaar
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hdet
  have hcov : ∫ u : EuclideanSpace ℝ (Fin d), ‖unitSmoothKernel d (cleAdjoint A u)‖ =
      J⁻¹ * ∫ v : EuclideanSpace ℝ (Fin d), ‖unitSmoothKernel d v‖ := by
    have h1 := integral_map (cleAdjoint A).continuous.measurable.aemeasurable
      ((unitSmoothKernel d).continuous.norm.aestronglyMeasurable
        (μ := Measure.map (cleAdjoint A) volume))
    rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at h1
    exact h1.symm
  rw [hcov, ← mul_assoc, mul_inv_cancel₀ hJ_pos.ne', one_mul]

/-- Frequency support of `SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) K g` is
contained in that of `K`. -/
lemma tsupport_fourier_schwartzMap_convolution_subset
    (K g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    tsupport (𝓕 (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) K g :
      EuclideanSpace ℝ (Fin d) → ℂ)) ⊆
      tsupport (𝓕 (K : EuclideanSpace ℝ (Fin d) → ℂ)) := by
  have heq : 𝓕 (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) K g :
      EuclideanSpace ℝ (Fin d) → ℂ) =
      fun ξ ↦ 𝓕 (K : EuclideanSpace ℝ (Fin d) → ℂ) ξ *
        𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ := by
    ext ξ
    rw [← SchwartzMap.fourier_coe, SchwartzMap.fourier_convolution,
      SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply',
      SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  rw [heq]
  exact tsupport_mul_subset_left

/-- Reproducing identity `SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) K g = g`
when `𝓕 K = 1` on `tsupport (𝓕 g)`. -/
lemma schwartzMap_convolution_eq_self (K g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (h1 : ∀ ξ ∈ tsupport (𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ)),
      𝓕 (K : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 1) :
    SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) K g = g := by
  have hmul : SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (𝓕 K) (𝓕 g) = 𝓕 g := by
    ext ξ
    rw [SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply',
      SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
    by_cases hξ : ξ ∈ tsupport (𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ))
    · rw [h1 ξ hξ, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hξ, mul_zero]
  have hF : 𝓕 (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) K g) = 𝓕 g := by
    rw [SchwartzMap.fourier_convolution, hmul]
  have hinv := congrArg 𝓕⁻ hF
  rwa [FourierTransform.fourierInv_fourier_eq, FourierTransform.fourierInv_fourier_eq] at hinv

end AffineMultiplierKernels

section MultiPieceRieszThorin

variable {d k : ℕ}

/-- Norm bound `‖ContinuousLinearMap.mul ℂ ℂ‖ₑ ≤ 1` for Young's convolution inequality. -/
private lemma enorm_clm_mul_le_one : ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ ≤ 1 := by
  have hle : ‖ContinuousLinearMap.mul ℂ ℂ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦ ?_
    simp
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal hle).trans_eq ENNReal.ofReal_one

/-- Product measure `Measure.count.prod volume` on `Fin k × ℝ^d`. -/
noncomputable abbrev prodCountVol (d k : ℕ) :
    Measure (Fin k × EuclideanSpace ℝ (Fin d)) :=
  (Measure.count : Measure (Fin k)).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))

private lemma measurable_uncurry_fin {α : Type*} [MeasurableSpace α]
    (f : Fin k → α → ℂ) (hf : ∀ i : Fin k, Measurable (f i)) :
    Measurable (fun z : Fin k × α ↦ f z.1 z.2) := by
  have heq : (fun z : Fin k × α ↦ f z.1 z.2) =
      fun z ↦ ∑ i : Fin k, if z.1 = i then f i z.2 else 0 := by
    ext ⟨j, x⟩; simp
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    ((hf i).comp measurable_snd) measurable_const

/-- Formula for the finite-exponent `eLpNorm` on the product measure `prodCountVol d k`. -/
lemma eLpNorm_prodCountVol_finite {r : ℝ} (hr : 0 < r)
    {H : Fin k × EuclideanSpace ℝ (Fin d) → ℂ}
    (hH : AEStronglyMeasurable H (prodCountVol d k)) :
    eLpNorm H (ENNReal.ofReal r) (prodCountVol d k) =
      (∑ i : Fin k, ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖H (i, x)‖ₑ ^ r) ^ (1 / r) := by
  have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hptop : ENNReal.ofReal r ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hH, ENNReal.toReal_ofReal hr.le]
  congr 1
  rw [prodCountVol, lintegral_prod _ (hH.eNorm.pow_const r), lintegral_count,
    tsum_fintype]

/-- The `L^∞` norm of each `i`-slice of a simple function is bounded by its product `L^∞` norm. -/
lemma eLpNorm_slice_le_prodCountVol_top (H : SimpleFunc (Fin k × EuclideanSpace ℝ (Fin d)) ℂ)
    (i : Fin k) :
    eLpNorm (fun x ↦ H (i, x)) (∞ : ℝ≥0∞) volume ≤ eLpNorm H (∞ : ℝ≥0∞) (prodCountVol d k) := by
  have hslice_m : AEStronglyMeasurable (fun x ↦ H (i, x)) volume :=
    (H.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  rw [eLpNorm_exponent_top hslice_m, eLpNorm_exponent_top H.aestronglyMeasurable]
  refine essSup_le_of_ae_le (eLpNormEssSup H (prodCountVol d k)) ?_
  change ∀ᵐ x ∂volume, ‖H (i, x)‖ₑ ≤ eLpNormEssSup H (prodCountVol d k)
  have hae : ∀ᵐ z ∂(prodCountVol d k), ‖H z‖ₑ ≤ eLpNormEssSup H (prodCountVol d k) :=
    ae_le_eLpNormEssSup
  rw [ae_iff] at hae ⊢
  have hsub : ({i} : Set (Fin k)) ×ˢ
      {x : EuclideanSpace ℝ (Fin d) | ¬‖H (i, x)‖ₑ ≤ eLpNormEssSup H (prodCountVol d k)} ⊆
      {z : Fin k × EuclideanSpace ℝ (Fin d) | ¬‖H z‖ₑ ≤ eLpNormEssSup H (prodCountVol d k)} := by
    rintro ⟨j, x⟩ ⟨hj, hx⟩
    rw [Set.mem_singleton_iff] at hj
    subst hj; exact hx
  have h0 : prodCountVol d k (({i} : Set (Fin k)) ×ˢ
      {x : EuclideanSpace ℝ (Fin d) | ¬‖H (i, x)‖ₑ ≤ eLpNormEssSup H (prodCountVol d k)}) = 0 :=
    measure_mono_null hsub hae
  rw [prodCountVol, Measure.prod_prod, Measure.count_singleton, one_mul] at h0
  exact h0

/-- Every `i`-slice of a function in `L^p(prodCountVol d k)` (`0 < p < ∞`) lies in `L^p(volume)`. -/
lemma memLp_slice_of_memLp_prodCountVol {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ (∞ : ℝ≥0∞))
    {H : Fin k × EuclideanSpace ℝ (Fin d) → ℂ} (hH : MemLp H p (prodCountVol d k)) (i : Fin k) :
    MemLp (fun x ↦ H (i, x)) p volume := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hp_eq : p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal hptop).symm
  have hmeas_i : AEStronglyMeasurable (fun x ↦ H (i, x)) volume := by
    obtain ⟨g, hg_m, hg_ae⟩ := hH.aestronglyMeasurable
    refine ⟨fun x ↦ g (i, x), hg_m.comp_measurable (measurable_const.prodMk measurable_id), ?_⟩
    rw [Filter.EventuallyEq, ae_iff] at hg_ae ⊢
    have hsub : ({i} : Set (Fin k)) ×ˢ {x | ¬H (i, x) = g (i, x)} ⊆ {z | ¬H z = g z} := by
      rintro ⟨j, x⟩ ⟨hj, hx⟩
      rw [Set.mem_singleton_iff] at hj; subst hj; exact hx
    have h0 := measure_mono_null hsub hg_ae
    rwa [prodCountVol, Measure.prod_prod, Measure.count_singleton, one_mul] at h0
  rw [memLp_iff_eLpNorm_of_ne_zero hp0, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmeas_i]
  have hfin : (∑ j : Fin k, ∫⁻ x, ‖H (j, x)‖ₑ ^ p.toReal) ^ (1 / p.toReal) < (∞ : ℝ≥0∞) := by
    have heq := eLpNorm_prodCountVol_finite hr (by exact hH.aestronglyMeasurable)
    rw [← hp_eq] at heq
    exact heq ▸ hH.eLpNorm_lt_top
  refine lt_of_le_of_lt (ENNReal.rpow_le_rpow ?_ (by positivity)) hfin
  exact Finset.single_le_sum (f := fun j : Fin k ↦ ∫⁻ x, ‖H (j, x)‖ₑ ^ p.toReal)
    (fun _ _ ↦ zero_le) (Finset.mem_univ i)

/-- Multi-piece convolution operator:
`(multiConvFun K H) x = ∑ i : Fin k, (K i ⋆[mul ℂ ℂ] H (i, ·)) x`. -/
noncomputable def multiConvFun (K : Fin k → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (H : Fin k × EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ i : Fin k, ((K i : EuclideanSpace ℝ (Fin d) → ℂ)
    ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (fun y ↦ H (i, y))) x

/-- Pointwise integrability of the convolution integrand `t ↦ K t * H (i, x - t)`. -/
lemma integrable_kernel_mul_simpleFunc (K : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (H : SimpleFunc (Fin k × EuclideanSpace ℝ (Fin d)) ℂ) (i : Fin k)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦ K t * H (i, x - t)) volume := by
  obtain ⟨B, hH⟩ := H.exists_forall_norm_le
  have hKi : Integrable (K : EuclideanSpace ℝ (Fin d) → ℂ) volume := K.integrable
  refine (hKi.norm.mul_const B).mono' ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
  · have hm : Measurable (fun t : EuclideanSpace ℝ (Fin d) ↦ H (i, x - t)) :=
      H.measurable.comp (measurable_const.prodMk (measurable_const.sub measurable_id))
    exact (K.continuous.aestronglyMeasurable.mul hm.aestronglyMeasurable)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hH (i, x - t)) (norm_nonneg _)

/-- Strong a.e. measurability of `multiConvFun K H` for any simple function `H`. -/
lemma aestronglyMeasurable_multiConvFun (K : Fin k → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (H : SimpleFunc (Fin k × EuclideanSpace ℝ (Fin d)) ℂ) :
    AEStronglyMeasurable (multiConvFun K H) volume := by
  have heq : multiConvFun K H = fun x ↦ ∑ i : Fin k,
      ((K i : EuclideanSpace ℝ (Fin d) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
        (fun y ↦ H (i, y))) x := rfl
  rw [heq]
  refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin k)) fun i _ ↦ ?_
  have hslice : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ H (i, y)) volume :=
    (H.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  exact (K i).continuous.aestronglyMeasurable.convolution _ hslice

/-- `multiConvFun K` packaged as a `ℂ`-linear map `SimpleFunc (Fin k × ℝ^d) ℂ →ₗ[ℂ] (ℝ^d →ₘ ℂ)`
for direct input into `TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top`. -/
noncomputable def multiConvLinear (K : Fin k → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    SimpleFunc (Fin k × EuclideanSpace ℝ (Fin d)) ℂ →ₗ[ℂ]
      (EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ) where
  toFun H := AEEqFun.mk (multiConvFun K H) (aestronglyMeasurable_multiConvFun K H)
  map_add' H₁ H₂ := by
    refine AEEqFun.ext ?_
    filter_upwards [AEEqFun.coeFn_mk (multiConvFun K ⇑(H₁ + H₂))
        (aestronglyMeasurable_multiConvFun K (H₁ + H₂)),
      AEEqFun.coeFn_add (AEEqFun.mk (multiConvFun K H₁) (aestronglyMeasurable_multiConvFun K H₁))
        (AEEqFun.mk (multiConvFun K H₂) (aestronglyMeasurable_multiConvFun K H₂)),
      AEEqFun.coeFn_mk (multiConvFun K H₁) (aestronglyMeasurable_multiConvFun K H₁),
      AEEqFun.coeFn_mk (multiConvFun K H₂) (aestronglyMeasurable_multiConvFun K H₂)]
      with x hx hadd h1 h2
    rw [hx, hadd, Pi.add_apply, h1, h2]
    dsimp only [multiConvFun]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [convolution_def, ContinuousLinearMap.mul_apply', FunLike.coe_add, Pi.add_apply,
      mul_add]
    exact integral_add (integrable_kernel_mul_simpleFunc (K i) H₁ i x)
      (integrable_kernel_mul_simpleFunc (K i) H₂ i x)
  map_smul' c H := by
    refine AEEqFun.ext ?_
    filter_upwards [AEEqFun.coeFn_mk (multiConvFun K ⇑(c • H))
        (aestronglyMeasurable_multiConvFun K (c • H)),
      AEEqFun.coeFn_smul c (AEEqFun.mk (multiConvFun K H)
        (aestronglyMeasurable_multiConvFun K H)),
      AEEqFun.coeFn_mk (multiConvFun K H) (aestronglyMeasurable_multiConvFun K H)]
      with x hx hsm h1
    rw [hx, RingHom.id_apply, hsm, Pi.smul_apply, h1]
    dsimp only [multiConvFun]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [convolution_def, ContinuousLinearMap.mul_apply', FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    rw [← integral_const_mul]
    congr 1; ext t; ring

/-- The `eLpNorm` of `multiConvLinear K H` coincides with that of `multiConvFun K H`. -/
@[simp]
lemma eLpNorm_multiConvLinear_eq (K : Fin k → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (H : SimpleFunc (Fin k × EuclideanSpace ℝ (Fin d)) ℂ) (p : ℝ≥0∞) :
    eLpNorm (multiConvLinear K H) p volume = eLpNorm (multiConvFun K H) p volume :=
  eLpNorm_congr_ae (AEEqFun.coeFn_mk (multiConvFun K H) (aestronglyMeasurable_multiConvFun K H))

/-- Dominated-convergence + Fatou lift: any `L^p(prodCountVol) → L^p(volume)` (`1 ≤ p < ∞`) bound
on `multiConvLinear K` over simple functions passes to every Schwartz tuple `f : Fin k → 𝓢`. -/
lemma eLpNorm_multiConvFun_le_of_simpleFunc {p : ℝ} (hp : 1 ≤ p)
    (K : Fin k → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) {M : ℝ≥0}
    (hM : ∀ H : SimpleFunc (Fin k × EuclideanSpace ℝ (Fin d)) ℂ,
      eLpNorm (multiConvLinear K H) (ENNReal.ofReal p) volume ≤
        (M : ℝ≥0∞) * eLpNorm H (ENNReal.ofReal p) (prodCountVol d k))
    (f : Fin k → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    eLpNorm (multiConvFun K (fun z ↦ f z.1 z.2)) (ENNReal.ofReal p) volume ≤
      (M : ℝ≥0∞) * eLpNorm (fun z ↦ f z.1 z.2) (ENNReal.ofReal p) (prodCountVol d k) := by
  have hp0 : 0 < p := by linarith
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hq1 : 1 ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal hp
  have hqtop : q ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  let Hf : Fin k × EuclideanSpace ℝ (Fin d) → ℂ := fun z ↦ f z.1 z.2
  have hHf_meas : Measurable Hf :=
    measurable_uncurry_fin (fun i x ↦ (f i : EuclideanSpace ℝ (Fin d) → ℂ) x)
      fun i ↦ (f i).continuous.measurable
  have hHf_memLp : MemLp Hf q (prodCountVol d k) := by
    rw [memLp_iff_eLpNorm_of_ne_zero hq0,
      eLpNorm_prodCountVol_finite hp0 hHf_meas.aestronglyMeasurable]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    refine (ENNReal.sum_lt_top.mpr fun i _ ↦ ?_).ne
    have hfi := ((f i).memLp q hq0 volume).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' hqtop
      (f i).continuous.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at hfi
    have hpow := ENNReal.rpow_lt_top_of_nonneg hp0.le hfi.ne
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
  let g : ℕ → SimpleFunc (Fin k × EuclideanSpace ℝ (Fin d)) ℂ :=
    fun n ↦ SimpleFunc.approxOn Hf hHf_meas (Set.range Hf ∪ {0}) 0 (by simp) n
  -- Pointwise convergence `multiConvFun K (g n) x → multiConvFun K Hf x` by dominated convergence.
  have hpt_tendsto : ∀ x : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n ↦ multiConvFun K (g n) x) atTop (𝓝 (multiConvFun K Hf x)) := by
    intro x
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    let Mf : ℝ := SchwartzMap.seminorm ℂ 0 0 (f i)
    have hKi : Integrable (K i : EuclideanSpace ℝ (Fin d) → ℂ) volume := (K i).integrable
    refine tendsto_integral_of_dominated_convergence
      (bound := fun t ↦ ‖K i t‖ * (2 * Mf)) ?_ (hKi.norm.mul_const (2 * Mf)) ?_ ?_
    · intro n
      exact (integrable_kernel_mul_simpleFunc (K i) (g n) i x).aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun t ↦ ?_
      change ‖K i t * g n (i, x - t)‖ ≤ ‖K i t‖ * (2 * Mf)
      rw [norm_mul]
      have hgn := SimpleFunc.norm_approxOn_zero_le hHf_meas (s := Set.range Hf ∪ {0})
        (by simp) (i, x - t) n
      have hfi_le : ‖Hf (i, x - t)‖ ≤ Mf := SchwartzMap.norm_le_seminorm ℂ (f i) (x - t)
      have h2 : ‖g n (i, x - t)‖ ≤ 2 * Mf := by linarith
      exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    · refine Filter.Eventually.of_forall fun t ↦ ?_
      have hlim : Tendsto (fun n ↦ g n (i, x - t)) atTop (𝓝 (Hf (i, x - t))) :=
        SimpleFunc.tendsto_approxOn hHf_meas (by simp)
          (subset_closure (Or.inl ⟨(i, x - t), rfl⟩))
      exact tendsto_const_nhds.mul hlim
  -- Convergence `eLpNorm (g n) q μ → eLpNorm Hf q μ` via `tendsto_approxOn_range_Lp_eLpNorm`.
  have hgn_sub : Tendsto (fun n ↦ eLpNorm (⇑(g n) - Hf) q (prodCountVol d k)) atTop (𝓝 0) :=
    SimpleFunc.tendsto_approxOn_range_Lp_eLpNorm hqtop hHf_meas hHf_memLp.eLpNorm_lt_top
  have hgn_le : ∀ n, eLpNorm (g n) q (prodCountVol d k) ≤
      eLpNorm Hf q (prodCountVol d k) + eLpNorm (⇑(g n) - Hf) q (prodCountVol d k) := fun n ↦ by
    have heq : (g n : _ → ℂ) = Hf + (⇑(g n) - Hf) := by ext z; simp
    calc eLpNorm (g n) q (prodCountVol d k)
        = eLpNorm (Hf + (⇑(g n) - Hf)) q (prodCountVol d k) :=
          congrArg (fun u ↦ eLpNorm u q (prodCountVol d k)) heq
      _ ≤ eLpNorm Hf q (prodCountVol d k) + eLpNorm (⇑(g n) - Hf) q (prodCountVol d k) :=
          eLpNorm_add_le hq1
  have hrhs_lim : Tendsto
      (fun n ↦ (M : ℝ≥0∞) * (eLpNorm Hf q (prodCountVol d k) +
        eLpNorm (⇑(g n) - Hf) q (prodCountVol d k))) atTop
      (𝓝 ((M : ℝ≥0∞) * (eLpNorm Hf q (prodCountVol d k) + 0))) :=
    ENNReal.Tendsto.const_mul (tendsto_const_nhds.add hgn_sub) (Or.inr ENNReal.coe_ne_top)
  have hconv_asm : AEStronglyMeasurable (multiConvFun K Hf) volume := by
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    exact (K i).continuous.aestronglyMeasurable.convolution _ (f i).continuous.aestronglyMeasurable
  calc eLpNorm (multiConvFun K Hf) q volume
      ≤ atTop.liminf (fun n ↦ eLpNorm (multiConvFun K (g n)) q volume) :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n ↦ aestronglyMeasurable_multiConvFun K (g n)) _
          hconv_asm (Filter.Eventually.of_forall hpt_tendsto)
    _ ≤ atTop.liminf (fun n ↦ (M : ℝ≥0∞) * (eLpNorm Hf q (prodCountVol d k) +
          eLpNorm (⇑(g n) - Hf) q (prodCountVol d k))) := by
        refine liminf_le_liminf (Filter.Eventually.of_forall fun n ↦ ?_)
        rw [← eLpNorm_multiConvLinear_eq]
        exact (hM (g n)).trans (mul_le_mul_right (hgn_le n) _)
    _ = (M : ℝ≥0∞) * eLpNorm Hf q (prodCountVol d k) := by
        simpa only [add_zero] using hrhs_lim.liminf_eq

/-- **`L²` overlap endpoint** on simple functions: if `‖𝓕 (K i)‖_∞ ≤ M_K` and the supports
`tsupport (𝓕 (K i))` have pointwise overlap at most `B`, then
`‖multiConvLinear K H‖₂ ≤ (√B * M_K) * ‖H‖_{L²(prodCountVol)}`. -/
lemma eLpNorm_multiConvLinear_two_le (K : Fin k → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    {M_K : ℝ} (hMK : 0 ≤ M_K) (hK_bound : ∀ i ξ, ‖𝓕 (K i : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ ≤ M_K)
    (B : ℕ)
    (hov : ∀ ξ : EuclideanSpace ℝ (Fin d), ∃ t : Finset (Fin k), t.card ≤ B ∧
      ∀ i : Fin k, ξ ∈ tsupport (𝓕 (K i : EuclideanSpace ℝ (Fin d) → ℂ)) → i ∈ t)
    (H : SimpleFunc (Fin k × EuclideanSpace ℝ (Fin d)) ℂ) :
    eLpNorm (multiConvLinear K H) 2 volume ≤
      ENNReal.ofReal (Real.sqrt (B : ℝ) * M_K) * eLpNorm H 2 (prodCountVol d k) := by
  rw [eLpNorm_multiConvLinear_eq]
  by_cases hzero : B = 0 ∨ M_K = 0
  · have hK0 : ∀ i : Fin k, K i = 0 := fun i ↦ by
      have hFK0 : 𝓕 (K i) = 0 := by
        ext ξ
        rw [SchwartzMap.fourier_coe]
        rcases hzero with rfl | rfl
        · obtain ⟨t, ht_card, ht_mem⟩ := hov ξ
          have ht0 : t = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp ht_card)
          exact image_eq_zero_of_notMem_tsupport (fun hm ↦ by
            have := ht_mem i hm; simp [ht0] at this)
        · exact norm_le_zero_iff.mp (hK_bound i ξ)
      have hinv := congrArg 𝓕⁻ hFK0
      simpa [FourierTransform.fourierInv_fourier_eq] using hinv
    have hmc0 : multiConvFun K H = 0 := by
      ext x; simp [multiConvFun, hK0, convolution_def]
    rw [hmc0, eLpNorm_zero]
    exact bot_le
  push Not at hzero
  obtain ⟨hB0, hMK0⟩ := hzero
  have hC_pos : 0 < Real.sqrt (B : ℝ) * M_K :=
    mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB0)))
      (lt_of_le_of_ne hMK (Ne.symm hMK0))
  by_cases hH2 : MemLp H 2 (prodCountVol d k)
  · -- Each slice `H_i` is a simple function in `L²(volume)`, hence integrable and in `L²(volume)`.
    let Hi : Fin k → SimpleFunc (EuclideanSpace ℝ (Fin d)) ℂ :=
      fun i ↦ H.comp (fun y ↦ (i, y)) (measurable_const.prodMk measurable_id)
    have hHi_L2 : ∀ i : Fin k, MemLp (Hi i) 2 volume := fun i ↦
      memLp_slice_of_memLp_prodCountVol two_ne_zero ENNReal.ofNat_ne_top hH2 i
    have hHi_int : ∀ i : Fin k, Integrable (Hi i) volume := fun i ↦
      (SimpleFunc.memLp_iff_integrable ENNReal.ofNat_ne_top).mp (hHi_L2 i)
    let Ci : Fin k → EuclideanSpace ℝ (Fin d) → ℂ := fun i ↦
      (K i : EuclideanSpace ℝ (Fin d) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (Hi i)
    have hCi_int : ∀ i : Fin k, Integrable (Ci i) volume := fun i ↦ by
      rw [← memLp_one_iff_integrable]
      have hle := eLpNorm_convolution_le (μ := volume) (ContinuousLinearMap.mul ℂ ℂ)
        (K i).continuous.aestronglyMeasurable (Hi i).aestronglyMeasurable le_rfl
      have hfin : ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * eLpNorm (K i : _ → ℂ) 1 volume *
          eLpNorm (Hi i) 1 volume < (∞ : ℝ≥0∞) :=
        ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
          ((K i).memLp 1 one_ne_zero volume).eLpNorm_lt_top)
          ((memLp_one_iff_integrable.mpr (hHi_int i)).eLpNorm_lt_top)
      exact (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).mpr (hle.trans_lt hfin)
    have hCi_L2 : ∀ i : Fin k, MemLp (Ci i) 2 volume := fun i ↦ by
      have hle := eLpNorm_convolution_le (μ := volume) (ContinuousLinearMap.mul ℂ ℂ)
        (K i).continuous.aestronglyMeasurable (Hi i).aestronglyMeasurable one_le_two
      have hfin : ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * eLpNorm (K i : _ → ℂ) 1 volume *
          eLpNorm (Hi i) 2 volume < (∞ : ℝ≥0∞) :=
        ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
          ((K i).memLp 1 one_ne_zero volume).eLpNorm_lt_top) (hHi_L2 i).eLpNorm_lt_top
      exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (hle.trans_lt hfin)
    have hsum_eq : multiConvFun K H = fun x ↦ ∑ i : Fin k, Ci i x := rfl
    have hsum_int : Integrable (multiConvFun K H) volume := by
      rw [hsum_eq]; exact integrable_finsetSum Finset.univ fun i _ ↦ hCi_int i
    have hsum_L2 : MemLp (multiConvFun K H) 2 volume := by
      rw [hsum_eq]; exact memLp_finsetSum Finset.univ fun i _ ↦ hCi_L2 i
    have hF_sum : ∀ ξ : EuclideanSpace ℝ (Fin d),
        𝓕 (multiConvFun K H) ξ =
          ∑ i : Fin k, 𝓕 (K i : EuclideanSpace ℝ (Fin d) → ℂ) ξ * 𝓕 (Hi i : _ → ℂ) ξ := fun ξ ↦ by
      rw [hsum_eq]
      simp only [Real.fourier_eq, Finset.smul_sum]
      have hterm_int : ∀ i : Fin k,
          Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ 𝐞 (-⟪x, ξ⟫) • Ci i x) volume := fun i ↦ by
        refine (hCi_int i).norm.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
        · exact ((Real.continuous_fourierChar.comp (continuous_inner.comp
            (continuous_id.prodMk continuous_const)).neg).aestronglyMeasurable.smul
            (hCi_int i).aestronglyMeasurable)
        · simp [Circle.norm_smul]
      rw [integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change 𝓕 (Ci i) ξ = _
      exact Real.fourier_mul_convolution_eq (K i).integrable (hHi_int i) ξ
    -- Pointwise Cauchy–Schwarz in frequency space using overlap `≤ B`.
    have hpt : ∀ ξ : EuclideanSpace ℝ (Fin d),
        ‖𝓕 (multiConvFun K H) ξ‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal ((B : ℝ) * M_K ^ 2) * ∑ i : Fin k, ‖𝓕 (Hi i : _ → ℂ) ξ‖ₑ ^ (2 : ℝ) := by
      intro ξ
      rw [hF_sum ξ]
      obtain ⟨t, ht_card, ht_mem⟩ := hov ξ
      have hsub_sum : ∑ i : Fin k, 𝓕 (K i : _ → ℂ) ξ * 𝓕 (Hi i : _ → ℂ) ξ =
          ∑ i ∈ t, 𝓕 (K i : _ → ℂ) ξ * 𝓕 (Hi i : _ → ℂ) ξ := by
        refine (Finset.sum_subset (Finset.subset_univ t) fun i _ hnot ↦ ?_).symm
        have hnot' : ξ ∉ tsupport (𝓕 (K i : _ → ℂ)) := fun hm ↦ hnot (ht_mem i hm)
        rw [image_eq_zero_of_notMem_tsupport hnot', zero_mul]
      rw [hsub_sum]
      have hreal : ‖∑ i ∈ t, 𝓕 (K i : _ → ℂ) ξ * 𝓕 (Hi i : _ → ℂ) ξ‖ ^ 2 ≤
          (B : ℝ) * M_K ^ 2 * ∑ i : Fin k, ‖𝓕 (Hi i : _ → ℂ) ξ‖ ^ 2 := by
        calc ‖∑ i ∈ t, 𝓕 (K i : _ → ℂ) ξ * 𝓕 (Hi i : _ → ℂ) ξ‖ ^ 2
            ≤ (∑ i ∈ t, ‖𝓕 (K i : _ → ℂ) ξ * 𝓕 (Hi i : _ → ℂ) ξ‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
          _ ≤ (t.card : ℝ) * ∑ i ∈ t, ‖𝓕 (K i : _ → ℂ) ξ * 𝓕 (Hi i : _ → ℂ) ξ‖ ^ 2 := by
              simpa using Finset.sum_mul_sq_le_sq_mul_sq t (fun _ ↦ (1 : ℝ))
                (fun i ↦ ‖𝓕 (K i : _ → ℂ) ξ * 𝓕 (Hi i : _ → ℂ) ξ‖)
          _ ≤ (B : ℝ) * ∑ i ∈ t, (M_K ^ 2 * ‖𝓕 (Hi i : _ → ℂ) ξ‖ ^ 2) := by
              refine mul_le_mul (Nat.cast_le.mpr ht_card)
                (Finset.sum_le_sum fun i _ ↦ ?_)
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg B)
              rw [norm_mul, mul_pow]
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (norm_nonneg _) (hK_bound i ξ) 2) (sq_nonneg _)
          _ = (B : ℝ) * M_K ^ 2 * ∑ i ∈ t, ‖𝓕 (Hi i : _ → ℂ) ξ‖ ^ 2 := by
              rw [← Finset.mul_sum]; ring
          _ ≤ (B : ℝ) * M_K ^ 2 * ∑ i : Fin k, ‖𝓕 (Hi i : _ → ℂ) ξ‖ ^ 2 :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ t)
                  fun _ _ _ ↦ sq_nonneg _) (by positivity)
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
      calc ENNReal.ofReal (‖∑ i ∈ t, 𝓕 (K i : _ → ℂ) ξ * 𝓕 (Hi i : _ → ℂ) ξ‖ ^ 2)
          ≤ ENNReal.ofReal ((B : ℝ) * M_K ^ 2 * ∑ i : Fin k, ‖𝓕 (Hi i : _ → ℂ) ξ‖ ^ 2) :=
            ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal ((B : ℝ) * M_K ^ 2) * ∑ i : Fin k, ‖𝓕 (Hi i : _ → ℂ) ξ‖ₑ ^ (2 : ℝ) := by
            rw [ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
              Real.rpow_two]
    -- Integrate and apply Plancherel on both sides.
    have hF_asm : AEStronglyMeasurable (𝓕 (multiConvFun K H)) volume :=
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hsum_int).aestronglyMeasurable
    have hFHi_asm : ∀ i : Fin k, AEStronglyMeasurable (𝓕 (Hi i : _ → ℂ)) volume := fun i ↦
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ (hHi_int i)).aestronglyMeasurable
    have hpl_lhs := hsum_int.eLpNorm_fourier_two_eq hsum_L2
    rw [← hpl_lhs, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hF_asm,
      ENNReal.toReal_ofNat]
    have hlint : ∫⁻ ξ, ‖𝓕 (multiConvFun K H) ξ‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal ((B : ℝ) * M_K ^ 2) *
          ∑ i : Fin k, ∫⁻ x, ‖H (i, x)‖ₑ ^ (2 : ℝ) := by
      calc ∫⁻ ξ, ‖𝓕 (multiConvFun K H) ξ‖ₑ ^ (2 : ℝ)
          ≤ ∫⁻ ξ, ENNReal.ofReal ((B : ℝ) * M_K ^ 2) *
              ∑ i : Fin k, ‖𝓕 (Hi i : _ → ℂ) ξ‖ₑ ^ (2 : ℝ) := lintegral_mono hpt
        _ = ENNReal.ofReal ((B : ℝ) * M_K ^ 2) *
              ∑ i : Fin k, ∫⁻ ξ, ‖𝓕 (Hi i : _ → ℂ) ξ‖ₑ ^ (2 : ℝ) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_finsetSum' _ fun i _ ↦ (hFHi_asm i).eNorm.pow_const (2 : ℝ)]
        _ = ENNReal.ofReal ((B : ℝ) * M_K ^ 2) *
              ∑ i : Fin k, ∫⁻ x, ‖H (i, x)‖ₑ ^ (2 : ℝ) := by
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hpli := (hHi_int i).eLpNorm_fourier_two_eq (hHi_L2 i)
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
                  (hFHi_asm i),
              eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
                (Hi i).aestronglyMeasurable, ENNReal.toReal_ofNat] at hpli
            have hsq := congrArg (fun u : ℝ≥0∞ ↦ u ^ (2 : ℝ)) hpli
            simp only [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
              ENNReal.rpow_one] at hsq
            exact hsq
    have hroot := ENNReal.rpow_le_rpow hlint (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)] at hroot
    refine hroot.trans_eq ?_
    have hprod_eq : eLpNorm H 2 (prodCountVol d k) =
        (∑ i : Fin k, ∫⁻ x, ‖H (i, x)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      have heq := eLpNorm_prodCountVol_finite (r := 2) zero_lt_two H.aestronglyMeasurable
      simpa using heq
    rw [hprod_eq]
    congr 2
    rw [Real.mul_rpow (Nat.cast_nonneg B) (sq_nonneg M_K), Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul hMK]
    norm_num
  · rw [SimpleFunc.eLpNorm_eq_top_of_not_memLp two_ne_zero ENNReal.ofNat_ne_top hH2,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
    exact le_top

/-- **`L^∞` endpoint** on simple functions: if `∫ ‖K i‖ ≤ L₁` for all `i`, then
`‖multiConvLinear K H‖_∞ ≤ (k * L₁) * ‖H‖_{L^∞(prodCountVol)}`. -/
lemma eLpNorm_multiConvLinear_top_le (K : Fin k → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    {L₁ : ℝ} (_hL₁ : 0 ≤ L₁) (hK_L1 : ∀ i, ∫ u : EuclideanSpace ℝ (Fin d), ‖K i u‖ ≤ L₁)
    (H : SimpleFunc (Fin k × EuclideanSpace ℝ (Fin d)) ℂ) :
    eLpNorm (multiConvLinear K H) ∞ volume ≤
      ENNReal.ofReal ((k : ℝ) * L₁) * eLpNorm H ∞ (prodCountVol d k) := by
  rw [eLpNorm_multiConvLinear_eq]
  have hterm : ∀ i : Fin k,
      eLpNorm ((K i : EuclideanSpace ℝ (Fin d) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
        (fun y ↦ H (i, y))) ∞ volume ≤
      ENNReal.ofReal L₁ * eLpNorm H ∞ (prodCountVol d k) := fun i ↦ by
    have hslice : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ H (i, y)) volume :=
      (H.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hyoung := eLpNorm_convolution_le (ContinuousLinearMap.mul ℂ ℂ)
      (K i).continuous.aestronglyMeasurable hslice le_top
    have hK1 : eLpNorm (K i : _ → ℂ) 1 volume ≤ ENNReal.ofReal L₁ := by
      rw [eLpNorm_one_eq_lintegral_eNorm (K i).continuous.aestronglyMeasurable]
      have hKi : Integrable (fun u ↦ ‖K i u‖) volume := (K i).integrable.norm
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (K i).integrable]
      exact ENNReal.ofReal_le_ofReal (hK_L1 i)
    calc eLpNorm ((K i : _ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (fun y ↦ H (i, y)))
            ∞ volume
        ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * eLpNorm (K i : _ → ℂ) 1 volume *
            eLpNorm (fun y ↦ H (i, y)) ∞ volume := hyoung
      _ ≤ 1 * ENNReal.ofReal L₁ * eLpNorm H ∞ (prodCountVol d k) :=
          mul_le_mul' (mul_le_mul' enorm_clm_mul_le_one hK1) (eLpNorm_slice_le_prodCountVol_top H i)
      _ = ENNReal.ofReal L₁ * eLpNorm H ∞ (prodCountVol d k) := by rw [one_mul]
  have hsum_le : eLpNorm (multiConvFun K H) ∞ volume ≤
      ∑ i : Fin k, eLpNorm ((K i : _ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
        (fun y ↦ H (i, y))) ∞ volume := by
    change eLpNorm (fun x ↦ ∑ i : Fin k, ((K i : _ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
      (fun y ↦ H (i, y))) x) ∞ volume ≤ _
    have hpi : (fun x ↦ ∑ i : Fin k, ((K i : _ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
        (fun y ↦ H (i, y))) x) = ∑ i : Fin k, ((K i : _ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
          (fun y ↦ H (i, y))) := by ext x; simp
    rw [hpi]
    exact eLpNorm_sum_le le_top
  calc eLpNorm (multiConvFun K H) (∞ : ℝ≥0∞) volume
      ≤ ∑ _i : Fin k, ENNReal.ofReal L₁ * eLpNorm H (∞ : ℝ≥0∞) (prodCountVol d k) :=
        hsum_le.trans (Finset.sum_le_sum fun i _ ↦ hterm i)
    _ = ENNReal.ofReal ((k : ℝ) * L₁) * eLpNorm H (∞ : ℝ≥0∞) (prodCountVol d k) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]

/-- **`L^{p₁}` decoupling endpoint** on simple functions: lifts a Schwartz `ℓ^{p₁}(L^{p₁})`
decoupling bound for functions Fourier-supported inside `tsupport (𝓕 (K i))` to
`multiConvLinear K` on all simple functions, losing only the `L¹` norm bound `L₁` of `K i`. -/
lemma eLpNorm_multiConvLinear_of_schwartz_decoupling
    (K : Fin k → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    {p₁ L₁ D₁ : ℝ} (hp₁ : 2 ≤ p₁) (hL₁ : 0 < L₁) (hD₁ : 0 < D₁)
    (hK_L1 : ∀ i, ∫ u : EuclideanSpace ℝ (Fin d), ‖K i u‖ ≤ L₁)
    (hdec : ∀ g : Fin k → 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      (∀ i, tsupport (𝓕 (g i : EuclideanSpace ℝ (Fin d) → ℂ)) ⊆
        tsupport (𝓕 (K i : EuclideanSpace ℝ (Fin d) → ℂ))) →
      eLpNorm (fun x ↦ ∑ i : Fin k, (g i : EuclideanSpace ℝ (Fin d) → ℂ) x)
          (ENNReal.ofReal p₁) volume ≤
        ENNReal.ofReal D₁ * (∑ i : Fin k, ∫⁻ x, ‖(g i : _ → ℂ) x‖ₑ ^ p₁) ^ (1 / p₁))
    (H : SimpleFunc (Fin k × EuclideanSpace ℝ (Fin d)) ℂ) :
    eLpNorm (multiConvLinear K H) (ENNReal.ofReal p₁) volume ≤
      ENNReal.ofReal (D₁ * L₁) * eLpNorm H (ENNReal.ofReal p₁) (prodCountVol d k) := by
  rw [eLpNorm_multiConvLinear_eq]
  have hp₁_pos : 0 < p₁ := by linarith
  let q : ℝ≥0∞ := ENNReal.ofReal p₁
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp₁_pos).ne'
  have hqtop : q ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hq1 : 1 ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ p₁)
  by_cases hHq : MemLp H q (prodCountVol d k)
  · have hK1 : ∀ i, eLpNorm (K i : _ → ℂ) 1 volume ≤ ENNReal.ofReal L₁ := fun i ↦ by
      rw [eLpNorm_one_eq_lintegral_eNorm (K i).continuous.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm (K i).integrable]
      exact ENNReal.ofReal_le_ofReal (hK_L1 i)
    -- For every `η > 0`, approximate each slice `H (i, ·)` by Schwartz `g i` in `L^{p₁}`.
    have happrox : ∀ η : ℝ, 0 < η →
        eLpNorm (multiConvFun K H) q volume ≤
          ENNReal.ofReal (D₁ * L₁) *
            (∑ i : Fin k, (eLpNorm (fun y ↦ H (i, y)) q volume + ENNReal.ofReal η) ^ p₁) ^
              (1 / p₁) +
          ENNReal.ofReal ((k : ℝ) * L₁ * η) := by
      intro η hη
      have hslice_mem : ∀ i : Fin k, MemLp (fun y ↦ H (i, y)) q volume := fun i ↦
        memLp_slice_of_memLp_prodCountVol hq0 hqtop hHq i
      have hex : ∀ i : Fin k, ∃ g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
          eLpNorm ((fun y ↦ H (i, y)) - (g : _ → ℂ)) q volume ≤ ENNReal.ofReal η := fun i ↦ by
        obtain ⟨φ, hφ_supp, hφ_sm, hφ_le⟩ :=
          MemLp.exist_eLpNorm_sub_le hqtop hq1 (hslice_mem i) hη
        refine ⟨hφ_supp.toSchwartzMap hφ_sm, ?_⟩
        have hcoe : (hφ_supp.toSchwartzMap hφ_sm : EuclideanSpace ℝ (Fin d) → ℂ) = φ := by
          ext x; rfl
        rwa [hcoe]
      choose g hg using hex
      let ψ : Fin k → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := fun i ↦
        SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (K i) (g i)
      have hψ_supp : ∀ i, tsupport (𝓕 (ψ i : _ → ℂ)) ⊆ tsupport (𝓕 (K i : _ → ℂ)) := fun i ↦
        tsupport_fourier_schwartzMap_convolution_subset (K i) (g i)
      have hψ_eq : ∀ i x, ψ i x = ((K i : _ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
          (g i : _ → ℂ)) x := fun i x ↦
        SchwartzMap.convolution_apply (ContinuousLinearMap.mul ℂ ℂ) (K i) (g i) x
      -- Split `multiConvFun K H = ∑ ψ_i + ∑ (K_i ⋆ (H_i - g_i))`.
      have hsplit : multiConvFun K H =
          (fun x ↦ ∑ i : Fin k, ψ i x) +
          (fun x ↦ ∑ i : Fin k, ((K i : _ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
            ((fun y ↦ H (i, y)) - (g i : _ → ℂ))) x) := by
        ext x
        simp only [multiConvFun, Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hψ_eq i x]
        simp only [convolution_def, ContinuousLinearMap.mul_apply', Pi.sub_apply, mul_sub]
        have h1 : Integrable (fun t ↦ K i t * H (i, x - t)) volume :=
          integrable_kernel_mul_simpleFunc (K i) H i x
        have h2 : Integrable (fun t ↦ K i t * g i (x - t)) volume := by
          let Mg : ℝ := SchwartzMap.seminorm ℂ 0 0 (g i)
          refine ((K i).integrable.norm.mul_const Mg).mono'
            ((K i).continuous.mul ((g i).continuous.comp
              (continuous_const.sub continuous_id))).aestronglyMeasurable
            (Filter.Eventually.of_forall fun t ↦ ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ (g i) (x - t))
            (norm_nonneg _)
        rw [integral_sub h1 h2]
        ring
      have htri := eLpNorm_add_le (f := fun x ↦ ∑ i : Fin k, (ψ i : _ → ℂ) x)
        (g := fun x ↦ ∑ i : Fin k, ((K i : _ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
          ((fun y ↦ H (i, y)) - (g i : _ → ℂ))) x) (μ := volume) hq1
      rw [← hsplit] at htri
      -- Bound the main term via `hdec` + Young.
      have hmain : eLpNorm (fun x ↦ ∑ i : Fin k, (ψ i : _ → ℂ) x) q volume ≤
          ENNReal.ofReal (D₁ * L₁) *
            (∑ i : Fin k, (eLpNorm (fun y ↦ H (i, y)) q volume + ENNReal.ofReal η) ^ p₁) ^
              (1 / p₁) := by
        have hgi_le : ∀ i : Fin k,
            eLpNorm (g i : _ → ℂ) q volume ≤
              eLpNorm (fun y ↦ H (i, y)) q volume + ENNReal.ofReal η := fun i ↦ by
          have heq : (g i : _ → ℂ) = (fun y ↦ H (i, y)) +
              (-((fun y ↦ H (i, y)) - (g i : _ → ℂ))) := by ext y; simp
          calc eLpNorm (g i : _ → ℂ) q volume
              = eLpNorm ((fun y ↦ H (i, y)) +
                  (-((fun y ↦ H (i, y)) - (g i : _ → ℂ)))) q volume :=
                congrArg (fun u ↦ eLpNorm u q volume) heq
            _ ≤ eLpNorm (fun y ↦ H (i, y)) q volume +
                  eLpNorm (-((fun y ↦ H (i, y)) - (g i : _ → ℂ))) q volume :=
                eLpNorm_add_le hq1
            _ ≤ eLpNorm (fun y ↦ H (i, y)) q volume + ENNReal.ofReal η := by
                rw [eLpNorm_neg]; exact add_le_add_right (hg i) _
        have hψi_le : ∀ i : Fin k,
            ∫⁻ x, ‖(ψ i : _ → ℂ) x‖ₑ ^ p₁ ≤
              ENNReal.ofReal L₁ ^ p₁ *
                (eLpNorm (fun y ↦ H (i, y)) q volume + ENNReal.ofReal η) ^ p₁ := fun i ↦ by
          have hy := eLpNorm_convolution_le (μ := volume) (ContinuousLinearMap.mul ℂ ℂ)
            (K i).continuous.aestronglyMeasurable (g i).continuous.aestronglyMeasurable hq1
          have heq_f : (ψ i : _ → ℂ) = (K i : _ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
              (g i : _ → ℂ) := by ext x; exact hψ_eq i x
          have h1 : eLpNorm (ψ i : _ → ℂ) q volume ≤
              ENNReal.ofReal L₁ * (eLpNorm (fun y ↦ H (i, y)) q volume + ENNReal.ofReal η) := by
            rw [heq_f]
            calc eLpNorm ((K i : _ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (g i : _ → ℂ))
                    q volume
                ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * eLpNorm (K i : _ → ℂ) 1 volume *
                    eLpNorm (g i : _ → ℂ) q volume := hy
              _ ≤ 1 * ENNReal.ofReal L₁ *
                    (eLpNorm (fun y ↦ H (i, y)) q volume + ENNReal.ofReal η) :=
                  mul_le_mul' (mul_le_mul' enorm_clm_mul_le_one (hK1 i)) (hgi_le i)
              _ = ENNReal.ofReal L₁ *
                    (eLpNorm (fun y ↦ H (i, y)) q volume + ENNReal.ofReal η) := by rw [one_mul]
          have hpow := ENNReal.rpow_le_rpow h1 hp₁_pos.le
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop
                (ψ i).continuous.aestronglyMeasurable,
            ENNReal.toReal_ofReal hp₁_pos.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp₁_pos.ne', ENNReal.rpow_one,
            ENNReal.mul_rpow_of_nonneg _ _ hp₁_pos.le] at hpow
          exact hpow
        calc eLpNorm (fun x ↦ ∑ i : Fin k, (ψ i : _ → ℂ) x) q volume
            ≤ ENNReal.ofReal D₁ * (∑ i : Fin k, ∫⁻ x, ‖(ψ i : _ → ℂ) x‖ₑ ^ p₁) ^ (1 / p₁) :=
              hdec ψ hψ_supp
          _ ≤ ENNReal.ofReal D₁ * (∑ i : Fin k, ENNReal.ofReal L₁ ^ p₁ *
                (eLpNorm (fun y ↦ H (i, y)) q volume + ENNReal.ofReal η) ^ p₁) ^ (1 / p₁) :=
              mul_le_mul_right (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ ↦ hψi_le i)
                (by positivity)) _
          _ = ENNReal.ofReal (D₁ * L₁) *
                (∑ i : Fin k, (eLpNorm (fun y ↦ H (i, y)) q volume + ENNReal.ofReal η) ^ p₁) ^
                  (1 / p₁) := by
              rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                ← ENNReal.rpow_mul, mul_one_div_cancel hp₁_pos.ne', ENNReal.rpow_one,
                ← mul_assoc, ← ENNReal.ofReal_mul hD₁.le]
      -- Bound the error term via Young.
      have herr : eLpNorm (fun x ↦ ∑ i : Fin k, ((K i : _ → ℂ)
            ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
              ((fun y ↦ H (i, y)) - (g i : _ → ℂ))) x) q volume ≤
          ENNReal.ofReal ((k : ℝ) * L₁ * η) := by
        have hpi : (fun x ↦ ∑ i : Fin k, ((K i : _ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
              ((fun y ↦ H (i, y)) - (g i : _ → ℂ))) x) =
            ∑ i : Fin k, ((K i : _ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
              ((fun y ↦ H (i, y)) - (g i : _ → ℂ))) := by ext x; simp
        rw [hpi]
        calc eLpNorm (∑ i : Fin k, ((K i : _ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
                ((fun y ↦ H (i, y)) - (g i : _ → ℂ)))) q volume
            ≤ ∑ i : Fin k, eLpNorm ((K i : _ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
                ((fun y ↦ H (i, y)) - (g i : _ → ℂ))) q volume :=
              eLpNorm_sum_le hq1
          _ ≤ ∑ _i : Fin k, (ENNReal.ofReal L₁ * ENNReal.ofReal η) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hy := eLpNorm_convolution_le (ContinuousLinearMap.mul ℂ ℂ)
                (K i).continuous.aestronglyMeasurable
                ((hslice_mem i).aestronglyMeasurable.sub (g i).continuous.aestronglyMeasurable) hq1
              calc _ ≤ 1 * ENNReal.ofReal L₁ * ENNReal.ofReal η :=
                    hy.trans (mul_le_mul' (mul_le_mul' enorm_clm_mul_le_one (hK1 i)) (hg i))
                _ = ENNReal.ofReal L₁ * ENNReal.ofReal η := by rw [one_mul]
          _ = ENNReal.ofReal ((k : ℝ) * L₁ * η) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← ENNReal.ofReal_mul hL₁.le, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (Nat.cast_nonneg k), mul_assoc]
      exact htri.trans (add_le_add hmain herr)
    -- Pass to the limit `η = 1 / (n + 1) → 0`.
    have hη_lim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hterm_lim : ∀ i : Fin k,
        Tendsto (fun n : ℕ ↦ (eLpNorm (fun y ↦ H (i, y)) q volume +
            ENNReal.ofReal ((1 : ℝ) / ((n : ℝ) + 1))) ^ p₁) atTop
          (𝓝 (eLpNorm (fun y ↦ H (i, y)) q volume ^ p₁)) := fun i ↦ by
      have h1 : Tendsto (fun n : ℕ ↦ eLpNorm (fun y ↦ H (i, y)) q volume +
          ENNReal.ofReal ((1 : ℝ) / ((n : ℝ) + 1))) atTop
          (𝓝 (eLpNorm (fun y ↦ H (i, y)) q volume + 0)) :=
        tendsto_const_nhds.add hη_lim
      rw [add_zero] at h1
      exact (ENNReal.continuous_rpow_const (y := p₁)).continuousAt.tendsto.comp h1
    have hsum_lim : Tendsto (fun n : ℕ ↦
        (∑ i : Fin k, (eLpNorm (fun y ↦ H (i, y)) q volume +
          ENNReal.ofReal ((1 : ℝ) / ((n : ℝ) + 1))) ^ p₁) ^ (1 / p₁)) atTop
        (𝓝 ((∑ i : Fin k, eLpNorm (fun y ↦ H (i, y)) q volume ^ p₁) ^ (1 / p₁))) := by
      exact (ENNReal.continuous_rpow_const (y := 1 / p₁)).continuousAt.tendsto.comp
        (tendsto_finsetSum Finset.univ fun i _ ↦ hterm_lim i)
    have herr_lim : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal ((k : ℝ) * L₁ * ((1 : ℝ) / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      simpa [mul_zero] using
        (tendsto_const_nhds (x := (k : ℝ) * L₁)).mul tendsto_one_div_add_atTop_nhds_zero_nat
    have hrhs_lim : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (D₁ * L₁) *
          (∑ i : Fin k, (eLpNorm (fun y ↦ H (i, y)) q volume +
            ENNReal.ofReal ((1 : ℝ) / ((n : ℝ) + 1))) ^ p₁) ^ (1 / p₁) +
          ENNReal.ofReal ((k : ℝ) * L₁ * ((1 : ℝ) / ((n : ℝ) + 1)))) atTop
        (𝓝 (ENNReal.ofReal (D₁ * L₁) *
          (∑ i : Fin k, eLpNorm (fun y ↦ H (i, y)) q volume ^ p₁) ^ (1 / p₁) + 0)) :=
      (ENNReal.Tendsto.const_mul hsum_lim (Or.inr ENNReal.ofReal_ne_top)).add herr_lim
    rw [add_zero] at hrhs_lim
    have hlim_le := ge_of_tendsto' hrhs_lim fun n ↦
      happrox ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity)
    refine hlim_le.trans_eq ?_
    congr 1
    rw [eLpNorm_prodCountVol_finite hp₁_pos H.aestronglyMeasurable]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hslice_m : AEStronglyMeasurable (fun y ↦ H (i, y)) volume :=
      (H.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hslice_m,
      ENNReal.toReal_ofReal hp₁_pos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp₁_pos.ne', ENNReal.rpow_one]
  · rw [SimpleFunc.eLpNorm_eq_top_of_not_memLp hq0 hqtop hHq,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos hD₁ hL₁)).ne']
    exact le_top

/-- **Unified multi-piece Riesz–Thorin theorem** on `(Fin k × ℝ^d, prodCountVol) → (ℝ^d, volume)`
for Schwartz tuples `f : Fin k → 𝓢(ℝ^d, ℂ)`, interpolating between `(2, 2)` and `(p₁, p₁)`
(`2 < p₁ ≤ ∞`) at any intermediate exponent `2 < p < p₁`. -/
lemma eLpNorm_multiConvFun_riesz_thorin (K : Fin k → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    {p : ℝ} {p₁ : ℝ≥0∞} (hp2 : 2 < p) (hp_lt : ENNReal.ofReal p < p₁)
    {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ H : SimpleFunc (Fin k × EuclideanSpace ℝ (Fin d)) ℂ,
      eLpNorm (multiConvLinear K H) 2 volume ≤ (M₀ : ℝ≥0∞) * eLpNorm H 2 (prodCountVol d k))
    (h₁ : ∀ H : SimpleFunc (Fin k × EuclideanSpace ℝ (Fin d)) ℂ,
      eLpNorm (multiConvLinear K H) p₁ volume ≤ (M₁ : ℝ≥0∞) * eLpNorm H p₁ (prodCountVol d k))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp_inv : (ENNReal.ofReal p)⁻¹ = ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ +
      ENNReal.ofReal θ * p₁⁻¹)
    (f : Fin k → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    eLpNorm (multiConvFun K (fun z ↦ f z.1 z.2)) (ENNReal.ofReal p) volume ≤
      ↑(M₀ ^ (1 - θ) * M₁ ^ θ) *
        eLpNorm (fun z ↦ f z.1 z.2) (ENNReal.ofReal p) (prodCountVol d k) := by
  have hp1 : 1 ≤ p := by linarith
  have hp₁_ge1 : 1 ≤ p₁ :=
    le_trans (by simpa using ENNReal.ofReal_le_ofReal hp1) hp_lt.le
  refine eLpNorm_multiConvFun_le_of_simpleFunc hp1 K (fun H ↦ ?_) f
  exact TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top one_le_two hp₁_ge1 hθ
    hp_inv hp_inv ENNReal.ofReal_ne_top h₀ h₁ H

end MultiPieceRieszThorin

section FlatAndInterpolatedDecoupling

variable {d : ℕ}

/-- Helper: reindexing an `ι`-indexed Schwartz tuple on `s : Finset ι` to `Fin s.card` preserves
both sides of an `ℓ^p(L^p)` decoupling bound. -/
private lemma sum_finset_eq_sum_fin {ι : Type*} (s : Finset ι)
    (g : ι → EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ c ∈ s, g c x = ∑ i : Fin s.card, g (s.equivFin.symm i).val x := by
  rw [← Finset.sum_attach s (fun c ↦ g c x)]
  exact (Equiv.sum_comp s.equivFin.symm (fun c : {c // c ∈ s} ↦ g c.val x)).symm

private lemma sum_finset_lintegral_eq_sum_fin {ι : Type*} (s : Finset ι)
    (h : ι → ℝ≥0∞) :
    ∑ c ∈ s, h c = ∑ i : Fin s.card, h (s.equivFin.symm i).val := by
  rw [← Finset.sum_attach s h]
  exact (Equiv.sum_comp s.equivFin.symm (fun c : {c // c ∈ s} ↦ h c.val)).symm

/-- **Flat `ℓ^p(L^p)` decoupling** in any dimension `d`: for any `2 ≤ p < ∞` and any finite
collection of affine ellipsoids `{ξ : ‖(A c)⁻¹(ξ - ξ₀ c)‖ ≤ 1}` whose `2`-dilations have pointwise
overlap at most `B`,
`(∫⁻ ‖∑ f_c‖^p)^(1/p) ≤ C(d) * B^(1/p) * (#s)^(1 - 2/p) * (∑ ∫⁻ ‖f_c‖^p)^(1/p)`.
The constant `C(d)` is completely independent of `p`, `B`, `s`, `A`, and `ξ₀`. -/
theorem flat_ellp_lp_decoupling (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} {p : ℝ}, 2 ≤ p →
      ∀ (B : ℕ) (s : Finset ι)
        (A : ι → EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
        (ξ₀ : ι → EuclideanSpace ℝ (Fin d))
        (f : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
        (∀ c ∈ s, ∀ ξ ∈ tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin d) → ℂ)),
          ‖(A c).symm (ξ - ξ₀ c)‖ ≤ 1) →
        (∀ ξ : EuclideanSpace ℝ (Fin d), ∃ t ⊆ s, t.card ≤ B ∧
          ∀ c ∈ s, ‖(A c).symm (ξ - ξ₀ c)‖ ≤ 2 → c ∈ t) →
        (∫⁻ x, ‖∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
          ENNReal.ofReal (C * (B : ℝ) ^ (1 / p) * (s.card : ℝ) ^ (1 - 2 / p)) *
            (∑ c ∈ s, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
  let L₁ : ℝ := (∫ u : EuclideanSpace ℝ (Fin d), ‖unitSmoothKernel d u‖) + 1
  have hL₁_pos : 0 < L₁ := by
    have hnn : 0 ≤ ∫ u : EuclideanSpace ℝ (Fin d), ‖unitSmoothKernel d u‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    linarith
  have hC_pos : 0 < max 1 L₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨max 1 L₁, hC_pos, fun {ι} {p} hp B s A ξ₀ f hsupp hov ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  -- Reindex `s` to `Fin k` where `k = s.card`.
  set k : ℕ := s.card
  let e : Fin k ≃ {c : ι // c ∈ s} := s.equivFin.symm
  let fi : Fin k → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := fun i ↦ f (e i).val
  let Ki : Fin k → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := fun i ↦
    affineReproKernel (A (e i).val) (ξ₀ (e i).val)
  have hrepro : multiConvFun Ki (fun z ↦ fi z.1 z.2) =
      fun x ↦ ∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin d) → ℂ) x := by
    ext x
    rw [sum_finset_eq_sum_fin s (fun c ↦ (f c : _ → ℂ)) x]
    dsimp only [multiConvFun]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← SchwartzMap.convolution_apply (ContinuousLinearMap.mul ℂ ℂ) (Ki i) (fi i) x,
      schwartzMap_convolution_eq_self (Ki i) (fi i) fun ξ hξ ↦
        fourier_affineReproKernel_eq_one _ _ _ (hsupp (e i).val (e i).property ξ hξ)]
  have hK_L1 : ∀ i : Fin k, ∫ u : EuclideanSpace ℝ (Fin d), ‖Ki i u‖ ≤ L₁ := fun i ↦ by
    rw [integral_norm_affineReproKernel]; dsimp [L₁]; linarith
  have hK_ov : ∀ ξ : EuclideanSpace ℝ (Fin d), ∃ t : Finset (Fin k), t.card ≤ B ∧
      ∀ i : Fin k, ξ ∈ tsupport (𝓕 (Ki i : EuclideanSpace ℝ (Fin d) → ℂ)) → i ∈ t := by
    intro ξ
    obtain ⟨t, ht_sub, ht_card, ht_mem⟩ := hov ξ
    refine ⟨t.attach.map ⟨fun x ↦ e.symm ⟨x.val, ht_sub x.property⟩, fun a b h ↦ by
      have := congrArg e h
      simp only [Equiv.apply_symm_apply, Subtype.mk.injEq] at this
      exact Subtype.ext this⟩, ?_, fun i hi ↦ ?_⟩
    · rw [Finset.card_map, Finset.card_attach]; exact ht_card
    · have hle2 : ‖(A (e i).val).symm (ξ - ξ₀ (e i).val)‖ ≤ 2 :=
        tsupport_fourier_affineReproKernel_subset _ _ hi
      have hmem : (e i).val ∈ t := ht_mem (e i).val (e i).property hle2
      rw [Finset.mem_map]
      refine ⟨⟨(e i).val, hmem⟩, Finset.mem_attach _ _, ?_⟩
      exact e.symm_apply_apply i
  have hsum_cont : Continuous (fun x ↦ ∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin d) → ℂ) x) :=
    continuous_finsetSum s fun c _ ↦ (f c).continuous
  have hHf_meas : Measurable (fun z : Fin k × EuclideanSpace ℝ (Fin d) ↦ fi z.1 z.2) :=
    measurable_uncurry_fin (fun i x ↦ (fi i : EuclideanSpace ℝ (Fin d) → ℂ) x)
      fun i ↦ (fi i).continuous.measurable
  -- Rewrite LHS and RHS in terms of `eLpNorm`.
  have hlhs_eq : (∫⁻ x, ‖∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p) ^ (1 / p) =
      eLpNorm (multiConvFun Ki (fun z ↦ fi z.1 z.2)) (ENNReal.ofReal p) volume := by
    rw [hrepro, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hsum_cont.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  have hrhs_eq : (∑ c ∈ s, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p) ^ (1 / p) =
      eLpNorm (fun z : Fin k × EuclideanSpace ℝ (Fin d) ↦ fi z.1 z.2)
        (ENNReal.ofReal p) (prodCountVol d k) := by
    rw [eLpNorm_prodCountVol_finite hp0 hHf_meas.aestronglyMeasurable,
      sum_finset_lintegral_eq_sum_fin s (fun c ↦ ∫⁻ x, ‖(f c : _ → ℂ) x‖ₑ ^ p)]
  rw [hlhs_eq, hrhs_eq]
  rcases hp.eq_or_lt with rfl | hp2
  · -- Endpoint `p = 2`: direct `L²` overlap bound lifted to Schwartz tuples.
    let M₀ : ℝ≥0 := ⟨Real.sqrt (B : ℝ) * 1, by positivity⟩
    have hM0_coe : (M₀ : ℝ≥0∞) = ENNReal.ofReal (Real.sqrt (B : ℝ) * 1) :=
      (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
    have hlift := eLpNorm_multiConvFun_le_of_simpleFunc (p := 2) one_le_two Ki (M := M₀)
      (fun H ↦ by
        rw [hM0_coe]
        simpa using eLpNorm_multiConvLinear_two_le Ki zero_le_one
          (fun i ξ ↦ norm_fourier_affineReproKernel_le_one _ _ ξ) B hK_ov H) fi
    refine hlift.trans (mul_le_mul_left ?_ _)
    have hC_ge1 : (1 : ℝ) ≤ max 1 L₁ := le_max_left _ _
    rw [hM0_coe]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : (1 : ℝ) - 2 / 2 = 0 := by norm_num
    rw [mul_one, Real.sqrt_eq_rpow, hexp, Real.rpow_zero, mul_one]
    exact le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg B) _) hC_ge1
  · -- Intermediate `2 < p < ∞`: Riesz–Thorin between `(2, 2)` and `(∞, ∞)`.
    let θ : ℝ := 1 - 2 / p
    have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · have hlt : 2 / p < 1 := (div_lt_one hp0).mpr hp2
        dsimp [θ]; linarith
      · have hpos : 0 < 2 / p := by positivity
        dsimp [θ]; linarith
    have hp_inv : (ENNReal.ofReal p)⁻¹ = ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ +
        ENNReal.ofReal θ * (∞ : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.inv_top, mul_zero, add_zero, show 1 - θ = 2 / p by dsimp [θ]; ring,
        ← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_ofNat (n := 2),
        ← ENNReal.ofReal_inv_of_pos zero_lt_two,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp
    let M₀ : ℝ≥0 := ⟨Real.sqrt (B : ℝ) * 1, by positivity⟩
    let M₁ : ℝ≥0 := ⟨(k : ℝ) * L₁, by positivity⟩
    have hM0_coe : (M₀ : ℝ≥0∞) = ENNReal.ofReal (Real.sqrt (B : ℝ) * 1) :=
      (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
    have hM1_coe : (M₁ : ℝ≥0∞) = ENNReal.ofReal ((k : ℝ) * L₁) :=
      (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
    have hrt := eLpNorm_multiConvFun_riesz_thorin Ki hp2 (ENNReal.ofReal_lt_top)
      (M₀ := M₀) (M₁ := M₁)
      (fun H ↦ by
        rw [hM0_coe]
        exact eLpNorm_multiConvLinear_two_le Ki zero_le_one
          (fun i ξ ↦ norm_fourier_affineReproKernel_le_one _ _ ξ) B hK_ov H)
      (fun H ↦ by
        rw [hM1_coe]
        exact eLpNorm_multiConvLinear_top_le Ki hL₁_pos.le hK_L1 H)
      hθ hp_inv fi
    refine hrt.trans (mul_le_mul_left ?_ _)
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hM0_val : (M₀ : ℝ) = Real.sqrt (B : ℝ) := by change Real.sqrt (B : ℝ) * 1 = _; ring
    have hM1_val : (M₁ : ℝ) = (k : ℝ) * L₁ := rfl
    rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_rpow, hM0_val, hM1_val]
    have h1θ : 1 - θ = 2 / p := by dsimp [θ]; ring
    rw [h1θ, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg B),
      show (1 / 2 : ℝ) * (2 / p) = 1 / p by field_simp,
      Real.mul_rpow (Nat.cast_nonneg k) hL₁_pos.le]
    have hL₁_le : L₁ ^ θ ≤ max 1 L₁ := by
      have h1 : L₁ ≤ max 1 L₁ := le_max_right _ _
      calc L₁ ^ θ ≤ (max 1 L₁) ^ θ := Real.rpow_le_rpow hL₁_pos.le h1 hθ.1.le
        _ ≤ (max 1 L₁) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hθ.2.le
        _ = max 1 L₁ := Real.rpow_one _
    have hprod_nn : 0 ≤ (B : ℝ) ^ (1 / p) * (k : ℝ) ^ θ := by positivity
    calc (B : ℝ) ^ (1 / p) * ((k : ℝ) ^ θ * L₁ ^ θ)
        = L₁ ^ θ * ((B : ℝ) ^ (1 / p) * (k : ℝ) ^ θ) := by ring
      _ ≤ max 1 L₁ * ((B : ℝ) ^ (1 / p) * (k : ℝ) ^ θ) :=
          mul_le_mul_of_nonneg_right hL₁_le hprod_nn
      _ = max 1 L₁ * (B : ℝ) ^ (1 / p) * (k : ℝ) ^ (1 - 2 / p) := by ring

/-- **`ℓ^p(L^p)` decoupling interpolation** between `p = 2` (overlap `B`) and `p = p₁` (decoupling
constant `D₁ * (#s)^(1/2 - 1/p₁)`): for every `2 ≤ p ≤ p₁`,
`(∫⁻ ‖∑ f_c‖^p)^(1/p) ≤ C(d) * B^(1/2) * max 1 D₁ * (#s)^(1/2 - 1/p) * (∑ ∫⁻ ‖f_c‖^p)^(1/p)`. -/
theorem decoupling_interpolate_ellp_lp (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} {p p₁ D₁ : ℝ}, 2 ≤ p → p ≤ p₁ → 0 < D₁ →
      ∀ (B : ℕ) (s : Finset ι)
        (A : ι → EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
        (ξ₀ : ι → EuclideanSpace ℝ (Fin d)),
        (∀ ξ : EuclideanSpace ℝ (Fin d), ∃ t ⊆ s, t.card ≤ B ∧
          ∀ c ∈ s, ‖(A c).symm (ξ - ξ₀ c)‖ ≤ 2 → c ∈ t) →
        (∀ g : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
          (∀ c ∈ s, ∀ ξ ∈ tsupport (𝓕 (g c : EuclideanSpace ℝ (Fin d) → ℂ)),
            ‖(A c).symm (ξ - ξ₀ c)‖ ≤ 2) →
          (∫⁻ x, ‖∑ c ∈ s, (g c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p₁) ^ (1 / p₁) ≤
            ENNReal.ofReal (D₁ * (s.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p₁)) *
              (∑ c ∈ s, ∫⁻ x, ‖(g c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p₁) ^ (1 / p₁)) →
        ∀ f : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
          (∀ c ∈ s, ∀ ξ ∈ tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin d) → ℂ)),
            ‖(A c).symm (ξ - ξ₀ c)‖ ≤ 1) →
          (∫⁻ x, ‖∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
            ENNReal.ofReal (C * (B : ℝ) ^ ((1 : ℝ) / 2) * max 1 D₁ *
              (s.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)) *
              (∑ c ∈ s, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
  classical
  let L₁ : ℝ := (∫ u : EuclideanSpace ℝ (Fin d), ‖unitSmoothKernel d u‖) + 1
  have hL₁_pos : 0 < L₁ := by
    have hnn : 0 ≤ ∫ u : EuclideanSpace ℝ (Fin d), ‖unitSmoothKernel d u‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    linarith
  have hC_pos : 0 < max 1 L₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨max 1 L₁, hC_pos, fun {ι} {p p₁ D₁} hp2 hpp₁ hD₁ B s A ξ₀ hov hdec f hsupp ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  have hp₁0 : 0 < p₁ := by linarith
  -- Handle `s = ∅` immediately so `1 ≤ s.card` below.
  rcases eq_or_ne s.card 0 with hs0 | hs_pos
  · have hse : s = ∅ := Finset.card_eq_zero.mp hs0
    subst hse
    simp only [Finset.sum_empty, eNorm_zero, ENNReal.zero_rpow_of_pos hp0, lintegral_zero,
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0), zero_le]
  have hs_ge1 : (1 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs_pos
  -- Handle `B = 0` immediately (every `f c` vanishes since `tsupport (𝓕 (f c)) = ∅`).
  rcases eq_or_ne B 0 with rfl | hB_ne0
  · have hf0 : ∀ c ∈ s, f c = 0 := fun c hc ↦ by
      have hFc0 : 𝓕 (f c) = 0 := by
        ext ξ
        rw [SchwartzMap.fourier_coe]
        refine image_eq_zero_of_notMem_tsupport fun hξ ↦ ?_
        obtain ⟨t, _, ht0, htm⟩ := hov ξ
        have ht_empty : t = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp ht0)
        have hle2 : ‖(A c).symm (ξ - ξ₀ c)‖ ≤ 2 := by linarith [hsupp c hc ξ hξ]
        have := htm c hc hle2
        simp [ht_empty] at this
      have hinv := congrArg 𝓕⁻ hFc0
      simpa [FourierTransform.fourierInv_fourier_eq] using hinv
    have hsum0 : ∀ x : EuclideanSpace ℝ (Fin d),
        ∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin d) → ℂ) x = 0 := fun x ↦
      Finset.sum_eq_zero fun c hc ↦ by simp [hf0 c hc]
    simp only [hsum0, eNorm_zero, ENNReal.zero_rpow_of_pos hp0, lintegral_zero,
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0), zero_le]
  have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hB_ne0
  -- Handle the two endpoint cases `p = 2` and `p = p₁` directly.
  rcases hp2.eq_or_lt with rfl | hp2_lt
  · -- Endpoint `p = 2`: follow `flat_ellp_lp_decoupling` at `p = 2`.
    set k : ℕ := s.card
    let e : Fin k ≃ {c : ι // c ∈ s} := s.equivFin.symm
    let fi : Fin k → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := fun i ↦ f (e i).val
    let Ki : Fin k → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := fun i ↦
      affineReproKernel (A (e i).val) (ξ₀ (e i).val)
    have hrepro : multiConvFun Ki (fun z ↦ fi z.1 z.2) =
        fun x ↦ ∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin d) → ℂ) x := by
      ext x
      rw [sum_finset_eq_sum_fin s (fun c ↦ (f c : _ → ℂ)) x]
      dsimp only [multiConvFun]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← SchwartzMap.convolution_apply (ContinuousLinearMap.mul ℂ ℂ) (Ki i) (fi i) x,
        schwartzMap_convolution_eq_self (Ki i) (fi i) fun ξ hξ ↦
          fourier_affineReproKernel_eq_one _ _ _ (hsupp (e i).val (e i).property ξ hξ)]
    have hK_ov : ∀ ξ : EuclideanSpace ℝ (Fin d), ∃ t : Finset (Fin k), t.card ≤ B ∧
        ∀ i : Fin k, ξ ∈ tsupport (𝓕 (Ki i : _ → ℂ)) → i ∈ t := fun ξ ↦ by
      obtain ⟨t, ht_sub, ht_card, ht_mem⟩ := hov ξ
      refine ⟨t.attach.map ⟨fun x ↦ e.symm ⟨x.val, ht_sub x.property⟩, fun a b h ↦ by
        have := congrArg e h; simp only [Equiv.apply_symm_apply, Subtype.mk.injEq] at this
        exact Subtype.ext this⟩, by rw [Finset.card_map, Finset.card_attach]; exact ht_card,
        fun i hi ↦ ?_⟩
      have hmem := ht_mem (e i).val (e i).property
          (tsupport_fourier_affineReproKernel_subset _ _ hi)
      rw [Finset.mem_map]
      exact ⟨⟨(e i).val, hmem⟩, Finset.mem_attach _ _, e.symm_apply_apply i⟩
    let M₀ : ℝ≥0 := ⟨Real.sqrt (B : ℝ) * 1, by positivity⟩
    have hM0_coe : (M₀ : ℝ≥0∞) = ENNReal.ofReal (Real.sqrt (B : ℝ) * 1) :=
      (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
    have hlift := eLpNorm_multiConvFun_le_of_simpleFunc (p := 2) one_le_two Ki (M := M₀)
      (fun H ↦ by
        rw [hM0_coe]
        simpa using eLpNorm_multiConvLinear_two_le Ki zero_le_one
          (fun i ξ ↦ norm_fourier_affineReproKernel_le_one _ _ ξ) B hK_ov H) fi
    have hsum_cont : Continuous (fun x ↦ ∑ c ∈ s, (f c : _ → ℂ) x) :=
      continuous_finsetSum s fun c _ ↦ (f c).continuous
    have hHf_meas : Measurable (fun z : Fin k × EuclideanSpace ℝ (Fin d) ↦ fi z.1 z.2) :=
      measurable_uncurry_fin (fun i x ↦ (fi i : EuclideanSpace ℝ (Fin d) → ℂ) x)
        fun i ↦ (fi i).continuous.measurable
    rw [hrepro, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofReal_ne_top
        hsum_cont.aestronglyMeasurable,
      eLpNorm_prodCountVol_finite zero_lt_two hHf_meas.aestronglyMeasurable,
      ENNReal.toReal_ofReal zero_le_two,
      ← sum_finset_lintegral_eq_sum_fin s (fun c ↦ ∫⁻ x, ‖(f c : _ → ℂ) x‖ₑ ^ (2 : ℝ))] at hlift
    refine hlift.trans (mul_le_mul_left ?_ _)
    rw [hM0_coe]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_one, Real.sqrt_eq_rpow, sub_self, Real.rpow_zero, mul_one]
    have h1 : (1 : ℝ) ≤ max 1 L₁ := le_max_left _ _
    have h2 : (1 : ℝ) ≤ max 1 D₁ := le_max_left _ _
    have h12 : (1 : ℝ) ≤ max 1 L₁ * max 1 D₁ := by nlinarith
    nlinarith [Real.rpow_nonneg (Nat.cast_nonneg B) ((1 : ℝ) / 2)]
  rcases hpp₁.eq_or_lt with rfl | hpp₁_lt
  · -- Endpoint `p = p₁`: directly apply `hdec` to `f`.
    have h1 := hdec f (fun c hc ξ hξ ↦ by linarith [hsupp c hc ξ hξ])
    refine h1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have hB1 : (1 : ℝ) ≤ (B : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hB_ge1 (by norm_num)
    have hC1 : (1 : ℝ) ≤ max 1 L₁ := le_max_left _ _
    have hD1 : D₁ ≤ max 1 D₁ := le_max_right _ _
    have hmul1 : D₁ ≤ max 1 L₁ * (B : ℝ) ^ ((1 : ℝ) / 2) * max 1 D₁ := by
      have h12 : (1 : ℝ) ≤ max 1 L₁ * (B : ℝ) ^ ((1 : ℝ) / 2) := by nlinarith
      nlinarith [le_max_left (1 : ℝ) D₁]
    exact mul_le_mul_of_nonneg_right hmul1 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  -- Strictly intermediate `2 < p < p₁`: Riesz–Thorin between `(2, 2)` and `(p₁, p₁)`.
  set k : ℕ := s.card
  let e : Fin k ≃ {c : ι // c ∈ s} := s.equivFin.symm
  let fi : Fin k → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := fun i ↦ f (e i).val
  let Ki : Fin k → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := fun i ↦
    affineReproKernel (A (e i).val) (ξ₀ (e i).val)
  have hrepro : multiConvFun Ki (fun z ↦ fi z.1 z.2) =
      fun x ↦ ∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin d) → ℂ) x := by
    ext x
    rw [sum_finset_eq_sum_fin s (fun c ↦ (f c : _ → ℂ)) x]
    dsimp only [multiConvFun]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← SchwartzMap.convolution_apply (ContinuousLinearMap.mul ℂ ℂ) (Ki i) (fi i) x,
      schwartzMap_convolution_eq_self (Ki i) (fi i) fun ξ hξ ↦
        fourier_affineReproKernel_eq_one _ _ _ (hsupp (e i).val (e i).property ξ hξ)]
  have hK_L1 : ∀ i : Fin k, ∫ u : EuclideanSpace ℝ (Fin d), ‖Ki i u‖ ≤ L₁ := fun i ↦ by
    rw [integral_norm_affineReproKernel]; dsimp [L₁]; linarith
  have hK_ov : ∀ ξ : EuclideanSpace ℝ (Fin d), ∃ t : Finset (Fin k), t.card ≤ B ∧
      ∀ i : Fin k, ξ ∈ tsupport (𝓕 (Ki i : _ → ℂ)) → i ∈ t := fun ξ ↦ by
    obtain ⟨t, ht_sub, ht_card, ht_mem⟩ := hov ξ
    refine ⟨t.attach.map ⟨fun x ↦ e.symm ⟨x.val, ht_sub x.property⟩, fun a b h ↦ by
      have := congrArg e h; simp only [Equiv.apply_symm_apply, Subtype.mk.injEq] at this
      exact Subtype.ext this⟩, by rw [Finset.card_map, Finset.card_attach]; exact ht_card,
      fun i hi ↦ ?_⟩
    have hmem := ht_mem (e i).val (e i).property (tsupport_fourier_affineReproKernel_subset _ _ hi)
    rw [Finset.mem_map]
    exact ⟨⟨(e i).val, hmem⟩, Finset.mem_attach _ _, e.symm_apply_apply i⟩
  -- Transfer `hdec` from `s : Finset ι` to `Fin k`.
  let D_full : ℝ := D₁ * (k : ℝ) ^ ((1 : ℝ) / 2 - 1 / p₁)
  have hD_full_pos : 0 < D_full := by positivity
  have hdec_fin : ∀ g : Fin k → 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      (∀ i, tsupport (𝓕 (g i : _ → ℂ)) ⊆ tsupport (𝓕 (Ki i : _ → ℂ))) →
      eLpNorm (fun x ↦ ∑ i : Fin k, (g i : _ → ℂ) x) (ENNReal.ofReal p₁) volume ≤
        ENNReal.ofReal D_full * (∑ i : Fin k, ∫⁻ x, ‖(g i : _ → ℂ) x‖ₑ ^ p₁) ^ (1 / p₁) := by
    intro g hg_supp
    let gι : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := fun c ↦
      if hc : c ∈ s then g (e.symm ⟨c, hc⟩) else 0
    have hgι_eq : ∀ i : Fin k, gι (e i).val = g i := fun i ↦ by
      simp [gι]
    have hgι_supp : ∀ c ∈ s, ∀ ξ ∈ tsupport (𝓕 (gι c : _ → ℂ)),
        ‖(A c).symm (ξ - ξ₀ c)‖ ≤ 2 := fun c hc ξ hξ ↦ by
      let i := e.symm ⟨c, hc⟩
      have hci : (e i).val = c := by simp [i]
      have hg_c : gι c = g i := by simp [gι, hc, i]
      rw [hg_c] at hξ
      have hmem := tsupport_fourier_affineReproKernel_subset (A (e i).val) (ξ₀ (e i).val)
          (hg_supp i hξ)
      rwa [hci] at hmem
    have hsum_eq : ∀ x : EuclideanSpace ℝ (Fin d),
        ∑ i : Fin k, (g i : _ → ℂ) x = ∑ c ∈ s, (gι c : _ → ℂ) x := fun x ↦ by
      rw [sum_finset_eq_sum_fin s (fun c ↦ (gι c : _ → ℂ)) x]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hgι_eq i]
    have hrhs_eq' : ∑ i : Fin k, ∫⁻ x, ‖(g i : _ → ℂ) x‖ₑ ^ p₁ =
        ∑ c ∈ s, ∫⁻ x, ‖(gι c : _ → ℂ) x‖ₑ ^ p₁ := by
      rw [sum_finset_lintegral_eq_sum_fin s (fun c ↦ ∫⁻ x, ‖(gι c : _ → ℂ) x‖ₑ ^ p₁)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hgι_eq i]
    have hg_cont : Continuous (fun x ↦ ∑ i : Fin k, (g i : _ → ℂ) x) :=
      continuous_finsetSum Finset.univ fun i _ ↦ (g i).continuous
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp₁0).ne'
      ENNReal.ofReal_ne_top hg_cont.aestronglyMeasurable, ENNReal.toReal_ofReal hp₁0.le, hrhs_eq']
    simp_rw [hsum_eq]
    exact hdec gι hgι_supp
  -- Interpolation parameter `θ = (1/2 - 1/p) / (1/2 - 1/p₁) ∈ (0, 1)`.
  have hden_pos : 0 < (1 : ℝ) / 2 - 1 / p₁ := by
    have : 1 / p₁ < 1 / 2 := one_div_lt_one_div_of_lt zero_lt_two (hp2_lt.trans hpp₁_lt)
    linarith
  have hnum_pos : 0 < (1 : ℝ) / 2 - 1 / p := by
    have : 1 / p < 1 / 2 := one_div_lt_one_div_of_lt zero_lt_two hp2_lt
    linarith
  have hnum_lt : (1 : ℝ) / 2 - 1 / p < (1 : ℝ) / 2 - 1 / p₁ := by
    have : 1 / p₁ < 1 / p := one_div_lt_one_div_of_lt hp0 hpp₁_lt
    linarith
  let θ : ℝ := ((1 : ℝ) / 2 - 1 / p) / ((1 : ℝ) / 2 - 1 / p₁)
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hnum_pos hden_pos, (div_lt_one hden_pos).mpr hnum_lt⟩
  have hp_inv : (ENNReal.ofReal p)⁻¹ = ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ +
      ENNReal.ofReal θ * (ENNReal.ofReal p₁)⁻¹ := by
    have h1θ_nn : 0 ≤ 1 - θ := by linarith [hθ.2]
    rw [← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_inv_of_pos hp₁0,
      ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_inv_of_pos zero_lt_two,
      ← ENNReal.ofReal_mul h1θ_nn, ← ENNReal.ofReal_mul hθ.1.le,
      ← ENNReal.ofReal_add (mul_nonneg h1θ_nn (by positivity))
        (mul_nonneg hθ.1.le (by positivity))]
    congr 1
    have hp₁2 : p₁ - 2 ≠ 0 := by linarith
    dsimp [θ]
    field_simp [hp0.ne', hp₁0.ne', hp₁2]
    ring
  let M₀ : ℝ≥0 := ⟨Real.sqrt (B : ℝ) * 1, by positivity⟩
  let M₁ : ℝ≥0 := ⟨D_full * L₁, by positivity⟩
  have hM0_coe : (M₀ : ℝ≥0∞) = ENNReal.ofReal (Real.sqrt (B : ℝ) * 1) :=
    (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
  have hM1_coe : (M₁ : ℝ≥0∞) = ENNReal.ofReal (D_full * L₁) :=
    (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
  have hp_lt_enn : ENNReal.ofReal p < ENNReal.ofReal p₁ :=
    (ENNReal.ofReal_lt_ofReal_iff hp₁0).mpr hpp₁_lt
  have hrt := eLpNorm_multiConvFun_riesz_thorin Ki hp2_lt hp_lt_enn (M₀ := M₀) (M₁ := M₁)
    (fun H ↦ by
      rw [hM0_coe]
      exact eLpNorm_multiConvLinear_two_le Ki zero_le_one
        (fun i ξ ↦ norm_fourier_affineReproKernel_le_one _ _ ξ) B hK_ov H)
    (fun H ↦ by
      rw [hM1_coe]
      exact eLpNorm_multiConvLinear_of_schwartz_decoupling Ki (by linarith)
        hL₁_pos hD_full_pos hK_L1 hdec_fin H)
    hθ hp_inv fi
  have hsum_cont : Continuous (fun x ↦ ∑ c ∈ s, (f c : _ → ℂ) x) :=
    continuous_finsetSum s fun c _ ↦ (f c).continuous
  have hHf_meas : Measurable (fun z : Fin k × EuclideanSpace ℝ (Fin d) ↦ fi z.1 z.2) :=
    measurable_uncurry_fin (fun i x ↦ (fi i : EuclideanSpace ℝ (Fin d) → ℂ) x)
      fun i ↦ (fi i).continuous.measurable
  rw [hrepro, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hsum_cont.aestronglyMeasurable,
    eLpNorm_prodCountVol_finite hp0 hHf_meas.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le,
    ← sum_finset_lintegral_eq_sum_fin s (fun c ↦ ∫⁻ x, ‖(f c : _ → ℂ) x‖ₑ ^ p)] at hrt
  refine hrt.trans (mul_le_mul_left ?_ _)
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  have hM0_val : (M₀ : ℝ) = Real.sqrt (B : ℝ) := by change Real.sqrt (B : ℝ) * 1 = _; ring
  have hM1_val : (M₁ : ℝ) = D₁ * (k : ℝ) ^ ((1 : ℝ) / 2 - 1 / p₁) * L₁ := rfl
  rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_rpow, hM0_val, hM1_val]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg B),
    Real.mul_rpow (mul_nonneg hD₁.le (Real.rpow_nonneg (Nat.cast_nonneg k) _)) hL₁_pos.le,
    Real.mul_rpow hD₁.le (Real.rpow_nonneg (Nat.cast_nonneg k) _),
    ← Real.rpow_mul (Nat.cast_nonneg k)]
  have hexp_k : ((1 : ℝ) / 2 - 1 / p₁) * θ = (1 : ℝ) / 2 - 1 / p := by
    dsimp [θ]; exact mul_div_cancel₀ _ hden_pos.ne'
  rw [hexp_k]
  have hB_le : (B : ℝ) ^ ((1 / 2 : ℝ) * (1 - θ)) ≤ (B : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hB_ge1 (by nlinarith [hθ.1])
  have hD_le : D₁ ^ θ ≤ max 1 D₁ := by
    calc D₁ ^ θ ≤ (max 1 D₁) ^ θ := Real.rpow_le_rpow hD₁.le (le_max_right _ _) hθ.1.le
      _ ≤ (max 1 D₁) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hθ.2.le
      _ = max 1 D₁ := Real.rpow_one _
  have hL_le : L₁ ^ θ ≤ max 1 L₁ := by
    calc L₁ ^ θ ≤ (max 1 L₁) ^ θ := Real.rpow_le_rpow hL₁_pos.le (le_max_right _ _) hθ.1.le
      _ ≤ (max 1 L₁) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hθ.2.le
      _ = max 1 L₁ := Real.rpow_one _
  have h3 : (B : ℝ) ^ ((1 / 2 : ℝ) * (1 - θ)) * (D₁ ^ θ * L₁ ^ θ) ≤
      max 1 L₁ * (B : ℝ) ^ ((1 : ℝ) / 2) * max 1 D₁ := by
    have h12 : D₁ ^ θ * L₁ ^ θ ≤ max 1 D₁ * max 1 L₁ :=
      mul_le_mul hD_le hL_le (by positivity) (by positivity)
    have h123 := mul_le_mul hB_le h12 (by positivity) (by positivity)
    linarith
  calc (B : ℝ) ^ ((1 / 2 : ℝ) * (1 - θ)) *
        (D₁ ^ θ * (k : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) * L₁ ^ θ)
      = ((B : ℝ) ^ ((1 / 2 : ℝ) * (1 - θ)) * (D₁ ^ θ * L₁ ^ θ)) *
          (k : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := by ring
    _ ≤ (max 1 L₁ * (B : ℝ) ^ ((1 : ℝ) / 2) * max 1 D₁) *
          (k : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) :=
        mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (Nat.cast_nonneg k) _)

end FlatAndInterpolatedDecoupling

end MeasureTheory
