module

public import PaperLib.Analysis.Distribution.Homogeneous.Dilation
public import PaperLib.Analysis.Sobolev.Microlocal.AngularFourier
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.LineDeriv
public import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.Tempered

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Open Cones and Hörmander's Microlocal Sobolev Spaces

Cone separation geometry (`Distribution.IsOpenCone.smul_mem`, `Distribution.IsOpenCone.inter`,
`Distribution.IsOpenCone.exists_cone_norm_sub_ge`), smooth ball cutoffs
(`MeasureTheory.exists_contDiff_cutoff_ball`), real-cutoff angular-frequency characterizations of
`TauCeti`'s distributional `Distribution.IsMicrolocallySobolevAt` on `Distribution.ofFun` for all
`s : ℝ`, and global-to-local and microlocal cutoff stability for all `s : ℝ`.

## Main declarations

* `Distribution.IsOpenCone.smul_mem`, `Distribution.IsOpenCone.inter`,
  `Distribution.IsOpenCone.exists_cone_norm_sub_ge`:
  cone scaling invariance, finite intersection closure, and compact angular separation for
  `Distribution.IsOpenCone`.
* `MeasureTheory.exists_contDiff_cutoff_ball`:
  smooth compactly supported cutoffs on balls.
* `Distribution.isMicrolocallySobolevAt_ofFun_iff_real_cutoff`,
  `Distribution.isMicrolocallySobolevAt_ofFun_iff_angularFourierEuclidean`,
  `Distribution.isMicrolocallySobolevAt_ofFun_congr_ae`:
  equivalence of `Distribution.IsMicrolocallySobolevAt` on locally integrable functions with real
  test cutoffs in unnormalized and Euclidean angular-frequency conventions for all `s : ℝ`, and
  `a.e.` invariance.
* `MeasureTheory.integrable_weighted_unnormalizedFourier_mul_of_global`,
  `MeasureTheory.integrable_weighted_angularFourierEuclidean_mul_of_global`,
  `Distribution.isMicrolocallySobolevAt_ofFun_of_global`,
  `MeasureTheory.integrableOn_weighted_unnormalizedFourier_mul_of_ae_zero`,
  `MeasureTheory.integrableOn_weighted_angularFourierEuclidean_mul_of_ae_zero`,
  `Distribution.isMicrolocallySobolevAt_ofFun_of_ae_zero`,
  `Distribution.isMicrolocallySobolevAt_ofFun_schwartz`:
  global-to-local and microlocal cutoff stability via Peetre–Young and rapid decay for all `s : ℝ`,
  plus Schwartz regularity.

## References

* Akira Lee, Shinya Moritoh, *Pandey-Upadhyay's wavelet transform and microlocal Sobolev
  singularities of functions*, arXiv:2502.14832 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace TestFunction
open scoped ContDiff Distributions ENNReal FourierTransform InnerProductSpace
  Real RealInnerProductSpace SchwartzMap Topology

/-! ### Cone Geometry on `Distribution.IsOpenCone` -/

namespace Distribution

section Cone

/-- An open cone is closed under positive scalar multiplication. -/
theorem IsOpenCone.smul_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Γ : Opens E} (h : IsOpenCone Γ) {t : ℝ} (ht : 0 < t) {η : E} (hη : η ∈ Γ) :
    t • η ∈ Γ :=
  h ht hη

/-- The intersection of two open cones is an open cone. -/
theorem IsOpenCone.inter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Γ₁ Γ₂ : Opens E} (h₁ : IsOpenCone Γ₁) (h₂ : IsOpenCone Γ₂) :
    IsOpenCone (Γ₁ ⊓ Γ₂) :=
  fun _ ht _ ⟨hη₁, hη₂⟩ ↦ ⟨h₁ ht hη₁, h₂ ht hη₂⟩

/-- **Angular separation of nested cones.** If `Γ₁, Γ₂ : Opens E` are open cones in a
finite-dimensional real normed space with `closure ((Γ₂ : Set E) ∩ sphere 0 1) ⊆ (Γ₁ : Set E)`,
then there exists `c > 0` such that `c * ‖τ‖ ≤ ‖τ - η‖` for all `τ ∈ Γ₂` and `η ∉ Γ₁`. -/
theorem IsOpenCone.exists_cone_norm_sub_ge {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Γ₁ Γ₂ : Opens E}
    (hΓ₁ : IsOpenCone Γ₁) (hΓ₂ : IsOpenCone Γ₂)
    (hsub : closure ((Γ₂ : Set E) ∩ Metric.sphere 0 1) ⊆ (Γ₁ : Set E)) :
    ∃ c > 0, ∀ τ ∈ Γ₂, ∀ η ∉ Γ₁, c * ‖τ‖ ≤ ‖τ - η‖ := by
  by_cases hS : ((Γ₂ : Set E) ∩ Metric.sphere 0 1).Nonempty
  · by_cases hC : (Γ₁ : Set E)ᶜ.Nonempty
    · let K : Set E := closure ((Γ₂ : Set E) ∩ Metric.sphere 0 1)
      have hK_comp : IsCompact K :=
        isCompact_closedBall (0 : E) 1 |>.of_isClosed_subset isClosed_closure
          (closure_minimal (inter_subset_right.trans sphere_subset_closedBall)
            isClosed_closedBall)
      have hK_ne : K.Nonempty := hS.mono subset_closure
      obtain ⟨x₀, hx₀K, hx₀_min⟩ :=
        hK_comp.exists_isMinOn hK_ne (Metric.continuous_infDist_pt (Γ₁ : Set E)ᶜ).continuousOn
      have hx₀_pos : 0 < Metric.infDist x₀ (Γ₁ : Set E)ᶜ :=
        (Γ₁.isOpen.isClosed_compl.notMem_iff_infDist_pos hC).1 (not_not.2 (hsub hx₀K))
      refine ⟨Metric.infDist x₀ (Γ₁ : Set E)ᶜ, hx₀_pos, fun τ hτ η hη ↦ ?_⟩
      rcases eq_or_ne τ 0 with rfl | hτ0
      · simp
      · have hr : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
        have hτ_unit : ‖τ‖⁻¹ • τ ∈ K := by
          refine subset_closure ⟨hΓ₂.smul_mem (inv_pos.2 hr) hτ, ?_⟩
          simp [norm_smul, inv_mul_cancel₀ hr.ne']
        have hη_compl : ‖τ‖⁻¹ • η ∈ (Γ₁ : Set E)ᶜ := by
          intro hmem
          have := hΓ₁.smul_mem hr hmem
          rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul] at this
          exact hη this
        have hle : Metric.infDist x₀ (Γ₁ : Set E)ᶜ ≤ ‖τ‖⁻¹ * ‖τ - η‖ := by
          calc Metric.infDist x₀ (Γ₁ : Set E)ᶜ
              ≤ Metric.infDist (‖τ‖⁻¹ • τ) (Γ₁ : Set E)ᶜ := hx₀_min hτ_unit
            _ ≤ dist (‖τ‖⁻¹ • τ) (‖τ‖⁻¹ • η) := Metric.infDist_le_dist_of_mem hη_compl
            _ = ‖τ‖⁻¹ * ‖τ - η‖ := by
                rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
        calc Metric.infDist x₀ (Γ₁ : Set E)ᶜ * ‖τ‖
            ≤ (‖τ‖⁻¹ * ‖τ - η‖) * ‖τ‖ := by gcongr
          _ = ‖τ - η‖ := by
              rw [mul_assoc, mul_comm ‖τ - η‖, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hC
      refine ⟨1, one_pos, fun _ _ η hη ↦ ?_⟩
      exfalso
      apply hη
      change η ∈ (Γ₁ : Set E)
      rw [hC]
      trivial
  · refine ⟨1, one_pos, fun τ hτ _ _ ↦ ?_⟩
    have hτ0 : τ = 0 := by
      by_contra hne
      have hr : 0 < ‖τ‖ := norm_pos_iff.2 hne
      exact hS ⟨‖τ‖⁻¹ • τ, hΓ₂.smul_mem (inv_pos.2 hr) hτ, by
        simp [norm_smul, inv_mul_cancel₀ hr.ne']⟩
    simp [hτ0]

end Cone

end Distribution

namespace MeasureTheory

/-! ### Smooth Ball Cutoffs and Frequency-Scaling Equivalence -/

/-- Existence of a smooth compactly supported cutoff function on `E` taking values in `[0, 1]`,
equal to `1` on `ball x₀ (r / 2)`, and supported inside `ball x₀ r`. -/
theorem exists_contDiff_cutoff_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (x₀ : E) (r : ℝ) (hr : 0 < r) :
    ∃ φ : 𝓓((⊤ : Opens E), ℝ),
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ x ∈ Metric.ball x₀ (r / 2), φ x = 1) ∧
      tsupport (φ : E → ℝ) ⊆ Metric.ball x₀ r := by
  let b : ContDiffBump x₀ := ⟨r / 2, (3 * r) / 4, half_pos hr, by linarith⟩
  have hsupp : HasCompactSupport (b : E → ℝ) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ b.rOut)
      (b.support_eq ▸ Metric.ball_subset_closedBall)
  let φ : 𝓓((⊤ : Opens E), ℝ) := ⟨b, b.contDiff, hsupp, fun _ _ ↦ mem_univ _⟩
  refine ⟨φ, fun x ↦ ⟨b.nonneg, b.le_one⟩,
    fun x hx ↦ b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), ?_⟩
  change tsupport (b : E → ℝ) ⊆ Metric.ball x₀ r
  rw [b.tsupport_eq]
  exact Metric.closedBall_subset_ball (by change 3 * r / 4 < r; linarith)

private theorem continuous_fourier_any {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (g : E → ℂ) : Continuous (𝓕 g) := by
  by_cases hg : Integrable g
  · exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hg
  · have h0 : 𝓕 g = 0 := by
      ext η
      exact integral_undef ((Real.fourierIntegral_convergent_iff η).not.2 hg)
    rw [h0]
    exact continuous_zero

private theorem continuous_one_add_norm_sq_rpow {E : Type*} [NormedAddCommGroup E] (r : ℝ) :
    Continuous (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ r) :=
  (continuous_const.add (continuous_norm.pow 2)).rpow_const fun x ↦
    Or.inl (ne_of_gt (by positivity : 0 < 1 + ‖x‖ ^ 2))

private theorem integrableOn_weighted_unnormalizedFourier_iff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (g : E → ℂ) {Γ : Opens E} (hΓ : Distribution.IsOpenCone Γ) (s : ℝ) :
    IntegrableOn (fun ξ ↦ ‖unnormalizedFourier g ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ s) (Γ : Set E) ↔
      IntegrableOn (fun η ↦ ‖𝓕 g η‖ ^ 2 * (1 + ‖η‖ ^ 2) ^ s) (Γ : Set E) := by
  let T : E ≃ᵐ E :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne') :
      E ≃L[ℝ] E).toHomeomorph.toMeasurableEquiv
  have hT_apply : ∀ η : E, T η = (2 * Real.pi) • η := fun _ ↦ rfl
  have hpre : T ⁻¹' (Γ : Set E) = (Γ : Set E) := by
    ext η
    simp only [Set.mem_preimage, hT_apply]
    refine ⟨fun h ↦ ?_, fun h ↦ hΓ.smul_mem Real.two_pi_pos h⟩
    have := hΓ.smul_mem (inv_pos.2 Real.two_pi_pos) h
    rwa [smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul] at this
  have hmap : Measure.map T (volume.restrict (Γ : Set E)) =
      ENNReal.ofReal |(2 * Real.pi)⁻¹ ^ Module.finrank ℝ E| • volume.restrict (Γ : Set E) := by
    nth_rw 1 [← hpre]
    rw [← T.measurableEmbedding.restrict_map]
    change (Measure.map (fun x : E ↦ (2 * Real.pi) • x) volume).restrict (Γ : Set E) =
      ENNReal.ofReal |(2 * Real.pi)⁻¹ ^ Module.finrank ℝ E| • volume.restrict (Γ : Set E)
    rw [Measure.map_addHaar_smul volume Real.two_pi_pos.ne', Measure.restrict_smul, inv_pow]
  have hc0 : ENNReal.ofReal |(2 * Real.pi)⁻¹ ^ Module.finrank ℝ E| ≠ 0 :=
    (ENNReal.ofReal_pos.2
      (abs_pos.2 (pow_ne_zero _ (inv_ne_zero Real.two_pi_pos.ne')))).ne'
  have hstep :
      IntegrableOn (fun ξ ↦ ‖unnormalizedFourier g ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ s) (Γ : Set E) ↔
        Integrable (fun η ↦ ‖𝓕 g η‖ ^ 2 * (1 + ‖(2 * Real.pi) • η‖ ^ 2) ^ s)
          (volume.restrict (Γ : Set E)) := by
    rw [IntegrableOn, ← integrable_smul_measure hc0 ENNReal.ofReal_ne_top, ← hmap,
      T.measurableEmbedding.integrable_map_iff]
    refine integrable_congr (.of_forall fun η ↦ ?_)
    simp only [Function.comp_apply, hT_apply, unnormalizedFourier_eq_fourier, smul_smul,
      inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
  rw [hstep]
  have hcF := continuous_fourier_any g
  have hcont1 : Continuous fun η ↦ ‖𝓕 g η‖ ^ 2 * (1 + ‖(2 * Real.pi) • η‖ ^ 2) ^ s :=
    (hcF.norm.pow 2).mul ((continuous_one_add_norm_sq_rpow s).comp (continuous_const_smul _))
  have hcont2 : Continuous fun η ↦ ‖𝓕 g η‖ ^ 2 * (1 + ‖η‖ ^ 2) ^ s :=
    (hcF.norm.pow 2).mul (continuous_one_add_norm_sq_rpow s)
  have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hrpow_le : ∀ η : E,
      (1 + ‖(2 * Real.pi) • η‖ ^ 2) ^ s ≤ (2 * Real.pi) ^ |2 * s| * (1 + ‖η‖ ^ 2) ^ s :=
    fun η ↦ by
      have hnorm : ‖(2 * Real.pi) • η‖ = (2 * Real.pi) * ‖η‖ := by
        rw [norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le]
      have h := TauCeti.one_add_norm_sq_rpow_le_of_norm_eq_mul h2pi (2 * s) hnorm
      simpa [mul_div_cancel_left₀ _ two_ne_zero] using h
  have hrpow_ge : ∀ η : E,
      (1 + ‖η‖ ^ 2) ^ s ≤ (2 * Real.pi) ^ |2 * s| * (1 + ‖(2 * Real.pi) • η‖ ^ 2) ^ s :=
    fun η ↦ by
      have hnorm : ‖(2 * Real.pi) • η‖ = (2 * Real.pi) * ‖η‖ := by
        rw [norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le]
      have h := TauCeti.one_add_norm_sq_rpow_le_of_norm_eq_mul h2pi (-(2 * s)) hnorm
      have hexp : (-(2 * s)) / 2 = -s := by ring
      rw [hexp, abs_neg, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)] at h
      have hp1 : 0 < (1 + ‖(2 * Real.pi) • η‖ ^ 2) ^ s := by positivity
      have hp2 : 0 < (1 + ‖η‖ ^ 2) ^ s := by positivity
      calc (1 + ‖η‖ ^ 2) ^ s
          = ((1 + ‖(2 * Real.pi) • η‖ ^ 2) ^ s)⁻¹ *
              ((1 + ‖(2 * Real.pi) • η‖ ^ 2) ^ s * (1 + ‖η‖ ^ 2) ^ s) := by
              rw [← mul_assoc, inv_mul_cancel₀ hp1.ne', one_mul]
        _ ≤ ((2 * Real.pi) ^ |2 * s| * ((1 + ‖η‖ ^ 2) ^ s)⁻¹) *
              ((1 + ‖(2 * Real.pi) • η‖ ^ 2) ^ s * (1 + ‖η‖ ^ 2) ^ s) := by gcongr
        _ = (2 * Real.pi) ^ |2 * s| * (1 + ‖(2 * Real.pi) • η‖ ^ 2) ^ s *
              (((1 + ‖η‖ ^ 2) ^ s)⁻¹ * (1 + ‖η‖ ^ 2) ^ s) := by ring
        _ = (2 * Real.pi) ^ |2 * s| * (1 + ‖(2 * Real.pi) • η‖ ^ 2) ^ s := by
              rw [inv_mul_cancel₀ hp2.ne', mul_one]
  refine ⟨fun h ↦ (h.const_mul ((2 * Real.pi) ^ |2 * s|)).mono' hcont2.aestronglyMeasurable
      (.of_forall fun η ↦ ?_),
    fun h ↦ (h.const_mul ((2 * Real.pi) ^ |2 * s|)).mono' hcont1.aestronglyMeasurable
      (.of_forall fun η ↦ ?_)⟩
  · rw [Real.norm_of_nonneg (by positivity)]
    calc ‖𝓕 g η‖ ^ 2 * (1 + ‖η‖ ^ 2) ^ s
        ≤ ‖𝓕 g η‖ ^ 2 * ((2 * Real.pi) ^ |2 * s| * (1 + ‖(2 * Real.pi) • η‖ ^ 2) ^ s) := by
            gcongr; exact hrpow_ge η
      _ = (2 * Real.pi) ^ |2 * s| * (‖𝓕 g η‖ ^ 2 * (1 + ‖(2 * Real.pi) • η‖ ^ 2) ^ s) := by ring
  · rw [Real.norm_of_nonneg (by positivity)]
    calc ‖𝓕 g η‖ ^ 2 * (1 + ‖(2 * Real.pi) • η‖ ^ 2) ^ s
        ≤ ‖𝓕 g η‖ ^ 2 * ((2 * Real.pi) ^ |2 * s| * (1 + ‖η‖ ^ 2) ^ s) := by
            gcongr; exact hrpow_le η
      _ = (2 * Real.pi) ^ |2 * s| * (‖𝓕 g η‖ ^ 2 * (1 + ‖η‖ ^ 2) ^ s) := by ring

private theorem lintegral_weighted_fourier_lconvolution_sq_lt_top {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (ψ : 𝓢(E, ℂ)) {h : E → ℂ} (hh_aesm : AEStronglyMeasurable h volume) (s : ℝ)
    (hh_int : Integrable (fun ζ ↦ ‖h ζ‖ ^ 2 * (1 + ‖ζ‖ ^ 2) ^ s)) :
    (∫⁻ τ : E, (ENNReal.ofReal ((1 + ‖τ‖ ^ 2) ^ (s / 2)) *
      ‖∫ ζ : E, ψ (τ - ζ) * h ζ‖ₑ) ^ 2) < ⊤ := by
  let A : E → ℝ≥0∞ := fun u ↦ ENNReal.ofReal ((1 + ‖u‖ ^ 2) ^ (|s| / 2)) * ‖ψ u‖ₑ
  let B : E → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (s / 2)) * ‖h ζ‖ₑ
  have hA_meas : AEMeasurable A volume :=
    (continuous_one_add_norm_sq_rpow (|s| / 2)).measurable.ennreal_ofReal.aemeasurable.mul
      ψ.continuous.aemeasurable.eNorm
  have hB_meas : AEMeasurable B volume :=
    (continuous_one_add_norm_sq_rpow (s / 2)).measurable.ennreal_ofReal.aemeasurable.mul
      hh_aesm.eNorm
  have hA_int : (∫⁻ u : E, A u) < ⊤ := by
    have hsch := ψ.integrable_one_add_norm_sq_rpow_mul_norm (μ := volume) (|s| / 2)
    have heq : (fun u : E ↦ A u) = fun u ↦ ‖(1 + ‖u‖ ^ 2) ^ (|s| / 2) * ‖ψ u‖‖ₑ := by
      ext u
      dsimp only [A]
      rw [← ofReal_norm (ψ u), ← ENNReal.ofReal_mul (by positivity),
        Real.eNorm_of_nonneg (by positivity)]
    rw [heq]
    exact hsch.2
  have hB_sq : (∫⁻ ζ : E, B ζ ^ 2) < ⊤ := by
    have heq : (fun ζ : E ↦ B ζ ^ 2) = fun ζ ↦ ‖‖h ζ‖ ^ 2 * (1 + ‖ζ‖ ^ 2) ^ s‖ₑ := by
      ext ζ
      dsimp only [B]
      have hr : (1 + ‖ζ‖ ^ 2) ^ s = ((1 + ‖ζ‖ ^ 2) ^ (s / 2)) ^ 2 := by
        rw [← Real.rpow_natCast ((1 + ‖ζ‖ ^ 2) ^ (s / 2)) 2,
          ← Real.rpow_mul (by positivity), Nat.cast_ofNat, div_mul_cancel₀ s two_ne_zero]
      rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), ← hr,
        ← ofReal_norm (h ζ), ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul (by positivity), mul_comm ((1 + ‖ζ‖ ^ 2) ^ s),
        Real.eNorm_of_nonneg (by positivity)]
    rw [heq]
    exact hh_int.2
  have hpt : ∀ τ : E, ENNReal.ofReal ((1 + ‖τ‖ ^ 2) ^ (s / 2)) *
      ‖∫ ζ : E, ψ (τ - ζ) * h ζ‖ₑ ≤
      ENNReal.ofReal (2 ^ (|s| / 2)) * (A ⋆ₗ[volume] B) τ := by
    intro τ
    have hnorm : ‖∫ ζ : E, ψ (τ - ζ) * h ζ‖ₑ ≤ ∫⁻ ζ : E, ‖ψ (τ - ζ) * h ζ‖ₑ :=
      eNorm_integral_le_lintegral_eNorm _
    have hmul : ENNReal.ofReal ((1 + ‖τ‖ ^ 2) ^ (s / 2)) * ‖∫ ζ : E, ψ (τ - ζ) * h ζ‖ₑ ≤
        ∫⁻ ζ : E, ENNReal.ofReal ((1 + ‖τ‖ ^ 2) ^ (s / 2)) * ‖ψ (τ - ζ) * h ζ‖ₑ := by
      calc ENNReal.ofReal ((1 + ‖τ‖ ^ 2) ^ (s / 2)) * ‖∫ ζ : E, ψ (τ - ζ) * h ζ‖ₑ
          ≤ ENNReal.ofReal ((1 + ‖τ‖ ^ 2) ^ (s / 2)) * ∫⁻ ζ : E, ‖ψ (τ - ζ) * h ζ‖ₑ := by gcongr
        _ = ∫⁻ ζ : E, ENNReal.ofReal ((1 + ‖τ‖ ^ 2) ^ (s / 2)) * ‖ψ (τ - ζ) * h ζ‖ₑ :=
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    refine hmul.trans ?_
    have hsub : (∫⁻ ζ : E, ENNReal.ofReal ((1 + ‖τ‖ ^ 2) ^ (s / 2)) * ‖ψ (τ - ζ) * h ζ‖ₑ) ≤
        ∫⁻ ζ : E, ENNReal.ofReal (2 ^ (|s| / 2)) * (A (τ - ζ) * B ζ) := by
      refine lintegral_mono fun ζ ↦ ?_
      have hpe : (1 + ‖τ‖ ^ 2) ^ (s / 2) ≤
          2 ^ (|s| / 2) * (1 + ‖τ - ζ‖ ^ 2) ^ (|s| / 2) * (1 + ‖ζ‖ ^ 2) ^ (s / 2) :=
        TauCeti.one_add_norm_sq_rpow_le_mul_sub s τ ζ
      have hpe_e : ENNReal.ofReal ((1 + ‖τ‖ ^ 2) ^ (s / 2)) ≤
          ENNReal.ofReal (2 ^ (|s| / 2)) * ENNReal.ofReal ((1 + ‖τ - ζ‖ ^ 2) ^ (|s| / 2)) *
            ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (s / 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hpe
      dsimp only [A, B]
      rw [eNorm_mul]
      calc ENNReal.ofReal ((1 + ‖τ‖ ^ 2) ^ (s / 2)) * (‖ψ (τ - ζ)‖ₑ * ‖h ζ‖ₑ)
          ≤ (ENNReal.ofReal (2 ^ (|s| / 2)) * ENNReal.ofReal ((1 + ‖τ - ζ‖ ^ 2) ^ (|s| / 2)) *
              ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (s / 2))) * (‖ψ (τ - ζ)‖ₑ * ‖h ζ‖ₑ) := by gcongr
        _ = ENNReal.ofReal (2 ^ (|s| / 2)) *
              ((ENNReal.ofReal ((1 + ‖τ - ζ‖ ^ 2) ^ (|s| / 2)) * ‖ψ (τ - ζ)‖ₑ) *
                (ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (s / 2)) * ‖h ζ‖ₑ)) := by ring
    refine hsub.trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hcov : (∫⁻ ζ : E, A (τ - ζ) * B ζ) = (A ⋆ₗ[volume] B) τ := by
      rw [lconvolution_def]
      have hmp := (Measure.measurePreserving_sub_left volume τ).lintegral_comp_emb
        (Homeomorph.subLeft τ).measurableEmbedding (fun ζ ↦ A (τ - ζ) * B ζ)
      refine hmp.symm.trans (lintegral_congr fun y ↦ ?_)
      simp [sub_eq_neg_add]
    rw [hcov]
  have htot : (∫⁻ τ : E, (ENNReal.ofReal ((1 + ‖τ‖ ^ 2) ^ (s / 2)) *
      ‖∫ ζ : E, ψ (τ - ζ) * h ζ‖ₑ) ^ 2) ≤
      ENNReal.ofReal (2 ^ (|s| / 2)) ^ 2 * ((∫⁻ u : E, A u) ^ 2 * ∫⁻ ζ : E, B ζ ^ 2) := by
    calc (∫⁻ τ : E, (ENNReal.ofReal ((1 + ‖τ‖ ^ 2) ^ (s / 2)) *
          ‖∫ ζ : E, ψ (τ - ζ) * h ζ‖ₑ) ^ 2)
        ≤ ∫⁻ τ : E, (ENNReal.ofReal (2 ^ (|s| / 2)) * (A ⋆ₗ[volume] B) τ) ^ 2 := by
            refine lintegral_mono fun τ ↦ ?_
            have := hpt τ
            gcongr
      _ = ∫⁻ τ : E, ENNReal.ofReal (2 ^ (|s| / 2)) ^ 2 * (A ⋆ₗ[volume] B) τ ^ 2 := by
            refine lintegral_congr fun τ ↦ ?_
            rw [mul_pow]
      _ = ENNReal.ofReal (2 ^ (|s| / 2)) ^ 2 * ∫⁻ τ : E, (A ⋆ₗ[volume] B) τ ^ 2 :=
            lintegral_const_mul' _ _ (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne
      _ ≤ ENNReal.ofReal (2 ^ (|s| / 2)) ^ 2 * ((∫⁻ u : E, A u) ^ 2 * ∫⁻ ζ : E, B ζ ^ 2) := by
            gcongr
            exact lintegral_lconvolution_sq_le hA_meas hB_meas
  exact htot.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top hA_int) hB_sq))

/-! ### Global-to-Local and Microlocal Cutoff Stability -/

/-- **Global-to-local Sobolev cutoff stability.** If `f ∈ L²(E)` has finite global `H^s` norm
(`s : ℝ`), then multiplying `f` by any real test function `φ` yields an `H^s` function. -/
theorem integrable_weighted_unnormalizedFourier_mul_of_global {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (f : Lp (α := E) ℂ 2 volume) (s : ℝ)
    (hf : Integrable (fun τ ↦ ‖unnormalizedFourierLp E ℂ f τ‖ ^ 2 * (1 + ‖τ‖ ^ 2) ^ s))
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    Integrable (fun τ ↦
      ‖unnormalizedFourier (fun x ↦ (φ x : ℂ) • f x) τ‖ ^ 2 * (1 + ‖τ‖ ^ 2) ^ s) := by
  let φS : 𝓢(E, ℂ) :=
    (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp φ.contDiff)
  let ψ : 𝓢(E, ℂ) := SchwartzMap.unnormalizedFourierCLE E ℂ φS
  have hl := lintegral_weighted_fourier_lconvolution_sq_lt_top ψ
    (Lp.aestronglyMeasurable (unnormalizedFourierLp E ℂ f)) s hf
  have hmul_int : Integrable (fun x : E ↦ (φ x : ℂ) • f x) :=
    ((Lp.memLp f).locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
      (Complex.continuous_ofReal.comp φ.contDiff.continuous)
      (φ.hasCompactSupport.comp_left Complex.ofReal_zero)
  have haesm : AEStronglyMeasurable
      (fun τ ↦ ‖unnormalizedFourier (fun x ↦ (φ x : ℂ) • f x) τ‖ ^ 2 * (1 + ‖τ‖ ^ 2) ^ s)
      volume := by
    have hc : Continuous (unnormalizedFourier (fun x ↦ (φ x : ℂ) • f x)) := by
      rw [show unnormalizedFourier (fun x ↦ (φ x : ℂ) • f x) =
          fun τ ↦ 𝓕 (fun x ↦ (φ x : ℂ) • f x) ((2 * Real.pi)⁻¹ • τ) from
        funext (unnormalizedFourier_eq_fourier _)]
      exact (continuous_fourier_any _).comp (continuous_const_smul _)
    exact ((hc.norm.pow 2).mul (continuous_one_add_norm_sq_rpow s)).aestronglyMeasurable
  refine ⟨haesm, ?_⟩
  let c : ℝ := (2 * Real.pi)⁻¹ ^ Module.finrank ℝ E
  have hconv : ∀ τ : E, ‖unnormalizedFourier (fun x ↦ (φ x : ℂ) • f x) τ‖ₑ =
      ‖c‖ₑ * ‖∫ η : E, ψ (τ - η) * unnormalizedFourierLp E ℂ f η‖ₑ := by
    intro τ
    rw [unnormalizedFourier_testFunction_mul_eq_integral, Complex.real_smul, eNorm_mul]
    congr 1
    · rw [← ofReal_norm (c : ℂ), Complex.norm_real, ← ofReal_norm c]
    · congr 1
      refine integral_congr_ae (.of_forall fun η ↦ ?_)
      have hφ_eq : unnormalizedFourier (fun x ↦ (φ x : ℂ)) = ψ := by
        rw [SchwartzMap.coeFn_unnormalizedFourierCLE]
        rfl
      dsimp only
      rw [hφ_eq, smul_eq_mul]
  have heq_e : (fun τ ↦ ‖‖unnormalizedFourier (fun x ↦ (φ x : ℂ) • f x) τ‖ ^ 2 *
      (1 + ‖τ‖ ^ 2) ^ s‖ₑ) =
      fun τ ↦ ‖c‖ₑ ^ 2 * (ENNReal.ofReal ((1 + ‖τ‖ ^ 2) ^ (s / 2)) *
        ‖∫ η : E, ψ (τ - η) * unnormalizedFourierLp E ℂ f η‖ₑ) ^ 2 := by
    ext τ
    have hwt_e : ENNReal.ofReal ((1 + ‖τ‖ ^ 2) ^ s) =
        ENNReal.ofReal ((1 + ‖τ‖ ^ 2) ^ (s / 2)) ^ 2 := by
      have hr : (1 + ‖τ‖ ^ 2) ^ s = ((1 + ‖τ‖ ^ 2) ^ (s / 2)) ^ 2 := by
        rw [← Real.rpow_natCast ((1 + ‖τ‖ ^ 2) ^ (s / 2)) 2,
          ← Real.rpow_mul (by positivity), Nat.cast_ofNat, div_mul_cancel₀ s two_ne_zero]
      rw [hr, ENNReal.ofReal_pow (by positivity)]
    rw [← ofReal_norm (‖unnormalizedFourier (fun x ↦ (φ x : ℂ) • f x) τ‖ ^ 2 *
        (1 + ‖τ‖ ^ 2) ^ s),
      Real.norm_of_nonneg (by positivity), ENNReal.ofReal_mul (sq_nonneg _), hwt_e,
      ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm (unnormalizedFourier (fun x ↦ (φ x : ℂ) • f x) τ)]
    rw [hconv τ, mul_pow, mul_pow]
    ring
  change (∫⁻ τ : E, ‖‖unnormalizedFourier (fun x ↦ (φ x : ℂ) • f x) τ‖ ^ 2 *
    (1 + ‖τ‖ ^ 2) ^ s‖ₑ) < ⊤
  rw [heq_e, lintegral_const_mul' _ _ (ENNReal.pow_lt_top eNorm_lt_top).ne]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top eNorm_lt_top) hl

/-- Euclidean angular-frequency global-to-local Sobolev cutoff stability (`s : ℝ`). -/
theorem integrable_weighted_angularFourierEuclidean_mul_of_global {n : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (s : ℝ)
    (hf : Integrable (fun τ ↦
      ‖unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f τ‖ ^ 2 * (1 + ‖τ‖ ^ 2) ^ s))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    Integrable (fun τ ↦
      ‖angularFourierEuclidean (fun x ↦ (φ x : ℂ) * f x) τ‖ ^ 2 * (1 + ‖τ‖ ^ 2) ^ s) := by
  simpa only [angularFourierEuclidean_eq_unnormalizedFourier, smul_eq_mul] using
    integrable_weighted_unnormalizedFourier_mul_of_global f s hf φ

/-- **Microlocal cutoff stability.** If `f ∈ L²(E)` has `unnormalizedFourierLp E ℂ f = 0` a.e.
on an open cone `Γ₁`, and `Γ₂` is an open cone with
`closure ((Γ₂ : Set E) ∩ sphere 0 1) ⊆ (Γ₁ : Set E)`, then for every real test cutoff `φ` and
`s : ℝ`, `‖unnormalizedFourier (φ • f)‖^2 * (1 + ‖·‖^2)^s` is integrable on `Γ₂`. -/
theorem integrableOn_weighted_unnormalizedFourier_mul_of_ae_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (f : Lp (α := E) ℂ 2 volume) (s : ℝ)
    {Γ₁ Γ₂ : Opens E} (hΓ₁ : Distribution.IsOpenCone Γ₁) (hΓ₂ : Distribution.IsOpenCone Γ₂)
    (hsub : closure ((Γ₂ : Set E) ∩ Metric.sphere 0 1) ⊆ (Γ₁ : Set E))
    (hf : (unnormalizedFourierLp E ℂ f : E → ℂ) =ᵐ[volume.restrict (Γ₁ : Set E)] 0)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    IntegrableOn (fun τ ↦
      ‖unnormalizedFourier (fun x ↦ (φ x : ℂ) • f x) τ‖ ^ 2 * (1 + ‖τ‖ ^ 2) ^ s)
      (Γ₂ : Set E) := by
  obtain ⟨c, hc, hcone_dist⟩ := hΓ₁.exists_cone_norm_sub_ge hΓ₂ hsub
  set c' : ℝ := min c 1
  have hc' : 0 < c' := lt_min hc one_pos
  obtain ⟨M, hM⟩ := exists_nat_ge (max s 0)
  have hMs : s ≤ (M : ℝ) := (le_max_left s 0).trans hM
  let d : ℕ := Module.finrank ℝ E
  set N : ℕ := M + d + 1
  let φS : 𝓢(E, ℂ) :=
    (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp φ.contDiff)
  let ψ : 𝓢(E, ℂ) := SchwartzMap.unnormalizedFourierCLE E ℂ φS
  let g₁ : E → ℂ := ψ
  let g₂ : E → ℂ := unnormalizedFourierLp E ℂ f
  set C₁ : ℝ := 2 ^ (2 * N) * (SchwartzMap.seminorm ℝ 0 0 ψ + SchwartzMap.seminorm ℝ (2 * N) 0 ψ)
  have hC₁ : 0 ≤ C₁ := by positivity
  have hψ_decay : ∀ ζ, (1 + ‖ζ‖) ^ (2 * N) * ‖g₁ ζ‖ ≤ C₁ := by
    intro ζ
    have hpow : (1 + ‖ζ‖) ^ (2 * N) ≤ 2 ^ (2 * N) * (1 + ‖ζ‖ ^ (2 * N)) := by
      calc (1 + ‖ζ‖) ^ (2 * N)
          ≤ 2 ^ (2 * N - 1) * (1 ^ (2 * N) + ‖ζ‖ ^ (2 * N)) :=
            add_pow_le zero_le_one (norm_nonneg ζ) (2 * N)
        _ ≤ 2 ^ (2 * N) * (1 + ‖ζ‖ ^ (2 * N)) := by
            rw [one_pow]
            gcongr
            exacts [one_le_two, Nat.sub_le _ 1]
    have hs0 : ‖g₁ ζ‖ ≤ SchwartzMap.seminorm ℝ 0 0 ψ := by
      simpa using ψ.le_seminorm ℝ 0 0 ζ
    have hsN : ‖ζ‖ ^ (2 * N) * ‖g₁ ζ‖ ≤ SchwartzMap.seminorm ℝ (2 * N) 0 ψ := by
      simpa using ψ.le_seminorm ℝ (2 * N) 0 ζ
    calc (1 + ‖ζ‖) ^ (2 * N) * ‖g₁ ζ‖
        ≤ 2 ^ (2 * N) * (1 + ‖ζ‖ ^ (2 * N)) * ‖g₁ ζ‖ := by gcongr
      _ = 2 ^ (2 * N) * (‖g₁ ζ‖ + ‖ζ‖ ^ (2 * N) * ‖g₁ ζ‖) := by ring
      _ ≤ 2 ^ (2 * N) * (SchwartzMap.seminorm ℝ 0 0 ψ + SchwartzMap.seminorm ℝ (2 * N) 0 ψ) := by
          gcongr
  have hzero_ae : ∀ᵐ η ∂volume, η ∈ (Γ₁ : Set E) → g₂ η = 0 :=
    (ae_restrict_iff' Γ₁.isOpen.measurableSet).1 hf
  have hint_maj : Integrable (fun ζ : E ↦ (1 + ‖ζ‖) ^ (-((2 * N : ℕ) : ℝ))) :=
    integrable_one_add_norm (by dsimp only [d, N]; push_cast; linarith)
  have hint_g₂ : Integrable (fun η ↦ ‖g₂ η‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (unnormalizedFourierLp E ℂ f))).1
      (Lp.memLp (unnormalizedFourierLp E ℂ f))
  set C₂ : ℝ := (2 * Real.pi)⁻¹ ^ d * (C₁ * (c'⁻¹) ^ N) *
    ((1 / 2 : ℝ) * ((∫ ζ : E, (1 + ‖ζ‖) ^ (-((2 * N : ℕ) : ℝ))) + ∫ η, ‖g₂ η‖ ^ 2))
  have hpt : ∀ τ ∈ Γ₂, ‖unnormalizedFourier (fun x ↦ (φ x : ℂ) • f x) τ‖ ≤
      C₂ * (1 + ‖τ‖) ^ (-(N : ℝ)) := by
    intro τ hτ
    rw [unnormalizedFourier_testFunction_mul_eq_integral, Complex.real_smul]
    have hφψ : (fun x ↦ (φ x : ℂ)) = φS := by ext x; rfl
    have htrans : Integrable (fun η ↦ (1 + ‖τ - η‖) ^ (-((2 * N : ℕ) : ℝ))) :=
      ((Measure.measurePreserving_sub_left volume τ).integrable_comp_emb
        (Homeomorph.subLeft τ).measurableEmbedding).2 hint_maj
    have hint_rhs : Integrable (fun η ↦ (C₁ * (c'⁻¹) ^ N * (1 + ‖τ‖) ^ (-(N : ℝ))) *
        ((1 + ‖τ - η‖) ^ (-((2 * N : ℕ) : ℝ)) + ‖g₂ η‖ ^ 2) / 2) :=
      ((htrans.add hint_g₂).const_mul _).div_const 2
    have hbound_ae : ∀ᵐ η ∂volume, ‖g₁ (τ - η) * g₂ η‖ ≤
        (C₁ * (c'⁻¹) ^ N * (1 + ‖τ‖) ^ (-(N : ℝ))) *
          ((1 + ‖τ - η‖) ^ (-((2 * N : ℕ) : ℝ)) + ‖g₂ η‖ ^ 2) / 2 := by
      filter_upwards [hzero_ae] with η hη
      by_cases hηΓ₁ : η ∈ Γ₁
      · rw [hη hηΓ₁, mul_zero, norm_zero]
        positivity
      · have hdist : c' * (1 + ‖τ‖) ≤ 1 + ‖τ - η‖ := by
          have hc1 : c' ≤ 1 := min_le_right c 1
          have hcc : c' * ‖τ‖ ≤ c * ‖τ‖ := mul_le_mul_of_nonneg_right (min_le_left c 1)
            (norm_nonneg τ)
          linarith [hcone_dist τ hτ η hηΓ₁]
        have hg₁_bd : ‖g₁ (τ - η)‖ ≤ C₁ * (1 + ‖τ - η‖) ^ (-((2 * N : ℕ) : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
            le_div_iff₀ (by positivity)]
          rw [mul_comm]
          exact hψ_decay (τ - η)
        have h2N : (1 + ‖τ - η‖) ^ (-((2 * N : ℕ) : ℝ)) * (1 + ‖τ - η‖) ^ (N : ℝ) =
            (1 + ‖τ - η‖) ^ (-(N : ℝ)) := by
          rw [← Real.rpow_add (by positivity)]
          congr 1
          push_cast
          ring
        have hhalf : (1 + ‖τ - η‖) ^ (-(N : ℝ)) * ‖g₂ η‖ ≤
            ((1 + ‖τ - η‖) ^ (-((2 * N : ℕ) : ℝ)) + ‖g₂ η‖ ^ 2) / 2 := by
          have hsq := two_mul_le_add_sq ((1 + ‖τ - η‖) ^ (-(N : ℝ))) ‖g₂ η‖
          have hpow2 : ((1 + ‖τ - η‖) ^ (-(N : ℝ))) ^ 2 =
              (1 + ‖τ - η‖) ^ (-((2 * N : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
            congr 1
            push_cast
            ring
          linarith
        have hone_le :
            (1 : ℝ) ≤ (c'⁻¹) ^ N * (1 + ‖τ - η‖) ^ (N : ℝ) * (1 + ‖τ‖) ^ (-(N : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_natCast, Real.rpow_natCast,
            ← inv_pow, ← mul_pow, ← mul_pow]
          refine one_le_pow₀ ?_
          rw [← div_eq_mul_inv, mul_comm c'⁻¹, ← div_eq_mul_inv, div_div,
            one_le_div (by positivity)]
          exact hdist
        have hsplit : (1 + ‖τ - η‖) ^ (-((2 * N : ℕ) : ℝ)) ≤
            (c'⁻¹) ^ N * (1 + ‖τ‖) ^ (-(N : ℝ)) * (1 + ‖τ - η‖) ^ (-(N : ℝ)) := by
          calc (1 + ‖τ - η‖) ^ (-((2 * N : ℕ) : ℝ))
              = 1 * (1 + ‖τ - η‖) ^ (-((2 * N : ℕ) : ℝ)) := (one_mul _).symm
            _ ≤ ((c'⁻¹) ^ N * (1 + ‖τ - η‖) ^ (N : ℝ) * (1 + ‖τ‖) ^ (-(N : ℝ))) *
                  (1 + ‖τ - η‖) ^ (-((2 * N : ℕ) : ℝ)) := by gcongr
            _ = (c'⁻¹) ^ N * (1 + ‖τ‖) ^ (-(N : ℝ)) *
                  ((1 + ‖τ - η‖) ^ (-((2 * N : ℕ) : ℝ)) * (1 + ‖τ - η‖) ^ (N : ℝ)) := by ring
            _ = (c'⁻¹) ^ N * (1 + ‖τ‖) ^ (-(N : ℝ)) * (1 + ‖τ - η‖) ^ (-(N : ℝ)) := by
                rw [h2N]
        calc ‖g₁ (τ - η) * g₂ η‖
            = ‖g₁ (τ - η)‖ * ‖g₂ η‖ := norm_mul _ _
          _ ≤ (C₁ * (1 + ‖τ - η‖) ^ (-((2 * N : ℕ) : ℝ))) * ‖g₂ η‖ := by gcongr
          _ ≤ (C₁ * ((c'⁻¹) ^ N * (1 + ‖τ‖) ^ (-(N : ℝ)) * (1 + ‖τ - η‖) ^ (-(N : ℝ)))) *
                ‖g₂ η‖ := by gcongr
          _ = (C₁ * (c'⁻¹) ^ N * (1 + ‖τ‖) ^ (-(N : ℝ))) *
                ((1 + ‖τ - η‖) ^ (-(N : ℝ)) * ‖g₂ η‖) := by ring
          _ ≤ (C₁ * (c'⁻¹) ^ N * (1 + ‖τ‖) ^ (-(N : ℝ))) *
                (((1 + ‖τ - η‖) ^ (-((2 * N : ℕ) : ℝ)) + ‖g₂ η‖ ^ 2) / 2) := by gcongr
          _ = (C₁ * (c'⁻¹) ^ N * (1 + ‖τ‖) ^ (-(N : ℝ))) *
                ((1 + ‖τ - η‖) ^ (-((2 * N : ℕ) : ℝ)) + ‖g₂ η‖ ^ 2) / 2 := by ring
    have hint_eq : (∫ η, (C₁ * (c'⁻¹) ^ N * (1 + ‖τ‖) ^ (-(N : ℝ))) *
        ((1 + ‖τ - η‖) ^ (-((2 * N : ℕ) : ℝ)) + ‖g₂ η‖ ^ 2) / 2) =
        (C₁ * (c'⁻¹) ^ N * (1 + ‖τ‖) ^ (-(N : ℝ))) *
          ((1 / 2 : ℝ) * ((∫ ζ : E, (1 + ‖ζ‖) ^ (-((2 * N : ℕ) : ℝ))) + ∫ η, ‖g₂ η‖ ^ 2)) := by
      simp_rw [div_eq_mul_inv]
      rw [integral_mul_const, integral_const_mul, integral_add htrans hint_g₂]
      have hsub_eq : (∫ η, (1 + ‖τ - η‖) ^ (-((2 * N : ℕ) : ℝ))) =
          ∫ ζ : E, (1 + ‖ζ‖) ^ (-((2 * N : ℕ) : ℝ)) :=
        integral_sub_left_eq_self (fun ζ ↦ (1 + ‖ζ‖) ^ (-((2 * N : ℕ) : ℝ))) volume τ
      rw [hsub_eq]
      ring
    have hnorm_int : ‖∫ η, unnormalizedFourier (fun x ↦ (φ x : ℂ)) (τ - η) •
        unnormalizedFourierLp E ℂ f η‖ ≤
        (C₁ * (c'⁻¹) ^ N * (1 + ‖τ‖) ^ (-(N : ℝ))) *
          ((1 / 2 : ℝ) * ((∫ ζ : E, (1 + ‖ζ‖) ^ (-((2 * N : ℕ) : ℝ))) + ∫ η, ‖g₂ η‖ ^ 2)) := by
      have hsub_fun : (fun η ↦ unnormalizedFourier (fun x ↦ (φ x : ℂ)) (τ - η) •
          unnormalizedFourierLp E ℂ f η) = fun η ↦ g₁ (τ - η) * g₂ η := by
        ext η
        rw [hφψ, ← SchwartzMap.coeFn_unnormalizedFourierCLE, smul_eq_mul]
      rw [hsub_fun, ← hint_eq]
      exact norm_integral_le_of_norm_le hint_rhs hbound_ae
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (inv_nonneg.2 Real.two_pi_pos.le) _)]
    calc (2 * Real.pi)⁻¹ ^ d *
          ‖∫ η, unnormalizedFourier (fun x ↦ (φ x : ℂ)) (τ - η) •
            unnormalizedFourierLp E ℂ f η‖
        ≤ (2 * Real.pi)⁻¹ ^ d *
            ((C₁ * (c'⁻¹) ^ N * (1 + ‖τ‖) ^ (-(N : ℝ))) *
              ((1 / 2 : ℝ) * ((∫ ζ : E, (1 + ‖ζ‖) ^ (-((2 * N : ℕ) : ℝ))) +
                ∫ η, ‖g₂ η‖ ^ 2))) := by gcongr
      _ = C₂ * (1 + ‖τ‖) ^ (-(N : ℝ)) := by simp only [C₂, d]; ring
  have hint_dom : Integrable (fun τ : E ↦ (1 + ‖τ‖) ^ (-((2 * (d + 1) : ℕ) : ℝ))) :=
    integrable_one_add_norm (by dsimp only [d]; push_cast; linarith)
  have haesm : AEStronglyMeasurable (fun τ ↦
      ‖unnormalizedFourier (fun x ↦ (φ x : ℂ) • f x) τ‖ ^ 2 * (1 + ‖τ‖ ^ 2) ^ s)
      (volume.restrict (Γ₂ : Set E)) := by
    have hcF : Continuous (unnormalizedFourier (fun x ↦ (φ x : ℂ) • f x)) := by
      rw [show unnormalizedFourier (fun x ↦ (φ x : ℂ) • f x) =
          fun τ ↦ 𝓕 (fun x ↦ (φ x : ℂ) • f x) ((2 * Real.pi)⁻¹ • τ) from
        funext (unnormalizedFourier_eq_fourier _)]
      exact (continuous_fourier_any _).comp (continuous_const_smul _)
    exact ((hcF.norm.pow 2).mul (continuous_one_add_norm_sq_rpow s)).aestronglyMeasurable
  refine (hint_dom.integrableOn.const_mul (C₂ ^ 2)).mono' haesm
    ((ae_restrict_iff' Γ₂.isOpen.measurableSet).2 (.of_forall fun τ hτ ↦ ?_))
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : ‖unnormalizedFourier (fun x ↦ (φ x : ℂ) • f x) τ‖ ^ 2 ≤
      (C₂ * (1 + ‖τ‖) ^ (-(N : ℝ))) ^ 2 := by
    gcongr
    exact hpt τ hτ
  have h2 : (1 + ‖τ‖ ^ 2) ^ s ≤ (1 + ‖τ‖) ^ ((2 * M : ℕ) : ℝ) := by
    calc (1 + ‖τ‖ ^ 2) ^ s
        ≤ (1 + ‖τ‖ ^ 2) ^ (M : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖τ‖]) hMs
      _ = (1 + ‖τ‖ ^ 2) ^ M := Real.rpow_natCast _ M
      _ ≤ ((1 + ‖τ‖) ^ 2) ^ M :=
          pow_le_pow_left₀ (by positivity) (by rw [add_sq]; linarith [norm_nonneg τ]) M
      _ = (1 + ‖τ‖) ^ (2 * M) := by rw [← pow_mul, mul_comm]
      _ = (1 + ‖τ‖) ^ ((2 * M : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
  have hexp : (1 + ‖τ‖) ^ (-(N : ℝ)) * (1 + ‖τ‖) ^ (-(N : ℝ)) *
      (1 + ‖τ‖) ^ ((2 * M : ℕ) : ℝ) = (1 + ‖τ‖) ^ (-((2 * (d + 1) : ℕ) : ℝ)) := by
    rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
    congr 1
    simp only [N]
    push_cast
    ring
  calc ‖unnormalizedFourier (fun x ↦ (φ x : ℂ) • f x) τ‖ ^ 2 * (1 + ‖τ‖ ^ 2) ^ s
      ≤ (C₂ * (1 + ‖τ‖) ^ (-(N : ℝ))) ^ 2 * (1 + ‖τ‖) ^ ((2 * M : ℕ) : ℝ) := by gcongr
    _ = C₂ ^ 2 * ((1 + ‖τ‖) ^ (-(N : ℝ)) * (1 + ‖τ‖) ^ (-(N : ℝ)) *
          (1 + ‖τ‖) ^ ((2 * M : ℕ) : ℝ)) := by ring
    _ = C₂ ^ 2 * (1 + ‖τ‖) ^ (-((2 * (d + 1) : ℕ) : ℝ)) := by rw [hexp]

/-- Euclidean angular-frequency microlocal cutoff stability (`s : ℝ`). -/
theorem integrableOn_weighted_angularFourierEuclidean_mul_of_ae_zero {n : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (s : ℝ)
    {Γ₁ Γ₂ : Opens (EuclideanSpace ℝ (Fin n))}
    (hΓ₁ : Distribution.IsOpenCone Γ₁) (hΓ₂ : Distribution.IsOpenCone Γ₂)
    (hsub : closure ((Γ₂ : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1) ⊆
      (Γ₁ : Set (EuclideanSpace ℝ (Fin n))))
    (hf : (unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f :
        EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume.restrict (Γ₁ : Set (EuclideanSpace ℝ (Fin n)))] 0)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    IntegrableOn (fun τ ↦
      ‖angularFourierEuclidean (fun x ↦ (φ x : ℂ) * f x) τ‖ ^ 2 * (1 + ‖τ‖ ^ 2) ^ s)
      (Γ₂ : Set (EuclideanSpace ℝ (Fin n))) := by
  simpa only [angularFourierEuclidean_eq_unnormalizedFourier, smul_eq_mul] using
    integrableOn_weighted_unnormalizedFourier_mul_of_ae_zero f s hΓ₁ hΓ₂ hsub hf φ

end MeasureTheory

namespace Distribution

/-! ### Real-Cutoff and Angular-Frequency Equivalence for `Distribution.IsMicrolocallySobolevAt` -/

private theorem exists_subcone_closure_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Γ₁ : Opens E} (hΓ₁ : IsOpenCone Γ₁) {ξ₀ : E} (hξ₀ : ξ₀ ∈ Γ₁) :
    ∃ Γ₂ : Opens E, IsOpenCone Γ₂ ∧ ξ₀ ∈ Γ₂ ∧
      closure ((Γ₂ : Set E) ∩ Metric.sphere 0 1) ⊆ (Γ₁ : Set E) := by
  rcases eq_or_ne ξ₀ 0 with rfl | hξ₀_ne
  · have htop : (Γ₁ : Set E) = Set.univ := by
      refine Set.eq_univ_iff_forall.2 fun x ↦ ?_
      rcases eq_or_ne x 0 with rfl | hx0
      · exact hξ₀
      · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Γ₁.isOpen 0 hξ₀
        let t : ℝ := ε / (2 * ‖x‖)
        have ht : 0 < t := div_pos hε (mul_pos two_pos (norm_pos_iff.2 hx0))
        have htx_mem : t • x ∈ Γ₁ := by
          refine hball ?_
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
          calc (ε / (2 * ‖x‖)) * ‖x‖ = ε / 2 := by
                field_simp [(norm_pos_iff.2 hx0).ne']
            _ < ε := half_lt_self hε
        have hback := hΓ₁.smul_mem (inv_pos.2 ht) htx_mem
        rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at hback
    exact ⟨⊤, isOpenCone_top, trivial, htop ▸ subset_univ _⟩
  · have hr0 : 0 < ‖ξ₀‖ := norm_pos_iff.2 hξ₀_ne
    let u₀ : E := ‖ξ₀‖⁻¹ • ξ₀
    have hu₀_mem : u₀ ∈ Γ₁ := hΓ₁.smul_mem (inv_pos.2 hr0) hξ₀
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.1 Γ₁.isOpen u₀ hu₀_mem
    let δ : ℝ := δ₁ / 2
    have hδ : 0 < δ := half_pos hδ₁
    let S₂ : Set E := {η : E | η ≠ 0 ∧ ‖‖η‖⁻¹ • η - u₀‖ < δ}
    have hS₂_open : IsOpen S₂ := by
      have h0_open : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
      have hcont : ContinuousOn (fun η : E ↦ ‖‖η‖⁻¹ • η - u₀‖) ({0}ᶜ : Set E) :=
        (((continuous_norm.continuousOn.inv₀ (fun _ h ↦ norm_ne_zero_iff.2 h)).smul
          continuousOn_id).sub continuousOn_const).norm
      have heq : S₂ = ({0}ᶜ : Set E) ∩
          (({0}ᶜ : Set E) ∩ (fun η : E ↦ ‖‖η‖⁻¹ • η - u₀‖) ⁻¹' Set.Iio δ) := by
        ext η
        simp [S₂]
      rw [heq]
      exact h0_open.inter (hcont.isOpen_inter_preimage h0_open isOpen_Iio)
    let Γ₂ : Opens E := ⟨S₂, hS₂_open⟩
    refine ⟨Γ₂, fun t ht η hη ↦ ?_, ⟨hξ₀_ne, ?_⟩, ?_⟩
    · refine ⟨smul_ne_zero ht.ne' hη.1, ?_⟩
      have hscale : ‖t • η‖⁻¹ • (t • η) = ‖η‖⁻¹ • η := by
        rw [norm_smul, Real.norm_of_nonneg ht.le, mul_inv, smul_smul]
        congr 1
        rw [mul_right_comm, inv_mul_cancel₀ ht.ne', one_mul]
      rw [hscale]
      exact hη.2
    · change ‖u₀ - u₀‖ < δ
      simpa using hδ
    · have hsub_cb : (Γ₂ : Set E) ∩ Metric.sphere 0 1 ⊆ Metric.closedBall u₀ δ := by
        rintro η ⟨⟨_, hdist⟩, hs⟩
        rw [Metric.mem_sphere, dist_zero_right] at hs
        rw [Metric.mem_closedBall, dist_eq_norm]
        simpa [hs] using hdist.le
      exact (closure_minimal hsub_cb isClosed_closedBall).trans
        ((Metric.closedBall_subset_ball (half_lt_self hδ₁)).trans hball₁)

private theorem fourier_schwartz_mul_eq_integral_fourier {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ψ : 𝓢(E, ℂ)) {g : E → ℂ} (hg : Integrable g) (η : E) :
    𝓕 (fun x ↦ ψ x * g x) η = ∫ ζ : E, 𝓕 (ψ : E → ℂ) (η - ζ) * 𝓕 g ζ := by
  let ψhat : 𝓢(E, ℂ) := FourierTransform.fourierCLM ℂ 𝓢(E, ℂ) ψ
  have hψhat_apply : ∀ ζ : E, ψhat ζ = 𝓕 (ψ : E → ℂ) ζ := fun ζ ↦ by
    change (𝓕 ψ : 𝓢(E, ℂ)) ζ = _
    rw [SchwartzMap.fourier_coe]
  have hψ_inv : ∀ x : E, ψ x = ∫ ζ : E,
      Complex.exp ((2 * Real.pi * ⟪x, η - ζ⟫_ℝ : ℝ) * Complex.I) * ψhat (η - ζ) := fun x ↦ by
    have hinv : (𝓕⁻ ψhat) x = ψ x := by
      change (𝓕⁻ (𝓕 ψ : 𝓢(E, ℂ))) x = ψ x
      rw [FourierTransform.fourierInv_fourier_eq]
    rw [← hinv, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    have hsub := integral_sub_left_eq_self (fun u : E ↦
      Complex.exp ((2 * Real.pi * ⟪u, x⟫_ℝ : ℝ) * Complex.I) • ψhat u) volume η
    rw [← hsub]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    dsimp only
    rw [smul_eq_mul, real_inner_comm (η - ζ) x]
  let F : E → E → ℂ := fun x ζ ↦
    Complex.exp ((-2 * Real.pi * ⟪x, ζ⟫_ℝ : ℝ) * Complex.I) * g x * ψhat (η - ζ)
  have hF_aesm : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) := by
    have hexp : Continuous fun p : E × E ↦
        Complex.exp ((-2 * Real.pi * ⟪p.1, p.2⟫_ℝ : ℝ) * Complex.I) := by fun_prop
    have hψc : Continuous fun p : E × E ↦ ψhat (η - p.2) :=
      ψhat.continuous.comp (continuous_const.sub continuous_snd)
    exact ((hexp.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_fst).mul
      hψc.aestronglyMeasurable)
  have hF_int : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hψ_sub_int : Integrable fun ζ : E ↦ ‖ψhat (η - ζ)‖ :=
      ((Measure.measurePreserving_sub_left volume η).integrable_comp_emb
        (Homeomorph.subLeft η).measurableEmbedding).2 ψhat.integrable.norm
    refine (hg.norm.smul_prod hψ_sub_int).mono' hF_aesm (.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, F, smul_eq_mul]
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  calc 𝓕 (fun x ↦ ψ x * g x) η
      = ∫ x : E, Complex.exp ((-2 * Real.pi * ⟪x, η⟫_ℝ : ℝ) * Complex.I) * (ψ x * g x) := by
          rw [Real.fourier_eq']
          rfl
    _ = ∫ x : E, ∫ ζ : E, F x ζ := by
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          dsimp only
          have h1 : Complex.exp ((-2 * Real.pi * ⟪x, η⟫_ℝ : ℝ) * Complex.I) * (ψ x * g x) =
              (Complex.exp ((-2 * Real.pi * ⟪x, η⟫_ℝ : ℝ) * Complex.I) * g x) * ψ x := by ring
          rw [h1, hψ_inv x, ← integral_const_mul]
          refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
          dsimp only [F]
          have hexp : Complex.exp ((-2 * Real.pi * ⟪x, η⟫_ℝ : ℝ) * Complex.I) *
              Complex.exp ((2 * Real.pi * ⟪x, η - ζ⟫_ℝ : ℝ) * Complex.I) =
              Complex.exp ((-2 * Real.pi * ⟪x, ζ⟫_ℝ : ℝ) * Complex.I) := by
            rw [← Complex.exp_add]
            congr 1
            rw [← add_mul, ← Complex.ofReal_add, inner_sub_right]
            congr 2
            ring
          calc Complex.exp ((-2 * Real.pi * ⟪x, η⟫_ℝ : ℝ) * Complex.I) * g x *
                (Complex.exp ((2 * Real.pi * ⟪x, η - ζ⟫_ℝ : ℝ) * Complex.I) * ψhat (η - ζ))
              = (Complex.exp ((-2 * Real.pi * ⟪x, η⟫_ℝ : ℝ) * Complex.I) *
                  Complex.exp ((2 * Real.pi * ⟪x, η - ζ⟫_ℝ : ℝ) * Complex.I)) *
                  g x * ψhat (η - ζ) := by ring
            _ = _ := by rw [hexp]
    _ = ∫ ζ : E, ∫ x : E, F x ζ := integral_integral_swap hF_int
    _ = ∫ ζ : E, 𝓕 (ψ : E → ℂ) (η - ζ) * 𝓕 g ζ := by
          refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
          dsimp only [F]
          rw [integral_mul_const, hψhat_apply, Real.fourier_eq', Real.fourier_eq', mul_comm]
          simp_rw [smul_eq_mul]

/-- Equivalence between `TauCeti`'s distributional `Distribution.IsMicrolocallySobolevAt` on
`Distribution.ofFun (⊤ : Opens E) f volume ⊤` and Hörmander's real-cutoff weighted
`unnormalizedFourier` integrability condition, for any locally integrable `f : E → ℂ` and any
`s : ℝ`. -/
theorem isMicrolocallySobolevAt_ofFun_iff_real_cutoff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℂ} (hf : LocallyIntegrable f volume) (x₀ ξ₀ : E) (s : ℝ) :
    (ofFun (⊤ : Opens E) f volume ⊤).IsMicrolocallySobolevAt s x₀ ξ₀ ↔
      ∃ φ : 𝓓((⊤ : Opens E), ℝ), (∀ᶠ x in 𝓝 x₀, φ x = 1) ∧
        ∃ Γ : Opens E, IsOpenCone Γ ∧ ξ₀ ∈ Γ ∧
          IntegrableOn (fun η ↦
            ‖unnormalizedFourier (fun x ↦ (φ x : ℂ) • f x) η‖ ^ 2 * (1 + ‖η‖ ^ 2) ^ s)
            (Γ : Set E) := by
  constructor
  · intro h
    classical
    rw [isMicrolocallySobolevAt_iff] at h
    rcases h with ⟨φ₁, hφ₁_ne, Γ₁_set, hΓ₁_open, hξ₀, hΓ₁_cone, hmem⟩
    let Γ₁ : Opens E := ⟨Γ₁_set, hΓ₁_open⟩
    have hΓ₁ : IsOpenCone Γ₁ := fun _ ht _ hη ↦ hΓ₁_cone _ ht _ hη
    obtain ⟨Γ₂, hΓ₂, hξ₀_Γ₂, hsub⟩ := exists_subcone_closure_subset hΓ₁ hξ₀
    have hnhds_ne : ∀ᶠ x in 𝓝 x₀, φ₁ x ≠ 0 :=
      φ₁.continuous.continuousAt.eventually_ne hφ₁_ne
    obtain ⟨r, hr, hr_ne⟩ := Metric.eventually_nhds_iff_ball.1 hnhds_ne
    obtain ⟨φ₀, _, hφ₀_one, hφ₀_supp⟩ := exists_contDiff_cutoff_ball x₀ r hr
    have hφ₀_nhds : ∀ᶠ x in 𝓝 x₀, φ₀ x = 1 :=
      eventually_of_mem (Metric.ball_mem_nhds x₀ (half_pos hr)) hφ₀_one
    let ψ_fun : E → ℂ := fun x ↦ if x ∈ Metric.ball x₀ r then (φ₀ x : ℂ) * (φ₁ x)⁻¹ else 0
    have hψ_cd : ContDiff ℝ ∞ ψ_fun := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx : x ∈ Metric.ball x₀ r
      · have hmul : ContDiffOn ℝ ∞ (fun y : E ↦ (φ₀ y : ℂ) * (φ₁ y)⁻¹) (Metric.ball x₀ r) :=
          (Complex.ofRealCLM.contDiff.comp φ₀.contDiff).contDiffOn.mul
            (φ₁.contDiff.contDiffOn.inv (fun y hy ↦ hr_ne y hy))
        have hloc : ψ_fun =ᶠ[𝓝 x] fun y : E ↦ (φ₀ y : ℂ) * (φ₁ y)⁻¹ :=
          eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun y hy ↦ by
            dsimp only [ψ_fun]
            split_ifs
            rfl
        exact (hmul.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).congr_of_eventuallyEq hloc
      · have hx_not : x ∉ tsupport (φ₀ : E → ℝ) := fun hm ↦ hx (hφ₀_supp hm)
        have hloc : ψ_fun =ᶠ[𝓝 x] 0 := by
          refine eventually_of_mem ((isClosed_tsupport (φ₀ : E → ℝ)).isOpen_compl.mem_nhds hx_not)
            fun y hy ↦ ?_
          have hφ₀_y : φ₀ y = 0 := image_eq_zero_of_notMem_tsupport hy
          simp [ψ_fun, hφ₀_y]
        exact contDiffAt_const.congr_of_eventuallyEq hloc
    have hψ_supp : HasCompactSupport ψ_fun := by
      refine HasCompactSupport.of_support_subset_isCompact φ₀.hasCompactSupport fun x hx ↦ ?_
      rw [Function.mem_support] at hx
      by_contra hnot
      have hφ₀_x : φ₀ x = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact hx (by simp [ψ_fun, hφ₀_x])
    let ψS : 𝓢(E, ℂ) := hψ_supp.toSchwartzMap hψ_cd
    let g : E → ℂ := fun x ↦ φ₁ x * f x
    have hg_int : Integrable g := by
      simpa only [g, smul_eq_mul] using
        hf.integrable_smul_left_of_hasCompactSupport φ₁.continuous φ₁.hasCompactSupport
    have hprod_eq : (fun x ↦ ψS x * g x) = fun x ↦ (φ₀ x : ℂ) • f x := by
      ext x
      change ψ_fun x * (φ₁ x * f x) = (φ₀ x : ℂ) • f x
      rw [smul_eq_mul]
      by_cases hxb : x ∈ Metric.ball x₀ r
      · dsimp only [ψ_fun]
        split_ifs
        rw [mul_assoc, ← mul_assoc (φ₁ x)⁻¹, inv_mul_cancel₀ (hr_ne x hxb), one_mul]
      · have hφ₀_x : φ₀ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxb (hφ₀_supp hm)
        dsimp only [ψ_fun]
        split_ifs
        rw [hφ₀_x, Complex.ofReal_zero, zero_mul, zero_mul]
    have hlf : ∀ η, (ofFun (⊤ : Opens E) f volume ⊤).localFourier φ₁ η = 𝓕 g η :=
      fun η ↦ localFourier_ofFun (hf.locallyIntegrableOn _) φ₁ η
    have hmem_F : MemLp (fun η ↦ (1 + ‖η‖ ^ 2) ^ (s / 2) • 𝓕 g η) 2
        (volume.restrict (Γ₁ : Set E)) :=
      hmem.ae_eq (.of_forall fun η ↦ by rw [hlf η])
    let ψhat : 𝓢(E, ℂ) := FourierTransform.fourierCLM ℂ 𝓢(E, ℂ) ψS
    let h_in : E → ℂ := (Γ₁ : Set E).indicator (𝓕 g)
    let h_out : E → ℂ := (Γ₁ : Set E)ᶜ.indicator (𝓕 g)
    have hh_in_aesm : AEStronglyMeasurable h_in volume :=
      (continuous_fourier_any g).aestronglyMeasurable.indicator Γ₁.isOpen.measurableSet
    have hh_in_int : Integrable (fun ζ ↦ ‖h_in ζ‖ ^ 2 * (1 + ‖ζ‖ ^ 2) ^ s) := by
      have haesm_sq : AEStronglyMeasurable (fun ζ ↦ ‖h_in ζ‖ ^ 2 * (1 + ‖ζ‖ ^ 2) ^ s) volume :=
        (hh_in_aesm.norm.pow 2).mul (continuous_one_add_norm_sq_rpow s).aestronglyMeasurable
      have hres_int : Integrable (fun ζ ↦ ‖𝓕 g ζ‖ ^ 2 * (1 + ‖ζ‖ ^ 2) ^ s)
          (volume.restrict (Γ₁ : Set E)) := by
        have hsq := (memLp_two_iff_integrable_sq_norm hmem_F.aestronglyMeasurable).1 hmem_F
        refine hsq.congr (.of_forall fun ζ ↦ ?_)
        dsimp only
        rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
          ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
          div_mul_cancel₀ s two_ne_zero, mul_comm]
      have hint_ind : Integrable ((Γ₁ : Set E).indicator
          (fun ζ ↦ ‖𝓕 g ζ‖ ^ 2 * (1 + ‖ζ‖ ^ 2) ^ s)) volume :=
        (integrable_indicator_iff Γ₁.isOpen.measurableSet).2 hres_int
      refine hint_ind.congr (.of_forall fun ζ ↦ ?_)
      by_cases hζ : ζ ∈ (Γ₁ : Set E) <;> simp [h_in, hζ]
    have hI_in_lt : (∫⁻ η : E, (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (s / 2)) *
        ‖∫ ζ : E, ψhat (η - ζ) * h_in ζ‖ₑ) ^ 2) < ⊤ :=
      lintegral_weighted_fourier_lconvolution_sq_lt_top ψhat hh_in_aesm s hh_in_int
    let I_in : E → ℂ := fun η ↦ ∫ ζ : E, ψhat (η - ζ) * h_in ζ
    let I_out : E → ℂ := fun η ↦ ∫ ζ : E, ψhat (η - ζ) * h_out ζ
    have hsplit_eq : ∀ η : E, 𝓕 (fun x ↦ (φ₀ x : ℂ) • f x) η = I_in η + I_out η := by
      intro η
      rw [← hprod_eq, fourier_schwartz_mul_eq_integral_fourier ψS hg_int η]
      have hψ_bd : Integrable (fun ζ : E ↦ ψhat (η - ζ)) :=
        ((Measure.measurePreserving_sub_left volume η).integrable_comp_emb
          (Homeomorph.subLeft η).measurableEmbedding).2 ψhat.integrable
      let Mg : ℝ := ∫ x : E, ‖g x‖
      have hbd_Fg : ∀ ζ : E, ‖𝓕 g ζ‖ ≤ Mg := fun ζ ↦ Real.norm_fourier_le_integral_norm g ζ
      have hi1 : Integrable (fun ζ : E ↦ ψhat (η - ζ) * h_in ζ) := by
        refine (hψ_bd.norm.mul_const Mg).mono'
          ((ψhat.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
            hh_in_aesm) (.of_forall fun ζ ↦ ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        by_cases hζ : ζ ∈ (Γ₁ : Set E)
        · simpa [h_in, hζ] using hbd_Fg ζ
        · dsimp only [h_in]
          rw [Set.indicator_of_notMem hζ, norm_zero]
          exact integral_nonneg fun _ ↦ norm_nonneg _
      have hi2 : Integrable (fun ζ : E ↦ ψhat (η - ζ) * h_out ζ) := by
        have hh_out_aesm : AEStronglyMeasurable h_out volume :=
          (continuous_fourier_any g).aestronglyMeasurable.indicator
            Γ₁.isOpen.measurableSet.compl
        refine (hψ_bd.norm.mul_const Mg).mono'
          ((ψhat.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
            hh_out_aesm) (.of_forall fun ζ ↦ ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        by_cases hζ : ζ ∈ (Γ₁ : Set E)ᶜ
        · simpa [h_out, hζ] using hbd_Fg ζ
        · dsimp only [h_out]
          rw [Set.indicator_of_notMem hζ, norm_zero]
          exact integral_nonneg fun _ ↦ norm_nonneg _
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
      change (𝓕 (ψS : E → ℂ) (η - ζ)) * 𝓕 g ζ = ψhat (η - ζ) * h_in ζ + ψhat (η - ζ) * h_out ζ
      have hψhat_eq : ψhat (η - ζ) = 𝓕 (ψS : E → ℂ) (η - ζ) := by
        change (𝓕 ψS : 𝓢(E, ℂ)) (η - ζ) = _
        rw [SchwartzMap.fourier_coe]
      rw [hψhat_eq]
      by_cases hζ : ζ ∈ (Γ₁ : Set E)
      · simp [h_in, h_out, hζ]
      · simp [h_in, h_out, hζ]
    -- Bound `I_out` on `Γ₂`.
    obtain ⟨c, hc, hcone_dist⟩ := hΓ₁.exists_cone_norm_sub_ge hΓ₂ hsub
    set c' : ℝ := min c 1
    have hc' : 0 < c' := lt_min hc one_pos
    obtain ⟨M, hM⟩ := exists_nat_ge (max s 0)
    have hMs : s ≤ (M : ℝ) := (le_max_left s 0).trans hM
    let d : ℕ := Module.finrank ℝ E
    set N : ℕ := M + d + 1
    obtain ⟨C₁_raw, hC₁_bd⟩ :=
      TauCeti.exists_one_add_norm_pow_mul_norm_fourier_le hψ_cd hψ_supp (2 * N)
    let C₁ : ℝ := max C₁_raw 0
    have hC₁ : 0 ≤ C₁ := le_max_right _ _
    have hψ_dec : ∀ v : E, (1 + ‖v‖) ^ (2 * N) * ‖ψhat v‖ ≤ C₁ := fun v ↦ by
      have h1 : ψhat v = 𝓕 (ψS : E → ℂ) v := by
        change (𝓕 ψS : 𝓢(E, ℂ)) v = _
        rw [SchwartzMap.fourier_coe]
      rw [h1]
      exact (hC₁_bd v).trans (le_max_left _ _)
    let Mg : ℝ := ∫ x : E, ‖g x‖
    have hMg : 0 ≤ Mg := integral_nonneg fun _ ↦ norm_nonneg _
    have hint_N : Integrable (fun u : E ↦ (1 + ‖u‖) ^ (-(N : ℝ))) :=
      integrable_one_add_norm (by dsimp only [d, N]; push_cast; linarith)
    let C₂ : ℝ := C₁ * (c'⁻¹) ^ N * Mg * ∫ u : E, (1 + ‖u‖) ^ (-(N : ℝ))
    have hI_out_pt : ∀ η ∈ Γ₂, ‖I_out η‖ ≤ C₂ * (1 + ‖η‖) ^ (-(N : ℝ)) := by
      intro η hη
      have htrans : Integrable (fun ζ : E ↦ (1 + ‖η - ζ‖) ^ (-(N : ℝ))) :=
        ((Measure.measurePreserving_sub_left volume η).integrable_comp_emb
          (Homeomorph.subLeft η).measurableEmbedding).2 hint_N
      have hint_rhs : Integrable (fun ζ : E ↦
          C₁ * (c'⁻¹) ^ N * Mg * (1 + ‖η‖) ^ (-(N : ℝ)) * (1 + ‖η - ζ‖) ^ (-(N : ℝ))) :=
        htrans.const_mul _
      have hbd_ζ : ∀ᵐ ζ ∂volume, ‖ψhat (η - ζ) * h_out ζ‖ ≤
          C₁ * (c'⁻¹) ^ N * Mg * (1 + ‖η‖) ^ (-(N : ℝ)) * (1 + ‖η - ζ‖) ^ (-(N : ℝ)) := by
        refine .of_forall fun ζ ↦ ?_
        by_cases hζΓ₁ : ζ ∈ Γ₁
        · have hz : h_out ζ = 0 := Set.indicator_of_notMem (by simp [hζΓ₁]) _
          rw [hz, mul_zero, norm_zero]
          have hIu : 0 ≤ (1 + ‖η - ζ‖) ^ (-(N : ℝ)) := by positivity
          positivity
        · have hdist : c' * (1 + ‖η‖) ≤ 1 + ‖η - ζ‖ := by
            have hc1 : c' ≤ 1 := min_le_right c 1
            have hcc : c' * ‖η‖ ≤ c * ‖η‖ := mul_le_mul_of_nonneg_right (min_le_left c 1)
              (norm_nonneg η)
            linarith [hcone_dist η hη ζ hζΓ₁]
          have hψ_v : ‖ψhat (η - ζ)‖ ≤ C₁ * (1 + ‖η - ζ‖) ^ (-((2 * N : ℕ) : ℝ)) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
              le_div_iff₀ (by positivity), mul_comm]
            exact hψ_dec (η - ζ)
          have h2N : (1 + ‖η - ζ‖) ^ (-((2 * N : ℕ) : ℝ)) * (1 + ‖η - ζ‖) ^ (N : ℝ) =
              (1 + ‖η - ζ‖) ^ (-(N : ℝ)) := by
            rw [← Real.rpow_add (by positivity)]
            congr 1; push_cast; ring
          have hone_le :
              (1 : ℝ) ≤ (c'⁻¹) ^ N * (1 + ‖η - ζ‖) ^ (N : ℝ) * (1 + ‖η‖) ^ (-(N : ℝ)) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_natCast, Real.rpow_natCast,
              ← inv_pow, ← mul_pow, ← mul_pow]
            refine one_le_pow₀ ?_
            rw [← div_eq_mul_inv, mul_comm c'⁻¹, ← div_eq_mul_inv, div_div,
              one_le_div (by positivity)]
            exact hdist
          have hsplit : (1 + ‖η - ζ‖) ^ (-((2 * N : ℕ) : ℝ)) ≤
              (c'⁻¹) ^ N * (1 + ‖η‖) ^ (-(N : ℝ)) * (1 + ‖η - ζ‖) ^ (-(N : ℝ)) := by
            calc (1 + ‖η - ζ‖) ^ (-((2 * N : ℕ) : ℝ))
                = 1 * (1 + ‖η - ζ‖) ^ (-((2 * N : ℕ) : ℝ)) := (one_mul _).symm
              _ ≤ ((c'⁻¹) ^ N * (1 + ‖η - ζ‖) ^ (N : ℝ) * (1 + ‖η‖) ^ (-(N : ℝ))) *
                    (1 + ‖η - ζ‖) ^ (-((2 * N : ℕ) : ℝ)) := by gcongr
              _ = (c'⁻¹) ^ N * (1 + ‖η‖) ^ (-(N : ℝ)) *
                    ((1 + ‖η - ζ‖) ^ (-((2 * N : ℕ) : ℝ)) * (1 + ‖η - ζ‖) ^ (N : ℝ)) := by ring
              _ = (c'⁻¹) ^ N * (1 + ‖η‖) ^ (-(N : ℝ)) * (1 + ‖η - ζ‖) ^ (-(N : ℝ)) := by
                  rw [h2N]
          have hgo : ‖h_out ζ‖ ≤ Mg := by
            have hz : h_out ζ = 𝓕 g ζ := Set.indicator_of_mem (by simp [hζΓ₁]) _
            rw [hz]
            exact Real.norm_fourier_le_integral_norm g ζ
          rw [norm_mul]
          calc ‖ψhat (η - ζ)‖ * ‖h_out ζ‖
              ≤ (C₁ * (1 + ‖η - ζ‖) ^ (-((2 * N : ℕ) : ℝ))) * Mg :=
                  mul_le_mul hψ_v hgo (norm_nonneg _) (by positivity)
            _ ≤ (C₁ * ((c'⁻¹) ^ N * (1 + ‖η‖) ^ (-(N : ℝ)) *
                  (1 + ‖η - ζ‖) ^ (-(N : ℝ)))) * Mg := by gcongr
            _ = C₁ * (c'⁻¹) ^ N * Mg * (1 + ‖η‖) ^ (-(N : ℝ)) *
                  (1 + ‖η - ζ‖) ^ (-(N : ℝ)) := by ring
      calc ‖I_out η‖
          ≤ ∫ ζ : E, C₁ * (c'⁻¹) ^ N * Mg * (1 + ‖η‖) ^ (-(N : ℝ)) *
              (1 + ‖η - ζ‖) ^ (-(N : ℝ)) := norm_integral_le_of_norm_le hint_rhs hbd_ζ
        _ = C₁ * (c'⁻¹) ^ N * Mg * (1 + ‖η‖) ^ (-(N : ℝ)) *
              ∫ ζ : E, (1 + ‖η - ζ‖) ^ (-(N : ℝ)) := integral_const_mul _ _
        _ = C₂ * (1 + ‖η‖) ^ (-(N : ℝ)) := by
              rw [integral_sub_left_eq_self (fun u : E ↦ (1 + ‖u‖) ^ (-(N : ℝ))) volume η]
              dsimp only [C₂]; ring
    have hint_dom_out : Integrable (fun η : E ↦ (1 + ‖η‖) ^ (-((2 * (d + 1) : ℕ) : ℝ))) :=
      integrable_one_add_norm (by dsimp only [d]; push_cast; linarith)
    have hI_out_lt : (∫⁻ η in (Γ₂ : Set E), (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (s / 2)) *
        ‖I_out η‖ₑ) ^ 2) < ⊤ := by
      have hle_e : ∀ η ∈ Γ₂, (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (s / 2)) * ‖I_out η‖ₑ) ^ 2 ≤
          ENNReal.ofReal (C₂ ^ 2 * (1 + ‖η‖) ^ (-((2 * (d + 1) : ℕ) : ℝ))) := by
        intro η hη
        rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (by positivity), Nat.cast_ofNat, div_mul_cancel₀ s two_ne_zero,
          ← ofReal_norm (I_out η), ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : ‖I_out η‖ ^ 2 ≤ (C₂ * (1 + ‖η‖) ^ (-(N : ℝ))) ^ 2 := by
          gcongr; exact hI_out_pt η hη
        have h2 : (1 + ‖η‖ ^ 2) ^ s ≤ (1 + ‖η‖) ^ ((2 * M : ℕ) : ℝ) := by
          calc (1 + ‖η‖ ^ 2) ^ s
              ≤ (1 + ‖η‖ ^ 2) ^ (M : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖η‖]) hMs
            _ = (1 + ‖η‖ ^ 2) ^ M := Real.rpow_natCast _ M
            _ ≤ ((1 + ‖η‖) ^ 2) ^ M :=
                pow_le_pow_left₀ (by positivity) (by rw [add_sq]; linarith [norm_nonneg η]) M
            _ = (1 + ‖η‖) ^ (2 * M) := by rw [← pow_mul, mul_comm]
            _ = (1 + ‖η‖) ^ ((2 * M : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        have hexp : (1 + ‖η‖) ^ (-(N : ℝ)) * (1 + ‖η‖) ^ (-(N : ℝ)) *
            (1 + ‖η‖) ^ ((2 * M : ℕ) : ℝ) = (1 + ‖η‖) ^ (-((2 * (d + 1) : ℕ) : ℝ)) := by
          rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
          congr 1; simp only [N]; push_cast; ring
        calc (1 + ‖η‖ ^ 2) ^ s * ‖I_out η‖ ^ 2
            ≤ (1 + ‖η‖) ^ ((2 * M : ℕ) : ℝ) * (C₂ * (1 + ‖η‖) ^ (-(N : ℝ))) ^ 2 := by gcongr
          _ = C₂ ^ 2 * ((1 + ‖η‖) ^ (-(N : ℝ)) * (1 + ‖η‖) ^ (-(N : ℝ)) *
                (1 + ‖η‖) ^ ((2 * M : ℕ) : ℝ)) := by ring
          _ = C₂ ^ 2 * (1 + ‖η‖) ^ (-((2 * (d + 1) : ℕ) : ℝ)) := by rw [hexp]
      have hfin : (∫⁻ η in (Γ₂ : Set E),
          ENNReal.ofReal (C₂ ^ 2 * (1 + ‖η‖) ^ (-((2 * (d + 1) : ℕ) : ℝ)))) < ⊤ := by
        have hdom := (hint_dom_out.const_mul (C₂ ^ 2)).integrableOn (s := (Γ₂ : Set E))
        have h2 := hdom.2
        have hcon : (fun η : E ↦
            ENNReal.ofReal (C₂ ^ 2 * (1 + ‖η‖) ^ (-((2 * (d + 1) : ℕ) : ℝ)))) =
            fun η ↦ ‖C₂ ^ 2 * (1 + ‖η‖) ^ (-((2 * (d + 1) : ℕ) : ℝ))‖ₑ := by
          ext η
          rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
        rw [hcon]
        exact h2
      exact (setLIntegral_mono' Γ₂.isOpen.measurableSet hle_e).trans_lt hfin
    have hI_tot : IntegrableOn (fun η ↦
        ‖𝓕 (fun x ↦ (φ₀ x : ℂ) • f x) η‖ ^ 2 * (1 + ‖η‖ ^ 2) ^ s) (Γ₂ : Set E) := by
      have haesm : AEStronglyMeasurable (fun η ↦
          ‖𝓕 (fun x ↦ (φ₀ x : ℂ) • f x) η‖ ^ 2 * (1 + ‖η‖ ^ 2) ^ s)
          (volume.restrict (Γ₂ : Set E)) := by
        have hcF := continuous_fourier_any (fun x ↦ (φ₀ x : ℂ) • f x)
        exact ((hcF.norm.pow 2).mul (continuous_one_add_norm_sq_rpow s)).aestronglyMeasurable
      refine ⟨haesm, ?_⟩
      have hle_tot : ∀ η : E,
          ‖‖𝓕 (fun x ↦ (φ₀ x : ℂ) • f x) η‖ ^ 2 * (1 + ‖η‖ ^ 2) ^ s‖ₑ ≤
            2 * ((ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (s / 2)) * ‖I_in η‖ₑ) ^ 2 +
              (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (s / 2)) * ‖I_out η‖ₑ) ^ 2) := by
        intro η
        have hwt_e : ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ s) =
            ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (s / 2)) ^ 2 := by
          have hr : (1 + ‖η‖ ^ 2) ^ s = ((1 + ‖η‖ ^ 2) ^ (s / 2)) ^ 2 := by
            rw [← Real.rpow_natCast ((1 + ‖η‖ ^ 2) ^ (s / 2)) 2,
              ← Real.rpow_mul (by positivity), Nat.cast_ofNat, div_mul_cancel₀ s two_ne_zero]
          rw [hr, ENNReal.ofReal_pow (by positivity)]
        rw [← ofReal_norm (‖𝓕 (fun x ↦ (φ₀ x : ℂ) • f x) η‖ ^ 2 * (1 + ‖η‖ ^ 2) ^ s),
          Real.norm_of_nonneg (by positivity), hsplit_eq η, ENNReal.ofReal_mul (sq_nonneg _),
          hwt_e]
        have h2e : ENNReal.ofReal (‖I_in η + I_out η‖ ^ 2) ≤
            2 * (ENNReal.ofReal (‖I_in η‖ ^ 2) + ENNReal.ofReal (‖I_out η‖ ^ 2)) := by
          have h2r : ‖I_in η + I_out η‖ ^ 2 ≤ 2 * (‖I_in η‖ ^ 2 + ‖I_out η‖ ^ 2) := by
            have htri : ‖I_in η + I_out η‖ ≤ ‖I_in η‖ + ‖I_out η‖ := norm_add_le _ _
            have hsq1 : ‖I_in η + I_out η‖ ^ 2 ≤ (‖I_in η‖ + ‖I_out η‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
            have hsq2 := two_mul_le_add_sq ‖I_in η‖ ‖I_out η‖
            linarith
          have he := ENNReal.ofReal_le_ofReal h2r
          rwa [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
            ENNReal.ofReal_ofNat] at he
        have he_r1 : (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (s / 2)) * ‖I_in η‖ₑ) ^ 2 =
            ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (s / 2)) ^ 2 * ENNReal.ofReal (‖I_in η‖ ^ 2) := by
          rw [mul_pow, ← ofReal_norm (I_in η), ← ENNReal.ofReal_pow (norm_nonneg _)]
        have he_r2 : (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (s / 2)) * ‖I_out η‖ₑ) ^ 2 =
            ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (s / 2)) ^ 2 * ENNReal.ofReal (‖I_out η‖ ^ 2) := by
          rw [mul_pow, ← ofReal_norm (I_out η), ← ENNReal.ofReal_pow (norm_nonneg _)]
        rw [mul_comm _ (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (s / 2)) ^ 2), he_r1, he_r2]
        calc ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (s / 2)) ^ 2 *
              ENNReal.ofReal (‖I_in η + I_out η‖ ^ 2)
            ≤ ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (s / 2)) ^ 2 *
                (2 * (ENNReal.ofReal (‖I_in η‖ ^ 2) + ENNReal.ofReal (‖I_out η‖ ^ 2))) := by
                gcongr
          _ = 2 * (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (s / 2)) ^ 2 * ENNReal.ofReal (‖I_in η‖ ^ 2) +
                ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (s / 2)) ^ 2 * ENNReal.ofReal (‖I_out η‖ ^ 2)) := by
                ring
      have h_sum_lt : (∫⁻ η in (Γ₂ : Set E),
          2 * ((ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (s / 2)) * ‖I_in η‖ₑ) ^ 2 +
            (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (s / 2)) * ‖I_out η‖ₑ) ^ 2)) < ⊤ := by
        have h1 : (∫⁻ η in (Γ₂ : Set E),
            (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (s / 2)) * ‖I_in η‖ₑ) ^ 2) < ⊤ :=
          (setLIntegral_le_lintegral (Γ₂ : Set E) _).trans_lt hI_in_lt
        have hm1 : Measurable (fun η : E ↦
            (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (s / 2)) * ‖I_in η‖ₑ) ^ 2) := by
          have hI_in_meas : Measurable I_in := by
            have hK : Measurable (fun p : E × E ↦ ψhat (p.1 - p.2) * h_in p.2) := by
              have hc1 : Continuous fun p : E × E ↦ ψhat (p.1 - p.2) :=
                ψhat.continuous.comp (continuous_fst.sub continuous_snd)
              have hm2 : Measurable h_in :=
                (continuous_fourier_any g).measurable.indicator Γ₁.isOpen.measurableSet
              exact hc1.measurable.mul (hm2.comp measurable_snd)
            exact hK.stronglyMeasurable.integral_prod_right' |>.measurable
          exact ((continuous_one_add_norm_sq_rpow (s / 2)).measurable.ennreal_ofReal.mul
            hI_in_meas.eNorm).pow_const 2
        rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left hm1]
        exact ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.2 ⟨h1, hI_out_lt⟩)
      exact (lintegral_mono hle_tot).trans_lt h_sum_lt
    refine ⟨φ₀, hφ₀_nhds, Γ₂, hΓ₂, hξ₀_Γ₂, ?_⟩
    exact (integrableOn_weighted_unnormalizedFourier_iff (fun x ↦ (φ₀ x : ℂ) • f x) hΓ₂ s).2
      hI_tot
  · rintro ⟨φ, hφ, Γ, hΓ, hξ₀, hint⟩
    let φℂ : 𝓓((⊤ : Opens E), ℂ) := TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ
    have hφ_ne : φℂ x₀ ≠ 0 := by
      change (φ x₀ : ℂ) ≠ 0
      rw [hφ.self_of_nhds, Complex.ofReal_one]
      exact one_ne_zero
    have hint_F : IntegrableOn (fun η ↦
        ‖𝓕 (fun x ↦ (φ x : ℂ) • f x) η‖ ^ 2 * (1 + ‖η‖ ^ 2) ^ s) (Γ : Set E) :=
      (integrableOn_weighted_unnormalizedFourier_iff (fun x ↦ (φ x : ℂ) • f x) hΓ s).1 hint
    have hmem_F : MemLp (fun η ↦
        (1 + ‖η‖ ^ 2) ^ (s / 2) • (ofFun (⊤ : Opens E) f volume ⊤).localFourier φℂ η)
        2 (volume.restrict (Γ : Set E)) := by
      have haesm_F : AEStronglyMeasurable (fun η ↦
          (1 + ‖η‖ ^ 2) ^ (s / 2) • (ofFun (⊤ : Opens E) f volume ⊤).localFourier φℂ η)
          (volume.restrict (Γ : Set E)) := by
        have hloc : (ofFun (⊤ : Opens E) f volume ⊤).localFourier φℂ =
            𝓕 (fun x ↦ (φ x : ℂ) • f x) := by
          ext η
          rw [localFourier_ofFun (hf.locallyIntegrableOn _) φℂ η]
          rfl
        rw [hloc]
        have hcF := continuous_fourier_any (fun x ↦ (φ x : ℂ) • f x)
        exact ((continuous_one_add_norm_sq_rpow (s / 2)).smul hcF).aestronglyMeasurable
      refine (memLp_two_iff_integrable_sq_norm haesm_F).2 ?_
      refine hint_F.congr (.of_forall fun η ↦ ?_)
      dsimp only
      rw [localFourier_ofFun (hf.locallyIntegrableOn _) φℂ η]
      have heq_f : (fun x ↦ φℂ x * f x) = fun x ↦ (φ x : ℂ) • f x := by
        ext x; simp [φℂ, smul_eq_mul]
      have hr : (1 + ‖η‖ ^ 2) ^ s = ((1 + ‖η‖ ^ 2) ^ (s / 2)) ^ 2 := by
        rw [← Real.rpow_natCast ((1 + ‖η‖ ^ 2) ^ (s / 2)) 2,
          ← Real.rpow_mul (by positivity), Nat.cast_ofNat, div_mul_cancel₀ s two_ne_zero]
      rw [heq_f, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, ← hr, mul_comm]
    rw [isMicrolocallySobolevAt_iff]
    exact ⟨φℂ, hφ_ne, (Γ : Set E), Γ.isOpen, hξ₀, fun t ht η hη ↦ hΓ.smul_mem ht hη, hmem_F⟩

/-- Euclidean angular-frequency version of
`Distribution.isMicrolocallySobolevAt_ofFun_iff_real_cutoff`. -/
theorem isMicrolocallySobolevAt_ofFun_iff_angularFourierEuclidean {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : LocallyIntegrable f volume)
    (x₀ ξ₀ : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    (ofFun (⊤ : Opens (EuclideanSpace ℝ (Fin n))) f volume ⊤).IsMicrolocallySobolevAt s x₀ ξ₀ ↔
      ∃ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ), (∀ᶠ x in 𝓝 x₀, φ x = 1) ∧
        ∃ Γ : Opens (EuclideanSpace ℝ (Fin n)), IsOpenCone Γ ∧ ξ₀ ∈ Γ ∧
          IntegrableOn (fun η ↦
            ‖angularFourierEuclidean (fun x ↦ (φ x : ℂ) * f x) η‖ ^ 2 * (1 + ‖η‖ ^ 2) ^ s)
            (Γ : Set (EuclideanSpace ℝ (Fin n))) := by
  simpa only [angularFourierEuclidean_eq_unnormalizedFourier, smul_eq_mul] using
    isMicrolocallySobolevAt_ofFun_iff_real_cutoff hf x₀ ξ₀ s

/-- Almost-everywhere invariance of `Distribution.IsMicrolocallySobolevAt` on locally integrable
functions. -/
theorem isMicrolocallySobolevAt_ofFun_congr_ae {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f g : E → ℂ} (hf : LocallyIntegrable f volume) (hfg : f =ᵐ[volume] g)
    (x₀ ξ₀ : E) (s : ℝ) :
    (ofFun (⊤ : Opens E) f volume ⊤).IsMicrolocallySobolevAt s x₀ ξ₀ ↔
      (ofFun (⊤ : Opens E) g volume ⊤).IsMicrolocallySobolevAt s x₀ ξ₀ := by
  have hg : LocallyIntegrable g volume := hf.congr hfg
  have hT : ofFun (⊤ : Opens E) f volume ⊤ = ofFun (⊤ : Opens E) g volume ⊤ := by
    ext φ
    rw [ofFun_apply (hf.locallyIntegrableOn _), ofFun_apply (hg.locallyIntegrableOn _)]
    refine integral_congr_ae ?_
    filter_upwards [hfg] with x hx
    rw [hx]
  rw [hT]

/-- A function in `H^s(E)` (`s : ℝ`) is microlocally `H^s` at every point `(x₀, ξ₀)`. -/
theorem isMicrolocallySobolevAt_ofFun_of_global {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : Lp (α := E) ℂ 2 volume) (s : ℝ)
    (hf : Integrable (fun τ ↦ ‖unnormalizedFourierLp E ℂ f τ‖ ^ 2 * (1 + ‖τ‖ ^ 2) ^ s))
    (x₀ ξ₀ : E) :
    (ofFun (⊤ : Opens E) (f : E → ℂ) volume ⊤).IsMicrolocallySobolevAt s x₀ ξ₀ := by
  rw [isMicrolocallySobolevAt_ofFun_iff_real_cutoff ((Lp.memLp f).locallyIntegrable one_le_two)]
  obtain ⟨φ, -, hφ1, _⟩ := exists_contDiff_cutoff_ball x₀ 1 one_pos
  have hnhds : ∀ᶠ x in 𝓝 x₀, φ x = 1 :=
    eventually_of_mem (Metric.ball_mem_nhds x₀ (by norm_num)) hφ1
  exact ⟨φ, hnhds, ⊤, isOpenCone_top, trivial, integrableOn_univ.2
    (integrable_weighted_unnormalizedFourier_mul_of_global f s hf φ)⟩

/-- If `f ∈ L²(E)` vanishes almost everywhere on `Γ₁` in angular frequency and
`closure ((Γ₂ : Set E) ∩ sphere 0 1) ⊆ (Γ₁ : Set E)`, then `f` is microlocally `H^s` (`s : ℝ`)
at `(x₀, ξ₀)` for every `x₀` and every `ξ₀ ∈ Γ₂`. -/
theorem isMicrolocallySobolevAt_ofFun_of_ae_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : Lp (α := E) ℂ 2 volume) (s : ℝ)
    {Γ₁ Γ₂ : Opens E} (hΓ₁ : IsOpenCone Γ₁) (hΓ₂ : IsOpenCone Γ₂)
    (hsub : closure ((Γ₂ : Set E) ∩ Metric.sphere 0 1) ⊆ (Γ₁ : Set E))
    (hf : (unnormalizedFourierLp E ℂ f : E → ℂ) =ᵐ[volume.restrict (Γ₁ : Set E)] 0)
    (x₀ : E) {ξ₀ : E} (hξ₀ : ξ₀ ∈ Γ₂) :
    (ofFun (⊤ : Opens E) (f : E → ℂ) volume ⊤).IsMicrolocallySobolevAt s x₀ ξ₀ := by
  rw [isMicrolocallySobolevAt_ofFun_iff_real_cutoff ((Lp.memLp f).locallyIntegrable one_le_two)]
  obtain ⟨φ, -, hφ1, _⟩ := exists_contDiff_cutoff_ball x₀ 1 one_pos
  have hnhds : ∀ᶠ x in 𝓝 x₀, φ x = 1 :=
    eventually_of_mem (Metric.ball_mem_nhds x₀ (by norm_num)) hφ1
  exact ⟨φ, hnhds, Γ₂, hΓ₂, hξ₀,
    integrableOn_weighted_unnormalizedFourier_mul_of_ae_zero f s hΓ₁ hΓ₂ hsub hf φ⟩

/-- Every Schwartz function `g : 𝓢(E, ℂ)` is microlocally `H^s` at every point `(x₀, ξ₀)` and
every order `s : ℝ`. -/
theorem isMicrolocallySobolevAt_ofFun_schwartz {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (g : 𝓢(E, ℂ)) (x₀ ξ₀ : E) (s : ℝ) :
    (ofFun (⊤ : Opens E) (g : E → ℂ) volume ⊤).IsMicrolocallySobolevAt s x₀ ξ₀ := by
  rw [isMicrolocallySobolevAt_ofFun_iff_real_cutoff g.continuous.locallyIntegrable]
  obtain ⟨φ, -, hφ1, _⟩ := exists_contDiff_cutoff_ball x₀ 1 one_pos
  have hnhds : ∀ᶠ x in 𝓝 x₀, φ x = 1 :=
    eventually_of_mem (Metric.ball_mem_nhds x₀ (by norm_num)) hφ1
  let Φ : 𝓢(E, ℂ) :=
    (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp φ.contDiff)
  let ψ : 𝓢(E, ℂ) :=
    SchwartzMap.unnormalizedFourierCLE E ℂ (SchwartzMap.smulLeftCLM ℂ (Φ : E → ℂ) g)
  have hψ_eq : unnormalizedFourier (fun x ↦ (φ x : ℂ) • g x) = ψ := by
    rw [SchwartzMap.coeFn_unnormalizedFourierCLE]
    congr 1
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply Φ.hasTemperateGrowth, smul_eq_mul]
    rfl
  refine ⟨φ, hnhds, ⊤, isOpenCone_top, trivial, ?_⟩
  rw [hψ_eq, Opens.coe_top, integrableOn_univ]
  have haesm : AEStronglyMeasurable (fun ξ ↦ ‖ψ ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ s) := by
    have hcont : Continuous (ψ : E → ℂ) := ψ.continuous
    have hcont2 : Continuous fun ξ ↦ ‖ψ ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ s :=
      (hcont.norm.pow 2).mul
        ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ ↦
          Or.inl (ne_of_gt (by positivity : 0 < 1 + ‖ξ‖ ^ 2)))
    exact hcont2.aestronglyMeasurable
  refine ((ψ.integrable_one_add_norm_sq_rpow_mul_norm s).const_mul
    (SchwartzMap.seminorm ℝ 0 0 ψ)).mono' haesm (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h0 : ‖ψ ξ‖ ≤ SchwartzMap.seminorm ℝ 0 0 ψ := by
    simpa using ψ.le_seminorm ℝ 0 0 ξ
  calc ‖ψ ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ s
      = ‖ψ ξ‖ * ((1 + ‖ξ‖ ^ 2) ^ s * ‖ψ ξ‖) := by ring
    _ ≤ SchwartzMap.seminorm ℝ 0 0 ψ * ((1 + ‖ξ‖ ^ 2) ^ s * ‖ψ ξ‖) := by gcongr

end Distribution
