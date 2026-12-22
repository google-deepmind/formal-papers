/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IsotropicConvex.BallBody
public import PaperLib.Geometry.IsotropicConvex.LogConcaveDensity
public import PaperLib.Geometry.IsotropicConvex.SteinKernel
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Probability.AntiConcentration.LogConcave
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Log-Concave Marginals, 1D Anti-Concentration, Polar Ball-Body Integration, and Ball-Body Bounds

Coordinate-free theory of linear projections of log-concave and isotropic probability measures,
sharp one-dimensional supremum and anti-concentration bounds, polar ball-body integration of
homogeneous functions (with exact Gaussian evaluation), and real-exponent ball-body comparison and
volume bounds.

## Main declarations

- **Projection heredity**: `PaperLib.EuclideanSpace.coordRestrict`,
  `PaperLib.EuclideanSpace.coordRestrict_apply`,
  `PaperLib.EuclideanSpace.surjective_coordRestrict`,
  `PaperLib.MeasureTheory.IsLogConcaveMeasure.map_surjective_linearMap`,
  `PaperLib.MeasureTheory.IsLogConcaveMeasure.map_orthogonalProjectionOnto`,
  `PaperLib.MeasureTheory.IsLogConcaveMeasure.map_inner`,
  `PaperLib.MeasureTheory.IsLogConcaveMeasure.map_restrict_coord`,
  `PaperLib.MeasureTheory.IsProbIsotropicMeasure.map_linearMap_of_isCoisometry`,
  `PaperLib.MeasureTheory.IsProbIsotropicMeasure.map_orthogonalProjectionOnto`,
  `PaperLib.MeasureTheory.IsProbIsotropicMeasure.map_inner_unit`,
  `PaperLib.MeasureTheory.IsProbIsotropicMeasure.map_restrict_coord`.
- **1D supremum & anti-concentration**:
  `PaperLib.MeasureTheory.isIsotropicDensity_real_le_one`,
  `PaperLib.MeasureTheory.IsProbIsotropicMeasure.antiConcentration_inner`,
  `PaperLib.MeasureTheory.antiConcentration_uniformBodyMeasure_sqrt_three`,
  `PaperLib.MeasureTheory.not_antiConcentration_dirac_zero`,
  `PaperLib.MeasureTheory.not_antiConcentration_uniformBodyMeasure_small_interval`.
- **Polar ball-body integration**:
  `PaperLib.Convex.ballBodyIntegral_lt_top_of_isLogConcaveDensity`,
  `PaperLib.Convex.integral_homogeneous_mul_density_eq_ballBody`,
  `PaperLib.Convex.radialFun_ballBody_isotropicGaussianPDF`,
  `PaperLib.Convex.ballBody_isotropicGaussianPDF_eq_closedBall`,
  `PaperLib.Convex.integral_homogeneous_stdGaussian_eq_sphere`.
- **Ball-body comparisons & Gaussian bounds**:
  `PaperLib.Convex.radialFun_ballBody_le_of_le_mul_origin`,
  `PaperLib.Convex.isBounded_ballBody_of_isLogConcaveDensity`,
  `PaperLib.Convex.smul_ballBody_subset_ballBody_of_le_mul_origin`,
  `PaperLib.Convex.volume_real_ballBody_ge_of_le_mul_origin`,
  `PaperLib.Convex.radialFun_ballBody_isotropicGaussianPDF_mono`,
  `PaperLib.Convex.ballBody_isotropicGaussianPDF_subset`,
  `PaperLib.Convex.inv_origin_le_volume_real_ballBody_isotropicGaussianPDF`,
  `PaperLib.Convex.origin_rpow_le_volume_real_ballBody_rpow_mul_radialFun_isotropicGaussianPDF`,
  `PaperLib.Convex.bgvvBounds_isotropicGaussianPDF`.

## References

- Keith Ball, *Logarithmically concave functions and sections of convex sets in $\mathbb{R}^n$*,
  Studia Math. 88 (1988), no. 1, 69–84, DOI `10.4064/sm-88-1-69-84`.
- Sergey G. Bobkov, *Isoperimetric and analytic inequalities for log-concave probability measures*,
  Ann. Probab. 27 (1999), no. 4, 1903–1921, DOI `10.1214/aop/1022874820`.
- László Lovász and Santosh Vempala, *The geometry of logconcave functions and sampling
  algorithms*, Random Structures & Algorithms 30 (2007), no. 3, 307–358,
  DOI `10.1002/rsa.20135`.
- Silouanos Brazitikos, Apostolos Giannopoulos, Petros Valettas, and Beatrice-Helen Vritsiou,
  *Geometry of Isotropic Convex Bodies*, Math. Surveys Monogr. 196, Amer. Math. Soc., 2014,
  DOI `10.1090/surv/196`, ISBN `9781470414566`.
- Shiri Artstein-Avidan, Apostolos Giannopoulos, and Vitali Milman,
  *Asymptotic Geometric Analysis, Part I*, Math. Surveys Monogr. 202, Amer. Math. Soc., 2015,
  DOI `10.1090/surv/202`, ISBN `9781470421939`.
- Sergey G. Bobkov and Gennadiy P. Chistyakov, *On concentration functions of random variables*,
  J. Theor. Probab. 28 (2015), no. 3, 976–988 (Proposition 2.1).
* Stamatis Dostoglou, Petros Valettas, *On the clustering of Pad\'e zeros and poles of random
  power series*, arXiv:2401.11532 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace PaperLib

/-! ### 1. Projection Heredity -/

namespace EuclideanSpace

/-- Orthogonal projection of `EuclideanSpace ℝ ι` onto the coordinate subspace indexed by a
`Finset ι`. -/
@[expose]
def coordRestrict {ι : Type*} (s : Finset ι) :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ s where
  toFun x := WithLp.toLp 2 fun i : s ↦ x i
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

@[simp, grind =]
theorem coordRestrict_apply {ι : Type*} (s : Finset ι)
    (x : EuclideanSpace ℝ ι) (i : s) : coordRestrict s x i = x i := rfl

/-- Coordinate restriction onto `s : Finset ι` is surjective. -/
theorem surjective_coordRestrict {ι : Type*} (s : Finset ι) :
    Function.Surjective (coordRestrict s) := by
  classical
  exact fun y ↦ ⟨WithLp.toLp 2 fun i : ι ↦ if h : i ∈ s then y ⟨i, h⟩ else 0,
    by ext i; simp [i.property]⟩

end EuclideanSpace

namespace MeasureTheory

section Heredity

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

private lemma isLogConcaveMeasure_map_linearEquiv {μ : Measure E} (hμ : IsLogConcaveMeasure μ)
    (e : E ≃ₗ[ℝ] F) : IsLogConcaveMeasure (μ.map e) := by
  obtain ⟨hprob, f, hf, hflc, hμf⟩ := hμ
  let ec : E ≃L[ℝ] F := e.toContinuousLinearEquiv
  let c : ℝ≥0 := Measure.addHaarScalarFactor ((volume : Measure E).map ec) (volume : Measure F)
  have hmap_vol : (volume : Measure E).map ec = c • (volume : Measure F) := by
    simpa [c] using Measure.isAddLeftInvariant_eq_smul
      ((volume : Measure E).map ec) (volume : Measure F)
  refine ⟨(Measure.isProbabilityMeasure_map_iff ec.continuous.measurable.aemeasurable).mpr hprob,
    fun y ↦ (c : ℝ≥0∞) * f (e.symm y),
    measurable_const.mul (hf.comp ec.symm.continuous.measurable),
    (TauCeti.logConcave_const (c : ℝ≥0∞)).mul
      (hflc.comp_affineMap e.symm.toLinearMap.toAffineMap), ?_⟩
  have hcoe : (ec.toHomeomorph.toMeasurableEquiv : E → F) = ec := rfl
  change Measure.map (ec : E → F) μ = volume.withDensity fun y ↦ (c : ℝ≥0∞) * f (e.symm y)
  rw [hμf, ← hcoe, MeasurableEquiv.map_withDensity, hcoe, hmap_vol, ENNReal.smul_def,
    withDensity_smul_measure, ← withDensity_smul' _ _ ENNReal.coe_ne_top]
  exact congrArg volume.withDensity (funext fun _ ↦ rfl)

/-- **Projection heredity for log-concave measures**: the pushforward of a log-concave probability
measure under any surjective linear map is log-concave. -/
theorem IsLogConcaveMeasure.map_surjective_linearMap {μ : Measure E}
    (hμ : IsLogConcaveMeasure μ) (T : E →ₗ[ℝ] F) (hT : Function.Surjective T) :
    IsLogConcaveMeasure (μ.map T) := by
  let K : Submodule ℝ E := LinearMap.ker T
  have hker_proj : ∀ x : E, T (Kᗮ.starProjection x) = T x := fun x ↦ by
    have hmem : x - Kᗮ.starProjection x ∈ Kᗮᗮ := Kᗮ.sub_starProjection_mem_orthogonal x
    rw [Submodule.orthogonal_orthogonal] at hmem
    have h0 : T (x - Kᗮ.starProjection x) = 0 := hmem
    rw [map_sub, sub_eq_zero] at h0; exact h0.symm
  let e₁ : Kᗮ ≃ₗ[ℝ] F := LinearEquiv.ofBijective (T.comp Kᗮ.subtype)
    ⟨fun u v huv ↦ Subtype.ext <| by
      have hinf : (u : E) - v ∈ K ⊓ Kᗮ := Submodule.mem_inf.mpr
        ⟨by rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact huv, Kᗮ.sub_mem u.property
            v.property⟩
      rwa [K.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at hinf,
    fun y ↦ by obtain ⟨x, rfl⟩ := hT y; exact ⟨Kᗮ.orthogonalProjectionOnto x, hker_proj x⟩⟩
  have hcomp : (T : E → F) = (e₁ : Kᗮ → F) ∘ Kᗮ.orthogonalProjectionOnto :=
    funext fun x ↦ (hker_proj x).symm
  have hm1 : Measurable (Kᗮ.orthogonalProjectionOnto : E → Kᗮ) :=
    Kᗮ.orthogonalProjectionOnto.continuous.measurable
  have hm2 : Measurable (e₁ : Kᗮ → F) := e₁.toContinuousLinearEquiv.continuous.measurable
  rw [hcomp, ← Measure.map_map hm2 hm1]
  refine isLogConcaveMeasure_map_linearEquiv ?_ e₁
  obtain ⟨hprob, f, hf, hflc, hμf⟩ := hμ
  let g : Kᗮ → ℝ≥0∞ := fun w ↦ ∫⁻ a : Kᗮᗮ, f ((w : E) + a)
  have hadd_meas : Measurable (fun p : Kᗮ × Kᗮᗮ ↦ (p.1 : E) + p.2) :=
    ((continuous_subtypeVal.comp continuous_fst).add
      (continuous_subtypeVal.comp continuous_snd)).measurable
  let Ladd : Kᗮ × Kᗮᗮ →ₗ[ℝ] E :=
    Kᗮ.subtype.comp (LinearMap.fst ℝ Kᗮ Kᗮᗮ) + Kᗮᗮ.subtype.comp (LinearMap.snd ℝ Kᗮ Kᗮᗮ)
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm1.aemeasurable).mpr hprob,
    g, (hf.comp hadd_meas).lintegral_prod_right',
    (hflc.comp_affineMap Ladd.toAffineMap).lintegral_prod_right
      (fun _ h0 h1 ↦ TauCeti.hasPrekopaLeindler_volume Kᗮᗮ h0 h1) (hf.comp hadd_meas), ?_⟩
  ext s hs
  have hmeas_ind : Measurable ((Kᗮ.orthogonalProjectionOnto ⁻¹' s).indicator f) :=
    hf.indicator (hm1 hs)
  rw [Measure.map_apply hm1 hs, hμf, withDensity_apply f (hm1 hs), withDensity_apply g hs,
    ← lintegral_indicator (hm1 hs), ← lintegral_indicator hs,
    Submodule.lintegral_eq_lintegral_lintegral_add Kᗮ hmeas_ind.aemeasurable,
    lintegral_lintegral_swap (by fun_prop)]
  refine lintegral_congr fun w ↦ ?_
  have hproj (a : Kᗮᗮ) : Kᗮ.orthogonalProjectionOnto ((a : E) + (w : E)) = w := Subtype.ext <| by
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    exact Submodule.eq_starProjection_of_mem_orthogonal' w.property a.property (add_comm _ _)
  by_cases hw : w ∈ s
  · rw [indicator_of_mem hw]
    exact lintegral_congr fun a ↦ by
      rw [indicator_of_mem (show (a : E) + (w : E) ∈ Kᗮ.orthogonalProjectionOnto ⁻¹' s by
        simp [mem_preimage, hproj a, hw]), add_comm]
  · rw [indicator_of_notMem hw]; trans ∫⁻ _ : Kᗮᗮ, 0
    · exact lintegral_congr fun a ↦ by
        rw [indicator_of_notMem (fun h ↦ hw (by simpa [mem_preimage, hproj a] using h))]
    · simp

/-- Orthogonal projection onto a linear subspace preserves log-concavity of probability measures. -/
theorem IsLogConcaveMeasure.map_orthogonalProjectionOnto {μ : Measure E}
    (hμ : IsLogConcaveMeasure μ) (S : Submodule ℝ E) :
    IsLogConcaveMeasure (μ.map S.orthogonalProjectionOnto) :=
  IsLogConcaveMeasure.map_surjective_linearMap hμ S.orthogonalProjectionOnto.toLinearMap
    fun y ↦ ⟨y, Subtype.ext (by simp)⟩

/-- Any nonzero linear functional `x ↦ ⟪x, θ⟫` preserves log-concavity of probability measures. -/
theorem IsLogConcaveMeasure.map_inner {μ : Measure E} (hμ : IsLogConcaveMeasure μ)
    {θ : E} (hθ : θ ≠ 0) : IsLogConcaveMeasure (μ.map (fun x : E ↦ ⟪x, θ⟫)) := by
  have hθ2 : ‖θ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hθ)
  rw [show (fun x : E ↦ ⟪x, θ⟫) = (innerSL ℝ θ).toLinearMap from
    funext fun x ↦ by simp [real_inner_comm]]
  exact IsLogConcaveMeasure.map_surjective_linearMap hμ (innerSL ℝ θ).toLinearMap fun r ↦
    ⟨(r / ‖θ‖ ^ 2) • θ, by simp [hθ2]⟩

/-- Coordinate restriction onto `s : Finset ι` preserves log-concavity of probability measures. -/
theorem IsLogConcaveMeasure.map_restrict_coord {ι : Type*} [Fintype ι]
    {μ : Measure (_root_.EuclideanSpace ℝ ι)} (hμ : IsLogConcaveMeasure μ) (s : Finset ι) :
    IsLogConcaveMeasure (μ.map (EuclideanSpace.coordRestrict s)) :=
  IsLogConcaveMeasure.map_surjective_linearMap hμ (EuclideanSpace.coordRestrict s)
    (EuclideanSpace.surjective_coordRestrict s)

/-- **Projection heredity for probabilistically isotropic measures**: any linear coisometry
(`‖T^* v‖ = ‖v‖` for all `v`) preserves probabilistic isotropy. -/
theorem IsProbIsotropicMeasure.map_linearMap_of_isCoisometry {μ : Measure E}
    (hμ : IsProbIsotropicMeasure μ) (T : E →ₗ[ℝ] F)
    (hT : ∀ v : F, ‖LinearMap.adjoint T v‖ = ‖v‖) :
    IsProbIsotropicMeasure (μ.map T) := by
  let Tc : E →L[ℝ] F := T.toContinuousLinearMap
  have hm : AEMeasurable T μ := Tc.continuous.measurable.aemeasurable
  have hprob : IsProbabilityMeasure (μ.map T) :=
    (Measure.isProbabilityMeasure_map_iff hm).mpr hμ.isProbabilityMeasure
  have hmem2 : MemLp (id : F → F) 2 (μ.map T) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hm).mpr
      (hμ.memLp_two_id.continuousLinearMap_comp Tc)
  have hmean : ∫ y, y ∂(μ.map T) = 0 := by
    rw [show (∫ y, y ∂(μ.map T)) = ∫ y, id y ∂(μ.map T) from rfl,
      integral_map hm aestronglyMeasurable_id]
    simpa [Tc, hμ.isCenteredMeasure.integral_id] using
      Tc.integral_comp_comm hμ.isCenteredMeasure.integrable_id
  refine ⟨⟨hprob, hmem2.integrable one_le_two, hmean⟩, hmem2, fun v ↦ ?_⟩
  rw [integral_map hm (by fun_prop)]
  simp_rw [show ∀ x : E, ⟪T x, v⟫ = ⟪x, LinearMap.adjoint T v⟫ from
    fun x ↦ (LinearMap.adjoint_inner_right T x v).symm]
  rw [hμ.2.2 (LinearMap.adjoint T v), hT v]

/-- Orthogonal projection onto a linear subspace preserves probabilistic isotropy. -/
theorem IsProbIsotropicMeasure.map_orthogonalProjectionOnto {μ : Measure E}
    (hμ : IsProbIsotropicMeasure μ) (S : Submodule ℝ E) :
    IsProbIsotropicMeasure (μ.map S.orthogonalProjectionOnto) := by
  refine IsProbIsotropicMeasure.map_linearMap_of_isCoisometry hμ
    S.orthogonalProjectionOnto.toLinearMap fun v ↦ ?_
  have hadj : LinearMap.adjoint S.orthogonalProjectionOnto.toLinearMap v = (v : E) := by
    apply ext_inner_left ℝ; intro u; rw [LinearMap.adjoint_inner_right]
    change ⟪S.orthogonalProjectionOnto u, v⟫ = ⟪u, (v : E)⟫
    rw [← ContinuousLinearMap.adjoint_inner_right, Submodule.adjoint_orthogonalProjectionOnto]; rfl
  rw [hadj, Submodule.norm_coe]

/-- Projection onto a unit direction `x ↦ ⟪x, θ⟫` (`‖θ‖ = 1`) preserves probabilistic isotropy. -/
theorem IsProbIsotropicMeasure.map_inner_unit {μ : Measure E}
    (hμ : IsProbIsotropicMeasure μ) {θ : E} (hθ : ‖θ‖ = 1) :
    IsProbIsotropicMeasure (μ.map (fun x : E ↦ ⟪x, θ⟫)) := by
  rw [show (fun x : E ↦ ⟪x, θ⟫) = (innerSL ℝ θ).toLinearMap from
    funext fun x ↦ by simp [real_inner_comm]]
  refine IsProbIsotropicMeasure.map_linearMap_of_isCoisometry hμ
    (innerSL ℝ θ).toLinearMap fun t ↦ ?_
  have hadj : LinearMap.adjoint (innerSL ℝ θ).toLinearMap t = t • θ := by
    apply ext_inner_left ℝ; intro x
    rw [LinearMap.adjoint_inner_right, inner_smul_right]; simp [real_inner_comm]
  rw [hadj, norm_smul, hθ, mul_one, Real.norm_eq_abs]

/-- Coordinate restriction onto `s : Finset ι` preserves probabilistic isotropy. -/
theorem IsProbIsotropicMeasure.map_restrict_coord {ι : Type*} [Fintype ι]
    {μ : Measure (_root_.EuclideanSpace ℝ ι)} (hμ : IsProbIsotropicMeasure μ) (s : Finset ι) :
    IsProbIsotropicMeasure (μ.map (EuclideanSpace.coordRestrict s)) := by
  classical
  refine IsProbIsotropicMeasure.map_linearMap_of_isCoisometry hμ
    (EuclideanSpace.coordRestrict s) fun v ↦ ?_
  let z : _root_.EuclideanSpace ℝ ι :=
    WithLp.toLp 2 fun i : ι ↦ if h : i ∈ s then v ⟨i, h⟩ else 0
  have hadj : LinearMap.adjoint (EuclideanSpace.coordRestrict s) v = z := by
    apply ext_inner_left ℝ; intro x; rw [LinearMap.adjoint_inner_right]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      EuclideanSpace.coordRestrict_apply]
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦ by simp [z, hi]),
      ← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [z, i.property]
  rw [hadj, ← sq_eq_sq₀ (norm_nonneg z) (norm_nonneg v), PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦ by simp [z, hi]),
    ← Finset.sum_coe_sort s]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [z, i.property]

end Heredity

/-! ### 2. Unconditional 1D Supremum Bound and Anti-Concentration -/

section OneDimAntiConc

/-- **Sharp 1D isotropic log-concave density supremum bound**: every isotropic log-concave
probability density `φ : ℝ → ℝ` satisfies `φ x₀ ≤ 1` everywhere. -/
theorem isIsotropicDensity_real_le_one {φ : ℝ → ℝ}
    (hiso : IsIsotropicDensity φ) (hlc : IsLogConcaveDensity φ) (x₀ : ℝ) : φ x₀ ≤ 1 := by
  let f : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (φ x)
  let μ : Measure ℝ := volume.withDensity f
  have hprob : IsProbabilityMeasure μ := hiso.isProbabilityDensity.isProbabilityMeasure_withDensity
  have hf_ae : AEMeasurable f volume :=
    hiso.isProbabilityDensity.integrable.aemeasurable.ennreal_ofReal
  have hf_lt : ∀ᵐ x ∂volume, f x < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hmem2 : MemLp (id : ℝ → ℝ) 2 μ := by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    have hsq_int : Integrable (fun x : ℝ ↦ (f x).toReal • (id x) ^ 2) volume := by
      refine hiso.integrable_norm_sq_mul.congr (ae_of_all _ fun x ↦ ?_)
      simp [f, ENNReal.toReal_ofReal (hiso.isProbabilityDensity.nonneg x), mul_comm]
    exact (integrable_withDensity_iff_integrable_smul₀' hf_ae hf_lt).mpr hsq_int
  have hmean : μ[id] = 0 := by
    change ∫ x : ℝ, x ∂μ = 0
    rw [integral_withDensity_eq_integral_toReal_smul₀ hf_ae hf_lt]
    simpa [f, ENNReal.toReal_ofReal (hiso.isProbabilityDensity.nonneg _)] using
      hiso.isCenteredDensity.densityFirstMoment_eq_zero
  have hsq : ∫ x : ℝ, ((id : ℝ → ℝ) ^ 2) x ∂μ = 1 := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hf_ae hf_lt]
    have heq : (fun x : ℝ ↦ (f x).toReal • ((id : ℝ → ℝ) ^ 2) x) =
        fun x ↦ ‖x‖ ^ 2 * φ x := by
      ext x
      simp only [f, ENNReal.toReal_ofReal (hiso.isProbabilityDensity.nonneg x), smul_eq_mul,
        Pi.pow_apply, id_eq, Real.norm_eq_abs, sq_abs, mul_comm]
    rw [heq]
    simpa using hiso.integral_norm_sq_mul_eq_finrank
  have hvar : ProbabilityTheory.variance id μ = 1 := by
    rw [ProbabilityTheory.variance_eq_sub hmem2, hsq, hmean, sq, mul_zero, sub_zero]
  have hle := hlc.le_inv_sqrt_variance x₀
  rwa [show ProbabilityTheory.variance id (volume.withDensity fun x ↦ ENNReal.ofReal (φ x)) =
      ProbabilityTheory.variance id μ from rfl, hvar, Real.sqrt_one, inv_one] at hle

/-- **Sharp 1D anti-concentration for marginals of isotropic log-concave measures**:
for any log-concave, probabilistically isotropic probability measure `μ` on `E`, any unit vector
`θ` (`‖θ‖ = 1`), any center `a : ℝ`, and any `ε ≥ 0`,
`μ.real {x : E | |⟪x, θ⟫ - a| < ε} ≤ 2 * ε`. -/
theorem IsProbIsotropicMeasure.antiConcentration_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} (hlog : IsLogConcaveMeasure μ) (hiso : IsProbIsotropicMeasure μ)
    {θ : E} (hθ : ‖θ‖ = 1) (a : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {x : E | |⟪x, θ⟫ - a| < ε} ≤ 2 * ε := by
  let ν : Measure ℝ := μ.map fun x : E ↦ ⟪x, θ⟫
  have hT_meas : Measurable (fun x : E ↦ ⟪x, θ⟫) :=
    (continuous_id.inner continuous_const).measurable
  have hν_lc : IsLogConcaveMeasure ν :=
    IsLogConcaveMeasure.map_inner hlog (norm_ne_zero_iff.mp (by rw [hθ]; exact one_ne_zero))
  have hν_iso : IsProbIsotropicMeasure ν := IsProbIsotropicMeasure.map_inner_unit hiso hθ
  have hprob : IsProbabilityMeasure ν := hν_iso.isProbabilityMeasure
  have hmean : ν[id] = 0 := hν_iso.isCenteredMeasure.integral_id
  have hsq : ∫ y : ℝ, ((id : ℝ → ℝ) ^ 2) y ∂ν = 1 := by
    simpa [RCLike.inner_apply, conj_trivial] using hν_iso.2.2 (1 : ℝ)
  have hvar : ProbabilityTheory.variance id ν = 1 := by
    rw [ProbabilityTheory.variance_eq_sub hν_iso.memLp_two_id, hsq, hmean, sq, mul_zero, sub_zero]
  have hs_meas : MeasurableSet {z : ℝ | |z - a| < ε} :=
    measurableSet_lt (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
      measurable_const
  have hpre : {x : E | |⟪x, θ⟫ - a| < ε} = (fun x : E ↦ ⟪x, θ⟫) ⁻¹' {z : ℝ | |z - a| < ε} := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply hT_meas hs_meas, ← measureReal_def]
  have hbc := hν_lc.measureReal_abs_sub_lt_le a hε
  rwa [hvar, Real.sqrt_one, div_one] at hbc

section AntiConcExamples

/-- The isotropic log-concave uniform measure on `[-√3, √3]` satisfies the sharp 1D
anti-concentration bound `≤ 2 * ε`. -/
theorem antiConcentration_uniformBodyMeasure_sqrt_three (a : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (_root_.Convex.uniformBodyMeasure (Icc (-√3) √3)).real {x : ℝ | |⟪x, (1 : ℝ)⟫ - a| < ε} ≤
      2 * ε := by
  have hlc : IsLogConcaveMeasure (_root_.Convex.uniformBodyMeasure (Icc (-√3) √3)) :=
    _root_.Convex.isLogConcaveMeasure_uniformBodyMeasure (convex_Icc _ _) isCompact_Icc
      (by rw [interior_Icc]; exact ⟨0, neg_lt_zero.mpr (by positivity), by positivity⟩)
  have hiso : IsProbIsotropicMeasure (_root_.Convex.uniformBodyMeasure (Icc (-√3) √3)) :=
    (isProbIsotropicMeasure_uniformBodyMeasure_iff (K := Icc (-√3) √3)
      (continuous_norm.pow 2).continuousOn.integrableOn_Icc).mpr
      _root_.Convex.isProbIsotropic_Icc_neg_sqrt_three_sqrt_three
  exact IsProbIsotropicMeasure.antiConcentration_inner hlc hiso (by norm_num) a hε

/-- `Measure.dirac 0` fails `μ.real {x | |⟪x, 1⟫ - 0| < 1 / 100} ≤ 2 * (1 / 100)`, showing that
log-concavity cannot be dropped even for centered 1D probability measures. -/
theorem not_antiConcentration_dirac_zero :
    ¬ ((Measure.dirac (0 : ℝ)).real {x : ℝ | |⟪x, (1 : ℝ)⟫ - 0| < 1 / 100} ≤
        2 * (1 / 100 : ℝ)) := by
  have hmem : (0 : ℝ) ∈ {x : ℝ | |⟪x, (1 : ℝ)⟫ - 0| < (1 / 100 : ℝ)} := by norm_num
  rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_lt (by fun_prop) measurable_const),
    Set.indicator_of_mem hmem]
  norm_num

/-- The non-isotropic centered log-concave uniform measure on `[-1 / 100, 1 / 100]` fails
`μ.real {x | |⟪x, 1⟫ - 0| < 1 / 80} ≤ 2 * (1 / 80)`, showing that unit-variance normalization
cannot be dropped. -/
theorem not_antiConcentration_uniformBodyMeasure_small_interval :
    IsLogConcaveMeasure (_root_.Convex.uniformBodyMeasure (Icc (-(1 / 100 : ℝ)) (1 / 100))) ∧
      ¬ ((_root_.Convex.uniformBodyMeasure (Icc (-(1 / 100 : ℝ)) (1 / 100))).real
          {x : ℝ | |⟪x, (1 : ℝ)⟫ - 0| < 1 / 80} ≤ 2 * (1 / 80 : ℝ)) := by
  have hlc : IsLogConcaveMeasure
      (_root_.Convex.uniformBodyMeasure (Icc (-(1 / 100 : ℝ)) (1 / 100))) :=
    _root_.Convex.isLogConcaveMeasure_uniformBodyMeasure (convex_Icc _ _) isCompact_Icc
      (by rw [interior_Icc]; exact ⟨0, by norm_num, by norm_num⟩)
  refine ⟨hlc, fun h ↦ ?_⟩
  have hprob := hlc.isProbabilityMeasure
  have hsub : Icc (-(1 / 100 : ℝ)) (1 / 100) ⊆ {x : ℝ | |⟪x, (1 : ℝ)⟫ - 0| < 1 / 80} :=
    fun x hx ↦ by
      simp only [mem_Icc] at hx
      simp only [mem_ofPred_eq, RCLike.inner_apply, conj_trivial, sub_zero, abs_lt]
      constructor <;> linarith
  have hm1 : (_root_.Convex.uniformBodyMeasure (Icc (-(1 / 100 : ℝ)) (1 / 100))).real
      (Icc (-(1 / 100 : ℝ)) (1 / 100)) = 1 := by
    rw [measureReal_def, _root_.Convex.uniformBodyMeasure_def, smul_apply,
      Measure.restrict_apply measurableSet_Icc, inter_self, smul_eq_mul,
      ENNReal.inv_mul_cancel (by rw [Real.volume_Icc]; norm_num)
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top), ENNReal.toReal_one]
  linarith [measureReal_mono hsub (measure_ne_top
    (_root_.Convex.uniformBodyMeasure (Icc (-(1 / 100 : ℝ)) (1 / 100))) _)]

end AntiConcExamples

end OneDimAntiConc

end MeasureTheory

/-! ### 3. Polar Integration of Homogeneous Functions via Ball Bodies -/

namespace Convex

open _root_.Convex _root_.MeasureTheory

section PolarBallBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For any log-concave probability density `φ : E → ℝ` and `p > 0`, the Keith Ball ray integral
`ballBodyIntegral p φ u` is finite along every nonzero vector `u ≠ 0`. -/
theorem ballBodyIntegral_lt_top_of_isLogConcaveDensity {φ : E → ℝ}
    (hφ : IsLogConcaveDensity φ) {p : ℝ} (hp : 0 < p) {u : E} (hu : u ≠ 0) :
    ballBodyIntegral p φ u < ⊤ := by
  obtain ⟨x₀, A, B, hA, hB, hbound⟩ := IsLogConcaveMeasure.exists_exp_decay_density
    hφ.isProbabilityDensity.isProbabilityMeasure_withDensity hφ.logConcave rfl
  let C : ℝ := p * A * Real.exp (B * ‖x₀‖)
  have hC : 0 < C := by positivity
  have hint_dom : IntegrableOn (fun t : ℝ ↦ C * (t ^ (p - 1) * Real.exp (-(B * ‖u‖) * t)))
      (Ioi 0) :=
    ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := p - 1)
      (b := B * ‖u‖) (by linarith) one_pos (mul_pos hB (norm_pos_iff.mpr hu))).congr_fun
      (fun _ _ ↦ by simp) measurableSet_Ioi).const_mul C
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1) * φ (t • u)) ≤
      ENNReal.ofReal (C * (t ^ (p - 1) * Real.exp (-(B * ‖u‖) * t))) := fun t ht ↦ by
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have htri : t * ‖u‖ - ‖x₀‖ ≤ ‖t • u - x₀‖ := by
      simpa [norm_smul, Real.norm_of_nonneg ht_pos.le] using norm_sub_norm_le (t • u) x₀
    have hφ_le : φ (t • u) ≤ A * Real.exp (-B * ‖t • u - x₀‖) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hbound (t • u))
    have hexp_le : Real.exp (-B * ‖t • u - x₀‖) ≤
        Real.exp (B * ‖x₀‖) * Real.exp (-(B * ‖u‖) * t) := by
      rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
    refine ENNReal.ofReal_le_ofReal (le_trans (mul_le_mul_of_nonneg_left
      (hφ_le.trans (mul_le_mul_of_nonneg_left hexp_le hA.le))
      (mul_nonneg hp.le (Real.rpow_nonneg ht_pos.le _))) (by dsimp [C]; ring_nf; rfl))
  calc ballBodyIntegral p φ u
      ≤ ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (C * (t ^ (p - 1) * Real.exp (-(B * ‖u‖) * t))) :=
        setLIntegral_mono' measurableSet_Ioi hpt
    _ = ENNReal.ofReal (∫ t in Ioi (0 : ℝ), C * (t ^ (p - 1) * Real.exp (-(B * ‖u‖) * t))) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint_dom (ae_restrict_of_forall_mem
          measurableSet_Ioi fun t ht ↦ mul_nonneg hC.le (mul_nonneg
            (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le))]
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- **Polar ball-body integration formula**: for any nonnegative measurable function `h : E → ℝ`
homogeneous of degree `n : ℕ` and any measurable log-concave probability density `φ : E → ℝ` with
`φ 0 > 0` such that `h * φ` is integrable,
$\int_E h(x)\,\varphi(x)\,dx = \frac{N\,\omega_N}{N + n}\,\varphi(0) \int_{S^{N-1}} h(u)\,
\rho_{K_{N+n}(\varphi)}(u)^{N+n}\,d\sigma_E(u)$. -/
theorem integral_homogeneous_mul_density_eq_ballBody [Nontrivial E] {n : ℕ} {h : E → ℝ}
    (hh_meas : Measurable h) (hh_nn : ∀ x, 0 ≤ h x)
    (hh_hom : ∀ (r : ℝ), 0 ≤ r → ∀ x : E, h (r • x) = r ^ n * h x)
    {φ : E → ℝ} (hφ_meas : Measurable φ) (hφ_lc : IsLogConcaveDensity φ)
    (hφ0 : 0 < φ 0) (hint : Integrable (fun x : E ↦ h x * φ x) volume) :
    ∫ x : E, h x * φ x =
      ((Module.finrank ℝ E : ℝ) * volume.real (Metric.ball (0 : E) 1) /
        ((Module.finrank ℝ E : ℝ) + n)) * φ 0 *
        ∫ u : Metric.sphere (0 : E) 1,
          h u * radialFun (ballBody ((Module.finrank ℝ E : ℝ) + n) φ) u ^
            ((Module.finrank ℝ E : ℝ) + n)
          ∂TauCeti.Probability.uniformSphereMeasure E := by
  set N : ℕ := Module.finrank ℝ E
  have hN : 1 ≤ N := Module.finrank_pos
  set q : ℝ := (N : ℝ) + n
  have hq : 0 < q := by positivity
  have hfin : ∀ u : Metric.sphere (0 : E) 1, ballBodyIntegral q φ u < ⊤ := fun u ↦
    ballBodyIntegral_lt_top_of_isLogConcaveDensity hφ_lc hq fun h0 ↦ by
      have hn := mem_sphere_zero_iff_norm.mp u.property; rw [h0, norm_zero] at hn; exact
          zero_ne_one hn
  let G : Metric.sphere (0 : E) 1 → ℝ := fun u ↦ h u * radialFun (ballBody q φ) u ^ q
  have hG_nn : ∀ u, 0 ≤ G u := fun u ↦
    mul_nonneg (hh_nn u) (Real.rpow_nonneg (radialFun_nonneg _ _) _)
  have hG_meas : Measurable G := by
    rw [show G = fun u : Metric.sphere (0 : E) 1 ↦ h u * ((ballBodyIntegral q φ u.val).toReal / φ 0)
      from funext fun u ↦ by simp only [G, radialFun_ballBody_rpow_eq_toReal hq hφ0 (hfin u)]]
    exact (hh_meas.comp measurable_subtypeVal).mul
      (((measurable_ballBodyIntegral q hφ_meas).comp
        measurable_subtypeVal).ennreal_toReal.div_const (φ 0))
  have hIoi_eq : ∀ u : Metric.sphere (0 : E) 1,
      (∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (N - 1)) * ENNReal.ofReal (h (r • u) * φ (r • u))) =
        ENNReal.ofReal (φ 0 / q) * ENNReal.ofReal (G u) := fun u ↦ by
    have hpt : ∀ r ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (N - 1)) * ENNReal.ofReal (h (r • u) * φ (r • u)) =
          ENNReal.ofReal (h u / q) * ENNReal.ofReal (q * r ^ (q - 1) * φ (r • u)) := fun r hr ↦ by
      have hrp : 0 < r := mem_Ioi.mp hr
      have hrpow : r ^ (N - 1) * r ^ n = r ^ (q - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast r n, ← Real.rpow_add hrp]
        congr 1; simp only [q, Nat.cast_sub hN, Nat.cast_one]; ring
      rw [hh_hom r hrp.le u, ← ENNReal.ofReal_mul (pow_nonneg hrp.le _),
        ← ENNReal.ofReal_mul (div_nonneg (hh_nn u) hq.le)]
      congr 1; rw [← hrpow]; field_simp [hq.ne']
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ballBodyIntegral_def,
      ← ENNReal.ofReal_toReal (hfin u).ne, ← ENNReal.ofReal_mul (div_nonneg (hh_nn u) hq.le),
      ← ENNReal.ofReal_mul (div_nonneg hφ0.le hq.le)]
    congr 1; simp only [G, radialFun_ballBody_rpow_eq_toReal hq hφ0 (hfin u)]
    field_simp [hq.ne', hφ0.ne']
  have hvb_pos : 0 < volume.real (Metric.ball (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos _ ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  have hlin_eq : ENNReal.ofReal (∫ x : E, h x * φ x) =
      ENNReal.ofReal ((N * volume.real (Metric.ball (0 : E) 1) / q) * φ 0) *
        ∫⁻ u : Metric.sphere (0 : E) 1, ENNReal.ofReal (G u)
          ∂TauCeti.Probability.uniformSphereMeasure E := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun x ↦ mul_nonneg (hh_nn x) (hφ_lc.isProbabilityDensity.nonneg x)),
      TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
        (f := fun x ↦ ENNReal.ofReal (h x * φ x)) ((hh_meas.mul hφ_meas).ennreal_ofReal),
      lintegral_congr hIoi_eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have htoS : (volume : Measure E).toSphere =
        ENNReal.ofReal (N * volume.real (Metric.ball (0 : E) 1)) •
          TauCeti.Probability.uniformSphereMeasure E := by
      rw [TauCeti.Probability.uniformSphereMeasure_def, smul_smul, Measure.toSphere_apply_univ,
        show (N : ℝ≥0∞) * volume (Metric.ball (0 : E) 1) =
          ENNReal.ofReal (N * volume.real (Metric.ball (0 : E) 1)) by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, Measure.real,
            ENNReal.ofReal_toReal Metric.isBounded_ball.measure_lt_top.ne],
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (mul_pos (Nat.cast_pos.mpr hN) hvb_pos)).ne'
          ENNReal.ofReal_ne_top, one_smul]
    rw [htoS, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul (div_nonneg hφ0.le hq.le)]
    congr 2; ring
  have hconst_pos : 0 < (N * volume.real (Metric.ball (0 : E) 1) / q) * φ 0 := by positivity
  have hG_int : Integrable G (TauCeti.Probability.uniformSphereMeasure E) :=
    ⟨hG_meas.aestronglyMeasurable, by
      rw [HasFiniteIntegral]
      simpa [Real.eNorm_eq_ofReal (hG_nn _)] using lt_top_iff_ne_top.mpr fun htop ↦ by
        rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hconst_pos).ne'] at hlin_eq
        exact ENNReal.ofReal_ne_top hlin_eq⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hG_int (ae_of_all _ hG_nn),
    ← ENNReal.ofReal_mul hconst_pos.le] at hlin_eq
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun x ↦ mul_nonneg (hh_nn x) (hφ_lc.isProbabilityDensity.nonneg x))
    (mul_nonneg hconst_pos.le (integral_nonneg hG_nn))).mp hlin_eq

end PolarBallBody

section PolarGaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma integrableOn_ballBody_isotropicGaussianPDF {p : ℝ} (hp : 0 < p) {u : E}
    (hu : u ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ p * t ^ (p - 1) * InformationTheory.isotropicGaussianPDF (1 : ℝ)
      (t • u)) (Ioi 0) := by
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hb : 0 < ‖u‖ ^ 2 / 2 := by positivity
  exact ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := (2 : ℝ)) (s := p - 1)
    (b := ‖u‖ ^ 2 / 2) (by linarith) two_pos hb).const_mul
    (p * (2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2))).congr
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
      simp only [InformationTheory.isotropicGaussianPDF_apply one_pos, mul_one, norm_smul,
        Real.norm_of_nonneg (mem_Ioi.mp ht).le, mul_pow, Real.rpow_two]; ring_nf)

/-- Exact radial function of Keith Ball's body `ballBody p (isotropicGaussianPDF 1)` for `p > 0`
and `u ≠ 0`: $\rho_{K_p(\gamma)}(u) = (2^{p/2} \Gamma(p/2 + 1))^{1/p} \|u\|^{-1}$. -/
theorem radialFun_ballBody_isotropicGaussianPDF {p : ℝ} (hp : 0 < p) {u : E} (hu : u ≠ 0) :
    radialFun (ballBody p (InformationTheory.isotropicGaussianPDF (1 : ℝ))) u =
      (2 ^ (p / 2) * Real.Gamma (p / 2 + 1)) ^ (1 / p) * ‖u‖⁻¹ := by
  let γ : E → ℝ := InformationTheory.isotropicGaussianPDF 1
  have hγ0 : 0 < γ 0 := InformationTheory.isotropicGaussianPDF_pos one_pos 0
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hb : 0 < ‖u‖ ^ 2 / 2 := by positivity
  have hint_ray := integrableOn_ballBody_isotropicGaussianPDF hp hu
  rw [radialFun_ballBody_eq_integral hp hγ0
    (fun _ _ ↦ InformationTheory.isotropicGaussianPDF_nonneg 1 _) hint_ray]
  have hval : ∫ t in Ioi (0 : ℝ), p * t ^ (p - 1) * γ (t • u) =
      (2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * (2 ^ (p / 2) * Real.Gamma (p / 2 + 1)) *
        ‖u‖ ^ (-p) := by
    have heq' : ∀ t ∈ Ioi (0 : ℝ), p * t ^ (p - 1) * γ (t • u) =
        (p * (2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
          (t ^ (p - 1) * Real.exp (-(‖u‖ ^ 2 / 2) * t ^ (2 : ℝ))) := fun t ht ↦ by
      simp only [γ, InformationTheory.isotropicGaussianPDF_apply one_pos, mul_one, norm_smul,
        Real.norm_of_nonneg (mem_Ioi.mp ht).le, mul_pow, Real.rpow_two]; ring_nf
    rw [setIntegral_congr_fun measurableSet_Ioi heq', integral_const_mul,
      integral_rpow_mul_exp_neg_mul_rpow two_pos (by linarith) hb]
    have hgam : p * (1 / 2 : ℝ) * Real.Gamma ((p - 1 + 1) / 2) = Real.Gamma (p / 2 + 1) := by
      rw [sub_add_cancel, Real.Gamma_add_one (by linarith)]; ring
    have hpow : (‖u‖ ^ 2 / 2) ^ (-(p - 1 + 1) / 2) = ‖u‖ ^ (-p) * 2 ^ (p / 2) := by
      rw [sub_add_cancel, div_eq_mul_inv, Real.mul_rpow (sq_nonneg _) (by positivity),
        ← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_mul hun.le, Real.inv_rpow two_pos.le,
        ← Real.rpow_neg two_pos.le]
      congr 1 <;> [congr 1; congr 1] <;> ring
    calc p * (2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          ((‖u‖ ^ 2 / 2) ^ (-(p - 1 + 1) / 2) * (1 / 2) * Real.Gamma ((p - 1 + 1) / 2))
        = (2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            ((‖u‖ ^ 2 / 2) ^ (-(p - 1 + 1) / 2) *
              (p * (1 / 2) * Real.Gamma ((p - 1 + 1) / 2))) := by ring
      _ = _ := by rw [hgam, hpow]; ring
  rw [hval, show γ 0 = (2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) from by simp [γ],
    mul_assoc, mul_div_cancel_left₀ _ (by positivity),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hun.le _), ← Real.rpow_mul hun.le,
    show (-p) * (1 / p) = -1 by field_simp [hp.ne'], Real.rpow_neg_one]

/-- Exact Euclidean ball identification of `ballBody p (isotropicGaussianPDF 1)`:
$K_p(\gamma) = \overline{B}(0, (2^{p/2} \Gamma(p/2 + 1))^{1/p})$. -/
theorem ballBody_isotropicGaussianPDF_eq_closedBall [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {p : ℝ} (hp : 0 < p) :
    ballBody p (InformationTheory.isotropicGaussianPDF (1 : ℝ)) =
      Metric.closedBall (0 : E) ((2 ^ (p / 2) * Real.Gamma (p / 2 + 1)) ^ (1 / p)) := by
  let γ : E → ℝ := InformationTheory.isotropicGaussianPDF 1
  have hγ_lc := isLogConcaveDensity_isotropicGaussianPDF_one (E := E)
  have hγ0 : 0 < γ 0 := InformationTheory.isotropicGaussianPDF_pos one_pos 0
  set R : ℝ := (2 ^ (p / 2) * Real.Gamma (p / 2 + 1)) ^ (1 / p)
  have hR : 0 < R := by positivity
  ext x
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hx0 : x = 0
  · subst hx0; exact ⟨fun _ ↦ by simpa [norm_zero] using hR.le, fun _ ↦ zero_mem_ballBody hp γ⟩
  · have hfin := ballBodyIntegral_lt_top_of_isLogConcaveDensity hγ_lc hp hx0
    rw [mem_ballBody_iff_one_le_radialFun hp hγ0 hfin,
      radialFun_ballBody_isotropicGaussianPDF hp hx0,
      le_mul_inv_iff₀ (norm_pos_iff.mpr hx0), one_mul]

/-- **Polar Gaussian evaluation**: for any nonnegative measurable function `h : E → ℝ` homogeneous
of degree `n : ℕ` and `stdGaussian`-integrable,
$\int_E h(x)\,d\gamma_E(x) = 2^{n/2}\,\frac{\Gamma((N + n)/2)}{\Gamma(N/2)} \int_{S^{N-1}}
h(u)\,d\sigma_E(u)$. -/
theorem integral_homogeneous_stdGaussian_eq_sphere [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [Nontrivial E] {n : ℕ} {h : E → ℝ}
    (hh_meas : Measurable h) (hh_nn : ∀ x, 0 ≤ h x)
    (hh_hom : ∀ (r : ℝ), 0 ≤ r → ∀ x : E, h (r • x) = r ^ n * h x)
    (hint : Integrable h (ProbabilityTheory.stdGaussian E)) :
    ∫ x : E, h x ∂ProbabilityTheory.stdGaussian E =
      2 ^ ((n : ℝ) / 2) *
        (Real.Gamma (((Module.finrank ℝ E : ℝ) + n) / 2) /
          Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) *
        ∫ u : Metric.sphere (0 : E) 1, h u ∂TauCeti.Probability.uniformSphereMeasure E := by
  let γ : E → ℝ := InformationTheory.isotropicGaussianPDF 1
  have hγ_meas : Measurable γ :=
    (InformationTheory.contDiff_isotropicGaussianPDF 1 (k := 0)).continuous.measurable
  have hdens : ProbabilityTheory.stdGaussian E =
      volume.withDensity (fun x ↦ ENNReal.ofReal (γ x)) := by
    rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm]
    congr 1; ext x; simp [γ]
  have hint_vol : Integrable (fun x : E ↦ h x * γ x) volume :=
    ((integrable_withDensity_iff_integrable_smul₀' hγ_meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp (hdens ▸ hint)).congr
      (ae_of_all _ fun x ↦ by
        dsimp only [γ]
        rw [ENNReal.toReal_ofReal (InformationTheory.isotropicGaussianPDF_nonneg 1 x),
          smul_eq_mul, mul_comm])
  have hstd_eq : ∫ x : E, h x ∂ProbabilityTheory.stdGaussian E = ∫ x : E, h x * γ x := by
    rw [hdens, integral_withDensity_eq_integral_toReal_smul₀ hγ_meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only [γ]
      rw [ENNReal.toReal_ofReal (InformationTheory.isotropicGaussianPDF_nonneg 1 x),
        smul_eq_mul, mul_comm])
  rw [hstd_eq, integral_homogeneous_mul_density_eq_ballBody hh_meas hh_nn hh_hom hγ_meas
    (isLogConcaveDensity_isotropicGaussianPDF_one (E := E))
    (InformationTheory.isotropicGaussianPDF_pos one_pos 0) hint_vol]
  set N : ℕ := Module.finrank ℝ E
  have hN : 1 ≤ N := Module.finrank_pos
  set q : ℝ := (N : ℝ) + n
  have hq : 0 < q := by positivity
  have hsph_eq : (∫ u : Metric.sphere (0 : E) 1,
      h u * radialFun (ballBody q γ) u ^ q ∂TauCeti.Probability.uniformSphereMeasure E) =
      (2 ^ (q / 2) * Real.Gamma (q / 2 + 1)) *
        ∫ u : Metric.sphere (0 : E) 1, h u ∂TauCeti.Probability.uniformSphereMeasure E := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    have hu0 : (u : E) ≠ 0 := fun h0 ↦ by
      have hn := mem_sphere_zero_iff_norm.mp u.property; rw [h0, norm_zero] at hn; exact
          zero_ne_one hn
    dsimp only [γ]
    rw [radialFun_ballBody_isotropicGaussianPDF hq hu0,
      Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (inv_nonneg.mpr (norm_nonneg _)),
      one_div, Real.rpow_inv_rpow (by positivity) hq.ne',
      mem_sphere_zero_iff_norm.mp u.property, inv_one, Real.one_rpow, mul_one]; ring
  have hvol_ball : (N : ℝ) * volume.real (Metric.ball (0 : E) 1) =
      2 * π ^ ((N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2) := by
    have h1 := TauCeti.toSphere_volume_apply_univ (E := E)
    rw [Measure.toSphere_apply_univ] at h1
    rw [show (N : ℝ) * volume.real (Metric.ball (0 : E) 1) =
        ((N : ℝ≥0∞) * volume (Metric.ball (0 : E) 1)).toReal from by
      rw [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_natCast], h1,
      ENNReal.toReal_ofReal (by positivity)]
  have hpi : π ^ ((N : ℝ) / 2) * (2 * π) ^ (-(N : ℝ) / 2) = 2 ^ (-(N : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg (by positivity), Real.mul_rpow two_pos.le Real.pi_pos.le,
      mul_inv, mul_left_comm, mul_inv_cancel₀ (Real.rpow_pos_of_pos Real.pi_pos _).ne', mul_one,
      ← Real.rpow_neg two_pos.le]
  have htwo : (2 : ℝ) ^ (-(N : ℝ) / 2) * (2 : ℝ) ^ (q / 2) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_add two_pos]; congr 1; simp only [q]; ring
  rw [hsph_eq, hvol_ball, show γ 0 = (2 * π) ^ (-(N : ℝ) / 2) from by simp [γ, N],
    Real.Gamma_add_one (by positivity)]
  calc (2 * π ^ ((N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2) / q) * (2 * π) ^ (-(N : ℝ) / 2) *
        (2 ^ (q / 2) * (q / 2 * Real.Gamma (q / 2)) *
          ∫ u : Metric.sphere (0 : E) 1, h u ∂TauCeti.Probability.uniformSphereMeasure E)
      = (π ^ ((N : ℝ) / 2) * (2 * π) ^ (-(N : ℝ) / 2) * 2 ^ (q / 2)) *
          (Real.Gamma (q / 2) / Real.Gamma ((N : ℝ) / 2)) *
          ∫ u : Metric.sphere (0 : E) 1, h u ∂TauCeti.Probability.uniformSphereMeasure E := by
        field_simp [hq.ne']
    _ = _ := by rw [hpi, htwo]

end PolarGaussian

/-! ### 4. Ball-Body Moment Comparisons, Boundedness, Volume Bounds, and Gaussian Cases -/

section BallBodyComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Ball-body moment comparison** (Ball 1988; Brazitikos–Giannopoulos–Valettas–Vritsiou 2014,
Proposition 2.5.7): if `0 ≤ g` is measurable with `0 < g 0` and `g x ≤ M * g 0` everywhere
(`0 < M`), and `0 < p ≤ q` with finite ray integrals along `u`, then
`M ^ (q⁻¹ - p⁻¹) * radialFun (ballBody p g) u ≤ radialFun (ballBody q g) u`. -/
theorem radialFun_ballBody_le_of_le_mul_origin {p q M : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hM : 0 < M)
    {g : E → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) (hg0 : 0 < g 0)
    (hmax : ∀ x, g x ≤ M * g 0) {u : E} (hfin_p : ballBodyIntegral p g u < ⊤)
    (hfin_q : ballBodyIntegral q g u < ⊤) :
    M ^ (q⁻¹ - p⁻¹) * radialFun (ballBody p g) u ≤ radialFun (ballBody q g) u := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  set Rp : ℝ := radialFun (ballBody p g) u
  set Rq : ℝ := radialFun (ballBody q g) u
  set A : ℝ := Rp * M ^ (-p⁻¹)
  set B : ℝ := Rq * M ^ (-q⁻¹)
  have hRp_nn : 0 ≤ Rp := radialFun_nonneg _ _
  have hRq_nn : 0 ≤ Rq := radialFun_nonneg _ _
  have hA_nn : 0 ≤ A := mul_nonneg hRp_nn (Real.rpow_nonneg hM.le _)
  have hB_nn : 0 ≤ B := mul_nonneg hRq_nn (Real.rpow_nonneg hM.le _)
  rcases hA_nn.eq_or_lt with hA0 | hA_pos
  · have hRp0 : Rp = 0 := by
      nlinarith [Real.rpow_pos_of_pos hM (-p⁻¹), show Rp * M ^ (-p⁻¹) = 0 from hA0.symm]
    simp [Rp, hRp0, hRq_nn]
  let h : ℝ → ℝ := fun t ↦ g (t • u) / (M * g 0)
  have hint_fn : ∀ (r : ℝ), 0 < r → ballBodyIntegral r g u < ⊤ →
      IntegrableOn (fun t : ℝ ↦ r * t ^ (r - 1) * h t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), r * t ^ (r - 1) * h t = (ballBodyIntegral r g u).toReal / (M * g 0) :=
    fun r hr hfin_r ↦ by
      have hm_t : Measurable (fun t : ℝ ↦ r * t ^ (r - 1) * g (t • u)) :=
        (measurable_const.mul (measurable_id.pow_const _)).mul
          (hg_meas.comp (continuous_id.smul continuous_const).measurable)
      have hfin_int : IntegrableOn (fun t : ℝ ↦ r * t ^ (r - 1) * g (t • u)) (Ioi 0) :=
        ⟨hm_t.aestronglyMeasurable, by
          rw [HasFiniteIntegral, show ∫⁻ t in Ioi (0 : ℝ), ‖r * t ^ (r - 1) * g (t • u)‖ₑ =
            ballBodyIntegral r g u from by
              rw [ballBodyIntegral_def]
              exact setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ Real.eNorm_eq_ofReal
                (mul_nonneg (mul_nonneg hr.le (Real.rpow_nonneg (mem_Ioi.mp ht).le _)) (hg_nn _))]
          exact hfin_r⟩
      refine ⟨(hfin_int.div_const (M * g 0)).congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ by dsimp only [h]; ring), ?_⟩
      rw [show (fun t : ℝ ↦ r * t ^ (r - 1) * h t) =
          fun t ↦ (r * t ^ (r - 1) * g (t • u)) / (M * g 0) from funext fun _ ↦ by dsimp [h]; ring,
        integral_div, toReal_ballBodyIntegral_eq_integral hr (fun t _ ↦ hg_nn _) hfin_int]
  obtain ⟨hint_p, hval_p⟩ := hint_fn p hp hfin_p
  obtain ⟨hint_q, hval_q⟩ := hint_fn q hq hfin_q
  have hrpow_id : ∀ {R r : ℝ}, 0 ≤ R → 0 < r → (R * M ^ (-r⁻¹)) ^ r = R ^ r / M :=
    fun {R r} hR hr ↦ by
      rw [Real.mul_rpow hR (Real.rpow_nonneg hM.le _), ← Real.rpow_mul hM.le,
        neg_mul, inv_mul_cancel₀ hr.ne', Real.rpow_neg_one, div_eq_mul_inv]
  have hAp : A ^ p = ∫ t in Ioi (0 : ℝ), p * t ^ (p - 1) * h t := by
    rw [hval_p, div_mul_eq_div_div_swap, ← radialFun_ballBody_rpow_eq_toReal hp hg0 hfin_p,
      hrpow_id hRp_nn hp]
  have hBq : B ^ q = ∫ t in Ioi (0 : ℝ), q * t ^ (q - 1) * h t := by
    rw [hval_q, div_mul_eq_div_div_swap, ← radialFun_ballBody_rpow_eq_toReal hq hg0 hfin_q,
      hrpow_id hRq_nn hq]
  have hIoc_pow : ∀ (r : ℝ), 0 < r →
      IntegrableOn (fun t : ℝ ↦ r * t ^ (r - 1)) (Ioc 0 A) ∧
      ∫ t in Ioc (0 : ℝ) A, r * t ^ (r - 1) = A ^ r := fun r hr ↦
    ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le hA_nn).mp
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := A) (r := r - 1)
        (by linarith))).const_mul r, by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hA_nn,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hr.ne', sub_zero]
      field_simp [hr.ne']⟩
  obtain ⟨hioc_p, hval_ioc_p⟩ := hIoc_pow p hp
  obtain ⟨hioc_q, hval_ioc_q⟩ := hIoc_pow q hq
  have hh_01 : ∀ t : ℝ, 0 ≤ h t ∧ h t ≤ 1 := fun t ↦
    ⟨div_nonneg (hg_nn _) (mul_pos hM hg0).le, (div_le_one (mul_pos hM hg0)).mpr (hmax _)⟩
  let c : ℝ := (q / p) * A ^ (q - p)
  have hsplit_int : ∀ {F : ℝ → ℝ}, IntegrableOn F (Ioi 0) →
      ∫ t in Ioi (0 : ℝ), F t = (∫ t in Ioc (0 : ℝ) A, F t) + (∫ t in Ioi A, F t) :=
    fun {F} hF ↦ by
      rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hF.mono_set Ioc_subset_Ioi_self) (hF.mono_set (Ioi_subset_Ioi hA_nn)),
        Ioc_union_Ioi_eq_Ioi hA_nn]
  have hIoc_le : ∫ t in Ioc (0 : ℝ) A, q * t ^ (q - 1) * (1 - h t) ≤
      c * ∫ t in Ioc (0 : ℝ) A, p * t ^ (p - 1) * (1 - h t) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on
      ((hioc_q.sub (hint_q.mono_set Ioc_subset_Ioi_self)).congr
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ ↦ by
          change q * t ^ (q - 1) - q * t ^ (q - 1) * h t = _; ring))
      (((hioc_p.sub (hint_p.mono_set Ioc_subset_Ioi_self)).const_mul c).congr
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ ↦ by
          change c * (p * t ^ (p - 1) - p * t ^ (p - 1) * h t) = _; ring))
      measurableSet_Ioc fun t ht ↦ ?_
    have hpow : t ^ (q - 1) ≤ A ^ (q - p) * t ^ (p - 1) :=
      (show t ^ (q - 1) = t ^ (q - p) * t ^ (p - 1) from by
        rw [← Real.rpow_add ht.1]; congr 1; ring).trans_le (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow ht.1.le ht.2 (sub_nonneg.mpr hpq)) (Real.rpow_nonneg ht.1.le _))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hpow hq.le).trans_eq (by dsimp [c]; field_simp [hp.ne']))
      (sub_nonneg.mpr (hh_01 _).2)
  have hIoi_ge : c * ∫ t in Ioi A, p * t ^ (p - 1) * h t ≤
      ∫ t in Ioi A, q * t ^ (q - 1) * h t := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((hint_p.mono_set (Ioi_subset_Ioi hA_nn)).const_mul c)
      (hint_q.mono_set (Ioi_subset_Ioi hA_nn)) measurableSet_Ioi fun t ht ↦ ?_
    have htA : A < t := mem_Ioi.mp ht
    have ht0 : 0 < t := lt_trans hA_pos htA
    have hpow : A ^ (q - p) * t ^ (p - 1) ≤ t ^ (q - 1) :=
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hA_nn htA.le (sub_nonneg.mpr hpq))
        (Real.rpow_nonneg ht0.le _)).trans_eq (by rw [← Real.rpow_add ht0]; congr 1; ring)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((show c * (p * t ^ (p - 1)) = q * (A ^ (q - p) * t ^ (p - 1)) from by
        dsimp [c]; field_simp [hp.ne']).trans_le (mul_le_mul_of_nonneg_left hpow hq.le))
      (hh_01 t).1
  have hdiff_p : (∫ t in Ioi A, p * t ^ (p - 1) * h t) -
      ∫ t in Ioc (0 : ℝ) A, p * t ^ (p - 1) * (1 - h t) = 0 := by
    have hp_ioc : ∫ t in Ioc (0 : ℝ) A, p * t ^ (p - 1) * (1 - h t) =
        A ^ p - ∫ t in Ioc (0 : ℝ) A, p * t ^ (p - 1) * h t := by
      rw [← hval_ioc_p, ← integral_sub hioc_p (hint_p.mono_set Ioc_subset_Ioi_self)]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
    linarith [hAp, hsplit_int hint_p, hp_ioc]
  have hdiff_q : B ^ q - A ^ q =
      (∫ t in Ioi A, q * t ^ (q - 1) * h t) -
        ∫ t in Ioc (0 : ℝ) A, q * t ^ (q - 1) * (1 - h t) := by
    have hq_ioc : ∫ t in Ioc (0 : ℝ) A, q * t ^ (q - 1) * (1 - h t) =
        A ^ q - ∫ t in Ioc (0 : ℝ) A, q * t ^ (q - 1) * h t := by
      rw [← hval_ioc_q, ← integral_sub hioc_q (hint_q.mono_set Ioc_subset_Ioi_self)]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
    linarith [hBq, hsplit_int hint_q, hq_ioc]
  have hcp : c * (∫ t in Ioi A, p * t ^ (p - 1) * h t) -
      c * ∫ t in Ioc (0 : ℝ) A, p * t ^ (p - 1) * (1 - h t) = 0 := by
    rw [← mul_sub, hdiff_p, mul_zero]
  have hAB : A ≤ B := (Real.rpow_le_rpow_iff hA_nn hB_nn hq).mp
    (by linarith [hcp, hdiff_q, hIoc_le, hIoi_ge])
  refine (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg hM.le q⁻¹)).trans_eq'
    (by rw [mul_assoc, ← Real.rpow_add hM, add_comm (-p⁻¹) q⁻¹, ← sub_eq_add_neg, mul_comm Rp])
    |>.trans_eq (by rw [mul_assoc, ← Real.rpow_add hM, neg_add_cancel, Real.rpow_zero, mul_one])

/-- **Set-inclusion ball-body moment comparison**: for `0 < p ≤ q`, `0 < M`, measurable `g ≥ 0`
with `0 < g 0`, `g x ≤ M * g 0` everywhere, and finite ray integrals along every nonzero vector,
`M ^ (q⁻¹ - p⁻¹) • ballBody p g ⊆ ballBody q g`. -/
theorem smul_ballBody_subset_ballBody_of_le_mul_origin {p q M : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hM : 0 < M) {g : E → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) (hg0 : 0 < g 0)
    (hmax : ∀ x, g x ≤ M * g 0) (hfin_p : ∀ x ≠ 0, ballBodyIntegral p g x < ⊤)
    (hfin_q : ∀ x ≠ 0, ballBodyIntegral q g x < ⊤) :
    M ^ (q⁻¹ - p⁻¹) • ballBody p g ⊆ ballBody q g := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  set c : ℝ := M ^ (q⁻¹ - p⁻¹)
  have hc : 0 < c := Real.rpow_pos_of_pos hM _
  rintro y ⟨x, hx, rfl⟩
  by_cases hx0 : x = 0
  · subst hx0; simpa only [smul_zero] using zero_mem_ballBody hq g
  · have h1 : 1 ≤ radialFun (ballBody p g) x :=
      (mem_ballBody_iff_one_le_radialFun hp hg0 (hfin_p x hx0)).mp hx
    have hmon := radialFun_ballBody_le_of_le_mul_origin hp hpq hM hg_meas hg_nn hg0 hmax
      (hfin_p x hx0) (hfin_q x hx0)
    have hc_le : c ≤ radialFun (ballBody q g) x :=
      (le_mul_of_one_le_right hc.le h1).trans hmon
    exact (smul_mem_ballBody_iff_le_radialFun hq hg0 (hfin_q x hx0) hc.le).mpr hc_le

end BallBodyComparison

section BallBodyBoundednessAndVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Boundedness of Ball bodies of log-concave densities**: for any `p > 0` and any log-concave
probability density `φ : E → ℝ` with `0 < φ 0`, `ballBody p φ` is bounded. -/
theorem isBounded_ballBody_of_isLogConcaveDensity {p : ℝ} (hp : 0 < p) {φ : E → ℝ}
    (hφ_lc : IsLogConcaveDensity φ) (hφ0 : 0 < φ 0) :
    Bornology.IsBounded (ballBody p φ) := by
  obtain ⟨x₀, A, B, hA, hB, hbound⟩ := IsLogConcaveMeasure.exists_exp_decay_density
    hφ_lc.isProbabilityDensity.isProbabilityMeasure_withDensity hφ_lc.logConcave rfl
  let C : ℝ := p * A * Real.exp (B * ‖x₀‖)
  have hC : 0 < C := by positivity
  have hint_dom : IntegrableOn (fun t : ℝ ↦ C * (t ^ (p - 1) * Real.exp (-B * t))) (Ioi 0) :=
    ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := p - 1) (b := B)
      (by linarith) one_pos hB).congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi).const_mul C
  let I₀ : ℝ := ∫ t in Ioi (0 : ℝ), C * (t ^ (p - 1) * Real.exp (-B * t))
  have hI₀_nn : 0 ≤ I₀ := setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg hC.le (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le)
  have hunif : ∀ {u : E}, ‖u‖ = 1 → ballBodyIntegral p φ u ≤ ENNReal.ofReal I₀ := by
    intro u hu
    have hpt : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1) * φ (t • u)) ≤
        ENNReal.ofReal (C * (t ^ (p - 1) * Real.exp (-B * t))) := fun t ht ↦ by
      have ht_pos : 0 < t := mem_Ioi.mp ht
      have htri : t - ‖x₀‖ ≤ ‖t • u - x₀‖ := by
        simpa [norm_smul, Real.norm_of_nonneg ht_pos.le, hu] using norm_sub_norm_le (t • u) x₀
      have hφ_le : φ (t • u) ≤ A * Real.exp (-B * ‖t • u - x₀‖) :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hbound (t • u))
      have hexp_le : Real.exp (-B * ‖t • u - x₀‖) ≤ Real.exp (B * ‖x₀‖) * Real.exp (-B * t) := by
        rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
      refine ENNReal.ofReal_le_ofReal (le_trans (mul_le_mul_of_nonneg_left
        (hφ_le.trans (mul_le_mul_of_nonneg_left hexp_le hA.le))
        (mul_nonneg hp.le (Real.rpow_nonneg ht_pos.le _))) (by dsimp [C]; ring_nf; rfl))
    calc ballBodyIntegral p φ u
        ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (C * (t ^ (p - 1) * Real.exp (-B * t))) :=
          setLIntegral_mono' measurableSet_Ioi hpt
      _ = ENNReal.ofReal I₀ := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint_dom (ae_restrict_of_forall_mem
            measurableSet_Ioi fun t ht ↦ mul_nonneg hC.le (mul_nonneg
              (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le))]
  set R : ℝ := (I₀ / φ 0) ^ (1 / p)
  have hR_nn : 0 ≤ R := Real.rpow_nonneg (div_nonneg hI₀_nn hφ0.le) _
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := R)).subset fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hx0 : x = 0
  · subst hx0; simpa [norm_zero] using hR_nn
  · have hc_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let u : E := ‖x‖⁻¹ • x
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hc_pos.le, inv_mul_cancel₀ hc_pos.ne']
    have hx_eq : ‖x‖ • u = x := by
      rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
    have hmem : ENNReal.ofReal (φ 0) ≤ ENNReal.ofReal (‖x‖ ^ (-p) * I₀) := by
      calc ENNReal.ofReal (φ 0) ≤ ballBodyIntegral p φ x := hx
        _ = ballBodyIntegral p φ (‖x‖ • u) := by rw [hx_eq]
        _ = ENNReal.ofReal (‖x‖ ^ (-p)) * ballBodyIntegral p φ u :=
            ballBodyIntegral_smul hc_pos φ u
        _ ≤ ENNReal.ofReal (‖x‖ ^ (-p)) * ENNReal.ofReal I₀ :=
            mul_le_mul_right (hunif hu_norm) _
        _ = ENNReal.ofReal (‖x‖ ^ (-p) * I₀) :=
            (ENNReal.ofReal_mul (Real.rpow_nonneg hc_pos.le _)).symm
    have hle : φ 0 ≤ ‖x‖ ^ (-p) * I₀ :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hc_pos.le _) hI₀_nn)).mp hmem
    have hcp : ‖x‖ ^ p ≤ I₀ / φ 0 := by
      rw [le_div_iff₀ hφ0]
      calc ‖x‖ ^ p * φ 0 ≤ ‖x‖ ^ p * (‖x‖ ^ (-p) * I₀) :=
            mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hc_pos.le _)
        _ = (‖x‖ ^ p * ‖x‖ ^ (-p)) * I₀ := by ring
        _ = I₀ := by rw [← Real.rpow_add hc_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    calc ‖x‖ = (‖x‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul hc_pos.le, mul_one_div, div_self hp.ne', Real.rpow_one]
      _ ≤ (I₀ / φ 0) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hc_pos.le _) hcp (by positivity)

/-- **Volume lower bound for higher-order Ball bodies** (Brazitikos–Giannopoulos–Valettas–Vritsiou
2014, Proposition 2.5.8): in nontrivial dimension `N = finrank ℝ E ≥ 1`, if `N ≤ q`, `0 < M`, and
`φ : E → ℝ` is a measurable log-concave probability density with `0 < φ 0` and `φ x ≤ M * φ 0`
everywhere, then `M ^ (N * q⁻¹ - 1) / φ 0 ≤ volume.real (ballBody q φ)`. -/
theorem volume_real_ballBody_ge_of_le_mul_origin [Nontrivial E] {q M : ℝ}
    (hq : (Module.finrank ℝ E : ℝ) ≤ q) (hM : 0 < M) {φ : E → ℝ}
    (hφ_meas : Measurable φ) (hφ_lc : IsLogConcaveDensity φ) (hφ0 : 0 < φ 0)
    (hmax : ∀ x, φ x ≤ M * φ 0) :
    M ^ ((Module.finrank ℝ E : ℝ) * q⁻¹ - 1) / φ 0 ≤ volume.real (ballBody q φ) := by
  set N : ℕ := Module.finrank ℝ E
  have hN : 1 ≤ N := Module.finrank_pos
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hq_pos : 0 < q := lt_of_lt_of_le hN_pos hq
  set c : ℝ := M ^ (q⁻¹ - (N : ℝ)⁻¹)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hM _
  have hsub : c • ballBody (N : ℝ) φ ⊆ ballBody q φ :=
    smul_ballBody_subset_ballBody_of_le_mul_origin hN_pos hq hM hφ_meas
      hφ_lc.isProbabilityDensity.nonneg hφ0 hmax
      (fun _ hx0 ↦ ballBodyIntegral_lt_top_of_isLogConcaveDensity hφ_lc hN_pos hx0)
      (fun _ hx0 ↦ ballBodyIntegral_lt_top_of_isLogConcaveDensity hφ_lc hq_pos hx0)
  have hq_fin : volume (ballBody q φ) ≠ ⊤ :=
    (isBounded_ballBody_of_isLogConcaveDensity hq_pos hφ_lc hφ0).measure_lt_top.ne
  have hvol_smul : volume.real (c • ballBody (N : ℝ) φ) =
      c ^ N * volume.real (ballBody (N : ℝ) φ) := by
    rw [Measure.real, Measure.real, Measure.addHaar_smul_of_nonneg volume hc_pos.le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hc_pos.le _)]
  have hvol_N : volume.real (ballBody (N : ℝ) φ) = (φ 0)⁻¹ := by
    rw [volume_real_ballBody_finrank hφ_meas hφ_lc.isProbabilityDensity.nonneg hφ0
      hφ_lc.isProbabilityDensity.integrable, hφ_lc.isProbabilityDensity.integral_eq_one, mul_one]
  have hc_pow : c ^ N = M ^ ((N : ℝ) * q⁻¹ - 1) := by
    dsimp only [c]
    rw [← Real.rpow_natCast (M ^ (q⁻¹ - (N : ℝ)⁻¹)) N, ← Real.rpow_mul hM.le]
    congr 1; field_simp [hN_pos.ne']
  calc M ^ ((N : ℝ) * q⁻¹ - 1) / φ 0
      = c ^ N * volume.real (ballBody (N : ℝ) φ) := by
        rw [hc_pow, hvol_N, div_eq_mul_inv]
    _ = volume.real (c • ballBody (N : ℝ) φ) := hvol_smul.symm
    _ ≤ volume.real (ballBody q φ) := measureReal_mono hsub hq_fin

end BallBodyBoundednessAndVolume

section GaussianBallBodyBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Monotonicity of the radial function of the Gaussian Ball body
`ballBody p (isotropicGaussianPDF 1)` for `0 < p ≤ q`. -/
theorem radialFun_ballBody_isotropicGaussianPDF_mono {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (u : E) :
    radialFun (ballBody p (InformationTheory.isotropicGaussianPDF (1 : ℝ))) u ≤
      radialFun (ballBody q (InformationTheory.isotropicGaussianPDF (1 : ℝ))) u := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  by_cases hu0 : u = 0
  · subst hu0
    have hunb : ∀ {r : ℝ}, 0 < r →
        radialFun (ballBody r (InformationTheory.isotropicGaussianPDF (1 : ℝ))) (0 : E) = 0 :=
      fun {r} hr ↦ by
        rw [radialFun_def, show {c : ℝ | 0 ≤ c ∧ c • (0 : E) ∈
          ballBody r (InformationTheory.isotropicGaussianPDF (1 : ℝ))} = Ici (0 : ℝ) from by
            ext c; simp [zero_mem_ballBody hr _]]
        exact Real.sSup_of_not_bddAbove (not_bddAbove_Ici 0)
    rw [hunb hp, hunb hq]
  · rw [radialFun_ballBody_isotropicGaussianPDF hp hu0,
      radialFun_ballBody_isotropicGaussianPDF hq hu0]
    let γ₁ : ℝ → ℝ := InformationTheory.isotropicGaussianPDF 1
    have hγ₁_meas : Measurable γ₁ :=
      (InformationTheory.contDiff_isotropicGaussianPDF 1 (k := 0)).continuous.measurable
    have hγ₁_nn : ∀ x : ℝ, 0 ≤ γ₁ x := InformationTheory.isotropicGaussianPDF_nonneg 1
    have hγ₁_0 : 0 < γ₁ 0 := InformationTheory.isotropicGaussianPDF_pos one_pos 0
    have hγ₁_lc := isLogConcaveDensity_isotropicGaussianPDF_one (E := ℝ)
    have hγ₁_max : ∀ x : ℝ, γ₁ x ≤ 1 * γ₁ 0 := fun x ↦ by
      rw [one_mul]; simp only [γ₁, InformationTheory.isotropicGaussianPDF_apply one_pos, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero,
        mul_one]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) two_pos.le))
    have h1 := radialFun_ballBody_le_of_le_mul_origin hp hpq one_pos hγ₁_meas hγ₁_nn hγ₁_0 hγ₁_max
      (ballBodyIntegral_lt_top_of_isLogConcaveDensity hγ₁_lc hp one_ne_zero)
      (ballBodyIntegral_lt_top_of_isLogConcaveDensity hγ₁_lc hq one_ne_zero)
    rw [Real.one_rpow, one_mul,
      radialFun_ballBody_isotropicGaussianPDF (E := ℝ) hp one_ne_zero,
      radialFun_ballBody_isotropicGaussianPDF (E := ℝ) hq one_ne_zero,
      norm_one, inv_one, mul_one, mul_one] at h1
    exact mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (norm_nonneg u))

/-- Inclusion monotonicity of Gaussian Ball bodies: `ballBody p γ ⊆ ballBody q γ` for
`0 < p ≤ q`. -/
theorem ballBody_isotropicGaussianPDF_subset {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    ballBody p (InformationTheory.isotropicGaussianPDF (1 : ℝ) : E → ℝ) ⊆
      ballBody q (InformationTheory.isotropicGaussianPDF (1 : ℝ) : E → ℝ) := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  let γ : E → ℝ := InformationTheory.isotropicGaussianPDF 1
  have hγ0 : 0 < γ 0 := InformationTheory.isotropicGaussianPDF_pos one_pos 0
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0; exact zero_mem_ballBody hq γ
  · have hfin_p : ballBodyIntegral p γ x < ⊤ :=
      ballBodyIntegral_lt_top_of_integrableOn hp
        (fun _ _ ↦ InformationTheory.isotropicGaussianPDF_nonneg 1 _)
        (integrableOn_ballBody_isotropicGaussianPDF hp hx0)
    have hfin_q : ballBodyIntegral q γ x < ⊤ :=
      ballBodyIntegral_lt_top_of_integrableOn hq
        (fun _ _ ↦ InformationTheory.isotropicGaussianPDF_nonneg 1 _)
        (integrableOn_ballBody_isotropicGaussianPDF hq hx0)
    have h1 : 1 ≤ radialFun (ballBody p γ) x :=
      (mem_ballBody_iff_one_le_radialFun hp hγ0 hfin_p).mp hx
    exact (mem_ballBody_iff_one_le_radialFun hq hγ0 hfin_q).mpr
      (h1.trans (radialFun_ballBody_isotropicGaussianPDF_mono hp hpq x))

/-- Gaussian Ball-body volume lower bound: for `N = finrank ℝ E ≥ 1` and `N ≤ q`,
`(γ 0)⁻¹ ≤ volume.real (ballBody q γ)`. -/
theorem inv_origin_le_volume_real_ballBody_isotropicGaussianPDF [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {q : ℝ}
    (hq : (Module.finrank ℝ E : ℝ) ≤ q) :
    (InformationTheory.isotropicGaussianPDF (1 : ℝ) (0 : E))⁻¹ ≤
      volume.real (ballBody q (InformationTheory.isotropicGaussianPDF (1 : ℝ) : E → ℝ)) := by
  let γ : E → ℝ := InformationTheory.isotropicGaussianPDF 1
  have hγ_meas : Measurable γ :=
    (InformationTheory.contDiff_isotropicGaussianPDF 1 (k := 0)).continuous.measurable
  have hγ_max : ∀ x : E, γ x ≤ 1 * γ 0 := fun x ↦ by
    rw [one_mul]; simp only [γ, InformationTheory.isotropicGaussianPDF_apply one_pos, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero,
      mul_one]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) two_pos.le))
  simpa only [one_div, Real.one_rpow] using
    volume_real_ballBody_ge_of_le_mul_origin hq one_pos hγ_meas
    (isLogConcaveDensity_isotropicGaussianPDF_one (E := E))
    (InformationTheory.isotropicGaussianPDF_pos one_pos 0) hγ_max

private lemma one_le_two_rpow_half_mul_gamma (N : ℕ) (hN : 1 ≤ N) :
    1 ≤ (2 : ℝ) ^ ((N : ℝ) / 2) * Real.Gamma ((N : ℝ) / 2 + 1) := by
  induction N using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | m
    · omega
    · have hg : Real.Gamma ((1 : ℝ) / 2 + 1) = √π / 2 := by
        rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
      rw [Nat.cast_one, hg, show (2 : ℝ) ^ (1 / 2 : ℝ) = √2 from (Real.sqrt_eq_rpow 2).symm]
      nlinarith [Real.sqrt_pos.mpr two_pos, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.mul_self_sqrt Real.pi_pos.le, Real.sqrt_le_sqrt Real.two_le_pi]
    · norm_num
    · have ih' := ih (m + 1) (by omega) (by omega)
      have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / 2 + 1 := by positivity
      have hgam : Real.Gamma (((m + 3 : ℕ) : ℝ) / 2 + 1) =
          (((m + 1 : ℕ) : ℝ) / 2 + 1) * Real.Gamma (((m + 1 : ℕ) : ℝ) / 2 + 1) := by
        rw [show ((m + 3 : ℕ) : ℝ) / 2 + 1 = (((m + 1 : ℕ) : ℝ) / 2 + 1) + 1 by push_cast; ring,
          Real.Gamma_add_one hpos.ne']
      have htwo : (2 : ℝ) ^ (((m + 3 : ℕ) : ℝ) / 2) =
          2 * (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) := by
        rw [show ((m + 3 : ℕ) : ℝ) / 2 = 1 + ((m + 1 : ℕ) : ℝ) / 2 by push_cast; ring,
          Real.rpow_add two_pos, Real.rpow_one]
      rw [htwo, hgam]
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) * Real.Gamma (((m + 1 : ℕ) : ℝ) / 2 + 1)) *
            (2 * (((m + 1 : ℕ) : ℝ) / 2 + 1)) := mul_le_mul ih'
            (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]) zero_le_one (by positivity)
        _ = 2 * (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) *
            ((((m + 1 : ℕ) : ℝ) / 2 + 1) * Real.Gamma (((m + 1 : ℕ) : ℝ) / 2 + 1)) := by ring

/-- Scale-normalized radial lower bound for Gaussian Ball bodies: for `N = finrank ℝ E ≥ 1`,
`0 < p`, and `‖θ‖ = 1`,
`(γ 0) ^ (N⁻¹) ≤ volume.real (ballBody p γ) ^ (-N⁻¹) * radialFun (ballBody p γ) θ`. -/
theorem origin_rpow_le_volume_real_ballBody_rpow_mul_radialFun_isotropicGaussianPDF
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {p : ℝ} (hp : 0 < p) {θ : E} (hθ : ‖θ‖ = 1) :
    (InformationTheory.isotropicGaussianPDF (1 : ℝ) (0 : E)) ^ ((Module.finrank ℝ E : ℝ)⁻¹) ≤
      volume.real (ballBody p (InformationTheory.isotropicGaussianPDF (1 : ℝ) : E → ℝ)) ^
          (-(Module.finrank ℝ E : ℝ)⁻¹) *
        radialFun (ballBody p (InformationTheory.isotropicGaussianPDF (1 : ℝ))) θ := by
  let γ : E → ℝ := InformationTheory.isotropicGaussianPDF 1
  set N : ℕ := Module.finrank ℝ E
  have hN : 1 ≤ N := Module.finrank_pos
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hθ0 : θ ≠ 0 := norm_ne_zero_iff.mp (by rw [hθ]; exact one_ne_zero)
  set R : ℝ := (2 ^ (p / 2) * Real.Gamma (p / 2 + 1)) ^ (1 / p)
  have hR_pos : 0 < R := by positivity
  have hrad : radialFun (ballBody p γ) θ = R := by
    rw [radialFun_ballBody_isotropicGaussianPDF hp hθ0, hθ, inv_one, mul_one]
  have hvb_val : volume.real (Metric.ball (0 : E) 1) =
      √π ^ N / Real.Gamma ((N : ℝ) / 2 + 1) := by
    rw [Measure.real, InnerProductSpace.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have hvol : volume.real (ballBody p γ) = R ^ N * volume.real (Metric.ball (0 : E) 1) := by
    rw [ballBody_isotropicGaussianPDF_eq_closedBall hp, Measure.real,
      InnerProductSpace.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hR_pos.le, ENNReal.toReal_ofReal (by positivity), ← hvb_val]
  have hvb_pos : 0 < volume.real (Metric.ball (0 : E) 1) :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos _ ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  have hvol_eq : volume.real (ballBody p γ) ^ (-(N : ℝ)⁻¹) * R =
      (volume.real (Metric.ball (0 : E) 1)) ^ (-(N : ℝ)⁻¹) := by
    rw [hvol, Real.mul_rpow (pow_nonneg hR_pos.le N) hvb_pos.le,
      ← Real.rpow_natCast R N, ← Real.rpow_mul hR_pos.le,
      mul_neg, mul_inv_cancel₀ hN_ne, Real.rpow_neg_one,
      mul_assoc, mul_comm (volume.real (Metric.ball (0 : E) 1) ^ (-(N : ℝ)⁻¹)) R,
      ← mul_assoc, inv_mul_cancel₀ hR_pos.ne', one_mul]
  have hγ0_rpow : (γ 0) ^ (N : ℝ)⁻¹ = (2 * π) ^ (-(1 / 2 : ℝ)) := by
    dsimp only [γ]
    simp only [InformationTheory.isotropicGaussianPDF_apply one_pos, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero,
      mul_one]
    rw [← Real.rpow_mul (by positivity), show (Module.finrank ℝ E : ℝ) = N from rfl]
    congr 1; field_simp [hN_ne]
  rw [hrad, hvol_eq, hvb_val, hγ0_rpow,
    ← Real.rpow_le_rpow_iff (by positivity) (by positivity) hNpos,
    ← Real.rpow_mul (by positivity), neg_mul, show (1 / 2 : ℝ) * N = N / 2 by ring,
    ← Real.rpow_mul (by positivity), neg_mul, inv_mul_cancel₀ hN_ne, Real.rpow_neg_one,
    inv_div, Real.rpow_neg (by positivity), Real.mul_rpow two_pos.le Real.pi_pos.le,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast (π ^ (1 / 2 : ℝ)) N,
    ← Real.rpow_mul Real.pi_pos.le, show (1 / 2 : ℝ) * N = N / 2 by ring,
    div_eq_mul_inv, inv_le_iff_one_le_mul₀ (mul_pos (Real.rpow_pos_of_pos two_pos _)
      (Real.rpow_pos_of_pos Real.pi_pos _))]
  calc (1 : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) / 2) * Real.Gamma ((N : ℝ) / 2 + 1) :=
        one_le_two_rpow_half_mul_gamma N hN
    _ = (Real.Gamma ((N : ℝ) * 2⁻¹ + 1) * (π ^ ((N : ℝ) * 2⁻¹))⁻¹) *
          ((2 : ℝ) ^ ((N : ℝ) * 2⁻¹) * π ^ ((N : ℝ) * 2⁻¹)) := by
        rw [← div_eq_mul_inv]
        field_simp [(Real.rpow_pos_of_pos Real.pi_pos _).ne']

/-- **Gaussian verification of Ball-body comparison bounds** across every nontrivial
finite-dimensional real inner product space `E` and every `n ≥ 1`. -/
theorem bgvvBounds_isotropicGaussianPDF [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [Nontrivial E] {n : ℕ} (hn : 1 ≤ n) :
    let γ : E → ℝ := InformationTheory.isotropicGaussianPDF 1
    let N : ℕ := Module.finrank ℝ E
    (∀ θ : E, ‖θ‖ = 1 →
      Real.exp ((N : ℝ) / ((N : ℝ) + n) - (N : ℝ) / ((N : ℝ) + 1)) *
        radialFun (ballBody ((N : ℝ) + 1) γ) θ ≤
      radialFun (ballBody ((N : ℝ) + n) γ) θ) ∧
    (1 : ℝ) / γ 0 ≤ volume.real (ballBody ((N : ℝ) + 1) γ) ∧
    (∀ θ : E, ‖θ‖ = 1 →
      (1 : ℝ) * (γ 0) ^ ((N : ℝ)⁻¹) ≤
        volume.real (ballBody ((N : ℝ) + 1) γ) ^ (-(N : ℝ)⁻¹) *
          radialFun (ballBody ((N : ℝ) + 1) γ) θ) := by
  intro γ N
  have hN : 1 ≤ N := Module.finrank_pos
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  refine ⟨fun θ _ ↦ ?_, ?_, fun θ hθ ↦ ?_⟩
  · have hexp_le : Real.exp ((N : ℝ) / ((N : ℝ) + n) - (N : ℝ) / ((N : ℝ) + 1)) ≤ 1 := by
      rw [Real.exp_le_one_iff, sub_nonpos]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
    exact (mul_le_of_le_one_left (radialFun_nonneg _ _) hexp_le).trans
      (radialFun_ballBody_isotropicGaussianPDF_mono (by positivity) (by linarith) θ)
  · simpa only [one_div] using inv_origin_le_volume_real_ballBody_isotropicGaussianPDF (E := E)
      (q := (N : ℝ) + 1) (by linarith)
  · simpa only [one_mul] using
      origin_rpow_le_volume_real_ballBody_rpow_mul_radialFun_isotropicGaussianPDF
        (p := (N : ℝ) + 1) (by positivity) hθ

end GaussianBallBodyBounds

end Convex

end PaperLib

end
