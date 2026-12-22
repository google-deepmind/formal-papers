module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.WeakSolution
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Analysis.Sobolev.WeakDeriv.Removable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Radial `p`-Laplacian Sobolev Calculus, Ball Green Functions, and Moser Log Profiles

This module develops reusable polar integration identities on Euclidean balls and annuli,
radial `W^{1,p}_0(B_R)` Sobolev constructors for both Lipschitz (including piecewise-`C¹`) and
singular-at-the-origin radial profiles, the explicit supercritical (`p > n`) ball Green function
with its exact Dirichlet energy, weak Dirac `p`-Laplacian identity, and sharp origin pointwise
bound, and the explicit critical (`p = n`) truncated-log Moser test functions.

## Main declarations

* `MeasureTheory.integrableOn_fun_norm_ball_iff`, `MeasureTheory.setIntegral_fun_norm_ball`,
  `MeasureTheory.setIntegral_fun_norm_annulus`, `MeasureTheory.setLIntegral_fun_norm_ball`,
  `MeasureTheory.setLIntegral_fun_norm_annulus`, `MeasureTheory.ae_ball_of_ae_Ioo`,
  `MeasureTheory.integral_eq_integral_toSphere_Ioi`.
* `TauCeti.PDE.hasFDerivAt_comp_norm`, `TauCeti.PDE.radialW1p0OfLipschitz`,
  `TauCeti.PDE.value_radialW1p0OfLipschitz_ae`, `TauCeti.PDE.gradient_radialW1p0OfLipschitz_ae`,
  `TauCeti.PDE.integral_norm_gradient_rpow_radialW1p0OfLipschitz`,
  `TauCeti.PDE.radialW1p0`, `TauCeti.PDE.value_radialW1p0_ae`,
  `TauCeti.PDE.gradient_radialW1p0_ae`, `TauCeti.PDE.integral_norm_gradient_rpow_radialW1p0`.
* `TauCeti.PDE.ballGreenProfile`, `TauCeti.PDE.ballGreenEnergy`, `TauCeti.PDE.ballGreenW1p0`,
  `TauCeti.PDE.value_ballGreenW1p0_ae`, `TauCeti.PDE.gradient_ballGreenW1p0_ae`,
  `TauCeti.PDE.pLaplaceVec_gradient_ballGreenW1p0_ae`,
  `TauCeti.PDE.integral_norm_gradient_rpow_ballGreenW1p0`,
  `TauCeti.PDE.norm_gradient_rpow_ballGreenW1p0`,
  `TauCeti.PDE.pLaplacePairing_ballGreenW1p0_ofTestFunctionₗ`,
  `TauCeti.PDE.integral_inner_pLaplaceVec_gradient_ballGreenW1p0`,
  `TauCeti.PDE.abs_apply_zero_le_ballGreenEnergy_mul_norm`,
  `TauCeti.PDE.abs_apply_zero_le_ballGreenEnergy`.
* `TauCeti.PDE.moserLogProfile`, `TauCeti.PDE.moserLogW1p0`,
  `TauCeti.PDE.value_moserLogW1p0_ae`, `TauCeti.PDE.gradient_moserLogW1p0_ae`,
  `TauCeti.PDE.integral_norm_gradient_rpow_moserLogW1p0`.
* `TauCeti.PDE.ballGreenEnergy_one_two_one`, `TauCeti.PDE.ballGreenProfile_one_two_one`,
  `TauCeti.PDE.integral_norm_gradient_sq_ballGreenW1p0_one_two_one`,
  `TauCeti.PDE.integral_norm_gradient_sq_moserLogW1p0_two_exp`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Polar integration on Euclidean balls and annuli -/

namespace MeasureTheory

section PolarIntegration

private lemma nontrivial_euclideanSpace {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  infer_instance

private lemma indicator_ball_comp_norm {α : Type*} [Zero α] {n : ℕ} (R : ℝ) (g : ℝ → α) :
    (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun x ↦ g ‖x‖) =
      fun x ↦ (Iio R).indicator g ‖x‖ := by
  funext x
  by_cases hx : ‖x‖ < R
  · rw [indicator_of_mem (mem_ball_zero_iff.mpr hx), indicator_of_mem hx]
  · rw [indicator_of_notMem (mt mem_ball_zero_iff.mp hx), indicator_of_notMem hx]

private lemma indicator_annulus_comp_norm {α : Type*} [Zero α] {n : ℕ} (δ R : ℝ) (g : ℝ → α) :
    (ball (0 : EuclideanSpace ℝ (Fin n)) R \ closedBall 0 δ).indicator (fun x ↦ g ‖x‖) =
      fun x ↦ (Ioo δ R).indicator g ‖x‖ := by
  funext x
  by_cases hx : ‖x‖ ∈ Ioo δ R
  · have hmem : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R \ closedBall 0 δ :=
      ⟨mem_ball_zero_iff.mpr hx.2, mt mem_closedBall_zero_iff.mp (not_le_of_gt hx.1)⟩
    rw [indicator_of_mem hmem, indicator_of_mem hx]
  · have hnot : x ∉ ball (0 : EuclideanSpace ℝ (Fin n)) R \ closedBall 0 δ := fun h ↦
      hx ⟨lt_of_not_ge (mt mem_closedBall_zero_iff.mpr h.2), mem_ball_zero_iff.mp h.1⟩
    rw [indicator_of_notMem hnot, indicator_of_notMem hx]

/-- Integrability of a radial function on `Metric.ball 0 R ⊆ ℝⁿ` (`0 < n`) is equivalent to
integrability of `r ↦ r ^ (n - 1) * g r` on `Set.Ioc 0 R`. -/
theorem integrableOn_fun_norm_ball_iff {n : ℕ} (hn : 0 < n) (R : ℝ) (g : ℝ → ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ g ‖x‖) (ball 0 R) volume ↔
      IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * g r) (Ioc 0 R) volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  rw [integrableOn_fun_norm_addHaar, finrank_euclideanSpace_fin,
    integrableOn_congr_set_ae Ioo_ae_eq_Ioc]
  simp only [smul_eq_mul]

/-- Polar integration of a radial function over the Euclidean ball `Metric.ball 0 R ⊆ ℝⁿ`
(`0 < n`). -/
theorem setIntegral_fun_norm_ball {n : ℕ} (hn : 0 < n) (R : ℝ) (g : ℝ → ℝ) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, g ‖x‖ =
      (n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
        ∫ r in Ioc 0 R, r ^ (n - 1) * g r := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  rw [← integral_indicator measurableSet_ball, indicator_ball_comp_norm,
    integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin n))),
    finrank_euclideanSpace_fin, Measure.real_def, nsmul_eq_mul, smul_eq_mul, mul_assoc]
  congr 1
  have hrad : ∀ r ∈ Ioi (0 : ℝ),
      r ^ (n - 1) • (Iio R).indicator g r = (Ioo 0 R).indicator (fun t ↦ t ^ (n - 1) * g t) r := by
    intro r hr
    by_cases hrR : r < R
    · rw [indicator_of_mem (mem_Iio.mpr hrR), indicator_of_mem (mem_Ioo.mpr ⟨hr, hrR⟩), smul_eq_mul]
    · rw [indicator_of_notMem (mt mem_Iio.mp hrR),
        indicator_of_notMem (fun h ↦ hrR (mem_Ioo.mp h).2), smul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hrad, setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr Ioo_subset_Ioi_self, setIntegral_congr_set Ioo_ae_eq_Ioc]

/-- Polar integration of a radial function over the Euclidean annulus
`Metric.ball 0 R \ Metric.closedBall 0 δ ⊆ ℝⁿ` (`0 < n`, `0 ≤ δ`). -/
theorem setIntegral_fun_norm_annulus {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ) (R : ℝ)
    (g : ℝ → ℝ) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R \ closedBall 0 δ, g ‖x‖ =
      (n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
        ∫ r in Ioc δ R, r ^ (n - 1) * g r := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  rw [← integral_indicator (measurableSet_ball.diff measurableSet_closedBall),
    indicator_annulus_comp_norm,
    integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin n))),
    finrank_euclideanSpace_fin, Measure.real_def, nsmul_eq_mul, smul_eq_mul, mul_assoc]
  congr 1
  have hrad : ∀ r ∈ Ioi (0 : ℝ), r ^ (n - 1) • (Ioo δ R).indicator g r =
      (Ioo δ R).indicator (fun t ↦ t ^ (n - 1) * g t) r := fun r _ ↦ by
    by_cases hr : r ∈ Ioo δ R
    · rw [indicator_of_mem hr, indicator_of_mem hr, smul_eq_mul]
    · rw [indicator_of_notMem hr, indicator_of_notMem hr, smul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hrad, setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr (fun _ hr ↦ hδ.trans_lt (mem_Ioo.mp hr).1),
    setIntegral_congr_set Ioo_ae_eq_Ioc]

private lemma lintegral_fun_norm_euclidean {n : ℕ} (hn : 0 < n) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x : EuclideanSpace ℝ (Fin n), g ‖x‖ =
      (n : ℝ≥0∞) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) * g r := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
  have h1 : ∫⁻ x : EuclideanSpace ℝ (Fin n), g ‖x‖ ∂μ =
      ∫⁻ x : ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set (EuclideanSpace ℝ (Fin n))),
        g ‖x.val‖ ∂(μ.comap Subtype.val) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl fun x ↦ g ‖x‖,
      restrict_compl_singleton]
  have h2 : ∫⁻ x : ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set (EuclideanSpace ℝ (Fin n))),
        g ‖x.val‖ ∂(μ.comap Subtype.val) =
      ∫⁻ p, g p.2.val ∂(μ.toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    have hmp := μ.measurePreserving_homeomorphUnitSphereProd
    rw [finrank_euclideanSpace_fin] at hmp
    simpa [Function.comp_def] using
      hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _) (fun p ↦ g p.2.val)
  have h3 : ∫⁻ p, g p.2.val ∂(μ.toSphere.prod (Measure.volumeIoiPow (n - 1))) =
      μ.toSphere univ * ∫⁻ r : Ioi (0 : ℝ), g r.val ∂(Measure.volumeIoiPow (n - 1)) := by
    rw [lintegral_prod (fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Ioi (0 : ℝ) ↦ g p.2.val)
      (hg.comp (measurable_subtypeVal.comp measurable_snd)).aemeasurable]
    simp_rw [lintegral_const, mul_comm]
  have h4 : ∫⁻ r : Ioi (0 : ℝ), g r.val ∂(Measure.volumeIoiPow (n - 1)) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) * g r := by
    rw [Measure.volumeIoiPow,
      lintegral_withDensity_eq_lintegral_mul (Measure.comap Subtype.val volume)
        (f := fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal (r.val ^ (n - 1)))
        (g := fun r : Ioi (0 : ℝ) ↦ g r.val)
        (ENNReal.measurable_ofReal.comp (measurable_subtypeVal.pow_const _))
        (hg.comp measurable_subtypeVal)]
    simp only [Pi.mul_apply]
    exact lintegral_subtype_comap measurableSet_Ioi fun r ↦ ENNReal.ofReal (r ^ (n - 1)) * g r
  rw [h1, h2, h3, h4, μ.toSphere_apply_univ, finrank_euclideanSpace_fin]

/-- Polar Lebesgue integration (`∫⁻`) of a radial function over the Euclidean ball
`Metric.ball 0 R ⊆ ℝⁿ` (`0 < n`). -/
theorem setLIntegral_fun_norm_ball {n : ℕ} (hn : 0 < n) (R : ℝ) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, g ‖x‖ =
      (n : ℝ≥0∞) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ∫⁻ r in Ioc 0 R, ENNReal.ofReal (r ^ (n - 1)) * g r := by
  rw [← lintegral_indicator measurableSet_ball, indicator_ball_comp_norm,
    lintegral_fun_norm_euclidean hn (hg.indicator measurableSet_Iio)]
  congr 1
  have hrad : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) * (Iio R).indicator g r =
      (Ioo 0 R).indicator (fun t ↦ ENNReal.ofReal (t ^ (n - 1)) * g t) r := fun r hr ↦ by
    by_cases hrR : r < R
    · rw [indicator_of_mem (mem_Iio.mpr hrR), indicator_of_mem (mem_Ioo.mpr ⟨hr, hrR⟩)]
    · rw [indicator_of_notMem (mt mem_Iio.mp hrR),
        indicator_of_notMem (fun h ↦ hrR (mem_Ioo.mp h).2), mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi hrad, setLIntegral_indicator measurableSet_Ioo,
    inter_eq_left.mpr Ioo_subset_Ioi_self, setLIntegral_congr Ioo_ae_eq_Ioc]

/-- Polar Lebesgue integration (`∫⁻`) of a radial function over the Euclidean annulus
`Metric.ball 0 R \ Metric.closedBall 0 δ ⊆ ℝⁿ` (`0 < n`, `0 ≤ δ`). -/
theorem setLIntegral_fun_norm_annulus {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ) (R : ℝ)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) R \ closedBall 0 δ, g ‖x‖ =
      (n : ℝ≥0∞) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ∫⁻ r in Ioc δ R, ENNReal.ofReal (r ^ (n - 1)) * g r := by
  rw [← lintegral_indicator (measurableSet_ball.diff measurableSet_closedBall),
    indicator_annulus_comp_norm, lintegral_fun_norm_euclidean hn (hg.indicator measurableSet_Ioo)]
  congr 1
  have hrad : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) * (Ioo δ R).indicator g r =
      (Ioo δ R).indicator (fun t ↦ ENNReal.ofReal (t ^ (n - 1)) * g t) r := fun r _ ↦ by
    by_cases hr : r ∈ Ioo δ R
    · rw [indicator_of_mem hr, indicator_of_mem hr]
    · rw [indicator_of_notMem hr, indicator_of_notMem hr, mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi hrad, setLIntegral_indicator measurableSet_Ioo,
    inter_eq_left.mpr (fun _ hr ↦ hδ.trans_lt (mem_Ioo.mp hr).1),
    setLIntegral_congr Ioo_ae_eq_Ioc]

/-- Any property holding for Lebesgue-almost every radius `r ∈ (0, R)` holds for `‖x‖` at
Lebesgue-almost every nonzero point `x ∈ Metric.ball 0 R ⊆ ℝⁿ` (`0 < n`). -/
theorem ae_ball_of_ae_Ioo {n : ℕ} (hn : 0 < n) (R : ℝ) {P : ℝ → Prop}
    (hP : ∀ᵐ r ∂volume.restrict (Ioo 0 R), P r) :
    ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R), x ≠ 0 ∧ P ‖x‖ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  have h0 : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R), x ≠ 0 :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin n))))
  rw [ae_iff] at hP
  obtain ⟨S, hSP, hSm, hSvol⟩ := exists_measurable_superset_of_null hP
  have hS0 : volume (S ∩ Ioo 0 R) = 0 := by rwa [Measure.restrict_apply hSm] at hSvol
  have hlint : ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
      (S ∩ Ioo 0 R).indicator (fun _ ↦ (1 : ℝ≥0∞)) ‖x‖ = 0 := by
    rw [setLIntegral_fun_norm_ball hn R (measurable_const.indicator (hSm.inter measurableSet_Ioo))]
    have hinner : ∫⁻ r in Ioc 0 R,
        ENNReal.ofReal (r ^ (n - 1)) * (S ∩ Ioo 0 R).indicator (fun _ ↦ (1 : ℝ≥0∞)) r = 0 := by
      refine (lintegral_eq_zero_iff' (((ENNReal.measurable_ofReal.comp
        (measurable_id.pow_const _)).mul (measurable_const.indicator
          (hSm.inter measurableSet_Ioo))).aemeasurable)).mpr (ae_restrict_of_ae ?_)
      filter_upwards [compl_mem_ae_iff.mpr hS0] with r hr
      simp [indicator_of_notMem hr]
    rw [hinner, mul_zero]
  have hae_notMem : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R),
      ‖x‖ ∉ S ∩ Ioo 0 R := by
    have hzero := (lintegral_eq_zero_iff
      ((measurable_const.indicator (hSm.inter measurableSet_Ioo)).comp measurable_norm)).mp hlint
    filter_upwards [hzero] with x hx hmem
    simp [indicator_of_mem hmem] at hx
  filter_upwards [h0, hae_notMem, ae_restrict_mem measurableSet_ball] with x hx0 hxS hxball
  exact ⟨hx0, by_contra fun hnotP ↦
    hxS ⟨hSP hnotP, norm_pos_iff.mpr hx0, mem_ball_zero_iff.mp hxball⟩⟩

/-- Full polar disintegration of an integrable function `F : ℝⁿ → ℝ` (`0 < n`) into an iterated
integral over the unit sphere `sphere 0 1` and radius `r ∈ (0, ∞)` with weight `r ^ (n - 1)`. -/
theorem integral_eq_integral_toSphere_Ioi {n : ℕ} (hn : 0 < n)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : Integrable F volume) :
    ∫ x, F x =
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ r in Ioi (0 : ℝ), r ^ (n - 1) * F (r • (θ : EuclideanSpace ℝ (Fin n))))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  let E := EuclideanSpace ℝ (Fin n)
  let μ : Measure E := volume
  have hmp := μ.measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hmp
  let g : sphere (0 : E) 1 × Ioi (0 : ℝ) → ℝ := fun p ↦ F (p.2.val • p.1.val)
  have hcomp : g ∘ homeomorphUnitSphereProd E = fun x : ({(0 : E)}ᶜ : Set E) ↦ F x.val := by
    funext x
    simp only [g, Function.comp_apply, homeomorphUnitSphereProd_apply_fst_coe,
      homeomorphUnitSphereProd_apply_snd_coe]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr x.property), one_smul]
  have hF_comap : Integrable (fun x : ({(0 : E)}ᶜ : Set E) ↦ F x.val) (μ.comap Subtype.val) := by
    change Integrable (F ∘ Subtype.val) (μ.comap Subtype.val)
    rw [← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hF.integrableOn
  have hg_int : Integrable g (μ.toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _), hcomp]
    exact hF_comap
  calc ∫ x, F x ∂μ
      = ∫ x : ({(0 : E)}ᶜ : Set E), F x.val ∂(μ.comap Subtype.val) := by
          rw [integral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
    _ = ∫ p, g p ∂(μ.toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
          have h := hmp.integral_comp (Homeomorph.measurableEmbedding _) g
          simpa only [Function.comp_def, ← congrFun hcomp] using h
    _ = ∫ θ : sphere (0 : E) 1,
          (∫ r : Ioi (0 : ℝ), g (θ, r) ∂(Measure.volumeIoiPow (n - 1))) ∂μ.toSphere :=
          integral_prod g hg_int
    _ = ∫ θ : sphere (0 : E) 1,
          (∫ r in Ioi (0 : ℝ), r ^ (n - 1) * F (r • (θ : E))) ∂μ.toSphere := by
          refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
          simp only [g, Measure.volumeIoiPow, ENNReal.ofReal]
          rw [integral_withDensity_eq_integral_smul
              ((measurable_subtypeVal.pow_const _).real_toNNReal),
            integral_subtype_comap measurableSet_Ioi
              fun r ↦ Real.toNNReal (r ^ (n - 1)) • F (r • (θ : E))]
          refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
          rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le _), smul_eq_mul]

end PolarIntegration

end MeasureTheory

/-! ### Radial `W^{1,p}_0(B_R)` constructors, ball Green function, and Moser log profiles -/

namespace TauCeti.PDE

section RadialHelpers

/-- Chain rule for radial composition `x ↦ f ‖x‖` away from the origin in a real inner product
space `E`. -/
theorem hasFDerivAt_comp_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℝ → ℝ} {c : ℝ} {x : E} (hx : x ≠ 0) (hf : HasDerivAt f c ‖x‖) :
    HasFDerivAt (fun y : E ↦ f ‖y‖) (innerSL ℝ ((c / ‖x‖) • x)) x := by
  refine (hf.comp_hasFDerivAt x (TauCeti.hasFDerivAt_norm_of_ne hx)).congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  ring

private lemma ae_ne_zero_ball {n : ℕ} (hn : 0 < n) (R : ℝ) :
    ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R), x ≠ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  exact ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton _))

private lemma norm_radialGrad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}
    {x : E} (hx : x ≠ 0) : ‖(c / ‖x‖) • x‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (norm_pos_iff.mpr hx),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]

private lemma abs_deriv_le_of_lipschitzOn {K R : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzOnWith K f (Icc 0 R)) {r c : ℝ} (hr : r ∈ Ioo 0 (R : ℝ))
    (hc : HasDerivAt f c r) : |c| ≤ (K : ℝ) := by
  have htend : Tendsto (fun t : ℝ ↦ (t - r)⁻¹ * (f t - f r)) (𝓝[≠] r) (𝓝 c) := by
    have h0 : Tendsto (fun t : ℝ ↦ slope f r t) (𝓝[≠] r) (𝓝 c) :=
      hasDerivAt_iff_tendsto_slope.mp hc
    simp_rw [slope_def_field, div_eq_inv_mul] at h0
    exact h0
  refine le_of_tendsto htend.abs ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hr), self_mem_nhdsWithin] with t ht htr
  have hdist : |f t - f r| ≤ (K : ℝ) * |t - r| := by
    simpa [Real.dist_eq] using hf.dist_le_mul t (Ioo_subset_Icc_self ht) r (Ioo_subset_Icc_self hr)
  rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr htr)), mul_comm]
  exact hdist

private lemma radial_memLp_of_continuousOn {n : ℕ} {R : ℝ} {p : ℝ≥0∞} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 R)) :
    MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ f ‖x‖) p (volume.restrict (ball 0 R)) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  have hcont_ball : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ f ‖x‖) (ball 0 R) :=
    hf_cont.comp continuous_norm.continuousOn fun x hx ↦
      ⟨norm_nonneg x, (mem_ball_zero_iff.mp hx).le⟩
  refine MemLp.of_bound (hcont_ball.aestronglyMeasurable measurableSet_ball) M ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact hM ‖x‖ ⟨norm_nonneg x, (mem_ball_zero_iff.mp hx).le⟩

private def mkRadialW1p0 {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {f f' : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 R)) (hf_zero : f R = 0)
    (hg_mem : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ (f' ‖x‖ / ‖x‖) • x) p
      (volume.restrict (ball 0 R)))
    (hweak_raw : HasWeakFDerivOn volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩
      (fun x ↦ f ‖x‖) (fun x ↦ innerSL ℝ ((f' ‖x‖ / ‖x‖) • x))) :
    W1p0 volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ p := by
  have hu_mem : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ f ‖x‖) p (volume.restrict (ball 0 R)) :=
    radial_memLp_of_continuousOn hf_cont
  have hweak := (hweak_raw.congr_ae hu_mem.coeFn_toLp.symm).congr_ae_deriv
    (hg_mem.coeFn_toLp.mono fun _ hx ↦ congrArg (innerSL ℝ) hx.symm)
  let uW1p : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ p :=
    W1p.mk (hu_mem.toLp _) (hg_mem.toLp _) hweak
  refine ⟨uW1p, W1p.mem_w1p0Submodule_of_continuousOn_closure hp_top isBounded_ball
    (g := fun x : EuclideanSpace ℝ (Fin n) ↦ f ‖x‖) ?_ ?_
    (by rw [W1p.value_mk]; exact hu_mem.coeFn_toLp)⟩
  · exact hf_cont.comp continuous_norm.continuousOn fun x hx ↦
      ⟨norm_nonneg x, mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hx)⟩
  · intro x hx
    rw [mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hx), hf_zero]

private lemma integral_norm_gradient_rpow_of_ae_radial {n : ℕ} (hn : 0 < n) {R : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {f' : ℝ → ℝ}
    {u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ p}
    (hgrad : W1p.gradient u =ᵐ[volume.restrict (ball 0 R)] fun x ↦ (f' ‖x‖ / ‖x‖) • x) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, ‖W1p.gradient u x‖ ^ p.toReal =
      (n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
        ∫ r in Ioc 0 R, |f' r| ^ p.toReal * r ^ (n - 1) := by
  have hae : (fun x ↦ ‖W1p.gradient u x‖ ^ p.toReal)
      =ᵐ[volume.restrict (ball 0 R)] fun x ↦ |f' ‖x‖| ^ p.toReal := by
    filter_upwards [hgrad, ae_ne_zero_ball hn R] with x hxg hx0
    rw [hxg, norm_radialGrad hx0]
  rw [integral_congr_ae hae, setIntegral_fun_norm_ball hn R (fun r ↦ |f' r| ^ p.toReal)]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ mul_comm _ _

end RadialHelpers

section RadialW1p0Lipschitz

variable {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {K : ℝ≥0} {f f' : ℝ → ℝ}
  (hf_lip : LipschitzOnWith K f (Icc 0 R)) (hf_zero : f R = 0)
  (hf_deriv : ∀ᵐ r ∂volume.restrict (Ioo 0 R), HasDerivAt f (f' r) r)

/-- Construct a zero-boundary radial Sobolev function `u ∈ W^{1,p}_0(B_R)` (`0 < n`, `0 < R`,
`1 ≤ p < ∞`) from a radial profile `f` that is Lipschitz on `[0, R]`, vanishes at `R`, and has
derivative `f'` Lebesgue-almost everywhere on `(0, R)` (covering all piecewise-`C¹` radial
profiles with countably many kinks). -/
def radialW1p0OfLipschitz :
    W1p0 volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ p := by
  let E := EuclideanSpace ℝ (Fin n)
  let B : Opens E := ⟨ball 0 R, isOpen_ball⟩
  have hu_lip : LipschitzOnWith K (fun x : E ↦ f ‖x‖) (ball 0 R) := fun x hx y hy ↦ by
    have h1 := hf_lip (⟨norm_nonneg x, (mem_ball_zero_iff.mp hx).le⟩ : ‖x‖ ∈ Icc 0 R)
      (⟨norm_nonneg y, (mem_ball_zero_iff.mp hy).le⟩ : ‖y‖ ∈ Icc 0 R)
    have h2 : edist ‖x‖ ‖y‖ ≤ edist x y := by
      rw [edist_dist, edist_dist]
      exact ENNReal.ofReal_le_ofReal (abs_norm_sub_norm_le x y)
    exact h1.trans (by gcongr)
  have hu_loclip : LocallyLipschitzOn (B : Set E) (fun x : E ↦ f ‖x‖) :=
    fun x hx ↦ ⟨K, ball 0 R, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hx), hu_lip⟩
  have hderiv_ae : ∀ᵐ x ∂(volume : Measure E), x ∈ (B : Set E) →
      HasFDerivAt (fun y : E ↦ f ‖y‖) (innerSL ℝ ((f' ‖x‖ / ‖x‖) • x)) x := by
    change ∀ᵐ x ∂(volume : Measure E), x ∈ ball (0 : E) R → _
    rw [← ae_restrict_iff' isOpen_ball.measurableSet]
    filter_upwards [ae_ball_of_ae_Ioo hn R hf_deriv] with x ⟨hx0, hfx⟩
    exact hasFDerivAt_comp_norm hx0 hfx
  have hweak_raw := hu_loclip.hasWeakFDerivOn hderiv_ae
  have hg_meas :
      AEStronglyMeasurable (fun x : E ↦ (f' ‖x‖ / ‖x‖) • x) (volume.restrict (ball 0 R)) :=
    ((InnerProductSpace.toDual ℝ E).symm.continuous.comp_aestronglyMeasurable
      hweak_raw.locallyIntegrableOn_deriv.aestronglyMeasurable).congr
      (Eventually.of_forall fun x ↦ (InnerProductSpace.toDual ℝ E).symm_apply_apply _)
  have hg_mem : MemLp (fun x : E ↦ (f' ‖x‖ / ‖x‖) • x) p (volume.restrict (ball 0 R)) := by
    have : IsFiniteMeasure (volume.restrict (ball (0 : E) R)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    refine MemLp.of_bound hg_meas (K : ℝ) ?_
    filter_upwards [ae_ball_of_ae_Ioo hn R hf_deriv, ae_restrict_mem measurableSet_ball]
      with x ⟨hx0, hfx⟩ hxball
    rw [norm_radialGrad hx0]
    exact abs_deriv_le_of_lipschitzOn (R := ⟨R, hR.le⟩) hf_lip
      ⟨norm_pos_iff.mpr hx0, mem_ball_zero_iff.mp hxball⟩ hfx
  exact mkRadialW1p0 hp_top hf_lip.continuousOn hf_zero hg_mem hweak_raw

/-- Almost-everywhere value representative of `radialW1p0OfLipschitz`. -/
theorem value_radialW1p0OfLipschitz_ae :
    W1p.value (radialW1p0OfLipschitz hn hR hp_top hf_lip hf_zero hf_deriv :
        W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ p)
      =ᵐ[volume.restrict (ball 0 R)] fun x ↦ f ‖x‖ := by
  dsimp only [radialW1p0OfLipschitz, mkRadialW1p0]
  rw [W1p.value_mk]
  exact MemLp.coeFn_toLp _

/-- Almost-everywhere gradient representative of `radialW1p0OfLipschitz`. -/
theorem gradient_radialW1p0OfLipschitz_ae :
    W1p.gradient (radialW1p0OfLipschitz hn hR hp_top hf_lip hf_zero hf_deriv :
        W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ p)
      =ᵐ[volume.restrict (ball 0 R)] fun x ↦ (f' ‖x‖ / ‖x‖) • x := by
  dsimp only [radialW1p0OfLipschitz, mkRadialW1p0]
  rw [W1p.gradient_mk]
  exact MemLp.coeFn_toLp _

/-- Exact `p`-Dirichlet energy integral of `radialW1p0OfLipschitz` in polar coordinates. -/
theorem integral_norm_gradient_rpow_radialW1p0OfLipschitz :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖W1p.gradient (radialW1p0OfLipschitz hn hR hp_top hf_lip hf_zero hf_deriv :
            W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ p) x‖ ^ p.toReal =
      (n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
        ∫ r in Ioc 0 R, |f' r| ^ p.toReal * r ^ (n - 1) :=
  integral_norm_gradient_rpow_of_ae_radial hn
    (gradient_radialW1p0OfLipschitz_ae hn hR hp_top hf_lip hf_zero hf_deriv)

end RadialW1p0Lipschitz

section RadialW1p0General

variable {n : ℕ} (hn : 0 < n) {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
  {f f' : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 R)) (hf_zero : f R = 0)
  (hf_deriv : ∀ r ∈ Ioo 0 R, HasDerivAt f (f' r) r)
  (hf'_int : IntegrableOn (fun r : ℝ ↦ |f' r| ^ p.toReal * r ^ (n - 1)) (Ioc 0 R) volume)

/-- Construct a zero-boundary radial Sobolev function `u ∈ W^{1,p}_0(B_R)` (`0 < n`,
`1 ≤ p < ∞`) from a radial profile `f` that is continuous on `[0, R]`, vanishes at `R`, is
differentiable on `(0, R)` with derivative `f'`, and has finite weighted radial `L^p` energy
`∫ r in Ioc 0 R, |f' r| ^ p * r ^ (n - 1) < ∞`. Unlike `radialW1p0OfLipschitz`, `f` need not be
Lipschitz at the origin (allowing e.g. the Hölder-continuous `p > n` Green profile). -/
def radialW1p0 : W1p0 volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ p := by
  let E := EuclideanSpace ℝ (Fin n)
  let B : Opens E := ⟨ball 0 R, isOpen_ball⟩
  let u_fn : E → ℝ := fun x ↦ f ‖x‖
  let g_fn : E → E := fun x ↦ (f' ‖x‖ / ‖x‖) • x
  have hd_off : ∀ x ∈ (B : Set E) \ {0}, HasFDerivAt u_fn (innerSL ℝ (g_fn x)) x :=
    fun x ⟨hxball, hx0⟩ ↦ hasFDerivAt_comp_norm hx0
      (hf_deriv ‖x‖ ⟨norm_pos_iff.mpr hx0, mem_ball_zero_iff.mp hxball⟩)
  have hg_meas : AEStronglyMeasurable g_fn (volume.restrict (ball 0 R)) := by
    have hfderiv_meas : Measurable (fun x : E ↦ (InnerProductSpace.toDual ℝ E).symm
        (fderiv ℝ u_fn x)) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ u_fn)
    refine hfderiv_meas.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_ne_zero_ball hn R] with x hxball hx0
    rw [(hd_off x ⟨hxball, hx0⟩).fderiv]
    exact (InnerProductSpace.toDual ℝ E).symm_apply_apply (g_fn x)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hg_norm_int : Integrable (fun x : E ↦ ‖g_fn x‖ ^ p.toReal) (volume.restrict (ball 0 R)) := by
    have hrad_int : IntegrableOn (fun x : E ↦ |f' ‖x‖| ^ p.toReal) (ball 0 R) volume :=
      (integrableOn_fun_norm_ball_iff hn R (fun r ↦ |f' r| ^ p.toReal)).mpr
        (hf'_int.congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioc)
    refine hrad_int.congr ?_
    filter_upwards [ae_ne_zero_ball hn R] with x hx0
    rw [norm_radialGrad hx0]
  have hg_mem : MemLp g_fn p (volume.restrict (ball 0 R)) :=
    (integrable_norm_rpow_iff hg_meas hp0 hp_top).mp hg_norm_int
  have hU_loc : LocallyIntegrableOn (fun x ↦ innerSL ℝ (g_fn x)) (B : Set E) volume := by
    have : IsFiniteMeasure (volume.restrict (ball (0 : E) R)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hU_int : IntegrableOn (fun x ↦ innerSL ℝ (g_fn x)) (B : Set E) volume :=
      (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).integrable_comp
        (memLp_one_iff_integrable.mp (hg_mem.mono_exponent Fact.out))
    exact hU_int.locallyIntegrableOn
  have hweak_raw : HasWeakFDerivOn volume B u_fn (fun x ↦ innerSL ℝ (g_fn x)) :=
    hasWeakFDerivOn_of_hasFDerivAt_off_countable (countable_singleton 0)
      (hf_cont.comp continuous_norm.continuousOn fun x hx ↦
        ⟨norm_nonneg x, (mem_ball_zero_iff.mp hx).le⟩)
      hU_loc hd_off
  exact mkRadialW1p0 hp_top hf_cont hf_zero hg_mem hweak_raw

/-- Almost-everywhere value representative of `radialW1p0`. -/
theorem value_radialW1p0_ae :
    W1p.value (radialW1p0 hn hp_top hf_cont hf_zero hf_deriv hf'_int :
        W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ p)
      =ᵐ[volume.restrict (ball 0 R)] fun x ↦ f ‖x‖ := by
  dsimp only [radialW1p0, mkRadialW1p0]
  rw [W1p.value_mk]
  exact MemLp.coeFn_toLp _

/-- Almost-everywhere gradient representative of `radialW1p0`. -/
theorem gradient_radialW1p0_ae :
    W1p.gradient (radialW1p0 hn hp_top hf_cont hf_zero hf_deriv hf'_int :
        W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ p)
      =ᵐ[volume.restrict (ball 0 R)] fun x ↦ (f' ‖x‖ / ‖x‖) • x := by
  dsimp only [radialW1p0, mkRadialW1p0]
  rw [W1p.gradient_mk]
  exact MemLp.coeFn_toLp _

/-- Exact `p`-Dirichlet energy integral of `radialW1p0` in polar coordinates. -/
theorem integral_norm_gradient_rpow_radialW1p0 :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖W1p.gradient (radialW1p0 hn hp_top hf_cont hf_zero hf_deriv hf'_int :
            W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ p) x‖ ^ p.toReal =
      (n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
        ∫ r in Ioc 0 R, |f' r| ^ p.toReal * r ^ (n - 1) :=
  integral_norm_gradient_rpow_of_ae_radial hn
    (gradient_radialW1p0_ae hn hp_top hf_cont hf_zero hf_deriv hf'_int)

end RadialW1p0General

/-! ### Explicit supercritical (`p > n`) ball Green function and weak Dirac equation -/

section BallGreenProfile

/-- The radial profile `1 - (r / R) ^ ((p - n) / (p - 1))` of the supercritical (`p > n`)
`p`-Laplacian Green function on the ball `B_R(0) ⊆ ℝⁿ`, normalized to `1` at `0` and `0` at `R`. -/
def ballGreenProfile (n : ℕ) (p R r : ℝ) : ℝ :=
  1 - (r / R) ^ ((p - (n : ℝ)) / (p - 1))

/-- Definitional unfolding of `ballGreenProfile n p R r`. -/
theorem ballGreenProfile_def (n : ℕ) (p R r : ℝ) :
    ballGreenProfile n p R r = 1 - (r / R) ^ ((p - (n : ℝ)) / (p - 1)) := by rfl

private lemma sub_one_pos_of_nat_lt {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : (n : ℝ) < p) :
    0 < p - 1 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- At `r = 0`, `ballGreenProfile n p R 0 = 1` whenever `0 < n` and `n < p`. -/
@[simp, grind =] theorem ballGreenProfile_zero {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : (n : ℝ) < p)
    (R : ℝ) : ballGreenProfile n p R 0 = 1 := by
  simp [ballGreenProfile,
    Real.zero_rpow (div_pos (sub_pos.mpr hp) (sub_one_pos_of_nat_lt hn hp)).ne']

/-- At `r = R` (`0 < R`), `ballGreenProfile n p R R = 0`. -/
@[simp, grind =] theorem ballGreenProfile_self (n : ℕ) (p : ℝ) {R : ℝ} (hR : 0 < R) :
    ballGreenProfile n p R R = 0 := by
  simp [ballGreenProfile, div_self hR.ne']

/-- Nonnegativity `0 ≤ ballGreenProfile n p R r` for `0 < n < p` and `0 ≤ r ≤ R` (`0 < R`). -/
theorem ballGreenProfile_nonneg {n : ℕ} (hn : 0 < n) {p R r : ℝ} (hp : (n : ℝ) < p)
    (hR : 0 < R) (hr0 : 0 ≤ r) (hrR : r ≤ R) : 0 ≤ ballGreenProfile n p R r := by
  rw [ballGreenProfile, sub_nonneg]
  exact Real.rpow_le_one (div_nonneg hr0 hR.le) ((div_le_one hR).mpr hrR)
    (div_nonneg (sub_nonneg.mpr hp.le) (sub_one_pos_of_nat_lt hn hp).le)

/-- Upper bound `ballGreenProfile n p R r ≤ 1` for `0 ≤ r` and `0 < R`. -/
theorem ballGreenProfile_le_one (n : ℕ) (p : ℝ) {R r : ℝ} (hR : 0 < R) (hr0 : 0 ≤ r) :
    ballGreenProfile n p R r ≤ 1 := by
  rw [ballGreenProfile, sub_le_self_iff]
  exact Real.rpow_nonneg (div_nonneg hr0 hR.le) _

/-- The exact `p`-Dirichlet energy `n * ω_n * ((p - n) / (p - 1)) ^ (p - 1) * R ^ (n - p)` of
the supercritical (`p > n`) ball Green function on `B_R(0) ⊆ ℝⁿ`. -/
def ballGreenEnergy (n : ℕ) (p R : ℝ) : ℝ :=
  (n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
    ((p - (n : ℝ)) / (p - 1)) ^ (p - 1) * R ^ ((n : ℝ) - p)

/-- Definitional unfolding of `ballGreenEnergy n p R`. -/
theorem ballGreenEnergy_def (n : ℕ) (p R : ℝ) :
    ballGreenEnergy n p R =
      (n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
        ((p - (n : ℝ)) / (p - 1)) ^ (p - 1) * R ^ ((n : ℝ) - p) := by rfl

/-- Positivity of `ballGreenEnergy n p R` for `0 < n < p` and `0 < R`. -/
theorem ballGreenEnergy_pos {n : ℕ} (hn : 0 < n) {p R : ℝ} (hp : (n : ℝ) < p) (hR : 0 < R) :
    0 < ballGreenEnergy n p R := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp1 : 0 < p - 1 := sub_one_pos_of_nat_lt hn hp
  have hvol_pos : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hβ_pos : 0 < (p - (n : ℝ)) / (p - 1) := div_pos (sub_pos.mpr hp) hp1
  rw [ballGreenEnergy]; positivity

private lemma toReal_gt_of_nat_lt {n : ℕ} {p : ℝ≥0∞} (hp_gt : (n : ℝ≥0∞) < p) (hp_top : p ≠ ∞) :
    (n : ℝ) < p.toReal := by
  simpa [ENNReal.toReal_natCast] using ENNReal.toReal_strict_mono hp_top hp_gt

private lemma one_lt_of_pos_lt {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} (hp_gt : (n : ℝ≥0∞) < p) :
    (1 : ℝ≥0∞) < p :=
  (by exact_mod_cast hn : (1 : ℝ≥0∞) ≤ (n : ℝ≥0∞)).trans_lt hp_gt

private lemma continuousOn_ballGreenProfile {n : ℕ} (hn : 0 < n) {p R : ℝ} (hp : (n : ℝ) < p) :
    ContinuousOn (ballGreenProfile n p R) (Icc 0 R) := by
  have hβ_pos : 0 < (p - (n : ℝ)) / (p - 1) :=
    div_pos (sub_pos.mpr hp) (sub_one_pos_of_nat_lt hn hp)
  exact (continuous_const.sub ((continuous_id.div_const R).rpow_const fun _ ↦
    Or.inr hβ_pos.le)).continuousOn

private lemma hasDerivAt_ballGreenProfile {n : ℕ} (hn : 0 < n) {p R r : ℝ}
    (hp : (n : ℝ) < p) (hR : 0 < R) (hr : 0 < r) :
    HasDerivAt (ballGreenProfile n p R)
      (-(((p - (n : ℝ)) / (p - 1)) * R ^ (-((p - (n : ℝ)) / (p - 1))) *
        r ^ ((1 - (n : ℝ)) / (p - 1)))) r := by
  have hp1 : 0 < p - 1 := sub_one_pos_of_nat_lt hn hp
  set β : ℝ := (p - (n : ℝ)) / (p - 1)
  have hβ1 : β - 1 = (1 - (n : ℝ)) / (p - 1) := by dsimp only [β]; field_simp [hp1.ne']; ring
  have hrpow : HasDerivAt (fun t : ℝ ↦ (t / R) ^ β) (β * (r / R) ^ (β - 1) * (1 / R)) r :=
    (((hasDerivAt_id' r).div_const R).rpow_const (Or.inl (div_pos hr hR).ne')).congr_deriv
      (by ring)
  refine ((hasDerivAt_const r (1 : ℝ)).sub hrpow).congr_deriv ?_
  rw [zero_sub, Real.div_rpow hr.le hR.le, hβ1]
  have hRpow : R ^ (-β) = (R ^ (β - 1))⁻¹ * (1 / R) := by
    rw [← Real.rpow_neg hR.le, one_div, ← Real.rpow_neg_one R, ← Real.rpow_add hR]; congr 1; ring
  rw [div_eq_mul_inv, ← hβ1, hRpow]; ring

private lemma radial_energy_ballGreenProfile {n : ℕ} (hn : 0 < n) {p R : ℝ}
    (hp : (n : ℝ) < p) (hR : 0 < R) :
    let β := (p - (n : ℝ)) / (p - 1)
    let f' : ℝ → ℝ := fun r ↦ -(β * R ^ (-β) * r ^ ((1 - (n : ℝ)) / (p - 1)))
    IntegrableOn (fun r : ℝ ↦ |f' r| ^ p * r ^ (n - 1)) (Ioc 0 R) volume ∧
      ∫ r in Ioc 0 R, |f' r| ^ p * r ^ (n - 1) = β ^ (p - 1) * R ^ ((n : ℝ) - p) := by
  intro β f'
  have hp1 : 0 < p - 1 := sub_one_pos_of_nat_lt hn hp
  have hβ_pos : 0 < β := div_pos (sub_pos.mpr hp) hp1
  have hexp : ((1 - (n : ℝ)) / (p - 1)) * p + ((n - 1 : ℕ) : ℝ) = β - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]; dsimp only [β]; field_simp [hp1.ne']; ring
  have hconst_eq : (β * R ^ (-β)) ^ p * (R ^ β / β) = β ^ (p - 1) * R ^ ((n : ℝ) - p) := by
    rw [Real.mul_rpow hβ_pos.le (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le]
    have hβ_pow : β ^ p / β = β ^ (p - 1) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one β, ← Real.rpow_add hβ_pos]; rfl
    have hR_pow : R ^ (-β * p) * R ^ β = R ^ ((n : ℝ) - p) := by
      rw [← Real.rpow_add hR]; congr 1; dsimp only [β]; field_simp [hp1.ne']; ring
    calc β ^ p * R ^ (-β * p) * (R ^ β / β)
        = (β ^ p / β) * (R ^ (-β * p) * R ^ β) := by ring
      _ = β ^ (p - 1) * R ^ ((n : ℝ) - p) := by rw [hβ_pow, hR_pow]
  have hpt : ∀ r ∈ Ioc 0 R, |f' r| ^ p * r ^ (n - 1) =
      (β * R ^ (-β)) ^ p * r ^ (β - 1) := fun r hr ↦ by
    have hr_pos : 0 < r := hr.1
    have hnn : 0 ≤ β * R ^ (-β) * r ^ ((1 - (n : ℝ)) / (p - 1)) := by positivity
    dsimp only [f']
    rw [abs_neg, abs_of_nonneg hnn, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hr_pos.le, ← Real.rpow_natCast r (n - 1), mul_assoc,
      ← Real.rpow_add hr_pos, hexp]
  have hrpow_int : IntegrableOn (fun r : ℝ ↦ r ^ (β - 1)) (Ioc 0 R) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hmul_int : IntegrableOn (fun r : ℝ ↦ (β * R ^ (-β)) ^ p * r ^ (β - 1)) (Ioc 0 R) volume :=
    hrpow_int.const_mul ((β * R ^ (-β)) ^ p)
  refine ⟨hmul_int.congr_fun (fun r hr ↦ (hpt r hr).symm) measurableSet_Ioc, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc hpt, integral_const_mul,
    ← intervalIntegral.integral_of_le hR.le, integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith), sub_zero, show β - 1 + 1 = β by ring, hconst_eq]

end BallGreenProfile

section BallGreenW1p0

variable {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hp_gt : (n : ℝ≥0∞) < p) (hp_top : p ≠ ∞) {R : ℝ} (hR : 0 < R)

/-- **The explicit supercritical (`p > n`) ball Green function `ballGreenW1p0`** in
`W^{1,p}_0(B_R(0))` (`0 < n`, `n < p < ∞`, `0 < R`), with continuous representative
`x ↦ 1 - (‖x‖ / R) ^ ((p - n) / (p - 1))`. -/
def ballGreenW1p0 :
    W1p0 volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ p :=
  radialW1p0 hn hp_top
    (continuousOn_ballGreenProfile hn (toReal_gt_of_nat_lt hp_gt hp_top))
    (ballGreenProfile_self n p.toReal hR)
    (fun _ hr ↦ hasDerivAt_ballGreenProfile hn (toReal_gt_of_nat_lt hp_gt hp_top) hR hr.1)
    (radial_energy_ballGreenProfile hn (toReal_gt_of_nat_lt hp_gt hp_top) hR).1

/-- Almost-everywhere value representative of `ballGreenW1p0`. -/
theorem value_ballGreenW1p0_ae :
    W1p.value (ballGreenW1p0 hn hp_gt hp_top hR :
        W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ p)
      =ᵐ[volume.restrict (ball 0 R)] fun x ↦ ballGreenProfile n p.toReal R ‖x‖ :=
  value_radialW1p0_ae hn hp_top _ _ _ _

/-- Almost-everywhere gradient formula for `ballGreenW1p0`. -/
theorem gradient_ballGreenW1p0_ae :
    W1p.gradient (ballGreenW1p0 hn hp_gt hp_top hR :
        W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ p)
      =ᵐ[volume.restrict (ball 0 R)] fun x ↦
        (-(((p.toReal - (n : ℝ)) / (p.toReal - 1)) *
          R ^ (-((p.toReal - (n : ℝ)) / (p.toReal - 1))) *
          ‖x‖ ^ ((1 - (n : ℝ)) / (p.toReal - 1) - 1))) • x := by
  have hg := gradient_radialW1p0_ae hn hp_top
    (continuousOn_ballGreenProfile hn (toReal_gt_of_nat_lt hp_gt hp_top))
    (ballGreenProfile_self n p.toReal hR)
    (fun _ hr ↦ hasDerivAt_ballGreenProfile hn (toReal_gt_of_nat_lt hp_gt hp_top) hR hr.1)
    (radial_energy_ballGreenProfile hn (toReal_gt_of_nat_lt hp_gt hp_top) hR).1
  filter_upwards [hg, ae_ne_zero_ball hn R] with x hxg hx0
  rw [ballGreenW1p0, hxg]
  congr 1
  rw [neg_div, mul_div_assoc, Real.rpow_sub_one (norm_pos_iff.mpr hx0).ne']

/-- Almost-everywhere nonlinear flux `J_p(∇ u_R)` of `ballGreenW1p0`. -/
theorem pLaplaceVec_gradient_ballGreenW1p0_ae :
    ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R),
      pLaplaceVec p.toReal (W1p.gradient (ballGreenW1p0 hn hp_gt hp_top hR :
          W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ p) x) =
        (-(((p.toReal - (n : ℝ)) / (p.toReal - 1)) ^ (p.toReal - 1) *
          R ^ ((n : ℝ) - p.toReal) * ‖x‖ ^ (-(n : ℝ)))) • x := by
  have hp : (n : ℝ) < p.toReal := toReal_gt_of_nat_lt hp_gt hp_top
  have hp1_pos : 0 < p.toReal - 1 := sub_one_pos_of_nat_lt hn hp
  have hp1_gt : 1 < p.toReal := sub_pos.mp hp1_pos
  filter_upwards [gradient_ballGreenW1p0_ae hn hp_gt hp_top hR, ae_ne_zero_ball hn R]
    with x hxg hx0
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  set β : ℝ := (p.toReal - (n : ℝ)) / (p.toReal - 1)
  have hβ_pos : 0 < β := div_pos (sub_pos.mpr hp) hp1_pos
  have hcoeff_nn : 0 ≤ β * R ^ (-β) * ‖x‖ ^ ((1 - (n : ℝ)) / (p.toReal - 1) - 1) := by positivity
  rw [hxg, neg_smul, pLaplaceVec_neg, pLaplaceVec_smul_of_nonneg hp1_gt hcoeff_nn x,
    pLaplaceVec_def, smul_smul, ← neg_smul]
  have hR_exp : -β * (p.toReal - 1) = (n : ℝ) - p.toReal := by
    dsimp only [β]; field_simp [hp1_pos.ne']; ring
  have hx_exp : ((1 - (n : ℝ)) / (p.toReal - 1) - 1) * (p.toReal - 1) + (p.toReal - 2) =
      -(n : ℝ) := by field_simp [hp1_pos.ne']; ring
  congr 1
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hβ_pos.le (by positivity),
    ← Real.rpow_mul hR.le, ← Real.rpow_mul hnx.le, mul_assoc, ← Real.rpow_add hnx, hR_exp, hx_exp]

/-- Exact `p`-Dirichlet energy integral of `ballGreenW1p0` on `B_R(0)`. -/
theorem integral_norm_gradient_rpow_ballGreenW1p0 :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖W1p.gradient (ballGreenW1p0 hn hp_gt hp_top hR :
            W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ p) x‖ ^ p.toReal =
      ballGreenEnergy n p.toReal R := by
  have hp : (n : ℝ) < p.toReal := toReal_gt_of_nat_lt hp_gt hp_top
  rw [ballGreenW1p0, integral_norm_gradient_rpow_radialW1p0,
    (radial_energy_ballGreenProfile hn hp hR).2, ballGreenEnergy]
  ring

/-- Norm identity `‖∇ (ballGreenW1p0)‖_{L^p(B_R)} ^ p = ballGreenEnergy n p R`. -/
theorem norm_gradient_rpow_ballGreenW1p0 :
    ‖W1p.gradient (ballGreenW1p0 hn hp_gt hp_top hR :
        W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ p)‖ ^ p.toReal =
      ballGreenEnergy n p.toReal R := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top]
  exact integral_norm_gradient_rpow_ballGreenW1p0 hn hp_gt hp_top hR

/-- **Weak Dirac `p`-Laplacian identity for `ballGreenW1p0`.** For `0 < n`, `n < p < ∞`, `0 < R`,
and every compactly supported smooth test function `φ ∈ C_c^∞(B_R(0))`,
`A_p(ballGreenW1p0, φ) = ballGreenEnergy n p R * φ 0`. -/
theorem pLaplacePairing_ballGreenW1p0_ofTestFunctionₗ
    (φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩, ℝ)) :
    pLaplacePairing
        (ballGreenW1p0 hn hp_gt hp_top hR :
          W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ p)
        (W1p.ofTestFunctionₗ volume
          ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ p φ) =
      ballGreenEnergy n p.toReal R * φ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  let E := EuclideanSpace ℝ (Fin n)
  let B : Opens E := ⟨ball 0 R, isOpen_ball⟩
  set C₀ : ℝ := ((p.toReal - (n : ℝ)) / (p.toReal - 1)) ^ (p.toReal - 1) *
    R ^ ((n : ℝ) - p.toReal)
  let F : E → ℝ := fun x ↦ ⟪(-(C₀ * ‖x‖ ^ (-(n : ℝ)))) • x, ∇ (φ : E → ℝ) x⟫_ℝ
  have hp1 : (1 : ℝ≥0∞) < p := one_lt_of_pos_lt hn hp_gt
  have hint_pair := integrable_inner_pLaplaceVec_gradient hp1 hp_top
    (ballGreenW1p0 hn hp_gt hp_top hR : W1p volume B p) (W1p.ofTestFunctionₗ volume B p φ)
  have hae_F : (fun x ↦ ⟪pLaplaceVec p.toReal
        (W1p.gradient (ballGreenW1p0 hn hp_gt hp_top hR : W1p volume B p) x),
        W1p.gradient (W1p.ofTestFunctionₗ volume B p φ) x⟫_ℝ)
      =ᵐ[volume.restrict (ball 0 R)] F := by
    filter_upwards [pLaplaceVec_gradient_ballGreenW1p0_ae hn hp_gt hp_top hR,
      gradientTestFunctionLp_apply_ae (mu := volume) (Omega := B) p φ] with x hx1 hx2
    rw [hx1, W1p.gradient_ofTestFunctionₗ, hx2]
  have hF_zero_out : ∀ x ∉ ball (0 : E) R, F x = 0 := fun x hx ↦ by
    have hxt : x ∉ tsupport (φ : E → ℝ) := fun ht ↦ hx (φ.tsupport_subset ht)
    simp [F, _root_.gradient, fderiv_of_notMem_tsupport ℝ hxt]
  have hF_ind : (ball (0 : E) R).indicator F = F :=
    indicator_eq_self.mpr fun x hx ↦ by_contra fun hnot ↦ hx (hF_zero_out x hnot)
  have hF_int : Integrable F volume := by
    have hF_intOn : IntegrableOn F (ball (0 : E) R) volume := hint_pair.congr hae_F
    rw [← hF_ind]; exact hF_intOn.integrable_indicator measurableSet_ball
  have hpair_eq : pLaplacePairing
      (ballGreenW1p0 hn hp_gt hp_top hR : W1p volume B p)
      (W1p.ofTestFunctionₗ volume B p φ) = ∫ x, F x := by
    rw [pLaplacePairing_def]
    change ∫ x in ball (0 : E) R, _ = ∫ x, F x
    rw [integral_congr_ae hae_F, ← integral_indicator measurableSet_ball, hF_ind]
  rw [hpair_eq, integral_eq_integral_toSphere_Ioi hn hF_int]
  have hinner : ∀ θ : sphere (0 : E) 1,
      ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * F (r • (θ : E)) = C₀ * φ 0 := fun θ ↦ by
    have hθ_norm : ‖(θ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
    have hφ_R : (φ : E → ℝ) (R • (θ : E)) = 0 :=
      image_eq_zero_of_notMem_tsupport fun ht ↦ by
        have hlt : ‖R • (θ : E)‖ < R := mem_ball_zero_iff.mp (φ.tsupport_subset ht)
        rw [norm_smul, Real.norm_of_nonneg hR.le, hθ_norm, mul_one] at hlt
        exact lt_irrefl R hlt
    have hpt_Ioc : ∀ r ∈ Ioc 0 R,
        r ^ (n - 1) * F (r • (θ : E)) = -C₀ * (fderiv ℝ (φ : E → ℝ) (r • (θ : E)) (θ : E)) := by
      intro r hr
      have hr_pos : 0 < r := hr.1
      have hnorm_r : ‖r • (θ : E)‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hθ_norm, mul_one]
      have hcancel : r ^ (n - 1) * (r ^ (-(n : ℝ)) * r) = 1 := by
        rw [← Real.rpow_natCast r (n - 1), ← Real.rpow_add_one hr_pos.ne' (-(n : ℝ)),
          ← Real.rpow_add hr_pos, Nat.cast_sub hn, Nat.cast_one]
        simp
      dsimp only [F]
      rw [hnorm_r, smul_smul, real_inner_smul_left, real_inner_comm, inner_gradient_left]
      linear_combination -(C₀ * fderiv ℝ (φ : E → ℝ) (r • (θ : E)) (θ : E)) * hcancel
    have hind_Ioc : ∀ r ∈ Ioi (0 : ℝ), r ^ (n - 1) * F (r • (θ : E)) =
        (Ioc 0 R).indicator (fun t ↦ t ^ (n - 1) * F (t • (θ : E))) r := fun r hr ↦ by
      by_cases hle : r ≤ R
      · have hmem : r ∈ Ioc 0 R := ⟨hr, hle⟩; rw [indicator_of_mem hmem]
      · have hnot_ioc : r ∉ Ioc 0 R := fun h ↦ hle h.2
        have hnot_ball : r • (θ : E) ∉ ball (0 : E) R := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hR.le.trans (le_of_not_ge hle)),
            hθ_norm, mul_one]
          exact not_lt.mpr (le_of_not_ge hle)
        rw [indicator_of_notMem hnot_ioc, hF_zero_out _ hnot_ball, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hind_Ioc, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr Ioc_subset_Ioi_self, setIntegral_congr_fun measurableSet_Ioc hpt_Ioc,
      ← intervalIntegral.integral_of_le hR.le]
    have hderiv_ray : ∀ t ∈ uIcc 0 R,
        HasDerivAt (fun s : ℝ ↦ -C₀ * (φ : E → ℝ) (s • (θ : E)))
          (-C₀ * (fderiv ℝ (φ : E → ℝ) (t • (θ : E)) (θ : E))) t := fun t _ ↦
      (((φ.contDiff.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t
        (by simpa using (hasDerivAt_id t).smul_const (θ : E))).const_mul (-C₀)
    have hcont_ray : Continuous (fun t : ℝ ↦ -C₀ * (fderiv ℝ (φ : E → ℝ) (t • (θ : E)) (θ : E))) :=
      continuous_const.mul (((φ.contDiff.continuous_fderiv (by simp)).comp
        (continuous_id.smul continuous_const)).clm_apply continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_ray
      (hcont_ray.intervalIntegrable 0 R), hφ_R, zero_smul]
    ring
  simp_rw [hinner]
  rw [integral_const, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin,
    Measure.real_def, smul_eq_mul, ballGreenEnergy]
  dsimp only [C₀]; ring

/-- Integral form of the weak Dirac `p`-Laplacian identity for `ballGreenW1p0`. -/
theorem integral_inner_pLaplaceVec_gradient_ballGreenW1p0
    (φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩, ℝ)) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ⟪pLaplaceVec p.toReal
          (W1p.gradient (ballGreenW1p0 hn hp_gt hp_top hR :
            W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ p) x),
          W1p.gradient (W1p.ofTestFunctionₗ volume
            ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ p φ) x⟫_ℝ =
      ballGreenEnergy n p.toReal R * φ 0 := by
  rw [← pLaplacePairing_ballGreenW1p0_ofTestFunctionₗ hn hp_gt hp_top hR φ, pLaplacePairing_def]
  rfl

include hn hp_gt hp_top hR in
/-- **Sharp Morrey–Sobolev pointwise bound at the origin (norm form).** For `0 < n`, `n < p < ∞`,
`0 < R`, and every test function `φ ∈ C_c^∞(B_R(0))`,
`|φ 0| ≤ (ballGreenEnergy n p R) ^ (-1 / p) * ‖∇ φ‖_{L^p(B_R)}`. -/
theorem abs_apply_zero_le_ballGreenEnergy_mul_norm
    (φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩, ℝ)) :
    |φ 0| ≤ (ballGreenEnergy n p.toReal R) ^ (-(1 / p.toReal)) *
      ‖W1p.gradient (W1p.ofTestFunctionₗ volume
        ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ p φ)‖ := by
  have hp : (n : ℝ) < p.toReal := toReal_gt_of_nat_lt hp_gt hp_top
  have hp1 : (1 : ℝ≥0∞) < p := one_lt_of_pos_lt hn hp_gt
  have hp_pos : 0 < p.toReal := (Nat.cast_pos.mpr hn).trans hp
  set E₀ : ℝ := ballGreenEnergy n p.toReal R
  have hE₀_pos : 0 < E₀ := ballGreenEnergy_pos hn hp hR
  have hholder := abs_pLaplacePairing_le hp1 hp_top
    (ballGreenW1p0 hn hp_gt hp_top hR :
      W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ p)
    (W1p.ofTestFunctionₗ volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ p φ)
  rw [pLaplacePairing_ballGreenW1p0_ofTestFunctionₗ hn hp_gt hp_top hR φ, abs_mul,
    abs_of_pos hE₀_pos] at hholder
  have hgrad_pow : ‖W1p.gradient (ballGreenW1p0 hn hp_gt hp_top hR :
        W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ p)‖ ^ (p.toReal - 1) =
      E₀ ^ ((p.toReal - 1) / p.toReal) := by
    have hnorm_eq : ‖W1p.gradient (ballGreenW1p0 hn hp_gt hp_top hR :
        W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ p)‖ =
        E₀ ^ (1 / p.toReal) := by
      rw [← Real.rpow_rpow_inv (norm_nonneg _) hp_pos.ne',
        norm_gradient_rpow_ballGreenW1p0 hn hp_gt hp_top hR, one_div]
    rw [hnorm_eq, ← Real.rpow_mul hE₀_pos.le, one_div_mul_eq_div]
  rw [hgrad_pow] at hholder
  have hinv_eq : E₀⁻¹ * E₀ ^ ((p.toReal - 1) / p.toReal) = E₀ ^ (-(1 / p.toReal)) := by
    rw [← Real.rpow_neg_one E₀, ← Real.rpow_add hE₀_pos]; congr 1; field_simp [hp_pos.ne']; ring
  calc |φ 0| = E₀⁻¹ * (E₀ * |φ 0|) := by field_simp [hE₀_pos.ne']
    _ ≤ E₀⁻¹ * (E₀ ^ ((p.toReal - 1) / p.toReal) *
          ‖W1p.gradient (W1p.ofTestFunctionₗ volume
            ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ p φ)‖) :=
        mul_le_mul_of_nonneg_left hholder (inv_nonneg.mpr hE₀_pos.le)
    _ = E₀ ^ (-(1 / p.toReal)) *
          ‖W1p.gradient (W1p.ofTestFunctionₗ volume
            ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ p φ)‖ := by
        rw [← mul_assoc, hinv_eq]

include hn hp_gt hp_top hR in
/-- **Sharp Morrey–Sobolev pointwise bound at the origin (integral form).** For `0 < n`,
`n < p < ∞`, `0 < R`, and every test function `φ ∈ C_c^∞(B_R(0))`,
`|φ 0| ≤ (ballGreenEnergy n p R) ^ (-1 / p) * (∫_{B_R} ‖∇ φ‖^p) ^ (1 / p)`. -/
theorem abs_apply_zero_le_ballGreenEnergy
    (φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩, ℝ)) :
    |φ 0| ≤ (ballGreenEnergy n p.toReal R) ^ (-(1 / p.toReal)) *
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖W1p.gradient (W1p.ofTestFunctionₗ volume
          ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ p φ) x‖ ^ p.toReal) ^
        (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := (Nat.cast_pos.mpr hn).trans (toReal_gt_of_nat_lt hp_gt hp_top)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hnorm : ‖W1p.gradient (W1p.ofTestFunctionₗ volume
      ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ p φ)‖ =
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖W1p.gradient (W1p.ofTestFunctionₗ volume
          ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ p φ) x‖ ^ p.toReal) ^
        (1 / p.toReal) := by
    rw [Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top, one_div,
      Real.rpow_rpow_inv (norm_nonneg _) hp_pos.ne']
  simpa only [← hnorm] using abs_apply_zero_le_ballGreenEnergy_mul_norm hn hp_gt hp_top hR φ

end BallGreenW1p0

/-! ### Explicit critical (`p = n`) truncated-log Moser test functions -/

section MoserLogProfile

/-- The truncated-logarithm radial Moser profile equal to `1` on `(-∞, δ]` and
`log (R / r) / log (R / δ)` for `δ < r`. -/
def moserLogProfile (δ R r : ℝ) : ℝ :=
  if r ≤ δ then 1 else Real.log (R / r) / Real.log (R / δ)

/-- Definitional unfolding of `moserLogProfile δ R r`. -/
theorem moserLogProfile_def (δ R r : ℝ) :
    moserLogProfile δ R r = if r ≤ δ then 1 else Real.log (R / r) / Real.log (R / δ) := by rfl

/-- On `r ≤ δ`, `moserLogProfile δ R r = 1`. -/
@[simp, grind =] theorem moserLogProfile_of_le {δ R r : ℝ} (hr : r ≤ δ) :
    moserLogProfile δ R r = 1 := by simp [moserLogProfile, hr]

/-- For `δ < r`, `moserLogProfile δ R r = Real.log (R / r) / Real.log (R / δ)`. -/
@[simp, grind =] theorem moserLogProfile_of_gt {δ R r : ℝ} (hr : δ < r) :
    moserLogProfile δ R r = Real.log (R / r) / Real.log (R / δ) := by
  simp [moserLogProfile, not_le.mpr hr]

/-- At `r = R` (`δ < R`), `moserLogProfile δ R R = 0`. -/
@[grind =] theorem moserLogProfile_self {δ R : ℝ} (hδR : δ < R) (hR : 0 < R) :
    moserLogProfile δ R R = 0 := by
  rw [moserLogProfile_of_gt hδR, div_self hR.ne', Real.log_one, zero_div]

/-- Nonnegativity `0 ≤ moserLogProfile δ R r` for `0 < δ < R` and `r ≤ R`. -/
theorem moserLogProfile_nonneg {δ R r : ℝ} (hδ : 0 < δ) (hδR : δ < R) (hrR : r ≤ R) :
    0 ≤ moserLogProfile δ R r := by
  by_cases hr : r ≤ δ
  · rw [moserLogProfile_of_le hr]; exact zero_le_one
  · push Not at hr
    rw [moserLogProfile_of_gt hr]
    exact div_nonneg (Real.log_nonneg ((one_le_div (hδ.trans hr)).mpr hrR))
      (Real.log_pos ((one_lt_div hδ).mpr hδR)).le

/-- Upper bound `moserLogProfile δ R r ≤ 1` for `0 < δ < R`. -/
theorem moserLogProfile_le_one {δ R r : ℝ} (hδ : 0 < δ) (hδR : δ < R) :
    moserLogProfile δ R r ≤ 1 := by
  by_cases hr : r ≤ δ
  · rw [moserLogProfile_of_le hr]
  · push Not at hr
    rw [moserLogProfile_of_gt hr, div_le_one (Real.log_pos ((one_lt_div hδ).mpr hδR))]
    exact Real.log_le_log (div_pos (hδ.trans hδR) (hδ.trans hr))
      (div_le_div_of_nonneg_left (hδ.trans hδR).le hδ hr.le)

private lemma moserLogProfile_lipschitzOn {δ R : ℝ} (hδ : 0 < δ) (hδR : δ < R) :
    LipschitzOnWith ⟨(δ * Real.log (R / δ))⁻¹, by
      have hlog : 0 < Real.log (R / δ) := Real.log_pos ((one_lt_div hδ).mpr hδR)
      positivity⟩ (moserLogProfile δ R) (Icc 0 R) := by
  have hR : 0 < R := hδ.trans hδR
  have hlog_pos : 0 < Real.log (R / δ) := Real.log_pos ((one_lt_div hδ).mpr hδR)
  let L : ℝ := (δ * Real.log (R / δ))⁻¹
  let g : ℝ → ℝ := fun t ↦ Real.log (R / t) / Real.log (R / δ)
  have hg_deriv : ∀ t ∈ Icc δ R, HasDerivAt g (-(1 / (t * Real.log (R / δ)))) t := fun t ht ↦ by
    have ht_pos : 0 < t := hδ.trans_le ht.1
    have h2 : HasDerivAt (fun s ↦ (Real.log R - Real.log s) / Real.log (R / δ))
        (-(t⁻¹) / Real.log (R / δ)) t := by
      simpa using ((Real.hasDerivAt_log ht_pos.ne').const_sub (Real.log R)).div_const _
    refine (h2.congr_of_eventuallyEq ?_).congr_deriv (by field_simp [ht_pos.ne', hlog_pos.ne'])
    filter_upwards [Ioi_mem_nhds ht_pos] with s (hs : 0 < s)
    dsimp only [g]; rw [Real.log_div hR.ne' hs.ne']
  have hg_lip : ∀ a ∈ Icc δ R, ∀ b ∈ Icc δ R, |g a - g b| ≤ L * |a - b| := fun a ha b hb ↦ by
    have hbound : ∀ t ∈ Icc δ R, ‖-(1 / (t * Real.log (R / δ)))‖ ≤ L := fun t ht ↦ by
      have ht_pos : 0 < t := hδ.trans_le ht.1
      rw [Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), one_div]
      exact inv_anti₀ (mul_pos hδ hlog_pos) (mul_le_mul_of_nonneg_right ht.1 hlog_pos.le)
    simpa [Real.dist_eq] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hg_deriv t ht).hasDerivWithinAt) hbound (convex_Icc δ R) hb ha
  have hclamp : ∀ x ∈ Icc 0 R, moserLogProfile δ R x = g (max x δ) := fun x _ ↦ by
    by_cases hx : x ≤ δ
    · rw [moserLogProfile_of_le hx, max_eq_right hx]; dsimp only [g]
      exact (div_self hlog_pos.ne').symm
    · push Not at hx; rw [moserLogProfile_of_gt hx, max_eq_left hx.le]
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, hclamp x hx, hclamp y hy]
  exact (hg_lip _ ⟨le_max_right x δ, max_le hx.2 hδR.le⟩ _
    ⟨le_max_right y δ, max_le hy.2 hδR.le⟩).trans
    (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs x y δ) (by positivity))

private lemma moserLogProfile_deriv_ae {δ R : ℝ} (hδ : 0 < δ) (hδR : δ < R) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R),
      HasDerivAt (moserLogProfile δ R)
        (if r ≤ δ then 0 else -(1 / (r * Real.log (R / δ)))) r := by
  have hR : 0 < R := hδ.trans hδR
  have hlog_pos : 0 < Real.log (R / δ) := Real.log_pos ((one_lt_div hδ).mpr hδR)
  have hne : ∀ᵐ r ∂volume.restrict (Ioo 0 R), r ≠ δ :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton δ))
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hne] with r hr hrδ
  rcases lt_or_gt_of_ne hrδ with hlt | hgt
  · simp only [hlt.le, ↓reduceIte]
    refine (hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with s (hs : s < δ)
    exact moserLogProfile_of_le hs.le
  · simp only [not_le.mpr hgt, ↓reduceIte]
    have hr_pos : 0 < r := hr.1
    have h1 : HasDerivAt (fun s ↦ (Real.log R - Real.log s) / Real.log (R / δ))
        (-(r⁻¹) / Real.log (R / δ)) r := by
      simpa using ((Real.hasDerivAt_log hr_pos.ne').const_sub (Real.log R)).div_const _
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv (by field_simp [hr_pos.ne', hlog_pos.ne'])
    filter_upwards [Ioi_mem_nhds hgt] with s (hs : δ < s)
    rw [moserLogProfile_of_gt hs, Real.log_div hR.ne' (hδ.trans hs).ne']

end MoserLogProfile

section MoserLogW1p0

variable {n : ℕ} (hn : 0 < n) [Fact (1 ≤ (n : ℝ≥0∞))] {δ R : ℝ} (hδ : 0 < δ) (hδR : δ < R)

/-- **The explicit critical (`p = n`) truncated-log Moser test function `moserLogW1p0`** in
`W^{1,n}_0(B_R(0))` (`0 < n`, `0 < δ < R`), equal to `1` on `B_δ(0)` and
`log (R / ‖x‖) / log (R / δ)` on `B_R(0) \ B_δ(0)`. -/
def moserLogW1p0 :
    W1p0 volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ (n : ℝ≥0∞) :=
  radialW1p0OfLipschitz hn (hδ.trans hδR) (ENNReal.natCast_ne_top n)
    (moserLogProfile_lipschitzOn hδ hδR) (moserLogProfile_self hδR (hδ.trans hδR))
    (moserLogProfile_deriv_ae hδ hδR)

/-- Almost-everywhere value representative of `moserLogW1p0`. -/
theorem value_moserLogW1p0_ae :
    W1p.value (moserLogW1p0 hn hδ hδR :
        W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ (n : ℝ≥0∞))
      =ᵐ[volume.restrict (ball 0 R)] fun x ↦ moserLogProfile δ R ‖x‖ :=
  value_radialW1p0OfLipschitz_ae hn (hδ.trans hδR) (ENNReal.natCast_ne_top n) _ _ _

/-- Almost-everywhere gradient representative of `moserLogW1p0`. -/
theorem gradient_moserLogW1p0_ae :
    W1p.gradient (moserLogW1p0 hn hδ hδR :
        W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ (n : ℝ≥0∞))
      =ᵐ[volume.restrict (ball 0 R)] fun x ↦
        if ‖x‖ ≤ δ then 0 else (-(1 / (‖x‖ ^ 2 * Real.log (R / δ)))) • x := by
  have hg := gradient_radialW1p0OfLipschitz_ae hn (hδ.trans hδR) (ENNReal.natCast_ne_top n)
    (moserLogProfile_lipschitzOn hδ hδR) (moserLogProfile_self hδR (hδ.trans hδR))
    (moserLogProfile_deriv_ae hδ hδR)
  filter_upwards [hg, ae_ne_zero_ball hn R] with x hxg hx0
  rw [moserLogW1p0, hxg]
  by_cases hx : ‖x‖ ≤ δ
  · simp [hx]
  · simp only [hx, ↓reduceIte]
    congr 1
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    have hlog : Real.log (R / δ) ≠ 0 := (Real.log_pos ((one_lt_div hδ).mpr hδR)).ne'
    field_simp [hnx, hlog]

/-- Exact critical `n`-Dirichlet energy of the truncated-log Moser test function `moserLogW1p0`:
`∫_{B_R} ‖∇ u_{δ, R}‖^n = n * ω_n * (log (R / δ)) ^ (1 - n)`. -/
theorem integral_norm_gradient_rpow_moserLogW1p0 :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖W1p.gradient (moserLogW1p0 hn hδ hδR :
            W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ (n : ℝ≥0∞)) x‖ ^
          (n : ℝ) =
      (n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
        (Real.log (R / δ)) ^ (1 - (n : ℝ)) := by
  have hlog_pos : 0 < Real.log (R / δ) := Real.log_pos ((one_lt_div hδ).mpr hδR)
  have hR : 0 < R := hδ.trans hδR
  have hbase := integral_norm_gradient_rpow_radialW1p0OfLipschitz hn hR (ENNReal.natCast_ne_top n)
    (moserLogProfile_lipschitzOn hδ hδR) (moserLogProfile_self hδR hR)
    (moserLogProfile_deriv_ae hδ hδR)
  rw [ENNReal.toReal_natCast] at hbase
  rw [moserLogW1p0, hbase]
  congr 1
  have hsplit : ∀ r ∈ Ioc 0 R,
      |(if r ≤ δ then (0 : ℝ) else -(1 / (r * Real.log (R / δ))))| ^ (n : ℝ) * r ^ (n - 1) =
        (Ioc δ R).indicator (fun t ↦ (Real.log (R / δ)) ^ (-(n : ℝ)) * t⁻¹) r := fun r hr ↦ by
    have hr_pos : 0 < r := hr.1
    by_cases hle : r ≤ δ
    · have hnot : r ∉ Ioc δ R := fun h ↦ not_lt_of_ge hle h.1
      simp only [hle, ↓reduceIte, abs_zero, Real.zero_rpow (Nat.cast_pos.mpr hn).ne', zero_mul,
        indicator_of_notMem hnot]
    · push Not at hle
      have hmem : r ∈ Ioc δ R := ⟨hle, hr.2⟩
      simp only [not_le.mpr hle, ↓reduceIte, indicator_of_mem hmem, abs_neg]
      rw [abs_of_pos (by positivity : 0 < 1 / (r * Real.log (R / δ))), Real.rpow_natCast,
        one_div, inv_pow, mul_pow, Real.rpow_neg hlog_pos.le, Real.rpow_natCast]
      have hpow : r ^ n = r ^ (n - 1) * r := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
      rw [hpow]; field_simp [hr_pos.ne', hlog_pos.ne']
  rw [setIntegral_congr_fun measurableSet_Ioc hsplit, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (Ioc_subset_Ioc_left hδ.le), integral_const_mul,
    ← intervalIntegral.integral_of_le hδR.le, integral_inv_of_pos hδ hR,
    ← Real.rpow_add_one hlog_pos.ne']
  congr 1; ring

end MoserLogW1p0

/-! ### Domain-authentic non-vacuity witnesses -/

section Witnesses

/-- In dimension `n = 1` with `p = 2` and `R = 1`, `ballGreenProfile 1 2 1 r = 1 - r`. -/
theorem ballGreenProfile_one_two_one {r : ℝ} : ballGreenProfile 1 2 1 r = 1 - r := by
  rw [ballGreenProfile, div_one]; norm_num

/-- Exact volume of the unit ball in `ℝ¹` equals `2`, giving `ballGreenEnergy 1 2 1 = 2`. -/
theorem ballGreenEnergy_one_two_one : ballGreenEnergy 1 2 1 = 2 := by
  have hvol : (volume (ball (0 : EuclideanSpace ℝ (Fin 1)) 1)).toReal = 2 := by
    rw [EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, Nat.cast_one, ENNReal.ofReal_one, one_mul, pow_one]
    have hgamma : Real.Gamma ((1 : ℝ) / 2 + 1) = (1 / 2) * √Real.pi := by
      rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    rw [hgamma, ENNReal.toReal_ofReal (by positivity)]
    have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hpi]
  rw [ballGreenEnergy, hvol]; norm_num

/-- Non-vacuity witness for `ballGreenW1p0`: in `n = 1`, `p = 2`, `R = 1` (the tent function
`1 - |x|` on `(-1, 1)`), the exact Dirichlet energy equals `2`. -/
theorem integral_norm_gradient_sq_ballGreenW1p0_one_two_one :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
        ‖W1p.gradient (ballGreenW1p0 (n := 1) (p := 2) Nat.one_pos
            (by norm_num : ((1 : ℕ) : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top zero_lt_one :
            W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin 1)) 1, isOpen_ball⟩ 2) x‖ ^ (2 : ℝ) =
      2 := by
  simpa using (integral_norm_gradient_rpow_ballGreenW1p0 (n := 1) (p := 2) Nat.one_pos
    (by norm_num : ((1 : ℕ) : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top zero_lt_one).trans
    ballGreenEnergy_one_two_one

/-- Non-vacuity witness for `moserLogW1p0`: in dimension `n = 2` on the unit disk with inner
radius `δ = exp (-1)`, the Dirichlet energy of the truncated-log Moser function equals `2 * π`. -/
theorem integral_norm_gradient_sq_moserLogW1p0_two_exp :
    let _ : Fact (1 ≤ ((2 : ℕ) : ℝ≥0∞)) := ⟨by norm_num⟩
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖W1p.gradient (moserLogW1p0 (n := 2) (R := 1) (by decide) (Real.exp_pos (-1))
            (by simp) :
            W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩ ((2 : ℕ) : ℝ≥0∞)) x‖ ^
          (2 : ℝ) = 2 * Real.pi := by
  have : Fact (1 ≤ ((2 : ℕ) : ℝ≥0∞)) := ⟨by norm_num⟩
  have hlog : Real.log (1 / Real.exp (-1)) = 1 := by
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hvol : (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal = Real.pi := by
    rw [EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, Nat.cast_ofNat, ENNReal.ofReal_one, one_pow, one_mul,
      Real.sq_sqrt Real.pi_pos.le]
    have hgamma : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by norm_num
    rw [hgamma, div_one, ENNReal.toReal_ofReal Real.pi_pos.le]
  have h := integral_norm_gradient_rpow_moserLogW1p0 (n := 2) (R := 1) (by decide)
    (Real.exp_pos (-1)) (by simp)
  simp only [Nat.cast_ofNat, hvol, hlog, Real.one_rpow, mul_one] at h
  exact h

end Witnesses

end TauCeti.PDE
