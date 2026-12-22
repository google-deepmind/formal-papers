/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Integral.HomogeneousMoments
public import PaperLib.MeasureTheory.Integral.SphereSlice

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Critical-Degree Homogeneous Sphere Rescaling and Hopf Surface Integration on $S^3$

This module establishes Wodzicki's critical-degree $(-d)$-homogeneous linear rescaling identity for
the unnormalized polar surface measure `MeasureTheory.Measure.toSphere` (`volume.toSphere`) on unit
spheres of nontrivial finite-dimensional real inner product spaces, its Euclidean diagonal scaling
and coordinate-permutation specializations on `EuclideanSpace ℝ (Fin n)`, the Hopf toroidal
parametrization of $S^3 \subset \mathbb{R}^4$ with its surface integration formula and toric
coordinate-squared simplex reductions, and explicit ellipsoidal and degree-sharpness witnesses.

## Main declarations

- `MeasureTheory.integrable_toSphere_comp_linearEquiv`,
  `MeasureTheory.integral_toSphere_comp_linearEquiv`,
  `MeasureTheory.integrable_toSphere_comp_linearEquiv_of_continuousOn`,
  `MeasureTheory.integral_toSphere_comp_linearEquiv_of_continuousOn`.
- `MeasureTheory.euclideanDiagScale`, `MeasureTheory.euclideanDiagScaleEquiv`,
  `MeasureTheory.det_euclideanDiagScale`, `MeasureTheory.integrable_toSphere_euclideanDiagScale`,
  `MeasureTheory.integral_toSphere_euclideanDiagScale`,
  `MeasureTheory.integrable_toSphere_euclideanDiagScale_of_continuousOn`,
  `MeasureTheory.integral_toSphere_euclideanDiagScale_of_continuousOn`.
- `MeasureTheory.toSphere_map_piLpCongrLeft`,
  `MeasureTheory.integrable_toSphere_comp_piLpCongrLeft_iff`,
  `MeasureTheory.integral_toSphere_comp_piLpCongrLeft`,
  `MeasureTheory.integral_toSphere_ambient_comp_piLpCongrLeft`.
- `MeasureTheory.hopfSphereMap`, `MeasureTheory.toSphere_fin_four_eq_map_hopfSphereMap`,
  `MeasureTheory.integral_toSphere_hopfSphereMap`,
  `MeasureTheory.integral_toSphere_hopfSphereMap_of_continuous`.
- `MeasureTheory.integral_toSphere_fin_four_toric`,
  `MeasureTheory.integral_toSphere_fin_four_sq_zero_mul_toric`,
  `MeasureTheory.integral_toSphere_fin_four_sq_one_mul_toric`,
  `MeasureTheory.integral_toSphere_fin_four_sq_mem_zero_one_mul_toric`,
  `MeasureTheory.integral_toSphere_fin_four_sq_two_mul_toric`,
  `MeasureTheory.integral_toSphere_fin_four_sq_three_mul_toric`,
  `MeasureTheory.integral_toSphere_fin_four_sq_mem_two_three_mul_toric`.
- `MeasureTheory.toSphere_real_univ_fin_four`,
  `MeasureTheory.integral_toSphere_fin_four_ellipsoidal_inv_sq`,
  `MeasureTheory.not_integral_toSphere_euclideanDiagScale_const_fin_four`.

## References

* Arkadiusz Bochniak, *Towards modified bimetric theories within non-product spectral geometry*,
  arXiv:2202.03765 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Metric Set
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### Section 1: Critical-degree homogeneous linear rescaling on unit spheres -/

section LinearRescaling

private lemma setIntegral_Icc_inv_mul_exp_one {c : ℝ} (hc : 0 < c) :
    ∫ r in Icc c (Real.exp 1 * c), r⁻¹ = 1 := by
  have hle : c ≤ Real.exp 1 * c := le_mul_of_one_le_left hc.le (Real.one_le_exp zero_le_one)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    integral_inv_of_pos hc (mul_pos (Real.exp_pos 1) hc), mul_div_cancel_right₀ _ hc.ne',
    Real.log_exp]

private lemma setLIntegral_Icc_ofReal_inv_mul_exp_one {c : ℝ} (hc : 0 < c) :
    ∫⁻ r in Icc c (Real.exp 1 * c), ENNReal.ofReal r⁻¹ = 1 := by
  have hcont : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Icc c (Real.exp 1 * c)) :=
    continuousOn_inv₀.mono fun r hr ↦ (hc.trans_le hr.1).ne'
  rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc,
    setIntegral_Icc_inv_mul_exp_one hc, ENNReal.ofReal_one]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  exact inv_nonneg.mpr (hc.trans_le hr.1).le

private lemma mem_shell_smul_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r) :
    (1 ≤ ‖r • v‖ ∧ ‖r • v‖ ≤ Real.exp 1) ↔ r ∈ Icc ‖v‖⁻¹ (Real.exp 1 * ‖v‖⁻¹) := by
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_smul, Real.norm_of_nonneg hr.le, mem_Icc, inv_le_iff_one_le_mul₀ hnv,
    le_mul_inv_iff₀ hnv]

private lemma pow_pred_mul_rpow_neg_finrank (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {r : ℝ} (hr : 0 < r) :
    r ^ (Module.finrank ℝ E - 1) * r ^ (-(Module.finrank ℝ E : ℝ)) = r⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_add hr, Nat.cast_sub Module.finrank_pos, Nat.cast_one,
    show (Module.finrank ℝ E : ℝ) - 1 + -(Module.finrank ℝ E : ℝ) = -1 by ring, Real.rpow_neg_one]

section InnerProductRescaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma ray_lintegral_shell_indicator {H : E → ℝ}
    (hH_hom : IsPositivelyHomogeneousOffZero (-(Module.finrank ℝ E : ℝ)) H)
    {v : E} (hv : v ≠ 0) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
        ENNReal.ofReal |({x : E | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp 1}).indicator H (r • v)|) =
      ENNReal.ofReal |H v| := by
  set K : Set E := {x : E | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp 1}
  set c : ℝ := ‖v‖⁻¹
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hv)
  have hcongr : ∀ r ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * ENNReal.ofReal |K.indicator H (r • v)| =
        (Icc c (Real.exp 1 * c)).indicator
          (fun r ↦ ENNReal.ofReal r⁻¹ * ENNReal.ofReal |H v|) r := by
    intro r (hr : 0 < r)
    by_cases hmem : r ∈ Icc c (Real.exp 1 * c)
    · rw [indicator_of_mem ((mem_shell_smul_iff hv hr).mpr hmem), indicator_of_mem hmem,
        hH_hom hv hr, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _),
        ← ENNReal.ofReal_mul (pow_nonneg hr.le _), ← mul_assoc,
        pow_pred_mul_rpow_neg_finrank E hr, ENNReal.ofReal_mul (inv_pos.mpr hr).le]
    · have hK : r • v ∉ K := fun h ↦ hmem ((mem_shell_smul_iff hv hr).mp h)
      rw [indicator_of_notMem hK, indicator_of_notMem hmem, abs_zero, ENNReal.ofReal_zero, mul_zero]
  have hsub : Icc c (Real.exp 1 * c) ⊆ Ioi (0 : ℝ) := fun _ hr ↦ hc.trans_le hr.1
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, inter_eq_self_of_subset_left hsub,
    lintegral_mul_const _ (by fun_prop), setLIntegral_Icc_ofReal_inv_mul_exp_one hc, one_mul]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma ray_integral_shell_indicator {H : E → ℝ}
    (hH_hom : IsPositivelyHomogeneousOffZero (-(Module.finrank ℝ E : ℝ)) H)
    {v : E} (hv : v ≠ 0) :
    (∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) •
        ({x : E | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp 1}).indicator H (r • v)) = H v := by
  set K : Set E := {x : E | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp 1}
  set c : ℝ := ‖v‖⁻¹
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hv)
  have hcongr : ∀ r ∈ Ioi (0 : ℝ),
      r ^ (Module.finrank ℝ E - 1) • K.indicator H (r • v) =
        (Icc c (Real.exp 1 * c)).indicator (fun r ↦ r⁻¹ * H v) r := by
    intro r (hr : 0 < r)
    by_cases hmem : r ∈ Icc c (Real.exp 1 * c)
    · rw [indicator_of_mem ((mem_shell_smul_iff hv hr).mpr hmem), indicator_of_mem hmem,
        smul_eq_mul, hH_hom hv hr, ← mul_assoc, pow_pred_mul_rpow_neg_finrank E hr]
    · have hK : r • v ∉ K := fun h ↦ hmem ((mem_shell_smul_iff hv hr).mp h)
      rw [indicator_of_notMem hK, indicator_of_notMem hmem, smul_zero]
  have hsub : Icc c (Real.exp 1 * c) ⊆ Ioi (0 : ℝ) := fun _ hr ↦ hc.trans_le hr.1
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, inter_eq_self_of_subset_left hsub,
    integral_mul_const, setIntegral_Icc_inv_mul_exp_one hc, one_mul]

private lemma integrable_shell_indicator_and_comp (T : E ≃ₗ[ℝ] E) {H : E → ℝ}
    (hH_meas : Measurable H)
    (hH_hom : IsPositivelyHomogeneousOffZero (-(Module.finrank ℝ E : ℝ)) H)
    (hH_int : Integrable (fun η : sphere (0 : E) 1 ↦ H η) (volume : Measure E).toSphere) :
    Integrable (({x : E | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp 1}).indicator H) (volume : Measure E) ∧
      Integrable (fun x : E ↦ ({x : E | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp 1}).indicator H (T x))
        (volume : Measure E) := by
  set K : Set E := {x : E | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp 1}
  have hK_meas : MeasurableSet K :=
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)).measurableSet
  set G : E → ℝ := K.indicator H
  have hG_meas : Measurable G := hH_meas.indicator hK_meas
  have hmG_abs : Measurable (fun x : E ↦ ENNReal.ofReal |G x|) :=
    (continuous_abs.measurable.comp hG_meas).ennreal_ofReal
  have hsphere_ne (u : sphere (0 : E) 1) : (u : E) ≠ 0 := fun h0 ↦ by
    have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1
  have hG_int : Integrable G (volume : Measure E) := by
    refine ⟨hG_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_eq_abs]
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hmG_abs]
    have hray (η : sphere (0 : E) 1) :
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
          ENNReal.ofReal |G (r • (η : E))|) = ENNReal.ofReal |H η| :=
      ray_lintegral_shell_indicator hH_hom (hsphere_ne η)
    simp_rw [hray]
    simpa only [hasFiniteIntegral_iff_norm, Real.norm_eq_abs] using hH_int.2
  let e : E ≃ᵐ E := T.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hmap_vol : Measure.map e (volume : Measure E) =
      ENNReal.ofReal |(LinearMap.det (T : E →ₗ[ℝ] E))⁻¹| • (volume : Measure E) :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E) T.isUnit_det'.ne_zero
  refine ⟨hG_int, (integrable_map_equiv e G).mp ?_⟩
  rw [hmap_vol]
  exact hG_int.smul_measure ENNReal.ofReal_ne_top

/-- **Critical-degree homogeneous sphere integrability under linear isomorphisms**: on any
nontrivial finite-dimensional real inner product space `E`, if `H : E → ℝ` is Borel measurable,
positively homogeneous off zero of critical degree `-finrank ℝ E`, and `volume.toSphere`-integrable
on `sphere (0 : E) 1`, then `ω ↦ H (T ω)` is `volume.toSphere`-integrable for every `T : E ≃ₗ[ℝ] E`.
-/
theorem integrable_toSphere_comp_linearEquiv (T : E ≃ₗ[ℝ] E) {H : E → ℝ}
    (hH_meas : Measurable H)
    (hH_hom : IsPositivelyHomogeneousOffZero (-(Module.finrank ℝ E : ℝ)) H)
    (hH_int : Integrable (fun η : sphere (0 : E) 1 ↦ H η) (volume : Measure E).toSphere) :
    Integrable (fun ω : sphere (0 : E) 1 ↦ H (T ω)) (volume : Measure E).toSphere := by
  let G : E → ℝ := ({x : E | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp 1}).indicator H
  have hG_meas : Measurable G := hH_meas.indicator
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)).measurableSet
  have hT_cont : Continuous T := T.toLinearMap.continuous_of_finiteDimensional
  have hmGT_abs : Measurable (fun x : E ↦ ENNReal.ofReal |G (T x)|) :=
    (continuous_abs.measurable.comp (hG_meas.comp hT_cont.measurable)).ennreal_ofReal
  have hsphere_ne (u : sphere (0 : E) 1) : (u : E) ≠ 0 := fun h0 ↦ by
    have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1
  have hGT_fin := (integrable_shell_indicator_and_comp T hH_meas hH_hom hH_int).2.2
  rw [hasFiniteIntegral_iff_norm] at hGT_fin
  simp_rw [Real.norm_eq_abs] at hGT_fin
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hmGT_abs] at hGT_fin
  refine ⟨(hH_meas.comp (hT_cont.measurable.comp measurable_subtypeVal)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_eq_abs]
  have hrayT (ω : sphere (0 : E) 1) :
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
          ENNReal.ofReal |G (T (r • (ω : E)))|) = ENNReal.ofReal |H (T ω)| := by
    simp_rw [map_smul]
    exact ray_lintegral_shell_indicator hH_hom ((map_ne_zero_iff T T.injective).mpr (hsphere_ne ω))
  simpa only [hrayT] using hGT_fin

/-- **Wodzicki's critical-degree homogeneous linear rescaling on unit spheres**: on any nontrivial
finite-dimensional real inner product space `E` of dimension `d = finrank ℝ E`, for every linear
isomorphism `T : E ≃ₗ[ℝ] E` and Borel measurable `H : E → ℝ` positively homogeneous off zero of
critical degree `-d` and integrable on `sphere (0 : E) 1`,
`∫ ω, H (T ω) ∂volume.toSphere = |det T|⁻¹ * ∫ η, H η ∂volume.toSphere`. -/
theorem integral_toSphere_comp_linearEquiv (T : E ≃ₗ[ℝ] E) {H : E → ℝ}
    (hH_meas : Measurable H)
    (hH_hom : IsPositivelyHomogeneousOffZero (-(Module.finrank ℝ E : ℝ)) H)
    (hH_int : Integrable (fun η : sphere (0 : E) 1 ↦ H η) (volume : Measure E).toSphere) :
    ∫ ω : sphere (0 : E) 1, H (T ω) ∂(volume : Measure E).toSphere =
      |LinearMap.det (T : E →ₗ[ℝ] E)|⁻¹ *
        ∫ η : sphere (0 : E) 1, H η ∂(volume : Measure E).toSphere := by
  let G : E → ℝ := ({x : E | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp 1}).indicator H
  obtain ⟨hG_int, hGT_int⟩ := integrable_shell_indicator_and_comp T hH_meas hH_hom hH_int
  have hsphere_ne (u : sphere (0 : E) 1) : (u : E) ≠ 0 := fun h0 ↦ by
    have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1
  let e : E ≃ᵐ E := T.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hmap_vol : Measure.map e (volume : Measure E) =
      ENNReal.ofReal |(LinearMap.det (T : E →ₗ[ℝ] E))⁻¹| • (volume : Measure E) :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E) T.isUnit_det'.ne_zero
  have hWay1 : ∫ u : E, G u = ∫ η : sphere (0 : E) 1, H η ∂(volume : Measure E).toSphere := by
    rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi G hG_int]
    exact integral_congr_ae (ae_of_all _ fun η ↦ ray_integral_shell_indicator hH_hom (hsphere_ne η))
  have hWay2 : ∫ x : E, G (T x) =
      ∫ ω : sphere (0 : E) 1, H (T ω) ∂(volume : Measure E).toSphere := by
    rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi (fun x ↦ G (T x)) hGT_int]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp_rw [map_smul]
    exact ray_integral_shell_indicator hH_hom ((map_ne_zero_iff T T.injective).mpr (hsphere_ne ω))
  rw [← hWay2]
  change ∫ x : E, G (e x) = _
  rw [← integral_map_equiv e G, hmap_vol, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, smul_eq_mul, hWay1]

omit [Nontrivial E] in
/-- If `H : E → ℝ` is continuous off the origin (`{0}ᶜ`), then `ω ↦ H (T ω)` is integrable on
`sphere (0 : E) 1` against `volume.toSphere` for every linear isomorphism `T : E ≃ₗ[ℝ] E`. -/
theorem integrable_toSphere_comp_linearEquiv_of_continuousOn (T : E ≃ₗ[ℝ] E) {H : E → ℝ}
    (hH_cont : ContinuousOn H ({0}ᶜ : Set E)) :
    Integrable (fun ω : sphere (0 : E) 1 ↦ H (T ω)) (volume : Measure E).toSphere := by
  have hT_cont := T.toLinearMap.continuous_of_finiteDimensional
  refine (hH_cont.comp hT_cont.continuousOn ?_).integrable_toSphere
  intro x hx
  rw [mem_compl_singleton_iff]
  refine (map_ne_zero_iff T T.injective).mpr fun h0 ↦ (zero_ne_one : (0 : ℝ) ≠ 1) ?_
  rwa [mem_sphere_zero_iff_norm, h0, norm_zero] at hx

/-- **Critical-degree homogeneous linear rescaling for functions continuous off zero**: on any
nontrivial finite-dimensional real inner product space `E`, if `H : E → ℝ` is continuous on `{0}ᶜ`
and positively homogeneous off zero of degree `-finrank ℝ E`, then for every `T : E ≃ₗ[ℝ] E`,
`∫ ω, H (T ω) ∂volume.toSphere = |det T|⁻¹ * ∫ η, H η ∂volume.toSphere`. -/
theorem integral_toSphere_comp_linearEquiv_of_continuousOn (T : E ≃ₗ[ℝ] E) {H : E → ℝ}
    (hH_cont : ContinuousOn H ({0}ᶜ : Set E))
    (hH_hom : IsPositivelyHomogeneousOffZero (-(Module.finrank ℝ E : ℝ)) H) :
    ∫ ω : sphere (0 : E) 1, H (T ω) ∂(volume : Measure E).toSphere =
      |LinearMap.det (T : E →ₗ[ℝ] E)|⁻¹ *
        ∫ η : sphere (0 : E) 1, H η ∂(volume : Measure E).toSphere := by
  classical
  let H' : E → ℝ := Function.update H 0 0
  have hH'_eq : ∀ {x : E}, x ≠ 0 → H' x = H x := fun hx ↦ Function.update_of_ne hx _ _
  have hH'_meas : Measurable H' := by
    refine measurable_of_measurable_on_compl_singleton (0 : E) ?_
    have hdom : ({x : E | x ≠ 0}).domRestrict H' = ({0}ᶜ : Set E).domRestrict H := by
      ext ⟨x, hx⟩; exact hH'_eq hx
    rw [hdom]
    exact (continuousOn_iff_continuous_domRestrict.mp hH_cont).measurable
  have hH'_hom : IsPositivelyHomogeneousOffZero (-(Module.finrank ℝ E : ℝ)) H' := by
    intro x hx t ht; rw [hH'_eq (smul_ne_zero ht.ne' hx), hH'_eq hx]; exact hH_hom hx ht
  have hsphere_sub : sphere (0 : E) 1 ⊆ ({0}ᶜ : Set E) := fun x hx h0 ↦ by
    rw [mem_sphere_zero_iff_norm, mem_singleton_iff.mp h0, norm_zero] at hx; exact zero_ne_one hx
  have hH'_cont_sph : ContinuousOn H' (sphere (0 : E) 1) :=
    (hH_cont.mono hsphere_sub).congr fun x hx ↦ hH'_eq (hsphere_sub hx)
  have hcongr_lhs : (fun ω : sphere (0 : E) 1 ↦ H (T ω)) = fun ω : sphere (0 : E) 1 ↦ H' (T ω) :=
    funext fun ω ↦ (hH'_eq ((map_ne_zero_iff T T.injective).mpr (hsphere_sub ω.property))).symm
  have hcongr_rhs : (fun η : sphere (0 : E) 1 ↦ H η) = fun η : sphere (0 : E) 1 ↦ H' η :=
    funext fun η ↦ (hH'_eq (hsphere_sub η.property)).symm
  rw [hcongr_lhs, hcongr_rhs]
  exact integral_toSphere_comp_linearEquiv T hH'_meas hH'_hom hH'_cont_sph.integrable_toSphere

end InnerProductRescaling

/-! ### Diagonal scaling and coordinate permutations on `EuclideanSpace ℝ (Fin n)` -/

section EuclideanRescaling

/-- Diagonal linear scaling map on `EuclideanSpace ℝ (Fin n)` dividing the `i`-th coordinate by
`a i`: `euclideanDiagScale a ξ = (ξ_i / a_i)_i`. -/
def euclideanDiagScale {n : ℕ} (a : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun ξ := WithLp.toLp 2 (fun i ↦ ξ i / a i)
  map_add' x y := by ext i; simp [add_div]
  map_smul' c x := by ext i; simp [mul_div_assoc]

/-- Definitional unfolding of `MeasureTheory.euclideanDiagScale`. -/
theorem euclideanDiagScale_def {n : ℕ} (a : Fin n → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    euclideanDiagScale a ξ = WithLp.toLp 2 (fun i ↦ ξ i / a i) := rfl

@[simp, grind =]
theorem euclideanDiagScale_apply {n : ℕ} (a : Fin n → ℝ) (ξ : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : euclideanDiagScale a ξ i = ξ i / a i := rfl

/-- Diagonal linear isomorphism on `EuclideanSpace ℝ (Fin n)` associated to a nowhere-vanishing
scale tuple `a : Fin n → ℝ`, with forward map `ξ_i ↦ ξ_i / a_i` and inverse `η_i ↦ a_i * η_i`. -/
def euclideanDiagScaleEquiv {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, a i ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.ofLinearMap (euclideanDiagScale a)
    { toFun := fun η ↦ WithLp.toLp 2 (fun i ↦ a i * η i)
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun c x ↦ by ext i; simp [mul_left_comm] }
    (by ext x i; simp [mul_div_cancel_left₀ _ (ha i)])
    (by ext x i; simp [mul_div_cancel₀ _ (ha i)])

/-- Definitional unfolding of `MeasureTheory.euclideanDiagScaleEquiv`. -/
theorem euclideanDiagScaleEquiv_def {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, a i ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin n)) : euclideanDiagScaleEquiv a ha ξ = euclideanDiagScale a ξ := rfl

@[simp]
theorem euclideanDiagScaleEquiv_toLinearMap {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, a i ≠ 0) :
    (euclideanDiagScaleEquiv a ha : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      euclideanDiagScale a := rfl

@[simp, grind =]
theorem euclideanDiagScaleEquiv_apply {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, a i ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    euclideanDiagScaleEquiv a ha ξ i = ξ i / a i := rfl

/-- Definitional unfolding of `(euclideanDiagScaleEquiv a ha).symm`. -/
theorem euclideanDiagScaleEquiv_symm_def {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, a i ≠ 0)
    (η : EuclideanSpace ℝ (Fin n)) :
    (euclideanDiagScaleEquiv a ha).symm η = WithLp.toLp 2 (fun i ↦ a i * η i) := rfl

@[simp, grind =]
theorem euclideanDiagScaleEquiv_symm_apply {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, a i ≠ 0)
    (η : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (euclideanDiagScaleEquiv a ha).symm η i = a i * η i := rfl

/-- The determinant of `euclideanDiagScale a` equals `∏ i, (a i)⁻¹`. -/
@[simp, grind =]
theorem det_euclideanDiagScale {n : ℕ} (a : Fin n → ℝ) :
    LinearMap.det (euclideanDiagScale a) = ∏ i : Fin n, (a i)⁻¹ := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  have hconj : (e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Fin n → ℝ).comp
      ((euclideanDiagScale a).comp (e.symm : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) =
      (Matrix.diagonal fun i : Fin n ↦ (a i)⁻¹).mulVecLin := by
    ext j i
    by_cases hij : i = j <;>
      simp [e, Matrix.mulVec_diagonal, div_eq_inv_mul, hij]
  rw [← LinearMap.det_conj (euclideanDiagScale a) e]
  change LinearMap.det ((e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Fin n → ℝ).comp
    ((euclideanDiagScale a).comp (e.symm : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))) = _
  rw [hconj, Matrix.det_mulVecLin, Matrix.det_diagonal]

private lemma nontrivial_euclideanSpace_of_pos {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)

private lemma isPositivelyHomogeneousOffZero_finrank_euclideanSpace {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → ℝ} (hH : IsPositivelyHomogeneousOffZero (-(n : ℝ)) H) :
    IsPositivelyHomogeneousOffZero (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)) H := by
  simpa [finrank_euclideanSpace_fin] using hH

private lemma abs_det_euclideanDiagScale_inv {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    |LinearMap.det (euclideanDiagScale a)|⁻¹ = ∏ i : Fin n, a i := by
  rw [det_euclideanDiagScale, abs_of_pos (Finset.prod_pos fun i _ ↦ inv_pos.mpr (ha i)),
    ← Finset.prod_inv_distrib]
  simp only [inv_inv]

/-- Integrability under Euclidean diagonal rescaling on `S^{n-1} ⊂ ℝ^n` (`0 < n`) for Borel
measurable degree-`(-n)` homogeneous functions. -/
theorem integrable_toSphere_euclideanDiagScale {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) {H : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_meas : Measurable H) (hH_hom : IsPositivelyHomogeneousOffZero (-(n : ℝ)) H)
    (hH_int : Integrable (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ H η)
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :
    Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ H (euclideanDiagScale a ξ))
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have := nontrivial_euclideanSpace_of_pos hn
  exact integrable_toSphere_comp_linearEquiv (euclideanDiagScaleEquiv a fun i ↦ (ha i).ne')
    hH_meas (isPositivelyHomogeneousOffZero_finrank_euclideanSpace hH_hom) hH_int

/-- **Euclidean diagonal sphere rescaling (Borel measurable `L¹` version)**: for `0 < n`, positive
scales `a i > 0`, and Borel measurable `H : ℝ^n → ℝ` positively homogeneous off zero of degree
`-n` and integrable on `S^{n-1}`,
`∫ ξ, H (ξ_1 / a_1, ..., ξ_n / a_n) ∂volume.toSphere = (∏ i, a_i) * ∫ η, H η ∂volume.toSphere`. -/
theorem integral_toSphere_euclideanDiagScale {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) {H : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_meas : Measurable H) (hH_hom : IsPositivelyHomogeneousOffZero (-(n : ℝ)) H)
    (hH_int : Integrable (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ H η)
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :
    ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, H (euclideanDiagScale a ξ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      (∏ i : Fin n, a i) *
        ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, H η
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have := nontrivial_euclideanSpace_of_pos hn
  have h := integral_toSphere_comp_linearEquiv (euclideanDiagScaleEquiv a fun i ↦ (ha i).ne')
    hH_meas (isPositivelyHomogeneousOffZero_finrank_euclideanSpace hH_hom) hH_int
  rwa [euclideanDiagScaleEquiv_toLinearMap, abs_det_euclideanDiagScale_inv ha] at h

/-- Integrability under Euclidean diagonal rescaling on `S^{n-1} ⊂ ℝ^n` for functions continuous
off the origin. -/
theorem integrable_toSphere_euclideanDiagScale_of_continuousOn {n : ℕ}
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {H : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_cont : ContinuousOn H ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n)))) :
    Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ H (euclideanDiagScale a ξ))
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
  integrable_toSphere_comp_linearEquiv_of_continuousOn
    (euclideanDiagScaleEquiv a fun i ↦ (ha i).ne') hH_cont

/-- **Euclidean diagonal sphere rescaling**: for `0 < n`, positive scales `a i > 0`, and
`H : EuclideanSpace ℝ (Fin n) → ℝ` continuous on `{0}ᶜ` and positively homogeneous off zero of
degree `-n`,
`∫ ξ, H (euclideanDiagScale a ξ) ∂volume.toSphere = (∏ i, a i) * ∫ η, H η ∂volume.toSphere`. -/
theorem integral_toSphere_euclideanDiagScale_of_continuousOn {n : ℕ} (hn : 0 < n)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {H : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_cont : ContinuousOn H ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))))
    (hH_hom : IsPositivelyHomogeneousOffZero (-(n : ℝ)) H) :
    ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, H (euclideanDiagScale a ξ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      (∏ i : Fin n, a i) *
        ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, H η
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have := nontrivial_euclideanSpace_of_pos hn
  have h := integral_toSphere_comp_linearEquiv_of_continuousOn
    (euclideanDiagScaleEquiv a fun i ↦ (ha i).ne') hH_cont
    (isPositivelyHomogeneousOffZero_finrank_euclideanSpace hH_hom)
  rwa [euclideanDiagScaleEquiv_toLinearMap, abs_det_euclideanDiagScale_inv ha] at h

/-- Coordinate permutations `LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ` (`σ : Equiv.Perm (Fin n)`)
preserve `volume.toSphere` on `sphere (0 : EuclideanSpace ℝ (Fin n)) 1`. -/
theorem toSphere_map_piLpCongrLeft {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map
        (Subtype.map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ) (fun _ hx ↦ by simpa using hx)) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rw [LinearIsometryEquiv.map_toSphere,
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).measurePreserving.map_eq]

/-- `volume.toSphere` integrability on `S^{n-1} ⊂ ℝ^n` is invariant under `Equiv.Perm (Fin n)`. -/
theorem integrable_toSphere_comp_piLpCongrLeft_iff {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    (σ : Equiv.Perm (Fin n)) (g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → F) :
    Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        g (Subtype.map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ)
          (fun _ hx ↦ by simpa using hx) ξ))
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ↔
      Integrable g (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let e : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ᵐ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    (Homeomorph.subtype (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).toHomeomorph
      (p := (· ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
      (q := (· ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) (fun x ↦ by simp)).toMeasurableEquiv
  have hmap : (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map e =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := toSphere_map_piLpCongrLeft σ
  exact MeasurePreserving.integrable_comp_emb ⟨e.measurable, hmap⟩ e.measurableEmbedding

/-- **Coordinate-permutation invariance of `volume.toSphere` integrals** on `S^{n-1} ⊂ ℝ^n` for
sphere-domain integrands `g : S^{n-1} → F`. -/
theorem integral_toSphere_comp_piLpCongrLeft {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (σ : Equiv.Perm (Fin n)) (g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → F) :
    ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        g (Subtype.map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ)
          (fun _ hx ↦ by simpa using hx) ξ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, g η
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let e : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ᵐ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    (Homeomorph.subtype (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).toHomeomorph
      (p := (· ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
      (q := (· ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) (fun x ↦ by simp)).toMeasurableEquiv
  have hmap : (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map e =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := toSphere_map_piLpCongrLeft σ
  exact MeasurePreserving.integral_comp ⟨e.measurable, hmap⟩ e.measurableEmbedding g

/-- **Coordinate-permutation invariance of `volume.toSphere` integrals** on `S^{n-1} ⊂ ℝ^n` for
ambient integrands `H : EuclideanSpace ℝ (Fin n) → F`. -/
theorem integral_toSphere_ambient_comp_piLpCongrLeft {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (σ : Equiv.Perm (Fin n)) (H : EuclideanSpace ℝ (Fin n) → F) :
    ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        H (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ ξ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, H η
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
  integral_toSphere_comp_piLpCongrLeft σ (fun η ↦ H η)

end EuclideanRescaling

end LinearRescaling

/-! ### Section 2: Hopf toroidal parametrization and surface integration on $S^3$ -/

section HopfCoordinates

private def planarPairToFin4 (z₁ z₂ : ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![z₁.1, z₁.2, z₂.1, z₂.2]

private lemma continuous_planarPairToFin4_uncurry :
    Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ planarPairToFin4 p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> dsimp [planarPairToFin4] <;> fun_prop

@[fun_prop]
private lemma Continuous.planarPairToFin4 {X : Type*} [TopologicalSpace X]
    {f₁ f₂ : X → ℝ × ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    Continuous (fun x ↦ planarPairToFin4 (f₁ x) (f₂ x)) :=
  continuous_planarPairToFin4_uncurry.comp (hf₁.prodMk hf₂)

@[fun_prop]
private lemma Measurable.planarPairToFin4 {X : Type*} [MeasurableSpace X]
    {f₁ f₂ : X → ℝ × ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Measurable (fun x ↦ planarPairToFin4 (f₁ x) (f₂ x)) :=
  continuous_planarPairToFin4_uncurry.measurable.comp (hf₁.prodMk hf₂)

/-- **Hopf toroidal parametrization of the unit three-sphere $S^3 \subset \mathbb{R}^4$**:
sends $(\theta, \varphi, \psi) \in \mathbb{R}^3$ to
$(\cos\theta\cos\varphi, \cos\theta\sin\varphi, \sin\theta\cos\psi, \sin\theta\sin\psi)$ on
`sphere (0 : EuclideanSpace ℝ (Fin 4)) 1`. -/
def hopfSphereMap (θ φ ψ : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨WithLp.toLp 2 ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ,
      Real.sin θ * Real.cos ψ, Real.sin θ * Real.sin ψ], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    change (Real.cos θ * Real.cos φ) ^ 2 + (Real.cos θ * Real.sin φ) ^ 2 +
        (Real.sin θ * Real.cos ψ) ^ 2 + (Real.sin θ * Real.sin ψ) ^ 2 = 1
    calc (Real.cos θ * Real.cos φ) ^ 2 + (Real.cos θ * Real.sin φ) ^ 2 +
          (Real.sin θ * Real.cos ψ) ^ 2 + (Real.sin θ * Real.sin ψ) ^ 2
        = Real.cos θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) +
            Real.sin θ ^ 2 * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) := by ring
      _ = 1 := by
        rw [Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, mul_one, mul_one,
          Real.cos_sq_add_sin_sq]⟩

/-- Definitional unfolding of `MeasureTheory.hopfSphereMap`. -/
theorem hopfSphereMap_def (θ φ ψ : ℝ) :
    (hopfSphereMap θ φ ψ : EuclideanSpace ℝ (Fin 4)) =
      WithLp.toLp 2 ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ,
        Real.sin θ * Real.cos ψ, Real.sin θ * Real.sin ψ] := rfl

@[simp, grind =]
theorem hopfSphereMap_apply_zero (θ φ ψ : ℝ) :
    (hopfSphereMap θ φ ψ : EuclideanSpace ℝ (Fin 4)) 0 = Real.cos θ * Real.cos φ := rfl

@[simp, grind =]
theorem hopfSphereMap_apply_one (θ φ ψ : ℝ) :
    (hopfSphereMap θ φ ψ : EuclideanSpace ℝ (Fin 4)) 1 = Real.cos θ * Real.sin φ := rfl

@[simp, grind =]
theorem hopfSphereMap_apply_two (θ φ ψ : ℝ) :
    (hopfSphereMap θ φ ψ : EuclideanSpace ℝ (Fin 4)) 2 = Real.sin θ * Real.cos ψ := rfl

@[simp, grind =]
theorem hopfSphereMap_apply_three (θ φ ψ : ℝ) :
    (hopfSphereMap θ φ ψ : EuclideanSpace ℝ (Fin 4)) 3 = Real.sin θ * Real.sin ψ := rfl

/-- Sum of squares of the first two Hopf coordinates equals $\cos^2\theta$. -/
@[grind =]
theorem hopfSphereMap_sq_zero_add_one (θ φ ψ : ℝ) :
    (hopfSphereMap θ φ ψ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
      (hopfSphereMap θ φ ψ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 = Real.cos θ ^ 2 := by
  simp only [hopfSphereMap_apply_zero, hopfSphereMap_apply_one]
  calc (Real.cos θ * Real.cos φ) ^ 2 + (Real.cos θ * Real.sin φ) ^ 2
      = Real.cos θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
    _ = Real.cos θ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Sum of squares of the last two Hopf coordinates equals $\sin^2\theta$. -/
@[grind =]
theorem hopfSphereMap_sq_two_add_three (θ φ ψ : ℝ) :
    (hopfSphereMap θ φ ψ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
      (hopfSphereMap θ φ ψ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 = Real.sin θ ^ 2 := by
  simp only [hopfSphereMap_apply_two, hopfSphereMap_apply_three]
  calc (Real.sin θ * Real.cos ψ) ^ 2 + (Real.sin θ * Real.sin ψ) ^ 2
      = Real.sin θ ^ 2 * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) := by ring
    _ = Real.sin θ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Joint continuity of `(θ, φ, ψ) ↦ hopfSphereMap θ φ ψ`. -/
@[fun_prop]
theorem continuous_hopfSphereMap :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ hopfSphereMap p.1 p.2.1 p.2.2) :=
  Continuous.subtype_mk (by
    change Continuous (fun p : ℝ × ℝ × ℝ ↦
      planarPairToFin4 (Real.cos p.1 * Real.cos p.2.1, Real.cos p.1 * Real.sin p.2.1)
        (Real.sin p.1 * Real.cos p.2.2, Real.sin p.1 * Real.sin p.2.2))
    fun_prop) _

/-- Joint Borel measurability of `(θ, φ, ψ) ↦ hopfSphereMap θ φ ψ`. -/
@[fun_prop]
theorem measurable_hopfSphereMap :
    Measurable (fun p : ℝ × ℝ × ℝ ↦ hopfSphereMap p.1 p.2.1 p.2.2) :=
  continuous_hopfSphereMap.measurable

@[fun_prop]
private lemma Measurable.hopfSphereMap_comp {X : Type*} [MeasurableSpace X]
    {f₁ f₂ f₃ : X → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hf₃ : Measurable f₃) :
    Measurable (fun x ↦ hopfSphereMap (f₁ x) (f₂ x) (f₃ x)) :=
  measurable_hopfSphereMap.comp (hf₁.prodMk (hf₂.prodMk hf₃))

private def euclideanFinFourProdEquiv :
    WithLp 2 (WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × ℝ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun q := planarPairToFin4 (q.fst.fst, q.fst.snd) (q.snd.fst, q.snd.snd)
  invFun x := WithLp.toLp 2 (WithLp.toLp 2 (x 0, x 1), WithLp.toLp 2 (x 2, x 3))
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv _ := by apply WithLp.ofLp_injective 2; ext <;> rfl
  right_inv _ := by ext i; fin_cases i <;> rfl
  norm_map' q := by
    dsimp only [planarPairToFin4]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    change q.fst.fst ^ 2 + q.fst.snd ^ 2 + q.snd.fst ^ 2 + q.snd.snd ^ 2 = _
    ring

private lemma lintegral_fin_four_eq_double_planar {G : EuclideanSpace ℝ (Fin 4) → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 4), G x =
      ∫⁻ z₁ : ℝ × ℝ, ∫⁻ z₂ : ℝ × ℝ, G (planarPairToFin4 z₁ z₂) := by
  let e₂ : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × ℝ) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.toLp 2 (ℝ × ℝ)) (MeasurableEquiv.toLp 2 (ℝ × ℝ))
  have hmp₂ : MeasurePreserving e₂ :=
    (WithLp.volume_preserving_toLp ℝ ℝ).prod (WithLp.volume_preserving_toLp ℝ ℝ)
  rw [← euclideanFinFourProdEquiv.measurePreserving.lintegral_comp_emb
      euclideanFinFourProdEquiv.toMeasurableEquiv.measurableEmbedding,
    ← (WithLp.volume_preserving_toLp (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ))).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 _).measurableEmbedding,
    ← hmp₂.lintegral_comp_emb e₂.measurableEmbedding, Measure.volume_eq_prod]
  change ∫⁻ a : (ℝ × ℝ) × (ℝ × ℝ), G (planarPairToFin4 a.1 a.2) ∂volume.prod volume = _
  exact lintegral_prod _ (by fun_prop : Measurable fun a : (ℝ × ℝ) × (ℝ × ℝ) ↦
    G (planarPairToFin4 a.1 a.2)).aemeasurable

private lemma setLIntegral_Ioo_split {a b c : ℝ} (hab : a < b) (hbc : b < c) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioo a c, g x = (∫⁻ x in Ioo a b, g x) + ∫⁻ x in Ioo b c, g x := by
  have hae : (Ioo a b ∪ Ioo b c : Set ℝ) =ᵐ[volume] Ioo a c := by
    have hsub : Ioo a b ∪ Ioo b c ⊆ Ioo a c := by
      rintro x (hx | hx) <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hdiff : Ioo a c \ (Ioo a b ∪ Ioo b c) ⊆ {b} := by
      rintro x ⟨hx, hnot⟩
      rw [mem_union, mem_Ioo, mem_Ioo, not_or, not_and_or, not_and_or] at hnot
      rcases hnot.1 with h1 | h1
      · linarith [hx.1]
      · rcases hnot.2 with h2 | h2
        · exact mem_singleton_iff.mpr (le_antisymm (not_lt.mp h2) (not_lt.mp h1))
        · linarith [hx.2]
    exact ae_eq_set.mpr ⟨measure_mono_null (fun x hx ↦ hx.2 (hsub hx.1)) measure_empty,
      measure_mono_null hdiff (measure_singleton b)⟩
  rw [← setLIntegral_congr hae, lintegral_union measurableSet_Ioo
    (Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by linarith [hx₁.2, hx₂.1])]

private lemma setLIntegral_Ioo_neg_pi_pi_eq_Ioo_zero_two_pi {g : ℝ → ℝ≥0∞}
    (hg_per : ∀ φ, g (φ + 2 * Real.pi) = g φ) :
    ∫⁻ φ in Ioo (-Real.pi) Real.pi, g φ = ∫⁻ φ in Ioo 0 (2 * Real.pi), g φ := by
  have hpi := Real.pi_pos
  rw [setLIntegral_Ioo_split (a := -Real.pi) (b := 0) (c := Real.pi) (by linarith) hpi g,
    setLIntegral_Ioo_split (a := 0) (b := Real.pi) (c := 2 * Real.pi) hpi (by linarith) g,
    add_comm]
  congr 1
  have hpre : (fun φ : ℝ ↦ φ + 2 * Real.pi) ⁻¹' Ioo Real.pi (2 * Real.pi) = Ioo (-Real.pi) 0 := by
    ext φ; change Real.pi < φ + 2 * Real.pi ∧ φ + 2 * Real.pi < 2 * Real.pi ↔ -Real.pi < φ ∧ φ < 0
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmp := measurePreserving_add_right (volume : Measure ℝ) (2 * Real.pi)
  rw [← hmp.setLIntegral_comp_preimage_emb
    (Homeomorph.addRight (2 * Real.pi)).measurableEmbedding g (Ioo Real.pi (2 * Real.pi)), hpre]
  exact setLIntegral_congr_fun measurableSet_Ioo fun φ _ ↦ (hg_per φ).symm

private lemma lintegral_polarCoord_Ioo_two_pi {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z : ℝ × ℝ, f z =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
        ∫⁻ φ in Ioo (0 : ℝ) (2 * Real.pi), f (r * Real.cos φ, r * Real.sin φ) := by
  rw [← lintegral_comp_polarCoord_symm f]
  change ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 * f (p.1 * Real.cos p.2, p.1 * Real.sin p.2) = _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  dsimp only
  have hm_r : Measurable (fun y : ℝ ↦ f (r * Real.cos y, r * Real.sin y)) := by fun_prop
  rw [lintegral_const_mul _ hm_r, setLIntegral_Ioo_neg_pi_pi_eq_Ioo_zero_two_pi]
  intro φ; simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma image_polarCoord_symm_firstQuadrant :
    polarCoord.symm '' (Ioi (0 : ℝ) ×ˢ Ioo 0 (Real.pi / 2)) = Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
  ext ⟨r₁, r₂⟩
  simp only [mem_image, mem_prod, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨⟨ρ, θ⟩, ⟨hρ, hθ₁, hθ₂⟩, hEq⟩
    have hr₁ : ρ * Real.cos θ = r₁ := congrArg Prod.fst hEq
    have hr₂ : ρ * Real.sin θ = r₂ := congrArg Prod.snd hEq
    rw [← hr₁, ← hr₂]
    exact ⟨mul_pos hρ (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₂⟩),
      mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi hθ₁ (by linarith [Real.pi_pos]))⟩
  · rintro ⟨hr₁, hr₂⟩
    have hr_sq : 0 < r₁ ^ 2 + r₂ ^ 2 := add_pos (sq_pos_of_pos hr₁) (sq_pos_of_pos hr₂)
    let ρ := Real.sqrt (r₁ ^ 2 + r₂ ^ 2)
    let θ := Real.arctan (r₂ / r₁)
    have hρ : 0 < ρ := Real.sqrt_pos.mpr hr_sq
    have hsqrt : Real.sqrt (1 + (r₂ / r₁) ^ 2) = ρ / r₁ := by
      have hsq : 1 + (r₂ / r₁) ^ 2 = (ρ / r₁) ^ 2 := by
        dsimp only [ρ]; rw [div_pow, div_pow, Real.sq_sqrt hr_sq.le]; field_simp [hr₁.ne']
      rw [hsq, Real.sqrt_sq (div_pos hρ hr₁).le]
    refine ⟨⟨ρ, θ⟩, ⟨hρ, Real.arctan_pos.mpr (div_pos hr₂ hr₁), Real.arctan_lt_pi_div_two _⟩, ?_⟩
    ext
    · change ρ * Real.cos θ = r₁; dsimp only [θ]; rw [Real.cos_arctan, hsqrt]
      field_simp [hr₁.ne', hρ.ne']
    · change ρ * Real.sin θ = r₂; dsimp only [θ]; rw [Real.sin_arctan, hsqrt]
      field_simp [hr₁.ne', hρ.ne']

private lemma setLIntegral_firstQuadrant_polarCoord (h : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ r in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), h r =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo 0 (Real.pi / 2),
        ENNReal.ofReal p.1 * h (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := by
  have hsub : Ioi (0 : ℝ) ×ˢ Ioo 0 (Real.pi / 2) ⊆ polarCoord.target :=
    fun ⟨_, _⟩ ⟨hρ, _, _⟩ ↦ ⟨hρ, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hmeas : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioo 0 (Real.pi / 2)) :=
    measurableSet_Ioi.prod measurableSet_Ioo
  rw [← image_polarCoord_symm_firstQuadrant,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hmeas
      (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
      (polarCoord.symm.injOn.mono hsub)]
  refine setLIntegral_congr_fun hmeas fun p hp ↦ ?_
  rw [det_fderivPolarCoordSymm, abs_of_pos hp.1]; rfl

private lemma radialGaussianCubic_pos_and_lt_top :
    0 < ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ 3 * Real.exp (-ρ ^ 2)) ∧
      (∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ 3 * Real.exp (-ρ ^ 2))) < ⊤ := by
  have hint : IntegrableOn (fun ρ : ℝ ↦ ρ ^ 3 * Real.exp (-ρ ^ 2)) (Ioi 0) := by
    simpa only [Real.rpow_ofNat, neg_one_mul] using
      integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := (3 : ℝ)) (by norm_num)
  refine ⟨?_, (setLIntegral_mono' measurableSet_Ioi fun ρ (hρ : 0 < ρ) ↦ ?_).trans_lt
    hint.hasFiniteIntegral⟩
  · calc (0 : ℝ≥0∞) < ∫⁻ _ in Ioo (1 : ℝ) 2, ENNReal.ofReal (Real.exp (-4)) := by
          simp [Real.volume_Ioo, Real.exp_pos]
      _ ≤ ∫⁻ ρ in Ioo (1 : ℝ) 2, ENNReal.ofReal (ρ ^ 3 * Real.exp (-ρ ^ 2)) := by
          refine setLIntegral_mono' measurableSet_Ioo fun ρ hρ ↦ ENNReal.ofReal_le_ofReal ?_
          have h1 : (1 : ℝ) ≤ ρ ^ 3 := one_le_pow₀ hρ.1.le
          have h2 : Real.exp (-4) ≤ Real.exp (-ρ ^ 2) :=
            Real.exp_le_exp.mpr (by nlinarith [hρ.1, hρ.2])
          nlinarith [Real.exp_pos (-4)]
      _ ≤ _ := lintegral_mono_set fun ρ hρ ↦ mem_Ioi.mpr (by linarith [hρ.1])
  · rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hρ.le 3) (Real.exp_pos _).le)]

private lemma isFiniteMeasure_hopfThetaMeasure :
    IsFiniteMeasure ((volume.restrict (Ioo 0 (Real.pi / 2))).withDensity
      (fun θ ↦ ENNReal.ofReal (Real.cos θ * Real.sin θ))) where
  measure_univ_lt_top := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine (setLIntegral_mono (measurable_const (a := (1 : ℝ≥0∞))) fun θ _ ↦ ?_).trans_lt ?_
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal
        (by nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ - Real.sin θ)])
    · simp [Real.volume_Ioo]

private lemma isFiniteMeasure_restrict_Ioo_two_pi :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))) where
  measure_univ_lt_top := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_lt_top

private lemma planarPairToFin4_hopf_smul (ρ θ φ ψ : ℝ) :
    planarPairToFin4 ((ρ * Real.cos θ) * Real.cos φ, (ρ * Real.cos θ) * Real.sin φ)
      ((ρ * Real.sin θ) * Real.cos ψ, (ρ * Real.sin θ) * Real.sin ψ) =
      ρ • (hopfSphereMap θ φ ψ : EuclideanSpace ℝ (Fin 4)) := by
  ext i; fin_cases i <;> simp [planarPairToFin4, hopfSphereMap_def, mul_assoc]

private lemma lintegral_fin_four_eq_hopf_polar {G : EuclideanSpace ℝ (Fin 4) → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 4), G x =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo 0 (Real.pi / 2),
        ENNReal.ofReal p.1 *
          (ENNReal.ofReal (p.1 * Real.cos p.2) * ENNReal.ofReal (p.1 * Real.sin p.2) *
            ∫⁻ φ in Ioo (0 : ℝ) (2 * Real.pi), ∫⁻ ψ in Ioo (0 : ℝ) (2 * Real.pi),
              G (p.1 • (hopfSphereMap p.2 φ ψ : EuclideanSpace ℝ (Fin 4)))) := by
  let I₂π : Set ℝ := Ioo 0 (2 * Real.pi)
  let ν₂π : Measure ℝ := volume.restrict I₂π
  have : IsFiniteMeasure ν₂π := isFiniteMeasure_restrict_Ioo_two_pi
  rw [lintegral_fin_four_eq_double_planar hG]
  simp_rw [fun z₁ : ℝ × ℝ ↦ lintegral_polarCoord_Ioo_two_pi
    (by fun_prop : Measurable fun z₂ : ℝ × ℝ ↦ G (planarPairToFin4 z₁ z₂))]
  have hm_z₁_r₂ : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ ENNReal.ofReal p.2 *
      ∫⁻ ψ in I₂π, G (planarPairToFin4 p.1 (p.2 * Real.cos ψ, p.2 * Real.sin ψ))) :=
    measurable_snd.ennreal_ofReal.mul ((by fun_prop : Measurable fun q : ((ℝ × ℝ) × ℝ) × ℝ ↦
      G (planarPairToFin4 q.1.1 (q.1.2 * Real.cos q.2, q.1.2 * Real.sin q.2)))
        |>.lintegral_prod_right' (ν := ν₂π))
  rw [lintegral_polarCoord_Ioo_two_pi
    (hm_z₁_r₂.lintegral_prod_right' (ν := volume.restrict (Ioi 0)))]
  let J : ℝ × ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal r.1 * ENNReal.ofReal r.2 *
    ∫⁻ φ in I₂π, ∫⁻ ψ in I₂π, G (planarPairToFin4 (r.1 * Real.cos φ, r.1 * Real.sin φ)
      (r.2 * Real.cos ψ, r.2 * Real.sin ψ))
  have hm_torus : Measurable (fun r : ℝ × ℝ ↦ ∫⁻ φ in I₂π, ∫⁻ ψ in I₂π,
      G (planarPairToFin4 (r.1 * Real.cos φ, r.1 * Real.sin φ)
        (r.2 * Real.cos ψ, r.2 * Real.sin ψ))) :=
    ((by fun_prop : Measurable fun q : ((ℝ × ℝ) × ℝ) × ℝ ↦
      G (planarPairToFin4 (q.1.1.1 * Real.cos q.1.2, q.1.1.1 * Real.sin q.1.2)
        (q.1.1.2 * Real.cos q.2, q.1.1.2 * Real.sin q.2))).lintegral_prod_right'
          (ν := ν₂π)).lintegral_prod_right' (ν := ν₂π)
  have hJ_meas : Measurable J :=
    (measurable_fst.ennreal_ofReal.mul measurable_snd.ennreal_ofReal).mul hm_torus
  have hto_J : (∫⁻ r₁ in Ioi (0 : ℝ), ENNReal.ofReal r₁ * ∫⁻ φ in I₂π, ∫⁻ r₂ in Ioi (0 : ℝ),
      ENNReal.ofReal r₂ * ∫⁻ ψ in I₂π, G (planarPairToFin4 (r₁ * Real.cos φ, r₁ * Real.sin φ)
        (r₂ * Real.cos ψ, r₂ * Real.sin ψ))) = ∫⁻ r in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), J r := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod J hJ_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r₁ _ ↦ ?_
    have hm_pair : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2 *
        ∫⁻ ψ in I₂π, G (planarPairToFin4 (r₁ * Real.cos p.1, r₁ * Real.sin p.1)
          (p.2 * Real.cos ψ, p.2 * Real.sin ψ))) :=
      measurable_snd.ennreal_ofReal.mul ((by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ ↦
        G (planarPairToFin4 (r₁ * Real.cos q.1.1, r₁ * Real.sin q.1.1)
          (q.1.2 * Real.cos q.2, q.1.2 * Real.sin q.2))).lintegral_prod_right' (ν := ν₂π))
    rw [lintegral_lintegral_swap hm_pair.aemeasurable]
    have hpull_r₂ (r₂ : ℝ) : (∫⁻ φ in I₂π, ENNReal.ofReal r₂ *
        ∫⁻ ψ in I₂π, G (planarPairToFin4 (r₁ * Real.cos φ, r₁ * Real.sin φ)
          (r₂ * Real.cos ψ, r₂ * Real.sin ψ))) =
        ENNReal.ofReal r₂ * ∫⁻ φ in I₂π, ∫⁻ ψ in I₂π,
          G (planarPairToFin4 (r₁ * Real.cos φ, r₁ * Real.sin φ)
            (r₂ * Real.cos ψ, r₂ * Real.sin ψ)) :=
      lintegral_const_mul (ENNReal.ofReal r₂) ((by fun_prop :
        Measurable fun q : ℝ × ℝ ↦ G (planarPairToFin4 (r₁ * Real.cos q.1, r₁ * Real.sin q.1)
          (r₂ * Real.cos q.2, r₂ * Real.sin q.2))).lintegral_prod_right' (ν := ν₂π))
    simp_rw [hpull_r₂]
    rw [← lintegral_const_mul _ (f := fun y : ℝ ↦ ENNReal.ofReal y *
      ∫⁻ φ in I₂π, ∫⁻ ψ in I₂π, G (planarPairToFin4 (r₁ * Real.cos φ, r₁ * Real.sin φ)
        (y * Real.cos ψ, y * Real.sin ψ)))
      (measurable_id.ennreal_ofReal.mul (hm_torus.comp (measurable_const.prodMk measurable_id)))]
    exact setLIntegral_congr_fun measurableSet_Ioi fun r₂ _ ↦ by dsimp only [J]; rw [mul_assoc]
  rw [hto_J, setLIntegral_firstQuadrant_polarCoord J]
  refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p _ ↦ ?_
  dsimp only [J, ν₂π, I₂π]
  simp_rw [planarPairToFin4_hopf_smul]

/-- **Hopf pushforward surface measure identity on $S^3 \subset \mathbb{R}^4$**: `volume.toSphere`
on `sphere (0 : EuclideanSpace ℝ (Fin 4)) 1` equals the pushforward under `hopfSphereMap` of
$\cos\theta\sin\theta\,\mathrm{d}\theta \otimes \mathrm{d}\varphi \otimes \mathrm{d}\psi$ on
$(0, \pi / 2) \times (0, 2\pi) \times (0, 2\pi)$. -/
theorem toSphere_fin_four_eq_map_hopfSphereMap :
    (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere =
      (((volume.restrict (Ioo 0 (Real.pi / 2))).withDensity
          (fun θ ↦ ENNReal.ofReal (Real.cos θ * Real.sin θ))).prod
        ((volume.restrict (Ioo 0 (2 * Real.pi))).prod
          (volume.restrict (Ioo 0 (2 * Real.pi))))).map
        (fun p : ℝ × ℝ × ℝ ↦ hopfSphereMap p.1 p.2.1 p.2.2) := by
  have := nontrivial_euclideanSpace_of_pos (by omega : 0 < 4)
  let Iθ : Set ℝ := Ioo 0 (Real.pi / 2)
  let I₂π : Set ℝ := Ioo 0 (2 * Real.pi)
  let νθ : Measure ℝ :=
    (volume.restrict Iθ).withDensity (fun θ ↦ ENNReal.ofReal (Real.cos θ * Real.sin θ))
  let ν₂π : Measure ℝ := volume.restrict I₂π
  have : IsFiniteMeasure νθ := isFiniteMeasure_hopfThetaMeasure
  have : IsFiniteMeasure ν₂π := isFiniteMeasure_restrict_Ioo_two_pi
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := hopfSphereMap 0 0 0
  obtain ⟨hI_pos, hI_top⟩ := radialGaussianCubic_pos_and_lt_top
  ext A hA
  rw [Measure.map_apply measurable_hopfSphereMap hA]
  let G : EuclideanSpace ℝ (Fin 4) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (Real.exp (-‖x‖ ^ 2)) *
      A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (TauCeti.sphereDirection e₀ x)
  have hG_meas : Measurable G :=
    (Real.continuous_exp.comp (continuous_norm.pow 2).neg).measurable.ennreal_ofReal.mul
      ((measurable_const.indicator hA).comp (TauCeti.measurable_sphereDirection e₀))
  have hWay1 : ∫⁻ x, G x =
      (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere A *
        ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ 3 * Real.exp (-ρ ^ 2)) := by
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hG_meas, finrank_euclideanSpace_fin]
    have hray (ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (4 - 1)) *
            G (ρ • (ξ : EuclideanSpace ℝ (Fin 4))) =
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ξ *
            ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ 3 * Real.exp (-ρ ^ 2)) := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) ↦ ?_
      dsimp only [G]
      rw [TauCeti.sphereDirection_smul_of_pos e₀ hρ ξ, norm_smul, norm_eq_of_mem_sphere ξ,
        mul_one, Real.norm_of_nonneg hρ.le, show (4 - 1 : ℕ) = 3 from rfl, ← mul_assoc,
        ← ENNReal.ofReal_mul (pow_nonneg hρ.le 3),
        mul_comm (A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ξ)]
    simp_rw [hray]
    rw [lintegral_mul_const _ (measurable_const.indicator hA)]
    change (∫⁻ a, A.indicator 1 a ∂volume.toSphere) * _ = _
    rw [MeasureTheory.lintegral_indicator_one hA]
  have hWay2 : ∫⁻ x, G x =
      ((νθ.prod (ν₂π.prod ν₂π)) ((fun p : ℝ × ℝ × ℝ ↦ hopfSphereMap p.1 p.2.1 p.2.2) ⁻¹' A)) *
        ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ 3 * Real.exp (-ρ ^ 2)) := by
    rw [lintegral_fin_four_eq_hopf_polar hG_meas]
    have hm_ind_3 : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (hopfSphereMap p.1.1 p.1.2 p.2)) :=
      (measurable_const.indicator hA).comp (by fun_prop)
    have hm_ind_torus : Measurable (fun θ : ℝ ↦
        ∫⁻ φ in I₂π, ∫⁻ ψ in I₂π,
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (hopfSphereMap θ φ ψ)) :=
      (hm_ind_3.lintegral_prod_right' (ν := ν₂π)).lintegral_prod_right' (ν := ν₂π)
    have hcongr :
        (∫⁻ p in Ioi (0 : ℝ) ×ˢ Iθ, ENNReal.ofReal p.1 *
          (ENNReal.ofReal (p.1 * Real.cos p.2) * ENNReal.ofReal (p.1 * Real.sin p.2) *
            ∫⁻ φ in I₂π, ∫⁻ ψ in I₂π,
              G (p.1 • (hopfSphereMap p.2 φ ψ : EuclideanSpace ℝ (Fin 4))))) =
        ∫⁻ p in Ioi (0 : ℝ) ×ˢ Iθ,
          ENNReal.ofReal (p.1 ^ 3 * Real.exp (-p.1 ^ 2)) *
            (ENNReal.ofReal (Real.cos p.2 * Real.sin p.2) *
              ∫⁻ φ in I₂π, ∫⁻ ψ in I₂π,
                A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (hopfSphereMap p.2 φ ψ)) := by
      refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
        fun ⟨ρ, θ⟩ ⟨(hρ : 0 < ρ), (hθ₁ : 0 < θ), (hθ₂ : θ < Real.pi / 2)⟩ ↦ ?_
      dsimp only [G]
      simp_rw [TauCeti.sphereDirection_smul_of_pos e₀ hρ, norm_smul, norm_eq_of_mem_sphere,
        mul_one, Real.norm_of_nonneg hρ.le]
      have hpull_φ (φ : ℝ) : (∫⁻ ψ in I₂π, ENNReal.ofReal (Real.exp (-ρ ^ 2)) *
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (hopfSphereMap θ φ ψ)) =
          ENNReal.ofReal (Real.exp (-ρ ^ 2)) *
            ∫⁻ ψ in I₂π, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (hopfSphereMap θ φ ψ) :=
        lintegral_const_mul (ENNReal.ofReal (Real.exp (-ρ ^ 2)))
          ((measurable_const.indicator hA).comp
            (by fun_prop : Measurable fun ψ ↦ hopfSphereMap θ φ ψ))
      simp_rw [hpull_φ]
      rw [lintegral_const_mul _ (f := fun φ : ℝ ↦
        ∫⁻ ψ in I₂π, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (hopfSphereMap θ φ ψ))
        ((hm_ind_3.comp
          ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).lintegral_prod_right'
            (ν := ν₂π))]
      have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₂⟩
      have hsin_pos : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi hθ₁ (by linarith [Real.pi_pos])
      have hjac : ENNReal.ofReal ρ * (ENNReal.ofReal (ρ * Real.cos θ) *
          ENNReal.ofReal (ρ * Real.sin θ)) * ENNReal.ofReal (Real.exp (-ρ ^ 2)) =
          ENNReal.ofReal (ρ ^ 3 * Real.exp (-ρ ^ 2)) *
            ENNReal.ofReal (Real.cos θ * Real.sin θ) := by
        rw [← ENNReal.ofReal_mul (mul_pos hρ hcos_pos).le, ← ENNReal.ofReal_mul hρ.le,
          ← ENNReal.ofReal_mul (by positivity),
          show ρ * (ρ * Real.cos θ * (ρ * Real.sin θ)) * Real.exp (-ρ ^ 2) =
            (ρ ^ 3 * Real.exp (-ρ ^ 2)) * (Real.cos θ * Real.sin θ) by ring,
          ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hρ.le 3) (Real.exp_pos _).le)]
      rw [← mul_assoc, ← mul_assoc (ENNReal.ofReal ρ * _), hjac, mul_assoc]
    rw [hcongr, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_mul
        (f := fun ρ : ℝ ↦ ENNReal.ofReal (ρ ^ 3 * Real.exp (-ρ ^ 2)))
        (g := fun θ : ℝ ↦ ENNReal.ofReal (Real.cos θ * Real.sin θ) *
          ∫⁻ φ in I₂π, ∫⁻ ψ in I₂π, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (hopfSphereMap θ φ ψ))
        (by fun_prop)
        (((by fun_prop : Measurable fun θ : ℝ ↦ Real.cos θ * Real.sin θ).ennreal_ofReal).mul
          hm_ind_torus).aemeasurable, mul_comm]
    congr 1
    dsimp only [νθ]
    have hwd := lintegral_withDensity_eq_lintegral_mul (volume.restrict Iθ)
      (by fun_prop : Measurable fun θ : ℝ ↦ ENNReal.ofReal (Real.cos θ * Real.sin θ))
      hm_ind_torus
    simp only [Pi.mul_apply] at hwd
    rw [← hwd]
    have hprod_torus (θ : ℝ) :
        (∫⁻ φ in I₂π, ∫⁻ ψ in I₂π, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (hopfSphereMap θ φ ψ)) =
          ∫⁻ q : ℝ × ℝ, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (hopfSphereMap θ q.1 q.2)
            ∂(ν₂π.prod ν₂π) :=
      (lintegral_prod (μ := ν₂π) (ν := ν₂π)
        (fun q : ℝ × ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (hopfSphereMap θ q.1 q.2))
        (((measurable_const.indicator hA).comp (by fun_prop : Measurable fun q : ℝ × ℝ ↦
          hopfSphereMap θ q.1 q.2)).aemeasurable)).symm
    simp_rw [hprod_torus]
    rw [← lintegral_prod
      (fun p : ℝ × ℝ × ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (hopfSphereMap p.1 p.2.1 p.2.2))
      (((measurable_const.indicator hA).comp measurable_hopfSphereMap).aemeasurable)]
    have hpre_ind : (fun p : ℝ × ℝ × ℝ ↦
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (hopfSphereMap p.1 p.2.1 p.2.2)) =
        ((fun p : ℝ × ℝ × ℝ ↦ hopfSphereMap p.1 p.2.1 p.2.2) ⁻¹' A).indicator 1 := by
      ext p; by_cases hp : hopfSphereMap p.1 p.2.1 p.2.2 ∈ A <;> simp [hp]
    rw [hpre_ind, MeasureTheory.lintegral_indicator_one (measurable_hopfSphereMap hA)]
  exact (ENNReal.mul_left_inj hI_pos.ne' hI_top.ne).mp (hWay1.symm.trans hWay2)

/-- **Hopf toroidal coordinate integration formula on $S^3 \subset \mathbb{R}^4$**: for every
`volume.toSphere`-integrable function `g : S^3 → ℝ`,
`∫ ξ, g ξ ∂volume.toSphere = ∫ θ in 0..(π / 2), cos θ * sin θ *`
`(∫ φ in 0..(2 * π), ∫ ψ in 0..(2 * π), g (hopfSphereMap θ φ ψ))`. -/
theorem integral_toSphere_hopfSphereMap
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ}
    (hg : Integrable g (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere) :
    ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, g ξ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ * Real.sin θ *
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), g (hopfSphereMap θ φ ψ)) := by
  let νθ : Measure ℝ := (volume.restrict (Ioo 0 (Real.pi / 2))).withDensity
    (fun θ ↦ ENNReal.ofReal (Real.cos θ * Real.sin θ))
  let ν₂π : Measure ℝ := volume.restrict (Ioo 0 (2 * Real.pi))
  have : IsFiniteMeasure νθ := isFiniteMeasure_hopfThetaMeasure
  have : IsFiniteMeasure ν₂π := isFiniteMeasure_restrict_Ioo_two_pi
  have hg' := hg
  rw [toSphere_fin_four_eq_map_hopfSphereMap] at hg' ⊢
  have hint : Integrable (fun p : ℝ × ℝ × ℝ ↦ g (hopfSphereMap p.1 p.2.1 p.2.2))
      (νθ.prod (ν₂π.prod ν₂π)) :=
    (integrable_map_measure hg'.1 measurable_hopfSphereMap.aemeasurable).mp hg'
  rw [integral_map measurable_hopfSphereMap.aemeasurable hg'.1,
    integral_prod (fun p : ℝ × ℝ × ℝ ↦ g (hopfSphereMap p.1 p.2.1 p.2.2)) hint]
  have h2pi_le : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hpi2_le : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hae_θ : ∀ᵐ θ ∂νθ,
      (∫ q : ℝ × ℝ, g (hopfSphereMap θ q.1 q.2) ∂(ν₂π.prod ν₂π)) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), g (hopfSphereMap θ φ ψ) := by
    filter_upwards [hint.prod_right_ae] with θ hθ_int
    rw [integral_prod (fun q : ℝ × ℝ ↦ g (hopfSphereMap θ q.1 q.2)) hθ_int]
    have hψ_eq (φ : ℝ) : (∫ ψ, g (hopfSphereMap θ φ ψ) ∂ν₂π) =
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), g (hopfSphereMap θ φ ψ) := by
      dsimp only [ν₂π]
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h2pi_le]
    simp_rw [hψ_eq]
    dsimp only [ν₂π]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h2pi_le]
  rw [integral_congr_ae hae_θ]
  dsimp only [νθ]
  rw [integral_withDensity_eq_integral_toReal_smul
    (by fun_prop : Measurable fun θ : ℝ ↦ ENNReal.ofReal (Real.cos θ * Real.sin θ))
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi2_le]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with θ hθ
  rw [Set.uIoc_of_le hpi2_le] at hθ
  rw [ENNReal.toReal_ofReal (mul_nonneg
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩)
    (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2]))), smul_eq_mul]

/-- **Hopf toroidal coordinate integration formula on $S^3$ for continuous functions**. -/
theorem integral_toSphere_hopfSphereMap_of_continuous
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ} (hg : Continuous g) :
    ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, g ξ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ * Real.sin θ *
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), g (hopfSphereMap θ φ ψ)) :=
  integral_toSphere_hopfSphereMap hg.integrable_toSphere

/-! ### Toric and coordinate-squared simplex reductions on $S^3$ -/

private lemma mem_simplex_of_sphere_fin_four (ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ∈ Icc 0 1 ∧
      (ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ∈ Icc 0 1 ∧
      ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
        ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) = 1 := by
  have hnorm := congrArg (· ^ 2) (norm_eq_of_mem_sphere ξ)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, one_pow] at hnorm
  simp only [Real.norm_eq_abs, sq_abs] at hnorm
  have h01 : 0 ≤ (ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 := by
    positivity
  have h23 : 0 ≤ (ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 := by
    positivity
  exact ⟨⟨h01, by linarith⟩, ⟨h23, by linarith⟩, by linarith⟩

private lemma continuous_toric_on_sphere {h : ℝ × ℝ → ℝ}
    (hh : ContinuousOn h {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 ∧ p.1 + p.2 = 1}) :
    Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      h ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2,
        (ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)) := by
  refine hh.comp_continuous ?_ fun ξ ↦ mem_simplex_of_sphere_fin_four ξ
  have hc (i : Fin 4) : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      (ξ : EuclideanSpace ℝ (Fin 4)) i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) i).comp continuous_subtypeVal
  exact (((hc 0).pow 2).add ((hc 1).pow 2)).prodMk (((hc 2).pow 2).add ((hc 3).pow 2))

private lemma integral_zero_pi_div_two_two_cos_sin_comp_sin_sq (k : ℝ → ℝ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), (2 * Real.sin θ * Real.cos θ) * k (Real.sin θ ^ 2) =
      ∫ u in (0 : ℝ)..1, k u := by
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := Real.pi / 2)
    (f := fun θ ↦ Real.sin θ ^ 2) (f' := fun θ ↦ 2 * Real.sin θ * Real.cos θ) (g := k)
    (by fun_prop)
    (fun θ _ ↦ ((Real.hasDerivAt_sin θ).pow 2).congr_deriv (by norm_num))
    (fun θ hθ ↦ by
      rw [min_eq_left (by positivity), max_eq_right (by positivity)] at hθ
      have hsin : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
      have hcos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      positivity)
  rw [Real.sin_zero, Real.sin_pi_div_two, zero_pow two_ne_zero, one_pow] at hsub
  simpa only [Function.comp_apply, mul_comm] using hsub

private lemma integral_cos_sq_zero_two_pi :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ 2 = Real.pi := by
  let F : ℝ → ℝ := fun φ ↦ φ / 2 + Real.sin (2 * φ) / 4
  have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F (Real.cos φ ^ 2) φ := by
    intro φ _
    have hd1 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) φ := by
      simpa using (hasDerivAt_id φ).div_const 2
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * x) / 4) (Real.cos (2 * φ) / 2) φ :=
      ((Real.hasDerivAt_sin (2 * φ)).comp φ
        (by simpa using (hasDerivAt_id φ).const_mul 2)).div_const 4 |>.congr_deriv (by ring)
    exact (hd1.add hd2).congr_deriv (Real.cos_sq φ).symm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun φ : ℝ ↦ Real.cos φ ^ 2).intervalIntegrable _ _)]
  dsimp only [F]
  rw [show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi,
    Real.sin_two_pi, mul_zero, Real.sin_zero]
  ring

/-- **Toric simplex reduction on $S^3 \subset \mathbb{R}^4$**: if `h : ℝ × ℝ → ℝ` is continuous on
the `1`-simplex `{(u₁, u₂) ∈ [0, 1]² : u₁ + u₂ = 1}`, then
`∫_{S^3} h(ξ₀² + ξ₁², ξ₂² + ξ₃²) dσ = 2π² ∫_0^1 h(1 - u, u) du`. -/
theorem integral_toSphere_fin_four_toric {h : ℝ × ℝ → ℝ}
    (hh : ContinuousOn h {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 ∧ p.1 + p.2 = 1}) :
    ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        h ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2,
          (ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere =
      2 * Real.pi ^ 2 * ∫ u in (0 : ℝ)..1, h (1 - u, u) := by
  rw [integral_toSphere_hopfSphereMap_of_continuous (continuous_toric_on_sphere hh)]
  simp_rw [hopfSphereMap_sq_zero_add_one, hopfSphereMap_sq_two_add_three, Real.cos_sq',
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [show (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ * Real.sin θ *
      (2 * Real.pi * (2 * Real.pi * h (1 - Real.sin θ ^ 2, Real.sin θ ^ 2)))) =
      2 * Real.pi ^ 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (2 * Real.sin θ * Real.cos θ) * h (1 - Real.sin θ ^ 2, Real.sin θ ^ 2) by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring,
    integral_zero_pi_div_two_two_cos_sin_comp_sin_sq (fun u ↦ h (1 - u, u))]

/-- **Coordinate-squared toric simplex reduction on $S^3$ at index `0`**:
`∫_{S^3} ξ₀² h(ξ₀² + ξ₁², ξ₂² + ξ₃²) dσ = π² ∫_0^1 (1 - u) h(1 - u, u) du`. -/
theorem integral_toSphere_fin_four_sq_zero_mul_toric {h : ℝ × ℝ → ℝ}
    (hh : ContinuousOn h {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 ∧ p.1 + p.2 = 1}) :
    ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 *
          h ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2,
            (ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere =
      Real.pi ^ 2 * ∫ u in (0 : ℝ)..1, (1 - u) * h (1 - u, u) := by
  have hc0 : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      (ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 0).comp continuous_subtypeVal).pow 2
  rw [integral_toSphere_hopfSphereMap_of_continuous
    (g := fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      (ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 *
        h ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2,
          (ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2))
    (hc0.mul (continuous_toric_on_sphere hh))]
  have htorus (θ : ℝ) :
      (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (hopfSphereMap θ φ ψ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 *
          h ((hopfSphereMap θ φ ψ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
              (hopfSphereMap θ φ ψ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2,
            (hopfSphereMap θ φ ψ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
              (hopfSphereMap θ φ ψ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)) =
        2 * Real.pi ^ 2 * ((1 - Real.sin θ ^ 2) * h (1 - Real.sin θ ^ 2, Real.sin θ ^ 2)) := by
    simp_rw [hopfSphereMap_sq_zero_add_one, hopfSphereMap_sq_two_add_three,
      hopfSphereMap_apply_zero, mul_pow, Real.cos_sq' θ, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero]
    have hrew : (fun φ : ℝ ↦ 2 * Real.pi * (((1 - Real.sin θ ^ 2) * Real.cos φ ^ 2) *
        h (1 - Real.sin θ ^ 2, Real.sin θ ^ 2))) =
      fun φ ↦ (2 * Real.pi * ((1 - Real.sin θ ^ 2) * h (1 - Real.sin θ ^ 2, Real.sin θ ^ 2))) *
        Real.cos φ ^ 2 := funext fun _ ↦ by ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_cos_sq_zero_two_pi]; ring
  simp_rw [htorus]
  rw [show (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ * Real.sin θ *
      (2 * Real.pi ^ 2 * ((1 - Real.sin θ ^ 2) * h (1 - Real.sin θ ^ 2, Real.sin θ ^ 2)))) =
      Real.pi ^ 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (2 * Real.sin θ * Real.cos θ) *
          ((1 - Real.sin θ ^ 2) * h (1 - Real.sin θ ^ 2, Real.sin θ ^ 2)) by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring,
    integral_zero_pi_div_two_two_cos_sin_comp_sin_sq (fun u ↦ (1 - u) * h (1 - u, u))]

/-- **Coordinate-squared toric simplex reduction on $S^3$ at index `1`**:
`∫_{S^3} ξ₁² h(ξ₀² + ξ₁², ξ₂² + ξ₃²) dσ = π² ∫_0^1 (1 - u) h(1 - u, u) du`. -/
theorem integral_toSphere_fin_four_sq_one_mul_toric {h : ℝ × ℝ → ℝ}
    (hh : ContinuousOn h {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 ∧ p.1 + p.2 = 1}) :
    ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 *
          h ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2,
            (ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere =
      Real.pi ^ 2 * ∫ u in (0 : ℝ)..1, (1 - u) * h (1 - u, u) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  rw [← integral_toSphere_ambient_comp_piLpCongrLeft σ (fun x : EuclideanSpace ℝ (Fin 4) ↦
    x 1 ^ 2 * h (x 0 ^ 2 + x 1 ^ 2, x 2 ^ 2 + x 3 ^ 2)),
    ← integral_toSphere_fin_four_sq_zero_mul_toric hh]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  have hcoord (i : Fin 4) :
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ (ξ : EuclideanSpace ℝ (Fin 4))) i =
        (ξ : EuclideanSpace ℝ (Fin 4)) (σ i) := by
    simp [LinearIsometryEquiv.piLpCongrLeft_apply, σ]
  rw [hcoord 0, hcoord 1, hcoord 2, hcoord 3, show σ 0 = 1 by decide, show σ 1 = 0 by decide,
    show σ 2 = 2 by decide, show σ 3 = 3 by decide, add_comm ((ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2)]

/-- **Coordinate-squared toric simplex reduction on $S^3$ for `μ ∈ ({0, 1} : Set (Fin 4))`**. -/
theorem integral_toSphere_fin_four_sq_mem_zero_one_mul_toric {μ : Fin 4}
    (hμ : μ ∈ ({0, 1} : Set (Fin 4))) {h : ℝ × ℝ → ℝ}
    (hh : ContinuousOn h {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 ∧ p.1 + p.2 = 1}) :
    ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (ξ : EuclideanSpace ℝ (Fin 4)) μ ^ 2 *
          h ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2,
            (ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere =
      Real.pi ^ 2 * ∫ u in (0 : ℝ)..1, (1 - u) * h (1 - u, u) := by
  rcases hμ with rfl | rfl
  · exact integral_toSphere_fin_four_sq_zero_mul_toric hh
  · exact integral_toSphere_fin_four_sq_one_mul_toric hh

/-- **Coordinate-squared toric simplex reduction on $S^3$ at index `2`**:
`∫_{S^3} ξ₂² h(ξ₀² + ξ₁², ξ₂² + ξ₃²) dσ = π² ∫_0^1 u h(1 - u, u) du`. -/
theorem integral_toSphere_fin_four_sq_two_mul_toric {h : ℝ × ℝ → ℝ}
    (hh : ContinuousOn h {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 ∧ p.1 + p.2 = 1}) :
    ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 *
          h ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2,
            (ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere =
      Real.pi ^ 2 * ∫ u in (0 : ℝ)..1, u * h (1 - u, u) := by
  have hc2 : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      (ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 2).comp continuous_subtypeVal).pow 2
  rw [integral_toSphere_hopfSphereMap_of_continuous
    (g := fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      (ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 *
        h ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2,
          (ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2))
    (hc2.mul (continuous_toric_on_sphere hh))]
  have htorus (θ : ℝ) :
      (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (hopfSphereMap θ φ ψ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 *
          h ((hopfSphereMap θ φ ψ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
              (hopfSphereMap θ φ ψ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2,
            (hopfSphereMap θ φ ψ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
              (hopfSphereMap θ φ ψ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)) =
        2 * Real.pi ^ 2 * (Real.sin θ ^ 2 * h (1 - Real.sin θ ^ 2, Real.sin θ ^ 2)) := by
    simp_rw [hopfSphereMap_sq_zero_add_one, hopfSphereMap_sq_two_add_three,
      hopfSphereMap_apply_two, mul_pow, Real.cos_sq' θ]
    have hψ : (∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (Real.sin θ ^ 2 * Real.cos ψ ^ 2) * h (1 - Real.sin θ ^ 2, Real.sin θ ^ 2)) =
        Real.pi * (Real.sin θ ^ 2 * h (1 - Real.sin θ ^ 2, Real.sin θ ^ 2)) := by
      have hrew : (fun ψ : ℝ ↦ (Real.sin θ ^ 2 * Real.cos ψ ^ 2) *
          h (1 - Real.sin θ ^ 2, Real.sin θ ^ 2)) =
        fun ψ ↦ (Real.sin θ ^ 2 * h (1 - Real.sin θ ^ 2, Real.sin θ ^ 2)) * Real.cos ψ ^ 2 :=
        funext fun _ ↦ by ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_cos_sq_zero_two_pi]; ring
    rw [intervalIntegral.integral_const, hψ, smul_eq_mul, sub_zero]; ring
  simp_rw [htorus]
  rw [show (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ * Real.sin θ *
      (2 * Real.pi ^ 2 * (Real.sin θ ^ 2 * h (1 - Real.sin θ ^ 2, Real.sin θ ^ 2)))) =
      Real.pi ^ 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (2 * Real.sin θ * Real.cos θ) *
          (Real.sin θ ^ 2 * h (1 - Real.sin θ ^ 2, Real.sin θ ^ 2)) by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring,
    integral_zero_pi_div_two_two_cos_sin_comp_sin_sq (fun u ↦ u * h (1 - u, u))]

/-- **Coordinate-squared toric simplex reduction on $S^3$ at index `3`**:
`∫_{S^3} ξ₃² h(ξ₀² + ξ₁², ξ₂² + ξ₃²) dσ = π² ∫_0^1 u h(1 - u, u) du`. -/
theorem integral_toSphere_fin_four_sq_three_mul_toric {h : ℝ × ℝ → ℝ}
    (hh : ContinuousOn h {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 ∧ p.1 + p.2 = 1}) :
    ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 *
          h ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2,
            (ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere =
      Real.pi ^ 2 * ∫ u in (0 : ℝ)..1, u * h (1 - u, u) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  rw [← integral_toSphere_ambient_comp_piLpCongrLeft σ (fun x : EuclideanSpace ℝ (Fin 4) ↦
    x 3 ^ 2 * h (x 0 ^ 2 + x 1 ^ 2, x 2 ^ 2 + x 3 ^ 2)),
    ← integral_toSphere_fin_four_sq_two_mul_toric hh]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  have hcoord (i : Fin 4) :
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ (ξ : EuclideanSpace ℝ (Fin 4))) i =
        (ξ : EuclideanSpace ℝ (Fin 4)) (σ i) := by
    simp [LinearIsometryEquiv.piLpCongrLeft_apply, σ]
  rw [hcoord 0, hcoord 1, hcoord 2, hcoord 3, show σ 0 = 0 by decide, show σ 1 = 1 by decide,
    show σ 2 = 3 by decide, show σ 3 = 2 by decide, add_comm ((ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)]

/-- **Coordinate-squared toric simplex reduction on $S^3$ for `ν ∈ ({2, 3} : Set (Fin 4))`**. -/
theorem integral_toSphere_fin_four_sq_mem_two_three_mul_toric {ν : Fin 4}
    (hν : ν ∈ ({2, 3} : Set (Fin 4))) {h : ℝ × ℝ → ℝ}
    (hh : ContinuousOn h {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 ∧ p.1 + p.2 = 1}) :
    ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (ξ : EuclideanSpace ℝ (Fin 4)) ν ^ 2 *
          h ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2,
            (ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere =
      Real.pi ^ 2 * ∫ u in (0 : ℝ)..1, u * h (1 - u, u) := by
  rcases hν with rfl | rfl
  · exact integral_toSphere_fin_four_sq_two_mul_toric hh
  · exact integral_toSphere_fin_four_sq_three_mul_toric hh

end HopfCoordinates

/-! ### Section 3: Surface area of $S^3$, ellipsoidal Wodzicki identity, and degree sharpness -/

section EllipsoidalAndSharpness

/-- The unnormalized surface area of the unit three-sphere $S^3 \subset \mathbb{R}^4$ equals
$2\pi^2$. -/
theorem toSphere_real_univ_fin_four :
    (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real Set.univ = 2 * Real.pi ^ 2 := by
  rw [toSphere_real_univ_fin_succ 2, integral_cos_pow_neg_pi_div_two_succ 0,
    integral_cos_pow_neg_pi_div_two_zero, toSphere_real_univ_fin_three]
  ring

/-- **Ellipsoidal Wodzicki surface integral on $S^3 \subset \mathbb{R}^4$**: for any positive
semi-axes `a : Fin 4 → ℝ` (`∀ j, 0 < a j`),
`∫_{S^3} ((∑ j, ξ_j² / a_j²)²)⁻¹ dσ = 2π² ∏ j, a_j`. -/
theorem integral_toSphere_fin_four_ellipsoidal_inv_sq {a : Fin 4 → ℝ} (ha : ∀ j, 0 < a j) :
    ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ((∑ j : Fin 4, ((ξ : EuclideanSpace ℝ (Fin 4)) j) ^ 2 / (a j) ^ 2) ^ 2)⁻¹
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere =
      2 * Real.pi ^ 2 * ∏ j : Fin 4, a j := by
  let H : EuclideanSpace ℝ (Fin 4) → ℝ := fun u ↦ ((‖u‖ ^ 2) ^ 2)⁻¹
  have hH_cont : ContinuousOn H ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) :=
    ContinuousOn.inv₀ ((continuous_norm.pow 2 |>.pow 2).continuousOn) fun _ hu ↦
      pow_ne_zero 2 (pow_ne_zero 2 (norm_ne_zero_iff.mpr (mem_compl_singleton_iff.mp hu)))
  have hH_hom : IsPositivelyHomogeneousOffZero (-(4 : ℝ)) H := fun u _ t ht ↦ by
    dsimp only [H]
    rw [norm_smul, Real.norm_of_nonneg ht.le, mul_pow, mul_pow, mul_inv,
      Real.rpow_neg ht.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have hlhs : (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      ((∑ j : Fin 4, ((ξ : EuclideanSpace ℝ (Fin 4)) j) ^ 2 / (a j) ^ 2) ^ 2)⁻¹) =
      fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ H (euclideanDiagScale a ξ) := by
    ext ξ; dsimp only [H]; rw [EuclideanSpace.norm_sq_eq]; congr 2
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [euclideanDiagScale_apply, Real.norm_eq_abs, sq_abs, div_pow]
  have hrhs : (∫ η : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, H η
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere) = 2 * Real.pi ^ 2 := by
    rw [show (fun η : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ H η) = fun _ ↦ (1 : ℝ) from
      funext fun η ↦ by simp [H, norm_eq_of_mem_sphere η],
      integral_const, smul_eq_mul, mul_one, toSphere_real_univ_fin_four]
  rw [hlhs, integral_toSphere_euclideanDiagScale_of_continuousOn (by omega : 0 < 4) ha
    hH_cont hH_hom, hrhs, mul_comm]

/-- **Critical-degree sharpness witness on $S^3 \subset \mathbb{R}^4$**: the $0$-homogeneous
constant function `H₀ = 1` and positive scale tuple `a = ![2, 1, 1, 1]` violate the degree-`(-4)`
diagonal rescaling identity (`2π² ≠ 4π²`). -/
theorem not_integral_toSphere_euclideanDiagScale_const_fin_four :
    let H₀ : EuclideanSpace ℝ (Fin 4) → ℝ := fun _ ↦ 1
    let a : Fin 4 → ℝ := ![2, 1, 1, 1]
    (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, H₀ (euclideanDiagScale a ξ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere) ≠
      (∏ j : Fin 4, a j) *
        ∫ η : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, H₀ η
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere := by
  intro H₀ a
  have hprod : ∏ j : Fin 4, a j = 2 := by rw [Fin.prod_univ_four]; norm_num [a]
  have hone : (∫ η : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, (1 : ℝ)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere) = 2 * Real.pi ^ 2 := by
    rw [integral_const, smul_eq_mul, mul_one, toSphere_real_univ_fin_four]
  dsimp only [H₀]
  rw [hone, hprod]
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  linarith

end EllipsoidalAndSharpness

end MeasureTheory

end
