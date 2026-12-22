/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Sphere.Cap
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Stereographic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null

/-!
# Riemannian Volume, Equatorial Stereographic Integration, and Geodesic Polar Coordinates on `Sⁿ`

Measure-theoretic and integral-geometric foundations of the round unit sphere
`Sⁿ = Metric.sphere (0 : E) 1` in an `(n + 1)`-dimensional real inner product space `E`:

1. **Riemannian volume = `Measure.toSphere volume`**: identification of
   `TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1)` with `(volume : Measure E).toSphere`,
   total mass `TauCeti.roundSphereVolume n`, finiteness, null singletons for `1 ≤ n`, and
   `O(n + 1)`-invariance.
2. **Equatorial stereographic projection**: `TauCeti.equatorialStereo`,
   `TauCeti.equatorialStereoInv`, chordal-height and `2`-Lipschitz estimates, conformal Jacobian
   `(2 / (1 + ‖y‖²))ⁿ`, and change-of-variables formulas for Lebesgue and Bochner integrals.
3. **Spherical geodesic distance and polar integration**: `TauCeti.sphereDist`,
   `TauCeti.sphereBallVolume`, chordal equivalence, hemisphere volume `|Sⁿ| / 2`, and geodesic polar
   integration with weight `(sin r)ⁿ⁻¹` for distance and height functions.
4. **Rotation-invariant pole averages and stereographic drift**: `TauCeti.stereoOmega`,
   `TauCeti.stereoDrift`, norm formulas, `O(n + 1)`-invariance, mean-zero drift by reflection
   symmetry, and integrability and positivity of `|⟪x, z⟫|ˢ` for `s > -1`.

## Main declarations

* `TauCeti.riemannianVolume_sphere_eq_toSphere`, `TauCeti.riemannianVolume_sphere_univ`,
  `TauCeti.riemannianTotalVolume_sphere_eq_roundSphereVolume`,
  `TauCeti.isFiniteMeasure_riemannianVolume_sphere`, `TauCeti.riemannianVolume_sphere_singleton`,
  `TauCeti.measurePreserving_unitSphereEquiv_riemannianVolume`.
* `TauCeti.equatorialStereoInv`, `TauCeti.equatorialStereo`,
  `TauCeti.one_sub_inner_equatorialStereoInv`,
  `TauCeti.one_sub_inner_equatorialStereoInv_equatorialStereoInv`,
  `TauCeti.norm_sub_equatorialStereoInv_le`, `TauCeti.lipschitzWith_equatorialStereoInv`,
  `TauCeti.lintegral_riemannianVolume_sphere_eq_equatorialStereo`,
  `TauCeti.map_withDensity_equatorialStereoInv`,
  `TauCeti.integral_riemannianVolume_sphere_eq_equatorialStereo`,
  `TauCeti.integrable_riemannianVolume_sphere_iff_equatorialStereo`.
* `TauCeti.sphereDist`, `TauCeti.sphereBallVolume`, `TauCeti.two_div_pi_mul_sphereDist_le_norm_sub`,
  `TauCeti.norm_sub_le_sphereDist`, `TauCeti.riemannianVolume_sphere_hemisphere`,
  `TauCeti.lintegral_comp_sphereDist_riemannianVolume`,
  `TauCeti.integrable_comp_sphereDist_riemannianVolume_iff`,
  `TauCeti.integral_comp_sphereDist_riemannianVolume`,
  `TauCeti.lintegral_comp_inner_riemannianVolume`,
  `TauCeti.integrable_comp_inner_riemannianVolume_iff`,
  `TauCeti.integral_comp_inner_riemannianVolume`.
* `TauCeti.stereoOmega`, `TauCeti.stereoDrift`, `TauCeti.norm_stereoDrift_eq`,
  `TauCeti.integrable_norm_stereoDrift_rpow`, `TauCeti.integrable_stereoDrift`,
  `TauCeti.integral_norm_stereoDrift_rpow_eq`, `TauCeti.integral_stereoDrift_eq_zero`,
  `TauCeti.integrable_abs_inner_rpow`, `TauCeti.integral_abs_inner_rpow_eq`,
  `TauCeti.integral_abs_inner_rpow_pos`.
-/

public section

open Bundle MeasureTheory Measure Metric Module Set Filter Function
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

noncomputable section

namespace TauCeti

/-! ### Section 1: Riemannian Volume of the Round Unit Sphere -/

section SphereVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} [Fact (finrank ℝ E = n + 1)]

private theorem det_gram_conformal {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u : Fin n → V) (c : ℝ) (h : ∀ i j, ⟪u i, u j⟫ = c ^ 2 * if i = j then 1 else 0) :
    (Matrix.gram ℝ u).det = (c ^ n) ^ 2 := by
  have hgram : Matrix.gram ℝ u = (c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simp only [Matrix.gram_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, h]
  rw [hgram, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← pow_mul, mul_comm 2 n,
    pow_mul]

private theorem riemannianJacobian_stereographic'_symm (v : sphere (0 : E) 1)
    (y : EuclideanSpace ℝ (Fin n)) :
    riemannianJacobian (I := 𝓡 n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (stereographic' n v).symm y = (4 / (‖y‖ ^ 2 + 4)) ^ n := by
  rw [riemannianJacobian_eq_sqrt_det_gram, det_gram_conformal _ (4 / (‖y‖ ^ 2 + 4)),
    Real.sqrt_sq (by positivity)]
  intro i j
  simp only [OrthonormalBasis.coe_toBasis]
  rw [inner_mfderiv_stereographic'_symm,
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal i j]

private theorem normDet_fderiv_coe_stereographic'_symm (v : sphere (0 : E) 1)
    (y : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (((↑) : sphere (0 : E) 1 → E) ∘ (stereographic' n v).symm) y).normDet =
      (4 / (‖y‖ ^ 2 + 4)) ^ n := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  have hsymm : MDifferentiableAt (𝓡 n) (𝓡 n) (stereographic' n v).symm y :=
    mdifferentiableAt_atlas_symm (e := stereographic' n v) (Exists.intro v rfl) (by simp)
  have hdiff (a : TangentSpace (𝓡 n) y) :
      mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) ((stereographic' n v).symm y)
          (mfderiv (𝓡 n) (𝓡 n) (stereographic' n v).symm y a) =
        fderiv ℝ (((↑) : sphere (0 : E) 1 → E) ∘ (stereographic' n v).symm) y a := by
    rw [← mvfderiv_comp_apply y ((contMDiff_coe_sphere (m := 1) _).mdifferentiableAt one_ne_zero)
      hsymm, mvfderiv_eq_fderiv]; rfl
  have hsq := LinearMap.normDet_sq_eq_det_gram (U := EuclideanSpace ℝ (Fin n))
    (fderiv ℝ (((↑) : sphere (0 : E) 1 → E) ∘ (stereographic' n v).symm) y).toLinearMap b
  simp only [RCLike.ofReal_real_eq_id, id_eq, ContinuousLinearMap.coe_coe] at hsq
  rw [det_gram_conformal _ (4 / (‖y‖ ^ 2 + 4)) fun i j ↦ by
    rw [← hdiff (b i), ← hdiff (b j), ← inner_tangentSpace_sphere,
      inner_mfderiv_stereographic'_symm, orthonormal_iff_ite.mp b.orthonormal i j]] at hsq
  exact (sq_eq_sq₀ (LinearMap.normDet_nonneg _) (by positivity)).mp hsq

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem riemannianVolume_sphere_apply_eq_toSphere_of_notMem (v : sphere (0 : E) 1)
    {s : Set (sphere (0 : E) 1)} (hs : MeasurableSet s) (hv : v ∉ s) :
    riemannianVolume (𝓡 n) (sphere (0 : E) 1) s = (volume : Measure E).toSphere s := by
  set Φ := (stereographic' n v).symm
  set ψ := ((↑) : sphere (0 : E) 1 → E) ∘ Φ
  set A : Set (EuclideanSpace ℝ (Fin n)) := stereographic' n v '' s
  have hs_sub : s ⊆ (stereographic' n v).source := fun x hx ↦ by
    simp only [stereographic'_source, mem_compl_iff, mem_singleton_iff]
    exact fun h ↦ hv (h ▸ hx)
  have hA_meas : MeasurableSet A := by
    have hpre : Φ ⁻¹' s = A := by
      ext y; refine ⟨fun hy ↦ ⟨Φ y, hy, (stereographic' n v).right_inv (by simp)⟩, ?_⟩
      rintro ⟨x, hx, rfl⟩; simpa [Φ, (stereographic' n v).left_inv (hs_sub hx)] using hx
    rw [← hpre]; exact hs.preimage (Φ.isOpenEmbedding (by simp [Φ])).measurableEmbedding.measurable
  have him_s : Φ '' A = s := by
    ext x; refine ⟨?_, fun hx ↦ ⟨stereographic' n v x, ⟨x, hx, rfl⟩,
      (stereographic' n v).left_inv (hs_sub hx)⟩⟩
    rintro ⟨y, ⟨x', hx', rfl⟩, rfl⟩; simpa [Φ, (stereographic' n v).left_inv (hs_sub hx')] using hx'
  have hΦ_inj : InjOn Φ A := fun y₁ _ y₂ _ h ↦ by
    simpa [Φ, (stereographic' n v).right_inv (by simp)] using congrArg (stereographic' n v) h
  have hRiem := Module.Basis.setLIntegral_riemannianVolume_image_of_injOn (I := 𝓡 n)
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis rfl hA_meas hΦ_inj
    (fun y _ ↦
      mdifferentiableAt_atlas_symm (e := stereographic' n v) (Exists.intro v rfl) (by simp))
    (fun _ ↦ 1)
  simp only [him_s, lintegral_one, Measure.restrict_apply_univ, mul_one,
    OrthonormalBasis.addHaar_eq_volume] at hRiem
  have harea := lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image hA_meas
    (fun y _ ↦ (contDiff_coe_comp_stereographic'_symm v (k := 1)).differentiable one_ne_zero y)
    (fun y _ ↦ injective_fderiv_coe_comp_stereographic'_symm v y)
    (fun y₁ hy₁ y₂ hy₂ h ↦ hΦ_inj hy₁ hy₂ (Subtype.ext h))
  have hdim_sub : finrank ℝ E - 1 = n := by rw [Fact.out (p := finrank ℝ E = n + 1)]; omega
  rw [finrank_euclideanSpace_fin, show ψ '' A = ((↑) : sphere (0 : E) 1 → E) '' s by
    rw [← him_s, image_comp]] at harea
  rw [toSphere_volume_eq_comap_euclideanHausdorffMeasure, hdim_sub,
    (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).comap_apply, hRiem, ← harea]
  exact setLIntegral_congr_fun hA_meas fun y _ ↦ by
    rw [riemannianJacobian_stereographic'_symm, normDet_fderiv_coe_stereographic'_symm]

/-- Identification of Riemannian volume on `Sⁿ` with `(volume : Measure E).toSphere`. -/
theorem riemannianVolume_sphere_eq_toSphere :
    riemannianVolume (𝓡 n) (sphere (0 : E) 1) = (volume : Measure E).toSphere := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by
    rw [Fact.out (p := finrank ℝ E = n + 1)]; omega)
  obtain ⟨v₀, hv₀⟩ := exists_norm_eq E zero_le_one
  let v : sphere (0 : E) 1 := ⟨v₀, mem_sphere_zero_iff_norm.mpr hv₀⟩
  have hv_neg : v ≠ -v := fun h ↦ by
    have hval := congrArg (fun x : sphere (0 : E) 1 ↦ ‖(x : E) + (v : E)‖) h
    simp only [coe_neg_sphere, neg_add_cancel, norm_zero, ← two_smul ℝ (v : E), norm_smul,
      Real.norm_eq_abs, abs_two, norm_eq_of_mem_sphere v, mul_one] at hval
    norm_num at hval
  ext s hs
  have hsing : MeasurableSet ({v} : Set (sphere (0 : E) 1)) := measurableSet_singleton v
  rw [← measure_inter_add_sdiff s hsing,
    ← measure_inter_add_sdiff s hsing (μ := (volume : Measure E).toSphere)]
  exact congrArg₂ (· + ·)
    (riemannianVolume_sphere_apply_eq_toSphere_of_notMem (-v) (hs.inter hsing)
      fun h ↦ hv_neg h.2.symm)
    (riemannianVolume_sphere_apply_eq_toSphere_of_notMem v (hs.diff hsing) fun h ↦ h.2 rfl)

/-- The total Riemannian volume of `Sⁿ` is `ENNReal.ofReal (roundSphereVolume n)`. -/
theorem riemannianVolume_sphere_univ :
    riemannianVolume (𝓡 n) (sphere (0 : E) 1) univ = ENNReal.ofReal (roundSphereVolume n) := by
  rw [riemannianVolume_sphere_eq_toSphere, toSphere_volume_apply_univ,
    roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, Fact.out (p := finrank ℝ E = n + 1)]
  norm_cast

/-- The real total Riemannian volume of `Sⁿ` equals `TauCeti.roundSphereVolume n`. -/
theorem riemannianTotalVolume_sphere_eq_roundSphereVolume :
    riemannianTotalVolume (𝓡 n) (sphere (0 : E) 1) = roundSphereVolume n := by
  rw [riemannianTotalVolume_def, Measure.real, riemannianVolume_sphere_univ,
    ENNReal.toReal_ofReal (roundSphereVolume_pos n).le]

/-- The Riemannian volume measure on the round unit sphere is a finite measure. -/
theorem isFiniteMeasure_riemannianVolume_sphere :
    IsFiniteMeasure (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
  rw [riemannianVolume_sphere_eq_toSphere]; infer_instance

/-- On `Sⁿ` with `1 ≤ n`, every singleton has Riemannian volume zero. -/
theorem riemannianVolume_sphere_singleton (hn : 1 ≤ n) (z : sphere (0 : E) 1) :
    riemannianVolume (𝓡 n) (sphere (0 : E) 1) {z} = 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hsub : ({z} : Set (sphere (0 : E) 1)) ⊆ (extChartAt (𝓡 n) z).source := by
    intro x hx; rw [mem_singleton_iff.mp hx]; exact mem_extChartAt_source z
  rw [riemannianVolume_eq_zero_iff_image_of_subset hsub volume, image_singleton]
  exact measure_singleton _

/-- Linear isometries induce measure-preserving maps between round unit spheres. -/
theorem measurePreserving_unitSphereEquiv_riemannianVolume {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [Fact (finrank ℝ F = n + 1)] (e : E ≃ₗᵢ[ℝ] F) :
    MeasurePreserving (LinearIsometryEquiv.unitSphereEquiv e)
      (riemannianVolume (𝓡 n) (sphere (0 : E) 1))
      (riemannianVolume (𝓡 n) (sphere (0 : F) 1)) := by
  simpa only [LinearIsometryEquiv.coe_unitSphereRiemannianIsometry] using
    (e.unitSphereRiemannianIsometry (n := n) (k := n)).measurePreserving_riemannianVolume

omit [FiniteDimensional ℝ E] in
private theorem measurableEmbedding_unitSphereEquiv {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ₗᵢ[ℝ] F) : MeasurableEmbedding (LinearIsometryEquiv.unitSphereEquiv e) := by
  have h : ⇑e.unitSphereIsometryEquiv.toHomeomorph = LinearIsometryEquiv.unitSphereEquiv e :=
    funext fun x ↦ Subtype.ext (by simp)
  exact h ▸ e.unitSphereIsometryEquiv.toHomeomorph.measurableEmbedding

end SphereVolume

/-! ### Section 2: Equatorial Stereographic Projection and Change of Variables -/

section EquatorialStereo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (n : ℕ) [Fact (finrank ℝ E = n + 1)]

/-- Inverse equatorial stereographic projection from pole `z ∈ Sⁿ`, rescaled by `2` so the
conformal factor is `2 / (1 + ‖y‖²)`. -/
def equatorialStereoInv (z : sphere (0 : E) 1) (y : EuclideanSpace ℝ (Fin n)) : sphere (0 : E) 1 :=
  (stereographic' n z).symm ((2 : ℝ) • y)

theorem equatorialStereoInv_def (z : sphere (0 : E) 1) (y : EuclideanSpace ℝ (Fin n)) :
    equatorialStereoInv n z y = (stereographic' n z).symm ((2 : ℝ) • y) := (rfl)

/-- Equatorial stereographic projection from pole `z ∈ Sⁿ`, inverse to `equatorialStereoInv n z`.
-/
def equatorialStereo (z : sphere (0 : E) 1) (x : sphere (0 : E) 1) : EuclideanSpace ℝ (Fin n) :=
  (1 / 2 : ℝ) • stereographic' n z x

theorem equatorialStereo_def (z : sphere (0 : E) 1) (x : sphere (0 : E) 1) :
    equatorialStereo n z x = (1 / 2 : ℝ) • stereographic' n z x := (rfl)

@[simp] theorem equatorialStereo_equatorialStereoInv (z : sphere (0 : E) 1)
    (y : EuclideanSpace ℝ (Fin n)) :
    equatorialStereo n z (equatorialStereoInv n z y) = y := by
  rw [equatorialStereo_def, equatorialStereoInv_def, (stereographic' n z).right_inv (by simp),
    smul_smul]; norm_num

@[simp] theorem equatorialStereoInv_equatorialStereo {z x : sphere (0 : E) 1} (hx : x ≠ z) :
    equatorialStereoInv n z (equatorialStereo n z x) = x := by
  rw [equatorialStereoInv_def, equatorialStereo_def, smul_smul]; norm_num
  exact (stereographic' n z).left_inv (by simpa [stereographic'_source] using hx)

theorem equatorialStereoInv_ne (z : sphere (0 : E) 1) (y : EuclideanSpace ℝ (Fin n)) :
    equatorialStereoInv n z y ≠ z := by
  have h := (stereographic' n z).map_target (by simp : (2 : ℝ) • y ∈ (stereographic' n z).target)
  simpa [stereographic'_source, equatorialStereoInv_def] using h

theorem equatorialStereoInv_injective (z : sphere (0 : E) 1) :
    Injective (equatorialStereoInv n z) :=
  LeftInverse.injective (equatorialStereo_equatorialStereoInv n z)

@[simp] theorem range_equatorialStereoInv (z : sphere (0 : E) 1) :
    range (equatorialStereoInv n z) = {z}ᶜ := by
  ext x; simp only [mem_range, mem_compl_iff, mem_singleton_iff]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ equatorialStereoInv_ne n z y,
    fun hx ↦ ⟨equatorialStereo n z x, equatorialStereoInv_equatorialStereo n hx⟩⟩

/-- Ambient-space formula for inverse equatorial stereographic projection from pole `z`. -/
theorem coe_equatorialStereoInv (z : sphere (0 : E) 1) (y : EuclideanSpace ℝ (Fin n)) :
    (equatorialStereoInv n z y : E) =
      (1 + ‖y‖ ^ 2)⁻¹ •
        ((2 : ℝ) • (((OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
            (ne_zero_of_mem_unit_sphere z)).repr.symm y : (ℝ ∙ (z : E))ᗮ) : E) +
          (‖y‖ ^ 2 - 1) • (z : E)) := by
  have hcoe := congr_fun (coe_comp_stereographic'_symm z) ((2 : ℝ) • y)
  simp only [Function.comp_apply, stereoInvFunAux_apply, map_smul, Submodule.coe_smul_of_tower,
    norm_smul, Real.norm_eq_abs, abs_two, Submodule.norm_coe, LinearIsometryEquiv.norm_map] at hcoe
  change (equatorialStereoInv n z y : E) = _ at hcoe
  rw [hcoe, show (2 * ‖y‖) ^ 2 + 4 = 4 * (1 + ‖y‖ ^ 2) by ring,
    show (2 * ‖y‖) ^ 2 - 4 = 4 * (‖y‖ ^ 2 - 1) by ring, mul_inv, smul_add, smul_add,
    smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1 <;> congr 1 <;> ring

@[simp] theorem equatorialStereoInv_zero (z : sphere (0 : E) 1) :
    equatorialStereoInv n z 0 = -z := by ext; simp [coe_equatorialStereoInv]

@[simp] theorem equatorialStereo_neg_self (z : sphere (0 : E) 1) :
    equatorialStereo n z (-z) = 0 := by
  rw [← equatorialStereoInv_zero n z, equatorialStereo_equatorialStereoInv]

theorem contMDiff_equatorialStereoInv (z : sphere (0 : E) 1) :
    ContMDiff (𝓡 n) (𝓡 n) ω (equatorialStereoInv n z) :=
  (isSmoothEmbedding_stereographic'_symm z).contMDiff.comp
    ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).contDiff.contMDiff

theorem continuous_equatorialStereoInv (z : sphere (0 : E) 1) :
    Continuous (equatorialStereoInv n z) := (contMDiff_equatorialStereoInv n z).continuous

theorem contMDiffOn_equatorialStereo (z : sphere (0 : E) 1) :
    ContMDiffOn (𝓡 n) (𝓡 n) ω (equatorialStereo n z) {z}ᶜ := by
  have hatlas : stereographic' n z ∈ atlas (EuclideanSpace ℝ (Fin n)) (sphere (0 : E) 1) :=
    Exists.intro z rfl
  have h2 : ContMDiffOn (𝓡 n) (𝓡 n) ω (stereographic' n z) {z}ᶜ := by
    simpa only [stereographic'_source] using
      contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hatlas)
  exact ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).contDiff.contMDiff
    |>.comp_contMDiffOn h2

theorem continuousOn_equatorialStereo (z : sphere (0 : E) 1) :
    ContinuousOn (equatorialStereo n z) {z}ᶜ := (contMDiffOn_equatorialStereo n z).continuousOn

/-- Height of `equatorialStereoInv n z y` along `z`: `(‖y‖² - 1) / (1 + ‖y‖²)`. -/
theorem inner_equatorialStereoInv_pole (z : sphere (0 : E) 1) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪(equatorialStereoInv n z y : E), (z : E)⟫ = (‖y‖ ^ 2 - 1) / (1 + ‖y‖ ^ 2) := by
  set U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
    (ne_zero_of_mem_unit_sphere z)).repr
  have horth : ⟪((U.symm y : (ℝ ∙ (z : E))ᗮ) : E), (z : E)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (U.symm y).property
  rw [coe_equatorialStereoInv, real_inner_smul_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, horth, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere z]
  ring

/-- Conformal-factor height identity `1 - ⟪equatorialStereoInv n z y, z⟫ = 2 / (1 + ‖y‖²)`. -/
theorem one_sub_inner_equatorialStereoInv (z : sphere (0 : E) 1) (y : EuclideanSpace ℝ (Fin n)) :
    1 - ⟪(equatorialStereoInv n z y : E), (z : E)⟫ = 2 / (1 + ‖y‖ ^ 2) := by
  rw [inner_equatorialStereoInv_pole]; have : 1 + ‖y‖ ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- Exact chordal-height identity in equatorial stereographic coordinates. -/
theorem one_sub_inner_equatorialStereoInv_equatorialStereoInv (z : sphere (0 : E) 1)
    (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    1 - ⟪(equatorialStereoInv n z y₁ : E), (equatorialStereoInv n z y₂ : E)⟫ =
      2 * ‖y₁ - y₂‖ ^ 2 / ((1 + ‖y₁‖ ^ 2) * (1 + ‖y₂‖ ^ 2)) := by
  set U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
    (ne_zero_of_mem_unit_sphere z)).repr
  have h1 : ⟪((U.symm y₁ : (ℝ ∙ (z : E))ᗮ) : E), (z : E)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (U.symm y₁).property
  have h2 : ⟪(z : E), ((U.symm y₂ : (ℝ ∙ (z : E))ᗮ) : E)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (U.symm y₂).property
  have h12 : ⟪((U.symm y₁ : (ℝ ∙ (z : E))ᗮ) : E), ((U.symm y₂ : (ℝ ∙ (z : E))ᗮ) : E)⟫ =
      ⟪y₁, y₂⟫ := by rw [← Submodule.coe_inner, LinearIsometryEquiv.inner_map_map]
  have hp1 : 1 + ‖y₁‖ ^ 2 ≠ 0 := by positivity
  have hp2 : 1 + ‖y₂‖ ^ 2 ≠ 0 := by positivity
  rw [coe_equatorialStereoInv, coe_equatorialStereoInv, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, h1, h2, h12, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere z, norm_sub_sq_real]
  field_simp; ring

/-- Inverse equatorial stereographic projection is `2`-Lipschitz in ambient norm. -/
theorem norm_sub_equatorialStereoInv_le (z : sphere (0 : E) 1)
    (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    ‖(equatorialStereoInv n z y₁ : E) - (equatorialStereoInv n z y₂ : E)‖ ≤ 2 * ‖y₁ - y₂‖ := by
  have hsq : ‖(equatorialStereoInv n z y₁ : E) - (equatorialStereoInv n z y₂ : E)‖ ^ 2 ≤
      (2 * ‖y₁ - y₂‖) ^ 2 := by
    have hnorm : ‖(equatorialStereoInv n z y₁ : E) - (equatorialStereoInv n z y₂ : E)‖ ^ 2 =
        2 * (1 - ⟪(equatorialStereoInv n z y₁ : E), (equatorialStereoInv n z y₂ : E)⟫) := by
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]; ring
    rw [hnorm, one_sub_inner_equatorialStereoInv_equatorialStereoInv]
    have hden : (1 : ℝ) ≤ (1 + ‖y₁‖ ^ 2) * (1 + ‖y₂‖ ^ 2) :=
      one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (sq_nonneg _))
        (le_add_of_nonneg_right (sq_nonneg _))
    calc
      2 * (2 * ‖y₁ - y₂‖ ^ 2 / ((1 + ‖y₁‖ ^ 2) * (1 + ‖y₂‖ ^ 2)))
          = 4 * ‖y₁ - y₂‖ ^ 2 / ((1 + ‖y₁‖ ^ 2) * (1 + ‖y₂‖ ^ 2)) := by ring
      _ ≤ 4 * ‖y₁ - y₂‖ ^ 2 / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hden
      _ = (2 * ‖y₁ - y₂‖) ^ 2 := by ring
  nlinarith [norm_nonneg ((equatorialStereoInv n z y₁ : E) - (equatorialStereoInv n z y₂ : E)),
    norm_nonneg (y₁ - y₂)]

/-- Inverse equatorial stereographic projection is `2`-Lipschitz on the unit sphere. -/
theorem lipschitzWith_equatorialStereoInv (z : sphere (0 : E) 1) :
    LipschitzWith 2 (equatorialStereoInv n z) :=
  LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    simpa only [Subtype.dist_eq, dist_eq_norm, NNReal.coe_ofNat] using
      norm_sub_equatorialStereoInv_le n z y₁ y₂

/-- Pullback of the round metric along `equatorialStereoInv n z`. -/
theorem inner_mfderiv_equatorialStereoInv (z : sphere (0 : E) 1)
    (y a b : EuclideanSpace ℝ (Fin n)) :
    ⟪mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n z) y a,
      mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n z) y b⟫ =
      (2 / (1 + ‖y‖ ^ 2)) ^ 2 * ⟪a, b⟫ := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have hcomp : equatorialStereoInv n z = (stereographic' n z).symm ∘ L := by
    ext y'; simp [equatorialStereoInv_def, L]
  have hsymm : MDifferentiableAt (𝓡 n) (𝓡 n) (stereographic' n z).symm (L y) :=
    mdifferentiableAt_atlas_symm (e := stereographic' n z) (Exists.intro z rfl) (by simp)
  have hmf (c : EuclideanSpace ℝ (Fin n)) :
      mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n z) y c =
        mfderiv (𝓡 n) (𝓡 n) (stereographic' n z).symm (L y) (L c) := by
    have h := (hsymm.hasMFDerivAt.comp y L.hasFDerivAt.hasMFDerivAt).mfderiv
    rw [← hcomp] at h; rw [h]; rfl
  rw [hmf a, hmf b]
  refine (inner_mfderiv_stereographic'_symm z (L y) (L a) (L b)).trans ?_
  simp only [L, smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs, abs_two,
    real_inner_smul_left, real_inner_smul_right]
  have : 1 + ‖y‖ ^ 2 ≠ 0 := by positivity
  have : (2 * ‖y‖) ^ 2 + 4 ≠ 0 := by positivity
  field_simp; ring

/-- The Riemannian Jacobian of `equatorialStereoInv n z` in the standard orthonormal basis of `ℝⁿ`.
-/
theorem riemannianJacobian_equatorialStereoInv (z : sphere (0 : E) 1)
    (y : EuclideanSpace ℝ (Fin n)) :
    riemannianJacobian (I := 𝓡 n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (equatorialStereoInv n z) y = (2 / (1 + ‖y‖ ^ 2)) ^ n := by
  rw [riemannianJacobian_eq_sqrt_det_gram, det_gram_conformal _ (2 / (1 + ‖y‖ ^ 2)),
    Real.sqrt_sq (by positivity)]
  intro i j; simp only [OrthonormalBasis.coe_toBasis]
  rw [inner_mfderiv_equatorialStereoInv,
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal i j]

variable [MeasurableSpace E] [BorelSpace E]

theorem measurableEmbedding_equatorialStereoInv (z : sphere (0 : E) 1) :
    MeasurableEmbedding (equatorialStereoInv n z) :=
  (((stereographic' n z).symm.isOpenEmbedding (by simp)).comp
    (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero).isOpenEmbedding).measurableEmbedding

variable [FiniteDimensional ℝ E]

/-- **Equatorial stereographic change of variables (Lebesgue integral).** -/
theorem lintegral_riemannianVolume_sphere_eq_equatorialStereo (hn : 1 ≤ n) (z : sphere (0 : E) 1)
    (f : sphere (0 : E) 1 → ℝ≥0∞) :
    ∫⁻ x : sphere (0 : E) 1, f x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
      ∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal ((2 / (1 + ‖y‖ ^ 2)) ^ n) * f (equatorialStereoInv n z y) ∂volume := by
  have hae :
      ({z}ᶜ : Set (sphere (0 : E) 1)) =ᵐ[riemannianVolume (𝓡 n) (sphere (0 : E) 1)] univ := by
    rw [ae_eq_univ, compl_compl]; exact riemannianVolume_sphere_singleton hn z
  have him : equatorialStereoInv n z '' univ = ({z}ᶜ : Set (sphere (0 : E) 1)) := by
    rw [image_univ, range_equatorialStereoInv]
  rw [← Measure.restrict_univ (μ := riemannianVolume (𝓡 n) (sphere (0 : E) 1)),
    ← Measure.restrict_congr_set hae, ← him,
    Module.Basis.setLIntegral_riemannianVolume_image_of_injOn (I := 𝓡 n)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis rfl MeasurableSet.univ
      (equatorialStereoInv_injective n z).injOn
      (fun y _ ↦ (contMDiff_equatorialStereoInv n z).mdifferentiable (by simp) y) f,
    OrthonormalBasis.addHaar_eq_volume, Measure.restrict_univ]
  exact lintegral_congr fun y ↦ by rw [riemannianJacobian_equatorialStereoInv]

/-- Pushforward of `(2 / (1 + ‖y‖²))ⁿ dy` along `equatorialStereoInv n z` is Riemannian volume.
-/
theorem map_withDensity_equatorialStereoInv (hn : 1 ≤ n) (z : sphere (0 : E) 1) :
    (volume.withDensity (fun y : EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal ((2 / (1 + ‖y‖ ^ 2)) ^ n))).map (equatorialStereoInv n z) =
      riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
  ext s hs
  have hmeas := (measurableEmbedding_equatorialStereoInv n z).measurable
  rw [Measure.map_apply hmeas hs, withDensity_apply _ (hs.preimage hmeas),
    ← lintegral_indicator (hs.preimage hmeas), ← lintegral_indicator_one hs,
    lintegral_riemannianVolume_sphere_eq_equatorialStereo n hn z]
  exact lintegral_congr fun y ↦ by by_cases hy : equatorialStereoInv n z y ∈ s <;> simp [hy]

/-- **Equatorial stereographic change of variables (Bochner integral).** -/
theorem integral_riemannianVolume_sphere_eq_equatorialStereo {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hn : 1 ≤ n) (z : sphere (0 : E) 1)
    (f : sphere (0 : E) 1 → F) :
    ∫ x : sphere (0 : E) 1, f x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
      ∫ y : EuclideanSpace ℝ (Fin n),
        ((2 / (1 + ‖y‖ ^ 2)) ^ n) • f (equatorialStereoInv n z y) ∂volume := by
  have hdens : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal ((2 / (1 + ‖y‖ ^ 2)) ^ n)) := by fun_prop
  rw [← map_withDensity_equatorialStereoInv n hn z,
    (measurableEmbedding_equatorialStereoInv n z).integral_map,
    integral_withDensity_eq_integral_toReal_smul hdens (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun y ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (by positivity)])

/-- **Equatorial stereographic change of variables (integrability).** -/
theorem integrable_riemannianVolume_sphere_iff_equatorialStereo {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hn : 1 ≤ n) (z : sphere (0 : E) 1)
    {f : sphere (0 : E) 1 → F} :
    Integrable f (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ↔
      Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        ((2 / (1 + ‖y‖ ^ 2)) ^ n) • f (equatorialStereoInv n z y)) volume := by
  have hdens : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal ((2 / (1 + ‖y‖ ^ 2)) ^ n)) := by fun_prop
  rw [← map_withDensity_equatorialStereoInv n hn z,
    (measurableEmbedding_equatorialStereoInv n z).integrable_map_iff,
    integrable_withDensity_iff_integrable_smul' hdens (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (.of_forall fun y ↦ by
    dsimp only [Function.comp_apply]; rw [ENNReal.toReal_ofReal (by positivity)])

end EquatorialStereo

/-! ### Section 3: Spherical Geodesic Distance and Geodesic Polar Integration -/

section SphereDist

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Spherical geodesic distance `sphereDist x y = arccos ⟪x, y⟫ ∈ [0, π]`. -/
def sphereDist (x y : sphere (0 : E) 1) : ℝ := Real.arccos ⟪(x : E), (y : E)⟫

theorem sphereDist_def (x y : sphere (0 : E) 1) :
    sphereDist x y = Real.arccos ⟪(x : E), (y : E)⟫ := (rfl)

private theorem abs_inner_coe_sphere_le_one (x y : sphere (0 : E) 1) :
    |⟪(x : E), (y : E)⟫| ≤ 1 := by
  have h := abs_real_inner_le_norm (x : E) (y : E)
  rwa [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one] at h

@[simp] theorem sphereDist_self (x : sphere (0 : E) 1) : sphereDist x x = 0 := by
  rw [sphereDist_def, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow,
    Real.arccos_one]

theorem sphereDist_symm (x y : sphere (0 : E) 1) : sphereDist x y = sphereDist y x := by
  rw [sphereDist_def, sphereDist_def, real_inner_comm]

theorem sphereDist_nonneg (x y : sphere (0 : E) 1) : 0 ≤ sphereDist x y := Real.arccos_nonneg _

theorem sphereDist_le_pi (x y : sphere (0 : E) 1) : sphereDist x y ≤ Real.pi := Real.arccos_le_pi _

theorem sphereDist_neg_right (x y : sphere (0 : E) 1) :
    sphereDist x (-y) = Real.pi - sphereDist x y := by
  rw [sphereDist_def, coe_neg_sphere, inner_neg_right, Real.arccos_neg, sphereDist_def]

theorem sphereDist_neg_left (x y : sphere (0 : E) 1) :
    sphereDist (-x) y = Real.pi - sphereDist x y := by
  rw [sphereDist_symm, sphereDist_neg_right, sphereDist_symm]

@[simp] theorem sphereDist_neg_self (x : sphere (0 : E) 1) : sphereDist x (-x) = Real.pi := by
  rw [sphereDist_neg_right, sphereDist_self, sub_zero]

@[simp] theorem cos_sphereDist (x y : sphere (0 : E) 1) :
    Real.cos (sphereDist x y) = ⟪(x : E), (y : E)⟫ :=
  have h := abs_le.mp (abs_inner_coe_sphere_le_one x y)
  Real.cos_arccos h.1 h.2

@[simp] theorem sphereDist_eq_zero_iff {x y : sphere (0 : E) 1} :
    sphereDist x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ Subtype.ext ((inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere x)
    (norm_eq_of_mem_sphere y)).mp (by rw [← cos_sphereDist x y, h, Real.cos_zero])), ?_⟩
  rintro rfl; exact sphereDist_self x

theorem sphereDist_pos_iff {x y : sphere (0 : E) 1} : 0 < sphereDist x y ↔ x ≠ y := by
  rw [lt_iff_le_and_ne, and_iff_right (sphereDist_nonneg x y), ne_comm, ne_eq,
    sphereDist_eq_zero_iff]

@[simp] theorem sphereDist_eq_pi_iff {x y : sphere (0 : E) 1} :
    sphereDist x y = Real.pi ↔ x = -y := by
  rw [← sphereDist_eq_zero_iff, sphereDist_neg_right, sub_eq_zero, eq_comm]

theorem sphereDist_lt_pi_iff {x y : sphere (0 : E) 1} :
    sphereDist x y < Real.pi ↔ x ≠ -y := by
  rw [lt_iff_le_and_ne, and_iff_right (sphereDist_le_pi x y), ne_eq, sphereDist_eq_pi_iff]

theorem sin_sphereDist_half_nonneg (x y : sphere (0 : E) 1) :
    0 ≤ Real.sin (sphereDist x y / 2) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [sphereDist_nonneg x y])
    (by linarith [sphereDist_le_pi x y, Real.pi_pos])

theorem cos_sphereDist_half_nonneg (x y : sphere (0 : E) 1) :
    0 ≤ Real.cos (sphereDist x y / 2) :=
  Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [sphereDist_nonneg x y, Real.pi_pos], by linarith [sphereDist_le_pi x y]⟩

/-- Half-angle identity `1 - ⟪x, y⟫ = 2 sin²(sphereDist x y / 2)`. -/
theorem one_sub_inner_eq_two_mul_sin_sq (x y : sphere (0 : E) 1) :
    1 - ⟪(x : E), (y : E)⟫ = 2 * Real.sin (sphereDist x y / 2) ^ 2 := by
  have hcos : ⟪(x : E), (y : E)⟫ = Real.cos (2 * (sphereDist x y / 2)) := by
    rw [mul_div_cancel₀ _ two_ne_zero, cos_sphereDist]
  rw [hcos, Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq (sphereDist x y / 2)]

/-- Half-angle identity `1 + ⟪x, y⟫ = 2 cos²(sphereDist x y / 2)`. -/
theorem one_add_inner_eq_two_mul_cos_sq (x y : sphere (0 : E) 1) :
    1 + ⟪(x : E), (y : E)⟫ = 2 * Real.cos (sphereDist x y / 2) ^ 2 := by
  have hcos : ⟪(x : E), (y : E)⟫ = Real.cos (2 * (sphereDist x y / 2)) := by
    rw [mul_div_cancel₀ _ two_ne_zero, cos_sphereDist]
  rw [hcos, Real.cos_two_mul]; ring

/-- Exact chordal-to-geodesic distance identity `‖x - y‖ = 2 sin(sphereDist x y / 2)`. -/
theorem norm_sub_eq_two_mul_sin (x y : sphere (0 : E) 1) :
    ‖(x : E) - (y : E)‖ = 2 * Real.sin (sphereDist x y / 2) := by
  have hsq : ‖(x : E) - (y : E)‖ ^ 2 = (2 * Real.sin (sphereDist x y / 2)) ^ 2 := by
    rw [norm_sub_sq_real, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y]
    linarith [one_sub_inner_eq_two_mul_sin_sq x y]
  exact (sq_eq_sq₀ (norm_nonneg _)
    (mul_nonneg zero_le_two (sin_sphereDist_half_nonneg x y))).mp hsq

/-- Linear isometries preserve spherical geodesic distance. -/
theorem sphereDist_map_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) (x y : sphere (0 : E) 1) :
    sphereDist (e.unitSphereEquiv x) (e.unitSphereEquiv y) = sphereDist x y := by
  simp only [sphereDist_def, LinearIsometryEquiv.coe_unitSphereEquiv_apply,
    LinearIsometryEquiv.inner_map_map]

theorem continuous_sphereDist :
    Continuous (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦ sphereDist p.1 p.2) :=
  Real.continuous_arccos.comp
    ((continuous_subtypeVal.comp continuous_fst).inner
      (continuous_subtypeVal.comp continuous_snd))

/-- Lower chordal-geodesic equivalence: `(2 / π) * sphereDist x y ≤ ‖x - y‖`. -/
theorem two_div_pi_mul_sphereDist_le_norm_sub (x y : sphere (0 : E) 1) :
    2 / Real.pi * sphereDist x y ≤ ‖(x : E) - (y : E)‖ := by
  rw [norm_sub_eq_two_mul_sin]
  have h := Real.mul_le_sin (x := sphereDist x y / 2)
    (by linarith [sphereDist_nonneg x y]) (by linarith [sphereDist_le_pi x y])
  linarith

/-- Upper chordal-geodesic equivalence: `‖x - y‖ ≤ sphereDist x y`. -/
theorem norm_sub_le_sphereDist (x y : sphere (0 : E) 1) :
    ‖(x : E) - (y : E)‖ ≤ sphereDist x y := by
  rw [norm_sub_eq_two_mul_sin]
  have h := Real.sin_le (x := sphereDist x y / 2) (by linarith [sphereDist_nonneg x y])
  linarith

/-- Open geodesic ball of radius `r` centered at `z ∈ Sⁿ`. -/
def sphereBallVolume (z : sphere (0 : E) 1) (r : ℝ) : Set (sphere (0 : E) 1) :=
    {x | sphereDist x z < r}

theorem sphereBall_def (z : sphere (0 : E) 1) (r : ℝ) :
    sphereBallVolume z r = {x : sphere (0 : E) 1 | sphereDist x z < r} := (rfl)

@[simp, grind =] theorem mem_sphereBall {z x : sphere (0 : E) 1} {r : ℝ} :
    x ∈ sphereBallVolume z r ↔ sphereDist x z < r := Iff.rfl

theorem isOpen_sphereBall (z : sphere (0 : E) 1) (r : ℝ) : IsOpen (sphereBallVolume z r) :=
  isOpen_lt (Real.continuous_arccos.comp (continuous_subtypeVal.inner continuous_const))
    continuous_const

theorem measurableSet_sphereBall [MeasurableSpace E] [BorelSpace E]
    (z : sphere (0 : E) 1) (r : ℝ) : MeasurableSet (sphereBallVolume z r) :=
  (isOpen_sphereBall z r).measurableSet

/-- For `0 ≤ r ≤ π`, `sphereBallVolume z r` equals `Metric.openSphericalCap (z : E) (cos r)`. -/
theorem sphereBall_eq_openSphericalCap (z : sphere (0 : E) 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hrpi : r ≤ Real.pi) : sphereBallVolume z r = Metric.openSphericalCap (z : E) (Real.cos r) := by
  ext x; simp only [mem_sphereBall, Metric.mem_openSphericalCap, ← cos_sphereDist x z]
  exact (Real.strictAntiOn_cos.lt_iff_gt ⟨hr0, hrpi⟩
    ⟨sphereDist_nonneg x z, sphereDist_le_pi x z⟩).symm

/-- For `0 ≤ r ≤ π`, `sphereBallVolume z r` coincides with `Metric.ball z (2 * sin (r / 2))`. -/
theorem sphereBall_eq_ball (z : sphere (0 : E) 1) {r : ℝ} (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    sphereBallVolume z r = Metric.ball z (2 * Real.sin (r / 2)) := by
  ext x
  simp only [mem_sphereBall, Metric.mem_ball, Subtype.dist_eq, dist_eq_norm,
    norm_sub_eq_two_mul_sin]
  have hlt := Real.strictMonoOn_sin.lt_iff_lt (a := sphereDist x z / 2) (b := r / 2)
    ⟨by linarith [sphereDist_nonneg x z, Real.pi_pos], by linarith [sphereDist_le_pi x z]⟩
    ⟨by linarith [Real.pi_pos], by linarith⟩
  exact ⟨fun h ↦ by linarith [hlt.mpr (by linarith)], fun h ↦ by linarith [hlt.mp (by linarith)]⟩

/-- Non-vacuity witness on `S¹ ⊆ ℝ²`: `sphereBallVolume z (π / 2)` contains `z` and omits `-z`. -/
theorem exists_mem_and_notMem_sphereBall_euclideanFinTwo :
    ∃ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      z ∈ sphereBallVolume z (Real.pi / 2) ∧ -z ∉ sphereBallVolume z (Real.pi / 2) := by
  let z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  refine ⟨z, by simp [Real.pi_pos], ?_⟩
  simp only [mem_sphereBall, sphereDist_neg_left, sphereDist_self, sub_zero, not_lt]
  linarith [Real.pi_pos]

/-- In equatorial stereographic coordinates centered at `-z`, `sphereDist` to `z` is
`2 * arctan ‖y‖`. -/
theorem sphereDist_equatorialStereoInv_neg (n : ℕ) [Fact (finrank ℝ E = n + 1)]
    (z : sphere (0 : E) 1) (y : EuclideanSpace ℝ (Fin n)) :
    sphereDist (equatorialStereoInv n (-z) y) z = 2 * Real.arctan ‖y‖ := by
  have h0 : 0 ≤ 2 * Real.arctan ‖y‖ :=
    mul_nonneg zero_le_two (Real.arctan_nonneg.mpr (norm_nonneg y))
  have hpi : 2 * Real.arctan ‖y‖ ≤ Real.pi := by linarith [Real.arctan_lt_pi_div_two ‖y‖]
  rw [sphereDist_def]
  have hinner : ⟪(equatorialStereoInv n (-z) y : E), (z : E)⟫ =
      Real.cos (2 * Real.arctan ‖y‖) := by
    have hneg := inner_equatorialStereoInv_pole n (-z) y
    simp only [coe_neg_sphere, inner_neg_right] at hneg
    have hpos : 0 < 1 + ‖y‖ ^ 2 := by positivity
    rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt hpos.le,
      show ⟪(equatorialStereoInv n (-z) y : E), (z : E)⟫ = -((‖y‖ ^ 2 - 1) / (1 + ‖y‖ ^ 2)) by
        linarith]
    field_simp; ring
  rw [hinner, Real.arccos_cos h0 hpi]

/-- In equatorial stereographic coordinates centered at `z`, `sphereDist` to `z` is
`π - 2 * arctan ‖y‖`. -/
theorem sphereDist_equatorialStereoInv (n : ℕ) [Fact (finrank ℝ E = n + 1)]
    (z : sphere (0 : E) 1) (y : EuclideanSpace ℝ (Fin n)) :
    sphereDist (equatorialStereoInv n z y) z = Real.pi - 2 * Real.arctan ‖y‖ := by
  have h := sphereDist_equatorialStereoInv_neg n (-z) y
  simp only [neg_neg, sphereDist_neg_right] at h; linarith

end SphereDist

section GeodesicPolar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ} [Fact (finrank ℝ E = n + 1)]

private theorem toSphere_volume_euclideanSpace_univ {n : ℕ} (hn : 1 ≤ n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ =
      ENNReal.ofReal (roundSphereVolume (n - 1)) := by
  rw [toSphere_volume_apply_univ, roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
    finrank_euclideanSpace_fin,
    show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by exact_mod_cast Nat.sub_add_cancel hn]

private theorem tan_half_image_Ioo :
    (fun r : ℝ ↦ Real.tan (r / 2)) '' Ioo 0 Real.pi = Ioi 0 := by
  ext ρ; simp only [mem_image, mem_Ioo, mem_Ioi]
  refine ⟨fun ⟨r, ⟨h0, hpi⟩, hr⟩ ↦ hr ▸ Real.tan_pos_of_pos_of_lt_pi_div_two
    (by linarith) (by linarith), fun hρ ↦ ⟨2 * Real.arctan ρ,
      ⟨by linarith [Real.arctan_pos.mpr hρ], by linarith [Real.arctan_lt_pi_div_two ρ]⟩,
      by rw [mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan]⟩⟩

private theorem tan_half_injOn_Ioo :
    InjOn (fun r : ℝ ↦ Real.tan (r / 2)) (Ioo 0 Real.pi) := by
  intro r₁ hr₁ r₂ hr₂ h; dsimp only at h
  have h1 := Real.arctan_tan (x := r₁ / 2) (by linarith [hr₁.1, Real.pi_pos]) (by linarith [hr₁.2])
  have h2 := Real.arctan_tan (x := r₂ / 2) (by linarith [hr₂.1, Real.pi_pos]) (by linarith [hr₂.2])
  linarith [show r₁ / 2 = r₂ / 2 by rw [← h1, ← h2, h]]

private theorem hasDerivWithinAt_tan_half {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) :
    HasDerivWithinAt (fun t : ℝ ↦ Real.tan (t / 2))
      (2 * Real.cos (r / 2) ^ 2)⁻¹ (Ioo 0 Real.pi) r := by
  have hcos : Real.cos (r / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hr.1, Real.pi_pos], by linarith [hr.2]⟩).ne'
  have hcomp : HasDerivAt (fun t : ℝ ↦ Real.tan (t / 2))
      ((1 / Real.cos (r / 2) ^ 2) * (1 / 2)) r := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_tan hcos).comp r ((hasDerivAt_id r).div_const 2)
  convert hcomp.hasDerivWithinAt using 1
  field_simp

private theorem tan_half_jacobian_eq {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) :
    |(2 * Real.cos (r / 2) ^ 2)⁻¹| *
        (Real.tan (r / 2) ^ (n - 1) * (2 / (1 + Real.tan (r / 2) ^ 2)) ^ n) =
      Real.sin r ^ (n - 1) := by
  have hc : 0 < Real.cos (r / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hr.1, Real.pi_pos], by linarith [hr.2]⟩
  have h1 : 1 + Real.tan (r / 2) ^ 2 = (Real.cos (r / 2) ^ 2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, div_pow]
    have : Real.cos (r / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    field_simp; linarith [Real.sin_sq_add_cos_sq (r / 2)]
  have h2 : 2 / (1 + Real.tan (r / 2) ^ 2) = 2 * Real.cos (r / 2) ^ 2 := by
    rw [h1, div_inv_eq_mul]
  have hpow : (2 * Real.cos (r / 2) ^ 2) ^ n =
      (2 * Real.cos (r / 2) ^ 2) ^ (n - 1) * (2 * Real.cos (r / 2) ^ 2) := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have hne : 2 * Real.cos (r / 2) ^ 2 ≠ 0 := by positivity
  rw [abs_of_pos (by positivity : 0 < (2 * Real.cos (r / 2) ^ 2)⁻¹), h2, hpow]
  have hcancel : (2 * Real.cos (r / 2) ^ 2)⁻¹ *
      (Real.tan (r / 2) ^ (n - 1) *
        ((2 * Real.cos (r / 2) ^ 2) ^ (n - 1) * (2 * Real.cos (r / 2) ^ 2))) =
      (Real.tan (r / 2) * (2 * Real.cos (r / 2) ^ 2)) ^ (n - 1) := by
    rw [mul_pow, mul_pow]; field_simp; ring
  rw [hcancel, Real.tan_eq_sin_div_cos]
  congr 1
  have htwo : Real.sin r = 2 * Real.sin (r / 2) * Real.cos (r / 2) := by
    conv_lhs => rw [show r = 2 * (r / 2) by ring, Real.sin_two_mul]
  rw [htwo]; have : Real.cos (r / 2) ≠ 0 := hc.ne'; field_simp

/-- **Geodesic polar integration on `Sⁿ` (Lebesgue integral).** For `1 ≤ n`, `z ∈ Sⁿ`, and
measurable `g : ℝ → ℝ≥0∞`,
`∫⁻ x, g (sphereDist x z) dV = |Sⁿ⁻¹| * ∫⁻ r in (0, π), g r * (sin r)ⁿ⁻¹ dr`. -/
theorem lintegral_comp_sphereDist_riemannianVolume (hn : 1 ≤ n) (z : sphere (0 : E) 1)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : sphere (0 : E) 1, g (sphereDist x z) ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
      ENNReal.ofReal (roundSphereVolume (n - 1)) *
        ∫⁻ r in Ioo 0 Real.pi, g r * ENNReal.ofReal (Real.sin r ^ (n - 1)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  rw [lintegral_riemannianVolume_sphere_eq_equatorialStereo n hn (-z)]
  let F : ℝ → ℝ≥0∞ := fun ρ ↦ ENNReal.ofReal ((2 / (1 + ρ ^ 2)) ^ n) * g (2 * Real.arctan ρ)
  have hF : Measurable F :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
      (hg.comp (measurable_const.mul Real.continuous_arctan.measurable))
  have hrew : (fun y : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal ((2 / (1 + ‖y‖ ^ 2)) ^ n) *
        g (sphereDist (equatorialStereoInv n (-z) y) z)) = fun y ↦ F ‖y‖ :=
    funext fun y ↦ by simp only [F, sphereDist_equatorialStereoInv_neg]
  rw [hrew]
  have hrad : ∫⁻ y : EuclideanSpace ℝ (Fin n), F ‖y‖ ∂volume =
      ENNReal.ofReal (roundSphereVolume (n - 1)) *
        ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (n - 1)) * F ρ := by
    have h0 : ∫⁻ y : EuclideanSpace ℝ (Fin n), F ‖y‖ ∂volume =
        ∫⁻ y : ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _),
          F ‖y.val‖ ∂(volume.comap Subtype.val) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl fun y ↦ F ‖y‖,
        restrict_compl_singleton]
    have hmp :=
      (volume : Measure (EuclideanSpace ℝ (Fin n))).measurePreserving_homeomorphUnitSphereProd
    have h1 := hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Ioi (0 : ℝ) ↦ F p.2.val)
    simp only [homeomorphUnitSphereProd_apply_snd_coe] at h1
    have hmeas_prod :
        AEMeasurable (fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Ioi (0 : ℝ) ↦ F p.2.val)
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.prod
            (Measure.volumeIoiPow (finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1))) :=
      (hF.comp (measurable_subtypeVal.comp measurable_snd)).aemeasurable
    rw [h0, h1, lintegral_prod _ hmeas_prod, finrank_euclideanSpace_fin]
    simp only [lintegral_const, Measure.volumeIoiPow]
    have hdens : ∫⁻ (y : ↑(Ioi (0 : ℝ))), F y.val
        ∂((Measure.comap Subtype.val volume).withDensity
          fun r : ↑(Ioi (0 : ℝ)) ↦ ENNReal.ofReal (r.val ^ (n - 1))) =
        ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (n - 1)) * F ρ := by
      rw [show (fun y : ↑(Ioi (0 : ℝ)) ↦ F y.val) = F ∘ Subtype.val from rfl,
        lintegral_withDensity_eq_lintegral_mul₀
          ((measurable_subtypeVal.pow_const _).ennreal_ofReal.aemeasurable)
          (hF.comp measurable_subtypeVal).aemeasurable]
      exact lintegral_subtype_comap measurableSet_Ioi
        (fun ρ : ℝ ↦ ENNReal.ofReal (ρ ^ (n - 1)) * F ρ)
    rw [toSphere_volume_euclideanSpace_univ hn, hdens, mul_comm]
  rw [hrad]; congr 1
  rw [← tan_half_image_Ioo, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun r hr ↦ hasDerivWithinAt_tan_half hr) tan_half_injOn_Ioo]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have htan_nn : 0 ≤ Real.tan (r / 2) :=
    (Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hr.1]) (by linarith [hr.2])).le
  have harc : 2 * Real.arctan (Real.tan (r / 2)) = r := by
    rw [Real.arctan_tan (by linarith [hr.1, Real.pi_pos]) (by linarith [hr.2])]; ring
  simp only [F, harc]
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (pow_nonneg htan_nn _)), mul_assoc,
    tan_half_jacobian_eq hn hr, mul_comm]

/-- Pushforward of Riemannian volume on `Sⁿ` (`1 ≤ n`) under `x ↦ sphereDist x z`. -/
theorem map_sphereDist_riemannianVolume (hn : 1 ≤ n) (z : sphere (0 : E) 1) :
    (riemannianVolume (𝓡 n) (sphere (0 : E) 1)).map (fun x ↦ sphereDist x z) =
      ENNReal.ofReal (roundSphereVolume (n - 1)) •
        (volume.restrict (Ioo 0 Real.pi)).withDensity
          (fun r ↦ ENNReal.ofReal (Real.sin r ^ (n - 1))) := by
  ext s hs
  have hmeas : Measurable (fun x : sphere (0 : E) 1 ↦ sphereDist x z) :=
    (Real.continuous_arccos.comp (continuous_subtypeVal.inner continuous_const)).measurable
  rw [Measure.map_apply hmeas hs, smul_apply, smul_eq_mul, withDensity_apply _ hs,
    ← lintegral_indicator_one (hs.preimage hmeas),
    show ∫⁻ x, ((fun x ↦ sphereDist x z) ⁻¹' s).indicator 1 x
        ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
      ∫⁻ x, s.indicator 1 (sphereDist x z) ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) from
      lintegral_congr fun x ↦ by by_cases hx : sphereDist x z ∈ s <;> simp [hx],
    lintegral_comp_sphereDist_riemannianVolume (g := s.indicator 1) hn z
      (measurable_const.indicator hs)]
  congr 1; rw [← lintegral_indicator hs]
  exact setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by by_cases hr : r ∈ s <;> simp [hr]

/-- **Geodesic polar integrability criterion on `Sⁿ`.** -/
theorem integrable_comp_sphereDist_riemannianVolume_iff {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hn : 1 ≤ n) (z : sphere (0 : E) 1) {g : ℝ → F} :
    Integrable (fun x : sphere (0 : E) 1 ↦ g (sphereDist x z))
        (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ↔
      IntegrableOn (fun r : ℝ ↦ (Real.sin r ^ (n - 1)) • g r) (Ioo 0 Real.pi) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  rw [integrable_riemannianVolume_sphere_iff_equatorialStereo n hn (-z)]
  let h : ℝ → F := fun ρ ↦ ((2 / (1 + ρ ^ 2)) ^ n) • g (2 * Real.arctan ρ)
  rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦
      ((2 / (1 + ‖y‖ ^ 2)) ^ n) • g (sphereDist (equatorialStereoInv n (-z) y) z)) =
      fun y ↦ h ‖y‖ from funext fun y ↦ by simp only [h, sphereDist_equatorialStereoInv_neg],
    integrable_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))),
    finrank_euclideanSpace_fin, ← tan_half_image_Ioo,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun r hr ↦ hasDerivWithinAt_tan_half hr) tan_half_injOn_Ioo]
  refine integrableOn_congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
  have harc : 2 * Real.arctan (Real.tan (r / 2)) = r := by
    rw [Real.arctan_tan (by linarith [hr.1, Real.pi_pos]) (by linarith [hr.2])]; ring
  simp only [h, harc, smul_smul, ← mul_assoc]
  rw [mul_assoc |(2 * Real.cos (r / 2) ^ 2)⁻¹|, tan_half_jacobian_eq hn hr]

/-- **Geodesic polar integration on `Sⁿ` (Bochner integral).** -/
theorem integral_comp_sphereDist_riemannianVolume {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hn : 1 ≤ n) (z : sphere (0 : E) 1) (g : ℝ → F) :
    ∫ x : sphere (0 : E) 1, g (sphereDist x z) ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
      roundSphereVolume (n - 1) •
        ∫ r in Ioo 0 Real.pi, (Real.sin r ^ (n - 1)) • g r := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  rw [integral_riemannianVolume_sphere_eq_equatorialStereo n hn (-z)]
  let h : ℝ → F := fun ρ ↦ ((2 / (1 + ρ ^ 2)) ^ n) • g (2 * Real.arctan ρ)
  rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦
      ((2 / (1 + ‖y‖ ^ 2)) ^ n) • g (sphereDist (equatorialStereoInv n (-z) y) z)) =
      fun y ↦ h ‖y‖ from funext fun y ↦ by simp only [h, sphereDist_equatorialStereoInv_neg],
    integral_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))),
    finrank_euclideanSpace_fin]
  have hvol : (n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (ball 0 1) =
      roundSphereVolume (n - 1) := by
    have h1 := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere_real_apply_univ
    rw [finrank_euclideanSpace_fin, Measure.real, toSphere_volume_euclideanSpace_univ hn,
      ENNReal.toReal_ofReal (roundSphereVolume_pos (n - 1)).le] at h1
    exact h1.symm
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hvol, ← tan_half_image_Ioo,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun r hr ↦ hasDerivWithinAt_tan_half hr) tan_half_injOn_Ioo]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have harc : 2 * Real.arctan (Real.tan (r / 2)) = r := by
    rw [Real.arctan_tan (by linarith [hr.1, Real.pi_pos]) (by linarith [hr.2])]; ring
  simp only [h, harc, smul_smul, ← mul_assoc]
  rw [mul_assoc |(2 * Real.cos (r / 2) ^ 2)⁻¹|, tan_half_jacobian_eq hn hr]

/-- Height-function geodesic polar integration (Lebesgue integral) on `Sⁿ` (`1 ≤ n`). -/
theorem lintegral_comp_inner_riemannianVolume (hn : 1 ≤ n) (z : sphere (0 : E) 1)
    {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x : sphere (0 : E) 1, h ⟪(x : E), (z : E)⟫ ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
      ENNReal.ofReal (roundSphereVolume (n - 1)) *
        ∫⁻ r in Ioo 0 Real.pi, h (Real.cos r) * ENNReal.ofReal (Real.sin r ^ (n - 1)) := by
  simpa only [Function.comp_apply, cos_sphereDist] using
    lintegral_comp_sphereDist_riemannianVolume hn z (hh.comp Real.continuous_cos.measurable)

/-- Height-function geodesic polar integrability criterion on `Sⁿ` (`1 ≤ n`). -/
theorem integrable_comp_inner_riemannianVolume_iff {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hn : 1 ≤ n) (z : sphere (0 : E) 1) {h : ℝ → F} :
    Integrable (fun x : sphere (0 : E) 1 ↦ h ⟪(x : E), (z : E)⟫)
        (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ↔
      IntegrableOn (fun r : ℝ ↦ (Real.sin r ^ (n - 1)) • h (Real.cos r)) (Ioo 0 Real.pi) := by
  simpa only [Function.comp_apply, cos_sphereDist] using
    integrable_comp_sphereDist_riemannianVolume_iff (E := E) (n := n) (g := h ∘ Real.cos) hn z

/-- Height-function geodesic polar integration (Bochner integral) on `Sⁿ` (`1 ≤ n`). -/
theorem integral_comp_inner_riemannianVolume {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hn : 1 ≤ n) (z : sphere (0 : E) 1) (h : ℝ → F) :
    ∫ x : sphere (0 : E) 1, h ⟪(x : E), (z : E)⟫ ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
      roundSphereVolume (n - 1) •
        ∫ r in Ioo 0 Real.pi, (Real.sin r ^ (n - 1)) • h (Real.cos r) := by
  simpa only [Function.comp_apply, cos_sphereDist] using
    integral_comp_sphereDist_riemannianVolume hn z (h ∘ Real.cos)

/-- **Volume of a closed hemisphere.** For `1 ≤ n` and `ξ ∈ Sⁿ`, the closed hemisphere
`{z | π / 2 ≤ sphereDist z ξ}` has Riemannian volume `|Sⁿ| / 2`. -/
theorem riemannianVolume_sphere_hemisphere (hn : 1 ≤ n) (ξ : sphere (0 : E) 1) :
    riemannianVolume (𝓡 n) (sphere (0 : E) 1) {z | Real.pi / 2 ≤ sphereDist z ξ} =
      ENNReal.ofReal (roundSphereVolume n / 2) := by
  let μ := riemannianVolume (𝓡 n) (sphere (0 : E) 1)
  let A : Set (sphere (0 : E) 1) := {z | Real.pi / 2 ≤ sphereDist z ξ}
  let B : Set (sphere (0 : E) 1) := {z | sphereDist z ξ ≤ Real.pi / 2}
  have hcont : Continuous (fun z : sphere (0 : E) 1 ↦ sphereDist z ξ) :=
    Real.continuous_arccos.comp (continuous_subtypeVal.inner continuous_const)
  have hA : MeasurableSet A := (isClosed_le continuous_const hcont).measurableSet
  have hunion : A ∪ B = univ := ext fun z ↦ by
    simp only [A, B, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
  have hAB : μ A = μ B := by
    have hmp := measurePreserving_unitSphereEquiv_riemannianVolume (n := n)
      (LinearIsometryEquiv.neg ℝ (E := E))
    have hpre :
        (LinearIsometryEquiv.unitSphereEquiv (LinearIsometryEquiv.neg ℝ (E := E))) ⁻¹' A = B := by
      ext z
      have hneg :
          LinearIsometryEquiv.unitSphereEquiv (LinearIsometryEquiv.neg ℝ (E := E)) z = -z := by
        ext; simp
      simp only [A, B, mem_preimage, mem_ofPred_eq, hneg, sphereDist_neg_left]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [← hpre, hmp.measure_preimage hA.nullMeasurableSet]
  have heq_zero : μ (A ∩ B) = 0 := by
    have hinter : A ∩ B = (fun z : sphere (0 : E) 1 ↦ sphereDist z ξ) ⁻¹' {Real.pi / 2} :=
      ext fun z ↦ by
        simp only [A, B, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq,
          le_antisymm_iff, and_comm]
    have hnull : (volume.restrict (Ioo 0 Real.pi)) {Real.pi / 2} = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton _)]
      exact measure_mono_null inter_subset_left (measure_singleton _)
    rw [hinter, ← Measure.map_apply hcont.measurable (measurableSet_singleton _),
      map_sphereDist_riemannianVolume hn ξ, smul_apply, smul_eq_mul,
      withDensity_apply _ (measurableSet_singleton _),
      setLIntegral_measure_zero _ _ hnull, mul_zero]
  have hsum : μ A + μ B = ENNReal.ofReal (roundSphereVolume n) := by
    rw [← measure_union_add_inter' hA, hunion, heq_zero, add_zero]
    exact riemannianVolume_sphere_univ
  have h2 : (2 : ℝ≥0∞) * μ A = ENNReal.ofReal (roundSphereVolume n) := by
    rwa [← hAB, ← two_mul] at hsum
  rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat, ← h2,
    ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

end GeodesicPolar

/-! ### Section 4: Rotation-Invariant Pole Averages and Stereographic Drift -/

section PoleAverages

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Spherical stereographic weight `ω_z(x) = 1 - ⟪x, z⟫`, equal to `2 / (1 + ‖y‖²)` in equatorial
stereographic coordinates from `z`. -/
def stereoOmega (z x : sphere (0 : E) 1) : ℝ := 1 - ⟪(x : E), (z : E)⟫

theorem stereoOmega_def (z x : sphere (0 : E) 1) :
    stereoOmega z x = 1 - ⟪(x : E), (z : E)⟫ := (rfl)

theorem stereoOmega_symm (z x : sphere (0 : E) 1) : stereoOmega z x = stereoOmega x z := by
  rw [stereoOmega_def, stereoOmega_def, real_inner_comm]

theorem stereoOmega_nonneg (z x : sphere (0 : E) 1) : 0 ≤ stereoOmega z x := by
  rw [stereoOmega_def]; linarith [(abs_le.mp (abs_inner_coe_sphere_le_one x z)).2]

theorem stereoOmega_eq_two_mul_sin_sq (z x : sphere (0 : E) 1) :
    stereoOmega z x = 2 * Real.sin (sphereDist x z / 2) ^ 2 :=
  one_sub_inner_eq_two_mul_sin_sq x z

theorem stereoOmega_pos_iff {z x : sphere (0 : E) 1} : 0 < stereoOmega z x ↔ x ≠ z := by
  rw [stereoOmega_eq_two_mul_sin_sq, ← sphereDist_pos_iff]
  refine ⟨fun h ↦ by
    by_contra h0
    have h0' : sphereDist x z = 0 := le_antisymm (not_lt.mp h0) (sphereDist_nonneg x z)
    simp [h0'] at h, fun h ↦ by
    have hs := Real.sin_pos_of_pos_of_lt_pi (x := sphereDist x z / 2)
      (by linarith) (by linarith [sphereDist_le_pi x z, Real.pi_pos])
    positivity⟩

theorem stereoOmega_equatorialStereoInv (n : ℕ) [Fact (finrank ℝ E = n + 1)]
    (z : sphere (0 : E) 1) (y : EuclideanSpace ℝ (Fin n)) :
    stereoOmega z (equatorialStereoInv n z y) = 2 / (1 + ‖y‖ ^ 2) :=
  one_sub_inner_equatorialStereoInv n z y

/-- The tangential component `z - ⟪x, z⟫ x` of `z` at `x` is orthogonal to `x`. -/
theorem sub_inner_smul_mem_orthogonal (z x : sphere (0 : E) 1) :
    (z : E) - ⟪(x : E), (z : E)⟫ • (x : E) ∈ (ℝ ∙ (x : E))ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow, mul_one, sub_self]

/-- Conformal stereographic drift `-((n - p) / p) (1 - ⟪x, z⟫)⁻¹ (z - ⟪x, z⟫ x) ∈ T_x Sⁿ`. -/
def stereoDrift (n : ℕ) [Fact (finrank ℝ E = n + 1)] (p : ℝ) (z x : sphere (0 : E) 1) :
    TangentSpace (𝓡 n) x :=
  (sphereTangentEquiv x).symm
    ⟨(-(((n : ℝ) - p) / p) * (1 - ⟪(x : E), (z : E)⟫)⁻¹) •
        ((z : E) - ⟪(x : E), (z : E)⟫ • (x : E)),
      Submodule.smul_mem _ _ (sub_inner_smul_mem_orthogonal z x)⟩

theorem stereoDrift_def (n : ℕ) [Fact (finrank ℝ E = n + 1)] (p : ℝ) (z x : sphere (0 : E) 1) :
    stereoDrift n p z x =
      (sphereTangentEquiv x).symm
        ⟨(-(((n : ℝ) - p) / p) * (1 - ⟪(x : E), (z : E)⟫)⁻¹) •
            ((z : E) - ⟪(x : E), (z : E)⟫ • (x : E)),
          Submodule.smul_mem _ _ (sub_inner_smul_mem_orthogonal z x)⟩ := (rfl)

theorem coe_sphereTangentEquiv_stereoDrift (n : ℕ) [Fact (finrank ℝ E = n + 1)] (p : ℝ)
    (z x : sphere (0 : E) 1) :
    (sphereTangentEquiv x (stereoDrift n p z x) : E) =
      (-(((n : ℝ) - p) / p) * (1 - ⟪(x : E), (z : E)⟫)⁻¹) •
        ((z : E) - ⟪(x : E), (z : E)⟫ • (x : E)) := by
  rw [stereoDrift_def, LinearIsometryEquiv.apply_symm_apply]

/-- Norm of `stereoDrift n p z x` away from the pole `z`, for arbitrary `p : ℝ`. -/
theorem norm_stereoDrift_eq_abs (n : ℕ) [Fact (finrank ℝ E = n + 1)] (p : ℝ)
    {z x : sphere (0 : E) 1} (hxz : x ≠ z) :
    ‖stereoDrift n p z x‖ =
      |((n : ℝ) - p) / p| * (Real.cos (sphereDist x z / 2) / Real.sin (sphereDist x z / 2)) := by
  have hnorm : ‖stereoDrift n p z x‖ =
      ‖(-(((n : ℝ) - p) / p) * (1 - ⟪(x : E), (z : E)⟫)⁻¹) •
        ((z : E) - ⟪(x : E), (z : E)⟫ • (x : E))‖ := by
    rw [← (sphereTangentEquiv x).norm_map, ← Submodule.norm_coe, coe_sphereTangentEquiv_stereoDrift]
  have htan_norm : ‖(z : E) - ⟪(x : E), (z : E)⟫ • (x : E)‖ =
      2 * Real.sin (sphereDist x z / 2) * Real.cos (sphereDist x z / 2) := by
    have hsq : ‖(z : E) - ⟪(x : E), (z : E)⟫ • (x : E)‖ ^ 2 =
        (2 * Real.sin (sphereDist x z / 2) * Real.cos (sphereDist x z / 2)) ^ 2 := by
      have hcomm : ⟪(z : E), (x : E)⟫ = ⟪(x : E), (z : E)⟫ := real_inner_comm _ _
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere z,
        norm_eq_of_mem_sphere x, mul_one, real_inner_smul_right, hcomm, sq_abs]
      nlinarith [one_sub_inner_eq_two_mul_sin_sq x z, one_add_inner_eq_two_mul_cos_sq x z]
    exact (sq_eq_sq₀ (norm_nonneg _)
      (mul_nonneg (mul_nonneg zero_le_two (sin_sphereDist_half_nonneg x z))
        (cos_sphereDist_half_nonneg x z))).mp hsq
  have hsin_pos : 0 < Real.sin (sphereDist x z / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (x := sphereDist x z / 2)
      (by linarith [sphereDist_pos_iff.mpr hxz]) (by linarith [sphereDist_le_pi x z, Real.pi_pos])
  rw [hnorm, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, htan_norm,
    one_sub_inner_eq_two_mul_sin_sq x z, abs_inv,
    abs_of_pos (mul_pos zero_lt_two (pow_pos hsin_pos 2))]
  field_simp

/-- Norm of `stereoDrift n p z x` for `x ≠ z` and `0 < p ≤ n` (in particular `1 < p < n`). -/
theorem norm_stereoDrift_eq (n : ℕ) [Fact (finrank ℝ E = n + 1)] {p : ℝ} (hp0 : 0 < p)
    (hpn : p ≤ (n : ℝ)) {z x : sphere (0 : E) 1} (hxz : x ≠ z) :
    ‖stereoDrift n p z x‖ =
      (((n : ℝ) - p) / p) * (Real.cos (sphereDist x z / 2) / Real.sin (sphereDist x z / 2)) := by
  rw [norm_stereoDrift_eq_abs n p hxz, abs_of_nonneg (div_nonneg (by linarith) hp0.le)]

/-- Linear isometries preserve the norm of `stereoDrift`. -/
theorem norm_stereoDrift_map_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (n : ℕ) [Fact (finrank ℝ E = n + 1)] [Fact (finrank ℝ F = n + 1)]
    (p : ℝ) (e : E ≃ₗᵢ[ℝ] F) (z x : sphere (0 : E) 1) :
    ‖stereoDrift n p (e.unitSphereEquiv z) (e.unitSphereEquiv x)‖ = ‖stereoDrift n p z x‖ := by
  rw [← (sphereTangentEquiv _).norm_map, ← (sphereTangentEquiv _).norm_map,
    ← Submodule.norm_coe, ← Submodule.norm_coe, coe_sphereTangentEquiv_stereoDrift,
    coe_sphereTangentEquiv_stereoDrift]
  simp only [LinearIsometryEquiv.coe_unitSphereEquiv_apply, LinearIsometryEquiv.inner_map_map,
    ← map_smul, ← map_sub, LinearIsometryEquiv.norm_map]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem integrableOn_rpow_Ioo {b q : ℝ} (hb : 0 ≤ b) (hq : -1 < q) :
    IntegrableOn (fun r : ℝ ↦ r ^ q) (Ioo 0 b) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hb).mp
    (intervalIntegral.intervalIntegrable_rpow' hq)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem abs_inner_eq_one_of_finrank_one [Fact (finrank ℝ E = 0 + 1)]
    (x z : sphere (0 : E) 1) : |⟪(x : E), (z : E)⟫| = 1 := by
  have hspan : Submodule.span ℝ {(x : E)} = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_singleton (ne_zero_of_mem_unit_sphere x), Fact.out (p := finrank ℝ E = 0 + 1)])
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (hspan.symm ▸ Submodule.mem_top (x := (z : E)))
  have hc1 : |c| = 1 := by
    have h := congrArg norm hc
    simpa [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere z] using h
  rw [← hc, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x,
    one_pow, mul_one, hc1]

/-- For `0 < a < n`, `z ↦ ‖stereoDrift n p z x‖ ^ a` is integrable against Riemannian volume on
`Sⁿ`. -/
theorem integrable_norm_stereoDrift_rpow {n : ℕ} [Fact (finrank ℝ E = n + 1)] (p : ℝ) {a : ℝ}
    (ha0 : 0 < a) (han : a < (n : ℝ)) (x : sphere (0 : E) 1) :
    Integrable (fun z : sphere (0 : E) 1 ↦ ‖stereoDrift n p z x‖ ^ a)
      (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
  have hn : 1 ≤ n := by
    by_contra h; push Not at h; have h0 : n = 0 := by omega
    subst h0; simp at han; linarith
  let c : ℝ := |((n : ℝ) - p) / p|
  let g : ℝ → ℝ := fun r ↦ (c * (Real.cos (r / 2) / Real.sin (r / 2))) ^ a
  have hae : (fun z : sphere (0 : E) 1 ↦ ‖stereoDrift n p z x‖ ^ a) =ᵐ[
      riemannianVolume (𝓡 n) (sphere (0 : E) 1)] fun z ↦ g (sphereDist z x) := by
    filter_upwards [ae_iff.mpr (by simpa [Set.ofPred_eq_eq_singleton] using
      riemannianVolume_sphere_singleton hn x :
      riemannianVolume (𝓡 n) (sphere (0 : E) 1) {z | ¬ z ≠ x} = 0)] with z hzx
    simp only [g, c, norm_stereoDrift_eq_abs n p (Ne.symm hzx), sphereDist_symm x z]
  rw [integrable_congr hae, integrable_comp_sphereDist_riemannianVolume_iff hn x]
  have hmeas : AEStronglyMeasurable
      (fun r : ℝ ↦ (Real.sin r ^ (n - 1)) • g r) (volume.restrict (Ioo 0 Real.pi)) :=
    ((Real.continuous_sin.pow _).continuousOn.mul
      ((continuousOn_const.mul ((Real.continuous_cos.continuousOn.comp
        (continuousOn_id.div_const 2) (mapsTo_univ _ _)).div
        (Real.continuous_sin.continuousOn.comp (continuousOn_id.div_const 2) (mapsTo_univ _ _))
        fun r hr ↦ by
          dsimp only [id_eq]
          exact (Real.sin_pos_of_pos_of_lt_pi (x := r / 2) (by linarith [hr.1])
            (by linarith [hr.2, Real.pi_pos])).ne')).rpow_const fun _ _ ↦ Or.inr ha0.le)
    ).aestronglyMeasurable measurableSet_Ioo
  let q : ℝ := ((n - 1 : ℕ) : ℝ) - a
  have hq : -1 < q := by
    have hcast := Nat.cast_sub (R := ℝ) hn
    simp only [Nat.cast_one] at hcast; linarith
  refine ((integrableOn_rpow_Ioo Real.pi_pos.le hq).const_mul
    (2 ^ (n - 1) * c ^ a * max (Real.pi ^ (-q)) (Real.pi ^ q))).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hs_pos : 0 < Real.sin (r / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (x := r / 2) (by linarith [hr.1]) (by linarith [hr.2, Real.pi_pos])
  have hc_pos : 0 < Real.cos (r / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hr.1, Real.pi_pos], by linarith [hr.2]⟩
  have hsin_r : Real.sin r = 2 * Real.sin (r / 2) * Real.cos (r / 2) := by
    conv_lhs => rw [show r = 2 * (r / 2) by ring, Real.sin_two_mul]
  rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg
    (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hr.1.le hr.2.le) _)
    (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (div_nonneg hc_pos.le hs_pos.le)) a))]
  have hrewrite : Real.sin r ^ (n - 1) * g r =
      2 ^ (n - 1) * c ^ a * Real.sin (r / 2) ^ q * Real.cos (r / 2) ^ (((n - 1 : ℕ) : ℝ) + a) := by
    simp only [g, c, hsin_r, mul_pow, q]
    rw [Real.mul_rpow (abs_nonneg _) (div_nonneg hc_pos.le hs_pos.le),
      Real.div_rpow hc_pos.le hs_pos.le, Real.rpow_sub hs_pos, Real.rpow_add hc_pos,
      Real.rpow_natCast, Real.rpow_natCast]
    have : Real.sin (r / 2) ^ a ≠ 0 := (Real.rpow_pos_of_pos hs_pos a).ne'
    field_simp
  rw [hrewrite]
  have hcos_le : Real.cos (r / 2) ^ (((n - 1 : ℕ) : ℝ) + a) ≤ 1 :=
    Real.rpow_le_one hc_pos.le (Real.cos_le_one _) (by positivity)
  have hsin_lower : r / Real.pi ≤ Real.sin (r / 2) := by
    have h := Real.mul_le_sin (x := r / 2) (by linarith [hr.1]) (by linarith [hr.2])
    rwa [show 2 / Real.pi * (r / 2) = r / Real.pi by ring] at h
  have hsin_upper : Real.sin (r / 2) ≤ r := by
    have h := Real.sin_le (x := r / 2) (by linarith [hr.1]); linarith [hr.1]
  have hsin_pow : Real.sin (r / 2) ^ q ≤ max (Real.pi ^ (-q)) (Real.pi ^ q) * r ^ q := by
    by_cases hq0 : 0 ≤ q
    · exact (Real.rpow_le_rpow hs_pos.le hsin_upper hq0).trans
        ((le_mul_of_one_le_left (Real.rpow_nonneg hr.1.le q)
          (Real.one_le_rpow (by linarith [Real.two_le_pi]) hq0)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr.1.le q)))
    · have h1 :=
        Real.rpow_le_rpow_of_nonpos (div_pos hr.1 Real.pi_pos) hsin_lower (not_le.mp hq0).le
      have h2 : (r / Real.pi) ^ q = Real.pi ^ (-q) * r ^ q := by
        rw [Real.div_rpow hr.1.le Real.pi_pos.le, Real.rpow_neg Real.pi_pos.le, div_eq_inv_mul]
      exact (h2 ▸ h1).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.1.le q))
  have hconst_nn : 0 ≤ 2 ^ (n - 1) * c ^ a :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) a)
  have hmul1 : 2 ^ (n - 1) * c ^ a * Real.sin (r / 2) ^ q *
      Real.cos (r / 2) ^ (((n - 1 : ℕ) : ℝ) + a) ≤
      2 ^ (n - 1) * c ^ a * Real.sin (r / 2) ^ q :=
    mul_le_of_le_one_right (mul_nonneg hconst_nn (Real.rpow_nonneg hs_pos.le q)) hcos_le
  exact hmul1.trans (by
    rw [mul_assoc (2 ^ (n - 1) * c ^ a)]; exact mul_le_mul_of_nonneg_left hsin_pow hconst_nn)

/-- For `2 ≤ n`, the stereographic drift `z ↦ stereoDrift n p z x` is Bochner integrable on `Sⁿ`.
-/
theorem integrable_stereoDrift {n : ℕ} [Fact (finrank ℝ E = n + 1)] (hn : 2 ≤ n) (p : ℝ)
    (x : sphere (0 : E) 1) :
    Integrable (fun z : sphere (0 : E) 1 ↦ stereoDrift n p z x)
      (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
  have hnorm_int : Integrable (fun z : sphere (0 : E) 1 ↦ ‖stereoDrift n p z x‖)
      (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
    simpa only [Real.rpow_one] using integrable_norm_stereoDrift_rpow (E := E) (n := n) p
      zero_lt_one (by exact_mod_cast (by omega : 1 < n)) x
  refine (integrable_norm_iff ?_).mp hnorm_int
  have hcont : ContinuousOn (fun z : sphere (0 : E) 1 ↦ stereoDrift n p z x) {x}ᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hval :
        Continuous (fun z : ({x}ᶜ : Set (sphere (0 : E) 1)) ↦ ((z : sphere (0 : E) 1) : E)) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    have hinner : Continuous (fun z : ({x}ᶜ : Set (sphere (0 : E) 1)) ↦
        ⟪(x : E), ((z : sphere (0 : E) 1) : E)⟫) := continuous_const.inner hval
    have hsub_cont : Continuous (fun z : ({x}ᶜ : Set (sphere (0 : E) 1)) ↦
        (-(((n : ℝ) - p) / p) * (1 - ⟪(x : E), ((z : sphere (0 : E) 1) : E)⟫)⁻¹) •
          (((z : sphere (0 : E) 1) : E) - ⟪(x : E), ((z : sphere (0 : E) 1) : E)⟫ • (x : E))) :=
      (continuous_const.mul ((continuous_const.sub hinner).inv₀ fun z ↦
        (stereoOmega_pos_iff.mpr (Ne.symm (mem_compl_singleton_iff.mp z.property))).ne')).smul
        (hval.sub (hinner.smul continuous_const))
    exact (sphereTangentEquiv x).symm.continuous.comp (hsub_cont.subtype_mk _)
  have hae :
      ({x}ᶜ : Set (sphere (0 : E) 1)) =ᵐ[riemannianVolume (𝓡 n) (sphere (0 : E) 1)] univ := by
    rw [ae_eq_univ, compl_compl]; exact riemannianVolume_sphere_singleton (by omega) x
  have hmeas_c : AEStronglyMeasurable (fun z : sphere (0 : E) 1 ↦ stereoDrift n p z x)
      ((riemannianVolume (𝓡 n) (sphere (0 : E) 1)).restrict {x}ᶜ) :=
    hcont.aestronglyMeasurable (measurableSet_singleton x).compl
  rw [Measure.restrict_congr_set hae, Measure.restrict_univ] at hmeas_c
  exact hmeas_c

/-- **Rotation invariance of `∫ ‖stereoDrift n p z x‖ ^ a dV`.** -/
theorem integral_norm_stereoDrift_rpow_eq {n : ℕ} [Fact (finrank ℝ E = n + 1)] (p a : ℝ)
    (x x' : sphere (0 : E) 1) :
    ∫ z : sphere (0 : E) 1, ‖stereoDrift n p z x‖ ^ a
        ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
      ∫ z : sphere (0 : E) 1, ‖stereoDrift n p z x'‖ ^ a
        ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
  obtain ⟨e, he⟩ := MulAction.exists_smul_eq (E ≃ₗᵢ[ℝ] E) x x'
  have hex : e.unitSphereEquiv x = x' := he
  rw [← (measurePreserving_unitSphereEquiv_riemannianVolume (n := n) e).integral_comp
    (measurableEmbedding_unitSphereEquiv e) (fun z ↦ ‖stereoDrift n p z x'‖ ^ a)]
  exact integral_congr_ae (.of_forall fun z ↦ by
    dsimp only; rw [← hex, norm_stereoDrift_map_linearIsometryEquiv])

/-- **Mean-zero stereographic drift.** For every `x ∈ Sⁿ`, `∫ z, stereoDrift n p z x dV = 0` by
reflection symmetry across `ℝ ∙ x`. -/
theorem integral_stereoDrift_eq_zero {n : ℕ} [Fact (finrank ℝ E = n + 1)] (p : ℝ)
    (x : sphere (0 : E) 1) :
    ∫ z : sphere (0 : E) 1, stereoDrift n p z x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) = 0 := by
  let K : Submodule ℝ E := ℝ ∙ (x : E)
  let R : E ≃ₗᵢ[ℝ] E := K.reflection
  have hRx : R (x : E) = (x : E) :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self (x : E))
  have hodd (z : sphere (0 : E) 1) :
      stereoDrift n p (R.unitSphereEquiv z) x = -stereoDrift n p z x := by
    apply (sphereTangentEquiv x).injective; apply Subtype.ext
    rw [map_neg, Submodule.coe_neg, coe_sphereTangentEquiv_stereoDrift,
      coe_sphereTangentEquiv_stereoDrift, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
    have hinner : ⟪(x : E), R (z : E)⟫ = ⟪(x : E), (z : E)⟫ := by
      conv_lhs => rw [← hRx]; exact R.inner_map_map (x : E) (z : E)
    have hvec : R (z : E) - ⟪(x : E), (z : E)⟫ • (x : E) =
        -((z : E) - ⟪(x : E), (z : E)⟫ • (x : E)) := by
      have hrefl : R ((z : E) - ⟪(x : E), (z : E)⟫ • (x : E)) =
          -((z : E) - ⟪(x : E), (z : E)⟫ • (x : E)) :=
        Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
          (sub_inner_smul_mem_orthogonal z x)
      rwa [map_sub, map_smul, hRx] at hrefl
    rw [hinner, hvec, smul_neg]
  set I : TangentSpace (𝓡 n) x :=
    ∫ z : sphere (0 : E) 1, stereoDrift n p z x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)
  have hI : I = -I := calc
    I = ∫ z, stereoDrift n p (R.unitSphereEquiv z) x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) :=
      ((measurePreserving_unitSphereEquiv_riemannianVolume (n := n) R).integral_comp
        (measurableEmbedding_unitSphereEquiv R) (fun z ↦ stereoDrift n p z x)).symm
    _ = ∫ z, -stereoDrift n p z x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) :=
      integral_congr_ae (.of_forall hodd)
    _ = -I := integral_neg _
  have h2I : (2 : ℝ) • I = 0 := calc
    (2 : ℝ) • I = I + I := two_smul ℝ I
    _ = I + -I := by rw [← hI]
    _ = 0 := add_neg_cancel I
  exact (smul_eq_zero.mp h2I).resolve_left two_ne_zero

/-- For `-1 < s`, `z ↦ |⟪x, z⟫| ^ s` is integrable against Riemannian volume on `Sⁿ`. -/
theorem integrable_abs_inner_rpow {n : ℕ} [Fact (finrank ℝ E = n + 1)] {s : ℝ} (hs : -1 < s)
    (x : sphere (0 : E) 1) :
    Integrable (fun z : sphere (0 : E) 1 ↦ |⟪(x : E), (z : E)⟫| ^ s)
      (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have : IsFiniteMeasure (riemannianVolume (𝓡 0) (sphere (0 : E) 1)) :=
      isFiniteMeasure_riemannianVolume_sphere
    simpa only [abs_inner_eq_one_of_finrank_one, Real.one_rpow] using
      (integrable_const (1 : ℝ) : Integrable (fun _ : sphere (0 : E) 1 ↦ (1 : ℝ))
        (riemannianVolume (𝓡 0) (sphere (0 : E) 1)))
  · have hn : 1 ≤ n := hn_pos
    have hcomm : (fun z : sphere (0 : E) 1 ↦ |⟪(x : E), (z : E)⟫| ^ s) =
        fun z : sphere (0 : E) 1 ↦ |⟪(z : E), (x : E)⟫| ^ s :=
      funext fun z ↦ by rw [real_inner_comm]
    rw [hcomm, integrable_comp_inner_riemannianVolume_iff (h := fun t : ℝ ↦ |t| ^ s) hn x]
    have hmeas : AEStronglyMeasurable
        (fun r : ℝ ↦ (Real.sin r ^ (n - 1)) • (|Real.cos r| ^ s))
        (volume.restrict (Ioo 0 Real.pi)) :=
      (by fun_prop : Measurable
        (fun r : ℝ ↦ (Real.sin r ^ (n - 1)) • (|Real.cos r| ^ s))).aestronglyMeasurable
    by_cases hs0 : 0 ≤ s
    · refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hr.1.le hr.2.le
      rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hsin_nn _)
        (Real.rpow_nonneg (abs_nonneg _) s))]
      calc
        Real.sin r ^ (n - 1) * |Real.cos r| ^ s
            ≤ 1 * 1 := mul_le_mul (pow_le_one₀ hsin_nn (Real.sin_le_one r))
              (Real.rpow_le_one (abs_nonneg _) (Real.abs_cos_le_one r) hs0)
              (Real.rpow_nonneg (abs_nonneg _) s) zero_le_one
        _ = 1 := one_mul 1
    · push Not at hs0
      have hint1 : IntegrableOn (fun r : ℝ ↦ (Real.pi / 2 - r) ^ s) (Ioo 0 (Real.pi / 2)) := by
        have h := integrableOn_rpow_Ioo (b := Real.pi / 2) (by linarith [Real.pi_pos]) hs
        have him : (fun t : ℝ ↦ Real.pi / 2 - t) '' Ioo 0 (Real.pi / 2) = Ioo 0 (Real.pi / 2) :=
          ext fun u ↦ ⟨fun ⟨t, ht, htu⟩ ↦ by constructor <;> linarith [ht.1, ht.2],
            fun hu ↦ ⟨Real.pi / 2 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by ring⟩⟩
        have h' : IntegrableOn (fun r : ℝ ↦ r ^ s)
            ((fun t : ℝ ↦ Real.pi / 2 - t) '' Ioo 0 (Real.pi / 2)) := by rwa [him]
        have hderiv : ∀ t ∈ Ioo 0 (Real.pi / 2),
            HasDerivWithinAt (fun t : ℝ ↦ Real.pi / 2 - t) (-1) (Ioo 0 (Real.pi / 2)) t :=
          fun t _ ↦ by
            simpa only [id_eq] using
              ((hasDerivAt_id t).const_sub (Real.pi / 2)).hasDerivWithinAt
        rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv
          (fun a _ b _ hab ↦ by linarith)] at h'
        simpa using h'
      have hint2 : IntegrableOn (fun r : ℝ ↦ (r - Real.pi / 2) ^ s)
          (Ioo (Real.pi / 2) Real.pi) := by
        have h := integrableOn_rpow_Ioo (b := Real.pi / 2) (by linarith [Real.pi_pos]) hs
        have him : (fun t : ℝ ↦ t - Real.pi / 2) '' Ioo (Real.pi / 2) Real.pi =
            Ioo 0 (Real.pi / 2) :=
          ext fun u ↦ ⟨fun ⟨t, ht, htu⟩ ↦ by constructor <;> linarith [ht.1, ht.2],
            fun hu ↦ ⟨u + Real.pi / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, by ring⟩⟩
        have h' : IntegrableOn (fun r : ℝ ↦ r ^ s)
            ((fun t : ℝ ↦ t - Real.pi / 2) '' Ioo (Real.pi / 2) Real.pi) := by rwa [him]
        have hderiv : ∀ t ∈ Ioo (Real.pi / 2) Real.pi,
            HasDerivWithinAt (fun t : ℝ ↦ t - Real.pi / 2) 1 (Ioo (Real.pi / 2) Real.pi) t :=
          fun t _ ↦ by
            simpa only [id_eq] using ((hasDerivAt_id t).sub_const (Real.pi / 2)).hasDerivWithinAt
        rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv
          (fun a _ b _ hab ↦ by linarith)] at h'
        simpa using h'
      have hae_split : (Ioo 0 Real.pi : Set ℝ) =ᵐ[volume]
          Ioo 0 (Real.pi / 2) ∪ Ioo (Real.pi / 2) Real.pi := by
        have h1 : Ioo 0 Real.pi \ (Ioo 0 (Real.pi / 2) ∪ Ioo (Real.pi / 2) Real.pi) ⊆
            {Real.pi / 2} := fun r hr ↦ by
          simp only [Set.mem_sdiff, mem_Ioo, mem_union, not_or, not_and, not_lt] at hr
          refine mem_singleton_iff.mpr (le_antisymm ?_ (hr.2.1 hr.1.1))
          by_contra hgt; exact (hr.2.2 (lt_of_not_ge hgt)).not_gt hr.1.2
        have h2 : (Ioo 0 (Real.pi / 2) ∪ Ioo (Real.pi / 2) Real.pi) \ Ioo 0 Real.pi = ∅ :=
          sdiff_eq_empty.mpr fun r hr ↦ by
            rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        exact ae_eq_set.mpr ⟨measure_mono_null h1 (measure_singleton _), by rw [h2, measure_empty]⟩
      have hdom : IntegrableOn (fun r : ℝ ↦ (2 / Real.pi) ^ s * |Real.pi / 2 - r| ^ s)
          (Ioo 0 Real.pi) := by
        rw [integrableOn_congr_set_ae hae_split]
        exact ((hint1.congr_fun (fun r hr ↦ by rw [abs_of_pos (by linarith [hr.2])])
          measurableSet_Ioo).union
          (hint2.congr_fun (fun r hr ↦ by rw [abs_of_neg (by linarith [hr.1]), neg_sub])
          measurableSet_Ioo)).const_mul _
      have hae_ne : ∀ᵐ r : ℝ ∂volume, r ≠ Real.pi / 2 :=
        ae_iff.mpr (by simp [Set.ofPred_eq_eq_singleton])
      refine hdom.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae_ne] with r hr hne
      have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hr.1.le hr.2.le
      rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hsin_nn _)
        (Real.rpow_nonneg (abs_nonneg _) s))]
      have hcos_abs : |Real.cos r| = Real.sin |Real.pi / 2 - r| := by
        rw [← Real.sin_pi_div_two_sub]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hd0 : 0 < Real.pi / 2 - r := by linarith
          have hdpi : Real.pi / 2 - r < Real.pi := by linarith [hr.1]
          rw [abs_of_pos hd0, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hd0 hdpi)]
        · have hd0 : 0 < r - Real.pi / 2 := by linarith
          have hdpi : r - Real.pi / 2 < Real.pi := by linarith [hr.2, Real.pi_pos]
          rw [abs_of_neg (by linarith : Real.pi / 2 - r < 0), neg_sub,
            show Real.sin (Real.pi / 2 - r) = -Real.sin (r - Real.pi / 2) by
              rw [← Real.sin_neg]; congr 1; ring,
            abs_neg, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hd0 hdpi)]
      have hlow : (2 / Real.pi) * |Real.pi / 2 - r| ≤ |Real.cos r| := by
        rw [hcos_abs]
        exact Real.mul_le_sin (abs_nonneg _) (abs_le.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩)
      calc
        Real.sin r ^ (n - 1) * |Real.cos r| ^ s
            ≤ 1 * |Real.cos r| ^ s := by gcongr; exact pow_le_one₀ hsin_nn (Real.sin_le_one r)
        _ = |Real.cos r| ^ s := one_mul _
        _ ≤ ((2 / Real.pi) * |Real.pi / 2 - r|) ^ s := Real.rpow_le_rpow_of_nonpos
            (mul_pos (by positivity) (abs_pos.mpr (sub_ne_zero.mpr hne.symm))) hlow hs0.le
        _ = (2 / Real.pi) ^ s * |Real.pi / 2 - r| ^ s :=
          Real.mul_rpow (by positivity) (abs_nonneg _)

/-- **Rotation invariance of `∫ |⟪x, z⟫|ˢ dV`.** -/
theorem integral_abs_inner_rpow_eq {n : ℕ} [Fact (finrank ℝ E = n + 1)] (s : ℝ)
    (x x' : sphere (0 : E) 1) :
    ∫ z : sphere (0 : E) 1, |⟪(x : E), (z : E)⟫| ^ s
        ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
      ∫ z : sphere (0 : E) 1, |⟪(x' : E), (z : E)⟫| ^ s
        ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
  obtain ⟨e, he⟩ := MulAction.exists_smul_eq (E ≃ₗᵢ[ℝ] E) x x'
  have hex : e.unitSphereEquiv x = x' := he
  rw [← (measurePreserving_unitSphereEquiv_riemannianVolume (n := n) e).integral_comp
    (measurableEmbedding_unitSphereEquiv e) (fun z ↦ |⟪(x' : E), (z : E)⟫| ^ s)]
  exact integral_congr_ae (.of_forall fun z ↦ by
    dsimp only; rw [← hex, LinearIsometryEquiv.coe_unitSphereEquiv_apply,
      LinearIsometryEquiv.coe_unitSphereEquiv_apply, LinearIsometryEquiv.inner_map_map])

/-- For `-1 < s`, the integral `∫ z, |⟪x, z⟫| ^ s dV` over `Sⁿ` is strictly positive. -/
theorem integral_abs_inner_rpow_pos {n : ℕ} [Fact (finrank ℝ E = n + 1)] {s : ℝ} (hs : -1 < s)
    (x : sphere (0 : E) 1) :
    0 < ∫ z : sphere (0 : E) 1, |⟪(x : E), (z : E)⟫| ^ s
      ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [abs_inner_eq_one_of_finrank_one, Real.one_rpow, integral_const, smul_eq_mul,
      mul_one, ← riemannianTotalVolume_def, riemannianTotalVolume_sphere_eq_roundSphereVolume]
    exact roundSphereVolume_pos 0
  · have hn : 1 ≤ n := hn_pos
    have hcomm : (fun z : sphere (0 : E) 1 ↦ |⟪(x : E), (z : E)⟫| ^ s) =
        fun z : sphere (0 : E) 1 ↦ |⟪(z : E), (x : E)⟫| ^ s :=
      funext fun z ↦ by rw [real_inner_comm]
    rw [hcomm, integral_comp_inner_riemannianVolume (h := fun t : ℝ ↦ |t| ^ s) hn x, smul_eq_mul]
    refine mul_pos (roundSphereVolume_pos (n - 1)) ?_
    have hint : IntegrableOn (fun r : ℝ ↦ (Real.sin r ^ (n - 1)) • (|Real.cos r| ^ s))
        (Ioo 0 Real.pi) := by
      have h := integrable_abs_inner_rpow (n := n) hs x
      rwa [hcomm, integrable_comp_inner_riemannianVolume_iff (h := fun t ↦ |t| ^ s) hn x] at h
    let J : Set ℝ := Ioo (Real.pi / 6) (Real.pi / 3)
    have hJsub : J ⊆ Ioo 0 Real.pi := fun r hr ↦
      ⟨by linarith [hr.1, Real.pi_pos], by linarith [hr.2, Real.pi_pos]⟩
    let c₀ : ℝ := (1 / 2 : ℝ) ^ (n - 1) * min ((1 / 2 : ℝ) ^ s) 1
    have hc₀ : 0 < c₀ :=
      mul_pos (by positivity) (lt_min (Real.rpow_pos_of_pos (by norm_num) s) zero_lt_one)
    have hJpos : 0 < ∫ r in J, c₀ := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
      exact mul_pos (by linarith [Real.pi_pos]) hc₀
    refine hJpos.trans_le ((setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      (hint.mono_set hJsub) measurableSet_Ioo fun r hr ↦ ?_).trans
      (setIntegral_mono_set hint ?_ hJsub.eventuallySubset))
    · have hsin_ge : (1 / 2 : ℝ) ≤ Real.sin r := Real.sin_pi_div_six ▸
        Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos]) (by linarith [hr.2, Real.pi_pos]) hr.1.le
      have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos r := Real.cos_pi_div_three ▸
        Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith [hr.1, Real.pi_pos], by linarith [hr.2, Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hr.2.le
      have hrpow : min ((1 / 2 : ℝ) ^ s) 1 ≤ |Real.cos r| ^ s := by
        rw [abs_of_pos (by linarith)]
        by_cases hs0 : 0 ≤ s
        · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by norm_num) hcos_ge hs0)
        · push Not at hs0
          exact (min_le_right _ _).trans
            (Real.one_rpow s ▸ Real.rpow_le_rpow_of_nonpos (by linarith) (Real.cos_le_one r) hs0.le)
      rw [smul_eq_mul]
      exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hsin_ge _) hrpow
        (le_min (Real.rpow_nonneg (by norm_num) s) zero_le_one) (pow_nonneg (by linarith) _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact mul_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hr.1.le hr.2.le) _)
        (Real.rpow_nonneg (abs_nonneg _) s)
end PoleAverages
end TauCeti
