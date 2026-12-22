module

public import PaperLib.MeasureTheory.OptimalTransport.SlicedWasserstein
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement
import TauCeti.Probability.Distributions.Beta.Symmetric
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Quantile.Map

/-!
# Uniform-Sphere Sliced Wasserstein Geometry, Stability, and Radial-Quantile Isometry

This module develops the uniform-sphere sliced `p`-Wasserstein extended distance on
finite-dimensional real inner product spaces, building on `MeasureTheory.slicedWassersteinEDist`,
`TauCeti.Probability.uniformSphereMeasure`, `TauCeti.Probability.map_inner_uniformSphereMeasure`,
`TauCeti.Probability.integral_abs_rpow_mul_one_sub_sq_rpow_map_centered_betaMeasure`,
`TauCeti.wassersteinEDist_map_le_eLpNorm`, `TauCeti.wassersteinEDist_eq_eLpNorm_quantile_sub`,
`MeasureTheory.Measure.quantile_map_of_monotone`, and
`TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi`.

## Main declarations

- `MeasureTheory.sphericalSlicedWassersteinEDist`,
  `MeasureTheory.sphericalSlicedWassersteinEDist_eq_zero_iff`,
  `MeasureTheory.sphericalSlicedWassersteinEDist_map_linearIsometryEquiv`: uniform-sphere sliced
  `p`-Wasserstein extended distance, Cramér–Wold separation, and isometric equivariance.
- `MeasureTheory.sphericalMomentConst`,
  `MeasureTheory.integral_abs_inner_rpow_uniformSphereMeasure`,
  `MeasureTheory.lintegral_enorm_inner_rpow_uniformSphereMeasure`: exact isotropic absolute `p`-th
  moments on `S^{d - 1}`, with closed forms `1 / (p + 1)` (`d = 3`) and `1 / d` (`p = 2`).
- `MeasureTheory.wassersteinEDist_map_add_const`,
  `MeasureTheory.sphericalSlicedWassersteinEDist_map_add_const`,
  `MeasureTheory.sphericalSlicedWassersteinEDist_le_const_mul_wassersteinEDist`,
  `MeasureTheory.sphericalSlicedWassersteinEDist_map_le_const_mul_eLpNorm`: unconditional shift
  identities, Bonnotte's sharp ambient `W_p` bound, and deformation stability with sharpness.
- `MeasureTheory.radialQuantileHelper`,
  `MeasureTheory.radialQuantileHelper_map_linearIsometryEquiv`,
  `MeasureTheory.inv_toSphere_mul_lintegral_radialQuantileHelper_sub_sq`,
  `MeasureTheory.sphericalSlicedWassersteinEDist_two_eq_eLpNorm_radialQuantileHelper`:
  orthogonally equivariant radial-quantile embedding realizing `SW_2` in `L^2(volume)`.
- `MeasureTheory.euclideanFinThree_dirac_sphericalSliced_vs_wasserstein`,
  `MeasureTheory.euclideanFinThree_radialQuantileHelper_dirac_witness`: concrete `ℝ^3` witnesses.

## References

* Robert Beinert, Jonas Bresch, Michael Quellmalz, *A Discrete Radon Transform Based on the Area
  of Cube-Plane Intersection*, arXiv:2603.13503 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Metric ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory

private lemma measurable_uncurry_inner_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] :
    Measurable (Function.uncurry fun (u : sphere (0 : E) 1) (x : E) ↦ ⟪(u : E), x⟫_ℝ) :=
  (continuous_inner.comp (continuous_subtypeVal.prodMap continuous_id)).measurable

section SphericalSlicedDefinitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The uniform-sphere sliced `p`-Wasserstein extended distance on a finite-dimensional real inner
product space `E`, defined by slicing along unit vectors `u ∈ S(0, 1)` against
`TauCeti.Probability.uniformSphereMeasure E`. -/
def sphericalSlicedWassersteinEDist (p : ℝ≥0∞) (μ ν : Measure E) : ℝ≥0∞ :=
  slicedWassersteinEDist p (fun (u : sphere (0 : E) 1) (x : E) ↦ ⟪(u : E), x⟫_ℝ)
    (TauCeti.Probability.uniformSphereMeasure E) μ ν

/-- Definitional equation for `MeasureTheory.sphericalSlicedWassersteinEDist`. -/
theorem sphericalSlicedWassersteinEDist_def (p : ℝ≥0∞) (μ ν : Measure E) :
    sphericalSlicedWassersteinEDist p μ ν =
      slicedWassersteinEDist p (fun (u : sphere (0 : E) 1) (x : E) ↦ ⟪(u : E), x⟫_ℝ)
        (TauCeti.Probability.uniformSphereMeasure E) μ ν := by
  rw [sphericalSlicedWassersteinEDist]

/-- Uniform-sphere sliced Wasserstein distance vanishes on the diagonal. -/
@[simp, grind =]
theorem sphericalSlicedWassersteinEDist_self (p : ℝ≥0∞) (μ : Measure E) :
    sphericalSlicedWassersteinEDist p μ μ = 0 := by
  rw [sphericalSlicedWassersteinEDist_def]
  exact slicedWassersteinEDist_self p _ _ μ

/-- Symmetry of `sphericalSlicedWassersteinEDist`. -/
theorem sphericalSlicedWassersteinEDist_comm (p : ℝ≥0∞) (μ ν : Measure E) :
    sphericalSlicedWassersteinEDist p μ ν = sphericalSlicedWassersteinEDist p ν μ := by
  rw [sphericalSlicedWassersteinEDist_def, sphericalSlicedWassersteinEDist_def]
  exact slicedWassersteinEDist_comm measurable_edist p _ _ μ ν

/-- At exponent `0`, `sphericalSlicedWassersteinEDist` vanishes for all probability measures. -/
@[simp, grind =]
theorem sphericalSlicedWassersteinEDist_exponent_zero (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    sphericalSlicedWassersteinEDist 0 μ ν = 0 := by
  rw [sphericalSlicedWassersteinEDist_def]
  exact slicedWassersteinEDist_exponent_zero_of_uncurry measurable_uncurry_inner_sphere _ μ ν

/-- Monotonicity of `sphericalSlicedWassersteinEDist` in `0 ≤ p ≤ q ≤ ∞` on nontrivial spaces. -/
theorem sphericalSlicedWassersteinEDist_mono_exponent [Nontrivial E] {p q : ℝ≥0∞} (hpq : p ≤ q)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    sphericalSlicedWassersteinEDist p μ ν ≤ sphericalSlicedWassersteinEDist q μ ν := by
  rw [sphericalSlicedWassersteinEDist_def, sphericalSlicedWassersteinEDist_def]
  exact slicedWassersteinEDist_mono_exponent hpq measurable_uncurry_inner_sphere _ μ ν

/-- Minkowski triangle inequality for `sphericalSlicedWassersteinEDist` (`1 ≤ p ≤ ∞`). -/
theorem sphericalSlicedWassersteinEDist_triangle {p : ℝ≥0∞} (hp : 1 ≤ p) (μ ρ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] :
    sphericalSlicedWassersteinEDist p μ ν ≤
      sphericalSlicedWassersteinEDist p μ ρ + sphericalSlicedWassersteinEDist p ρ ν := by
  rw [sphericalSlicedWassersteinEDist_def, sphericalSlicedWassersteinEDist_def,
    sphericalSlicedWassersteinEDist_def]
  exact slicedWassersteinEDist_triangle measurable_uncurry_inner_sphere hp _ μ ρ ν

/-- On a nontrivial space, `sphericalSlicedWassersteinEDist` is dominated by
`maxSlicedWassersteinEDist` for probability measures. -/
theorem sphericalSlicedWassersteinEDist_le_maxSlicedWassersteinEDist [Nontrivial E] (p : ℝ≥0∞)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    sphericalSlicedWassersteinEDist p μ ν ≤ maxSlicedWassersteinEDist p μ ν := by
  let L : sphere (0 : E) 1 → StrongDual ℝ E := fun u ↦ InnerProductSpace.toDual ℝ E (u : E)
  have hL_eq : (fun (u : sphere (0 : E) 1) (x : E) ↦ ⟪(u : E), x⟫_ℝ) = fun u x ↦ L u x :=
    funext fun u ↦ funext fun x ↦
      (InnerProductSpace.toDual_apply_apply (x := (u : E)) (y := x)).symm
  have hL_meas : Measurable (Function.uncurry fun u x ↦ L u x) :=
    hL_eq ▸ measurable_uncurry_inner_sphere
  have hL_norm : ∀ᵐ u ∂TauCeti.Probability.uniformSphereMeasure E, ‖L u‖ ≤ 1 :=
    .of_forall fun u ↦ by simp [L, norm_eq_of_mem_sphere u]
  rw [sphericalSlicedWassersteinEDist_def, hL_eq]
  exact slicedWassersteinEDist_le_maxSlicedWassersteinEDist p hL_meas _ hL_norm μ ν

/-- On a nontrivial space, `sphericalSlicedWassersteinEDist` is bounded above by the ambient
Wasserstein distance `TauCeti.wassersteinEDist` for probability measures. -/
theorem sphericalSlicedWassersteinEDist_le_wassersteinEDist [Nontrivial E] (p : ℝ≥0∞)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    sphericalSlicedWassersteinEDist p μ ν ≤ TauCeti.wassersteinEDist p μ ν :=
  (sphericalSlicedWassersteinEDist_le_maxSlicedWassersteinEDist p μ ν).trans
    (maxSlicedWassersteinEDist_le_wassersteinEDist_of_isProbabilityMeasure p μ ν)

/-- Integral formula for `sphericalSlicedWassersteinEDist` when `0 < p < ∞`. -/
theorem sphericalSlicedWassersteinEDist_eq_lintegral_rpow {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp_top : p ≠ ∞) (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    sphericalSlicedWassersteinEDist p μ ν =
      (∫⁻ u : sphere (0 : E) 1,
        projectedWassersteinEDist p (fun x ↦ ⟪(u : E), x⟫_ℝ) μ ν ^ p.toReal
        ∂TauCeti.Probability.uniformSphereMeasure E) ^ (1 / p.toReal) := by
  rw [sphericalSlicedWassersteinEDist_def]
  have hm := measurable_projectedWassersteinEDist measurable_uncurry_inner_sphere p μ ν
  exact slicedWassersteinEDist_eq_lintegral_rpow hp0 hp_top hm.aestronglyMeasurable

/-- Iterated quantile integral identity for `sphericalSlicedWassersteinEDist p μ ν ^ p.toReal` when
`1 ≤ p < ∞` and `μ, ν` are probability measures. -/
theorem sphericalSlicedWassersteinEDist_rpow_eq_lintegral_quantile {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ ∞) (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    sphericalSlicedWassersteinEDist p μ ν ^ p.toReal =
      ∫⁻ u : sphere (0 : E) 1, (∫⁻ t in Ioo (0 : ℝ) 1,
        ‖(μ.map fun x ↦ ⟪(u : E), x⟫_ℝ).quantile t -
          (ν.map fun x ↦ ⟪(u : E), x⟫_ℝ).quantile t‖ₑ ^ p.toReal)
        ∂TauCeti.Probability.uniformSphereMeasure E := by
  rw [sphericalSlicedWassersteinEDist_def]
  exact slicedWassersteinEDist_rpow_eq_lintegral_quantile hp hp_top measurable_uncurry_inner_sphere
    _ μ ν

/-- Two-Dirac formula for `sphericalSlicedWassersteinEDist` at any exponent `p ≠ 0`. -/
theorem sphericalSlicedWassersteinEDist_dirac_dirac {p : ℝ≥0∞} (hp : p ≠ 0) (x y : E) :
    sphericalSlicedWassersteinEDist p (Measure.dirac x) (Measure.dirac y) =
      eLpNorm (fun u : sphere (0 : E) 1 ↦ ‖⟪(u : E), x - y⟫_ℝ‖ₑ) p
        (TauCeti.Probability.uniformSphereMeasure E) := by
  have hm : ∀ u : sphere (0 : E) 1, Measurable (fun z : E ↦ ⟪(u : E), z⟫_ℝ) := fun _ ↦ by fun_prop
  rw [sphericalSlicedWassersteinEDist_def, slicedWassersteinEDist_dirac_dirac hp hm]
  refine eLpNorm_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [eDist_eq_eNorm_sub, ← inner_sub_right]

/-- **Cramér–Wold separation for uniform-sphere sliced Wasserstein distances.** On any
finite-dimensional real inner product space, for every nonzero exponent `p ≠ 0` (including
`p = ∞`) and all Borel probability measures `μ, ν`,
`sphericalSlicedWassersteinEDist p μ ν = 0 ↔ μ = ν`. -/
theorem sphericalSlicedWassersteinEDist_eq_zero_iff {p : ℝ≥0∞} (hp : p ≠ 0)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    sphericalSlicedWassersteinEDist p μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ sphericalSlicedWassersteinEDist_self p μ⟩
  rw [sphericalSlicedWassersteinEDist_def, slicedWassersteinEDist_def,
    eLpNorm_eq_zero_iff hp] at h0
  let S : Set (sphere (0 : E) 1) :=
    {u | μ.map (fun x ↦ ⟪(u : E), x⟫_ℝ) = ν.map (fun x ↦ ⟪(u : E), x⟫_ℝ)}
  have hS_ae : ∀ᵐ u ∂TauCeti.Probability.uniformSphereMeasure E, u ∈ S := by
    filter_upwards [h0] with u hu
    have hm : Measurable (fun x : E ↦ ⟪(u : E), x⟫_ℝ) := by fun_prop
    have : IsProbabilityMeasure (μ.map fun x ↦ ⟪(u : E), x⟫_ℝ) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    have : IsProbabilityMeasure (ν.map fun x ↦ ⟪(u : E), x⟫_ℝ) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    exact TauCeti.eq_of_wassersteinEDist_eq_zero hp _ _
      (by simpa only [projectedWassersteinEDist_def, Pi.zero_apply] using hu)
  have hS_dense : Dense S := by
    rw [dense_iff_inter_open]
    intro U hU ⟨u, hu⟩
    by_contra hdisj
    have hsub : U ⊆ Sᶜ := fun w hw hmem ↦ hdisj ⟨w, hw, hmem⟩
    have hU0 : TauCeti.Probability.uniformSphereMeasure E U = 0 := measure_mono_null hsub hS_ae
    have hsupp : u ∈ (TauCeti.Probability.uniformSphereMeasure E).support := by
      rw [TauCeti.Probability.support_uniformSphereMeasure]; exact mem_univ u
    exact ((Measure.mem_support_iff_forall u).mp hsupp U (hU.mem_nhds hu)).ne' hU0
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  by_cases ht : t = 0
  · subst ht; simp [charFun_zero]
  · let u₀ : sphere (0 : E) 1 := ⟨‖t‖⁻¹ • t, by
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht)]⟩
    have hcont (m : Measure E) [IsFiniteMeasure m] :
        Continuous fun u : sphere (0 : E) 1 ↦ charFun m (‖t‖ • (u : E)) :=
      continuous_charFun.comp (continuous_const.smul continuous_subtypeVal)
    have heq_on : ∀ u ∈ S, charFun μ (‖t‖ • (u : E)) = charFun ν (‖t‖ • (u : E)) := fun u hu ↦ by
      have hcf (m : Measure E) :
          charFun m (‖t‖ • (u : E)) = charFun (m.map fun x ↦ ⟪(u : E), x⟫_ℝ) ‖t‖ := by
        have hL : (fun x : E ↦ ⟪(u : E), x⟫_ℝ) = InnerProductSpace.toDual ℝ E (u : E) :=
          funext fun x ↦ (InnerProductSpace.toDual_apply_apply (x := (u : E)) (y := x)).symm
        rw [hL, charFun_map_eq_charFunDual_smul, ← charFun_toDual_symm_eq_charFunDual,
          map_smul, LinearIsometryEquiv.symm_apply_apply]
      rw [hcf μ, hcf ν, hu]
    have hmem := (isClosed_eq (hcont μ) (hcont ν)).closure_subset_iff.mpr heq_on (hS_dense u₀)
    have hru₀ : ‖t‖ • (u₀ : E) = t := by
      simp [u₀, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr ht)]
    simpa only [Set.mem_ofPred_eq, hru₀] using hmem

end SphericalSlicedDefinitions

section IsometricEquivariance

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- **Isometric equivariance of uniform-sphere sliced Wasserstein distance.** Pushing `μ` and `ν`
forward by any linear isometric equivalence `L : E ≃ₗᵢ[ℝ] F` preserves
`sphericalSlicedWassersteinEDist` for every exponent `p : ℝ≥0∞` and all measures `μ, ν`. -/
theorem sphericalSlicedWassersteinEDist_map_linearIsometryEquiv (L : E ≃ₗᵢ[ℝ] F) (p : ℝ≥0∞)
    (μ ν : Measure E) :
    sphericalSlicedWassersteinEDist p (μ.map L) (ν.map L) =
      sphericalSlicedWassersteinEDist p μ ν := by
  let g : sphere (0 : F) 1 ≃ₜ sphere (0 : E) 1 :=
    { toFun := Subtype.map L.symm fun _ hx ↦ by simpa using hx
      invFun := Subtype.map L fun _ hx ↦ by simpa using hx
      left_inv := fun v ↦ Subtype.ext (L.apply_symm_apply v)
      right_inv := fun u ↦ Subtype.ext (L.symm_apply_apply u)
      continuous_toFun := L.symm.continuous.subtype_map _
      continuous_invFun := L.continuous.subtype_map _ }
  have hmap_sphere :
      (TauCeti.Probability.uniformSphereMeasure F).map g =
        TauCeti.Probability.uniformSphereMeasure E := L.symm.map_uniformSphereMeasure
  rw [sphericalSlicedWassersteinEDist_def, sphericalSlicedWassersteinEDist_def,
    slicedWassersteinEDist_def, slicedWassersteinEDist_def, ← hmap_sphere,
    g.measurableEmbedding.eLpNorm_map_measure]
  refine eLpNorm_congr_ae (.of_forall fun v ↦ ?_)
  simp only [Function.comp_apply]
  have hmF : Measurable (fun y : F ↦ ⟪(v : F), y⟫_ℝ) := by fun_prop
  rw [projectedWassersteinEDist_def, projectedWassersteinEDist_def,
    Measure.map_map hmF L.continuous.measurable, Measure.map_map hmF L.continuous.measurable]
  have hinner : (fun y ↦ ⟪(v : F), y⟫_ℝ) ∘ L = fun x ↦ ⟪(g v : E), x⟫_ℝ := funext fun x ↦ by
    change ⟪(v : F), L x⟫_ℝ = ⟪L.symm (v : F), x⟫_ℝ
    rw [← L.inner_map_map (L.symm (v : F)) x, L.apply_symm_apply]
  rw [hinner]

/-- Moving a linear isometric equivalence `L : E ≃ₗᵢ[ℝ] E` between arguments of
`sphericalSlicedWassersteinEDist` replaces `L` by `L.symm`. -/
theorem sphericalSlicedWassersteinEDist_map_linearIsometryEquiv_right (L : E ≃ₗᵢ[ℝ] E) (p : ℝ≥0∞)
    (μ ν : Measure E) :
    sphericalSlicedWassersteinEDist p μ (ν.map L) =
      sphericalSlicedWassersteinEDist p (μ.map L.symm) ν := by
  rw [← sphericalSlicedWassersteinEDist_map_linearIsometryEquiv L.symm p μ (ν.map L),
    Measure.map_map L.symm.continuous.measurable L.continuous.measurable,
    show (L.symm : E → E) ∘ (L : E → E) = id from funext L.symm_apply_apply, Measure.map_id]

end IsometricEquivariance

section SphericalMoments

/-- The exact isotropic `p`-th absolute moment constant on the unit sphere `S^{d - 1}`,
`B((p + 1) / 2, (d - 1) / 2) / B(1 / 2, (d - 1) / 2)`. -/
def sphericalMomentConst (d : ℕ) (p : ℝ) : ℝ :=
  ProbabilityTheory.beta ((p + 1) / 2) (((d : ℝ) - 1) / 2) /
    ProbabilityTheory.beta (1 / 2) (((d : ℝ) - 1) / 2)

/-- Definitional equation for `MeasureTheory.sphericalMomentConst`. -/
theorem sphericalMomentConst_def (d : ℕ) (p : ℝ) :
    sphericalMomentConst d p =
      ProbabilityTheory.beta ((p + 1) / 2) (((d : ℝ) - 1) / 2) /
        ProbabilityTheory.beta (1 / 2) (((d : ℝ) - 1) / 2) := by
  rw [sphericalMomentConst]

/-- Positivity of `sphericalMomentConst d p` for `2 ≤ d` and `-1 < p`. -/
theorem sphericalMomentConst_pos {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : -1 < p) :
    0 < sphericalMomentConst d p := by
  have hd' : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hd)
    linarith
  exact div_pos (ProbabilityTheory.beta_pos (by linarith) hd')
    (ProbabilityTheory.beta_pos (by norm_num) hd')

/-- At exponent `p = 0`, `sphericalMomentConst d 0 = 1` for every dimension `2 ≤ d`. -/
@[simp, grind =]
theorem sphericalMomentConst_zero {d : ℕ} (hd : 2 ≤ d) : sphericalMomentConst d 0 = 1 := by
  have hd' : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hd)
    linarith
  rw [sphericalMomentConst_def, zero_add]
  exact div_self (ProbabilityTheory.beta_pos (by norm_num) hd').ne'

/-- Closed form of `sphericalMomentConst` in dimension `d = 3`: for `-1 < p`,
`sphericalMomentConst 3 p = 1 / (p + 1)`. -/
@[simp, grind =]
theorem sphericalMomentConst_three {p : ℝ} (hp : -1 < p) :
    sphericalMomentConst 3 p = 1 / (p + 1) := by
  have hbeta1 (α : ℝ) (hα0 : 0 < α) : ProbabilityTheory.beta α 1 = 1 / α := by
    have hG : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
    have h0 : α ≠ 0 := hα0.ne'
    rw [ProbabilityTheory.beta, Real.Gamma_one, mul_one, Real.Gamma_add_one h0]
    field_simp
  rw [sphericalMomentConst_def, show (((3 : ℕ) : ℝ) - 1) / 2 = 1 by norm_num,
    hbeta1 _ (by linarith), hbeta1 _ (by norm_num)]
  field_simp

/-- Closed form of `sphericalMomentConst` at quadratic exponent `p = 2`: for `2 ≤ d`,
`sphericalMomentConst d 2 = 1 / d`. -/
@[simp, grind =]
theorem sphericalMomentConst_two_exponent {d : ℕ} (hd : 2 ≤ d) :
    sphericalMomentConst d 2 = 1 / (d : ℝ) := by
  let a : ℝ := ((d : ℝ) - 1) / 2
  have ha : 0 < a := by
    have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hd)
    dsimp only [a]; linarith
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hd)
  rw [sphericalMomentConst_def, show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num,
    show ((d : ℝ) - 1) / 2 = a from rfl, ProbabilityTheory.beta, ProbabilityTheory.beta,
    show (1 / 2 : ℝ) + 1 + a = (1 / 2 + a) + 1 by ring, Real.Gamma_add_one h12.ne',
    Real.Gamma_add_one (by linarith : (1 / 2 : ℝ) + a ≠ 0)]
  have hG1 : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos h12).ne'
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGs : Real.Gamma ((1 / 2 : ℝ) + a) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [show (1 / 2 : ℝ) + a = (d : ℝ) / 2 by dsimp only [a]; ring]
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For `2 ≤ Module.finrank ℝ E` and `-1 < p`, `u ↦ |⟪u, v⟫| ^ p` is integrable against the
uniform sphere measure for every `v : E`. -/
theorem integrable_abs_inner_rpow_uniformSphereMeasure (hd : 2 ≤ Module.finrank ℝ E)
    {p : ℝ} (hp : -1 < p) (v : E) :
    Integrable (fun u : sphere (0 : E) 1 ↦ |⟪(u : E), v⟫_ℝ| ^ p)
      (TauCeti.Probability.uniformSphereMeasure E) := by
  have ha : (0 : ℝ) < ((Module.finrank ℝ E : ℝ) - 1) / 2 := by
    have : (1 : ℝ) < (Module.finrank ℝ E : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hd)
    linarith
  have hm_abs : Measurable (fun z : ℝ ↦ |z| ^ p) := continuous_abs.measurable.pow_const p
  have hcomm : (fun u : sphere (0 : E) 1 ↦ |⟪(u : E), v⟫_ℝ| ^ p) =
      (fun z : ℝ ↦ |z| ^ p) ∘ (fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫_ℝ) :=
    funext fun u ↦ by simp [real_inner_comm]
  rw [hcomm, ← integrable_map_measure hm_abs.aestronglyMeasurable (by fun_prop),
    TauCeti.Probability.map_inner_uniformSphereMeasure hd v,
    show (fun x : ℝ ↦ ‖v‖ * (-1 + 2 * x)) = (fun z ↦ ‖v‖ * z) ∘ (fun x ↦ -1 + 2 * x) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    integrable_map_measure hm_abs.aestronglyMeasurable (by fun_prop)]
  have hmul : ((fun z : ℝ ↦ |z| ^ p) ∘ fun z ↦ ‖v‖ * z) = fun z ↦ ‖v‖ ^ p * |z| ^ p :=
    funext fun z ↦ by
      simp only [Function.comp_apply, abs_mul, abs_norm,
        Real.mul_rpow (norm_nonneg v) (abs_nonneg z)]
  rw [hmul]
  have hbase :=
    (TauCeti.Probability.integrable_abs_rpow_mul_one_sub_sq_rpow_map_centered_betaMeasure_iff
      (q := p) (r := 0) ha).mpr ⟨hp, by simpa using ha⟩
  simp only [Real.rpow_zero, mul_one] at hbase
  exact hbase.const_mul (‖v‖ ^ p)

/-- **Exact isotropic absolute moment on the unit sphere.** For `2 ≤ Module.finrank ℝ E`, `-1 < p`,
and every vector `v : E`,
`∫ u, |⟪u, v⟫| ^ p ∂uniformSphereMeasure E = sphericalMomentConst (finrank ℝ E) p * ‖v‖ ^ p`. -/
theorem integral_abs_inner_rpow_uniformSphereMeasure (hd : 2 ≤ Module.finrank ℝ E)
    {p : ℝ} (hp : -1 < p) (v : E) :
    ∫ u : sphere (0 : E) 1, |⟪(u : E), v⟫_ℝ| ^ p ∂TauCeti.Probability.uniformSphereMeasure E =
      sphericalMomentConst (Module.finrank ℝ E) p * ‖v‖ ^ p := by
  have ha : (0 : ℝ) < ((Module.finrank ℝ E : ℝ) - 1) / 2 := by
    have : (1 : ℝ) < (Module.finrank ℝ E : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hd)
    linarith
  have hm_abs : Measurable (fun z : ℝ ↦ |z| ^ p) := continuous_abs.measurable.pow_const p
  have hcomm : (fun u : sphere (0 : E) 1 ↦ |⟪(u : E), v⟫_ℝ| ^ p) =
      fun u : sphere (0 : E) 1 ↦ |⟪v, (u : E)⟫_ℝ| ^ p := funext fun _ ↦ by rw [real_inner_comm]
  rw [hcomm, ← integral_map (φ := fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫_ℝ)
      (f := fun z : ℝ ↦ |z| ^ p) (by fun_prop) hm_abs.aestronglyMeasurable,
    TauCeti.Probability.map_inner_uniformSphereMeasure hd v,
    show (fun x : ℝ ↦ ‖v‖ * (-1 + 2 * x)) = (fun z ↦ ‖v‖ * z) ∘ (fun x ↦ -1 + 2 * x) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) hm_abs.aestronglyMeasurable]
  simp_rw [show ∀ z : ℝ, |‖v‖ * z| ^ p = ‖v‖ ^ p * |z| ^ p from fun z ↦ by
    rw [abs_mul, abs_norm, Real.mul_rpow (norm_nonneg v) (abs_nonneg z)], integral_const_mul]
  have hbase :=
    TauCeti.Probability.integral_abs_rpow_mul_one_sub_sq_rpow_map_centered_betaMeasure
      (q := p) (r := 0) ha hp (by simpa using ha)
  simp only [Real.rpow_zero, mul_one, add_zero] at hbase
  rw [hbase, ← sphericalMomentConst_def, mul_comm]

/-- Extended-Lebesgue-integral form of `integral_abs_inner_rpow_uniformSphereMeasure` (`0 ≤ p`). -/
theorem lintegral_enorm_inner_rpow_uniformSphereMeasure (hd : 2 ≤ Module.finrank ℝ E)
    {p : ℝ} (hp : 0 ≤ p) (v : E) :
    ∫⁻ u : sphere (0 : E) 1, ‖⟪(u : E), v⟫_ℝ‖ₑ ^ p ∂TauCeti.Probability.uniformSphereMeasure E =
      ENNReal.ofReal (sphericalMomentConst (Module.finrank ℝ E) p) * ‖v‖ₑ ^ p := by
  have hint := integrable_abs_inner_rpow_uniformSphereMeasure hd (by linarith : -1 < p) v
  simp_rw [show ∀ u : sphere (0 : E) 1,
      ‖⟪(u : E), v⟫_ℝ‖ₑ ^ p = ENNReal.ofReal (|⟪(u : E), v⟫_ℝ| ^ p) from fun u ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp]]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
    integral_abs_inner_rpow_uniformSphereMeasure hd (by linarith) v,
    ENNReal.ofReal_mul (sphericalMomentConst_pos hd (by linarith)).le,
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg v) hp, ofReal_norm]

/-- Three-dimensional specialization of `integral_abs_inner_rpow_uniformSphereMeasure`. -/
theorem integral_abs_inner_rpow_uniformSphereMeasure_finrank_three
    (hd : Module.finrank ℝ E = 3) {p : ℝ} (hp : -1 < p) (v : E) :
    ∫ u : sphere (0 : E) 1, |⟪(u : E), v⟫_ℝ| ^ p ∂TauCeti.Probability.uniformSphereMeasure E =
      1 / (p + 1) * ‖v‖ ^ p := by
  rw [integral_abs_inner_rpow_uniformSphereMeasure (by omega) hp v, hd,
    sphericalMomentConst_three hp]

/-- Three-dimensional specialization of `lintegral_enorm_inner_rpow_uniformSphereMeasure`. -/
theorem lintegral_enorm_inner_rpow_uniformSphereMeasure_finrank_three
    (hd : Module.finrank ℝ E = 3) {p : ℝ} (hp : 0 ≤ p) (v : E) :
    ∫⁻ u : sphere (0 : E) 1, ‖⟪(u : E), v⟫_ℝ‖ₑ ^ p ∂TauCeti.Probability.uniformSphereMeasure E =
      ENNReal.ofReal (1 / (p + 1)) * ‖v‖ₑ ^ p := by
  rw [lintegral_enorm_inner_rpow_uniformSphereMeasure (by omega) hp v, hd,
    sphericalMomentConst_three (by linarith)]

/-- Specialization of `integral_abs_inner_rpow_uniformSphereMeasure` on `EuclideanSpace ℝ (Fin 3)`:
`∫ u, |⟪u, v⟫| ^ p ∂uniformSphereMeasure = 1 / (p + 1) * ‖v‖ ^ p`. -/
theorem integral_abs_inner_rpow_uniformSphereMeasure_euclideanFinThree
    {p : ℝ} (hp : -1 < p) (v : EuclideanSpace ℝ (Fin 3)) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, |⟪(u : EuclideanSpace ℝ (Fin 3)), v⟫_ℝ| ^ p
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
      1 / (p + 1) * ‖v‖ ^ p :=
  integral_abs_inner_rpow_uniformSphereMeasure_finrank_three (by simp) hp v

end SphericalMoments

section StabilityAndTranslation

/-- **One-dimensional shift Wasserstein identity.** For every exponent `1 ≤ p ≤ ∞`, every Borel
probability measure `ν` on `ℝ` (with no moment assumptions), and every shift `a : ℝ`,
`W_p(ν, (· + a)_# ν) = ‖a‖ₑ`. -/
theorem wassersteinEDist_map_add_const {p : ℝ≥0∞} (hp : 1 ≤ p) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (a : ℝ) :
    TauCeti.wassersteinEDist p ν (ν.map (· + a)) = ‖a‖ₑ := by
  have : IsProbabilityMeasure (ν.map (· + a)) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_add_const a).measurable.aemeasurable).2
      inferInstance
  rw [TauCeti.wassersteinEDist_eq_eLpNorm_quantile_sub hp]
  have hae : (fun t ↦ ν.quantile t - (ν.map (· + a)).quantile t) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun _ ↦ -a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Measure.quantile_map_of_monotone (fun _ _ hxy ↦ add_le_add_left hxy a)
      (continuous_add_const a) ht.1 ht.2]
    ring
  have hμ : volume.restrict (Ioo (0 : ℝ) 1) ≠ 0 := fun h0 ↦ by
    simpa using congrArg (fun m : Measure ℝ ↦ m univ) h0
  rw [eLpNorm_congr_ae hae, eLpNorm_const (-a) (zero_lt_one.trans_le hp).ne' hμ]
  simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Exact translation formula for uniform-sphere sliced Wasserstein distance.** For
`2 ≤ Module.finrank ℝ E`, `1 ≤ p`, every Borel probability measure `μ` on `E` (with no moment
assumptions), and every shift `s : E`,
`SW_p(μ, (· + s)_# μ) = sphericalMomentConst (finrank ℝ E) p ^ (1 / p) * ‖s‖`. -/
theorem sphericalSlicedWassersteinEDist_map_add_const (hd : 2 ≤ Module.finrank ℝ E)
    {p : ℝ} (hp : 1 ≤ p) (μ : Measure E) [IsProbabilityMeasure μ] (s : E) :
    sphericalSlicedWassersteinEDist (ENNReal.ofReal p) μ (μ.map (· + s)) =
      ENNReal.ofReal (sphericalMomentConst (Module.finrank ℝ E) p ^ (1 / p) * ‖s‖) := by
  have hp_pos : 0 < p := by linarith
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have : IsProbabilityMeasure (μ.map (· + s)) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_add_const s).measurable.aemeasurable).2
      inferInstance
  have hproj : ∀ u : sphere (0 : E) 1,
      projectedWassersteinEDist (ENNReal.ofReal p) (fun x ↦ ⟪(u : E), x⟫_ℝ) μ (μ.map (· + s)) =
        ‖⟪(u : E), s⟫_ℝ‖ₑ := fun u ↦ by
    have hm_in : Measurable (fun x : E ↦ ⟪(u : E), x⟫_ℝ) := by fun_prop
    have hmap : (μ.map (· + s)).map (fun x ↦ ⟪(u : E), x⟫_ℝ) =
        (μ.map (fun x ↦ ⟪(u : E), x⟫_ℝ)).map (· + ⟪(u : E), s⟫_ℝ) := by
      rw [Measure.map_map hm_in (continuous_add_const s).measurable,
        Measure.map_map (continuous_add_const _).measurable hm_in]
      exact congrArg (μ.map ·) (funext fun x ↦ inner_add_right (u : E) x s)
    have : IsProbabilityMeasure (μ.map fun x ↦ ⟪(u : E), x⟫_ℝ) :=
      (Measure.isProbabilityMeasure_map_iff hm_in.aemeasurable).2 inferInstance
    rw [projectedWassersteinEDist_def, hmap, wassersteinEDist_map_add_const hp1]
  rw [sphericalSlicedWassersteinEDist_eq_lintegral_rpow hp0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp_pos.le]
  simp_rw [hproj]
  have hC_nn : 0 ≤ sphericalMomentConst (Module.finrank ℝ E) p :=
    (sphericalMomentConst_pos hd (by linarith)).le
  rw [lintegral_enorm_inner_rpow_uniformSphereMeasure hd hp_pos.le s,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hC_nn (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one, ← ofReal_norm,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hC_nn _)]

/-- Three-dimensional specialization of `sphericalSlicedWassersteinEDist_map_add_const`. -/
theorem sphericalSlicedWassersteinEDist_map_add_const_finrank_three (hd : Module.finrank ℝ E = 3)
    {p : ℝ} (hp : 1 ≤ p) (μ : Measure E) [IsProbabilityMeasure μ] (s : E) :
    sphericalSlicedWassersteinEDist (ENNReal.ofReal p) μ (μ.map (· + s)) =
      ENNReal.ofReal ((p + 1) ^ (-(1 / p)) * ‖s‖) := by
  rw [sphericalSlicedWassersteinEDist_map_add_const (by omega) hp μ s, hd,
    sphericalMomentConst_three (by linarith), one_div, Real.inv_rpow (by linarith),
    ← Real.rpow_neg (by linarith)]

/-- Three-dimensional quadratic (`p = 2`) specialization of
`sphericalSlicedWassersteinEDist_map_add_const`. -/
theorem sphericalSlicedWassersteinEDist_two_map_add_const_finrank_three
    (hd : Module.finrank ℝ E = 3) (μ : Measure E) [IsProbabilityMeasure μ] (s : E) :
    sphericalSlicedWassersteinEDist 2 μ (μ.map (· + s)) =
      ENNReal.ofReal ((Real.sqrt 3)⁻¹ * ‖s‖) := by
  have h := sphericalSlicedWassersteinEDist_map_add_const_finrank_three hd (p := 2) (by norm_num)
    μ s
  rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] at h
  rw [h, show (2 : ℝ) + 1 = 3 by norm_num, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]

/-- **Bonnotte's sharp ambient `W_p` comparison.** For `2 ≤ Module.finrank ℝ E`, `0 < p`, and
arbitrary Borel probability measures `μ, ν` on `E`,
`SW_p(μ, ν) ≤ sphericalMomentConst (finrank ℝ E) p ^ (1 / p) * W_p(μ, ν)`. -/
theorem sphericalSlicedWassersteinEDist_le_const_mul_wassersteinEDist
    (hd : 2 ≤ Module.finrank ℝ E) {p : ℝ} (hp : 0 < p) (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    sphericalSlicedWassersteinEDist (ENNReal.ofReal p) μ ν ≤
      ENNReal.ofReal (sphericalMomentConst (Module.finrank ℝ E) p ^ (1 / p)) *
        TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hC_pos : 0 < sphericalMomentConst (Module.finrank ℝ E) p ^ (1 / p) :=
    Real.rpow_pos_of_pos (sphericalMomentConst_pos hd (by linarith)) _
  let C : ℝ≥0∞ := ENNReal.ofReal (sphericalMomentConst (Module.finrank ℝ E) p ^ (1 / p))
  have hC0 : C ≠ 0 := (ENNReal.ofReal_pos.mpr hC_pos).ne'
  have hCp : C ^ p = ENNReal.ofReal (sphericalMomentConst (Module.finrank ℝ E) p) := by
    dsimp only [C]
    rw [ENNReal.ofReal_rpow_of_nonneg hC_pos.le hp.le,
      ← Real.rpow_mul (sphericalMomentConst_pos hd (by linarith)).le,
      one_div_mul_cancel hp.ne', Real.rpow_one]
  have hbound : ∀ (π : Measure (E × E)), TauCeti.IsCoupling π μ ν →
      sphericalSlicedWassersteinEDist (ENNReal.ofReal p) μ ν ≤
        C * eLpNorm (fun z : E × E ↦ edist z.1 z.2) (ENNReal.ofReal p) π := fun π hπ ↦ by
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hpow : sphericalSlicedWassersteinEDist (ENNReal.ofReal p) μ ν ^ p ≤
        (C * eLpNorm (fun z : E × E ↦ edist z.1 z.2) (ENNReal.ofReal p) π) ^ p := by
      rw [sphericalSlicedWassersteinEDist_eq_lintegral_rpow hp0 ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hp.le, one_div, ENNReal.rpow_inv_rpow hp.ne']
      calc ∫⁻ u : sphere (0 : E) 1,
            projectedWassersteinEDist (ENNReal.ofReal p) (fun x ↦ ⟪(u : E), x⟫_ℝ) μ ν ^ p
            ∂TauCeti.Probability.uniformSphereMeasure E
          ≤ ∫⁻ u : sphere (0 : E) 1, (∫⁻ z : E × E, ‖⟪(u : E), z.1 - z.2⟫_ℝ‖ₑ ^ p ∂π)
              ∂TauCeti.Probability.uniformSphereMeasure E := lintegral_mono fun u ↦ by
            rw [projectedWassersteinEDist_def]
            have hc_in : Continuous (fun x : E ↦ ⟪(u : E), x⟫_ℝ) := by fun_prop
            have hle_pow := ENNReal.rpow_le_rpow
              (TauCeti.wassersteinEDist_map_le_eLpNorm (p := ENNReal.ofReal p) hπ
                hc_in.aestronglyMeasurable hc_in.aestronglyMeasurable) hp.le
            have hm_ed : AEStronglyMeasurable
                (fun z : E × E ↦ edist ⟪(u : E), z.1⟫_ℝ ⟪(u : E), z.2⟫_ℝ) π := by fun_prop
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hm_ed,
              ENNReal.toReal_ofReal hp.le, one_div, ENNReal.rpow_inv_rpow hp.ne'] at hle_pow
            refine hle_pow.trans_eq (lintegral_congr fun z ↦ ?_)
            simp only [eNorm_eq_self, eDist_eq_eNorm_sub, inner_sub_right]
        _ = ∫⁻ z : E × E, (∫⁻ u : sphere (0 : E) 1, ‖⟪(u : E), z.1 - z.2⟫_ℝ‖ₑ ^ p
              ∂TauCeti.Probability.uniformSphereMeasure E) ∂π := by
            refine lintegral_lintegral_swap ((continuous_eNorm.measurable.comp
              (continuous_inner.measurable.comp (measurable_subtypeVal.prodMap
                (measurable_fst.sub measurable_snd)))).pow_const p).aemeasurable
        _ = ENNReal.ofReal (sphericalMomentConst (Module.finrank ℝ E) p) *
              ∫⁻ z : E × E, edist z.1 z.2 ^ p ∂π := by
            simp_rw [lintegral_enorm_inner_rpow_uniformSphereMeasure hd hp.le,
              ← eDist_eq_eNorm_sub]
            exact lintegral_const_mul _ (measurable_edist.pow_const p)
        _ = (C * eLpNorm (fun z : E × E ↦ edist z.1 z.2) (ENNReal.ofReal p) π) ^ p := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, hCp,
              eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
                measurable_edist.aestronglyMeasurable,
              ENNReal.toReal_ofReal hp.le, one_div, ENNReal.rpow_inv_rpow hp.ne']
            simp only [eNorm_eq_self]
    simpa only [one_div, ENNReal.rpow_rpow_inv hp.ne'] using
      ENNReal.rpow_le_rpow hpow (by positivity : 0 ≤ 1 / p)
  have hinv : C⁻¹ * sphericalSlicedWassersteinEDist (ENNReal.ofReal p) μ ν ≤
      TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν :=
    TauCeti.le_wassersteinEDist fun π hπ ↦
      (mul_le_mul_right (hbound π hπ) C⁻¹).trans_eq
        (by rw [← mul_assoc, ENNReal.inv_mul_cancel hC0 ENNReal.ofReal_ne_top, one_mul])
  calc sphericalSlicedWassersteinEDist (ENNReal.ofReal p) μ ν
      = C * (C⁻¹ * sphericalSlicedWassersteinEDist (ENNReal.ofReal p) μ ν) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hC0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ C * TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν := mul_le_mul_right hinv C

/-- **Deformation / pushforward stability for uniform-sphere sliced Wasserstein distance.** For
`2 ≤ Module.finrank ℝ E`, `0 < p`, any Borel probability measure `μ` on `E`, and any `μ`-a.e.
measurable map `Ψ : E → E`,
`SW_p(μ, Ψ_# μ) ≤ sphericalMomentConst (finrank ℝ E) p ^ (1 / p) * ‖Ψ - id‖_{L^p(μ)}`. -/
theorem sphericalSlicedWassersteinEDist_map_le_const_mul_eLpNorm
    (hd : 2 ≤ Module.finrank ℝ E) {p : ℝ} (hp : 0 < p) (μ : Measure E) [IsProbabilityMeasure μ]
    {Ψ : E → E} (hΨ : AEMeasurable Ψ μ) :
    sphericalSlicedWassersteinEDist (ENNReal.ofReal p) μ (μ.map Ψ) ≤
      ENNReal.ofReal (sphericalMomentConst (Module.finrank ℝ E) p ^ (1 / p)) *
        eLpNorm (fun x ↦ Ψ x - x) (ENNReal.ofReal p) μ := by
  have : IsProbabilityMeasure (μ.map Ψ) := (Measure.isProbabilityMeasure_map_iff hΨ).2 inferInstance
  refine (sphericalSlicedWassersteinEDist_le_const_mul_wassersteinEDist hd hp μ (μ.map Ψ)).trans
    (mul_le_mul_right ?_ _)
  have hdiag : Measurable fun x : E ↦ (x, x) := measurable_id.prodMk measurable_id
  have hπ : TauCeti.IsCoupling (μ.map fun x ↦ (x, x)) μ μ :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst hdiag]; exact Measure.map_id,
      by rw [Measure.snd, Measure.map_map measurable_snd hdiag]; exact Measure.map_id⟩
  have hW := TauCeti.wassersteinEDist_map_le_eLpNorm (p := ENNReal.ofReal p) hπ
    aestronglyMeasurable_id hΨ.aestronglyMeasurable
  rw [Measure.map_id] at hW
  have hed : AEStronglyMeasurable (fun q : E × E ↦ edist (id q.1) (Ψ q.2))
      (μ.map fun x ↦ (x, x)) :=
    continuous_edist.comp_aestronglyMeasurable₂ measurable_fst.aestronglyMeasurable
      (hΨ.aestronglyMeasurable.comp_quasiMeasurePreserving
        hπ.measurePreserving_snd.quasiMeasurePreserving)
  refine hW.trans_eq ((eLpNorm_map_measure hed hdiag.aemeasurable).trans ?_)
  refine eLpNorm_congr_eNorm_ae (hed.comp_aemeasurable hdiag.aemeasurable)
    (hΨ.aestronglyMeasurable.sub aestronglyMeasurable_id) (.of_forall fun x ↦ ?_)
  simp only [Function.comp_apply, id_eq, eNorm_eq_self]
  rw [edist_comm, eDist_eq_eNorm_sub]

/-- Extended-Lebesgue-integral form of
`sphericalSlicedWassersteinEDist_map_le_const_mul_eLpNorm`. -/
theorem sphericalSlicedWassersteinEDist_map_le_const_mul_lintegral
    (hd : 2 ≤ Module.finrank ℝ E) {p : ℝ} (hp : 0 < p) (μ : Measure E) [IsProbabilityMeasure μ]
    {Ψ : E → E} (hΨ : AEMeasurable Ψ μ) :
    sphericalSlicedWassersteinEDist (ENNReal.ofReal p) μ (μ.map Ψ) ≤
      ENNReal.ofReal (sphericalMomentConst (Module.finrank ℝ E) p ^ (1 / p)) *
        (∫⁻ x, ‖Ψ x - x‖ₑ ^ p ∂μ) ^ (1 / p) := by
  refine (sphericalSlicedWassersteinEDist_map_le_const_mul_eLpNorm hd hp μ hΨ).trans_eq ?_
  have hm : AEStronglyMeasurable (fun x ↦ Ψ x - x) μ :=
    hΨ.aestronglyMeasurable.sub aestronglyMeasurable_id
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    hm, ENNReal.toReal_ofReal hp.le]

/-- **Sharpness of the deformation stability constant.** For `2 ≤ Module.finrank ℝ E`, `1 ≤ p`,
every Borel probability measure `μ` on `E`, and every constant
`c < sphericalMomentConst (finrank ℝ E) p ^ (1 / p)`, there exists a translation `x ↦ x + s`
strictly exceeding the pushforward bound with constant `c`. -/
theorem exists_translation_lt_sphericalSlicedWassersteinEDist_map
    (hd : 2 ≤ Module.finrank ℝ E) {p c : ℝ} (hp : 1 ≤ p)
    (hc : c < sphericalMomentConst (Module.finrank ℝ E) p ^ (1 / p))
    (μ : Measure E) [IsProbabilityMeasure μ] :
    ∃ s : E, ENNReal.ofReal c * eLpNorm (fun x ↦ (x + s) - x) (ENNReal.ofReal p) μ <
      sphericalSlicedWassersteinEDist (ENNReal.ofReal p) μ (μ.map (· + s)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let s : E := ‖v‖⁻¹ • v
  have hs_norm : ‖s‖ = 1 := by simp [s, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  refine ⟨s, ?_⟩
  rw [show (fun x : E ↦ (x + s) - x) = fun _ ↦ s from funext fun x ↦ add_sub_cancel_left x s,
    eLpNorm_const s (ENNReal.ofReal_pos.mpr (by linarith)).ne' (IsProbabilityMeasure.ne_zero μ),
    measure_univ, ENNReal.one_rpow, mul_one, ← ofReal_norm, hs_norm, ENNReal.ofReal_one, mul_one,
    sphericalSlicedWassersteinEDist_map_add_const hd hp μ s, hs_norm, mul_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos
    (sphericalMomentConst_pos hd (by linarith)) _)).mpr hc

end StabilityAndTranslation

section RadialQuantileDefinitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The radial-quantile helper function of a measure `μ` on a real inner product space `E`,
defined on the punctured open unit ball `B(0, 1) \ {0}` by
`‖x‖ ^ (-(d - 1) / 2) * (μ.map ⟪‖x‖⁻¹ • x, ·⟫).quantile ‖x‖` and `0` elsewhere. -/
def radialQuantileHelper (μ : Measure E) (x : E) : ℝ :=
  (ball (0 : E) 1 \ {0}).indicator
    (fun x ↦ ‖x‖ ^ (-(((Module.finrank ℝ E : ℝ) - 1) / 2)) *
      (μ.map fun y ↦ ⟪‖x‖⁻¹ • x, y⟫_ℝ).quantile ‖x‖) x

/-- Definitional equation for `MeasureTheory.radialQuantileHelper`. -/
theorem radialQuantileHelper_def (μ : Measure E) (x : E) :
    radialQuantileHelper μ x =
      (ball (0 : E) 1 \ {0}).indicator
        (fun x ↦ ‖x‖ ^ (-(((Module.finrank ℝ E : ℝ) - 1) / 2)) *
          (μ.map fun y ↦ ⟪‖x‖⁻¹ • x, y⟫_ℝ).quantile ‖x‖) x := by
  rw [radialQuantileHelper]

/-- `radialQuantileHelper` vanishes at the origin. -/
@[simp, grind =]
theorem radialQuantileHelper_zero (μ : Measure E) : radialQuantileHelper μ 0 = 0 := by
  rw [radialQuantileHelper_def, indicator_of_notMem]
  simp

/-- `radialQuantileHelper` vanishes outside the open unit ball (`1 ≤ ‖x‖`). -/
theorem radialQuantileHelper_of_one_le_norm (μ : Measure E) {x : E} (hx : 1 ≤ ‖x‖) :
    radialQuantileHelper μ x = 0 := by
  rw [radialQuantileHelper_def, indicator_of_notMem]
  exact fun hmem ↦ not_lt_of_ge hx (mem_ball_zero_iff.mp hmem.1)

/-- Polar evaluation of `radialQuantileHelper` at `r • u` for `r ∈ (0, 1)` and `u ∈ S(0, 1)`. -/
theorem radialQuantileHelper_smul (μ : Measure E) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (u : sphere (0 : E) 1) :
    radialQuantileHelper μ (r • (u : E)) =
      r ^ (-(((Module.finrank ℝ E : ℝ) - 1) / 2)) *
        (μ.map fun y ↦ ⟪(u : E), y⟫_ℝ).quantile r := by
  have hnorm : ‖r • (u : E)‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.1.le]
  have hmem : r • (u : E) ∈ ball (0 : E) 1 \ {0} :=
    ⟨by rw [mem_ball_zero_iff, hnorm]; exact hr.2, fun h0 ↦ by
      rw [mem_singleton_iff] at h0; rw [h0, norm_zero] at hnorm; exact hr.1.ne hnorm⟩
  rw [radialQuantileHelper_def, indicator_of_mem hmem,
    show ‖r • (u : E)‖⁻¹ • (r • (u : E)) = (u : E) by
      rw [hnorm, smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul], hnorm]

/-- Three-dimensional evaluation of `radialQuantileHelper` on `B(0, 1) \ {0}`: the radial Jacobian
weight simplifies to `‖x‖⁻¹`. -/
theorem radialQuantileHelper_finrank_three (hd : Module.finrank ℝ E = 3) (μ : Measure E)
    {x : E} (hx : x ∈ ball (0 : E) 1 \ {0}) :
    radialQuantileHelper μ x = ‖x‖⁻¹ * (μ.map fun y ↦ ⟪‖x‖⁻¹ • x, y⟫_ℝ).quantile ‖x‖ := by
  rw [radialQuantileHelper_def, indicator_of_mem hx, hd,
    show -((((3 : ℕ) : ℝ) - 1) / 2) = -1 by norm_num, Real.rpow_neg_one]

/-- Three-dimensional polar evaluation of `radialQuantileHelper` at `r • u` for `r ∈ (0, 1)` and
`u ∈ S(0, 1)`. -/
theorem radialQuantileHelper_smul_finrank_three (hd : Module.finrank ℝ E = 3) (μ : Measure E)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (u : sphere (0 : E) 1) :
    radialQuantileHelper μ (r • (u : E)) = r⁻¹ * (μ.map fun y ↦ ⟪(u : E), y⟫_ℝ).quantile r := by
  rw [radialQuantileHelper_smul μ hr u, hd,
    show -((((3 : ℕ) : ℝ) - 1) / 2) = -1 by norm_num, Real.rpow_neg_one]

end RadialQuantileDefinitions

section RadialQuantileIsometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
/-- **Orthogonal equivariance of `radialQuantileHelper`.** For every linear isometric equivalence
`L : E ≃ₗᵢ[ℝ] E`, every measure `μ` on `E`, and every `x : E`,
`radialQuantileHelper (μ.map L) x = radialQuantileHelper μ (L.symm x)`. -/
theorem radialQuantileHelper_map_linearIsometryEquiv (L : E ≃ₗᵢ[ℝ] E) (μ : Measure E) (x : E) :
    radialQuantileHelper (μ.map L) x = radialQuantileHelper μ (L.symm x) := by
  have hnorm : ‖L.symm x‖ = ‖x‖ := L.symm.norm_map x
  have hmem : x ∈ ball (0 : E) 1 \ {0} ↔ L.symm x ∈ ball (0 : E) 1 \ {0} := by
    simp only [Set.mem_sdiff, mem_ball_zero_iff, mem_singleton_iff, hnorm]
    exact and_congr_right' (not_congr (LinearEquiv.map_eq_zero_iff L.symm.toLinearEquiv).symm)
  rw [radialQuantileHelper_def, radialQuantileHelper_def]
  by_cases hx : x ∈ ball (0 : E) 1 \ {0}
  · have hm : Measurable (fun y : E ↦ ⟪‖x‖⁻¹ • x, y⟫_ℝ) := by fun_prop
    rw [indicator_of_mem hx, indicator_of_mem (hmem.mp hx), hnorm,
      Measure.map_map hm L.continuous.measurable]
    congr 3; funext y; simp only [Function.comp_apply]
    rw [← L.inner_map_map (‖x‖⁻¹ • L.symm x) y, map_smul, L.apply_symm_apply]
  · rw [indicator_of_notMem hx, indicator_of_notMem (mt hmem.mpr hx)]

/-- Measurability of `radialQuantileHelper μ` for every Borel probability measure `μ`. -/
theorem measurable_radialQuantileHelper (μ : Measure E) [IsProbabilityMeasure μ] :
    Measurable (radialQuantileHelper μ) := by
  let A : Set E := ball (0 : E) 1 \ {0}
  have hA : MeasurableSet A := measurableSet_ball.diff (measurableSet_singleton 0)
  let Φ : E → E → ℝ := fun x y ↦ ⟪‖x‖⁻¹ • x, y⟫_ℝ
  have hΦ : Measurable (Function.uncurry Φ) :=
    continuous_inner.measurable.comp
      (((continuous_norm.measurable.inv.smul measurable_id).comp measurable_fst).prodMk
        measurable_snd)
  have hM : Measurable fun x : E ↦ μ.map (Φ x) :=
    Measure.measurable_of_measurable_coe _ fun s hs ↦ by
      simp_rw [Measure.map_apply hΦ.of_uncurry_left hs]
      exact measurable_measure_prodMk_left (hΦ hs)
  have hQ : Measurable fun q : E × ℝ ↦ (μ.map (Φ q.1)).quantile q.2 :=
    Measure.measurable_quantile_cdf_family _ hM fun _ ↦
      (Measure.isProbabilityMeasure_map_iff hΦ.of_uncurry_left.aemeasurable).2 inferInstance
  let rclamp : A → Ioo (0 : ℝ) 1 := fun x ↦
    ⟨‖(x : E)‖, norm_pos_iff.mpr (by simpa using x.property.2), mem_ball_zero_iff.mp x.property.1⟩
  have hgA : Measurable (fun x : A ↦ ‖(x : E)‖ ^ (-(((Module.finrank ℝ E : ℝ) - 1) / 2)) *
      (μ.map (Φ (x : E))).quantile (rclamp x)) :=
    ((measurable_norm.comp measurable_subtypeVal).pow_const _).mul
      (hQ.comp (measurable_subtypeVal.prodMk (measurable_norm.comp measurable_subtypeVal)))
  refine measurable_of_restrict_of_restrict_compl hA ?_ ?_
  · rw [show A.domRestrict (radialQuantileHelper μ) = _ from funext fun x ↦ by
      change radialQuantileHelper μ x = _
      rw [radialQuantileHelper_def, indicator_of_mem x.property]]
    exact hgA
  · rw [show Aᶜ.domRestrict (radialQuantileHelper μ) = fun _ ↦ 0 from funext fun x ↦ by
      change radialQuantileHelper μ x = 0
      rw [radialQuantileHelper_def, indicator_of_notMem x.property]]
    exact measurable_const

/-- **Polar-coordinate `L^2` unit-ball isometry (squared integral form).** On any nontrivial
finite-dimensional real inner product space `E`, for all Borel probability measures `μ, ν` on `E`,
the normalized `L^2(volume)` squared distance between `radialQuantileHelper μ` and
`radialQuantileHelper ν` equals `sphericalSlicedWassersteinEDist 2 μ ν ^ 2`. -/
theorem inv_toSphere_mul_lintegral_radialQuantileHelper_sub_sq [Nontrivial E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ((volume : Measure E).toSphere univ)⁻¹ *
      ∫⁻ x, ‖radialQuantileHelper μ x - radialQuantileHelper ν x‖ₑ ^ (2 : ℝ) ∂volume =
      sphericalSlicedWassersteinEDist 2 μ ν ^ (2 : ℝ) := by
  set d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  have hf : Measurable fun x : E ↦
      ‖radialQuantileHelper μ x - radialQuantileHelper ν x‖ₑ ^ (2 : ℝ) :=
    (((measurable_radialQuantileHelper μ).sub
      (measurable_radialQuantileHelper ν)).eNorm).pow_const 2
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hf]
  have hSW := sphericalSlicedWassersteinEDist_rpow_eq_lintegral_quantile (p := 2)
    (by norm_num) (by norm_num) μ ν
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num] at hSW
  rw [hSW, TauCeti.Probability.uniformSphereMeasure_def, lintegral_smul_measure, smul_eq_mul]
  congr 1
  refine lintegral_congr fun u ↦ ?_
  have hsplit : Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 ∪ Ici (1 : ℝ) := by
    ext r; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    exact ⟨fun hr ↦ (lt_or_ge r 1).imp (fun h ↦ ⟨hr, h⟩) id,
      fun h ↦ h.elim And.left fun h1 ↦ lt_of_lt_of_le zero_lt_one h1⟩
  have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ici (1 : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 h1.2
  rw [hsplit, lintegral_union measurableSet_Ici hdisj]
  have houter : ∫⁻ r in Ici (1 : ℝ),
      ENNReal.ofReal (r ^ (d - 1)) *
        ‖radialQuantileHelper μ (r • (u : E)) - radialQuantileHelper ν (r • (u : E))‖ₑ ^ (2 : ℝ) =
      0 :=
    setLIntegral_eq_zero measurableSet_Ici fun r hr ↦ by
      have hnorm : 1 ≤ ‖r • (u : E)‖ := by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one,
          Real.norm_of_nonneg (le_trans zero_le_one hr)]
        exact hr
      change ENNReal.ofReal (r ^ (d - 1)) *
        ‖radialQuantileHelper μ (r • (u : E)) - radialQuantileHelper ν (r • (u : E))‖ₑ ^ (2 : ℝ) = 0
      rw [radialQuantileHelper_of_one_le_norm μ hnorm, radialQuantileHelper_of_one_le_norm ν hnorm,
        sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos two_pos, mul_zero]
  rw [houter, add_zero]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  rw [radialQuantileHelper_smul μ hr u, radialQuantileHelper_smul ν hr u, ← mul_sub]
  have hw_pos : 0 < r ^ (-(((d : ℝ) - 1) / 2)) := Real.rpow_pos_of_pos hr.1 _
  rw [show Module.finrank ℝ E = d from rfl, eNorm_mul, Real.eNorm_eq_ofReal hw_pos.le,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc,
    ENNReal.ofReal_rpow_of_nonneg hw_pos.le (by norm_num),
    ← Real.rpow_mul hr.1.le, ← ENNReal.ofReal_mul (pow_nonneg hr.1.le _), ← Real.rpow_natCast,
    Nat.cast_sub hd, Nat.cast_one, ← Real.rpow_add hr.1,
    show ((d : ℝ) - 1) + -(((d : ℝ) - 1) / 2) * 2 = 0 by ring,
    Real.rpow_zero, ENNReal.ofReal_one, one_mul]

/-- **Radial-quantile `L^2` unit-ball isometry (`eLpNorm` form).** On any nontrivial
finite-dimensional real inner product space `E`, for all Borel probability measures `μ, ν` on `E`,
`SW_2(μ, ν)` equals `(volume.toSphere univ) ^ (-1/2)` times the `L^2(volume)` distance between
`radialQuantileHelper μ` and `radialQuantileHelper ν`. -/
theorem sphericalSlicedWassersteinEDist_two_eq_eLpNorm_radialQuantileHelper [Nontrivial E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    sphericalSlicedWassersteinEDist 2 μ ν =
      ((volume : Measure E).toSphere univ) ^ (-(1 / 2 : ℝ)) *
        eLpNorm (fun x ↦ radialQuantileHelper μ x - radialQuantileHelper ν x) 2 volume := by
  have hrpow := congrArg (fun a : ℝ≥0∞ ↦ a ^ (1 / 2 : ℝ))
    (inv_toSphere_mul_lintegral_radialQuantileHelper_sub_sq μ ν)
  have hmeas : AEStronglyMeasurable
      (fun x ↦ radialQuantileHelper μ x - radialQuantileHelper ν x) volume :=
    ((measurable_radialQuantileHelper μ).sub
      (measurable_radialQuantileHelper ν)).aestronglyMeasurable
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.inv_rpow, ← ENNReal.rpow_neg,
    ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at hrpow
  rw [← hrpow, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas]
  norm_num

/-- **Equivariant radial-quantile `L^2` isometry under orthogonal actions.** For every linear
isometric equivalence `L : E ≃ₗᵢ[ℝ] E` and Borel probability measures `μ, ν` on `E`,
`SW_2(μ, L_# ν)` equals the rescaled `L^2` distance between `radialQuantileHelper μ` and
`x ↦ radialQuantileHelper ν (L.symm x)`. -/
theorem sphericalSlicedWassersteinEDist_two_map_linearIsometryEquiv_eq_eLpNorm
    [Nontrivial E] (L : E ≃ₗᵢ[ℝ] E) (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    sphericalSlicedWassersteinEDist 2 μ (ν.map L) =
      ((volume : Measure E).toSphere univ) ^ (-(1 / 2 : ℝ)) *
        eLpNorm
          (fun x ↦ radialQuantileHelper μ x - radialQuantileHelper ν (L.symm x)) 2 volume := by
  have : IsProbabilityMeasure (ν.map L) :=
    (Measure.isProbabilityMeasure_map_iff L.continuous.measurable.aemeasurable).2 inferInstance
  rw [sphericalSlicedWassersteinEDist_two_eq_eLpNorm_radialQuantileHelper μ (ν.map L)]
  simp_rw [radialQuantileHelper_map_linearIsometryEquiv L ν]

end RadialQuantileIsometry

section ConcreteWitnesses

/-- Concrete witness on `EuclideanSpace ℝ (Fin 3)`: the point masses `δ_0` and `δ_{e_0}` are
distinct probability measures satisfying `0 < SW_2(δ_0, δ_{e_0}) = (√3)⁻¹ < 1 = W_2(δ_0, δ_{e_0})`,
and `maxSlicedWassersteinEDist 2 δ_0 δ_{e_0} = 1`. -/
theorem euclideanFinThree_dirac_sphericalSliced_vs_wasserstein :
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    let μ : Measure (EuclideanSpace ℝ (Fin 3)) := Measure.dirac 0
    let ν : Measure (EuclideanSpace ℝ (Fin 3)) := Measure.dirac e₀
    μ ≠ ν ∧
      sphericalSlicedWassersteinEDist 2 μ ν = ENNReal.ofReal (Real.sqrt 3)⁻¹ ∧
      TauCeti.wassersteinEDist 2 μ ν = 1 ∧
      maxSlicedWassersteinEDist 2 μ ν = 1 ∧
      0 < sphericalSlicedWassersteinEDist 2 μ ν ∧
      sphericalSlicedWassersteinEDist 2 μ ν < TauCeti.wassersteinEDist 2 μ ν := by
  intro e₀ μ ν
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hν_shift : ν = μ.map (· + e₀) := by
    rw [Measure.map_dirac' (continuous_add_const e₀).measurable 0, zero_add]
  have hSW : sphericalSlicedWassersteinEDist 2 μ ν = ENNReal.ofReal (Real.sqrt 3)⁻¹ := by
    rw [hν_shift,
      sphericalSlicedWassersteinEDist_two_map_add_const_finrank_three (by simp), he₀_norm, mul_one]
  have hW : TauCeti.wassersteinEDist 2 μ ν = 1 := by
    rw [TauCeti.wassersteinEDist_dirac_dirac (by norm_num), edist_dist, dist_zero_left,
      he₀_norm, ENNReal.ofReal_one]
  have hmax : maxSlicedWassersteinEDist 2 μ ν = 1 := by
    rw [maxSlicedWassersteinEDist_dirac_dirac (by norm_num), edist_dist, dist_zero_left,
      he₀_norm, ENNReal.ofReal_one]
  have hpos : 0 < ENNReal.ofReal (Real.sqrt 3)⁻¹ :=
    ENNReal.ofReal_pos.mpr (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
  have hlt1 : ENNReal.ofReal (Real.sqrt 3)⁻¹ < 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one, inv_lt_one_iff₀]
    exact Or.inr (Real.lt_sqrt_of_sq_lt (by norm_num))
  refine ⟨fun hEq ↦ hpos.ne' (hSW.symm.trans (by rw [hEq, sphericalSlicedWassersteinEDist_self])),
    hSW, hW, hmax, hSW ▸ hpos, by rw [hSW, hW]; exact hlt1⟩

/-- Concrete non-vacuity witness for `radialQuantileHelper` on `EuclideanSpace ℝ (Fin 3)`:
at `(1 / 2) • e_0`, `radialQuantileHelper δ_{e_0} ((1 / 2) • e_0) = 2 ≠ 0`, while at `0` it
vanishes. -/
theorem euclideanFinThree_radialQuantileHelper_dirac_witness :
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    radialQuantileHelper (Measure.dirac e₀) ((1 / 2 : ℝ) • e₀) = 2 ∧
      radialQuantileHelper (Measure.dirac e₀) 0 = 0 := by
  intro e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let u₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨e₀, by simp [he₀_norm]⟩
  refine ⟨?_, radialQuantileHelper_zero _⟩
  have hm : Measurable (fun y : EuclideanSpace ℝ (Fin 3) ↦
      ⟪(u₀ : EuclideanSpace ℝ (Fin 3)), y⟫_ℝ) := by fun_prop
  have hmap : (Measure.dirac e₀).map (fun y ↦ ⟪(u₀ : EuclideanSpace ℝ (Fin 3)), y⟫_ℝ) =
      Measure.dirac (1 : ℝ) := by
    rw [Measure.map_dirac' hm e₀]
    simpa [u₀] using congrArg Measure.dirac
      (show ⟪e₀, e₀⟫_ℝ = 1 by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow])
  rw [show (1 / 2 : ℝ) • e₀ = (1 / 2 : ℝ) • (u₀ : EuclideanSpace ℝ (Fin 3)) from rfl,
    radialQuantileHelper_smul_finrank_three (by simp) (Measure.dirac e₀) (by norm_num) u₀,
    hmap, Measure.quantile_dirac (1 : ℝ) (by norm_num) (by norm_num)]
  norm_num

end ConcreteWitnesses

end MeasureTheory
