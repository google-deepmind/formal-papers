module

public import PaperLib.Geometry.Convex.StarBody
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Geometry.Sphere.LinearIsometry

import PaperLib.Analysis.RadonTransform.AbelFunkInversion
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Polar Volume Formula, Spherical Funk Transform, and Even-Function Injectivity

Polar volume formulas for compact star-shaped sets, the spherical Funk transform (great-subsphere
averaging) on Euclidean unit spheres, comparison and rigidity under hyperplane rotations, and
even-function Funk injectivity for all $n \ge 2$ via `TauCeti.orthogonalGroupMeasure`,
`map_inner_uniformSphereMeasure`, and `PaperLib.Analysis.RadonTransform.AbelFunkInversion`.

## Main declarations

* Polar volume: `Convex.integral_toSphere_lt_of_continuous`,
  `Convex.eq_of_continuous_of_le_of_integral_toSphere_eq`,
  `Convex.integrable_radialFun_pow_toSphere`,
  `Convex.measure_real_starConvex_eq_inv_finrank_mul_integral_radialFun_pow`,
  `Convex.volume_real_starBody_eq_one_div_mul_integral_radialFun_pow`,
  `Convex.volume_real_le_of_radialFun_le`, `Convex.volume_real_lt_of_radialFun_lt`,
  `Convex.IsStarBody.volume_real_pos`, `Convex.IsStarBody.volume_real_lt_of_radialFun_lt`.
* Funk transform & averaging: `Convex.orthoSphereIncl`, `Convex.funkTransform`,
  `Convex.funkTransform_def`, `Convex.funkTransform_comp_linearIsometryEquiv`,
  `Convex.continuous_funkTransform`, `Convex.toSphere_volume_real_univ_pos`,
  `Convex.integral_funkTransform_eq_const_mul_integral_toSphere`,
  `Convex.integral_toSphere_le_of_forall_exists_subspaceRotation_le`,
  `Convex.funkTransform_eq_of_integral_toSphere_eq`,
  `Convex.eq_on_orthogonal_sphere_of_integral_toSphere_eq`,
  `Convex.volume_real_le_of_forall_exists_subspaceRotation_radialFun_le`.
* Injectivity & rigidity: `Convex.funkTransform_fin_two_eq_add_neg`,
  `Convex.eq_zero_of_even_of_funkTransform_eq_zero_fin_two`,
  `Convex.eq_zero_of_even_of_funkTransform_eq_zero`, `Convex.sum_antipodal_eq_of_funkTransform_eq`,
  `Convex.eq_or_eq_neg_on_sphere_of_forall_exists_subspaceRotation_eq`.
* Witnesses: `Convex.funkTransform_const_one_fin_two`, `Convex.funkTransform_const_one_fin_three`,
  `Convex.volume_real_closedBall_lt_two_fin_two`,
  `Convex.exists_odd_continuous_ne_zero_funkTransform_eq_zero_fin_three`,
  `Convex.exists_subspaceRotation_eq_ne_fin_three`.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter TauCeti TauCeti.Probability
open scoped InnerProductSpace Topology ENNReal Pointwise

namespace Convex

local notation "EFin " n:arg => EuclideanSpace ℝ (Fin n)
local notation "SFin " n:arg => sphere (0 : EuclideanSpace ℝ (Fin n)) 1
local notation "OFin " n:arg => Matrix.orthogonalGroup (Fin n) ℝ
local notation "σFin " n:arg => Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))
local notation "toLIE" => Matrix.UnitaryGroup.toLinearIsometryEquiv

/-! ### Section 1: Polar volume formula and monotonicity -/
private lemma ne_zero_of_sphere_one {E : Type*} [NormedAddCommGroup E] (u : sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1

private lemma nontrivial_euclideanSpace_fin {n : ℕ} [NeZero n] : Nontrivial (EFin n) := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩; infer_instance

private lemma isEmpty_sphere_fin_zero : IsEmpty (SFin 0) := ⟨fun u ↦ by
  have h1 := norm_eq_of_mem_sphere u; rw [Subsingleton.elim (u : EFin 0) 0] at h1; simp at h1⟩

private lemma integrable_of_continuous_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma finrank_ortho_sphere {n : ℕ} (ξ : SFin (n + 1)) :
    Module.finrank ℝ (ℝ ∙ (ξ : EFin (n + 1)))ᗮ = n := by
  have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (ξ : EFin (n + 1)))
  rw [finrank_euclideanSpace_fin, finrank_span_singleton (ne_zero_of_sphere_one ξ)] at h; omega

private lemma firstCountable_orthogonalGroup (n : ℕ) : FirstCountableTopology (OFin n) := by
  let f : OFin n → (Fin n → Fin n → ℝ) := fun g i j ↦ g.val i j
  have hf : Topology.IsInducing f :=
    (Topology.IsInducing.id : Topology.IsInducing (Matrix.of.symm : Matrix _ _ ℝ → _)).comp
      Topology.IsInducing.subtypeVal
  exact hf.firstCountableTopology

private lemma norm_smul_add_smul_eq_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} {a b : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫_ℝ = 0)
    (hab : a ^ 2 + b ^ 2 = 1) : ‖a • x + b • y‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, @norm_add_sq_real, inner_smul_left,
    inner_smul_right, hxy, mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul,
    hx, hy, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hab]

private lemma continuous_integral_param {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [FirstCountableTopology X]
    {μ : Measure Y} [IsFiniteMeasure μ] {F : X → Y → ℝ}
    (hFx : ∀ y, Continuous (fun x ↦ F x y)) (hFy : ∀ x, Continuous (F x))
    {C : ℝ} (hC : ∀ x y, ‖F x y‖ ≤ C) : Continuous (fun x ↦ ∫ y, F x y ∂μ) :=
  continuous_of_dominated (bound := fun _ ↦ C) (fun x ↦ (hFy x).aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun y ↦ hC x y) (integrable_const C) (ae_of_all _ hFx)
section PolarVolume
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
private lemma integral_Ioi_indicator_starConvex [Nontrivial E] {L : Set E} (hL : IsCompact L)
    (hstar : StarConvex ℝ (0 : E) L) (u : sphere (0 : E) 1) :
    ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) • L.indicator (fun _ ↦ (1 : ℝ)) (r • (u : E)) =
      (Module.finrank ℝ E : ℝ)⁻¹ * (radialFun L (u : E)) ^ (Module.finrank ℝ E) := by
  set d := Module.finrank ℝ E; have hd : 0 < d := Module.finrank_pos
  have hd_sub : d - 1 + 1 = d := Nat.sub_add_cancel hd
  by_cases h0 : (0 : E) ∈ L
  · have hfun (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : r ^ (d - 1) • L.indicator (fun _ ↦ (1 : ℝ))
        (r • (u : E)) = (Iic (radialFun L (u : E))).indicator (fun r : ℝ ↦ r ^ (d - 1)) r := by
      have hiff := smul_mem_iff_le_radialFun hL hstar h0 (ne_zero_of_sphere_one u) hr.out.le
      rw [smul_eq_mul]; by_cases hm : r • (u : E) ∈ L
      · rw [indicator_of_mem hm, indicator_of_mem (hiff.mp hm : r ∈ Iic _), mul_one]
      · rw [indicator_of_notMem hm, indicator_of_notMem (fun h ↦ hm (hiff.mpr h)), mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, setIntegral_indicator measurableSet_Iic,
      Ioi_inter_Iic, ← intervalIntegral.integral_of_le (radialFun_nonneg L _), integral_pow, hd_sub,
      show ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) by exact_mod_cast hd_sub, zero_pow hd.ne', sub_zero]
    rw [div_eq_inv_mul]
  · have hE : L = ∅ := Set.ext fun y ↦ ⟨fun hy ↦ (h0 (hstar.mem ⟨y, hy⟩)).elim, False.elim⟩
    subst hE; simp [zero_pow hd.ne']
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
/-- Strict monotonicity of `μ.toSphere` integrals for continuous functions on $\mathbb{S}_E$. -/
theorem integral_toSphere_lt_of_continuous {f g : sphere (0 : E) 1 → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hle : ∀ u, f u ≤ g u) (hlt : ∃ u₀, f u₀ < g u₀) :
    ∫ u, f u ∂μ.toSphere < ∫ u, g u ∂μ.toSphere := by
  have hfi := integrable_of_continuous_compact (μ := μ.toSphere) hf
  have hgi := integrable_of_continuous_compact (μ := μ.toSphere) hg
  obtain ⟨u₀, hu₀⟩ := hlt; set δ := (g u₀ - f u₀) / 2; set U := {u | δ < g u - f u}
  have hUo : IsOpen U := isOpen_lt continuous_const (hg.sub hf)
  have h1 : δ * μ.toSphere.real U ≤ ∫ u in U, (g u - f u) ∂μ.toSphere := by
    simpa [smul_eq_mul, mul_comm] using setIntegral_mono_on
      (integrableOn_const (measure_ne_top _ _)) (hgi.sub hfi).integrableOn hUo.measurableSet
      fun _ (hu : δ < _) ↦ le_of_lt hu
  have hdiff : 0 < ∫ u, (g u - f u) ∂μ.toSphere := lt_of_lt_of_le (mul_pos
    (half_pos (sub_pos.mpr hu₀)) (ENNReal.toReal_pos_iff.mpr
      ⟨hUo.measure_pos μ.toSphere ⟨u₀, by dsimp [U, δ]; linarith⟩, measure_lt_top _ _⟩))
    (h1.trans (setIntegral_le_integral (hgi.sub hfi) (ae_of_all _ fun u ↦ sub_nonneg.mpr (hle u))))
  rw [integral_sub hgi hfi] at hdiff; linarith

/-- Continuous $f \le g$ with equal `μ.toSphere` integrals agree everywhere on $\mathbb{S}_E$. -/
theorem eq_of_continuous_of_le_of_integral_toSphere_eq {f g : sphere (0 : E) 1 → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hle : ∀ u, f u ≤ g u)
    (heq : ∫ u, f u ∂μ.toSphere = ∫ u, g u ∂μ.toSphere) : ∀ u, f u = g u := fun u ↦
  by_contra fun hne ↦
    (integral_toSphere_lt_of_continuous hf hg hle ⟨u, lt_of_le_of_ne (hle u) hne⟩).ne heq

/-- For compact star-shaped $L \subseteq E$, $u \mapsto \rho_L(u)^{\dim E}$ is integrable. -/
theorem integrable_radialFun_pow_toSphere [Nontrivial E] {L : Set E} (hL : IsCompact L)
    (hstar : StarConvex ℝ (0 : E) L) : Integrable
      (fun u : sphere (0 : E) 1 ↦ (radialFun L (u : E)) ^ (Module.finrank ℝ E)) μ.toSphere := by
  set d := Module.finrank ℝ E
  have hint : Integrable (L.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrableOn_const hL.measure_lt_top.ne).integrable_indicator hL.measurableSet
  rw [show (fun u : sphere (0 : E) 1 ↦ (radialFun L (u : E)) ^ d) = (fun u : sphere (0 : E) 1 ↦
      (d : ℝ) * ∫ r : Ioi (0 : ℝ), L.indicator (fun _ ↦ (1 : ℝ)) ((r : ℝ) • (u : E))
        ∂(Measure.volumeIoiPow (d - 1))) from funext fun u ↦ by
    rw [TauCeti.integral_volumeIoiPow (d - 1) (fun r ↦ L.indicator (fun _ ↦ (1 : ℝ)) (r • (u : E))),
      integral_Ioi_indicator_starConvex hL hstar u, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'), one_mul]]
  exact (TauCeti.integrable_and_integral_eq_integral_prod_toSphere
    (μ := μ) _ hint).1.integral_prod_left.const_mul (d : ℝ)

/-- Polar volume formula in a normed space for compact star-shaped sets. -/
theorem measure_real_starConvex_eq_inv_finrank_mul_integral_radialFun_pow [Nontrivial E]
    {L : Set E} (hL : IsCompact L) (hstar : StarConvex ℝ (0 : E) L) :
    μ.real L = (Module.finrank ℝ E : ℝ)⁻¹ *
      ∫ u : sphere (0 : E) 1, (radialFun L (u : E)) ^ (Module.finrank ℝ E) ∂μ.toSphere := by
  rw [← integral_indicator_one hL.measurableSet]
  change ∫ x, L.indicator (fun _ ↦ (1 : ℝ)) x ∂μ = _
  rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi _
      ((integrableOn_const hL.measure_lt_top.ne).integrable_indicator hL.measurableSet),
    integral_congr_ae (ae_of_all _ fun u ↦ integral_Ioi_indicator_starConvex hL hstar u),
    integral_const_mul]
end PolarVolume
section EuclideanPolarVolume
variable {n : ℕ} [NeZero n]
/-- Euclidean polar volume formula for compact star-shaped $L \subseteq \mathbb{R}^n$. -/
theorem volume_real_starBody_eq_one_div_mul_integral_radialFun_pow
    {L : Set (EuclideanSpace ℝ (Fin n))} (hL : IsCompact L)
    (hstar : StarConvex ℝ (0 : EuclideanSpace ℝ (Fin n)) L) :
    volume.real L = (n : ℝ)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (radialFun L (u : EuclideanSpace ℝ (Fin n))) ^ n
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have := nontrivial_euclideanSpace_fin (n := n)
  simpa only [finrank_euclideanSpace_fin] using
    measure_real_starConvex_eq_inv_finrank_mul_integral_radialFun_pow (μ := volume) hL hstar

/-- Monotonicity of $n$-dimensional volume in the radial function for compact star-shaped sets. -/
theorem volume_real_le_of_radialFun_le {K L : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hKstar : StarConvex ℝ (0 : EuclideanSpace ℝ (Fin n)) K) (hL : IsCompact L)
    (hLstar : StarConvex ℝ (0 : EuclideanSpace ℝ (Fin n)) L)
    (hle : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, radialFun K u.val ≤ radialFun L u.val) :
    volume.real K ≤ volume.real L := by
  have := nontrivial_euclideanSpace_fin (n := n)
  rw [volume_real_starBody_eq_one_div_mul_integral_radialFun_pow hK hKstar,
    volume_real_starBody_eq_one_div_mul_integral_radialFun_pow hL hLstar]
  exact mul_le_mul_of_nonneg_left (integral_mono
    (by simpa [finrank_euclideanSpace_fin] using
      integrable_radialFun_pow_toSphere (μ := volume) hK hKstar)
    (by simpa [finrank_euclideanSpace_fin] using
      integrable_radialFun_pow_toSphere (μ := volume) hL hLstar)
    fun u ↦ pow_le_pow_left₀ (radialFun_nonneg K _) (hle u) n) (by positivity)

/-- Strict volume monotonicity for compact star-shaped sets with continuous radial functions. -/
theorem volume_real_lt_of_radialFun_lt {K L : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hKstar : StarConvex ℝ (0 : EuclideanSpace ℝ (Fin n)) K)
    (hKcont : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ radialFun K u.val))
    (hL : IsCompact L) (hLstar : StarConvex ℝ (0 : EuclideanSpace ℝ (Fin n)) L)
    (hLcont : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ radialFun L u.val))
    (hle : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, radialFun K u.val ≤ radialFun L u.val)
    (hlt : ∃ u₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      radialFun K u₀.val < radialFun L u₀.val) : volume.real K < volume.real L := by
  have := nontrivial_euclideanSpace_fin (n := n); obtain ⟨u₀, hu₀⟩ := hlt
  rw [volume_real_starBody_eq_one_div_mul_integral_radialFun_pow hK hKstar,
    volume_real_starBody_eq_one_div_mul_integral_radialFun_pow hL hLstar]
  exact mul_lt_mul_of_pos_left (integral_toSphere_lt_of_continuous (hKcont.pow n) (hLcont.pow n)
    (fun u ↦ pow_le_pow_left₀ (radialFun_nonneg K _) (hle u) n)
    ⟨u₀, pow_lt_pow_left₀ hu₀ (radialFun_nonneg K _) (NeZero.ne n)⟩)
    (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))))

/-- Every star body in $\mathbb{R}^n$ ($n \ne 0$) has strictly positive volume. -/
theorem IsStarBody.volume_real_pos {L : Set (EuclideanSpace ℝ (Fin n))} (hL : IsStarBody L) :
    0 < volume.real L := by
  let u₀ : SFin n := ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ 1, by simp⟩
  simpa using volume_real_lt_of_radialFun_lt isCompact_empty
    (fun _ hx ↦ False.elim hx : StarConvex ℝ (0 : EFin n) ∅)
    (by simp only [radialFun_empty]; exact continuous_const) hL.isCompact hL.starConvex
    hL.continuous_radialFun (fun u ↦ by simp only [radialFun_empty]; exact radialFun_nonneg L u.val)
    ⟨u₀, by simp only [radialFun_empty]; exact hL.radialFun_pos (ne_zero_of_sphere_one u₀)⟩

/-- Strict volume monotonicity for star bodies. -/
theorem IsStarBody.volume_real_lt_of_radialFun_lt {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsStarBody K) (hL : IsStarBody L)
    (hle : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, radialFun K u.val ≤ radialFun L u.val)
    (hlt : ∃ u₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      radialFun K u₀.val < radialFun L u₀.val) : volume.real K < volume.real L :=
  Convex.volume_real_lt_of_radialFun_lt hK.isCompact hK.starConvex hK.continuous_radialFun
    hL.isCompact hL.starConvex hL.continuous_radialFun hle hlt
end EuclideanPolarVolume

/-! ### Section 2: Spherical Funk transform and equator averaging -/
section FunkTransformBasic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Canonical inclusion of the unit sphere of $(\mathbb{R} \cdot \xi)^\perp$ into $\mathbb{S}_E$. -/
def orthoSphereIncl (ξ : sphere (0 : E) 1) (u : sphere (0 : (ℝ ∙ (ξ : E))ᗮ) 1) : sphere (0 : E) 1 :=
  ⟨(u.val : E), by rw [mem_sphere_zero_iff_norm]; exact mem_sphere_zero_iff_norm.mp u.property⟩

@[simp, grind =] theorem coe_orthoSphereIncl (ξ : sphere (0 : E) 1)
    (u : sphere (0 : (ℝ ∙ (ξ : E))ᗮ) 1) :
    ((orthoSphereIncl ξ u : sphere (0 : E) 1) : E) = u.val := rfl

theorem inner_orthoSphereIncl_eq_zero (ξ : sphere (0 : E) 1)
    (u : sphere (0 : (ℝ ∙ (ξ : E))ᗮ) 1) : ⟪(orthoSphereIncl ξ u : E), (ξ : E)⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_left.mp u.val.property

theorem continuous_orthoSphereIncl (ξ : sphere (0 : E) 1) : Continuous (orthoSphereIncl ξ) :=
  (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

@[simp] theorem orthoSphereIncl_neg (ξ : sphere (0 : E) 1) (u : sphere (0 : (ℝ ∙ (ξ : E))ᗮ) 1) :
    orthoSphereIncl ξ (-u) = -orthoSphereIncl ξ u := Subtype.ext rfl
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- The spherical **Funk transform** $(F f)(\xi) = \int_{S((\mathbb{R}\cdot\xi)^\perp)} f(u)$. -/
def funkTransform (f : sphere (0 : E) 1 → ℝ) (ξ : sphere (0 : E) 1) : ℝ :=
  ∫ u : sphere (0 : (ℝ ∙ (ξ : E))ᗮ) 1,
    f (orthoSphereIncl ξ u) ∂(volume : Measure (ℝ ∙ (ξ : E))ᗮ).toSphere

/-- Definitional unfolding of `Convex.funkTransform`. -/
theorem funkTransform_def (f : sphere (0 : E) 1 → ℝ) (ξ : sphere (0 : E) 1) :
    funkTransform f ξ = ∫ u : sphere (0 : (ℝ ∙ (ξ : E))ᗮ) 1,
      f (orthoSphereIncl ξ u) ∂(volume : Measure (ℝ ∙ (ξ : E))ᗮ).toSphere := rfl

@[simp, grind =] theorem funkTransform_zero (ξ : sphere (0 : E) 1) :
    funkTransform (fun _ : sphere (0 : E) 1 ↦ (0 : ℝ)) ξ = 0 := by simp [funkTransform_def]

/-- Scalar homogeneity of `Convex.funkTransform`. -/
theorem funkTransform_const_mul (c : ℝ) (f : sphere (0 : E) 1 → ℝ) (ξ : sphere (0 : E) 1) :
    funkTransform (fun u ↦ c * f u) ξ = c * funkTransform f ξ := integral_const_mul c _

/-- Negation linearity of `Convex.funkTransform`. -/
theorem funkTransform_neg (f : sphere (0 : E) 1 → ℝ) (ξ : sphere (0 : E) 1) :
    funkTransform (fun u ↦ -f u) ξ = -funkTransform f ξ := integral_neg _

/-- Evaluation of `Convex.funkTransform` on a constant function. -/
theorem funkTransform_const (c : ℝ) (ξ : sphere (0 : E) 1) :
    funkTransform (fun _ ↦ c) ξ = (volume : Measure (ℝ ∙ (ξ : E))ᗮ).toSphere.real univ * c := by
  rw [funkTransform_def, integral_const, smul_eq_mul]

/-- Additivity of `Convex.funkTransform` on continuous sphere functions. -/
theorem funkTransform_add {f g : sphere (0 : E) 1 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (ξ : sphere (0 : E) 1) : funkTransform (fun u ↦ f u + g u) ξ =
      funkTransform f ξ + funkTransform g ξ :=
  integral_add (integrable_of_continuous_compact (hf.comp (continuous_orthoSphereIncl ξ)))
    (integrable_of_continuous_compact (hg.comp (continuous_orthoSphereIncl ξ)))

/-- Subtractivity of `Convex.funkTransform` on continuous sphere functions. -/
theorem funkTransform_sub {f g : sphere (0 : E) 1 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (ξ : sphere (0 : E) 1) : funkTransform (fun u ↦ f u - g u) ξ =
      funkTransform f ξ - funkTransform g ξ :=
  integral_sub (integrable_of_continuous_compact (hf.comp (continuous_orthoSphereIncl ξ)))
    (integrable_of_continuous_compact (hg.comp (continuous_orthoSphereIncl ξ)))

private def restrictOrtho (T : E ≃ₗᵢ[ℝ] E) (ξ : sphere (0 : E) 1) :
    (ℝ ∙ (ξ : E))ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ (T.unitSphereEquiv ξ : E))ᗮ :=
  { toFun := fun x ↦ ⟨T x.val, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr <| by
      rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, T.inner_map_map]
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp x.property⟩
    invFun := fun y ↦ ⟨T.symm y.val, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr <| by
      rw [← T.inner_map_map, T.apply_symm_apply]
      simpa [LinearIsometryEquiv.coe_unitSphereEquiv_apply] using
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property⟩
    map_add' := fun x y ↦ Subtype.ext (map_add T x.val y.val)
    map_smul' := fun c x ↦ Subtype.ext (map_smul T c x.val)
    left_inv := fun x ↦ Subtype.ext (T.symm_apply_apply x.val)
    right_inv := fun y ↦ Subtype.ext (T.apply_symm_apply y.val), norm_map' :=
        fun x ↦ T.norm_map x.val }

private lemma integral_toSphere_linearIsometryEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    (e : E₁ ≃ₗᵢ[ℝ] E₂) (g : sphere (0 : E₂) 1 → ℝ) :
    ∫ u : sphere (0 : E₁) 1, g (e.unitSphereEquiv u) ∂(volume : Measure E₁).toSphere =
      ∫ v : sphere (0 : E₂) 1, g v ∂(volume : Measure E₂).toSphere := by
  rw [← show (volume : Measure E₁).toSphere.map e.unitSphereEquiv =
      (volume : Measure E₂).toSphere by
    rw [show (e.unitSphereEquiv : _ → _) = Subtype.map e (fun x hx ↦ by simpa using hx) from
      funext fun _ ↦ Subtype.ext (by simp), e.map_toSphere _, e.measurePreserving.map_eq]]
  exact ((show MeasurableEmbedding e.unitSphereEquiv by
    rw [show e.unitSphereEquiv = (e.unitSphereIsometryEquiv.toHomeomorph : _ → _) from
      funext fun _ ↦ Subtype.ext (by simp)]
    exact e.unitSphereIsometryEquiv.toHomeomorph.measurableEmbedding).integral_map g).symm

/-- Orthogonal equivariance of `Convex.funkTransform`: $(F (f \circ T))(\xi) = (F f)(T\xi)$. -/
theorem funkTransform_comp_linearIsometryEquiv (T : E ≃ₗᵢ[ℝ] E)
    (f : sphere (0 : E) 1 → ℝ) (ξ : sphere (0 : E) 1) :
    funkTransform (fun u ↦ f (T.unitSphereEquiv u)) ξ =
      funkTransform f (T.unitSphereEquiv ξ) := by
  rw [funkTransform_def, funkTransform_def]
  simp_rw [show ∀ u : sphere (0 : (ℝ ∙ (ξ : E))ᗮ) 1, T.unitSphereEquiv (orthoSphereIncl ξ u) =
      orthoSphereIncl (T.unitSphereEquiv ξ) ((restrictOrtho T ξ).unitSphereEquiv u) from fun _ ↦
    Subtype.ext (by simp only [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
      coe_orthoSphereIncl]; rfl)]
  exact integral_toSphere_linearIsometryEquiv (restrictOrtho T ξ)
    (fun v ↦ f (orthoSphereIncl (T.unitSphereEquiv ξ) v))

/-- Invariance of `funkTransform` under linear isometries fixing `ξ`. -/
theorem funkTransform_comp_linearIsometryEquiv_of_fix {T : E ≃ₗᵢ[ℝ] E}
    {ξ : sphere (0 : E) 1} (hfix : T (ξ : E) = (ξ : E)) (f : sphere (0 : E) 1 → ℝ) :
    funkTransform (fun u ↦ f (T.unitSphereEquiv u)) ξ = funkTransform f ξ := by
  rw [funkTransform_comp_linearIsometryEquiv]; congr 1; exact Subtype.ext (by simpa using hfix)

/-- `funkTransform f` is even on the sphere: $(F f)(-\xi) = (F f)(\xi)$. -/
theorem funkTransform_neg_dir (f : sphere (0 : E) 1 → ℝ) (ξ : sphere (0 : E) 1) :
    funkTransform f (-ξ) = funkTransform f ξ := by
  have hsub (x : E) : x ∈ (ℝ ∙ (-ξ : sphere (0 : E) 1).val)ᗮ ↔ x ∈ (ℝ ∙ (ξ : E))ᗮ := by
    have hξ : ((-ξ : sphere (0 : E) 1) : E) = -(ξ : E) := rfl
    simp [Submodule.mem_orthogonal_singleton_iff_inner_left, hξ, inner_neg_right]
  let e : (ℝ ∙ (-ξ : sphere (0 : E) 1).val)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ (ξ : E))ᗮ :=
    { toFun := fun x ↦ ⟨x.val, (hsub x.val).mp x.property⟩, invFun :=
        fun y ↦ ⟨y.val, (hsub y.val).mpr y.property⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, norm_map' := fun _ ↦ rfl }
  rw [funkTransform_def, funkTransform_def]
  simp_rw [show ∀ u : sphere (0 : (ℝ ∙ (-ξ : sphere (0 : E) 1).val)ᗮ) 1,
      orthoSphereIncl (-ξ) u = orthoSphereIncl ξ (e.unitSphereEquiv u) from fun _ ↦ Subtype.ext
    (by simp only [coe_orthoSphereIncl, LinearIsometryEquiv.coe_unitSphereEquiv_apply]; rfl)]
  exact integral_toSphere_linearIsometryEquiv e (fun v ↦ f (orthoSphereIncl ξ v))

/-- `funkTransform` is invariant under precomposition with the antipodal map $u \mapsto -u$. -/
@[simp] theorem funkTransform_comp_neg (f : sphere (0 : E) 1 → ℝ) (ξ : sphere (0 : E) 1) :
    funkTransform (fun u ↦ f (-u)) ξ = funkTransform f ξ := by
  have h := funkTransform_comp_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ (E := E)) f ξ
  simp_rw [show ∀ u : sphere (0 : E) 1, (LinearIsometryEquiv.neg ℝ (E := E)).unitSphereEquiv u =
    -u from fun _ ↦ Subtype.ext (by simp)] at h
  exact h.trans (funkTransform_neg_dir f ξ)

/-- Every odd function on $\mathbb{S}_E$ lies in the kernel of `Convex.funkTransform`. -/
theorem funkTransform_eq_zero_of_odd {f : sphere (0 : E) 1 → ℝ}
    (hodd : ∀ u, f (-u) = -f u) (ξ : sphere (0 : E) 1) : funkTransform f ξ = 0 := by
  have h1 := funkTransform_comp_neg f ξ
  rw [show (fun u ↦ f (-u)) = fun u ↦ -f u from funext hodd, funkTransform_neg] at h1; linarith

/-- Monotonicity of `funkTransform` under rotated pointwise inequality on the equator. -/
theorem funkTransform_le_of_exists_subspaceRotation_le {f g : sphere (0 : E) 1 → ℝ}
    (hf : Continuous f) (hg : Continuous g) {ξ : sphere (0 : E) 1}
    (hrot : ∃ φ : E ≃ₗᵢ[ℝ] E, φ ξ.val = ξ.val ∧ ∀ u : sphere (0 : E) 1, ⟪u.val, ξ.val⟫_ℝ = 0 →
      f (φ.unitSphereEquiv u) ≤ g u) : funkTransform f ξ ≤ funkTransform g ξ := by
  obtain ⟨φ, hfix, hle⟩ := hrot
  rw [← funkTransform_comp_linearIsometryEquiv_of_fix hfix f, funkTransform_def, funkTransform_def]
  exact integral_mono (integrable_of_continuous_compact
    ((hf.comp φ.isometry_unitSphereEquiv.continuous).comp (continuous_orthoSphereIncl ξ)))
    (integrable_of_continuous_compact (hg.comp (continuous_orthoSphereIncl ξ)))
    fun u ↦ hle (orthoSphereIncl ξ u) (inner_orthoSphereIncl_eq_zero ξ u)
end FunkTransformBasic

section OrthogonalGroupFubini
private lemma orthogonalGroupMeasure_real_univ_ne_zero (n : ℕ) :
    (orthogonalGroupMeasure n).real univ ≠ 0 :=
  orthogonalGroupVolume_def n ▸ (orthogonalGroupVolume_pos n).ne'

private lemma isMulRightInvariant_orthogonalGroupMeasure (n : ℕ) :
    (orthogonalGroupMeasure n).IsMulRightInvariant := ⟨fun h ↦ by
  set μ := orthogonalGroupMeasure n; set ν := μ.map (· * h)
  have : ν.IsMulLeftInvariant := ⟨fun g ↦ by
    dsimp only [ν]; rw [Measure.map_map (by fun_prop) (by fun_prop),
      show (g * ·) ∘ (· * h) = (· * h) ∘ (g * ·) by ext x; simp [mul_assoc],
      ← Measure.map_map (by fun_prop) (by fun_prop), map_mul_left_eq_self]⟩
  have hsmul := Measure.isMulInvariant_eq_smul_of_compactSpace ν μ
  have hEq : μ univ = (Measure.haarScalarFactor ν μ : ℝ≥0∞) * μ univ := by
    have h1 := congrArg (fun m : Measure _ ↦ m univ) hsmul
    rw [Measure.map_apply (by fun_prop : Measurable (· * h)) .univ, preimage_univ, smul_apply,
      ENNReal.smul_def, smul_eq_mul] at h1; exact h1
  have hfac : Measure.haarScalarFactor ν μ = 1 := ENNReal.coe_eq_one.mp <|
    (ENNReal.mul_left_inj (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ))
      (measure_ne_top μ univ)).mp (by rw [one_mul]; exact hEq.symm)
  rw [hsmul, hfac, one_smul]⟩

private def lastPole (m : ℕ) : SFin (m + 1) := ⟨EuclideanSpace.single (Fin.last m) 1, by simp⟩

private def embedCastSuccOrth (m : ℕ) : EFin m ≃ₗᵢ[ℝ] (ℝ ∙ (lastPole m : EFin (m + 1)))ᗮ where
  toFun v := ⟨(EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.snoc (fun i ↦ v i) 0),
    Submodule.mem_orthogonal_singleton_iff_inner_left.mpr <| by
      change ⟪_, EuclideanSpace.single (Fin.last m) (1 : ℝ)⟫_ℝ = 0
      rw [EuclideanSpace.inner_single_right]; simp [EuclideanSpace.equiv]⟩
  invFun w := (EuclideanSpace.equiv (Fin m) ℝ).symm (fun i ↦ (w : EFin (m + 1)) i.castSucc)
  map_add' _ _ := Subtype.ext <| by
    ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [EuclideanSpace.equiv]
  map_smul' _ _ := Subtype.ext <| by
    ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [EuclideanSpace.equiv]
  left_inv _ := by ext i; simp [EuclideanSpace.equiv]
  right_inv w := Subtype.ext <| by
    ext i; refine Fin.lastCases ?_ (fun _ ↦ by simp [EuclideanSpace.equiv]) i
    have h := Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.property
    simpa [lastPole, EuclideanSpace.inner_single_right, EuclideanSpace.equiv] using h.symm
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Submodule.norm_coe,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp [EuclideanSpace.equiv]

private def embedCastSuccSphere (m : ℕ) (v : SFin m) : SFin (m + 1) :=
  orthoSphereIncl (lastPole m) ((embedCastSuccOrth m).unitSphereEquiv v)

private lemma coe_embedCastSuccSphere_castSucc (m : ℕ) (v : SFin m) (i : Fin m) :
    (embedCastSuccSphere m v : EFin (m + 1)) i.castSucc = (v : EFin m) i := by
  simp [embedCastSuccSphere, embedCastSuccOrth, EuclideanSpace.equiv]

private lemma coe_embedCastSuccSphere_last (m : ℕ) (v : SFin m) :
    (embedCastSuccSphere m v : EFin (m + 1)) (Fin.last m) = 0 := by
  simp [embedCastSuccSphere, embedCastSuccOrth, EuclideanSpace.equiv]

private lemma continuous_embedCastSuccSphere (m : ℕ) : Continuous (embedCastSuccSphere m) :=
  (continuous_orthoSphereIncl (lastPole m)).comp
    (embedCastSuccOrth m).isometry_unitSphereEquiv.continuous

private lemma continuous_orthoAction (m : ℕ) :
    Continuous (fun p : OFin m × SFin m ↦ (toLIE p.1).unitSphereEquiv p.2) := by
  refine Continuous.subtype_mk (((PiLp.continuous_toLp 2 _).comp
    ((continuous_subtypeVal.comp continuous_fst).matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp
      (continuous_subtypeVal.comp continuous_snd)))).congr fun p ↦ ?_) _
  change WithLp.toLp 2 ((p.1 : Matrix (Fin m) (Fin m) ℝ).mulVec (WithLp.ofLp p.2.val)) = _
  simp [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]

private lemma continuous_orthoAction_right (m : ℕ) (u : SFin m) :
    Continuous (fun g : OFin m ↦ (toLIE g).unitSphereEquiv u) :=
  (continuous_orthoAction m).comp (continuous_id.prodMk continuous_const)

private lemma funkTransform_orthogonalGroupLastColumn (m : ℕ) (f : SFin (m + 1) → ℝ)
    (g : OFin (m + 1)) : funkTransform f (orthogonalGroupLastColumn m g) =
      ∫ v : SFin m, f ((toLIE g).unitSphereEquiv (embedCastSuccSphere m v)) ∂σFin m := by
  rw [show orthogonalGroupLastColumn m g = (toLIE g).unitSphereEquiv (lastPole m) from
      Subtype.ext (by simp [lastPole]),
    ← funkTransform_comp_linearIsometryEquiv (toLIE g) f (lastPole m), funkTransform_def]
  exact (integral_toSphere_linearIsometryEquiv (embedCastSuccOrth m) _).symm

/-- For every continuous $f : S^{n-1} \to \mathbb{R}$, `Convex.funkTransform f` is continuous. -/
theorem continuous_funkTransform {n : ℕ} {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf : Continuous f) : Continuous (funkTransform f) := by
  cases n with
  | zero => have := isEmpty_sphere_fin_zero; exact continuous_of_discreteTopology
  | succ m =>
    have := firstCountable_orthogonalGroup (m + 1)
    have hq := (continuous_orthogonalGroupLastColumn m).isClosedMap.isQuotientMap
      (continuous_orthogonalGroupLastColumn m) (orthogonalGroupLastColumn_surjective m)
    rw [hq.continuous_iff, show funkTransform f ∘ orthogonalGroupLastColumn m =
        fun g ↦ ∫ v : SFin m, f ((toLIE g).unitSphereEquiv (embedCastSuccSphere m v)) ∂σFin m from
      funext (funkTransform_orthogonalGroupLastColumn m f)]
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    exact continuous_integral_param (fun _ ↦ hf.comp (continuous_orthoAction_right (m + 1) _))
      (fun _ ↦ hf.comp ((continuous_orthoAction (m + 1)).comp
        (continuous_const.prodMk (continuous_embedCastSuccSphere m))))
      (fun _ _ ↦ (hC _ (mem_univ _)).trans (le_max_left C 0))

/-- The total spherical surface area of $S^{k-1} \subset \mathbb{R}^k$ is positive for $k \ge 1$. -/
theorem toSphere_volume_real_univ_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere.real univ := by
  have : NeZero k := ⟨by omega⟩; have := nontrivial_euclideanSpace_fin (n := k)
  exact ENNReal.toReal_pos_iff.mpr
    ⟨Measure.measure_univ_pos.mpr (Measure.toSphere_ne_zero _), measure_lt_top _ _⟩

private lemma map_orthogonalGroupMeasure_apply_sphere (m : ℕ) (u : SFin (m + 1)) :
    (orthogonalGroupMeasure (m + 1)).map (fun g ↦ (toLIE g).unitSphereEquiv u) =
      orthogonalGroupMeasure m univ • σFin (m + 1) := by
  obtain ⟨h, hh⟩ := orthogonalGroupLastColumn_surjective m u
  have hcomp : (fun g : OFin (m + 1) ↦ (toLIE g).unitSphereEquiv u) =
      orthogonalGroupLastColumn m ∘ (· * h) := funext fun g ↦ Subtype.ext <| by
    simp only [Function.comp_apply, LinearIsometryEquiv.coe_unitSphereEquiv_apply,
      coe_orthogonalGroupLastColumn, Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply]
    congr 1; exact (congrArg Subtype.val hh).symm.trans (coe_orthogonalGroupLastColumn m h)
  have := isMulRightInvariant_orthogonalGroupMeasure (m + 1)
  rw [hcomp, ← Measure.map_map (continuous_orthogonalGroupLastColumn m).measurable
    (by fun_prop : Measurable (· * h)), map_mul_right_eq_self (orthogonalGroupMeasure (m + 1)) h,
    map_orthogonalGroupLastColumn_orthogonalGroupMeasure m]

/-- Equator averaging identity: $\int (F f) = |S^{n-2}| \int f$. -/
theorem integral_funkTransform_eq_const_mul_integral_toSphere {n : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hf : Continuous f) :
    ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, funkTransform f ξ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      (volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))).toSphere.real univ *
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f u
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  cases n with
  | zero => have := isEmpty_sphere_fin_zero; simp [integral_of_isEmpty]
  | succ m =>
    refine mul_left_cancel₀ (orthogonalGroupMeasure_real_univ_ne_zero m) ?_
    have hlhs : ∫ g : OFin (m + 1), funkTransform f (orthogonalGroupLastColumn m g)
        ∂orthogonalGroupMeasure (m + 1) = (orthogonalGroupMeasure m).real univ *
        ∫ ξ : SFin (m + 1), funkTransform f ξ ∂σFin (m + 1) := by
      rw [← integral_map (continuous_orthogonalGroupLastColumn m).measurable.aemeasurable
          (continuous_funkTransform hf).aestronglyMeasurable,
        map_orthogonalGroupLastColumn_orthogonalGroupMeasure m, integral_smul_measure]; rfl
    have hinner (v : SFin m) : ∫ g : OFin (m + 1),
        f ((toLIE g).unitSphereEquiv (embedCastSuccSphere m v)) ∂orthogonalGroupMeasure (m + 1) =
        (orthogonalGroupMeasure m).real univ * ∫ u : SFin (m + 1), f u ∂σFin (m + 1) := by
      rw [← integral_map (continuous_orthoAction_right (m + 1) _).measurable.aemeasurable
          hf.aestronglyMeasurable,
        map_orthogonalGroupMeasure_apply_sphere m (embedCastSuccSphere m v),
        integral_smul_measure]; rfl
    rw [← hlhs]; simp_rw [funkTransform_orthogonalGroupLastColumn m f]
    rw [integral_integral_swap (show Integrable (Function.uncurry fun (g : OFin (m + 1))
        (v : SFin m) ↦ f ((toLIE g).unitSphereEquiv (embedCastSuccSphere m v)))
        ((orthogonalGroupMeasure (m + 1)).prod (σFin m)) from
      integrable_of_continuous_compact (hf.comp ((continuous_orthoAction (m + 1)).comp
        (continuous_fst.prodMk ((continuous_embedCastSuccSphere m).comp continuous_snd)))))]
    simp_rw [hinner, integral_const, smul_eq_mul]; ring
end OrthogonalGroupFubini
section ComparisonAndRigidity
variable {n : ℕ} {f g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
  (hf : Continuous f) (hg : Continuous g)
  (hrot : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    ∃ φ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      φ ξ.val = ξ.val ∧ ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ⟪u.val, ξ.val⟫_ℝ = 0 → f (φ.unitSphereEquiv u) ≤ g u)
include hf hg hrot
/-- Sphere integral comparison under hyperplane rotations ($n \ge 2$). -/
theorem integral_toSphere_le_of_forall_exists_subspaceRotation_le (hn : 2 ≤ n) :
    ∫ u, f u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ≤
      ∫ u, g u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have hI : ∫ ξ, funkTransform f ξ ∂σFin n ≤ ∫ ξ, funkTransform g ξ ∂σFin n :=
    integral_mono (integrable_of_continuous_compact (continuous_funkTransform hf))
      (integrable_of_continuous_compact (continuous_funkTransform hg))
      fun ξ ↦ funkTransform_le_of_exists_subspaceRotation_le hf hg (hrot ξ)
  rw [integral_funkTransform_eq_const_mul_integral_toSphere hf,
    integral_funkTransform_eq_const_mul_integral_toSphere hg] at hI
  exact le_of_mul_le_mul_left hI (toSphere_volume_real_univ_pos (k := n - 1) (by omega))

/-- Equal sphere integrals force equal Funk transforms under hyperplane-rotation dominance. -/
theorem funkTransform_eq_of_integral_toSphere_eq
    (heq : ∫ u, f u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∫ u, g u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :
    ∀ ξ, funkTransform f ξ = funkTransform g ξ :=
  eq_of_continuous_of_le_of_integral_toSphere_eq (continuous_funkTransform hf)
    (continuous_funkTransform hg) (fun ξ ↦ funkTransform_le_of_exists_subspaceRotation_le hf hg
      (hrot ξ)) (by rw [integral_funkTransform_eq_const_mul_integral_toSphere hf,
        integral_funkTransform_eq_const_mul_integral_toSphere hg, heq])

/-- Rigidity on orthogonal equators: equal sphere integrals and hyperplane-rotation dominance force
$f(\varphi(u)) = g(u)$ on every orthogonal equator $S^{n-1} \cap \xi^\perp$. -/
theorem eq_on_orthogonal_sphere_of_integral_toSphere_eq
    (heq : ∫ u, f u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∫ u, g u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (φ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (hfix : φ ξ.val = ξ.val)
    (hle : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ⟪u.val, ξ.val⟫_ℝ = 0 → f (φ.unitSphereEquiv u) ≤ g u) :
    ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ⟪u.val, ξ.val⟫_ℝ = 0 → f (φ.unitSphereEquiv u) = g u := fun u hu ↦ by
  have hF := funkTransform_eq_of_integral_toSphere_eq hf hg hrot heq ξ
  rw [← funkTransform_comp_linearIsometryEquiv_of_fix hfix f, funkTransform_def,
    funkTransform_def] at hF
  exact eq_of_continuous_of_le_of_integral_toSphere_eq
    ((hf.comp φ.isometry_unitSphereEquiv.continuous).comp (continuous_orthoSphereIncl ξ))
    (hg.comp (continuous_orthoSphereIncl ξ))
    (fun w ↦ hle (orthoSphereIncl ξ w) (inner_orthoSphereIncl_eq_zero ξ w)) hF
    ⟨⟨u.val, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hu⟩,
      by rw [mem_sphere_zero_iff_norm]; exact norm_eq_of_mem_sphere u⟩
end ComparisonAndRigidity
/-- Star-body volume comparison under hyperplane rotations ($n \ge 2$). -/
theorem volume_real_le_of_forall_exists_subspaceRotation_radialFun_le {n : ℕ} (hn : 2 ≤ n)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hK : IsStarBody K) (hL : IsStarBody L)
    (hrot : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∃ φ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
        φ ξ.val = ξ.val ∧ ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ⟪u.val, ξ.val⟫_ℝ = 0 → radialFun K (φ u.val) ≤ radialFun L u.val) :
    volume.real K ≤ volume.real L := by
  have : NeZero n := ⟨by omega⟩
  rw [volume_real_starBody_eq_one_div_mul_integral_radialFun_pow hK.isCompact hK.starConvex,
    volume_real_starBody_eq_one_div_mul_integral_radialFun_pow hL.isCompact hL.starConvex]
  refine mul_le_mul_of_nonneg_left (integral_toSphere_le_of_forall_exists_subspaceRotation_le
    (hK.continuous_radialFun.pow n) (hL.continuous_radialFun.pow n) (fun ξ ↦ ?_) hn) (by positivity)
  obtain ⟨φ, hfix, hle⟩ := hrot ξ
  exact ⟨φ, hfix, fun u hu ↦ pow_le_pow_left₀ (radialFun_nonneg K _) (by simpa using hle u hu) n⟩

/-! ### Section 3: Even-function Funk injectivity and quadratic-moment bonus -/
section FunkInjectivityFinTwo
private lemma integral_toSphere_real (g : sphere (0 : ℝ) 1 → ℝ) :
    ∫ u : sphere (0 : ℝ) 1, g u ∂(volume : Measure ℝ).toSphere =
      g ⟨1, by simp⟩ + g ⟨-1, by simp⟩ := by
  set p₁ : sphere (0 : ℝ) 1 := ⟨1, by simp⟩; set p₂ : sphere (0 : ℝ) 1 := ⟨-1, by simp⟩
  have hne : p₁ ≠ p₂ := fun h ↦ by have := congrArg Subtype.val h; norm_num [p₁, p₂] at this
  have huniv : (univ : Set (sphere (0 : ℝ) 1)) = {p₁} ∪ {p₂} := Set.ext fun u ↦ by
    simp only [mem_univ, mem_union, mem_singleton_iff, true_iff, Subtype.ext_iff]
    exact abs_eq zero_le_one |>.mp (by rw [← Real.norm_eq_abs]; exact norm_eq_of_mem_sphere u)
  have hvol₁ : (volume : Measure ℝ).toSphere {p₁} = 1 := by
    rw [Measure.toSphere_apply' volume (measurableSet_singleton p₁), Module.finrank_self,
      Nat.cast_one, one_mul, show Ioo (0 : ℝ) 1 • (Subtype.val '' ({p₁} : Set _)) = Ioo 0 1 by
        ext x; simp [p₁], Real.volume_Ioo]; norm_num
  have hvol₂ : (volume : Measure ℝ).toSphere {p₂} = 1 := by
    rw [Measure.toSphere_apply' volume (measurableSet_singleton p₂), Module.finrank_self,
      Nat.cast_one, one_mul, show Ioo (0 : ℝ) 1 • (Subtype.val '' ({p₂} : Set _)) = Ioo (-1) 0 by
        ext x; rw [image_singleton]
        refine ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ?_, fun ⟨h0, h1⟩ ↦
          ⟨-x, ⟨by linarith, by linarith⟩, -1, rfl, by change (-x) * (-1) = x; ring⟩⟩
        rw [mem_singleton_iff.mp hb] at h; change a * (-1) = x at h
        exact ⟨by linarith [ha.2], by linarith [ha.1]⟩, Real.volume_Ioo]; norm_num
  rw [← setIntegral_univ, huniv, setIntegral_union (disjoint_singleton.mpr hne)
    (measurableSet_singleton p₂) (integrableOn_singleton eNorm_lt_top.ne)
    (integrableOn_singleton eNorm_lt_top.ne)]; simp [hvol₁, hvol₂]

/-- Exact formula for `funkTransform` on $S^1$: if $u \perp \xi$, $(F f)(\xi) = f(u) + f(-u)$. -/
theorem funkTransform_fin_two_eq_add_neg (f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ)
    {ξ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1} (horth : ⟪u.val, ξ.val⟫_ℝ = 0) :
    funkTransform f ξ = f u + f (-u) := by
  let uW : (ℝ ∙ (ξ : EFin 2))ᗮ :=
      ⟨u.val, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr horth⟩
  have huW : ‖uW‖ = 1 := norm_eq_of_mem_sphere u
  let e : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ (ξ : EFin 2))ᗮ := (LinearIsometryEquiv.toSpanUnitSingleton uW huW).trans
    (LinearIsometryEquiv.ofTop _ _ (Submodule.eq_top_of_finrank_eq <| by
      rw [finrank_ortho_sphere (n := 1) ξ]
      exact finrank_span_singleton (by intro h; simp [h] at huW)))
  rw [funkTransform_def, ← integral_toSphere_linearIsometryEquiv e _, integral_toSphere_real]
  congr 1 <;> exact congrArg f (Subtype.ext (by simp [e, uW]))

private def rot90FinTwo (u : SFin 2) : SFin 2 :=
  ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(u.val 1), u.val 0], by
    have hun := congrArg (· ^ 2) (norm_eq_of_mem_sphere u)
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_pow] at hun
    simp only [Real.norm_eq_abs, sq_abs, EuclideanSpace.equiv] at hun ⊢
    change (-u.val 1) ^ 2 + (u.val 0) ^ 2 = 1; linarith⟩

private lemma inner_rot90FinTwo (u : SFin 2) : ⟪u.val, (rot90FinTwo u).val⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [rot90FinTwo, EuclideanSpace.equiv]; ring

/-- Even-function Funk injectivity on $S^1$ (without continuity). -/
theorem eq_zero_of_even_of_funkTransform_eq_zero_fin_two
    {f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ}
    (heven : ∀ u, f (-u) = f u) (hfunk : ∀ ξ, funkTransform f ξ = 0) : ∀ u, f u = 0 := fun u ↦ by
  have h := funkTransform_fin_two_eq_add_neg f (inner_rot90FinTwo u)
  rw [hfunk _, heven u] at h; linarith
end FunkInjectivityFinTwo
section FunkInjectivityGeneral
private def clampUnit (z : ℝ) : ℝ := max (-1) (min 1 z)

private lemma clampUnit_mem_Icc (z : ℝ) : clampUnit z ∈ Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clampUnit_eq_of_mem_Icc {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) : clampUnit z = z := by
  dsimp [clampUnit]; rw [min_eq_right hz.2, max_eq_right hz.1]

private lemma clampUnit_neg (z : ℝ) : clampUnit (-z) = -clampUnit z := by
  dsimp [clampUnit]; simp only [max_def, min_def]; split_ifs <;> linarith

private def ringPoint (m : ℕ) (z : ℝ) (v : SFin m) : SFin (m + 1) :=
  ⟨Real.sqrt (1 - (clampUnit z) ^ 2) • (embedCastSuccSphere m v : EFin (m + 1)) +
    clampUnit z • (lastPole m : EFin (m + 1)), mem_sphere_zero_iff_norm.mpr <| by
    have hz := clampUnit_mem_Icc z
    exact norm_smul_add_smul_eq_one (norm_eq_of_mem_sphere _) (norm_eq_of_mem_sphere _)
      (inner_orthoSphereIncl_eq_zero (lastPole m) ((embedCastSuccOrth m).unitSphereEquiv v))
      (by rw [Real.sq_sqrt (by nlinarith [hz.1, hz.2])]; ring)⟩

private lemma ringPoint_one (m : ℕ) (v : SFin m) : ringPoint m 1 v = lastPole m :=
  Subtype.ext (by simp [ringPoint, clampUnit_eq_of_mem_Icc ⟨by norm_num, le_rfl⟩])

private lemma ringPoint_neg (m : ℕ) (z : ℝ) (v : SFin m) :
    ringPoint m (-z) (-v) = -ringPoint m z v := Subtype.ext <| by
  have hneg : (embedCastSuccSphere m (-v) : EFin (m + 1)) = -(embedCastSuccSphere m v).val := by
    ext i; exact Fin.lastCases (by simp [coe_embedCastSuccSphere_last])
      (fun _ ↦ by simp [coe_embedCastSuccSphere_castSucc]) i
  change _ = -(ringPoint m z v).val
  simp only [ringPoint, clampUnit_neg, neg_sq, hneg, smul_neg, neg_smul, neg_add]

private lemma continuous_ringPoint_left (m : ℕ) (v : SFin m) :
    Continuous (fun z : ℝ ↦ ringPoint m z v) := by
  have hc : Continuous clampUnit := continuous_const.max (continuous_const.min continuous_id)
  exact Continuous.subtype_mk (((Real.continuous_sqrt.comp (continuous_const.sub (hc.pow 2))).smul
    continuous_const).add (hc.smul continuous_const)) _

private lemma continuous_ringPoint_right (m : ℕ) (z : ℝ) :
    Continuous (fun v : SFin m ↦ ringPoint m z v) :=
  Continuous.subtype_mk (((continuous_const (y := Real.sqrt (1 - (clampUnit z) ^ 2))).smul
    (continuous_subtypeVal.comp (continuous_embedCastSuccSphere m))).add continuous_const) _

private lemma blockSucc_apply_castSucc (m : ℕ) (k : OFin m) (u : EFin (m + 1)) (i : Fin m) :
    (toLIE (orthogonalBlockSucc ℝ m k) u) i.castSucc =
      (toLIE k ((EuclideanSpace.equiv (Fin m) ℝ).symm (fun j ↦ u j.castSucc))) i := by
  simp only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, coe_orthogonalBlockSucc,
    WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
    Matrix.blockSucc_castSucc_castSucc, Matrix.blockSucc_castSucc_last, zero_mul, add_zero,
    EuclideanSpace.equiv]; rfl

private lemma blockSucc_apply_last (m : ℕ) (k : OFin m) (u : EFin (m + 1)) :
    (toLIE (orthogonalBlockSucc ℝ m k) u) (Fin.last m) = u (Fin.last m) := by
  simp only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, coe_orthogonalBlockSucc,
    WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
    Matrix.blockSucc_last_castSucc, Matrix.blockSucc_last_last, zero_mul, one_mul,
    Finset.sum_const_zero, zero_add]

private lemma integral_orthogonalBlockSucc_eq_zonal {m : ℕ} (hm : 1 ≤ m) {f : SFin (m + 1) → ℝ}
    (hf : Continuous f) (u : SFin (m + 1)) :
    ∫ k : OFin m, f ((toLIE (orthogonalBlockSucc ℝ m k)).unitSphereEquiv u)
        ∂orthogonalGroupMeasure m = (orthogonalGroupMeasure m).real univ *
      ∫ v : SFin m, f (ringPoint m ((u : EFin (m + 1)) (Fin.last m)) v)
        ∂uniformSphereMeasure (EFin m) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have : NeZero (d + 1) := ⟨Nat.succ_ne_zero d⟩; have := nontrivial_euclideanSpace_fin (n := d + 1)
  set z : ℝ := u.val (Fin.last (d + 1))
  set w : EFin (d + 1) := (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm (fun j ↦ u.val j.castSucc)
  have hnorm_sq : ‖w‖ ^ 2 + z ^ 2 = 1 := by
    have hun := congrArg (· ^ 2) (norm_eq_of_mem_sphere u)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, one_pow] at hun
    rw [EuclideanSpace.norm_sq_eq]; simpa [w, z, EuclideanSpace.equiv, sq_abs] using hun
  have hz_mem : z ∈ Icc (-1 : ℝ) 1 := abs_le.mp <| by
    rw [← sq_le_sq₀ (abs_nonneg z) zero_le_one, sq_abs, one_pow]; linarith [sq_nonneg ‖w‖]
  have hr : ‖w‖ = Real.sqrt (1 - (clampUnit z) ^ 2) := by
    rw [clampUnit_eq_of_mem_Icc hz_mem, eq_comm,
      Real.sqrt_eq_iff_eq_sq (by linarith [sq_nonneg ‖w‖]) (norm_nonneg _)]; linarith
  let v₀ : SFin (d + 1) := if hw : w = 0 then lastPole d else
    ⟨‖w‖⁻¹ • w, by rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_pos_iff.mpr hw).ne']⟩
  have hkw : w = ‖w‖ • v₀.val := by by_cases hw : w = 0 <;> simp [v₀, hw, smul_smul]
  have hact (k : OFin (d + 1)) : (toLIE (orthogonalBlockSucc ℝ (d + 1) k)).unitSphereEquiv u =
      ringPoint (d + 1) z ((toLIE k).unitSphereEquiv v₀) := Subtype.ext <| by
    rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply]; ext i
    refine Fin.lastCases (by rw [blockSucc_apply_last]; simp [ringPoint,
      coe_embedCastSuccSphere_last, lastPole, clampUnit_eq_of_mem_Icc hz_mem, z]) (fun j ↦ ?_) i
    rw [blockSucc_apply_castSucc]; change (toLIE k w) j = _
    conv_lhs => rw [hkw, map_smul, PiLp.smul_apply, smul_eq_mul]
    simp only [ringPoint, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      coe_embedCastSuccSphere_castSucc, lastPole, PiLp.single_apply, Fin.castSucc_ne_last,
      ↓reduceIte, mul_zero, add_zero, ← hr, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
  have hcr : Continuous (fun v : SFin (d + 1) ↦ f (ringPoint (d + 1) z v)) :=
    hf.comp (continuous_ringPoint_right (d + 1) z)
  set σ := σFin (d + 1); simp_rw [hact]
  rw [← integral_map (continuous_orthoAction_right (d + 1) v₀).measurable.aemeasurable
      hcr.aestronglyMeasurable,
    map_orthogonalGroupMeasure_apply_sphere d v₀, integral_smul_measure, smul_eq_mul,
    uniformSphereMeasure_def, integral_smul_measure, smul_eq_mul, Measure.real,
    orthogonalGroupMeasure_univ_succ d, ENNReal.toReal_mul, ENNReal.toReal_inv]
  have hσ : (σ univ).toReal * (σ univ).toReal⁻¹ = 1 :=
    mul_inv_cancel₀ (toSphere_volume_real_univ_pos (k := d + 1) (by omega)).ne'
  linear_combination -((orthogonalGroupMeasure d univ).toReal *
    ∫ v : SFin (d + 1), f (ringPoint (d + 1) z v) ∂σ) * hσ

private lemma integral_Ioo_beta_change_of_vars {n : ℕ} (hn : 3 ≤ n) {q : ℝ} (hq : 0 < q)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hψ_even : ∀ t, ψ (-t) = ψ t)
    (h0 : ∫ x : ℝ, ψ (q * (-1 + 2 * x))
        ∂betaMeasure (((n : ℝ) - 2) / 2) (((n : ℝ) - 2) / 2) = 0) :
    ∫ τ in (0 : ℝ)..q, ψ τ * (q ^ 2 - τ ^ 2) ^ (((n : ℝ) - 4) / 2) = 0 := by
  set a : ℝ := ((n : ℝ) - 2) / 2; set g : ℝ → ℝ := fun τ ↦ ψ τ * (q ^ 2 - τ ^ 2) ^ (a - 1)
  have ha : 0 < a := by have : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; dsimp [a]; linarith
  rw [integral_betaMeasure_eq_one_div_beta_smul ha ha, smul_eq_mul] at h0
  have hIoo : ∫ x in Ioo (0 : ℝ) 1, (x ^ (a - 1) * (1 - x) ^ (a - 1)) * ψ (q * (-1 + 2 * x)) = 0 :=
    have := beta_pos ha ha
    by simpa only [smul_eq_mul] using (mul_eq_zero.mp h0).resolve_left (by positivity)
  have hsub (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : (x ^ (a - 1) * (1 - x) ^ (a - 1)) *
      ψ (q * (-1 + 2 * x)) = (4 * q ^ 2) ^ (1 - a) * g (2 * q * x + -q) := by
    have h4q : 0 < 4 * q ^ 2 := by positivity
    have hpow : (4 * q ^ 2) ^ (1 - a) * (4 * q ^ 2) ^ (a - 1) = 1 := by
      rw [← Real.rpow_add h4q]; norm_num
    dsimp only [g]; rw [show q * (-1 + 2 * x) = 2 * q * x + -q by ring,
      show q ^ 2 - (2 * q * x + -q) ^ 2 = (4 * q ^ 2) * (x * (1 - x)) by ring,
      Real.mul_rpow h4q.le (mul_pos hx.1 (sub_pos.mpr hx.2)).le,
      Real.mul_rpow hx.1.le (sub_pos.mpr hx.2).le]
    linear_combination -((x ^ (a - 1) * (1 - x) ^ (a - 1)) * ψ (2 * q * x + -q)) * hpow
  rw [setIntegral_congr_fun measurableSet_Ioo hsub, integral_const_mul] at hIoo
  have hcomp := intervalIntegral.integral_comp_mul_add (f := g) (a := (0 : ℝ)) (b := 1)
    (c := 2 * q) (d := -q) (by positivity)
  rw [show 2 * q * 0 + -q = -q by ring, show 2 * q * 1 + -q = q by ring, smul_eq_mul,
    show ∫ x in (0 : ℝ)..1, g (2 * q * x + -q) = 0 by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      exact (mul_eq_zero.mp hIoo).resolve_left
        (Real.rpow_pos_of_pos (by positivity) _).ne'] at hcomp
  have hfull : ∫ τ in (-q)..q, g τ = 0 := (mul_eq_zero.mp hcomp.symm).resolve_left (by positivity)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -q) (b := q)).exists_bound_of_continuousOn hψ.continuousOn
  have hif : IntegrableOn g (Ioo (-q) q) volume :=
    ((MeasureTheory.integrableOn_Ioo_sub_rpow_mul_sub_rpow ha ha (by linarith : -q < q)).congr_fun
      (fun τ hτ ↦ by rw [show q ^ 2 - τ ^ 2 = (q - τ) * (τ - (-q)) by ring,
        Real.mul_rpow (sub_pos.mpr hτ.2).le (by linarith [hτ.1])]) measurableSet_Ioo).bdd_mul
      hψ.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦ hM τ ⟨hτ.1.le, hτ.2.le⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mpr
      (hif.mono_set (Ioo_subset_Ioo le_rfl hq.le)))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hq.le).mpr
      (hif.mono_set (Ioo_subset_Ioo (by linarith) le_rfl))),
    show ∫ τ in (-q)..0, g τ = ∫ τ in (0 : ℝ)..q, g τ by
      have h := intervalIntegral.integral_comp_neg (f := g) (a := (0 : ℝ)) (b := q)
      rw [neg_zero] at h; rw [← h]
      exact intervalIntegral.integral_congr fun τ _ ↦ by simp [g, hψ_even τ]] at hfull
  rw [show ((n : ℝ) - 4) / 2 = a - 1 by dsimp [a]; ring]
  change ∫ τ in (0 : ℝ)..q, g τ = 0; linarith

private lemma eval_one_eq_zero_of_abel_eq_zero {n : ℕ} (hn : 3 ≤ n) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (habel : ∀ q ∈ Ioc (0 : ℝ) 1,
      ∫ τ in (0 : ℝ)..q, ψ τ * (q ^ 2 - τ ^ 2) ^ (((n : ℝ) - 4) / 2) = 0) : ψ 1 = 0 := by
  have hpoly (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∫ τ in (0 : ℝ)..t, ψ τ * (t ^ 2 - τ ^ 2) ^ (n - 3) = 0 := by
    have hswap := MeasureTheory.integral_abel_funk_kernel_swap hn ht.1 hψ
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun q hq ↦ by
      rw [uIcc_of_le ht.1] at hq; rcases hq.1.eq_or_lt with rfl | hqp; · simp
      rw [habel q ⟨hqp, hq.2.trans ht.2⟩, zero_mul, zero_mul],
      intervalIntegral.integral_zero] at hswap
    have hn1 : (0 : ℝ) < ((n : ℝ) - 2) / 2 := by
      have : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
    exact (mul_eq_zero.mp hswap.symm).resolve_left (div_pos
      (mul_pos (Real.Gamma_pos_of_pos hn1) (Real.Gamma_pos_of_pos hn1))
      (mul_pos two_pos (Real.Gamma_pos_of_pos (by linarith)))).ne'
  let G : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..Real.sqrt s, ψ τ * (s - τ ^ 2) ^ (n - 3)
  have hiter0 (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) :
      iteratedDerivWithin (n - 3) G (Iic 1) (u ^ 2) = 0 := by
    have hu_sq : u ^ 2 ∈ Ioc (0 : ℝ) 1 := ⟨pow_pos hu.1 2, by nlinarith [hu.1, hu.2]⟩
    have hev : G =ᶠ[nhdsWithin (u ^ 2) (Iic 1)] (0 : ℝ → ℝ) := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hu_sq.1), self_mem_nhdsWithin]
        with s hp hl
      simpa [G, Real.sq_sqrt hp.le] using hpoly (Real.sqrt s) ⟨Real.sqrt_nonneg s,
        Real.sqrt_le_one.mpr hl⟩
    rw [(hev.iteratedDerivWithin (n - 3)).self_of_nhdsWithin hu_sq.2,
      iteratedDerivWithin_const_zero]
  have hd0 : derivWithin (fun u : ℝ ↦ iteratedDerivWithin (n - 3) G (Iic 1) (u ^ 2))
      (Icc 0 1) 1 = 0 := ((hasDerivWithinAt_const (1 : ℝ) (Icc (0 : ℝ) 1) (0 : ℝ))
    |>.congr_of_eventuallyEq (by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds zero_lt_one), self_mem_nhdsWithin]
        with u hp hm; exact hiter0 u ⟨hp, hm.2⟩) (hiter0 1 ⟨zero_lt_one, le_rfl⟩)).derivWithin
    (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩)
  have hinv := MeasureTheory.derivWithin_Icc_iteratedDerivWithin_integral_mul_sub_sq_pow (n - 3) hψ
  rw [hd0] at hinv
  exact (mul_eq_zero.mp hinv.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private lemma continuous_orthogonalBlockSucc (m : ℕ) :
    Continuous (fun k : OFin m ↦ orthogonalBlockSucc ℝ m k) := by
  refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
  change Continuous (fun k : OFin m ↦
    (orthogonalBlockSucc ℝ m k : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j)
  rw [show (fun k : OFin m ↦ (orthogonalBlockSucc ℝ m k : Matrix _ _ ℝ) i j) =
      fun (k : OFin m) ↦ Matrix.blockSucc (k.val : Matrix (Fin m) (Fin m) ℝ) i j from
    funext fun k ↦ congrFun₂ (coe_orthogonalBlockSucc ℝ m k) i j]
  refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;>
    simp only [Matrix.blockSucc_last_last, Matrix.blockSucc_last_castSucc,
      Matrix.blockSucc_castSucc_last, Matrix.blockSucc_castSucc_castSucc] <;>
    first | exact continuous_const | exact (continuous_apply_apply _ _).comp continuous_subtypeVal

private lemma eq_zero_at_lastPole_of_even_of_funkTransform_eq_zero {m : ℕ} (hm : 2 ≤ m)
    {f : SFin (m + 1) → ℝ} (hf : Continuous f) (heven : ∀ u, f (-u) = f u)
    (hfunk : ∀ ξ, funkTransform f ξ = 0) : f (lastPole m) = 0 := by
  have : NeZero m := ⟨by omega⟩; have := nontrivial_euclideanSpace_fin (n := m)
  let ψ : ℝ → ℝ := fun z ↦ ∫ v : SFin m, f (ringPoint m z v) ∂uniformSphereMeasure (EFin m)
  have hψ_cont : Continuous ψ := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    exact continuous_integral_param (fun v ↦ hf.comp (continuous_ringPoint_left m v))
      (fun z ↦ hf.comp (continuous_ringPoint_right m z))
      (fun _ _ ↦ (hC _ (mem_univ _)).trans (le_max_left C 0))
  have hψ_one : ψ 1 = f (lastPole m) := by simp_rw [ψ, ringPoint_one, integral_const, smul_eq_mul,
    Measure.real, measure_univ (μ := uniformSphereMeasure (EFin m)), ENNReal.toReal_one, one_mul]
  have hψ_even (z : ℝ) : ψ (-z) = ψ z := by
    have hmap : Measure.map (fun v : SFin m ↦ -v) (uniformSphereMeasure (EFin m)) =
        uniformSphereMeasure (EFin m) := by
      convert (LinearIsometryEquiv.neg ℝ (E := EFin m)).map_uniformSphereMeasure using 2
      ext v : 1; exact Subtype.ext rfl
    have hcr : Continuous (fun v : SFin m ↦ f (ringPoint m (-z) v)) :=
      hf.comp (continuous_ringPoint_right m (-z))
    conv_lhs =>
      dsimp only [ψ]
      rw [← hmap, integral_map continuous_neg.measurable.aemeasurable hcr.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun v ↦ by dsimp only; rw [ringPoint_neg, heven])
  rw [← hψ_one]
  refine eval_one_eq_zero_of_abel_eq_zero (n := m + 1) (by omega) hψ_cont fun q ⟨hq, hq1⟩ ↦ ?_
  set s : ℝ := Real.sqrt (1 - q ^ 2); have hs_sq : s ^ 2 = 1 - q ^ 2 := Real.sq_sqrt (by nlinarith)
  let e0 : EFin (m + 1) := EuclideanSpace.single ⟨0, by omega⟩ 1; let el := (lastPole m).val
  have hel : ‖el‖ = 1 := norm_eq_of_mem_sphere (lastPole m)
  have he0l : ⟪e0, el⟫_ℝ = 0 := by simp [e0, el, lastPole, EuclideanSpace.inner_single_left]; omega
  let ξvec : EFin (m + 1) := q • e0 + s • el
  have hξnorm : ‖ξvec‖ = 1 := norm_smul_add_smul_eq_one (by simp [e0]) hel he0l (by linarith)
  let ξ₀ : SFin (m + 1) := ⟨ξvec, mem_sphere_zero_iff_norm.mpr hξnorm⟩; set W := (ℝ ∙ ξ₀.val)ᗮ
  have hξl : ⟪el, ξvec⟫_ℝ = s := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm e0 el, he0l,
      real_inner_self_eq_norm_sq, hel]; ring
  let vq : W := ⟨el - s • ξvec, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr <| by
    change ⟪el - s • ξvec, ξvec⟫_ℝ = 0
    rw [inner_sub_left, real_inner_smul_left, hξl, real_inner_self_eq_norm_sq, hξnorm]; ring⟩
  have hvq_norm : ‖vq‖ = q := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hq.le, ← Submodule.norm_coe]; change ‖el - s • ξvec‖ ^ 2 = q ^ 2
    rw [@norm_sub_sq_real, real_inner_smul_right, hξl, hel, norm_smul, Real.norm_eq_abs, hξnorm,
      mul_one, sq_abs]; linarith [hs_sq]
  let B (k : OFin m) := (toLIE (orthogonalBlockSucc ℝ m k)).unitSphereEquiv
  have hint_zero : ∫ k : OFin m, funkTransform f (B k ξ₀) ∂orthogonalGroupMeasure m = 0 := by
    simp [hfunk]
  simp_rw [show ∀ k : OFin m, funkTransform f (B k ξ₀) =
      ∫ u : sphere (0 : W) 1, f (B k (orthoSphereIncl ξ₀ u)) ∂(volume : Measure W).toSphere from
    fun k ↦ by rw [← funkTransform_comp_linearIsometryEquiv _ f ξ₀, funkTransform_def]] at hint_zero
  rw [integral_integral_swap (show Integrable (Function.uncurry fun (k : OFin m)
      (u : sphere (0 : W) 1) ↦ f (B k (orthoSphereIncl ξ₀ u)))
      ((orthogonalGroupMeasure m).prod (volume : Measure W).toSphere) from
    integrable_of_continuous_compact (hf.comp ((continuous_orthoAction (m + 1)).comp
      (((continuous_orthogonalBlockSucc m).comp continuous_fst).prodMk
        ((continuous_orthoSphereIncl ξ₀).comp continuous_snd)))))] at hint_zero
  simp_rw [show ∀ u : sphere (0 : W) 1, ∫ k : OFin m, f (B k (orthoSphereIncl ξ₀ u))
      ∂orthogonalGroupMeasure m = (orthogonalGroupMeasure m).real univ *
        ψ ((orthoSphereIncl ξ₀ u : EFin (m + 1)) (Fin.last m)) from
    fun u ↦ integral_orthogonalBlockSucc_eq_zonal (by omega) hf _, integral_const_mul] at hint_zero
  have hW_int : ∫ u : sphere (0 : W) 1,
      ψ ((orthoSphereIncl ξ₀ u : EFin (m + 1)) (Fin.last m)) ∂(volume : Measure W).toSphere = 0 :=
    (mul_eq_zero.mp hint_zero).resolve_left (orthogonalGroupMeasure_real_univ_ne_zero m)
  have hW_unif : ∫ u : sphere (0 : W) 1, ψ ⟪vq, (u : W)⟫_ℝ ∂uniformSphereMeasure W = 0 := by
    simp_rw [show ∀ u : sphere (0 : W) 1,
        (orthoSphereIncl ξ₀ u : EFin (m + 1)) (Fin.last m) = ⟪vq, (u : W)⟫_ℝ from fun u ↦ by
      have horth := Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.val.property
      change (u.val : EFin (m + 1)) (Fin.last m) = ⟪el - s • ξvec, (u.val : EFin (m + 1))⟫_ℝ
      rw [inner_sub_left, real_inner_smul_left, horth, mul_zero, sub_zero]
      simp [el, lastPole, EuclideanSpace.inner_single_left]] at hW_int
    rw [uniformSphereMeasure_def, integral_smul_measure, smul_eq_mul, hW_int, mul_zero]
  have hmap := map_inner_uniformSphereMeasure (E := W) (by rw [finrank_ortho_sphere ξ₀]; omega) vq
  rw [finrank_ortho_sphere ξ₀, hvq_norm] at hmap
  have hmeas_in : Measurable (fun u : sphere (0 : W) 1 ↦ ⟪vq, (u : W)⟫_ℝ) := by fun_prop
  rw [← integral_map hmeas_in.aemeasurable hψ_cont.aestronglyMeasurable, hmap,
    integral_map (by fun_prop : Measurable fun x : ℝ ↦ q * (-1 + 2 * x)).aemeasurable
      hψ_cont.aestronglyMeasurable,
    show ((m : ℝ) - 1) / 2 = (((m + 1 : ℕ) : ℝ) - 2) / 2 by push_cast; ring] at hW_unif
  exact integral_Ioo_beta_change_of_vars (n := m + 1) (by omega) hq hψ_cont hψ_even hW_unif

/-- Even-function Funk injectivity in all dimensions $n \ge 2$. -/
theorem eq_zero_of_even_of_funkTransform_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hf : Continuous f)
    (heven : ∀ u, f (-u) = f u) (hfunk : ∀ ξ, funkTransform f ξ = 0) : ∀ u, f u = 0 := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact eq_zero_of_even_of_funkTransform_eq_zero_fin_two heven hfunk
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    intro u; obtain ⟨T, hT⟩ := exists_linearIsometryEquiv_apply_eq
      ((norm_eq_of_mem_sphere (lastPole m)).trans (norm_eq_of_mem_sphere u).symm)
    have h0 := eq_zero_at_lastPole_of_even_of_funkTransform_eq_zero (by omega)
      (f := fun v ↦ f (T.unitSphereEquiv v)) (hf.comp T.isometry_unitSphereEquiv.continuous)
      (fun v ↦ by rw [show T.unitSphereEquiv (-v) = -(T.unitSphereEquiv v) from
        Subtype.ext (by simp), heven])
      (fun ξ ↦ by rw [funkTransform_comp_linearIsometryEquiv T f ξ, hfunk])
    rwa [show T.unitSphereEquiv (lastPole m) = u from Subtype.ext (by simpa using hT)] at h0

/-- Even-part recovery from `Convex.funkTransform` for $n \ge 2$. -/
theorem sum_antipodal_eq_of_funkTransform_eq {n : ℕ} (hn : 2 ≤ n)
    {f g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfunk : ∀ ξ, funkTransform f ξ = funkTransform g ξ) :
    ∀ u, f u + f (-u) = g u + g (-u) := fun u ↦ by
  have hfneg : Continuous (fun u ↦ f (-u)) := hf.comp continuous_neg
  have hgneg : Continuous (fun u ↦ g (-u)) := hg.comp continuous_neg
  have hf' : Continuous (fun u ↦ f u + f (-u)) := hf.add hfneg
  have hg' : Continuous (fun u ↦ g u + g (-u)) := hg.add hgneg
  have h0 := eq_zero_of_even_of_funkTransform_eq_zero hn (hf'.sub hg') (fun v ↦ by
    dsimp only [Pi.sub_apply]; rw [neg_neg]; ring) (fun ξ ↦ by
    change funkTransform (fun u ↦ (f u + f (-u)) - (g u + g (-u))) ξ = 0
    rw [funkTransform_sub hf' hg', funkTransform_add hf hfneg,
      funkTransform_add hg hgneg, funkTransform_comp_neg f, funkTransform_comp_neg g,
      hfunk ξ]; ring) u
  dsimp only [Pi.sub_apply] at h0; linarith

/-- Linear and quadratic moment rigidity from rotated equator equality ($n \ge 2$):
$f(u) + f(-u) = g(u) + g(-u)$, $f(u)^2 + f(-u)^2 = g(u)^2 + g(-u)^2$, and
$f(u) = g(u) \lor f(u) = g(-u)$. -/
theorem eq_or_eq_neg_on_sphere_of_forall_exists_subspaceRotation_eq {n : ℕ} (hn : 2 ≤ n)
    {f g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hrot : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∃ φ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
        φ ξ.val = ξ.val ∧ ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ⟪u.val, ξ.val⟫_ℝ = 0 → f (φ.unitSphereEquiv u) = g u) :
    (∀ u, f u + f (-u) = g u + g (-u)) ∧ (∀ u, f u ^ 2 + f (-u) ^ 2 = g u ^ 2 + g (-u) ^ 2) ∧
      (∀ u, f u = g u ∨ f u = g (-u)) := by
  have hpow (k : ℕ) (ξ : SFin n) :
      funkTransform (fun u ↦ f u ^ k) ξ = funkTransform (fun u ↦ g u ^ k) ξ := by
    obtain ⟨φ, hfix, heq⟩ := hrot ξ
    rw [← funkTransform_comp_linearIsometryEquiv_of_fix hfix (fun u ↦ f u ^ k),
      funkTransform_def, funkTransform_def]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by
      dsimp only; rw [heq (orthoSphereIncl ξ w) (inner_orthoSphereIncl_eq_zero ξ w)])
  have h1 := sum_antipodal_eq_of_funkTransform_eq hn hf hg fun ξ ↦ by
    simpa only [pow_one] using hpow 1 ξ
  have h2 := sum_antipodal_eq_of_funkTransform_eq hn (f := fun u ↦ f u ^ 2) (g := fun u ↦ g u ^ 2)
    ((continuous_pow 2).comp hf) ((continuous_pow 2).comp hg) (hpow 2)
  refine ⟨h1, h2, fun u ↦ (mul_eq_zero.mp (show (f u - g u) * (f u - g (-u)) = 0 by
    linear_combination (h2 u - (g u + g (-u) - f u + f (-u)) * h1 u) / 2)).imp
    sub_eq_zero.mp sub_eq_zero.mp⟩
end FunkInjectivityGeneral
/-! ### Section 4: Positive and sharpness witnesses -/
section Witnesses
/-- Positive witness: on $S^1 \subset \mathbb{R}^2$, the Funk transform of `1` equals `2`. -/
theorem funkTransform_const_one_fin_two (ξ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    funkTransform (fun _ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (1 : ℝ)) ξ = 2 := by
  rw [funkTransform_fin_two_eq_add_neg _ (by rw [real_inner_comm]; exact inner_rot90FinTwo ξ)]
  norm_num

/-- Positive witness: on $S^2 \subset \mathbb{R}^3$, the Funk transform of `1` equals `2 * π`. -/
theorem funkTransform_const_one_fin_three (ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    funkTransform (fun _ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (1 : ℝ)) ξ = 2 * Real.pi := by
  rw [funkTransform_const, mul_one, Measure.real, TauCeti.toSphere_volume_apply_univ,
    finrank_ortho_sphere (n := 2) ξ]
  simpa only [Nat.cast_ofNat, show (2 : ℝ) * Real.pi ^ ((2 : ℝ) / 2) / Real.Gamma ((2 : ℝ) / 2) =
      2 * Real.pi by norm_num [Real.Gamma_one]] using
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi)

/-- Positive witness: strict ball volume comparison in $\mathbb{R}^2$. -/
theorem volume_real_closedBall_lt_two_fin_two :
    volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) <
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) := by
  refine (isStarBody_closedBall zero_lt_one).volume_real_lt_of_radialFun_lt
    (isStarBody_closedBall zero_lt_two) (fun u ↦ ?_) ⟨⟨EuclideanSpace.single 0 1, by simp⟩, ?_⟩ <;>
  · rw [radialFun_closedBall zero_le_one (by simp [norm_eq_of_mem_sphere]),
      radialFun_closedBall (by norm_num) (by simp [norm_eq_of_mem_sphere])]; norm_num

/-- Sharpness witness: on $S^2$, $u \mapsto u_0$ is odd, continuous, nonzero, and in the Funk
kernel. -/
theorem exists_odd_continuous_ne_zero_funkTransform_eq_zero_fin_three :
    ∃ f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ,
      Continuous f ∧ (∀ u, f (-u) = -f u) ∧ (∃ u, f u ≠ 0) ∧ (∀ ξ, funkTransform f ξ = 0) := by
  let f : SFin 3 → ℝ := fun u ↦ u.val 0; have hodd : ∀ u, f (-u) = -f u := fun _ ↦ by simp [f]
  exact ⟨f, (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtypeVal, hodd,
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩, by simp [f]⟩,
    fun ξ ↦ funkTransform_eq_zero_of_odd hodd ξ⟩

/-- Sharpness witness: on $S^2$, $f(u) = u_0$ and $g(u) = -u_0$ satisfy hyperplane-rotation
equality via reflection across $\mathbb{R} \cdot \xi$, yet $f \ne g$. -/
theorem exists_subspaceRotation_eq_ne_fin_three :
    ∃ f g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ, Continuous f ∧ Continuous g ∧
      (∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∃ φ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
          φ ξ.val = ξ.val ∧ ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            ⟪u.val, ξ.val⟫_ℝ = 0 → f (φ.unitSphereEquiv u) = g u) ∧ (∃ u, f u ≠ g u) := by
  let f : SFin 3 → ℝ := fun u ↦ u.val 0; let g : SFin 3 → ℝ := fun u ↦ -(u.val 0)
  have hf : Continuous f := (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtypeVal
  refine ⟨f, g, hf, hf.neg, fun ξ ↦ ⟨Submodule.reflection (ℝ ∙ (ξ : EFin 3)),
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _), fun u hu ↦ by
      have hrefl := Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
        (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hu)
      simp [f, g, hrefl]⟩,
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩, by simp [f, g]; norm_num⟩⟩
end Witnesses
end Convex
