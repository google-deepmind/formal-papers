/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KineticTransport.SphericalTurnOperator
public import TauCeti.Analysis.Fredholm.Adjoint
public import TauCeti.Analysis.Fredholm.CompactPerturbation

import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Half-Space Velocity Hemispheres, Reflection Operators, and Fredholm Solvability

Velocity hemisphere decomposition of `S^{n-1} ⊆ ℝⁿ` relative to an inward unit normal `ν`,
canonical `L²` hemisphere spaces and flux weights, flux-conserving half-space albedo operators `R`
and prompt wall reflection operators `P` with literal Hilbert adjoint characterizations,
Milne–Larsen half-space asymptotics and current conservation, and Fredholm solvability of the
composite boundary operator `I - P ∘L R` via `TauCeti.Analysis.Fredholm`.

## Main declarations

- Hemispheres & `L²` weights: `incomingHemisphere`, `outgoingHemisphere`, `equatorSet`,
  `incomingMeasure`, `outgoingMeasure`, `sphereMeasure_equator_eq_zero`,
  `integral_sphere_eq_add_hemispheres`, `hemisphereReflectionEquiv`, `integral_incoming_inner_sq`,
  `constSphere`, `constIn`, `constOut`, `innerVecIn`, `innerVecOut`, `normalWeightIn`,
  `normalWeightOut`, `inner_normalWeightIn_eq_integral`, `inner_normalWeightOut_eq_integral`,
  `inner_normalWeightIn_innerVecIn_self`, `inner_normalWeightIn_eq_inner_vectorMoment`.
- Albedo, wall reflection, Milne–Larsen & BGK: `IsFluxConservingAlbedo`,
  `IsFluxConservingWallReflection`, `specularReflectionOp`, `IsPromptReflectionKernel`,
  `HasMilneDecomposition`, `integral_sphere_normal_mul_eq_zero_of_milne`,
  `isFluxConservingAlbedo_of_milne`, `bgkMilneWeight`, `bgkAlbedoOp`, `bgkRemainderOp`,
  `bgkMilneOp`.
- Composite Fredholm theory & witnesses: `compositeBoundaryOp`,
  `adjoint_compositeBoundaryOp_normalWeightIn`, `compositeBoundaryOp_shifted_eq_zero_iff`,
  `leadingOrder_decaying_trace_iff`, `exists_compositeBoundaryOp_eq_iff`,
  `isFredholm_compositeBoundaryOp_of_isCompact`, `wallFluxFunctional`,
  `wallFluxFunctional_specularReflectionOp`, `specular_bgk_compositeBoundaryOp_witness`,
  `diffuseReflectionKernel`, `diffuseReflectionOp`,
  `isFluxConservingWallReflection_diffuseReflectionOp`.

## References

* Joseph M. Coale, Dmitriy Y. Anistratov, *A Reduced-Order Model for Nonlinear Radiative
  Transfer Problems Based on Moment Equations and POD-Petrov-Galerkin Projection of the
  Normalized Boltzmann Transport Equation*, arXiv:2308.15375 (2023) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace Pointwise

namespace KineticTransport

variable {n : ℕ}

/-! ### 1. Incoming & outgoing velocity hemispheres and measures -/

section Hemispheres
variable (ν : EuclideanSpace ℝ (Fin n))

/-- The incoming velocity hemisphere `S⁺_ν = {v ∈ S^{n-1} | ⟪v, ν⟫ > 0}`. -/
def incomingHemisphere : Set (UnitSphere n) := {v | 0 < ⟪v.val, ν⟫_ℝ}

theorem incomingHemisphere_def : incomingHemisphere ν = {v | 0 < ⟪v.val, ν⟫_ℝ} := by
  rw [incomingHemisphere]

@[simp, grind =] theorem mem_incomingHemisphere_iff {ν : EuclideanSpace ℝ (Fin n)}
    {v : UnitSphere n} : v ∈ incomingHemisphere ν ↔ 0 < ⟪v.val, ν⟫_ℝ := by
  rw [incomingHemisphere_def]; rfl

/-- The outgoing velocity hemisphere `S⁻_ν = {v ∈ S^{n-1} | ⟪v, ν⟫ < 0}`. -/
def outgoingHemisphere : Set (UnitSphere n) := {v | ⟪v.val, ν⟫_ℝ < 0}

theorem outgoingHemisphere_def : outgoingHemisphere ν = {v | ⟪v.val, ν⟫_ℝ < 0} := by
  rw [outgoingHemisphere]

@[simp, grind =] theorem mem_outgoingHemisphere_iff {ν : EuclideanSpace ℝ (Fin n)}
    {v : UnitSphere n} : v ∈ outgoingHemisphere ν ↔ ⟪v.val, ν⟫_ℝ < 0 := by
  rw [outgoingHemisphere_def]; rfl

/-- The equatorial great sphere `{v ∈ S^{n-1} | ⟪v, ν⟫ = 0}`. -/
def equatorSet : Set (UnitSphere n) := {v | ⟪v.val, ν⟫_ℝ = 0}

theorem equatorSet_def : equatorSet ν = {v | ⟪v.val, ν⟫_ℝ = 0} := by rw [equatorSet]

@[simp, grind =] theorem mem_equatorSet_iff {ν : EuclideanSpace ℝ (Fin n)} {v : UnitSphere n} :
    v ∈ equatorSet ν ↔ ⟪v.val, ν⟫_ℝ = 0 := by rw [equatorSet_def]; rfl

theorem isOpen_incomingHemisphere : IsOpen (incomingHemisphere ν) :=
  isOpen_lt continuous_const (continuous_subtypeVal.inner continuous_const)

theorem isOpen_outgoingHemisphere : IsOpen (outgoingHemisphere ν) :=
  isOpen_lt (continuous_subtypeVal.inner continuous_const) continuous_const

theorem isClosed_equatorSet : IsClosed (equatorSet ν) :=
  isClosed_eq (continuous_subtypeVal.inner continuous_const) continuous_const

theorem measurableSet_incomingHemisphere : MeasurableSet (incomingHemisphere ν) :=
  (isOpen_incomingHemisphere ν).measurableSet

theorem measurableSet_outgoingHemisphere : MeasurableSet (outgoingHemisphere ν) :=
  (isOpen_outgoingHemisphere ν).measurableSet

theorem measurableSet_equatorSet : MeasurableSet (equatorSet ν) :=
  (isClosed_equatorSet ν).measurableSet

theorem disjoint_incoming_outgoing : Disjoint (incomingHemisphere ν) (outgoingHemisphere ν) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦
    lt_asymm (mem_incomingHemisphere_iff.mp h1) (mem_outgoingHemisphere_iff.mp h2)

/-- Surface measure on the incoming hemisphere `S⁺_ν`. -/
def incomingMeasure : Measure (incomingHemisphere ν) := (sphereMeasure n).comap Subtype.val

theorem incomingMeasure_def : incomingMeasure ν = (sphereMeasure n).comap Subtype.val := by
  rw [incomingMeasure]

/-- Surface measure on the outgoing hemisphere `S⁻_ν`. -/
def outgoingMeasure : Measure (outgoingHemisphere ν) := (sphereMeasure n).comap Subtype.val

theorem outgoingMeasure_def : outgoingMeasure ν = (sphereMeasure n).comap Subtype.val := by
  rw [outgoingMeasure]

/-- `incomingMeasure ν` is a finite measure on `S⁺_ν`. -/
instance instIsFiniteMeasureIncomingMeasure : IsFiniteMeasure (incomingMeasure ν) := by
  rw [incomingMeasure_def]; infer_instance

/-- `outgoingMeasure ν` is a finite measure on `S⁻_ν`. -/
instance instIsFiniteMeasureOutgoingMeasure : IsFiniteMeasure (outgoingMeasure ν) := by
  rw [outgoingMeasure_def]; infer_instance

end Hemispheres

/-- For any nonzero `ν`, the equatorial great sphere `{v ∈ S^{n-1} | ⟪v, ν⟫ = 0}` has spherical
surface measure zero. -/
theorem sphereMeasure_equator_eq_zero {ν : EuclideanSpace ℝ (Fin n)} (hν : ν ≠ 0) :
    sphereMeasure n (equatorSet ν) = 0 := by
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (Submodule.span ℝ {ν})ᗮ
  have hH_ne : H ≠ ⊤ := fun htop ↦ hν (inner_self_eq_zero.mp
    ((htop.symm ▸ Submodule.mem_top : ν ∈ H) ν (Submodule.subset_span (Set.mem_singleton ν))))
  have hsub : Ioo (0 : ℝ) 1 • ((↑) '' equatorSet ν : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (H : Set _) := by
    rintro _ ⟨_, _, _, ⟨v, hv, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal]; intro u hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    simp [inner_smul_left, inner_smul_right, real_inner_comm v.val ν, mem_equatorSet_iff.mp hv]
  rw [sphereMeasure_def, Measure.toSphere_apply' volume (measurableSet_equatorSet ν),
    measure_mono_null hsub (Measure.addHaar_submodule volume H hH_ne), mul_zero]

/-- For `ν ≠ 0`, any integrable spherical integral splits into the sum of its incoming and
outgoing hemisphere integrals. -/
theorem integral_sphere_eq_add_hemispheres {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ν ≠ 0) {f : UnitSphere n → E}
    (hf : Integrable f (sphereMeasure n)) :
    ∫ v, f v ∂sphereMeasure n =
      (∫ v : incomingHemisphere ν, f v.val ∂incomingMeasure ν) +
        (∫ v : outgoingHemisphere ν, f v.val ∂outgoingMeasure ν) := by
  have hunion : incomingHemisphere ν ∪ outgoingHemisphere ν =ᵐ[sphereMeasure n] Set.univ := by
    rw [ae_eq_univ, show (incomingHemisphere ν ∪ outgoingHemisphere ν)ᶜ = equatorSet ν by
      ext v; simp only [mem_compl_iff, mem_union, mem_incomingHemisphere_iff,
        mem_outgoingHemisphere_iff, mem_equatorSet_iff, not_or, not_lt]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩]
    exact sphereMeasure_equator_eq_zero hν
  rw [incomingMeasure_def, outgoingMeasure_def,
    integral_subtype_comap (measurableSet_incomingHemisphere ν) f,
    integral_subtype_comap (measurableSet_outgoingHemisphere ν) f,
    ← setIntegral_union (disjoint_incoming_outgoing ν) (measurableSet_outgoingHemisphere ν)
      hf.integrableOn hf.integrableOn, setIntegral_congr_set hunion, setIntegral_univ]

/-- Hyperplane reflection across `νᗮ` restricts to a bijection between `S⁺_ν` and `S⁻_ν`. -/
def hemisphereReflectionEquiv {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    incomingHemisphere ν ≃ outgoingHemisphere ν where
  toFun v := ⟨sphereReflectionMap hν v.val, by
    rw [mem_outgoingHemisphere_iff, coe_sphereReflectionMap_apply,
      inner_sphereReflection_self hν v.val]; linarith [mem_incomingHemisphere_iff.mp v.property]⟩
  invFun v := ⟨sphereReflectionMap hν v.val, by
    rw [mem_incomingHemisphere_iff, coe_sphereReflectionMap_apply,
      inner_sphereReflection_self hν v.val]; linarith [mem_outgoingHemisphere_iff.mp v.property]⟩
  left_inv v := Subtype.ext (sphereReflection_involutive hν v.val)
  right_inv v := Subtype.ext (sphereReflection_involutive hν v.val)

@[simp, grind =] theorem coe_hemisphereReflectionEquiv_apply {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) (v : incomingHemisphere ν) :
    ((hemisphereReflectionEquiv hν v : outgoingHemisphere ν) : UnitSphere n) =
      sphereReflectionMap hν v.val := by simp [hemisphereReflectionEquiv]

@[simp, grind =] theorem coe_hemisphereReflectionEquiv_symm_apply {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) (v : outgoingHemisphere ν) :
    (((hemisphereReflectionEquiv hν).symm v : incomingHemisphere ν) : UnitSphere n) =
      sphereReflectionMap hν v.val := by simp [hemisphereReflectionEquiv]

private theorem measurableEmbedding_hemisphereReflectionEquiv {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) : MeasurableEmbedding (hemisphereReflectionEquiv hν) := by
  have hrefl : Continuous (sphereReflectionMap hν) := by
    rw [sphereReflectionMap_def hν]
    exact ((Submodule.span ℝ {ν})ᗮ.reflection).isometry_unitSphereEquiv.continuous
  exact (Homeomorph.mk (hemisphereReflectionEquiv hν)
    ((hrefl.comp continuous_subtypeVal).subtype_mk _)
    ((hrefl.comp continuous_subtypeVal).subtype_mk _)).measurableEmbedding

/-- The hemisphere reflection equivalence preserves the hemisphere surface measures. -/
theorem measurePreserving_hemisphereReflectionEquiv {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) :
    MeasurePreserving (hemisphereReflectionEquiv hν) (incomingMeasure ν) (outgoingMeasure ν) := by
  have hme := measurableEmbedding_hemisphereReflectionEquiv hν
  refine ⟨hme.measurable, ?_⟩; ext s hs
  have hmeIn := MeasurableEmbedding.subtypeVal (measurableSet_incomingHemisphere ν)
  have hmeOut := MeasurableEmbedding.subtypeVal (measurableSet_outgoingHemisphere ν)
  rw [Measure.map_apply hme.measurable hs, incomingMeasure_def, outgoingMeasure_def,
    Measure.comap_apply _ Subtype.val_injective (fun _ ht ↦ hmeIn.measurableSet_image.mpr ht) _
      (hme.measurable hs),
    Measure.comap_apply _ Subtype.val_injective (fun _ ht ↦ hmeOut.measurableSet_image.mpr ht) _ hs]
  have himg : Subtype.val '' (hemisphereReflectionEquiv hν ⁻¹' s) =
      sphereReflectionMap hν ⁻¹' (Subtype.val '' s) := by
    ext u
    refine ⟨fun ⟨v, hm, h⟩ ↦ h ▸ ⟨hemisphereReflectionEquiv hν v, hm, rfl⟩,
      fun ⟨w, hm, heq⟩ ↦ ⟨(hemisphereReflectionEquiv hν).symm w, by simpa using hm, ?_⟩⟩
    rw [coe_hemisphereReflectionEquiv_symm_apply, heq, sphereReflection_involutive hν]
  rw [himg]
  exact (measurePreserving_sphereReflection hν).measure_preimage
    (hmeOut.measurableSet_image.mpr hs).nullMeasurableSet

private theorem integral_hemisphere_refl {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1)
    (g : outgoingHemisphere ν → ℝ) :
    ∫ v : incomingHemisphere ν, g (hemisphereReflectionEquiv hν v) ∂incomingMeasure ν =
      ∫ w : outgoingHemisphere ν, g w ∂outgoingMeasure ν :=
  (measurePreserving_hemisphereReflectionEquiv hν).integral_comp
    (measurableEmbedding_hemisphereReflectionEquiv hν) g

/-- Exact incoming hemisphere second moment (`1 ≤ n`, `‖ν‖ = 1`):
`∫_{S⁺_ν} ⟪v, ν⟫² dσ = |S^{n-1}| / (2 n)`. -/
theorem integral_incoming_inner_sq (hn : 1 ≤ n) {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    ∫ v : incomingHemisphere ν, ⟪v.val.val, ν⟫_ℝ ^ 2 ∂incomingMeasure ν =
      sphereArea n / (2 * (n : ℝ)) := by
  have hint : Integrable (fun v : UnitSphere n ↦ ⟪v.val, ν⟫_ℝ ^ 2) (sphereMeasure n) :=
    ((continuous_subtypeVal.inner continuous_const).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsplit := integral_sphere_eq_add_hemispheres (ν := ν) (fun h ↦ by simp [h] at hν) hint
  have hout : ∫ v : outgoingHemisphere ν, ⟪v.val.val, ν⟫_ℝ ^ 2 ∂outgoingMeasure ν =
      ∫ v : incomingHemisphere ν, ⟪v.val.val, ν⟫_ℝ ^ 2 ∂incomingMeasure ν :=
    (integral_hemisphere_refl hν _).symm.trans (integral_congr_ae (ae_of_all _ fun v ↦ by
      simp [inner_sphereReflection_self hν v.val]))
  have htot := integral_sphere_inner_sq hn ν
  rw [hν, one_pow, mul_one] at htot; rw [htot, hout] at hsplit
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  linarith [show sphereArea n / (n : ℝ) = 2 * (sphereArea n / (2 * (n : ℝ))) by field_simp]

/-! ### 2. Canonical elements of `Lp ℝ 2` on `S^{n-1}`, `S⁺_ν`, and `S⁻_ν` -/

private theorem memLp_inner_subtype (s : Set (UnitSphere n)) (J : EuclideanSpace ℝ (Fin n)) :
    MemLp (fun v : s ↦ ⟪v.val.val, J⟫_ℝ) 2 ((sphereMeasure n).comap Subtype.val) :=
  MemLp.of_bound ((continuous_subtypeVal.comp continuous_subtypeVal).inner
    continuous_const).aestronglyMeasurable ‖J‖
    (ae_of_all _ fun v ↦ (norm_inner_le_norm v.val.val J).trans
      (by rw [mem_sphere_zero_iff_norm.mp v.val.property, one_mul]))

private theorem memLp_inner_sphere (ν : EuclideanSpace ℝ (Fin n)) :
    MemLp (fun v : UnitSphere n ↦ ⟪v.val, ν⟫_ℝ) 2 (sphereMeasure n) :=
  MemLp.of_bound (continuous_subtypeVal.inner continuous_const).aestronglyMeasurable ‖ν‖
    (ae_of_all _ fun v ↦ (norm_inner_le_norm v.val ν).trans
      (by rw [mem_sphere_zero_iff_norm.mp v.property, one_mul]))

private theorem memLp_abs_inner_outgoing (ν : EuclideanSpace ℝ (Fin n)) :
    MemLp (fun v : outgoingHemisphere ν ↦ |⟪v.val.val, ν⟫_ℝ|) 2 (outgoingMeasure ν) := by
  rw [outgoingMeasure_def]; exact (memLp_inner_subtype (outgoingHemisphere ν) ν).abs

/-- The constant function `c` viewed as an element of `L²(S^{n-1})`. -/
def constSphere (n : ℕ) (c : ℝ) : Lp ℝ 2 (sphereMeasure n) := (memLp_const c).toLp (fun _ ↦ c)

theorem constSphere_def (n : ℕ) (c : ℝ) :
    constSphere n c = (memLp_const c).toLp (fun _ ↦ c) := by rw [constSphere]

theorem constSphere_ae_eq (n : ℕ) (c : ℝ) :
    (constSphere n c : UnitSphere n → ℝ) =ᵐ[sphereMeasure n] fun _ ↦ c := (memLp_const c).coeFn_toLp

/-- For `1 ≤ n`, the constant `1` element of `L²(S^{n-1})` is nonzero. -/
theorem constSphere_one_ne_zero (hn : 1 ≤ n) : constSphere n 1 ≠ 0 := by
  intro h
  have hsq : ‖constSphere n 1‖ ^ 2 = sphereArea n := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def,
      integral_congr_ae (g := fun _ ↦ (1 : ℝ)) ((constSphere_ae_eq n 1).mono fun _ hv ↦ by
        simp [hv]), integral_const, smul_eq_mul, mul_one, ← sphereArea_def]
  rw [h, norm_zero, zero_pow two_ne_zero] at hsq; linarith [sphereArea_pos hn]

section CanonicalLp
variable (ν : EuclideanSpace ℝ (Fin n))
/-- The constant function `c` viewed as an element of `L²(S⁺_ν)`. -/
def constIn (c : ℝ) : Lp ℝ 2 (incomingMeasure ν) := (memLp_const c).toLp (fun _ ↦ c)

theorem constIn_def (c : ℝ) : constIn ν c = (memLp_const c).toLp (fun _ ↦ c) := by rw [constIn]

theorem constIn_ae_eq (c : ℝ) :
    (constIn ν c : incomingHemisphere ν → ℝ) =ᵐ[incomingMeasure ν] fun _ ↦ c :=
  (memLp_const c).coeFn_toLp

/-- The constant function `c` viewed as an element of `L²(S⁻_ν)`. -/
def constOut (c : ℝ) : Lp ℝ 2 (outgoingMeasure ν) := (memLp_const c).toLp (fun _ ↦ c)

theorem constOut_def (c : ℝ) : constOut ν c = (memLp_const c).toLp (fun _ ↦ c) := by rw [constOut]

theorem constOut_ae_eq (c : ℝ) :
    (constOut ν c : outgoingHemisphere ν → ℝ) =ᵐ[outgoingMeasure ν] fun _ ↦ c :=
  (memLp_const c).coeFn_toLp

/-- The linear velocity observable `v ↦ ⟪v, J⟫` in `L²(S⁺_ν)`. -/
def innerVecIn (J : EuclideanSpace ℝ (Fin n)) : Lp ℝ 2 (incomingMeasure ν) :=
  (incomingMeasure_def ν ▸ memLp_inner_subtype (incomingHemisphere ν) J).toLp
    (fun v ↦ ⟪v.val.val, J⟫_ℝ)

theorem innerVecIn_ae_eq (J : EuclideanSpace ℝ (Fin n)) :
    (innerVecIn ν J : incomingHemisphere ν → ℝ) =ᵐ[incomingMeasure ν] fun v ↦ ⟪v.val.val, J⟫_ℝ :=
  (incomingMeasure_def ν ▸ memLp_inner_subtype (incomingHemisphere ν) J).coeFn_toLp

@[simp] theorem innerVecIn_add (J₁ J₂ : EuclideanSpace ℝ (Fin n)) :
    innerVecIn ν (J₁ + J₂) = innerVecIn ν J₁ + innerVecIn ν J₂ := Lp.ext <| by
  filter_upwards [innerVecIn_ae_eq ν (J₁ + J₂), Lp.coeFn_add (innerVecIn ν J₁) (innerVecIn ν J₂),
    innerVecIn_ae_eq ν J₁, innerVecIn_ae_eq ν J₂] with _ h12 ha h1 h2
  rw [h12, ha, Pi.add_apply, h1, h2, inner_add_right]

@[simp] theorem innerVecIn_smul (c : ℝ) (J : EuclideanSpace ℝ (Fin n)) :
    innerVecIn ν (c • J) = c • innerVecIn ν J := Lp.ext <| by
  filter_upwards [innerVecIn_ae_eq ν (c • J), Lp.coeFn_smul c (innerVecIn ν J),
    innerVecIn_ae_eq ν J] with _ hc hs hJ
  rw [hc, hs, Pi.smul_apply, smul_eq_mul, hJ, inner_smul_right]

/-- The linear velocity observable `v ↦ ⟪v, J⟫` in `L²(S⁻_ν)`. -/
def innerVecOut (J : EuclideanSpace ℝ (Fin n)) : Lp ℝ 2 (outgoingMeasure ν) :=
  (outgoingMeasure_def ν ▸ memLp_inner_subtype (outgoingHemisphere ν) J).toLp
    (fun v ↦ ⟪v.val.val, J⟫_ℝ)

theorem innerVecOut_ae_eq (J : EuclideanSpace ℝ (Fin n)) :
    (innerVecOut ν J : outgoingHemisphere ν → ℝ) =ᵐ[outgoingMeasure ν] fun v ↦ ⟪v.val.val, J⟫_ℝ :=
  (outgoingMeasure_def ν ▸ memLp_inner_subtype (outgoingHemisphere ν) J).coeFn_toLp

@[simp] theorem innerVecOut_add (J₁ J₂ : EuclideanSpace ℝ (Fin n)) :
    innerVecOut ν (J₁ + J₂) = innerVecOut ν J₁ + innerVecOut ν J₂ := Lp.ext <| by
  filter_upwards [innerVecOut_ae_eq ν (J₁ + J₂), Lp.coeFn_add (innerVecOut ν J₁) (innerVecOut ν J₂),
    innerVecOut_ae_eq ν J₁, innerVecOut_ae_eq ν J₂] with _ h12 ha h1 h2
  rw [h12, ha, Pi.add_apply, h1, h2, inner_add_right]

@[simp] theorem innerVecOut_smul (c : ℝ) (J : EuclideanSpace ℝ (Fin n)) :
    innerVecOut ν (c • J) = c • innerVecOut ν J := Lp.ext <| by
  filter_upwards [innerVecOut_ae_eq ν (c • J), Lp.coeFn_smul c (innerVecOut ν J),
    innerVecOut_ae_eq ν J] with _ hc hs hJ
  rw [hc, hs, Pi.smul_apply, smul_eq_mul, hJ, inner_smul_right]

/-- The incoming normal flux weight `v ↦ ⟪v, ν⟫ > 0` in `L²(S⁺_ν)`. -/
def normalWeightIn : Lp ℝ 2 (incomingMeasure ν) := innerVecIn ν ν

theorem normalWeightIn_def : normalWeightIn ν = innerVecIn ν ν := by rw [normalWeightIn]

theorem normalWeightIn_ae_eq :
    (normalWeightIn ν : incomingHemisphere ν → ℝ) =ᵐ[incomingMeasure ν] fun v ↦ ⟪v.val.val, ν⟫_ℝ :=
  innerVecIn_ae_eq ν ν

/-- The outgoing normal flux weight `v ↦ |⟪v, ν⟫| = -⟪v, ν⟫ > 0` in `L²(S⁻_ν)`. -/
def normalWeightOut : Lp ℝ 2 (outgoingMeasure ν) :=
  (memLp_abs_inner_outgoing ν).toLp (fun v ↦ |⟪v.val.val, ν⟫_ℝ|)

theorem normalWeightOut_ae_eq :
    (normalWeightOut ν : outgoingHemisphere ν → ℝ) =ᵐ[outgoingMeasure ν]
      fun v ↦ |⟪v.val.val, ν⟫_ℝ| :=
  (memLp_abs_inner_outgoing ν).coeFn_toLp

/-- Pairing with `normalWeightIn ν` computes the incoming normal flux integral. -/
theorem inner_normalWeightIn_eq_integral (f : Lp ℝ 2 (incomingMeasure ν)) :
    ⟪normalWeightIn ν, f⟫_ℝ =
      ∫ v : incomingHemisphere ν, ⟪v.val.val, ν⟫_ℝ * f v ∂incomingMeasure ν :=
  (L2.inner_def _ _).trans (integral_congr_ae ((normalWeightIn_ae_eq ν).mono fun _ hv ↦ by
    dsimp only; rw [hv, RCLike.inner_apply, conj_trivial, mul_comm]))

/-- Pairing with `normalWeightOut ν` computes the outgoing normal flux integral. -/
theorem inner_normalWeightOut_eq_integral (g : Lp ℝ 2 (outgoingMeasure ν)) :
    ⟪normalWeightOut ν, g⟫_ℝ =
      ∫ v : outgoingHemisphere ν, |⟪v.val.val, ν⟫_ℝ| * g v ∂outgoingMeasure ν :=
  (L2.inner_def _ _).trans (integral_congr_ae ((normalWeightOut_ae_eq ν).mono fun _ hv ↦ by
    dsimp only; rw [hv, RCLike.inner_apply, conj_trivial, mul_comm]))

/-- Pairing `normalWeightIn ν` with `f` equals the normal component of the incoming vector
moment. -/
theorem inner_normalWeightIn_eq_inner_vectorMoment (f : Lp ℝ 2 (incomingMeasure ν)) :
    ⟪normalWeightIn ν, f⟫_ℝ =
      ⟪ν, ∫ v : incomingHemisphere ν, f v • v.val.val ∂incomingMeasure ν⟫_ℝ := by
  have hf := (Lp.memLp f).integrable one_le_two
  have hsmul : Integrable (fun v : incomingHemisphere ν ↦ f v • v.val.val) (incomingMeasure ν) :=
    hf.norm.mono' (hf.aestronglyMeasurable.smul
      (continuous_subtypeVal.comp continuous_subtypeVal).aestronglyMeasurable)
      (ae_of_all _ fun v ↦ by rw [norm_smul, mem_sphere_zero_iff_norm.mp v.val.property, mul_one])
  rw [inner_normalWeightIn_eq_integral, ← integral_inner hsmul]
  exact integral_congr_ae (ae_of_all _ fun v ↦ by
    dsimp only; rw [inner_smul_right, real_inner_comm ν v.val.val, mul_comm])
end CanonicalLp

/-- Exact self-pairing of `normalWeightIn ν` (`1 ≤ n`, `‖ν‖ = 1`):
`⟪normalWeightIn ν, innerVecIn ν ν⟫ = |S^{n-1}| / (2 n)`. -/
theorem inner_normalWeightIn_innerVecIn_self (hn : 1 ≤ n) {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) : ⟪normalWeightIn ν, innerVecIn ν ν⟫_ℝ = sphereArea n / (2 * (n : ℝ)) :=
  (inner_normalWeightIn_eq_integral ν _).trans <|
    (integral_congr_ae ((innerVecIn_ae_eq ν ν).mono fun _ hv ↦ by rw [hv, sq])).trans
      (integral_incoming_inner_sq hn hν)

/-- For `1 ≤ n` and `‖ν‖ = 1`, `⟪normalWeightIn ν, constIn ν 1⟫` is strictly positive. -/
theorem inner_normalWeightIn_constIn_one_pos (hn : 1 ≤ n) {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) : 0 < ⟪normalWeightIn ν, constIn ν 1⟫_ℝ := by
  rw [inner_normalWeightIn_eq_integral,
    integral_congr_ae (g := fun v : incomingHemisphere ν ↦ ⟪v.val.val, ν⟫_ℝ)
      ((constIn_ae_eq ν 1).mono fun _ hv ↦ by simp [hv])]
  have hm : MemLp (fun v : incomingHemisphere ν ↦ ⟪v.val.val, ν⟫_ℝ) 2 (incomingMeasure ν) :=
    incomingMeasure_def ν ▸ memLp_inner_subtype (incomingHemisphere ν) ν
  have hle : ∫ v : incomingHemisphere ν, ⟪v.val.val, ν⟫_ℝ ^ 2 ∂incomingMeasure ν ≤
      ∫ v : incomingHemisphere ν, ⟪v.val.val, ν⟫_ℝ ∂incomingMeasure ν :=
    integral_mono (hm.integrable_sq.congr (ae_of_all _ fun _ ↦ rfl)) (hm.integrable one_le_two)
      fun v ↦ by
        have hpos : 0 < ⟪v.val.val, ν⟫_ℝ := mem_incomingHemisphere_iff.mp v.property
        have hbd : ⟪v.val.val, ν⟫_ℝ ≤ 1 := (real_inner_le_norm v.val.val ν).trans
          (by rw [mem_sphere_zero_iff_norm.mp v.val.property, hν, mul_one])
        nlinarith
  have : 0 < sphereArea n / (2 * (n : ℝ)) := by have := sphereArea_pos hn; positivity
  linarith [integral_incoming_inner_sq hn hν]

/-- For `‖ν‖ = 1`, the total outgoing normal flux equals the total incoming normal flux. -/
theorem inner_normalWeightOut_constOut_one_eq {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    ⟪normalWeightOut ν, constOut ν 1⟫_ℝ = ⟪normalWeightIn ν, constIn ν 1⟫_ℝ := by
  rw [inner_normalWeightOut_eq_integral, inner_normalWeightIn_eq_integral,
    integral_congr_ae (g := fun v : outgoingHemisphere ν ↦ |⟪v.val.val, ν⟫_ℝ|)
      ((constOut_ae_eq ν 1).mono fun _ hv ↦ by simp [hv]),
    integral_congr_ae (g := fun v : incomingHemisphere ν ↦ ⟪v.val.val, ν⟫_ℝ)
      ((constIn_ae_eq ν 1).mono fun _ hv ↦ by simp [hv]),
    ← integral_hemisphere_refl hν (fun v : outgoingHemisphere ν ↦ |⟪v.val.val, ν⟫_ℝ|)]
  exact integral_congr_ae (ae_of_all _ fun v ↦ by
    simp [inner_sphereReflection_self hν v.val,
      abs_of_pos (mem_incomingHemisphere_iff.mp v.property)])

/-! ### 3. Flux-conserving albedo operators `R` and prompt wall reflection operators `P` -/

section Reflection
variable (ν : EuclideanSpace ℝ (Fin n))

/-- A bounded operator `R : L²(S⁺_ν) →L L²(S⁻_ν)` is a flux-conserving albedo operator if it maps
`1` to `1` and conserves normal flux `⟪|v·ν|, R ℓ⟫ = ⟪v·ν, ℓ⟫`. -/
def IsFluxConservingAlbedo
    (R : Lp ℝ 2 (incomingMeasure ν) →L[ℝ] Lp ℝ 2 (outgoingMeasure ν)) : Prop :=
  R (constIn ν 1) = constOut ν 1 ∧ ∀ ℓ, ⟪normalWeightOut ν, R ℓ⟫_ℝ = ⟪normalWeightIn ν, ℓ⟫_ℝ

@[simp, grind =] theorem isFluxConservingAlbedo_iff
    (R : Lp ℝ 2 (incomingMeasure ν) →L[ℝ] Lp ℝ 2 (outgoingMeasure ν)) :
    IsFluxConservingAlbedo ν R ↔
      R (constIn ν 1) = constOut ν 1 ∧ ∀ ℓ, ⟪normalWeightOut ν, R ℓ⟫_ℝ = ⟪normalWeightIn ν, ℓ⟫_ℝ :=
  by rw [IsFluxConservingAlbedo]

/-- Flux conservation of `R` is equivalent to `R† (normalWeightOut ν) = normalWeightIn ν`. -/
theorem forall_inner_normalWeightOut_eq_iff_adjoint
    (R : Lp ℝ 2 (incomingMeasure ν) →L[ℝ] Lp ℝ 2 (outgoingMeasure ν)) :
    (∀ ℓ, ⟪normalWeightOut ν, R ℓ⟫_ℝ = ⟪normalWeightIn ν, ℓ⟫_ℝ) ↔
      ContinuousLinearMap.adjoint R (normalWeightOut ν) = normalWeightIn ν :=
  ⟨fun h ↦ ext_inner_right ℝ fun ℓ ↦ by rw [ContinuousLinearMap.adjoint_inner_left, h ℓ],
    fun h ℓ ↦ by rw [← ContinuousLinearMap.adjoint_inner_left, h]⟩

/-- A bounded operator `P : L²(S⁻_ν) →L L²(S⁺_ν)` is a flux-conserving wall reflection if it
conserves normal flux `⟪v·ν, P h⟫ = ⟪|v·ν|, h⟫`. -/
def IsFluxConservingWallReflection
    (P : Lp ℝ 2 (outgoingMeasure ν) →L[ℝ] Lp ℝ 2 (incomingMeasure ν)) : Prop :=
  ∀ h, ⟪normalWeightIn ν, P h⟫_ℝ = ⟪normalWeightOut ν, h⟫_ℝ

@[simp, grind =] theorem isFluxConservingWallReflection_iff
    (P : Lp ℝ 2 (outgoingMeasure ν) →L[ℝ] Lp ℝ 2 (incomingMeasure ν)) :
    IsFluxConservingWallReflection ν P ↔
      ∀ h, ⟪normalWeightIn ν, P h⟫_ℝ = ⟪normalWeightOut ν, h⟫_ℝ := by
  rw [IsFluxConservingWallReflection]

/-- Flux conservation of a wall reflection operator `P` is equivalent to
`P† (normalWeightIn ν) = normalWeightOut ν`. -/
theorem isFluxConservingWallReflection_iff_adjoint
    (P : Lp ℝ 2 (outgoingMeasure ν) →L[ℝ] Lp ℝ 2 (incomingMeasure ν)) :
    IsFluxConservingWallReflection ν P ↔
      ContinuousLinearMap.adjoint P (normalWeightIn ν) = normalWeightOut ν :=
  ⟨fun h ↦ ext_inner_right ℝ fun f ↦ by rw [ContinuousLinearMap.adjoint_inner_left, h f],
    fun h f ↦ by rw [← ContinuousLinearMap.adjoint_inner_left, h]⟩

/-- A prompt wall reflection kernel `p(v', v)` is jointly measurable, nonnegative on
`S⁻_ν × S⁺_ν`, and satisfies `∫_{S⁺_ν} p(v', v) dσ(v) = 1` for every `v' ∈ S⁻_ν`. -/
def IsPromptReflectionKernel (p : UnitSphere n → UnitSphere n → ℝ) : Prop :=
  Measurable (Function.uncurry p) ∧
    (∀ v' ∈ outgoingHemisphere ν, ∀ v ∈ incomingHemisphere ν, 0 ≤ p v' v) ∧
    (∀ v' : outgoingHemisphere ν, ∫ v : incomingHemisphere ν, p v'.val v.val ∂incomingMeasure ν = 1)

@[simp, grind =] theorem isPromptReflectionKernel_iff (p : UnitSphere n → UnitSphere n → ℝ) :
    IsPromptReflectionKernel ν p ↔
      Measurable (Function.uncurry p) ∧
        (∀ v' ∈ outgoingHemisphere ν, ∀ v ∈ incomingHemisphere ν, 0 ≤ p v' v) ∧
        (∀ v' : outgoingHemisphere ν,
          ∫ v : incomingHemisphere ν, p v'.val v.val ∂incomingMeasure ν = 1) := by
  rw [IsPromptReflectionKernel]
end Reflection

/-- The Hilbert adjoint of a flux-conserving albedo operator maps `normalWeightOut ν` to
`normalWeightIn ν`. -/
theorem IsFluxConservingAlbedo.adjoint_normalWeightOut {ν : EuclideanSpace ℝ (Fin n)}
    {R : Lp ℝ 2 (incomingMeasure ν) →L[ℝ] Lp ℝ 2 (outgoingMeasure ν)}
    (hR : IsFluxConservingAlbedo ν R) :
    ContinuousLinearMap.adjoint R (normalWeightOut ν) = normalWeightIn ν :=
  (forall_inner_normalWeightOut_eq_iff_adjoint ν R).mp hR.2

/-- The specular wall reflection operator `P_spec : L²(S⁻_ν) →L L²(S⁺_ν)` induced by reflection
across `νᗮ` for unit `ν`. -/
def specularReflectionOp {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    Lp ℝ 2 (outgoingMeasure ν) →L[ℝ] Lp ℝ 2 (incomingMeasure ν) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (hemisphereReflectionEquiv hν)
    (measurePreserving_hemisphereReflectionEquiv hν)).toContinuousLinearMap

theorem specularReflectionOp_def {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    specularReflectionOp hν = (Lp.compMeasurePreservingₗᵢ ℝ (hemisphereReflectionEquiv hν)
      (measurePreserving_hemisphereReflectionEquiv hν)).toContinuousLinearMap := by
  rw [specularReflectionOp]

theorem specularReflectionOp_ae_eq {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1)
    (h : Lp ℝ 2 (outgoingMeasure ν)) :
    (specularReflectionOp hν h : incomingHemisphere ν → ℝ) =ᵐ[incomingMeasure ν]
      fun v ↦ h (hemisphereReflectionEquiv hν v) := by
  rw [specularReflectionOp_def]
  exact Lp.coeFn_compMeasurePreserving h (measurePreserving_hemisphereReflectionEquiv hν)

@[simp] theorem specularReflectionOp_constOut {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1)
    (c : ℝ) : specularReflectionOp hν (constOut ν c) = constIn ν c :=
  Lp.ext ((specularReflectionOp_ae_eq hν (constOut ν c)).trans
    (((measurePreserving_hemisphereReflectionEquiv hν).quasiMeasurePreserving.ae_eq_comp
      (constOut_ae_eq ν c)).trans (constIn_ae_eq ν c).symm))

/-- Action of specular reflection on linear observables:
`P_spec (v ↦ ⟪v, J⟫) = (v ↦ ⟪v, J⟫) - 2 ⟪ν, J⟫ (v ↦ ⟪v, ν⟫)`. -/
theorem specularReflectionOp_innerVecOut {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1)
    (J : EuclideanSpace ℝ (Fin n)) :
    specularReflectionOp hν (innerVecOut ν J) =
      innerVecIn ν J - (2 * ⟪ν, J⟫_ℝ) • normalWeightIn ν := Lp.ext <| by
  filter_upwards [specularReflectionOp_ae_eq hν (innerVecOut ν J),
    (measurePreserving_hemisphereReflectionEquiv hν).quasiMeasurePreserving.ae_eq_comp
      (innerVecOut_ae_eq ν J),
    Lp.coeFn_sub (innerVecIn ν J) ((2 * ⟪ν, J⟫_ℝ) • normalWeightIn ν),
    Lp.coeFn_smul (2 * ⟪ν, J⟫_ℝ) (normalWeightIn ν),
    innerVecIn_ae_eq ν J, normalWeightIn_ae_eq ν] with v hspec hc hsub hsmul hin hnw
  dsimp only [Function.comp_def] at hc
  rw [hspec, hc, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hin, hnw,
    coe_hemisphereReflectionEquiv_apply, coe_sphereReflectionMap_apply, sphereReflection_def,
    inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm ν v.val.val]; ring

/-- The specular reflection operator conserves normal flux. -/
theorem isFluxConservingWallReflection_specularReflectionOp {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) : IsFluxConservingWallReflection ν (specularReflectionOp hν) := fun h ↦ by
  rw [inner_normalWeightIn_eq_integral, inner_normalWeightOut_eq_integral,
    ← integral_hemisphere_refl hν (fun w : outgoingHemisphere ν ↦ |⟪w.val.val, ν⟫_ℝ| * h w)]
  exact integral_congr_ae ((specularReflectionOp_ae_eq hν h).mono fun v hv ↦ by
    simp [hv, inner_sphereReflection_self hν v.val,
      abs_of_pos (mem_incomingHemisphere_iff.mp v.property)])

/-- Any bounded wall reflection operator `P` represented by a prompt reflection kernel `p` via
`(v·ν) (P h)(v) = ∫_{S⁻_ν} |v'·ν| p(v', v) h(v') dσ(v')` conserves normal flux. -/
theorem isFluxConservingWallReflection_of_promptReflectionKernel
    {ν : EuclideanSpace ℝ (Fin n)} {p : UnitSphere n → UnitSphere n → ℝ}
    (hp : IsPromptReflectionKernel ν p)
    {P : Lp ℝ 2 (outgoingMeasure ν) →L[ℝ] Lp ℝ 2 (incomingMeasure ν)}
    (hP : ∀ h : Lp ℝ 2 (outgoingMeasure ν),
      (fun v : incomingHemisphere ν ↦ ⟪v.val.val, ν⟫_ℝ * P h v) =ᵐ[incomingMeasure ν]
        fun v ↦ ∫ v' : outgoingHemisphere ν,
          |⟪v'.val.val, ν⟫_ℝ| * p v'.val v.val * h v' ∂outgoingMeasure ν) :
    IsFluxConservingWallReflection ν P := by
  rcases hp with ⟨hp_meas, hp_nn, hp_norm⟩; intro h
  let μin := incomingMeasure ν; let μout := outgoingMeasure ν
  let F : incomingHemisphere ν × outgoingHemisphere ν → ℝ :=
    fun q ↦ |⟪q.2.val.val, ν⟫_ℝ| * p q.2.val q.1.val * h q.2
  have hF_meas : AEStronglyMeasurable F (μin.prod μout) :=
    ((((continuous_subtypeVal.comp continuous_subtypeVal).inner
      continuous_const).abs.measurable.comp measurable_snd).aestronglyMeasurable.mul
      (hp_meas.comp ((measurable_subtypeVal.comp measurable_snd).prodMk
        (measurable_subtypeVal.comp measurable_fst))).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable h).comp_snd
  have hF_fin : HasFiniteIntegral F (μin.prod μout) := by
    rw [HasFiniteIntegral, lintegral_prod_symm _ hF_meas.eNorm]
    have hinner : ∀ v' : outgoingHemisphere ν,
        ∫⁻ v : incomingHemisphere ν, ‖F (v, v')‖ₑ ∂μin =
          ‖|⟪v'.val.val, ν⟫_ℝ| * h v'‖ₑ := fun v' ↦ by
      have hp_int : Integrable (fun v : incomingHemisphere ν ↦ p v'.val v.val) μin :=
        by_contra fun hni ↦ zero_ne_one (integral_undef hni ▸ hp_norm v')
      have hp_lint : ∫⁻ v : incomingHemisphere ν, ENNReal.ofReal (p v'.val v.val) ∂μin = 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal hp_int
          (ae_of_all _ fun v ↦ hp_nn v'.val v'.property v.val v.property), hp_norm v',
          ENNReal.ofReal_one]
      have hm : Measurable (fun v : incomingHemisphere ν ↦ ENNReal.ofReal (p v'.val v.val)) :=
        ENNReal.measurable_ofReal.comp
          (hp_meas.comp (measurable_const.prodMk measurable_subtypeVal))
      have heq : (fun v : incomingHemisphere ν ↦ ‖F (v, v')‖ₑ) =
          fun v ↦ ‖|⟪v'.val.val, ν⟫_ℝ| * h v'‖ₑ * ENNReal.ofReal (p v'.val v.val) :=
        funext fun v ↦ by
        rw [show F (v, v') = (|⟪v'.val.val, ν⟫_ℝ| * h v') * p v'.val v.val by dsimp [F]; ring,
          eNorm_mul, Real.eNorm_eq_ofReal (hp_nn v'.val v'.property v.val v.property)]
      rw [heq, lintegral_const_mul _ hm, hp_lint, mul_one]
    simp_rw [hinner]; exact ((memLp_abs_inner_outgoing ν).integrable_mul (Lp.memLp h)).2
  have hF_int : Integrable F (μin.prod μout) := ⟨hF_meas, hF_fin⟩
  rw [inner_normalWeightIn_eq_integral, inner_normalWeightOut_eq_integral,
    integral_congr_ae (hP h), ← integral_prod F hF_int, integral_prod_symm F hF_int]
  refine integral_congr_ae (ae_of_all _ fun v' ↦ ?_); dsimp only
  rw [show (fun v : incomingHemisphere ν ↦ F (v, v')) =
    fun v ↦ (|⟪v'.val.val, ν⟫_ℝ| * h v') * p v'.val v.val from funext fun _ ↦ by dsimp [F]; ring,
    integral_const_mul, hp_norm v', mul_one]

/-! ### 4. Milne–Larsen half-space representation & current conservation -/

/-- A half-space solution family `f r : L²(S⁺_ν) →L L²(S^{n-1})` admits a Milne–Larsen
decomposition with asymptotic weight `W ∈ L²(S⁺_ν)` and decaying remainder `G r` if
`f r ℓ = ⟪W, ℓ⟫ • 1 + G r ℓ`, `‖G r ℓ‖ → 0` as `r → ∞`, and `f r 1 = 1`. -/
def HasMilneDecomposition (ν : EuclideanSpace ℝ (Fin n)) (W : Lp ℝ 2 (incomingMeasure ν))
    (G f : ℝ → Lp ℝ 2 (incomingMeasure ν) →L[ℝ] Lp ℝ 2 (sphereMeasure n)) : Prop :=
  (∀ r ℓ, f r ℓ = ⟪W, ℓ⟫_ℝ • constSphere n 1 + G r ℓ) ∧
    (∀ ℓ, Tendsto (fun r ↦ ‖G r ℓ‖) atTop (nhds 0)) ∧
    (∀ r, f r (constIn ν 1) = constSphere n 1)

@[simp, grind =] theorem hasMilneDecomposition_iff (ν : EuclideanSpace ℝ (Fin n))
    (W : Lp ℝ 2 (incomingMeasure ν))
    (G f : ℝ → Lp ℝ 2 (incomingMeasure ν) →L[ℝ] Lp ℝ 2 (sphereMeasure n)) :
    HasMilneDecomposition ν W G f ↔
      (∀ r ℓ, f r ℓ = ⟪W, ℓ⟫_ℝ • constSphere n 1 + G r ℓ) ∧
        (∀ ℓ, Tendsto (fun r ↦ ‖G r ℓ‖) atTop (nhds 0)) ∧
        (∀ r, f r (constIn ν 1) = constSphere n 1) := by rw [HasMilneDecomposition]

section Milne
variable {ν : EuclideanSpace ℝ (Fin n)} {W : Lp ℝ 2 (incomingMeasure ν)}
  {G f : ℝ → Lp ℝ 2 (incomingMeasure ν) →L[ℝ] Lp ℝ 2 (sphereMeasure n)}

/-- In any Milne–Larsen decomposition (`1 ≤ n`), `⟪W, constIn ν 1⟫ = 1`. -/
theorem HasMilneDecomposition.inner_weight_one (hn : 1 ≤ n)
    (hf : HasMilneDecomposition ν W G f) : ⟪W, constIn ν 1⟫_ℝ = 1 := by
  have hG : ∀ r, ‖G r (constIn ν 1)‖ = |1 - ⟪W, constIn ν 1⟫_ℝ| * ‖constSphere n 1‖ := fun r ↦ by
    have h1 := hf.1 r (constIn ν 1); rw [hf.2.2 r] at h1
    rw [show G r (constIn ν 1) = (1 - ⟪W, constIn ν 1⟫_ℝ) • constSphere n 1 by
      rw [sub_smul, one_smul]; exact eq_sub_of_add_eq' h1.symm, norm_smul, Real.norm_eq_abs]
  rcases mul_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds
      ((hf.2.1 (constIn ν 1)).congr hG)) with habs | hnorm
  · linarith [abs_eq_zero.mp habs]
  · exact absurd (norm_eq_zero.mp hnorm) (constSphere_one_ne_zero hn)

/-- In any Milne–Larsen decomposition (`1 ≤ n`), the decaying remainder vanishes on `1`. -/
theorem HasMilneDecomposition.remainder_one_eq_zero (hn : 1 ≤ n)
    (hf : HasMilneDecomposition ν W G f) (r : ℝ) : G r (constIn ν 1) = 0 := by
  have h1 := hf.1 r (constIn ν 1); rw [hf.2.2 r, hf.inner_weight_one hn, one_smul] at h1
  simpa using (congrArg (· - constSphere n 1) h1).symm

/-- In any Milne–Larsen decomposition (`1 ≤ n`), `‖f r ℓ‖ → 0` as `r → ∞` iff `⟪W, ℓ⟫ = 0`. -/
theorem HasMilneDecomposition.tendsto_zero_iff (hn : 1 ≤ n)
    (hf : HasMilneDecomposition ν W G f) (ℓ : Lp ℝ 2 (incomingMeasure ν)) :
    Tendsto (fun r ↦ ‖f r ℓ‖) atTop (nhds 0) ↔ ⟪W, ℓ⟫_ℝ = 0 := by
  refine ⟨fun ht ↦ ?_, fun hW ↦ (hf.2.1 ℓ).congr fun r ↦ by rw [hf.1 r ℓ, hW, zero_smul, zero_add]⟩
  have hle : ∀ r, ‖⟪W, ℓ⟫_ℝ • constSphere n 1‖ ≤ ‖f r ℓ‖ + ‖G r ℓ‖ := fun r ↦ by
    rw [eq_sub_of_add_eq (hf.1 r ℓ).symm]; exact norm_sub_le (f r ℓ) (G r ℓ)
  exact (smul_eq_zero.mp (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa only [add_zero] using ht.add (hf.2.1 ℓ)) (Eventually.of_forall hle)))).resolve_right
    (constSphere_one_ne_zero hn)

/-- If a Milne–Larsen half-space solution has constant normal current for `r ≥ 0`, then its
boundary normal current at `r = 0` vanishes. -/
theorem integral_sphere_normal_mul_eq_zero_of_milne (hf : HasMilneDecomposition ν W G f)
    (ℓ : Lp ℝ 2 (incomingMeasure ν))
    (hconst : ∀ r ≥ 0, ∫ v, ⟪v.val, ν⟫_ℝ * (f r ℓ) v ∂sphereMeasure n =
      ∫ v, ⟪v.val, ν⟫_ℝ * (f 0 ℓ) v ∂sphereMeasure n) :
    ∫ v, ⟪v.val, ν⟫_ℝ * (f 0 ℓ) v ∂sphereMeasure n = 0 := by
  let ξ : Lp ℝ 2 (sphereMeasure n) := (memLp_inner_sphere ν).toLp (fun v ↦ ⟪v.val, ν⟫_ℝ)
  have hinner_eq : ∀ g : Lp ℝ 2 (sphereMeasure n),
      ⟪ξ, g⟫_ℝ = ∫ v, ⟪v.val, ν⟫_ℝ * g v ∂sphereMeasure n := fun g ↦
    (L2.inner_def _ _).trans (integral_congr_ae <| (memLp_inner_sphere ν).coeFn_toLp.mono fun _ hv ↦
      by dsimp only; rw [hv, RCLike.inner_apply, conj_trivial, mul_comm])
  have hξ1 : ⟪ξ, constSphere n 1⟫_ℝ = 0 := (hinner_eq _).trans
    ((integral_congr_ae ((constSphere_ae_eq n 1).mono fun _ hv ↦ by simp [hv])).trans
      (integral_sphere_inner_eq_zero ν))
  set C := ∫ v, ⟪v.val, ν⟫_ℝ * (f 0 ℓ) v ∂sphereMeasure n
  have hbound : ∀ᶠ r in atTop, |C| ≤ ‖ξ‖ * ‖G r ℓ‖ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    rw [show C = ⟪ξ, G r ℓ⟫_ℝ by
      rw [← hconst r hr, ← hinner_eq (f r ℓ), hf.1 r ℓ, inner_add_right, inner_smul_right, hξ1,
        mul_zero, zero_add]]
    exact abs_real_inner_le_norm ξ (G r ℓ)
  exact abs_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa only [mul_zero] using (hf.2.1 ℓ).const_mul ‖ξ‖) hbound) (abs_nonneg C))

private theorem ae_comap_subtype_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) {g₁ g₂ : α → ℝ} (h : g₁ =ᵐ[μ] g₂) :
    (fun x : s ↦ g₁ x.val) =ᵐ[μ.comap Subtype.val] fun x : s ↦ g₂ x.val :=
  (⟨measurable_subtypeVal.aemeasurable, (map_comap_subtypeVal hs μ).symm ▸
    Measure.restrict_le_self.absolutelyContinuous⟩ :
    QuasiMeasurePreserving (Subtype.val : s → α) (μ.comap Subtype.val) μ).ae_eq_comp h

/-- **Current constancy implies flux-conserving albedo**: if `f` has a Milne–Larsen decomposition
with constant normal current for `r ≥ 0` and boundary traces `ℓ` on `S⁺_ν` and `R ℓ` on `S⁻_ν`,
then `R` is a flux-conserving albedo operator. -/
theorem isFluxConservingAlbedo_of_milne (hν : ν ≠ 0) (hf : HasMilneDecomposition ν W G f)
    {R : Lp ℝ 2 (incomingMeasure ν) →L[ℝ] Lp ℝ 2 (outgoingMeasure ν)}
    (hin : ∀ ℓ, (fun v : incomingHemisphere ν ↦ (f 0 ℓ) v.val) =ᵐ[incomingMeasure ν] ℓ)
    (hout : ∀ ℓ, (fun v : outgoingHemisphere ν ↦ (f 0 ℓ) v.val) =ᵐ[outgoingMeasure ν] R ℓ)
    (hconst : ∀ ℓ, ∀ r ≥ 0, ∫ v, ⟪v.val, ν⟫_ℝ * (f r ℓ) v ∂sphereMeasure n =
      ∫ v, ⟪v.val, ν⟫_ℝ * (f 0 ℓ) v ∂sphereMeasure n) :
    IsFluxConservingAlbedo ν R := by
  refine ⟨Lp.ext ?_, fun ℓ ↦ ?_⟩
  · have h0 := hout (constIn ν 1); rw [hf.2.2 0] at h0
    exact h0.symm.trans ((ae_comap_subtype_of_ae (measurableSet_outgoingHemisphere ν)
      (constSphere_ae_eq n 1)).trans (constOut_ae_eq ν 1).symm)
  · have hzero := integral_sphere_normal_mul_eq_zero_of_milne hf ℓ (hconst ℓ)
    have hint : Integrable (fun v : UnitSphere n ↦ ⟪v.val, ν⟫_ℝ * (f 0 ℓ) v) (sphereMeasure n) :=
      (memLp_inner_sphere ν).integrable_mul (Lp.memLp (f 0 ℓ))
    rw [integral_sphere_eq_add_hemispheres hν hint] at hzero
    have hin_eq : ∫ v : incomingHemisphere ν, ⟪v.val.val, ν⟫_ℝ * (f 0 ℓ) v.val ∂incomingMeasure ν =
        ⟪normalWeightIn ν, ℓ⟫_ℝ := (integral_congr_ae ((hin ℓ).mono fun _ hv ↦ by
      dsimp only at hv ⊢; rw [hv])).trans (inner_normalWeightIn_eq_integral ν ℓ).symm
    have hout_eq : ∫ v : outgoingHemisphere ν, ⟪v.val.val, ν⟫_ℝ * (f 0 ℓ) v.val ∂outgoingMeasure ν =
        -⟪normalWeightOut ν, R ℓ⟫_ℝ := by
      rw [inner_normalWeightOut_eq_integral, ← integral_neg]
      exact integral_congr_ae ((hout ℓ).mono fun v hv ↦ by
        dsimp only at hv ⊢; rw [hv, abs_of_neg (mem_outgoingHemisphere_iff.mp v.property)]; ring)
    linarith
end Milne

/-! #### Concrete rank-1 BGK Milne–Larsen witness -/

section BGK
variable (ν : EuclideanSpace ℝ (Fin n))
/-- The normalized BGK Milne weight `W_BGK = ⟪v·ν, 1⟫⁻¹ • (v·ν)` in `L²(S⁺_ν)`. -/
def bgkMilneWeight : Lp ℝ 2 (incomingMeasure ν) :=
  (⟪normalWeightIn ν, constIn ν 1⟫_ℝ)⁻¹ • normalWeightIn ν

theorem bgkMilneWeight_def :
    bgkMilneWeight ν = (⟪normalWeightIn ν, constIn ν 1⟫_ℝ)⁻¹ • normalWeightIn ν := by
  rw [bgkMilneWeight]

/-- The rank-1 BGK albedo operator `R_BGK ℓ = ⟪W_BGK, ℓ⟫ • 1` from `L²(S⁺_ν)` to `L²(S⁻_ν)`. -/
def bgkAlbedoOp : Lp ℝ 2 (incomingMeasure ν) →L[ℝ] Lp ℝ 2 (outgoingMeasure ν) :=
  (innerSL ℝ (bgkMilneWeight ν)).smulRight (constOut ν 1)

theorem bgkAlbedoOp_def :
    bgkAlbedoOp ν = (innerSL ℝ (bgkMilneWeight ν)).smulRight (constOut ν 1) := by rw [bgkAlbedoOp]

@[simp, grind =] theorem bgkAlbedoOp_apply (ℓ : Lp ℝ 2 (incomingMeasure ν)) :
    bgkAlbedoOp ν ℓ = ⟪bgkMilneWeight ν, ℓ⟫_ℝ • constOut ν 1 := by rw [bgkAlbedoOp_def]; rfl

/-- The exponentially decaying BGK remainder operator `G_BGK(r)`. -/
def bgkRemainderOp (r : ℝ) : Lp ℝ 2 (incomingMeasure ν) →L[ℝ] Lp ℝ 2 (sphereMeasure n) :=
  Real.exp (-r) •
    (innerSL ℝ (constIn ν 1 - ‖constIn ν 1‖ ^ 2 • bgkMilneWeight ν)).smulRight (constSphere n 1)

/-- The concrete BGK Milne–Larsen half-space solution operator
`f_BGK(r) ℓ = ⟪W_BGK, ℓ⟫ • 1 + G_BGK(r) ℓ`. -/
def bgkMilneOp (r : ℝ) : Lp ℝ 2 (incomingMeasure ν) →L[ℝ] Lp ℝ 2 (sphereMeasure n) :=
  (innerSL ℝ (bgkMilneWeight ν)).smulRight (constSphere n 1) + bgkRemainderOp ν r

/-- The rank-1 operator `bgkAlbedoOp ν` is compact. -/
theorem isCompactOperator_bgkAlbedoOp : IsCompactOperator (bgkAlbedoOp ν) :=
  LinearMap.HasFiniteRange.isCompactOperator <| Submodule.FG.of_le
    (Submodule.fg_span_singleton (constOut ν 1)) fun _ ⟨_, h⟩ ↦
      h ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
end BGK

/-- For `1 ≤ n` and `‖ν‖ = 1`, `⟪bgkMilneWeight ν, constIn ν 1⟫ = 1`. -/
theorem inner_bgkMilneWeight_constIn_one (hn : 1 ≤ n) {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) : ⟪bgkMilneWeight ν, constIn ν 1⟫_ℝ = 1 := by
  rw [bgkMilneWeight_def, inner_smul_left, RCLike.conj_to_real]
  exact inv_mul_cancel₀ (inner_normalWeightIn_constIn_one_pos hn hν).ne'

/-- For `1 ≤ n` and `‖ν‖ = 1`, `bgkMilneOp ν` satisfies `HasMilneDecomposition`. -/
theorem hasMilneDecomposition_bgkMilneOp (hn : 1 ≤ n) {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) :
    HasMilneDecomposition ν (bgkMilneWeight ν) (bgkRemainderOp ν) (bgkMilneOp ν) := by
  refine ⟨fun _ _ ↦ by rw [bgkMilneOp]; rfl, fun ℓ ↦ ?_, fun r ↦ ?_⟩
  · simp_rw [bgkRemainderOp, smul_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    simpa only [Function.comp_def, zero_mul] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const _
  · rw [bgkMilneOp, bgkRemainderOp]
    change ⟪bgkMilneWeight ν, constIn ν 1⟫_ℝ • constSphere n 1 +
      Real.exp (-r) • (⟪constIn ν 1 - ‖constIn ν 1‖ ^ 2 • bgkMilneWeight ν, constIn ν 1⟫_ℝ •
        constSphere n 1) = constSphere n 1
    rw [inner_sub_left, real_inner_self_eq_norm_sq, inner_smul_left, RCLike.conj_to_real,
      inner_bgkMilneWeight_constIn_one hn hν, mul_one, sub_self, zero_smul, smul_zero, add_zero,
      one_smul]

/-- For `1 ≤ n` and `‖ν‖ = 1`, `bgkAlbedoOp ν` is a flux-conserving albedo operator. -/
theorem isFluxConservingAlbedo_bgkAlbedoOp (hn : 1 ≤ n) {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) : IsFluxConservingAlbedo ν (bgkAlbedoOp ν) := by
  refine ⟨by rw [bgkAlbedoOp_apply, inner_bgkMilneWeight_constIn_one hn hν, one_smul], fun ℓ ↦ ?_⟩
  rw [bgkAlbedoOp_apply, inner_smul_right, inner_normalWeightOut_constOut_one_eq hν,
    bgkMilneWeight_def, inner_smul_left, RCLike.conj_to_real]
  have hpos := (inner_normalWeightIn_constIn_one_pos hn hν).ne'; field_simp

/-! ### 5. Composite operator `I - P ∘L R`, adjoint kernel, Fredholm solvability, and wall flux -/

section Composite
variable {ν : EuclideanSpace ℝ (Fin n)}
  {P : Lp ℝ 2 (outgoingMeasure ν) →L[ℝ] Lp ℝ 2 (incomingMeasure ν)}
  {R : Lp ℝ 2 (incomingMeasure ν) →L[ℝ] Lp ℝ 2 (outgoingMeasure ν)}
/-- The composite boundary operator `I - P ∘L R` on `L²(S⁺_ν)`. -/
def compositeBoundaryOp (P : Lp ℝ 2 (outgoingMeasure ν) →L[ℝ] Lp ℝ 2 (incomingMeasure ν))
    (R : Lp ℝ 2 (incomingMeasure ν) →L[ℝ] Lp ℝ 2 (outgoingMeasure ν)) :
    Lp ℝ 2 (incomingMeasure ν) →L[ℝ] Lp ℝ 2 (incomingMeasure ν) := 1 - P.comp R

theorem compositeBoundaryOp_def (P : Lp ℝ 2 (outgoingMeasure ν) →L[ℝ] Lp ℝ 2 (incomingMeasure ν))
    (R : Lp ℝ 2 (incomingMeasure ν) →L[ℝ] Lp ℝ 2 (outgoingMeasure ν)) :
    compositeBoundaryOp P R = 1 - P.comp R := by rw [compositeBoundaryOp]

@[simp, grind =] theorem compositeBoundaryOp_apply
    (P : Lp ℝ 2 (outgoingMeasure ν) →L[ℝ] Lp ℝ 2 (incomingMeasure ν))
    (R : Lp ℝ 2 (incomingMeasure ν) →L[ℝ] Lp ℝ 2 (outgoingMeasure ν))
    (g : Lp ℝ 2 (incomingMeasure ν)) :
    compositeBoundaryOp P R g = g - P (R g) := by rw [compositeBoundaryOp_def]; rfl

/-- When both `R` and `P` conserve normal flux, `normalWeightIn ν` is orthogonal to the range of
`compositeBoundaryOp P R`. -/
theorem inner_normalWeightIn_compositeBoundaryOp (hP : IsFluxConservingWallReflection ν P)
    (hR : IsFluxConservingAlbedo ν R) (g : Lp ℝ 2 (incomingMeasure ν)) :
    ⟪normalWeightIn ν, compositeBoundaryOp P R g⟫_ℝ = 0 := by
  rw [compositeBoundaryOp_apply, inner_sub_right, hP (R g), hR.2 g, sub_self]

/-- Literal Hilbert adjoint kernel theorem: `normalWeightIn ν ∈ ker ((I - P ∘L R)†)`. -/
theorem adjoint_compositeBoundaryOp_normalWeightIn (hP : IsFluxConservingWallReflection ν P)
    (hR : IsFluxConservingAlbedo ν R) :
    ContinuousLinearMap.adjoint (compositeBoundaryOp P R) (normalWeightIn ν) = 0 :=
  ext_inner_right ℝ fun g ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, inner_normalWeightIn_compositeBoundaryOp hP hR g,
      inner_zero_left]

/-- Shifted kernel characterization when `ker (I - P ∘L R) = ℝ ∙ Θ`. -/
theorem compositeBoundaryOp_shifted_eq_zero_iff {Θ : Lp ℝ 2 (incomingMeasure ν)}
    (hker : LinearMap.ker (compositeBoundaryOp P R).toLinearMap = Submodule.span ℝ {Θ})
    (ℓ₀ : Lp ℝ 2 (incomingMeasure ν)) (u₀ : ℝ) :
    compositeBoundaryOp P R (ℓ₀ + u₀ • constIn ν 1) = 0 ↔
      ∃ a₀ : ℝ, ℓ₀ = a₀ • Θ - u₀ • constIn ν 1 := by
  change ℓ₀ + u₀ • constIn ν 1 ∈ LinearMap.ker (compositeBoundaryOp P R).toLinearMap ↔ _
  rw [hker, Submodule.mem_span_singleton]
  exact ⟨fun ⟨a₀, ha₀⟩ ↦ ⟨a₀, eq_sub_of_add_eq ha₀.symm⟩, fun ⟨a₀, h⟩ ↦ ⟨a₀, by rw [h]; abel⟩⟩

/-- **Unique leading-order decaying trace**: when `ker (I - P ∘L R) = ℝ ∙ Θ` with
`⟪W, Θ⟫ = ⟪W, 1⟫ = 1`, the decaying boundary trace `ℓ₀` satisfying
`(I - P ∘L R)(ℓ₀ + u₀ • 1) = 0` and `⟪W, ℓ₀⟫ = 0` is uniquely `ℓ₀ = u₀ • (Θ - 1)`. -/
theorem leadingOrder_decaying_trace_iff {W Θ : Lp ℝ 2 (incomingMeasure ν)}
    (hker : LinearMap.ker (compositeBoundaryOp P R).toLinearMap = Submodule.span ℝ {Θ})
    (hWΘ : ⟪W, Θ⟫_ℝ = 1) (hW1 : ⟪W, constIn ν 1⟫_ℝ = 1)
    (ℓ₀ : Lp ℝ 2 (incomingMeasure ν)) (u₀ : ℝ) :
    (compositeBoundaryOp P R (ℓ₀ + u₀ • constIn ν 1) = 0 ∧ ⟪W, ℓ₀⟫_ℝ = 0) ↔
      ℓ₀ = u₀ • (Θ - constIn ν 1) := by
  refine ⟨fun ⟨hcomp, hW0⟩ ↦ ?_, fun h ↦ h ▸ ⟨?_, ?_⟩⟩
  · obtain ⟨a₀, rfl⟩ := (compositeBoundaryOp_shifted_eq_zero_iff hker ℓ₀ u₀).mp hcomp
    rw [inner_sub_right, inner_smul_right, inner_smul_right, hWΘ, hW1, mul_one, mul_one,
      sub_eq_zero] at hW0
    rw [hW0, smul_sub]
  · exact (compositeBoundaryOp_shifted_eq_zero_iff hker _ u₀).mpr ⟨u₀, smul_sub u₀ Θ _⟩
  · rw [inner_smul_right, inner_sub_right, hWΘ, hW1, sub_self, mul_zero]

/-- **Inhomogeneous Fredholm solvability**: when `I - P ∘L R` has closed range and
`ker ((I - P ∘L R)†) = ℝ ∙ normalWeightIn ν`, `(I - P ∘L R) x = y` is solvable iff
`⟪normalWeightIn ν, y⟫ = 0`. -/
theorem exists_compositeBoundaryOp_eq_iff
    (hclosed : IsClosed (LinearMap.range (compositeBoundaryOp P R).toLinearMap :
      Set (Lp ℝ 2 (incomingMeasure ν))))
    (hker : LinearMap.ker (ContinuousLinearMap.adjoint (compositeBoundaryOp P R)).toLinearMap =
      Submodule.span ℝ {normalWeightIn ν})
    (y : Lp ℝ 2 (incomingMeasure ν)) :
    (∃ x, compositeBoundaryOp P R x = y) ↔ ⟪normalWeightIn ν, y⟫_ℝ = 0 := by
  let T := compositeBoundaryOp P R
  have hrange : LinearMap.range T.toLinearMap =
      (LinearMap.ker (ContinuousLinearMap.adjoint T).toLinearMap)ᗮ := by
    simpa only [ContinuousLinearMap.adjoint_adjoint] using
      ContinuousLinearMap.range_adjoint_eq_orthogonal_ker_of_isClosed_range
        (ContinuousLinearMap.adjoint T)
        (ContinuousLinearMap.isClosed_range_adjoint_of_isClosed_range T hclosed)
  change y ∈ LinearMap.range T.toLinearMap ↔ _
  rw [hrange, hker, Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- If `P ∘L R` is compact, then `compositeBoundaryOp P R = I - P ∘L R` is Fredholm. -/
theorem isFredholm_compositeBoundaryOp_of_isCompact (hK : IsCompactOperator (P.comp R)) :
    ContinuousLinearMap.IsFredholm (compositeBoundaryOp P R) := by
  rw [compositeBoundaryOp_def]; exact TauCeti.isFredholm_one_sub hK

/-- If `P ∘L R` is compact, then `compositeBoundaryOp P R` has closed range. -/
theorem isClosed_range_compositeBoundaryOp_of_isCompact (hK : IsCompactOperator (P.comp R)) :
    IsClosed (LinearMap.range (compositeBoundaryOp P R).toLinearMap :
      Set (Lp ℝ 2 (incomingMeasure ν))) :=
  (isFredholm_compositeBoundaryOp_of_isCompact hK).isClosed_range
end Composite

/-- The wall-flux linear functional `J ↦ ⟪v·ν, innerVecIn ν J - P (innerVecOut ν J)⟫` associated
with a wall reflection operator `P`. -/
def wallFluxFunctional (ν : EuclideanSpace ℝ (Fin n))
    (P : Lp ℝ 2 (outgoingMeasure ν) →L[ℝ] Lp ℝ 2 (incomingMeasure ν)) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ where
  toFun J := ⟪normalWeightIn ν, innerVecIn ν J - P (innerVecOut ν J)⟫_ℝ
  map_add' _ _ := by
    simp only [innerVecIn_add, innerVecOut_add, map_add]; rw [add_sub_add_comm, inner_add_right]
  map_smul' _ _ := by simp only [innerVecIn_smul, innerVecOut_smul, map_smul, ← smul_sub,
    inner_smul_right, RingHom.id_apply, smul_eq_mul]

@[simp, grind =] theorem wallFluxFunctional_apply (ν : EuclideanSpace ℝ (Fin n))
    (P : Lp ℝ 2 (outgoingMeasure ν) →L[ℝ] Lp ℝ 2 (incomingMeasure ν))
    (J : EuclideanSpace ℝ (Fin n)) :
    wallFluxFunctional ν P J = ⟪normalWeightIn ν, innerVecIn ν J - P (innerVecOut ν J)⟫_ℝ := by
  rw [wallFluxFunctional]; rfl

/-- Exact evaluation of the wall-flux functional for specular reflection (`1 ≤ n`, `‖ν‖ = 1`):
`wallFluxFunctional ν (specularReflectionOp hν) J = (|S^{n-1}| / n) ⟪ν, J⟫`. -/
theorem wallFluxFunctional_specularReflectionOp (hn : 1 ≤ n)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (J : EuclideanSpace ℝ (Fin n)) :
    wallFluxFunctional ν (specularReflectionOp hν) J = (sphereArea n / (n : ℝ)) * ⟪ν, J⟫_ℝ := by
  rw [wallFluxFunctional_apply, specularReflectionOp_innerVecOut hν J, sub_sub_cancel,
    inner_smul_right]
  nth_rw 2 [normalWeightIn_def]; rw [inner_normalWeightIn_innerVecIn_self hn hν]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-! ### 6. Concrete nontrivial positive & negative witnesses -/

private theorem sphereMeasure_image_eq_zero_of_incomingMeasure_eq_zero
    {ν : EuclideanSpace ℝ (Fin n)} {s : Set (incomingHemisphere ν)}
    (hs : incomingMeasure ν s = 0) : sphereMeasure n (Subtype.val '' s) = 0 := by
  have hme := MeasurableEmbedding.subtypeVal (measurableSet_incomingHemisphere ν)
  have h1 : ((sphereMeasure n).comap Subtype.val) s = 0 := by rw [← incomingMeasure_def]; exact hs
  rwa [Measure.comap_apply₀ Subtype.val (sphereMeasure n) Subtype.val_injective
    (fun _ ht ↦ (hme.measurableSet_image.mpr ht).nullMeasurableSet)
    (NullMeasurableSet.of_null h1)] at h1

/-- **Positive witness (`2 ≤ n`, `‖ν‖ = 1`)**: the pair `(specularReflectionOp hν, bgkAlbedoOp ν)`
is nontrivial (`compositeBoundaryOp ≠ 0`) and satisfies every hypothesis of
`exists_compositeBoundaryOp_eq_iff`. -/
theorem specular_bgk_compositeBoundaryOp_witness (hn : 2 ≤ n)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    let P := specularReflectionOp hν
    let R := bgkAlbedoOp ν
    IsFluxConservingWallReflection ν P ∧ IsFluxConservingAlbedo ν R ∧
      IsCompactOperator (P.comp R) ∧
      IsClosed (LinearMap.range (compositeBoundaryOp P R).toLinearMap :
        Set (Lp ℝ 2 (incomingMeasure ν))) ∧
      LinearMap.ker (ContinuousLinearMap.adjoint (compositeBoundaryOp P R)).toLinearMap =
        Submodule.span ℝ {normalWeightIn ν} ∧ compositeBoundaryOp P R ≠ 0 := by
  intro P R; have hn1 : 1 ≤ n := by omega
  have hP := isFluxConservingWallReflection_specularReflectionOp hν
  have hR := isFluxConservingAlbedo_bgkAlbedoOp hn1 hν
  have hK : IsCompactOperator (P.comp R) := (isCompactOperator_bgkAlbedoOp ν).clm_comp P
  have hPR : ∀ ℓ, P (R ℓ) = ⟪bgkMilneWeight ν, ℓ⟫_ℝ • constIn ν 1 := fun ℓ ↦ by
    simp only [P, R, bgkAlbedoOp_apply, map_smul, specularReflectionOp_constOut hν]
  have hker : LinearMap.ker (ContinuousLinearMap.adjoint (compositeBoundaryOp P R)).toLinearMap =
      Submodule.span ℝ {normalWeightIn ν} := by
    refine le_antisymm (fun g hg ↦ ?_) (by
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      exact adjoint_compositeBoundaryOp_normalWeightIn hP hR)
    have hadj : ContinuousLinearMap.adjoint (compositeBoundaryOp P R) g =
        g - ⟪g, constIn ν 1⟫_ℝ • bgkMilneWeight ν := ext_inner_right ℝ fun ℓ ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left, compositeBoundaryOp_apply, hPR,
        inner_sub_right, inner_smul_right, inner_sub_left, inner_smul_left,
        RCLike.conj_to_real]; ring
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hadj, sub_eq_zero] at hg
    rw [hg, bgkMilneWeight_def, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  refine ⟨hP, hR, hK, isClosed_range_compositeBoundaryOp_of_isCompact hK, hker, fun hzero ↦ ?_⟩
  set c : ℝ := ⟪bgkMilneWeight ν, normalWeightIn ν⟫_ℝ
  have heq : normalWeightIn ν = c • constIn ν 1 := by
    have h0 : compositeBoundaryOp P R (normalWeightIn ν) = 0 := by rw [hzero, zero_apply]
    rwa [compositeBoundaryOp_apply, hPR, sub_eq_zero] at h0
  have hae : (fun v : incomingHemisphere ν ↦ ⟪v.val.val, ν⟫_ℝ) =ᵐ[incomingMeasure ν] fun _ ↦ c := by
    filter_upwards [normalWeightIn_ae_eq ν, Lp.coeFn_smul c (constIn ν 1),
      constIn_ae_eq ν 1] with _ h1 h2 h3
    rw [← h1, heq, h2, Pi.smul_apply, smul_eq_mul, h3, mul_one]
  let U : Set (UnitSphere n) := {v | 0 < ⟪v.val, ν⟫_ℝ ∧ ⟪v.val, ν⟫_ℝ ≠ c}
  have hUempty : U = ∅ := ((isOpen_incomingHemisphere ν).inter
    (isOpen_ne.preimage (continuous_subtypeVal.inner continuous_const))
      |>.measure_eq_zero_iff (sphereMeasure n)).mp
    (measure_mono_null (show U ⊆ Subtype.val '' {v : incomingHemisphere ν | ¬ ⟪v.val.val, ν⟫_ℝ = c}
      from fun v ⟨h1, h2⟩ ↦ ⟨⟨v, mem_incomingHemisphere_iff.mpr h1⟩, h2, rfl⟩)
      (sphereMeasure_image_eq_zero_of_incomingMeasure_eq_zero
        (by rwa [Filter.EventuallyEq, ae_iff] at hae)))
  have hall : ∀ v : UnitSphere n, 0 < ⟪v.val, ν⟫_ℝ → ⟪v.val, ν⟫_ℝ = c := fun v hv ↦
    by_contra fun hne ↦ Set.notMem_empty v (hUempty ▸ ⟨hv, hne⟩)
  have hdim : 0 < Module.finrank ℝ (Submodule.span ℝ {ν})ᗮ := by
    have htot := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {ν})
    rw [finrank_euclideanSpace_fin, finrank_span_singleton (fun h ↦ by simp [h] at hν)] at htot
    omega
  have : Nontrivial (Submodule.span ℝ {ν})ᗮ := Module.nontrivial_of_finrank_pos hdim
  obtain ⟨⟨w₀, hw₀H⟩, hw₀_ne⟩ := exists_ne (0 : (Submodule.span ℝ {ν})ᗮ)
  let w : EuclideanSpace ℝ (Fin n) := ‖w₀‖⁻¹ • w₀
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀
      (norm_ne_zero_iff.mpr fun h ↦ hw₀_ne (Subtype.ext h))]
  have hw_orth : ⟪w, ν⟫_ℝ = 0 := by
    rw [real_inner_comm ν w, inner_smul_right,
      hw₀H ν (Submodule.subset_span (Set.mem_singleton ν)), mul_zero]
  let u₂ : EuclideanSpace ℝ (Fin n) := (3 / 5 : ℝ) • ν + (4 / 5 : ℝ) • w
  have hu₂_norm : ‖u₂‖ = 1 := by
    nlinarith [norm_nonneg u₂, show ‖u₂‖ ^ 2 = 1 by
      rw [norm_add_sq_real, norm_smul, norm_smul, hν, hw_norm, inner_smul_left, inner_smul_right,
        real_inner_comm w ν, hw_orth]; norm_num]
  have hc1 : 1 = c :=
    (show ⟪ν, ν⟫_ℝ = 1 by simp [hν]) ▸ hall ⟨ν, mem_sphere_zero_iff_norm.mpr hν⟩ (by simp [hν])
  have hc2 : (3 / 5 : ℝ) = c :=
    (show ⟪u₂, ν⟫_ℝ = 3 / 5 by simp [u₂, inner_add_left, inner_smul_left, hν, hw_orth]) ▸
      hall ⟨u₂, mem_sphere_zero_iff_norm.mpr hu₂_norm⟩
        (by simp [u₂, inner_add_left, inner_smul_left, hν, hw_orth])
  linarith

/-- **Negative witness**: the zero operator `0 : L²(S⁺_ν) →L L²(S⁻_ν)` is not a flux-conserving
albedo operator for any `1 ≤ n` and `‖ν‖ = 1`. -/
theorem not_isFluxConservingAlbedo_zero (hn : 1 ≤ n) {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) :
    ¬ IsFluxConservingAlbedo ν
        (0 : Lp ℝ 2 (incomingMeasure ν) →L[ℝ] Lp ℝ 2 (outgoingMeasure ν)) := fun h ↦ by
  have h1 := h.2 (constIn ν 1); rw [zero_apply, inner_zero_right] at h1
  linarith [inner_normalWeightIn_constIn_one_pos hn hν]

/-- **Negative witness**: the zero operator `0 : L²(S⁻_ν) →L L²(S⁺_ν)` is not a flux-conserving
wall reflection operator for any `1 ≤ n` and `‖ν‖ = 1`. -/
theorem not_isFluxConservingWallReflection_zero (hn : 1 ≤ n) {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) :
    ¬ IsFluxConservingWallReflection ν
        (0 : Lp ℝ 2 (outgoingMeasure ν) →L[ℝ] Lp ℝ 2 (incomingMeasure ν)) := fun h ↦ by
  have h1 := h (constOut ν 1)
  rw [zero_apply, inner_zero_right, inner_normalWeightOut_constOut_one_eq hν] at h1
  linarith [inner_normalWeightIn_constIn_one_pos hn hν]

/-- **Negative witness**: the zero family does not admit a Milne–Larsen decomposition (`1 ≤ n`). -/
theorem not_hasMilneDecomposition_zero (hn : 1 ≤ n) (ν : EuclideanSpace ℝ (Fin n)) :
    ¬ HasMilneDecomposition ν 0 0 0 := fun h ↦
  constSphere_one_ne_zero hn (by simpa using (h.2.2 0).symm)

/-- **Negative witness**: the zero kernel is not a prompt wall reflection kernel (`‖ν‖ = 1`). -/
theorem not_isPromptReflectionKernel_zero {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    ¬ IsPromptReflectionKernel ν (fun _ _ ↦ 0) := fun h ↦ by
  let v' : outgoingHemisphere ν :=
    ⟨⟨-ν, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, hν])⟩,
      mem_outgoingHemisphere_iff.mpr (by
        rw [inner_neg_left, real_inner_self_eq_norm_sq, hν]; norm_num)⟩
  have h1 := h.2.2 v'
  simp only [integral_zero] at h1
  exact zero_ne_one h1

/-- The Maxwell diffuse wall reflection kernel `p_diff(v', v) = ⟪v·ν, 1⟫⁻¹ max(⟪v, ν⟫, 0)`. -/
def diffuseReflectionKernel (ν : EuclideanSpace ℝ (Fin n)) : UnitSphere n → UnitSphere n → ℝ :=
  fun _ v ↦ (⟪normalWeightIn ν, constIn ν 1⟫_ℝ)⁻¹ * max ⟪v.val, ν⟫_ℝ 0

theorem diffuseReflectionKernel_def (ν : EuclideanSpace ℝ (Fin n)) :
    diffuseReflectionKernel ν =
      fun _ v ↦ (⟪normalWeightIn ν, constIn ν 1⟫_ℝ)⁻¹ * max ⟪v.val, ν⟫_ℝ 0 := by
  unfold diffuseReflectionKernel; rfl

@[simp, grind =] theorem diffuseReflectionKernel_apply (ν : EuclideanSpace ℝ (Fin n))
    (v' v : UnitSphere n) :
    diffuseReflectionKernel ν v' v =
      (⟪normalWeightIn ν, constIn ν 1⟫_ℝ)⁻¹ * max ⟪v.val, ν⟫_ℝ 0 := by
  rw [diffuseReflectionKernel_def]

/-- The rank-1 Maxwell diffuse wall reflection operator `P_diff h = (⟪v·ν, 1⟫⁻¹ ⟪|v·ν|, h⟫) • 1`. -/
def diffuseReflectionOp (ν : EuclideanSpace ℝ (Fin n)) :
    Lp ℝ 2 (outgoingMeasure ν) →L[ℝ] Lp ℝ 2 (incomingMeasure ν) :=
  ((⟪normalWeightIn ν, constIn ν 1⟫_ℝ)⁻¹ • innerSL ℝ (normalWeightOut ν)).smulRight (constIn ν 1)

theorem diffuseReflectionOp_def (ν : EuclideanSpace ℝ (Fin n)) :
    diffuseReflectionOp ν =
      ((⟪normalWeightIn ν, constIn ν 1⟫_ℝ)⁻¹ • innerSL ℝ (normalWeightOut ν)).smulRight
        (constIn ν 1) := by rw [diffuseReflectionOp]

@[simp, grind =] theorem diffuseReflectionOp_apply (ν : EuclideanSpace ℝ (Fin n))
    (h : Lp ℝ 2 (outgoingMeasure ν)) :
    diffuseReflectionOp ν h =
      ((⟪normalWeightIn ν, constIn ν 1⟫_ℝ)⁻¹ * ⟪normalWeightOut ν, h⟫_ℝ) • constIn ν 1 := by
  rw [diffuseReflectionOp_def]; rfl

/-- **Positive witness (`1 ≤ n`, `‖ν‖ = 1`)**: the Maxwell diffuse reflection kernel satisfies
`IsPromptReflectionKernel`. -/
theorem isPromptReflectionKernel_diffuseReflectionKernel (hn : 1 ≤ n)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    IsPromptReflectionKernel ν (diffuseReflectionKernel ν) := by
  have hpos := inner_normalWeightIn_constIn_one_pos hn hν
  refine ⟨(continuous_const.mul
      (((continuous_subtypeVal.comp continuous_snd).inner continuous_const).max
        continuous_const)).measurable,
    fun _ _ _ _ ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (le_max_right _ _), fun v' ↦ ?_⟩
  have hcongr : (fun v : incomingHemisphere ν ↦ diffuseReflectionKernel ν v'.val v.val) =
      fun v ↦ (⟪normalWeightIn ν, constIn ν 1⟫_ℝ)⁻¹ * ⟪v.val.val, ν⟫_ℝ := funext fun v ↦ by
    rw [diffuseReflectionKernel_apply, max_eq_left (mem_incomingHemisphere_iff.mp v.property).le]
  have hint : ∫ v : incomingHemisphere ν, ⟪v.val.val, ν⟫_ℝ ∂incomingMeasure ν =
      ⟪normalWeightIn ν, constIn ν 1⟫_ℝ := by
    rw [inner_normalWeightIn_eq_integral]
    exact integral_congr_ae ((constIn_ae_eq ν 1).mono fun _ hv ↦ by simp [hv])
  rw [hcongr, integral_const_mul, hint, inv_mul_cancel₀ hpos.ne']

/-- Integral-kernel representation of `diffuseReflectionOp ν` by `diffuseReflectionKernel ν`. -/
theorem diffuseReflectionOp_integral_rep (ν : EuclideanSpace ℝ (Fin n))
    (h : Lp ℝ 2 (outgoingMeasure ν)) :
    (fun v : incomingHemisphere ν ↦ ⟪v.val.val, ν⟫_ℝ * diffuseReflectionOp ν h v) =ᵐ[
        incomingMeasure ν]
      fun v ↦ ∫ v' : outgoingHemisphere ν,
        |⟪v'.val.val, ν⟫_ℝ| * diffuseReflectionKernel ν v'.val v.val * h v' ∂outgoingMeasure ν := by
  set c : ℝ := (⟪normalWeightIn ν, constIn ν 1⟫_ℝ)⁻¹ * ⟪normalWeightOut ν, h⟫_ℝ
  filter_upwards [Lp.coeFn_smul c (constIn ν 1), constIn_ae_eq ν 1] with v hsmul h1
  rw [diffuseReflectionOp_apply, hsmul, Pi.smul_apply, smul_eq_mul, h1, mul_one]
  have hrhs : (fun v' : outgoingHemisphere ν ↦
      |⟪v'.val.val, ν⟫_ℝ| * diffuseReflectionKernel ν v'.val v.val * h v') =
      fun v' ↦ ((⟪normalWeightIn ν, constIn ν 1⟫_ℝ)⁻¹ * ⟪v.val.val, ν⟫_ℝ) *
        (|⟪v'.val.val, ν⟫_ℝ| * h v') := funext fun v' ↦ by
    rw [diffuseReflectionKernel_apply,
      max_eq_left (mem_incomingHemisphere_iff.mp v.property).le]; ring
  rw [hrhs, integral_const_mul, ← inner_normalWeightOut_eq_integral ν h]; simp only [c]; ring

/-- **Positive active witness (`1 ≤ n`, `‖ν‖ = 1`)**: `diffuseReflectionOp ν` conserves normal flux
via `isFluxConservingWallReflection_of_promptReflectionKernel`. -/
theorem isFluxConservingWallReflection_diffuseReflectionOp (hn : 1 ≤ n)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    IsFluxConservingWallReflection ν (diffuseReflectionOp ν) :=
  isFluxConservingWallReflection_of_promptReflectionKernel
    (isPromptReflectionKernel_diffuseReflectionKernel hn hν)
    (diffuseReflectionOp_integral_rep ν)

end KineticTransport
