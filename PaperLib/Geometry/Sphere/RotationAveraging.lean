module

public import PaperLib.Geometry.Convex.OrthogonalGroup
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Special Orthogonal Transitivity, Haar Evaluation, and Spherical Configuration Averaging

This module develops reusable mathematical infrastructure for the special orthogonal subgroup
`Convex.specialOrthogonalSubgroup E` of `E ≃ₗᵢ[ℝ] E`, its normalized Borel Haar probability
measure `Convex.specialOrthogonalHaarMeasure E`, the Haar orbit-evaluation pushforward law onto
`TauCeti.Probability.uniformSphereMeasure E`, Katona's finite-configuration double-counting bounds
on the unit sphere, and Tonelli subspace-slice averaging along linear isometric embeddings:

- **Special orthogonal subgroup and normalized Haar measure**: `Convex.specialOrthogonalSubgroup E`
  (`{g : E ≃ₗᵢ[ℝ] E | LinearMap.det g.toLinearMap = 1}`), operator-norm continuity of
  `g ↦ LinearMap.det g.toLinearMap` (`Convex.continuous_det_toLinearMap`), closedness in `O(E)`
  (`Convex.isClosedOrthogonalSubgroup_specialOrthogonalSubgroup`), the normalized bi-invariant
  Borel Haar probability measure `Convex.specialOrthogonalHaarMeasure E` with
  `IsProbabilityMeasure`, `IsMulLeftInvariant`, `IsMulRightInvariant`, and `IsOpenPosMeasure`
  instances, and the matrix group isomorphism `EuclideanSpace.specialOrthogonalMulEquiv d`
  identifying `Matrix.specialOrthogonalGroup (Fin d) ℝ` with
  `Convex.specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin d))`.
- **Unit-sphere transitivity and 1D obstruction**: transitivity of `O(E)` on
  `Metric.sphere (0 : E) 1` (`Convex.exists_toHomeomorphSphere_eq`), transitivity of `SO(E)` on
  `Metric.sphere (0 : E) 1` when `2 ≤ Module.finrank ℝ E`
  (`Convex.exists_mem_specialOrthogonalSubgroup_toHomeomorphSphere_eq`), and failure of `SO(ℝ¹)`
  transitivity on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1`
  (`Convex.not_transitive_specialOrthogonalSubgroup_finOne`).
- **Haar orbit-evaluation law**: for any closed subgroup `G ≤ O(E)` acting transitively on
  `Metric.sphere (0 : E) 1` and any `v : Metric.sphere (0 : E) 1`, pushing `hG.haarMeasure`
  forward along `g ↦ Convex.toHomeomorphSphere g.1 v` yields
  `TauCeti.Probability.uniformSphereMeasure E`
  (`Convex.IsClosedOrthogonalSubgroup.map_haarMeasure_toHomeomorphSphere`), with specializations
  and measurable preimage identities for `O(E)` and (`2 ≤ Module.finrank ℝ E`) `SO(E)`.
- **Katona finite-configuration and subspace-slice averaging**: exact Haar expectations and upper
  bounds `(uniformSphereMeasure E).real A ≤ M / |F|` for indexed finite configurations
  (`[Fintype ι]`), finite subsets (`Set.Finite` + `Set.ncard`), and `Finset`s with zero `Decidable`
  binders, plus Tonelli slice-averaging
  `∫⁻ g, uniformSphereMeasure F ((g ∘ ι)⁻¹(A)) ∂ν = uniformSphereMeasure E A`
  (`Convex.lintegral_orthogonalHaarMeasure_uniformSphereMeasure_preimage`,
  `Convex.lintegral_specialOrthogonalHaarMeasure_uniformSphereMeasure_preimage`) and real-valued
  slice upper bounds (`Convex.uniformSphereMeasure_real_le_of_forall_isometry_preimage_le`,
  `Convex.uniformSphereMeasure_real_le_of_forall_specialOrthogonal_isometry_preimage_le`).

## Main declarations

- `Convex.specialOrthogonalSubgroup`, `Convex.specialOrthogonalSubgroup_def`,
  `Convex.mem_specialOrthogonalSubgroup`, `Convex.continuous_det_toLinearMap`,
  `Convex.isClosedOrthogonalSubgroup_specialOrthogonalSubgroup`
- `Convex.specialOrthogonalHaarMeasure`, `Convex.specialOrthogonalHaarMeasure_def`,
  `Convex.instIsProbabilityMeasureSpecialOrthogonalHaarMeasure`,
  `Convex.instIsMulLeftInvariantSpecialOrthogonalHaarMeasure`,
  `Convex.instIsMulRightInvariantSpecialOrthogonalHaarMeasure`,
  `Convex.instIsOpenPosMeasureSpecialOrthogonalHaarMeasure`
- `EuclideanSpace.specialOrthogonalMulEquiv`, `EuclideanSpace.coe_specialOrthogonalMulEquiv`,
  `EuclideanSpace.specialOrthogonalMulEquiv_apply`,
  `EuclideanSpace.coe_specialOrthogonalMulEquiv_symm_apply`
- `Convex.exists_toHomeomorphSphere_eq`,
  `Convex.exists_mem_specialOrthogonalSubgroup_toHomeomorphSphere_eq`,
  `Convex.not_transitive_specialOrthogonalSubgroup_finOne`
- `Convex.isGroupInvariantMeasure_uniformSphereMeasure`,
  `Convex.IsClosedOrthogonalSubgroup.map_haarMeasure_toHomeomorphSphere`,
  `Convex.IsClosedOrthogonalSubgroup.haarMeasure_toHomeomorphSphere_mem`,
  `Convex.map_orthogonalHaarMeasure_toHomeomorphSphere`,
  `Convex.map_specialOrthogonalHaarMeasure_toHomeomorphSphere`,
  `Convex.orthogonalHaarMeasure_toHomeomorphSphere_mem`,
  `Convex.specialOrthogonalHaarMeasure_toHomeomorphSphere_mem`
- `Convex.IsClosedOrthogonalSubgroup.integral_haarMeasure_ncard_toHomeomorphSphere_mem`,
  `Convex.IsClosedOrthogonalSubgroup.uniformSphereMeasure_real_le_of_fintype_ncard_le`,
  `Convex.IsClosedOrthogonalSubgroup.uniformSphereMeasure_real_le_of_ncard_le`,
  `Convex.integral_orthogonalHaarMeasure_ncard_toHomeomorphSphere_mem`,
  `Convex.uniformSphereMeasure_real_le_of_forall_orthogonal_fintype_ncard_le`,
  `Convex.uniformSphereMeasure_real_le_of_forall_orthogonal_ncard_le`,
  `Convex.uniformSphereMeasure_real_le_of_forall_orthogonal_finset_ncard_le`,
  `Convex.integral_specialOrthogonalHaarMeasure_ncard_toHomeomorphSphere_mem`,
  `Convex.uniformSphereMeasure_real_le_of_forall_specialOrthogonal_fintype_ncard_le`,
  `Convex.uniformSphereMeasure_real_le_of_forall_specialOrthogonal_ncard_le`,
  `Convex.uniformSphereMeasure_real_le_of_forall_specialOrthogonal_finset_ncard_le`
- `Convex.IsClosedOrthogonalSubgroup.lintegral_haarMeasure_uniformSphereMeasure_preimage`,
  `Convex.lintegral_orthogonalHaarMeasure_uniformSphereMeasure_preimage`,
  `Convex.lintegral_specialOrthogonalHaarMeasure_uniformSphereMeasure_preimage`,
  `Convex.uniformSphereMeasure_real_le_of_forall_isometry_preimage_le`,
  `Convex.uniformSphereMeasure_real_le_of_forall_specialOrthogonal_isometry_preimage_le`,
  `Convex.map_specialOrthogonalHaarMeasure_toHomeomorphSphere_finOne_ne`,
  `Convex.uniformSphereMeasure_real_openHemisphere_le_half_finTwo`

## References

* Hong-Jun Ge, Zixiang Xu, *The sharp asymptotic density of zero-sum-free spherical sets*,
  arXiv:2607.05099 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Metric Set Topology
open scoped Convex ENNReal Matrix RealInnerProductSpace

namespace Convex

/-! ### Special orthogonal subgroup, closedness, and normalized Haar measure -/

section SpecialOrthogonalSubgroup

/-- The special orthogonal subgroup $\mathrm{SO}(E) \le O(E)$ of a real normed space `E`,
consisting of all linear isometric equivalences `g : E ≃ₗᵢ[ℝ] E` whose underlying linear map has
determinant `1`. -/
def specialOrthogonalSubgroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Subgroup (E ≃ₗᵢ[ℝ] E) where
  carrier := {g | LinearMap.det g.toLinearMap = 1}
  mul_mem' {g h} hg hh := by
    change LinearMap.det (g * h).toLinearMap = 1
    have hcomp : (g * h).toLinearMap = g.toLinearMap.comp h.toLinearMap := rfl
    rw [hcomp, LinearMap.det_comp, hg, hh, mul_one]
  one_mem' := LinearMap.det_id
  inv_mem' {g} hg := by
    change LinearMap.det (g⁻¹).toLinearMap = 1
    have hid : g⁻¹.toLinearMap.comp g.toLinearMap = LinearMap.id := by ext x; simp
    have hmul : LinearMap.det g⁻¹.toLinearMap * LinearMap.det g.toLinearMap = 1 := by
      rw [← LinearMap.det_comp, hid, LinearMap.det_id]
    rwa [hg, mul_one] at hmul

/-- Definitional carrier identity for `Convex.specialOrthogonalSubgroup`. -/
theorem specialOrthogonalSubgroup_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (specialOrthogonalSubgroup E : Set (E ≃ₗᵢ[ℝ] E)) = {g | LinearMap.det g.toLinearMap = 1} :=
  rfl

/-- Membership criterion for `Convex.specialOrthogonalSubgroup`: `g ∈ specialOrthogonalSubgroup E`
if and only if `LinearMap.det g.toLinearMap = 1`. -/
@[simp, grind =]
theorem mem_specialOrthogonalSubgroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E ≃ₗᵢ[ℝ] E} :
    g ∈ specialOrthogonalSubgroup E ↔ LinearMap.det g.toLinearMap = 1 :=
  Iff.rfl

/-- On any finite-dimensional real normed space `E`, the linear determinant
`g ↦ LinearMap.det g.toLinearMap` is continuous on `E ≃ₗᵢ[ℝ] E` under the operator-norm
topology. -/
theorem continuous_det_toLinearMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    Continuous (fun g : E ≃ₗᵢ[ℝ] E ↦ LinearMap.det g.toLinearMap) := by
  let b := Module.finBasis ℝ E
  have hmat : Continuous (fun g : E ≃ₗᵢ[ℝ] E ↦ LinearMap.toMatrix b b g.toLinearMap) := by
    refine continuous_matrix fun i j ↦ ?_
    have heval : Continuous (fun g : E ≃ₗᵢ[ℝ] E ↦ g (b j)) :=
      continuous_linearIsometryEquiv_apply_prod.comp (continuous_id.prodMk continuous_const)
    have hrepr : Continuous b.equivFun := b.equivFun.toLinearMap.continuous_of_finiteDimensional
    have hfun : (fun g : E ≃ₗᵢ[ℝ] E ↦ LinearMap.toMatrix b b g.toLinearMap i j) =
        fun g : E ≃ₗᵢ[ℝ] E ↦ b.equivFun (g (b j)) i := by
      ext g; simp [LinearMap.toMatrix_apply]
    rw [hfun]
    exact (continuous_apply i).comp (hrepr.comp heval)
  simpa only [LinearMap.det_toMatrix] using hmat.matrix_det

/-- On any finite-dimensional real normed space `E`, `Convex.specialOrthogonalSubgroup E` is a
closed subgroup of `E ≃ₗᵢ[ℝ] E` under the operator-norm topology. -/
theorem isClosedOrthogonalSubgroup_specialOrthogonalSubgroup {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosedOrthogonalSubgroup (specialOrthogonalSubgroup E) := by
  rw [isClosedOrthogonalSubgroup_iff, specialOrthogonalSubgroup_def]
  exact isClosed_eq continuous_det_toLinearMap continuous_const

/-- The normalized Borel Haar probability measure on `Convex.specialOrthogonalSubgroup E` for a
finite-dimensional real normed space `E`. -/
noncomputable def specialOrthogonalHaarMeasure (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] : Measure (specialOrthogonalSubgroup E) :=
  (isClosedOrthogonalSubgroup_specialOrthogonalSubgroup (E := E)).haarMeasure

/-- Definitional unfolding of `Convex.specialOrthogonalHaarMeasure`. -/
theorem specialOrthogonalHaarMeasure_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    specialOrthogonalHaarMeasure E =
      (isClosedOrthogonalSubgroup_specialOrthogonalSubgroup (E := E)).haarMeasure :=
  rfl

/-- The normalized Haar measure on `Convex.specialOrthogonalSubgroup E` is a probability
measure. -/
instance instIsProbabilityMeasureSpecialOrthogonalHaarMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    IsProbabilityMeasure (specialOrthogonalHaarMeasure E) :=
  IsClosedOrthogonalSubgroup.isProbabilityMeasure_haarMeasure _

/-- The normalized Haar measure on `Convex.specialOrthogonalSubgroup E` is left-invariant. -/
instance instIsMulLeftInvariantSpecialOrthogonalHaarMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Measure.IsMulLeftInvariant (specialOrthogonalHaarMeasure E) :=
  IsClosedOrthogonalSubgroup.isMulLeftInvariant_haarMeasure _

/-- The normalized Haar measure on `Convex.specialOrthogonalSubgroup E` is right-invariant. -/
instance instIsMulRightInvariantSpecialOrthogonalHaarMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Measure.IsMulRightInvariant (specialOrthogonalHaarMeasure E) :=
  IsClosedOrthogonalSubgroup.isMulRightInvariant_haarMeasure _

/-- The normalized Haar measure on `Convex.specialOrthogonalSubgroup E` gives positive mass to
every nonempty open set. -/
instance instIsOpenPosMeasureSpecialOrthogonalHaarMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Measure.IsOpenPosMeasure (specialOrthogonalHaarMeasure E) :=
  IsClosedOrthogonalSubgroup.isOpenPosMeasure_haarMeasure _

end SpecialOrthogonalSubgroup

end Convex

/-! ### Matrix isomorphism `SO(d) ≃* SO(ℝ^d)` -/

namespace EuclideanSpace

/-- The canonical multiplicative equivalence identifying the matrix group
`Matrix.specialOrthogonalGroup (Fin d) ℝ` with
`Convex.specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin d))` via Euclidean matrix-vector
multiplication. -/
noncomputable def specialOrthogonalMulEquiv (d : ℕ) :
    Matrix.specialOrthogonalGroup (Fin d) ℝ ≃*
      Convex.specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin d)) where
  toFun M :=
    ⟨Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨M.val, M.property.1⟩, by
      rw [Convex.mem_specialOrthogonalSubgroup]
      change LinearMap.det
          (Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨M.val,
              M.property.1⟩).toLinearIsometry.toLinearMap = 1
      rw [Matrix.UnitaryGroup.det_toLinearIsometryEquiv]
      exact M.property.2⟩
  invFun g :=
    ⟨Matrix.toEuclideanLin.symm g.val.toLinearMap, by
      rw [Matrix.mem_specialOrthogonalGroup_iff]
      refine ⟨?_, ?_⟩
      · rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
        exact g.val.toMatrix_mem_unitaryGroup
          (EuclideanSpace.basisFun (Fin d) ℝ) (EuclideanSpace.basisFun (Fin d) ℝ)
      · have hlin : Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm g.val.toLinearMap) =
            g.val.toLinearMap :=
          Matrix.toEuclideanLin.apply_symm_apply _
        rw [← LinearMap.det_toLpLin (p := 2) (R := ℝ)]
        exact (congrArg LinearMap.det hlin).trans g.property⟩
  left_inv M := by
    apply Subtype.ext
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toEuclideanLin.apply_symm_apply]
    ext x
    simp [Matrix.toLpLin_apply]
  right_inv g := by
    apply Subtype.ext
    apply LinearIsometryEquiv.ext
    intro x
    change Matrix.UnitaryGroup.toLinearIsometryEquiv _ x = g.val x
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    exact LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply g.val.toLinearMap) x
  map_mul' M N := by
    apply Subtype.ext
    exact map_mul Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨M.val, M.property.1⟩ ⟨N.val,
        N.property.1⟩

/-- Coercing `EuclideanSpace.specialOrthogonalMulEquiv d M` to a linear isometric equivalence
recovers `Matrix.UnitaryGroup.toLinearIsometryEquiv`. -/
theorem coe_specialOrthogonalMulEquiv (d : ℕ) (M : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    (specialOrthogonalMulEquiv d M :
        EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) =
      Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨M.val, M.property.1⟩ :=
  rfl

/-- Applying `EuclideanSpace.specialOrthogonalMulEquiv d M` to a vector `x` computes the Euclidean
matrix-vector product `M *ᵥ x`. -/
@[simp, grind =]
theorem specialOrthogonalMulEquiv_apply (d : ℕ) (M : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (specialOrthogonalMulEquiv d M :
        EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) x =
      WithLp.toLp 2 ((M : Matrix (Fin d) (Fin d) ℝ) *ᵥ x.ofLp) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv_apply ⟨M.val, M.property.1⟩ x

/-- Coercing `(EuclideanSpace.specialOrthogonalMulEquiv d).symm g` to a matrix recovers the
standard-basis matrix of `g.1.toLinearMap`. -/
@[simp, grind =]
theorem coe_specialOrthogonalMulEquiv_symm_apply (d : ℕ)
    (g : Convex.specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin d))) :
    ((specialOrthogonalMulEquiv d).symm g : Matrix (Fin d) (Fin d) ℝ) =
      Matrix.toEuclideanLin.symm g.val.toLinearMap :=
  rfl

end EuclideanSpace

namespace Convex

/-! ### Transitivity of $O(E)$ and $\mathrm{SO}(E)$ on the unit sphere -/

section Transitivity

/-- On any real inner product space `E`, the full orthogonal group `E ≃ₗᵢ[ℝ] E` acts transitively
on the unit sphere `Metric.sphere (0 : E) 1`. -/
theorem exists_toHomeomorphSphere_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : sphere (0 : E) 1) :
    ∃ g : E ≃ₗᵢ[ℝ] E, toHomeomorphSphere g u = v := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (E ≃ₗᵢ[ℝ] E) u v
  exact ⟨g, Subtype.ext (by simpa using congrArg Subtype.val hg)⟩

/-- On any finite-dimensional real inner product space `E` of dimension `2 ≤ Module.finrank ℝ E`,
the special orthogonal subgroup `Convex.specialOrthogonalSubgroup E` acts transitively on the unit
sphere `Metric.sphere (0 : E) 1`. -/
theorem exists_mem_specialOrthogonalSubgroup_toHomeomorphSphere_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hd : 2 ≤ Module.finrank ℝ E) (u v : sphere (0 : E) 1) :
    ∃ g ∈ specialOrthogonalSubgroup E, toHomeomorphSphere g u = v := by
  obtain ⟨g₀, hg₀⟩ := exists_toHomeomorphSphere_eq u v
  have habs : |LinearMap.det g₀.toLinearMap| = 1 := by
    rw [← LinearMap.normDet_eq_abs_det]
    exact g₀.toLinearIsometry.normDet_eq_one
  rcases (abs_eq (zero_le_one' ℝ)).mp habs with hdet | hdet
  · exact ⟨g₀, hdet, hg₀⟩
  · have hv0 : (v : E) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero v
    have hperp_ne : (ℝ ∙ (v : E))ᗮ ≠ ⊥ := fun hbot ↦ by
      have hsum := (ℝ ∙ (v : E)).finrank_add_finrank_orthogonal
      rw [hbot, finrank_bot, finrank_span_singleton hv0] at hsum
      omega
    obtain ⟨w, hw_orth, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hperp_ne
    let r : E ≃ₗᵢ[ℝ] E := (ℝ ∙ w)ᗮ.reflection
    have hvw : ⟪w, (v : E)⟫ = 0 := by
      rw [real_inner_comm]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw_orth
    have hrv : r (v : E) = (v : E) :=
      TauCeti.reflection_orthogonal_singleton_eq_self_iff.mpr hvw
    have hr_det : LinearMap.det r.toLinearMap = -1 := by
      have h1 := TauCeti.linearEquiv_det_reflection_orthogonal_singleton (𝕜 := ℝ) hw0
      rwa [LinearEquiv.coe_det] at h1
    refine ⟨r * g₀, ?_, ?_⟩
    · rw [mem_specialOrthogonalSubgroup]
      change LinearMap.det (r.toLinearMap.comp g₀.toLinearMap) = 1
      rw [LinearMap.det_comp, hr_det, hdet]
      norm_num
    · rw [toHomeomorphSphere_mul, Homeomorph.trans_apply, hg₀]
      exact Subtype.ext hrv

private lemma eq_one_of_mem_specialOrthogonalSubgroup_finOne
    {g : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)}
    (hg : g ∈ specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin 1))) :
    g = 1 := by
  let g' : specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin 1)) := ⟨g, hg⟩
  let M : Matrix.specialOrthogonalGroup (Fin 1) ℝ :=
    (EuclideanSpace.specialOrthogonalMulEquiv 1).symm g'
  have hM00 : (M : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 := by
    have hdet : (M : Matrix (Fin 1) (Fin 1) ℝ).det = 1 := M.property.2
    rwa [Matrix.det_fin_one] at hdet
  have hM1 : M = 1 := by
    apply Subtype.ext
    ext i j
    fin_cases i
    fin_cases j
    exact hM00
  have hg'1 : g' = 1 := by
    calc g' = EuclideanSpace.specialOrthogonalMulEquiv 1 M :=
          ((EuclideanSpace.specialOrthogonalMulEquiv 1).apply_symm_apply g').symm
      _ = EuclideanSpace.specialOrthogonalMulEquiv 1 1 := by rw [hM1]
      _ = 1 := map_one _
  exact congrArg Subtype.val hg'1

/-- Negative sharpness witness in dimension `1`: `Convex.specialOrthogonalSubgroup` on
`EuclideanSpace ℝ (Fin 1)` does not act transitively on the unit sphere, showing that the dimension
bound `2 ≤ Module.finrank ℝ E` in
`Convex.exists_mem_specialOrthogonalSubgroup_toHomeomorphSphere_eq` is sharp. -/
theorem not_transitive_specialOrthogonalSubgroup_finOne :
    ¬ ∀ u v : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
      ∃ g ∈ specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin 1)),
        toHomeomorphSphere g u = v := by
  intro htrans
  let u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨g, hg, hgu⟩ := htrans u (-u)
  rw [eq_one_of_mem_specialOrthogonalSubgroup_finOne hg, toHomeomorphSphere_one,
    Homeomorph.refl_apply] at hgu
  have h0 : (1 : ℝ) = -1 := by
    simpa [u] using congrArg
      (fun v : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦ (v : EuclideanSpace ℝ (Fin 1)) 0) hgu
  norm_num at h0

end Transitivity

/-! ### Haar orbit-evaluation law -/

section HaarOrbitEvaluation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- On any finite-dimensional real inner product space `E`, the uniform sphere measure
`TauCeti.Probability.uniformSphereMeasure E` is `G$-invariant for every subgroup `G ≤ O(E)`. -/
theorem isGroupInvariantMeasure_uniformSphereMeasure (G : Subgroup (E ≃ₗᵢ[ℝ] E)) :
    IsGroupInvariantMeasure G (TauCeti.Probability.uniformSphereMeasure E) := by
  intro g _
  have hfun : (⇑(toHomeomorphSphere g) : sphere (0 : E) 1 → sphere (0 : E) 1) =
      Subtype.map g (fun x hx ↦ by simpa using hx) := rfl
  rw [hfun]
  exact g.map_uniformSphereMeasure

/-- **Haar Orbit-Evaluation Law**: for any closed subgroup `G ≤ O(E)` acting transitively on
`Metric.sphere (0 : E) 1` and any `v : Metric.sphere (0 : E) 1`, pushing `hG.haarMeasure` forward
along `g ↦ Convex.toHomeomorphSphere g.1 v` yields `TauCeti.Probability.uniformSphereMeasure E`. -/
theorem IsClosedOrthogonalSubgroup.map_haarMeasure_toHomeomorphSphere
    {G : Subgroup (E ≃ₗᵢ[ℝ] E)} (hG : IsClosedOrthogonalSubgroup G)
    (htrans : ∀ u w : sphere (0 : E) 1, ∃ g ∈ G, toHomeomorphSphere g u = w)
    (v : sphere (0 : E) 1) :
    hG.haarMeasure.map (fun g : G ↦ toHomeomorphSphere g.val v) =
      TauCeti.Probability.uniformSphereMeasure E := by
  have : Nontrivial E := ⟨⟨(v : E), 0, ne_zero_of_mem_sphere one_ne_zero v⟩⟩
  let ev : G → sphere (0 : E) 1 := fun g ↦ toHomeomorphSphere g.val v
  have hev_cont : Continuous ev :=
    continuous_toHomeomorphSphere_prod.comp (continuous_subtypeVal.prodMk continuous_const)
  have hev_meas : Measurable ev := hev_cont.measurable
  have hinv : IsGroupInvariantMeasure G (hG.haarMeasure.map ev) := by
    intro k hk
    rw [Measure.map_map (measurable_toHomeomorphSphere k) hev_meas]
    have hcomp : toHomeomorphSphere k ∘ ev = ev ∘ (⟨k, hk⟩ * ·) := by
      ext g
      simp [ev, Subgroup.coe_mul]
    rw [hcomp, ← Measure.map_map hev_meas (measurable_const_mul ⟨k, hk⟩), map_mul_left_eq_self]
  refine (hG.measure_eq_iff_forall_isGroupInvariantSphereFun hinv
    (isGroupInvariantMeasure_uniformSphereMeasure G)).mpr fun f hf ↦ ?_
  have hconst : ∀ u : sphere (0 : E) 1, f u = f v := fun u ↦ by
    obtain ⟨g, hg, hgu⟩ := htrans v u
    rw [← hgu, hf.apply_eq hg v]
  calc ∫ u, f u ∂(hG.haarMeasure.map ev)
      = ∫ _, f v ∂(hG.haarMeasure.map ev) := integral_congr_ae (Filter.Eventually.of_forall hconst)
    _ = f v := by simp
    _ = ∫ _, f v ∂TauCeti.Probability.uniformSphereMeasure E := by simp
    _ = ∫ u, f u ∂TauCeti.Probability.uniformSphereMeasure E :=
        (integral_congr_ae (Filter.Eventually.of_forall hconst)).symm

/-- Preimage measure form of the Haar orbit-evaluation law for a closed transitive subgroup
`G ≤ O(E)`. -/
theorem IsClosedOrthogonalSubgroup.haarMeasure_toHomeomorphSphere_mem
    {G : Subgroup (E ≃ₗᵢ[ℝ] E)} (hG : IsClosedOrthogonalSubgroup G)
    (htrans : ∀ u w : sphere (0 : E) 1, ∃ g ∈ G, toHomeomorphSphere g u = w)
    (v : sphere (0 : E) 1) {A : Set (sphere (0 : E) 1)} (hA : MeasurableSet A) :
    hG.haarMeasure {g : G | toHomeomorphSphere g.val v ∈ A} =
      TauCeti.Probability.uniformSphereMeasure E A := by
  let ev : G → sphere (0 : E) 1 := fun g ↦ toHomeomorphSphere g.val v
  have hev_meas : Measurable ev :=
    (continuous_toHomeomorphSphere_prod.comp
      (continuous_subtypeVal.prodMk continuous_const)).measurable
  calc hG.haarMeasure {g : G | toHomeomorphSphere g.val v ∈ A}
      = (hG.haarMeasure.map ev) A := (Measure.map_apply hev_meas hA).symm
    _ = TauCeti.Probability.uniformSphereMeasure E A := by
        rw [hG.map_haarMeasure_toHomeomorphSphere htrans v]

/-- **Orthogonal Haar Orbit-Evaluation Law**: for any `v : Metric.sphere (0 : E) 1`, pushing
`Convex.orthogonalHaarMeasure E` forward along `g ↦ Convex.toHomeomorphSphere g v` yields
`TauCeti.Probability.uniformSphereMeasure E`. -/
theorem map_orthogonalHaarMeasure_toHomeomorphSphere (v : sphere (0 : E) 1) :
    (orthogonalHaarMeasure E).map (fun g : E ≃ₗᵢ[ℝ] E ↦ toHomeomorphSphere g v) =
      TauCeti.Probability.uniformSphereMeasure E := by
  have : Nontrivial E := ⟨⟨(v : E), 0, ne_zero_of_mem_sphere one_ne_zero v⟩⟩
  let ev : (E ≃ₗᵢ[ℝ] E) → sphere (0 : E) 1 := fun g ↦ toHomeomorphSphere g v
  have hev_meas : Measurable ev :=
    (continuous_toHomeomorphSphere_prod.comp (continuous_id.prodMk continuous_const)).measurable
  have hinv : IsGroupInvariantMeasure ⊤ ((orthogonalHaarMeasure E).map ev) := by
    intro k _
    rw [Measure.map_map (measurable_toHomeomorphSphere k) hev_meas]
    have hcomp : toHomeomorphSphere k ∘ ev = ev ∘ (k * ·) := by
      ext g
      simp [ev]
    rw [hcomp, ← Measure.map_map hev_meas (measurable_const_mul k), map_mul_left_eq_self]
  refine (isClosedOrthogonalSubgroup_top.measure_eq_iff_forall_isGroupInvariantSphereFun hinv
    (isGroupInvariantMeasure_uniformSphereMeasure ⊤)).mpr fun f hf ↦ ?_
  have hconst : ∀ u : sphere (0 : E) 1, f u = f v := fun u ↦ by
    obtain ⟨g, hgu⟩ := exists_toHomeomorphSphere_eq v u
    rw [← hgu, hf.apply_eq (Subgroup.mem_top g) v]
  calc ∫ u, f u ∂((orthogonalHaarMeasure E).map ev)
      = ∫ _, f v ∂((orthogonalHaarMeasure E).map ev) :=
        integral_congr_ae (Filter.Eventually.of_forall hconst)
    _ = f v := by simp
    _ = ∫ _, f v ∂TauCeti.Probability.uniformSphereMeasure E := by simp
    _ = ∫ u, f u ∂TauCeti.Probability.uniformSphereMeasure E :=
        (integral_congr_ae (Filter.Eventually.of_forall hconst)).symm

/-- **Special Orthogonal Haar Orbit-Evaluation Law**: when `2 ≤ Module.finrank ℝ E`, for any
`v : Metric.sphere (0 : E) 1`, pushing `Convex.specialOrthogonalHaarMeasure E` forward along
`g ↦ Convex.toHomeomorphSphere g.1 v` yields `TauCeti.Probability.uniformSphereMeasure E`. -/
theorem map_specialOrthogonalHaarMeasure_toHomeomorphSphere (hd : 2 ≤ Module.finrank ℝ E)
    (v : sphere (0 : E) 1) :
    (specialOrthogonalHaarMeasure E).map
        (fun g : specialOrthogonalSubgroup E ↦ toHomeomorphSphere g.val v) =
      TauCeti.Probability.uniformSphereMeasure E :=
  isClosedOrthogonalSubgroup_specialOrthogonalSubgroup.map_haarMeasure_toHomeomorphSphere
    (exists_mem_specialOrthogonalSubgroup_toHomeomorphSphere_eq hd) v

/-- For any `v : Metric.sphere (0 : E) 1` and Borel measurable set `A ⊆ Metric.sphere (0 : E) 1`,
the `Convex.orthogonalHaarMeasure E` mass of `{g | Convex.toHomeomorphSphere g v ∈ A}` equals
`TauCeti.Probability.uniformSphereMeasure E A`. -/
theorem orthogonalHaarMeasure_toHomeomorphSphere_mem (v : sphere (0 : E) 1)
    {A : Set (sphere (0 : E) 1)} (hA : MeasurableSet A) :
    orthogonalHaarMeasure E {g : E ≃ₗᵢ[ℝ] E | toHomeomorphSphere g v ∈ A} =
      TauCeti.Probability.uniformSphereMeasure E A := by
  let ev : (E ≃ₗᵢ[ℝ] E) → sphere (0 : E) 1 := fun g ↦ toHomeomorphSphere g v
  have hev_meas : Measurable ev :=
    (continuous_toHomeomorphSphere_prod.comp (continuous_id.prodMk continuous_const)).measurable
  calc orthogonalHaarMeasure E {g : E ≃ₗᵢ[ℝ] E | toHomeomorphSphere g v ∈ A}
      = ((orthogonalHaarMeasure E).map ev) A := (Measure.map_apply hev_meas hA).symm
    _ = TauCeti.Probability.uniformSphereMeasure E A := by
        rw [map_orthogonalHaarMeasure_toHomeomorphSphere v]

/-- When `2 ≤ Module.finrank ℝ E`, for any `v : Metric.sphere (0 : E) 1` and Borel measurable set
`A ⊆ Metric.sphere (0 : E) 1`, the `Convex.specialOrthogonalHaarMeasure E` mass of
`{g : Convex.specialOrthogonalSubgroup E | Convex.toHomeomorphSphere g.1 v ∈ A}` equals
`TauCeti.Probability.uniformSphereMeasure E A`. -/
theorem specialOrthogonalHaarMeasure_toHomeomorphSphere_mem (hd : 2 ≤ Module.finrank ℝ E)
    (v : sphere (0 : E) 1) {A : Set (sphere (0 : E) 1)} (hA : MeasurableSet A) :
    specialOrthogonalHaarMeasure E
        {g : specialOrthogonalSubgroup E | toHomeomorphSphere g.val v ∈ A} =
      TauCeti.Probability.uniformSphereMeasure E A :=
  isClosedOrthogonalSubgroup_specialOrthogonalSubgroup.haarMeasure_toHomeomorphSphere_mem
    (exists_mem_specialOrthogonalSubgroup_toHomeomorphSphere_eq hd) v hA

end HaarOrbitEvaluation

/-! ### Katona finite-configuration averaging bounds -/

section KatonaAveraging

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma ncard_cast_eq_sum_indicator {ι : Type*} [Fintype ι] (P : ι → Prop) :
    ({i : ι | P i}.ncard : ℝ) =
      ∑ i : ι, {j : ι | P j}.indicator (fun _ ↦ (1 : ℝ)) i := by
  classical
  have hset : {i : ι | P i} = ↑(Finset.univ.filter P) := by
    ext i
    simp
  rw [hset, Set.ncard_coe_finset, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : P i <;> simp [hi]

private lemma ncard_cast_eq_sum_preimage_indicator {α ι β : Type*} [Fintype ι]
    (ev : α → ι → β) (A : Set β) :
    (fun g : α ↦ ({i : ι | ev g i ∈ A}.ncard : ℝ)) =
      fun g : α ↦ ∑ i : ι, {g' : α | ev g' i ∈ A}.indicator (fun _ ↦ (1 : ℝ)) g := by
  ext g
  rw [ncard_cast_eq_sum_indicator]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : ev g i ∈ A <;> simp [hi]

private lemma ncard_subtype_eq_ncard_inter {α : Type*} (F : Set α) (P : α → Prop) :
    {x : F | P x.val}.ncard = {v ∈ F | P v}.ncard := by
  have himg : ((↑) : F → α) '' {x : F | P x.val} = {v ∈ F | P v} := by
    ext v
    exact ⟨fun ⟨x, hx, hxv⟩ ↦ hxv ▸ ⟨x.property, hx⟩, fun ⟨hvF, hvP⟩ ↦ ⟨⟨v, hvF⟩, hvP, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- Expectation of the hit count `|{i : ι | g(f i) ∈ A}|` under the normalized Haar probability
measure of any closed subgroup `G ≤ O(E)` acting transitively on `Metric.sphere (0 : E) 1`. -/
theorem IsClosedOrthogonalSubgroup.integral_haarMeasure_ncard_toHomeomorphSphere_mem
    {ι : Type*} [Fintype ι] {G : Subgroup (E ≃ₗᵢ[ℝ] E)} (hG : IsClosedOrthogonalSubgroup G)
    (htrans : ∀ u w : sphere (0 : E) 1, ∃ g ∈ G, toHomeomorphSphere g u = w)
    (f : ι → sphere (0 : E) 1) {A : Set (sphere (0 : E) 1)} (hA : MeasurableSet A) :
    ∫ g : G, ({i : ι | toHomeomorphSphere g.val (f i) ∈ A}.ncard : ℝ) ∂hG.haarMeasure =
      (Fintype.card ι : ℝ) * (TauCeti.Probability.uniformSphereMeasure E).real A := by
  have hS_meas : ∀ i : ι, MeasurableSet {g : G | toHomeomorphSphere g.val (f i) ∈ A} := fun i ↦
    (continuous_toHomeomorphSphere_prod.comp
      (continuous_subtypeVal.prodMk continuous_const)).measurable hA
  rw [ncard_cast_eq_sum_preimage_indicator (fun g : G ↦ fun i ↦ toHomeomorphSphere g.val (f i)) A,
    integral_finsetSum _ (fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hS_meas i))]
  have hterm : ∀ i : ι, ∫ g : G,
      {g' : G | toHomeomorphSphere g'.val (f i) ∈ A}.indicator (fun _ ↦ (1 : ℝ)) g
        ∂hG.haarMeasure = (TauCeti.Probability.uniformSphereMeasure E).real A := fun i ↦ by
    rw [MeasureTheory.integral_indicator_const (1 : ℝ) (hS_meas i), smul_eq_mul, mul_one,
      Measure.real, hG.haarMeasure_toHomeomorphSphere_mem htrans (f i) hA, ← Measure.real]
  simp [hterm]

/-- **Katona Indexed-Configuration Bound** for a closed subgroup `G ≤ O(E)` acting transitively on
`Metric.sphere (0 : E) 1`: if an indexed finite family `f : ι → Metric.sphere (0 : E) 1` on a
nonempty `[Fintype ι]` lands in `A` at most `M` times under every `g ∈ G`, then
`(uniformSphereMeasure E).real A ≤ M / Fintype.card ι`. -/
theorem IsClosedOrthogonalSubgroup.uniformSphereMeasure_real_le_of_fintype_ncard_le
    {ι : Type*} [Fintype ι] [Nonempty ι] {G : Subgroup (E ≃ₗᵢ[ℝ] E)}
    (hG : IsClosedOrthogonalSubgroup G)
    (htrans : ∀ u w : sphere (0 : E) 1, ∃ g ∈ G, toHomeomorphSphere g u = w)
    (f : ι → sphere (0 : E) 1) {A : Set (sphere (0 : E) 1)} (hA : MeasurableSet A) {M : ℕ}
    (hM : ∀ g ∈ G, {i : ι | toHomeomorphSphere g (f i) ∈ A}.ncard ≤ M) :
    (TauCeti.Probability.uniformSphereMeasure E).real A ≤ (M : ℝ) / (Fintype.card ι : ℝ) := by
  have hS_meas : ∀ i : ι, MeasurableSet {g : G | toHomeomorphSphere g.val (f i) ∈ A} := fun i ↦
    (continuous_toHomeomorphSphere_prod.comp
      (continuous_subtypeVal.prodMk continuous_const)).measurable hA
  have hint : Integrable (fun g : G ↦ ({i : ι | toHomeomorphSphere g.val (f i) ∈ A}.ncard : ℝ))
      hG.haarMeasure := by
    rw [ncard_cast_eq_sum_preimage_indicator (fun g : G ↦ fun i ↦ toHomeomorphSphere g.val (f i)) A]
    exact integrable_finsetSum _ (fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hS_meas i))
  have hle : (Fintype.card ι : ℝ) * (TauCeti.Probability.uniformSphereMeasure E).real A ≤ M := by
    rw [← hG.integral_haarMeasure_ncard_toHomeomorphSphere_mem htrans f hA]
    exact (integral_mono hint (integrable_const (M : ℝ)) fun g ↦ by
      exact_mod_cast hM g.val g.property).trans_eq (by simp)
  exact (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr (by linarith)

/-- **Katona Finite-Configuration Averaging Bound** for a closed subgroup `G ≤ O(E)` acting
transitively on `Metric.sphere (0 : E) 1`: if `F` is a nonempty finite subset of the unit sphere,
`A` is Borel measurable, and `{v ∈ F | g(v) ∈ A}.ncard ≤ M` for every `g ∈ G`, then
`(uniformSphereMeasure E).real A ≤ M / F.ncard`. -/
theorem IsClosedOrthogonalSubgroup.uniformSphereMeasure_real_le_of_ncard_le
    {G : Subgroup (E ≃ₗᵢ[ℝ] E)} (hG : IsClosedOrthogonalSubgroup G)
    (htrans : ∀ u w : sphere (0 : E) 1, ∃ g ∈ G, toHomeomorphSphere g u = w)
    {F : Set (sphere (0 : E) 1)} (hF_fin : F.Finite) (hF_ne : F.Nonempty)
    {A : Set (sphere (0 : E) 1)} (hA : MeasurableSet A) {M : ℕ}
    (hM : ∀ g ∈ G, {v ∈ F | toHomeomorphSphere g v ∈ A}.ncard ≤ M) :
    (TauCeti.Probability.uniformSphereMeasure E).real A ≤ (M : ℝ) / (F.ncard : ℝ) := by
  let _ : Fintype F := hF_fin.fintype
  have : Nonempty F := hF_ne.to_subtype
  have hcard : Fintype.card F = F.ncard := by rw [← Nat.card_eq_fintype_card]; rfl
  rw [← hcard]
  refine hG.uniformSphereMeasure_real_le_of_fintype_ncard_le htrans Subtype.val hA fun g hg ↦ ?_
  rw [ncard_subtype_eq_ncard_inter F (fun v ↦ toHomeomorphSphere g v ∈ A)]
  exact hM g hg

/-- Expectation of the hit count `|{i : ι | g(f i) ∈ A}|` under `Convex.orthogonalHaarMeasure E`
for an indexed finite family `f : ι → Metric.sphere (0 : E) 1`. -/
theorem integral_orthogonalHaarMeasure_ncard_toHomeomorphSphere_mem
    {ι : Type*} [Fintype ι] (f : ι → sphere (0 : E) 1) {A : Set (sphere (0 : E) 1)}
    (hA : MeasurableSet A) :
    ∫ g : E ≃ₗᵢ[ℝ] E, ({i : ι | toHomeomorphSphere g (f i) ∈ A}.ncard : ℝ)
        ∂orthogonalHaarMeasure E =
      (Fintype.card ι : ℝ) * (TauCeti.Probability.uniformSphereMeasure E).real A := by
  have hS_meas : ∀ i : ι, MeasurableSet {g : E ≃ₗᵢ[ℝ] E | toHomeomorphSphere g (f i) ∈ A} :=
    fun i ↦ (continuous_toHomeomorphSphere_prod.comp
      (continuous_id.prodMk continuous_const)).measurable hA
  rw [ncard_cast_eq_sum_preimage_indicator
      (fun g : E ≃ₗᵢ[ℝ] E ↦ fun i ↦ toHomeomorphSphere g (f i)) A,
    integral_finsetSum _ (fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hS_meas i))]
  have hterm : ∀ i : ι, ∫ g : E ≃ₗᵢ[ℝ] E,
      {g' : E ≃ₗᵢ[ℝ] E | toHomeomorphSphere g' (f i) ∈ A}.indicator (fun _ ↦ (1 : ℝ)) g
        ∂orthogonalHaarMeasure E = (TauCeti.Probability.uniformSphereMeasure E).real A := fun i ↦ by
    rw [MeasureTheory.integral_indicator_const (1 : ℝ) (hS_meas i), smul_eq_mul, mul_one,
      Measure.real, orthogonalHaarMeasure_toHomeomorphSphere_mem (f i) hA, ← Measure.real]
  simp [hterm]

/-- Indexed-family Katona bound over the full orthogonal group `E ≃ₗᵢ[ℝ] E` (with zero `Decidable`
binders). -/
theorem uniformSphereMeasure_real_le_of_forall_orthogonal_fintype_ncard_le
    {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → sphere (0 : E) 1)
    {A : Set (sphere (0 : E) 1)} (hA : MeasurableSet A) {M : ℕ}
    (hM : ∀ g : E ≃ₗᵢ[ℝ] E, {i : ι | toHomeomorphSphere g (f i) ∈ A}.ncard ≤ M) :
    (TauCeti.Probability.uniformSphereMeasure E).real A ≤ (M : ℝ) / (Fintype.card ι : ℝ) := by
  refine isClosedOrthogonalSubgroup_top.uniformSphereMeasure_real_le_of_fintype_ncard_le
    (fun u w ↦ let ⟨g, hg⟩ := exists_toHomeomorphSphere_eq u w; ⟨g, Subgroup.mem_top g, hg⟩)
    f hA fun g _ ↦ hM g

/-- **Katona Finite-Configuration Averaging Bound** over the full orthogonal group `E ≃ₗᵢ[ℝ] E`:
if `F` is a nonempty finite subset of `Metric.sphere (0 : E) 1`, `A` is Borel measurable, and
`{v ∈ F | Convex.toHomeomorphSphere g v ∈ A}.ncard ≤ M` for every `g : E ≃ₗᵢ[ℝ] E`, then
`(TauCeti.Probability.uniformSphereMeasure E).real A ≤ M / F.ncard`. -/
theorem uniformSphereMeasure_real_le_of_forall_orthogonal_ncard_le
    {F : Set (sphere (0 : E) 1)} (hF_fin : F.Finite) (hF_ne : F.Nonempty)
    {A : Set (sphere (0 : E) 1)} (hA : MeasurableSet A) {M : ℕ}
    (hM : ∀ g : E ≃ₗᵢ[ℝ] E, {v ∈ F | toHomeomorphSphere g v ∈ A}.ncard ≤ M) :
    (TauCeti.Probability.uniformSphereMeasure E).real A ≤ (M : ℝ) / (F.ncard : ℝ) :=
  isClosedOrthogonalSubgroup_top.uniformSphereMeasure_real_le_of_ncard_le
    (fun u w ↦ let ⟨g, hg⟩ := exists_toHomeomorphSphere_eq u w; ⟨g, Subgroup.mem_top g, hg⟩)
    hF_fin hF_ne hA fun g _ ↦ hM g

/-- `Finset` convenience wrapper for
`Convex.uniformSphereMeasure_real_le_of_forall_orthogonal_ncard_le` with zero `Decidable`
binders. -/
theorem uniformSphereMeasure_real_le_of_forall_orthogonal_finset_ncard_le
    {F : Finset (sphere (0 : E) 1)} (hF_ne : F.Nonempty)
    {A : Set (sphere (0 : E) 1)} (hA : MeasurableSet A) {M : ℕ}
    (hM : ∀ g : E ≃ₗᵢ[ℝ] E,
      {v ∈ (F : Set (sphere (0 : E) 1)) | toHomeomorphSphere g v ∈ A}.ncard ≤ M) :
    (TauCeti.Probability.uniformSphereMeasure E).real A ≤ (M : ℝ) / (F.card : ℝ) := by
  have h := uniformSphereMeasure_real_le_of_forall_orthogonal_ncard_le
    F.finite_toSet hF_ne hA hM
  rwa [Set.ncard_coe_finset] at h

/-- Expectation of the hit count `|{i : ι | g(f i) ∈ A}|` under
`Convex.specialOrthogonalHaarMeasure E` when `2 ≤ Module.finrank ℝ E`. -/
theorem integral_specialOrthogonalHaarMeasure_ncard_toHomeomorphSphere_mem
    {ι : Type*} [Fintype ι] (hd : 2 ≤ Module.finrank ℝ E) (f : ι → sphere (0 : E) 1)
    {A : Set (sphere (0 : E) 1)} (hA : MeasurableSet A) :
    ∫ g : specialOrthogonalSubgroup E,
        ({i : ι | toHomeomorphSphere g.val (f i) ∈ A}.ncard : ℝ)
        ∂specialOrthogonalHaarMeasure E =
      (Fintype.card ι : ℝ) * (TauCeti.Probability.uniformSphereMeasure E).real A :=
  IsClosedOrthogonalSubgroup.integral_haarMeasure_ncard_toHomeomorphSphere_mem
    isClosedOrthogonalSubgroup_specialOrthogonalSubgroup
    (exists_mem_specialOrthogonalSubgroup_toHomeomorphSphere_eq hd) f hA

/-- Indexed-family Katona bound over `Convex.specialOrthogonalSubgroup E` when
`2 ≤ Module.finrank ℝ E` (with zero `Decidable` binders). -/
theorem uniformSphereMeasure_real_le_of_forall_specialOrthogonal_fintype_ncard_le
    {ι : Type*} [Fintype ι] [Nonempty ι] (hd : 2 ≤ Module.finrank ℝ E)
    (f : ι → sphere (0 : E) 1) {A : Set (sphere (0 : E) 1)} (hA : MeasurableSet A) {M : ℕ}
    (hM : ∀ g ∈ specialOrthogonalSubgroup E,
      {i : ι | toHomeomorphSphere g (f i) ∈ A}.ncard ≤ M) :
    (TauCeti.Probability.uniformSphereMeasure E).real A ≤ (M : ℝ) / (Fintype.card ι : ℝ) :=
  IsClosedOrthogonalSubgroup.uniformSphereMeasure_real_le_of_fintype_ncard_le
    isClosedOrthogonalSubgroup_specialOrthogonalSubgroup
    (exists_mem_specialOrthogonalSubgroup_toHomeomorphSphere_eq hd) f hA hM

/-- **Katona Finite-Configuration Averaging Bound** over `Convex.specialOrthogonalSubgroup E`: when
`2 ≤ Module.finrank ℝ E`, if `F` is a nonempty finite subset of `Metric.sphere (0 : E) 1`, `A` is
Borel measurable, and `{v ∈ F | Convex.toHomeomorphSphere g v ∈ A}.ncard ≤ M` for every
`g ∈ Convex.specialOrthogonalSubgroup E`, then
`(TauCeti.Probability.uniformSphereMeasure E).real A ≤ M / F.ncard`. -/
theorem uniformSphereMeasure_real_le_of_forall_specialOrthogonal_ncard_le
    (hd : 2 ≤ Module.finrank ℝ E) {F : Set (sphere (0 : E) 1)} (hF_fin : F.Finite)
    (hF_ne : F.Nonempty) {A : Set (sphere (0 : E) 1)} (hA : MeasurableSet A) {M : ℕ}
    (hM : ∀ g ∈ specialOrthogonalSubgroup E,
      {v ∈ F | toHomeomorphSphere g v ∈ A}.ncard ≤ M) :
    (TauCeti.Probability.uniformSphereMeasure E).real A ≤ (M : ℝ) / (F.ncard : ℝ) :=
  isClosedOrthogonalSubgroup_specialOrthogonalSubgroup.uniformSphereMeasure_real_le_of_ncard_le
    (exists_mem_specialOrthogonalSubgroup_toHomeomorphSphere_eq hd) hF_fin hF_ne hA hM

/-- `Finset` convenience wrapper for
`Convex.uniformSphereMeasure_real_le_of_forall_specialOrthogonal_ncard_le` with zero `Decidable`
binders. -/
theorem uniformSphereMeasure_real_le_of_forall_specialOrthogonal_finset_ncard_le
    (hd : 2 ≤ Module.finrank ℝ E) {F : Finset (sphere (0 : E) 1)} (hF_ne : F.Nonempty)
    {A : Set (sphere (0 : E) 1)} (hA : MeasurableSet A) {M : ℕ}
    (hM : ∀ g ∈ specialOrthogonalSubgroup E,
      {v ∈ (F : Set (sphere (0 : E) 1)) | toHomeomorphSphere g v ∈ A}.ncard ≤ M) :
    (TauCeti.Probability.uniformSphereMeasure E).real A ≤ (M : ℝ) / (F.card : ℝ) := by
  have h := uniformSphereMeasure_real_le_of_forall_specialOrthogonal_ncard_le
    hd F.finite_toSet hF_ne hA hM
  rwa [Set.ncard_coe_finset] at h

end KatonaAveraging

/-! ### Isometric subspace-slice averaging -/

section SubspaceSliceAveraging

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

private lemma lintegral_slice_of_orbit_eq [Nontrivial F] {H : Type*} [TopologicalSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] (ν : Measure H)
    [IsProbabilityMeasure ν] (act : H → E ≃ₗᵢ[ℝ] E) (hact : Continuous act)
    (ι : F →ₗᵢ[ℝ] E) {A : Set (sphere (0 : E) 1)} (hA : MeasurableSet A)
    (horb_mem : ∀ v : sphere (0 : E) 1,
      ν {h : H | toHomeomorphSphere (act h) v ∈ A} =
        TauCeti.Probability.uniformSphereMeasure E A) :
    ∫⁻ h : H, TauCeti.Probability.uniformSphereMeasure F
        (((act h).toLinearIsometry.comp ι).unitSphereMap ⁻¹' A) ∂ν =
      TauCeti.Probability.uniformSphereMeasure E A := by
  let Φ : H × sphere (0 : F) 1 → sphere (0 : E) 1 :=
    fun p ↦ toHomeomorphSphere (act p.1) (ι.unitSphereMap p.2)
  have hψ_meas : Measurable (fun p : H × sphere (0 : F) 1 ↦
      A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ p)) :=
    (measurable_const.indicator hA).comp
      (continuous_toHomeomorphSphere_prod.comp (hact.prodMap ι.continuous_unitSphereMap)).measurable
  have hslice : ∀ h : H, TauCeti.Probability.uniformSphereMeasure F
      (((act h).toLinearIsometry.comp ι).unitSphereMap ⁻¹' A) =
      ∫⁻ w : sphere (0 : F) 1, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ (h, w))
        ∂TauCeti.Probability.uniformSphereMeasure F := fun h ↦ by
    rw [← lintegral_indicator_one
      (((act h).toLinearIsometry.comp ι).continuous_unitSphereMap.measurable hA)]
    refine lintegral_congr fun w ↦ ?_
    have heq : ((act h).toLinearIsometry.comp ι).unitSphereMap w = Φ (h, w) :=
      Subtype.ext (by simp [Φ])
    by_cases hw : Φ (h, w) ∈ A <;> simp [heq, hw]
  simp_rw [hslice]
  rw [lintegral_lintegral_swap hψ_meas.aemeasurable]
  have horb : ∀ w : sphere (0 : F) 1,
      ∫⁻ h : H, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ (h, w)) ∂ν =
        TauCeti.Probability.uniformSphereMeasure E A := fun w ↦ by
    let Sw : Set H := {h : H | toHomeomorphSphere (act h) (ι.unitSphereMap w) ∈ A}
    have hSw_meas : MeasurableSet Sw :=
      (continuous_toHomeomorphSphere_prod.comp (hact.prodMk continuous_const)).measurable hA
    have hind : (fun h : H ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ (h, w))) = Sw.indicator 1 := by
      ext h; by_cases hh : toHomeomorphSphere (act h) (ι.unitSphereMap w) ∈ A <;> simp [Sw, Φ, hh]
    rw [hind, lintegral_indicator_one hSw_meas]
    exact horb_mem (ι.unitSphereMap w)
  simp_rw [horb]
  simp

/-- **Subspace-Slice Averaging Identity** for a closed subgroup `G ≤ O(E)` acting transitively on
`Metric.sphere (0 : E) 1`: for any linear isometric embedding `ι : F →ₗᵢ[ℝ] E` of a nontrivial
finite-dimensional real inner product space `F` and any Borel measurable `A ⊆ sphere (0 : E) 1`,
averaging `uniformSphereMeasure F ((g ∘ ι)⁻¹(A))` against `hG.haarMeasure` yields
`uniformSphereMeasure E A`. -/
theorem IsClosedOrthogonalSubgroup.lintegral_haarMeasure_uniformSphereMeasure_preimage
    [Nontrivial F] {G : Subgroup (E ≃ₗᵢ[ℝ] E)} (hG : IsClosedOrthogonalSubgroup G)
    (htrans : ∀ u w : sphere (0 : E) 1, ∃ g ∈ G, toHomeomorphSphere g u = w)
    (ι : F →ₗᵢ[ℝ] E) {A : Set (sphere (0 : E) 1)} (hA : MeasurableSet A) :
    ∫⁻ g : G, TauCeti.Probability.uniformSphereMeasure F
        ((g.val.toLinearIsometry.comp ι).unitSphereMap ⁻¹' A) ∂hG.haarMeasure =
      TauCeti.Probability.uniformSphereMeasure E A :=
  lintegral_slice_of_orbit_eq hG.haarMeasure Subtype.val continuous_subtypeVal ι hA
    fun v ↦ hG.haarMeasure_toHomeomorphSphere_mem htrans v hA

/-- **Orthogonal Subspace-Slice Averaging Identity**: for any linear isometric embedding
`ι : F →ₗᵢ[ℝ] E` of a nontrivial finite-dimensional real inner product space `F` and any Borel
measurable `A ⊆ Metric.sphere (0 : E) 1`, integrating
`uniformSphereMeasure F ((g ∘ ι)⁻¹(A))` against `Convex.orthogonalHaarMeasure E` equals
`uniformSphereMeasure E A`. -/
theorem lintegral_orthogonalHaarMeasure_uniformSphereMeasure_preimage [Nontrivial F]
    (ι : F →ₗᵢ[ℝ] E) {A : Set (sphere (0 : E) 1)} (hA : MeasurableSet A) :
    ∫⁻ g : E ≃ₗᵢ[ℝ] E, TauCeti.Probability.uniformSphereMeasure F
        ((g.toLinearIsometry.comp ι).unitSphereMap ⁻¹' A) ∂orthogonalHaarMeasure E =
      TauCeti.Probability.uniformSphereMeasure E A :=
  lintegral_slice_of_orbit_eq (orthogonalHaarMeasure E) id continuous_id ι hA
    fun v ↦ orthogonalHaarMeasure_toHomeomorphSphere_mem v hA

/-- **Special Orthogonal Subspace-Slice Averaging Identity**: when `2 ≤ Module.finrank ℝ E`, for
any linear isometric embedding `ι : F →ₗᵢ[ℝ] E` of a nontrivial finite-dimensional real inner
product space `F` and any Borel measurable `A ⊆ Metric.sphere (0 : E) 1`, integrating
`uniformSphereMeasure F ((g.1 ∘ ι)⁻¹(A))` against `Convex.specialOrthogonalHaarMeasure E` equals
`uniformSphereMeasure E A`. -/
theorem lintegral_specialOrthogonalHaarMeasure_uniformSphereMeasure_preimage [Nontrivial F]
    (hd : 2 ≤ Module.finrank ℝ E) (ι : F →ₗᵢ[ℝ] E) {A : Set (sphere (0 : E) 1)}
    (hA : MeasurableSet A) :
    ∫⁻ g : specialOrthogonalSubgroup E, TauCeti.Probability.uniformSphereMeasure F
        ((g.val.toLinearIsometry.comp ι).unitSphereMap ⁻¹' A) ∂specialOrthogonalHaarMeasure E =
      TauCeti.Probability.uniformSphereMeasure E A :=
  IsClosedOrthogonalSubgroup.lintegral_haarMeasure_uniformSphereMeasure_preimage
    isClosedOrthogonalSubgroup_specialOrthogonalSubgroup
    (exists_mem_specialOrthogonalSubgroup_toHomeomorphSphere_eq hd) ι hA

/-- **Subspace-Slice Upper Bound** over `O(E)`: if `[Nontrivial F]`, `ι : F →ₗᵢ[ℝ] E`, `A` is Borel
measurable, and `(uniformSphereMeasure F).real ((g ∘ ι)⁻¹(A)) ≤ β` for all `g : E ≃ₗᵢ[ℝ] E`, then
`(uniformSphereMeasure E).real A ≤ β`. -/
theorem uniformSphereMeasure_real_le_of_forall_isometry_preimage_le [Nontrivial F]
    (ι : F →ₗᵢ[ℝ] E) {A : Set (sphere (0 : E) 1)} (hA : MeasurableSet A) {β : ℝ}
    (hβ : ∀ g : E ≃ₗᵢ[ℝ] E,
      (TauCeti.Probability.uniformSphereMeasure F).real
        ((g.toLinearIsometry.comp ι).unitSphereMap ⁻¹' A) ≤ β) :
    (TauCeti.Probability.uniformSphereMeasure E).real A ≤ β := by
  have hle_enn : TauCeti.Probability.uniformSphereMeasure E A ≤ ENNReal.ofReal β := by
    rw [← lintegral_orthogonalHaarMeasure_uniformSphereMeasure_preimage ι hA]
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal β) fun g ↦ ?_).trans_eq (by simp)
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (hβ g)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
    (ENNReal.toReal_ofReal (measureReal_nonneg.trans (hβ 1)))

/-- **Subspace-Slice Upper Bound** over `SO(E)`: when `2 ≤ Module.finrank ℝ E`, if
`[Nontrivial F]`, `ι : F →ₗᵢ[ℝ] E`, `A` is Borel measurable, and
`(uniformSphereMeasure F).real ((g ∘ ι)⁻¹(A)) ≤ β` for all `g ∈ Convex.specialOrthogonalSubgroup E`,
then `(uniformSphereMeasure E).real A ≤ β`. -/
theorem uniformSphereMeasure_real_le_of_forall_specialOrthogonal_isometry_preimage_le [Nontrivial F]
    (hd : 2 ≤ Module.finrank ℝ E) (ι : F →ₗᵢ[ℝ] E) {A : Set (sphere (0 : E) 1)}
    (hA : MeasurableSet A) {β : ℝ}
    (hβ : ∀ g ∈ specialOrthogonalSubgroup E,
      (TauCeti.Probability.uniformSphereMeasure F).real
        ((g.toLinearIsometry.comp ι).unitSphereMap ⁻¹' A) ≤ β) :
    (TauCeti.Probability.uniformSphereMeasure E).real A ≤ β := by
  have hle_enn : TauCeti.Probability.uniformSphereMeasure E A ≤ ENNReal.ofReal β := by
    rw [← lintegral_specialOrthogonalHaarMeasure_uniformSphereMeasure_preimage hd ι hA]
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal β) fun g ↦ ?_).trans_eq (by simp)
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (hβ g.val g.property)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
    (ENNReal.toReal_ofReal (measureReal_nonneg.trans (hβ 1 (Subgroup.one_mem _))))

end SubspaceSliceAveraging

/-! ### Sharpness and concrete Euclidean benchmark witnesses -/

section Witnesses

/-- Negative sharpness witness in dimension `1`: on `EuclideanSpace ℝ (Fin 1)` at
`e₀ = (1)`, pushing `Convex.specialOrthogonalHaarMeasure` forward along
`g ↦ Convex.toHomeomorphSphere g.1 e₀` does not yield
`TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))`, showing that
`2 ≤ Module.finrank ℝ E` in `Convex.map_specialOrthogonalHaarMeasure_toHomeomorphSphere` is
sharp. -/
theorem map_specialOrthogonalHaarMeasure_toHomeomorphSphere_finOne_ne :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    (specialOrthogonalHaarMeasure (EuclideanSpace ℝ (Fin 1))).map
        (fun g : specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin 1)) ↦
          toHomeomorphSphere g.val e₀) ≠
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) := by
  dsimp only
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  intro heq
  let U : Set (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    {u | (u : EuclideanSpace ℝ (Fin 1)) 0 < 0}
  have hU_open : IsOpen U := isOpen_lt ((continuous_apply 0).comp
    (PiLp.continuous_ofLp 2 _ |>.comp continuous_subtypeVal)) continuous_const
  have hU_mem : -e₀ ∈ U := by simp [U, e₀]
  have hsupp : -e₀ ∈
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))).support := by simp
  have hpos : 0 < TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) U :=
    (Measure.mem_support_iff_forall (-e₀)).mp hsupp U (hU_open.mem_nhds hU_mem)
  have hev_meas : Measurable
      (fun g : specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin 1)) ↦
        toHomeomorphSphere g.val e₀) :=
    (continuous_toHomeomorphSphere_prod.comp
      (continuous_subtypeVal.prodMk continuous_const)).measurable
  have hzero : ((specialOrthogonalHaarMeasure (EuclideanSpace ℝ (Fin 1))).map
      (fun g : specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin 1)) ↦
        toHomeomorphSphere g.val e₀)) U = 0 := by
    rw [Measure.map_apply hev_meas hU_open.measurableSet]
    have hempty : (fun g : specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin 1)) ↦
        toHomeomorphSphere g.val e₀) ⁻¹' U = ∅ := by
      ext g
      simp only [mem_preimage, mem_empty_iff_false, iff_false]
      rw [eq_one_of_mem_specialOrthogonalSubgroup_finOne g.property, toHomeomorphSphere_one,
        Homeomorph.refl_apply]
      simp [U, e₀]
    rw [hempty, measure_empty]
  rw [heq] at hzero
  exact hpos.ne' hzero

/-- Positive benchmark on `EuclideanSpace ℝ (Fin 2)`: applying Katona's `SO(2)` configuration bound
to the antipodal pair `F = {e₀, -e₀}` (`e₀ = (1, 0)`) bounds the uniform sphere measure of the open
hemisphere `{u : sphere 0 1 | 0 < u 0}` by `1 / 2`. -/
theorem uniformSphereMeasure_real_openHemisphere_le_half_finTwo :
    let A : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      {u | 0 < (u : EuclideanSpace ℝ (Fin 2)) 0}
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).real A ≤ 1 / 2 := by
  dsimp only
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let F : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := {e₀, -e₀}
  let A : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {u | 0 < (u : EuclideanSpace ℝ (Fin 2)) 0}
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin]
  have hF_fin : F.Finite := (finite_singleton (-e₀)).insert e₀
  have hF_ne : F.Nonempty := ⟨e₀, mem_insert e₀ _⟩
  have hA_meas : MeasurableSet A :=
    (isOpen_lt continuous_const ((continuous_apply 0).comp
      (PiLp.continuous_ofLp 2 _ |>.comp continuous_subtypeVal))).measurableSet
  have he_ne : e₀ ≠ -e₀ := fun h ↦ by
    have h0 : (1 : ℝ) = -1 := by
      simpa [e₀] using congrArg (fun v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        (v : EuclideanSpace ℝ (Fin 2)) 0) h
    norm_num at h0
  have hF_card : F.ncard = 2 := by dsimp only [F]; rw [Set.ncard_pair he_ne]
  have hhit : ∀ g ∈ specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin 2)),
      {v ∈ F | toHomeomorphSphere g v ∈ A}.ncard ≤ 1 := fun g _ ↦ by
    by_cases hge : toHomeomorphSphere g e₀ ∈ A
    · have hgne : toHomeomorphSphere g (-e₀) ∉ A := by
        dsimp only [A] at hge ⊢
        rw [mem_ofPred_eq] at hge ⊢
        have hneg : (toHomeomorphSphere g (-e₀) : EuclideanSpace ℝ (Fin 2)) 0 =
            -(toHomeomorphSphere g e₀ : EuclideanSpace ℝ (Fin 2)) 0 := by simp
        linarith
      have hsub : {v ∈ F | toHomeomorphSphere g v ∈ A} ⊆ {e₀} := by
        rintro v ⟨rfl | rfl, hvA⟩ <;> [exact mem_singleton e₀; exact absurd hvA hgne]
      exact (Set.ncard_le_ncard hsub (finite_singleton e₀)).trans_eq (Set.ncard_singleton e₀)
    · have hsub : {v ∈ F | toHomeomorphSphere g v ∈ A} ⊆ {-e₀} := by
        rintro v ⟨rfl | rfl, hvA⟩ <;> [exact absurd hvA hge; exact mem_singleton (-e₀)]
      exact (Set.ncard_le_ncard hsub (finite_singleton (-e₀))).trans_eq (Set.ncard_singleton (-e₀))
  have hbound := uniformSphereMeasure_real_le_of_forall_specialOrthogonal_ncard_le
    hd hF_fin hF_ne hA_meas hhit
  rw [hF_card] at hbound
  norm_num at hbound ⊢
  exact hbound

end Witnesses

end Convex

end
