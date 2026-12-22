module

public import TauCeti.Analysis.InnerProductSpace.ShapeOperator
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann

import TauCeti.Analysis.InnerProductSpace.Trace.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Mean Curvature, Extrinsic Immersion Classes, and the Gauss Equations

Extrinsic curvature of normed-space maps `i : V → E` (`namespace TauCeti`) and smooth Riemannian
immersions `f : M → F` (`namespace CovariantDerivative`), extending `TauCeti`:

1. `TauCeti.meanCurvatureVector`, trace duality against `TauCeti.shapeOperator`, minimality of `C²`
   holomorphic immersions, extrinsic classes (`TauCeti.IsTotallyGeodesicAt`, `TauCeti.IsMinimalAt`,
   `TauCeti.IsUmbilicalAt`), umbilical-minimal rigidity, and `ℝ² → ℝ³` separating witnesses.
2. `CovariantDerivative.manifoldSecondFundamentalForm`, `CovariantDerivative.manifoldMeanCurvature`,
   the vector Gauss formula, the Gauss curvature equation (*Theorema Egregium*), Ricci and scalar
   contractions, and minimal-immersion curvature sign and flat rigidity.

## Main declarations
- `TauCeti.meanCurvatureVector`, `TauCeti.inner_meanCurvatureVector`,
  `TauCeti.eq_meanCurvatureVector_iff`, `TauCeti.meanCurvatureVector_eq_sum`.
- `ContDiffAt.trace_shapeOperator_eq_zero`, `ContDiffAt.meanCurvatureVector_eq_zero`,
  `ContDiffAt.isMinimalAt`.
- `TauCeti.IsTotallyGeodesicAt`, `TauCeti.IsMinimalAt`, `TauCeti.IsUmbilicalAt`,
  `TauCeti.isTotallyGeodesicAt_iff_isUmbilicalAt_and_isMinimalAt`.
- `TauCeti.isTotallyGeodesicAt_planarInclusion_zero`, `TauCeti.isMinimalAt_saddleGraph_zero`,
  `TauCeti.not_isUmbilicalAt_saddleGraph_zero`, `TauCeti.isUmbilicalAt_paraboloidGraph_zero`,
  `TauCeti.not_isMinimalAt_paraboloidGraph_zero`.
- `CovariantDerivative.manifoldSecondFundamentalForm`,
  `CovariantDerivative.manifoldMeanCurvature`,
  `CovariantDerivative.mvfderiv_mvfderiv_eq_add_manifoldSecondFundamentalForm`.
- `CovariantDerivative.riemannCurvatureTensor_eq_gauss`,
  `CovariantDerivative.ricciTensor_eq_gauss`, `CovariantDerivative.scalarCurvature_eq_gauss`.
- `CovariantDerivative.ricciTensor_self_nonpos_of_manifoldMeanCurvature_eq_zero`,
  `CovariantDerivative.scalarCurvature_nonpos_of_manifoldMeanCurvature_eq_zero`,
  `CovariantDerivative.scalarCurvature_eq_zero_iff_manifoldSecondFundamentalForm_eq_zero`.
-/

public section

open Bundle FiberBundle Function Manifold Module VectorField
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

/-! ### Part 1: Mean curvature vector and extrinsic classes for normed-space immersions -/

namespace TauCeti

section MeanCurvatureReal

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **mean curvature vector** of `i : V → E` at `x : V`. When `Di(x)` is injective, it is the
metric trace of `TauCeti.secondFundamentalForm ℝ i x` with respect to the pulled-back inner product
`⟪Di(x) ·, Di(x) ·⟫`, computed by transporting `stdOrthonormalBasis ℝ (fderiv ℝ i x).range` back
to `V`; when `Di(x)` is not injective, it is `0` by convention, matching `TauCeti.shapeOperator`. -/
def meanCurvatureVector (i : V → E) (x : V) : E := by
  classical
  exact if h : Injective (fderiv ℝ i x) then
    ∑ k, secondFundamentalForm ℝ i x
      ((LinearEquiv.ofInjective (fderiv ℝ i x : V →ₗ[ℝ] E) h).symm
        (stdOrthonormalBasis ℝ (fderiv ℝ i x).range k))
      ((LinearEquiv.ofInjective (fderiv ℝ i x : V →ₗ[ℝ] E) h).symm
        (stdOrthonormalBasis ℝ (fderiv ℝ i x).range k))
  else 0

/-- At an immersion point, `TauCeti.meanCurvatureVector` sums the diagonal values of the second
fundamental form along the pulled-back standard orthonormal basis of `(Di(x)).range`. -/
theorem meanCurvatureVector_def {i : V → E} {x : V} (h : Injective (fderiv ℝ i x)) :
    meanCurvatureVector i x =
      ∑ k, secondFundamentalForm ℝ i x
        ((LinearEquiv.ofInjective (fderiv ℝ i x : V →ₗ[ℝ] E) h).symm
          (stdOrthonormalBasis ℝ (fderiv ℝ i x).range k))
        ((LinearEquiv.ofInjective (fderiv ℝ i x : V →ₗ[ℝ] E) h).symm
          (stdOrthonormalBasis ℝ (fderiv ℝ i x).range k)) := by
  classical
  simp [meanCurvatureVector, h]

/-- When `Di(x)` is not injective, `TauCeti.meanCurvatureVector` vanishes by convention. -/
theorem meanCurvatureVector_of_not_injective {i : V → E} {x : V}
    (h : ¬ Injective (fderiv ℝ i x)) :
    meanCurvatureVector i x = 0 := by
  classical
  simp [meanCurvatureVector, h]

/-- The mean curvature vector takes values in the normal space `(Di(x)).rangeᗮ`. -/
@[simp, grind =]
theorem meanCurvatureVector_mem_orthogonal (i : V → E) (x : V) :
    meanCurvatureVector i x ∈ (fderiv ℝ i x).rangeᗮ := by
  by_cases h : Injective (fderiv ℝ i x)
  · rw [meanCurvatureVector_def h]
    exact Submodule.sum_mem _ fun k _ ↦ secondFundamentalForm_apply_mem_orthogonal i x _ _
  · rw [meanCurvatureVector_of_not_injective h]
    exact Submodule.zero_mem _

private theorem inner_sum_secondFundamentalForm_eq_trace {i : V → E} {x : V}
    (h : Injective (fderiv ℝ i x)) {ι : Type*} [Fintype ι] {e : ι → V}
    (b : OrthonormalBasis ι ℝ (fderiv ℝ i x).range)
    (he : ∀ k, fderiv ℝ i x (e k) = b k) (ν : E) :
    ⟪ν, ∑ k, secondFundamentalForm ℝ i x (e k) (e k)⟫ =
      LinearMap.trace ℝ V (shapeOperator i x ν) := by
  let φ : V ≃ₗ[ℝ] (fderiv ℝ i x).range :=
    LinearEquiv.ofInjective (fderiv ℝ i x : V →ₗ[ℝ] E) h
  have hφe (k : ι) : φ.symm (b k) = e k := by
    apply φ.injective
    apply Subtype.ext
    rw [φ.apply_symm_apply, LinearEquiv.ofInjective_apply, ContinuousLinearMap.coe_coe, he k]
  rw [inner_sum, ← LinearMap.trace_conj' (shapeOperator i x ν) φ,
    LinearMap.trace_eq_sum_inner (φ.conj (shapeOperator i x ν)) b]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← inner_fderiv_shapeOperator_apply h, Submodule.coe_inner, LinearEquiv.conj_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap, hφe k,
    LinearEquiv.ofInjective_apply, ContinuousLinearMap.coe_coe, ← he k, real_inner_comm]

/-- **Trace duality for the mean curvature vector.** Pairing `TauCeti.meanCurvatureVector i x`
with any ambient vector `ν : E` computes the trace of the shape operator `TauCeti.shapeOperator`
in the direction `ν`. The identity holds unconditionally: when `Di(x)` is not injective, both
sides vanish. -/
theorem inner_meanCurvatureVector (i : V → E) (x : V) (ν : E) :
    ⟪ν, meanCurvatureVector i x⟫ = LinearMap.trace ℝ V (shapeOperator i x ν) := by
  by_cases h : Injective (fderiv ℝ i x)
  · rw [meanCurvatureVector_def h]
    refine inner_sum_secondFundamentalForm_eq_trace h
      (stdOrthonormalBasis ℝ (fderiv ℝ i x).range) (fun k ↦ ?_) ν
    exact LinearEquiv.ofInjective_symm_apply (f := (fderiv ℝ i x : V →ₗ[ℝ] E)) (h := h) _
  · rw [meanCurvatureVector_of_not_injective h, shapeOperator_of_not_injective h,
      inner_zero_right, map_zero]

/-- **Uniqueness of the mean curvature vector.** `TauCeti.meanCurvatureVector i x` is the unique
ambient vector `w : E` whose inner product with every `ν : E` equals the trace of `S_ν`. -/
theorem eq_meanCurvatureVector_iff {i : V → E} {x : V} {w : E} :
    w = meanCurvatureVector i x ↔
      ∀ ν : E, ⟪ν, w⟫ = LinearMap.trace ℝ V (shapeOperator i x ν) := by
  refine ⟨fun hw ν ↦ hw ▸ inner_meanCurvatureVector i x ν, fun hw ↦ ?_⟩
  exact ext_inner_left ℝ fun ν ↦ (hw ν).trans (inner_meanCurvatureVector i x ν).symm

/-- **Basis independence of the mean curvature vector.** For any finite family `e : ι → V` whose
images under an injective differential `Di(x)` form an orthonormal basis of `(Di(x)).range`, the
mean curvature vector equals `∑ k, B(e_k, e_k)`. -/
theorem meanCurvatureVector_eq_sum {i : V → E} {x : V} (h : Injective (fderiv ℝ i x))
    {ι : Type*} [Fintype ι] {e : ι → V} (b : OrthonormalBasis ι ℝ (fderiv ℝ i x).range)
    (he : ∀ k, fderiv ℝ i x (e k) = b k) :
    meanCurvatureVector i x = ∑ k, secondFundamentalForm ℝ i x (e k) (e k) :=
  (eq_meanCurvatureVector_iff.mpr fun ν ↦
    inner_sum_secondFundamentalForm_eq_trace h b he ν).symm

/-! ### Extrinsic immersion classes -/

/-- A map `i : V → E` is **totally geodesic** at `x` if it is an immersion at `x` (`Di(x)` is
injective) and its second fundamental form vanishes at `x`. -/
def IsTotallyGeodesicAt (i : V → E) (x : V) : Prop :=
  Injective (fderiv ℝ i x) ∧ secondFundamentalForm ℝ i x = 0

/-- A map `i : V → E` is **minimal** at `x` if it is an immersion at `x` (`Di(x)` is injective)
and its mean curvature vector vanishes at `x`. -/
def IsMinimalAt (i : V → E) (x : V) : Prop :=
  Injective (fderiv ℝ i x) ∧ meanCurvatureVector i x = 0

/-- A map `i : V → E` is **umbilical** at `x` if it is an immersion at `x` (`Di(x)` is injective)
and there exists a normal vector `η ∈ (Di(x)).rangeᗮ` such that
`B(v, w) = ⟪Di(x) v, Di(x) w⟫ • η` for all `v, w : V`. -/
def IsUmbilicalAt (i : V → E) (x : V) : Prop :=
  Injective (fderiv ℝ i x) ∧
    ∃ η ∈ (fderiv ℝ i x).rangeᗮ,
      ∀ v w, secondFundamentalForm ℝ i x v w = ⟪fderiv ℝ i x v, fderiv ℝ i x w⟫ • η

/-- Unfolding equivalence for `TauCeti.IsTotallyGeodesicAt`. -/
@[simp, grind =]
theorem isTotallyGeodesicAt_iff {i : V → E} {x : V} :
    IsTotallyGeodesicAt i x ↔ Injective (fderiv ℝ i x) ∧ secondFundamentalForm ℝ i x = 0 := Iff.rfl

/-- Unfolding equivalence for `TauCeti.IsMinimalAt`. -/
@[simp, grind =]
theorem isMinimalAt_iff {i : V → E} {x : V} :
    IsMinimalAt i x ↔ Injective (fderiv ℝ i x) ∧ meanCurvatureVector i x = 0 := Iff.rfl

/-- Unfolding equivalence for `TauCeti.IsUmbilicalAt`. -/
@[simp, grind =]
theorem isUmbilicalAt_iff {i : V → E} {x : V} :
    IsUmbilicalAt i x ↔ Injective (fderiv ℝ i x) ∧ ∃ η ∈ (fderiv ℝ i x).rangeᗮ,
      ∀ v w, secondFundamentalForm ℝ i x v w = ⟪fderiv ℝ i x v, fderiv ℝ i x w⟫ • η := Iff.rfl

/-- Shape-operator characterization of totally geodesic points: `i` is totally geodesic at `x` iff
`Di(x)` is injective and every shape operator `S_ν` vanishes. -/
theorem isTotallyGeodesicAt_iff_shapeOperator {i : V → E} {x : V} :
    IsTotallyGeodesicAt i x ↔
      Injective (fderiv ℝ i x) ∧ ∀ ν : E, shapeOperator i x ν = 0 := by
  rw [isTotallyGeodesicAt_iff]
  refine and_congr_right fun h ↦ ⟨fun hB ν ↦ ?_, fun hS ↦ ?_⟩
  · refine ((eq_shapeOperator_iff h).mpr fun v w ↦ ?_).symm
    simp [hB]
  · ext v w
    refine ext_inner_left ℝ fun ν ↦ ?_
    rw [← inner_fderiv_shapeOperator_apply h, hS ν]
    simp

/-- Shape-operator characterization of minimal points: `i` is minimal at `x` iff `Di(x)` is
injective and every shape operator `S_ν` has zero trace. -/
theorem isMinimalAt_iff_trace_shapeOperator {i : V → E} {x : V} :
    IsMinimalAt i x ↔
      Injective (fderiv ℝ i x) ∧
        ∀ ν : E, LinearMap.trace ℝ V (shapeOperator i x ν) = 0 := by
  rw [isMinimalAt_iff, eq_comm (b := (0 : E)), eq_meanCurvatureVector_iff]
  simp [eq_comm]

/-- Shape-operator characterization of umbilical points with explicit normal curvature vector: `i`
is umbilical at `x` iff `Di(x)` is injective and there exists `η ∈ (Di(x)).rangeᗮ` with
`S_ν = ⟪ν, η⟫ • id` for all `ν : E`. -/
theorem isUmbilicalAt_iff_exists_shapeOperator {i : V → E} {x : V} :
    IsUmbilicalAt i x ↔
      Injective (fderiv ℝ i x) ∧
        ∃ η ∈ (fderiv ℝ i x).rangeᗮ,
          ∀ ν : E, shapeOperator i x ν = ⟪ν, η⟫ • LinearMap.id := by
  rw [isUmbilicalAt_iff]
  refine and_congr_right fun h ↦ exists_congr fun η ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun hB ν ↦ ?_, fun hS v w ↦ ?_⟩
  · refine ((eq_shapeOperator_iff h).mpr fun v w ↦ ?_).symm
    rw [LinearMap.smul_apply, LinearMap.id_apply, map_smul, real_inner_smul_left, hB v w,
      real_inner_smul_right, mul_comm]
  · refine ext_inner_left ℝ fun ν ↦ ?_
    rw [← inner_fderiv_shapeOperator_apply h, hS ν, LinearMap.smul_apply, LinearMap.id_apply,
      map_smul, real_inner_smul_left, real_inner_smul_right, mul_comm]

/-- Shape-operator characterization of umbilical points: `i` is umbilical at `x` iff `Di(x)` is
injective and every shape operator `S_ν` is a scalar multiple of the identity on `V`. -/
theorem isUmbilicalAt_iff_shapeOperator {i : V → E} {x : V} :
    IsUmbilicalAt i x ↔
      Injective (fderiv ℝ i x) ∧
        ∀ ν : E, ∃ κ : ℝ, shapeOperator i x ν = κ • LinearMap.id := by
  rw [isUmbilicalAt_iff_exists_shapeOperator]
  refine and_congr_right fun h ↦ ⟨fun ⟨η, _, hη⟩ ν ↦ ⟨⟪ν, η⟫, hη ν⟩, fun hS ↦ ?_⟩
  by_cases hV : Nontrivial V
  · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    have hLv₀ : fderiv ℝ i x v₀ ≠ 0 := fun h0 ↦ hv₀ (h (h0.trans (map_zero _).symm))
    have hnorm : ‖fderiv ℝ i x v₀‖ ≠ 0 := norm_ne_zero_iff.mpr hLv₀
    let u₀ : V := ‖fderiv ℝ i x v₀‖⁻¹ • v₀
    have hu₀ : ⟪fderiv ℝ i x u₀, fderiv ℝ i x u₀⟫ = 1 := by
      rw [map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hnorm]
    refine ⟨secondFundamentalForm ℝ i x u₀ u₀,
      secondFundamentalForm_apply_mem_orthogonal i x u₀ u₀, fun ν ↦ ?_⟩
    obtain ⟨κ, hκ⟩ := hS ν
    have hκ_eq : ⟪ν, secondFundamentalForm ℝ i x u₀ u₀⟫ = κ := by
      rw [← inner_fderiv_shapeOperator_apply h, hκ, LinearMap.smul_apply, LinearMap.id_apply,
        map_smul, real_inner_smul_left, hu₀, mul_one]
    rw [hκ_eq, hκ]
  · rw [not_nontrivial_iff_subsingleton] at hV
    exact ⟨0, Submodule.zero_mem _, fun ν ↦ Subsingleton.elim _ _⟩

/-- At an immersion point whose second fundamental form has the umbilical form
`B(v, w) = ⟪Di(x) v, Di(x) w⟫ • η`, the mean curvature vector equals `(finrank ℝ V) • η`. -/
theorem meanCurvatureVector_eq_finrank_smul {i : V → E} {x : V} (h : Injective (fderiv ℝ i x))
    {η : E}
    (hη : ∀ v w, secondFundamentalForm ℝ i x v w = ⟪fderiv ℝ i x v, fderiv ℝ i x w⟫ • η) :
    meanCurvatureVector i x = (Module.finrank ℝ V : ℝ) • η := by
  rw [meanCurvatureVector_def h]
  have hterm (k : Fin (Module.finrank ℝ (fderiv ℝ i x).range)) :
      secondFundamentalForm ℝ i x
        ((LinearEquiv.ofInjective (fderiv ℝ i x : V →ₗ[ℝ] E) h).symm
          (stdOrthonormalBasis ℝ (fderiv ℝ i x).range k))
        ((LinearEquiv.ofInjective (fderiv ℝ i x : V →ₗ[ℝ] E) h).symm
          (stdOrthonormalBasis ℝ (fderiv ℝ i x).range k)) = η := by
    have hk : fderiv ℝ i x
        ((LinearEquiv.ofInjective (fderiv ℝ i x : V →ₗ[ℝ] E) h).symm
          (stdOrthonormalBasis ℝ (fderiv ℝ i x).range k)) =
        (stdOrthonormalBasis ℝ (fderiv ℝ i x).range k : E) :=
      LinearEquiv.ofInjective_symm_apply (f := (fderiv ℝ i x : V →ₗ[ℝ] E)) (h := h) _
    rw [hη, hk, ← Submodule.coe_inner, real_inner_self_eq_norm_mul_norm,
      (stdOrthonormalBasis ℝ (fderiv ℝ i x).range).orthonormal.1 k, mul_one, one_smul]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    LinearMap.finrank_range_of_inj h, ← Nat.cast_smul_eq_nsmul ℝ]

/-- A totally geodesic point of an immersion is minimal. -/
theorem IsTotallyGeodesicAt.isMinimalAt {i : V → E} {x : V}
    (h : IsTotallyGeodesicAt i x) : IsMinimalAt i x := by
  obtain ⟨hinj, hS⟩ := isTotallyGeodesicAt_iff_shapeOperator.mp h
  exact isMinimalAt_iff_trace_shapeOperator.mpr ⟨hinj, fun ν ↦ by rw [hS ν, map_zero]⟩

/-- A totally geodesic point of an immersion is umbilical (with normal curvature vector `0`). -/
theorem IsTotallyGeodesicAt.isUmbilicalAt {i : V → E} {x : V}
    (h : IsTotallyGeodesicAt i x) : IsUmbilicalAt i x :=
  ⟨h.1, 0, Submodule.zero_mem _, fun v w ↦ by simp [h.2]⟩

/-- On a nontrivial domain `V`, the normal curvature vector `η` of an umbilical point is uniquely
determined by the mean curvature vector via `η = (finrank ℝ V)⁻¹ • meanCurvatureVector i x`. -/
theorem eq_finrank_inv_smul_meanCurvatureVector_of_umbilical [Nontrivial V]
    {i : V → E} {x : V} (h : Injective (fderiv ℝ i x)) {η : E}
    (hη : ∀ v w, secondFundamentalForm ℝ i x v w = ⟪fderiv ℝ i x v, fderiv ℝ i x w⟫ • η) :
    η = (Module.finrank ℝ V : ℝ)⁻¹ • meanCurvatureVector i x := by
  have hpos : (Module.finrank ℝ V : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos.ne')
  rw [meanCurvatureVector_eq_finrank_smul h hη, inv_smul_smul₀ hpos]

/-- **Umbilical-minimal rigidity.** A point `x` of a map `i : V → E` is totally geodesic if and
only if it is simultaneously umbilical and minimal. -/
theorem isTotallyGeodesicAt_iff_isUmbilicalAt_and_isMinimalAt {i : V → E} {x : V} :
    IsTotallyGeodesicAt i x ↔ IsUmbilicalAt i x ∧ IsMinimalAt i x := by
  refine ⟨fun h ↦ ⟨h.isUmbilicalAt, h.isMinimalAt⟩, fun ⟨humb, hmin⟩ ↦ ?_⟩
  obtain ⟨hinj, η, _, hη⟩ := humb
  refine ⟨hinj, ?_⟩
  by_cases hV : Nontrivial V
  · have hH : (Module.finrank ℝ V : ℝ) • η = 0 := by
      rw [← meanCurvatureVector_eq_finrank_smul hinj hη, hmin.2]
    have hpos : (Module.finrank ℝ V : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Module.finrank_pos.ne')
    have hη0 : η = 0 := (smul_eq_zero.mp hH).resolve_left hpos
    ext v w
    simp [hη v w, hη0]
  · rw [not_nontrivial_iff_subsingleton] at hV
    ext v w
    rw [Subsingleton.elim v 0]
    simp

end MeanCurvatureReal

/-! ### Holomorphic immersions are minimal -/

section HolomorphicMinimal

attribute [local instance] InnerProductSpace.complexToReal

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Holomorphic maps have trace-free shape operators.** For a `C²` holomorphic map `i : V → E`,
conjugation by the real-linear equivalence `v ↦ I • v` negates every shape operator `S_ν`, so its
real trace vanishes. -/
theorem _root_.ContDiffAt.trace_shapeOperator_eq_zero {i : V → E} {x : V}
    (hi : ContDiffAt ℂ 2 i x) (ν : E) :
    LinearMap.trace ℝ V (shapeOperator i x ν) = 0 := by
  let J : V ≃ₗ[ℝ] V :=
    (LinearEquiv.smulOfNeZero ℂ V Complex.I Complex.I_ne_zero).restrictScalars ℝ
  have hconj : J.symm.conj (shapeOperator i x ν) = -shapeOperator i x ν := by
    ext v
    have hJv : J v = Complex.I • v := rfl
    have hJS : ∀ w : V, J w = Complex.I • w := fun _ ↦ rfl
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_symm, hJv,
      hi.shapeOperator_apply_I_smul, ← hJS, map_neg, J.symm_apply_apply, LinearMap.neg_apply]
  have htr := congrArg (LinearMap.trace ℝ V) hconj
  rw [LinearMap.trace_conj', map_neg] at htr
  linarith

/-- **Holomorphic maps have vanishing mean curvature vector.** Every `C²` holomorphic map from a
finite-dimensional complex normed space into a complex inner product space has zero real mean
curvature vector. -/
theorem _root_.ContDiffAt.meanCurvatureVector_eq_zero {i : V → E} {x : V}
    (hi : ContDiffAt ℂ 2 i x) :
    meanCurvatureVector i x = 0 :=
  (eq_meanCurvatureVector_iff.mpr fun ν ↦ by
    rw [inner_zero_right, hi.trace_shapeOperator_eq_zero ν]).symm

/-- **Every `C²` holomorphic immersion is minimal.** -/
theorem _root_.ContDiffAt.isMinimalAt {i : V → E} {x : V}
    (hi : ContDiffAt ℂ 2 i x) (h : Injective (fderiv ℂ i x)) :
    IsMinimalAt i x :=
  ⟨((hi.differentiableAt (by norm_num)).injective_fderiv_restrictScalars_iff ℝ).mpr h,
    hi.meanCurvatureVector_eq_zero⟩
end HolomorphicMinimal

/-! ### Non-vacuity and separating witnesses in `ℝ² → ℝ³` -/

section EuclideanWitnesses

private def quadGraph (a b : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[u 0, u 1, a * u 0 ^ 2 + b * u 1 ^ 2]

private def planarLin : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
      (PiLp.single 2 (0 : Fin 3) (1 : ℝ)) +
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
      (PiLp.single 2 (1 : Fin 3) (1 : ℝ))

private def quadBilin (a b : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 3))).flip (PiLp.single 2 (2 : Fin 3) (1 : ℝ)) ∘L
    (((2 * a) • P0).smulRight P0 + ((2 * b) • P1).smulRight P1)

private theorem fderiv_quadGraph (a b : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (quadGraph a b) u = planarLin + quadBilin a b u := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : EuclideanSpace ℝ (Fin 3) := PiLp.single 2 (0 : Fin 3) (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 3) := PiLp.single 2 (1 : Fin 3) (1 : ℝ)
  let e2 : EuclideanSpace ℝ (Fin 3) := PiLp.single 2 (2 : Fin 3) (1 : ℝ)
  have hfun : quadGraph a b = fun v ↦
      P0 v • e0 + P1 v • e1 + (a * (P0 v * P0 v) + b * (P1 v * P1 v)) • e2 := by
    funext v; ext k; fin_cases k <;> simp [quadGraph, P0, P1, e0, e1, e2, sq]
  have h0 : HasFDerivAt (fun v ↦ P0 v • e0) (P0.smulRight e0) u := P0.hasFDerivAt.smul_const e0
  have h1 : HasFDerivAt (fun v ↦ P1 v • e1) (P1.smulRight e1) u := P1.hasFDerivAt.smul_const e1
  have hq0 : HasFDerivAt (fun v ↦ a * (P0 v * P0 v)) ((2 * a * u 0) • P0) u := by
    convert (P0.hasFDerivAt.mul P0.hasFDerivAt).const_mul a using 1; ext w; simp [P0]; ring
  have hq1 : HasFDerivAt (fun v ↦ b * (P1 v * P1 v)) ((2 * b * u 1) • P1) u := by
    convert (P1.hasFDerivAt.mul P1.hasFDerivAt).const_mul b using 1; ext w; simp [P1]; ring
  rw [hfun, ((h0.fun_add h1).fun_add ((hq0.fun_add hq1).smul_const e2)).fderiv]
  ext w k
  fin_cases k <;> simp [planarLin, quadBilin, P0, P1, e0, e1, e2, mul_assoc]

private theorem fderiv_quadGraph_zero (a b : ℝ) :
    fderiv ℝ (quadGraph a b) 0 = planarLin := by
  rw [fderiv_quadGraph, map_zero, add_zero]

private theorem injective_planarLin : Injective planarLin := by
  intro u v huv; ext k; fin_cases k
  · simpa [planarLin] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) huv
  · simpa [planarLin] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) huv

private theorem inner_planarLin (v w : EuclideanSpace ℝ (Fin 2)) :
    ⟪planarLin v, planarLin w⟫ = v 0 * w 0 + v 1 * w 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [planarLin, mul_comm]

private theorem single_two_mem_planarLin_range_orthogonal :
    PiLp.single 2 (2 : Fin 3) (1 : ℝ) ∈ planarLin.rangeᗮ := by
  rw [Submodule.mem_orthogonal']; rintro _ ⟨u, rfl⟩
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [planarLin]

private theorem secondFundamentalForm_quadGraph_zero (a b : ℝ)
    (v w : EuclideanSpace ℝ (Fin 2)) :
    secondFundamentalForm ℝ (quadGraph a b) 0 v w =
      (2 * a * v 0 * w 0 + 2 * b * v 1 * w 1) • PiLp.single 2 (2 : Fin 3) (1 : ℝ) := by
  have hfderiv : fderiv ℝ (quadGraph a b) = fun u ↦ planarLin + quadBilin a b u :=
    funext (fderiv_quadGraph a b)
  have hf2 : fderiv ℝ (fderiv ℝ (quadGraph a b)) 0 = quadBilin a b := by
    rw [hfderiv]
    have hd := ((hasFDerivAt_const planarLin (0 : EuclideanSpace ℝ (Fin 2))).fun_add
      (quadBilin a b).hasFDerivAt).fderiv
    simpa only [zero_add] using hd
  have he2 : PiLp.single 2 (2 : Fin 3) (1 : ℝ) ∈ (fderiv ℝ (quadGraph a b) 0).rangeᗮ := by
    rw [fderiv_quadGraph_zero]
    exact single_two_mem_planarLin_range_orthogonal
  have hqb : quadBilin a b v w =
      (2 * a * v 0 * w 0 + 2 * b * v 1 * w 1) • PiLp.single 2 (2 : Fin 3) (1 : ℝ) := by
    ext k
    fin_cases k <;> simp [quadBilin, mul_assoc]
  rw [secondFundamentalForm_apply, hf2, hqb,
    Submodule.starProjection_eq_self_iff.mpr (Submodule.smul_mem _ _ he2)]

private theorem meanCurvatureVector_quadGraph_zero (a b : ℝ) :
    meanCurvatureVector (quadGraph a b) 0 =
      (2 * a + 2 * b) • PiLp.single 2 (2 : Fin 3) (1 : ℝ) := by
  have hinj : Injective (fderiv ℝ (quadGraph a b) 0) := by
    rw [fderiv_quadGraph_zero]
    exact injective_planarLin
  let u := EuclideanSpace.basisFun (Fin 2) ℝ
  let b_lin := u.toBasis.map
    (LinearEquiv.ofInjective
      (fderiv ℝ (quadGraph a b) 0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      hinj)
  have horth : Orthonormal ℝ b_lin := by
    rw [orthonormal_iff_ite]
    intro j k
    rw [Submodule.coe_inner]
    simp only [b_lin, u, Module.Basis.map_apply, LinearEquiv.ofInjective_apply,
      ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      fderiv_quadGraph_zero, inner_planarLin]
    fin_cases j <;> fin_cases k <;> simp
  let b_onb := b_lin.toOrthonormalBasis horth
  have hb (k : Fin 2) : fderiv ℝ (quadGraph a b) 0 (u k) = b_onb k := by
    simp [b_onb, b_lin]
  rw [meanCurvatureVector_eq_sum hinj b_onb hb, Fin.sum_univ_two,
    secondFundamentalForm_quadGraph_zero, secondFundamentalForm_quadGraph_zero]
  simp [u, add_smul]

/-- **Planar inclusion witness.** The isometric coordinate plane inclusion
`(u₀, u₁) ↦ (u₀, u₁, 0)` from `ℝ²` into `ℝ³` is totally geodesic at `0`. -/
theorem isTotallyGeodesicAt_planarInclusion_zero :
    IsTotallyGeodesicAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ !₂[u 0, u 1, 0]) 0 := by
  have heq : (fun u : EuclideanSpace ℝ (Fin 2) ↦ !₂[u 0, u 1, 0]) = quadGraph 0 0 := by
    funext u; simp [quadGraph]
  rw [heq, isTotallyGeodesicAt_iff, fderiv_quadGraph_zero]
  refine ⟨injective_planarLin, ?_⟩; ext v w; simp [secondFundamentalForm_quadGraph_zero]

private theorem saddle_eq_quadGraph :
    (fun u : EuclideanSpace ℝ (Fin 2) ↦ !₂[u 0, u 1, u 0 ^ 2 - u 1 ^ 2]) = quadGraph 1 (-1) := by
  funext u; simp [quadGraph, sub_eq_add_neg]

/-- **Saddle graph minimal witness.** The hyperbolic paraboloid `(u₀, u₁) ↦ (u₀, u₁, u₀² - u₁²)`
is minimal at `0` (principal curvatures `2` and `-2` cancel). -/
theorem isMinimalAt_saddleGraph_zero :
    IsMinimalAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ !₂[u 0, u 1, u 0 ^ 2 - u 1 ^ 2]) 0 := by
  rw [saddle_eq_quadGraph, isMinimalAt_iff, fderiv_quadGraph_zero,
    meanCurvatureVector_quadGraph_zero]
  exact ⟨injective_planarLin, by norm_num⟩

/-- **Saddle graph non-umbilical witness.** The saddle `(u₀, u₁) ↦ (u₀, u₁, u₀² - u₁²)` is not
umbilical at `0`, separating `IsMinimalAt` from `IsUmbilicalAt` and `IsTotallyGeodesicAt`. -/
theorem not_isUmbilicalAt_saddleGraph_zero :
    ¬ IsUmbilicalAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ !₂[u 0, u 1, u 0 ^ 2 - u 1 ^ 2]) 0 := by
  rw [saddle_eq_quadGraph, isUmbilicalAt_iff]
  rintro ⟨_, η, _, hη⟩
  let u0 : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 0 1
  let u1 : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 1 1
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) (hη u0 u0)
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) (hη u1 u1)
  rw [secondFundamentalForm_quadGraph_zero, fderiv_quadGraph_zero, inner_planarLin] at h0 h1
  simp [u0, u1] at h0 h1
  linarith

/-- The saddle graph `(u₀, u₁) ↦ (u₀, u₁, u₀² - u₁²)` is not totally geodesic at `0`. -/
theorem not_isTotallyGeodesicAt_saddleGraph_zero :
    ¬ IsTotallyGeodesicAt
        (fun u : EuclideanSpace ℝ (Fin 2) ↦ !₂[u 0, u 1, u 0 ^ 2 - u 1 ^ 2]) 0 :=
  fun h ↦ not_isUmbilicalAt_saddleGraph_zero h.isUmbilicalAt

private theorem paraboloid_eq_quadGraph :
    (fun u : EuclideanSpace ℝ (Fin 2) ↦ !₂[u 0, u 1, (u 0 ^ 2 + u 1 ^ 2) / 2]) =
      quadGraph (1 / 2) (1 / 2) := by
  funext u; ext k; fin_cases k
  · simp [quadGraph]
  · simp [quadGraph]
  · simp [quadGraph]; ring

/-- **Paraboloid umbilical witness.** The rotational paraboloid
`(u₀, u₁) ↦ (u₀, u₁, (u₀² + u₁²) / 2)` is umbilical at `0`. -/
theorem isUmbilicalAt_paraboloidGraph_zero :
    IsUmbilicalAt
      (fun u : EuclideanSpace ℝ (Fin 2) ↦ !₂[u 0, u 1, (u 0 ^ 2 + u 1 ^ 2) / 2]) 0 := by
  rw [paraboloid_eq_quadGraph, isUmbilicalAt_iff, fderiv_quadGraph_zero]
  refine ⟨injective_planarLin, PiLp.single 2 (2 : Fin 3) (1 : ℝ),
    single_two_mem_planarLin_range_orthogonal, fun v w ↦ ?_⟩
  rw [secondFundamentalForm_quadGraph_zero, inner_planarLin]
  congr 1
  ring

/-- **Paraboloid non-minimal witness.** The rotational paraboloid
`(u₀, u₁) ↦ (u₀, u₁, (u₀² + u₁²) / 2)` is not minimal at `0`, separating `IsUmbilicalAt` from
`IsMinimalAt` and `IsTotallyGeodesicAt`. -/
theorem not_isMinimalAt_paraboloidGraph_zero :
    ¬ IsMinimalAt
        (fun u : EuclideanSpace ℝ (Fin 2) ↦ !₂[u 0, u 1, (u 0 ^ 2 + u 1 ^ 2) / 2]) 0 := by
  rw [paraboloid_eq_quadGraph, isMinimalAt_iff, meanCurvatureVector_quadGraph_zero]
  rintro ⟨_, hH⟩
  have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) hH
  norm_num [PiLp.single_apply] at h2
end EuclideanWitnesses
end TauCeti

/-! ### Part 2: Manifold extrinsic second fundamental form and the Gauss curvature equations -/

namespace CovariantDerivative

section ManifoldSecondFundamentalForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

variable (I) in
private def manifoldSecondFundamentalFormAux (f : M → F) (x : M)
    (X Y : Π y : M, TangentSpace I y) : F :=
  mvfderiv I (fun y ↦ mvfderiv I f y (Y y)) x (X x) -
    mvfderiv I f x (leviCivitaConnection I M Y x (X x))

private theorem manifoldSecondFundamentalFormAux_tensorial₁
    (f : M → F) (x : M) (Y : Π y : M, TangentSpace I y) :
    TensorialAt I E (manifoldSecondFundamentalFormAux I f x · Y) x where
  smul _ _ := by simp only [manifoldSecondFundamentalFormAux, Pi.smul_apply', map_smul, smul_sub]
  add _ _ := by simp only [manifoldSecondFundamentalFormAux, Pi.add_apply, map_add]; abel

private theorem manifoldSecondFundamentalFormAux_tensorial₂ {f : M → F} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x) (X : Π y : M, TangentSpace I y) :
    TensorialAt I E (manifoldSecondFundamentalFormAux I f x X ·) x where
  smul {φ Y} hφ hY := by
    let _ : IsManifold I (minSmoothness ℝ 2) M :=
      IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
    have hdY : MDiffAt (fun y ↦ mvfderiv I f y (Y y)) x :=
      TauCeti.mdifferentiableAt_mvfderiv_apply hf le_rfl hY
    have hsmul_fun : (fun y ↦ mvfderiv I f y ((φ • Y) y)) =
        fun y ↦ φ y • mvfderiv I f y (Y y) := funext fun y ↦ map_smul _ _ _
    rw [manifoldSecondFundamentalFormAux, manifoldSecondFundamentalFormAux, hsmul_fun,
      mvfderiv_fun_smul hφ hdY,
      (leviCivitaConnection I M).isCovariantDerivativeOnUniv.leibniz hY hφ]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
      smul_sub]
    abel
  add {Y Y'} hY hY' := by
    let _ : IsManifold I (minSmoothness ℝ 2) M :=
      IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
    have hdY := TauCeti.mdifferentiableAt_mvfderiv_apply hf le_rfl hY
    have hdY' := TauCeti.mdifferentiableAt_mvfderiv_apply hf le_rfl hY'
    have hadd_fun : (fun y ↦ mvfderiv I f y ((Y + Y') y)) =
        (fun y ↦ mvfderiv I f y (Y y)) + fun y ↦ mvfderiv I f y (Y' y) :=
      funext fun y ↦ map_add _ _ _
    rw [manifoldSecondFundamentalFormAux, manifoldSecondFundamentalFormAux,
      manifoldSecondFundamentalFormAux, hadd_fun, mvfderiv_add hdY hdY',
      (leviCivitaConnection I M).isCovariantDerivativeOnUniv.add hY hY']
    simp only [add_apply, map_add]
    abel

variable (I) in
/-- The pointwise **manifold second fundamental form** `II_x : T_x M →ₗ[ℝ] T_x M →ₗ[ℝ] F` of a map
`f : M → F` from a Riemannian manifold into a real inner product space. When `f` is `C²` at `x`,
`II_x(X_x, Y_x) = D_{X_x}(df Y) - df_x((∇_X Y)_x)` for vector fields differentiable at `x`, bundled
as a bilinear map via `TensorialAt.mkHom₂`; otherwise it is `0`. -/
def manifoldSecondFundamentalForm (f : M → F) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] F := by
  classical
  exact if hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x then
    ContinuousLinearMap.toLinearMap₁₂
      (TensorialAt.mkHom₂ (manifoldSecondFundamentalFormAux I f x) x
        (fun Y _ ↦ manifoldSecondFundamentalFormAux_tensorial₁ f x Y)
        (fun X _ ↦ manifoldSecondFundamentalFormAux_tensorial₂ hf X))
  else 0

/-- When `f` is not `C²` at `x`, `CovariantDerivative.manifoldSecondFundamentalForm` vanishes by
convention. -/
theorem manifoldSecondFundamentalForm_of_not_contMDiffAt {f : M → F} {x : M}
    (hf : ¬ ContMDiffAt I 𝓘(ℝ, F) 2 f x) :
    manifoldSecondFundamentalForm I f x = 0 := by
  classical
  simp [manifoldSecondFundamentalForm, hf]

/-- Evaluation of `CovariantDerivative.manifoldSecondFundamentalForm` on a tangent vector `u` and
a vector field `Y` differentiable at `x` when `f` is `C²` at `x`. -/
theorem manifoldSecondFundamentalForm_apply_of_mdifferentiableAt {f : M → F} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x) (u : TangentSpace I x)
    {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) :
    manifoldSecondFundamentalForm I f x u (Y x) =
      mvfderiv I (fun y ↦ mvfderiv I f y (Y y)) x u -
        mvfderiv I f x (leviCivitaConnection I M Y x u) := by
  have hX : MDiffAt (T% (extend E u : Π y : M, TangentSpace I y)) x :=
    mdifferentiableAt_extend I E u
  have hu : extend E u x = u := extend_apply_self E u
  rw [← hu]
  have key := TensorialAt.mkHom₂_apply (Φ := manifoldSecondFundamentalFormAux I f x)
    (fun Y _ ↦ manifoldSecondFundamentalFormAux_tensorial₁ f x Y)
    (fun X _ ↦ manifoldSecondFundamentalFormAux_tensorial₂ hf X) hX hY
  classical
  simpa [manifoldSecondFundamentalForm, hf, manifoldSecondFundamentalFormAux] using key

variable (I) in
/-- The pointwise **manifold mean curvature vector** `H_x : F` of `f : M → F` at `x : M`, defined
as the Riemannian metric trace `∑ k, II_x(b_k, b_k)` in `stdOrthonormalBasis ℝ (TangentSpace I x)`.
-/
def manifoldMeanCurvature (f : M → F) (x : M) : F :=
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  ∑ k, manifoldSecondFundamentalForm I f x (b k) (b k)

/-- Defining formula for `CovariantDerivative.manifoldMeanCurvature`. -/
theorem manifoldMeanCurvature_def (f : M → F) (x : M) :
    manifoldMeanCurvature I f x =
      ∑ k, manifoldSecondFundamentalForm I f x
        (stdOrthonormalBasis ℝ (TangentSpace I x) k)
        (stdOrthonormalBasis ℝ (TangentSpace I x) k) := by rfl

/-- **Basis independence of the manifold mean curvature vector.** In any orthonormal basis `b` of
`TangentSpace I x`, `manifoldMeanCurvature I f x` equals `∑ k, II_x(b_k, b_k)`. -/
theorem manifoldMeanCurvature_eq_sum {f : M → F} {x : M} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    manifoldMeanCurvature I f x =
      ∑ k, manifoldSecondFundamentalForm I f x (b k) (b k) := by
  rw [manifoldMeanCurvature_def,
    ← LinearMap.BilinMap.metricTrace_eq_sum (manifoldSecondFundamentalForm I f x)
      (stdOrthonormalBasis ℝ (TangentSpace I x)),
    LinearMap.BilinMap.metricTrace_eq_sum (manifoldSecondFundamentalForm I f x) b]

/-- **The vector Gauss formula.** For a map `f : M → F` that is `C²` at `x` and a vector field `Y`
differentiable at `x`, the ambient directional derivative `D_{X_x}(df Y)` decomposes into the
pushforward of the Levi-Civita covariant derivative `(∇_X Y)_x` plus the manifold second
fundamental form `II_x(X_x, Y_x)`. -/
theorem mvfderiv_mvfderiv_eq_add_manifoldSecondFundamentalForm {f : M → F} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x) (X : Π y : M, TangentSpace I y)
    {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) :
    mvfderiv I (fun y ↦ mvfderiv I f y (Y y)) x (X x) =
      mvfderiv I f x (leviCivitaConnection I M Y x (X x)) +
        manifoldSecondFundamentalForm I f x (X x) (Y x) := by
  rw [manifoldSecondFundamentalForm_apply_of_mdifferentiableAt hf (X x) hY, add_sub_cancel]

/-- **Normal-space membership of the manifold second fundamental form.** If `f : M → F` is `C²` at
`x` and preserves inner products everywhere (`⟪v, w⟫ = ⟪df_y v, df_y w⟫`), then `II_x(u, v)` is
orthogonal to `(df_x).range`. -/
theorem manifoldSecondFundamentalForm_mem_orthogonal {f : M → F} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x)
    (hg : ∀ y (v w : TangentSpace I y), ⟪v, w⟫ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫)
    (u v : TangentSpace I x) :
    manifoldSecondFundamentalForm I f x u v ∈ (mvfderiv I f x).rangeᗮ := by
  rw [Submodule.mem_orthogonal']
  rintro _ ⟨w, rfl⟩
  have hX : MDiffAt (T% (extend E u : Π y : M, TangentSpace I y)) x :=
    mdifferentiableAt_extend I E u
  have hY : MDiffAt (T% (extend E v : Π y : M, TangentSpace I y)) x :=
    mdifferentiableAt_extend I E v
  have hu : extend E u x = u := extend_apply_self E u
  have hv : extend E v x = v := extend_apply_self E v
  rw [← hu, ← hv, manifoldSecondFundamentalForm_apply_of_mdifferentiableAt hf _ hY,
    ContinuousLinearMap.coe_coe, inner_sub_left, ← hg x _ w,
    (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).inner_apply_eq_inner_mvfderiv
      hf (.of_forall hg) hX hY w,
    sub_self]

/-- For a `C²` isometric immersion `f : M → F`, the manifold mean curvature vector lies in the
normal space `(df_x).rangeᗮ`. -/
theorem manifoldMeanCurvature_mem_orthogonal {f : M → F} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x)
    (hg : ∀ y (v w : TangentSpace I y), ⟪v, w⟫ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫) :
    manifoldMeanCurvature I f x ∈ (mvfderiv I f x).rangeᗮ := by
  rw [manifoldMeanCurvature_def]
  exact Submodule.sum_mem _ fun k _ ↦ manifoldSecondFundamentalForm_mem_orthogonal hf hg _ _

/-- **Symmetry of the manifold second fundamental form.** When `f : M → F` is `C²` at `x`,
`II_x(u, v) = II_x(v, u)` by symmetry of second ambient derivatives and torsion-freeness of the
Levi-Civita connection. -/
theorem manifoldSecondFundamentalForm_symm {f : M → F} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x) (u v : TangentSpace I x) :
    manifoldSecondFundamentalForm I f x u v = manifoldSecondFundamentalForm I f x v u := by
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  have hn : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω) := by simp [minSmoothness_of_isRCLikeNormedField]
  let X : Π y : M, TangentSpace I y := extend E u
  let Y : Π y : M, TangentSpace I y := extend E v
  have hX : MDiffAt (T% X) x := mdifferentiableAt_extend I E u
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
  have hu : X x = u := extend_apply_self E u
  have hv : Y x = v := extend_apply_self E v
  have ht := ((leviCivitaConnection I M).torsion_eq_zero_iff.mp
    (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).torsion) hX hY
  have hcomm := mvfderiv_mlieBracket hf hn hX hY
  rw [← hu, ← hv, manifoldSecondFundamentalForm_apply_of_mdifferentiableAt hf (X x) hY,
    manifoldSecondFundamentalForm_apply_of_mdifferentiableAt hf (Y x) hX,
    ← sub_eq_zero]
  calc
    (mvfderiv I (fun y ↦ mvfderiv I f y (Y y)) x (X x) -
        mvfderiv I f x (leviCivitaConnection I M Y x (X x))) -
      (mvfderiv I (fun y ↦ mvfderiv I f y (X y)) x (Y x) -
        mvfderiv I f x (leviCivitaConnection I M X x (Y x)))
      = (mvfderiv I (fun y ↦ mvfderiv I f y (Y y)) x (X x) -
          mvfderiv I (fun y ↦ mvfderiv I f y (X y)) x (Y x)) -
        mvfderiv I f x (leviCivitaConnection I M Y x (X x) -
          leviCivitaConnection I M X x (Y x)) := by
          rw [map_sub]; abel
    _ = 0 := by rw [← hcomm, ht, sub_self]

private theorem inner_leviCivitaConnection_second_eq {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hg : ∀ y (v w : TangentSpace I y), ⟪v, w⟫ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫)
    {U V W Z : Π y : M, TangentSpace I y}
    (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) (hW : CMDiff ∞ (T% W)) (hZ : CMDiff ∞ (T% Z))
    (x : M) :
    ⟪leviCivitaConnection I M (fun y ↦ leviCivitaConnection I M W y (V y)) x (U x), Z x⟫ =
      ⟪mvfderiv I (fun y ↦ mvfderiv I (fun q ↦ mvfderiv I f q (W q)) y (V y)) x (U x),
        mvfderiv I f x (Z x)⟫ +
      ⟪manifoldSecondFundamentalForm I f x (U x) (Z x),
        manifoldSecondFundamentalForm I f x (V x) (W x)⟫ := by
  have hf2 (y : M) : ContMDiffAt I 𝓘(ℝ, F) 2 f y := (hf y).of_le (by simp)
  have hgV {S : Π y : M, TangentSpace I y} (hS : CMDiff ∞ (T% S)) :
      ContMDiff I 𝓘(ℝ, F) ∞ (fun y ↦ mvfderiv I f y (S y)) :=
    (hf.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hS
  have hUd : MDiff (T% U) := hU.mdifferentiable (by simp)
  have hWd : MDiff (T% W) := hW.mdifferentiable (by simp)
  have hZd : MDiff (T% Z) := hZ.mdifferentiable (by simp)
  have hconnVW : CMDiff ∞ (T% (fun y ↦ leviCivitaConnection I M W y (V y))) :=
    (leviCivitaConnection I M).contMDiff_apply hV hW
  have hconnVWd : MDiff (T% (fun y ↦ leviCivitaConnection I M W y (V y))) :=
    hconnVW.mdifferentiable (by simp)
  have hdD : MDiffAt (fun y ↦ mvfderiv I (fun q ↦ mvfderiv I f q (W q)) y (V y)) x :=
    (((hgV hW).contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hV x).mdifferentiableAt (by simp)
  have hdT : MDiffAt (fun y ↦ mvfderiv I f y (leviCivitaConnection I M W y (V y))) x :=
    ((hgV hconnVW) x).mdifferentiableAt (by simp)
  have hdII : MDiffAt (fun y ↦ manifoldSecondFundamentalForm I f y (V y) (W y)) x := by
    have heq : (fun y ↦ manifoldSecondFundamentalForm I f y (V y) (W y)) =
        (fun y ↦ mvfderiv I (fun q ↦ mvfderiv I f q (W q)) y (V y)) -
          fun y ↦ mvfderiv I f y (leviCivitaConnection I M W y (V y)) :=
      funext fun y ↦ manifoldSecondFundamentalForm_apply_of_mdifferentiableAt
        (hf2 y) (V y) (hWd y)
    rw [heq]
    exact hdD.sub hdT
  have hdZ : MDiffAt (fun y ↦ mvfderiv I f y (Z y)) x :=
    ((hgV hZ) x).mdifferentiableAt (by simp)
  have horth_fun : (fun y ↦ ⟪manifoldSecondFundamentalForm I f y (V y) (W y),
      mvfderiv I f y (Z y)⟫) = fun _ ↦ (0 : ℝ) := by
    funext y
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ (Z y))
      (manifoldSecondFundamentalForm_mem_orthogonal (hf2 y) hg (V y) (W y))
  have hprod := TauCeti.mvfderiv_inner_apply (𝕜 := ℝ) hdII hdZ (U x)
  rw [horth_fun, mvfderiv_const, zero_apply] at hprod
  have hsplit : (fun y ↦ mvfderiv I (fun q ↦ mvfderiv I f q (W q)) y (V y)) =
      (fun y ↦ mvfderiv I f y (leviCivitaConnection I M W y (V y))) +
        fun y ↦ manifoldSecondFundamentalForm I f y (V y) (W y) :=
    funext fun y ↦ mvfderiv_mvfderiv_eq_add_manifoldSecondFundamentalForm (hf2 y) V (hWd y)
  have hd_split := congrArg (fun L ↦ L (U x)) (mvfderiv_add hdT hdII)
  simp only [add_apply] at hd_split
  rw [← hsplit] at hd_split
  have hgauss_nav :=
    (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).inner_apply_eq_inner_mvfderiv
      (hf2 x) (.of_forall hg) (hUd x) (hconnVWd x) (Z x)
  have hgauss_Z : ⟪manifoldSecondFundamentalForm I f x (V x) (W x),
      mvfderiv I (fun y ↦ mvfderiv I f y (Z y)) x (U x)⟫ =
      ⟪manifoldSecondFundamentalForm I f x (U x) (Z x),
        manifoldSecondFundamentalForm I f x (V x) (W x)⟫ := by
    have horth_x : ⟪manifoldSecondFundamentalForm I f x (V x) (W x),
        mvfderiv I f x (leviCivitaConnection I M Z x (U x))⟫ = 0 := by
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _)
        (manifoldSecondFundamentalForm_mem_orthogonal (hf2 x) hg (V x) (W x))
    rw [mvfderiv_mvfderiv_eq_add_manifoldSecondFundamentalForm (hf2 x) U (hZd x),
      inner_add_right, horth_x, zero_add, real_inner_comm]
  rw [hd_split, inner_add_left, ← hgauss_nav]
  linarith

/-! ### The Gauss curvature equation and its Ricci and scalar contractions -/

variable [T2Space M]

/-- **The Gauss curvature equation (*Theorema Egregium*).** For a smooth isometric immersion
`f : M → F` into a real inner product space `F`, the metric-lowered Riemann curvature tensor of the
Levi-Civita connection on `M` is determined by the manifold second fundamental form:
`Rm(u, v, w, z) = ⟪II(u, z), II(v, w)⟫ - ⟪II(u, w), II(v, z)⟫`. -/
theorem riemannCurvatureTensor_eq_gauss {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hg : ∀ y (v w : TangentSpace I y), ⟪v, w⟫ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫)
    (x : M) (u v w z : TangentSpace I x) :
    (leviCivitaConnection I M).riemannCurvatureTensor x u v w z =
      ⟪manifoldSecondFundamentalForm I f x u z, manifoldSecondFundamentalForm I f x v w⟫ -
        ⟪manifoldSecondFundamentalForm I f x u w, manifoldSecondFundamentalForm I f x v z⟫ := by
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  have hXd : MDiff (T% X) := hX.mdifferentiable (by simp)
  have hYd : MDiff (T% Y) := hY.mdifferentiable (by simp)
  have hWd : MDiff (T% W) := hW.mdifferentiable (by simp)
  have hf2 : ContMDiffAt I 𝓘(ℝ, F) 2 f x := (hf x).of_le (by simp)
  have hgW : ContMDiff I 𝓘(ℝ, F) ∞ (fun y ↦ mvfderiv I f y (W y)) :=
    (hf.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hW
  have hcomm := mvfderiv_mlieBracket hgW.contMDiffAt (by simp) (hXd x) (hYd x)
  have hbr_d : MDiffAt (T% (mlieBracket I X Y)) x :=
    ((contMDiff_mlieBracket hX hY) x).mdifferentiableAt (by simp)
  have hgauss_br :=
    (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).inner_apply_eq_inner_mvfderiv
      hf2 (.of_forall hg) hbr_d (hWd x) (Z x)
  rw [riemannCurvatureTensor_apply, curvatureTensor_apply (leviCivitaConnection I M) x hX hY hW,
    curvatureOperator_apply, inner_sub_left, inner_sub_left,
    inner_leviCivitaConnection_second_eq hf hg hX hY hW hZ x,
    inner_leviCivitaConnection_second_eq hf hg hY hX hW hZ x,
    hgauss_br, hcomm, inner_sub_left,
    manifoldSecondFundamentalForm_symm hf2 (Y x) (Z x),
    real_inner_comm (manifoldSecondFundamentalForm I f x (Z x) (Y x))]
  ring

/-- **Gauss Ricci contraction.** For a smooth isometric immersion `f : M → F` and any orthonormal
basis `b` of `T_x M`,
`Ric(u, v) = ⟪H_x, II_x(u, v)⟫ - ∑ k, ⟪II_x(u, b_k), II_x(v, b_k)⟫`. -/
theorem ricciTensor_eq_gauss {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hg : ∀ y (v w : TangentSpace I y), ⟪v, w⟫ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫)
    {ι : Type*} [Fintype ι] (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u v =
      ⟪manifoldMeanCurvature I f x, manifoldSecondFundamentalForm I f x u v⟫ -
        ∑ k, ⟪manifoldSecondFundamentalForm I f x u (b k),
          manifoldSecondFundamentalForm I f x v (b k)⟫ := by
  have hf2 : ContMDiffAt I 𝓘(ℝ, F) 2 f x := (hf x).of_le (by simp)
  rw [(leviCivitaConnection I M).ricciTensor_eq_sum_riemannCurvatureTensor x b u v,
    manifoldMeanCurvature_eq_sum b, sum_inner, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [riemannCurvatureTensor_eq_gauss hf hg x (b k) u v (b k),
    manifoldSecondFundamentalForm_symm hf2 (b k) v,
    real_inner_comm (manifoldSecondFundamentalForm I f x v (b k))]

/-- **Gauss scalar curvature contraction.** For a smooth isometric immersion `f : M → F` and any
orthonormal basis `b` of `T_x M`,
`R(x) = ‖H_x‖² - ∑ j, ∑ k, ‖II_x(b_j, b_k)‖²`. -/
theorem scalarCurvature_eq_gauss {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hg : ∀ y (v w : TangentSpace I y), ⟪v, w⟫ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫)
    {ι : Type*} [Fintype ι] (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (leviCivitaConnection I M).scalarCurvature x =
      ‖manifoldMeanCurvature I f x‖ ^ 2 -
        ∑ j, ∑ k, ‖manifoldSecondFundamentalForm I f x (b j) (b k)‖ ^ 2 := by
  rw [(leviCivitaConnection I M).scalarCurvature_eq_sum x b]
  have hric (j : ι) : (leviCivitaConnection I M).ricciTensor x (b j) (b j) =
      ⟪manifoldMeanCurvature I f x, manifoldSecondFundamentalForm I f x (b j) (b j)⟫ -
        ∑ k, ‖manifoldSecondFundamentalForm I f x (b j) (b k)‖ ^ 2 := by
    rw [ricciTensor_eq_gauss hf hg x b (b j) (b j)]
    simp only [real_inner_self_eq_norm_sq]
  simp only [hric, Finset.sum_sub_distrib, ← inner_sum, ← manifoldMeanCurvature_eq_sum b,
    real_inner_self_eq_norm_sq]

/-- **Minimal immersion Ricci sign.** At a point of a smooth isometric immersion where the manifold
mean curvature vector vanishes, the Ricci quadratic form is nonpositive: `Ric(u, u) ≤ 0`. -/
theorem ricciTensor_self_nonpos_of_manifoldMeanCurvature_eq_zero {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hg : ∀ y (v w : TangentSpace I y), ⟪v, w⟫ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫)
    {x : M} (hH : manifoldMeanCurvature I f x = 0) (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u u ≤ 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [ricciTensor_eq_gauss hf hg x b u u, hH, inner_zero_left, zero_sub]
  simp only [real_inner_self_eq_norm_sq, neg_nonpos]
  exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _

/-- **Minimal immersion scalar curvature sign.** At a point of a smooth isometric immersion where
the manifold mean curvature vector vanishes, scalar curvature is nonpositive: `R(x) ≤ 0`. -/
theorem scalarCurvature_nonpos_of_manifoldMeanCurvature_eq_zero {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hg : ∀ y (v w : TangentSpace I y), ⟪v, w⟫ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫)
    {x : M} (hH : manifoldMeanCurvature I f x = 0) :
    (leviCivitaConnection I M).scalarCurvature x ≤ 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [scalarCurvature_eq_gauss hf hg x b, hH, norm_zero, zero_pow two_ne_zero, zero_sub,
    neg_nonpos]
  exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _

/-- **Minimal immersion flat rigidity.** At a point of a smooth isometric immersion where
`manifoldMeanCurvature I f x = 0`, scalar curvature vanishes if and only if the manifold second
fundamental form vanishes identically at `x`. -/
theorem scalarCurvature_eq_zero_iff_manifoldSecondFundamentalForm_eq_zero {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hg : ∀ y (v w : TangentSpace I y), ⟪v, w⟫ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫)
    {x : M} (hH : manifoldMeanCurvature I f x = 0) :
    (leviCivitaConnection I M).scalarCurvature x = 0 ↔
      manifoldSecondFundamentalForm I f x = 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [scalarCurvature_eq_gauss hf hg x b, hH, norm_zero, zero_pow two_ne_zero, zero_sub,
    neg_eq_zero]
  refine ⟨fun hsum ↦ ?_, fun hII ↦ by simp [hII]⟩
  have hj (j) : ∑ k, ‖manifoldSecondFundamentalForm I f x (b j) (b k)‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun k _ ↦ sq_nonneg _).mp hsum j (Finset.mem_univ j)
  refine b.toBasis.ext fun j ↦ b.toBasis.ext fun k ↦ ?_
  have hk := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg _).mp (hj j) k
    (Finset.mem_univ k)
  simp [norm_eq_zero.mp (sq_eq_zero_iff.mp hk)]

/-- When the manifold second fundamental form of a smooth isometric immersion vanishes at `x`, the
Riemann curvature tensor at `x` vanishes (`M` is flat at `x`). -/
theorem riemannCurvatureTensor_eq_zero_of_manifoldSecondFundamentalForm_eq_zero {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hg : ∀ y (v w : TangentSpace I y), ⟪v, w⟫ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫)
    {x : M} (hII : manifoldSecondFundamentalForm I f x = 0) :
    (leviCivitaConnection I M).riemannCurvatureTensor x = 0 := by
  ext u v w z
  rw [riemannCurvatureTensor_eq_gauss hf hg x u v w z]
  simp [hII]
end ManifoldSecondFundamentalForm
end CovariantDerivative
end
