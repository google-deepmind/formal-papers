module

public import PaperLib.Geometry.BlaschkePetkantschin.Grassmannian

import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Relative Euclidean Grassmannians and Transitive Fubini Slice Integration

This module develops the relative Grassmannians `EuclideanSpace.Grassmannian.ContainedIn M p`
($G(M, p)$) and `EuclideanSpace.Grassmannian.Containing M q` ($G^M(n, q)$) associated with a
linear subspace `M` of `EuclideanSpace ℝ (Fin n)`, their intrinsic $\mathrm{O}(n)$-equivariant
invariant probability measures, orthogonal direct-sum and complement dualities, and transitive
Fubini slice integration along nested Grassmannian flags.

## Main declarations

- `EuclideanSpace.Grassmannian.ContainedIn`, `EuclideanSpace.Grassmannian.Containing`,
  `EuclideanSpace.Grassmannian.isClosed_setOf_toSubmodule_le`,
  `EuclideanSpace.Grassmannian.isClosed_setOf_le_toSubmodule`
- `EuclideanSpace.Grassmannian.embedContainedIn`,
  `EuclideanSpace.Grassmannian.containedInProbMeasure`,
  `EuclideanSpace.Grassmannian.containedInProbMeasure_eq_map_embedContainedIn`,
  `EuclideanSpace.Grassmannian.mapContainedIn`,
  `EuclideanSpace.Grassmannian.measurePreserving_mapContainedIn`
- `EuclideanSpace.Grassmannian.directSumContainingEquiv`,
  `EuclideanSpace.Grassmannian.embedContaining`,
  `EuclideanSpace.Grassmannian.containingProbMeasure`,
  `EuclideanSpace.Grassmannian.containingProbMeasure_eq_map_embedContaining`,
  `EuclideanSpace.Grassmannian.mapContaining`,
  `EuclideanSpace.Grassmannian.measurePreserving_mapContaining`
- `EuclideanSpace.Grassmannian.orthComplContainingEquiv`,
  `EuclideanSpace.Grassmannian.measurePreserving_orthComplContainingEquiv`,
  `EuclideanSpace.Grassmannian.lintegral_containingProbMeasure_eq_containedInProbMeasure`,
  `EuclideanSpace.Grassmannian.integral_containingProbMeasure_eq_containedInProbMeasure`,
  `EuclideanSpace.Grassmannian.lintegral_probMeasure_containedInProbMeasure`,
  `EuclideanSpace.Grassmannian.integral_probMeasure_containedInProbMeasure`,
  `EuclideanSpace.Grassmannian.lintegral_probMeasure_containingProbMeasure`,
  `EuclideanSpace.Grassmannian.integral_probMeasure_containingProbMeasure`

## References

* Emil Dare, Markus Kiderlen, Christoph Thäle, *A Blaschke–Petkantschin formula for linear and
  affine subspaces with application to intersection probabilities*, arXiv:2404.14253 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Module Topology MeasureTheory
open scoped InnerProductSpace ENNReal Matrix ProbabilityTheory

namespace EuclideanSpace

namespace Grassmannian

section PrivateHelpers

private def castDim {n q₁ q₂ : ℕ} (h : q₁ = q₂) : Grassmannian n q₁ ≃ₜ Grassmannian n q₂ where
  toFun L := ⟨L.toSubmodule, h ▸ L.finrank_eq⟩
  invFun L := ⟨L.toSubmodule, h.symm ▸ L.finrank_eq⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    continuous_induced_rng.2 (continuous_induced_rng.2 (continuous_starProjection n q₁))
  continuous_invFun :=
    continuous_induced_rng.2 (continuous_induced_rng.2 (continuous_starProjection n q₂))

private lemma measurePreserving_castDim {n q₁ q₂ : ℕ} (h : q₁ = q₂) (hq₁ : q₁ ≤ n) (hq₂ : q₂ ≤ n) :
    MeasurePreserving (castDim h) (probMeasure n q₁ hq₁) (probMeasure n q₂ hq₂) := by
  subst h; exact MeasurePreserving.id (probMeasure n q₁ hq₁)

private lemma starProjection_apply_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (W : Submodule ℝ E) (x : E) : W.starProjection x ∈ W :=
  (Submodule.range_starProjection W).le (LinearMap.mem_range_self W.starProjection.toLinearMap x)

private lemma starProjection_map_linearIsometry {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (φ : F →ₗᵢ[ℝ] E) (W : Submodule ℝ F) : (W.map φ.toLinearMap).starProjection =
      φ.toContinuousLinearMap.comp (W.starProjection.comp φ.toContinuousLinearMap.adjoint) := by
  let Φ : F →L[ℝ] E := φ.toContinuousLinearMap
  refine ContinuousLinearMap.ext fun x ↦ Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ⟨W.starProjection (Φ.adjoint x), starProjection_apply_mem W _, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩; change ⟪x - Φ (W.starProjection (Φ.adjoint x)), Φ w⟫_ℝ = 0
  have hadj : ⟪x, Φ w⟫_ℝ = ⟪Φ.adjoint x, w⟫_ℝ := by
    rw [real_inner_comm, Φ.adjoint_inner_left w x, real_inner_comm]
  rw [inner_sub_left, hadj, show ⟪Φ (W.starProjection (Φ.adjoint x)), Φ w⟫_ℝ =
      ⟪W.starProjection (Φ.adjoint x), w⟫_ℝ from φ.inner_map_map _ _,
    ← inner_sub_left, real_inner_comm]
  exact (Submodule.mem_orthogonal W _).mp (Submodule.sub_starProjection_mem_orthogonal _) w hw

private lemma map_orthogonal_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (U : E ≃ₗᵢ[ℝ] F) (W : Submodule ℝ E) : (W.map U.toLinearMap)ᗮ = Wᗮ.map U.toLinearMap := by
  ext y; simp only [Submodule.mem_orthogonal, Submodule.mem_map]
  refine ⟨fun hy ↦ ⟨U.symm y, fun w hw ↦ ?_, U.apply_symm_apply y⟩, ?_⟩
  · rw [← U.inner_map_map w (U.symm y), U.apply_symm_apply]; exact hy (U w) ⟨w, hw, rfl⟩
  · rintro ⟨x, hx, rfl⟩ _ ⟨w, hw, rfl⟩; change ⟪U w, U x⟫_ℝ = 0; rw [U.inner_map_map]; exact hx w hw

private lemma finrank_orthogonal_eq {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Module.finrank ℝ Wᗮ = n - Module.finrank ℝ W := by
  have h := Submodule.finrank_add_finrank_orthogonal W; rw [finrank_euclideanSpace_fin] at h; omega

private lemma measurable_orthAct_right {n q : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    Measurable (orthAct Q : Grassmannian n q → Grassmannian n q) :=
  ((continuous_orthAct n q).comp (continuous_const.prodMk continuous_id)).measurable

end PrivateHelpers

/-! ### 1. Closedness and Compactness of Relative Grassmannians -/

section RelativeClosed

variable {n : ℕ} (M : Submodule ℝ (EuclideanSpace ℝ (Fin n)))

/-- The relative Grassmannian $G(M, p)$ of $p$-dimensional subspaces contained in `M`. -/
abbrev ContainedIn (p : ℕ) : Type := {L : Grassmannian n p // L.toSubmodule ≤ M}

/-- The relative Grassmannian $G^M(n, q)$ of $q$-dimensional subspaces containing `M`. -/
abbrev Containing (q : ℕ) : Type := {L : Grassmannian n q // M ≤ L.toSubmodule}

private lemma submodule_le_iff_orthCompl_comp_starProjection_eq_zero
    (W K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    W ≤ K ↔ K.starProjection.orthCompl.comp W.starProjection = 0 := by
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun x ↦ ?_, fun h w hw ↦ ?_⟩
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.orthCompl_apply, zero_apply,
      sub_eq_zero]
    exact (Submodule.starProjection_eq_self_iff.mpr (h (starProjection_apply_mem W x))).symm
  · have hw0 : K.starProjection.orthCompl (W.starProjection w) = 0 := DFunLike.congr_fun h w
    rw [Submodule.starProjection_eq_self_iff.mpr hw,
      ContinuousLinearMap.orthCompl_apply, sub_eq_zero] at hw0
    exact Submodule.starProjection_eq_self_iff.mp hw0.symm

/-- `{L : Grassmannian n p | L.toSubmodule ≤ M}` is closed in `Grassmannian n p`. -/
theorem isClosed_setOf_toSubmodule_le (p : ℕ) :
    IsClosed {L : Grassmannian n p | L.toSubmodule ≤ M} := by
  have heq : {L : Grassmannian n p | L.toSubmodule ≤ M} =
      {L : Grassmannian n p | M.starProjection.orthCompl.comp L.starProjection = 0} :=
    Set.ext fun L ↦ submodule_le_iff_orthCompl_comp_starProjection_eq_zero L.toSubmodule M
  rw [heq]
  exact isClosed_eq (continuous_const.mul (continuous_starProjection n p)) continuous_const

/-- `{L : Grassmannian n q | M ≤ L.toSubmodule}` is closed in `Grassmannian n q`. -/
theorem isClosed_setOf_le_toSubmodule (q : ℕ) :
    IsClosed {L : Grassmannian n q | M ≤ L.toSubmodule} := by
  have heq : {L : Grassmannian n q | M ≤ L.toSubmodule} =
      {L : Grassmannian n q | (ContinuousLinearMap.id ℝ _ - L.starProjection).comp
        M.starProjection = (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))} :=
    Set.ext fun L ↦ submodule_le_iff_orthCompl_comp_starProjection_eq_zero M L.toSubmodule
  rw [heq]
  exact isClosed_eq
    ((continuous_const.sub (continuous_starProjection n q)).mul continuous_const) continuous_const

/-- `ContainedIn M p` is compact. -/
instance instCompactSpaceContainedIn (p : ℕ) : CompactSpace (ContainedIn M p) :=
  isCompact_iff_compactSpace.mp (isClosed_setOf_toSubmodule_le M p).isCompact

/-- `Containing M q` is compact. -/
instance instCompactSpaceContaining (q : ℕ) : CompactSpace (Containing M q) :=
  isCompact_iff_compactSpace.mp (isClosed_setOf_le_toSubmodule M q).isCompact
end RelativeClosed

/-! ### 2. Contained Relative Grassmannians `ContainedIn M p` -/

section RelativeContainedIn

private lemma starProjection_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {W₁ W₂ : Submodule ℝ E} (h : W₁ = W₂) :
    W₁.starProjection = W₂.starProjection := by subst h; rfl

variable {n m p : ℕ}

private lemma finrank_map_subtype_comp {M : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] M) (W : Submodule ℝ (EuclideanSpace ℝ (Fin m))) :
    Module.finrank ℝ ↥(W.map (M.subtype.comp e.toLinearIsometry.toLinearMap)) =
      Module.finrank ℝ W := by
  rw [Submodule.map_comp, Submodule.finrank_map_subtype_eq]
  exact LinearEquiv.finrank_map_eq e.toLinearEquiv W

private lemma range_subtype_comp {M : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] M) :
    LinearMap.range (M.subtype.comp e.toLinearIsometry.toLinearMap) = M := by
  ext y; simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype]
  exact ⟨by rintro ⟨x, rfl⟩; exact (e x).property, fun hy ↦ ⟨e.symm ⟨y, hy⟩, by simp⟩⟩

private def embedLinearIsometry {M : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] M) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  ⟨M.subtype.comp e.toLinearIsometry.toLinearMap, fun x ↦ e.norm_map x⟩

private lemma continuous_embedContainedIn_to {M : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] M) : Continuous fun W : Grassmannian m p ↦
      (W.toSubmodule.map (M.subtype.comp e.toLinearIsometry.toLinearMap)).starProjection := by
  let φ := embedLinearIsometry e
  exact ((continuous_const (y := φ.toContinuousLinearMap)).clm_comp
    ((continuous_starProjection m p).clm_comp
      (continuous_const (y := φ.toContinuousLinearMap.adjoint)))).congr
    fun W ↦ (starProjection_map_linearIsometry φ W.toSubmodule).symm

private lemma continuous_embedContainedIn_inv {M : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] M) : Continuous fun L : ContainedIn M p ↦
      (L.val.toSubmodule.comap (M.subtype.comp e.toLinearIsometry.toLinearMap)).starProjection := by
  let φ := embedLinearIsometry e; let Φ := φ.toContinuousLinearMap
  have hid : Φ.adjoint.comp Φ = ContinuousLinearMap.id ℝ _ := by
    refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.id_apply]; exact φ.inner_map_map u v
  refine ((continuous_const (y := Φ.adjoint)).clm_comp
    (((continuous_starProjection n p).comp continuous_subtypeVal).clm_comp
      (continuous_const (y := Φ)))).congr fun L ↦ ?_
  let K := L.val.toSubmodule.comap φ.toLinearMap
  have hK : K.map φ.toLinearMap = L.val.toSubmodule :=
    Submodule.map_comap_eq_of_le (L.property.trans_eq (range_subtype_comp e).symm)
  have hproj : L.val.starProjection = Φ.comp (K.starProjection.comp Φ.adjoint) :=
    (starProjection_congr hK.symm).trans (starProjection_map_linearIsometry φ K)
  change Φ.adjoint.comp (L.val.starProjection.comp Φ) = K.starProjection
  rw [hproj]; ext x; simp only [ContinuousLinearMap.comp_apply]
  have h1 := DFunLike.congr_fun hid x
  have h2 := DFunLike.congr_fun hid (K.starProjection (Φ.adjoint (Φ x)))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2; rw [h2, h1]

private def embedContainedInBase {M : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] M) (W : Grassmannian m p) : Grassmannian n p :=
  ⟨W.toSubmodule.map (M.subtype.comp e.toLinearIsometry.toLinearMap),
    (finrank_map_subtype_comp e W.toSubmodule).trans W.finrank_eq⟩

/-- Homeomorphism `Grassmannian m p ≃ₜ ContainedIn M p` induced by an isometric chart
`e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] M`. -/
def embedContainedIn {M : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] M) : Grassmannian m p ≃ₜ ContainedIn M p where
  toFun W := ⟨embedContainedInBase e W, by rintro _ ⟨w, _, rfl⟩; exact (e w).property⟩
  invFun L := ⟨L.val.toSubmodule.comap (M.subtype.comp e.toLinearIsometry.toLinearMap), by
    have hmap : (L.val.toSubmodule.comap (M.subtype.comp e.toLinearIsometry.toLinearMap)).map
        (M.subtype.comp e.toLinearIsometry.toLinearMap) = L.val.toSubmodule :=
      Submodule.map_comap_eq_of_le (L.property.trans_eq (range_subtype_comp e).symm)
    exact (finrank_map_subtype_comp e _).symm.trans (hmap.symm ▸ L.val.finrank_eq)⟩
  left_inv W := Grassmannian.ext <|
    Submodule.comap_map_eq_of_injective (embedLinearIsometry e).injective W.toSubmodule
  right_inv L := Subtype.ext <| Grassmannian.ext <|
    Submodule.map_comap_eq_of_le (L.property.trans_eq (range_subtype_comp e).symm)
  continuous_toFun := by
    have hf : Continuous (embedContainedInBase (p := p) e) :=
      continuous_induced_rng.2 (continuous_induced_rng.2 (continuous_embedContainedIn_to e))
    exact hf.subtype_mk _
  continuous_invFun :=
    continuous_induced_rng.2 (continuous_induced_rng.2 (continuous_embedContainedIn_inv e))

@[simp, grind =] theorem toSubmodule_embedContainedIn {M : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] M) (W : Grassmannian m p) :
    (embedContainedIn e W).val.toSubmodule =
      W.toSubmodule.map (M.subtype.comp e.toLinearIsometry.toLinearMap) := rfl.symm

/-- Exact dimension criterion for nonemptiness of `ContainedIn M p`. -/
theorem nonempty_containedIn_iff {M : Submodule ℝ (EuclideanSpace ℝ (Fin n))} :
    Nonempty (ContainedIn M p) ↔ p ≤ Module.finrank ℝ M := by
  rw [← (embedContainedIn (p := p) (stdOrthonormalBasis ℝ M).repr.symm).toEquiv.nonempty_congr,
    nonempty_iff]

/-- Canonical invariant probability measure on `ContainedIn M p`. -/
def containedInProbMeasure (M : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (p : ℕ)
    (hp : p ≤ Module.finrank ℝ M) : Measure (ContainedIn M p) :=
  (probMeasure (Module.finrank ℝ M) p hp).map (embedContainedIn (stdOrthonormalBasis ℝ M).repr.symm)

/-- Definitional unfolding of `Grassmannian.containedInProbMeasure`. -/
theorem containedInProbMeasure_def (M : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (p : ℕ)
    (hp : p ≤ Module.finrank ℝ M) : containedInProbMeasure M p hp =
      (probMeasure (Module.finrank ℝ M) p hp).map
        (embedContainedIn (stdOrthonormalBasis ℝ M).repr.symm) := rfl.symm

/-- `containedInProbMeasure M p hp` is a probability measure. -/
instance instIsProbabilityMeasureContainedInProbMeasure
    (M : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (p : ℕ) (hp : p ≤ Module.finrank ℝ M) :
    IsProbabilityMeasure (containedInProbMeasure M p hp) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- Independence of isometric chart for `containedInProbMeasure`. -/
theorem containedInProbMeasure_eq_map_embedContainedIn {M : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] M) (hpm : p ≤ m) (hp : p ≤ Module.finrank ℝ M) :
    containedInProbMeasure M p hp = (probMeasure m p hpm).map (embedContainedIn e) := by
  have hm : m = Module.finrank ℝ M := by
    simpa [finrank_euclideanSpace_fin] using e.toLinearEquiv.finrank_eq
  subst hm; let e₀ := (stdOrthonormalBasis ℝ M).repr.symm; let U := e.trans e₀.symm
  have hcomp : ⇑(embedContainedIn (p := p) e) =
      ⇑(embedContainedIn (p := p) e₀) ∘ ⇑(mapLinearIsometryEquiv (q := p) U) := by
    funext W; apply Subtype.ext; apply Grassmannian.ext
    rw [Function.comp_apply, toSubmodule_embedContainedIn, toSubmodule_embedContainedIn,
      toSubmodule_mapLinearIsometryEquiv, ← Submodule.map_comp]
    refine congrArg (Submodule.map · W.toSubmodule) (LinearMap.ext fun x ↦ ?_)
    change (e x : EuclideanSpace ℝ (Fin n)) = (e₀ (e₀.symm (e x)) : EuclideanSpace ℝ (Fin n))
    rw [e₀.apply_symm_apply]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    (measurePreserving_mapLinearIsometryEquiv hpm U).map_eq, containedInProbMeasure_def]

/-- Homeomorphism `ContainedIn M p ≃ₜ ContainedIn (M.map U.toLinearMap) p` induced by `U`. -/
def mapContainedIn {M : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ContainedIn M p ≃ₜ ContainedIn (M.map U.toLinearMap) p where
  toFun L := ⟨mapLinearIsometryEquiv U L.val, by
    rw [toSubmodule_mapLinearIsometryEquiv]; exact Submodule.map_mono L.property⟩
  invFun L := ⟨mapLinearIsometryEquiv U.symm L.val, by
    rw [toSubmodule_mapLinearIsometryEquiv]
    rintro _ ⟨y, hy, rfl⟩; rcases L.property hy with ⟨x, hx, rfl⟩; simpa using hx⟩
  left_inv L := Subtype.ext (by
    change (mapLinearIsometryEquiv U.symm) (mapLinearIsometryEquiv U L.val) = L.val
    rw [← mapLinearIsometryEquiv_symm]; exact (mapLinearIsometryEquiv U).symm_apply_apply L.val)
  right_inv L := Subtype.ext (by
    change (mapLinearIsometryEquiv U) (mapLinearIsometryEquiv U.symm L.val) = L.val
    rw [← mapLinearIsometryEquiv_symm]; exact (mapLinearIsometryEquiv U).apply_symm_apply L.val)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp, grind =] theorem coe_mapContainedIn {M : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (L : ContainedIn M p) :
    (mapContainedIn U L).val = mapLinearIsometryEquiv U L.val := rfl.symm

private def submoduleMapLinearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (U : E ≃ₗᵢ[ℝ] F) (M : Submodule ℝ E) : M ≃ₗᵢ[ℝ] M.map U.toLinearMap :=
  ⟨LinearEquiv.submoduleMap U.toLinearEquiv M, fun x ↦ U.norm_map x.val⟩

/-- $\mathrm{O}(n)$-equivariance of `containedInProbMeasure`. -/
theorem measurePreserving_mapContainedIn {M : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hp : p ≤ Module.finrank ℝ M) (hp' : p ≤ Module.finrank ℝ (M.map U.toLinearMap)) :
    MeasurePreserving (mapContainedIn U) (containedInProbMeasure M p hp)
      (containedInProbMeasure (M.map U.toLinearMap) p hp') where
  measurable := by fun_prop
  map_eq := by
    let e₀ := (stdOrthonormalBasis ℝ M).repr.symm
    let e₁ := e₀.trans (submoduleMapLinearIsometryEquiv U M)
    have hcomp : mapContainedIn (p := p) U ∘ embedContainedIn e₀ = embedContainedIn e₁ := by
      funext W; apply Subtype.ext; apply Grassmannian.ext
      rw [Function.comp_apply, coe_mapContainedIn, toSubmodule_mapLinearIsometryEquiv,
        toSubmodule_embedContainedIn, toSubmodule_embedContainedIn, ← Submodule.map_comp]
      exact congrArg (Submodule.map · W.toSubmodule) (LinearMap.ext fun _ ↦ rfl)
    rw [containedInProbMeasure_def, Measure.map_map (by fun_prop) (by fun_prop),
      hcomp, ← containedInProbMeasure_eq_map_embedContainedIn e₁ hp hp']

end RelativeContainedIn

/-! ### 3. Orthogonal-Complement Direct-Sum Slice Homeomorphism and `Containing M q` -/

section RelativeContaining

variable {n m q : ℕ}

private lemma starProjection_sup_of_le_orthogonal
    {M W : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hW : W ≤ Mᗮ) :
    (M ⊔ W).starProjection = M.starProjection + W.starProjection := by
  refine ContinuousLinearMap.ext fun x ↦ Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.add_mem_sup (starProjection_apply_mem M x) (starProjection_apply_mem W x)) ?_
  intro z hz; rw [Submodule.mem_sup] at hz; rcases hz with ⟨u, hu, w, hw, rfl⟩
  change ⟪x - (M.starProjection x + W.starProjection x), u + w⟫_ℝ = 0
  have hWu : ⟪W.starProjection x, u⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal M _).mp (hW (starProjection_apply_mem W x)) u hu
  have hMw : ⟪M.starProjection x, w⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal M _).mp (hW hw) _ (starProjection_apply_mem M x)
  have hMu : ⟪x - M.starProjection x, u⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal M _).mp (Submodule.sub_starProjection_mem_orthogonal x) u hu
  have hWw : ⟪x - W.starProjection x, w⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal W _).mp (Submodule.sub_starProjection_mem_orthogonal x) w hw
  calc ⟪x - (M.starProjection x + W.starProjection x), u + w⟫_ℝ
      = (⟪x - M.starProjection x, u⟫_ℝ - ⟪W.starProjection x, u⟫_ℝ) +
          (⟪x - W.starProjection x, w⟫_ℝ - ⟪M.starProjection x, w⟫_ℝ) := by
        simp only [inner_add_right, inner_sub_left, inner_add_left]; ring
    _ = 0 := by rw [hMu, hWu, hWw, hMw]; ring

private lemma sup_inf_orthogonal_eq_of_le
    {M L : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hML : M ≤ L) : M ⊔ (L ⊓ Mᗮ) = L := by
  refine le_antisymm (sup_le hML inf_le_left) fun x hx ↦ ?_
  have hM := starProjection_apply_mem M x
  have hsub : x - M.starProjection x ∈ L ⊓ Mᗮ :=
    ⟨L.sub_mem hx (hML hM), Submodule.sub_starProjection_mem_orthogonal x⟩
  simpa only [add_sub_cancel] using Submodule.add_mem_sup hM hsub

private lemma sup_inf_orthogonal_self_of_le
    {M W : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hW : W ≤ Mᗮ) : (M ⊔ W) ⊓ Mᗮ = W := by
  refine le_antisymm ?_ (le_inf le_sup_right hW)
  rintro z ⟨hz_sup, hz_orth⟩; rw [SetLike.mem_coe, Submodule.mem_sup] at hz_sup
  rcases hz_sup with ⟨u, hu, w, hw, rfl⟩
  have hu_orth : u ∈ Mᗮ := by simpa only [add_sub_cancel_right] using Mᗮ.sub_mem hz_orth (hW hw)
  have hu0 : u = 0 := Submodule.disjoint_def.mp M.orthogonal_disjoint u hu hu_orth
  simpa [hu0] using hw

private lemma finrank_sup_of_le_orthogonal
    {M W : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hW : W ≤ Mᗮ) :
    Module.finrank ℝ ↥(M ⊔ W) = Module.finrank ℝ M + Module.finrank ℝ W := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq M W
  rwa [(M.orthogonal_disjoint.mono_right hW).eq_bot, finrank_bot, add_zero] at h

private def directSumToBase (M : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hMq : Module.finrank ℝ M ≤ q) (W : ContainedIn Mᗮ (q - Module.finrank ℝ M)) :
    Grassmannian n q :=
  ⟨M ⊔ W.val.toSubmodule, by rw [finrank_sup_of_le_orthogonal W.property, W.val.finrank_eq]; omega⟩

private def directSumInvBase (M : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (L : Containing M q) : Grassmannian n (q - Module.finrank ℝ M) :=
  ⟨L.val.toSubmodule ⊓ Mᗮ, by
    have h := finrank_sup_of_le_orthogonal (M := M) (W := L.val.toSubmodule ⊓ Mᗮ) inf_le_right
    rw [sup_inf_orthogonal_eq_of_le L.property, L.val.finrank_eq] at h; omega⟩

/-- Orthogonal direct-sum homeomorphism `ContainedIn Mᗮ (q - Module.finrank ℝ M) ≃ₜ Containing M q`
sending `W ↦ M ⊔ W.1.toSubmodule` with inverse `L ↦ L.1.toSubmodule ⊓ Mᗮ`. -/
def directSumContainingEquiv (M : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hMq : Module.finrank ℝ M ≤ q) :
    ContainedIn Mᗮ (q - Module.finrank ℝ M) ≃ₜ Containing M q where
  toFun W := ⟨directSumToBase M hMq W, le_sup_left⟩
  invFun L := ⟨directSumInvBase M L, inf_le_right⟩
  left_inv W := Subtype.ext (Grassmannian.ext (sup_inf_orthogonal_self_of_le W.property))
  right_inv L := Subtype.ext (Grassmannian.ext (sup_inf_orthogonal_eq_of_le L.property))
  continuous_toFun := by
    have hf : Continuous (directSumToBase M hMq) :=
      continuous_induced_rng.2 <| continuous_induced_rng.2 <|
        ((continuous_const (y := M.starProjection)).add
          ((continuous_starProjection n _).comp continuous_subtypeVal)).congr
          fun W ↦ (starProjection_sup_of_le_orthogonal W.property).symm
    exact hf.subtype_mk _
  continuous_invFun := by
    have hg : Continuous (directSumInvBase (q := q) M) :=
      continuous_induced_rng.2 <| continuous_induced_rng.2 <|
        (((continuous_starProjection n q).comp continuous_subtypeVal).sub
          (continuous_const (y := M.starProjection))).congr fun L ↦ by
            have hsup := (starProjection_congr (sup_inf_orthogonal_eq_of_le L.property)).symm.trans
              (starProjection_sup_of_le_orthogonal (M := M)
                (W := L.val.toSubmodule ⊓ Mᗮ) inf_le_right)
            exact (eq_sub_of_add_eq' hsup.symm).symm
    exact hg.subtype_mk _

@[simp, grind =] theorem toSubmodule_directSumContainingEquiv
    (M : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hMq : Module.finrank ℝ M ≤ q)
    (W : ContainedIn Mᗮ (q - Module.finrank ℝ M)) :
    (directSumContainingEquiv M hMq W).val.toSubmodule = M ⊔ W.val.toSubmodule := rfl.symm

/-- Exact dimension criterion for nonemptiness of `Containing M q`. -/
theorem nonempty_containing_iff {M : Submodule ℝ (EuclideanSpace ℝ (Fin n))} :
    Nonempty (Containing M q) ↔ Module.finrank ℝ M ≤ q ∧ q ≤ n := by
  refine ⟨fun ⟨L⟩ ↦ ⟨(Submodule.finrank_mono L.property).trans_eq L.val.finrank_eq, L.val.le_dim⟩,
      ?_⟩
  rintro ⟨hMq, hqn⟩
  rw [← (directSumContainingEquiv M hMq).toEquiv.nonempty_congr, nonempty_containedIn_iff,
    finrank_orthogonal_eq]; omega

/-- Homeomorphism `Grassmannian m (q - Module.finrank ℝ M) ≃ₜ Containing M q` induced by an
isometric chart `e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] Mᗮ`. -/
def embedContaining {M : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] Mᗮ) (hMq : Module.finrank ℝ M ≤ q) :
    Grassmannian m (q - Module.finrank ℝ M) ≃ₜ Containing M q :=
  (embedContainedIn e).trans (directSumContainingEquiv M hMq)

@[simp, grind =] theorem toSubmodule_embedContaining {M : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] Mᗮ) (hMq : Module.finrank ℝ M ≤ q)
    (W : Grassmannian m (q - Module.finrank ℝ M)) :
    (embedContaining e hMq W).val.toSubmodule =
      M ⊔ W.toSubmodule.map (Mᗮ.subtype.comp e.toLinearIsometry.toLinearMap) := rfl.symm

/-- Canonical invariant probability measure on `Containing M q`. -/
def containingProbMeasure (M : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (q : ℕ)
    (hMq : Module.finrank ℝ M ≤ q) (hqn : q ≤ n) : Measure (Containing M q) :=
  (probMeasure (Module.finrank ℝ Mᗮ) (q - Module.finrank ℝ M) (by
    have h := Submodule.finrank_add_finrank_orthogonal M
    rw [finrank_euclideanSpace_fin] at h; omega)).map
    (embedContaining (stdOrthonormalBasis ℝ Mᗮ).repr.symm hMq)

/-- Definitional unfolding of `Grassmannian.containingProbMeasure`. -/
theorem containingProbMeasure_def (M : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (q : ℕ)
    (hMq : Module.finrank ℝ M ≤ q) (hqn : q ≤ n) : containingProbMeasure M q hMq hqn =
      (probMeasure (Module.finrank ℝ Mᗮ) (q - Module.finrank ℝ M) (by
        have h := Submodule.finrank_add_finrank_orthogonal M
        rw [finrank_euclideanSpace_fin] at h; omega)).map
        (embedContaining (stdOrthonormalBasis ℝ Mᗮ).repr.symm hMq) := rfl.symm

/-- `containingProbMeasure M q hMq hqn` is a probability measure. -/
instance instIsProbabilityMeasureContainingProbMeasure
    (M : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (q : ℕ)
    (hMq : Module.finrank ℝ M ≤ q) (hqn : q ≤ n) :
    IsProbabilityMeasure (containingProbMeasure M q hMq hqn) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

private lemma containingProbMeasure_eq_map_directSum
    (M : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hMq : Module.finrank ℝ M ≤ q) (hqn : q ≤ n)
    (hqM : q - Module.finrank ℝ M ≤ Module.finrank ℝ Mᗮ) : containingProbMeasure M q hMq hqn =
      (containedInProbMeasure Mᗮ (q - Module.finrank ℝ M) hqM).map
        (directSumContainingEquiv M hMq) := by
  rw [containingProbMeasure_def, containedInProbMeasure_def,
    show ⇑(embedContaining (stdOrthonormalBasis ℝ Mᗮ).repr.symm hMq) =
      ⇑(directSumContainingEquiv M hMq) ∘
        ⇑(embedContainedIn (stdOrthonormalBasis ℝ Mᗮ).repr.symm) from rfl,
    Measure.map_map (by fun_prop) (by fun_prop)]

/-- Independence of isometric chart on `Mᗮ` for `containingProbMeasure`. -/
theorem containingProbMeasure_eq_map_embedContaining {M : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] Mᗮ)
    (hMq : Module.finrank ℝ M ≤ q) (hqn : q ≤ n) (hkm : q - Module.finrank ℝ M ≤ m) :
    containingProbMeasure M q hMq hqn =
      (probMeasure m (q - Module.finrank ℝ M) hkm).map (embedContaining e hMq) := by
  have hqM : q - Module.finrank ℝ M ≤ Module.finrank ℝ Mᗮ := by rw [finrank_orthogonal_eq]; omega
  rw [containingProbMeasure_eq_map_directSum M hMq hqn hqM,
    containedInProbMeasure_eq_map_embedContainedIn e hkm hqM,
    Measure.map_map (by fun_prop) (by fun_prop)]; rfl

/-- Homeomorphism `Containing M q ≃ₜ Containing (M.map U.toLinearMap) q` induced by `U`. -/
def mapContaining {M : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Containing M q ≃ₜ Containing (M.map U.toLinearMap) q where
  toFun L := ⟨mapLinearIsometryEquiv U L.val, by
    rw [toSubmodule_mapLinearIsometryEquiv]; exact Submodule.map_mono L.property⟩
  invFun L := ⟨mapLinearIsometryEquiv U.symm L.val, by
    rw [toSubmodule_mapLinearIsometryEquiv]
    exact fun x hx ↦ ⟨U x, L.property ⟨x, hx, rfl⟩, U.symm_apply_apply x⟩⟩
  left_inv L := Subtype.ext (by
    change (mapLinearIsometryEquiv U.symm) (mapLinearIsometryEquiv U L.val) = L.val
    rw [← mapLinearIsometryEquiv_symm]; exact (mapLinearIsometryEquiv U).symm_apply_apply L.val)
  right_inv L := Subtype.ext (by
    change (mapLinearIsometryEquiv U) (mapLinearIsometryEquiv U.symm L.val) = L.val
    rw [← mapLinearIsometryEquiv_symm]; exact (mapLinearIsometryEquiv U).apply_symm_apply L.val)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp, grind =] theorem coe_mapContaining {M : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (L : Containing M q) :
    (mapContaining U L).val = mapLinearIsometryEquiv U L.val := rfl.symm

/-- $\mathrm{O}(n)$-equivariance of `containingProbMeasure`. -/
theorem measurePreserving_mapContaining {M : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hMq : Module.finrank ℝ M ≤ q) (hMq' : Module.finrank ℝ (M.map U.toLinearMap) ≤ q)
    (hqn : q ≤ n) : MeasurePreserving (mapContaining U) (containingProbMeasure M q hMq hqn)
      (containingProbMeasure (M.map U.toLinearMap) q hMq' hqn) where
  measurable := by fun_prop
  map_eq := by
    have hM_eq : Module.finrank ℝ (M.map U.toLinearMap) = Module.finrank ℝ M :=
      LinearEquiv.finrank_map_eq U.toLinearEquiv M
    let e₀ := (stdOrthonormalBasis ℝ Mᗮ).repr.symm
    let e₁ := e₀.trans ((submoduleMapLinearIsometryEquiv U Mᗮ).trans
      (LinearIsometryEquiv.ofEq _ _ (map_orthogonal_linearIsometryEquiv U M).symm))
    let c := castDim (n := Module.finrank ℝ Mᗮ)
      (show q - Module.finrank ℝ M = q - Module.finrank ℝ (M.map U.toLinearMap) by rw [hM_eq])
    have hkm : q - Module.finrank ℝ M ≤ Module.finrank ℝ Mᗮ := by
      rw [finrank_orthogonal_eq]; omega
    have hkm' : q - Module.finrank ℝ (M.map U.toLinearMap) ≤ Module.finrank ℝ Mᗮ := by rwa [hM_eq]
    have hcomp : mapContaining (q := q) U ∘ embedContaining e₀ hMq =
        embedContaining e₁ hMq' ∘ c := by
      funext W; apply Subtype.ext; apply Grassmannian.ext
      rw [Function.comp_apply, Function.comp_apply, coe_mapContaining,
        toSubmodule_mapLinearIsometryEquiv, toSubmodule_embedContaining,
        toSubmodule_embedContaining, Submodule.map_sup, ← Submodule.map_comp]
      exact congrArg (M.map U.toLinearMap ⊔ ·)
        (congrArg (Submodule.map · W.toSubmodule) (LinearMap.ext fun _ ↦ rfl))
    rw [containingProbMeasure_def, Measure.map_map (by fun_prop) (by fun_prop), hcomp,
      ← Measure.map_map (by fun_prop) (by fun_prop), (measurePreserving_castDim _ hkm hkm').map_eq,
      ← containingProbMeasure_eq_map_embedContaining e₁ hMq' hqn hkm']

/-- Orthogonal-complement duality homeomorphism `Containing M q ≃ₜ ContainedIn Mᗮ (n - q)`. -/
def orthComplContainingEquiv (M : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hqn : q ≤ n) :
    Containing M q ≃ₜ ContainedIn Mᗮ (n - q) where
  toFun L := ⟨orthComplEquiv hqn L.val, Submodule.orthogonal_le L.property⟩
  invFun K := ⟨(orthComplEquiv hqn).symm K.val, by
    simpa only [show ((orthComplEquiv hqn).symm K.val).toSubmodule = K.val.toSubmoduleᗮ from rfl,
      Submodule.orthogonal_orthogonal] using Submodule.orthogonal_le K.property⟩
  left_inv L := Subtype.ext ((orthComplEquiv hqn).left_inv L.val)
  right_inv K := Subtype.ext ((orthComplEquiv hqn).right_inv K.val)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp, grind =] theorem coe_orthComplContainingEquiv
    (M : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hqn : q ≤ n) (L : Containing M q) :
    (orthComplContainingEquiv M hqn L).val = orthComplEquiv hqn L.val := rfl.symm

/-- Orthogonal-complement duality `orthComplContainingEquiv` preserves relative Grassmannian
probability measures. -/
theorem measurePreserving_orthComplContainingEquiv (M : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hMq : Module.finrank ℝ M ≤ q) (hqn : q ≤ n) (hnq : n - q ≤ Module.finrank ℝ Mᗮ) :
    MeasurePreserving (orthComplContainingEquiv M hqn)
      (containingProbMeasure M q hMq hqn) (containedInProbMeasure Mᗮ (n - q) hnq) where
  measurable := by fun_prop
  map_eq := by
    let m₀ := Module.finrank ℝ Mᗮ; let k := q - Module.finrank ℝ M
    have hm : m₀ = n - Module.finrank ℝ M := finrank_orthogonal_eq M
    have hkm : k ≤ m₀ := by omega
    have hmk : m₀ - k = n - q := by omega
    let e₀ := (stdOrthonormalBasis ℝ Mᗮ).repr.symm; let c := castDim (n := m₀) hmk
    have hcomp : orthComplContainingEquiv M hqn ∘ embedContaining e₀ hMq =
        embedContainedIn e₀ ∘ c ∘ orthComplEquiv hkm := by
      funext W; apply Subtype.ext; apply Grassmannian.ext
      rw [Function.comp_apply, Function.comp_apply, Function.comp_apply,
        coe_orthComplContainingEquiv, toSubmodule_orthComplEquiv, toSubmodule_embedContaining,
        toSubmodule_embedContainedIn]
      change (M ⊔ W.toSubmodule.map (Mᗮ.subtype.comp e₀.toLinearIsometry.toLinearMap))ᗮ =
        W.toSubmoduleᗮ.map (Mᗮ.subtype.comp e₀.toLinearIsometry.toLinearMap)
      refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
      · rintro _ ⟨u, hu, rfl⟩
        rw [Submodule.mem_orthogonal]; intro z hz; rw [Submodule.mem_sup] at hz
        rcases hz with ⟨x, hx, _, ⟨w, hw, rfl⟩, rfl⟩
        change ⟪x + (e₀ w : EuclideanSpace ℝ (Fin n)), (e₀ u : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0
        have h1 : ⟪x, (e₀ u : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal M _).mp (e₀ u).property x hx
        have h2 : ⟪(e₀ w : EuclideanSpace ℝ (Fin n)), (e₀ u : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0 := by
          change ⟪e₀ w, e₀ u⟫_ℝ = 0; rw [e₀.inner_map_map]
          exact (Submodule.mem_orthogonal W.toSubmodule u).mp hu w hw
        rw [inner_add_left, h1, h2, add_zero]
      · have hsub_le : W.toSubmodule.map (Mᗮ.subtype.comp e₀.toLinearIsometry.toLinearMap) ≤ Mᗮ :=
          by rintro _ ⟨w, _, rfl⟩; exact (e₀ w).property
        have hW := W.finrank_eq
        have h_lhs := (finrank_map_subtype_comp e₀ W.toSubmoduleᗮ).trans
          (finrank_orthogonal_eq W.toSubmodule)
        have h_rhs := finrank_orthogonal_eq
          (M ⊔ W.toSubmodule.map (Mᗮ.subtype.comp e₀.toLinearIsometry.toLinearMap))
        have h_sup := (finrank_sup_of_le_orthogonal hsub_le).trans
          (congrArg (Module.finrank ℝ M + ·) (finrank_map_subtype_comp e₀ W.toSubmodule))
        omega
    rw [containingProbMeasure_def, containedInProbMeasure_def,
      Measure.map_map (by fun_prop) (by fun_prop), hcomp,
      ← Measure.map_map (by fun_prop) (c.continuous.measurable.comp (by fun_prop)),
      ← Measure.map_map (by fun_prop) (by fun_prop), (measurePreserving_orthComplEquiv hkm).map_eq,
      (measurePreserving_castDim hmk (Nat.sub_le m₀ k) hnq).map_eq]

/-- Direct-sum slice formula (`lintegral` form) for `containingProbMeasure`. -/
theorem lintegral_containingProbMeasure_eq_containedInProbMeasure
    (M : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hMq : Module.finrank ℝ M ≤ q) (hqn : q ≤ n)
    (hqM : q - Module.finrank ℝ M ≤ Module.finrank ℝ Mᗮ)
    {h : Containing M q → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ L : Containing M q, h L ∂containingProbMeasure M q hMq hqn =
      ∫⁻ W : ContainedIn Mᗮ (q - Module.finrank ℝ M),
        h ⟨⟨M ⊔ W.val.toSubmodule, by
            rw [finrank_sup_of_le_orthogonal W.property, W.val.finrank_eq]; omega⟩,
          le_sup_left⟩ ∂containedInProbMeasure Mᗮ (q - Module.finrank ℝ M) hqM := by
  rw [containingProbMeasure_eq_map_directSum M hMq hqn hqM, lintegral_map hh (by fun_prop)]
  exact lintegral_congr fun W ↦ congrArg h (Subtype.ext (Grassmannian.ext rfl))

/-- Direct-sum slice formula (Bochner `integral` form) for `containingProbMeasure`. -/
theorem integral_containingProbMeasure_eq_containedInProbMeasure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hMq : Module.finrank ℝ M ≤ q) (hqn : q ≤ n)
    (hqM : q - Module.finrank ℝ M ≤ Module.finrank ℝ Mᗮ) (h : Containing M q → E) :
    ∫ L : Containing M q, h L ∂containingProbMeasure M q hMq hqn =
      ∫ W : ContainedIn Mᗮ (q - Module.finrank ℝ M),
        h ⟨⟨M ⊔ W.val.toSubmodule, by
            rw [finrank_sup_of_le_orthogonal W.property, W.val.finrank_eq]; omega⟩,
          le_sup_left⟩ ∂containedInProbMeasure Mᗮ (q - Module.finrank ℝ M) hqM := by
  rw [containingProbMeasure_eq_map_directSum M hMq hqn hqM,
    (directSumContainingEquiv M hMq).measurableEmbedding.integral_map]
  exact integral_congr_ae (Filter.Eventually.of_forall fun W ↦
    congrArg h (Subtype.ext (Grassmannian.ext rfl)))

end RelativeContaining

/-! ### 4. Transitive Fubini Slice Integration on Nested Grassmannian Flags -/

section TransitiveFubini

private def containedInSliceMeasure (n p q : ℕ) (hp : p ≤ q) (M : Grassmannian n q) :
    Measure (Grassmannian n p) :=
  (containedInProbMeasure M.toSubmodule p (hp.trans_eq M.finrank_eq.symm)).map Subtype.val

private instance instIsProbabilityMeasureContainedInSliceMeasure (n p q : ℕ) (hp : p ≤ q)
    (M : Grassmannian n q) : IsProbabilityMeasure (containedInSliceMeasure n p q hp M) :=
  (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).2 inferInstance

private lemma containedInSliceMeasure_orthAct {n p q : ℕ} (hp : p ≤ q)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) (M : Grassmannian n q) :
    containedInSliceMeasure n p q hp (orthAct Q M) =
      (containedInSliceMeasure n p q hp M).map (orthAct Q) := by
  let U := MeasureTheory.orthToLinearIsometryEquiv Q
  have hpM : p ≤ Module.finrank ℝ M.toSubmodule := hp.trans_eq M.finrank_eq.symm
  have hpQM : p ≤ Module.finrank ℝ (M.toSubmodule.map U.toLinearMap) := by
    rw [LinearEquiv.finrank_map_eq, M.finrank_eq]; exact hp
  have hcomm : (Subtype.val : ContainedIn (M.toSubmodule.map U.toLinearMap) p → Grassmannian n p) ∘
      mapContainedIn U = orthAct Q ∘ Subtype.val := funext fun L ↦ coe_mapContainedIn U L
  rw [containedInSliceMeasure, containedInSliceMeasure]
  have hcongr : ∀ (S : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
      (hS : S = M.toSubmodule.map U.toLinearMap) (hpS : p ≤ Module.finrank ℝ S),
      (containedInProbMeasure S p hpS).map Subtype.val =
        (containedInProbMeasure (M.toSubmodule.map U.toLinearMap) p hpQM).map Subtype.val := by
    rintro _ rfl _; rfl
  rw [hcongr _ (toSubmodule_orthAct Q M) _, ← (measurePreserving_mapContainedIn U hpM hpQM).map_eq,
    Measure.map_map measurable_subtypeVal (by fun_prop), hcomm,
    ← Measure.map_map (measurable_orthAct_right Q) measurable_subtypeVal]

private lemma measurable_containedInSliceMeasure (n p q : ℕ) (hp : p ≤ q) (hq : q ≤ n) :
    Measurable (containedInSliceMeasure n p q hp) := by
  let M₀ := stdCoord n q hq
  have hquot :
      Topology.IsQuotientMap (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ orthAct Q M₀) := by
    have hc : Continuous fun Q ↦ orthAct Q M₀ :=
      (continuous_orthAct n q).comp (continuous_id.prodMk continuous_const)
    exact hc.isClosedMap.isQuotientMap hc fun M ↦ exists_orthAct_eq M₀ M
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    rfl isPiSystem_isOpen fun U hU ↦ ?_
  by_cases hU_univ : U = Set.univ
  · subst hU_univ; simp
  have hUc_ne : Uᶜ.Nonempty := Set.nonempty_compl.mpr hU_univ
  let g : ℕ → Grassmannian n p → ℝ≥0∞ :=
    fun k L ↦ ENNReal.ofReal (min 1 ((k : ℝ) * Metric.infDist L Uᶜ))
  have hg_cont : ∀ k : ℕ, Continuous (g k) := fun k ↦ ENNReal.continuous_ofReal.comp
    (continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt Uᶜ)))
  have hg_mono : Monotone g := fun i j hij L ↦ ENNReal.ofReal_le_ofReal
    (min_le_min_left 1 (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) Metric.infDist_nonneg))
  have hg_sup : ∀ L : Grassmannian n p, (⨆ k : ℕ, g k L) = U.indicator 1 L := fun L ↦ by
    by_cases hL : L ∈ U
    · have hd_pos : 0 < Metric.infDist L Uᶜ :=
        (hU.isClosed_compl.notMem_iff_infDist_pos hUc_ne).mp fun hc ↦ hc hL
      rw [Set.indicator_of_mem hL, Pi.one_apply]
      refine le_antisymm (iSup_le fun k ↦
        (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq ENNReal.ofReal_one) ?_
      obtain ⟨k, hk⟩ := exists_nat_ge (Metric.infDist L Uᶜ)⁻¹
      have h1 : 1 ≤ (k : ℝ) * Metric.infDist L Uᶜ :=
        (inv_mul_cancel₀ hd_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_right hk hd_pos.le)
      exact le_iSup_of_le k (by dsimp only [g]; rw [min_eq_left h1, ENNReal.ofReal_one])
    · simp [g, Set.indicator_of_notMem hL, Metric.infDist_zero_of_mem (show L ∈ Uᶜ from hL)]
  have heq : (fun M : Grassmannian n q ↦ containedInSliceMeasure n p q hp M U) =
      fun M ↦ ⨆ k : ℕ, ∫⁻ L, g k L ∂containedInSliceMeasure n p q hp M := by
    funext M; rw [← lintegral_iSup (fun k ↦ (hg_cont k).measurable) hg_mono]; simp_rw [hg_sup]
    exact (lintegral_indicator_one hU.measurableSet).symm
  rw [heq]; refine Measurable.iSup fun k ↦ Continuous.measurable (hquot.continuous_iff.mpr ?_)
  have hpull : ((fun M : Grassmannian n q ↦ ∫⁻ L, g k L ∂containedInSliceMeasure n p q hp M) ∘
      fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ orthAct Q M₀) =
      fun Q ↦ ∫⁻ L, g k (orthAct Q L) ∂containedInSliceMeasure n p q hp M₀ :=
    funext fun Q ↦ by
      rw [Function.comp_apply, containedInSliceMeasure_orthAct hp Q M₀,
        lintegral_map (hg_cont k).measurable (measurable_orthAct_right Q)]
  rw [hpull, continuous_iff_continuousAt]; intro Q₀
  exact tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ 1)
    (Filter.Eventually.of_forall fun Q ↦ (hg_cont k).measurable.comp (measurable_orthAct_right Q))
    (Filter.Eventually.of_forall fun Q ↦ Filter.Eventually.of_forall fun L ↦
      (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq ENNReal.ofReal_one)
    (by simp) (Filter.Eventually.of_forall fun L ↦
      ((hg_cont k).comp ((continuous_orthAct n p).comp
        (continuous_id.prodMk continuous_const))).continuousAt)

private lemma bind_containedInSliceMeasure_eq_probMeasure {n p q : ℕ} (hp : p ≤ q) (hq : q ≤ n) :
    (probMeasure n q hq).bind (containedInSliceMeasure n p q hp) =
      probMeasure n p (hp.trans hq) := by
  have hκ := measurable_containedInSliceMeasure n p q hp hq
  let ν := (probMeasure n q hq).bind (containedInSliceMeasure n p q hp)
  have : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ hκ.aemeasurable]; simp⟩
  refine eq_probMeasure_of_orthInvariant (hp.trans hq) ν fun Q ↦ ?_
  change ((probMeasure n q hq).bind (containedInSliceMeasure n p q hp)).map (orthAct Q) =
    (probMeasure n q hq).bind (containedInSliceMeasure n p q hp)
  rw [Measure.map_bind hκ.aemeasurable (measurable_orthAct_right Q).aemeasurable,
    show (fun M : Grassmannian n q ↦ (containedInSliceMeasure n p q hp M).map (orthAct Q)) =
      fun M ↦ containedInSliceMeasure n p q hp (orthAct Q M) from
      funext fun M ↦ (containedInSliceMeasure_orthAct hp Q M).symm,
    ← Measure.bind_map (measurable_orthAct_right Q).aemeasurable hκ.aemeasurable,
    (measurePreserving_orthAct hq Q).map_eq]

private lemma integral_slice_of_bind {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : α → Set β} {μ : Measure α}
    {ν_sub : ∀ a, Measure (p a)} {ν : Measure β}
    (hmeas : Measurable fun a ↦ (ν_sub a).map Subtype.val)
    (hbind : μ.bind (fun a ↦ (ν_sub a).map Subtype.val) = ν)
    {f : β → E} (hf : Integrable f ν) :
    ∫ a, (∫ b : p a, f b.val ∂ν_sub a) ∂μ = ∫ x, f x ∂ν := by
  let η : ProbabilityTheory.Kernel α β := ⟨fun a ↦ (ν_sub a).map Subtype.val, hmeas⟩
  let κ₀ : ProbabilityTheory.Kernel Unit α := ProbabilityTheory.Kernel.const Unit μ
  have hcomp_eq : (η ∘ₖ κ₀) () = ν := by
    rw [ProbabilityTheory.Kernel.comp_apply, ProbabilityTheory.Kernel.const_apply]
    exact hbind
  have hf' : Integrable f ((η ∘ₖ κ₀) ()) := hcomp_eq.symm ▸ hf
  have hint := ProbabilityTheory.Kernel.integral_comp hf'
  rw [hcomp_eq, ProbabilityTheory.Kernel.const_apply] at hint; rw [hint]
  refine integral_congr_ae ?_; filter_upwards [hf'.ae_of_comp] with a ha
  exact (integral_map measurable_subtypeVal.aemeasurable ha.aestronglyMeasurable).symm

/-- Transitive Fubini integration (`lintegral` form) for `ContainedIn` ($p \le q \le n$). -/
theorem lintegral_probMeasure_containedInProbMeasure {n p q : ℕ}
    (hp : p ≤ q) (hq : q ≤ n) {f : Grassmannian n p → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ M : Grassmannian n q, (∫⁻ L : ContainedIn M.toSubmodule p, f L.val
        ∂containedInProbMeasure M.toSubmodule p (hp.trans_eq M.finrank_eq.symm))
      ∂probMeasure n q hq = ∫⁻ L : Grassmannian n p, f L ∂probMeasure n p (hp.trans hq) := by
  have hκ := measurable_containedInSliceMeasure n p q hp hq
  rw [← bind_containedInSliceMeasure_eq_probMeasure hp hq,
    Measure.lintegral_bind hκ.aemeasurable hf.aemeasurable]
  exact lintegral_congr fun M ↦ (lintegral_map hf measurable_subtypeVal).symm

/-- Transitive Fubini integration (Bochner `integral` form) for `ContainedIn` ($p \le q \le n$). -/
theorem integral_probMeasure_containedInProbMeasure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n p q : ℕ}
    (hp : p ≤ q) (hq : q ≤ n) {f : Grassmannian n p → E}
    (hf : Integrable f (probMeasure n p (hp.trans hq))) :
    ∫ M : Grassmannian n q, (∫ L : ContainedIn M.toSubmodule p, f L.val
        ∂containedInProbMeasure M.toSubmodule p (hp.trans_eq M.finrank_eq.symm))
      ∂probMeasure n q hq = ∫ L : Grassmannian n p, f L ∂probMeasure n p (hp.trans hq) :=
  integral_slice_of_bind
    (p := fun M : Grassmannian n q ↦ {L : Grassmannian n p | L.toSubmodule ≤ M.toSubmodule})
    (measurable_containedInSliceMeasure n p q hp hq)
    (bind_containedInSliceMeasure_eq_probMeasure hp hq) hf

private def containingSliceMeasure (n r q : ℕ) (hrq : r ≤ q) (hq : q ≤ n)
    (M : Grassmannian n r) : Measure (Grassmannian n q) :=
  (containingProbMeasure M.toSubmodule q (M.finrank_eq.trans_le hrq) hq).map Subtype.val

private lemma containingSliceMeasure_eq (n r q : ℕ) (hrq : r ≤ q) (hq : q ≤ n)
    (M : Grassmannian n r) : containingSliceMeasure n r q hrq hq M =
      (containedInSliceMeasure n (n - q) (n - r) (Nat.sub_le_sub_left hrq n)
        (orthComplEquiv (hrq.trans hq) M)).map (orthComplEquiv hq).symm := by
  have hr : r ≤ n := hrq.trans hq
  have hnq : n - q ≤ Module.finrank ℝ M.toSubmoduleᗮ :=
    (Nat.sub_le_sub_left hrq n).trans_eq (orthComplEquiv hr M).finrank_eq.symm
  rw [containingSliceMeasure, containedInSliceMeasure]
  change _ = ((containedInProbMeasure M.toSubmoduleᗮ (n - q) hnq).map Subtype.val).map
    (orthComplEquiv hq).symm
  rw [← (measurePreserving_orthComplContainingEquiv M.toSubmodule
      (M.finrank_eq.trans_le hrq) hq hnq).map_eq,
    Measure.map_map measurable_subtypeVal (by fun_prop),
    Measure.map_map (by fun_prop) (measurable_subtypeVal.comp (by fun_prop))]
  congr 1; funext L
  change L.val = (orthComplEquiv hq).symm (orthComplContainingEquiv M.toSubmodule hq L).val
  rw [coe_orthComplContainingEquiv, Homeomorph.symm_apply_apply]

private lemma measurable_containingSliceMeasure (n r q : ℕ) (hrq : r ≤ q) (hq : q ≤ n) :
    Measurable (containingSliceMeasure n r q hrq hq) := by
  rw [show containingSliceMeasure n r q hrq hq = Measure.map (orthComplEquiv hq).symm ∘
      containedInSliceMeasure n (n - q) (n - r) (Nat.sub_le_sub_left hrq n) ∘
      orthComplEquiv (hrq.trans hq) from funext (containingSliceMeasure_eq n r q hrq hq)]
  exact (Measure.measurable_map _ (by fun_prop)).comp
    ((measurable_containedInSliceMeasure n (n - q) (n - r) (Nat.sub_le_sub_left hrq n)
      (Nat.sub_le n r)).comp (by fun_prop))

private lemma bind_containingSliceMeasure_eq_probMeasure {n r q : ℕ}
    (hrq : r ≤ q) (hq : q ≤ n) :
    (probMeasure n r (hrq.trans hq)).bind (containingSliceMeasure n r q hrq hq) =
      probMeasure n q hq := by
  have hr : r ≤ n := hrq.trans hq; have hsub : n - q ≤ n - r := Nat.sub_le_sub_left hrq n
  have hκ_in := measurable_containedInSliceMeasure n (n - q) (n - r) hsub (Nat.sub_le n r)
  rw [funext (containingSliceMeasure_eq n r q hrq hq), ← Measure.map_bind
      (f := fun M ↦ containedInSliceMeasure n (n - q) (n - r) hsub (orthComplEquiv hr M))
      (hκ_in.comp (by fun_prop)).aemeasurable (by fun_prop),
    ← Measure.bind_map (by fun_prop) hκ_in.aemeasurable,
    (measurePreserving_orthComplEquiv hr).map_eq,
    bind_containedInSliceMeasure_eq_probMeasure hsub (Nat.sub_le n r)]
  exact ((measurePreserving_orthComplEquiv hq).symm (orthComplEquiv hq).toMeasurableEquiv).map_eq

/-- Transitive Fubini integration (`lintegral` form) for `Containing` ($r \le q \le n$). -/
theorem lintegral_probMeasure_containingProbMeasure {n r q : ℕ}
    (hrq : r ≤ q) (hq : q ≤ n) {f : Grassmannian n q → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ M : Grassmannian n r, (∫⁻ L : Containing M.toSubmodule q, f L.val
        ∂containingProbMeasure M.toSubmodule q (M.finrank_eq.trans_le hrq) hq)
      ∂probMeasure n r (hrq.trans hq) = ∫⁻ L : Grassmannian n q, f L ∂probMeasure n q hq := by
  have hκ := measurable_containingSliceMeasure n r q hrq hq
  rw [← bind_containingSliceMeasure_eq_probMeasure hrq hq,
    Measure.lintegral_bind hκ.aemeasurable hf.aemeasurable]
  exact lintegral_congr fun M ↦ (lintegral_map hf measurable_subtypeVal).symm

/-- Transitive Fubini integration (Bochner `integral` form) for `Containing` ($r \le q \le n$). -/
theorem integral_probMeasure_containingProbMeasure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n r q : ℕ}
    (hrq : r ≤ q) (hq : q ≤ n) {f : Grassmannian n q → E}
    (hf : Integrable f (probMeasure n q hq)) :
    ∫ M : Grassmannian n r, (∫ L : Containing M.toSubmodule q, f L.val
        ∂containingProbMeasure M.toSubmodule q (M.finrank_eq.trans_le hrq) hq)
      ∂probMeasure n r (hrq.trans hq) = ∫ L : Grassmannian n q, f L ∂probMeasure n q hq :=
  integral_slice_of_bind
    (p := fun M : Grassmannian n r ↦ {L : Grassmannian n q | M.toSubmodule ≤ L.toSubmodule})
    (measurable_containingSliceMeasure n r q hrq hq)
    (bind_containingSliceMeasure_eq_probMeasure hrq hq) hf

end TransitiveFubini

end Grassmannian

end EuclideanSpace

end
