module

public import PaperLib.Topology.Grassmannian.Homogeneous
public import TauCeti.Analysis.InnerProductSpace.Projection.Gap.Basic
public import TauCeti.Analysis.InnerProductSpace.Projection.Gap.Distance
public import TauCeti.Topology.Grassmannian.Projectivization
public import TauCeti.Topology.Grassmannian.Stabilization
public import TauCeti.Topology.Grassmannian.Tautological
public import TauCeti.Topology.VectorBundle.Pullback

import TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle
import TauCeti.Topology.VectorBundle.Hom

/-!
# Orthogonal Complement Duality, Operator Projections, and the Gap Metric on Finite Grassmannians

Over `𝕜` satisfying `RCLike 𝕜` (`ℝ` or `ℂ`), each `r`-plane `V : TauCeti.finiteGrassmannian 𝕜 r N`
corresponds via `V.toEuclidean` to an `r`-dimensional subspace of `EuclideanSpace 𝕜 (Fin N)` with
orthogonal projection `starProjectionMap V`. We develop:

1. **Isometric pushforwards, orthogonal complement, projector locus, and gap distance**:
   closed embeddings `mapLinearIsometry` and homeomorphisms `mapLinearIsometryEquiv` along Euclidean
   linear isometries and unitary matrices; `orthogonal` sending `V` to `Vᗮ` of rank `N - r`;
   `projectorLocus 𝕜 r N` of rank-`r` self-adjoint idempotent operators; and the Kato projection gap
   `gapDist V W = ‖starProjectionMap V - starProjectionMap W‖`.
2. **Orthogonal complement duality and tautological complement pullback**:
   `starProjectionMap V.orthogonal = 1 - starProjectionMap V`, continuity and unitary equivariance
   of `orthogonal`, the sharp bijectivity criterion `Function.Bijective orthogonal ↔ r ≤ N`,
   involutivity up to `rankCongr`, `orthogonalHomeomorph`, `hyperplaneHomeomorphProjectivization`,
   and the total-space homeomorphism `tautologicalOrthogonalHomeomorphPullback` identifying
   `TautologicalOrthogonal 𝕜 r N` with `orthogonal *ᵖ Tautological 𝕜 (N - r) N`.
3. **Closed projector embedding, gap metric topology, and radius-`1` chart domain**:
   closedness/compactness of `projectorLocus 𝕜 r N`, trace `r`, and `projectorLocusHomeomorph`;
   invariance of `gapDist` under `orthogonal`, arbitrary linear isometries, `ambientInclusion`, and
   `ambientStabilization`, the equal-rank directed sine law, unit-ball characterizations of
   transversality and `Set.range graph`, and the compact metric carrier `WithGap 𝕜 r N`.

## Main declarations

* `TauCeti.finiteGrassmannian.mapLinearIsometry`, `mapLinearIsometryEquiv`,
  `isClosedEmbedding_mapLinearIsometry`, `mapLinearIsometryEquiv_unitary`: functorial pushforwards
  along linear isometries and compatibility with the homogeneous unitary action.
* `TauCeti.finiteGrassmannian.orthogonal`, `rankCongr`, `bijective_orthogonal_iff`,
  `orthogonalHomeomorph`, `hyperplaneHomeomorphProjectivization`: orthogonal complement duality.
* `TauCeti.finiteGrassmannian.tautologicalOrthogonalEquivPullback`,
  `tautologicalOrthogonalHomeomorphPullback`: `γ⊥ ≅ orthogonal *ᵖ γ`.
* `TauCeti.finiteGrassmannian.starProjectionMap`, `projectorLocus`, `trace_starProjectionMap`,
  `range_starProjectionMap_eq_projectorLocus`, `projectorLocusHomeomorph`: projector locus model.
* `TauCeti.finiteGrassmannian.gapDist`, `gapDist_mapLinearIsometry`,
  `gapDist_eq_directedProjectionGap`, `gapDist_lt_one_iff_disjoint_orthogonal`,
  `mem_range_graph_iff_gapDist_lt_one`, `mem_graphChart_source_iff_gapDist_lt_one`: Kato gap API.
* `TauCeti.finiteGrassmannian.WithGap`, `toWithGap`, `ofWithGap`, `instMetricSpaceWithGap`,
  `withGapHomeomorph`, `isOpen_iff_gapDist`, `isometry_starProjectionMap_withGap`: compact metric
  carrier and `finiteGrassmannian 𝕜 1 2` witnesses.

## References

* Ryan A. Robinett, Lorenzo Orecchia, Samantha J. Riesenfeld, *Manifold learning and
  optimization using tangent space proxies*, arXiv:2501.12678 (2025) (source licensed under CC
  BY 4.0).
-/

public section

open Bundle Module Set Topology
open scoped InnerProductSpace LinearAlgebra.Projectivization

namespace TauCeti.finiteGrassmannian

noncomputable section

/-! ### 1. Rank congruence, isometric pushforwards, orthogonal complement, and gap definitions -/

section RankCongr

variable {𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜] {N : ℕ}

/-- Canonical homeomorphism between `finiteGrassmannian 𝕜 r₁ N` and `finiteGrassmannian 𝕜 r₂ N`
induced by an equality of ranks `r₁ = r₂`, preserving the underlying coordinate submodule. -/
def rankCongr {r₁ r₂ : ℕ} (h : r₁ = r₂) :
    finiteGrassmannian 𝕜 r₁ N ≃ₜ finiteGrassmannian 𝕜 r₂ N where
  toFun V := ⟨V.val, V.property.trans h⟩
  invFun W := ⟨W.val, W.property.trans h.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by subst h; exact continuous_id
  continuous_invFun := by subst h; exact continuous_id

/-- Definitional formula for `rankCongr h V`. -/
theorem rankCongr_def {r₁ r₂ : ℕ} (h : r₁ = r₂) (V : finiteGrassmannian 𝕜 r₁ N) :
    rankCongr h V = ⟨V.val, V.property.trans h⟩ := (rfl)

/-- `rankCongr h` preserves the underlying coordinate submodule. -/
@[simp, grind =] theorem coe_rankCongr {r₁ r₂ : ℕ} (h : r₁ = r₂) (V : finiteGrassmannian 𝕜 r₁ N) :
    (rankCongr h V).val = V.val := (rfl)

/-- The inverse of `rankCongr h` is `rankCongr h.symm`. -/
@[simp] theorem rankCongr_symm {r₁ r₂ : ℕ} (h : r₁ = r₂) :
    (rankCongr (𝕜 := 𝕜) (N := N) h).symm = rankCongr h.symm := (rfl)

/-- `rankCongr` along reflexivity is the identity homeomorphism. -/
@[simp] theorem rankCongr_refl (r : ℕ) :
    rankCongr (𝕜 := 𝕜) (N := N) (rfl : r = r) = Homeomorph.refl _ := (rfl)

/-- Composing two `rankCongr` homeomorphisms corresponds to `Eq.trans`. -/
@[simp] theorem rankCongr_trans {r₁ r₂ r₃ : ℕ} (h₁ : r₁ = r₂) (h₂ : r₂ = r₃)
    (V : finiteGrassmannian 𝕜 r₁ N) :
    rankCongr h₂ (rankCongr h₁ V) = rankCongr (h₁.trans h₂) V := (rfl)

end RankCongr

section Definitions

variable {𝕜 : Type*} [RCLike 𝕜] {r N M K : ℕ}

private theorem starProjection_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {U W : Submodule 𝕜 E} [U.HasOrthogonalProjection] [W.HasOrthogonalProjection] (h : U = W) :
    U.starProjection = W.starProjection := by subst h; rfl

private theorem projectionGap_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {U₁ U₂ W₁ W₂ : Submodule 𝕜 E} [U₁.HasOrthogonalProjection] [U₂.HasOrthogonalProjection]
    [W₁.HasOrthogonalProjection] [W₂.HasOrthogonalProjection]
    (hU : U₁ = U₂) (hW : W₁ = W₂) :
    U₁.projectionGap W₁ = U₂.projectionGap W₂ := by subst hU; subst hW; rfl

/-- `rankCongr h` preserves the Euclidean subspace `toEuclidean`. -/
@[simp, grind =] theorem toEuclidean_rankCongr {r₁ r₂ : ℕ} (h : r₁ = r₂)
    (V : finiteGrassmannian 𝕜 r₁ N) : (rankCongr h V).toEuclidean = V.toEuclidean := by
  ext x; simp [mem_toEuclidean]

private theorem coordLinearMap_injective
    (L : EuclideanSpace 𝕜 (Fin N) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M)) :
    Function.Injective
      ((WithLp.linearEquiv 2 𝕜 (Fin M → 𝕜)).toLinearMap ∘ₗ
        L.toLinearMap ∘ₗ (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).symm.toLinearMap) :=
  fun _ _ h ↦ (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).symm.injective <|
    L.injective <| (WithLp.linearEquiv 2 𝕜 (Fin M → 𝕜)).injective h

/-- Pushforward of an `r`-plane in `finiteGrassmannian 𝕜 r N` along a linear isometry
`L : EuclideanSpace 𝕜 (Fin N) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M)`. -/
def mapLinearIsometry (L : EuclideanSpace 𝕜 (Fin N) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M))
    (V : finiteGrassmannian 𝕜 r N) : finiteGrassmannian 𝕜 r M :=
  map ((WithLp.linearEquiv 2 𝕜 (Fin M → 𝕜)).toLinearMap ∘ₗ
      L.toLinearMap ∘ₗ (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).symm.toLinearMap)
    (coordLinearMap_injective L) V

/-- Underlying coordinate submodule of `mapLinearIsometry L V`. -/
@[simp] theorem coe_mapLinearIsometry (L : EuclideanSpace 𝕜 (Fin N) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M))
    (V : finiteGrassmannian 𝕜 r N) :
    (mapLinearIsometry L V).val =
      V.val.map ((WithLp.linearEquiv 2 𝕜 (Fin M → 𝕜)).toLinearMap ∘ₗ
        L.toLinearMap ∘ₗ (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).symm.toLinearMap) := by
  rw [mapLinearIsometry, coe_map]

/-- Definitional characterization of `mapLinearIsometry L V` via `map`. -/
theorem mapLinearIsometry_def (L : EuclideanSpace 𝕜 (Fin N) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M))
    (V : finiteGrassmannian 𝕜 r N) :
    mapLinearIsometry L V =
      map ((WithLp.linearEquiv 2 𝕜 (Fin M → 𝕜)).toLinearMap ∘ₗ
          L.toLinearMap ∘ₗ (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).symm.toLinearMap)
        ((WithLp.linearEquiv 2 𝕜 (Fin M → 𝕜)).injective.comp
          (L.injective.comp (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).symm.injective)) V :=
  Subtype.ext ((coe_mapLinearIsometry L V).trans (coe_map _ _ V).symm)

/-- Coordinate membership criterion for `mapLinearIsometry L V`. -/
theorem mem_mapLinearIsometry_iff (L : EuclideanSpace 𝕜 (Fin N) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M))
    {V : finiteGrassmannian 𝕜 r N} {w : Fin M → 𝕜} :
    w ∈ (mapLinearIsometry L V).val ↔ ∃ v ∈ V.val, WithLp.ofLp (L (WithLp.toLp 2 v)) = w := by
  rw [coe_mapLinearIsometry, Submodule.mem_map]; rfl

/-- Transporting `mapLinearIsometry L V` to `EuclideanSpace 𝕜 (Fin M)` maps `V.toEuclidean` by `L`.
-/
@[simp, grind =] theorem toEuclidean_mapLinearIsometry
    (L : EuclideanSpace 𝕜 (Fin N) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M))
    (V : finiteGrassmannian 𝕜 r N) :
    (mapLinearIsometry L V).toEuclidean = V.toEuclidean.map L.toLinearMap := by
  ext x
  rw [mem_toEuclidean, mem_mapLinearIsometry_iff, Submodule.mem_map]
  exact ⟨fun ⟨v, hv, hvw⟩ ↦ ⟨WithLp.toLp 2 v, mem_toEuclidean.2 hv,
      (WithLp.linearEquiv 2 𝕜 (Fin M → 𝕜)).injective hvw⟩,
    fun ⟨y, hy, hxy⟩ ↦ ⟨y.ofLp, mem_toEuclidean.1 hy, congrArg WithLp.ofLp hxy⟩⟩

/-- Pushforward along the identity linear isometry fixes every `r`-plane. -/
@[simp] theorem mapLinearIsometry_id (V : finiteGrassmannian 𝕜 r N) :
    mapLinearIsometry LinearIsometry.id V = V :=
  toEuclidean_injective (by simp)

/-- Pushforward along a composition of linear isometries equals the composition of pushforwards. -/
@[simp] theorem mapLinearIsometry_comp
    (L₂ : EuclideanSpace 𝕜 (Fin M) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin K))
    (L₁ : EuclideanSpace 𝕜 (Fin N) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M))
    (V : finiteGrassmannian 𝕜 r N) :
    mapLinearIsometry (L₂.comp L₁) V = mapLinearIsometry L₂ (mapLinearIsometry L₁ V) := by
  apply toEuclidean_injective
  rw [toEuclidean_mapLinearIsometry, toEuclidean_mapLinearIsometry, toEuclidean_mapLinearIsometry,
    ← Submodule.map_comp]
  rfl

/-- `mapLinearIsometry L` is injective on `finiteGrassmannian 𝕜 r N`. -/
theorem mapLinearIsometry_injective (L : EuclideanSpace 𝕜 (Fin N) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M)) :
    Function.Injective (mapLinearIsometry (r := r) L) :=
  map_injective _ _

/-- `mapLinearIsometry L` is continuous on `finiteGrassmannian 𝕜 r N`. -/
@[fun_prop] theorem continuous_mapLinearIsometry
    (L : EuclideanSpace 𝕜 (Fin N) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M)) :
    Continuous (mapLinearIsometry (r := r) L) :=
  continuous_map _ _ (LinearMap.continuous_of_finiteDimensional _)

/-- Every Euclidean linear isometry `L : EuclideanSpace 𝕜 (Fin N) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M)`
induces a closed topological embedding of finite Grassmannians. -/
theorem isClosedEmbedding_mapLinearIsometry
    (L : EuclideanSpace 𝕜 (Fin N) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M)) :
    IsClosedEmbedding (mapLinearIsometry (r := r) L) :=
  isClosedEmbedding_map _ (coordLinearMap_injective L)

/-- Coordinate `ambientInclusion` agrees with `mapLinearIsometry` along extension by zero on `L²`.
-/
theorem ambientInclusion_eq_mapLinearIsometry (h : N ≤ M) (V : finiteGrassmannian 𝕜 r N) :
    ambientInclusion h V =
      mapLinearIsometry (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb h)) V := by
  apply Subtype.ext
  rw [coe_ambientInclusion, coe_mapLinearIsometry]
  refine congrArg (Submodule.map · V.val) (LinearMap.ext fun v ↦ funext fun j ↦ ?_)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, WithLp.linearEquiv_symm_apply,
    LinearIsometry.coe_toLinearMap, WithLp.linearEquiv_apply]
  by_cases hj : (j : ℕ) < N
  · obtain ⟨i, rfl⟩ : j ∈ range (Fin.castLE h) := by simpa [Fin.range_castLE] using hj
    rw [Function.ExtendByZero.linearMap_apply_of_injective 𝕜 (Fin.castLE_injective h)]
    exact (LinearIsometry.piLpExtendByZero_apply_apply (Fin.castLEEmb h) (WithLp.toLp 2 v) i).symm
  · have hnot : j ∉ range (Fin.castLE h) := by simpa [Fin.range_castLE] using hj
    have hnot' : j ∉ range (Fin.castLEEmb h) := by simpa [Fin.range_castLE] using hj
    rw [Function.ExtendByZero.linearMap_apply_of_notMem_range 𝕜 v hnot]
    exact (LinearIsometry.piLpExtendByZero_apply_eq_zero hnot' (WithLp.toLp 2 v)).symm

/-- One-step `ambientStabilization` agrees with `mapLinearIsometry` along `Fin.castLEEmb`. -/
theorem ambientStabilization_eq_mapLinearIsometry (V : finiteGrassmannian 𝕜 r N) :
    ambientStabilization V =
      mapLinearIsometry
        (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb (Nat.le_succ N))) V := by
  rw [← ambientInclusion_succ, ambientInclusion_eq_mapLinearIsometry]

/-- Homeomorphism `finiteGrassmannian 𝕜 r N ≃ₜ finiteGrassmannian 𝕜 r M` induced by a linear
isometry equivalence `L : EuclideanSpace 𝕜 (Fin N) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M)`. -/
def mapLinearIsometryEquiv (L : EuclideanSpace 𝕜 (Fin N) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M)) :
    finiteGrassmannian 𝕜 r N ≃ₜ finiteGrassmannian 𝕜 r M :=
  mapHomeomorph
    ((PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Fin N ↦ 𝕜)).symm.trans
      (L.toContinuousLinearEquiv.trans
        (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Fin M ↦ 𝕜))))

/-- Applying `mapLinearIsometryEquiv L` agrees with `mapLinearIsometry L.toLinearIsometry`. -/
@[simp, grind =] theorem mapLinearIsometryEquiv_apply
    (L : EuclideanSpace 𝕜 (Fin N) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M))
    (V : finiteGrassmannian 𝕜 r N) :
    mapLinearIsometryEquiv L V = mapLinearIsometry L.toLinearIsometry V :=
  Subtype.ext <| by rw [mapLinearIsometryEquiv, coe_mapHomeomorph_apply, coe_mapLinearIsometry]; rfl

/-- Applying the inverse of `mapLinearIsometryEquiv L` agrees with `mapLinearIsometry L.symm`. -/
theorem mapLinearIsometryEquiv_symm_apply
    (L : EuclideanSpace 𝕜 (Fin N) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M))
    (W : finiteGrassmannian 𝕜 r M) :
    (mapLinearIsometryEquiv L).symm W = mapLinearIsometry L.symm.toLinearIsometry W :=
  Subtype.ext <| by
    rw [mapLinearIsometryEquiv, mapHomeomorph_symm, coe_mapHomeomorph_apply, coe_mapLinearIsometry]
    rfl

/-- The inverse homeomorphism of `mapLinearIsometryEquiv L` is `mapLinearIsometryEquiv L.symm`. -/
@[simp] theorem mapLinearIsometryEquiv_symm
    (L : EuclideanSpace 𝕜 (Fin N) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M)) :
    (mapLinearIsometryEquiv (r := r) L).symm = mapLinearIsometryEquiv L.symm := by
  ext1 W; rw [mapLinearIsometryEquiv_symm_apply, mapLinearIsometryEquiv_apply]

/-- `mapLinearIsometryEquiv` along `LinearIsometryEquiv.refl` is the identity homeomorphism. -/
@[simp] theorem mapLinearIsometryEquiv_refl :
    mapLinearIsometryEquiv (r := r) (LinearIsometryEquiv.refl 𝕜 (EuclideanSpace 𝕜 (Fin N))) =
      Homeomorph.refl _ := by
  ext1 V; exact (mapLinearIsometryEquiv_apply _ V).trans (mapLinearIsometry_id V)

/-- Composing two `mapLinearIsometryEquiv` homeomorphisms corresponds to
`LinearIsometryEquiv.trans`. -/
@[simp] theorem mapLinearIsometryEquiv_trans
    (L₁ : EuclideanSpace 𝕜 (Fin N) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M))
    (L₂ : EuclideanSpace 𝕜 (Fin M) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin K)) :
    (mapLinearIsometryEquiv (r := r) L₁).trans (mapLinearIsometryEquiv L₂) =
      mapLinearIsometryEquiv (L₁.trans L₂) := by
  ext1 V
  rw [Homeomorph.trans_apply, mapLinearIsometryEquiv_apply, mapLinearIsometryEquiv_apply,
    mapLinearIsometryEquiv_apply, ← mapLinearIsometry_comp]
  rfl

/-- Unitary pushforward along `Matrix.UnitaryGroup.toLinearIsometryEquiv A` agrees with the
homogeneous left action `A • V`. -/
@[grind =] theorem mapLinearIsometryEquiv_unitary (A : Matrix.unitaryGroup (Fin N) 𝕜)
    (V : finiteGrassmannian 𝕜 r N) :
    mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv A) V = A • V := by
  apply Subtype.ext
  rw [mapLinearIsometryEquiv_apply, coe_mapLinearIsometry, coe_unitaryGroup_smul]
  congr 1; ext v i; simp [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]

/-- Orthogonal complement map `⊥_{r, N} : finiteGrassmannian 𝕜 r N → finiteGrassmannian 𝕜 (N - r) N`
sending an `r`-plane `V` to its orthogonal complement `Vᗮ` with respect to the standard Euclidean or
Hermitian inner product on `EuclideanSpace 𝕜 (Fin N)`. -/
def orthogonal (V : finiteGrassmannian 𝕜 r N) : finiteGrassmannian 𝕜 (N - r) N :=
  ⟨V.toEuclideanᗮ.comap (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).symm.toLinearMap, by
    rw [Submodule.comap_equiv_eq_map_symm, LinearEquiv.symm_symm]
    exact ((WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).finrank_map_eq _).trans
      (finrank_orthogonal_toEuclidean V)⟩

/-- Definitional formula for the underlying coordinate submodule of `V.orthogonal`. -/
theorem orthogonal_def (V : finiteGrassmannian 𝕜 r N) :
    V.orthogonal.val =
      V.toEuclideanᗮ.comap (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).symm.toLinearMap := (rfl)

/-- The Euclidean subspace of `V.orthogonal` is the orthogonal complement `V.toEuclideanᗮ`. -/
@[simp, grind =] theorem toEuclidean_orthogonal (V : finiteGrassmannian 𝕜 r N) :
    V.orthogonal.toEuclidean = V.toEuclideanᗮ := by
  ext x; rw [mem_toEuclidean, orthogonal_def]; exact Iff.rfl

/-- Coordinate characterization of membership in `V.orthogonal`: `y` is orthogonal to every `x ∈ V`.
-/
theorem mem_orthogonal_iff {V : finiteGrassmannian 𝕜 r N} {y : Fin N → 𝕜} :
    y ∈ V.orthogonal.val ↔ ∀ x ∈ V.val, ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_𝕜 = 0 := by
  rw [← mem_toEuclidean (x := WithLp.toLp 2 y), toEuclidean_orthogonal, Submodule.mem_orthogonal]
  exact ⟨fun h x hx ↦ h (WithLp.toLp 2 x) (mem_toEuclidean.2 hx),
    fun h u hu ↦ h u.ofLp (mem_toEuclidean.1 hu)⟩

/-- Orthogonal projection operator `P_V : EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin N)`
with range `V.toEuclidean` and kernel `V.toEuclideanᗮ`. -/
def starProjectionMap (V : finiteGrassmannian 𝕜 r N) :
    EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin N) :=
  V.toEuclidean.starProjection

/-- Definitional formula `starProjectionMap V = V.toEuclidean.starProjection`. -/
theorem starProjectionMap_def (V : finiteGrassmannian 𝕜 r N) :
    starProjectionMap V = V.toEuclidean.starProjection := (rfl)

/-- The range of `starProjectionMap V` is `V.toEuclidean`. -/
@[simp, grind =] theorem range_starProjectionMap (V : finiteGrassmannian 𝕜 r N) :
    LinearMap.range (starProjectionMap V).toLinearMap = V.toEuclidean := by
  rw [starProjectionMap_def]; exact V.toEuclidean.range_starProjection

/-- The kernel of `starProjectionMap V` is `V.toEuclideanᗮ`. -/
@[simp, grind =] theorem ker_starProjectionMap (V : finiteGrassmannian 𝕜 r N) :
    LinearMap.ker (starProjectionMap V).toLinearMap = V.toEuclideanᗮ := by
  rw [starProjectionMap_def]; exact V.toEuclidean.ker_starProjection

/-- Every `starProjectionMap V` is an idempotent continuous linear operator. -/
@[simp] theorem isIdempotentElem_starProjectionMap (V : finiteGrassmannian 𝕜 r N) :
    IsIdempotentElem (starProjectionMap V) := by
  rw [starProjectionMap_def]; exact V.toEuclidean.isIdempotentElem_starProjection

/-- Every `starProjectionMap V` is a self-adjoint continuous linear operator. -/
@[simp] theorem isSelfAdjoint_starProjectionMap (V : finiteGrassmannian 𝕜 r N) :
    IsSelfAdjoint (starProjectionMap V) := by
  rw [starProjectionMap_def]; exact isSelfAdjoint_starProjection V.toEuclidean

/-- The range of `starProjectionMap V` has `𝕜`-dimension `r`. -/
@[simp] theorem finrank_range_starProjectionMap (V : finiteGrassmannian 𝕜 r N) :
    finrank 𝕜 (LinearMap.range (starProjectionMap V).toLinearMap) = r := by
  rw [range_starProjectionMap, finrank_toEuclidean]

/-- `rankCongr h` preserves `starProjectionMap`. -/
@[simp] theorem starProjectionMap_rankCongr {r₁ r₂ : ℕ} (h : r₁ = r₂)
    (V : finiteGrassmannian 𝕜 r₁ N) :
    starProjectionMap (rankCongr h V) = starProjectionMap V :=
  starProjection_congr (toEuclidean_rankCongr h V)

/-- Continuity of the operator-valued orthogonal projection map `starProjectionMap`. -/
@[fun_prop] theorem continuous_starProjectionMap :
    Continuous (starProjectionMap (𝕜 := 𝕜) (r := r) (N := N)) :=
  continuous_starProjection_toEuclidean

variable (𝕜 r N) in
/-- The rank-`r` Hermitian projector locus `𝓛_{r, N}(𝕜)` consisting of bounded linear endomorphisms
of `EuclideanSpace 𝕜 (Fin N)` that are idempotent, self-adjoint, and have `r`-dimensional range. -/
def projectorLocus : Set (EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin N)) :=
  {P | IsIdempotentElem P ∧ IsSelfAdjoint P ∧ finrank 𝕜 (LinearMap.range P.toLinearMap) = r}

/-- Membership characterization for `projectorLocus 𝕜 r N`. -/
@[simp, grind =] theorem mem_projectorLocus_iff
    {P : EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin N)} :
    P ∈ projectorLocus 𝕜 r N ↔
      IsIdempotentElem P ∧ IsSelfAdjoint P ∧
        finrank 𝕜 (LinearMap.range P.toLinearMap) = r := (Iff.rfl)

/-- Kato projection-gap distance `d_gap(V, W) = ‖P_V - P_W‖` between `r`-planes in
`finiteGrassmannian 𝕜 r N`. -/
def gapDist (V W : finiteGrassmannian 𝕜 r N) : ℝ :=
  V.toEuclidean.projectionGap W.toEuclidean

/-- Definitional formula `gapDist V W = V.toEuclidean.projectionGap W.toEuclidean`. -/
theorem gapDist_def (V W : finiteGrassmannian 𝕜 r N) :
    gapDist V W = V.toEuclidean.projectionGap W.toEuclidean := (rfl)

/-- Operator-norm formula `gapDist V W = ‖starProjectionMap V - starProjectionMap W‖`. -/
theorem gapDist_eq_norm_sub (V W : finiteGrassmannian 𝕜 r N) :
    gapDist V W = ‖starProjectionMap V - starProjectionMap W‖ := by
  rw [gapDist_def, Submodule.projectionGap_def, starProjectionMap_def, starProjectionMap_def]

/-- Metric-distance formula `gapDist V W = dist (starProjectionMap V) (starProjectionMap W)`. -/
theorem gapDist_eq_dist_starProjectionMap (V W : finiteGrassmannian 𝕜 r N) :
    gapDist V W = dist (starProjectionMap V) (starProjectionMap W) := by
  rw [dist_eq_norm, gapDist_eq_norm_sub]

end Definitions

/-! ### 2. Closed projector embedding and orthogonal complement duality -/

section OrthogonalDuality

variable {𝕜 : Type*} [RCLike 𝕜] {r N M : ℕ}

/-- `starProjectionMap` is injective because `V.toEuclidean` is recovered as the range of `P_V`. -/
theorem starProjectionMap_injective :
    Function.Injective (starProjectionMap (𝕜 := 𝕜) (r := r) (N := N)) := fun V W h ↦
  toEuclidean_injective <| by rw [← range_starProjectionMap V, ← range_starProjectionMap W, h]

/-- `starProjectionMap` is a closed topological embedding of `finiteGrassmannian 𝕜 r N` into
`EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin N)`. -/
theorem isClosedEmbedding_starProjectionMap :
    IsClosedEmbedding (starProjectionMap (𝕜 := 𝕜) (r := r) (N := N)) :=
  continuous_starProjectionMap.isClosedEmbedding starProjectionMap_injective

/-- The orthogonal projection onto `V.orthogonal` is `1 - starProjectionMap V`. -/
@[simp, grind =] theorem starProjectionMap_orthogonal (V : finiteGrassmannian 𝕜 r N) :
    starProjectionMap V.orthogonal = 1 - starProjectionMap V := by
  rw [starProjectionMap_def, starProjection_congr (toEuclidean_orthogonal V),
    Submodule.starProjection_orthogonal', starProjectionMap_def]

/-- Orthogonal complementation commutes with every isometric linear automorphism of
`EuclideanSpace 𝕜 (Fin N)`. -/
theorem orthogonal_mapLinearIsometryEquiv
    (L : EuclideanSpace 𝕜 (Fin N) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin N))
    (V : finiteGrassmannian 𝕜 r N) :
    (mapLinearIsometryEquiv L V).orthogonal = mapLinearIsometryEquiv L V.orthogonal := by
  apply toEuclidean_injective
  rw [toEuclidean_orthogonal, mapLinearIsometryEquiv_apply, toEuclidean_mapLinearIsometry,
    mapLinearIsometryEquiv_apply, toEuclidean_mapLinearIsometry, toEuclidean_orthogonal]
  exact (V.toEuclidean.map_orthogonal_equiv L).symm

/-- Orthogonal complementation is equivariant with respect to `Matrix.unitaryGroup (Fin N) 𝕜`. -/
theorem orthogonal_mapLinearIsometryEquiv_unitary
    (A : Matrix.unitaryGroup (Fin N) 𝕜) (V : finiteGrassmannian 𝕜 r N) :
    (mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv A) V).orthogonal =
      mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv A) V.orthogonal :=
  orthogonal_mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv A) V

/-- Continuity of `orthogonal : finiteGrassmannian 𝕜 r N → finiteGrassmannian 𝕜 (N - r) N`. -/
@[fun_prop] theorem continuous_orthogonal : Continuous (orthogonal (𝕜 := 𝕜) (r := r) (N := N)) := by
  rw [isClosedEmbedding_starProjectionMap.isEmbedding.continuous_iff]
  have hcomp : starProjectionMap ∘ (orthogonal (𝕜 := 𝕜) (r := r) (N := N)) =
      fun V ↦ 1 - starProjectionMap V := funext starProjectionMap_orthogonal
  rw [hcomp]; exact continuous_const.sub continuous_starProjectionMap

/-- `orthogonal` is unconditionally injective for all `r, N : ℕ`. -/
theorem orthogonal_injective : Function.Injective (orthogonal (𝕜 := 𝕜) (r := r) (N := N)) :=
  fun V W h ↦ toEuclidean_injective <| Submodule.orthogonalComplement_eq_orthogonalComplement.1 <|
    (toEuclidean_orthogonal V).symm.trans <|
      (congrArg toEuclidean h).trans (toEuclidean_orthogonal W)

/-- `orthogonal` is unconditionally a closed topological embedding for all `r, N : ℕ`. -/
theorem isClosedEmbedding_orthogonal :
    IsClosedEmbedding (orthogonal (𝕜 := 𝕜) (r := r) (N := N)) :=
  continuous_orthogonal.isClosedEmbedding orthogonal_injective

/-- For `r ≤ N`, applying `orthogonal` twice recovers `V` up to `rankCongr (Nat.sub_sub_self h)`. -/
@[simp, grind =] theorem orthogonal_orthogonal_of_le (h : r ≤ N) (V : finiteGrassmannian 𝕜 r N) :
    rankCongr (Nat.sub_sub_self h) V.orthogonal.orthogonal = V := by
  apply toEuclidean_injective
  rw [toEuclidean_rankCongr, toEuclidean_orthogonal, toEuclidean_orthogonal,
    Submodule.orthogonal_orthogonal]

/-- Sharp surjectivity dichotomy: `orthogonal` on `finiteGrassmannian 𝕜 r N` is surjective if and
only if `r ≤ N`. -/
theorem surjective_orthogonal_iff :
    Function.Surjective (orthogonal (𝕜 := 𝕜) (r := r) (N := N)) ↔ r ≤ N := by
  refine ⟨fun hsurj ↦ ?_, fun hle W ↦ ?_⟩
  · obtain ⟨W⟩ := nonempty_iff_le (𝕜 := 𝕜).2 (Nat.sub_le N r)
    obtain ⟨V, -⟩ := hsurj W
    exact nonempty_iff_le.1 ⟨V⟩
  · refine ⟨rankCongr (Nat.sub_sub_self hle) W.orthogonal, toEuclidean_injective ?_⟩
    rw [toEuclidean_orthogonal, toEuclidean_rankCongr, toEuclidean_orthogonal,
      Submodule.orthogonal_orthogonal]

/-- Sharp bijectivity dichotomy: `orthogonal : finiteGrassmannian 𝕜 r N →
finiteGrassmannian 𝕜 (N - r) N` is bijective if and only if `r ≤ N`. -/
theorem bijective_orthogonal_iff :
    Function.Bijective (orthogonal (𝕜 := 𝕜) (r := r) (N := N)) ↔ r ≤ N := by
  rw [Function.Bijective, and_iff_right orthogonal_injective, surjective_orthogonal_iff]

variable (𝕜) in
/-- Involutive `U(N)`-equivariant orthogonal-complement homeomorphism
`finiteGrassmannian 𝕜 r N ≃ₜ finiteGrassmannian 𝕜 (N - r) N` for `r ≤ N`. -/
def orthogonalHomeomorph (h : r ≤ N) :
    finiteGrassmannian 𝕜 r N ≃ₜ finiteGrassmannian 𝕜 (N - r) N where
  toFun := orthogonal
  invFun W := rankCongr (Nat.sub_sub_self h) W.orthogonal
  left_inv V := orthogonal_orthogonal_of_le h V
  right_inv W := toEuclidean_injective <| by
    rw [toEuclidean_orthogonal, toEuclidean_rankCongr, toEuclidean_orthogonal,
      Submodule.orthogonal_orthogonal]
  continuous_toFun := continuous_orthogonal
  continuous_invFun := (rankCongr (Nat.sub_sub_self h)).continuous.comp continuous_orthogonal

/-- Evaluation of `orthogonalHomeomorph 𝕜 h` is `orthogonal`. -/
@[simp, grind =] theorem orthogonalHomeomorph_apply (h : r ≤ N) (V : finiteGrassmannian 𝕜 r N) :
    orthogonalHomeomorph 𝕜 h V = V.orthogonal := (rfl)

/-- Inverse evaluation of `orthogonalHomeomorph 𝕜 h` applies `orthogonal` followed by `rankCongr`.
-/
@[simp, grind =] theorem orthogonalHomeomorph_symm_apply (h : r ≤ N)
    (W : finiteGrassmannian 𝕜 (N - r) N) :
    (orthogonalHomeomorph 𝕜 h).symm W = rankCongr (Nat.sub_sub_self h) W.orthogonal := (rfl)

variable (𝕜) in
/-- Canonical homeomorphism `finiteGrassmannian 𝕜 N (N + 1) ≃ₜ Projectivization 𝕜 (Fin (N + 1) → 𝕜)`
identifying each hyperplane in `𝕜^(N + 1)` with its orthogonal normal line. -/
def hyperplaneHomeomorphProjectivization (N : ℕ) :
    finiteGrassmannian 𝕜 N (N + 1) ≃ₜ Projectivization 𝕜 (Fin (N + 1) → 𝕜) :=
  ((orthogonalHomeomorph 𝕜 (Nat.le_succ N)).trans
    (rankCongr (Nat.add_sub_cancel_left N 1))).trans
      (projectivizationHomeomorph 𝕜 (N + 1)).symm

/-- Definitional formula for `hyperplaneHomeomorphProjectivization 𝕜 N`. -/
theorem hyperplaneHomeomorphProjectivization_def (N : ℕ) :
    hyperplaneHomeomorphProjectivization 𝕜 N =
      ((orthogonalHomeomorph 𝕜 (Nat.le_succ N)).trans
        (rankCongr (Nat.add_sub_cancel_left N 1))).trans
          (projectivizationHomeomorph 𝕜 (N + 1)).symm := (rfl)

/-- The projective point associated to a hyperplane `V` has underlying `1`-dimensional subspace
equal to the normal line `V.orthogonal.1`. -/
@[simp, grind =] theorem submodule_hyperplaneHomeomorphProjectivization
    (V : finiteGrassmannian 𝕜 N (N + 1)) :
    (hyperplaneHomeomorphProjectivization 𝕜 N V).submodule = V.orthogonal.val := by
  rw [hyperplaneHomeomorphProjectivization_def]; simp

/-- Inverse of `hyperplaneHomeomorphProjectivization`: sending a projective line `p` to its
orthogonal hyperplane recovers `p.submodule` upon taking `orthogonal`. -/
@[simp] theorem coe_orthogonal_hyperplaneHomeomorphProjectivization_symm
    (p : Projectivization 𝕜 (Fin (N + 1) → 𝕜)) :
    ((hyperplaneHomeomorphProjectivization 𝕜 N).symm p).orthogonal.val = p.submodule := by
  simpa only [submodule_hyperplaneHomeomorphProjectivization] using
    congrArg Projectivization.submodule
      ((hyperplaneHomeomorphProjectivization 𝕜 N).apply_symm_apply p)

/-! ### 3. Tautological orthogonal complement bundle identification `γ⊥ ≅ orthogonal *ᵖ γ` -/
/-- Fibre bundle structure on the pullback `orthogonal *ᵖ Tautological 𝕜 (N - r) N` over
`finiteGrassmannian 𝕜 r N`. -/
instance instFiberBundlePullbackOrthogonalTautological :
    FiberBundle (Fin (N - r) → 𝕜)
      ((orthogonal : finiteGrassmannian 𝕜 r N → _) *ᵖ (Tautological 𝕜 (N - r) N)) :=
  FiberBundle.pullback (⟨orthogonal, continuous_orthogonal⟩ :
    C(finiteGrassmannian 𝕜 r N, finiteGrassmannian 𝕜 (N - r) N))

/-- Topological vector bundle structure on the pullback `orthogonal *ᵖ Tautological 𝕜 (N - r) N`
over `finiteGrassmannian 𝕜 r N`. -/
instance instVectorBundlePullbackOrthogonalTautological :
    VectorBundle 𝕜 (Fin (N - r) → 𝕜)
      ((orthogonal : finiteGrassmannian 𝕜 r N → _) *ᵖ (Tautological 𝕜 (N - r) N)) :=
  VectorBundle.pullback 𝕜 (⟨orthogonal, continuous_orthogonal⟩ :
    C(finiteGrassmannian 𝕜 r N, finiteGrassmannian 𝕜 (N - r) N))

/-- Canonical fibrewise continuous linear equivalence identifying the fibre of
`TautologicalOrthogonal 𝕜 r N` over `V` with the fibre of `orthogonal *ᵖ Tautological 𝕜 (N - r) N`
over `V`, acting as the identity on `EuclideanSpace 𝕜 (Fin N)`. -/
def tautologicalOrthogonalEquivPullback (V : finiteGrassmannian 𝕜 r N) :
    TautologicalOrthogonal 𝕜 r N V ≃L[𝕜]
      ((orthogonal : finiteGrassmannian 𝕜 r N → _) *ᵖ (Tautological 𝕜 (N - r) N)) V :=
  (LinearIsometryEquiv.ofEq _ _
    ((range_one_sub_starProjection_toEuclidean V).trans <|
      (toEuclidean_orthogonal V).symm.trans
        (Submodule.range_starProjection V.orthogonal.toEuclidean).symm)).toContinuousLinearEquiv

/-- `tautologicalOrthogonalEquivPullback V` preserves the underlying ambient vector in
`EuclideanSpace 𝕜 (Fin N)`. -/
theorem coe_tautologicalOrthogonalEquivPullback_apply (V : finiteGrassmannian 𝕜 r N)
    (v : TautologicalOrthogonal 𝕜 r N V) :
    Subtype.val (tautologicalOrthogonalEquivPullback V v : Tautological 𝕜 (N - r) N V.orthogonal) =
      v.val := (rfl)

/-- The inverse `(tautologicalOrthogonalEquivPullback V).symm` preserves the underlying ambient
vector in `EuclideanSpace 𝕜 (Fin N)`. -/
theorem coe_tautologicalOrthogonalEquivPullback_symm_apply (V : finiteGrassmannian 𝕜 r N)
    (v : ((orthogonal : finiteGrassmannian 𝕜 r N → _) *ᵖ (Tautological 𝕜 (N - r) N)) V) :
    Subtype.val ((tautologicalOrthogonalEquivPullback V).symm v) =
      Subtype.val (v : Tautological 𝕜 (N - r) N V.orthogonal) := (rfl)

variable (𝕜 r N) in
/-- Canonical total-space homeomorphism identifying the orthogonal complement bundle
`TautologicalOrthogonal 𝕜 r N` with the pullback bundle `orthogonal *ᵖ Tautological 𝕜 (N - r) N`
over the identity on `finiteGrassmannian 𝕜 r N` and acting as the identity inclusion on
`EuclideanSpace 𝕜 (Fin N)` in every fibre. -/
def tautologicalOrthogonalHomeomorphPullback :
    TotalSpace (Fin (N - r) → 𝕜) (TautologicalOrthogonal 𝕜 r N) ≃ₜ
      TotalSpace (Fin (N - r) → 𝕜)
        ((orthogonal : finiteGrassmannian 𝕜 r N → _) *ᵖ (Tautological 𝕜 (N - r) N)) :=
  bundleHomeomorph tautologicalOrthogonalEquivPullback <| by
    have hemb := (isEmbedding_totalSpace_range (Fin (N - r) → 𝕜)
      (fun V : finiteGrassmannian 𝕜 r N ↦ 1 - V.toEuclidean.starProjection)).continuous
    apply (inducing_pullbackTotalSpaceEmbedding _ _ _).continuous_iff.2
    refine (continuous_fst.comp hemb).prodMk
      ((isEmbedding_totalSpace_range _ _).isInducing.continuous_iff.2 ?_)
    exact (continuous_orthogonal.comp (continuous_fst.comp hemb)).prodMk (continuous_snd.comp hemb)

/-- Evaluation of `tautologicalOrthogonalHomeomorphPullback 𝕜 r N` on a total-space point. -/
@[simp] theorem tautologicalOrthogonalHomeomorphPullback_apply
    (p : TotalSpace (Fin (N - r) → 𝕜) (TautologicalOrthogonal 𝕜 r N)) :
    tautologicalOrthogonalHomeomorphPullback 𝕜 r N p =
      TotalSpace.mk' (Fin (N - r) → 𝕜) p.proj
        (tautologicalOrthogonalEquivPullback p.proj p.snd) :=
  bundleHomeomorph_apply _ _ p

/-- Evaluation of `(tautologicalOrthogonalHomeomorphPullback 𝕜 r N).symm` on a total-space point.
-/
@[simp] theorem tautologicalOrthogonalHomeomorphPullback_symm_apply
    (q : TotalSpace (Fin (N - r) → 𝕜)
      ((orthogonal : finiteGrassmannian 𝕜 r N → _) *ᵖ (Tautological 𝕜 (N - r) N))) :
    (tautologicalOrthogonalHomeomorphPullback 𝕜 r N).symm q =
      TotalSpace.mk' (Fin (N - r) → 𝕜) q.proj
        ((tautologicalOrthogonalEquivPullback q.proj).symm q.snd) :=
  bundleHomeomorph_symm_apply _ _ q

end OrthogonalDuality

/-! ### 4. Hermitian projector locus, trace identity, and Kato gap metric API -/

section ProjectorLocusAndGap

variable {𝕜 : Type*} [RCLike 𝕜] {r q N M : ℕ}

/-- Conjugation equivariance of `starProjectionMap` under any linear isometry equivalence
`L : EuclideanSpace 𝕜 (Fin N) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M)`. -/
theorem starProjectionMap_mapLinearIsometryEquiv
    (L : EuclideanSpace 𝕜 (Fin N) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M))
    (V : finiteGrassmannian 𝕜 r N) :
    starProjectionMap (mapLinearIsometryEquiv L V) =
      L.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        starProjectionMap V ∘L L.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun y ↦ ?_
  rw [starProjectionMap_def, starProjectionMap_def, mapLinearIsometryEquiv_apply,
    starProjection_congr (toEuclidean_mapLinearIsometry L.toLinearIsometry V)]
  exact V.toEuclidean.starProjection_map_apply L y

/-- Conjugation equivariance `P_{A · V} = A P_V A⁻¹` of `starProjectionMap` for
`A : Matrix.unitaryGroup (Fin N) 𝕜`. -/
theorem starProjectionMap_mapLinearIsometryEquiv_unitary
    (A : Matrix.unitaryGroup (Fin N) 𝕜) (V : finiteGrassmannian 𝕜 r N) :
    starProjectionMap
        (mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv A) V) =
      Matrix.toEuclideanCLM (𝕜 := 𝕜) (A : Matrix (Fin N) (Fin N) 𝕜) *
        starProjectionMap V *
          Matrix.toEuclideanCLM (𝕜 := 𝕜)
            ((A⁻¹ : Matrix.unitaryGroup (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) := by
  rw [starProjectionMap_mapLinearIsometryEquiv]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    mul_apply_eq_comp, mul_apply_eq_comp]
  have hinv : (Matrix.UnitaryGroup.toLinearIsometryEquiv A).symm x =
      Matrix.toEuclideanCLM (𝕜 := 𝕜)
        ((A⁻¹ : Matrix.unitaryGroup (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) x := by
    rw [← Matrix.UnitaryGroup.toLinearIsometryEquiv_inv_apply,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toEuclideanCLM_apply,
      Matrix.toLpLin_apply]
  have hfwd (y : EuclideanSpace 𝕜 (Fin N)) :
      Matrix.UnitaryGroup.toLinearIsometryEquiv A y =
        Matrix.toEuclideanCLM (𝕜 := 𝕜) (A : Matrix (Fin N) (Fin N) 𝕜) y := by
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toEuclideanCLM_apply,
      Matrix.toLpLin_apply]
  exact (hfwd _).trans (congrArg _ (congrArg _ hinv))

/-- The algebraic trace of `starProjectionMap V` on `EuclideanSpace 𝕜 (Fin N)` equals `r`. -/
@[simp, grind =] theorem trace_starProjectionMap (V : finiteGrassmannian 𝕜 r N) :
    LinearMap.trace 𝕜 (EuclideanSpace 𝕜 (Fin N)) (starProjectionMap V).toLinearMap = r := by
  have hidem :=
    ContinuousLinearMap.IsIdempotentElem.toLinearMap (isIdempotentElem_starProjectionMap V)
  rw [(LinearMap.IsIdempotentElem.isProj_range _ hidem).trace, finrank_range_starProjectionMap]

/-- Every orthogonal projection `starProjectionMap V` belongs to `projectorLocus 𝕜 r N`. -/
theorem starProjectionMap_mem_projectorLocus (V : finiteGrassmannian 𝕜 r N) :
    starProjectionMap V ∈ projectorLocus 𝕜 r N :=
  ⟨isIdempotentElem_starProjectionMap V, isSelfAdjoint_starProjectionMap V,
    finrank_range_starProjectionMap V⟩

/-- The image of `starProjectionMap` is the rank-`r` Hermitian projector locus
`projectorLocus 𝕜 r N`. -/
theorem range_starProjectionMap_eq_projectorLocus :
    Set.range (starProjectionMap (𝕜 := 𝕜) (r := r) (N := N)) = projectorLocus 𝕜 r N := by
  ext P; simp only [Set.mem_range, mem_projectorLocus_iff]
  refine ⟨fun ⟨V, hV⟩ ↦ hV ▸ starProjectionMap_mem_projectorLocus V, ?_⟩
  rintro ⟨hidem, hsa, hrk⟩
  obtain ⟨_, hP⟩ := isStarProjection_iff_eq_starProjection_range.mp ⟨hidem, hsa⟩
  let V : finiteGrassmannian 𝕜 r N :=
    ⟨(LinearMap.range P.toLinearMap).comap
      (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).symm.toLinearMap, by
      rw [Submodule.comap_equiv_eq_map_symm, LinearEquiv.symm_symm]
      exact ((WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).finrank_map_eq _).trans hrk⟩
  have hVE : V.toEuclidean = LinearMap.range P.toLinearMap := by
    ext x; rw [mem_toEuclidean]; exact Iff.rfl
  exact ⟨V, (starProjectionMap_def V).trans ((starProjection_congr hVE).trans hP.symm)⟩

/-- `projectorLocus 𝕜 r N` is compact in `EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin N)`.
-/
theorem isCompact_projectorLocus : IsCompact (projectorLocus 𝕜 r N) := by
  rw [← range_starProjectionMap_eq_projectorLocus]
  exact isCompact_range continuous_starProjectionMap

/-- `projectorLocus 𝕜 r N` is closed in `EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin N)`.
-/
theorem isClosed_projectorLocus : IsClosed (projectorLocus 𝕜 r N) :=
  isCompact_projectorLocus.isClosed

/-- Canonical homeomorphism `finiteGrassmannian 𝕜 r N ≃ₜ projectorLocus 𝕜 r N` induced by the closed
embedding `starProjectionMap`. -/
def projectorLocusHomeomorph : finiteGrassmannian 𝕜 r N ≃ₜ projectorLocus 𝕜 r N :=
  isClosedEmbedding_starProjectionMap.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr range_starProjectionMap_eq_projectorLocus)

/-- Definitional formula for `projectorLocusHomeomorph`. -/
theorem projectorLocusHomeomorph_def :
    (projectorLocusHomeomorph : finiteGrassmannian 𝕜 r N ≃ₜ projectorLocus 𝕜 r N) =
      isClosedEmbedding_starProjectionMap.isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr range_starProjectionMap_eq_projectorLocus) := (rfl)

/-- The underlying operator of `projectorLocusHomeomorph V` is `starProjectionMap V`. -/
@[simp, grind =] theorem coe_projectorLocusHomeomorph_apply (V : finiteGrassmannian 𝕜 r N) :
    (projectorLocusHomeomorph V :
      EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin N)) = starProjectionMap V := (rfl)

/-- The inverse `projectorLocusHomeomorph.symm` recovers `V` from `starProjectionMap V`. -/
@[simp, grind =] theorem projectorLocusHomeomorph_symm_apply (V : finiteGrassmannian 𝕜 r N) :
    projectorLocusHomeomorph.symm
      ⟨starProjectionMap V, starProjectionMap_mem_projectorLocus V⟩ = V :=
  projectorLocusHomeomorph.injective <| Subtype.ext <| by simp

/-- The Kato gap distance from any plane `V` to itself is zero. -/
@[simp, grind =] theorem gapDist_self (V : finiteGrassmannian 𝕜 r N) : gapDist V V = 0 := by
  rw [gapDist_def, Submodule.projectionGap_self]

/-- Symmetry of the Kato gap distance. -/
theorem gapDist_comm (V W : finiteGrassmannian 𝕜 r N) : gapDist V W = gapDist W V := by
  rw [gapDist_def, gapDist_def, Submodule.projectionGap_comm]

/-- Nonnegativity `0 ≤ gapDist V W`. -/
theorem gapDist_nonneg (V W : finiteGrassmannian 𝕜 r N) : 0 ≤ gapDist V W := by
  rw [gapDist_def]; exact Submodule.projectionGap_nonneg _ _

/-- Sharp upper bound `gapDist V W ≤ 1`. -/
theorem gapDist_le_one (V W : finiteGrassmannian 𝕜 r N) : gapDist V W ≤ 1 := by
  rw [gapDist_def]; exact Submodule.projectionGap_le_one _ _

/-- `gapDist V W` vanishes if and only if `V = W`. -/
@[simp, grind =] theorem gapDist_eq_zero_iff {V W : finiteGrassmannian 𝕜 r N} :
    gapDist V W = 0 ↔ V = W := by
  rw [gapDist_def, Submodule.projectionGap_eq_zero_iff]; exact toEuclidean_injective.eq_iff

/-- `gapDist V W` is strictly positive if and only if `V ≠ W`. -/
theorem gapDist_pos_iff {V W : finiteGrassmannian 𝕜 r N} : 0 < gapDist V W ↔ V ≠ W := by
  rw [lt_iff_le_and_ne, and_iff_right (gapDist_nonneg V W), ne_comm, ne_eq, gapDist_eq_zero_iff]

/-- Triangle inequality for `gapDist`. -/
theorem gapDist_triangle (U V W : finiteGrassmannian 𝕜 r N) :
    gapDist U W ≤ gapDist U V + gapDist V W := by
  simpa only [gapDist_eq_norm_sub] using
    norm_sub_le_norm_sub_add_norm_sub (starProjectionMap U) (starProjectionMap V)
      (starProjectionMap W)

/-- Joint continuity of `gapDist` on `finiteGrassmannian 𝕜 r N × finiteGrassmannian 𝕜 r N`. -/
@[fun_prop] theorem continuous_gapDist :
    Continuous fun p : finiteGrassmannian 𝕜 r N × finiteGrassmannian 𝕜 r N ↦ gapDist p.1 p.2 := by
  simp only [gapDist_eq_norm_sub]
  exact ((continuous_starProjectionMap.comp continuous_fst).sub
    (continuous_starProjectionMap.comp continuous_snd)).norm

/-- `rankCongr h` preserves `gapDist`. -/
@[simp, grind =] theorem gapDist_rankCongr {r₁ r₂ : ℕ} (h : r₁ = r₂)
    (V W : finiteGrassmannian 𝕜 r₁ N) :
    gapDist (rankCongr h V) (rankCongr h W) = gapDist V W :=
  projectionGap_congr (toEuclidean_rankCongr h V) (toEuclidean_rankCongr h W)

/-- Passing to orthogonal complements preserves `gapDist`. -/
@[simp, grind =] theorem gapDist_orthogonal (V W : finiteGrassmannian 𝕜 r N) :
    gapDist V.orthogonal W.orthogonal = gapDist V W := by
  rw [gapDist_def, gapDist_def,
    projectionGap_congr (toEuclidean_orthogonal V) (toEuclidean_orthogonal W),
    Submodule.projectionGap_orthogonal]

/-- Every Euclidean linear isometry `L : EuclideanSpace 𝕜 (Fin N) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M)`
preserves `gapDist` on `finiteGrassmannian 𝕜 r N`. -/
@[simp, grind =] theorem gapDist_mapLinearIsometry
    (L : EuclideanSpace 𝕜 (Fin N) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M))
    (V W : finiteGrassmannian 𝕜 r N) :
    gapDist (mapLinearIsometry L V) (mapLinearIsometry L W) = gapDist V W := by
  rw [gapDist_def, gapDist_def,
    projectionGap_congr (toEuclidean_mapLinearIsometry L V) (toEuclidean_mapLinearIsometry L W),
    Submodule.projectionGap_def, Submodule.projectionGap_def]
  set P := V.toEuclidean.starProjection - W.toEuclidean.starProjection
  set Q := (V.toEuclidean.map L.toLinearMap).starProjection -
    (W.toEuclidean.map L.toLinearMap).starProjection
  let R : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin M)) := LinearMap.range L.toLinearMap
  have hQ_apply (x : EuclideanSpace 𝕜 (Fin N)) : Q (L x) = L (P x) := by
    simp only [P, Q, sub_apply, map_sub, L.map_starProjection]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound Q (norm_nonneg P) fun y ↦ ?_)
    (ContinuousLinearMap.opNorm_le_bound P (norm_nonneg Q) fun x ↦ ?_)
  · obtain ⟨u, hu, z, hz, rfl⟩ := R.exists_add_mem_mem_orthogonal y
    obtain ⟨x, rfl⟩ : ∃ x, L x = u := hu
    have hzV : (V.toEuclidean.map L.toLinearMap).starProjection z = 0 := by
      rw [Submodule.starProjection_apply, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
        (Submodule.orthogonal_le LinearMap.map_le_range hz), ZeroMemClass.coe_zero]
    have hzW : (W.toEuclidean.map L.toLinearMap).starProjection z = 0 := by
      rw [Submodule.starProjection_apply, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
        (Submodule.orthogonal_le LinearMap.map_le_range hz), ZeroMemClass.coe_zero]
    have hQz : Q z = 0 := by simp [Q, hzV, hzW]
    rw [map_add, hQz, add_zero, hQ_apply, L.norm_map]
    refine (P.le_opNorm x).trans ?_
    gcongr; rw [← L.norm_map]
    exact R.mem_iff_forall_mem_orthogonal_norm_le_norm_add.1 (LinearMap.mem_range_self _ x) z hz
  · rw [← L.norm_map (P x), ← hQ_apply]; simpa only [L.norm_map] using Q.le_opNorm (L x)

/-- Every linear isometry equivalence `L : EuclideanSpace 𝕜 (Fin N) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M)`
preserves `gapDist`. -/
theorem gapDist_mapLinearIsometryEquiv
    (L : EuclideanSpace 𝕜 (Fin N) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M))
    (V W : finiteGrassmannian 𝕜 r N) :
    gapDist (mapLinearIsometryEquiv L V) (mapLinearIsometryEquiv L W) = gapDist V W := by
  rw [mapLinearIsometryEquiv_apply, mapLinearIsometryEquiv_apply, gapDist_mapLinearIsometry]

/-- Ambient unitary transformations `A : Matrix.unitaryGroup (Fin N) 𝕜` preserve `gapDist`. -/
theorem gapDist_mapLinearIsometryEquiv_unitary
    (A : Matrix.unitaryGroup (Fin N) 𝕜) (V W : finiteGrassmannian 𝕜 r N) :
    gapDist (mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv A) V)
        (mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv A) W) =
      gapDist V W :=
  gapDist_mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv A) V W

/-- Coordinate `ambientInclusion` is gap-isometric. -/
@[simp, grind =] theorem gapDist_ambientInclusion (h : N ≤ M) (V W : finiteGrassmannian 𝕜 r N) :
    gapDist (ambientInclusion h V) (ambientInclusion h W) = gapDist V W := by
  rw [ambientInclusion_eq_mapLinearIsometry, ambientInclusion_eq_mapLinearIsometry,
    gapDist_mapLinearIsometry]

/-- One-step `ambientStabilization` is gap-isometric. -/
@[simp, grind =] theorem gapDist_ambientStabilization (V W : finiteGrassmannian 𝕜 r N) :
    gapDist (ambientStabilization V) (ambientStabilization W) = gapDist V W := by
  rw [← ambientInclusion_succ, ← ambientInclusion_succ, gapDist_ambientInclusion]

/-- Equal-rank directed sine identity: for `V, W : finiteGrassmannian 𝕜 r N`, `gapDist V W` equals
the directed projection gap `V.toEuclidean.directedProjectionGap W.toEuclidean`. -/
theorem gapDist_eq_directedProjectionGap (V W : finiteGrassmannian 𝕜 r N) :
    gapDist V W = V.toEuclidean.directedProjectionGap W.toEuclidean := by
  rw [gapDist_def]
  exact Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq V.toEuclidean W.toEuclidean
    ((finrank_toEuclidean V).trans (finrank_toEuclidean W).symm)

/-- Equal-rank operator composition identity `gapDist V W = ‖P_{W⊥} P_V‖`. -/
theorem gapDist_eq_norm_comp_orthogonal (V W : finiteGrassmannian 𝕜 r N) :
    gapDist V W = ‖starProjectionMap W.orthogonal ∘L starProjectionMap V‖ := by
  rw [gapDist_eq_directedProjectionGap, Submodule.directedProjectionGap_def,
    starProjectionMap_def, starProjectionMap_def, starProjection_congr (toEuclidean_orthogonal W)]

/-! ### 5. Sharp unit-ball transversality and coordinate graph chart domain -/
/-- Sharp unit-ball transversality criterion: `gapDist V W < 1` if and only if
`V.toEuclidean ⊓ W.toEuclideanᗮ = ⊥`. -/
theorem gapDist_lt_one_iff_disjoint_orthogonal {V W : finiteGrassmannian 𝕜 r N} :
    gapDist V W < 1 ↔ Disjoint V.toEuclidean W.toEuclideanᗮ := by
  rw [gapDist_eq_directedProjectionGap, Submodule.directedProjectionGap_lt_one_iff]

/-- Symmetric unit-ball transversality criterion: `gapDist V W < 1` if and only if
`V.toEuclideanᗮ ⊓ W.toEuclidean = ⊥`. -/
theorem gapDist_lt_one_iff_orthogonal_disjoint {V W : finiteGrassmannian 𝕜 r N} :
    gapDist V W < 1 ↔ Disjoint V.toEuclideanᗮ W.toEuclidean := by
  rw [gapDist_comm, gapDist_lt_one_iff_disjoint_orthogonal, disjoint_comm]

/-- Complemented diameter-`1` criterion: `gapDist V W = 1` if and only if `V.toEuclidean` has a
nonzero intersection with `W.toEuclideanᗮ`. -/
theorem gapDist_eq_one_iff_not_disjoint_orthogonal {V W : finiteGrassmannian 𝕜 r N} :
    gapDist V W = 1 ↔ ¬ Disjoint V.toEuclidean W.toEuclideanᗮ := by
  rw [← gapDist_lt_one_iff_disjoint_orthogonal, not_lt]
  exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (gapDist_le_one V W) h⟩

/-- A subspace `V : finiteGrassmannian 𝕜 r (r + q)` lies in the image of the coordinate graph map
`graph : Matrix (Fin r) (Fin q) 𝕜 → finiteGrassmannian 𝕜 r (r + q)` if and only if its gap distance
to the first coordinate `r`-plane `graph 0` is strictly less than `1`. -/
theorem mem_range_graph_iff_gapDist_lt_one (V : finiteGrassmannian 𝕜 r (r + q)) :
    V ∈ Set.range (graph (𝕜 := 𝕜) (r := r) (q := q)) ↔ gapDist V (graph 0) < 1 := by
  obtain ⟨f, rfl⟩ := frameSpan_surjective V
  rw [← graphChart_source, frameSpan_mem_graphChart_source_iff,
    gapDist_lt_one_iff_disjoint_orthogonal]
  have hperp (y : EuclideanSpace 𝕜 (Fin (r + q))) :
      y ∈ (graph (0 : Matrix (Fin r) (Fin q) 𝕜)).toEuclideanᗮ ↔
        ∀ j : Fin r, y.ofLp (Fin.castAdd q j) = 0 := by
    rw [← basePlane_eq_graph_zero, Submodule.mem_orthogonal]; constructor
    · intro hy j
      have he : WithLp.toLp 2 (Pi.single (Fin.castAdd q j) (1 : 𝕜)) ∈
          (basePlane 𝕜 (Nat.le_add_right r q)).toEuclidean := by
        rw [mem_toEuclidean, coe_basePlane]; exact Submodule.subset_span ⟨j, rfl⟩
      simpa [PiLp.inner_apply, Pi.single_apply] using hy _ he
    · intro hy x hx
      rw [mem_toEuclidean, mem_basePlane_iff] at hx
      rw [PiLp.inner_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : (k : ℕ) < r
      · rw [show y.ofLp k = 0 from hy ⟨k, hk⟩, inner_zero_right]
      · rw [hx k (Nat.le_of_not_lt hk), inner_zero_left]
  set B : Matrix (Fin r) (Fin r) 𝕜 := Matrix.submatrix f.val id (Fin.castAdd q)
  rw [← Matrix.vecMul_injective_iff_isUnit,
    (show Function.Injective (fun c ↦ Matrix.vecMul c B) ↔
      ∀ c : Fin r → 𝕜, Matrix.vecMul c B = 0 → c = 0 from
      injective_iff_map_eq_zero (Matrix.vecMulLinear B)),
    Submodule.disjoint_def]
  constructor
  · intro hinj x hxV hxW
    rw [mem_toEuclidean, coe_frameSpan, Submodule.mem_span_range_iff_exists_fun] at hxV
    obtain ⟨c, hc⟩ := hxV
    have hvec : Matrix.vecMul c B = 0 := funext fun j ↦ by
      have hcj : (∑ i, c i • f.val i) (Fin.castAdd q j) = 0 :=
        (congrFun hc (Fin.castAdd q j)).trans ((hperp x).1 hxW j)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcj
      exact hcj
    have hc0 : c = 0 := hinj c hvec
    ext k; simpa [hc0] using (congrFun hc k).symm
  · intro hdisj c hc
    let v : Fin (r + q) → 𝕜 := ∑ i, c i • f.val i
    have hvV : WithLp.toLp 2 v ∈ (frameSpan f).toEuclidean := by
      rw [mem_toEuclidean, coe_frameSpan, Submodule.mem_span_range_iff_exists_fun]; exact ⟨c, rfl⟩
    have hvW : WithLp.toLp 2 v ∈ (graph (0 : Matrix (Fin r) (Fin q) 𝕜)).toEuclideanᗮ :=
      (hperp _).2 fun j ↦ by
        have hj : ∑ i, c i * f.val i (Fin.castAdd q j) = 0 := congrFun hc j
        simpa only [v, WithLp.ofLp_toLp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
    exact f.property.fintypeLinearCombination_injective
      (by simpa [v, Fintype.linearCombination_apply] using congrArg WithLp.ofLp (hdisj _ hvV hvW))

/-- The domain `(graphChart (𝕜 := 𝕜) (r := r) (q := q)).source` of the coordinate graph chart is
precisely the open unit `gapDist`-ball around `graph 0`. -/
theorem mem_graphChart_source_iff_gapDist_lt_one (V : finiteGrassmannian 𝕜 r (r + q)) :
    V ∈ (graphChart (𝕜 := 𝕜) (r := r) (q := q)).source ↔ gapDist V (graph 0) < 1 := by
  rw [graphChart_source, mem_range_graph_iff_gapDist_lt_one]

end ProjectorLocusAndGap

/-! ### 6. Compact gap-metric carrier `WithGap` and concrete `finiteGrassmannian 𝕜 1 2` witnesses -/

section WithGap

/-- Type carrier equipping `finiteGrassmannian 𝕜 r N` with its Kato projection-gap `MetricSpace`
structure (`dist x y = gapDist (ofWithGap x) (ofWithGap y)`). -/
@[ext]
structure WithGap (𝕜 : Type*) [RCLike 𝕜] (r N : ℕ) where
  /-- Underlying `r`-plane in `finiteGrassmannian 𝕜 r N`. -/
  val : finiteGrassmannian 𝕜 r N
variable {𝕜 : Type*} [RCLike 𝕜] {r N : ℕ}

/-- Canonical equivalence from `finiteGrassmannian 𝕜 r N` to `WithGap 𝕜 r N`. -/
def toWithGap : finiteGrassmannian 𝕜 r N ≃ WithGap 𝕜 r N :=
  ⟨WithGap.mk, WithGap.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical equivalence from `WithGap 𝕜 r N` to `finiteGrassmannian 𝕜 r N`, inverse to
`toWithGap`. -/
def ofWithGap : WithGap 𝕜 r N ≃ finiteGrassmannian 𝕜 r N := toWithGap.symm

/-- The inverse of `toWithGap` is `ofWithGap`. -/
@[simp] theorem toWithGap_symm_eq :
    (toWithGap (𝕜 := 𝕜) (r := r) (N := N)).symm = ofWithGap := (rfl)

/-- The inverse of `ofWithGap` is `toWithGap`. -/
@[simp] theorem ofWithGap_symm_eq :
    (ofWithGap (𝕜 := 𝕜) (r := r) (N := N)).symm = toWithGap := (rfl)

/-- Applying `ofWithGap` after `toWithGap` returns the original plane. -/
@[simp, grind =] theorem ofWithGap_toWithGap (V : finiteGrassmannian 𝕜 r N) :
    ofWithGap (toWithGap V) = V := (rfl)

/-- Applying `toWithGap` after `ofWithGap` returns the original element of `WithGap 𝕜 r N`. -/
@[simp, grind =] theorem toWithGap_ofWithGap (x : WithGap 𝕜 r N) :
    toWithGap (ofWithGap x) = x := (rfl)

/-- Kato projection-gap `MetricSpace` structure on `WithGap 𝕜 r N`. -/
instance instMetricSpaceWithGap : MetricSpace (WithGap 𝕜 r N) where
  dist x y := gapDist (ofWithGap x) (ofWithGap y)
  dist_self x := gapDist_self (ofWithGap x)
  dist_comm x y := gapDist_comm (ofWithGap x) (ofWithGap y)
  dist_triangle x y z := gapDist_triangle (ofWithGap x) (ofWithGap y) (ofWithGap z)
  eq_of_dist_eq_zero h := ofWithGap.injective (gapDist_eq_zero_iff.1 h)

/-- Distance on `WithGap 𝕜 r N` equals `gapDist` on underlying planes. -/
@[simp, grind =] theorem dist_withGap (x y : WithGap 𝕜 r N) :
    dist x y = gapDist (ofWithGap x) (ofWithGap y) := (rfl)

/-- Distance between `toWithGap V` and `toWithGap W` equals `gapDist V W`. -/
@[grind =] theorem dist_toWithGap (V W : finiteGrassmannian 𝕜 r N) :
    dist (toWithGap V) (toWithGap W) = gapDist V W := (rfl)

/-- The operator-projection embedding `x ↦ starProjectionMap (ofWithGap x)` is an isometry from
`WithGap 𝕜 r N` into `EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin N)`. -/
theorem isometry_starProjectionMap_withGap :
    Isometry (fun x : WithGap 𝕜 r N ↦ starProjectionMap (ofWithGap x)) :=
  Isometry.of_dist_eq fun x y ↦ (gapDist_eq_dist_starProjectionMap (ofWithGap x) (ofWithGap y)).symm

/-- Canonical homeomorphism `WithGap 𝕜 r N ≃ₜ finiteGrassmannian 𝕜 r N`, witnessing that the Kato
projection-gap metric induces the frame-quotient topology on `finiteGrassmannian 𝕜 r N`. -/
def withGapHomeomorph : WithGap 𝕜 r N ≃ₜ finiteGrassmannian 𝕜 r N where
  toEquiv := ofWithGap
  continuous_toFun :=
    isClosedEmbedding_starProjectionMap.isEmbedding.continuous_iff.2
      isometry_starProjectionMap_withGap.continuous
  continuous_invFun :=
    isometry_starProjectionMap_withGap.isEmbedding.continuous_iff.2 continuous_starProjectionMap

/-- The underlying equivalence of `withGapHomeomorph` is `ofWithGap`. -/
theorem withGapHomeomorph_def :
    (withGapHomeomorph : WithGap 𝕜 r N ≃ₜ finiteGrassmannian 𝕜 r N).toEquiv = ofWithGap := (rfl)

/-- Evaluation of `withGapHomeomorph` is `ofWithGap`. -/
@[simp, grind =] theorem withGapHomeomorph_apply (x : WithGap 𝕜 r N) :
    withGapHomeomorph x = ofWithGap x := (rfl)

/-- Evaluation of `withGapHomeomorph.symm` is `toWithGap`. -/
@[simp, grind =] theorem withGapHomeomorph_symm_apply (V : finiteGrassmannian 𝕜 r N) :
    withGapHomeomorph.symm V = toWithGap V := (rfl)

/-- `WithGap 𝕜 r N` is a compact metric space. -/
instance instCompactSpaceWithGap : CompactSpace (WithGap 𝕜 r N) :=
  withGapHomeomorph.symm.compactSpace

/-- Open sets in `finiteGrassmannian 𝕜 r N` are characterized by `gapDist`-balls. -/
theorem isOpen_iff_gapDist {U : Set (finiteGrassmannian 𝕜 r N)} :
    IsOpen U ↔ ∀ V ∈ U, ∃ ε > 0, ∀ W, gapDist V W < ε → W ∈ U := by
  rw [← withGapHomeomorph.isOpen_preimage, Metric.isOpen_iff]
  refine ⟨fun h V hV ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨ε, hε, hball⟩ := h (toWithGap V) (by simpa using hV)
    refine ⟨ε, hε, fun W hW ↦ ?_⟩
    have hmem : toWithGap W ∈ Metric.ball (toWithGap V) ε := by
      rwa [Metric.mem_ball, dist_toWithGap, gapDist_comm]
    simpa using hball hmem
  · obtain ⟨ε, hε, hball⟩ := h (ofWithGap x) hx
    refine ⟨ε, hε, fun y hy ↦ hball (ofWithGap y) ?_⟩
    rw [Metric.mem_ball, dist_withGap, gapDist_comm] at hy; exact hy

/-- `WithGap 𝕜 1 2` is nontrivial. -/
instance instNontrivialWithGapOneTwo : Nontrivial (WithGap 𝕜 1 2) :=
  let : Nontrivial (finiteGrassmannian 𝕜 1 2) := nontrivial_of_lt zero_lt_one one_lt_two
  toWithGap.symm.nontrivial

/-- Concrete witness on `finiteGrassmannian 𝕜 1 2` with strictly positive gap distance:
`0 < gapDist (graph 0) (graph 1)`. -/
theorem gapDist_graph_zero_graph_one_pos :
    0 < gapDist (graph (0 : Matrix (Fin 1) (Fin 1) 𝕜)) (graph (1 : Matrix (Fin 1) (Fin 1) 𝕜)) :=
  gapDist_pos_iff.2 fun h ↦ zero_ne_one (congrFun (congrFun (graph_injective h) 0) 0)

/-- Concrete witness on `finiteGrassmannian 𝕜 1 2` inside the open unit gap ball:
`gapDist (graph 0) (graph 1) < 1`. -/
theorem gapDist_graph_zero_graph_one_lt_one :
    gapDist (graph (0 : Matrix (Fin 1) (Fin 1) 𝕜)) (graph (1 : Matrix (Fin 1) (Fin 1) 𝕜)) < 1 := by
  rw [gapDist_comm]; exact (mem_range_graph_iff_gapDist_lt_one _).1 (mem_range_self 1)

/-- Concrete orthogonal-coordinate-line witness on `finiteGrassmannian 𝕜 1 2` attaining diameter
`1`: `gapDist (graph 0) (rankCongr _ (graph 0).orthogonal) = 1`. -/
theorem gapDist_graph_zero_orthogonal_eq_one :
    gapDist (graph (0 : Matrix (Fin 1) (Fin 1) 𝕜))
      (rankCongr (Nat.add_sub_cancel 1 1 : 2 - 1 = 1)
        (graph (0 : Matrix (Fin 1) (Fin 1) 𝕜)).orthogonal) = 1 := by
  rw [gapDist_eq_one_iff_not_disjoint_orthogonal, toEuclidean_rankCongr, toEuclidean_orthogonal,
    Submodule.orthogonal_orthogonal, disjoint_self]
  intro hbot
  have hfin := finrank_toEuclidean (graph (0 : Matrix (Fin 1) (Fin 1) 𝕜))
  rw [hbot, finrank_bot] at hfin; exact zero_ne_one hfin

/-- The second coordinate line `rankCongr _ (graph 0).orthogonal` in `finiteGrassmannian 𝕜 1 2`
lies outside the first coordinate graph chart `Set.range graph`. -/
theorem orthogonal_graph_zero_notMem_range_graph :
    rankCongr (Nat.add_sub_cancel 1 1 : 2 - 1 = 1)
      (graph (0 : Matrix (Fin 1) (Fin 1) 𝕜)).orthogonal ∉
        Set.range (graph (𝕜 := 𝕜) (r := 1) (q := 1)) := by
  rw [mem_range_graph_iff_gapDist_lt_one, gapDist_comm, gapDist_graph_zero_orthogonal_eq_one]
  exact lt_irrefl 1

/-- Non-tautology witness for `projectorLocus 𝕜 1 2`: the zero operator on
`EuclideanSpace 𝕜 (Fin 2)` does not belong to `projectorLocus 𝕜 1 2`. -/
theorem zero_notMem_projectorLocus_one_two :
    (0 : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)) ∉ projectorLocus 𝕜 1 2 := by
  rw [mem_projectorLocus_iff]; rintro ⟨-, -, hrk⟩
  rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, finrank_bot] at hrk
  exact zero_ne_one hrk

end WithGap

end

end TauCeti.finiteGrassmannian
