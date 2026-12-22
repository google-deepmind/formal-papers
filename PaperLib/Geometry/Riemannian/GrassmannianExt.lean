module

public import PaperLib.Topology.Grassmannian.ChordalMetric
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Induced

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# The Real Grassmannian as a Smooth Riemannian Manifold

This module constructs the smooth real Grassmannian manifold `Manifold.RealGrassmannian p r` of
`r`-dimensional linear subspaces of `EuclideanSpace ℝ (Fin p)`, wrapping
`TauCeti.finiteGrassmannian ℝ r p` as a dedicated smooth Riemannian manifold carrier under
standard Lean axioms.

Following Milnor and Stasheff (1974, Section 5) and Edelman, Arias, and Smith (1998, Section 2.5):
1. Each `U : Manifold.RealGrassmannian p r` is associated with its `r`-dimensional subspace
   `U.submodule` of `EuclideanSpace ℝ (Fin p)`, orthogonal projection `U.starProjection`, and
   `p × p` symmetric idempotent rank-`r` projection matrix `U.projectorMatrix`.
2. Transporting the permuted coordinate-graph charts `TauCeti.finiteGrassmannian.permGraphChart`
   equips `Manifold.RealGrassmannian p r` with a real-analytic (`ω`) boundaryless manifold
   structure modelled on `Matrix (Fin r) (Fin (p - r)) ℝ`, together with the universal smoothness
   criterion `Manifold.RealGrassmannian.contMDiff_iff_projectorMatrix`. Matrix-valued manifold
   statements use Mathlib's `L∞` operator norm: enable `open scoped Matrix.Norms.Operator` and
   `attribute [local instance] Matrix.linftyOpTopologicalSpace` (and
   `NormedAddCommGroup.toSeminormedAddCommGroup` when needed) when invoking them downstream.
3. Rescaling the orthogonal projector matrix by `1 / √2` gives an analytic immersion
   `Manifold.RealGrassmannian.projectorImmersion` into `EuclideanSpace ℝ (Fin p × Fin p)` whose
   pullback metric defines the canonical `O(p)`-invariant Riemannian bundle structure on
   `Manifold.RealGrassmannian p r` and whose ambient chordal distance recovers
   `TauCeti.finiteGrassmannian.chordalDist`.

## Main declarations

* `Manifold.RealGrassmannian`, `Manifold.RealGrassmannian.toFiniteGrassmannian`,
  `Manifold.RealGrassmannian.submodule`, `Manifold.RealGrassmannian.starProjection`,
  `Manifold.RealGrassmannian.projectorMatrix`.
* `Manifold.RealGrassmannian.projectorMatrix_isSymm`,
  `Manifold.RealGrassmannian.projectorMatrix_mul_self`,
  `Manifold.RealGrassmannian.projectorMatrix_trace`,
  `Manifold.RealGrassmannian.projectorMatrix_injective`,
  `Manifold.RealGrassmannian.projectorMatrix_eq_mul_transpose_of_orthonormal`.
* `Manifold.RealGrassmannian.toFiniteGrassmannianHomeomorph`,
  `Manifold.RealGrassmannian.isClosedEmbedding_projectorMatrix`,
  `Manifold.RealGrassmannian.isEmpty_of_lt`, `Manifold.RealGrassmannian.nonempty_iff`,
  `Manifold.RealGrassmannian.instNontrivialTwoOne`.
* `Manifold.RealGrassmannian.ModelSpace`, `Manifold.RealGrassmannian.model`,
  `Manifold.RealGrassmannian.coordGraphChart`,
  `Manifold.RealGrassmannian.exists_mem_coordGraphChart_source`,
  `Manifold.RealGrassmannian.instChartedSpace`, `Manifold.RealGrassmannian.instIsManifold`,
  `Manifold.RealGrassmannian.contMDiff_projectorMatrix`,
  `Manifold.RealGrassmannian.contMDiff_iff_projectorMatrix`.
* `Manifold.RealGrassmannian.projectorImmersion`,
  `Manifold.RealGrassmannian.contMDiff_projectorImmersion`,
  `Manifold.RealGrassmannian.injective_mvfderiv_projectorImmersion`,
  `Manifold.RealGrassmannian.riemannianMetric`, `Manifold.RealGrassmannian.instRiemannianBundle`,
  `Manifold.RealGrassmannian.instIsContMDiffRiemannianBundle`,
  `Manifold.RealGrassmannian.instIsContinuousRiemannianBundle`,
  `Manifold.RealGrassmannian.inner_tangentSpace`,
  `Manifold.RealGrassmannian.dist_projectorImmersion_eq_chordalDist`.

## References

* Dian Jin, Jeremy Coulson, *Online Subspace Learning on Flag Manifolds for System
  Identification*, arXiv:2511.06416 (2026) (source licensed under CC BY 4.0).
-/

public section

open Bundle Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Operator Topology

namespace Manifold

/-- The smooth real Grassmannian $\mathrm{Gr}(p, r)$ of $r$-dimensional linear subspaces of
`EuclideanSpace ℝ (Fin p)`, wrapping `TauCeti.finiteGrassmannian ℝ r p`. -/
@[ext]
structure RealGrassmannian (p r : ℕ) : Type where
  /-- The underlying `r`-plane in `TauCeti.finiteGrassmannian ℝ r p`. -/
  val : TauCeti.finiteGrassmannian ℝ r p

namespace RealGrassmannian

noncomputable section

/-! ### 1. Carrier, Euclidean Subspace, Orthogonal Projection, and Projector Matrix -/

section Carrier

variable {p r : ℕ}

/-- Canonical equivalence between `RealGrassmannian p r` and `TauCeti.finiteGrassmannian ℝ r p`.
-/
def toFiniteGrassmannian (p r : ℕ) :
    RealGrassmannian p r ≃ TauCeti.finiteGrassmannian ℝ r p where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional formula for `toFiniteGrassmannian`. -/
theorem toFiniteGrassmannian_def (p r : ℕ) :
    toFiniteGrassmannian p r = ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

/-- Applying `toFiniteGrassmannian` extracts `U.val`. -/
@[simp, grind =]
theorem toFiniteGrassmannian_apply (U : RealGrassmannian p r) :
    toFiniteGrassmannian p r U = U.val := by rfl

/-- Applying `(toFiniteGrassmannian p r).symm` wraps a finite Grassmannian element. -/
@[simp, grind =]
theorem toFiniteGrassmannian_symm_apply (V : TauCeti.finiteGrassmannian ℝ r p) :
    (toFiniteGrassmannian p r).symm V = ⟨V⟩ := by rfl

/-- The `r`-dimensional subspace of `EuclideanSpace ℝ (Fin p)` represented by `U`. -/
def submodule (U : RealGrassmannian p r) : Submodule ℝ (EuclideanSpace ℝ (Fin p)) :=
  U.val.toEuclidean

/-- Definitional formula `U.submodule = U.val.toEuclidean`. -/
theorem submodule_def (U : RealGrassmannian p r) :
    U.submodule = U.val.toEuclidean := by rfl

/-- Every `U : RealGrassmannian p r` has `ℝ`-dimension `r`. -/
@[simp]
theorem finrank_submodule (U : RealGrassmannian p r) :
    Module.finrank ℝ U.submodule = r := by
  rw [submodule_def]
  exact U.val.finrank_toEuclidean

/-- Two points of `RealGrassmannian p r` are equal if and only if their Euclidean subspaces agree.
-/
theorem submodule_injective :
    Function.Injective (submodule (p := p) (r := r)) :=
  fun _ _ h ↦ RealGrassmannian.ext (TauCeti.finiteGrassmannian.toEuclidean_injective h)

/-- Extensionality of `RealGrassmannian p r` via `submodule`. -/
theorem ext_submodule {U₁ U₂ : RealGrassmannian p r}
    (h : U₁.submodule = U₂.submodule) : U₁ = U₂ :=
  submodule_injective h

/-- Orthogonal projection operator onto `U.submodule` on `EuclideanSpace ℝ (Fin p)`. -/
def starProjection (U : RealGrassmannian p r) :
    EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  U.submodule.starProjection

/-- Definitional formula `U.starProjection = U.submodule.starProjection`. -/
theorem starProjection_def (U : RealGrassmannian p r) :
    U.starProjection = U.submodule.starProjection := by rfl

private theorem starProjection_eq_starProjectionMap (U : RealGrassmannian p r) :
    U.starProjection = TauCeti.finiteGrassmannian.starProjectionMap U.val := by
  rw [starProjection_def, submodule_def, ← TauCeti.finiteGrassmannian.starProjectionMap_def]

/-- The range of `U.starProjection` is `U.submodule`. -/
@[simp]
theorem range_starProjection (U : RealGrassmannian p r) :
    LinearMap.range U.starProjection.toLinearMap = U.submodule := by
  rw [starProjection_def]
  exact U.submodule.range_starProjection

/-- `starProjection` is injective on `RealGrassmannian p r`. -/
theorem starProjection_injective :
    Function.Injective (starProjection (p := p) (r := r)) := by
  intro U₁ U₂ h
  rw [starProjection_eq_starProjectionMap, starProjection_eq_starProjectionMap] at h
  exact RealGrassmannian.ext (TauCeti.finiteGrassmannian.starProjectionMap_injective h)

/-- The `p × p` orthogonal projection matrix representing `U.starProjection` in the standard
orthonormal basis `EuclideanSpace.basisFun (Fin p) ℝ`. -/
def projectorMatrix (U : RealGrassmannian p r) : Matrix (Fin p) (Fin p) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin p) ℝ).toBasis U.starProjection.toLinearMap

/-- Definitional formula for `projectorMatrix`. -/
theorem projectorMatrix_def (U : RealGrassmannian p r) :
    U.projectorMatrix =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin p) ℝ).toBasis U.starProjection.toLinearMap := by rfl

private theorem projectorMatrix_eq_toEuclideanCLM_symm (U : RealGrassmannian p r) :
    U.projectorMatrix = (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)).symm U.starProjection := by
  rfl

/-- `Matrix.toEuclideanCLM` maps `U.projectorMatrix` back to `U.starProjection`. -/
@[simp]
theorem toEuclideanCLM_projectorMatrix (U : RealGrassmannian p r) :
    Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) U.projectorMatrix = U.starProjection := by
  rw [projectorMatrix_eq_toEuclideanCLM_symm]
  exact (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)).apply_symm_apply U.starProjection

/-- Entry formula `U.projectorMatrix i j = ⟪e_i, U.starProjection e_j⟫`. -/
theorem projectorMatrix_apply (U : RealGrassmannian p r) (i j : Fin p) :
    U.projectorMatrix i j =
      ⟪EuclideanSpace.single i (1 : ℝ),
        U.starProjection (EuclideanSpace.single j (1 : ℝ))⟫_ℝ := by
  rw [← toEuclideanCLM_projectorMatrix, Matrix.inner_toEuclideanCLM]
  simp [Matrix.mulVec, dotProduct]

/-- Every `U.projectorMatrix` is symmetric. -/
theorem projectorMatrix_isSymm (U : RealGrassmannian p r) :
    U.projectorMatrix.IsSymm := by
  have hsa : IsSelfAdjoint U.projectorMatrix := by
    rw [projectorMatrix_eq_toEuclideanCLM_symm, starProjection_def]
    exact (isSelfAdjoint_starProjection U.submodule).map
      (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)).symm
  simpa [Matrix.IsSymm, IsSelfAdjoint, Matrix.star_eq_conjTranspose] using hsa

/-- Transpose simplification `(U.projectorMatrix)ᵀ = U.projectorMatrix`. -/
@[simp]
theorem projectorMatrix_transpose (U : RealGrassmannian p r) :
    U.projectorMatrixᵀ = U.projectorMatrix :=
  U.projectorMatrix_isSymm

/-- Every `U.projectorMatrix` is idempotent. -/
@[simp]
theorem projectorMatrix_mul_self (U : RealGrassmannian p r) :
    U.projectorMatrix * U.projectorMatrix = U.projectorMatrix := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ))
  rw [map_mul, toEuclideanCLM_projectorMatrix, starProjection_def]
  exact (U.submodule.isIdempotentElem_starProjection).eq

/-- The trace of `U.projectorMatrix` equals `(r : ℝ)`. -/
@[simp]
theorem projectorMatrix_trace (U : RealGrassmannian p r) :
    U.projectorMatrix.trace = (r : ℝ) := by
  rw [projectorMatrix_def,
    ← LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin p) ℝ).toBasis,
    starProjection_eq_starProjectionMap]
  exact TauCeti.finiteGrassmannian.trace_starProjectionMap U.val

/-- `projectorMatrix` is injective on `RealGrassmannian p r`. -/
theorem projectorMatrix_injective :
    Function.Injective (projectorMatrix (p := p) (r := r)) := by
  intro U₁ U₂ h
  apply starProjection_injective
  rw [← toEuclideanCLM_projectorMatrix U₁, ← toEuclideanCLM_projectorMatrix U₂, h]

/-- Orthonormal frame formula: if `V : Matrix (Fin p) (Fin r) ℝ` has `Vᵀ * V = 1` and its columns
in `EuclideanSpace ℝ (Fin p)` span `U.submodule`, then `U.projectorMatrix = V * Vᵀ`. -/
theorem projectorMatrix_eq_mul_transpose_of_orthonormal {U : RealGrassmannian p r}
    {V : Matrix (Fin p) (Fin r) ℝ} (hV : Vᵀ * V = 1)
    (hspan :
      Submodule.span ℝ
          (Set.range fun j : Fin r ↦
            (WithLp.toLp 2 (fun i ↦ V i j) : EuclideanSpace ℝ (Fin p))) =
        U.submodule) :
    U.projectorMatrix = V * Vᵀ := by
  have hVc : Vᴴ * V = 1 := by simpa using hV
  have hU : U.val = TauCeti.finiteGrassmannian.ofOrthonormalCols V hVc := by
    apply TauCeti.finiteGrassmannian.toEuclidean_injective
    rw [TauCeti.finiteGrassmannian.toEuclidean_ofOrthonormalCols, ← submodule_def]
    exact hspan.symm
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ))
  rw [toEuclideanCLM_projectorMatrix, starProjection_eq_starProjectionMap, hU,
    TauCeti.finiteGrassmannian.starProjectionMap_ofOrthonormalCols]
  simp

end Carrier

/-! ### 2. Topology, Compactness, Dichotomies, and Closed Projector Embedding -/

section Topology

variable {p r : ℕ}

/-- Topology on `RealGrassmannian p r` induced from `TauCeti.finiteGrassmannian ℝ r p`. -/
instance instTopologicalSpace : TopologicalSpace (RealGrassmannian p r) :=
  TopologicalSpace.induced val inferInstance

/-- Canonical homeomorphism between `RealGrassmannian p r` and `TauCeti.finiteGrassmannian ℝ r p`.
-/
def toFiniteGrassmannianHomeomorph (p r : ℕ) :
    RealGrassmannian p r ≃ₜ TauCeti.finiteGrassmannian ℝ r p where
  toEquiv := toFiniteGrassmannian p r
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

/-- Applying `toFiniteGrassmannianHomeomorph` extracts `U.val`. -/
@[simp, grind =]
theorem toFiniteGrassmannianHomeomorph_apply (U : RealGrassmannian p r) :
    toFiniteGrassmannianHomeomorph p r U = U.val := by rfl

/-- Applying `(toFiniteGrassmannianHomeomorph p r).symm` wraps a finite Grassmannian element. -/
@[simp, grind =]
theorem toFiniteGrassmannianHomeomorph_symm_apply (V : TauCeti.finiteGrassmannian ℝ r p) :
    (toFiniteGrassmannianHomeomorph p r).symm V = ⟨V⟩ := by rfl

instance instT2Space : T2Space (RealGrassmannian p r) :=
  (toFiniteGrassmannianHomeomorph p r).symm.t2Space

instance instCompactSpace : CompactSpace (RealGrassmannian p r) :=
  (toFiniteGrassmannianHomeomorph p r).symm.compactSpace

instance instSecondCountableTopology : SecondCountableTopology (RealGrassmannian p r) :=
  (toFiniteGrassmannianHomeomorph p r).isInducing.secondCountableTopology

/-- `RealGrassmannian p r` is empty whenever `p < r`. -/
theorem isEmpty_of_lt (h : p < r) : IsEmpty (RealGrassmannian p r) :=
  ⟨fun U ↦ absurd (TauCeti.finiteGrassmannian.nonempty_iff_le.1 ⟨U.val⟩) (not_le_of_gt h)⟩

/-- `RealGrassmannian p r` is nonempty if and only if `r ≤ p`. -/
theorem nonempty_iff : Nonempty (RealGrassmannian p r) ↔ r ≤ p :=
  (toFiniteGrassmannian p r).nonempty_congr.trans TauCeti.finiteGrassmannian.nonempty_iff_le

/-- Concrete nontriviality witness: `RealGrassmannian 2 1` (`ℝℙ¹`) has at least two distinct
lines. -/
instance instNontrivialTwoOne : Nontrivial (RealGrassmannian 2 1) :=
  have _ : Nontrivial (TauCeti.finiteGrassmannian ℝ 1 2) :=
    TauCeti.finiteGrassmannian.nontrivial_iff.2 ⟨by omega, by omega⟩
  (toFiniteGrassmannian 2 1).symm.injective.nontrivial

/-- Continuity of the orthogonal projector matrix map `projectorMatrix`. -/
@[fun_prop]
theorem continuous_projectorMatrix :
    Continuous (projectorMatrix (p := p) (r := r)) := by
  have heq :
      projectorMatrix (p := p) (r := r) =
        (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)).symm ∘
          TauCeti.finiteGrassmannian.starProjectionMap ∘ val := by
    funext U
    simp [projectorMatrix_eq_toEuclideanCLM_symm, starProjection_eq_starProjectionMap]
  rw [heq]
  exact Matrix.continuous_toEuclideanCLM_symm.comp
    (TauCeti.finiteGrassmannian.continuous_starProjectionMap.comp continuous_induced_dom)

/-- `projectorMatrix` is a closed topological embedding into `Matrix (Fin p) (Fin p) ℝ`. -/
theorem isClosedEmbedding_projectorMatrix :
    Topology.IsClosedEmbedding (projectorMatrix (p := p) (r := r)) :=
  continuous_projectorMatrix.isClosedEmbedding projectorMatrix_injective

end Topology

/-! ### 3. Coordinate-Graph Smooth Manifold Structure and Universal Smoothness -/

/-- Local `L∞` operator-norm topology on finite real matrices matching `Matrix.Norms.Operator`. -/
local instance instMatrixLinftyOpTop (m n : Type*) [Fintype m] [Fintype n] :
    TopologicalSpace (Matrix m n ℝ) :=
  Matrix.linftyOpTopologicalSpace m n ℝ

/-- Local forgetful coercion from `NormedAddCommGroup` to `SeminormedAddCommGroup` for matrix
models. -/
local instance instNormedToSeminormed {E : Type*} [NormedAddCommGroup E] :
    SeminormedAddCommGroup E :=
  NormedAddCommGroup.toSeminormedAddCommGroup

section SmoothAtlas

/-- Model vector space `Matrix (Fin r) (Fin (p - r)) ℝ` of `RealGrassmannian p r`. -/
abbrev ModelSpace (p r : ℕ) : Type := Matrix (Fin r) (Fin (p - r)) ℝ

/-- Boundaryless `ModelWithCorners` on `ModelSpace p r`. -/
abbrev model (p r : ℕ) : ModelWithCorners ℝ (ModelSpace p r) (ModelSpace p r) :=
  𝓘(ℝ, ModelSpace p r)

private theorem contDiff_linear {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {k : ℕ∞ω}
    (L : E₁ →ₗ[ℝ] E₂) : ContDiff ℝ k L :=
  L.toContinuousLinearMap.contDiff

private theorem contDiffAt_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l m n : Type*} [Fintype l] [Fintype m] [Fintype n] {k : ℕ∞ω}
    {f : E → Matrix l m ℝ} {g : E → Matrix m n ℝ} {x : E}
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun y ↦ f y * g y) x := by
  let B : Matrix l m ℝ →L[ℝ] Matrix m n ℝ →L[ℝ] Matrix l n ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun A := LinearMap.toContinuousLinearMap
          { toFun C := A * C
            map_add' C₁ C₂ := Matrix.mul_add A C₁ C₂
            map_smul' c C := Matrix.mul_smul A c C }
        map_add' A₁ A₂ := by ext C i j; simp [Matrix.add_mul]
        map_smul' c A := by ext C i j; simp [Matrix.smul_mul] }
  exact (B.isBoundedBilinearMap.contDiff.contDiffAt).comp x (hf.prodMk hg)

private theorem contDiff_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l m n : Type*} [Fintype l] [Fintype m] [Fintype n] {k : ℕ∞ω}
    {f : E → Matrix l m ℝ} {g : E → Matrix m n ℝ}
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun y ↦ f y * g y) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ contDiffAt_matrix_mul hf.contDiffAt hg.contDiffAt

private theorem contDiff_adjugate {n : ℕ} {k : ℕ∞ω} :
    ContDiff ℝ k (Matrix.adjugate : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
  let toMat : (Fin n → Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap
  have hentry : ∀ i j : Fin n,
      ContDiff ℝ k (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.adjugate i j) := by
    intro i j
    simp only [Matrix.adjugate_apply]
    let updLinear : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      { toFun M := M.updateRow j 0
        map_add' M₁ M₂ := by ext a b; by_cases ha : a = j <;> simp [Matrix.updateRow_apply, ha]
        map_smul' c M := by ext a b; by_cases ha : a = j <;> simp [Matrix.updateRow_apply, ha] }
    have hupd : ContDiff ℝ k
        (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.updateRow j (Pi.single i 1)) := by
      have heq : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.updateRow j (Pi.single i 1)) =
          fun M ↦ updLinear M + (0 : Matrix (Fin n) (Fin n) ℝ).updateRow j (Pi.single i 1) := by
        funext M; ext a b; by_cases ha : a = j <;> simp [updLinear, Matrix.updateRow_apply, ha]
      rw [heq]
      exact (contDiff_linear updLinear).add contDiff_const
    exact Matrix.contDiff_det.comp hupd
  have hpi : ContDiff ℝ k
      (fun M : Matrix (Fin n) (Fin n) ℝ ↦ fun i j : Fin n ↦ M.adjugate i j) :=
    contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦ hentry i j
  exact (contDiff_linear toMat).comp hpi

private theorem contDiffAt_matrix_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {k : ℕ∞ω} {g : E → Matrix (Fin n) (Fin n) ℝ} {x : E}
    (hg : ContDiffAt ℝ k g x) (hdet : (g x).det ≠ 0) :
    ContDiffAt ℝ k (fun y ↦ (g y)⁻¹) x := by
  have heq : (fun y ↦ (g y)⁻¹) = fun y ↦ ((g y).det)⁻¹ • (g y).adjugate := by
    funext y
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  have hdet_smooth : ContDiffAt ℝ k (fun y ↦ ((g y).det)⁻¹) x :=
    (contDiffAt_inv ℝ hdet).comp x (Matrix.contDiff_det.contDiffAt.comp x hg)
  have hadj_smooth : ContDiffAt ℝ k (fun y ↦ (g y).adjugate) x :=
    contDiff_adjugate.contDiffAt.comp x hg
  exact hdet_smooth.smul hadj_smooth

/-- Permuted coordinate-graph chart on `RealGrassmannian p r` for `r ≤ p` and
`σ : Equiv.Perm (Fin (r + (p - r)))`. -/
def coordGraphChart {p r : ℕ} (hr : r ≤ p) (σ : Equiv.Perm (Fin (r + (p - r)))) :
    OpenPartialHomeomorph (RealGrassmannian p r) (ModelSpace p r) :=
  ((toFiniteGrassmannianHomeomorph p r).trans
      (TauCeti.finiteGrassmannian.mapHomeomorph
        (LinearEquiv.funCongrLeft ℝ ℝ
          (finCongr (Nat.add_sub_of_le hr)).symm).toContinuousLinearEquiv.symm))
    |>.transOpenPartialHomeomorph (TauCeti.finiteGrassmannian.permGraphChart σ)

/-- The target of every `coordGraphChart hr σ` is all of `ModelSpace p r`. -/
@[simp]
theorem coordGraphChart_target {p r : ℕ} (hr : r ≤ p)
    (σ : Equiv.Perm (Fin (r + (p - r)))) :
    (coordGraphChart hr σ).target = Set.univ :=
  TauCeti.finiteGrassmannian.permGraphChart_target σ

/-- Every `r`-plane in `RealGrassmannian p r` (`r ≤ p`) lies in the domain of
`coordGraphChart hr σ` for some permutation `σ`. -/
theorem exists_mem_coordGraphChart_source {p r : ℕ} (hr : r ≤ p) (U : RealGrassmannian p r) :
    ∃ σ : Equiv.Perm (Fin (r + (p - r))), U ∈ (coordGraphChart hr σ).source := by
  let eHomeo :=
    (toFiniteGrassmannianHomeomorph p r).trans
      (TauCeti.finiteGrassmannian.mapHomeomorph (r := r)
        (LinearEquiv.funCongrLeft ℝ ℝ
          (finCongr (Nat.add_sub_of_le hr)).symm).toContinuousLinearEquiv.symm)
  obtain ⟨σ, A, hA⟩ := TauCeti.finiteGrassmannian.exists_permGraph_eq (eHomeo U)
  refine ⟨σ, ?_⟩
  change eHomeo U ∈ (TauCeti.finiteGrassmannian.permGraphChart σ).source
  rw [TauCeti.finiteGrassmannian.permGraphChart_source]
  exact ⟨A, hA⟩

private def indexEquiv {p r : ℕ} (hr : r ≤ p) (σ : Equiv.Perm (Fin (r + (p - r)))) :
    Fin (r + (p - r)) ≃ Fin p :=
  σ.trans (finCongr (Nat.add_sub_of_le hr))

private def stdGraphMatrix {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℝ) :
    Matrix (Fin r) (Fin (r + m)) ℝ :=
  Matrix.of fun i ↦ Fin.append (Pi.single i 1) (A i)

private def graphFrameMatrix {p r : ℕ} (hr : r ≤ p) (σ : Equiv.Perm (Fin (r + (p - r))))
    (A : ModelSpace p r) : Matrix (Fin r) (Fin p) ℝ :=
  (stdGraphMatrix A).submatrix id (indexEquiv hr σ).symm

private theorem contDiff_graphFrameMatrix {p r : ℕ} (hr : r ≤ p)
    (σ : Equiv.Perm (Fin (r + (p - r)))) {k : ℕ∞ω} :
    ContDiff ℝ k (graphFrameMatrix hr σ) := by
  let linPart : ModelSpace p r →ₗ[ℝ] Matrix (Fin r) (Fin p) ℝ :=
    { toFun A :=
        (Matrix.of fun i ↦ Fin.append (0 : Fin r → ℝ) (A i)).submatrix id (indexEquiv hr σ).symm
      map_add' A₁ A₂ := by
        ext i a
        simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, Matrix.add_apply]
        exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) ((indexEquiv hr σ).symm a)
      map_smul' c A := by
        ext i a
        simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, Matrix.smul_apply,
          RingHom.id_apply]
        exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) ((indexEquiv hr σ).symm a) }
  have heq : graphFrameMatrix hr σ = fun A ↦ graphFrameMatrix hr σ 0 + linPart A := by
    funext A; ext i a
    simp only [graphFrameMatrix, stdGraphMatrix, linPart, Matrix.add_apply,
      Matrix.submatrix_apply, Matrix.of_apply, id_eq, LinearMap.coe_mk, AddHom.coe_mk]
    exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) ((indexEquiv hr σ).symm a)
  rw [heq]
  exact contDiff_const.add (contDiff_linear linPart)

private theorem graphFrameMatrix_mul_transpose {p r : ℕ} (hr : r ≤ p)
    (σ : Equiv.Perm (Fin (r + (p - r)))) (A : ModelSpace p r) :
    graphFrameMatrix hr σ A * (graphFrameMatrix hr σ A)ᵀ = 1 + A * Aᵀ := by
  ext i j
  rw [Matrix.mul_apply, ← (indexEquiv hr σ).sum_comp]
  simp only [graphFrameMatrix, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq,
    Equiv.symm_apply_apply, stdGraphMatrix, Matrix.of_apply, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply]
  congr 1
  simp [Pi.single_apply, eq_comm]

private theorem isUnit_one_add_mul_transpose {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℝ) :
    IsUnit (1 + A * Aᵀ) := by
  have hker : LinearMap.ker (Matrix.toLinAlgEquiv' (1 + A * Aᵀ) :
      (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ)) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hmul : (1 + A * Aᵀ) *ᵥ x = 0 := LinearMap.mem_ker.1 hx
    have hdot : x ⬝ᵥ ((1 + A * Aᵀ) *ᵥ x) = 0 := by rw [hmul, dotProduct_zero]
    have hexpand : x ⬝ᵥ ((1 + A * Aᵀ) *ᵥ x) = (x ⬝ᵥ x) + (Aᵀ *ᵥ x) ⬝ᵥ (Aᵀ *ᵥ x) := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hx_nonneg : 0 ≤ ∑ i : Fin r, x i * x i :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
    have hAx_nonneg : 0 ≤ ∑ k : Fin m, (Aᵀ *ᵥ x) k * (Aᵀ *ᵥ x) k :=
      Finset.sum_nonneg fun k _ ↦ mul_self_nonneg ((Aᵀ *ᵥ x) k)
    dsimp only [dotProduct] at hdot hexpand
    have hx0 : ∑ i : Fin r, x i * x i = 0 :=
      le_antisymm (by linarith [hdot, hexpand, hAx_nonneg]) hx_nonneg
    ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (x j))).1 hx0 i
      (Finset.mem_univ i)
    exact mul_self_eq_zero.1 hi
  obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_ker_eq_bot _).2 hker
  refine ⟨Units.map (Matrix.toLinAlgEquiv' : Matrix (Fin r) (Fin r) ℝ ≃ₐ[ℝ] _).symm.toMonoidHom u,
    ?_⟩
  change (Matrix.toLinAlgEquiv' : Matrix (Fin r) (Fin r) ℝ ≃ₐ[ℝ] _).symm ↑u = 1 + A * Aᵀ
  rw [hu]
  exact (Matrix.toLinAlgEquiv' : Matrix (Fin r) (Fin r) ℝ ≃ₐ[ℝ] _).symm_apply_apply _

private theorem det_one_add_mul_transpose_ne_zero {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℝ) :
    (1 + A * Aᵀ).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_one_add_mul_transpose A)).ne_zero

private theorem submodule_coordGraphChart_symm {p r : ℕ} (hr : r ≤ p)
    (σ : Equiv.Perm (Fin (r + (p - r)))) (A : ModelSpace p r) :
    ((coordGraphChart hr σ).symm A).submodule =
      Submodule.span ℝ
        (Set.range fun i : Fin r ↦
          (WithLp.toLp 2 (graphFrameMatrix hr σ A i) : EuclideanSpace ℝ (Fin p))) := by
  let cle : (Fin (r + (p - r)) → ℝ) ≃L[ℝ] (Fin p → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ
      (finCongr (Nat.add_sub_of_le hr)).symm).toContinuousLinearEquiv
  have hsymm_eq : (coordGraphChart hr σ).symm A =
      (toFiniteGrassmannianHomeomorph p r).symm
        ((TauCeti.finiteGrassmannian.mapHomeomorph cle.symm).symm
          ((TauCeti.finiteGrassmannian.permGraphChart σ).symm A)) := rfl
  have hval : ((coordGraphChart hr σ).symm A).val =
      TauCeti.finiteGrassmannian.mapHomeomorph cle
        (TauCeti.finiteGrassmannian.permGraph σ A) := by
    rw [hsymm_eq, toFiniteGrassmannianHomeomorph_symm_apply,
      TauCeti.finiteGrassmannian.mapHomeomorph_symm,
      ContinuousLinearEquiv.symm_symm, TauCeti.finiteGrassmannian.permGraphChart_symm_apply]
  have hcoord : (((coordGraphChart hr σ).symm A).val).val =
      Submodule.span ℝ (Set.range fun i : Fin r ↦ graphFrameMatrix hr σ A i) := by
    rw [hval, TauCeti.finiteGrassmannian.coe_mapHomeomorph_apply,
      TauCeti.finiteGrassmannian.permGraph_def, TauCeti.finiteGrassmannian.coe_permEquiv_apply,
      ← TauCeti.finiteGrassmannian.frameSpan_graphFrame, TauCeti.finiteGrassmannian.coe_frameSpan,
      Submodule.map_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp]
    refine congrArg (Submodule.span ℝ) (congrArg Set.range (funext fun i ↦ funext fun a ↦ ?_))
    change cle (TauCeti.finiteGrassmannian.permLinearEquiv ℝ σ
      ((TauCeti.finiteGrassmannian.graphFrame A).val i)) a =
      graphFrameMatrix hr σ A i a
    have hcle : ∀ w : Fin (r + (p - r)) → ℝ,
        cle w a = w ((finCongr (Nat.add_sub_of_le hr)).symm a) := fun _ ↦ rfl
    rw [hcle, TauCeti.finiteGrassmannian.permLinearEquiv_apply]
    change (TauCeti.finiteGrassmannian.graphFrame A).val i ((indexEquiv hr σ).symm a) =
      stdGraphMatrix A i ((indexEquiv hr σ).symm a)
    exact Fin.addCases
      (fun j ↦ by simp [stdGraphMatrix])
      (fun k ↦ by simp [stdGraphMatrix])
      ((indexEquiv hr σ).symm a)
  ext x
  rw [submodule_def, TauCeti.finiteGrassmannian.mem_toEuclidean, hcoord,
    Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).injective ?_⟩
    simpa [WithLp.ofLp_sum, WithLp.ofLp_smul] using hc
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    simpa [WithLp.ofLp_sum, WithLp.ofLp_smul] using congrArg WithLp.ofLp hc

private theorem projectorMatrix_coordGraphChart_symm {p r : ℕ} (hr : r ≤ p)
    (σ : Equiv.Perm (Fin (r + (p - r)))) (A : ModelSpace p r) :
    ((coordGraphChart hr σ).symm A).projectorMatrix =
      (graphFrameMatrix hr σ A)ᵀ * (1 + A * Aᵀ)⁻¹ * graphFrameMatrix hr σ A := by
  set F := graphFrameMatrix hr σ A
  set G : Matrix (Fin r) (Fin r) ℝ := 1 + A * Aᵀ
  have hFG : F * Fᵀ = G := graphFrameMatrix_mul_transpose hr σ A
  have hGunit : IsUnit G := isUnit_one_add_mul_transpose A
  have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).1 hGunit
  have hGsymm : Gᵀ = G := by simp [G, Matrix.transpose_add]
  have hGinvsymm : (G⁻¹)ᵀ = G⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hGsymm]
  set P : Matrix (Fin p) (Fin p) ℝ := Fᵀ * G⁻¹ * F
  have hPsymm : Pᵀ = P := by
    simp [P, Matrix.mul_assoc, hGinvsymm]
  have hPidem : P * P = P := by
    calc
      P * P = Fᵀ * G⁻¹ * (F * Fᵀ) * G⁻¹ * F := by simp [P, Matrix.mul_assoc]
      _ = Fᵀ * (G⁻¹ * G) * G⁻¹ * F := by rw [hFG]; simp [Matrix.mul_assoc]
      _ = P := by rw [Matrix.nonsing_inv_mul G hGdet, Matrix.mul_one]
  set T : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) P
  have hTidem : IsIdempotentElem T := by
    change T * T = T
    rw [← map_mul, hPidem]
  have hTsa : IsSelfAdjoint T := by
    change star T = T
    rw [← map_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      hPsymm]
  have hrange : LinearMap.range T.toLinearMap = ((coordGraphChart hr σ).symm A).submodule := by
    rw [submodule_coordGraphChart_symm hr σ A]
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨(G⁻¹ * F) *ᵥ x.ofLp, ?_⟩
      ext a
      have ha : (T.toLinearMap x).ofLp a = (Fᵀ *ᵥ ((G⁻¹ * F) *ᵥ x.ofLp)) a := by
        change (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) P x).ofLp a = _
        rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
      rw [ha, WithLp.ofLp_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (((G⁻¹ * F) *ᵥ x.ofLp) i) * F i a = Fᵀ a i * (((G⁻¹ * F) *ᵥ x.ofLp) i)
      rw [Matrix.transpose_apply, mul_comm]
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨WithLp.toLp 2 (F i), ?_⟩
      ext a
      change (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) P (WithLp.toLp 2 (F i))).ofLp a = F i a
      have hFi : F i = Fᵀ *ᵥ Pi.single i 1 := by
        ext b
        simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply]
      have hPF : P * Fᵀ = Fᵀ := by
        calc
          Fᵀ * G⁻¹ * F * Fᵀ = Fᵀ * (G⁻¹ * (F * Fᵀ)) := by simp [Matrix.mul_assoc]
          _ = Fᵀ * (G⁻¹ * G) := by rw [hFG]
          _ = Fᵀ := by rw [Matrix.nonsing_inv_mul G hGdet, Matrix.mul_one]
      have hmul : P *ᵥ F i = F i := by
        rw [hFi, Matrix.mulVec_mulVec, hPF]
      rw [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_toLp, hmul]
  obtain ⟨_, hTproj⟩ := isStarProjection_iff_eq_starProjection_range.1 ⟨hTidem, hTsa⟩
  have hTeq : T = ((coordGraphChart hr σ).symm A).starProjection := by
    rw [hTproj, starProjection_def]
    congr 1
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ))
  rw [toEuclideanCLM_projectorMatrix, ← hTeq]

private theorem contDiff_projectorMatrix_comp_coordGraphChart_symm {p r : ℕ} (hr : r ≤ p)
    (σ : Equiv.Perm (Fin (r + (p - r)))) {k : ℕ∞ω} :
    ContDiff ℝ k (projectorMatrix ∘ (coordGraphChart hr σ).symm) := by
  have heq : (projectorMatrix ∘ (coordGraphChart hr σ).symm) =
      fun A : ModelSpace p r ↦
        (graphFrameMatrix hr σ A)ᵀ * (1 + A * Aᵀ)⁻¹ * graphFrameMatrix hr σ A :=
    funext (projectorMatrix_coordGraphChart_symm hr σ)
  rw [heq]
  have hF : ContDiff ℝ k (graphFrameMatrix hr σ) := contDiff_graphFrameMatrix hr σ
  let trMap : Matrix (Fin r) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin r) ℝ :=
    (Matrix.transposeLinearEquiv (Fin r) (Fin p) ℝ ℝ).toLinearMap
  let trModel : ModelSpace p r →ₗ[ℝ] Matrix (Fin (p - r)) (Fin r) ℝ :=
    (Matrix.transposeLinearEquiv (Fin r) (Fin (p - r)) ℝ ℝ).toLinearMap
  have hFt : ContDiff ℝ k (fun A : ModelSpace p r ↦ (graphFrameMatrix hr σ A)ᵀ) :=
    (contDiff_linear trMap).comp hF
  have hG : ContDiff ℝ k (fun A : ModelSpace p r ↦ (1 : Matrix (Fin r) (Fin r) ℝ) + A * Aᵀ) :=
    contDiff_const.add (contDiff_matrix_mul contDiff_id (contDiff_linear trModel))
  have hGinv : ContDiff ℝ k
      (fun A : ModelSpace p r ↦ ((1 : Matrix (Fin r) (Fin r) ℝ) + A * Aᵀ)⁻¹) :=
    contDiff_iff_contDiffAt.2 fun A ↦
      contDiffAt_matrix_inv hG.contDiffAt (det_one_add_mul_transpose_ne_zero A)
  exact contDiff_matrix_mul (contDiff_matrix_mul hFt hGinv) hF

private def block11 {p r : ℕ} (hr : r ≤ p) (τ : Equiv.Perm (Fin (r + (p - r))))
    (M : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  M.submatrix (indexEquiv hr τ ∘ Fin.castAdd (p - r)) (indexEquiv hr τ ∘ Fin.castAdd (p - r))

private def block12 {p r : ℕ} (hr : r ≤ p) (τ : Equiv.Perm (Fin (r + (p - r))))
    (M : Matrix (Fin p) (Fin p) ℝ) : ModelSpace p r :=
  M.submatrix (indexEquiv hr τ ∘ Fin.castAdd (p - r)) (indexEquiv hr τ ∘ Fin.natAdd r)

private def readChart {p r : ℕ} (hr : r ≤ p) (τ : Equiv.Perm (Fin (r + (p - r))))
    (M : Matrix (Fin p) (Fin p) ℝ) : ModelSpace p r :=
  (block11 hr τ M)⁻¹ * block12 hr τ M

private theorem contDiff_block11 {p r : ℕ} (hr : r ≤ p) (τ : Equiv.Perm (Fin (r + (p - r))))
    {k : ℕ∞ω} : ContDiff ℝ k (block11 hr τ) :=
  contDiff_linear
    { toFun := block11 hr τ
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

private theorem contDiff_block12 {p r : ℕ} (hr : r ≤ p) (τ : Equiv.Perm (Fin (r + (p - r))))
    {k : ℕ∞ω} : ContDiff ℝ k (block12 hr τ) :=
  contDiff_linear
    { toFun := block12 hr τ
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

private theorem contDiffAt_readChart {p r : ℕ} (hr : r ≤ p) (τ : Equiv.Perm (Fin (r + (p - r))))
    {M : Matrix (Fin p) (Fin p) ℝ} {k : ℕ∞ω} (hM : (block11 hr τ M).det ≠ 0) :
    ContDiffAt ℝ k (readChart hr τ) M :=
  contDiffAt_matrix_mul
    (contDiffAt_matrix_inv (contDiff_block11 hr τ).contDiffAt hM)
    (contDiff_block12 hr τ).contDiffAt

private theorem block11_projectorMatrix_coordGraphChart_symm {p r : ℕ} (hr : r ≤ p)
    (τ : Equiv.Perm (Fin (r + (p - r)))) (B : ModelSpace p r) :
    block11 hr τ (((coordGraphChart hr τ).symm B).projectorMatrix) = (1 + B * Bᵀ)⁻¹ := by
  rw [projectorMatrix_coordGraphChart_symm hr τ B]
  have hF1 : (graphFrameMatrix hr τ B).submatrix id (indexEquiv hr τ ∘ Fin.castAdd (p - r)) =
      (1 : Matrix (Fin r) (Fin r) ℝ) := by
    ext i j
    simp [graphFrameMatrix, stdGraphMatrix, Matrix.one_apply, Pi.single_apply, eq_comm]
  ext i j
  have hsub :
      (((graphFrameMatrix hr τ B)ᵀ * (1 + B * Bᵀ)⁻¹ * graphFrameMatrix hr τ B).submatrix
          (indexEquiv hr τ ∘ Fin.castAdd (p - r))
          (indexEquiv hr τ ∘ Fin.castAdd (p - r))) =
        ((graphFrameMatrix hr τ B).submatrix id (indexEquiv hr τ ∘ Fin.castAdd (p - r)))ᵀ *
          (1 + B * Bᵀ)⁻¹ *
          (graphFrameMatrix hr τ B).submatrix id (indexEquiv hr τ ∘ Fin.castAdd (p - r)) := by
    ext a b; simp [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  exact congrFun (congrFun (hsub.trans (by rw [hF1]; simp)) i) j

private theorem block12_projectorMatrix_coordGraphChart_symm {p r : ℕ} (hr : r ≤ p)
    (τ : Equiv.Perm (Fin (r + (p - r)))) (B : ModelSpace p r) :
    block12 hr τ (((coordGraphChart hr τ).symm B).projectorMatrix) = (1 + B * Bᵀ)⁻¹ * B := by
  rw [projectorMatrix_coordGraphChart_symm hr τ B]
  have hF1 : (graphFrameMatrix hr τ B).submatrix id (indexEquiv hr τ ∘ Fin.castAdd (p - r)) =
      (1 : Matrix (Fin r) (Fin r) ℝ) := by
    ext i j
    simp [graphFrameMatrix, stdGraphMatrix, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hF2 : (graphFrameMatrix hr τ B).submatrix id (indexEquiv hr τ ∘ Fin.natAdd r) = B := by
    ext i k
    simp [graphFrameMatrix, stdGraphMatrix]
  ext i k
  have hsub :
      (((graphFrameMatrix hr τ B)ᵀ * (1 + B * Bᵀ)⁻¹ * graphFrameMatrix hr τ B).submatrix
          (indexEquiv hr τ ∘ Fin.castAdd (p - r))
          (indexEquiv hr τ ∘ Fin.natAdd r)) =
        ((graphFrameMatrix hr τ B).submatrix id (indexEquiv hr τ ∘ Fin.castAdd (p - r)))ᵀ *
          (1 + B * Bᵀ)⁻¹ *
          (graphFrameMatrix hr τ B).submatrix id (indexEquiv hr τ ∘ Fin.natAdd r) := by
    ext a b; simp [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  exact congrFun (congrFun (hsub.trans (by rw [hF1, hF2]; simp)) i) k

private theorem det_block11_projectorMatrix_ne_zero {p r : ℕ} (hr : r ≤ p)
    {τ : Equiv.Perm (Fin (r + (p - r)))} {U : RealGrassmannian p r}
    (hU : U ∈ (coordGraphChart hr τ).source) :
    (block11 hr τ U.projectorMatrix).det ≠ 0 := by
  have hsymm : (coordGraphChart hr τ).symm (coordGraphChart hr τ U) = U :=
    (coordGraphChart hr τ).left_inv hU
  rw [← hsymm, block11_projectorMatrix_coordGraphChart_symm]
  have hunit : IsUnit ((1 + coordGraphChart hr τ U * (coordGraphChart hr τ U)ᵀ)⁻¹) :=
    (Matrix.isUnit_nonsing_inv_iff).2 (isUnit_one_add_mul_transpose _)
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero

private theorem readChart_projectorMatrix_eq_coordGraphChart {p r : ℕ} (hr : r ≤ p)
    {τ : Equiv.Perm (Fin (r + (p - r)))} {U : RealGrassmannian p r}
    (hU : U ∈ (coordGraphChart hr τ).source) :
    readChart hr τ U.projectorMatrix = coordGraphChart hr τ U := by
  set B := coordGraphChart hr τ U
  have hsymm : (coordGraphChart hr τ).symm B = U := (coordGraphChart hr τ).left_inv hU
  rw [← hsymm, readChart, block11_projectorMatrix_coordGraphChart_symm,
    block12_projectorMatrix_coordGraphChart_symm]
  have hGunit : IsUnit (1 + B * Bᵀ) := isUnit_one_add_mul_transpose B
  have hinv_inv : ((1 + B * Bᵀ)⁻¹)⁻¹ * (1 + B * Bᵀ)⁻¹ = 1 := by
    have hinv_det : IsUnit ((1 + B * Bᵀ)⁻¹).det :=
      (Matrix.isUnit_iff_isUnit_det _).1 ((Matrix.isUnit_nonsing_inv_iff).2 hGunit)
    exact Matrix.nonsing_inv_mul _ hinv_det
  rw [← Matrix.mul_assoc, hinv_inv, Matrix.one_mul]

/-- Coordinate-graph `ChartedSpace` structure on `RealGrassmannian p r` modelled on
`ModelSpace p r = Matrix (Fin r) (Fin (p - r)) ℝ`. -/
instance instChartedSpace (p r : ℕ) :
    ChartedSpace (ModelSpace p r) (RealGrassmannian p r) where
  atlas :=
    if hr : r ≤ p then
      Set.range (coordGraphChart hr)
    else
      ∅
  chartAt U :=
    if hr : r ≤ p then
      coordGraphChart hr (exists_mem_coordGraphChart_source hr U).choose
    else
      False.elim ((isEmpty_of_lt (lt_of_not_ge hr)).false U)
  mem_chart_source U := by
    split_ifs with hr
    · exact (exists_mem_coordGraphChart_source hr U).choose_spec
    · exact False.elim ((isEmpty_of_lt (lt_of_not_ge hr)).false U)
  chart_mem_atlas U := by
    split_ifs with hr
    · exact ⟨(exists_mem_coordGraphChart_source hr U).choose, rfl⟩
    · exact False.elim ((isEmpty_of_lt (lt_of_not_ge hr)).false U)

private theorem chartAt_eq_coordGraphChart {p r : ℕ} (hr : r ≤ p) (U : RealGrassmannian p r) :
    chartAt (ModelSpace p r) U =
      coordGraphChart hr (exists_mem_coordGraphChart_source hr U).choose := by
  change (if hr' : r ≤ p then
      coordGraphChart hr' (exists_mem_coordGraphChart_source hr' U).choose
    else
      False.elim ((isEmpty_of_lt (lt_of_not_ge hr')).false U)) = _
  split_ifs
  rfl

private theorem instIsManifold_analytic (p r : ℕ) :
    IsManifold (model p r) ω (RealGrassmannian p r) := by
  apply isManifold_of_contDiffOn (model p r) ω (RealGrassmannian p r)
  intro e e' he he'
  change e ∈ (if hr : r ≤ p then Set.range (coordGraphChart hr) else ∅) at he
  change e' ∈ (if hr : r ≤ p then Set.range (coordGraphChart hr) else ∅) at he'
  split_ifs at he he' with hr
  · rcases he with ⟨σ, rfl⟩
    rcases he' with ⟨τ, rfl⟩
    intro A hA
    have hU : (coordGraphChart hr σ).symm A ∈ (coordGraphChart hr τ).source := hA.1.2
    have hopen : IsOpen ((coordGraphChart hr σ).symm ⁻¹' (coordGraphChart hr τ).source) := by
      have hcont : Continuous (coordGraphChart hr σ).symm := by
        rw [← continuousOn_univ, ← coordGraphChart_target hr σ]
        exact (coordGraphChart hr σ).continuousOn_symm
      exact (coordGraphChart hr τ).open_source.preimage hcont
    have hdet : (block11 hr τ (((coordGraphChart hr σ).symm A).projectorMatrix)).det ≠ 0 :=
      det_block11_projectorMatrix_ne_zero hr hU
    have hcomp : ContDiffAt ℝ ω
        (readChart hr τ ∘ projectorMatrix ∘ (coordGraphChart hr σ).symm) A :=
      (contDiffAt_readChart hr τ hdet).comp A
        (contDiff_projectorMatrix_comp_coordGraphChart_symm hr σ).contDiffAt
    have hev : (readChart hr τ ∘ projectorMatrix ∘ (coordGraphChart hr σ).symm) =ᶠ[𝓝 A]
        (model p r ∘ coordGraphChart hr τ ∘ (coordGraphChart hr σ).symm ∘ (model p r).symm) := by
      filter_upwards [hopen.mem_nhds hU] with B hB
      exact readChart_projectorMatrix_eq_coordGraphChart hr hB
    exact (hcomp.congr_of_eventuallyEq hev.symm).contDiffWithinAt
  · exact False.elim he

/-- `RealGrassmannian p r` is a smooth (and real-analytic) boundaryless manifold of any regularity
order `k : ℕ∞ω`. -/
instance instIsManifold (p r : ℕ) (k : ℕ∞ω) :
    IsManifold (model p r) k (RealGrassmannian p r) :=
  have _ : IsManifold (model p r) ω (RealGrassmannian p r) := instIsManifold_analytic p r
  IsManifold.of_le (I := model p r) (M := RealGrassmannian p r) (le_top : k ≤ ω)

/-- The orthogonal projector matrix map `projectorMatrix` is smooth (`ContMDiff` for all
`k : ℕ∞ω`). -/
theorem contMDiff_projectorMatrix {p r : ℕ} {k : ℕ∞ω} :
    ContMDiff (model p r) 𝓘(ℝ, Matrix (Fin p) (Fin p) ℝ) k
      (projectorMatrix (p := p) (r := r)) := by
  intro U
  have hr : r ≤ p := nonempty_iff.1 ⟨U⟩
  set τ := (exists_mem_coordGraphChart_source hr U).choose
  rw [contMDiffAt_iff]
  refine ⟨continuous_projectorMatrix.continuousAt, ?_⟩
  have hext :
      (extChartAt 𝓘(ℝ, Matrix (Fin p) (Fin p) ℝ) U.projectorMatrix ∘ projectorMatrix ∘
          (extChartAt (model p r) U).symm) =
        projectorMatrix ∘ (coordGraphChart hr τ).symm := by
    funext A
    simp [chartAt_eq_coordGraphChart hr U, τ]
  rw [hext]
  exact (contDiff_projectorMatrix_comp_coordGraphChart_symm hr τ).contDiffAt
    |>.contDiffWithinAt

/-- Universal smoothness characterization of `RealGrassmannian p r`: a map `f : N →
RealGrassmannian p r` from any charted space `(N, J)` is `ContMDiff` of order `k` if and only if
its composition `projectorMatrix ∘ f` with `projectorMatrix` is `ContMDiff` of order `k`. -/
theorem contMDiff_iff_projectorMatrix {p r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {k : ℕ∞ω}
    {f : N → RealGrassmannian p r} :
    ContMDiff J (model p r) k f ↔
      ContMDiff J 𝓘(ℝ, Matrix (Fin p) (Fin p) ℝ) k (projectorMatrix ∘ f) := by
  refine ⟨fun hf ↦ contMDiff_projectorMatrix.comp hf, fun hf x ↦ ?_⟩
  have hr : r ≤ p := nonempty_iff.1 ⟨f x⟩
  have hcont : Continuous f :=
    isClosedEmbedding_projectorMatrix.isInducing.continuous_iff.2 hf.continuous
  set τ := (exists_mem_coordGraphChart_source hr (f x)).choose
  have hfx : f x ∈ (coordGraphChart hr τ).source :=
    (exists_mem_coordGraphChart_source hr (f x)).choose_spec
  have hopen : IsOpen (f ⁻¹' (coordGraphChart hr τ).source) :=
    (coordGraphChart hr τ).open_source.preimage hcont
  have hsymm_smooth :
      ContMDiff 𝓘(ℝ, ModelSpace p r) (model p r) k (coordGraphChart hr τ).symm := by
    have hchart : coordGraphChart hr τ = chartAt (ModelSpace p r) (f x) :=
      (chartAt_eq_coordGraphChart hr (f x)).symm
    rw [← contMDiffOn_univ, ← coordGraphChart_target hr τ, hchart]
    exact contMDiffOn_chart_symm (I := model p r) (x := f x)
  have hread_smooth :
      ContMDiffAt J 𝓘(ℝ, ModelSpace p r) k (fun y ↦ readChart hr τ ((projectorMatrix ∘ f) y)) x :=
    (contDiffAt_readChart hr τ (det_block11_projectorMatrix_ne_zero hr hfx)).contMDiffAt.comp x
      (hf x)
  have hcomp_smooth :
      ContMDiffAt J (model p r) k
        (fun y ↦ (coordGraphChart hr τ).symm (readChart hr τ ((projectorMatrix ∘ f) y))) x :=
    (hsymm_smooth.contMDiffAt).comp x hread_smooth
  have hev :
      f =ᶠ[𝓝 x]
        fun y ↦ (coordGraphChart hr τ).symm (readChart hr τ ((projectorMatrix ∘ f) y)) := by
    filter_upwards [hopen.mem_nhds hfx] with y hy
    dsimp only [Function.comp_apply]
    rw [readChart_projectorMatrix_eq_coordGraphChart hr hy]
    exact ((coordGraphChart hr τ).left_inv hy).symm
  exact hcomp_smooth.congr_of_eventuallyEq hev

end SmoothAtlas

/-! ### 4. Canonical `O(p)`-Invariant Riemannian Metric -/

section RiemannianMetric

private def scaledLpCLM (p : ℕ) :
    Matrix (Fin p) (Fin p) ℝ →L[ℝ] EuclideanSpace ℝ (Fin p × Fin p) :=
  LinearMap.toContinuousLinearMap
    { toFun M := (1 / Real.sqrt 2) • WithLp.toLp 2 (Function.uncurry M)
      map_add' M₁ M₂ := by
        ext ⟨i, j⟩
        change (1 / Real.sqrt 2) * (M₁ i j + M₂ i j) =
          (1 / Real.sqrt 2) * M₁ i j + (1 / Real.sqrt 2) * M₂ i j
        ring
      map_smul' c M := by
        ext ⟨i, j⟩
        change (1 / Real.sqrt 2) * (c * M i j) = c * ((1 / Real.sqrt 2) * M i j)
        ring }

private def unscaleMatrixCLM (p : ℕ) :
    EuclideanSpace ℝ (Fin p × Fin p) →L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun X := Real.sqrt 2 • Matrix.of (Function.curry X.ofLp)
      map_add' X₁ X₂ := by ext i j; simp [mul_add]
      map_smul' c X := by ext i j; simp [mul_left_comm] }

private theorem unscaleMatrixCLM_scaledLpCLM {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) :
    unscaleMatrixCLM p (scaledLpCLM p M) = M := by
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.2 (by positivity)
  ext i j
  change Real.sqrt 2 * ((1 / Real.sqrt 2) * M i j) = M i j
  field_simp [hsqrt]

variable {p r : ℕ}

/-- Scaled orthogonal-projector immersion
`ι(U) = (1 / √2) • Π_U : RealGrassmannian p r → EuclideanSpace ℝ (Fin p × Fin p)` inducing the
canonical `O(p)`-invariant Riemannian metric of Edelman, Arias, and Smith (1998, Section 2.5). -/
def projectorImmersion (U : RealGrassmannian p r) : EuclideanSpace ℝ (Fin p × Fin p) :=
  (1 / Real.sqrt 2) • WithLp.toLp 2 (Function.uncurry U.projectorMatrix)

/-- Definitional formula for `projectorImmersion`. -/
theorem projectorImmersion_def (U : RealGrassmannian p r) :
    projectorImmersion U =
      (1 / Real.sqrt 2) • WithLp.toLp 2 (Function.uncurry U.projectorMatrix) := by rfl

/-- Entrywise evaluation of `projectorImmersion`. -/
@[simp, grind =]
theorem projectorImmersion_apply (U : RealGrassmannian p r) (ij : Fin p × Fin p) :
    (projectorImmersion U).ofLp ij = (1 / Real.sqrt 2) * U.projectorMatrix ij.1 ij.2 := by rfl

/-- `projectorImmersion` is smooth (`ContMDiff` for every order `k : ℕ∞ω`). -/
theorem contMDiff_projectorImmersion {k : ℕ∞ω} :
    ContMDiff (model p r) 𝓘(ℝ, EuclideanSpace ℝ (Fin p × Fin p)) k
      (projectorImmersion (p := p) (r := r)) := by
  have heq : projectorImmersion (p := p) (r := r) = scaledLpCLM p ∘ projectorMatrix := by rfl
  rw [heq]
  exact (scaledLpCLM p).contDiff.contMDiff.comp contMDiff_projectorMatrix

/-- At every point `U : RealGrassmannian p r`, the differential
`mvfderiv (model p r) projectorImmersion U` is injective. -/
theorem injective_mvfderiv_projectorImmersion (U : RealGrassmannian p r) :
    Function.Injective (mvfderiv (model p r) projectorImmersion U) := by
  have hr : r ≤ p := nonempty_iff.1 ⟨U⟩
  set τ := (exists_mem_coordGraphChart_source hr U).choose
  set e := coordGraphChart hr τ
  have hU : U ∈ e.source := (exists_mem_coordGraphChart_source hr U).choose_spec
  let g : EuclideanSpace ℝ (Fin p × Fin p) → ModelSpace p r :=
    fun X ↦ readChart hr τ (unscaleMatrixCLM p X)
  have hid : g ∘ (projectorImmersion ∘ e.symm) = id := by
    funext A
    have hAtgt : A ∈ e.target := by rw [coordGraphChart_target hr τ]; exact Set.mem_univ A
    have hA : e.symm A ∈ e.source := e.map_target hAtgt
    change readChart hr τ (unscaleMatrixCLM p (scaledLpCLM p ((e.symm A).projectorMatrix))) = A
    rw [unscaleMatrixCLM_scaledLpCLM, readChart_projectorMatrix_eq_coordGraphChart hr hA]
    exact e.right_inv hAtgt
  have hg_at : DifferentiableAt ℝ g ((projectorImmersion ∘ e.symm) (e U)) := by
    have heU : (projectorImmersion ∘ e.symm) (e U) = projectorImmersion U :=
      congrArg projectorImmersion (e.left_inv hU)
    rw [heU]
    have hunscale : unscaleMatrixCLM p (projectorImmersion U) = U.projectorMatrix :=
      unscaleMatrixCLM_scaledLpCLM U.projectorMatrix
    have hdet : (block11 hr τ (unscaleMatrixCLM p (projectorImmersion U))).det ≠ 0 := by
      rw [hunscale]; exact det_block11_projectorMatrix_ne_zero hr hU
    exact ((contDiffAt_readChart hr τ hdet (k := 1)).comp (projectorImmersion U)
      (unscaleMatrixCLM p).contDiff.contDiffAt).differentiableAt one_ne_zero
  have hchart_diff : DifferentiableAt ℝ (projectorImmersion ∘ e.symm) (e U) := by
    have heq_imm : projectorImmersion ∘ e.symm = scaledLpCLM p ∘ projectorMatrix ∘ e.symm := by
      rfl
    rw [heq_imm]
    exact ((scaledLpCLM p).contDiff.comp
      (contDiff_projectorMatrix_comp_coordGraphChart_symm hr τ (k := 1))).differentiable
      one_ne_zero (e U)
  have hchain :
      (fderiv ℝ g ((projectorImmersion ∘ e.symm) (e U))).comp
          (fderiv ℝ (projectorImmersion ∘ e.symm) (e U)) =
        ContinuousLinearMap.id ℝ (ModelSpace p r) :=
    (fderiv_comp (e U) hg_at hchart_diff).symm.trans (by rw [hid]; exact fderiv_id)
  have hmvf :
      mvfderiv (model p r) projectorImmersion U =
        fderiv ℝ (projectorImmersion ∘ e.symm) (e U) := by
    rw [((contMDiff_projectorImmersion (k := 1)).mdifferentiable one_ne_zero U).mvfderiv]
    simp [writtenInExtChartAt, chartAt_eq_coordGraphChart hr U, e, τ]
    rfl
  rw [hmvf]
  exact Function.LeftInverse.injective fun v ↦
    congrArg (fun L : ModelSpace p r →L[ℝ] ModelSpace p r ↦ L v) hchain

/-- Canonical real-analytic `O(p)`-invariant Riemannian metric on `RealGrassmannian p r` pulled
back along `projectorImmersion`. -/
def riemannianMetric (p r : ℕ) :
    Bundle.ContMDiffRiemannianMetric (model p r) ω (ModelSpace p r)
      (fun U : RealGrassmannian p r ↦ TangentSpace (model p r) U) :=
  TauCeti.inducedRiemannianMetric projectorImmersion contMDiff_projectorImmersion
    injective_mvfderiv_projectorImmersion

/-- Definitional formula for `riemannianMetric`. -/
theorem riemannianMetric_def (p r : ℕ) :
    riemannianMetric p r =
      TauCeti.inducedRiemannianMetric projectorImmersion contMDiff_projectorImmersion
        injective_mvfderiv_projectorImmersion := by rfl

instance instRiemannianBundle :
    Bundle.RiemannianBundle (fun U : RealGrassmannian p r ↦ TangentSpace (model p r) U) :=
  ⟨(riemannianMetric p r).toRiemannianMetric⟩

instance instIsContMDiffRiemannianBundle (k : ℕ∞ω) :
    IsContMDiffRiemannianBundle (model p r) k (ModelSpace p r)
      (fun U : RealGrassmannian p r ↦ TangentSpace (model p r) U) :=
  (Bundle.instIsContMDiffRiemannianBundle (riemannianMetric p r)).of_le le_top

instance instIsContinuousRiemannianBundle :
    IsContinuousRiemannianBundle (ModelSpace p r)
      (fun U : RealGrassmannian p r ↦ TangentSpace (model p r) U) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := model p r) (n := ω)

/-- Pointwise inner product of tangent vectors on `RealGrassmannian p r` via `projectorImmersion`.
-/
@[simp]
theorem inner_tangentSpace (U : RealGrassmannian p r)
    (v w : TangentSpace (model p r) U) :
    ⟪v, w⟫_ℝ =
      ⟪mvfderiv (model p r) projectorImmersion U v,
        mvfderiv (model p r) projectorImmersion U w⟫_ℝ :=
  TauCeti.inducedRiemannianMetric_inner _ _ _ U v w

/-- Ambient Euclidean distance between `projectorImmersion U` and `projectorImmersion W` recovers
the Grassmannian chordal metric `TauCeti.finiteGrassmannian.chordalDist U.val W.val`. -/
theorem dist_projectorImmersion_eq_chordalDist (U W : RealGrassmannian p r) :
    dist (projectorImmersion U) (projectorImmersion W) =
      TauCeti.finiteGrassmannian.chordalDist U.val W.val := by
  have h1 : 0 ≤ dist (projectorImmersion U) (projectorImmersion W) := dist_nonneg
  have h2 : 0 ≤ TauCeti.finiteGrassmannian.chordalDist U.val W.val :=
    TauCeti.finiteGrassmannian.chordalDist_nonneg U.val W.val
  refine (sq_eq_sq₀ h1 h2).1 ?_
  obtain ⟨fU, hfU⟩ := TauCeti.finiteGrassmannian.frameSpan_toFullRankFrame_surjective U.val
  obtain ⟨fW, hfW⟩ := TauCeti.finiteGrassmannian.frameSpan_toFullRankFrame_surjective W.val
  let MU : Matrix (Fin p) (Fin r) ℝ := Matrix.of fun i j ↦ fU.val j i
  let MW : Matrix (Fin p) (Fin r) ℝ := Matrix.of fun i j ↦ fW.val j i
  have hMU : MUᵀ * MU = 1 := by
    ext i j
    have hij := orthonormal_iff_ite.1 fU.property i j
    rw [PiLp.inner_apply] at hij
    simpa [MU, Matrix.mul_apply, Matrix.one_apply, mul_comm] using hij
  have hMW : MWᵀ * MW = 1 := by
    ext i j
    have hij := orthonormal_iff_ite.1 fW.property i j
    rw [PiLp.inner_apply] at hij
    simpa [MW, Matrix.mul_apply, Matrix.one_apply, mul_comm] using hij
  have hU_span :
      Submodule.span ℝ (Set.range fun j : Fin r ↦
          (WithLp.toLp 2 (fun i ↦ MU i j) : EuclideanSpace ℝ (Fin p))) = U.submodule := by
    rw [submodule_def, ← hfU, TauCeti.finiteGrassmannian.toEuclidean_frameSpan,
      TauCeti.finiteOrthonormalFrame.coe_toFullRankFrame]
    rfl
  have hW_span :
      Submodule.span ℝ (Set.range fun j : Fin r ↦
          (WithLp.toLp 2 (fun i ↦ MW i j) : EuclideanSpace ℝ (Fin p))) = W.submodule := by
    rw [submodule_def, ← hfW, TauCeti.finiteGrassmannian.toEuclidean_frameSpan,
      TauCeti.finiteOrthonormalFrame.coe_toFullRankFrame]
    rfl
  have hU_of : U.val = TauCeti.finiteGrassmannian.ofOrthonormalCols MU (by simpa using hMU) := by
    apply TauCeti.finiteGrassmannian.toEuclidean_injective
    rw [TauCeti.finiteGrassmannian.toEuclidean_ofOrthonormalCols, ← submodule_def]
    exact hU_span.symm
  have hW_of : W.val = TauCeti.finiteGrassmannian.ofOrthonormalCols MW (by simpa using hMW) := by
    apply TauCeti.finiteGrassmannian.toEuclidean_injective
    rw [TauCeti.finiteGrassmannian.toEuclidean_ofOrthonormalCols, ← submodule_def]
    exact hW_span.symm
  rw [dist_eq_norm, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    hU_of, hW_of,
    TauCeti.finiteGrassmannian.sq_chordalDist_ofOrthonormalCols_eq_half_sum_proj_sub]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hval :
      (projectorImmersion U - projectorImmersion W).ofLp (i, j) =
        (1 / Real.sqrt 2) * ((MU * MUᵀ - MW * MWᵀ) i j) := by
    rw [WithLp.ofLp_sub, Pi.sub_apply, projectorImmersion_apply, projectorImmersion_apply,
      projectorMatrix_eq_mul_transpose_of_orthonormal hMU hU_span,
      projectorMatrix_eq_mul_transpose_of_orthonormal hMW hW_span,
      Matrix.sub_apply, mul_sub]
  change ‖(projectorImmersion U - projectorImmersion W).ofLp (i, j)‖ ^ 2 = _
  rw [hval, Real.norm_eq_abs, sq_abs, mul_pow, div_pow, one_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.norm_eq_abs, sq_abs]

end RiemannianMetric

end

end RealGrassmannian

end Manifold
