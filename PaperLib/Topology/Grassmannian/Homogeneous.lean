module

public import TauCeti.Topology.Grassmannian.FrameQuotient
public import TauCeti.Topology.Grassmannian.Graph
public import TauCeti.Topology.Grassmannian.Map
public import TauCeti.Topology.Grassmannian.Plucker

import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Topology.Algebra.GroupAction.Transitive

/-!
# Functoriality, Coordinate Graph Atlas, and Homogeneous Models of Finite Grassmannians

Functorial homeomorphisms and coordinate-permutation actions on finite Grassmannians, closed
embeddings along injective linear maps and Plücker coordinates, second-countability, metrizability,
and sharp cardinality dichotomies (`0 < r < N`), the open permuted coordinate graph atlas covering
`TauCeti.finiteGrassmannian 𝕜 r (r + q)`, and transitive homogeneous quotient descriptions under
`GL (Fin N) 𝕜`, `Matrix.unitaryGroup (Fin N) 𝕜`, and
`Matrix.specialUnitaryGroup (Fin N) 𝕜`, culminating in `U(r) × U(m) ≃ₜ H_{r, r+m}`.

## Main declarations

- `TauCeti.finiteGrassmannian.mapEquiv`, `TauCeti.finiteGrassmannian.mapHomeomorph`,
  `TauCeti.finiteGrassmannian.permLinearEquiv`, `TauCeti.finiteGrassmannian.permEquiv`,
  `TauCeti.finiteGrassmannian.permHomeomorph`: functorial and coordinate-permutation maps.
- `TauCeti.finiteGrassmannian.isClosedEmbedding_map`,
  `TauCeti.finiteGrassmannian.isClosedEmbedding_pluckerMap`,
  `TauCeti.finiteGrassmannian.instSecondCountableTopology`,
  `TauCeti.finiteGrassmannian.instMetrizableSpace`, `TauCeti.finiteGrassmannian.subsingleton_iff`,
  `TauCeti.finiteGrassmannian.nontrivial_iff`: closed embeddings, metrizability, and dichotomies.
- `TauCeti.finiteGrassmannian.permGraph`, `TauCeti.finiteGrassmannian.frameSpan_eq_permGraph_iff`,
  `TauCeti.finiteGrassmannian.exists_permGraph_eq`, `TauCeti.finiteGrassmannian.permGraphChart`,
  `TauCeti.finiteGrassmannian.iUnion_permGraphChart_source`: permuted coordinate graph atlas.
- `TauCeti.finiteFullRankFrame.glMap`, `TauCeti.finiteGrassmannian.basePlane`,
  `TauCeti.finiteGrassmannian.isOpenQuotientMap_frameSpan_toFullRankFrame`,
  `TauCeti.finiteGrassmannian.isClosedMap_frameSpan_toFullRankFrame`,
  `TauCeti.finiteGrassmannian.unitaryPlaneStabilizer`,
  `TauCeti.finiteGrassmannian.specialUnitaryPlaneStabilizer`,
  `TauCeti.finiteGrassmannian.unitaryPlaneQuotientHomeomorph`,
  `TauCeti.finiteGrassmannian.specialUnitaryPlaneQuotientHomeomorph`,
  `Matrix.UnitaryGroup.blockSumFin`, `Matrix.UnitaryGroup.isClosedEmbedding_blockSumFin`,
  `TauCeti.finiteGrassmannian.range_blockSumFin_eq_unitaryPlaneStabilizer`,
  `TauCeti.finiteGrassmannian.unitaryPlaneStabilizerMulEquiv`,
  `TauCeti.finiteGrassmannian.unitaryPlaneStabilizerHomeomorph`: ambient group actions, open/closed
  Stiefel quotient, equivariant homogeneous coset homeomorphisms, and block-diagonal stabilizer.

## References

* Shingyu Leung, *Geodesic Interpolation on the Grassmann Manifold: GLERP and Recursive GIDER
  Interpolants*, arXiv:2606.16463 (2026) (source licensed under CC BY 4.0).
-/

public section

open Set Matrix Topology TopologicalSpace

/-! ### 1. Block-diagonal sum of finite unitary groups -/

namespace Matrix.UnitaryGroup
section CommRing
variable (𝕜 : Type*) [CommRing 𝕜] [StarRing 𝕜] (r m : ℕ)
/-- Block-diagonal group homomorphism $\Delta_{r, m} : U(r) \times U(m) \to U(r + m)$ sending a
pair $(B, C)$ of unitary matrices to $\mathrm{diag}(B, C)$, obtained by reindexing
`Matrix.UnitaryGroup.sum` along `finSumFinEquiv`. -/
def blockSumFin :
    Matrix.unitaryGroup (Fin r) 𝕜 × Matrix.unitaryGroup (Fin m) 𝕜 →*
      Matrix.unitaryGroup (Fin (r + m)) 𝕜 where
  toFun p := ⟨reindex finSumFinEquiv finSumFinEquiv (Matrix.UnitaryGroup.sum p : Matrix _ _ 𝕜),
    submatrix_equiv_mem_unitary.2 (Matrix.UnitaryGroup.sum p).property⟩
  map_one' := Subtype.ext <| by simp
  map_mul' p q := Subtype.ext <| by
    simp only [reindex_apply, Submonoid.coe_mul, submatrix_mul_equiv, Matrix.UnitaryGroup.coe_sum,
      fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Prod.fst_mul,
      Prod.snd_mul]
section Apply
variable {𝕜 r m}
/-- Underlying block matrix of `Matrix.UnitaryGroup.blockSumFin 𝕜 r m p`. -/
theorem coe_blockSumFin (p : Matrix.unitaryGroup (Fin r) 𝕜 × Matrix.unitaryGroup (Fin m) 𝕜) :
    (blockSumFin 𝕜 r m p : Matrix (Fin (r + m)) (Fin (r + m)) 𝕜) = reindex finSumFinEquiv
      finSumFinEquiv (fromBlocks (p.1 : Matrix _ _ 𝕜) 0 0 (p.2 : Matrix _ _ 𝕜)) :=
  congrArg (reindex finSumFinEquiv finSumFinEquiv) (Matrix.UnitaryGroup.coe_sum p)

/-- Upper-left block entry formula for `Matrix.UnitaryGroup.blockSumFin`. -/
@[simp, grind =] theorem blockSumFin_apply_castAdd_castAdd
    (p : Matrix.unitaryGroup (Fin r) 𝕜 × Matrix.unitaryGroup (Fin m) 𝕜) (i j : Fin r) :
    (blockSumFin 𝕜 r m p : Matrix (Fin (r + m)) (Fin (r + m)) 𝕜)
        (Fin.castAdd m i) (Fin.castAdd m j) = (p.1 : Matrix (Fin r) (Fin r) 𝕜) i j := by
  simp [coe_blockSumFin]

/-- Upper-right block entry formula for `Matrix.UnitaryGroup.blockSumFin`. -/
@[simp, grind =] theorem blockSumFin_apply_castAdd_natAdd
    (p : Matrix.unitaryGroup (Fin r) 𝕜 × Matrix.unitaryGroup (Fin m) 𝕜)
    (i : Fin r) (k : Fin m) :
    (blockSumFin 𝕜 r m p : Matrix (Fin (r + m)) (Fin (r + m)) 𝕜)
        (Fin.castAdd m i) (Fin.natAdd r k) = 0 := by simp [coe_blockSumFin]

/-- Lower-left block entry formula for `Matrix.UnitaryGroup.blockSumFin`. -/
@[simp, grind =] theorem blockSumFin_apply_natAdd_castAdd
    (p : Matrix.unitaryGroup (Fin r) 𝕜 × Matrix.unitaryGroup (Fin m) 𝕜)
    (k : Fin m) (i : Fin r) :
    (blockSumFin 𝕜 r m p : Matrix (Fin (r + m)) (Fin (r + m)) 𝕜)
        (Fin.natAdd r k) (Fin.castAdd m i) = 0 := by simp [coe_blockSumFin]

/-- Lower-right block entry formula for `Matrix.UnitaryGroup.blockSumFin`. -/
@[simp, grind =] theorem blockSumFin_apply_natAdd_natAdd
    (p : Matrix.unitaryGroup (Fin r) 𝕜 × Matrix.unitaryGroup (Fin m) 𝕜) (k l : Fin m) :
    (blockSumFin 𝕜 r m p : Matrix (Fin (r + m)) (Fin (r + m)) 𝕜)
        (Fin.natAdd r k) (Fin.natAdd r l) = (p.2 : Matrix (Fin m) (Fin m) 𝕜) k l := by
  simp [coe_blockSumFin]

/-- The block-diagonal homomorphism `Matrix.UnitaryGroup.blockSumFin` is injective. -/
theorem blockSumFin_injective : Function.Injective (blockSumFin 𝕜 r m) := fun _ _ h ↦
  Matrix.UnitaryGroup.sum_injective <| Subtype.ext <|
    (reindex finSumFinEquiv finSumFinEquiv).injective (congrArg Subtype.val h)

/-- Continuity of `Matrix.UnitaryGroup.blockSumFin` over any topological star ring. -/
@[fun_prop] theorem continuous_blockSumFin [TopologicalSpace 𝕜] :
    Continuous (blockSumFin 𝕜 r m) := by
  refine continuous_induced_rng.2 ?_; simp only [Function.comp_def, coe_blockSumFin]
  exact ((continuous_subtypeVal.comp continuous_fst).matrix_fromBlocks continuous_const
    continuous_const (continuous_subtypeVal.comp continuous_snd)).matrix_reindex _ _

end Apply
end CommRing
/-- Over `ℝ` or `ℂ`, `Matrix.UnitaryGroup.blockSumFin` is a closed topological embedding. -/
theorem isClosedEmbedding_blockSumFin {𝕜 : Type*} [RCLike 𝕜] {r m : ℕ} :
    IsClosedEmbedding (blockSumFin 𝕜 r m) :=
  continuous_blockSumFin.isClosedEmbedding blockSumFin_injective

end Matrix.UnitaryGroup

/-! ### 2. Functoriality, coordinate permutations, embeddings, and cardinality dichotomies -/

namespace TauCeti
namespace finiteFullRankFrame
section GLMap
variable {𝕜 : Type*} [Field 𝕜] {r N : ℕ}
/-- Left action map of the ambient general linear group `GL (Fin N) 𝕜` on ordered full-rank
`r`-frames in `Fin N → 𝕜`, applying `g` to each vector of the frame (named definition rather than
`SMul` because `GL (Fin r) 𝕜` already acts on `finiteFullRankFrame 𝕜 r N` by row-basis change). -/
def glMap (g : GL (Fin N) 𝕜) (f : finiteFullRankFrame 𝕜 r N) : finiteFullRankFrame 𝕜 r N :=
  map (Matrix.mulVecLin (g : Matrix (Fin N) (Fin N) 𝕜))
    (Matrix.mulVec_injective_of_isUnit g.isUnit) f

/-- Matrix action formula for the underlying vectors of `glMap g f`. -/
@[simp, grind =] theorem coe_glMap (g : GL (Fin N) 𝕜) (f : finiteFullRankFrame 𝕜 r N) :
    ((glMap g f : finiteFullRankFrame 𝕜 r N) : Fin r → Fin N → 𝕜) =
      fun i ↦ (g : Matrix (Fin N) (Fin N) 𝕜) *ᵥ f.val i :=
  coe_map (Matrix.mulVecLin (g : Matrix (Fin N) (Fin N) 𝕜))
    (Matrix.mulVec_injective_of_isUnit g.isUnit) f

/-- The identity matrix acts trivially under `glMap`. -/
@[simp, grind =] theorem glMap_one (f : finiteFullRankFrame 𝕜 r N) : glMap 1 f = f :=
  Subtype.ext <| funext fun i ↦ by simp

/-- `glMap` satisfies the left action law `glMap (g₁ * g₂) f = glMap g₁ (glMap g₂ f)`. -/
@[simp, grind =] theorem glMap_mul (g₁ g₂ : GL (Fin N) 𝕜)
    (f : finiteFullRankFrame 𝕜 r N) : glMap (g₁ * g₂) f = glMap g₁ (glMap g₂ f) :=
  Subtype.ext <| funext fun i ↦ by simp [mulVec_mulVec]

/-- Applying `g : GL (Fin N) 𝕜` to frame vectors commutes with `GL (Fin r) 𝕜` basis changes. -/
theorem glMap_smul (g : GL (Fin N) 𝕜) (A : GL (Fin r) 𝕜) (f : finiteFullRankFrame 𝕜 r N) :
    glMap g (A • f) = A • glMap g f :=
  Subtype.ext <| funext fun j ↦ by simp [mulVec_sum, mulVec_smul]

/-- Joint continuity of `TauCeti.finiteFullRankFrame.glMap` over a topological ring-field. -/
@[fun_prop] theorem continuous_glMap [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] :
    Continuous fun p : GL (Fin N) 𝕜 × finiteFullRankFrame 𝕜 r N ↦ glMap p.1 p.2 := by
  refine continuous_induced_rng.2 ?_
  simpa only [Function.comp_def, coe_glMap] using continuous_pi fun i ↦
    Continuous.matrix_mulVec (Units.continuous_val.comp continuous_fst)
      ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd))

end GLMap
section UnitaryCompat
variable {𝕜 : Type*} [RCLike 𝕜] {r N : ℕ}
/-- Compatibility between `finiteOrthonormalFrame.unitaryMap` and `finiteFullRankFrame.glMap`
along `Unitary.toUnits`. -/
@[simp, grind =] theorem toFullRankFrame_unitaryMap (A : Matrix.unitaryGroup (Fin N) 𝕜)
    (f : finiteOrthonormalFrame 𝕜 r N) :
    (finiteOrthonormalFrame.unitaryMap A f).toFullRankFrame =
      glMap (Unitary.toUnits A) f.toFullRankFrame := by ext i : 2; simp [coe_glMap]

end UnitaryCompat
end finiteFullRankFrame

namespace finiteGrassmannian
section PermLinear
variable (𝕜 : Type*) [Semiring 𝕜] {N : ℕ}
/-- Coordinate permutation linear equivalence $P_\sigma : \mathbb{K}^N \xrightarrow{\sim}
\mathbb{K}^N$ sending $v$ to $i \mapsto v(\sigma^{-1}(i))$, covariant in $\sigma \in S_N$. -/
def permLinearEquiv (σ : Equiv.Perm (Fin N)) : (Fin N → 𝕜) ≃ₗ[𝕜] (Fin N → 𝕜) :=
  LinearEquiv.funCongrLeft 𝕜 𝕜 σ.symm

/-- Definitional formula for `permLinearEquiv 𝕜 σ v`. -/
theorem permLinearEquiv_def (σ : Equiv.Perm (Fin N)) (v : Fin N → 𝕜) :
    permLinearEquiv 𝕜 σ v = fun i ↦ v (σ.symm i) := (rfl)

/-- Coordinate evaluation of `permLinearEquiv 𝕜 σ v` at index `i`. -/
@[simp, grind =] theorem permLinearEquiv_apply (σ : Equiv.Perm (Fin N)) (v : Fin N → 𝕜)
    (i : Fin N) : permLinearEquiv 𝕜 σ v i = v (σ.symm i) := (rfl)

/-- The inverse of `permLinearEquiv 𝕜 σ` is `permLinearEquiv 𝕜 σ.symm`. -/
@[simp, grind =] theorem permLinearEquiv_symm (σ : Equiv.Perm (Fin N)) :
    (permLinearEquiv 𝕜 σ).symm = permLinearEquiv 𝕜 σ.symm := (rfl)

/-- `permLinearEquiv 𝕜 1` is the identity linear equivalence. -/
@[simp, grind =] theorem permLinearEquiv_one :
    permLinearEquiv 𝕜 (1 : Equiv.Perm (Fin N)) = LinearEquiv.refl 𝕜 _ := (rfl)

/-- Product law `permLinearEquiv 𝕜 (σ * τ) = (permLinearEquiv 𝕜 τ).trans (permLinearEquiv 𝕜 σ)`. -/
theorem permLinearEquiv_mul (σ τ : Equiv.Perm (Fin N)) :
    permLinearEquiv 𝕜 (σ * τ) =
      (permLinearEquiv 𝕜 τ).trans (permLinearEquiv 𝕜 σ) := (rfl)

/-- Pointwise action law for `permLinearEquiv 𝕜 (σ * τ)`. -/
@[simp, grind =] theorem permLinearEquiv_mul_apply (σ τ : Equiv.Perm (Fin N))
    (v : Fin N → 𝕜) :
    permLinearEquiv 𝕜 (σ * τ) v = permLinearEquiv 𝕜 σ (permLinearEquiv 𝕜 τ v) := (rfl)

/-- Continuous coordinate permutation linear equivalence $P_\sigma : \mathbb{K}^N
\xrightarrow{\sim} \mathbb{K}^N$ sending $v$ to $i \mapsto v(\sigma^{-1}(i))$. -/
def permContinuousLinearEquiv [TopologicalSpace 𝕜] (σ : Equiv.Perm (Fin N)) :
    (Fin N → 𝕜) ≃L[𝕜] (Fin N → 𝕜) :=
  ContinuousLinearEquiv.piCongrLeft 𝕜 (fun _ : Fin N ↦ 𝕜) σ

/-- Coordinate evaluation of `permContinuousLinearEquiv 𝕜 σ v` at index `i`. -/
@[simp, grind =] theorem permContinuousLinearEquiv_apply [TopologicalSpace 𝕜]
    (σ : Equiv.Perm (Fin N)) (v : Fin N → 𝕜) (i : Fin N) :
    permContinuousLinearEquiv 𝕜 σ v i = v (σ.symm i) := by
  simpa [permContinuousLinearEquiv, ContinuousLinearEquiv.piCongrLeft] using
    Equiv.piCongrLeft_apply (fun _ : Fin N ↦ 𝕜) σ v i

/-- The underlying linear equivalence of `permContinuousLinearEquiv 𝕜 σ` is `permLinearEquiv 𝕜 σ`.
-/
@[simp] theorem toLinearEquiv_permContinuousLinearEquiv [TopologicalSpace 𝕜]
    (σ : Equiv.Perm (Fin N)) :
    (permContinuousLinearEquiv 𝕜 σ).toLinearEquiv = permLinearEquiv 𝕜 σ := by
  ext v i; exact permContinuousLinearEquiv_apply 𝕜 σ v i

/-- The inverse of `permContinuousLinearEquiv 𝕜 σ` is `permContinuousLinearEquiv 𝕜 σ.symm`. -/
@[simp, grind =] theorem permContinuousLinearEquiv_symm [TopologicalSpace 𝕜]
    (σ : Equiv.Perm (Fin N)) :
    (permContinuousLinearEquiv 𝕜 σ).symm = permContinuousLinearEquiv 𝕜 σ.symm :=
  ContinuousLinearEquiv.ext <| funext fun v ↦
    (permContinuousLinearEquiv 𝕜 σ).symm_apply_eq.2 <| funext fun i ↦ by simp

/-- `permContinuousLinearEquiv 𝕜 1` is the identity continuous linear equivalence. -/
@[simp, grind =] theorem permContinuousLinearEquiv_one [TopologicalSpace 𝕜] :
    permContinuousLinearEquiv 𝕜 (1 : Equiv.Perm (Fin N)) =
      ContinuousLinearEquiv.refl 𝕜 _ := by
  ext v i; simp [Equiv.Perm.one_def]

/-- Product law for `permContinuousLinearEquiv 𝕜 (σ * τ)`. -/
theorem permContinuousLinearEquiv_mul [TopologicalSpace 𝕜] (σ τ : Equiv.Perm (Fin N)) :
    permContinuousLinearEquiv 𝕜 (σ * τ) =
      (permContinuousLinearEquiv 𝕜 τ).trans (permContinuousLinearEquiv 𝕜 σ) := by
  ext v i; simp [Equiv.Perm.mul_def]

end PermLinear
section Functorial
variable {𝕜 : Type*} [Field 𝕜] {r N M L : ℕ}
/-- Functorial equivalence $\mathrm{Gr}_r(e) : \mathrm{Gr}_r(\mathbb{K}^N) \xrightarrow{\sim}
\mathrm{Gr}_r(\mathbb{K}^M)$ induced by $e : \mathbb{K}^N \xrightarrow{\sim} \mathbb{K}^M$. -/
noncomputable def mapEquiv (e : (Fin N → 𝕜) ≃ₗ[𝕜] (Fin M → 𝕜)) :
    finiteGrassmannian 𝕜 r N ≃ finiteGrassmannian 𝕜 r M where
  toFun := map e.toLinearMap e.injective
  invFun := map e.symm.toLinearMap e.symm.injective
  left_inv V := by
    rw [← map_comp]; simp [show e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id from
      LinearMap.ext e.symm_apply_apply]
  right_inv W := by
    rw [← map_comp]; simp [show e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id from
      LinearMap.ext e.apply_symm_apply]

/-- Evaluation of `mapEquiv e` is `map e.toLinearMap e.injective`. -/
@[simp, grind =] theorem mapEquiv_apply (e : (Fin N → 𝕜) ≃ₗ[𝕜] (Fin M → 𝕜))
    (V : finiteGrassmannian 𝕜 r N) : mapEquiv e V = map e.toLinearMap e.injective V := (rfl)

/-- The inverse equivalence of `mapEquiv e` is `mapEquiv e.symm`. -/
@[simp, grind =] theorem mapEquiv_symm (e : (Fin N → 𝕜) ≃ₗ[𝕜] (Fin M → 𝕜)) :
    (mapEquiv (r := r) e).symm = mapEquiv e.symm := (rfl)

/-- Inverse evaluation of `mapEquiv e` is `map e.symm.toLinearMap e.symm.injective`. -/
@[grind =] theorem mapEquiv_symm_apply (e : (Fin N → 𝕜) ≃ₗ[𝕜] (Fin M → 𝕜))
    (W : finiteGrassmannian 𝕜 r M) :
    (mapEquiv e).symm W = map e.symm.toLinearMap e.symm.injective W := (rfl)

/-- Underlying coordinate submodule of `mapEquiv e V`. -/
@[grind =] theorem coe_mapEquiv_apply (e : (Fin N → 𝕜) ≃ₗ[𝕜] (Fin M → 𝕜))
    (V : finiteGrassmannian 𝕜 r N) :
    (mapEquiv e V).val = V.val.map e.toLinearMap := coe_map e.toLinearMap e.injective V

/-- `mapEquiv` sends the identity linear equivalence to `Equiv.refl`. -/
@[simp, grind =] theorem mapEquiv_refl :
    mapEquiv (r := r) (LinearEquiv.refl 𝕜 (Fin N → 𝕜)) =
      Equiv.refl (finiteGrassmannian 𝕜 r N) := by ext V : 1; exact map_id V

/-- `mapEquiv` respects composition of linear equivalences. -/
@[simp, grind =] theorem mapEquiv_trans (e₁ : (Fin N → 𝕜) ≃ₗ[𝕜] (Fin M → 𝕜))
    (e₂ : (Fin M → 𝕜) ≃ₗ[𝕜] (Fin L → 𝕜)) :
    mapEquiv (r := r) (e₁.trans e₂) = (mapEquiv e₁).trans (mapEquiv e₂) := by
  ext V : 1; exact map_comp e₁.toLinearMap e₁.injective e₂.toLinearMap e₂.injective V

/-- Functorial homeomorphism $\mathrm{Gr}_r(e) : \mathrm{Gr}_r(\mathbb{K}^N) \xrightarrow{\sim}
\mathrm{Gr}_r(\mathbb{K}^M)$ induced by $e : \mathbb{K}^N \simeq_L \mathbb{K}^M$. -/
noncomputable def mapHomeomorph [TopologicalSpace 𝕜]
    (e : (Fin N → 𝕜) ≃L[𝕜] (Fin M → 𝕜)) :
    finiteGrassmannian 𝕜 r N ≃ₜ finiteGrassmannian 𝕜 r M where
  toEquiv := mapEquiv e.toLinearEquiv
  continuous_toFun := continuous_map e.toLinearMap e.injective e.continuous
  continuous_invFun := continuous_map e.symm.toLinearMap e.symm.injective e.symm.continuous

/-- The underlying equivalence of `mapHomeomorph e` is `mapEquiv e.toLinearEquiv`. -/
theorem mapHomeomorph_def [TopologicalSpace 𝕜]
    (e : (Fin N → 𝕜) ≃L[𝕜] (Fin M → 𝕜)) :
    (mapHomeomorph (r := r) e).toEquiv = mapEquiv e.toLinearEquiv := (rfl)

/-- Evaluation of `mapHomeomorph e` is `map e.toLinearMap e.injective`. -/
@[simp, grind =] theorem mapHomeomorph_apply [TopologicalSpace 𝕜]
    (e : (Fin N → 𝕜) ≃L[𝕜] (Fin M → 𝕜)) (V : finiteGrassmannian 𝕜 r N) :
    mapHomeomorph e V = map e.toLinearMap e.injective V := (rfl)

/-- The inverse homeomorphism of `mapHomeomorph e` is `mapHomeomorph e.symm`. -/
@[simp, grind =] theorem mapHomeomorph_symm [TopologicalSpace 𝕜]
    (e : (Fin N → 𝕜) ≃L[𝕜] (Fin M → 𝕜)) :
    (mapHomeomorph (r := r) e).symm = mapHomeomorph e.symm := (rfl)

/-- Inverse evaluation of `mapHomeomorph e` is `map e.symm.toLinearMap e.symm.injective`. -/
@[grind =] theorem mapHomeomorph_symm_apply [TopologicalSpace 𝕜]
    (e : (Fin N → 𝕜) ≃L[𝕜] (Fin M → 𝕜)) (W : finiteGrassmannian 𝕜 r M) :
    (mapHomeomorph e).symm W = map e.symm.toLinearMap e.symm.injective W := (rfl)

/-- Underlying coordinate submodule of `mapHomeomorph e V`. -/
@[grind =] theorem coe_mapHomeomorph_apply [TopologicalSpace 𝕜]
    (e : (Fin N → 𝕜) ≃L[𝕜] (Fin M → 𝕜)) (V : finiteGrassmannian 𝕜 r N) :
    (mapHomeomorph e V).val = V.val.map e.toLinearMap := coe_map e.toLinearMap e.injective V

/-- `mapHomeomorph` sends the identity continuous linear equivalence to `Homeomorph.refl`. -/
@[simp, grind =] theorem mapHomeomorph_refl [TopologicalSpace 𝕜] :
    mapHomeomorph (r := r) (ContinuousLinearEquiv.refl 𝕜 (Fin N → 𝕜)) =
      Homeomorph.refl (finiteGrassmannian 𝕜 r N) := by ext V : 1; exact map_id V

/-- `mapHomeomorph` respects composition of continuous linear equivalences. -/
@[simp, grind =] theorem mapHomeomorph_trans [TopologicalSpace 𝕜]
    (e₁ : (Fin N → 𝕜) ≃L[𝕜] (Fin M → 𝕜))
    (e₂ : (Fin M → 𝕜) ≃L[𝕜] (Fin L → 𝕜)) :
    mapHomeomorph (r := r) (e₁.trans e₂) = (mapHomeomorph e₁).trans (mapHomeomorph e₂) := by
  ext V : 1; exact map_comp e₁.toLinearMap e₁.injective e₂.toLinearMap e₂.injective V

/-- Grassmannian bijection $\pi_\sigma : \mathrm{Gr}_r(\mathbb{K}^N) \xrightarrow{\sim}
\mathrm{Gr}_r(\mathbb{K}^N)$ induced by a coordinate permutation $\sigma \in S_N$. -/
noncomputable def permEquiv (σ : Equiv.Perm (Fin N)) :
    finiteGrassmannian 𝕜 r N ≃ finiteGrassmannian 𝕜 r N := mapEquiv (permLinearEquiv 𝕜 σ)

/-- Definitional formula `permEquiv σ = mapEquiv (permLinearEquiv 𝕜 σ)`. -/
theorem permEquiv_def (σ : Equiv.Perm (Fin N)) :
    permEquiv (𝕜 := 𝕜) (r := r) σ = mapEquiv (permLinearEquiv 𝕜 σ) := (rfl)

/-- Underlying coordinate submodule of `permEquiv σ V`. -/
@[simp, grind =] theorem coe_permEquiv_apply (σ : Equiv.Perm (Fin N))
    (V : finiteGrassmannian 𝕜 r N) :
    (permEquiv σ V).val = V.val.map (permLinearEquiv 𝕜 σ).toLinearMap :=
  coe_map (permLinearEquiv 𝕜 σ).toLinearMap (permLinearEquiv 𝕜 σ).injective V

/-- The inverse of `permEquiv σ` is `permEquiv σ.symm`. -/
@[simp, grind =] theorem permEquiv_symm (σ : Equiv.Perm (Fin N)) :
    (permEquiv (𝕜 := 𝕜) (r := r) σ).symm = permEquiv σ.symm := (rfl)

/-- `permEquiv 1` is the identity equivalence. -/
@[simp, grind =] theorem permEquiv_one :
    permEquiv (𝕜 := 𝕜) (r := r) (1 : Equiv.Perm (Fin N)) =
      Equiv.refl (finiteGrassmannian 𝕜 r N) := mapEquiv_refl

/-- Product law `permEquiv (σ * τ) = (permEquiv τ).trans (permEquiv σ)`. -/
@[simp, grind =] theorem permEquiv_mul (σ τ : Equiv.Perm (Fin N)) :
    permEquiv (𝕜 := 𝕜) (r := r) (σ * τ) = (permEquiv τ).trans (permEquiv σ) :=
  mapEquiv_trans (permLinearEquiv 𝕜 τ) (permLinearEquiv 𝕜 σ)

/-- Pointwise action law for `permEquiv (σ * τ) V`. -/
@[grind =] theorem permEquiv_mul_apply (σ τ : Equiv.Perm (Fin N))
    (V : finiteGrassmannian 𝕜 r N) : permEquiv (σ * τ) V = permEquiv σ (permEquiv τ V) := by
  rw [permEquiv_mul, Equiv.trans_apply]

/-- Coordinate characterization of membership in `(permEquiv σ V).1`. -/
@[grind =] theorem mem_permEquiv_iff (σ : Equiv.Perm (Fin N))
    (V : finiteGrassmannian 𝕜 r N) (v : Fin N → 𝕜) :
    v ∈ (permEquiv σ V).val ↔ (fun i ↦ v (σ i)) ∈ V.val := by
  rw [coe_permEquiv_apply, Submodule.mem_map]
  exact ⟨fun ⟨u, hu, h⟩ ↦ by subst h; simpa using hu,
    fun hv ↦ ⟨fun i ↦ v (σ i), hv, funext fun i ↦ by simp⟩⟩

/-- `permEquiv σ` commutes with `frameSpan` and frame coordinate permutation. -/
@[grind =] theorem frameSpan_perm (σ : Equiv.Perm (Fin N))
    (f : finiteFullRankFrame 𝕜 r N) :
    frameSpan (finiteFullRankFrame.map (permLinearEquiv 𝕜 σ).toLinearMap
      (permLinearEquiv 𝕜 σ).injective f) = permEquiv σ (frameSpan f) := frameSpan_map _ _ f

/-- Grassmannian homeomorphism $\pi_\sigma : \mathrm{Gr}_r(\mathbb{K}^N) \xrightarrow{\sim}
\mathrm{Gr}_r(\mathbb{K}^N)$ induced by a coordinate permutation $\sigma \in S_N$. -/
noncomputable def permHomeomorph [TopologicalSpace 𝕜] (σ : Equiv.Perm (Fin N)) :
    finiteGrassmannian 𝕜 r N ≃ₜ finiteGrassmannian 𝕜 r N :=
  mapHomeomorph (permContinuousLinearEquiv 𝕜 σ)

/-- The underlying equivalence of `permHomeomorph σ` is `permEquiv σ`. -/
@[simp, grind =] theorem toEquiv_permHomeomorph [TopologicalSpace 𝕜] (σ : Equiv.Perm (Fin N)) :
    (permHomeomorph (𝕜 := 𝕜) (r := r) σ).toEquiv = permEquiv σ := by
  simp [permHomeomorph, mapHomeomorph_def, permEquiv_def]

/-- Evaluating `permHomeomorph σ` agrees with `permEquiv σ`. -/
@[simp, grind =] theorem permHomeomorph_apply [TopologicalSpace 𝕜] (σ : Equiv.Perm (Fin N))
    (V : finiteGrassmannian 𝕜 r N) : permHomeomorph σ V = permEquiv σ V := by
  rw [← Homeomorph.coe_toEquiv, toEquiv_permHomeomorph]

/-- The inverse homeomorphism of `permHomeomorph σ` is `permHomeomorph σ.symm`. -/
@[simp, grind =] theorem permHomeomorph_symm [TopologicalSpace 𝕜] (σ : Equiv.Perm (Fin N)) :
    (permHomeomorph (𝕜 := 𝕜) (r := r) σ).symm = permHomeomorph σ.symm := by
  simp [permHomeomorph]

/-- `permHomeomorph 1` is the identity homeomorphism. -/
@[simp, grind =] theorem permHomeomorph_one [TopologicalSpace 𝕜] :
    permHomeomorph (𝕜 := 𝕜) (r := r) (1 : Equiv.Perm (Fin N)) =
      Homeomorph.refl (finiteGrassmannian 𝕜 r N) := by
  simp [permHomeomorph]

/-- Product law `permHomeomorph (σ * τ) = (permHomeomorph τ).trans (permHomeomorph σ)`. -/
@[simp, grind =] theorem permHomeomorph_mul [TopologicalSpace 𝕜] (σ τ : Equiv.Perm (Fin N)) :
    permHomeomorph (𝕜 := 𝕜) (r := r) (σ * τ) =
      (permHomeomorph τ).trans (permHomeomorph σ) := by
  simp [permHomeomorph, permContinuousLinearEquiv_mul]

end Functorial
section EmbeddingsAndCountability
/-- Over `ℝ` or `ℂ`, every injective linear map between coordinate spaces induces a closed
topological embedding of finite Grassmannians. -/
theorem isClosedEmbedding_map {𝕜 : Type*} [RCLike 𝕜] {r N M : ℕ}
    (f : (Fin N → 𝕜) →ₗ[𝕜] (Fin M → 𝕜)) (hf : Function.Injective f) :
    IsClosedEmbedding (map (r := r) f hf) :=
  (continuous_map f hf f.continuous_of_finiteDimensional).isClosedEmbedding (map_injective f hf)

/-- Over `ℝ` or `ℂ`, the fixed-rank Plücker map into projective space is a closed topological
embedding. -/
theorem isClosedEmbedding_pluckerMap {𝕜 : Type*} [RCLike 𝕜] {r N : ℕ} :
    IsClosedEmbedding (pluckerMap (𝕜 := 𝕜) (r := r) (N := N)) := by
  let : SeparatingDual 𝕜 (Set.powersetCard (Fin N) r → 𝕜) := ⟨fun x hx ↦ by
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hx; exact ⟨ContinuousLinearMap.proj s, hs⟩⟩
  exact continuous_pluckerMap.isClosedEmbedding pluckerMap_injective

/-- Over any second-countable topological ring-field, `TauCeti.finiteGrassmannian 𝕜 r N` is
second-countable via the open frame-span quotient map. -/
instance instSecondCountableTopology {𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalRing 𝕜] [SecondCountableTopology 𝕜] {r N : ℕ} :
    SecondCountableTopology (finiteGrassmannian 𝕜 r N) := by
  have : SecondCountableTopology (finiteFullRankFrame 𝕜 r N) :=
    TopologicalSpace.secondCountableTopology_induced
      (finiteFullRankFrame 𝕜 r N) (Fin r → Fin N → 𝕜) Subtype.val
  exact isOpenQuotientMap_frameSpan.secondCountableTopology

/-- Over `ℝ` or `ℂ`, `TauCeti.finiteGrassmannian 𝕜 r N` is metrizable by Urysohn's
metrization theorem. -/
instance instMetrizableSpace {𝕜 : Type*} [RCLike 𝕜] {r N : ℕ} :
    MetrizableSpace (finiteGrassmannian 𝕜 r N) :=
  TopologicalSpace.metrizableSpace_of_t3_secondCountable (finiteGrassmannian 𝕜 r N)

end EmbeddingsAndCountability
section Dichotomies
variable {𝕜 : Type*} [Field 𝕜] {r q N : ℕ}
/-- Distinct explicit graph planes in `TauCeti.finiteGrassmannian 𝕜 (r + 1) (r + 1 + (q + 1))`
associated with `0` and `Matrix.single 0 0 1`. -/
theorem graph_zero_ne_graph_single :
    graph (0 : Matrix (Fin (r + 1)) (Fin (q + 1)) 𝕜) ≠
      graph (Matrix.single (0 : Fin (r + 1)) (0 : Fin (q + 1)) (1 : 𝕜)) := by
  intro h; have h01 := congrFun (congrFun (graph_injective h) 0) 0; simp at h01

/-- Concrete `[Nontrivial]` instance on `finiteGrassmannian 𝕜 (r + 1) (r + 1 + (q + 1))`. -/
instance instNontrivialSuccAddSucc :
    Nontrivial (finiteGrassmannian 𝕜 (r + 1) (r + 1 + (q + 1))) :=
  ⟨⟨graph 0, graph (Matrix.single 0 0 1), graph_zero_ne_graph_single⟩⟩

/-- Whenever `0 < r` and `r < N`, `TauCeti.finiteGrassmannian 𝕜 r N` is nontrivial. -/
theorem nontrivial_of_lt (hr : 0 < r) (hN : r < N) : Nontrivial (finiteGrassmannian 𝕜 r N) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨q', hq'⟩ : ∃ q', N = (r' + 1) + (q' + 1) := ⟨N - (r' + 1) - 1, by omega⟩
  subst hq'; infer_instance

/-- Sharp nontriviality dichotomy: `TauCeti.finiteGrassmannian 𝕜 r N` has at least two distinct
points if and only if `0 < r` and `r < N`. -/
theorem nontrivial_iff : Nontrivial (finiteGrassmannian 𝕜 r N) ↔ 0 < r ∧ r < N := by
  refine ⟨fun h ↦ ?_, fun ⟨hr, hN⟩ ↦ nontrivial_of_lt hr hN⟩
  have hle : r ≤ N := nonempty_iff_le.1 h.to_nonempty
  have hr0 : r ≠ 0 := fun hr0 ↦ by
    subst hr0; exact false_of_nontrivial_of_subsingleton (finiteGrassmannian 𝕜 0 N)
  have hrN : r ≠ N := fun hrN ↦ by
    subst hrN; exact false_of_nontrivial_of_subsingleton (finiteGrassmannian 𝕜 r r)
  omega

/-- Sharp subsingleton dichotomy: `TauCeti.finiteGrassmannian 𝕜 r N` has at most one element if
and only if `N < r`, `r = 0`, or `r = N`. -/
theorem subsingleton_iff :
    Subsingleton (finiteGrassmannian 𝕜 r N) ↔ N < r ∨ r = 0 ∨ r = N := by
  rw [← not_nontrivial_iff_subsingleton, nontrivial_iff]; omega

end Dichotomies

/-! ### 3. Permuted coordinate graph atlas -/

section PermGraph
variable {𝕜 : Type*} [Field 𝕜] {r q : ℕ}
/-- Permuted coordinate graph map $\Gamma_\sigma : M_{r \times q}(\mathbb{K}) \to
\mathrm{Gr}_r(\mathbb{K}^{r+q})$ transporting `graph` along `permEquiv σ`. -/
noncomputable def permGraph (σ : Equiv.Perm (Fin (r + q))) (A : Matrix (Fin r) (Fin q) 𝕜) :
    finiteGrassmannian 𝕜 r (r + q) := permEquiv σ (graph A)

/-- Definitional formula `permGraph σ A = permEquiv σ (graph A)`. -/
theorem permGraph_def (σ : Equiv.Perm (Fin (r + q))) (A : Matrix (Fin r) (Fin q) 𝕜) :
    permGraph σ A = permEquiv σ (graph A) := (rfl)

/-- The identity permutation recovers the standard coordinate graph map. -/
@[simp, grind =] theorem permGraph_one (A : Matrix (Fin r) (Fin q) 𝕜) :
    permGraph (1 : Equiv.Perm (Fin (r + q))) A = graph A := by simp [permGraph]

/-- Left action of `permEquiv σ` on `permGraph τ A` composes the permutations. -/
theorem permEquiv_permGraph (σ τ : Equiv.Perm (Fin (r + q))) (A : Matrix (Fin r) (Fin q) 𝕜) :
    permEquiv σ (permGraph τ A) = permGraph (σ * τ) A := by
  rw [permGraph, permGraph, permEquiv_mul_apply]

/-- Every permuted coordinate graph map `permGraph σ` is injective. -/
theorem permGraph_injective (σ : Equiv.Perm (Fin (r + q))) :
    Function.Injective (permGraph (𝕜 := 𝕜) σ) :=
  (permEquiv σ).injective.comp graph_injective

/-- Linear-equation membership characterization for the permuted coordinate graph `permGraph σ A`.
-/
@[simp, grind =] theorem mem_permGraph_iff (σ : Equiv.Perm (Fin (r + q)))
    (A : Matrix (Fin r) (Fin q) 𝕜) (v : Fin (r + q) → 𝕜) :
    v ∈ (permGraph σ A).val ↔
      (fun k ↦ v (σ (Fin.natAdd r k))) = (fun j ↦ v (σ (Fin.castAdd q j))) ᵥ* A := by
  rw [permGraph, mem_permEquiv_iff, mem_graph_iff]

/-- Frame minor criterion for permuted coordinate graph charts: `frameSpan f = permGraph σ A`
holds if and only if `B_σ(f)` is invertible and `A = B_σ(f)⁻¹ * C_σ(f)`. -/
theorem frameSpan_eq_permGraph_iff (σ : Equiv.Perm (Fin (r + q)))
    (f : finiteFullRankFrame 𝕜 r (r + q)) (A : Matrix (Fin r) (Fin q) 𝕜) :
    frameSpan f = permGraph σ A ↔
      IsUnit (Matrix.of fun i j ↦ f.val i (σ (Fin.castAdd q j))) ∧
        (Matrix.of fun i j ↦ f.val i (σ (Fin.castAdd q j)))⁻¹ *
          (Matrix.of fun i k ↦ f.val i (σ (Fin.natAdd r k))) = A := by
  let f' : finiteFullRankFrame 𝕜 r (r + q) :=
    finiteFullRankFrame.map (permLinearEquiv 𝕜 σ.symm).toLinearMap
      (permLinearEquiv 𝕜 σ.symm).injective f
  have heq : (frameSpan f = permGraph σ A) ↔ (frameSpan f' = graph A) := by
    rw [← (permEquiv σ.symm).apply_eq_iff_eq, ← frameSpan_perm σ.symm f, permGraph,
      ← permEquiv_symm, Equiv.symm_apply_apply]
  have hB : Matrix.submatrix f'.val id (Fin.castAdd q) =
      Matrix.of fun i j ↦ f.val i (σ (Fin.castAdd q j)) := by
    ext i j
    change (finiteFullRankFrame.map (permLinearEquiv 𝕜 σ.symm).toLinearMap _ f).val i
      (Fin.castAdd q j) = _; simp
  have hC : Matrix.submatrix f'.val id (Fin.natAdd r) =
      Matrix.of fun i k ↦ f.val i (σ (Fin.natAdd r k)) := by
    ext i k
    change (finiteFullRankFrame.map (permLinearEquiv 𝕜 σ.symm).toLinearMap _ f).val i
      (Fin.natAdd r k) = _; simp
  rw [heq, frameSpan_eq_graph_iff, hB, hC]

/-- A frame's span belongs to `Set.range (permGraph σ)` if and only if its `σ`-permuted initial
`r × r` block is invertible. -/
theorem frameSpan_mem_range_permGraph_iff (σ : Equiv.Perm (Fin (r + q)))
    (f : finiteFullRankFrame 𝕜 r (r + q)) :
    frameSpan f ∈ Set.range (permGraph (𝕜 := 𝕜) σ) ↔
      IsUnit (Matrix.of fun i j ↦ f.val i (σ (Fin.castAdd q j))) :=
  ⟨fun ⟨A, hA⟩ ↦ ((frameSpan_eq_permGraph_iff σ f A).1 hA.symm).1,
    fun hB ↦ ⟨(Matrix.of fun i j ↦ f.val i (σ (Fin.castAdd q j)))⁻¹ *
      (Matrix.of fun i k ↦ f.val i (σ (Fin.natAdd r k))),
      ((frameSpan_eq_permGraph_iff σ f _).2 ⟨hB, rfl⟩).symm⟩⟩

/-- Universal coordinate graph covering: every `r`-plane in `Fin (r + q) → 𝕜` lies in the image
of `permGraph σ` for at least one permutation `σ : Equiv.Perm (Fin (r + q))`. -/
theorem exists_permGraph_eq (V : finiteGrassmannian 𝕜 r (r + q)) :
    ∃ (σ : Equiv.Perm (Fin (r + q))) (A : Matrix (Fin r) (Fin q) 𝕜), permGraph σ A = V := by
  classical
  obtain ⟨f, rfl⟩ := frameSpan_surjective V
  obtain ⟨s, hs⟩ := Function.ne_iff.1 ((plucker_ne_zero_iff f.val).2 f.property)
  rw [plucker_apply, Pi.zero_apply] at hs
  let e : Fin r ↪o Fin (r + q) := Set.powersetCard.ofFinEmbEquiv.symm s
  have hcard : Fintype.card {x : Fin (r + q) // x ∉ Set.range e} = q := by
    rw [Fintype.card_subtype_compl, Set.card_range_of_injective e.injective,
      Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel_left]
  let e' : Fin q ≃ {x : Fin (r + q) // x ∉ Set.range e} := (Fintype.equivFinOfCardEq hcard).symm
  let g : Fin r ⊕ Fin q → Fin (r + q) := Sum.elim e (Subtype.val ∘ e')
  have hginj : Function.Injective g := by
    rintro (i | k) (i' | k') h
    · exact congrArg Sum.inl (e.injective h)
    · exact False.elim ((e' k').property ⟨i, h⟩)
    · exact False.elim ((e' k).property ⟨i', h.symm⟩)
    · exact congrArg Sum.inr (e'.injective (Subtype.ext h))
  let σ : Equiv.Perm (Fin (r + q)) := finSumFinEquiv.symm.trans
    (Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨hginj, by simp⟩))
  have hunit : IsUnit (Matrix.of fun i j ↦ f.val i (σ (Fin.castAdd q j))) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    simpa [σ, g, e, finSumFinEquiv_symm_apply_castAdd] using hs
  obtain ⟨A, hA⟩ := (frameSpan_mem_range_permGraph_iff σ f).2 hunit
  exact ⟨σ, A, hA⟩

/-- The images of `permGraph σ` cover `TauCeti.finiteGrassmannian 𝕜 r (r + q)`. -/
theorem iUnion_range_permGraph :
    (⋃ σ : Equiv.Perm (Fin (r + q)), Set.range (permGraph (𝕜 := 𝕜) (r := r) (q := q) σ)) =
      Set.univ := by
  ext V; simp only [mem_iUnion, mem_range, mem_univ, iff_true]; exact exists_permGraph_eq V

/-- Continuity of `permGraph σ` over any topological field. -/
@[fun_prop] theorem continuous_permGraph [TopologicalSpace 𝕜] (σ : Equiv.Perm (Fin (r + q))) :
    Continuous (permGraph (𝕜 := 𝕜) σ) :=
  ((permHomeomorph σ).continuous.comp continuous_graph).congr fun A ↦
    permHomeomorph_apply σ (graph A)

end PermGraph
section PermGraphTopological
variable {𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalDivisionRing 𝕜]
  [T1Space 𝕜] {r q : ℕ}
/-- Over a Hausdorff topological division field, `permGraph σ` is an open embedding. -/
theorem isOpenEmbedding_permGraph (σ : Equiv.Perm (Fin (r + q))) :
    IsOpenEmbedding (permGraph (𝕜 := 𝕜) σ) := by
  have heq : (permHomeomorph (𝕜 := 𝕜) (r := r) σ ∘ graph) = permGraph (𝕜 := 𝕜) σ :=
    funext fun A ↦ permHomeomorph_apply σ (graph A)
  rw [← heq]
  exact (permHomeomorph σ).isOpenEmbedding.comp isOpenEmbedding_graph

/-- Open partial homeomorphism chart $\varphi_\sigma : U_\sigma \xrightarrow{\sim}
M_{r \times q}(\mathbb{K})$ inverse to `permGraph σ`. -/
noncomputable def permGraphChart (σ : Equiv.Perm (Fin (r + q))) :
    OpenPartialHomeomorph (finiteGrassmannian 𝕜 r (r + q)) (Matrix (Fin r) (Fin q) 𝕜) :=
  (permHomeomorph σ).symm.transOpenPartialHomeomorph graphChart

/-- Definitional formula for `permGraphChart σ`. -/
theorem permGraphChart_def (σ : Equiv.Perm (Fin (r + q))) :
    permGraphChart (𝕜 := 𝕜) σ =
      (permHomeomorph σ).symm.transOpenPartialHomeomorph graphChart := (rfl)

/-- The domain of `permGraphChart σ` is `Set.range (permGraph σ)`. -/
@[simp, grind =] theorem permGraphChart_source (σ : Equiv.Perm (Fin (r + q))) :
    (permGraphChart (𝕜 := 𝕜) (r := r) (q := q) σ).source =
      Set.range (permGraph (𝕜 := 𝕜) σ) := by
  ext V
  simp only [permGraphChart, Homeomorph.transOpenPartialHomeomorph_source, mem_preimage,
    graphChart_source, mem_range, permHomeomorph_symm, permHomeomorph_apply, permGraph]
  exact ⟨fun ⟨A, hA⟩ ↦ ⟨A, by rw [hA, ← permEquiv_symm, Equiv.apply_symm_apply]⟩,
    fun ⟨A, hA⟩ ↦ ⟨A, by subst hA; rw [← permEquiv_symm, Equiv.symm_apply_apply]⟩⟩

/-- The codomain target of `permGraphChart σ` is all of `Matrix (Fin r) (Fin q) 𝕜`. -/
@[simp, grind =] theorem permGraphChart_target (σ : Equiv.Perm (Fin (r + q))) :
    (permGraphChart (𝕜 := 𝕜) (r := r) (q := q) σ).target = Set.univ := by
  simp [permGraphChart]

/-- Evaluation formula `permGraphChart σ V = graphChart (permEquiv σ.symm V)`. -/
@[grind =] theorem permGraphChart_apply (σ : Equiv.Perm (Fin (r + q)))
    (V : finiteGrassmannian 𝕜 r (r + q)) :
    permGraphChart σ V = graphChart (permEquiv σ.symm V) := by
  simp [permGraphChart]

/-- The inverse chart `(permGraphChart σ).symm` evaluates to `permGraph σ`. -/
@[simp, grind =] theorem permGraphChart_symm_apply (σ : Equiv.Perm (Fin (r + q)))
    (A : Matrix (Fin r) (Fin q) 𝕜) :
    (permGraphChart (𝕜 := 𝕜) σ).symm A = permGraph σ A := by
  simp [permGraphChart, permGraph]

/-- Left-inverse identity `permGraphChart σ (permGraph σ A) = A`. -/
@[simp, grind =] theorem permGraphChart_permGraph (σ : Equiv.Perm (Fin (r + q)))
    (A : Matrix (Fin r) (Fin q) 𝕜) : permGraphChart σ (permGraph σ A) = A := by
  rw [permGraphChart_apply, permGraph, ← permEquiv_symm, Equiv.symm_apply_apply, graphChart_graph]

/-- Explicit matrix formula for `permGraphChart σ` on any representing frame in its domain. -/
theorem permGraphChart_frameSpan (σ : Equiv.Perm (Fin (r + q)))
    (f : finiteFullRankFrame 𝕜 r (r + q))
    (hf : IsUnit (Matrix.of fun i j ↦ f.val i (σ (Fin.castAdd q j)))) :
    permGraphChart σ (frameSpan f) =
      (Matrix.of fun i j ↦ f.val i (σ (Fin.castAdd q j)))⁻¹ *
        (Matrix.of fun i k ↦ f.val i (σ (Fin.natAdd r k))) := by
  rw [(frameSpan_eq_permGraph_iff σ f _).2 ⟨hf, rfl⟩, permGraphChart_permGraph]

/-- The open chart domains `(permGraphChart σ).source` cover
`TauCeti.finiteGrassmannian 𝕜 r (r + q)`. -/
theorem iUnion_permGraphChart_source :
    (⋃ σ : Equiv.Perm (Fin (r + q)),
      (permGraphChart (𝕜 := 𝕜) (r := r) (q := q) σ).source) = Set.univ := by
  simp_rw [permGraphChart_source]; exact iUnion_range_permGraph

end PermGraphTopological

/-! ### 4. Ambient group actions, Stiefel open quotient, and homogeneous-space models -/

section GLAction
variable {𝕜 : Type*} [Field 𝕜] {r q N : ℕ}
/-- Left scalar multiplication of `GL (Fin N) 𝕜` on `TauCeti.finiteGrassmannian 𝕜 r N`. -/
noncomputable instance instSMulGL : SMul (GL (Fin N) 𝕜) (finiteGrassmannian 𝕜 r N) where
  smul g V :=
    map (Matrix.mulVecLin (g : Matrix (Fin N) (Fin N) 𝕜))
      (Matrix.mulVec_injective_of_isUnit g.isUnit) V

/-- Underlying coordinate submodule of `g • V` for `g : GL (Fin N) 𝕜`. -/
@[simp, grind =] theorem coe_gl_smul (g : GL (Fin N) 𝕜) (V : finiteGrassmannian 𝕜 r N) :
    (g • V).val = V.val.map (Matrix.mulVecLin (g : Matrix (Fin N) (Fin N) 𝕜)) :=
  coe_map _ _ V

/-- Left `MulAction` of `GL (Fin N) 𝕜` on `TauCeti.finiteGrassmannian 𝕜 r N`. -/
noncomputable instance instMulActionGL :
    MulAction (GL (Fin N) 𝕜) (finiteGrassmannian 𝕜 r N) where
  one_smul V := Subtype.ext <| by
    rw [coe_gl_smul, Units.val_one, Matrix.mulVecLin_one, Submodule.map_id]
  mul_smul g₁ g₂ V := Subtype.ext <| by
    rw [coe_gl_smul, coe_gl_smul, coe_gl_smul, Units.val_mul, Matrix.mulVecLin_mul,
      Submodule.map_comp]

/-- `frameSpan` intertwines `finiteFullRankFrame.glMap` with the left `GL (Fin N) 𝕜` action. -/
@[simp, grind =] theorem frameSpan_glMap (g : GL (Fin N) 𝕜) (f : finiteFullRankFrame 𝕜 r N) :
    frameSpan (finiteFullRankFrame.glMap g f) = g • frameSpan f :=
  frameSpan_map _ _ f

/-- Joint continuity of the left `GL (Fin N) 𝕜` action on `TauCeti.finiteGrassmannian 𝕜 r N`. -/
instance instContinuousSMulGL [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] :
    ContinuousSMul (GL (Fin N) 𝕜) (finiteGrassmannian 𝕜 r N) where
  continuous_smul := by
    have hq : IsOpenQuotientMap
        (Prod.map (id : GL (Fin N) 𝕜 → GL (Fin N) 𝕜)
          (frameSpan : finiteFullRankFrame 𝕜 r N → _)) :=
      IsOpenQuotientMap.id.prodMap isOpenQuotientMap_frameSpan
    rw [← hq.continuous_comp_iff]
    exact (continuous_frameSpan.comp finiteFullRankFrame.continuous_glMap).congr
      fun p ↦ frameSpan_glMap p.1 p.2

/-- Unconditional pretransitivity of `GL (Fin N) 𝕜` on `TauCeti.finiteGrassmannian 𝕜 r N`. -/
instance instIsPretransitiveGL :
    MulAction.IsPretransitive (GL (Fin N) 𝕜) (finiteGrassmannian 𝕜 r N) := by
  refine ⟨fun V W ↦ ?_⟩
  obtain ⟨f, rfl⟩ := frameSpan_surjective V; obtain ⟨g, rfl⟩ := frameSpan_surjective W
  obtain ⟨U₁, hU₁⟩ := (frameSpan f).val.exists_isCompl
  obtain ⟨U₂, hU₂⟩ := (frameSpan g).val.exists_isCompl
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (frameSpan f).val U₁
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (frameSpan g).val U₂
  rw [hU₁.sup_eq_top, hU₁.inf_eq_bot, finrank_top, finrank_bot, add_zero,
    (frameSpan f).property] at h1
  rw [hU₂.sup_eq_top, hU₂.inf_eq_bot, finrank_top, finrank_bot, add_zero,
    (frameSpan g).property] at h2
  let bV := (Module.Basis.span f.property).map (LinearEquiv.ofEq _ _ (coe_frameSpan f).symm)
  let bW := (Module.Basis.span g.property).map (LinearEquiv.ofEq _ _ (coe_frameSpan g).symm)
  let eV : (frameSpan f).val ≃ₗ[𝕜] (frameSpan g).val := bV.equiv bW (Equiv.refl _)
  let eU : U₁ ≃ₗ[𝕜] U₂ := LinearEquiv.ofFinrankEq U₁ U₂ (by omega)
  let e : (Fin N → 𝕜) ≃ₗ[𝕜] (Fin N → 𝕜) :=
    (Submodule.prodEquivOfIsCompl (frameSpan f).val U₁ hU₁).symm.trans
      ((eV.prodCongr eU).trans (Submodule.prodEquivOfIsCompl (frameSpan g).val U₂ hU₂))
  let M : GL (Fin N) 𝕜 :=
    Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
  have hM : Matrix.mulVecLin (M : Matrix (Fin N) (Fin N) 𝕜) = e.toLinearMap :=
    congrArg Units.val (Matrix.GeneralLinearGroup.toLin.apply_symm_apply
      (LinearMap.GeneralLinearGroup.ofLinearEquiv e))
  refine ⟨M, ?_⟩; rw [← frameSpan_glMap]; congr 1; ext i : 2
  simp only [finiteFullRankFrame.coe_glMap, ← Matrix.mulVecLin_apply]
  rw [hM, show f.val i = (bV i : Fin N → 𝕜) by simp [bV],
    show g.val i = (bW i : Fin N → 𝕜) by simp [bW]]
  have hsymm :
      (Submodule.prodEquivOfIsCompl (frameSpan f).val U₁ hU₁).symm (bV i : Fin N → 𝕜) =
        (bV i, 0) :=
    (Submodule.prodEquivOfIsCompl (frameSpan f).val U₁ hU₁).symm_apply_eq.2 (by simp)
  change Submodule.prodEquivOfIsCompl (frameSpan g).val U₂ hU₂
    ((eV.prodCongr eU)
      ((Submodule.prodEquivOfIsCompl (frameSpan f).val U₁ hU₁).symm (bV i : Fin N → 𝕜))) = _
  rw [hsymm]; simp [eV]

variable (𝕜) in
/-- The standard coordinate `r`-plane $E_{r, N} = \mathrm{span}_{\mathbb{K}}\{e_0, \dots, e_{r-1}\}$
in `TauCeti.finiteGrassmannian 𝕜 r N` for `r ≤ N`. -/
noncomputable def basePlane (h : r ≤ N) : finiteGrassmannian 𝕜 r N :=
  frameSpan ⟨fun i ↦ Pi.single (Fin.castLE h i) 1, by
    simpa [Function.comp_def] using
      (Pi.basisFun 𝕜 (Fin N)).linearIndependent.comp _ (Fin.castLE_injective h)⟩

/-- Underlying coordinate submodule of `basePlane 𝕜 h`. -/
@[grind =] theorem coe_basePlane (h : r ≤ N) :
    (basePlane 𝕜 h : Submodule 𝕜 (Fin N → 𝕜)) = Submodule.span 𝕜
      (Set.range fun i : Fin r ↦ (Pi.single (Fin.castLE h i) 1 : Fin N → 𝕜)) := by simp [basePlane]

/-- A vector belongs to `basePlane 𝕜 h` iff all coordinates at indices `≥ r` vanish. -/
@[simp, grind =] theorem mem_basePlane_iff (h : r ≤ N) (v : Fin N → 𝕜) :
    v ∈ (basePlane 𝕜 h).val ↔ ∀ k : Fin N, r ≤ (k : ℕ) → v k = 0 := by
  rw [coe_basePlane, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩ k hk
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.2 fun hik ↦ ?_
    have := congrArg Fin.val hik; simp only [Fin.val_castLE] at this; omega
  · intro hv; refine ⟨fun i ↦ v (Fin.castLE h i), ?_⟩; ext k
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    by_cases hk : (k : ℕ) < r
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp [show Fin.castLE h ⟨k, hk⟩ = k from rfl]
      · intro j _ hj; refine ite_eq_right_iff.2 fun hjk ↦ False.elim (hj ?_)
        exact Fin.ext (by simpa using (congrArg Fin.val hjk).symm)
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
    · rw [hv k (Nat.le_of_not_lt hk), Finset.sum_eq_zero]; intro i _
      refine ite_eq_right_iff.2 fun hik ↦ False.elim (hk ?_)
      have := congrArg Fin.val hik; simp only [Fin.val_castLE] at this; omega

/-- `basePlane 𝕜 (Nat.le_add_right r q)` equals the zero coordinate graph `graph 0`. -/
@[simp] theorem basePlane_eq_graph_zero :
    basePlane 𝕜 (Nat.le_add_right r q) = graph (0 : Matrix (Fin r) (Fin q) 𝕜) := by
  refine Subtype.ext ?_; ext v; rw [mem_basePlane_iff, mem_graph_iff, Matrix.vecMul_zero]
  refine ⟨fun hv ↦ funext fun k ↦ hv (Fin.natAdd r k) (by simp), fun hv p hp ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : Fin q, Fin.natAdd r k = p :=
    ⟨⟨p.val - r, by omega⟩, Fin.ext (by simp; omega)⟩
  exact congrFun hv k

end GLAction
section UnitaryHomogeneous
variable {𝕜 : Type*} [RCLike 𝕜] {r m N : ℕ}
/-- Over `ℝ` or `ℂ`, the orthonormal Stiefel span map `f ↦ frameSpan f.toFullRankFrame` is an
open quotient map onto `TauCeti.finiteGrassmannian 𝕜 r N`. -/
theorem isOpenQuotientMap_frameSpan_toFullRankFrame :
    IsOpenQuotientMap fun f : finiteOrthonormalFrame 𝕜 r N ↦ frameSpan f.toFullRankFrame := by
  convert (unitaryOrbitHomeomorph 𝕜 r N).isOpenQuotientMap.comp
    (MulAction.isOpenQuotientMap_quotientMk (Γ := Matrix.unitaryGroup (Fin r) 𝕜)
      (T := finiteOrthonormalFrame 𝕜 r N)) using 1
  exact funext fun f ↦ (unitaryOrbitHomeomorph_mk f).symm

/-- Over `ℝ` or `ℂ`, `f ↦ frameSpan f.toFullRankFrame` on orthonormal frames is a closed map. -/
theorem isClosedMap_frameSpan_toFullRankFrame :
    IsClosedMap fun f : finiteOrthonormalFrame 𝕜 r N ↦ frameSpan f.toFullRankFrame :=
  isQuotientMap_frameSpan_toFullRankFrame.continuous.isClosedMap

/-- Left `MulAction` of `Matrix.unitaryGroup (Fin N) 𝕜` on `TauCeti.finiteGrassmannian 𝕜 r N`
via `Unitary.toUnits`. -/
noncomputable instance instMulActionUnitaryGroup :
    MulAction (Matrix.unitaryGroup (Fin N) 𝕜) (finiteGrassmannian 𝕜 r N) :=
  MulAction.compHom _ Unitary.toUnits

/-- Scalar multiplication of `Matrix.unitaryGroup (Fin N) 𝕜` acts through `Unitary.toUnits`. -/
theorem unitaryGroup_smul_def (A : Matrix.unitaryGroup (Fin N) 𝕜)
    (V : finiteGrassmannian 𝕜 r N) : A • V = Unitary.toUnits A • V := rfl

/-- Underlying coordinate submodule of `A • V` for `A : Matrix.unitaryGroup (Fin N) 𝕜`. -/
@[simp, grind =] theorem coe_unitaryGroup_smul (A : Matrix.unitaryGroup (Fin N) 𝕜)
    (V : finiteGrassmannian 𝕜 r N) :
    (A • V).val = V.val.map (Matrix.mulVecLin (A : Matrix (Fin N) (Fin N) 𝕜)) :=
  coe_gl_smul (Unitary.toUnits A) V

/-- `frameSpan` intertwines `finiteOrthonormalFrame.unitaryMap` with the left unitary action. -/
@[grind =] theorem frameSpan_toFullRankFrame_unitaryMap (A : Matrix.unitaryGroup (Fin N) 𝕜)
    (f : finiteOrthonormalFrame 𝕜 r N) :
    frameSpan (finiteOrthonormalFrame.unitaryMap A f).toFullRankFrame =
      A • frameSpan f.toFullRankFrame := by
  rw [finiteFullRankFrame.toFullRankFrame_unitaryMap, frameSpan_glMap, unitaryGroup_smul_def]

/-- Left `MulAction` of `Matrix.specialUnitaryGroup (Fin N) 𝕜` on
`TauCeti.finiteGrassmannian 𝕜 r N` via inclusion into `Matrix.unitaryGroup (Fin N) 𝕜`. -/
noncomputable instance instMulActionSpecialUnitaryGroup :
    MulAction (Matrix.specialUnitaryGroup (Fin N) 𝕜) (finiteGrassmannian 𝕜 r N) :=
  MulAction.compHom _ (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup)

/-- Scalar multiplication of `Matrix.specialUnitaryGroup (Fin N) 𝕜` acts via inclusion into
`Matrix.unitaryGroup (Fin N) 𝕜`. -/
theorem specialUnitaryGroup_smul_def (A : Matrix.specialUnitaryGroup (Fin N) 𝕜)
    (V : finiteGrassmannian 𝕜 r N) :
    A • V = Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup A • V := rfl

/-- Underlying coordinate submodule of `A • V` for `A : Matrix.specialUnitaryGroup (Fin N) 𝕜`. -/
@[simp, grind =] theorem coe_specialUnitaryGroup_smul (A : Matrix.specialUnitaryGroup (Fin N) 𝕜)
    (V : finiteGrassmannian 𝕜 r N) :
    (A • V).val = V.val.map (Matrix.mulVecLin (A : Matrix (Fin N) (Fin N) 𝕜)) :=
  coe_unitaryGroup_smul (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup A) V

/-- Joint continuity of `Matrix.unitaryGroup (Fin N) 𝕜` acting on
`TauCeti.finiteGrassmannian 𝕜 r N`. -/
instance instContinuousSMulUnitaryGroup :
    ContinuousSMul (Matrix.unitaryGroup (Fin N) 𝕜) (finiteGrassmannian 𝕜 r N) where
  continuous_smul := by
    have hq : IsOpenQuotientMap
        (Prod.map (id : Matrix.unitaryGroup (Fin N) 𝕜 → Matrix.unitaryGroup (Fin N) 𝕜)
          (fun f : finiteOrthonormalFrame 𝕜 r N ↦ frameSpan f.toFullRankFrame)) :=
      IsOpenQuotientMap.id.prodMap isOpenQuotientMap_frameSpan_toFullRankFrame
    rw [← hq.continuous_comp_iff]
    exact ((continuous_frameSpan.comp finiteOrthonormalFrame.continuous_toFullRankFrame).comp
      finiteOrthonormalFrame.continuous_unitaryMap).congr
      fun p ↦ frameSpan_toFullRankFrame_unitaryMap p.1 p.2

/-- Joint continuity of `Matrix.specialUnitaryGroup (Fin N) 𝕜` acting on
`TauCeti.finiteGrassmannian 𝕜 r N`. -/
instance instContinuousSMulSpecialUnitaryGroup :
    ContinuousSMul (Matrix.specialUnitaryGroup (Fin N) 𝕜) (finiteGrassmannian 𝕜 r N) where
  continuous_smul := by
    have hinc : Continuous
        (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup :
          Matrix.specialUnitaryGroup (Fin N) 𝕜 → Matrix.unitaryGroup (Fin N) 𝕜) :=
      continuous_subtypeVal.subtype_mk _
    exact (continuous_smul (M := Matrix.unitaryGroup (Fin N) 𝕜)
      (X := finiteGrassmannian 𝕜 r N)).comp ((hinc.comp continuous_fst).prodMk continuous_snd)

/-- The span of the standard orthonormal frame `finiteOrthonormalFrame.standard 𝕜 h` is
`basePlane 𝕜 h`. -/
@[simp, grind =] theorem frameSpan_standard (h : r ≤ N) :
    frameSpan (finiteOrthonormalFrame.standard 𝕜 h).toFullRankFrame = basePlane 𝕜 h := by
  apply Subtype.ext; simp [coe_basePlane]

/-- For `r ≤ N`, the orbit map of `Matrix.unitaryGroup (Fin N) 𝕜` at `basePlane 𝕜 h` is
surjective onto `TauCeti.finiteGrassmannian 𝕜 r N`. -/
theorem unitaryGroup_smul_basePlane_surjective (h : r ≤ N) :
    Function.Surjective fun A : Matrix.unitaryGroup (Fin N) 𝕜 ↦ A • basePlane 𝕜 h := by
  intro V
  obtain ⟨f, hf⟩ := frameSpan_toFullRankFrame_surjective V
  obtain ⟨A, hA⟩ := finiteOrthonormalFrame.unitaryMap_standard_surjective h f
  have hAf : finiteOrthonormalFrame.unitaryMap A (finiteOrthonormalFrame.standard 𝕜 h) = f := hA
  refine ⟨A, ?_⟩
  calc A • basePlane 𝕜 h
      = A • frameSpan (finiteOrthonormalFrame.standard 𝕜 h).toFullRankFrame := by
        rw [frameSpan_standard]
    _ = frameSpan (finiteOrthonormalFrame.unitaryMap A
          (finiteOrthonormalFrame.standard 𝕜 h)).toFullRankFrame :=
        (frameSpan_toFullRankFrame_unitaryMap A _).symm
    _ = frameSpan f.toFullRankFrame := by rw [hAf]
    _ = V := hf

/-- Unconditional pretransitivity of `Matrix.unitaryGroup (Fin N) 𝕜` on
`TauCeti.finiteGrassmannian 𝕜 r N`. -/
instance instIsPretransitiveUnitaryGroup :
    MulAction.IsPretransitive (Matrix.unitaryGroup (Fin N) 𝕜) (finiteGrassmannian 𝕜 r N) := by
  by_cases h : r ≤ N
  · exact .of_orbit (unitaryGroup_smul_basePlane_surjective h)
  · have : IsEmpty (finiteGrassmannian 𝕜 r N) := isEmpty_of_lt (Nat.lt_of_not_ge h)
    exact ⟨fun V ↦ isEmptyElim V⟩

/-- For `r ≤ N`, the orbit map of `Matrix.specialUnitaryGroup (Fin N) 𝕜` at `basePlane 𝕜 h`
is surjective onto `TauCeti.finiteGrassmannian 𝕜 r N`. -/
theorem specialUnitaryGroup_smul_basePlane_surjective (h : r ≤ N) :
    Function.Surjective
      fun A : Matrix.specialUnitaryGroup (Fin N) 𝕜 ↦ A • basePlane 𝕜 h := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · intro V; exact ⟨1, Subsingleton.elim _ _⟩
  · intro V
    obtain ⟨A, rfl⟩ := unitaryGroup_smul_basePlane_surjective h V
    let j : Fin N := ⟨N - 1, by omega⟩
    have hdetA : A.val.det ∈ unitary 𝕜 := det_of_mem_unitary A.property
    let c : unitary 𝕜 := ⟨A.val.det, hdetA⟩⁻¹
    let D : Matrix.unitaryGroup (Fin N) 𝕜 :=
      ⟨diagonal (Function.update 1 j (c : 𝕜)), diagonal_mem_unitary.2 <| by
        rw [Unitary.mem_iff]
        constructor <;> ext k <;> rcases eq_or_ne k j with rfl | hk
        · simpa using (Unitary.mem_iff.1 c.property).1
        · simp [hk]
        · simpa using (Unitary.mem_iff.1 c.property).2
        · simp [hk]⟩
    have hDframe : finiteOrthonormalFrame.unitaryMap D (finiteOrthonormalFrame.standard 𝕜 h) =
        finiteOrthonormalFrame.standard 𝕜 h := Subtype.ext <| funext fun i ↦ by
      have hij : Fin.castLE h i ≠ j := fun hij ↦ by
        have := congrArg Fin.val hij; simp only [Fin.val_castLE, j] at this; omega
      simp [D, hij]
    have hDplane : D • basePlane 𝕜 h = basePlane 𝕜 h := by
      rw [← frameSpan_standard h, ← frameSpan_toFullRankFrame_unitaryMap, hDframe]
    have hmul : A.val.det * (c : 𝕜) = 1 :=
      congrArg Subtype.val (mul_inv_cancel (⟨A.val.det, hdetA⟩ : unitary 𝕜))
    have hdet :
        ((A * D : Matrix.unitaryGroup (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜).det = 1 := by
      simpa [D, det_diagonal, Finset.prod_update_of_mem] using hmul
    refine ⟨⟨(A * D).val, mem_specialUnitaryGroup_iff.2 ⟨(A * D).property, hdet⟩⟩, ?_⟩
    change (A * D) • basePlane 𝕜 h = A • basePlane 𝕜 h; rw [mul_smul, hDplane]

/-- Unconditional pretransitivity of `Matrix.specialUnitaryGroup (Fin N) 𝕜` on
`TauCeti.finiteGrassmannian 𝕜 r N`. -/
instance instIsPretransitiveSpecialUnitaryGroup :
    MulAction.IsPretransitive (Matrix.specialUnitaryGroup (Fin N) 𝕜)
      (finiteGrassmannian 𝕜 r N) := by
  by_cases h : r ≤ N
  · exact .of_orbit (specialUnitaryGroup_smul_basePlane_surjective h)
  · have : IsEmpty (finiteGrassmannian 𝕜 r N) := isEmpty_of_lt (Nat.lt_of_not_ge h)
    exact ⟨fun V ↦ isEmptyElim V⟩

variable (𝕜) in
/-- Stabilizer subgroup $H_{r, N} = \mathrm{Stab}_{U(N)}(E_{r, N})$ of `basePlane 𝕜 h`. -/
noncomputable def unitaryPlaneStabilizer (h : r ≤ N) :
    Subgroup (Matrix.unitaryGroup (Fin N) 𝕜) :=
  MulAction.stabilizer (Matrix.unitaryGroup (Fin N) 𝕜) (basePlane 𝕜 h)

/-- Membership characterization for `unitaryPlaneStabilizer 𝕜 h`. -/
@[simp, grind =] theorem mem_unitaryPlaneStabilizer_iff {h : r ≤ N}
    {A : Matrix.unitaryGroup (Fin N) 𝕜} :
    A ∈ unitaryPlaneStabilizer 𝕜 h ↔ A • basePlane 𝕜 h = basePlane 𝕜 h := Iff.rfl

variable (𝕜) in
/-- Stabilizer subgroup $SH_{r, N} = \mathrm{Stab}_{SU(N)}(E_{r, N})$ of `basePlane 𝕜 h`. -/
noncomputable def specialUnitaryPlaneStabilizer (h : r ≤ N) :
    Subgroup (Matrix.specialUnitaryGroup (Fin N) 𝕜) :=
  MulAction.stabilizer (Matrix.specialUnitaryGroup (Fin N) 𝕜) (basePlane 𝕜 h)

/-- Membership characterization for `specialUnitaryPlaneStabilizer 𝕜 h`. -/
@[simp, grind =] theorem mem_specialUnitaryPlaneStabilizer_iff {h : r ≤ N}
    {A : Matrix.specialUnitaryGroup (Fin N) 𝕜} :
    A ∈ specialUnitaryPlaneStabilizer 𝕜 h ↔
      A • basePlane 𝕜 h = basePlane 𝕜 h := Iff.rfl

variable (𝕜) in
/-- Equivariant homogeneous quotient homeomorphism
$U(N) / H_{r, N} \xrightarrow{\sim} \mathrm{Gr}_r(\mathbb{K}^N)$ for $r \le N$. -/
noncomputable def unitaryPlaneQuotientHomeomorph (h : r ≤ N) :
    Matrix.unitaryGroup (Fin N) 𝕜 ⧸ unitaryPlaneStabilizer 𝕜 h ≃ₜ
      finiteGrassmannian 𝕜 r N :=
  quotientStabilizerHomeomorph (Matrix.unitaryGroup (Fin N) 𝕜) (basePlane 𝕜 h)
    (continuous_smul.comp (continuous_id.prodMk continuous_const))

/-- Evaluation of `unitaryPlaneQuotientHomeomorph 𝕜 h` on a coset `QuotientGroup.mk A`. -/
@[simp, grind =] theorem unitaryPlaneQuotientHomeomorph_mk (h : r ≤ N)
    (A : Matrix.unitaryGroup (Fin N) 𝕜) :
    unitaryPlaneQuotientHomeomorph 𝕜 h (QuotientGroup.mk A) = A • basePlane 𝕜 h :=
  quotientStabilizerHomeomorph_mk (Matrix.unitaryGroup (Fin N) 𝕜) (basePlane 𝕜 h) _ A

/-- `U(N)`-equivariance of `unitaryPlaneQuotientHomeomorph 𝕜 h`. -/
@[simp, grind =] theorem unitaryPlaneQuotientHomeomorph_smul (h : r ≤ N)
    (A : Matrix.unitaryGroup (Fin N) 𝕜)
    (q : Matrix.unitaryGroup (Fin N) 𝕜 ⧸ unitaryPlaneStabilizer 𝕜 h) :
    unitaryPlaneQuotientHomeomorph 𝕜 h (A • q) =
      A • unitaryPlaneQuotientHomeomorph 𝕜 h q :=
  quotientStabilizerHomeomorph_smul (Matrix.unitaryGroup (Fin N) 𝕜) (basePlane 𝕜 h) _ A q

variable (𝕜) in
/-- Equivariant homogeneous quotient homeomorphism
$SU(N) / SH_{r, N} \xrightarrow{\sim} \mathrm{Gr}_r(\mathbb{K}^N)$ for $r \le N$. -/
noncomputable def specialUnitaryPlaneQuotientHomeomorph (h : r ≤ N) :
    Matrix.specialUnitaryGroup (Fin N) 𝕜 ⧸ specialUnitaryPlaneStabilizer 𝕜 h ≃ₜ
      finiteGrassmannian 𝕜 r N :=
  quotientStabilizerHomeomorph (Matrix.specialUnitaryGroup (Fin N) 𝕜) (basePlane 𝕜 h)
    (continuous_smul.comp (continuous_id.prodMk continuous_const))

/-- Evaluation of `specialUnitaryPlaneQuotientHomeomorph 𝕜 h` on a coset `QuotientGroup.mk A`. -/
@[simp, grind =] theorem specialUnitaryPlaneQuotientHomeomorph_mk (h : r ≤ N)
    (A : Matrix.specialUnitaryGroup (Fin N) 𝕜) :
    specialUnitaryPlaneQuotientHomeomorph 𝕜 h (QuotientGroup.mk A) = A • basePlane 𝕜 h :=
  quotientStabilizerHomeomorph_mk (Matrix.specialUnitaryGroup (Fin N) 𝕜) (basePlane 𝕜 h) _ A

/-- `SU(N)`-equivariance of `specialUnitaryPlaneQuotientHomeomorph 𝕜 h`. -/
@[simp, grind =] theorem specialUnitaryPlaneQuotientHomeomorph_smul (h : r ≤ N)
    (A : Matrix.specialUnitaryGroup (Fin N) 𝕜)
    (q : Matrix.specialUnitaryGroup (Fin N) 𝕜 ⧸ specialUnitaryPlaneStabilizer 𝕜 h) :
    specialUnitaryPlaneQuotientHomeomorph 𝕜 h (A • q) =
      A • specialUnitaryPlaneQuotientHomeomorph 𝕜 h q :=
  quotientStabilizerHomeomorph_smul
    (Matrix.specialUnitaryGroup (Fin N) 𝕜) (basePlane 𝕜 h) _ A q

variable (𝕜 r m) in
/-- The stabilizer in `U(r + m)` of `basePlane 𝕜` equals the range of
`Matrix.UnitaryGroup.blockSumFin 𝕜 r m`. -/
theorem range_blockSumFin_eq_unitaryPlaneStabilizer :
    (Matrix.UnitaryGroup.blockSumFin 𝕜 r m).range =
      unitaryPlaneStabilizer 𝕜 (Nat.le_add_right r m) := by
  have hcast : ∀ i : Fin r, Fin.castLE (Nat.le_add_right r m) i = Fin.castAdd m i := fun _ ↦ rfl
  have hoff : ∀ A : Matrix.unitaryGroup (Fin (r + m)) 𝕜,
      A ∈ unitaryPlaneStabilizer 𝕜 (Nat.le_add_right r m) →
      ∀ (k : Fin m) (j : Fin r),
        (A : Matrix (Fin (r + m)) (Fin (r + m)) 𝕜) (Fin.natAdd r k) (Fin.castAdd m j) = 0 := by
    intro A hA k j
    have hmem : (A : Matrix (Fin (r + m)) (Fin (r + m)) 𝕜) *ᵥ
        (Pi.single (Fin.castLE (Nat.le_add_right r m) j) 1 : Fin (r + m) → 𝕜) ∈
        (basePlane 𝕜 (Nat.le_add_right r m)).val := by
      have hj : (Pi.single (Fin.castLE (Nat.le_add_right r m) j) 1 : Fin (r + m) → 𝕜) ∈
          (basePlane 𝕜 (Nat.le_add_right r m)).val := by
        rw [coe_basePlane]; exact Submodule.subset_span ⟨j, rfl⟩
      have heq : (A • basePlane 𝕜 (Nat.le_add_right r m)).val =
          (basePlane 𝕜 (Nat.le_add_right r m)).val := congrArg Subtype.val hA
      rw [← heq, coe_unitaryGroup_smul]; exact ⟨_, hj, rfl⟩
    have hv := (mem_basePlane_iff (Nat.le_add_right r m) _).1 hmem (Fin.natAdd r k) (by simp)
    simpa [hcast, Matrix.mulVec_single_one] using hv
  ext A; constructor
  · rintro ⟨⟨B, C⟩, rfl⟩; rw [mem_unitaryPlaneStabilizer_iff]; refine Subtype.ext ?_
    apply Submodule.eq_of_le_of_finrank_eq
    · conv_lhs => rw [coe_unitaryGroup_smul, coe_basePlane]
      rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      change _ ∈ (basePlane 𝕜 (Nat.le_add_right r m)).val; rw [mem_basePlane_iff]; intro p hp
      obtain ⟨k, rfl⟩ : ∃ k : Fin m, Fin.natAdd r k = p :=
        ⟨⟨p.val - r, by omega⟩, Fin.ext (by simp; omega)⟩
      simp [hcast]
    · exact ((Matrix.UnitaryGroup.blockSumFin 𝕜 r m (B, C)) •
        basePlane 𝕜 (Nat.le_add_right r m)).property.trans
        (basePlane 𝕜 (Nat.le_add_right r m)).property.symm
  · intro hA
    have h21 : ∀ (k : Fin m) (j : Fin r), A.val (Fin.natAdd r k) (Fin.castAdd m j) = 0 := hoff A hA
    have h12 : ∀ (j : Fin r) (k : Fin m), A.val (Fin.castAdd m j) (Fin.natAdd r k) = 0 := by
      intro j k; have hinv := hoff A⁻¹ (Subgroup.inv_mem _ hA) k j
      have hstar : ((A⁻¹ : Matrix.unitaryGroup (Fin (r + m)) 𝕜) :
          Matrix (Fin (r + m)) (Fin (r + m)) 𝕜) = star A.val := rfl
      rwa [hstar, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_eq_zero] at hinv
    let B : Matrix (Fin r) (Fin r) 𝕜 := fun i j ↦ A.val (Fin.castAdd m i) (Fin.castAdd m j)
    let C : Matrix (Fin m) (Fin m) 𝕜 := fun k l ↦ A.val (Fin.natAdd r k) (Fin.natAdd r l)
    have hABC : A.val = reindex finSumFinEquiv finSumFinEquiv (fromBlocks B 0 0 C) := by
      ext p q
      refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) p <;>
        refine Fin.addCases (fun j ↦ ?_) (fun l ↦ ?_) q
      · simp only [reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd]; rfl
      · simpa using h12 i l
      · simpa using h21 k j
      · simp only [reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_natAdd]; rfl
    obtain ⟨hB, hC⟩ := (Matrix.reindex_fromBlocks_zero_zero_mem_unitary_iff finSumFinEquiv).1
      (hABC ▸ A.property)
    refine ⟨(⟨B, hB⟩, ⟨C, hC⟩), Subtype.ext ?_⟩
    rw [Matrix.UnitaryGroup.coe_blockSumFin]; exact hABC.symm

variable (𝕜 r m) in
/-- Group isomorphism $U(r) \times U(m) \xrightarrow{\sim} H_{r, r+m}$ identifying `U(r) × U(m)`
with the stabilizer of `basePlane 𝕜` in `U(r + m)`. -/
noncomputable def unitaryPlaneStabilizerMulEquiv :
    Matrix.unitaryGroup (Fin r) 𝕜 × Matrix.unitaryGroup (Fin m) 𝕜 ≃*
      unitaryPlaneStabilizer 𝕜 (Nat.le_add_right r m) :=
  (MulEquiv.ofBijective (Matrix.UnitaryGroup.blockSumFin 𝕜 r m).rangeRestrict
    ⟨fun _ _ h ↦ Matrix.UnitaryGroup.blockSumFin_injective (congrArg Subtype.val h),
      (Matrix.UnitaryGroup.blockSumFin 𝕜 r m).rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr (range_blockSumFin_eq_unitaryPlaneStabilizer 𝕜 r m))

/-- Coercing `unitaryPlaneStabilizerMulEquiv 𝕜 r m p` to `U(r + m)` gives `blockSumFin 𝕜 r m p`. -/
@[simp, grind =] theorem coe_unitaryPlaneStabilizerMulEquiv_apply
    (p : Matrix.unitaryGroup (Fin r) 𝕜 × Matrix.unitaryGroup (Fin m) 𝕜) :
    (unitaryPlaneStabilizerMulEquiv 𝕜 r m p : Matrix.unitaryGroup (Fin (r + m)) 𝕜) =
      Matrix.UnitaryGroup.blockSumFin 𝕜 r m p := (rfl)

variable (𝕜 r m) in
/-- Homeomorphism $U(r) \times U(m) \xrightarrow{\sim} H_{r, r+m}$ underlying
`unitaryPlaneStabilizerMulEquiv`. -/
noncomputable def unitaryPlaneStabilizerHomeomorph :
    Matrix.unitaryGroup (Fin r) 𝕜 × Matrix.unitaryGroup (Fin m) 𝕜 ≃ₜ
      unitaryPlaneStabilizer 𝕜 (Nat.le_add_right r m) :=
  (Continuous.subtype_mk Matrix.UnitaryGroup.continuous_blockSumFin _).homeoOfEquivCompactToT2
    (f := (unitaryPlaneStabilizerMulEquiv 𝕜 r m).toEquiv)

/-- The underlying equivalence of `unitaryPlaneStabilizerHomeomorph 𝕜 r m` agrees with
`unitaryPlaneStabilizerMulEquiv 𝕜 r m`. -/
@[simp, grind =] theorem toEquiv_unitaryPlaneStabilizerHomeomorph :
    (unitaryPlaneStabilizerHomeomorph 𝕜 r m).toEquiv =
      (unitaryPlaneStabilizerMulEquiv 𝕜 r m).toEquiv :=
  Continuous.toEquiv_homeoOfEquivCompactToT2 _

/-- Coercing `unitaryPlaneStabilizerHomeomorph 𝕜 r m p` to `U(r + m)` gives `blockSumFin 𝕜 r m p`.
-/
@[simp, grind =] theorem coe_unitaryPlaneStabilizerHomeomorph_apply
    (p : Matrix.unitaryGroup (Fin r) 𝕜 × Matrix.unitaryGroup (Fin m) 𝕜) :
    (unitaryPlaneStabilizerHomeomorph 𝕜 r m p : Matrix.unitaryGroup (Fin (r + m)) 𝕜) =
      Matrix.UnitaryGroup.blockSumFin 𝕜 r m p := (rfl)

/-- `unitaryPlaneStabilizerHomeomorph 𝕜 r m` is multiplicative. -/
@[simp, grind =] theorem unitaryPlaneStabilizerHomeomorph_mul
    (p q : Matrix.unitaryGroup (Fin r) 𝕜 × Matrix.unitaryGroup (Fin m) 𝕜) :
    unitaryPlaneStabilizerHomeomorph 𝕜 r m (p * q) =
      unitaryPlaneStabilizerHomeomorph 𝕜 r m p * unitaryPlaneStabilizerHomeomorph 𝕜 r m q :=
  (unitaryPlaneStabilizerMulEquiv 𝕜 r m).map_mul p q

end UnitaryHomogeneous
end finiteGrassmannian
end TauCeti
