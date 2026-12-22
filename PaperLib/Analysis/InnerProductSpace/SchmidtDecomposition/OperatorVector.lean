module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Order

/-!
# Operator-Vector Correspondence, Maximally Entangled States, and Reduced Density Matrices

Euclidean tensor-product and Frobenius operator-vector infrastructure for finite-dimensional
bipartite complex inner product spaces:

1. **Middle-factor tensor swap and Euclidean flattening** (
 ):
   - `InnerProductSpace.tensorSwapMid`: the canonical linear isometric equivalence
     `(H₁ ⊗[ℂ] K₁) ⊗[ℂ] (H₂ ⊗[ℂ] K₂) ≃ₗᵢ[ℂ] (H₁ ⊗[ℂ] H₂) ⊗[ℂ] (K₁ ⊗[ℂ] K₂)` rearranging
     fourfold tensor products and commuting naturally with `TensorProduct.mapL` and
     `TensorProduct.mapIsometry`.
   - `InnerProductSpace.tensorEuclideanEquiv`: the canonical linear isometric equivalence
     `EuclideanSpace ℂ (Fin d₁) ⊗[ℂ] EuclideanSpace ℂ (Fin d₂) ≃ₗᵢ[ℂ]
     EuclideanSpace ℂ (Fin (d₁ * d₂))`.
2. **Operator-vector correspondence** (
 ):
   - `InnerProductSpace.opVec`: the Frobenius-to-Hilbert-tensor linear isometric equivalence
     `Matrix (Fin dA) (Fin dB) ℂ ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)`
     sending `M` to `∑ i, ∑ j, M i j • (eᵢ ⊗ₜ eⱼ)`, preserving the Hilbert-Schmidt inner product
     `⟪opVec X, opVec Y⟫ = tr(Xᴴ Y)` (`InnerProductSpace.inner_opVec`) and intertwining tensor
     operators `(X ⊗ Y) opVec(D) = opVec(X D Yᵀ)` (`InnerProductSpace.tensor_opVec`).
3. **Maximally entangled states**:
   - `InnerProductSpace.maxEntangledState`: the canonical vector `d⁻¹/² ∑ i, eᵢ ⊗ₜ eᵢ` in
     `EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin d)`, which has unit norm for `0 < d`
     (`InnerProductSpace.norm_maxEntangledState`) and satisfies the trace-pairing identity
     `⟪maxEntangledState d, (X ⊗ Y) maxEntangledState d⟫ = d⁻¹ tr(X Yᵀ)`
     (`InnerProductSpace.inner_maxEntangledState_tensor`).
4. **Reduced density matrices and two-qubit Bell witness** (
  ):
   - `InnerProductSpace.reducedDensityLeft`, `InnerProductSpace.reducedDensityRight`: positive
     semidefinite marginals `D Dᴴ` and `Dᵀ conj(D)` of `D = opVec⁻¹(ψ)`, with trace equal to
     `‖ψ‖²` and weighted trace identities recovering `‖(X ⊗ 1) ψ‖²` and `‖(1 ⊗ Y) ψ‖²`.
   - `InnerProductSpace.reducedDensityLeft_maxEntangledState`,
     `InnerProductSpace.reducedDensityRight_maxEntangledState`,
     `InnerProductSpace.maxEntangledState_two_ne_tmul`: maximally mixed `(1 / d) • 1` marginals of
     `maxEntangledState d`, and non-separability of the two-qubit Bell state `maxEntangledState 2`.

## Main declarations

* `InnerProductSpace.tensorSwapMid`, `InnerProductSpace.tensorSwapMid_tmul`,
  `InnerProductSpace.tensorSwapMid_symm_tmul`, `InnerProductSpace.tensorSwapMid_mapL`,
  `InnerProductSpace.tensorSwapMid_mapIsometry`, `InnerProductSpace.tensorEuclideanEquiv`,
  `InnerProductSpace.tensorEuclideanEquiv_basisFun_tmul`,
  `InnerProductSpace.tensorEuclideanEquiv_single_tmul`.
* `InnerProductSpace.opVec`, `InnerProductSpace.opVec_apply`, `InnerProductSpace.opVec_symm_apply`,
  `InnerProductSpace.inner_opVec`, `InnerProductSpace.inner_opVec_symm`,
  `InnerProductSpace.opVec_single`, `InnerProductSpace.opVec_symm_tmul`,
  `InnerProductSpace.opVec_vecMulVec`, `InnerProductSpace.tensor_opVec`,
  `InnerProductSpace.tensorL_opVec`, `InnerProductSpace.tensorL_apply_eq_opVec`.
* `InnerProductSpace.maxEntangledState`, `InnerProductSpace.maxEntangledState_eq_opVec`,
  `InnerProductSpace.opVec_symm_maxEntangledState`, `InnerProductSpace.norm_maxEntangledState`,
  `InnerProductSpace.tensor_apply_maxEntangledState`,
  `InnerProductSpace.tensorL_apply_maxEntangledState`,
  `InnerProductSpace.inner_maxEntangledState_tensor`,
  `InnerProductSpace.inner_maxEntangledState_tensorL`.
* `InnerProductSpace.reducedDensityLeft`, `InnerProductSpace.reducedDensityRight`,
  `InnerProductSpace.posSemidef_reducedDensityLeft`,
  `InnerProductSpace.posSemidef_reducedDensityRight`,
  `InnerProductSpace.trace_reducedDensityLeft`, `InnerProductSpace.re_trace_reducedDensityLeft`,
  `InnerProductSpace.trace_reducedDensityRight`, `InnerProductSpace.re_trace_reducedDensityRight`,
  `InnerProductSpace.trace_mul_reducedDensityLeft`,
  `InnerProductSpace.re_trace_conjTranspose_mul_self_mul_reducedDensityLeft`,
  `InnerProductSpace.trace_mul_reducedDensityRight`,
  `InnerProductSpace.re_trace_conjTranspose_mul_self_mul_reducedDensityRight`,
  `InnerProductSpace.reducedDensityLeft_maxEntangledState`,
  `InnerProductSpace.reducedDensityRight_maxEntangledState`,
  `InnerProductSpace.maxEntangledState_two_ne_tmul`.

## References

* Laura Mančinska, Jitendra Prakash, Christopher Schafhauser, *Constant-sized robust self-tests
  for states and measurements of unbounded dimension*, arXiv:2103.01729 (2021) (source licensed
  under CC BY 4.0).
-/

public noncomputable section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius
  TensorProduct

namespace InnerProductSpace

section TensorRearrangement

variable (H₁ K₁ H₂ K₂ : Type*)
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]

/-- Canonical linear isometric equivalence swapping the middle two factors of a fourfold tensor
product: `(H₁ ⊗[ℂ] K₁) ⊗[ℂ] (H₂ ⊗[ℂ] K₂) ≃ₗᵢ[ℂ] (H₁ ⊗[ℂ] H₂) ⊗[ℂ] (K₁ ⊗[ℂ] K₂)`. -/
def tensorSwapMid :
    (H₁ ⊗[ℂ] K₁) ⊗[ℂ] (H₂ ⊗[ℂ] K₂) ≃ₗᵢ[ℂ] (H₁ ⊗[ℂ] H₂) ⊗[ℂ] (K₁ ⊗[ℂ] K₂) :=
  (((TensorProduct.assocIsometry ℂ (H₁ ⊗[ℂ] K₁) H₂ K₂).symm.trans
    ((TensorProduct.assocIsometry ℂ H₁ K₁ H₂).rTensor K₂)).trans
    (((TensorProduct.commIsometry ℂ K₁ H₂).lTensor H₁).rTensor K₂)).trans
    (((TensorProduct.assocIsometry ℂ H₁ H₂ K₁).symm.rTensor K₂).trans
    (TensorProduct.assocIsometry ℂ (H₁ ⊗[ℂ] H₂) K₁ K₂))

/-- Definitional unfolding of `tensorSwapMid` as a composite of associators and the middle
commutator isometry. -/
theorem tensorSwapMid_def :
    tensorSwapMid H₁ K₁ H₂ K₂ =
      ((((TensorProduct.assocIsometry ℂ (H₁ ⊗[ℂ] K₁) H₂ K₂).symm.trans
        ((TensorProduct.assocIsometry ℂ H₁ K₁ H₂).rTensor K₂)).trans
        (((TensorProduct.commIsometry ℂ K₁ H₂).lTensor H₁).rTensor K₂)).trans
        (((TensorProduct.assocIsometry ℂ H₁ H₂ K₁).symm.rTensor K₂).trans
        (TensorProduct.assocIsometry ℂ (H₁ ⊗[ℂ] H₂) K₁ K₂))) := by
  rfl

/-- Action of `tensorSwapMid` on pure tensors. -/
@[simp]
theorem tensorSwapMid_tmul (h₁ : H₁) (k₁ : K₁) (h₂ : H₂) (k₂ : K₂) :
    tensorSwapMid H₁ K₁ H₂ K₂ ((h₁ ⊗ₜ[ℂ] k₁) ⊗ₜ[ℂ] (h₂ ⊗ₜ[ℂ] k₂)) =
      (h₁ ⊗ₜ[ℂ] h₂) ⊗ₜ[ℂ] (k₁ ⊗ₜ[ℂ] k₂) := by
  simp [tensorSwapMid]

/-- Action of `(tensorSwapMid ...).symm` on pure tensors. -/
@[simp]
theorem tensorSwapMid_symm_tmul (h₁ : H₁) (h₂ : H₂) (k₁ : K₁) (k₂ : K₂) :
    (tensorSwapMid H₁ K₁ H₂ K₂).symm ((h₁ ⊗ₜ[ℂ] h₂) ⊗ₜ[ℂ] (k₁ ⊗ₜ[ℂ] k₂)) =
      (h₁ ⊗ₜ[ℂ] k₁) ⊗ₜ[ℂ] (h₂ ⊗ₜ[ℂ] k₂) := by
  apply (tensorSwapMid H₁ K₁ H₂ K₂).injective
  rw [LinearIsometryEquiv.apply_symm_apply, tensorSwapMid_tmul]

variable {H₁ K₁ H₂ K₂}

/-- Naturality of `tensorSwapMid` with respect to fourfold tensor products of continuous linear
maps. -/
theorem tensorSwapMid_mapL
    {H₁' K₁' H₂' K₂' : Type*}
    [NormedAddCommGroup H₁'] [InnerProductSpace ℂ H₁']
    [NormedAddCommGroup K₁'] [InnerProductSpace ℂ K₁']
    [NormedAddCommGroup H₂'] [InnerProductSpace ℂ H₂']
    [NormedAddCommGroup K₂'] [InnerProductSpace ℂ K₂']
    (f₁ : H₁ →L[ℂ] H₁') (g₁ : K₁ →L[ℂ] K₁')
    (f₂ : H₂ →L[ℂ] H₂') (g₂ : K₂ →L[ℂ] K₂')
    (x : (H₁ ⊗[ℂ] K₁) ⊗[ℂ] (H₂ ⊗[ℂ] K₂)) :
    tensorSwapMid H₁' K₁' H₂' K₂'
        (TensorProduct.mapL (TensorProduct.mapL f₁ g₁) (TensorProduct.mapL f₂ g₂) x) =
      TensorProduct.mapL (TensorProduct.mapL f₁ f₂) (TensorProduct.mapL g₁ g₂)
        (tensorSwapMid H₁ K₁ H₂ K₂ x) := by
  induction x with
  | tmul a b =>
    induction a with
    | tmul h₁ k₁ =>
      induction b with
      | tmul h₂ k₂ =>
        simp only [TensorProduct.mapL_tmul, tensorSwapMid_tmul]
      | add b₁ b₂ hb₁ hb₂ =>
        simp only [TensorProduct.tmul_add, map_add, hb₁, hb₂]
    | add a₁ a₂ ha₁ ha₂ =>
      simp only [TensorProduct.add_tmul, map_add, ha₁, ha₂]
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, hx₁, hx₂]

/-- Naturality of `tensorSwapMid` with respect to fourfold tensor products of linear
isometries. -/
theorem tensorSwapMid_mapIsometry
    {H₁' K₁' H₂' K₂' : Type*}
    [NormedAddCommGroup H₁'] [InnerProductSpace ℂ H₁']
    [NormedAddCommGroup K₁'] [InnerProductSpace ℂ K₁']
    [NormedAddCommGroup H₂'] [InnerProductSpace ℂ H₂']
    [NormedAddCommGroup K₂'] [InnerProductSpace ℂ K₂']
    (f₁ : H₁ →ₗᵢ[ℂ] H₁') (g₁ : K₁ →ₗᵢ[ℂ] K₁')
    (f₂ : H₂ →ₗᵢ[ℂ] H₂') (g₂ : K₂ →ₗᵢ[ℂ] K₂')
    (x : (H₁ ⊗[ℂ] K₁) ⊗[ℂ] (H₂ ⊗[ℂ] K₂)) :
    tensorSwapMid H₁' K₁' H₂' K₂'
        (TensorProduct.mapIsometry (TensorProduct.mapIsometry f₁ g₁)
          (TensorProduct.mapIsometry f₂ g₂) x) =
      TensorProduct.mapIsometry (TensorProduct.mapIsometry f₁ f₂)
        (TensorProduct.mapIsometry g₁ g₂) (tensorSwapMid H₁ K₁ H₂ K₂ x) := by
  change tensorSwapMid H₁' K₁' H₂' K₂'
      ((TensorProduct.mapIsometry (TensorProduct.mapIsometry f₁ g₁)
        (TensorProduct.mapIsometry f₂ g₂)).toContinuousLinearMap x) =
    (TensorProduct.mapIsometry (TensorProduct.mapIsometry f₁ f₂)
      (TensorProduct.mapIsometry g₁ g₂)).toContinuousLinearMap
        (tensorSwapMid H₁ K₁ H₂ K₂ x)
  simp only [TensorProduct.toContinuousLinearMap_mapIsometry]
  exact tensorSwapMid_mapL f₁.toContinuousLinearMap g₁.toContinuousLinearMap
    f₂.toContinuousLinearMap g₂.toContinuousLinearMap x

/-- Canonical linear isometric equivalence identifying `EuclideanSpace ℂ (Fin d₁) ⊗[ℂ]
EuclideanSpace ℂ (Fin d₂)` with `EuclideanSpace ℂ (Fin (d₁ * d₂))`. -/
def tensorEuclideanEquiv (d₁ d₂ : ℕ) :
    EuclideanSpace ℂ (Fin d₁) ⊗[ℂ] EuclideanSpace ℂ (Fin d₂) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (d₁ * d₂)) :=
  (((EuclideanSpace.basisFun (Fin d₁) ℂ).tensorProduct
    (EuclideanSpace.basisFun (Fin d₂) ℂ)).reindex finProdFinEquiv).repr

/-- Definitional unfolding of `tensorEuclideanEquiv`. -/
theorem tensorEuclideanEquiv_def (d₁ d₂ : ℕ) :
    tensorEuclideanEquiv d₁ d₂ =
      (((EuclideanSpace.basisFun (Fin d₁) ℂ).tensorProduct
        (EuclideanSpace.basisFun (Fin d₂) ℂ)).reindex finProdFinEquiv).repr := by
  rfl

/-- Action of `tensorEuclideanEquiv` on standard basis pure tensors. -/
theorem tensorEuclideanEquiv_basisFun_tmul (d₁ d₂ : ℕ) (i : Fin d₁) (j : Fin d₂) :
    tensorEuclideanEquiv d₁ d₂
        (EuclideanSpace.basisFun (Fin d₁) ℂ i ⊗ₜ[ℂ] EuclideanSpace.basisFun (Fin d₂) ℂ j) =
      EuclideanSpace.basisFun (Fin (d₁ * d₂)) ℂ (finProdFinEquiv (i, j)) := by
  let b₀ := (EuclideanSpace.basisFun (Fin d₁) ℂ).tensorProduct
    (EuclideanSpace.basisFun (Fin d₂) ℂ)
  let b := b₀.reindex finProdFinEquiv
  have hb : b (finProdFinEquiv (i, j)) =
      EuclideanSpace.basisFun (Fin d₁) ℂ i ⊗ₜ[ℂ] EuclideanSpace.basisFun (Fin d₂) ℂ j := by
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_apply_apply,
      OrthonormalBasis.tensorProduct_apply]
  change b.repr _ = _
  rw [← hb, OrthonormalBasis.repr_self, EuclideanSpace.basisFun_apply]

/-- Action of `tensorEuclideanEquiv` on coordinate unit pure tensors. -/
@[simp]
theorem tensorEuclideanEquiv_single_tmul (d₁ d₂ : ℕ) (i : Fin d₁) (j : Fin d₂) :
    tensorEuclideanEquiv d₁ d₂
        (EuclideanSpace.single i (1 : ℂ) ⊗ₜ[ℂ] EuclideanSpace.single j (1 : ℂ)) =
      EuclideanSpace.single (finProdFinEquiv (i, j)) (1 : ℂ) := by
  simpa only [EuclideanSpace.basisFun_apply] using tensorEuclideanEquiv_basisFun_tmul d₁ d₂ i j

end TensorRearrangement

section OperatorVector

/-- The operator-vector correspondence `opVec : Matrix (Fin dA) (Fin dB) ℂ ≃ₗᵢ[ℂ]
EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)` mapping `M` to
`∑ i, ∑ j, M i j • (eᵢ ⊗ₜ eⱼ)`, where `Matrix (Fin dA) (Fin dB) ℂ` carries the Frobenius
inner product. -/
def opVec (dA dB : ℕ) :
    Matrix (Fin dA) (Fin dB) ℂ ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB) where
  toFun M := ((EuclideanSpace.basisFun (Fin dA) ℂ).tensorProduct
    (EuclideanSpace.basisFun (Fin dB) ℂ)).repr.symm
    (WithLp.toLp 2 fun p : Fin dA × Fin dB ↦ M p.1 p.2)
  map_add' M N := by
    have h : (WithLp.toLp 2 fun p : Fin dA × Fin dB ↦ (M + N) p.1 p.2) =
        (WithLp.toLp 2 fun p : Fin dA × Fin dB ↦ M p.1 p.2) +
        (WithLp.toLp 2 fun p : Fin dA × Fin dB ↦ N p.1 p.2) := rfl
    rw [h, map_add]
  map_smul' c M := by
    have h : (WithLp.toLp 2 fun p : Fin dA × Fin dB ↦ (c • M) p.1 p.2) =
        c • (WithLp.toLp 2 fun p : Fin dA × Fin dB ↦ M p.1 p.2) := rfl
    rw [RingHom.id_apply, h, map_smul]
  invFun ψ := Matrix.of fun i j ↦
    ((EuclideanSpace.basisFun (Fin dA) ℂ).tensorProduct
      (EuclideanSpace.basisFun (Fin dB) ℂ)).repr ψ (i, j)
  left_inv M := by
    ext i₀ j₀
    simp
  right_inv ψ := by
    let b := (EuclideanSpace.basisFun (Fin dA) ℂ).tensorProduct
      (EuclideanSpace.basisFun (Fin dB) ℂ)
    have h : (WithLp.toLp 2 fun p : Fin dA × Fin dB ↦ b.repr ψ (p.1, p.2)) = b.repr ψ := rfl
    change b.repr.symm (WithLp.toLp 2 fun p : Fin dA × Fin dB ↦ b.repr ψ (p.1, p.2)) = ψ
    rw [h, b.repr.symm_apply_apply]
  norm_map' M := by
    let b := (EuclideanSpace.basisFun (Fin dA) ℂ).tensorProduct
      (EuclideanSpace.basisFun (Fin dB) ℂ)
    change ‖b.repr.symm (WithLp.toLp 2 fun p : Fin dA × Fin dB ↦ M p.1 p.2)‖ = ‖M‖
    rw [b.repr.symm.norm_map, EuclideanSpace.norm_eq, Matrix.frobenius_norm_def,
      Fintype.sum_prod_type, Real.sqrt_eq_rpow]
    simp only [← Real.rpow_two]

/-- Explicit standard-basis sum expansion for `opVec`. -/
theorem opVec_apply (dA dB : ℕ) (M : Matrix (Fin dA) (Fin dB) ℂ) :
    opVec dA dB M = ∑ i : Fin dA, ∑ j : Fin dB,
      M i j • (EuclideanSpace.basisFun (Fin dA) ℂ i ⊗ₜ[ℂ]
        EuclideanSpace.basisFun (Fin dB) ℂ j) := by
  let b := (EuclideanSpace.basisFun (Fin dA) ℂ).tensorProduct
    (EuclideanSpace.basisFun (Fin dB) ℂ)
  change b.repr.symm (WithLp.toLp 2 fun p : Fin dA × Fin dB ↦ M p.1 p.2) = _
  rw [← b.sum_repr_symm, Fintype.sum_prod_type]
  simp only [b, OrthonormalBasis.tensorProduct_apply]

/-- Coordinate formula for `(opVec dA dB).symm`. -/
theorem opVec_symm_apply (dA dB : ℕ)
    (ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) (i : Fin dA) (j : Fin dB) :
    (opVec dA dB).symm ψ i j =
      ((EuclideanSpace.basisFun (Fin dA) ℂ).tensorProduct
        (EuclideanSpace.basisFun (Fin dB) ℂ)).repr ψ (i, j) := by
  rfl

/-- The inner product of `opVec dA dB X` and `opVec dA dB Y` equals `(Xᴴ * Y).trace`. -/
theorem inner_opVec (dA dB : ℕ) (X Y : Matrix (Fin dA) (Fin dB) ℂ) :
    ⟪opVec dA dB X, opVec dA dB Y⟫_ℂ = (Xᴴ * Y).trace := by
  let b := (EuclideanSpace.basisFun (Fin dA) ℂ).tensorProduct
    (EuclideanSpace.basisFun (Fin dB) ℂ)
  change ⟪b.repr.symm (WithLp.toLp 2 fun p : Fin dA × Fin dB ↦ X p.1 p.2),
    b.repr.symm (WithLp.toLp 2 fun p : Fin dA × Fin dB ↦ Y p.1 p.2)⟫_ℂ = (Xᴴ * Y).trace
  rw [b.repr.symm.inner_map_map, PiLp.inner_apply,
    ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.frobenius_inner_eq_sum_conj_mul,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [RCLike.inner_apply, mul_comm]

/-- Trace pairing of `(opVec dA dB).symm` equals the Hilbert-space inner product. -/
theorem inner_opVec_symm (dA dB : ℕ)
    (φ ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) :
    (((opVec dA dB).symm φ)ᴴ * (opVec dA dB).symm ψ).trace = ⟪φ, ψ⟫_ℂ := by
  rw [← inner_opVec dA dB, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- Action of `opVec` on a single-entry matrix `Matrix.single i j c`. -/
@[simp]
theorem opVec_single (dA dB : ℕ) (i : Fin dA) (j : Fin dB) (c : ℂ) :
    opVec dA dB (Matrix.single i j c) =
      c • (EuclideanSpace.basisFun (Fin dA) ℂ i ⊗ₜ[ℂ] EuclideanSpace.basisFun (Fin dB) ℂ j) := by
  rw [opVec_apply, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      rw [Matrix.single_apply, ite_eq_right_iff.mpr (fun h ↦ (hj' h.2.symm).elim), zero_smul]
    · simp
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    rw [Matrix.single_apply, ite_eq_right_iff.mpr (fun h ↦ (hi' h.1.symm).elim), zero_smul]
  · simp

/-- Action of `(opVec dA dB).symm` on a pure tensor `ξ ⊗ₜ[ℂ] η`. -/
@[simp]
theorem opVec_symm_tmul (dA dB : ℕ)
    (ξ : EuclideanSpace ℂ (Fin dA)) (η : EuclideanSpace ℂ (Fin dB)) :
    (opVec dA dB).symm (ξ ⊗ₜ[ℂ] η) = Matrix.of fun i j ↦ ξ i * η j := by
  ext i j
  simp [opVec_symm_apply, OrthonormalBasis.tensorProduct_repr_tmul_apply, mul_comm]

/-- Action of `opVec` on an outer product `Matrix.vecMulVec ξ η`. -/
@[simp]
theorem opVec_vecMulVec (dA dB : ℕ)
    (ξ : EuclideanSpace ℂ (Fin dA)) (η : EuclideanSpace ℂ (Fin dB)) :
    opVec dA dB (Matrix.vecMulVec ξ η) = ξ ⊗ₜ[ℂ] η := by
  apply (opVec dA dB).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply, opVec_symm_tmul]
  ext i j
  simp [Matrix.vecMulVec_apply]

/-- Intertwining of tensor-product operators with `opVec`:
`(X ⊗ Y) (opVec dA dB D) = opVec dA' dB' (X * D * Yᵀ)`. -/
theorem tensor_opVec {dA dB dA' dB' : ℕ}
    (X : Matrix (Fin dA') (Fin dA) ℂ) (Y : Matrix (Fin dB') (Fin dB) ℂ)
    (D : Matrix (Fin dA) (Fin dB) ℂ) :
    (TensorProduct.map X.toEuclideanLin Y.toEuclideanLin) (opVec dA dB D) =
      opVec dA' dB' (X * D * Yᵀ) := by
  apply (opVec dA' dB').symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply, opVec_apply, map_sum, map_sum]
  ext k l
  simp only [map_sum, map_smul, TensorProduct.map_tmul, opVec_symm_tmul, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  have hX : ∀ i : Fin dA, X.toEuclideanLin (EuclideanSpace.basisFun (Fin dA) ℂ i) k = X k i :=
    fun i ↦ by simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hY : ∀ j : Fin dB, Y.toEuclideanLin (EuclideanSpace.basisFun (Fin dB) ℂ j) l = Y l j :=
    fun j ↦ by simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  simp_rw [hX, hY]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Continuous-linear-map version of `tensor_opVec`. -/
theorem tensorL_opVec {dA dB dA' dB' : ℕ}
    (X : Matrix (Fin dA') (Fin dA) ℂ) (Y : Matrix (Fin dB') (Fin dB) ℂ)
    (D : Matrix (Fin dA) (Fin dB) ℂ) :
    (TensorProduct.mapL X.toEuclideanLin.toContinuousLinearMap
      Y.toEuclideanLin.toContinuousLinearMap) (opVec dA dB D) =
      opVec dA' dB' (X * D * Yᵀ) := by
  rw [TensorProduct.mapL_apply]
  exact tensor_opVec X Y D

/-- Expresses `(TensorProduct.mapL f g) ψ` via `opVec` and the standard-basis matrices of `f` and
`g`. -/
theorem tensorL_apply_eq_opVec {dA dB dA' dB' : ℕ}
    (f : EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA'))
    (g : EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB'))
    (ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) :
    TensorProduct.mapL f g ψ =
      opVec dA' dB' (Matrix.toEuclideanLin.symm f.toLinearMap *
        (opVec dA dB).symm ψ * (Matrix.toEuclideanLin.symm g.toLinearMap)ᵀ) := by
  have hf :
      (Matrix.toEuclideanLin.symm f.toLinearMap).toEuclideanLin.toContinuousLinearMap = f := by
    ext x i
    simp
  have hg :
      (Matrix.toEuclideanLin.symm g.toLinearMap).toEuclideanLin.toContinuousLinearMap = g := by
    ext x i
    simp
  conv_lhs =>
    rw [← hf, ← hg, ← (opVec dA dB).apply_symm_apply ψ, tensorL_opVec]

end OperatorVector

section MaximallyEntangled

/-- Canonical maximally entangled state `d⁻¹/² ∑ i, eᵢ ⊗ₜ eᵢ` in
`EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin d)`. -/
def maxEntangledState (d : ℕ) :
    EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin d) :=
  (1 / (Real.sqrt d : ℂ)) • ∑ i : Fin d,
    EuclideanSpace.basisFun (Fin d) ℂ i ⊗ₜ[ℂ] EuclideanSpace.basisFun (Fin d) ℂ i

/-- Definitional unfolding of `maxEntangledState`. -/
theorem maxEntangledState_def (d : ℕ) :
    maxEntangledState d = (1 / (Real.sqrt d : ℂ)) • ∑ i : Fin d,
      EuclideanSpace.basisFun (Fin d) ℂ i ⊗ₜ[ℂ] EuclideanSpace.basisFun (Fin d) ℂ i := by
  rfl

/-- `maxEntangledState d` corresponds under `opVec d d` to `d⁻¹/² • 1`. -/
theorem maxEntangledState_eq_opVec (d : ℕ) :
    maxEntangledState d =
      opVec d d ((1 / (Real.sqrt d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
  rw [maxEntangledState_def, opVec_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj.symm]
  · simp

/-- `opVec` inverse of `maxEntangledState d`. -/
@[simp]
theorem opVec_symm_maxEntangledState (d : ℕ) :
    (opVec d d).symm (maxEntangledState d) =
      (1 / (Real.sqrt d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [maxEntangledState_eq_opVec, LinearIsometryEquiv.symm_apply_apply]

/-- For `0 < d`, `maxEntangledState d` is a unit vector. -/
theorem norm_maxEntangledState {d : ℕ} (hd : 0 < d) : ‖maxEntangledState d‖ = 1 := by
  have he := orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin d) ℂ).orthonormal
  have hsum : ‖∑ i : Fin d, EuclideanSpace.basisFun (Fin d) ℂ i ⊗ₜ[ℂ]
      EuclideanSpace.basisFun (Fin d) ℂ i‖ = Real.sqrt d := by
    have hortho : Orthonormal ℂ (fun i : Fin d ↦
        EuclideanSpace.basisFun (Fin d) ℂ i ⊗ₜ[ℂ] EuclideanSpace.basisFun (Fin d) ℂ i) := by
      rw [orthonormal_iff_ite]
      intro i j
      rw [TensorProduct.inner_tmul, he i j]
      split_ifs <;> simp
    have hsq : ‖∑ i : Fin d, EuclideanSpace.basisFun (Fin d) ℂ i ⊗ₜ[ℂ]
        EuclideanSpace.basisFun (Fin d) ℂ i‖ ^ 2 = d := by
      have h : ⟪∑ i : Fin d, EuclideanSpace.basisFun (Fin d) ℂ i ⊗ₜ[ℂ]
          EuclideanSpace.basisFun (Fin d) ℂ i,
          ∑ i : Fin d, EuclideanSpace.basisFun (Fin d) ℂ i ⊗ₜ[ℂ]
          EuclideanSpace.basisFun (Fin d) ℂ i⟫_ℂ = (d : ℂ) := by
        rw [sum_inner]
        simp_rw [inner_sum, orthonormal_iff_ite.mp hortho]
        simp
      rw [inner_self_eq_norm_sq_to_K] at h
      exact Complex.ofReal_injective (by push_cast; exact h)
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [maxEntangledState_def, norm_smul, hsum]
  have hsqrt : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  simp [abs_of_pos hsqrt, inv_mul_cancel₀ hsqrt.ne']

/-- Action of `X ⊗ Y` on `maxEntangledState d`. -/
theorem tensor_apply_maxEntangledState {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) :
    (TensorProduct.map X.toEuclideanLin Y.toEuclideanLin) (maxEntangledState d) =
      (1 / (Real.sqrt d : ℂ)) • opVec d d (X * Yᵀ) := by
  rw [maxEntangledState_eq_opVec, tensor_opVec, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, map_smul]

/-- Continuous-linear-map action of `X ⊗ Y` on `maxEntangledState d`. -/
theorem tensorL_apply_maxEntangledState {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) :
    (TensorProduct.mapL X.toEuclideanLin.toContinuousLinearMap
      Y.toEuclideanLin.toContinuousLinearMap) (maxEntangledState d) =
      (1 / (Real.sqrt d : ℂ)) • opVec d d (X * Yᵀ) := by
  rw [TensorProduct.mapL_apply]
  exact tensor_apply_maxEntangledState X Y

/-- Trace pairing formula `⟪maxEntangledState d, (X ⊗ Y) maxEntangledState d⟫ = d⁻¹ tr(X Yᵀ)`
for `0 < d`. -/
theorem inner_maxEntangledState_tensor {d : ℕ} (hd : 0 < d) (X Y : Matrix (Fin d) (Fin d) ℂ) :
    ⟪maxEntangledState d,
        (TensorProduct.map X.toEuclideanLin Y.toEuclideanLin) (maxEntangledState d)⟫_ℂ =
      (1 / (d : ℂ)) * (X * Yᵀ).trace := by
  nth_rw 1 [maxEntangledState_eq_opVec]
  rw [tensor_apply_maxEntangledState, ← map_smul, inner_opVec]
  have hconj : ((1 / (Real.sqrt d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ =
      (1 / (Real.sqrt d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  rw [hconj, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Matrix.trace_smul,
    smul_eq_mul]
  congr 1
  have hsq : (Real.sqrt d : ℂ) ^ 2 = (d : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg d)
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp [hd0]
  exact hsq.symm

/-- Continuous-linear-map trace pairing formula on `maxEntangledState d` for `0 < d`. -/
theorem inner_maxEntangledState_tensorL {d : ℕ} (hd : 0 < d) (X Y : Matrix (Fin d) (Fin d) ℂ) :
    ⟪maxEntangledState d,
        (TensorProduct.mapL X.toEuclideanLin.toContinuousLinearMap
          Y.toEuclideanLin.toContinuousLinearMap) (maxEntangledState d)⟫_ℂ =
      (1 / (d : ℂ)) * (X * Yᵀ).trace := by
  rw [TensorProduct.mapL_apply]
  exact inner_maxEntangledState_tensor hd X Y

end MaximallyEntangled

section ReducedDensity

/-- Left reduced density matrix `D * Dᴴ` of `ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ]
EuclideanSpace ℂ (Fin dB)`, where `D = (opVec dA dB).symm ψ`. -/
def reducedDensityLeft {dA dB : ℕ}
    (ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) :
    Matrix (Fin dA) (Fin dA) ℂ :=
  let D := (opVec dA dB).symm ψ
  D * Dᴴ

/-- Right reduced density matrix `Dᵀ * D.map (starRingEnd ℂ)` of `ψ : EuclideanSpace ℂ (Fin dA)
⊗[ℂ] EuclideanSpace ℂ (Fin dB)`, where `D = (opVec dA dB).symm ψ`. -/
def reducedDensityRight {dA dB : ℕ}
    (ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) :
    Matrix (Fin dB) (Fin dB) ℂ :=
  let D := (opVec dA dB).symm ψ
  Dᵀ * D.map (starRingEnd ℂ)

/-- Definitional unfolding of `reducedDensityLeft`. -/
theorem reducedDensityLeft_def {dA dB : ℕ}
    (ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) :
    reducedDensityLeft ψ = (opVec dA dB).symm ψ * ((opVec dA dB).symm ψ)ᴴ := by
  rfl

/-- Definitional unfolding of `reducedDensityRight`. -/
theorem reducedDensityRight_def {dA dB : ℕ}
    (ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) :
    reducedDensityRight ψ =
      ((opVec dA dB).symm ψ)ᵀ * ((opVec dA dB).symm ψ).map (starRingEnd ℂ) := by
  rfl

/-- `reducedDensityLeft ψ` is positive semidefinite. -/
theorem posSemidef_reducedDensityLeft {dA dB : ℕ}
    (ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) :
    (reducedDensityLeft ψ).PosSemidef := by
  rw [reducedDensityLeft_def]
  exact Matrix.posSemidef_self_mul_conjTranspose ((opVec dA dB).symm ψ)

/-- `reducedDensityRight ψ` is positive semidefinite. -/
theorem posSemidef_reducedDensityRight {dA dB : ℕ}
    (ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) :
    (reducedDensityRight ψ).PosSemidef := by
  rw [reducedDensityRight_def]
  have hconj : (((opVec dA dB).symm ψ).map (starRingEnd ℂ))ᴴ = ((opVec dA dB).symm ψ)ᵀ := by
    ext i j
    simp
  rw [← hconj]
  exact Matrix.posSemidef_conjTranspose_mul_self (((opVec dA dB).symm ψ).map (starRingEnd ℂ))

/-- The trace of `reducedDensityLeft ψ` equals `(‖ψ‖ ^ 2 : ℂ)`. -/
theorem trace_reducedDensityLeft {dA dB : ℕ}
    (ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) :
    (reducedDensityLeft ψ).trace = (‖ψ‖ ^ 2 : ℂ) := by
  have h := inner_opVec_symm dA dB ψ ψ
  rw [inner_self_eq_norm_sq_to_K] at h
  rw [reducedDensityLeft_def, Matrix.trace_mul_comm]
  exact h

/-- The real part of the trace of `reducedDensityLeft ψ` equals `‖ψ‖ ^ 2`. -/
@[simp]
theorem re_trace_reducedDensityLeft {dA dB : ℕ}
    (ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) :
    ((reducedDensityLeft ψ).trace).re = ‖ψ‖ ^ 2 := by
  rw [trace_reducedDensityLeft]
  norm_cast

/-- The trace of `reducedDensityRight ψ` equals `(‖ψ‖ ^ 2 : ℂ)`. -/
theorem trace_reducedDensityRight {dA dB : ℕ}
    (ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) :
    (reducedDensityRight ψ).trace = (‖ψ‖ ^ 2 : ℂ) := by
  rw [reducedDensityRight_def, ← Matrix.trace_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  have hmap : (((opVec dA dB).symm ψ).map (starRingEnd ℂ))ᵀ = ((opVec dA dB).symm ψ)ᴴ := rfl
  rw [hmap, Matrix.trace_mul_comm, ← reducedDensityLeft_def, trace_reducedDensityLeft]

/-- The real part of the trace of `reducedDensityRight ψ` equals `‖ψ‖ ^ 2`. -/
@[simp]
theorem re_trace_reducedDensityRight {dA dB : ℕ}
    (ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) :
    ((reducedDensityRight ψ).trace).re = ‖ψ‖ ^ 2 := by
  rw [trace_reducedDensityRight]
  norm_cast

/-- Sesquilinear trace identity for `reducedDensityLeft ψ`:
`tr(X₁ᴴ X₂ reducedDensityLeft ψ) = ⟪(X₁ ⊗ 1) ψ, (X₂ ⊗ 1) ψ⟫`. -/
theorem trace_mul_reducedDensityLeft {dA dB dA' : ℕ}
    (X₁ X₂ : Matrix (Fin dA') (Fin dA) ℂ)
    (ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) :
    (X₁ᴴ * X₂ * reducedDensityLeft ψ).trace =
      ⟪(TensorProduct.map X₁.toEuclideanLin LinearMap.id) ψ,
        (TensorProduct.map X₂.toEuclideanLin LinearMap.id) ψ⟫_ℂ := by
  set D := (opVec dA dB).symm ψ
  have hid : (LinearMap.id : EuclideanSpace ℂ (Fin dB) →ₗ[ℂ] EuclideanSpace ℂ (Fin dB)) =
      (1 : Matrix (Fin dB) (Fin dB) ℂ).toEuclideanLin := by
    simp [Matrix.toEuclideanLin]
  have h1 : (TensorProduct.map X₁.toEuclideanLin LinearMap.id) ψ = opVec dA' dB (X₁ * D) := by
    rw [hid, ← (opVec dA dB).apply_symm_apply ψ, tensor_opVec]
    simp [D]
  have h2 : (TensorProduct.map X₂.toEuclideanLin LinearMap.id) ψ = opVec dA' dB (X₂ * D) := by
    rw [hid, ← (opVec dA dB).apply_symm_apply ψ, tensor_opVec]
    simp [D]
  rw [h1, h2, inner_opVec, Matrix.conjTranspose_mul, reducedDensityLeft_def]
  change (X₁ᴴ * X₂ * (D * Dᴴ)).trace = (Dᴴ * X₁ᴴ * (X₂ * D)).trace
  simp only [← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm _ Dᴴ]
  simp only [Matrix.mul_assoc]

/-- Quadratic trace identity for `reducedDensityLeft ψ`:
`Re tr(Xᴴ X reducedDensityLeft ψ) = ‖(X ⊗ 1) ψ‖²`. -/
theorem re_trace_conjTranspose_mul_self_mul_reducedDensityLeft {dA dB dA' : ℕ}
    (X : Matrix (Fin dA') (Fin dA) ℂ)
    (ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) :
    ((Xᴴ * X * reducedDensityLeft ψ).trace).re =
      ‖(TensorProduct.map X.toEuclideanLin LinearMap.id) ψ‖ ^ 2 := by
  rw [trace_mul_reducedDensityLeft X X ψ, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Sesquilinear trace identity for `reducedDensityRight ψ`:
`tr(Y₁ᴴ Y₂ reducedDensityRight ψ) = ⟪(1 ⊗ Y₁) ψ, (1 ⊗ Y₂) ψ⟫`. -/
theorem trace_mul_reducedDensityRight {dA dB dB' : ℕ}
    (Y₁ Y₂ : Matrix (Fin dB') (Fin dB) ℂ)
    (ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) :
    (Y₁ᴴ * Y₂ * reducedDensityRight ψ).trace =
      ⟪(TensorProduct.map LinearMap.id Y₁.toEuclideanLin) ψ,
        (TensorProduct.map LinearMap.id Y₂.toEuclideanLin) ψ⟫_ℂ := by
  set D := (opVec dA dB).symm ψ
  have hid : (LinearMap.id : EuclideanSpace ℂ (Fin dA) →ₗ[ℂ] EuclideanSpace ℂ (Fin dA)) =
      (1 : Matrix (Fin dA) (Fin dA) ℂ).toEuclideanLin := by
    simp [Matrix.toEuclideanLin]
  have h1 : (TensorProduct.map LinearMap.id Y₁.toEuclideanLin) ψ = opVec dA dB' (D * Y₁ᵀ) := by
    rw [hid, ← (opVec dA dB).apply_symm_apply ψ, tensor_opVec]
    simp [D]
  have h2 : (TensorProduct.map LinearMap.id Y₂.toEuclideanLin) ψ = opVec dA dB' (D * Y₂ᵀ) := by
    rw [hid, ← (opVec dA dB).apply_symm_apply ψ, tensor_opVec]
    simp [D]
  have hconj1 : (D * Y₁ᵀ)ᴴ = (Y₁.map (starRingEnd ℂ)) * Dᴴ := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
  rw [h1, h2, inner_opVec, hconj1,
    ← Matrix.trace_transpose ((Y₁.map (starRingEnd ℂ) * Dᴴ) * (D * Y₂ᵀ)),
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have h1' : (Y₁.map (starRingEnd ℂ))ᵀ = Y₁ᴴ := rfl
  have h2' : Dᴴᵀ = D.map (starRingEnd ℂ) := rfl
  rw [h1', h2', reducedDensityRight_def]
  change (Y₁ᴴ * Y₂ * (Dᵀ * D.map (starRingEnd ℂ))).trace =
    (Y₂ * Dᵀ * (D.map (starRingEnd ℂ) * Y₁ᴴ)).trace
  simp only [← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm _ Y₁ᴴ]
  simp only [Matrix.mul_assoc]

/-- Quadratic trace identity for `reducedDensityRight ψ`:
`Re tr(Yᴴ Y reducedDensityRight ψ) = ‖(1 ⊗ Y) ψ‖²`. -/
theorem re_trace_conjTranspose_mul_self_mul_reducedDensityRight {dA dB dB' : ℕ}
    (Y : Matrix (Fin dB') (Fin dB) ℂ)
    (ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) :
    ((Yᴴ * Y * reducedDensityRight ψ).trace).re =
      ‖(TensorProduct.map LinearMap.id Y.toEuclideanLin) ψ‖ ^ 2 := by
  rw [trace_mul_reducedDensityRight Y Y ψ, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The left reduced density matrix of `maxEntangledState d` is `(1 / d) • 1`. -/
@[simp]
theorem reducedDensityLeft_maxEntangledState (d : ℕ) :
    reducedDensityLeft (maxEntangledState d) =
      (1 / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [reducedDensityLeft_def, opVec_symm_maxEntangledState, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  congr 1
  simp only [RCLike.star_def, one_div, map_inv₀, Complex.conj_ofReal]
  have hsq : (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ) = (d : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg d)
  rw [← mul_inv, hsq]

/-- The right reduced density matrix of `maxEntangledState d` is `(1 / d) • 1`. -/
@[simp]
theorem reducedDensityRight_maxEntangledState (d : ℕ) :
    reducedDensityRight (maxEntangledState d) =
      (1 / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [reducedDensityRight_def, opVec_symm_maxEntangledState, Matrix.transpose_smul,
    Matrix.transpose_one]
  have hmap : (((1 / (Real.sqrt d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ)).map
      (starRingEnd ℂ)) = (1 / (Real.sqrt d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hmap, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  congr 1
  have hsq : (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ) = (d : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg d)
  simp only [one_div, ← mul_inv, hsq]

/-- The canonical two-qubit Bell state `maxEntangledState 2` is entangled: it is not equal to any
elementary tensor `ξ ⊗ₜ[ℂ] η` in `EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)`. -/
theorem maxEntangledState_two_ne_tmul
    (ξ η : EuclideanSpace ℂ (Fin 2)) :
    maxEntangledState 2 ≠ ξ ⊗ₜ[ℂ] η := by
  intro h
  have hmat := congrArg (opVec 2 2).symm h
  rw [opVec_symm_maxEntangledState, opVec_symm_tmul] at hmat
  have h00 := congrFun (congrFun hmat 0) 0
  have h11 := congrFun (congrFun hmat 1) 1
  have h01 := congrFun (congrFun hmat 0) 1
  have h01_ne : (0 : Fin 2) ≠ 1 := by decide
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_one,
    Matrix.of_apply, ↓reduceIte] at h00 h11 h01
  rw [ite_eq_right_iff.mpr (fun h ↦ (h01_ne h).elim), mul_zero] at h01
  have hne : (1 / (Real.sqrt (2 : ℕ) : ℂ)) ≠ 0 := by
    simp only [Nat.cast_ofNat, one_div, ne_eq, inv_eq_zero, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hξ0 : ξ 0 ≠ 0 := left_ne_zero_of_mul (h00 ▸ hne)
  have hη1 : η 1 ≠ 0 := right_ne_zero_of_mul (h11 ▸ hne)
  exact mul_ne_zero hξ0 hη1 h01.symm

end ReducedDensity

end InnerProductSpace
