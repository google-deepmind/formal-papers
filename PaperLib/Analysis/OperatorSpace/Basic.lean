module

public import PaperLib.Analysis.OperatorSpace.Defs

/-!
# Canonical Operator Space Structures and Separation Witnesses

This module constructs the canonical operator space structures over an `RCLike` scalar field `𝕜`
(`ℝ` or `ℂ`) on the ground field `𝕜`, on bounded linear operators `H₁ →L[𝕜] H₂` between `𝕜`-inner
product spaces, on `𝕜`-linear subspaces, on binary and finite `ℓ∞` products, and on the transpose
opposite space `OppositeOpSpace E`, together with concrete `2 × 2` and opposite-space separation
witnesses.

## Main declarations

- `OperatorSpace.instOperatorSpaceSelf`: canonical operator space structure on `𝕜` via
  `Matrix.l2OpNorm`.
- `ContinuousLinearMap.blockCLM`, `ContinuousLinearMap.scalarAmplifyCLM`,
  `ContinuousLinearMap.instOperatorSpace`: concrete block-operator amplification and operator space
  structure on `H₁ →L[𝕜] H₂` for `𝕜`-inner product spaces `H₁` and `H₂`.
- `Submodule.instOperatorSpace`: induced operator space structure on `S : Submodule 𝕜 E`.
- `Prod.instOperatorSpace`, `Pi.instOperatorSpace`: binary and finite `ℓ∞` product operator spaces.
- `OppositeOpSpace`, `OppositeOpSpace.toOpposite`, `OppositeOpSpace.doubleOppositeEquiv`,
  `OppositeOpSpace.instOperatorSpace`, `OppositeOpSpace.matrixNorm_doubleOpposite`: transpose
  opposite operator space and exact double-opposite involution `(Eᵒᵖ)ᵒᵖ = E` at all matrix levels.
- `OperatorSpace.matrixNorm_fin_two_one_eq_one`, `OperatorSpace.matrixNorm_fin_two_ones_eq_two`,
  `OperatorSpace.exists_fin_two_matrixNorm_strict_bounds`,
  `OppositeOpSpace.exists_matrixNorm_toOpposite_ne`: concrete `2 × 2` scalar matrix separation
  (`1` vs `2 < 4`) and `(1, 2)` separation of `E` from `OppositeOpSpace E` on `2`-dimensional
  Hilbert dual space.

## References

* Narutaka Ozawa, *Embeddings of matrix algebras into uniform Roe algebras and quasi-local
  algebras*, arXiv:2310.03677 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped NNReal Matrix

/-! ### Canonical Operator Space Instances and Constructions -/

namespace OperatorSpace

/-- The ground field `𝕜` (`ℝ` or `ℂ`) is canonically an operator space with matrix norms given by
`Matrix.l2OpNorm`. -/
noncomputable instance instOperatorSpaceSelf (𝕜 : Type*) [RCLike 𝕜] : OperatorSpace 𝕜 𝕜 where
  matrixNorm _ _ x := Matrix.l2OpNorm x
  matrixNorm_one_one v := by
    have hv : (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ v) = Matrix.single 0 0 v := by
      ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
    rw [hv, Matrix.l2OpNorm_single]
  matrixNorm_add_le := Matrix.l2OpNorm_add_le
  matrixNorm_smul := Matrix.l2OpNorm_smul
  ruan_bimodule_le α x β := by
    rw [Matrix.opBimodule_self]
    exact (Matrix.l2OpNorm_mul_le (α * x) β).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2OpNorm_mul_le α x) (Matrix.l2OpNorm_nonneg β))
  ruan_blockDiag := Matrix.l2OpNorm_finBlockDiag

/-- The operator space matrix norm on the ground field `𝕜` equals the Euclidean operator norm
`Matrix.l2OpNorm`. -/
@[simp] lemma matrixNorm_self {𝕜 : Type*} [RCLike 𝕜] (m n : ℕ)
    (x : Matrix (Fin m) (Fin n) 𝕜) : matrixNorm 𝕜 m n x = Matrix.l2OpNorm x := rfl

end OperatorSpace

namespace ContinuousLinearMap

section BlockCLM

variable {𝕜 m n E₁ E₂ : Type*} [RCLike 𝕜] [Fintype n]
  [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]

/-- Continuous linear block operator `PiLp 2 (n → E₁) →L[𝕜] PiLp 2 (m → E₂)` induced by a finite
matrix `T : Matrix m n (E₁ →L[𝕜] E₂)` of bounded linear operators. -/
noncomputable def blockCLM (T : Matrix m n (E₁ →L[𝕜] E₂)) :
    PiLp 2 (fun _ : n ↦ E₁) →L[𝕜] PiLp 2 (fun _ : m ↦ E₂) :=
  (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : m ↦ E₂)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ ∑ j, (T i j).comp (PiLp.proj 2 (fun _ : n ↦ E₁) j))

/-- Unfolding formula for the block continuous linear operator `blockCLM T`. -/
lemma blockCLM_def (T : Matrix m n (E₁ →L[𝕜] E₂)) :
    blockCLM T =
      (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : m ↦ E₂)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦ ∑ j, (T i j).comp (PiLp.proj 2 (fun _ : n ↦ E₁) j)) := rfl

/-- Entrywise evaluation of `blockCLM T` on a tuple `ξ : PiLp 2 (fun _ : n ↦ E₁)`. -/
@[simp] lemma blockCLM_apply (T : Matrix m n (E₁ →L[𝕜] E₂))
    (ξ : PiLp 2 (fun _ : n ↦ E₁)) (i : m) : blockCLM T ξ i = ∑ j, T i j (ξ j) := by
  simp [blockCLM_def]

/-- The block operator construction `blockCLM` preserves matrix addition. -/
lemma blockCLM_add [ContinuousAdd (PiLp 2 (fun _ : m ↦ E₂))]
    (T S : Matrix m n (E₁ →L[𝕜] E₂)) :
    blockCLM (T + S) = blockCLM T + blockCLM S := by ext; simp [Finset.sum_add_distrib]

/-- The block operator construction `blockCLM` preserves scalar multiplication by `c : 𝕜`. -/
lemma blockCLM_smul [ContinuousConstSMul 𝕜 (PiLp 2 (fun _ : m ↦ E₂))]
    (c : 𝕜) (T : Matrix m n (E₁ →L[𝕜] E₂)) :
    blockCLM (c • T) = c • blockCLM T := by ext; simp [Finset.smul_sum]

end BlockCLM

/-- Diagonal scalar-matrix amplification `γ ⊗ id_H` acting as a continuous linear map
`PiLp 2 (n → H) →L[𝕜] PiLp 2 (m → H)`. -/
noncomputable def scalarAmplifyCLM (H : Type*) {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] (γ : Matrix m n 𝕜) :
    PiLp 2 (fun _ : n ↦ H) →L[𝕜] PiLp 2 (fun _ : m ↦ H) :=
  blockCLM (γ.map fun c ↦ c • ContinuousLinearMap.id 𝕜 H)

/-- Unfolding formula expressing `scalarAmplifyCLM H γ` as `blockCLM` of scalar multiples of
`ContinuousLinearMap.id 𝕜 H`. -/
lemma scalarAmplifyCLM_def (H : Type*) {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] (γ : Matrix m n 𝕜) :
    scalarAmplifyCLM H γ = blockCLM (γ.map fun c ↦ c • ContinuousLinearMap.id 𝕜 H) := rfl

/-- Entrywise evaluation of the scalar-matrix amplification `scalarAmplifyCLM H γ` on `ξ`. -/
@[simp] lemma scalarAmplifyCLM_apply {H 𝕜 m n : Type*} [RCLike 𝕜] [Fintype n]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] (γ : Matrix m n 𝕜)
    (ξ : PiLp 2 (fun _ : n ↦ H)) (i : m) :
    scalarAmplifyCLM H γ ξ i = ∑ j, γ i j • ξ j := by simp [scalarAmplifyCLM_def]

/-- Scalar matrix bimodule action on operator matrices intertwines with composition against
`scalarAmplifyCLM`. -/
lemma blockCLM_opBimodule {𝕜 p m n q E₁ E₂ : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [Fintype q]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    (α : Matrix p m 𝕜) (T : Matrix m n (E₁ →L[𝕜] E₂)) (β : Matrix n q 𝕜) :
    blockCLM (Matrix.opBimodule α T β) =
      (scalarAmplifyCLM E₂ α).comp ((blockCLM T).comp (scalarAmplifyCLM E₁ β)) := by
  ext ξ i
  simp only [blockCLM_apply, Matrix.opBimodule_apply, ContinuousLinearMap.comp_apply,
    scalarAmplifyCLM_apply, map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- On any `𝕜`-inner product space `H`, the amplified scalar matrix `γ ⊗ id_H` has operator norm
at most `Matrix.l2OpNorm γ`. -/
lemma norm_scalarAmplifyCLM_le {H 𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (γ : Matrix m n 𝕜) : ‖scalarAmplifyCLM H γ‖ ≤ Matrix.l2OpNorm γ := by
  rw [Matrix.l2OpNorm_def]
  set Tγ := Matrix.toEuclideanRectCLM γ
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Tγ) fun ξ ↦ ?_
  let S : Submodule 𝕜 H := Submodule.span 𝕜 (Set.range fun j : n ↦ ξ j)
  have : FiniteDimensional 𝕜 S := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
  let b := stdOrthonormalBasis 𝕜 S
  let ξS : n → S := fun j ↦ ⟨ξ j, Submodule.subset_span ⟨j, rfl⟩⟩
  let w : n → EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 S)) := fun j ↦ b.repr (ξS j)
  let col : Fin (Module.finrank 𝕜 S) → EuclideanSpace 𝕜 n :=
    fun r ↦ WithLp.toLp 2 (fun j ↦ w j r)
  have hξ_sq : ‖ξ‖ ^ 2 = ∑ r, ‖col r‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hw : ∀ j, ‖ξ.ofLp j‖ ^ 2 = ∑ r, ‖w j r‖ ^ 2 := fun j ↦ by
      have h1 : ‖ξ.ofLp j‖ = ‖w j‖ :=
        (Submodule.norm_coe (ξS j)).symm.trans (b.repr.norm_map (ξS j)).symm
      rw [h1, EuclideanSpace.norm_sq_eq]
    simp_rw [hw]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [EuclideanSpace.norm_sq_eq]
  have hout_sq : ‖scalarAmplifyCLM H γ ξ‖ ^ 2 = ∑ r, ‖Tγ (col r)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hi : ∀ i : m, ‖(scalarAmplifyCLM H γ ξ).ofLp i‖ ^ 2 = ∑ r, ‖(Tγ (col r)) i‖ ^ 2 :=
      fun i ↦ by
        let yS : S := ∑ j, γ i j • ξS j
        have hy : (scalarAmplifyCLM H γ ξ).ofLp i = (yS : H) := by simp [yS, ξS]
        rw [hy, Submodule.norm_coe yS, ← b.repr.norm_map yS, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hr : b.repr yS r = (Tγ (col r)) i := by
          simp [yS, map_sum, map_smul, w, Tγ, col, Matrix.mulVec, dotProduct]
        rw [hr]
    simp_rw [hi]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [EuclideanSpace.norm_sq_eq]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg Tγ) (norm_nonneg _))).mp ?_
  calc ‖scalarAmplifyCLM H γ ξ‖ ^ 2 = ∑ r, ‖Tγ (col r)‖ ^ 2 := hout_sq
    _ ≤ ∑ r, (‖Tγ‖ * ‖col r‖) ^ 2 := Finset.sum_le_sum fun r _ ↦
        (sq_le_sq₀ (norm_nonneg _)
          (mul_nonneg (norm_nonneg Tγ) (norm_nonneg _))).mpr (Tγ.le_opNorm (col r))
    _ = (‖Tγ‖ * ‖ξ‖) ^ 2 := by simp_rw [mul_pow, ← Finset.mul_sum, ← hξ_sq]

/-- Canonical concrete operator space structure on `H₁ →L[𝕜] H₂` for arbitrary `𝕜`-inner product
spaces `H₁` and `H₂`, given by the operator norm on `PiLp 2 (Fin n → H₁) →L[𝕜] PiLp 2 (Fin m → H₂)`.
-/
noncomputable instance instOperatorSpace {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] :
    OperatorSpace 𝕜 (H₁ →L[𝕜] H₂) where
  matrixNorm _ _ T := ‖blockCLM T‖
  matrixNorm_one_one S := by
    let B := blockCLM (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ S)
    refine le_antisymm
      (B.opNorm_le_bound (norm_nonneg S) fun ξ ↦ ?_)
      (S.opNorm_le_bound (norm_nonneg B) fun v ↦ ?_)
    · have hξ : ‖ξ‖ = ‖ξ 0‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by simp [PiLp.norm_sq_eq_of_L2])
      have hBξ : ‖B ξ‖ = ‖S (ξ 0)‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by simp [PiLp.norm_sq_eq_of_L2, B])
      rw [hBξ, hξ]; exact S.le_opNorm (ξ 0)
    · let ξ : PiLp 2 (fun _ : Fin 1 ↦ H₁) := WithLp.toLp 2 (fun _ ↦ v)
      have hξ : ‖ξ‖ = ‖v‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by simp [PiLp.norm_sq_eq_of_L2, ξ])
      have hBξ : ‖B ξ‖ = ‖S v‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by simp [PiLp.norm_sq_eq_of_L2, B, ξ])
      have hb := B.le_opNorm ξ; rwa [hξ, hBξ] at hb
  matrixNorm_add_le T S := by rw [blockCLM_add]; exact norm_add_le _ _
  matrixNorm_smul c T := by rw [blockCLM_smul, norm_smul]
  ruan_bimodule_le α T β := by
    rw [blockCLM_opBimodule]
    have hcomp := (scalarAmplifyCLM H₂ α).opNorm_comp_le ((blockCLM T).comp (scalarAmplifyCLM H₁ β))
    have hcomp2 := (blockCLM T).opNorm_comp_le (scalarAmplifyCLM H₁ β)
    calc ‖(scalarAmplifyCLM H₂ α).comp ((blockCLM T).comp (scalarAmplifyCLM H₁ β))‖
        ≤ ‖scalarAmplifyCLM H₂ α‖ * ‖blockCLM T‖ * ‖scalarAmplifyCLM H₁ β‖ := by
          linarith [hcomp.trans (mul_le_mul_of_nonneg_left hcomp2 (norm_nonneg _))]
      _ ≤ Matrix.l2OpNorm α * ‖blockCLM T‖ * Matrix.l2OpNorm β :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right (norm_scalarAmplifyCLM_le α) (norm_nonneg _))
            (norm_scalarAmplifyCLM_le β) (norm_nonneg _)
            (mul_nonneg (Matrix.l2OpNorm_nonneg α) (norm_nonneg _))
  ruan_blockDiag {m₁ m₂ n₁ n₂} T₁ T₂ := by
    set B := blockCLM (Matrix.finBlockDiag T₁ T₂); set B₁ := blockCLM T₁; set B₂ := blockCLM T₂
    refine le_antisymm ?_ (max_le ?_ ?_)
    · set M := max ‖B₁‖ ‖B₂‖
      have hM : 0 ≤ M := le_max_of_le_left (norm_nonneg B₁)
      refine B.opNorm_le_bound hM fun ξ ↦ ?_
      let ξ₁ : PiLp 2 (fun _ : Fin n₁ ↦ H₁) := WithLp.toLp 2 (fun j ↦ ξ (Fin.castAdd n₂ j))
      let ξ₂ : PiLp 2 (fun _ : Fin n₂ ↦ H₁) := WithLp.toLp 2 (fun j ↦ ξ (Fin.natAdd n₁ j))
      have hξ : ‖ξ‖ ^ 2 = ‖ξ₁‖ ^ 2 + ‖ξ₂‖ ^ 2 := by
        simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add, ξ₁, ξ₂]
      have hBξ : ‖B ξ‖ ^ 2 = ‖B₁ ξ₁‖ ^ 2 + ‖B₂ ξ₂‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
        · have hi : B ξ (Fin.castAdd m₂ i) = B₁ ξ₁ i := by simp [B, B₁, Fin.sum_univ_add, ξ₁]
          rw [hi]
        · have hi : B ξ (Fin.natAdd m₁ i) = B₂ ξ₂ i := by simp [B, B₂, Fin.sum_univ_add, ξ₂]
          rw [hi]
      have h1 := (B₁.le_opNorm ξ₁).trans
        (mul_le_mul_of_nonneg_right (le_max_left ‖B₁‖ ‖B₂‖) (norm_nonneg _))
      have h2 := (B₂.le_opNorm ξ₂).trans
        (mul_le_mul_of_nonneg_right (le_max_right ‖B₁‖ ‖B₂‖) (norm_nonneg _))
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp ?_
      calc ‖B ξ‖ ^ 2 = ‖B₁ ξ₁‖ ^ 2 + ‖B₂ ξ₂‖ ^ 2 := hBξ
        _ ≤ (M * ‖ξ₁‖) ^ 2 + (M * ‖ξ₂‖) ^ 2 :=
          add_le_add (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _)) |>.mpr h1)
            (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _)) |>.mpr h2)
        _ = M ^ 2 * (‖ξ₁‖ ^ 2 + ‖ξ₂‖ ^ 2) := by ring
        _ = (M * ‖ξ‖) ^ 2 := by rw [← hξ]; ring
    · refine B₁.opNorm_le_bound (norm_nonneg B) fun ξ₁ ↦ ?_
      let ξ : PiLp 2 (fun _ : Fin (n₁ + n₂) ↦ H₁) :=
        WithLp.toLp 2 (Fin.addCases (fun j ↦ ξ₁ j) (fun _ ↦ 0))
      have hξ : ‖ξ‖ = ‖ξ₁‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add, ξ])
      have hBξ : ‖B ξ‖ = ‖B₁ ξ₁‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by simp [B, B₁, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add, ξ])
      have hb := B.le_opNorm ξ; rwa [hξ, hBξ] at hb
    · refine B₂.opNorm_le_bound (norm_nonneg B) fun ξ₂ ↦ ?_
      let ξ : PiLp 2 (fun _ : Fin (n₁ + n₂) ↦ H₁) :=
        WithLp.toLp 2 (Fin.addCases (fun _ ↦ 0) (fun j ↦ ξ₂ j))
      have hξ : ‖ξ‖ = ‖ξ₂‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add, ξ])
      have hBξ : ‖B ξ‖ = ‖B₂ ξ₂‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by simp [B, B₂, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add, ξ])
      have hb := B.le_opNorm ξ; rwa [hξ, hBξ] at hb

/-- The `(m, n)` operator space matrix norm on `H₁ →L[𝕜] H₂` is the operator norm of
`blockCLM T`. -/
@[simp] lemma matrixNorm_apply {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    (m n : ℕ) (T : Matrix (Fin m) (Fin n) (H₁ →L[𝕜] H₂)) :
    OperatorSpace.matrixNorm 𝕜 m n T = ‖blockCLM T‖ := rfl

end ContinuousLinearMap

namespace Submodule

/-- Every `𝕜`-submodule `S` of an operator space `E` inherits an induced operator space structure
via entrywise inclusion `S.subtype`. -/
noncomputable instance instOperatorSpace {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E]
    (S : Submodule 𝕜 E) : OperatorSpace 𝕜 S where
  matrixNorm m n x := OperatorSpace.matrixNorm 𝕜 m n (x.map S.subtype)
  matrixNorm_one_one v := by
    change OperatorSpace.matrixNorm 𝕜 1 1 (Matrix.of fun _ _ ↦ (v : E)) = ‖v‖
    rw [OperatorSpace.matrixNorm_one_one, Submodule.norm_coe]
  matrixNorm_add_le x y := by
    rw [Matrix.map_add _ (map_add _)]; exact OperatorSpace.matrixNorm_add_le _ _
  matrixNorm_smul c x := by
    rw [Matrix.map_smul _ c (map_smul _ c), OperatorSpace.matrixNorm_smul]
  ruan_bimodule_le α x β := by
    rw [Matrix.map_opBimodule]; exact OperatorSpace.ruan_bimodule_le α (x.map S.subtype) β
  ruan_blockDiag x y := by rw [Matrix.map_finBlockDiag, OperatorSpace.ruan_blockDiag]

/-- The `(m, n)` operator space matrix norm on a `𝕜`-submodule `S` is computed via entrywise
inclusion `S.subtype` into `E`. -/
@[simp] lemma matrixNorm_apply {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E]
    (S : Submodule 𝕜 E) (m n : ℕ) (x : Matrix (Fin m) (Fin n) S) :
    OperatorSpace.matrixNorm 𝕜 m n x = OperatorSpace.matrixNorm 𝕜 m n (x.map S.subtype) := rfl

end Submodule

namespace Prod

/-- Binary `ℓ∞` product of two operator spaces over `𝕜`. -/
noncomputable instance instOperatorSpace {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [OperatorSpace 𝕜 F] :
    OperatorSpace 𝕜 (E × F) where
  matrixNorm m n x :=
    max (OperatorSpace.matrixNorm 𝕜 m n (x.map (LinearMap.fst 𝕜 E F)))
      (OperatorSpace.matrixNorm 𝕜 m n (x.map (LinearMap.snd 𝕜 E F)))
  matrixNorm_one_one p := by
    change max (OperatorSpace.matrixNorm 𝕜 1 1 (Matrix.of fun _ _ ↦ p.1))
      (OperatorSpace.matrixNorm 𝕜 1 1 (Matrix.of fun _ _ ↦ p.2)) = ‖p‖
    rw [OperatorSpace.matrixNorm_one_one, OperatorSpace.matrixNorm_one_one, ← Prod.norm_def]
  matrixNorm_add_le x y := by
    rw [Matrix.map_add _ (map_add _), Matrix.map_add _ (map_add _)]
    exact max_le
      ((OperatorSpace.matrixNorm_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((OperatorSpace.matrixNorm_add_le _ _).trans
        (add_le_add (le_max_right _ _) (le_max_right _ _)))
  matrixNorm_smul c x := by
    rw [Matrix.map_smul _ c (map_smul _ c), Matrix.map_smul _ c (map_smul _ c),
      OperatorSpace.matrixNorm_smul, OperatorSpace.matrixNorm_smul,
      ← mul_max_of_nonneg _ _ (norm_nonneg c)]
  ruan_bimodule_le α x β := by
    rw [Matrix.map_opBimodule, Matrix.map_opBimodule]
    exact max_le
      ((OperatorSpace.ruan_bimodule_le α _ β).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (Matrix.l2OpNorm_nonneg α))
        (Matrix.l2OpNorm_nonneg β)))
      ((OperatorSpace.ruan_bimodule_le α _ β).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (Matrix.l2OpNorm_nonneg α))
        (Matrix.l2OpNorm_nonneg β)))
  ruan_blockDiag x y := by
    rw [Matrix.map_finBlockDiag, Matrix.map_finBlockDiag, OperatorSpace.ruan_blockDiag,
      OperatorSpace.ruan_blockDiag, max_max_max_comm]

/-- The `(m, n)` operator space matrix norm on `E × F` is the maximum of the matrix norms of
the coordinate projections. -/
@[simp] lemma matrixNorm_apply {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [OperatorSpace 𝕜 F]
    (m n : ℕ) (x : Matrix (Fin m) (Fin n) (E × F)) :
    OperatorSpace.matrixNorm 𝕜 m n x =
      max (OperatorSpace.matrixNorm 𝕜 m n (x.map Prod.fst))
        (OperatorSpace.matrixNorm 𝕜 m n (x.map Prod.snd)) := rfl

end Prod

namespace Pi

section

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  [∀ i, OperatorSpace 𝕜 (E i)]

/-- Finite `ℓ∞` product of a family of operator spaces over `𝕜`, formulated via `Finset.univ.sup`
in `ℝ≥0` so that empty index types require no extra hypotheses. -/
noncomputable instance instOperatorSpace : OperatorSpace 𝕜 (∀ i, E i) where
  matrixNorm m n x :=
    NNReal.toReal (Finset.univ.sup fun i : ι ↦
      OperatorSpace.nnMatrixNorm 𝕜 m n (x.map (LinearMap.proj i : (∀ i, E i) →ₗ[𝕜] E i)))
  matrixNorm_one_one f := by
    rw [Pi.norm_def]; congr 1
    exact Finset.sup_congr rfl fun i _ ↦ NNReal.eq (OperatorSpace.matrixNorm_one_one (f i))
  matrixNorm_add_le x y := by
    let p := fun i : ι ↦ (LinearMap.proj i : (∀ j, E j) →ₗ[𝕜] E i)
    rw [← NNReal.coe_add, NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ ↦ ?_
    rw [Matrix.map_add _ (map_add _)]
    exact le_trans (by exact_mod_cast OperatorSpace.matrixNorm_add_le (𝕜 := 𝕜) _ _)
      (add_le_add (Finset.le_sup (f := fun j ↦ OperatorSpace.nnMatrixNorm 𝕜 _ _ (x.map (p j)))
          (Finset.mem_univ i))
        (Finset.le_sup (f := fun j ↦ OperatorSpace.nnMatrixNorm 𝕜 _ _ (y.map (p j)))
          (Finset.mem_univ i)))
  matrixNorm_smul {m n} c x := by
    let p := fun i : ι ↦ (LinearMap.proj i : (∀ j, E j) →ₗ[𝕜] E i)
    change NNReal.toReal _ = (‖c‖₊ : ℝ) * NNReal.toReal _
    rw [← NNReal.coe_mul]; congr 1
    have hsmul : ∀ i : ι, OperatorSpace.nnMatrixNorm 𝕜 m n ((c • x).map (p i)) =
        ‖c‖₊ * OperatorSpace.nnMatrixNorm 𝕜 m n (x.map (p i)) := fun i ↦ NNReal.eq <| by
      rw [Matrix.map_smul _ c (map_smul _ c)]
      exact OperatorSpace.matrixNorm_smul c _
    refine le_antisymm (Finset.sup_le fun i _ ↦ hsmul i ▸ mul_le_mul_of_nonneg_left
      (Finset.le_sup (f := fun j ↦ OperatorSpace.nnMatrixNorm 𝕜 m n (x.map (p j)))
        (Finset.mem_univ i)) (zero_le : 0 ≤ ‖c‖₊)) ?_
    rcases (Finset.univ : Finset ι).eq_empty_or_nonempty with he | hne
    · simp [he]
    · obtain ⟨i, hi_m, hi_eq⟩ := Finset.exists_mem_eq_sup Finset.univ hne
        (fun j ↦ OperatorSpace.nnMatrixNorm 𝕜 m n (x.map (p j)))
      rw [hi_eq, ← hsmul i]
      exact Finset.le_sup (f := fun j ↦ OperatorSpace.nnMatrixNorm 𝕜 m n ((c • x).map (p j))) hi_m
  ruan_bimodule_le α x β := by
    let p := fun i : ι ↦ (LinearMap.proj i : (∀ j, E j) →ₗ[𝕜] E i)
    let nα : ℝ≥0 := ⟨Matrix.l2OpNorm α, Matrix.l2OpNorm_nonneg α⟩
    let nβ : ℝ≥0 := ⟨Matrix.l2OpNorm β, Matrix.l2OpNorm_nonneg β⟩
    change NNReal.toReal _ ≤ (nα : ℝ) * NNReal.toReal _ * (nβ : ℝ)
    rw [← NNReal.coe_mul, ← NNReal.coe_mul, NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ ↦ ?_
    rw [Matrix.map_opBimodule]
    have hi : OperatorSpace.nnMatrixNorm 𝕜 _ _ (Matrix.opBimodule α (x.map (p i)) β) ≤
        nα * OperatorSpace.nnMatrixNorm 𝕜 _ _ (x.map (p i)) * nβ := by
      exact_mod_cast OperatorSpace.ruan_bimodule_le α _ β
    exact hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Finset.le_sup (f := fun j ↦ OperatorSpace.nnMatrixNorm 𝕜 _ _ (x.map (p j)))
        (Finset.mem_univ i)) (zero_le : 0 ≤ nα)) (zero_le : 0 ≤ nβ))
  ruan_blockDiag {m₁ m₂ n₁ n₂} x y := by
    let p := fun i : ι ↦ (LinearMap.proj i : (∀ j, E j) →ₗ[𝕜] E i)
    rw [← NNReal.coe_max]; congr 1
    have hbd : ∀ i : ι, OperatorSpace.nnMatrixNorm 𝕜 (m₁ + m₂) (n₁ + n₂)
        ((Matrix.finBlockDiag x y).map (p i)) =
        max (OperatorSpace.nnMatrixNorm 𝕜 m₁ n₁ (x.map (p i)))
          (OperatorSpace.nnMatrixNorm 𝕜 m₂ n₂ (y.map (p i))) := fun i ↦ NNReal.eq <| by
      rw [Matrix.map_finBlockDiag, OperatorSpace.coe_nnMatrixNorm, OperatorSpace.ruan_blockDiag,
        NNReal.coe_max]; rfl
    refine le_antisymm (Finset.sup_le fun i hi ↦ ?_) (max_le ?_ ?_)
    · rw [hbd i]; exact max_le_max
        (Finset.le_sup (f := fun j ↦ OperatorSpace.nnMatrixNorm 𝕜 m₁ n₁ (x.map (p j))) hi)
        (Finset.le_sup (f := fun j ↦ OperatorSpace.nnMatrixNorm 𝕜 m₂ n₂ (y.map (p j))) hi)
    · refine Finset.sup_le fun i hi ↦ (le_max_left _ _).trans (hbd i ▸ Finset.le_sup
        (f := fun j ↦ OperatorSpace.nnMatrixNorm 𝕜 _ _ ((Matrix.finBlockDiag x y).map (p j))) hi)
    · refine Finset.sup_le fun i hi ↦ (le_max_right _ _).trans (hbd i ▸ Finset.le_sup
        (f := fun j ↦ OperatorSpace.nnMatrixNorm 𝕜 _ _ ((Matrix.finBlockDiag x y).map (p j))) hi)

/-- The `(m, n)` operator space matrix norm on a finite product `∀ i, E i` is the supremum of
the coordinate matrix norms in `ℝ≥0`. -/
@[simp] lemma matrixNorm_apply (m n : ℕ) (x : Matrix (Fin m) (Fin n) (∀ i, E i)) :
    OperatorSpace.matrixNorm 𝕜 m n x =
      NNReal.toReal (Finset.univ.sup fun i : ι ↦
        OperatorSpace.nnMatrixNorm 𝕜 m n (x.map fun f ↦ f i)) := rfl

/-- Coordinate projection of an `ℓ∞` product matrix is contractive in `OperatorSpace.matrixNorm`. -/
lemma matrixNorm_proj_le {m n : ℕ} (x : Matrix (Fin m) (Fin n) (∀ i, E i)) (i : ι) :
    OperatorSpace.matrixNorm 𝕜 m n (x.map fun f ↦ f i) ≤ OperatorSpace.matrixNorm 𝕜 m n x := by
  rw [matrixNorm_apply, ← OperatorSpace.coe_nnMatrixNorm (𝕜 := 𝕜), NNReal.coe_le_coe]
  exact Finset.le_sup
    (f := fun j : ι ↦ OperatorSpace.nnMatrixNorm 𝕜 m n (x.map fun f ↦ f j))
    (Finset.mem_univ i)

/-- Universal upper-bound property of `OperatorSpace.matrixNorm` on a finite `ℓ∞` product. -/
lemma matrixNorm_le_iff {m n : ℕ} (x : Matrix (Fin m) (Fin n) (∀ i, E i))
    {r : ℝ} (hr : 0 ≤ r) :
    OperatorSpace.matrixNorm 𝕜 m n x ≤ r ↔
      ∀ i, OperatorSpace.matrixNorm 𝕜 m n (x.map fun f ↦ f i) ≤ r := by
  let r₀ : ℝ≥0 := ⟨r, hr⟩
  have hr₀ : r = NNReal.toReal r₀ := rfl
  rw [matrixNorm_apply, hr₀, NNReal.coe_le_coe, Finset.sup_le_iff]
  exact ⟨fun h i ↦ by exact_mod_cast h i (Finset.mem_univ i),
    fun h i _ ↦ by exact_mod_cast h i⟩

end

end Pi

/-! ### Opposite Operator Space `OppositeOpSpace E` -/

/-- Type wrapper equipping an operator space `E` with its opposite operator space structure, whose
`(m, n)` matrix norm is the `(n, m)` matrix norm of the transposed matrix `(x.map ofOpposite)ᵀ` in
`E`. -/
@[ext]
structure OppositeOpSpace (E : Type*) where
  /-- Underlying element of `E`. -/
  ofOpposite : E

namespace OppositeOpSpace

section AlgebraNorm

variable {R 𝕜 E : Type*}

/-- Zero element of `OppositeOpSpace E`. -/
instance instZero [Zero E] : Zero (OppositeOpSpace E) := ⟨⟨0⟩⟩

/-- Addition on `OppositeOpSpace E`. -/
instance instAdd [Add E] : Add (OppositeOpSpace E) :=
  ⟨fun x y ↦ ⟨x.ofOpposite + y.ofOpposite⟩⟩

/-- Negation on `OppositeOpSpace E`. -/
instance instNeg [Neg E] : Neg (OppositeOpSpace E) := ⟨fun x ↦ ⟨-x.ofOpposite⟩⟩

/-- Subtraction on `OppositeOpSpace E`. -/
instance instSub [Sub E] : Sub (OppositeOpSpace E) :=
  ⟨fun x y ↦ ⟨x.ofOpposite - y.ofOpposite⟩⟩

/-- Scalar multiplication on `OppositeOpSpace E`. -/
instance instSMul [SMul R E] : SMul R (OppositeOpSpace E) := ⟨fun c x ↦ ⟨c • x.ofOpposite⟩⟩

/-- Unwrapping the zero element of `OppositeOpSpace E` yields `0 : E`. -/
@[simp] lemma ofOpposite_zero [Zero E] : (0 : OppositeOpSpace E).ofOpposite = 0 := rfl

/-- Unwrapping a sum in `OppositeOpSpace E` distributes over addition. -/
@[simp] lemma ofOpposite_add [Add E] (x y : OppositeOpSpace E) :
    (x + y).ofOpposite = x.ofOpposite + y.ofOpposite := rfl

/-- Unwrapping a negation in `OppositeOpSpace E` commutes with negation. -/
@[simp] lemma ofOpposite_neg [Neg E] (x : OppositeOpSpace E) :
    (-x).ofOpposite = -x.ofOpposite := rfl

/-- Unwrapping a difference in `OppositeOpSpace E` distributes over subtraction. -/
@[simp] lemma ofOpposite_sub [Sub E] (x y : OppositeOpSpace E) :
    (x - y).ofOpposite = x.ofOpposite - y.ofOpposite := rfl

/-- Unwrapping a scalar multiple in `OppositeOpSpace E` commutes with scalar multiplication. -/
@[simp] lemma ofOpposite_smul [SMul R E] (c : R) (x : OppositeOpSpace E) :
    (c • x).ofOpposite = c • x.ofOpposite := rfl

/-- Additive commutative monoid structure on `OppositeOpSpace E`. -/
instance instAddCommMonoid [AddCommMonoid E] : AddCommMonoid (OppositeOpSpace E) :=
  Function.Injective.addCommMonoid ofOpposite (fun _ _ ↦ OppositeOpSpace.ext) rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive commutative group structure on `OppositeOpSpace E`. -/
instance instAddCommGroup [AddCommGroup E] : AddCommGroup (OppositeOpSpace E) :=
  Function.Injective.addCommGroup ofOpposite (fun _ _ ↦ OppositeOpSpace.ext) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Module structure on `OppositeOpSpace E`. -/
instance instModule [Semiring R] [AddCommMonoid E] [Module R E] : Module R (OppositeOpSpace E) :=
  Function.Injective.module R ⟨⟨ofOpposite, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ OppositeOpSpace.ext) (fun _ _ ↦ rfl)

/-- Induced normed additive group structure on `OppositeOpSpace E`. -/
noncomputable instance instNormedAddCommGroup [NormedAddCommGroup E] :
    NormedAddCommGroup (OppositeOpSpace E) :=
  NormedAddCommGroup.induced (OppositeOpSpace E) E
    (⟨⟨ofOpposite, rfl⟩, fun _ _ ↦ rfl⟩ : OppositeOpSpace E →+ E) (fun _ _ ↦ OppositeOpSpace.ext)

/-- Unwrapping an element of `OppositeOpSpace E` preserves its norm. -/
@[simp] lemma norm_ofOpposite [NormedAddCommGroup E] (x : OppositeOpSpace E) :
    ‖x.ofOpposite‖ = ‖x‖ := rfl

/-- Normed space structure on `OppositeOpSpace E`. -/
noncomputable instance instNormedSpace [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    NormedSpace 𝕜 (OppositeOpSpace E) where
  norm_smul_le c x := norm_smul_le c x.ofOpposite

/-- Canonical `𝕜`-linear isometric equivalence between a normed space `E` and `OppositeOpSpace E`
at the underlying Banach-space level `(1, 1)`. -/
def toOpposite [Semiring 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] :
    E ≃ₗᵢ[𝕜] OppositeOpSpace E :=
  { toFun := mk, invFun := ofOpposite, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, norm_map' := fun _ ↦ rfl }

/-- Applying `ofOpposite` after `toOpposite` recovers the original element of `E`. -/
@[simp] lemma ofOpposite_toOpposite [Semiring 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] (v : E) :
    (toOpposite (𝕜 := 𝕜) v).ofOpposite = v := rfl

/-- Applying `toOpposite` after `ofOpposite` recovers the original element of
`OppositeOpSpace E`. -/
@[simp] lemma toOpposite_ofOpposite [Semiring 𝕜] [NormedAddCommGroup E] [Module 𝕜 E]
    (x : OppositeOpSpace E) : toOpposite (𝕜 := 𝕜) x.ofOpposite = x := rfl

/-- The inverse of `toOpposite` evaluates to `ofOpposite`. -/
@[simp] lemma toOpposite_symm_apply [Semiring 𝕜] [NormedAddCommGroup E] [Module 𝕜 E]
    (x : OppositeOpSpace E) : (toOpposite (𝕜 := 𝕜) (E := E)).symm x = x.ofOpposite := rfl

/-- Canonical `𝕜`-linear isometric equivalence between `E` and
`OppositeOpSpace (OppositeOpSpace E)`. -/
noncomputable def doubleOppositeEquiv [Semiring 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] :
    E ≃ₗᵢ[𝕜] OppositeOpSpace (OppositeOpSpace E) :=
  (toOpposite (𝕜 := 𝕜) (E := E)).trans (toOpposite (𝕜 := 𝕜) (E := OppositeOpSpace E))

/-- Evaluation of `doubleOppositeEquiv` as two applications of `toOpposite`. -/
@[simp] lemma doubleOppositeEquiv_apply [Semiring 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] (v : E) :
    doubleOppositeEquiv (𝕜 := 𝕜) v = toOpposite (𝕜 := 𝕜) (toOpposite (𝕜 := 𝕜) v) := rfl

/-- Evaluation of the inverse of `doubleOppositeEquiv` as two applications of `ofOpposite`. -/
@[simp] lemma doubleOppositeEquiv_symm_apply [Semiring 𝕜] [NormedAddCommGroup E] [Module 𝕜 E]
    (z : OppositeOpSpace (OppositeOpSpace E)) :
    (doubleOppositeEquiv (𝕜 := 𝕜)).symm z = z.ofOpposite.ofOpposite := rfl

/-- Completeness of `OppositeOpSpace E` inherited from `[CompleteSpace E]`. -/
instance instCompleteSpace [NormedAddCommGroup E] [CompleteSpace E] :
    CompleteSpace (OppositeOpSpace E) :=
  ((toOpposite (𝕜 := ℕ) (E := E)).isometry.isUniformInducing.completeSpace_congr
    (toOpposite (𝕜 := ℕ) (E := E)).surjective).mp inferInstance

end AlgebraNorm

/-- Opposite operator space structure on `OppositeOpSpace E`, with `(m, n)` matrix norm given by
the `(n, m)` matrix norm of `(x.map ofOpposite)ᵀ` in `E`. -/
noncomputable instance instOperatorSpace {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E] :
    OperatorSpace 𝕜 (OppositeOpSpace E) where
  matrixNorm m n x :=
    OperatorSpace.matrixNorm 𝕜 n m (x.map (toOpposite (𝕜 := 𝕜) (E := E)).symm)ᵀ
  matrixNorm_one_one v := by
    change OperatorSpace.matrixNorm 𝕜 1 1 (Matrix.of fun _ _ ↦ v.ofOpposite) = ‖v‖
    rw [OperatorSpace.matrixNorm_one_one, norm_ofOpposite]
  matrixNorm_add_le x y := by
    rw [Matrix.map_add _ (map_add _), Matrix.transpose_add]
    exact OperatorSpace.matrixNorm_add_le _ _
  matrixNorm_smul c x := by
    rw [Matrix.map_smul _ c (map_smul _ c), Matrix.transpose_smul, OperatorSpace.matrixNorm_smul]
  ruan_bimodule_le α x β := by
    rw [Matrix.map_opBimodule, Matrix.transpose_opBimodule]
    refine (OperatorSpace.ruan_bimodule_le βᵀ _ αᵀ).trans ?_
    rw [Matrix.l2OpNorm_transpose, Matrix.l2OpNorm_transpose]; exact le_of_eq (by ring)
  ruan_blockDiag x y := by
    rw [Matrix.map_finBlockDiag, Matrix.transpose_finBlockDiag, OperatorSpace.ruan_blockDiag]

/-- The `(m, n)` operator space matrix norm on `OppositeOpSpace E` equals the `(n, m)` matrix
norm of the transposed unwrapped matrix in `E`. -/
@[simp] lemma matrixNorm_apply {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E]
    (m n : ℕ) (x : Matrix (Fin m) (Fin n) (OppositeOpSpace E)) :
    OperatorSpace.matrixNorm 𝕜 m n x =
      OperatorSpace.matrixNorm 𝕜 n m (x.map ofOpposite)ᵀ := rfl

/-- Double-opposite involution `(Eᵒᵖ)ᵒᵖ = E` holds identically at every matrix level `(m, n)`. -/
theorem matrixNorm_doubleOpposite {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E]
    (m n : ℕ) (x : Matrix (Fin m) (Fin n) E) :
    OperatorSpace.matrixNorm 𝕜 m n (x.map (toOpposite (𝕜 := 𝕜) ∘ toOpposite (𝕜 := 𝕜))) =
      OperatorSpace.matrixNorm 𝕜 m n x := rfl

end OppositeOpSpace

/-! ### Concrete `2 × 2` Scalar Matrix Computations and Separation Witnesses -/

namespace OperatorSpace

/-- On `2 × 2` scalar matrices over `𝕜`, the identity matrix has operator-space norm `1`. -/
theorem matrixNorm_fin_two_one_eq_one (𝕜 : Type*) [RCLike 𝕜] :
    matrixNorm 𝕜 2 2 (1 : Matrix (Fin 2) (Fin 2) 𝕜) = 1 := by
  rw [matrixNorm_self, Matrix.l2OpNorm_one]

/-- On `2 × 2` scalar matrices over `𝕜`, the rank-one all-ones matrix `J₂` has operator-space
norm `2`. -/
theorem matrixNorm_fin_two_ones_eq_two (𝕜 : Type*) [RCLike 𝕜] :
    matrixNorm 𝕜 2 2 (Matrix.of fun (_ _ : Fin 2) ↦ (1 : 𝕜)) = 2 := by
  simpa using Matrix.l2OpNorm_ones (𝕜 := 𝕜) 2

/-- Explicit `2 × 2` separation witness showing that on `𝕜` the `2 × 2` identity matrix (`‖1‖ = 1`)
and the `2 × 2` all-ones matrix (`‖J₂‖ = 2`) have identical maximum entry norm `1`, distinct
operator-space norms `1 ≠ 2`, and `‖J₂‖ = 2` lies strictly between its maximum entry norm `1` and
its `ℓ¹` entry-sum bound `4`. -/
theorem exists_fin_two_matrixNorm_strict_bounds (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (A B : Matrix (Fin 2) (Fin 2) 𝕜),
      (∀ i j, ‖A i j‖ ≤ 1) ∧ (∀ i j, ‖B i j‖ = 1) ∧
      matrixNorm 𝕜 2 2 A = 1 ∧ matrixNorm 𝕜 2 2 B = 2 ∧
      matrixNorm 𝕜 2 2 B < ∑ i, ∑ j, ‖B i j‖ := by
  refine ⟨1, Matrix.of fun _ _ ↦ 1, ?_, fun _ _ ↦ by simp, matrixNorm_fin_two_one_eq_one 𝕜,
    matrixNorm_fin_two_ones_eq_two 𝕜, ?_⟩
  · intro i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · rw [matrixNorm_fin_two_ones_eq_two]; norm_num

end OperatorSpace

namespace OppositeOpSpace

/-- On the `2`-dimensional Hilbert dual space `E = (EuclideanSpace 𝕜 (Fin 2) →L[𝕜] 𝕜)`, the
canonical Banach-space linear isometry `toOpposite : E ≃ₗᵢ[𝕜] OppositeOpSpace E` fails to preserve
`(1, 2)` matrix norms (`√2` in `E` versus `1` in `OppositeOpSpace E`), witnessing that operator
space structure is strictly finer than Banach space norm and is sensitive to transposition. -/
theorem exists_matrixNorm_toOpposite_ne (𝕜 : Type*) [RCLike 𝕜] :
    ∃ x : Matrix (Fin 1) (Fin 2) (EuclideanSpace 𝕜 (Fin 2) →L[𝕜] 𝕜),
      OperatorSpace.matrixNorm 𝕜 1 2 (x.map (toOpposite (𝕜 := 𝕜))) ≠
        OperatorSpace.matrixNorm 𝕜 1 2 x := by
  let E := EuclideanSpace 𝕜 (Fin 2) →L[𝕜] 𝕜
  let x : Matrix (Fin 1) (Fin 2) E :=
    Matrix.of fun _ j ↦ PiLp.proj 2 (fun _ : Fin 2 ↦ 𝕜) j
  refine ⟨x, ?_⟩
  have hop : OperatorSpace.matrixNorm 𝕜 1 2 (x.map (toOpposite (𝕜 := 𝕜))) ≤ 1 := by
    rw [OppositeOpSpace.matrixNorm_apply, ContinuousLinearMap.matrixNorm_apply]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ ?_
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, x]
  have hrow : (1 : ℝ) < OperatorSpace.matrixNorm 𝕜 1 2 x := by
    rw [ContinuousLinearMap.matrixNorm_apply]
    let e₀ : EuclideanSpace 𝕜 (Fin 2) := PiLp.single 2 0 1
    let e₁ : EuclideanSpace 𝕜 (Fin 2) := PiLp.single 2 1 1
    let ξ : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace 𝕜 (Fin 2)) := WithLp.toLp 2 ![e₀, e₁]
    have hξ : ‖ξ‖ ^ 2 = 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      have h0 : ‖e₀‖ = 1 := by simp [e₀]
      have h1 : ‖e₁‖ = 1 := by simp [e₁]
      change ‖e₀‖ ^ 2 + ‖e₁‖ ^ 2 = 2; rw [h0, h1]; norm_num
    have hBξ : ‖ContinuousLinearMap.blockCLM x ξ‖ = 2 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
      have hval : ContinuousLinearMap.blockCLM x ξ 0 = (2 : 𝕜) := by
        simp [Fin.sum_univ_two, x, ξ, e₀, e₁, one_add_one_eq_two]
      rw [hval, RCLike.norm_ofNat]
    have hle := (ContinuousLinearMap.blockCLM x).le_opNorm ξ
    rw [hBξ] at hle
    nlinarith [norm_nonneg (ContinuousLinearMap.blockCLM x), norm_nonneg ξ]
  linarith

end OppositeOpSpace
