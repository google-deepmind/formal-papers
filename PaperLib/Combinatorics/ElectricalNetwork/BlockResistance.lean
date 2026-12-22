/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fintype.Quotient

/-!
# Block-Diagonal Decompositions, Induced Subnetworks, and Componentwise Resistance

Block-diagonal matrix decomposition for `Matrix.hermitianPseudoInverse`,
`Matrix.hermitianRangeProj`, and `CFC.sqrt`, induced resistor subnetworks on isolated vertex
subsets, partition gluing, and exact connected-component decompositions of Dirichlet energy,
Laplacian rank, and Moore–Penrose effective resistance.

## Main declarations

- `ElectricalNetwork.blockDiagTwo`: assembly of a `V × V` real matrix from blocks on `S` and `Sᶜ`,
  with multiplication, conjugate-transpose, Hermitian, and positive-semidefiniteness laws.
- `ElectricalNetwork.hermitianPseudoInverse_blockDiagTwo`,
  `ElectricalNetwork.hermitianRangeProj_blockDiagTwo`,
  `ElectricalNetwork.cfc_sqrt_blockDiagTwo`,
  `ElectricalNetwork.hermitianPseudoInverse_apply_of_block`,
  `ElectricalNetwork.hermitianPseudoInverse_eq_zero_of_block`,
  `ElectricalNetwork.hermitianRangeProj_apply_of_block`,
  `ElectricalNetwork.cfc_sqrt_apply_of_block`: block-diagonal invariance of the Moore–Penrose
  pseudoinverse, orthogonal range projector, and matrix square root.
- `ElectricalNetwork.ResistorNetwork.induce`, `ResistorNetwork.IsIsolated`,
  `ResistorNetwork.induce_supportGraph`, `ResistorNetwork.isIsolated_reachableSet`,
  `ResistorNetwork.induce_connected_of_reachableSet`,
  `ResistorNetwork.isIsolated_connectedComponent`,
  `ResistorNetwork.induce_connected_of_connectedComponent`: induced subnetworks and isolated
  (component-closed) vertex subsets.
- `ResistorNetwork.laplacianMatrix_induce_apply`,
  `ResistorNetwork.laplacianMatrix_induce_eq_submatrix`,
  `ResistorNetwork.hermitianPseudoInverse_induce_apply`,
  `ResistorNetwork.hermitianPseudoInverse_eq_zero_of_isIsolated`,
  `ResistorNetwork.mpEffectiveResistance_induce`,
  `ResistorNetwork.mpEffectiveResistance_eq_diag_add_of_isIsolated`,
  `ResistorNetwork.effectiveResistance_induce`: restriction invariance of Laplacians,
  pseudoinverses, and effective resistances on isolated subsets.
- `ResistorNetwork.glue`, `ResistorNetwork.isIsolated_glue_fiber`,
  `ResistorNetwork.induce_glue_fiber`, `ResistorNetwork.mpEffectiveResistance_glue`,
  `ResistorNetwork.glue_induce_eq_self`: gluing disjoint-fiber resistor networks along a partition.
- `ResistorNetwork.dirichletEnergy_eq_sum_fibers`, `ResistorNetwork.foster_sum_eq_sum_fibers`,
  `ResistorNetwork.rank_laplacianMatrix_eq_sum_fibers`,
  `ResistorNetwork.dirichletEnergy_eq_sum_components`,
  `ResistorNetwork.foster_eq_card_sub_card_components`,
  `ResistorNetwork.rank_laplacianMatrix_eq_card_sub_card_components`: additive decomposition over
  partitions and canonical connected components (`rank(L_N) = |V| - c(G_N)` and Foster's theorem
  for arbitrary disconnected networks).
- `ElectricalNetwork.exists_two_component_four_vertex_witness`: concrete `Fin 4` witness with
  two nontrivial components plus non-isolated subset counterexample `{0}`.
-/

@[expose] public section

open scoped Matrix MatrixOrder

namespace ElectricalNetwork

/-! ### 1. Block-Diagonal Matrix Decomposition for `L⁺`, `L L⁺`, and `CFC.sqrt` -/

section BlockDiag

variable {V : Type*}

/-- Assemble a `V × V` real matrix block-diagonally from blocks on `S` and `Sᶜ`. -/
def blockDiagTwo (S : Set V) [DecidablePred (· ∈ S)]
    (M₁ : Matrix S S ℝ) (M₂ : Matrix (Sᶜ : Set V) (Sᶜ : Set V) ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if hi : i ∈ S then
      if hj : j ∈ S then M₁ ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else
      if hj : j ∈ S then 0 else M₂ ⟨i, hi⟩ ⟨j, hj⟩

theorem blockDiagTwo_def (S : Set V) [DecidablePred (· ∈ S)]
    (M₁ : Matrix S S ℝ) (M₂ : Matrix (Sᶜ : Set V) (Sᶜ : Set V) ℝ) :
    blockDiagTwo S M₁ M₂ =
      Matrix.of fun i j ↦
        if hi : i ∈ S then if hj : j ∈ S then M₁ ⟨i, hi⟩ ⟨j, hj⟩ else 0
        else if hj : j ∈ S then 0 else M₂ ⟨i, hi⟩ ⟨j, hj⟩ := rfl

theorem blockDiagTwo_apply_mem_mem (S : Set V) [DecidablePred (· ∈ S)]
    (M₁ : Matrix S S ℝ) (M₂ : Matrix (Sᶜ : Set V) (Sᶜ : Set V) ℝ) {i j : V}
    (hi : i ∈ S) (hj : j ∈ S) :
    blockDiagTwo S M₁ M₂ i j = M₁ ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [blockDiagTwo_def, hi, hj]

theorem blockDiagTwo_apply_notMem_notMem (S : Set V) [DecidablePred (· ∈ S)]
    (M₁ : Matrix S S ℝ) (M₂ : Matrix (Sᶜ : Set V) (Sᶜ : Set V) ℝ) {i j : V}
    (hi : i ∉ S) (hj : j ∉ S) :
    blockDiagTwo S M₁ M₂ i j = M₂ ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [blockDiagTwo_def, hi, hj]

theorem blockDiagTwo_apply_mem_notMem (S : Set V) [DecidablePred (· ∈ S)]
    (M₁ : Matrix S S ℝ) (M₂ : Matrix (Sᶜ : Set V) (Sᶜ : Set V) ℝ) {i j : V}
    (hi : i ∈ S) (hj : j ∉ S) :
    blockDiagTwo S M₁ M₂ i j = 0 := by
  simp [blockDiagTwo_def, hi, hj]

theorem blockDiagTwo_apply_notMem_mem (S : Set V) [DecidablePred (· ∈ S)]
    (M₁ : Matrix S S ℝ) (M₂ : Matrix (Sᶜ : Set V) (Sᶜ : Set V) ℝ) {i j : V}
    (hi : i ∉ S) (hj : j ∈ S) :
    blockDiagTwo S M₁ M₂ i j = 0 := by
  simp [blockDiagTwo_def, hi, hj]

/-- Conjugate transpose acts blockwise on `blockDiagTwo`. -/
theorem conjTranspose_blockDiagTwo (S : Set V) [DecidablePred (· ∈ S)]
    (M₁ : Matrix S S ℝ) (M₂ : Matrix (Sᶜ : Set V) (Sᶜ : Set V) ℝ) :
    (blockDiagTwo S M₁ M₂)ᴴ = blockDiagTwo S M₁ᴴ M₂ᴴ := by
  ext i j
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [Matrix.conjTranspose_apply, blockDiagTwo_def, hi, hj]

/-- If both blocks are Hermitian, then `blockDiagTwo S M₁ M₂` is Hermitian. -/
theorem isHermitian_blockDiagTwo {S : Set V} [DecidablePred (· ∈ S)]
    {M₁ : Matrix S S ℝ} {M₂ : Matrix (Sᶜ : Set V) (Sᶜ : Set V) ℝ}
    (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian) :
    (blockDiagTwo S M₁ M₂).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_blockDiagTwo, h₁.eq, h₂.eq]

private lemma sum_eq_sum_subtype_add_compl [Fintype V] (S : Set V) [DecidablePred (· ∈ S)]
    (f : V → ℝ) :
    ∑ k : V, f k = (∑ k : S, f k.val) + ∑ k : (Sᶜ : Set V), f k.val := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S) f]
  congr 1
  · exact Finset.sum_subtype (Finset.univ.filter (· ∈ S)) (p := (· ∈ S))
      (fun _ ↦ by simp) f
  · exact Finset.sum_subtype (Finset.univ.filter (· ∉ S)) (p := (· ∈ (Sᶜ : Set V)))
      (fun _ ↦ by simp) f

/-- Matrix multiplication acts blockwise on `blockDiagTwo`. -/
theorem blockDiagTwo_mul [Fintype V] (S : Set V) [DecidablePred (· ∈ S)]
    (M₁ N₁ : Matrix S S ℝ) (M₂ N₂ : Matrix (Sᶜ : Set V) (Sᶜ : Set V) ℝ) :
    blockDiagTwo S M₁ M₂ * blockDiagTwo S N₁ N₂ = blockDiagTwo S (M₁ * N₁) (M₂ * N₂) := by
  ext i j
  rw [Matrix.mul_apply, sum_eq_sum_subtype_add_compl S]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · have h2 : ∑ k : (Sᶜ : Set V), blockDiagTwo S M₁ M₂ i k.val * blockDiagTwo S N₁ N₂ k.val j = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [blockDiagTwo_apply_mem_notMem S M₁ M₂ hi k.property,
          zero_mul]
    rw [h2, add_zero, blockDiagTwo_apply_mem_mem S _ _ hi hj, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [blockDiagTwo_apply_mem_mem S M₁ M₂ hi k.property, blockDiagTwo_apply_mem_mem S N₁ N₂
          k.property hj]
  · have h1 : ∑ k : S, blockDiagTwo S M₁ M₂ i k.val * blockDiagTwo S N₁ N₂ k.val j = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [blockDiagTwo_apply_mem_notMem S N₁ N₂ k.property hj,
          mul_zero]
    have h2 : ∑ k : (Sᶜ : Set V), blockDiagTwo S M₁ M₂ i k.val * blockDiagTwo S N₁ N₂ k.val j = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [blockDiagTwo_apply_mem_notMem S M₁ M₂ hi k.property,
          zero_mul]
    rw [h1, h2, add_zero, blockDiagTwo_apply_mem_notMem S _ _ hi hj]
  · have h1 : ∑ k : S, blockDiagTwo S M₁ M₂ i k.val * blockDiagTwo S N₁ N₂ k.val j = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [blockDiagTwo_apply_notMem_mem S M₁ M₂ hi k.property,
          zero_mul]
    have h2 : ∑ k : (Sᶜ : Set V), blockDiagTwo S M₁ M₂ i k.val * blockDiagTwo S N₁ N₂ k.val j = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [blockDiagTwo_apply_notMem_mem S N₁ N₂ k.property hj,
          mul_zero]
    rw [h1, h2, add_zero, blockDiagTwo_apply_notMem_mem S _ _ hi hj]
  · have h1 : ∑ k : S, blockDiagTwo S M₁ M₂ i k.val * blockDiagTwo S N₁ N₂ k.val j = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [blockDiagTwo_apply_notMem_mem S M₁ M₂ hi k.property,
          zero_mul]
    rw [h1, zero_add, blockDiagTwo_apply_notMem_notMem S _ _ hi hj, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [blockDiagTwo_apply_notMem_notMem S M₁ M₂ hi k.property,
        blockDiagTwo_apply_notMem_notMem S N₁ N₂ k.property hj]

/-- Quadratic form of `blockDiagTwo` splits additively across `S` and `Sᶜ`. -/
theorem dotProduct_blockDiagTwo_mulVec [Fintype V] (S : Set V) [DecidablePred (· ∈ S)]
    (M₁ : Matrix S S ℝ) (M₂ : Matrix (Sᶜ : Set V) (Sᶜ : Set V) ℝ) (x : V → ℝ) :
    x ⬝ᵥ (blockDiagTwo S M₁ M₂).mulVec x =
      (fun u : S ↦ x u.val) ⬝ᵥ M₁.mulVec (fun u : S ↦ x u.val) +
        (fun u : (Sᶜ : Set V) ↦ x u.val) ⬝ᵥ M₂.mulVec (fun u : (Sᶜ : Set V) ↦ x u.val) := by
  simp only [dotProduct, Matrix.mulVec]
  rw [sum_eq_sum_subtype_add_compl S]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ congrArg (x i.val * ·) ?_
    rw [sum_eq_sum_subtype_add_compl S]
    have h0 : ∑ k : (Sᶜ : Set V), blockDiagTwo S M₁ M₂ i.val k.val * x k.val = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [blockDiagTwo_apply_mem_notMem S M₁ M₂ i.property
          k.property, zero_mul]
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [blockDiagTwo_apply_mem_mem S M₁ M₂ i.property
        k.property]
  · refine Finset.sum_congr rfl fun i _ ↦ congrArg (x i.val * ·) ?_
    rw [sum_eq_sum_subtype_add_compl S]
    have h0 : ∑ k : S, blockDiagTwo S M₁ M₂ i.val k.val * x k.val = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [blockDiagTwo_apply_notMem_mem S M₁ M₂ i.property
          k.property, zero_mul]
    rw [h0, zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [blockDiagTwo_apply_notMem_notMem S M₁ M₂
        i.property k.property]

/-- If both blocks are positive semidefinite, then `blockDiagTwo S M₁ M₂` is positive
semidefinite. -/
theorem posSemidef_blockDiagTwo [Finite V] {S : Set V} [DecidablePred (· ∈ S)]
    {M₁ : Matrix S S ℝ} {M₂ : Matrix (Sᶜ : Set V) (Sᶜ : Set V) ℝ}
    (h₁ : M₁.PosSemidef) (h₂ : M₂.PosSemidef) :
    (blockDiagTwo S M₁ M₂).PosSemidef := by
  have := Fintype.ofFinite V
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_blockDiagTwo h₁.isHermitian h₂.isHermitian) fun x ↦ ?_
  rw [star_trivial, dotProduct_blockDiagTwo_mulVec]
  exact add_nonneg (by simpa only [star_trivial] using h₁.dotProduct_mulVec_nonneg _)
    (by simpa only [star_trivial] using h₂.dotProduct_mulVec_nonneg _)

/-- Every Hermitian matrix with zero cross-entries across `(S, Sᶜ)` decomposes as `blockDiagTwo`. -/
theorem eq_blockDiagTwo_of_isHermitian {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (S : Set V) [DecidablePred (· ∈ S)] (hblock : ∀ u ∈ S, ∀ v, v ∉ S → A u v = 0) :
    A = blockDiagTwo S (A.submatrix Subtype.val Subtype.val)
      (A.submatrix (Subtype.val : (Sᶜ : Set V) → V) Subtype.val) := by
  ext i j
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · simp [blockDiagTwo_apply_mem_mem, hi, hj]
  · rw [blockDiagTwo_apply_mem_notMem _ _ _ hi hj, hblock i hi j hj]
  · rw [blockDiagTwo_apply_notMem_mem _ _ _ hi hj]
    have hsym : A i j = A j i := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq.symm i) j
    rw [hsym, hblock j hj i hi]
  · simp [blockDiagTwo_apply_notMem_notMem, hi, hj]

/-- **Block-diagonal Moore–Penrose pseudoinverse theorem.** For Hermitian blocks `A₁, A₂`,
`(blockDiagTwo S A₁ A₂)⁺ = blockDiagTwo S A₁⁺ A₂⁺`. -/
theorem hermitianPseudoInverse_blockDiagTwo [Fintype V] [DecidableEq V]
    (S : Set V) [DecidablePred (· ∈ S)]
    {A₁ : Matrix S S ℝ} {A₂ : Matrix (Sᶜ : Set V) (Sᶜ : Set V) ℝ}
    (h₁ : A₁.IsHermitian) (h₂ : A₂.IsHermitian) :
    (blockDiagTwo S A₁ A₂).hermitianPseudoInverse =
      blockDiagTwo S A₁.hermitianPseudoInverse A₂.hermitianPseudoInverse := by
  symm
  refine Matrix.eq_hermitianPseudoInverse_of_penrose (isHermitian_blockDiagTwo h₁ h₂) ?_ ?_ ?_ ?_
  · rw [blockDiagTwo_mul, blockDiagTwo_mul, Matrix.mul_hermitianPseudoInverse_mul h₁,
      Matrix.mul_hermitianPseudoInverse_mul h₂]
  · rw [blockDiagTwo_mul, blockDiagTwo_mul, Matrix.hermitianPseudoInverse_mul_self_mul,
      Matrix.hermitianPseudoInverse_mul_self_mul]
  · rw [blockDiagTwo_mul]
    exact isHermitian_blockDiagTwo (Matrix.isHermitian_mul_hermitianPseudoInverse A₁)
      (Matrix.isHermitian_mul_hermitianPseudoInverse A₂)
  · rw [blockDiagTwo_mul]
    exact isHermitian_blockDiagTwo (Matrix.isHermitian_hermitianPseudoInverse_mul A₁)
      (Matrix.isHermitian_hermitianPseudoInverse_mul A₂)

/-- Block-diagonal invariance of the orthogonal range projector `A * A⁺`. -/
theorem hermitianRangeProj_blockDiagTwo [Fintype V] [DecidableEq V]
    (S : Set V) [DecidablePred (· ∈ S)]
    {A₁ : Matrix S S ℝ} {A₂ : Matrix (Sᶜ : Set V) (Sᶜ : Set V) ℝ}
    (h₁ : A₁.IsHermitian) (h₂ : A₂.IsHermitian) :
    (blockDiagTwo S A₁ A₂).hermitianRangeProj =
      blockDiagTwo S A₁.hermitianRangeProj A₂.hermitianRangeProj := by
  rw [Matrix.hermitianRangeProj_def, hermitianPseudoInverse_blockDiagTwo S h₁ h₂, blockDiagTwo_mul,
    ← Matrix.hermitianRangeProj_def, ← Matrix.hermitianRangeProj_def]

section
local instance instNonUnitalCFCMatrix {ι : Type*} [Fintype ι] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint := by
  classical
  infer_instance

/-- Block-diagonal invariance of the positive-semidefinite square root `CFC.sqrt`. -/
theorem cfc_sqrt_blockDiagTwo [Fintype V] (S : Set V) [DecidablePred (· ∈ S)]
    {A₁ : Matrix S S ℝ} {A₂ : Matrix (Sᶜ : Set V) (Sᶜ : Set V) ℝ}
    (h₁ : A₁.PosSemidef) (h₂ : A₂.PosSemidef) :
    CFC.sqrt (blockDiagTwo S A₁ A₂) = blockDiagTwo S (CFC.sqrt A₁) (CFC.sqrt A₂) := by
  classical
  set D := blockDiagTwo S (CFC.sqrt A₁) (CFC.sqrt A₂)
  have hD_psd : D.PosSemidef := posSemidef_blockDiagTwo
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A₁))
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A₂))
  have hsq : D * D = blockDiagTwo S A₁ A₂ := by
    rw [blockDiagTwo_mul, CFC.sqrt_mul_sqrt_self A₁ h₁.nonneg, CFC.sqrt_mul_sqrt_self A₂ h₂.nonneg]
  rw [← hsq, CFC.sqrt_mul_self D hD_psd.nonneg]

/-- Entrywise restriction of `A.hermitianPseudoInverse` to an isolated block `S`. -/
theorem hermitianPseudoInverse_apply_of_block [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) {S : Set V} [instS : Fintype S]
    (hblock : ∀ u ∈ S, ∀ v, v ∉ S → A u v = 0) (u v : S) :
    A.hermitianPseudoInverse u.val v.val =
      (A.submatrix (Subtype.val : S → V) Subtype.val).hermitianPseudoInverse u v := by
  classical
  obtain rfl := Subsingleton.elim instS (Subtype.fintype (· ∈ S))
  have hdeq : A = blockDiagTwo S (A.submatrix Subtype.val Subtype.val)
      (A.submatrix (Subtype.val : (Sᶜ : Set V) → V) Subtype.val) :=
    eq_blockDiagTwo_of_isHermitian hA S hblock
  have h1 : (A.submatrix (Subtype.val : S → V) Subtype.val).IsHermitian := hA.submatrix _
  have h2 : (A.submatrix (Subtype.val : (Sᶜ : Set V) → V) Subtype.val).IsHermitian := hA.submatrix _
  conv_lhs => rw [hdeq, hermitianPseudoInverse_blockDiagTwo S h1 h2]
  exact blockDiagTwo_apply_mem_mem S _ _ u.property v.property

/-- Off-block entries of `A.hermitianPseudoInverse` vanish whenever `A` is Hermitian and
block-diagonal across `(S, Sᶜ)`. -/
theorem hermitianPseudoInverse_eq_zero_of_block [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) {S : Set V}
    (hblock : ∀ u ∈ S, ∀ v, v ∉ S → A u v = 0) {u v : V} (hu : u ∈ S) (hv : v ∉ S) :
    A.hermitianPseudoInverse u v = 0 := by
  classical
  have hdeq := eq_blockDiagTwo_of_isHermitian hA S hblock
  conv_lhs => rw [hdeq, hermitianPseudoInverse_blockDiagTwo S (hA.submatrix _) (hA.submatrix _)]
  exact blockDiagTwo_apply_mem_notMem S _ _ hu hv

/-- Entrywise restriction of `A.hermitianRangeProj` to an isolated block `S`. -/
theorem hermitianRangeProj_apply_of_block [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) {S : Set V} [instS : Fintype S]
    (hblock : ∀ u ∈ S, ∀ v, v ∉ S → A u v = 0) (u v : S) :
    A.hermitianRangeProj u.val v.val =
      (A.submatrix (Subtype.val : S → V) Subtype.val).hermitianRangeProj u v := by
  classical
  obtain rfl := Subsingleton.elim instS (Subtype.fintype (· ∈ S))
  have hdeq := eq_blockDiagTwo_of_isHermitian hA S hblock
  conv_lhs => rw [hdeq, hermitianRangeProj_blockDiagTwo S (hA.submatrix _) (hA.submatrix _)]
  exact blockDiagTwo_apply_mem_mem S _ _ u.property v.property

/-- Entrywise restriction of `CFC.sqrt A` to an isolated block `S` for PSD `A`. -/
theorem cfc_sqrt_apply_of_block [Fintype V]
    {A : Matrix V V ℝ} (hA : A.PosSemidef) {S : Set V} [instS : Fintype S]
    (hblock : ∀ u ∈ S, ∀ v, v ∉ S → A u v = 0) (u v : S) :
    CFC.sqrt A u.val v.val =
      CFC.sqrt (A.submatrix (Subtype.val : S → V) Subtype.val) u v := by
  classical
  obtain rfl := Subsingleton.elim instS (Subtype.fintype (· ∈ S))
  have hdeq := eq_blockDiagTwo_of_isHermitian hA.isHermitian S hblock
  conv_lhs => rw [hdeq, cfc_sqrt_blockDiagTwo S (hA.submatrix _) (hA.submatrix _)]
  exact blockDiagTwo_apply_mem_mem S _ _ u.property v.property

/-- Off-block entries of `CFC.sqrt A` vanish for PSD block-diagonal `A`. -/
theorem cfc_sqrt_eq_zero_of_block [Fintype V]
    {A : Matrix V V ℝ} (hA : A.PosSemidef) {S : Set V}
    (hblock : ∀ u ∈ S, ∀ v, v ∉ S → A u v = 0) {u v : V} (hu : u ∈ S) (hv : v ∉ S) :
    CFC.sqrt A u v = 0 := by
  classical
  have hdeq := eq_blockDiagTwo_of_isHermitian hA.isHermitian S hblock
  conv_lhs => rw [hdeq, cfc_sqrt_blockDiagTwo S (hA.submatrix _) (hA.submatrix _)]
  exact blockDiagTwo_apply_mem_notMem S _ _ hu hv

end

end BlockDiag

/-! ### 2. Induced Subnetworks and Isolated Vertex Subsets -/

namespace ResistorNetwork

variable {V : Type*}

/-- Induced resistor subnetwork on a subset `S ⊆ V`. -/
def induce (N : ResistorNetwork V) (S : Set V) : ResistorNetwork S where
  conductance u v := N.conductance u.val v.val
  conductance_nonneg u v := N.conductance_nonneg u.val v.val
  conductance_symm u v := N.conductance_symm u.val v.val
  conductance_self u := N.conductance_self u.val

theorem induce_def (N : ResistorNetwork V) (S : Set V) :
    N.induce S =
      { conductance := fun u v ↦ N.conductance u.val v.val
        conductance_nonneg := fun u v ↦ N.conductance_nonneg u.val v.val
        conductance_symm := fun u v ↦ N.conductance_symm u.val v.val
        conductance_self := fun u ↦ N.conductance_self u.val } := rfl

@[simp, grind =]
theorem induce_conductance (N : ResistorNetwork V) (S : Set V) (u v : S) :
    (N.induce S).conductance u v = N.conductance u.val v.val := rfl

/-- Support graph of an induced subnetwork equals the induced subgraph of `N.supportGraph`. -/
theorem induce_supportGraph (N : ResistorNetwork V) (S : Set V) :
    (N.induce S).supportGraph = N.supportGraph.induce S := rfl

/-- A subset `S ⊆ V` is isolated (a union of connected components) in `N` if no positive
conductance crosses between `S` and `Sᶜ`. -/
def IsIsolated (N : ResistorNetwork V) (S : Set V) : Prop :=
  ∀ u ∈ S, ∀ v, v ∉ S → N.conductance u v = 0

theorem isIsolated_def (N : ResistorNetwork V) (S : Set V) :
    N.IsIsolated S ↔ ∀ u ∈ S, ∀ v, v ∉ S → N.conductance u v = 0 := Iff.rfl

@[simp, grind =]
theorem isIsolated_iff (N : ResistorNetwork V) (S : Set V) :
    N.IsIsolated S ↔ ∀ u ∈ S, ∀ v, v ∉ S → N.conductance u v = 0 := Iff.rfl

theorem isIsolated_empty (N : ResistorNetwork V) : N.IsIsolated ∅ := fun _ h ↦ h.elim

theorem isIsolated_univ (N : ResistorNetwork V) : N.IsIsolated Set.univ :=
  fun _ _ v hv ↦ absurd (Set.mem_univ v) hv

/-- Symmetry of isolation: if `S` is isolated, conductances from `Sᶜ` to `S` also vanish. -/
theorem IsIsolated.compl {N : ResistorNetwork V} {S : Set V} (hS : N.IsIsolated S) :
    N.IsIsolated Sᶜ := fun u hu v hv ↦ by
  rw [N.conductance_symm]; exact hS v (not_not.mp hv) u hu

/-- Union of two isolated subsets is isolated. -/
theorem IsIsolated.union {N : ResistorNetwork V} {S T : Set V}
    (hS : N.IsIsolated S) (hT : N.IsIsolated T) : N.IsIsolated (S ∪ T) := fun u hu v hv ↦ by
  rcases hu with hu | hu
  · exact hS u hu v (fun h ↦ hv (Or.inl h))
  · exact hT u hu v (fun h ↦ hv (Or.inr h))

/-- Intersection of two isolated subsets is isolated. -/
theorem IsIsolated.inter {N : ResistorNetwork V} {S T : Set V}
    (hS : N.IsIsolated S) (hT : N.IsIsolated T) : N.IsIsolated (S ∩ T) := fun u hu v hv ↦ by
  by_cases hvs : v ∈ S
  · exact hT u hu.2 v (fun hvt ↦ hv ⟨hvs, hvt⟩)
  · exact hS u hu.1 v hvs

/-- An isolated subset is closed under reachability in `N.supportGraph`. -/
theorem IsIsolated.reachable_mem {N : ResistorNetwork V} {S : Set V} (hS : N.IsIsolated S)
    {u v : V} (hu : u ∈ S) (hreach : N.supportGraph.Reachable u v) : v ∈ S := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => exact hu
  | @cons a b _ hadj _ ih =>
    refine ih ?_
    by_contra hb
    exact (show 0 < N.conductance a b from hadj).ne' (hS a hu b hb)

/-- On an isolated subset `S`, reachability in `N.induce S` coincides with reachability in `N`. -/
theorem IsIsolated.induce_reachable_iff {N : ResistorNetwork V} {S : Set V} (hS : N.IsIsolated S)
    (u v : S) :
    (N.induce S).supportGraph.Reachable u v ↔ N.supportGraph.Reachable u.val v.val := by
  refine ⟨fun ⟨w⟩ ↦ ?_, fun ⟨w⟩ ↦ ?_⟩
  · change (N.supportGraph.induce S).Walk u v at w
    exact ⟨w.map (SimpleGraph.Embedding.induce S).toHom⟩
  · have hlift : ∀ {a b : V} (ha : a ∈ S) (hb : b ∈ S),
        N.supportGraph.Walk a b → (N.induce S).supportGraph.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b ha hb p
      induction p with
      | nil => exact SimpleGraph.Reachable.rfl
      | @cons x y _ hadj _ ih =>
        have hy : y ∈ S := hS.reachable_mem ha (SimpleGraph.Adj.reachable hadj)
        exact (SimpleGraph.Adj.reachable (show (N.induce S).supportGraph.Adj ⟨x, ha⟩ ⟨y, hy⟩ from
          hadj)).trans (ih hy hb)
    exact hlift u.property v.property w

/-- The connected component `{v | N.supportGraph.Reachable v₀ v}` of `v₀` is isolated. -/
theorem isIsolated_reachableSet (N : ResistorNetwork V) (v₀ : V) :
    N.IsIsolated {v : V | N.supportGraph.Reachable v₀ v} := fun u hu v hv ↦ by
  by_contra hne
  exact hv (hu.trans (SimpleGraph.Adj.reachable (lt_of_le_of_ne (N.conductance_nonneg u v)
    (Ne.symm hne))))

/-- Inducing `N` on the reachable set of `v₀` yields a connected resistor network. -/
theorem induce_connected_of_reachableSet (N : ResistorNetwork V) (v₀ : V) :
    (N.induce {v : V | N.supportGraph.Reachable v₀ v}).Connected := by
  have : Nonempty {v : V | N.supportGraph.Reachable v₀ v} := ⟨⟨v₀, SimpleGraph.Reachable.rfl⟩⟩
  exact SimpleGraph.Connected.mk fun u v ↦
    ((N.isIsolated_reachableSet v₀).induce_reachable_iff u v).mpr (u.property.symm.trans v.property)

/-- Every canonical `SimpleGraph.ConnectedComponent` fiber of `N.supportGraph` is isolated. -/
theorem isIsolated_connectedComponent (N : ResistorNetwork V)
    (c : N.supportGraph.ConnectedComponent) :
    N.IsIsolated {v : V | N.supportGraph.connectedComponentMk v = c} := fun u hu v hv ↦ by
  by_contra hne
  have hpos : 0 < N.conductance u v :=
    lt_of_le_of_ne (N.conductance_nonneg u v) (Ne.symm hne)
  exact hv (by
    change N.supportGraph.connectedComponentMk v = c
    rw [← hu]; exact (SimpleGraph.ConnectedComponent.eq.mpr
      (SimpleGraph.Adj.reachable hpos)).symm)

/-- Inducing `N` on any canonical `ConnectedComponent` yields a connected resistor network. -/
theorem induce_connected_of_connectedComponent (N : ResistorNetwork V)
    (c : N.supportGraph.ConnectedComponent) :
    (N.induce {v : V | N.supportGraph.connectedComponentMk v = c}).Connected := by
  induction c using Quot.ind with
  | _ v₀ =>
    have : Nonempty {v : V | N.supportGraph.connectedComponentMk v =
        Quot.mk N.supportGraph.Reachable v₀} := ⟨⟨v₀, rfl⟩⟩
    refine SimpleGraph.Connected.mk fun u v ↦
      ((N.isIsolated_connectedComponent _).induce_reachable_iff u v).mpr ?_
    exact SimpleGraph.ConnectedComponent.exact (u.property.trans v.property.symm)

section RestrictionInvariance

variable [Fintype V] [DecidableEq V]

/-- Cross-entries of `N.laplacianMatrix` vanish across any isolated subset `S`. -/
theorem laplacianMatrix_eq_zero_of_isIsolated {N : ResistorNetwork V} {S : Set V}
    (hS : N.IsIsolated S) {u v : V} (hu : u ∈ S) (hv : v ∉ S) :
    N.laplacianMatrix u v = 0 := by
  have huv : u ≠ v := fun h ↦ hv (h ▸ hu)
  rw [laplacianMatrix_apply_ne N huv, hS u hu v hv, neg_zero]

/-- Cross-entries from `Sᶜ` to `S` also vanish. -/
theorem laplacianMatrix_eq_zero_of_isIsolated_right {N : ResistorNetwork V} {S : Set V}
    (hS : N.IsIsolated S) {u v : V} (hu : u ∉ S) (hv : v ∈ S) :
    N.laplacianMatrix u v = 0 :=
  laplacianMatrix_eq_zero_of_isIsolated hS.compl hu (not_not.mpr hv)

/-- On an isolated subset `S`, `(N.induce S).laplacianMatrix` matches `N.laplacianMatrix`
entrywise. -/
theorem laplacianMatrix_induce_apply {N : ResistorNetwork V} {S : Set V} [instS : Fintype S]
    (hS : N.IsIsolated S) (u v : S) :
    (N.induce S).laplacianMatrix u v = N.laplacianMatrix u.val v.val := by
  classical
  obtain rfl := Subsingleton.elim instS (Subtype.fintype (· ∈ S))
  simp only [laplacianMatrix_apply, induce_conductance, Subtype.ext_iff]
  split_ifs with h
  · rw [sum_eq_sum_subtype_add_compl S]
    have h0 : ∑ k : (Sᶜ : Set V), N.conductance u.val k.val = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hS u.val u.property k.val k.property
    rw [h0, add_zero]
  · rfl

/-- On an isolated subset `S`, `(N.induce S).laplacianMatrix` is the principal submatrix of
`N.laplacianMatrix`. -/
theorem laplacianMatrix_induce_eq_submatrix {N : ResistorNetwork V} {S : Set V} [Fintype S]
    (hS : N.IsIsolated S) :
    (N.induce S).laplacianMatrix = N.laplacianMatrix.submatrix Subtype.val Subtype.val := by
  ext u v; exact laplacianMatrix_induce_apply hS u v

/-- On an isolated subset `S`, the Moore–Penrose pseudoinverse `L_N⁺` restricts to `(L_{N|S})⁺`. -/
theorem hermitianPseudoInverse_induce_apply {N : ResistorNetwork V} {S : Set V} [Fintype S]
    (hS : N.IsIsolated S) (u v : S) :
    N.laplacianMatrix.hermitianPseudoInverse u.val v.val =
      (N.induce S).laplacianMatrix.hermitianPseudoInverse u v := by
  rw [laplacianMatrix_induce_eq_submatrix hS]
  exact hermitianPseudoInverse_apply_of_block N.isHermitian_laplacianMatrix
    (fun _ ha _ hb ↦ laplacianMatrix_eq_zero_of_isIsolated hS ha hb) u v

/-- Cross-entries of `L_N⁺` vanish between an isolated subset `S` and `Sᶜ`. -/
theorem hermitianPseudoInverse_eq_zero_of_isIsolated {N : ResistorNetwork V} {S : Set V}
    (hS : N.IsIsolated S) {u v : V} (hu : u ∈ S) (hv : v ∉ S) :
    N.laplacianMatrix.hermitianPseudoInverse u v = 0 :=
  hermitianPseudoInverse_eq_zero_of_block N.isHermitian_laplacianMatrix
    (fun _ ha _ hb ↦ laplacianMatrix_eq_zero_of_isIsolated hS ha hb) hu hv

/-- On an isolated subset `S`, the range projector `L_N * L_N⁺` restricts to
`(L_{N|S}) * (L_{N|S})⁺`. -/
theorem hermitianRangeProj_induce_apply {N : ResistorNetwork V} {S : Set V} [Fintype S]
    (hS : N.IsIsolated S) (u v : S) :
    N.laplacianMatrix.hermitianRangeProj u.val v.val =
      (N.induce S).laplacianMatrix.hermitianRangeProj u v := by
  rw [laplacianMatrix_induce_eq_submatrix hS]
  exact hermitianRangeProj_apply_of_block N.isHermitian_laplacianMatrix
    (fun _ ha _ hb ↦ laplacianMatrix_eq_zero_of_isIsolated hS ha hb) u v

/-- On an isolated subset `S`, `CFC.sqrt L_N⁺` restricts to `CFC.sqrt (L_{N|S})⁺`. -/
theorem cfc_sqrt_hermitianPseudoInverse_induce_apply {N : ResistorNetwork V} {S : Set V}
    [Fintype S] (hS : N.IsIsolated S) (u v : S) :
    CFC.sqrt N.laplacianMatrix.hermitianPseudoInverse u.val v.val =
      CFC.sqrt (N.induce S).laplacianMatrix.hermitianPseudoInverse u v := by
  have hsub : N.laplacianMatrix.hermitianPseudoInverse.submatrix (Subtype.val : S → V) Subtype.val =
      (N.induce S).laplacianMatrix.hermitianPseudoInverse := by
    ext a b; exact hermitianPseudoInverse_induce_apply hS a b
  rw [← hsub]
  exact cfc_sqrt_apply_of_block
    (Matrix.posSemidef_hermitianPseudoInverse N.posSemidef_laplacianMatrix)
    (fun _ ha _ hb ↦ hermitianPseudoInverse_eq_zero_of_isIsolated hS ha hb) u v

/-- **Restriction invariance of Moore–Penrose effective resistance.** For any isolated subset `S`
and `u, v : S`, `N.mpEffectiveResistance u.1 v.1 = (N.induce S).mpEffectiveResistance u v`. -/
theorem mpEffectiveResistance_induce {N : ResistorNetwork V} {S : Set V} [Fintype S]
    (hS : N.IsIsolated S) (u v : S) :
    N.mpEffectiveResistance u.val v.val = (N.induce S).mpEffectiveResistance u v := by
  rw [mpEffectiveResistance_eq_entry, mpEffectiveResistance_eq_entry,
    hermitianPseudoInverse_induce_apply hS u u, hermitianPseudoInverse_induce_apply hS v v,
    hermitianPseudoInverse_induce_apply hS u v]

/-- Across an isolated cut `(S, Sᶜ)`, the Moore–Penrose effective resistance splits as the sum
of diagonal entries `(L_N⁺)_{u, u} + (L_N⁺)_{v, v}`. -/
theorem mpEffectiveResistance_eq_diag_add_of_isIsolated {N : ResistorNetwork V} {S : Set V}
    (hS : N.IsIsolated S) {u v : V} (hu : u ∈ S) (hv : v ∉ S) :
    N.mpEffectiveResistance u v =
      N.laplacianMatrix.hermitianPseudoInverse u u +
        N.laplacianMatrix.hermitianPseudoInverse v v := by
  rw [mpEffectiveResistance_eq_entry, hermitianPseudoInverse_eq_zero_of_isIsolated hS hu hv,
    mul_zero, sub_zero]

omit [DecidableEq V] in
/-- On an isolated subset `S`, Thomson's `effectiveResistance` agrees with `(N.induce S)` on
reachable pairs. -/
theorem effectiveResistance_induce {N : ResistorNetwork V} {S : Set V} [Fintype S]
    (hS : N.IsIsolated S) {u v : S} (hreach : N.supportGraph.Reachable u.val v.val) :
    N.effectiveResistance u.val v.val = (N.induce S).effectiveResistance u v := by
  classical
  rw [← mpEffectiveResistance_eq_effectiveResistance hreach,
    ← mpEffectiveResistance_eq_effectiveResistance ((hS.induce_reachable_iff u v).mpr hreach)]
  exact mpEffectiveResistance_induce hS u v

end RestrictionInvariance

/-! ### 3. Partition Gluing and Componentwise Decomposition -/

section GlueAndComponents

variable {κ : Type*}

/-- Glue a family of resistor networks on the disjoint fibers `{v : V // f v = k}` of a partition
map `f : V → κ`. -/
def glue [DecidableEq κ] (f : V → κ) (Ns : ∀ k : κ, ResistorNetwork {v : V // f v = k}) :
    ResistorNetwork V where
  conductance u v :=
    if h : f u = f v then (Ns (f u)).conductance ⟨u, rfl⟩ ⟨v, h.symm⟩ else 0
  conductance_nonneg u v := by
    split_ifs with h
    · exact (Ns (f u)).conductance_nonneg _ _
    · exact le_rfl
  conductance_symm u v := by
    split_ifs with h1 h2 h2
    · have hsym : ∀ {k₁ k₂ : κ} (hk : k₁ = k₂) (hu : f u = k₁) (hv : f v = k₂),
          (Ns k₁).conductance ⟨u, hu⟩ ⟨v, hv.trans hk.symm⟩ =
            (Ns k₂).conductance ⟨v, hv⟩ ⟨u, hu.trans hk⟩ := by
        rintro k _ rfl hu hv; exact (Ns k).conductance_symm ⟨u, hu⟩ ⟨v, hv⟩
      exact hsym h1 rfl rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  conductance_self u := by simp [(Ns (f u)).conductance_self]

theorem glue_conductance [DecidableEq κ] (f : V → κ)
    (Ns : ∀ k : κ, ResistorNetwork {v : V // f v = k}) (u v : V) :
    (glue f Ns).conductance u v =
      if h : f u = f v then (Ns (f u)).conductance ⟨u, rfl⟩ ⟨v, h.symm⟩ else 0 := rfl

theorem glue_conductance_of_eq [DecidableEq κ] (f : V → κ)
    (Ns : ∀ k : κ, ResistorNetwork {v : V // f v = k}) {u v : V} (h : f u = f v) :
    (glue f Ns).conductance u v = (Ns (f u)).conductance ⟨u, rfl⟩ ⟨v, h.symm⟩ := by
  simp [glue_conductance, h]

theorem glue_conductance_same [DecidableEq κ] (f : V → κ)
    (Ns : ∀ k : κ, ResistorNetwork {v : V // f v = k}) {k : κ}
    (u v : {x : V // f x = k}) :
    (glue f Ns).conductance u.val v.val = (Ns k).conductance u v := by
  rcases u with ⟨u, rfl⟩
  rcases v with ⟨v, hv⟩
  exact glue_conductance_of_eq f Ns hv.symm

theorem glue_conductance_of_ne [DecidableEq κ] (f : V → κ)
    (Ns : ∀ k : κ, ResistorNetwork {v : V // f v = k}) {u v : V} (h : f u ≠ f v) :
    (glue f Ns).conductance u v = 0 := by
  simp [glue_conductance, h]

/-- Every fiber `{v | f v = k}` is isolated in `glue f Ns`. -/
theorem isIsolated_glue_fiber [DecidableEq κ] (f : V → κ)
    (Ns : ∀ k : κ, ResistorNetwork {v : V // f v = k}) (k : κ) :
    (glue f Ns).IsIsolated {v : V | f v = k} := fun _ hu _ hv ↦
  glue_conductance_of_ne f Ns (fun heq ↦ hv (heq.symm.trans hu))

/-- Inducing `glue f Ns` on fiber `k` recovers `Ns k` identically. -/
theorem induce_glue_fiber [DecidableEq κ] (f : V → κ)
    (Ns : ∀ k : κ, ResistorNetwork {v : V // f v = k}) (k : κ) :
    (glue f Ns).induce {v : V | f v = k} = Ns k := by
  ext u v; exact glue_conductance_same f Ns u v

/-- Moore–Penrose effective resistance inside a fiber of `glue f Ns` equals that of `Ns k`. -/
theorem mpEffectiveResistance_glue [Fintype V] [DecidableEq V] [DecidableEq κ] (f : V → κ)
    (Ns : ∀ k : κ, ResistorNetwork {v : V // f v = k}) (k : κ)
    [Fintype {v : V // f v = k}] (u v : {x : V // f x = k}) :
    (glue f Ns).mpEffectiveResistance u.val v.val = (Ns k).mpEffectiveResistance u v := by
  have h := mpEffectiveResistance_induce (isIsolated_glue_fiber f Ns k) u v
  rw [induce_glue_fiber] at h
  exact h

/-- Gluing the induced fiber networks of `N` reconstructs `N` whenever every fiber is isolated. -/
theorem glue_induce_eq_self [DecidableEq κ] (f : V → κ) (N : ResistorNetwork V)
    (hiso : ∀ k : κ, N.IsIsolated {v : V | f v = k}) :
    glue f (fun k ↦ N.induce {v : V | f v = k}) = N := by
  ext u v
  by_cases h : f u = f v
  · rw [glue_conductance_of_eq f _ h]; rfl
  · rw [glue_conductance_of_ne f _ h]; exact (hiso (f u) u rfl v (Ne.symm h)).symm

private lemma sum_prod_eq_sum_fibers [Fintype V] [Fintype κ] [DecidableEq κ] (f : V → κ)
    (g : V → V → ℝ) (hzero : ∀ u v : V, f u ≠ f v → g u v = 0) :
    ∑ i : V, ∑ j : V, g i j =
      ∑ k : κ, ∑ i : {v : V | f v = k}, ∑ j : {v : V | f v = k}, g i.val j.val := by
  classical
  have houter := (Fintype.sum_fiberwise f (fun i ↦ ∑ j : V, g i j)).symm
  rw [houter]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner := (Fintype.sum_fiberwise f (fun j ↦ g i.val j)).symm
  rw [hinner]
  refine Finset.sum_eq_single k (fun m _ hmk ↦ ?_) (fun hk ↦ absurd (Finset.mem_univ k) hk)
  exact Finset.sum_eq_zero fun j _ ↦ hzero i.val j.val fun heq ↦
    hmk ((j.property.symm.trans heq.symm).trans i.property)

/-- Additive splitting of Dirichlet energy over any isolated partition `f : V → κ`. -/
theorem dirichletEnergy_eq_sum_fibers [Fintype V] [Fintype κ] [DecidableEq κ] (f : V → κ)
    (N : ResistorNetwork V) (hiso : ∀ k : κ, N.IsIsolated {v : V | f v = k}) (φ : V → ℝ) :
    N.dirichletEnergy φ =
      ∑ k : κ, (N.induce {v : V | f v = k}).dirichletEnergy (fun u ↦ φ u.val) := by
  classical
  simp_rw [dirichletEnergy_eq_half_sum_sq, induce_conductance, ← Finset.mul_sum]
  congr 1
  exact sum_prod_eq_sum_fibers f (fun i j ↦ N.conductance i j * (φ i - φ j) ^ 2)
    fun u v hne ↦ by rw [hiso (f u) u rfl v (Ne.symm hne), zero_mul]

/-- Additive splitting of the Foster resistance sum over any isolated partition `f : V → κ`. -/
theorem foster_sum_eq_sum_fibers [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ]
    (f : V → κ) (N : ResistorNetwork V) (hiso : ∀ k : κ, N.IsIsolated {v : V | f v = k}) :
    (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, N.conductance i j * N.mpEffectiveResistance i j =
      ∑ k : κ, (1 / 2 : ℝ) *
        ∑ i : {v : V | f v = k}, ∑ j : {v : V | f v = k},
          (N.induce {v : V | f v = k}).conductance i j *
            (N.induce {v : V | f v = k}).mpEffectiveResistance i j := by
  classical
  rw [← Finset.mul_sum]
  congr 1
  rw [sum_prod_eq_sum_fibers f (fun i j ↦ N.conductance i j * N.mpEffectiveResistance i j)
    (fun u v hne ↦ by rw [hiso (f u) u rfl v (Ne.symm hne), zero_mul])]
  refine Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [induce_conductance, mpEffectiveResistance_induce (hiso k) i j]

/-- Additive splitting of Laplacian rank over any isolated partition `f : V → κ`. -/
theorem rank_laplacianMatrix_eq_sum_fibers [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ]
    (f : V → κ) (N : ResistorNetwork V) (hiso : ∀ k : κ, N.IsIsolated {v : V | f v = k}) :
    N.laplacianMatrix.rank = ∑ k : κ, (N.induce {v : V | f v = k}).laplacianMatrix.rank := by
  classical
  have h := foster_sum_eq_sum_fibers f N hiso
  simp_rw [foster_eq_rank] at h
  exact Nat.cast_injective (R := ℝ) (by rw [Nat.cast_sum]; exact h)

/-- Inside any canonical connected component `c`, `mpEffectiveResistance` agrees with the
induced component network. -/
theorem mpEffectiveResistance_connectedComponent [Fintype V] [DecidableEq V]
    (N : ResistorNetwork V) (c : N.supportGraph.ConnectedComponent)
    [Fintype {v : V | N.supportGraph.connectedComponentMk v = c}]
    (u v : {x : V | N.supportGraph.connectedComponentMk x = c}) :
    N.mpEffectiveResistance u.val v.val =
      (N.induce {x : V | N.supportGraph.connectedComponentMk x = c}).mpEffectiveResistance u v :=
  mpEffectiveResistance_induce (N.isIsolated_connectedComponent c) u v

/-- Additive decomposition of Dirichlet energy over canonical connected components. -/
theorem dirichletEnergy_eq_sum_components [Fintype V] (N : ResistorNetwork V) (φ : V → ℝ)
    [Fintype N.supportGraph.ConnectedComponent] [DecidableEq N.supportGraph.ConnectedComponent] :
    N.dirichletEnergy φ =
      ∑ c : N.supportGraph.ConnectedComponent,
        (N.induce {v : V | N.supportGraph.connectedComponentMk v = c}).dirichletEnergy
          (fun u ↦ φ u.val) :=
  dirichletEnergy_eq_sum_fibers N.supportGraph.connectedComponentMk N
    N.isIsolated_connectedComponent φ

/-- **Exact Foster's theorem for arbitrary (possibly disconnected) networks:**
`(1 / 2) * ∑ i, ∑ j, c(i, j) * R_mp(i, j) = |V| - c(G_N)`. -/
theorem foster_eq_card_sub_card_components [Fintype V] [DecidableEq V] (N : ResistorNetwork V)
    [Fintype N.supportGraph.ConnectedComponent] :
    (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, N.conductance i j * N.mpEffectiveResistance i j =
      (Fintype.card V : ℝ) - (Fintype.card N.supportGraph.ConnectedComponent : ℝ) := by
  classical
  have h := foster_sum_eq_sum_fibers N.supportGraph.connectedComponentMk N
    N.isIsolated_connectedComponent
  have hcomp : ∀ c : N.supportGraph.ConnectedComponent,
      (1 / 2 : ℝ) *
        ∑ i : {v : V | N.supportGraph.connectedComponentMk v = c},
          ∑ j : {v : V | N.supportGraph.connectedComponentMk v = c},
            (N.induce {v : V | N.supportGraph.connectedComponentMk v = c}).conductance i j *
              (N.induce {v : V | N.supportGraph.connectedComponentMk v = c}).mpEffectiveResistance
                i j =
      (Fintype.card {v : V | N.supportGraph.connectedComponentMk v = c} : ℝ) - 1 := fun c ↦
    foster_mpEffectiveResistance_of_connected (N.induce_connected_of_connectedComponent c)
  simp_rw [hcomp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at h
  have hcard : ∑ c : N.supportGraph.ConnectedComponent,
      (Fintype.card {v : V | N.supportGraph.connectedComponentMk v = c} : ℝ) =
      (Fintype.card V : ℝ) := by
    have hnat : ∑ c : N.supportGraph.ConnectedComponent,
        Fintype.card {v : V // N.supportGraph.connectedComponentMk v = c} = Fintype.card V :=
      Fintype.card_sigma.symm.trans
        (Fintype.card_congr (Equiv.sigmaFiberEquiv N.supportGraph.connectedComponentMk))
    exact_mod_cast hnat
  rw [h, hcard]

/-- **Classical graph Laplacian rank theorem:** `rank(L_N) = |V| - c(G_N)`. -/
theorem rank_laplacianMatrix_eq_card_sub_card_components [Fintype V] [DecidableEq V]
    (N : ResistorNetwork V) [Fintype N.supportGraph.ConnectedComponent] :
    N.laplacianMatrix.rank = Fintype.card V - Fintype.card N.supportGraph.ConnectedComponent := by
  have hle : Fintype.card N.supportGraph.ConnectedComponent ≤ Fintype.card V :=
    Fintype.card_le_of_surjective N.supportGraph.connectedComponentMk Quot.exists_rep
  have hf := N.foster_eq_card_sub_card_components
  rw [foster_eq_rank] at hf
  exact Nat.cast_injective (R := ℝ) (by rw [Nat.cast_sub hle]; exact hf)

end GlueAndComponents

end ResistorNetwork

/-! ### 4. Concrete Two-Component `Fin 4` Witness and Sharpness Counterexample -/

section Witnesses

/-- Concrete `Fin 4` two-component witness with unit-conductance edges `{0, 1}` and `{2, 3}`:
- `S := {0, 1}` is isolated (`N.IsIsolated S` and `N.IsIsolated Sᶜ`);
- `L_N⁺` is block-diagonal (`L_N⁺ 0 2 = 0`);
- `N.mpEffectiveResistance 0 1 = (N.induce S).mpEffectiveResistance ⟨0, _⟩ ⟨1, _⟩ = 1`;
- `N.mpEffectiveResistance 2 3 = 1`;
- cross-component resistance `N.mpEffectiveResistance 0 2 = 1 / 2`;
- `N.laplacianMatrix.rank = 2 = 4 - 2`;
- `{0}` fails `IsIsolated` (`¬ N.IsIsolated {0}`). -/
theorem exists_two_component_four_vertex_witness :
    ∃ N : ResistorNetwork (Fin 4),
      let S : Set (Fin 4) := {0, 1}
      N.IsIsolated S ∧ N.IsIsolated Sᶜ ∧ ¬ N.IsIsolated ({(0 : Fin 4)}) ∧
      N.laplacianMatrix.hermitianPseudoInverse 0 2 = 0 ∧
      N.mpEffectiveResistance 0 1 = 1 ∧
      N.mpEffectiveResistance 0 1 =
        (N.induce S).mpEffectiveResistance ⟨0, by simp [S]⟩ ⟨1, by simp [S]⟩ ∧
      N.mpEffectiveResistance 2 3 = 1 ∧
      N.mpEffectiveResistance 0 2 = 1 / 2 ∧
      N.laplacianMatrix.rank = 2 := by
  let c : Fin 4 → Fin 4 → ℝ := fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1 else 0
  let N : ResistorNetwork (Fin 4) :=
    { conductance := c
      conductance_nonneg := fun i j ↦ by dsimp only [c]; split_ifs <;> norm_num
      conductance_symm := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [c]
      conductance_self := fun i ↦ by fin_cases i <;> simp [c] }
  let S : Set (Fin 4) := {0, 1}
  have hS : N.IsIsolated S := fun u hu v hv ↦ by
    fin_cases u <;> fin_cases v <;> simp [S, N, c] at hu hv ⊢
  have hnot0 : ¬ N.IsIsolated ({(0 : Fin 4)}) := fun h ↦ by
    have h01 := h 0 rfl 1 (by decide)
    simp [N, c] at h01
  have hsq : N.laplacianMatrix * N.laplacianMatrix = (2 : ℝ) • N.laplacianMatrix := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [N, c, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four,
        ResistorNetwork.laplacianMatrix_apply] <;> norm_num
  have hpinv : N.laplacianMatrix.hermitianPseudoInverse = (1 / 4 : ℝ) • N.laplacianMatrix := by
    symm
    refine Matrix.eq_hermitianPseudoInverse_of_penrose N.isHermitian_laplacianMatrix ?_ ?_ ?_ ?_
    · rw [Matrix.mul_smul, Matrix.smul_mul, hsq, Matrix.smul_mul, hsq, smul_smul, smul_smul]
      norm_num
    · rw [Matrix.smul_mul, Matrix.mul_smul, hsq, Matrix.smul_mul, Matrix.smul_mul, hsq,
        smul_smul, smul_smul, smul_smul]
      norm_num
    · rw [Matrix.mul_smul, hsq, smul_smul, Matrix.IsHermitian, Matrix.conjTranspose_smul,
        star_trivial, N.isHermitian_laplacianMatrix.eq]
    · rw [Matrix.smul_mul, hsq, smul_smul, Matrix.IsHermitian, Matrix.conjTranspose_smul,
        star_trivial, N.isHermitian_laplacianMatrix.eq]
  have h02 : N.laplacianMatrix.hermitianPseudoInverse 0 2 = 0 :=
    N.hermitianPseudoInverse_eq_zero_of_isIsolated hS (by simp [S]) (by simp [S])
  have hmp01 : N.mpEffectiveResistance 0 1 = 1 := by
    rw [ResistorNetwork.mpEffectiveResistance_eq_entry, hpinv]
    simp only [N, c, Matrix.smul_apply, smul_eq_mul, ResistorNetwork.laplacianMatrix_apply,
      Fin.sum_univ_four]; norm_num
  have hmp23 : N.mpEffectiveResistance 2 3 = 1 := by
    rw [ResistorNetwork.mpEffectiveResistance_eq_entry, hpinv]
    simp only [N, c, Matrix.smul_apply, smul_eq_mul, ResistorNetwork.laplacianMatrix_apply,
      Fin.sum_univ_four]; norm_num
  have hmp02 : N.mpEffectiveResistance 0 2 = 1 / 2 := by
    rw [ResistorNetwork.mpEffectiveResistance_eq_diag_add_of_isIsolated hS
      (by simp [S]) (by simp [S]), hpinv]
    simp only [N, c, Matrix.smul_apply, smul_eq_mul, ResistorNetwork.laplacianMatrix_apply,
      Fin.sum_univ_four]; norm_num
  have hrank : N.laplacianMatrix.rank = 2 := by
    have htr : (N.laplacianMatrix * N.laplacianMatrix.hermitianPseudoInverse).trace = 2 := by
      rw [hpinv, Matrix.mul_smul, hsq, smul_smul, Matrix.trace_smul, smul_eq_mul,
        ResistorNetwork.trace_laplacianMatrix]
      simp only [N, c, Fin.sum_univ_four]; norm_num
    rw [ResistorNetwork.trace_laplacianMatrix_rangeProj] at htr
    exact_mod_cast htr
  exact ⟨N, hS, hS.compl, hnot0, h02, hmp01,
    N.mpEffectiveResistance_induce hS ⟨0, by simp [S]⟩ ⟨1, by simp [S]⟩, hmp23, hmp02, hrank⟩

end Witnesses

end ElectricalNetwork

end
