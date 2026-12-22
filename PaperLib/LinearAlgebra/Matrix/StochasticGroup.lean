/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The Stochastic Group over a Commutative Ring

This module formalizes the subgroups $RS_n(R)$ and $CS_n(R)$ of invertible $n \times n$ matrices
over a commutative ring $R$ whose row sums (respectively, column sums) equal $1$, together with
the inverse-transpose group isomorphism between them and the surjectivity of the row-sum map
from $\mathrm{GL}_n(K)$ onto $K^n \setminus \{0\}$ over a field $K$ when $n$ is nonempty, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Matrix.rowSumOneSubgroup`: the subgroup of `Matrix.GeneralLinearGroup n R` consisting of
  invertible matrices $M$ satisfying $M \cdot \mathbf{1} = \mathbf{1}$.
* `Matrix.colSumOneSubgroup`: the subgroup of `Matrix.GeneralLinearGroup n R` consisting of
  invertible matrices $M$ satisfying $\mathbf{1} \cdot M = \mathbf{1}$.
* `Matrix.rowSumOneSubgroupMulEquivColSumOneSubgroup`: the group isomorphism
  `rowSumOneSubgroup n R ≃* colSumOneSubgroup n R` given by inverse transposition
  $M \mapsto (M^{-1})^{\mathsf{T}}$.

## Main results

* `Matrix.mem_rowSumOneSubgroup`, `Matrix.mem_colSumOneSubgroup`,
  `Matrix.mem_rowSumOneSubgroup_iff_sum`, `Matrix.mem_colSumOneSubgroup_iff_sum`,
  `Matrix.rowSumOneSubgroup_mulVec_one`, `Matrix.one_vecMul_colSumOneSubgroup`: membership
  characterizations and row/column-sum vector identities for `rowSumOneSubgroup` and
  `colSumOneSubgroup`.
* `PaperLib.Matrix.rowSumOneSubgroupMulEquivColSumOneSubgroup_apply`,
  `PaperLib.Matrix.rowSumOneSubgroupMulEquivColSumOneSubgroup_symm_apply`: matrix-entry
  evaluation rules for the inverse-transpose isomorphism and its inverse.
* `Matrix.exists_gl_mulVec_one_eq`: over a field $K$ with `[Nonempty n]`, a vector
  $\alpha : n \to K$ equals $M \cdot \mathbf{1}$ for some $M \in \mathrm{GL}_n(K)$ if and only
  if $\alpha \ne 0$.

## References

* D. G. Poole, *The Stochastic Group*, Amer. Math. Monthly **102** (1995), 798–801.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  ISBN 978-0-521-54823-6, `doi:10.1017/cbo9781139020411`.
* S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics, Springer New York, 2002,
  ISBN 978-0-387-95385-4, `doi:10.1007/978-1-4613-0041-0`.
* Dali Zangurashvili, *The criteria for the uniqueness of a weight homomorphism of a baric
  algebra*, arXiv:2412.04612 (2024) (source licensed under CC BY 4.0).

## Tags

stochastic group, general linear group, row sum, column sum, inverse transpose
-/

public section

namespace Matrix

section CommRing

/-- The subgroup of `Matrix.GeneralLinearGroup n R` consisting of invertible matrices whose rows
sum to `1` (`M.val *ᵥ 1 = 1`). -/
def rowSumOneSubgroup (n R : Type*) [Fintype n] [DecidableEq n] [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup n R) where
  carrier := {M | M.val *ᵥ 1 = 1}
  one_mem' := by
    change (1 : Matrix n n R) *ᵥ 1 = 1
    exact Matrix.one_mulVec 1
  mul_mem' {M N} hM hN := by
    change (M.val * N.val) *ᵥ 1 = 1
    rw [← Matrix.mulVec_mulVec, hN, hM]
  inv_mem' {M} hM := by
    change (M⁻¹).val *ᵥ 1 = 1
    conv_lhs => rw [← hM]
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

/-- The subgroup of `Matrix.GeneralLinearGroup n R` consisting of invertible matrices whose columns
sum to `1` (`1 ᵥ* M.val = 1`). -/
def colSumOneSubgroup (n R : Type*) [Fintype n] [DecidableEq n] [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup n R) where
  carrier := {M | 1 ᵥ* M.val = 1}
  one_mem' := by
    change 1 ᵥ* (1 : Matrix n n R) = 1
    exact Matrix.vecMul_one 1
  mul_mem' {M N} hM hN := by
    change 1 ᵥ* (M.val * N.val) = 1
    rw [← Matrix.vecMul_vecMul, hM, hN]
  inv_mem' {M} hM := by
    change 1 ᵥ* (M⁻¹).val = 1
    conv_lhs => rw [← hM]
    rw [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one]

section Lemmas

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Membership in `rowSumOneSubgroup n R` unfolds to `M.val *ᵥ 1 = 1`. -/
@[simp]
lemma mem_rowSumOneSubgroup {M : Matrix.GeneralLinearGroup n R} :
    M ∈ rowSumOneSubgroup n R ↔ M.val *ᵥ 1 = 1 :=
  Iff.rfl

/-- Membership in `colSumOneSubgroup n R` unfolds to `1 ᵥ* M.val = 1`. -/
@[simp]
lemma mem_colSumOneSubgroup {M : Matrix.GeneralLinearGroup n R} :
    M ∈ colSumOneSubgroup n R ↔ 1 ᵥ* M.val = 1 :=
  Iff.rfl

/-- An invertible matrix lies in `rowSumOneSubgroup n R` iff every row sums to `1`. -/
lemma mem_rowSumOneSubgroup_iff_sum {M : Matrix.GeneralLinearGroup n R} :
    M ∈ rowSumOneSubgroup n R ↔ ∀ i, ∑ j, M.val i j = 1 := by
  simp [funext_iff, Matrix.mulVec, dotProduct]

/-- An invertible matrix lies in `colSumOneSubgroup n R` iff every column sums to `1`. -/
lemma mem_colSumOneSubgroup_iff_sum {M : Matrix.GeneralLinearGroup n R} :
    M ∈ colSumOneSubgroup n R ↔ ∀ j, ∑ i, M.val i j = 1 := by
  simp [funext_iff, Matrix.vecMul, dotProduct]

/-- For `M ∈ rowSumOneSubgroup n R`, multiplying `M.val` on the right by `1` yields `1`. -/
lemma rowSumOneSubgroup_mulVec_one {M : Matrix.GeneralLinearGroup n R}
    (hM : M ∈ rowSumOneSubgroup n R) : M.val *ᵥ 1 = 1 :=
  hM

/-- For `M ∈ colSumOneSubgroup n R`, multiplying `M.val` on the left by `1` yields `1`. -/
lemma one_vecMul_colSumOneSubgroup {M : Matrix.GeneralLinearGroup n R}
    (hM : M ∈ colSumOneSubgroup n R) : 1 ᵥ* M.val = 1 :=
  hM

end Lemmas

private def invTransposeGL {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix.GeneralLinearGroup n R) : Matrix.GeneralLinearGroup n R where
  val := (M⁻¹).valᵀ
  inv := M.valᵀ
  val_inv := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.transpose_one]
  inv_val := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.transpose_one]

/-- Inverse transposition `M ↦ (M⁻¹)ᵀ` induces a group isomorphism between
`rowSumOneSubgroup n R` and `colSumOneSubgroup n R`. -/
def rowSumOneSubgroupMulEquivColSumOneSubgroup (n R : Type*) [Fintype n] [DecidableEq n]
    [CommRing R] : rowSumOneSubgroup n R ≃* colSumOneSubgroup n R where
  toFun M :=
    ⟨invTransposeGL (M : Matrix.GeneralLinearGroup n R), by
      change 1 ᵥ* (((M : Matrix.GeneralLinearGroup n R)⁻¹).valᵀ) = 1
      rw [Matrix.vecMul_transpose]
      exact (rowSumOneSubgroup n R).inv_mem M.prop⟩
  invFun M :=
    ⟨invTransposeGL (M : Matrix.GeneralLinearGroup n R), by
      change (((M : Matrix.GeneralLinearGroup n R)⁻¹).valᵀ) *ᵥ 1 = 1
      rw [Matrix.mulVec_transpose]
      exact (colSumOneSubgroup n R).inv_mem M.prop⟩
  left_inv M := by
    ext i j
    simp [invTransposeGL]
  right_inv M := by
    ext i j
    simp [invTransposeGL]
  map_mul' M N := by
    ext : 2
    change
      (((M : Matrix.GeneralLinearGroup n R) * (N : Matrix.GeneralLinearGroup n R))⁻¹).valᵀ =
        ((M : Matrix.GeneralLinearGroup n R)⁻¹).valᵀ *
          ((N : Matrix.GeneralLinearGroup n R)⁻¹).valᵀ
    rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

end CommRing

section Field

private lemma sum_univ_eq_add_of_ne {n K : Type*} [Fintype n] [AddCommMonoid K]
    {a b : n} (hab : a ≠ b) (f : n → K) (hf : ∀ k, k ≠ a → k ≠ b → f k = 0) :
    ∑ k : n, f k = f a + f b := by
  classical
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)]
  congr 1
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase _ f hb]
  have hzero : ∑ k ∈ (Finset.univ.erase a).erase b, f k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    exact hf k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1
  rw [hzero, add_zero]

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

private def pivotColumnMatrix (i₀ : n) (d : K) (c : n → K) : Matrix n n K :=
  Matrix.of fun i j ↦
    if i = i₀ then
      if j = i₀ then d else 0
    else
      if j = i then 1 else if j = i₀ then c i else 0

private lemma pivotColumnMatrix_mul_eq_one (i₀ : n) {d₁ d₂ : K} {c₁ c₂ : n → K}
    (hd : d₁ * d₂ = 1) (hc : ∀ i, i ≠ i₀ → c₂ i + c₁ i * d₂ = 0) :
    pivotColumnMatrix i₀ d₁ c₁ * pivotColumnMatrix i₀ d₂ c₂ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, pivotColumnMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases hi : i = i₀
  · subst i
    rw [Finset.sum_eq_single i₀]
    · by_cases hj : j = i₀
      · subst j
        simp [hd]
      · simp [hj, Ne.symm hj]
    · intro k _ hk
      simp [hk]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  · simp only [hi, ↓reduceIte]
    rw [sum_univ_eq_add_of_ne hi _ (fun k hki hki₀ ↦ by simp [hki, hki₀])]
    simp only [↓reduceIte, hi, one_mul, Ne.symm hi]
    by_cases hij : j = i
    · subst j
      simp [hi]
    · by_cases hj₀ : j = i₀
      · subst j
        simp only [Ne.symm hi, ↓reduceIte, hi]
        exact hc i hi
      · simp [hij, Ne.symm hij, hj₀]

private lemma pivotColumnMatrix_mulVec_one (i₀ : n) (d : K) (c : n → K) :
    pivotColumnMatrix i₀ d c *ᵥ 1 = fun i ↦ if i = i₀ then d else 1 + c i := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, pivotColumnMatrix, Matrix.of_apply]
  by_cases hi : i = i₀
  · subst i
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro k _ hk
      simp [hk]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  · simp only [hi, ↓reduceIte]
    rw [sum_univ_eq_add_of_ne hi _ (fun k hki hki₀ ↦ by simp [hki, hki₀])]
    simp [Ne.symm hi]

private lemma rowSumWitness_mulVec_one (i₀ : n) (α : n → K) :
    pivotColumnMatrix i₀ (α i₀) (fun i ↦ α i - 1) *ᵥ 1 = α := by
  rw [pivotColumnMatrix_mulVec_one]
  ext i
  by_cases hi : i = i₀ <;> simp [hi]

/-- Over a field `K` on a nonempty finite index type `n`, there exists an invertible matrix
`M : Matrix.GeneralLinearGroup n K` with row-sum vector `M.val *ᵥ 1 = α` if and only if
`α ≠ 0`. -/
theorem exists_gl_mulVec_one_eq [Nonempty n] (α : n → K) :
    (∃ M : Matrix.GeneralLinearGroup n K, M.val *ᵥ 1 = α) ↔ α ≠ 0 := by
  constructor
  · rintro ⟨M, rfl⟩ hzero
    have hone : (1 : n → K) = 0 := by
      calc
        (1 : n → K) = (M⁻¹ * M).val *ᵥ 1 := by simp
        _ = (M⁻¹).val *ᵥ (M.val *ᵥ 1) := by rw [Units.val_mul, Matrix.mulVec_mulVec]
        _ = 0 := by rw [hzero, Matrix.mulVec_zero]
    obtain ⟨i₀⟩ := ‹Nonempty n›
    exact one_ne_zero (congrFun hone i₀)
  · intro hα
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hα
    let c : n → K := fun i ↦ α i - 1
    let cInv : n → K := fun i ↦ -((α i₀)⁻¹ * (α i - 1))
    have hmul : pivotColumnMatrix i₀ (α i₀) c * pivotColumnMatrix i₀ (α i₀)⁻¹ cInv = 1 :=
      pivotColumnMatrix_mul_eq_one i₀ (mul_inv_cancel₀ hi₀) fun i _ ↦ by
        simp only [c, cInv]
        ring
    have hinvMul : pivotColumnMatrix i₀ (α i₀)⁻¹ cInv * pivotColumnMatrix i₀ (α i₀) c = 1 :=
      pivotColumnMatrix_mul_eq_one i₀ (inv_mul_cancel₀ hi₀) fun i _ ↦ by
        simp only [c, cInv]
        calc
          α i - 1 + -((α i₀)⁻¹ * (α i - 1)) * α i₀
              = (α i - 1) * (1 - (α i₀)⁻¹ * α i₀) := by ring
          _ = 0 := by rw [inv_mul_cancel₀ hi₀, sub_self, mul_zero]
    refine ⟨⟨pivotColumnMatrix i₀ (α i₀) c, pivotColumnMatrix i₀ (α i₀)⁻¹ cInv,
      hmul, hinvMul⟩, rowSumWitness_mulVec_one i₀ α⟩

end Field

section Examples

example :
    ∃ M : rowSumOneSubgroup (Fin 2) ℤ,
      (M : Matrix.GeneralLinearGroup (Fin 2) ℤ) ≠ 1 ∧
        (rowSumOneSubgroupMulEquivColSumOneSubgroup (Fin 2) ℤ M :
          Matrix.GeneralLinearGroup (Fin 2) ℤ) ∈ colSumOneSubgroup (Fin 2) ℤ := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 2
    | _, _ => -1
  have hAA : A * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  let G : Matrix.GeneralLinearGroup (Fin 2) ℤ := ⟨A, A, hAA, hAA⟩
  have hG : G ∈ rowSumOneSubgroup (Fin 2) ℤ := by
    rw [mem_rowSumOneSubgroup_iff_sum]
    intro i
    fin_cases i <;> simp [G, A, Fin.sum_univ_two]
  refine ⟨⟨G, hG⟩, ?_, (rowSumOneSubgroupMulEquivColSumOneSubgroup (Fin 2) ℤ ⟨G, hG⟩).prop⟩
  intro h1
  have h10 : G.val 1 0 = (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 := congrArg (fun X ↦ X.val 1 0) h1
  norm_num [G, A] at h10

example : ∃ M : Matrix.GeneralLinearGroup (Fin 2) ℚ, M.val *ᵥ 1 = ![1, 2] :=
  (exists_gl_mulVec_one_eq ![1, 2]).mpr (by
    intro h0
    have h00 : (![(1 : ℚ), 2] : Fin 2 → ℚ) 0 = 0 := congrFun h0 0
    norm_num at h00)

example : ∃ M : Matrix.GeneralLinearGroup (Fin 0) ℚ, M.val *ᵥ 1 = (0 : Fin 0 → ℚ) :=
  ⟨1, Subsingleton.elim _ _⟩

end Examples

end Matrix

namespace PaperLib.Matrix

open _root_.Matrix

/-- Applying `Matrix.rowSumOneSubgroupMulEquivColSumOneSubgroup` sends `M` to `(M⁻¹)ᵀ` in
`Matrix n n R`. -/
@[simp]
lemma rowSumOneSubgroupMulEquivColSumOneSubgroup_apply {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (M : rowSumOneSubgroup n R) :
    ((rowSumOneSubgroupMulEquivColSumOneSubgroup n R M : _root_.Matrix.GeneralLinearGroup n R) :
      _root_.Matrix n n R) = ((M : _root_.Matrix.GeneralLinearGroup n R)⁻¹).valᵀ := by
  rfl

/-- Applying `(Matrix.rowSumOneSubgroupMulEquivColSumOneSubgroup n R).symm` sends `M` to
`(M⁻¹)ᵀ` in `Matrix n n R`. -/
@[simp]
lemma rowSumOneSubgroupMulEquivColSumOneSubgroup_symm_apply {n R : Type*} [Fintype n]
    [DecidableEq n] [CommRing R] (M : colSumOneSubgroup n R) :
    (((rowSumOneSubgroupMulEquivColSumOneSubgroup n R).symm M :
        _root_.Matrix.GeneralLinearGroup n R) :
      _root_.Matrix n n R) = ((M : _root_.Matrix.GeneralLinearGroup n R)⁻¹).valᵀ := by
  rfl

end PaperLib.Matrix
