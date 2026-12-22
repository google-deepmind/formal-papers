module

public import Mathlib.LinearAlgebra.Matrix.PosDef

import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Block-Tridiagonal Matrices, Sweeping Schur Complements, and the Block Thomas Solver

Heterogeneous `(m + 1)`-block tridiagonal matrices indexed by the dependent sigma type
`Σ k : Fin (m + 1), ν k` (`ν : Fin (m + 1) → Type*`), their algebraic and structural properties,
sweeping Schur-complement pivots, exact block LDU factorization, forward/backward block Thomas
elimination, and positive-definiteness inheritance along the Schur sweep inside
`namespace PaperLib.Matrix`. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Matrix.blockTridiag`: `(m + 1)`-block tridiagonal matrix from diagonal blocks `D`,
  subdiagonal blocks `L`, and superdiagonal blocks `U`.
- `PaperLib.Matrix.blockTridiagSchur`: forward-sweeping Schur-complement pivot sequence.
- `PaperLib.Matrix.blockTridiagForward`, `PaperLib.Matrix.blockTridiagBackward`,
  `PaperLib.Matrix.blockTridiagSolve`: forward sweep, backward substitution, and combined block
  Thomas direct solver.
- `PaperLib.Matrix.blockTridiagUnitLower`, `PaperLib.Matrix.blockTridiagUnitUpper`: unit block
  lower and upper bidiagonal factors of the block LDU decomposition.

## Main results

- `PaperLib.Matrix.blockTridiag_def`, `PaperLib.Matrix.blockTridiag_apply_same`,
  `PaperLib.Matrix.blockTridiag_apply_succ_castSucc`,
  `PaperLib.Matrix.blockTridiag_apply_castSucc_succ`,
  `PaperLib.Matrix.blockTridiag_apply_eq_zero`: blockwise entry evaluation API.
- `PaperLib.Matrix.transpose_blockTridiag`, `PaperLib.Matrix.conjTranspose_blockTridiag`,
  `PaperLib.Matrix.isSymm_blockTridiag_iff`, `PaperLib.Matrix.isHermitian_blockTridiag_iff`:
  transpose, conjugate transpose, symmetry, and Hermitian characterizations.
- `PaperLib.Matrix.blockTridiag_mulVec_zero_blocks`, `PaperLib.Matrix.blockTridiag_mulVec_zero`,
  `PaperLib.Matrix.blockTridiag_mulVec_castSucc_succ`, `PaperLib.Matrix.blockTridiag_mulVec_last`:
  blockwise matrix-vector product identities.
- `PaperLib.Matrix.blockTridiag_eq_mul_blockDiagonal'_mul`,
  `PaperLib.Matrix.inv_blockDiagonal'_blockTridiagSchur`,
  `PaperLib.Matrix.blockTridiagUnitLower_mul_blockDiagonal'_mulVec_eq_iff`,
  `PaperLib.Matrix.blockTridiagUnitUpper_mulVec_eq_iff`: exact unit-lower / block-diagonal /
  unit-upper factorization, block-diagonal pivot inverse, and bidiagonal sweep equivalences.
- `PaperLib.Matrix.det_blockTridiag_eq_prod_schur`,
  `PaperLib.Matrix.isUnit_blockTridiag_of_isUnit_schur`,
  `PaperLib.Matrix.blockTridiag_mulVec_eq_iff`,
  `PaperLib.Matrix.blockTridiag_mulVec_blockTridiagSolve`,
  `PaperLib.Matrix.blockTridiagSolve_mulVec`, `PaperLib.Matrix.inv_blockTridiag_mulVec`:
  determinant product formula, nonsingularity, and two-sided inverse/solvability identities under
  invertible Schur pivots.
- `PaperLib.Matrix.posDef_blockTridiagSchur`,
  `PaperLib.Matrix.blockTridiag_mulVec_eq_iff_of_posDef`,
  `PaperLib.Matrix.det_blockTridiag_pos_and_eq_prod_of_posDef`:
  every sweeping Schur pivot of a positive-definite block-tridiagonal matrix is positive definite,
  giving unconditional solvability and positive determinant product.

## References

- G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  Baltimore, MD, 2013, DOI: `10.56021/9781421407944`.
- D. E. Heller, *Some Aspects of the Cyclic Reduction Algorithm for Block Tridiagonal Linear
  Systems*, SIAM J. Numer. Anal. (1976), DOI: `10.1137/0713042`.
- G. Meurant, *A Review on the Inverse of Symmetric Tridiagonal and Block Tridiagonal Matrices*,
  SIAM J. Matrix Anal. Appl. (1992), DOI: `10.1137/0613045`.
- T. Rossi and J. Toivanen, *A Parallel Fast Direct Solver for Block Tridiagonal Systems with
  Separable Matrices of Arbitrary Dimension*, SIAM J. Sci. Comput. (1999),
  DOI: `10.1137/s1064827597317016`.
- Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, Philadelphia, PA, 2003,
  DOI: `10.1137/1.9780898718003`.
* Anna Yesypenko, Per-Gunnar Martinsson, *SlabLU: A Two-Level Sparse Direct Solver for Elliptic
  PDEs*, arXiv:2211.07572 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Block-Tridiagonal Matrix Carrier and Basic Algebraic API -/

section Carrier

variable {m : ℕ} {ν : Fin (m + 1) → Type*} {R : Type*}

private lemma sigma_blockTridiag_cases (i j : Σ k : Fin (m + 1), ν k) :
    (∃ (k : Fin (m + 1)) (x y : ν k), i = ⟨k, x⟩ ∧ j = ⟨k, y⟩) ∨
      (∃ (k : Fin m) (x : ν k.succ) (y : ν k.castSucc), i = ⟨k.succ, x⟩ ∧ j = ⟨k.castSucc, y⟩) ∨
      (∃ (k : Fin m) (x : ν k.castSucc) (y : ν k.succ), i = ⟨k.castSucc, x⟩ ∧ j = ⟨k.succ, y⟩) ∨
      (i.1 ≠ j.1 ∧ j.1.val + 1 ≠ i.1.val ∧ i.1.val + 1 ≠ j.1.val) := by
  obtain ⟨a, x⟩ := i; obtain ⟨b, y⟩ := j
  by_cases hd : a = b
  · subst hd; exact Or.inl ⟨a, x, y, rfl, rfl⟩
  · by_cases hL : b.val + 1 = a.val
    · obtain ⟨k, rfl⟩ : ∃ k : Fin m, b = k.castSucc := ⟨⟨b.val, by omega⟩, Fin.ext rfl⟩
      obtain rfl : a = k.succ := Fin.ext hL.symm
      exact Or.inr (Or.inl ⟨k, x, y, rfl, rfl⟩)
    · by_cases hU : a.val + 1 = b.val
      · obtain ⟨k, rfl⟩ : ∃ k : Fin m, a = k.castSucc := ⟨⟨a.val, by omega⟩, Fin.ext rfl⟩
        obtain rfl : b = k.succ := Fin.ext hU.symm
        exact Or.inr (Or.inr (Or.inl ⟨k, x, y, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hd, hL, hU⟩))

section ExplicitZero

variable [Zero R]
  (D : ∀ k : Fin (m + 1), Matrix (ν k) (ν k) R)
  (L : ∀ k : Fin m, Matrix (ν k.succ) (ν k.castSucc) R)
  (U : ∀ k : Fin m, Matrix (ν k.castSucc) (ν k.succ) R)

/-- Heterogeneous `(m + 1)`-block tridiagonal matrix on `Σ k : Fin (m + 1), ν k` with diagonal
blocks `D k`, subdiagonal blocks `L k`, and superdiagonal blocks `U k`, and zero outside the three
main block diagonals. -/
def blockTridiag : Matrix (Σ k : Fin (m + 1), ν k) (Σ k : Fin (m + 1), ν k) R :=
  Matrix.of fun i j ↦
    if h : i.1 = j.1 then
      D i.1 i.2 (h ▸ j.2)
    else if hL : j.1.val + 1 = i.1.val then
      let k : Fin m := ⟨j.1.val, by omega⟩
      have hi : i.1 = k.succ := Fin.ext hL.symm
      have hj : j.1 = k.castSucc := Fin.ext rfl
      L k (hi ▸ i.2) (hj ▸ j.2)
    else if hU : i.1.val + 1 = j.1.val then
      let k : Fin m := ⟨i.1.val, by omega⟩
      have hi : i.1 = k.castSucc := Fin.ext rfl
      have hj : j.1 = k.succ := Fin.ext hU.symm
      U k (hi ▸ i.2) (hj ▸ j.2)
    else
      0

/-- Explicit entrywise formula for `PaperLib.Matrix.blockTridiag`. -/
theorem blockTridiag_def :
    blockTridiag D L U = Matrix.of fun (i j : Σ k : Fin (m + 1), ν k) ↦
      if h : i.1 = j.1 then
        D i.1 i.2 (h ▸ j.2)
      else if hL : j.1.val + 1 = i.1.val then
        let k : Fin m := ⟨j.1.val, by omega⟩
        have hi : i.1 = k.succ := Fin.ext hL.symm
        have hj : j.1 = k.castSucc := Fin.ext rfl
        L k (hi ▸ i.2) (hj ▸ j.2)
      else if hU : i.1.val + 1 = j.1.val then
        let k : Fin m := ⟨i.1.val, by omega⟩
        have hi : i.1 = k.castSucc := Fin.ext rfl
        have hj : j.1 = k.succ := Fin.ext hU.symm
        U k (hi ▸ i.2) (hj ▸ j.2)
      else
        0 := by
  rfl

@[simp, grind =]
theorem blockTridiag_apply_same (k : Fin (m + 1)) (x y : ν k) :
    blockTridiag D L U ⟨k, x⟩ ⟨k, y⟩ = D k x y := by simp [blockTridiag]

@[simp, grind =]
theorem blockTridiag_apply_succ_castSucc (k : Fin m) (x : ν k.succ) (y : ν k.castSucc) :
    blockTridiag D L U ⟨k.succ, x⟩ ⟨k.castSucc, y⟩ = L k x y := by
  have hne : k.succ ≠ k.castSucc := by simp [Fin.ext_iff]
  simp [blockTridiag, hne]

@[simp, grind =]
theorem blockTridiag_apply_castSucc_succ (k : Fin m) (x : ν k.castSucc) (y : ν k.succ) :
    blockTridiag D L U ⟨k.castSucc, x⟩ ⟨k.succ, y⟩ = U k x y := by
  have hne : k.castSucc ≠ k.succ := by simp [Fin.ext_iff]
  simp only [blockTridiag, of_apply, hne, ↓reduceDIte, Fin.val_succ, Fin.val_castSucc]
  exact dite_eq_right_iff.mpr fun h ↦ by omega

/-- Entries of `PaperLib.Matrix.blockTridiag` outside the diagonal, subdiagonal, and
superdiagonal blocks vanish. -/
theorem blockTridiag_apply_eq_zero {i j : Σ k : Fin (m + 1), ν k}
    (hd : i.1 ≠ j.1) (hL : j.1.val + 1 ≠ i.1.val) (hU : i.1.val + 1 ≠ j.1.val) :
    blockTridiag D L U i j = 0 := by
  simp [blockTridiag, hd, hL, hU]

/-- Transposing `PaperLib.Matrix.blockTridiag` transposes each diagonal block and swaps the
transposed subdiagonal and superdiagonal block families. -/
@[simp]
theorem transpose_blockTridiag :
    (blockTridiag D L U)ᵀ =
      blockTridiag (fun k ↦ (D k)ᵀ) (fun k ↦ (U k)ᵀ) (fun k ↦ (L k)ᵀ) := by
  ext i j
  rcases sigma_blockTridiag_cases i j with
    ⟨k, x, y, rfl, rfl⟩ | ⟨k, x, y, rfl, rfl⟩ | ⟨k, x, y, rfl, rfl⟩ | ⟨hd, hL, hU⟩
  · simp
  · simp
  · simp
  · rw [transpose_apply, blockTridiag_apply_eq_zero _ _ _ hd.symm hU hL,
      blockTridiag_apply_eq_zero _ _ _ hd hL hU]

private lemma blockTriangular_blockTridiag_zero_left :
    BlockTriangular (blockTridiag D (fun _ ↦ 0) U) Sigma.fst := by
  rintro ⟨a, x⟩ ⟨b, y⟩ hlt
  change b < a at hlt
  by_cases hL : b.val + 1 = a.val
  · obtain ⟨k, rfl⟩ : ∃ k : Fin m, b = k.castSucc := ⟨⟨b.val, by omega⟩, Fin.ext rfl⟩
    obtain rfl : a = k.succ := Fin.ext hL.symm
    simp
  · exact blockTridiag_apply_eq_zero _ _ _ (ne_of_gt hlt) hL (by dsimp; omega)

end ExplicitZero

/-- Taking the conjugate transpose of `PaperLib.Matrix.blockTridiag` takes the conjugate transpose
of each diagonal block and swaps the conjugate-transposed subdiagonal and superdiagonal block
families. -/
@[simp]
theorem conjTranspose_blockTridiag [AddMonoid R] [StarAddMonoid R]
    (D : ∀ k : Fin (m + 1), Matrix (ν k) (ν k) R)
    (L : ∀ k : Fin m, Matrix (ν k.succ) (ν k.castSucc) R)
    (U : ∀ k : Fin m, Matrix (ν k.castSucc) (ν k.succ) R) :
    (blockTridiag D L U)ᴴ =
      blockTridiag (fun k ↦ (D k)ᴴ) (fun k ↦ (U k)ᴴ) (fun k ↦ (L k)ᴴ) := by
  ext i j
  rcases sigma_blockTridiag_cases i j with
    ⟨k, x, y, rfl, rfl⟩ | ⟨k, x, y, rfl, rfl⟩ | ⟨k, x, y, rfl, rfl⟩ | ⟨hd, hL, hU⟩
  · simp
  · simp
  · simp
  · rw [conjTranspose_apply, blockTridiag_apply_eq_zero _ _ _ hd.symm hU hL, star_zero,
      blockTridiag_apply_eq_zero _ _ _ hd hL hU]

/-- A block-tridiagonal matrix is symmetric if and only if every diagonal block is symmetric and
each subdiagonal block equals the transpose of the matching superdiagonal block. -/
@[grind =]
theorem isSymm_blockTridiag_iff [Zero R]
    {D : ∀ k : Fin (m + 1), Matrix (ν k) (ν k) R}
    {L : ∀ k : Fin m, Matrix (ν k.succ) (ν k.castSucc) R}
    {U : ∀ k : Fin m, Matrix (ν k.castSucc) (ν k.succ) R} :
    (blockTridiag D L U).IsSymm ↔ (∀ k, (D k).IsSymm) ∧ ∀ k, L k = (U k)ᵀ := by
  constructor
  · intro h
    have hEq : blockTridiag (fun k ↦ (D k)ᵀ) (fun k ↦ (U k)ᵀ) (fun k ↦ (L k)ᵀ) =
        blockTridiag D L U := by rwa [← transpose_blockTridiag]
    refine ⟨fun k ↦ Matrix.ext fun x y ↦ ?_, fun k ↦ Matrix.ext fun x y ↦ ?_⟩
    · simpa using congr_fun (congr_fun hEq ⟨k, x⟩) ⟨k, y⟩
    · have h' := congr_fun (congr_fun hEq ⟨k.succ, x⟩) ⟨k.castSucc, y⟩
      simpa using h'.symm
  · rintro ⟨hD, hLU⟩
    rw [IsSymm, transpose_blockTridiag]
    congr <;> funext k
    · exact hD k
    · exact (hLU k).symm
    · rw [hLU k, transpose_transpose]

/-- A block-tridiagonal matrix is Hermitian if and only if every diagonal block is Hermitian and
each subdiagonal block equals the conjugate transpose of the matching superdiagonal block. -/
@[grind =]
theorem isHermitian_blockTridiag_iff [AddMonoid R] [StarAddMonoid R]
    {D : ∀ k : Fin (m + 1), Matrix (ν k) (ν k) R}
    {L : ∀ k : Fin m, Matrix (ν k.succ) (ν k.castSucc) R}
    {U : ∀ k : Fin m, Matrix (ν k.castSucc) (ν k.succ) R} :
    (blockTridiag D L U).IsHermitian ↔ (∀ k, (D k).IsHermitian) ∧ ∀ k, L k = (U k)ᴴ := by
  constructor
  · intro h
    have hEq : blockTridiag (fun k ↦ (D k)ᴴ) (fun k ↦ (U k)ᴴ) (fun k ↦ (L k)ᴴ) =
        blockTridiag D L U := by rwa [← conjTranspose_blockTridiag]
    refine ⟨fun k ↦ Matrix.ext fun x y ↦ ?_, fun k ↦ Matrix.ext fun x y ↦ ?_⟩
    · simpa using congr_fun (congr_fun hEq ⟨k, x⟩) ⟨k, y⟩
    · have h' := congr_fun (congr_fun hEq ⟨k.succ, x⟩) ⟨k.castSucc, y⟩
      simpa using h'.symm
  · rintro ⟨hD, hLU⟩
    rw [IsHermitian, conjTranspose_blockTridiag]
    congr <;> funext k
    · exact hD k
    · exact (hLU k).symm
    · rw [hLU k, conjTranspose_conjTranspose]

end Carrier

/-! ### 2. Blockwise Matrix-Vector Products -/

section MulVec

private lemma sum_univ_two_of_eq_zero {α M : Type*} [Fintype α] [AddCommMonoid M]
    (f : α → M) {a b : α} (hab : a ≠ b) (h : ∀ x, x ≠ a → x ≠ b → f x = 0) :
    ∑ x, f x = f a + f b := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ {a, b}), Finset.sum_pair hab]
  intro x _ hx
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  exact h x hx.1 hx.2

private lemma sum_univ_three_of_eq_zero {α M : Type*} [Fintype α] [AddCommMonoid M]
    (f : α → M) {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ x, x ≠ a → x ≠ b → x ≠ c → f x = 0) :
    ∑ x, f x = f a + f b + f c := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ {a, b, c}),
    Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]
  intro x _ hx
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  exact h x hx.1 hx.2.1 hx.2.2

/-- On a single-block (`m = 0`) system, `PaperLib.Matrix.blockTridiag` acts on vectors as `D 0`.
-/
theorem blockTridiag_mulVec_zero_blocks {ν : Fin 1 → Type*} {R : Type*}
    [NonUnitalNonAssocSemiring R] [∀ k, Fintype (ν k)]
    (D : ∀ k : Fin 1, Matrix (ν k) (ν k) R)
    (L : ∀ k : Fin 0, Matrix (ν k.succ) (ν k.castSucc) R)
    (U : ∀ k : Fin 0, Matrix (ν k.castSucc) (ν k.succ) R)
    (v : (Σ k : Fin 1, ν k) → R) :
    (fun x ↦ (blockTridiag D L U *ᵥ v) ⟨0, x⟩) = D 0 *ᵥ fun y ↦ v ⟨0, y⟩ := by
  ext x; simp [mulVec, dotProduct, Fintype.sum_sigma]

section MultiBlockMulVec

variable {m : ℕ} {ν : Fin (m + 2) → Type*} {R : Type*}
  [NonUnitalNonAssocSemiring R] [∀ k, Fintype (ν k)]
  (D : ∀ k : Fin (m + 2), Matrix (ν k) (ν k) R)
  (L : ∀ k : Fin (m + 1), Matrix (ν k.succ) (ν k.castSucc) R)
  (U : ∀ k : Fin (m + 1), Matrix (ν k.castSucc) (ν k.succ) R)
  (v : (Σ k : Fin (m + 2), ν k) → R)

/-- First-row block equation (`k = 0`) for `PaperLib.Matrix.blockTridiag` on `(m + 2)` blocks. -/
theorem blockTridiag_mulVec_zero (x : ν 0) :
    (blockTridiag D L U *ᵥ v) ⟨0, x⟩ =
      (D 0 *ᵥ fun y ↦ v ⟨0, y⟩) x +
        (U 0 *ᵥ fun y ↦ v ⟨(0 : Fin (m + 1)).succ, y⟩) x := by
  simp only [mulVec, dotProduct, Fintype.sum_sigma]
  have hne : (0 : Fin (m + 2)) ≠ (0 : Fin (m + 1)).succ := by simp
  rw [sum_univ_two_of_eq_zero _ hne]
  · simp only [blockTridiag_apply_same]
    exact congrArg _ (Finset.sum_congr rfl fun y _ ↦
      congrArg (· * v ⟨(0 : Fin (m + 1)).succ, y⟩) (blockTridiag_apply_castSucc_succ D L U 0 x y))
  · intro j hj0 hj1
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hv1 : j.val ≠ 1 := fun h ↦ hj1 (Fin.ext h)
    rw [blockTridiag_apply_eq_zero D L U hj0.symm (by dsimp; omega) (by dsimp; omega), zero_mul]

/-- Interior-row three-term block equation (`k.castSucc.succ` for `k : Fin m`) for
`PaperLib.Matrix.blockTridiag` on `(m + 2)` blocks. -/
theorem blockTridiag_mulVec_castSucc_succ (k : Fin m) (x : ν k.castSucc.succ) :
    (blockTridiag D L U *ᵥ v) ⟨k.castSucc.succ, x⟩ =
      (L k.castSucc *ᵥ fun y ↦ v ⟨k.castSucc.castSucc, y⟩) x +
        (D k.castSucc.succ *ᵥ fun y ↦ v ⟨k.castSucc.succ, y⟩) x +
        (U k.succ *ᵥ fun y ↦ v ⟨k.succ.succ, y⟩) x := by
  simp only [mulVec, dotProduct, Fintype.sum_sigma]
  have h01 : k.castSucc.castSucc ≠ k.castSucc.succ := by simp [Fin.ext_iff]
  have h02 : k.castSucc.castSucc ≠ k.succ.succ := by simp [Fin.ext_iff]; omega
  have h12 : k.castSucc.succ ≠ k.succ.succ := by simp [Fin.ext_iff]
  rw [sum_univ_three_of_eq_zero _ h01 h02 h12]
  · simp only [blockTridiag_apply_succ_castSucc, blockTridiag_apply_same]
    exact congrArg _ (Finset.sum_congr rfl fun y _ ↦
      congrArg (· * v ⟨k.succ.succ, y⟩) (blockTridiag_apply_castSucc_succ D L U k.succ x y))
  · intro j hj0 hj1 hj2
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hv0 : j.val ≠ k.val := fun h ↦ hj0 (Fin.ext h)
    have hv1 : j.val ≠ k.val + 1 := fun h ↦ hj1 (Fin.ext h)
    have hv2 : j.val ≠ k.val + 2 := fun h ↦ hj2 (Fin.ext h)
    rw [blockTridiag_apply_eq_zero D L U hj1.symm
      (by dsimp [Fin.val_succ, Fin.val_castSucc]; omega)
      (by dsimp [Fin.val_succ, Fin.val_castSucc]; omega), zero_mul]

/-- Last-row block equation (`Fin.last (m + 1)`) for `PaperLib.Matrix.blockTridiag` on `(m + 2)`
blocks. -/
theorem blockTridiag_mulVec_last (x : ν (Fin.last (m + 1))) :
    (blockTridiag D L U *ᵥ v) ⟨Fin.last (m + 1), x⟩ =
      (L (Fin.last m) *ᵥ fun y ↦ v ⟨(Fin.last m).castSucc, y⟩) x +
        (D (Fin.last (m + 1)) *ᵥ fun y ↦ v ⟨Fin.last (m + 1), y⟩) x := by
  simp only [mulVec, dotProduct, Fintype.sum_sigma]
  have hne : (Fin.last m).castSucc ≠ Fin.last (m + 1) := by simp [Fin.ext_iff]
  rw [sum_univ_two_of_eq_zero _ hne]
  · simp only [blockTridiag_apply_same]
    exact congrArg (· + _) (Finset.sum_congr rfl fun y _ ↦
      congrArg (· * v ⟨(Fin.last m).castSucc, y⟩)
        (blockTridiag_apply_succ_castSucc D L U (Fin.last m) x y))
  · intro j hj0 hj1
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hv0 : j.val ≠ m := fun h ↦ hj0 (Fin.ext h)
    have hv1 : j.val ≠ m + 1 := fun h ↦ hj1 (Fin.ext h)
    rw [blockTridiag_apply_eq_zero D L U hj1.symm (by dsimp; omega) (by dsimp; omega), zero_mul]

end MultiBlockMulVec

section BidiagonalMulVec

variable {m : ℕ} {ν : Fin (m + 1) → Type*} {R : Type*}
  [NonUnitalNonAssocSemiring R] [∀ k, Fintype (ν k)]

private lemma blockTridiag_zero_right_mulVec_zero
    (D : ∀ k : Fin (m + 1), Matrix (ν k) (ν k) R)
    (L : ∀ k : Fin m, Matrix (ν k.succ) (ν k.castSucc) R)
    (v : (Σ k : Fin (m + 1), ν k) → R) :
    (fun x ↦ (blockTridiag D L (fun _ ↦ 0) *ᵥ v) ⟨0, x⟩) = D 0 *ᵥ fun y ↦ v ⟨0, y⟩ := by
  ext x; simp only [mulVec, dotProduct, Fintype.sum_sigma]
  rw [Fintype.sum_eq_single 0]
  · simp
  · intro j hj; refine Finset.sum_eq_zero fun y _ ↦ ?_
    rcases sigma_blockTridiag_cases ⟨(0 : Fin (m + 1)), x⟩ ⟨j, y⟩ with
      ⟨k, _, _, h1, h2⟩ | ⟨k, _, _, h1, _⟩ | ⟨k, x', y', h1, h2⟩ | ⟨hd, hL, hU⟩
    · exact False.elim (hj ((Sigma.mk.inj h1).1.trans (Sigma.mk.inj h2).1.symm).symm)
    · exact False.elim (Fin.succ_ne_zero k (Sigma.mk.inj h1).1.symm)
    · rw [h1, h2]; simp
    · rw [blockTridiag_apply_eq_zero _ _ _ hd hL hU, zero_mul]

private lemma blockTridiag_zero_right_mulVec_succ
    (D : ∀ k : Fin (m + 1), Matrix (ν k) (ν k) R)
    (L : ∀ k : Fin m, Matrix (ν k.succ) (ν k.castSucc) R)
    (v : (Σ k : Fin (m + 1), ν k) → R) (k : Fin m) :
    (fun x ↦ (blockTridiag D L (fun _ ↦ 0) *ᵥ v) ⟨k.succ, x⟩) =
      L k *ᵥ (fun y ↦ v ⟨k.castSucc, y⟩) + D k.succ *ᵥ (fun y ↦ v ⟨k.succ, y⟩) := by
  ext x; simp only [mulVec, dotProduct, Fintype.sum_sigma, Pi.add_apply]
  rw [sum_univ_two_of_eq_zero _ (by simp [Fin.ext_iff] : k.castSucc ≠ k.succ)]
  · simp
  · intro j hj0 hj1; refine Finset.sum_eq_zero fun y _ ↦ ?_
    rcases sigma_blockTridiag_cases ⟨k.succ, x⟩ ⟨j, y⟩ with
      ⟨k', _, _, h1, h2⟩ | ⟨k', _, _, h1, h2⟩ | ⟨k', x', y', h1, h2⟩ | ⟨hd, hL, hU⟩
    · exact False.elim (hj1 ((Sigma.mk.inj h2).1.trans (Sigma.mk.inj h1).1.symm))
    · have hk : k = k' := Fin.succ_injective _ (Sigma.mk.inj h1).1
      exact False.elim (hj0 ((Sigma.mk.inj h2).1.trans (hk ▸ rfl)))
    · rw [h1, h2]; simp
    · rw [blockTridiag_apply_eq_zero _ _ _ hd hL hU, zero_mul]

private lemma blockTridiag_zero_left_mulVec_last
    (D : ∀ k : Fin (m + 1), Matrix (ν k) (ν k) R)
    (U : ∀ k : Fin m, Matrix (ν k.castSucc) (ν k.succ) R)
    (v : (Σ k : Fin (m + 1), ν k) → R) :
    (fun x ↦ (blockTridiag D (fun _ ↦ 0) U *ᵥ v) ⟨Fin.last m, x⟩) =
      D (Fin.last m) *ᵥ fun y ↦ v ⟨Fin.last m, y⟩ := by
  ext x; simp only [mulVec, dotProduct, Fintype.sum_sigma]
  rw [Fintype.sum_eq_single (Fin.last m)]
  · simp
  · intro j hj; refine Finset.sum_eq_zero fun y _ ↦ ?_
    rcases sigma_blockTridiag_cases ⟨Fin.last m, x⟩ ⟨j, y⟩ with
      ⟨k, _, _, h1, h2⟩ | ⟨k, x', y', h1, h2⟩ | ⟨k, _, _, h1, _⟩ | ⟨hd, hL, hU⟩
    · exact False.elim (hj ((Sigma.mk.inj h2).1.trans (Sigma.mk.inj h1).1.symm))
    · rw [h1, h2]; simp
    · exact False.elim (Fin.castSucc_ne_last k (Sigma.mk.inj h1).1.symm)
    · rw [blockTridiag_apply_eq_zero _ _ _ hd hL hU, zero_mul]

private lemma blockTridiag_zero_left_mulVec_castSucc
    (D : ∀ k : Fin (m + 1), Matrix (ν k) (ν k) R)
    (U : ∀ k : Fin m, Matrix (ν k.castSucc) (ν k.succ) R)
    (v : (Σ k : Fin (m + 1), ν k) → R) (k : Fin m) :
    (fun x ↦ (blockTridiag D (fun _ ↦ 0) U *ᵥ v) ⟨k.castSucc, x⟩) =
      D k.castSucc *ᵥ (fun y ↦ v ⟨k.castSucc, y⟩) + U k *ᵥ (fun y ↦ v ⟨k.succ, y⟩) := by
  ext x; simp only [mulVec, dotProduct, Fintype.sum_sigma, Pi.add_apply]
  rw [sum_univ_two_of_eq_zero _ (by simp [Fin.ext_iff] : k.castSucc ≠ k.succ)]
  · simp
  · intro j hj0 hj1; refine Finset.sum_eq_zero fun y _ ↦ ?_
    rcases sigma_blockTridiag_cases ⟨k.castSucc, x⟩ ⟨j, y⟩ with
      ⟨k', _, _, h1, h2⟩ | ⟨k', x', y', h1, h2⟩ | ⟨k', _, _, h1, h2⟩ | ⟨hd, hL, hU⟩
    · exact False.elim (hj0 ((Sigma.mk.inj h2).1.trans (Sigma.mk.inj h1).1.symm))
    · rw [h1, h2]; simp
    · have hk : k = k' := Fin.castSucc_injective _ (Sigma.mk.inj h1).1
      exact False.elim (hj1 ((Sigma.mk.inj h2).1.trans (hk ▸ rfl)))
    · rw [blockTridiag_apply_eq_zero _ _ _ hd hL hU, zero_mul]

end BidiagonalMulVec

end MulVec

/-! ### 3. Sweeping Schur Complements, Block LDU Factorization, and Block Thomas Solver -/

section Sweeping

private lemma mulVec_eq_iff_of_isUnit {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {M : Matrix ι ι R} (hM : IsUnit M) {x b : ι → R} :
    M *ᵥ x = b ↔ x = M⁻¹ *ᵥ b := by
  have hdet : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [← h, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  · rintro rfl; rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]

variable {m : ℕ} {ν : Fin (m + 1) → Type*} {R : Type*}
  [CommRing R] [∀ k, Fintype (ν k)] [∀ k, DecidableEq (ν k)]

section ExplicitDLU

variable (D : ∀ k : Fin (m + 1), Matrix (ν k) (ν k) R)
  (L : ∀ k : Fin m, Matrix (ν k.succ) (ν k.castSucc) R)
  (U : ∀ k : Fin m, Matrix (ν k.castSucc) (ν k.succ) R)

/-- Forward-sweeping Schur-complement pivot sequence of `PaperLib.Matrix.blockTridiag D L U`,
defined by `S 0 = D 0` and `S k.succ = D k.succ - L k * (S k.castSucc)⁻¹ * U k`. -/
noncomputable def blockTridiagSchur : ∀ k : Fin (m + 1), Matrix (ν k) (ν k) R :=
  Fin.induction (D 0) (fun k ih ↦ D k.succ - L k * ih⁻¹ * U k)

/-- Explicit `Fin.induction` unfolding equation for `PaperLib.Matrix.blockTridiagSchur`. -/
theorem blockTridiagSchur_def :
    blockTridiagSchur D L U = Fin.induction (D 0) (fun k ih ↦ D k.succ - L k * ih⁻¹ * U k) := by
  rfl

@[simp, grind =]
theorem blockTridiagSchur_zero : blockTridiagSchur D L U 0 = D 0 := Fin.induction_zero _ _

@[simp, grind =]
theorem blockTridiagSchur_succ (k : Fin m) :
    blockTridiagSchur D L U k.succ =
      D k.succ - L k * (blockTridiagSchur D L U k.castSucc)⁻¹ * U k :=
  Fin.induction_succ _ _ k

end ExplicitDLU

/-- Forward sweep of the block Thomas algorithm for pivot blocks `S` and subdiagonal blocks `L`,
solving `S 0 *ᵥ y 0 = f 0` and `L k *ᵥ y k.castSucc + S k.succ *ᵥ y k.succ = f k.succ`. -/
noncomputable def blockTridiagForward
    (S : ∀ k : Fin (m + 1), Matrix (ν k) (ν k) R)
    (L : ∀ k : Fin m, Matrix (ν k.succ) (ν k.castSucc) R)
    (f : ∀ k : Fin (m + 1), ν k → R) : ∀ k : Fin (m + 1), ν k → R :=
  Fin.induction ((S 0)⁻¹ *ᵥ f 0) (fun k ih ↦ (S k.succ)⁻¹ *ᵥ (f k.succ - L k *ᵥ ih))

/-- Explicit `Fin.induction` unfolding equation for `PaperLib.Matrix.blockTridiagForward`. -/
theorem blockTridiagForward_def
    (S : ∀ k : Fin (m + 1), Matrix (ν k) (ν k) R)
    (L : ∀ k : Fin m, Matrix (ν k.succ) (ν k.castSucc) R)
    (f : ∀ k : Fin (m + 1), ν k → R) :
    blockTridiagForward S L f =
      Fin.induction ((S 0)⁻¹ *ᵥ f 0) (fun k ih ↦ (S k.succ)⁻¹ *ᵥ (f k.succ - L k *ᵥ ih)) := by
  rfl

@[simp, grind =]
theorem blockTridiagForward_zero
    (S : ∀ k : Fin (m + 1), Matrix (ν k) (ν k) R)
    (L : ∀ k : Fin m, Matrix (ν k.succ) (ν k.castSucc) R)
    (f : ∀ k : Fin (m + 1), ν k → R) :
    blockTridiagForward S L f 0 = (S 0)⁻¹ *ᵥ f 0 :=
  Fin.induction_zero _ _

@[simp, grind =]
theorem blockTridiagForward_succ
    (S : ∀ k : Fin (m + 1), Matrix (ν k) (ν k) R)
    (L : ∀ k : Fin m, Matrix (ν k.succ) (ν k.castSucc) R)
    (f : ∀ k : Fin (m + 1), ν k → R) (k : Fin m) :
    blockTridiagForward S L f k.succ =
      (S k.succ)⁻¹ *ᵥ (f k.succ - L k *ᵥ blockTridiagForward S L f k.castSucc) :=
  Fin.induction_succ _ _ k

/-- Backward substitution of the block Thomas algorithm for pivot blocks `S` and superdiagonal
blocks `U`, solving `u (Fin.last m) = y (Fin.last m)` and
`u k.castSucc + (S k.castSucc)⁻¹ *ᵥ (U k *ᵥ u k.succ) = y k.castSucc`. -/
noncomputable def blockTridiagBackward
    (S : ∀ k : Fin (m + 1), Matrix (ν k) (ν k) R)
    (U : ∀ k : Fin m, Matrix (ν k.castSucc) (ν k.succ) R)
    (y : ∀ k : Fin (m + 1), ν k → R) : ∀ k : Fin (m + 1), ν k → R :=
  Fin.reverseInduction (y (Fin.last m))
    (fun k ih ↦ y k.castSucc - (S k.castSucc)⁻¹ *ᵥ (U k *ᵥ ih))

/-- Explicit `Fin.reverseInduction` unfolding equation for `PaperLib.Matrix.blockTridiagBackward`.
-/
theorem blockTridiagBackward_def
    (S : ∀ k : Fin (m + 1), Matrix (ν k) (ν k) R)
    (U : ∀ k : Fin m, Matrix (ν k.castSucc) (ν k.succ) R)
    (y : ∀ k : Fin (m + 1), ν k → R) :
    blockTridiagBackward S U y =
      Fin.reverseInduction (y (Fin.last m))
        (fun k ih ↦ y k.castSucc - (S k.castSucc)⁻¹ *ᵥ (U k *ᵥ ih)) := by
  rfl

@[simp, grind =]
theorem blockTridiagBackward_last
    (S : ∀ k : Fin (m + 1), Matrix (ν k) (ν k) R)
    (U : ∀ k : Fin m, Matrix (ν k.castSucc) (ν k.succ) R)
    (y : ∀ k : Fin (m + 1), ν k → R) :
    blockTridiagBackward S U y (Fin.last m) = y (Fin.last m) :=
  Fin.reverseInduction_last

@[simp, grind =]
theorem blockTridiagBackward_castSucc
    (S : ∀ k : Fin (m + 1), Matrix (ν k) (ν k) R)
    (U : ∀ k : Fin m, Matrix (ν k.castSucc) (ν k.succ) R)
    (y : ∀ k : Fin (m + 1), ν k → R) (k : Fin m) :
    blockTridiagBackward S U y k.castSucc =
      y k.castSucc - (S k.castSucc)⁻¹ *ᵥ (U k *ᵥ blockTridiagBackward S U y k.succ) :=
  Fin.reverseInduction_castSucc k

section Factors

variable (D : ∀ k : Fin (m + 1), Matrix (ν k) (ν k) R)
  (L : ∀ k : Fin m, Matrix (ν k.succ) (ν k.castSucc) R)
  (U : ∀ k : Fin m, Matrix (ν k.castSucc) (ν k.succ) R)

/-- Complete forward/backward block Thomas linear solver for
`PaperLib.Matrix.blockTridiag D L U *ᵥ u = f`. -/
noncomputable def blockTridiagSolve (f : (Σ k : Fin (m + 1), ν k) → R) :
    (Σ k : Fin (m + 1), ν k) → R :=
  fun ⟨k, x⟩ ↦ blockTridiagBackward (blockTridiagSchur D L U) U
    (blockTridiagForward (blockTridiagSchur D L U) L (fun j z ↦ f ⟨j, z⟩)) k x

/-- Explicit formula for `PaperLib.Matrix.blockTridiagSolve` in terms of
`PaperLib.Matrix.blockTridiagForward` and `PaperLib.Matrix.blockTridiagBackward`. -/
theorem blockTridiagSolve_def (f : (Σ k : Fin (m + 1), ν k) → R) :
    blockTridiagSolve D L U f = fun ⟨k, x⟩ ↦
      blockTridiagBackward (blockTridiagSchur D L U) U
        (blockTridiagForward (blockTridiagSchur D L U) L (fun j z ↦ f ⟨j, z⟩)) k x := by
  rfl

@[simp, grind =]
theorem blockTridiagSolve_apply (f : (Σ k : Fin (m + 1), ν k) → R)
    (k : Fin (m + 1)) (x : ν k) :
    blockTridiagSolve D L U f ⟨k, x⟩ =
      blockTridiagBackward (blockTridiagSchur D L U) U
        (blockTridiagForward (blockTridiagSchur D L U) L (fun j z ↦ f ⟨j, z⟩)) k x := by
  rfl

/-- Unit block lower bidiagonal factor in the block LDU decomposition of
`PaperLib.Matrix.blockTridiag`. -/
noncomputable def blockTridiagUnitLower :
    Matrix (Σ k : Fin (m + 1), ν k) (Σ k : Fin (m + 1), ν k) R :=
  blockTridiag (fun _ ↦ 1) (fun k ↦ L k * (blockTridiagSchur D L U k.castSucc)⁻¹) (fun _ ↦ 0)

/-- Explicit definition of `PaperLib.Matrix.blockTridiagUnitLower`. -/
theorem blockTridiagUnitLower_def :
    blockTridiagUnitLower D L U =
      blockTridiag (fun _ ↦ 1) (fun k ↦ L k * (blockTridiagSchur D L U k.castSucc)⁻¹)
        (fun _ ↦ 0) := by
  rfl

/-- Unit block upper bidiagonal factor in the block LDU decomposition of
`PaperLib.Matrix.blockTridiag`. -/
noncomputable def blockTridiagUnitUpper :
    Matrix (Σ k : Fin (m + 1), ν k) (Σ k : Fin (m + 1), ν k) R :=
  blockTridiag (fun _ ↦ 1) (fun _ ↦ 0) (fun k ↦ (blockTridiagSchur D L U k.castSucc)⁻¹ * U k)

/-- Explicit definition of `PaperLib.Matrix.blockTridiagUnitUpper`. -/
theorem blockTridiagUnitUpper_def :
    blockTridiagUnitUpper D L U =
      blockTridiag (fun _ ↦ 1) (fun _ ↦ 0)
        (fun k ↦ (blockTridiagSchur D L U k.castSucc)⁻¹ * U k) := by
  rfl

private lemma det_blockTridiag_one_zero_left
    (U' : ∀ k : Fin m, Matrix (ν k.castSucc) (ν k.succ) R) :
    (blockTridiag (fun _ ↦ 1) (fun _ ↦ 0) U').det = 1 := by
  rw [(blockTriangular_blockTridiag_zero_left (fun _ ↦ 1) U').det_fintype]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  rw [← det_reindex_self (Equiv.sigmaSubtype k)]
  have h1 : ((blockTridiag (fun _ ↦ 1) (fun _ ↦ 0) U').toSquareBlock Sigma.fst k).reindex
      (Equiv.sigmaSubtype k) (Equiv.sigmaSubtype k) = (1 : Matrix (ν k) (ν k) R) := by
    ext x y; simp [toSquareBlock_def, Equiv.sigmaSubtype]
  rw [h1, det_one]

@[simp]
theorem det_blockTridiagUnitUpper : (blockTridiagUnitUpper D L U).det = 1 :=
  det_blockTridiag_one_zero_left _

@[simp]
theorem det_blockTridiagUnitLower : (blockTridiagUnitLower D L U).det = 1 := by
  rw [← det_transpose, blockTridiagUnitLower_def, transpose_blockTridiag]
  simpa using det_blockTridiag_one_zero_left
    (fun k ↦ (L k * (blockTridiagSchur D L U k.castSucc)⁻¹)ᵀ)

/-- `PaperLib.Matrix.blockTridiagUnitUpper` is unconditionally invertible over any commutative
ring. -/
theorem isUnit_blockTridiagUnitUpper : IsUnit (blockTridiagUnitUpper D L U) := by
  rw [isUnit_iff_isUnit_det, det_blockTridiagUnitUpper]; exact isUnit_one

/-- `PaperLib.Matrix.blockTridiagUnitLower` is unconditionally invertible over any commutative
ring. -/
theorem isUnit_blockTridiagUnitLower : IsUnit (blockTridiagUnitLower D L U) := by
  rw [isUnit_iff_isUnit_det, det_blockTridiagUnitLower]; exact isUnit_one

end Factors

section LDUAndSolve

variable {D : ∀ k : Fin (m + 1), Matrix (ν k) (ν k) R}
  {L : ∀ k : Fin m, Matrix (ν k.succ) (ν k.castSucc) R}
  {U : ∀ k : Fin m, Matrix (ν k.castSucc) (ν k.succ) R}

private lemma blockTridiagUnitLower_mul_blockDiagonal'_of_castSucc
    (hS : ∀ k : Fin m, IsUnit (blockTridiagSchur D L U k.castSucc)) :
    blockTridiagUnitLower D L U * blockDiagonal' (blockTridiagSchur D L U) =
      blockTridiag (blockTridiagSchur D L U) L (fun _ ↦ 0) := by
  set S := blockTridiagSchur D L U
  ext i ⟨b, y⟩
  simp only [Matrix.mul_apply, Fintype.sum_sigma]
  rw [Fintype.sum_eq_single b]
  · have hsum : ∑ z : ν b, blockTridiagUnitLower D L U i ⟨b, z⟩ * blockDiagonal' S ⟨b, z⟩ ⟨b, y⟩ =
        ∑ z : ν b, blockTridiagUnitLower D L U i ⟨b, z⟩ * S b z y :=
      Finset.sum_congr rfl fun z _ ↦ by rw [blockDiagonal'_apply_eq]
    rw [hsum]
    rcases sigma_blockTridiag_cases i ⟨b, y⟩ with
      ⟨k, x, y', rfl, hjb⟩ | ⟨k, x, y', rfl, hjb⟩ | ⟨k, x, y', rfl, hjb⟩ | ⟨hd, hL, hU⟩
    · cases hjb; simp [blockTridiagUnitLower_def, ← Matrix.mul_apply]
    · cases hjb
      have hinv : (S k.castSucc)⁻¹ * S k.castSucc = 1 :=
        nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (hS k))
      have hlhs : ∑ z : ν k.castSucc,
          blockTridiagUnitLower D L U ⟨k.succ, x⟩ ⟨k.castSucc, z⟩ * S k.castSucc z y' =
          ((L k * (S k.castSucc)⁻¹) * S k.castSucc) x y' := by
        simp [blockTridiagUnitLower_def, S, ← Matrix.mul_apply]
      rw [hlhs, Matrix.mul_assoc, hinv, Matrix.mul_one, blockTridiag_apply_succ_castSucc]
    · cases hjb; simp [blockTridiagUnitLower_def]
    · rw [blockTridiag_apply_eq_zero _ _ _ hd hL hU]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      have h0 : blockTridiagUnitLower D L U i ⟨b, z⟩ = 0 :=
        blockTridiag_apply_eq_zero _ _ _ hd hL hU
      rw [h0, zero_mul]
  · intro l hl
    exact Finset.sum_eq_zero fun z _ ↦ by rw [blockDiagonal'_apply_ne _ z y hl, mul_zero]

private lemma blockTridiag_eq_mul_blockDiagonal'_mul_of_castSucc
    (hS : ∀ k : Fin m, IsUnit (blockTridiagSchur D L U k.castSucc)) :
    blockTridiag D L U =
      blockTridiagUnitLower D L U * blockDiagonal' (blockTridiagSchur D L U) *
        blockTridiagUnitUpper D L U := by
  rw [blockTridiagUnitLower_mul_blockDiagonal'_of_castSucc hS]
  set S := blockTridiagSchur D L U
  set A := blockTridiag S L (fun _ ↦ 0)
  set B := blockTridiagUnitUpper D L U
  symm; ext i j
  simp only [Matrix.mul_apply, Fintype.sum_sigma]
  have hA_zero : ∀ (a l : Fin (m + 1)) (x : ν a) (z : ν l),
      a ≠ l → l.val + 1 ≠ a.val → A ⟨a, x⟩ ⟨l, z⟩ = 0 := fun a l x z hal hLa ↦ by
    by_cases hUa : a.val + 1 = l.val
    · obtain ⟨k, rfl⟩ : ∃ k : Fin m, a = k.castSucc := ⟨⟨a.val, by omega⟩, Fin.ext rfl⟩
      obtain rfl : l = k.succ := Fin.ext hUa.symm; simp [A]
    · exact blockTridiag_apply_eq_zero _ _ _ hal hLa hUa
  have hB_zero : ∀ (l b : Fin (m + 1)) (z : ν l) (y : ν b),
      l ≠ b → l.val + 1 ≠ b.val → B ⟨l, z⟩ ⟨b, y⟩ = 0 := fun l b z y hlb hUb ↦ by
    by_cases hLb : b.val + 1 = l.val
    · obtain ⟨k, rfl⟩ : ∃ k : Fin m, b = k.castSucc := ⟨⟨b.val, by omega⟩, Fin.ext rfl⟩
      obtain rfl : l = k.succ := Fin.ext hLb.symm; simp [B, blockTridiagUnitUpper_def]
    · exact blockTridiag_apply_eq_zero _ _ _ hlb hLb hUb
  rcases sigma_blockTridiag_cases i j with
    ⟨k, x, y, rfl, rfl⟩ | ⟨k, x, y, rfl, rfl⟩ | ⟨k, x, y, rfl, rfl⟩ | ⟨hd, hL, hU⟩
  · refine Fin.cases ?_ ?_ k x y
    · intro x₀ y₀; rw [Fintype.sum_eq_single 0]
      · simp [A, B, blockTridiagUnitUpper_def, ← Matrix.mul_apply, S]
      · intro l hl
        exact Finset.sum_eq_zero fun z _ ↦ by
          rw [hA_zero 0 l x₀ z hl.symm (by simp), zero_mul]
    · intro k₀ x₁ y₁
      rw [sum_univ_two_of_eq_zero _ (by simp [Fin.ext_iff] : k₀.castSucc ≠ k₀.succ)]
      · simp only [A, B, blockTridiagUnitUpper_def, blockTridiag_apply_succ_castSucc,
          blockTridiag_apply_castSucc_succ, blockTridiag_apply_same, ← Matrix.mul_apply,
          Matrix.mul_one, ← Matrix.mul_assoc]
        simp [S]
      · intro l hl0 hl1; refine Finset.sum_eq_zero fun z _ ↦ ?_
        have hv0 : l.val ≠ k₀.val := fun h ↦ hl0 (Fin.ext h)
        rw [hA_zero k₀.succ l x₁ z hl1.symm (by simp [Fin.val_succ]; omega), zero_mul]
  · rw [Fintype.sum_eq_single k.castSucc]
    · simp [A, B, blockTridiagUnitUpper_def, ← Matrix.mul_apply]
    · intro l hl; refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hls : l = k.succ
      · subst hls
        rw [hB_zero k.succ k.castSucc z y (by simp [Fin.ext_iff])
          (by simp [Fin.val_succ, Fin.val_castSucc]; omega), mul_zero]
      · have hv0 : l.val ≠ k.val := fun h ↦ hl (Fin.ext h)
        rw [hA_zero k.succ l x z (Ne.symm hls) (by simp [Fin.val_succ]; omega), zero_mul]
  · rw [Fintype.sum_eq_single k.castSucc]
    · have hinv : S k.castSucc * (S k.castSucc)⁻¹ = 1 :=
        mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hS k))
      have hlhs : ∑ z : ν k.castSucc, A ⟨k.castSucc, x⟩ ⟨k.castSucc, z⟩ *
          B ⟨k.castSucc, z⟩ ⟨k.succ, y⟩ = (S k.castSucc * ((S k.castSucc)⁻¹ * U k)) x y := by
        simp [A, B, blockTridiagUnitUpper_def, S, ← Matrix.mul_apply]
      rw [hlhs, ← Matrix.mul_assoc, hinv, Matrix.one_mul, blockTridiag_apply_castSucc_succ]
    · intro l hl; refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hLa : l.val + 1 = k.castSucc.val
      · rw [hB_zero l k.succ z y (by intro h; subst h; simp at hLa; omega)
          (by simp [Fin.val_succ, Fin.val_castSucc] at hLa ⊢; omega), mul_zero]
      · rw [hA_zero k.castSucc l x z hl.symm hLa, zero_mul]
  · rw [blockTridiag_apply_eq_zero _ _ _ hd hL hU]
    refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun z _ ↦ ?_
    obtain ⟨a, x⟩ := i; obtain ⟨b, y⟩ := j
    change a ≠ b at hd; change b.val + 1 ≠ a.val at hL; change a.val + 1 ≠ b.val at hU
    by_cases hal : a = l
    · subst hal; rw [hB_zero a b z y hd hU, mul_zero]
    · by_cases hLa : l.val + 1 = a.val
      · rw [hB_zero l b z y (fun h ↦ hL (h ▸ hLa)) (fun h ↦ hd (Fin.ext (by omega))), mul_zero]
      · rw [hA_zero a l x z hal hLa, zero_mul]

/-- **Block LDU factorization** of `PaperLib.Matrix.blockTridiag`: when all sweeping Schur pivots
are invertible, `blockTridiag D L U` factors into unit block lower bidiagonal, block diagonal of
`blockTridiagSchur D L U`, and unit block upper bidiagonal factors. -/
theorem blockTridiag_eq_mul_blockDiagonal'_mul
    (hS : ∀ k : Fin (m + 1), IsUnit (blockTridiagSchur D L U k)) :
    blockTridiag D L U =
      blockTridiagUnitLower D L U * blockDiagonal' (blockTridiagSchur D L U) *
        blockTridiagUnitUpper D L U :=
  blockTridiag_eq_mul_blockDiagonal'_mul_of_castSucc fun k ↦ hS k.castSucc

/-- **Determinant product formula**: when all sweeping Schur pivots are invertible, the determinant
of `PaperLib.Matrix.blockTridiag D L U` equals the product of the determinants of its Schur
pivots. -/
theorem det_blockTridiag_eq_prod_schur
    (hS : ∀ k : Fin (m + 1), IsUnit (blockTridiagSchur D L U k)) :
    (blockTridiag D L U).det = ∏ k : Fin (m + 1), (blockTridiagSchur D L U k).det := by
  rw [blockTridiag_eq_mul_blockDiagonal'_mul hS, det_mul, det_mul,
    det_blockTridiagUnitLower, det_blockTridiagUnitUpper, det_blockDiagonal', one_mul, mul_one]

/-- If every sweeping Schur pivot is invertible, then `PaperLib.Matrix.blockTridiag D L U` is
invertible. -/
theorem isUnit_blockTridiag_of_isUnit_schur
    (hS : ∀ k : Fin (m + 1), IsUnit (blockTridiagSchur D L U k)) :
    IsUnit (blockTridiag D L U) := by
  rw [isUnit_iff_isUnit_det, det_blockTridiag_eq_prod_schur hS, IsUnit.prod_univ_iff]
  exact fun k ↦ (isUnit_iff_isUnit_det _).mp (hS k)

private lemma blockTridiag_lower_mulVec_eq_iff
    {S : ∀ k : Fin (m + 1), Matrix (ν k) (ν k) R}
    (hS : ∀ k : Fin (m + 1), IsUnit (S k))
    (L : ∀ k : Fin m, Matrix (ν k.succ) (ν k.castSucc) R)
    {y f : (Σ k : Fin (m + 1), ν k) → R} :
    blockTridiag S L (fun _ ↦ 0) *ᵥ y = f ↔
      y = fun ⟨k, x⟩ ↦ blockTridiagForward S L (fun j z ↦ f ⟨j, z⟩) k x := by
  constructor
  · intro h
    suffices ∀ k : Fin (m + 1),
        (fun x ↦ y ⟨k, x⟩) = blockTridiagForward S L (fun j z ↦ f ⟨j, z⟩) k by
      ext ⟨k, x⟩; exact congr_fun (this k) x
    refine Fin.induction ?_ ?_
    · have h0 : (fun x ↦ (blockTridiag S L (fun _ ↦ 0) *ᵥ y) ⟨0, x⟩) = fun x ↦ f ⟨0, x⟩ := by
        rw [h]
      rw [blockTridiag_zero_right_mulVec_zero] at h0
      rw [blockTridiagForward_zero]
      exact (mulVec_eq_iff_of_isUnit (hS 0)).mp h0
    · intro k ih
      have hk : (fun x ↦ (blockTridiag S L (fun _ ↦ 0) *ᵥ y) ⟨k.succ, x⟩) =
          fun x ↦ f ⟨k.succ, x⟩ := by rw [h]
      rw [blockTridiag_zero_right_mulVec_succ, ih, add_comm, ← eq_sub_iff_add_eq] at hk
      rw [blockTridiagForward_succ]
      exact (mulVec_eq_iff_of_isUnit (hS k.succ)).mp hk
  · rintro rfl; ext ⟨k, x⟩; revert x; rw [← funext_iff]
    refine Fin.induction ?_ ?_ k
    · rw [blockTridiag_zero_right_mulVec_zero]
      exact (mulVec_eq_iff_of_isUnit (hS 0)).mpr (blockTridiagForward_zero S L _)
    · intro j _
      rw [blockTridiag_zero_right_mulVec_succ, add_comm, ← eq_sub_iff_add_eq]
      exact (mulVec_eq_iff_of_isUnit (hS j.succ)).mpr (blockTridiagForward_succ S L _ j)

/-- When every sweeping Schur pivot is invertible, the inverse of
`blockDiagonal' (blockTridiagSchur D L U)` is the block-diagonal matrix of pivot inverses. -/
theorem inv_blockDiagonal'_blockTridiagSchur
    (hS : ∀ k : Fin (m + 1), IsUnit (blockTridiagSchur D L U k)) :
    (blockDiagonal' (blockTridiagSchur D L U))⁻¹ =
      blockDiagonal' (fun k ↦ (blockTridiagSchur D L U k)⁻¹) := by
  refine inv_eq_right_inv ?_
  rw [← blockDiagonal'_mul]
  have h1 : (fun k ↦ blockTridiagSchur D L U k * (blockTridiagSchur D L U k)⁻¹) = fun _ ↦ 1 :=
    funext fun k ↦ mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hS k))
  rw [h1]; exact blockDiagonal'_one

/-- **Forward sweep factor equivalence**: when every sweeping Schur pivot is invertible,
`(blockTridiagUnitLower D L U * blockDiagonal' (blockTridiagSchur D L U)) *ᵥ y = f` holds if and
only if `y` is given by `PaperLib.Matrix.blockTridiagForward`. -/
theorem blockTridiagUnitLower_mul_blockDiagonal'_mulVec_eq_iff
    (hS : ∀ k : Fin (m + 1), IsUnit (blockTridiagSchur D L U k))
    {y f : (Σ k : Fin (m + 1), ν k) → R} :
    (blockTridiagUnitLower D L U * blockDiagonal' (blockTridiagSchur D L U)) *ᵥ y = f ↔
      y = fun ⟨k, x⟩ ↦
        blockTridiagForward (blockTridiagSchur D L U) L (fun j z ↦ f ⟨j, z⟩) k x := by
  rw [blockTridiagUnitLower_mul_blockDiagonal'_of_castSucc (fun k ↦ hS k.castSucc),
    blockTridiag_lower_mulVec_eq_iff hS]

/-- **Backward sweep factor equivalence**: `blockTridiagUnitUpper D L U *ᵥ u = y` holds if and
only if `u` is given by `PaperLib.Matrix.blockTridiagBackward`. -/
theorem blockTridiagUnitUpper_mulVec_eq_iff
    {u y : (Σ k : Fin (m + 1), ν k) → R} :
    blockTridiagUnitUpper D L U *ᵥ u = y ↔
      u = fun ⟨k, x⟩ ↦
        blockTridiagBackward (blockTridiagSchur D L U) U (fun j z ↦ y ⟨j, z⟩) k x := by
  set S := blockTridiagSchur D L U
  constructor
  · intro h
    suffices ∀ k : Fin (m + 1),
        (fun x ↦ u ⟨k, x⟩) = blockTridiagBackward S U (fun j z ↦ y ⟨j, z⟩) k by
      ext ⟨k, x⟩; exact congr_fun (this k) x
    refine Fin.reverseInduction ?_ ?_
    · have hl : (fun x ↦ (blockTridiagUnitUpper D L U *ᵥ u) ⟨Fin.last m, x⟩) =
          fun x ↦ y ⟨Fin.last m, x⟩ := by rw [h]
      rw [blockTridiagUnitUpper_def, blockTridiag_zero_left_mulVec_last, one_mulVec] at hl
      rwa [blockTridiagBackward_last]
    · intro k ih
      have hk : (fun x ↦ (blockTridiagUnitUpper D L U *ᵥ u) ⟨k.castSucc, x⟩) =
          fun x ↦ y ⟨k.castSucc, x⟩ := by rw [h]
      rw [blockTridiagUnitUpper_def, blockTridiag_zero_left_mulVec_castSucc, one_mulVec,
        ← mulVec_mulVec, ih] at hk
      rw [blockTridiagBackward_castSucc]
      exact eq_sub_of_add_eq hk
  · rintro rfl; ext ⟨k, x⟩; revert x; rw [← funext_iff]
    refine Fin.reverseInduction ?_ ?_ k
    · rw [blockTridiagUnitUpper_def, blockTridiag_zero_left_mulVec_last, one_mulVec]
      dsimp only
      rw [blockTridiagBackward_last]
    · intro j _
      rw [blockTridiagUnitUpper_def, blockTridiag_zero_left_mulVec_castSucc, one_mulVec,
        ← mulVec_mulVec]
      dsimp only
      rw [blockTridiagBackward_castSucc, sub_add_cancel]

/-- **Block Thomas unique solvability**: when every sweeping Schur pivot is invertible,
`blockTridiag D L U *ᵥ u = f` holds if and only if `u = blockTridiagSolve D L U f`. -/
theorem blockTridiag_mulVec_eq_iff
    (hS : ∀ k : Fin (m + 1), IsUnit (blockTridiagSchur D L U k))
    {u f : (Σ k : Fin (m + 1), ν k) → R} :
    blockTridiag D L U *ᵥ u = f ↔ u = blockTridiagSolve D L U f := by
  rw [blockTridiag_eq_mul_blockDiagonal'_mul hS, ← mulVec_mulVec,
    blockTridiagUnitLower_mul_blockDiagonal'_mulVec_eq_iff hS,
    blockTridiagUnitUpper_mulVec_eq_iff, blockTridiagSolve_def]

/-- When every sweeping Schur pivot is invertible, `PaperLib.Matrix.blockTridiagSolve D L U f`
satisfies `blockTridiag D L U *ᵥ blockTridiagSolve D L U f = f`. -/
theorem blockTridiag_mulVec_blockTridiagSolve
    (hS : ∀ k : Fin (m + 1), IsUnit (blockTridiagSchur D L U k))
    (f : (Σ k : Fin (m + 1), ν k) → R) :
    blockTridiag D L U *ᵥ blockTridiagSolve D L U f = f :=
  (blockTridiag_mulVec_eq_iff hS).mpr rfl

/-- When every sweeping Schur pivot is invertible, `PaperLib.Matrix.blockTridiagSolve D L U` is a
left inverse to multiplication by `PaperLib.Matrix.blockTridiag D L U`. -/
theorem blockTridiagSolve_mulVec
    (hS : ∀ k : Fin (m + 1), IsUnit (blockTridiagSchur D L U k))
    (u : (Σ k : Fin (m + 1), ν k) → R) :
    blockTridiagSolve D L U (blockTridiag D L U *ᵥ u) = u :=
  ((blockTridiag_mulVec_eq_iff hS).mp rfl).symm

/-- When every sweeping Schur pivot is invertible, multiplying by `(blockTridiag D L U)⁻¹` agrees
with `PaperLib.Matrix.blockTridiagSolve D L U`. -/
theorem inv_blockTridiag_mulVec
    (hS : ∀ k : Fin (m + 1), IsUnit (blockTridiagSchur D L U k))
    (f : (Σ k : Fin (m + 1), ν k) → R) :
    (blockTridiag D L U)⁻¹ *ᵥ f = blockTridiagSolve D L U f := by
  refine (blockTridiag_mulVec_eq_iff hS).mp ?_
  rw [mulVec_mulVec, mul_nonsing_inv _
    ((isUnit_iff_isUnit_det _).mp (isUnit_blockTridiag_of_isUnit_schur hS)), one_mulVec]

end LDUAndSolve

end Sweeping

/-! ### 4. Positive-Definiteness Inheritance Along the Sweeping Schur Sequence -/

section PosDef

/-- Restricting the `(m + 2)`-block sweeping Schur sequence to the leading `(m + 1)` blocks via
`Fin.castSucc` coincides with the sweeping Schur sequence of the leading `(m + 1)`-block
submatrix. -/
@[simp, grind =]
theorem blockTridiagSchur_castSucc {m : ℕ} {ν : Fin (m + 2) → Type*} {R : Type*}
    [CommRing R] [∀ k, Fintype (ν k)] [∀ k, DecidableEq (ν k)]
    (D : ∀ k : Fin (m + 2), Matrix (ν k) (ν k) R)
    (L : ∀ k : Fin (m + 1), Matrix (ν k.succ) (ν k.castSucc) R)
    (U : ∀ k : Fin (m + 1), Matrix (ν k.castSucc) (ν k.succ) R)
    (k : Fin (m + 1)) :
    blockTridiagSchur D L U k.castSucc =
      blockTridiagSchur (fun j ↦ D j.castSucc) (fun j ↦ L j.castSucc)
        (fun j ↦ U j.castSucc) k := by
  refine Fin.induction ?_ ?_ k
  · simp
  · intro j ih
    change blockTridiagSchur D L U j.castSucc.succ = _
    rw [blockTridiagSchur_succ, blockTridiagSchur_succ, ih]; rfl

section Split

variable {m : ℕ} {ν : Fin (m + 2) → Type*}

private def blockSplitEquiv (ν : Fin (m + 2) → Type*) :
    ((Σ k : Fin (m + 1), ν k.castSucc) ⊕ ν (Fin.last (m + 1))) ≃ (Σ k : Fin (m + 2), ν k) where
  toFun := Sum.elim (fun ⟨k, x⟩ ↦ ⟨k.castSucc, x⟩) (fun x ↦ ⟨Fin.last (m + 1), x⟩)
  invFun p := Fin.lastCases (motive := fun k ↦ ν k → _)
    (fun x ↦ Sum.inr x) (fun k x ↦ Sum.inl ⟨k, x⟩) p.1 p.2
  left_inv := by rintro (⟨k, x⟩ | x) <;> simp
  right_inv := by rintro ⟨k, x⟩; refine Fin.lastCases ?_ ?_ k x <;> intro z <;> simp

private def blockBorderCol {R : Type*} [Zero R]
    (U_last : Matrix (ν (Fin.last m).castSucc) (ν (Fin.last (m + 1))) R) :
    Matrix (Σ k : Fin (m + 1), ν k.castSucc) (ν (Fin.last (m + 1))) R :=
  Matrix.of fun ⟨k, x⟩ y ↦ if h : k = Fin.last m then U_last (h ▸ x) y else 0

private def blockBorderRow {R : Type*} [Zero R]
    (L_last : Matrix (ν (Fin.last (m + 1))) (ν (Fin.last m).castSucc) R) :
    Matrix (ν (Fin.last (m + 1))) (Σ k : Fin (m + 1), ν k.castSucc) R :=
  Matrix.of fun x ⟨k, y⟩ ↦ if h : k = Fin.last m then L_last x (h ▸ y) else 0

private lemma blockBorderRow_eq_conjTranspose {R : Type*} [AddMonoid R] [StarAddMonoid R]
    (U_last : Matrix (ν (Fin.last m).castSucc) (ν (Fin.last (m + 1))) R) :
    blockBorderRow (ν := ν) U_lastᴴ = (blockBorderCol (ν := ν) U_last)ᴴ := by
  ext x ⟨k, y⟩
  by_cases h : k = Fin.last m
  · subst h; simp [blockBorderRow, blockBorderCol]
  · simp [blockBorderRow, blockBorderCol, h]

private lemma blockTridiag_submatrix_blockSplitEquiv {R : Type*} [Zero R]
    (D : ∀ k : Fin (m + 2), Matrix (ν k) (ν k) R)
    (L : ∀ k : Fin (m + 1), Matrix (ν k.succ) (ν k.castSucc) R)
    (U : ∀ k : Fin (m + 1), Matrix (ν k.castSucc) (ν k.succ) R) :
    (blockTridiag D L U).submatrix (blockSplitEquiv ν) (blockSplitEquiv ν) =
      fromBlocks
        (blockTridiag (fun k ↦ D k.castSucc) (fun k ↦ L k.castSucc) (fun k ↦ U k.castSucc))
        (blockBorderCol (ν := ν) (U (Fin.last m)))
        (blockBorderRow (ν := ν) (L (Fin.last m)))
        (D (Fin.last (m + 1))) := by
  ext (⟨a, x⟩ | x) (⟨b, y⟩ | y)
  · simp only [submatrix_apply, fromBlocks_apply₁₁]
    change blockTridiag D L U ⟨a.castSucc, x⟩ ⟨b.castSucc, y⟩ = _
    rcases sigma_blockTridiag_cases (ν := fun k ↦ ν k.castSucc) ⟨a, x⟩ ⟨b, y⟩ with
      ⟨k, x', y', h1, h2⟩ | ⟨k, x', y', h1, h2⟩ | ⟨k, x', y', h1, h2⟩ | ⟨hd, hL, hU⟩
    · cases h1; cases h2; simp
    · cases h1; cases h2
      simp
    · cases h1; cases h2
      simp
    · change a ≠ b at hd; change b.val + 1 ≠ a.val at hL; change a.val + 1 ≠ b.val at hU
      rw [blockTridiag_apply_eq_zero _ _ _ (by simpa [Fin.ext_iff] using hd) hL hU,
        blockTridiag_apply_eq_zero _ _ _ hd hL hU]
  · simp only [submatrix_apply, fromBlocks_apply₁₂, blockBorderCol, of_apply]
    change blockTridiag D L U ⟨a.castSucc, x⟩ ⟨Fin.last (m + 1), y⟩ = _
    by_cases h : a = Fin.last m
    · subst h; simpa using blockTridiag_apply_castSucc_succ D L U (Fin.last m) x y
    · have ha : a.val < m :=
      lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt) (by simpa [Fin.ext_iff] using h)
      rw [dite_eq_right_iff.mpr fun h' ↦ False.elim (h h')]
      exact blockTridiag_apply_eq_zero D L U (by simp [Fin.ext_iff]; omega)
        (by dsimp; omega) (by dsimp; omega)
  · simp only [submatrix_apply, fromBlocks_apply₂₁, blockBorderRow, of_apply]
    change blockTridiag D L U ⟨Fin.last (m + 1), x⟩ ⟨b.castSucc, y⟩ = _
    by_cases h : b = Fin.last m
    · subst h; simpa using blockTridiag_apply_succ_castSucc D L U (Fin.last m) x y
    · have hb : b.val < m :=
      lt_of_le_of_ne (Nat.le_of_lt_succ b.isLt) (by simpa [Fin.ext_iff] using h)
      rw [dite_eq_right_iff.mpr fun h' ↦ False.elim (h h')]
      exact blockTridiag_apply_eq_zero D L U (by simp [Fin.ext_iff]; omega)
        (by dsimp; omega) (by dsimp; omega)
  · simp [blockSplitEquiv]

section SchurBorder

variable {R : Type*} [CommRing R] [∀ k, Fintype (ν k)] [∀ k, DecidableEq (ν k)]

private lemma blockTridiagUnitLower_mul_blockBorderCol
    (D' : ∀ k : Fin (m + 1), Matrix (ν k.castSucc) (ν k.castSucc) R)
    (L' : ∀ k : Fin m, Matrix (ν k.succ.castSucc) (ν k.castSucc.castSucc) R)
    (U' : ∀ k : Fin m, Matrix (ν k.castSucc.castSucc) (ν k.succ.castSucc) R)
    (U_last : Matrix (ν (Fin.last m).castSucc) (ν (Fin.last (m + 1))) R) :
    blockTridiagUnitLower D' L' U' * blockBorderCol (ν := ν) U_last =
      blockBorderCol (ν := ν) U_last := by
  ext ⟨i, x⟩ y
  simp only [Matrix.mul_apply, Fintype.sum_sigma]
  rw [Fintype.sum_eq_single (Fin.last m)]
  · by_cases hi : i = Fin.last m
    · subst hi; simp [blockTridiagUnitLower_def, blockBorderCol, ← Matrix.mul_apply]
    · have hzero : ∀ z : ν (Fin.last m).castSucc,
          blockTridiagUnitLower D' L' U' ⟨i, x⟩ ⟨Fin.last m, z⟩ = 0 := fun z ↦ by
        rcases sigma_blockTridiag_cases (ν := fun k ↦ ν k.castSucc) ⟨i, x⟩ ⟨Fin.last m, z⟩ with
          ⟨k, _, _, h1, h2⟩ | ⟨k, _, _, _, h2⟩ | ⟨k, x', z', h1, h2⟩ | ⟨hd, hL, hU⟩
        · exact False.elim (hi ((Sigma.mk.inj h1).1.trans (Sigma.mk.inj h2).1.symm))
        · exact False.elim (Fin.castSucc_ne_last k (Sigma.mk.inj h2).1.symm)
        · rw [h1, h2]; simp [blockTridiagUnitLower_def]
        · exact blockTridiag_apply_eq_zero _ _ _ hd hL hU
      simp [blockBorderCol, hi, hzero]
  · intro k hk; exact Finset.sum_eq_zero fun z _ ↦ by simp [blockBorderCol, hk]

private lemma blockBorderRow_mul_blockTridiagUnitUpper
    (D' : ∀ k : Fin (m + 1), Matrix (ν k.castSucc) (ν k.castSucc) R)
    (L' : ∀ k : Fin m, Matrix (ν k.succ.castSucc) (ν k.castSucc.castSucc) R)
    (U' : ∀ k : Fin m, Matrix (ν k.castSucc.castSucc) (ν k.succ.castSucc) R)
    (L_last : Matrix (ν (Fin.last (m + 1))) (ν (Fin.last m).castSucc) R) :
    blockBorderRow (ν := ν) L_last * blockTridiagUnitUpper D' L' U' =
      blockBorderRow (ν := ν) L_last := by
  ext x ⟨j, y⟩
  simp only [Matrix.mul_apply, Fintype.sum_sigma]
  rw [Fintype.sum_eq_single (Fin.last m)]
  · by_cases hj : j = Fin.last m
    · subst hj; simp [blockTridiagUnitUpper_def, blockBorderRow, ← Matrix.mul_apply]
    · have hzero : ∀ z : ν (Fin.last m).castSucc,
          blockTridiagUnitUpper D' L' U' ⟨Fin.last m, z⟩ ⟨j, y⟩ = 0 := fun z ↦ by
        rcases sigma_blockTridiag_cases (ν := fun k ↦ ν k.castSucc) ⟨Fin.last m, z⟩ ⟨j, y⟩ with
          ⟨k, _, _, h1, h2⟩ | ⟨k, z', y', h1, h2⟩ | ⟨k, _, _, h1, _⟩ | ⟨hd, hL, hU⟩
        · exact False.elim (hj ((Sigma.mk.inj h2).1.trans (Sigma.mk.inj h1).1.symm))
        · rw [h1, h2]; simp [blockTridiagUnitUpper_def]
        · exact False.elim (Fin.castSucc_ne_last k (Sigma.mk.inj h1).1.symm)
        · exact blockTridiag_apply_eq_zero _ _ _ hd hL hU
      simp [blockBorderRow, hj, hzero]
  · intro k hk; exact Finset.sum_eq_zero fun z _ ↦ by simp [blockBorderRow, hk]

private lemma schur_last_eq_sub_border_mul_inv
    (D : ∀ k : Fin (m + 2), Matrix (ν k) (ν k) R)
    (L : ∀ k : Fin (m + 1), Matrix (ν k.succ) (ν k.castSucc) R)
    (U : ∀ k : Fin (m + 1), Matrix (ν k.castSucc) (ν k.succ) R)
    (hS : ∀ k : Fin (m + 1),
      IsUnit (blockTridiagSchur (fun j ↦ D j.castSucc) (fun j ↦ L j.castSucc)
        (fun j ↦ U j.castSucc) k)) :
    let T_init := blockTridiag (fun j ↦ D j.castSucc) (fun j ↦ L j.castSucc)
      (fun j ↦ U j.castSucc)
    D (Fin.last (m + 1)) -
        blockBorderRow (ν := ν) (L (Fin.last m)) * T_init⁻¹ *
          blockBorderCol (ν := ν) (U (Fin.last m)) =
      blockTridiagSchur D L U (Fin.last (m + 1)) := by
  set D' : ∀ k : Fin (m + 1), Matrix (ν k.castSucc) (ν k.castSucc) R := fun j ↦ D j.castSucc
  set L' : ∀ k : Fin m, Matrix (ν k.succ.castSucc) (ν k.castSucc.castSucc) R := fun j ↦ L j.castSucc
  set U' : ∀ k : Fin m, Matrix (ν k.castSucc.castSucc) (ν k.succ.castSucc) R := fun j ↦ U j.castSucc
  set S' := blockTridiagSchur D' L' U'
  set T_init := blockTridiag D' L' U'
  set U_u := blockTridiagUnitUpper D' L' U'
  set B_c := blockBorderCol (ν := ν) (U (Fin.last m))
  set B_r := blockBorderRow (ν := ν) (L (Fin.last m))
  set D_inv := blockDiagonal' (fun k ↦ (S' k)⁻¹)
  have hT_unit : IsUnit T_init := isUnit_blockTridiag_of_isUnit_schur hS
  have hU_det : IsUnit U_u.det := by simp [U_u]
  have hSD : blockDiagonal' S' * D_inv = 1 := by
    rw [← blockDiagonal'_mul]
    have h1 : (fun k ↦ S' k * (S' k)⁻¹) = fun _ ↦ 1 :=
      funext fun k ↦ mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hS k))
    rw [h1]; exact blockDiagonal'_one
  have hTX : T_init * (U_u⁻¹ * (D_inv * B_c)) = B_c := by
    have hfac : T_init = blockTridiagUnitLower D' L' U' * blockDiagonal' S' * U_u :=
      blockTridiag_eq_mul_blockDiagonal'_mul hS
    calc T_init * (U_u⁻¹ * (D_inv * B_c))
        = (blockTridiagUnitLower D' L' U' * blockDiagonal' S' * U_u) *
            (U_u⁻¹ * (D_inv * B_c)) := by rw [hfac]
      _ = blockTridiagUnitLower D' L' U' *
            (blockDiagonal' S' * ((U_u * U_u⁻¹) * (D_inv * B_c))) := by simp only [Matrix.mul_assoc]
      _ = blockTridiagUnitLower D' L' U' * B_c := by
            rw [mul_nonsing_inv _ hU_det, Matrix.one_mul, ← Matrix.mul_assoc (blockDiagonal' S'),
              hSD, Matrix.one_mul]
      _ = B_c := blockTridiagUnitLower_mul_blockBorderCol D' L' U' (U (Fin.last m))
  have hTinvB : T_init⁻¹ * B_c = U_u⁻¹ * (D_inv * B_c) := by
    calc T_init⁻¹ * B_c
        = (T_init⁻¹ * T_init) * (U_u⁻¹ * (D_inv * B_c)) := by rw [Matrix.mul_assoc, hTX]
      _ = U_u⁻¹ * (D_inv * B_c) := by
            rw [nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hT_unit), Matrix.one_mul]
  have hBrUinv : B_r * U_u⁻¹ = B_r := by
    calc B_r * U_u⁻¹
        = (B_r * U_u) * U_u⁻¹ := by
            rw [blockBorderRow_mul_blockTridiagUnitUpper D' L' U' (L (Fin.last m))]
      _ = B_r * (U_u * U_u⁻¹) := Matrix.mul_assoc _ _ _
      _ = B_r := by rw [mul_nonsing_inv _ hU_det, Matrix.mul_one]
  have hprod : B_r * T_init⁻¹ * B_c =
      L (Fin.last m) * (S' (Fin.last m))⁻¹ * U (Fin.last m) := by
    rw [Matrix.mul_assoc B_r, hTinvB, ← Matrix.mul_assoc B_r, hBrUinv,
      Matrix.mul_assoc (L (Fin.last m))]
    ext x y
    simp only [Matrix.mul_apply, Fintype.sum_sigma]
    rw [Fintype.sum_eq_single (Fin.last m)]
    · refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hrow : B_r x ⟨Fin.last m, z⟩ = L (Fin.last m) x z := by simp [B_r, blockBorderRow]
      have hinner : (∑ l : Fin (m + 1), ∑ w : ν l.castSucc,
          D_inv ⟨Fin.last m, z⟩ ⟨l, w⟩ * B_c ⟨l, w⟩ y) =
          ((S' (Fin.last m))⁻¹ * U (Fin.last m)) z y := by
        rw [Fintype.sum_eq_single (Fin.last m)]
        · simp [D_inv, B_c, blockBorderCol, ← Matrix.mul_apply]
        · intro l hl; exact Finset.sum_eq_zero fun w _ ↦ by simp [B_c, blockBorderCol, hl]
      rw [hrow, hinner, Matrix.mul_apply]
    · intro k hk; exact Finset.sum_eq_zero fun z _ ↦ by simp [B_r, blockBorderRow, hk]
  change D (Fin.last (m + 1)) - B_r * T_init⁻¹ * B_c =
    blockTridiagSchur D L U (Fin.last m).succ
  rw [hprod, blockTridiagSchur_succ, blockTridiagSchur_castSucc]; rfl

end SchurBorder

end Split

private lemma posDef_schur_fromBlocks₁₁ {α β K : Type*}
    [Fintype α] [Finite β] [DecidableEq α] [Field K] [PartialOrder K] [StarRing K]
    {A : Matrix α α K} {B : Matrix α β K} {D : Matrix β β K}
    (h : (fromBlocks A B Bᴴ D).PosDef) :
    (D - Bᴴ * A⁻¹ * B).PosDef := by
  classical
  cases nonempty_fintype β
  have hA : A.PosDef := h.submatrix Sum.inl_injective
  have hD : D.PosDef := h.submatrix Sum.inr_injective
  have hAdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA.isUnit
  have hAinv_herm : A⁻¹ᴴ = A⁻¹ := by rw [conjTranspose_nonsing_inv, hA.isHermitian.eq]
  have hHerm : (D - Bᴴ * A⁻¹ * B).IsHermitian :=
    hD.isHermitian.sub (by simp [IsHermitian, conjTranspose_mul, hAinv_herm, Matrix.mul_assoc])
  refine PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  set y : α → K := -(A⁻¹ *ᵥ (B *ᵥ x))
  set z : α ⊕ β → K := Sum.elim y x
  have hz : z ≠ 0 := fun hz0 ↦ hx (funext fun j ↦ congr_fun hz0 (Sum.inr j))
  have hpos := h.dotProduct_mulVec_pos hz
  have htop : A *ᵥ y + B *ᵥ x = 0 := by
    rw [show y = -(A⁻¹ *ᵥ (B *ᵥ x)) from rfl, mulVec_neg, mulVec_mulVec, mulVec_mulVec,
      mul_nonsing_inv _ hAdet, Matrix.one_mul, neg_add_cancel]
  have hbot : Bᴴ *ᵥ y + D *ᵥ x = (D - Bᴴ * A⁻¹ * B) *ᵥ x := by
    simp only [y, mulVec_neg, mulVec_mulVec, sub_mulVec, Matrix.mul_assoc]; abel
  have hmv : fromBlocks A B Bᴴ D *ᵥ z = Sum.elim (0 : α → K) ((D - Bᴴ * A⁻¹ * B) *ᵥ x) := by
    rw [fromBlocks_mulVec]
    have hz1 : z ∘ Sum.inl = y := rfl
    have hz2 : z ∘ Sum.inr = x := rfl
    rw [hz1, hz2, htop, hbot]
  rw [hmv] at hpos
  simpa [z, dotProduct, Fintype.sum_sum_type] using hpos

/-- **Positive-definiteness inheritance along the sweeping Schur sequence**: if a block-tridiagonal
matrix over an ordered `⋆`-field `K` (such as `ℝ`) is positive definite, then every sweeping Schur
complement `PaperLib.Matrix.blockTridiagSchur D L U k` is positive definite. -/
theorem posDef_blockTridiagSchur {m : ℕ} {ν : Fin (m + 1) → Type*} {K : Type*}
    [Field K] [PartialOrder K] [StarRing K] [∀ k, Fintype (ν k)] [∀ k, DecidableEq (ν k)]
    {D : ∀ k : Fin (m + 1), Matrix (ν k) (ν k) K}
    {L : ∀ k : Fin m, Matrix (ν k.succ) (ν k.castSucc) K}
    {U : ∀ k : Fin m, Matrix (ν k.castSucc) (ν k.succ) K}
    (hT : (blockTridiag D L U).PosDef) (k : Fin (m + 1)) :
    (blockTridiagSchur D L U k).PosDef := by
  induction m with
  | zero =>
    obtain rfl : k = 0 := Fin.eq_zero k
    rw [blockTridiagSchur_zero]
    have hsub : (blockTridiag D L U).submatrix (fun x ↦ ⟨0, x⟩) (fun x ↦ ⟨0, x⟩) = D 0 := by
      ext x y; simp
    rw [← hsub]
    exact hT.submatrix (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2)
  | succ m ih =>
    have hLU : ∀ j : Fin (m + 1), L j = (U j)ᴴ :=
      (isHermitian_blockTridiag_iff.mp hT.isHermitian).2
    have hsplit_pd : ((blockTridiag D L U).submatrix (blockSplitEquiv ν)
        (blockSplitEquiv ν)).PosDef := hT.submatrix (blockSplitEquiv ν).injective
    rw [blockTridiag_submatrix_blockSplitEquiv, hLU (Fin.last m),
      blockBorderRow_eq_conjTranspose] at hsplit_pd
    have hT'_pd : (blockTridiag (fun j ↦ D j.castSucc) (fun j ↦ L j.castSucc)
        (fun j ↦ U j.castSucc)).PosDef := hsplit_pd.submatrix Sum.inl_injective
    have ih' := ih hT'_pd
    refine Fin.lastCases ?_ ?_ k
    · have hschur_eq := schur_last_eq_sub_border_mul_inv D L U fun j ↦ (ih' j).isUnit
      rw [hLU (Fin.last m), blockBorderRow_eq_conjTranspose] at hschur_eq
      rw [← hschur_eq]
      exact posDef_schur_fromBlocks₁₁ hsplit_pd
    · intro j; rw [blockTridiagSchur_castSucc]; exact ih' j

/-- **Unconditional solvability for positive-definite block-tridiagonal systems**: when
`PaperLib.Matrix.blockTridiag D L U` is positive definite over an ordered `⋆`-field, no auxiliary
pivot nonsingularity assumption is needed for `PaperLib.Matrix.blockTridiagSolve`. -/
theorem blockTridiag_mulVec_eq_iff_of_posDef {m : ℕ} {ν : Fin (m + 1) → Type*} {K : Type*}
    [Field K] [PartialOrder K] [StarRing K] [∀ k, Fintype (ν k)] [∀ k, DecidableEq (ν k)]
    {D : ∀ k : Fin (m + 1), Matrix (ν k) (ν k) K}
    {L : ∀ k : Fin m, Matrix (ν k.succ) (ν k.castSucc) K}
    {U : ∀ k : Fin m, Matrix (ν k.castSucc) (ν k.succ) K}
    (hT : (blockTridiag D L U).PosDef) {u f : (Σ k : Fin (m + 1), ν k) → K} :
    blockTridiag D L U *ᵥ u = f ↔ u = blockTridiagSolve D L U f :=
  blockTridiag_mulVec_eq_iff fun k ↦ (posDef_blockTridiagSchur hT k).isUnit

/-- **Positive determinant product formula for positive-definite block-tridiagonal matrices**:
when `PaperLib.Matrix.blockTridiag D L U` is positive definite over an ordered `⋆`-field `K`
(such as `ℝ` or `ℂ` with `ComplexOrder`), its determinant is strictly positive and equals the
product of the determinants of its sweeping Schur pivots. -/
theorem det_blockTridiag_pos_and_eq_prod_of_posDef {m : ℕ} {ν : Fin (m + 1) → Type*} {K : Type*}
    [Field K] [PartialOrder K] [StarRing K] [IsOrderedRing K] [PosMulReflectLT K]
    [∀ k, Fintype (ν k)] [∀ k, DecidableEq (ν k)]
    {D : ∀ k : Fin (m + 1), Matrix (ν k) (ν k) K}
    {L : ∀ k : Fin m, Matrix (ν k.succ) (ν k.castSucc) K}
    {U : ∀ k : Fin m, Matrix (ν k.castSucc) (ν k.succ) K}
    (hT : (blockTridiag D L U).PosDef) :
    0 < (blockTridiag D L U).det ∧
      (blockTridiag D L U).det = ∏ k : Fin (m + 1), (blockTridiagSchur D L U k).det :=
  ⟨hT.det_pos, det_blockTridiag_eq_prod_schur fun k ↦ (posDef_blockTridiagSchur hT k).isUnit⟩

end PosDef

/-! ### 5. Concrete Positive and Sharpness Witnesses over `ℝ` -/

section Witnesses

private theorem posDef_blockTridiag_three_scalar_witness :
    let D : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ := ![2, 2, 2]
    let L : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![-1, -1]
    let U : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![-1, -1]
    let f : (Σ _ : Fin 3, Fin 1) → ℝ := fun ⟨k, _⟩ ↦ (![1, 0, 1] : Fin 3 → ℝ) k
    (blockTridiag D L U).IsSymm ∧
      (blockTridiag D L U).PosDef ∧
      (∀ k : Fin 3, (blockTridiagSchur D L U k).PosDef) ∧
      blockTridiagSchur D L U 0 0 0 = 2 ∧
      blockTridiagSchur D L U 1 0 0 = 3 / 2 ∧
      blockTridiagSchur D L U 2 0 0 = 4 / 3 ∧
      (blockTridiag D L U).det = 4 ∧
      blockTridiagForward (blockTridiagSchur D L U) L (fun j z ↦ f ⟨j, z⟩) 0 0 = 1 / 2 ∧
      blockTridiagForward (blockTridiagSchur D L U) L (fun j z ↦ f ⟨j, z⟩) 1 0 = 1 / 3 ∧
      blockTridiagForward (blockTridiagSchur D L U) L (fun j z ↦ f ⟨j, z⟩) 2 0 = 1 ∧
      (blockTridiagSolve D L U f = fun ⟨k, _⟩ ↦ (![1, 1, 1] : Fin 3 → ℝ) k) ∧
      blockTridiag D L U *ᵥ blockTridiagSolve D L U f = f := by
  intro D L U f
  have h2_00 : (2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 2 := by
    rw [← one_add_one_eq_two]; simp; norm_num
  have hSymm : (blockTridiag D L U).IsSymm := by
    rw [isSymm_blockTridiag_iff]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [D]
    · fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [L, U]
  have hHerm : (blockTridiag D L U).IsHermitian := by
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  have hPD : (blockTridiag D L U).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
    set x0 := x ⟨0, 0⟩; set x1 := x ⟨1, 0⟩; set x2 := x ⟨2, 0⟩
    have hmv0 : (blockTridiag D L U *ᵥ x) ⟨0, 0⟩ = 2 * x0 - x1 := by
      rw [blockTridiag_mulVec_zero]; simp [D, U, mulVec, dotProduct, h2_00, x0, x1]; ring
    have hmv1 : (blockTridiag D L U *ᵥ x) ⟨1, 0⟩ = -x0 + 2 * x1 - x2 := by
      change (blockTridiag D L U *ᵥ x) ⟨(0 : Fin 1).castSucc.succ, 0⟩ = _
      rw [blockTridiag_mulVec_castSucc_succ]
      simp [D, L, U, mulVec, dotProduct, h2_00, x0, x1, x2]; ring
    have hmv2 : (blockTridiag D L U *ᵥ x) ⟨2, 0⟩ = -x1 + 2 * x2 := by
      change (blockTridiag D L U *ᵥ x) ⟨Fin.last 2, 0⟩ = _
      rw [blockTridiag_mulVec_last]; simp [D, L, mulVec, dotProduct, h2_00, x1, x2]
    have hquad : star x ⬝ᵥ (blockTridiag D L U *ᵥ x) =
        x0 ^ 2 + (x0 - x1) ^ 2 + (x1 - x2) ^ 2 + x2 ^ 2 := by
      simp only [dotProduct, Fintype.sum_sigma, Fin.sum_univ_one, star_trivial, Pi.star_apply]
      rw [Fin.sum_univ_three, hmv0, hmv1, hmv2]
      change x0 * (2 * x0 - x1) + x1 * (-x0 + 2 * x1 - x2) + x2 * (-x1 + 2 * x2) = _
      ring
    rw [hquad]; by_contra! hle
    have z0 : x0 = 0 := sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg x0, sq_nonneg (x0 - x1), sq_nonneg (x1 - x2), sq_nonneg x2])
    have z1 : x1 = 0 := by
      have : x0 - x1 = 0 := sq_eq_zero_iff.mp
        (by nlinarith [sq_nonneg x0, sq_nonneg (x0 - x1), sq_nonneg (x1 - x2), sq_nonneg x2])
      linarith
    have z2 : x2 = 0 := sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg x0, sq_nonneg (x0 - x1), sq_nonneg (x1 - x2), sq_nonneg x2])
    apply hx; ext ⟨k, i⟩; fin_cases i; fin_cases k <;> assumption
  have hSchurPD := posDef_blockTridiagSchur hPD
  have hS0 : blockTridiagSchur D L U 0 = Matrix.of fun _ _ ↦ (2 : ℝ) := by
    ext i j; fin_cases i; fin_cases j; simpa [D] using h2_00
  have hS0_inv : (blockTridiagSchur D L U 0)⁻¹ = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by
    rw [hS0, inv_def]; ext i j; fin_cases i; fin_cases j; simp [adjugate_fin_one]
  have hS1 : blockTridiagSchur D L U 1 = Matrix.of fun _ _ ↦ (3 / 2 : ℝ) := by
    change blockTridiagSchur D L U (0 : Fin 2).succ = _
    rw [blockTridiagSchur_succ]
    change D 1 - L 0 * (blockTridiagSchur D L U 0)⁻¹ * U 0 = _
    rw [hS0_inv]; ext i j; fin_cases i; fin_cases j
    change D 1 0 0 - (L 0 * (Matrix.of fun _ _ : Fin 1 ↦ (1 / 2 : ℝ)) * U 0) 0 0 = 3 / 2
    simp [D, L, U, Matrix.mul_apply, h2_00]; norm_num
  have hS1_inv : (blockTridiagSchur D L U 1)⁻¹ = Matrix.of fun _ _ ↦ (2 / 3 : ℝ) := by
    rw [hS1, inv_def]; ext i j; fin_cases i; fin_cases j; simp [adjugate_fin_one]
  have hS2 : blockTridiagSchur D L U 2 = Matrix.of fun _ _ ↦ (4 / 3 : ℝ) := by
    change blockTridiagSchur D L U (1 : Fin 2).succ = _
    rw [blockTridiagSchur_succ]
    change D 2 - L 1 * (blockTridiagSchur D L U 1)⁻¹ * U 1 = _
    rw [hS1_inv]; ext i j; fin_cases i; fin_cases j
    change D 2 0 0 - (L 1 * (Matrix.of fun _ _ : Fin 1 ↦ (2 / 3 : ℝ)) * U 1) 0 0 = 4 / 3
    simp [D, L, U, Matrix.mul_apply, h2_00]; norm_num
  have hS2_inv : (blockTridiagSchur D L U 2)⁻¹ = Matrix.of fun _ _ ↦ (3 / 4 : ℝ) := by
    rw [hS2, inv_def]; ext i j; fin_cases i; fin_cases j; simp [adjugate_fin_one]
  have hdet : (blockTridiag D L U).det = 4 := by
    rw [det_blockTridiag_eq_prod_schur fun k ↦ (hSchurPD k).isUnit,
      Fin.prod_univ_three, hS0, hS1, hS2]; simp; norm_num
  let y := blockTridiagForward (blockTridiagSchur D L U) L (fun j z ↦ f ⟨j, z⟩)
  have hy0 : y 0 = fun _ ↦ (1 / 2 : ℝ) := by
    ext i; fin_cases i; dsimp only [y]
    rw [blockTridiagForward_zero, hS0_inv]; simp [f, mulVec, dotProduct]
  have hy1 : y 1 = fun _ ↦ (1 / 3 : ℝ) := by
    ext i; fin_cases i
    change blockTridiagForward (blockTridiagSchur D L U) L (fun j z ↦ f ⟨j, z⟩)
      (0 : Fin 2).succ 0 = 1 / 3
    rw [blockTridiagForward_succ, Fin.castSucc_zero,
      show blockTridiagForward (blockTridiagSchur D L U) L (fun j z ↦ f ⟨j, z⟩) 0 = y 0 from rfl,
      hy0, show (0 : Fin 2).succ = 1 from rfl, hS1_inv]
    simp [L, f, mulVec, dotProduct]; norm_num
  have hy2 : y 2 = fun _ ↦ (1 : ℝ) := by
    ext i; fin_cases i
    change blockTridiagForward (blockTridiagSchur D L U) L (fun j z ↦ f ⟨j, z⟩)
      (1 : Fin 2).succ 0 = 1
    rw [blockTridiagForward_succ, Fin.castSucc_one,
      show blockTridiagForward (blockTridiagSchur D L U) L (fun j z ↦ f ⟨j, z⟩) 1 = y 1 from rfl,
      hy1, show (1 : Fin 2).succ = 2 from rfl, hS2_inv]
    simp [L, f, mulVec, dotProduct]; norm_num
  have hsolve : blockTridiagSolve D L U f = fun ⟨k, _⟩ ↦ (![1, 1, 1] : Fin 3 → ℝ) k := by
    symm; rw [← blockTridiag_mulVec_eq_iff_of_posDef hPD]
    ext ⟨k, i⟩; fin_cases i; fin_cases k
    · change (blockTridiag D L U *ᵥ _) ⟨0, 0⟩ = f ⟨0, 0⟩
      rw [blockTridiag_mulVec_zero]; simp [D, U, f, mulVec, dotProduct, h2_00]; norm_num
    · change (blockTridiag D L U *ᵥ _) ⟨(0 : Fin 1).castSucc.succ, 0⟩ = f ⟨1, 0⟩
      rw [blockTridiag_mulVec_castSucc_succ]
      simp [D, L, U, f, mulVec, dotProduct, h2_00]; norm_num
    · change (blockTridiag D L U *ᵥ _) ⟨Fin.last 2, 0⟩ = f ⟨2, 0⟩
      rw [blockTridiag_mulVec_last]; simp [D, L, f, mulVec, dotProduct, h2_00]; norm_num
  exact ⟨hSymm, hPD, hSchurPD, by simp [hS0], by simp [hS1], by simp [hS2], hdet,
    congr_fun hy0 0, congr_fun hy1 0, congr_fun hy2 0, hsolve,
    blockTridiag_mulVec_blockTridiagSolve (fun k ↦ (hSchurPD k).isUnit) f⟩

private theorem isUnit_blockTridiag_not_isUnit_schur_witness :
    let D : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![0, 0]
    let L : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := ![Matrix.of ![![1]]]
    let U : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := ![Matrix.of ![![1]]]
    let f : (Σ _ : Fin 2, Fin 1) → ℝ := fun ⟨k, _⟩ ↦ (![1, 0] : Fin 2 → ℝ) k
    (blockTridiag D L U).IsSymm ∧
      IsUnit (blockTridiag D L U) ∧
      blockTridiag D L U * blockTridiag D L U = 1 ∧
      (blockTridiag D L U).det = -1 ∧
      ¬(blockTridiag D L U).PosSemidef ∧
      ¬(-(blockTridiag D L U)).PosSemidef ∧
      ¬(blockTridiag D L U).PosDef ∧
      ¬IsUnit (blockTridiagSchur D L U 0) ∧
      blockTridiagSolve D L U f = 0 ∧
      blockTridiag D L U *ᵥ blockTridiagSolve D L U f = 0 ∧
      blockTridiag D L U *ᵥ blockTridiagSolve D L U f ≠ f := by
  intro D L U f
  have h01 : blockTridiag D L U ⟨0, 0⟩ ⟨1, 0⟩ = 1 := blockTridiag_apply_castSucc_succ D L U 0 0 0
  have h10 : blockTridiag D L U ⟨1, 0⟩ ⟨0, 0⟩ = 1 := blockTridiag_apply_succ_castSucc D L U 0 0 0
  have hSymm : (blockTridiag D L U).IsSymm := by
    rw [isSymm_blockTridiag_iff]
    refine ⟨fun k ↦ by fin_cases k <;> simp [D, isSymm_zero], fun k ↦ ?_⟩
    fin_cases k; ext i j; fin_cases i; fin_cases j; simp [L, U]
  have hsq : blockTridiag D L U * blockTridiag D L U = 1 := by
    ext ⟨a, i⟩ ⟨b, j⟩; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_one]
    rw [Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp [D, h01, h10]
  have hUnit : IsUnit (blockTridiag D L U) := IsUnit.of_mul_eq_one _ hsq
  let e : Fin 2 ≃ (Σ _ : Fin 2, Fin 1) :=
    { toFun := fun k ↦ ⟨k, 0⟩
      invFun := Sigma.fst
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨k, i⟩ ↦ by fin_cases i; rfl }
  have hdet : (blockTridiag D L U).det = -1 := by
    rw [← det_submatrix_equiv_self e, det_fin_two]
    simp [e, D, h01, h10]
  have hnotPSD : ¬(blockTridiag D L U).PosSemidef := fun hPSD ↦ by
    let v : (Σ _ : Fin 2, Fin 1) → ℝ := fun ⟨k, _⟩ ↦ (![1, -1] : Fin 2 → ℝ) k
    have hnn := hPSD.dotProduct_mulVec_nonneg v
    have hval : star v ⬝ᵥ (blockTridiag D L U *ᵥ v) = -2 := by
      simp only [dotProduct, mulVec, Fintype.sum_sigma, Fin.sum_univ_succ, Fin.sum_univ_zero,
        star_trivial, Pi.star_apply, Fin.isValue, Fin.succ_zero_eq_one, v, D,
        blockTridiag_apply_same, h01, h10, cons_val_zero, cons_val_one]
      norm_num
    rw [hval] at hnn; norm_num at hnn
  have hnotNegPSD : ¬(-(blockTridiag D L U)).PosSemidef := fun hPSD ↦ by
    let v : (Σ _ : Fin 2, Fin 1) → ℝ := fun _ ↦ 1
    have hnn := hPSD.dotProduct_mulVec_nonneg v
    have hval : star v ⬝ᵥ (-(blockTridiag D L U) *ᵥ v) = -2 := by
      rw [neg_mulVec, dotProduct_neg]
      simp only [dotProduct, mulVec, Fintype.sum_sigma, Fin.sum_univ_succ, Fin.sum_univ_zero,
        star_trivial, Pi.star_apply, Fin.isValue, Fin.succ_zero_eq_one, v, D,
        blockTridiag_apply_same, h01, h10, cons_val_zero, cons_val_one]
      norm_num
    rw [hval] at hnn; norm_num at hnn
  have hNotPD : ¬(blockTridiag D L U).PosDef := fun hPD ↦ hnotPSD hPD.posSemidef
  have hNotSchur : ¬IsUnit (blockTridiagSchur D L U 0) := by
    rw [blockTridiagSchur_zero]
    change ¬IsUnit (0 : Matrix (Fin 1) (Fin 1) ℝ)
    rw [isUnit_iff_isUnit_det, det_fin_one]; simp
  have hinv0 : (0 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 0 := by
    rw [inv_def]; ext i j; fin_cases i; fin_cases j; simp
  have hS0 : blockTridiagSchur D L U 0 = 0 := blockTridiagSchur_zero D L U
  have hS1 : blockTridiagSchur D L U 1 = 0 := by
    change blockTridiagSchur D L U (0 : Fin 1).succ = 0
    rw [blockTridiagSchur_succ, Fin.castSucc_zero, hS0]
    ext i j; fin_cases i; fin_cases j; simp [D]
  have hy_zero : blockTridiagForward (blockTridiagSchur D L U) L (fun j z ↦ f ⟨j, z⟩) = 0 := by
    funext k; fin_cases k
    · change blockTridiagForward (blockTridiagSchur D L U) L _ 0 = 0
      rw [blockTridiagForward_zero, hS0, hinv0, zero_mulVec]
    · change blockTridiagForward (blockTridiagSchur D L U) L _ (0 : Fin 1).succ = 0
      rw [blockTridiagForward_succ, show (0 : Fin 1).succ = 1 from rfl, hS1, hinv0, zero_mulVec]
  have hSolveZero : blockTridiagSolve D L U f = 0 := by
    ext ⟨k, i⟩; fin_cases i; fin_cases k
    · change blockTridiagBackward (blockTridiagSchur D L U) U _ (0 : Fin 1).castSucc 0 = 0
      rw [hy_zero, blockTridiagBackward_castSucc, show (0 : Fin 1).succ = Fin.last 1 from rfl,
        blockTridiagBackward_last, Fin.castSucc_zero, hS0, hinv0, zero_mulVec]; simp
    · change blockTridiagBackward (blockTridiagSchur D L U) U _ (Fin.last 1) 0 = 0
      rw [hy_zero, blockTridiagBackward_last]; rfl
  have hMvZero : blockTridiag D L U *ᵥ blockTridiagSolve D L U f = 0 := by
    rw [hSolveZero, mulVec_zero]
  have hFail : blockTridiag D L U *ᵥ blockTridiagSolve D L U f ≠ f := by
    rw [hMvZero]; intro hEq
    have hv := congr_fun hEq ⟨0, 0⟩; simp [f] at hv
  exact ⟨hSymm, hUnit, hsq, hdet, hnotPSD, hnotNegPSD, hNotPD, hNotSchur,
    hSolveZero, hMvZero, hFail⟩

end Witnesses

end PaperLib.Matrix
