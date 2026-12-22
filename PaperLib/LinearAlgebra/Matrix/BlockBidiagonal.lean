/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.BlockSparse
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Block Lower Bidiagonal Matrices and Explicit Two-Sided Inverse

This module reuses `Matrix.prodBlock` from `PaperLib.Analysis.Matrix.BlockSparse` and develops
block assembly (`Matrix.ofBlocks`), block multiplication, and block lower bidiagonal matrices on
`Fin L × n` over arbitrary associative unital rings, together with their explicit closed-form
two-sided inverses expressed via descending non-commutative block products. All results are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Matrix.ofBlocks`: block assembly on `Fin L × n` inverse to `Matrix.prodBlock`.
* `Matrix.blockLowerBidiagonal`, `Matrix.IsBlockLowerBidiagonal`: constructor and structural
  predicate for block lower bidiagonal matrices (main diagonal blocks `D` and first subdiagonal
  blocks `S`).
* `Matrix.blockBidiagChain`: descending non-commutative block product chain
  `Dinv i * (S i * Dinv (i - 1)) * ... * (S (j + 1) * Dinv j)` for `j ≤ i < L`.
* `Matrix.blockLowerBidiagonalInv`: explicit block lower triangular inverse matrix with `(i, j)`
  block `(-1) ^ (i - j) • blockBidiagChain Dinv S i j` for `j ≤ i`.

## Main results

* `Matrix.prodBlock_ofBlocks`, `Matrix.ofBlocks_prodBlock`, `Matrix.ext_prodBlock`,
  `Matrix.prodBlock_one`, `Matrix.prodBlock_mul`, `Matrix.ofBlocks_mul`: block-algebra laws on
  `Fin L × n`.
* `Matrix.eq_blockLowerBidiagonal_of_isBlockLowerBidiagonal`, `Matrix.isBlockLowerBidiagonal_iff`,
  `Matrix.det_of_isBlockLowerBidiagonal`, `Matrix.det_blockLowerBidiagonal`: canonical
  decomposition and block-triangular determinant factorization.
* `Matrix.blockBidiagChain_succ`, `Matrix.blockBidiagChain_succ_right`: left- and right-peeling
  recurrences for descending block product chains.
* `Matrix.blockLowerBidiagonal_mul_blockLowerBidiagonalInv`,
  `Matrix.blockLowerBidiagonalInv_mul_blockLowerBidiagonal`,
  `Matrix.isUnit_blockLowerBidiagonal_of_isUnit`: two-sided inverse identities and unit criterion
  over arbitrary associative unital rings.
* `Matrix.isUnit_blockLowerBidiagonal_iff`, `Matrix.inv_blockLowerBidiagonal`,
  `Matrix.prodBlock_inv_blockLowerBidiagonal_last_zero`,
  `Matrix.prodBlock_inv_blockLowerBidiagonal_last_zero_eq_listProd`,
  `Matrix.det_prodBlock_inv_blockLowerBidiagonal_last_zero`: commutative-ring unit equivalence,
  closed-form matrix inverse, and bottom-left block formulas.

## References

* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  2012, doi:10.56021/9781421407944, ISBN 9781421408590.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  doi:10.1017/cbo9781139020411, ISBN 9780521548236.
* Matteo Nerini, Gabriele Gradoni, Bruno Clerckx, *Physics-Compliant Modeling and Scaling Laws
  of Multi-RIS Aided Systems*, arXiv:2410.13089 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Block assembly and algebra on `Fin L × n` -/

section BlockOperations

variable {L : ℕ} {n : Type*} {R : Type*}

/-- Assemble a `Fin L × n` block matrix from a block array `B : Fin L → Fin L → Matrix n n R`. -/
def ofBlocks (B : Fin L → Fin L → Matrix n n R) : Matrix (Fin L × n) (Fin L × n) R :=
  Matrix.of fun p q ↦ B p.1 q.1 p.2 q.2

/-- Definitional unfolding of `Matrix.ofBlocks`. -/
theorem ofBlocks_def (B : Fin L → Fin L → Matrix n n R) :
    ofBlocks B = Matrix.of fun p q ↦ B p.1 q.1 p.2 q.2 := by
  rfl

@[simp, grind =]
theorem ofBlocks_apply (B : Fin L → Fin L → Matrix n n R) (p q : Fin L × n) :
    ofBlocks B p q = B p.1 q.1 p.2 q.2 := by
  rfl

@[simp, grind =]
theorem prodBlock_ofBlocks (B : Fin L → Fin L → Matrix n n R) (i j : Fin L) :
    (ofBlocks B).prodBlock i j = B i j := by
  rfl

@[simp, grind =]
theorem ofBlocks_prodBlock (M : Matrix (Fin L × n) (Fin L × n) R) :
    ofBlocks M.prodBlock = M := by
  rfl

/-- Two `Fin L × n` block matrices are equal if all of their `n × n` blocks are equal. -/
theorem ext_prodBlock {A B : Matrix (Fin L × n) (Fin L × n) R}
    (h : ∀ i j : Fin L, A.prodBlock i j = B.prodBlock i j) : A = B :=
  prodBlock_ext_iff.mpr h

@[simp]
theorem prodBlock_one [DecidableEq n] [Zero R] [One R] (i j : Fin L) :
    (1 : Matrix (Fin L × n) (Fin L × n) R).prodBlock i j = if i = j then 1 else 0 := by
  ext a b
  obtain rfl | hij := eq_or_ne i j
  · simp [Matrix.one_apply]
  · simp [hij]

/-- Diagonal blocks of the identity block matrix equal the `n × n` identity matrix. -/
theorem prodBlock_one_self [DecidableEq n] [Zero R] [One R] (i : Fin L) :
    (1 : Matrix (Fin L × n) (Fin L × n) R).prodBlock i i = 1 := by
  simp

/-- Off-diagonal blocks of the identity block matrix vanish. -/
theorem prodBlock_one_of_ne [DecidableEq n] [Zero R] [One R] {i j : Fin L} (hij : i ≠ j) :
    (1 : Matrix (Fin L × n) (Fin L × n) R).prodBlock i j = 0 := by
  simp [hij]

/-- Block multiplication formula for `Fin L × n` matrices. -/
theorem prodBlock_mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (A B : Matrix (Fin L × n) (Fin L × n) R) (i j : Fin L) :
    (A * B).prodBlock i j = ∑ k : Fin L, A.prodBlock i k * B.prodBlock k j := by
  ext a b
  simp only [prodBlock_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

/-- Multiplication of assembled block matrices in terms of their block arrays. -/
theorem ofBlocks_mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (A B : Fin L → Fin L → Matrix n n R) :
    ofBlocks A * ofBlocks B = ofBlocks fun i j ↦ ∑ k : Fin L, A i k * B k j := by
  apply ext_prodBlock
  intro i j
  simp [prodBlock_mul]

end BlockOperations

/-! ### 2. Block lower bidiagonal matrices and determinant -/

section BlockLowerBidiagonal

variable {L : ℕ} {n : Type*} {R : Type*}

/-- Construct a `Fin L × n` block lower bidiagonal matrix with main diagonal blocks `D i` and
first subdiagonal blocks `S i` (placed at block position `(i, i - 1)` when `i.1 = j.1 + 1`). -/
def blockLowerBidiagonal [Zero R] (D S : Fin L → Matrix n n R) :
    Matrix (Fin L × n) (Fin L × n) R :=
  ofBlocks fun i j ↦ if i = j then D i else if i.val = j.val + 1 then S i else 0

/-- Predicate asserting that a `Fin L × n` block matrix vanishes outside the main block
diagonal (`i = j`) and first block subdiagonal (`i.1 = j.1 + 1`). -/
def IsBlockLowerBidiagonal [Zero R] (M : Matrix (Fin L × n) (Fin L × n) R) : Prop :=
  ∀ ⦃i j : Fin L⦄, i ≠ j → i.val ≠ j.val + 1 → M.prodBlock i j = 0

/-- Definitional unfolding of `Matrix.blockLowerBidiagonal`. -/
theorem blockLowerBidiagonal_def [Zero R] (D S : Fin L → Matrix n n R) :
    blockLowerBidiagonal D S =
      ofBlocks fun i j ↦ if i = j then D i else if i.val = j.val + 1 then S i else 0 := by
  rfl

/-- Definitional unfolding of `Matrix.IsBlockLowerBidiagonal`. -/
theorem isBlockLowerBidiagonal_def [Zero R] (M : Matrix (Fin L × n) (Fin L × n) R) :
    IsBlockLowerBidiagonal M ↔ ∀ ⦃i j : Fin L⦄, i ≠ j → i.val ≠ j.val + 1 → M.prodBlock i j = 0 :=
  Iff.rfl

/-- General block entry of `Matrix.blockLowerBidiagonal`. -/
theorem prodBlock_blockLowerBidiagonal [Zero R] (D S : Fin L → Matrix n n R) (i j : Fin L) :
    (blockLowerBidiagonal D S).prodBlock i j =
      if i = j then D i else if i.val = j.val + 1 then S i else 0 := by
  rfl

@[simp, grind =]
theorem prodBlock_blockLowerBidiagonal_self [Zero R] (D S : Fin L → Matrix n n R) (i : Fin L) :
    (blockLowerBidiagonal D S).prodBlock i i = D i := by
  simp [prodBlock_blockLowerBidiagonal]

@[simp, grind =]
theorem prodBlock_blockLowerBidiagonal_succ [Zero R] (D S : Fin L → Matrix n n R)
    (j : Fin L) (hj : j.val + 1 < L) :
    (blockLowerBidiagonal D S).prodBlock ⟨j.val + 1, hj⟩ j = S ⟨j.val + 1, hj⟩ := by
  have hne : (⟨j.val + 1, hj⟩ : Fin L) ≠ j := Fin.ne_of_gt (Nat.lt_succ_self j.val)
  simp [prodBlock_blockLowerBidiagonal, hne]

/-- First subdiagonal block of `Matrix.blockLowerBidiagonal` when `i.1 = j.1 + 1`. -/
theorem prodBlock_blockLowerBidiagonal_of_succ [Zero R] (D S : Fin L → Matrix n n R)
    {i j : Fin L} (hij : i.val = j.val + 1) :
    (blockLowerBidiagonal D S).prodBlock i j = S i := by
  have hne : i ≠ j := Fin.ne_of_gt (by omega)
  simp [prodBlock_blockLowerBidiagonal, hne, hij]

/-- Off-band blocks of `Matrix.blockLowerBidiagonal` vanish. -/
theorem prodBlock_blockLowerBidiagonal_of_ne [Zero R] (D S : Fin L → Matrix n n R)
    {i j : Fin L} (h₁ : i ≠ j) (h₂ : i.val ≠ j.val + 1) :
    (blockLowerBidiagonal D S).prodBlock i j = 0 := by
  simp [prodBlock_blockLowerBidiagonal, h₁, h₂]

@[simp]
theorem isBlockLowerBidiagonal_blockLowerBidiagonal [Zero R] (D S : Fin L → Matrix n n R) :
    IsBlockLowerBidiagonal (blockLowerBidiagonal D S) := by
  intro i j h₁ h₂
  exact prodBlock_blockLowerBidiagonal_of_ne D S h₁ h₂

/-- Every block lower bidiagonal matrix is reconstructed from its diagonal and first
subdiagonal blocks. -/
theorem eq_blockLowerBidiagonal_of_isBlockLowerBidiagonal [Zero R]
    {M : Matrix (Fin L × n) (Fin L × n) R} (hM : IsBlockLowerBidiagonal M) :
    M = blockLowerBidiagonal (fun i ↦ M.prodBlock i i)
      (fun i ↦ M.prodBlock i ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩) := by
  apply ext_prodBlock
  intro i j
  by_cases h₁ : i = j
  · subst h₁
    simp
  · by_cases h₂ : i.val = j.val + 1
    · have hj : (⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩ : Fin L) = j :=
        Fin.ext (by dsimp; omega)
      rw [prodBlock_blockLowerBidiagonal_of_succ _ _ h₂, hj]
    · rw [prodBlock_blockLowerBidiagonal_of_ne _ _ h₁ h₂, hM h₁ h₂]

/-- A matrix satisfies `IsBlockLowerBidiagonal` if and only if it equals
`blockLowerBidiagonal D S` for some block families `D` and `S`. -/
theorem isBlockLowerBidiagonal_iff [Zero R] (M : Matrix (Fin L × n) (Fin L × n) R) :
    IsBlockLowerBidiagonal M ↔ ∃ D S : Fin L → Matrix n n R, M = blockLowerBidiagonal D S := by
  refine ⟨fun hM ↦ ⟨_, _, eq_blockLowerBidiagonal_of_isBlockLowerBidiagonal hM⟩, ?_⟩
  rintro ⟨D, S, rfl⟩
  exact isBlockLowerBidiagonal_blockLowerBidiagonal D S

/-- Entrywise characterization of `Matrix.IsBlockLowerBidiagonal`. -/
theorem isBlockLowerBidiagonal_iff_apply [Zero R] (M : Matrix (Fin L × n) (Fin L × n) R) :
    IsBlockLowerBidiagonal M ↔
      ∀ ⦃i j : Fin L⦄, i ≠ j → i.val ≠ j.val + 1 → ∀ a b : n, M (i, a) (j, b) = 0 := by
  simp only [isBlockLowerBidiagonal_def, prodBlock_eq_zero_iff]

/-- Every block lower bidiagonal matrix is block triangular with respect to
`OrderDual.toDual ∘ Prod.fst`. -/
theorem blockTriangular_of_isBlockLowerBidiagonal [Zero R]
    {M : Matrix (Fin L × n) (Fin L × n) R} (hM : IsBlockLowerBidiagonal M) :
    M.BlockTriangular (OrderDual.toDual ∘ Prod.fst) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ hij
  have hij' : i < j := hij
  have hne : i ≠ j := Fin.ne_of_lt hij'
  have hsucc : i.val ≠ j.val + 1 := by omega
  exact (isBlockLowerBidiagonal_iff_apply M).mp hM hne hsucc a b

/-- Determinant of a block lower bidiagonal matrix as the product of its diagonal block
determinants. -/
theorem det_of_isBlockLowerBidiagonal [Fintype n] [DecidableEq n] [CommRing R]
    {M : Matrix (Fin L × n) (Fin L × n) R} (hM : IsBlockLowerBidiagonal M) :
    M.det = ∏ ℓ : Fin L, (M.prodBlock ℓ ℓ).det := by
  classical
  rw [(blockTriangular_of_isBlockLowerBidiagonal hM).det_fintype]
  refine Fintype.prod_equiv OrderDual.ofDual _ _ fun k ↦ ?_
  set ℓ : Fin L := OrderDual.ofDual k
  let e : n ≃ { p : Fin L × n // (OrderDual.toDual ∘ Prod.fst) p = k } :=
    { toFun := fun a ↦ ⟨(ℓ, a), rfl⟩
      invFun := fun p ↦ p.val.2
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ Subtype.ext (Prod.ext
        ((congrArg OrderDual.ofDual p.property).symm.trans (OrderDual.ofDual_toDual p.val.1)) rfl) }
  have hsub : (M.toSquareBlock (OrderDual.toDual ∘ Prod.fst) k).reindex e.symm e.symm =
      M.prodBlock ℓ ℓ := rfl
  rw [← hsub, Matrix.det_reindex_self]

@[simp]
theorem det_blockLowerBidiagonal [Fintype n] [DecidableEq n] [CommRing R]
    (D S : Fin L → Matrix n n R) :
    (blockLowerBidiagonal D S).det = ∏ ℓ : Fin L, (D ℓ).det := by
  rw [det_of_isBlockLowerBidiagonal (isBlockLowerBidiagonal_blockLowerBidiagonal D S)]
  simp only [prodBlock_blockLowerBidiagonal_self]

end BlockLowerBidiagonal

/-! ### 3. Descending block chains and explicit closed-form inverse -/

section BlockBidiagonalInverse

variable {L : ℕ} {n : Type*} {R : Type*} [Fintype n] [DecidableEq n] [Ring R]

omit [DecidableEq n] in
private theorem mul_neg_one_pow_smul (k : ℕ) (A B : Matrix n n R) :
    A * (((-1 : R) ^ k) • B) = ((-1 : R) ^ k) • (A * B) := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_one_pow, one_smul, one_smul]
  · rw [hk.neg_one_pow, neg_smul, one_smul, neg_smul, one_smul, Matrix.mul_neg]

/-- Descending non-commutative block product
`(Dinv i) * (S i * Dinv (i - 1)) * ... * (S (j + 1) * Dinv j)` for `j ≤ i < L`,
totalized to `0` outside the range `j ≤ i ∧ i < L`. -/
def blockBidiagChain (Dinv S : Fin L → Matrix n n R) (i j : ℕ) : Matrix n n R :=
  if h : j ≤ i ∧ i < L then
    Dinv ⟨i, h.2⟩ *
      (List.ofFn fun k : Fin (i - j) ↦
        S ⟨i - k, by omega⟩ * Dinv ⟨i - k - 1, by omega⟩).prod
  else 0

/-- Definitional unfolding of `Matrix.blockBidiagChain`. -/
theorem blockBidiagChain_def (Dinv S : Fin L → Matrix n n R) (i j : ℕ) :
    blockBidiagChain Dinv S i j =
      if h : j ≤ i ∧ i < L then
        Dinv ⟨i, h.2⟩ *
          (List.ofFn fun k : Fin (i - j) ↦
            S ⟨i - k, by omega⟩ * Dinv ⟨i - k - 1, by omega⟩).prod
      else 0 := by
  rfl

/-- List-product representation of `Matrix.blockBidiagChain` in range `j ≤ i < L`. -/
theorem blockBidiagChain_eq_mul_listProd (Dinv S : Fin L → Matrix n n R)
    {i j : ℕ} (hji : j ≤ i) (hi : i < L) :
    blockBidiagChain Dinv S i j =
      Dinv ⟨i, hi⟩ *
        (List.ofFn fun k : Fin (i - j) ↦
          S ⟨i - k, by omega⟩ * Dinv ⟨i - k - 1, by omega⟩).prod :=
  dite_eq_left ⟨hji, hi⟩

/-- Out-of-range vanishing of `Matrix.blockBidiagChain` when `i < j`. -/
theorem blockBidiagChain_of_lt (Dinv S : Fin L → Matrix n n R) {i j : ℕ} (hij : i < j) :
    blockBidiagChain Dinv S i j = 0 :=
  dite_eq_right (by omega)

/-- Out-of-range vanishing of `Matrix.blockBidiagChain` when `L ≤ i`. -/
theorem blockBidiagChain_of_le (Dinv S : Fin L → Matrix n n R) {i j : ℕ} (hi : L ≤ i) :
    blockBidiagChain Dinv S i j = 0 :=
  dite_eq_right (by omega)

@[simp]
theorem blockBidiagChain_self (Dinv S : Fin L → Matrix n n R) (i : Fin L) :
    blockBidiagChain Dinv S i.val i.val = Dinv i := by
  rw [blockBidiagChain_eq_mul_listProd Dinv S le_rfl i.isLt,
    List.ofFn_congr (Nat.sub_self i.val), List.ofFn_zero, List.prod_nil, mul_one]

/-- Natural-number-indexed base case `blockBidiagChain Dinv S i i = Dinv ⟨i, hi⟩`. -/
theorem blockBidiagChain_self_nat (Dinv S : Fin L → Matrix n n R) {i : ℕ} (hi : i < L) :
    blockBidiagChain Dinv S i i = Dinv ⟨i, hi⟩ :=
  blockBidiagChain_self Dinv S ⟨i, hi⟩

omit [DecidableEq n] in
private theorem blockBidiagChain_list_congr (Dinv S : Fin L → Matrix n n R)
    {i j : ℕ} (hji : j ≤ i) (hi : i + 1 < L) :
    (List.ofFn fun k : Fin ((i + 1) - j) ↦
        S ⟨(i + 1) - k, by omega⟩ * Dinv ⟨(i + 1) - k - 1, by omega⟩) =
      List.ofFn fun k : Fin ((i - j) + 1) ↦
        S ⟨i + 1 - k, by omega⟩ * Dinv ⟨i + 1 - k - 1, by omega⟩ := by
  rw [List.ofFn_congr (show (i + 1) - j = (i - j) + 1 by omega)]
  rfl

/-- Left-peeling recurrence for `Matrix.blockBidiagChain`:
for `j ≤ i` and `i + 1 < L`,
`blockBidiagChain Dinv S (i + 1) j = Dinv (i + 1) * S (i + 1) * blockBidiagChain Dinv S i j`. -/
theorem blockBidiagChain_succ (Dinv S : Fin L → Matrix n n R)
    {i j : ℕ} (hji : j ≤ i) (hi : i + 1 < L) :
    blockBidiagChain Dinv S (i + 1) j =
      Dinv ⟨i + 1, hi⟩ * S ⟨i + 1, hi⟩ * blockBidiagChain Dinv S i j := by
  have hi0 : i < L := Nat.lt_of_succ_lt hi
  rw [blockBidiagChain_eq_mul_listProd Dinv S (Nat.le_succ_of_le hji) hi,
    blockBidiagChain_eq_mul_listProd Dinv S hji hi0,
    blockBidiagChain_list_congr Dinv S hji hi, List.ofFn_succ, List.prod_cons]
  have htail :
      (List.ofFn fun k : Fin (i - j) ↦
          S ⟨i + 1 - k.succ, by omega⟩ * Dinv ⟨i + 1 - k.succ - 1, by omega⟩) =
        List.ofFn fun k : Fin (i - j) ↦
          S ⟨i - k, by omega⟩ * Dinv ⟨i - k - 1, by omega⟩ := by
    congr 1
    funext k
    simp only [Fin.val_succ, Nat.succ_sub_succ]
  rw [htail]
  simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, Matrix.mul_assoc]

/-- Right-peeling recurrence for `Matrix.blockBidiagChain`: for `j ≤ i` and `i + 1 < L`,
`blockBidiagChain Dinv S (i + 1) j =
  blockBidiagChain Dinv S (i + 1) (j + 1) * S (j + 1) * Dinv j`. -/
theorem blockBidiagChain_succ_right (Dinv S : Fin L → Matrix n n R)
    {i j : ℕ} (hji : j ≤ i) (hi : i + 1 < L) :
    blockBidiagChain Dinv S (i + 1) j =
      blockBidiagChain Dinv S (i + 1) (j + 1) *
        S ⟨j + 1, by omega⟩ * Dinv ⟨j, by omega⟩ := by
  rw [blockBidiagChain_eq_mul_listProd Dinv S (Nat.le_succ_of_le hji) hi,
    blockBidiagChain_eq_mul_listProd Dinv S (Nat.succ_le_succ hji) hi,
    blockBidiagChain_list_congr Dinv S hji hi, List.ofFn_succ', List.concat_eq_append,
    List.prod_append, List.prod_singleton]
  have hinit :
      (List.ofFn fun k : Fin (i - j) ↦
          S ⟨i + 1 - k.castSucc, by omega⟩ * Dinv ⟨i + 1 - k.castSucc - 1, by omega⟩) =
        List.ofFn fun k : Fin ((i + 1) - (j + 1)) ↦
          S ⟨(i + 1) - k, by omega⟩ * Dinv ⟨(i + 1) - k - 1, by omega⟩ := by
    rw [List.ofFn_congr (show i - j = (i + 1) - (j + 1) by omega)]
    rfl
  have hlast :
      S ⟨i + 1 - (Fin.last (i - j) : ℕ), by omega⟩ *
          Dinv ⟨i + 1 - (Fin.last (i - j) : ℕ) - 1, by omega⟩ =
        S ⟨j + 1, by omega⟩ * Dinv ⟨j, by omega⟩ := by
    congr 1
    · exact congrArg S (Fin.ext (by simp only [Fin.val_last]; omega))
    · exact congrArg Dinv (Fin.ext (by simp only [Fin.val_last]; omega))
  rw [hinit, hlast]
  simp only [Matrix.mul_assoc]

/-- Explicit block lower triangular inverse candidate for a block lower bidiagonal matrix, with
`(i, j)` block `(-1)^(i - j) • blockBidiagChain Dinv S i j` for `j ≤ i` and `0` for `i < j`. -/
def blockLowerBidiagonalInv (Dinv S : Fin L → Matrix n n R) :
    Matrix (Fin L × n) (Fin L × n) R :=
  ofBlocks fun i j ↦
    if j ≤ i then (-1 : R) ^ (i.val - j.val) • blockBidiagChain Dinv S i.val j.val else 0

/-- Definitional unfolding of `Matrix.blockLowerBidiagonalInv`. -/
theorem blockLowerBidiagonalInv_def (Dinv S : Fin L → Matrix n n R) :
    blockLowerBidiagonalInv Dinv S =
      ofBlocks fun i j ↦
        if j ≤ i then (-1 : R) ^ (i.val - j.val) • blockBidiagChain Dinv S i.val j.val else 0 := by
  rfl

/-- General block entry of `Matrix.blockLowerBidiagonalInv`. -/
theorem prodBlock_blockLowerBidiagonalInv (Dinv S : Fin L → Matrix n n R) (i j : Fin L) :
    (blockLowerBidiagonalInv Dinv S).prodBlock i j =
      if j ≤ i then (-1 : R) ^ (i.val - j.val) • blockBidiagChain Dinv S i.val j.val else 0 := by
  rfl

@[simp]
theorem prodBlock_blockLowerBidiagonalInv_self (Dinv S : Fin L → Matrix n n R) (i : Fin L) :
    (blockLowerBidiagonalInv Dinv S).prodBlock i i = Dinv i := by
  simp [prodBlock_blockLowerBidiagonalInv]

/-- Lower-triangular block of `Matrix.blockLowerBidiagonalInv` when `j ≤ i`. -/
theorem prodBlock_blockLowerBidiagonalInv_of_le (Dinv S : Fin L → Matrix n n R)
    {i j : Fin L} (hji : j ≤ i) :
    (blockLowerBidiagonalInv Dinv S).prodBlock i j =
      (-1 : R) ^ (i.val - j.val) • blockBidiagChain Dinv S i.val j.val := by
  simp [prodBlock_blockLowerBidiagonalInv, hji]

/-- Strictly upper-triangular blocks of `Matrix.blockLowerBidiagonalInv` vanish. -/
theorem prodBlock_blockLowerBidiagonalInv_of_lt (Dinv S : Fin L → Matrix n n R)
    {i j : Fin L} (hij : i < j) :
    (blockLowerBidiagonalInv Dinv S).prodBlock i j = 0 := by
  have hnot : ¬ j ≤ i := not_le_of_gt hij
  simp [prodBlock_blockLowerBidiagonalInv, hnot]

omit [DecidableEq n] in
private theorem prodBlock_blockLowerBidiagonal_mul_zero
    (D S : Fin L → Matrix n n R) (B : Matrix (Fin L × n) (Fin L × n) R)
    {i j : Fin L} (hi : i.val = 0) :
    (blockLowerBidiagonal D S * B).prodBlock i j = D i * B.prodBlock i j := by
  rw [prodBlock_mul, Finset.sum_eq_single i]
  · rw [prodBlock_blockLowerBidiagonal_self]
  · intro k _ hki
    rw [prodBlock_blockLowerBidiagonal_of_ne D S hki.symm (by omega), zero_mul]
  · intro hi_mem
    exact False.elim (hi_mem (Finset.mem_univ i))

omit [DecidableEq n] in
private theorem prodBlock_blockLowerBidiagonal_mul_succ
    (D S : Fin L → Matrix n n R) (B : Matrix (Fin L × n) (Fin L × n) R)
    {i j : Fin L} {m : ℕ} (hi : i.val = m + 1) :
    (blockLowerBidiagonal D S * B).prodBlock i j =
      D i * B.prodBlock i j + S i * B.prodBlock ⟨m, by omega⟩ j := by
  let iPrev : Fin L := ⟨m, by omega⟩
  have hne : i ≠ iPrev := Fin.ne_of_gt (Fin.lt_def.mpr (by simp [iPrev, hi]))
  rw [prodBlock_mul, ← Finset.sum_subset (Finset.subset_univ {i, iPrev})]
  · rw [Finset.sum_pair hne, prodBlock_blockLowerBidiagonal_self,
      prodBlock_blockLowerBidiagonal_of_succ D S (by simp [iPrev, hi])]
  · intro k _ hk_not
    have hki : k ≠ i := fun h ↦ hk_not (by simp [h])
    have hkp : k ≠ iPrev := fun h ↦ hk_not (by simp [h])
    have hsucc : i.val ≠ k.val + 1 := fun h ↦ hkp (Fin.ext (by simp [iPrev]; omega))
    rw [prodBlock_blockLowerBidiagonal_of_ne D S hki.symm hsucc, zero_mul]

omit [DecidableEq n] in
private theorem prodBlock_mul_blockLowerBidiagonal_lt
    (A : Matrix (Fin L × n) (Fin L × n) R) (D S : Fin L → Matrix n n R)
    {i j : Fin L} (hj : j.val + 1 < L) :
    (A * blockLowerBidiagonal D S).prodBlock i j =
      A.prodBlock i j * D j + A.prodBlock i ⟨j.val + 1, hj⟩ * S ⟨j.val + 1, hj⟩ := by
  let jNext : Fin L := ⟨j.val + 1, hj⟩
  have hne : j ≠ jNext := Fin.ne_of_lt (Fin.lt_def.mpr (Nat.lt_succ_self j.val))
  rw [prodBlock_mul, ← Finset.sum_subset (Finset.subset_univ {j, jNext})]
  · rw [Finset.sum_pair hne, prodBlock_blockLowerBidiagonal_self,
      prodBlock_blockLowerBidiagonal_succ]
  · intro k _ hk_not
    have hkj : k ≠ j := fun h ↦ hk_not (by simp [h])
    have hkn : k ≠ jNext := fun h ↦ hk_not (by simp [h])
    have hsucc : k.val ≠ j.val + 1 := fun h ↦ hkn (Fin.ext h)
    rw [prodBlock_blockLowerBidiagonal_of_ne D S hkj hsucc, mul_zero]

omit [DecidableEq n] in
private theorem prodBlock_mul_blockLowerBidiagonal_last
    (A : Matrix (Fin L × n) (Fin L × n) R) (D S : Fin L → Matrix n n R)
    {i j : Fin L} (hj : ¬ j.val + 1 < L) :
    (A * blockLowerBidiagonal D S).prodBlock i j = A.prodBlock i j * D j := by
  rw [prodBlock_mul, Finset.sum_eq_single j]
  · rw [prodBlock_blockLowerBidiagonal_self]
  · intro k _ hkj
    rw [prodBlock_blockLowerBidiagonal_of_ne D S hkj (by omega), mul_zero]
  · intro hj_mem
    exact False.elim (hj_mem (Finset.mem_univ j))

/-- Right inverse identity for block lower bidiagonal matrices over any unital ring:
`blockLowerBidiagonal D S * blockLowerBidiagonalInv Dinv S = 1`
whenever `∀ ℓ, D ℓ * Dinv ℓ = 1`. -/
theorem blockLowerBidiagonal_mul_blockLowerBidiagonalInv
    (D Dinv S : Fin L → Matrix n n R) (hD : ∀ ℓ, D ℓ * Dinv ℓ = 1) :
    blockLowerBidiagonal D S * blockLowerBidiagonalInv Dinv S = 1 := by
  apply ext_prodBlock
  intro i j
  rcases hci : i.val with _ | m
  · -- Row `i = 0`: only the diagonal block `D 0` contributes.
    rw [prodBlock_blockLowerBidiagonal_mul_zero D S _ hci]
    obtain rfl | hij := eq_or_ne i j
    · rw [prodBlock_blockLowerBidiagonalInv_self, hD i, prodBlock_one_self]
    · have hij_lt : i < j := Fin.lt_def.mpr (by omega)
      rw [prodBlock_blockLowerBidiagonalInv_of_lt Dinv S hij_lt, mul_zero,
        prodBlock_one_of_ne hij]
  · -- Row `i = m + 1`: diagonal `D i` and subdiagonal `S i` contribute.
    rw [prodBlock_blockLowerBidiagonal_mul_succ D S _ hci]
    let iPrev : Fin L := ⟨m, by omega⟩
    rcases lt_trichotomy j.val (m + 1) with hlt | heq | hgt
    · -- Strictly lower-triangular block `j ≤ m < i`: left-peeling cancels the two terms.
      have hj_le_m : j ≤ iPrev := Fin.le_def.mpr (by simp [iPrev]; omega)
      have hj_le_i : j ≤ i := Fin.le_def.mpr (by omega)
      have hne_ij : i ≠ j := Fin.ne_of_gt (Fin.lt_def.mpr (by omega))
      rw [prodBlock_blockLowerBidiagonalInv_of_le Dinv S hj_le_i,
        prodBlock_blockLowerBidiagonalInv_of_le Dinv S hj_le_m]
      have hsub1 : i.val - j.val = (m - j.val) + 1 := by omega
      have hsub2 : iPrev.val - j.val = m - j.val := rfl
      have hchain :
          blockBidiagChain Dinv S i.val j.val =
            Dinv i * S i * blockBidiagChain Dinv S m j.val := by
        have hmL : m + 1 < L := hci ▸ i.isLt
        have hi_eq : (⟨m + 1, hmL⟩ : Fin L) = i := Fin.ext hci.symm
        simpa [hci, hi_eq, iPrev] using blockBidiagChain_succ Dinv S hj_le_m hmL
      rw [hsub1, hsub2, mul_neg_one_pow_smul, mul_neg_one_pow_smul, pow_succ, mul_neg_one,
        neg_smul, hchain, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hD i, one_mul]
      change -((-1 : R) ^ (m - j.val) • (S i * blockBidiagChain Dinv S m j.val)) +
          (-1 : R) ^ (m - j.val) • (S i * blockBidiagChain Dinv S m j.val) = _
      rw [neg_add_cancel, prodBlock_one_of_ne hne_ij]
    · -- Diagonal block `j = i`: the subdiagonal factor hits a zero upper-triangular block.
      have hij_eq : i = j := Fin.ext (by omega)
      subst hij_eq
      have hiprev_lt : iPrev < i := Fin.lt_def.mpr (by simp [iPrev, hci])
      rw [prodBlock_blockLowerBidiagonalInv_self,
        prodBlock_blockLowerBidiagonalInv_of_lt Dinv S hiprev_lt, mul_zero, add_zero, hD i,
        prodBlock_one_self]
    · -- Strictly upper-triangular block `i < j`: both factors vanish.
      have hij_lt : i < j := Fin.lt_def.mpr (by omega)
      have hiprev_lt : iPrev < j := Fin.lt_def.mpr (by simp [iPrev]; omega)
      rw [prodBlock_blockLowerBidiagonalInv_of_lt Dinv S hij_lt,
        prodBlock_blockLowerBidiagonalInv_of_lt Dinv S hiprev_lt, mul_zero, mul_zero, add_zero,
        prodBlock_one_of_ne (Fin.ne_of_lt hij_lt)]

/-- Left inverse identity for block lower bidiagonal matrices over any unital ring:
`blockLowerBidiagonalInv Dinv S * blockLowerBidiagonal D S = 1`
whenever `∀ ℓ, Dinv ℓ * D ℓ = 1`. -/
theorem blockLowerBidiagonalInv_mul_blockLowerBidiagonal
    (D Dinv S : Fin L → Matrix n n R) (hD : ∀ ℓ, Dinv ℓ * D ℓ = 1) :
    blockLowerBidiagonalInv Dinv S * blockLowerBidiagonal D S = 1 := by
  apply ext_prodBlock
  intro i j
  by_cases hjSucc : j.val + 1 < L
  · -- Non-final column `j + 1 < L`: diagonal `D j` and subdiagonal `S (j + 1)` contribute.
    rw [prodBlock_mul_blockLowerBidiagonal_lt _ D S hjSucc]
    let jNext : Fin L := ⟨j.val + 1, hjSucc⟩
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · -- Strictly upper-triangular block `i < j`: both factors vanish.
      have hij_lt : i < j := Fin.lt_def.mpr hlt
      have hijn_lt : i < jNext := Fin.lt_def.mpr (by simp [jNext]; omega)
      rw [prodBlock_blockLowerBidiagonalInv_of_lt Dinv S hij_lt,
        prodBlock_blockLowerBidiagonalInv_of_lt Dinv S hijn_lt, zero_mul, zero_mul, add_zero,
        prodBlock_one_of_ne (Fin.ne_of_lt hij_lt)]
    · -- Diagonal block `i = j`: the subdiagonal term hits a zero upper-triangular block.
      have hij_eq : i = j := Fin.ext heq
      subst hij_eq
      have hijn_lt : i < jNext := Fin.lt_def.mpr (by simp [jNext])
      rw [prodBlock_blockLowerBidiagonalInv_self,
        prodBlock_blockLowerBidiagonalInv_of_lt Dinv S hijn_lt, zero_mul, add_zero, hD i,
        prodBlock_one_self]
    · -- Strictly lower-triangular block `j < i`: right-peeling cancels the two terms.
      obtain ⟨m, hm⟩ : ∃ m : ℕ, i.val = m + 1 := ⟨i.val - 1, by omega⟩
      have hj_le_m : j.val ≤ m := by omega
      have hj_le_i : j ≤ i := Fin.le_def.mpr (le_of_lt hgt)
      have hjn_le_i : jNext ≤ i := Fin.le_def.mpr (by simp [jNext]; omega)
      have hne_ij : i ≠ j := Fin.ne_of_gt (Fin.lt_def.mpr hgt)
      rw [prodBlock_blockLowerBidiagonalInv_of_le Dinv S hj_le_i,
        prodBlock_blockLowerBidiagonalInv_of_le Dinv S hjn_le_i]
      have hsub1 : i.val - j.val = (m - j.val) + 1 := by omega
      have hsub2 : i.val - jNext.val = m - j.val := by simp [jNext]; omega
      have hchain :
          blockBidiagChain Dinv S i.val j.val =
            blockBidiagChain Dinv S i.val jNext.val * S jNext * Dinv j := by
        have h1 : (⟨j.val + 1, hjSucc⟩ : Fin L) = jNext := rfl
        have h2 : (⟨j.val, by omega⟩ : Fin L) = j := Fin.ext rfl
        simpa [hm, jNext, h1, h2] using
          blockBidiagChain_succ_right Dinv S hj_le_m (by omega)
      rw [hsub1, hsub2, Matrix.smul_mul, Matrix.smul_mul, pow_succ, mul_neg_one, neg_smul,
        hchain, Matrix.mul_assoc, Matrix.mul_assoc, hD j, mul_one, neg_add_cancel,
        prodBlock_one_of_ne hne_ij]
  · -- Final column `j = L - 1`: only the diagonal block `D j` contributes.
    rw [prodBlock_mul_blockLowerBidiagonal_last _ D S hjSucc]
    obtain rfl | hij := eq_or_ne i j
    · rw [prodBlock_blockLowerBidiagonalInv_self, hD i, prodBlock_one_self]
    · have hij_lt : i < j := Fin.lt_def.mpr (by omega)
      rw [prodBlock_blockLowerBidiagonalInv_of_lt Dinv S hij_lt, zero_mul,
        prodBlock_one_of_ne hij]

/-- A block lower bidiagonal matrix over any associative unital ring is a unit whenever every
diagonal block `D ℓ` is a unit. -/
theorem isUnit_blockLowerBidiagonal_of_isUnit
    (D S : Fin L → Matrix n n R) (hD : ∀ ℓ, IsUnit (D ℓ)) :
    IsUnit (blockLowerBidiagonal D S) := by
  let Dinv : Fin L → Matrix n n R := fun ℓ ↦ ((hD ℓ).unit⁻¹ : (Matrix n n R)ˣ)
  have hmul : ∀ ℓ, D ℓ * Dinv ℓ = 1 := fun ℓ ↦ by simp [Dinv]
  have hinv_mul : ∀ ℓ, Dinv ℓ * D ℓ = 1 := fun ℓ ↦ by simp [Dinv]
  refine ⟨⟨blockLowerBidiagonal D S, blockLowerBidiagonalInv Dinv S,
    blockLowerBidiagonal_mul_blockLowerBidiagonalInv D Dinv S hmul,
    blockLowerBidiagonalInv_mul_blockLowerBidiagonal D Dinv S hinv_mul⟩, rfl⟩

end BlockBidiagonalInverse

section BlockBidiagonalCommInverse

variable {L : ℕ} {n : Type*} {R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Over a commutative ring, a block lower bidiagonal matrix is a unit if and only if every
diagonal block is a unit. -/
theorem isUnit_blockLowerBidiagonal_iff (D S : Fin L → Matrix n n R) :
    IsUnit (blockLowerBidiagonal D S) ↔ ∀ ℓ : Fin L, IsUnit (D ℓ) := by
  simp [Matrix.isUnit_iff_isUnit_det, det_blockLowerBidiagonal, IsUnit.prod_iff]

/-- Closed-form matrix inverse of an invertible block lower bidiagonal matrix over a commutative
ring. -/
theorem inv_blockLowerBidiagonal (D S : Fin L → Matrix n n R) (hD : ∀ ℓ, IsUnit (D ℓ)) :
    (blockLowerBidiagonal D S)⁻¹ = blockLowerBidiagonalInv (fun ℓ ↦ (D ℓ)⁻¹) S := by
  refine Matrix.inv_eq_right_inv
    (blockLowerBidiagonal_mul_blockLowerBidiagonalInv D (fun ℓ ↦ (D ℓ)⁻¹) S fun ℓ ↦ ?_)
  exact Matrix.mul_nonsing_inv (D ℓ) ((Matrix.isUnit_iff_isUnit_det _).mp (hD ℓ))

/-- Closed-form bottom-left block `(Fin.last m, 0)` of `(blockLowerBidiagonal D S)⁻¹` for
`L = m + 1` in terms of `Matrix.blockBidiagChain`. -/
theorem prodBlock_inv_blockLowerBidiagonal_last_zero {m : ℕ}
    (D S : Fin (m + 1) → Matrix n n R) (hD : ∀ ℓ, IsUnit (D ℓ)) :
    ((blockLowerBidiagonal D S)⁻¹).prodBlock (Fin.last m) 0 =
      (-1 : R) ^ m • blockBidiagChain (fun ℓ ↦ (D ℓ)⁻¹) S m 0 := by
  rw [inv_blockLowerBidiagonal D S hD,
    prodBlock_blockLowerBidiagonalInv_of_le _ _ (Fin.zero_le (Fin.last m))]
  simp only [Fin.val_last, Fin.val_zero, Nat.sub_zero]

/-- Closed-form bottom-left block `(Fin.last m, 0)` of `(blockLowerBidiagonal D S)⁻¹` for
`L = m + 1` expressed explicitly as a descending `List.prod` of matrix factors. -/
theorem prodBlock_inv_blockLowerBidiagonal_last_zero_eq_listProd {m : ℕ}
    (D S : Fin (m + 1) → Matrix n n R) (hD : ∀ ℓ, IsUnit (D ℓ)) :
    ((blockLowerBidiagonal D S)⁻¹).prodBlock (Fin.last m) 0 =
      (-1 : R) ^ m •
        ((D (Fin.last m))⁻¹ *
          (List.ofFn fun k : Fin m ↦
            S ⟨m - k, by omega⟩ * (D ⟨m - k - 1, by omega⟩)⁻¹).prod) := by
  rw [prodBlock_inv_blockLowerBidiagonal_last_zero D S hD,
    blockBidiagChain_eq_mul_listProd _ _ (Nat.zero_le m) (Nat.lt_succ_self m),
    List.ofFn_congr (Nat.sub_zero m)]
  rfl

/-- Determinant of the bottom-left block `(Fin.last m, 0)` of `(blockLowerBidiagonal D S)⁻¹`
for `L = m + 1` as a `Finset.prod` over `Fin m`. -/
theorem det_prodBlock_inv_blockLowerBidiagonal_last_zero {m : ℕ}
    (D S : Fin (m + 1) → Matrix n n R) (hD : ∀ ℓ, IsUnit (D ℓ)) :
    (((blockLowerBidiagonal D S)⁻¹).prodBlock (Fin.last m) 0).det =
      ((-1 : R) ^ m) ^ Fintype.card n * ((D (Fin.last m))⁻¹).det *
        ∏ k : Fin m, (S ⟨m - k, by omega⟩).det * ((D ⟨m - k - 1, by omega⟩)⁻¹).det := by
  rw [prodBlock_inv_blockLowerBidiagonal_last_zero_eq_listProd D S hD, Matrix.det_smul,
    Matrix.det_mul, ← Matrix.coe_detMonoidHom, map_list_prod, List.map_ofFn, List.prod_ofFn]
  simp only [Function.comp_def, Matrix.coe_detMonoidHom, Matrix.det_mul]
  ring

end BlockBidiagonalCommInverse

/-! ### 4. Nontrivial concrete witnesses and sharpness -/

namespace BlockBidiagonal

private def mat2 (a b c d : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => a
    | ⟨0, _⟩, ⟨1, _⟩ => b
    | ⟨1, _⟩, ⟨0, _⟩ => c
    | ⟨1, _⟩, ⟨1, _⟩ => d

/-- Diagonal blocks `D : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ` for the concrete `3 × 3` witness. -/
def witnessDiag : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ
  | ⟨0, _⟩ => mat2 2 1 1 1
  | ⟨1, _⟩ => mat2 3 1 2 1
  | ⟨2, _⟩ => mat2 1 2 1 3

/-- Exact inverses `Dinv : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ` of `witnessDiag`. -/
def witnessDiagInv : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ
  | ⟨0, _⟩ => mat2 1 (-1) (-1) 2
  | ⟨1, _⟩ => mat2 1 (-1) (-2) 3
  | ⟨2, _⟩ => mat2 3 (-2) (-1) 1

/-- First subdiagonal blocks `S : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ` for the concrete witness. -/
def witnessSubdiag : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => mat2 1 2 0 1
  | ⟨2, _⟩ => mat2 1 0 3 1

/-- Singular variant of `witnessDiag` with rank-1 middle diagonal block (determinant `0`). -/
def witnessSingularDiag : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ
  | ⟨0, _⟩ => mat2 2 1 1 1
  | ⟨1, _⟩ => mat2 1 2 2 4
  | ⟨2, _⟩ => mat2 1 2 1 3

private theorem witnessDiag_mul_inv (ℓ : Fin 3) :
    witnessDiag ℓ * witnessDiagInv ℓ = 1 := by
  fin_cases ℓ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [witnessDiag, witnessDiagInv, mat2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private theorem witnessDiag_isUnit (ℓ : Fin 3) : IsUnit (witnessDiag ℓ) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  fin_cases ℓ <;> simp [witnessDiag, mat2, Matrix.det_fin_two] <;> norm_num

private theorem witnessDiag_inv (ℓ : Fin 3) : (witnessDiag ℓ)⁻¹ = witnessDiagInv ℓ :=
  Matrix.inv_eq_right_inv (witnessDiag_mul_inv ℓ)

private theorem ne_of_apply_zero_zero_ne {A B : Matrix (Fin 2) (Fin 2) ℚ} (h : A 0 0 ≠ B 0 0) :
    A ≠ B :=
  fun hEq ↦ h (congr_fun (congr_fun hEq 0) 0)

/-- Verification of `blockLowerBidiagonal D S * blockLowerBidiagonalInv Dinv S = 1` on the
concrete `L = 3, n = 2` non-commutative witness over `ℚ`. -/
theorem witness_mul_inv :
    blockLowerBidiagonal witnessDiag witnessSubdiag *
      blockLowerBidiagonalInv witnessDiagInv witnessSubdiag = 1 :=
  blockLowerBidiagonal_mul_blockLowerBidiagonalInv
    witnessDiag witnessDiagInv witnessSubdiag witnessDiag_mul_inv

/-- Exact bottom-left `(2, 0)` block `[[2, -3], [-1, 2]]` of the inverse of the concrete
`L = 3, n = 2` block lower bidiagonal matrix over `ℚ`. -/
theorem witness_last_zero_block :
    ((blockLowerBidiagonal witnessDiag witnessSubdiag)⁻¹).prodBlock (Fin.last 2) 0 =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (2 : ℚ) else -3)
        else (if j = 0 then -1 else 2) := by
  rw [prodBlock_inv_blockLowerBidiagonal_last_zero_eq_listProd
    witnessDiag witnessSubdiag witnessDiag_isUnit,
    List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
    List.prod_nil, mul_one]
  simp only [Fin.val_zero, Fin.val_succ, Nat.sub_zero, Nat.reduceSub, witnessDiag_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessDiagInv, witnessSubdiag, mat2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Non-commutativity of the off-diagonal factors in the concrete `L = 3, n = 2` witness:
neither `S 1` with `Dinv 0`, nor `S 2` with `Dinv 1`, nor `(S 2 * Dinv 1)` with `(S 1 * Dinv 0)`
commutes, and the descending product differs from the ascending order. -/
theorem witness_offDiag_noncomm :
    witnessSubdiag 1 * witnessDiagInv 0 ≠ witnessDiagInv 0 * witnessSubdiag 1 ∧
      witnessSubdiag 2 * witnessDiagInv 1 ≠ witnessDiagInv 1 * witnessSubdiag 2 ∧
      (witnessSubdiag 2 * witnessDiagInv 1) * (witnessSubdiag 1 * witnessDiagInv 0) ≠
        (witnessSubdiag 1 * witnessDiagInv 0) * (witnessSubdiag 2 * witnessDiagInv 1) ∧
      blockBidiagChain witnessDiagInv witnessSubdiag 2 0 ≠
        witnessDiagInv 0 * witnessSubdiag 1 * witnessDiagInv 1 *
          witnessSubdiag 2 * witnessDiagInv 2 := by
  refine ⟨ne_of_apply_zero_zero_ne ?_, ne_of_apply_zero_zero_ne ?_,
    ne_of_apply_zero_zero_ne ?_, ne_of_apply_zero_zero_ne ?_⟩
  · simp [witnessSubdiag, witnessDiagInv, mat2, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [witnessSubdiag, witnessDiagInv, mat2, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [witnessSubdiag, witnessDiagInv, mat2, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  · rw [blockBidiagChain_eq_mul_listProd witnessDiagInv witnessSubdiag (Nat.zero_le 2) (by omega),
      List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
      List.prod_nil, mul_one]
    simp [witnessSubdiag, witnessDiagInv, mat2, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num

/-- Sharpness of invertibility: when one diagonal block is singular (`witnessSingularDiag 1`),
`blockLowerBidiagonal witnessSingularDiag witnessSubdiag` has determinant `0` and is not a unit. -/
theorem witness_singular_not_isUnit :
    ¬ IsUnit (blockLowerBidiagonal witnessSingularDiag witnessSubdiag) := by
  rw [isUnit_blockLowerBidiagonal_iff]
  push Not
  refine ⟨1, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : (witnessSingularDiag 1).det = 0 := by
    simp [witnessSingularDiag, mat2, Matrix.det_fin_two]
    norm_num
  simp [hdet]

end BlockBidiagonal

end Matrix
