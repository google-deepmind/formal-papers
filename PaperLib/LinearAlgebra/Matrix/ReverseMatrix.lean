/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.Centrosymmetric

import Mathlib.Tactic.FinCases

/-!
# Reverse Matrices, Rectangular Centrosymmetry, and Two-Block Diagonal Criteria

This module extends `PaperLib.LinearAlgebra.Matrix.Centrosymmetric` with entry reversal
`Matrix.rectReverse`, the mutual reverse relation `Matrix.IsReverse` (`A.rectReverse = B`),
elementary row/column-swap factorizations and determinant invariance, rectangular and skew
centrosymmetry (`Matrix.IsRectCentrosymmetric`, `Matrix.IsSkewCentrosymmetric`), vector parity
(`Matrix.IsRevSymmVec`, `Matrix.IsRevSkewSymmVec`), square centrosymmetric subring/subalgebra,
cancellation, and congruence laws on `Matrix.IsCentrosymmetric`, and `2 × 2` block-diagonal
centrosymmetry criteria (`Matrix.twoBlockDiag`, `Matrix.twoBlockDiagMul`).

## Main declarations

* `Matrix.rectReverse`, `Matrix.rectReverse_def`, `Matrix.rectReverse_apply`,
  `Matrix.rectReverse_rectReverse`, `Matrix.rectReverse_eq_reversal_mul_mul_reversal`,
  `Matrix.rectReverse_transpose_eq_antitranspose`: rectangular and square entry-reversal involution
  and its bridges to `PaperLib.Matrix.reversal` and `Matrix.antitranspose`.
* `Matrix.IsReverse`, `Matrix.isReverse_def`, `Matrix.IsReverse.symm`, `Matrix.isReverse_comm`,
  `Matrix.IsReverse.mul`, `Matrix.IsReverse.mul_transpose`, `Matrix.IsReverse.transpose_mul`,
  `Matrix.IsReverse.adjugate`, `Matrix.IsReverse.inv`: mutual reverse relation and its algebraic
  calculus.
* `Matrix.RowColSwap`, `Matrix.finRevSwapPermList`, `Matrix.revPerm_eq_prod_swaps`,
  `Matrix.sign_revPerm`, `Matrix.det_reversal_eq_neg_one_pow`, `Matrix.det_rectReverse`,
  `Matrix.rectReverse_submatrix_succAbove`: disjoint-transposition factorization of `Fin.revPerm`,
  explicit `2 * (n / 2)` row/column swap sequence transforming `A` into `A.rectReverse`,
  determinant invariance, and cofactor submatrix reversal.
* `Matrix.IsRectCentrosymmetric`, `Matrix.isRectCentrosymmetric_iff_isCentrosymmetric`,
  `Matrix.IsSkewCentrosymmetric`, `Matrix.centrosymmetricSubring`,
  `Matrix.centrosymmetricSubalgebra`, `Matrix.IsCentrosymmetric.of_mul_left_of_isUnit_det`,
  `Matrix.IsCentrosymmetric.of_mul_right_of_isUnit_det`,
  `Matrix.IsReverse.isRectCentrosymmetric_add`, `Matrix.IsReverse.isSkewCentrosymmetric_sub`,
  `Matrix.IsReverse.isRectCentrosymmetric_sub_iff_eq`: rectangular/square centrosymmetry bridge,
  unital subring/subalgebra, left/right cancellation, and sum/difference parity laws.
* `Matrix.IsRevSymmVec`, `Matrix.IsRevSkewSymmVec`, `Matrix.IsCentrosymmetric.mulVec_symm`,
  `Matrix.IsCentrosymmetric.mulVec_skewSymm`: symmetric and skew-symmetric vector parity and
  invariance under centrosymmetric matrices.
* `Matrix.twoBlockDiag`, `Matrix.twoBlockDiag_mul`, `Matrix.rectReverse_twoBlockDiag`,
  `Matrix.isRectCentrosymmetric_twoBlockDiag_iff`, `Matrix.isCentrosymmetric_twoBlockDiag_iff`,
  `Matrix.isRectCentrosymmetric_twoBlockDiag_mul_iff`, `Matrix.twoBlockDiagMul`: two-block
  diagonal matrices and exact centrosymmetry equivalences.

## References

* Cleonice F. Bracciali, Glalco S. Costa, Teresa E. Pérez, *Centrosymmetric and reverse matrices
  in bivariate orthogonal polynomials*, arXiv:2310.08239 (2023) (source licensed under CC BY
  4.0).
-/

public section

namespace Matrix

open PaperLib.Matrix (reversal reversal_apply mul_reversal_apply reversal_mul_apply
  reversal_mul_self reversal_mulVec)

/-! ### 1. Entry reversal on rectangular and square matrices -/

section Reverse

variable {m n p : ℕ} {R : Type*}

/-- Entry reversal `A.rectReverse` of an `m × n` matrix `A`, reversing both row and column indices:
`(A.rectReverse) i j = A i.rev j.rev`. -/
def rectReverse (A : Matrix (Fin m) (Fin n) R) : Matrix (Fin m) (Fin n) R :=
  A.submatrix Fin.rev Fin.rev

/-- Definitional expansion of `Matrix.rectReverse`. -/
theorem rectReverse_def (A : Matrix (Fin m) (Fin n) R) :
    A.rectReverse = A.submatrix Fin.rev Fin.rev := by
  rfl

/-- Evaluation of `A.rectReverse` at `(i, j)` returns `A i.rev j.rev`. -/
@[simp, grind =]
theorem rectReverse_apply (A : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    A.rectReverse i j = A i.rev j.rev := by
  rfl

/-- On `(m + 1) × (n + 1)` matrices, `(A.rectReverse) i j` evaluates `A` at `(m - i, n - j)`. -/
theorem rectReverse_succ_apply (A : Matrix (Fin (m + 1)) (Fin (n + 1)) R)
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    A.rectReverse i j =
      A ⟨m - (i : ℕ), Nat.sub_lt_succ m i⟩ ⟨n - (j : ℕ), Nat.sub_lt_succ n j⟩ := by
  rw [rectReverse_apply]
  congr 1 <;> ext <;> simp [Fin.val_rev]

/-- `Matrix.rectReverse` is an involution. -/
@[simp]
theorem rectReverse_rectReverse (A : Matrix (Fin m) (Fin n) R) : A.rectReverse.rectReverse = A := by
  ext i j
  simp

/-- `Matrix.rectReverse` is injective. -/
theorem rectReverse_injective : Function.Injective (@rectReverse m n R) :=
  fun _ _ h ↦ by simpa using congrArg rectReverse h

/-- Two matrices have equal reversals iff they are equal. -/
@[simp]
theorem rectReverse_eq_iff {A B : Matrix (Fin m) (Fin n) R} :
    A.rectReverse = B.rectReverse ↔ A = B :=
  rectReverse_injective.eq_iff

/-- `A.rectReverse = B` iff `A = B.rectReverse`. -/
theorem rectReverse_eq_iff_eq_rectReverse {A B : Matrix (Fin m) (Fin n) R} :
    A.rectReverse = B ↔ A = B.rectReverse := by
  constructor <;> rintro rfl <;> simp

/-- Entry reversal commutes with matrix transpose. -/
@[simp]
theorem rectReverse_transpose (A : Matrix (Fin m) (Fin n) R) :
    (Aᵀ).rectReverse = (A.rectReverse)ᵀ := by
  ext i j
  rfl

/-- Entry reversal commutes with conjugate transpose. -/
@[simp]
theorem rectReverse_conjTranspose [Star R] (A : Matrix (Fin m) (Fin n) R) :
    (Aᴴ).rectReverse = (A.rectReverse)ᴴ := by
  ext i j
  rfl

/-- Reversing the transpose of a square matrix recovers `Matrix.antitranspose`. -/
theorem rectReverse_transpose_eq_antitranspose (A : Matrix (Fin n) (Fin n) R) :
    Aᵀ.rectReverse = A.antitranspose := by
  ext i j
  rw [rectReverse_apply, transpose_apply, antitranspose_apply]

/-- Transposing `A.antitranspose` recovers `A.rectReverse`. -/
theorem antitranspose_transpose_eq_rectReverse (A : Matrix (Fin n) (Fin n) R) :
    A.antitransposeᵀ = A.rectReverse := by
  ext i j
  rw [transpose_apply, antitranspose_apply, rectReverse_apply]

/-- Entry reversal of `0` is `0`. -/
@[simp]
theorem rectReverse_zero [Zero R] : (0 : Matrix (Fin m) (Fin n) R).rectReverse = 0 := by
  ext i j
  rfl

/-- Entry reversal of `1` is `1`. -/
@[simp]
theorem rectReverse_one [Zero R] [One R] : (1 : Matrix (Fin n) (Fin n) R).rectReverse = 1 := by
  ext i j
  simp [Matrix.one_apply]

/-- Entry reversal of `PaperLib.Matrix.reversal n R` is `PaperLib.Matrix.reversal n R`. -/
@[simp]
theorem rectReverse_reversal [Zero R] [One R] : (reversal n R).rectReverse = reversal n R := by
  ext i j
  simp only [rectReverse_apply, reversal_apply]
  have hiff : i.rev.rev = j.rev ↔ i.rev = j := by
    rw [Fin.rev_rev, Fin.rev_eq_iff, eq_comm]
  by_cases hij : i.rev = j
  · rw [ite_eq_left_iff.2 (fun h ↦ absurd (hiff.mpr hij) h),
      ite_eq_left_iff.2 (fun h ↦ absurd hij h)]
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd (hiff.mp h) hij),
      ite_eq_right_iff.2 (fun h ↦ absurd h hij)]

/-- Entry reversal of a diagonal matrix reverses the diagonal vector. -/
@[simp]
theorem rectReverse_diagonal [Zero R] (d : Fin n → R) :
    (diagonal d).rectReverse = diagonal (d ∘ Fin.rev) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · have hrev : i.rev ≠ j.rev := fun h ↦ hij (Fin.rev_injective h)
    simp [hij, hrev]

/-- Entry reversal preserves matrix addition. -/
@[simp]
theorem rectReverse_add [Add R] (A B : Matrix (Fin m) (Fin n) R) :
    (A + B).rectReverse = A.rectReverse + B.rectReverse := by
  ext i j
  rfl

/-- Entry reversal preserves negation. -/
@[simp]
theorem rectReverse_neg [Neg R] (A : Matrix (Fin m) (Fin n) R) :
    (-A).rectReverse = -A.rectReverse := by
  ext i j
  rfl

/-- Entry reversal preserves subtraction. -/
@[simp]
theorem rectReverse_sub [Sub R] (A B : Matrix (Fin m) (Fin n) R) :
    (A - B).rectReverse = A.rectReverse - B.rectReverse := by
  ext i j
  rfl

/-- Entry reversal commutes with scalar multiplication. -/
@[simp]
theorem rectReverse_smul {S : Type*} [SMul S R] (c : S) (A : Matrix (Fin m) (Fin n) R) :
    (c • A).rectReverse = c • A.rectReverse := by
  ext i j
  rfl

/-- Entry reversal preserves matrix multiplication of rectangular matrices. -/
@[simp]
theorem rectReverse_mul [AddCommMonoid R] [Mul R]
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin p) R) :
    (A * B).rectReverse = A.rectReverse * B.rectReverse :=
  (submatrix_mul_equiv A B Fin.rev Fin.revPerm Fin.rev).symm

/-- Entry reversal commutes with powers of a square matrix. -/
@[simp]
theorem rectReverse_pow [Semiring R] (A : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    (A ^ k).rectReverse = A.rectReverse ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ, ih]

/-- Over any semiring, `A.rectReverse` equals the two-sided reversal product
`reversal m R * A * reversal n R`. -/
theorem rectReverse_eq_reversal_mul_mul_reversal [Semiring R] (A : Matrix (Fin m) (Fin n) R) :
    A.rectReverse = reversal m R * A * reversal n R := by
  ext i j
  rw [rectReverse_apply, mul_reversal_apply, reversal_mul_apply]

end Reverse

/-! ### 2. Mutual reverse relation (`IsReverse`) -/

section IsReverse

variable {m n p : ℕ} {R : Type*}

/-- Two `m × n` matrices `A` and `B` are mutual reverse matrices when `A.rectReverse = B`. -/
def IsReverse (A B : Matrix (Fin m) (Fin n) R) : Prop :=
  A.rectReverse = B

/-- Definitional expansion of `Matrix.IsReverse`. -/
theorem isReverse_def (A B : Matrix (Fin m) (Fin n) R) : IsReverse A B ↔ A.rectReverse = B :=
  Iff.rfl

/-- Equivalence between `A.IsReverse B` and `A.rectReverse = B` (alias of `isReverse_def`). -/
theorem isReverse_iff_rectReverse_eq (A B : Matrix (Fin m) (Fin n) R) :
    A.IsReverse B ↔ A.rectReverse = B :=
  Iff.rfl

/-- Every matrix is mutual reverse with its own reversal. -/
theorem isReverse_rectReverse (A : Matrix (Fin m) (Fin n) R) : A.IsReverse A.rectReverse := by
  rw [isReverse_def]

/-- Symmetry of `Matrix.IsReverse`. -/
theorem IsReverse.symm {A B : Matrix (Fin m) (Fin n) R} (h : A.IsReverse B) :
    B.IsReverse A := by
  rwa [isReverse_def, rectReverse_eq_iff_eq_rectReverse, eq_comm]

/-- Symmetry equivalence for `Matrix.IsReverse`. -/
theorem isReverse_comm (A B : Matrix (Fin m) (Fin n) R) : A.IsReverse B ↔ B.IsReverse A :=
  ⟨IsReverse.symm, IsReverse.symm⟩

/-- Entrywise characterization of `A.IsReverse B`. -/
theorem isReverse_iff_apply (A B : Matrix (Fin m) (Fin n) R) :
    A.IsReverse B ↔ ∀ (i : Fin m) (j : Fin n), A i.rev j.rev = B i j := by
  rw [isReverse_def, ← Matrix.ext_iff]
  rfl

/-- Index-sum characterization of `A.IsReverse B` on `(m + 1) × (n + 1)` matrices, matching
`i + k = m ∧ j + l = n`. -/
theorem isReverse_succ_iff_add (A B : Matrix (Fin (m + 1)) (Fin (n + 1)) R) :
    A.IsReverse B ↔
      ∀ (i k : Fin (m + 1)) (j l : Fin (n + 1)),
        (i : ℕ) + (k : ℕ) = m → (j : ℕ) + (l : ℕ) = n → A i j = B k l := by
  rw [isReverse_iff_apply]
  constructor
  · intro h i k j l hik hjl
    have hi : k.rev = i := by
      ext
      simp only [Fin.val_rev]
      omega
    have hj : l.rev = j := by
      ext
      simp only [Fin.val_rev]
      omega
    rw [← hi, ← hj, h k l]
  · intro h i j
    exact h i.rev i j.rev j (Fin.rev_add_cast i) (Fin.rev_add_cast j)

/-- Zero matrices are mutual reverses. -/
theorem IsReverse.zero [Zero R] : (0 : Matrix (Fin m) (Fin n) R).IsReverse 0 :=
  rectReverse_zero

/-- Identity matrices are mutual reverses. -/
theorem IsReverse.one [Zero R] [One R] : (1 : Matrix (Fin n) (Fin n) R).IsReverse 1 :=
  rectReverse_one

/-- `PaperLib.Matrix.reversal n R` is mutual reverse with itself. -/
theorem IsReverse.reversal [Zero R] [One R] : (reversal n R).IsReverse (reversal n R) :=
  rectReverse_reversal

/-- `Matrix.IsReverse` is preserved by addition. -/
theorem IsReverse.add [Add R] {A B C D : Matrix (Fin m) (Fin n) R}
    (h1 : A.IsReverse B) (h2 : C.IsReverse D) : (A + C).IsReverse (B + D) := by
  rw [isReverse_def, rectReverse_add, h1, h2]

/-- `Matrix.IsReverse` is preserved by negation. -/
theorem IsReverse.neg [Neg R] {A B : Matrix (Fin m) (Fin n) R} (h : A.IsReverse B) :
    (-A).IsReverse (-B) := by
  rw [isReverse_def, rectReverse_neg, h]

/-- `Matrix.IsReverse` is preserved by subtraction. -/
theorem IsReverse.sub [Sub R] {A B C D : Matrix (Fin m) (Fin n) R}
    (h1 : A.IsReverse B) (h2 : C.IsReverse D) : (A - C).IsReverse (B - D) := by
  rw [isReverse_def, rectReverse_sub, h1, h2]

/-- `Matrix.IsReverse` is preserved by scalar multiplication. -/
theorem IsReverse.smul {S : Type*} [SMul S R] (c : S) {A B : Matrix (Fin m) (Fin n) R}
    (h : A.IsReverse B) : (c • A).IsReverse (c • B) := by
  rw [isReverse_def, rectReverse_smul, h]

/-- `Matrix.IsReverse` is preserved by transpose. -/
theorem IsReverse.transpose {A B : Matrix (Fin m) (Fin n) R} (h : A.IsReverse B) :
    Aᵀ.IsReverse Bᵀ := by
  rw [isReverse_def, rectReverse_transpose, h]

/-- `Matrix.IsReverse` is preserved by conjugate transpose. -/
theorem IsReverse.conjTranspose [Star R] {A B : Matrix (Fin m) (Fin n) R} (h : A.IsReverse B) :
    Aᴴ.IsReverse Bᴴ := by
  rw [isReverse_def, rectReverse_conjTranspose, h]

/-- `Matrix.IsReverse` is preserved by rectangular matrix multiplication. -/
theorem IsReverse.mul [AddCommMonoid R] [Mul R]
    {X Y : Matrix (Fin m) (Fin n) R} {Z W : Matrix (Fin n) (Fin p) R}
    (h1 : X.IsReverse Y) (h2 : Z.IsReverse W) : (X * Z).IsReverse (Y * W) := by
  rw [isReverse_def, rectReverse_mul, h1, h2]

/-- If `X.IsReverse Y`, then `(X * Yᵀ).IsReverse (Y * Xᵀ)`. -/
theorem IsReverse.mul_transpose [AddCommMonoid R] [Mul R]
    {X Y : Matrix (Fin m) (Fin n) R} (h : X.IsReverse Y) :
    (X * Yᵀ).IsReverse (Y * Xᵀ) :=
  h.mul h.symm.transpose

/-- If `X.IsReverse Y`, then `(Xᵀ * Y).IsReverse (Yᵀ * X)`. -/
theorem IsReverse.transpose_mul [AddCommMonoid R] [Mul R]
    {X Y : Matrix (Fin m) (Fin n) R} (h : X.IsReverse Y) :
    (Xᵀ * Y).IsReverse (Yᵀ * X) :=
  h.transpose.mul h.symm

/-- `Matrix.IsReverse` is preserved by square matrix powers. -/
theorem IsReverse.pow [Semiring R] {A B : Matrix (Fin n) (Fin n) R}
    (h : A.IsReverse B) (k : ℕ) : (A ^ k).IsReverse (B ^ k) := by
  rw [isReverse_def, rectReverse_pow, h]

end IsReverse

/-! ### 3. Elementary row/column swap factorization, determinants, and adjugates -/

section SwapAndDet

/-- An elementary swap of two rows or two columns of an `n × n` matrix. -/
inductive RowColSwap (n : ℕ) where
  | row (i j : Fin n)
  | col (i j : Fin n)
  deriving DecidableEq

/-- Apply a single elementary row or column swap to a matrix `A : Matrix (Fin n) (Fin n) R`. -/
def RowColSwap.apply {n : ℕ} {R : Type*} (s : RowColSwap n)
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  match s with
  | .row i j => A.submatrix (Equiv.swap i j) id
  | .col i j => A.submatrix id (Equiv.swap i j)

/-- A `RowColSwap` has distinct indices when its swapped pair is distinct. -/
def RowColSwap.IsDistinct {n : ℕ} : RowColSwap n → Prop
  | .row i j => i ≠ j
  | .col i j => i ≠ j

/-- Swapping two distinct rows or columns multiplies the determinant by `-1`. -/
theorem RowColSwap.det_apply {n : ℕ} {R : Type*} [CommRing R] (s : RowColSwap n)
    (hs : s.IsDistinct) (A : Matrix (Fin n) (Fin n) R) :
    (s.apply A).det = -A.det := by
  cases s with
  | row i j =>
    change (A.submatrix (Equiv.swap i j) id).det = -A.det
    rw [det_permute (Equiv.swap i j) A, Equiv.Perm.sign_swap hs, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, neg_one_mul]
  | col i j =>
    change (A.submatrix id (Equiv.swap i j)).det = -A.det
    rw [det_permute' (Equiv.swap i j) A, Equiv.Perm.sign_swap hs, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, neg_one_mul]

/-- The list of `n / 2` disjoint transpositions `(k, Fin.rev k)` for `0 ≤ k < n / 2`. -/
def finRevSwapPermList (n : ℕ) : List (Equiv.Perm (Fin n)) :=
  (List.range (n / 2)).pmap
    (fun k hk ↦ Equiv.swap ⟨k, Nat.lt_of_lt_of_le hk (Nat.div_le_self n 2)⟩
      (Fin.rev ⟨k, Nat.lt_of_lt_of_le hk (Nat.div_le_self n 2)⟩))
    (fun _ hk ↦ List.mem_range.mp hk)

/-- The length of `finRevSwapPermList n` is `n / 2`. -/
@[simp]
theorem length_finRevSwapPermList (n : ℕ) : (finRevSwapPermList n).length = n / 2 := by
  simp [finRevSwapPermList]

private theorem finRevSwap_lt_rev {n k : ℕ} (hk : k < n / 2) :
    (⟨k, Nat.lt_of_lt_of_le hk (Nat.div_le_self n 2)⟩ : Fin n) ≠
      Fin.rev ⟨k, Nat.lt_of_lt_of_le hk (Nat.div_le_self n 2)⟩ := by
  intro heq
  have hval := congrArg Fin.val heq
  simp only [Fin.val_rev] at hval
  omega

private theorem prod_finRevSwap_range (n r : ℕ) (hr : r ≤ n / 2) (x : Fin n) :
    (((List.range r).pmap
        (fun k hk ↦ Equiv.swap ⟨k, Nat.lt_of_lt_of_le hk (Nat.div_le_self n 2)⟩
          (Fin.rev ⟨k, Nat.lt_of_lt_of_le hk (Nat.div_le_self n 2)⟩))
        (fun _ hk ↦ Nat.lt_of_lt_of_le (List.mem_range.mp hk) hr)).prod) x =
      if (x : ℕ) < r ∨ (x.rev : ℕ) < r then x.rev else x := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    have hr' : r ≤ n / 2 := Nat.le_of_lt hr
    have hrn : r < n := Nat.lt_of_lt_of_le hr (Nat.div_le_self n 2)
    let a : Fin n := ⟨r, hrn⟩
    have hlt_a : (a : ℕ) < (a.rev : ℕ) := by simp only [Fin.val_rev, a]; omega
    have hprod :
        ((List.range (r + 1)).pmap
          (fun k hk ↦ Equiv.swap ⟨k, Nat.lt_of_lt_of_le hk (Nat.div_le_self n 2)⟩
            (Fin.rev ⟨k, Nat.lt_of_lt_of_le hk (Nat.div_le_self n 2)⟩))
          (fun _ hk ↦ Nat.lt_of_lt_of_le (List.mem_range.mp hk) hr)).prod =
        ((List.range r).pmap
          (fun k hk ↦ Equiv.swap ⟨k, Nat.lt_of_lt_of_le hk (Nat.div_le_self n 2)⟩
            (Fin.rev ⟨k, Nat.lt_of_lt_of_le hk (Nat.div_le_self n 2)⟩))
          (fun _ hk ↦ Nat.lt_of_lt_of_le (List.mem_range.mp hk) hr')).prod *
          Equiv.swap a a.rev := by
      simp [List.range_succ, List.pmap_append, List.prod_append, a]
    rw [hprod, Equiv.Perm.mul_apply, ih hr']
    by_cases hxa : x = a
    · subst hxa
      have hcond : ¬ ((a.rev : ℕ) < r ∨ (a.rev.rev : ℕ) < r) := by
        simp only [Fin.rev_rev, Fin.val_rev, a]; omega
      have hcond2 : (a : ℕ) < r + 1 ∨ (a.rev : ℕ) < r + 1 := Or.inl (by simp [a])
      rw [Equiv.swap_apply_left, ite_eq_right_iff.2 (fun h ↦ absurd h hcond),
        ite_eq_left_iff.2 (fun h ↦ absurd hcond2 h)]
    · by_cases hxrev : x = a.rev
      · subst hxrev
        have hcond : ¬ ((a : ℕ) < r ∨ (a.rev : ℕ) < r) := by
          simp only [Fin.val_rev, a]; omega
        have hcond2 : (a.rev : ℕ) < r + 1 ∨ (a.rev.rev : ℕ) < r + 1 := by
          simp only [Fin.rev_rev, a]; exact Or.inr (Nat.lt_succ_self r)
        rw [Equiv.swap_apply_right, ite_eq_right_iff.2 (fun h ↦ absurd h hcond),
          ite_eq_left_iff.2 (fun h ↦ absurd hcond2 h), Fin.rev_rev]
      · rw [Equiv.swap_apply_of_ne_of_ne hxa hxrev]
        have h1 : (x : ℕ) ≠ r := fun h ↦ hxa (Fin.ext h)
        have h2 : (x.rev : ℕ) ≠ r := fun h ↦
          hxrev (Fin.rev_injective (by rw [Fin.rev_rev]; exact Fin.ext h))
        have hiff : ((x : ℕ) < r ∨ (x.rev : ℕ) < r) ↔
            ((x : ℕ) < r + 1 ∨ (x.rev : ℕ) < r + 1) := by omega
        by_cases hc : (x : ℕ) < r ∨ (x.rev : ℕ) < r
        · rw [ite_eq_left_iff.2 (fun h ↦ absurd hc h),
            ite_eq_left_iff.2 (fun h ↦ absurd (hiff.mp hc) h)]
        · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hc),
            ite_eq_right_iff.2 (fun h ↦ absurd (hiff.mpr h) hc)]

/-- `Fin.revPerm` factors as the product of the `n / 2` disjoint transpositions in
`finRevSwapPermList n`. -/
theorem revPerm_eq_prod_swaps (n : ℕ) :
    (Fin.revPerm : Equiv.Perm (Fin n)) = (finRevSwapPermList n).prod := by
  ext x
  have h := prod_finRevSwap_range n (n / 2) le_rfl x
  change (finRevSwapPermList n).prod x = _ at h
  rw [Fin.revPerm_apply, h]
  by_cases hx : (x : ℕ) < n / 2 ∨ (x.rev : ℕ) < n / 2
  · rw [ite_eq_left_iff.2 (fun h ↦ absurd hx h)]
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hx), Fin.val_rev]
    simp only [Fin.val_rev] at hx
    omega

/-- The permutation `Fin.revPerm` on `Fin n` has sign `(-1) ^ (n / 2)`. -/
theorem sign_revPerm (n : ℕ) :
    Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) = (-1) ^ (n / 2) := by
  rw [revPerm_eq_prod_swaps, Equiv.Perm.sign_prod_list_swap]
  · rw [length_finRevSwapPermList]
  · intro σ hσ
    rw [finRevSwapPermList, List.mem_pmap] at hσ
    rcases hσ with ⟨k, hk, rfl⟩
    exact ⟨_, _, finRevSwap_lt_rev (List.mem_range.mp hk), rfl⟩

/-- The explicit sequence of `2 * (n / 2)` elementary row and column swaps transforming an `n × n`
matrix into its entry reversal. -/
def reverseSwapList (n : ℕ) : List (RowColSwap n) :=
  let rowSwaps := (List.range (n / 2)).pmap
    (fun k hk ↦ RowColSwap.row ⟨k, Nat.lt_of_lt_of_le hk (Nat.div_le_self n 2)⟩
      (Fin.rev ⟨k, Nat.lt_of_lt_of_le hk (Nat.div_le_self n 2)⟩))
    (fun _ hk ↦ List.mem_range.mp hk)
  let colSwaps := (List.range (n / 2)).pmap
    (fun k hk ↦ RowColSwap.col ⟨k, Nat.lt_of_lt_of_le hk (Nat.div_le_self n 2)⟩
      (Fin.rev ⟨k, Nat.lt_of_lt_of_le hk (Nat.div_le_self n 2)⟩))
    (fun _ hk ↦ List.mem_range.mp hk)
  rowSwaps ++ colSwaps

/-- `reverseSwapList n` has exact length `2 * (n / 2)`. -/
@[simp]
theorem length_reverseSwapList (n : ℕ) : (reverseSwapList n).length = 2 * (n / 2) := by
  simp [reverseSwapList, two_mul]

/-- Every swap in `reverseSwapList n` exchanges two distinct row or column indices. -/
theorem reverseSwapList_isDistinct (n : ℕ) :
    ∀ s ∈ reverseSwapList n, s.IsDistinct := by
  intro s hs
  simp only [reverseSwapList, List.mem_append, List.mem_pmap, List.mem_range] at hs
  rcases hs with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> exact finRevSwap_lt_rev hk

private theorem foldl_rowSwaps_eq {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) :
    ((List.range (n / 2)).pmap
      (fun k hk ↦ RowColSwap.row ⟨k, Nat.lt_of_lt_of_le hk (Nat.div_le_self n 2)⟩
        (Fin.rev ⟨k, Nat.lt_of_lt_of_le hk (Nat.div_le_self n 2)⟩))
      (fun _ hk ↦ List.mem_range.mp hk)).foldl (fun M s ↦ s.apply M) A =
      A.submatrix Fin.rev id := by
  have hrow : ∀ (r : ℕ) (hr : r ≤ n / 2) (M : Matrix (Fin n) (Fin n) R),
      ((List.range r).pmap
        (fun k hk ↦ RowColSwap.row ⟨k, Nat.lt_of_lt_of_le hk (Nat.div_le_self n 2)⟩
          (Fin.rev ⟨k, Nat.lt_of_lt_of_le hk (Nat.div_le_self n 2)⟩))
        (fun k hk ↦ Nat.lt_of_lt_of_le (List.mem_range.mp hk) hr)).foldl
          (fun X s ↦ s.apply X) M =
        M.submatrix ((List.range r).pmap
          (fun k hk ↦ Equiv.swap ⟨k, Nat.lt_of_lt_of_le hk (Nat.div_le_self n 2)⟩
            (Fin.rev ⟨k, Nat.lt_of_lt_of_le hk (Nat.div_le_self n 2)⟩))
          (fun k hk ↦ Nat.lt_of_lt_of_le (List.mem_range.mp hk) hr)).prod id := by
    intro r hr M
    induction r generalizing M with
    | zero => simp
    | succ r ih =>
      have hr' : r ≤ n / 2 := Nat.le_of_lt hr
      simp only [List.range_succ, List.pmap_append, List.foldl_append, List.prod_append,
        List.pmap_cons, List.pmap_nil, List.foldl_cons, List.foldl_nil, List.prod_cons,
        List.prod_nil, mul_one]
      rw [ih hr' M]
      ext i j
      simp [RowColSwap.apply]
  have h := hrow (n / 2) le_rfl A
  change _ = A.submatrix ⇑(finRevSwapPermList n).prod id at h
  rwa [← revPerm_eq_prod_swaps] at h

private theorem foldl_colSwaps_eq {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) :
    ((List.range (n / 2)).pmap
      (fun k hk ↦ RowColSwap.col ⟨k, Nat.lt_of_lt_of_le hk (Nat.div_le_self n 2)⟩
        (Fin.rev ⟨k, Nat.lt_of_lt_of_le hk (Nat.div_le_self n 2)⟩))
      (fun _ hk ↦ List.mem_range.mp hk)).foldl (fun M s ↦ s.apply M) A =
      A.submatrix id Fin.rev := by
  have hcol : ∀ (r : ℕ) (hr : r ≤ n / 2) (M : Matrix (Fin n) (Fin n) R),
      ((List.range r).pmap
        (fun k hk ↦ RowColSwap.col ⟨k, Nat.lt_of_lt_of_le hk (Nat.div_le_self n 2)⟩
          (Fin.rev ⟨k, Nat.lt_of_lt_of_le hk (Nat.div_le_self n 2)⟩))
        (fun k hk ↦ Nat.lt_of_lt_of_le (List.mem_range.mp hk) hr)).foldl
          (fun X s ↦ s.apply X) M =
        M.submatrix id ((List.range r).pmap
          (fun k hk ↦ Equiv.swap ⟨k, Nat.lt_of_lt_of_le hk (Nat.div_le_self n 2)⟩
            (Fin.rev ⟨k, Nat.lt_of_lt_of_le hk (Nat.div_le_self n 2)⟩))
          (fun k hk ↦ Nat.lt_of_lt_of_le (List.mem_range.mp hk) hr)).prod := by
    intro r hr M
    induction r generalizing M with
    | zero => simp
    | succ r ih =>
      have hr' : r ≤ n / 2 := Nat.le_of_lt hr
      simp only [List.range_succ, List.pmap_append, List.foldl_append, List.prod_append,
        List.pmap_cons, List.pmap_nil, List.foldl_cons, List.foldl_nil, List.prod_cons,
        List.prod_nil, mul_one]
      rw [ih hr' M]
      ext i j
      simp [RowColSwap.apply]
  have h := hcol (n / 2) le_rfl A
  change _ = A.submatrix id ⇑(finRevSwapPermList n).prod at h
  rwa [← revPerm_eq_prod_swaps] at h

/-- Folding the `2 * (n / 2)` elementary swaps in `reverseSwapList n` over `A` produces
`A.rectReverse`. -/
theorem rectReverse_eq_foldl_rowColSwaps {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) :
    (reverseSwapList n).foldl (fun M s ↦ s.apply M) A = A.rectReverse := by
  rw [reverseSwapList, List.foldl_append, foldl_rowSwaps_eq, foldl_colSwaps_eq]
  ext i j
  rfl

/-- Over any commutative ring, `(reversal n R).det = (-1) ^ (n / 2)`. -/
theorem det_reversal_eq_neg_one_pow (n : ℕ) (R : Type*) [CommRing R] :
    (reversal n R).det = (-1) ^ (n / 2) := by
  have hrev : reversal n R = (1 : Matrix (Fin n) (Fin n) R).submatrix Fin.revPerm id := by
    ext i j
    simp [reversal_apply, Matrix.one_apply]
  rw [hrev, det_permute (Fin.revPerm : Equiv.Perm (Fin n)) 1, det_one, mul_one, sign_revPerm]
  simp

/-- Entry reversal preserves determinants over any commutative ring. -/
@[simp]
theorem det_rectReverse {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    A.rectReverse.det = A.det :=
  det_submatrix_equiv_self Fin.revPerm A

/-- `A.rectReverse` has unit determinant iff `A` does. -/
theorem isUnit_det_rectReverse {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    IsUnit A.rectReverse.det ↔ IsUnit A.det := by
  rw [det_rectReverse]

/-- Mutual reverse square matrices have equal determinants. -/
theorem IsReverse.det_eq {n : ℕ} {R : Type*} [CommRing R] {A B : Matrix (Fin n) (Fin n) R}
    (h : A.IsReverse B) : A.det = B.det := by
  rw [← h, det_rectReverse]

/-- Reversing the `(i, j)`-deleted submatrix of an `(m + 1) × (n + 1)` matrix yields the
`(i.rev, j.rev)`-deleted submatrix of `A.rectReverse`. -/
theorem rectReverse_submatrix_succAbove {m n : ℕ} {R : Type*}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) R) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (A.submatrix i.succAbove j.succAbove).rectReverse =
      A.rectReverse.submatrix i.rev.succAbove j.rev.succAbove := by
  ext r c
  simp [Fin.succAbove_rev_right]

/-- Mutual reverse matrices preserve deleted submatrices at reversed indices. -/
theorem IsReverse.submatrix_succAbove {m n : ℕ} {R : Type*}
    {A B : Matrix (Fin (m + 1)) (Fin (n + 1)) R} (h : A.IsReverse B)
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (A.submatrix i.succAbove j.succAbove).IsReverse
      (B.submatrix i.rev.succAbove j.rev.succAbove) := by
  rw [isReverse_def, rectReverse_submatrix_succAbove, h]

/-- Entry reversal commutes with adjugate over any commutative ring. -/
@[simp]
theorem rectReverse_adjugate {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    A.adjugate.rectReverse = A.rectReverse.adjugate :=
  (adjugate_submatrix_equiv_self Fin.revPerm A).symm

/-- Mutual reverse square matrices have mutual reverse adjugates. -/
theorem IsReverse.adjugate {n : ℕ} {R : Type*} [CommRing R] {A B : Matrix (Fin n) (Fin n) R}
    (h : A.IsReverse B) : A.adjugate.IsReverse B.adjugate := by
  rw [isReverse_def, rectReverse_adjugate, h]

/-- Entry reversal commutes with the nonsingular matrix inverse over any commutative ring. -/
@[simp]
theorem rectReverse_nonsing_inv {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    A⁻¹.rectReverse = A.rectReverse⁻¹ :=
  (inv_submatrix_equiv A Fin.revPerm Fin.revPerm).symm

/-- Mutual reverse square matrices have mutual reverse nonsingular inverses. -/
theorem IsReverse.inv {n : ℕ} {R : Type*} [CommRing R] {A B : Matrix (Fin n) (Fin n) R}
    (h : A.IsReverse B) : A⁻¹.IsReverse B⁻¹ := by
  rw [isReverse_def, rectReverse_nonsing_inv, h]

end SwapAndDet

/-! ### 4. Rectangular/square centrosymmetry, skew-centrosymmetry, and vector parity -/

section Centrosymmetric

variable {m n p : ℕ} {R : Type*}

/-- A matrix `A : Matrix (Fin m) (Fin n) R` is rectangular-centrosymmetric when `A.rectReverse = A`.
On square matrices, this is equivalent to `Matrix.IsCentrosymmetric`. -/
def IsRectCentrosymmetric (A : Matrix (Fin m) (Fin n) R) : Prop :=
  A.rectReverse = A

/-- Definitional expansion of `Matrix.IsRectCentrosymmetric`. -/
theorem isRectCentrosymmetric_def (A : Matrix (Fin m) (Fin n) R) :
    A.IsRectCentrosymmetric ↔ A.rectReverse = A :=
  Iff.rfl

/-- `A.IsRectCentrosymmetric` iff `A.IsReverse A`. -/
theorem isRectCentrosymmetric_iff_isReverse_self (A : Matrix (Fin m) (Fin n) R) :
    A.IsRectCentrosymmetric ↔ A.IsReverse A :=
  Iff.rfl

/-- Entrywise characterization of `Matrix.IsRectCentrosymmetric`. -/
theorem isRectCentrosymmetric_iff_apply (A : Matrix (Fin m) (Fin n) R) :
    A.IsRectCentrosymmetric ↔ ∀ (i : Fin m) (j : Fin n), A i.rev j.rev = A i j := by
  rw [isRectCentrosymmetric_def, ← Matrix.ext_iff]
  rfl

/-- Bridge between rectangular `IsRectCentrosymmetric` and square `Matrix.IsCentrosymmetric`. -/
theorem isRectCentrosymmetric_iff_isCentrosymmetric (A : Matrix (Fin n) (Fin n) R) :
    A.IsRectCentrosymmetric ↔ A.IsCentrosymmetric := by
  rw [isRectCentrosymmetric_iff_apply, isCentrosymmetric_def]
  constructor <;> intro h i j <;> exact (h i j).symm

/-- Convert `IsRectCentrosymmetric` on a square matrix to `Matrix.IsCentrosymmetric`. -/
theorem IsRectCentrosymmetric.isCentrosymmetric {A : Matrix (Fin n) (Fin n) R}
    (h : A.IsRectCentrosymmetric) : A.IsCentrosymmetric :=
  (isRectCentrosymmetric_iff_isCentrosymmetric A).mp h

/-- Convert `Matrix.IsCentrosymmetric` on a square matrix to `IsRectCentrosymmetric`. -/
theorem IsCentrosymmetric.isRectCentrosymmetric {A : Matrix (Fin n) (Fin n) R}
    (h : A.IsCentrosymmetric) : A.IsRectCentrosymmetric :=
  (isRectCentrosymmetric_iff_isCentrosymmetric A).mpr h

/-- A square matrix `A` satisfies `A.IsReverse A` iff `A.IsCentrosymmetric`. -/
theorem isReverse_self_iff_isCentrosymmetric (A : Matrix (Fin n) (Fin n) R) :
    A.IsReverse A ↔ A.IsCentrosymmetric :=
  isRectCentrosymmetric_iff_isCentrosymmetric A

/-- A square matrix `A` satisfies `A.IsCentrosymmetric` iff `A.rectReverse = A`. -/
theorem isCentrosymmetric_iff_rectReverse_eq (A : Matrix (Fin n) (Fin n) R) :
    A.IsCentrosymmetric ↔ A.rectReverse = A :=
  (isRectCentrosymmetric_iff_isCentrosymmetric A).symm

/-- A matrix `A : Matrix (Fin m) (Fin n) R` is skew-centrosymmetric when `A.rectReverse = -A`. -/
def IsSkewCentrosymmetric [Neg R] (A : Matrix (Fin m) (Fin n) R) : Prop :=
  A.rectReverse = -A

/-- Definitional expansion of `Matrix.IsSkewCentrosymmetric`. -/
theorem isSkewCentrosymmetric_def [Neg R] (A : Matrix (Fin m) (Fin n) R) :
    A.IsSkewCentrosymmetric ↔ A.rectReverse = -A :=
  Iff.rfl

/-- Entrywise characterization of `Matrix.IsSkewCentrosymmetric`. -/
theorem isSkewCentrosymmetric_iff_apply [Neg R] (A : Matrix (Fin m) (Fin n) R) :
    A.IsSkewCentrosymmetric ↔ ∀ (i : Fin m) (j : Fin n), A i.rev j.rev = -A i j := by
  rw [isSkewCentrosymmetric_def, ← Matrix.ext_iff]
  rfl

/-- Over any semiring, `A : Matrix (Fin m) (Fin n) R` is centrosymmetric iff it intertwines
`PaperLib.Matrix.reversal m R` and `PaperLib.Matrix.reversal n R`:
`reversal m R * A = A * reversal n R`. -/
theorem isRectCentrosymmetric_iff_reversal_mul_eq_mul_reversal [Semiring R]
    (A : Matrix (Fin m) (Fin n) R) :
    A.IsRectCentrosymmetric ↔ reversal m R * A = A * reversal n R := by
  rw [isRectCentrosymmetric_def, rectReverse_eq_reversal_mul_mul_reversal]
  constructor
  · intro h
    calc
      reversal m R * A = (reversal m R * A * reversal n R) * reversal n R := by
        rw [Matrix.mul_assoc, reversal_mul_self, Matrix.mul_one]
      _ = A * reversal n R := by rw [h]
  · intro h
    rw [h, Matrix.mul_assoc, reversal_mul_self, Matrix.mul_one]

/-- Over any ring, `A : Matrix (Fin m) (Fin n) R` is skew-centrosymmetric iff
`reversal m R * A = - (A * reversal n R)`. -/
theorem isSkewCentrosymmetric_iff_reversal_mul_eq_neg_mul_reversal [Ring R]
    (A : Matrix (Fin m) (Fin n) R) :
    A.IsSkewCentrosymmetric ↔ reversal m R * A = -(A * reversal n R) := by
  rw [isSkewCentrosymmetric_def, rectReverse_eq_reversal_mul_mul_reversal]
  constructor
  · intro h
    calc
      reversal m R * A = (reversal m R * A * reversal n R) * reversal n R := by
        rw [Matrix.mul_assoc, reversal_mul_self, Matrix.mul_one]
      _ = (-A) * reversal n R := by rw [h]
      _ = -(A * reversal n R) := Matrix.neg_mul A (reversal n R)
  · intro h
    rw [h, Matrix.neg_mul, Matrix.mul_assoc, reversal_mul_self, Matrix.mul_one]

/-- A vector `v : Fin n → R` is symmetric (reverse-invariant) when `v ∘ Fin.rev = v`. -/
def IsRevSymmVec (v : Fin n → R) : Prop :=
  v ∘ Fin.rev = v

/-- Definitional expansion of `Matrix.IsRevSymmVec`. -/
theorem isRevSymmVec_def (v : Fin n → R) : IsRevSymmVec v ↔ v ∘ Fin.rev = v :=
  Iff.rfl

/-- Entrywise characterization of `Matrix.IsRevSymmVec`. -/
theorem isRevSymmVec_iff_apply (v : Fin n → R) :
    IsRevSymmVec v ↔ ∀ i : Fin n, v i.rev = v i :=
  funext_iff

/-- Over any semiring, `v` is symmetric iff `reversal n R *ᵥ v = v`. -/
theorem isRevSymmVec_iff_reversal_mulVec [Semiring R] (v : Fin n → R) :
    IsRevSymmVec v ↔ reversal n R *ᵥ v = v := by
  rw [isRevSymmVec_def, reversal_mulVec]

/-- A vector `v : Fin n → R` is skew-symmetric (reverse-skew-invariant) when `v ∘ Fin.rev = -v`. -/
def IsRevSkewSymmVec [Neg R] (v : Fin n → R) : Prop :=
  v ∘ Fin.rev = -v

/-- Definitional expansion of `Matrix.IsRevSkewSymmVec`. -/
theorem isRevSkewSymmVec_def [Neg R] (v : Fin n → R) :
    IsRevSkewSymmVec v ↔ v ∘ Fin.rev = -v :=
  Iff.rfl

/-- Entrywise characterization of `Matrix.IsRevSkewSymmVec`. -/
theorem isRevSkewSymmVec_iff_apply [Neg R] (v : Fin n → R) :
    IsRevSkewSymmVec v ↔ ∀ i : Fin n, v i.rev = -v i :=
  funext_iff

/-- Over any ring, `v` is skew-symmetric iff `reversal n R *ᵥ v = -v`. -/
theorem isRevSkewSymmVec_iff_reversal_mulVec [Ring R] (v : Fin n → R) :
    IsRevSkewSymmVec v ↔ reversal n R *ᵥ v = -v := by
  rw [isRevSkewSymmVec_def, reversal_mulVec]

/-- A diagonal matrix `diagonal d` is centrosymmetric iff `d` is reverse-symmetric. -/
theorem isCentrosymmetric_diagonal_iff [Zero R] (d : Fin n → R) :
    (diagonal d).IsCentrosymmetric ↔ IsRevSymmVec d := by
  rw [isCentrosymmetric_iff_rectReverse_eq, rectReverse_diagonal, isRevSymmVec_def]
  exact ⟨fun h ↦ funext fun i ↦ by simpa using congrFun (congrFun h i) i, fun h ↦ by rw [h]⟩

/-- The zero matrix is rectangular-centrosymmetric. -/
@[simp]
theorem isRectCentrosymmetric_zero [Zero R] :
    (0 : Matrix (Fin m) (Fin n) R).IsRectCentrosymmetric :=
  IsReverse.zero

/-- Sums of rectangular centrosymmetric matrices are rectangular-centrosymmetric. -/
theorem IsRectCentrosymmetric.add [Add R] {A B : Matrix (Fin m) (Fin n) R}
    (hA : A.IsRectCentrosymmetric) (hB : B.IsRectCentrosymmetric) : (A + B).IsRectCentrosymmetric :=
  IsReverse.add hA hB

/-- Negations of rectangular centrosymmetric matrices are rectangular-centrosymmetric. -/
theorem IsRectCentrosymmetric.neg [Neg R] {A : Matrix (Fin m) (Fin n) R}
    (hA : A.IsRectCentrosymmetric) : (-A).IsRectCentrosymmetric :=
  IsReverse.neg hA

/-- Differences of rectangular centrosymmetric matrices are rectangular-centrosymmetric. -/
theorem IsRectCentrosymmetric.sub [Sub R] {A B : Matrix (Fin m) (Fin n) R}
    (hA : A.IsRectCentrosymmetric) (hB : B.IsRectCentrosymmetric) : (A - B).IsRectCentrosymmetric :=
  IsReverse.sub hA hB

/-- Scalar multiples of rectangular centrosymmetric matrices are rectangular-centrosymmetric. -/
theorem IsRectCentrosymmetric.smul {S : Type*} [SMul S R] (c : S) {A : Matrix (Fin m) (Fin n) R}
    (hA : A.IsRectCentrosymmetric) : (c • A).IsRectCentrosymmetric :=
  IsReverse.smul c hA

/-- Transposes of rectangular centrosymmetric matrices are rectangular-centrosymmetric. -/
theorem IsRectCentrosymmetric.transpose {A : Matrix (Fin m) (Fin n) R}
    (hA : A.IsRectCentrosymmetric) : Aᵀ.IsRectCentrosymmetric :=
  IsReverse.transpose hA

/-- Conjugate transposes of rectangular centrosymmetric matrices are rectangular-centrosymmetric. -/
theorem IsRectCentrosymmetric.conjTranspose [Star R] {A : Matrix (Fin m) (Fin n) R}
    (hA : A.IsRectCentrosymmetric) : Aᴴ.IsRectCentrosymmetric :=
  IsReverse.conjTranspose hA

/-- Products of rectangular centrosymmetric matrices are rectangular-centrosymmetric. -/
theorem IsRectCentrosymmetric.mul [AddCommMonoid R] [Mul R]
    {A : Matrix (Fin m) (Fin n) R} {B : Matrix (Fin n) (Fin p) R}
    (hA : A.IsRectCentrosymmetric) (hB : B.IsRectCentrosymmetric) : (A * B).IsRectCentrosymmetric :=
  IsReverse.mul hA hB

/-- Antitransposes of square centrosymmetric matrices are centrosymmetric. -/
theorem IsCentrosymmetric.antitranspose {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsCentrosymmetric) : A.antitranspose.IsCentrosymmetric :=
  fun i j ↦ by simp only [antitranspose_apply, Fin.rev_rev]; exact (hA j i).symm

/-- Powers of square centrosymmetric matrices are centrosymmetric. -/
theorem IsCentrosymmetric.pow [Semiring R] {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsCentrosymmetric) (k : ℕ) : (A ^ k).IsCentrosymmetric :=
  (isReverse_self_iff_isCentrosymmetric _).mp (IsReverse.pow hA.isRectCentrosymmetric k)

/-- Adjugates of square centrosymmetric matrices are centrosymmetric. -/
theorem IsCentrosymmetric.adjugate [CommRing R] {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsCentrosymmetric) : A.adjugate.IsCentrosymmetric :=
  (isReverse_self_iff_isCentrosymmetric _).mp (IsReverse.adjugate hA.isRectCentrosymmetric)

/-- Nonsingular inverses of square centrosymmetric matrices are centrosymmetric. -/
theorem IsCentrosymmetric.inv [CommRing R] {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsCentrosymmetric) : A⁻¹.IsCentrosymmetric :=
  (isReverse_self_iff_isCentrosymmetric _).mp (IsReverse.inv hA.isRectCentrosymmetric)

/-- The product of two skew-centrosymmetric matrices is rectangular-centrosymmetric. -/
theorem IsSkewCentrosymmetric.mul [Ring R]
    {A : Matrix (Fin m) (Fin n) R} {B : Matrix (Fin n) (Fin p) R}
    (hA : A.IsSkewCentrosymmetric) (hB : B.IsSkewCentrosymmetric) :
    (A * B).IsRectCentrosymmetric := by
  rw [isRectCentrosymmetric_def, rectReverse_mul, hA, hB, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-- The product of a rectangular centrosymmetric matrix and a skew-centrosymmetric matrix is
skew-centrosymmetric. -/
theorem IsRectCentrosymmetric.mul_skew [Ring R]
    {A : Matrix (Fin m) (Fin n) R} {B : Matrix (Fin n) (Fin p) R}
    (hA : A.IsRectCentrosymmetric) (hB : B.IsSkewCentrosymmetric) :
    (A * B).IsSkewCentrosymmetric := by
  rw [isSkewCentrosymmetric_def, rectReverse_mul, hA, hB, Matrix.mul_neg]

/-- The product of a skew-centrosymmetric matrix and a rectangular centrosymmetric matrix is
skew-centrosymmetric. -/
theorem IsSkewCentrosymmetric.mul_centro [Ring R]
    {A : Matrix (Fin m) (Fin n) R} {B : Matrix (Fin n) (Fin p) R}
    (hA : A.IsSkewCentrosymmetric) (hB : B.IsRectCentrosymmetric) :
    (A * B).IsSkewCentrosymmetric := by
  rw [isSkewCentrosymmetric_def, rectReverse_mul, hA, hB, Matrix.neg_mul]

/-- The unital subring of square centrosymmetric matrices in `Matrix (Fin n) (Fin n) R`. -/
def centrosymmetricSubring (n : ℕ) (R : Type*) [Ring R] : Subring (Matrix (Fin n) (Fin n) R) where
  carrier := {A | A.IsCentrosymmetric}
  zero_mem' := isCentrosymmetric_zero
  add_mem' hA hB := hA.add hB
  neg_mem' hA := hA.neg
  one_mem' := isCentrosymmetric_one
  mul_mem' hA hB := hA.mul hB

/-- Membership in `Matrix.centrosymmetricSubring` coincides with `Matrix.IsCentrosymmetric`. -/
@[simp]
theorem mem_centrosymmetricSubring {R : Type*} [Ring R] (A : Matrix (Fin n) (Fin n) R) :
    A ∈ centrosymmetricSubring n R ↔ A.IsCentrosymmetric :=
  Iff.rfl

/-- The unital `R`-subalgebra of square centrosymmetric matrices in `Matrix (Fin n) (Fin n) R`. -/
def centrosymmetricSubalgebra (n : ℕ) (R : Type*) [CommSemiring R] :
    Subalgebra R (Matrix (Fin n) (Fin n) R) where
  carrier := {A | A.IsCentrosymmetric}
  zero_mem' := isCentrosymmetric_zero
  add_mem' hA hB := hA.add hB
  one_mem' := isCentrosymmetric_one
  mul_mem' hA hB := hA.mul hB
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact isCentrosymmetric_one.smul r

/-- Membership in `Matrix.centrosymmetricSubalgebra` coincides with `Matrix.IsCentrosymmetric`. -/
@[simp]
theorem mem_centrosymmetricSubalgebra {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) :
    A ∈ centrosymmetricSubalgebra n R ↔ A.IsCentrosymmetric :=
  Iff.rfl

/-- Left cancellation: if `X * Y = Z` with `X` centrosymmetric, `IsUnit X.det`, and `Z`
rectangular-centrosymmetric, then `Y` is rectangular-centrosymmetric. -/
theorem IsCentrosymmetric.of_mul_left_of_isUnit_det [CommRing R]
    {X : Matrix (Fin m) (Fin m) R} {Y Z : Matrix (Fin m) (Fin n) R}
    (hX : X.IsCentrosymmetric) (hZ : Z.IsRectCentrosymmetric) (hdet : IsUnit X.det)
    (hXY : X * Y = Z) : Y.IsRectCentrosymmetric := by
  have hY : Y = X⁻¹ * Z := by
    calc
      Y = (X⁻¹ * X) * Y := by rw [Matrix.nonsing_inv_mul X hdet, Matrix.one_mul]
      _ = X⁻¹ * Z := by rw [Matrix.mul_assoc, hXY]
  rw [hY]
  exact hX.inv.isRectCentrosymmetric.mul hZ

/-- Right cancellation: if `Y * X = Z` with `X` centrosymmetric, `IsUnit X.det`, and `Z`
rectangular-centrosymmetric, then `Y` is rectangular-centrosymmetric. -/
theorem IsCentrosymmetric.of_mul_right_of_isUnit_det [CommRing R]
    {X : Matrix (Fin n) (Fin n) R} {Y Z : Matrix (Fin m) (Fin n) R}
    (hX : X.IsCentrosymmetric) (hZ : Z.IsRectCentrosymmetric) (hdet : IsUnit X.det)
    (hYX : Y * X = Z) : Y.IsRectCentrosymmetric := by
  have hY : Y = Z * X⁻¹ := by
    calc
      Y = Y * (X * X⁻¹) := by rw [Matrix.mul_nonsing_inv X hdet, Matrix.mul_one]
      _ = Z * X⁻¹ := by rw [← Matrix.mul_assoc, hYX]
  rw [hY]
  exact hZ.mul hX.inv.isRectCentrosymmetric

/-- Sandwiching a mutual-reverse pair `D₁, D₂` by square centrosymmetric matrices preserves
`Matrix.IsReverse`. -/
theorem IsCentrosymmetric.sandwich_isReverse [Semiring R]
    {H₁ : Matrix (Fin m) (Fin m) R} {H₂ : Matrix (Fin n) (Fin n) R}
    {D₁ D₂ : Matrix (Fin m) (Fin n) R}
    (h1 : H₁.IsCentrosymmetric) (h2 : H₂.IsCentrosymmetric) (hD : D₁.IsReverse D₂) :
    (H₁ * D₁ * H₂).IsReverse (H₁ * D₂ * H₂) :=
  (IsReverse.mul h1.isRectCentrosymmetric hD).mul h2.isRectCentrosymmetric

/-- Reverse congruence: if `X` is centrosymmetric and `T₁.IsReverse T₂`, then
`(T₁ * X * T₁ᵀ).IsReverse (T₂ * X * T₂ᵀ)`. -/
theorem IsCentrosymmetric.congr_mul_transpose_isReverse [Semiring R]
    {X : Matrix (Fin n) (Fin n) R} {T₁ T₂ : Matrix (Fin m) (Fin n) R}
    (hX : X.IsCentrosymmetric) (hT : T₁.IsReverse T₂) :
    (T₁ * X * T₁ᵀ).IsReverse (T₂ * X * T₂ᵀ) :=
  (hT.mul hX.isRectCentrosymmetric).mul hT.transpose

/-- Skew-congruence: if `X` is centrosymmetric and `T₁.IsReverse T₂`, then
`(T₁ * X * T₂ᵀ).IsReverse (T₂ * X * T₁ᵀ)`. -/
theorem IsCentrosymmetric.congr_mul_transpose_cross_isReverse [Semiring R]
    {X : Matrix (Fin n) (Fin n) R} {T₁ T₂ : Matrix (Fin m) (Fin n) R}
    (hX : X.IsCentrosymmetric) (hT : T₁.IsReverse T₂) :
    (T₁ * X * T₂ᵀ).IsReverse (T₂ * X * T₁ᵀ) :=
  (hT.mul hX.isRectCentrosymmetric).mul hT.symm.transpose

/-- Dual congruence: if `X` is centrosymmetric and `S₁.IsReverse S₂`, then
`(S₁ᵀ * X * S₁).IsReverse (S₂ᵀ * X * S₂)`. -/
theorem IsCentrosymmetric.congr_transpose_mul_isReverse [Semiring R]
    {X : Matrix (Fin n) (Fin n) R} {S₁ S₂ : Matrix (Fin n) (Fin m) R}
    (hX : X.IsCentrosymmetric) (hS : S₁.IsReverse S₂) :
    (S₁ᵀ * X * S₁).IsReverse (S₂ᵀ * X * S₂) :=
  (hS.transpose.mul hX.isRectCentrosymmetric).mul hS

/-- If `T₁.IsReverse T₂`, then `T₁ + T₂` is rectangular-centrosymmetric. -/
theorem IsReverse.isRectCentrosymmetric_add [AddCommMagma R] {T₁ T₂ : Matrix (Fin m) (Fin n) R}
    (h : T₁.IsReverse T₂) : (T₁ + T₂).IsRectCentrosymmetric := by
  rw [isRectCentrosymmetric_def, rectReverse_add, h, h.symm, add_comm]

/-- If `T₁.IsReverse T₂`, then `T₁ - T₂` is skew-centrosymmetric. -/
theorem IsReverse.isSkewCentrosymmetric_sub [AddGroup R] {T₁ T₂ : Matrix (Fin m) (Fin n) R}
    (h : T₁.IsReverse T₂) : (T₁ - T₂).IsSkewCentrosymmetric := by
  rw [isSkewCentrosymmetric_def, rectReverse_sub, h, h.symm, neg_sub]

/-- Over a `2`-torsion-free additive group, `T₁ - T₂` is rectangular-centrosymmetric iff
`T₁ = T₂`. -/
theorem IsReverse.isRectCentrosymmetric_sub_iff_eq [AddGroup R] [IsAddTorsionFree R]
    {T₁ T₂ : Matrix (Fin m) (Fin n) R} (h : T₁.IsReverse T₂) :
    (T₁ - T₂).IsRectCentrosymmetric ↔ T₁ = T₂ := by
  constructor
  · intro hcentro
    have hskew : (T₁ - T₂).rectReverse = -(T₁ - T₂) := h.isSkewCentrosymmetric_sub
    have hneg : -(T₁ - T₂) = T₁ - T₂ := hskew.symm.trans hcentro
    have htwo : (2 : ℕ) • (T₁ - T₂) = 0 := by
      rw [two_nsmul]
      have : (T₁ - T₂) + (-(T₁ - T₂)) = 0 := add_neg_cancel (T₁ - T₂)
      rwa [hneg] at this
    ext i j
    have hij : (2 : ℕ) • (T₁ i j - T₂ i j) = 0 := congrFun (congrFun htwo i) j
    rw [nsmul_eq_zero_iff_right (by decide : (2 : ℕ) ≠ 0)] at hij
    exact sub_eq_zero.mp hij
  · rintro rfl
    simp

/-- A rectangular centrosymmetric matrix maps symmetric vectors to symmetric vectors. -/
theorem IsRectCentrosymmetric.mulVec_symm [Semiring R]
    {A : Matrix (Fin m) (Fin n) R} {v : Fin n → R}
    (hA : A.IsRectCentrosymmetric) (hv : IsRevSymmVec v) : IsRevSymmVec (A *ᵥ v) := by
  rw [isRevSymmVec_iff_reversal_mulVec]
  calc
    reversal m R *ᵥ (A *ᵥ v) = (reversal m R * A) *ᵥ v := by rw [Matrix.mulVec_mulVec]
    _ = (A * reversal n R) *ᵥ v := by
      rw [(isRectCentrosymmetric_iff_reversal_mul_eq_mul_reversal A).mp hA]
    _ = A *ᵥ (reversal n R *ᵥ v) := by rw [Matrix.mulVec_mulVec]
    _ = A *ᵥ v := by rw [(isRevSymmVec_iff_reversal_mulVec v).mp hv]

/-- A rectangular centrosymmetric matrix maps skew-symmetric vectors to skew-symmetric vectors. -/
theorem IsRectCentrosymmetric.mulVec_skewSymm [Ring R]
    {A : Matrix (Fin m) (Fin n) R} {v : Fin n → R}
    (hA : A.IsRectCentrosymmetric) (hv : IsRevSkewSymmVec v) : IsRevSkewSymmVec (A *ᵥ v) := by
  rw [isRevSkewSymmVec_iff_reversal_mulVec]
  calc
    reversal m R *ᵥ (A *ᵥ v) = (reversal m R * A) *ᵥ v := by rw [Matrix.mulVec_mulVec]
    _ = (A * reversal n R) *ᵥ v := by
      rw [(isRectCentrosymmetric_iff_reversal_mul_eq_mul_reversal A).mp hA]
    _ = A *ᵥ (reversal n R *ᵥ v) := by rw [Matrix.mulVec_mulVec]
    _ = A *ᵥ (-v) := by rw [(isRevSkewSymmVec_iff_reversal_mulVec v).mp hv]
    _ = -(A *ᵥ v) := Matrix.mulVec_neg v A

/-- A square centrosymmetric matrix maps symmetric vectors to symmetric vectors. -/
theorem IsCentrosymmetric.mulVec_symm [Semiring R]
    {A : Matrix (Fin n) (Fin n) R} {v : Fin n → R}
    (hA : A.IsCentrosymmetric) (hv : IsRevSymmVec v) : IsRevSymmVec (A *ᵥ v) :=
  hA.isRectCentrosymmetric.mulVec_symm hv

/-- A square centrosymmetric matrix maps skew-symmetric vectors to skew-symmetric vectors. -/
theorem IsCentrosymmetric.mulVec_skewSymm [Ring R]
    {A : Matrix (Fin n) (Fin n) R} {v : Fin n → R}
    (hA : A.IsCentrosymmetric) (hv : IsRevSkewSymmVec v) : IsRevSkewSymmVec (A *ᵥ v) :=
  hA.isRectCentrosymmetric.mulVec_skewSymm hv

/-- A skew-centrosymmetric matrix maps symmetric vectors to skew-symmetric vectors. -/
theorem IsSkewCentrosymmetric.mulVec_symm [Ring R]
    {A : Matrix (Fin m) (Fin n) R} {v : Fin n → R}
    (hA : A.IsSkewCentrosymmetric) (hv : IsRevSymmVec v) : IsRevSkewSymmVec (A *ᵥ v) := by
  rw [isRevSkewSymmVec_iff_reversal_mulVec]
  calc
    reversal m R *ᵥ (A *ᵥ v) = (reversal m R * A) *ᵥ v := by rw [Matrix.mulVec_mulVec]
    _ = (-(A * reversal n R)) *ᵥ v := by
      rw [(isSkewCentrosymmetric_iff_reversal_mul_eq_neg_mul_reversal A).mp hA]
    _ = -(A *ᵥ (reversal n R *ᵥ v)) := by rw [Matrix.neg_mulVec, Matrix.mulVec_mulVec]
    _ = -(A *ᵥ v) := by rw [(isRevSymmVec_iff_reversal_mulVec v).mp hv]

/-- A skew-centrosymmetric matrix maps skew-symmetric vectors to symmetric vectors. -/
theorem IsSkewCentrosymmetric.mulVec_skewSymm [Ring R]
    {A : Matrix (Fin m) (Fin n) R} {v : Fin n → R}
    (hA : A.IsSkewCentrosymmetric) (hv : IsRevSkewSymmVec v) : IsRevSymmVec (A *ᵥ v) := by
  rw [isRevSymmVec_iff_reversal_mulVec]
  calc
    reversal m R *ᵥ (A *ᵥ v) = (reversal m R * A) *ᵥ v := by rw [Matrix.mulVec_mulVec]
    _ = (-(A * reversal n R)) *ᵥ v := by
      rw [(isSkewCentrosymmetric_iff_reversal_mul_eq_neg_mul_reversal A).mp hA]
    _ = -(A *ᵥ (reversal n R *ᵥ v)) := by rw [Matrix.neg_mulVec, Matrix.mulVec_mulVec]
    _ = -(A *ᵥ (-v)) := by rw [(isRevSkewSymmVec_iff_reversal_mulVec v).mp hv]
    _ = A *ᵥ v := by rw [Matrix.mulVec_neg v A, neg_neg]

end Centrosymmetric

/-! ### 5. Two-block diagonal matrices (`Fin (m + m) × Fin (n + n)`) -/

section TwoBlockDiag

variable {m n p : ℕ} {R : Type*}

/-- Form the `2 × 2` block-diagonal matrix `diag(A, D)` on `Fin (m + m) × Fin (n + n)` from two
`m × n` blocks `A` and `D`, using `finSumFinEquiv` so that `fromBlocks` algebra applies
directly. -/
def twoBlockDiag [Zero R] (A D : Matrix (Fin m) (Fin n) R) :
    Matrix (Fin (m + m)) (Fin (n + n)) R :=
  (fromBlocks A 0 0 D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- Definitional expansion of `Matrix.twoBlockDiag`. -/
theorem twoBlockDiag_def [Zero R] (A D : Matrix (Fin m) (Fin n) R) :
    twoBlockDiag A D = (fromBlocks A 0 0 D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  rfl

/-- Upper-left block evaluation of `Matrix.twoBlockDiag`. -/
@[simp]
theorem twoBlockDiag_castAdd_castAdd [Zero R] (A D : Matrix (Fin m) (Fin n) R)
    (i : Fin m) (j : Fin n) :
    twoBlockDiag A D (Fin.castAdd m i) (Fin.castAdd n j) = A i j := by
  simp [twoBlockDiag]

/-- Upper-right block evaluation of `Matrix.twoBlockDiag` vanishes. -/
theorem twoBlockDiag_castAdd_natAdd [Zero R] (A D : Matrix (Fin m) (Fin n) R)
    (i : Fin m) (j : Fin n) :
    twoBlockDiag A D (Fin.castAdd m i) (Fin.natAdd n j) = 0 := by
  rw [twoBlockDiag, submatrix_apply]
  have h1 : finSumFinEquiv.symm (Fin.castAdd m i) = Sum.inl i :=
    finSumFinEquiv_symm_apply_castAdd i
  have h2 : finSumFinEquiv.symm (Fin.natAdd n j) = Sum.inr j :=
    finSumFinEquiv_symm_apply_natAdd j
  rw [h1, h2, fromBlocks_apply₁₂]
  rfl

/-- Upper-right block evaluation of `Matrix.twoBlockDiag` in `Fin.addNat` normal form. -/
@[simp]
theorem twoBlockDiag_castAdd_addNat [Zero R] (A D : Matrix (Fin m) (Fin n) R)
    (i : Fin m) (j : Fin n) :
    twoBlockDiag A D (Fin.castAdd m i) (j.addNat n) = 0 := by
  rw [← Fin.natAdd_eq_addNat]
  exact twoBlockDiag_castAdd_natAdd A D i j

/-- Lower-left block evaluation of `Matrix.twoBlockDiag` vanishes. -/
theorem twoBlockDiag_natAdd_castAdd [Zero R] (A D : Matrix (Fin m) (Fin n) R)
    (i : Fin m) (j : Fin n) :
    twoBlockDiag A D (Fin.natAdd m i) (Fin.castAdd n j) = 0 := by
  rw [twoBlockDiag, submatrix_apply]
  have h1 : finSumFinEquiv.symm (Fin.natAdd m i) = Sum.inr i :=
    finSumFinEquiv_symm_apply_natAdd i
  have h2 : finSumFinEquiv.symm (Fin.castAdd n j) = Sum.inl j :=
    finSumFinEquiv_symm_apply_castAdd j
  rw [h1, h2, fromBlocks_apply₂₁]
  rfl

/-- Lower-left block evaluation of `Matrix.twoBlockDiag` in `Fin.addNat` normal form. -/
@[simp]
theorem twoBlockDiag_addNat_castAdd [Zero R] (A D : Matrix (Fin m) (Fin n) R)
    (i : Fin m) (j : Fin n) :
    twoBlockDiag A D (i.addNat m) (Fin.castAdd n j) = 0 := by
  rw [← Fin.natAdd_eq_addNat]
  exact twoBlockDiag_natAdd_castAdd A D i j

/-- Lower-right block evaluation of `Matrix.twoBlockDiag`. -/
theorem twoBlockDiag_natAdd_natAdd [Zero R] (A D : Matrix (Fin m) (Fin n) R)
    (i : Fin m) (j : Fin n) :
    twoBlockDiag A D (Fin.natAdd m i) (Fin.natAdd n j) = D i j := by
  rw [twoBlockDiag, submatrix_apply]
  have h1 : finSumFinEquiv.symm (Fin.natAdd m i) = Sum.inr i :=
    finSumFinEquiv_symm_apply_natAdd i
  have h2 : finSumFinEquiv.symm (Fin.natAdd n j) = Sum.inr j :=
    finSumFinEquiv_symm_apply_natAdd j
  rw [h1, h2, fromBlocks_apply₂₂]

/-- Lower-right block evaluation of `Matrix.twoBlockDiag` in `Fin.addNat` normal form. -/
@[simp]
theorem twoBlockDiag_addNat_addNat [Zero R] (A D : Matrix (Fin m) (Fin n) R)
    (i : Fin m) (j : Fin n) :
    twoBlockDiag A D (i.addNat m) (j.addNat n) = D i j := by
  rw [← Fin.natAdd_eq_addNat, ← Fin.natAdd_eq_addNat]
  exact twoBlockDiag_natAdd_natAdd A D i j

/-- Injectivity of `Matrix.twoBlockDiag`. -/
@[simp]
theorem twoBlockDiag_inj [Zero R] {A D A' D' : Matrix (Fin m) (Fin n) R} :
    twoBlockDiag A D = twoBlockDiag A' D' ↔ A = A' ∧ D = D' := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i j
      simpa using congrFun (congrFun h (Fin.castAdd m i)) (Fin.castAdd n j)
    · ext i j
      have hij := congrFun (congrFun h (Fin.natAdd m i)) (Fin.natAdd n j)
      rwa [twoBlockDiag_natAdd_natAdd, twoBlockDiag_natAdd_natAdd] at hij
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem rev_castAdd_eq_natAdd_rev (k : ℕ) (a : Fin k) :
    (Fin.castAdd k a).rev = Fin.natAdd k a.rev := by
  ext; simp only [Fin.val_rev, Fin.val_castAdd, Fin.val_natAdd]; omega

private theorem rev_natAdd_eq_castAdd_rev (k : ℕ) (a : Fin k) :
    (Fin.natAdd k a).rev = Fin.castAdd k a.rev := by
  ext; simp only [Fin.val_rev, Fin.val_natAdd, Fin.val_castAdd]; omega

private theorem finSumFinEquiv_symm_rev (k : ℕ) (i : Fin (k + k)) :
    finSumFinEquiv.symm i.rev = (finSumFinEquiv.symm i).swap.map Fin.rev Fin.rev := by
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
  cases s with
  | inl a =>
    rw [Equiv.symm_apply_apply, finSumFinEquiv_apply_left, Sum.swap_inl, Sum.map_inr,
      rev_castAdd_eq_natAdd_rev, finSumFinEquiv_symm_apply_natAdd]
  | inr a =>
    rw [Equiv.symm_apply_apply, finSumFinEquiv_apply_right, Sum.swap_inr, Sum.map_inl,
      rev_natAdd_eq_castAdd_rev, finSumFinEquiv_symm_apply_castAdd]

/-- Reversing `twoBlockDiag A D` swaps and reverses the diagonal blocks:
`(twoBlockDiag A D).rectReverse = twoBlockDiag D.rectReverse A.rectReverse`. -/
@[simp]
theorem rectReverse_twoBlockDiag [Zero R] (A D : Matrix (Fin m) (Fin n) R) :
    (twoBlockDiag A D).rectReverse = twoBlockDiag D.rectReverse A.rectReverse := by
  ext i j
  rw [rectReverse_apply]
  simp only [twoBlockDiag, submatrix_apply, finSumFinEquiv_symm_rev]
  cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;> simp

/-- `twoBlockDiag A D` is rectangular-centrosymmetric iff `A` and `D` are mutual reverses. -/
theorem isRectCentrosymmetric_twoBlockDiag_iff [Zero R] (A D : Matrix (Fin m) (Fin n) R) :
    (twoBlockDiag A D).IsRectCentrosymmetric ↔ A.IsReverse D := by
  rw [isRectCentrosymmetric_def, rectReverse_twoBlockDiag, twoBlockDiag_inj, isReverse_def,
    rectReverse_eq_iff_eq_rectReverse, eq_comm, and_self]

/-- Square `twoBlockDiag A D` is centrosymmetric iff `A` and `D` are mutual reverses. -/
theorem isCentrosymmetric_twoBlockDiag_iff [Zero R] (A D : Matrix (Fin m) (Fin m) R) :
    (twoBlockDiag A D).IsCentrosymmetric ↔ A.IsReverse D :=
  (isRectCentrosymmetric_iff_isCentrosymmetric _).symm.trans
    (isRectCentrosymmetric_twoBlockDiag_iff A D)

/-- Multiplying two compatible `twoBlockDiag` matrices multiplies their diagonal blocks. -/
@[simp]
theorem twoBlockDiag_mul [NonUnitalNonAssocSemiring R]
    (A D : Matrix (Fin m) (Fin p) R) (E₁ E₂ : Matrix (Fin p) (Fin n) R) :
    twoBlockDiag A D * twoBlockDiag E₁ E₂ = twoBlockDiag (A * E₁) (D * E₂) := by
  rw [twoBlockDiag, twoBlockDiag, submatrix_mul_equiv, fromBlocks_multiply]
  simp [twoBlockDiag]

/-- `twoBlockDiag A D * twoBlockDiag E₁ E₂` is rectangular-centrosymmetric iff
`(A * E₁).IsReverse (D * E₂)`. -/
theorem isRectCentrosymmetric_twoBlockDiag_mul_iff [NonUnitalNonAssocSemiring R]
    (A D : Matrix (Fin m) (Fin p) R) (E₁ E₂ : Matrix (Fin p) (Fin n) R) :
    (twoBlockDiag A D * twoBlockDiag E₁ E₂).IsRectCentrosymmetric ↔
      (A * E₁).IsReverse (D * E₂) := by
  rw [twoBlockDiag_mul, isRectCentrosymmetric_twoBlockDiag_iff]

/-- Square `twoBlockDiag A D * twoBlockDiag E₁ E₂` is centrosymmetric iff
`(A * E₁).IsReverse (D * E₂)`. -/
theorem isCentrosymmetric_twoBlockDiag_mul_iff [NonUnitalNonAssocSemiring R]
    (A D : Matrix (Fin m) (Fin p) R) (E₁ E₂ : Matrix (Fin p) (Fin m) R) :
    (twoBlockDiag A D * twoBlockDiag E₁ E₂).IsCentrosymmetric ↔
      (A * E₁).IsReverse (D * E₂) := by
  rw [twoBlockDiag_mul, isCentrosymmetric_twoBlockDiag_iff]

/-- If `A.IsReverse D` and `E₁.IsReverse E₂`, then `twoBlockDiag A D * twoBlockDiag E₁ E₂` is
rectangular-centrosymmetric. -/
theorem IsReverse.isRectCentrosymmetric_twoBlockDiag_mul [NonUnitalNonAssocSemiring R]
    {A D : Matrix (Fin m) (Fin p) R} {E₁ E₂ : Matrix (Fin p) (Fin n) R}
    (hAD : A.IsReverse D) (hE : E₁.IsReverse E₂) :
    (twoBlockDiag A D * twoBlockDiag E₁ E₂).IsRectCentrosymmetric :=
  (isRectCentrosymmetric_twoBlockDiag_mul_iff A D E₁ E₂).mpr (hAD.mul hE)

/-- Reindex `twoBlockDiag A D` to size `(2 * m) × (2 * n)`. -/
def twoBlockDiagMul [Zero R] (A D : Matrix (Fin m) (Fin n) R) :
    Matrix (Fin (2 * m)) (Fin (2 * n)) R :=
  (twoBlockDiag A D).submatrix (finCongr (two_mul m)) (finCongr (two_mul n))

private theorem finCongr_rev {a b : ℕ} (h : a = b) (i : Fin a) :
    (finCongr h i).rev = finCongr h i.rev := by
  subst h
  rfl

/-- Reindexing commutes with entry reversal between `twoBlockDiag` and `twoBlockDiagMul`. -/
@[simp]
theorem rectReverse_twoBlockDiagMul [Zero R] (A D : Matrix (Fin m) (Fin n) R) :
    (twoBlockDiagMul A D).rectReverse = twoBlockDiagMul D.rectReverse A.rectReverse := by
  ext i j
  rw [rectReverse_apply, twoBlockDiagMul, submatrix_apply, twoBlockDiagMul, submatrix_apply,
    ← finCongr_rev, ← finCongr_rev, ← rectReverse_twoBlockDiag, rectReverse_apply]

/-- `twoBlockDiagMul A D` is rectangular-centrosymmetric iff `A.IsReverse D`. -/
theorem isRectCentrosymmetric_twoBlockDiagMul_iff [Zero R] (A D : Matrix (Fin m) (Fin n) R) :
    (twoBlockDiagMul A D).IsRectCentrosymmetric ↔ A.IsReverse D := by
  rw [isRectCentrosymmetric_def, rectReverse_twoBlockDiagMul]
  constructor
  · intro h
    rw [isReverse_def, rectReverse_eq_iff_eq_rectReverse, eq_comm]
    ext i j
    have h' := congrFun (congrFun h ((finCongr (two_mul m)).symm (Fin.castAdd m i)))
      ((finCongr (two_mul n)).symm (Fin.castAdd n j))
    simpa [twoBlockDiagMul] using h'
  · intro h
    rw [h, h.symm]

/-- Square `twoBlockDiagMul A D` is centrosymmetric iff `A.IsReverse D`. -/
theorem isCentrosymmetric_twoBlockDiagMul_iff [Zero R] (A D : Matrix (Fin m) (Fin m) R) :
    (twoBlockDiagMul A D).IsCentrosymmetric ↔ A.IsReverse D :=
  (isRectCentrosymmetric_iff_isCentrosymmetric _).symm.trans
    (isRectCentrosymmetric_twoBlockDiagMul_iff A D)

end TwoBlockDiag

/-! ### 6. Concrete positive and negative witnesses -/

section Witnesses

/-- Explicit `2 × 3` mutual reverse pair over `ℤ` whose sum is rectangular-centrosymmetric and
whose difference is skew-centrosymmetric and strictly not rectangular-centrosymmetric. -/
theorem witness_two_by_three_reverse_pair :
    let T₁ : Matrix (Fin 2) (Fin 3) ℤ := Matrix.of ![![1, 2, 3], ![4, 5, 6]]
    let T₂ : Matrix (Fin 2) (Fin 3) ℤ := Matrix.of ![![6, 5, 4], ![3, 2, 1]]
    T₁.IsReverse T₂ ∧ (T₁ + T₂).IsRectCentrosymmetric ∧
      (T₁ - T₂).IsSkewCentrosymmetric ∧ ¬ (T₁ - T₂).IsRectCentrosymmetric := by
  intro T₁ T₂
  have hrev : T₁.IsReverse T₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨hrev, hrev.isRectCentrosymmetric_add, hrev.isSkewCentrosymmetric_sub, ?_⟩
  intro hcentro
  have h00 := congrFun (congrFun hcentro 0) 0
  simp [T₁, T₂] at h00

/-- Explicit `3 × 3` nonsingular centrosymmetric matrix over `ℚ`, with centrosymmetric inverse. -/
theorem witness_three_by_three_nonsing_centrosymmetric :
    let A : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![2, 1, 0], ![1, 3, 1], ![0, 1, 2]]
    A.IsCentrosymmetric ∧ IsUnit A.det ∧ A⁻¹.IsCentrosymmetric := by
  intro A
  have hA : A.IsCentrosymmetric := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hdet_eq : A.det = 8 := by
    rw [det_fin_three]
    norm_num [A]
  have hdet : IsUnit A.det := by
    rw [hdet_eq]
    norm_num
  exact ⟨hA, hdet, hA.inv⟩

end Witnesses

end Matrix
