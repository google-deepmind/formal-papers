/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SignRegularity.Basic
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral

/-!
# Back-Circulant Matrices, Exchange Twist, and Circulant Gram Eigenvalues

This module develops the algebraic and spectral infrastructure for row-circulant and
back-circulant matrices over `Fin n`: entrywise characterizations, symmetry and convolution
closure, exchange-matrix involution and additive automorphism twists, complex Fourier roots and
eigenvectors, cosine formulas for row-circulant Gram eigenvalues, and the modulo-`4` row-sum
congruence for odd-order symmetric `(±1)`-circulant matrices.

## Main declarations

1. **Row-circulant predicate, back-circulant matrices, and exchange-matrix bridge**:
   - `Matrix.IsRowCirculant`: predicate characterizing matrices of the form `Matrix.rowCirculant a`,
     with `Matrix.isRowCirculant_iff_apply_eq_zero_sub` and `Matrix.rowCirculant_row_zero_eq_self`.
   - `Matrix.backCirculant` and `Matrix.IsBackCirculant`: back-circulant matrices
     `(i, j) ↦ v (i + j)` and their existence predicate, with
     `Matrix.isBackCirculant_iff_apply_eq_zero_add` and `Matrix.backCirculant_row_zero_eq_self`.
   - `Matrix.exchangeMatrix_eq_backCirculant`, `Matrix.exchangeMatrix_apply_eq_ite_add_eq_neg_one`,
     `Matrix.exchangeMatrix_row_zero_last`, `Matrix.exchangeMatrix_row_zero_of_lt`, and
     `Matrix.map_exchangeMatrix`: back-circulant representation of `Matrix.exchangeMatrix`.
2. **Circulant and back-circulant algebra**:
   - `Matrix.eq_of_isRowCirculant_of_row_zero_eq` and `Matrix.eq_of_isBackCirculant_of_row_zero_eq`:
     first-row uniqueness.
   - `Matrix.isSymm_rowCirculant_iff`, `Matrix.IsRowCirculant.isSymm_iff`,
     `Matrix.isSymm_backCirculant`, and `Matrix.IsBackCirculant.isSymm`.
   - `Matrix.rowCirculant_mul_rowCirculant`, `Matrix.IsRowCirculant.mul`,
     `Matrix.IsRowCirculant.mul_comm`,
     `Matrix.rowCirculant_mul_backCirculant`, `Matrix.IsRowCirculant.mul_isBackCirculant`,
     `Matrix.rowCirculant_mul_backCirculant_eq_mul_transpose`,
     `Matrix.IsRowCirculant.mul_eq_mul_transpose_of_isBackCirculant`,
     `Matrix.IsRowCirculant.commute_of_isSymm_of_isBackCirculant`, and sharpness witness
     `Matrix.exists_isRowCirculant_not_commute_exchangeMatrix`.
3. **Exchange involution and additive automorphism twist**:
   - `Matrix.isBackCirculant_exchangeMatrix`, `Matrix.isSymm_exchangeMatrix`,
     `Matrix.exchangeMatrix_mul_transpose`, `Matrix.mul_exchangeMatrix_mul_transpose_self`,
     `Matrix.isBackCirculant_mul_exchangeMatrix`, and
     `Matrix.isSymm_mul_exchangeMatrix_of_isRowCirculant`.
   - `Matrix.addAutSubmatrix` and `Matrix.zmodAddAutEquivFin`: simultaneous row-and-column
     reindexing by `AddAut (Fin n)` preserving row-circulant, back-circulant, symmetric, and ring
     structures, together with the canonical `AddAut (ZMod n) ≃+ AddAut (Fin n)` isomorphism.
4. **Cosine Gram eigenvalues and odd-order row-sum congruence**:
   - `Matrix.circulantAutocorr`: periodic row autocorrelation `(X * Xᵀ) 0 k`.
   - `Matrix.fourierRoot` and `Matrix.fourierVec`: complex Fourier roots and common Vandermonde
     eigenbasis of `Fin n → ℂ` (`Matrix.linearIndependent_fourierVec`,
     `Matrix.span_fourierVec_eq_top`).
   - `Matrix.circulantGramEigenvalue`: cosine formula for the eigenvalues of `X * Xᵀ`, with
     `Matrix.circulantGramEigenvalue_rowCirculant_eq_normSq`,
     `Matrix.rowCirculant_mul_transpose_mulVec_fourierVec`,
     `Matrix.circulantGramEigenvalue_rowCirculant_nonneg`, and
     `Matrix.circulantGramEigenvalue_rowCirculant_zero`.
   - `Matrix.rowSum_rowCirculant_int_modEq_four_of_isSymm`: for odd `n`, a symmetric `(±1)`
     row-circulant matrix normalized by `b 0 = 1` satisfies `(∑ k, b k) ≡ n [ZMOD 4]`.

## References

* Hadi Kharaghani, Ali Mohammadian, Behruz Tayfeh-Rezaie, *A search for Hadamard matrices of
  Williamson type*, arXiv:2605.08661 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped BigOperators

namespace Matrix

/-! ### Row-circulant predicate, back-circulant matrices, and exchange-matrix bridge -/

section Defs

/-- An `n × n` matrix `A` is row-circulant if `A = rowCirculant a` for some `a : Fin n → R`. -/
def IsRowCirculant {R : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ a : Fin n → R, A = rowCirculant a

theorem isRowCirculant_def {R : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    IsRowCirculant A = (∃ a : Fin n → R, A = rowCirculant a) := rfl

@[simp, grind =] theorem isRowCirculant_iff {R : Type*} {n : ℕ} {A : Matrix (Fin n) (Fin n) R} :
    IsRowCirculant A ↔ ∃ a : Fin n → R, A = rowCirculant a := Iff.rfl

/-- Every matrix `rowCirculant a` satisfies `IsRowCirculant`. -/
theorem isRowCirculant_rowCirculant {R : Type*} {n : ℕ} (a : Fin n → R) :
    IsRowCirculant (rowCirculant a) := ⟨a, rfl⟩

/-- A nonempty row-circulant matrix is reconstructed from its zeroth row. -/
theorem rowCirculant_row_zero_eq_self {R : Type*} {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsRowCirculant A) :
    rowCirculant (A 0) = A := by
  rcases hA with ⟨a, rfl⟩
  congr 1; ext j; exact rowCirculant_row_zero a j

/-- For `n ≠ 0`, `A` is row-circulant if and only if `A i j = A 0 (j - i)` for all `i, j`. -/
theorem isRowCirculant_iff_apply_eq_zero_sub {R : Type*} {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) R} :
    IsRowCirculant A ↔ ∀ i j : Fin n, A i j = A 0 (j - i) := by
  constructor
  · rintro ⟨a, rfl⟩ i j; rw [rowCirculant_apply, rowCirculant_row_zero]
  · intro h; exact ⟨A 0, ext fun i j ↦ by rw [h i j, rowCirculant_apply]⟩

/-- The `n × n` back-circulant matrix with first row `v : Fin n → R`, whose `(i, j)`-entry is
`v (i + j)`. -/
def backCirculant {R : Type*} {n : ℕ} (v : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ v (i + j)

theorem backCirculant_def {R : Type*} {n : ℕ} (v : Fin n → R) :
    backCirculant v = Matrix.of fun i j ↦ v (i + j) := rfl

@[simp, grind =] theorem backCirculant_apply {R : Type*} {n : ℕ} (v : Fin n → R) (i j : Fin n) :
    backCirculant v i j = v (i + j) := rfl

@[grind =] theorem backCirculant_row_zero {R : Type*} {n : ℕ} [NeZero n] (v : Fin n → R)
    (j : Fin n) :
    backCirculant v 0 j = v j := by simp

/-- The map `backCirculant` is injective for every `n : ℕ`. -/
theorem backCirculant_injective {R : Type*} {n : ℕ} :
    Function.Injective (backCirculant : (Fin n → R) → Matrix (Fin n) (Fin n) R) := by
  cases n with
  | zero => intro u v h; ext i; exact Fin.elim0 i
  | succ m => intro u v h; ext j; simpa using congrArg (fun M ↦ M 0 j) h

@[simp] theorem backCirculant_inj {R : Type*} {n : ℕ} {u v : Fin n → R} :
    backCirculant u = backCirculant v ↔ u = v :=
  backCirculant_injective.eq_iff

theorem backCirculant_add {R : Type*} [Add R] {n : ℕ} (u v : Fin n → R) :
    backCirculant (u + v) = backCirculant u + backCirculant v := ext fun _ _ ↦ rfl

theorem backCirculant_sub {R : Type*} [Sub R] {n : ℕ} (u v : Fin n → R) :
    backCirculant (u - v) = backCirculant u - backCirculant v := ext fun _ _ ↦ rfl

theorem backCirculant_neg {R : Type*} [Neg R] {n : ℕ} (v : Fin n → R) :
    backCirculant (-v) = -backCirculant v := ext fun _ _ ↦ rfl

@[simp, grind =] theorem backCirculant_zero {R : Type*} [Zero R] {n : ℕ} :
    backCirculant (0 : Fin n → R) = 0 := ext fun _ _ ↦ rfl

theorem backCirculant_smul {S R : Type*} [SMul S R] {n : ℕ} (c : S) (v : Fin n → R) :
    backCirculant (c • v) = c • backCirculant v := ext fun _ _ ↦ rfl

theorem map_backCirculant {R S : Type*} {n : ℕ} (v : Fin n → R) (f : R → S) :
    (backCirculant v).map f = backCirculant (fun k ↦ f (v k)) := ext fun _ _ ↦ rfl

/-- An `n × n` matrix `B` is back-circulant if `B = backCirculant v` for some `v : Fin n → R`. -/
def IsBackCirculant {R : Type*} {n : ℕ} (B : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ v : Fin n → R, B = backCirculant v

theorem isBackCirculant_def {R : Type*} {n : ℕ} (B : Matrix (Fin n) (Fin n) R) :
    IsBackCirculant B = (∃ v : Fin n → R, B = backCirculant v) := rfl

@[simp, grind =] theorem isBackCirculant_iff {R : Type*} {n : ℕ} {B : Matrix (Fin n) (Fin n) R} :
    IsBackCirculant B ↔ ∃ v : Fin n → R, B = backCirculant v := Iff.rfl

/-- Every matrix `backCirculant v` satisfies `IsBackCirculant`. -/
theorem isBackCirculant_backCirculant {R : Type*} {n : ℕ} (v : Fin n → R) :
    IsBackCirculant (backCirculant v) := ⟨v, rfl⟩

/-- A nonempty back-circulant matrix is reconstructed from its zeroth row. -/
theorem backCirculant_row_zero_eq_self {R : Type*} {n : ℕ} [NeZero n]
    {B : Matrix (Fin n) (Fin n) R} (hB : IsBackCirculant B) :
    backCirculant (B 0) = B := by
  rcases hB with ⟨v, rfl⟩
  congr 1; ext j; exact backCirculant_row_zero v j

/-- For `n ≠ 0`, `B` is back-circulant if and only if `B i j = B 0 (i + j)` for all `i, j`. -/
theorem isBackCirculant_iff_apply_eq_zero_add {R : Type*} {n : ℕ} [NeZero n]
    {B : Matrix (Fin n) (Fin n) R} :
    IsBackCirculant B ↔ ∀ i j : Fin n, B i j = B 0 (i + j) := by
  constructor
  · rintro ⟨v, rfl⟩ i j
    rw [backCirculant_apply, backCirculant_row_zero]
  · intro h
    exact ⟨B 0, ext fun i j ↦ by rw [h i j, backCirculant_apply]⟩

private lemma fin_rev_eq_iff_add_eq_neg_one {n : ℕ} [NeZero n] (i j : Fin n) :
    j = Fin.rev i ↔ i + j = -1 := by
  cases n with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ m =>
    have hi : (i : ℕ) < m + 1 := i.isLt
    have hj : (j : ℕ) < m + 1 := j.isLt
    have hlast : (-1 : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := by
      symm
      apply eq_neg_of_add_eq_zero_left
      cases m with
      | zero => ext; omega
      | succ k =>
        ext
        change (k + 1 + 1) % (k + 2) = 0
        exact Nat.mod_self (k + 2)
    rw [hlast, Fin.ext_iff, Fin.ext_iff, Fin.val_rev, Fin.val_add]
    dsimp only
    by_cases hlt : (i : ℕ) + (j : ℕ) < m + 1
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · rw [Nat.mod_eq_sub_mod (Nat.not_lt.mp hlt), Nat.mod_eq_of_lt (by omega)]; omega

/-- For `n ≠ 0`, the `(i, j)`-entry of `exchangeMatrix n R` is `1` when `i + j = -1` in `Fin n`
and `0` otherwise. -/
theorem exchangeMatrix_apply_eq_ite_add_eq_neg_one (n : ℕ) [NeZero n] (R : Type*)
    [Zero R] [One R] (i j : Fin n) :
    exchangeMatrix n R i j = if i + j = -1 then 1 else 0 := by
  rw [exchangeMatrix_apply]
  exact if_congr (fin_rev_eq_iff_add_eq_neg_one i j) rfl rfl

/-- For `n ≠ 0`, the `n × n` exchange matrix equals the back-circulant matrix generated by
`Pi.single (-1 : Fin n) 1`. -/
theorem exchangeMatrix_eq_backCirculant (n : ℕ) [NeZero n] (R : Type*) [Zero R] [One R] :
    exchangeMatrix n R = backCirculant (Pi.single (-1 : Fin n) (1 : R)) := by
  ext i j
  rw [exchangeMatrix_apply_eq_ite_add_eq_neg_one, backCirculant_apply, Pi.single_apply]

/-- For every `n ≠ 0` (including `n = 1`), the last entry `(0, n - 1)` of row `0` of
`exchangeMatrix n R` equals `1`. -/
theorem exchangeMatrix_row_zero_last (n : ℕ) [NeZero n] (R : Type*) [Zero R] [One R] :
    exchangeMatrix n R 0 ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ = 1 := by
  have hrev : (⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ : Fin n) = Fin.rev 0 := by
    ext; simp [Fin.val_rev]
  simp [exchangeMatrix_apply, hrev]

/-- For `n ≠ 0`, every entry `(0, j)` of `exchangeMatrix n R` strictly before the last column
`n - 1` equals `0`. -/
theorem exchangeMatrix_row_zero_of_lt (n : ℕ) [NeZero n] (R : Type*) [Zero R] [One R]
    {j : Fin n} (hj : (j : ℕ) < n - 1) :
    exchangeMatrix n R 0 j = 0 := by
  have hne : j ≠ Fin.rev 0 := by
    intro heq
    have hval := congrArg Fin.val heq
    simp only [Fin.val_rev, Fin.val_zero, zero_add] at hval
    omega
  simp [exchangeMatrix_apply, hne]

/-- Mapping a zero-and-one-preserving function across `exchangeMatrix n R` yields
`exchangeMatrix n S`. -/
theorem map_exchangeMatrix (n : ℕ) {R S : Type*} [Zero R] [One R] [Zero S] [One S]
    (f : R → S) (hf0 : f 0 = 0) (hf1 : f 1 = 1) :
    (exchangeMatrix n R).map f = exchangeMatrix n S := by
  ext i j
  simp only [map_apply, exchangeMatrix_apply]
  split_ifs <;> simp [hf0, hf1]

end Defs

/-! ### Circulant and back-circulant algebra -/

section Algebra

/-- Two nonempty row-circulant matrices with the same zeroth row are equal. -/
theorem eq_of_isRowCirculant_of_row_zero_eq {R : Type*} {n : ℕ} [NeZero n]
    {A₁ A₂ : Matrix (Fin n) (Fin n) R} (h₁ : IsRowCirculant A₁) (h₂ : IsRowCirculant A₂)
    (h0 : A₁ 0 = A₂ 0) :
    A₁ = A₂ := by
  rw [← rowCirculant_row_zero_eq_self h₁, ← rowCirculant_row_zero_eq_self h₂, h0]

/-- Two nonempty back-circulant matrices with the same zeroth row are equal. -/
theorem eq_of_isBackCirculant_of_row_zero_eq {R : Type*} {n : ℕ} [NeZero n]
    {B₁ B₂ : Matrix (Fin n) (Fin n) R} (h₁ : IsBackCirculant B₁) (h₂ : IsBackCirculant B₂)
    (h0 : B₁ 0 = B₂ 0) :
    B₁ = B₂ := by
  rw [← backCirculant_row_zero_eq_self h₁, ← backCirculant_row_zero_eq_self h₂, h0]

/-- The transpose of `rowCirculant a` is the row-circulant matrix generated by `fun k ↦ a (-k)`. -/
theorem transpose_rowCirculant_eq_rowCirculant_neg {R : Type*} {n : ℕ} (a : Fin n → R) :
    (rowCirculant a)ᵀ = rowCirculant (fun k ↦ a (-k)) := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ m => ext i j; simp [rowCirculant_apply]

/-- `rowCirculant a` is symmetric if and only if `a (-k) = a k` for all `k : Fin n`. -/
theorem isSymm_rowCirculant_iff {R : Type*} {n : ℕ} {a : Fin n → R} :
    (rowCirculant a).IsSymm ↔ ∀ k : Fin n, a (-k) = a k := by
  rw [IsSymm, transpose_rowCirculant_eq_rowCirculant_neg, rowCirculant_inj, funext_iff]

/-- For `n ≠ 0`, a row-circulant matrix `A` is symmetric if and only if `A 0 k = A 0 (-k)` for all
`k : Fin n`. -/
theorem IsRowCirculant.isSymm_iff {R : Type*} {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsRowCirculant A) :
    A.IsSymm ↔ ∀ k : Fin n, A 0 k = A 0 (-k) := by
  rcases hA with ⟨a, rfl⟩
  rw [isSymm_rowCirculant_iff]
  exact forall_congr' fun k ↦ by rw [rowCirculant_row_zero, rowCirculant_row_zero, eq_comm]

/-- Every back-circulant matrix `backCirculant v` is symmetric. -/
theorem isSymm_backCirculant {R : Type*} {n : ℕ} (v : Fin n → R) :
    (backCirculant v).IsSymm := by ext i j; simp [add_comm]

@[simp] theorem transpose_backCirculant {R : Type*} {n : ℕ} (v : Fin n → R) :
    (backCirculant v)ᵀ = backCirculant v := isSymm_backCirculant v

/-- Every matrix satisfying `IsBackCirculant` is symmetric. -/
theorem IsBackCirculant.isSymm {R : Type*} {n : ℕ} {B : Matrix (Fin n) (Fin n) R}
    (hB : IsBackCirculant B) : B.IsSymm := by
  rcases hB with ⟨v, rfl⟩; exact isSymm_backCirculant v

/-- The transpose of a row-circulant matrix is row-circulant. -/
theorem IsRowCirculant.transpose {R : Type*} {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : IsRowCirculant A) : IsRowCirculant Aᵀ := by
  rcases hA with ⟨a, rfl⟩
  rw [transpose_rowCirculant_eq_rowCirculant_neg]; exact isRowCirculant_rowCirculant _

theorem IsRowCirculant.add {R : Type*} [Add R] {n : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : IsRowCirculant A) (hB : IsRowCirculant B) : IsRowCirculant (A + B) := by
  rcases hA with ⟨a, rfl⟩; rcases hB with ⟨b, rfl⟩; exact ⟨a + b, (rowCirculant_add a b).symm⟩

theorem IsRowCirculant.sub {R : Type*} [Sub R] {n : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : IsRowCirculant A) (hB : IsRowCirculant B) : IsRowCirculant (A - B) := by
  rcases hA with ⟨a, rfl⟩; rcases hB with ⟨b, rfl⟩; exact ⟨a - b, (rowCirculant_sub a b).symm⟩

theorem IsRowCirculant.neg {R : Type*} [Neg R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : IsRowCirculant A) : IsRowCirculant (-A) := by
  rcases hA with ⟨a, rfl⟩; exact ⟨-a, (rowCirculant_neg a).symm⟩

theorem IsRowCirculant.smul {S R : Type*} [SMul S R] {n : ℕ} (c : S)
    {A : Matrix (Fin n) (Fin n) R} (hA : IsRowCirculant A) : IsRowCirculant (c • A) := by
  rcases hA with ⟨a, rfl⟩; exact ⟨c • a, (rowCirculant_smul c a).symm⟩

/-- Convolution formula for the product of two row-circulant matrices over any non-unital
non-associative semiring. -/
theorem rowCirculant_mul_rowCirculant {R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ}
    (a b : Fin n → R) :
    rowCirculant a * rowCirculant b =
      rowCirculant (fun k ↦ ∑ m : Fin n, a m * b (k - m)) := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ d =>
    ext i j
    rw [Matrix.mul_apply, rowCirculant_apply]
    refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun l ↦ ?_
    simp only [rowCirculant_apply, Equiv.subRight_apply]
    have hidx : j - l = j - i - (l - i) := by abel
    rw [hidx]

/-- Row-circulant matrices are closed under matrix multiplication over any non-unital
non-associative semiring. -/
theorem IsRowCirculant.mul {R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (hA : IsRowCirculant A) (hB : IsRowCirculant B) :
    IsRowCirculant (A * B) := by
  rcases hA with ⟨a, rfl⟩
  rcases hB with ⟨b, rfl⟩
  rw [rowCirculant_mul_rowCirculant]
  exact isRowCirculant_rowCirculant _

/-- Any two row-circulant matrices over a commutative semiring commute. -/
theorem IsRowCirculant.mul_comm {R : Type*} [CommSemiring R] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (hA : IsRowCirculant A) (hB : IsRowCirculant B) :
    A * B = B * A := by
  rcases hA with ⟨a, rfl⟩
  rcases hB with ⟨b, rfl⟩
  exact rowCirculant_mul_comm a b

/-- The product of a row-circulant matrix `rowCirculant a` and a back-circulant matrix
`backCirculant b` is the back-circulant matrix with first row
`fun k ↦ ∑ m : Fin n, a m * b (m + k)`. -/
theorem rowCirculant_mul_backCirculant {R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ}
    (a b : Fin n → R) :
    rowCirculant a * backCirculant b =
      backCirculant (fun k ↦ ∑ m : Fin n, a m * b (m + k)) := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ d =>
    ext i j
    rw [Matrix.mul_apply, backCirculant_apply]
    refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun l ↦ ?_
    simp only [rowCirculant_apply, backCirculant_apply, Equiv.subRight_apply]
    have hidx : l + j = l - i + (i + j) := by abel
    rw [hidx]

/-- The product `A * B` of a row-circulant matrix `A` and a back-circulant matrix `B` is
back-circulant. -/
theorem IsRowCirculant.mul_isBackCirculant {R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (hA : IsRowCirculant A) (hB : IsBackCirculant B) :
    IsBackCirculant (A * B) := by
  rcases hA with ⟨a, rfl⟩
  rcases hB with ⟨b, rfl⟩
  rw [rowCirculant_mul_backCirculant]
  exact isBackCirculant_backCirculant _

/-- Over any commutative semiring, `rowCirculant a * backCirculant b = backCirculant b *
(rowCirculant a)ᵀ`. -/
theorem rowCirculant_mul_backCirculant_eq_mul_transpose {R : Type*} [CommSemiring R] {n : ℕ}
    (a b : Fin n → R) :
    rowCirculant a * backCirculant b = backCirculant b * (rowCirculant a)ᵀ := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ d =>
    rw [rowCirculant_mul_backCirculant]
    ext i j
    rw [backCirculant_apply, Matrix.mul_apply]
    symm
    refine Fintype.sum_equiv (Equiv.subRight j) _ _ fun l ↦ ?_
    simp only [backCirculant_apply, transpose_apply, rowCirculant_apply, Equiv.subRight_apply]
    have hidx : i + l = l - j + (i + j) := by abel
    rw [hidx, mul_comm]

/-- Over any commutative semiring, if `A` is row-circulant and `B` is back-circulant, then
`A * B = B * Aᵀ`. -/
theorem IsRowCirculant.mul_eq_mul_transpose_of_isBackCirculant {R : Type*} [CommSemiring R]
    {n : ℕ} {A B : Matrix (Fin n) (Fin n) R} (hA : IsRowCirculant A) (hB : IsBackCirculant B) :
    A * B = B * Aᵀ := by
  rcases hA with ⟨a, rfl⟩
  rcases hB with ⟨b, rfl⟩
  exact rowCirculant_mul_backCirculant_eq_mul_transpose a b

/-- Over any commutative semiring, every symmetric row-circulant matrix commutes with every
back-circulant matrix. -/
theorem IsRowCirculant.commute_of_isSymm_of_isBackCirculant {R : Type*} [CommSemiring R]
    {n : ℕ} {A B : Matrix (Fin n) (Fin n) R} (hA : IsRowCirculant A) (hsym : A.IsSymm)
    (hB : IsBackCirculant B) :
    Commute A B := by
  change A * B = B * A
  rw [hA.mul_eq_mul_transpose_of_isBackCirculant hB, hsym.eq]

/-- Equality form of `IsRowCirculant.commute_of_isSymm_of_isBackCirculant`. -/
theorem IsRowCirculant.mul_comm_of_isSymm_of_isBackCirculant {R : Type*} [CommSemiring R]
    {n : ℕ} {A B : Matrix (Fin n) (Fin n) R} (hA : IsRowCirculant A) (hsym : A.IsSymm)
    (hB : IsBackCirculant B) :
    A * B = B * A :=
  (hA.commute_of_isSymm_of_isBackCirculant hsym hB).eq

/-- Sharpness of the symmetry hypothesis in `IsRowCirculant.commute_of_isSymm_of_isBackCirculant`:
there exists a `(±1)`-valued `3 × 3` row-circulant integer matrix that does not commute with
`exchangeMatrix 3 ℤ`. -/
theorem exists_isRowCirculant_not_commute_exchangeMatrix :
    ∃ A : Matrix (Fin 3) (Fin 3) ℤ,
      IsRowCirculant A ∧ A * exchangeMatrix 3 ℤ ≠ exchangeMatrix 3 ℤ * A := by
  refine ⟨rowCirculant ![1, 1, -1], isRowCirculant_rowCirculant _, ?_⟩
  intro hcomm
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ ↦ M 0 0) hcomm
  rw [mul_exchangeMatrix, exchangeMatrix_mul] at h00
  simp only [submatrix_apply, id_eq, rowCirculant_apply] at h00
  revert h00
  decide

end Algebra

/-! ### Exchange involution and additive automorphism twist -/

section ExchangeAndAut

/-- The `n × n` exchange matrix `exchangeMatrix n R` is back-circulant for every `n : ℕ`. -/
theorem isBackCirculant_exchangeMatrix (n : ℕ) (R : Type*) [Zero R] [One R] :
    IsBackCirculant (exchangeMatrix n R) := by
  cases n with
  | zero =>
    refine ⟨0, ?_⟩
    ext i
    exact Fin.elim0 i
  | succ m =>
    exact ⟨Pi.single (-1 : Fin (m + 1)) (1 : R), exchangeMatrix_eq_backCirculant (m + 1) R⟩

/-- The `n × n` exchange matrix is symmetric. -/
theorem isSymm_exchangeMatrix (n : ℕ) (R : Type*) [Zero R] [One R] :
    (exchangeMatrix n R).IsSymm :=
  exchangeMatrix_transpose n R

/-- Orthogonality of the exchange matrix: `exchangeMatrix n R * (exchangeMatrix n R)ᵀ = 1`. -/
theorem exchangeMatrix_mul_transpose (n : ℕ) (R : Type*) [NonAssocSemiring R] :
    exchangeMatrix n R * (exchangeMatrix n R)ᵀ = 1 := by
  rw [exchangeMatrix_transpose, exchangeMatrix_mul_exchangeMatrix]

/-- Right-multiplying by `exchangeMatrix n R` preserves the Gram product `A * Aᵀ`. -/
theorem mul_exchangeMatrix_mul_transpose_self {m n : ℕ} {R : Type*} [NonAssocSemiring R]
    (A : Matrix (Fin m) (Fin n) R) :
    (A * exchangeMatrix n R) * (A * exchangeMatrix n R)ᵀ = A * Aᵀ := by
  rw [mul_exchangeMatrix]
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq]
  exact Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ rfl

/-- Right-multiplying a row-circulant matrix by `exchangeMatrix n R` yields a back-circulant
matrix. -/
theorem isBackCirculant_mul_exchangeMatrix {n : ℕ} {R : Type*} [NonAssocSemiring R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsRowCirculant A) :
    IsBackCirculant (A * exchangeMatrix n R) :=
  hA.mul_isBackCirculant (isBackCirculant_exchangeMatrix n R)

/-- Right-multiplying any row-circulant matrix by `exchangeMatrix n R` produces a symmetric
matrix, even when `A` itself is not symmetric. -/
theorem isSymm_mul_exchangeMatrix_of_isRowCirculant {n : ℕ} {R : Type*} [NonAssocSemiring R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsRowCirculant A) :
    (A * exchangeMatrix n R).IsSymm :=
  (isBackCirculant_mul_exchangeMatrix hA).isSymm

/-- Amicability of `A * exchangeMatrix n R` with any symmetric row-circulant matrix `B`:
`(A * exchangeMatrix n R) * Bᵀ = B * (A * exchangeMatrix n R)ᵀ`. -/
theorem mul_exchangeMatrix_mul_transpose_eq_of_isRowCirculant_of_isSymm {n : ℕ} {R : Type*}
    [CommSemiring R] {A B : Matrix (Fin n) (Fin n) R} (hA : IsRowCirculant A)
    (hB : IsRowCirculant B) (hBsym : B.IsSymm) :
    (A * exchangeMatrix n R) * Bᵀ = B * (A * exchangeMatrix n R)ᵀ := by
  rw [hBsym.eq, (isSymm_mul_exchangeMatrix_of_isRowCirculant hA).eq]
  exact (hB.mul_comm_of_isSymm_of_isBackCirculant hBsym
    (isBackCirculant_mul_exchangeMatrix hA)).symm

/-- Simultaneous row and column reindexing `X^\sigma = [X (σ i) (σ j)]` of an `n × n` matrix by an
additive automorphism `σ : AddAut (Fin n)`. -/
def addAutSubmatrix {R : Type*} {n : ℕ} (σ : AddAut (Fin n)) (X : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  X.submatrix σ σ

theorem addAutSubmatrix_def {R : Type*} {n : ℕ} (σ : AddAut (Fin n))
    (X : Matrix (Fin n) (Fin n) R) :
    addAutSubmatrix σ X = X.submatrix σ σ := rfl

@[simp, grind =]
theorem addAutSubmatrix_apply {R : Type*} {n : ℕ} (σ : AddAut (Fin n))
    (X : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    addAutSubmatrix σ X i j = X (σ i) (σ j) := rfl

@[simp] theorem addAutSubmatrix_refl {R : Type*} {n : ℕ} (X : Matrix (Fin n) (Fin n) R) :
    addAutSubmatrix (AddEquiv.refl (Fin n)) X = X := ext fun _ _ ↦ rfl

/-- Composition law for `addAutSubmatrix` along `AddEquiv.trans`. -/
theorem addAutSubmatrix_trans {R : Type*} {n : ℕ} (σ τ : AddAut (Fin n))
    (X : Matrix (Fin n) (Fin n) R) :
    addAutSubmatrix (σ.trans τ) X = addAutSubmatrix σ (addAutSubmatrix τ X) := ext fun _ _ ↦ rfl

@[simp] theorem addAutSubmatrix_zero {R : Type*} [Zero R] {n : ℕ} (σ : AddAut (Fin n)) :
    addAutSubmatrix σ (0 : Matrix (Fin n) (Fin n) R) = 0 := ext fun _ _ ↦ rfl

@[simp] theorem addAutSubmatrix_one {R : Type*} [Zero R] [One R] {n : ℕ} (σ : AddAut (Fin n)) :
    addAutSubmatrix σ (1 : Matrix (Fin n) (Fin n) R) = 1 := submatrix_one_equiv σ.toEquiv

theorem addAutSubmatrix_add {R : Type*} [Add R] {n : ℕ} (σ : AddAut (Fin n))
    (X Y : Matrix (Fin n) (Fin n) R) :
    addAutSubmatrix σ (X + Y) = addAutSubmatrix σ X + addAutSubmatrix σ Y := ext fun _ _ ↦ rfl

theorem addAutSubmatrix_sub {R : Type*} [Sub R] {n : ℕ} (σ : AddAut (Fin n))
    (X Y : Matrix (Fin n) (Fin n) R) :
    addAutSubmatrix σ (X - Y) = addAutSubmatrix σ X - addAutSubmatrix σ Y := ext fun _ _ ↦ rfl

theorem addAutSubmatrix_neg {R : Type*} [Neg R] {n : ℕ} (σ : AddAut (Fin n))
    (X : Matrix (Fin n) (Fin n) R) :
    addAutSubmatrix σ (-X) = -addAutSubmatrix σ X := ext fun _ _ ↦ rfl

theorem addAutSubmatrix_smul {S R : Type*} [SMul S R] {n : ℕ} (σ : AddAut (Fin n))
    (c : S) (X : Matrix (Fin n) (Fin n) R) :
    addAutSubmatrix σ (c • X) = c • addAutSubmatrix σ X := ext fun _ _ ↦ rfl

/-- `addAutSubmatrix σ` preserves matrix multiplication. -/
theorem addAutSubmatrix_mul {R : Type*} [Mul R] [AddCommMonoid R] {n : ℕ} (σ : AddAut (Fin n))
    (X Y : Matrix (Fin n) (Fin n) R) :
    addAutSubmatrix σ (X * Y) = addAutSubmatrix σ X * addAutSubmatrix σ Y :=
  (submatrix_mul_equiv X Y σ σ.toEquiv σ).symm

/-- `addAutSubmatrix σ` commutes with matrix transposition. -/
theorem addAutSubmatrix_transpose {R : Type*} {n : ℕ} (σ : AddAut (Fin n))
    (X : Matrix (Fin n) (Fin n) R) :
    addAutSubmatrix σ Xᵀ = (addAutSubmatrix σ X)ᵀ := ext fun _ _ ↦ rfl

/-- `addAutSubmatrix σ X` is symmetric if and only if `X` is symmetric. -/
@[simp]
theorem addAutSubmatrix_isSymm_iff {R : Type*} {n : ℕ} (σ : AddAut (Fin n))
    {X : Matrix (Fin n) (Fin n) R} :
    (addAutSubmatrix σ X).IsSymm ↔ X.IsSymm := by
  constructor
  · intro h
    have h' : (addAutSubmatrix σ.symm (addAutSubmatrix σ X)).IsSymm := by
      rw [IsSymm, ← addAutSubmatrix_transpose, h.eq]
    simpa [← addAutSubmatrix_trans] using h'
  · intro h
    rw [IsSymm, ← addAutSubmatrix_transpose, h.eq]

/-- Reindexing `rowCirculant a` by `σ : AddAut (Fin n)` yields `rowCirculant (a ∘ σ)`. -/
@[simp] theorem addAutSubmatrix_rowCirculant {R : Type*} {n : ℕ} (σ : AddAut (Fin n))
    (a : Fin n → R) :
    addAutSubmatrix σ (rowCirculant a) = rowCirculant (a ∘ σ) := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ m =>
    ext i j; simp [addAutSubmatrix_apply, rowCirculant_apply, Function.comp_apply, map_sub]

/-- `IsRowCirculant` is invariant under `addAutSubmatrix σ`. -/
theorem IsRowCirculant.addAutSubmatrix {R : Type*} {n : ℕ} (σ : AddAut (Fin n))
    {X : Matrix (Fin n) (Fin n) R} (hX : IsRowCirculant X) :
    IsRowCirculant (Matrix.addAutSubmatrix σ X) := by
  rcases hX with ⟨a, rfl⟩; rw [addAutSubmatrix_rowCirculant]; exact isRowCirculant_rowCirculant _

/-- Reindexing `backCirculant v` by `σ : AddAut (Fin n)` yields `backCirculant (v ∘ σ)`. -/
@[simp] theorem addAutSubmatrix_backCirculant {R : Type*} {n : ℕ} (σ : AddAut (Fin n))
    (v : Fin n → R) :
    addAutSubmatrix σ (backCirculant v) = backCirculant (v ∘ σ) := by
  ext i j; simp [addAutSubmatrix_apply, backCirculant_apply, Function.comp_apply, map_add]

/-- `IsBackCirculant` is invariant under `addAutSubmatrix σ`. -/
theorem IsBackCirculant.addAutSubmatrix {R : Type*} {n : ℕ} (σ : AddAut (Fin n))
    {B : Matrix (Fin n) (Fin n) R} (hB : IsBackCirculant B) :
    IsBackCirculant (Matrix.addAutSubmatrix σ B) := by
  rcases hB with ⟨v, rfl⟩; rw [addAutSubmatrix_backCirculant]; exact isBackCirculant_backCirculant _

/-- Canonical isomorphism between the additive automorphism groups `AddAut (ZMod n)` and
`AddAut (Fin n)` induced by `ZMod.finEquiv n`. -/
def zmodAddAutEquivFin (n : ℕ) [NeZero n] : AddAut (ZMod n) ≃+ AddAut (Fin n) :=
  AddAut.congr (ZMod.finEquiv n).symm.toAddEquiv

theorem zmodAddAutEquivFin_def (n : ℕ) [NeZero n] :
    zmodAddAutEquivFin n = AddAut.congr (ZMod.finEquiv n).symm.toAddEquiv := rfl

@[simp] theorem zmodAddAutEquivFin_apply (n : ℕ) [NeZero n] (σ : AddAut (ZMod n)) (i : Fin n) :
    zmodAddAutEquivFin n σ i = (ZMod.finEquiv n).symm (σ (ZMod.finEquiv n i)) := rfl

@[simp] theorem zmodAddAutEquivFin_symm_apply (n : ℕ) [NeZero n] (τ : AddAut (Fin n)) (x : ZMod n) :
    (zmodAddAutEquivFin n).symm τ x = ZMod.finEquiv n (τ ((ZMod.finEquiv n).symm x)) := rfl

end ExchangeAndAut

/-! ### Cosine Gram eigenvalues and odd-order row-sum congruence -/

section CosineSpectrum

/-- Periodic row inner product `p_k(X) = ∑ j : Fin n, X 0 j * X k j` between row `0` and row `k`
of an `n × n` matrix `X`. -/
def circulantAutocorr {R : Type*} [Semiring R] {n : ℕ} [NeZero n]
    (X : Matrix (Fin n) (Fin n) R) (k : Fin n) : R :=
  ∑ j : Fin n, X 0 j * X k j

theorem circulantAutocorr_def {R : Type*} [Semiring R] {n : ℕ} [NeZero n]
    (X : Matrix (Fin n) (Fin n) R) (k : Fin n) :
    circulantAutocorr X k = ∑ j : Fin n, X 0 j * X k j := rfl

/-- `circulantAutocorr X k` equals entry `(0, k)` of the Gram matrix `X * Xᵀ`. -/
theorem circulantAutocorr_eq_mul_transpose_zero {R : Type*} [Semiring R] {n : ℕ} [NeZero n]
    (X : Matrix (Fin n) (Fin n) R) (k : Fin n) :
    circulantAutocorr X k = (X * Xᵀ) 0 k := rfl

/-- Periodic autocorrelation of `rowCirculant a` at shift `k`. -/
@[simp, grind =]
theorem circulantAutocorr_rowCirculant {R : Type*} [Semiring R] {n : ℕ} [NeZero n]
    (a : Fin n → R) (k : Fin n) :
    circulantAutocorr (rowCirculant a) k = ∑ j : Fin n, a j * a (j - k) := by
  simp [circulantAutocorr_def, rowCirculant_apply]

/-- Over a commutative semiring, the periodic autocorrelation of a row-circulant matrix is even:
`circulantAutocorr X (-k) = circulantAutocorr X k`. -/
theorem circulantAutocorr_neg_eq {R : Type*} [CommSemiring R] {n : ℕ} [NeZero n]
    {X : Matrix (Fin n) (Fin n) R} (hX : IsRowCirculant X) (k : Fin n) :
    circulantAutocorr X (-k) = circulantAutocorr X k := by
  rcases hX with ⟨a, rfl⟩
  rw [circulantAutocorr_rowCirculant, circulantAutocorr_rowCirculant]
  refine Fintype.sum_equiv (Equiv.addRight k) _ _ fun j ↦ ?_
  change a j * a (j - (-k)) = a (j + k) * a (j + k - k)
  rw [sub_neg_eq_add, add_sub_cancel_right, mul_comm]

/-- The sum of all periodic autocorrelations of `rowCirculant a` equals the square of its row
sum `(∑ j, a j) ^ 2`. -/
theorem sum_circulantAutocorr_rowCirculant {R : Type*} [Semiring R] {n : ℕ} [NeZero n]
    (a : Fin n → R) :
    ∑ k : Fin n, circulantAutocorr (rowCirculant a) k = (∑ j : Fin n, a j) ^ 2 := by
  simp_rw [circulantAutocorr_rowCirculant]
  rw [Finset.sum_comm]
  have hinner : ∀ j : Fin n, ∑ k : Fin n, a j * a (j - k) = a j * ∑ m : Fin n, a m := by
    intro j
    rw [← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.subLeft j) _ _ fun k ↦ rfl
  simp_rw [hinner, ← Finset.sum_mul, sq]

/-- The `m`-th complex `n`-th root of unity `exp(2πi m / n)`. -/
noncomputable def fourierRoot (n : ℕ) (m : Fin n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m : ℕ) / (n : ℂ))

theorem fourierRoot_def (n : ℕ) (m : Fin n) :
    fourierRoot n m = Complex.exp (2 * Real.pi * Complex.I * (m : ℕ) / (n : ℂ)) := rfl

@[simp, grind =] theorem fourierRoot_zero (n : ℕ) [NeZero n] : fourierRoot n 0 = 1 := by
  simp [fourierRoot_def]

/-- `fourierRoot n m` equals the `m`-th power of the fundamental root `exp(2πi / n)`. -/
theorem fourierRoot_eq_exp_pow (n : ℕ) (m : Fin n) :
    fourierRoot n m = Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) ^ (m : ℕ) := by
  rw [fourierRoot_def, ← Complex.exp_natCast_mul]; congr 1; ring

/-- For `n ≠ 0`, `exp(2πi / n)` is a primitive `n`-th root of unity in `ℂ`. -/
theorem isPrimitiveRoot_fourierRoot (n : ℕ) [NeZero n] :
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))) n :=
  Complex.isPrimitiveRoot_exp n (NeZero.ne n)

/-- For `n ≠ 0`, `fourierRoot n m` is a primitive `n`-th root of unity if and only if `m` is
coprime to `n`. -/
theorem isPrimitiveRoot_fourierRoot_iff {n : ℕ} [NeZero n] (m : Fin n) :
    IsPrimitiveRoot (fourierRoot n m) n ↔ (m : ℕ).Coprime n := by
  rw [fourierRoot_eq_exp_pow]
  exact (isPrimitiveRoot_fourierRoot n).pow_iff_coprime (NeZero.pos n) (m : ℕ)

/-- Every `fourierRoot n m` satisfies `(fourierRoot n m) ^ n = 1`. -/
theorem fourierRoot_pow_nat_eq_one (n : ℕ) (m : Fin n) :
    (fourierRoot n m) ^ n = 1 := by
  cases n with
  | zero => exact pow_zero _
  | succ d =>
    rw [fourierRoot_eq_exp_pow, ← pow_mul, mul_comm (m : ℕ) (d + 1), pow_mul,
      (isPrimitiveRoot_fourierRoot (d + 1)).pow_eq_one, one_pow]

/-- The `m`-th complex Fourier vector `k ↦ (fourierRoot n m) ^ k` on `Fin n`. -/
noncomputable def fourierVec (n : ℕ) (m : Fin n) : Fin n → ℂ :=
  fun k ↦ (fourierRoot n m) ^ (k : ℕ)

theorem fourierVec_def (n : ℕ) (m : Fin n) :
    fourierVec n m = fun k : Fin n ↦ (fourierRoot n m) ^ (k : ℕ) := rfl

@[simp, grind =] theorem fourierVec_apply (n : ℕ) (m k : Fin n) :
    fourierVec n m k = (fourierRoot n m) ^ (k : ℕ) := rfl

/-- `fourierVec n m` is an eigenvector of `rowCirculant a` over `ℂ` with eigenvalue
`∑ k : Fin n, a k * (fourierRoot n m) ^ (k : ℕ)`. -/
theorem rowCirculant_mulVec_fourierVec {n : ℕ} (a : Fin n → ℂ) (m : Fin n) :
    rowCirculant a *ᵥ fourierVec n m =
      (∑ k : Fin n, a k * (fourierRoot n m) ^ (k : ℕ)) • fourierVec n m := by
  rw [fourierVec_def, rowCirculant_mulVec_pow (fourierRoot_pow_nat_eq_one n m) a,
    eval_circulantPoly]

private lemma det_transpose_vandermonde_fourierRoot_ne_zero (n : ℕ) [NeZero n] :
    ((Matrix.vandermonde (fourierRoot n))ᵀ).det ≠ 0 := by
  rw [det_transpose]
  refine det_vandermonde_ne_zero_iff.mpr fun i j hij ↦ ?_
  rw [fourierRoot_eq_exp_pow, fourierRoot_eq_exp_pow] at hij
  exact Fin.ext ((isPrimitiveRoot_fourierRoot n).pow_inj i.isLt j.isLt hij)

/-- For `n ≠ 0`, the Fourier vectors `{fourierVec n m}_{m : Fin n}` are linearly independent over
`ℂ`. -/
theorem linearIndependent_fourierVec (n : ℕ) [NeZero n] :
    LinearIndependent ℂ (fourierVec n) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let V : Matrix (Fin n) (Fin n) ℂ := (Matrix.vandermonde (fourierRoot n))ᵀ
  have hVc : V *ᵥ c = 0 := by
    ext k
    have hk := congrFun hc k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, fourierVec_apply] at hk
    simp only [V, mulVec, dotProduct, transpose_apply, vandermonde_apply, Pi.zero_apply]
    rw [← hk]
    exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  have hV_inv : V⁻¹ * V = 1 :=
    nonsing_inv_mul V (isUnit_iff_ne_zero.mpr (det_transpose_vandermonde_fourierRoot_ne_zero n))
  have hc0 : c = 0 := by
    calc c = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ c := (one_mulVec c).symm
      _ = (V⁻¹ * V) *ᵥ c := by rw [hV_inv]
      _ = V⁻¹ *ᵥ (V *ᵥ c) := (mulVec_mulVec c V⁻¹ V).symm
      _ = 0 := by rw [hVc, mulVec_zero]
  intro m; simp [hc0]

/-- For `n ≠ 0`, the Fourier vectors `{fourierVec n m}_{m : Fin n}` span the entire space
`Fin n → ℂ`. -/
theorem span_fourierVec_eq_top (n : ℕ) [NeZero n] :
    Submodule.span ℂ (Set.range (fourierVec n)) = ⊤ := by
  rw [eq_top_iff]
  intro w hw
  let V : Matrix (Fin n) (Fin n) ℂ := (Matrix.vandermonde (fourierRoot n))ᵀ
  have hVV : V * V⁻¹ = 1 :=
    mul_nonsing_inv V (isUnit_iff_ne_zero.mpr (det_transpose_vandermonde_fourierRoot_ne_zero n))
  let c : Fin n → ℂ := V⁻¹ *ᵥ w
  have hw_eq : w = ∑ m : Fin n, c m • fourierVec n m := by
    have hVc : V *ᵥ c = w := by change V *ᵥ (V⁻¹ *ᵥ w) = w; rw [mulVec_mulVec, hVV, one_mulVec]
    ext k
    have hk := congrFun hVc.symm k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, fourierVec_apply]
    simp only [V, mulVec, dotProduct, transpose_apply, vandermonde_apply] at hk
    rw [hk]
    exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  rw [hw_eq]
  exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)

/-- Cosine eigenvalue functional `λ_m(X) = ∑ k : Fin n, p_k(X) cos(2mkπ / n)` associated to the
Gram matrix `X * Xᵀ` of a real `n × n` matrix `X`. -/
noncomputable def circulantGramEigenvalue {n : ℕ} [NeZero n] (X : Matrix (Fin n) (Fin n) ℝ)
    (m : Fin n) : ℝ :=
  ∑ k : Fin n, circulantAutocorr X k * Real.cos (2 * (m : ℕ) * (k : ℕ) * Real.pi / (n : ℝ))

theorem circulantGramEigenvalue_def {n : ℕ} [NeZero n] (X : Matrix (Fin n) (Fin n) ℝ)
    (m : Fin n) :
    circulantGramEigenvalue X m =
      ∑ k : Fin n,
        circulantAutocorr X k * Real.cos (2 * (m : ℕ) * (k : ℕ) * Real.pi / (n : ℝ)) := rfl

private lemma fourierRoot_pow_eq_exp_mul_I (n : ℕ) (m k : Fin n) :
    (fourierRoot n m) ^ (k : ℕ) =
      Complex.exp (((2 * (m : ℕ) * (k : ℕ) * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
  rw [fourierRoot_def, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

private lemma fourierRoot_pow_re (n : ℕ) (m k : Fin n) :
    ((fourierRoot n m) ^ (k : ℕ)).re =
      Real.cos (2 * (m : ℕ) * (k : ℕ) * Real.pi / (n : ℝ)) := by
  rw [fourierRoot_pow_eq_exp_mul_I, Complex.exp_ofReal_mul_I_re]

private lemma fourierRoot_pow_neg_eq_star {n : ℕ} [NeZero n] (m k : Fin n) :
    (fourierRoot n m) ^ ((-k : Fin n) : ℕ) = star ((fourierRoot n m) ^ (k : ℕ)) := by
  let ω : ℂ := fourierRoot n m
  have hω_pow : ω ^ n = 1 := fourierRoot_pow_nat_eq_one n m
  have hmul_neg : ω ^ (k : ℕ) * ω ^ ((-k : Fin n) : ℕ) = 1 := by
    have hmod : ∀ t : ℕ, ω ^ (t % n) = ω ^ t := by
      intro t
      conv_rhs => rw [← Nat.div_add_mod t n]
      rw [pow_add, pow_mul, hω_pow, one_pow, one_mul]
    rw [← pow_add, ← hmod, ← Fin.val_add, add_neg_cancel, Fin.val_zero, pow_zero]
  have hω_unit : ω * star ω = 1 := by
    have hθ : ω = Complex.exp (((2 * Real.pi * (m : ℕ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
      dsimp only [ω]
      rw [fourierRoot_def]
      congr 1
      push_cast
      ring
    rw [hθ, Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero]
  have hmul_star : ω ^ (k : ℕ) * star (ω ^ (k : ℕ)) = 1 := by
    rw [star_pow, ← mul_pow, hω_unit, one_pow]
  calc ω ^ ((-k : Fin n) : ℕ)
      = ω ^ ((-k : Fin n) : ℕ) * (ω ^ (k : ℕ) * star (ω ^ (k : ℕ))) := by rw [hmul_star, mul_one]
    _ = (ω ^ (k : ℕ) * ω ^ ((-k : Fin n) : ℕ)) * star (ω ^ (k : ℕ)) := by ring
    _ = star (ω ^ (k : ℕ)) := by rw [hmul_neg, one_mul]

private lemma rowCirculant_mul_transpose_complex_mulVec_fourierVec {n : ℕ} [NeZero n]
    (x : Fin n → ℝ) (m : Fin n) :
    (rowCirculant x * (rowCirculant x)ᵀ).map Complex.ofReal *ᵥ fourierVec n m =
      (Complex.normSq (∑ k : Fin n, (x k : ℂ) * (fourierRoot n m) ^ (k : ℕ)) : ℂ) •
        fourierVec n m := by
  let S : ℂ := ∑ k : Fin n, (x k : ℂ) * (fourierRoot n m) ^ (k : ℕ)
  let xc : Fin n → ℂ := fun k ↦ (x k : ℂ)
  have hmap_mul :
      (rowCirculant x * (rowCirculant x)ᵀ).map Complex.ofReal =
        rowCirculant xc * (rowCirculant xc)ᵀ := by
    ext i j
    simp [Matrix.mul_apply, xc]
  have htr_eig : (rowCirculant xc)ᵀ *ᵥ fourierVec n m = star S • fourierVec n m := by
    rw [transpose_rowCirculant_eq_rowCirculant_neg, rowCirculant_mulVec_fourierVec]
    congr 1
    have hreidx :
        ∑ k : Fin n, xc (-k) * (fourierRoot n m) ^ (k : ℕ) =
          ∑ k : Fin n, xc k * (fourierRoot n m) ^ ((-k : Fin n) : ℕ) :=
      Fintype.sum_equiv (Equiv.neg (Fin n)) _ _ fun k ↦ by simp
    rw [hreidx]
    simp only [fourierRoot_pow_neg_eq_star, S, star_sum, star_mul', xc, Complex.star_def,
      Complex.conj_ofReal]
  rw [hmap_mul, ← mulVec_mulVec, htr_eig, mulVec_smul, rowCirculant_mulVec_fourierVec]
  change star S • (S • fourierVec n m) = (Complex.normSq S : ℂ) • fourierVec n m
  rw [smul_smul, mul_comm (star S) S, Complex.star_def, Complex.mul_conj]

/-- **Cosine Gram eigenvalue identity**: for any real vector `x : Fin n → ℝ` (`n ≠ 0`) and
frequency `m : Fin n`, the cosine sum `circulantGramEigenvalue (rowCirculant x) m` equals
`Complex.normSq (∑ k : Fin n, (x k : ℂ) * (fourierRoot n m) ^ (k : ℕ))`. -/
theorem circulantGramEigenvalue_rowCirculant_eq_normSq {n : ℕ} [NeZero n]
    (x : Fin n → ℝ) (m : Fin n) :
    circulantGramEigenvalue (rowCirculant x) m =
      Complex.normSq (∑ k : Fin n, (x k : ℂ) * (fourierRoot n m) ^ (k : ℕ)) := by
  let G : Matrix (Fin n) (Fin n) ℝ := rowCirculant x * (rowCirculant x)ᵀ
  let p : Fin n → ℝ := circulantAutocorr (rowCirculant x)
  have hG_circ : IsRowCirculant G :=
    (isRowCirculant_rowCirculant x).mul (isRowCirculant_rowCirculant x).transpose
  have hG_eq : G = rowCirculant p := (rowCirculant_row_zero_eq_self hG_circ).symm
  have heig1 := congrFun (rowCirculant_mul_transpose_complex_mulVec_fourierVec x m) 0
  have heig2 : (G.map Complex.ofReal *ᵥ fourierVec n m) 0 =
      ∑ k : Fin n, (p k : ℂ) * (fourierRoot n m) ^ (k : ℕ) := by
    conv_lhs => rw [hG_eq, map_rowCirculant]
    have h := congrFun (rowCirculant_mulVec_fourierVec (fun k ↦ (p k : ℂ)) m) 0
    simpa [fourierVec_apply] using h
  have hceq :
      (Complex.normSq (∑ k : Fin n, (x k : ℂ) * (fourierRoot n m) ^ (k : ℕ)) : ℂ) =
        ∑ k : Fin n, (p k : ℂ) * (fourierRoot n m) ^ (k : ℕ) := by
    have h1 : (G.map Complex.ofReal *ᵥ fourierVec n m) 0 =
        (Complex.normSq (∑ k : Fin n, (x k : ℂ) * (fourierRoot n m) ^ (k : ℕ)) : ℂ) := by
      simpa [G, fourierVec_apply] using heig1
    exact h1.symm.trans heig2
  have hre := congrArg Complex.re hceq
  simp only [Complex.ofReal_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_im, zero_mul,
    sub_zero, fourierRoot_pow_re, p] at hre
  exact hre.symm

/-- Every Fourier vector `fourierVec n m` is an eigenvector of the complexified Gram matrix
`(rowCirculant x * (rowCirculant x)ᵀ).map Complex.ofReal` with real eigenvalue
`circulantGramEigenvalue (rowCirculant x) m`. -/
theorem rowCirculant_mul_transpose_mulVec_fourierVec {n : ℕ} [NeZero n]
    (x : Fin n → ℝ) (m : Fin n) :
    (rowCirculant x * (rowCirculant x)ᵀ).map Complex.ofReal *ᵥ fourierVec n m =
      (circulantGramEigenvalue (rowCirculant x) m : ℂ) • fourierVec n m := by
  rw [circulantGramEigenvalue_rowCirculant_eq_normSq]
  exact rowCirculant_mul_transpose_complex_mulVec_fourierVec x m

/-- All Gram eigenvalues `circulantGramEigenvalue (rowCirculant x) m` of a real row-circulant
matrix are nonnegative. -/
theorem circulantGramEigenvalue_rowCirculant_nonneg {n : ℕ} [NeZero n]
    (x : Fin n → ℝ) (m : Fin n) :
    0 ≤ circulantGramEigenvalue (rowCirculant x) m := by
  rw [circulantGramEigenvalue_rowCirculant_eq_normSq]
  exact Complex.normSq_nonneg _

/-- At frequency `m = 0`, `circulantGramEigenvalue (rowCirculant x) 0` equals `(∑ k, x k) ^ 2`. -/
@[simp, grind =]
theorem circulantGramEigenvalue_rowCirculant_zero {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    circulantGramEigenvalue (rowCirculant x) 0 = (∑ k : Fin n, x k) ^ 2 := by
  have hcos : ∀ k : Fin n,
      circulantAutocorr (rowCirculant x) k *
        Real.cos (2 * ((0 : Fin n) : ℕ) * (k : ℕ) * Real.pi / (n : ℝ)) =
      circulantAutocorr (rowCirculant x) k := fun k ↦ by simp
  rw [circulantGramEigenvalue_def, Finset.sum_congr rfl fun k _ ↦ hcos k,
    sum_circulantAutocorr_rowCirculant]

/-- **Odd-order symmetric `(±1)` row-sum congruence**: if `n` is odd and `rowCirculant b` is a
symmetric `(±1)`-valued integer row-circulant matrix normalized by `b 0 = 1`, then its row sum
satisfies `(∑ k : Fin n, b k) ≡ n [ZMOD 4]`. -/
theorem rowSum_rowCirculant_int_modEq_four_of_isSymm {n : ℕ} [NeZero n] (hn : Odd n)
    {b : Fin n → ℤ} (hpm : ∀ k, b k = 1 ∨ b k = -1)
    (hsym : (rowCirculant b).IsSymm) (hb0 : b 0 = 1) :
    (∑ k : Fin n, b k) ≡ (n : ℤ) [ZMOD 4] := by
  rcases hn with ⟨m, hm⟩
  have hsym_apply : ∀ k : Fin n, b (-k) = b k := isSymm_rowCirculant_iff.mp hsym
  let S₁ : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ 1 ≤ (k : ℕ) ∧ (k : ℕ) ≤ m
  let S₂ : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ m + 1 ≤ (k : ℕ)
  have hneg_val : ∀ {k : Fin n}, (k : ℕ) ≠ 0 → ((-k : Fin n) : ℕ) = n - (k : ℕ) := by
    intro k hk0
    have hlt : n - (k : ℕ) < n := by omega
    have hadd : (⟨n - (k : ℕ), hlt⟩ : Fin n) + k = 0 := by
      ext
      rw [Fin.val_add, Fin.val_zero, Nat.sub_add_cancel (Nat.le_of_lt k.isLt), Nat.mod_self]
    exact congrArg Fin.val (eq_neg_of_add_eq_zero_left hadd).symm
  have hbij : ∑ j ∈ S₂, (b j - 1) = ∑ k ∈ S₁, (b k - 1) := by
    symm
    refine Finset.sum_bij (fun k _ ↦ -k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rw [hneg_val (by omega)]; omega
    · intro k₁ _ k₂ _ heq; exact neg_inj.mp heq
    · intro j hj
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      refine ⟨-j, ?_, neg_neg j⟩
      have hj_lt : (j : ℕ) < n := j.isLt
      rw [hneg_val (by omega)]; omega
    · intro k _; rw [hsym_apply]
  have hpart : (Finset.univ : Finset (Fin n)) = insert 0 (S₁ ∪ S₂) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, S₁, S₂, Finset.mem_filter,
      true_and, true_iff]
    by_cases hk0 : (k : ℕ) = 0
    · exact Or.inl (Fin.ext hk0)
    · have hk_lt : (k : ℕ) < n := k.isLt; exact Or.inr (by omega)
  have hdisj0 : (0 : Fin n) ∉ S₁ ∪ S₂ := by simp [S₁, S₂]
  have hdisj12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    omega
  have hdiff : (∑ k : Fin n, b k) - (n : ℤ) = 2 * ∑ k ∈ S₁, (b k - 1) := by
    have hn_eq : (n : ℤ) = ∑ _ : Fin n, (1 : ℤ) := by simp
    rw [hn_eq, ← Finset.sum_sub_distrib, hpart, Finset.sum_insert hdisj0,
      Finset.sum_union hdisj12, hb0, sub_self, zero_add, hbij, two_mul]
  have hdvd2 : (2 : ℤ) ∣ ∑ k ∈ S₁, (b k - 1) := by
    refine Finset.dvd_sum fun k _ ↦ ?_
    rcases hpm k with h1 | hm1
    · simp [h1]
    · rw [hm1]; exact ⟨-1, by norm_num⟩
  obtain ⟨t, ht⟩ := hdvd2
  rw [Int.modEq_iff_dvd]
  exact ⟨-t, by linarith⟩

end CosineSpectrum

end Matrix
