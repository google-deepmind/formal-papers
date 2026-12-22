module

public import PaperLib.RingTheory.Nilpotent.UpperTriangular
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

/-!
# Upper-Triangular, Constant-Diagonal, and Upper-Toeplitz Matrix Subrings

This module constructs the canonical chain of matrix subrings `V_n(R) ≤ D_n(R) ≤ T_n(R)` and the
diagonal subring `Diag_n(R) ≤ T_n(R)` over arbitrary (possibly noncommutative) unital rings `R`,
establishes the explicit ring isomorphism `V_n(R) ≃+* R[X] ⧸ (X ^ n)` for `n ≠ 0`, and classifies
all nonzero proper two-sided ideals of `T_2(F)` over a division ring `F` together with their
explicit quotient ring equivalences over arbitrary rings `R`.

## Main declarations

* `Matrix.upperTriangularSubring`, `Matrix.upperTriangularSubring_def`,
  `Matrix.mem_upperTriangularSubring`, `Matrix.toSubsemiring_upperTriangularSubring`,
  `Matrix.single_mem_upperTriangularSubring`: the subring `T_n(R)` of upper-triangular matrices
  on a finite linearly ordered index type `n`, extending `Matrix.blockTriangularSubsemiring`.
* `Matrix.diagonalSubring`, `Matrix.diagonalSubring_def`, `Matrix.mem_diagonalSubring`,
  `Matrix.diagonal_mem_diagonalSubring`, `Matrix.diagonalSubring_le_upperTriangularSubring`: the
  subring of diagonal matrices and its inclusion into `T_n(R)`.
* `Matrix.constDiagUpperTriangularSubring`, `Matrix.constDiagUpperTriangularSubring_def`,
  `Matrix.mem_constDiagUpperTriangularSubring`,
  `Matrix.constDiagUpperTriangularSubring_le_upperTriangularSubring`,
  `Matrix.single_mem_constDiagUpperTriangularSubring`,
  `Matrix.diagonal_const_mem_constDiagUpperTriangularSubring`: the constant-diagonal
  upper-triangular subring `D_n(R)` on `Fin n`.
* `Matrix.upperToeplitzSubring`, `Matrix.upperToeplitzSubring_def`,
  `Matrix.mem_upperToeplitzSubring`,
  `Matrix.upperToeplitzSubring_le_constDiagUpperTriangularSubring`,
  `Matrix.superdiagonalShift_mem_upperToeplitzSubring`,
  `Matrix.single_zero_last_mem_upperToeplitzSubring`: the upper-Toeplitz subring `V_n(R)` on
  `Fin n`.
* `Matrix.polyToUpperToeplitzRingHom`, `Matrix.polyToUpperToeplitzRingHom_def`,
  `Matrix.polyToUpperToeplitzRingHom_apply`, `Matrix.coe_polyToUpperToeplitzRingHom_X`,
  `Matrix.ker_polyToUpperToeplitzRingHom`, `Matrix.polyToUpperToeplitzRingHom_surjective`,
  `Matrix.upperToeplitzQuotientEquiv`, `Matrix.upperToeplitzQuotientEquiv_def`,
  `Matrix.upperToeplitzQuotientEquiv_apply`, `Matrix.upperToeplitzQuotientEquiv_symm_apply_mk`,
  `Polynomial.subsingleton_quotient_span_X_pow_zero`: the canonical surjective ring homomorphism
  `R[X] →+* V_n(R)` with two-sided kernel `(X ^ n)`, the explicit ring isomorphism
  `V_n(R) ≃+* R[X] ⧸ (X ^ n)` for `[NeZero n]`, and subsingleton collapse at `n = 0`.
* `Matrix.strictUpperIdeal2`, `Matrix.firstRowIdeal2`, `Matrix.secondColIdeal2`,
  `Matrix.eq_strictUpperIdeal2_or_firstRowIdeal2_or_secondColIdeal2`,
  `Matrix.upperTriangular2QuotStrictUpperEquiv`, `Matrix.upperTriangular2QuotFirstRowEquiv`,
  `Matrix.upperTriangular2QuotSecondColEquiv`: the three canonical two-sided ideals of `T_2(R)`,
  complete classification of nonzero proper two-sided ideals of `T_2(F)` over any division ring
  `F`, and explicit quotient ring equivalences `T_2(R) ⧸ I_0 ≃+* R × R` and
  `T_2(R) ⧸ I_1 ≃+* R ≃+* T_2(R) ⧸ I_2`.
* `Matrix.upperToeplitzSubring_three_int_lt_constDiagUpperTriangularSubring`,
  `Matrix.constDiagUpperTriangularSubring_three_int_lt_upperTriangularSubring`,
  `Matrix.diagonalSubring_two_int_lt_upperTriangularSubring`,
  `Matrix.upperTriangularSubring_two_int_lt_top`, `Matrix.strictUpperIdeal2_rat_witness`:
  concrete nontrivial witnesses over `ℤ` and `ℚ`.
-/

public section

open scoped Polynomial

namespace Matrix

/-! ### 1. Canonical triangular, diagonal, constant-diagonal, and upper-Toeplitz subrings -/

section UpperTriangularSubring

/-- The subring `T_n(R)` of upper-triangular matrices over a ring `R` indexed by a finite linearly
ordered type `n`, extending `Matrix.blockTriangularSubsemiring R id`. -/
def upperTriangularSubring (n R : Type*) [Fintype n] [LinearOrder n] [Ring R] :
    Subring (Matrix n n R) where
  __ := blockTriangularSubsemiring R (id : n → n)
  neg_mem' h := h.neg

theorem upperTriangularSubring_def (n R : Type*) [Fintype n] [LinearOrder n] [Ring R] :
    (upperTriangularSubring n R : Set (Matrix n n R)) = {M | M.IsUpperTriangular} := by rfl

variable {n R : Type*} [Fintype n] [LinearOrder n] [Ring R]

@[simp, grind =]
theorem mem_upperTriangularSubring {M : Matrix n n R} :
    M ∈ upperTriangularSubring n R ↔ M.IsUpperTriangular := by rfl

/-- The underlying subsemiring of `Matrix.upperTriangularSubring n R` is
`Matrix.blockTriangularSubsemiring R id`. -/
theorem toSubsemiring_upperTriangularSubring :
    (upperTriangularSubring n R).toSubsemiring = blockTriangularSubsemiring R (id : n → n) := by rfl

/-- A single-entry matrix `single i j r` with `i ≤ j` belongs to `upperTriangularSubring n R`. -/
theorem single_mem_upperTriangularSubring {i j : n} (hij : i ≤ j) (r : R) :
    single i j r ∈ upperTriangularSubring n R :=
  blockTriangular_single hij r

end UpperTriangularSubring

section DiagonalSubring

/-- The subring of diagonal matrices over a ring `R` on a finite index type `n`. -/
def diagonalSubring (n R : Type*) [Fintype n] [DecidableEq n] [Ring R] :
    Subring (Matrix n n R) where
  carrier := {M | ∀ i j, i ≠ j → M i j = 0}
  zero_mem' _ _ _ := rfl
  one_mem' _ _ hij := one_apply_ne hij
  add_mem' hA hB i j hij := by rw [Matrix.add_apply, hA i j hij, hB i j hij, add_zero]
  neg_mem' hA i j hij := by rw [Matrix.neg_apply, hA i j hij, neg_zero]
  mul_mem' hA hB i j hij := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i = k
    · subst hik; rw [hB i j hij, mul_zero]
    · rw [hA i k hik, zero_mul]

theorem diagonalSubring_def (n R : Type*) [Fintype n] [DecidableEq n] [Ring R] :
    (diagonalSubring n R : Set (Matrix n n R)) = {M | ∀ i j, i ≠ j → M i j = 0} := by rfl

@[simp, grind =]
theorem mem_diagonalSubring {n R : Type*} [Fintype n] [DecidableEq n] [Ring R] {M : Matrix n n R} :
    M ∈ diagonalSubring n R ↔ ∀ i j, i ≠ j → M i j = 0 := by rfl

/-- Every `Matrix.diagonal d` belongs to `Matrix.diagonalSubring n R`. -/
theorem diagonal_mem_diagonalSubring {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (d : n → R) : diagonal d ∈ diagonalSubring n R :=
  fun _ _ hij ↦ diagonal_apply_ne d hij

/-- Every diagonal matrix is upper-triangular:
`diagonalSubring n R ≤ upperTriangularSubring n R`. -/
theorem diagonalSubring_le_upperTriangularSubring {m S : Type*} [Fintype m] [LinearOrder m]
    [Ring S] : diagonalSubring m S ≤ upperTriangularSubring m S :=
  fun _ hM _ _ hji ↦ hM _ _ (ne_of_gt hji)

end DiagonalSubring

section ConstDiagUpperTriangularSubring

/-- The subring `D_n(R)` of upper-triangular `n × n` matrices over `R` with constant main
diagonal. -/
def constDiagUpperTriangularSubring (n : ℕ) (R : Type*) [Ring R] :
    Subring (Matrix (Fin n) (Fin n) R) where
  carrier := {M | M.IsUpperTriangular ∧ ∀ i j : Fin n, M i i = M j j}
  zero_mem' := ⟨BlockTriangular.zero, fun _ _ ↦ rfl⟩
  one_mem' := ⟨blockTriangular_one, fun i j ↦ by simp⟩
  add_mem' hA hB := ⟨hA.1.add hB.1, fun i j ↦ by simp [hA.2 i j, hB.2 i j]⟩
  neg_mem' hA := ⟨hA.1.neg, fun i j ↦ by simp [hA.2 i j]⟩
  mul_mem' hA hB := ⟨hA.1.mul hB.1, fun i j ↦ by
    rw [mul_apply_diag_of_isUpperTriangular hA.1 hB.1,
      mul_apply_diag_of_isUpperTriangular hA.1 hB.1, hA.2 i j, hB.2 i j]⟩

theorem constDiagUpperTriangularSubring_def (n : ℕ) (R : Type*) [Ring R] :
    (constDiagUpperTriangularSubring n R : Set (Matrix (Fin n) (Fin n) R)) =
      {M | M.IsUpperTriangular ∧ ∀ i j : Fin n, M i i = M j j} := by rfl

variable {n : ℕ} {R : Type*} [Ring R]

@[simp, grind =]
theorem mem_constDiagUpperTriangularSubring {M : Matrix (Fin n) (Fin n) R} :
    M ∈ constDiagUpperTriangularSubring n R ↔
      M.IsUpperTriangular ∧ ∀ i j : Fin n, M i i = M j j := by rfl

/-- Every constant-diagonal upper-triangular matrix is upper-triangular:
`constDiagUpperTriangularSubring n R ≤ upperTriangularSubring (Fin n) R`. -/
theorem constDiagUpperTriangularSubring_le_upperTriangularSubring :
    constDiagUpperTriangularSubring n R ≤ upperTriangularSubring (Fin n) R :=
  fun _ hM ↦ hM.1

/-- Every strictly upper-triangular matrix unit `single i j r` (`i < j`) belongs to
`constDiagUpperTriangularSubring n R`. -/
theorem single_mem_constDiagUpperTriangularSubring {i j : Fin n} (hij : i < j) (r : R) :
    single i j r ∈ constDiagUpperTriangularSubring n R := by
  refine ⟨blockTriangular_single hij.le r, fun a b ↦ ?_⟩
  have hdiag (k : Fin n) : single i j r k k = 0 :=
    single_apply_of_ne _ _ _ _ _ fun ⟨hik, hjk⟩ ↦ hij.ne (hik.trans hjk.symm)
  rw [hdiag a, hdiag b]

/-- Every scalar matrix `diagonal (fun _ ↦ r)` belongs to `constDiagUpperTriangularSubring n R`. -/
theorem diagonal_const_mem_constDiagUpperTriangularSubring (r : R) :
    diagonal (fun _ : Fin n ↦ r) ∈ constDiagUpperTriangularSubring n R :=
  ⟨blockTriangular_diagonal _, fun i j ↦ by simp⟩

end ConstDiagUpperTriangularSubring

section UpperToeplitzSubring

private lemma upperToeplitz_mul_mem {n : ℕ} {R : Type*} [Ring R] {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsUpperTriangular ∧ ∀ (i j i' j' : Fin n),
      i ≤ j → i' ≤ j' → j.val - i.val = j'.val - i'.val → A i j = A i' j')
    (hB : B.IsUpperTriangular ∧ ∀ (i j i' j' : Fin n),
      i ≤ j → i' ≤ j' → j.val - i.val = j'.val - i'.val → B i j = B i' j') :
    (A * B).IsUpperTriangular ∧ ∀ (i j i' j' : Fin n),
      i ≤ j → i' ≤ j' → j.val - i.val = j'.val - i'.val → (A * B) i j = (A * B) i' j' := by
  refine ⟨hA.1.mul hB.1, fun i j i' j' hij hi'j' hdiff ↦ ?_⟩
  have hsum_eq (a b : Fin n) : (A * B) a b = ∑ k ∈ Finset.Icc a b, A a k * B k b := by
    rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ (Finset.Icc a b))]
    intro k _ hk
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    rcases hk with hka | hbk
    · rw [hA.1 hka, zero_mul]
    · rw [hB.1 hbk, mul_zero]
  rw [hsum_eq i j, hsum_eq i' j']
  refine Finset.sum_bij
    (fun k hk ↦ ⟨k.val - i.val + i'.val, by
      simp only [Finset.mem_Icc, Fin.le_iff_val_le_val] at hk; have := j'.isLt; omega⟩)
    (fun k hk ↦ by simp only [Finset.mem_Icc, Fin.le_iff_val_le_val] at hk ⊢; omega)
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by
      simp only [Finset.mem_Icc, Fin.le_iff_val_le_val] at hk₁ hk₂
      have hval : k₁.val - i.val + i'.val = k₂.val - i.val + i'.val := congrArg Fin.val heq
      ext; omega)
    (fun k' hk' ↦ by
      simp only [Finset.mem_Icc, Fin.le_iff_val_le_val] at hk'
      exact ⟨⟨k'.val - i'.val + i.val, by have := j.isLt; omega⟩,
        by simp only [Finset.mem_Icc, Fin.le_iff_val_le_val]; omega, by ext; dsimp; omega⟩)
    (fun k hk ↦ by
      simp only [Finset.mem_Icc, Fin.le_iff_val_le_val] at hk
      let k' : Fin n := ⟨k.val - i.val + i'.val, by have := j'.isLt; omega⟩
      have hk1 : i' ≤ k' := Fin.le_iff_val_le_val.mpr (by dsimp [k']; omega)
      have hk2 : k' ≤ j' := Fin.le_iff_val_le_val.mpr (by dsimp [k']; omega)
      rw [hA.2 i k i' k' hk.1 hk1 (by dsimp [k']; omega),
        hB.2 k j k' j' hk.2 hk2 (by dsimp [k']; omega)])

/-- The subring `V_n(R)` of upper-triangular Toeplitz `n × n` matrices over a ring `R`: upper
triangular matrices whose entries depend only on the diagonal offset `j - i`. -/
def upperToeplitzSubring (n : ℕ) (R : Type*) [Ring R] :
    Subring (Matrix (Fin n) (Fin n) R) where
  carrier := {M | M.IsUpperTriangular ∧ ∀ (i j i' j' : Fin n),
    i ≤ j → i' ≤ j' → j.val - i.val = j'.val - i'.val → M i j = M i' j'}
  zero_mem' := ⟨BlockTriangular.zero, fun _ _ _ _ _ _ _ ↦ rfl⟩
  one_mem' := ⟨blockTriangular_one, fun i j i' j' hij hi'j' hdiff ↦ by
    have hij' : i = j ↔ i' = j' := by
      simp only [Fin.ext_iff]
      have h1 : i.val ≤ j.val := hij; have h2 : i'.val ≤ j'.val := hi'j'; omega
    by_cases h : i = j
    · rw [h, hij'.mp h, Matrix.one_apply_eq, Matrix.one_apply_eq]
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (mt hij'.mpr h)]⟩
  add_mem' hA hB := ⟨hA.1.add hB.1, fun i j i' j' hij hi'j' hdiff ↦ by
    rw [Matrix.add_apply, Matrix.add_apply, hA.2 i j i' j' hij hi'j' hdiff,
      hB.2 i j i' j' hij hi'j' hdiff]⟩
  neg_mem' hA := ⟨hA.1.neg, fun i j i' j' hij hi'j' hdiff ↦ by
    rw [Matrix.neg_apply, Matrix.neg_apply, hA.2 i j i' j' hij hi'j' hdiff]⟩
  mul_mem' := upperToeplitz_mul_mem

theorem upperToeplitzSubring_def (n : ℕ) (R : Type*) [Ring R] :
    (upperToeplitzSubring n R : Set (Matrix (Fin n) (Fin n) R)) =
      {M | M.IsUpperTriangular ∧ ∀ (i j i' j' : Fin n),
        i ≤ j → i' ≤ j' → j.val - i.val = j'.val - i'.val → M i j = M i' j'} := by rfl

variable {n : ℕ} {R : Type*} [Ring R]

@[simp, grind =]
theorem mem_upperToeplitzSubring {M : Matrix (Fin n) (Fin n) R} :
    M ∈ upperToeplitzSubring n R ↔
      M.IsUpperTriangular ∧ ∀ (i j i' j' : Fin n),
        i ≤ j → i' ≤ j' → j.val - i.val = j'.val - i'.val → M i j = M i' j' := by rfl

/-- Every upper-Toeplitz matrix has constant main diagonal:
`upperToeplitzSubring n R ≤ constDiagUpperTriangularSubring n R`. -/
theorem upperToeplitzSubring_le_constDiagUpperTriangularSubring :
    upperToeplitzSubring n R ≤ constDiagUpperTriangularSubring n R :=
  fun _ hM ↦ ⟨hM.1, fun i j ↦ hM.2 i i j j le_rfl le_rfl (by omega)⟩

/-- The superdiagonal shift matrix `TauCeti.superdiagonalShift (A := R) n` belongs to
`upperToeplitzSubring n R`. -/
theorem superdiagonalShift_mem_upperToeplitzSubring :
    TauCeti.superdiagonalShift (A := R) n ∈ upperToeplitzSubring n R := by
  refine ⟨StrictBlockTriangular.blockTriangular (isStrictlyUpperTriangular_superdiagonalShift R n),
    fun i j i' j' hij hi'j' hdiff ↦ ?_⟩
  simp only [TauCeti.superdiagonalShift_apply]
  have hiff : j.val = i.val + 1 ↔ j'.val = i'.val + 1 := by
    have h1 : i.val ≤ j.val := hij; have h2 : i'.val ≤ j'.val := hi'j'; omega
  by_cases h : j.val = i.val + 1
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]

/-- For `m ≠ 0`, the top-right corner matrix `r E_{0, m - 1}` belongs to
`upperToeplitzSubring m R`. -/
theorem single_zero_last_mem_upperToeplitzSubring {m : ℕ} [NeZero m] (r : R) :
    single (0 : Fin m) (⊤ : Fin m) r ∈ upperToeplitzSubring m R := by
  refine ⟨blockTriangular_single (Fin.zero_le (⊤ : Fin m)) r,
    fun i j i' j' hij hi'j' hdiff ↦ ?_⟩
  have hiff : (i = 0 ∧ j = ⊤) ↔ (i' = 0 ∧ j' = ⊤) := by
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_top]
    have h1 : i.val ≤ j.val := hij; have h2 : i'.val ≤ j'.val := hi'j'
    have hj := j.isLt; have hj' := j'.isLt; omega
  by_cases h : i = 0 ∧ j = ⊤
  · rw [h.1, h.2, (hiff.mp h).1, (hiff.mp h).2]
  · have hne1 : ¬ ((0 : Fin m) = i ∧ (⊤ : Fin m) = j) := fun h' ↦ h ⟨h'.1.symm, h'.2.symm⟩
    have hne2 : ¬ ((0 : Fin m) = i' ∧ (⊤ : Fin m) = j') :=
      fun h' ↦ h (hiff.mpr ⟨h'.1.symm, h'.2.symm⟩)
    rw [single_apply_of_ne _ _ _ _ _ hne1, single_apply_of_ne _ _ _ _ _ hne2]

end UpperToeplitzSubring

/-! ### 2. Canonical ring isomorphism `V_n(R) ≃+* R[X] ⧸ (X ^ n)` -/

section UpperToeplitzQuotient

private def polyToUpperToeplitzMatrix {R : Type*} [Ring R] (n : ℕ) (p : R[X]) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i ≤ j then p.coeff (j.val - i.val) else 0

private lemma polyToUpperToeplitzMatrix_mem {R : Type*} [Ring R] (n : ℕ) (p : R[X]) :
    polyToUpperToeplitzMatrix n p ∈ upperToeplitzSubring n R := by
  refine ⟨fun i j hji ↦ ?_, fun i j i' j' hij hi'j' hdiff ↦ ?_⟩
  · have hnot : ¬ i ≤ j := not_le.mpr hji
    simp [polyToUpperToeplitzMatrix, hnot]
  · simp [polyToUpperToeplitzMatrix, hij, hi'j', hdiff]

/-- The canonical ring homomorphism `R[X] →+* V_n(R)` sending a polynomial `p` to the
upper-Toeplitz matrix whose `(i, j)` entry is `p.coeff (j - i)` for `i ≤ j` and `0` otherwise. -/
noncomputable def polyToUpperToeplitzRingHom (n : ℕ) (R : Type*) [Ring R] :
    R[X] →+* upperToeplitzSubring n R where
  toFun p := ⟨polyToUpperToeplitzMatrix n p, polyToUpperToeplitzMatrix_mem n p⟩
  map_one' := by
    ext i j
    change (if i ≤ j then (1 : R[X]).coeff (j.val - i.val) else 0) =
        (1 : Matrix (Fin n) (Fin n) R) i j
    rw [Polynomial.coeff_one]
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.one_apply_ne hij]
      split_ifs with hle hsub
      · exfalso; apply hij; ext; have hle' : i.val ≤ j.val := hle; omega
      · rfl
      · rfl
  map_zero' := by ext i j; simp [polyToUpperToeplitzMatrix]
  map_add' p q := by
    ext i j
    change (if i ≤ j then (p + q).coeff (j.val - i.val) else 0) =
      (if i ≤ j then p.coeff (j.val - i.val) else 0) + (if i ≤
          j then q.coeff (j.val - i.val) else 0)
    split_ifs <;> simp
  map_mul' p q := by
    ext i j
    change (if i ≤ j then (p * q).coeff (j.val - i.val) else 0) =
      ∑ k : Fin n, (if i ≤ k then p.coeff (k.val - i.val) else 0) *
        (if k ≤ j then q.coeff (j.val - k.val) else 0)
    by_cases hij : i ≤ j
    · rw [ite_eq_left hij, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ p.coeff a * q.coeff b),
        ← Finset.sum_subset (Finset.subset_univ (Finset.Icc i j))]
      · symm
        refine Finset.sum_bij (fun k _ ↦ k.val - i.val)
          (fun k hk ↦ by
            simp only [Finset.mem_Icc, Fin.le_iff_val_le_val] at hk
            simp only [Finset.mem_range]; omega)
          (fun k₁ hk₁ k₂ hk₂ heq ↦ by
            simp only [Finset.mem_Icc, Fin.le_iff_val_le_val] at hk₁ hk₂; ext; omega)
          (fun m hm ↦ by
            simp only [Finset.mem_range] at hm
            exact ⟨⟨i.val + m, by have := j.isLt; omega⟩,
              by simp only [Finset.mem_Icc, Fin.le_iff_val_le_val]; omega, by dsimp; omega⟩)
          (fun k hk ↦ by
            simp only [Finset.mem_Icc] at hk
            rw [ite_eq_left hk.1, ite_eq_left hk.2]; congr 2
            have h1 : i.val ≤ k.val := hk.1; have h2 : k.val ≤ j.val := hk.2; omega)
      · intro k _ hk
        simp only [Finset.mem_Icc, not_and_or] at hk
        rcases hk with hik | hkj
        · rw [ite_eq_right hik, zero_mul]
        · rw [ite_eq_right hkj, mul_zero]
    · rw [ite_eq_right hij]; symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hik : i ≤ k
      · rw [ite_eq_right (fun hkj ↦ hij (hik.trans hkj)), mul_zero]
      · rw [ite_eq_right hik, zero_mul]

theorem polyToUpperToeplitzRingHom_def (n : ℕ) (R : Type*) [Ring R] (p : R[X]) :
    (polyToUpperToeplitzRingHom n R p : Matrix (Fin n) (Fin n) R) =
      Matrix.of fun i j ↦ if i ≤ j then p.coeff (j.val - i.val) else 0 := by rfl

@[simp, grind =]
theorem polyToUpperToeplitzRingHom_apply (n : ℕ) (R : Type*) [Ring R] (p : R[X])
    (i j : Fin n) :
    (polyToUpperToeplitzRingHom n R p : Matrix (Fin n) (Fin n) R) i j =
      if i ≤ j then p.coeff (j.val - i.val) else 0 := by rfl

/-- The polynomial indeterminate `X` maps to the superdiagonal shift matrix
`TauCeti.superdiagonalShift (A := R) n`. -/
theorem coe_polyToUpperToeplitzRingHom_X (n : ℕ) (R : Type*) [Ring R] :
    (polyToUpperToeplitzRingHom n R Polynomial.X : Matrix (Fin n) (Fin n) R) =
      TauCeti.superdiagonalShift (A := R) n := by
  ext i j
  rw [polyToUpperToeplitzRingHom_apply, TauCeti.superdiagonalShift_apply, Polynomial.coeff_X]
  by_cases h : j.val = i.val + 1
  · have hle : i ≤ j := Fin.le_iff_val_le_val.mpr (by omega)
    have hsub : j.val - i.val = 1 := by omega
    rw [ite_eq_left hle, ite_eq_left hsub, ite_eq_left h]
  · rw [ite_eq_right h]
    split_ifs with hle hsub
    · exfalso; have hle' : i.val ≤ j.val := hle; omega
    · rfl
    · rfl

private lemma mem_span_X_pow_of_coeff_eq_zero {R : Type*} [Ring R] {n : ℕ} {p : R[X]}
    (hcoeff : ∀ k < n, p.coeff k = 0) :
    p ∈ TwoSidedIdeal.span ({Polynomial.X ^ n} : Set R[X]) := by
  let q : R[X] := ∑ k ∈ p.support, Polynomial.monomial (k - n) (p.coeff k)
  have hmul : q * Polynomial.X ^ n = p := by
    rw [Finset.sum_mul]
    calc
      ∑ k ∈ p.support, Polynomial.monomial (k - n) (p.coeff k) * Polynomial.X ^ n
        = ∑ k ∈ p.support, Polynomial.monomial k (p.coeff k) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hnk : n ≤ k := by
            by_contra hlt
            exact (Polynomial.mem_support_iff.mp hk) (hcoeff k (not_le.mp hlt))
          rw [Polynomial.X_pow_eq_monomial, Polynomial.monomial_mul_monomial, mul_one,
            Nat.sub_add_cancel hnk]
      _ = p := (Polynomial.as_sum_support p).symm
  rw [← hmul]
  exact TwoSidedIdeal.mul_mem_left _ q (Polynomial.X ^ n)
    (TwoSidedIdeal.subset_span (Set.mem_singleton _))

/-- The two-sided kernel of `Matrix.polyToUpperToeplitzRingHom n R` is the principal two-sided
ideal generated by `X ^ n`. -/
theorem ker_polyToUpperToeplitzRingHom (n : ℕ) (R : Type*) [Ring R] :
    TwoSidedIdeal.ker (polyToUpperToeplitzRingHom n R).toNonUnitalRingHom =
      TwoSidedIdeal.span ({Polynomial.X ^ n} : Set R[X]) := by
  refine le_antisymm ?_ (TwoSidedIdeal.span_le.mpr ?_)
  · intro p hp
    rw [TwoSidedIdeal.mem_ker] at hp
    refine mem_span_X_pow_of_coeff_eq_zero fun k hk ↦ ?_
    have h0 : (polyToUpperToeplitzRingHom n R p : Matrix (Fin n) (Fin n) R)
        ⟨0, Nat.zero_lt_of_lt hk⟩ ⟨k, hk⟩ = 0 := by
      have hval : (polyToUpperToeplitzRingHom n R p : Matrix (Fin n) (Fin n) R) = 0 :=
        congrArg Subtype.val hp
      rw [hval, Matrix.zero_apply]
    simpa [polyToUpperToeplitzRingHom_apply] using h0
  · rintro _ rfl
    change Polynomial.X ^ n ∈ TwoSidedIdeal.ker (polyToUpperToeplitzRingHom n R).toNonUnitalRingHom
    rw [TwoSidedIdeal.mem_ker]
    ext i j
    change (polyToUpperToeplitzRingHom n R (Polynomial.X ^ n) : Matrix (Fin n) (Fin n) R) i j = 0
    rw [polyToUpperToeplitzRingHom_apply, Polynomial.coeff_X_pow]
    split_ifs with hle hsub
    · exfalso; have := j.isLt; omega
    · rfl
    · rfl

private noncomputable def upperToeplitzPoly {R : Type*} [Ring R] {n : ℕ} [NeZero n]
    (M : upperToeplitzSubring n R) : R[X] :=
  ∑ k : Fin n, Polynomial.C (M.val 0 k) * Polynomial.X ^ (k : ℕ)

private lemma coeff_upperToeplitzPoly {R : Type*} [Ring R] {n : ℕ} [NeZero n]
    (M : upperToeplitzSubring n R) {m : ℕ} (hm : m < n) :
    (upperToeplitzPoly M).coeff m = M.val 0 ⟨m, hm⟩ := by
  rw [upperToeplitzPoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single ⟨m, hm⟩]
  · simp
  · intro k _ hk; have hne : m ≠ (k : ℕ) := fun h ↦ hk (Fin.ext h.symm); simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma polyToUpperToeplitzRingHom_upperToeplitzPoly {R : Type*} [Ring R] {n : ℕ} [NeZero n]
    (M : upperToeplitzSubring n R) :
    polyToUpperToeplitzRingHom n R (upperToeplitzPoly M) = M := by
  ext i j
  rw [polyToUpperToeplitzRingHom_apply]
  by_cases hij : i ≤ j
  · have hlt : j.val - i.val < n := lt_of_le_of_lt (Nat.sub_le _ _) j.isLt
    rw [ite_eq_left hij, coeff_upperToeplitzPoly M hlt]
    exact M.property.2 0 ⟨j.val - i.val, hlt⟩ i j (Fin.zero_le _) hij (by simp)
  · rw [ite_eq_right hij]; exact (M.property.1 (not_le.mp hij)).symm

/-- The canonical homomorphism `Matrix.polyToUpperToeplitzRingHom n R : R[X] →+* V_n(R)` is
surjective for every `n : ℕ`. -/
theorem polyToUpperToeplitzRingHom_surjective (n : ℕ) (R : Type*) [Ring R] :
    Function.Surjective (polyToUpperToeplitzRingHom n R) := by
  rcases eq_or_ne n 0 with rfl | hn
  · intro M; exact ⟨0, by ext i; exact Fin.elim0 i⟩
  · have : NeZero n := ⟨hn⟩
    exact fun M ↦ ⟨upperToeplitzPoly M, polyToUpperToeplitzRingHom_upperToeplitzPoly M⟩

private noncomputable def quotientToUpperToeplitz (n : ℕ) (R : Type*) [Ring R] :
    R[X] ⧸ TwoSidedIdeal.span ({Polynomial.X ^ n} : Set R[X]) →ₙ+* upperToeplitzSubring n R :=
  TwoSidedIdeal.Quotient.lift (TwoSidedIdeal.span ({Polynomial.X ^ n} : Set R[X]))
    (polyToUpperToeplitzRingHom n R).toNonUnitalRingHom fun p hp ↦ by
      rw [← ker_polyToUpperToeplitzRingHom n R, TwoSidedIdeal.mem_ker] at hp; exact hp

private lemma upperToeplitzPoly_polyToUpperToeplitz_mk {R : Type*} [Ring R] {n : ℕ} [NeZero n]
    (p : R[X]) :
    TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span ({Polynomial.X ^ n} : Set R[X]))
      (upperToeplitzPoly (polyToUpperToeplitzRingHom n R p)) =
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span ({Polynomial.X ^ n} : Set R[X])) p := by
  rw [TwoSidedIdeal.Quotient.eq]
  refine mem_span_X_pow_of_coeff_eq_zero fun k hk ↦ ?_
  rw [Polynomial.coeff_sub, coeff_upperToeplitzPoly _ hk, polyToUpperToeplitzRingHom_apply,
    ite_eq_left (Fin.zero_le _)]
  simp

/-- The explicit ring isomorphism `V_n(R) ≃+* R[X] ⧸ (X ^ n)` for `[NeZero n]` and any ring `R`.

The forward map sends an upper-Toeplitz matrix `M` to the coset of its first-row generating
polynomial `∑ k : Fin n, C (M 0 k) * X ^ (k : ℕ)`, and the inverse map descends
`Matrix.polyToUpperToeplitzRingHom n R` to the quotient `R[X] ⧸ (X ^ n)`. -/
noncomputable def upperToeplitzQuotientEquiv (n : ℕ) [NeZero n] (R : Type*) [Ring R] :
    upperToeplitzSubring n R ≃+*
      R[X] ⧸ TwoSidedIdeal.span ({Polynomial.X ^ n} : Set R[X]) where
  toFun M := TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span ({Polynomial.X ^ n} : Set R[X]))
    (∑ k : Fin n, Polynomial.C (M.val 0 k) * Polynomial.X ^ (k : ℕ))
  invFun := quotientToUpperToeplitz n R
  left_inv M := by
    change quotientToUpperToeplitz n R (TwoSidedIdeal.Quotient.mk _ (upperToeplitzPoly M)) = M
    rw [quotientToUpperToeplitz, TwoSidedIdeal.Quotient.lift_mk]
    exact polyToUpperToeplitzRingHom_upperToeplitzPoly M
  right_inv := TwoSidedIdeal.Quotient.forall.mpr fun p ↦ by
    change TwoSidedIdeal.Quotient.mk _
      (upperToeplitzPoly (quotientToUpperToeplitz n R (TwoSidedIdeal.Quotient.mk _ p))) = _
    rw [quotientToUpperToeplitz, TwoSidedIdeal.Quotient.lift_mk]
    exact upperToeplitzPoly_polyToUpperToeplitz_mk p
  map_mul' M N := by
    have h : polyToUpperToeplitzRingHom n R (upperToeplitzPoly M * upperToeplitzPoly N) = M * N :=
      by rw [map_mul, polyToUpperToeplitzRingHom_upperToeplitzPoly,
        polyToUpperToeplitzRingHom_upperToeplitzPoly]
    change TwoSidedIdeal.Quotient.mk _ (upperToeplitzPoly (M * N)) =
      TwoSidedIdeal.Quotient.mk _ (upperToeplitzPoly M) * TwoSidedIdeal.Quotient.mk _ _
    rw [← map_mul, ← h]; exact upperToeplitzPoly_polyToUpperToeplitz_mk _
  map_add' M N := by
    have h : polyToUpperToeplitzRingHom n R (upperToeplitzPoly M + upperToeplitzPoly N) = M + N :=
      by rw [map_add, polyToUpperToeplitzRingHom_upperToeplitzPoly,
        polyToUpperToeplitzRingHom_upperToeplitzPoly]
    change TwoSidedIdeal.Quotient.mk _ (upperToeplitzPoly (M + N)) =
      TwoSidedIdeal.Quotient.mk _ (upperToeplitzPoly M) + TwoSidedIdeal.Quotient.mk _ _
    rw [← map_add, ← h]; exact upperToeplitzPoly_polyToUpperToeplitz_mk _

theorem upperToeplitzQuotientEquiv_def (n : ℕ) [NeZero n] (R : Type*) [Ring R] :
    ⇑(upperToeplitzQuotientEquiv n R) = fun M ↦
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span ({Polynomial.X ^ n} : Set R[X]))
        (∑ k : Fin n, Polynomial.C (M.val 0 k) * Polynomial.X ^ (k : ℕ)) := by rfl

@[simp, grind =]
theorem upperToeplitzQuotientEquiv_apply (n : ℕ) [NeZero n] (R : Type*) [Ring R]
    (M : upperToeplitzSubring n R) :
    upperToeplitzQuotientEquiv n R M =
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span ({Polynomial.X ^ n} : Set R[X]))
        (∑ k : Fin n, Polynomial.C (M.val 0 k) * Polynomial.X ^ (k : ℕ)) := by rfl

@[simp, grind =]
theorem upperToeplitzQuotientEquiv_symm_apply_mk (n : ℕ) [NeZero n] (R : Type*) [Ring R]
    (p : R[X]) :
    (upperToeplitzQuotientEquiv n R).symm
      (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span ({Polynomial.X ^ n} : Set R[X])) p) =
      polyToUpperToeplitzRingHom n R p := by
  change quotientToUpperToeplitz n R (TwoSidedIdeal.Quotient.mk _ p) = _
  rw [quotientToUpperToeplitz, TwoSidedIdeal.Quotient.lift_mk]; rfl

end UpperToeplitzQuotient

end Matrix

namespace Polynomial

/-- For `n = 0`, the quotient `R[X] ⧸ (X ^ 0)` is a subsingleton because `X ^ 0 = 1`. -/
theorem subsingleton_quotient_span_X_pow_zero (R : Type*) [Ring R] :
    Subsingleton (R[X] ⧸ TwoSidedIdeal.span ({Polynomial.X ^ 0} : Set R[X])) := by
  refine ⟨TwoSidedIdeal.Quotient.forall.mpr fun p ↦ TwoSidedIdeal.Quotient.forall.mpr fun q ↦ ?_⟩
  rw [TwoSidedIdeal.Quotient.eq]
  have h1 : (1 : R[X]) ∈ TwoSidedIdeal.span ({Polynomial.X ^ 0} : Set R[X]) := by
    rw [← pow_zero (Polynomial.X : R[X])]
    exact TwoSidedIdeal.subset_span (Set.mem_singleton _)
  simpa only [mul_one] using TwoSidedIdeal.mul_mem_left _ (p - q) 1 h1

end Polynomial

namespace Matrix

/-! ### 3. Two-sided ideals of `T_2(R)`, classification over division rings, and quotients -/

section UpperTriangular2Ideals

private def diagPairHom (R : Type*) [Ring R] :
    upperTriangularSubring (Fin 2) R →ₙ+* R × R where
  toFun M := (M.val 0 0, M.val 1 1)
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' A B := Prod.ext (mul_apply_diag_of_isUpperTriangular A.property B.property 0)
    (mul_apply_diag_of_isUpperTriangular A.property B.property 1)

private def diag11Hom (R : Type*) [Ring R] :
    upperTriangularSubring (Fin 2) R →ₙ+* R where
  toFun M := M.val 1 1
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' A B := mul_apply_diag_of_isUpperTriangular A.property B.property 1

private def diag00Hom (R : Type*) [Ring R] :
    upperTriangularSubring (Fin 2) R →ₙ+* R where
  toFun M := M.val 0 0
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' A B := mul_apply_diag_of_isUpperTriangular A.property B.property 0

/-- The strictly upper-triangular two-sided ideal `I_0 = {M ∈ T_2(R) | M 0 0 = 0 ∧ M 1 1 = 0}`
of `upperTriangularSubring (Fin 2) R`. -/
def strictUpperIdeal2 (R : Type*) [Ring R] :
    TwoSidedIdeal (upperTriangularSubring (Fin 2) R) :=
  TwoSidedIdeal.ker (diagPairHom R)

theorem strictUpperIdeal2_def (R : Type*) [Ring R] :
    (strictUpperIdeal2 R : Set (upperTriangularSubring (Fin 2) R)) =
      {M | M.val 0 0 = 0 ∧ M.val 1 1 = 0} := by
  ext M; exact (TwoSidedIdeal.mem_ker (diagPairHom R)).trans Prod.ext_iff

@[simp, grind =]
theorem mem_strictUpperIdeal2 {R : Type*} [Ring R] {M : upperTriangularSubring (Fin 2) R} :
    M ∈ strictUpperIdeal2 R ↔ M.val 0 0 = 0 ∧ M.val 1 1 = 0 :=
  (TwoSidedIdeal.mem_ker (diagPairHom R)).trans Prod.ext_iff

/-- The first-row two-sided ideal `I_1 = {M ∈ T_2(R) | M 1 1 = 0}` of
`upperTriangularSubring (Fin 2) R`. -/
def firstRowIdeal2 (R : Type*) [Ring R] :
    TwoSidedIdeal (upperTriangularSubring (Fin 2) R) :=
  TwoSidedIdeal.ker (diag11Hom R)

theorem firstRowIdeal2_def (R : Type*) [Ring R] :
    (firstRowIdeal2 R : Set (upperTriangularSubring (Fin 2) R)) = {M | M.val 1 1 = 0} := by
  ext M; exact TwoSidedIdeal.mem_ker (diag11Hom R)

@[simp, grind =]
theorem mem_firstRowIdeal2 {R : Type*} [Ring R] {M : upperTriangularSubring (Fin 2) R} :
    M ∈ firstRowIdeal2 R ↔ M.val 1 1 = 0 :=
  TwoSidedIdeal.mem_ker (diag11Hom R)

/-- The second-column two-sided ideal `I_2 = {M ∈ T_2(R) | M 0 0 = 0}` of
`upperTriangularSubring (Fin 2) R`. -/
def secondColIdeal2 (R : Type*) [Ring R] :
    TwoSidedIdeal (upperTriangularSubring (Fin 2) R) :=
  TwoSidedIdeal.ker (diag00Hom R)

theorem secondColIdeal2_def (R : Type*) [Ring R] :
    (secondColIdeal2 R : Set (upperTriangularSubring (Fin 2) R)) = {M | M.val 0 0 = 0} := by
  ext M; exact TwoSidedIdeal.mem_ker (diag00Hom R)

@[simp, grind =]
theorem mem_secondColIdeal2 {R : Type*} [Ring R] {M : upperTriangularSubring (Fin 2) R} :
    M ∈ secondColIdeal2 R ↔ M.val 0 0 = 0 :=
  TwoSidedIdeal.mem_ker (diag00Hom R)

private def unit200 (R : Type*) [Ring R] : upperTriangularSubring (Fin 2) R :=
  ⟨single 0 0 1, single_mem_upperTriangularSubring le_rfl 1⟩

private def unit201 (R : Type*) [Ring R] : upperTriangularSubring (Fin 2) R :=
  ⟨single 0 1 1, single_mem_upperTriangularSubring (by decide : (0 : Fin 2) ≤ 1) 1⟩

private def unit211 (R : Type*) [Ring R] : upperTriangularSubring (Fin 2) R :=
  ⟨single 1 1 1, single_mem_upperTriangularSubring le_rfl 1⟩

private def scalar2 {R : Type*} [Ring R] (r : R) : upperTriangularSubring (Fin 2) R :=
  ⟨diagonal (fun _ : Fin 2 ↦ r), mem_upperTriangularSubring.mpr (blockTriangular_diagonal _)⟩

/-- The strictly upper-triangular ideal `strictUpperIdeal2 R` has square-zero multiplication. -/
theorem mul_eq_zero_of_mem_strictUpperIdeal2 {R : Type*} [Ring R]
    {A B : upperTriangularSubring (Fin 2) R}
    (hA : A ∈ strictUpperIdeal2 R) (hB : B ∈ strictUpperIdeal2 R) :
    A * B = 0 := by
  rw [mem_strictUpperIdeal2] at hA hB
  ext i j
  change (A.val * B.val) i j = 0
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  have hA10 : A.val 1 0 = 0 := A.property (by decide : (0 : Fin 2) < 1)
  have hB10 : B.val 1 0 = 0 := B.property (by decide : (0 : Fin 2) < 1)
  fin_cases i <;> fin_cases j <;> simp [hA.1, hA.2, hB.1, hB.2, hA10, hB10]

/-- `strictUpperIdeal2 R` is the intersection `firstRowIdeal2 R ⊓ secondColIdeal2 R`. -/
theorem strictUpperIdeal2_eq_firstRowIdeal2_inf_secondColIdeal2 {R : Type*} [Ring R] :
    strictUpperIdeal2 R = firstRowIdeal2 R ⊓ secondColIdeal2 R := by
  ext M; simp [TwoSidedIdeal.mem_inf, and_comm]

/-- `firstRowIdeal2 R` and `secondColIdeal2 R` are comaximal in `T_2(R)`. -/
theorem firstRowIdeal2_sup_secondColIdeal2_eq_top {R : Type*} [Ring R] :
    firstRowIdeal2 R ⊔ secondColIdeal2 R = ⊤ := by
  rw [← TwoSidedIdeal.one_mem_iff, TwoSidedIdeal.mem_sup]
  refine ⟨unit200 R, by simp [unit200], unit211 R, by simp [unit211], ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [unit200, unit211]

section NontrivialIdeals

variable {R : Type*} [Ring R] [Nontrivial R]

private lemma unit201_ne_zero : unit201 R ≠ 0 := fun h0 ↦ by
  have h01 : (unit201 R).val 0 1 = 0 := by rw [h0]; rfl
  simp [unit201] at h01

/-- Over a nontrivial ring `R`, `strictUpperIdeal2 R` is nonzero. -/
theorem strictUpperIdeal2_ne_bot : strictUpperIdeal2 R ≠ ⊥ := fun hbot ↦ by
  have hmem : unit201 R ∈ strictUpperIdeal2 R := by simp [unit201]
  rw [hbot, TwoSidedIdeal.mem_bot] at hmem; exact unit201_ne_zero hmem

/-- Over a nontrivial ring `R`, `strictUpperIdeal2 R` is proper. -/
theorem strictUpperIdeal2_ne_top : strictUpperIdeal2 R ≠ ⊤ := fun htop ↦ by
  have h00 : ((1 : upperTriangularSubring (Fin 2) R).val 0 0) = 0 :=
    (mem_strictUpperIdeal2.mp (htop ▸ TwoSidedIdeal.mem_top _)).1
  simp at h00

/-- Over a nontrivial ring `R`, `firstRowIdeal2 R` is nonzero. -/
theorem firstRowIdeal2_ne_bot : firstRowIdeal2 R ≠ ⊥ := fun hbot ↦ by
  have hmem : unit201 R ∈ firstRowIdeal2 R := by simp [unit201]
  rw [hbot, TwoSidedIdeal.mem_bot] at hmem; exact unit201_ne_zero hmem

/-- Over a nontrivial ring `R`, `firstRowIdeal2 R` is proper. -/
theorem firstRowIdeal2_ne_top : firstRowIdeal2 R ≠ ⊤ := fun htop ↦ by
  have h11 : ((1 : upperTriangularSubring (Fin 2) R).val 1 1) = 0 :=
    mem_firstRowIdeal2.mp (htop ▸ TwoSidedIdeal.mem_top _)
  simp at h11

/-- Over a nontrivial ring `R`, `secondColIdeal2 R` is nonzero. -/
theorem secondColIdeal2_ne_bot : secondColIdeal2 R ≠ ⊥ := fun hbot ↦ by
  have hmem : unit201 R ∈ secondColIdeal2 R := by simp [unit201]
  rw [hbot, TwoSidedIdeal.mem_bot] at hmem; exact unit201_ne_zero hmem

/-- Over a nontrivial ring `R`, `secondColIdeal2 R` is proper. -/
theorem secondColIdeal2_ne_top : secondColIdeal2 R ≠ ⊤ := fun htop ↦ by
  have h00 : ((1 : upperTriangularSubring (Fin 2) R).val 0 0) = 0 :=
    mem_secondColIdeal2.mp (htop ▸ TwoSidedIdeal.mem_top _)
  simp at h00

end NontrivialIdeals

private lemma decomp_upperTriangular2 {R : Type*} [Ring R] (M : upperTriangularSubring (Fin 2) R) :
    M = scalar2 (M.val 0 0) * unit200 R + scalar2 (M.val 0 1) * unit201 R +
      scalar2 (M.val 1 1) * unit211 R := by
  have h10 : M.val 1 0 = 0 := M.property (by decide : (0 : Fin 2) < 1)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scalar2, unit200, unit201, unit211, Matrix.mul_apply, Fin.sum_univ_two, h10]

private lemma extract_unit2 {F : Type*} [DivisionRing F]
    {I : TwoSidedIdeal (upperTriangularSubring (Fin 2) F)}
    {M : upperTriangularSubring (Fin 2) F} {a b : Fin 2} (hab : a ≤ b)
    (hM : M ∈ I) (hne : M.val a b ≠ 0) :
    (⟨single a b 1, single_mem_upperTriangularSubring hab 1⟩ :
      upperTriangularSubring (Fin 2) F) ∈ I := by
  let ea : upperTriangularSubring (Fin 2) F :=
    ⟨single a a 1, single_mem_upperTriangularSubring le_rfl 1⟩
  let eb : upperTriangularSubring (Fin 2) F :=
    ⟨single b b 1, single_mem_upperTriangularSubring le_rfl 1⟩
  have heq : scalar2 (M.val a b)⁻¹ * (ea * M * eb) =
      ⟨single a b 1, single_mem_upperTriangularSubring hab 1⟩ := by
    ext i j
    fin_cases a <;> fin_cases b <;> first
      | exact absurd hab (by decide)
      | (dsimp at hne; fin_cases i <;> fin_cases j <;>
          simp [ea, eb, scalar2, Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hne])
  rw [← heq]; exact I.mul_mem_left _ _ (I.mul_mem_right _ _ (I.mul_mem_left _ _ hM))

/-- **Classification of nonzero proper two-sided ideals of `T_2(F)`.** Over any division ring
(in particular, any field) `F`, the only nonzero proper two-sided ideals of
`upperTriangularSubring (Fin 2) F` are `strictUpperIdeal2 F`, `firstRowIdeal2 F`, and
`secondColIdeal2 F`. -/
theorem eq_strictUpperIdeal2_or_firstRowIdeal2_or_secondColIdeal2 {F : Type*} [DivisionRing F]
    (I : TwoSidedIdeal (upperTriangularSubring (Fin 2) F)) (hbot : I ≠ ⊥) (htop : I ≠ ⊤) :
    I = strictUpperIdeal2 F ∨ I = firstRowIdeal2 F ∨ I = secondColIdeal2 F := by
  have hmul01_left : unit200 F * unit201 F = unit201 F := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [unit200, unit201]
  have hmul01_right : unit201 F * unit211 F = unit201 F := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [unit201, unit211]
  have hzero : scalar2 (0 : F) = 0 := by ext i j; simp [scalar2]
  have h01 : unit201 F ∈ I := by
    have hex : ∃ M ∈ I, M ≠ 0 := by
      by_contra h; push Not at h
      exact hbot (le_antisymm (fun M hM ↦ (TwoSidedIdeal.mem_bot _).mpr (h M hM)) bot_le)
    obtain ⟨M, hM, hM0⟩ := hex
    by_cases h00 : M.val 0 0 ≠ 0
    · rw [← hmul01_left]; exact I.mul_mem_right _ _ (extract_unit2 le_rfl hM h00)
    · by_cases h11 : M.val 1 1 ≠ 0
      · rw [← hmul01_right]; exact I.mul_mem_left _ _ (extract_unit2 le_rfl hM h11)
      · have h01' : M.val 0 1 ≠ 0 := fun h01' ↦ hM0 <| by
          have h10 : M.val 1 0 = 0 := M.property (by decide : (0 : Fin 2) < 1)
          ext i j; fin_cases i <;> fin_cases j <;> simp_all
        exact extract_unit2 (by decide : (0 : Fin 2) ≤ 1) hM h01'
  by_cases h00 : unit200 F ∈ I
  · by_cases h11 : unit211 F ∈ I
    · exfalso; apply htop; rw [← TwoSidedIdeal.one_mem_iff]
      have h1 : unit200 F + unit211 F = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [unit200, unit211]
      rw [← h1]; exact I.add_mem h00 h11
    · right; left; ext M; rw [mem_firstRowIdeal2]
      refine ⟨fun hM ↦ by by_contra hne; exact h11 (extract_unit2 le_rfl hM hne), fun hM11 ↦ ?_⟩
      rw [decomp_upperTriangular2 M, hM11, hzero, zero_mul, add_zero]
      exact I.add_mem (I.mul_mem_left _ _ h00) (I.mul_mem_left _ _ h01)
  · by_cases h11 : unit211 F ∈ I
    · right; right; ext M; rw [mem_secondColIdeal2]
      refine ⟨fun hM ↦ by by_contra hne; exact h00 (extract_unit2 le_rfl hM hne), fun hM00 ↦ ?_⟩
      rw [decomp_upperTriangular2 M, hM00, hzero, zero_mul, zero_add]
      exact I.add_mem (I.mul_mem_left _ _ h01) (I.mul_mem_left _ _ h11)
    · left; ext M; rw [mem_strictUpperIdeal2]
      refine ⟨fun hM ↦ ⟨by by_contra hne; exact h00 (extract_unit2 le_rfl hM hne),
        by by_contra hne; exact h11 (extract_unit2 le_rfl hM hne)⟩, fun ⟨hM00, hM11⟩ ↦ ?_⟩
      rw [decomp_upperTriangular2 M, hM00, hM11, hzero, zero_mul, zero_mul, zero_add, add_zero]
      exact I.mul_mem_left _ _ h01

private def quotKerEquivOfSection {A B : Type*} [NonUnitalRing A] [NonUnitalRing B]
    (f : A →ₙ+* B) (s : B → A) (hfs : ∀ b, f (s b) = b) :
    A ⧸ TwoSidedIdeal.ker f ≃+* B :=
  let liftF := TwoSidedIdeal.Quotient.lift (TwoSidedIdeal.ker f) f
    fun _ h ↦ (TwoSidedIdeal.mem_ker f).mp h
  { toFun := liftF
    invFun := fun b ↦ TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker f) (s b)
    left_inv := TwoSidedIdeal.Quotient.forall.mpr fun a ↦ by
      rw [TwoSidedIdeal.Quotient.eq, TwoSidedIdeal.mem_ker, map_sub]
      have hl : liftF (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker f) a) = f a :=
        TwoSidedIdeal.Quotient.lift_mk _ _ _ a
      rw [hl, hfs, sub_self]
    right_inv := fun b ↦ (TwoSidedIdeal.Quotient.lift_mk _ _ _ _).trans (hfs b)
    map_mul' := map_mul liftF
    map_add' := map_add liftF }

/-- Explicit computable ring equivalence `(T_2(R) ⧸ strictUpperIdeal2 R) ≃+* R × R` sending
the coset of `M` to its diagonal pair `(M 0 0, M 1 1)`. -/
def upperTriangular2QuotStrictUpperEquiv (R : Type*) [Ring R] :
    (upperTriangularSubring (Fin 2) R ⧸ strictUpperIdeal2 R) ≃+* R × R :=
  quotKerEquivOfSection (diagPairHom R)
    (fun p ↦ ⟨diagonal (fun i : Fin 2 ↦ if i = 0 then p.1 else p.2),
      mem_upperTriangularSubring.mpr (blockTriangular_diagonal _)⟩)
    (fun ⟨a, b⟩ ↦ by change ((diagonal _ 0 0, diagonal _ 1 1) : R × R) = (a, b); simp)

@[simp, grind =]
theorem upperTriangular2QuotStrictUpperEquiv_apply_mk (R : Type*) [Ring R]
    (M : upperTriangularSubring (Fin 2) R) :
    upperTriangular2QuotStrictUpperEquiv R
      (TwoSidedIdeal.Quotient.mk (strictUpperIdeal2 R) M) = (M.val 0 0, M.val 1 1) :=
  TwoSidedIdeal.Quotient.lift_mk (strictUpperIdeal2 R) (diagPairHom R) _ M

@[simp, grind =]
theorem upperTriangular2QuotStrictUpperEquiv_symm_apply (R : Type*) [Ring R] (p : R × R) :
    (upperTriangular2QuotStrictUpperEquiv R).symm p =
      TwoSidedIdeal.Quotient.mk (strictUpperIdeal2 R)
        ⟨diagonal (fun i : Fin 2 ↦ if i = 0 then p.1 else p.2),
          mem_upperTriangularSubring.mpr (blockTriangular_diagonal _)⟩ := by rfl

/-- Explicit computable ring equivalence `(T_2(R) ⧸ firstRowIdeal2 R) ≃+* R` sending
the coset of `M` to `M 1 1`. -/
def upperTriangular2QuotFirstRowEquiv (R : Type*) [Ring R] :
    (upperTriangularSubring (Fin 2) R ⧸ firstRowIdeal2 R) ≃+* R :=
  quotKerEquivOfSection (diag11Hom R)
    (fun r ↦ ⟨diagonal (fun _ : Fin 2 ↦ r),
      mem_upperTriangularSubring.mpr (blockTriangular_diagonal _)⟩)
    (fun r ↦ by change diagonal (fun _ : Fin 2 ↦ r) 1 1 = r; simp)

@[simp, grind =]
theorem upperTriangular2QuotFirstRowEquiv_apply_mk (R : Type*) [Ring R]
    (M : upperTriangularSubring (Fin 2) R) :
    upperTriangular2QuotFirstRowEquiv R
      (TwoSidedIdeal.Quotient.mk (firstRowIdeal2 R) M) = M.val 1 1 :=
  TwoSidedIdeal.Quotient.lift_mk (firstRowIdeal2 R) (diag11Hom R) _ M

@[simp, grind =]
theorem upperTriangular2QuotFirstRowEquiv_symm_apply (R : Type*) [Ring R] (r : R) :
    (upperTriangular2QuotFirstRowEquiv R).symm r =
      TwoSidedIdeal.Quotient.mk (firstRowIdeal2 R)
        ⟨diagonal (fun _ : Fin 2 ↦ r),
          mem_upperTriangularSubring.mpr (blockTriangular_diagonal _)⟩ := by rfl

/-- Explicit computable ring equivalence `(T_2(R) ⧸ secondColIdeal2 R) ≃+* R` sending
the coset of `M` to `M 0 0`. -/
def upperTriangular2QuotSecondColEquiv (R : Type*) [Ring R] :
    (upperTriangularSubring (Fin 2) R ⧸ secondColIdeal2 R) ≃+* R :=
  quotKerEquivOfSection (diag00Hom R)
    (fun r ↦ ⟨diagonal (fun _ : Fin 2 ↦ r),
      mem_upperTriangularSubring.mpr (blockTriangular_diagonal _)⟩)
    (fun r ↦ by change diagonal (fun _ : Fin 2 ↦ r) 0 0 = r; simp)

@[simp, grind =]
theorem upperTriangular2QuotSecondColEquiv_apply_mk (R : Type*) [Ring R]
    (M : upperTriangularSubring (Fin 2) R) :
    upperTriangular2QuotSecondColEquiv R
      (TwoSidedIdeal.Quotient.mk (secondColIdeal2 R) M) = M.val 0 0 :=
  TwoSidedIdeal.Quotient.lift_mk (secondColIdeal2 R) (diag00Hom R) _ M

@[simp, grind =]
theorem upperTriangular2QuotSecondColEquiv_symm_apply (R : Type*) [Ring R] (r : R) :
    (upperTriangular2QuotSecondColEquiv R).symm r =
      TwoSidedIdeal.Quotient.mk (secondColIdeal2 R)
        ⟨diagonal (fun _ : Fin 2 ↦ r),
          mem_upperTriangularSubring.mpr (blockTriangular_diagonal _)⟩ := by rfl

end UpperTriangular2Ideals

/-! ### 4. Nontrivial separation witnesses over `ℤ` and `ℚ` -/

section Witnesses

/-- Strict inclusion witness `V_3(ℤ) < D_3(ℤ)`: `E_{0, 1}` has constant diagonal `0` but unequal
first-superdiagonal entries `E_{0, 1}(0, 1) = 1 ≠ 0 = E_{0, 1}(1, 2)`. -/
theorem upperToeplitzSubring_three_int_lt_constDiagUpperTriangularSubring :
    upperToeplitzSubring 3 ℤ < constDiagUpperTriangularSubring 3 ℤ := by
  refine lt_of_le_of_ne upperToeplitzSubring_le_constDiagUpperTriangularSubring fun heq ↦ ?_
  have hmem : single (0 : Fin 3) 1 (1 : ℤ) ∈ upperToeplitzSubring 3 ℤ := by
    rw [heq]; exact single_mem_constDiagUpperTriangularSubring (by decide : (0 : Fin 3) < 1) 1
  have h12 := hmem.2 0 1 1 2 (by decide) (by decide) (by decide); simp at h12

/-- Strict inclusion witness `D_3(ℤ) < T_3(ℤ)`: `E_{0, 0}` is upper-triangular with nonconstant
main diagonal `1 ≠ 0`. -/
theorem constDiagUpperTriangularSubring_three_int_lt_upperTriangularSubring :
    constDiagUpperTriangularSubring 3 ℤ < upperTriangularSubring (Fin 3) ℤ := by
  refine lt_of_le_of_ne constDiagUpperTriangularSubring_le_upperTriangularSubring fun heq ↦ ?_
  have hmem : single (0 : Fin 3) 0 (1 : ℤ) ∈ constDiagUpperTriangularSubring 3 ℤ := by
    rw [heq]; exact single_mem_upperTriangularSubring le_rfl 1
  have h01 := hmem.2 0 1; simp at h01

/-- Strict inclusion witness `Diag_2(ℤ) < T_2(ℤ)`: `E_{0, 1}` is upper-triangular but not
diagonal. -/
theorem diagonalSubring_two_int_lt_upperTriangularSubring :
    diagonalSubring (Fin 2) ℤ < upperTriangularSubring (Fin 2) ℤ := by
  refine lt_of_le_of_ne diagonalSubring_le_upperTriangularSubring fun heq ↦ ?_
  have hmem : single (0 : Fin 2) 1 (1 : ℤ) ∈ diagonalSubring (Fin 2) ℤ := by
    rw [heq]; exact single_mem_upperTriangularSubring (by decide : (0 : Fin 2) ≤ 1) 1
  have h01 := hmem 0 1 (by decide); simp at h01

/-- Non-impropriety witness `T_2(ℤ) < ⊤`: `E_{1, 0}` is not upper-triangular. -/
theorem upperTriangularSubring_two_int_lt_top :
    upperTriangularSubring (Fin 2) ℤ < ⊤ := by
  refine lt_of_le_of_ne le_top fun heq ↦ ?_
  have hmem : single (1 : Fin 2) 0 (1 : ℤ) ∈ upperTriangularSubring (Fin 2) ℤ := by
    rw [heq]; trivial
  have h10 := hmem (by decide : (0 : Fin 2) < 1); simp at h10

/-- Concrete witness over `ℚ`: `strictUpperIdeal2 ℚ` is a nonzero proper two-sided ideal of
`T_2(ℚ)` with square-zero multiplication. -/
theorem strictUpperIdeal2_rat_witness :
    strictUpperIdeal2 ℚ ≠ ⊥ ∧ strictUpperIdeal2 ℚ ≠ ⊤ ∧
      ∀ A ∈ strictUpperIdeal2 ℚ, ∀ B ∈ strictUpperIdeal2 ℚ, A * B = 0 :=
  ⟨strictUpperIdeal2_ne_bot, strictUpperIdeal2_ne_top,
    fun _ hA _ hB ↦ mul_eq_zero_of_mem_strictUpperIdeal2 hA hB⟩

end Witnesses

end Matrix
