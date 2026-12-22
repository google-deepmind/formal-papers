/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic

/-!
# Centralizer of Nilpotent Jordan Normal Forms and Turnbull--Aitken Matrices

Reusable algebraic infrastructure for the centralizer of nilpotent Jordan blocks and
block-diagonal nilpotent Jordan normal forms over arbitrary semirings and rings, following
Turnbull and Aitken (1948):

1. **Arm length and Turnbull--Aitken (TA) matrices** `Matrix.armLength` and `Matrix.IsTAMatrix`:
   the arm length of an entry `(i, j)` in an `m × n` matrix (`j - i` when `n ≤ m`, and
   `j - i - (n - m)` when `m < n`), together with the characterization of TA-matrices by diagonal
   constants supported on nonnegative arm lengths (`Matrix.isTAMatrix_iff_exists_coeff`).
2. **Rectangular intertwining criterion** `Matrix.upperJordanBlock_zero_mul_eq_mul_iff_isTAMatrix`:
   an `m × n` matrix `M` over a semiring `R` satisfies
   `upperJordanBlock m 0 * M = M * upperJordanBlock n 0` if and only if `M.IsTAMatrix`, yielding
   closure of TA-matrices under addition, scaling, multiplication, and nilpotent Jordan blocks.
3. **Centralizer of nilpotent Jordan normal forms** `Matrix.commute_jordanNormalMatrix_zero_iff`:
   an `N × N` matrix `B` commutes with `jordanNormalMatrix λ (fun _ ↦ 0) hsum` if and only if
   every `(p, q)` subblock `Matrix.jordanBlockExtract λ hsum B p q` is a TA-matrix of order
   `λ p × λ q`.

## Main declarations

* `Matrix.armLength`, `Matrix.armLength_def`, `Matrix.armLength_of_ge`,
  `Matrix.armLength_of_lt`, `Matrix.armLength_self`.
* `Matrix.IsTAMatrix`, `Matrix.isTAMatrix_def`, `Matrix.isTAMatrix_iff_exists_coeff`,
  `Matrix.IsTAMatrix.eq_of_armLength_eq`, `Matrix.IsTAMatrix.eq_zero_of_armLength_lt_zero`,
  `Matrix.IsTAMatrix.zero`, `Matrix.IsTAMatrix.add`, `Matrix.IsTAMatrix.neg`,
  `Matrix.IsTAMatrix.smul`, `Matrix.IsTAMatrix.mul`, `Matrix.IsTAMatrix.one`,
  `Matrix.IsTAMatrix.upperJordanBlock_zero`.
* `Matrix.upperJordanBlock_zero_mul_eq_mul_iff_isTAMatrix`.
* `Matrix.jordanBlockExtract`, `Matrix.jordanBlockExtract_def`, `Matrix.jordanBlockExtract_apply`,
  `Matrix.commute_jordanNormalMatrix_zero_iff`.

## References

* Jiuzhao Hua, *Canonical forms for a class of pairs of commuting nilpotent matrices under
  simultaneous similarity*, arXiv:2305.00176 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Arm length and Turnbull--Aitken matrices -/

section ArmLength

/-- The arm length of position `(i, j)` in an `m × n` matrix: `(j : ℤ) - (i : ℤ)` when `n ≤ m`,
and `(j : ℤ) - (i : ℤ) - ((n : ℤ) - (m : ℤ))` when `m < n`. -/
def armLength (m n : ℕ) (i : Fin m) (j : Fin n) : ℤ :=
  if n ≤ m then (j : ℤ) - (i : ℤ) else (j : ℤ) - (i : ℤ) - ((n : ℤ) - (m : ℤ))

/-- Definitional expansion of `Matrix.armLength`. -/
theorem armLength_def (m n : ℕ) (i : Fin m) (j : Fin n) :
    armLength m n i j =
      if n ≤ m then (j : ℤ) - (i : ℤ) else (j : ℤ) - (i : ℤ) - ((n : ℤ) - (m : ℤ)) :=
  rfl

/-- Arm length formula when `n ≤ m`. -/
@[simp, grind =]
theorem armLength_of_ge {m n : ℕ} (h : n ≤ m) (i : Fin m) (j : Fin n) :
    armLength m n i j = (j : ℤ) - (i : ℤ) := by
  rw [armLength_def]
  split_ifs
  rfl

/-- Arm length formula when `m < n`. -/
@[simp, grind =]
theorem armLength_of_lt {m n : ℕ} (h : m < n) (i : Fin m) (j : Fin n) :
    armLength m n i j = (j : ℤ) - (i : ℤ) - ((n : ℤ) - (m : ℤ)) := by
  rw [armLength_def]
  split_ifs with hle
  · exact absurd h (Nat.not_lt.mpr hle)
  · rfl

/-- Arm length formula for square `n × n` matrices. -/
theorem armLength_self (n : ℕ) (i j : Fin n) :
    armLength n n i j = (j : ℤ) - (i : ℤ) :=
  armLength_of_ge (le_refl n) i j

end ArmLength

section TAMatrix

variable {m n : ℕ} {R : Type*}

/-- An `m × n` matrix `M` over a type with zero is a Turnbull--Aitken (TA) matrix if entries of
equal arm length are equal and entries of negative arm length vanish. -/
def IsTAMatrix [Zero R] (M : Matrix (Fin m) (Fin n) R) : Prop :=
  (∀ (i : Fin m) (j : Fin n) (k : Fin m) (l : Fin n),
    armLength m n i j = armLength m n k l → M i j = M k l) ∧
  (∀ (i : Fin m) (j : Fin n), armLength m n i j < 0 → M i j = 0)

/-- Definitional expansion of `Matrix.IsTAMatrix`. -/
theorem isTAMatrix_def [Zero R] (M : Matrix (Fin m) (Fin n) R) :
    M.IsTAMatrix ↔
      (∀ (i : Fin m) (j : Fin n) (k : Fin m) (l : Fin n),
        armLength m n i j = armLength m n k l → M i j = M k l) ∧
      (∀ (i : Fin m) (j : Fin n), armLength m n i j < 0 → M i j = 0) :=
  Iff.rfl

/-- Two entries of a TA-matrix with equal arm length are equal. -/
theorem IsTAMatrix.eq_of_armLength_eq [Zero R] {M : Matrix (Fin m) (Fin n) R} (hM : M.IsTAMatrix)
    {i : Fin m} {j : Fin n} {k : Fin m} {l : Fin n}
    (h : armLength m n i j = armLength m n k l) : M i j = M k l :=
  hM.1 i j k l h

/-- Any entry of a TA-matrix with negative arm length vanishes. -/
theorem IsTAMatrix.eq_zero_of_armLength_lt_zero [Zero R] {M : Matrix (Fin m) (Fin n) R}
    (hM : M.IsTAMatrix) {i : Fin m} {j : Fin n} (h : armLength m n i j < 0) : M i j = 0 :=
  hM.2 i j h

/-- A matrix `M` of order `m × n` is a TA-matrix if and only if there exists a sequence
`c : ℕ → R` such that `M i j = c (armLength m n i j).toNat` whenever `0 ≤ armLength m n i j` and
`M i j = 0` otherwise. -/
theorem isTAMatrix_iff_exists_coeff [Zero R] (M : Matrix (Fin m) (Fin n) R) :
    M.IsTAMatrix ↔
      ∃ c : ℕ → R, ∀ (i : Fin m) (j : Fin n),
        M i j = if 0 ≤ armLength m n i j then c (armLength m n i j).toNat else 0 := by
  constructor
  · intro hM
    by_cases hnm : n ≤ m
    · refine ⟨fun d ↦ if hd : d < n then
        M ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt hd) hnm⟩ ⟨d, hd⟩ else 0, ?_⟩
      intro i j
      rw [armLength_of_ge hnm]
      split_ifs with h0
      · dsimp only
        split_ifs with hd
        · apply hM.eq_of_armLength_eq
          rw [armLength_of_ge hnm, armLength_of_ge hnm]
          dsimp only
          omega
        · have hj : (j : ℕ) < n := j.isLt
          omega
      · apply hM.eq_zero_of_armLength_lt_zero
        rw [armLength_of_ge hnm]
        omega
    · have hmn : m < n := Nat.not_le.mp hnm
      refine ⟨fun d ↦ if hd : d < m then
        M ⟨0, Nat.zero_lt_of_lt hd⟩ ⟨n - m + d, by omega⟩ else 0, ?_⟩
      intro i j
      rw [armLength_of_lt hmn]
      split_ifs with h0
      · dsimp only
        split_ifs with hd
        · apply hM.eq_of_armLength_eq
          rw [armLength_of_lt hmn, armLength_of_lt hmn]
          dsimp only
          omega
        · have hi : (i : ℕ) < m := i.isLt
          have hj : (j : ℕ) < n := j.isLt
          omega
      · apply hM.eq_zero_of_armLength_lt_zero
        rw [armLength_of_lt hmn]
        omega
  · rintro ⟨c, hc⟩
    refine ⟨fun i j k l hkl ↦ ?_, fun i j hlt ↦ ?_⟩
    · rw [hc i j, hc k l, hkl]
    · rw [hc i j]
      split_ifs with hle
      · exact absurd hlt (not_lt.mpr hle)
      · rfl

/-! ### 2. Rectangular intertwining with nilpotent Jordan blocks -/

private theorem upperJordanBlock_zero_mul_apply [Semiring R] (M : Matrix (Fin m) (Fin n) R)
    (i : Fin m) (j : Fin n) :
    (upperJordanBlock m (0 : R) * M) i j =
      if h : (i : ℕ) + 1 < m then M ⟨(i : ℕ) + 1, h⟩ j else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hi
  · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hi⟩]
    · have hne : i ≠ ⟨(i : ℕ) + 1, hi⟩ := fun heq ↦ by
        have hval := congrArg Fin.val heq
        dsimp only at hval
        omega
      simp [hne]
    · intro k _ hk
      have hne2 : (k : ℕ) ≠ (i : ℕ) + 1 := fun heq ↦ hk (Fin.ext heq)
      simp [upperJordanBlock_apply, hne2]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk' : (k : ℕ) < m := k.isLt
    have hne2 : (k : ℕ) ≠ (i : ℕ) + 1 := by omega
    simp [upperJordanBlock_apply, hne2]

private theorem mul_upperJordanBlock_zero_apply [Semiring R] (M : Matrix (Fin m) (Fin n) R)
    (i : Fin m) (j : Fin n) :
    (M * upperJordanBlock n (0 : R)) i j =
      if h : 0 < (j : ℕ) then M i ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hj
  · have hj' : (j : ℕ) - 1 < n := by have := j.isLt; omega
    rw [Finset.sum_eq_single ⟨(j : ℕ) - 1, hj'⟩]
    · have hsup : (j : ℕ) = (⟨(j : ℕ) - 1, hj'⟩ : Fin n).val + 1 := by
        simp only
        omega
      rw [upperJordanBlock_apply_superdiag n (0 : R) hsup, mul_one]
    · intro k _ hk
      have hne2 : (j : ℕ) ≠ (k : ℕ) + 1 := fun heq ↦ by
        apply hk
        apply Fin.ext
        change (k : ℕ) = (j : ℕ) - 1
        omega
      simp [upperJordanBlock_apply, hne2]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne2 : (j : ℕ) ≠ (k : ℕ) + 1 := by omega
    simp [upperJordanBlock_apply, hne2]

/-- **Rectangular Turnbull--Aitken intertwining theorem.** Over any semiring `R`, an `m × n`
matrix `M` satisfies `upperJordanBlock m 0 * M = M * upperJordanBlock n 0` if and only if `M` is
a TA-matrix. -/
theorem upperJordanBlock_zero_mul_eq_mul_iff_isTAMatrix [Semiring R]
    (M : Matrix (Fin m) (Fin n) R) :
    upperJordanBlock m (0 : R) * M = M * upperJordanBlock n (0 : R) ↔ M.IsTAMatrix := by
  constructor
  · intro hcomm
    have hentry (i : Fin m) (j : Fin n) :
        (if h : (i : ℕ) + 1 < m then M ⟨(i : ℕ) + 1, h⟩ j else 0) =
          if h : 0 < (j : ℕ) then M i ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ else 0 := by
      have h0 := congrFun (congrFun hcomm i) j
      rwa [upperJordanBlock_zero_mul_apply, mul_upperJordanBlock_zero_apply] at h0
    have hstep (i : ℕ) (hi : i + 1 < m) (j : ℕ) (hj : j + 1 < n) :
        M ⟨i + 1, hi⟩ ⟨j + 1, hj⟩ = M ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨j, Nat.lt_of_succ_lt hj⟩ := by
      have h0 := hentry ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨j + 1, hj⟩
      simp only [hi, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel] at h0
      exact h0
    have hdiag (d i j : ℕ) (hid : i + d < m) (hjd : j + d < n) :
        M ⟨i + d, hid⟩ ⟨j + d, hjd⟩ =
          M ⟨i, by omega⟩ ⟨j, by omega⟩ := by
      induction d with
      | zero => rfl
      | succ d ih =>
        have hst := hstep (i + d) (by omega) (j + d) (by omega)
        have hfin :
            M ⟨i + (d + 1), hid⟩ ⟨j + (d + 1), hjd⟩ =
              M ⟨(i + d) + 1, by omega⟩ ⟨(j + d) + 1, by omega⟩ := by
          congr 1
        rw [hfin, hst, ih]
    have hcol0 (i : ℕ) (hi0 : 0 < i) (him : i < m) (hn0 : 0 < n) :
        M ⟨i, him⟩ ⟨0, hn0⟩ = 0 := by
      have h0 := hentry ⟨i - 1, by omega⟩ ⟨0, hn0⟩
      have hi1 : (i - 1) + 1 < m := by omega
      simp only [hi1, lt_irrefl, ↓reduceDIte] at h0
      have hfin : (⟨(i - 1) + 1, hi1⟩ : Fin m) = ⟨i, him⟩ := Fin.ext (by dsimp only; omega)
      rwa [hfin] at h0
    have hrowLast (j : ℕ) (hjn : j + 1 < n) (hm0 : 0 < m) :
        M ⟨m - 1, by omega⟩ ⟨j, Nat.lt_of_succ_lt hjn⟩ = 0 := by
      have h0 := hentry ⟨m - 1, by omega⟩ ⟨j + 1, hjn⟩
      have hnot : ¬ ((m - 1) + 1 < m) := by omega
      simp only [hnot, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel] at h0
      exact h0.symm
    refine ⟨fun i j k l hkl ↦ ?_, fun i j hlt ↦ ?_⟩
    · have hi : (i : ℕ) < m := i.isLt
      have hj : (j : ℕ) < n := j.isLt
      have hk : (k : ℕ) < m := k.isLt
      have hl : (l : ℕ) < n := l.isLt
      have hdiff : (j : ℤ) - (i : ℤ) = (l : ℤ) - (k : ℤ) := by
        by_cases hnm : n ≤ m
        · simpa [armLength_of_ge hnm] using hkl
        · have hmn : m < n := Nat.not_le.mp hnm
          have hkl' := hkl
          rw [armLength_of_lt hmn, armLength_of_lt hmn] at hkl'
          omega
      by_cases hik : (i : ℕ) ≤ (k : ℕ)
      · let d : ℕ := (k : ℕ) - (i : ℕ)
        have h := hdiag d i j (by omega) (by omega)
        have hfin1 : (⟨(i : ℕ) + d, by omega⟩ : Fin m) = k := Fin.ext (by dsimp only; omega)
        have hfin2 : (⟨(j : ℕ) + d, by omega⟩ : Fin n) = l := Fin.ext (by dsimp only; omega)
        rw [hfin1, hfin2] at h
        exact h.symm
      · let d : ℕ := (i : ℕ) - (k : ℕ)
        have h := hdiag d k l (by omega) (by omega)
        have hfin1 : (⟨(k : ℕ) + d, by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
        have hfin2 : (⟨(l : ℕ) + d, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
        rw [hfin1, hfin2] at h
        exact h
    · have hi : (i : ℕ) < m := i.isLt
      have hj : (j : ℕ) < n := j.isLt
      by_cases hnm : n ≤ m
      · rw [armLength_of_ge hnm] at hlt
        let d : ℕ := j
        have h := hdiag d ((i : ℕ) - (j : ℕ)) 0 (by omega) (by omega)
        have hfin1 : (⟨(i : ℕ) - (j : ℕ) + d, by omega⟩ : Fin m) = i :=
          Fin.ext (by dsimp only; omega)
        have hfin2 : (⟨0 + d, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
        rw [hfin1, hfin2] at h
        rw [h]
        exact hcol0 ((i : ℕ) - (j : ℕ)) (by omega) (by omega) (by omega)
      · have hmn : m < n := Nat.not_le.mp hnm
        rw [armLength_of_lt hmn] at hlt
        let d : ℕ := m - 1 - (i : ℕ)
        have h := hdiag d i j (by omega) (by omega)
        have hfin1 : (⟨(i : ℕ) + d, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hfin3 : (⟨(i : ℕ), by omega⟩ : Fin m) = i := Fin.ext rfl
        have hfin4 : (⟨(j : ℕ), by omega⟩ : Fin n) = j := Fin.ext rfl
        rw [hfin1, hfin3, hfin4] at h
        rw [← h]
        exact hrowLast ((j : ℕ) + d) (by omega) (by omega)
  · intro hM
    ext i j
    rw [upperJordanBlock_zero_mul_apply, mul_upperJordanBlock_zero_apply]
    have hi : (i : ℕ) < m := i.isLt
    have hj : (j : ℕ) < n := j.isLt
    by_cases hi1 : (i : ℕ) + 1 < m <;> by_cases hj0 : 0 < (j : ℕ)
    · simp only [hi1, hj0, ↓reduceDIte]
      apply hM.eq_of_armLength_eq
      by_cases hnm : n ≤ m
      · rw [armLength_of_ge hnm, armLength_of_ge hnm]
        dsimp only
        omega
      · have hmn : m < n := Nat.not_le.mp hnm
        rw [armLength_of_lt hmn, armLength_of_lt hmn]
        dsimp only
        omega
    · simp only [hi1, hj0, ↓reduceDIte]
      apply hM.eq_zero_of_armLength_lt_zero
      by_cases hnm : n ≤ m
      · rw [armLength_of_ge hnm]
        dsimp only
        omega
      · have hmn : m < n := Nat.not_le.mp hnm
        rw [armLength_of_lt hmn]
        dsimp only
        omega
    · simp only [hi1, hj0, ↓reduceDIte]
      symm
      apply hM.eq_zero_of_armLength_lt_zero
      by_cases hnm : n ≤ m
      · rw [armLength_of_ge hnm]
        dsimp only
        omega
      · have hmn : m < n := Nat.not_le.mp hnm
        rw [armLength_of_lt hmn]
        dsimp only
        omega
    · simp [hi1, hj0]

/-- The zero matrix is a TA-matrix. -/
theorem IsTAMatrix.zero [Semiring R] : (0 : Matrix (Fin m) (Fin n) R).IsTAMatrix :=
  (upperJordanBlock_zero_mul_eq_mul_iff_isTAMatrix 0).mp (by simp)

/-- The sum of two TA-matrices is a TA-matrix. -/
theorem IsTAMatrix.add [Semiring R] {M N : Matrix (Fin m) (Fin n) R}
    (hM : M.IsTAMatrix) (hN : N.IsTAMatrix) : (M + N).IsTAMatrix := by
  rw [← upperJordanBlock_zero_mul_eq_mul_iff_isTAMatrix] at hM hN ⊢
  rw [Matrix.mul_add, Matrix.add_mul, hM, hN]

/-- The negation of a TA-matrix over a ring is a TA-matrix. -/
theorem IsTAMatrix.neg [Ring R] {M : Matrix (Fin m) (Fin n) R} (hM : M.IsTAMatrix) :
    (-M).IsTAMatrix := by
  rw [← upperJordanBlock_zero_mul_eq_mul_iff_isTAMatrix] at hM ⊢
  rw [Matrix.mul_neg, Matrix.neg_mul, hM]

/-- A left scalar multiple of a TA-matrix over a semiring is a TA-matrix. -/
theorem IsTAMatrix.smul [Semiring R] (c : R) {M : Matrix (Fin m) (Fin n) R}
    (hM : M.IsTAMatrix) : (c • M).IsTAMatrix := by
  obtain ⟨a, ha⟩ := (isTAMatrix_iff_exists_coeff M).mp hM
  refine (isTAMatrix_iff_exists_coeff (c • M)).mpr ⟨fun d ↦ c * a d, fun i j ↦ ?_⟩
  rw [Matrix.smul_apply, ha i j, smul_eq_mul]
  split_ifs <;> simp

/-- The product of two conformable TA-matrices over a semiring is a TA-matrix. -/
theorem IsTAMatrix.mul [Semiring R] {p : ℕ} {M : Matrix (Fin m) (Fin n) R}
    {N : Matrix (Fin n) (Fin p) R} (hM : M.IsTAMatrix) (hN : N.IsTAMatrix) :
    (M * N).IsTAMatrix := by
  rw [← upperJordanBlock_zero_mul_eq_mul_iff_isTAMatrix] at hM hN ⊢
  rw [← Matrix.mul_assoc, hM, Matrix.mul_assoc, hN, ← Matrix.mul_assoc]

/-- The identity matrix `1 : Matrix (Fin n) (Fin n) R` is a TA-matrix. -/
theorem IsTAMatrix.one [Semiring R] : (1 : Matrix (Fin n) (Fin n) R).IsTAMatrix :=
  (upperJordanBlock_zero_mul_eq_mul_iff_isTAMatrix 1).mp (by simp)

/-- Every nilpotent upper Jordan block `upperJordanBlock n 0` is a TA-matrix. -/
theorem IsTAMatrix.upperJordanBlock_zero [Semiring R] (n : ℕ) :
    (upperJordanBlock n (0 : R)).IsTAMatrix :=
  (upperJordanBlock_zero_mul_eq_mul_iff_isTAMatrix (upperJordanBlock n (0 : R))).mp rfl

end TAMatrix

/-! ### 3. Centralizer of block-diagonal nilpotent Jordan normal forms -/

section JordanNormalCentralizer

/-- Extract the `(p, q)` subblock of size `r p × r q` from an `N × N` matrix `B` partitioned
according to `r : Fin s → ℕ` with `∑ k, r k = N`. -/
def jordanBlockExtract {s N : ℕ} {R : Type*} (r : Fin s → ℕ) (hsum : ∑ k, r k = N)
    (B : Matrix (Fin N) (Fin N) R) (p q : Fin s) : Matrix (Fin (r p)) (Fin (r q)) R :=
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  Matrix.of fun i j ↦ B (e ⟨p, i⟩) (e ⟨q, j⟩)

/-- Definitional expansion of `Matrix.jordanBlockExtract`. -/
theorem jordanBlockExtract_def {s N : ℕ} {R : Type*} (r : Fin s → ℕ) (hsum : ∑ k, r k = N)
    (B : Matrix (Fin N) (Fin N) R) (p q : Fin s) :
    jordanBlockExtract r hsum B p q =
      let e := finSigmaFinEquiv.trans (finCongr hsum)
      Matrix.of fun i j ↦ B (e ⟨p, i⟩) (e ⟨q, j⟩) :=
  rfl

/-- Entrywise evaluation of `Matrix.jordanBlockExtract`. -/
@[simp, grind =]
theorem jordanBlockExtract_apply {s N : ℕ} {R : Type*} (r : Fin s → ℕ) (hsum : ∑ k, r k = N)
    (B : Matrix (Fin N) (Fin N) R) (p q : Fin s) (i : Fin (r p)) (j : Fin (r q)) :
    jordanBlockExtract r hsum B p q i j =
      B (finSigmaFinEquiv.trans (finCongr hsum) ⟨p, i⟩)
        (finSigmaFinEquiv.trans (finCongr hsum) ⟨q, j⟩) :=
  rfl

private theorem jordanNormalMatrix_zero_mul_block_apply {s N : ℕ} {R : Type*} [Semiring R]
    (r : Fin s → ℕ) (hsum : ∑ k, r k = N) (B : Matrix (Fin N) (Fin N) R)
    (p q : Fin s) (i : Fin (r p)) (j : Fin (r q)) :
    (jordanNormalMatrix r (fun _ ↦ (0 : R)) hsum * B)
        (finSigmaFinEquiv.trans (finCongr hsum) ⟨p, i⟩)
        (finSigmaFinEquiv.trans (finCongr hsum) ⟨q, j⟩) =
      (upperJordanBlock (r p) (0 : R) * jordanBlockExtract r hsum B p q) i j := by
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single p]
  · rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    change jordanNormalMatrix r (fun _ ↦ (0 : R)) hsum
        (Fin.cast hsum (finSigmaFinEquiv ⟨p, i⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨p, i'⟩)) *
        B (e ⟨p, i'⟩) (e ⟨q, j⟩) =
      upperJordanBlock (r p) (0 : R) i i' * jordanBlockExtract r hsum B p q i' j
    rw [jordanNormalMatrix_apply_same, jordanBlockExtract_apply]
  · intro p' _ hp'
    refine Finset.sum_eq_zero fun i' _ ↦ ?_
    change jordanNormalMatrix r (fun _ ↦ (0 : R)) hsum
        (Fin.cast hsum (finSigmaFinEquiv ⟨p, i⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨p', i'⟩)) *
        B (e ⟨p', i'⟩) (e ⟨q, j⟩) = 0
    rw [jordanNormalMatrix_apply_ne r (fun _ ↦ (0 : R)) hsum hp'.symm, zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ p))

private theorem mul_jordanNormalMatrix_zero_block_apply {s N : ℕ} {R : Type*} [Semiring R]
    (r : Fin s → ℕ) (hsum : ∑ k, r k = N) (B : Matrix (Fin N) (Fin N) R)
    (p q : Fin s) (i : Fin (r p)) (j : Fin (r q)) :
    (B * jordanNormalMatrix r (fun _ ↦ (0 : R)) hsum)
        (finSigmaFinEquiv.trans (finCongr hsum) ⟨p, i⟩)
        (finSigmaFinEquiv.trans (finCongr hsum) ⟨q, j⟩) =
      (jordanBlockExtract r hsum B p q * upperJordanBlock (r q) (0 : R)) i j := by
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single q]
  · rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    change B (e ⟨p, i⟩) (e ⟨q, j'⟩) *
        jordanNormalMatrix r (fun _ ↦ (0 : R)) hsum
          (Fin.cast hsum (finSigmaFinEquiv ⟨q, j'⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨q, j⟩)) =
      jordanBlockExtract r hsum B p q i j' * upperJordanBlock (r q) (0 : R) j' j
    rw [jordanNormalMatrix_apply_same, jordanBlockExtract_apply]
  · intro q' _ hq'
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    change B (e ⟨p, i⟩) (e ⟨q', j'⟩) *
        jordanNormalMatrix r (fun _ ↦ (0 : R)) hsum
          (Fin.cast hsum (finSigmaFinEquiv ⟨q', j'⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨q, j⟩)) = 0
    rw [jordanNormalMatrix_apply_ne r (fun _ ↦ (0 : R)) hsum hq', mul_zero]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ q))

/-- **Turnbull--Aitken centralizer theorem.** Over any semiring `R`, an `N × N` matrix `B`
commutes with the block-diagonal nilpotent Jordan matrix `jordanNormalMatrix λ (fun _ ↦ 0) hsum`
if and only if every `(p, q)` subblock `jordanBlockExtract λ hsum B p q` is a TA-matrix. -/
theorem commute_jordanNormalMatrix_zero_iff {s N : ℕ} {R : Type*} [Semiring R]
    (lam : Fin s → ℕ) (hsum : ∑ k, lam k = N) (B : Matrix (Fin N) (Fin N) R) :
    Commute (jordanNormalMatrix lam (fun _ ↦ (0 : R)) hsum) B ↔
      ∀ p q : Fin s, (jordanBlockExtract lam hsum B p q).IsTAMatrix := by
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  rw [commute_iff_eq]
  constructor
  · intro hcomm p q
    rw [← upperJordanBlock_zero_mul_eq_mul_iff_isTAMatrix]
    ext i j
    rw [← jordanNormalMatrix_zero_mul_block_apply, ← mul_jordanNormalMatrix_zero_block_apply]
    exact congrFun (congrFun hcomm (e ⟨p, i⟩)) (e ⟨q, j⟩)
  · intro hta
    ext a b
    obtain ⟨⟨p, i⟩, rfl⟩ := e.surjective a
    obtain ⟨⟨q, j⟩, rfl⟩ := e.surjective b
    rw [jordanNormalMatrix_zero_mul_block_apply, mul_jordanNormalMatrix_zero_block_apply]
    have hcomm := (upperJordanBlock_zero_mul_eq_mul_iff_isTAMatrix
      (jordanBlockExtract lam hsum B p q)).mpr (hta p q)
    exact congrFun (congrFun hcomm i) j

end JordanNormalCentralizer

end Matrix
