module

public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg

import Mathlib.Algebra.Order.Field.Basic

/-!
# Bapat's Congruence and Mikkawy's Tridiagonal Pivot Algorithm

This module develops Bapat's congruence reduction for symmetric max-indexed matrices and Mikkawy's
recursive diagonal-pivot determinant factorization for tridiagonal matrices:

1. **Symmetric max-indexed matrices (`Matrix.symmetricMaxMatrix`)**: the `n × n` symmetric matrix
   with zero diagonal and off-diagonal `(i, j)`-entry `α (max (i : ℕ) (j : ℕ))` (`i ≠ j`),
   together with defining equations, entrywise evaluation, symmetry, leading principal submatrix
   stability, and `Matrix.map` naturality.
2. **Bapat's congruence and tridiagonal reduction (`Matrix.bapatCongruenceMatrix`,
   `Matrix.bapatTridiagonal`)**: the unit-diagonal upper-bidiagonal matrix `C_n` with `-1` on the
   first superdiagonal satisfies `det C_n = 1` over any commutative ring, and over any ring `R`
   transforms `symmetricMaxMatrix α n` by congruence `C_n * M_n * C_nᵀ` into the symmetric
   tridiagonal matrix `bapatTridiagonal α n` with off-diagonal `α (i + 1)` and diagonal
   `-2 * α (i + 1)` (`i + 1 < n`, `0` at `i = n - 1`), yielding
   `(symmetricMaxMatrix α n).det = (bapatTridiagonal α n).det` over any commutative ring `R`.
3. **Mikkawy's tridiagonal pivot recursion (`Matrix.tridiagonalPivot`)**: over a field `K`,
   defining `d 0 = b 0` and `d (i + 1) = b (i + 1) - (a i / d i) * c i`, when
   `∀ i, i + 1 < n → d i ≠ 0` the three-term recurrence `Matrix.det_tridiagonalMatrix_add_two`
   yields `(tridiagonalMatrix a b c n).det = ∏ i : Fin n, d i`.
4. **Unconditional unit-offdiagonal nonvanishing**: over any linearly ordered field `K`
   (`Field K`, `LinearOrder K`, `IsStrictOrderedRing K`), whenever `|β (i + 1)| = 1` (in
   particular `β (i + 1) = 1 ∨ β (i + 1) = -1`) for all `i + 1 < n`, the Bapat–Mikkawy pivots
   satisfy `1 < |d i|` and hence `d i ≠ 0` for all `i + 1 < n`, giving
   `(symmetricMaxMatrix β n).det = ∏ i : Fin n, d i` unconditionally.
5. **Rational witnesses**: explicit `n = 6` verification for `β = [1, 1, -1, -1, -1, -1]` with
   pivot sequence `(-2, 5/2, 8/5, 11/8, 14/11, -11/14)` and determinant `11`, and an `n = 2`
   sharpness counterexample with `a = 1, b = 0, c = 1` where `tridiagonalPivot a b c 0 = 0` and
   `det = -1 ≠ 0 = ∏ i, d i`.

## Main declarations

* `Matrix.symmetricMaxMatrix`, `Matrix.bapatCongruenceMatrix`, `Matrix.bapatTridiagonal`,
  `Matrix.tridiagonalPivot`
* `Matrix.isSymm_symmetricMaxMatrix`, `Matrix.map_symmetricMaxMatrix`,
  `Matrix.det_bapatCongruenceMatrix`, `Matrix.isTridiagonal_bapatTridiagonal`
* `Matrix.bapatCongruenceMatrix_mul_symmetricMaxMatrix_mul_transpose`,
  `Matrix.det_symmetricMaxMatrix_eq_det_bapatTridiagonal`
* `Matrix.det_tridiagonalMatrix_eq_prod_tridiagonalPivot`,
  `Matrix.det_tridiagonalMatrix_eq_prod_range_tridiagonalPivot`,
  `Matrix.det_bapatTridiagonal_eq_prod_tridiagonalPivot`,
  `Matrix.det_symmetricMaxMatrix_eq_prod_tridiagonalPivot_of_ne_zero`
* `Matrix.one_lt_abs_tridiagonalPivot_bapat`, `Matrix.tridiagonalPivot_bapat_ne_zero`,
  `Matrix.det_symmetricMaxMatrix_eq_prod_tridiagonalPivot`,
  `Matrix.det_symmetricMaxMatrix_eq_prod_range_tridiagonalPivot`,
  `Matrix.one_lt_abs_tridiagonalPivot_bapat_of_eq_one_or_neg_one`,
  `Matrix.tridiagonalPivot_bapat_ne_zero_of_eq_one_or_neg_one`,
  `Matrix.det_symmetricMaxMatrix_eq_prod_tridiagonalPivot_of_eq_one_or_neg_one`,
  `Matrix.det_symmetricMaxMatrix_eq_prod_range_tridiagonalPivot_of_eq_one_or_neg_one`
* `Matrix.symmetricMaxMatrix_witness_fin_six`,
  `Matrix.det_tridiagonalMatrix_pivot_zero_sharpness`

## References

* Santanu Mandal, Ranjit Mehatari, *On the Seidel spectrum of threshold graphs*,
  arXiv:2101.03364 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

open Finset

/-! ### 1. Symmetric max-indexed matrices -/

section SymmetricMaxMatrix

variable {R : Type*}

/-- The `n × n` symmetric matrix with zero diagonal and off-diagonal `(i, j)`-entry
`α (max (i : ℕ) (j : ℕ))` for `i ≠ j`. -/
def symmetricMaxMatrix [Zero R] (α : ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  of fun i j : Fin n ↦ if (i : ℕ) = j then 0 else α (max (i : ℕ) (j : ℕ))

/-- Definitional equation for `Matrix.symmetricMaxMatrix`. -/
theorem symmetricMaxMatrix_def [Zero R] (α : ℕ → R) (n : ℕ) :
    symmetricMaxMatrix α n =
      of fun i j : Fin n ↦ if (i : ℕ) = j then 0 else α (max (i : ℕ) (j : ℕ)) := rfl

/-- Entrywise evaluation of `Matrix.symmetricMaxMatrix`. -/
@[simp, grind =]
theorem symmetricMaxMatrix_apply [Zero R] (α : ℕ → R) {n : ℕ} (i j : Fin n) :
    symmetricMaxMatrix α n i j =
      if (i : ℕ) = j then 0 else α (max (i : ℕ) (j : ℕ)) := rfl

/-- Every `Matrix.symmetricMaxMatrix` is symmetric (`Aᵀ = A`). -/
@[simp]
theorem isSymm_symmetricMaxMatrix [Zero R] (α : ℕ → R) (n : ℕ) :
    (symmetricMaxMatrix α n).IsSymm := by
  refine IsSymm.ext fun i j ↦ ?_
  rw [symmetricMaxMatrix_apply, symmetricMaxMatrix_apply, max_comm]
  split_ifs with h1 h2 h2
  · rfl
  · omega
  · omega
  · rfl

/-- Transposing `Matrix.symmetricMaxMatrix` leaves it unchanged. -/
@[simp, grind =]
theorem symmetricMaxMatrix_transpose [Zero R] (α : ℕ → R) (n : ℕ) :
    (symmetricMaxMatrix α n)ᵀ = symmetricMaxMatrix α n :=
  (isSymm_symmetricMaxMatrix α n).eq

/-- Leading `k × k` principal submatrix stability for `Matrix.symmetricMaxMatrix`. -/
@[simp, grind =]
theorem submatrix_castLE_symmetricMaxMatrix [Zero R] (α : ℕ → R) {k n : ℕ} (h : k ≤ n) :
    (symmetricMaxMatrix α n).submatrix (Fin.castLE h) (Fin.castLE h) =
      symmetricMaxMatrix α k := by
  ext i j; simp

/-- Semiring-homomorphism naturality of `Matrix.symmetricMaxMatrix` under `Matrix.map`. -/
@[simp, grind =]
theorem map_symmetricMaxMatrix {S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (α : ℕ → R) (n : ℕ) :
    (symmetricMaxMatrix α n).map f = symmetricMaxMatrix (fun k ↦ f (α k)) n := by
  ext i j
  rw [map_apply, symmetricMaxMatrix_apply, symmetricMaxMatrix_apply]
  split_ifs <;> simp

/-- Bundled `RingHom.mapMatrix` naturality of `Matrix.symmetricMaxMatrix`. -/
theorem mapMatrix_symmetricMaxMatrix {S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (α : ℕ → R) (n : ℕ) :
    f.mapMatrix (symmetricMaxMatrix α n) = symmetricMaxMatrix (fun k ↦ f (α k)) n :=
  map_symmetricMaxMatrix f α n

end SymmetricMaxMatrix

/-! ### 2. Bapat's congruence matrix -/

section BapatCongruenceMatrix

variable {R : Type*}

/-- The `n × n` unit-diagonal upper-bidiagonal congruence matrix with `1` on the main diagonal
and `-1` on the first superdiagonal (`(i, i + 1)`). -/
def bapatCongruenceMatrix [Zero R] [One R] [Neg R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  of fun i j : Fin n ↦ if (i : ℕ) = j then 1 else if (i : ℕ) + 1 = j then -1 else 0

/-- Definitional equation for `Matrix.bapatCongruenceMatrix`. -/
theorem bapatCongruenceMatrix_def [Zero R] [One R] [Neg R] (n : ℕ) :
    bapatCongruenceMatrix (R := R) n =
      of fun i j : Fin n ↦ if (i : ℕ) = j then 1 else if (i : ℕ) + 1 = j then -1 else 0 := rfl

/-- Entrywise evaluation of `Matrix.bapatCongruenceMatrix`. -/
@[simp, grind =]
theorem bapatCongruenceMatrix_apply [Zero R] [One R] [Neg R] {n : ℕ} (i j : Fin n) :
    bapatCongruenceMatrix (R := R) n i j =
      if (i : ℕ) = j then 1 else if (i : ℕ) + 1 = j then -1 else 0 := rfl

/-- Every `Matrix.bapatCongruenceMatrix` is upper triangular (`Matrix.IsUpperTriangular`). -/
@[simp]
theorem isUpperTriangular_bapatCongruenceMatrix [Zero R] [One R] [Neg R] (n : ℕ) :
    (bapatCongruenceMatrix (R := R) n).IsUpperTriangular := by
  intro i j hij
  rw [bapatCongruenceMatrix_apply]
  have hij' : (j : ℕ) < (i : ℕ) := hij
  split_ifs <;> first | rfl | omega

/-- Leading `k × k` principal submatrix stability for `Matrix.bapatCongruenceMatrix`. -/
@[simp, grind =]
theorem submatrix_castLE_bapatCongruenceMatrix [Zero R] [One R] [Neg R] {k n : ℕ} (h : k ≤ n) :
    (bapatCongruenceMatrix (R := R) n).submatrix (Fin.castLE h) (Fin.castLE h) =
      bapatCongruenceMatrix (R := R) k := by
  ext i j; simp

/-- Ring-homomorphism naturality of `Matrix.bapatCongruenceMatrix` under `Matrix.map`. -/
@[simp, grind =]
theorem map_bapatCongruenceMatrix {S : Type*} [Ring R] [Ring S] (f : R →+* S) (n : ℕ) :
    (bapatCongruenceMatrix (R := R) n).map f = bapatCongruenceMatrix (R := S) n := by
  ext i j
  rw [map_apply, bapatCongruenceMatrix_apply, bapatCongruenceMatrix_apply]
  split_ifs <;> simp

/-- Bundled `RingHom.mapMatrix` naturality of `Matrix.bapatCongruenceMatrix`. -/
theorem mapMatrix_bapatCongruenceMatrix {S : Type*} [Ring R] [Ring S] (f : R →+* S) (n : ℕ) :
    f.mapMatrix (bapatCongruenceMatrix (R := R) n) = bapatCongruenceMatrix (R := S) n :=
  map_bapatCongruenceMatrix f n

/-- Over any commutative ring `R`, `Matrix.bapatCongruenceMatrix n` has determinant `1`. -/
@[simp]
theorem det_bapatCongruenceMatrix [CommRing R] (n : ℕ) :
    (bapatCongruenceMatrix (R := R) n).det = 1 := by
  rw [det_of_isUpperTriangular (isUpperTriangular_bapatCongruenceMatrix n)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp

private theorem bapatCongruenceMatrix_mul_apply [Ring R] {m n : ℕ}
    (A : Matrix (Fin n) (Fin m) R) (i : Fin n) (j : Fin m) :
    (bapatCongruenceMatrix (R := R) n * A) i j =
      if h : (i : ℕ) + 1 < n then A i j - A ⟨(i : ℕ) + 1, h⟩ j else A i j := by
  rw [Matrix.mul_apply]
  by_cases hi : (i : ℕ) + 1 < n
  · simp only [hi, ↓reduceDIte]
    let i' : Fin n := ⟨(i : ℕ) + 1, hi⟩
    have hne : i' ≠ i := by intro h; have := congrArg Fin.val h; dsimp [i'] at this; omega
    have hmem : i' ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i'⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _ hmem]
    have hzero :
        (∑ k ∈ (Finset.univ.erase i).erase i',
          bapatCongruenceMatrix (R := R) n i k * A k j) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hki' : k ≠ i' := (Finset.mem_erase.mp hk).1
      have hkval1 : (i : ℕ) ≠ (k : ℕ) := fun h ↦ hki (Fin.ext h.symm)
      have hkval2 : (i : ℕ) + 1 ≠ (k : ℕ) := fun h ↦ hki' (Fin.ext h.symm)
      simp only [bapatCongruenceMatrix_apply, hkval1, hkval2, ↓reduceIte, zero_mul]
    rw [hzero, add_zero]
    have hc1 : bapatCongruenceMatrix (R := R) n i i = 1 := by simp
    have hc2 : bapatCongruenceMatrix (R := R) n i i' = -1 := by
      have hne' : (i : ℕ) ≠ (i' : ℕ) := by dsimp [i']; omega
      have heq' : (i : ℕ) + 1 = (i' : ℕ) := by dsimp [i']
      simp [hne', heq']
    rw [hc1, hc2, one_mul, neg_one_mul, ← sub_eq_add_neg]
  · simp only [hi, ↓reduceDIte]
    rw [Finset.sum_eq_single i]
    · simp only [bapatCongruenceMatrix_apply, ↓reduceIte, one_mul]
    · intro k _ hki
      have hkval1 : (i : ℕ) ≠ (k : ℕ) := fun h ↦ hki (Fin.ext h.symm)
      have hkval2 : (i : ℕ) + 1 ≠ (k : ℕ) := fun h ↦ hi (h ▸ k.isLt)
      simp only [bapatCongruenceMatrix_apply, hkval1, hkval2, ↓reduceIte, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem

private theorem mul_bapatCongruenceMatrix_transpose_apply [Ring R] {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    (B * (bapatCongruenceMatrix (R := R) n)ᵀ) i j =
      if h : (j : ℕ) + 1 < n then B i j - B i ⟨(j : ℕ) + 1, h⟩ else B i j := by
  rw [Matrix.mul_apply]
  by_cases hj : (j : ℕ) + 1 < n
  · simp only [hj, ↓reduceDIte]
    let j' : Fin n := ⟨(j : ℕ) + 1, hj⟩
    have hne : j' ≠ j := by intro h; have := congrArg Fin.val h; dsimp [j'] at this; omega
    have hmem : j' ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j'⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase (Finset.univ.erase j) _ hmem]
    have hzero :
        (∑ k ∈ (Finset.univ.erase j).erase j',
          B i k * (bapatCongruenceMatrix (R := R) n)ᵀ k j) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hkj' : k ≠ j' := (Finset.mem_erase.mp hk).1
      have hkval1 : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hkj (Fin.ext h.symm)
      have hkval2 : (j : ℕ) + 1 ≠ (k : ℕ) := fun h ↦ hkj' (Fin.ext h.symm)
      simp only [transpose_apply, bapatCongruenceMatrix_apply, hkval1, hkval2, ↓reduceIte, mul_zero]
    rw [hzero, add_zero]
    have hc1 : (bapatCongruenceMatrix (R := R) n)ᵀ j j = 1 := by simp
    have hc2 : (bapatCongruenceMatrix (R := R) n)ᵀ j' j = -1 := by
      have hne' : (j : ℕ) ≠ (j' : ℕ) := by dsimp [j']; omega
      have heq' : (j : ℕ) + 1 = (j' : ℕ) := by dsimp [j']
      simp [hne', heq']
    rw [hc1, hc2, mul_one, mul_neg_one, ← sub_eq_add_neg]
  · simp only [hj, ↓reduceDIte]
    rw [Finset.sum_eq_single j]
    · simp only [transpose_apply, bapatCongruenceMatrix_apply, ↓reduceIte, mul_one]
    · intro k _ hkj
      have hkval1 : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hkj (Fin.ext h.symm)
      have hkval2 : (j : ℕ) + 1 ≠ (k : ℕ) := fun h ↦ hj (h ▸ k.isLt)
      simp only [transpose_apply, bapatCongruenceMatrix_apply, hkval1, hkval2, ↓reduceIte, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem

end BapatCongruenceMatrix

/-! ### 3. Bapat's tridiagonal matrix and congruence theorem -/

section BapatTridiagonal

variable {R : Type*}

/-- The symmetric `n × n` tridiagonal matrix obtained from `Matrix.symmetricMaxMatrix α n` by
Bapat's congruence: off-diagonal entries `α (i + 1)` at `(i, i + 1)` and `(i + 1, i)`, and main
diagonal `-2 * α (i + 1)` for `i + 1 < n` (`0` at `i = n - 1`). -/
def bapatTridiagonal [Ring R] (α : ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  tridiagonalMatrix (fun j ↦ α (j + 1))
    (fun i ↦ if i + 1 < n then -2 * α (i + 1) else 0) (fun i ↦ α (i + 1)) n

/-- Definitional equation for `Matrix.bapatTridiagonal`. -/
theorem bapatTridiagonal_def [Ring R] (α : ℕ → R) (n : ℕ) :
    bapatTridiagonal α n =
      tridiagonalMatrix (fun j ↦ α (j + 1))
        (fun i ↦ if i + 1 < n then -2 * α (i + 1) else 0) (fun i ↦ α (i + 1)) n := rfl

/-- Entrywise evaluation of `Matrix.bapatTridiagonal`. -/
@[simp, grind =]
theorem bapatTridiagonal_apply [Ring R] (α : ℕ → R) {n : ℕ} (i j : Fin n) :
    bapatTridiagonal α n i j =
      if (i : ℕ) = j then if (i : ℕ) + 1 < n then -2 * α ((i : ℕ) + 1) else 0
      else if (i : ℕ) + 1 = j then α ((i : ℕ) + 1)
      else if (i : ℕ) = (j : ℕ) + 1 then α ((j : ℕ) + 1)
      else 0 := rfl

/-- Every `Matrix.bapatTridiagonal` satisfies `Matrix.IsTridiagonal`. -/
@[simp]
theorem isTridiagonal_bapatTridiagonal [Ring R] (α : ℕ → R) (n : ℕ) :
    (bapatTridiagonal α n).IsTridiagonal :=
  isTridiagonal_tridiagonalMatrix _ _ _ n

/-- Every `Matrix.bapatTridiagonal` is upper Hessenberg. -/
@[simp]
theorem isUpperHessenberg_bapatTridiagonal [Ring R] (α : ℕ → R) (n : ℕ) :
    (bapatTridiagonal α n).IsUpperHessenberg :=
  isUpperHessenberg_tridiagonalMatrix _ _ _ n

/-- Every `Matrix.bapatTridiagonal` is symmetric (`Aᵀ = A`). -/
@[simp]
theorem isSymm_bapatTridiagonal [Ring R] (α : ℕ → R) (n : ℕ) :
    (bapatTridiagonal α n).IsSymm := by
  rw [IsSymm, bapatTridiagonal_def, tridiagonalMatrix_transpose]

/-- Transposing `Matrix.bapatTridiagonal` leaves it unchanged. -/
@[simp, grind =]
theorem bapatTridiagonal_transpose [Ring R] (α : ℕ → R) (n : ℕ) :
    (bapatTridiagonal α n)ᵀ = bapatTridiagonal α n :=
  (isSymm_bapatTridiagonal α n).eq

/-- Ring-homomorphism naturality of `Matrix.bapatTridiagonal` under `Matrix.map`. -/
@[simp, grind =]
theorem map_bapatTridiagonal {S : Type*} [Ring R] [Ring S] (f : R →+* S) (α : ℕ → R) (n : ℕ) :
    (bapatTridiagonal α n).map f = bapatTridiagonal (fun k ↦ f (α k)) n := by
  rw [bapatTridiagonal_def, map_tridiagonalMatrix, bapatTridiagonal_def]
  congr 1
  ext k
  split_ifs <;> simp [map_ofNat]

/-- Bundled `RingHom.mapMatrix` naturality of `Matrix.bapatTridiagonal`. -/
theorem mapMatrix_bapatTridiagonal {S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (α : ℕ → R) (n : ℕ) :
    f.mapMatrix (bapatTridiagonal α n) = bapatTridiagonal (fun k ↦ f (α k)) n :=
  map_bapatTridiagonal f α n

private theorem neg_sub_eq_neg_two_mul [Ring R] (x : R) : -x - x = -2 * x := by
  rw [sub_eq_add_neg, neg_mul, two_mul, neg_add]

private theorem symmetricMaxMatrix_apply_of_lt [Zero R] (α : ℕ → R) {n : ℕ} {i j : Fin n}
    (h : (i : ℕ) < j) : symmetricMaxMatrix α n i j = α (j : ℕ) := by
  simp only [symmetricMaxMatrix_apply, Nat.ne_of_lt h, ↓reduceIte, max_eq_right (Nat.le_of_lt h)]

private theorem symmetricMaxMatrix_apply_of_gt [Zero R] (α : ℕ → R) {n : ℕ} {i j : Fin n}
    (h : (j : ℕ) < i) : symmetricMaxMatrix α n i j = α (i : ℕ) := by
  simp only [symmetricMaxMatrix_apply, Nat.ne_of_gt h, ↓reduceIte, max_eq_left (Nat.le_of_lt h)]

private theorem symmetricMaxMatrix_apply_self [Zero R] (α : ℕ → R) {n : ℕ} (i : Fin n) :
    symmetricMaxMatrix α n i i = 0 := by
  simp

/-- **Bapat's congruence theorem.** Over any ring `R`,
`bapatCongruenceMatrix n * symmetricMaxMatrix α n * (bapatCongruenceMatrix n)ᵀ =`
`bapatTridiagonal α n`. -/
theorem bapatCongruenceMatrix_mul_symmetricMaxMatrix_mul_transpose [Ring R]
    (α : ℕ → R) (n : ℕ) :
    bapatCongruenceMatrix n * symmetricMaxMatrix α n * (bapatCongruenceMatrix n)ᵀ =
      bapatTridiagonal α n := by
  ext i j
  rw [mul_bapatCongruenceMatrix_transpose_apply, bapatTridiagonal_apply]
  by_cases hi : (i : ℕ) + 1 < n <;> by_cases hj : (j : ℕ) + 1 < n
  · simp only [hi, hj, ↓reduceDIte, bapatCongruenceMatrix_mul_apply]
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hji
    · have hne1 : (i : ℕ) ≠ j := Nat.ne_of_lt hij
      by_cases hij1 : (i : ℕ) + 1 = j
      · have heq : (⟨(i : ℕ) + 1, hi⟩ : Fin n) = j := Fin.ext hij1
        rw [symmetricMaxMatrix_apply_of_lt α hij, heq, symmetricMaxMatrix_apply_self,
          symmetricMaxMatrix_apply_of_lt α (show (i : ℕ) < (⟨(j : ℕ) + 1, hj⟩ : Fin n) by
            simp; omega),
          symmetricMaxMatrix_apply_of_lt α (show (j : ℕ) < (⟨(j : ℕ) + 1, hj⟩ : Fin n) by
            simp)]
        simp only [hne1, hij1, ↓reduceIte, sub_zero, sub_self]
      · have hne2 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
        rw [symmetricMaxMatrix_apply_of_lt α hij,
          symmetricMaxMatrix_apply_of_lt α (show ((⟨(i : ℕ) + 1, hi⟩ : Fin n) : ℕ) < j by
            simp; omega),
          symmetricMaxMatrix_apply_of_lt α (show (i : ℕ) < (⟨(j : ℕ) + 1, hj⟩ : Fin n) by
            simp; omega),
          symmetricMaxMatrix_apply_of_lt α (show ((⟨(i : ℕ) + 1, hi⟩ : Fin n) : ℕ) <
            (⟨(j : ℕ) + 1, hj⟩ : Fin n) by simp; omega)]
        simp only [hne1, hij1, hne2, ↓reduceIte, sub_self]
    · cases Fin.ext hij
      rw [symmetricMaxMatrix_apply_self,
        symmetricMaxMatrix_apply_of_gt α (show (i : ℕ) < (⟨(i : ℕ) + 1, hi⟩ : Fin n) by simp),
        symmetricMaxMatrix_apply_of_lt α (show (i : ℕ) < (⟨(i : ℕ) + 1, hi⟩ : Fin n) by simp),
        symmetricMaxMatrix_apply_self]
      simp only [↓reduceIte, zero_sub, sub_zero, neg_sub_eq_neg_two_mul]
    · have hne1 : (i : ℕ) ≠ j := Nat.ne_of_gt hji
      have hne2 : (i : ℕ) + 1 ≠ j := by omega
      by_cases hji1 : (i : ℕ) = (j : ℕ) + 1
      · have heq : (⟨(j : ℕ) + 1, hj⟩ : Fin n) = i := Fin.ext hji1.symm
        have hne1' : (j : ℕ) + 1 ≠ j := by omega
        have hne2' : (j : ℕ) + 1 + 1 ≠ j := by omega
        rw [symmetricMaxMatrix_apply_of_gt α hji,
          symmetricMaxMatrix_apply_of_gt α (show (j : ℕ) < (⟨(i : ℕ) + 1, hi⟩ : Fin n) by
            simp; omega),
          heq, symmetricMaxMatrix_apply_self,
          symmetricMaxMatrix_apply_of_gt α (show (i : ℕ) < (⟨(i : ℕ) + 1, hi⟩ : Fin n) by
            simp)]
        simp only [hji1, hne1', hne2', ↓reduceIte, zero_sub, sub_neg_eq_add, sub_add_cancel]
      · rw [symmetricMaxMatrix_apply_of_gt α hji,
          symmetricMaxMatrix_apply_of_gt α (show (j : ℕ) < (⟨(i : ℕ) + 1, hi⟩ : Fin n) by
            simp; omega),
          symmetricMaxMatrix_apply_of_gt α (show ((⟨(j : ℕ) + 1, hj⟩ : Fin n) : ℕ) < i by
            simp; omega),
          symmetricMaxMatrix_apply_of_gt α (show ((⟨(j : ℕ) + 1, hj⟩ : Fin n) : ℕ) <
            (⟨(i : ℕ) + 1, hi⟩ : Fin n) by simp; omega)]
        simp only [hne1, hne2, hji1, ↓reduceIte, sub_self]
  · have hij : (i : ℕ) < j := by omega
    have hne1 : (i : ℕ) ≠ j := Nat.ne_of_lt hij
    have hne2 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
    simp only [hi, hj, ↓reduceDIte, bapatCongruenceMatrix_mul_apply]
    by_cases hij1 : (i : ℕ) + 1 = j
    · have heq : (⟨(i : ℕ) + 1, hi⟩ : Fin n) = j := Fin.ext hij1
      rw [symmetricMaxMatrix_apply_of_lt α hij, heq, symmetricMaxMatrix_apply_self]
      simp only [hne1, hij1, ↓reduceIte, sub_zero]
    · rw [symmetricMaxMatrix_apply_of_lt α hij,
        symmetricMaxMatrix_apply_of_lt α (show ((⟨(i : ℕ) + 1, hi⟩ : Fin n) : ℕ) < j by
          simp; omega)]
      simp only [hne1, hij1, hne2, ↓reduceIte, sub_self]
  · have hji : (j : ℕ) < i := by omega
    have hne1 : (i : ℕ) ≠ j := Nat.ne_of_gt hji
    have hne2 : (i : ℕ) + 1 ≠ j := by omega
    simp only [hi, hj, ↓reduceDIte, bapatCongruenceMatrix_mul_apply]
    by_cases hji1 : (i : ℕ) = (j : ℕ) + 1
    · have heq : (⟨(j : ℕ) + 1, hj⟩ : Fin n) = i := Fin.ext hji1.symm
      have hne1' : (j : ℕ) + 1 ≠ j := by omega
      have hne2' : (j : ℕ) + 1 + 1 ≠ j := by omega
      rw [symmetricMaxMatrix_apply_of_gt α hji, heq, symmetricMaxMatrix_apply_self]
      simp only [hji1, hne1', hne2', ↓reduceIte, sub_zero]
    · rw [symmetricMaxMatrix_apply_of_gt α hji,
        symmetricMaxMatrix_apply_of_gt α (show ((⟨(j : ℕ) + 1, hj⟩ : Fin n) : ℕ) < i by
          simp; omega)]
      simp only [hne1, hne2, hji1, ↓reduceIte, sub_self]
  · have hij : (i : ℕ) = j := by omega
    cases Fin.ext hij
    simp only [hi, ↓reduceDIte, ↓reduceIte, bapatCongruenceMatrix_mul_apply,
      symmetricMaxMatrix_apply_self]

/-- **Determinantal Bapat congruence theorem.** Over any commutative ring `R`,
`(symmetricMaxMatrix α n).det = (bapatTridiagonal α n).det`. -/
theorem det_symmetricMaxMatrix_eq_det_bapatTridiagonal [CommRing R] (α : ℕ → R) (n : ℕ) :
    (symmetricMaxMatrix α n).det = (bapatTridiagonal α n).det := by
  have hcongr := congrArg det (bapatCongruenceMatrix_mul_symmetricMaxMatrix_mul_transpose α n)
  rw [det_mul, det_mul, det_transpose, det_bapatCongruenceMatrix, one_mul, mul_one] at hcongr
  exact hcongr

end BapatTridiagonal

/-! ### 4. Mikkawy's tridiagonal pivot recursion and determinant product theorem -/

section TridiagonalPivot

variable {K : Type*} [Field K]

/-- Mikkawy's recursive diagonal-pivot sequence for `tridiagonalMatrix a b c`:
`d 0 = b 0` and `d (i + 1) = b (i + 1) - (a i / d i) * c i`. -/
def tridiagonalPivot (a b c : ℕ → K) : ℕ → K
  | 0 => b 0
  | i + 1 => b (i + 1) - (a i / tridiagonalPivot a b c i) * c i

/-- Base pivot value `tridiagonalPivot a b c 0 = b 0`. -/
@[simp, grind =]
theorem tridiagonalPivot_zero (a b c : ℕ → K) : tridiagonalPivot a b c 0 = b 0 := rfl

/-- Inductive pivot recurrence
`tridiagonalPivot a b c (i + 1) = b (i + 1) - (a i / tridiagonalPivot a b c i) * c i`. -/
@[simp, grind =]
theorem tridiagonalPivot_succ (a b c : ℕ → K) (i : ℕ) :
    tridiagonalPivot a b c (i + 1) =
      b (i + 1) - (a i / tridiagonalPivot a b c i) * c i := rfl

/-- **Mikkawy's tridiagonal determinant product theorem (`Finset.prod_range` form).** Over any
field `K`, if `tridiagonalPivot a b c i ≠ 0` for all `i` with `i + 1 < n`, then
`(tridiagonalMatrix a b c n).det = ∏ i ∈ Finset.range n, tridiagonalPivot a b c i`. -/
theorem det_tridiagonalMatrix_eq_prod_range_tridiagonalPivot (a b c : ℕ → K) {n : ℕ}
    (h : ∀ i, i + 1 < n → tridiagonalPivot a b c i ≠ 0) :
    (tridiagonalMatrix a b c n).det = ∏ i ∈ Finset.range n, tridiagonalPivot a b c i := by
  refine det_tridiagonalMatrix_eq_of_threeTerm
    (u := fun m ↦ ∏ i ∈ Finset.range m, tridiagonalPivot a b c i) ?_ ?_ fun k hk ↦ ?_
  · simp
  · intro _; simp
  · have hk_ne : tridiagonalPivot a b c k ≠ 0 := h k (by omega)
    rw [Finset.prod_range_succ, Finset.prod_range_succ, tridiagonalPivot_succ]
    field_simp [hk_ne]

/-- **Mikkawy's tridiagonal determinant product theorem.** Over any field `K`, if
`tridiagonalPivot a b c i ≠ 0` for all `i` with `i + 1 < n`, then
`(tridiagonalMatrix a b c n).det = ∏ i : Fin n, tridiagonalPivot a b c i`. -/
theorem det_tridiagonalMatrix_eq_prod_tridiagonalPivot (a b c : ℕ → K) {n : ℕ}
    (h : ∀ i, i + 1 < n → tridiagonalPivot a b c i ≠ 0) :
    (tridiagonalMatrix a b c n).det = ∏ i : Fin n, tridiagonalPivot a b c i := by
  rw [Fin.prod_univ_eq_prod_range]
  exact det_tridiagonalMatrix_eq_prod_range_tridiagonalPivot a b c h

/-- Specialization of Mikkawy's determinant product theorem to `Matrix.bapatTridiagonal α n`. -/
theorem det_bapatTridiagonal_eq_prod_tridiagonalPivot (α : ℕ → K) {n : ℕ}
    (h : ∀ i, i + 1 < n →
      tridiagonalPivot (fun j ↦ α (j + 1)) (fun k ↦ if k + 1 < n then -2 * α (k + 1) else 0)
        (fun k ↦ α (k + 1)) i ≠ 0) :
    (bapatTridiagonal α n).det =
      ∏ i : Fin n,
        tridiagonalPivot (fun j ↦ α (j + 1)) (fun k ↦ if k + 1 < n then -2 * α (k + 1) else 0)
          (fun k ↦ α (k + 1)) i := by
  rw [bapatTridiagonal_def]
  exact det_tridiagonalMatrix_eq_prod_tridiagonalPivot _ _ _ h

/-- Conditional Bapat–Mikkawy determinant factorization of `Matrix.symmetricMaxMatrix α n` over
an arbitrary field `K`. -/
theorem det_symmetricMaxMatrix_eq_prod_tridiagonalPivot_of_ne_zero (α : ℕ → K) {n : ℕ}
    (h : ∀ i, i + 1 < n →
      tridiagonalPivot (fun j ↦ α (j + 1)) (fun k ↦ if k + 1 < n then -2 * α (k + 1) else 0)
        (fun k ↦ α (k + 1)) i ≠ 0) :
    (symmetricMaxMatrix α n).det =
      ∏ i : Fin n,
        tridiagonalPivot (fun j ↦ α (j + 1)) (fun k ↦ if k + 1 < n then -2 * α (k + 1) else 0)
          (fun k ↦ α (k + 1)) i := by
  rw [det_symmetricMaxMatrix_eq_det_bapatTridiagonal]
  exact det_bapatTridiagonal_eq_prod_tridiagonalPivot α h

end TridiagonalPivot

/-! ### 5. Unconditional unit-offdiagonal nonvanishing and determinant formula -/

section UnitOffdiagonal

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Strict pivot lower bound (`1 < |d i|`) for unit off-diagonals.** Over any linearly ordered
field `K`, if `|β (i + 1)| = 1` for all `i + 1 < n`, then every non-terminal Bapat–Mikkawy pivot
satisfies `1 < |d i|` for `i + 1 < n`. -/
theorem one_lt_abs_tridiagonalPivot_bapat {β : ℕ → K} {n : ℕ}
    (hβ : ∀ i, i + 1 < n → |β (i + 1)| = 1) {i : ℕ} (hi : i + 1 < n) :
    1 < |tridiagonalPivot (fun j ↦ β (j + 1))
      (fun k ↦ if k + 1 < n then -2 * β (k + 1) else 0) (fun k ↦ β (k + 1)) i| := by
  induction i with
  | zero =>
    simp only [tridiagonalPivot_zero, hi, ↓reduceIte, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : K) < 2), hβ 0 hi, mul_one]
    norm_num
  | succ m ih =>
    have hm : m + 1 < n := Nat.lt_of_succ_lt hi
    have ihm := ih hm
    set d := tridiagonalPivot (fun j ↦ β (j + 1))
      (fun k ↦ if k + 1 < n then -2 * β (k + 1) else 0) (fun k ↦ β (k + 1))
    have hdiag : |if (m + 1) + 1 < n then -2 * β ((m + 1) + 1) else 0| = 2 := by
      simp only [hi, ↓reduceIte, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : K) < 2),
        hβ (m + 1) hi, mul_one]
    have hratio : |(β (m + 1) / d m) * β (m + 1)| < 1 := by
      rw [abs_mul, abs_div, hβ m hm, mul_one, one_div]
      exact inv_lt_one_of_one_lt₀ ihm
    have htri : |if (m + 1) + 1 < n then -2 * β ((m + 1) + 1) else 0| -
        |(β (m + 1) / d m) * β (m + 1)| ≤ |d (m + 1)| := by
      simpa [d, tridiagonalPivot_succ] using
        abs_sub_abs_le_abs_sub (if (m + 1) + 1 < n then -2 * β ((m + 1) + 1) else 0)
          ((β (m + 1) / d m) * β (m + 1))
    rw [hdiag] at htri
    linarith

/-- **Unconditional nonvanishing of Bapat–Mikkawy pivots for unit off-diagonals.** Over any
linearly ordered field `K`, `|β (i + 1)| = 1` for all `i + 1 < n` implies `d i ≠ 0` for all
`i + 1 < n`. -/
theorem tridiagonalPivot_bapat_ne_zero {β : ℕ → K} {n : ℕ}
    (hβ : ∀ i, i + 1 < n → |β (i + 1)| = 1) {i : ℕ} (hi : i + 1 < n) :
    tridiagonalPivot (fun j ↦ β (j + 1))
      (fun k ↦ if k + 1 < n then -2 * β (k + 1) else 0) (fun k ↦ β (k + 1)) i ≠ 0 := by
  intro h0
  have hlt := one_lt_abs_tridiagonalPivot_bapat hβ hi
  rw [h0, abs_zero] at hlt
  exact absurd hlt (not_lt.mpr zero_le_one)

/-- **Unconditional Bapat–Mikkawy determinant product formula (`Finset.prod_range` form).** Over
any linearly ordered field `K`, if `|β (i + 1)| = 1` for all `i + 1 < n`, then
`(symmetricMaxMatrix β n).det` equals the product of the first `n` Bapat–Mikkawy pivots. -/
theorem det_symmetricMaxMatrix_eq_prod_range_tridiagonalPivot {β : ℕ → K} {n : ℕ}
    (hβ : ∀ i, i + 1 < n → |β (i + 1)| = 1) :
    (symmetricMaxMatrix β n).det =
      ∏ i ∈ Finset.range n,
        tridiagonalPivot (fun j ↦ β (j + 1))
          (fun k ↦ if k + 1 < n then -2 * β (k + 1) else 0) (fun k ↦ β (k + 1)) i := by
  rw [det_symmetricMaxMatrix_eq_det_bapatTridiagonal, bapatTridiagonal_def]
  exact det_tridiagonalMatrix_eq_prod_range_tridiagonalPivot _ _ _
    fun _ ↦ tridiagonalPivot_bapat_ne_zero hβ

/-- **Unconditional Bapat–Mikkawy determinant product formula.** Over any linearly ordered field
`K`, if `|β (i + 1)| = 1` for all `i + 1 < n`, then `(symmetricMaxMatrix β n).det` equals the
product of the Bapat–Mikkawy pivots over `Fin n`. -/
theorem det_symmetricMaxMatrix_eq_prod_tridiagonalPivot {β : ℕ → K} {n : ℕ}
    (hβ : ∀ i, i + 1 < n → |β (i + 1)| = 1) :
    (symmetricMaxMatrix β n).det =
      ∏ i : Fin n,
        tridiagonalPivot (fun j ↦ β (j + 1))
          (fun k ↦ if k + 1 < n then -2 * β (k + 1) else 0) (fun k ↦ β (k + 1)) i :=
  det_symmetricMaxMatrix_eq_prod_tridiagonalPivot_of_ne_zero β
    fun _ ↦ tridiagonalPivot_bapat_ne_zero hβ

private theorem abs_eq_one_of_eq_one_or_neg_one {x : K} (hx : x = 1 ∨ x = -1) : |x| = 1 := by
  rcases hx with rfl | rfl <;> simp

/-- Sign-valued (`±1`) specialization of `one_lt_abs_tridiagonalPivot_bapat`. -/
theorem one_lt_abs_tridiagonalPivot_bapat_of_eq_one_or_neg_one {β : ℕ → K} {n : ℕ}
    (hβ : ∀ i, i + 1 < n → β (i + 1) = 1 ∨ β (i + 1) = -1) {i : ℕ} (hi : i + 1 < n) :
    1 < |tridiagonalPivot (fun j ↦ β (j + 1))
      (fun k ↦ if k + 1 < n then -2 * β (k + 1) else 0) (fun k ↦ β (k + 1)) i| :=
  one_lt_abs_tridiagonalPivot_bapat (fun j hj ↦ abs_eq_one_of_eq_one_or_neg_one (hβ j hj)) hi

/-- Sign-valued (`±1`) specialization of `tridiagonalPivot_bapat_ne_zero`. -/
theorem tridiagonalPivot_bapat_ne_zero_of_eq_one_or_neg_one {β : ℕ → K} {n : ℕ}
    (hβ : ∀ i, i + 1 < n → β (i + 1) = 1 ∨ β (i + 1) = -1) {i : ℕ} (hi : i + 1 < n) :
    tridiagonalPivot (fun j ↦ β (j + 1))
      (fun k ↦ if k + 1 < n then -2 * β (k + 1) else 0) (fun k ↦ β (k + 1)) i ≠ 0 :=
  tridiagonalPivot_bapat_ne_zero (fun j hj ↦ abs_eq_one_of_eq_one_or_neg_one (hβ j hj)) hi

/-- Sign-valued (`±1`) specialization of
`det_symmetricMaxMatrix_eq_prod_range_tridiagonalPivot`. -/
theorem det_symmetricMaxMatrix_eq_prod_range_tridiagonalPivot_of_eq_one_or_neg_one {β : ℕ → K}
    {n : ℕ} (hβ : ∀ i, i + 1 < n → β (i + 1) = 1 ∨ β (i + 1) = -1) :
    (symmetricMaxMatrix β n).det =
      ∏ i ∈ Finset.range n,
        tridiagonalPivot (fun j ↦ β (j + 1))
          (fun k ↦ if k + 1 < n then -2 * β (k + 1) else 0) (fun k ↦ β (k + 1)) i :=
  det_symmetricMaxMatrix_eq_prod_range_tridiagonalPivot
    (fun j hj ↦ abs_eq_one_of_eq_one_or_neg_one (hβ j hj))

/-- Sign-valued (`±1`) specialization of `det_symmetricMaxMatrix_eq_prod_tridiagonalPivot`. -/
theorem det_symmetricMaxMatrix_eq_prod_tridiagonalPivot_of_eq_one_or_neg_one {β : ℕ → K}
    {n : ℕ} (hβ : ∀ i, i + 1 < n → β (i + 1) = 1 ∨ β (i + 1) = -1) :
    (symmetricMaxMatrix β n).det =
      ∏ i : Fin n,
        tridiagonalPivot (fun j ↦ β (j + 1))
          (fun k ↦ if k + 1 < n then -2 * β (k + 1) else 0) (fun k ↦ β (k + 1)) i :=
  det_symmetricMaxMatrix_eq_prod_tridiagonalPivot
    (fun j hj ↦ abs_eq_one_of_eq_one_or_neg_one (hβ j hj))

end UnitOffdiagonal

/-! ### 6. Concrete witnesses over `ℚ` -/

section Witnesses

/-- **Positive `n = 6` witness over `ℚ`.** For `β = [1, 1, -1, -1, -1, -1]` (matching the `001111`
threshold graph), the Bapat–Mikkawy pivot sequence is `(-2, 5/2, 8/5, 11/8, 14/11, -11/14)` and
`(symmetricMaxMatrix β 6).det = 11`. -/
theorem symmetricMaxMatrix_witness_fin_six :
    let β : ℕ → ℚ := fun i ↦ ([1, 1, -1, -1, -1, -1] : List ℚ).getD i 0
    let d : ℕ → ℚ :=
      tridiagonalPivot (fun j ↦ β (j + 1))
        (fun k ↦ if k + 1 < 6 then -2 * β (k + 1) else 0) (fun k ↦ β (k + 1))
    (List.ofFn fun i : Fin 6 ↦ d i) = [-2, 5 / 2, 8 / 5, 11 / 8, 14 / 11, -11 / 14] ∧
      (symmetricMaxMatrix β 6).det = 11 := by
  intro β d
  have hβ : ∀ i, i + 1 < 6 → β (i + 1) = 1 ∨ β (i + 1) = -1 := by
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
      rfl | rfl | rfl | rfl | rfl <;> simp [β]
  have hd0 : d 0 = -2 := by norm_num [d, tridiagonalPivot_zero, β]
  have hd1 : d 1 = 5 / 2 := by norm_num [d, tridiagonalPivot_succ, hd0, β]
  have hd2 : d 2 = 8 / 5 := by norm_num [d, tridiagonalPivot_succ, hd1, β]
  have hd3 : d 3 = 11 / 8 := by norm_num [d, tridiagonalPivot_succ, hd2, β]
  have hd4 : d 4 = 14 / 11 := by norm_num [d, tridiagonalPivot_succ, hd3, β]
  have hd5 : d 5 = -11 / 14 := by norm_num [d, tridiagonalPivot_succ, hd4, β]
  refine ⟨?_, ?_⟩
  · simp [List.ofFn_succ, hd0, hd1, hd2, hd3, hd4, hd5]
  · rw [det_symmetricMaxMatrix_eq_prod_tridiagonalPivot_of_eq_one_or_neg_one hβ]
    change (∏ i : Fin 6, d i) = 11
    rw [Fin.prod_univ_six]
    norm_num [hd0, hd1, hd2, hd3, hd4, hd5]

/-- **Sharpness witness for the nonvanishing pivot guard.** At `n = 2` over `ℚ` with `a = 1`,
`b = 0`, and `c = 1`, the initial pivot `tridiagonalPivot a b c 0 = 0` vanishes, yielding
`(tridiagonalMatrix a b c 2).det = -1 ≠ 0 = ∏ i : Fin 2, tridiagonalPivot a b c i`. -/
theorem det_tridiagonalMatrix_pivot_zero_sharpness :
    let a : ℕ → ℚ := fun _ ↦ 1
    let b : ℕ → ℚ := fun _ ↦ 0
    let c : ℕ → ℚ := fun _ ↦ 1
    tridiagonalPivot a b c 0 = 0 ∧
      (tridiagonalMatrix a b c 2).det = -1 ∧
      (∏ i : Fin 2, tridiagonalPivot a b c i) = 0 ∧
      (tridiagonalMatrix a b c 2).det ≠ ∏ i : Fin 2, tridiagonalPivot a b c i := by
  intro a b c
  have hp0 : tridiagonalPivot a b c 0 = 0 := rfl
  have hdet : (tridiagonalMatrix a b c 2).det = -1 := by
    rw [det_tridiagonalMatrix_add_two, det_tridiagonalMatrix_one, det_tridiagonalMatrix_zero]
    norm_num [a, b, c]
  have hprod : (∏ i : Fin 2, tridiagonalPivot a b c i) = 0 := by
    rw [Fin.prod_univ_two]
    norm_num [tridiagonalPivot_zero, tridiagonalPivot_succ, a, b, c]
  exact ⟨hp0, hdet, hprod, by rw [hdet, hprod]; norm_num⟩

end Witnesses

end Matrix
