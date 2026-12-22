module

public import PaperLib.Combinatorics.BlockDesign.Hadamard
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Star
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.IntervalCases

/-!
# Hadamard Plug-In Constructions: Williamson-Type and Turyn Quaternary Arrays

This module develops reusable combinatorics and matrix theory for classical `±1` Hadamard matrices,
quaternary Hadamard matrices over `{-i, -1, 1, i} ⊆ ℂ`, amicable and Williamson-type quadruples,
and the Williamson (`4n`) and Turyn (`2n`) plug-in constructions on top of `Matrix.IsHadamard`:

1. **`±1`-matrices, Hadamard characterizations, Paley's order theorem, and Hadamard's Conjecture**:
   `Matrix.IsPmOne`, equivalence of `Matrix.IsHadamard` over `ℤ` and `ℝ` with one-sided
   row orthogonality `H * Hᵀ = card m • 1` (`Matrix.isHadamard_int_iff_isPmOne`,
   `Matrix.isHadamard_real_iff_isPmOne`, `Matrix.IsHadamard.map_intCast_real`),
   `Matrix.hadamardConjecture_iff_forall_four_dvd_int` (bridging `Matrix.HadamardConjecture` from
   `PaperLib.Combinatorics.BlockDesign.Hadamard`), Paley's unconditional order obstruction
   `Matrix.IsHadamard.card_eq_one_or_two_or_four_dvd_of_int`, and explicit positive/negative
   witnesses in orders `1, 2, 3, 4, 6`.
2. **Quaternary Hadamard matrices, Wallis's order theorem, and the Quaternary Hadamard Conjecture**:
   `Matrix.IsQuaternaryEntry`, `Matrix.IsQuaternaryHadamard`, embedding into `Matrix.IsHadamard`
   (`Matrix.IsQuaternaryHadamard.isHadamard`), `Matrix.QuaternaryHadamardConjecture`, Wallis's
   parity obstruction `Matrix.IsQuaternaryHadamard.card_eq_one_or_two_dvd`, and explicit witnesses
   in orders `1, 2, 3`.
3. **Amicable matrices, Williamson-type quadruples, and the Williamson & Turyn plug-in arrays**:
   `Matrix.AreAmicable`, `Matrix.IsWilliamsonType`, Williamson's `4 × 4` block plug-in array
   (`Matrix.williamsonBlock`, `Matrix.williamsonArray`, `Matrix.williamsonMatrix`,
   `Matrix.IsWilliamsonType.isHadamard_williamsonArray`,
   `Matrix.IsWilliamsonType.isHadamard_williamsonMatrix`), Turyn's `2 × 2` quaternary block plug-in
   array (`Matrix.turynQuaternaryBlock`, `Matrix.turynQuaternaryArray`,
   `Matrix.turynQuaternaryMatrix`,
   `Matrix.IsWilliamsonType.isQuaternaryHadamard_turynQuaternaryArray`,
   `Matrix.IsWilliamsonType.isQuaternaryHadamard_turynQuaternaryMatrix`), column-sum and row-sum
   four-squares identities (`Matrix.colSum_sq_add_eq_four_mul_of_gram_sum`,
   `Matrix.rowSum_sq_add_eq_four_mul_of_gram_sum`, `Matrix.IsWilliamsonType.transpose_gram_sum`,
   `Matrix.IsWilliamsonType.rowSum_sq_add_eq_four_mul`), concrete order-`1` and order-`3`
   Williamson-type witnesses yielding Hadamard matrices of orders `4` and `12` and quaternary
   Hadamard matrices of orders `2` and `6`, and `Fin 2` sharpness counterexamples when amicability
   is omitted (`Matrix.exists_gram_sum_not_isHadamard_williamsonArray`,
   `Matrix.exists_gram_sum_rowSum_sq_ne_four_mul`).

## Main declarations

- `Matrix.IsPmOne`, `Matrix.isHadamard_int_iff_isPmOne`, `Matrix.isHadamard_real_iff_isPmOne`,
  `Matrix.IsHadamard.map_intCast_real`, `Matrix.hadamardConjecture_iff_forall_four_dvd_int`,
  `Matrix.IsHadamard.card_eq_one_or_two_or_four_dvd_of_int`,
  `Matrix.HadamardConjecture.exists_isHadamard_int_iff`.
- `Matrix.IsQuaternaryEntry`, `Matrix.IsQuaternaryHadamard`,
  `Matrix.IsQuaternaryHadamard.isHadamard`, `Matrix.QuaternaryHadamardConjecture`,
  `Matrix.IsQuaternaryHadamard.card_eq_one_or_two_dvd`,
  `Matrix.QuaternaryHadamardConjecture.exists_isQuaternaryHadamard_iff`.
- `Matrix.AreAmicable`, `Matrix.IsWilliamsonType`, `Matrix.williamsonBlock`,
  `Matrix.williamsonArray`, `Matrix.williamsonMatrix`,
  `Matrix.IsWilliamsonType.isHadamard_williamsonArray`,
  `Matrix.IsWilliamsonType.isHadamard_williamsonMatrix`.
- `Matrix.turynQuaternaryBlock`, `Matrix.turynQuaternaryArray`, `Matrix.turynQuaternaryMatrix`,
  `Matrix.IsWilliamsonType.isQuaternaryHadamard_turynQuaternaryArray`,
  `Matrix.IsWilliamsonType.isQuaternaryHadamard_turynQuaternaryMatrix`.
- `Matrix.colSum_sq_add_eq_four_mul_of_gram_sum`, `Matrix.rowSum_sq_add_eq_four_mul_of_gram_sum`,
  `Matrix.IsWilliamsonType.transpose_gram_sum`,
  `Matrix.IsWilliamsonType.rowSum_sq_add_eq_four_mul`,
  `Matrix.exists_gram_sum_not_isHadamard_williamsonArray`,
  `Matrix.exists_gram_sum_rowSum_sq_ne_four_mul`.

## References

* Hadi Kharaghani, Ali Mohammadian, Behruz Tayfeh-Rezaie, *A search for Hadamard matrices of
  Williamson type*, arXiv:2605.08661 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. `±1`-Matrices, Hadamard Characterizations, Paley's Order Theorem & Conjecture -/

section IsPmOneOneNeg

variable {m n m' n' R : Type*} [One R] [Neg R]

/-- A matrix is a `±1`-matrix (`(-1, 1)`-matrix) if every entry equals `1` or `-1`. -/
def IsPmOne (A : Matrix m n R) : Prop :=
  ∀ i j, A i j = 1 ∨ A i j = -1

theorem isPmOne_def (A : Matrix m n R) :
    A.IsPmOne = ∀ i j, A i j = 1 ∨ A i j = -1 := rfl

@[simp, grind =]
theorem isPmOne_iff {A : Matrix m n R} :
    A.IsPmOne ↔ ∀ i j, A i j = 1 ∨ A i j = -1 := Iff.rfl

/-- The transpose of a `±1`-matrix is a `±1`-matrix. -/
theorem IsPmOne.transpose {A : Matrix m n R} (hA : A.IsPmOne) : Aᵀ.IsPmOne :=
  fun i j ↦ hA j i

/-- Pulling back rows and columns of a `±1`-matrix yields a `±1`-matrix. -/
theorem IsPmOne.submatrix {A : Matrix m n R} (hA : A.IsPmOne) (r : m' → m) (c : n' → n) :
    (A.submatrix r c).IsPmOne :=
  fun i j ↦ hA (r i) (c j)

/-- Reindexing rows and columns of a `±1`-matrix yields a `±1`-matrix. -/
theorem IsPmOne.reindex {A : Matrix m n R} (hA : A.IsPmOne) (e₁ : m ≃ m') (e₂ : n ≃ n') :
    (A.reindex e₁ e₂).IsPmOne :=
  fun i j ↦ hA (e₁.symm i) (e₂.symm j)

end IsPmOneOneNeg

section IsPmOneInvolutiveNeg

variable {m n R : Type*} [One R] [InvolutiveNeg R]

/-- Negating a `±1`-matrix yields a `±1`-matrix. -/
theorem IsPmOne.neg {A : Matrix m n R} (hA : A.IsPmOne) : (-A).IsPmOne := fun i j ↦ by
  obtain h | h := hA i j
  · exact Or.inr (by simp [h])
  · exact Or.inl (by simp [h])

end IsPmOneInvolutiveNeg

section IsPmOneRing

variable {m n R : Type*} [Ring R]

/-- Mapping an integer `±1`-matrix along `Int.cast` into any ring `R` yields a `±1`-matrix. -/
theorem IsPmOne.map_intCast {A : Matrix m n ℤ} (hA : A.IsPmOne) :
    (A.map (Int.cast : ℤ → R)).IsPmOne := fun i j ↦ by
  obtain h | h := hA i j <;> simp [h]

end IsPmOneRing

section HadamardBridges

variable {m : Type*} [Fintype m] [DecidableEq m]

private lemma isHadamard_iff_isPmOne_of_trivialStar {R : Type*} [CommRing R] [StarRing R]
    [TrivialStar R] [IsDomain R] [CharZero R] {H : Matrix m m R} :
    H.IsHadamard ↔ H.IsPmOne ∧ H * Hᵀ = (Fintype.card m : R) • 1 := by
  constructor
  · intro hH
    refine ⟨fun i j ↦ Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j), ?_⟩
    simpa [conjTranspose_eq_transpose_of_trivial] using hH.mul_conjTranspose
  · rintro ⟨hpm, hmul⟩
    have hentry : ∀ i j, H i j ∈ unitary R := fun i j ↦
      Unitary.mem_iff_eq_one_or_eq_neg_one.mpr (hpm i j)
    have hmul' : H * Hᴴ = (Fintype.card m : R) • 1 := by
      simpa [conjTranspose_eq_transpose_of_trivial] using hmul
    by_cases h0 : Fintype.card m = 0
    · have hempty : IsEmpty m := Fintype.card_eq_zero_iff.mp h0
      exact ⟨hentry, hmul', by ext i; exact hempty.elim i⟩
    · exact IsHadamard.of_mul_conjTranspose hentry hmul'
        (IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr h0))

/-- An integer square matrix is Hadamard if and only if it is a `±1`-matrix satisfying
`H * Hᵀ = card m • 1`. -/
theorem isHadamard_int_iff_isPmOne {H : Matrix m m ℤ} :
    H.IsHadamard ↔ H.IsPmOne ∧ H * Hᵀ = (Fintype.card m : ℤ) • 1 :=
  isHadamard_iff_isPmOne_of_trivialStar

/-- A real square matrix is Hadamard if and only if it is a `±1`-matrix satisfying
`H * Hᵀ = card m • 1`. -/
theorem isHadamard_real_iff_isPmOne {H : Matrix m m ℝ} :
    H.IsHadamard ↔ H.IsPmOne ∧ H * Hᵀ = (Fintype.card m : ℝ) • 1 :=
  isHadamard_iff_isPmOne_of_trivialStar

/-- Casting an integer Hadamard matrix into `ℝ` yields a real Hadamard matrix. -/
theorem IsHadamard.map_intCast_real {H : Matrix m m ℤ} (hH : H.IsHadamard) :
    (H.map (Int.cast : ℤ → ℝ)).IsHadamard := by
  obtain ⟨hpm, hmul⟩ := isHadamard_int_iff_isPmOne.mp hH
  rw [isHadamard_real_iff_isPmOne]
  refine ⟨hpm.map_intCast, ?_⟩
  ext i j
  have hij := congr($hmul i j)
  simpa [Matrix.mul_apply, Matrix.one_apply] using congr_arg (Int.cast : ℤ → ℝ) hij

/-- **Paley's Hadamard Order Theorem** (Paley, 1933): unconditionally across all finite index types
`m` (including `Fintype.card m = 0`), the order of an integer Hadamard matrix is `1`, `2`, or
divisible by `4`. -/
theorem IsHadamard.card_eq_one_or_two_or_four_dvd_of_int {H : Matrix m m ℤ} (hH : H.IsHadamard) :
    Fintype.card m = 1 ∨ Fintype.card m = 2 ∨ 4 ∣ Fintype.card m := by
  rcases Nat.eq_zero_or_pos (Fintype.card m) with h0 | hpos
  · exact Or.inr (Or.inr ⟨0, h0⟩)
  · exact hH.card_eq_one_or_two_or_four_dvd hpos

end HadamardBridges

section HadamardConjecture

/-- `Matrix.HadamardConjecture` holds if and only if for every natural number `n` divisible by `4`
(including `n = 0`), there exists an integer Hadamard matrix of order `n`. -/
theorem hadamardConjecture_iff_forall_four_dvd_int :
    HadamardConjecture ↔ ∀ n : ℕ, 4 ∣ n → ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsHadamard := by
  rw [hadamardConjecture_iff]
  constructor
  · rintro h _ ⟨m, rfl⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine ⟨0, isHadamard_int_iff_isPmOne.mpr ?_⟩
      exact ⟨fun i ↦ Fin.elim0 i, by ext i; exact Fin.elim0 i⟩
    · exact h m hm
  · exact fun h m _ ↦ h (4 * m) ⟨m, rfl⟩

/-- The `1 × 1` identity matrix over `ℤ` is Hadamard. -/
theorem isHadamard_int_one_fin_one : (1 : Matrix (Fin 1) (Fin 1) ℤ).IsHadamard := by
  rw [isHadamard_int_iff_isPmOne]
  refine ⟨fun i j ↦ ?_, ?_⟩
  · fin_cases i; fin_cases j; exact Or.inl rfl
  · ext i j; fin_cases i; fin_cases j; simp

/-- The `2 × 2` Sylvester Hadamard matrix `[[1, 1], [1, -1]]` over `ℤ`. -/
def sylvesterTwoMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1

/-- The `2 × 2` Sylvester matrix `sylvesterTwoMatrix` is Hadamard. -/
theorem isHadamard_sylvesterTwoMatrix : sylvesterTwoMatrix.IsHadamard := by
  rw [isHadamard_int_iff_isPmOne]
  refine ⟨fun i j ↦ ?_, ?_⟩
  · simp only [sylvesterTwoMatrix, of_apply]
    split_ifs <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sylvesterTwoMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- There exists an integer Hadamard matrix of order `2`. -/
theorem exists_isHadamard_int_fin_two : ∃ H : Matrix (Fin 2) (Fin 2) ℤ, H.IsHadamard :=
  ⟨sylvesterTwoMatrix, isHadamard_sylvesterTwoMatrix⟩

/-- There exists an integer Hadamard matrix of order `4`. -/
theorem exists_isHadamard_int_fin_four : ∃ H : Matrix (Fin 4) (Fin 4) ℤ, H.IsHadamard :=
  ⟨hadamardFour, isHadamard_hadamardFour⟩

/-- No integer Hadamard matrix of order `3` exists. -/
theorem not_exists_isHadamard_int_fin_three :
    ¬ ∃ H : Matrix (Fin 3) (Fin 3) ℤ, H.IsHadamard :=
  not_exists_isHadamard_fin_three

/-- No integer Hadamard matrix of order `6` exists. -/
theorem not_exists_isHadamard_int_fin_six :
    ¬ ∃ H : Matrix (Fin 6) (Fin 6) ℤ, H.IsHadamard :=
  not_exists_isHadamard_of_two_lt_of_not_four_dvd (by decide) (by decide)

/-- Conditional on `HadamardConjecture`, an integer Hadamard matrix of order `n` exists (for any
`n : ℕ`) if and only if `n = 1`, `n = 2`, or `4 ∣ n`. -/
theorem HadamardConjecture.exists_isHadamard_int_iff (h : HadamardConjecture) (n : ℕ) :
    (∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsHadamard) ↔ n = 1 ∨ n = 2 ∨ 4 ∣ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ ↦ Or.inr (Or.inr ⟨0, rfl⟩),
      fun _ ↦ (hadamardConjecture_iff_forall_four_dvd_int.mp h) 0 ⟨0, rfl⟩⟩
  · exact h.exists_isHadamard_iff hn

end HadamardConjecture

/-! ### 2. Quaternary Hadamard Matrices, Wallis's Order Obstruction & Conjecture -/

section QuaternaryEntry

/-- A complex number is a quaternary entry if it belongs to `{-i, -1, 1, i}`. -/
def IsQuaternaryEntry (z : ℂ) : Prop :=
  z = -Complex.I ∨ z = -1 ∨ z = 1 ∨ z = Complex.I

theorem isQuaternaryEntry_def (z : ℂ) :
    IsQuaternaryEntry z = (z = -Complex.I ∨ z = -1 ∨ z = 1 ∨ z = Complex.I) := rfl

@[simp, grind =]
theorem isQuaternaryEntry_iff {z : ℂ} :
    IsQuaternaryEntry z ↔ z = -Complex.I ∨ z = -1 ∨ z = 1 ∨ z = Complex.I := Iff.rfl

/-- Every quaternary complex entry is unitary (`z * star z = 1`). -/
theorem IsQuaternaryEntry.mem_unitary {z : ℂ} (hz : IsQuaternaryEntry z) : z ∈ unitary ℂ := by
  rcases hz with rfl | rfl | rfl | rfl <;> simp [Unitary.mem_iff]

/-- Complex conjugation preserves quaternary entries. -/
theorem IsQuaternaryEntry.star {z : ℂ} (hz : IsQuaternaryEntry z) :
    IsQuaternaryEntry (star z) := by
  rcases hz with rfl | rfl | rfl | rfl <;> simp

/-- Negation preserves quaternary entries. -/
theorem IsQuaternaryEntry.neg {z : ℂ} (hz : IsQuaternaryEntry z) : IsQuaternaryEntry (-z) := by
  rcases hz with rfl | rfl | rfl | rfl <;> simp

/-- Multiplication preserves quaternary entries (`{-i, -1, 1, i}` is the subgroup `μ₄ ⊆ ℂˣ`). -/
theorem IsQuaternaryEntry.mul {z w : ℂ} (hz : IsQuaternaryEntry z) (hw : IsQuaternaryEntry w) :
    IsQuaternaryEntry (z * w) := by
  rcases hz with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;> simp

end QuaternaryEntry

section QuaternaryHadamard

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A complex square matrix is a quaternary Hadamard matrix if all its entries lie in
`{-i, -1, 1, i}` and `H * Hᴴ = card m • 1`. -/
def IsQuaternaryHadamard (H : Matrix m m ℂ) : Prop :=
  (∀ i j, IsQuaternaryEntry (H i j)) ∧ H * Hᴴ = (Fintype.card m : ℂ) • 1

theorem isQuaternaryHadamard_def (H : Matrix m m ℂ) :
    H.IsQuaternaryHadamard =
      ((∀ i j, IsQuaternaryEntry (H i j)) ∧ H * Hᴴ = (Fintype.card m : ℂ) • 1) :=
  rfl

@[simp, grind =]
theorem isQuaternaryHadamard_iff {H : Matrix m m ℂ} :
    H.IsQuaternaryHadamard ↔
      (∀ i j, IsQuaternaryEntry (H i j)) ∧ H * Hᴴ = (Fintype.card m : ℂ) • 1 :=
  Iff.rfl

/-- Every quaternary Hadamard matrix is a complex Hadamard matrix (`Matrix.IsHadamard`). -/
theorem IsQuaternaryHadamard.isHadamard {H : Matrix m m ℂ} (hH : H.IsQuaternaryHadamard) :
    H.IsHadamard := by
  rcases hH with ⟨hentry, hmul⟩
  by_cases h0 : Fintype.card m = 0
  · have hempty : IsEmpty m := Fintype.card_eq_zero_iff.mp h0
    exact ⟨fun i j ↦ (hentry i j).mem_unitary, hmul, by ext i; exact hempty.elim i⟩
  · exact IsHadamard.of_mul_conjTranspose (fun i j ↦ (hentry i j).mem_unitary) hmul
      (IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr h0))

/-- Reindexing rows and columns of a quaternary Hadamard matrix yields a quaternary Hadamard
matrix. -/
theorem IsQuaternaryHadamard.reindex {H : Matrix m m ℂ} (hH : H.IsQuaternaryHadamard)
    (e₁ e₂ : m ≃ n) : (H.reindex e₁ e₂).IsQuaternaryHadamard :=
  ⟨fun i j ↦ hH.1 (e₁.symm i) (e₂.symm j), (hH.isHadamard.reindex e₁ e₂).mul_conjTranspose⟩

/-- The conjugate transpose of a quaternary Hadamard matrix is a quaternary Hadamard matrix. -/
theorem IsQuaternaryHadamard.conjTranspose {H : Matrix m m ℂ} (hH : H.IsQuaternaryHadamard) :
    Hᴴ.IsQuaternaryHadamard :=
  ⟨fun i j ↦ (hH.1 j i).star, hH.isHadamard.conjTranspose.mul_conjTranspose⟩

private lemma one_add_re_add_im_of_isQuaternaryEntry {w : ℂ} (hw : IsQuaternaryEntry w) :
    1 + w.re + w.im = ((2 * if 0 < w.re + w.im then 1 else 0 : ℕ) : ℝ) := by
  rcases hw with rfl | rfl | rfl | rfl <;> norm_num

/-- **Wallis's Quaternary Hadamard Order Theorem** (Wallis, 1973): the order of a quaternary
Hadamard matrix is `1` or divisible by `2`. -/
theorem IsQuaternaryHadamard.card_eq_one_or_two_dvd {H : Matrix m m ℂ}
    (hH : H.IsQuaternaryHadamard) : Fintype.card m = 1 ∨ 2 ∣ Fintype.card m := by
  rcases le_or_gt (Fintype.card m) 1 with hle | hgt
  · interval_cases Fintype.card m
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inl rfl
  · obtain ⟨r, s, hrs⟩ := Fintype.one_lt_card_iff.mp hgt
    have hmul := hH.2
    have horth : ∑ j : m, H r j * star (H s j) = 0 := by
      simpa [Matrix.mul_apply, hrs] using congr($hmul r s)
    let b : m → ℕ := fun j ↦
      if 0 < (H r j * star (H s j)).re + (H r j * star (H s j)).im then 1 else 0
    have hterm : ∀ j : m,
        1 + (H r j * star (H s j)).re + (H r j * star (H s j)).im = ((2 * b j : ℕ) : ℝ) :=
      fun j ↦ one_add_re_add_im_of_isQuaternaryEntry ((hH.1 r j).mul (hH.1 s j).star)
    have hsumR : (Fintype.card m : ℝ) = ((2 * ∑ j : m, b j : ℕ) : ℝ) := by
      calc (Fintype.card m : ℝ)
          = (Fintype.card m : ℝ) + (∑ j : m, H r j * star (H s j)).re +
              (∑ j : m, H r j * star (H s j)).im := by
            rw [horth]; simp
        _ = ∑ j : m, (1 + (H r j * star (H s j)).re + (H r j * star (H s j)).im) := by
            simp [Finset.sum_add_distrib]
        _ = ∑ j : m, ((2 * b j : ℕ) : ℝ) := Finset.sum_congr rfl fun j _ ↦ hterm j
        _ = ((2 * ∑ j : m, b j : ℕ) : ℝ) := by simp [Finset.mul_sum]
    exact Or.inr ⟨∑ j : m, b j, Nat.cast_inj.mp hsumR⟩

end QuaternaryHadamard

section QuaternaryHadamardConjecture

/-- **Quaternary Hadamard Conjecture** (Turyn, 1970; Wallis, 1973): for every even natural number
`n`, there exists a quaternary Hadamard matrix of order `n`. -/
def QuaternaryHadamardConjecture : Prop :=
  ∀ n : ℕ, Even n → ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsQuaternaryHadamard

theorem quaternaryHadamardConjecture_def :
    QuaternaryHadamardConjecture =
      (∀ n : ℕ, Even n → ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsQuaternaryHadamard) :=
  rfl

@[simp, grind =]
theorem quaternaryHadamardConjecture_iff :
    QuaternaryHadamardConjecture ↔
      ∀ n : ℕ, Even n → ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsQuaternaryHadamard :=
  Iff.rfl

/-- There exists a quaternary Hadamard matrix of order `1`. -/
theorem exists_isQuaternaryHadamard_fin_one :
    ∃ H : Matrix (Fin 1) (Fin 1) ℂ, H.IsQuaternaryHadamard := by
  refine ⟨Matrix.of fun _ _ ↦ Complex.I, fun _ _ ↦ by simp, ?_⟩
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply]

/-- There exists a quaternary Hadamard matrix of order `2` with genuinely fourth-root entries
`[[1, i], [i, 1]]`. -/
theorem exists_isQuaternaryHadamard_fin_two :
    ∃ H : Matrix (Fin 2) (Fin 2) ℂ, H.IsQuaternaryHadamard := by
  refine ⟨Matrix.of fun i j ↦ if i = j then 1 else Complex.I, fun i j ↦ ?_, ?_⟩
  · simp only [of_apply]
    split_ifs <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- No quaternary Hadamard matrix of order `3` exists. -/
theorem not_exists_isQuaternaryHadamard_fin_three :
    ¬ ∃ H : Matrix (Fin 3) (Fin 3) ℂ, H.IsQuaternaryHadamard := by
  rintro ⟨H, hH⟩
  have hcard := hH.card_eq_one_or_two_dvd
  simp only [Fintype.card_fin] at hcard
  omega

/-- Conditional on `QuaternaryHadamardConjecture`, a quaternary Hadamard matrix of order `n`
exists if and only if `n = 1` or `2 ∣ n`. -/
theorem QuaternaryHadamardConjecture.exists_isQuaternaryHadamard_iff
    (h : QuaternaryHadamardConjecture) (n : ℕ) :
    (∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsQuaternaryHadamard) ↔ n = 1 ∨ 2 ∣ n := by
  constructor
  · rintro ⟨H, hH⟩
    simpa [Fintype.card_fin] using hH.card_eq_one_or_two_dvd
  · rintro (rfl | hdvd)
    · exact exists_isQuaternaryHadamard_fin_one
    · exact h n (even_iff_two_dvd.mpr hdvd)

end QuaternaryHadamardConjecture

/-! ### 3. Williamson-Type Matrices, Williamson & Turyn Plug-Ins, and Four-Squares Sums -/

section Amicable

variable {m R : Type*} [Fintype m] [Semiring R]

/-- Two `m × m` matrices `X` and `Y` are amicable if `X * Yᵀ = Y * Xᵀ`. -/
def AreAmicable (X Y : Matrix m m R) : Prop :=
  X * Yᵀ = Y * Xᵀ

theorem areAmicable_def (X Y : Matrix m m R) :
    AreAmicable X Y = (X * Yᵀ = Y * Xᵀ) := rfl

@[simp, grind =]
theorem areAmicable_iff {X Y : Matrix m m R} :
    AreAmicable X Y ↔ X * Yᵀ = Y * Xᵀ := Iff.rfl

/-- Every square matrix is amicable with itself. -/
theorem AreAmicable.refl (X : Matrix m m R) : AreAmicable X X := rfl

/-- Amicability of square matrices is symmetric. -/
theorem AreAmicable.symm {X Y : Matrix m m R} (h : AreAmicable X Y) : AreAmicable Y X :=
  Eq.symm h

/-- Commuting symmetric matrices are amicable. -/
theorem AreAmicable.of_commute_of_isSymm {X Y : Matrix m m R} (hcomm : Commute X Y)
    (hX : X.IsSymm) (hY : Y.IsSymm) : AreAmicable X Y := by
  rw [areAmicable_iff, hX.eq, hY.eq]
  exact hcomm.eq

end Amicable

section WilliamsonArrayDefs

variable {m R : Type*} [Neg R]

/-- Block selector for Williamson's `4 × 4` plug-in array:
row `0` is `[A, B, C, D]`, row `1` is `[-B, A, D, -C]`, row `2` is `[-C, -D, A, B]`, and
row `3` is `[-D, C, -B, A]`. -/
def williamsonBlock (A B C D : Matrix m m R) : Fin 4 → Fin 4 → Matrix m m R
  | ⟨0, _⟩, ⟨0, _⟩ => A
  | ⟨0, _⟩, ⟨1, _⟩ => B
  | ⟨0, _⟩, ⟨2, _⟩ => C
  | ⟨0, _⟩, ⟨3, _⟩ => D
  | ⟨1, _⟩, ⟨0, _⟩ => -B
  | ⟨1, _⟩, ⟨1, _⟩ => A
  | ⟨1, _⟩, ⟨2, _⟩ => D
  | ⟨1, _⟩, ⟨3, _⟩ => -C
  | ⟨2, _⟩, ⟨0, _⟩ => -C
  | ⟨2, _⟩, ⟨1, _⟩ => -D
  | ⟨2, _⟩, ⟨2, _⟩ => A
  | ⟨2, _⟩, ⟨3, _⟩ => B
  | ⟨3, _⟩, ⟨0, _⟩ => -D
  | ⟨3, _⟩, ⟨1, _⟩ => C
  | ⟨3, _⟩, ⟨2, _⟩ => -B
  | ⟨3, _⟩, ⟨3, _⟩ => A

@[simp, grind =] theorem williamsonBlock_zero_zero (A B C D : Matrix m m R) :
    williamsonBlock A B C D 0 0 = A := rfl

@[simp, grind =] theorem williamsonBlock_zero_one (A B C D : Matrix m m R) :
    williamsonBlock A B C D 0 1 = B := rfl

@[simp, grind =] theorem williamsonBlock_zero_two (A B C D : Matrix m m R) :
    williamsonBlock A B C D 0 2 = C := rfl

@[simp, grind =] theorem williamsonBlock_zero_three (A B C D : Matrix m m R) :
    williamsonBlock A B C D 0 3 = D := rfl

@[simp, grind =] theorem williamsonBlock_one_zero (A B C D : Matrix m m R) :
    williamsonBlock A B C D 1 0 = -B := rfl

@[simp, grind =] theorem williamsonBlock_one_one (A B C D : Matrix m m R) :
    williamsonBlock A B C D 1 1 = A := rfl

@[simp, grind =] theorem williamsonBlock_one_two (A B C D : Matrix m m R) :
    williamsonBlock A B C D 1 2 = D := rfl

@[simp, grind =] theorem williamsonBlock_one_three (A B C D : Matrix m m R) :
    williamsonBlock A B C D 1 3 = -C := rfl

@[simp, grind =] theorem williamsonBlock_two_zero (A B C D : Matrix m m R) :
    williamsonBlock A B C D 2 0 = -C := rfl

@[simp, grind =] theorem williamsonBlock_two_one (A B C D : Matrix m m R) :
    williamsonBlock A B C D 2 1 = -D := rfl

@[simp, grind =] theorem williamsonBlock_two_two (A B C D : Matrix m m R) :
    williamsonBlock A B C D 2 2 = A := rfl

@[simp, grind =] theorem williamsonBlock_two_three (A B C D : Matrix m m R) :
    williamsonBlock A B C D 2 3 = B := rfl

@[simp, grind =] theorem williamsonBlock_three_zero (A B C D : Matrix m m R) :
    williamsonBlock A B C D 3 0 = -D := rfl

@[simp, grind =] theorem williamsonBlock_three_one (A B C D : Matrix m m R) :
    williamsonBlock A B C D 3 1 = C := rfl

@[simp, grind =] theorem williamsonBlock_three_two (A B C D : Matrix m m R) :
    williamsonBlock A B C D 3 2 = -B := rfl

@[simp, grind =] theorem williamsonBlock_three_three (A B C D : Matrix m m R) :
    williamsonBlock A B C D 3 3 = A := rfl

/-- **Williamson's plug-in array** (Williamson, 1944) indexed by `Fin 4 × m`, with block rows
`[A, B, C, D]`, `[-B, A, D, -C]`, `[-C, -D, A, B]`, and `[-D, C, -B, A]`. -/
def williamsonArray (A B C D : Matrix m m R) : Matrix (Fin 4 × m) (Fin 4 × m) R :=
  Matrix.of fun p q ↦ williamsonBlock A B C D p.1 q.1 p.2 q.2

theorem williamsonArray_def (A B C D : Matrix m m R) :
    williamsonArray A B C D = Matrix.of fun p q ↦ williamsonBlock A B C D p.1 q.1 p.2 q.2 :=
  rfl

@[simp, grind =]
theorem williamsonArray_apply (A B C D : Matrix m m R) (p q : Fin 4 × m) :
    williamsonArray A B C D p q = williamsonBlock A B C D p.1 q.1 p.2 q.2 := rfl

end WilliamsonArrayDefs

section WilliamsonMatrixDefs

variable {n : ℕ} {R : Type*} [Neg R]

/-- Williamson's plug-in matrix indexed on `Fin (4 * n)` via `finProdFinEquiv`. -/
def williamsonMatrix (A B C D : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (4 * n)) (Fin (4 * n)) R :=
  (williamsonArray A B C D).reindex finProdFinEquiv finProdFinEquiv

theorem williamsonMatrix_def (A B C D : Matrix (Fin n) (Fin n) R) :
    williamsonMatrix A B C D =
      (williamsonArray A B C D).reindex finProdFinEquiv finProdFinEquiv :=
  rfl

theorem williamsonMatrix_apply (A B C D : Matrix (Fin n) (Fin n) R)
    (i j : Fin (4 * n)) :
    williamsonMatrix A B C D i j =
      williamsonArray A B C D (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) := rfl

end WilliamsonMatrixDefs

section TurynArrayDefs

variable {m : Type*}

/-- Unscaled `2 × 2` block selector for Turyn's quaternary plug-in array:
row `0` is `[A + i • B, C + i • D]` and row `1` is `[i • C + D, -i • A - B]`. -/
def turynQuaternaryBlock (A B C D : Matrix m m ℤ) : Fin 2 → Fin 2 → Matrix m m ℂ
  | ⟨0, _⟩, ⟨0, _⟩ => A.map Int.cast + Complex.I • B.map Int.cast
  | ⟨0, _⟩, ⟨1, _⟩ => C.map Int.cast + Complex.I • D.map Int.cast
  | ⟨1, _⟩, ⟨0, _⟩ => Complex.I • C.map Int.cast + D.map Int.cast
  | ⟨1, _⟩, ⟨1, _⟩ => -(Complex.I • A.map Int.cast) - B.map Int.cast

@[simp, grind =] theorem turynQuaternaryBlock_zero_zero (A B C D : Matrix m m ℤ) :
    turynQuaternaryBlock A B C D 0 0 = A.map Int.cast + Complex.I • B.map Int.cast := rfl

@[simp, grind =] theorem turynQuaternaryBlock_zero_one (A B C D : Matrix m m ℤ) :
    turynQuaternaryBlock A B C D 0 1 = C.map Int.cast + Complex.I • D.map Int.cast := rfl

@[simp, grind =] theorem turynQuaternaryBlock_one_zero (A B C D : Matrix m m ℤ) :
    turynQuaternaryBlock A B C D 1 0 = Complex.I • C.map Int.cast + D.map Int.cast := rfl

@[simp, grind =] theorem turynQuaternaryBlock_one_one (A B C D : Matrix m m ℤ) :
    turynQuaternaryBlock A B C D 1 1 = -(Complex.I • A.map Int.cast) - B.map Int.cast := rfl

/-- **Turyn's quaternary plug-in array** (Turyn, 1970) indexed by `Fin 2 × m`, given by
`((1 + i) / 2) • [[A + i • B, C + i • D], [i • C + D, -i • A - B]]`. -/
noncomputable def turynQuaternaryArray (A B C D : Matrix m m ℤ) :
    Matrix (Fin 2 × m) (Fin 2 × m) ℂ :=
  Matrix.of fun p q ↦ ((1 + Complex.I) / 2) * turynQuaternaryBlock A B C D p.1 q.1 p.2 q.2

theorem turynQuaternaryArray_def (A B C D : Matrix m m ℤ) :
    turynQuaternaryArray A B C D =
      Matrix.of fun p q ↦ ((1 + Complex.I) / 2) * turynQuaternaryBlock A B C D p.1 q.1 p.2 q.2 :=
  rfl

@[simp, grind =]
theorem turynQuaternaryArray_apply (A B C D : Matrix m m ℤ) (p q : Fin 2 × m) :
    turynQuaternaryArray A B C D p q =
      ((1 + Complex.I) / 2) * turynQuaternaryBlock A B C D p.1 q.1 p.2 q.2 := rfl

/-- Turyn's quaternary plug-in matrix indexed on `Fin (2 * n)` via `finProdFinEquiv`. -/
noncomputable def turynQuaternaryMatrix {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  (turynQuaternaryArray A B C D).reindex finProdFinEquiv finProdFinEquiv

theorem turynQuaternaryMatrix_def {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℤ) :
    turynQuaternaryMatrix A B C D =
      (turynQuaternaryArray A B C D).reindex finProdFinEquiv finProdFinEquiv :=
  rfl

theorem turynQuaternaryMatrix_apply {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin (2 * n)) :
    turynQuaternaryMatrix A B C D i j =
      turynQuaternaryArray A B C D (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) := rfl

private lemma conjTranspose_map_intCast_complex (X : Matrix m m ℤ) :
    (X.map (Int.cast : ℤ → ℂ))ᴴ = Xᵀ.map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp

end TurynArrayDefs

section WilliamsonType

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Four integer `m × m` matrices `A, B, C, D` are **Williamson-type matrices** if all four are
`±1`-matrices, `A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ = (4 * card m) • 1`, and all six pairs are
amicable (`X * Yᵀ = Y * Xᵀ`). -/
@[mk_iff]
structure IsWilliamsonType (A B C D : Matrix m m ℤ) : Prop where
  /-- `A` has entries in `{-1, 1}`. -/
  isPmOne_A : A.IsPmOne
  /-- `B` has entries in `{-1, 1}`. -/
  isPmOne_B : B.IsPmOne
  /-- `C` has entries in `{-1, 1}`. -/
  isPmOne_C : C.IsPmOne
  /-- `D` has entries in `{-1, 1}`. -/
  isPmOne_D : D.IsPmOne
  /-- Additive Gram identity `A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ = (4 * card m) • 1`. -/
  gram_sum : A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ = (4 * Fintype.card m : ℤ) • 1
  /-- `A` and `B` are amicable (`A * Bᵀ = B * Aᵀ`). -/
  amicable_AB : AreAmicable A B
  /-- `A` and `C` are amicable (`A * Cᵀ = C * Aᵀ`). -/
  amicable_AC : AreAmicable A C
  /-- `A` and `D` are amicable (`A * Dᵀ = D * Aᵀ`). -/
  amicable_AD : AreAmicable A D
  /-- `B` and `C` are amicable (`B * Cᵀ = C * Bᵀ`). -/
  amicable_BC : AreAmicable B C
  /-- `B` and `D` are amicable (`B * Dᵀ = D * Bᵀ`). -/
  amicable_BD : AreAmicable B D
  /-- `C` and `D` are amicable (`C * Dᵀ = D * Cᵀ`). -/
  amicable_CD : AreAmicable C D

private lemma isWilliamsonType_williamsonBlock_sum {A B C D : Matrix m m ℤ}
    (hW : IsWilliamsonType A B C D) (r s : Fin 4) :
    ∑ t : Fin 4, williamsonBlock A B C D r t * (williamsonBlock A B C D s t)ᵀ =
      if r = s then (4 * Fintype.card m : ℤ) • 1 else 0 := by
  have hAB : A * Bᵀ = B * Aᵀ := hW.amicable_AB
  have hAC : A * Cᵀ = C * Aᵀ := hW.amicable_AC
  have hAD : A * Dᵀ = D * Aᵀ := hW.amicable_AD
  have hBC : B * Cᵀ = C * Bᵀ := hW.amicable_BC
  have hBD : B * Dᵀ = D * Bᵀ := hW.amicable_BD
  have hCD : C * Dᵀ = D * Cᵀ := hW.amicable_CD
  by_cases hrs : r = s
  · subst hrs
    simp only [↓reduceIte]
    fin_cases r <;>
      rw [Fin.sum_univ_four] <;>
      dsimp only [williamsonBlock]
    · exact hW.gram_sum
    · simp only [transpose_neg, mul_neg, neg_mul, neg_neg, ← hW.gram_sum]; abel
    · simp only [transpose_neg, mul_neg, neg_mul, neg_neg, ← hW.gram_sum]; abel
    · simp only [transpose_neg, mul_neg, neg_mul, neg_neg, ← hW.gram_sum]; abel
  · simp only [hrs, ↓reduceIte]
    fin_cases r <;> fin_cases s
    all_goals
      first
      | exact absurd rfl hrs
      | (rw [Fin.sum_univ_four]
         dsimp only [williamsonBlock]
         simp only [transpose_neg, mul_neg, neg_mul, neg_neg, hAB, hAC, hAD, hBC, hBD, hCD]
         abel)

/-- **Williamson's Plug-In Theorem** (Williamson, 1944): plugging a Williamson-type quadruple
`(A, B, C, D)` into `williamsonArray` produces an integer Hadamard matrix of order
`4 * card m`. -/
theorem IsWilliamsonType.isHadamard_williamsonArray {A B C D : Matrix m m ℤ}
    (hW : IsWilliamsonType A B C D) : (williamsonArray A B C D).IsHadamard := by
  rw [isHadamard_int_iff_isPmOne]
  refine ⟨fun ⟨r, i⟩ ⟨s, j⟩ ↦ ?_, ?_⟩
  · fin_cases r <;> fin_cases s
    all_goals
      first
      | exact hW.isPmOne_A i j
      | exact hW.isPmOne_B i j
      | exact hW.isPmOne_C i j
      | exact hW.isPmOne_D i j
      | exact hW.isPmOne_B.neg i j
      | exact hW.isPmOne_C.neg i j
      | exact hW.isPmOne_D.neg i j
  · ext ⟨r, i⟩ ⟨s, k⟩
    have hsum := isWilliamsonType_williamsonBlock_sum hW r s
    have hblk := congr($hsum i k)
    calc ((williamsonArray A B C D) * (williamsonArray A B C D)ᵀ) (r, i) (s, k)
        = ∑ t : Fin 4, ∑ j : m,
            williamsonBlock A B C D r t i j * williamsonBlock A B C D s t k j := by
          simp [Matrix.mul_apply, Fintype.sum_prod_type]
      _ = (∑ t : Fin 4, williamsonBlock A B C D r t * (williamsonBlock A B C D s t)ᵀ) i k := by
          rw [Matrix.sum_apply]
          simp [Matrix.mul_apply]
      _ = (if r = s then (4 * Fintype.card m : ℤ) • (1 : Matrix m m ℤ) else 0) i k := hblk
      _ = ((Fintype.card (Fin 4 × m) : ℤ) • (1 : Matrix (Fin 4 × m) (Fin 4 × m) ℤ)) (r, i)
            (s, k) := by
          by_cases hrs : r = s
          · subst hrs
            by_cases hik : i = k <;> simp [hik]
          · simp [hrs]

/-- Plugging a Williamson-type quadruple `(A, B, C, D)` of order `n` into `williamsonMatrix`
yields an integer Hadamard matrix of order `4 * n`. -/
theorem IsWilliamsonType.isHadamard_williamsonMatrix {n : ℕ}
    {A B C D : Matrix (Fin n) (Fin n) ℤ} (hW : IsWilliamsonType A B C D) :
    (williamsonMatrix A B C D).IsHadamard :=
  hW.isHadamard_williamsonArray.reindex finProdFinEquiv finProdFinEquiv

private lemma isQuaternaryEntry_one_add_I_div_two_mul {a b : ℤ} (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) :
    IsQuaternaryEntry (((1 + Complex.I) / 2) * ((a : ℂ) + Complex.I * (b : ℂ))) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · refine Or.inr (Or.inr (Or.inr ?_))
    calc ((1 + Complex.I) / 2) * (((1 : ℤ) : ℂ) + Complex.I * ((1 : ℤ) : ℂ))
        = (1 + 2 * Complex.I + Complex.I ^ 2) / 2 := by push_cast; ring
      _ = Complex.I := by rw [Complex.I_sq]; ring
  · refine Or.inr (Or.inr (Or.inl ?_))
    calc ((1 + Complex.I) / 2) * (((1 : ℤ) : ℂ) + Complex.I * ((-1 : ℤ) : ℂ))
        = (1 - Complex.I ^ 2) / 2 := by push_cast; ring
      _ = 1 := by rw [Complex.I_sq]; ring
  · refine Or.inr (Or.inl ?_)
    calc ((1 + Complex.I) / 2) * (((-1 : ℤ) : ℂ) + Complex.I * ((1 : ℤ) : ℂ))
        = (-1 + Complex.I ^ 2) / 2 := by push_cast; ring
      _ = -1 := by rw [Complex.I_sq]; ring
  · refine Or.inl ?_
    calc ((1 + Complex.I) / 2) * (((-1 : ℤ) : ℂ) + Complex.I * ((-1 : ℤ) : ℂ))
        = (-1 - 2 * Complex.I - Complex.I ^ 2) / 2 := by push_cast; ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring

private lemma one_add_I_div_two_mul_star :
    ((1 + Complex.I) / 2) * star ((1 + Complex.I) / 2) = (1 / 2 : ℂ) := by
  calc ((1 + Complex.I) / 2) * star ((1 + Complex.I) / 2)
      = ((1 + Complex.I) / 2) * ((1 - Complex.I) / 2) := by simp [sub_eq_add_neg]
    _ = (1 - Complex.I ^ 2) / 4 := by ring
    _ = (1 / 2 : ℂ) := by rw [Complex.I_sq]; norm_num

private lemma isWilliamsonType_turynBlock_sum {A B C D : Matrix m m ℤ}
    (hW : IsWilliamsonType A B C D) (r s : Fin 2) :
    ∑ t : Fin 2, turynQuaternaryBlock A B C D r t * (turynQuaternaryBlock A B C D s t)ᴴ =
      if r = s then (4 * Fintype.card m : ℂ) • 1 else 0 := by
  let Ac : Matrix m m ℂ := A.map Int.cast
  let Bc : Matrix m m ℂ := B.map Int.cast
  let Cc : Matrix m m ℂ := C.map Int.cast
  let Dc : Matrix m m ℂ := D.map Int.cast
  have hcast_mul (X Y : Matrix m m ℤ) :
      X.map (Int.cast : ℤ → ℂ) * Y.map (Int.cast : ℤ → ℂ) =
        (X * Y).map (Int.cast : ℤ → ℂ) := by
    ext i j; simp [Matrix.mul_apply]
  have hAmic {X Y : Matrix m m ℤ} (hXY : AreAmicable X Y) :
      X.map (Int.cast : ℤ → ℂ) * (Y.map (Int.cast : ℤ → ℂ))ᴴ =
        Y.map (Int.cast : ℤ → ℂ) * (X.map (Int.cast : ℤ → ℂ))ᴴ := by
    rw [conjTranspose_map_intCast_complex, conjTranspose_map_intCast_complex,
      hcast_mul, hcast_mul, hXY]
  have hAB : Ac * Bcᴴ = Bc * Acᴴ := hAmic hW.amicable_AB
  have hAC : Ac * Ccᴴ = Cc * Acᴴ := hAmic hW.amicable_AC
  have hAD : Ac * Dcᴴ = Dc * Acᴴ := hAmic hW.amicable_AD
  have hBC : Bc * Ccᴴ = Cc * Bcᴴ := hAmic hW.amicable_BC
  have hBD : Bc * Dcᴴ = Dc * Bcᴴ := hAmic hW.amicable_BD
  have hCD : Cc * Dcᴴ = Dc * Ccᴴ := hAmic hW.amicable_CD
  have hgramC : Ac * Acᴴ + Bc * Bcᴴ + Cc * Ccᴴ + Dc * Dcᴴ = (4 * Fintype.card m : ℂ) • 1 := by
    ext i j
    have hij := congr($hW.gram_sum i j)
    have hcast := congr_arg (Int.cast : ℤ → ℂ) hij
    simpa [Ac, Bc, Cc, Dc, conjTranspose_map_intCast_complex, hcast_mul,
      Matrix.one_apply] using hcast
  by_cases hrs : r = s
  · subst hrs
    simp only [↓reduceIte]
    fin_cases r <;>
      rw [Fin.sum_univ_two] <;>
      dsimp only [turynQuaternaryBlock]
    · change (Ac + Complex.I • Bc) * (Ac + Complex.I • Bc)ᴴ +
          (Cc + Complex.I • Dc) * (Cc + Complex.I • Dc)ᴴ = (4 * Fintype.card m : ℂ) • 1
      simp only [conjTranspose_add, conjTranspose_smul, Complex.star_def, Complex.conj_I,
        add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I,
        mul_neg, one_smul, neg_smul, hAB, hCD]
      rw [← hgramC]; abel
    · change (Complex.I • Cc + Dc) * (Complex.I • Cc + Dc)ᴴ +
          (-(Complex.I • Ac) - Bc) * (-(Complex.I • Ac) - Bc)ᴴ = (4 * Fintype.card m : ℂ) • 1
      simp only [conjTranspose_add, conjTranspose_neg, conjTranspose_smul,
        Complex.star_def, Complex.conj_I, sub_eq_add_neg, add_mul, mul_add, smul_add, neg_mul,
        mul_neg, neg_neg, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I,
        one_smul, neg_smul, smul_neg, hAB, hCD]
      rw [← hgramC]; abel
  · simp only [hrs, ↓reduceIte]
    fin_cases r <;> fin_cases s
    · exact absurd rfl hrs
    · rw [Fin.sum_univ_two]
      dsimp only [turynQuaternaryBlock]
      change (Ac + Complex.I • Bc) * (Complex.I • Cc + Dc)ᴴ +
          (Cc + Complex.I • Dc) * (-(Complex.I • Ac) - Bc)ᴴ = 0
      simp only [conjTranspose_add, conjTranspose_neg, conjTranspose_smul,
        Complex.star_def, Complex.conj_I, sub_eq_add_neg, add_mul, mul_add, smul_add,
        mul_neg, neg_neg, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I,
        one_smul, neg_smul, hAC, hAD, hBC, hBD]
      abel
    · rw [Fin.sum_univ_two]
      dsimp only [turynQuaternaryBlock]
      change (Complex.I • Cc + Dc) * (Ac + Complex.I • Bc)ᴴ +
          (-(Complex.I • Ac) - Bc) * (Cc + Complex.I • Dc)ᴴ = 0
      simp only [conjTranspose_add, conjTranspose_smul,
        Complex.star_def, Complex.conj_I, sub_eq_add_neg, add_mul, mul_add, smul_add, neg_mul,
        mul_neg, neg_neg, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I,
        one_smul, neg_smul, smul_neg, hAC, hAD, hBC, hBD]
      abel
    · exact absurd rfl hrs

/-- **Turyn's Quaternary Plug-In Theorem** (Turyn, 1970): plugging a Williamson-type quadruple
`(A, B, C, D)` into `turynQuaternaryArray` produces a quaternary Hadamard matrix of order
`2 * card m`. -/
theorem IsWilliamsonType.isQuaternaryHadamard_turynQuaternaryArray {A B C D : Matrix m m ℤ}
    (hW : IsWilliamsonType A B C D) : (turynQuaternaryArray A B C D).IsQuaternaryHadamard := by
  refine ⟨fun ⟨r, i⟩ ⟨s, j⟩ ↦ ?_, ?_⟩
  · fin_cases r <;> fin_cases s
    · simpa [turynQuaternaryBlock] using
        isQuaternaryEntry_one_add_I_div_two_mul (hW.isPmOne_A i j) (hW.isPmOne_B i j)
    · simpa [turynQuaternaryBlock] using
        isQuaternaryEntry_one_add_I_div_two_mul (hW.isPmOne_C i j) (hW.isPmOne_D i j)
    · simpa [turynQuaternaryBlock, add_comm] using
        isQuaternaryEntry_one_add_I_div_two_mul (hW.isPmOne_D i j) (hW.isPmOne_C i j)
    · have h := isQuaternaryEntry_one_add_I_div_two_mul (hW.isPmOne_B.neg i j)
        (hW.isPmOne_A.neg i j)
      simpa [turynQuaternaryBlock, sub_eq_add_neg, add_comm] using h
  · ext ⟨r, i⟩ ⟨s, k⟩
    have hsum := isWilliamsonType_turynBlock_sum hW r s
    have hblk := congr($hsum i k)
    calc ((turynQuaternaryArray A B C D) * (turynQuaternaryArray A B C D)ᴴ) (r, i) (s, k)
        = (((1 + Complex.I) / 2) * star ((1 + Complex.I) / 2)) *
            ∑ t : Fin 2, ∑ j : m,
              turynQuaternaryBlock A B C D r t i j *
                star (turynQuaternaryBlock A B C D s t k j) := by
          simp only [Matrix.mul_apply, conjTranspose_apply, turynQuaternaryArray_apply, star_mul',
            Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = (1 / 2 : ℂ) *
            (∑ t : Fin 2, turynQuaternaryBlock A B C D r t *
              (turynQuaternaryBlock A B C D s t)ᴴ) i k := by
          rw [one_add_I_div_two_mul_star, Matrix.sum_apply]
          simp [Matrix.mul_apply]
      _ = (1 / 2 : ℂ) * (if r = s then (4 * Fintype.card m : ℂ) • (1 : Matrix m m ℂ) else 0) i k :=
          by rw [hblk]
      _ = ((Fintype.card (Fin 2 × m) : ℂ) •
            (1 : Matrix (Fin 2 × m) (Fin 2 × m) ℂ)) (r, i) (s, k) := by
          by_cases hrs : r = s
          · subst hrs
            by_cases hik : i = k
            · simp [hik]; ring
            · simp [hik]
          · simp [hrs]

/-- Plugging a Williamson-type quadruple `(A, B, C, D)` of order `n` into `turynQuaternaryMatrix`
yields a quaternary Hadamard matrix of order `2 * n`. -/
theorem IsWilliamsonType.isQuaternaryHadamard_turynQuaternaryMatrix {n : ℕ}
    {A B C D : Matrix (Fin n) (Fin n) ℤ} (hW : IsWilliamsonType A B C D) :
    (turynQuaternaryMatrix A B C D).IsQuaternaryHadamard :=
  hW.isQuaternaryHadamard_turynQuaternaryArray.reindex finProdFinEquiv finProdFinEquiv

/-- Every Williamson-type quadruple satisfies the transposed Gram identity
`Aᵀ * A + Bᵀ * B + Cᵀ * C + Dᵀ * D = (4 * card m) • 1`. -/
theorem IsWilliamsonType.transpose_gram_sum {A B C D : Matrix m m ℤ}
    (hW : IsWilliamsonType A B C D) :
    Aᵀ * A + Bᵀ * B + Cᵀ * C + Dᵀ * D = (4 * Fintype.card m : ℤ) • 1 := by
  have hcol := hW.isHadamard_williamsonArray.conjTranspose_mul
  rw [conjTranspose_eq_transpose_of_trivial] at hcol
  ext i k
  have h00 := congr($hcol (0, i) (0, k))
  calc (Aᵀ * A + Bᵀ * B + Cᵀ * C + Dᵀ * D) i k
      = ∑ t : Fin 4, ∑ j : m,
          williamsonBlock A B C D t 0 j i * williamsonBlock A B C D t 0 j k := by
        rw [Fin.sum_univ_four]
        simp [Matrix.add_apply, Matrix.mul_apply, Matrix.neg_apply]
    _ = ((williamsonArray A B C D)ᵀ * williamsonArray A B C D) (0, i) (0, k) := by
        simp [Matrix.mul_apply, Fintype.sum_prod_type]
    _ = ((Fintype.card (Fin 4 × m) : ℤ) •
          (1 : Matrix (Fin 4 × m) (Fin 4 × m) ℤ)) (0, i) (0, k) := h00
    _ = ((4 * Fintype.card m : ℤ) • (1 : Matrix m m ℤ)) i k := by
        simp [Matrix.one_apply]

end WilliamsonType

section ColSumHelper

variable {m : Type*} [Fintype m]

private lemma sum_mul_transpose_of_colSum {X : Matrix m m ℤ} {x : ℤ}
    (hx : ∀ j, ∑ i, X i j = x) :
    ∑ i : m, ∑ k : m, (X * Xᵀ) i k = (Fintype.card m : ℤ) * x ^ 2 := by
  calc ∑ i : m, ∑ k : m, (X * Xᵀ) i k
      = ∑ i : m, ∑ k : m, ∑ j : m, X i j * X k j := by simp [Matrix.mul_apply]
    _ = ∑ i : m, ∑ j : m, ∑ k : m, X i j * X k j :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ j : m, ∑ i : m, ∑ k : m, X i j * X k j := Finset.sum_comm
    _ = ∑ j : m, (∑ i : m, X i j) * (∑ k : m, X k j) := by
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum]
    _ = (Fintype.card m : ℤ) * x ^ 2 := by simp [hx, sq]

end ColSumHelper

section FourSquaresSums

variable {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]

/-- **Column-Sum Four-Squares Identity**: if four integer `m × m` matrices on a nonempty finite
index type have constant column sums `a, b, c, d` and satisfy
`A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ = (4 * card m) • 1`, then
`a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * card m`. -/
theorem colSum_sq_add_eq_four_mul_of_gram_sum {A B C D : Matrix m m ℤ} {a b c d : ℤ}
    (ha : ∀ j, ∑ i, A i j = a) (hb : ∀ j, ∑ i, B i j = b)
    (hc : ∀ j, ∑ i, C i j = c) (hd : ∀ j, ∑ i, D i j = d)
    (hgram : A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ = (4 * Fintype.card m : ℤ) • 1) :
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * (Fintype.card m : ℤ) := by
  have hsum : ∑ i : m, ∑ k : m, (A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ) i k =
      ∑ i : m, ∑ k : m, ((4 * Fintype.card m : ℤ) • (1 : Matrix m m ℤ)) i k := by
    rw [hgram]
  have hlhs : ∑ i : m, ∑ k : m, (A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ) i k =
      (Fintype.card m : ℤ) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
    simp only [Matrix.add_apply, Finset.sum_add_distrib, sum_mul_transpose_of_colSum ha,
      sum_mul_transpose_of_colSum hb, sum_mul_transpose_of_colSum hc,
      sum_mul_transpose_of_colSum hd]
    ring
  have hrhs : ∑ i : m, ∑ k : m, ((4 * Fintype.card m : ℤ) • (1 : Matrix m m ℤ)) i k =
      (Fintype.card m : ℤ) * (4 * (Fintype.card m : ℤ)) := by
    simp [Matrix.one_apply, mul_comm]
  have hcard_ne : (Fintype.card m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_left_cancel₀ hcard_ne (hlhs.symm.trans (hsum.trans hrhs))

/-- **Row-Sum Four-Squares Identity**: if four integer `m × m` matrices on a nonempty finite index
type have constant row sums `a, b, c, d` and satisfy
`Aᵀ * A + Bᵀ * B + Cᵀ * C + Dᵀ * D = (4 * card m) • 1`, then
`a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * card m`. -/
theorem rowSum_sq_add_eq_four_mul_of_gram_sum {A B C D : Matrix m m ℤ} {a b c d : ℤ}
    (ha : ∀ i, ∑ j, A i j = a) (hb : ∀ i, ∑ j, B i j = b)
    (hc : ∀ i, ∑ j, C i j = c) (hd : ∀ i, ∑ j, D i j = d)
    (hgram : Aᵀ * A + Bᵀ * B + Cᵀ * C + Dᵀ * D = (4 * Fintype.card m : ℤ) • 1) :
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * (Fintype.card m : ℤ) :=
  colSum_sq_add_eq_four_mul_of_gram_sum (A := Aᵀ) (B := Bᵀ) (C := Cᵀ) (D := Dᵀ)
    ha hb hc hd (by simpa using hgram)

/-- **Williamson Row-Sum Four-Squares Theorem**: if `(A, B, C, D)` is a Williamson-type quadruple
on a nonempty finite index type with constant row sums `a, b, c, d`, then
`a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * card m`. -/
theorem IsWilliamsonType.rowSum_sq_add_eq_four_mul {A B C D : Matrix m m ℤ} {a b c d : ℤ}
    (hW : IsWilliamsonType A B C D)
    (ha : ∀ i, ∑ j, A i j = a) (hb : ∀ i, ∑ j, B i j = b)
    (hc : ∀ i, ∑ j, C i j = c) (hd : ∀ i, ∑ j, D i j = d) :
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * (Fintype.card m : ℤ) :=
  rowSum_sq_add_eq_four_mul_of_gram_sum ha hb hc hd hW.transpose_gram_sum

end FourSquaresSums

/-! ### 4. Concrete Witnesses and Amicability Sharpness Counterexamples -/

section WitnessesAndSharpness

/-- Order-`1` Williamson-type witness `(1, 1, 1, 1)` on `Fin 1`. -/
theorem isWilliamsonType_one_fin_one :
    IsWilliamsonType (1 : Matrix (Fin 1) (Fin 1) ℤ) 1 1 1 := by
  have hpm : (1 : Matrix (Fin 1) (Fin 1) ℤ).IsPmOne := fun i j ↦ by
    fin_cases i; fin_cases j; exact Or.inl rfl
  refine ⟨hpm, hpm, hpm, hpm, ?_, .refl _, .refl _, .refl _, .refl _, .refl _, .refl _⟩
  ext i j
  fin_cases i; fin_cases j
  simp

/-- Plugging the order-`1` Williamson quadruple into `williamsonMatrix` produces an integer
Hadamard matrix of order `4 * 1 = 4`. -/
theorem isHadamard_williamsonMatrix_one_fin_one :
    ((williamsonMatrix (1 : Matrix (Fin 1) (Fin 1) ℤ) 1 1 1).reindex
      (finCongr rfl) (finCongr rfl) : Matrix (Fin 4) (Fin 4) ℤ).IsHadamard :=
  isWilliamsonType_one_fin_one.isHadamard_williamsonMatrix.reindex _ _

/-- Plugging the order-`1` Williamson quadruple into `turynQuaternaryMatrix` produces a quaternary
Hadamard matrix of order `2 * 1 = 2`. -/
theorem isQuaternaryHadamard_turynQuaternaryMatrix_one_fin_one :
    ((turynQuaternaryMatrix (1 : Matrix (Fin 1) (Fin 1) ℤ) 1 1 1).reindex
      (finCongr rfl) (finCongr rfl) : Matrix (Fin 2) (Fin 2) ℂ).IsQuaternaryHadamard :=
  isWilliamsonType_one_fin_one.isQuaternaryHadamard_turynQuaternaryMatrix.reindex _ _

/-- The `3 × 3` symmetric circulant `±1`-matrix `2 • 1 - J` with diagonal `1` and off-diagonal `-1`
used in the order-`3` Williamson quadruple. -/
def williamsonThreeDiagMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦ if i = j then 1 else -1

/-- Concrete order-`3` Williamson-type quadruple `(J₃, 2I₃ - J₃, 2I₃ - J₃, 2I₃ - J₃)`, with
constant row sums `(3, -1, -1, -1)` satisfying `3² + (-1)² + (-1)² + (-1)² = 12`. -/
theorem isWilliamsonType_fin_three :
    IsWilliamsonType (Matrix.of fun _ _ : Fin 3 ↦ (1 : ℤ))
      williamsonThreeDiagMatrix williamsonThreeDiagMatrix williamsonThreeDiagMatrix := by
  let J : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun _ _ ↦ 1
  have hJ : J.IsPmOne := fun _ _ ↦ Or.inl rfl
  have hK : williamsonThreeDiagMatrix.IsPmOne := fun i j ↦ by
    simp only [williamsonThreeDiagMatrix, of_apply]
    split_ifs <;> simp
  have hJK : AreAmicable J williamsonThreeDiagMatrix := by
    rw [areAmicable_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, williamsonThreeDiagMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨hJ, hK, hK, hK, ?_, hJK, hJK, hJK, .refl _, .refl _, .refl _⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [williamsonThreeDiagMatrix, Matrix.mul_apply, Fin.sum_univ_three]

/-- Plugging the order-`3` Williamson quadruple into `williamsonMatrix` produces an explicit
integer Hadamard matrix of order `12`. -/
theorem exists_isHadamard_int_fin_twelve :
    ∃ H : Matrix (Fin 12) (Fin 12) ℤ, H.IsHadamard :=
  ⟨(williamsonMatrix (Matrix.of fun _ _ : Fin 3 ↦ (1 : ℤ)) williamsonThreeDiagMatrix
      williamsonThreeDiagMatrix williamsonThreeDiagMatrix).reindex (finCongr rfl) (finCongr rfl),
    isWilliamsonType_fin_three.isHadamard_williamsonMatrix.reindex _ _⟩

/-- Plugging the order-`3` Williamson quadruple into `turynQuaternaryMatrix` produces an explicit
quaternary Hadamard matrix of order `6` (an order in which no real Hadamard matrix exists by
`not_exists_isHadamard_int_fin_six`). -/
theorem exists_isQuaternaryHadamard_fin_six :
    ∃ H : Matrix (Fin 6) (Fin 6) ℂ, H.IsQuaternaryHadamard :=
  ⟨(turynQuaternaryMatrix (Matrix.of fun _ _ : Fin 3 ↦ (1 : ℤ)) williamsonThreeDiagMatrix
      williamsonThreeDiagMatrix williamsonThreeDiagMatrix).reindex (finCongr rfl) (finCongr rfl),
    isWilliamsonType_fin_three.isQuaternaryHadamard_turynQuaternaryMatrix.reindex _ _⟩

/-- **Sharpness of amicability in Williamson's plug-in**: there exist four `2 × 2` `±1`-matrices
`A, B, C, D` satisfying `A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ = 8 • 1` (failing amicability) whose
Williamson array `williamsonArray A B C D` is *not* Hadamard. -/
theorem exists_gram_sum_not_isHadamard_williamsonArray :
    ∃ A B C D : Matrix (Fin 2) (Fin 2) ℤ,
      A.IsPmOne ∧ B.IsPmOne ∧ C.IsPmOne ∧ D.IsPmOne ∧
        A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ = (8 : ℤ) • 1 ∧
        ¬ (williamsonArray A B C D).IsHadamard := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun _ j ↦ if j = 0 then 1 else -1
  let C : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = j then 1 else -1
  have hA : A.IsPmOne := fun _ j ↦ by simp only [A, of_apply]; split_ifs <;> simp
  have hC : C.IsPmOne := fun i j ↦ by simp only [C, of_apply]; split_ifs <;> simp
  refine ⟨A, A, C, C, hA, hA, hC, hC, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, C, Matrix.mul_apply, Fin.sum_univ_two]
  · intro hHad
    have hmul := hHad.mul_conjTranspose
    rw [conjTranspose_eq_transpose_of_trivial] at hmul
    have h02 := congr($hmul ((0 : Fin 4), (0 : Fin 2)) ((2 : Fin 4), (1 : Fin 2)))
    simp [A, C, Matrix.mul_apply, Matrix.neg_apply, Fintype.sum_prod_type, Fin.sum_univ_four,
      Fin.sum_univ_two] at h02

/-- **Sharpness of `Aᵀ * A` vs `A * Aᵀ` for row sums**: there exist four `2 × 2` `±1`-matrices
`A, B, C, D` with constant row sums `0, 0, 0, 0` satisfying
`A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ = (4 * card (Fin 2)) • 1` while
`0 ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 ≠ 4 * card (Fin 2)`. -/
theorem exists_gram_sum_rowSum_sq_ne_four_mul :
    ∃ A B C D : Matrix (Fin 2) (Fin 2) ℤ,
      A.IsPmOne ∧ B.IsPmOne ∧ C.IsPmOne ∧ D.IsPmOne ∧
        (∀ i, ∑ j, A i j = 0) ∧ (∀ i, ∑ j, B i j = 0) ∧
        (∀ i, ∑ j, C i j = 0) ∧ (∀ i, ∑ j, D i j = 0) ∧
        A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ = (4 * Fintype.card (Fin 2) : ℤ) • 1 ∧
        (0 : ℤ) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 ≠ 4 * (Fintype.card (Fin 2) : ℤ) := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun _ j ↦ if j = 0 then 1 else -1
  let C : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = j then 1 else -1
  have hA : A.IsPmOne := fun _ j ↦ by simp only [A, of_apply]; split_ifs <;> simp
  have hC : C.IsPmOne := fun i j ↦ by simp only [C, of_apply]; split_ifs <;> simp
  have hrowA : ∀ i, ∑ j, A i j = 0 := fun i ↦ by fin_cases i <;> simp [A, Fin.sum_univ_two]
  have hrowC : ∀ i, ∑ j, C i j = 0 := fun i ↦ by fin_cases i <;> simp [C, Fin.sum_univ_two]
  refine ⟨A, A, C, C, hA, hA, hC, hC, hrowA, hrowA, hrowC, hrowC, ?_, by norm_num⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, C, Matrix.mul_apply, Fin.sum_univ_two]

end WitnessesAndSharpness

end Matrix
