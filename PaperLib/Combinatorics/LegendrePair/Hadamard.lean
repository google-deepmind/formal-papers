module

public import PaperLib.Combinatorics.LegendrePair.Defs
public import Mathlib.Basic.Real.Star
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

import Mathlib.Algebra.Ring.Regular
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Binary and Quaternary Hadamard Matrices, Turyn Doubling, and Kotsireas–Winterhof Construction

This module develops binary (`{+1, -1}`) and quaternary (`{+1, i, -1, -i}`) Hadamard matrices,
their order obstructions, Turyn's quaternary-to-binary doubling and Kronecker constructions, the
Kotsireas–Winterhof bordered circulant construction from quaternary Legendre pairs, and the
resulting conditional implications from the Kotsireas–Winterhof conjecture to Turyn's quaternary
Hadamard conjecture and Paley's Hadamard conjecture:

1. **Binary and quaternary Hadamard predicates (`Combinatorics.IsBinaryHadamard`,
   `Combinatorics.IsQuaternaryHadamard`)**: one-sided row-orthogonality criteria over
   characteristic-zero commutative `*`-rings and `ℂ`, integer/real specializations, integer
   lifting, reindexing, and the divisibility obstruction
   `Fintype.card n = 1 ∨ Fintype.card n = 2 ∨ 4 ∣ Fintype.card n`.
2. **Turyn's constructions (1970)**: quaternary-to-binary order doubling `M ↦ 2M` via real/imaginary
   block decomposition on `n ⊕ n` and `Fin (2 * M)`, the quaternary order parity obstruction
   `Fintype.card n = 1 ∨ Even (Fintype.card n)`, and Kronecker doubling `M ↦ 2^r * M` via the
   order-`2` Sylvester matrix.
3. **Kotsireas–Winterhof construction (`M ↦ 2M + 2`, 2024)**: bordered two-circulant construction
   producing a quaternary Hadamard matrix of order `2 * M + 2` from any quaternary Legendre pair of
   length `M` (handling `M = 0`, positive even `M`, and odd `M`).
4. **Hadamard conjectures and conditional implications (`Combinatorics.TurynHadamardConjecture`,
   `Combinatorics.PaleyHadamardConjecture`)**: `KotsireasWinterhofConjecture` implies
   `TurynHadamardConjecture`, which in turn implies `PaleyHadamardConjecture`, together with
   existence and sharpness witnesses at orders `2`, `3`, `4`, and `6` under standard Lean axioms.

## Main declarations

- `Combinatorics.IsBinaryHadamard`, `Combinatorics.isBinaryHadamard_iff_mul_conjTranspose`,
  `Combinatorics.isBinaryHadamard_int_iff`, `Combinatorics.isBinaryHadamard_real_iff`,
  `Combinatorics.IsBinaryHadamard.map_intCast`, `Combinatorics.IsBinaryHadamard.exists_int_map_eq`,
  `Combinatorics.IsBinaryHadamard.reindex`,
  `Combinatorics.IsBinaryHadamard.card_eq_one_or_two_or_four_dvd`.
- `Combinatorics.IsQuaternaryHadamard`,
  `Combinatorics.isQuaternaryHadamard_iff_mul_conjTranspose`,
  `Combinatorics.IsBinaryHadamard.isQuaternaryHadamard`,
  `Combinatorics.IsQuaternaryHadamard.reindex`, `Combinatorics.IsQuaternaryHadamard.kronecker`,
  `Combinatorics.IsQuaternaryHadamard.exists_isBinaryHadamard_sum`,
  `Combinatorics.IsQuaternaryHadamard.exists_isBinaryHadamard_int_sum`,
  `Combinatorics.IsQuaternaryHadamard.card_eq_one_or_even`.
- `Combinatorics.exists_isBinaryHadamard_two_mul_of_isQuaternaryHadamard`,
  `Combinatorics.sylvesterTwo`, `Combinatorics.isBinaryHadamard_sylvesterTwo`,
  `Combinatorics.isQuaternaryHadamard_sylvesterTwo`,
  `Combinatorics.exists_isQuaternaryHadamard_two_mul`,
  `Combinatorics.exists_isQuaternaryHadamard_two_pow_mul`.
- `Combinatorics.exists_isQuaternaryHadamard_two_mul_add_two_of_isLegendrePair`.
- `Combinatorics.TurynHadamardConjecture`, `Combinatorics.PaleyHadamardConjecture`,
  `Combinatorics.paleyHadamardConjecture_iff_int`,
  `Combinatorics.TurynHadamardConjecture.paleyHadamardConjecture`,
  `Combinatorics.KotsireasWinterhofConjecture.turynHadamardConjecture`,
  `Combinatorics.KotsireasWinterhofConjecture.paleyHadamardConjecture`,
  `Combinatorics.KotsireasWinterhofConjecture.turyn_and_paley`.
- `Combinatorics.exists_isQuaternaryHadamard_two`, `Combinatorics.exists_isBinaryHadamard_four`,
  `Combinatorics.exists_isQuaternaryHadamard_six`,
  `Combinatorics.not_exists_isQuaternaryHadamard_three`,
  `Combinatorics.not_exists_isBinaryHadamard_six`.

## References

* Jonathan Jedwab, Thomas Pender, *Two constructions of quaternary Legendre pairs of even
  length*, arXiv:2408.08472 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics

open scoped Matrix Kronecker

/-! ### 1. Binary and Quaternary Hadamard Matrices -/

section BinaryHadamard

/-- A square matrix `H : Matrix n n R` over a `*`-semiring with negation is a **binary Hadamard
matrix** if every entry lies in `{1, -1}` and `H` satisfies `Matrix.IsHadamard`. -/
def IsBinaryHadamard {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R] [StarRing R] [Neg R]
    (H : Matrix n n R) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H.IsHadamard

theorem isBinaryHadamard_def {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R] [StarRing R]
    [Neg R] (H : Matrix n n R) :
    IsBinaryHadamard H = ((∀ i j, H i j = 1 ∨ H i j = -1) ∧ H.IsHadamard) := rfl

@[simp, grind =]
theorem isBinaryHadamard_iff {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R] [StarRing R]
    [Neg R] {H : Matrix n n R} :
    IsBinaryHadamard H ↔ (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H.IsHadamard := Iff.rfl

/-- Every entry of a binary Hadamard matrix equals `1` or `-1`. -/
theorem IsBinaryHadamard.apply_eq {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    [StarRing R] [Neg R] {H : Matrix n n R} (hH : IsBinaryHadamard H) (i j : n) :
    H i j = 1 ∨ H i j = -1 :=
  hH.1 i j

/-- Every binary Hadamard matrix is a Hadamard matrix. -/
theorem IsBinaryHadamard.isHadamard {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    [StarRing R] [Neg R] {H : Matrix n n R} (hH : IsBinaryHadamard H) : H.IsHadamard :=
  hH.2

/-- Reindexing rows and columns of a binary Hadamard matrix along equivalences preserves
`Combinatorics.IsBinaryHadamard`. -/
theorem IsBinaryHadamard.reindex {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [Semiring R] [StarRing R] [Neg R] (e₁ e₂ : n ≃ m)
    {H : Matrix n n R} (hH : IsBinaryHadamard H) :
    IsBinaryHadamard (Matrix.reindex e₁ e₂ H) :=
  ⟨fun i j ↦ hH.apply_eq (e₁.symm i) (e₂.symm j), hH.isHadamard.reindex e₁ e₂⟩

/-- Over `ℤ`, `Combinatorics.IsBinaryHadamard` coincides with `Matrix.IsHadamard` because
`unitary ℤ = {1, -1}`. -/
theorem isBinaryHadamard_int_iff {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℤ} :
    IsBinaryHadamard H ↔ H.IsHadamard :=
  ⟨fun hH ↦ hH.isHadamard,
    fun hH ↦ ⟨fun i j ↦ Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j), hH⟩⟩

/-- Over `ℝ`, `Combinatorics.IsBinaryHadamard` coincides with `Matrix.IsHadamard` because
`unitary ℝ = {1, -1}`. -/
theorem isBinaryHadamard_real_iff {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℝ} :
    IsBinaryHadamard H ↔ H.IsHadamard :=
  ⟨fun hH ↦ hH.isHadamard,
    fun hH ↦ ⟨fun i j ↦ Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j), hH⟩⟩

private lemma map_intCast_mul {n R : Type*} [Fintype n] [Ring R] (A B : Matrix n n ℤ) :
    (A * B).map (Int.cast : ℤ → R) = A.map Int.cast * B.map Int.cast := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_intCast_conjTranspose {n R : Type*} [Ring R] [StarRing R] (A : Matrix n n ℤ) :
    Aᴴ.map (Int.cast : ℤ → R) = (A.map Int.cast)ᴴ := by
  ext i j; simp [Matrix.conjTranspose_apply]

private lemma map_intCast_card_smul_one {n R : Type*} [Fintype n] [DecidableEq n] [Ring R] :
    ((Fintype.card n : ℤ) • (1 : Matrix n n ℤ)).map (Int.cast : ℤ → R) =
      (Fintype.card n : R) • (1 : Matrix n n R) := by
  change (Int.castRingHom R).mapMatrix ((Fintype.card n : ℤ) • 1) = _
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul, map_one]

/-- Casting an integer binary Hadamard matrix into any `*`-ring yields a binary Hadamard matrix. -/
theorem IsBinaryHadamard.map_intCast {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    [StarRing R] {H : Matrix n n ℤ} (hH : IsBinaryHadamard H) :
    IsBinaryHadamard (H.map (Int.cast : ℤ → R)) := by
  refine ⟨fun i j ↦ ?_, ?_⟩
  · rcases hH.apply_eq i j with h | h <;> simp [h]
  · rw [Matrix.isHadamard_iff]
    refine ⟨fun i j ↦ ?_, ?_, ?_⟩
    · rcases hH.apply_eq i j with h | h <;> simp [Unitary.mem_iff, h]
    · rw [← map_intCast_conjTranspose, ← map_intCast_mul, hH.isHadamard.mul_conjTranspose,
        map_intCast_card_smul_one]
    · rw [← map_intCast_conjTranspose, ← map_intCast_mul, hH.isHadamard.conjTranspose_mul,
        map_intCast_card_smul_one]

private lemma exists_int_matrix_of_pm_one {n R : Type*} [Ring R] {H : Matrix n n R}
    (hentry : ∀ i j, H i j = 1 ∨ H i j = -1) :
    ∃ H₀ : Matrix n n ℤ,
      (∀ i j, H₀ i j = 1 ∨ H₀ i j = -1) ∧ H₀.map (Int.cast : ℤ → R) = H := by
  classical
  refine ⟨Matrix.of fun i j ↦ if H i j = 1 then 1 else -1, fun i j ↦ ?_, ?_⟩
  · simp only [Matrix.of_apply]
    split_ifs <;> simp
  · ext i j
    simp only [Matrix.map_apply, Matrix.of_apply]
    split_ifs with h
    · simp [h]
    · rcases hentry i j with h1 | h2
      · exact absurd h1 h
      · simp [h2]

private lemma isBinaryHadamard_int_of_mul_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {H₀ : Matrix n n ℤ} (hentry : ∀ i j, H₀ i j = 1 ∨ H₀ i j = -1)
    (hmul : H₀ * H₀ᴴ = (Fintype.card n : ℤ) • 1) : IsBinaryHadamard H₀ := by
  refine ⟨hentry, ?_⟩
  have hunit : ∀ i j, H₀ i j ∈ unitary ℤ := fun i j ↦ by
    rcases hentry i j with h | h <;> simp [Unitary.mem_iff, h]
  rcases isEmpty_or_nonempty n with hEmpty | hNonempty
  · exact ⟨hunit, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · have hreg : IsRegular (Fintype.card n : ℤ) :=
      IsRegular.of_ne_zero' (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    exact Matrix.IsHadamard.of_mul_conjTranspose hunit hmul hreg

private lemma exists_isBinaryHadamard_int_of_mul_conjTranspose {n R : Type*} [Fintype n]
    [DecidableEq n] [Ring R] [StarRing R] [CharZero R] {H : Matrix n n R}
    (hentry : ∀ i j, H i j = 1 ∨ H i j = -1)
    (hmul : H * Hᴴ = (Fintype.card n : R) • 1) :
    ∃ H₀ : Matrix n n ℤ, IsBinaryHadamard H₀ ∧ H₀.map (Int.cast : ℤ → R) = H := by
  obtain ⟨H₀, hentry₀, hmap⟩ := exists_int_matrix_of_pm_one hentry
  have hmul₀ : H₀ * H₀ᴴ = (Fintype.card n : ℤ) • 1 := by
    ext i j
    apply Int.cast_injective (α := R)
    have hEq : (H₀ * H₀ᴴ).map (Int.cast : ℤ → R) =
        ((Fintype.card n : ℤ) • (1 : Matrix n n ℤ)).map (Int.cast : ℤ → R) := by
      rw [map_intCast_mul, map_intCast_conjTranspose, hmap, hmul, map_intCast_card_smul_one]
    simpa only [Matrix.map_apply] using congr_fun (congr_fun hEq i) j
  exact ⟨H₀, isBinaryHadamard_int_of_mul_conjTranspose hentry₀ hmul₀, hmap⟩

/-- Every binary Hadamard matrix over a characteristic-zero `*`-ring lifts to an integer binary
Hadamard matrix under `Int.cast`. -/
theorem IsBinaryHadamard.exists_int_map_eq {n R : Type*} [Fintype n] [DecidableEq n]
    [Ring R] [StarRing R] [CharZero R] {H : Matrix n n R} (hH : IsBinaryHadamard H) :
    ∃ H₀ : Matrix n n ℤ, IsBinaryHadamard H₀ ∧ H₀.map (Int.cast : ℤ → R) = H :=
  exists_isBinaryHadamard_int_of_mul_conjTranspose hH.apply_eq hH.isHadamard.mul_conjTranspose

/-- One-sided row-orthogonality characterization of `Combinatorics.IsBinaryHadamard` over any
characteristic-zero commutative `*`-ring. -/
theorem isBinaryHadamard_iff_mul_conjTranspose {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [StarRing R] [CharZero R] {H : Matrix n n R} :
    IsBinaryHadamard H ↔
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H * Hᴴ = (Fintype.card n : R) • 1 := by
  refine ⟨fun hH ↦ ⟨hH.apply_eq, hH.isHadamard.mul_conjTranspose⟩, fun ⟨hentry, hmul⟩ ↦ ?_⟩
  obtain ⟨H₀, hH₀, hmap⟩ := exists_isBinaryHadamard_int_of_mul_conjTranspose hentry hmul
  exact hmap ▸ hH₀.map_intCast

/-- **Paley divisibility obstruction for binary Hadamard matrices**: over any characteristic-zero
`*`-ring (including `ℂ`, `ℝ`, and `ℤ`), a nonempty binary Hadamard matrix has order `1`, `2`, or a
multiple of `4`. -/
theorem IsBinaryHadamard.card_eq_one_or_two_or_four_dvd {n R : Type*} [Fintype n] [DecidableEq n]
    [Ring R] [StarRing R] [CharZero R] [Nonempty n] {H : Matrix n n R}
    (hH : IsBinaryHadamard H) :
    Fintype.card n = 1 ∨ Fintype.card n = 2 ∨ 4 ∣ Fintype.card n := by
  obtain ⟨H₀, hH₀, _⟩ := hH.exists_int_map_eq
  have hpos : 0 < Fintype.card n := Fintype.card_pos
  rcases lt_or_ge 2 (Fintype.card n) with hgt | hle
  · exact Or.inr (Or.inr (hH₀.isHadamard.four_dvd_card hgt))
  · omega

end BinaryHadamard

section QuaternaryHadamard

/-- A complex square matrix `H : Matrix n n ℂ` is a **quaternary Hadamard matrix** if every entry
lies in `{1, i, -1, -i}` and `H` satisfies `Matrix.IsHadamard`. -/
def IsQuaternaryHadamard {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = Complex.I ∨ H i j = -1 ∨ H i j = -Complex.I) ∧ H.IsHadamard

theorem isQuaternaryHadamard_def {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) :
    IsQuaternaryHadamard H =
      ((∀ i j, H i j = 1 ∨ H i j = Complex.I ∨ H i j = -1 ∨ H i j = -Complex.I) ∧
        H.IsHadamard) := rfl

@[simp, grind =]
theorem isQuaternaryHadamard_iff {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} :
    IsQuaternaryHadamard H ↔
      (∀ i j, H i j = 1 ∨ H i j = Complex.I ∨ H i j = -1 ∨ H i j = -Complex.I) ∧
        H.IsHadamard := Iff.rfl

/-- Every entry of a quaternary Hadamard matrix lies in `{1, i, -1, -i}`. -/
theorem IsQuaternaryHadamard.apply_eq {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
    (hH : IsQuaternaryHadamard H) (i j : n) :
    H i j = 1 ∨ H i j = Complex.I ∨ H i j = -1 ∨ H i j = -Complex.I :=
  hH.1 i j

/-- Every quaternary Hadamard matrix is a complex Hadamard matrix. -/
theorem IsQuaternaryHadamard.isHadamard {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
    (hH : IsQuaternaryHadamard H) : H.IsHadamard :=
  hH.2

/-- Every complex binary Hadamard matrix is a quaternary Hadamard matrix. -/
theorem IsBinaryHadamard.isQuaternaryHadamard {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : IsBinaryHadamard H) : IsQuaternaryHadamard H :=
  ⟨fun i j ↦ (hH.apply_eq i j).imp_right fun h ↦ Or.inr (Or.inl h), hH.isHadamard⟩

/-- Reindexing rows and columns of a quaternary Hadamard matrix along equivalences preserves
`Combinatorics.IsQuaternaryHadamard`. -/
theorem IsQuaternaryHadamard.reindex {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (e₁ e₂ : n ≃ m) {H : Matrix n n ℂ} (hH : IsQuaternaryHadamard H) :
    IsQuaternaryHadamard (Matrix.reindex e₁ e₂ H) :=
  ⟨fun i j ↦ hH.apply_eq (e₁.symm i) (e₂.symm j), hH.isHadamard.reindex e₁ e₂⟩

/-- One-sided row-orthogonality characterization of `Combinatorics.IsQuaternaryHadamard`. -/
theorem isQuaternaryHadamard_iff_mul_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} :
    IsQuaternaryHadamard H ↔
      (∀ i j, H i j = 1 ∨ H i j = Complex.I ∨ H i j = -1 ∨ H i j = -Complex.I) ∧
        H * Hᴴ = (Fintype.card n : ℂ) • 1 := by
  refine ⟨fun hH ↦ ⟨hH.apply_eq, hH.isHadamard.mul_conjTranspose⟩, ?_⟩
  rintro ⟨hentry, hmul⟩
  refine ⟨hentry, ?_⟩
  have hunit : ∀ i j, H i j ∈ unitary ℂ := fun i j ↦ by
    rcases hentry i j with h | h | h | h <;> simp [Unitary.mem_iff, h]
  rcases isEmpty_or_nonempty n with hEmpty | hNonempty
  · exact ⟨hunit, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · have hreg : IsRegular (Fintype.card n : ℂ) :=
      IsRegular.of_ne_zero' (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    exact Matrix.IsHadamard.of_mul_conjTranspose hunit hmul hreg

/-- The Kronecker product of two quaternary Hadamard matrices is a quaternary Hadamard matrix. -/
theorem IsQuaternaryHadamard.kronecker {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {H₁ : Matrix m m ℂ} {H₂ : Matrix n n ℂ}
    (h₁ : IsQuaternaryHadamard H₁) (h₂ : IsQuaternaryHadamard H₂) :
    IsQuaternaryHadamard (H₁ ⊗ₖ H₂) := by
  refine ⟨fun p q ↦ ?_, h₁.isHadamard.kronecker h₂.isHadamard⟩
  rcases h₁.apply_eq p.1 q.1 with h | h | h | h <;>
    rcases h₂.apply_eq p.2 q.2 with h' | h' | h' | h' <;>
    simp [Matrix.kroneckerMap_apply, h, h']

end QuaternaryHadamard

/-! ### 2. Turyn's Quaternary-to-Binary Block Doubling and Parity Obstruction -/

section TurynSum

private lemma exists_turyn_int_decomp {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : IsQuaternaryHadamard H) :
    ∃ A B : Matrix n n ℤ,
      (∀ i j, (A + B) i j = 1 ∨ (A + B) i j = -1) ∧
      (∀ i j, (A - B) i j = 1 ∨ (A - B) i j = -1) ∧
      A * Aᵀ + B * Bᵀ = (Fintype.card n : ℤ) • 1 ∧
      B * Aᵀ = A * Bᵀ := by
  have hcoord : ∀ i j : n, ∃ a b : ℤ,
      H i j = (a : ℂ) + (b : ℂ) * Complex.I ∧
      (a + b = 1 ∨ a + b = -1) ∧ (a - b = 1 ∨ a - b = -1) := fun i j ↦ by
    rcases hH.apply_eq i j with h | h | h | h
    · exact ⟨1, 0, by simp [h], Or.inl rfl, Or.inl rfl⟩
    · exact ⟨0, 1, by simp [h], Or.inl rfl, Or.inr rfl⟩
    · exact ⟨-1, 0, by simp [h], Or.inr rfl, Or.inr rfl⟩
    · exact ⟨0, -1, by simp [h], Or.inr rfl, Or.inl rfl⟩
  choose a b hab using hcoord
  let A : Matrix n n ℤ := Matrix.of a
  let B : Matrix n n ℤ := Matrix.of b
  have hmul := hH.isHadamard.mul_conjTranspose
  have hterm : ∀ i k j : n,
      H i j * star (H k j) =
        ((a i j * a k j + b i j * b k j : ℤ) : ℂ) +
          ((b i j * a k j - a i j * b k j : ℤ) : ℂ) * Complex.I := fun i k j ↦ by
    rw [(hab i j).1, (hab k j).1]
    simp only [star_add, star_mul, star_intCast, Complex.star_def, Complex.conj_I]
    push_cast
    linear_combination (-(b i j : ℂ) * (b k j : ℂ)) * Complex.I_sq
  have hprod : ∀ i k : n,
      GaussianInt.toComplex ⟨(A * Aᵀ + B * Bᵀ) i k, (B * Aᵀ - A * Bᵀ) i k⟩ =
        GaussianInt.toComplex ⟨((Fintype.card n : ℤ) • (1 : Matrix n n ℤ)) i k, 0⟩ := fun i k ↦ by
    have hik := congr_fun (congr_fun hmul i) k
    rw [Matrix.mul_apply] at hik
    simp only [Matrix.conjTranspose_apply, hterm i k, Finset.sum_add_distrib,
      ← Finset.sum_mul] at hik
    have hlhs : GaussianInt.toComplex ⟨(A * Aᵀ + B * Bᵀ) i k, (B * Aᵀ - A * Bᵀ) i k⟩ =
        (∑ x, ((a i x * a k x + b i x * b k x : ℤ) : ℂ)) +
          (∑ x, ((b i x * a k x - a i x * b k x : ℤ) : ℂ)) * Complex.I := by
      rw [GaussianInt.toComplex_def']
      simp [A, B, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hrhs : (((Fintype.card n : ℂ) • (1 : Matrix n n ℂ)) i k) =
        GaussianInt.toComplex ⟨((Fintype.card n : ℤ) • (1 : Matrix n n ℤ)) i k, 0⟩ := by
      rw [GaussianInt.toComplex_def']
      by_cases hik_eq : i = k
      · subst hik_eq
        simp [Matrix.smul_apply, Matrix.one_apply_eq]
      · simp [Matrix.smul_apply, Matrix.one_apply_ne hik_eq]
    rw [hlhs, hik, hrhs]
  refine ⟨A, B, fun i j ↦ (hab i j).2.1, fun i j ↦ (hab i j).2.2, ?_, ?_⟩
  · ext i k
    exact congrArg Zsqrtd.re (GaussianInt.toComplex_injective (hprod i k))
  · rw [← sub_eq_zero]
    ext i k
    exact congrArg Zsqrtd.im (GaussianInt.toComplex_injective (hprod i k))

/-- **Turyn's quaternary-to-binary doubling (`n ↦ n ⊕ n`, integer form)**: every quaternary
Hadamard matrix on `n` yields an integer binary Hadamard matrix on `n ⊕ n` via
`Matrix.fromBlocks (A + B) (A - B) (-(A - B)) (A + B)`. -/
theorem IsQuaternaryHadamard.exists_isBinaryHadamard_int_sum {n : Type*} [Fintype n]
    [DecidableEq n] {H : Matrix n n ℂ} (hH : IsQuaternaryHadamard H) :
    ∃ H' : Matrix (n ⊕ n) (n ⊕ n) ℤ, IsBinaryHadamard H' := by
  obtain ⟨A, B, hAB_add, hAB_sub, hsum_gram, hcomm_gram⟩ := exists_turyn_int_decomp hH
  let T : Matrix (n ⊕ n) (n ⊕ n) ℤ := Matrix.fromBlocks (A + B) (A - B) (-(A - B)) (A + B)
  refine ⟨T, isBinaryHadamard_iff_mul_conjTranspose.mpr ⟨?_, ?_⟩⟩
  · intro i j
    rcases i with i | i <;> rcases j with j | j
    · exact hAB_add i j
    · exact hAB_sub i j
    · simp only [T, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply]
      rcases hAB_sub i j with h | h <;> simp [h]
    · exact hAB_add i j
  · have hconj : Tᴴ = Matrix.fromBlocks (Aᵀ + Bᵀ) (-(Aᵀ - Bᵀ)) (Aᵀ - Bᵀ) (Aᵀ + Bᵀ) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      simp [T, Matrix.fromBlocks_transpose, Matrix.transpose_add, Matrix.transpose_sub]
    have hdiag : (A + B) * (Aᵀ + Bᵀ) + (A - B) * (Aᵀ - Bᵀ) =
        (Fintype.card (n ⊕ n) : ℤ) • (1 : Matrix n n ℤ) := by
      have hexp : (A + B) * (Aᵀ + Bᵀ) + (A - B) * (Aᵀ - Bᵀ) =
          (2 : ℤ) • (A * Aᵀ + B * Bᵀ) := by
        noncomm_ring
      rw [hexp, hsum_gram, smul_smul, Fintype.card_sum]
      push_cast
      ring_nf
    have hoff₁₂ : (A + B) * -(Aᵀ - Bᵀ) + (A - B) * (Aᵀ + Bᵀ) = 0 := by
      have hexp : (A + B) * -(Aᵀ - Bᵀ) + (A - B) * (Aᵀ + Bᵀ) =
          (2 : ℤ) • (A * Bᵀ - B * Aᵀ) := by
        noncomm_ring
      rw [hexp, hcomm_gram, sub_self, smul_zero]
    have hoff₂₁ : -(A - B) * (Aᵀ + Bᵀ) + (A + B) * (Aᵀ - Bᵀ) = 0 := by
      have hexp : -(A - B) * (Aᵀ + Bᵀ) + (A + B) * (Aᵀ - Bᵀ) =
          (2 : ℤ) • (B * Aᵀ - A * Bᵀ) := by
        noncomm_ring
      rw [hexp, hcomm_gram, sub_self, smul_zero]
    have hdiag₂ : -(A - B) * -(Aᵀ - Bᵀ) + (A + B) * (Aᵀ + Bᵀ) =
        (Fintype.card (n ⊕ n) : ℤ) • (1 : Matrix n n ℤ) := by
      rw [neg_mul_neg, add_comm, hdiag]
    rw [hconj]
    simp only [T, Matrix.fromBlocks_multiply, hdiag, hoff₁₂, hoff₂₁, hdiag₂]
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]

/-- **Turyn's quaternary-to-binary doubling (`n ↦ n ⊕ n`, complex form)**: every quaternary
Hadamard matrix on `n` yields a complex binary Hadamard matrix on `n ⊕ n`. -/
theorem IsQuaternaryHadamard.exists_isBinaryHadamard_sum {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : IsQuaternaryHadamard H) :
    ∃ H' : Matrix (n ⊕ n) (n ⊕ n) ℂ, IsBinaryHadamard H' := by
  obtain ⟨H₀, hH₀⟩ := hH.exists_isBinaryHadamard_int_sum
  exact ⟨H₀.map Int.cast, hH₀.map_intCast⟩

/-- **Turyn parity obstruction for quaternary Hadamard matrices**: every nonempty quaternary
Hadamard matrix has order `1` or an even order. -/
theorem IsQuaternaryHadamard.card_eq_one_or_even {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {H : Matrix n n ℂ} (hH : IsQuaternaryHadamard H) :
    Fintype.card n = 1 ∨ Even (Fintype.card n) := by
  obtain ⟨H', hH'⟩ := hH.exists_isBinaryHadamard_int_sum
  have hcard := hH'.card_eq_one_or_two_or_four_dvd
  rw [Fintype.card_sum] at hcard
  rcases hcard with h1 | h2 | hdvd
  · omega
  · exact Or.inl (by omega)
  · exact Or.inr (even_iff_two_dvd.mpr (by omega))

end TurynSum

/-! ### 3. Turyn's `Fin`-Indexed Doubling Constructions -/

section TurynConstructions

/-- **Turyn's quaternary-to-binary order doubling (`M ↦ 2 * M`)**: a quaternary Hadamard matrix of
order `M` yields a complex binary Hadamard matrix of order `2 * M`. -/
theorem exists_isBinaryHadamard_two_mul_of_isQuaternaryHadamard {M : ℕ}
    {H : Matrix (Fin M) (Fin M) ℂ} (hH : IsQuaternaryHadamard H) :
    ∃ H' : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ, IsBinaryHadamard H' := by
  obtain ⟨H₀, hH₀⟩ := hH.exists_isBinaryHadamard_sum
  let e : Fin M ⊕ Fin M ≃ Fin (2 * M) := finSumFinEquiv.trans (finCongr (two_mul M).symm)
  exact ⟨Matrix.reindex e e H₀, hH₀.reindex e e⟩

/-- The order-`2` Sylvester Hadamard matrix `[[1, 1], [1, -1]]` over `ℂ`. -/
def sylvesterTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, 1], ![1, -1]]

theorem sylvesterTwo_def : sylvesterTwo = Matrix.of ![![1, 1], ![1, -1]] := rfl

/-- The order-`2` Sylvester matrix `Combinatorics.sylvesterTwo` is a binary Hadamard matrix. -/
theorem isBinaryHadamard_sylvesterTwo : IsBinaryHadamard sylvesterTwo := by
  rw [isBinaryHadamard_iff_mul_conjTranspose]
  refine ⟨?_, ?_⟩
  · rw [Fin.forall_fin_two]
    simp [Fin.forall_fin_two, sylvesterTwo]
  · ext i j
    revert i j
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two] <;>
      refine ⟨?_, ?_⟩ <;>
      simp [sylvesterTwo, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num

/-- The order-`2` Sylvester matrix `Combinatorics.sylvesterTwo` is a quaternary Hadamard matrix. -/
theorem isQuaternaryHadamard_sylvesterTwo : IsQuaternaryHadamard sylvesterTwo :=
  isBinaryHadamard_sylvesterTwo.isQuaternaryHadamard

/-- **Turyn's Kronecker doubling (`M ↦ 2 * M`)**: a quaternary Hadamard matrix of order `M` yields
a quaternary Hadamard matrix of order `2 * M` via Kronecker product with `sylvesterTwo`. -/
theorem exists_isQuaternaryHadamard_two_mul {M : ℕ} {H : Matrix (Fin M) (Fin M) ℂ}
    (hH : IsQuaternaryHadamard H) :
    ∃ H' : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ, IsQuaternaryHadamard H' :=
  ⟨Matrix.reindex finProdFinEquiv finProdFinEquiv (sylvesterTwo ⊗ₖ H),
    (isQuaternaryHadamard_sylvesterTwo.kronecker hH).reindex finProdFinEquiv finProdFinEquiv⟩

/-- **Iterated Kronecker doubling (`M ↦ 2 ^ r * M`)**: a quaternary Hadamard matrix of order `M`
yields a quaternary Hadamard matrix of order `2 ^ r * M` for every `r : ℕ`. -/
theorem exists_isQuaternaryHadamard_two_pow_mul (r M : ℕ)
    (h : ∃ H : Matrix (Fin M) (Fin M) ℂ, IsQuaternaryHadamard H) :
    ∃ H' : Matrix (Fin (2 ^ r * M)) (Fin (2 ^ r * M)) ℂ, IsQuaternaryHadamard H' := by
  induction r with
  | zero =>
    obtain ⟨H, hH⟩ := h
    let e : Fin M ≃ Fin (2 ^ 0 * M) := finCongr (by simp)
    exact ⟨Matrix.reindex e e H, hH.reindex e e⟩
  | succ r ih =>
    obtain ⟨H, hH⟩ := ih
    obtain ⟨H', hH'⟩ := exists_isQuaternaryHadamard_two_mul hH
    let e : Fin (2 * (2 ^ r * M)) ≃ Fin (2 ^ (r + 1) * M) := finCongr (by ring)
    exact ⟨Matrix.reindex e e H', hH'.reindex e e⟩

end TurynConstructions

/-! ### 4. Kotsireas–Winterhof Construction (`M ↦ 2M + 2`) -/

section KotsireasWinterhofConstruction

private lemma circulant_mul_conjTranspose_apply {M : ℕ} [NeZero M] (v : Fin M → ℂ) (i j : Fin M) :
    (Matrix.circulant v * (Matrix.circulant v)ᴴ) i j = periodicAutocorr v (j - i) := by
  rw [Matrix.mul_apply, periodicAutocorr_eq_sum]
  simp only [Matrix.conjTranspose_apply, Matrix.circulant_apply]
  refine Fintype.sum_equiv (Equiv.subLeft i) _ _ fun k ↦ ?_
  simp only [Equiv.subLeft_apply]; congr 2; abel_nf

private lemma sum_circulant_row {M : ℕ} [NeZero M] (v : Fin M → ℂ) (i : Fin M) :
    ∑ k : Fin M, v (i - k) = ∑ k : Fin M, v k :=
  Fintype.sum_equiv (Equiv.subLeft i) _ _ fun k ↦ by simp

private lemma sum_circulant_col {M : ℕ} [NeZero M] (v : Fin M → ℂ) (j : Fin M) :
    ∑ k : Fin M, v (k - j) = ∑ k : Fin M, v k :=
  Fintype.sum_equiv (Equiv.subRight j) _ _ fun k ↦ by simp

private lemma circulant_gram_sum_of_isLegendrePair {M : ℕ} [NeZero M] {a b : Fin M → ℂ}
    (hab : IsLegendrePair a b) :
    Matrix.circulant a * (Matrix.circulant a)ᴴ +
        Matrix.circulant b * (Matrix.circulant b)ᴴ =
      (2 * M + 2 : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) -
        (2 : ℂ) • Matrix.of (fun _ _ : Fin M ↦ (1 : ℂ)) := by
  rw [isLegendrePair_iff] at hab
  rcases hab with ⟨ha, hb, hcorr⟩
  ext i j
  rw [Matrix.add_apply, circulant_mul_conjTranspose_apply, circulant_mul_conjTranspose_apply]
  by_cases hij : i = j
  · subst hij
    rw [sub_self, periodicAutocorr_zero_of_isQuaternarySeq ha,
      periodicAutocorr_zero_of_isQuaternarySeq hb, Fintype.card_fin]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.of_apply,
      smul_eq_mul, mul_one]
    ring
  · have hne : (j - i).val ≠ 0 := Fin.val_ne_of_ne (sub_ne_zero.mpr (Ne.symm hij))
    rw [hcorr (j - i) hne]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, Matrix.of_apply,
      smul_eq_mul, mul_zero, mul_one, zero_sub]

private def kwBorderTR (M : ℕ) (u : ℂ) : Matrix (Fin 2) (Fin M ⊕ Fin M) ℂ :=
  Matrix.of fun r c ↦ Sum.elim (fun _ ↦ ![1, u] r) (fun _ ↦ ![1, -u] r) c

private def kwBorderBL (M : ℕ) (v₁ v₂ w₁ w₂ : ℂ) : Matrix (Fin M ⊕ Fin M) (Fin 2) ℂ :=
  Matrix.of fun r c ↦ Sum.elim (fun _ ↦ ![v₁, v₂] c) (fun _ ↦ ![w₁, w₂] c) r

private def kwCore {M : ℕ} (a b : Fin M → ℂ) : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ :=
  Matrix.fromBlocks (Matrix.circulant a) (Matrix.circulant b)
    (-(Matrix.circulant b)ᴴ) (Matrix.circulant a)ᴴ

private lemma kwCore_mul_conjTranspose {M : ℕ} [NeZero M] {a b : Fin M → ℂ}
    (hab : IsLegendrePair a b) :
    kwCore a b * (kwCore a b)ᴴ =
      Matrix.fromBlocks
        ((2 * M + 2 : ℂ) • 1 - (2 : ℂ) • Matrix.of (fun _ _ : Fin M ↦ (1 : ℂ))) 0 0
        ((2 * M + 2 : ℂ) • 1 - (2 : ℂ) • Matrix.of (fun _ _ : Fin M ↦ (1 : ℂ))) := by
  let A := Matrix.circulant a
  let B := Matrix.circulant b
  have hAB : A * B = B * A := Matrix.circulant_mul_comm a b
  have hAA : Aᴴ * A = A * Aᴴ := by
    rw [Matrix.conjTranspose_circulant]; exact Matrix.circulant_mul_comm _ a
  have hBB : Bᴴ * B = B * Bᴴ := by
    rw [Matrix.conjTranspose_circulant]; exact Matrix.circulant_mul_comm _ b
  have hBA : Bᴴ * Aᴴ = Aᴴ * Bᴴ := by
    simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hAB
  simp only [kwCore, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_neg,
    Matrix.conjTranspose_conjTranspose, Matrix.fromBlocks_multiply]
  have hb₁₂ : A * -B + B * A = 0 := by rw [mul_neg, hAB, neg_add_cancel]
  have hb₂₁ : -Bᴴ * Aᴴ + Aᴴ * Bᴴ = 0 := by rw [neg_mul, hBA, neg_add_cancel]
  have hb₂₂ : -Bᴴ * -B + Aᴴ * A = A * Aᴴ + B * Bᴴ := by
    rw [neg_mul_neg, hBB, hAA, add_comm]
  rw [hb₁₂, hb₂₁, hb₂₂, circulant_gram_sum_of_isLegendrePair hab]

private lemma isQuaternary_of_mem_fourthRoots {z : ℂ}
    (hz : z ∈ ({(1 : ℂ), Complex.I, -1, -Complex.I} : Set ℂ)) :
    z = 1 ∨ z = Complex.I ∨ z = -1 ∨ z = -Complex.I := by
  simpa using hz

private lemma kw_bordered_isQuaternaryHadamard {M : ℕ} [NeZero M] {a b : Fin M → ℂ}
    (hab : IsLegendrePair a b) {u v₁ v₂ w₁ w₂ : ℂ}
    (hu : u ∈ ({(1 : ℂ), Complex.I, -1, -Complex.I} : Set ℂ))
    (hv₁ : v₁ ∈ ({(1 : ℂ), Complex.I, -1, -Complex.I} : Set ℂ))
    (hv₂ : v₂ ∈ ({(1 : ℂ), Complex.I, -1, -Complex.I} : Set ℂ))
    (hw₁ : w₁ ∈ ({(1 : ℂ), Complex.I, -1, -Complex.I} : Set ℂ))
    (hw₂ : w₂ ∈ ({(1 : ℂ), Complex.I, -1, -Complex.I} : Set ℂ))
    (horth_vw : v₁ * star w₁ + v₂ * star w₂ = 0)
    (h0_inl : star v₁ + star v₂ + (star (∑ k, a k) + star (∑ k, b k)) = 0)
    (h0_inr : star w₁ + star w₂ + (-(∑ k, b k) + ∑ k, a k) = 0)
    (h1_inl : star v₁ - star v₂ + (u * star (∑ k, a k) - u * star (∑ k, b k)) = 0)
    (h1_inr : star w₁ - star w₂ + (u * -(∑ k, b k) - u * ∑ k, a k) = 0) :
    ∃ H : Matrix (Fin 2 ⊕ (Fin M ⊕ Fin M)) (Fin 2 ⊕ (Fin M ⊕ Fin M)) ℂ,
      IsQuaternaryHadamard H := by
  obtain ⟨ha, hb, _⟩ := isLegendrePair_iff.mp hab
  let J : Matrix (Fin M) (Fin M) ℂ := Matrix.of fun _ _ ↦ (1 : ℂ)
  let TL : Matrix (Fin 2) (Fin 2) ℂ := sylvesterTwo
  let TR : Matrix (Fin 2) (Fin M ⊕ Fin M) ℂ := kwBorderTR M u
  let BL : Matrix (Fin M ⊕ Fin M) (Fin 2) ℂ := kwBorderBL M v₁ v₂ w₁ w₂
  let BR : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ := kwCore a b
  let H : Matrix (Fin 2 ⊕ (Fin M ⊕ Fin M)) (Fin 2 ⊕ (Fin M ⊕ Fin M)) ℂ :=
    Matrix.fromBlocks TL TR BL BR
  have hu_norm : u * star u = 1 := by rcases hu with rfl | rfl | rfl | rfl <;> simp
  have hv₁_norm : v₁ * star v₁ = 1 := by rcases hv₁ with rfl | rfl | rfl | rfl <;> simp
  have hv₂_norm : v₂ * star v₂ = 1 := by rcases hv₂ with rfl | rfl | rfl | rfl <;> simp
  have hw₁_norm : w₁ * star w₁ = 1 := by rcases hw₁ with rfl | rfl | rfl | rfl <;> simp
  have hw₂_norm : w₂ * star w₂ = 1 := by rcases hw₂ with rfl | rfl | rfl | rfl <;> simp
  refine ⟨H, isQuaternaryHadamard_iff_mul_conjTranspose.mpr ⟨?_, ?_⟩⟩
  · intro i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j)
    · exact isQuaternaryHadamard_sylvesterTwo.apply_eq i j
    · revert i; rw [Fin.forall_fin_two]
      exact ⟨Or.inl rfl, isQuaternary_of_mem_fourthRoots hu⟩
    · revert i; rw [Fin.forall_fin_two]
      refine ⟨Or.inl rfl, ?_⟩
      simp only [H, Matrix.fromBlocks_apply₁₂, TR, kwBorderTR, Matrix.of_apply, Sum.elim_inr,
        Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rcases hu with rfl | rfl | rfl | rfl <;> simp
    · revert j; rw [Fin.forall_fin_two]
      exact ⟨isQuaternary_of_mem_fourthRoots hv₁, isQuaternary_of_mem_fourthRoots hv₂⟩
    · exact (isQuaternarySeq_iff.mp ha) (i - j)
    · exact (isQuaternarySeq_iff.mp hb) (i - j)
    · revert j; rw [Fin.forall_fin_two]
      exact ⟨isQuaternary_of_mem_fourthRoots hw₁, isQuaternary_of_mem_fourthRoots hw₂⟩
    · simp only [H, BR, kwCore, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₁,
        Matrix.neg_apply, Matrix.conjTranspose_apply, Matrix.circulant_apply]
      rcases (isQuaternarySeq_iff.mp hb) (j - i) with h | h | h | h <;> simp [h]
    · simp only [H, BR, kwCore, Matrix.fromBlocks_apply₂₂, Matrix.conjTranspose_apply,
        Matrix.circulant_apply]
      rcases (isQuaternarySeq_iff.mp ha) (j - i) with h | h | h | h <;> simp [h]
  · have hcard : (Fintype.card (Fin 2 ⊕ (Fin M ⊕ Fin M)) : ℂ) = 2 * M + 2 := by
      simp only [Fintype.card_sum, Fintype.card_fin]; push_cast; ring
    have h₁₁ : TL * TLᴴ + TR * TRᴴ = (2 * M + 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hTL : TL * TLᴴ = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        simpa [TL] using isBinaryHadamard_sylvesterTwo.isHadamard.mul_conjTranspose
      have hTR : TR * TRᴴ = (2 * M : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext r s; revert r s; rw [Fin.forall_fin_two]
        refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two] <;> refine ⟨?_, ?_⟩
        · rw [Matrix.mul_apply, Fintype.sum_sum_type]
          simp only [TR, kwBorderTR, Matrix.of_apply, Matrix.conjTranspose_apply, Sum.elim_inl,
            Sum.elim_inr, Fin.isValue, Matrix.cons_val_zero, star_one, mul_one, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Matrix.smul_apply,
            Matrix.one_apply_eq, smul_eq_mul]
          ring
        · rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [TR, kwBorderTR]
        · rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [TR, kwBorderTR]
        · rw [Matrix.mul_apply, Fintype.sum_sum_type]
          simp only [TR, kwBorderTR, Matrix.of_apply, Matrix.conjTranspose_apply, Sum.elim_inl,
            Sum.elim_inr, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_neg,
            mul_neg, neg_mul, neg_neg, hu_norm, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
            mul_one]
          ring
      rw [hTL, hTR, ← add_smul]; congr 1; ring
    have h₁₂ : TL * BLᴴ + TR * BRᴴ = 0 := by
      ext r c; revert r; rw [Fin.forall_fin_two]
      rcases c with q | q
      · refine ⟨?_, ?_⟩
        · have hL : (TL * BLᴴ) 0 (Sum.inl q) = star v₁ + star v₂ := by
            simp [TL, sylvesterTwo, BL, kwBorderBL, Matrix.mul_apply, Fin.sum_univ_two]
          have hR : (TR * BRᴴ) 0 (Sum.inl q) = star (∑ k, a k) + star (∑ k, b k) := by
            rw [Matrix.mul_apply, Fintype.sum_sum_type]
            simp [TR, kwBorderTR, BR, kwCore, ← map_sum, sum_circulant_row]
          rw [Matrix.add_apply, Matrix.zero_apply, hL, hR]; exact h0_inl
        · have hL : (TL * BLᴴ) 1 (Sum.inl q) = star v₁ - star v₂ := by
            simp [TL, sylvesterTwo, BL, kwBorderBL, Matrix.mul_apply, Fin.sum_univ_two,
              sub_eq_add_neg]
          have hR : (TR * BRᴴ) 1 (Sum.inl q) = u * star (∑ k, a k) - u * star (∑ k, b k) := by
            rw [Matrix.mul_apply, Fintype.sum_sum_type]
            simp only [TR, kwBorderTR, BR, kwCore, Matrix.of_apply, Matrix.conjTranspose_apply,
              Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.circulant_apply,
              Sum.elim_inl, Sum.elim_inr, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
              neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, ← star_sum, sum_circulant_row]
            ring
          rw [Matrix.add_apply, Matrix.zero_apply, hL, hR]; exact h1_inl
      · refine ⟨?_, ?_⟩
        · have hL : (TL * BLᴴ) 0 (Sum.inr q) = star w₁ + star w₂ := by
            simp [TL, sylvesterTwo, BL, kwBorderBL, Matrix.mul_apply, Fin.sum_univ_two]
          have hR : (TR * BRᴴ) 0 (Sum.inr q) = -(∑ k, b k) + ∑ k, a k := by
            rw [Matrix.mul_apply, Fintype.sum_sum_type]
            simp [TR, kwBorderTR, BR, kwCore, sum_circulant_col]
          rw [Matrix.add_apply, Matrix.zero_apply, hL, hR]; exact h0_inr
        · have hL : (TL * BLᴴ) 1 (Sum.inr q) = star w₁ - star w₂ := by
            simp [TL, sylvesterTwo, BL, kwBorderBL, Matrix.mul_apply, Fin.sum_univ_two,
              sub_eq_add_neg]
          have hR : (TR * BRᴴ) 1 (Sum.inr q) = u * -(∑ k, b k) - u * ∑ k, a k := by
            rw [Matrix.mul_apply, Fintype.sum_sum_type]
            simp only [TR, kwBorderTR, BR, kwCore, Matrix.of_apply, Matrix.conjTranspose_apply,
              Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply,
              Matrix.circulant_apply, Sum.elim_inl, Sum.elim_inr, Fin.isValue, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, star_neg, star_star, mul_neg, neg_mul,
              Finset.sum_neg_distrib, ← Finset.mul_sum, sum_circulant_col]
            ring
          rw [Matrix.add_apply, Matrix.zero_apply, hL, hR]; exact h1_inr
    have h₂₁ : BL * TLᴴ + BR * TRᴴ = 0 := by
      simpa [Matrix.conjTranspose_add, Matrix.conjTranspose_mul] using
        congrArg Matrix.conjTranspose h₁₂
    have hBL_gram : BL * BLᴴ = Matrix.fromBlocks ((2 : ℂ) • J) 0 0 ((2 : ℂ) • J) := by
      ext (p | p) (q | q)
      · have hL : (BL * BLᴴ) (Sum.inl p) (Sum.inl q) = v₁ * star v₁ + v₂ * star v₂ := by
          simp [BL, kwBorderBL, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hL, hv₁_norm, hv₂_norm]
        simp only [J, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
          mul_one]; ring
      · have hL : (BL * BLᴴ) (Sum.inl p) (Sum.inr q) = v₁ * star w₁ + v₂ * star w₂ := by
          simp [BL, kwBorderBL, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hL, horth_vw, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      · have hL : (BL * BLᴴ) (Sum.inr p) (Sum.inl q) = w₁ * star v₁ + w₂ * star v₂ := by
          simp [BL, kwBorderBL, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hL, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        simpa [star_add, star_mul, mul_comm] using congrArg star horth_vw
      · have hL : (BL * BLᴴ) (Sum.inr p) (Sum.inr q) = w₁ * star w₁ + w₂ * star w₂ := by
          simp [BL, kwBorderBL, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hL, hw₁_norm, hw₂_norm]
        simp only [J, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
          mul_one]; ring
    have h₂₂ : BL * BLᴴ + BR * BRᴴ =
        (2 * M + 2 : ℂ) • (1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ) := by
      rw [hBL_gram, kwCore_mul_conjTranspose hab, Matrix.fromBlocks_add]
      ext (i | i) (j | j) <;> simp [J, Matrix.one_apply]
    rw [hcard]; dsimp only [H]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, h₁₁, h₁₂, h₂₁, h₂₂]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]

/-- **Kotsireas–Winterhof bordered circulant construction (`M ↦ 2 * M + 2`, 2024)**: every
quaternary Legendre pair `(a, b)` of length `M` yields a quaternary Hadamard matrix of order
`2 * M + 2`. -/
theorem exists_isQuaternaryHadamard_two_mul_add_two_of_isLegendrePair
    {M : ℕ} {a b : Fin M → ℂ} (hab : IsLegendrePair a b) :
    ∃ H : Matrix (Fin (2 * M + 2)) (Fin (2 * M + 2)) ℂ, IsQuaternaryHadamard H := by
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos
  · exact ⟨sylvesterTwo, isQuaternaryHadamard_sylvesterTwo⟩
  · have : NeZero M := ⟨hM_pos.ne'⟩
    let e : Fin 2 ⊕ (Fin M ⊕ Fin M) ≃ Fin (2 * M + 2) :=
      ((Equiv.sumCongr (Equiv.refl (Fin 2)) finSumFinEquiv).trans finSumFinEquiv).trans
        (finCongr (by omega))
    rcases Nat.even_or_odd M with heven | hodd
    · have hnorm : ∃ a' b' : Fin M → ℂ, IsLegendrePair a' b' ∧
          ∑ k, a' k = 1 + Complex.I ∧ ∑ k, b' k = 0 := by
        obtain ⟨c, hc, ⟨hsa, hsb⟩ | ⟨hsb, hsa⟩⟩ :=
          exists_phase_sum_eq_of_isLegendrePair_even hM_pos heven hab
        · exact ⟨fun k ↦ c * a k, b, hab.const_mul_left hc, hsa, hsb⟩
        · exact ⟨fun k ↦ c * b k, a, hab.symm.const_mul_left hc, hsb, hsa⟩
      obtain ⟨a', b', hab', hsa, hsb⟩ := hnorm
      obtain ⟨H₀, hH₀⟩ := kw_bordered_isQuaternaryHadamard hab'
        (u := Complex.I) (v₁ := -1) (v₂ := -Complex.I) (w₁ := -1) (w₂ := Complex.I)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by rw [hsa, hsb]; simp only [star_neg, star_one, star_add, star_zero, Complex.star_def,
          Complex.conj_I]; ring)
        (by rw [hsa, hsb]; simp only [star_neg, star_one, Complex.star_def, Complex.conj_I]; ring)
        (by rw [hsa, hsb]; simp only [star_neg, star_one, star_add, star_zero, Complex.star_def,
          Complex.conj_I]; linear_combination -Complex.I_sq)
        (by rw [hsa, hsb]; simp only [star_neg, star_one, Complex.star_def, Complex.conj_I]
            linear_combination -Complex.I_sq)
      exact ⟨Matrix.reindex e e H₀, hH₀.reindex e e⟩
    · obtain ⟨c₁, hc₁, c₂, hc₂, hsa, hsb⟩ := exists_phase_sum_eq_one_of_isLegendrePair_odd hodd hab
      have hab' : IsLegendrePair (fun k ↦ c₁ * a k) (fun k ↦ c₂ * b k) :=
        (hab.const_mul_left hc₁).const_mul_right hc₂
      obtain ⟨H₀, hH₀⟩ := kw_bordered_isQuaternaryHadamard hab'
        (u := 1) (v₁ := -1) (v₂ := -1) (w₁ := 1) (w₂ := -1)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by rw [hsa, hsb]; simp) (by rw [hsa, hsb]; simp)
        (by rw [hsa, hsb]; simp) (by rw [hsa, hsb]; simp)
      exact ⟨Matrix.reindex e e H₀, hH₀.reindex e e⟩

end KotsireasWinterhofConstruction

/-! ### 5. Turyn and Paley Hadamard Conjectures and Conditional Implications -/

section Conjectures

/-- **Turyn's quaternary Hadamard conjecture**: for every positive even integer `M`, there exists
a quaternary Hadamard matrix of order `M`. -/
def TurynHadamardConjecture : Prop :=
  ∀ M : ℕ, 1 ≤ M → Even M → ∃ H : Matrix (Fin M) (Fin M) ℂ, IsQuaternaryHadamard H

theorem turynHadamardConjecture_def :
    TurynHadamardConjecture =
      (∀ M : ℕ, 1 ≤ M → Even M → ∃ H : Matrix (Fin M) (Fin M) ℂ, IsQuaternaryHadamard H) := rfl

@[simp, grind =]
theorem turynHadamardConjecture_iff :
    TurynHadamardConjecture ↔
      ∀ M : ℕ, 1 ≤ M → Even M → ∃ H : Matrix (Fin M) (Fin M) ℂ, IsQuaternaryHadamard H :=
  Iff.rfl

/-- **Paley's Hadamard conjecture**: for every positive multiple `M` of `4`, there exists a binary
Hadamard matrix of order `M`. -/
def PaleyHadamardConjecture : Prop :=
  ∀ M : ℕ, 1 ≤ M → 4 ∣ M → ∃ H : Matrix (Fin M) (Fin M) ℂ, IsBinaryHadamard H

theorem paleyHadamardConjecture_def :
    PaleyHadamardConjecture =
      (∀ M : ℕ, 1 ≤ M → 4 ∣ M → ∃ H : Matrix (Fin M) (Fin M) ℂ, IsBinaryHadamard H) := rfl

@[simp, grind =]
theorem paleyHadamardConjecture_iff :
    PaleyHadamardConjecture ↔
      ∀ M : ℕ, 1 ≤ M → 4 ∣ M → ∃ H : Matrix (Fin M) (Fin M) ℂ, IsBinaryHadamard H := Iff.rfl

/-- Equivalence of `Combinatorics.PaleyHadamardConjecture` with the existence of integer Hadamard
matrices of every positive order divisible by `4`. -/
theorem paleyHadamardConjecture_iff_int :
    PaleyHadamardConjecture ↔
      ∀ M : ℕ, 1 ≤ M → 4 ∣ M → ∃ H : Matrix (Fin M) (Fin M) ℤ, H.IsHadamard := by
  rw [paleyHadamardConjecture_iff]
  refine forall_congr' fun M ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨H, hH⟩
    obtain ⟨H₀, hH₀, _⟩ := hH.exists_int_map_eq
    exact ⟨H₀, hH₀.isHadamard⟩
  · rintro ⟨H₀, hH₀⟩
    exact ⟨H₀.map Int.cast, (isBinaryHadamard_int_iff.mpr hH₀).map_intCast⟩

/-- **Turyn implies Paley**: `Combinatorics.TurynHadamardConjecture` implies
`Combinatorics.PaleyHadamardConjecture` via Turyn's quaternary-to-binary order doubling. -/
theorem TurynHadamardConjecture.paleyHadamardConjecture
    (hTuryn : TurynHadamardConjecture) : PaleyHadamardConjecture := by
  rw [turynHadamardConjecture_iff] at hTuryn
  rw [paleyHadamardConjecture_iff]
  intro M hM hdvd
  obtain ⟨k, rfl⟩ := hdvd
  obtain ⟨H, hH⟩ := hTuryn (2 * k) (by omega) ⟨k, by omega⟩
  obtain ⟨H', hH'⟩ := exists_isBinaryHadamard_two_mul_of_isQuaternaryHadamard hH
  let e : Fin (2 * (2 * k)) ≃ Fin (4 * k) := finCongr (by ring)
  exact ⟨Matrix.reindex e e H', hH'.reindex e e⟩

private lemma exists_two_pow_mul_odd : ∀ M : ℕ, 1 ≤ M → ∃ r q : ℕ, Odd q ∧ M = 2 ^ r * q := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro hM
    rcases Nat.even_or_odd M with ⟨k, rfl⟩ | hodd
    · obtain ⟨r, q, hq, hk⟩ := ih k (by omega) (by omega)
      exact ⟨r + 1, q, hq, by rw [hk]; ring⟩
    · exact ⟨0, M, hodd, by simp⟩

/-- **Kotsireas–Winterhof implies Turyn**: `Combinatorics.KotsireasWinterhofConjecture` implies
`Combinatorics.TurynHadamardConjecture` by combining the `M ↦ 2 * M + 2` construction on even
lengths with iterated Kronecker doubling `M ↦ 2 ^ r * M`. -/
theorem KotsireasWinterhofConjecture.turynHadamardConjecture
    (hKW : KotsireasWinterhofConjecture) : TurynHadamardConjecture := by
  rw [kotsireasWinterhofConjecture_iff] at hKW
  rw [turynHadamardConjecture_iff]
  intro M hM heven
  obtain ⟨r, q, hq_odd, hM_eq⟩ := exists_two_pow_mul_odd M hM
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    obtain rfl : r = 0 := by omega
    simp only [pow_zero, one_mul] at hM_eq
    exact (Nat.not_even_iff_odd.mpr hq_odd) (hM_eq ▸ heven)
  have hbase : ∃ H₀ : Matrix (Fin (2 * q)) (Fin (2 * q)) ℂ, IsQuaternaryHadamard H₀ := by
    obtain ⟨N, rfl⟩ := hq_odd
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact ⟨sylvesterTwo, isQuaternaryHadamard_sylvesterTwo⟩
    · obtain ⟨a, b, hab⟩ := hKW N hN
      obtain ⟨H₁, hH₁⟩ := exists_isQuaternaryHadamard_two_mul_add_two_of_isLegendrePair hab
      let e : Fin (2 * (2 * N) + 2) ≃ Fin (2 * (2 * N + 1)) := finCongr (by ring)
      exact ⟨Matrix.reindex e e H₁, hH₁.reindex e e⟩
  obtain ⟨H', hH'⟩ := exists_isQuaternaryHadamard_two_pow_mul (r - 1) (2 * q) hbase
  have hpow : 2 ^ (r - 1) * (2 * q) = M := by
    rw [show 2 ^ (r - 1) * (2 * q) = (2 ^ (r - 1) * 2) * q by ring, ← pow_succ,
      Nat.sub_add_cancel hr_pos, hM_eq]
  let e : Fin (2 ^ (r - 1) * (2 * q)) ≃ Fin M := finCongr hpow
  exact ⟨Matrix.reindex e e H', hH'.reindex e e⟩

/-- **Kotsireas–Winterhof implies Paley**: `Combinatorics.KotsireasWinterhofConjecture` implies
`Combinatorics.PaleyHadamardConjecture`. -/
theorem KotsireasWinterhofConjecture.paleyHadamardConjecture
    (hKW : KotsireasWinterhofConjecture) : PaleyHadamardConjecture :=
  hKW.turynHadamardConjecture.paleyHadamardConjecture

/-- **Combined Kotsireas–Winterhof implication**: `Combinatorics.KotsireasWinterhofConjecture`
implies both `Combinatorics.TurynHadamardConjecture` and `Combinatorics.PaleyHadamardConjecture`. -/
theorem KotsireasWinterhofConjecture.turyn_and_paley
    (hKW : KotsireasWinterhofConjecture) :
    TurynHadamardConjecture ∧ PaleyHadamardConjecture :=
  ⟨hKW.turynHadamardConjecture, hKW.paleyHadamardConjecture⟩

end Conjectures

/-! ### 6. Existence and Sharpness Witnesses under Standard Lean Axioms -/

section Witnesses

/-- Existence of a quaternary Hadamard matrix of order `2`. -/
theorem exists_isQuaternaryHadamard_two :
    ∃ H : Matrix (Fin 2) (Fin 2) ℂ, IsQuaternaryHadamard H :=
  ⟨sylvesterTwo, isQuaternaryHadamard_sylvesterTwo⟩

/-- Existence of a binary Hadamard matrix of order `4` via Turyn's quaternary-to-binary doubling on
`sylvesterTwo`. -/
theorem exists_isBinaryHadamard_four :
    ∃ H : Matrix (Fin 4) (Fin 4) ℂ, IsBinaryHadamard H :=
  exists_isBinaryHadamard_two_mul_of_isQuaternaryHadamard isQuaternaryHadamard_sylvesterTwo

/-- Existence of a quaternary Hadamard matrix of order `6` via the Kotsireas–Winterhof construction
applied to the length-`2` quaternary Legendre pair `exists_isLegendrePair_two`. -/
theorem exists_isQuaternaryHadamard_six :
    ∃ H : Matrix (Fin 6) (Fin 6) ℂ, IsQuaternaryHadamard H := by
  obtain ⟨a, b, hab⟩ := exists_isLegendrePair_two
  exact exists_isQuaternaryHadamard_two_mul_add_two_of_isLegendrePair hab

/-- Parity sharpness at odd order `3`: no quaternary Hadamard matrix of order `3` exists. -/
theorem not_exists_isQuaternaryHadamard_three :
    ¬ ∃ H : Matrix (Fin 3) (Fin 3) ℂ, IsQuaternaryHadamard H := by
  rintro ⟨H, hH⟩
  have hcard := hH.card_eq_one_or_even
  rw [Fintype.card_fin] at hcard; revert hcard; decide

/-- Alphabet sharpness at order `6`: although a quaternary Hadamard matrix of order `6` exists
(`exists_isQuaternaryHadamard_six`), no binary Hadamard matrix of order `6` exists. -/
theorem not_exists_isBinaryHadamard_six :
    ¬ ∃ H : Matrix (Fin 6) (Fin 6) ℂ, IsBinaryHadamard H := by
  rintro ⟨H, hH⟩
  have hcard := hH.card_eq_one_or_two_or_four_dvd
  rw [Fintype.card_fin] at hcard; omega

end Witnesses

end Combinatorics
