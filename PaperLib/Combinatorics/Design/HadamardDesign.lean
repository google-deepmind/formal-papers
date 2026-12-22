module

public import PaperLib.Combinatorics.BlockDesign.Hadamard
public import PaperLib.Combinatorics.BlockDesign.HadamardExtension
public import PaperLib.Combinatorics.Design.Resolvable
public import Mathlib.Algebra.IsPrimePow

import PaperLib.Combinatorics.HadamardMatrix.Paley
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Hadamard `3`-Designs, Complement Resolutions, Sylvester and Paley Families

The normalized `(n - 1) × (n - 1)` Hadamard core `Matrix.hadamardCore`, the `{0, 1}` incidence
matrix `Matrix.hadamardThreeIncidence` and block family `Matrix.hadamardThreeFinset` of the
Hadamard `3`-design $H_3(t)$ for every order `4 * t` (`1 ≤ t`, including the `(4, 6, 3, 2, 1)`
design at `t = 1`), complement resolutions of `Matrix.hadamardThreeFinset`,
`Finset.hadamardExtend`, and arbitrary Hadamard `3`-designs `Finset.IsTDesign 3 (4 * t) (2 * t)
(t - 1)`, the canonical `Configuration.Iso` bridge between `(Matrix.hadamardDesignFinset Hᵀ).
hadamardExtend` and `Matrix.hadamardThreeFinset H`, infinite existence via Sylvester (`t = 2 ^ s`)
and Paley Type I (`IsPrimePow (4 * t - 1)`), conditional existence from
`Matrix.HadamardConjecture`, and concrete witnesses for `t ∈ {1, 2, 3}`.

## Main declarations

- **Normalized Hadamard core (`Matrix`)**:
  - `Matrix.hadamardCore`, `Matrix.hadamardCore_def`, `Matrix.hadamardCore_apply`,
    `Matrix.hadamardCore_transpose`, `Matrix.mem_hadamardCoreBlock_iff_hadamardCore`,
    `Matrix.IsNormalizedHadamard.hadamardCore_row_sum`,
    `Matrix.IsNormalizedHadamard.hadamardCore_col_sum`,
    `Matrix.IsNormalizedHadamard.hadamardCore_mul_transpose`,
    `Matrix.IsNormalizedHadamard.hadamardCore_transpose_mul`.
- **Hadamard `3`-design incidence, blocks, block design, and resolution (`1 ≤ t`) (`Matrix`)**:
  - `Matrix.hadamardThreeColEquiv`, `Matrix.hadamardThreeIncidence`,
    `Matrix.hadamardThreeBlock`, `Matrix.hadamardThreeFinset`,
    `Matrix.IsNormalizedHadamard.injective_hadamardThreeBlock`,
    `Matrix.IsNormalizedHadamard.card_hadamardThreeBlock`,
    `Matrix.IsNormalizedHadamard.card_hadamardThreeFinset`,
    `Matrix.IsNormalizedHadamard.hadamardThreeResolution`,
    `Matrix.IsNormalizedHadamard.isResolvable_hadamardThreeFinset`,
    `Matrix.IsNormalizedHadamard.isPointRegular_hadamardThreeFinset`,
    `Matrix.IsNormalizedHadamard.isLineRegular_hadamardThreeFinset`,
    `Matrix.IsNormalizedHadamard.isTactical_hadamardThreeFinset`,
    `Matrix.IsNormalizedHadamard.isBlockDesign_hadamardThreeFinset`,
    `Matrix.IsNormalizedHadamard.isBIBD_hadamardThreeFinset`,
    `Matrix.IsNormalizedHadamard.hadamardThreeIncidence_mul_transpose`.
- **Complement resolutions and `hadamardExtend`–`hadamardThreeFinset` bridge (`Finset`,
  `Matrix`)**:
  - `Finset.hadamardExtendResolution`, `Finset.isAlphaResolution_hadamardExtendResolution`,
    `Finset.isResolvable_hadamardExtend`, `Finset.IsSymmetricBIBD.isBlockDesign_hadamardExtend`,
    `Finset.IsSymmetricBIBD.isPointRegular_hadamardExtend`,
    `Finset.IsSymmetricBIBD.isTactical_hadamardExtend`,
    `Finset.IsTDesign.isBlockDesign_hadamardThree`, `Finset.IsTDesign.isTactical_hadamardThree`,
    `Finset.IsTDesign.hadamardThreeResolution`, `Finset.IsTDesign.isResolvable_hadamardThree`,
    `Matrix.hadamardOptionEquiv`,
    `Matrix.map_hadamardExtend_hadamardDesignFinset_eq_hadamardThreeFinset`,
    `Matrix.hadamardExtendTransposeIsoHadamardThree`,
    `Matrix.IsNormalizedHadamard.isTDesign_hadamardThreeFinset`.
- **Sylvester, Paley Type I, Hadamard conjecture bridge, and witnesses (`Matrix`,
  `FiniteField`)**:
  - `Matrix.isNormalizedHadamard_hadamardPowTwo`, `Matrix.exists_isNormalizedHadamard_two_pow`,
    `FiniteField.exists_isNormalizedHadamard_paley`,
    `Matrix.exists_isNormalizedHadamard_of_isPrimePow`,
    `Matrix.exists_resolvable_hadamardThree_two_pow`,
    `Matrix.exists_resolvable_hadamardThree_of_isPrimePow`,
    `Matrix.HadamardConjectureAt.exists_resolvable_hadamardThree`,
    `Matrix.HadamardConjecture.exists_resolvable_hadamardThree`,
    concrete witnesses for `t = 1` (`hadamardFour`), `t = 2` (`hadamardEight`), and `t = 3`
    (Paley on `ZMod 11`), plus boundary sharpness at `t = 1` and `(4, 3)` resolvability.

## References

* Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon Lee, *Achieving the Exactly Optimal Privacy-Utility
  Trade-Off With Low Communication Cost via Shared Randomness*, arXiv:2307.03962 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Matrix
open Finset

/-! ### 1. Normalized Hadamard Core -/

namespace Matrix

section HadamardCore

private lemma sum_fin_zero_add {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 0 < n)
    (f : Fin n → M) :
    (∑ k : Fin n, f k) = f ⟨0, hn⟩ + ∑ j : Fin (n - 1), f ⟨j.val + 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Fin.sum_univ_succ]
  rfl

/-- The `(n - 1) × (n - 1)` off-border core `Matrix.hadamardCore H` obtained by deleting row `0`
and column `0` of `H : Matrix (Fin n) (Fin n) ℤ`. -/
def hadamardCore {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ :=
  Matrix.of fun i j ↦ H ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩

/-- Definitional unfolding of `Matrix.hadamardCore`. -/
theorem hadamardCore_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) :
    hadamardCore H = Matrix.of fun i j ↦ H ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ := by
  rfl

/-- Entry evaluation for `Matrix.hadamardCore`. -/
@[simp, grind =]
theorem hadamardCore_apply {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (i j : Fin (n - 1)) :
    hadamardCore H i j = H ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ := by rfl

/-- Transposition commutes with taking the off-border core. -/
@[simp, grind =]
theorem hadamardCore_transpose {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) :
    (hadamardCore H)ᵀ = hadamardCore Hᵀ := by rfl

/-- Core block membership in terms of `Matrix.hadamardCore`. -/
theorem mem_hadamardCoreBlock_iff_hadamardCore {m : ℕ}
    (H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ) (i j : Fin (4 * m - 1)) :
    j ∈ hadamardCoreBlock H i ↔ hadamardCore H i j = 1 := by
  simp [mem_hadamardCoreBlock_iff, hadamardCore_apply]

namespace IsNormalizedHadamard

/-- Every entry of `Matrix.hadamardCore H` for a normalized Hadamard matrix `H` is `1` or `-1`. -/
theorem hadamardCore_entry_pm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : H.IsNormalizedHadamard) (i j : Fin (n - 1)) :
    hadamardCore H i j = 1 ∨ hadamardCore H i j = -1 :=
  Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.isHadamard.apply_mem _ _)

/-- Every row of the off-border core of a normalized Hadamard matrix (`0 < n`) sums to `-1`. -/
theorem hadamardCore_row_sum {n : ℕ} (hn : 0 < n) {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : H.IsNormalizedHadamard) (i : Fin (n - 1)) :
    ∑ j : Fin (n - 1), hadamardCore H i j = -1 := by
  have hne : (⟨0, hn⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by
    simp [Fin.ext_iff]
  have horth := congrFun (congrFun hH.isHadamard.mul_conjTranspose ⟨0, hn⟩)
    ⟨i.val + 1, by omega⟩
  rw [Matrix.mul_apply, sum_fin_zero_add hn] at horth
  simp only [conjTranspose_apply, star_trivial, Matrix.smul_apply, Matrix.one_apply_ne hne,
    smul_zero, hH.row_zero (i := ⟨0, hn⟩) _ rfl, one_mul,
    hH.col_zero (j := ⟨0, hn⟩) _ rfl] at horth
  simpa [hadamardCore_apply] using eq_neg_of_add_eq_zero_right horth

/-- Every column of the off-border core of a normalized Hadamard matrix (`0 < n`) sums to `-1`. -/
theorem hadamardCore_col_sum {n : ℕ} (hn : 0 < n) {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : H.IsNormalizedHadamard) (j : Fin (n - 1)) :
    ∑ i : Fin (n - 1), hadamardCore H i j = -1 := by
  simpa [hadamardCore_transpose] using hH.transpose.hadamardCore_row_sum hn j

/-- Core Gram identity for a normalized Hadamard matrix (`0 < n`):
`hadamardCore H * (hadamardCore H)ᵀ = n • 1 - J`. -/
theorem hadamardCore_mul_transpose {n : ℕ} (hn : 0 < n) {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : H.IsNormalizedHadamard) :
    hadamardCore H * (hadamardCore H)ᵀ =
      (n : ℤ) • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ) - Matrix.of fun _ _ ↦ 1 := by
  ext i₁ i₂
  rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply]
  by_cases hi : i₁ = i₂
  · subst hi
    have hsq : ∀ j : Fin (n - 1),
        hadamardCore H i₁ j * (hadamardCore H)ᵀ j i₁ = 1 := fun j ↦ by
      rw [Matrix.transpose_apply]
      rcases hH.hadamardCore_entry_pm i₁ j with h | h <;>
        simp only [h, mul_one, mul_neg, neg_neg]
    simp only [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Matrix.one_apply_eq, smul_eq_mul]
    omega
  · have hne : (⟨i₁.val + 1, by omega⟩ : Fin n) ≠ ⟨i₂.val + 1, by omega⟩ := by
      intro h
      exact hi (Fin.ext (by have h' := congrArg Fin.val h; dsimp at h'; omega))
    have horth := congrFun (congrFun hH.isHadamard.mul_conjTranspose
      ⟨i₁.val + 1, by omega⟩) ⟨i₂.val + 1, by omega⟩
    rw [Matrix.mul_apply, sum_fin_zero_add hn] at horth
    simp only [conjTranspose_apply, star_trivial, Matrix.smul_apply, Matrix.one_apply_ne hne,
      smul_zero, hH.col_zero (j := ⟨0, hn⟩) _ rfl, mul_one] at horth
    have hsum : ∑ j : Fin (n - 1), hadamardCore H i₁ j * (hadamardCore H)ᵀ j i₂ = -1 := by
      simpa [Matrix.transpose_apply, hadamardCore_apply] using eq_neg_of_add_eq_zero_right horth
    rw [hsum, Matrix.one_apply_ne hi, smul_zero, zero_sub]

/-- Dual core Gram identity for a normalized Hadamard matrix (`0 < n`):
`(hadamardCore H)ᵀ * hadamardCore H = n • 1 - J`. -/
theorem hadamardCore_transpose_mul {n : ℕ} (hn : 0 < n) {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : H.IsNormalizedHadamard) :
    (hadamardCore H)ᵀ * hadamardCore H =
      (n : ℤ) • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ) - Matrix.of fun _ _ ↦ 1 := by
  simpa [hadamardCore_transpose] using hH.transpose.hadamardCore_mul_transpose hn

end IsNormalizedHadamard

end HadamardCore

/-! ### 2. Hadamard `3`-Design $H_3(t)$ Incidence Matrix, Blocks, and Properties (`1 ≤ t`) -/

section HadamardThreeDesign

/-- Canonical column bijection splitting `Fin (8 * t - 2)` into left block indices `(0, j)` and
right block indices `(1, j)` for `j : Fin (4 * t - 1)`. -/
def hadamardThreeColEquiv (t : ℕ) : Fin 2 × Fin (4 * t - 1) ≃ Fin (8 * t - 2) :=
  finProdFinEquiv.trans (finCongr (by omega))

/-- Definitional unfolding of `Matrix.hadamardThreeColEquiv`. -/
theorem hadamardThreeColEquiv_def (t : ℕ) :
    hadamardThreeColEquiv t = finProdFinEquiv.trans (finCongr (by omega)) := by rfl

/-- Left-half index evaluation of `Matrix.hadamardThreeColEquiv`. -/
@[simp, grind =]
theorem hadamardThreeColEquiv_zero (t : ℕ) (j : Fin (4 * t - 1)) :
    hadamardThreeColEquiv t (0, j) = ⟨j.val, by omega⟩ := by
  ext
  simp [hadamardThreeColEquiv]

/-- Right-half index evaluation of `Matrix.hadamardThreeColEquiv`. -/
@[simp, grind =]
theorem hadamardThreeColEquiv_one (t : ℕ) (j : Fin (4 * t - 1)) :
    hadamardThreeColEquiv t (1, j) = ⟨j.val + (4 * t - 1), by omega⟩ := by
  ext
  simp [hadamardThreeColEquiv]

/-- The `4t × (8t - 2)` `{0, 1}` incidence matrix
`[[H₁, H₂], [1, 0]]` of the Hadamard `3`-design associated to a `4t × 4t` matrix `H`. -/
def hadamardThreeIncidence {t : ℕ} (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ) :
    Matrix (Fin (4 * t)) (Fin (8 * t - 2)) ℤ :=
  Matrix.of fun r c ↦
    let p := (hadamardThreeColEquiv t).symm c
    if hr : r.val < 4 * t - 1 then
      if p.1 = 0 then
        if hadamardCore H ⟨r.val, hr⟩ p.2 = 1 then 1 else 0
      else
        if hadamardCore H ⟨r.val, hr⟩ p.2 = 1 then 0 else 1
    else
      if p.1 = 0 then 1 else 0

/-- Definitional unfolding of `Matrix.hadamardThreeIncidence`. -/
theorem hadamardThreeIncidence_def {t : ℕ} (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ) :
    hadamardThreeIncidence H = Matrix.of fun r c ↦
      let p := (hadamardThreeColEquiv t).symm c
      if hr : r.val < 4 * t - 1 then
        if p.1 = 0 then
          if hadamardCore H ⟨r.val, hr⟩ p.2 = 1 then 1 else 0
        else
          if hadamardCore H ⟨r.val, hr⟩ p.2 = 1 then 0 else 1
      else
        if p.1 = 0 then 1 else 0 := by rfl

/-- Core entry evaluation of `Matrix.hadamardThreeIncidence` in the left half `H₁`. -/
@[grind =]
theorem hadamardThreeIncidence_apply_zero {t : ℕ} (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ)
    (i j : Fin (4 * t - 1)) :
    hadamardThreeIncidence H ⟨i.val, by omega⟩ (hadamardThreeColEquiv t (0, j)) =
      if hadamardCore H i j = 1 then 1 else 0 := by
  rw [hadamardThreeIncidence_def]
  simp only [Matrix.of_apply, Equiv.symm_apply_apply, i.isLt, ↓reduceDIte, ↓reduceIte]

/-- Core entry evaluation of `Matrix.hadamardThreeIncidence` in the right half `H₂`. -/
@[grind =]
theorem hadamardThreeIncidence_apply_one {t : ℕ} (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ)
    (i j : Fin (4 * t - 1)) :
    hadamardThreeIncidence H ⟨i.val, by omega⟩ (hadamardThreeColEquiv t (1, j)) =
      if hadamardCore H i j = 1 then 0 else 1 := by
  rw [hadamardThreeIncidence_def]
  simp only [Matrix.of_apply, Equiv.symm_apply_apply, i.isLt, ↓reduceDIte]
  rfl

/-- Bottom-row entry evaluation of `Matrix.hadamardThreeIncidence` in the left half `H₁`. -/
@[grind =]
theorem hadamardThreeIncidence_last_zero {t : ℕ} (ht : 1 ≤ t)
    (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ) (j : Fin (4 * t - 1)) :
    hadamardThreeIncidence H ⟨4 * t - 1, by omega⟩ (hadamardThreeColEquiv t (0, j)) = 1 := by
  rw [hadamardThreeIncidence_def]
  simp only [Matrix.of_apply, Equiv.symm_apply_apply, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]

/-- Bottom-row entry evaluation of `Matrix.hadamardThreeIncidence` in the right half `H₂`. -/
@[grind =]
theorem hadamardThreeIncidence_last_one {t : ℕ} (ht : 1 ≤ t)
    (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ) (j : Fin (4 * t - 1)) :
    hadamardThreeIncidence H ⟨4 * t - 1, by omega⟩ (hadamardThreeColEquiv t (1, j)) = 0 := by
  rw [hadamardThreeIncidence_def]
  simp only [Matrix.of_apply, Equiv.symm_apply_apply, lt_self_iff_false, ↓reduceDIte]
  rfl

/-- Every entry of `Matrix.hadamardThreeIncidence H` is `0` or `1`. -/
theorem hadamardThreeIncidence_mem_zero_one {t : ℕ} (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ)
    (r : Fin (4 * t)) (c : Fin (8 * t - 2)) :
    hadamardThreeIncidence H r c = 0 ∨ hadamardThreeIncidence H r c = 1 := by
  rw [hadamardThreeIncidence_def, Matrix.of_apply]
  dsimp only
  split_ifs <;> simp

/-- For a Hadamard matrix `H`, the left-half core entry `H₁ i j` equals
`(1 + hadamardCore H i j) / 2`. -/
theorem hadamardThreeIncidence_apply_zero_eq_div {t : ℕ}
    {H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ} (hH : H.IsHadamard) (i j : Fin (4 * t - 1)) :
    hadamardThreeIncidence H ⟨i.val, by omega⟩ (hadamardThreeColEquiv t (0, j)) =
      (1 + hadamardCore H i j) / 2 := by
  rw [hadamardThreeIncidence_apply_zero]
  rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp
      (hH.apply_mem ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩) with h | h <;>
    simp [hadamardCore_apply, h]

/-- For a Hadamard matrix `H`, the right-half core entry `H₂ i j` equals
`(1 - hadamardCore H i j) / 2`. -/
theorem hadamardThreeIncidence_apply_one_eq_div {t : ℕ}
    {H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ} (hH : H.IsHadamard) (i j : Fin (4 * t - 1)) :
    hadamardThreeIncidence H ⟨i.val, by omega⟩ (hadamardThreeColEquiv t (1, j)) =
      (1 - hadamardCore H i j) / 2 := by
  rw [hadamardThreeIncidence_apply_one]
  rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp
      (hH.apply_mem ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩) with h | h <;>
    simp [hadamardCore_apply, h]

/-- The `(s, j)`-th block of `Matrix.hadamardThreeFinset H` (`s : Fin 2`, `j : Fin (4 * t - 1)`):
`s = 0` takes `{i | hadamardCore H i j = 1}` together with the bottom point `4t - 1`, while
`s = 1` takes its complement in `Fin (4 * t)`. -/
def hadamardThreeBlock {t : ℕ} (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ)
    (s : Fin 2) (j : Fin (4 * t - 1)) : Finset (Fin (4 * t)) :=
  let left : Finset (Fin (4 * t)) :=
    Finset.univ.filter fun r ↦
      if hr : r.val < 4 * t - 1 then hadamardCore H ⟨r.val, hr⟩ j = 1 else True
  if s = 0 then left else Finset.univ \ left

/-- Definitional unfolding of `Matrix.hadamardThreeBlock`. -/
theorem hadamardThreeBlock_def {t : ℕ} (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ)
    (s : Fin 2) (j : Fin (4 * t - 1)) :
    hadamardThreeBlock H s j =
      if s = 0 then
        Finset.univ.filter fun r ↦
          if hr : r.val < 4 * t - 1 then hadamardCore H ⟨r.val, hr⟩ j = 1 else True
      else
        Finset.univ \
          Finset.univ.filter fun r ↦
            if hr : r.val < 4 * t - 1 then hadamardCore H ⟨r.val, hr⟩ j = 1 else True := by rfl

/-- Right blocks are exact complements of left blocks in `Fin (4 * t)`. -/
@[simp, grind =]
theorem hadamardThreeBlock_one_eq_univ_sdiff {t : ℕ} (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ)
    (j : Fin (4 * t - 1)) :
    hadamardThreeBlock H 1 j = Finset.univ \ hadamardThreeBlock H 0 j := by
  simp [hadamardThreeBlock_def]

/-- Core membership in a left block `hadamardThreeBlock H 0 j` corresponds to
`hadamardCoreBlock Hᵀ j`. -/
@[simp, grind =]
theorem mem_hadamardThreeBlock_core_zero {t : ℕ} (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ)
    (i j : Fin (4 * t - 1)) :
    (⟨i.val, by omega⟩ : Fin (4 * t)) ∈ hadamardThreeBlock H 0 j ↔
      i ∈ hadamardCoreBlock Hᵀ j := by
  simp [hadamardThreeBlock_def, i.isLt, mem_hadamardCoreBlock_iff, hadamardCore_apply]

/-- Core membership in a right block `hadamardThreeBlock H 1 j`. -/
@[grind =]
theorem mem_hadamardThreeBlock_core_one {t : ℕ} (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ)
    (i j : Fin (4 * t - 1)) :
    (⟨i.val, by omega⟩ : Fin (4 * t)) ∈ hadamardThreeBlock H 1 j ↔
      hadamardCore H i j ≠ 1 := by
  simp [hadamardThreeBlock_def, i.isLt]

/-- The bottom point `4t - 1` belongs to `hadamardThreeBlock H s j` iff `s = 0`. -/
@[simp, grind =]
theorem mem_hadamardThreeBlock_last_iff {t : ℕ} (ht : 1 ≤ t)
    (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ) (s : Fin 2) (j : Fin (4 * t - 1)) :
    (⟨4 * t - 1, by omega⟩ : Fin (4 * t)) ∈ hadamardThreeBlock H s j ↔ s = 0 := by
  fin_cases s <;> simp [hadamardThreeBlock_def]

/-- Block membership coincides with `1`-entries of `Matrix.hadamardThreeIncidence`. -/
theorem mem_hadamardThreeBlock_iff_hadamardThreeIncidence_eq_one {t : ℕ}
    (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ) (r : Fin (4 * t)) (s : Fin 2)
    (j : Fin (4 * t - 1)) :
    r ∈ hadamardThreeBlock H s j ↔
      hadamardThreeIncidence H r (hadamardThreeColEquiv t (s, j)) = 1 := by
  rw [hadamardThreeIncidence_def, Matrix.of_apply]
  dsimp only
  rw [Equiv.symm_apply_apply]
  rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1) with rfl | rfl <;>
    by_cases hr : r.val < 4 * t - 1 <;>
    simp [hadamardThreeBlock_def, hr]

/-- The block family `Matrix.hadamardThreeFinset H : Finset (Finset (Fin (4 * t)))` of the
Hadamard `3`-design associated to `H`. -/
def hadamardThreeFinset {t : ℕ} (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ) :
    Finset (Finset (Fin (4 * t))) :=
  Finset.univ.image fun p : Fin 2 × Fin (4 * t - 1) ↦ hadamardThreeBlock H p.1 p.2

/-- Definitional unfolding of `Matrix.hadamardThreeFinset`. -/
theorem hadamardThreeFinset_def {t : ℕ} (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ) :
    hadamardThreeFinset H =
      Finset.univ.image fun p : Fin 2 × Fin (4 * t - 1) ↦ hadamardThreeBlock H p.1 p.2 := by
  rfl

/-- Membership characterization for `Matrix.hadamardThreeFinset`. -/
@[simp, grind =]
theorem mem_hadamardThreeFinset_iff {t : ℕ} (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ)
    {β : Finset (Fin (4 * t))} :
    β ∈ hadamardThreeFinset H ↔
      ∃ s : Fin 2, ∃ j : Fin (4 * t - 1), hadamardThreeBlock H s j = β := by
  simp [hadamardThreeFinset_def]

namespace IsNormalizedHadamard

/-- For `1 ≤ t` and normalized Hadamard `H`, every block `hadamardThreeBlock H s j` has size
`2 * t`. -/
theorem card_hadamardThreeBlock {t : ℕ} (ht : 1 ≤ t) {H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ}
    (hH : H.IsNormalizedHadamard) (s : Fin 2) (j : Fin (4 * t - 1)) :
    #(hadamardThreeBlock H s j) = 2 * t := by
  have hleft : #(hadamardThreeBlock H 0 j) = 2 * t := by
    let emb : Fin (4 * t - 1) ↪ Fin (4 * t) :=
      ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
    have hsplit : hadamardThreeBlock H 0 j =
        insert ⟨4 * t - 1, by omega⟩ ((hadamardCoreBlock Hᵀ j).map emb) := by
      ext r
      by_cases hr : r.val < 4 * t - 1
      · have hne : r ≠ ⟨4 * t - 1, by omega⟩ := fun h ↦ by
          have hval := congrArg Fin.val h; dsimp at hval; omega
        simp only [Finset.mem_insert, hne, false_or, Finset.mem_map]
        constructor
        · intro hr0
          exact ⟨⟨r.val, hr⟩, (mem_hadamardThreeBlock_core_zero H ⟨r.val, hr⟩ j).mp hr0, rfl⟩
        · rintro ⟨i, hi, hri⟩
          have hr_eq : r = ⟨i.val, by omega⟩ := hri.symm
          rw [hr_eq]
          exact (mem_hadamardThreeBlock_core_zero H i j).mpr hi
      · have hrlt := r.isLt
        have hreq : r = ⟨4 * t - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hreq]
        simp [ht]
    have hnot : (⟨4 * t - 1, by omega⟩ : Fin (4 * t)) ∉
        (hadamardCoreBlock Hᵀ j).map emb := by
      simp only [Finset.mem_map, not_exists, not_and]
      intro i _ h
      have hval : i.val = 4 * t - 1 := Fin.mk.inj h
      have := i.isLt; omega
    rw [hsplit, Finset.card_insert_of_notMem hnot, Finset.card_map,
      hH.transpose.card_hadamardCoreBlock (by omega) j]
    omega
  rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1) with rfl | rfl
  · exact hleft
  · rw [hadamardThreeBlock_one_eq_univ_sdiff]
    have hsub : hadamardThreeBlock H 0 j ⊆ Finset.univ := Finset.subset_univ _
    have hc := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_univ, Fintype.card_fin, hleft] at hc
    omega

/-- For `1 ≤ t` and normalized Hadamard `H`, `hadamardThreeBlock H` is injective on
`Fin 2 × Fin (4 * t - 1)`. -/
theorem injective_hadamardThreeBlock {t : ℕ} (ht : 1 ≤ t)
    {H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ} (hH : H.IsNormalizedHadamard) :
    Function.Injective fun p : Fin 2 × Fin (4 * t - 1) ↦ hadamardThreeBlock H p.1 p.2 := by
  rintro ⟨s₁, j₁⟩ ⟨s₂, j₂⟩ heq
  have hinj_zero : ∀ a b : Fin (4 * t - 1),
      hadamardThreeBlock H 0 a = hadamardThreeBlock H 0 b → a = b := by
    intro a b hab
    apply hH.transpose.injective_hadamardCoreBlock (by omega)
    ext i
    have hmem := congrArg
      (fun S : Finset (Fin (4 * t)) ↦ (⟨i.val, by omega⟩ : Fin (4 * t)) ∈ S) hab
    simpa only [mem_hadamardThreeBlock_core_zero] using eq_iff_iff.mp hmem
  dsimp only at heq
  rcases (by fin_cases s₁ <;> simp : s₁ = 0 ∨ s₁ = 1) with rfl | rfl <;>
    rcases (by fin_cases s₂ <;> simp : s₂ = 0 ∨ s₂ = 1) with rfl | rfl
  · congr 1; exact hinj_zero j₁ j₂ heq
  · have hm : (⟨4 * t - 1, by omega⟩ : Fin (4 * t)) ∈ hadamardThreeBlock H 1 j₂ := by
      rw [← heq]; exact (mem_hadamardThreeBlock_last_iff ht H 0 j₁).mpr rfl
    have := (mem_hadamardThreeBlock_last_iff ht H 1 j₂).mp hm
    contradiction
  · have hm : (⟨4 * t - 1, by omega⟩ : Fin (4 * t)) ∈ hadamardThreeBlock H 1 j₁ := by
      rw [heq]; exact (mem_hadamardThreeBlock_last_iff ht H 0 j₂).mpr rfl
    have := (mem_hadamardThreeBlock_last_iff ht H 1 j₁).mp hm
    contradiction
  · have hcomp := congrArg (fun S : Finset (Fin (4 * t)) ↦ Finset.univ \ S) heq
    simp only [hadamardThreeBlock_one_eq_univ_sdiff] at hcomp
    rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _),
      Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] at hcomp
    congr 1; exact hinj_zero j₁ j₂ hcomp

/-- For `1 ≤ t` and normalized Hadamard `H`, `hadamardThreeFinset H` has `8 * t - 2` blocks. -/
theorem card_hadamardThreeFinset {t : ℕ} (ht : 1 ≤ t)
    {H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ} (hH : H.IsNormalizedHadamard) :
    #(hadamardThreeFinset H) = 8 * t - 2 := by
  rw [hadamardThreeFinset_def,
    Finset.card_image_of_injective _ (hH.injective_hadamardThreeBlock ht), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  omega

private def hadamardThreePair {t : ℕ} (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ)
    (j : Fin (4 * t - 1)) : Finset ↥(hadamardThreeFinset H) :=
  { ⟨hadamardThreeBlock H 0 j, mem_hadamardThreeFinset_iff H |>.mpr ⟨0, j, rfl⟩⟩,
    ⟨hadamardThreeBlock H 1 j, mem_hadamardThreeFinset_iff H |>.mpr ⟨1, j, rfl⟩⟩ }

/-- Canonical complement `1`-resolution of `hadamardThreeFinset H` for `1 ≤ t`, pairing each
left block `(0, j)` with its complement `(1, j)`. -/
def hadamardThreeResolution {t : ℕ} (ht : 1 ≤ t)
    {H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ} (hH : H.IsNormalizedHadamard) :
    Finpartition (Finset.univ : Finset ↥(hadamardThreeFinset H)) :=
  Finpartition.ofExistsUnique
    ((Finset.univ : Finset (Fin (4 * t - 1))).image (hadamardThreePair H))
    (fun _ _ ↦ Finset.subset_univ _)
    (fun b _ ↦ by
      obtain ⟨s, j, hsj⟩ := (mem_hadamardThreeFinset_iff H).mp b.property
      refine ⟨hadamardThreePair H j,
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), ?_⟩, ?_⟩
      · rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1) with rfl | rfl
        · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext hsj.symm))
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Subtype.ext hsj.symm))
      · rintro C ⟨hC, hbC⟩
        obtain ⟨j', -, rfl⟩ := Finset.mem_image.mp hC
        have hjj' : j' = j := by
          simp only [hadamardThreePair, Finset.mem_insert, Finset.mem_singleton,
            Subtype.ext_iff] at hbC
          rcases hbC with hb0 | hb1
          · exact congrArg Prod.snd
              (@injective_hadamardThreeBlock t ht H hH (0, j') (s, j) (hb0.symm.trans hsj.symm))
          · exact congrArg Prod.snd
              (@injective_hadamardThreeBlock t ht H hH (1, j') (s, j) (hb1.symm.trans hsj.symm))
        subst hjj'; rfl)
    (fun hmem ↦ by
      obtain ⟨j, -, hE⟩ := Finset.mem_image.mp hmem
      have hm : (⟨hadamardThreeBlock H 0 j,
          (mem_hadamardThreeFinset_iff H).mpr ⟨0, j, rfl⟩⟩ : ↥(hadamardThreeFinset H)) ∈
          hadamardThreePair H j :=
        Finset.mem_insert_self _ _
      rw [hE] at hm
      exact Finset.notMem_empty _ hm)

/-- `hadamardThreeResolution` has `4 * t - 1` parallel classes. -/
theorem card_parts_hadamardThreeResolution {t : ℕ} (ht : 1 ≤ t)
    {H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ} (hH : H.IsNormalizedHadamard) :
    (hH.hadamardThreeResolution ht).parts.card = 4 * t - 1 := by
  rw [hadamardThreeResolution, Finpartition.ofExistsUnique_parts, Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ heq
    have hm : (⟨hadamardThreeBlock H 0 j₁,
        (mem_hadamardThreeFinset_iff H).mpr ⟨0, j₁, rfl⟩⟩ : ↥(hadamardThreeFinset H)) ∈
        hadamardThreePair H j₂ := by
      rw [← heq]
      exact Finset.mem_insert_self _ _
    simp only [hadamardThreePair, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hm
    rcases hm with h0 | h1
    · exact congrArg Prod.snd (@injective_hadamardThreeBlock t ht H hH (0, j₁) (0, j₂) h0)
    · exact congrArg Prod.snd (@injective_hadamardThreeBlock t ht H hH (0, j₁) (1, j₂) h1)

/-- For `1 ≤ t` and normalized Hadamard `H`, `hadamardThreeResolution` is a `1`-resolution of
`(Fin (4 * t), ↥(hadamardThreeFinset H))`. -/
theorem isAlphaResolution_hadamardThreeResolution {t : ℕ} (ht : 1 ≤ t)
    {H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ} (hH : H.IsNormalizedHadamard) :
    Configuration.IsAlphaResolution (Fin (4 * t)) (hH.hadamardThreeResolution ht) 1 := by
  rw [Configuration.isAlphaResolution_iff]
  intro C hC
  have hparts : (hH.hadamardThreeResolution ht).parts =
      (Finset.univ : Finset (Fin (4 * t - 1))).image (hadamardThreePair H) :=
    Finpartition.ofExistsUnique_parts _ _ _ _
  rw [hparts, Finset.mem_image] at hC
  obtain ⟨j, -, rfl⟩ := hC
  rw [Configuration.isResolutionClass_iff]
  refine ⟨⟨_, Finset.mem_insert_self _ _⟩, Nat.one_pos, fun r ↦ ?_⟩
  let b0 : ↥(hadamardThreeFinset H) :=
    ⟨hadamardThreeBlock H 0 j, (mem_hadamardThreeFinset_iff H).mpr ⟨0, j, rfl⟩⟩
  let b1 : ↥(hadamardThreeFinset H) :=
    ⟨hadamardThreeBlock H 1 j, (mem_hadamardThreeFinset_iff H).mpr ⟨1, j, rfl⟩⟩
  have hpart : ∀ l : hadamardThreePair H j, l.val = b0 ∨ l.val = b1 := fun l ↦ by
    simpa [hadamardThreePair, b0, b1] using l.property
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
  by_cases hr : r ∈ b0.val
  · refine ⟨⟨⟨b0, Finset.mem_insert_self _ _⟩, hr⟩, fun x ↦ ?_⟩
    rcases hpart x.val with hx | hx
    · exact Subtype.ext (Subtype.ext hx)
    · exfalso
      have hx1 : r ∈ b1.val := hx ▸ x.property
      simp only [b1, hadamardThreeBlock_one_eq_univ_sdiff, Finset.mem_sdiff] at hx1
      exact hx1.2 hr
  · have hr1 : r ∈ b1.val := by
      simp [b1, hadamardThreeBlock_one_eq_univ_sdiff, hr, b0]
    refine ⟨⟨⟨b1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, hr1⟩, fun x ↦ ?_⟩
    rcases hpart x.val with hx | hx
    · exact False.elim (hr (hx ▸ x.property))
    · exact Subtype.ext (Subtype.ext hx)

/-- For ALL `1 ≤ t` (including `t = 1`), `(Fin (4 * t), ↥(hadamardThreeFinset H))` is
resolvable. -/
theorem isResolvable_hadamardThreeFinset {t : ℕ} (ht : 1 ≤ t)
    {H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ} (hH : H.IsNormalizedHadamard) :
    Configuration.IsResolvable (Fin (4 * t)) ↥(hadamardThreeFinset H) := by
  rw [Configuration.isResolvable_iff, Configuration.isAlphaResolvable_iff]
  exact ⟨hH.hadamardThreeResolution ht, hH.isAlphaResolution_hadamardThreeResolution ht⟩

/-- For `1 ≤ t`, `(Fin (4 * t), ↥(hadamardThreeFinset H))` is `2 * t`-line-regular. -/
theorem isLineRegular_hadamardThreeFinset {t : ℕ} (ht : 1 ≤ t)
    {H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ} (hH : H.IsNormalizedHadamard) :
    Configuration.IsLineRegular (Fin (4 * t)) ↥(hadamardThreeFinset H) (2 * t) where
  finite_pointsOn _ := inferInstance
  pointCount_eq b := by
    obtain ⟨s, j, hsj⟩ := (mem_hadamardThreeFinset_iff H).mp b.property
    rw [Finset.pointCount_blockSubtype, ← hsj, hH.card_hadamardThreeBlock ht s j]

/-- For `1 ≤ t`, `(Fin (4 * t), ↥(hadamardThreeFinset H))` is `(4 * t - 1)`-point-regular. -/
theorem isPointRegular_hadamardThreeFinset {t : ℕ} (ht : 1 ≤ t)
    {H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ} (hH : H.IsNormalizedHadamard) :
    Configuration.IsPointRegular (Fin (4 * t)) ↥(hadamardThreeFinset H) (4 * t - 1) := by
  have hreg := (hH.isAlphaResolution_hadamardThreeResolution ht).isPointRegular
  rwa [hH.card_parts_hadamardThreeResolution ht, mul_one] at hreg

/-- For `1 ≤ t`, `(Fin (4 * t), ↥(hadamardThreeFinset H))` is `(4 * t - 1, 2 * t)`-tactical. -/
theorem isTactical_hadamardThreeFinset {t : ℕ} (ht : 1 ≤ t)
    {H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ} (hH : H.IsNormalizedHadamard) :
    Configuration.IsTactical (Fin (4 * t)) ↥(hadamardThreeFinset H) (4 * t - 1) (2 * t) :=
  { toIsPointRegular := hH.isPointRegular_hadamardThreeFinset ht
    toIsLineRegular := hH.isLineRegular_hadamardThreeFinset ht }

/-- For ALL `1 ≤ t` (including `t = 1`), `(Fin (4 * t), ↥(hadamardThreeFinset H))` is pairwise
balanced of index `2 * t - 1`. -/
theorem isPairwiseBalanced_hadamardThreeFinset {t : ℕ} (ht : 1 ≤ t)
    {H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ} (hH : H.IsNormalizedHadamard) :
    Configuration.IsPairwiseBalanced (Fin (4 * t)) ↥(hadamardThreeFinset H) (2 * t - 1) where
  finite_pairLines _ := inferInstance
  pairLineCount_eq {r₁ r₂} hne := by
    rw [Finset.pairLineCount_blockSubtype_eq_card_filter, hadamardThreeFinset_def,
      Finset.filter_image,
      Finset.card_image_of_injOn ((hH.injective_hadamardThreeBlock ht).injOn)]
    have hfilt : (Finset.univ.filter fun p : Fin 2 × Fin (4 * t - 1) ↦
        {r₁, r₂} ⊆ hadamardThreeBlock H p.1 p.2) =
        Finset.univ.filter fun p : Fin 2 × Fin (4 * t - 1) ↦
          r₁ ∈ hadamardThreeBlock H p.1 p.2 ∧ r₂ ∈ hadamardThreeBlock H p.1 p.2 := by
      ext p
      simp [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    rw [hfilt]
    by_cases h1 : r₁.val < 4 * t - 1
    · by_cases h2 : r₂.val < 4 * t - 1
      · let i₁ : Fin (4 * t - 1) := ⟨r₁.val, h1⟩
        let i₂ : Fin (4 * t - 1) := ⟨r₂.val, h2⟩
        have hi : i₁ ≠ i₂ := fun h ↦
          hne (Fin.ext (by simpa [i₁, i₂] using congrArg Fin.val h))
        have hgram := congrFun (congrFun (hH.hadamardCore_mul_transpose (by omega)) i₁) i₂
        rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hi,
          smul_zero, Matrix.of_apply, zero_sub] at hgram
        have hsum_int :
            2 * ((#(Finset.univ.filter fun p : Fin 2 × Fin (4 * t - 1) ↦
                r₁ ∈ hadamardThreeBlock H p.1 p.2 ∧
                  r₂ ∈ hadamardThreeBlock H p.1 p.2) : ℕ) : ℤ) =
              ∑ j : Fin (4 * t - 1), (1 + hadamardCore H i₁ j * hadamardCore H i₂ j) := by
          rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type, Fin.sum_univ_two,
            ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only
          have hm0₁ : r₁ ∈ hadamardThreeBlock H 0 j ↔ hadamardCore H i₁ j = 1 := by
            simpa [i₁, mem_hadamardCoreBlock_iff_hadamardCore] using
              mem_hadamardThreeBlock_core_zero H i₁ j
          have hm0₂ : r₂ ∈ hadamardThreeBlock H 0 j ↔ hadamardCore H i₂ j = 1 := by
            simpa [i₂, mem_hadamardCoreBlock_iff_hadamardCore] using
              mem_hadamardThreeBlock_core_zero H i₂ j
          have hm1₁ : r₁ ∈ hadamardThreeBlock H 1 j ↔ hadamardCore H i₁ j ≠ 1 := by
            simpa [i₁] using mem_hadamardThreeBlock_core_one H i₁ j
          have hm1₂ : r₂ ∈ hadamardThreeBlock H 1 j ↔ hadamardCore H i₂ j ≠ 1 := by
            simpa [i₂] using mem_hadamardThreeBlock_core_one H i₂ j
          simp only [hm0₁, hm0₂, hm1₁, hm1₂]
          rcases hH.hadamardCore_entry_pm i₁ j with ha | ha <;>
            rcases hH.hadamardCore_entry_pm i₂ j with hb | hb <;>
            · rw [hadamardCore_apply] at ha hb; simp [ha, hb]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] at hsum_int
        have hgram' : ∑ j : Fin (4 * t - 1), hadamardCore H i₁ j * hadamardCore H i₂ j = -1 := by
          simpa [Matrix.transpose_apply] using hgram
        rw [hgram'] at hsum_int
        omega
      · have hr₂lt := r₂.isLt
        have hr₂ : r₂ = ⟨4 * t - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hbij :
            #(Finset.univ.filter fun p : Fin 2 × Fin (4 * t - 1) ↦
                r₁ ∈ hadamardThreeBlock H p.1 p.2 ∧
                  r₂ ∈ hadamardThreeBlock H p.1 p.2) =
              #(hadamardCoreBlock H ⟨r₁.val, h1⟩) := by
          refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
          · intro p hp
            rw [Finset.mem_filter] at hp
            have hlast : r₂ ∈ hadamardThreeBlock H p.1 p.2 := hp.2.2
            rw [hr₂] at hlast
            have hp0 : p.1 = 0 := (mem_hadamardThreeBlock_last_iff ht H p.1 p.2).mp hlast
            have hmem := hp.2.1
            rw [hp0] at hmem
            have hr₁eq : r₁ = ⟨(⟨r₁.val, h1⟩ : Fin (4 * t - 1)).val, by omega⟩ := Fin.ext rfl
            rw [hr₁eq, mem_hadamardThreeBlock_core_zero] at hmem
            simpa [mem_hadamardCoreBlock_iff] using hmem
          · intro p₁ hp₁ p₂ hp₂ heq
            rw [Finset.mem_filter] at hp₁ hp₂
            have h1last := hp₁.2.2; rw [hr₂] at h1last
            have h2last := hp₂.2.2; rw [hr₂] at h2last
            have hp10 := (mem_hadamardThreeBlock_last_iff ht H p₁.1 p₁.2).mp h1last
            have hp20 := (mem_hadamardThreeBlock_last_iff ht H p₂.1 p₂.2).mp h2last
            exact Prod.ext (hp10.trans hp20.symm) heq
          · intro j hj
            refine ⟨(0, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
            · have hr₁eq : r₁ = ⟨(⟨r₁.val, h1⟩ : Fin (4 * t - 1)).val, by omega⟩ := Fin.ext rfl
              rw [hr₁eq, mem_hadamardThreeBlock_core_zero]
              simpa [mem_hadamardCoreBlock_iff] using hj
            · rw [hr₂]
              exact (mem_hadamardThreeBlock_last_iff ht H 0 j).mpr rfl
        rw [hbij, hH.card_hadamardCoreBlock (by omega) ⟨r₁.val, h1⟩]
    · have hr₁lt := r₁.isLt
      have hr₁ : r₁ = ⟨4 * t - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have h2 : r₂.val < 4 * t - 1 := by
        by_contra hge
        have hr₂lt := r₂.isLt
        exact hne (Fin.ext (by omega))
      have hbij :
          #(Finset.univ.filter fun p : Fin 2 × Fin (4 * t - 1) ↦
              r₁ ∈ hadamardThreeBlock H p.1 p.2 ∧
                r₂ ∈ hadamardThreeBlock H p.1 p.2) =
            #(hadamardCoreBlock H ⟨r₂.val, h2⟩) := by
        refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
        · intro p hp
          rw [Finset.mem_filter] at hp
          have hlast := hp.2.1; rw [hr₁] at hlast
          have hp0 : p.1 = 0 := (mem_hadamardThreeBlock_last_iff ht H p.1 p.2).mp hlast
          have hmem := hp.2.2
          rw [hp0] at hmem
          have hr₂eq : r₂ = ⟨(⟨r₂.val, h2⟩ : Fin (4 * t - 1)).val, by omega⟩ := Fin.ext rfl
          rw [hr₂eq, mem_hadamardThreeBlock_core_zero] at hmem
          simpa [mem_hadamardCoreBlock_iff] using hmem
        · intro p₁ hp₁ p₂ hp₂ heq
          rw [Finset.mem_filter] at hp₁ hp₂
          have h1last := hp₁.2.1; rw [hr₁] at h1last
          have h2last := hp₂.2.1; rw [hr₁] at h2last
          have hp10 := (mem_hadamardThreeBlock_last_iff ht H p₁.1 p₁.2).mp h1last
          have hp20 := (mem_hadamardThreeBlock_last_iff ht H p₂.1 p₂.2).mp h2last
          exact Prod.ext (hp10.trans hp20.symm) heq
        · intro j hj
          refine ⟨(0, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
          · rw [hr₁]
            exact (mem_hadamardThreeBlock_last_iff ht H 0 j).mpr rfl
          · have hr₂eq : r₂ = ⟨(⟨r₂.val, h2⟩ : Fin (4 * t - 1)).val, by omega⟩ := Fin.ext rfl
            rw [hr₂eq, mem_hadamardThreeBlock_core_zero]
            simpa [mem_hadamardCoreBlock_iff] using hj
      rw [hbij, hH.card_hadamardCoreBlock (by omega) ⟨r₂.val, h2⟩]

/-- For ALL `1 ≤ t` (including `t = 1`), `(Fin (4 * t), ↥(hadamardThreeFinset H))` is a
`(2 * t, 2 * t - 1)`-block design. -/
theorem isBlockDesign_hadamardThreeFinset {t : ℕ} (ht : 1 ≤ t)
    {H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ} (hH : H.IsNormalizedHadamard) :
    Configuration.IsBlockDesign (Fin (4 * t)) ↥(hadamardThreeFinset H) (2 * t) (2 * t - 1) :=
  { toIsLineRegular := hH.isLineRegular_hadamardThreeFinset ht
    toIsPairwiseBalanced := hH.isPairwiseBalanced_hadamardThreeFinset ht }

/-- For ALL `1 ≤ t` (including `t = 1`), `hadamardThreeFinset H` is a `(4 * t, 2 * t, 2 * t - 1)`
BIBD. -/
theorem isBIBD_hadamardThreeFinset {t : ℕ} (ht : 1 ≤ t)
    {H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ} (hH : H.IsNormalizedHadamard) :
    (hadamardThreeFinset H).IsBIBD (4 * t) (2 * t) (2 * t - 1) :=
  Finset.isBIBD_iff_configurationIsBlockDesign.mpr
    ⟨Fintype.card_fin _, by omega, hH.isBlockDesign_hadamardThreeFinset ht⟩

/-- Gram identity for the `4t × (8t - 2)` Hadamard `3`-design incidence matrix (`1 ≤ t`):
`N * Nᵀ = 2t • 1 + (2t - 1) • J`. -/
theorem hadamardThreeIncidence_mul_transpose {t : ℕ} (ht : 1 ≤ t)
    {H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ} (hH : H.IsNormalizedHadamard) :
    hadamardThreeIncidence H * (hadamardThreeIncidence H)ᵀ =
      (2 * t : ℤ) • (1 : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ) +
        (2 * t - 1 : ℤ) • Matrix.of fun _ _ ↦ 1 := by
  let _ := hH.isBlockDesign_hadamardThreeFinset ht
  let _ := hH.isPointRegular_hadamardThreeFinset ht
  let f : Fin 2 × Fin (4 * t - 1) → ↥(hadamardThreeFinset H) :=
    fun p ↦ ⟨hadamardThreeBlock H p.1 p.2, (mem_hadamardThreeFinset_iff H).mpr ⟨p.1, p.2, rfl⟩⟩
  have hf_bij : Function.Bijective f :=
    ⟨fun p₁ p₂ h ↦ hH.injective_hadamardThreeBlock ht (congrArg Subtype.val h),
     fun b ↦ by
       obtain ⟨s, j, hsj⟩ := (mem_hadamardThreeFinset_iff H).mp b.property
       exact ⟨(s, j), Subtype.ext hsj⟩⟩
  let bEquiv : Fin (8 * t - 2) ≃ ↥(hadamardThreeFinset H) :=
    (hadamardThreeColEquiv t).symm.trans (Equiv.ofBijective f hf_bij)
  have hinc : ∀ r c,
      hadamardThreeIncidence H r c =
        Configuration.incidenceMatrix ℤ (Fin (4 * t)) ↥(hadamardThreeFinset H) r (bEquiv c) := by
    intro r c
    obtain ⟨p, rfl⟩ := (hadamardThreeColEquiv t).surjective c
    have hb : (bEquiv (hadamardThreeColEquiv t p)).val = hadamardThreeBlock H p.1 p.2 := by
      simp [bEquiv, f]
    rcases hadamardThreeIncidence_mem_zero_one H r (hadamardThreeColEquiv t p) with h0 | h1
    · rw [h0, eq_comm, Configuration.incidenceMatrix_apply_eq_zero_iff]
      rw [Finset.mem_blockSubtype_iff, hb,
        mem_hadamardThreeBlock_iff_hadamardThreeIncidence_eq_one]
      rw [h0]
      decide
    · rw [h1, eq_comm, Configuration.incidenceMatrix_apply_eq_one_iff]
      rw [Finset.mem_blockSubtype_iff, hb,
        mem_hadamardThreeBlock_iff_hadamardThreeIncidence_eq_one]
      exact h1
  ext r₁ r₂
  rw [Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply, hinc]
  rw [Equiv.sum_comp bEquiv (fun b ↦
      Configuration.incidenceMatrix ℤ (Fin (4 * t)) ↥(hadamardThreeFinset H) r₁ b *
        Configuration.incidenceMatrix ℤ (Fin (4 * t)) ↥(hadamardThreeFinset H) r₂ b)]
  have hmul : (Configuration.incidenceMatrix ℤ (Fin (4 * t)) ↥(hadamardThreeFinset H) *
      (Configuration.incidenceMatrix ℤ (Fin (4 * t)) ↥(hadamardThreeFinset H))ᵀ) r₁ r₂ =
      ∑ b : ↥(hadamardThreeFinset H),
        Configuration.incidenceMatrix ℤ (Fin (4 * t)) ↥(hadamardThreeFinset H) r₁ b *
          Configuration.incidenceMatrix ℤ (Fin (4 * t)) ↥(hadamardThreeFinset H) r₂ b := by
    simp [Matrix.mul_apply]
  rw [← hmul, Configuration.incidenceMatrix_mul_transpose_apply_ite]
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.of_apply]
  by_cases hr : r₁ = r₂
  · subst hr
    simp only [↓reduceIte, Configuration.IsPointRegular.lineCount_eq (L := ↥(hadamardThreeFinset H))
      (r := 4 * t - 1) r₁, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    omega
  · simp only [hr, ↓reduceIte, Configuration.IsPairwiseBalanced.pairLineCount_eq
      (P := Fin (4 * t)) (L := ↥(hadamardThreeFinset H)) (m := 2 * t - 1) hr,
      Matrix.one_apply_ne hr, smul_eq_mul, mul_one]
    omega

end IsNormalizedHadamard

end HadamardThreeDesign

end Matrix

/-! ### 3. Complement Resolutions and `hadamardExtend`–`hadamardThreeFinset` Bridge -/

namespace Finset

section HadamardExtendResolution

variable {V : Type*} [Fintype V] [DecidableEq V]

private def extendPair (B : Finset (Finset V)) (β : ↥B) : Finset ↥(B.hadamardExtend) :=
  { ⟨insert none (β.val.map Function.Embedding.some), mem_hadamardExtend_insert_none.mpr
      β.property⟩,
    ⟨(univ \ β.val).map Function.Embedding.some, mem_hadamardExtend_sdiff_map.mpr β.property⟩ }

private lemma extendPair_injective (B : Finset (Finset V)) :
    Function.Injective (extendPair B) := by
  intro β₁ β₂ heq
  have hm : (⟨insert none (β₁.val.map Function.Embedding.some),
      mem_hadamardExtend_insert_none.mpr β₁.property⟩ : ↥(B.hadamardExtend)) ∈ extendPair B β₂ := by
    rw [← heq]
    exact mem_insert_self _ _
  simp only [extendPair, mem_insert, mem_singleton, Subtype.ext_iff] at hm
  rcases hm with h1 | h2
  · have her := congrArg (·.erase none) h1
    have hn₁ : none ∉ β₁.val.map Function.Embedding.some := by simp
    have hn₂ : none ∉ β₂.val.map Function.Embedding.some := by simp
    rw [erase_insert hn₁, erase_insert hn₂] at her
    exact Subtype.ext (map_injective Function.Embedding.some her)
  · exfalso
    have hnone : none ∈ insert none (β₁.val.map Function.Embedding.some) := mem_insert_self _ _
    rw [h2] at hnone
    simp at hnone

/-- Canonical complement `1`-resolution of `B.hadamardExtend` for any block family `B`, pairing
`insert none (β.map some)` with `(univ \ β).map some` for each `β ∈ B`. -/
def hadamardExtendResolution (B : Finset (Finset V)) :
    Finpartition (univ : Finset ↥(B.hadamardExtend)) :=
  Finpartition.ofExistsUnique
    ((univ : Finset ↥B).image (extendPair B))
    (fun _ _ ↦ subset_univ _)
    (fun γ _ ↦ by
      rcases mem_hadamardExtend_iff.mp γ.property with ⟨β, hβ, hγ⟩ | ⟨β, hβ, hγ⟩
      · refine ⟨extendPair B ⟨β, hβ⟩,
          ⟨mem_image_of_mem _ (mem_univ _), mem_insert.mpr (Or.inl (Subtype.ext hγ.symm))⟩, ?_⟩
        rintro C ⟨hC, hγC⟩
        obtain ⟨β', -, rfl⟩ := mem_image.mp hC
        simp only [extendPair, mem_insert, mem_singleton, Subtype.ext_iff] at hγC
        rcases hγC with h1 | h2
        · have heq := h1.symm.trans hγ.symm
          have her := congrArg (·.erase none) heq
          have hn₁ : none ∉ β'.val.map Function.Embedding.some := by simp
          have hn₂ : none ∉ β.map Function.Embedding.some := by simp
          rw [erase_insert hn₁, erase_insert hn₂] at her
          have hsub : β'.val = β := map_injective Function.Embedding.some her
          have : β' = ⟨β, hβ⟩ := Subtype.ext hsub
          subst this; rfl
        · exfalso
          have hnone : none ∈ insert none (β.map Function.Embedding.some) := mem_insert_self _ _
          rw [hγ, h2] at hnone
          simp at hnone
      · refine ⟨extendPair B ⟨β, hβ⟩,
          ⟨mem_image_of_mem _ (mem_univ _),
            mem_insert_of_mem (mem_singleton.mpr (Subtype.ext hγ.symm))⟩, ?_⟩
        rintro C ⟨hC, hγC⟩
        obtain ⟨β', -, rfl⟩ := mem_image.mp hC
        simp only [extendPair, mem_insert, mem_singleton, Subtype.ext_iff] at hγC
        rcases hγC with h1 | h2
        · exfalso
          have hnone : none ∈ insert none (β'.val.map Function.Embedding.some) :=
            mem_insert_self _ _
          rw [← h1, ← hγ] at hnone
          simp at hnone
        · have heq := map_injective Function.Embedding.some (h2.symm.trans hγ.symm)
          have hcomp := congrArg (fun s : Finset V ↦ univ \ s) heq
          rw [sdiff_sdiff_eq_self (subset_univ _), sdiff_sdiff_eq_self (subset_univ _)] at hcomp
          have : β' = ⟨β, hβ⟩ := Subtype.ext hcomp
          subst this; rfl)
    (fun hmem ↦ by
      obtain ⟨β, -, hE⟩ := mem_image.mp hmem
      have hm : (⟨insert none (β.val.map Function.Embedding.some),
          mem_hadamardExtend_insert_none.mpr β.property⟩ : ↥(B.hadamardExtend)) ∈ extendPair B β :=
        mem_insert_self _ _
      rw [hE] at hm
      exact notMem_empty _ hm)

/-- `hadamardExtendResolution B` has `#B` parallel classes. -/
theorem card_parts_hadamardExtendResolution (B : Finset (Finset V)) :
    (hadamardExtendResolution B).parts.card = #B := by
  rw [hadamardExtendResolution, Finpartition.ofExistsUnique_parts,
    card_image_of_injective _ (extendPair_injective B), card_univ, Fintype.card_coe]

/-- `hadamardExtendResolution B` is a `1`-resolution of `(Option V, ↥(B.hadamardExtend))`. -/
theorem isAlphaResolution_hadamardExtendResolution (B : Finset (Finset V)) :
    Configuration.IsAlphaResolution (Option V) (hadamardExtendResolution B) 1 := by
  rw [Configuration.isAlphaResolution_iff]
  intro C hC
  have hparts : (hadamardExtendResolution B).parts = (univ : Finset ↥B).image (extendPair B) :=
    Finpartition.ofExistsUnique_parts _ _ _ _
  rw [hparts, mem_image] at hC
  obtain ⟨β, -, rfl⟩ := hC
  rw [Configuration.isResolutionClass_iff]
  refine ⟨⟨_, mem_insert_self _ _⟩, Nat.one_pos, fun p ↦ ?_⟩
  let b0 : ↥(B.hadamardExtend) :=
    ⟨insert none (β.val.map Function.Embedding.some), mem_hadamardExtend_insert_none.mpr β.property⟩
  let b1 : ↥(B.hadamardExtend) :=
    ⟨(univ \ β.val).map Function.Embedding.some, mem_hadamardExtend_sdiff_map.mpr β.property⟩
  have hpart : ∀ l : extendPair B β, l.val = b0 ∨ l.val = b1 := fun l ↦ by
    simpa [extendPair, b0, b1] using l.property
  have hcompl : p ∈ b1.val ↔ p ∉ b0.val := by rcases p with _ | x <;> simp [b0, b1]
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
  by_cases hp : p ∈ b0.val
  · refine ⟨⟨⟨b0, mem_insert_self _ _⟩, hp⟩, fun x ↦ ?_⟩
    rcases hpart x.val with hx | hx
    · exact Subtype.ext (Subtype.ext hx)
    · exact False.elim ((hcompl.mp (hx ▸ x.property)) hp)
  · refine ⟨⟨⟨b1, mem_insert_of_mem (mem_singleton_self _)⟩, hcompl.mpr hp⟩, fun x ↦ ?_⟩
    rcases hpart x.val with hx | hx
    · exact False.elim (hp (hx ▸ x.property))
    · exact Subtype.ext (Subtype.ext hx)

/-- The Hadamard extension `(Option V, ↥(B.hadamardExtend))` of `B` is resolvable. -/
theorem isResolvable_hadamardExtend (B : Finset (Finset V)) :
    Configuration.IsResolvable (Option V) ↥(B.hadamardExtend) := by
  rw [Configuration.isResolvable_iff, Configuration.isAlphaResolvable_iff]
  exact ⟨hadamardExtendResolution B, isAlphaResolution_hadamardExtendResolution B⟩

/-- For `2 ≤ t`, the Hadamard extension of a symmetric `(4t - 1, 2t - 1, t - 1)`-BIBD yields a
`Configuration.IsBlockDesign (Option V) ↥(B.hadamardExtend) (2 * t) (2 * t - 1)`. -/
theorem IsSymmetricBIBD.isBlockDesign_hadamardExtend {t : ℕ} {B : Finset (Finset V)}
    (hB : B.IsSymmetricBIBD (4 * t - 1) (2 * t - 1) (t - 1)) (ht : 2 ≤ t) :
    Configuration.IsBlockDesign (Option V) ↥(B.hadamardExtend) (2 * t) (2 * t - 1) :=
  (IsTDesign.isBIBD_hadamardThree
    (IsSymmetricBIBD.isTDesign_hadamardExtend hB ht) ht).configurationIsBlockDesign

/-- For `2 ≤ t`, `(Option V, ↥(B.hadamardExtend))` is `(4 * t - 1)`-point-regular. -/
theorem IsSymmetricBIBD.isPointRegular_hadamardExtend {t : ℕ} {B : Finset (Finset V)}
    (hB : B.IsSymmetricBIBD (4 * t - 1) (2 * t - 1) (t - 1)) :
    Configuration.IsPointRegular (Option V) ↥(B.hadamardExtend) (4 * t - 1) := by
  have hreg := (isAlphaResolution_hadamardExtendResolution B).isPointRegular
  rwa [card_parts_hadamardExtendResolution B, hB.2, mul_one] at hreg

/-- For `2 ≤ t`, `(Option V, ↥(B.hadamardExtend))` is `(4 * t - 1, 2 * t)`-tactical. -/
theorem IsSymmetricBIBD.isTactical_hadamardExtend {t : ℕ} {B : Finset (Finset V)}
    (hB : B.IsSymmetricBIBD (4 * t - 1) (2 * t - 1) (t - 1)) (ht : 2 ≤ t) :
    Configuration.IsTactical (Option V) ↥(B.hadamardExtend) (4 * t - 1) (2 * t) :=
  { toIsPointRegular := IsSymmetricBIBD.isPointRegular_hadamardExtend hB
    toIsLineRegular := (IsSymmetricBIBD.isBlockDesign_hadamardExtend hB ht).toIsLineRegular }

end HadamardExtendResolution

section ArbitraryHadamardThreeResolution

variable {V : Type*} [Fintype V]

/-- Every `3`-`(4t, 2t, t - 1)`-design (`2 ≤ t`) is a `(2 * t, 2 * t - 1)`-block design. -/
theorem IsTDesign.isBlockDesign_hadamardThree {t : ℕ} {E : Finset (Finset V)}
    (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) (ht : 2 ≤ t) :
    Configuration.IsBlockDesign V ↥E (2 * t) (2 * t - 1) :=
  (IsTDesign.isBIBD_hadamardThree hE ht).configurationIsBlockDesign

/-- Every `3`-`(4t, 2t, t - 1)`-design (`2 ≤ t`) is `(4 * t - 1, 2 * t)`-tactical. -/
theorem IsTDesign.isTactical_hadamardThree {t : ℕ} {E : Finset (Finset V)}
    (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) (ht : 2 ≤ t) :
    Configuration.IsTactical V ↥E (4 * t - 1) (2 * t) := by
  classical
  have := IsTDesign.isBlockDesign_hadamardThree hE ht
  refine { toIsPointRegular := ⟨fun _ ↦ inferInstance, fun p ↦ ?_⟩
           toIsLineRegular := inferInstance }
  rw [lineCount_blockSubtype_eq_card_filter]
  exact IsTDesign.card_filter_mem_hadamardThree hE ht p

variable [DecidableEq V]

private def complPair {t : ℕ} {E : Finset (Finset V)}
    (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) (ht : 2 ≤ t) (β : ↥E) : Finset ↥E :=
  { β, ⟨univ \ β.val, IsTDesign.sdiff_mem_of_mem_hadamardThree hE ht β.property⟩ }

private lemma complPair_sdiff {t : ℕ} {E : Finset (Finset V)}
    (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) (ht : 2 ≤ t) (β : ↥E) :
    complPair hE ht ⟨univ \ β.val, IsTDesign.sdiff_mem_of_mem_hadamardThree hE ht β.property⟩ =
      complPair hE ht β := by
  ext γ; simp [complPair, sdiff_sdiff_eq_self (subset_univ β.val), or_comm]

/-- Canonical complement `1`-resolution of any `3`-`(4t, 2t, t - 1)`-design `E` (`2 ≤ t`). -/
def IsTDesign.hadamardThreeResolution {t : ℕ} {E : Finset (Finset V)}
    (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) (ht : 2 ≤ t) :
    Finpartition (univ : Finset ↥E) :=
  Finpartition.ofExistsUnique
    ((univ : Finset ↥E).image (complPair hE ht))
    (fun _ _ ↦ subset_univ _)
    (fun β _ ↦ by
      refine ⟨complPair hE ht β, ⟨mem_image_of_mem _ (mem_univ β), mem_insert_self _ _⟩, ?_⟩
      rintro C ⟨hC, hβC⟩
      obtain ⟨γ, -, rfl⟩ := mem_image.mp hC
      simp only [complPair, mem_insert, mem_singleton, Subtype.ext_iff] at hβC
      rcases hβC with h1 | h2
      · have : β = γ := Subtype.ext h1; subst this; rfl
      · have : β = ⟨univ \ γ.val, IsTDesign.sdiff_mem_of_mem_hadamardThree hE ht γ.property⟩ :=
          Subtype.ext h2
        rw [this, complPair_sdiff])
    (fun hmem ↦ by
      obtain ⟨β, -, hEmp⟩ := mem_image.mp hmem
      have hm : β ∈ complPair hE ht β := mem_insert_self _ _
      rw [hEmp] at hm; exact notMem_empty _ hm)

/-- `IsTDesign.hadamardThreeResolution` is a `1`-resolution of `(V, ↥E)`. -/
theorem IsTDesign.isAlphaResolution_hadamardThreeResolution {t : ℕ} {E : Finset (Finset V)}
    (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) (ht : 2 ≤ t) :
    Configuration.IsAlphaResolution V (IsTDesign.hadamardThreeResolution hE ht) 1 := by
  rw [Configuration.isAlphaResolution_iff]
  intro C hC
  have hparts : (IsTDesign.hadamardThreeResolution hE ht).parts =
      (univ : Finset ↥E).image (complPair hE ht) := Finpartition.ofExistsUnique_parts _ _ _ _
  rw [hparts, mem_image] at hC
  obtain ⟨β, -, rfl⟩ := hC
  rw [Configuration.isResolutionClass_iff]
  refine ⟨⟨_, mem_insert_self _ _⟩, Nat.one_pos, fun p ↦ ?_⟩
  let b1 : ↥E := ⟨univ \ β.val, IsTDesign.sdiff_mem_of_mem_hadamardThree hE ht β.property⟩
  have hpart : ∀ l : complPair hE ht β, l.val = β ∨ l.val = b1 := fun l ↦ by
    simpa [complPair, b1] using l.property
  have hcompl : p ∈ b1.val ↔ p ∉ β.val := by simp [b1]
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
  by_cases hp : p ∈ β.val
  · refine ⟨⟨⟨β, mem_insert_self _ _⟩, hp⟩, fun x ↦ ?_⟩
    rcases hpart x.val with hx | hx
    · exact Subtype.ext (Subtype.ext hx)
    · exact False.elim ((hcompl.mp (hx ▸ x.property)) hp)
  · refine ⟨⟨⟨b1, mem_insert_of_mem (mem_singleton_self _)⟩, hcompl.mpr hp⟩, fun x ↦ ?_⟩
    rcases hpart x.val with hx | hx
    · exact False.elim (hp (hx ▸ x.property))
    · exact Subtype.ext (Subtype.ext hx)

/-- `IsTDesign.hadamardThreeResolution` has `4 * t - 1` parallel classes. -/
theorem IsTDesign.card_parts_hadamardThreeResolution {t : ℕ} {E : Finset (Finset V)}
    (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) (ht : 2 ≤ t) :
    (IsTDesign.hadamardThreeResolution hE ht).parts.card = 4 * t - 1 := by
  have hp : Nonempty V := Fintype.card_pos_iff.mp (by rw [hE.1]; omega)
  obtain ⟨p⟩ := hp
  have hreg := (IsTDesign.isAlphaResolution_hadamardThreeResolution hE ht).isPointRegular
  have htac := IsTDesign.isTactical_hadamardThree hE ht
  have h1 := Configuration.IsPointRegular.lineCount_eq (P := V) (L := ↥E)
    (r := (IsTDesign.hadamardThreeResolution hE ht).parts.card * 1) p
  have h2 := Configuration.IsPointRegular.lineCount_eq (P := V) (L := ↥E) (r := 4 * t - 1) p
  omega

/-- Every `3`-`(4t, 2t, t - 1)`-design (`2 ≤ t`) is resolvable as a configuration `(V, ↥E)`. -/
theorem IsTDesign.isResolvable_hadamardThree {t : ℕ} {E : Finset (Finset V)}
    (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) (ht : 2 ≤ t) :
    Configuration.IsResolvable V ↥E := by
  rw [Configuration.isResolvable_iff, Configuration.isAlphaResolvable_iff]
  exact ⟨IsTDesign.hadamardThreeResolution hE ht,
    IsTDesign.isAlphaResolution_hadamardThreeResolution hE ht⟩

end ArbitraryHadamardThreeResolution

section ConfigurationIsoHelper

/-- Construct `Configuration.Iso V₁ ↥B₁ V₂ ↥B₂` from a point equivalence sending `B₁` to
`B₂`. -/
@[expose] def configurationIsoOfPointEquiv {V₁ V₂ : Type*} {B₁ : Finset (Finset V₁)}
    {B₂ : Finset (Finset V₂)} (e : V₁ ≃ V₂)
    (hmem : ∀ β : Finset V₁, β ∈ B₁ ↔ β.map e.toEmbedding ∈ B₂) :
    Configuration.Iso V₁ ↥B₁ V₂ ↥B₂ where
  pointEquiv := e
  lineEquiv :=
    { toFun := fun β ↦ ⟨β.val.map e.toEmbedding, (hmem β.val).mp β.property⟩
      invFun := fun γ ↦ ⟨γ.val.map e.symm.toEmbedding, (hmem _).mpr (by
        have heq : (γ.val.map e.symm.toEmbedding).map e.toEmbedding = γ.val := by ext x; simp
        rw [heq]; exact γ.property)⟩
      left_inv := fun β ↦ Subtype.ext (by ext x; simp)
      right_inv := fun γ ↦ Subtype.ext (by ext x; simp) }
  mem_iff' := by simp

/-- The point equivalence of `Finset.configurationIsoOfPointEquiv` is `e`. -/
@[simp, grind =]
theorem configurationIsoOfPointEquiv_pointEquiv {V₁ V₂ : Type*} {B₁ : Finset (Finset V₁)}
    {B₂ : Finset (Finset V₂)} (e : V₁ ≃ V₂)
    (hmem : ∀ β : Finset V₁, β ∈ B₁ ↔ β.map e.toEmbedding ∈ B₂) :
    (configurationIsoOfPointEquiv e hmem).pointEquiv = e := by rfl

end ConfigurationIsoHelper

end Finset

namespace Matrix

section HadamardExtendBridge

/-- Canonical point bijection `Option (Fin (4 * t - 1)) ≃ Fin (4 * t)` (`1 ≤ t`), mapping `none`
to `4t - 1` and `some i` to `i`. -/
@[expose] def hadamardOptionEquiv (t : ℕ) (ht : 1 ≤ t) :
    Option (Fin (4 * t - 1)) ≃ Fin (4 * t) where
  toFun
    | none => ⟨4 * t - 1, by omega⟩
    | some i => ⟨i.val, by omega⟩
  invFun r := if hr : r.val < 4 * t - 1 then some ⟨r.val, hr⟩ else none
  left_inv x := by
    rcases x with _ | i
    · simp
    · simp [i.isLt]
  right_inv r := by
    by_cases hr : r.val < 4 * t - 1
    · simp [hr]
    · simp only [hr, ↓reduceDIte]; have := r.isLt; ext; dsimp; omega

/-- Evaluation of `Matrix.hadamardOptionEquiv` at `none`. -/
@[simp, grind =]
theorem hadamardOptionEquiv_none (t : ℕ) (ht : 1 ≤ t) :
    hadamardOptionEquiv t ht none = ⟨4 * t - 1, by omega⟩ := by rfl

/-- Evaluation of `Matrix.hadamardOptionEquiv` at `some i`. -/
@[simp, grind =]
theorem hadamardOptionEquiv_some (t : ℕ) (ht : 1 ≤ t) (i : Fin (4 * t - 1)) :
    hadamardOptionEquiv t ht (some i) = ⟨i.val, by omega⟩ := by rfl

/-- Under `Matrix.hadamardOptionEquiv t ht`, `(hadamardDesignFinset Hᵀ).hadamardExtend` maps
identically onto `hadamardThreeFinset H` for all `1 ≤ t`. -/
theorem map_hadamardExtend_hadamardDesignFinset_eq_hadamardThreeFinset {t : ℕ} (ht : 1 ≤ t)
    (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ) :
    ((hadamardDesignFinset Hᵀ).hadamardExtend).map
        (Finset.mapEmbedding (hadamardOptionEquiv t ht).toEmbedding).toEmbedding =
      hadamardThreeFinset H := by
  let e := hadamardOptionEquiv t ht
  have himg0 : ∀ j : Fin (4 * t - 1),
      (insert none ((hadamardCoreBlock Hᵀ j).map Function.Embedding.some)).map e.toEmbedding =
        hadamardThreeBlock H 0 j := fun j ↦ by
    ext r
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_insert,
      Function.Embedding.some_apply]
    constructor
    · rintro ⟨x, rfl | ⟨i, hi, rfl⟩, rfl⟩
      · exact (mem_hadamardThreeBlock_last_iff ht H 0 j).mpr rfl
      · exact (mem_hadamardThreeBlock_core_zero H i j).mpr hi
    · intro hr
      by_cases hlt : r.val < 4 * t - 1
      · refine ⟨some ⟨r.val, hlt⟩, Or.inr ⟨⟨r.val, hlt⟩, ?_, rfl⟩, ?_⟩
        · have hreq : r = ⟨(⟨r.val, hlt⟩ : Fin (4 * t - 1)).val, by omega⟩ := Fin.ext rfl
          rw [hreq, mem_hadamardThreeBlock_core_zero] at hr; exact hr
        · ext; rfl
      · have hrlt := r.isLt
        have hreq : r = ⟨4 * t - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        exact ⟨none, Or.inl rfl, by simpa [e] using hreq.symm⟩
  have himg1 : ∀ j : Fin (4 * t - 1),
      ((Finset.univ \ hadamardCoreBlock Hᵀ j).map Function.Embedding.some).map e.toEmbedding =
        hadamardThreeBlock H 1 j := fun j ↦ by
    have hcomp : ((Finset.univ \ hadamardCoreBlock Hᵀ j).map Function.Embedding.some).map
        e.toEmbedding =
        Finset.univ \
          (insert none ((hadamardCoreBlock Hᵀ j).map Function.Embedding.some)).map
            e.toEmbedding := by
      ext r; obtain ⟨x, rfl⟩ := e.surjective r; rcases x with _ | i <;> simp
    rw [hcomp, himg0 j, hadamardThreeBlock_one_eq_univ_sdiff]
  ext γ
  simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply,
    Finset.mem_hadamardExtend_iff, hadamardDesignFinset_def, Finset.mem_image, Finset.mem_univ,
    true_and, mem_hadamardThreeFinset_iff]
  constructor
  · rintro ⟨δ, ⟨β, ⟨j, rfl⟩, rfl⟩ | ⟨β, ⟨j, rfl⟩, rfl⟩, rfl⟩
    · exact ⟨0, j, (himg0 j).symm⟩
    · exact ⟨1, j, (himg1 j).symm⟩
  · rintro ⟨s, j, rfl⟩
    rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1) with rfl | rfl
    · refine ⟨insert none ((hadamardCoreBlock Hᵀ j).map Function.Embedding.some), ?_, himg0 j⟩
      exact Or.inl ⟨hadamardCoreBlock Hᵀ j, ⟨j, rfl⟩, rfl⟩
    · refine ⟨(Finset.univ \ hadamardCoreBlock Hᵀ j).map Function.Embedding.some, ?_, himg1 j⟩
      exact Or.inr ⟨hadamardCoreBlock Hᵀ j, ⟨j, rfl⟩, rfl⟩

/-- Explicit `Configuration.Iso` identifying `(hadamardDesignFinset Hᵀ).hadamardExtend` with
`hadamardThreeFinset H` along `Matrix.hadamardOptionEquiv t ht` for all `1 ≤ t`. -/
@[expose] def hadamardExtendTransposeIsoHadamardThree {t : ℕ} (ht : 1 ≤ t)
    (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ) :
    Configuration.Iso (Option (Fin (4 * t - 1))) ↥((hadamardDesignFinset Hᵀ).hadamardExtend)
      (Fin (4 * t)) ↥(hadamardThreeFinset H) :=
  Finset.configurationIsoOfPointEquiv (hadamardOptionEquiv t ht) fun β ↦ by
    have heq := map_hadamardExtend_hadamardDesignFinset_eq_hadamardThreeFinset ht H
    rw [← heq]
    simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
    exact ⟨fun h ↦ ⟨β, h, rfl⟩, fun ⟨β', hβ', hmap⟩ ↦
      Finset.map_injective (hadamardOptionEquiv t ht).toEmbedding hmap ▸ hβ'⟩

/-- The point bijection of `Matrix.hadamardExtendTransposeIsoHadamardThree` is
`Matrix.hadamardOptionEquiv t ht`. -/
@[simp, grind =]
theorem hadamardExtendTransposeIsoHadamardThree_pointEquiv {t : ℕ} (ht : 1 ≤ t)
    (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ) :
    (hadamardExtendTransposeIsoHadamardThree ht H).pointEquiv = hadamardOptionEquiv t ht := rfl

/-- For `2 ≤ t` and normalized Hadamard `H`, `hadamardThreeFinset H` is a
`3`-`(4t, 2t, t - 1)`-design. -/
theorem IsNormalizedHadamard.isTDesign_hadamardThreeFinset {t : ℕ} (ht : 2 ≤ t)
    {H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ} (hH : H.IsNormalizedHadamard) :
    (hadamardThreeFinset H).IsTDesign 3 (4 * t) (2 * t) (t - 1) := by
  have hExt := Finset.IsSymmetricBIBD.isTDesign_hadamardExtend
    (hH.transpose.isSymmetricBIBD_hadamardDesignFinset ht) ht
  have hMap := (hadamardOptionEquiv t (by omega)).isTDesign_map hExt
  rwa [map_hadamardExtend_hadamardDesignFinset_eq_hadamardThreeFinset (by omega) H] at hMap

end HadamardExtendBridge

end Matrix

/-! ### 4. Sylvester, Paley Type I, Hadamard Conjecture Bridge, and Witnesses -/

namespace Matrix

/-- Reindexing a normalized Hadamard matrix along `finCongr h` preserves
`IsNormalizedHadamard`. -/
theorem IsNormalizedHadamard.finCongr {m n : ℕ} (h : m = n) {H : Matrix (Fin m) (Fin m) ℤ}
    (hH : H.IsNormalizedHadamard) :
    (reindex (finCongr h) (finCongr h) H).IsNormalizedHadamard := by
  refine ⟨hH.isHadamard.reindex _ _, fun i j hi ↦ ?_, fun i j hj ↦ ?_⟩
  · simp only [reindex_apply, submatrix_apply]; exact hH.row_zero _ (by simp [hi])
  · simp only [reindex_apply, submatrix_apply]; exact hH.col_zero _ (by simp [hj])

/-- Every Sylvester Hadamard matrix `Matrix.hadamardPowTwo k` is normalized Hadamard. -/
theorem isNormalizedHadamard_hadamardPowTwo (k : ℕ) :
    (hadamardPowTwo k).IsNormalizedHadamard := by
  induction k with
  | zero => exact ⟨isHadamard_hadamardOne, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  | succ k ih => rw [hadamardPowTwo_succ]; exact ih.sylvesterDouble.finCongr (by ring)

/-- Existence of a normalized Hadamard matrix of order `4 * 2 ^ s` for every `s : ℕ`. -/
theorem exists_isNormalizedHadamard_two_pow (s : ℕ) :
    ∃ H : Matrix (Fin (4 * 2 ^ s)) (Fin (4 * 2 ^ s)) ℤ, H.IsNormalizedHadamard :=
  ⟨reindex (finCongr (by ring)) (finCongr (by ring)) (hadamardPowTwo (s + 2)),
    (isNormalizedHadamard_hadamardPowTwo (s + 2)).finCongr (by ring)⟩

end Matrix

namespace FiniteField

/-- **Normalized Paley Type I existence**: for any finite field `F` with `Fintype.card F % 4 = 3`,
there exists a normalized Hadamard matrix of order `Fintype.card F + 1`. -/
theorem exists_isNormalizedHadamard_paley (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F % 4 = 3) :
    ∃ H : Matrix (Fin (Fintype.card F + 1)) (Fin (Fintype.card F + 1)) ℤ,
      H.IsNormalizedHadamard := by
  classical
  have hP : (paleyTypeIMatrix F).IsHadamard := isHadamard_paleyTypeIMatrix hF
  let e : OnePoint F ≃ Fin (Fintype.card F + 1) :=
    Fintype.equivOfCardEq ((OnePoint.card_onePoint F).trans (Fintype.card_fin _).symm)
  have hPe : (Matrix.reindex e e (paleyTypeIMatrix F)).IsHadamard := hP.reindex e e
  exact ⟨Matrix.normalizeHadamard (Nat.succ_pos _) _,
    hPe.isNormalizedHadamard_normalizeHadamard (Nat.succ_pos _)⟩

end FiniteField

namespace Matrix

/-- For every prime power `q` with `q % 4 = 3`, there exists a normalized Hadamard matrix of order
`q + 1`. -/
theorem exists_isNormalizedHadamard_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) (hmod : q % 4 = 3) :
    ∃ H : Matrix (Fin (q + 1)) (Fin (q + 1)) ℤ, H.IsNormalizedHadamard := by
  obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  let : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
  have hcard : Fintype.card (GaloisField p k) = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne', hpk]
  obtain ⟨H, hH⟩ := FiniteField.exists_isNormalizedHadamard_paley (GaloisField p k) (by omega)
  exact ⟨reindex (finCongr (by rw [hcard])) (finCongr (by rw [hcard])) H, hH.finCongr _⟩

/-- For every `1 ≤ t` such that `4 * t - 1` is a prime power, there exists a normalized Hadamard
matrix of order `4 * t`. -/
theorem exists_isNormalizedHadamard_paley_order {t : ℕ} (ht : 1 ≤ t)
    (hq : IsPrimePow (4 * t - 1)) :
    ∃ H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ, H.IsNormalizedHadamard := by
  obtain ⟨H, hH⟩ := exists_isNormalizedHadamard_of_isPrimePow hq (by omega)
  exact ⟨reindex (finCongr (by omega)) (finCongr (by omega)) H, hH.finCongr _⟩

/-- Any normalized Hadamard matrix of order `4 * t` (`1 ≤ t`) yields a resolvable
`(4t, 8t - 2, 4t - 1, 2t, 2t - 1)`-block design, which is a `3`-`(4t, 2t, t - 1)`-design for
`2 ≤ t`. -/
theorem exists_resolvable_hadamardThree_of_isNormalizedHadamard {t : ℕ} (ht : 1 ≤ t)
    {H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ} (hH : H.IsNormalizedHadamard) :
    ∃ E : Finset (Finset (Fin (4 * t))),
      #E = 8 * t - 2 ∧
        Configuration.IsBlockDesign (Fin (4 * t)) ↥E (2 * t) (2 * t - 1) ∧
          Configuration.IsTactical (Fin (4 * t)) ↥E (4 * t - 1) (2 * t) ∧
            Configuration.IsResolvable (Fin (4 * t)) ↥E ∧
              (2 ≤ t → E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) :=
  ⟨hadamardThreeFinset H, hH.card_hadamardThreeFinset ht, hH.isBlockDesign_hadamardThreeFinset ht,
    hH.isTactical_hadamardThreeFinset ht, hH.isResolvable_hadamardThreeFinset ht,
    fun ht2 ↦ hH.isTDesign_hadamardThreeFinset ht2⟩

/-- **Sylvester infinite family**: for every `s : ℕ`, there exists a resolvable Hadamard design of
order `4 * 2 ^ s`. -/
theorem exists_resolvable_hadamardThree_two_pow (s : ℕ) :
    ∃ E : Finset (Finset (Fin (4 * 2 ^ s))),
      #E = 8 * 2 ^ s - 2 ∧
        Configuration.IsBlockDesign (Fin (4 * 2 ^ s)) ↥E (2 * 2 ^ s) (2 * 2 ^ s - 1) ∧
          Configuration.IsTactical (Fin (4 * 2 ^ s)) ↥E (4 * 2 ^ s - 1) (2 * 2 ^ s) ∧
            Configuration.IsResolvable (Fin (4 * 2 ^ s)) ↥E ∧
              (2 ≤ 2 ^ s → E.IsTDesign 3 (4 * 2 ^ s) (2 * 2 ^ s) (2 ^ s - 1)) := by
  obtain ⟨H, hH⟩ := exists_isNormalizedHadamard_two_pow s
  exact exists_resolvable_hadamardThree_of_isNormalizedHadamard (Nat.one_le_two_pow) hH

/-- **Paley Type I infinite family**: whenever `1 ≤ t` and `4 * t - 1` is a prime power, there
exists a resolvable Hadamard design of order `4 * t`. -/
theorem exists_resolvable_hadamardThree_of_isPrimePow {t : ℕ} (ht : 1 ≤ t)
    (hq : IsPrimePow (4 * t - 1)) :
    ∃ E : Finset (Finset (Fin (4 * t))),
      #E = 8 * t - 2 ∧
        Configuration.IsBlockDesign (Fin (4 * t)) ↥E (2 * t) (2 * t - 1) ∧
          Configuration.IsTactical (Fin (4 * t)) ↥E (4 * t - 1) (2 * t) ∧
            Configuration.IsResolvable (Fin (4 * t)) ↥E ∧
              (2 ≤ t → E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) := by
  obtain ⟨H, hH⟩ := exists_isNormalizedHadamard_paley_order ht hq
  exact exists_resolvable_hadamardThree_of_isNormalizedHadamard ht hH

/-- **Conditional Hadamard design existence at parameter `t`**: assuming
`Matrix.HadamardConjectureAt t` and `1 ≤ t`, there exists a resolvable Hadamard design of order
`4 * t`. -/
theorem HadamardConjectureAt.exists_resolvable_hadamardThree {t : ℕ}
    (hconj : HadamardConjectureAt t) (ht : 1 ≤ t) :
    ∃ E : Finset (Finset (Fin (4 * t))),
      #E = 8 * t - 2 ∧
        Configuration.IsBlockDesign (Fin (4 * t)) ↥E (2 * t) (2 * t - 1) ∧
          Configuration.IsTactical (Fin (4 * t)) ↥E (4 * t - 1) (2 * t) ∧
            Configuration.IsResolvable (Fin (4 * t)) ↥E ∧
              (2 ≤ t → E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) := by
  obtain ⟨H, hH⟩ := hconj ht
  exact exists_resolvable_hadamardThree_of_isNormalizedHadamard ht
    (hH.isNormalizedHadamard_normalizeHadamard (by omega))

/-- **Conditional global Hadamard design existence**: assuming `Matrix.HadamardConjecture`, a
resolvable `(4t, 8t - 2, 4t - 1, 2t, 2t - 1)`-block design exists for every `1 ≤ t`. -/
theorem HadamardConjecture.exists_resolvable_hadamardThree
    (hconj : HadamardConjecture) {t : ℕ} (ht : 1 ≤ t) :
    ∃ E : Finset (Finset (Fin (4 * t))),
      #E = 8 * t - 2 ∧
        Configuration.IsBlockDesign (Fin (4 * t)) ↥E (2 * t) (2 * t - 1) ∧
          Configuration.IsTactical (Fin (4 * t)) ↥E (4 * t - 1) (2 * t) ∧
            Configuration.IsResolvable (Fin (4 * t)) ↥E ∧
              (2 ≤ t → E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) :=
  HadamardConjectureAt.exists_resolvable_hadamardThree (hconj t) ht

section ConcreteWitnesses

/-- Concrete `t = 1` witness (`Matrix.hadamardFour`): block count `6`. -/
theorem card_hadamardThreeFinset_hadamardFour :
    #(hadamardThreeFinset (t := 1) hadamardFour) = 6 :=
  isNormalizedHadamard_hadamardFour.card_hadamardThreeFinset (by decide)

/-- Concrete `t = 1` witness (`Matrix.hadamardFour`): `(2, 1)`-block design on `Fin 4`. -/
theorem isBlockDesign_hadamardThreeFinset_hadamardFour :
    Configuration.IsBlockDesign (Fin 4) ↥(hadamardThreeFinset (t := 1) hadamardFour) 2 1 :=
  isNormalizedHadamard_hadamardFour.isBlockDesign_hadamardThreeFinset (t := 1) (by decide)

/-- Concrete `t = 1` witness (`Matrix.hadamardFour`): `(3, 2)`-tactical on `Fin 4`. -/
theorem isTactical_hadamardThreeFinset_hadamardFour :
    Configuration.IsTactical (Fin 4) ↥(hadamardThreeFinset (t := 1) hadamardFour) 3 2 :=
  isNormalizedHadamard_hadamardFour.isTactical_hadamardThreeFinset (t := 1) (by decide)

/-- Concrete `t = 1` witness (`Matrix.hadamardFour`): resolvable `(4, 6, 3, 2, 1)`-design. -/
theorem isResolvable_hadamardThreeFinset_hadamardFour :
    Configuration.IsResolvable (Fin 4) ↥(hadamardThreeFinset (t := 1) hadamardFour) :=
  isNormalizedHadamard_hadamardFour.isResolvable_hadamardThreeFinset (t := 1) (by decide)

/-- Boundary sharpness at `t = 1`: `hadamardThreeFinset (t := 1) hadamardFour` is not a
`3`-`(4, 2, 0)`-design because `0 < 0` fails. -/
theorem not_isTDesign_three_hadamardThreeFinset_hadamardFour :
    ¬ (hadamardThreeFinset (t := 1) hadamardFour).IsTDesign 3 4 2 0 :=
  fun h ↦ Nat.lt_irrefl 0 h.pos

/-- Non-tautology witness on `Fin 4`: the empty family is not a `(2, 1)`-block design. -/
theorem not_isBlockDesign_empty_fin_four :
    ¬ Configuration.IsBlockDesign (Fin 4) ↥(∅ : Finset (Finset (Fin 4))) 2 1 := by
  intro h
  have hp := Configuration.IsPairwiseBalanced.pairLineCount_eq
    (P := Fin 4) (L := ↥(∅ : Finset (Finset (Fin 4)))) (m := 1) (by decide : (0 : Fin 4) ≠ 1)
  rw [Finset.pairLineCount_blockSubtype_eq_card_filter, Finset.filter_empty,
    Finset.card_empty] at hp; omega

/-- Negative resolvability witness on `Fin 4`: `powersetCard 3` is not resolvable (`¬ 3 ∣ 4`). -/
theorem not_isResolvable_powersetCard_three_fin_four :
    ¬ Configuration.IsResolvable (Fin 4) ↥((Finset.univ : Finset (Fin 4)).powersetCard 3) := by
  rw [Finset.isResolvable_powersetCard_iff_dvd (by decide) (by decide)]; decide

/-- Concrete `t = 2` witness (`Matrix.hadamardEight`): block count `14`. -/
theorem card_hadamardThreeFinset_hadamardEight :
    #(hadamardThreeFinset (t := 2) hadamardEight) = 14 :=
  isNormalizedHadamard_hadamardEight.card_hadamardThreeFinset (by decide)

/-- Concrete `t = 2` witness (`Matrix.hadamardEight`): `(4, 3)`-block design on `Fin 8`. -/
theorem isBlockDesign_hadamardThreeFinset_hadamardEight :
    Configuration.IsBlockDesign (Fin 8) ↥(hadamardThreeFinset (t := 2) hadamardEight) 4 3 :=
  isNormalizedHadamard_hadamardEight.isBlockDesign_hadamardThreeFinset (t := 2) (by decide)

/-- Concrete `t = 2` witness (`Matrix.hadamardEight`): `(7, 4)`-tactical on `Fin 8`. -/
theorem isTactical_hadamardThreeFinset_hadamardEight :
    Configuration.IsTactical (Fin 8) ↥(hadamardThreeFinset (t := 2) hadamardEight) 7 4 :=
  isNormalizedHadamard_hadamardEight.isTactical_hadamardThreeFinset (t := 2) (by decide)

/-- Concrete `t = 2` witness (`Matrix.hadamardEight`): resolvable configuration on `Fin 8`. -/
theorem isResolvable_hadamardThreeFinset_hadamardEight :
    Configuration.IsResolvable (Fin 8) ↥(hadamardThreeFinset (t := 2) hadamardEight) :=
  isNormalizedHadamard_hadamardEight.isResolvable_hadamardThreeFinset (t := 2) (by decide)

/-- Concrete `t = 2` witness (`Matrix.hadamardEight`): `3`-`(8, 4, 1)`-design on `Fin 8`. -/
theorem isTDesign_hadamardThreeFinset_hadamardEight :
    (hadamardThreeFinset (t := 2) hadamardEight).IsTDesign 3 8 4 1 :=
  isNormalizedHadamard_hadamardEight.isTDesign_hadamardThreeFinset (by decide)

/-- Concrete `t = 3` Paley witness on `ZMod 11`: resolvable `(12, 22, 11, 6, 5)`-block design
forming a `3`-`(12, 6, 2)`-design on `Fin 12`. -/
theorem exists_resolvable_hadamardThree_twelve :
    ∃ E : Finset (Finset (Fin 12)),
      #E = 22 ∧ Configuration.IsBlockDesign (Fin 12) ↥E 6 5 ∧
        Configuration.IsTactical (Fin 12) ↥E 11 6 ∧
          Configuration.IsResolvable (Fin 12) ↥E ∧ E.IsTDesign 3 12 6 2 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨H, hH⟩ := FiniteField.exists_isNormalizedHadamard_paley (ZMod 11) (by simp)
  have hcard : Fintype.card (ZMod 11) + 1 = 4 * 3 := by simp
  let H12 : Matrix (Fin (4 * 3)) (Fin (4 * 3)) ℤ := reindex (finCongr hcard) (finCongr hcard) H
  have hH12 : H12.IsNormalizedHadamard := hH.finCongr hcard
  obtain ⟨E, hE_card, hE_bd, hE_tac, hE_res, hE_t⟩ :=
    exists_resolvable_hadamardThree_of_isNormalizedHadamard (t := 3) (by decide) hH12
  exact ⟨E, hE_card, hE_bd, hE_tac, hE_res, hE_t (by decide)⟩

end ConcreteWitnesses

end Matrix
