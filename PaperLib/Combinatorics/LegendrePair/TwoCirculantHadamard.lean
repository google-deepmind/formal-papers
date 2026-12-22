module

public import PaperLib.Combinatorics.LegendrePair.FinSeq
public import PaperLib.Combinatorics.LegendrePair.Hadamard
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.LinearAlgebra.Matrix.RowCol

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Circulant-Core Hadamard Matrices from Legendre Pairs

This module develops `PeriodicSeq` bridges for `Matrix.rowCirculant` (imported from
`PaperLib.LinearAlgebra.Matrix.CirculantSpectral`) and the Fletcher--Gysin--Seberry bordered
`(2 * ℓ + 2) × (2 * ℓ + 2)` two-circulant-core Hadamard matrix construction from any Legendre pair
of length `ℓ`, together with canonical bridges to `Combinatorics.IsBinaryHadamard`.

## Main declarations

- `PeriodicSeq.rowCirculant_apply_eq_shift`,
  `PeriodicSeq.reindex_transpose_rowCirculant_zmod`, `PeriodicSeq.reindex_rowCirculant_zmod`,
  `PeriodicSeq.sum_rowCirculant_row`, `PeriodicSeq.sum_rowCirculant_col`,
  `PeriodicSeq.rowCirculant_mulVec_one`, `PeriodicSeq.transpose_rowCirculant_mulVec_one`,
  `PeriodicSeq.one_vecMul_rowCirculant`, `PeriodicSeq.one_vecMul_transpose_rowCirculant`,
  `PeriodicSeq.rowCirculant_mul_transpose_apply`,
  `PeriodicSeq.transpose_rowCirculant_mul_apply`,
  `PeriodicSeq.IsLegendrePair.rowCirculant_mul_transpose_add`,
  `PeriodicSeq.IsLegendrePair.transpose_rowCirculant_mul_add`.
- `PeriodicSeq.twoCirculantBlock`, `PeriodicSeq.twoCirculantBlock_def`,
  `PeriodicSeq.twoCirculantBlock_apply₁₁`, `PeriodicSeq.twoCirculantBlock_apply₁₂`,
  `PeriodicSeq.twoCirculantBlock_apply₂₁`, `PeriodicSeq.twoCirculantBlock_apply₂₂`,
  `PeriodicSeq.finTwoAddTwoMulEquiv`, `PeriodicSeq.finTwoAddTwoMulEquiv_zero`,
  `PeriodicSeq.finTwoAddTwoMulEquiv_one`, `PeriodicSeq.finTwoAddTwoMulEquiv_two_add`,
  `PeriodicSeq.finTwoAddTwoMulEquiv_two_add_length_add`,
  `PeriodicSeq.finTwoAddTwoMulEquiv_symm_inl_inl`,
  `PeriodicSeq.finTwoAddTwoMulEquiv_symm_inl_inr`,
  `PeriodicSeq.finTwoAddTwoMulEquiv_symm_inr_inl`,
  `PeriodicSeq.finTwoAddTwoMulEquiv_symm_inr_inr`,
  `PeriodicSeq.twoCirculantHadamard`, `PeriodicSeq.twoCirculantHadamard_def`,
  `PeriodicSeq.twoCirculantHadamard_apply`.
- `PeriodicSeq.IsLegendrePair.twoCirculantHadamard_apply_eq_one_or_neg_one`,
  `PeriodicSeq.IsLegendrePair.twoCirculantHadamard_mul_transpose`,
  `PeriodicSeq.IsLegendrePair.transpose_mul_twoCirculantHadamard`,
  `PeriodicSeq.IsLegendrePair.isHadamard_twoCirculantBlock`,
  `PeriodicSeq.IsLegendrePair.isHadamard_twoCirculantHadamard`,
  `PeriodicSeq.IsLegendrePair.isBinaryHadamard_twoCirculantHadamard`,
  `PeriodicSeq.IsLegendrePair.isBinaryHadamard_twoCirculantHadamard_map`,
  `PeriodicSeq.IsLegendrePair.isHadamard_twoCirculantHadamard_map`,
  `PeriodicSeq.IsLegendrePair.exists_isHadamard`.
- `PeriodicSeq.isHadamard_twoCirculantHadamard_fin_one`,
  `PeriodicSeq.isHadamard_twoCirculantHadamard_fin_three`,
  `PeriodicSeq.not_isHadamard_twoCirculantHadamard_all_ones_fin_three`,
  `PeriodicSeq.not_isHadamard_twoCirculantHadamard_fin_five`.

## References

* Ilias Kotsireas, Christoph Koutschan, *Legendre pairs of lengths $\ell \equiv 0$ (mod $3$)*,
  arXiv:2101.03116 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PeriodicSeq

open scoped Matrix

section CirculantMatrix

variable {ℓ : ℕ}

/-- Entry `(i, j)` of `Matrix.rowCirculant u` equals entry `j` of the forward cyclic shift
`shift i.val u`. -/
theorem rowCirculant_apply_eq_shift {R : Type*} (u : Fin ℓ → R) (i j : Fin ℓ) :
    Matrix.rowCirculant u i j = shift i.val u j := by
  rw [Matrix.rowCirculant_apply, shift_apply, Nat.mod_eq_of_lt i.isLt]
  congr 1; ext; rw [Fin.val_sub]
  exact congrArg (· % ℓ) (by have hi := i.isLt; omega)

private lemma transpose_rowCirculant_eq_neg {R : Type*} (u : Fin ℓ → R) :
    (Matrix.rowCirculant u)ᵀ = Matrix.rowCirculant (fun k ↦ u (-k)) := by
  ext i j
  have : NeZero ℓ := ⟨Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt i.isLt)⟩
  rw [Matrix.transpose_apply, Matrix.rowCirculant_apply, Matrix.rowCirculant_apply, neg_sub]

private lemma transpose_rowCirculant_mul_comm {R : Type*} [CommSemiring R] (u v : Fin ℓ → R) :
    (Matrix.rowCirculant u)ᵀ * Matrix.rowCirculant v =
      Matrix.rowCirculant v * (Matrix.rowCirculant u)ᵀ := by
  rw [transpose_rowCirculant_eq_neg, Matrix.rowCirculant_mul_comm]

private lemma transpose_rowCirculant_mul_self {R : Type*} [CommSemiring R] (u : Fin ℓ → R) :
    (Matrix.rowCirculant u)ᵀ * Matrix.rowCirculant u =
      Matrix.rowCirculant u * (Matrix.rowCirculant u)ᵀ :=
  transpose_rowCirculant_mul_comm u u

/-- For `ℓ ≠ 0`, reindexing `(Matrix.rowCirculant u)ᵀ` along `ZMod.finEquiv ℓ` gives Mathlib's
`Matrix.circulant` on `ZMod ℓ`. -/
theorem reindex_transpose_rowCirculant_zmod {R : Type*} [NeZero ℓ] (u : Fin ℓ → R) :
    Matrix.reindex (ZMod.finEquiv ℓ) (ZMod.finEquiv ℓ) (Matrix.rowCirculant u)ᵀ =
      Matrix.circulant (u ∘ (ZMod.finEquiv ℓ).symm) := by
  ext x y
  simp [Matrix.transpose_rowCirculant, Matrix.circulant_apply]

/-- For `ℓ ≠ 0`, reindexing `Matrix.rowCirculant u` along `ZMod.finEquiv ℓ` gives the transpose
of `Matrix.circulant` on `ZMod ℓ`. -/
theorem reindex_rowCirculant_zmod {R : Type*} [NeZero ℓ] (u : Fin ℓ → R) :
    Matrix.reindex (ZMod.finEquiv ℓ) (ZMod.finEquiv ℓ) (Matrix.rowCirculant u) =
      (Matrix.circulant (u ∘ (ZMod.finEquiv ℓ).symm))ᵀ := by
  rw [← reindex_transpose_rowCirculant_zmod, Matrix.transpose_reindex, Matrix.transpose_transpose]

/-- Every row sum of `Matrix.rowCirculant u` equals `powerSumOne u`. -/
theorem sum_rowCirculant_row {R : Type*} [AddCommMonoid R] (u : Fin ℓ → R) (i : Fin ℓ) :
    ∑ j : Fin ℓ, Matrix.rowCirculant u i j = powerSumOne u := by
  have : NeZero ℓ := ⟨Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt i.isLt)⟩
  rw [powerSumOne_def]
  simp_rw [Matrix.rowCirculant_apply]
  exact (Equiv.subRight i).sum_comp u

/-- Every column sum of `Matrix.rowCirculant u` equals `powerSumOne u`. -/
theorem sum_rowCirculant_col {R : Type*} [AddCommMonoid R] (u : Fin ℓ → R) (j : Fin ℓ) :
    ∑ i : Fin ℓ, Matrix.rowCirculant u i j = powerSumOne u := by
  have : NeZero ℓ := ⟨Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt j.isLt)⟩
  rw [powerSumOne_def]
  simp_rw [Matrix.rowCirculant_apply]
  exact (Equiv.subLeft j).sum_comp u

/-- The all-ones vector is a right eigenvector of `Matrix.rowCirculant u` with eigenvalue
`powerSumOne u`. -/
theorem rowCirculant_mulVec_one {R : Type*} [Semiring R] (u : Fin ℓ → R) :
    Matrix.rowCirculant u *ᵥ (fun _ ↦ 1) = fun _ ↦ powerSumOne u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, mul_one, sum_rowCirculant_row]

/-- The all-ones vector is a right eigenvector of `(Matrix.rowCirculant u)ᵀ` with eigenvalue
`powerSumOne u`. -/
theorem transpose_rowCirculant_mulVec_one {R : Type*} [Semiring R] (u : Fin ℓ → R) :
    (Matrix.rowCirculant u)ᵀ *ᵥ (fun _ ↦ 1) = fun _ ↦ powerSumOne u := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one, sum_rowCirculant_col]

/-- The all-ones row vector is a left eigenvector of `Matrix.rowCirculant u` with eigenvalue
`powerSumOne u`. -/
theorem one_vecMul_rowCirculant {R : Type*} [Semiring R] (u : Fin ℓ → R) :
    (fun _ ↦ 1) ᵥ* Matrix.rowCirculant u = fun _ ↦ powerSumOne u := by
  ext j
  simp only [Matrix.vecMul, dotProduct, one_mul, sum_rowCirculant_col]

/-- The all-ones row vector is a left eigenvector of `(Matrix.rowCirculant u)ᵀ` with eigenvalue
`powerSumOne u`. -/
theorem one_vecMul_transpose_rowCirculant {R : Type*} [Semiring R] (u : Fin ℓ → R) :
    (fun _ ↦ 1) ᵥ* (Matrix.rowCirculant u)ᵀ = fun _ ↦ powerSumOne u := by
  ext i
  simp only [Matrix.vecMul, dotProduct, Matrix.transpose_apply, one_mul, sum_rowCirculant_row]

/-- Autocorrelation Gram identity for `Matrix.rowCirculant u * (Matrix.rowCirculant u)ᵀ`. -/
theorem rowCirculant_mul_transpose_apply {R : Type*} [Semiring R] (u : Fin ℓ → R) (i k : Fin ℓ) :
    (Matrix.rowCirculant u * (Matrix.rowCirculant u)ᵀ) i k = paf u ((i.val + ℓ - k.val) % ℓ) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rowCirculant_apply_eq_shift]
  rw [sum_shift_mul_shift_eq_paf, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt k.isLt]

/-- Autocorrelation Gram identity for `(Matrix.rowCirculant u)ᵀ * Matrix.rowCirculant u` over a
commutative semiring. -/
theorem transpose_rowCirculant_mul_apply {R : Type*} [CommSemiring R] (u : Fin ℓ → R)
    (i k : Fin ℓ) :
    ((Matrix.rowCirculant u)ᵀ * Matrix.rowCirculant u) i k = paf u ((i.val + ℓ - k.val) % ℓ) := by
  rw [transpose_rowCirculant_mul_self, rowCirculant_mul_transpose_apply]

/-- Gram identity for the sum-one normalized circulant cores of a Legendre pair:
`C_ã C_ãᵀ + C_b̃ C_b̃ᵀ = (2 * ℓ + 2) * I_ℓ - 2 * J_ℓ`. -/
theorem IsLegendrePair.rowCirculant_mul_transpose_add {a b : Fin ℓ → ℤ} (h : IsLegendrePair a b) :
    Matrix.rowCirculant (PeriodicSeq.normalizeSumOne a) *
        (Matrix.rowCirculant (PeriodicSeq.normalizeSumOne a))ᵀ +
      Matrix.rowCirculant (PeriodicSeq.normalizeSumOne b) *
        (Matrix.rowCirculant (PeriodicSeq.normalizeSumOne b))ᵀ =
        ((2 * ℓ + 2 : ℕ) : ℤ) • (1 : Matrix (Fin ℓ) (Fin ℓ) ℤ) -
          (2 : ℤ) • Matrix.of (fun _ _ ↦ 1) := by
  have hnorm := h.normalizeSumOne
  ext i k
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, Matrix.of_apply, rowCirculant_mul_transpose_apply]
  by_cases hik : i = k
  · subst hik
    have hmod : (i.val + ℓ - i.val) % ℓ = 0 := by
      rw [show i.val + ℓ - i.val = ℓ by omega, Nat.mod_self]
    rw [hmod, paf_zero, paf_zero, hnorm.sign_left.powerSumTwo_eq, hnorm.sign_right.powerSumTwo_eq]
    simp only [↓reduceIte, mul_one]
    push_cast
    ring
  · have hpos : 1 ≤ (i.val + ℓ - k.val) % ℓ := by
      have hi := i.isLt
      have hk := k.isLt
      have hne : i.val ≠ k.val := fun heq ↦ hik (Fin.ext heq)
      have hnotdvd : ¬ ℓ ∣ (i.val + ℓ - k.val) := by
        intro hdvd
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hbound : 0 < i.val + ℓ - k.val ∧ i.val + ℓ - k.val < ℓ := by omega
          exact absurd (Nat.le_of_dvd hbound.1 hdvd) (by omega)
        · have hsub : i.val + ℓ - k.val = (i.val - k.val) + ℓ := by omega
          rw [hsub, Nat.dvd_add_self_right] at hdvd
          have hbound : 0 < i.val - k.val ∧ i.val - k.val < ℓ := by omega
          exact absurd (Nat.le_of_dvd hbound.1 hdvd) (by omega)
      exact Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hnotdvd)
    have hlt : (i.val + ℓ - k.val) % ℓ < ℓ := Nat.mod_lt _ h.pos_length
    rw [hnorm.paf_add_eq_of_lt _ hpos hlt]
    simp [hik]

/-- Transpose Gram identity for the sum-one normalized circulant cores of a Legendre pair:
`C_ãᵀ C_ã + C_b̃ᵀ C_b̃ = (2 * ℓ + 2) * I_ℓ - 2 * J_ℓ`. -/
theorem IsLegendrePair.transpose_rowCirculant_mul_add {a b : Fin ℓ → ℤ} (h : IsLegendrePair a b) :
    (Matrix.rowCirculant (PeriodicSeq.normalizeSumOne a))ᵀ *
        Matrix.rowCirculant (PeriodicSeq.normalizeSumOne a) +
      (Matrix.rowCirculant (PeriodicSeq.normalizeSumOne b))ᵀ *
        Matrix.rowCirculant (PeriodicSeq.normalizeSumOne b) =
        ((2 * ℓ + 2 : ℕ) : ℤ) • (1 : Matrix (Fin ℓ) (Fin ℓ) ℤ) -
          (2 : ℤ) • Matrix.of (fun _ _ ↦ 1) := by
  rw [transpose_rowCirculant_mul_self, transpose_rowCirculant_mul_self]
  exact h.rowCirculant_mul_transpose_add

end CirculantMatrix

section TwoCirculantHadamard

variable {ℓ : ℕ}

/-- Block form of the Fletcher--Gysin--Seberry bordered two-circulant-core matrix `H(a, b)` of
order `2 * ℓ + 2`, indexed by `(Fin 1 ⊕ Fin 1) ⊕ (Fin ℓ ⊕ Fin ℓ)`. -/
@[expose] def twoCirculantBlock (a b : Fin ℓ → ℤ) :
    Matrix ((Fin 1 ⊕ Fin 1) ⊕ (Fin ℓ ⊕ Fin ℓ)) ((Fin 1 ⊕ Fin 1) ⊕ (Fin ℓ ⊕ Fin ℓ)) ℤ :=
  let cA := Matrix.rowCirculant (normalizeSumOne a)
  let cB := Matrix.rowCirculant (normalizeSumOne b)
  let rOnes : Matrix (Fin 1) (Fin ℓ) ℤ := Matrix.replicateRow (Fin 1) (1 : Fin ℓ → ℤ)
  let cOnes : Matrix (Fin ℓ) (Fin 1) ℤ := Matrix.replicateCol (Fin 1) (1 : Fin ℓ → ℤ)
  Matrix.fromBlocks
    (Matrix.fromBlocks (-1) (-1) (-1) 1)
    (Matrix.fromBlocks rOnes rOnes rOnes (-rOnes))
    (Matrix.fromBlocks cOnes cOnes cOnes (-cOnes))
    (Matrix.fromBlocks cA cB cBᵀ (-cAᵀ))

lemma twoCirculantBlock_def (a b : Fin ℓ → ℤ) :
    twoCirculantBlock a b =
      Matrix.fromBlocks
        (Matrix.fromBlocks (-1) (-1) (-1) 1)
        (Matrix.fromBlocks
          (Matrix.replicateRow (Fin 1) (1 : Fin ℓ → ℤ))
          (Matrix.replicateRow (Fin 1) (1 : Fin ℓ → ℤ))
          (Matrix.replicateRow (Fin 1) (1 : Fin ℓ → ℤ))
          (-Matrix.replicateRow (Fin 1) (1 : Fin ℓ → ℤ)))
        (Matrix.fromBlocks
          (Matrix.replicateCol (Fin 1) (1 : Fin ℓ → ℤ))
          (Matrix.replicateCol (Fin 1) (1 : Fin ℓ → ℤ))
          (Matrix.replicateCol (Fin 1) (1 : Fin ℓ → ℤ))
          (-Matrix.replicateCol (Fin 1) (1 : Fin ℓ → ℤ)))
        (Matrix.fromBlocks
          (Matrix.rowCirculant (normalizeSumOne a))
          (Matrix.rowCirculant (normalizeSumOne b))
          (Matrix.rowCirculant (normalizeSumOne b))ᵀ
          (-(Matrix.rowCirculant (normalizeSumOne a))ᵀ)) := rfl

@[simp, grind =] lemma twoCirculantBlock_apply₁₁ (a b : Fin ℓ → ℤ) (i j : Fin 1 ⊕ Fin 1) :
    twoCirculantBlock a b (Sum.inl i) (Sum.inl j) =
      Matrix.fromBlocks (-1 : Matrix (Fin 1) (Fin 1) ℤ) (-1) (-1) 1 i j := rfl

@[simp, grind =] lemma twoCirculantBlock_apply₁₂ (a b : Fin ℓ → ℤ)
    (i : Fin 1 ⊕ Fin 1) (j : Fin ℓ ⊕ Fin ℓ) :
    twoCirculantBlock a b (Sum.inl i) (Sum.inr j) =
      Matrix.fromBlocks
        (Matrix.replicateRow (Fin 1) (1 : Fin ℓ → ℤ))
        (Matrix.replicateRow (Fin 1) (1 : Fin ℓ → ℤ))
        (Matrix.replicateRow (Fin 1) (1 : Fin ℓ → ℤ))
        (-Matrix.replicateRow (Fin 1) (1 : Fin ℓ → ℤ)) i j := rfl

@[simp, grind =] lemma twoCirculantBlock_apply₂₁ (a b : Fin ℓ → ℤ)
    (i : Fin ℓ ⊕ Fin ℓ) (j : Fin 1 ⊕ Fin 1) :
    twoCirculantBlock a b (Sum.inr i) (Sum.inl j) =
      Matrix.fromBlocks
        (Matrix.replicateCol (Fin 1) (1 : Fin ℓ → ℤ))
        (Matrix.replicateCol (Fin 1) (1 : Fin ℓ → ℤ))
        (Matrix.replicateCol (Fin 1) (1 : Fin ℓ → ℤ))
        (-Matrix.replicateCol (Fin 1) (1 : Fin ℓ → ℤ)) i j := rfl

@[simp, grind =] lemma twoCirculantBlock_apply₂₂ (a b : Fin ℓ → ℤ) (i j : Fin ℓ ⊕ Fin ℓ) :
    twoCirculantBlock a b (Sum.inr i) (Sum.inr j) =
      Matrix.fromBlocks
        (Matrix.rowCirculant (normalizeSumOne a))
        (Matrix.rowCirculant (normalizeSumOne b))
        (Matrix.rowCirculant (normalizeSumOne b))ᵀ
        (-(Matrix.rowCirculant (normalizeSumOne a))ᵀ) i j := rfl

/-- Canonical order-preserving equivalence `Fin (2 * ℓ + 2) ≃ (Fin 1 ⊕ Fin 1) ⊕ (Fin ℓ ⊕ Fin ℓ)`
sending `0 ↦ inl (inl 0)`, `1 ↦ inl (inr 0)`, `2 + i ↦ inr (inl i)`, and
`2 + ℓ + i ↦ inr (inr i)`. -/
@[expose] def finTwoAddTwoMulEquiv (ℓ : ℕ) :
    Fin (2 * ℓ + 2) ≃ ((Fin 1 ⊕ Fin 1) ⊕ (Fin ℓ ⊕ Fin ℓ)) where
  toFun k :=
    if h0 : k.val = 0 then Sum.inl (Sum.inl 0)
    else if h1 : k.val = 1 then Sum.inl (Sum.inr 0)
    else if h2 : k.val < 2 + ℓ then Sum.inr (Sum.inl ⟨k.val - 2, by omega⟩)
    else Sum.inr (Sum.inr ⟨k.val - (2 + ℓ), by omega⟩)
  invFun
    | Sum.inl (Sum.inl _) => 0
    | Sum.inl (Sum.inr _) => 1
    | Sum.inr (Sum.inl i) => ⟨2 + i.val, by omega⟩
    | Sum.inr (Sum.inr i) => ⟨2 + ℓ + i.val, by omega⟩
  left_inv k := by
    by_cases h0 : k.val = 0
    · simp only [h0, ↓reduceDIte]
      ext
      exact h0.symm
    · by_cases h1 : k.val = 1
      · simp only [h1, ↓reduceDIte]
        ext
        exact h1.symm
      · by_cases h2 : k.val < 2 + ℓ
        · simp only [h0, h1, h2, ↓reduceDIte]
          ext
          dsimp only
          omega
        · simp only [h0, h1, h2, ↓reduceDIte]
          ext
          dsimp only
          omega
  right_inv x := by
    rcases x with (⟨i | i⟩ | ⟨i | i⟩)
    · fin_cases i
      simp
    · fin_cases i
      simp
    · have hi := i.isLt
      simp [show 2 + i.val ≠ 1 by omega, show 2 + i.val < 2 + ℓ by omega]
    · have hi := i.isLt
      simp [show 2 + ℓ + i.val ≠ 1 by omega, show ¬ (2 + ℓ + i.val < 2 + ℓ) by omega]

@[simp] lemma finTwoAddTwoMulEquiv_zero :
    finTwoAddTwoMulEquiv ℓ 0 = Sum.inl (Sum.inl 0) := by
  simp [finTwoAddTwoMulEquiv]

@[simp] lemma finTwoAddTwoMulEquiv_one :
    finTwoAddTwoMulEquiv ℓ 1 = Sum.inl (Sum.inr 0) := by
  simp [finTwoAddTwoMulEquiv]

@[simp] lemma finTwoAddTwoMulEquiv_two_add (i : Fin ℓ) :
    finTwoAddTwoMulEquiv ℓ ⟨2 + i.val, by omega⟩ = Sum.inr (Sum.inl i) :=
  (finTwoAddTwoMulEquiv ℓ).apply_symm_apply (Sum.inr (Sum.inl i))

@[simp] lemma finTwoAddTwoMulEquiv_two_add_length_add (i : Fin ℓ) :
    finTwoAddTwoMulEquiv ℓ ⟨2 + ℓ + i.val, by omega⟩ = Sum.inr (Sum.inr i) :=
  (finTwoAddTwoMulEquiv ℓ).apply_symm_apply (Sum.inr (Sum.inr i))

@[simp] lemma finTwoAddTwoMulEquiv_symm_inl_inl (i : Fin 1) :
    (finTwoAddTwoMulEquiv ℓ).symm (Sum.inl (Sum.inl i)) = 0 := rfl

@[simp] lemma finTwoAddTwoMulEquiv_symm_inl_inr (i : Fin 1) :
    (finTwoAddTwoMulEquiv ℓ).symm (Sum.inl (Sum.inr i)) = 1 := rfl

@[simp] lemma finTwoAddTwoMulEquiv_symm_inr_inl (i : Fin ℓ) :
    (finTwoAddTwoMulEquiv ℓ).symm (Sum.inr (Sum.inl i)) = ⟨2 + i.val, by omega⟩ := rfl

@[simp] lemma finTwoAddTwoMulEquiv_symm_inr_inr (i : Fin ℓ) :
    (finTwoAddTwoMulEquiv ℓ).symm (Sum.inr (Sum.inr i)) = ⟨2 + ℓ + i.val, by omega⟩ := rfl

/-- Bordered `(2 * ℓ + 2) × (2 * ℓ + 2)` two-circulant-core matrix `H(a, b)` attached to
sequences `a, b : Fin ℓ → ℤ`. -/
@[expose] def twoCirculantHadamard (a b : Fin ℓ → ℤ) :
    Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℤ :=
  Matrix.reindex (finTwoAddTwoMulEquiv ℓ).symm (finTwoAddTwoMulEquiv ℓ).symm
    (twoCirculantBlock a b)

lemma twoCirculantHadamard_def (a b : Fin ℓ → ℤ) :
    twoCirculantHadamard a b =
      Matrix.reindex (finTwoAddTwoMulEquiv ℓ).symm (finTwoAddTwoMulEquiv ℓ).symm
        (twoCirculantBlock a b) := rfl

@[simp, grind =] lemma twoCirculantHadamard_apply (a b : Fin ℓ → ℤ) (i j : Fin (2 * ℓ + 2)) :
    twoCirculantHadamard a b i j =
      twoCirculantBlock a b (finTwoAddTwoMulEquiv ℓ i) (finTwoAddTwoMulEquiv ℓ j) := rfl

private lemma replicateRow_one_mul_replicateCol_one :
    Matrix.replicateRow (Fin 1) (1 : Fin ℓ → ℤ) *
      Matrix.replicateCol (Fin 1) (1 : Fin ℓ → ℤ) =
        (ℓ : ℤ) • (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply]

private lemma replicateCol_one_mul_replicateRow_one :
    Matrix.replicateCol (Fin 1) (1 : Fin ℓ → ℤ) *
      Matrix.replicateRow (Fin 1) (1 : Fin ℓ → ℤ) =
        Matrix.of (fun _ _ : Fin ℓ ↦ (1 : ℤ)) := by
  ext i j
  simp [Matrix.mul_apply]

private lemma replicateRow_one_mul_rowCirculant {u : Fin ℓ → ℤ} (hu : powerSumOne u = 1) :
    Matrix.replicateRow (Fin 1) (1 : Fin ℓ → ℤ) * Matrix.rowCirculant u =
      Matrix.replicateRow (Fin 1) (1 : Fin ℓ → ℤ) := by
  rw [← Matrix.replicateRow_vecMul]
  change Matrix.replicateRow (Fin 1) ((fun _ ↦ 1) ᵥ* Matrix.rowCirculant u) = _
  rw [one_vecMul_rowCirculant, hu]
  rfl

private lemma replicateRow_one_mul_transpose_rowCirculant {u : Fin ℓ → ℤ}
    (hu : powerSumOne u = 1) :
    Matrix.replicateRow (Fin 1) (1 : Fin ℓ → ℤ) * (Matrix.rowCirculant u)ᵀ =
      Matrix.replicateRow (Fin 1) (1 : Fin ℓ → ℤ) := by
  rw [← Matrix.replicateRow_vecMul]
  change Matrix.replicateRow (Fin 1) ((fun _ ↦ 1) ᵥ* (Matrix.rowCirculant u)ᵀ) = _
  rw [one_vecMul_transpose_rowCirculant, hu]
  rfl

private lemma twoCirculantBlock_apply_eq_one_or_neg_one {a b : Fin ℓ → ℤ} (h : IsLegendrePair a b)
    (x y : (Fin 1 ⊕ Fin 1) ⊕ (Fin ℓ ⊕ Fin ℓ)) :
    twoCirculantBlock a b x y = 1 ∨ twoCirculantBlock a b x y = -1 := by
  have hnorm := h.normalizeSumOne
  rcases x with (i | i) <;> rcases y with (j | j)
  · rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> simp
  · rcases i with i | i <;> rcases j with j | j <;> simp
  · rcases i with i | i <;> rcases j with j | j <;> simp
  · rcases i with i | i <;> rcases j with j | j
    · simp only [twoCirculantBlock_apply₂₂, Matrix.fromBlocks_apply₁₁, Matrix.rowCirculant_apply]
      exact (isSignSeq_iff.mp hnorm.sign_left) _
    · simp only [twoCirculantBlock_apply₂₂, Matrix.fromBlocks_apply₁₂, Matrix.rowCirculant_apply]
      exact (isSignSeq_iff.mp hnorm.sign_right) _
    · simp only [twoCirculantBlock_apply₂₂, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply,
        Matrix.rowCirculant_apply]
      exact (isSignSeq_iff.mp hnorm.sign_right) _
    · simp only [twoCirculantBlock_apply₂₂, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply,
        Matrix.transpose_apply, Matrix.rowCirculant_apply]
      rcases (isSignSeq_iff.mp hnorm.sign_left) (i - j) with h1 | hm1
      · exact Or.inr (by rw [h1])
      · exact Or.inl (by rw [hm1, neg_neg])

private lemma twoCirculantBlock_mul_transpose {a b : Fin ℓ → ℤ} (h : IsLegendrePair a b) :
    twoCirculantBlock a b * (twoCirculantBlock a b)ᵀ =
      ((2 * ℓ + 2 : ℕ) : ℤ) •
        (1 : Matrix ((Fin 1 ⊕ Fin 1) ⊕ (Fin ℓ ⊕ Fin ℓ))
          ((Fin 1 ⊕ Fin 1) ⊕ (Fin ℓ ⊕ Fin ℓ)) ℤ) := by
  have ha1 : powerSumOne (normalizeSumOne a) = 1 := h.powerSumOne_normalizeSumOne_left
  have hb1 : powerSumOne (normalizeSumOne b) = 1 := h.powerSumOne_normalizeSumOne_right
  set cA := Matrix.rowCirculant (normalizeSumOne a)
  set cB := Matrix.rowCirculant (normalizeSumOne b)
  set rOnes : Matrix (Fin 1) (Fin ℓ) ℤ := Matrix.replicateRow (Fin 1) (1 : Fin ℓ → ℤ)
  set cOnes : Matrix (Fin ℓ) (Fin 1) ℤ := Matrix.replicateCol (Fin 1) (1 : Fin ℓ → ℤ)
  set tl : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ := Matrix.fromBlocks (-1) (-1) (-1) 1
  set tr : Matrix (Fin 1 ⊕ Fin 1) (Fin ℓ ⊕ Fin ℓ) ℤ := Matrix.fromBlocks rOnes rOnes rOnes (-rOnes)
  set bl : Matrix (Fin ℓ ⊕ Fin ℓ) (Fin 1 ⊕ Fin 1) ℤ := Matrix.fromBlocks cOnes cOnes cOnes (-cOnes)
  set br : Matrix (Fin ℓ ⊕ Fin ℓ) (Fin ℓ ⊕ Fin ℓ) ℤ := Matrix.fromBlocks cA cB cBᵀ (-cAᵀ)
  have hdef : twoCirculantBlock a b = Matrix.fromBlocks tl tr bl br := rfl
  have htl_t : tlᵀ = tl := by
    simp [tl, Matrix.fromBlocks_transpose]
  have htr_t : trᵀ = bl := by
    simp [tr, bl, rOnes, cOnes, Matrix.fromBlocks_transpose]
  have hbl_t : blᵀ = tr := by
    simp [tr, bl, rOnes, cOnes, Matrix.fromBlocks_transpose]
  have hbr_t : brᵀ = Matrix.fromBlocks cAᵀ cB cBᵀ (-cA) := by
    simp [br, Matrix.fromBlocks_transpose]
  have h11 : tl * tlᵀ + tr * trᵀ =
      ((2 * ℓ + 2 : ℕ) : ℤ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ) := by
    rw [htl_t, htr_t]
    simp only [tl, tr, bl, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    have hmul_tl : ((-1 : Matrix (Fin 1) (Fin 1) ℤ) * (-1) + (-1) * (-1)) = (2 : ℤ) • 1 ∧
        ((-1 : Matrix (Fin 1) (Fin 1) ℤ) * (-1) + (-1) * 1) = 0 ∧
        ((-1 : Matrix (Fin 1) (Fin 1) ℤ) * (-1) + 1 * (-1)) = 0 ∧
        ((-1 : Matrix (Fin 1) (Fin 1) ℤ) * (-1) + 1 * 1) = (2 : ℤ) • 1 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [two_smul]
    have hrc : rOnes * cOnes = (ℓ : ℤ) • (1 : Matrix (Fin 1) (Fin 1) ℤ) :=
      replicateRow_one_mul_replicateCol_one
    rw [hmul_tl.1, hmul_tl.2.1, hmul_tl.2.2.1, hmul_tl.2.2.2]
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, hrc]
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
    simp only [Matrix.fromBlocks_inj, add_zero, add_neg_cancel]
    refine ⟨?_, rfl, rfl, ?_⟩ <;>
      · rw [← add_smul, ← add_smul]
        congr 1
        push_cast
        ring
  have h12 : tl * blᵀ + tr * brᵀ = 0 := by
    rw [hbl_t, hbr_t]
    simp only [tl, tr, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    simp only [Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, neg_neg]
    rw [replicateRow_one_mul_transpose_rowCirculant ha1,
      replicateRow_one_mul_transpose_rowCirculant hb1,
      replicateRow_one_mul_rowCirculant ha1,
      replicateRow_one_mul_rowCirculant hb1]
    rw [← Matrix.fromBlocks_zero]
    simp only [Matrix.fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> abel
  have h21 : bl * tlᵀ + br * trᵀ = 0 := by
    have hsym : (bl * tlᵀ + br * trᵀ) = (tl * blᵀ + tr * brᵀ)ᵀ := by
      simp [Matrix.transpose_add, Matrix.transpose_mul]
    rw [hsym, h12, Matrix.transpose_zero]
  have h22 : bl * blᵀ + br * brᵀ =
      ((2 * ℓ + 2 : ℕ) : ℤ) • (1 : Matrix (Fin ℓ ⊕ Fin ℓ) (Fin ℓ ⊕ Fin ℓ) ℤ) := by
    rw [hbl_t, hbr_t]
    simp only [bl, br, tr, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    have hcr : cOnes * rOnes = Matrix.of (fun _ _ : Fin ℓ ↦ (1 : ℤ)) :=
      replicateCol_one_mul_replicateRow_one
    have hcomm1 : cA * cB + -(cB * cA) = 0 := by
      rw [Matrix.rowCirculant_mul_comm (normalizeSumOne a) (normalizeSumOne b), add_neg_cancel]
    have hcomm2 : cBᵀ * cAᵀ + -(cAᵀ * cBᵀ) = 0 := by
      rw [transpose_rowCirculant_eq_neg, transpose_rowCirculant_eq_neg,
        Matrix.rowCirculant_mul_comm, add_neg_cancel]
    have hdiag1 : (cOnes * rOnes + cOnes * rOnes) + (cA * cAᵀ + cB * cBᵀ) =
        ((2 * ℓ + 2 : ℕ) : ℤ) • (1 : Matrix (Fin ℓ) (Fin ℓ) ℤ) := by
      rw [hcr, h.rowCirculant_mul_transpose_add]
      rw [← two_smul ℤ (Matrix.of (fun _ _ : Fin ℓ ↦ (1 : ℤ))), add_sub_cancel]
    have hdiag2 : (cOnes * rOnes + cOnes * rOnes) + (cBᵀ * cB + cAᵀ * cA) =
        ((2 * ℓ + 2 : ℕ) : ℤ) • (1 : Matrix (Fin ℓ) (Fin ℓ) ℤ) := by
      rw [transpose_rowCirculant_mul_self (normalizeSumOne a),
        transpose_rowCirculant_mul_self (normalizeSumOne b), add_comm (cB * cBᵀ) (cA * cAᵀ)]
      exact hdiag1
    rw [hcomm1, hcomm2, add_neg_cancel, add_zero, hdiag1, hdiag2]
    conv_rhs => rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]; simp only [smul_zero]
  rw [hdef, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, h11, h12, h21, h22]
  conv_rhs => rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]; simp only [smul_zero]

/-- The block matrix `twoCirculantBlock a b` is an integer Hadamard matrix whenever `(a, b)` is a
Legendre pair. -/
theorem IsLegendrePair.isHadamard_twoCirculantBlock {a b : Fin ℓ → ℤ} (h : IsLegendrePair a b) :
    (twoCirculantBlock a b).IsHadamard := by
  refine Matrix.IsHadamard.of_mul_conjTranspose
    (fun i j ↦ Unitary.mem_iff_eq_one_or_eq_neg_one.mpr
      (twoCirculantBlock_apply_eq_one_or_neg_one h i j))
    ?_ ?_
  · rw [Matrix.conjTranspose_eq_transpose_of_trivial, twoCirculantBlock_mul_transpose h]
    congr 1
    simp only [Fintype.card_sum, Fintype.card_fin]
    push_cast
    ring
  · have hpos : (0 : ℤ) < Fintype.card ((Fin 1 ⊕ Fin 1) ⊕ (Fin ℓ ⊕ Fin ℓ)) := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    exact IsRegular.of_ne_zero hpos.ne'

/-- Every entry of `twoCirculantHadamard a b` is `1` or `-1` when `(a, b)` is a Legendre pair. -/
theorem IsLegendrePair.twoCirculantHadamard_apply_eq_one_or_neg_one {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (i j : Fin (2 * ℓ + 2)) :
    twoCirculantHadamard a b i j = 1 ∨ twoCirculantHadamard a b i j = -1 := by
  rw [twoCirculantHadamard_apply]
  exact twoCirculantBlock_apply_eq_one_or_neg_one h _ _

/-- `twoCirculantHadamard a b` is an integer Hadamard matrix of order `2 * ℓ + 2` for every
Legendre pair `(a, b)` of length `ℓ`. -/
theorem IsLegendrePair.isHadamard_twoCirculantHadamard {a b : Fin ℓ → ℤ} (h : IsLegendrePair a b) :
    (twoCirculantHadamard a b).IsHadamard :=
  h.isHadamard_twoCirculantBlock.reindex (finTwoAddTwoMulEquiv ℓ).symm (finTwoAddTwoMulEquiv ℓ).symm

/-- `twoCirculantHadamard a b` is a binary Hadamard matrix (`Combinatorics.IsBinaryHadamard`)
for every Legendre pair `(a, b)` of length `ℓ`. -/
theorem IsLegendrePair.isBinaryHadamard_twoCirculantHadamard {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) : Combinatorics.IsBinaryHadamard (twoCirculantHadamard a b) :=
  Combinatorics.isBinaryHadamard_int_iff.mpr h.isHadamard_twoCirculantHadamard

/-- Row orthogonality `H * Hᵀ = (2 * ℓ + 2) • I` for `H = twoCirculantHadamard a b`. -/
theorem IsLegendrePair.twoCirculantHadamard_mul_transpose {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) :
    twoCirculantHadamard a b * (twoCirculantHadamard a b)ᵀ =
      ((2 * ℓ + 2 : ℕ) : ℤ) • (1 : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℤ) := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    h.isHadamard_twoCirculantHadamard.mul_conjTranspose

/-- Column orthogonality `Hᵀ * H = (2 * ℓ + 2) • I` for `H = twoCirculantHadamard a b`. -/
theorem IsLegendrePair.transpose_mul_twoCirculantHadamard {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) :
    (twoCirculantHadamard a b)ᵀ * twoCirculantHadamard a b =
      ((2 * ℓ + 2 : ℕ) : ℤ) • (1 : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℤ) := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    h.isHadamard_twoCirculantHadamard.conjTranspose_mul

/-- Scalar-ring transport: mapping `twoCirculantHadamard a b` via `Int.cast : ℤ → R` yields a
`Combinatorics.IsBinaryHadamard` matrix over any `[Ring R] [StarRing R]` (in particular `ℤ`,
`ℚ`, `ℝ`, and `ℂ`). -/
theorem IsLegendrePair.isBinaryHadamard_twoCirculantHadamard_map {R : Type*} [Ring R] [StarRing R]
    {a b : Fin ℓ → ℤ} (h : IsLegendrePair a b) :
    Combinatorics.IsBinaryHadamard ((twoCirculantHadamard a b).map (Int.cast : ℤ → R)) :=
  h.isBinaryHadamard_twoCirculantHadamard.map_intCast

/-- Scalar-ring transport: mapping `twoCirculantHadamard a b` via `Int.castRingHom R` yields a
Hadamard matrix over any `[Ring R] [StarRing R]` (in particular `ℤ`, `ℚ`, `ℝ`, and `ℂ`). -/
theorem IsLegendrePair.isHadamard_twoCirculantHadamard_map {R : Type*} [Ring R] [StarRing R]
    {a b : Fin ℓ → ℤ} (h : IsLegendrePair a b) :
    ((twoCirculantHadamard a b).map (Int.castRingHom R)).IsHadamard := by
  have hb := (h.isBinaryHadamard_twoCirculantHadamard_map (R := R)).isHadamard
  simpa [Int.coe_castRingHom] using hb

/-- Existence corollary: any Legendre pair of length `ℓ` gives a Hadamard matrix of order
`2 * ℓ + 2`. -/
theorem IsLegendrePair.exists_isHadamard {a b : Fin ℓ → ℤ} (h : IsLegendrePair a b) :
    ∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℤ, H.IsHadamard :=
  ⟨twoCirculantHadamard a b, h.isHadamard_twoCirculantHadamard⟩

/-- Concrete positive order-`4` Hadamard witness from the length-`1` Legendre pair
`(![1], ![1])`. -/
theorem isHadamard_twoCirculantHadamard_fin_one :
    (twoCirculantHadamard (![1] : Fin 1 → ℤ) ![1]).IsHadamard :=
  isLegendrePair_fin_one.isHadamard_twoCirculantHadamard

/-- Concrete positive order-`8` Hadamard witness from the length-`3` Legendre pair
`(![1, 1, -1], ![1, 1, -1])`. -/
theorem isHadamard_twoCirculantHadamard_fin_three :
    (twoCirculantHadamard (![1, 1, -1] : Fin 3 → ℤ) ![1, 1, -1]).IsHadamard :=
  isLegendrePair_fin_three.isHadamard_twoCirculantHadamard

/-- Negative witness: the all-ones pair `(![1, 1, 1], ![1, 1, 1])` does not produce a Hadamard
matrix (its core entries equal `3 ∉ {-1, +1}`). -/
theorem not_isHadamard_twoCirculantHadamard_all_ones_fin_three :
    ¬ (twoCirculantHadamard (![1, 1, 1] : Fin 3 → ℤ) ![1, 1, 1]).IsHadamard := by
  intro hH
  have hmem := Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem 2 2)
  have heval : twoCirculantHadamard (![1, 1, 1] : Fin 3 → ℤ) ![1, 1, 1] 2 2 = 3 := by
    have h2 : (2 : Fin 8) = ⟨2 + (0 : Fin 3).val, by omega⟩ := rfl
    rw [h2, twoCirculantHadamard_apply, finTwoAddTwoMulEquiv_two_add, twoCirculantBlock_apply₂₂,
      Matrix.fromBlocks_apply₁₁, Matrix.rowCirculant_apply, normalizeSumOne_apply,
      powerSumOne_fin_three]
    simp
  omega

/-- Negative witness: the sum-one sign-sequence pair `(![1, 1, 1, -1, -1], ![1, 1, 1, -1, -1])`
has all entries of `twoCirculantHadamard` in `{-1, +1}`, yet fails orthogonality because it is not
a Legendre pair. -/
theorem not_isHadamard_twoCirculantHadamard_fin_five :
    ¬ (twoCirculantHadamard (![1, 1, 1, -1, -1] : Fin 5 → ℤ) ![1, 1, 1, -1, -1]).IsHadamard := by
  intro hH
  have horth :
      (twoCirculantHadamard (![1, 1, 1, -1, -1] : Fin 5 → ℤ) ![1, 1, 1, -1, -1] *
        (twoCirculantHadamard (![1, 1, 1, -1, -1] : Fin 5 → ℤ) ![1, 1, 1, -1, -1])ᴴ) 3 2 = 0 := by
    simpa [Matrix.one_apply] using congrFun (congrFun hH.mul_conjTranspose 3) 2
  have hp1 : powerSumOne (![1, 1, 1, -1, -1] : Fin 5 → ℤ) = 1 := by
    rw [powerSumOne_def, Fin.sum_univ_five]
    decide
  have heval :
      (twoCirculantHadamard (![1, 1, 1, -1, -1] : Fin 5 → ℤ) ![1, 1, 1, -1, -1] *
        (twoCirculantHadamard (![1, 1, 1, -1, -1] : Fin 5 → ℤ) ![1, 1, 1, -1, -1])ᴴ) 3 2 = 4 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, twoCirculantHadamard_def]
    change
      ((twoCirculantBlock (![1, 1, 1, -1, -1] : Fin 5 → ℤ) ![1, 1, 1, -1, -1]).submatrix
          (finTwoAddTwoMulEquiv 5) (finTwoAddTwoMulEquiv 5) *
        ((twoCirculantBlock (![1, 1, 1, -1, -1] : Fin 5 → ℤ) ![1, 1, 1, -1, -1]).submatrix
            (finTwoAddTwoMulEquiv 5) (finTwoAddTwoMulEquiv 5))ᵀ) 3 2 = 4
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_apply]
    have h3 : (3 : Fin 12) = ⟨2 + (1 : Fin 5).val, by omega⟩ := rfl
    have h2 : (2 : Fin 12) = ⟨2 + (0 : Fin 5).val, by omega⟩ := rfl
    rw [h3, h2, finTwoAddTwoMulEquiv_two_add, finTwoAddTwoMulEquiv_two_add]
    rw [twoCirculantBlock_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_apply₂₂]
    simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.transpose_replicateCol, replicateCol_one_mul_replicateRow_one, Matrix.add_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.of_apply, rowCirculant_mul_transpose_apply]
    have hnorm : normalizeSumOne (![1, 1, 1, -1, -1] : Fin 5 → ℤ) = ![1, 1, 1, -1, -1] := by
      funext i
      rw [normalizeSumOne_apply, hp1, one_mul]
    rw [hnorm]
    have hpaf : paf (![1, 1, 1, -1, -1] : Fin 5 → ℤ) 1 = 1 := by
      rw [paf_def, Fin.sum_univ_five]
      decide
    have hmod : ((1 : Fin 5).val + 5 - (0 : Fin 5).val) % 5 = 1 := rfl
    rw [hmod, hpaf]
    decide
  omega

end TwoCirculantHadamard

end PeriodicSeq
