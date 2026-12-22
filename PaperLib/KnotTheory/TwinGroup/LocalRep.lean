module

public import PaperLib.RepresentationTheory.Rep.MatrixRepresentation
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import TauCeti.RepresentationTheory.Irreducible

/-!
# Two-Local Matrix Block Representations

This module develops $2$-local matrix block embeddings into `Matrix (Fin n) (Fin n) R` and
`Matrix.GeneralLinearGroup (Fin n) R`, together with homogeneous $2$-local group representations,
diagonal gauge conjugation, and irreducibility criteria over fields.

## Main declarations

* `Matrix.blockTwo`, `Matrix.blockTwo_def`, `Matrix.blockTwoMonoidHom`,
  `Matrix.GeneralLinearGroup.blockTwo`, `Matrix.GeneralLinearGroup.coe_blockTwo`: embedding of
  `2 × 2` matrices and `GL (Fin 2) R` into the adjacent $2 \times 2$ block `{i, i + 1}` of
  `n × n` matrices, acting as the identity on all remaining coordinates.
* `Matrix.trace_blockTwo`, `Matrix.det_blockTwo`, `Matrix.mulVec_blockTwo_single`: trace,
  determinant, and standard-basis action formulas for `Matrix.blockTwo`.
* `Matrix.blockTwo_mul_blockTwo_comm`, `Matrix.GeneralLinearGroup.blockTwo_mul_comm`,
  `Matrix.blockTwo_adjacent_three_eq_iff`,
  `Matrix.GeneralLinearGroup.blockTwo_adjacent_three_eq_iff`: far-commutation identities for
  indices with `|i - j| ≥ 2` and explicit nine-equation polynomial characterizations of adjacent
  three-factor relations `B_i(M₁) B_{i+1}(N₁) B_i(K₁) = B_{i+1}(M₂) B_i(N₂) B_{i+1}(K₂)`.
* `Matrix.blockTwo_injective`, `Matrix.GeneralLinearGroup.blockTwo_injective`,
  `Matrix.extractTopLeftTwo`, `Matrix.extractTopLeftTwo_blockTwo`: injectivity and top-left
  $2 \times 2$ block extraction.
* `Matrix.gaugeTwo`, `Matrix.diagonal_pow_inv`,
  `Matrix.diagonal_pow_inv_mul_blockTwo_mul_diagonal_pow`, `Matrix.GeneralLinearGroup.gaugeDiag`,
  `Matrix.GeneralLinearGroup.gaugeDiag_inv_mul_blockTwo_mul_gaugeDiag`: diagonal gauge conjugation
  rescaling the off-diagonal entries of the $2 \times 2$ block by `y` and `y⁻¹`.
* `Representation.IsHomogeneousTwoLocalRep`, `Representation.isHomogeneousTwoLocalRep_def`,
  `Representation.isHomogeneousTwoLocalRep_iff`, `Representation.isHomogeneousTwoLocalRep_conj`,
  `Representation.isHomogeneousTwoLocalRep_conj_gaugeDiag`,
  `Representation.isIrreducibleMatrixRep_of_conj`,
  `Representation.isIrreducibleMatrixRep_iff_of_conj`: homogeneous $2$-local representations and
  their invariance under diagonal gauge and general linear conjugation.
* `Representation.not_isIrreducibleMatrixRep_of_common_eigenvector`,
  `Representation.isIrreducibleMatrixRep_of_span_basis`,
  `Representation.submodule_eq_top_of_mem_single_of_swap`,
  `Representation.exists_mem_single_of_diagonal`,
  `Representation.isIrreducibleMatrixRep_of_swap_and_diag_action`,
  `Representation.isIrreducibleMatrixRep_of_swap_and_diagonal`: reducibility from a common
  eigenvector (for `2 ≤ n`) and irreducibility criteria from standard-basis capture and adjacent
  swap actions.

## References

* Vaibhav Keshari, Taher I. Mayassi, Madeti Prabhakar, Mohamad N. Nasser, *Presentations and
  Representations of the Multi-Virtual Twin Group and Associated Subgroups*, arXiv:2605.13090
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-! ### Private support and summation helpers -/

private lemma sum_eq_add_of_ne_two {R : Type*} [AddCommMonoid R] {n : ℕ}
    {p₀ p₁ : Fin n} (hp : p₀ ≠ p₁) (f : Fin n → R)
    (hf : ∀ k : Fin n, k ≠ p₀ → k ≠ p₁ → f k = 0) :
    ∑ k : Fin n, f k = f p₀ + f p₁ := by
  rw [← Finset.sum_subset (Finset.subset_univ {p₀, p₁}) (fun k _ hk ↦
    hf k (fun h ↦ hk (by simp [h])) (fun h ↦ hk (by simp [h]))),
    Finset.sum_pair hp]

private lemma sum_eq_add_three_of_ne {R : Type*} [AddCommMonoid R] {n : ℕ}
    {p₀ p₁ p₂ : Fin n} (h₀₁ : p₀ ≠ p₁) (h₀₂ : p₀ ≠ p₂) (h₁₂ : p₁ ≠ p₂) (f : Fin n → R)
    (hf : ∀ k : Fin n, k ≠ p₀ → k ≠ p₁ → k ≠ p₂ → f k = 0) :
    ∑ k : Fin n, f k = f p₀ + f p₁ + f p₂ := by
  have hsub : ({p₀, p₁, p₂} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub (fun k _ hk ↦
    hf k (fun h ↦ hk (by simp [h])) (fun h ↦ hk (by simp [h])) (fun h ↦ hk (by simp [h])))]
  rw [Finset.sum_insert (by simp [h₀₁, h₀₂]), Finset.sum_pair h₁₂, add_assoc]

private lemma eq_add_fin_three {n i : ℕ} (hi : i + 2 < n) {r : Fin n}
    (hr : (r : ℕ) - i < 3 ∧ i ≤ (r : ℕ)) :
    ∃ a : Fin 3, r = ⟨i + a, by omega⟩ :=
  ⟨⟨(r : ℕ) - i, hr.1⟩, Fin.ext (by dsimp; omega)⟩

private lemma fin3_matrix_eq_iff {R : Type*} (A B : Matrix (Fin 3) (Fin 3) R) :
    A = B ↔
      A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 0 2 = B 0 2 ∧
      A 1 0 = B 1 0 ∧ A 1 1 = B 1 1 ∧ A 1 2 = B 1 2 ∧
      A 2 0 = B 2 0 ∧ A 2 1 = B 2 1 ∧ A 2 2 = B 2 2 := by
  refine ⟨fun h ↦ by subst h; simp, fun ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ ↦ ?_⟩
  ext a b
  fin_cases a <;> fin_cases b <;> assumption

/-! ### Two-local matrix block embedding -/

section Semiring

variable {R : Type*} [Semiring R]

/-- Place a `2 × 2` matrix `M` into the adjacent block `{⟨i, _⟩, ⟨i + 1, _⟩}` of an `n × n`
matrix, setting all remaining diagonal entries to `1` and all other off-diagonal entries to `0`. -/
def blockTwo (n : ℕ) (i : Fin (n - 1)) (M : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r s : Fin n ↦
    if (r : ℕ) = i ∧ (s : ℕ) = i then M 0 0
    else if (r : ℕ) = i ∧ (s : ℕ) = (i : ℕ) + 1 then M 0 1
    else if (r : ℕ) = (i : ℕ) + 1 ∧ (s : ℕ) = i then M 1 0
    else if (r : ℕ) = (i : ℕ) + 1 ∧ (s : ℕ) = (i : ℕ) + 1 then M 1 1
    else if r = s then 1 else 0

/-- Definitional expansion of `Matrix.blockTwo`. -/
theorem blockTwo_def (n : ℕ) (i : Fin (n - 1)) (M : Matrix (Fin 2) (Fin 2) R) :
    blockTwo n i M = Matrix.of fun r s : Fin n ↦
      if (r : ℕ) = i ∧ (s : ℕ) = i then M 0 0
      else if (r : ℕ) = i ∧ (s : ℕ) = (i : ℕ) + 1 then M 0 1
      else if (r : ℕ) = (i : ℕ) + 1 ∧ (s : ℕ) = i then M 1 0
      else if (r : ℕ) = (i : ℕ) + 1 ∧ (s : ℕ) = (i : ℕ) + 1 then M 1 1
      else if r = s then 1 else 0 := rfl

@[simp]
theorem blockTwo_apply_self {n : ℕ} (i : Fin (n - 1)) (M : Matrix (Fin 2) (Fin 2) R)
    (hi : (i : ℕ) < n := by omega) :
    blockTwo n i M ⟨i, hi⟩ ⟨i, hi⟩ = M 0 0 := by
  simp [blockTwo]

@[simp]
theorem blockTwo_apply_succ {n : ℕ} (i : Fin (n - 1)) (M : Matrix (Fin 2) (Fin 2) R)
    (hi : (i : ℕ) + 1 < n := by omega) :
    blockTwo n i M ⟨(i : ℕ) + 1, hi⟩ ⟨(i : ℕ) + 1, hi⟩ = M 1 1 := by
  simp [blockTwo]

@[simp]
theorem blockTwo_apply_self_succ {n : ℕ} (i : Fin (n - 1)) (M : Matrix (Fin 2) (Fin 2) R)
    (hi₀ : (i : ℕ) < n := by omega) (hi₁ : (i : ℕ) + 1 < n := by omega) :
    blockTwo n i M ⟨i, hi₀⟩ ⟨(i : ℕ) + 1, hi₁⟩ = M 0 1 := by
  simp [blockTwo]

@[simp]
theorem blockTwo_apply_succ_self {n : ℕ} (i : Fin (n - 1)) (M : Matrix (Fin 2) (Fin 2) R)
    (hi₀ : (i : ℕ) < n := by omega) (hi₁ : (i : ℕ) + 1 < n := by omega) :
    blockTwo n i M ⟨(i : ℕ) + 1, hi₁⟩ ⟨i, hi₀⟩ = M 1 0 := by
  simp [blockTwo]

/-- Entry evaluation of `Matrix.blockTwo` when row `r` lies outside `{i, i + 1}`. -/
theorem blockTwo_apply_of_left_ne {n : ℕ} (i : Fin (n - 1)) (M : Matrix (Fin 2) (Fin 2) R)
    {r s : Fin n} (hr : (r : ℕ) ≠ i ∧ (r : ℕ) ≠ (i : ℕ) + 1) :
    blockTwo n i M r s = if r = s then 1 else 0 := by
  simp [blockTwo, hr.1, hr.2]

/-- Entry evaluation of `Matrix.blockTwo` when column `s` lies outside `{i, i + 1}`. -/
theorem blockTwo_apply_of_right_ne {n : ℕ} (i : Fin (n - 1)) (M : Matrix (Fin 2) (Fin 2) R)
    {r s : Fin n} (hs : (s : ℕ) ≠ i ∧ (s : ℕ) ≠ (i : ℕ) + 1) :
    blockTwo n i M r s = if r = s then 1 else 0 := by
  simp [blockTwo, hs.1, hs.2]

/-- Entry evaluation of `Matrix.blockTwo` when both indices lie outside `{i, i + 1}`. -/
theorem blockTwo_apply_of_ne {n : ℕ} (i : Fin (n - 1)) (M : Matrix (Fin 2) (Fin 2) R)
    {r s : Fin n} (hr : (r : ℕ) ≠ i ∧ (r : ℕ) ≠ (i : ℕ) + 1)
    (_hs : (s : ℕ) ≠ i ∧ (s : ℕ) ≠ (i : ℕ) + 1) :
    blockTwo n i M r s = if r = s then 1 else 0 :=
  blockTwo_apply_of_left_ne i M hr

private lemma blockTwo_apply_of_val_eq_self {n : ℕ} (i : Fin (n - 1))
    (M : Matrix (Fin 2) (Fin 2) R) {r s : Fin n} (hr : (r : ℕ) = i) (hs : (s : ℕ) = i) :
    blockTwo n i M r s = M 0 0 := by
  convert blockTwo_apply_self i M

private lemma blockTwo_apply_of_val_eq_succ {n : ℕ} (i : Fin (n - 1))
    (M : Matrix (Fin 2) (Fin 2) R) {r s : Fin n}
    (hr : (r : ℕ) = (i : ℕ) + 1) (hs : (s : ℕ) = (i : ℕ) + 1) :
    blockTwo n i M r s = M 1 1 := by
  convert blockTwo_apply_succ i M

private lemma blockTwo_apply_of_val_eq_self_succ {n : ℕ} (i : Fin (n - 1))
    (M : Matrix (Fin 2) (Fin 2) R) {r s : Fin n}
    (hr : (r : ℕ) = i) (hs : (s : ℕ) = (i : ℕ) + 1) :
    blockTwo n i M r s = M 0 1 := by
  convert blockTwo_apply_self_succ i M

private lemma blockTwo_apply_of_val_eq_succ_self {n : ℕ} (i : Fin (n - 1))
    (M : Matrix (Fin 2) (Fin 2) R) {r s : Fin n}
    (hr : (r : ℕ) = (i : ℕ) + 1) (hs : (s : ℕ) = i) :
    blockTwo n i M r s = M 1 0 := by
  convert blockTwo_apply_succ_self i M

private lemma ext_blockTwo {n : ℕ} (i : Fin (n - 1)) (M : Matrix (Fin 2) (Fin 2) R)
    (A : Matrix (Fin n) (Fin n) R)
    (h00 : A ⟨i, by omega⟩ ⟨i, by omega⟩ = M 0 0)
    (h01 : A ⟨i, by omega⟩ ⟨(i : ℕ) + 1, by omega⟩ = M 0 1)
    (h10 : A ⟨(i : ℕ) + 1, by omega⟩ ⟨i, by omega⟩ = M 1 0)
    (h11 : A ⟨(i : ℕ) + 1, by omega⟩ ⟨(i : ℕ) + 1, by omega⟩ = M 1 1)
    (hout : ∀ r s : Fin n,
      ((r : ℕ) ≠ i ∧ (r : ℕ) ≠ (i : ℕ) + 1) ∨ ((s : ℕ) ≠ i ∧ (s : ℕ) ≠ (i : ℕ) + 1) →
      A r s = if r = s then 1 else 0) :
    A = blockTwo n i M := by
  ext r s
  by_cases hr0 : (r : ℕ) = i <;> by_cases hr1 : (r : ℕ) = (i : ℕ) + 1
  · omega
  · by_cases hs0 : (s : ℕ) = i <;> by_cases hs1 : (s : ℕ) = (i : ℕ) + 1
    · omega
    · rw [blockTwo_apply_of_val_eq_self i M hr0 hs0]
      convert h00
    · rw [blockTwo_apply_of_val_eq_self_succ i M hr0 hs1]
      convert h01
    · rw [blockTwo_apply_of_right_ne i M ⟨hs0, hs1⟩]
      exact hout r s (Or.inr ⟨hs0, hs1⟩)
  · by_cases hs0 : (s : ℕ) = i <;> by_cases hs1 : (s : ℕ) = (i : ℕ) + 1
    · omega
    · rw [blockTwo_apply_of_val_eq_succ_self i M hr1 hs0]
      convert h10
    · rw [blockTwo_apply_of_val_eq_succ i M hr1 hs1]
      convert h11
    · rw [blockTwo_apply_of_right_ne i M ⟨hs0, hs1⟩]
      exact hout r s (Or.inr ⟨hs0, hs1⟩)
  · rw [blockTwo_apply_of_left_ne i M ⟨hr0, hr1⟩]
    exact hout r s (Or.inl ⟨hr0, hr1⟩)

private lemma blockTwo_apply_self_of_ne {n : ℕ} (i : Fin (n - 1))
    (M : Matrix (Fin 2) (Fin 2) R) {r : Fin n}
    (hr : (r : ℕ) ≠ i ∧ (r : ℕ) ≠ (i : ℕ) + 1) :
    blockTwo n i M r r = 1 := by
  rw [blockTwo_apply_of_left_ne i M hr]
  simp

private lemma blockTwo_apply_zero_of_left_ne {n : ℕ} (i : Fin (n - 1))
    (M : Matrix (Fin 2) (Fin 2) R) {r s : Fin n}
    (hr : (r : ℕ) ≠ i ∧ (r : ℕ) ≠ (i : ℕ) + 1) (hrs : r ≠ s) :
    blockTwo n i M r s = 0 := by
  rw [blockTwo_apply_of_left_ne i M hr]
  simp [hrs]

private lemma blockTwo_apply_zero_of_right_ne {n : ℕ} (i : Fin (n - 1))
    (M : Matrix (Fin 2) (Fin 2) R) {r s : Fin n}
    (hs : (s : ℕ) ≠ i ∧ (s : ℕ) ≠ (i : ℕ) + 1) (hrs : r ≠ s) :
    blockTwo n i M r s = 0 := by
  rw [blockTwo_apply_of_right_ne i M hs]
  simp [hrs]

/-- Embedding the `2 × 2` identity matrix via `Matrix.blockTwo` gives the `n × n` identity. -/
@[simp]
theorem blockTwo_one (n : ℕ) (i : Fin (n - 1)) :
    blockTwo n i (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  refine (ext_blockTwo i 1 1 ?_ ?_ ?_ ?_ ?_).symm
  · simp
  · simp [Fin.ext_iff]
  · simp [Fin.ext_iff]
  · simp
  · intro r s _
    simp [Matrix.one_apply]

/-- Embedding a product of `2 × 2` matrices via `Matrix.blockTwo` equals the product of their
embeddings. -/
theorem blockTwo_mul (n : ℕ) (i : Fin (n - 1)) (M N : Matrix (Fin 2) (Fin 2) R) :
    blockTwo n i (M * N) = blockTwo n i M * blockTwo n i N := by
  symm
  have hi0 : (i : ℕ) < n := by omega
  have hi1 : (i : ℕ) + 1 < n := by omega
  let p₀ : Fin n := ⟨i, hi0⟩
  let p₁ : Fin n := ⟨(i : ℕ) + 1, hi1⟩
  have hp : p₀ ≠ p₁ := by simp [p₀, p₁, Fin.ext_iff]
  have hmul_in : ∀ r s : Fin n, ((r : ℕ) = i ∨ (r : ℕ) = (i : ℕ) + 1) →
      (blockTwo n i M * blockTwo n i N) r s =
        blockTwo n i M r p₀ * blockTwo n i N p₀ s +
          blockTwo n i M r p₁ * blockTwo n i N p₁ s := by
    intro r s hr
    rw [Matrix.mul_apply]
    refine sum_eq_add_of_ne_two hp _ fun k hk₀ hk₁ ↦ ?_
    have hk : (k : ℕ) ≠ i ∧ (k : ℕ) ≠ (i : ℕ) + 1 :=
      ⟨fun h ↦ hk₀ (Fin.ext h), fun h ↦ hk₁ (Fin.ext h)⟩
    have hrk : r ≠ k := by
      rcases hr with hr | hr <;> intro h <;> subst h <;> omega
    rw [blockTwo_apply_zero_of_right_ne i M hk hrk, zero_mul]
  refine ext_blockTwo i (M * N) (blockTwo n i M * blockTwo n i N) ?_ ?_ ?_ ?_ ?_
  · rw [hmul_in p₀ p₀ (Or.inl rfl)]
    simp [p₀, p₁, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hmul_in p₀ p₁ (Or.inl rfl)]
    simp [p₀, p₁, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hmul_in p₁ p₀ (Or.inr rfl)]
    simp [p₀, p₁, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hmul_in p₁ p₁ (Or.inr rfl)]
    simp [p₀, p₁, Matrix.mul_apply, Fin.sum_univ_two]
  · intro r s hrs
    rw [Matrix.mul_apply]
    rcases hrs with hr | hs
    · rw [Finset.sum_eq_single r (fun k _ hkr ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
      · rw [blockTwo_apply_self_of_ne i M hr, one_mul, blockTwo_apply_of_left_ne i N hr]
      · rw [blockTwo_apply_zero_of_left_ne i M hr hkr.symm, zero_mul]
    · rw [Finset.sum_eq_single s (fun k _ hks ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
      · rw [blockTwo_apply_self_of_ne i N hs, mul_one, blockTwo_apply_of_right_ne i M hs]
      · rw [blockTwo_apply_zero_of_right_ne i N hs hks, mul_zero]

/-- Product of two `Matrix.blockTwo` matrices at the same index `i`. -/
@[simp]
theorem blockTwo_mul_blockTwo (n : ℕ) (i : Fin (n - 1)) (M N : Matrix (Fin 2) (Fin 2) R) :
    blockTwo n i M * blockTwo n i N = blockTwo n i (M * N) :=
  (blockTwo_mul n i M N).symm

/-- Transposing `Matrix.blockTwo n i M` equals `Matrix.blockTwo n i Mᵀ`. -/
@[simp]
theorem blockTwo_transpose (n : ℕ) (i : Fin (n - 1)) (M : Matrix (Fin 2) (Fin 2) R) :
    (blockTwo n i M)ᵀ = blockTwo n i Mᵀ := by
  refine ext_blockTwo i Mᵀ (blockTwo n i M)ᵀ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simp
  · intro r s hrs
    rw [Matrix.transpose_apply]
    rcases hrs with hr | hs
    · rw [blockTwo_apply_of_right_ne i M hr]
      simp only [eq_comm]
    · rw [blockTwo_apply_of_left_ne i M hs]
      simp only [eq_comm]

/-- `Matrix.blockTwo n i` bundled as a multiplicative monoid homomorphism. -/
def blockTwoMonoidHom (n : ℕ) (i : Fin (n - 1)) :
    Matrix (Fin 2) (Fin 2) R →* Matrix (Fin n) (Fin n) R where
  toFun := blockTwo n i
  map_one' := blockTwo_one n i
  map_mul' := blockTwo_mul n i

@[simp]
theorem blockTwoMonoidHom_apply (n : ℕ) (i : Fin (n - 1)) (M : Matrix (Fin 2) (Fin 2) R) :
    blockTwoMonoidHom n i M = blockTwo n i M := rfl

/-- Trace of a `2`-local block matrix: `trace (blockTwo n i M) = trace M + (n - 2)`. -/
@[simp]
theorem trace_blockTwo (n : ℕ) (i : Fin (n - 1)) (M : Matrix (Fin 2) (Fin 2) R) :
    Matrix.trace (blockTwo n i M) = Matrix.trace M + ((n - 2 : ℕ) : R) := by
  have hi0 : (i : ℕ) < n := by omega
  have hi1 : (i : ℕ) + 1 < n := by omega
  let p₀ : Fin n := ⟨i, hi0⟩
  let p₁ : Fin n := ⟨(i : ℕ) + 1, hi1⟩
  have hp : p₀ ≠ p₁ := by simp [p₀, p₁, Fin.ext_iff]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  have hp₀ : p₀ ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  rw [← Finset.add_sum_erase Finset.univ _ hp₀]
  have hp₁ : p₁ ∈ (Finset.univ : Finset (Fin n)).erase p₀ :=
    Finset.mem_erase.mpr ⟨hp.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase ((Finset.univ : Finset (Fin n)).erase p₀) _ hp₁]
  have hrest : ∑ x ∈ ((Finset.univ : Finset (Fin n)).erase p₀).erase p₁,
      blockTwo n i M x x = ((n - 2 : ℕ) : R) := by
    have hsum : ∑ x ∈ ((Finset.univ : Finset (Fin n)).erase p₀).erase p₁,
        blockTwo n i M x x =
        ∑ _x ∈ ((Finset.univ : Finset (Fin n)).erase p₀).erase p₁, (1 : R) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hx
      have hx' : (x : ℕ) ≠ i ∧ (x : ℕ) ≠ (i : ℕ) + 1 :=
        ⟨fun h ↦ hx.2.1 (Fin.ext h), fun h ↦ hx.1 (Fin.ext h)⟩
      exact blockTwo_apply_self_of_ne i M hx'
    have hsub : n - 1 - 1 = n - 2 := by omega
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem hp₁, Finset.card_erase_of_mem hp₀, Finset.card_fin, hsub]
  rw [hrest]
  have h00 : blockTwo n i M p₀ p₀ = M 0 0 := blockTwo_apply_self i M hi0
  have h11 : blockTwo n i M p₁ p₁ = M 1 1 := blockTwo_apply_succ i M hi1
  rw [h00, h11, ← add_assoc, ← Matrix.trace_fin_two]

/-- Action of `Matrix.blockTwo n i M` on a standard basis vector `Pi.single r (1 : R)`. -/
theorem mulVec_blockTwo_single {n : ℕ} (i : Fin (n - 1)) (M : Matrix (Fin 2) (Fin 2) R)
    (r : Fin n) :
    blockTwo n i M *ᵥ Pi.single r (1 : R) =
      if (r : ℕ) = i then
        M 0 0 • Pi.single ⟨i, by omega⟩ 1 + M 1 0 • Pi.single ⟨(i : ℕ) + 1, by omega⟩ 1
      else if (r : ℕ) = (i : ℕ) + 1 then
        M 0 1 • Pi.single ⟨i, by omega⟩ 1 + M 1 1 • Pi.single ⟨(i : ℕ) + 1, by omega⟩ 1
      else Pi.single r (1 : R) := by
  ext s
  rw [Matrix.mulVec_single]
  simp only [MulOpposite.op_one, one_smul, Matrix.col_apply]
  split_ifs with hr0 hr1
  · by_cases hs0 : (s : ℕ) = i <;> by_cases hs1 : (s : ℕ) = (i : ℕ) + 1
    · omega
    · have hs' : s = ⟨i, by omega⟩ := Fin.ext hs0
      rw [hs']
      simp [blockTwo, hr0, Fin.ext_iff]
    · have hs' : s = ⟨(i : ℕ) + 1, by omega⟩ := Fin.ext hs1
      rw [hs']
      simp [blockTwo, hr0, Fin.ext_iff]
    · have hs₀' : s ≠ ⟨i, by omega⟩ := fun h ↦ hs0 (congrArg Fin.val h)
      have hs₁' : s ≠ ⟨(i : ℕ) + 1, by omega⟩ := fun h ↦ hs1 (congrArg Fin.val h)
      have hsr : s ≠ r := by
        rintro rfl
        exact hs0 hr0
      rw [blockTwo_apply_zero_of_left_ne i M ⟨hs0, hs1⟩ hsr]
      simp [hs₀', hs₁']
  · by_cases hs0 : (s : ℕ) = i <;> by_cases hs1 : (s : ℕ) = (i : ℕ) + 1
    · omega
    · have hs' : s = ⟨i, by omega⟩ := Fin.ext hs0
      rw [hs']
      simp [blockTwo, hr1, Fin.ext_iff]
    · have hs' : s = ⟨(i : ℕ) + 1, by omega⟩ := Fin.ext hs1
      rw [hs']
      simp [blockTwo, hr1, Fin.ext_iff]
    · have hs₀' : s ≠ ⟨i, by omega⟩ := fun h ↦ hs0 (congrArg Fin.val h)
      have hs₁' : s ≠ ⟨(i : ℕ) + 1, by omega⟩ := fun h ↦ hs1 (congrArg Fin.val h)
      have hsr : s ≠ r := by
        rintro rfl
        exact hs1 hr1
      rw [blockTwo_apply_zero_of_left_ne i M ⟨hs0, hs1⟩ hsr]
      simp [hs₀', hs₁']
  · rw [blockTwo_apply_of_right_ne i M ⟨hr0, hr1⟩]
    by_cases hsr : s = r
    · subst hsr
      simp
    · simp [hsr]

/-- Action of `Matrix.blockTwo n i M` on the `i`-th standard basis vector. -/
theorem mulVec_blockTwo_single_self {n : ℕ} (i : Fin (n - 1)) (M : Matrix (Fin 2) (Fin 2) R)
    (hi₀ : (i : ℕ) < n := by omega) (hi₁ : (i : ℕ) + 1 < n := by omega) :
    blockTwo n i M *ᵥ Pi.single ⟨i, hi₀⟩ (1 : R) =
      M 0 0 • Pi.single ⟨i, hi₀⟩ 1 + M 1 0 • Pi.single ⟨(i : ℕ) + 1, hi₁⟩ 1 := by
  rw [mulVec_blockTwo_single]
  simp

/-- Action of `Matrix.blockTwo n i M` on the `(i + 1)`-th standard basis vector. -/
theorem mulVec_blockTwo_single_succ {n : ℕ} (i : Fin (n - 1)) (M : Matrix (Fin 2) (Fin 2) R)
    (hi₀ : (i : ℕ) < n := by omega) (hi₁ : (i : ℕ) + 1 < n := by omega) :
    blockTwo n i M *ᵥ Pi.single ⟨(i : ℕ) + 1, hi₁⟩ (1 : R) =
      M 0 1 • Pi.single ⟨i, hi₀⟩ 1 + M 1 1 • Pi.single ⟨(i : ℕ) + 1, hi₁⟩ 1 := by
  rw [mulVec_blockTwo_single]
  simp

/-- Action of `Matrix.blockTwo n i M` on standard basis vectors outside `{i, i + 1}`. -/
theorem mulVec_blockTwo_single_of_ne {n : ℕ} (i : Fin (n - 1)) (M : Matrix (Fin 2) (Fin 2) R)
    {r : Fin n} (hr : (r : ℕ) ≠ i ∧ (r : ℕ) ≠ (i : ℕ) + 1) :
    blockTwo n i M *ᵥ Pi.single r (1 : R) = Pi.single r (1 : R) := by
  rw [mulVec_blockTwo_single]
  simp [hr.1, hr.2]

private lemma sum_mul_eq_of_row_single {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) (r s : Fin n)
    (hdiag : A r r = 1) (hoff : ∀ k : Fin n, k ≠ r → A r k = 0) :
    ∑ k : Fin n, A r k * B k s = B r s := by
  rw [Finset.sum_eq_single r (fun k _ hkr ↦ by rw [hoff k hkr, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h), hdiag, one_mul]

private lemma sum_mul_eq_of_col_single {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) (r s : Fin n)
    (hdiag : B s s = 1) (hoff : ∀ k : Fin n, k ≠ s → B k s = 0) :
    ∑ k : Fin n, A r k * B k s = A r s := by
  rw [Finset.sum_eq_single s (fun k _ hks ↦ by rw [hoff k hks, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h), hdiag, mul_one]

private lemma blockTwo_mul_blockTwo_comm_aux {n : ℕ} {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 2 ≤ j) (M N : Matrix (Fin 2) (Fin 2) R) :
    blockTwo n i M * blockTwo n j N = blockTwo n j N * blockTwo n i M := by
  ext r s
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hri : (r : ℕ) = i ∨ (r : ℕ) = (i : ℕ) + 1
  · have hrj : (r : ℕ) ≠ j ∧ (r : ℕ) ≠ (j : ℕ) + 1 := by
      rcases hri with h | h <;> omega
    rw [sum_mul_eq_of_row_single (blockTwo n j N) (blockTwo n i M) r s
      (blockTwo_apply_self_of_ne j N hrj)
      (fun k hkr ↦ blockTwo_apply_zero_of_left_ne j N hrj hkr.symm)]
    by_cases hsi : (s : ℕ) = i ∨ (s : ℕ) = (i : ℕ) + 1
    · have hsj : (s : ℕ) ≠ j ∧ (s : ℕ) ≠ (j : ℕ) + 1 := by
        rcases hsi with h | h <;> omega
      exact sum_mul_eq_of_col_single (blockTwo n i M) (blockTwo n j N) r s
        (blockTwo_apply_self_of_ne j N hsj)
        (fun k hks ↦ blockTwo_apply_zero_of_right_ne j N hsj hks)
    · push Not at hsi
      have hrs : r ≠ s := by
        rcases hri with h | h <;> intro heq <;> subst heq <;> omega
      rw [blockTwo_apply_zero_of_right_ne i M hsi hrs]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : (k : ℕ) = i ∨ (k : ℕ) = (i : ℕ) + 1
      · have hkj : (k : ℕ) ≠ j ∧ (k : ℕ) ≠ (j : ℕ) + 1 := by
          rcases hki with h | h <;> omega
        have hks : k ≠ s := by
          rcases hki with h | h <;> intro heq <;> subst heq <;> omega
        rw [blockTwo_apply_zero_of_left_ne j N hkj hks, mul_zero]
      · push Not at hki
        have hrk : r ≠ k := by
          rcases hri with h | h <;> intro heq <;> subst heq <;> omega
        rw [blockTwo_apply_zero_of_right_ne i M hki hrk, zero_mul]
  · push Not at hri
    rw [sum_mul_eq_of_row_single (blockTwo n i M) (blockTwo n j N) r s
      (blockTwo_apply_self_of_ne i M hri)
      (fun k hkr ↦ blockTwo_apply_zero_of_left_ne i M hri hkr.symm)]
    by_cases hrj : (r : ℕ) = j ∨ (r : ℕ) = (j : ℕ) + 1
    · by_cases hsi : (s : ℕ) = i ∨ (s : ℕ) = (i : ℕ) + 1
      · have hsj : (s : ℕ) ≠ j ∧ (s : ℕ) ≠ (j : ℕ) + 1 := by
          rcases hsi with h | h <;> omega
        have hrs : r ≠ s := by
          rcases hrj with h | h <;> intro heq <;> subst heq <;> omega
        rw [blockTwo_apply_zero_of_right_ne j N hsj hrs]
        symm
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hkj : (k : ℕ) = j ∨ (k : ℕ) = (j : ℕ) + 1
        · have hki : (k : ℕ) ≠ i ∧ (k : ℕ) ≠ (i : ℕ) + 1 := by
            rcases hkj with h | h <;> omega
          have hks : k ≠ s := by
            rcases hkj with h | h <;> intro heq <;> subst heq <;> omega
          rw [blockTwo_apply_zero_of_left_ne i M hki hks, mul_zero]
        · push Not at hkj
          have hrk : r ≠ k := by
            rcases hrj with h | h <;> intro heq <;> subst heq <;> omega
          rw [blockTwo_apply_zero_of_right_ne j N hkj hrk, zero_mul]
      · push Not at hsi
        exact (sum_mul_eq_of_col_single (R := R) (blockTwo n j N) (blockTwo n i M) r s
          (blockTwo_apply_self_of_ne i M hsi)
          (fun k hks ↦ blockTwo_apply_zero_of_right_ne i M hsi hks)).symm
    · push Not at hrj
      rw [sum_mul_eq_of_row_single (blockTwo n j N) (blockTwo n i M) r s
        (blockTwo_apply_self_of_ne j N hrj)
        (fun k hkr ↦ blockTwo_apply_zero_of_left_ne j N hrj hkr.symm),
        blockTwo_apply_of_left_ne j N hrj, blockTwo_apply_of_left_ne i M hri]

/-- Far commutation: `Matrix.blockTwo n i M` and `Matrix.blockTwo n j N` commute whenever
`i + 2 ≤ j` or `j + 2 ≤ i`. -/
theorem blockTwo_mul_blockTwo_comm {n : ℕ} {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) (M N : Matrix (Fin 2) (Fin 2) R) :
    blockTwo n i M * blockTwo n j N = blockTwo n j N * blockTwo n i M := by
  rcases hij with hij | hji
  · exact blockTwo_mul_blockTwo_comm_aux hij M N
  · exact (blockTwo_mul_blockTwo_comm_aux hji N M).symm

/-! ### Three-local block helper and adjacent three-factor braid equivalence -/

private def blockThree (n i : ℕ) (B : Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r s : Fin n ↦
    if hr : (r : ℕ) - i < 3 ∧ i ≤ (r : ℕ) then
      if hs : (s : ℕ) - i < 3 ∧ i ≤ (s : ℕ) then
        B ⟨(r : ℕ) - i, hr.1⟩ ⟨(s : ℕ) - i, hs.1⟩
      else 0
    else if r = s then 1 else 0

private lemma blockThree_apply_in {n : ℕ} (i : ℕ) (hi : i + 2 < n)
    (B : Matrix (Fin 3) (Fin 3) R) (a b : Fin 3) :
    blockThree n i B ⟨i + a, by omega⟩ ⟨i + b, by omega⟩ = B a b := by
  have ha : i + (a : ℕ) - i < 3 ∧ i ≤ i + (a : ℕ) := ⟨by omega, by omega⟩
  have hb : i + (b : ℕ) - i < 3 ∧ i ≤ i + (b : ℕ) := ⟨by omega, by omega⟩
  simp [blockThree, ha, hb]

private lemma blockThree_apply_of_left_ne {n : ℕ} (i : ℕ)
    (B : Matrix (Fin 3) (Fin 3) R) {r s : Fin n}
    (hr : ¬ ((r : ℕ) - i < 3 ∧ i ≤ (r : ℕ))) :
    blockThree n i B r s = if r = s then 1 else 0 := by
  simp [blockThree, hr]

private lemma blockThree_apply_of_right_ne {n : ℕ} (i : ℕ)
    (B : Matrix (Fin 3) (Fin 3) R) {r s : Fin n}
    (hs : ¬ ((s : ℕ) - i < 3 ∧ i ≤ (s : ℕ))) :
    blockThree n i B r s = if r = s then 1 else 0 := by
  by_cases hr : (r : ℕ) - i < 3 ∧ i ≤ (r : ℕ)
  · have hrs : r ≠ s := by
      intro h
      subst h
      exact hs hr
    simp [blockThree, hr, hs, hrs]
  · simp [blockThree, hr]

private lemma blockThree_mul {n : ℕ} (i : ℕ) (hi : i + 2 < n)
    (A B : Matrix (Fin 3) (Fin 3) R) :
    blockThree n i A * blockThree n i B = blockThree n i (A * B) := by
  let p₀ : Fin n := ⟨i + ((0 : Fin 3) : ℕ), by omega⟩
  let p₁ : Fin n := ⟨i + ((1 : Fin 3) : ℕ), by omega⟩
  let p₂ : Fin n := ⟨i + ((2 : Fin 3) : ℕ), by omega⟩
  have h₀₁ : p₀ ≠ p₁ := by simp [p₀, p₁, Fin.ext_iff]
  have h₀₂ : p₀ ≠ p₂ := by simp [p₀, p₂, Fin.ext_iff]
  have h₁₂ : p₁ ≠ p₂ := by simp [p₁, p₂, Fin.ext_iff]
  ext r s
  rw [Matrix.mul_apply]
  by_cases hr : (r : ℕ) - i < 3 ∧ i ≤ (r : ℕ)
  · by_cases hs : (s : ℕ) - i < 3 ∧ i ≤ (s : ℕ)
    · have hsum : ∑ k : Fin n, blockThree n i A r k * blockThree n i B k s =
          blockThree n i A r p₀ * blockThree n i B p₀ s +
          blockThree n i A r p₁ * blockThree n i B p₁ s +
          blockThree n i A r p₂ * blockThree n i B p₂ s := by
        refine sum_eq_add_three_of_ne h₀₁ h₀₂ h₁₂ _ fun k hk₀ hk₁ hk₂ ↦ ?_
        have hk : ¬ ((k : ℕ) - i < 3 ∧ i ≤ (k : ℕ)) := by
          rintro ⟨hk_lt, hk_ge⟩
          have hk0 : (k : ℕ) ≠ i + ((0 : Fin 3) : ℕ) := fun h ↦ hk₀ (Fin.ext h)
          have hk1 : (k : ℕ) ≠ i + ((1 : Fin 3) : ℕ) := fun h ↦ hk₁ (Fin.ext h)
          have hk2 : (k : ℕ) ≠ i + ((2 : Fin 3) : ℕ) := fun h ↦ hk₂ (Fin.ext h)
          omega
        have hrk : r ≠ k := by
          intro h
          subst h
          exact hk hr
        rw [blockThree_apply_of_right_ne i A hk]
        simp [hrk]
      rw [hsum]
      obtain ⟨a, ha⟩ := eq_add_fin_three hi hr
      obtain ⟨b, hb⟩ := eq_add_fin_three hi hs
      rw [ha, hb]
      simp only [p₀, p₁, p₂]
      rw [blockThree_apply_in i hi A a 0, blockThree_apply_in i hi B 0 b,
        blockThree_apply_in i hi A a 1, blockThree_apply_in i hi B 1 b,
        blockThree_apply_in i hi A a 2, blockThree_apply_in i hi B 2 b,
        blockThree_apply_in i hi (A * B) a b, Matrix.mul_apply, Fin.sum_univ_three]
    · rw [blockThree_apply_of_right_ne i (A * B) hs]
      rw [Finset.sum_eq_single s (fun k _ hks ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
      · rw [blockThree_apply_of_right_ne i B hs, blockThree_apply_of_right_ne i A hs]
        simp
      · rw [blockThree_apply_of_right_ne i B hs]
        simp [hks]
  · rw [blockThree_apply_of_left_ne i (A * B) hr]
    rw [Finset.sum_eq_single r (fun k _ hkr ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
    · rw [blockThree_apply_of_left_ne i A hr, blockThree_apply_of_left_ne i B hr]
      simp
    · rw [blockThree_apply_of_left_ne i A hr]
      simp [hkr.symm]

private lemma blockThree_injective {n : ℕ} (i : ℕ) (hi : i + 2 < n) :
    Function.Injective (blockThree (R := R) n i) := by
  intro A B hAB
  ext a b
  simpa only [blockThree_apply_in i hi] using
    congrArg (fun X : Matrix (Fin n) (Fin n) R ↦ X ⟨i + a, by omega⟩ ⟨i + b, by omega⟩) hAB

private def topLeftThree (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun a b : Fin 3 ↦
    if a = 0 then (if b = 0 then M 0 0 else if b = 1 then M 0 1 else 0)
    else if a = 1 then (if b = 0 then M 1 0 else if b = 1 then M 1 1 else 0)
    else if b = 2 then 1 else 0

private def botRightThree (N : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun a b : Fin 3 ↦
    if a = 0 then (if b = 0 then 1 else 0)
    else if a = 1 then (if b = 1 then N 0 0 else if b = 2 then N 0 1 else 0)
    else if b = 1 then N 1 0 else if b = 2 then N 1 1 else 0

private lemma blockTwo_eq_blockThree_topLeftThree {n : ℕ} (i : Fin (n - 1))
    (hi : (i : ℕ) + 2 < n) (M : Matrix (Fin 2) (Fin 2) R) :
    blockTwo n i M = blockThree n i (topLeftThree M) := by
  ext r s
  by_cases hr : (r : ℕ) - i < 3 ∧ i ≤ (r : ℕ)
  · by_cases hs : (s : ℕ) - i < 3 ∧ i ≤ (s : ℕ)
    · obtain ⟨a, ha⟩ := eq_add_fin_three hi hr
      obtain ⟨b, hb⟩ := eq_add_fin_three hi hs
      rw [ha, hb, blockThree_apply_in i hi]
      fin_cases a <;> fin_cases b <;> simp [blockTwo, topLeftThree]
    · have hs' : (s : ℕ) ≠ i ∧ (s : ℕ) ≠ (i : ℕ) + 1 := ⟨by omega, by omega⟩
      rw [blockTwo_apply_of_right_ne i M hs', blockThree_apply_of_right_ne i _ hs]
  · have hr' : (r : ℕ) ≠ i ∧ (r : ℕ) ≠ (i : ℕ) + 1 := ⟨by omega, by omega⟩
    rw [blockTwo_apply_of_left_ne i M hr', blockThree_apply_of_left_ne i _ hr]

private lemma blockTwo_succ_eq_blockThree_botRightThree {n : ℕ} {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 = j) (N : Matrix (Fin 2) (Fin 2) R) :
    blockTwo n j N = blockThree n i (botRightThree N) := by
  have hi : (i : ℕ) + 2 < n := by omega
  ext r s
  by_cases hr : (r : ℕ) - i < 3 ∧ (i : ℕ) ≤ (r : ℕ)
  · by_cases hs : (s : ℕ) - i < 3 ∧ (i : ℕ) ≤ (s : ℕ)
    · obtain ⟨a, ha⟩ := eq_add_fin_three hi hr
      obtain ⟨b, hb⟩ := eq_add_fin_three hi hs
      rw [ha, hb, blockThree_apply_in i hi]
      fin_cases a <;> fin_cases b <;>
        simp [blockTwo, botRightThree, ← hij, add_assoc]
    · have hs' : (s : ℕ) ≠ j ∧ (s : ℕ) ≠ (j : ℕ) + 1 := ⟨by omega, by omega⟩
      rw [blockTwo_apply_of_right_ne j N hs', blockThree_apply_of_right_ne i _ hs]
  · have hr' : (r : ℕ) ≠ j ∧ (r : ℕ) ≠ (j : ℕ) + 1 := ⟨by omega, by omega⟩
    rw [blockTwo_apply_of_left_ne j N hr', blockThree_apply_of_left_ne i _ hr]

/-- Adjacent three-factor braid equivalence for `Matrix.blockTwo`: when `(i : ℕ) + 1 = j`,
`blockTwo n i M₁ * blockTwo n j N₁ * blockTwo n i K₁ =
  blockTwo n j M₂ * blockTwo n i N₂ * blockTwo n j K₂`
holds if and only if the nine explicit polynomial entry equations hold. -/
theorem blockTwo_adjacent_three_eq_iff {n : ℕ} {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j)
    {M₁ N₁ K₁ M₂ N₂ K₂ : Matrix (Fin 2) (Fin 2) R} :
    blockTwo n i M₁ * blockTwo n j N₁ * blockTwo n i K₁ =
      blockTwo n j M₂ * blockTwo n i N₂ * blockTwo n j K₂ ↔
    M₁ 0 0 * K₁ 0 0 + M₁ 0 1 * N₁ 0 0 * K₁ 1 0 = N₂ 0 0 ∧
    M₁ 0 0 * K₁ 0 1 + M₁ 0 1 * N₁ 0 0 * K₁ 1 1 = N₂ 0 1 * K₂ 0 0 ∧
    M₁ 0 1 * N₁ 0 1 = N₂ 0 1 * K₂ 0 1 ∧
    M₁ 1 0 * K₁ 0 0 + M₁ 1 1 * N₁ 0 0 * K₁ 1 0 = M₂ 0 0 * N₂ 1 0 ∧
    M₁ 1 0 * K₁ 0 1 + M₁ 1 1 * N₁ 0 0 * K₁ 1 1 =
      M₂ 0 0 * N₂ 1 1 * K₂ 0 0 + M₂ 0 1 * K₂ 1 0 ∧
    M₁ 1 1 * N₁ 0 1 = M₂ 0 0 * N₂ 1 1 * K₂ 0 1 + M₂ 0 1 * K₂ 1 1 ∧
    N₁ 1 0 * K₁ 1 0 = M₂ 1 0 * N₂ 1 0 ∧
    N₁ 1 0 * K₁ 1 1 = M₂ 1 0 * N₂ 1 1 * K₂ 0 0 + M₂ 1 1 * K₂ 1 0 ∧
    N₁ 1 1 = M₂ 1 0 * N₂ 1 1 * K₂ 0 1 + M₂ 1 1 * K₂ 1 1 := by
  have hi : (i : ℕ) + 2 < n := by omega
  rw [blockTwo_eq_blockThree_topLeftThree i hi M₁,
    blockTwo_succ_eq_blockThree_botRightThree hij N₁,
    blockTwo_eq_blockThree_topLeftThree i hi K₁,
    blockTwo_succ_eq_blockThree_botRightThree hij M₂,
    blockTwo_eq_blockThree_topLeftThree i hi N₂,
    blockTwo_succ_eq_blockThree_botRightThree hij K₂,
    blockThree_mul i hi, blockThree_mul i hi, blockThree_mul i hi, blockThree_mul i hi,
    (blockThree_injective i hi).eq_iff, fin3_matrix_eq_iff]
  simp [Matrix.mul_apply, Fin.sum_univ_three, topLeftThree, botRightThree]

/-- `Matrix.blockTwo n i` is injective for every `i : Fin (n - 1)`. -/
theorem blockTwo_injective {n : ℕ} (i : Fin (n - 1)) :
    Function.Injective (blockTwo (R := R) n i) := by
  intro M N hMN
  ext a b
  have hi0 : (i : ℕ) < n := by omega
  have hi1 : (i : ℕ) + 1 < n := by omega
  fin_cases a <;> fin_cases b
  · simpa only [Fin.zero_eta, Fin.isValue, hi0, blockTwo_apply_self] using
      congrArg (fun A : Matrix (Fin n) (Fin n) R ↦ A ⟨i, hi0⟩ ⟨i, hi0⟩) hMN
  · simpa only [Fin.zero_eta, Fin.isValue, Fin.mk_one, hi0, hi1, blockTwo_apply_self_succ] using
      congrArg (fun A : Matrix (Fin n) (Fin n) R ↦ A ⟨i, hi0⟩ ⟨(i : ℕ) + 1, hi1⟩) hMN
  · simpa only [Fin.mk_one, Fin.isValue, Fin.zero_eta, hi0, hi1, blockTwo_apply_succ_self] using
      congrArg (fun A : Matrix (Fin n) (Fin n) R ↦ A ⟨(i : ℕ) + 1, hi1⟩ ⟨i, hi0⟩) hMN
  · simpa only [Fin.mk_one, Fin.isValue, hi1, blockTwo_apply_succ] using
      congrArg (fun A : Matrix (Fin n) (Fin n) R ↦
        A ⟨(i : ℕ) + 1, hi1⟩ ⟨(i : ℕ) + 1, hi1⟩) hMN

end Semiring

section ExtractTopLeftTwo

/-- Extract the top-left `2 × 2` block of an `n × n` matrix (returning `0` when `n < 2`). -/
def extractTopLeftTwo {R : Type*} [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin 2) (Fin 2) R :=
  if h : 2 ≤ n then
    Matrix.of fun a b : Fin 2 ↦ A (Fin.castLE h a) (Fin.castLE h b)
  else 0

/-- Extracting the top-left `2 × 2` block from `Matrix.blockTwo n ⟨0, hn⟩ M` recovers `M`. -/
@[simp]
theorem extractTopLeftTwo_blockTwo {R : Type*} [Semiring R] {n : ℕ} (hn : 0 < n - 1)
    (M : Matrix (Fin 2) (Fin 2) R) :
    extractTopLeftTwo (blockTwo n ⟨0, hn⟩ M) = M := by
  have h2 : 2 ≤ n := by omega
  rw [extractTopLeftTwo]
  split_ifs
  ext a b
  fin_cases a <;> fin_cases b <;> simp [blockTwo]

end ExtractTopLeftTwo

/-! ### Determinant and diagonal gauge conjugation -/

section CommRing

variable {R : Type*} [CommRing R]

/-- Determinant of a `2`-local block matrix: `det (blockTwo n i M) = det M`. -/
@[simp]
theorem det_blockTwo (n : ℕ) (i : Fin (n - 1)) (M : Matrix (Fin 2) (Fin 2) R) :
    Matrix.det (blockTwo n i M) = Matrix.det M := by
  classical
  let p : Fin n → Prop := fun r ↦ (r : ℕ) = i ∨ (r : ℕ) = (i : ℕ) + 1
  have htri : ∀ r, ¬ p r → ∀ s, p s → blockTwo n i M r s = 0 := by
    intro r hr s hs
    have hr' : (r : ℕ) ≠ i ∧ (r : ℕ) ≠ (i : ℕ) + 1 := ⟨fun h ↦ hr (Or.inl h), fun h ↦ hr (Or.inr h)⟩
    have hrs : r ≠ s := by
      rintro rfl
      exact hr hs
    rw [blockTwo_apply_of_left_ne i M hr']
    simp [hrs]
  rw [Matrix.twoBlockTriangular_det (blockTwo n i M) p htri]
  have hcomp : toBlock (blockTwo n i M) (fun r ↦ ¬ p r) (fun r ↦ ¬ p r) = 1 := by
    ext r s
    have hr' : (r.val : ℕ) ≠ i ∧ (r.val : ℕ) ≠ (i : ℕ) + 1 :=
      ⟨fun h ↦ r.property (Or.inl h), fun h ↦ r.property (Or.inr h)⟩
    simp [toBlock, blockTwo_apply_of_left_ne i M hr', Matrix.one_apply, Subtype.ext_iff]
  rw [hcomp, Matrix.det_one, mul_one]
  let e : Fin 2 ≃ {r : Fin n // p r} :=
    { toFun a :=
        if a = 0 then ⟨⟨i, by omega⟩, Or.inl rfl⟩
        else ⟨⟨(i : ℕ) + 1, by omega⟩, Or.inr rfl⟩
      invFun r := if (r.val : ℕ) = i then 0 else 1
      left_inv a := by
        fin_cases a
        · simp
        · simp
      right_inv r := by
        rcases r with ⟨r, hr | hr⟩
        · simp [hr, Fin.ext_iff]
        · simp [hr, Fin.ext_iff] }
  have hsub : (toBlock (blockTwo n i M) p p).reindex e.symm e.symm = M := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [e, toBlock]
  rw [← Matrix.det_reindex_self e.symm (toBlock (blockTwo n i M) p p), hsub]

/-- Rescale the off-diagonal entries of a `2 × 2` matrix by a unit `y : Rˣ` and `y⁻¹`. -/
def gaugeTwo (y : Rˣ) (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun a b : Fin 2 ↦
    if a = b then M a b
    else if a = 0 then (y : R) * M 0 1
    else ((y⁻¹ : Rˣ) : R) * M 1 0

@[simp]
theorem gaugeTwo_apply_zero_zero (y : Rˣ) (M : Matrix (Fin 2) (Fin 2) R) :
    gaugeTwo y M 0 0 = M 0 0 := rfl

@[simp]
theorem gaugeTwo_apply_zero_one (y : Rˣ) (M : Matrix (Fin 2) (Fin 2) R) :
    gaugeTwo y M 0 1 = (y : R) * M 0 1 := rfl

@[simp]
theorem gaugeTwo_apply_one_zero (y : Rˣ) (M : Matrix (Fin 2) (Fin 2) R) :
    gaugeTwo y M 1 0 = ((y⁻¹ : Rˣ) : R) * M 1 0 := rfl

@[simp]
theorem gaugeTwo_apply_one_one (y : Rˣ) (M : Matrix (Fin 2) (Fin 2) R) :
    gaugeTwo y M 1 1 = M 1 1 := rfl

/-- Inverse of the geometric-progression diagonal matrix `diag (r ↦ y ^ r)`. -/
@[simp]
theorem diagonal_pow_inv (n : ℕ) (y : Rˣ) :
    (Matrix.diagonal fun r : Fin n ↦ (y : R) ^ (r : ℕ))⁻¹ =
      Matrix.diagonal fun r : Fin n ↦ ((y⁻¹ : Rˣ) : R) ^ (r : ℕ) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext r s
  by_cases hrs : r = s
  · subst hrs
    simp [← mul_pow]
  · simp [hrs]

private lemma pow_inv_mul_self_mul_pow (y : Rˣ) (c : R) (m : ℕ) :
    ((y⁻¹ : Rˣ) : R) ^ m * c * (y : R) ^ m = c := by
  calc
    ((y⁻¹ : Rˣ) : R) ^ m * c * (y : R) ^ m
        = c * (((y⁻¹ : Rˣ) : R) ^ m * (y : R) ^ m) := by ring
    _ = c := by rw [← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow, mul_one]

/-- Conjugating `Matrix.blockTwo n i M` by `diag (r ↦ y ^ r)` rescales the `(0, 1)` entry by `y`
and the `(1, 0)` entry by `y⁻¹`. -/
theorem diagonal_pow_inv_mul_blockTwo_mul_diagonal_pow (n : ℕ) (i : Fin (n - 1)) (y : Rˣ)
    (M : Matrix (Fin 2) (Fin 2) R) :
    (Matrix.diagonal fun r : Fin n ↦ (y : R) ^ (r : ℕ))⁻¹ *
      blockTwo n i M *
      (Matrix.diagonal fun r : Fin n ↦ (y : R) ^ (r : ℕ)) =
    blockTwo n i (gaugeTwo y M) := by
  rw [diagonal_pow_inv]
  have hmul : ∀ (A : Matrix (Fin n) (Fin n) R) (r s : Fin n),
      ((Matrix.diagonal fun k : Fin n ↦ ((y⁻¹ : Rˣ) : R) ^ (k : ℕ)) * A *
        (Matrix.diagonal fun k : Fin n ↦ (y : R) ^ (k : ℕ))) r s =
      ((y⁻¹ : Rˣ) : R) ^ (r : ℕ) * A r s * (y : R) ^ (s : ℕ) := by
    intro A r s
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  refine ext_blockTwo i (gaugeTwo y M) _ ?_ ?_ ?_ ?_ ?_
  · rw [hmul, blockTwo_apply_self, gaugeTwo_apply_zero_zero, pow_inv_mul_self_mul_pow]
  · rw [hmul, blockTwo_apply_self_succ, gaugeTwo_apply_zero_one]
    calc
      ((y⁻¹ : Rˣ) : R) ^ (i : ℕ) * M 0 1 * (y : R) ^ ((i : ℕ) + 1)
          = ((y⁻¹ : Rˣ) : R) ^ (i : ℕ) * ((y : R) * M 0 1) * (y : R) ^ (i : ℕ) := by
              rw [pow_succ]
              ring
      _ = (y : R) * M 0 1 := pow_inv_mul_self_mul_pow y _ _
  · rw [hmul, blockTwo_apply_succ_self, gaugeTwo_apply_one_zero]
    calc
      ((y⁻¹ : Rˣ) : R) ^ ((i : ℕ) + 1) * M 1 0 * (y : R) ^ (i : ℕ)
          = ((y⁻¹ : Rˣ) : R) ^ (i : ℕ) * (((y⁻¹ : Rˣ) : R) * M 1 0) * (y : R) ^ (i : ℕ) := by
              rw [pow_succ]
              ring
      _ = ((y⁻¹ : Rˣ) : R) * M 1 0 := pow_inv_mul_self_mul_pow y _ _
  · rw [hmul, blockTwo_apply_succ, gaugeTwo_apply_one_one, pow_inv_mul_self_mul_pow]
  · intro r s hrs
    rw [hmul]
    by_cases hrs_eq : r = s
    · subst hrs_eq
      have hself : blockTwo n i M r r = 1 := by
        rcases hrs with hr | hs
        · exact blockTwo_apply_self_of_ne i M hr
        · exact blockTwo_apply_self_of_ne i M hs
      rw [hself]
      simpa only [↓reduceIte] using pow_inv_mul_self_mul_pow y 1 (r : ℕ)
    · have hzero : blockTwo n i M r s = 0 := by
        rcases hrs with hr | hs
        · exact blockTwo_apply_zero_of_left_ne i M hr hrs_eq
        · exact blockTwo_apply_zero_of_right_ne i M hs hrs_eq
      rw [hzero]
      simp [hrs_eq]

end CommRing

/-! ### General linear group block embeddings and gauge elements -/

namespace GeneralLinearGroup

section Semiring

variable {R : Type*} [Semiring R]

/-- Embed `GL (Fin 2) R` into the adjacent `2 × 2` block `{i, i + 1}` of `GL (Fin n) R`. -/
def blockTwo (n : ℕ) (i : Fin (n - 1)) :
    Matrix.GeneralLinearGroup (Fin 2) R →* Matrix.GeneralLinearGroup (Fin n) R :=
  Units.map (Matrix.blockTwoMonoidHom n i)

@[simp]
theorem coe_blockTwo (n : ℕ) (i : Fin (n - 1)) (M : Matrix.GeneralLinearGroup (Fin 2) R) :
    (blockTwo n i M : Matrix (Fin n) (Fin n) R) =
      Matrix.blockTwo n i (M : Matrix (Fin 2) (Fin 2) R) := rfl

/-- Far commutation in `GL (Fin n) R`: `blockTwo n i M` and `blockTwo n j N` commute whenever
`i + 2 ≤ j` or `j + 2 ≤ i`. -/
theorem blockTwo_mul_comm {n : ℕ} {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i)
    (M N : Matrix.GeneralLinearGroup (Fin 2) R) :
    blockTwo n i M * blockTwo n j N = blockTwo n j N * blockTwo n i M :=
  Units.ext <| by
    simp only [Units.val_mul, coe_blockTwo]
    exact Matrix.blockTwo_mul_blockTwo_comm hij _ _

/-- Adjacent three-factor braid equivalence in `GL (Fin n) R`. -/
theorem blockTwo_adjacent_three_eq_iff {n : ℕ} {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j)
    {M₁ N₁ K₁ M₂ N₂ K₂ : Matrix.GeneralLinearGroup (Fin 2) R} :
    blockTwo n i M₁ * blockTwo n j N₁ * blockTwo n i K₁ =
      blockTwo n j M₂ * blockTwo n i N₂ * blockTwo n j K₂ ↔
    M₁ 0 0 * K₁ 0 0 + M₁ 0 1 * N₁ 0 0 * K₁ 1 0 = N₂ 0 0 ∧
    M₁ 0 0 * K₁ 0 1 + M₁ 0 1 * N₁ 0 0 * K₁ 1 1 = N₂ 0 1 * K₂ 0 0 ∧
    M₁ 0 1 * N₁ 0 1 = N₂ 0 1 * K₂ 0 1 ∧
    M₁ 1 0 * K₁ 0 0 + M₁ 1 1 * N₁ 0 0 * K₁ 1 0 = M₂ 0 0 * N₂ 1 0 ∧
    M₁ 1 0 * K₁ 0 1 + M₁ 1 1 * N₁ 0 0 * K₁ 1 1 =
      M₂ 0 0 * N₂ 1 1 * K₂ 0 0 + M₂ 0 1 * K₂ 1 0 ∧
    M₁ 1 1 * N₁ 0 1 = M₂ 0 0 * N₂ 1 1 * K₂ 0 1 + M₂ 0 1 * K₂ 1 1 ∧
    N₁ 1 0 * K₁ 1 0 = M₂ 1 0 * N₂ 1 0 ∧
    N₁ 1 0 * K₁ 1 1 = M₂ 1 0 * N₂ 1 1 * K₂ 0 0 + M₂ 1 1 * K₂ 1 0 ∧
    N₁ 1 1 = M₂ 1 0 * N₂ 1 1 * K₂ 0 1 + M₂ 1 1 * K₂ 1 1 := by
  rw [Units.ext_iff]
  simp only [Units.val_mul, coe_blockTwo]
  exact Matrix.blockTwo_adjacent_three_eq_iff hij

/-- `Matrix.GeneralLinearGroup.blockTwo n i` is injective for every `i : Fin (n - 1)`. -/
theorem blockTwo_injective {n : ℕ} (i : Fin (n - 1)) :
    Function.Injective (blockTwo (R := R) n i) := fun M N hMN ↦
  Units.ext <| Matrix.blockTwo_injective i <| by
    simpa only [coe_blockTwo] using
      congrArg (fun A : Matrix.GeneralLinearGroup (Fin n) R ↦ (A : Matrix (Fin n) (Fin n) R)) hMN

end Semiring

section CommRing

variable {R : Type*} [CommRing R]

/-- The geometric-progression diagonal element `diag (r ↦ y ^ r)` in `GL (Fin n) R`. -/
def gaugeDiag (n : ℕ) (y : Rˣ) : Matrix.GeneralLinearGroup (Fin n) R :=
  Matrix.GeneralLinearGroup.diagonal fun r : Fin n ↦ y ^ (r : ℕ)

@[simp]
theorem coe_gaugeDiag (n : ℕ) (y : Rˣ) :
    (gaugeDiag n y : Matrix (Fin n) (Fin n) R) =
      Matrix.diagonal fun r : Fin n ↦ (y : R) ^ (r : ℕ) :=
  Matrix.GeneralLinearGroup.coe_diagonal_apply _

@[simp]
theorem gaugeDiag_inv (n : ℕ) (y : Rˣ) :
    (gaugeDiag n y)⁻¹ = gaugeDiag n y⁻¹ := by
  rw [gaugeDiag, ← map_inv]
  congr 1

/-- Top-left `(0, 0)` entry of `gaugeDiag 2 y`-conjugation of `M : GL (Fin 2) R`. -/
theorem gaugeDiag_two_conj_zero_zero (y : Rˣ) (M : Matrix.GeneralLinearGroup (Fin 2) R) :
    ((gaugeDiag 2 y)⁻¹ * M * gaugeDiag 2 y : Matrix (Fin 2) (Fin 2) R) 0 0 = M 0 0 := by
  simp [gaugeDiag_inv, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- Top-right `(0, 1)` entry of `gaugeDiag 2 y`-conjugation of `M : GL (Fin 2) R`. -/
theorem gaugeDiag_two_conj_zero_one (y : Rˣ) (M : Matrix.GeneralLinearGroup (Fin 2) R) :
    ((gaugeDiag 2 y)⁻¹ * M * gaugeDiag 2 y : Matrix (Fin 2) (Fin 2) R) 0 1 = (y : R) * M 0 1 := by
  simp [gaugeDiag_inv, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

/-- Bottom-left `(1, 0)` entry of `gaugeDiag 2 y`-conjugation of `M : GL (Fin 2) R`. -/
theorem gaugeDiag_two_conj_one_zero (y : Rˣ) (M : Matrix.GeneralLinearGroup (Fin 2) R) :
    ((gaugeDiag 2 y)⁻¹ * M * gaugeDiag 2 y : Matrix (Fin 2) (Fin 2) R) 1 0 =
      ((y⁻¹ : Rˣ) : R) * M 1 0 := by
  simp [gaugeDiag_inv, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- Bottom-right `(1, 1)` entry of `gaugeDiag 2 y`-conjugation of `M : GL (Fin 2) R`. -/
theorem gaugeDiag_two_conj_one_one (y : Rˣ) (M : Matrix.GeneralLinearGroup (Fin 2) R) :
    ((gaugeDiag 2 y)⁻¹ * M * gaugeDiag 2 y : Matrix (Fin 2) (Fin 2) R) 1 1 = M 1 1 := by
  simp only [gaugeDiag_inv, coe_gaugeDiag, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Fin.isValue, Fin.val_one, pow_one]
  rw [mul_assoc, mul_comm _ (y : R), ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, one_mul]

/-- Conjugating `GeneralLinearGroup.blockTwo n i M` by `gaugeDiag n y` equals
`GeneralLinearGroup.blockTwo n i ((gaugeDiag 2 y)⁻¹ * M * gaugeDiag 2 y)`. -/
theorem gaugeDiag_inv_mul_blockTwo_mul_gaugeDiag (n : ℕ) (i : Fin (n - 1)) (y : Rˣ)
    (M : Matrix.GeneralLinearGroup (Fin 2) R) :
    (gaugeDiag n y)⁻¹ * blockTwo n i M * gaugeDiag n y =
      blockTwo n i ((gaugeDiag 2 y)⁻¹ * M * gaugeDiag 2 y) := by
  refine Units.ext ?_
  have hcoe : ((gaugeDiag 2 y)⁻¹ * M * gaugeDiag 2 y : Matrix (Fin 2) (Fin 2) R) =
      Matrix.gaugeTwo y (M : Matrix (Fin 2) (Fin 2) R) := by
    ext a b
    fin_cases a <;> fin_cases b
    · exact gaugeDiag_two_conj_zero_zero y M
    · exact gaugeDiag_two_conj_zero_one y M
    · exact gaugeDiag_two_conj_one_zero y M
    · exact gaugeDiag_two_conj_one_one y M
  rw [Units.val_mul, Units.val_mul, gaugeDiag_inv, coe_gaugeDiag n y⁻¹, coe_gaugeDiag n y,
    coe_blockTwo n i M, coe_blockTwo n i ((gaugeDiag 2 y)⁻¹ * M * gaugeDiag 2 y),
    ← Matrix.diagonal_pow_inv, Matrix.diagonal_pow_inv_mul_blockTwo_mul_diagonal_pow,
    Units.val_mul, Units.val_mul, ← hcoe]

end CommRing

end GeneralLinearGroup

end Matrix

/-! ### Homogeneous 2-local representations and irreducibility bridges -/

namespace Representation

section HomogeneousTwoLocal

/-- A matrix representation `ζ : G →* GL (Fin n) R` is homogeneous `2`-local with respect to
indexed generator families `gen : I → Fin (n - 1) → G` if for each family `α : I` there is a single
`M : GL (Fin 2) R` such that `ζ (gen α i) = blockTwo n i M` for all `i : Fin (n - 1)`. -/
def IsHomogeneousTwoLocalRep {I G : Type*} {R : Type*} [CommRing R] [Monoid G] (n : ℕ)
    (gen : I → Fin (n - 1) → G) (ζ : G →* Matrix.GeneralLinearGroup (Fin n) R) : Prop :=
  ∀ α : I, ∃ M : Matrix.GeneralLinearGroup (Fin 2) R,
    ∀ i : Fin (n - 1), ζ (gen α i) = Matrix.GeneralLinearGroup.blockTwo n i M

/-- Definitional expansion of `Representation.IsHomogeneousTwoLocalRep`. -/
theorem isHomogeneousTwoLocalRep_def {I G : Type*} {R : Type*} [CommRing R] [Monoid G]
    (n : ℕ) (gen : I → Fin (n - 1) → G)
    (ζ : G →* Matrix.GeneralLinearGroup (Fin n) R) :
    IsHomogeneousTwoLocalRep n gen ζ =
      (∀ α : I, ∃ M : Matrix.GeneralLinearGroup (Fin 2) R,
        ∀ i : Fin (n - 1), ζ (gen α i) = Matrix.GeneralLinearGroup.blockTwo n i M) :=
  rfl

/-- Characterization of `Representation.IsHomogeneousTwoLocalRep`. -/
theorem isHomogeneousTwoLocalRep_iff {I G : Type*} {R : Type*} [CommRing R] [Monoid G]
    (n : ℕ) (gen : I → Fin (n - 1) → G)
    (ζ : G →* Matrix.GeneralLinearGroup (Fin n) R) :
    IsHomogeneousTwoLocalRep n gen ζ ↔
      ∀ α : I, ∃ M : Matrix.GeneralLinearGroup (Fin 2) R,
        ∀ i : Fin (n - 1), ζ (gen α i) = Matrix.GeneralLinearGroup.blockTwo n i M :=
  Iff.rfl

/-- Diagonal gauge conjugation preserves `Representation.IsHomogeneousTwoLocalRep`: if `P` has
matrix `diag (r ↦ y ^ r)` and `P⁻¹ * ζ₁ g * P = ζ₂ g` for all `g`, then `ζ₂` is homogeneous
`2`-local whenever `ζ₁` is. -/
theorem isHomogeneousTwoLocalRep_conj {I G : Type*} {R : Type*} [CommRing R] [Monoid G]
    {n : ℕ} {gen : I → Fin (n - 1) → G}
    {ζ₁ ζ₂ : G →* Matrix.GeneralLinearGroup (Fin n) R}
    (P : Matrix.GeneralLinearGroup (Fin n) R) (y : Rˣ)
    (hP : (P : Matrix (Fin n) (Fin n) R) = Matrix.diagonal fun r : Fin n ↦ (y : R) ^ (r : ℕ))
    (hconj : ∀ g : G, P⁻¹ * ζ₁ g * P = ζ₂ g)
    (hζ₁ : IsHomogeneousTwoLocalRep n gen ζ₁) :
    IsHomogeneousTwoLocalRep n gen ζ₂ := by
  have hPeq : P = Matrix.GeneralLinearGroup.gaugeDiag n y := Units.ext <| by
    rw [hP, Matrix.GeneralLinearGroup.coe_gaugeDiag]
  subst hPeq
  rw [isHomogeneousTwoLocalRep_iff] at hζ₁ ⊢
  intro α
  obtain ⟨M, hM⟩ := hζ₁ α
  refine ⟨(Matrix.GeneralLinearGroup.gaugeDiag 2 y)⁻¹ * M *
    Matrix.GeneralLinearGroup.gaugeDiag 2 y, fun i ↦ ?_⟩
  rw [← hconj (gen α i), hM i,
    Matrix.GeneralLinearGroup.gaugeDiag_inv_mul_blockTwo_mul_gaugeDiag]

/-- Conjugating a homogeneous `2`-local representation by `gaugeDiag n y` yields a homogeneous
`2`-local representation. -/
theorem isHomogeneousTwoLocalRep_conj_gaugeDiag {I G : Type*} {R : Type*}
    [CommRing R] [Monoid G] (n : ℕ) (gen : I → Fin (n - 1) → G)
    (ζ : G →* Matrix.GeneralLinearGroup (Fin n) R) (y : Rˣ)
    (hζ : IsHomogeneousTwoLocalRep n gen ζ) :
    IsHomogeneousTwoLocalRep n gen
      ((MulAut.conj (Matrix.GeneralLinearGroup.gaugeDiag n y)⁻¹).toMonoidHom.comp ζ) :=
  isHomogeneousTwoLocalRep_conj (Matrix.GeneralLinearGroup.gaugeDiag n y) y
    (Matrix.GeneralLinearGroup.coe_gaugeDiag n y) (fun _ ↦ rfl) hζ

end HomogeneousTwoLocal

section IrreducibilityBridges

variable {k G : Type*} [Field k] [Monoid G]

private lemma single_eq_smul_single_one {n : ℕ} (r : Fin n) (a : k) :
    Pi.single r a = a • Pi.single r (1 : k) := by
  ext s
  by_cases h : s = r <;> simp [h]

/-- Conjugation in `GL m k` preserves irreducibility of matrix representations. -/
theorem isIrreducibleMatrixRep_of_conj {m : Type*} [Fintype m] [DecidableEq m]
    {ζ₁ ζ₂ : G →* Matrix.GeneralLinearGroup m k}
    (P : Matrix.GeneralLinearGroup m k) (hP : ∀ g : G, P⁻¹ * ζ₁ g * P = ζ₂ g)
    (h₁ : Representation.IsIrreducibleMatrixRep ζ₁) :
    Representation.IsIrreducibleMatrixRep ζ₂ := by
  rw [Representation.isIrreducibleMatrixRep_iff] at h₁ ⊢
  have hmem : P ∈ Representation.matrixIntertwinerTorsor ζ₁ ζ₂ :=
    (Representation.mem_matrixIntertwinerTorsor_iff).mpr hP
  let e := Representation.matrixIntertwinerTorsorEquiv ζ₁ ζ₂ ⟨P, hmem⟩
  exact Representation.isIrreducible_of_linearEquiv e.symm.toLinearEquiv
    (fun g v ↦ LinearMap.congr_fun (e.symm.toIntertwiningMap.isIntertwining' g) v) h₁

/-- Two `GL m k`-conjugate matrix representations are simultaneously irreducible or reducible. -/
theorem isIrreducibleMatrixRep_iff_of_conj {m : Type*} [Fintype m] [DecidableEq m]
    {ζ₁ ζ₂ : G →* Matrix.GeneralLinearGroup m k}
    (P : Matrix.GeneralLinearGroup m k) (hP : ∀ g : G, P⁻¹ * ζ₁ g * P = ζ₂ g) :
    Representation.IsIrreducibleMatrixRep ζ₁ ↔ Representation.IsIrreducibleMatrixRep ζ₂ :=
  ⟨isIrreducibleMatrixRep_of_conj P hP,
    isIrreducibleMatrixRep_of_conj P⁻¹ fun g ↦ by
      rw [← hP g]
      group⟩

/-- If `2 ≤ n` and `ζ : G →* GL (Fin n) k` admits a nonzero common eigenvector across all `g : G`,
then `ζ` is not irreducible. -/
theorem not_isIrreducibleMatrixRep_of_common_eigenvector {n : ℕ} (hn : 2 ≤ n)
    (ζ : G →* Matrix.GeneralLinearGroup (Fin n) k)
    (hv : ∃ v : Fin n → k, v ≠ 0 ∧
      ∀ g : G, ∃ c : k, (ζ g : Matrix (Fin n) (Fin n) k) *ᵥ v = c • v) :
    ¬ Representation.IsIrreducibleMatrixRep ζ := by
  obtain ⟨v, hv0, hvec⟩ := hv
  rw [Representation.isIrreducibleMatrixRep_iff]
  intro hirr
  let W : Subrepresentation (Representation.ofMatrixGL ζ) :=
    { toSubmodule := k ∙ v
      apply_mem_toSubmodule g w hw := by
        rw [Submodule.mem_span_singleton] at hw ⊢
        obtain ⟨a, rfl⟩ := hw
        obtain ⟨c, hc⟩ := hvec g
        refine ⟨a * c, ?_⟩
        rw [Representation.ofMatrixGL_apply_apply, Matrix.mulVec_smul, hc, smul_smul] }
  rcases eq_bot_or_eq_top W with hbot | htop
  · have hmem : v ∈ W.toSubmodule := Submodule.subset_span (Set.mem_singleton v)
    rw [hbot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hmem
    exact hv0 hmem
  · have hspan : (k ∙ v) = ⊤ := by
      have h1 : W.toSubmodule =
          (⊤ : Subrepresentation (Representation.ofMatrixGL ζ)).toSubmodule :=
        congrArg Subrepresentation.toSubmodule htop
      rw [Subrepresentation.toSubmodule_top] at h1
      exact h1
    have hrank : Module.finrank k (Fin n → k) = Module.finrank k (k ∙ v) := by
      rw [hspan, finrank_top]
    have hle : Module.finrank k (k ∙ v) ≤ 1 := (finrank_span_singleton hv0).le
    rw [Module.finrank_fin_fun] at hrank
    omega

/-- For `0 < n`, if every nonzero `G`-invariant submodule of `Fin n → k` contains every standard
basis vector `Pi.single r (1 : k)`, then `ζ` is irreducible. -/
theorem isIrreducibleMatrixRep_of_span_basis {n : ℕ} (hn : 0 < n)
    (ζ : G →* Matrix.GeneralLinearGroup (Fin n) k)
    (hW : ∀ W : Submodule k (Fin n → k),
      (∀ g : G, ∀ v ∈ W, (ζ g : Matrix (Fin n) (Fin n) k) *ᵥ v ∈ W) →
      W ≠ ⊥ → ∀ r : Fin n, Pi.single r (1 : k) ∈ W) :
    Representation.IsIrreducibleMatrixRep ζ := by
  rw [Representation.isIrreducibleMatrixRep_iff]
  have : Nontrivial (Fin n → k) :=
    ⟨⟨fun _ ↦ 1, 0, fun h ↦ one_ne_zero (congrFun h ⟨0, hn⟩)⟩⟩
  refine ⟨fun τ ↦ ?_⟩
  by_cases hbot : τ.toSubmodule = ⊥
  · exact Or.inl (Subrepresentation.toSubmodule_injective
      (hbot.trans Subrepresentation.toSubmodule_bot.symm))
  · refine Or.inr (Subrepresentation.toSubmodule_injective ?_)
    rw [Subrepresentation.toSubmodule_top, eq_top_iff]
    intro x _
    have hbasis := hW τ.toSubmodule (fun g v hv ↦ by
      simpa only [Representation.ofMatrixGL_apply_apply] using τ.apply_mem_toSubmodule g hv) hbot
    rw [← Finset.univ_sum_single x]
    refine τ.toSubmodule.sum_mem fun r _ ↦ ?_
    rw [single_eq_smul_single_one]
    exact τ.toSubmodule.smul_mem (x r) (hbasis r)

/-- If for every `i : Fin (n - 1)` some `g : G` swaps `e_i` and `e_{i+1}` up to unit scalars,
then any `G`-invariant submodule containing one standard basis vector `Pi.single r (1 : k)`
contains all standard basis vectors and hence equals `⊤`. -/
theorem submodule_eq_top_of_mem_single_of_swap {n : ℕ}
    (ζ : G →* Matrix.GeneralLinearGroup (Fin n) k)
    (hswap : ∀ i : Fin (n - 1), ∃ (g : G) (u v : kˣ),
      (ζ g : Matrix (Fin n) (Fin n) k) *ᵥ Pi.single ⟨i, by omega⟩ (1 : k) =
        (u : k) • Pi.single ⟨(i : ℕ) + 1, by omega⟩ (1 : k) ∧
      (ζ g : Matrix (Fin n) (Fin n) k) *ᵥ Pi.single ⟨(i : ℕ) + 1, by omega⟩ (1 : k) =
        (v : k) • Pi.single ⟨i, by omega⟩ (1 : k))
    (W : Submodule k (Fin n → k))
    (hW : ∀ g : G, ∀ w ∈ W, (ζ g : Matrix (Fin n) (Fin n) k) *ᵥ w ∈ W)
    {r : Fin n} (hr : Pi.single r (1 : k) ∈ W) :
    W = ⊤ := by
  have hup : ∀ (m : ℕ) (hm1 : m + 1 < n),
      Pi.single ⟨m, by omega⟩ (1 : k) ∈ W → Pi.single ⟨m + 1, hm1⟩ (1 : k) ∈ W := by
    intro m hm1 hm
    obtain ⟨g, u, _, hgu, _⟩ := hswap ⟨m, by omega⟩
    have hmem : (u : k) • Pi.single ⟨m + 1, hm1⟩ (1 : k) ∈ W := by
      simpa only [hgu] using hW g _ hm
    have hsmul := W.smul_mem ((u⁻¹ : kˣ) : k) hmem
    simpa [smul_smul] using hsmul
  have hdown : ∀ (m : ℕ) (hm1 : m + 1 < n),
      Pi.single ⟨m + 1, hm1⟩ (1 : k) ∈ W → Pi.single ⟨m, by omega⟩ (1 : k) ∈ W := by
    intro m hm1 hm
    obtain ⟨g, _, v, _, hgv⟩ := hswap ⟨m, by omega⟩
    have hmem : (v : k) • Pi.single ⟨m, by omega⟩ (1 : k) ∈ W := by
      simpa only [hgv] using hW g _ hm
    have hsmul := W.smul_mem ((v⁻¹ : kˣ) : k) hmem
    simpa [smul_smul] using hsmul
  have hall : ∀ s : Fin n, Pi.single s (1 : k) ∈ W := by
    intro s
    rcases le_total (r : ℕ) (s : ℕ) with hrs | hsr
    · obtain ⟨d, hd⟩ := Nat.le.dest hrs
      have hstep : ∀ d : ℕ, (hd : (r : ℕ) + d < n) →
          Pi.single ⟨(r : ℕ) + d, hd⟩ (1 : k) ∈ W := by
        intro d
        induction d with
        | zero =>
          intro _
          simpa using hr
        | succ d ih =>
          intro hlt
          exact hup ((r : ℕ) + d) hlt (ih (by omega))
      have hs : s = ⟨(r : ℕ) + d, by omega⟩ := Fin.ext hd.symm
      rw [hs]
      exact hstep d (by omega)
    · obtain ⟨d, hd⟩ := Nat.le.dest hsr
      have hstep : ∀ d : ℕ, (hd : (s : ℕ) + d < n) →
          Pi.single ⟨(s : ℕ) + d, hd⟩ (1 : k) ∈ W → Pi.single s (1 : k) ∈ W := by
        intro d
        induction d with
        | zero =>
          intro _ hmem
          simpa using hmem
        | succ d ih =>
          intro hlt hmem
          exact ih (by omega) (hdown ((s : ℕ) + d) hlt hmem)
      have hr' : Pi.single ⟨(s : ℕ) + d, by omega⟩ (1 : k) ∈ W := by
        have heq : (⟨(s : ℕ) + d, by omega⟩ : Fin n) = r := Fin.ext hd
        rw [heq]
        exact hr
      exact hstep d (by omega) hr'
  rw [eq_top_iff]
  intro w _
  rw [← Finset.univ_sum_single w]
  refine W.sum_mem fun s _ ↦ ?_
  rw [single_eq_smul_single_one]
  exact W.smul_mem (w s) (hall s)

/-- If `ζ h` is diagonal with pairwise distinct diagonal entries, then every nonzero `G`-invariant
submodule of `Fin n → k` contains at least one standard basis vector `Pi.single r (1 : k)`. -/
theorem exists_mem_single_of_diagonal {n : ℕ}
    (ζ : G →* Matrix.GeneralLinearGroup (Fin n) k)
    (h : G) (d : Fin n → k) (hd : Function.Injective d)
    (hdiag : (ζ h : Matrix (Fin n) (Fin n) k) = Matrix.diagonal d)
    (W : Submodule k (Fin n → k))
    (hW : ∀ g : G, ∀ w ∈ W, (ζ g : Matrix (Fin n) (Fin n) k) *ᵥ w ∈ W)
    (hne : W ≠ ⊥) :
    ∃ r : Fin n, Pi.single r (1 : k) ∈ W := by
  classical
  have haux : ∀ (m : ℕ) (w : Fin n → k), w ∈ W → w ≠ 0 →
      (Finset.univ.filter fun r : Fin n ↦ w r ≠ 0).card = m →
      ∃ r : Fin n, Pi.single r (1 : k) ∈ W := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro w hw hw0 hcard
      obtain ⟨r, hr0⟩ : ∃ r : Fin n, w r ≠ 0 := Function.ne_iff.mp hw0
      by_cases honly : ∀ s : Fin n, s ≠ r → w s = 0
      · refine ⟨r, ?_⟩
        have hw_eq : w = w r • Pi.single r (1 : k) := by
          ext s
          by_cases hsr : s = r
          · subst hsr
            simp
          · simp [honly s hsr, hsr]
        have hmem : (w r)⁻¹ • (w r • Pi.single r (1 : k)) ∈ W := hw_eq ▸ W.smul_mem (w r)⁻¹ hw
        rw [smul_smul, inv_mul_cancel₀ hr0, one_smul] at hmem
        exact hmem
      · push Not at honly
        obtain ⟨s, hsr, hs0⟩ := honly
        let w' : Fin n → k := (ζ h : Matrix (Fin n) (Fin n) k) *ᵥ w - d s • w
        have hw' : w' ∈ W := W.sub_mem (hW h w hw) (W.smul_mem (d s) hw)
        have hw'_apply : ∀ t : Fin n, w' t = (d t - d s) * w t := by
          intro t
          simp only [w', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hdiag,
            Matrix.mulVec_diagonal]
          ring
        have hw'r : w' r ≠ 0 := by
          rw [hw'_apply]
          exact mul_ne_zero (sub_ne_zero.mpr (hd.ne hsr.symm)) hr0
        have hw'0 : w' ≠ 0 := fun h0 ↦ hw'r (by simp [h0])
        have hsub : (Finset.univ.filter fun t : Fin n ↦ w' t ≠ 0) ⊂
            (Finset.univ.filter fun t : Fin n ↦ w t ≠ 0) := by
          rw [Finset.ssubset_iff_of_subset (fun t ht ↦ ?_)]
          · refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0⟩, ?_⟩
            simp [hw'_apply s]
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hw'_apply] at ht ⊢
            exact right_ne_zero_of_mul ht
        have hcard_lt : (Finset.univ.filter fun t : Fin n ↦ w' t ≠ 0).card < m := by
          rw [← hcard]
          exact Finset.card_lt_card hsub
        exact ih _ hcard_lt w' hw' hw'0 rfl
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact haux _ w hw hw0 rfl

/-- Irreducibility criterion from adjacent basis-swap actions and basis-vector capture: for `0 < n`,
if adjacent standard basis vectors are swapped (up to unit scalars) by generators and every nonzero
`G`-invariant submodule contains some standard basis vector, then `ζ` is irreducible. -/
theorem isIrreducibleMatrixRep_of_swap_and_diag_action {n : ℕ} (hn : 0 < n)
    (ζ : G →* Matrix.GeneralLinearGroup (Fin n) k)
    (hswap : ∀ i : Fin (n - 1), ∃ (g : G) (u v : kˣ),
      (ζ g : Matrix (Fin n) (Fin n) k) *ᵥ Pi.single ⟨i, by omega⟩ (1 : k) =
        (u : k) • Pi.single ⟨(i : ℕ) + 1, by omega⟩ (1 : k) ∧
      (ζ g : Matrix (Fin n) (Fin n) k) *ᵥ Pi.single ⟨(i : ℕ) + 1, by omega⟩ (1 : k) =
        (v : k) • Pi.single ⟨i, by omega⟩ (1 : k))
    (hbasis : ∀ W : Submodule k (Fin n → k),
      (∀ g : G, ∀ w ∈ W, (ζ g : Matrix (Fin n) (Fin n) k) *ᵥ w ∈ W) →
      W ≠ ⊥ → ∃ r : Fin n, Pi.single r (1 : k) ∈ W) :
    Representation.IsIrreducibleMatrixRep ζ := by
  refine isIrreducibleMatrixRep_of_span_basis hn ζ fun W hW hne s ↦ ?_
  obtain ⟨r, hr⟩ := hbasis W hW hne
  have htop := submodule_eq_top_of_mem_single_of_swap ζ hswap W hW hr
  rw [htop]
  exact Submodule.mem_top

/-- Irreducibility criterion from adjacent basis-swap actions and a regular diagonal element: for
`0 < n`, if adjacent standard basis vectors are swapped (up to unit scalars) and some `h : G` acts
as a diagonal matrix with pairwise distinct diagonal entries, then `ζ` is irreducible. -/
theorem isIrreducibleMatrixRep_of_swap_and_diagonal {n : ℕ} (hn : 0 < n)
    (ζ : G →* Matrix.GeneralLinearGroup (Fin n) k)
    (hswap : ∀ i : Fin (n - 1), ∃ (g : G) (u v : kˣ),
      (ζ g : Matrix (Fin n) (Fin n) k) *ᵥ Pi.single ⟨i, by omega⟩ (1 : k) =
        (u : k) • Pi.single ⟨(i : ℕ) + 1, by omega⟩ (1 : k) ∧
      (ζ g : Matrix (Fin n) (Fin n) k) *ᵥ Pi.single ⟨(i : ℕ) + 1, by omega⟩ (1 : k) =
        (v : k) • Pi.single ⟨i, by omega⟩ (1 : k))
    (h : G) (d : Fin n → k) (hd : Function.Injective d)
    (hdiag : (ζ h : Matrix (Fin n) (Fin n) k) = Matrix.diagonal d) :
    Representation.IsIrreducibleMatrixRep ζ :=
  isIrreducibleMatrixRep_of_swap_and_diag_action hn ζ hswap
    (fun W hW hne ↦ exists_mem_single_of_diagonal ζ h d hd hdiag W hW hne)

end IrreducibilityBridges

end Representation
