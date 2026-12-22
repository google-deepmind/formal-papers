module

public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Biquadratic Forms, Bilinear Squares, and Maximal Biquadratic SOS Rank

This module develops the algebraic and Euclidean theory of real biquadratic forms on a
bipartite variable split `S ⊕ T`, their bilinear sum-of-squares (SOS) representations, and the
maximal biquadratic SOS rank function `maxBiquadraticSosRank m n`:

1. **Bidegree and bipartite monomials**: partial degrees `leftDeg` and `rightDeg` on
   `(S ⊕ T) →₀ ℕ`, elementary bilinear and biquadratic exponent multi-indices `bilinearMonomial`
   and `biquadMonomial`, and multiset equality characterizations (`biquadMonomial_eq_iff`).
2. **Bilinear and biquadratic form polynomials**: support predicates `IsBilinearFormPoly` and
   `IsBiquadraticFormPoly`, matrix and fourth-order array constructors `bilinearFormPoly`,
   `bilinearFormCoeff`, and `biquadraticFormPoly`, and finite-block representation equivalences.
3. **Monomial coefficient identities and bidegree rigidity**: explicit formulas for all four
   monomial symmetry types of `(bilinearFormPoly B) ^ 2` and `∑ p, (bilinearFormPoly (B p)) ^ 2`,
   together with automatic bidegree `(1, 1)` rigidity
   (`isBilinearFormPoly_of_sum_sq_isBiquadraticFormPoly`,
   `isSOSBiquadratic_iff_isBiquadraticFormPoly_and_isSumSq`).
4. **Biquadratic SOS rank, Euclidean dimension bound, and orthonormal lower bounds**:
   `IsSOSBiquadratic`, `biquadraticSosRankOf`, variable-embedding and swap invariance, the sharp
   dimension bound `biquadraticSosRankOf_le_card_mul`, and
   `card_le_biquadraticSosRankOf_of_orthonormal`.
5. **Maximal biquadratic SOS rank**: `biquadraticSosRankSet m n` and `maxBiquadraticSosRank m n`,
   attainability, symmetry, monotonicity, `maxBiquadraticSosRank m 0 = 0`,
   `maxBiquadraticSosRank m 1 = m`, and `3 ≤ maxBiquadraticSosRank 2 2 ≤ 4`.

## Main declarations

- `Optimization.SumOfSquares.leftDeg`, `Optimization.SumOfSquares.rightDeg`,
  `Optimization.SumOfSquares.bilinearMonomial`, `Optimization.SumOfSquares.biquadMonomial`,
  `Optimization.SumOfSquares.biquadMonomial_eq_iff`.
- `Optimization.SumOfSquares.IsBilinearFormPoly`, `Optimization.SumOfSquares.bilinearFormPoly`,
  `Optimization.SumOfSquares.bilinearFormCoeff`, `Optimization.SumOfSquares.IsBiquadraticFormPoly`,
  `Optimization.SumOfSquares.biquadraticFormPoly`.
- `Optimization.SumOfSquares.coeff_biquadMonomial_diag_sum_bilinearFormPoly_sq`,
  `Optimization.SumOfSquares.coeff_biquadMonomial_same_row_sum_bilinearFormPoly_sq`,
  `Optimization.SumOfSquares.coeff_biquadMonomial_same_col_sum_bilinearFormPoly_sq`,
  `Optimization.SumOfSquares.coeff_biquadMonomial_nondeg_sum_bilinearFormPoly_sq`,
  `Optimization.SumOfSquares.isSOSBiquadratic_iff_isBiquadraticFormPoly_and_isSumSq`.
- `Optimization.SumOfSquares.IsSOSBiquadratic`, `Optimization.SumOfSquares.biquadraticSosRankOf`,
  `Optimization.SumOfSquares.biquadraticSosRankOf_le_card_mul`,
  `Optimization.SumOfSquares.card_le_biquadraticSosRankOf_of_orthonormal`.
- `Optimization.SumOfSquares.biquadraticSosRankSet`,
  `Optimization.SumOfSquares.maxBiquadraticSosRank`,
  `Optimization.SumOfSquares.maxBiquadraticSosRank_le_mul`,
  `Optimization.SumOfSquares.maxBiquadraticSosRank_comm`,
  `Optimization.SumOfSquares.maxBiquadraticSosRank_mono`,
  `Optimization.SumOfSquares.maxBiquadraticSosRank_zero_right`,
  `Optimization.SumOfSquares.maxBiquadraticSosRank_one_right`,
  `Optimization.SumOfSquares.three_le_maxBiquadraticSosRank_two_two`.

## Source correspondence

All labels below refer to Subsection:
- subsection umbrella for biquadratic SOS rank.
- `Optimization.SumOfSquares.leftDeg`,
  `Optimization.SumOfSquares.rightDeg`, `Optimization.SumOfSquares.bilinearMonomial`,
  `Optimization.SumOfSquares.biquadMonomial`, `Optimization.SumOfSquares.IsBilinearFormPoly`,
  `Optimization.SumOfSquares.bilinearFormPoly`, `Optimization.SumOfSquares.bilinearFormCoeff`,
  `Optimization.SumOfSquares.bilinearFormPoly_bilinearFormCoeff`,
  `Optimization.SumOfSquares.isBilinearFormPoly_iff_exists_bilinearFormPoly`,
  `Optimization.SumOfSquares.IsBiquadraticFormPoly`,
  `Optimization.SumOfSquares.biquadraticFormPoly`,
  `Optimization.SumOfSquares.isBiquadraticFormPoly_iff_exists_biquadraticFormPoly`,
  `Optimization.SumOfSquares.IsSOSBiquadratic`,
  `Optimization.SumOfSquares.isSOSBiquadratic_iff_exists_matrix`,
  `Optimization.SumOfSquares.biquadraticSosRankOf`,
  `Optimization.SumOfSquares.biquadraticSosRankSet`,
  `Optimization.SumOfSquares.maxBiquadraticSosRank`.
-
  `Optimization.SumOfSquares.bilinearMonomial_add_bilinearMonomial`,
  `Optimization.SumOfSquares.biquadMonomial_eq_iff`,
  `Optimization.SumOfSquares.isBilinearFormPoly_of_sum_sq_isBiquadraticFormPoly`,
  `Optimization.SumOfSquares.isSOSBiquadratic_iff_isBiquadraticFormPoly_and_isSumSq`,
  `Optimization.SumOfSquares.coeff_biquadMonomial_diag_bilinearFormPoly_sq`,
  `Optimization.SumOfSquares.coeff_biquadMonomial_same_row_bilinearFormPoly_sq`,
  `Optimization.SumOfSquares.coeff_biquadMonomial_same_col_bilinearFormPoly_sq`,
  `Optimization.SumOfSquares.coeff_biquadMonomial_nondeg_bilinearFormPoly_sq`,
  `Optimization.SumOfSquares.coeff_biquadMonomial_diag_sum_bilinearFormPoly_sq`,
  `Optimization.SumOfSquares.coeff_biquadMonomial_same_row_sum_bilinearFormPoly_sq`,
  `Optimization.SumOfSquares.coeff_biquadMonomial_same_col_sum_bilinearFormPoly_sq`,
  `Optimization.SumOfSquares.coeff_biquadMonomial_nondeg_sum_bilinearFormPoly_sq`.
-
  `Optimization.SumOfSquares.biquadraticSosRankOf_rename_sumMap_of_injective`,
  `Optimization.SumOfSquares.biquadraticSosRankOf_rename`,
  `Optimization.SumOfSquares.biquadraticSosRankOf_rename_sumComm`,
  `Optimization.SumOfSquares.biquadraticSosRankOf_le_card_mul`,
  `Optimization.SumOfSquares.le_biquadraticSosRankOf_of_forall_matrix_decomp`,
  `Optimization.SumOfSquares.card_le_biquadraticSosRankOf_of_orthonormal`,
  `Optimization.SumOfSquares.bddAbove_biquadraticSosRankSet`,
  `Optimization.SumOfSquares.nonempty_biquadraticSosRankSet`,
  `Optimization.SumOfSquares.biquadraticSosRankOf_le_maxBiquadraticSosRank`,
  `Optimization.SumOfSquares.biquadraticSosRankOf_le_maxBiquadraticSosRank_of_card`,
  `Optimization.SumOfSquares.exists_isSOSBiquadratic_biquadraticSosRankOf_eq_maxBiquadraticSosRank`,
  `Optimization.SumOfSquares.maxBiquadraticSosRank_le_mul`,
  `Optimization.SumOfSquares.maxBiquadraticSosRank_comm`,
  `Optimization.SumOfSquares.maxBiquadraticSosRank_mono`,
  `Optimization.SumOfSquares.maxBiquadraticSosRank_zero_right`,
  `Optimization.SumOfSquares.maxBiquadraticSosRank_zero_left`,
  `Optimization.SumOfSquares.maxBiquadraticSosRank_one_right`,
  `Optimization.SumOfSquares.maxBiquadraticSosRank_one_left`,
  `Optimization.SumOfSquares.three_le_maxBiquadraticSosRank_two_two`,
  `Optimization.SumOfSquares.maxBiquadraticSosRank_two_two_le_four`,
  `Optimization.SumOfSquares.not_isSOSBiquadratic_neg_X_sq_mul_X_sq`.

## References

* Hanxin Liu, Yisheng Song, *New Bounds for Limited Zarankiewicz Numbers from $K_{5t}$ Blocks*,
  arXiv:2609.07227 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MvPolynomial
open scoped RealInnerProductSpace

namespace Optimization.SumOfSquares

/-! ### 1. Bidegree helpers and bipartite monomials -/

section Bidegree

variable {S T : Type*}

/-- Left-block partial degree `d_x` of `d : (S ⊕ T) →₀ ℕ`, summing exponents on `Sum.inl`. -/
def leftDeg (d : (S ⊕ T) →₀ ℕ) : ℕ := d.sum fun v k ↦ Sum.casesOn v (fun _ ↦ k) (fun _ ↦ 0)

/-- Definitional formula for `Optimization.SumOfSquares.leftDeg`. -/
theorem leftDeg_def (d : (S ⊕ T) →₀ ℕ) :
    leftDeg d = d.sum fun v k ↦ Sum.casesOn v (fun _ ↦ k) (fun _ ↦ 0) := rfl

@[simp, grind =] theorem leftDeg_zero : leftDeg (0 : (S ⊕ T) →₀ ℕ) = 0 := by simp [leftDeg]
@[simp, grind =] theorem leftDeg_add (d₁ d₂ : (S ⊕ T) →₀ ℕ) :
    leftDeg (d₁ + d₂) = leftDeg d₁ + leftDeg d₂ :=
  Finsupp.sum_add_index' (fun v ↦ by cases v <;> rfl) (fun v _ _ ↦ by cases v <;> simp)
@[simp, grind =] theorem leftDeg_single_inl (i : S) (k : ℕ) :
    leftDeg (Finsupp.single (Sum.inl i : S ⊕ T) k) = k := by simp [leftDeg]
@[simp, grind =] theorem leftDeg_single_inr (j : T) (k : ℕ) :
    leftDeg (Finsupp.single (Sum.inr j : S ⊕ T) k) = 0 := by simp [leftDeg]

/-- Right-block partial degree `d_y` of `d : (S ⊕ T) →₀ ℕ`, summing exponents on `Sum.inr`. -/
def rightDeg (d : (S ⊕ T) →₀ ℕ) : ℕ := d.sum fun v k ↦ Sum.casesOn v (fun _ ↦ 0) (fun _ ↦ k)

/-- Definitional formula for `Optimization.SumOfSquares.rightDeg`. -/
theorem rightDeg_def (d : (S ⊕ T) →₀ ℕ) :
    rightDeg d = d.sum fun v k ↦ Sum.casesOn v (fun _ ↦ 0) (fun _ ↦ k) := rfl

@[simp, grind =] theorem rightDeg_zero : rightDeg (0 : (S ⊕ T) →₀ ℕ) = 0 := by simp [rightDeg]
@[simp, grind =] theorem rightDeg_add (d₁ d₂ : (S ⊕ T) →₀ ℕ) :
    rightDeg (d₁ + d₂) = rightDeg d₁ + rightDeg d₂ :=
  Finsupp.sum_add_index' (fun v ↦ by cases v <;> rfl) (fun v _ _ ↦ by cases v <;> simp)
@[simp, grind =] theorem rightDeg_single_inl (i : S) (k : ℕ) :
    rightDeg (Finsupp.single (Sum.inl i : S ⊕ T) k) = 0 := by simp [rightDeg]
@[simp, grind =] theorem rightDeg_single_inr (j : T) (k : ℕ) :
    rightDeg (Finsupp.single (Sum.inr j : S ⊕ T) k) = k := by simp [rightDeg]

/-- The sum of the left and right partial degrees equals the total degree of `d`. -/
theorem leftDeg_add_rightDeg (d : (S ⊕ T) →₀ ℕ) : leftDeg d + rightDeg d = d.degree := by
  classical
  induction d using Finsupp.induction with
  | zero => simp
  | single_add a b d _ _ ih => cases a <;> simp [map_add, ← ih] <;> omega

private lemma leftDeg_mapDomain_sumComm {S' T' : Type*} (d : (S' ⊕ T') →₀ ℕ) :
    leftDeg (d.mapDomain (Equiv.sumComm S' T')) = rightDeg d := by
  classical
  induction d using Finsupp.induction with
  | zero => simp
  | single_add a b d _ _ ih =>
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, leftDeg_add, rightDeg_add, ih]
    cases a <;> simp

private lemma rightDeg_mapDomain_sumComm {S' T' : Type*} (d : (S' ⊕ T') →₀ ℕ) :
    rightDeg (d.mapDomain (Equiv.sumComm S' T')) = leftDeg d := by
  classical
  induction d using Finsupp.induction with
  | zero => simp
  | single_add a b d _ _ ih =>
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, rightDeg_add, leftDeg_add, ih]
    cases a <;> simp

/-- Exponent multi-index of the bilinear monomial `x_i y_j` on `S ⊕ T`. -/
noncomputable def bilinearMonomial (i : S) (j : T) : (S ⊕ T) →₀ ℕ :=
  Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1

/-- Definitional formula for `Optimization.SumOfSquares.bilinearMonomial`. -/
theorem bilinearMonomial_def (i : S) (j : T) :
    bilinearMonomial i j = Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1 := rfl

@[simp, grind =] theorem leftDeg_bilinearMonomial (i : S) (j : T) :
    leftDeg (bilinearMonomial i j) = 1 := by simp [bilinearMonomial]
@[simp, grind =] theorem rightDeg_bilinearMonomial (i : S) (j : T) :
    rightDeg (bilinearMonomial i j) = 1 := by simp [bilinearMonomial]

@[simp] theorem bilinearMonomial_inj {i₁ i₂ : S} {j₁ j₂ : T} :
    bilinearMonomial i₁ j₁ = bilinearMonomial i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  classical
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hi, hj⟩ ↦ by rw [hi, hj]⟩
  · have hi := DFunLike.congr_fun h (Sum.inl i₁)
    by_contra hne; simp [bilinearMonomial, hne] at hi
  · have hj := DFunLike.congr_fun h (Sum.inr j₁)
    by_contra hne; simp [bilinearMonomial, hne] at hj

/-- Exponent multi-index of the biquadratic monomial `x_{i₁} x_{i₂} y_{j₁} y_{j₂}` on `S ⊕ T`. -/
noncomputable def biquadMonomial (i₁ i₂ : S) (j₁ j₂ : T) : (S ⊕ T) →₀ ℕ :=
  Finsupp.single (Sum.inl i₁) 1 + Finsupp.single (Sum.inl i₂) 1 +
    Finsupp.single (Sum.inr j₁) 1 + Finsupp.single (Sum.inr j₂) 1

/-- Definitional formula for `Optimization.SumOfSquares.biquadMonomial`. -/
theorem biquadMonomial_def (i₁ i₂ : S) (j₁ j₂ : T) :
    biquadMonomial i₁ i₂ j₁ j₂ =
      Finsupp.single (Sum.inl i₁) 1 + Finsupp.single (Sum.inl i₂) 1 +
        Finsupp.single (Sum.inr j₁) 1 + Finsupp.single (Sum.inr j₂) 1 := rfl

@[simp, grind =] theorem leftDeg_biquadMonomial (i₁ i₂ : S) (j₁ j₂ : T) :
    leftDeg (biquadMonomial i₁ i₂ j₁ j₂) = 2 := by simp [biquadMonomial]
@[simp, grind =] theorem rightDeg_biquadMonomial (i₁ i₂ : S) (j₁ j₂ : T) :
    rightDeg (biquadMonomial i₁ i₂ j₁ j₂) = 2 := by simp [biquadMonomial]

/-- Adding two bilinear monomial multi-indices produces `biquadMonomial`. -/
@[simp] theorem bilinearMonomial_add_bilinearMonomial (i₁ i₂ : S) (j₁ j₂ : T) :
    bilinearMonomial i₁ j₁ + bilinearMonomial i₂ j₂ = biquadMonomial i₁ i₂ j₁ j₂ := by
  simp only [bilinearMonomial, biquadMonomial]; abel

/-- Symmetry of `biquadMonomial` in its two `S`-indices. -/
theorem biquadMonomial_comm_left (i₁ i₂ : S) (j₁ j₂ : T) :
    biquadMonomial i₁ i₂ j₁ j₂ = biquadMonomial i₂ i₁ j₁ j₂ := by
  simp only [biquadMonomial]; abel

/-- Symmetry of `biquadMonomial` in its two `T`-indices. -/
theorem biquadMonomial_comm_right (i₁ i₂ : S) (j₁ j₂ : T) :
    biquadMonomial i₁ i₂ j₁ j₂ = biquadMonomial i₁ i₂ j₂ j₁ := by
  simp only [biquadMonomial]; abel

private lemma single_one_add_single_one_eq_iff {α : Type*} {a₁ a₂ b₁ b₂ : α} :
    (∀ x : α,
      ((Finsupp.single a₁ 1 + Finsupp.single a₂ 1 : α →₀ ℕ) x) =
        ((Finsupp.single b₁ 1 + Finsupp.single b₂ 1 : α →₀ ℕ) x)) ↔
      (a₁ = b₁ ∧ a₂ = b₂) ∨ (a₁ = b₂ ∧ a₂ = b₁) := by
  classical
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases ha : a₁ = a₂
    · have h1 := h a₁
      simp only [ha, add_apply, Finsupp.single_apply, ↓reduceIte] at h1
      split_ifs at h1 with hb1 hb2
      · exact Or.inl ⟨ha.trans hb1, hb2⟩
      all_goals omega
    · have h1 := h a₁; have h2 := h a₂
      simp only [add_apply, Finsupp.single_apply, ↓reduceIte, ha, Ne.symm ha] at h1 h2
      by_cases hb1 : a₁ = b₁
      · subst hb1
        by_cases hb2 : a₂ = b₂
        · exact Or.inl ⟨rfl, hb2⟩
        · simp only [Ne.symm ha, hb2, ↓reduceIte] at h2; omega
      · by_cases hb2 : a₁ = b₂
        · subst hb2
          by_cases hb1' : a₂ = b₁
          · exact Or.inr ⟨rfl, hb1'⟩
          · simp only [Ne.symm ha, hb1', ↓reduceIte] at h2; omega
        · simp only [hb1, hb2, ↓reduceIte] at h1; omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) x
    · rfl
    · exact add_comm _ _

/-- Exact multiset characterization of equality between two biquadratic monomial multi-indices. -/
theorem biquadMonomial_eq_iff {i₁ i₂ i₁' i₂' : S} {j₁ j₂ j₁' j₂' : T} :
    biquadMonomial i₁ i₂ j₁ j₂ = biquadMonomial i₁' i₂' j₁' j₂' ↔
      ((i₁ = i₁' ∧ i₂ = i₂') ∨ (i₁ = i₂' ∧ i₂ = i₁')) ∧
        ((j₁ = j₁' ∧ j₂ = j₂') ∨ (j₁ = j₂' ∧ j₂ = j₁')) := by
  classical
  rw [← single_one_add_single_one_eq_iff (a₁ := i₁) (a₂ := i₂),
    ← single_one_add_single_one_eq_iff (a₁ := j₁) (a₂ := j₂)]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun ⟨hi, hj⟩ ↦ Finsupp.ext fun v ↦ ?_⟩
  · simpa [biquadMonomial, Finsupp.single_apply] using DFunLike.congr_fun h (Sum.inl i)
  · simpa [biquadMonomial, Finsupp.single_apply] using DFunLike.congr_fun h (Sum.inr j)
  · cases v with
    | inl i => simpa [biquadMonomial, Finsupp.single_apply] using hi i
    | inr j => simpa [biquadMonomial, Finsupp.single_apply] using hj j

private lemma leftDeg_eq_zero_imp {S' T' : Type*} {d : (S' ⊕ T') →₀ ℕ}
    (h : leftDeg d = 0) (i : S') : d (Sum.inl i) = 0 := by
  classical
  induction d using Finsupp.induction with
  | zero => rfl
  | single_add a b d _ _ ih =>
    cases a with
    | inl _ => rw [leftDeg_add, leftDeg_single_inl] at h; omega
    | inr _ => rw [leftDeg_add, leftDeg_single_inr, zero_add] at h; simp [ih h]

private lemma leftDeg_eq_one_imp {S' T' : Type*} {d : (S' ⊕ T') →₀ ℕ} (h : leftDeg d = 1) :
    ∃ i₀ : S', ∀ i : S',
      d (Sum.inl i) = (Finsupp.single (Sum.inl i₀ : S' ⊕ T') 1) (Sum.inl i) := by
  classical
  induction d using Finsupp.induction with
  | zero => simp at h
  | single_add a b d _ _ ih =>
    cases a with
    | inl i₀ =>
      rw [leftDeg_add, leftDeg_single_inl] at h
      obtain ⟨rfl, hd0⟩ : b = 1 ∧ leftDeg d = 0 := by omega
      exact ⟨i₀, fun i ↦ by simp [leftDeg_eq_zero_imp hd0 i]⟩
    | inr _ =>
      rw [leftDeg_add, leftDeg_single_inr, zero_add] at h
      obtain ⟨i₀, hi₀⟩ := ih h
      exact ⟨i₀, fun i ↦ by simp [hi₀ i]⟩

private lemma leftDeg_eq_two_imp {S' T' : Type*} {d : (S' ⊕ T') →₀ ℕ} (h : leftDeg d = 2) :
    ∃ i₁ i₂ : S', ∀ i : S',
      d (Sum.inl i) =
        ((Finsupp.single (Sum.inl i₁) 1 +
          Finsupp.single (Sum.inl i₂) 1 : (S' ⊕ T') →₀ ℕ) (Sum.inl i)) := by
  classical
  induction d using Finsupp.induction with
  | zero => simp at h
  | single_add a b d _ _ ih =>
    cases a with
    | inl i₀ =>
      rw [leftDeg_add, leftDeg_single_inl] at h
      obtain ⟨rfl, hd0⟩ | ⟨rfl, hd1⟩ : (b = 2 ∧ leftDeg d = 0) ∨ (b = 1 ∧ leftDeg d = 1) := by
        omega
      · refine ⟨i₀, i₀, fun i ↦ ?_⟩
        simp only [add_apply, leftDeg_eq_zero_imp hd0 i, add_zero, Finsupp.single_apply]
        split_ifs <;> rfl
      · obtain ⟨i₂, hi₂⟩ := leftDeg_eq_one_imp hd1
        exact ⟨i₀, i₂, fun i ↦ by simp [hi₂ i]⟩
    | inr _ =>
      rw [leftDeg_add, leftDeg_single_inr, zero_add] at h
      obtain ⟨i₁, i₂, hi⟩ := ih h
      exact ⟨i₁, i₂, fun i ↦ by simp [hi i]⟩

/-- An exponent multi-index has bidegree `(1, 1)` iff it equals `bilinearMonomial i j`. -/
theorem leftDeg_eq_one_and_rightDeg_eq_one_iff {d : (S ⊕ T) →₀ ℕ} :
    leftDeg d = 1 ∧ rightDeg d = 1 ↔ ∃ (i : S) (j : T), d = bilinearMonomial i j := by
  classical
  refine ⟨fun ⟨hl, hr⟩ ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := leftDeg_eq_one_imp hl
    have hr' : leftDeg (d.mapDomain (Equiv.sumComm S T)) = 1 := by
      rwa [leftDeg_mapDomain_sumComm]
    obtain ⟨j, hj⟩ := leftDeg_eq_one_imp hr'
    refine ⟨i, j, Finsupp.ext fun v ↦ ?_⟩
    cases v with
    | inl i' => simpa [bilinearMonomial, Finsupp.single_apply] using hi i'
    | inr j' =>
      have hj' := hj j'
      rw [Finsupp.mapDomain_equiv_apply] at hj'
      simpa [bilinearMonomial, Finsupp.single_apply] using hj'
  · rintro ⟨i, j, rfl⟩; simp

/-- An exponent multi-index has bidegree `(2, 2)` iff it equals `biquadMonomial i₁ i₂ j₁ j₂`. -/
theorem leftDeg_eq_two_and_rightDeg_eq_two_iff {d : (S ⊕ T) →₀ ℕ} :
    leftDeg d = 2 ∧ rightDeg d = 2 ↔
      ∃ (i₁ i₂ : S) (j₁ j₂ : T), d = biquadMonomial i₁ i₂ j₁ j₂ := by
  classical
  refine ⟨fun ⟨hl, hr⟩ ↦ ?_, ?_⟩
  · obtain ⟨i₁, i₂, hi⟩ := leftDeg_eq_two_imp hl
    have hr' : leftDeg (d.mapDomain (Equiv.sumComm S T)) = 2 := by
      rwa [leftDeg_mapDomain_sumComm]
    obtain ⟨j₁, j₂, hj⟩ := leftDeg_eq_two_imp hr'
    refine ⟨i₁, i₂, j₁, j₂, Finsupp.ext fun v ↦ ?_⟩
    cases v with
    | inl i => simpa [biquadMonomial, Finsupp.single_apply] using hi i
    | inr j =>
      have hj' := hj j
      rw [Finsupp.mapDomain_equiv_apply] at hj'
      simpa [biquadMonomial, Finsupp.single_apply] using hj'
  · rintro ⟨i₁, i₂, j₁, j₂, rfl⟩; simp

end Bidegree

/-! ### 2. Bilinear and biquadratic form predicates and constructors -/

section Forms

variable {S T : Type*}

/-- A polynomial `f : MvPolynomial (S ⊕ T) ℝ` is a *bilinear form* if every monomial in its
support has bidegree `(1, 1)`. -/
def IsBilinearFormPoly (f : MvPolynomial (S ⊕ T) ℝ) : Prop :=
  ∀ d ∈ f.support, leftDeg d = 1 ∧ rightDeg d = 1

/-- Definitional formula for `Optimization.SumOfSquares.IsBilinearFormPoly`. -/
theorem isBilinearFormPoly_def (f : MvPolynomial (S ⊕ T) ℝ) :
    IsBilinearFormPoly f = (∀ d ∈ f.support, leftDeg d = 1 ∧ rightDeg d = 1) := rfl
theorem isBilinearFormPoly_iff {f : MvPolynomial (S ⊕ T) ℝ} :
    IsBilinearFormPoly f ↔ ∀ d ∈ f.support, leftDeg d = 1 ∧ rightDeg d = 1 := Iff.rfl

/-- Zero is a bilinear form polynomial. -/
@[simp] theorem isBilinearFormPoly_zero : IsBilinearFormPoly (0 : MvPolynomial (S ⊕ T) ℝ) := by
  simp [isBilinearFormPoly_iff]
/-- Bilinear form polynomials are closed under addition. -/
theorem IsBilinearFormPoly.add {f g : MvPolynomial (S ⊕ T) ℝ}
    (hf : IsBilinearFormPoly f) (hg : IsBilinearFormPoly g) : IsBilinearFormPoly (f + g) := by
  classical exact fun d hd ↦ (Finset.mem_union.mp (support_add hd)).elim (hf d) (hg d)
/-- Bilinear form polynomials are closed under negation. -/
theorem IsBilinearFormPoly.neg {f : MvPolynomial (S ⊕ T) ℝ} (hf : IsBilinearFormPoly f) :
    IsBilinearFormPoly (-f) :=
  fun d hd ↦ hf d (mem_support_iff.mpr (neg_ne_zero.mp (by simpa using mem_support_iff.mp hd)))
/-- Bilinear form polynomials are closed under subtraction. -/
theorem IsBilinearFormPoly.sub {f g : MvPolynomial (S ⊕ T) ℝ}
    (hf : IsBilinearFormPoly f) (hg : IsBilinearFormPoly g) : IsBilinearFormPoly (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg
/-- Bilinear form polynomials are closed under real scalar multiplication. -/
theorem IsBilinearFormPoly.smul {f : MvPolynomial (S ⊕ T) ℝ} (c : ℝ)
    (hf : IsBilinearFormPoly f) : IsBilinearFormPoly (c • f) := fun d hd ↦ hf d (support_smul hd)
/-- Bilinear form polynomials are closed under finite sums. -/
theorem IsBilinearFormPoly.sum {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial (S ⊕ T) ℝ}
    (hf : ∀ a ∈ s, IsBilinearFormPoly (f a)) : IsBilinearFormPoly (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma C_mul_X_inl_mul_X_inr_eq_monomial (c : ℝ) (i : S) (j : T) :
    (C c * X (Sum.inl i) * X (Sum.inr j) : MvPolynomial (S ⊕ T) ℝ) =
      monomial (bilinearMonomial i j) c := by
  rw [C_apply, X, X, monomial_mul_monomial, monomial_mul_monomial]; simp [bilinearMonomial]

/-- Every elementary bilinear generator `X (Sum.inl i) * X (Sum.inr j)` is bilinear. -/
theorem isBilinearFormPoly_X_inl_mul_X_inr (i : S) (j : T) :
    IsBilinearFormPoly (X (Sum.inl i) * X (Sum.inr j) : MvPolynomial (S ⊕ T) ℝ) := by
  have hmon : (X (Sum.inl i) * X (Sum.inr j) : MvPolynomial (S ⊕ T) ℝ) =
      monomial (bilinearMonomial i j) 1 := by simpa using C_mul_X_inl_mul_X_inr_eq_monomial 1 i j
  rw [hmon]; intro d hd; rw [Finset.mem_singleton.mp (support_monomial_subset hd)]; simp

/-- Every scaled elementary bilinear term `C c * X (Sum.inl i) * X (Sum.inr j)` is bilinear. -/
theorem isBilinearFormPoly_C_mul_X_inl_mul_X_inr (c : ℝ) (i : S) (j : T) :
    IsBilinearFormPoly (C c * X (Sum.inl i) * X (Sum.inr j) : MvPolynomial (S ⊕ T) ℝ) := by
  rw [mul_assoc, ← smul_eq_C_mul]; exact (isBilinearFormPoly_X_inl_mul_X_inr i j).smul c

/-- Coefficient matrix `B_{i, j} = [x_i y_j] f` extracted from `f : MvPolynomial (S ⊕ T) ℝ`. -/
noncomputable def bilinearFormCoeff (f : MvPolynomial (S ⊕ T) ℝ) : Matrix S T ℝ :=
  Matrix.of fun i j ↦ f.coeff (bilinearMonomial i j)
/-- Definitional formula for `Optimization.SumOfSquares.bilinearFormCoeff`. -/
theorem bilinearFormCoeff_def (f : MvPolynomial (S ⊕ T) ℝ) :
    bilinearFormCoeff f = Matrix.of fun i j ↦ f.coeff (bilinearMonomial i j) := rfl
@[simp, grind =] theorem bilinearFormCoeff_apply (f : MvPolynomial (S ⊕ T) ℝ) (i : S) (j : T) :
    bilinearFormCoeff f i j = f.coeff (bilinearMonomial i j) := rfl

/-- A polynomial `P : MvPolynomial (S ⊕ T) ℝ` is a *biquadratic form* if every monomial in its
support has bidegree `(2, 2)`. -/
def IsBiquadraticFormPoly (P : MvPolynomial (S ⊕ T) ℝ) : Prop :=
  ∀ d ∈ P.support, leftDeg d = 2 ∧ rightDeg d = 2
/-- Definitional formula for `Optimization.SumOfSquares.IsBiquadraticFormPoly`. -/
theorem isBiquadraticFormPoly_def (P : MvPolynomial (S ⊕ T) ℝ) :
    IsBiquadraticFormPoly P = (∀ d ∈ P.support, leftDeg d = 2 ∧ rightDeg d = 2) := rfl
theorem isBiquadraticFormPoly_iff {P : MvPolynomial (S ⊕ T) ℝ} :
    IsBiquadraticFormPoly P ↔ ∀ d ∈ P.support, leftDeg d = 2 ∧ rightDeg d = 2 := Iff.rfl

/-- Zero is a biquadratic form polynomial. -/
@[simp] theorem isBiquadraticFormPoly_zero :
    IsBiquadraticFormPoly (0 : MvPolynomial (S ⊕ T) ℝ) := by
  simp [isBiquadraticFormPoly_iff]
/-- Biquadratic form polynomials are closed under addition. -/
theorem IsBiquadraticFormPoly.add {P Q : MvPolynomial (S ⊕ T) ℝ}
    (hP : IsBiquadraticFormPoly P) (hQ : IsBiquadraticFormPoly Q) :
    IsBiquadraticFormPoly (P + Q) := by
  classical exact fun d hd ↦ (Finset.mem_union.mp (support_add hd)).elim (hP d) (hQ d)
/-- Biquadratic form polynomials are closed under negation. -/
theorem IsBiquadraticFormPoly.neg {P : MvPolynomial (S ⊕ T) ℝ} (hP : IsBiquadraticFormPoly P) :
    IsBiquadraticFormPoly (-P) :=
  fun d hd ↦ hP d (mem_support_iff.mpr (neg_ne_zero.mp (by simpa using mem_support_iff.mp hd)))
/-- Biquadratic form polynomials are closed under subtraction. -/
theorem IsBiquadraticFormPoly.sub {P Q : MvPolynomial (S ⊕ T) ℝ}
    (hP : IsBiquadraticFormPoly P) (hQ : IsBiquadraticFormPoly Q) :
    IsBiquadraticFormPoly (P - Q) := sub_eq_add_neg P Q ▸ hP.add hQ.neg
/-- Biquadratic form polynomials are closed under real scalar multiplication. -/
theorem IsBiquadraticFormPoly.smul {P : MvPolynomial (S ⊕ T) ℝ} (c : ℝ)
    (hP : IsBiquadraticFormPoly P) : IsBiquadraticFormPoly (c • P) :=
  fun d hd ↦ hP d (support_smul hd)
/-- Biquadratic form polynomials are closed under finite sums. -/
theorem IsBiquadraticFormPoly.sum {ι : Type*} (s : Finset ι) {P : ι → MvPolynomial (S ⊕ T) ℝ}
    (hP : ∀ a ∈ s, IsBiquadraticFormPoly (P a)) : IsBiquadraticFormPoly (∑ a ∈ s, P a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hP a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hP b (Finset.mem_insert_of_mem hb))

/-- The product of two bilinear form polynomials is a biquadratic form polynomial. -/
theorem IsBilinearFormPoly.mul {f g : MvPolynomial (S ⊕ T) ℝ}
    (hf : IsBilinearFormPoly f) (hg : IsBilinearFormPoly g) : IsBiquadraticFormPoly (f * g) := by
  classical
  intro d hd; rw [mem_support_iff, coeff_mul] at hd
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hx1 : x.1 ∈ f.support := mem_support_iff.mpr (left_ne_zero_of_mul hne)
  have hx2 : x.2 ∈ g.support := mem_support_iff.mpr (right_ne_zero_of_mul hne)
  rw [← Finset.mem_antidiagonal.mp hx, leftDeg_add, rightDeg_add,
    (hf x.1 hx1).1, (hg x.2 hx2).1, (hf x.1 hx1).2, (hg x.2 hx2).2]
  exact ⟨rfl, rfl⟩

/-- The square of any bilinear form polynomial is a biquadratic form polynomial. -/
theorem IsBilinearFormPoly.sq {f : MvPolynomial (S ⊕ T) ℝ} (hf : IsBilinearFormPoly f) :
    IsBiquadraticFormPoly (f ^ 2) := by rw [_root_.sq]; exact hf.mul hf
end Forms

section FiniteForms

variable {S T : Type*} [Fintype S] [Fintype T]

/-- The bilinear form polynomial `f_B(x, y) = ∑ i, ∑ j, B_{i, j} x_i y_j` of `B : Matrix S T ℝ`. -/
noncomputable def bilinearFormPoly (B : Matrix S T ℝ) : MvPolynomial (S ⊕ T) ℝ :=
  ∑ i : S, ∑ j : T, C (B i j) * X (Sum.inl i) * X (Sum.inr j)

/-- Definitional formula for `Optimization.SumOfSquares.bilinearFormPoly`. -/
theorem bilinearFormPoly_def (B : Matrix S T ℝ) :
    bilinearFormPoly B = ∑ i : S, ∑ j : T, C (B i j) * X (Sum.inl i) * X (Sum.inr j) := rfl

private lemma bilinearFormPoly_eq_sum_monomial (B : Matrix S T ℝ) :
    bilinearFormPoly B = ∑ i : S, ∑ j : T, monomial (bilinearMonomial i j) (B i j) := by
  simp only [bilinearFormPoly, C_mul_X_inl_mul_X_inr_eq_monomial]

@[simp] theorem bilinearFormPoly_zero : bilinearFormPoly (0 : Matrix S T ℝ) = 0 := by
  simp [bilinearFormPoly]

/-- `bilinearFormPoly` preserves matrix addition. -/
theorem bilinearFormPoly_add (B₁ B₂ : Matrix S T ℝ) :
    bilinearFormPoly (B₁ + B₂) = bilinearFormPoly B₁ + bilinearFormPoly B₂ := by
  simp only [bilinearFormPoly, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]

/-- `bilinearFormPoly` preserves real scalar multiplication. -/
theorem bilinearFormPoly_smul (c : ℝ) (B : Matrix S T ℝ) :
    bilinearFormPoly (c • B) = c • bilinearFormPoly B := by
  simp only [bilinearFormPoly, Matrix.smul_apply, smul_eq_mul, map_mul, Finset.smul_sum,
    smul_eq_C_mul, mul_assoc]

/-- `bilinearFormPoly` preserves finite sums of matrices. -/
theorem bilinearFormPoly_sum {ι : Type*} (s : Finset ι) (B : ι → Matrix S T ℝ) :
    bilinearFormPoly (∑ k ∈ s, B k) = ∑ k ∈ s, bilinearFormPoly (B k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, bilinearFormPoly_add, ih, Finset.sum_insert ha]

/-- Every `bilinearFormPoly B` is a bilinear form polynomial. -/
theorem isBilinearFormPoly_bilinearFormPoly (B : Matrix S T ℝ) :
    IsBilinearFormPoly (bilinearFormPoly B) :=
  IsBilinearFormPoly.sum Finset.univ fun i _ ↦
    IsBilinearFormPoly.sum Finset.univ fun j _ ↦
      isBilinearFormPoly_C_mul_X_inl_mul_X_inr (B i j) i j

@[simp] theorem bilinearFormCoeff_bilinearFormPoly (B : Matrix S T ℝ) :
    bilinearFormCoeff (bilinearFormPoly B) = B := by
  classical
  ext i₀ j₀
  rw [bilinearFormCoeff_apply, bilinearFormPoly_eq_sum_monomial, coeff_sum]
  simp_rw [coeff_sum, coeff_monomial, bilinearMonomial_inj]
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro hj₀; exact absurd (Finset.mem_univ j₀) hj₀
  · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm]
  · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀

/-- Every bilinear form polynomial on finite index blocks `S` and `T` is reconstructed from its
coefficient matrix `bilinearFormCoeff f`. -/
theorem bilinearFormPoly_bilinearFormCoeff {f : MvPolynomial (S ⊕ T) ℝ}
    (hf : IsBilinearFormPoly f) : bilinearFormPoly (bilinearFormCoeff f) = f := by
  ext d
  by_cases hd : leftDeg d = 1 ∧ rightDeg d = 1
  · obtain ⟨i, j, rfl⟩ := leftDeg_eq_one_and_rightDeg_eq_one_iff.mp hd
    simpa only [bilinearFormCoeff_apply] using
      congr_arg (fun M : Matrix S T ℝ ↦ M i j)
        (bilinearFormCoeff_bilinearFormPoly (bilinearFormCoeff f))
  · have h1 : (bilinearFormPoly (bilinearFormCoeff f)).coeff d = 0 :=
      notMem_support_iff.mp fun hm ↦ hd (isBilinearFormPoly_bilinearFormPoly _ d hm)
    have h2 : f.coeff d = 0 := notMem_support_iff.mp fun hm ↦ hd (hf d hm)
    rw [h1, h2]

/-- On finite index blocks, `IsBilinearFormPoly f` holds iff `f = bilinearFormPoly B`
for some `B`. -/
theorem isBilinearFormPoly_iff_exists_bilinearFormPoly {f : MvPolynomial (S ⊕ T) ℝ} :
    IsBilinearFormPoly f ↔ ∃ B : Matrix S T ℝ, f = bilinearFormPoly B :=
  ⟨fun hf ↦ ⟨bilinearFormCoeff f, (bilinearFormPoly_bilinearFormCoeff hf).symm⟩,
    fun ⟨B, hB⟩ ↦ hB ▸ isBilinearFormPoly_bilinearFormPoly B⟩

/-- The biquadratic form polynomial `P_A(x, y) = ∑ i, ∑ k, ∑ j, ∑ l, A i k j l * x_i x_k y_j y_l`
associated to `A : S → S → T → T → ℝ`. -/
noncomputable def biquadraticFormPoly (A : S → S → T → T → ℝ) : MvPolynomial (S ⊕ T) ℝ :=
  ∑ i : S, ∑ k : S, ∑ j : T, ∑ l : T,
    C (A i k j l) * X (Sum.inl i) * X (Sum.inl k) * X (Sum.inr j) * X (Sum.inr l)

/-- Definitional formula for `Optimization.SumOfSquares.biquadraticFormPoly`. -/
theorem biquadraticFormPoly_def (A : S → S → T → T → ℝ) :
    biquadraticFormPoly A =
      ∑ i : S, ∑ k : S, ∑ j : T, ∑ l : T,
        C (A i k j l) * X (Sum.inl i) * X (Sum.inl k) * X (Sum.inr j) * X (Sum.inr l) := rfl

private lemma biquadraticFormPoly_eq_sum_monomial (A : S → S → T → T → ℝ) :
    biquadraticFormPoly A =
      ∑ i : S, ∑ k : S, ∑ j : T, ∑ l : T, monomial (biquadMonomial i k j l) (A i k j l) := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [C_apply, X, X, X, X, monomial_mul_monomial, monomial_mul_monomial,
    monomial_mul_monomial, monomial_mul_monomial]
  simp [biquadMonomial]

/-- Every `biquadraticFormPoly A` is a biquadratic form polynomial. -/
theorem isBiquadraticFormPoly_biquadraticFormPoly (A : S → S → T → T → ℝ) :
    IsBiquadraticFormPoly (biquadraticFormPoly A) := by
  rw [biquadraticFormPoly_eq_sum_monomial]
  refine IsBiquadraticFormPoly.sum Finset.univ fun i _ ↦
    IsBiquadraticFormPoly.sum Finset.univ fun k _ ↦
      IsBiquadraticFormPoly.sum Finset.univ fun j _ ↦
        IsBiquadraticFormPoly.sum Finset.univ fun l _ ↦ fun d hd ↦ ?_
  rw [Finset.mem_singleton.mp (support_monomial_subset hd)]; simp

private lemma sum_pair_eq_or_swap {α : Type*} [Fintype α] [DecidableEq α]
    (g : α → α → ℝ) (a₁ a₂ : α) :
    (∑ i : α, ∑ k : α,
      if (i = a₁ ∧ k = a₂) ∨ (i = a₂ ∧ k = a₁) then g i k else 0) =
      if a₁ = a₂ then g a₁ a₁ else g a₁ a₂ + g a₂ a₁ := by
  rw [← Fintype.sum_prod_type']
  split_ifs with ha
  · subst ha
    rw [Finset.sum_eq_single (a₁, a₁)]
    · simp
    · intro p _ hp
      have hne : ¬ (p.1 = a₁ ∧ p.2 = a₁) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hpair : (a₁, a₂) ≠ (a₂, a₁) := fun h ↦ ha (Prod.mk.inj h).1
    have hrew :
        (∑ p : α × α, if (p.1 = a₁ ∧ p.2 = a₂) ∨ (p.1 = a₂ ∧ p.2 = a₁) then g p.1 p.2 else 0) =
          ∑ p ∈ ({(a₁, a₂), (a₂, a₁)} : Finset (α × α)), g p.1 p.2 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext ⟨x, y⟩; simp [Prod.ext_iff]
    rw [hrew, Finset.sum_pair hpair]

private lemma coeff_biquadraticFormPoly_biquadMonomial [DecidableEq S] [DecidableEq T]
    (A : S → S → T → T → ℝ) (i₁ i₂ : S) (j₁ j₂ : T) :
    (biquadraticFormPoly A).coeff (biquadMonomial i₁ i₂ j₁ j₂) =
      ∑ i : S, ∑ k : S,
        if (i = i₁ ∧ k = i₂) ∨ (i = i₂ ∧ k = i₁) then
          (∑ j : T, ∑ l : T,
            if (j = j₁ ∧ l = j₂) ∨ (j = j₂ ∧ l = j₁) then A i k j l else 0)
        else 0 := by
  rw [biquadraticFormPoly_eq_sum_monomial]
  simp_rw [coeff_sum, coeff_monomial, eq_comm (a := biquadMonomial i₁ i₂ j₁ j₂),
    biquadMonomial_eq_iff]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hik : (i = i₁ ∧ k = i₂) ∨ (i = i₂ ∧ k = i₁) <;> simp [hik]

/-- On finite index blocks, `IsBiquadraticFormPoly P` holds iff `P = biquadraticFormPoly A` for
some fourth-order array `A : S → S → T → T → ℝ`. -/
theorem isBiquadraticFormPoly_iff_exists_biquadraticFormPoly {P : MvPolynomial (S ⊕ T) ℝ} :
    IsBiquadraticFormPoly P ↔ ∃ A : S → S → T → T → ℝ, P = biquadraticFormPoly A := by
  classical
  refine ⟨fun hP ↦ ?_, fun ⟨A, hA⟩ ↦ hA ▸ isBiquadraticFormPoly_biquadraticFormPoly A⟩
  let A : S → S → T → T → ℝ := fun i k j l ↦
    P.coeff (biquadMonomial i k j l) /
      ((if i = k then (1 : ℝ) else 2) * (if j = l then (1 : ℝ) else 2))
  refine ⟨A, ?_⟩
  ext d
  by_cases hd : leftDeg d = 2 ∧ rightDeg d = 2
  · obtain ⟨i₁, i₂, j₁, j₂, rfl⟩ := leftDeg_eq_two_and_rightDeg_eq_two_iff.mp hd
    rw [coeff_biquadraticFormPoly_biquadMonomial]
    let c : ℝ := P.coeff (biquadMonomial i₁ i₂ j₁ j₂) /
      ((if i₁ = i₂ then (1 : ℝ) else 2) * (if j₁ = j₂ then (1 : ℝ) else 2))
    have hconst : ∀ i k j l, ((i = i₁ ∧ k = i₂) ∨ (i = i₂ ∧ k = i₁)) →
        ((j = j₁ ∧ l = j₂) ∨ (j = j₂ ∧ l = j₁)) → A i k j l = c := by
      intro i k j l hik hjl
      have heq_m := biquadMonomial_eq_iff.mpr ⟨hik, hjl⟩
      have hik_eq : (i = k) ↔ (i₁ = i₂) := by
        rcases hik with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [eq_comm]
      have hjl_eq : (j = l) ↔ (j₁ = j₂) := by
        rcases hjl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [eq_comm]
      simp only [A, c, heq_m, hik_eq, hjl_eq]
    have hrew :
        (∑ i : S, ∑ k : S, if (i = i₁ ∧ k = i₂) ∨ (i = i₂ ∧ k = i₁) then
          (∑ j : T, ∑ l : T, if (j = j₁ ∧ l = j₂) ∨ (j = j₂ ∧ l = j₁) then A i k j l else 0)
          else 0) =
        ∑ i : S, ∑ k : S, if (i = i₁ ∧ k = i₂) ∨ (i = i₂ ∧ k = i₁) then
          (∑ j : T, ∑ l : T, if (j = j₁ ∧ l = j₂) ∨ (j = j₂ ∧ l = j₁) then c else 0) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hik : (i = i₁ ∧ k = i₂) ∨ (i = i₂ ∧ k = i₁)
      · simp only [hik, ↓reduceIte]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases hjl : (j = j₁ ∧ l = j₂) ∨ (j = j₂ ∧ l = j₁)
        · simp only [hjl, ↓reduceIte]; exact hconst i k j l hik hjl
        · simp only [hjl, ↓reduceIte]
      · simp only [hik, ↓reduceIte]
    rw [hrew]
    simp_rw [sum_pair_eq_or_swap]; dsimp only [c]
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp only [hi, hj, ↓reduceIte] <;> ring
  · have h1 : P.coeff d = 0 := notMem_support_iff.mp fun hm ↦ hd (hP d hm)
    have h2 : (biquadraticFormPoly A).coeff d = 0 :=
      notMem_support_iff.mp fun hm ↦ hd (isBiquadraticFormPoly_biquadraticFormPoly A d hm)
    rw [h1, h2]

end FiniteForms

/-! ### 3. Monomial coefficient identities for bilinear squares -/

section MonomialCoeffs

variable {S T : Type*} [Fintype S] [Fintype T]

private lemma bilinearFormPoly_sq_eq_biquadraticFormPoly (B : Matrix S T ℝ) :
    (bilinearFormPoly B) ^ 2 = biquadraticFormPoly (fun i k j l ↦ B i j * B k l) := by
  rw [sq, bilinearFormPoly_eq_sum_monomial, biquadraticFormPoly_eq_sum_monomial]
  simp_rw [Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial,
    bilinearMonomial_add_bilinearMonomial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]

/-- Diagonal monomial coefficient `[x_i^2 y_j^2] (f_B^2) = (B_{i, j})^2`. -/
theorem coeff_biquadMonomial_diag_bilinearFormPoly_sq (B : Matrix S T ℝ) (i : S) (j : T) :
    ((bilinearFormPoly B) ^ 2).coeff (biquadMonomial i i j j) = (B i j) ^ 2 := by
  classical
  rw [bilinearFormPoly_sq_eq_biquadraticFormPoly, coeff_biquadraticFormPoly_biquadMonomial]
  simp_rw [sum_pair_eq_or_swap]; simp only [↓reduceIte]; ring
/-- Same-row monomial coefficient `[x_i^2 y_{j₁} y_{j₂}] (f_B^2) = 2 B_{i, j₁} B_{i, j₂}`
for `j₁ ≠ j₂`. -/
theorem coeff_biquadMonomial_same_row_bilinearFormPoly_sq (B : Matrix S T ℝ) (i : S)
    {j₁ j₂ : T} (hj : j₁ ≠ j₂) :
    ((bilinearFormPoly B) ^ 2).coeff (biquadMonomial i i j₁ j₂) = 2 * (B i j₁ * B i j₂) := by
  classical
  rw [bilinearFormPoly_sq_eq_biquadraticFormPoly, coeff_biquadraticFormPoly_biquadMonomial]
  simp_rw [sum_pair_eq_or_swap]; simp only [↓reduceIte, hj]; ring
/-- Same-column monomial coefficient `[x_{i₁} x_{i₂} y_j^2] (f_B^2) = 2 B_{i₁, j} B_{i₂, j}`
for `i₁ ≠ i₂`. -/
theorem coeff_biquadMonomial_same_col_bilinearFormPoly_sq (B : Matrix S T ℝ)
    {i₁ i₂ : S} (hi : i₁ ≠ i₂) (j : T) :
    ((bilinearFormPoly B) ^ 2).coeff (biquadMonomial i₁ i₂ j j) = 2 * (B i₁ j * B i₂ j) := by
  classical
  rw [bilinearFormPoly_sq_eq_biquadraticFormPoly, coeff_biquadraticFormPoly_biquadMonomial]
  simp_rw [sum_pair_eq_or_swap]; simp only [hi, ↓reduceIte]; ring
/-- Non-degenerate monomial coefficient
`[x_{i₁} x_{i₂} y_{j₁} y_{j₂}] (f_B^2) = 2 (B_{i₁, j₁} B_{i₂, j₂} + B_{i₁, j₂} B_{i₂, j₁})`
for `i₁ ≠ i₂` and `j₁ ≠ j₂`. -/
theorem coeff_biquadMonomial_nondeg_bilinearFormPoly_sq (B : Matrix S T ℝ)
    {i₁ i₂ : S} (hi : i₁ ≠ i₂) {j₁ j₂ : T} (hj : j₁ ≠ j₂) :
    ((bilinearFormPoly B) ^ 2).coeff (biquadMonomial i₁ i₂ j₁ j₂) =
      2 * (B i₁ j₁ * B i₂ j₂ + B i₁ j₂ * B i₂ j₁) := by
  classical
  rw [bilinearFormPoly_sq_eq_biquadraticFormPoly, coeff_biquadraticFormPoly_biquadMonomial]
  simp_rw [sum_pair_eq_or_swap]; simp only [hi, hj, ↓reduceIte]; ring

/-- Diagonal monomial coefficient `[x_i^2 y_j^2] (∑ p, f_{B p}^2) = ∑ p, (B p i j)^2`. -/
theorem coeff_biquadMonomial_diag_sum_bilinearFormPoly_sq {r : ℕ} (B : Fin r → Matrix S T ℝ)
    (i : S) (j : T) :
    (∑ p : Fin r, (bilinearFormPoly (B p)) ^ 2).coeff (biquadMonomial i i j j) =
      ∑ p : Fin r, (B p i j) ^ 2 := by
  rw [coeff_sum]
  exact Finset.sum_congr rfl fun p _ ↦ coeff_biquadMonomial_diag_bilinearFormPoly_sq (B p) i j
/-- Same-row monomial coefficient
`[x_i^2 y_{j₁} y_{j₂}] (∑ p, f_{B p}^2) = 2 * ∑ p, B p i j₁ * B p i j₂` for `j₁ ≠ j₂`. -/
theorem coeff_biquadMonomial_same_row_sum_bilinearFormPoly_sq {r : ℕ} (B : Fin r → Matrix S T ℝ)
    (i : S) {j₁ j₂ : T} (hj : j₁ ≠ j₂) :
    (∑ p : Fin r, (bilinearFormPoly (B p)) ^ 2).coeff (biquadMonomial i i j₁ j₂) =
      2 * ∑ p : Fin r, B p i j₁ * B p i j₂ := by
  rw [coeff_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦
    coeff_biquadMonomial_same_row_bilinearFormPoly_sq (B p) i hj
/-- Same-column monomial coefficient
`[x_{i₁} x_{i₂} y_j^2] (∑ p, f_{B p}^2) = 2 * ∑ p, B p i₁ j * B p i₂ j` for `i₁ ≠ i₂`. -/
theorem coeff_biquadMonomial_same_col_sum_bilinearFormPoly_sq {r : ℕ} (B : Fin r → Matrix S T ℝ)
    {i₁ i₂ : S} (hi : i₁ ≠ i₂) (j : T) :
    (∑ p : Fin r, (bilinearFormPoly (B p)) ^ 2).coeff (biquadMonomial i₁ i₂ j j) =
      2 * ∑ p : Fin r, B p i₁ j * B p i₂ j := by
  rw [coeff_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦
    coeff_biquadMonomial_same_col_bilinearFormPoly_sq (B p) hi j

/-- Non-degenerate monomial coefficient
`[x_{i₁} x_{i₂} y_{j₁} y_{j₂}] (∑ p, f_{B p}^2) =
  2 * ((∑ p, B p i₁ j₁ * B p i₂ j₂) + (∑ p, B p i₁ j₂ * B p i₂ j₁))`
for `i₁ ≠ i₂` and `j₁ ≠ j₂`. -/
theorem coeff_biquadMonomial_nondeg_sum_bilinearFormPoly_sq {r : ℕ} (B : Fin r → Matrix S T ℝ)
    {i₁ i₂ : S} (hi : i₁ ≠ i₂) {j₁ j₂ : T} (hj : j₁ ≠ j₂) :
    (∑ p : Fin r, (bilinearFormPoly (B p)) ^ 2).coeff (biquadMonomial i₁ i₂ j₁ j₂) =
      2 * ((∑ p : Fin r, B p i₁ j₁ * B p i₂ j₂) + (∑ p : Fin r, B p i₁ j₂ * B p i₂ j₁)) := by
  rw [coeff_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦
    coeff_biquadMonomial_nondeg_bilinearFormPoly_sq (B p) hi hj

end MonomialCoeffs

/-! ### 4. Bidegree rigidity, SOS biquadratic forms, and SOS rank -/

section BidegreeRigidity

variable {S T : Type*}

private noncomputable def degFilter (deg : ((S ⊕ T) →₀ ℕ) → ℕ) (k : ℕ)
    (q : MvPolynomial (S ⊕ T) ℝ) : MvPolynomial (S ⊕ T) ℝ :=
  ∑ x ∈ q.support, monomial x (if deg x = k then q.coeff x else 0)

private lemma coeff_degFilter (deg : ((S ⊕ T) →₀ ℕ) → ℕ) (k : ℕ)
    (q : MvPolynomial (S ⊕ T) ℝ) (d : (S ⊕ T) →₀ ℕ) :
    (degFilter deg k q).coeff d = if deg d = k then q.coeff d else 0 := by
  classical
  simp only [degFilter, coeff_sum, coeff_monomial, Finset.sum_ite_eq]
  by_cases hd : d ∈ q.support <;> simp_all [mem_support_iff]

private lemma degFilter_sum {ι : Type*} (deg : ((S ⊕ T) →₀ ℕ) → ℕ) (k : ℕ)
    (s : Finset ι) (f : ι → MvPolynomial (S ⊕ T) ℝ) :
    degFilter deg k (∑ p ∈ s, f p) = ∑ p ∈ s, degFilter deg k (f p) := by
  ext d; by_cases h : deg d = k <;> simp [coeff_degFilter, h]

private lemma degFilter_two_mul_sq {deg : ((S ⊕ T) →₀ ℕ) → ℕ}
    (hadd : ∀ d₁ d₂, deg (d₁ + d₂) = deg d₁ + deg d₂) {M : ℕ} {q : MvPolynomial (S ⊕ T) ℝ}
    (hq : M = 0 ∨ ∀ d ∈ q.support, deg d ≤ M) :
    degFilter deg (2 * M) (q ^ 2) = (degFilter deg M q) ^ 2 := by
  classical
  ext d
  rw [coeff_degFilter, sq, sq, coeff_mul, coeff_mul]
  by_cases hd : deg d = 2 * M
  · simp only [hd, ↓reduceIte]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hsum : deg x.1 + deg x.2 = 2 * M := by
      rw [← hadd, Finset.mem_antidiagonal.mp hx, hd]
    rw [coeff_degFilter, coeff_degFilter]
    rcases hq with rfl | hq'
    · have h1 : deg x.1 = 0 := by omega
      have h2 : deg x.2 = 0 := by omega
      simp [h1, h2]
    · by_cases h1 : deg x.1 = M
      · have h2 : deg x.2 = M := by omega
        simp [h1, h2]
      · by_cases h1lt : M < deg x.1
        · have hc1 : q.coeff x.1 = 0 := notMem_support_iff.mp fun hm ↦ (hq' x.1 hm).not_gt h1lt
          simp [h1, hc1]
        · have h2lt : M < deg x.2 := by omega
          have hc2 : q.coeff x.2 = 0 := notMem_support_iff.mp fun hm ↦ (hq' x.2 hm).not_gt h2lt
          simp [h1, ne_of_gt h2lt, hc2]
  · simp only [hd, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [coeff_degFilter, coeff_degFilter]
    by_cases h1 : deg x.1 = M
    · have h2 : deg x.2 ≠ M := fun h2 ↦ hd <| by
        rw [← Finset.mem_antidiagonal.mp hx, hadd, h1, h2, two_mul]
      simp [h2]
    · simp [h1]

private lemma eq_zero_of_sum_sq_eq_zero {ι : Type*} {s : Finset ι}
    {h : ι → MvPolynomial (S ⊕ T) ℝ} (hsum : ∑ p ∈ s, h p ^ 2 = 0) {p : ι} (hp : p ∈ s) :
    h p = 0 := by
  refine MvPolynomial.funext fun x ↦ ?_
  have hev := congrArg (eval x) hsum
  simp only [map_sum, map_pow, map_zero] at hev
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hev p hp)

private lemma deg_eq_one_of_sum_sq_deg_eq_two {ι : Type*} {s : Finset ι}
    {g : ι → MvPolynomial (S ⊕ T) ℝ} {deg : ((S ⊕ T) →₀ ℕ) → ℕ}
    (hadd : ∀ d₁ d₂, deg (d₁ + d₂) = deg d₁ + deg d₂)
    (hP : ∀ m ∈ (∑ p ∈ s, g p ^ 2).support, deg m = 2)
    {p : ι} (hp : p ∈ s) {d : (S ⊕ T) →₀ ℕ} (hd : d ∈ (g p).support) :
    deg d = 1 := by
  classical
  have hzero_coeff : ∀ m : (S ⊕ T) →₀ ℕ, (0 : MvPolynomial (S ⊕ T) ℝ).coeff m = 0 := fun _ ↦ rfl
  have hne0 : deg d ≠ 0 := by
    intro hd0
    have hsum0 : ∑ q ∈ s, (degFilter deg 0 (g q)) ^ 2 = 0 := by
      rw [← Finset.sum_congr rfl fun q _ ↦ degFilter_two_mul_sq hadd (Or.inl rfl),
        ← degFilter_sum]
      ext m
      rw [coeff_degFilter, hzero_coeff]
      split_ifs with hm
      · exact notMem_support_iff.mp fun hmem ↦ by have := hP m hmem; omega
      · rfl
    have hc := congr_arg (fun q ↦ q.coeff d) (eq_zero_of_sum_sq_eq_zero hsum0 hp)
    rw [coeff_degFilter, hzero_coeff] at hc
    simp only [hd0, ↓reduceIte] at hc
    exact mem_support_iff.mp hd hc
  let U : Finset ((S ⊕ T) →₀ ℕ) := s.biUnion fun q ↦ (g q).support
  have hU_mem : d ∈ U := Finset.mem_biUnion.mpr ⟨p, hp, hd⟩
  let M : ℕ := U.sup deg
  have hM_le : M ≤ 1 := by
    by_contra hlt
    push Not at hlt
    have hbound : ∀ q ∈ s, ∀ m ∈ (g q).support, deg m ≤ M :=
      fun q hq m hm ↦ Finset.le_sup (f := deg) (Finset.mem_biUnion.mpr ⟨q, hq, hm⟩)
    have hsumM : ∑ q ∈ s, (degFilter deg M (g q)) ^ 2 = 0 := by
      rw [← Finset.sum_congr rfl fun q hq ↦ degFilter_two_mul_sq hadd (Or.inr (hbound q hq)),
        ← degFilter_sum]
      ext m
      rw [coeff_degFilter, hzero_coeff]
      split_ifs with hm
      · exact notMem_support_iff.mp fun hmem ↦ by have := hP m hmem; omega
      · rfl
    obtain ⟨m₀, hm₀U, hm₀M⟩ := Finset.exists_mem_eq_sup U ⟨d, hU_mem⟩ deg
    obtain ⟨q₀, hq₀, hm₀_supp⟩ := Finset.mem_biUnion.mp hm₀U
    have hc := congr_arg (fun q ↦ q.coeff m₀) (eq_zero_of_sum_sq_eq_zero hsumM hq₀)
    rw [coeff_degFilter, hzero_coeff] at hc
    have hm₀_eq : deg m₀ = M := hm₀M.symm
    simp only [hm₀_eq, ↓reduceIte] at hc
    exact mem_support_iff.mp hm₀_supp hc
  have hd_le : deg d ≤ 1 := (Finset.le_sup (f := deg) hU_mem).trans hM_le
  omega

/-- **Bidegree Rigidity for Biquadratic SOS Decompositions**: in every polynomial sum-of-squares
decomposition `∑ p ∈ s, g p ^ 2` of a biquadratic form, every summand `g p` (`p ∈ s`) is
automatically a bilinear form polynomial. -/
theorem isBilinearFormPoly_of_sum_sq_isBiquadraticFormPoly {ι : Type*} {s : Finset ι}
    {g : ι → MvPolynomial (S ⊕ T) ℝ} (hP : IsBiquadraticFormPoly (∑ p ∈ s, g p ^ 2))
    {p : ι} (hp : p ∈ s) : IsBilinearFormPoly (g p) :=
  fun _ hd ↦
    ⟨deg_eq_one_of_sum_sq_deg_eq_two leftDeg_add (fun m hm ↦ (hP m hm).1) hp hd,
      deg_eq_one_of_sum_sq_deg_eq_two rightDeg_add (fun m hm ↦ (hP m hm).2) hp hd⟩

/-- A polynomial `P : MvPolynomial (S ⊕ T) ℝ` is a *sum-of-squares (SOS) biquadratic form* if it
is a biquadratic form and can be written as a finite sum of squares of bilinear form polynomials. -/
def IsSOSBiquadratic (P : MvPolynomial (S ⊕ T) ℝ) : Prop :=
  IsBiquadraticFormPoly P ∧
    ∃ (r : ℕ) (f : Fin r → MvPolynomial (S ⊕ T) ℝ),
      (∀ p, IsBilinearFormPoly (f p)) ∧ P = ∑ p, f p ^ 2

/-- Definitional formula for `Optimization.SumOfSquares.IsSOSBiquadratic`. -/
theorem isSOSBiquadratic_def (P : MvPolynomial (S ⊕ T) ℝ) :
    IsSOSBiquadratic P =
      (IsBiquadraticFormPoly P ∧
        ∃ (r : ℕ) (f : Fin r → MvPolynomial (S ⊕ T) ℝ),
          (∀ p, IsBilinearFormPoly (f p)) ∧ P = ∑ p, f p ^ 2) := rfl

theorem isSOSBiquadratic_iff {P : MvPolynomial (S ⊕ T) ℝ} :
    IsSOSBiquadratic P ↔
      IsBiquadraticFormPoly P ∧
        ∃ (r : ℕ) (f : Fin r → MvPolynomial (S ⊕ T) ℝ),
          (∀ p, IsBilinearFormPoly (f p)) ∧ P = ∑ p, f p ^ 2 := Iff.rfl

/-- `IsSOSBiquadratic P` holds iff `P` is a finite sum of squares of bilinear form polynomials. -/
theorem isSOSBiquadratic_iff_exists_bilinear_sum_sq {P : MvPolynomial (S ⊕ T) ℝ} :
    IsSOSBiquadratic P ↔
      ∃ (r : ℕ) (f : Fin r → MvPolynomial (S ⊕ T) ℝ),
        (∀ p, IsBilinearFormPoly (f p)) ∧ P = ∑ p, f p ^ 2 :=
  ⟨fun hP ↦ hP.2, fun ⟨r, f, hf, hP⟩ ↦
    ⟨hP ▸ IsBiquadraticFormPoly.sum Finset.univ fun p _ ↦ (hf p).sq, r, f, hf, hP⟩⟩

/-- Zero is an SOS biquadratic form. -/
theorem isSOSBiquadratic_zero : IsSOSBiquadratic (0 : MvPolynomial (S ⊕ T) ℝ) :=
  ⟨isBiquadraticFormPoly_zero, 0, Fin.elim0, fun p ↦ p.elim0, by simp⟩
/-- Every SOS biquadratic form is a biquadratic form polynomial. -/
theorem IsSOSBiquadratic.isBiquadraticFormPoly {P : MvPolynomial (S ⊕ T) ℝ}
    (hP : IsSOSBiquadratic P) : IsBiquadraticFormPoly P := hP.1
/-- Every SOS biquadratic form is a sum of squares in `MvPolynomial (S ⊕ T) ℝ`. -/
theorem IsSOSBiquadratic.isSumSq {P : MvPolynomial (S ⊕ T) ℝ} (hP : IsSOSBiquadratic P) :
    IsSumSq P := by obtain ⟨r, f, -, rfl⟩ := hP.2; exact IsSumSq.sum_sq Finset.univ f
/-- SOS biquadratic forms are closed under addition. -/
theorem IsSOSBiquadratic.add {P Q : MvPolynomial (S ⊕ T) ℝ}
    (hP : IsSOSBiquadratic P) (hQ : IsSOSBiquadratic Q) : IsSOSBiquadratic (P + Q) := by
  obtain ⟨r₁, f₁, hf₁, rfl⟩ := hP.2; obtain ⟨r₂, f₂, hf₂, rfl⟩ := hQ.2
  refine isSOSBiquadratic_iff_exists_bilinear_sum_sq.mpr
    ⟨r₁ + r₂, Fin.append f₁ f₂, fun i ↦ ?_, by rw [Fin.sum_univ_add]; simp⟩
  exact Fin.addCases (fun i₁ ↦ by simpa using hf₁ i₁) (fun i₂ ↦ by simpa using hf₂ i₂) i
/-- SOS biquadratic forms are closed under nonnegative scalar multiplication. -/
theorem IsSOSBiquadratic.smul {P : MvPolynomial (S ⊕ T) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hP : IsSOSBiquadratic P) : IsSOSBiquadratic (c • P) := by
  obtain ⟨r, f, hf, rfl⟩ := hP.2
  refine isSOSBiquadratic_iff_exists_bilinear_sum_sq.mpr
    ⟨r, fun p ↦ Real.sqrt c • f p, fun p ↦ (hf p).smul _, ?_⟩
  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by rw [smul_pow, Real.sq_sqrt hc]

private lemma exists_fin_sum_sq_of_isSumSq {σ : Type*} {P : MvPolynomial σ ℝ} (hP : IsSumSq P) :
    ∃ (r : ℕ) (g : Fin r → MvPolynomial σ ℝ), P = ∑ p, g p ^ 2 := by
  induction hP with
  | zero => exact ⟨0, Fin.elim0, by simp⟩
  | @sq_add a b _ ih =>
    obtain ⟨r, g, rfl⟩ := ih
    exact ⟨r + 1, Fin.cons a g, by rw [Fin.sum_univ_succ, Fin.cons_zero, sq]; simp⟩

/-- **Bidegree Rigidity Equivalence**: `P` is an SOS biquadratic form iff it is a biquadratic form
and a polynomial sum of squares. -/
theorem isSOSBiquadratic_iff_isBiquadraticFormPoly_and_isSumSq {P : MvPolynomial (S ⊕ T) ℝ} :
    IsSOSBiquadratic P ↔ IsBiquadraticFormPoly P ∧ IsSumSq P := by
  refine ⟨fun hP ↦ ⟨hP.isBiquadraticFormPoly, hP.isSumSq⟩, fun ⟨hbiq, hsos⟩ ↦ ?_⟩
  obtain ⟨r, g, rfl⟩ := exists_fin_sum_sq_of_isSumSq hsos
  exact ⟨hbiq, r, g, fun p ↦ isBilinearFormPoly_of_sum_sq_isBiquadraticFormPoly hbiq
    (Finset.mem_univ p), rfl⟩

/-- On finite index blocks `S` and `T`, `IsSOSBiquadratic P` holds iff
`P = ∑ p : Fin r, (bilinearFormPoly (B p)) ^ 2` for some `B : Fin r → Matrix S T ℝ`. -/
theorem isSOSBiquadratic_iff_exists_matrix [Fintype S] [Fintype T]
    {P : MvPolynomial (S ⊕ T) ℝ} :
    IsSOSBiquadratic P ↔
      ∃ (r : ℕ) (B : Fin r → Matrix S T ℝ), P = ∑ p, (bilinearFormPoly (B p)) ^ 2 := by
  rw [isSOSBiquadratic_iff_exists_bilinear_sum_sq]
  refine ⟨fun ⟨r, f, hf, hP⟩ ↦ ⟨r, fun p ↦ bilinearFormCoeff (f p), ?_⟩,
    fun ⟨r, B, hP⟩ ↦ ⟨r, fun p ↦ bilinearFormPoly (B p),
      fun p ↦ isBilinearFormPoly_bilinearFormPoly (B p), hP⟩⟩
  exact hP.trans <| Finset.sum_congr rfl fun p _ ↦ by rw [bilinearFormPoly_bilinearFormCoeff (hf p)]

/-- The *biquadratic SOS rank* `sos(P)`: the minimum `r : ℕ` such that `P = ∑ p : Fin r, f p ^ 2`
with each `f p` bilinear, or `0` if `P` is not an SOS biquadratic form. -/
noncomputable def biquadraticSosRankOf (P : MvPolynomial (S ⊕ T) ℝ) : ℕ :=
  sInf { r : ℕ | ∃ f : Fin r → MvPolynomial (S ⊕ T) ℝ,
    (∀ p, IsBilinearFormPoly (f p)) ∧ P = ∑ p, f p ^ 2 }
/-- Definitional formula for `Optimization.SumOfSquares.biquadraticSosRankOf`. -/
theorem biquadraticSosRankOf_def (P : MvPolynomial (S ⊕ T) ℝ) :
    biquadraticSosRankOf P = sInf { r : ℕ | ∃ f : Fin r → MvPolynomial (S ⊕ T) ℝ,
      (∀ p, IsBilinearFormPoly (f p)) ∧ P = ∑ p, f p ^ 2 } := rfl
@[simp] theorem biquadraticSosRankOf_zero :
    biquadraticSosRankOf (0 : MvPolynomial (S ⊕ T) ℝ) = 0 :=
  Nat.eq_zero_of_le_zero <| Nat.sInf_le ⟨Fin.elim0, fun p ↦ p.elim0, by simp⟩
/-- If `P` is not an SOS biquadratic form, then `biquadraticSosRankOf P = 0`. -/
theorem biquadraticSosRankOf_of_not_isSOSBiquadratic {P : MvPolynomial (S ⊕ T) ℝ}
    (hP : ¬ IsSOSBiquadratic P) : biquadraticSosRankOf P = 0 := by
  rw [biquadraticSosRankOf_def, Nat.sInf_eq_zero]; right; ext r
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  exact fun ⟨f, hf, heq⟩ ↦ hP (isSOSBiquadratic_iff_exists_bilinear_sum_sq.mpr ⟨r, f, hf, heq⟩)
/-- Every SOS biquadratic form `P` admits an optimal decomposition into `biquadraticSosRankOf P`
squares of bilinear form polynomials. -/
theorem IsSOSBiquadratic.exists_eq_sum_sq_biquadraticSosRankOf {P : MvPolynomial (S ⊕ T) ℝ}
    (hP : IsSOSBiquadratic P) :
    ∃ f : Fin (biquadraticSosRankOf P) → MvPolynomial (S ⊕ T) ℝ,
      (∀ p, IsBilinearFormPoly (f p)) ∧ P = ∑ p, f p ^ 2 :=
  let ⟨r, f, hf, heq⟩ := hP.2
  Nat.sInf_mem (s := { k : ℕ | ∃ g : Fin k → MvPolynomial (S ⊕ T) ℝ,
    (∀ p, IsBilinearFormPoly (g p)) ∧ P = ∑ p, g p ^ 2 }) ⟨r, f, hf, heq⟩
/-- Every SOS biquadratic form `P` on finite index blocks `S` and `T` admits an optimal
decomposition into `biquadraticSosRankOf P` squares of matrix bilinear forms. -/
theorem IsSOSBiquadratic.exists_matrix_eq_sum_sq_biquadraticSosRankOf [Fintype S] [Fintype T]
    {P : MvPolynomial (S ⊕ T) ℝ} (hP : IsSOSBiquadratic P) :
    ∃ B : Fin (biquadraticSosRankOf P) → Matrix S T ℝ,
      P = ∑ p, (bilinearFormPoly (B p)) ^ 2 := by
  obtain ⟨f, hf, hsum⟩ := hP.exists_eq_sum_sq_biquadraticSosRankOf
  exact ⟨fun p ↦ bilinearFormCoeff (f p),
    hsum.trans <| Finset.sum_congr rfl fun p _ ↦ by rw [bilinearFormPoly_bilinearFormCoeff (hf p)]⟩
/-- Any bilinear-square representation of `P` of length `r` gives `biquadraticSosRankOf P ≤ r`. -/
theorem biquadraticSosRankOf_le_of_eq_sum_sq {P : MvPolynomial (S ⊕ T) ℝ} {r : ℕ}
    {f : Fin r → MvPolynomial (S ⊕ T) ℝ} (hf : ∀ p, IsBilinearFormPoly (f p))
    (hP : P = ∑ p, f p ^ 2) : biquadraticSosRankOf P ≤ r := Nat.sInf_le ⟨f, hf, hP⟩
/-- Any matrix bilinear-square representation of `P` of length `r` gives
`biquadraticSosRankOf P ≤ r`. -/
theorem biquadraticSosRankOf_le_of_matrix_eq_sum_sq [Fintype S] [Fintype T]
    {P : MvPolynomial (S ⊕ T) ℝ} {r : ℕ} (B : Fin r → Matrix S T ℝ)
    (hP : P = ∑ p, (bilinearFormPoly (B p)) ^ 2) : biquadraticSosRankOf P ≤ r :=
  biquadraticSosRankOf_le_of_eq_sum_sq (fun p ↦ isBilinearFormPoly_bilinearFormPoly (B p)) hP
/-- Lower-bound characterization of `biquadraticSosRankOf P` for an SOS biquadratic form `P`. -/
theorem IsSOSBiquadratic.le_biquadraticSosRankOf_iff {P : MvPolynomial (S ⊕ T) ℝ}
    (hP : IsSOSBiquadratic P) {k : ℕ} :
    k ≤ biquadraticSosRankOf P ↔ ∀ (r : ℕ) (f : Fin r → MvPolynomial (S ⊕ T) ℝ),
      (∀ p, IsBilinearFormPoly (f p)) → P = ∑ p, f p ^ 2 → k ≤ r :=
  let ⟨r₀, f₀, hf₀, heq₀⟩ := hP.2
  ⟨fun hk _ _ hf heq ↦ hk.trans (biquadraticSosRankOf_le_of_eq_sum_sq hf heq),
    fun H ↦ le_csInf ⟨r₀, f₀, hf₀, heq₀⟩ fun r ⟨f, hf, heq⟩ ↦ H r f hf heq⟩
/-- For an SOS biquadratic form `P`, `biquadraticSosRankOf P = 0` holds iff `P = 0`. -/
theorem IsSOSBiquadratic.biquadraticSosRankOf_eq_zero_iff {P : MvPolynomial (S ⊕ T) ℝ}
    (hP : IsSOSBiquadratic P) : biquadraticSosRankOf P = 0 ↔ P = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ h0 ▸ biquadraticSosRankOf_zero⟩
  obtain ⟨f, -, hsum⟩ := hP.exists_eq_sum_sq_biquadraticSosRankOf
  exact hsum.trans (Finset.univ_eq_empty_iff.mpr (Fin.isEmpty_iff.mpr h0) ▸ Finset.sum_empty)
end BidegreeRigidity

/-! ### 5. Variable-embedding invariance, dimension upper bound, and orthonormal lower bounds -/

section InvarianceAndBounds

private lemma leftDeg_mapDomain_sumMap {S₁ S₂ T₁ T₂ : Type*} (fS : S₁ → S₂) (fT : T₁ → T₂)
    (d : (S₁ ⊕ T₁) →₀ ℕ) : leftDeg (d.mapDomain (Sum.map fS fT)) = leftDeg d := by
  classical
  induction d using Finsupp.induction with
  | zero => simp
  | single_add a b d _ _ ih =>
    cases a <;> simp [Finsupp.mapDomain_add, Finsupp.mapDomain_single, ih]

private lemma rightDeg_mapDomain_sumMap {S₁ S₂ T₁ T₂ : Type*} (fS : S₁ → S₂) (fT : T₁ → T₂)
    (d : (S₁ ⊕ T₁) →₀ ℕ) : rightDeg (d.mapDomain (Sum.map fS fT)) = rightDeg d := by
  classical
  induction d using Finsupp.induction with
  | zero => simp
  | single_add a b d _ _ ih =>
    cases a <;> simp [Finsupp.mapDomain_add, Finsupp.mapDomain_single, ih]

private lemma isBilinearFormPoly_rename_sumMap {S₁ S₂ T₁ T₂ : Type*} (fS : S₁ → S₂)
    (fT : T₁ → T₂) {f : MvPolynomial (S₁ ⊕ T₁) ℝ} (hf : IsBilinearFormPoly f) :
    IsBilinearFormPoly (rename (Sum.map fS fT) f) := by
  intro d hd
  obtain ⟨d₀, rfl, hd₀_ne⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.mp hd)
  rw [leftDeg_mapDomain_sumMap, rightDeg_mapDomain_sumMap]
  exact hf d₀ (mem_support_iff.mpr hd₀_ne)

private lemma isBilinearFormPoly_killCompl_sumMap {S₁ S₂ T₁ T₂ : Type*} {fS : S₁ → S₂}
    {fT : T₁ → T₂} (hfS : Function.Injective fS) (hfT : Function.Injective fT)
    {g : MvPolynomial (S₂ ⊕ T₂) ℝ} (hg : IsBilinearFormPoly g) :
    IsBilinearFormPoly (g.killCompl (hfS.sumMap hfT)) := by
  classical
  rw [g.as_sum, map_sum]
  refine IsBilinearFormPoly.sum g.support fun d hd ↦ ?_
  obtain ⟨i₂, j₂, rfl⟩ := leftDeg_eq_one_and_rightDeg_eq_one_iff.mp (hg d hd)
  rw [← C_mul_X_inl_mul_X_inr_eq_monomial, map_mul, map_mul, killCompl_C]
  simp only [killCompl, aeval_X]
  by_cases hi : Sum.inl i₂ ∈ Set.range (Sum.map fS fT)
  · simp only [hi, ↓reduceDIte]
    by_cases hj : Sum.inr j₂ ∈ Set.range (Sum.map fS fT)
    · simp only [hj, ↓reduceDIte]
      rcases hi with ⟨i₁ | j₁, hv₁⟩
      · rcases hj with ⟨i₁' | j₁, hw₁⟩
        · simp at hw₁
        · have hsymm1 : (Equiv.ofInjective (Sum.map fS fT) (hfS.sumMap hfT)).symm
              ⟨Sum.inl i₂, ⟨Sum.inl i₁, hv₁⟩⟩ = Sum.inl i₁ :=
            (Equiv.ofInjective _ (hfS.sumMap hfT)).injective (by simp [hv₁])
          have hsymm2 : (Equiv.ofInjective (Sum.map fS fT) (hfS.sumMap hfT)).symm
              ⟨Sum.inr j₂, ⟨Sum.inr j₁, hw₁⟩⟩ = Sum.inr j₁ :=
            (Equiv.ofInjective _ (hfS.sumMap hfT)).injective (by simp [hw₁])
          rw [hsymm1, hsymm2]
          exact isBilinearFormPoly_C_mul_X_inl_mul_X_inr _ i₁ j₁
      · simp at hv₁
    · simp only [hj, ↓reduceDIte, mul_zero]; exact isBilinearFormPoly_zero
  · simp only [hi, ↓reduceDIte, mul_zero, zero_mul]; exact isBilinearFormPoly_zero

/-- Injective relabeling of the two variable blocks preserves `IsSOSBiquadratic`. -/
theorem IsSOSBiquadratic.rename_sumMap {S₁ S₂ T₁ T₂ : Type*} {fS : S₁ → S₂} {fT : T₁ → T₂}
    {P : MvPolynomial (S₁ ⊕ T₁) ℝ} (hP : IsSOSBiquadratic P) :
    IsSOSBiquadratic (MvPolynomial.rename (Sum.map fS fT) P) := by
  obtain ⟨r, f, hf, rfl⟩ := hP.2
  refine isSOSBiquadratic_iff_exists_bilinear_sum_sq.mpr
    ⟨r, fun p ↦ MvPolynomial.rename (Sum.map fS fT) (f p),
      fun p ↦ isBilinearFormPoly_rename_sumMap fS fT (hf p), by simp [map_sum, map_pow]⟩

/-- Injective embeddings `fS : S₁ → S₂` and `fT : T₁ → T₂` preserve `biquadraticSosRankOf`. -/
theorem biquadraticSosRankOf_rename_sumMap_of_injective {S₁ S₂ T₁ T₂ : Type*}
    {fS : S₁ → S₂} {fT : T₁ → T₂} (hfS : Function.Injective fS)
    (hfT : Function.Injective fT) (P : MvPolynomial (S₁ ⊕ T₁) ℝ) :
    biquadraticSosRankOf (MvPolynomial.rename (Sum.map fS fT) P) = biquadraticSosRankOf P := by
  rw [biquadraticSosRankOf_def, biquadraticSosRankOf_def]
  congr 1; ext r
  refine ⟨fun ⟨g, hg, heq⟩ ↦ ?_, fun ⟨f, hf, heq⟩ ↦ ?_⟩
  · exact ⟨fun p ↦ (g p).killCompl (hfS.sumMap hfT),
      fun p ↦ isBilinearFormPoly_killCompl_sumMap hfS hfT (hg p),
      by simpa [killCompl_rename_app, map_sum, map_pow] using
        congr_arg (killCompl (hfS.sumMap hfT)) heq⟩
  · exact ⟨fun p ↦ MvPolynomial.rename (Sum.map fS fT) (f p),
      fun p ↦ isBilinearFormPoly_rename_sumMap fS fT (hf p), by rw [heq]; simp [map_sum, map_pow]⟩

/-- Bijections on the two variable blocks preserve `biquadraticSosRankOf`. -/
theorem biquadraticSosRankOf_rename {S S' T T' : Type*} (eS : S ≃ S') (eT : T ≃ T')
    (P : MvPolynomial (S ⊕ T) ℝ) :
    biquadraticSosRankOf (MvPolynomial.rename (Equiv.sumCongr eS eT) P) =
      biquadraticSosRankOf P :=
  biquadraticSosRankOf_rename_sumMap_of_injective eS.injective eT.injective P

private lemma isBilinearFormPoly_rename_sumComm {S T : Type*} {f : MvPolynomial (S ⊕ T) ℝ}
    (hf : IsBilinearFormPoly f) :
    IsBilinearFormPoly (MvPolynomial.rename (Equiv.sumComm S T) f) := by
  intro d hd
  obtain ⟨d₀, rfl, hd₀_ne⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.mp hd)
  rw [leftDeg_mapDomain_sumComm, rightDeg_mapDomain_sumComm]
  exact (hf d₀ (mem_support_iff.mpr hd₀_ne)).symm

/-- Swapping the two variable blocks `S ⊕ T ≃ T ⊕ S` preserves `IsSOSBiquadratic`. -/
theorem IsSOSBiquadratic.rename_sumComm {S T : Type*} {P : MvPolynomial (S ⊕ T) ℝ}
    (hP : IsSOSBiquadratic P) :
    IsSOSBiquadratic (MvPolynomial.rename (Equiv.sumComm S T) P) := by
  obtain ⟨r, f, hf, rfl⟩ := hP.2
  refine isSOSBiquadratic_iff_exists_bilinear_sum_sq.mpr
    ⟨r, fun p ↦ MvPolynomial.rename (Equiv.sumComm S T) (f p),
      fun p ↦ isBilinearFormPoly_rename_sumComm (hf p), by simp [map_sum, map_pow]⟩

/-- Swapping the two variable blocks `S ⊕ T ≃ T ⊕ S` preserves `biquadraticSosRankOf`. -/
theorem biquadraticSosRankOf_rename_sumComm {S T : Type*} (P : MvPolynomial (S ⊕ T) ℝ) :
    biquadraticSosRankOf (MvPolynomial.rename (Equiv.sumComm S T) P) =
      biquadraticSosRankOf P := by
  rw [biquadraticSosRankOf_def, biquadraticSosRankOf_def]
  congr 1; ext r
  refine ⟨fun ⟨g, hg, heq⟩ ↦ ?_, fun ⟨f, hf, heq⟩ ↦ ?_⟩
  · exact ⟨fun p ↦ MvPolynomial.rename (Equiv.sumComm T S) (g p),
      fun p ↦ isBilinearFormPoly_rename_sumComm (hg p),
      by simpa [rename_rename, map_sum, map_pow] using
        congr_arg (MvPolynomial.rename (Equiv.sumComm T S)) heq⟩
  · exact ⟨fun p ↦ MvPolynomial.rename (Equiv.sumComm S T) (f p),
      fun p ↦ isBilinearFormPoly_rename_sumComm (hf p), by rw [heq]; simp [map_sum, map_pow]⟩

private lemma euclideanSpace_inner_toLp {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫ = ∑ i : ι, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

/-- **Dimension Upper Bound for Biquadratic SOS Rank**: for finite index blocks `S` and `T`,
every SOS biquadratic form `P` on `S ⊕ T` satisfies
`biquadraticSosRankOf P ≤ Fintype.card S * Fintype.card T`. -/
theorem biquadraticSosRankOf_le_card_mul {S T : Type*} [Fintype S] [Fintype T]
    {P : MvPolynomial (S ⊕ T) ℝ} (hP : IsSOSBiquadratic P) :
    biquadraticSosRankOf P ≤ Fintype.card S * Fintype.card T := by
  obtain ⟨r, B, rfl⟩ := isSOSBiquadratic_iff_exists_matrix.mp hP
  let L : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] Matrix S T ℝ :=
    { toFun := fun u ↦ ∑ p : Fin r, u p • B p
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a u ↦ by simp [Finset.smul_sum, mul_smul] }
  have hdimW_eq : Module.finrank ℝ (LinearMap.ker L)ᗮ = Module.finrank ℝ (LinearMap.range L) := by
    have h1 := (LinearMap.ker L).finrank_add_finrank_orthogonal
    have h2 := L.finrank_range_add_finrank_ker
    omega
  have hdimW_le : Module.finrank ℝ (LinearMap.ker L)ᗮ ≤ Fintype.card S * Fintype.card T := by
    calc Module.finrank ℝ (LinearMap.ker L)ᗮ
        = Module.finrank ℝ (LinearMap.range L) := hdimW_eq
      _ ≤ Module.finrank ℝ (Matrix S T ℝ) := Submodule.finrank_le _
      _ = Fintype.card S * Fintype.card T := by simp [Module.finrank_matrix]
  let c : S → T → EuclideanSpace ℝ (Fin r) := fun i j ↦ WithLp.toLp 2 fun p : Fin r ↦ B p i j
  have hcW : ∀ i j, c i j ∈ (LinearMap.ker L)ᗮ := by
    intro i j; rw [Submodule.mem_orthogonal]; intro u hu
    have hij := congr_arg (fun M : Matrix S T ℝ ↦ M i j) (LinearMap.mem_ker.mp hu)
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.zero_apply] at hij
    have hu_lp : u = WithLp.toLp 2 (fun p ↦ u p) := rfl
    rw [hu_lp, euclideanSpace_inner_toLp]; exact hij
  let w : S → T → (LinearMap.ker L)ᗮ := fun i j ↦ ⟨c i j, hcW i j⟩
  let e : OrthonormalBasis (Fin (Module.finrank ℝ (LinearMap.ker L)ᗮ)) ℝ (LinearMap.ker L)ᗮ :=
    stdOrthonormalBasis ℝ (LinearMap.ker L)ᗮ
  let Cmat : Fin (Module.finrank ℝ (LinearMap.ker L)ᗮ) → Matrix S T ℝ :=
    fun q ↦ Matrix.of fun i j ↦ ⟪e q, w i j⟫
  have hsum_eq :
      ∑ p : Fin r, (bilinearFormPoly (B p)) ^ 2 =
        ∑ q : Fin (Module.finrank ℝ (LinearMap.ker L)ᗮ), (bilinearFormPoly (Cmat q)) ^ 2 := by
    have hinner : ∀ (i₁ i₂ : S) (j₁ j₂ : T),
        (∑ p : Fin r, B p i₁ j₁ * B p i₂ j₂) =
          ∑ q : Fin (Module.finrank ℝ (LinearMap.ker L)ᗮ), Cmat q i₁ j₁ * Cmat q i₂ j₂ := by
      intro i₁ i₂ j₁ j₂
      have hp := e.sum_inner_mul_inner (w i₁ j₁) (w i₂ j₂)
      have hw : ⟪w i₁ j₁, w i₂ j₂⟫ = ∑ p : Fin r, B p i₁ j₁ * B p i₂ j₂ :=
        euclideanSpace_inner_toLp _ _
      rw [← hw, ← hp]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp only [Cmat, Matrix.of_apply]
      rw [real_inner_comm (w i₁ j₁) (e q)]
    ext d
    by_cases hd : leftDeg d = 2 ∧ rightDeg d = 2
    · obtain ⟨i₁, i₂, j₁, j₂, rfl⟩ := leftDeg_eq_two_and_rightDeg_eq_two_iff.mp hd
      by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂
      · subst hi hj
        rw [coeff_biquadMonomial_diag_sum_bilinearFormPoly_sq,
          coeff_biquadMonomial_diag_sum_bilinearFormPoly_sq]
        simp_rw [sq]; exact hinner i₁ i₁ j₁ j₁
      · subst hi
        rw [coeff_biquadMonomial_same_row_sum_bilinearFormPoly_sq _ _ hj,
          coeff_biquadMonomial_same_row_sum_bilinearFormPoly_sq _ _ hj, hinner]
      · subst hj
        rw [coeff_biquadMonomial_same_col_sum_bilinearFormPoly_sq _ hi,
          coeff_biquadMonomial_same_col_sum_bilinearFormPoly_sq _ hi, hinner]
      · rw [coeff_biquadMonomial_nondeg_sum_bilinearFormPoly_sq _ hi hj,
          coeff_biquadMonomial_nondeg_sum_bilinearFormPoly_sq _ hi hj, hinner, hinner]
    · have h1 : (∑ p : Fin r, (bilinearFormPoly (B p)) ^ 2).coeff d = 0 :=
        notMem_support_iff.mp fun hm ↦ hd
          (IsBiquadraticFormPoly.sum Finset.univ
            (fun p _ ↦ (isBilinearFormPoly_bilinearFormPoly (B p)).sq) d hm)
      have h2 : (∑ q : Fin (Module.finrank ℝ (LinearMap.ker L)ᗮ),
          (bilinearFormPoly (Cmat q)) ^ 2).coeff d = 0 :=
        notMem_support_iff.mp fun hm ↦ hd
          (IsBiquadraticFormPoly.sum Finset.univ
            (fun q _ ↦ (isBilinearFormPoly_bilinearFormPoly (Cmat q)).sq) d hm)
      rw [h1, h2]
  exact (biquadraticSosRankOf_le_of_matrix_eq_sum_sq Cmat hsum_eq).trans hdimW_le

/-- Matrix-decomposition lower-bound criterion for `biquadraticSosRankOf P`. -/
theorem le_biquadraticSosRankOf_of_forall_matrix_decomp {S T : Type*} [Fintype S] [Fintype T]
    {P : MvPolynomial (S ⊕ T) ℝ} (hP : IsSOSBiquadratic P) {k : ℕ}
    (h : ∀ (r : ℕ) (B : Fin r → Matrix S T ℝ),
      P = ∑ p, (bilinearFormPoly (B p)) ^ 2 → k ≤ r) :
    k ≤ biquadraticSosRankOf P := by
  obtain ⟨B, hB⟩ := hP.exists_matrix_eq_sum_sq_biquadraticSosRankOf
  exact h (biquadraticSosRankOf P) B hB

private lemma card_le_of_orthonormal_euclideanSpace {ι : Type*} [Fintype ι] {r : ℕ}
    {v : ι → EuclideanSpace ℝ (Fin r)} (hv : Orthonormal ℝ v) : Fintype.card ι ≤ r :=
  hv.linearIndependent.fintype_card_le_finrank.trans_eq (finrank_euclideanSpace_fin (𝕜 := ℝ))

/-- **Orthonormal Lower-Bound Criterion for Biquadratic SOS Rank**: if every matrix
bilinear-square decomposition `P = ∑ p : Fin r, (bilinearFormPoly (B p)) ^ 2` of an SOS
biquadratic form `P` admits an `ι`-indexed orthonormal family in `EuclideanSpace ℝ (Fin r)`, then
`Fintype.card ι ≤ biquadraticSosRankOf P`. -/
theorem card_le_biquadraticSosRankOf_of_orthonormal {S T ι : Type*} [Fintype S] [Fintype T]
    [Fintype ι] {P : MvPolynomial (S ⊕ T) ℝ} (hP : IsSOSBiquadratic P)
    (h : ∀ (r : ℕ) (B : Fin r → Matrix S T ℝ),
      P = ∑ p, (bilinearFormPoly (B p)) ^ 2 →
        ∃ v : ι → EuclideanSpace ℝ (Fin r), Orthonormal ℝ v) :
    Fintype.card ι ≤ biquadraticSosRankOf P :=
  le_biquadraticSosRankOf_of_forall_matrix_decomp hP fun r B hB ↦
    let ⟨_, hv⟩ := h r B hB
    card_le_of_orthonormal_euclideanSpace hv

end InvarianceAndBounds

/-! ### 6. Maximal biquadratic SOS rank `maxBiquadraticSosRank m n` -/

section MaxBiquadraticRank

/-- The set of SOS ranks achieved by SOS `m × n` biquadratic forms on `Fin m ⊕ Fin n`. -/
def biquadraticSosRankSet (m n : ℕ) : Set ℕ :=
  { r : ℕ | ∃ P : MvPolynomial (Fin m ⊕ Fin n) ℝ,
    IsSOSBiquadratic P ∧ biquadraticSosRankOf P = r }

/-- Definitional formula for `Optimization.SumOfSquares.biquadraticSosRankSet`. -/
theorem biquadraticSosRankSet_def (m n : ℕ) :
    biquadraticSosRankSet m n = { r : ℕ | ∃ P : MvPolynomial (Fin m ⊕ Fin n) ℝ,
      IsSOSBiquadratic P ∧ biquadraticSosRankOf P = r } := rfl
@[simp, grind =] theorem mem_biquadraticSosRankSet_iff {m n r : ℕ} :
    r ∈ biquadraticSosRankSet m n ↔
      ∃ P : MvPolynomial (Fin m ⊕ Fin n) ℝ, IsSOSBiquadratic P ∧ biquadraticSosRankOf P = r :=
  Iff.rfl
/-- The set `biquadraticSosRankSet m n` is bounded above by `m * n`. -/
theorem bddAbove_biquadraticSosRankSet (m n : ℕ) : BddAbove (biquadraticSosRankSet m n) :=
  ⟨m * n, fun _ ⟨_, hP, hr⟩ ↦ hr ▸ (biquadraticSosRankOf_le_card_mul hP).trans_eq (by simp)⟩
/-- The set `biquadraticSosRankSet m n` is nonempty. -/
theorem nonempty_biquadraticSosRankSet (m n : ℕ) : (biquadraticSosRankSet m n).Nonempty :=
  ⟨0, 0, isSOSBiquadratic_zero, biquadraticSosRankOf_zero⟩

/-- The *maximal biquadratic SOS rank* `BSR(m, n)`, defined as the supremum of
`biquadraticSosRankOf P` over all SOS biquadratic forms `P` on `Fin m ⊕ Fin n`. -/
noncomputable def maxBiquadraticSosRank (m n : ℕ) : ℕ :=
  sSup { r : ℕ | ∃ P : MvPolynomial (Fin m ⊕ Fin n) ℝ,
    IsSOSBiquadratic P ∧ biquadraticSosRankOf P = r }
/-- Definitional formula for `Optimization.SumOfSquares.maxBiquadraticSosRank`. -/
theorem maxBiquadraticSosRank_def (m n : ℕ) :
    maxBiquadraticSosRank m n = sSup { r : ℕ | ∃ P : MvPolynomial (Fin m ⊕ Fin n) ℝ,
      IsSOSBiquadratic P ∧ biquadraticSosRankOf P = r } := rfl
/-- `maxBiquadraticSosRank m n` equals `sSup (biquadraticSosRankSet m n)`. -/
theorem maxBiquadraticSosRank_eq_sSup (m n : ℕ) :
    maxBiquadraticSosRank m n = sSup (biquadraticSosRankSet m n) := rfl

/-- Every SOS `m × n` biquadratic form `P` satisfies
`biquadraticSosRankOf P ≤ maxBiquadraticSosRank m n`. -/
theorem biquadraticSosRankOf_le_maxBiquadraticSosRank {m n : ℕ}
    {P : MvPolynomial (Fin m ⊕ Fin n) ℝ} (hP : IsSOSBiquadratic P) :
    biquadraticSosRankOf P ≤ maxBiquadraticSosRank m n :=
  le_csSup (bddAbove_biquadraticSosRankSet m n) ⟨P, hP, rfl⟩
/-- Every SOS biquadratic form `P` on finite index blocks `S` and `T` with `Fintype.card S = m`
and `Fintype.card T = n` satisfies `biquadraticSosRankOf P ≤ maxBiquadraticSosRank m n`. -/
theorem biquadraticSosRankOf_le_maxBiquadraticSosRank_of_card {S T : Type*}
    [Fintype S] [Fintype T] {m n : ℕ} (hm : Fintype.card S = m) (hn : Fintype.card T = n)
    {P : MvPolynomial (S ⊕ T) ℝ} (hP : IsSOSBiquadratic P) :
    biquadraticSosRankOf P ≤ maxBiquadraticSosRank m n := by
  rw [← biquadraticSosRankOf_rename (Fintype.equivFinOfCardEq hm) (Fintype.equivFinOfCardEq hn) P]
  exact biquadraticSosRankOf_le_maxBiquadraticSosRank hP.rename_sumMap
/-- For every `m, n : ℕ`, `maxBiquadraticSosRank m n` is attained by an SOS `m × n` biquadratic
form. -/
theorem exists_isSOSBiquadratic_biquadraticSosRankOf_eq_maxBiquadraticSosRank (m n : ℕ) :
    ∃ P : MvPolynomial (Fin m ⊕ Fin n) ℝ,
      IsSOSBiquadratic P ∧ biquadraticSosRankOf P = maxBiquadraticSosRank m n :=
  Nat.sSup_mem (nonempty_biquadraticSosRankSet m n) (bddAbove_biquadraticSosRankSet m n)

/-- Universal upper bound `maxBiquadraticSosRank m n ≤ m * n`. -/
theorem maxBiquadraticSosRank_le_mul (m n : ℕ) : maxBiquadraticSosRank m n ≤ m * n :=
  csSup_le (nonempty_biquadraticSosRankSet m n) fun _ ⟨_, hP, hr⟩ ↦
    hr ▸ (biquadraticSosRankOf_le_card_mul hP).trans_eq (by simp)
/-- Symmetry of maximal biquadratic SOS rank:
`maxBiquadraticSosRank m n = maxBiquadraticSosRank n m`. -/
theorem maxBiquadraticSosRank_comm (m n : ℕ) :
    maxBiquadraticSosRank m n = maxBiquadraticSosRank n m := by
  rw [maxBiquadraticSosRank_eq_sSup, maxBiquadraticSosRank_eq_sSup]; congr 1; ext r
  exact ⟨fun ⟨P, hP, hr⟩ ↦ ⟨MvPolynomial.rename (Equiv.sumComm (Fin m) (Fin n)) P,
      hP.rename_sumComm, by rwa [biquadraticSosRankOf_rename_sumComm]⟩,
    fun ⟨Q, hQ, hr⟩ ↦ ⟨MvPolynomial.rename (Equiv.sumComm (Fin n) (Fin m)) Q,
      hQ.rename_sumComm, by rwa [biquadraticSosRankOf_rename_sumComm]⟩⟩
/-- Monotonicity of maximal biquadratic SOS rank in both block dimensions. -/
theorem maxBiquadraticSosRank_mono {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    maxBiquadraticSosRank m₁ n₁ ≤ maxBiquadraticSosRank m₂ n₂ := by
  obtain ⟨P, hP, hr⟩ := exists_isSOSBiquadratic_biquadraticSosRankOf_eq_maxBiquadraticSosRank m₁ n₁
  rw [← hr, ← biquadraticSosRankOf_rename_sumMap_of_injective
    (Fin.castLE_injective hm) (Fin.castLE_injective hn) P]
  exact biquadraticSosRankOf_le_maxBiquadraticSosRank hP.rename_sumMap

/-- Exact value `maxBiquadraticSosRank m 0 = 0`. -/
@[simp] theorem maxBiquadraticSosRank_zero_right (m : ℕ) : maxBiquadraticSosRank m 0 = 0 :=
  Nat.eq_zero_of_le_zero ((maxBiquadraticSosRank_le_mul m 0).trans_eq (Nat.mul_zero m))
/-- Exact value `maxBiquadraticSosRank 0 n = 0`. -/
@[simp] theorem maxBiquadraticSosRank_zero_left (n : ℕ) : maxBiquadraticSosRank 0 n = 0 := by
  rw [maxBiquadraticSosRank_comm, maxBiquadraticSosRank_zero_right]
/-- Exact value `maxBiquadraticSosRank m 1 = m`. -/
@[simp] theorem maxBiquadraticSosRank_one_right (m : ℕ) : maxBiquadraticSosRank m 1 = m := by
  refine le_antisymm ((maxBiquadraticSosRank_le_mul m 1).trans_eq (Nat.mul_one m)) ?_
  let E : Fin m → Matrix (Fin m) (Fin 1) ℝ := fun k ↦ Matrix.of fun i _ ↦ if k = i then 1 else 0
  let P : MvPolynomial (Fin m ⊕ Fin 1) ℝ := ∑ k : Fin m, (bilinearFormPoly (E k)) ^ 2
  have hP : IsSOSBiquadratic P := isSOSBiquadratic_iff_exists_matrix.mpr ⟨m, E, rfl⟩
  have hcard : Fintype.card (Fin m) ≤ biquadraticSosRankOf P := by
    refine card_le_biquadraticSosRankOf_of_orthonormal hP fun r B hB ↦ ?_
    refine ⟨fun i ↦ WithLp.toLp 2 (fun p : Fin r ↦ B p i 0), ?_⟩
    rw [orthonormal_iff_ite]; intro i₁ i₂; rw [euclideanSpace_inner_toLp]
    by_cases hi : i₁ = i₂
    · subst hi; simp only [↓reduceIte, ← sq]
      have h1 := coeff_biquadMonomial_diag_sum_bilinearFormPoly_sq B i₁ 0
      rw [← hB, coeff_biquadMonomial_diag_sum_bilinearFormPoly_sq E i₁ 0] at h1
      simpa [E] using h1.symm
    · simp only [hi, ↓reduceIte]
      have h1 := coeff_biquadMonomial_same_col_sum_bilinearFormPoly_sq B hi 0
      rw [← hB, coeff_biquadMonomial_same_col_sum_bilinearFormPoly_sq E hi 0] at h1
      have hE0 : ∑ k : Fin m, E k i₁ 0 * E k i₂ 0 = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by by_cases hk : k = i₁ <;> simp [E, hk, hi]
      linarith
  exact (by simpa using hcard : m ≤ biquadraticSosRankOf P).trans
    (biquadraticSosRankOf_le_maxBiquadraticSosRank hP)
/-- Exact value `maxBiquadraticSosRank 1 n = n`. -/
@[simp] theorem maxBiquadraticSosRank_one_left (n : ℕ) : maxBiquadraticSosRank 1 n = n := by
  rw [maxBiquadraticSosRank_comm, maxBiquadraticSosRank_one_right]
/-- Upper bound `maxBiquadraticSosRank 2 2 ≤ 4` on `2 × 2` biquadratic forms. -/
theorem maxBiquadraticSosRank_two_two_le_four : maxBiquadraticSosRank 2 2 ≤ 4 :=
  maxBiquadraticSosRank_le_mul 2 2

/-- Non-degenerate `2 × 2` lower bound `3 ≤ maxBiquadraticSosRank 2 2`, witnessed by
`P(x₀, x₁; y₀, y₁) = (x₀ y₀)^2 + (x₀ y₁)^2 + (x₁ y₀)^2`. -/
theorem three_le_maxBiquadraticSosRank_two_two : 3 ≤ maxBiquadraticSosRank 2 2 := by
  let E : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0,
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0,
      Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0]
  let P : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ := ∑ k : Fin 3, (bilinearFormPoly (E k)) ^ 2
  have hP : IsSOSBiquadratic P := isSOSBiquadratic_iff_exists_matrix.mpr ⟨3, E, rfl⟩
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hcard : Fintype.card (Fin 3) ≤ biquadraticSosRankOf P := by
    refine card_le_biquadraticSosRankOf_of_orthonormal hP fun r B hB ↦ ?_
    have hdiag : ∀ i j : Fin 2, ∑ p : Fin r, (B p i j) ^ 2 = ∑ k : Fin 3, (E k i j) ^ 2 := by
      intro i j
      have h1 := coeff_biquadMonomial_diag_sum_bilinearFormPoly_sq B i j
      rw [← hB, coeff_biquadMonomial_diag_sum_bilinearFormPoly_sq E i j] at h1
      exact h1.symm
    have hB11 : ∀ p : Fin r, B p 1 1 = 0 := by
      have h11 : ∑ p : Fin r, (B p 1 1) ^ 2 = 0 := by simpa [Fin.sum_univ_three, E] using hdiag 1 1
      exact fun p ↦ sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h11 p (Finset.mem_univ p))
    have hnorm00 : ∑ p : Fin r, B p 0 0 * B p 0 0 = 1 := by
      simpa [Fin.sum_univ_three, E, sq] using hdiag 0 0
    have hnorm01 : ∑ p : Fin r, B p 0 1 * B p 0 1 = 1 := by
      simpa [Fin.sum_univ_three, E, sq] using hdiag 0 1
    have hnorm10 : ∑ p : Fin r, B p 1 0 * B p 1 0 = 1 := by
      simpa [Fin.sum_univ_three, E, sq] using hdiag 1 0
    have horth00_01 : ∑ p : Fin r, B p 0 0 * B p 0 1 = 0 := by
      have h1 := coeff_biquadMonomial_same_row_sum_bilinearFormPoly_sq B 0 h01
      rw [← hB, coeff_biquadMonomial_same_row_sum_bilinearFormPoly_sq E 0 h01] at h1
      have hE : 2 * ∑ k : Fin 3, E k 0 0 * E k 0 1 = 0 := by simp [Fin.sum_univ_three, E]
      linarith
    have horth00_10 : ∑ p : Fin r, B p 0 0 * B p 1 0 = 0 := by
      have h1 := coeff_biquadMonomial_same_col_sum_bilinearFormPoly_sq B h01 0
      rw [← hB, coeff_biquadMonomial_same_col_sum_bilinearFormPoly_sq E h01 0] at h1
      have hE : 2 * ∑ k : Fin 3, E k 0 0 * E k 1 0 = 0 := by simp [Fin.sum_univ_three, E]
      linarith
    have horth01_10 : ∑ p : Fin r, B p 0 1 * B p 1 0 = 0 := by
      have h1 := coeff_biquadMonomial_nondeg_sum_bilinearFormPoly_sq B h01 h01
      rw [← hB, coeff_biquadMonomial_nondeg_sum_bilinearFormPoly_sq E h01 h01] at h1
      have hE :
          2 * ((∑ k : Fin 3, E k 0 0 * E k 1 1) + (∑ k : Fin 3, E k 0 1 * E k 1 0)) = 0 := by
        simp [Fin.sum_univ_three, E]
      have hzero : ∑ p : Fin r, B p 0 0 * B p 1 1 = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by simp [hB11 p]
      linarith
    let v : Fin 3 → EuclideanSpace ℝ (Fin r)
      | ⟨0, _⟩ => WithLp.toLp 2 (fun p : Fin r ↦ B p 0 0)
      | ⟨1, _⟩ => WithLp.toLp 2 (fun p : Fin r ↦ B p 0 1)
      | ⟨_ + 2, _⟩ => WithLp.toLp 2 (fun p : Fin r ↦ B p 1 0)
    refine ⟨v, ?_⟩
    rw [orthonormal_iff_ite]
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp only [v, Fin.zero_eta, Fin.mk_one, Fin.ext_iff, Fin.val_zero, Fin.val_one,
        Nat.reduceEqDiff, ↓reduceIte, euclideanSpace_inner_toLp]
    · exact hnorm00
    · exact horth00_01
    · exact horth00_10
    · simpa [mul_comm] using horth00_01
    · exact hnorm01
    · exact horth01_10
    · simpa [mul_comm] using horth00_10
    · simpa [mul_comm] using horth01_10
    · exact hnorm10
  exact (by simpa using hcard : 3 ≤ biquadraticSosRankOf P).trans
    (biquadraticSosRankOf_le_maxBiquadraticSosRank hP)

/-- Negative witness: `-(X (Sum.inl 0) ^ 2 * X (Sum.inr 0) ^ 2)` on `Fin 1 ⊕ Fin 1` is a
biquadratic form polynomial that is not an SOS biquadratic form. -/
theorem not_isSOSBiquadratic_neg_X_sq_mul_X_sq :
    IsBiquadraticFormPoly
      (-(X (Sum.inl 0) ^ 2 * X (Sum.inr 0) ^ 2) : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) ∧
    ¬ IsSOSBiquadratic
      (-(X (Sum.inl 0) ^ 2 * X (Sum.inr 0) ^ 2) : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) := by
  have hsq : (X (Sum.inl 0) ^ 2 * X (Sum.inr 0) ^ 2 : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) =
      (X (Sum.inl 0) * X (Sum.inr 0)) ^ 2 := by ring
  refine ⟨hsq ▸ (isBilinearFormPoly_X_inl_mul_X_inr 0 0).sq.neg, fun hsos ↦ ?_⟩
  obtain ⟨r, f, -, heq⟩ := hsos.2
  have hev := congr_arg (eval (fun _ ↦ (1 : ℝ))) heq
  simp only [map_neg, map_mul, map_pow, eval_X, one_pow, one_mul, map_sum] at hev
  have hnonneg : (0 : ℝ) ≤ ∑ p : Fin r, eval (fun _ ↦ (1 : ℝ)) (f p) ^ 2 :=
    Finset.sum_nonneg fun p _ ↦ sq_nonneg _
  linarith

end MaxBiquadraticRank

end Optimization.SumOfSquares
