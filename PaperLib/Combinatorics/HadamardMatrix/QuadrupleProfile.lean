module

public import PaperLib.Combinatorics.HadamardMatrix.Equivalence
public import PaperLib.Combinatorics.HadamardMatrix.PlugIn
public import PaperLib.Combinatorics.HadamardMatrix.WeighingMatrix

import Mathlib.Tactic.FinCases

/-!
# Quadruple Dot Profiles and Hadamard Equivalence Obstructions

This module defines the four-row quadruple dot product `Matrix.quadrupleDot` over arbitrary
semiring-like entry types and develops its Hadamard-equivalence invariance and obstruction theory
under standard Lean axioms:

1. **Quadruple dot product (`Matrix.quadrupleDot`)**: the sum `∑ j, H i₁ j * H i₂ j * H i₃ j *
   H i₄ j` of entrywise products across four rows `i₁, i₂, i₃, i₄`, together with submatrix and
   reindexing transport, row-negation formulas, row-permutation symmetry over commutative
   semirings, multiplicativity under Kronecker products, and the four-row order-`4`
   determinant-like reduction `Matrix.quadrupleDot_eq_sum_prod_of_card_four`.
2. **Hadamard-equivalence invariance and obstructions**: over any commutative `*`-semiring with
   trivial involution (`TrivialStar R`), Hadamard equivalence `Matrix.IsHadamardEquiv` preserves
   quadruple dot products up to row-unitary factors `u i₁ * u i₂ * u i₃ * u i₄`
   (`Matrix.IsHadamardEquiv.exists_quadrupleDot_eq_mul`). Over `ℤ`, the absolute quadruple dot
   profile `(H.quadrupleDot i₁ i₂ i₃ i₄).natAbs` on pairwise distinct rows is a complete invariant
   up to row bijection (`Matrix.IsHadamardEquiv.exists_quadrupleDot_natAbs_eq`), yielding both
   upper-bound (`Matrix.not_isHadamardEquiv_of_exists_quadrupleDot_natAbs_gt`) and support-set
   (`Matrix.not_isHadamardEquiv_of_exists_quadrupleDot_natAbs_notMem`) non-equivalence criteria.
3. **Positive and negative witnesses**:
   - The `4 × 4` Sylvester matrix `Matrix.sylvesterFour` (`sylvesterTwoInt ⊗ₖ sylvesterTwoInt`) is
     Hadamard, attains `quadrupleDot (0, 0) (0, 1) (1, 0) (1, 1) = 4`, and is Hadamard equivalent
     to `Matrix.skewHadamardFour` (`Matrix.isHadamardEquiv_sylvesterFour_skewHadamardFour`).
   - A `4 × 4` `±1`-matrix `Matrix.nonSylvesterPmOneFour` with vanishing quadruple dot on all
     distinct `4`-tuples is separated from `Matrix.sylvesterFour` via
     `Matrix.not_isHadamardEquiv_of_exists_quadrupleDot_natAbs_gt`.
   - Two genuine `16 × 16` integer Hadamard matrices—the Sylvester matrix
     `Matrix.sylvesterSixteen` (whose quadruple dot magnitudes lie in `{0, 16}`) and the
     Williamson Hadamard matrix `Matrix.williamsonSixteen` (attaining magnitude `8`)—are proved
     non-equivalent via `Matrix.not_isHadamardEquiv_of_exists_quadrupleDot_natAbs_notMem`.

## Main declarations

- `Matrix.quadrupleDot`, `Matrix.quadrupleDot_def`, `Matrix.quadrupleDot_apply`,
  `Matrix.quadrupleDot_submatrix`, `Matrix.quadrupleDot_reindex`, `Matrix.quadrupleDot_neg`,
  `Matrix.quadrupleDot_neg_row`, `Matrix.quadrupleDot_swap₁₂`, `Matrix.quadrupleDot_swap₂₃`,
  `Matrix.quadrupleDot_swap₃₄`, `Matrix.quadrupleDot_kronecker`,
  `Matrix.quadrupleDot_eq_sum_prod_of_card_four`.
- `Matrix.IsHadamardEquiv.exists_quadrupleDot_eq_mul`,
  `Matrix.IsHadamardEquiv.exists_quadrupleDot_natAbs_eq`,
  `Matrix.not_isHadamardEquiv_of_exists_quadrupleDot_natAbs_gt`,
  `Matrix.not_isHadamardEquiv_of_exists_quadrupleDot_natAbs_notMem`.
- `Matrix.sylvesterFour`, `Matrix.isHadamard_sylvesterFour`, `Matrix.quadrupleDot_sylvesterFour`,
  `Matrix.isHadamardEquiv_sylvesterFour_skewHadamardFour`, `Matrix.nonSylvesterPmOneFour`,
  `Matrix.isPmOne_nonSylvesterPmOneFour`,
  `Matrix.not_isHadamardEquiv_sylvesterFour_nonSylvesterPmOneFour`, `Matrix.sylvesterSixteen`,
  `Matrix.isHadamard_sylvesterSixteen`, `Matrix.quadrupleDot_sylvesterSixteen_natAbs_mem`,
  `Matrix.williamsonSixteen`, `Matrix.isHadamard_williamsonSixteen`,
  `Matrix.quadrupleDot_williamsonSixteen_witness`,
  `Matrix.not_isHadamardEquiv_williamsonSixteen_sylvesterSixteen`.

## References

* Makoto Araya, Masaaki Harada, Koji Momihara, *Hadamard matrices related to a certain series of
  ternary self-dual codes*, arXiv:2205.15498 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open scoped Kronecker BigOperators

/-! ### 1. The Quadruple Dot Product and Basic Symmetries -/

section QuadrupleDot

variable {m n m' n' R : Type*}

/-- The quadruple dot product of four rows `i₁, i₂, i₃, i₄` of `H : Matrix m n R`, defined as
`∑ j : n, H i₁ j * H i₂ j * H i₃ j * H i₄ j`. -/
@[expose] def quadrupleDot [Fintype n] [Mul R] [AddCommMonoid R] (H : Matrix m n R)
    (i₁ i₂ i₃ i₄ : m) : R :=
  ∑ j : n, H i₁ j * H i₂ j * H i₃ j * H i₄ j

/-- Definitional expansion of `Matrix.quadrupleDot`. -/
theorem quadrupleDot_def [Fintype n] [Mul R] [AddCommMonoid R] (H : Matrix m n R) :
    H.quadrupleDot = fun i₁ i₂ i₃ i₄ ↦ ∑ j : n, H i₁ j * H i₂ j * H i₃ j * H i₄ j :=
  rfl

/-- Entrywise sum formula for `Matrix.quadrupleDot`. -/
@[simp, grind =]
theorem quadrupleDot_apply [Fintype n] [Mul R] [AddCommMonoid R] (H : Matrix m n R)
    (i₁ i₂ i₃ i₄ : m) :
    H.quadrupleDot i₁ i₂ i₃ i₄ = ∑ j : n, H i₁ j * H i₂ j * H i₃ j * H i₄ j :=
  rfl

/-- Pulling back rows by `r : m' → m` and reindexing columns by `e : n' ≃ n` pulls out of
`Matrix.quadrupleDot`. -/
theorem quadrupleDot_submatrix [Fintype n] [Fintype n'] [Mul R] [AddCommMonoid R]
    (H : Matrix m n R) (r : m' → m) (e : n' ≃ n) (i₁ i₂ i₃ i₄ : m') :
    (H.submatrix r e).quadrupleDot i₁ i₂ i₃ i₄ = H.quadrupleDot (r i₁) (r i₂) (r i₃) (r i₄) := by
  simp only [quadrupleDot_apply, submatrix_apply]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Reindexing rows and columns by equivalences preserves `Matrix.quadrupleDot`. -/
theorem quadrupleDot_reindex [Fintype n] [Fintype n'] [Mul R] [AddCommMonoid R]
    (H : Matrix m n R) (e₁ : m ≃ m') (e₂ : n ≃ n') (i₁ i₂ i₃ i₄ : m') :
    (H.reindex e₁ e₂).quadrupleDot i₁ i₂ i₃ i₄ =
      H.quadrupleDot (e₁.symm i₁) (e₁.symm i₂) (e₁.symm i₃) (e₁.symm i₄) := by
  rw [Matrix.reindex_apply, quadrupleDot_submatrix]

/-- Negating an entire matrix over any ring leaves `Matrix.quadrupleDot` invariant. -/
theorem quadrupleDot_neg [Fintype n] [Ring R] (H : Matrix m n R) (i₁ i₂ i₃ i₄ : m) :
    (-H).quadrupleDot i₁ i₂ i₃ i₄ = H.quadrupleDot i₁ i₂ i₃ i₄ := by
  simp only [quadrupleDot_apply, Matrix.neg_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [neg_mul, mul_neg, neg_neg]

private lemma ite_updateRow_neg_mul [Ring R] (H : Matrix m n R) (r i : m) (j : n)
    [Decidable (i = r)] :
    (if i = r then -H r j else H i j) = (if i = r then (-1 : R) else 1) * H i j := by
  split_ifs with h <;> simp [h]

private lemma mul_four_ite_sign [Ring R] (p₁ p₂ p₃ p₄ : Prop)
    [Decidable p₁] [Decidable p₂] [Decidable p₃] [Decidable p₄] (x₁ x₂ x₃ x₄ : R) :
    ((if p₁ then (-1 : R) else 1) * x₁) * ((if p₂ then (-1 : R) else 1) * x₂) *
        ((if p₃ then (-1 : R) else 1) * x₃) * ((if p₄ then (-1 : R) else 1) * x₄) =
      (if p₁ then (-1 : R) else 1) * (if p₂ then (-1 : R) else 1) *
        (if p₃ then (-1 : R) else 1) * (if p₄ then (-1 : R) else 1) * (x₁ * x₂ * x₃ * x₄) := by
  split_ifs <;> simp [mul_assoc]

/-- Negating row `r` of `H` multiplies `H.quadrupleDot i₁ i₂ i₃ i₄` by `-1` for each index among
`i₁, i₂, i₃, i₄` equal to `r`. -/
theorem quadrupleDot_neg_row [DecidableEq m] [Fintype n] [Ring R] (H : Matrix m n R)
    (r i₁ i₂ i₃ i₄ : m) :
    (H.updateRow r (-H r)).quadrupleDot i₁ i₂ i₃ i₄ =
      (if i₁ = r then (-1 : R) else 1) * (if i₂ = r then (-1 : R) else 1) *
        (if i₃ = r then (-1 : R) else 1) * (if i₄ = r then (-1 : R) else 1) *
        H.quadrupleDot i₁ i₂ i₃ i₄ := by
  simp only [quadrupleDot_apply, Matrix.updateRow_apply, Pi.neg_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ite_updateRow_neg_mul H r i₁ j, ite_updateRow_neg_mul H r i₂ j,
    ite_updateRow_neg_mul H r i₃ j, ite_updateRow_neg_mul H r i₄ j]
  exact mul_four_ite_sign (i₁ = r) (i₂ = r) (i₃ = r) (i₄ = r)
    (H i₁ j) (H i₂ j) (H i₃ j) (H i₄ j)

/-- Swapping the first two row arguments leaves `Matrix.quadrupleDot` invariant over a
commutative semiring. -/
theorem quadrupleDot_swap₁₂ [Fintype n] [CommSemiring R] (H : Matrix m n R)
    (i₁ i₂ i₃ i₄ : m) :
    H.quadrupleDot i₂ i₁ i₃ i₄ = H.quadrupleDot i₁ i₂ i₃ i₄ := by
  simp only [quadrupleDot_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ac_rfl

/-- Swapping the middle two row arguments leaves `Matrix.quadrupleDot` invariant over a
commutative semiring. -/
theorem quadrupleDot_swap₂₃ [Fintype n] [CommSemiring R] (H : Matrix m n R)
    (i₁ i₂ i₃ i₄ : m) :
    H.quadrupleDot i₁ i₃ i₂ i₄ = H.quadrupleDot i₁ i₂ i₃ i₄ := by
  simp only [quadrupleDot_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ac_rfl

/-- Swapping the last two row arguments leaves `Matrix.quadrupleDot` invariant over a
commutative semiring. -/
theorem quadrupleDot_swap₃₄ [Fintype n] [CommSemiring R] (H : Matrix m n R)
    (i₁ i₂ i₃ i₄ : m) :
    H.quadrupleDot i₁ i₂ i₄ i₃ = H.quadrupleDot i₁ i₂ i₃ i₄ := by
  simp only [quadrupleDot_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ac_rfl

/-- Multiplicativity of `Matrix.quadrupleDot` under the Kronecker product over a commutative
semiring. -/
theorem quadrupleDot_kronecker {m₁ n₁ m₂ n₂ R : Type*} [Fintype n₁] [Fintype n₂]
    [CommSemiring R] (A : Matrix m₁ n₁ R) (B : Matrix m₂ n₂ R)
    (a₁ a₂ a₃ a₄ : m₁) (b₁ b₂ b₃ b₄ : m₂) :
    (A ⊗ₖ B).quadrupleDot (a₁, b₁) (a₂, b₂) (a₃, b₃) (a₄, b₄) =
      A.quadrupleDot a₁ a₂ a₃ a₄ * B.quadrupleDot b₁ b₂ b₃ b₄ := by
  simp only [quadrupleDot_apply, kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  ac_rfl

/-- When the row index type has cardinality `4`, the quadruple dot product of any four pairwise
distinct rows equals the columnwise sum of all-row products `∑ j, ∏ i, H i j`. -/
theorem quadrupleDot_eq_sum_prod_of_card_four [Fintype m] [Fintype n] [CommSemiring R]
    (H : Matrix m n R) (hcard : Fintype.card m = 4) {i₁ i₂ i₃ i₄ : m}
    (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₁₄ : i₁ ≠ i₄)
    (h₂₃ : i₂ ≠ i₃) (h₂₄ : i₂ ≠ i₄) (h₃₄ : i₃ ≠ i₄) :
    H.quadrupleDot i₁ i₂ i₃ i₄ = ∑ j : n, ∏ i : m, H i j := by
  classical
  have huniv : ({i₁, i₂, i₃, i₄} : Finset m) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton, hcard]
    · simp [h₃₄]
    · simp [h₂₃, h₂₄]
    · simp [h₁₂, h₁₃, h₁₄]
  simp only [quadrupleDot_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← huniv, Finset.prod_insert, Finset.prod_insert, Finset.prod_insert,
    Finset.prod_singleton]
  · ac_rfl
  · simp [h₃₄]
  · simp [h₂₃, h₂₄]
  · simp [h₁₂, h₁₃, h₁₄]

end QuadrupleDot

/-! ### 2. Monomial Hadamard-Equivalence Invariance and Obstruction Criteria -/

section EquivalenceInvariance

/-- Over any commutative `*`-semiring with trivial involution, Hadamard-equivalent matrices have
equal quadruple dot products up to row-unitary factors `u i₁ * u i₂ * u i₃ * u i₄`. -/
theorem IsHadamardEquiv.exists_quadrupleDot_eq_mul {m₁ n₁ m₂ n₂ R : Type*}
    [Fintype n₁] [Fintype n₂] [CommSemiring R] [StarRing R] [TrivialStar R]
    {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R} (h : A.IsHadamardEquiv B) :
    ∃ (e₁ : m₁ ≃ m₂) (u : m₁ → R), (∀ i, u i ∈ unitary R) ∧
      ∀ i₁ i₂ i₃ i₄ : m₁,
        A.quadrupleDot i₁ i₂ i₃ i₄ =
          (u i₁ * u i₂ * u i₃ * u i₄) * B.quadrupleDot (e₁ i₁) (e₁ i₂) (e₁ i₃) (e₁ i₄) := by
  rcases h with ⟨e₁, e₂, u, w, hu, hw, hA⟩
  refine ⟨e₁, u, hu, fun i₁ i₂ i₃ i₄ ↦ ?_⟩
  have hw4 : ∀ j : n₁, w j * w j * w j * w j = 1 := fun j ↦ by
    have hj : w j * w j = 1 := by
      simpa [star_trivial] using Unitary.star_mul_self_of_mem (hw j)
    calc
      w j * w j * w j * w j = (w j * w j) * (w j * w j) := by ac_rfl
      _ = 1 := by rw [hj, mul_one]
  calc
    A.quadrupleDot i₁ i₂ i₃ i₄
      = ∑ j : n₁, (u i₁ * B (e₁ i₁) (e₂ j) * star (w j)) *
          (u i₂ * B (e₁ i₂) (e₂ j) * star (w j)) *
          (u i₃ * B (e₁ i₃) (e₂ j) * star (w j)) *
          (u i₄ * B (e₁ i₄) (e₂ j) * star (w j)) := by
        simp only [quadrupleDot_apply, hA]
    _ = ∑ j : n₁, (u i₁ * u i₂ * u i₃ * u i₄) *
          ((B (e₁ i₁) (e₂ j) * B (e₁ i₂) (e₂ j) * B (e₁ i₃) (e₂ j) * B (e₁ i₄) (e₂ j)) *
            (w j * w j * w j * w j)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [star_trivial]
        ac_rfl
    _ = (u i₁ * u i₂ * u i₃ * u i₄) *
          ∑ j : n₁,
            B (e₁ i₁) (e₂ j) * B (e₁ i₂) (e₂ j) * B (e₁ i₃) (e₂ j) * B (e₁ i₄) (e₂ j) := by
        simp_rw [hw4, mul_one, ← Finset.mul_sum]
    _ = (u i₁ * u i₂ * u i₃ * u i₄) * B.quadrupleDot (e₁ i₁) (e₁ i₂) (e₁ i₃) (e₁ i₄) := by
        congr 1
        exact Fintype.sum_equiv e₂ _ _ fun _ ↦ rfl

/-- Over `ℤ`, Hadamard equivalence preserves the `natAbs` profile of `Matrix.quadrupleDot` under a
row bijection. -/
theorem IsHadamardEquiv.exists_quadrupleDot_natAbs_eq {m₁ n₁ m₂ n₂ : Type*}
    [Fintype n₁] [Fintype n₂] {A : Matrix m₁ n₁ ℤ} {B : Matrix m₂ n₂ ℤ}
    (h : A.IsHadamardEquiv B) :
    ∃ e₁ : m₁ ≃ m₂, ∀ i₁ i₂ i₃ i₄ : m₁,
      (A.quadrupleDot i₁ i₂ i₃ i₄).natAbs =
        (B.quadrupleDot (e₁ i₁) (e₁ i₂) (e₁ i₃) (e₁ i₄)).natAbs := by
  obtain ⟨e₁, u, hu, hdot⟩ := h.exists_quadrupleDot_eq_mul
  refine ⟨e₁, fun i₁ i₂ i₃ i₄ ↦ ?_⟩
  have husign : ∀ i, (u i).natAbs = 1 := fun i ↦ by
    rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hu i) with h1 | h1 <;> simp [h1]
  rw [hdot, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul,
    husign, husign, husign, husign]
  simp

/-- Maximum-magnitude quadruple-dot obstruction to integer Hadamard equivalence: if `A` admits
four distinct rows with `K < |quadrupleDot|` while every four distinct rows of `B` satisfy
`|quadrupleDot| ≤ K`, then `¬ A.IsHadamardEquiv B`. -/
theorem not_isHadamardEquiv_of_exists_quadrupleDot_natAbs_gt {m₁ n₁ m₂ n₂ : Type*}
    [Fintype n₁] [Fintype n₂] {A : Matrix m₁ n₁ ℤ} {B : Matrix m₂ n₂ ℤ} {K : ℕ}
    (hA : ∃ i₁ i₂ i₃ i₄ : m₁, i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₁ ≠ i₄ ∧
      i₂ ≠ i₃ ∧ i₂ ≠ i₄ ∧ i₃ ≠ i₄ ∧ K < (A.quadrupleDot i₁ i₂ i₃ i₄).natAbs)
    (hB : ∀ j₁ j₂ j₃ j₄ : m₂, j₁ ≠ j₂ → j₁ ≠ j₃ → j₁ ≠ j₄ →
      j₂ ≠ j₃ → j₂ ≠ j₄ → j₃ ≠ j₄ → (B.quadrupleDot j₁ j₂ j₃ j₄).natAbs ≤ K) :
    ¬ A.IsHadamardEquiv B := by
  intro hEq
  obtain ⟨e₁, hnat⟩ := hEq.exists_quadrupleDot_natAbs_eq
  rcases hA with ⟨i₁, i₂, i₃, i₄, h₁₂, h₁₃, h₁₄, h₂₃, h₂₄, h₃₄, hgt⟩
  have hle := hB (e₁ i₁) (e₁ i₂) (e₁ i₃) (e₁ i₄)
    (e₁.injective.ne h₁₂) (e₁.injective.ne h₁₃) (e₁.injective.ne h₁₄)
    (e₁.injective.ne h₂₃) (e₁.injective.ne h₂₄) (e₁.injective.ne h₃₄)
  rw [← hnat i₁ i₂ i₃ i₄] at hle
  omega

/-- Profile-set obstruction to integer Hadamard equivalence: if `A` attains a quadruple-dot
magnitude outside `S : Finset ℕ` on four distinct rows while every four distinct rows of `B` have
quadruple-dot magnitude in `S`, then `¬ A.IsHadamardEquiv B`. -/
theorem not_isHadamardEquiv_of_exists_quadrupleDot_natAbs_notMem {m₁ n₁ m₂ n₂ : Type*}
    [Fintype n₁] [Fintype n₂] {A : Matrix m₁ n₁ ℤ} {B : Matrix m₂ n₂ ℤ} {S : Finset ℕ}
    (hA : ∃ i₁ i₂ i₃ i₄ : m₁, i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₁ ≠ i₄ ∧
      i₂ ≠ i₃ ∧ i₂ ≠ i₄ ∧ i₃ ≠ i₄ ∧ (A.quadrupleDot i₁ i₂ i₃ i₄).natAbs ∉ S)
    (hB : ∀ j₁ j₂ j₃ j₄ : m₂, j₁ ≠ j₂ → j₁ ≠ j₃ → j₁ ≠ j₄ →
      j₂ ≠ j₃ → j₂ ≠ j₄ → j₃ ≠ j₄ → (B.quadrupleDot j₁ j₂ j₃ j₄).natAbs ∈ S) :
    ¬ A.IsHadamardEquiv B := by
  intro hEq
  obtain ⟨e₁, hnat⟩ := hEq.exists_quadrupleDot_natAbs_eq
  rcases hA with ⟨i₁, i₂, i₃, i₄, h₁₂, h₁₃, h₁₄, h₂₃, h₂₄, h₃₄, hnot⟩
  have hmem := hB (e₁ i₁) (e₁ i₂) (e₁ i₃) (e₁ i₄)
    (e₁.injective.ne h₁₂) (e₁.injective.ne h₁₃) (e₁.injective.ne h₁₄)
    (e₁.injective.ne h₂₃) (e₁.injective.ne h₂₄) (e₁.injective.ne h₃₄)
  rw [← hnat i₁ i₂ i₃ i₄] at hmem
  exact hnot hmem

end EquivalenceInvariance

/-! ### 3. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- The order-`4` integer Sylvester Hadamard matrix `sylvesterTwoInt ⊗ₖ sylvesterTwoInt` on
`Fin 2 × Fin 2`. -/
@[expose] def sylvesterFour : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
  sylvesterTwoInt ⊗ₖ sylvesterTwoInt

/-- Definitional expansion of `Matrix.sylvesterFour`. -/
theorem sylvesterFour_def : sylvesterFour = sylvesterTwoInt ⊗ₖ sylvesterTwoInt :=
  rfl

/-- Entry formula for `Matrix.sylvesterFour`. -/
@[simp, grind =]
theorem sylvesterFour_apply (i j : Fin 2 × Fin 2) :
    sylvesterFour i j = sylvesterTwoInt i.1 j.1 * sylvesterTwoInt i.2 j.2 :=
  rfl

/-- `Matrix.sylvesterFour` is an integer Hadamard matrix. -/
theorem isHadamard_sylvesterFour : sylvesterFour.IsHadamard := by
  rw [sylvesterFour_def]
  exact isHadamard_sylvesterTwoInt.kronecker isHadamard_sylvesterTwoInt

/-- The quadruple dot product of the four rows of `Matrix.sylvesterFour` equals `4`. -/
theorem quadrupleDot_sylvesterFour :
    sylvesterFour.quadrupleDot (0, 0) (0, 1) (1, 0) (1, 1) = 4 := by
  rw [sylvesterFour_def, quadrupleDot_kronecker]
  have h1 : sylvesterTwoInt.quadrupleDot 0 0 1 1 = 2 := by
    decide
  have h2 : sylvesterTwoInt.quadrupleDot 0 1 0 1 = 2 := by
    decide
  rw [h1, h2]
  norm_num

/-- Positive equivalence witness: `Matrix.sylvesterFour` is Hadamard equivalent to the order-`4`
skew-Hadamard matrix `Matrix.skewHadamardFour`. -/
theorem isHadamardEquiv_sylvesterFour_skewHadamardFour :
    sylvesterFour.IsHadamardEquiv skewHadamardFour := by
  rw [isHadamardEquiv_int_iff]
  refine ⟨finProdFinEquiv.trans (Equiv.swap 1 3), finProdFinEquiv,
    fun p ↦ if p = (0, 0) then -1 else 1, fun _ ↦ -1, ?_, ?_, fun p q ↦ ?_⟩
  · intro p
    dsimp only
    split_ifs <;> simp
  · intro _
    exact Or.inr rfl
  · rcases p with ⟨p₁, p₂⟩
    rcases q with ⟨q₁, q₂⟩
    fin_cases p₁ <;> fin_cases p₂ <;> fin_cases q₁ <;> fin_cases q₂ <;> decide

/-- A `4 × 4` `±1`-matrix obtained from `Matrix.sylvesterFour` by flipping entries
`((0, 0), (0, 0))` and `((0, 1), (0, 1))`, whose quadruple dot product vanishes on all distinct
`4`-tuples. -/
@[expose] def nonSylvesterPmOneFour : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
  Matrix.of fun i j ↦
    if (i = (0, 0) ∧ j = (0, 0)) ∨ (i = (0, 1) ∧ j = (0, 1)) then -sylvesterFour i j
    else sylvesterFour i j

/-- Definitional expansion of `Matrix.nonSylvesterPmOneFour`. -/
theorem nonSylvesterPmOneFour_def :
    nonSylvesterPmOneFour =
      Matrix.of fun i j ↦
        if (i = (0, 0) ∧ j = (0, 0)) ∨ (i = (0, 1) ∧ j = (0, 1)) then -sylvesterFour i j
        else sylvesterFour i j :=
  rfl

/-- Entry formula for `Matrix.nonSylvesterPmOneFour`. -/
@[simp, grind =]
theorem nonSylvesterPmOneFour_apply (i j : Fin 2 × Fin 2) :
    nonSylvesterPmOneFour i j =
      if (i = (0, 0) ∧ j = (0, 0)) ∨ (i = (0, 1) ∧ j = (0, 1)) then -sylvesterFour i j
      else sylvesterFour i j :=
  rfl

/-- `Matrix.nonSylvesterPmOneFour` is a `±1`-matrix. -/
theorem isPmOne_nonSylvesterPmOneFour : nonSylvesterPmOneFour.IsPmOne := by
  intro i j
  rcases i with ⟨i₁, i₂⟩
  rcases j with ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide

/-- Negative equivalence witness at order `4`: `Matrix.sylvesterFour` is not Hadamard equivalent
to `Matrix.nonSylvesterPmOneFour`, detected via
`not_isHadamardEquiv_of_exists_quadrupleDot_natAbs_gt` with threshold `K = 0`. -/
theorem not_isHadamardEquiv_sylvesterFour_nonSylvesterPmOneFour :
    ¬ sylvesterFour.IsHadamardEquiv nonSylvesterPmOneFour := by
  refine not_isHadamardEquiv_of_exists_quadrupleDot_natAbs_gt (K := 0) ?_ ?_
  · refine ⟨(0, 0), (0, 1), (1, 0), (1, 1),
      by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
    rw [quadrupleDot_sylvesterFour]
    decide
  · intro j₁ j₂ j₃ j₄ h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄
    have hprod :
        nonSylvesterPmOneFour.quadrupleDot j₁ j₂ j₃ j₄ =
          ∑ c : Fin 2 × Fin 2, ∏ x : Fin 2 × Fin 2, nonSylvesterPmOneFour x c :=
      quadrupleDot_eq_sum_prod_of_card_four nonSylvesterPmOneFour (by decide)
        h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄
    have hzero : ∑ c : Fin 2 × Fin 2, ∏ x : Fin 2 × Fin 2, nonSylvesterPmOneFour x c = 0 := by
      decide
    rw [hprod, hzero]
    simp

/-- The order-`16` integer Sylvester Hadamard matrix `sylvesterFour ⊗ₖ sylvesterFour`. -/
@[expose] def sylvesterSixteen :
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℤ :=
  sylvesterFour ⊗ₖ sylvesterFour

/-- Definitional expansion of `Matrix.sylvesterSixteen`. -/
theorem sylvesterSixteen_def : sylvesterSixteen = sylvesterFour ⊗ₖ sylvesterFour :=
  rfl

/-- Entry formula for `Matrix.sylvesterSixteen`. -/
@[simp, grind =]
theorem sylvesterSixteen_apply (i j : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
    sylvesterSixteen i j = sylvesterFour i.1 j.1 * sylvesterFour i.2 j.2 :=
  rfl

/-- `Matrix.sylvesterSixteen` is an integer Hadamard matrix. -/
theorem isHadamard_sylvesterSixteen : sylvesterSixteen.IsHadamard := by
  rw [sylvesterSixteen_def]
  exact isHadamard_sylvesterFour.kronecker isHadamard_sylvesterFour

private lemma sylvesterTwoInt_mul_eq_add (a₁ a₂ b : Fin 2) :
    sylvesterTwoInt a₁ b * sylvesterTwoInt a₂ b = sylvesterTwoInt (a₁ + a₂) b := by
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b <;> decide

private lemma quadrupleDot_sylvesterTwoInt_eq_ite (a₁ a₂ a₃ a₄ : Fin 2) :
    sylvesterTwoInt.quadrupleDot a₁ a₂ a₃ a₄ =
      if a₁ + a₂ + a₃ + a₄ = 0 then 2 else 0 := by
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases a₃ <;> fin_cases a₄ <;> decide

/-- Every quadruple dot product of `Matrix.sylvesterSixteen` has magnitude in `{0, 16}`. -/
theorem quadrupleDot_sylvesterSixteen_natAbs_mem
    (i₁ i₂ i₃ i₄ : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
    (sylvesterSixteen.quadrupleDot i₁ i₂ i₃ i₄).natAbs ∈ ({0, 16} : Finset ℕ) := by
  rcases i₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩
  rcases i₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
  rcases i₃ with ⟨⟨a₃, b₃⟩, ⟨c₃, d₃⟩⟩
  rcases i₄ with ⟨⟨a₄, b₄⟩, ⟨c₄, d₄⟩⟩
  rw [sylvesterSixteen_def, quadrupleDot_kronecker, sylvesterFour_def,
    quadrupleDot_kronecker, quadrupleDot_kronecker,
    quadrupleDot_sylvesterTwoInt_eq_ite, quadrupleDot_sylvesterTwoInt_eq_ite,
    quadrupleDot_sylvesterTwoInt_eq_ite, quadrupleDot_sylvesterTwoInt_eq_ite]
  split_ifs <;> decide

/-- A `16 × 16` integer Hadamard matrix constructed via Williamson's plug-in array from the
order-`4` symmetric circulant quadruple `(2I₄ - J₄, 2I₄ - J₄, 2I₄ - J₄, D₄)` where `D₄` flips
the entries with `i + 2 = j`. -/
@[expose] def williamsonSixteen : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℤ :=
  williamsonArray
    (Matrix.of fun i j : Fin 4 ↦ if i = j then 1 else -1)
    (Matrix.of fun i j : Fin 4 ↦ if i = j then 1 else -1)
    (Matrix.of fun i j : Fin 4 ↦ if i = j then 1 else -1)
    (Matrix.of fun i j : Fin 4 ↦ if i + 2 = j then -1 else 1)

/-- Definitional expansion of `Matrix.williamsonSixteen`. -/
theorem williamsonSixteen_def :
    williamsonSixteen =
      williamsonArray
        (Matrix.of fun i j : Fin 4 ↦ if i = j then 1 else -1)
        (Matrix.of fun i j : Fin 4 ↦ if i = j then 1 else -1)
        (Matrix.of fun i j : Fin 4 ↦ if i = j then 1 else -1)
        (Matrix.of fun i j : Fin 4 ↦ if i + 2 = j then -1 else 1) :=
  rfl

/-- Entry formula for `Matrix.williamsonSixteen`. -/
@[simp, grind =]
theorem williamsonSixteen_apply (p q : Fin 4 × Fin 4) :
    williamsonSixteen p q =
      williamsonBlock
        (Matrix.of fun i j : Fin 4 ↦ if i = j then 1 else -1)
        (Matrix.of fun i j : Fin 4 ↦ if i = j then 1 else -1)
        (Matrix.of fun i j : Fin 4 ↦ if i = j then 1 else -1)
        (Matrix.of fun i j : Fin 4 ↦ if i + 2 = j then -1 else 1)
        p.1 q.1 p.2 q.2 :=
  rfl

/-- `Matrix.williamsonSixteen` is an integer Hadamard matrix. -/
theorem isHadamard_williamsonSixteen : williamsonSixteen.IsHadamard := by
  let A : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j ↦ if i = j then 1 else -1
  let D : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j ↦ if i + 2 = j then -1 else 1
  have hA : A.IsPmOne := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> decide
  have hD : D.IsPmOne := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> decide
  have hAD : AreAmicable A D := by
    rw [areAmicable_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hgram : A * Aᵀ + A * Aᵀ + A * Aᵀ + D * Dᵀ = (4 * Fintype.card (Fin 4) : ℤ) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hW : IsWilliamsonType A A A D :=
    ⟨hA, hA, hA, hD, hgram, .refl _, .refl _, hAD, .refl _, hAD, hAD⟩
  rw [williamsonSixteen_def]
  exact hW.isHadamard_williamsonArray

/-- The four rows `(0, 0), (0, 1), (1, 0), (2, 1)` of `Matrix.williamsonSixteen` have quadruple
dot product `8`. -/
theorem quadrupleDot_williamsonSixteen_witness :
    williamsonSixteen.quadrupleDot (0, 0) (0, 1) (1, 0) (2, 1) = 8 := by
  decide

/-- Negative equivalence witness between two genuine `16 × 16` integer Hadamard matrices:
`Matrix.williamsonSixteen` is not Hadamard equivalent to `Matrix.sylvesterSixteen`, because
`williamsonSixteen` attains quadruple-dot magnitude `8 ∉ {0, 16}`. -/
theorem not_isHadamardEquiv_williamsonSixteen_sylvesterSixteen :
    ¬ williamsonSixteen.IsHadamardEquiv sylvesterSixteen := by
  refine not_isHadamardEquiv_of_exists_quadrupleDot_natAbs_notMem (S := {0, 16}) ?_ ?_
  · refine ⟨(0, 0), (0, 1), (1, 0), (2, 1),
      by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
    rw [quadrupleDot_williamsonSixteen_witness]
    decide
  · intro j₁ j₂ j₃ j₄ _ _ _ _ _ _
    exact quadrupleDot_sylvesterSixteen_natAbs_mem j₁ j₂ j₃ j₄

end Witnesses

end Matrix
