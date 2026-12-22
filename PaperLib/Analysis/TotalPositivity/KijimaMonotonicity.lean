module

public import PaperLib.Analysis.TotalPositivity.Basic
public import PaperLib.Analysis.TotalPositivity.Toeplitz
public import PaperLib.Combinatorics.Enumerative.LogConcaveSeq
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Order-2 Total Nonnegativity, Kijima Uniform Monotonicity, and Absorbing Chain Log-Concavity

This module develops order-`2` total nonnegativity characterizations
(`Matrix.IsTotallyNonnegOfOrder 2`), Kijima's upper-tail difference transformation and uniform
monotonicity for finite-state Markov chains, and discrete log-concavity (increasing failure rate,
IFR) of absorption times from the bottom state, connected to `IsLogConcaveSeq`, `IsLogConcaveFin`,
`IsStrictLogConvexAt`, and `Matrix.lowerTriangularToeplitz`:

1. **Order-`2` total nonnegativity (`Matrix.IsTotallyNonnegOfOrder 2`)**: characterization by
   entrywise nonnegativity and nondecreasing `2 × 2` minors (`isTotallyNonnegOfOrder_two_iff`,
   `IsTotallyNonnegOfOrder.pairMinor_nonneg_le`), identity (`isTotallyNonnegOfOrder_two_one`),
   nonnegative scalar multiples (`IsTotallyNonnegOfOrder.smul_two`), natural-number powers
   (`IsTotallyNonnegOfOrder.pow_two`), and adjacent-minor characterization for nonnegative
   tridiagonal matrices (`isTotallyNonnegOfOrder_two_of_tridiagonal`).
2. **Upper-tail matrix, Kijima difference matrix, and uniform monotonicity**: `Matrix.tailMatrix`,
   `Matrix.kijimaMatrix`, `Matrix.IsUniformlyMonotone`, similarity matrices `lowerOnesMat` and
   `lowerDiffMat` (`lowerDiffMat * lowerOnesMat = 1`, `lowerOnesMat * lowerDiffMat = 1`,
   `tailMatrix P = P * lowerOnesMat`, `kijimaMatrix P = lowerDiffMat * P * lowerOnesMat`),
   multiplicativity (`kijimaMatrix_mul`, `kijimaMatrix_one`, `kijimaMatrix_pow`), closure of
   `IsUniformlyMonotone`, and tridiagonal Kijima formulas (`isUniformlyMonotone_of_tridiagonal`).
3. **Absorbing-boundary survival, discrete log-concavity (IFR), and Toeplitz lifts**:
   `Matrix.absorbingSurvival`, bounds/monotonicity, no internal zeros
   (`absorbingSurvival_noInternalZeros`), transient submatrix bridge
   (`pow_submatrix_castSucc_of_absorbing`, `absorbingSurvival_eq_sum_submatrix_pow`), discrete
   log-concavity under `IsTotallyNonnegOfOrder 2` and `IsUniformlyMonotone` (both pointwise and via
   `IsLogConcaveSeq` / `IsLogConcaveFin`), and order-`2` total nonnegativity of the lower-triangular
   Toeplitz matrix `lowerTriangularToeplitz (absorbingSurvival P)`.
4. **Concrete witnesses**: `finThreeBirthDeath` (both `IsTotallyNonnegOfOrder 2` and
   `IsUniformlyMonotone`, with `IsLogConcaveSeq` and `lowerTriangularToeplitz` order-`2` total
   nonnegativity), `finThreeNonLogConcave` (failing `IsTotallyNonnegOfOrder 2`,
   `IsUniformlyMonotone`, `IsLogConcaveSeq`, and Toeplitz order-`2` total nonnegativity, while
   satisfying `IsStrictLogConvexAt` at `1`), and `not_isTotallyNonnegOfOrder_two_neg_one`.

## Main declarations

* `Matrix.isTotallyNonnegOfOrder_two_iff`, `Matrix.IsTotallyNonnegOfOrder.pairMinor_nonneg_le`,
  `Matrix.isTotallyNonnegOfOrder_two_one`, `Matrix.IsTotallyNonnegOfOrder.smul_two`,
  `Matrix.IsTotallyNonnegOfOrder.pow_two`, `Matrix.isTotallyNonnegOfOrder_two_of_tridiagonal`.
* `Matrix.lowerOnesMat`, `Matrix.lowerDiffMat`, `Matrix.tailMatrix`, `Matrix.kijimaMatrix`,
  `Matrix.kijimaMatrix_mul`, `Matrix.kijimaMatrix_pow`, `Matrix.IsUniformlyMonotone`,
  `Matrix.IsUniformlyMonotone.kijimaMatrix_nonneg`, `Matrix.IsUniformlyMonotone.pow`,
  `Matrix.isUniformlyMonotone_of_tridiagonal`.
* `Matrix.absorbingSurvival`, `Matrix.pow_submatrix_castSucc_of_absorbing`,
  `Matrix.absorbingSurvival_eq_sum_submatrix_pow`, `Matrix.absorbingSurvival_noInternalZeros`,
  `Matrix.absorbingSurvival_logConcave_of_isTotallyNonnegOfOrder_two`,
  `Matrix.absorbingSurvival_logConcave_of_isUniformlyMonotone`,
  `Matrix.isLogConcaveSeq_absorbingSurvival_of_isTotallyNonnegOfOrder_two`,
  `Matrix.isLogConcaveSeq_absorbingSurvival_of_isUniformlyMonotone`,
  `Matrix.isLogConcaveFin_absorbingSurvival_of_isTotallyNonnegOfOrder_two`,
  `Matrix.isLogConcaveFin_absorbingSurvival_of_isUniformlyMonotone`,
  and the order-`2` lower-triangular Toeplitz total-nonnegativity lifts for
  `absorbingSurvival P` under `IsTotallyNonnegOfOrder 2` and `IsUniformlyMonotone`.
* `Matrix.finThreeBirthDeath`, `Matrix.finThreeBirthDeath_properties`,
  `Matrix.isLogConcaveSeq_absorbingSurvival_finThreeBirthDeath`,
  `Matrix.isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_finThreeBirthDeath`,
  `Matrix.finThreeNonLogConcave`, `Matrix.finThreeNonLogConcave_properties`,
  `Matrix.not_isLogConcaveSeq_absorbingSurvival_finThreeNonLogConcave`,
  `Matrix.isStrictLogConvexAt_absorbingSurvival_finThreeNonLogConcave_one`,
  `Matrix.not_isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_finThreeNonLogConcave`,
  `Matrix.not_isTotallyNonnegOfOrder_two_neg_one`.

## References

* Ye Liang, *Parity-Skeleton First-Passage Dynamics and Optimal Intervention in Two-Sided
  Discrete Monitoring Systems*, arXiv:2609.13000 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped Matrix

namespace Matrix

/-! ### 1. Order-2 total nonnegativity characterizations and closure -/

section OrderTwo

/-- A real matrix `A` indexed by linearly ordered types is totally nonnegative of order `2`
(`Matrix.IsTotallyNonnegOfOrder 2`) if and only if `A` is entrywise nonnegative and every `2 × 2`
minor with nondecreasing row and column indices is nonnegative. -/
theorem isTotallyNonnegOfOrder_two_iff {m n : Type*} [LinearOrder m] [LinearOrder n]
    {A : Matrix m n ℝ} :
    A.IsTotallyNonnegOfOrder 2 ↔
      (∀ i j, 0 ≤ A i j) ∧
        ∀ ⦃i₁ i₂ : m⦄, i₁ ≤ i₂ → ∀ ⦃j₁ j₂ : n⦄, j₁ ≤ j₂ →
          A i₁ j₂ * A i₂ j₁ ≤ A i₁ j₁ * A i₂ j₂ := by
  refine ⟨fun hA ↦ ⟨fun i j ↦ hA.entry_nonneg (by decide) i j, fun i₁ i₂ hi j₁ j₂ hj ↦ ?_⟩,
    fun ⟨hnn, hminor⟩ k hk rows cols hrows hcols ↦ ?_⟩
  · rcases hi.eq_or_lt with rfl | hi'
    · rw [mul_comm]
    · rcases hj.eq_or_lt with rfl | hj'
      · rw [mul_comm]
      · exact hA.pairMinor_nonneg le_rfl hi' hj'
  · interval_cases k
    · simp [det_isEmpty]
    · rw [det_fin_one]; exact hnn _ _
    · rw [det_fin_two]; simp only [submatrix_apply, sub_nonneg]
      exact hminor (hrows.monotone (Fin.zero_le 1)) (hcols.monotone (Fin.zero_le 1))

/-- Order-`2` total nonnegativity implies nonnegativity of all `2 × 2` minors with nondecreasing
(not necessarily strictly increasing) row and column indices. -/
theorem IsTotallyNonnegOfOrder.pairMinor_nonneg_le {m n : Type*} [LinearOrder m] [LinearOrder n]
    {A : Matrix m n ℝ} (hA : A.IsTotallyNonnegOfOrder 2) {i₁ i₂ : m} (hi : i₁ ≤ i₂)
    {j₁ j₂ : n} (hj : j₁ ≤ j₂) :
    A i₁ j₂ * A i₂ j₁ ≤ A i₁ j₁ * A i₂ j₂ :=
  (isTotallyNonnegOfOrder_two_iff.mp hA).2 hi hj

/-- The identity matrix on any linearly ordered index type with decidable equality is totally
nonnegative of order `2`. -/
theorem isTotallyNonnegOfOrder_two_one {m : Type*} [LinearOrder m] [DecidableEq m] :
    (1 : Matrix m m ℝ).IsTotallyNonnegOfOrder 2 := by
  have hnn : ∀ a b : m, (0 : ℝ) ≤ (1 : Matrix m m ℝ) a b := fun a b ↦ by
    by_cases h : a = b <;> simp [Matrix.one_apply, h]
  refine isTotallyNonnegOfOrder_two_iff.mpr ⟨hnn, fun i₁ i₂ hi j₁ j₂ hj ↦ ?_⟩
  by_cases h1 : i₁ = j₂
  · by_cases h2 : i₂ = j₁
    · subst h1; subst h2
      have heq : i₁ = i₂ := le_antisymm hi hj
      subst heq; simp
    · simp only [Matrix.one_apply, h2, ↓reduceIte, mul_zero]
      exact mul_nonneg (hnn i₁ j₁) (hnn i₂ j₂)
  · simp only [Matrix.one_apply, h1, ↓reduceIte, zero_mul]
    exact mul_nonneg (hnn i₁ j₁) (hnn i₂ j₂)

/-- Nonnegative scalar multiples preserve order-`2` total nonnegativity. -/
theorem IsTotallyNonnegOfOrder.smul_two {m n : Type*} [LinearOrder m] [LinearOrder n]
    {A : Matrix m n ℝ} (hA : A.IsTotallyNonnegOfOrder 2) {c : ℝ} (hc : 0 ≤ c) :
    (c • A).IsTotallyNonnegOfOrder 2 := by
  obtain ⟨hnn, hminor⟩ := isTotallyNonnegOfOrder_two_iff.mp hA
  refine isTotallyNonnegOfOrder_two_iff.mpr ⟨fun i j ↦ mul_nonneg hc (hnn i j),
    fun i₁ i₂ hi j₁ j₂ hj ↦ ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (hminor hi hj) (mul_nonneg hc hc)]

/-- Natural-number powers of a square matrix on `Fin m` that is totally nonnegative of order `2`
remain totally nonnegative of order `2`. -/
theorem IsTotallyNonnegOfOrder.pow_two {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsTotallyNonnegOfOrder 2) : ∀ t : ℕ, (A ^ t).IsTotallyNonnegOfOrder 2
  | 0 => by rw [pow_zero]; exact isTotallyNonnegOfOrder_two_one
  | t + 1 => by rw [pow_succ]; exact (hA.pow_two t).mul hA

/-- **Tridiagonal order-`2` total nonnegativity characterization**: an entrywise nonnegative
tridiagonal matrix on `Fin n` is totally nonnegative of order `2` if and only if every adjacent
`2 × 2` principal minor is nonnegative. -/
theorem isTotallyNonnegOfOrder_two_of_tridiagonal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hnn : ∀ i j, 0 ≤ A i j)
    (htri : ∀ i j : Fin n, i.val + 1 < j.val ∨ j.val + 1 < i.val → A i j = 0) :
    A.IsTotallyNonnegOfOrder 2 ↔
      ∀ (i : ℕ) (hi : i + 1 < n),
        A ⟨i, by omega⟩ ⟨i + 1, hi⟩ * A ⟨i + 1, hi⟩ ⟨i, by omega⟩ ≤
          A ⟨i, by omega⟩ ⟨i, by omega⟩ * A ⟨i + 1, hi⟩ ⟨i + 1, hi⟩ := by
  rw [isTotallyNonnegOfOrder_two_iff, and_iff_right hnn]
  refine ⟨fun hA i hi ↦ hA (by simp [Fin.le_def]) (by simp [Fin.le_def]),
    fun hadj i₁ i₂ hi j₁ j₂ hj ↦ ?_⟩
  by_cases h1 : i₁.val + 1 < j₂.val ∨ j₂.val + 1 < i₁.val
  · rw [htri i₁ j₂ h1, zero_mul]; exact mul_nonneg (hnn i₁ j₁) (hnn i₂ j₂)
  · by_cases h2 : i₂.val + 1 < j₁.val ∨ j₁.val + 1 < i₂.val
    · rw [htri i₂ j₁ h2, mul_zero]; exact mul_nonneg (hnn i₁ j₁) (hnn i₂ j₂)
    · by_cases heqi : i₁ = i₂
      · subst heqi; rw [mul_comm]
      · by_cases heqj : j₁ = j₂
        · subst heqj; rw [mul_comm]
        · have hi' : i₁.val < i₂.val := lt_of_le_of_ne hi (fun h ↦ heqi (Fin.ext h))
          have hj' : j₁.val < j₂.val := lt_of_le_of_ne hj (fun h ↦ heqj (Fin.ext h))
          have hbound : i₁.val + 1 < n := by omega
          have hi2_val : i₂.val = i₁.val + 1 := by omega
          have hj1_val : j₁.val = i₁.val := by omega
          have hj2_val : j₂.val = i₁.val + 1 := by omega
          have hi1_fin : (⟨i₁.val, by omega⟩ : Fin n) = i₁ := Fin.ext rfl
          have hi2_fin : (⟨i₁.val + 1, hbound⟩ : Fin n) = i₂ := Fin.ext hi2_val.symm
          have hle := hadj i₁.val hbound
          rw [hi1_fin, hi2_fin] at hle
          rwa [Fin.ext hj1_val, Fin.ext (hj2_val.trans hi2_val.symm)]

end OrderTwo

/-! ### 2. Upper-tail matrix, Kijima difference matrix, and uniform monotonicity -/

section Kijima

/-- Lower-triangular all-ones matrix `L` on `Fin m`: `L i j = 1` if `j ≤ i`, else `0`. -/
@[expose]
def lowerOnesMat (m : ℕ) : Matrix (Fin m) (Fin m) ℝ := fun i j ↦ if j ≤ i then 1 else 0

theorem lowerOnesMat_def (m : ℕ) : lowerOnesMat m = fun i j ↦ if j ≤ i then 1 else 0 := by rfl

@[simp, grind =] theorem lowerOnesMat_apply (m : ℕ) (i j : Fin m) :
    lowerOnesMat m i j = if j ≤ i then 1 else 0 := by rfl

/-- Lower-bidiagonal first-difference matrix `D` on `Fin m`: `1` on the main diagonal, `-1` on the
first subdiagonal (`j + 1 = i`), and `0` elsewhere. -/
@[expose]
def lowerDiffMat (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j ↦ if i = j then 1 else if j.val + 1 = i.val then -1 else 0

theorem lowerDiffMat_def (m : ℕ) :
    lowerDiffMat m = fun i j ↦ if i = j then 1 else if j.val + 1 = i.val then -1 else 0 := by rfl

@[simp, grind =] theorem lowerDiffMat_apply (m : ℕ) (i j : Fin m) :
    lowerDiffMat m i j = if i = j then 1 else if j.val + 1 = i.val then -1 else 0 := by rfl

/-- Left-multiplication of any matrix by `lowerDiffMat m` takes consecutive row differences. -/
theorem lowerDiffMat_mul_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    (lowerDiffMat m * A) i j =
      if _ : i.val = 0 then A i j else A i j - A ⟨i.val - 1, by omega⟩ j := by
  rw [Matrix.mul_apply]
  split_ifs with hi0
  · rw [Finset.sum_eq_single i]
    · simp [lowerDiffMat_apply]
    · intro k _ hki
      simp [lowerDiffMat_apply, hki.symm, show ¬ (k.val + 1 = i.val) by omega]
    · exact fun hi ↦ absurd (mem_univ i) hi
  · let prev : Fin m := ⟨i.val - 1, by omega⟩
    have hprev_ne : prev ≠ i := fun heq ↦ by
      have hval := congrArg Fin.val heq; dsimp only [prev] at hval; omega
    have hpair : ∑ k : Fin m, lowerDiffMat m i k * A k j =
        lowerDiffMat m i i * A i j + lowerDiffMat m i prev * A prev j := by
      rw [← Finset.sum_subset (s₁ := {i, prev}) (Finset.subset_univ _),
        Finset.sum_pair hprev_ne.symm]
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [lowerDiffMat_apply, show i ≠ k from fun h ↦ hk.1 h.symm,
        show ¬ (k.val + 1 = i.val) from fun h ↦ hk.2 (Fin.ext (by dsimp only [prev]; omega))]
    have h2 : lowerDiffMat m i prev = -1 := by
      simp [lowerDiffMat_apply, hprev_ne.symm, show prev.val + 1 =
          i.val by dsimp only [prev]; omega]
    rw [hpair, show lowerDiffMat m i i = 1 by simp [lowerDiffMat_apply], h2]; ring

/-- Right-multiplication of any matrix by `lowerOnesMat m` computes upper-tail row sums. -/
theorem mul_lowerOnesMat_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    (A * lowerOnesMat m) i j = ∑ k : Fin m, if j ≤ k then A i k else 0 := by
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [lowerOnesMat_apply]; split_ifs <;> ring

/-- `lowerDiffMat m` is a left inverse of `lowerOnesMat m`. -/
@[simp] theorem lowerDiffMat_mul_lowerOnesMat (m : ℕ) :
    lowerDiffMat m * lowerOnesMat m = 1 := by
  ext i j; rw [lowerDiffMat_mul_apply, Matrix.one_apply]
  by_cases hi0 : i.val = 0
  · rw [dite_eq_left hi0]
    by_cases hij : i = j
    · subst hij; simp [lowerOnesMat_apply]
    · simp [lowerOnesMat_apply, hij,
        show ¬ (j ≤ i) from fun hle ↦ hij (Fin.ext (by have := hle; omega))]
  · rw [dite_eq_right hi0]
    by_cases hij : i = j
    · subst hij
      simp [lowerOnesMat_apply,
        show ¬ (i ≤ (⟨i.val - 1, by omega⟩ : Fin m)) by simp [Fin.le_def]; omega]
    · by_cases hji : j ≤ i
      · have hlt : j.val < i.val := lt_of_le_of_ne hji (fun h ↦ hij (Fin.ext h.symm))
        simp [lowerOnesMat_apply, hij, hji,
          show j ≤ (⟨i.val - 1, by omega⟩ : Fin m) by simp [Fin.le_def]; omega]
      · simp [lowerOnesMat_apply, hij, hji,
          show ¬ (j ≤ (⟨i.val - 1, by omega⟩ : Fin m)) by simp only [Fin.le_def] at hji ⊢; omega]

/-- `lowerDiffMat m` is a right inverse of `lowerOnesMat m`. -/
@[simp] theorem lowerOnesMat_mul_lowerDiffMat (m : ℕ) :
    lowerOnesMat m * lowerDiffMat m = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hlast : j.val + 1 < m
  · let nxt : Fin m := ⟨j.val + 1, hlast⟩
    have hnxt_ne : j ≠ nxt := fun heq ↦ by
      have hv := congrArg Fin.val heq; dsimp only [nxt] at hv; omega
    have hpair : ∑ k : Fin m, lowerOnesMat m i k * lowerDiffMat m k j =
        lowerOnesMat m i j * lowerDiffMat m j j + lowerOnesMat m i nxt * lowerDiffMat m nxt j := by
      rw [← Finset.sum_subset (s₁ := {j, nxt}) (Finset.subset_univ _), Finset.sum_pair hnxt_ne]
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [lowerDiffMat_apply, hk.1,
        show ¬ (j.val + 1 = k.val) from fun h ↦ hk.2 (Fin.ext (by dsimp only [nxt]; omega))]
    have hd2 : lowerDiffMat m nxt j = -1 := by
      simp [lowerDiffMat_apply, hnxt_ne.symm, show j.val + 1 = nxt.val from rfl]
    rw [hpair, show lowerDiffMat m j j = 1 by simp [lowerDiffMat_apply], hd2,
      lowerOnesMat_apply, lowerOnesMat_apply]
    by_cases hij : i = j
    · subst hij; simp [show ¬ (nxt ≤ i) by simp [Fin.le_def, nxt]]
    · by_cases hji : j ≤ i
      · have hlt : j.val < i.val := lt_of_le_of_ne hji (fun h ↦ hij (Fin.ext h.symm))
        simp [hij, hji, show nxt ≤ i by simp [Fin.le_def, nxt]; omega]
      · simp [hij, hji, show ¬ (nxt ≤ i) by simp only [Fin.le_def, nxt] at hji ⊢; omega]
  · rw [Finset.sum_eq_single j]
    · rw [show lowerDiffMat m j j = 1 by simp [lowerDiffMat_apply], mul_one, lowerOnesMat_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, show ¬ (j ≤ i) from fun hle ↦ hij (Fin.ext (by have := hle; omega))]
    · intro k _ hkj; simp [lowerDiffMat_apply, hkj, show ¬ (j.val + 1 = k.val) by omega]
    · exact fun hj ↦ absurd (mem_univ j) hj

/-- Upper-tail matrix of `P : Matrix (Fin m) (Fin m) ℝ`: entry `(i, j)` is `∑ k ≥ j, P i k`. -/
@[expose]
def tailMatrix {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j ↦ ∑ k : Fin m, if j ≤ k then P i k else 0

theorem tailMatrix_def {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) :
    tailMatrix P = fun i j ↦ ∑ k : Fin m, if j ≤ k then P i k else 0 := by rfl

@[simp, grind =] theorem tailMatrix_apply {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    tailMatrix P i j = ∑ k : Fin m, if j ≤ k then P i k else 0 := by rfl

/-- Matrix factorization of the upper-tail matrix: `tailMatrix P = P * lowerOnesMat m`. -/
theorem tailMatrix_eq_mul_lowerOnesMat {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) :
    tailMatrix P = P * lowerOnesMat m := by
  ext i j; rw [tailMatrix_apply, mul_lowerOnesMat_apply]

/-- Kijima upper-tail difference matrix `H(P)`: row `0` equals row `0` of `tailMatrix P`, and row
`i > 0` equals row `i` minus row `i - 1` of `tailMatrix P`. -/
@[expose]
def kijimaMatrix {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j ↦ if _ : i.val = 0 then tailMatrix P i j
    else tailMatrix P i j - tailMatrix P ⟨i.val - 1, by omega⟩ j

theorem kijimaMatrix_def {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) :
    kijimaMatrix P = fun i j ↦ if _ : i.val = 0 then tailMatrix P i j
      else tailMatrix P i j - tailMatrix P ⟨i.val - 1, by omega⟩ j := by rfl

@[simp, grind =] theorem kijimaMatrix_apply {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    kijimaMatrix P i j = if _ : i.val = 0 then tailMatrix P i j
      else tailMatrix P i j - tailMatrix P ⟨i.val - 1, by omega⟩ j := by rfl

/-- Similarity factorization: `kijimaMatrix P = lowerDiffMat m * P * lowerOnesMat m`. -/
theorem kijimaMatrix_eq_lowerDiffMat_mul_mul_lowerOnesMat {m : ℕ}
    (P : Matrix (Fin m) (Fin m) ℝ) :
    kijimaMatrix P = lowerDiffMat m * P * lowerOnesMat m := by
  rw [Matrix.mul_assoc, ← tailMatrix_eq_mul_lowerOnesMat]
  ext i j; rw [kijimaMatrix_apply, lowerDiffMat_mul_apply]

/-- Kijima's transformation is multiplicative:
`kijimaMatrix (P * Q) = kijimaMatrix P * kijimaMatrix Q`. -/
@[simp] theorem kijimaMatrix_mul {m : ℕ} (P Q : Matrix (Fin m) (Fin m) ℝ) :
    kijimaMatrix (P * Q) = kijimaMatrix P * kijimaMatrix Q := by
  simp only [kijimaMatrix_eq_lowerDiffMat_mul_mul_lowerOnesMat]
  calc lowerDiffMat m * (P * Q) * lowerOnesMat m
      = lowerDiffMat m * P * 1 * Q * lowerOnesMat m := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = lowerDiffMat m * P * (lowerOnesMat m * lowerDiffMat m) * Q * lowerOnesMat m := by
          rw [lowerOnesMat_mul_lowerDiffMat]
    _ = (lowerDiffMat m * P * lowerOnesMat m) * (lowerDiffMat m * Q * lowerOnesMat m) := by
          simp only [Matrix.mul_assoc]

/-- Kijima's transformation maps the identity matrix to itself. -/
@[simp] theorem kijimaMatrix_one (m : ℕ) :
    kijimaMatrix (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  rw [kijimaMatrix_eq_lowerDiffMat_mul_mul_lowerOnesMat, Matrix.mul_one,
    lowerDiffMat_mul_lowerOnesMat]

/-- Kijima's transformation commutes with natural-number matrix powers. -/
@[simp] theorem kijimaMatrix_pow {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) :
    ∀ n : ℕ, kijimaMatrix (P ^ n) = kijimaMatrix P ^ n
  | 0 => by rw [pow_zero, pow_zero, kijimaMatrix_one]
  | n + 1 => by rw [pow_succ, pow_succ, kijimaMatrix_mul, kijimaMatrix_pow P n]

/-- A matrix `P : Matrix (Fin m) (Fin m) ℝ` is **uniformly monotone** in the sense of Kijima if
its Kijima difference matrix `kijimaMatrix P` is totally nonnegative of order `2` (combining
entrywise nonnegativity and nonnegativity of all `2 × 2` minors). -/
def IsUniformlyMonotone {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (kijimaMatrix P).IsTotallyNonnegOfOrder 2

theorem isUniformlyMonotone_def {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) :
    P.IsUniformlyMonotone ↔ (kijimaMatrix P).IsTotallyNonnegOfOrder 2 := Iff.rfl

theorem isUniformlyMonotone_iff {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ} :
    P.IsUniformlyMonotone ↔ (kijimaMatrix P).IsTotallyNonnegOfOrder 2 := Iff.rfl

/-- Every entry of `kijimaMatrix P` is nonnegative when `P` is uniformly monotone. -/
theorem IsUniformlyMonotone.kijimaMatrix_nonneg {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.IsUniformlyMonotone) (i j : Fin m) : 0 ≤ kijimaMatrix P i j :=
  (isUniformlyMonotone_iff.mp hP).entry_nonneg (by decide) i j

/-- The identity matrix is uniformly monotone. -/
theorem isUniformlyMonotone_one (m : ℕ) :
    (1 : Matrix (Fin m) (Fin m) ℝ).IsUniformlyMonotone := by
  rw [isUniformlyMonotone_iff, kijimaMatrix_one]
  exact isTotallyNonnegOfOrder_two_one

/-- The product of two uniformly monotone matrices is uniformly monotone. -/
theorem IsUniformlyMonotone.mul {m : ℕ} {P Q : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.IsUniformlyMonotone) (hQ : Q.IsUniformlyMonotone) :
    (P * Q).IsUniformlyMonotone := by
  rw [isUniformlyMonotone_iff, kijimaMatrix_mul]
  exact (isUniformlyMonotone_iff.mp hP).mul (isUniformlyMonotone_iff.mp hQ)

/-- Natural-number powers of a uniformly monotone matrix are uniformly monotone. -/
theorem IsUniformlyMonotone.pow {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.IsUniformlyMonotone) (n : ℕ) : (P ^ n).IsUniformlyMonotone := by
  rw [isUniformlyMonotone_iff, kijimaMatrix_pow]
  exact (isUniformlyMonotone_iff.mp hP).pow_two n

/-- For any row-stochastic matrix `P`, column `0` of `tailMatrix P` is identically `1`. -/
theorem tailMatrix_zero_of_mem_rowStochastic {m : ℕ} [NeZero m]
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : P ∈ rowStochastic ℝ (Fin m)) (i : Fin m) :
    tailMatrix P i 0 = 1 := by
  rw [tailMatrix_apply]; simp only [Fin.zero_le, ↓reduceIte]
  exact sum_row_of_mem_rowStochastic hP i

/-- For any row-stochastic matrix `P`, column `0` of `kijimaMatrix P` is `1` in row `0` and `0` in
all subsequent rows. -/
theorem kijimaMatrix_col_zero_of_mem_rowStochastic {m : ℕ} [NeZero m]
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : P ∈ rowStochastic ℝ (Fin m)) (i : Fin m) :
    kijimaMatrix P i 0 = if i.val = 0 then 1 else 0 := by
  rw [kijimaMatrix_apply]; split_ifs
  · exact tailMatrix_zero_of_mem_rowStochastic hP i
  · rw [tailMatrix_zero_of_mem_rowStochastic hP i,
      tailMatrix_zero_of_mem_rowStochastic hP ⟨i.val - 1, by omega⟩, sub_self]

/-- For a row-stochastic matrix `P` on `Fin (r + 1)` with absorbing top state `Fin.last r`,
every non-diagonal entry of the last row vanishes. -/
theorem apply_last_eq_zero_of_absorbing {r : ℕ} {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin (r + 1))) (habs : P (Fin.last r) (Fin.last r) = 1)
    {j : Fin (r + 1)} (hj : j ≠ Fin.last r) : P (Fin.last r) j = 0 := by
  have hsplit : P (Fin.last r) (Fin.last r) +
      ∑ k ∈ Finset.univ.erase (Fin.last r), P (Fin.last r) k = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ _), sum_row_of_mem_rowStochastic hP (Fin.last r)]
  have herase : ∑ k ∈ Finset.univ.erase (Fin.last r), P (Fin.last r) k = 0 := by linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ nonneg_of_mem_rowStochastic hP)).mp
    herase j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)

/-- For a row-stochastic matrix `P` on `Fin (r + 1)` with absorbing top state `Fin.last r`,
row `Fin.last r` of `tailMatrix P` is identically `1`. -/
theorem tailMatrix_last_row_of_absorbing {r : ℕ} {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin (r + 1))) (habs : P (Fin.last r) (Fin.last r) = 1)
    (j : Fin (r + 1)) : tailMatrix P (Fin.last r) j = 1 := by
  rw [tailMatrix_apply, Finset.sum_eq_single (Fin.last r)]
  · simp [Fin.le_last, habs]
  · intro k _ hk; simp [apply_last_eq_zero_of_absorbing hP habs hk]
  · exact fun h ↦ absurd (mem_univ _) h

private lemma tailMatrix_eq_zero_of_add_one_lt {r : ℕ}
    {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (htri : ∀ i j : Fin (r + 1), i.val + 1 < j.val ∨ j.val + 1 < i.val → P i j = 0)
    {i j : Fin (r + 1)} (hij : i.val + 1 < j.val) : tailMatrix P i j = 0 := by
  rw [tailMatrix_apply]; refine sum_eq_zero fun k _ ↦ ?_
  split_ifs with hjk
  · exact htri i k (Or.inl (by have := hjk; omega))
  · rfl

private lemma tailMatrix_eq_one_of_lt {r : ℕ}
    {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin (r + 1)))
    (htri : ∀ i j : Fin (r + 1), i.val + 1 < j.val ∨ j.val + 1 < i.val → P i j = 0)
    {i j : Fin (r + 1)} (hji : j.val < i.val) : tailMatrix P i j = 1 := by
  rw [tailMatrix_apply, ← sum_row_of_mem_rowStochastic hP i]
  refine sum_congr rfl fun k _ ↦ ?_
  split_ifs with hjk
  · rfl
  · exact (htri i k (Or.inr (by have : ¬ (j.val ≤ k.val) := hjk; omega))).symm

private lemma tailMatrix_succ_of_tridiagonal {r : ℕ}
    {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (htri : ∀ i j : Fin (r + 1), i.val + 1 < j.val ∨ j.val + 1 < i.val → P i j = 0)
    {i : ℕ} (hi : i + 1 ≤ r) :
    tailMatrix P ⟨i, by omega⟩ ⟨i + 1, by omega⟩ = P ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := by
  rw [tailMatrix_apply, Finset.sum_eq_single ⟨i + 1, by omega⟩]
  · simp
  · intro k _ hk; split_ifs with hle
    · have hle' : i + 1 ≤ k.val := hle
      have hne : k.val ≠ i + 1 := fun h ↦ hk (Fin.ext h)
      exact htri ⟨i, by omega⟩ k (Or.inl (by dsimp; omega))
    · rfl
  · exact fun h ↦ absurd (mem_univ _) h

private lemma tailMatrix_diag_of_tridiagonal {r : ℕ}
    {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin (r + 1)))
    (htri : ∀ i j : Fin (r + 1), i.val + 1 < j.val ∨ j.val + 1 < i.val → P i j = 0)
    {i : ℕ} (hi0 : 0 < i) (hi : i ≤ r) :
    tailMatrix P ⟨i, by omega⟩ ⟨i, by omega⟩ = 1 - P ⟨i, by omega⟩ ⟨i - 1, by omega⟩ := by
  have hcomp : tailMatrix P ⟨i, by omega⟩ ⟨i, by omega⟩ +
      ∑ k : Fin (r + 1), (if (⟨i, by omega⟩ : Fin (r + 1)) ≤ k then 0 else P ⟨i, by omega⟩ k) =
      1 := by
    rw [tailMatrix_apply, ← sum_add_distrib, ← sum_row_of_mem_rowStochastic hP ⟨i, by omega⟩]
    refine sum_congr rfl fun k _ ↦ ?_; split_ifs <;> ring
  have hbelow :
      (∑ k : Fin (r + 1), (if (⟨i, by omega⟩ : Fin (r + 1)) ≤ k then 0 else P ⟨i, by omega⟩ k)) =
        P ⟨i, by omega⟩ ⟨i - 1, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨i - 1, by omega⟩]
    · simp [show ¬ ((⟨i, by omega⟩ : Fin (r + 1)) ≤ ⟨i - 1, by omega⟩) by simp [Fin.le_def]; omega]
    · intro k _ hk; split_ifs with hle
      · rfl
      · have hnot : ¬ (i ≤ k.val) := hle
        have hne : k.val ≠ i - 1 := fun h ↦ hk (Fin.ext h)
        exact htri ⟨i, by omega⟩ k (Or.inr (by dsimp; omega))
    · exact fun h ↦ absurd (mem_univ _) h
  linarith

/-- For a tridiagonal row-stochastic matrix `P` on `Fin (r + 1)`, its Kijima matrix
`kijimaMatrix P` is again tridiagonal. -/
theorem kijimaMatrix_eq_zero_of_tridiagonal {r : ℕ}
    {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin (r + 1)))
    (htri : ∀ i j : Fin (r + 1), i.val + 1 < j.val ∨ j.val + 1 < i.val → P i j = 0)
    (i j : Fin (r + 1)) (hij : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    kijimaMatrix P i j = 0 := by
  rw [kijimaMatrix_apply]; rcases hij with h1 | h2
  · split_ifs
    · exact tailMatrix_eq_zero_of_add_one_lt htri h1
    · rw [tailMatrix_eq_zero_of_add_one_lt htri h1,
        tailMatrix_eq_zero_of_add_one_lt htri (by dsimp; omega), sub_self]
  · rw [dite_eq_right (show i.val ≠ 0 by omega), tailMatrix_eq_one_of_lt hP htri (by omega),
      tailMatrix_eq_one_of_lt hP htri (by dsimp; omega), sub_self]

/-- Explicit superdiagonal formula for `kijimaMatrix P` of a tridiagonal row-stochastic matrix:
for `i + 1 ≤ r`, `kijimaMatrix P i (i + 1) = P i (i + 1)`. -/
theorem kijimaMatrix_superdiag_of_tridiagonal {r : ℕ}
    {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (htri : ∀ i j : Fin (r + 1), i.val + 1 < j.val ∨ j.val + 1 < i.val → P i j = 0)
    (i : ℕ) (hi : i + 1 ≤ r) :
    kijimaMatrix P ⟨i, by omega⟩ ⟨i + 1, by omega⟩ = P ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := by
  rw [kijimaMatrix_apply]; split_ifs with hi0
  · exact tailMatrix_succ_of_tridiagonal htri hi
  · rw [tailMatrix_succ_of_tridiagonal htri hi,
      tailMatrix_eq_zero_of_add_one_lt htri (by dsimp at hi0 ⊢; omega), sub_zero]

/-- Explicit subdiagonal formula for `kijimaMatrix P` of a tridiagonal row-stochastic matrix:
for `i + 1 ≤ r`, `kijimaMatrix P (i + 1) i = 0` when `i = 0`, and `P i (i - 1)` when `0 < i`. -/
theorem kijimaMatrix_subdiag_of_tridiagonal {r : ℕ}
    {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin (r + 1)))
    (htri : ∀ i j : Fin (r + 1), i.val + 1 < j.val ∨ j.val + 1 < i.val → P i j = 0)
    (i : ℕ) (hi : i + 1 ≤ r) :
    kijimaMatrix P ⟨i + 1, by omega⟩ ⟨i, by omega⟩ =
      if hi0 : i = 0 then 0 else P ⟨i, by omega⟩ ⟨i - 1, by omega⟩ := by
  rw [kijimaMatrix_apply, dite_eq_right (by dsimp; omega),
    tailMatrix_eq_one_of_lt hP htri (by dsimp; omega),
    show (⟨(⟨i + 1, by omega⟩ : Fin (r + 1)).val - 1, by omega⟩ : Fin (r + 1)) = ⟨i, by omega⟩ from
      Fin.ext rfl]
  split_ifs with hi0
  · subst hi0
    have h0 : tailMatrix P (⟨0, by omega⟩ : Fin (r + 1)) ⟨0, by omega⟩ = 1 :=
      tailMatrix_zero_of_mem_rowStochastic hP ⟨0, by omega⟩
    rw [h0, sub_self]
  · rw [tailMatrix_diag_of_tridiagonal hP htri (by omega) (by omega)]; ring

/-- Explicit diagonal formula for `kijimaMatrix P` of a tridiagonal row-stochastic matrix with
absorbing top state `Fin.last r`:
- at `i = 0`: `1`;
- at `0 < i < r`: `1 - P i (i - 1) - P (i - 1) i`;
- at `i = r` (`0 < r`): `1 - P (r - 1) r`. -/
theorem kijimaMatrix_diag_of_tridiagonal {r : ℕ}
    {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin (r + 1)))
    (habs : P (Fin.last r) (Fin.last r) = 1)
    (htri : ∀ i j : Fin (r + 1), i.val + 1 < j.val ∨ j.val + 1 < i.val → P i j = 0)
    (i : ℕ) (hi : i ≤ r) :
    kijimaMatrix P ⟨i, by omega⟩ ⟨i, by omega⟩ =
      if i = 0 then 1
      else if i = r then 1 - P ⟨i - 1, by omega⟩ ⟨i, by omega⟩
      else 1 - P ⟨i, by omega⟩ ⟨i - 1, by omega⟩ - P ⟨i - 1, by omega⟩ ⟨i, by omega⟩ := by
  rw [kijimaMatrix_apply]
  by_cases hi0 : i = 0
  · subst hi0; rw [dite_eq_left rfl, ite_eq_left rfl]
    exact tailMatrix_zero_of_mem_rowStochastic hP ⟨0, by omega⟩
  · rw [dite_eq_right hi0, ite_eq_right hi0,
      show (⟨(⟨i, by omega⟩ : Fin (r + 1)).val - 1, by omega⟩ : Fin (r + 1)) =
          ⟨i - 1, by omega⟩ from
        Fin.ext rfl]
    have hsucc : tailMatrix P ⟨i - 1, by omega⟩ ⟨i, by omega⟩ =
        P ⟨i - 1, by omega⟩ ⟨i, by omega⟩ := by
      have h := tailMatrix_succ_of_tridiagonal htri (i := i - 1) (by omega)
      have hval : i - 1 + 1 = i := by omega
      rwa [show (⟨i - 1 + 1, by omega⟩ : Fin (r + 1)) = ⟨i, by omega⟩ from Fin.ext hval] at h
    by_cases hir : i = r
    · rw [ite_eq_left hir, hsucc,
        show (⟨i, by omega⟩ : Fin (r + 1)) = Fin.last r from Fin.ext hir,
        tailMatrix_last_row_of_absorbing hP habs]
    · rw [ite_eq_right hir, tailMatrix_diag_of_tridiagonal hP htri (by omega) hi, hsucc]

/-- **Tridiagonal Kijima uniform monotonicity criterion**: a tridiagonal row-stochastic matrix `P`
on `Fin (r + 1)` with absorbing top state `Fin.last r` is uniformly monotone if:
1. every interior diagonal entry of `kijimaMatrix P` is nonnegative:
   `P i (i - 1) + P (i - 1) i ≤ 1` for `0 < i < r`;
2. every adjacent `2 × 2` minor of `kijimaMatrix P` is nonnegative:
   for `0 < i` and `i + 1 ≤ r`,
   `P i (i + 1) * P i (i - 1) ≤ (1 - P i (i - 1) - P (i - 1) i) * (kijimaMatrix P (i + 1) (i + 1))`.
-/
theorem isUniformlyMonotone_of_tridiagonal {r : ℕ}
    {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin (r + 1)))
    (habs : P (Fin.last r) (Fin.last r) = 1)
    (htri : ∀ i j : Fin (r + 1), i.val + 1 < j.val ∨ j.val + 1 < i.val → P i j = 0)
    (hdiag : ∀ (i : ℕ) (hi0 : 0 < i) (hir : i < r),
      P ⟨i, by omega⟩ ⟨i - 1, by omega⟩ + P ⟨i - 1, by omega⟩ ⟨i, by omega⟩ ≤ 1)
    (hminor : ∀ (i : ℕ) (hi0 : 0 < i) (hi : i + 1 ≤ r),
      P ⟨i, by omega⟩ ⟨i + 1, by omega⟩ * P ⟨i, by omega⟩ ⟨i - 1, by omega⟩ ≤
        (1 - P ⟨i, by omega⟩ ⟨i - 1, by omega⟩ - P ⟨i - 1, by omega⟩ ⟨i, by omega⟩) *
          (if i + 1 = r then 1 - P ⟨i, by omega⟩ ⟨i + 1, by omega⟩
           else 1 - P ⟨i + 1, by omega⟩ ⟨i, by omega⟩ - P ⟨i, by omega⟩ ⟨i + 1, by omega⟩)) :
    P.IsUniformlyMonotone := by
  have hHtri := kijimaMatrix_eq_zero_of_tridiagonal hP htri
  have hHnn : ∀ i j : Fin (r + 1), 0 ≤ kijimaMatrix P i j := fun i j ↦ by
    by_cases hout : i.val + 1 < j.val ∨ j.val + 1 < i.val
    · rw [hHtri i j hout]
    · by_cases heq : i.val = j.val
      · rw [Fin.ext heq.symm]
        have hd := kijimaMatrix_diag_of_tridiagonal hP habs htri i.val (by omega)
        change 0 ≤ kijimaMatrix P ⟨i.val, i.isLt⟩ ⟨i.val, i.isLt⟩; rw [hd]; split_ifs
        · exact zero_le_one
        · linarith [le_one_of_mem_rowStochastic hP
            (i := (⟨i.val - 1, by omega⟩ : Fin (r + 1))) (j := ⟨i.val, by omega⟩)]
        · linarith [hdiag i.val (by omega) (by omega)]
      · by_cases hsup : j.val = i.val + 1
        · have hsup_eq := kijimaMatrix_superdiag_of_tridiagonal htri i.val (by omega)
          rw [show (⟨i.val + 1, by omega⟩ : Fin (r + 1)) = j from Fin.ext hsup.symm] at hsup_eq
          change 0 ≤ kijimaMatrix P ⟨i.val, i.isLt⟩ j; rw [hsup_eq]
          exact nonneg_of_mem_rowStochastic hP
        · have hsub : i.val = j.val + 1 := by omega
          have hsub_eq := kijimaMatrix_subdiag_of_tridiagonal hP htri j.val (by omega)
          rw [show (⟨j.val + 1, by omega⟩ : Fin (r + 1)) = i from Fin.ext hsub.symm] at hsub_eq
          change 0 ≤ kijimaMatrix P i ⟨j.val, j.isLt⟩; rw [hsub_eq]; split_ifs
          · exact le_rfl
          · exact nonneg_of_mem_rowStochastic hP
  rw [isUniformlyMonotone_iff]
  refine (isTotallyNonnegOfOrder_two_of_tridiagonal hHnn hHtri).mpr fun i hi ↦ ?_
  rw [kijimaMatrix_superdiag_of_tridiagonal htri i (by omega),
    kijimaMatrix_subdiag_of_tridiagonal hP htri i (by omega),
    kijimaMatrix_diag_of_tridiagonal hP habs htri i (by omega),
    kijimaMatrix_diag_of_tridiagonal hP habs htri (i + 1) (by omega)]
  by_cases hi0 : i = 0
  · subst hi0
    simp only [↓reduceDIte, mul_zero, ↓reduceIte, one_mul, Nat.zero_add, one_ne_zero]
    split_ifs
    · linarith [le_one_of_mem_rowStochastic hP (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)]
    · linarith [hdiag 1 (by omega) (by omega)]
  · simp only [dite_eq_right hi0, ite_eq_right hi0, show i ≠ r by omega, ↓reduceIte,
      show i + 1 ≠ 0 by omega, Nat.add_sub_cancel]
    exact hminor i (by omega) (by omega)

end Kijima

/-! ### 3. Absorbing-boundary survival and discrete log-concavity (IFR) -/

section AbsorbingSurvival

/-- Survival probability up to step `n` starting from state `0` for an absorbing Markov chain
`P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ` with absorbing top state `Fin.last r`:
`absorbingSurvival P n = 1 - (P ^ n) 0 (Fin.last r)`. -/
def absorbingSurvival {r : ℕ} (P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (n : ℕ) : ℝ :=
  1 - (P ^ n) 0 (Fin.last r)

theorem absorbingSurvival_def {r : ℕ} (P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (n : ℕ) :
    absorbingSurvival P n = 1 - (P ^ n) 0 (Fin.last r) := by rfl

@[simp, grind =] theorem absorbingSurvival_apply {r : ℕ}
    (P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (n : ℕ) :
    absorbingSurvival P n = 1 - (P ^ n) 0 (Fin.last r) := by rfl

/-- At time `n = 0`, survival from state `0` is `1` when `0 < r` and `0` when `r = 0`. -/
theorem absorbingSurvival_zero {r : ℕ} (P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :
    absorbingSurvival P 0 = if r = 0 then 0 else 1 := by
  rw [absorbingSurvival_apply, pow_zero, Matrix.one_apply]
  split_ifs with h1 h2 h2
  · norm_num
  · have hval := congrArg Fin.val h1; simp only [Fin.val_zero, Fin.val_last] at hval
    exact absurd hval.symm h2
  · subst h2; exact absurd (Fin.ext rfl) h1
  · norm_num

private lemma pow_mem_rowStochastic {m : Type*} [Fintype m] [DecidableEq m]
    {P : Matrix m m ℝ} (hP : P ∈ rowStochastic ℝ m) (n : ℕ) :
    P ^ n ∈ rowStochastic ℝ m :=
  Submonoid.pow_mem (rowStochastic ℝ m) hP n

/-- For a row-stochastic matrix `P` with absorbing top state `Fin.last r`, every natural power
`P ^ n` also has absorbing top state `Fin.last r`. -/
theorem pow_apply_last_last_of_absorbing {r : ℕ}
    {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin (r + 1))) (habs : P (Fin.last r) (Fin.last r) = 1) :
    ∀ n : ℕ, (P ^ n) (Fin.last r) (Fin.last r) = 1
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single (Fin.last r)]
      · rw [pow_apply_last_last_of_absorbing hP habs n, habs, mul_one]
      · intro k _ hk
        rw [apply_last_eq_zero_of_absorbing (pow_mem_rowStochastic hP n)
          (pow_apply_last_last_of_absorbing hP habs n) hk, zero_mul]
      · exact fun h ↦ absurd (mem_univ _) h

/-- Survival probability is always nonnegative for row-stochastic `P`. -/
theorem absorbingSurvival_nonneg {r : ℕ} {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin (r + 1))) (n : ℕ) :
    0 ≤ absorbingSurvival P n := by
  rw [absorbingSurvival_apply]
  linarith [le_one_of_mem_rowStochastic (pow_mem_rowStochastic hP n) (i := 0) (j := Fin.last r)]

/-- Survival probability is at most `1` for row-stochastic `P`. -/
theorem absorbingSurvival_le_one {r : ℕ} {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin (r + 1))) (n : ℕ) :
    absorbingSurvival P n ≤ 1 := by
  rw [absorbingSurvival_apply]
  linarith [nonneg_of_mem_rowStochastic (pow_mem_rowStochastic hP n) (i := 0) (j := Fin.last r)]

/-- Survival probability is nonincreasing (antitone) in time `n` when `Fin.last r` is absorbing. -/
theorem antitone_absorbingSurvival {r : ℕ} {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin (r + 1))) (habs : P (Fin.last r) (Fin.last r) = 1) :
    Antitone (absorbingSurvival P) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [absorbingSurvival_apply, absorbingSurvival_apply, pow_succ, Matrix.mul_apply]
  have hle : (P ^ n) 0 (Fin.last r) ≤ ∑ k : Fin (r + 1), (P ^ n) 0 k * P k (Fin.last r) := by
    calc (P ^ n) 0 (Fin.last r)
        = (P ^ n) 0 (Fin.last r) * P (Fin.last r) (Fin.last r) := by rw [habs, mul_one]
      _ ≤ ∑ k : Fin (r + 1), (P ^ n) 0 k * P k (Fin.last r) :=
          Finset.single_le_sum (f := fun k : Fin (r + 1) ↦ (P ^ n) 0 k * P k (Fin.last r))
            (fun _ _ ↦ mul_nonneg (nonneg_of_mem_rowStochastic (pow_mem_rowStochastic hP n))
              (nonneg_of_mem_rowStochastic hP))
            (Finset.mem_univ (Fin.last r))
  linarith

/-- For a row-stochastic matrix `P` with absorbing top state `Fin.last r`, taking the transient
principal submatrix on `Fin r` commutes with matrix powers. -/
theorem pow_submatrix_castSucc_of_absorbing {r : ℕ}
    {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin (r + 1))) (habs : P (Fin.last r) (Fin.last r) = 1) :
    ∀ n : ℕ, (P ^ n).submatrix Fin.castSucc Fin.castSucc =
      (P.submatrix Fin.castSucc Fin.castSucc) ^ n
  | 0 => by ext i j; simp [Matrix.submatrix_apply, Matrix.one_apply, Fin.castSucc_inj]
  | n + 1 => by
      rw [pow_succ, pow_succ, ← pow_submatrix_castSucc_of_absorbing hP habs n]
      ext i j
      rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc,
        apply_last_eq_zero_of_absorbing hP habs (Fin.castSucc_ne_last j)]
      simp only [mul_zero, add_zero, Matrix.submatrix_apply]

private lemma absorbingSurvival_eq_sum_castSucc {r : ℕ}
    {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin (r + 1))) (n : ℕ) :
    absorbingSurvival P n = ∑ j : Fin r, (P ^ n) 0 (Fin.castSucc j) := by
  have hsum := sum_row_of_mem_rowStochastic (pow_mem_rowStochastic hP n) 0
  rw [Fin.sum_univ_castSucc] at hsum; rw [absorbingSurvival_apply]; linarith

/-- For `0 < r`, the absorbing survival probability at step `n` equals the `0`-th row sum of the
`n`-th power of the transient submatrix `Q = P.submatrix Fin.castSucc Fin.castSucc`. -/
theorem absorbingSurvival_eq_sum_submatrix_pow {r : ℕ} (hr : 0 < r)
    {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin (r + 1))) (habs : P (Fin.last r) (Fin.last r) = 1) (n : ℕ) :
    absorbingSurvival P n =
      ∑ j : Fin r, ((P.submatrix Fin.castSucc Fin.castSucc) ^ n) ⟨0, hr⟩ j := by
  rw [absorbingSurvival_eq_sum_castSucc hP n, ← pow_submatrix_castSucc_of_absorbing hP habs n]
  exact sum_congr rfl fun j _ ↦ by
    rw [Matrix.submatrix_apply, show (Fin.castSucc ⟨0, hr⟩ : Fin (r + 1)) = 0 from Fin.ext rfl]

private lemma sum_pair_split_lt {ι : Type*} [Fintype ι] [LinearOrder ι]
    (g : ι → ι → ℝ) (hdiag : ∀ i : ι, g i i = 0) :
    ∑ i : ι, ∑ j : ι, g i j = ∑ i : ι, ∑ j : ι, if i < j then g i j + g j i else 0 := by
  have hsplit : ∑ i : ι, ∑ j : ι, g i j =
      (∑ i : ι, ∑ j : ι, if i < j then g i j else 0) +
      (∑ i : ι, ∑ j : ι, if j < i then g i j else 0) := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt, lt_asymm hlt]
    · simp [hdiag]
    · simp [hgt, lt_asymm hgt]
  rw [hsplit, show (∑ i : ι, ∑ j : ι, if j < i then g i j else 0) =
    ∑ i : ι, ∑ j : ι, if i < j then g j i else 0 from sum_comm]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- **Order-`2` total nonnegativity implies discrete log-concavity (IFR) of absorption time**:
if `P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ` is row-stochastic with absorbing top state
`Fin.last r` and satisfies `P.IsTotallyNonnegOfOrder 2`, then its survival sequence
`absorbingSurvival P` is discrete log-concave:
`absorbingSurvival P n * absorbingSurvival P (n + 2) ≤ absorbingSurvival P (n + 1) ^ 2`. -/
theorem absorbingSurvival_logConcave_of_isTotallyNonnegOfOrder_two {r : ℕ}
    {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin (r + 1))) (habs : P (Fin.last r) (Fin.last r) = 1)
    (hTN2 : P.IsTotallyNonnegOfOrder 2) (n : ℕ) :
    absorbingSurvival P n * absorbingSurvival P (n + 2) ≤
      absorbingSurvival P (n + 1) ^ 2 := by
  let s : Fin (r + 1) → ℝ := fun k ↦ 1 - P k (Fin.last r)
  have hs_anti : ∀ ⦃k₁ k₂ : Fin (r + 1)⦄, k₁ ≤ k₂ → s k₂ ≤ s k₁ := fun k₁ k₂ hk ↦ by
    dsimp only [s]
    have hminor_sum :
        ∑ j : Fin (r + 1), P k₁ (Fin.last r) * P k₂ j ≤
          ∑ j : Fin (r + 1), P k₁ j * P k₂ (Fin.last r) :=
      sum_le_sum fun j _ ↦ hTN2.pairMinor_nonneg_le hk (Fin.le_last j)
    rw [← mul_sum, sum_row_of_mem_rowStochastic hP k₂, mul_one,
      ← sum_mul, sum_row_of_mem_rowStochastic hP k₁, one_mul] at hminor_sum
    linarith
  have hratio : ∀ ⦃j₁ j₂ : Fin (r + 1)⦄, j₁ ≤ j₂ →
      (P ^ n) 0 j₂ * (P ^ (n + 1)) 0 j₁ ≤ (P ^ n) 0 j₁ * (P ^ (n + 1)) 0 j₂ := fun j₁ j₂ hj ↦ by
    rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply, mul_sum, mul_sum]
    exact sum_le_sum fun k _ ↦ by
      linarith [mul_le_mul_of_nonneg_left
        ((hTN2.pow_two n).pairMinor_nonneg_le (Fin.zero_le k) hj)
        (nonneg_of_mem_rowStochastic hP (i := 0) (j := k))]
  have hsurv_step : ∀ m : ℕ,
      absorbingSurvival P (m + 1) =
        ∑ j : Fin r, (P ^ m) 0 (Fin.castSucc j) * s (Fin.castSucc j) := fun m ↦ by
    have hfull : absorbingSurvival P (m + 1) = ∑ k : Fin (r + 1), (P ^ m) 0 k * s k := by
      rw [absorbingSurvival_apply, pow_succ, Matrix.mul_apply,
        ← sum_row_of_mem_rowStochastic (pow_mem_rowStochastic hP m) 0, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ ↦ by dsimp only [s]; ring
    rw [hfull, Fin.sum_univ_castSucc, show s (Fin.last r) = 0 by simp [s, habs], mul_zero, add_zero]
  let a : Fin r → ℝ := fun j ↦ (P ^ n) 0 (Fin.castSucc j)
  let b : Fin r → ℝ := fun j ↦ (P ^ (n + 1)) 0 (Fin.castSucc j)
  let w : Fin r → ℝ := fun j ↦ s (Fin.castSucc j)
  rw [sq, absorbingSurvival_eq_sum_castSucc hP n, hsurv_step (n + 1)]
  nth_rw 1 [absorbingSurvival_eq_sum_castSucc hP (n + 1)]
  rw [hsurv_step n]
  change (∑ j : Fin r, a j) * (∑ j : Fin r, b j * w j) ≤
    (∑ j : Fin r, b j) * (∑ j : Fin r, a j * w j)
  let g : Fin r → Fin r → ℝ := fun j₁ j₂ ↦ (b j₂ * a j₁ - a j₂ * b j₁) * w j₁
  have hexp : (∑ j : Fin r, b j) * (∑ j : Fin r, a j * w j) -
      (∑ j : Fin r, a j) * (∑ j : Fin r, b j * w j) = ∑ j₁ : Fin r, ∑ j₂ : Fin r, g j₁ j₂ := by
    have h1 : (∑ j : Fin r, b j) * (∑ j : Fin r, a j * w j) =
        ∑ j₁ : Fin r, ∑ j₂ : Fin r, b j₂ * (a j₁ * w j₁) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ sum_mul _ _ _
    have h2 : (∑ j : Fin r, a j) * (∑ j : Fin r, b j * w j) =
        ∑ j₁ : Fin r, ∑ j₂ : Fin r, a j₂ * (b j₁ * w j₁) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ sum_mul _ _ _
    rw [h1, h2]; simp only [← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by dsimp only [g]; ring
  have hdiff : (∑ j : Fin r, b j) * (∑ j : Fin r, a j * w j) -
      (∑ j : Fin r, a j) * (∑ j : Fin r, b j * w j) =
      ∑ j₁ : Fin r, ∑ j₂ : Fin r, if j₁ < j₂ then
        (a j₁ * b j₂ - a j₂ * b j₁) * (w j₁ - w j₂) else 0 := by
    rw [hexp, sum_pair_split_lt g (fun _ ↦ by dsimp only [g]; ring)]
    refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_
    split_ifs
    · dsimp only [g]; ring
    · rfl
  have hnonneg : 0 ≤ ∑ j₁ : Fin r, ∑ j₂ : Fin r, if j₁ < j₂ then
      (a j₁ * b j₂ - a j₂ * b j₁) * (w j₁ - w j₂) else 0 :=
    sum_nonneg fun j₁ _ ↦ sum_nonneg fun j₂ _ ↦ by
      split_ifs with hj
      · have hle : Fin.castSucc j₁ ≤ Fin.castSucc j₂ := Fin.castSucc_le_castSucc_iff.mpr hj.le
        exact mul_nonneg (sub_nonneg.mpr (hratio hle)) (sub_nonneg.mpr (hs_anti hle))
      · exact le_rfl
  linarith

private lemma kijimaMatrix_zero_last_eq {r : ℕ} (P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :
    kijimaMatrix P 0 (Fin.last r) = P 0 (Fin.last r) := by
  rw [kijimaMatrix_apply, dite_eq_left (@Fin.val_zero (r + 1) _),
    tailMatrix_apply, Finset.sum_eq_single (Fin.last r)]
  · simp
  · intro k _ hk; simp [show ¬ (Fin.last r ≤ k) from fun hle ↦ hk (le_antisymm (Fin.le_last k) hle)]
  · exact fun h ↦ absurd (mem_univ _) h

/-- **Kijima's uniform monotonicity theorem for absorbing chains**:
if `P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ` is row-stochastic with absorbing top state
`Fin.last r` and is uniformly monotone (`P.IsUniformlyMonotone`), then its survival sequence
`absorbingSurvival P` is discrete log-concave (IFR):
`absorbingSurvival P n * absorbingSurvival P (n + 2) ≤ absorbingSurvival P (n + 1) ^ 2`. -/
theorem absorbingSurvival_logConcave_of_isUniformlyMonotone {r : ℕ}
    {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin (r + 1))) (habs : P (Fin.last r) (Fin.last r) = 1)
    (hUM : P.IsUniformlyMonotone) (n : ℕ) :
    absorbingSurvival P n * absorbingSurvival P (n + 2) ≤
      absorbingSurvival P (n + 1) ^ 2 := by
  let H : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := kijimaMatrix P
  have hH_col_sum : ∀ j : Fin (r + 1), ∑ k : Fin (r + 1), H k j = 1 := fun j ↦ by
    have htele : ∀ m : ℕ, (hm : m ≤ r) →
        ∑ k ∈ Finset.univ.filter (fun x : Fin (r + 1) ↦ x.val ≤ m), H k j =
          tailMatrix P ⟨m, by omega⟩ j := by
      intro m; induction m with
      | zero =>
        intro _; have hfilt : Finset.univ.filter (fun x : Fin (r + 1) ↦ x.val ≤ 0) = {0} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, Fin.val_zero, Nat.le_zero]
        rw [hfilt, Finset.sum_singleton]
        dsimp only [H]; rw [kijimaMatrix_apply, dite_eq_left (@Fin.val_zero (r + 1) _)]; rfl
      | succ m ih =>
        intro hm; have hfilt : Finset.univ.filter (fun x : Fin (r + 1) ↦ x.val ≤ m + 1) =
            insert ⟨m + 1, by omega⟩ (Finset.univ.filter (fun x : Fin (r + 1) ↦ x.val ≤ m)) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hfilt, Finset.sum_insert (by simp), ih (by omega)]
        have hHstep : H ⟨m + 1, by omega⟩ j =
            tailMatrix P ⟨m + 1, by omega⟩ j - tailMatrix P ⟨m, by omega⟩ j := by
          dsimp only [H]; rw [kijimaMatrix_apply, dite_eq_right (by dsimp; omega)]; simp
        rw [hHstep]; ring
    rw [← show Finset.univ.filter (fun x : Fin (r + 1) ↦ x.val ≤ r) = Finset.univ by
      ext x; simp [Nat.le_of_lt_succ x.isLt], htele r le_rfl]
    exact tailMatrix_last_row_of_absorbing hP habs j
  let R : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := Hᵀ.submatrix Fin.rev Fin.rev
  have hR_sto : R ∈ rowStochastic ℝ (Fin (r + 1)) := by
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ hUM.kijimaMatrix_nonneg (Fin.rev j) (Fin.rev i), fun i ↦ ?_⟩
    have hsum : ∑ j : Fin (r + 1), R i j = ∑ k : Fin (r + 1), H k (Fin.rev i) :=
      Fintype.sum_equiv Fin.revPerm _ (fun k ↦ H k (Fin.rev i)) fun _ ↦ rfl
    rw [hsum, hH_col_sum]
  have hR_abs : R (Fin.last r) (Fin.last r) = 1 := by
    change kijimaMatrix P (Fin.rev (Fin.last r)) (Fin.rev (Fin.last r)) = 1
    rw [Fin.rev_last, kijimaMatrix_col_zero_of_mem_rowStochastic hP 0]; simp
  have hR_tn2 : R.IsTotallyNonnegOfOrder 2 :=
    (isTotallyNonnegOfOrder_rev_iff 2 Hᵀ).mpr (isUniformlyMonotone_iff.mp hUM).transpose
  have hR_pow : ∀ m : ℕ, R ^ m = ((H ^ m)ᵀ).submatrix Fin.rev Fin.rev := by
    intro m; induction m with
    | zero => ext i j; simp [Matrix.submatrix_apply, Matrix.one_apply]
    | succ m ih =>
      rw [pow_succ, ih, pow_succ', Matrix.transpose_mul]; ext i j
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
      exact Fintype.sum_equiv Fin.revPerm
        (fun k ↦ (H ^ m) (Fin.rev k) (Fin.rev i) * R k j)
        (fun k ↦ (H ^ m) k (Fin.rev i) * H (Fin.rev j) k) fun _ ↦ rfl
  have hsurv_eq : ∀ m : ℕ, absorbingSurvival P m = absorbingSurvival R m := fun m ↦ by
    rw [absorbingSurvival_apply, absorbingSurvival_apply, hR_pow m, Matrix.submatrix_apply,
      Matrix.transpose_apply, Fin.rev_last, Fin.rev_zero, ← kijimaMatrix_pow P m,
      kijimaMatrix_zero_last_eq]
  rw [hsurv_eq n, hsurv_eq (n + 2), hsurv_eq (n + 1)]
  exact absorbingSurvival_logConcave_of_isTotallyNonnegOfOrder_two hR_sto hR_abs hR_tn2 n

/-- Because the absorbing survival sequence `absorbingSurvival P` is nonincreasing, it has no
internal zeros: whenever `i ≤ j ≤ k` and both `absorbingSurvival P i` and `absorbingSurvival P k`
are strictly positive, `absorbingSurvival P j` is strictly positive. -/
theorem absorbingSurvival_noInternalZeros {r : ℕ}
    {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin (r + 1))) (habs : P (Fin.last r) (Fin.last r) = 1) :
    ∀ ⦃i j k : ℕ⦄, i ≤ j → j ≤ k → 0 < absorbingSurvival P i →
      0 < absorbingSurvival P k → 0 < absorbingSurvival P j :=
  fun _ _ _ _ hjk _ hk ↦ lt_of_lt_of_le hk (antitone_absorbingSurvival hP habs hjk)

/-- Canonical-carrier form of `absorbingSurvival_logConcave_of_isTotallyNonnegOfOrder_two`:
if `P` is row-stochastic with absorbing top state `Fin.last r` and totally nonnegative of
order `2`, then `absorbingSurvival P` satisfies `IsLogConcaveSeq`. -/
theorem isLogConcaveSeq_absorbingSurvival_of_isTotallyNonnegOfOrder_two {r : ℕ}
    {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin (r + 1))) (habs : P (Fin.last r) (Fin.last r) = 1)
    (hTN2 : P.IsTotallyNonnegOfOrder 2) :
    IsLogConcaveSeq (absorbingSurvival P) :=
  isLogConcaveSeq_iff_succ.mpr
    (absorbingSurvival_logConcave_of_isTotallyNonnegOfOrder_two hP habs hTN2)

/-- Canonical-carrier form of `absorbingSurvival_logConcave_of_isUniformlyMonotone`:
if `P` is row-stochastic with absorbing top state `Fin.last r` and uniformly monotone, then
`absorbingSurvival P` satisfies `IsLogConcaveSeq`. -/
theorem isLogConcaveSeq_absorbingSurvival_of_isUniformlyMonotone {r : ℕ}
    {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin (r + 1))) (habs : P (Fin.last r) (Fin.last r) = 1)
    (hUM : P.IsUniformlyMonotone) :
    IsLogConcaveSeq (absorbingSurvival P) :=
  isLogConcaveSeq_iff_succ.mpr
    (absorbingSurvival_logConcave_of_isUniformlyMonotone hP habs hUM)

/-- Every finite prefix `Fin m` of `absorbingSurvival P` is log-concave (`IsLogConcaveFin`) when
`P` is row-stochastic, absorbing at `Fin.last r`, and totally nonnegative of order `2`. -/
theorem isLogConcaveFin_absorbingSurvival_of_isTotallyNonnegOfOrder_two {r : ℕ}
    {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin (r + 1))) (habs : P (Fin.last r) (Fin.last r) = 1)
    (hTN2 : P.IsTotallyNonnegOfOrder 2) (m : ℕ) :
    IsLogConcaveFin (fun i : Fin m ↦ absorbingSurvival P i.val) :=
  (isLogConcaveSeq_absorbingSurvival_of_isTotallyNonnegOfOrder_two hP habs hTN2).isLogConcaveFin m

/-- Every finite prefix `Fin m` of `absorbingSurvival P` is log-concave (`IsLogConcaveFin`) when
`P` is row-stochastic, absorbing at `Fin.last r`, and uniformly monotone. -/
theorem isLogConcaveFin_absorbingSurvival_of_isUniformlyMonotone {r : ℕ}
    {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin (r + 1))) (habs : P (Fin.last r) (Fin.last r) = 1)
    (hUM : P.IsUniformlyMonotone) (m : ℕ) :
    IsLogConcaveFin (fun i : Fin m ↦ absorbingSurvival P i.val) :=
  (isLogConcaveSeq_absorbingSurvival_of_isUniformlyMonotone hP habs hUM).isLogConcaveFin m

/-- **Toeplitz total-positivity lift under order-`2` total nonnegativity**: the lower-triangular
Toeplitz matrix of `absorbingSurvival P` is totally nonnegative of order `2` whenever `P` is
row-stochastic, absorbing at `Fin.last r`, and totally nonnegative of order `2`. -/
theorem
  isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_absorbingSurvival_of_isTotallyNonnegOfOrder_two
    {r : ℕ} {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin (r + 1))) (habs : P (Fin.last r) (Fin.last r) = 1)
    (hTN2 : P.IsTotallyNonnegOfOrder 2) :
    (lowerTriangularToeplitz (absorbingSurvival P)).IsTotallyNonnegOfOrder 2 :=
  (isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_iff
    (absorbingSurvival_nonneg hP) (absorbingSurvival_noInternalZeros hP habs)).mpr
    (isLogConcaveSeq_absorbingSurvival_of_isTotallyNonnegOfOrder_two hP habs hTN2)

/-- **Toeplitz total-positivity lift under Kijima uniform monotonicity**: the lower-triangular
Toeplitz matrix of `absorbingSurvival P` is totally nonnegative of order `2` whenever `P` is
row-stochastic, absorbing at `Fin.last r`, and uniformly monotone. -/
theorem
  isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_absorbingSurvival_of_isUniformlyMonotone
    {r : ℕ} {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin (r + 1))) (habs : P (Fin.last r) (Fin.last r) = 1)
    (hUM : P.IsUniformlyMonotone) :
    (lowerTriangularToeplitz (absorbingSurvival P)).IsTotallyNonnegOfOrder 2 :=
  (isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_iff
    (absorbingSurvival_nonneg hP) (absorbingSurvival_noInternalZeros hP habs)).mpr
    (isLogConcaveSeq_absorbingSurvival_of_isUniformlyMonotone hP habs hUM)

end AbsorbingSurvival

/-! ### 4. Concrete positive and sharpness witnesses -/

section Witnesses

/-- Concrete `3 × 3` absorbing birth–death Markov chain on `Fin 3`:
`[[1/2, 1/2, 0], [1/4, 1/2, 1/4], [0, 0, 1]]`.
It satisfies both `IsTotallyNonnegOfOrder 2` and `IsUniformlyMonotone`, so its absorption survival
sequence is discrete log-concave (IFR). -/
noncomputable def finThreeBirthDeath : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(1 / 2 : ℝ), 1 / 2, 0], ![1 / 4, 1 / 2, 1 / 4], ![0, 0, 1]]

/-- Positive witness: `finThreeBirthDeath` is row-stochastic with absorbing top state `Fin.last 2`,
satisfies both `IsTotallyNonnegOfOrder 2` and `IsUniformlyMonotone`, and has a discrete
log-concave survival sequence. -/
theorem finThreeBirthDeath_properties :
    finThreeBirthDeath ∈ rowStochastic ℝ (Fin 3) ∧
      finThreeBirthDeath (Fin.last 2) (Fin.last 2) = 1 ∧
      finThreeBirthDeath.IsTotallyNonnegOfOrder 2 ∧
      finThreeBirthDeath.IsUniformlyMonotone ∧
      ∀ n : ℕ, absorbingSurvival finThreeBirthDeath n *
        absorbingSurvival finThreeBirthDeath (n + 2) ≤
        absorbingSurvival finThreeBirthDeath (n + 1) ^ 2 := by
  have hsto : finThreeBirthDeath ∈ rowStochastic ℝ (Fin 3) :=
    mem_rowStochastic_iff_sum.mpr
      ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [finThreeBirthDeath],
        fun i ↦ by fin_cases i <;> norm_num [finThreeBirthDeath, Fin.sum_univ_three]⟩
  have habs : finThreeBirthDeath (Fin.last 2) (Fin.last 2) = 1 := by norm_num [finThreeBirthDeath]
  have htri : ∀ i j : Fin 3, i.val + 1 < j.val ∨ j.val + 1 < i.val →
      finThreeBirthDeath i j = 0 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [finThreeBirthDeath]
  have htn2 : finThreeBirthDeath.IsTotallyNonnegOfOrder 2 := by
    rw [isTotallyNonnegOfOrder_two_of_tridiagonal
      (fun i j ↦ nonneg_of_mem_rowStochastic hsto) htri]
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> norm_num [finThreeBirthDeath]
  have hum : finThreeBirthDeath.IsUniformlyMonotone := by
    refine isUniformlyMonotone_of_tridiagonal hsto habs htri ?_ ?_
    · intro i hi0 hir; have hi' : i = 1 := by omega
      subst hi'; norm_num [finThreeBirthDeath]
    · intro i hi0 hi; have hi' : i = 1 := by omega
      subst hi'; norm_num [finThreeBirthDeath]
  exact ⟨hsto, habs, htn2, hum,
    absorbingSurvival_logConcave_of_isTotallyNonnegOfOrder_two hsto habs htn2⟩

/-- Positive sequence witness: the survival sequence of `finThreeBirthDeath` satisfies
`IsLogConcaveSeq`. -/
theorem isLogConcaveSeq_absorbingSurvival_finThreeBirthDeath :
    IsLogConcaveSeq (absorbingSurvival finThreeBirthDeath) :=
  isLogConcaveSeq_iff_succ.mpr finThreeBirthDeath_properties.2.2.2.2

/-- Positive Toeplitz witness: the lower-triangular Toeplitz matrix of
`absorbingSurvival finThreeBirthDeath` is totally nonnegative of order `2`. -/
theorem isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_finThreeBirthDeath :
    (lowerTriangularToeplitz (absorbingSurvival finThreeBirthDeath)).IsTotallyNonnegOfOrder 2 :=
  isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_absorbingSurvival_of_isTotallyNonnegOfOrder_two
    finThreeBirthDeath_properties.1 finThreeBirthDeath_properties.2.1
    finThreeBirthDeath_properties.2.2.1

/-- Concrete `3 × 3` absorbing Markov chain on `Fin 3`:
`[[0, 1/2, 1/2], [0, 1, 0], [0, 0, 1]]`.
From state `0`, absorption occurs at step `1` with probability `1/2` and never thereafter, giving
survival sequence `1, 1/2, 1/2, ...`, which violates log-concavity at `n = 0` (`1 * 1/2 > (1/2)^2`)
and hence violates both `IsTotallyNonnegOfOrder 2` and `IsUniformlyMonotone`. -/
noncomputable def finThreeNonLogConcave : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(0 : ℝ), 1 / 2, 1 / 2], ![0, 1, 0], ![0, 0, 1]]

/-- Negative / sharpness witness: `finThreeNonLogConcave` is row-stochastic with absorbing top
state `Fin.last 2`, yet fails `IsTotallyNonnegOfOrder 2`, fails `IsUniformlyMonotone`, and fails
discrete log-concavity at `n = 0`. -/
theorem finThreeNonLogConcave_properties :
    finThreeNonLogConcave ∈ rowStochastic ℝ (Fin 3) ∧
      finThreeNonLogConcave (Fin.last 2) (Fin.last 2) = 1 ∧
      ¬ finThreeNonLogConcave.IsTotallyNonnegOfOrder 2 ∧
      ¬ finThreeNonLogConcave.IsUniformlyMonotone ∧
      ¬ (absorbingSurvival finThreeNonLogConcave 0 *
          absorbingSurvival finThreeNonLogConcave 2 ≤
        absorbingSurvival finThreeNonLogConcave 1 ^ 2) := by
  have hsto : finThreeNonLogConcave ∈ rowStochastic ℝ (Fin 3) :=
    mem_rowStochastic_iff_sum.mpr
      ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [finThreeNonLogConcave],
        fun i ↦ by fin_cases i <;> norm_num [finThreeNonLogConcave, Fin.sum_univ_three]⟩
  have habs : finThreeNonLogConcave (Fin.last 2) (Fin.last 2) = 1 := by
    norm_num [finThreeNonLogConcave]
  have hs0 : absorbingSurvival finThreeNonLogConcave 0 = 1 := by simp
  have hs1 : absorbingSurvival finThreeNonLogConcave 1 = 1 / 2 := by
    norm_num [absorbingSurvival_apply, finThreeNonLogConcave]
  have hs2 : absorbingSurvival finThreeNonLogConcave 2 = 1 / 2 := by
    rw [absorbingSurvival_apply, sq, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num [finThreeNonLogConcave]
  have hnot_lc : ¬ (absorbingSurvival finThreeNonLogConcave 0 *
      absorbingSurvival finThreeNonLogConcave 2 ≤ absorbingSurvival finThreeNonLogConcave 1 ^ 2) :=
    by rw [hs0, hs1, hs2]; norm_num
  exact ⟨hsto, habs,
    fun h ↦ hnot_lc (absorbingSurvival_logConcave_of_isTotallyNonnegOfOrder_two hsto habs h 0),
    fun h ↦ hnot_lc (absorbingSurvival_logConcave_of_isUniformlyMonotone hsto habs h 0), hnot_lc⟩

/-- Negative sequence witness: the survival sequence of `finThreeNonLogConcave` fails
`IsLogConcaveSeq`. -/
theorem not_isLogConcaveSeq_absorbingSurvival_finThreeNonLogConcave :
    ¬ IsLogConcaveSeq (absorbingSurvival finThreeNonLogConcave) :=
  fun h ↦ finThreeNonLogConcave_properties.2.2.2.2 (isLogConcaveSeq_iff_succ.mp h 0)

/-- Sharpness witness: the survival sequence of `finThreeNonLogConcave` is strictly log-convex at
index `1` (`S(1)^2 < S(0) * S(2)`). -/
theorem isStrictLogConvexAt_absorbingSurvival_finThreeNonLogConcave_one :
    IsStrictLogConvexAt (absorbingSurvival finThreeNonLogConcave) 1 :=
  ⟨le_rfl, lt_of_not_ge finThreeNonLogConcave_properties.2.2.2.2⟩

/-- Negative Toeplitz witness: the lower-triangular Toeplitz matrix of
`absorbingSurvival finThreeNonLogConcave` is not totally nonnegative of order `2`. -/
theorem not_isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_finThreeNonLogConcave :
    ¬ (lowerTriangularToeplitz (absorbingSurvival finThreeNonLogConcave)).IsTotallyNonnegOfOrder
      2 :=
  fun h ↦ not_isLogConcaveSeq_absorbingSurvival_finThreeNonLogConcave
    (isLogConcaveSeq_of_isTotallyNonnegOfOrder_two_lowerTriangularToeplitz h)

/-- Order-`2` total nonnegativity enforces order-`1` minor (entrywise) nonnegativity and therefore
rejects `-1 : Matrix (Fin 2) (Fin 2) ℝ`, even though all its `2 × 2` minors are nonnegative. -/
theorem not_isTotallyNonnegOfOrder_two_neg_one :
    ¬ (-1 : Matrix (Fin 2) (Fin 2) ℝ).IsTotallyNonnegOfOrder 2 := fun h ↦ by
  have h00 : (0 : ℝ) ≤ (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := h.entry_nonneg (by decide) 0 0
  norm_num at h00

end Witnesses

end Matrix
