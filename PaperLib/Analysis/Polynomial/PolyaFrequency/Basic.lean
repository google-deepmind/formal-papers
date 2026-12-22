/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Interlacing.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.LinearAlgebra.Matrix.Determinant.Jacobi

/-!
# Pólya Frequency Sequences, Toeplitz Positivity, Aissen–Schoenberg–Whitney, and Hurwitz Stability

This module develops infinite and finite upper-triangular Toeplitz matrices associated with
sequences, Pólya frequency sequences of infinite order (`PaperLib.IsPolyaFreq`,
`PaperLib.IsFinitePolyaFreq`), the complete Aissen–Schoenberg–Whitney (ASW) characterization of
finite Pólya frequency sequences in terms of nonpositive real-rooted generating polynomials
(both directions, proved in Lean with standard Lean axioms), polynomial Hurwitz stability
(`PaperLib.Polynomial.IsHurwitzStable`), and concrete positive and negative witnesses.

## Main definitions

- `PaperLib.Matrix.seqToeplitz`, `PaperLib.Matrix.finSeqToeplitz`: infinite and finite `N × N`
  upper-triangular Toeplitz matrices of a sequence.
- `PaperLib.IsPolyaFreq`, `PaperLib.zeroExtend`, `PaperLib.IsFinitePolyaFreq`: Pólya frequency
  sequences of infinite order and finite zero-extensions.
- `PaperLib.Polynomial.IsHurwitzStable`: polynomial Hurwitz stability (`p ≠ 0` and all complex
  roots have strictly negative real part).

## Main results

- `PaperLib.Matrix.seqToeplitz_zero`, `PaperLib.Matrix.seqToeplitz_smul`,
  `PaperLib.Matrix.finSeqToeplitz_mul_eq`, `PaperLib.Matrix.finSeqToeplitz_coeff_mul`,
  `PaperLib.Matrix.det_submatrix_mul_eq_sum`: Toeplitz multiplicativity and Cauchy–Binet minor
  formula over any commutative ring.
- `PaperLib.IsPolyaFreq.nonneg`, `PaperLib.IsPolyaFreq.logConcave`, `PaperLib.IsPolyaFreq.smul`,
  `PaperLib.IsPolyaFreq.shift`: elementary closure properties of Pólya frequency sequences.
- `PaperLib.Polynomial.IsNonposRealRooted.isPolyaFreq_coeff`,
  `PaperLib.Polynomial.isNonposRealRooted_of_isPolyaFreq_coeff`,
  `PaperLib.Polynomial.isPolyaFreq_coeff_iff_isNonposRealRooted`,
  `PaperLib.isFinitePolyaFreq_iff_isNonposRealRooted`: both directions of the
  Aissen–Schoenberg–Whitney theorem for finite sequences.
- `PaperLib.Polynomial.IsHurwitzStable.ne_zero`,
  `PaperLib.Polynomial.IsHurwitzStable.re_neg_of_aeval_eq_zero`,
  `PaperLib.Polynomial.isHurwitzStable_of_splits_of_roots_neg`,
  `PaperLib.Polynomial.isHurwitzStable_C_mul`, `PaperLib.Polynomial.isHurwitzStable_mul`:
  Hurwitz stability API.

## References

- M. Aissen, I. J. Schoenberg, and A. M. Whitney, *On the generating functions of totally
  positive sequences I*, J. Anal. Math. **2** (1952), 93–103.
- A. Edrei, *On the generating functions of totally positive sequences II*, J. Anal. Math. **2**
  (1952), 104–109.
- A. Pinkus, *Totally Positive Matrices*, Cambridge University Press, 2009.
- Q. I. Rahman and G. Schmeisser, *Analytic Theory of Polynomials*, Oxford University Press, 2002.
* Yanni Pei, Yaling Wang, Yi Wang, *Positivity problem of three-term recurrence sequences*,
  arXiv:2301.02054 (2023) (source licensed under CC BY 4.0).
-/

public section

open _root_.Polynomial Filter Topology

namespace PaperLib

/-! ### 1. Infinite and finite sequence Toeplitz matrices and Cauchy–Binet -/

namespace Matrix

section SeqToeplitz

variable {R : Type*}

/-- The infinite upper-triangular Toeplitz matrix of a sequence `a : ℕ → R`, with `(i, j)`-entry
`a (j - i)` if `i ≤ j` and `0` otherwise. -/
@[expose] def seqToeplitz [Zero R] (a : ℕ → R) : Matrix ℕ ℕ R :=
  fun i j ↦ if i ≤ j then a (j - i) else 0

/-- Definitional unfolding of `PaperLib.Matrix.seqToeplitz`. -/
theorem seqToeplitz_def [Zero R] (a : ℕ → R) :
    seqToeplitz a = fun i j ↦ if i ≤ j then a (j - i) else 0 := rfl

@[simp, grind =]
theorem seqToeplitz_apply [Zero R] (a : ℕ → R) (i j : ℕ) :
    seqToeplitz a i j = if i ≤ j then a (j - i) else 0 := rfl

/-- Upper-triangular entry evaluation of `PaperLib.Matrix.seqToeplitz`. -/
theorem seqToeplitz_apply_of_le [Zero R] (a : ℕ → R) {i j : ℕ} (h : i ≤ j) :
    seqToeplitz a i j = a (j - i) := ite_eq_left h

/-- Strictly lower-triangular entry evaluation of `PaperLib.Matrix.seqToeplitz`. -/
theorem seqToeplitz_apply_of_gt [Zero R] (a : ℕ → R) {i j : ℕ} (h : j < i) :
    seqToeplitz a i j = 0 := ite_eq_right (not_le.mpr h)

/-- The Toeplitz matrix of the zero sequence is the zero matrix. -/
@[simp]
theorem seqToeplitz_zero [Zero R] : seqToeplitz (0 : ℕ → R) = 0 := by
  ext i j; simp [seqToeplitz_apply]

/-- Scalar multiplication commutes with `PaperLib.Matrix.seqToeplitz`. -/
@[simp]
theorem seqToeplitz_smul {S : Type*} [Zero R] [SMulZeroClass S R] (c : S) (a : ℕ → R) :
    seqToeplitz (c • a) = c • seqToeplitz a := by
  ext i j; by_cases h : i ≤ j <;> simp [seqToeplitz_apply, h]

/-- The finite `N × N` upper-triangular Toeplitz matrix of a sequence `a : ℕ → R`, with
`(i, j)`-entry `a (j.val - i.val)` if `i ≤ j` and `0` otherwise. -/
@[expose] def finSeqToeplitz [Zero R] (N : ℕ) (a : ℕ → R) : Matrix (Fin N) (Fin N) R :=
  fun i j ↦ if i ≤ j then a (j.val - i.val) else 0

/-- Definitional unfolding of `PaperLib.Matrix.finSeqToeplitz`. -/
theorem finSeqToeplitz_def [Zero R] (N : ℕ) (a : ℕ → R) :
    finSeqToeplitz N a = fun i j ↦ if i ≤ j then a (j.val - i.val) else 0 := rfl

@[simp, grind =]
theorem finSeqToeplitz_apply [Zero R] (N : ℕ) (a : ℕ → R) (i j : Fin N) :
    finSeqToeplitz N a i j = if i ≤ j then a (j.val - i.val) else 0 := rfl

/-- Multiplicativity of `finSeqToeplitz` on Cauchy convolution of sequences. -/
theorem finSeqToeplitz_mul_eq [Semiring R] (N : ℕ) (a b : ℕ → R) :
    finSeqToeplitz N a * finSeqToeplitz N b =
      finSeqToeplitz N (fun k ↦ ∑ x ∈ Finset.antidiagonal k, a x.1 * b x.2) := by
  ext i j; rw [_root_.Matrix.mul_apply, finSeqToeplitz_apply]
  split_ifs with hij
  · have hsum : ∑ k : Fin N, finSeqToeplitz N a i k * finSeqToeplitz N b k j =
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ i ≤ k ∧ k ≤ j),
          a (k.val - i.val) * b (j.val - k.val) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [finSeqToeplitz_apply]
      by_cases hik : i ≤ k <;> by_cases hkj : k ≤ j <;> simp [hik, hkj]
    rw [hsum]
    refine Finset.sum_bij (fun k _ ↦ (k.val - i.val, j.val - k.val))
      (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hk
      rw [Finset.mem_antidiagonal]; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hk₁ hk₂
      have := congrArg Prod.fst heq; exact Fin.ext (by omega)
    · rw [Finset.mem_antidiagonal] at hx
      refine ⟨⟨i.val + x.1, by omega⟩, ?_, by ext <;> dsimp <;> omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [finSeqToeplitz_apply]
    by_cases hik : i ≤ k
    · simp [hik, show ¬ k ≤ j from fun h ↦ hij (hik.trans h)]
    · simp [hik]

/-- Multiplicativity of `finSeqToeplitz` on polynomial coefficients. -/
theorem finSeqToeplitz_coeff_mul [Semiring R] (N : ℕ) (p q : R[X]) :
    finSeqToeplitz N (p * q).coeff = finSeqToeplitz N p.coeff * finSeqToeplitz N q.coeff := by
  rw [finSeqToeplitz_mul_eq]; ext i j; simp only [finSeqToeplitz_apply, _root_.Polynomial.coeff_mul]

/-- **Cauchy–Binet minor formula** for rectangular matrix products over any commutative ring `R`:
the `(row, col)` minor of `A * B` equals the sum over all order embeddings `e : Fin r ↪o Fin n`
of the products of the `(row, e)` minor of `A` and the `(e, col)` minor of `B`. -/
theorem det_submatrix_mul_eq_sum [CommRing R] {m n p r : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin p) R)
    (row : Fin r → Fin m) (col : Fin r → Fin p) :
    ((A * B).submatrix row col).det =
      ∑ e : Fin r ↪o Fin n, (A.submatrix row e).det * (B.submatrix e col).det := by
  have hsub : (A * B).submatrix row col = A.submatrix row id * B.submatrix id col := by
    ext i j; simp [_root_.Matrix.mul_apply]
  rw [hsub, _root_.Matrix.det_mul_eq_sum_fin_orderEmb]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [_root_.Matrix.submatrix_submatrix]

end SeqToeplitz

end Matrix

/-! ### 2. Pólya frequency sequences of infinite order -/

section PolyaFreq

/-- A real sequence `a : ℕ → ℝ` is a Pólya frequency sequence of infinite order (`PF_∞`) if every
finite minor of its upper-triangular Toeplitz matrix `PaperLib.Matrix.seqToeplitz a` (with strictly
increasing row and column index tuples) is nonnegative. -/
@[expose] def IsPolyaFreq (a : ℕ → ℝ) : Prop :=
  ∀ (r : ℕ) (row col : Fin r → ℕ),
    StrictMono row → StrictMono col → 0 ≤ ((Matrix.seqToeplitz a).submatrix row col).det

/-- Definitional unfolding of `PaperLib.IsPolyaFreq`. -/
theorem isPolyaFreq_def (a : ℕ → ℝ) :
    IsPolyaFreq a =
      (∀ (r : ℕ) (row col : Fin r → ℕ),
        StrictMono row → StrictMono col → 0 ≤ ((Matrix.seqToeplitz a).submatrix row col).det) :=
  rfl

/-- Characterization of `PaperLib.IsPolyaFreq`. -/
@[grind =]
theorem isPolyaFreq_iff (a : ℕ → ℝ) :
    IsPolyaFreq a ↔
      ∀ (r : ℕ) (row col : Fin r → ℕ),
        StrictMono row → StrictMono col → 0 ≤ ((Matrix.seqToeplitz a).submatrix row col).det :=
  Iff.rfl

/-- Every entry of a Pólya frequency sequence is nonnegative. -/
theorem IsPolyaFreq.nonneg {a : ℕ → ℝ} (ha : IsPolyaFreq a) (k : ℕ) : 0 ≤ a k := by
  simpa [_root_.Matrix.det_fin_one, Matrix.seqToeplitz_apply] using
    ha 1 (fun _ ↦ 0) (fun _ ↦ k) (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega)

/-- Every Pólya frequency sequence is log-concave: `a (k - 1) * a (k + 1) ≤ a k ^ 2` for `k ≥ 1`. -/
theorem IsPolyaFreq.logConcave {a : ℕ → ℝ} (ha : IsPolyaFreq a) {k : ℕ} (hk : 1 ≤ k) :
    a (k - 1) * a (k + 1) ≤ a k ^ 2 := by
  have hdet := ha 2 ![0, 1] ![k, k + 1]
    (fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp_all)
  rw [_root_.Matrix.det_fin_two] at hdet
  simp only [_root_.Matrix.submatrix_apply, Matrix.seqToeplitz_apply, _root_.Matrix.cons_val_zero,
    _root_.Matrix.cons_val_one, Nat.zero_le, ite_true, Nat.sub_zero, hk, show 1 ≤ k + 1 by omega,
    Nat.add_sub_cancel] at hdet
  linarith

/-- Scaling a Pólya frequency sequence by a nonnegative real constant preserves `IsPolyaFreq`. -/
theorem IsPolyaFreq.smul {a : ℕ → ℝ} (ha : IsPolyaFreq a) {c : ℝ} (hc : 0 ≤ c) :
    IsPolyaFreq (c • a) := by
  intro r row col hrow hcol
  have hsub : (Matrix.seqToeplitz (c • a)).submatrix row col =
      c • ((Matrix.seqToeplitz a).submatrix row col) := by ext i j; simp [Matrix.seqToeplitz_smul]
  rw [hsub, _root_.Matrix.det_smul, Fintype.card_fin]
  exact mul_nonneg (pow_nonneg hc r) (ha r row col hrow hcol)

/-- Prepending `s` zeros to a Pólya frequency sequence preserves `IsPolyaFreq`. -/
theorem IsPolyaFreq.shift {a : ℕ → ℝ} (ha : IsPolyaFreq a) (s : ℕ) :
    IsPolyaFreq (fun k ↦ if s ≤ k then a (k - s) else 0) := by
  intro r row col hrow hcol
  have hsub : (Matrix.seqToeplitz (fun k ↦ if s ≤ k then a (k - s) else 0)).submatrix row col =
      (Matrix.seqToeplitz a).submatrix (fun i ↦ row i + s) col := by
    ext i j; simp only [_root_.Matrix.submatrix_apply, Matrix.seqToeplitz_apply]
    by_cases h1 : row i + s ≤ col j
    · simp only [h1, show row i ≤ col j by omega, show s ≤ col j - row i by omega, ite_true]
      congr 1; omega
    · by_cases h2 : row i ≤ col j
      · simp [h1, h2, show ¬ s ≤ col j - row i by omega]
      · simp [h1, h2]
  rw [hsub]
  exact ha r _ col (fun _ _ hij ↦ Nat.add_lt_add_right (hrow hij) s) hcol

/-- Extension of a finite tuple `a : Fin (n + 1) → R` to `ℕ → R` by zeros beyond `n`. -/
@[expose] def zeroExtend {R : Type*} [Zero R] {n : ℕ} (a : Fin (n + 1) → R) : ℕ → R :=
  fun k ↦ if h : k ≤ n then a ⟨k, Nat.lt_succ_of_le h⟩ else 0

/-- Definitional unfolding of `PaperLib.zeroExtend`. -/
theorem zeroExtend_def {R : Type*} [Zero R] {n : ℕ} (a : Fin (n + 1) → R) :
    zeroExtend a = fun k ↦ if h : k ≤ n then a ⟨k, Nat.lt_succ_of_le h⟩ else 0 := rfl

@[simp, grind =]
theorem zeroExtend_of_le {R : Type*} [Zero R] {n : ℕ} (a : Fin (n + 1) → R) {k : ℕ} (hk : k ≤ n) :
    zeroExtend a k = a ⟨k, Nat.lt_succ_of_le hk⟩ := dite_eq_left hk

@[simp, grind =]
theorem zeroExtend_of_gt {R : Type*} [Zero R] {n : ℕ} (a : Fin (n + 1) → R) {k : ℕ} (hk : n < k) :
    zeroExtend a k = 0 := dite_eq_right (not_le.mpr hk)

/-- A finite sequence `a : Fin (n + 1) → ℝ` is a finite Pólya frequency sequence if its zero
extension `zeroExtend a` is `IsPolyaFreq`. -/
@[expose] def IsFinitePolyaFreq {n : ℕ} (a : Fin (n + 1) → ℝ) : Prop :=
  IsPolyaFreq (zeroExtend a)

/-- Definitional unfolding of `PaperLib.IsFinitePolyaFreq`. -/
theorem isFinitePolyaFreq_def {n : ℕ} (a : Fin (n + 1) → ℝ) :
    IsFinitePolyaFreq a = IsPolyaFreq (zeroExtend a) := rfl

/-- Characterization of `PaperLib.IsFinitePolyaFreq`. -/
@[simp, grind =]
theorem isFinitePolyaFreq_iff {n : ℕ} (a : Fin (n + 1) → ℝ) :
    IsFinitePolyaFreq a ↔ IsPolyaFreq (zeroExtend a) := Iff.rfl

end PolyaFreq

/-! ### 3. Aissen–Schoenberg–Whitney Theorem: backward direction -/

section ASWBackward

private lemma finSeqToeplitz_submatrix_eq {a : ℕ → ℝ} {r N : ℕ}
    (row : Fin r → Fin N) (col : Fin r → Fin N) :
    (Matrix.finSeqToeplitz N a).submatrix row col =
      (Matrix.seqToeplitz a).submatrix (fun i ↦ (row i).val) (fun j ↦ (col j).val) := by
  ext i j
  by_cases h : row i ≤ col j
  · simp [Matrix.finSeqToeplitz_apply, Matrix.seqToeplitz_apply, h, Fin.le_def.mp h]
  · simp [Matrix.finSeqToeplitz_apply, Matrix.seqToeplitz_apply, h,
      show ¬ (row i).val ≤ (col j).val from fun h' ↦ h (Fin.le_def.mpr h')]

private lemma isPolyaFreq_coeff_mul {p q : ℝ[X]}
    (hp : IsPolyaFreq p.coeff) (hq : IsPolyaFreq q.coeff) :
    IsPolyaFreq (p * q).coeff := by
  intro r row col hrow hcol
  let N : ℕ := max (Finset.univ.sup row) (Finset.univ.sup col) + 1
  let rowF : Fin r → Fin N := fun i ↦ ⟨row i, lt_of_le_of_lt
    ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_left _ _)) (Nat.lt_succ_self _)⟩
  let colF : Fin r → Fin N := fun j ↦ ⟨col j, lt_of_le_of_lt
    ((Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _)) (Nat.lt_succ_self _)⟩
  rw [show (Matrix.seqToeplitz (p * q).coeff).submatrix row col =
        (Matrix.finSeqToeplitz N (p * q).coeff).submatrix rowF colF from
      (finSeqToeplitz_submatrix_eq rowF colF).symm,
    Matrix.finSeqToeplitz_coeff_mul, Matrix.det_submatrix_mul_eq_sum]
  refine Finset.sum_nonneg fun e _ ↦ mul_nonneg ?_ ?_
  · rw [finSeqToeplitz_submatrix_eq]
    exact hp r row _ hrow (fun _ _ hij ↦ Fin.lt_def.mp (e.strictMono hij))
  · rw [finSeqToeplitz_submatrix_eq]
    exact hq r _ col (fun _ _ hij ↦ Fin.lt_def.mp (e.strictMono hij)) hcol

private lemma isPolyaFreq_coeff_C {c : ℝ} (hc : 0 ≤ c) : IsPolyaFreq (C c).coeff := by
  have h1 : IsPolyaFreq (1 : ℝ[X]).coeff := by
    intro r row col hrow hcol
    by_cases hrc : row = col
    · subst hrc
      have hmat : (Matrix.seqToeplitz (1 : ℝ[X]).coeff).submatrix row row = 1 := by
        ext i j; simp only [Matrix.submatrix_apply, Matrix.seqToeplitz_apply, Polynomial.coeff_one,
          Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simp
        · by_cases hle : row i ≤ row j
          · have : row i < row j := lt_of_le_of_ne hle (fun h ↦ hij (hrow.injective h))
            simp [hle, hij, show row j - row i ≠ 0 by omega]
          · simp [hle, hij]
      rw [hmat, Matrix.det_one]; exact zero_le_one
    · have hex : ∃ i : Fin r, (∀ j, row i ≠ col j) ∨ (∀ j, row j ≠ col i) := by
        by_contra hall; push Not at hall
        refine hrc (hrow.eq_of_range_eq hcol ?_)
        ext x; constructor
        · rintro ⟨i, rfl⟩; obtain ⟨j, hj⟩ := (hall i).1; exact ⟨j, hj.symm⟩
        · rintro ⟨i, rfl⟩; obtain ⟨j, hj⟩ := (hall i).2; exact ⟨j, hj⟩
      rcases hex with ⟨i, hi | hi⟩
      · rw [Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by
          simp only [Matrix.submatrix_apply, Matrix.seqToeplitz_apply, Polynomial.coeff_one]
          split_ifs <;> [exact absurd (by omega) (hi j); rfl; rfl]]
      · rw [Matrix.det_eq_zero_of_column_eq_zero i fun j ↦ by
          simp only [Matrix.submatrix_apply, Matrix.seqToeplitz_apply, Polynomial.coeff_one]
          split_ifs <;> [exact absurd (by omega) (hi j); rfl; rfl]]
  rw [show (C c : ℝ[X]).coeff = c • (1 : ℝ[X]).coeff by ext k; simp [coeff_C, coeff_one]]
  exact h1.smul hc

private lemma isPolyaFreq_coeff_X_add_C {c : ℝ} (hc : 0 ≤ c) :
    IsPolyaFreq (X + C c : ℝ[X]).coeff := by
  intro r
  induction r with
  | zero => intro _ _ _ _; simp [Matrix.det_fin_zero]
  | succ r ih =>
    intro row col hrow hcol
    set M := (Matrix.seqToeplitz (X + C c : ℝ[X]).coeff).submatrix row col
    have hM0 : ∀ j : Fin (r + 1),
        M 0 j = if row 0 = col j then c else if col j = row 0 + 1 then 1 else 0 := by
      intro j; simp only [M, Matrix.submatrix_apply, Matrix.seqToeplitz_apply]
      have hcf : ∀ k : ℕ, (X + C c : ℝ[X]).coeff k =
          if k = 0 then c else if k = 1 then 1 else 0 := fun k ↦ by
        rcases k with _ | _ | k <;> simp [coeff_X]
      rw [hcf]; by_cases h0 : row 0 = col j
      · simp [h0]
      · by_cases h1 : col j = row 0 + 1
        · simp [h1]
        · by_cases hle : row 0 ≤ col j
          · simp [h0, h1, hle, show col j - row 0 ≠ 0 by omega, show col j - row 0 ≠ 1 by omega]
          · simp [h0, h1, hle]
    by_cases hgt : col 0 > row 0 + 1
    · rw [Matrix.det_eq_zero_of_row_eq_zero 0 fun j ↦ by
        have := hcol.monotone (Fin.zero_le j); rw [hM0 j]
        simp [show row 0 ≠ col j by omega, show col j ≠ row 0 + 1 by omega]]
    · by_cases hlt : col 0 < row 0
      · rw [Matrix.det_eq_zero_of_column_eq_zero 0 fun i ↦ by
          have := hrow.monotone (Fin.zero_le i)
          simp [M, Matrix.seqToeplitz_apply, show ¬ row i ≤ col 0 by omega]]
      · rw [Matrix.det_succ_row_zero]
        have hsub0 : M.submatrix Fin.succ (0 : Fin (r + 1)).succAbove =
            (Matrix.seqToeplitz (X + C c : ℝ[X]).coeff).submatrix
              (row ∘ Fin.succ) (col ∘ Fin.succ) := by ext i j; simp [M]
        have hih : 0 ≤ (M.submatrix Fin.succ (0 : Fin (r + 1)).succAbove).det := by
          rw [hsub0]
          exact ih _ _ (hrow.comp (fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h))
            (hcol.comp (fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h))
        rcases (show col 0 = row 0 ∨ col 0 = row 0 + 1 by omega) with heq0 | heq1
        · rcases r with _ | r'
          · simp [M, heq0, hc]
          · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
            have htail : ∑ x : Fin r', (-1 : ℝ) ^ (x.succ.succ : ℕ) * M 0 x.succ.succ *
                (M.submatrix Fin.succ x.succ.succ.succAbove).det = 0 :=
              Finset.sum_eq_zero fun x _ ↦ by
                have h1 : col 0 < col ⟨1, by omega⟩ := hcol (Fin.lt_def.mpr (by simp))
                have h2 : col ⟨1, by omega⟩ < col x.succ.succ := hcol (Fin.lt_def.mpr (by simp))
                rw [hM0 x.succ.succ, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
            have hcol0 : ∀ i : Fin (r' + 1),
                (M.submatrix Fin.succ (Fin.succ (0 : Fin (r' + 1))).succAbove) i 0 = 0 := fun i ↦ by
              have := hrow (Fin.succ_pos i)
              simp [M, Matrix.seqToeplitz_apply, show ¬ row i.succ ≤ col 0 by omega]
            rw [htail, add_zero, Matrix.det_eq_zero_of_column_eq_zero 0 hcol0, mul_zero, add_zero,
              hM0 0, ite_eq_left heq0.symm]
            simpa using mul_nonneg hc hih
        · rw [Finset.sum_eq_single 0]
          · rw [hM0 0, ite_eq_right (by omega), ite_eq_left heq1]; simpa using hih
          · intro j _ hj
            have := hcol (Fin.pos_of_ne_zero hj)
            rw [hM0 j, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
          · intro h0; exact absurd (Finset.mem_univ 0) h0

private lemma isPolyaFreq_coeff_prod_linear (s : Multiset ℝ) (hs : ∀ r ∈ s, r ≤ 0) :
    IsPolyaFreq (s.map fun r ↦ (X - C r : ℝ[X])).prod.coeff := by
  induction s using Multiset.induction_on with
  | empty => simpa using isPolyaFreq_coeff_C zero_le_one
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    refine isPolyaFreq_coeff_mul ?_ (ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr))
    rw [show (X - C a : ℝ[X]) = X + C (-a) by simp [sub_eq_add_neg]]
    exact isPolyaFreq_coeff_X_add_C (neg_nonneg.mpr (hs a (Multiset.mem_cons_self a s)))

/-- **Aissen–Schoenberg–Whitney Theorem (backward direction)**: if `p : ℝ[X]` is nonpositive
real-rooted, then its coefficient sequence `p.coeff` is a Pólya frequency sequence of infinite
order. -/
theorem Polynomial.IsNonposRealRooted.isPolyaFreq_coeff {p : ℝ[X]}
    (hp : p.IsNonposRealRooted) : IsPolyaFreq p.coeff := by
  rw [hp.splits.eq_prod_roots]
  exact isPolyaFreq_coeff_mul (isPolyaFreq_coeff_C hp.leadingCoeff_pos.le)
    (isPolyaFreq_coeff_prod_linear p.roots fun _ hr ↦ hp.root_le_zero hr)

end ASWBackward

/-! ### 4. Aissen–Schoenberg–Whitney Theorem: forward direction -/

section ASWForward

/-- Recursive power-series inverse sequence of `p(-X)` for a real polynomial `p`:
`d 0 = (p.coeff 0)⁻¹` and
`d (k + 1) = -(p.coeff 0)⁻¹ * ∑_{j=1}^{k+1} (-1)^j p.coeff j * d (k + 1 - j)`. -/
private noncomputable def invNegCoeffSeq (p : ℝ[X]) : ℕ → ℝ
  | 0 => (p.coeff 0)⁻¹
  | k + 1 =>
    -(p.coeff 0)⁻¹ *
      ∑ j : Fin (k + 1), (-1 : ℝ) ^ (j.val + 1) * p.coeff (j.val + 1) * invNegCoeffSeq p (k - j.val)

private lemma invNegCoeffSeq_zero (p : ℝ[X]) : invNegCoeffSeq p 0 = (p.coeff 0)⁻¹ := by
  simp [invNegCoeffSeq]

private lemma invNegCoeffSeq_conv (p : ℝ[X]) (hp0 : p.coeff 0 ≠ 0) (n : ℕ) :
    ∑ x ∈ Finset.antidiagonal n,
        ((-1 : ℝ) ^ x.1 * p.coeff x.1) * invNegCoeffSeq p x.2 =
      if n = 0 then 1 else 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ ((-1 : ℝ) ^ i * p.coeff i) * invNegCoeffSeq p j)]
  cases n with
  | zero => simp [invNegCoeffSeq_zero, mul_inv_cancel₀ hp0]
  | succ k =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ite_false]
    have hsum : ∑ i ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (i + 1) * p.coeff (i + 1) * invNegCoeffSeq p (k + 1 - (i + 1)) =
        ∑ j : Fin (k + 1),
          (-1 : ℝ) ^ (j.val + 1) * p.coeff (j.val + 1) * invNegCoeffSeq p (k - j.val) := by
      simp_rw [Nat.add_sub_add_right]
      exact (Fin.sum_univ_eq_sum_range
        (fun i ↦ (-1 : ℝ) ^ (i + 1) * p.coeff (i + 1) * invNegCoeffSeq p (k - i)) (k + 1)).symm
    rw [hsum, invNegCoeffSeq]
    field_simp [hp0]; ring

private lemma signDiag_sq (M : ℕ) :
    let D : Matrix (Fin M) (Fin M) ℝ := Matrix.diagonal (fun i : Fin M ↦ (-1 : ℝ) ^ i.val)
    D * D = 1 := by
  intro D; ext i j; simp only [D, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp only [Matrix.diagonal_apply_eq, ite_true]
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  · simp [h]

private lemma signDiag_conj_finSeqToeplitz (M : ℕ) (a : ℕ → ℝ) :
    let D : Matrix (Fin M) (Fin M) ℝ := Matrix.diagonal (fun i : Fin M ↦ (-1 : ℝ) ^ i.val)
    D * Matrix.finSeqToeplitz M a * D = Matrix.finSeqToeplitz M (fun k ↦ (-1 : ℝ) ^ k * a k) := by
  intro D; ext i j
  simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.finSeqToeplitz_apply]
  by_cases h : i ≤ j
  · simp only [h, ite_true]
    have hij : i.val + (j.val - i.val) = j.val := Nat.add_sub_of_le (Fin.le_def.mp h)
    have hpow : (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ j.val = (-1 : ℝ) ^ (j.val - i.val) := by
      rw [← hij, pow_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-1 : ℝ) ^ i.val * a (j.val - i.val) * (-1 : ℝ) ^ j.val
        = ((-1 : ℝ) ^ i.val * (-1 : ℝ) ^ j.val) * a (j.val - i.val) := by ring
      _ = (-1 : ℝ) ^ (j.val - i.val) * a (j.val - i.val) := by rw [hpow]
  · simp [h]

private lemma finSeqToeplitz_invNegCoeffSeq_mul (M : ℕ) (p : ℝ[X]) (hp0 : p.coeff 0 ≠ 0) :
    let D : Matrix (Fin M) (Fin M) ℝ := Matrix.diagonal (fun i : Fin M ↦ (-1 : ℝ) ^ i.val)
    (D * Matrix.finSeqToeplitz M p.coeff * D) * Matrix.finSeqToeplitz M (invNegCoeffSeq p) = 1 := by
  intro D
  rw [signDiag_conj_finSeqToeplitz, Matrix.finSeqToeplitz_mul_eq]
  ext i j; simp only [Matrix.finSeqToeplitz_apply, invNegCoeffSeq_conv p hp0, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · by_cases hle : i ≤ j
    · have hlt : i.val < j.val := lt_of_le_of_ne (Fin.le_def.mp hle) (Fin.val_ne_of_ne h)
      simp [hle, h, show j.val - i.val ≠ 0 by omega]
    · simp [hle, h]

private lemma det_finSeqToeplitz (M : ℕ) (a : ℕ → ℝ) :
    (Matrix.finSeqToeplitz M a).det = a 0 ^ M := by
  have htri : (Matrix.finSeqToeplitz M a).BlockTriangular id :=
    fun _ _ h ↦ ite_eq_right (not_le.mpr h)
  rw [Matrix.det_of_isUpperTriangular htri]; simp [Matrix.finSeqToeplitz_apply]

/-- A real sequence `d` satisfies `InitialRowsTNN d` if every `k × k` minor of `seqToeplitz d`
with rows `0, …, k - 1` and strictly increasing columns has nonnegative determinant. -/
private def InitialRowsTNN (d : ℕ → ℝ) : Prop :=
  ∀ (k : ℕ) (col : Fin k → ℕ), StrictMono col →
    0 ≤ ((Matrix.seqToeplitz d).submatrix Fin.val col).det

private lemma orderEmbOfFin_compl_eq {M k : ℕ} {f : Fin (k + 1) → Fin M} (hf : StrictMono f)
    (hcard : (Finset.univ.image f)ᶜ.card = M - (k + 1)) (hlen : M - (M - (k + 1)) = k + 1) :
    ((Finset.univ.image f)ᶜᶜ.orderEmbOfFin (k := M - (M - (k + 1)))
      (by rw [Finset.card_compl, Fintype.card_fin, hcard]) : Fin (M - (M - (k + 1))) → Fin M) =
    f ∘ finCongr hlen := by
  let g : Fin (M - (M - (k + 1))) ↪o Fin M :=
    OrderEmbedding.ofStrictMono (f ∘ finCongr hlen)
      (fun a b hab ↦ hf (Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hab)))
  have huniq : (Finset.univ.image f)ᶜᶜ.orderEmbOfFin
      (by rw [Finset.card_compl, Fintype.card_fin, hcard]) = g :=
    (Finset.orderEmbOfFin_unique' (h := by rw [Finset.card_compl, Fintype.card_fin, hcard])
      (f := g) fun _ ↦ by
        rw [compl_compl]; exact Finset.mem_image_of_mem f (Finset.mem_univ _)).symm
  ext x; exact congrArg (fun e : Fin (M - (M - (k + 1))) ↪o Fin M ↦ (e x).val) huniq

private lemma initialRowsTNN_invNegCoeffSeq {p : ℝ[X]} (hp0 : 0 < p.coeff 0)
    (hpf : IsPolyaFreq p.coeff) : InitialRowsTNN (invNegCoeffSeq p) := by
  intro k col hcol
  rcases k with _ | k
  · simp [Matrix.det_fin_zero]
  set M : ℕ := col (Fin.last k) + 1
  have hcol_lt : ∀ j : Fin (k + 1), col j < M := fun j ↦
    lt_of_le_of_lt (hcol.monotone (Fin.le_last j)) (Nat.lt_succ_self _)
  have hkM : k + 1 ≤ M := by
    have hge : ∀ i : Fin (k + 1), i.val ≤ col i := fun i ↦ by
      induction i using Fin.inductionOn with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have hlt : col i.castSucc < col i.succ := hcol (Fin.castSucc_lt_succ (i := i))
        simp only [Fin.val_castSucc] at ih
        simp only [Fin.val_succ]; omega
    have := hge (Fin.last k); simp only [Fin.val_last] at this; omega
  set A : Matrix (Fin M) (Fin M) ℝ := Matrix.finSeqToeplitz M p.coeff
  set D : Matrix (Fin M) (Fin M) ℝ := Matrix.diagonal (fun i : Fin M ↦ (-1 : ℝ) ^ i.val)
  set B : Matrix (Fin M) (Fin M) ℝ := Matrix.finSeqToeplitz M (invNegCoeffSeq p)
  have hdetA : 0 < A.det := by rw [det_finSeqToeplitz]; exact pow_pos hp0 M
  have hDsq : D * D = 1 := signDiag_sq M
  have hBA : A * (D * B * D) = 1 := by
    calc A * (D * B * D)
        = D * ((D * A * D) * B) * D := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc D D, hDsq, Matrix.one_mul]
      _ = D * 1 * D := by rw [finSeqToeplitz_invNegCoeffSeq_mul M p hp0.ne']
      _ = 1 := by rw [Matrix.mul_one, hDsq]
  have hDBD_eq : D * B * D = A.det⁻¹ • A.adjugate := by
    calc D * B * D = ((A.det⁻¹ • A.adjugate) * A) * (D * B * D) := by
          rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdetA.ne',
            one_smul, Matrix.one_mul]
      _ = A.det⁻¹ • A.adjugate := by rw [Matrix.mul_assoc, hBA, Matrix.mul_one]
  let colF : Fin (k + 1) → Fin M := fun j ↦ ⟨col j, hcol_lt j⟩
  let rowF : Fin (k + 1) → Fin M := fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hkM⟩
  have hcolF : StrictMono colF := fun _ _ hab ↦ Fin.lt_def.mpr (hcol hab)
  have hrowF : StrictMono rowF := fun _ _ hab ↦ Fin.lt_def.mpr (Fin.lt_def.mp hab)
  let I : Finset (Fin M) := (Finset.univ.image colF)ᶜ
  let J : Finset (Fin M) := (Finset.univ.image rowF)ᶜ
  have hI_card : I.card = M - (k + 1) := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injective _ hcolF.injective,
      Finset.card_univ, Fintype.card_fin]
  have hJ_card : J.card = M - (k + 1) := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injective _ hrowF.injective,
      Finset.card_univ, Fintype.card_fin]
  have hlen : M - (M - (k + 1)) = k + 1 := by omega
  have hjac := Matrix.det_mul_det_submatrix_adjugate A hI_card hJ_card
  rw [orderEmbOfFin_compl_eq hrowF hJ_card hlen, orderEmbOfFin_compl_eq hcolF hI_card hlen,
    ← Matrix.submatrix_submatrix,
    Matrix.det_submatrix_equiv_self (finCongr hlen) (A.adjugate.submatrix rowF colF), hlen] at hjac
  rw [show (Matrix.seqToeplitz (invNegCoeffSeq p)).submatrix Fin.val col = B.submatrix rowF colF
    from (finSeqToeplitz_submatrix_eq rowF colF).symm]
  have hdet_DBD : ((D * B * D).submatrix rowF colF).det =
      (-1 : ℝ) ^ (∑ i : Fin (k + 1), (rowF i).val + ∑ j : Fin (k + 1), (colF j).val) *
        (B.submatrix rowF colF).det := by
    have hsub : (D * B * D).submatrix rowF colF =
        Matrix.diagonal (fun i ↦ (-1 : ℝ) ^ (rowF i).val) * B.submatrix rowF colF *
          Matrix.diagonal (fun j ↦ (-1 : ℝ) ^ (colF j).val) := by
      ext i j; simp [D, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, pow_add]; ring
  have hDBD_adj : ((D * B * D).submatrix rowF colF).det =
      A.det⁻¹ ^ (k + 1) * (A.adjugate.submatrix rowF colF).det := by
    rw [show (D * B * D).submatrix rowF colF = A.det⁻¹ • (A.adjugate.submatrix rowF colF) by
      rw [hDBD_eq]; ext i j; simp, Matrix.det_smul, Fintype.card_fin]
  have hsign : (-1 : ℝ) ^ (∑ i ∈ I, (i : ℕ) + ∑ j ∈ J, (j : ℕ)) *
      (-1 : ℝ) ^ (∑ i : Fin (k + 1), (rowF i).val + ∑ j : Fin (k + 1), (colF j).val) = 1 := by
    have hsum_I : ∑ i ∈ I, (i : ℕ) + ∑ j : Fin (k + 1), (colF j).val = ∑ x : Fin M, (x : ℕ) := by
      rw [← Finset.sum_image (fun _ _ _ _ h ↦ hcolF.injective h),
        ← Finset.sum_union disjoint_compl_left, Finset.union_comm, Finset.union_compl]
    have hsum_J : ∑ j ∈ J, (j : ℕ) + ∑ i : Fin (k + 1), (rowF i).val = ∑ x : Fin M, (x : ℕ) := by
      rw [← Finset.sum_image (fun _ _ _ _ h ↦ hrowF.injective h),
        ← Finset.sum_union disjoint_compl_left, Finset.union_comm, Finset.union_compl]
    rw [← pow_add, show ∑ i ∈ I, (i : ℕ) + ∑ j ∈ J, (j : ℕ) +
        (∑ i : Fin (k + 1), (rowF i).val + ∑ j : Fin (k + 1), (colF j).val) =
        2 * ∑ x : Fin M, (x : ℕ) by omega, pow_mul, neg_one_sq, one_pow]
  have hminorA : 0 ≤ (A.submatrix (I.orderEmbOfFin hI_card) (J.orderEmbOfFin hJ_card)).det := by
    rw [finSeqToeplitz_submatrix_eq]
    exact hpf _ _ _
      (fun _ _ h ↦ Fin.lt_def.mp ((I.orderEmbOfFin hI_card).strictMono h))
      (fun _ _ h ↦ Fin.lt_def.mp ((J.orderEmbOfFin hJ_card).strictMono h))
  have hsign_sq :
      (-1 : ℝ) ^ (∑ i : Fin (k + 1), (rowF i).val + ∑ j : Fin (k + 1), (colF j).val) *
      (-1 : ℝ) ^ (∑ i : Fin (k + 1), (rowF i).val + ∑ j : Fin (k + 1), (colF j).val) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hBdet : A.det * (B.submatrix rowF colF).det =
      (A.submatrix (I.orderEmbOfFin hI_card) (J.orderEmbOfFin hJ_card)).det := by
    set s := (-1 : ℝ) ^ (∑ i : Fin (k + 1), (rowF i).val + ∑ j : Fin (k + 1), (colF j).val)
    have hstep : (B.submatrix rowF colF).det =
        s * (A.det⁻¹ ^ (k + 1) * (A.adjugate.submatrix rowF colF).det) := by
      rw [← hDBD_adj, hdet_DBD, ← mul_assoc, hsign_sq, one_mul]
    calc A.det * (B.submatrix rowF colF).det
        = s * A.det⁻¹ ^ (k + 1) * (A.det * (A.adjugate.submatrix rowF colF).det) := by
          rw [hstep]; ring
      _ = ((-1 : ℝ) ^ (∑ i ∈ I, (i : ℕ) + ∑ j ∈ J, (j : ℕ)) * s) *
            ((A.det⁻¹ * A.det) ^ (k + 1)) *
            (A.submatrix (I.orderEmbOfFin hI_card) (J.orderEmbOfFin hJ_card)).det := by
          rw [hjac, mul_pow]; ring
      _ = (A.submatrix (I.orderEmbOfFin hI_card) (J.orderEmbOfFin hJ_card)).det := by
          rw [hsign, inv_mul_cancel₀ hdetA.ne', one_pow, one_mul, one_mul]
  exact nonneg_of_mul_nonneg_right (hBdet.symm ▸ hminorA) hdetA

private lemma initialRowsTNN_nonneg {d : ℕ → ℝ} (hd : InitialRowsTNN d) (k : ℕ) : 0 ≤ d k := by
  simpa [Matrix.det_fin_one, Matrix.seqToeplitz_apply] using hd 1 (fun _ ↦ k) (fun _ _ _ ↦ by omega)

private lemma initialRowsTNN_logConcave {d : ℕ → ℝ} (hd : InitialRowsTNN d) {k : ℕ} (hk : 1 ≤ k) :
    d (k - 1) * d (k + 1) ≤ d k ^ 2 := by
  have hdet := hd 2 ![k, k + 1] (fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp_all)
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.submatrix_apply, Matrix.seqToeplitz_apply, Fin.val_zero, Fin.val_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.zero_le, ite_true, Nat.sub_zero, hk,
    show 1 ≤ k + 1 by omega, Nat.add_sub_cancel] at hdet
  linarith

private lemma invNegCoeffSeq_pos_of_initialRowsTNN {p : ℝ[X]} (hp0 : 0 < p.coeff 0)
    (hdeg : 1 ≤ p.natDegree) (hd : InitialRowsTNN (invNegCoeffSeq p)) :
    ∀ m : ℕ, 0 < invNegCoeffSeq p m := by
  set d := invNegCoeffSeq p
  have hd0 : 0 < d 0 := by
    change 0 < invNegCoeffSeq p 0; rw [invNegCoeffSeq_zero]; exact inv_pos.mpr hp0
  have hd_nn : ∀ m, 0 ≤ d m := initialRowsTNN_nonneg hd
  have hnot_ev_zero : ∀ N : ℕ, ∃ m ≥ N, 0 < d m := by
    intro N; by_contra hall; push Not at hall
    have hzero : ∀ m ≥ N, d m = 0 := fun m hm ↦ le_antisymm (hall m hm) (hd_nn m)
    let q : ℝ[X] := ∑ k ∈ Finset.range N, C ((-1 : ℝ) ^ k * d k) * X ^ k
    have hq_coeff : ∀ k : ℕ, q.coeff k = (-1 : ℝ) ^ k * d k := fun k ↦ by
      simp only [q, Polynomial.finsetSum_coeff, coeff_C_mul, coeff_X_pow]
      by_cases hk : k < N
      · rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hbk; simp [hbk.symm]
        · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
      · rw [hzero k (not_lt.mp hk), mul_zero]
        exact Finset.sum_eq_zero fun b hb ↦ by
          have hbk : k ≠ b := ne_of_gt (lt_of_lt_of_le (Finset.mem_range.mp hb) (not_lt.mp hk))
          simp [hbk]
    have hpq : p * q = 1 := by
      ext n; rw [coeff_mul, coeff_one]
      have hterm : ∑ x ∈ Finset.antidiagonal n, p.coeff x.1 * q.coeff x.2 =
          (-1 : ℝ) ^ n * ∑ x ∈ Finset.antidiagonal n, ((-1 : ℝ) ^ x.1 * p.coeff x.1) * d x.2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.mem_antidiagonal] at hx; rw [hq_coeff x.2, ← hx, pow_add]
        have hsq : (-1 : ℝ) ^ x.1 * (-1 : ℝ) ^ x.1 = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        linear_combination (p.coeff x.1 * ((-1 : ℝ) ^ x.2 * d x.2)) * (-hsq)
      rw [hterm, invNegCoeffSeq_conv p hp0.ne' n]; split_ifs with hn <;> simp [hn]
    have hq0 : q ≠ 0 := fun h ↦ by simp [h] at hpq
    have hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hpq
    have hdeg_mul := Polynomial.natDegree_mul hp_ne hq0
    rw [hpq, natDegree_one] at hdeg_mul; omega
  intro m; by_contra hle
  have hm0 : d m = 0 := le_antisymm (not_lt.mp hle) (hd_nn m)
  obtain ⟨k, hk, hkpos⟩ := hnot_ev_zero m
  have hkm : m < k := lt_of_le_of_ne hk (fun h ↦ by linarith [h ▸ hm0])
  have hdown : ∀ j ≤ m, d j = 0 := by
    intro j hj
    induction t : m - j generalizing j with
    | zero => exact (show j = m by omega) ▸ hm0
    | succ t ih =>
      have hdj1 : d (j + 1) = 0 := ih (j + 1) (by omega) (by omega)
      have hdet := hd 2 ![j + 1, k] (fun a b _ ↦ by fin_cases a <;> fin_cases b <;> simp_all; omega)
      rw [Matrix.det_fin_two] at hdet
      simp only [Matrix.submatrix_apply, Matrix.seqToeplitz_apply, Fin.val_zero, Fin.val_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Nat.zero_le, ite_true, Nat.sub_zero,
        show 1 ≤ j + 1 by omega, show 1 ≤ k by omega, Nat.add_sub_cancel, hdj1, zero_mul,
        zero_sub] at hdet
      exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hkpos) (hd_nn j)
  linarith [hdown 0 (Nat.zero_le m)]

private lemma cauchy_eval_invNegCoeffSeq {p : ℝ[X]} (hp0 : p.coeff 0 ≠ 0) (z : ℂ)
    (hsum : Summable (fun k ↦ (invNegCoeffSeq p k : ℂ) * z ^ k)) :
    aeval (-z) p * (∑' k : ℕ, (invNegCoeffSeq p k : ℂ) * z ^ k) = 1 := by
  set d := invNegCoeffSeq p
  have hpa : aeval (-z) p =
      ∑ i ∈ Finset.range (p.natDegree + 1), ((-1 : ℂ) ^ i * (p.coeff i : ℂ)) * z ^ i := by
    rw [Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, Complex.coe_algebraMap, neg_pow]; ring
  rw [hpa, Finset.sum_mul]
  have hterm_sum : ∀ i ∈ Finset.range (p.natDegree + 1),
      HasSum (fun k : ℕ ↦
        if i ≤ k then ((-1 : ℂ) ^ i * (p.coeff i : ℂ)) * (d (k - i) : ℂ) * z ^ k else 0)
        (((-1 : ℂ) ^ i * (p.coeff i : ℂ)) * z ^ i * (∑' k : ℕ, (d k : ℂ) * z ^ k)) := by
    intro i _
    have h1 := hsum.hasSum.mul_left (((-1 : ℂ) ^ i * (p.coeff i : ℂ)) * z ^ i)
    have hshift : HasSum (fun k : ℕ ↦
          if i ≤ k then ((-1 : ℂ) ^ i * (p.coeff i : ℂ)) * z ^ i *
            ((d (k - i) : ℂ) * z ^ (k - i)) else 0)
        (((-1 : ℂ) ^ i * (p.coeff i : ℂ)) * z ^ i * (∑' k : ℕ, (d k : ℂ) * z ^ k)) := by
      rw [← hasSum_nat_add_iff' i]
      have h0 : ∑ j ∈ Finset.range i,
          (if i ≤ j then ((-1 : ℂ) ^ i * (p.coeff i : ℂ)) * z ^ i *
            ((d (j - i) : ℂ) * z ^ (j - i)) else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ ite_eq_right (not_le.mpr (Finset.mem_range.mp hj))
      rw [h0, sub_zero]
      simpa [Nat.add_sub_cancel_left] using h1
    refine hshift.congr_fun fun k ↦ ?_
    split_ifs with hik
    · have hpow : z ^ i * z ^ (k - i) = z ^ k := by rw [← pow_add, Nat.add_sub_of_le hik]
      calc ((-1 : ℂ) ^ i * ↑(p.coeff i)) * ↑(d (k - i)) * z ^ k
          = ((-1 : ℂ) ^ i * ↑(p.coeff i)) * ↑(d (k - i)) * (z ^ i * z ^ (k - i)) := by rw [hpow]
        _ = ((-1 : ℂ) ^ i * ↑(p.coeff i)) * z ^ i * (↑(d (k - i)) * z ^ (k - i)) := by ring
    · rfl
  have hpoint : ∀ k : ℕ,
      (∑ i ∈ Finset.range (p.natDegree + 1),
        if i ≤ k then ((-1 : ℂ) ^ i * (p.coeff i : ℂ)) * (d (k - i) : ℂ) * z ^ k else 0) =
      if k = 0 then (1 : ℂ) else 0 := by
    intro k; set N := max p.natDegree k + 1
    have h1 : (∑ i ∈ Finset.range (p.natDegree + 1),
          if i ≤ k then ((-1 : ℂ) ^ i * (p.coeff i : ℂ)) * (d (k - i) : ℂ) * z ^ k else 0) =
        ∑ i ∈ Finset.range N,
          if i ≤ k then ((-1 : ℂ) ^ i * (p.coeff i : ℂ)) * (d (k - i) : ℂ) * z ^ k else 0 :=
      Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ by
        have hgt : p.natDegree < i := by simp only [Finset.mem_range] at hi; omega
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    have h2 : (∑ i ∈ Finset.range N,
          if i ≤ k then ((-1 : ℂ) ^ i * (p.coeff i : ℂ)) * (d (k - i) : ℂ) * z ^ k else 0) =
        (∑ i ∈ Finset.range (k + 1), ((-1 : ℂ) ^ i * (p.coeff i : ℂ)) * (d (k - i) : ℂ)) *
          z ^ k := by
      rw [Finset.sum_mul]; symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega))
        (fun i hi ↦ by
          simp only [Finset.mem_sdiff, Finset.mem_range] at hi; simp [show ¬ i ≤ k by omega])
        (fun i hi ↦ by simp only [Finset.mem_range] at hi; simp [show i ≤ k by omega])
    rw [h1, h2]
    have hconv := invNegCoeffSeq_conv p hp0 k
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ ((-1 : ℝ) ^ i * p.coeff i) * d j)] at hconv
    have hconvC := congrArg Complex.ofReal hconv
    push_cast at hconvC
    split_ifs at hconvC ⊢ <;> simp_all
  exact ((hasSum_sum hterm_sum).congr_fun fun k ↦ (hpoint k).symm).unique (hasSum_ite_eq 0 1)

private lemma exists_pos_ratio_limit_and_root {p : ℝ[X]} (hp0 : 0 < p.coeff 0)
    (hdeg : 1 ≤ p.natDegree) (hd : InitialRowsTNN (invNegCoeffSeq p)) :
    ∃ u : ℝ, 0 < u ∧
      Tendsto (fun m ↦ invNegCoeffSeq p (m + 1) / invNegCoeffSeq p m) atTop (𝓝 u) ∧
      p.eval (-u⁻¹) = 0 := by
  set d := invNegCoeffSeq p
  have hd_pos : ∀ m, 0 < d m := invNegCoeffSeq_pos_of_initialRowsTNN hp0 hdeg hd
  let r : ℕ → ℝ := fun m ↦ d (m + 1) / d m
  have hr_pos : ∀ m, 0 < r m := fun m ↦ div_pos (hd_pos (m + 1)) (hd_pos m)
  have hr_anti : Antitone r := antitone_nat_of_succ_le fun m ↦ by
    simp only [r]; rw [div_le_div_iff₀ (hd_pos (m + 1)) (hd_pos m)]
    have hlc := initialRowsTNN_logConcave hd (k := m + 1) (Nat.succ_pos m)
    simp only [Nat.add_sub_cancel] at hlc; nlinarith
  have hr_bdd : BddBelow (Set.range r) := ⟨0, by rintro _ ⟨m, rfl⟩; exact (hr_pos m).le⟩
  set u : ℝ := ⨅ m, r m
  have hu_tendsto : Tendsto r atTop (𝓝 u) := tendsto_atTop_ciInf hr_anti hr_bdd
  have hu_nonneg : 0 ≤ u := le_ciInf fun m ↦ (hr_pos m).le
  have hu_pos : 0 < u := by
    by_contra hu0
    have hueq : u = 0 := le_antisymm (not_lt.mp hu0) hu_nonneg
    have hsum_all : ∀ z : ℂ, Summable (fun k ↦ (d k : ℂ) * z ^ k) := fun z ↦ by
      by_cases hz : z = 0
      · subst hz; exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
          simp [zero_pow (show k ≠ 0 by simpa using hk)]
      · refine summable_of_ratio_test_tendsto_lt_one (l := 0) zero_lt_one
          (Eventually.of_forall fun k ↦ mul_ne_zero (Complex.ofReal_ne_zero.mpr (hd_pos k).ne')
            (pow_ne_zero k hz)) ?_
        have hlim := (hueq ▸ hu_tendsto).mul_const ‖z‖
        rw [zero_mul] at hlim
        refine hlim.congr fun k ↦ ?_
        simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hd_pos _).le, r,
          pow_succ]
        field_simp [(hd_pos k).ne', norm_ne_zero_iff.mpr hz]
    have hdegC : 0 < (p.map (algebraMap ℝ ℂ)).degree := by
      rw [Polynomial.degree_map_eq_of_injective Complex.ofReal_injective,
        Polynomial.degree_eq_natDegree (fun h ↦ by simp [h] at hp0)]
      exact_mod_cast hdeg
    obtain ⟨w, hw⟩ := Complex.exists_root hdegC
    have h1 := cauchy_eval_invNegCoeffSeq hp0.ne' (-w) (hsum_all (-w))
    rw [neg_neg, show aeval w p = 0 by rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hw,
      zero_mul] at h1
    exact zero_ne_one h1
  have hroot : p.eval (-u⁻¹) = 0 := by
    have hd_lb : ∀ k : ℕ, d 0 * u ^ k ≤ d k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 : u * d k ≤ d (k + 1) := by
          have := ciInf_le hr_bdd k; rwa [show r k = d (k + 1) / d k from rfl,
            le_div_iff₀ (hd_pos k)] at this
        calc d 0 * u ^ (k + 1) = u * (d 0 * u ^ k) := by ring
          _ ≤ u * d k := mul_le_mul_of_nonneg_left ih hu_pos.le
          _ ≤ d (k + 1) := h1
    have hp_bound : ∀ t : ℝ, 0 ≤ t → t < u⁻¹ → |p.eval (-t)| ≤ (1 - u * t) / d 0 := by
      intro t ht0 htu
      have hut : u * t < 1 := by
        calc u * t < u * u⁻¹ := mul_lt_mul_of_pos_left htu hu_pos
          _ = 1 := mul_inv_cancel₀ hu_pos.ne'
      have hsum_real : Summable (fun k : ℕ ↦ d k * t ^ k) := by
        by_cases ht : t = 0
        · subst ht; exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
            simp [zero_pow (show k ≠ 0 by simpa using hk)]
        · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
          refine summable_of_ratio_test_tendsto_lt_one (l := u * t) hut
            (Eventually.of_forall fun k ↦ mul_ne_zero (hd_pos k).ne' (pow_ne_zero k ht)) ?_
          refine (hu_tendsto.mul_const t).congr fun k ↦ ?_
          simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (hd_pos _),
            abs_of_pos ht_pos, r, pow_succ]
          field_simp [(hd_pos k).ne', ht_pos.ne']
      have hprodC := cauchy_eval_invNegCoeffSeq hp0.ne' (t : ℂ)
        (by simpa using Complex.ofRealCLM.summable hsum_real)
      have hprodR : p.eval (-t) * (∑' k : ℕ, d k * t ^ k) = 1 := by
        have h1 : aeval (-(t : ℂ)) p = ((p.eval (-t) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_neg, ← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply,
            Complex.coe_algebraMap, Polynomial.aeval_def, Algebra.algebraMap_self,
            Polynomial.eval₂_id]
        have h2 : (∑' k : ℕ, (d k : ℂ) * (t : ℂ) ^ k) = ((∑' k : ℕ, d k * t ^ k : ℝ) : ℂ) := by
          simpa using (Complex.ofReal_tsum (fun k ↦ d k * t ^ k)).symm
        rw [h1, h2, ← Complex.ofReal_mul] at hprodC
        exact Complex.ofReal_injective hprodC
      have hgeom : HasSum (fun k : ℕ ↦ d 0 * (u * t) ^ k) (d 0 * (1 - u * t)⁻¹) :=
        (hasSum_geometric_of_lt_one (mul_nonneg hu_pos.le ht0) hut).mul_left (d 0)
      have htsum_ge : d 0 / (1 - u * t) ≤ ∑' k : ℕ, d k * t ^ k := by
        rw [div_eq_mul_inv, ← hgeom.tsum_eq]
        refine hgeom.summable.tsum_le_tsum (fun k ↦ ?_) hsum_real
        rw [mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hd_lb k) (pow_nonneg ht0 k)
      have hpos : 0 < d 0 / (1 - u * t) := div_pos (hd_pos 0) (sub_pos.mpr hut)
      have hp_pos : 0 < p.eval (-t) :=
        pos_of_mul_pos_left (by rw [hprodR]; exact zero_lt_one) (lt_of_lt_of_le hpos htsum_ge).le
      rw [abs_of_pos hp_pos, eq_inv_of_mul_eq_one_left hprodR, ← inv_div]
      exact inv_anti₀ hpos htsum_ge
    have ht_tendsto : Tendsto (fun n : ℕ ↦ u⁻¹ * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 u⁻¹) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
      have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).const_mul u⁻¹
      simpa using h2
    have hle_lim : |p.eval (-u⁻¹)| ≤ 0 :=
      le_of_tendsto_of_tendsto
        (((p.continuous.comp continuous_neg).abs.tendsto u⁻¹).comp ht_tendsto)
        (by simpa [mul_inv_cancel₀ hu_pos.ne'] using
          ((ht_tendsto.const_mul u).const_sub 1).div_const (d 0))
        (Eventually.of_forall fun n ↦ hp_bound _
          (mul_nonneg (inv_nonneg.mpr hu_pos.le)
            (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))))
          (by have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
              calc u⁻¹ * (1 - 1 / ((n : ℝ) + 2)) < u⁻¹ * 1 :=
                    mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hu_pos)
                _ = u⁻¹ := mul_one _))
    exact abs_nonpos_iff.mp hle_lim
  exact ⟨u, hu_pos, hu_tendsto, hroot⟩

private lemma invNegCoeffSeq_quot_eq {p q : ℝ[X]} {u : ℝ} (hp0 : p.coeff 0 ≠ 0)
    (hpq : p = (C u * X + 1) * q) (n : ℕ) :
    invNegCoeffSeq q n =
      if n = 0 then invNegCoeffSeq p 0
      else invNegCoeffSeq p n - u * invNegCoeffSeq p (n - 1) := by
  have hq0 : q.coeff 0 = p.coeff 0 := by
    have := congrArg (fun f : ℝ[X] ↦ f.coeff 0) hpq; simp at this; exact this.symm
  set N := n + 1
  let D : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal (fun i : Fin N ↦ (-1 : ℝ) ^ i.val)
  let L : Matrix (Fin N) (Fin N) ℝ := Matrix.finSeqToeplitz N (1 - C u * X : ℝ[X]).coeff
  have hDsq : D * D = 1 := signDiag_sq N
  have hDL : D * Matrix.finSeqToeplitz N (C u * X + 1 : ℝ[X]).coeff * D = L := by
    rw [signDiag_conj_finSeqToeplitz]; congr 1; ext k
    rcases k with _ | _ | k <;> simp [coeff_X, coeff_one]
  have hcomm : L * (D * Matrix.finSeqToeplitz N q.coeff * D) =
      (D * Matrix.finSeqToeplitz N q.coeff * D) * L := by
    rw [← hDL]
    have hmul : ∀ a b : ℝ[X],
        (D * Matrix.finSeqToeplitz N a.coeff * D) * (D * Matrix.finSeqToeplitz N b.coeff * D) =
        D * Matrix.finSeqToeplitz N (a * b).coeff * D := fun a b ↦ by
      rw [Matrix.finSeqToeplitz_coeff_mul]
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc D D, hDsq, Matrix.one_mul]
    rw [hmul, hmul, mul_comm]
  have hfactor : D * Matrix.finSeqToeplitz N p.coeff * D =
      (D * Matrix.finSeqToeplitz N q.coeff * D) * L := by
    rw [← hcomm, ← hDL, hpq, Matrix.finSeqToeplitz_coeff_mul]
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc D D, hDsq, Matrix.one_mul]
  have h2 := finSeqToeplitz_invNegCoeffSeq_mul N q (hq0.symm ▸ hp0)
  have hleft : Matrix.finSeqToeplitz N (invNegCoeffSeq q) *
      (D * Matrix.finSeqToeplitz N q.coeff * D) = 1 := mul_eq_one_comm.mp h2
  have hprod1 : (D * Matrix.finSeqToeplitz N q.coeff * D) *
      (L * Matrix.finSeqToeplitz N (invNegCoeffSeq p)) = 1 := by
    rw [← Matrix.mul_assoc, ← hfactor]
    exact finSeqToeplitz_invNegCoeffSeq_mul N p hp0
  have hLB : Matrix.finSeqToeplitz N (invNegCoeffSeq q) =
      L * Matrix.finSeqToeplitz N (invNegCoeffSeq p) := by
    calc Matrix.finSeqToeplitz N (invNegCoeffSeq q)
        = Matrix.finSeqToeplitz N (invNegCoeffSeq q) *
            ((D * Matrix.finSeqToeplitz N q.coeff * D) *
              (L * Matrix.finSeqToeplitz N (invNegCoeffSeq p))) := by rw [hprod1, Matrix.mul_one]
      _ = (Matrix.finSeqToeplitz N (invNegCoeffSeq q) *
            (D * Matrix.finSeqToeplitz N q.coeff * D)) *
            (L * Matrix.finSeqToeplitz N (invNegCoeffSeq p)) := (Matrix.mul_assoc _ _ _).symm
      _ = L * Matrix.finSeqToeplitz N (invNegCoeffSeq p) := by rw [hleft, Matrix.one_mul]
  have hent := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M 0 ⟨n, Nat.lt_succ_self n⟩) hLB
  simp only [Matrix.finSeqToeplitz_apply, Fin.zero_le, ite_true, Fin.val_zero, Nat.sub_zero,
    L, Matrix.finSeqToeplitz_mul_eq] at hent
  rw [hent, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (1 - C u * X : ℝ[X]).coeff i * invNegCoeffSeq p j)]
  cases n with
  | zero => simp
  | succ k =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have htail : ∑ x ∈ Finset.range k,
        (1 - C u * X : ℝ[X]).coeff (x + 1 + 1) * invNegCoeffSeq p (k + 1 - (x + 1 + 1)) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [coeff_one]
    rw [htail, zero_add]; simp [coeff_one, coeff_X]; ring

private lemma initialRowsTNN_quot_of_factor {p q : ℝ[X]} {u : ℝ} (hu : 0 < u)
    (hp0 : 0 < p.coeff 0) (hpq : p = (C u * X + 1) * q)
    (hd : InitialRowsTNN (invNegCoeffSeq p))
    (hr : Tendsto (fun m ↦ invNegCoeffSeq p (m + 1) / invNegCoeffSeq p m) atTop (𝓝 u)) :
    InitialRowsTNN (invNegCoeffSeq q) := by
  set d := invNegCoeffSeq p; set e := invNegCoeffSeq q
  have hdeg_p : 1 ≤ p.natDegree := by
    have hq0 : q.coeff 0 = p.coeff 0 := by
      have := congrArg (fun f : ℝ[X] ↦ f.coeff 0) hpq; simp at this; exact this.symm
    have hne_q : q ≠ 0 := fun h ↦ by simp [h] at hq0; linarith
    have hne_l : (C u * X + 1 : ℝ[X]) ≠ 0 := fun h ↦ by
      have := congrArg (fun f : ℝ[X] ↦ f.coeff 0) h; simp at this
    have hdeg_l : (C u * X + 1 : ℝ[X]).natDegree = 1 := by
      rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp [natDegree_C_mul hu.ne']
    rw [hpq, natDegree_mul hne_l hne_q, hdeg_l]; omega
  have hd_pos : ∀ m, 0 < d m := invNegCoeffSeq_pos_of_initialRowsTNN hp0 hdeg_p hd
  have he_eq : ∀ n, e n = if n = 0 then d 0 else d n - u * d (n - 1) :=
    invNegCoeffSeq_quot_eq hp0.ne' hpq
  intro k col hcol
  rcases k with _ | k
  · simp [Matrix.det_fin_zero]
  let m₀ : ℕ := max (col (Fin.last k)) (k + 1) + 1
  let Bmat : ℕ → Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := fun m i j ↦
    if h : j.val < k + 1 then Matrix.seqToeplitz d i.val (col ⟨j.val, h⟩)
    else d (m - i.val) / d (m - (k + 1))
  have hBmat_nonneg : ∀ m ≥ m₀, 0 ≤ (Bmat m).det := fun m hm ↦ by
    let col' : Fin (k + 2) → ℕ := fun j ↦ if h : j.val < k + 1 then col ⟨j.val, h⟩ else m
    have hcol'_mono : StrictMono col' := fun a b hab ↦ by
      have hab' : a.val < b.val := Fin.lt_def.mp hab
      by_cases hb : b.val < k + 1
      · have ha : a.val < k + 1 := lt_trans hab' hb
        simp only [col', ha, hb, dite_true]
        exact hcol (Fin.lt_def.mpr hab')
      · have ha : a.val < k + 1 := by have := b.isLt; omega
        simp only [col', ha, hb, dite_true, dite_false]
        have hle_last : col ⟨a.val, ha⟩ ≤ col (Fin.last k) := hcol.monotone (Fin.le_last _)
        have hlt_m : col (Fin.last k) < m := by omega
        exact lt_of_le_of_lt hle_last hlt_m
    have hscale : Bmat m = ((Matrix.seqToeplitz d).submatrix Fin.val col') *
        Matrix.diagonal (fun j : Fin (k + 2) ↦
          if j.val < k + 1 then (1 : ℝ) else (d (m - (k + 1)))⁻¹) := by
      ext i j; simp only [Matrix.mul_diagonal, Matrix.submatrix_apply, Bmat, col']
      by_cases hj : j.val < k + 1
      · simp [hj]
      · simp [hj, Matrix.seqToeplitz_apply, show i.val ≤ m by have := i.isLt; omega, div_eq_mul_inv]
    rw [hscale, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_nonneg (hd (k + 2) col' hcol'_mono)
      (Finset.prod_nonneg fun j _ ↦ by
        split_ifs <;> [exact zero_le_one; exact inv_nonneg.mpr (hd_pos _).le])
  have hcol_lim : ∀ i : Fin (k + 2),
      Tendsto (fun m : ℕ ↦ d (m - i.val) / d (m - (k + 1))) atTop (𝓝 (u ^ (k + 1 - i.val))) :=
    fun i ↦ by
      have hstep : ∀ s : ℕ, Tendsto (fun m : ℕ ↦ d (m + s) / d m) atTop (𝓝 (u ^ s)) := fun s ↦ by
        induction s with
        | zero => exact tendsto_const_nhds.congr fun m ↦ by simp [div_self (hd_pos m).ne']
        | succ s ih =>
          have h2 := ih.mul (hr.comp (tendsto_add_atTop_nat s))
          rw [← pow_succ] at h2
          refine h2.congr fun m ↦ ?_
          simp only [Function.comp_apply]
          rw [show m + (s + 1) = m + s + 1 by omega]; field_simp [(hd_pos _).ne']
      refine ((hstep (k + 1 - i.val)).comp (tendsto_sub_atTop_nat (k + 1))).congr' ?_
      filter_upwards [eventually_ge_atTop (k + 1)] with m hm
      have hi : i.val ≤ k + 1 := Nat.le_of_lt_succ i.isLt
      simp only [Function.comp_apply, show m - (k + 1) + (k + 1 - i.val) = m - i.val by omega]
  let Blim : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := fun i j ↦
    if h : j.val < k + 1 then Matrix.seqToeplitz d i.val (col ⟨j.val, h⟩) else u ^ (k + 1 - i.val)
  have hBmat_lim : Tendsto Bmat atTop (𝓝 Blim) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
      by_cases hj : j.val < k + 1
      · simp only [Bmat, Blim, hj, dite_true]; exact tendsto_const_nhds
      · simp only [Bmat, Blim, hj, dite_false]; exact hcol_lim i
  have hBlim_nonneg : 0 ≤ Blim.det :=
    ge_of_tendsto ((continuous_id.matrix_det.tendsto Blim).comp hBmat_lim)
      (eventually_atTop.mpr ⟨m₀, hBmat_nonneg⟩)
  let U : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := fun i j ↦
    if i = j then 1 else if j.val = i.val + 1 then -u else 0
  have hdetU : U.det = 1 := by
    have htri : U.BlockTriangular id := fun i j hij ↦ by
      have hlt : j.val < i.val := Fin.lt_def.mp hij
      have hne : i ≠ j := fun h ↦ by subst h; omega
      simp [U, hne, show j.val ≠ i.val + 1 by omega]
    rw [Matrix.det_of_isUpperTriangular htri]; simp [U]
  have hUB : U * Blim = fun i j ↦
      if h : j.val < k + 1 then
        if i.val < k + 1 then Matrix.seqToeplitz e i.val (col ⟨j.val, h⟩)
        else Matrix.seqToeplitz d (k + 1) (col ⟨j.val, h⟩)
      else if i.val < k + 1 then 0 else 1 := by
    ext i j; rw [Matrix.mul_apply]
    by_cases hi : i.val < k + 1
    · let i1 : Fin (k + 2) := ⟨i.val + 1, by omega⟩
      have hi_ne : i ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1] at this; omega
      have hsum : ∑ l : Fin (k + 2), U i l * Blim l j = Blim i j - u * Blim i1 j := by
        rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i),
          Finset.sum_eq_single i1]
        · simp [U, i1, hi_ne, sub_eq_add_neg]
        · intro l hl hli1
          have h1 : i ≠ l := Ne.symm (by simpa using (Finset.mem_sdiff.mp hl).2)
          have h2 : l.val ≠ i.val + 1 := fun hval ↦ hli1 (Fin.ext hval)
          simp [U, h1, h2]
        · intro hmem
          exact absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i1, by simp [hi_ne.symm]⟩) hmem
      rw [hsum]
      by_cases hj : j.val < k + 1
      · simp only [hj, hi, dite_true, ite_true, Blim, Matrix.seqToeplitz_apply, i1]
        by_cases h1 : i.val + 1 ≤ col ⟨j.val, hj⟩
        · simp only [h1, show i.val ≤ col ⟨j.val, hj⟩ by omega, ite_true, he_eq,
            show col ⟨j.val, hj⟩ - i.val ≠ 0 by omega, ite_false,
            show col ⟨j.val, hj⟩ - i.val - 1 = col ⟨j.val, hj⟩ - (i.val + 1) by omega]
        · by_cases h2 : i.val ≤ col ⟨j.val, hj⟩
          · simp only [h1, h2, ite_false, ite_true,
              show col ⟨j.val, hj⟩ - i.val = 0 by omega, he_eq, mul_zero, sub_zero]
          · simp [h1, h2]
      · simp only [hj, hi, dite_false, ite_true, Blim, i1]
        rw [show k + 1 - i.val = (k + 1 - (i.val + 1)) + 1 by omega, pow_succ]; ring
    · have hi_eq : i.val = k + 1 := by have := i.isLt; omega
      rw [Finset.sum_eq_single i (fun l _ hli ↦ by
        simp [U, hli.symm, show l.val ≠ i.val + 1 by have := l.isLt; omega])
        (fun hmem ↦ absurd (Finset.mem_univ i) hmem)]
      by_cases hj : j.val < k + 1
      · simp only [U, ite_true, one_mul, Blim, hj, dite_true, hi_eq, lt_irrefl, ite_false]
      · simp only [U, ite_true, one_mul, Blim, hj, dite_false, hi_eq, lt_irrefl, ite_false,
          Nat.sub_self, pow_zero]
  have hdet_UB : (U * Blim).det = ((Matrix.seqToeplitz e).submatrix Fin.val col).det := by
    rw [Matrix.det_succ_column _ (Fin.last (k + 1)), Finset.sum_eq_single (Fin.last (k + 1))]
    · have hsign : (-1 : ℝ) ^ ((Fin.last (k + 1) : ℕ) + (Fin.last (k + 1) : ℕ)) = 1 := by
        rw [← two_mul, pow_mul, neg_one_sq, one_pow]
      have hsub : (U * Blim).submatrix (Fin.last (k + 1)).succAbove (Fin.last (k + 1)).succAbove =
          (Matrix.seqToeplitz e).submatrix Fin.val col := by
        ext i j; rw [Matrix.submatrix_apply, hUB]
        simp only [Fin.succAbove_last, Fin.val_castSucc, j.isLt, dite_true, i.isLt, ite_true,
          Fin.eta, Matrix.submatrix_apply]
      rw [show (U * Blim) (Fin.last (k + 1)) (Fin.last (k + 1)) = 1 by rw [hUB]; simp,
        hsign, hsub, one_mul, one_mul]
    · intro i _ hi
      have hilt : i.val < k + 1 := by
        have := i.isLt; have : i.val ≠ k + 1 := fun h ↦ hi (Fin.ext h); omega
      rw [show (U * Blim) i (Fin.last (k + 1)) = 0 by rw [hUB]; simp [hilt], mul_zero, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [← hdet_UB, Matrix.det_mul, hdetU, one_mul]
  exact hBlim_nonneg

private lemma isNonposRealRooted_of_initialRowsTNN :
    ∀ (n : ℕ) (p : ℝ[X]), p.natDegree = n → 0 < p.coeff 0 →
      InitialRowsTNN (invNegCoeffSeq p) → p.IsNonposRealRooted := by
  intro n
  induction n with
  | zero =>
    intro p hdeg hp0 _
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
    exact Polynomial.isNonposRealRooted_C_of_pos hp0
  | succ n ih =>
    intro p hdeg hp0 hd
    obtain ⟨u, hu_pos, hr_lim, hroot⟩ := exists_pos_ratio_limit_and_root hp0 (by omega) hd
    obtain ⟨q₀, hq₀⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    let q : ℝ[X] := C u⁻¹ * q₀
    have hlin : C u * X + 1 = C u * (X + C u⁻¹) := by
      rw [mul_add, ← map_mul, mul_inv_cancel₀ hu_pos.ne', map_one]
    have hpq : p = (C u * X + 1) * q := by
      have hlin' : C u * X + 1 = C u * (X - C (-u⁻¹)) := by rw [hlin, map_neg, sub_neg_eq_add]
      rw [hlin', mul_assoc, ← mul_assoc (X - C (-u⁻¹)), mul_comm (X - C (-u⁻¹)) (C u⁻¹),
        mul_assoc, ← mul_assoc (C u), ← map_mul, mul_inv_cancel₀ hu_pos.ne', map_one, one_mul]
      exact hq₀
    have hq0 : 0 < q.coeff 0 := by
      have := congrArg (fun f : ℝ[X] ↦ f.coeff 0) hpq; simp at this; linarith
    have hl_ne : (C u * X + 1 : ℝ[X]) ≠ 0 := fun h ↦ by
      have := congrArg (fun f : ℝ[X] ↦ f.coeff 0) h; simp at this
    have hl_deg : (C u * X + 1 : ℝ[X]).natDegree = 1 := by
      rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp [natDegree_C_mul hu_pos.ne']
    have hq_deg : q.natDegree = n := by
      have hm := congrArg Polynomial.natDegree hpq
      rw [hdeg, natDegree_mul hl_ne (fun h ↦ by simp [h] at hq0), hl_deg] at hm; omega
    have hq_nrr := ih q hq_deg hq0 (initialRowsTNN_quot_of_factor hu_pos hp0 hpq hd hr_lim)
    rw [hpq, hlin]
    exact Polynomial.isNonposRealRooted_mul
      (Polynomial.isNonposRealRooted_mul (Polynomial.isNonposRealRooted_C_of_pos hu_pos)
        (Polynomial.isNonposRealRooted_X_add_C_of_nonneg (inv_nonneg.mpr hu_pos.le)))
      hq_nrr

private lemma isPolyaFreq_div_X {p : ℝ[X]} (hp : IsPolyaFreq (X * p).coeff) :
    IsPolyaFreq p.coeff := by
  intro r row col hrow hcol
  have hsub : (Matrix.seqToeplitz p.coeff).submatrix row col =
      (Matrix.seqToeplitz (X * p).coeff).submatrix row (fun j ↦ col j + 1) := by
    ext i j; simp only [Matrix.submatrix_apply, Matrix.seqToeplitz_apply]
    by_cases h1 : row i ≤ col j
    · simp [h1, show row i ≤ col j + 1 by omega,
        show col j + 1 - row i = (col j - row i) + 1 by omega, coeff_X_mul]
    · by_cases h2 : row i ≤ col j + 1
      · simp [h1, h2, show col j + 1 - row i = 0 by omega]
      · simp [h1, h2]
  rw [hsub]
  exact hp r row _ hrow (fun _ _ hab ↦ Nat.add_lt_add_right (hcol hab) 1)

/-- **Aissen–Schoenberg–Whitney Theorem (forward direction)**: if `p : ℝ[X]` is nonzero and its
coefficient sequence `p.coeff` is a Pólya frequency sequence of infinite order, then `p` is
nonpositive real-rooted. -/
theorem Polynomial.isNonposRealRooted_of_isPolyaFreq_coeff {p : ℝ[X]}
    (hp0 : p ≠ 0) (hpf : IsPolyaFreq p.coeff) : p.IsNonposRealRooted := by
  induction hn : p.natDegree generalizing p with
  | zero =>
    have hpC : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hn
    have hc_pos : 0 < p.coeff 0 :=
      lt_of_le_of_ne (hpf.nonneg 0) (Ne.symm fun h ↦ hp0 (by rw [hpC, h, map_zero]))
    rw [hpC]; exact Polynomial.isNonposRealRooted_C_of_pos hc_pos
  | succ n ih =>
    by_cases hc0 : p.coeff 0 = 0
    · obtain ⟨q, rfl⟩ := Polynomial.X_dvd_iff.mpr hc0
      have hq0 : q ≠ 0 := fun h ↦ hp0 (by simp [h])
      have hq_deg : q.natDegree = n := by rw [Polynomial.natDegree_X_mul hq0] at hn; omega
      exact Polynomial.isNonposRealRooted_X_mul (ih hq0 (isPolyaFreq_div_X hpf) hq_deg)
    · have hc0_pos : 0 < p.coeff 0 := lt_of_le_of_ne (hpf.nonneg 0) (Ne.symm hc0)
      exact isNonposRealRooted_of_initialRowsTNN (n + 1) p hn hc0_pos
        (initialRowsTNN_invNegCoeffSeq hc0_pos hpf)

end ASWForward

/-! ### 5. Combined Aissen–Schoenberg–Whitney Theorem and Hurwitz Stability -/

section ASWAndHurwitz

/-- **Aissen–Schoenberg–Whitney Theorem for polynomials**: a nonzero real polynomial `p : ℝ[X]`
has a Pólya frequency coefficient sequence if and only if `p` is nonpositive real-rooted. -/
theorem Polynomial.isPolyaFreq_coeff_iff_isNonposRealRooted {p : ℝ[X]} (hp0 : p ≠ 0) :
    IsPolyaFreq p.coeff ↔ p.IsNonposRealRooted :=
  ⟨Polynomial.isNonposRealRooted_of_isPolyaFreq_coeff hp0,
   Polynomial.IsNonposRealRooted.isPolyaFreq_coeff⟩

/-- **Aissen–Schoenberg–Whitney Theorem for finite tuples**: a nonzero finite tuple
`a : Fin (n + 1) → ℝ` is a finite Pólya frequency sequence if and only if its generating
polynomial `∑ k : Fin (n + 1), C (a k) * X ^ k.val` is nonpositive real-rooted. -/
theorem isFinitePolyaFreq_iff_isNonposRealRooted {n : ℕ} {a : Fin (n + 1) → ℝ} (ha0 : a ≠ 0) :
    IsFinitePolyaFreq a ↔ (∑ k : Fin (n + 1), C (a k) * X ^ k.val).IsNonposRealRooted := by
  let p : ℝ[X] := ∑ k : Fin (n + 1), C (a k) * X ^ k.val
  have hp_coeff : p.coeff = zeroExtend a := by
    ext k
    simp only [p, _root_.Polynomial.finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    by_cases hk : k ≤ n
    · rw [zeroExtend_of_le a hk, Finset.sum_eq_single ⟨k, Nat.lt_succ_of_le hk⟩]
      · simp
      · intro b _ hbk; simp [show k ≠ b.val from fun h ↦ hbk (Fin.ext h.symm)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [zeroExtend_of_gt a (not_le.mp hk)]
      exact Finset.sum_eq_zero fun b _ ↦ by simp [show k ≠ b.val by omega]
  have hp0 : p ≠ 0 := fun h ↦ ha0 <| funext fun i ↦ by
    have hi := congrArg (fun f : ℝ[X] ↦ f.coeff i.val) h
    rw [hp_coeff, zeroExtend_of_le a (Nat.le_of_lt_succ i.isLt), coeff_zero] at hi
    exact hi
  rw [isFinitePolyaFreq_iff, ← hp_coeff]
  exact Polynomial.isPolyaFreq_coeff_iff_isNonposRealRooted hp0

end ASWAndHurwitz

namespace Polynomial

section HurwitzStability

/-- A real polynomial `p : ℝ[X]` is **Hurwitz stable** if `p ≠ 0` and every complex root `z : ℂ`
of `p` has strictly negative real part (`z.re < 0`). -/
@[expose] def IsHurwitzStable (p : ℝ[X]) : Prop :=
  p ≠ 0 ∧ ∀ z : ℂ, aeval z p = 0 → z.re < 0

/-- Definitional unfolding of `PaperLib.Polynomial.IsHurwitzStable`. -/
theorem isHurwitzStable_def (p : ℝ[X]) :
    IsHurwitzStable p = (p ≠ 0 ∧ ∀ z : ℂ, aeval z p = 0 → z.re < 0) := rfl

/-- Characterization of `PaperLib.Polynomial.IsHurwitzStable`. -/
@[grind =]
theorem isHurwitzStable_iff (p : ℝ[X]) :
    IsHurwitzStable p ↔ p ≠ 0 ∧ ∀ z : ℂ, aeval z p = 0 → z.re < 0 := Iff.rfl

/-- Every Hurwitz stable polynomial is nonzero. -/
theorem IsHurwitzStable.ne_zero {p : ℝ[X]} (hp : IsHurwitzStable p) : p ≠ 0 := hp.1

/-- Every complex root of a Hurwitz stable polynomial has strictly negative real part. -/
theorem IsHurwitzStable.re_neg_of_aeval_eq_zero {p : ℝ[X]} (hp : IsHurwitzStable p)
    {z : ℂ} (hz : aeval z p = 0) : z.re < 0 := hp.2 z hz

/-- A nonzero real polynomial that splits over `ℝ` with all real roots strictly negative is
Hurwitz stable. -/
theorem isHurwitzStable_of_splits_of_roots_neg {p : ℝ[X]} (hp0 : p ≠ 0) (hs : p.Splits)
    (hneg : ∀ r ∈ p.roots, r < 0) : IsHurwitzStable p := by
  refine ⟨hp0, fun z hz ↦ ?_⟩
  rw [hs.eq_prod_roots, map_mul, aeval_C, map_multiset_prod, Multiset.map_map] at hz
  have hprod0 := (mul_eq_zero.mp hz).resolve_left
    (Complex.ofReal_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp0))
  obtain ⟨r, hr, hrz⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0)
  simp only [Function.comp_apply, map_sub, aeval_X, aeval_C, sub_eq_zero] at hrz
  rw [hrz, Complex.coe_algebraMap, Complex.ofReal_re]
  exact hneg r hr

/-- Scaling a Hurwitz stable polynomial by a nonzero real scalar preserves Hurwitz stability. -/
theorem isHurwitzStable_C_mul {c : ℝ} (hc : c ≠ 0) {p : ℝ[X]} (hp : IsHurwitzStable p) :
    IsHurwitzStable (C c * p) := by
  refine ⟨mul_ne_zero (C_ne_zero.mpr hc) hp.ne_zero, fun z hz ↦ ?_⟩
  rw [map_mul, aeval_C] at hz
  exact hp.re_neg_of_aeval_eq_zero
    ((mul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr hc))

/-- The product of two Hurwitz stable polynomials is Hurwitz stable. -/
theorem isHurwitzStable_mul {p q : ℝ[X]} (hp : IsHurwitzStable p) (hq : IsHurwitzStable q) :
    IsHurwitzStable (p * q) := by
  refine ⟨mul_ne_zero hp.ne_zero hq.ne_zero, fun z hz ↦ ?_⟩
  rw [map_mul] at hz
  exact (mul_eq_zero.mp hz).elim hp.re_neg_of_aeval_eq_zero hq.re_neg_of_aeval_eq_zero

end HurwitzStability

end Polynomial

/-! ### 6. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness: `X + 1` has a Pólya frequency coefficient sequence. -/
theorem isPolyaFreq_coeff_X_add_one : IsPolyaFreq (X + 1 : ℝ[X]).coeff :=
  Polynomial.IsNonposRealRooted.isPolyaFreq_coeff _root_.Polynomial.isNonposRealRooted_X_add_one

/-- Positive witness: `X + 1` is Hurwitz stable. -/
theorem Polynomial.isHurwitzStable_X_add_one :
    Polynomial.IsHurwitzStable (X + 1 : ℝ[X]) := by
  refine Polynomial.isHurwitzStable_of_splits_of_roots_neg
    _root_.Polynomial.isNonposRealRooted_X_add_one.ne_zero
    _root_.Polynomial.isNonposRealRooted_X_add_one.splits fun r hr ↦ ?_
  rw [show (X + 1 : ℝ[X]) = X - C (-1) by simp, _root_.Polynomial.roots_X_sub_C,
    Multiset.mem_singleton] at hr
  linarith

/-- Negative witness: `X ^ 2 + 1` does not have a Pólya frequency coefficient sequence
(fails log-concavity at `k = 1`). -/
theorem not_isPolyaFreq_coeff_X_sq_add_one : ¬ IsPolyaFreq (X ^ 2 + 1 : ℝ[X]).coeff := fun h ↦ by
  have hlc := h.logConcave (k := 1) le_rfl
  simp [_root_.Polynomial.coeff_X_pow, _root_.Polynomial.coeff_one] at hlc
  linarith

/-- Negative witness: `X ^ 2 + 1` is not Hurwitz stable (root `i` has real part `0`). -/
theorem Polynomial.not_isHurwitzStable_X_sq_add_one :
    ¬ Polynomial.IsHurwitzStable (X ^ 2 + 1 : ℝ[X]) :=
  fun h ↦ by
    have hre := h.re_neg_of_aeval_eq_zero (z := Complex.I) (by simp)
    simp at hre

/-- Negative witness: `X - 1` does not have a Pólya frequency coefficient sequence
(has negative constant term `-1`). -/
theorem not_isPolyaFreq_coeff_X_sub_one : ¬ IsPolyaFreq (X - 1 : ℝ[X]).coeff := fun h ↦ by
  have h0 := h.nonneg 0
  simp at h0
  linarith

/-- Negative witness: `X - 1` is not Hurwitz stable (root `1` has positive real part). -/
theorem Polynomial.not_isHurwitzStable_X_sub_one :
    ¬ Polynomial.IsHurwitzStable (X - 1 : ℝ[X]) :=
  fun h ↦ by
    have hre := h.re_neg_of_aeval_eq_zero (z := (1 : ℂ)) (by simp)
    simp at hre
    linarith

/-- Sharpness witness: `X` has a Pólya frequency coefficient sequence (nonpositive root `0`). -/
theorem isPolyaFreq_coeff_X : IsPolyaFreq (X : ℝ[X]).coeff := by
  have h : (X : ℝ[X]).IsNonposRealRooted := by
    have h0 := _root_.Polynomial.isNonposRealRooted_X_add_C_of_nonneg (c := 0) le_rfl
    rw [map_zero, add_zero] at h0
    exact h0
  exact Polynomial.IsNonposRealRooted.isPolyaFreq_coeff h

/-- Sharpness witness: `X` is not Hurwitz stable (root `0` does not have strictly negative real
part). -/
theorem Polynomial.not_isHurwitzStable_X : ¬ Polynomial.IsHurwitzStable (X : ℝ[X]) := fun h ↦ by
  have hre := h.re_neg_of_aeval_eq_zero (z := (0 : ℂ)) (by simp)
  simp at hre

end Witnesses

end PaperLib
