/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.TriangularJacobi
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces

/-!
# Boolean Walk-Closure Patterns and Matrix Support Containment

Structural graph-walk sparsity theory for matrix powers `T ^ p` and Neumann / Jacobi series
approximate inverses under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Boolean walk closure (`PaperLib.Matrix.walkPattern`)**: recursive `k`-step directed walk
   closure of a sparsity pattern `S : Set (ι × ι)`, with `walkPattern S 0 = Set.diagonal ι`,
   `walkPattern S 1 = S`, walk composition (`PaperLib.Matrix.walkPattern_add`), monotonicity under
   diagonal containment (`PaperLib.Matrix.walkPattern_mono`), and self-loop decomposition
   (`PaperLib.Matrix.walkPattern_diagonal_union`).
2. **Support containment and non-cancellation equality**: `(T ^ p).sparsityPattern ⊆ walkPattern
   T.sparsityPattern p` over any semiring
   (`PaperLib.Matrix.sparsityPattern_pow_subset_walkPattern`), equality `(T ^ p).sparsityPattern =
   walkPattern T.sparsityPattern p` for entrywise nonnegative real matrices
   (`PaperLib.Matrix.sparsityPattern_pow_eq_walkPattern_of_nonneg`), and containment of truncated
   Jacobi series supports `(jacobiApproxInv T (p + 1)).sparsityPattern ⊆ walkPattern
   T.sparsityPattern p` (`PaperLib.Matrix.sparsityPattern_jacobiApproxInv_succ_subset_walkPattern`).

## Main definitions

* `PaperLib.Matrix.walkPattern`: `k`-step Boolean directed walk closure of a sparsity pattern
  `S : Set (ι × ι)`.

## Main results

* `PaperLib.Matrix.walkPattern_def`, `PaperLib.Matrix.walkPattern_zero`,
  `PaperLib.Matrix.walkPattern_succ`, `PaperLib.Matrix.walkPattern_one`,
  `PaperLib.Matrix.mem_walkPattern_succ_iff`: recursion and base characterizations.
* `PaperLib.Matrix.walkPattern_mono_set`, `PaperLib.Matrix.walkPattern_mono`,
  `PaperLib.Matrix.walkPattern_add`, `PaperLib.Matrix.walkPattern_diagonal_union`,
  `PaperLib.Matrix.sparsityPattern_eq_diagonal_union_jacobiIterMatrix`,
  `PaperLib.Matrix.walkPattern_sparsityPattern_eq_iUnion`: monotonicity, walk composition, and
  diagonal-union / Jacobi-iteration decompositions.
* `PaperLib.Matrix.sparsityPattern_pow_subset_walkPattern`,
  `PaperLib.Matrix.sparsityPattern_jacobiApproxInv_succ_subset_walkPattern`,
  `PaperLib.Matrix.sparsityPattern_pow_eq_walkPattern_of_nonneg`: support containment for matrix
  powers and truncated Jacobi approximate inverses, and exact equality for entrywise nonnegative
  real matrices.

## References

* R. A. Brualdi and H. J. Ryser, *Combinatorial Matrix Theory*, Cambridge University Press, 1991,
  `doi:10.1017/cbo9781107325708`.
* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994,
  `doi:10.1137/1.9781611971262`.
* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003,
  `doi:10.1137/1.9780898718003`.
* R. S. Varga, *Matrix Iterative Analysis*, 2nd ed., Springer, 2000,
  `doi:10.1007/978-3-642-05156-2`.
* Zhongjie Lu, *A sparse approximate inverse for triangular matrices based on Jacobi iteration*,
  arXiv:2106.12836 (2021) (source licensed under CC0 1.0).

## Tags

sparsity pattern, walk closure, matrix power, Jacobi approximate inverse, nonnegative matrix
-/

public section

open Finset Matrix

namespace PaperLib.Matrix

/-! ### 1. Boolean walk closure of a sparsity pattern -/

section WalkPattern

/-- `k`-step structural walk closure of a directed graph / sparsity pattern `S ⊆ ι × ι`:
`walkPattern S 0 = Set.diagonal ι` and `walkPattern S (k + 1)` consists of pairs `(i, j)`
reachable by a `k`-step walk in `S` followed by one edge `(l, j) ∈ S`. -/
@[expose] def walkPattern {ι : Type*} (S : Set (ι × ι)) : ℕ → Set (ι × ι) :=
  Nat.rec (Set.diagonal ι)
    fun _ ih ↦ {e : ι × ι | ∃ l : ι, (e.1, l) ∈ ih ∧ (l, e.2) ∈ S}

/-- Definitional recursion formula for `PaperLib.Matrix.walkPattern`. -/
theorem walkPattern_def {ι : Type*} (S : Set (ι × ι)) (k : ℕ) :
    walkPattern S k =
      Nat.rec (Set.diagonal ι)
        (fun _ ih ↦ {e : ι × ι | ∃ l : ι, (e.1, l) ∈ ih ∧ (l, e.2) ∈ S}) k :=
  rfl

/-- At `k = 0`, `walkPattern S 0` is `Set.diagonal ι`. -/
@[simp, grind =]
theorem walkPattern_zero {ι : Type*} (S : Set (ι × ι)) :
    walkPattern S 0 = Set.diagonal ι :=
  rfl

/-- Recursive characterization of `walkPattern S (k + 1)`. -/
theorem walkPattern_succ {ι : Type*} (S : Set (ι × ι)) (k : ℕ) :
    walkPattern S (k + 1) =
      {e : ι × ι | ∃ l : ι, (e.1, l) ∈ walkPattern S k ∧ (l, e.2) ∈ S} :=
  rfl

/-- At `k = 1`, `walkPattern S 1 = S`. -/
@[simp, grind =]
theorem walkPattern_one {ι : Type*} (S : Set (ι × ι)) :
    walkPattern S 1 = S := by
  ext ⟨i, j⟩
  simp [walkPattern_succ]

/-- Membership characterization for `walkPattern S (k + 1)`. -/
theorem mem_walkPattern_succ_iff {ι : Type*} {S : Set (ι × ι)} {k : ℕ} {e : ι × ι} :
    e ∈ walkPattern S (k + 1) ↔ ∃ l : ι, (e.1, l) ∈ walkPattern S k ∧ (l, e.2) ∈ S :=
  Iff.rfl

/-- `walkPattern` is monotone in the underlying edge set `S`. -/
theorem walkPattern_mono_set {ι : Type*} {S₁ S₂ : Set (ι × ι)} (hS : S₁ ⊆ S₂) :
    ∀ k : ℕ, walkPattern S₁ k ⊆ walkPattern S₂ k
  | 0 => Set.Subset.rfl
  | k + 1 => fun _ ⟨l, hkl, hlj⟩ ↦ ⟨l, walkPattern_mono_set hS k hkl, hS hlj⟩

/-- If `S` contains the diagonal pattern `Set.diagonal ι`, then `walkPattern S` is
monotone in the walk length `k`. -/
theorem walkPattern_mono {ι : Type*} {S : Set (ι × ι)} (hdiag : Set.diagonal ι ⊆ S)
    {a b : ℕ} (hab : a ≤ b) :
    walkPattern S a ⊆ walkPattern S b := by
  induction hab with
  | refl => exact Set.Subset.rfl
  | step _ ih =>
    intro ⟨i, j⟩ hij
    exact ⟨j, ih hij, hdiag rfl⟩

/-- Walk composition: a `walkPattern S a` edge `(i, l)` followed by a `walkPattern S b` edge
`(l, j)` yields a `walkPattern S (a + b)` edge `(i, j)`. -/
theorem walkPattern_add {ι : Type*} {S : Set (ι × ι)} {a b : ℕ} {i l j : ι}
    (hil : (i, l) ∈ walkPattern S a) (hlj : (l, j) ∈ walkPattern S b) :
    (i, j) ∈ walkPattern S (a + b) := by
  induction b generalizing j with
  | zero =>
    rw [walkPattern_zero, Set.mem_diagonal_iff] at hlj
    obtain rfl : l = j := hlj
    rwa [add_zero]
  | succ b ih =>
    obtain ⟨r, hlr, hrj⟩ := hlj
    exact ⟨r, ih hlr, hrj⟩

/-- Adjoining `Set.diagonal ι` turns fixed-length `p`-step walks into walks of length at
most `p` in `B`. -/
theorem walkPattern_diagonal_union {ι : Type*} (B : Set (ι × ι)) :
    ∀ p : ℕ, walkPattern (Set.diagonal ι ∪ B) p = ⋃ r ≤ p, walkPattern B r
  | 0 => by simp
  | p + 1 => by
    have ih := walkPattern_diagonal_union B p
    apply Set.Subset.antisymm
    · rintro ⟨i, j⟩ hij
      rw [walkPattern_succ] at hij
      obtain ⟨l, hil, hlj⟩ := hij
      rw [ih] at hil
      obtain ⟨r, hrp, hrl⟩ := Set.mem_iUnion₂.mp hil
      rcases hlj with hdiag | hB
      · obtain rfl : l = j := Set.mem_diagonal_iff.mp hdiag
        exact Set.mem_iUnion₂.mpr ⟨r, Nat.le_succ_of_le hrp, hrl⟩
      · exact Set.mem_iUnion₂.mpr ⟨r + 1, Nat.succ_le_succ hrp, ⟨l, hrl, hB⟩⟩
    · rintro ⟨i, j⟩ hij
      obtain ⟨r, hr, hrij⟩ := Set.mem_iUnion₂.mp hij
      rcases Nat.lt_or_eq_of_le hr with hlt | rfl
      · have hp : (i, j) ∈ walkPattern (Set.diagonal ι ∪ B) p := by
          rw [ih]
          exact Set.mem_iUnion₂.mpr ⟨r, Nat.lt_succ_iff.mp hlt, hrij⟩
        exact walkPattern_mono Set.subset_union_left (Nat.le_succ p) hp
      · exact walkPattern_mono_set Set.subset_union_right (p + 1) hrij

/-- When every diagonal entry of `T` is nonzero, `T.sparsityPattern` splits as the union of the
diagonal pattern and `(jacobiIterMatrix T).sparsityPattern`. -/
theorem sparsityPattern_eq_diagonal_union_jacobiIterMatrix {ι K : Type*}
    [Fintype ι] [DecidableEq ι] [Field K] {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) :
    T.sparsityPattern = Set.diagonal ι ∪ (jacobiIterMatrix T).sparsityPattern := by
  ext ⟨i, j⟩
  by_cases hij : i = j
  · subst hij
    simp [hdiag i]
  · simp [hij, jacobiIterMatrix_apply hdiag, hdiag i]

/-- When every diagonal entry of `T` is nonzero, `walkPattern T.sparsityPattern p` equals the
union over `r ≤ p` of `walkPattern (jacobiIterMatrix T).sparsityPattern r`. -/
theorem walkPattern_sparsityPattern_eq_iUnion {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) (p : ℕ) :
    walkPattern T.sparsityPattern p =
      ⋃ r ≤ p, walkPattern (jacobiIterMatrix T).sparsityPattern r := by
  rw [sparsityPattern_eq_diagonal_union_jacobiIterMatrix hdiag, walkPattern_diagonal_union]

end WalkPattern

/-! ### 2. Matrix power support containment and non-cancellation equalities -/

section PowerSupport

/-- Structural support upper bound for matrix powers: `(T ^ p).sparsityPattern ⊆ walkPattern
T.sparsityPattern p` over any semiring. -/
theorem sparsityPattern_pow_subset_walkPattern {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Semiring R] (T : Matrix ι ι R) :
    ∀ p : ℕ, (T ^ p).sparsityPattern ⊆ walkPattern T.sparsityPattern p
  | 0, ⟨i, j⟩ => fun hij ↦ by
    rw [mem_sparsityPattern_iff, pow_zero] at hij
    by_contra hne
    exact hij (one_apply_ne hne)
  | p + 1, ⟨i, j⟩ => fun hij ↦ by
    rw [mem_sparsityPattern_iff, pow_succ, _root_.Matrix.mul_apply] at hij
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
    exact ⟨l, sparsityPattern_pow_subset_walkPattern T p (left_ne_zero_of_mul hl),
      right_ne_zero_of_mul hl⟩

/-- Structural support upper bound for `jacobiApproxInv T (p + 1)` whenever every diagonal entry
of `T` is nonzero. -/
theorem sparsityPattern_jacobiApproxInv_succ_subset_walkPattern {ι K : Type*}
    [Fintype ι] [DecidableEq ι] [Field K] {T : Matrix ι ι K}
    (hdiag : ∀ i : ι, T i i ≠ 0) (p : ℕ) :
    (jacobiApproxInv T (p + 1)).sparsityPattern ⊆ walkPattern T.sparsityPattern p := by
  rw [walkPattern_sparsityPattern_eq_iUnion hdiag p]
  rintro ⟨i, j⟩ hij
  rw [mem_sparsityPattern_iff, jacobiApproxInv_def, diagPart_inv_eq_diagonal hdiag, mul_diagonal,
    _root_.Matrix.sum_apply] at hij
  obtain ⟨r, hr, hpow⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hij)
  rw [Finset.mem_range, Nat.lt_succ_iff] at hr
  exact Set.mem_iUnion₂.mpr ⟨r, hr, sparsityPattern_pow_subset_walkPattern _ r hpow⟩

private lemma pow_nonneg_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    ∀ k : ℕ, ∀ i j : ι, 0 ≤ (A ^ k) i j
  | 0, i, j => by
    rw [pow_zero]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  | k + 1, i, j => by
    rw [pow_succ, _root_.Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (pow_nonneg_of_nonneg hA k i l) (hA l j)

private lemma walkPattern_subset_sparsityPattern_pow_of_nonneg {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ∀ p : ℕ, walkPattern A.sparsityPattern p ⊆ (A ^ p).sparsityPattern
  | 0 => by simp
  | p + 1 => fun ⟨i, j⟩ ⟨l, hil, hlj⟩ ↦ by
    have hpow_il : 0 < (A ^ p) i l :=
      lt_of_le_of_ne (pow_nonneg_of_nonneg hA p i l)
        (Ne.symm (walkPattern_subset_sparsityPattern_pow_of_nonneg hA p hil))
    have hA_lj : 0 < A l j := lt_of_le_of_ne (hA l j) (Ne.symm (mem_sparsityPattern_iff.mp hlj))
    have hsum_pos : 0 < (A ^ (p + 1)) i j := by
      rw [pow_succ, _root_.Matrix.mul_apply]
      exact lt_of_lt_of_le (mul_pos hpow_il hA_lj)
        (Finset.single_le_sum (f := fun r ↦ (A ^ p) i r * A r j)
          (fun r _ ↦ mul_nonneg (pow_nonneg_of_nonneg hA p i r) (hA r j)) (Finset.mem_univ l))
    exact mem_sparsityPattern_iff.mpr hsum_pos.ne'

/-- For an entrywise nonnegative real matrix `T`, no cancellation occurs in `T ^ p`, so
`(T ^ p).sparsityPattern` equals `walkPattern T.sparsityPattern p`. -/
theorem sparsityPattern_pow_eq_walkPattern_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : ∀ i j : ι, 0 ≤ T i j) (p : ℕ) :
    (T ^ p).sparsityPattern = walkPattern T.sparsityPattern p :=
  Set.Subset.antisymm (sparsityPattern_pow_subset_walkPattern T p)
    (walkPattern_subset_sparsityPattern_pow_of_nonneg hT p)

end PowerSupport

end PaperLib.Matrix
