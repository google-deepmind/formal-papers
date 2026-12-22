module

public import PaperLib.Combinatorics.AlternatingSignMatrix.Basic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Matrix

import PaperLib.Geometry.Convex.MinkowskiCaratheodory
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IsLUB

/-!
# The Alternating Sign Matrix Polytope

This module develops the convex-geometric theory of the **alternating sign matrix polytope** of
order `n` (`Matrix.asmMatrixPolytope R n`), established independently by Behrend and Knight (2007)
and Striker (2009).

An `n × n` matrix `M` over a preordered additive commutative monoid with `1` belongs to the
alternating sign matrix polytope (`Matrix.IsASMPolytope M`) if all full row and column sums equal
`1` and all prefix and suffix partial row and column sums are nonnegative. Over an ordered additive
commutative group, this inequality description is equivalent to requiring full row and column sums
equal to `1` together with all prefix partial row and column sums lying in `[0, 1]`
(`Matrix.isASMPolytope_iff_prefix_in_unitInterval`).

Over `ℝ`, `Matrix.asmMatrixPolytope ℝ n` is a nonempty compact convex polytope whose set of extreme
points is precisely the set of real-cast `n × n` alternating sign matrices
(`Matrix.extremePoints_asmMatrixPolytope`), and therefore `Matrix.asmMatrixPolytope ℝ n` equals the
convex hull of the `n × n` alternating sign matrices (`Matrix.asmMatrixPolytope_eq_convexHull`).
For `n ≤ 2` it coincides with the Birkhoff polytope `doublyStochastic ℝ (Fin n)`, whereas for every
`n ≥ 3` it strictly contains `doublyStochastic ℝ (Fin n)`
(`Matrix.asmMatrixPolytope_eq_doublyStochastic_iff`).

## Main declarations

* `Matrix.IsASMPolytope`, `Matrix.asmMatrixPolytope`, `Matrix.isASMPolytope_def`,
  `Matrix.asmMatrixPolytope_def`, `Matrix.mem_asmMatrixPolytope_iff`: H-representation of the
  alternating sign matrix polytope over general ordered/preordered scalars.
* `Matrix.isASMPolytope_iff_prefix_in_unitInterval`: equivalence between prefix/suffix partial sum
  nonnegativity and `[0, 1]` prefix partial sum bounds under unit full row and column sums.
* `Matrix.IsASMPolytope.neg_one_le_entry`, `Matrix.IsASMPolytope.entry_le_one`,
  `Matrix.IsASMPolytope.first_row_nonneg`, `Matrix.IsASMPolytope.last_row_nonneg`,
  `Matrix.IsASMPolytope.first_col_nonneg`, `Matrix.IsASMPolytope.last_col_nonneg`: entrywise
  `[-1, 1]` bounds and boundary nonnegativity.
* `Matrix.transpose_mem_asmMatrixPolytope`, `Matrix.submatrix_rev_id_mem_asmMatrixPolytope`,
  `Matrix.submatrix_id_rev_mem_asmMatrixPolytope`,
  `Matrix.mem_asmMatrixPolytope_of_mem_doublyStochastic`,
  `Matrix.doublyStochastic_subset_asmMatrixPolytope`,
  `Matrix.asmMatrixPolytope_eq_doublyStochastic_of_le_two`,
  `AlternatingSignMatrix.mapCast`, `AlternatingSignMatrix.toRealMatrix`,
  `AlternatingSignMatrix.mapCast_mem_asmMatrixPolytope`, `Matrix.convex_asmMatrixPolytope`,
  `Matrix.isClosed_asmMatrixPolytope`, `Matrix.isCompact_asmMatrixPolytope`: dihedral symmetries,
  Birkhoff polytope containment, ASM embedding, convexity, and compactness.
* `Matrix.extremePoints_asmMatrixPolytope`: the extreme points of `Matrix.asmMatrixPolytope ℝ n` are
  the real-cast `n × n` alternating sign matrices (proved via a corner-sum fractional level-set
  perturbation).
* `Matrix.asmMatrixPolytope_eq_convexHull`, `Matrix.exists_weights_of_mem_asmMatrixPolytope`:
  V-representation of `Matrix.asmMatrixPolytope ℝ n` as the convex hull of the `n × n` alternating
  sign matrices.
* `Matrix.doublyStochastic_ssubset_asmMatrixPolytope`,
  `Matrix.asmMatrixPolytope_eq_doublyStochastic_iff`, `Matrix.uniformThree_mem_asmMatrixPolytope`,
  `Matrix.nonStochasticInteriorThree`: strict containment for `n ≥ 3` and explicit `3 × 3` interior
  fractional witnesses.

## References

* Cian O'Brien, *Weighted Projections of Alternating Sign Matrices: Latin-Like Squares and the
  ASM Polytope*, arXiv:2212.11676 (2022) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. H-Representation, Interval Equivalence, Entry Bounds, and Symmetries -/

namespace Matrix

section Preorder

variable {n : ℕ} {R : Type*} [AddCommMonoid R] [One R] [Preorder R]

/-- An `n × n` matrix `M` belongs to the **alternating sign matrix polytope**
(`Matrix.IsASMPolytope M`) if all full row and column sums equal `1` and all prefix and suffix
partial row and column sums are nonnegative. -/
def IsASMPolytope (M : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i : Fin n, ∑ j : Fin n, M i j = 1) ∧
  (∀ j : Fin n, ∑ i : Fin n, M i j = 1) ∧
  ((∀ i j : Fin n, 0 ≤ ∑ j' : Fin n with j' ≤ j, M i j') ∧
    (∀ i j : Fin n, 0 ≤ ∑ j' : Fin n with j ≤ j', M i j')) ∧
  ((∀ i j : Fin n, 0 ≤ ∑ i' : Fin n with i' ≤ i, M i' j) ∧
    (∀ i j : Fin n, 0 ≤ ∑ i' : Fin n with i ≤ i', M i' j))

theorem isASMPolytope_def (M : Matrix (Fin n) (Fin n) R) :
    M.IsASMPolytope ↔
      (∀ i : Fin n, ∑ j : Fin n, M i j = 1) ∧
      (∀ j : Fin n, ∑ i : Fin n, M i j = 1) ∧
      ((∀ i j : Fin n, 0 ≤ ∑ j' : Fin n with j' ≤ j, M i j') ∧
        (∀ i j : Fin n, 0 ≤ ∑ j' : Fin n with j ≤ j', M i j')) ∧
      ((∀ i j : Fin n, 0 ≤ ∑ i' : Fin n with i' ≤ i, M i' j) ∧
        (∀ i j : Fin n, 0 ≤ ∑ i' : Fin n with i ≤ i', M i' j)) :=
  Iff.rfl

variable (R) in
/-- The **alternating sign matrix polytope** of order `n` over `R`, defined by its linear equality
and partial-sum nonnegativity constraints. -/
def asmMatrixPolytope (n : ℕ) : Set (Matrix (Fin n) (Fin n) R) :=
  {M | M.IsASMPolytope}

variable (R) in
theorem asmMatrixPolytope_def (n : ℕ) :
    asmMatrixPolytope R n = {M : Matrix (Fin n) (Fin n) R | M.IsASMPolytope} := by
  rfl

@[simp, grind =]
theorem mem_asmMatrixPolytope_iff {M : Matrix (Fin n) (Fin n) R} :
    M ∈ asmMatrixPolytope R n ↔ M.IsASMPolytope :=
  Iff.rfl

namespace IsASMPolytope

/-- Every row of a matrix in the ASM polytope sums to `1`. -/
theorem rowSum_eq_one {M : Matrix (Fin n) (Fin n) R} (h : M.IsASMPolytope) (i : Fin n) :
    ∑ j : Fin n, M i j = 1 :=
  h.1 i

/-- Every column of a matrix in the ASM polytope sums to `1`. -/
theorem colSum_eq_one {M : Matrix (Fin n) (Fin n) R} (h : M.IsASMPolytope) (j : Fin n) :
    ∑ i : Fin n, M i j = 1 :=
  h.2.1 j

/-- Every prefix partial row sum of a matrix in the ASM polytope is nonnegative. -/
theorem prefixRowSum_nonneg {M : Matrix (Fin n) (Fin n) R} (h : M.IsASMPolytope) (i j : Fin n) :
    0 ≤ ∑ j' : Fin n with j' ≤ j, M i j' :=
  h.2.2.1.1 i j

/-- Every suffix partial row sum of a matrix in the ASM polytope is nonnegative. -/
theorem suffixRowSum_nonneg {M : Matrix (Fin n) (Fin n) R} (h : M.IsASMPolytope) (i j : Fin n) :
    0 ≤ ∑ j' : Fin n with j ≤ j', M i j' :=
  h.2.2.1.2 i j

/-- Every prefix partial column sum of a matrix in the ASM polytope is nonnegative. -/
theorem prefixColSum_nonneg {M : Matrix (Fin n) (Fin n) R} (h : M.IsASMPolytope) (i j : Fin n) :
    0 ≤ ∑ i' : Fin n with i' ≤ i, M i' j :=
  h.2.2.2.1 i j

/-- Every suffix partial column sum of a matrix in the ASM polytope is nonnegative. -/
theorem suffixColSum_nonneg {M : Matrix (Fin n) (Fin n) R} (h : M.IsASMPolytope) (i j : Fin n) :
    0 ≤ ∑ i' : Fin n with i ≤ i', M i' j :=
  h.2.2.2.2 i j

/-- Every entry in the first row of a matrix in the ASM polytope is nonnegative. -/
theorem first_row_nonneg {m : ℕ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) R}
    (h : M.IsASMPolytope) (j : Fin (m + 1)) : 0 ≤ M 0 j := by
  have hset : Finset.univ.filter (fun i' : Fin (m + 1) ↦ i' ≤ 0) = {0} := by
    ext i'; simp
  have hp := h.prefixColSum_nonneg 0 j
  rwa [hset, Finset.sum_singleton] at hp

/-- Every entry in the last row of a matrix in the ASM polytope is nonnegative. -/
theorem last_row_nonneg {m : ℕ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) R}
    (h : M.IsASMPolytope) (j : Fin (m + 1)) : 0 ≤ M (Fin.last m) j := by
  have hset : Finset.univ.filter (fun i' : Fin (m + 1) ↦ Fin.last m ≤ i') = {Fin.last m} := by
    ext i'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hi ↦ le_antisymm (Fin.le_last i') hi, fun hi ↦ hi ▸ le_rfl⟩
  have hs := h.suffixColSum_nonneg (Fin.last m) j
  rwa [hset, Finset.sum_singleton] at hs

/-- Every entry in the first column of a matrix in the ASM polytope is nonnegative. -/
theorem first_col_nonneg {m : ℕ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) R}
    (h : M.IsASMPolytope) (i : Fin (m + 1)) : 0 ≤ M i 0 := by
  have hset : Finset.univ.filter (fun j' : Fin (m + 1) ↦ j' ≤ 0) = {0} := by
    ext j'; simp
  have hp := h.prefixRowSum_nonneg i 0
  rwa [hset, Finset.sum_singleton] at hp

/-- Every entry in the last column of a matrix in the ASM polytope is nonnegative. -/
theorem last_col_nonneg {m : ℕ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) R}
    (h : M.IsASMPolytope) (i : Fin (m + 1)) : 0 ≤ M i (Fin.last m) := by
  have hset : Finset.univ.filter (fun j' : Fin (m + 1) ↦ Fin.last m ≤ j') = {Fin.last m} := by
    ext j'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hj ↦ le_antisymm (Fin.le_last j') hj, fun hj ↦ hj ▸ le_rfl⟩
  have hs := h.suffixRowSum_nonneg i (Fin.last m)
  rwa [hset, Finset.sum_singleton] at hs

/-- Transposing a matrix preserves `Matrix.IsASMPolytope`. -/
theorem transpose {M : Matrix (Fin n) (Fin n) R} (h : M.IsASMPolytope) :
    Mᵀ.IsASMPolytope :=
  ⟨fun i ↦ h.colSum_eq_one i, fun j ↦ h.rowSum_eq_one j,
    ⟨fun i j ↦ h.prefixColSum_nonneg j i, fun i j ↦ h.suffixColSum_nonneg j i⟩,
    ⟨fun i j ↦ h.prefixRowSum_nonneg j i, fun i j ↦ h.suffixRowSum_nonneg j i⟩⟩

end IsASMPolytope

@[simp]
theorem isASMPolytope_transpose_iff (M : Matrix (Fin n) (Fin n) R) :
    Mᵀ.IsASMPolytope ↔ M.IsASMPolytope :=
  ⟨IsASMPolytope.transpose, IsASMPolytope.transpose⟩

/-- Matrix transposition preserves membership in `Matrix.asmMatrixPolytope R n`. -/
theorem transpose_mem_asmMatrixPolytope {M : Matrix (Fin n) (Fin n) R}
    (h : M ∈ asmMatrixPolytope R n) : Mᵀ ∈ asmMatrixPolytope R n :=
  h.transpose

/-- A transpose matrix belongs to `Matrix.asmMatrixPolytope R n` if and only if the original
matrix does. -/
theorem transpose_mem_asmMatrixPolytope_iff (M : Matrix (Fin n) (Fin n) R) :
    Mᵀ ∈ asmMatrixPolytope R n ↔ M ∈ asmMatrixPolytope R n :=
  isASMPolytope_transpose_iff M

private theorem sum_rev_le_eq_ge {m : ℕ} {G : Type*} [AddCommMonoid G] (v : Fin m → G)
    (j : Fin m) :
    (∑ k : Fin m with k ≤ j, v k.rev) = ∑ k : Fin m with j.rev ≤ k, v k := by
  refine Finset.sum_bij (fun k _ ↦ k.rev) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun k hk ↦ ⟨k.rev, ?_, Fin.rev_rev k⟩) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact Fin.rev_le_rev.mpr hk
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    simpa only [Fin.rev_rev] using Fin.rev_le_rev.mpr hk

private theorem sum_rev_ge_eq_le {m : ℕ} {G : Type*} [AddCommMonoid G] (v : Fin m → G)
    (j : Fin m) :
    (∑ k : Fin m with j ≤ k, v k.rev) = ∑ k : Fin m with k ≤ j.rev, v k := by
  simpa only [Fin.rev_rev] using (sum_rev_le_eq_ge (fun k ↦ v k.rev) j.rev).symm

/-- Reversing the order of rows (`i ↦ i.rev`) preserves `Matrix.IsASMPolytope`. -/
theorem IsASMPolytope.submatrix_rev_id {M : Matrix (Fin n) (Fin n) R} (h : M.IsASMPolytope) :
    (M.submatrix Fin.rev id).IsASMPolytope := by
  refine ⟨fun i ↦ h.rowSum_eq_one i.rev, fun j ↦ ?_,
    ⟨fun i j ↦ h.prefixRowSum_nonneg i.rev j, fun i j ↦ h.suffixRowSum_nonneg i.rev j⟩,
    ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩⟩
  · simp only [submatrix_apply, id_eq]
    exact (Equiv.sum_comp Fin.revPerm (fun i ↦ M i j)).trans (h.colSum_eq_one j)
  · simp only [submatrix_apply, id_eq]
    rw [sum_rev_le_eq_ge (fun i' ↦ M i' j) i]
    exact h.suffixColSum_nonneg i.rev j
  · simp only [submatrix_apply, id_eq]
    rw [sum_rev_ge_eq_le (fun i' ↦ M i' j) i]
    exact h.prefixColSum_nonneg i.rev j

/-- Reversing the order of columns (`j ↦ j.rev`) preserves `Matrix.IsASMPolytope`. -/
theorem IsASMPolytope.submatrix_id_rev {M : Matrix (Fin n) (Fin n) R} (h : M.IsASMPolytope) :
    (M.submatrix id Fin.rev).IsASMPolytope := by
  have ht : (M.submatrix id Fin.rev)ᵀ = Mᵀ.submatrix Fin.rev id := rfl
  rw [← isASMPolytope_transpose_iff, ht]
  exact h.transpose.submatrix_rev_id

/-- Reversing the order of rows (`i ↦ i.rev`) preserves membership in
`Matrix.asmMatrixPolytope R n`. -/
theorem submatrix_rev_id_mem_asmMatrixPolytope {M : Matrix (Fin n) (Fin n) R}
    (h : M ∈ asmMatrixPolytope R n) : M.submatrix Fin.rev id ∈ asmMatrixPolytope R n :=
  h.submatrix_rev_id

/-- Reversing the order of columns (`j ↦ j.rev`) preserves membership in
`Matrix.asmMatrixPolytope R n`. -/
theorem submatrix_id_rev_mem_asmMatrixPolytope {M : Matrix (Fin n) (Fin n) R}
    (h : M ∈ asmMatrixPolytope R n) : M.submatrix id Fin.rev ∈ asmMatrixPolytope R n :=
  h.submatrix_id_rev

end Preorder

section OrderedAddCommGroup

variable {n : ℕ} {R : Type*} [AddCommGroup R] [One R] [PartialOrder R] [IsOrderedAddMonoid R]

private theorem sum_le_add_sum_gt {m : ℕ} {G : Type*} [AddCommMonoid G]
    (v : Fin m → G) (j : Fin m) :
    (∑ k : Fin m with k ≤ j, v k) + (∑ k : Fin m with j < k, v k) = ∑ k : Fin m, v k := by
  rw [← Finset.sum_union]
  · congr 1; ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
      Fin.lt_def, iff_true]
    exact le_or_gt k.val j.val
  · rw [Finset.disjoint_filter]
    exact fun _ _ h1 h2 ↦ not_lt_of_ge h1 h2

private theorem prefix_suffix_nonneg_iff_prefix_in_Icc (v : Fin n → R)
    (htot : ∑ k : Fin n, v k = 1) :
    ((∀ j : Fin n, 0 ≤ ∑ k : Fin n with k ≤ j, v k) ∧
      (∀ j : Fin n, 0 ≤ ∑ k : Fin n with j ≤ k, v k)) ↔
      (∀ j : Fin n, 0 ≤ (∑ k : Fin n with k ≤ j, v k) ∧
        (∑ k : Fin n with k ≤ j, v k) ≤ 1) := by
  constructor
  · rintro ⟨hpref, hsuff⟩ j
    refine ⟨hpref j, ?_⟩
    by_cases hj : j.val + 1 = n
    · have hset : Finset.univ.filter (fun k : Fin n ↦ k ≤ j) = Finset.univ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, iff_true]
        omega
      rw [hset, htot]
    · let j' : Fin n := ⟨j.val + 1, by omega⟩
      have hset : Finset.univ.filter (fun k : Fin n ↦ j < k) =
          Finset.univ.filter (fun k : Fin n ↦ j' ≤ k) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def, j']
        omega
      have hadd := sum_le_add_sum_gt v j
      rw [hset, htot] at hadd
      exact le_of_add_le_of_nonneg_left hadd.le (hsuff j')
  · intro hbnd
    refine ⟨fun j ↦ (hbnd j).1, fun j ↦ ?_⟩
    by_cases hj : j.val = 0
    · have hset : Finset.univ.filter (fun k : Fin n ↦ j ≤ k) = Finset.univ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, iff_true]
        omega
      rw [hset, htot]
      exact (hbnd j).1.trans (hbnd j).2
    · let j' : Fin n := ⟨j.val - 1, by omega⟩
      have hset : Finset.univ.filter (fun k : Fin n ↦ j ≤ k) =
          Finset.univ.filter (fun k : Fin n ↦ j' < k) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def, j']
        omega
      have hadd := sum_le_add_sum_gt v j'
      rw [← hset, htot] at hadd
      have heq : (∑ k : Fin n with j ≤ k, v k) = 1 - ∑ k : Fin n with k ≤ j', v k :=
        eq_sub_of_add_eq' hadd
      rw [heq]
      exact sub_nonneg.mpr (hbnd j').2

/-- Over an ordered additive commutative group, `M.IsASMPolytope` holds if and only if all full row
and column sums equal `1` and all prefix partial row and column sums lie in `[0, 1]`. -/
theorem isASMPolytope_iff_prefix_in_unitInterval (M : Matrix (Fin n) (Fin n) R) :
    M.IsASMPolytope ↔
      (∀ i : Fin n, ∑ j : Fin n, M i j = 1) ∧
      (∀ j : Fin n, ∑ i : Fin n, M i j = 1) ∧
      (∀ i j : Fin n, 0 ≤ (∑ j' : Fin n with j' ≤ j, M i j') ∧
        (∑ j' : Fin n with j' ≤ j, M i j') ≤ 1) ∧
      (∀ i j : Fin n, 0 ≤ (∑ i' : Fin n with i' ≤ i, M i' j) ∧
        (∑ i' : Fin n with i' ≤ i, M i' j) ≤ 1) := by
  rw [isASMPolytope_def]
  refine and_congr_right fun hrow ↦ and_congr_right fun hcol ↦ and_congr ?_ ?_
  · rw [← forall_and]
    exact forall_congr' fun i ↦ prefix_suffix_nonneg_iff_prefix_in_Icc (M i) (hrow i)
  · have hswap1 : ((∀ i j : Fin n, 0 ≤ ∑ i' : Fin n with i' ≤ i, M i' j) ∧
        (∀ i j : Fin n, 0 ≤ ∑ i' : Fin n with i ≤ i', M i' j)) ↔
        ∀ j : Fin n, (∀ i : Fin n, 0 ≤ ∑ i' : Fin n with i' ≤ i, M i' j) ∧
          (∀ i : Fin n, 0 ≤ ∑ i' : Fin n with i ≤ i', M i' j) :=
      ⟨fun ⟨h1, h2⟩ j ↦ ⟨fun i ↦ h1 i j, fun i ↦ h2 i j⟩,
        fun h ↦ ⟨fun i j ↦ (h j).1 i, fun i j ↦ (h j).2 i⟩⟩
    have hswap2 : (∀ i j : Fin n, 0 ≤ (∑ i' : Fin n with i' ≤ i, M i' j) ∧
        (∑ i' : Fin n with i' ≤ i, M i' j) ≤ 1) ↔
        ∀ j i : Fin n, 0 ≤ (∑ i' : Fin n with i' ≤ i, M i' j) ∧
          (∑ i' : Fin n with i' ≤ i, M i' j) ≤ 1 := forall_comm
    rw [hswap1, hswap2]
    exact forall_congr' fun j ↦
      prefix_suffix_nonneg_iff_prefix_in_Icc (fun i ↦ M i j) (hcol j)

namespace IsASMPolytope

/-- Every prefix partial row sum of a matrix in the ASM polytope is at most `1`. -/
theorem prefixRowSum_le_one {M : Matrix (Fin n) (Fin n) R} (h : M.IsASMPolytope) (i j : Fin n) :
    (∑ j' : Fin n with j' ≤ j, M i j') ≤ 1 :=
  (((isASMPolytope_iff_prefix_in_unitInterval M).mp h).2.2.1 i j).2

/-- Every suffix partial row sum of a matrix in the ASM polytope is at most `1`. -/
theorem suffixRowSum_le_one {M : Matrix (Fin n) (Fin n) R} (h : M.IsASMPolytope) (i j : Fin n) :
    (∑ j' : Fin n with j ≤ j', M i j') ≤ 1 := by
  have hr := h.submatrix_id_rev.prefixRowSum_le_one i j.rev
  simpa only [submatrix_apply, id_eq, sum_rev_le_eq_ge, Fin.rev_rev] using hr

/-- Every prefix partial column sum of a matrix in the ASM polytope is at most `1`. -/
theorem prefixColSum_le_one {M : Matrix (Fin n) (Fin n) R} (h : M.IsASMPolytope) (i j : Fin n) :
    (∑ i' : Fin n with i' ≤ i, M i' j) ≤ 1 :=
  (((isASMPolytope_iff_prefix_in_unitInterval M).mp h).2.2.2 i j).2

/-- Every suffix partial column sum of a matrix in the ASM polytope is at most `1`. -/
theorem suffixColSum_le_one {M : Matrix (Fin n) (Fin n) R} (h : M.IsASMPolytope) (i j : Fin n) :
    (∑ i' : Fin n with i ≤ i', M i' j) ≤ 1 :=
  h.transpose.suffixRowSum_le_one j i

private theorem entry_eq_prefixSum_sub {m : ℕ} {G : Type*} [AddCommGroup G] (v : Fin m → G)
    (j : Fin m) (hj : j.val ≠ 0) :
    v j = (∑ j' : Fin m with j' ≤ j, v j') -
      (∑ j' : Fin m with j' ≤ ⟨j.val - 1, by omega⟩, v j') := by
  let j₀ : Fin m := ⟨j.val - 1, by omega⟩
  have hset : Finset.univ.filter (fun j' : Fin m ↦ j' ≤ j) =
      insert j (Finset.univ.filter (fun j' : Fin m ↦ j' ≤ j₀)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
      Fin.le_def, j₀]
    omega
  have hnotmem : j ∉ Finset.univ.filter (fun j' : Fin m ↦ j' ≤ j₀) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, j₀]; omega
  rw [hset, Finset.sum_insert hnotmem, add_sub_cancel_right]

/-- Every entry of a matrix in the ASM polytope is at least `-1`. -/
theorem neg_one_le_entry {M : Matrix (Fin n) (Fin n) R} (h : M.IsASMPolytope) (i j : Fin n) :
    -1 ≤ M i j := by
  by_cases hj : j.val = 0
  · have hset : Finset.univ.filter (fun j' : Fin n ↦ j' ≤ j) = {j} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, Fin.le_def]; omega
    have hp0 := h.prefixRowSum_nonneg i j
    have hp1 := h.prefixRowSum_le_one i j
    rw [hset, Finset.sum_singleton] at hp0 hp1
    have h01 : (0 : R) ≤ 1 := hp0.trans hp1
    exact (neg_nonpos.mpr h01).trans hp0
  · have heq : M i j = (∑ j' : Fin n with j' ≤ j, M i j') -
        (∑ j' : Fin n with j' ≤ ⟨j.val - 1, by omega⟩, M i j') :=
      entry_eq_prefixSum_sub (fun j' ↦ M i j') j hj
    rw [heq]
    simpa only [zero_sub] using
      sub_le_sub (h.prefixRowSum_nonneg i j) (h.prefixRowSum_le_one i ⟨j.val - 1, by omega⟩)

/-- Every entry of a matrix in the ASM polytope is at most `1`. -/
theorem entry_le_one {M : Matrix (Fin n) (Fin n) R} (h : M.IsASMPolytope) (i j : Fin n) :
    M i j ≤ 1 := by
  by_cases hj : j.val = 0
  · have hset : Finset.univ.filter (fun j' : Fin n ↦ j' ≤ j) = {j} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, Fin.le_def]; omega
    have hp1 := h.prefixRowSum_le_one i j
    rwa [hset, Finset.sum_singleton] at hp1
  · have heq : M i j = (∑ j' : Fin n with j' ≤ j, M i j') -
        (∑ j' : Fin n with j' ≤ ⟨j.val - 1, by omega⟩, M i j') :=
      entry_eq_prefixSum_sub (fun j' ↦ M i j') j hj
    rw [heq]
    simpa only [sub_zero] using
      sub_le_sub (h.prefixRowSum_le_one i j) (h.prefixRowSum_nonneg i ⟨j.val - 1, by omega⟩)

/-- Every entry of a matrix in the ASM polytope lies in `Set.Icc (-1) 1`. -/
theorem entry_mem_Icc {M : Matrix (Fin n) (Fin n) R} (h : M.IsASMPolytope) (i j : Fin n) :
    M i j ∈ Set.Icc (-1 : R) 1 :=
  ⟨h.neg_one_le_entry i j, h.entry_le_one i j⟩

end IsASMPolytope

end OrderedAddCommGroup

section DoublyStochastic

variable {n : ℕ} {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]

/-- Every doubly stochastic matrix belongs to the ASM polytope. -/
theorem IsASMPolytope.of_mem_doublyStochastic {M : Matrix (Fin n) (Fin n) R}
    (hM : M ∈ doublyStochastic R (Fin n)) : M.IsASMPolytope :=
  ⟨sum_row_of_mem_doublyStochastic hM, sum_col_of_mem_doublyStochastic hM,
    ⟨fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ nonneg_of_mem_doublyStochastic hM,
      fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ nonneg_of_mem_doublyStochastic hM⟩,
    ⟨fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ nonneg_of_mem_doublyStochastic hM,
      fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ nonneg_of_mem_doublyStochastic hM⟩⟩

/-- Every doubly stochastic `n × n` matrix belongs to `Matrix.asmMatrixPolytope R n`. -/
theorem mem_asmMatrixPolytope_of_mem_doublyStochastic {M : Matrix (Fin n) (Fin n) R}
    (hM : M ∈ doublyStochastic R (Fin n)) : M ∈ asmMatrixPolytope R n :=
  IsASMPolytope.of_mem_doublyStochastic hM

variable (R) in
/-- The Birkhoff polytope `doublyStochastic R (Fin n)` is contained in
`Matrix.asmMatrixPolytope R n`. -/
theorem doublyStochastic_subset_asmMatrixPolytope (n : ℕ) :
    (doublyStochastic R (Fin n) : Set (Matrix (Fin n) (Fin n) R)) ⊆ asmMatrixPolytope R n :=
  fun _ hM ↦ mem_asmMatrixPolytope_of_mem_doublyStochastic hM

variable (R) in
/-- For `n ≤ 2`, every entry lies on the matrix boundary, so `Matrix.asmMatrixPolytope R n`
coincides with the doubly stochastic matrices `doublyStochastic R (Fin n)`. -/
theorem asmMatrixPolytope_eq_doublyStochastic_of_le_two {n : ℕ} (hn : n ≤ 2) :
    asmMatrixPolytope R n = (doublyStochastic R (Fin n) : Set (Matrix (Fin n) (Fin n) R)) := by
  refine Set.Subset.antisymm (fun M hM ↦ ?_) (doublyStochastic_subset_asmMatrixPolytope R n)
  rw [SetLike.mem_coe, mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, hM.rowSum_eq_one, hM.colSum_eq_one⟩
  rcases n with _ | m
  · exact Fin.elim0 i
  · by_cases hi0 : i.val = 0
    · obtain rfl : i = 0 := Fin.ext hi0
      exact hM.first_row_nonneg j
    · obtain rfl : i = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
      exact hM.last_row_nonneg j

end DoublyStochastic

end Matrix

/-! ### 2. Embedding of Alternating Sign Matrices into the Polytope -/

namespace AlternatingSignMatrix

/-- Casts an `n × n` alternating sign matrix entrywise into a ring or additive group with one `R`.
-/
def mapCast (R : Type*) [AddGroupWithOne R] {n : ℕ} (A : AlternatingSignMatrix n) :
    Matrix (Fin n) (Fin n) R :=
  A.toMatrix.map Int.cast

theorem mapCast_def (R : Type*) [AddGroupWithOne R] {n : ℕ} (A : AlternatingSignMatrix n) :
    A.mapCast R = A.toMatrix.map (Int.cast : ℤ → R) := by
  rfl

@[simp, grind =]
theorem mapCast_apply (R : Type*) [AddGroupWithOne R] {n : ℕ} (A : AlternatingSignMatrix n)
    (i j : Fin n) : A.mapCast R i j = (A i j : R) := by
  rfl

/-- Entrywise integer casting from `AlternatingSignMatrix n` into a characteristic-zero
`AddGroupWithOne` is injective. -/
theorem mapCast_injective (R : Type*) [AddGroupWithOne R] [CharZero R] (n : ℕ) :
    Function.Injective (mapCast R (n := n)) := by
  intro A B hAB
  ext i j
  exact Int.cast_injective (congr_fun (congr_fun hAB i) j)

/-- Every cast alternating sign matrix satisfies `Matrix.IsASMPolytope`. -/
theorem isASMPolytope_mapCast (R : Type*) [AddCommGroupWithOne R] [PartialOrder R]
    [IsOrderedAddMonoid R] [ZeroLEOneClass R] {n : ℕ} (A : AlternatingSignMatrix n) :
    (A.mapCast R).IsASMPolytope := by
  rw [Matrix.isASMPolytope_iff_prefix_in_unitInterval]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simpa only [mapCast_apply, ← Int.cast_sum, A.rowSum_eq_one i] using Int.cast_one
  · simpa only [mapCast_apply, ← Int.cast_sum, A.colSum_eq_one j] using Int.cast_one
  · simp only [mapCast_apply, ← Int.cast_sum]
    rcases A.partialRowSum_eq_zero_or_one i j with h0 | h1
    · rw [h0, Int.cast_zero]; exact ⟨le_rfl, zero_le_one⟩
    · rw [h1, Int.cast_one]; exact ⟨zero_le_one, le_rfl⟩
  · simp only [mapCast_apply, ← Int.cast_sum]
    rcases A.partialColSum_eq_zero_or_one i j with h0 | h1
    · rw [h0, Int.cast_zero]; exact ⟨le_rfl, zero_le_one⟩
    · rw [h1, Int.cast_one]; exact ⟨zero_le_one, le_rfl⟩

/-- Every cast alternating sign matrix belongs to `Matrix.asmMatrixPolytope R n`. -/
theorem mapCast_mem_asmMatrixPolytope (R : Type*) [AddCommGroupWithOne R] [PartialOrder R]
    [IsOrderedAddMonoid R] [ZeroLEOneClass R] {n : ℕ} (A : AlternatingSignMatrix n) :
    A.mapCast R ∈ Matrix.asmMatrixPolytope R n :=
  A.isASMPolytope_mapCast R

/-- Casts an `n × n` alternating sign matrix entrywise into `Matrix (Fin n) (Fin n) ℝ`. -/
def toRealMatrix {n : ℕ} (A : AlternatingSignMatrix n) : Matrix (Fin n) (Fin n) ℝ :=
  A.toMatrix.map Int.cast

theorem toRealMatrix_def {n : ℕ} (A : AlternatingSignMatrix n) :
    A.toRealMatrix = A.toMatrix.map (Int.cast : ℤ → ℝ) := by
  rfl

theorem toRealMatrix_eq_mapCast {n : ℕ} (A : AlternatingSignMatrix n) :
    A.toRealMatrix = A.mapCast ℝ := by
  rfl

@[simp, grind =]
theorem toRealMatrix_apply {n : ℕ} (A : AlternatingSignMatrix n) (i j : Fin n) :
    A.toRealMatrix i j = (A i j : ℝ) := by
  rfl

/-- Real matrix casting on `AlternatingSignMatrix n` is injective. -/
theorem toRealMatrix_injective (n : ℕ) : Function.Injective (toRealMatrix (n := n)) :=
  mapCast_injective ℝ n

/-- Every real-cast alternating sign matrix belongs to `Matrix.asmMatrixPolytope ℝ n`. -/
theorem toRealMatrix_mem_asmMatrixPolytope {n : ℕ} (A : AlternatingSignMatrix n) :
    A.toRealMatrix ∈ Matrix.asmMatrixPolytope ℝ n :=
  A.mapCast_mem_asmMatrixPolytope ℝ

end AlternatingSignMatrix

/-! ### 3. Convexity and Compactness over ℝ -/

namespace Matrix

/-- `Matrix.asmMatrixPolytope ℝ n` is convex over `ℝ`. -/
theorem convex_asmMatrixPolytope (n : ℕ) : Convex ℝ (asmMatrixPolytope ℝ n) := by
  intro X hX Y hY a b ha hb hab
  rw [mem_asmMatrixPolytope_iff, isASMPolytope_def]
  have hent : ∀ i j : Fin n, (a • X + b • Y) i j = a * X i j + b * Y i j := fun _ _ ↦ rfl
  simp_rw [hent, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine ⟨fun i ↦ by rw [hX.rowSum_eq_one i, hY.rowSum_eq_one i, mul_one, mul_one, hab],
    fun j ↦ by rw [hX.colSum_eq_one j, hY.colSum_eq_one j, mul_one, mul_one, hab],
    ⟨fun i j ↦ add_nonneg (mul_nonneg ha (hX.prefixRowSum_nonneg i j))
      (mul_nonneg hb (hY.prefixRowSum_nonneg i j)),
     fun i j ↦ add_nonneg (mul_nonneg ha (hX.suffixRowSum_nonneg i j))
      (mul_nonneg hb (hY.suffixRowSum_nonneg i j))⟩,
    ⟨fun i j ↦ add_nonneg (mul_nonneg ha (hX.prefixColSum_nonneg i j))
      (mul_nonneg hb (hY.prefixColSum_nonneg i j)),
     fun i j ↦ add_nonneg (mul_nonneg ha (hX.suffixColSum_nonneg i j))
      (mul_nonneg hb (hY.suffixColSum_nonneg i j))⟩⟩

private theorem continuous_finset_sum_matrix {n : ℕ} (s : Finset (Fin n))
    {f : Fin n → Matrix (Fin n) (Fin n) ℝ → ℝ} (hf : ∀ k ∈ s, Continuous (f k)) :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ∑ k ∈ s, f k M) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- `Matrix.asmMatrixPolytope ℝ n` is closed in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem isClosed_asmMatrixPolytope (n : ℕ) : IsClosed (asmMatrixPolytope ℝ n) := by
  have hcont_entry : ∀ i j : Fin n, Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) :=
    fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  have heq : asmMatrixPolytope ℝ n =
      (⋂ i : Fin n, {M | ∑ j : Fin n, M i j = 1}) ∩
      (⋂ j : Fin n, {M | ∑ i : Fin n, M i j = 1}) ∩
      ((⋂ i : Fin n, ⋂ j : Fin n, {M | 0 ≤ ∑ j' : Fin n with j' ≤ j, M i j'}) ∩
        (⋂ i : Fin n, ⋂ j : Fin n, {M | 0 ≤ ∑ j' : Fin n with j ≤ j', M i j'})) ∩
      ((⋂ i : Fin n, ⋂ j : Fin n, {M | 0 ≤ ∑ i' : Fin n with i' ≤ i, M i' j}) ∩
        (⋂ i : Fin n, ⋂ j : Fin n, {M | 0 ≤ ∑ i' : Fin n with i ≤ i', M i' j})) := by
    ext M
    simp only [mem_asmMatrixPolytope_iff, isASMPolytope_def, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
    tauto
  rw [heq]
  refine (((isClosed_iInter fun i ↦ isClosed_eq
      (continuous_finset_sum_matrix _ fun j _ ↦ hcont_entry i j) continuous_const).inter
    (isClosed_iInter fun j ↦ isClosed_eq
      (continuous_finset_sum_matrix _ fun i _ ↦ hcont_entry i j) continuous_const)).inter
    ((isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_le continuous_const
      (continuous_finset_sum_matrix _ fun j' _ ↦ hcont_entry i j')).inter
     (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_le continuous_const
      (continuous_finset_sum_matrix _ fun j' _ ↦ hcont_entry i j')))).inter
    ((isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_le continuous_const
      (continuous_finset_sum_matrix _ fun i' _ ↦ hcont_entry i' j)).inter
     (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_le continuous_const
      (continuous_finset_sum_matrix _ fun i' _ ↦ hcont_entry i' j)))

/-- `Matrix.asmMatrixPolytope ℝ n` is compact in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem isCompact_asmMatrixPolytope (n : ℕ) : IsCompact (asmMatrixPolytope ℝ n) := by
  let box : Set (Fin n → Fin n → ℝ) :=
    Set.pi Set.univ fun _ : Fin n ↦ Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  let hhomeo : Homeomorph (Fin n → Fin n → ℝ) (Matrix (Fin n) (Fin n) ℝ) :=
    { toEquiv := Matrix.of
      continuous_toFun := continuous_matrixOf.mpr continuous_id
      continuous_invFun := continuous_matrixOf.mp continuous_id }
  refine IsCompact.of_isClosed_subset (hbox.image hhomeo.continuous)
    (isClosed_asmMatrixPolytope n) ?_
  intro M hM
  refine ⟨hhomeo.symm M, ?_, hhomeo.apply_symm_apply M⟩
  intro i _ j _
  exact hM.entry_mem_Icc i j

/-- `Matrix.asmMatrixPolytope ℝ n` is nonempty (containing the `n × n` identity matrix). -/
theorem asmMatrixPolytope_nonempty (n : ℕ) : (asmMatrixPolytope ℝ n).Nonempty :=
  ⟨(AlternatingSignMatrix.ofPerm (1 : Equiv.Perm (Fin n))).toRealMatrix,
    (AlternatingSignMatrix.ofPerm 1).toRealMatrix_mem_asmMatrixPolytope⟩

end Matrix

/-! ### 4. Extreme Points and Convex Hull (Behrend–Knight and Striker) -/

namespace Matrix

section CornerSumPotential

private def finDiff {n : ℕ} {G : Type*} [AddCommGroup G] (f : Fin n → G) (k : Fin n) : G :=
  if hk : k.val = 0 then f k else f k - f ⟨k.val - 1, by omega⟩

private theorem sum_le_finDiff {n : ℕ} {G : Type*} [AddCommGroup G] (f : Fin n → G) (j : Fin n) :
    (∑ k : Fin n with k ≤ j, finDiff f k) = f j := by
  obtain ⟨m, hm⟩ := j
  induction m with
  | zero =>
    have hset : Finset.univ.filter (fun k : Fin n ↦ k ≤ ⟨0, hm⟩) = {⟨0, hm⟩} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        Fin.le_def]
      omega
    rw [hset, Finset.sum_singleton]
    simp [finDiff]
  | succ m ih =>
    let j₀ : Fin n := ⟨m, by omega⟩
    have hset : Finset.univ.filter (fun k : Fin n ↦ k ≤ ⟨m + 1, hm⟩) =
        insert ⟨m + 1, hm⟩ (Finset.univ.filter (fun k : Fin n ↦ k ≤ j₀)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
        Fin.le_def, j₀]
      omega
    have hnotmem : (⟨m + 1, hm⟩ : Fin n) ∉ Finset.univ.filter (fun k : Fin n ↦ k ≤ j₀) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, j₀]; omega
    rw [hset, Finset.sum_insert hnotmem, ih (by omega)]
    simp [finDiff]

private theorem finDiff_sum_le {n : ℕ} {G : Type*} [AddCommGroup G] (v : Fin n → G) (j : Fin n) :
    finDiff (fun k : Fin n ↦ ∑ k' : Fin n with k' ≤ k, v k') j = v j := by
  by_cases hj : j.val = 0
  · have hset : Finset.univ.filter (fun k' : Fin n ↦ k' ≤ j) = {j} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        Fin.le_def]
      omega
    simp [finDiff, hj, hset]
  · let j₀ : Fin n := ⟨j.val - 1, by omega⟩
    have hset : Finset.univ.filter (fun k' : Fin n ↦ k' ≤ j) =
        insert j (Finset.univ.filter (fun k' : Fin n ↦ k' ≤ j₀)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
        Fin.le_def, j₀]
      omega
    have hnotmem : j ∉ Finset.univ.filter (fun k' : Fin n ↦ k' ≤ j₀) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, j₀]; omega
    simp only [finDiff, hj, ↓reduceDIte]
    rw [hset, Finset.sum_insert hnotmem]
    exact add_sub_cancel_right (v j) _

private theorem eq_of_prefixRowSum_eq {n : ℕ} {G : Type*} [AddCommGroup G]
    {X Y : Matrix (Fin n) (Fin n) G}
    (h : ∀ i j : Fin n,
      (∑ j' : Fin n with j' ≤ j, X i j') = ∑ j' : Fin n with j' ≤ j, Y i j') :
    X = Y := by
  ext i j
  rw [← finDiff_sum_le (X i) j, ← finDiff_sum_le (Y i) j]
  simp_rw [h i]

private theorem finDiff_comm {n : ℕ} {G : Type*} [AddCommGroup G] (U : Fin n → Fin n → G)
    (i j : Fin n) :
    finDiff (fun j' : Fin n ↦ finDiff (fun i' : Fin n ↦ U i' j') i) j =
      finDiff (fun i' : Fin n ↦ finDiff (fun j' : Fin n ↦ U i' j') j) i := by
  simp only [finDiff]
  split_ifs <;> abel

private theorem finDiff_intCast {n : ℕ} (f : Fin n → ℤ) (k : Fin n) :
    ((finDiff f k : ℤ) : ℝ) = finDiff (fun k' : Fin n ↦ (f k' : ℝ)) k := by
  simp only [finDiff]
  split_ifs <;> push_cast <;> rfl

private def mixedDiff {n : ℕ} {G : Type*} [AddCommGroup G] (U : Fin n → Fin n → G) :
    Matrix (Fin n) (Fin n) G :=
  Matrix.of fun i j ↦ finDiff (fun j' ↦ finDiff (fun i' ↦ U i' j') i) j

private def cornerSum {n : ℕ} {G : Type*} [AddCommMonoid G] (M : Matrix (Fin n) (Fin n) G)
    (i j : Fin n) : G :=
  ∑ i' : Fin n with i' ≤ i, ∑ j' : Fin n with j' ≤ j, M i' j'

private theorem prefixRowSum_mixedDiff {n : ℕ} {G : Type*} [AddCommGroup G]
    (U : Fin n → Fin n → G) (i j : Fin n) :
    (∑ j' : Fin n with j' ≤ j, mixedDiff U i j') = finDiff (fun i' ↦ U i' j) i := by
  simpa only [mixedDiff, of_apply] using sum_le_finDiff (fun j' ↦ finDiff (fun i' ↦ U i' j') i) j

private theorem prefixColSum_mixedDiff {n : ℕ} {G : Type*} [AddCommGroup G]
    (U : Fin n → Fin n → G) (i j : Fin n) :
    (∑ i' : Fin n with i' ≤ i, mixedDiff U i' j) = finDiff (fun j' ↦ U i j') j := by
  have hcomm : ∀ i' : Fin n, mixedDiff U i' j =
      finDiff (fun i'' ↦ finDiff (fun j' ↦ U i'' j') j) i' :=
    fun i' ↦ finDiff_comm U i' j
  simp_rw [hcomm]
  exact sum_le_finDiff (fun i'' ↦ finDiff (fun j' ↦ U i'' j') j) i

private theorem cornerSum_mixedDiff {n : ℕ} {G : Type*} [AddCommGroup G]
    (U : Fin n → Fin n → G) (i j : Fin n) :
    cornerSum (mixedDiff U) i j = U i j := by
  simp only [cornerSum, prefixRowSum_mixedDiff]
  exact sum_le_finDiff (fun i' ↦ U i' j) i

private theorem finDiff_cornerSum_row {n : ℕ} {G : Type*} [AddCommGroup G]
    (M : Matrix (Fin n) (Fin n) G) (i j : Fin n) :
    finDiff (fun i' ↦ cornerSum M i' j) i = ∑ j' : Fin n with j' ≤ j, M i j' :=
  finDiff_sum_le (fun i' ↦ ∑ j' : Fin n with j' ≤ j, M i' j') i

private theorem finDiff_cornerSum_col {n : ℕ} {G : Type*} [AddCommGroup G]
    (M : Matrix (Fin n) (Fin n) G) (i j : Fin n) :
    finDiff (fun j' ↦ cornerSum M i j') j = ∑ i' : Fin n with i' ≤ i, M i' j := by
  have hswap : (fun j' : Fin n ↦ cornerSum M i j') =
      fun j' : Fin n ↦ ∑ j'' : Fin n with j'' ≤ j', ∑ i' : Fin n with i' ≤ i, M i' j'' := by
    funext j'
    exact Finset.sum_comm
  rw [hswap]
  exact finDiff_sum_le (fun j'' ↦ ∑ i' : Fin n with i' ≤ i, M i' j'') j

private theorem mixedDiff_cornerSum {n : ℕ} {G : Type*} [AddCommGroup G]
    (M : Matrix (Fin n) (Fin n) G) : mixedDiff (cornerSum M) = M := by
  ext i j
  simp only [mixedDiff, of_apply, finDiff_cornerSum_row]
  exact finDiff_sum_le (M i) j

private noncomputable def nonIntInd {n : ℕ} (g : Fin n → ℝ) (k : Fin n) : ℝ := by
  classical
  exact if ∃ z : ℤ, g k = (z : ℝ) then 0 else 1

private theorem abs_finDiff_nonIntInd_le_one {n : ℕ} (g : Fin n → ℝ) (k : Fin n) :
    |finDiff (nonIntInd g) k| ≤ 1 := by
  classical
  have hbnd : ∀ m : Fin n, 0 ≤ nonIntInd g m ∧ nonIntInd g m ≤ 1 := by
    intro m; simp only [nonIntInd]; split_ifs <;> norm_num
  simp only [finDiff]
  split_ifs with hk
  · rw [abs_of_nonneg (hbnd k).1]; exact (hbnd k).2
  · rw [abs_le]
    exact ⟨by linarith [(hbnd k).1, (hbnd ⟨k.val - 1, by omega⟩).2],
      by linarith [(hbnd k).2, (hbnd ⟨k.val - 1, by omega⟩).1]⟩

private theorem finDiff_not_intCast_of_finDiff_nonIntInd_ne_zero {n : ℕ} (g : Fin n → ℝ)
    {k : Fin n} (hne : finDiff (nonIntInd g) k ≠ 0) (z : ℤ) :
    finDiff g k ≠ (z : ℝ) := by
  classical
  simp only [finDiff] at hne ⊢
  split_ifs at hne ⊢ with hk
  · intro hgk
    have hex : ∃ z' : ℤ, g k = (z' : ℝ) := ⟨z, hgk⟩
    exact hne (by simp [nonIntInd, hex])
  · intro hdiff
    let k₀ : Fin n := ⟨k.val - 1, by omega⟩
    by_cases h1 : ∃ z₁ : ℤ, g k = (z₁ : ℝ)
    · have h2 : ∃ z₂ : ℤ, g k₀ = (z₂ : ℝ) := by
        rcases h1 with ⟨z₁, hz₁⟩
        exact ⟨z₁ - z, by push_cast; linarith⟩
      exact hne (by simp [nonIntInd, k₀, h1, h2])
    · by_cases h2 : ∃ z₂ : ℤ, g k₀ = (z₂ : ℝ)
      · rcases h2 with ⟨z₂, hz₂⟩
        have h1' : ∃ z₁ : ℤ, g k = (z₁ : ℝ) :=
          ⟨z₂ + z, by push_cast; linarith⟩
        exact h1 h1'
      · exact hne (by simp [nonIntInd, k₀, h1, h2])

private noncomputable def unitSlack (x : ℝ) : ℝ := by
  classical
  exact if x = 0 ∨ x = 1 then 1 else min x (1 - x)

private theorem unitSlack_pos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 < unitSlack x := by
  classical
  simp only [unitSlack]
  split_ifs with h
  · norm_num
  · push Not at h
    exact lt_min (lt_of_le_of_ne hx0 h.1.symm) (sub_pos.mpr (lt_of_le_of_ne hx1 h.2))

private theorem perturbed_mem_Icc_of_le_unitSlack {x c d : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hd : |d| ≤ 1)
    (hc : |c| ≤ unitSlack x) (hint : d ≠ 0 → x ≠ 0 ∧ x ≠ 1) :
    0 ≤ x + c * d ∧ x + c * d ≤ 1 := by
  classical
  by_cases hd0 : d = 0
  · simp [hd0, hx0, hx1]
  · obtain ⟨hne0, hne1⟩ := hint hd0
    have hslack : unitSlack x = min x (1 - x) := by
      simp [unitSlack, hne0, hne1]
    rw [hslack, le_min_iff] at hc
    have hcd : |c * d| ≤ |c| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg c) hd
    obtain ⟨hcd_lo, hcd_hi⟩ := abs_le.mp hcd
    exact ⟨by linarith [hc.1], by linarith [hc.2]⟩

private theorem mem_range_asm_of_forall_cornerSum_int {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsASMPolytope) (hint : ∀ i j : Fin n, ∃ z : ℤ, cornerSum M i j = (z : ℝ)) :
    M ∈ Set.range (fun A : AlternatingSignMatrix n ↦ A.toMatrix.map (Int.cast : ℤ → ℝ)) := by
  choose Z hZ using hint
  let A₀ : Matrix (Fin n) (Fin n) ℤ := mixedDiff Z
  have hcast : A₀.map (Int.cast : ℤ → ℝ) = M := by
    ext i j
    have hZ1 : ∀ k' : Fin n,
        finDiff (fun k₁ : Fin n ↦ (Z k₁ k' : ℝ)) i = finDiff (fun k₁ ↦ cornerSum M k₁ k') i := by
      intro k'; congr 1; funext k₁; exact (hZ k₁ k').symm
    simp only [map_apply, A₀, mixedDiff, of_apply, finDiff_intCast, hZ1]
    exact congr_fun (congr_fun (mixedDiff_cornerSum M) i) j
  have hA₀ : A₀.IsAlternatingSign := by
    rw [isAlternatingSign_iff]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · have hlo : ((-1 : ℤ) : ℝ) ≤ (A₀ i j : ℝ) := by
        simpa [← hcast] using hM.neg_one_le_entry i j
      have hhi : (A₀ i j : ℝ) ≤ ((1 : ℤ) : ℝ) := by
        simpa [← hcast] using hM.entry_le_one i j
      have hlo' : -1 ≤ A₀ i j := Int.cast_le.mp hlo
      have hhi' : A₀ i j ≤ 1 := Int.cast_le.mp hhi
      omega
    · have hlo : ((0 : ℤ) : ℝ) ≤ ((∑ j' : Fin n with j' ≤ j, A₀ i j' : ℤ) : ℝ) := by
        simpa [Int.cast_sum, ← hcast] using hM.prefixRowSum_nonneg i j
      have hhi : ((∑ j' : Fin n with j' ≤ j, A₀ i j' : ℤ) : ℝ) ≤ ((1 : ℤ) : ℝ) := by
        simpa [Int.cast_sum, ← hcast] using hM.prefixRowSum_le_one i j
      have hlo' : 0 ≤ ∑ j' : Fin n with j' ≤ j, A₀ i j' := Int.cast_le.mp hlo
      have hhi' : (∑ j' : Fin n with j' ≤ j, A₀ i j') ≤ 1 := Int.cast_le.mp hhi
      omega
    · have hlo : ((0 : ℤ) : ℝ) ≤ ((∑ i' : Fin n with i' ≤ i, A₀ i' j : ℤ) : ℝ) := by
        simpa [Int.cast_sum, ← hcast] using hM.prefixColSum_nonneg i j
      have hhi : ((∑ i' : Fin n with i' ≤ i, A₀ i' j : ℤ) : ℝ) ≤ ((1 : ℤ) : ℝ) := by
        simpa [Int.cast_sum, ← hcast] using hM.prefixColSum_le_one i j
      have hlo' : 0 ≤ ∑ i' : Fin n with i' ≤ i, A₀ i' j := Int.cast_le.mp hlo
      have hhi' : (∑ i' : Fin n with i' ≤ i, A₀ i' j) ≤ 1 := Int.cast_le.mp hhi
      omega
    · apply Int.cast_injective (α := ℝ)
      simpa [Int.cast_sum, ← hcast] using hM.rowSum_eq_one i
    · apply Int.cast_injective (α := ℝ)
      simpa [Int.cast_sum, ← hcast] using hM.colSum_eq_one j
  exact ⟨⟨A₀, hA₀⟩, hcast⟩

private theorem exists_perturbation_of_cornerSum_not_int {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsASMPolytope) {i₀ j₀ : Fin n} (hnot : ¬ ∃ z : ℤ, cornerSum M i₀ j₀ = (z : ℝ)) :
    ∃ Δ : Matrix (Fin n) (Fin n) ℝ, Δ ≠ 0 ∧
      M + Δ ∈ asmMatrixPolytope ℝ n ∧ M - Δ ∈ asmMatrixPolytope ℝ n := by
  classical
  have hn_pos : 0 < n := Nat.zero_lt_of_lt i₀.isLt
  let U : Fin n → Fin n → ℝ := fun i j ↦ nonIntInd (fun i' ↦ cornerSum M i' j) i
  have hU_col : ∀ i j : Fin n, U i j = nonIntInd (fun j' ↦ cornerSum M i j') j :=
    fun _ _ ↦ rfl
  let Δ₀ : Matrix (Fin n) (Fin n) ℝ := mixedDiff U
  have hΔ₀_ne : Δ₀ ≠ 0 := by
    intro hzero
    have hc : cornerSum Δ₀ i₀ j₀ = 0 := by simp [hzero, cornerSum]
    rw [cornerSum_mixedDiff] at hc
    simp [U, nonIntInd, hnot] at hc
  have hU_last_row : ∀ i j : Fin n, i.val + 1 = n → U i j = 0 := by
    intro i j hi
    have hset : Finset.univ.filter (fun i' : Fin n ↦ i' ≤ i) = Finset.univ := by
      ext i'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, iff_true]
      omega
    have hcs : ∃ z : ℤ, cornerSum M i j = (z : ℝ) := by
      refine ⟨(Finset.univ.filter (fun j' : Fin n ↦ j' ≤ j)).card, ?_⟩
      have hcomm : (∑ i' : Fin n, ∑ j' : Fin n with j' ≤ j, M i' j') =
          ∑ j' : Fin n with j' ≤ j, ∑ i' : Fin n, M i' j' := Finset.sum_comm
      simp only [cornerSum, hset, hcomm, hM.colSum_eq_one]
      simp
    simp [U, nonIntInd, hcs]
  have hU_last_col : ∀ i j : Fin n, j.val + 1 = n → U i j = 0 := by
    intro i j hj
    have hset : Finset.univ.filter (fun j' : Fin n ↦ j' ≤ j) = Finset.univ := by
      ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, iff_true]
      omega
    have hcs : ∃ z : ℤ, cornerSum M i j = (z : ℝ) := by
      refine ⟨(Finset.univ.filter (fun i' : Fin n ↦ i' ≤ i)).card, ?_⟩
      simp [cornerSum, hset, hM.rowSum_eq_one]
    simp [U, nonIntInd, hcs]
  let last : Fin n := ⟨n - 1, by omega⟩
  have hlast_eq : last.val + 1 = n := by simp [last]; omega
  have hfilter_last : Finset.univ.filter (fun k : Fin n ↦ k ≤ last) = Finset.univ := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, last, iff_true]
    omega
  have hΔ₀_row : ∀ i : Fin n, ∑ j : Fin n, Δ₀ i j = 0 := by
    intro i
    rw [← hfilter_last]
    change (∑ j' : Fin n with j' ≤ last, mixedDiff U i j') = 0
    rw [prefixRowSum_mixedDiff]
    have hzero : (fun i' : Fin n ↦ U i' last) = fun _ ↦ 0 :=
      funext fun i' ↦ hU_last_col i' last hlast_eq
    rw [hzero]; simp [finDiff]
  have hΔ₀_col : ∀ j : Fin n, ∑ i : Fin n, Δ₀ i j = 0 := by
    intro j
    rw [← hfilter_last]
    change (∑ i' : Fin n with i' ≤ last, mixedDiff U i' j) = 0
    rw [prefixColSum_mixedDiff]
    have hzero : (fun j' : Fin n ↦ U last j') = fun _ ↦ 0 :=
      funext fun j' ↦ hU_last_row last j' hlast_eq
    rw [hzero]; simp [finDiff]
  let cellSlack : Fin n × Fin n → ℝ := fun p ↦
    min (unitSlack (∑ j' : Fin n with j' ≤ p.2, M p.1 j'))
      (unitSlack (∑ i' : Fin n with i' ≤ p.1, M i' p.2))
  let hne_univ : (Finset.univ : Finset (Fin n × Fin n)).Nonempty := ⟨(i₀, j₀), Finset.mem_univ _⟩
  let ε : ℝ := (1 / 2) * Finset.univ.inf' hne_univ cellSlack
  have hε_pos : 0 < ε := by
    refine mul_pos (by norm_num) ((Finset.lt_inf'_iff hne_univ).mpr fun p _ ↦ ?_)
    exact lt_min (unitSlack_pos (hM.prefixRowSum_nonneg p.1 p.2) (hM.prefixRowSum_le_one p.1 p.2))
      (unitSlack_pos (hM.prefixColSum_nonneg p.1 p.2) (hM.prefixColSum_le_one p.1 p.2))
  have hε_le : ∀ i j : Fin n, ε ≤ cellSlack (i, j) := by
    intro i j
    have hinf_le : Finset.univ.inf' hne_univ cellSlack ≤ cellSlack (i, j) :=
      Finset.inf'_le cellSlack (Finset.mem_univ (i, j))
    have hinf_pos : 0 ≤ cellSlack (i, j) := le_of_lt (lt_min
      (unitSlack_pos (hM.prefixRowSum_nonneg i j) (hM.prefixRowSum_le_one i j))
      (unitSlack_pos (hM.prefixColSum_nonneg i j) (hM.prefixColSum_le_one i j)))
    dsimp [ε]
    linarith
  have hmem_add : ∀ c : ℝ, |c| ≤ ε → M + c • Δ₀ ∈ asmMatrixPolytope ℝ n := by
    intro c hc
    rw [mem_asmMatrixPolytope_iff, isASMPolytope_iff_prefix_in_unitInterval]
    have hent : ∀ i j : Fin n, (M + c • Δ₀) i j = M i j + c * Δ₀ i j := fun _ _ ↦ rfl
    simp_rw [hent, Finset.sum_add_distrib, ← Finset.mul_sum]
    refine ⟨fun i ↦ by rw [hM.rowSum_eq_one i, hΔ₀_row i, mul_zero, add_zero],
      fun j ↦ by rw [hM.colSum_eq_one j, hΔ₀_col j, mul_zero, add_zero],
      fun i j ↦ ?_, fun i j ↦ ?_⟩
    · change 0 ≤ (∑ j' : Fin n with j' ≤ j, M i j') +
          c * (∑ j' : Fin n with j' ≤ j, mixedDiff U i j') ∧ _
      rw [prefixRowSum_mixedDiff]
      have hc_row : |c| ≤ unitSlack (∑ j' : Fin n with j' ≤ j, M i j') :=
        hc.trans ((hε_le i j).trans (min_le_left _ _))
      refine perturbed_mem_Icc_of_le_unitSlack (hM.prefixRowSum_nonneg i j)
        (hM.prefixRowSum_le_one i j) (abs_finDiff_nonIntInd_le_one _ i) hc_row fun hd ↦ ?_
      have hni := finDiff_not_intCast_of_finDiff_nonIntInd_ne_zero
        (fun i' ↦ cornerSum M i' j) hd
      rw [finDiff_cornerSum_row] at hni
      exact ⟨by simpa using hni 0, by simpa using hni 1⟩
    · change 0 ≤ (∑ i' : Fin n with i' ≤ i, M i' j) +
          c * (∑ i' : Fin n with i' ≤ i, mixedDiff U i' j) ∧ _
      rw [prefixColSum_mixedDiff]
      have hU_eq : (fun j' : Fin n ↦ U i j') = nonIntInd (fun j' ↦ cornerSum M i j') :=
        funext fun j' ↦ hU_col i j'
      rw [hU_eq]
      have hc_col : |c| ≤ unitSlack (∑ i' : Fin n with i' ≤ i, M i' j) :=
        hc.trans ((hε_le i j).trans (min_le_right _ _))
      refine perturbed_mem_Icc_of_le_unitSlack (hM.prefixColSum_nonneg i j)
        (hM.prefixColSum_le_one i j) (abs_finDiff_nonIntInd_le_one _ j) hc_col fun hd ↦ ?_
      have hni := finDiff_not_intCast_of_finDiff_nonIntInd_ne_zero
        (fun j' ↦ cornerSum M i j') hd
      rw [finDiff_cornerSum_col] at hni
      exact ⟨by simpa using hni 0, by simpa using hni 1⟩
  refine ⟨ε • Δ₀, smul_ne_zero hε_pos.ne' hΔ₀_ne, hmem_add ε (abs_of_pos hε_pos).le, ?_⟩
  simpa only [sub_eq_add_neg, neg_smul] using
    hmem_add (-ε) (by rw [abs_neg, abs_of_pos hε_pos])

end CornerSumPotential

end Matrix

namespace AlternatingSignMatrix

/-- Every real-cast `n × n` alternating sign matrix is an extreme point of
`Matrix.asmMatrixPolytope ℝ n`. -/
theorem toRealMatrix_mem_extremePoints_asmMatrixPolytope {n : ℕ} (A : AlternatingSignMatrix n) :
    A.toMatrix.map (Int.cast : ℤ → ℝ) ∈ (Matrix.asmMatrixPolytope ℝ n).extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]
  refine ⟨A.toRealMatrix_mem_asmMatrixPolytope, fun X hX Y hY hseg ↦ ?_⟩
  rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  apply Matrix.eq_of_prefixRowSum_eq
  intro i j
  have hmap : (∑ j' : Fin n with j' ≤ j, A.toMatrix.map (Int.cast : ℤ → ℝ) i j') =
      ∑ j' : Fin n with j' ≤ j, (A i j' : ℝ) := rfl
  rw [hmap]
  have hsum : a * (∑ j' : Fin n with j' ≤ j, X i j') + b * (∑ j' : Fin n with j' ≤ j, Y i j') =
      ∑ j' : Fin n with j' ≤ j, (A i j' : ℝ) := by
    have hentry : ∀ j' : Fin n, a * X i j' + b * Y i j' = (A i j' : ℝ) :=
      fun j' ↦ congr_fun (congr_fun hcomb i) j'
    simp_rw [← hentry, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hX0 := hX.prefixRowSum_nonneg i j
  have hX1 := hX.prefixRowSum_le_one i j
  have hY0 := hY.prefixRowSum_nonneg i j
  have hY1 := hY.prefixRowSum_le_one i j
  rcases A.partialRowSum_eq_zero_or_one i j with hA0 | hA1
  · have hA0' : (∑ j' : Fin n with j' ≤ j, (A i j' : ℝ)) = 0 := by
      simpa only [← Int.cast_sum, hA0] using Int.cast_zero
    have hX_eq : (∑ j' : Fin n with j' ≤ j, X i j') = 0 := by nlinarith
    exact hX_eq.trans hA0'.symm
  · have hA1' : (∑ j' : Fin n with j' ≤ j, (A i j' : ℝ)) = 1 := by
      simpa only [← Int.cast_sum, hA1] using Int.cast_one
    have hX_eq : (∑ j' : Fin n with j' ≤ j, X i j') = 1 := by nlinarith
    exact hX_eq.trans hA1'.symm

end AlternatingSignMatrix

namespace Matrix

/-- **Extreme points of the alternating sign matrix polytope** (Behrend–Knight 2007; Striker 2009):
the extreme points of `Matrix.asmMatrixPolytope ℝ n` are precisely the real-cast `n × n` alternating
sign matrices. -/
theorem extremePoints_asmMatrixPolytope (n : ℕ) :
    (asmMatrixPolytope ℝ n).extremePoints ℝ =
      Set.range (fun A : AlternatingSignMatrix n ↦ A.toMatrix.map (Int.cast : ℤ → ℝ)) := by
  refine Set.Subset.antisymm (fun M hM ↦ ?_) ?_
  · rw [mem_extremePoints_iff_left] at hM
    rcases hM with ⟨hMp, hextr⟩
    by_cases hint : ∀ i j : Fin n, ∃ z : ℤ, cornerSum M i j = (z : ℝ)
    · exact mem_range_asm_of_forall_cornerSum_int hMp hint
    · push Not at hint
      rcases hint with ⟨i₀, j₀, hnot⟩
      obtain ⟨Δ, hΔ_ne, hplus, hminus⟩ :=
        exists_perturbation_of_cornerSum_not_int hMp (fun ⟨z, hz⟩ ↦ hnot z hz)
      have hseg : M ∈ openSegment ℝ (M + Δ) (M - Δ) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext i j; simp; ring⟩
      have heq : M + Δ = M := hextr (M + Δ) hplus (M - Δ) hminus hseg
      have hΔ0 : Δ = 0 := by
        ext i j
        have hij : M i j + Δ i j = M i j := congr_fun (congr_fun heq i) j
        change Δ i j = 0
        linarith
      exact absurd hΔ0 hΔ_ne
  · rintro _ ⟨A, rfl⟩
    exact A.toRealMatrix_mem_extremePoints_asmMatrixPolytope

/-- **Convex hull theorem for the alternating sign matrix polytope** (Behrend–Knight 2007;
Striker 2009): `Matrix.asmMatrixPolytope ℝ n` is the convex hull of the real-cast `n × n`
alternating sign matrices. -/
theorem asmMatrixPolytope_eq_convexHull (n : ℕ) :
    asmMatrixPolytope ℝ n =
      convexHull ℝ (Set.range (fun A : AlternatingSignMatrix n ↦
        A.toMatrix.map (Int.cast : ℤ → ℝ))) := by
  rw [← extremePoints_asmMatrixPolytope n]
  exact (@IsCompact.convexHull_extremePoints (Matrix (Fin n) (Fin n) ℝ)
    Matrix.normedAddCommGroup Matrix.normedSpace inferInstance
    (asmMatrixPolytope ℝ n) (isCompact_asmMatrixPolytope n) (convex_asmMatrixPolytope n)).symm

/-- Every matrix in `Matrix.asmMatrixPolytope ℝ n` can be written explicitly as a convex combination
of the `n × n` alternating sign matrices. -/
theorem exists_weights_of_mem_asmMatrixPolytope {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ asmMatrixPolytope ℝ n) :
    ∃ w : AlternatingSignMatrix n → ℝ,
      (∀ A : AlternatingSignMatrix n, 0 ≤ w A) ∧
      ∑ A : AlternatingSignMatrix n, w A = 1 ∧
      ∑ A : AlternatingSignMatrix n, w A • A.toMatrix.map (Int.cast : ℤ → ℝ) = M := by
  classical
  let v : AlternatingSignMatrix n → Matrix (Fin n) (Fin n) ℝ :=
    fun A ↦ A.toMatrix.map (Int.cast : ℤ → ℝ)
  have hMc : M ∈ convexHull ℝ (Set.range v) := by
    rwa [← asmMatrixPolytope_eq_convexHull n]
  rw [convexHull_range_eq_exists_affineCombination] at hMc
  rcases hMc with ⟨s, w, hw0, hw1, hcomb⟩
  rw [Finset.affineCombination_eq_linear_combination s v w hw1] at hcomb
  refine ⟨fun A ↦ if A ∈ s then w A else 0,
    fun A ↦ by dsimp only; split_ifs with hA; exacts [hw0 A hA, le_rfl], ?_, ?_⟩
  · simpa only [Finset.sum_ite_mem, Finset.univ_inter] using hw1
  · simpa only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter] using hcomb

/-! ### 5. Strict Containment for Order ≥ 3 and Concrete 3 × 3 Witnesses -/

private def paddedCenterASM (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦
    if hi : i.val < 3 then
      if hj : j.val < 3 then AlternatingSignMatrix.centerASM3 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if i = j then 1 else 0

private theorem isAlternatingSign_paddedCenterASM {n : ℕ} (hn : 3 ≤ n) :
    (paddedCenterASM n).IsAlternatingSign := by
  have hsymm_entry : ∀ i j : Fin n, paddedCenterASM n i j = paddedCenterASM n j i := by
    have h3 : AlternatingSignMatrix.centerASM3.transpose = AlternatingSignMatrix.centerASM3 := by
      decide
    intro i j
    simp only [paddedCenterASM, of_apply]
    by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
    · simp only [hi, hj, ↓reduceDIte]
      have hij3 := congr_fun (congr_fun (congr_arg AlternatingSignMatrix.toMatrix h3)
        ⟨i.val, hi⟩) ⟨j.val, hj⟩
      exact hij3.symm
    · have hij : j ≠ i := fun h ↦ hj (h ▸ hi)
      simp [hi, hj, hij]
    · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp [hi, hj, hij]
    · simp [hi, hj, eq_comm]
  have hrow_partial : ∀ i j : Fin n,
      (∑ j' : Fin n with j' ≤ j, paddedCenterASM n i j') = 0 ∨
        (∑ j' : Fin n with j' ≤ j, paddedCenterASM n i j') = 1 := by
    intro i j
    by_cases hi : i.val < 3
    · by_cases hj : j.val < 3
      · have heq : (∑ j' : Fin n with j' ≤ j, paddedCenterASM n i j') =
            ∑ k : Fin 3 with k ≤ ⟨j.val, hj⟩, AlternatingSignMatrix.centerASM3 ⟨i.val, hi⟩ k := by
          refine Finset.sum_bij (fun j' hj' ↦ ⟨j'.val, ?_⟩)
            (fun j' hj' ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun k hk ↦ ⟨⟨k.val, by omega⟩, ?_, Fin.ext rfl⟩)
            (fun j' hj' ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hj'; omega
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hj' ⊢
            exact hj'
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hk ⊢
            exact hk
          · have hj'3 : j'.val < 3 := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hj'; omega
            simp [paddedCenterASM, hi, hj'3]
        rw [heq]
        exact AlternatingSignMatrix.centerASM3.partialRowSum_eq_zero_or_one ⟨i.val, hi⟩ ⟨j.val, hj⟩
      · have heq : (∑ j' : Fin n with j' ≤ j, paddedCenterASM n i j') =
            ∑ k : Fin 3, AlternatingSignMatrix.centerASM3 ⟨i.val, hi⟩ k := by
          rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun j' : Fin n ↦ j'.val < 3))
            (fun j' hj' ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hj' ⊢
              omega)
            (fun j' _ hj' ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
              simp [paddedCenterASM, hi, hj'])]
          refine Finset.sum_bij (fun j' hj' ↦ ⟨j'.val, (Finset.mem_filter.mp hj').2⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun k _ ↦ ⟨⟨k.val, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩)
            (fun j' hj' ↦ by simp [paddedCenterASM, hi, (Finset.mem_filter.mp hj').2])
        rw [heq, AlternatingSignMatrix.centerASM3.rowSum_eq_one]
        exact Or.inr rfl
    · have hent : ∀ j' : Fin n, paddedCenterASM n i j' = if i = j' then 1 else 0 :=
        fun j' ↦ by simp [paddedCenterASM, hi]
      simp_rw [hent, Finset.sum_ite_eq]
      by_cases hmem : i ∈ Finset.univ.filter (fun j' : Fin n ↦ j' ≤ j) <;> simp [hmem]
  have hrow_tot : ∀ i : Fin n, ∑ j' : Fin n, paddedCenterASM n i j' = 1 := by
    intro i
    by_cases hi : i.val < 3
    · rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun j' : Fin n ↦ j'.val < 3))
        (Finset.filter_subset _ _)
        (fun j' _ hj' ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
          simp [paddedCenterASM, hi, hj'])]
      have heq : (∑ j' : Fin n with j'.val < 3, paddedCenterASM n i j') =
          ∑ k : Fin 3, AlternatingSignMatrix.centerASM3 ⟨i.val, hi⟩ k :=
        Finset.sum_bij (fun j' hj' ↦ ⟨j'.val, (Finset.mem_filter.mp hj').2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun k _ ↦ ⟨⟨k.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩)
          (fun j' hj' ↦ by simp [paddedCenterASM, hi, (Finset.mem_filter.mp hj').2])
      rw [heq]
      exact AlternatingSignMatrix.centerASM3.rowSum_eq_one ⟨i.val, hi⟩
    · simp [paddedCenterASM, hi]
  refine ⟨fun i j ↦ ?_, hrow_partial, fun i j ↦ ?_, hrow_tot, fun j ↦ ?_⟩
  · simp only [paddedCenterASM, of_apply]
    split_ifs with hi hj
    · exact AlternatingSignMatrix.centerASM3.entry_mem ⟨i.val, hi⟩ ⟨j.val, hj⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  · simp_rw [fun i' : Fin n ↦ hsymm_entry i' j]
    exact hrow_partial j i
  · simp_rw [fun i' : Fin n ↦ hsymm_entry i' j]
    exact hrow_tot j

/-- For every `n ≥ 3`, the Birkhoff polytope `doublyStochastic ℝ (Fin n)` is a proper subset of
`Matrix.asmMatrixPolytope ℝ n`. -/
theorem doublyStochastic_ssubset_asmMatrixPolytope {n : ℕ} (hn : 3 ≤ n) :
    (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) ⊂
      asmMatrixPolytope ℝ n := by
  refine Set.ssubset_iff_of_subset (doublyStochastic_subset_asmMatrixPolytope ℝ n) |>.mpr ?_
  let A : AlternatingSignMatrix n := ⟨paddedCenterASM n, isAlternatingSign_paddedCenterASM hn⟩
  refine ⟨A.toRealMatrix, A.toRealMatrix_mem_asmMatrixPolytope, fun hds ↦ ?_⟩
  have hnonneg := nonneg_of_mem_doublyStochastic hds (i := ⟨1, by omega⟩) (j := ⟨1, by omega⟩)
  have hval : A.toRealMatrix ⟨1, by omega⟩ ⟨1, by omega⟩ = -1 := by
    change ((paddedCenterASM n ⟨1, by omega⟩ ⟨1, by omega⟩ : ℤ) : ℝ) = -1
    simp only [paddedCenterASM, of_apply, show (1 : ℕ) < 3 by omega, ↓reduceDIte]
    change ((AlternatingSignMatrix.centerASM3 1 1 : ℤ) : ℝ) = -1
    rw [AlternatingSignMatrix.centerASM3_center]
    norm_num
  linarith

/-- `Matrix.asmMatrixPolytope ℝ n` coincides with `doublyStochastic ℝ (Fin n)` if and only if
`n ≤ 2`. -/
theorem asmMatrixPolytope_eq_doublyStochastic_iff (n : ℕ) :
    asmMatrixPolytope ℝ n =
      (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) ↔ n ≤ 2 := by
  refine ⟨fun heq ↦ ?_, asmMatrixPolytope_eq_doublyStochastic_of_le_two ℝ⟩
  by_contra hgt
  have hssub := doublyStochastic_ssubset_asmMatrixPolytope (show 3 ≤ n by omega)
  exact hssub.ne heq.symm

/-- The uniform `3 × 3` doubly stochastic matrix `(1 / 3) J₃` belongs to
`Matrix.asmMatrixPolytope ℝ 3` and is not an extreme point. -/
theorem uniformThree_mem_asmMatrixPolytope :
    (1 / 3 : ℝ) • Matrix.of (fun _ _ : Fin 3 ↦ (1 : ℝ)) ∈ asmMatrixPolytope ℝ 3 ∧
      (1 / 3 : ℝ) • Matrix.of (fun _ _ : Fin 3 ↦ (1 : ℝ)) ∉
        (asmMatrixPolytope ℝ 3).extremePoints ℝ := by
  let J : Matrix (Fin 3) (Fin 3) ℝ := (1 / 3 : ℝ) • Matrix.of (fun _ _ : Fin 3 ↦ (1 : ℝ))
  have hds : J ∈ doublyStochastic ℝ (Fin 3) := by
    rw [mem_doublyStochastic_iff_sum]
    exact ⟨fun _ _ ↦ by simp [J], fun _ ↦ by simp [J], fun _ ↦ by simp [J]⟩
  refine ⟨mem_asmMatrixPolytope_of_mem_doublyStochastic hds, ?_⟩
  rw [extremePoints_asmMatrixPolytope]
  rintro ⟨A, hA⟩
  have h00 : (A 0 0 : ℝ) = 1 / 3 := by
    simpa [J] using congr_fun (congr_fun hA 0) 0
  rcases A.entry_mem 0 0 with h | h | h <;> rw [h] at h00 <;> norm_num at h00

/-- Explicit fractional `3 × 3` matrix `((1/6, 2/3, 1/6), (2/3, -1/3, 2/3), (1/6, 2/3, 1/6))`
lying strictly inside `Matrix.asmMatrixPolytope ℝ 3` outside `doublyStochastic ℝ (Fin 3)`. -/
noncomputable def nonStochasticInteriorThree : Matrix (Fin 3) (Fin 3) ℝ :=
  (2 / 3 : ℝ) • AlternatingSignMatrix.centerASM3.toRealMatrix +
    (1 / 6 : ℝ) • (AlternatingSignMatrix.ofPerm (1 : Equiv.Perm (Fin 3))).toRealMatrix +
    (1 / 6 : ℝ) • (AlternatingSignMatrix.ofPerm (1 : Equiv.Perm (Fin 3))).reflectRows.toRealMatrix

private theorem nonStochasticInteriorThree_center : nonStochasticInteriorThree 1 1 = -1 / 3 := by
  change (2 / 3 : ℝ) * (AlternatingSignMatrix.centerASM3 1 1 : ℝ) +
      (1 / 6 : ℝ) * (AlternatingSignMatrix.ofPerm (1 : Equiv.Perm (Fin 3)) 1 1 : ℝ) +
      (1 / 6 : ℝ) *
        ((AlternatingSignMatrix.ofPerm (1 : Equiv.Perm (Fin 3))).reflectRows 1 1 : ℝ) =
    -1 / 3
  have hI : AlternatingSignMatrix.ofPerm (1 : Equiv.Perm (Fin 3)) 1 1 = 1 := by decide
  have hR : (AlternatingSignMatrix.ofPerm (1 : Equiv.Perm (Fin 3))).reflectRows 1 1 = 1 := by
    decide
  rw [AlternatingSignMatrix.centerASM3_center, hI, hR]
  norm_num

/-- `Matrix.nonStochasticInteriorThree` belongs to `Matrix.asmMatrixPolytope ℝ 3`. -/
theorem nonStochasticInteriorThree_mem_asmMatrixPolytope :
    nonStochasticInteriorThree ∈ asmMatrixPolytope ℝ 3 := by
  have hC := AlternatingSignMatrix.centerASM3.toRealMatrix_mem_asmMatrixPolytope
  have hI :=
    (AlternatingSignMatrix.ofPerm (1 : Equiv.Perm (Fin 3))).toRealMatrix_mem_asmMatrixPolytope
  have hR := (AlternatingSignMatrix.ofPerm (1 : Equiv.Perm (Fin 3)))
    |>.reflectRows.toRealMatrix_mem_asmMatrixPolytope
  have hmid : (1 / 2 : ℝ) • (AlternatingSignMatrix.ofPerm 1).toRealMatrix +
      (1 / 2 : ℝ) • (AlternatingSignMatrix.ofPerm 1).reflectRows.toRealMatrix ∈
      asmMatrixPolytope ℝ 3 :=
    convex_asmMatrixPolytope 3 hI hR (by norm_num) (by norm_num) (by norm_num)
  have hcomb := convex_asmMatrixPolytope 3 hC hmid (a := 2 / 3) (b := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num)
  convert hcomb using 1
  ext i j
  simp [nonStochasticInteriorThree]
  ring

/-- `Matrix.nonStochasticInteriorThree` has center entry `-1 / 3 < 0` and therefore is not doubly
stochastic. -/
theorem nonStochasticInteriorThree_notMem_doublyStochastic :
    nonStochasticInteriorThree ∉ doublyStochastic ℝ (Fin 3) := by
  intro hds
  have hnonneg := nonneg_of_mem_doublyStochastic hds (i := 1) (j := 1)
  linarith [nonStochasticInteriorThree_center]

/-- `Matrix.nonStochasticInteriorThree` has non-integral center entry `-1 / 3` and therefore is
not an extreme point of `Matrix.asmMatrixPolytope ℝ 3`. -/
theorem nonStochasticInteriorThree_notMem_extremePoints :
    nonStochasticInteriorThree ∉ (asmMatrixPolytope ℝ 3).extremePoints ℝ := by
  rw [extremePoints_asmMatrixPolytope]
  rintro ⟨A, hA⟩
  have h11 : (A 1 1 : ℝ) = -1 / 3 := by
    have heq : (A 1 1 : ℝ) = nonStochasticInteriorThree 1 1 := congr_fun (congr_fun hA 1) 1
    exact heq.trans nonStochasticInteriorThree_center
  rcases A.entry_mem 1 1 with h | h | h <;> rw [h] at h11 <;> norm_num at h11

end Matrix
