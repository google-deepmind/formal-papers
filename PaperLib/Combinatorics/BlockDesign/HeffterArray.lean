module

public import PaperLib.Combinatorics.BlockDesign.HeffterSpace
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Square Integer and Shiftable Heffter Arrays

Combinatorial theory of square integer Heffter arrays $H(n; k)$
(`BlockDesign.IsIntegerHeffterArray`) and shiftable square integer Heffter arrays
(`BlockDesign.IsShiftableHeffterArray`) represented as partially filled $n \times n$ matrices
`Matrix (Fin n) (Fin n) (Option ℤ)`.

An integer Heffter array $H(n; k)$ is an $n \times n$ partially filled array with $k$ filled cells
in each row and in each column whose entries are pairwise distinct, form an integer half-set of
$[-nk, nk]$, and sum to zero along every row and column; it is shiftable when $k$ is even and every
row and column contains $k / 2$ positive entries. We prove the equivalence between set-level and
cell-level row/column conditions, provide constructors for totally filled $n \times n$ arrays,
establish the two-way correspondence between square integer (and shiftable) Heffter arrays and
degree-$2$ zero-sum resolvable $(nk, k; 2)$ spaces on integer half-sets (together with reduction to
group Heffter spaces over $\mathbb{Z}/(2nk+1)\mathbb{Z}$), derive the necessary parameter conditions
$3 \le k \le n$ and $nk \equiv 0, 3 \pmod 4$ (and $4 \le k$, $4 \mid nk$ in the shiftable case), and
construct explicit $(4; 3)$ and shiftable $(4; 4)$ witnesses under standard Lean axioms.

## Main declarations

- `BlockDesign.heffterRowSet`, `BlockDesign.heffterColSet`, `BlockDesign.heffterEntries`: row,
  column, and total entry `Finset ℤ` projections of `A : Matrix (Fin n) (Fin n) (Option ℤ)`.
- `BlockDesign.IsIntegerHeffterArray`: square integer Heffter array $H(n; k)$ predicate, cell-level
  equivalence `BlockDesign.isIntegerHeffterArray_iff_cells`, and total-matrix constructor
  `BlockDesign.IsIntegerHeffterArray.of_total`.
- `BlockDesign.IsShiftableHeffterArray`: shiftable square integer Heffter array predicate and
  total-matrix constructor `BlockDesign.IsShiftableHeffterArray.of_total`.
- `BlockDesign.IsIntegerHeffterArray.isResolvableSpace`,
  `BlockDesign.IsIntegerHeffterArray.isHeffterSpace_zmod`,
  `BlockDesign.exists_isIntegerHeffterArray_of_isResolvableSpace`,
  `BlockDesign.exists_isShiftableHeffterArray_of_isResolvableSpace`: two-way equivalence between
  Heffter arrays and degree-$2$ zero-sum resolvable spaces on integer half-sets.
- `BlockDesign.IsIntegerHeffterArray.three_le_k`, `BlockDesign.IsIntegerHeffterArray.k_le_n`,
  `BlockDesign.IsIntegerHeffterArray.mod_four`, `BlockDesign.IsShiftableHeffterArray.four_le_k`,
  `BlockDesign.IsShiftableHeffterArray.four_dvd_mul`: necessary arithmetic conditions.
- `BlockDesign.exists_isIntegerHeffterArray_four_three`,
  `BlockDesign.exists_isShiftableHeffterArray_four_four`: explicit witnesses at $(n, k) = (4, 3)$
  and $(n, k) = (4, 4)$.

## References

* Marco Buratti, Anita Pasotti, *Shiftable Heffter spaces*, arXiv:2412.15685 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Finset

namespace BlockDesign

/-! ### Section 1: Row Sets, Column Sets, and Entry Sets of Partial Integer Matrices -/

section EntrySets

/-- Finite set of filled integer entries in row `i` of a partial matrix `A`. -/
def heffterRowSet {n : ℕ} (A : Matrix (Fin n) (Fin n) (Option ℤ)) (i : Fin n) : Finset ℤ :=
  (univ.filter fun j : Fin n ↦ (A i j).isSome).image fun j ↦ (A i j).getD 0

/-- Definitional unfolding of `BlockDesign.heffterRowSet`. -/
lemma heffterRowSet_def {n : ℕ} (A : Matrix (Fin n) (Fin n) (Option ℤ)) (i : Fin n) :
    heffterRowSet A i =
      (univ.filter fun j : Fin n ↦ (A i j).isSome).image fun j ↦ (A i j).getD 0 := by
  rfl

/-- Membership characterization for `BlockDesign.heffterRowSet`. -/
@[simp, grind =]
lemma mem_heffterRowSet {n : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)} {i : Fin n} {x : ℤ} :
    x ∈ heffterRowSet A i ↔ ∃ j : Fin n, A i j = some x := by
  rw [heffterRowSet_def, mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hj, rfl⟩
    rw [mem_filter] at hj
    cases hA : A i j with
    | none => simp [hA] at hj
    | some y => exact ⟨j, by simp [hA]⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, mem_filter.mpr ⟨mem_univ j, by simp [hj]⟩, by simp [hj]⟩

/-- Finite set of filled integer entries in column `j` of a partial matrix `A`. -/
def heffterColSet {n : ℕ} (A : Matrix (Fin n) (Fin n) (Option ℤ)) (j : Fin n) : Finset ℤ :=
  (univ.filter fun i : Fin n ↦ (A i j).isSome).image fun i ↦ (A i j).getD 0

/-- Definitional unfolding of `BlockDesign.heffterColSet`. -/
lemma heffterColSet_def {n : ℕ} (A : Matrix (Fin n) (Fin n) (Option ℤ)) (j : Fin n) :
    heffterColSet A j =
      (univ.filter fun i : Fin n ↦ (A i j).isSome).image fun i ↦ (A i j).getD 0 := by
  rfl

/-- Membership characterization for `BlockDesign.heffterColSet`. -/
@[simp, grind =]
lemma mem_heffterColSet {n : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)} {j : Fin n} {x : ℤ} :
    x ∈ heffterColSet A j ↔ ∃ i : Fin n, A i j = some x := by
  rw [heffterColSet_def, mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi, rfl⟩
    rw [mem_filter] at hi
    cases hA : A i j with
    | none => simp [hA] at hi
    | some y => exact ⟨i, by simp [hA]⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, mem_filter.mpr ⟨mem_univ i, by simp [hi]⟩, by simp [hi]⟩

/-- Finite set of all filled integer entries across a partial matrix `A`. -/
def heffterEntries {n : ℕ} (A : Matrix (Fin n) (Fin n) (Option ℤ)) : Finset ℤ :=
  univ.biUnion (heffterRowSet A)

/-- Definitional unfolding of `BlockDesign.heffterEntries`. -/
lemma heffterEntries_def {n : ℕ} (A : Matrix (Fin n) (Fin n) (Option ℤ)) :
    heffterEntries A = univ.biUnion (heffterRowSet A) := by
  rfl

/-- Membership characterization for `BlockDesign.heffterEntries`. -/
@[simp, grind =]
lemma mem_heffterEntries {n : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)} {x : ℤ} :
    x ∈ heffterEntries A ↔ ∃ i j : Fin n, A i j = some x := by
  simp [heffterEntries_def]

/-- Every row set of `A` is contained in `heffterEntries A`. -/
lemma subset_heffterEntries_row {n : ℕ} (A : Matrix (Fin n) (Fin n) (Option ℤ)) (i : Fin n) :
    heffterRowSet A i ⊆ heffterEntries A := by
  intro x hx
  rw [mem_heffterRowSet] at hx
  rcases hx with ⟨j, hj⟩
  exact mem_heffterEntries.mpr ⟨i, j, hj⟩

/-- Every column set of `A` is contained in `heffterEntries A`. -/
lemma subset_heffterEntries_col {n : ℕ} (A : Matrix (Fin n) (Fin n) (Option ℤ)) (j : Fin n) :
    heffterColSet A j ⊆ heffterEntries A := by
  intro x hx
  rw [mem_heffterColSet] at hx
  rcases hx with ⟨i, hi⟩
  exact mem_heffterEntries.mpr ⟨i, j, hi⟩

/-- The total entry set of `A` also equals the union of all column sets. -/
lemma heffterEntries_eq_biUnion_col {n : ℕ} (A : Matrix (Fin n) (Fin n) (Option ℤ)) :
    heffterEntries A = univ.biUnion (heffterColSet A) := by
  ext x
  simp only [mem_heffterEntries, mem_biUnion, mem_univ, true_and, mem_heffterColSet]
  exact ⟨fun ⟨i, j, h⟩ ↦ ⟨j, i, h⟩, fun ⟨j, i, h⟩ ↦ ⟨i, j, h⟩⟩

/-- Every row set of an `n × n` partial matrix has cardinality at most `n`. -/
lemma card_heffterRowSet_le {n : ℕ} (A : Matrix (Fin n) (Fin n) (Option ℤ)) (i : Fin n) :
    #(heffterRowSet A i) ≤ n := by
  rw [heffterRowSet_def]
  calc
    #((univ.filter fun j : Fin n ↦ (A i j).isSome).image fun j ↦ (A i j).getD 0)
      ≤ #(univ.filter fun j : Fin n ↦ (A i j).isSome) := card_image_le
    _ ≤ #(univ : Finset (Fin n)) := card_filter_le _ _
    _ = n := card_fin n

/-- Every column set of an `n × n` partial matrix has cardinality at most `n`. -/
lemma card_heffterColSet_le {n : ℕ} (A : Matrix (Fin n) (Fin n) (Option ℤ)) (j : Fin n) :
    #(heffterColSet A j) ≤ n := by
  rw [heffterColSet_def]
  calc
    #((univ.filter fun i : Fin n ↦ (A i j).isSome).image fun i ↦ (A i j).getD 0)
      ≤ #(univ.filter fun i : Fin n ↦ (A i j).isSome) := card_image_le
    _ ≤ #(univ : Finset (Fin n)) := card_filter_le _ _
    _ = n := card_fin n

end EntrySets

/-! ### Section 2: Square Integer and Shiftable Heffter Arrays -/

section Definitions

/-- A partial matrix `A : Matrix (Fin n) (Fin n) (Option ℤ)` is a *square integer Heffter array*
$H(n; k)$ (`BlockDesign.IsIntegerHeffterArray`) if `0 < n`, `0 < k`, filled entries are pairwise
distinct across all cells, the filled entries form an integer half-set of `[-n*k, n*k]`, and every
row and every column has `k` filled entries summing to `0`. -/
def IsIntegerHeffterArray (n k : ℕ) (A : Matrix (Fin n) (Fin n) (Option ℤ)) : Prop :=
  0 < n ∧ 0 < k ∧
    (∀ i₁ j₁ i₂ j₂ : Fin n, ∀ x : ℤ, A i₁ j₁ = some x → A i₂ j₂ = some x →
      i₁ = i₂ ∧ j₁ = j₂) ∧
    IsIntHalfSet (n * k) (heffterEntries A) ∧
    (∀ i : Fin n, #(heffterRowSet A i) = k ∧ ∑ x ∈ heffterRowSet A i, x = 0) ∧
    (∀ j : Fin n, #(heffterColSet A j) = k ∧ ∑ x ∈ heffterColSet A j, x = 0)

/-- Definitional unfolding of `BlockDesign.IsIntegerHeffterArray`. -/
lemma isIntegerHeffterArray_def (n k : ℕ) (A : Matrix (Fin n) (Fin n) (Option ℤ)) :
    IsIntegerHeffterArray n k A ↔
      0 < n ∧ 0 < k ∧
        (∀ i₁ j₁ i₂ j₂ : Fin n, ∀ x : ℤ, A i₁ j₁ = some x → A i₂ j₂ = some x →
          i₁ = i₂ ∧ j₁ = j₂) ∧
        IsIntHalfSet (n * k) (heffterEntries A) ∧
        (∀ i : Fin n, #(heffterRowSet A i) = k ∧ ∑ x ∈ heffterRowSet A i, x = 0) ∧
        (∀ j : Fin n, #(heffterColSet A j) = k ∧ ∑ x ∈ heffterColSet A j, x = 0) := by
  rfl

/-- Characterization of `BlockDesign.IsIntegerHeffterArray`. -/
@[simp, grind =]
lemma isIntegerHeffterArray_iff {n k : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)} :
    IsIntegerHeffterArray n k A ↔
      0 < n ∧ 0 < k ∧
        (∀ i₁ j₁ i₂ j₂ : Fin n, ∀ x : ℤ, A i₁ j₁ = some x → A i₂ j₂ = some x →
          i₁ = i₂ ∧ j₁ = j₂) ∧
        IsIntHalfSet (n * k) (heffterEntries A) ∧
        (∀ i : Fin n, #(heffterRowSet A i) = k ∧ ∑ x ∈ heffterRowSet A i, x = 0) ∧
        (∀ j : Fin n, #(heffterColSet A j) = k ∧ ∑ x ∈ heffterColSet A j, x = 0) := by
  rfl

/-- Matrix order `n` of an integer Heffter array is positive. -/
lemma IsIntegerHeffterArray.n_pos {n k : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)}
    (h : IsIntegerHeffterArray n k A) : 0 < n :=
  h.1

/-- Weight `k` (filled cells per row and column) of an integer Heffter array is positive. -/
lemma IsIntegerHeffterArray.k_pos {n k : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)}
    (h : IsIntegerHeffterArray n k A) : 0 < k :=
  h.2.1

/-- Each filled value occurs in at most one cell `(i, j)` of an integer Heffter array. -/
lemma IsIntegerHeffterArray.entry_unique {n k : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)}
    (h : IsIntegerHeffterArray n k A) {i₁ j₁ i₂ j₂ : Fin n} {x : ℤ}
    (h₁ : A i₁ j₁ = some x) (h₂ : A i₂ j₂ = some x) : i₁ = i₂ ∧ j₁ = j₂ :=
  h.2.2.1 i₁ j₁ i₂ j₂ x h₁ h₂

/-- The filled entries of an integer Heffter array form a half-set of `[-n*k, n*k]`. -/
lemma IsIntegerHeffterArray.isIntHalfSet {n k : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)}
    (h : IsIntegerHeffterArray n k A) : IsIntHalfSet (n * k) (heffterEntries A) :=
  h.2.2.2.1

/-- Every row set of an integer Heffter array has cardinality `k`. -/
lemma IsIntegerHeffterArray.card_row {n k : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)}
    (h : IsIntegerHeffterArray n k A) (i : Fin n) : #(heffterRowSet A i) = k :=
  (h.2.2.2.2.1 i).1

/-- Every row set of an integer Heffter array sums to zero in `ℤ`. -/
lemma IsIntegerHeffterArray.sum_row {n k : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)}
    (h : IsIntegerHeffterArray n k A) (i : Fin n) : ∑ x ∈ heffterRowSet A i, x = 0 :=
  (h.2.2.2.2.1 i).2

/-- Every column set of an integer Heffter array has cardinality `k`. -/
lemma IsIntegerHeffterArray.card_col {n k : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)}
    (h : IsIntegerHeffterArray n k A) (j : Fin n) : #(heffterColSet A j) = k :=
  (h.2.2.2.2.2 j).1

/-- Every column set of an integer Heffter array sums to zero in `ℤ`. -/
lemma IsIntegerHeffterArray.sum_col {n k : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)}
    (h : IsIntegerHeffterArray n k A) (j : Fin n) : ∑ x ∈ heffterColSet A j, x = 0 :=
  (h.2.2.2.2.2 j).2

private lemma injOn_row_getD_of_entry_unique {n : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)}
    (huniq : ∀ i₁ j₁ i₂ j₂ : Fin n, ∀ x : ℤ, A i₁ j₁ = some x → A i₂ j₂ = some x →
      i₁ = i₂ ∧ j₁ = j₂)
    (i : Fin n) :
    Set.InjOn (fun j : Fin n ↦ (A i j).getD 0)
      (univ.filter fun j : Fin n ↦ (A i j).isSome) := by
  intro j₁ hj₁ j₂ hj₂ hEq
  simp only [mem_coe, mem_filter, mem_univ, true_and] at hj₁ hj₂
  cases hA₁ : A i j₁ with
  | none => simp [hA₁] at hj₁
  | some x₁ =>
    cases hA₂ : A i j₂ with
    | none => simp [hA₂] at hj₂
    | some x₂ =>
      simp only [hA₁, hA₂, Option.getD_some] at hEq
      subst hEq
      exact (huniq i j₁ i j₂ x₁ hA₁ hA₂).2

private lemma injOn_col_getD_of_entry_unique {n : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)}
    (huniq : ∀ i₁ j₁ i₂ j₂ : Fin n, ∀ x : ℤ, A i₁ j₁ = some x → A i₂ j₂ = some x →
      i₁ = i₂ ∧ j₁ = j₂)
    (j : Fin n) :
    Set.InjOn (fun i : Fin n ↦ (A i j).getD 0)
      (univ.filter fun i : Fin n ↦ (A i j).isSome) := by
  intro i₁ hi₁ i₂ hi₂ hEq
  simp only [mem_coe, mem_filter, mem_univ, true_and] at hi₁ hi₂
  cases hA₁ : A i₁ j with
  | none => simp [hA₁] at hi₁
  | some x₁ =>
    cases hA₂ : A i₂ j with
    | none => simp [hA₂] at hi₂
    | some x₂ =>
      simp only [hA₁, hA₂, Option.getD_some] at hEq
      subst hEq
      exact (huniq i₁ j i₂ j x₁ hA₁ hA₂).1

private lemma sum_row_eq_sum_getD_of_entry_unique {n : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)}
    (huniq : ∀ i₁ j₁ i₂ j₂ : Fin n, ∀ x : ℤ, A i₁ j₁ = some x → A i₂ j₂ = some x →
      i₁ = i₂ ∧ j₁ = j₂)
    (i : Fin n) :
    ∑ x ∈ heffterRowSet A i, x = ∑ j : Fin n, (A i j).getD 0 := by
  rw [heffterRowSet_def, sum_image (injOn_row_getD_of_entry_unique huniq i)]
  refine sum_subset (filter_subset _ _) fun j _ hj ↦ ?_
  rw [mem_filter] at hj
  cases hA : A i j with
  | none => rfl
  | some y => exact False.elim (hj ⟨mem_univ j, by simp [hA]⟩)

private lemma sum_col_eq_sum_getD_of_entry_unique {n : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)}
    (huniq : ∀ i₁ j₁ i₂ j₂ : Fin n, ∀ x : ℤ, A i₁ j₁ = some x → A i₂ j₂ = some x →
      i₁ = i₂ ∧ j₁ = j₂)
    (j : Fin n) :
    ∑ x ∈ heffterColSet A j, x = ∑ i : Fin n, (A i j).getD 0 := by
  rw [heffterColSet_def, sum_image (injOn_col_getD_of_entry_unique huniq j)]
  refine sum_subset (filter_subset _ _) fun i _ hi ↦ ?_
  rw [mem_filter] at hi
  cases hA : A i j with
  | none => rfl
  | some y => exact False.elim (hi ⟨mem_univ i, by simp [hA]⟩)

/-- Every row of an integer Heffter array $H(n; k)$ has exactly `k` filled cells. -/
theorem IsIntegerHeffterArray.card_isSome_row {n k : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)}
    (h : IsIntegerHeffterArray n k A) (i : Fin n) :
    #(univ.filter fun j : Fin n ↦ (A i j).isSome) = k := by
  have hcard := card_image_of_injOn (injOn_row_getD_of_entry_unique h.2.2.1 i)
  rw [← heffterRowSet_def, h.card_row i] at hcard
  exact hcard.symm

/-- Summing `(A i j).getD 0` across all cells in row `i` of an integer Heffter array gives `0`. -/
theorem IsIntegerHeffterArray.sum_getD_row {n k : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)}
    (h : IsIntegerHeffterArray n k A) (i : Fin n) :
    ∑ j : Fin n, (A i j).getD 0 = 0 := by
  rw [← sum_row_eq_sum_getD_of_entry_unique h.2.2.1 i, h.sum_row i]

/-- Every column of an integer Heffter array $H(n; k)$ has exactly `k` filled cells. -/
theorem IsIntegerHeffterArray.card_isSome_col {n k : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)}
    (h : IsIntegerHeffterArray n k A) (j : Fin n) :
    #(univ.filter fun i : Fin n ↦ (A i j).isSome) = k := by
  have hcard := card_image_of_injOn (injOn_col_getD_of_entry_unique h.2.2.1 j)
  rw [← heffterColSet_def, h.card_col j] at hcard
  exact hcard.symm

/-- Summing `(A i j).getD 0` across all cells in column `j` of an integer Heffter array gives `0`.
-/
theorem IsIntegerHeffterArray.sum_getD_col {n k : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)}
    (h : IsIntegerHeffterArray n k A) (j : Fin n) :
    ∑ i : Fin n, (A i j).getD 0 = 0 := by
  rw [← sum_col_eq_sum_getD_of_entry_unique h.2.2.1 j, h.sum_col j]

/-- Equivalence between set-level and cell-level formulations of
`BlockDesign.IsIntegerHeffterArray`. -/
theorem isIntegerHeffterArray_iff_cells {n k : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)} :
    IsIntegerHeffterArray n k A ↔
      0 < n ∧ 0 < k ∧
        (∀ i₁ j₁ i₂ j₂ : Fin n, ∀ x : ℤ, A i₁ j₁ = some x → A i₂ j₂ = some x →
          i₁ = i₂ ∧ j₁ = j₂) ∧
        IsIntHalfSet (n * k) (heffterEntries A) ∧
        (∀ i : Fin n,
          #(univ.filter fun j : Fin n ↦ (A i j).isSome) = k ∧ ∑ j : Fin n, (A i j).getD 0 = 0) ∧
        (∀ j : Fin n,
          #(univ.filter fun i : Fin n ↦ (A i j).isSome) = k ∧ ∑ i : Fin n, (A i j).getD 0 = 0) := by
  refine ⟨fun h ↦ ⟨h.n_pos, h.k_pos, h.2.2.1, h.isIntHalfSet,
    fun i ↦ ⟨h.card_isSome_row i, h.sum_getD_row i⟩,
    fun j ↦ ⟨h.card_isSome_col j, h.sum_getD_col j⟩⟩, ?_⟩
  rintro ⟨hn, hk, huniq, hhalf, hrow, hcol⟩
  refine ⟨hn, hk, huniq, hhalf, fun i ↦ ?_, fun j ↦ ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [heffterRowSet_def, card_image_of_injOn (injOn_row_getD_of_entry_unique huniq i)]
      exact (hrow i).1
    · rw [sum_row_eq_sum_getD_of_entry_unique huniq i, (hrow i).2]
  · refine ⟨?_, ?_⟩
    · rw [heffterColSet_def, card_image_of_injOn (injOn_col_getD_of_entry_unique huniq j)]
      exact (hcol j).1
    · rw [sum_col_eq_sum_getD_of_entry_unique huniq j, (hcol j).2]

/-- In an integer Heffter array, `heffterRowSet A i ∩ heffterColSet A j` contains `x` if and only
if cell `(i, j)` holds `some x`. -/
lemma IsIntegerHeffterArray.mem_row_inter_col_iff {n k : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)}
    (h : IsIntegerHeffterArray n k A) (i j : Fin n) (x : ℤ) :
    x ∈ heffterRowSet A i ∩ heffterColSet A j ↔ A i j = some x := by
  rw [mem_inter, mem_heffterRowSet, mem_heffterColSet]
  refine ⟨?_, fun hA ↦ ⟨⟨j, hA⟩, ⟨i, hA⟩⟩⟩
  rintro ⟨⟨j', hj'⟩, ⟨i', hi'⟩⟩
  have heq := h.entry_unique hj' hi'
  exact heq.2 ▸ hj'

/-- Any row set and column set of an integer Heffter array intersect in at most one entry. -/
lemma IsIntegerHeffterArray.card_row_inter_col_le_one {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) (Option ℤ)} (h : IsIntegerHeffterArray n k A) (i j : Fin n) :
    #(heffterRowSet A i ∩ heffterColSet A j) ≤ 1 := by
  rw [card_le_one]
  intro x hx y hy
  have hxA := (h.mem_row_inter_col_iff i j x).mp hx
  have hyA := (h.mem_row_inter_col_iff i j y).mp hy
  exact Option.some.inj (hxA.symm.trans hyA)

/-- Distinct row sets of an integer Heffter array are disjoint. -/
lemma IsIntegerHeffterArray.pairwiseDisjoint_rows {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) (Option ℤ)} (h : IsIntegerHeffterArray n k A)
    {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) :
    Disjoint (heffterRowSet A i₁) (heffterRowSet A i₂) := by
  rw [disjoint_left]
  intro x hx₁ hx₂
  rcases mem_heffterRowSet.mp hx₁ with ⟨j₁, hj₁⟩
  rcases mem_heffterRowSet.mp hx₂ with ⟨j₂, hj₂⟩
  exact hne (h.entry_unique hj₁ hj₂).1

/-- Distinct column sets of an integer Heffter array are disjoint. -/
lemma IsIntegerHeffterArray.pairwiseDisjoint_cols {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) (Option ℤ)} (h : IsIntegerHeffterArray n k A)
    {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    Disjoint (heffterColSet A j₁) (heffterColSet A j₂) := by
  rw [disjoint_left]
  intro x hx₁ hx₂
  rcases mem_heffterColSet.mp hx₁ with ⟨i₁, hi₁⟩
  rcases mem_heffterColSet.mp hx₂ with ⟨i₂, hi₂⟩
  exact hne (h.entry_unique hi₁ hi₂).2

/-- A partial matrix `A : Matrix (Fin n) (Fin n) (Option ℤ)` is a *shiftable square integer Heffter
array* (`BlockDesign.IsShiftableHeffterArray`) if it is an integer Heffter array $H(n; k)$ with even
weight `k` such that every row set and every column set contains `k / 2` positive integers. -/
def IsShiftableHeffterArray (n k : ℕ) (A : Matrix (Fin n) (Fin n) (Option ℤ)) : Prop :=
  IsIntegerHeffterArray n k A ∧ Even k ∧
    (∀ i : Fin n, #((heffterRowSet A i).filter (0 < ·)) = k / 2) ∧
    (∀ j : Fin n, #((heffterColSet A j).filter (0 < ·)) = k / 2)

/-- Definitional unfolding of `BlockDesign.IsShiftableHeffterArray`. -/
lemma isShiftableHeffterArray_def (n k : ℕ) (A : Matrix (Fin n) (Fin n) (Option ℤ)) :
    IsShiftableHeffterArray n k A ↔
      IsIntegerHeffterArray n k A ∧ Even k ∧
        (∀ i : Fin n, #((heffterRowSet A i).filter (0 < ·)) = k / 2) ∧
        (∀ j : Fin n, #((heffterColSet A j).filter (0 < ·)) = k / 2) := by
  rfl

/-- Characterization of `BlockDesign.IsShiftableHeffterArray`. -/
@[simp, grind =]
lemma isShiftableHeffterArray_iff {n k : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)} :
    IsShiftableHeffterArray n k A ↔
      IsIntegerHeffterArray n k A ∧ Even k ∧
        (∀ i : Fin n, #((heffterRowSet A i).filter (0 < ·)) = k / 2) ∧
        (∀ j : Fin n, #((heffterColSet A j).filter (0 < ·)) = k / 2) := by
  rfl

/-- Underlying integer Heffter array of a shiftable Heffter array. -/
lemma IsShiftableHeffterArray.isIntegerHeffterArray {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) (Option ℤ)} (h : IsShiftableHeffterArray n k A) :
    IsIntegerHeffterArray n k A :=
  h.1

/-- Weight `k` of a shiftable Heffter array is even. -/
lemma IsShiftableHeffterArray.even_k {n k : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)}
    (h : IsShiftableHeffterArray n k A) : Even k :=
  h.2.1

/-- Every row set of a shiftable Heffter array contains `k / 2` positive entries. -/
lemma IsShiftableHeffterArray.card_pos_row {n k : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)}
    (h : IsShiftableHeffterArray n k A) (i : Fin n) :
    #((heffterRowSet A i).filter (0 < ·)) = k / 2 :=
  h.2.2.1 i

/-- Every column set of a shiftable Heffter array contains `k / 2` positive entries. -/
lemma IsShiftableHeffterArray.card_pos_col {n k : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)}
    (h : IsShiftableHeffterArray n k A) (j : Fin n) :
    #((heffterColSet A j).filter (0 < ·)) = k / 2 :=
  h.2.2.2 j

/-! ### Totally Filled Constructors (`k = n`) -/

private lemma heffterRowSet_of_total {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    heffterRowSet (Matrix.of fun r c ↦ some (M r c)) i = univ.image (fun j ↦ M i j) := by
  ext x
  simp [mem_heffterRowSet]

private lemma heffterColSet_of_total {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) :
    heffterColSet (Matrix.of fun r c ↦ some (M r c)) j = univ.image (fun i ↦ M i j) := by
  ext x
  simp [mem_heffterColSet]

private lemma heffterEntries_of_total {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    heffterEntries (Matrix.of fun r c ↦ some (M r c)) =
      (univ : Finset (Fin n × Fin n)).image (fun p ↦ M p.1 p.2) := by
  ext x
  simp [mem_heffterEntries, Prod.exists]

/-- Constructor for a totally filled $n \times n$ integer Heffter array $H(n; n)$ from an integer
matrix `M : Matrix (Fin n) (Fin n) ℤ`. -/
theorem IsIntegerHeffterArray.of_total {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hn : 0 < n)
    (hinj : Function.Injective (Function.uncurry M))
    (hhalf : IsIntHalfSet (n * n) ((univ : Finset (Fin n × Fin n)).image fun p ↦ M p.1 p.2))
    (hrow : ∀ i : Fin n, ∑ j : Fin n, M i j = 0)
    (hcol : ∀ j : Fin n, ∑ i : Fin n, M i j = 0) :
    IsIntegerHeffterArray n n (Matrix.of fun i j ↦ some (M i j)) := by
  refine ⟨hn, hn, ?_, ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · intro i₁ j₁ i₂ j₂ x h₁ h₂
    simp only [Matrix.of_apply, Option.some.injEq] at h₁ h₂
    have hp : (i₁, j₁) = (i₂, j₂) := hinj (h₁.trans h₂.symm)
    exact Prod.mk.inj hp
  · rwa [heffterEntries_of_total]
  · have hinj_row : Function.Injective (fun j : Fin n ↦ M i j) := fun j₁ j₂ heq ↦
      (Prod.mk.inj (@hinj (i, j₁) (i, j₂) heq)).2
    rw [heffterRowSet_of_total]
    exact ⟨(card_image_of_injective _ hinj_row).trans (card_fin n),
      (sum_image fun j₁ _ j₂ _ heq ↦ hinj_row heq).trans (hrow i)⟩
  · have hinj_col : Function.Injective (fun i : Fin n ↦ M i j) := fun i₁ i₂ heq ↦
      (Prod.mk.inj (@hinj (i₁, j) (i₂, j) heq)).1
    rw [heffterColSet_of_total]
    exact ⟨(card_image_of_injective _ hinj_col).trans (card_fin n),
      (sum_image fun i₁ _ i₂ _ heq ↦ hinj_col heq).trans (hcol j)⟩

/-- Constructor for a totally filled $n \times n$ shiftable Heffter array from an integer matrix
`M : Matrix (Fin n) (Fin n) ℤ`. -/
theorem IsShiftableHeffterArray.of_total {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hn : 0 < n)
    (hinj : Function.Injective (Function.uncurry M))
    (hhalf : IsIntHalfSet (n * n) ((univ : Finset (Fin n × Fin n)).image fun p ↦ M p.1 p.2))
    (hrow : ∀ i : Fin n, ∑ j : Fin n, M i j = 0)
    (hcol : ∀ j : Fin n, ∑ i : Fin n, M i j = 0)
    (heven : Even n)
    (hpos_row : ∀ i : Fin n, #(univ.filter fun j : Fin n ↦ 0 < M i j) = n / 2)
    (hpos_col : ∀ j : Fin n, #(univ.filter fun i : Fin n ↦ 0 < M i j) = n / 2) :
    IsShiftableHeffterArray n n (Matrix.of fun i j ↦ some (M i j)) := by
  refine ⟨IsIntegerHeffterArray.of_total hn hinj hhalf hrow hcol, heven, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hinj_row : Function.Injective (fun j : Fin n ↦ M i j) := fun j₁ j₂ heq ↦
      (Prod.mk.inj (@hinj (i, j₁) (i, j₂) heq)).2
    rw [heffterRowSet_of_total, filter_image, card_image_of_injective _ hinj_row]
    exact hpos_row i
  · have hinj_col : Function.Injective (fun i : Fin n ↦ M i j) := fun i₁ i₂ heq ↦
      (Prod.mk.inj (@hinj (i₁, j) (i₂, j) heq)).1
    rw [heffterColSet_of_total, filter_image, card_image_of_injective _ hinj_col]
    exact hpos_col j

end Definitions

/-! ### Section 3: Equivalence with Degree-`2` Resolvable Spaces and Heffter Spaces -/

section ResolvableEquivalence

/-- The row sets and column sets of an integer Heffter array $H(n; k)$ form a resolvable
`(n * k, k; 2)` space on `heffterEntries A`. -/
theorem IsIntegerHeffterArray.isResolvableSpace {n k : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)}
    (h : IsIntegerHeffterArray n k A) :
    IsResolvableSpace (heffterEntries A) (n * k) k 2
      ![univ.image (heffterRowSet A), univ.image (heffterColSet A)] := by
  rw [isResolvableSpace_iff]
  refine ⟨Nat.mul_pos h.n_pos h.k_pos, h.k_pos, by decide, h.isIntHalfSet.card,
    fun idx ↦ ?_, fun idx₁ idx₂ hne B₁ hB₁ B₂ hB₂ ↦ ?_⟩
  · fin_cases idx
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro B hB
        rcases mem_image.mp hB with ⟨i, -, rfl⟩
        exact h.card_row i
      · intro B₁ h₁ B₂ h₂ hneB
        rcases mem_image.mp h₁ with ⟨i₁, -, rfl⟩
        rcases mem_image.mp h₂ with ⟨i₂, -, rfl⟩
        exact h.pairwiseDisjoint_rows fun heq ↦ hneB (congrArg _ heq)
      · intro B hB
        rcases mem_image.mp hB with ⟨i, -, rfl⟩
        exact subset_heffterEntries_row A i
      · intro x hx
        rcases mem_heffterEntries.mp hx with ⟨i, j, hij⟩
        exact ⟨heffterRowSet A i, mem_image_of_mem _ (mem_univ i), mem_heffterRowSet.mpr ⟨j, hij⟩⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro B hB
        rcases mem_image.mp hB with ⟨j, -, rfl⟩
        exact h.card_col j
      · intro B₁ h₁ B₂ h₂ hneB
        rcases mem_image.mp h₁ with ⟨j₁, -, rfl⟩
        rcases mem_image.mp h₂ with ⟨j₂, -, rfl⟩
        exact h.pairwiseDisjoint_cols fun heq ↦ hneB (congrArg _ heq)
      · intro B hB
        rcases mem_image.mp hB with ⟨j, -, rfl⟩
        exact subset_heffterEntries_col A j
      · intro x hx
        rcases mem_heffterEntries.mp hx with ⟨i, j, hij⟩
        exact ⟨heffterColSet A j, mem_image_of_mem _ (mem_univ j), mem_heffterColSet.mpr ⟨i, hij⟩⟩
  · fin_cases idx₁ <;> fin_cases idx₂
    · exact absurd rfl hne
    · rcases mem_image.mp hB₁ with ⟨i, -, rfl⟩
      rcases mem_image.mp hB₂ with ⟨j, -, rfl⟩
      exact h.card_row_inter_col_le_one i j
    · rcases mem_image.mp hB₁ with ⟨j, -, rfl⟩
      rcases mem_image.mp hB₂ with ⟨i, -, rfl⟩
      rw [inter_comm]
      exact h.card_row_inter_col_le_one i j
    · exact absurd rfl hne

/-- Both the row class and the column class of an integer Heffter array consist of zero-sum blocks.
-/
theorem IsIntegerHeffterArray.isZeroSumBlocks_classes {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) (Option ℤ)} (h : IsIntegerHeffterArray n k A) (idx : Fin 2) :
    Finset.IsZeroSumBlocks (![univ.image (heffterRowSet A), univ.image (heffterColSet A)] idx) := by
  rw [Finset.isZeroSumBlocks_iff]
  fin_cases idx
  · intro B hB
    rcases mem_image.mp hB with ⟨i, -, rfl⟩
    exact h.sum_row i
  · intro B hB
    rcases mem_image.mp hB with ⟨j, -, rfl⟩
    exact h.sum_col j

/-- In a shiftable Heffter array, every block in both parallel classes contains `k / 2` positive
integers. -/
theorem IsShiftableHeffterArray.card_pos_classes {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) (Option ℤ)} (h : IsShiftableHeffterArray n k A) (idx : Fin 2)
    {B : Finset ℤ}
    (hB : B ∈ (![univ.image (heffterRowSet A), univ.image (heffterColSet A)] idx)) :
    #(B.filter (0 < ·)) = k / 2 := by
  fin_cases idx
  · rcases mem_image.mp hB with ⟨i, -, rfl⟩
    exact h.card_pos_row i
  · rcases mem_image.mp hB with ⟨j, -, rfl⟩
    exact h.card_pos_col j

/-- Reducing the entries and row/column classes of an integer Heffter array $H(n; k)$ modulo
`2 * (n * k) + 1` yields a `(n * k, k; 2)` Heffter space over `ZMod (2 * (n * k) + 1)`. -/
theorem IsIntegerHeffterArray.isHeffterSpace_zmod {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) (Option ℤ)} (h : IsIntegerHeffterArray n k A) :
    IsHeffterSpace ((heffterEntries A).image (Int.cast : ℤ → ZMod (2 * (n * k) + 1))) (n * k) k 2
      (fun idx ↦ (![univ.image (heffterRowSet A), univ.image (heffterColSet A)] idx).image
        (Finset.image (Int.cast : ℤ → ZMod (2 * (n * k) + 1)))) := by
  rw [isHeffterSpace_iff]
  refine ⟨h.isIntHalfSet.isGroupHalfSet_zmod,
    h.isResolvableSpace.image_of_injOn h.isIntHalfSet.injOn_zmodCast, fun idx ↦ ?_⟩
  rw [Finset.isZeroSumBlocks_iff]
  intro B' hB'
  rcases mem_image.mp hB' with ⟨B, hB, rfl⟩
  have hinj : Set.InjOn (Int.cast : ℤ → ZMod (2 * (n * k) + 1)) B :=
    h.isIntHalfSet.injOn_zmodCast.mono (h.isResolvableSpace.subset_ground idx hB)
  rw [sum_image hinj, ← Int.cast_sum, h.isZeroSumBlocks_classes idx B hB, Int.cast_zero]

private lemma intersection_matrix_props {n k : ℕ} {V : Finset ℤ}
    {classes : Fin 2 → Finset (Finset ℤ)}
    (hV : IsIntHalfSet (n * k) V)
    (hres : IsResolvableSpace V (n * k) k 2 classes)
    (hzero : ∀ idx : Fin 2, Finset.IsZeroSumBlocks (classes idx)) :
    ∃ A : Matrix (Fin n) (Fin n) (Option ℤ),
      IsIntegerHeffterArray n k A ∧
      (∀ i : Fin n, heffterRowSet A i ∈ classes 0) ∧
      (∀ j : Fin n, heffterColSet A j ∈ classes 1) := by
  classical
  have hk_pos : 0 < k := hres.k_pos
  have hnk_pos : 0 < n * k := hres.v_pos
  have hn_pos : 0 < n := by
    by_contra hn0
    have : n = 0 := by omega
    rw [this, zero_mul] at hnk_pos
    omega
  have hc0 : #(classes 0) = n :=
    Nat.eq_of_mul_eq_mul_right hk_pos (hres.card_class_mul 0)
  have hc1 : #(classes 1) = n :=
    Nat.eq_of_mul_eq_mul_right hk_pos (hres.card_class_mul 1)
  let e₀ : Fin n ≃ ↥(classes 0) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hc0])).symm
  let e₁ : Fin n ≃ ↥(classes 1) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hc1])).symm
  let P : Fin n → Finset ℤ := fun i ↦ (e₀ i).val
  let Q : Fin n → Finset ℤ := fun j ↦ (e₁ j).val
  let A : Matrix (Fin n) (Fin n) (Option ℤ) :=
    Matrix.of fun i j ↦ if hne : (P i ∩ Q j).Nonempty then some hne.choose else none
  have hcell : ∀ (i j : Fin n) (x : ℤ), A i j = some x ↔ x ∈ P i ∧ x ∈ Q j := by
    intro i j x
    dsimp only [A, Matrix.of_apply]
    constructor
    · intro hA
      split_ifs at hA with hne
      · injection hA with hchoose
        rw [← hchoose]
        exact mem_inter.mp hne.choose_spec
    · rintro ⟨hxP, hxQ⟩
      have hmem : x ∈ P i ∩ Q j := mem_inter.mpr ⟨hxP, hxQ⟩
      split_ifs with hne
      · congr 1
        have hle : #(P i ∩ Q j) ≤ 1 :=
          hres.card_inter_le_one (by decide : (0 : Fin 2) ≠ 1) (e₀ i).property (e₁ j).property
        exact card_le_one.mp hle hne.choose hne.choose_spec x hmem
      · exact absurd ⟨x, hmem⟩ hne
  have hrow_eq : ∀ i : Fin n, heffterRowSet A i = P i := by
    intro i
    ext x
    rw [mem_heffterRowSet]
    refine ⟨fun ⟨j, hj⟩ ↦ ((hcell i j x).mp hj).1, fun hxP ↦ ?_⟩
    have hxV : x ∈ V := hres.subset_ground 0 (e₀ i).property hxP
    obtain ⟨B, hB, hxB⟩ := hres.exists_mem 1 hxV
    refine ⟨e₁.symm ⟨B, hB⟩, (hcell i (e₁.symm ⟨B, hB⟩) x).mpr ⟨hxP, ?_⟩⟩
    change x ∈ (e₁ (e₁.symm ⟨B, hB⟩)).val
    simpa using hxB
  have hcol_eq : ∀ j : Fin n, heffterColSet A j = Q j := by
    intro j
    ext x
    rw [mem_heffterColSet]
    refine ⟨fun ⟨i, hi⟩ ↦ ((hcell i j x).mp hi).2, fun hxQ ↦ ?_⟩
    have hxV : x ∈ V := hres.subset_ground 1 (e₁ j).property hxQ
    obtain ⟨B, hB, hxB⟩ := hres.exists_mem 0 hxV
    refine ⟨e₀.symm ⟨B, hB⟩, (hcell (e₀.symm ⟨B, hB⟩) j x).mpr ⟨?_, hxQ⟩⟩
    change x ∈ (e₀ (e₀.symm ⟨B, hB⟩)).val
    simpa using hxB
  have hentries_eq : heffterEntries A = V := by
    ext x
    rw [heffterEntries_def, mem_biUnion]
    refine ⟨?_, fun hxV ↦ ?_⟩
    · rintro ⟨i, -, hx⟩
      rw [hrow_eq i] at hx
      exact hres.subset_ground 0 (e₀ i).property hx
    · obtain ⟨B, hB, hxB⟩ := hres.exists_mem 0 hxV
      refine ⟨e₀.symm ⟨B, hB⟩, mem_univ _, ?_⟩
      rw [hrow_eq]
      change x ∈ (e₀ (e₀.symm ⟨B, hB⟩)).val
      simpa using hxB
  refine ⟨A, ⟨hn_pos, hk_pos, ?_, hentries_eq ▸ hV, fun i ↦ ?_, fun j ↦ ?_⟩,
    fun i ↦ (hrow_eq i).symm ▸ (e₀ i).property, fun j ↦ (hcol_eq j).symm ▸ (e₁ j).property⟩
  · intro i₁ j₁ i₂ j₂ x h₁ h₂
    obtain ⟨hxP₁, hxQ₁⟩ := (hcell i₁ j₁ x).mp h₁
    obtain ⟨hxP₂, hxQ₂⟩ := (hcell i₂ j₂ x).mp h₂
    have hPeq : P i₁ = P i₂ := by
      by_contra hne
      exact disjoint_left.mp (hres.pairwiseDisjoint 0 (e₀ i₁).property
          (e₀ i₂).property hne) hxP₁ hxP₂
    have hQeq : Q j₁ = Q j₂ := by
      by_contra hne
      exact disjoint_left.mp (hres.pairwiseDisjoint 1 (e₁ j₁).property
          (e₁ j₂).property hne) hxQ₁ hxQ₂
    exact ⟨e₀.injective (Subtype.ext hPeq), e₁.injective (Subtype.ext hQeq)⟩
  · rw [hrow_eq i]
    exact ⟨hres.card_block 0 (e₀ i).property, hzero 0 (P i) (e₀ i).property⟩
  · rw [hcol_eq j]
    exact ⟨hres.card_block 1 (e₁ j).property, hzero 1 (Q j) (e₁ j).property⟩

/-- Every degree-`2` zero-sum resolvable `(n * k, k; 2)` space on an integer half-set of
`[-n*k, n*k]` arises from a square integer Heffter array $H(n; k)$. -/
theorem exists_isIntegerHeffterArray_of_isResolvableSpace {n k : ℕ} {V : Finset ℤ}
    {classes : Fin 2 → Finset (Finset ℤ)}
    (hV : IsIntHalfSet (n * k) V)
    (hres : IsResolvableSpace V (n * k) k 2 classes)
    (hzero : ∀ idx : Fin 2, Finset.IsZeroSumBlocks (classes idx)) :
    ∃ A : Matrix (Fin n) (Fin n) (Option ℤ), IsIntegerHeffterArray n k A := by
  obtain ⟨A, hA, -, -⟩ := intersection_matrix_props hV hres hzero
  exact ⟨A, hA⟩

/-- Every degree-`2` zero-sum resolvable `(n * k, k; 2)` space on an integer half-set of
`[-n*k, n*k]` with even `k` and `k / 2` positive elements per block arises from a shiftable square
integer Heffter array. -/
theorem exists_isShiftableHeffterArray_of_isResolvableSpace {n k : ℕ} {V : Finset ℤ}
    {classes : Fin 2 → Finset (Finset ℤ)}
    (hV : IsIntHalfSet (n * k) V)
    (hres : IsResolvableSpace V (n * k) k 2 classes)
    (hzero : ∀ idx : Fin 2, Finset.IsZeroSumBlocks (classes idx))
    (heven : Even k)
    (hpos : ∀ idx : Fin 2, ∀ B ∈ classes idx, #(B.filter (0 < ·)) = k / 2) :
    ∃ A : Matrix (Fin n) (Fin n) (Option ℤ), IsShiftableHeffterArray n k A := by
  obtain ⟨A, hA, hrow_mem, hcol_mem⟩ := intersection_matrix_props hV hres hzero
  exact ⟨A, hA, heven, fun i ↦ hpos 0 _ (hrow_mem i), fun j ↦ hpos 1 _ (hcol_mem j)⟩

/-- Existence of a square integer Heffter array $H(n; k)$ is equivalent to existence of a
degree-`2` zero-sum resolvable `(n * k, k; 2)` space on an integer half-set of `[-n*k, n*k]`. -/
theorem exists_isIntegerHeffterArray_iff_exists_resolvableSpace (n k : ℕ) :
    (∃ A : Matrix (Fin n) (Fin n) (Option ℤ), IsIntegerHeffterArray n k A) ↔
      ∃ (V : Finset ℤ) (classes : Fin 2 → Finset (Finset ℤ)),
        IsIntHalfSet (n * k) V ∧ IsResolvableSpace V (n * k) k 2 classes ∧
          ∀ idx : Fin 2, Finset.IsZeroSumBlocks (classes idx) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨A, hA⟩
    exact ⟨heffterEntries A, ![univ.image (heffterRowSet A), univ.image (heffterColSet A)],
      hA.isIntHalfSet, hA.isResolvableSpace, hA.isZeroSumBlocks_classes⟩
  · rintro ⟨V, classes, hV, hres, hzero⟩
    exact exists_isIntegerHeffterArray_of_isResolvableSpace hV hres hzero

/-- Existence of a shiftable Heffter array $H(n; k)$ is equivalent to existence of a degree-`2`
zero-sum resolvable `(n * k, k; 2)` space on an integer half-set of `[-n*k, n*k]` with even `k` and
`k / 2` positive elements per block. -/
theorem exists_isShiftableHeffterArray_iff_exists_resolvableSpace (n k : ℕ) :
    (∃ A : Matrix (Fin n) (Fin n) (Option ℤ), IsShiftableHeffterArray n k A) ↔
      ∃ (V : Finset ℤ) (classes : Fin 2 → Finset (Finset ℤ)),
        IsIntHalfSet (n * k) V ∧ IsResolvableSpace V (n * k) k 2 classes ∧
          (∀ idx : Fin 2, Finset.IsZeroSumBlocks (classes idx)) ∧
          Even k ∧ ∀ idx : Fin 2, ∀ B ∈ classes idx, #(B.filter (0 < ·)) = k / 2 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨A, hA⟩
    exact ⟨heffterEntries A, ![univ.image (heffterRowSet A), univ.image (heffterColSet A)],
      hA.isIntegerHeffterArray.isIntHalfSet, hA.isIntegerHeffterArray.isResolvableSpace,
      hA.isIntegerHeffterArray.isZeroSumBlocks_classes, hA.even_k, fun idx _ hB ↦
        hA.card_pos_classes idx hB⟩
  · rintro ⟨V, classes, hV, hres, hzero, heven, hpos⟩
    exact exists_isShiftableHeffterArray_of_isResolvableSpace hV hres hzero heven hpos

end ResolvableEquivalence

/-! ### Section 4: Necessary Parameter Bounds and Concrete Base Witnesses -/

section BoundsAndWitnesses

/-- Every square integer Heffter array $H(n; k)$ satisfies `3 ≤ k`. -/
theorem IsIntegerHeffterArray.three_le_k {n k : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)}
    (h : IsIntegerHeffterArray n k A) : 3 ≤ k :=
  h.isHeffterSpace_zmod.three_le_blockSize

/-- Every square integer Heffter array $H(n; k)$ satisfies `k ≤ n`. -/
theorem IsIntegerHeffterArray.k_le_n {n k : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)}
    (h : IsIntegerHeffterArray n k A) : k ≤ n := by
  let i₀ : Fin n := ⟨0, h.n_pos⟩
  rw [← h.card_row i₀]
  exact card_heffterRowSet_le A i₀

/-- All filled entries of an integer Heffter array sum to zero in `ℤ`. -/
theorem IsIntegerHeffterArray.sum_entries_eq_zero {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) (Option ℤ)} (h : IsIntegerHeffterArray n k A) :
    ∑ x ∈ heffterEntries A, x = 0 := by
  rw [heffterEntries_def, sum_biUnion]
  · exact Finset.sum_eq_zero fun i _ ↦ h.sum_row i
  · intro i₁ _ i₂ _ hne
    exact h.pairwiseDisjoint_rows hne

/-- Necessary congruence condition for a square integer Heffter array $H(n; k)$:
`4 ∣ n * k ∨ (n * k) % 4 = 3`. -/
theorem IsIntegerHeffterArray.mod_four {n k : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)}
    (h : IsIntegerHeffterArray n k A) : 4 ∣ n * k ∨ (n * k) % 4 = 3 := by
  rw [← h.isIntHalfSet.even_sum_iff, h.sum_entries_eq_zero]
  exact Even.zero

/-- Every shiftable square integer Heffter array $H(n; k)$ satisfies `4 ≤ k`. -/
theorem IsShiftableHeffterArray.four_le_k {n k : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)}
    (h : IsShiftableHeffterArray n k A) : 4 ≤ k := by
  have h3 := h.isIntegerHeffterArray.three_le_k
  rcases h.even_k with ⟨m, rfl⟩
  omega

/-- Every shiftable square integer Heffter array $H(n; k)$ satisfies `4 ∣ n * k`. -/
theorem IsShiftableHeffterArray.four_dvd_mul {n k : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)}
    (h : IsShiftableHeffterArray n k A) : 4 ∣ n * k := by
  rcases h.isIntegerHeffterArray.mod_four with h4 | hrem
  · exact h4
  · exfalso
    rcases h.even_k with ⟨m, rfl⟩
    have : n * (m + m) = 2 * (n * m) := by ring
    omega

private def witnessFourThree : Matrix (Fin 4) (Fin 4) (Option ℤ) :=
  ![![none, some 1, some (-12), some 11],
    ![some (-4), none, some 10, some (-6)],
    ![some (-3), some 8, none, some (-5)],
    ![some 7, some (-9), some 2, none]]

/-- Explicit witness establishing the existence of a square integer Heffter array $H(4; 3)$. -/
theorem exists_isIntegerHeffterArray_four_three :
    ∃ A : Matrix (Fin 4) (Fin 4) (Option ℤ), IsIntegerHeffterArray 4 3 A := by
  refine ⟨witnessFourThree, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro i₁ j₁ i₂ j₂ x h₁ h₂
    revert i₁ j₁ i₂ j₂ x
    decide
  · rw [isIntHalfSet_iff]
    refine ⟨?_, by decide, ?_, ?_⟩
    · intro x hx; revert x; decide
    · intro x hx; revert x; decide
    · intro x hx1 hx12
      have hmem : x ∈ Icc (1 : ℤ) 12 := Finset.mem_Icc.mpr ⟨hx1, hx12⟩
      clear hx1 hx12
      revert x
      decide
  · intro i; revert i; decide
  · intro j; revert j; decide

private def witnessShiftableFourFour : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![11, 2, -10, -3],
    ![-12, -1, 9, 4],
    ![-7, -14, 6, 15],
    ![8, 13, -5, -16]]

/-- Explicit witness establishing the existence of a shiftable square integer Heffter array
$H(4; 4)$. -/
theorem exists_isShiftableHeffterArray_four_four :
    ∃ A : Matrix (Fin 4) (Fin 4) (Option ℤ), IsShiftableHeffterArray 4 4 A := by
  refine ⟨Matrix.of fun i j ↦ some (witnessShiftableFourFour i j),
    IsShiftableHeffterArray.of_total (by decide) ?_ ?_ ?_ ?_ (by decide) ?_ ?_⟩
  · intro p₁ p₂ heq
    revert p₁ p₂
    decide
  · rw [isIntHalfSet_iff]
    refine ⟨?_, by decide, ?_, ?_⟩
    · intro x hx; revert x; decide
    · intro x hx; revert x; decide
    · intro x hx1 hx16
      have hmem : x ∈ Icc (1 : ℤ) 16 := Finset.mem_Icc.mpr ⟨hx1, hx16⟩
      clear hx1 hx16
      revert x
      decide
  · intro i; revert i; decide
  · intro j; revert j; decide
  · intro i; revert i; decide
  · intro j; revert j; decide

end BoundsAndWitnesses

end BlockDesign
