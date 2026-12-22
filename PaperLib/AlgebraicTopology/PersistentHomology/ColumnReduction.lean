module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Gaussian Column Reduction and Pivot Invariance over a Field

This module develops Gaussian column reduction (left-to-right column elimination via multiplication
on the right by a unit upper-triangular matrix) for finite matrices `A : Matrix (Fin m) (Fin n) K`
over a field `K`.

## Main declarations

- `Matrix.colPivot`, `Matrix.columnPivot`: largest nonzero row index (`Option (Fin m)`) of a
  vector or matrix column, returning `none` if and only if the column is zero.
- `Matrix.IsColumnReduced`: predicate asserting that all nonzero columns have pairwise distinct
  pivot rows.
- `Matrix.IsUpperTriangularUnit`: predicate asserting that a square matrix is upper-triangular with
  ones on the diagonal, closed under multiplication and inversion.
- `Matrix.IsColumnReductionOf`: predicate asserting that `R` is column-reduced and `R = A * V` for
  some unit upper-triangular matrix `V`.
- `Matrix.columnPivot_eq_of_isColumnReductionOf`: uniqueness of the pivot sequence across all
  Gaussian column reductions of the same matrix `A`.
- `Matrix.exists_isColumnReductionOf`, `Matrix.columnReduce`: existence and canonical choice of a
  Gaussian column reduction for every matrix over a field `K`.
- `Matrix.rank_eq_of_isColumnReductionOf`, `Matrix.rank_columnReduce`,
  `Matrix.rank_eq_card_pivots_of_isColumnReduced`,
  `Matrix.rank_eq_cols_iff_forall_pivot_isSome`: rank preservation and full-column-rank
  characterization via non-vanishing pivots.
- `Matrix.isColumnReductionOf_prefix`: prefix restriction of a Gaussian column reduction to the
  first `k` columns.
- `Matrix.columnPivot_columnReduce_mul_upper`, `Matrix.columnPivot_columnReduce_mul_left_upper`:
  invariance of reduced column pivots under right and left invertible upper-triangular basis
  changes.

## References

* Álvaro Torras-Casas, Eduardo Paluzo-Hidalgo, Rocio Gonzalez-Diaz, *Topological Quality of
  Subsets via Persistence Matching Diagrams*, arXiv:2306.02411 (2023) (source licensed under CC
  BY 4.0).
-/

public section

namespace Matrix

section ColumnReduction

variable {K : Type*} [Field K] {m n : ℕ}

/-- The pivot row index of a column `v : Fin m → K`: the largest row index `i : Fin m` with
`v i ≠ 0`, or `none` if `v = 0`. -/
@[expose]
noncomputable def colPivot (v : Fin m → K) : Option (Fin m) := by
  classical
  exact if h : ∃ i : Fin m, v i ≠ 0 then
    some (Finset.univ.filter (fun i : Fin m ↦ v i ≠ 0) |>.max'
      (let ⟨i, hi⟩ := h; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩))
  else none

/-- `colPivot v = none` if and only if `v = 0`. -/
@[simp, grind =]
lemma colPivot_eq_none_iff {v : Fin m → K} : colPivot v = none ↔ v = 0 := by
  classical
  unfold colPivot
  split_ifs with h
  · constructor
    · intro hnone; cases hnone
    · intro hv; subst hv; rcases h with ⟨i, hi⟩; exact (hi rfl).elim
  · push Not at h
    exact ⟨fun _ ↦ funext h, fun _ ↦ rfl⟩

/-- `colPivot v = some i` if and only if `v i ≠ 0` and `v r = 0` for all `r > i`. -/
lemma colPivot_eq_some_iff {v : Fin m → K} {i : Fin m} :
    colPivot v = some i ↔ v i ≠ 0 ∧ ∀ r : Fin m, i < r → v r = 0 := by
  classical
  unfold colPivot
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · intro heq
      subst heq
      set S := Finset.univ.filter (fun r : Fin m ↦ v r ≠ 0)
      have hne : S.Nonempty :=
        let ⟨r, hr⟩ := h; ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
      have hmem := Finset.max'_mem S hne
      rw [Finset.mem_filter] at hmem
      refine ⟨hmem.2, fun r hr ↦ ?_⟩
      by_contra hvr
      have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hvr⟩
      exact not_le_of_gt hr (Finset.le_max' S r hrS)
    · rintro ⟨hvi, hgt⟩
      set S := Finset.univ.filter (fun r : Fin m ↦ v r ≠ 0)
      have hne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩⟩
      apply le_antisymm
      · refine Finset.max'_le S hne i fun r hr ↦ ?_
        rw [Finset.mem_filter] at hr
        by_contra hnot
        exact hr.2 (hgt r (lt_of_not_ge hnot))
      · exact Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩)
  · push Not at h
    simp only [false_iff, not_and]
    intro hvi
    exact (hvi (h i)).elim

/-- Scaling a column by a nonzero scalar preserves its pivot row. -/
@[simp]
lemma colPivot_smul {c : K} (hc : c ≠ 0) (v : Fin m → K) :
    colPivot (c • v) = colPivot v := by
  cases hv : colPivot v with
  | none =>
    rw [colPivot_eq_none_iff.mp hv, smul_zero, colPivot_eq_none_iff]
  | some i =>
    have hi := colPivot_eq_some_iff.mp hv
    rw [colPivot_eq_some_iff]
    exact ⟨mul_ne_zero hc hi.1, fun r hr ↦ by simp [hi.2 r hr]⟩

/-- The pivot row of column `j` of a matrix `A : Matrix (Fin m) (Fin n) K`. -/
@[expose]
noncomputable def columnPivot (A : Matrix (Fin m) (Fin n) K) (j : Fin n) : Option (Fin m) :=
  colPivot (fun i ↦ A i j)

/-- Definitional unfolding of `Matrix.columnPivot`. -/
lemma columnPivot_def (A : Matrix (Fin m) (Fin n) K) (j : Fin n) :
    A.columnPivot j = colPivot (fun i ↦ A i j) := rfl

/-- A matrix `R : Matrix (Fin m) (Fin n) K` is column-reduced if all nonzero columns have pairwise
distinct pivot rows. -/
@[expose]
def IsColumnReduced (R : Matrix (Fin m) (Fin n) K) : Prop :=
  ∀ j₁ j₂ : Fin n, ∀ i : Fin m,
    R.columnPivot j₁ = some i → R.columnPivot j₂ = some i → j₁ = j₂

/-- Unfolding characterization of `Matrix.IsColumnReduced`. -/
@[grind =]
lemma isColumnReduced_iff {R : Matrix (Fin m) (Fin n) K} :
    R.IsColumnReduced ↔
      ∀ j₁ j₂ : Fin n, ∀ i : Fin m,
        R.columnPivot j₁ = some i → R.columnPivot j₂ = some i → j₁ = j₂ := Iff.rfl

/-- An invertible upper-triangular matrix `V : Matrix (Fin n) (Fin n) K` with ones on the diagonal:
`V j j = 1` for all `j` and `V k j = 0` for `j < k`. -/
@[expose]
def IsUpperTriangularUnit (V : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ j : Fin n, V j j = 1) ∧ ∀ ⦃k j : Fin n⦄, j < k → V k j = 0

/-- Unfolding characterization of `Matrix.IsUpperTriangularUnit`. -/
@[grind =]
lemma isUpperTriangularUnit_iff {V : Matrix (Fin n) (Fin n) K} :
    V.IsUpperTriangularUnit ↔ (∀ j : Fin n, V j j = 1) ∧ ∀ ⦃k j : Fin n⦄, j < k → V k j = 0 :=
  Iff.rfl

/-- A matrix `R` is a Gaussian column reduction of `A` if `R` is column-reduced and `R = A * V` for
some unit upper-triangular matrix `V` (representing left-to-right column additions). -/
@[expose]
def IsColumnReductionOf (R A : Matrix (Fin m) (Fin n) K) : Prop :=
  R.IsColumnReduced ∧ ∃ V : Matrix (Fin n) (Fin n) K, V.IsUpperTriangularUnit ∧ R = A * V

/-- Unfolding characterization of `Matrix.IsColumnReductionOf`. -/
@[grind =]
lemma isColumnReductionOf_iff {R A : Matrix (Fin m) (Fin n) K} :
    R.IsColumnReductionOf A ↔
      R.IsColumnReduced ∧ ∃ V : Matrix (Fin n) (Fin n) K, V.IsUpperTriangularUnit ∧ R = A * V :=
  Iff.rfl

/-- Every unit upper-triangular matrix is upper block-triangular with respect to `id`. -/
theorem IsUpperTriangularUnit.blockTriangular {V : Matrix (Fin n) (Fin n) K}
    (hV : V.IsUpperTriangularUnit) : V.BlockTriangular id :=
  fun _ _ hkj ↦ hV.2 hkj

/-- Every unit upper-triangular matrix is invertible (`IsUnit V.det`). -/
theorem isUnit_det_of_isUpperTriangularUnit {V : Matrix (Fin n) (Fin n) K}
    (hV : V.IsUpperTriangularUnit) : IsUnit V.det := by
  rw [Matrix.det_of_isUpperTriangular hV.blockTriangular]
  have hprod : ∏ j : Fin n, V j j = 1 := Finset.prod_eq_one fun j _ ↦ hV.1 j
  rw [hprod]
  exact isUnit_one

/-- Product of two unit upper-triangular matrices is unit upper-triangular. -/
theorem isUpperTriangularUnit_mul {V₁ V₂ : Matrix (Fin n) (Fin n) K}
    (h₁ : V₁.IsUpperTriangularUnit) (h₂ : V₂.IsUpperTriangularUnit) :
    (V₁ * V₂).IsUpperTriangularUnit := by
  refine ⟨fun j ↦ ?_, fun k j hjk ↦ ?_⟩
  · rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [h₁.1 j, h₂.1 j, mul_one]
    · intro l _ hlj
      rcases lt_or_gt_of_ne hlj with hlt | hgt
      · rw [h₁.2 hlt, zero_mul]
      · rw [h₂.2 hgt, mul_zero]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rcases le_or_gt l j with hlj | hjl
    · rw [h₁.2 (lt_of_le_of_lt hlj hjk), zero_mul]
    · rw [h₂.2 hjl, mul_zero]

/-- The identity matrix is unit upper-triangular. -/
lemma isUpperTriangularUnit_one : (1 : Matrix (Fin n) (Fin n) K).IsUpperTriangularUnit :=
  ⟨fun j ↦ by simp, fun k j hjk ↦ by simp [ne_of_gt hjk]⟩

/-- The inverse of a unit upper-triangular matrix is unit upper-triangular. -/
theorem isUpperTriangularUnit_inv {V : Matrix (Fin n) (Fin n) K}
    (hV : V.IsUpperTriangularUnit) : V⁻¹.IsUpperTriangularUnit := by
  have hdet : IsUnit V.det := isUnit_det_of_isUpperTriangularUnit hV
  have hmul : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hdet
  have hmain : ∀ d : ℕ, ∀ k : Fin n, n - 1 - k.val = d →
      (∀ j : Fin n, j < k → V⁻¹ k j = 0) ∧ V⁻¹ k k = 1 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro k hd
      have hbelow : ∀ l : Fin n, k < l →
          (∀ j : Fin n, j < l → V⁻¹ l j = 0) ∧ V⁻¹ l l = 1 := by
        intro l hkl
        have hdl : n - 1 - l.val < d := by omega
        exact ih (n - 1 - l.val) hdl l rfl
      refine ⟨fun j hjk ↦ ?_, ?_⟩
      · have heq : (V * V⁻¹) k j = 0 := by
          rw [hmul, Matrix.one_apply, ite_eq_right (ne_of_gt hjk)]
        rw [Matrix.mul_apply, Finset.sum_eq_single k] at heq
        · rwa [hV.1 k, one_mul] at heq
        · intro l _ hlk
          rcases lt_or_gt_of_ne hlk with hlt | hgt
          · rw [hV.2 hlt, zero_mul]
          · rw [(hbelow l hgt).1 j (hjk.trans hgt), mul_zero]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      · have heq : (V * V⁻¹) k k = 1 := by
          rw [hmul, Matrix.one_apply, ite_eq_left rfl]
        rw [Matrix.mul_apply, Finset.sum_eq_single k] at heq
        · rwa [hV.1 k, one_mul] at heq
        · intro l _ hlk
          rcases lt_or_gt_of_ne hlk with hlt | hgt
          · rw [hV.2 hlt, zero_mul]
          · rw [(hbelow l hgt).1 k hgt, mul_zero]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
  exact ⟨fun j ↦ (hmain (n - 1 - j.val) j rfl).2, fun k j hjk ↦ (hmain (n - 1 -
    k.val) k rfl).1 j hjk⟩

private lemma colPivot_sum_eq_max {R : Matrix (Fin m) (Fin n) K} (hR : R.IsColumnReduced)
    (c : Fin n → K) {j : Fin n} (hcj : c j ≠ 0) (hj_ge : ∀ l : Fin n, j < l → c l = 0)
    {i : Fin m} (hpiv : R.columnPivot j = some i) :
    ∃ l : Fin n, l ≤ j ∧ c l ≠ 0 ∧ ∃ p : Fin m, R.columnPivot l = some p ∧ i ≤ p ∧
      colPivot (fun r ↦ ∑ t : Fin n, R r t * c t) = some p := by
  classical
  let act := Finset.univ.filter fun t : Fin n ↦ c t ≠ 0 ∧ (R.columnPivot t).isSome
  have hj_act : j ∈ act := by
    simp only [act, Finset.mem_filter, Finset.mem_univ, true_and, hpiv, Option.isSome_some]
    exact ⟨hcj, trivial⟩
  let pivs : Finset (Fin m) := act.biUnion fun t ↦ (R.columnPivot t).toFinset
  have hi_mem : i ∈ pivs := by
    refine Finset.mem_biUnion.mpr ⟨j, hj_act, ?_⟩
    simp [hpiv]
  have hpivs_ne : pivs.Nonempty := ⟨i, hi_mem⟩
  set p := pivs.max' hpivs_ne
  have hip : i ≤ p := Finset.le_max' pivs i hi_mem
  have hp_mem : p ∈ pivs := Finset.max'_mem pivs hpivs_ne
  rcases Finset.mem_biUnion.mp hp_mem with ⟨l, hl_act, hpl⟩
  simp only [Option.mem_toFinset] at hpl
  have hcl : c l ≠ 0 := (Finset.mem_filter.mp hl_act).2.1
  have hlj : l ≤ j := by
    by_contra hnot
    exact hcl (hj_ge l (lt_of_not_ge hnot))
  refine ⟨l, hlj, hcl, p, hpl, hip, ?_⟩
  rw [colPivot_eq_some_iff]
  have hl_spec := colPivot_eq_some_iff.mp hpl
  refine ⟨?_, fun r hr ↦ ?_⟩
  · have hsum : (∑ t : Fin n, R p t * c t) = R p l * c l := by
      refine Finset.sum_eq_single l (fun t _ htl ↦ ?_) (fun h ↦ (h (Finset.mem_univ l)).elim)
      by_cases hct : c t = 0
      · simp [hct]
      · cases hpt : R.columnPivot t with
        | none =>
          have ht0 : (fun r ↦ R r t) = 0 := colPivot_eq_none_iff.mp hpt
          have hRpt : R p t = 0 := congrFun ht0 p
          simp [hRpt]
        | some q =>
          have hq_mem : q ∈ pivs := Finset.mem_biUnion.mpr
            ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hct, by simp [hpt]⟩, by simp [hpt]⟩
          have hqp : q ≤ p := Finset.le_max' pivs q hq_mem
          have hq_ne : q ≠ p := fun heq ↦ htl (hR t l p (heq ▸ hpt) hpl)
          have hqlt : q < p := lt_of_le_of_ne hqp hq_ne
          have hRpt : R p t = 0 := (colPivot_eq_some_iff.mp hpt).2 p hqlt
          simp [hRpt]
    rw [hsum]
    exact mul_ne_zero hl_spec.1 hcl
  · refine Finset.sum_eq_zero fun t _ ↦ ?_
    by_cases hct : c t = 0
    · simp [hct]
    · cases hpt : R.columnPivot t with
      | none =>
        have ht0 : (fun r ↦ R r t) = 0 := colPivot_eq_none_iff.mp hpt
        have hRrt : R r t = 0 := congrFun ht0 r
        simp [hRrt]
      | some q =>
        have hq_mem : q ∈ pivs := Finset.mem_biUnion.mpr
          ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hct, by simp [hpt]⟩, by simp [hpt]⟩
        have hqp : q ≤ p := Finset.le_max' pivs q hq_mem
        have hRrt : R r t = 0 := (colPivot_eq_some_iff.mp hpt).2 r (lt_of_le_of_lt hqp hr)
        simp [hRrt]

/-- Uniqueness of pivot rows across all Gaussian column reductions of the same matrix `A`:
if both `R₁` and `R₂` are column reductions of `A`, then `R₁.columnPivot j = R₂.columnPivot j`
for every column `j`. -/
theorem columnPivot_eq_of_isColumnReductionOf {R₁ R₂ A : Matrix (Fin m) (Fin n) K}
    (h₁ : R₁.IsColumnReductionOf A) (h₂ : R₂.IsColumnReductionOf A) (j : Fin n) :
    R₁.columnPivot j = R₂.columnPivot j := by
  rcases h₁ with ⟨hR₁, V₁, hV₁, rfl⟩
  rcases h₂ with ⟨hR₂, V₂, hV₂, rfl⟩
  have hU_eq : A * V₂ = (A * V₁) * (V₁⁻¹ * V₂) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc V₁,
      Matrix.mul_nonsing_inv V₁ (isUnit_det_of_isUpperTriangularUnit hV₁), Matrix.one_mul]
  have hW_eq : A * V₁ = (A * V₂) * (V₂⁻¹ * V₁) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc V₂,
      Matrix.mul_nonsing_inv V₂ (isUnit_det_of_isUpperTriangularUnit hV₂), Matrix.one_mul]
  have hU : (V₁⁻¹ * V₂).IsUpperTriangularUnit :=
    isUpperTriangularUnit_mul (isUpperTriangularUnit_inv hV₁) hV₂
  have hW : (V₂⁻¹ * V₁).IsUpperTriangularUnit :=
    isUpperTriangularUnit_mul (isUpperTriangularUnit_inv hV₂) hV₁
  suffices h : ∀ k : ℕ, ∀ (hk : k < n),
      (A * V₁).columnPivot ⟨k, hk⟩ = (A * V₂).columnPivot ⟨k, hk⟩ from h j.val j.isLt
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    set j₀ : Fin n := ⟨k, hk⟩
    have hcol₂ : (fun r ↦ (A * V₂) r j₀) =
        fun r ↦ ∑ t : Fin n, (A * V₁) r t * (V₁⁻¹ * V₂) t j₀ := by
      funext r
      rw [hU_eq, Matrix.mul_apply]
    have hcol₁ : (fun r ↦ (A * V₁) r j₀) =
        fun r ↦ ∑ t : Fin n, (A * V₂) r t * (V₂⁻¹ * V₁) t j₀ := by
      funext r
      rw [hW_eq, Matrix.mul_apply]
    cases hp₁ : (A * V₁).columnPivot j₀ with
    | none =>
      cases hp₂ : (A * V₂).columnPivot j₀ with
      | none => rfl
      | some i₂ =>
        obtain ⟨l, _, _, _, _, _, hcp⟩ := colPivot_sum_eq_max hR₂
          (fun t ↦ (V₂⁻¹ * V₁) t j₀) (by rw [hW.1 j₀]; exact one_ne_zero)
          (fun t ht ↦ hW.2 ht) hp₂
        rw [← hcol₁] at hcp
        rw [columnPivot_def] at hp₁
        rw [hp₁] at hcp
        cases hcp
    | some i₁ =>
      obtain ⟨l, hlj, _, p, hpl, _, hcp⟩ := colPivot_sum_eq_max hR₁
        (fun t ↦ (V₁⁻¹ * V₂) t j₀) (by rw [hU.1 j₀]; exact one_ne_zero)
        (fun t ht ↦ hU.2 ht) hp₁
      rw [← hcol₂] at hcp
      have hp₂ : (A * V₂).columnPivot j₀ = some p := hcp
      by_cases hlt : l < j₀
      · have heq_l : (A * V₁).columnPivot l = (A * V₂).columnPivot l := ih l.val hlt l.isLt
        have hlj_eq : l = j₀ := hR₂ l j₀ p (heq_l ▸ hpl) hp₂
        exact (ne_of_lt hlt hlj_eq).elim
      · have hle_eq : l = j₀ := le_antisymm hlj (le_of_not_gt hlt)
        subst hle_eq
        rw [hp₁] at hpl
        cases hpl
        exact hp₂.symm

/-- Existence of a Gaussian column reduction for every matrix `A : Matrix (Fin m) (Fin n) K` over a
field `K`. -/
theorem exists_isColumnReductionOf (A : Matrix (Fin m) (Fin n) K) :
    ∃ R : Matrix (Fin m) (Fin n) K, R.IsColumnReductionOf A := by
  classical
  suffices h : ∀ k : ℕ, k ≤ n →
      ∃ V : Matrix (Fin n) (Fin n) K, V.IsUpperTriangularUnit ∧
        ∀ j₁ j₂ : Fin n, j₁.val < k → j₂.val < k → ∀ i : Fin m,
          (A * V).columnPivot j₁ = some i → (A * V).columnPivot j₂ = some i → j₁ = j₂ by
    obtain ⟨V, hV, hred⟩ := h n le_rfl
    exact ⟨A * V, fun j₁ j₂ i h₁ h₂ ↦ hred j₁ j₂ j₁.isLt j₂.isLt i h₁ h₂, V, hV, rfl⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨1, isUpperTriangularUnit_one, fun j₁ _ hj₁ ↦ (Nat.not_lt_zero _ hj₁).elim⟩
  | succ k ih =>
    intro hk
    obtain ⟨V₀, hV₀, hred₀⟩ := ih (Nat.le_of_succ_le hk)
    let j₀ : Fin n := ⟨k, hk⟩
    have hj₀_val : j₀.val = k := rfl
    have hstep : ∀ d : ℕ, ∀ V : Matrix (Fin n) (Fin n) K, V.IsUpperTriangularUnit →
        (∀ j₁ j₂ : Fin n, j₁.val < k → j₂.val < k → ∀ i : Fin m,
          (A * V).columnPivot j₁ = some i → (A * V).columnPivot j₂ = some i → j₁ = j₂) →
        (∀ i : Fin m, (A * V).columnPivot j₀ = some i → i.val < d) →
        ∃ V' : Matrix (Fin n) (Fin n) K, V'.IsUpperTriangularUnit ∧
          ∀ j₁ j₂ : Fin n, j₁.val < k + 1 → j₂.val < k + 1 → ∀ i : Fin m,
            (A * V').columnPivot j₁ = some i → (A * V').columnPivot j₂ = some i → j₁ = j₂ := by
      intro d
      induction d with
      | zero =>
        intro V hV hred hlt0
        refine ⟨V, hV, fun j₁ j₂ hj₁ hj₂ i h₁ h₂ ↦ ?_⟩
        by_cases h1k : j₁.val < k
        · by_cases h2k : j₂.val < k
          · exact hred j₁ j₂ h1k h2k i h₁ h₂
          · have h2eq : j₂ = j₀ := Fin.ext (show j₂.val = k by omega)
            subst h2eq
            exact (Nat.not_lt_zero _ (hlt0 i h₂)).elim
        · have h1eq : j₁ = j₀ := Fin.ext (show j₁.val = k by omega)
          subst h1eq
          exact (Nat.not_lt_zero _ (hlt0 i h₁)).elim
      | succ d ihd =>
        intro V hV hred hlt
        cases hp : (A * V).columnPivot j₀ with
        | none =>
          refine ⟨V, hV, fun j₁ j₂ hj₁ hj₂ i h₁ h₂ ↦ ?_⟩
          by_cases h1k : j₁.val < k
          · by_cases h2k : j₂.val < k
            · exact hred j₁ j₂ h1k h2k i h₁ h₂
            · have h2eq : j₂ = j₀ := Fin.ext (show j₂.val = k by omega)
              subst h2eq
              rw [hp] at h₂; cases h₂
          · have h1eq : j₁ = j₀ := Fin.ext (show j₁.val = k by omega)
            subst h1eq
            rw [hp] at h₁; cases h₁
        | some i₀ =>
          by_cases hclash : ∃ l : Fin n, l.val < k ∧ (A * V).columnPivot l = some i₀
          · rcases hclash with ⟨l, hlk, hpl⟩
            let c : K := (A * V) i₀ j₀ / (A * V) i₀ l
            let E : Matrix (Fin n) (Fin n) K :=
              1 + Matrix.of (fun r s ↦ if r = l ∧ s = j₀ then -c else 0)
            have hlj₀ : l < j₀ := hlk
            have hE : E.IsUpperTriangularUnit := by
              refine ⟨fun s ↦ ?_, fun r s hrs ↦ ?_⟩
              · simp only [E, Matrix.add_apply, Matrix.one_apply_eq, Matrix.of_apply]
                have hne : ¬ (s = l ∧ s = j₀) := fun ⟨h1, h2⟩ ↦ ne_of_lt hlj₀ (h1.symm.trans h2)
                simp [hne]
              · simp only [E, Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hrs), zero_add,
                  Matrix.of_apply]
                have hne : ¬ (r = l ∧ s = j₀) := fun ⟨h1, h2⟩ ↦
                  not_lt_of_ge hlj₀.le (h1 ▸ h2 ▸ hrs)
                simp [hne]
            have hVE : (V * E).IsUpperTriangularUnit := isUpperTriangularUnit_mul hV hE
            have hcol_ne : ∀ s : Fin n, s ≠ j₀ →
                (fun r ↦ (A * (V * E)) r s) = fun r ↦ (A * V) r s := by
              intro s hs
              funext r
              rw [← Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single s]
              · simp [E, hs]
              · intro t _ hts
                simp [E, Matrix.one_apply_ne hts, hs]
              · intro hs'; exact (hs' (Finset.mem_univ s)).elim
            have hcol_j₀ : ∀ r : Fin m,
                (A * (V * E)) r j₀ = (A * V) r j₀ - c * (A * V) r l := by
              intro r
              rw [← Matrix.mul_assoc, Matrix.mul_apply]
              have hsum : (∑ t : Fin n, (A * V) r t * E t j₀) =
                  (A * V) r j₀ * 1 + (A * V) r l * (-c) := by
                rw [Finset.sum_eq_add j₀ l (ne_of_gt hlj₀)]
                · simp [E, ne_of_gt hlj₀, ne_of_lt hlj₀]
                · intro t _ hne
                  simp [E, Matrix.one_apply_ne hne.1, hne.2]
                · intro h; exact (h (Finset.mem_univ j₀)).elim
                · intro h; exact (h (Finset.mem_univ l)).elim
              rw [hsum]
              ring
            have hred' : ∀ j₁ j₂ : Fin n, j₁.val < k → j₂.val < k → ∀ i : Fin m,
                (A * (V * E)).columnPivot j₁ = some i →
                (A * (V * E)).columnPivot j₂ = some i → j₁ = j₂ := by
              intro j₁ j₂ hj₁ hj₂ i h₁ h₂
              have h1ne : j₁ ≠ j₀ := fun heq ↦ by
                have : j₁.val = k := congrArg Fin.val heq
                omega
              have h2ne : j₂ ≠ j₀ := fun heq ↦ by
                have : j₂.val = k := congrArg Fin.val heq
                omega
              rw [columnPivot_def, hcol_ne j₁ h1ne] at h₁
              rw [columnPivot_def, hcol_ne j₂ h2ne] at h₂
              exact hred j₁ j₂ hj₁ hj₂ i h₁ h₂
            have hlt' : ∀ i : Fin m, (A * (V * E)).columnPivot j₀ = some i → i.val < d := by
              intro i hi
              have hi_spec := colPivot_eq_some_iff.mp hi
              have hi₀_lt : i₀.val < d + 1 := hlt i₀ hp
              have hle_i₀ : i < i₀ := by
                by_contra hnot
                have hge : i₀ ≤ i := le_of_not_gt hnot
                rcases eq_or_lt_of_le hge with h_eq | hgt
                · subst h_eq
                  have hne0 : (A * V) i₀ l ≠ 0 := (colPivot_eq_some_iff.mp hpl).1
                  have hzero : (A * (V * E)) i₀ j₀ = 0 := by
                    rw [hcol_j₀ i₀]
                    simp [c, div_mul_cancel₀ _ hne0]
                  exact hi_spec.1 hzero
                · have h1 : (A * V) i j₀ = 0 := (colPivot_eq_some_iff.mp hp).2 i hgt
                  have h2 : (A * V) i l = 0 := (colPivot_eq_some_iff.mp hpl).2 i hgt
                  have hzero : (A * (V * E)) i j₀ = 0 := by rw [hcol_j₀ i, h1, h2]; ring
                  exact hi_spec.1 hzero
              exact Nat.lt_of_lt_of_le hle_i₀ (Nat.le_of_lt_succ hi₀_lt)
            exact ihd (V * E) hVE hred' hlt'
          · push Not at hclash
            refine ⟨V, hV, fun j₁ j₂ hj₁ hj₂ i h₁ h₂ ↦ ?_⟩
            by_cases h1k : j₁.val < k
            · by_cases h2k : j₂.val < k
              · exact hred j₁ j₂ h1k h2k i h₁ h₂
              · have h2eq : j₂ = j₀ := Fin.ext (show j₂.val = k by omega)
                subst h2eq
                rw [hp] at h₂
                cases h₂
                exact (hclash j₁ h1k h₁).elim
            · by_cases h2k : j₂.val < k
              · have h1eq : j₁ = j₀ := Fin.ext (show j₁.val = k by omega)
                subst h1eq
                rw [hp] at h₁
                cases h₁
                exact (hclash j₂ h2k h₂).elim
              · exact Fin.ext (by omega)
    exact hstep m V₀ hV₀ hred₀ (fun i _ ↦ i.isLt)

/-- A canonical Gaussian column reduction of `A : Matrix (Fin m) (Fin n) K`. Its pivot rows are
uniquely determined by `A`. -/
noncomputable def columnReduce (A : Matrix (Fin m) (Fin n) K) : Matrix (Fin m) (Fin n) K :=
  (exists_isColumnReductionOf A).choose

/-- `A.columnReduce` is a Gaussian column reduction of `A`. -/
theorem isColumnReductionOf_columnReduce (A : Matrix (Fin m) (Fin n) K) :
    A.columnReduce.IsColumnReductionOf A :=
  (exists_isColumnReductionOf A).choose_spec

/-- `A.columnReduce` is column-reduced. -/
theorem isColumnReduced_columnReduce (A : Matrix (Fin m) (Fin n) K) :
    A.columnReduce.IsColumnReduced :=
  (isColumnReductionOf_columnReduce A).1

/-- Any Gaussian column reduction of `A` has the same column pivots as `A.columnReduce`. -/
theorem columnPivot_eq_columnReduce {R A : Matrix (Fin m) (Fin n) K}
    (hR : R.IsColumnReductionOf A) (j : Fin n) :
    R.columnPivot j = A.columnReduce.columnPivot j :=
  columnPivot_eq_of_isColumnReductionOf hR (isColumnReductionOf_columnReduce A) j

/-- Column reduction preserves matrix rank. -/
theorem rank_eq_of_isColumnReductionOf {R A : Matrix (Fin m) (Fin n) K}
    (hR : R.IsColumnReductionOf A) : R.rank = A.rank := by
  rcases hR with ⟨_, V, hV, rfl⟩
  have hunit : IsUnit V.det := isUnit_det_of_isUpperTriangularUnit hV
  exact Matrix.rank_mul_eq_left_of_isUnit_det V A hunit

/-- `A.columnReduce` has the same rank as `A`. -/
@[simp]
theorem rank_columnReduce (A : Matrix (Fin m) (Fin n) K) : A.columnReduce.rank = A.rank :=
  rank_eq_of_isColumnReductionOf (isColumnReductionOf_columnReduce A)

/-- The nonzero columns of a column-reduced matrix are linearly independent, so its rank equals
the number of columns with a non-`none` pivot. -/
theorem rank_eq_card_pivots_of_isColumnReduced {R : Matrix (Fin m) (Fin n) K}
    (hR : R.IsColumnReduced) :
    R.rank = (Finset.univ.filter fun j : Fin n ↦ (R.columnPivot j).isSome).card := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (R.columnPivot j).isSome
  have hli : LinearIndependent K (fun j : S ↦ (fun r : Fin m ↦ R r j.val)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    push Not at hne
    let T := Finset.univ.filter fun j : S ↦ g j ≠ 0
    have hTne : T.Nonempty :=
      let ⟨j, hj⟩ := hne; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let piv : S → Fin m := fun j ↦
      Option.get (R.columnPivot j.val) (Finset.mem_filter.mp j.property).2
    have hpiv_eq : ∀ j : S, R.columnPivot j.val = some (piv j) :=
      fun j ↦ (Option.some_get _).symm
    let P := T.image piv
    have hPne : P.Nonempty := hTne.image piv
    set p := P.max' hPne
    rcases Finset.mem_image.mp (Finset.max'_mem P hPne) with ⟨j₀, hj₀T, hpj₀⟩
    have hpiv_j₀ : R.columnPivot j₀.val = some p := by rw [hpiv_eq j₀, hpj₀]
    have hval := congrFun hg p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
    rw [Finset.sum_eq_single j₀] at hval
    · have hRp : R p j₀.val ≠ 0 := (colPivot_eq_some_iff.mp hpiv_j₀).1
      have hgj₀ : g j₀ ≠ 0 := (Finset.mem_filter.mp hj₀T).2
      exact mul_ne_zero hgj₀ hRp hval
    · intro j _ hjj₀
      by_cases hgj : g j = 0
      · simp [hgj]
      · have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgj⟩
        have hle : piv j ≤ p := Finset.le_max' P (piv j) (Finset.mem_image_of_mem piv hjT)
        have hne_piv : piv j ≠ p := fun heq ↦
          hjj₀ (Subtype.ext (hR j.val j₀.val p (heq ▸ hpiv_eq j) hpiv_j₀))
        have hlt : piv j < p := lt_of_le_of_ne hle hne_piv
        have hRp : R p j.val = 0 := (colPivot_eq_some_iff.mp (hpiv_eq j)).2 p hlt
        simp [hRp]
    · intro h; exact (h (Finset.mem_univ j₀)).elim
  have hspan : LinearMap.range R.mulVecLin =
      Submodule.span K (Set.range fun j : S ↦ (fun r : Fin m ↦ R r j.val)) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hvec : R.mulVecLin v = ∑ j : Fin n, v j • (fun r : Fin m ↦ R r j) := by
        funext r
        simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [hvec]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      by_cases hj : (R.columnPivot j).isSome
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, hj⟩⟩, rfl⟩)
      · have hnone : R.columnPivot j = none := Option.not_isSome_iff_eq_none.mp hj
        have hcol0 : (fun r ↦ R r j) = 0 := colPivot_eq_none_iff.mp hnone
        rw [hcol0, smul_zero]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨Pi.single j.val 1, ?_⟩
      funext r
      simp [Matrix.mulVec_single]
  rw [← Matrix.finrank_range_mulVecLin, hspan, finrank_span_eq_card hli, Fintype.card_coe]

/-- A matrix `A : Matrix (Fin m) (Fin n) K` has full column rank `A.rank = n` if and only if every
column of `A.columnReduce` is nonzero (i.e. has a pivot `some i`). -/
theorem rank_eq_cols_iff_forall_pivot_isSome (A : Matrix (Fin m) (Fin n) K) :
    A.rank = n ↔ ∀ j : Fin n, (A.columnReduce.columnPivot j).isSome := by
  rw [← rank_columnReduce A,
    rank_eq_card_pivots_of_isColumnReduced (isColumnReduced_columnReduce A)]
  have hle : (Finset.univ.filter fun j : Fin n ↦ (A.columnReduce.columnPivot j).isSome) ⊆
      Finset.univ := Finset.filter_subset _ _
  constructor
  · intro hcard j
    have heq : (Finset.univ.filter fun j : Fin n ↦ (A.columnReduce.columnPivot j).isSome) =
        Finset.univ := Finset.eq_of_subset_of_card_le hle
      (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    have hj : j ∈ Finset.univ.filter fun j : Fin n ↦ (A.columnReduce.columnPivot j).isSome := by
      rw [heq]; exact Finset.mem_univ j
    exact (Finset.mem_filter.mp hj).2
  · intro hall
    have heq : (Finset.univ.filter fun j : Fin n ↦ (A.columnReduce.columnPivot j).isSome) =
        Finset.univ := by
      ext j; simp [hall j]
    rw [heq, Finset.card_univ, Fintype.card_fin]

/-- Prefix property of column reduction: restricting a column-reduced matrix `R` and a unit
upper-triangular transformation `V` to the first `k` columns yields a Gaussian column reduction
of the first `k` columns of `A`. -/
theorem isColumnReductionOf_prefix {R A : Matrix (Fin m) (Fin n) K}
    (hR : R.IsColumnReductionOf A) {k : ℕ} (hk : k ≤ n) :
    (R.submatrix id (Fin.castLE hk)).IsColumnReductionOf (A.submatrix id (Fin.castLE hk)) := by
  rcases hR with ⟨hred, V, hV, rfl⟩
  refine ⟨fun j₁ j₂ i h₁ h₂ ↦ ?_, V.submatrix (Fin.castLE hk) (Fin.castLE hk), ?_, ?_⟩
  · have h1' : (A * V).columnPivot (Fin.castLE hk j₁) = some i := h₁
    have h2' : (A * V).columnPivot (Fin.castLE hk j₂) = some i := h₂
    exact Fin.castLE_injective hk (hred (Fin.castLE hk j₁) (Fin.castLE hk j₂) i h1' h2')
  · exact ⟨fun j ↦ hV.1 (Fin.castLE hk j), fun r s hrs ↦ hV.2 hrs⟩
  · ext r s
    simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hk)))]
    · rw [Finset.sum_image (fun a _ b _ h ↦ Fin.castLE_injective hk h)]
    · intro t _ ht
      have hgt : Fin.castLE hk s < t := by
        by_contra hnot
        have hle : t ≤ Fin.castLE hk s := le_of_not_gt hnot
        have htk : t.val < k := lt_of_le_of_lt hle s.isLt
        exact ht (Finset.mem_image.mpr ⟨⟨t.val, htk⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      rw [hV.2 hgt, mul_zero]

/-- Multiplying a matrix `A` on the right by an invertible upper-triangular matrix (diagonal
entries nonzero, strictly lower entries zero) preserves the reduced column pivots of `A`. -/
theorem columnPivot_columnReduce_mul_upper (A : Matrix (Fin m) (Fin n) K)
    {U : Matrix (Fin n) (Fin n) K} (hU_diag : ∀ j : Fin n, U j j ≠ 0)
    (hU_lower : ∀ ⦃r c : Fin n⦄, c < r → U r c = 0) (j : Fin n) :
    (A * U).columnReduce.columnPivot j = A.columnReduce.columnPivot j := by
  -- Factor `U = U₀ * D` where `D = diagonal (fun j ↦ U j j)` and `U₀` is unit upper-triangular
  let D : Matrix (Fin n) (Fin n) K := Matrix.diagonal fun c ↦ U c c
  let Dinv : Matrix (Fin n) (Fin n) K := Matrix.diagonal fun c ↦ (U c c)⁻¹
  let U₀ : Matrix (Fin n) (Fin n) K := U * Dinv
  have hU₀ : U₀.IsUpperTriangularUnit := by
    refine ⟨fun c ↦ ?_, fun r c hcr ↦ ?_⟩
    · simp [U₀, Dinv, Matrix.mul_diagonal, mul_inv_cancel₀ (hU_diag c)]
    · simp [U₀, Dinv, Matrix.mul_diagonal, hU_lower hcr]
  have hU_eq : U = U₀ * D := by
    ext r c
    simp [U₀, D, Dinv, Matrix.mul_diagonal, mul_assoc, inv_mul_cancel₀ (hU_diag c)]
  obtain ⟨hred, V, hV, hAV⟩ := isColumnReductionOf_columnReduce A
  -- Note `A * U * (D⁻¹ * U₀⁻¹ * V * D)` = `A * V * D`, whose columns are nonzero scalar multiples
  -- of `A.columnReduce`'s columns, hence have the exact same pivots!
  let W : Matrix (Fin n) (Fin n) K := Dinv * (U₀⁻¹ * V) * D
  have hW : W.IsUpperTriangularUnit := by
    have hT : (U₀⁻¹ * V).IsUpperTriangularUnit :=
      isUpperTriangularUnit_mul (isUpperTriangularUnit_inv hU₀) hV
    refine ⟨fun c ↦ ?_, fun r c hcr ↦ ?_⟩
    · simp [W, D, Dinv, Matrix.diagonal_mul, Matrix.mul_diagonal, hT.1 c,
        inv_mul_cancel₀ (hU_diag c)]
    · simp [W, D, Dinv, Matrix.diagonal_mul, Matrix.mul_diagonal, hT.2 hcr]
  have hRed : (A.columnReduce * D).IsColumnReductionOf (A * U) := by
    refine ⟨?_, W, hW, ?_⟩
    · intro j₁ j₂ i h₁ h₂
      have hcol : ∀ s : Fin n, (fun r ↦ (A.columnReduce * D) r s) =
          U s s • (fun r ↦ A.columnReduce r s) := fun s ↦ by
        funext r; simp [D, Matrix.mul_diagonal, mul_comm]
      rw [columnPivot_def, hcol j₁, colPivot_smul (hU_diag j₁)] at h₁
      rw [columnPivot_def, hcol j₂, colPivot_smul (hU_diag j₂)] at h₂
      exact hred j₁ j₂ i h₁ h₂
    · rw [hU_eq, hAV]
      have hDD : D * Dinv = 1 := by
        ext r c
        by_cases h : r = c
        · subst h; simp [D, Dinv, mul_inv_cancel₀ (hU_diag r)]
        · simp [D, Dinv, Matrix.diagonal_apply_ne, h]
      calc
        A * V * D = A * (U₀ * (U₀⁻¹ * V)) * D := by
          rw [← Matrix.mul_assoc U₀,
            Matrix.mul_nonsing_inv U₀ (isUnit_det_of_isUpperTriangularUnit hU₀), Matrix.one_mul]
        _ = A * (U₀ * 1 * (U₀⁻¹ * V)) * D := by rw [Matrix.mul_one]
        _ = A * (U₀ * (D * Dinv) * (U₀⁻¹ * V)) * D := by rw [hDD]
        _ = A * (U₀ * D) * W := by simp only [W, Matrix.mul_assoc]
  have heq := columnPivot_eq_columnReduce hRed j
  have hcolj : (fun r ↦ (A.columnReduce * D) r j) = U j j • (fun r ↦ A.columnReduce r j) := by
    funext r; simp [D, Matrix.mul_diagonal, mul_comm]
  rw [← heq, columnPivot_def, hcolj, colPivot_smul (hU_diag j)]
  rfl

/-- Multiplying a matrix `A` on the left by an invertible upper-triangular matrix `L`
(`L i i ≠ 0`, `L r c = 0` for `c < r`) preserves the reduced column pivots of `A`. -/
theorem columnPivot_columnReduce_mul_left_upper {L : Matrix (Fin m) (Fin m) K}
    (hL_diag : ∀ i : Fin m, L i i ≠ 0) (hL_lower : ∀ ⦃r c : Fin m⦄, c < r → L r c = 0)
    (A : Matrix (Fin m) (Fin n) K) (j : Fin n) :
    (L * A).columnReduce.columnPivot j = A.columnReduce.columnPivot j := by
  have hpiv_L : ∀ v : Fin m → K, colPivot (L.mulVec v) = colPivot v := by
    intro v
    cases hv : colPivot v with
    | none =>
      have hv0 : v = 0 := colPivot_eq_none_iff.mp hv
      rw [hv0, Matrix.mulVec_zero, colPivot_eq_none_iff]
    | some p =>
      rw [colPivot_eq_some_iff]
      have hp := colPivot_eq_some_iff.mp hv
      refine ⟨?_, fun r hr ↦ ?_⟩
      · simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single p]
        · exact mul_ne_zero (hL_diag p) hp.1
        · intro c _ hcp
          rcases lt_or_gt_of_ne hcp with hlt | hgt
          · rw [hL_lower hlt, zero_mul]
          · rw [hp.2 c hgt, mul_zero]
        · intro h; exact (h (Finset.mem_univ p)).elim
      · simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        rcases le_or_gt c p with hcp | hpc
        · rw [hL_lower (lt_of_le_of_lt hcp hr), zero_mul]
        · rw [hp.2 c hpc, mul_zero]
  obtain ⟨hred, V, hV, hAV⟩ := isColumnReductionOf_columnReduce A
  have hRedLA : (L * A.columnReduce).IsColumnReductionOf (L * A) := by
    refine ⟨?_, V, hV, by rw [hAV, Matrix.mul_assoc]⟩
    intro j₁ j₂ i h₁ h₂
    have hcol : ∀ s : Fin n, (fun r ↦ (L * A.columnReduce) r s) =
        L.mulVec (fun r ↦ A.columnReduce r s) := fun s ↦ by
      funext r; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [columnPivot_def, hcol j₁, hpiv_L] at h₁
    rw [columnPivot_def, hcol j₂, hpiv_L] at h₂
    exact hred j₁ j₂ i h₁ h₂
  have heq := columnPivot_eq_columnReduce hRedLA j
  have hcolj : (fun r ↦ (L * A.columnReduce) r j) = L.mulVec (fun r ↦ A.columnReduce r j) := by
    funext r; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [← heq, columnPivot_def, hcolj, hpiv_L]
  rfl

end ColumnReduction

end Matrix
