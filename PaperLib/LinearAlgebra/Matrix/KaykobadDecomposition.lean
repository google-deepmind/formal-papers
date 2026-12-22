module

public import PaperLib.LinearAlgebra.Matrix.CompletelyPositive
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kaykobad's Decomposition and Diagonal Dominance for Completely Positive Matrices

This module extends the canonical completely positive matrix API in
`PaperLib.LinearAlgebra.Matrix.CompletelyPositive` and the canonical row diagonal dominance
predicate `Matrix.IsRowDiagDominant` in `PaperLib.LinearAlgebra.Matrix.DiagDominant` with
factorization-width characterizations, matrix-rank bounds, algebraic diagonal-dominance excess
(`Matrix.diagonalDominanceExcess`), and Kaykobad's theorem that every symmetric, entrywise
nonnegative, row-diagonally-dominant real matrix is completely positive with an explicit upper
bound on `Matrix.completelyPositiveRank`.

## Main declarations

- `Matrix.IsCompletelyPositiveMatrix.isEntrywiseNonneg`,
  `Matrix.isCompletelyPositiveMatrix_of_factor`,
  `Matrix.isCompletelyPositiveMatrix_iff_exists_fintype`,
  `Matrix.isCompletelyPositiveMatrix_one`,
  `Matrix.completelyPositiveRank_le_card_of_factor`,
  `Matrix.completelyPositiveRank_le_iff`,
  `Matrix.completelyPositiveRank_add_le`,
  `Matrix.rank_le_completelyPositiveRank`: structural, factorization-width, and matrix-rank bounds
  for `Matrix.IsCompletelyPositiveMatrix` and `Matrix.completelyPositiveRank`.
- `Matrix.diagonalDominanceExcess`, `Matrix.diagonalDominanceExcess_apply`,
  `Matrix.diagonalDominanceExcess_eq_rowDomMargin`,
  `Matrix.isRowDiagDominant_iff_diagonalDominanceExcess_nonneg`: algebraic diagonal dominance
  excess over rings and its identification with `Matrix.rowDomMargin` / `Matrix.IsRowDiagDominant`
  on entrywise nonnegative real matrices.
- `Matrix.kaykobad_decomposition`,
  `Matrix.isCompletelyPositiveMatrix_and_rank_le_of_isRowDiagDominant`,
  `Matrix.isCompletelyPositiveMatrix_of_isRowDiagDominant`,
  `Matrix.completelyPositiveRank_le_of_isRowDiagDominant`: Kaykobad's edge-plus-diagonal
  decomposition and explicit completely positive rank bound.
- `Matrix.isCompletelyPositiveMatrix_two_one_fin_two`,
  `Matrix.not_isCompletelyPositiveMatrix_two_neg_one_fin_two`,
  `Matrix.not_isCompletelyPositiveMatrix_one_two_fin_two`: concrete $2 \times 2$ benchmark witness
  and sharpness counterexamples.

## References

* Zhenyue Zhang, Bingjie Li, *Exterior Point Method for Completely Positive Factorization*,
  arXiv:2102.08048 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace Matrix

section CompletelyPositiveRankAPI

variable {n : Type*}

/-- Every real completely positive matrix is entrywise nonnegative in the sense of
`Matrix.IsEntrywiseNonneg`. -/
theorem IsCompletelyPositiveMatrix.isEntrywiseNonneg {A : Matrix n n ℝ}
    (hA : A.IsCompletelyPositiveMatrix) : A.IsEntrywiseNonneg :=
  isEntrywiseNonneg_iff.mpr hA.nonneg

/-- Any explicit `Fintype`-indexed entrywise nonnegative factorization `A = B * Bᵀ` certifies
complete positivity of `A`. -/
theorem isCompletelyPositiveMatrix_of_factor {k : Type*} [Fintype k] {A : Matrix n n ℝ}
    {B : Matrix n k ℝ} (hB : B.IsEntrywiseNonneg) (hA : A = B * Bᵀ) :
    A.IsCompletelyPositiveMatrix := by
  classical
  let e : k ≃ Fin (Fintype.card k) := Fintype.equivFin k
  refine isCompletelyPositiveMatrix_iff.mpr
    ⟨Fintype.card k, B.submatrix id e.symm, fun i j ↦ hB i (e.symm j), ?_⟩
  rw [hA]
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq]
  exact (e.symm.sum_comp (fun l : k ↦ B i l * B j l)).symm

/-- Universe-polymorphic characterization of complete positivity via an arbitrary `Fintype` column
index type `k`. -/
theorem isCompletelyPositiveMatrix_iff_exists_fintype.{w} {A : Matrix n n ℝ} :
    A.IsCompletelyPositiveMatrix ↔
      ∃ (k : Type w) (_ : Fintype k) (B : Matrix n k ℝ), B.IsEntrywiseNonneg ∧ A = B * Bᵀ := by
  classical
  constructor
  · intro hA
    rcases isCompletelyPositiveMatrix_iff.mp hA with ⟨m, B, hB, hAB⟩
    refine ⟨ULift.{w} (Fin m), inferInstance, B.submatrix id ULift.down,
      fun i j ↦ hB i j.down, ?_⟩
    rw [hAB]
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq]
    exact (Equiv.ulift.sum_comp (fun l : Fin m ↦ B i l * B j l)).symm
  · rintro ⟨k, hk, B, hB, hAB⟩
    let _ : Fintype k := hk
    exact isCompletelyPositiveMatrix_of_factor hB hAB

/-- The identity matrix on a finite index set is completely positive. -/
theorem isCompletelyPositiveMatrix_one [Finite n] [DecidableEq n] :
    (1 : Matrix n n ℝ).IsCompletelyPositiveMatrix := by
  simpa using isCompletelyPositiveMatrix_diagonal (fun _ : n ↦ (zero_le_one : (0 : ℝ) ≤ 1))

/-- Any `Fintype`-indexed entrywise nonnegative factorization `A = B * Bᵀ` bounds
`A.completelyPositiveRank` by `Fintype.card k`. -/
theorem completelyPositiveRank_le_card_of_factor {k : Type*} [Fintype k] {A : Matrix n n ℝ}
    {B : Matrix n k ℝ} (hB : B.IsEntrywiseNonneg) (hA : A = B * Bᵀ) :
    A.completelyPositiveRank ≤ Fintype.card k := by
  classical
  let e : k ≃ Fin (Fintype.card k) := Fintype.equivFin k
  have hAB : A = (B.submatrix id e.symm) * (B.submatrix id e.symm)ᵀ := by
    rw [hA]
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq]
    exact (e.symm.sum_comp (fun l : k ↦ B i l * B j l)).symm
  rw [hAB]
  exact completelyPositiveRank_le fun i j ↦ hB i (e.symm j)

private theorem exists_nonneg_factor_of_le {A : Matrix n n ℝ} {m₁ m₂ : ℕ}
    (h : ∃ B : Matrix n (Fin m₁) ℝ, B.IsEntrywiseNonneg ∧ A = B * Bᵀ) (hle : m₁ ≤ m₂) :
    ∃ B : Matrix n (Fin m₂) ℝ, B.IsEntrywiseNonneg ∧ A = B * Bᵀ := by
  classical
  rcases h with ⟨B, hB, hAB⟩
  let P : Matrix n (Fin m₂) ℝ :=
    Matrix.of fun i (j : Fin m₂) ↦ if hj : (j : ℕ) < m₁ then B i ⟨j, hj⟩ else 0
  refine ⟨P, ?_, ?_⟩
  · intro i j
    dsimp [P]
    split_ifs with hj
    · exact hB i ⟨j, hj⟩
    · exact le_rfl
  · rw [hAB]
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.mul_apply, transpose_apply, P, of_apply]
    let emb : Fin m₁ ↪ Fin m₂ :=
      ⟨fun l ↦ ⟨l.val, lt_of_lt_of_le l.isLt hle⟩, fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hl : ((emb l : Fin m₂) : ℕ) < m₁ := l.isLt
      rw [dite_eq_left_of_eq_true (eq_true hl), dite_eq_left_of_eq_true (eq_true hl)]
      rfl
    · intro l _ hl
      have hnot : ¬ (l : ℕ) < m₁ := fun hlt ↦
        hl (Finset.mem_map.mpr ⟨⟨l.val, hlt⟩, Finset.mem_univ _, rfl⟩)
      rw [dite_eq_right_of_eq_false (eq_false hnot), zero_mul]

/-- For a completely positive matrix `A`, `A.completelyPositiveRank ≤ m` iff `A` admits an
entrywise nonnegative symmetric factorization of width `m`. -/
theorem completelyPositiveRank_le_iff {A : Matrix n n ℝ} (hA : A.IsCompletelyPositiveMatrix)
    {m : ℕ} :
    A.completelyPositiveRank ≤ m ↔
      ∃ B : Matrix n (Fin m) ℝ, B.IsEntrywiseNonneg ∧ A = B * Bᵀ := by
  constructor
  · intro hle
    obtain ⟨V, hV, hAV⟩ := completelyPositiveRank_spec hA
    exact exists_nonneg_factor_of_le ⟨V, isEntrywiseNonneg_iff.mpr hV, hAV⟩ hle
  · rintro ⟨B, hB, rfl⟩
    exact completelyPositiveRank_le hB

/-- Subadditivity of `completelyPositiveRank` on completely positive real matrices. -/
theorem completelyPositiveRank_add_le {A₁ A₂ : Matrix n n ℝ}
    (h₁ : A₁.IsCompletelyPositiveMatrix) (h₂ : A₂.IsCompletelyPositiveMatrix) :
    (A₁ + A₂).completelyPositiveRank ≤
      A₁.completelyPositiveRank + A₂.completelyPositiveRank := by
  obtain ⟨B₁, hB₁, hA₁⟩ := completelyPositiveRank_spec h₁
  obtain ⟨B₂, hB₂, hA₂⟩ := completelyPositiveRank_spec h₂
  let m₁ := A₁.completelyPositiveRank
  let m₂ := A₂.completelyPositiveRank
  change (A₁ + A₂).completelyPositiveRank ≤ m₁ + m₂
  let C : Matrix n (Fin m₁ ⊕ Fin m₂) ℝ := Matrix.of fun i s ↦ Sum.elim (B₁ i) (B₂ i) s
  have hC : C.IsEntrywiseNonneg := by
    rintro i (l | r)
    · exact hB₁ i l
    · exact hB₂ i r
  have hsum : A₁ + A₂ = C * Cᵀ := by
    refine Matrix.ext fun i j ↦ ?_
    have h1 := congr_arg (fun M : Matrix n n ℝ ↦ M i j) hA₁
    have h2 := congr_arg (fun M : Matrix n n ℝ ↦ M i j) hA₂
    rw [Matrix.add_apply, h1, h2]
    simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_sum_type, C, of_apply,
      Sum.elim_inl, Sum.elim_inr]
    rfl
  simpa using completelyPositiveRank_le_card_of_factor hC hsum

/-- The matrix rank of a real completely positive matrix is at most its completely positive rank. -/
theorem rank_le_completelyPositiveRank [Finite n] {A : Matrix n n ℝ}
    (hA : A.IsCompletelyPositiveMatrix) :
    A.rank ≤ A.completelyPositiveRank := by
  obtain ⟨B, -, hAB⟩ := completelyPositiveRank_spec hA
  calc
    A.rank = (B * Bᵀ).rank := congr_arg Matrix.rank hAB
    _ ≤ B.rank := B.rank_mul_le_left Bᵀ
    _ ≤ Fintype.card (Fin A.completelyPositiveRank) := B.rank_le_card_width
    _ = A.completelyPositiveRank := Fintype.card_fin _

end CompletelyPositiveRankAPI

section DiagonalDominanceAndKaykobad

/-- Algebraic diagonal dominance excess `c_i(A) = A i i - ∑_{j ≠ i} A i j` at row `i`. -/
def diagonalDominanceExcess {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (A : Matrix n n R) (i : n) : R :=
  A i i - ∑ j ∈ Finset.univ.erase i, A i j

theorem diagonalDominanceExcess_apply {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (A : Matrix n n R) (i : n) :
    A.diagonalDominanceExcess i = A i i - ∑ j ∈ Finset.univ.erase i, A i j := by
  rfl

/-- On an entrywise nonnegative real matrix, `diagonalDominanceExcess` agrees with the canonical
`rowDomMargin` from `PaperLib.LinearAlgebra.Matrix.DiagDominant`. -/
theorem diagonalDominanceExcess_eq_rowDomMargin {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsEntrywiseNonneg) (i : n) :
    A.diagonalDominanceExcess i = A.rowDomMargin i := by
  rw [diagonalDominanceExcess_apply, rowDomMargin_def, offDiagRowSum_def,
    Real.norm_of_nonneg (hA i i)]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ (Real.norm_of_nonneg (hA i j)).symm

/-- For an entrywise nonnegative real matrix, canonical row diagonal dominance
(`Matrix.IsRowDiagDominant`) is equivalent to nonnegativity of `diagonalDominanceExcess` on every
row. -/
theorem isRowDiagDominant_iff_diagonalDominanceExcess_nonneg {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsEntrywiseNonneg) :
    A.IsRowDiagDominant ↔ ∀ i : n, 0 ≤ A.diagonalDominanceExcess i := by
  rw [isRowDiagDominant_iff_rowDomMargin_nonneg]
  exact forall_congr' fun i ↦ by rw [diagonalDominanceExcess_eq_rowDomMargin hA i]

/-- Kaykobad's symmetric decomposition: every symmetric matrix `A` on a finite linearly ordered
index set decomposes into two-support edge rank-one matrices over `i < j` plus the diagonal matrix
of `diagonalDominanceExcess`. -/
theorem kaykobad_decomposition {n R : Type*} [Fintype n] [LinearOrder n] [CommRing R]
    {A : Matrix n n R} (hSymm : A.IsSymm) :
    A =
      (∑ p ∈ Finset.univ.filter (fun p : n × n ↦ p.1 < p.2),
        A p.1 p.2 • vecMulVec (Pi.single p.1 1 + Pi.single p.2 1)
          (Pi.single p.1 1 + Pi.single p.2 1)) +
      diagonal A.diagonalDominanceExcess := by
  have hsymm_apply : ∀ i j : n, A i j = A j i := fun i j ↦
    (congr_arg (fun M : Matrix n n R ↦ M i j) hSymm).symm
  refine Matrix.ext fun r s ↦ ?_
  rw [Matrix.add_apply, Matrix.sum_apply]
  have hprod :
      (∑ p ∈ Finset.univ.filter (fun p : n × n ↦ p.1 < p.2),
        (A p.1 p.2 • vecMulVec (Pi.single p.1 (1 : R) + Pi.single p.2 1)
          (Pi.single p.1 1 + Pi.single p.2 1)) r s) =
      ∑ i : n, ∑ j : n,
        if i < j then
          A i j * (((if r = i then 1 else 0) + (if r = j then 1 else 0)) *
            ((if s = i then 1 else 0) + (if s = j then 1 else 0)))
        else 0 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j
    · rw [ite_eq_left hij, ite_eq_left hij, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
      simp only [Pi.add_apply, Pi.single_apply]
    · rw [ite_eq_right hij, ite_eq_right hij]
  rw [hprod]
  by_cases hrs : r = s
  · subst hrs
    rw [diagonal_apply_eq, diagonalDominanceExcess_apply]
    have hinner :
        ∀ i j : n,
          (if i < j then
            A i j * (((if r = i then (1 : R) else 0) + (if r = j then 1 else 0)) *
              ((if r = i then 1 else 0) + (if r = j then 1 else 0)))
          else 0) =
          (if i = r then if r < j then A r j else 0 else 0) +
            (if j = r then if i < r then A r i else 0 else 0) := by
      intro i j
      split_ifs <;> subst_vars
      all_goals try contradiction
      all_goals try (exfalso; exact lt_irrefl _ ‹_›)
      all_goals try (rw [hsymm_apply]; ring)
      all_goals ring
    simp_rw [hinner, Finset.sum_add_distrib]
    have hsum1 :
        (∑ i : n, ∑ j : n, if i = r then if r < j then A r j else 0 else 0) =
          ∑ j ∈ Finset.univ.filter (fun j : n ↦ r < j), A r j := by
      have hrow : ∀ i : n,
          (∑ j : n, if i = r then if r < j then A r j else 0 else 0) =
            if i = r then ∑ j ∈ Finset.univ.filter (fun j : n ↦ r < j), A r j else 0 := by
        intro i
        by_cases hir : r = i
        · subst hir
          rw [ite_eq_left rfl, Finset.sum_filter]
          exact Finset.sum_congr rfl fun j _ ↦ ite_eq_left rfl
        · have hne : ¬ i = r := fun h ↦ hir h.symm
          rw [ite_eq_right hne]
          exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right hne
      simp_rw [hrow]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ r)]
    have hsum2 :
        (∑ i : n, ∑ j : n, if j = r then if i < r then A r i else 0 else 0) =
          ∑ i ∈ Finset.univ.filter (fun i : n ↦ i < r), A r i := by
      have hcol : ∀ i : n,
          (∑ j : n, if j = r then if i < r then A r i else 0 else 0) =
            if i < r then A r i else 0 := by
        intro i
        rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ r)]
      simp_rw [hcol, Finset.sum_filter]
    rw [hsum1, hsum2]
    have hpart :
        Finset.univ.erase r =
          Finset.univ.filter (fun j : n ↦ r < j) ∪ Finset.univ.filter (fun j : n ↦ j < r) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      exact ne_iff_lt_or_gt.trans or_comm
    have hdisj :
        Disjoint (Finset.univ.filter (fun j : n ↦ r < j))
          (Finset.univ.filter (fun j : n ↦ j < r)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
    rw [hpart, Finset.sum_union hdisj]
    ring
  · rw [diagonal_apply_ne _ hrs, add_zero]
    rcases lt_or_gt_of_ne hrs with hlt | hgt
    · have hinner :
          ∀ i j : n,
            (if i < j then
              A i j * (((if r = i then (1 : R) else 0) + (if r = j then 1 else 0)) *
                ((if s = i then 1 else 0) + (if s = j then 1 else 0)))
            else 0) = if i = r then if j = s then A r s else 0 else 0 := by
        intro i j
        split_ifs <;> subst_vars
        all_goals try contradiction
        all_goals try (exfalso; exact lt_irrefl _ ‹_›)
        all_goals try (exfalso; exact lt_asymm ‹_› ‹_›)
        all_goals ring
      simp_rw [hinner]
      have hrow : ∀ i : n,
          (∑ j : n, if i = r then if j = s then A r s else 0 else 0) =
            if i = r then A r s else 0 := by
        intro i
        by_cases hi : r = i
        · subst hi
          rw [ite_eq_left rfl]
          calc
            (∑ j : n, if r = r then if j = s then A r s else 0 else 0)
              = ∑ j : n, if j = s then A r s else 0 :=
                Finset.sum_congr rfl fun j _ ↦ ite_eq_left rfl
            _ = A r s := by
                rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ s)]
        · have hir : ¬ i = r := fun h ↦ hi h.symm
          rw [ite_eq_right hir]
          exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right hir
      simp_rw [hrow]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ r)]
    · have hinner :
          ∀ i j : n,
            (if i < j then
              A i j * (((if r = i then (1 : R) else 0) + (if r = j then 1 else 0)) *
                ((if s = i then 1 else 0) + (if s = j then 1 else 0)))
            else 0) = if i = s then if j = r then A r s else 0 else 0 := by
        intro i j
        split_ifs <;> subst_vars
        all_goals try contradiction
        all_goals try (exfalso; exact lt_irrefl _ ‹_›)
        all_goals try (exfalso; exact lt_asymm ‹_› ‹_›)
        all_goals try (rw [hsymm_apply]; ring)
        all_goals ring
      simp_rw [hinner]
      have hrow : ∀ i : n,
          (∑ j : n, if i = s then if j = r then A r s else 0 else 0) =
            if i = s then A r s else 0 := by
        intro i
        by_cases hi : s = i
        · subst hi
          rw [ite_eq_left rfl]
          calc
            (∑ j : n, if s = s then if j = r then A r s else 0 else 0)
              = ∑ j : n, if j = r then A r s else 0 :=
                Finset.sum_congr rfl fun j _ ↦ ite_eq_left rfl
            _ = A r s := by
                rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ r)]
        · have his : ¬ i = s := fun h ↦ hi h.symm
          rw [ite_eq_right his]
          exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right his
      simp_rw [hrow]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ s)]

/-- Kaykobad's theorem with explicit rank bound: every symmetric, entrywise nonnegative,
row-diagonally-dominant real matrix `A` on a finite linearly ordered index set is completely
positive, with `A.completelyPositiveRank` bounded by the number of nonzero strict upper-triangular
entries plus the number of nonzero diagonal-dominance excesses. -/
theorem isCompletelyPositiveMatrix_and_rank_le_of_isRowDiagDominant {n : Type*} [Fintype n]
    [LinearOrder n] {A : Matrix n n ℝ} (hSymm : A.IsSymm) (hNonneg : A.IsEntrywiseNonneg)
    (hDom : A.IsRowDiagDominant) :
    A.IsCompletelyPositiveMatrix ∧
      A.completelyPositiveRank ≤
        (Finset.univ.filter (fun p : n × n ↦ p.1 < p.2 ∧ A p.1 p.2 ≠ 0)).card +
          (Finset.univ.filter (fun i : n ↦ A.diagonalDominanceExcess i ≠ 0)).card := by
  classical
  have hexcess : ∀ i : n, 0 ≤ A.diagonalDominanceExcess i :=
    (isRowDiagDominant_iff_diagonalDominanceExcess_nonneg hNonneg).mp hDom
  let E := Finset.univ.filter (fun p : n × n ↦ p.1 < p.2 ∧ A p.1 p.2 ≠ 0)
  let D := Finset.univ.filter (fun i : n ↦ A.diagonalDominanceExcess i ≠ 0)
  let pairVec : n → n → n → ℝ := fun i j ↦ Pi.single i 1 + Pi.single j 1
  let B : Matrix n (E ⊕ D) ℝ :=
    Matrix.of fun r s ↦
      match s with
      | Sum.inl p => Real.sqrt (A p.val.1 p.val.2) * pairVec p.val.1 p.val.2 r
      | Sum.inr i => Real.sqrt (A.diagonalDominanceExcess i.val) * (if r = i.val then 1 else 0)
  have hB : B.IsEntrywiseNonneg := by
    rintro r (p | i)
    · dsimp [B, pairVec]
      apply mul_nonneg (Real.sqrt_nonneg _)
      apply add_nonneg <;> { rw [Pi.single_apply]; split_ifs <;> norm_num }
    · dsimp [B]
      apply mul_nonneg (Real.sqrt_nonneg _)
      split_ifs <;> norm_num
  have hAB : A = B * Bᵀ := by
    refine Matrix.ext fun r s ↦ ?_
    have hkay := congr_arg (fun M : Matrix n n ℝ ↦ M r s) (kaykobad_decomposition hSymm)
    rw [hkay, Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_sum_type]
    congr 1
    · simp only [B, transpose_apply, of_apply]
      refine Eq.trans ?_ (Finset.sum_coe_sort E (fun p : n × n ↦
        (Real.sqrt (A p.1 p.2) * pairVec p.1 p.2 r) *
          (Real.sqrt (A p.1 p.2) * pairVec p.1 p.2 s))).symm
      have hsub : E ⊆ Finset.univ.filter (fun p : n × n ↦ p.1 < p.2) :=
        fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2.1⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
        have hsq : Real.sqrt (A p.1 p.2) * Real.sqrt (A p.1 p.2) = A p.1 p.2 :=
          Real.mul_self_sqrt (hNonneg p.1 p.2)
        change A p.1 p.2 * (pairVec p.1 p.2 r * pairVec p.1 p.2 s) = _
        calc
          A p.1 p.2 * (pairVec p.1 p.2 r * pairVec p.1 p.2 s)
            = (Real.sqrt (A p.1 p.2) * Real.sqrt (A p.1 p.2)) *
                (pairVec p.1 p.2 r * pairVec p.1 p.2 s) := by rw [hsq]
          _ = Real.sqrt (A p.1 p.2) * pairVec p.1 p.2 r *
                (Real.sqrt (A p.1 p.2) * pairVec p.1 p.2 s) := by ring
      · intro p hp hpE
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        have hz : A p.1 p.2 = 0 := by
          by_contra hne
          exact hpE (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hlt, hne⟩)
        rw [Matrix.smul_apply, hz, zero_smul]
    · simp only [B, transpose_apply, of_apply]
      refine Eq.trans ?_ (Finset.sum_coe_sort D (fun i : n ↦
        (Real.sqrt (A.diagonalDominanceExcess i) * (if r = i then 1 else 0)) *
          (Real.sqrt (A.diagonalDominanceExcess i) * (if s = i then 1 else 0)))).symm
      have hsub : D ⊆ Finset.univ := Finset.subset_univ D
      have hdiag :
          diagonal A.diagonalDominanceExcess r s =
            ∑ i : n, A.diagonalDominanceExcess i *
              ((if r = i then (1 : ℝ) else 0) * (if s = i then 1 else 0)) := by
        by_cases hrs : r = s
        · subst hrs
          rw [diagonal_apply_eq]
          have : ∀ i : n, A.diagonalDominanceExcess i *
              ((if r = i then (1 : ℝ) else 0) * (if r = i then 1 else 0)) =
              if i = r then A.diagonalDominanceExcess r else 0 := by
            intro i
            by_cases hri : r = i
            · subst hri
              rw [ite_eq_left rfl, ite_eq_left rfl]
              ring
            · have hir : ¬ i = r := fun h ↦ hri h.symm
              rw [ite_eq_right hri, ite_eq_right hir]
              ring
          simp_rw [this]
          rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ r)]
        · rw [diagonal_apply_ne _ hrs]
          symm
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hri : r = i
          · subst hri
            have hsr : ¬ s = r := fun h ↦ hrs h.symm
            rw [ite_eq_left rfl, ite_eq_right hsr]
            ring
          · rw [ite_eq_right hri]
            ring
      rw [hdiag, ← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsq : Real.sqrt (A.diagonalDominanceExcess i) *
            Real.sqrt (A.diagonalDominanceExcess i) = A.diagonalDominanceExcess i :=
          Real.mul_self_sqrt (hexcess i)
        calc
          A.diagonalDominanceExcess i *
              ((if r = i then (1 : ℝ) else 0) * (if s = i then 1 else 0))
            = (Real.sqrt (A.diagonalDominanceExcess i) *
                Real.sqrt (A.diagonalDominanceExcess i)) *
                ((if r = i then 1 else 0) * (if s = i then 1 else 0)) := by rw [hsq]
          _ = Real.sqrt (A.diagonalDominanceExcess i) * (if r = i then 1 else 0) *
                (Real.sqrt (A.diagonalDominanceExcess i) * (if s = i then 1 else 0)) := by ring
      · intro i _ hiD
        have hz : A.diagonalDominanceExcess i = 0 := by
          by_contra hne
          exact hiD (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        rw [hz, zero_mul]
  refine ⟨isCompletelyPositiveMatrix_of_factor hB hAB, ?_⟩
  have hcard : Fintype.card (E ⊕ D) = E.card + D.card := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  exact hcard ▸ completelyPositiveRank_le_card_of_factor hB hAB

/-- Kaykobad's theorem over any finite index set: every symmetric, entrywise nonnegative,
row-diagonally-dominant real matrix is completely positive. -/
theorem isCompletelyPositiveMatrix_of_isRowDiagDominant {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hSymm : A.IsSymm) (hNonneg : A.IsEntrywiseNonneg)
    (hDom : A.IsRowDiagDominant) :
    A.IsCompletelyPositiveMatrix := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let A' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℝ := A.submatrix e.symm e.symm
  have hSymm' : A'.IsSymm := hSymm.submatrix e.symm
  have hNonneg' : A'.IsEntrywiseNonneg := fun i j ↦ hNonneg (e.symm i) (e.symm j)
  have hDom' : A'.IsRowDiagDominant := (isRowDiagDominant_submatrix_equiv A e.symm).mpr hDom
  have hCP' : A'.IsCompletelyPositiveMatrix :=
    (isCompletelyPositiveMatrix_and_rank_le_of_isRowDiagDominant hSymm' hNonneg' hDom').1
  exact (isCompletelyPositiveMatrix_submatrix_equiv_iff e.symm A).mp hCP'

/-- Explicit upper bound on `completelyPositiveRank` for symmetric, entrywise nonnegative,
row-diagonally-dominant real matrices on a linearly ordered finite index set. -/
theorem completelyPositiveRank_le_of_isRowDiagDominant {n : Type*} [Fintype n] [LinearOrder n]
    {A : Matrix n n ℝ} (hSymm : A.IsSymm) (hNonneg : A.IsEntrywiseNonneg)
    (hDom : A.IsRowDiagDominant) :
    A.completelyPositiveRank ≤
      (Finset.univ.filter (fun p : n × n ↦ p.1 < p.2 ∧ A p.1 p.2 ≠ 0)).card +
        (Finset.univ.filter (fun i : n ↦ A.diagonalDominanceExcess i ≠ 0)).card :=
  (isCompletelyPositiveMatrix_and_rank_le_of_isRowDiagDominant hSymm hNonneg hDom).2

end DiagonalDominanceAndKaykobad

section Benchmarks

/-- Concrete positive witness: `[[2, 1], [1, 2]]` is completely positive with both matrix rank and
completely positive rank equal to `2`. -/
theorem isCompletelyPositiveMatrix_two_one_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    A.IsCompletelyPositiveMatrix ∧ A.rank = 2 ∧ A.completelyPositiveRank = 2 := by
  intro A
  have hSymm : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hNonneg : A.IsEntrywiseNonneg := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hDom : A.IsRowDiagDominant := by
    rw [isRowDiagDominant_iff_diagonalDominanceExcess_nonneg hNonneg]
    intro i
    fin_cases i <;> simp [A, diagonalDominanceExcess_apply]
  have hCP : A.IsCompletelyPositiveMatrix :=
    isCompletelyPositiveMatrix_of_isRowDiagDominant hSymm hNonneg hDom
  have hdet : A.det ≠ 0 := by
    rw [det_fin_two]
    simp [A]
    norm_num
  have hrank : A.rank = 2 := by
    have hunit : IsUnit A := (isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet)
    simpa using A.rank_of_isUnit hunit
  have hle : A.completelyPositiveRank ≤ 2 := by
    let α : ℝ := (Real.sqrt 3 + 1) / 2
    let β : ℝ := (Real.sqrt 3 - 1) / 2
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then α else β
    have hsq3 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hB : B.IsEntrywiseNonneg := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [B, α, β] <;> linarith
    have hAB : A = B * Bᵀ := by
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      refine Matrix.ext fun i j ↦ ?_
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> dsimp [A, B, α, β] <;> nlinarith
    exact (completelyPositiveRank_le_iff hCP).mpr ⟨B, hB, hAB⟩
  have hge : 2 ≤ A.completelyPositiveRank := by
    have hr := rank_le_completelyPositiveRank hCP
    omega
  exact ⟨hCP, hrank, le_antisymm hle hge⟩

/-- Sharpness of entrywise nonnegativity: `[[2, -1], [-1, 2]]` is symmetric and row-diagonally
dominant, yet not completely positive. -/
theorem not_isCompletelyPositiveMatrix_two_neg_one_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else -1
    A.IsSymm ∧ A.IsRowDiagDominant ∧ ¬ A.IsCompletelyPositiveMatrix := by
  intro A
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  · rw [isRowDiagDominant_iff]
    intro i
    fin_cases i <;> simp [A, offDiagRowSum_def]
  · intro hCP
    have h01 := hCP.isEntrywiseNonneg 0 1
    simp [A] at h01
    linarith

/-- Sharpness of diagonal dominance: `[[1, 2], [2, 1]]` is symmetric and entrywise nonnegative,
yet neither row-diagonally dominant nor completely positive. -/
theorem not_isCompletelyPositiveMatrix_one_two_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 2
    A.IsSymm ∧ A.IsEntrywiseNonneg ∧ ¬ A.IsRowDiagDominant ∧ ¬ A.IsCompletelyPositiveMatrix := by
  intro A
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [A]
  · intro hDom
    have h0 := (isRowDiagDominant_iff_diagonalDominanceExcess_nonneg
      (by intro i j; fin_cases i <;> fin_cases j <;> simp [A])).mp hDom 0
    simp [A, diagonalDominanceExcess_apply] at h0
  · intro hCP
    have hpsd := (posSemidef_iff_dotProduct_mulVec.mp hCP.posSemidef).2 ![1, -1]
    dsimp [A, dotProduct, mulVec] at hpsd
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hpsd
    norm_num at hpsd

end Benchmarks

end Matrix
