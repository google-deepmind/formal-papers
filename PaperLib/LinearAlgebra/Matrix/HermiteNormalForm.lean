/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.RowEchelon
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import PaperLib.LinearAlgebra.Matrix.ElementaryOps

/-!
# Row-Style Integer Hermite Normal Form

Row-style integer Hermite normal form for rectangular `m × n` matrices over `ℤ`, proved
unconditionally under standard Lean axioms: order-theoretic and decidable predicate
`Matrix.IsRowHNF`, structural preservation under zero-row propagation and column/row deletion,
integer row space `Matrix.intRowSpace` and unimodular left-invariance, row-space uniqueness
(`Matrix.IsRowHNF.eq_of_intRowSpace_eq`), constructive existence via unimodular row operations
(`Matrix.exists_unit_mul_isRowHermiteNormalForm`), canonical normal-form operator
`Matrix.rowHermiteNormalForm` and unit selector `Matrix.rowHermiteNormalFormUnit`, and concrete
full-rank (`3 × 8`) and rank-deficient (`2 × 3`) integer witnesses.

## Main definitions

* `Matrix.IsRowHNF`, `Matrix.isRowHNF_def`,
  `Matrix.isRowHNF_iff`, `Matrix.instDecidableIsRowHNF`: row-style
  integer Hermite normal form predicate on `Matrix (Fin m) (Fin n) ℤ` and constructive
  decidability.
* `Matrix.intRowSpace`, `Matrix.intRowSpace_def`: integer row space
  `Submodule.span ℤ (Set.range A)`.
* `Matrix.rowHermiteNormalFormUnit`, `Matrix.rowHermiteNormalForm`,
  `Matrix.rowHermiteNormalForm_def`: chosen unimodular row-reduction witness and canonical
  row-style Hermite normal form operator.

## Main results

* `Matrix.IsRowHNF.zero_of_lt`, `Matrix.IsRowHNF.submatrix_id_succ`,
  `Matrix.IsRowHNF.submatrix_succ_succ`,
  `Matrix.isRowHermiteNormalForm_consCol_zero`: zero-row propagation and column/row submatrix
  preservation for row-style Hermite normal form.
* `Matrix.intRowSpace_mul_le`, `Matrix.intRowSpace_unit_mul`,
  `Matrix.IsRowHNF.eq_of_intRowSpace_eq`: left unimodular invariance under `GL (Fin m) ℤ` and
  uniqueness of row-style Hermite normal form within an integer row space.
* `Matrix.exists_unit_mul_isRowHermiteNormalForm`,
  `Matrix.isRowHermiteNormalForm_rowHermiteNormalForm`, `Matrix.intRowSpace_rowHermiteNormalForm`,
  `Matrix.rowHermiteNormalForm_eq_of_unit_mul`, `Matrix.rowHermiteNormalForm_unit_mul`,
  `Matrix.rowHermiteNormalForm_eq_iff_exists_unit_mul`, `Matrix.rowHermiteNormalForm_idem`,
  `Matrix.IsRowHNF.rowHermiteNormalForm_eq`: existence of unimodular row reduction
  to row-style Hermite normal form, left-`GL` orbit invariance, and idempotence.
* `Matrix.hnfWitnessFullRank`, `Matrix.isRowHermiteNormalForm_hnfWitnessFullRank`,
  `Matrix.rowHermiteNormalForm_hnfWitnessFullRank`, `Matrix.rowHermiteNormalForm_scrambledFullRank`,
  `Matrix.hnfWitnessRankDeficient`, `Matrix.isRowHermiteNormalForm_hnfWitnessRankDeficient`,
  `Matrix.rowHermiteNormalForm_hnfWitnessRankDeficient`,
  `Matrix.rowHermiteNormalForm_scrambledRankDeficient`,
  `Matrix.not_isRowHermiteNormalForm_unreduced`: concrete `3 × 8` full-rank and `2 × 3`
  rank-deficient witnesses and reduction-bound sharpness example.

## References

* H. Cohen, *A Course in Computational Algebraic Number Theory*, Graduate Texts in Mathematics,
  Springer, 1993, §2.4.2 (Theorem 2.4.3), doi:10.1007/978-3-662-02945-9, ISBN 978-3-642-08142-2.
* C. C. MacDuffee, *The Theory of Matrices*, Springer-Verlag, Berlin, 1933,
  doi:10.1007/978-3-642-99234-6, ISBN 978-3-642-99234-6.
* Per Berglund, Yang-Hui He, Elli Heyes, Edward Hirst, Vishnu Jejjala, et al., *New Calabi-Yau
  Manifolds from Genetic Algorithms*, arXiv:2306.06159 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open PaperLib.Matrix (consCol pivotBorder submatrix_id_succ_consCol)

/-! ### Part 1: Row-Style Integer Hermite Normal Form Predicate -/

section Predicate

/-- An `m × n` integer matrix `H` is in *row-style Hermite normal form* if it is in row-echelon
form, every leading entry is strictly positive, and every entry strictly above a leading entry is
nonnegative and strictly smaller than that leading entry. -/
structure IsRowHNF {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℤ) : Prop where
  /-- `H` is in row-echelon form. -/
  isRowEchelon : H.IsRowEchelon
  /-- Every leading entry of `H` is strictly positive. -/
  pos_of_isLeadingEntry : ∀ ⦃i : Fin m⦄ ⦃c : Fin n⦄, H.IsLeadingEntry i c → 0 < H i c
  /-- Every entry strictly above a leading entry is nonnegative. -/
  nonneg_above_of_isLeadingEntry :
    ∀ ⦃i₁ i₂ : Fin m⦄ ⦃c : Fin n⦄, i₁ < i₂ → H.IsLeadingEntry i₂ c → 0 ≤ H i₁ c
  /-- Every entry strictly above a leading entry is strictly less than that leading entry. -/
  lt_above_of_isLeadingEntry :
    ∀ ⦃i₁ i₂ : Fin m⦄ ⦃c : Fin n⦄, i₁ < i₂ → H.IsLeadingEntry i₂ c → H i₁ c < H i₂ c

/-- Definitional unfolding of `Matrix.IsRowHNF`. -/
theorem isRowHNF_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℤ) :
    H.IsRowHNF ↔
      H.IsRowEchelon ∧
        (∀ ⦃i : Fin m⦄ ⦃c : Fin n⦄, H.IsLeadingEntry i c → 0 < H i c) ∧
        (∀ ⦃i₁ i₂ : Fin m⦄ ⦃c : Fin n⦄, i₁ < i₂ → H.IsLeadingEntry i₂ c → 0 ≤ H i₁ c) ∧
        (∀ ⦃i₁ i₂ : Fin m⦄ ⦃c : Fin n⦄, i₁ < i₂ → H.IsLeadingEntry i₂ c → H i₁ c < H i₂ c) :=
  ⟨fun h ↦ ⟨h.isRowEchelon, h.pos_of_isLeadingEntry,
    h.nonneg_above_of_isLeadingEntry, h.lt_above_of_isLeadingEntry⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Unfolding equivalence for `Matrix.IsRowHNF`. -/
theorem isRowHNF_iff {m n : ℕ} {H : Matrix (Fin m) (Fin n) ℤ} :
    H.IsRowHNF ↔
      H.IsRowEchelon ∧
        (∀ ⦃i : Fin m⦄ ⦃c : Fin n⦄, H.IsLeadingEntry i c → 0 < H i c) ∧
        (∀ ⦃i₁ i₂ : Fin m⦄ ⦃c : Fin n⦄, i₁ < i₂ → H.IsLeadingEntry i₂ c → 0 ≤ H i₁ c) ∧
        (∀ ⦃i₁ i₂ : Fin m⦄ ⦃c : Fin n⦄, i₁ < i₂ → H.IsLeadingEntry i₂ c → H i₁ c < H i₂ c) :=
  isRowHNF_def H

/-- Constructive decidability of `Matrix.IsRowHNF` on `Fin m × Fin n` integer
matrices. -/
instance instDecidableIsRowHNF {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℤ) :
    Decidable H.IsRowHNF :=
  have : DecidablePred fun i : Fin m ↦ ∀ c : Fin n, H.IsLeadingEntry i c → 0 < H i c :=
    fun _ ↦ inferInstance
  have : ∀ i₁ i₂ : Fin m, Decidable (∀ c : Fin n, i₁ < i₂ → H.IsLeadingEntry i₂ c → 0 ≤ H i₁ c) :=
    fun _ _ ↦ inferInstance
  have : DecidablePred fun i₁ : Fin m ↦
      ∀ i₂ : Fin m, ∀ c : Fin n, i₁ < i₂ → H.IsLeadingEntry i₂ c → 0 ≤ H i₁ c :=
    fun _ ↦ inferInstance
  have : ∀ i₁ i₂ : Fin m, Decidable
      (∀ c : Fin n, i₁ < i₂ → H.IsLeadingEntry i₂ c → H i₁ c < H i₂ c) :=
    fun _ _ ↦ inferInstance
  have : DecidablePred fun i₁ : Fin m ↦
      ∀ i₂ : Fin m, ∀ c : Fin n, i₁ < i₂ → H.IsLeadingEntry i₂ c → H i₁ c < H i₂ c :=
    fun _ ↦ inferInstance
  decidable_of_iff
    (H.IsRowEchelon ∧
      (∀ i : Fin m, ∀ c : Fin n, H.IsLeadingEntry i c → 0 < H i c) ∧
      (∀ i₁ : Fin m, ∀ i₂ : Fin m, ∀ c : Fin n, i₁ < i₂ → H.IsLeadingEntry i₂ c → 0 ≤ H i₁ c) ∧
      (∀ i₁ : Fin m, ∀ i₂ : Fin m, ∀ c : Fin n, i₁ < i₂ → H.IsLeadingEntry i₂ c → H i₁ c < H i₂ c))
    ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, fun _ _ hc ↦ h2 _ _ hc, fun _ _ _ hlt hc ↦ h3 _ _ _ hlt hc,
      fun _ _ _ hlt hc ↦ h4 _ _ _ hlt hc⟩,
      fun h ↦ ⟨h.isRowEchelon, fun _ _ hc ↦ h.pos_of_isLeadingEntry hc,
        fun _ _ _ hlt hc ↦ h.nonneg_above_of_isLeadingEntry hlt hc,
        fun _ _ _ hlt hc ↦ h.lt_above_of_isLeadingEntry hlt hc⟩⟩

/-- In a row-style Hermite normal form matrix, every row below a zero row vanishes. -/
theorem IsRowHNF.zero_of_lt {m n : ℕ} {H : Matrix (Fin m) (Fin n) ℤ}
    (hH : H.IsRowHNF) {i₁ i₂ : Fin m} (hz : H i₁ = 0) (hlt : i₁ < i₂) :
    H i₂ = 0 :=
  hH.isRowEchelon.row_eq_zero_of_lt hlt hz

private lemma isLeadingEntry_submatrix_id_succ_iff {m n : ℕ}
    {H : Matrix (Fin m) (Fin (n + 1)) ℤ} (h0 : ∀ i : Fin m, H i 0 = 0)
    {i : Fin m} {c : Fin n} :
    (H.submatrix id Fin.succ).IsLeadingEntry i c ↔ H.IsLeadingEntry i c.succ := by
  simp only [IsLeadingEntry, submatrix_apply, id_eq, and_congr_left_iff]
  refine fun _ ↦ ⟨fun h j hj ↦ ?_, fun h j hj ↦ h j.succ (Fin.succ_lt_succ_iff.mpr hj)⟩
  cases j using Fin.cases with
  | zero => exact h0 i
  | succ j' => exact h j' (Fin.succ_lt_succ_iff.mp hj)

/-- Dropping a zero initial column preserves row-style Hermite normal form. -/
theorem IsRowHNF.submatrix_id_succ {m n : ℕ}
    {H : Matrix (Fin m) (Fin (n + 1)) ℤ} (hH : H.IsRowHNF)
    (h0 : ∀ i : Fin m, H i 0 = 0) :
    (H.submatrix id Fin.succ).IsRowHNF where
  isRowEchelon _ _ hlt _ hz := by
    apply hH.isRowEchelon hlt
    intro j₁ hj₁
    cases j₁ using Fin.cases with
    | zero => exact h0 _
    | succ j₁' => exact hz j₁' (Fin.succ_lt_succ_iff.mp hj₁)
  pos_of_isLeadingEntry ⦃_ _⦄ hc :=
    hH.pos_of_isLeadingEntry ((isLeadingEntry_submatrix_id_succ_iff h0).mp hc)
  nonneg_above_of_isLeadingEntry ⦃_ _ _⦄ hlt hc :=
    hH.nonneg_above_of_isLeadingEntry hlt ((isLeadingEntry_submatrix_id_succ_iff h0).mp hc)
  lt_above_of_isLeadingEntry ⦃_ _ _⦄ hlt hc :=
    hH.lt_above_of_isLeadingEntry hlt ((isLeadingEntry_submatrix_id_succ_iff h0).mp hc)

/-- Prepending an all-zero initial column preserves row-style Hermite normal form. -/
theorem isRowHermiteNormalForm_consCol_zero {m n : ℕ} {H : Matrix (Fin m) (Fin n) ℤ}
    (hH : H.IsRowHNF) :
    (consCol 0 H).IsRowHNF := by
  have h0 : ∀ i : Fin m, consCol 0 H i 0 = 0 := fun _ ↦ rfl
  have hsub : ((consCol 0 H).submatrix id Fin.succ).IsRowHNF := by
    rwa [submatrix_id_succ_consCol]
  have hlead : ∀ {i : Fin m} {c : Fin (n + 1)},
      (consCol 0 H).IsLeadingEntry i c →
        ∃ c' : Fin n, c = c'.succ ∧ ((consCol 0 H).submatrix id Fin.succ).IsLeadingEntry i c' := by
    intro i c hc
    cases c using Fin.cases with
    | zero => exact absurd rfl hc.2
    | succ c' => exact ⟨c', rfl, (isLeadingEntry_submatrix_id_succ_iff h0).mpr hc⟩
  refine
    { isRowEchelon := fun i₁ i₂ hlt j₂ hz ↦ ?_
      pos_of_isLeadingEntry := fun {i c} hc ↦ ?_
      nonneg_above_of_isLeadingEntry := fun {i₁ i₂ c} hlt hc ↦ ?_
      lt_above_of_isLeadingEntry := fun {i₁ i₂ c} hlt hc ↦ ?_ }
  · cases j₂ using Fin.cases with
    | zero => rfl
    | succ j₂' => exact hsub.isRowEchelon hlt fun j₁ hj₁ ↦ hz j₁.succ (Fin.succ_lt_succ_iff.mpr hj₁)
  · obtain ⟨c', rfl, hc'⟩ := hlead hc; exact hsub.pos_of_isLeadingEntry hc'
  · obtain ⟨c', rfl, hc'⟩ := hlead hc; exact hsub.nonneg_above_of_isLeadingEntry hlt hc'
  · obtain ⟨c', rfl, hc'⟩ := hlead hc; exact hsub.lt_above_of_isLeadingEntry hlt hc'

private lemma isLeadingEntry_submatrix_succ_succ_iff {m n : ℕ}
    {H : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ} (hcol0 : ∀ i : Fin m, H i.succ 0 = 0)
    {i : Fin m} {c : Fin n} :
    (H.submatrix Fin.succ Fin.succ).IsLeadingEntry i c ↔ H.IsLeadingEntry i.succ c.succ := by
  simp only [IsLeadingEntry, submatrix_apply, and_congr_left_iff]
  refine fun _ ↦ ⟨fun h j hj ↦ ?_, fun h j hj ↦ h j.succ (Fin.succ_lt_succ_iff.mpr hj)⟩
  cases j using Fin.cases with
  | zero => exact hcol0 i
  | succ j' => exact h j' (Fin.succ_lt_succ_iff.mp hj)

/-- Dropping row `0` and column `0` of an `(m + 1) × (n + 1)` matrix in row-style Hermite normal
form yields an `m × n` matrix in row-style Hermite normal form. -/
theorem IsRowHNF.submatrix_succ_succ {m n : ℕ}
    {H : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ} (hH : H.IsRowHNF) :
    (H.submatrix Fin.succ Fin.succ).IsRowHNF := by
  have hcol0 : ∀ i : Fin m, H i.succ 0 = 0 := by
    intro i
    by_cases h00 : H 0 0 = 0
    · exact hH.isRowEchelon (Fin.succ_pos i) fun j₁ hj₁ ↦ absurd hj₁ (Fin.not_lt_zero _)
    · by_contra hi0
      have hlead0 : H.IsLeadingEntry 0 0 := ⟨fun j hj ↦ absurd hj (Fin.not_lt_zero _), h00⟩
      have hleadi : H.IsLeadingEntry i.succ 0 := ⟨fun j hj ↦ absurd hj (Fin.not_lt_zero _), hi0⟩
      exact lt_irrefl 0
        (PaperLib.Matrix.IsRowEchelon.lt_of_isLeadingEntry hH.isRowEchelon (Fin.succ_pos i)
          hlead0 hleadi)
  refine
    { isRowEchelon := fun _ _ hlt _ hz ↦ by
        apply hH.isRowEchelon (Fin.succ_lt_succ_iff.mpr hlt)
        intro j₁ hj₁
        cases j₁ using Fin.cases with
        | zero => exact hcol0 _
        | succ j₁' => exact hz j₁' (Fin.succ_lt_succ_iff.mp hj₁)
      pos_of_isLeadingEntry := fun ⦃_ _⦄ hc ↦
        hH.pos_of_isLeadingEntry ((isLeadingEntry_submatrix_succ_succ_iff hcol0).mp hc)
      nonneg_above_of_isLeadingEntry := fun ⦃_ _ _⦄ hlt hc ↦
        hH.nonneg_above_of_isLeadingEntry (Fin.succ_lt_succ_iff.mpr hlt)
          ((isLeadingEntry_submatrix_succ_succ_iff hcol0).mp hc)
      lt_above_of_isLeadingEntry := fun ⦃_ _ _⦄ hlt hc ↦
        hH.lt_above_of_isLeadingEntry (Fin.succ_lt_succ_iff.mpr hlt)
          ((isLeadingEntry_submatrix_succ_succ_iff hcol0).mp hc) }

end Predicate

/-! ### Part 2: Integer Row Space and Uniqueness -/

section RowSpaceAndUniqueness

/-- The integer row space of `A : Matrix (Fin m) (Fin n) ℤ`, defined as the `ℤ`-submodule of
`Fin n → ℤ` spanned by the rows of `A`. -/
@[expose]
def intRowSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Submodule ℤ (Fin n → ℤ) :=
  Submodule.span ℤ (Set.range A)

/-- Definitional equation for `Matrix.intRowSpace`. -/
theorem intRowSpace_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    intRowSpace A = Submodule.span ℤ (Set.range A) :=
  rfl

/-- Left multiplication by any integer matrix `M` can only shrink `Matrix.intRowSpace`. -/
theorem intRowSpace_mul_le {k m n : ℕ} (M : Matrix (Fin k) (Fin m) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) :
    intRowSpace (M * A) ≤ intRowSpace A := by
  rw [intRowSpace_def, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have hrow : (M * A) i = ∑ l : Fin m, M i l • A l := by
    ext j
    simp [Matrix.mul_apply]
  rw [hrow]
  exact Submodule.sum_mem _ fun l _ ↦
    Submodule.smul_mem _ (M i l) (Submodule.subset_span (Set.mem_range_self l))

/-- Left multiplication by an invertible integer matrix `U : GL (Fin m) ℤ` preserves
`Matrix.intRowSpace`. -/
@[simp]
theorem intRowSpace_unit_mul {m n : ℕ} (U : GL (Fin m) ℤ) (A : Matrix (Fin m) (Fin n) ℤ) :
    intRowSpace (U.val * A) = intRowSpace A := by
  refine le_antisymm (intRowSpace_mul_le U.val A) ?_
  calc intRowSpace A = intRowSpace ((1 : Matrix (Fin m) (Fin m) ℤ) * A) := by rw [Matrix.one_mul]
    _ = intRowSpace (U.inv * (U.val * A)) := by rw [← Matrix.mul_assoc, U.inv_val]
    _ ≤ intRowSpace (U.val * A) := intRowSpace_mul_le U.inv (U.val * A)

private lemma exists_leading_of_mem_intRowSpace {m n : ℕ} {H : Matrix (Fin m) (Fin n) ℤ}
    (hH : H.IsRowHNF) {w : Fin n → ℤ} (hw : w ∈ intRowSpace H) (hw0 : w ≠ 0) :
    ∃ (l : Fin m) (c : Fin n),
      H.IsLeadingEntry l c ∧ (∀ j < c, w j = 0) ∧ w c ≠ 0 ∧ H l c ∣ w c := by
  classical
  obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hw
  let S : Finset (Fin m) := Finset.univ.filter fun i ↦ u i ≠ 0 ∧ H i ≠ 0
  have hS : S.Nonempty := by
    by_contra! hne
    apply hw0
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : ¬ (u i ≠ 0 ∧ H i ≠ 0) := fun h ↦ by
      have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
      simp [hne] at hmem
    rcases eq_or_ne (u i) 0 with hu | hu
    · simp [hu]
    · have hHi : H i = 0 := Classical.not_not.mp fun hne' ↦ hi ⟨hu, hne'⟩
      simp [hHi]
  let l : Fin m := S.min' hS
  obtain ⟨hul, hHl⟩ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  obtain ⟨c, hc⟩ := row_ne_zero_iff_exists_isLeadingEntry.mp hHl
  have hterm_lt : ∀ i : Fin m, i < l → ∀ j : Fin n, u i * H i j = 0 := by
    intro i hil j
    by_cases hu : u i = 0
    · simp [hu]
    · by_cases hHi : H i = 0
      · simp [hHi]
      · exfalso
        have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hu, hHi⟩
        exact not_le_of_gt hil (Finset.min'_le S i hmem)
  have hterm_gt : ∀ i : Fin m, l < i → ∀ j ≤ c, H i j = 0 := by
    intro i hli j hjc
    by_cases hHi : H i = 0
    · simp [hHi]
    · obtain ⟨ci, hci⟩ := row_ne_zero_iff_exists_isLeadingEntry.mp hHi
      exact hci.1 j
        (lt_of_le_of_lt hjc
          (PaperLib.Matrix.IsRowEchelon.lt_of_isLeadingEntry hH.isRowEchelon hli hc hci))
  have hwc : (∑ i : Fin m, u i • H i) c = u l * H l c := by
    rw [Finset.sum_apply]
    refine Finset.sum_eq_single l (fun i _ hil ↦ ?_) (fun h ↦ absurd (Finset.mem_univ l) h)
    rcases lt_or_gt_of_ne hil with hil | hli
    · exact hterm_lt i hil c
    · simp [hterm_gt i hli c le_rfl]
  refine ⟨l, c, hc, ?_, ?_, ?_⟩
  · intro j hjc
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases lt_trichotomy i l with hil | rfl | hli
    · exact hterm_lt i hil j
    · rw [Pi.smul_apply, smul_eq_mul, hc.1 j hjc, mul_zero]
    · simp [hterm_gt i hli j hjc.le]
  · rw [hwc]
    exact mul_ne_zero hul hc.2
  · rw [hwc]
    exact dvd_mul_left (H l c) (u l)

private lemma exists_isLeadingEntry_iff_exists_mem_intRowSpace {m n : ℕ}
    {H : Matrix (Fin m) (Fin n) ℤ} (hH : H.IsRowHNF) (c : Fin n) :
    (∃ i : Fin m, H.IsLeadingEntry i c) ↔
      ∃ w ∈ intRowSpace H, (∀ j < c, w j = 0) ∧ w c ≠ 0 := by
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨H i, Submodule.subset_span (Set.mem_range_self i), hi.1, hi.2⟩,
    fun ⟨w, hw, hj0, hwc⟩ ↦ ?_⟩
  have hw0 : w ≠ 0 := fun h0 ↦ hwc (congr_fun h0 c)
  obtain ⟨l, c', hc', hj0', hwc', -⟩ := exists_leading_of_mem_intRowSpace hH hw hw0
  rcases lt_trichotomy c c' with hlt | rfl | hgt
  · exact absurd (hj0' c hlt) hwc
  · exact ⟨l, hc'⟩
  · exact absurd (hj0 c' hgt) hwc'

private lemma isLeadingEntry_imp_of_intRowSpace_eq {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) ℤ}
    (hA : A.IsRowHNF) (hB : B.IsRowHNF)
    (hspan : intRowSpace A = intRowSpace B) :
    ∀ (i : ℕ) (hi : i < m) (c : Fin n),
      A.IsLeadingEntry ⟨i, hi⟩ c ↔ B.IsLeadingEntry ⟨i, hi⟩ c := by
  have hpiv_set : ∀ c : Fin n,
      (∃ i : Fin m, A.IsLeadingEntry i c) ↔ (∃ i : Fin m, B.IsLeadingEntry i c) := fun c ↦ by
    rw [exists_isLeadingEntry_iff_exists_mem_intRowSpace hA c, hspan,
      exists_isLeadingEntry_iff_exists_mem_intRowSpace hB c]
  have hone : ∀ {X Y : Matrix (Fin m) (Fin n) ℤ},
      X.IsRowHNF → Y.IsRowHNF →
      ((c : Fin n) → (∃ i : Fin m, X.IsLeadingEntry i c) ↔ (∃ i : Fin m, Y.IsLeadingEntry i c)) →
      ∀ (i : ℕ) (hi : i < m),
        (∀ i' < i, ∀ (hi' : i' < m) (c : Fin n),
          X.IsLeadingEntry ⟨i', hi'⟩ c ↔ Y.IsLeadingEntry ⟨i', hi'⟩ c) →
        ∀ c : Fin n, X.IsLeadingEntry ⟨i, hi⟩ c → Y.IsLeadingEntry ⟨i, hi⟩ c := by
    intro X Y hX hY hset i hi ih c hXc
    obtain ⟨iY, hYc⟩ := (hset c).mp ⟨⟨i, hi⟩, hXc⟩
    rcases lt_trichotomy iY ⟨i, hi⟩ with hlt | rfl | hgt
    · have hXc' : X.IsLeadingEntry iY c := (ih iY.val hlt iY.isLt c).mpr hYc
      exact absurd
        (PaperLib.Matrix.IsRowEchelon.lt_of_isLeadingEntry hX.isRowEchelon hlt hXc' hXc)
        (lt_irrefl c)
    · exact hYc
    · have hYi_ne : Y ⟨i, hi⟩ ≠ 0 := fun h0 ↦ hYc.row_ne_zero (hY.zero_of_lt h0 hgt)
      obtain ⟨c', hYc'⟩ := row_ne_zero_iff_exists_isLeadingEntry.mp hYi_ne
      have hcc' : c' < c :=
        PaperLib.Matrix.IsRowEchelon.lt_of_isLeadingEntry hY.isRowEchelon hgt hYc' hYc
      obtain ⟨iX', hXc'⟩ := (hset c').mpr ⟨⟨i, hi⟩, hYc'⟩
      have hiX'_lt : iX' < ⟨i, hi⟩ := by
        rcases lt_trichotomy iX' ⟨i, hi⟩ with hlt' | rfl | hgt'
        · exact hlt'
        · exact absurd (hXc'.unique hXc) hcc'.ne
        · exact absurd
            (PaperLib.Matrix.IsRowEchelon.lt_of_isLeadingEntry hX.isRowEchelon hgt' hXc hXc')
            (lt_asymm hcc')
      have hYc'_iX' : Y.IsLeadingEntry iX' c' := (ih iX'.val hiX'_lt iX'.isLt c').mp hXc'
      exact absurd
        (PaperLib.Matrix.IsRowEchelon.lt_of_isLeadingEntry hY.isRowEchelon hiX'_lt hYc'_iX' hYc')
        (lt_irrefl c')
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi c
    exact ⟨hone hA hB hpiv_set i hi ih c,
      hone hB hA (fun c' ↦ (hpiv_set c').symm) i hi (fun i' hlt hi' c' ↦ (ih i' hlt hi' c').symm) c⟩

/-- **Uniqueness of Row-Style Integer Hermite Normal Form**: two `m × n` integer matrices in
row-style Hermite normal form with the same integer row space are equal. -/
theorem IsRowHNF.eq_of_intRowSpace_eq {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (hA : A.IsRowHNF) (hB : B.IsRowHNF)
    (hspan : intRowSpace A = intRowSpace B) : A = B := by
  have hlead_iff : ∀ (i : Fin m) (c : Fin n), A.IsLeadingEntry i c ↔ B.IsLeadingEntry i c :=
    fun i c ↦ isLeadingEntry_imp_of_intRowSpace_eq hA hB hspan i.val i.isLt c
  have hpiv_dvd : ∀ {X Y : Matrix (Fin m) (Fin n) ℤ},
      Y.IsRowHNF →
      intRowSpace X = intRowSpace Y →
      (∀ (i : Fin m) (c : Fin n), X.IsLeadingEntry i c ↔ Y.IsLeadingEntry i c) →
      ∀ (i : Fin m) (c : Fin n), X.IsLeadingEntry i c → Y i c ∣ X i c := by
    intro X Y hY hXY hiff i c hXc
    have hYc : Y.IsLeadingEntry i c := (hiff i c).mp hXc
    obtain ⟨l, c', hYl, hj0, hne, hdvd⟩ := exists_leading_of_mem_intRowSpace hY
      (hXY ▸ Submodule.subset_span (Set.mem_range_self i)) hXc.row_ne_zero
    have hXc' : X.IsLeadingEntry i c' := ⟨hj0, hne⟩
    have hc_eq : c' = c := hXc'.unique hXc
    rw [hc_eq] at hYl hdvd
    obtain rfl : l = i := by
      rcases lt_trichotomy l i with hlt | rfl | hgt
      · exact absurd
          (PaperLib.Matrix.IsRowEchelon.lt_of_isLeadingEntry hY.isRowEchelon hlt hYl hYc)
          (lt_irrefl c)
      · rfl
      · exact absurd
          (PaperLib.Matrix.IsRowEchelon.lt_of_isLeadingEntry hY.isRowEchelon hgt hYc hYl)
          (lt_irrefl c)
    exact hdvd
  have hpiv_eq : ∀ (i : Fin m) (c : Fin n), A.IsLeadingEntry i c → A i c = B i c :=
    fun i c hAc ↦ Int.dvd_antisymm (hA.pos_of_isLeadingEntry hAc).le
      (hB.pos_of_isLeadingEntry ((hlead_iff i c).mp hAc)).le
      (hpiv_dvd hA hspan.symm (fun i' c' ↦ (hlead_iff i' c').symm) i c ((hlead_iff i c).mp hAc))
      (hpiv_dvd hB hspan hlead_iff i c hAc)
  ext i j
  suffices hrow : A i = B i from congr_fun hrow j
  by_contra hne
  let w : Fin n → ℤ := A i - B i
  have hw : w ∈ intRowSpace A :=
    sub_mem (Submodule.subset_span (Set.mem_range_self i))
      (hspan ▸ Submodule.subset_span (Set.mem_range_self i))
  obtain ⟨l, c, hAl, -, hwc, hdvd⟩ :=
    exists_leading_of_mem_intRowSpace hA hw (sub_ne_zero.mpr hne)
  have hBl : B.IsLeadingEntry l c := (hlead_iff l c).mp hAl
  have hpiv : A l c = B l c := hpiv_eq l c hAl
  rcases lt_trichotomy i l with hlt | rfl | hgt
  · have hA1 : 0 ≤ A i c := hA.nonneg_above_of_isLeadingEntry hlt hAl
    have hA2 : A i c < A l c := hA.lt_above_of_isLeadingEntry hlt hAl
    have hB1 : 0 ≤ B i c := hB.nonneg_above_of_isLeadingEntry hlt hBl
    have hB2 : B i c < A l c := hpiv ▸ hB.lt_above_of_isLeadingEntry hlt hBl
    obtain ⟨k, hk⟩ := hdvd
    have hwc_eq : A i c - B i c = A l c * k := hk
    have hk0 : k = 0 := by nlinarith
    exact hwc (by simp [w, hwc_eq, hk0])
  · exact hwc (by simp [w, hpiv])
  · have hA0 : A i c = 0 := hA.isRowEchelon hgt hAl.1
    have hB0 : B i c = 0 := hB.isRowEchelon hgt hBl.1
    exact hwc (by simp [w, hA0, hB0])

end RowSpaceAndUniqueness

/-! ### Part 3: Constructive Existence and Canonical Normal-Form Operator -/

section ExistenceAndNormalForm

private lemma single_mul_single_self_of_ne {m : ℕ} {i j : Fin m} (hij : i ≠ j) (c d : ℤ) :
    Matrix.single i j c * Matrix.single i j d = 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hl : l = j
  · subst hl
    simp [Matrix.single, hij]
  · simp [Matrix.single, Ne.symm hl]

private lemma one_add_single_mul_neg {m : ℕ} {i j : Fin m} (hij : i ≠ j) (c : ℤ) :
    (1 + Matrix.single i j c) * (1 + Matrix.single i j (-c)) = 1 := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one, single_mul_single_self_of_ne hij, add_zero, add_assoc, ← single_add,
    neg_add_cancel, single_zero, add_zero]

private def addRowUnit {m : ℕ} (c : ℤ) (i j : Fin m) (hij : i ≠ j) : GL (Fin m) ℤ where
  val := 1 + Matrix.single j i c
  inv := 1 + Matrix.single j i (-c)
  val_inv := one_add_single_mul_neg hij.symm c
  inv_val := by simpa only [neg_neg] using one_add_single_mul_neg hij.symm (-c)

private lemma addRowUnit_mul {m n : ℕ} (c : ℤ) (i j : Fin m) (hij : i ≠ j)
    (A : Matrix (Fin m) (Fin n) ℤ) :
    (addRowUnit c i j hij).val * A = A.addRow c i j := by
  ext a b
  rw [addRowUnit, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, addRow_apply]
  by_cases ha : a = j
  · subst ha
    simp [Matrix.mul_apply, Matrix.single]
  · simp [Matrix.mul_apply, Matrix.single, ha, Ne.symm ha]

private def negRowZeroUnit (m : ℕ) : GL (Fin (m + 1)) ℤ where
  val := Matrix.diagonal (Fin.cons (-1) 1)
  inv := Matrix.diagonal (Fin.cons (-1) 1)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    ext a b; by_cases hab : a = b
    · subst hab; cases a using Fin.cases <;> simp
    · simp [hab]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    ext a b; by_cases hab : a = b
    · subst hab; cases a using Fin.cases <;> simp
    · simp [hab]

private def swapRowsMat {m : ℕ} (i₁ i₂ : Fin m) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun a b ↦ if Equiv.swap i₁ i₂ a = b then 1 else 0

private lemma swapRowsMat_mul {m n : ℕ} (i₁ i₂ : Fin m) (A : Matrix (Fin m) (Fin n) ℤ) :
    swapRowsMat i₁ i₂ * A = A.swapRows i₁ i₂ := by
  ext a b
  rw [Matrix.mul_apply, swapRows_apply, Finset.sum_eq_single (Equiv.swap i₁ i₂ a)]
  · simp [swapRowsMat]
  · intro l _ hl; simp [swapRowsMat, Ne.symm hl]
  · intro h; exact absurd (Finset.mem_univ _) h

private def swapRowsUnit {m : ℕ} (i₁ i₂ : Fin m) : GL (Fin m) ℤ where
  val := swapRowsMat i₁ i₂
  inv := swapRowsMat i₁ i₂
  val_inv := by rw [swapRowsMat_mul]; ext a b; simp [swapRows_apply, swapRowsMat, Matrix.one_apply]
  inv_val := by rw [swapRowsMat_mul]; ext a b; simp [swapRows_apply, swapRowsMat, Matrix.one_apply]

private def clearColZeroMat {m : ℕ} (c : Fin m → ℤ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j)
      (fun i' ↦ Fin.cases (c i') (fun j' ↦ if i' = j' then 1 else 0) j) i

private lemma clearColZeroMat_mul_zero {m k : ℕ} (c : Fin m → ℤ)
    (B : Matrix (Fin (m + 1)) (Fin k) ℤ) (j : Fin k) :
    (clearColZeroMat c * B) 0 j = B 0 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  have hsum : (∑ l : Fin m, clearColZeroMat c 0 l.succ * B l.succ j) = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by simp [clearColZeroMat]
  rw [hsum]; simp [clearColZeroMat]

private lemma clearColZeroMat_mul_succ {m k : ℕ} (c : Fin m → ℤ)
    (B : Matrix (Fin (m + 1)) (Fin k) ℤ) (i : Fin m) (j : Fin k) :
    (clearColZeroMat c * B) i.succ j = c i * B 0 j + B i.succ j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  have hsum : (∑ l : Fin m, clearColZeroMat c i.succ l.succ * B l.succ j) = B i.succ j := by
    rw [Finset.sum_eq_single i]
    · simp [clearColZeroMat]
    · intro l _ hl; simp [clearColZeroMat, Ne.symm hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]; simp [clearColZeroMat]

private lemma clearColZeroMat_mul_neg {m : ℕ} (c : Fin m → ℤ) :
    clearColZeroMat c * clearColZeroMat (-c) = 1 := by
  ext i j
  cases i using Fin.cases with
  | zero =>
    rw [clearColZeroMat_mul_zero]
    cases j using Fin.cases with
    | zero => simp [clearColZeroMat]
    | succ j' => simp [clearColZeroMat, (Fin.succ_ne_zero j').symm]
  | succ i' =>
    rw [clearColZeroMat_mul_succ]
    cases j using Fin.cases with
    | zero => simp [clearColZeroMat]
    | succ j' => simp [clearColZeroMat, Matrix.one_apply, Fin.succ_inj]

private def clearColZeroUnit {m : ℕ} (c : Fin m → ℤ) : GL (Fin (m + 1)) ℤ where
  val := clearColZeroMat c
  inv := clearColZeroMat (-c)
  val_inv := clearColZeroMat_mul_neg c
  inv_val := by simpa only [neg_neg] using clearColZeroMat_mul_neg (-c)

private lemma pivotBorder_mul_zero {m k : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)
    (C : Matrix (Fin (m + 1)) (Fin k) ℤ) (j : Fin k) :
    (pivotBorder M * C) 0 j = C 0 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  have hsum : (∑ l : Fin m, pivotBorder M 0 l.succ * C l.succ j) = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by simp
  rw [hsum]; simp

private lemma pivotBorder_mul_succ {m k : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)
    (C : Matrix (Fin (m + 1)) (Fin k) ℤ) (i : Fin m) (j : Fin k) :
    (pivotBorder M * C) i.succ j = (M * C.submatrix Fin.succ id) i j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp [Matrix.mul_apply]

private lemma pivotBorder_mul_pivotBorder {m : ℕ} (M N : Matrix (Fin m) (Fin m) ℤ) :
    pivotBorder M * pivotBorder N = pivotBorder (M * N) := by
  ext i j
  cases i using Fin.cases with
  | zero => rw [pivotBorder_mul_zero]; cases j using Fin.cases <;> simp
  | succ i' =>
    rw [pivotBorder_mul_succ]
    cases j using Fin.cases with | zero => simp [Matrix.mul_apply] | succ _ => rfl

private lemma pivotBorder_one {m : ℕ} :
    pivotBorder (1 : Matrix (Fin m) (Fin m) ℤ) = 1 := by
  ext i j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with | zero => simp | succ j' => simp [(Fin.succ_ne_zero j').symm]
  | succ _ => cases j using Fin.cases <;> simp [Matrix.one_apply, Fin.succ_inj]

private def liftGLSucc {m : ℕ} (U : GL (Fin m) ℤ) : GL (Fin (m + 1)) ℤ where
  val := pivotBorder U.val
  inv := pivotBorder U.inv
  val_inv := by rw [pivotBorder_mul_pivotBorder, U.val_inv, pivotBorder_one]
  inv_val := by rw [pivotBorder_mul_pivotBorder, U.inv_val, pivotBorder_one]

private lemma exists_unit_mul_col_zero_cleared_aux {m n : ℕ} :
    ∀ (k : ℕ) (B : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ),
      (∃ i : Fin (m + 1), B i 0 ≠ 0 ∧ (B i 0).natAbs = k) →
      ∃ U : GL (Fin (m + 1)) ℤ,
        0 < (U.val * B) 0 0 ∧ ∀ i : Fin m, (U.val * B) i.succ 0 = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro B ⟨i₀, hi₀_ne, hi₀_abs⟩
    let S : GL (Fin (m + 1)) ℤ := swapRowsUnit 0 i₀
    have hSB0 : (S.val * B) 0 0 = B i₀ 0 := by
      change (swapRowsMat 0 i₀ * B) 0 0 = B i₀ 0
      rw [swapRowsMat_mul, swapRows_apply, Equiv.swap_apply_left]
    let D : GL (Fin (m + 1)) ℤ := if (S.val * B) 0 0 < 0 then negRowZeroUnit m else 1
    let B₁ : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ := (D * S).val * B
    have hB₁_eq : B₁ = D.val * (S.val * B) := by simp [B₁, Units.val_mul, Matrix.mul_assoc]
    have hB₁_pos : 0 < B₁ 0 0 := by
      rw [hB₁_eq]; dsimp [D]; split_ifs with hneg
      · simp only [negRowZeroUnit, Matrix.diagonal_mul, Fin.cons_zero]
        omega
      · simp only [Units.val_one, Matrix.one_mul]
        have hne : (S.val * B) 0 0 ≠ 0 := hSB0 ▸ hi₀_ne
        omega
    have hB₁_abs : (B₁ 0 0).natAbs = k := by
      rw [hB₁_eq]; dsimp [D]; split_ifs with hneg
      · simp only [negRowZeroUnit, Matrix.diagonal_mul, Fin.cons_zero, neg_mul, one_mul,
          Int.natAbs_neg, hSB0, hi₀_abs]
      · simp only [Units.val_one, Matrix.one_mul, hSB0, hi₀_abs]
    let c : Fin m → ℤ := fun i ↦ -(B₁ i.succ 0 / B₁ 0 0)
    let L : GL (Fin (m + 1)) ℤ := clearColZeroUnit c
    let B₂ : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ := L.val * B₁
    have hB₂_00 : B₂ 0 0 = B₁ 0 0 := clearColZeroMat_mul_zero c B₁ 0
    have hB₂_succ : ∀ i : Fin m, B₂ i.succ 0 = B₁ i.succ 0 % B₁ 0 0 := fun i ↦ by
      change (clearColZeroMat c * B₁) i.succ 0 = B₁ i.succ 0 % B₁ 0 0
      rw [clearColZeroMat_mul_succ]; dsimp [c]; rw [Int.emod_def]; ring
    have hB₂_eq : (L * (D * S)).val * B = B₂ := by
      simp [B₂, B₁, Units.val_mul, Matrix.mul_assoc]
    by_cases hrem : ∀ i : Fin m, B₂ i.succ 0 = 0
    · refine ⟨L * (D * S), ?_, ?_⟩
      · rw [hB₂_eq, hB₂_00]; exact hB₁_pos
      · intro i; rw [hB₂_eq]; exact hrem i
    · push Not at hrem
      obtain ⟨i₁, hi₁⟩ := hrem
      have hrem_nn : 0 ≤ B₂ i₁.succ 0 := hB₂_succ i₁ ▸ Int.emod_nonneg _ hB₁_pos.ne'
      have hrem_lt : B₂ i₁.succ 0 < B₁ 0 0 := hB₂_succ i₁ ▸ Int.emod_lt_of_pos _ hB₁_pos
      have hlt_k : (B₂ i₁.succ 0).natAbs < k := by
        rw [← hB₁_abs, ← Int.ofNat_lt, Int.natAbs_of_nonneg hrem_nn,
          Int.natAbs_of_nonneg hB₁_pos.le]
        exact hrem_lt
      obtain ⟨U_rec, hrec_pos, hrec_zero⟩ :=
        ih (B₂ i₁.succ 0).natAbs hlt_k B₂ ⟨i₁.succ, hi₁, rfl⟩
      have hrec_eq : (U_rec * (L * (D * S))).val * B = U_rec.val * B₂ := by
        rw [Units.val_mul, Matrix.mul_assoc, hB₂_eq]
      refine ⟨U_rec * (L * (D * S)), ?_, ?_⟩
      · rw [hrec_eq]; exact hrec_pos
      · intro i; rw [hrec_eq]; exact hrec_zero i

private lemma exists_unit_mul_col_zero_cleared {m n : ℕ}
    (B : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ) (hnz : ∃ i : Fin (m + 1), B i 0 ≠ 0) :
    ∃ U : GL (Fin (m + 1)) ℤ,
      0 < (U.val * B) 0 0 ∧ ∀ i : Fin m, (U.val * B) i.succ 0 = 0 := by
  obtain ⟨i₀, hi₀⟩ := hnz
  exact exists_unit_mul_col_zero_cleared_aux (B i₀ 0).natAbs B ⟨i₀, hi₀, rfl⟩

private lemma exists_unit_mul_reduce_top_row_aux {m n : ℕ}
    (D : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ)
    (hD0 : ∀ i : Fin m, D i.succ 0 = 0)
    (hD' : (D.submatrix Fin.succ Fin.succ).IsRowHNF) :
    ∀ t : ℕ, t ≤ m → ∃ U : GL (Fin (m + 1)) ℤ,
      (U.val * D) 0 0 = D 0 0 ∧
      (∀ i : Fin m, (U.val * D) i.succ = D i.succ) ∧
      (∀ (i : Fin m) (c : Fin n), (i : ℕ) < t →
        (D.submatrix Fin.succ Fin.succ).IsLeadingEntry i c →
        0 ≤ (U.val * D) 0 c.succ ∧ (U.val * D) 0 c.succ < (U.val * D) i.succ c.succ) := by
  intro t
  induction t with
  | zero => exact fun _ ↦ ⟨1, by simp, fun _ ↦ by simp, fun _ _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ t ih =>
    intro ht
    obtain ⟨U, hU00, hUsucc, hUred⟩ := ih (Nat.le_of_succ_le ht)
    let H' : Matrix (Fin m) (Fin n) ℤ := D.submatrix Fin.succ Fin.succ
    let i₀ : Fin m := ⟨t, ht⟩
    by_cases hrow : H' i₀ = 0
    · refine ⟨U, hU00, hUsucc, fun i c hi hc ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact hUred i c hlt hc
      · have hi_eq : i = i₀ := Fin.ext heq; subst hi_eq; exact absurd hrow hc.row_ne_zero
    · obtain ⟨c₀, hc₀⟩ := row_ne_zero_iff_exists_isLeadingEntry.mp hrow
      have hpiv_pos : 0 < H' i₀ c₀ := hD'.pos_of_isLeadingEntry hc₀
      let E : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ := U.val * D
      let q : ℤ := -(E 0 c₀.succ / H' i₀ c₀)
      let Aop : GL (Fin (m + 1)) ℤ := addRowUnit q i₀.succ 0 (Fin.succ_ne_zero i₀)
      have hmul : (Aop * U).val * D = E.addRow q i₀.succ 0 := by
        rw [Units.val_mul, Matrix.mul_assoc, addRowUnit_mul]
      refine ⟨Aop * U, ?_, ?_, ?_⟩
      · rw [hmul, addRow_apply_same]
        have hi₀0 : E i₀.succ 0 = 0 := (congr_fun (hUsucc i₀) 0).trans (hD0 i₀)
        simp [E, hi₀0, hU00]
      · intro i; ext j
        rw [hmul, E.addRow_apply_ne q (Fin.succ_ne_zero i) j]
        exact congr_fun (hUsucc i) j
      · intro i c hi hc
        have hE_succ : E i.succ c.succ = H' i c := congr_fun (hUsucc i) c.succ
        have hE'_succ : ((Aop * U).val * D) i.succ c.succ = H' i c := by
          rw [hmul, E.addRow_apply_ne q (Fin.succ_ne_zero i) c.succ, hE_succ]
        rw [hE'_succ]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · have hcc₀ : c < c₀ :=
            PaperLib.Matrix.IsRowEchelon.lt_of_isLeadingEntry hD'.isRowEchelon
              (Fin.mk_lt_mk.mpr hlt) hc hc₀
          have hEi₀ : E i₀.succ c.succ = 0 := (congr_fun (hUsucc i₀) c.succ).trans (hc₀.1 c hcc₀)
          have h0c : ((Aop * U).val * D) 0 c.succ = E 0 c.succ := by
            rw [hmul, addRow_apply_same]; simp [hEi₀]
          rw [h0c, ← hE_succ]; exact hUred i c hlt hc
        · have hi_eq : i = i₀ := Fin.ext heq; subst hi_eq
          have hc_eq : c₀ = c := hc₀.unique hc; subst hc_eq
          have hEi₀ : E i₀.succ c₀.succ = H' i₀ c₀ := congr_fun (hUsucc i₀) c₀.succ
          have h0c₀ : ((Aop * U).val * D) 0 c₀.succ = E 0 c₀.succ % H' i₀ c₀ := by
            rw [hmul, addRow_apply_same]
            change E 0 c₀.succ + q * E i₀.succ c₀.succ = E 0 c₀.succ % H' i₀ c₀
            rw [hEi₀]; dsimp [q]; rw [Int.emod_def]; ring
          rw [h0c₀]; exact ⟨Int.emod_nonneg _ hpiv_pos.ne', Int.emod_lt_of_pos _ hpiv_pos⟩

private lemma isRowHNF_of_top_pivot {m n : ℕ}
    {E : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ}
    (hE00 : 0 < E 0 0) (hEcol : ∀ i : Fin m, E i.succ 0 = 0)
    (hE' : (E.submatrix Fin.succ Fin.succ).IsRowHNF)
    (hEred : ∀ (i : Fin m) (c : Fin n),
      (E.submatrix Fin.succ Fin.succ).IsLeadingEntry i c →
        0 ≤ E 0 c.succ ∧ E 0 c.succ < E i.succ c.succ) :
    E.IsRowHNF := by
  have hlead0 : E.IsLeadingEntry 0 0 := ⟨fun j hj ↦ absurd hj (Fin.not_lt_zero _), hE00.ne'⟩
  have habove : ∀ {r₁ r₂ : Fin (m + 1)} {col : Fin (n + 1)},
      r₁ < r₂ → E.IsLeadingEntry r₂ col →
        ∃ (i₂ : Fin m) (c : Fin n), r₂ = i₂.succ ∧ col = c.succ ∧
          (E.submatrix Fin.succ Fin.succ).IsLeadingEntry i₂ c ∧
          (r₁ = 0 ∨ ∃ i₁ : Fin m, r₁ = i₁.succ ∧ i₁ < i₂) := by
    intro r₁ r₂ col hlt hc
    cases r₂ using Fin.cases with
    | zero => exact absurd hlt (Fin.not_lt_zero _)
    | succ i₂ =>
      cases col using Fin.cases with
      | zero => exact absurd (hEcol i₂) hc.2
      | succ c =>
        refine ⟨i₂, c, rfl, rfl, (isLeadingEntry_submatrix_succ_succ_iff hEcol).mpr hc, ?_⟩
        cases r₁ using Fin.cases with
        | zero => exact Or.inl rfl
        | succ i₁ => exact Or.inr ⟨i₁, rfl, Fin.succ_lt_succ_iff.mp hlt⟩
  refine
    { isRowEchelon := fun r₁ r₂ hlt j₂ hz ↦ ?_
      pos_of_isLeadingEntry := fun ⦃r col⦄ hc ↦ ?_
      nonneg_above_of_isLeadingEntry := fun ⦃r₁ r₂ col⦄ hlt hc ↦ ?_
      lt_above_of_isLeadingEntry := fun ⦃r₁ r₂ col⦄ hlt hc ↦ ?_ }
  · cases r₁ using Fin.cases with
    | zero =>
      cases j₂ using Fin.cases with
      | zero =>
        cases r₂ using Fin.cases with
        | zero => exact absurd hlt (lt_irrefl 0)
        | succ i₂ => exact hEcol i₂
      | succ c₂ => exact absurd (hz 0 (Fin.succ_pos c₂)) hE00.ne'
    | succ i₁ =>
      cases r₂ using Fin.cases with
      | zero => exact absurd hlt (Fin.not_lt_zero _)
      | succ i₂ =>
        cases j₂ using Fin.cases with
        | zero => exact hEcol i₂
        | succ c₂ =>
          exact hE'.isRowEchelon (Fin.succ_lt_succ_iff.mp hlt) fun c₁ hc₁ ↦
            hz c₁.succ (Fin.succ_lt_succ_iff.mpr hc₁)
  · cases r using Fin.cases with
    | zero => obtain rfl : col = 0 := hc.unique hlead0; exact hE00
    | succ i =>
      cases col using Fin.cases with
      | zero => exact absurd (hEcol i) hc.2
      | succ c =>
        exact hE'.pos_of_isLeadingEntry ((isLeadingEntry_submatrix_succ_succ_iff hEcol).mpr hc)
  · obtain ⟨i₂, c, rfl, rfl, hc', rfl | ⟨i₁, rfl, hlt'⟩⟩ := habove hlt hc
    · exact (hEred i₂ c hc').1
    · exact hE'.nonneg_above_of_isLeadingEntry hlt' hc'
  · obtain ⟨i₂, c, rfl, rfl, hc', rfl | ⟨i₁, rfl, hlt'⟩⟩ := habove hlt hc
    · exact (hEred i₂ c hc').2
    · exact hE'.lt_above_of_isLeadingEntry hlt' hc'

/-- **Existence of Row-Style Integer Hermite Normal Form**: every `m × n` integer matrix `A`
can be left-multiplied by a unimodular integer matrix `U : GL (Fin m) ℤ` so that `U.val * A` is
in row-style Hermite normal form. -/
theorem exists_unit_mul_isRowHermiteNormalForm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    ∃ U : GL (Fin m) ℤ, IsRowHNF (U.val * A) := by
  induction n generalizing m with
  | zero =>
    refine ⟨1,
      { isRowEchelon := fun _ _ _ j₂ _ ↦ j₂.elim0
        pos_of_isLeadingEntry := fun ⦃_ c⦄ _ ↦ c.elim0
        nonneg_above_of_isLeadingEntry := fun ⦃_ _ c⦄ _ _ ↦ c.elim0
        lt_above_of_isLeadingEntry := fun ⦃_ _ c⦄ _ _ ↦ c.elim0 }⟩
  | succ n ih =>
    by_cases hcol0 : ∀ i : Fin m, A i 0 = 0
    · obtain ⟨U, hU⟩ := ih (A.submatrix id Fin.succ)
      refine ⟨U, ?_⟩
      have hcons : A = consCol 0 (A.submatrix id Fin.succ) := by
        ext i j; cases j using Fin.cases with | zero => exact hcol0 i | succ _ => rfl
      have hmul : U.val * A = consCol 0 (U.val * A.submatrix id Fin.succ) := by
        conv_lhs => rw [hcons]
        ext i j; cases j using Fin.cases <;> simp [Matrix.mul_apply]
      rw [hmul]
      exact isRowHermiteNormalForm_consCol_zero hU
    · push Not at hcol0
      cases m with
      | zero => obtain ⟨i, _⟩ := hcol0; exact i.elim0
      | succ m =>
        obtain ⟨U₁, hC00, hCcol⟩ := exists_unit_mul_col_zero_cleared A hcol0
        let C : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ := U₁.val * A
        obtain ⟨U₂, hU₂⟩ := ih (C.submatrix Fin.succ Fin.succ)
        let D : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ := (liftGLSucc U₂).val * C
        have hD00 : D 0 0 = C 0 0 := pivotBorder_mul_zero U₂.val C 0
        have hDcol : ∀ i : Fin m, D i.succ 0 = 0 := by
          intro i
          change (pivotBorder U₂.val * C) i.succ 0 = 0
          rw [pivotBorder_mul_succ]
          have hsub : C.submatrix Fin.succ id = consCol 0 (C.submatrix Fin.succ Fin.succ) := by
            ext i' j'; cases j' using Fin.cases with | zero => exact hCcol i' | succ _ => rfl
          rw [hsub]; simp [Matrix.mul_apply]
        have hDsub : D.submatrix Fin.succ Fin.succ = U₂.val * C.submatrix Fin.succ Fin.succ := by
          ext i j; exact pivotBorder_mul_succ U₂.val C i j.succ
        have hD' : (D.submatrix Fin.succ Fin.succ).IsRowHNF := by rwa [hDsub]
        obtain ⟨U₃, hE00, hEsucc, hEred⟩ :=
          exists_unit_mul_reduce_top_row_aux D hDcol hD' m le_rfl
        refine ⟨U₃ * (liftGLSucc U₂ * U₁), ?_⟩
        have hEeq : (U₃ * (liftGLSucc U₂ * U₁)).val * A = U₃.val * D := by
          simp [D, C, Units.val_mul, Matrix.mul_assoc]
        have hsubE : (U₃.val * D).submatrix Fin.succ Fin.succ = D.submatrix Fin.succ Fin.succ := by
          ext i j; exact congr_fun (hEsucc i) j.succ
        rw [hEeq]
        refine isRowHNF_of_top_pivot ?_ ?_ (hsubE.symm ▸ hD')
          fun i c hc ↦ hEred i c i.isLt (hsubE ▸ hc)
        · rw [hE00, hD00]; exact hC00
        · intro i; exact (congr_fun (hEsucc i) 0).trans (hDcol i)

/-- A chosen unimodular row-transformation matrix `U : GL (Fin m) ℤ` putting `A` into row-style
Hermite normal form. -/
@[expose]
noncomputable def rowHermiteNormalFormUnit {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    GL (Fin m) ℤ :=
  (exists_unit_mul_isRowHermiteNormalForm A).choose

/-- The canonical row-style integer Hermite normal form `H = U * A` of
`A : Matrix (Fin m) (Fin n) ℤ`. -/
@[expose]
noncomputable def rowHermiteNormalForm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (Fin m) (Fin n) ℤ :=
  (rowHermiteNormalFormUnit A).val * A

/-- Definitional equation for `Matrix.rowHermiteNormalForm`. -/
theorem rowHermiteNormalForm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    A.rowHermiteNormalForm = (rowHermiteNormalFormUnit A).val * A :=
  rfl

/-- `A.rowHermiteNormalForm` is in row-style Hermite normal form. -/
theorem isRowHermiteNormalForm_rowHermiteNormalForm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    A.rowHermiteNormalForm.IsRowHNF :=
  (exists_unit_mul_isRowHermiteNormalForm A).choose_spec

/-- `A.rowHermiteNormalForm` has the same integer row space as `A`. -/
theorem intRowSpace_rowHermiteNormalForm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    intRowSpace A.rowHermiteNormalForm = intRowSpace A :=
  intRowSpace_unit_mul (rowHermiteNormalFormUnit A) A

/-- Matrices related by left multiplication by `U : GL (Fin m) ℤ` share the same row-style
Hermite normal form. -/
theorem rowHermiteNormalForm_eq_of_unit_mul {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    {U : GL (Fin m) ℤ} (h : U.val * A = B) :
    A.rowHermiteNormalForm = B.rowHermiteNormalForm := by
  refine (isRowHermiteNormalForm_rowHermiteNormalForm A).eq_of_intRowSpace_eq
    (isRowHermiteNormalForm_rowHermiteNormalForm B) ?_
  rw [intRowSpace_rowHermiteNormalForm, intRowSpace_rowHermiteNormalForm, ← h,
    intRowSpace_unit_mul]

/-- Left multiplication by `U : GL (Fin m) ℤ` leaves `Matrix.rowHermiteNormalForm` unchanged. -/
@[simp]
theorem rowHermiteNormalForm_unit_mul {m n : ℕ} (U : GL (Fin m) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) :
    (U.val * A).rowHermiteNormalForm = A.rowHermiteNormalForm :=
  (rowHermiteNormalForm_eq_of_unit_mul rfl).symm

/-- Two `m × n` integer matrices have the same row-style Hermite normal form if and only if they
lie in the same left `GL (Fin m) ℤ`-orbit. -/
theorem rowHermiteNormalForm_eq_iff_exists_unit_mul {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) ℤ} :
    A.rowHermiteNormalForm = B.rowHermiteNormalForm ↔ ∃ U : GL (Fin m) ℤ, U.val * A = B := by
  refine ⟨fun h ↦ ?_, fun ⟨U, hU⟩ ↦ rowHermiteNormalForm_eq_of_unit_mul hU⟩
  refine ⟨(rowHermiteNormalFormUnit B)⁻¹ * rowHermiteNormalFormUnit A, ?_⟩
  rw [Units.val_mul, Matrix.mul_assoc, (rowHermiteNormalForm_def A).symm, h,
    rowHermiteNormalForm_def B, ← Matrix.mul_assoc]
  change (rowHermiteNormalFormUnit B).inv * (rowHermiteNormalFormUnit B).val * B = B
  rw [(rowHermiteNormalFormUnit B).inv_val, Matrix.one_mul]

/-- Every matrix already in row-style Hermite normal form equals its own `rowHermiteNormalForm`. -/
theorem IsRowHNF.rowHermiteNormalForm_eq {m n : ℕ}
    {H : Matrix (Fin m) (Fin n) ℤ} (hH : H.IsRowHNF) :
    H.rowHermiteNormalForm = H :=
  (isRowHermiteNormalForm_rowHermiteNormalForm H).eq_of_intRowSpace_eq hH
    (intRowSpace_rowHermiteNormalForm H)

/-- `Matrix.rowHermiteNormalForm` is idempotent. -/
@[simp]
theorem rowHermiteNormalForm_idem {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    A.rowHermiteNormalForm.rowHermiteNormalForm = A.rowHermiteNormalForm :=
  (isRowHermiteNormalForm_rowHermiteNormalForm A).rowHermiteNormalForm_eq

end ExistenceAndNormalForm

/-! ### Part 4: Concrete Full-Rank and Rank-Deficient Witnesses -/

section ConcreteWitnesses

/-- Concrete full-row-rank `3 × 8` integer matrix in row-style Hermite normal form, with pivots
`2, 3, 5` in columns `0, 2, 5` and reduced nonnegative entries above each pivot. -/
@[expose]
def hnfWitnessFullRank : Matrix (Fin 3) (Fin 8) ℤ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => 2 | 0, 1 => 1 | 0, 3 => 2 | 0, 4 => -1 | 0, 5 => 1 | 0, 6 => 3 | 0, 7 => -2
    | 1, 2 => 3 | 1, 3 => 1 | 1, 4 => 2 | 1, 5 => 2 | 1, 6 => -1 | 1, 7 => 4
    | 2, 5 => 5 | 2, 6 => 2 | 2, 7 => -3
    | _, _ => 0

/-- `Matrix.hnfWitnessFullRank` is in row-style Hermite normal form. -/
theorem isRowHermiteNormalForm_hnfWitnessFullRank :
    hnfWitnessFullRank.IsRowHNF := by decide

/-- `Matrix.hnfWitnessFullRank` is fixed by `Matrix.rowHermiteNormalForm`. -/
theorem rowHermiteNormalForm_hnfWitnessFullRank :
    hnfWitnessFullRank.rowHermiteNormalForm = hnfWitnessFullRank :=
  isRowHermiteNormalForm_hnfWitnessFullRank.rowHermiteNormalForm_eq

/-- Left-multiplying `hnfWitnessFullRank` by a unimodular `3 × 3` matrix yields a non-echelon
`3 × 8` matrix whose canonical row-style Hermite normal form is `hnfWitnessFullRank`. -/
theorem rowHermiteNormalForm_scrambledFullRank :
    let U : GL (Fin 3) ℤ :=
      { val := Matrix.of fun i j ↦ match i.val, j.val with
          | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => -1 | 1, 1 => 1 | 1, 2 => 3 | 2, 2 => 1 | _, _ => 0
        inv := Matrix.of fun i j ↦ match i.val, j.val with
          | 0, 0 => 1 | 0, 1 => -2 | 0, 2 => 7 | 1, 1 => 1 | 1, 2 => -3 | 2, 2 => 1 | _, _ => 0
        val_inv := by decide, inv_val := by decide }
    (U.val * hnfWitnessFullRank).rowHermiteNormalForm = hnfWitnessFullRank := by
  intro U; rw [rowHermiteNormalForm_unit_mul, rowHermiteNormalForm_hnfWitnessFullRank]

/-- Concrete rank-deficient `2 × 3` integer matrix `[[2, -1, 3], [0, 0, 0]]` in row-style Hermite
normal form. -/
@[expose]
def hnfWitnessRankDeficient : Matrix (Fin 2) (Fin 3) ℤ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => 2 | 0, 1 => -1 | 0, 2 => 3 | _, _ => 0

/-- `Matrix.hnfWitnessRankDeficient` is in row-style Hermite normal form. -/
theorem isRowHermiteNormalForm_hnfWitnessRankDeficient :
    hnfWitnessRankDeficient.IsRowHNF := by decide

/-- `Matrix.hnfWitnessRankDeficient` is fixed by `Matrix.rowHermiteNormalForm`. -/
theorem rowHermiteNormalForm_hnfWitnessRankDeficient :
    hnfWitnessRankDeficient.rowHermiteNormalForm = hnfWitnessRankDeficient :=
  isRowHermiteNormalForm_hnfWitnessRankDeficient.rowHermiteNormalForm_eq

/-- The rank-deficient `2 × 3` integer matrix `[[4, -2, 6], [6, -3, 9]]` reduces under
`Matrix.rowHermiteNormalForm` to `hnfWitnessRankDeficient`. -/
theorem rowHermiteNormalForm_scrambledRankDeficient :
    let A : Matrix (Fin 2) (Fin 3) ℤ :=
      Matrix.of fun i j ↦ match i.val, j.val with
        | 0, 0 => 4 | 0, 1 => -2 | 0, 2 => 6 | 1, 0 => 6 | 1, 1 => -3 | 1, 2 => 9 | _, _ => 0
    A.rowHermiteNormalForm = hnfWitnessRankDeficient := by
  intro A
  let U : GL (Fin 2) ℤ :=
    { val := Matrix.of fun i j ↦ match i.val, j.val with
        | 0, 0 => -1 | 0, 1 => 1 | 1, 0 => -3 | 1, 1 => 2 | _, _ => 0
      inv := Matrix.of fun i j ↦ match i.val, j.val with
        | 0, 0 => 2 | 0, 1 => -1 | 1, 0 => 3 | 1, 1 => -1 | _, _ => 0
      val_inv := by decide, inv_val := by decide }
  have hmul : U.val * A = hnfWitnessRankDeficient := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  exact (rowHermiteNormalForm_eq_of_unit_mul hmul).trans
    rowHermiteNormalForm_hnfWitnessRankDeficient

/-- Sharpness witness for off-diagonal reduction: `[[2, 3], [0, 2]]` is in row-echelon form with
positive pivots, yet fails `Matrix.IsRowHNF` because `3 ≥ 2` above the second
pivot. -/
theorem not_isRowHermiteNormalForm_unreduced :
    ¬ (Matrix.of fun (i j : Fin 2) ↦ match i.val, j.val with
      | 0, 0 => (2 : ℤ) | 0, 1 => 3 | 1, 1 => 2 | _, _ => 0).IsRowHNF := by decide

end ConcreteWitnesses

end Matrix
