/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.LinearAlgebra.Matrix.Echelon.Basic
public import Mathlib.Data.ZMod.Defs

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.Field.ZMod
import TauCeti.LinearAlgebra.Matrix.Echelon.RowReduce

/-!
# Reduced Row-Echelon Matrices, Reversal Duality, and Grassmannian Bijections

Uniqueness, Grassmannian subspace bijections, row-column reversal duality, first-column $q$-Pascal
block decomposition, and finite-division-ring enumeration for leading and trailing reduced
row-echelon matrices over arbitrary division rings.

## Main declarations

- `PaperLib.Matrix.IsRowEchelon.lt_of_isLeadingEntry`,
  `PaperLib.Matrix.IsRowEchelon.existsUnique_strictMono_isLeadingEntry`,
  `PaperLib.Matrix.IsReducedRowEchelon.apply_eq_ite_of_isLeadingEntry`,
  `PaperLib.Matrix.IsReducedRowEchelon.sum_smul_apply_of_isLeadingEntry`,
  `PaperLib.Matrix.IsReducedRowEchelon.eq_sum_apply_smul_of_mem_span_range`,
  `PaperLib.Matrix.IsReducedRowEchelon.eq_zero_of_mem_span_range_of_apply_eq_zero`,
  `PaperLib.Matrix.IsReducedRowEchelon.exists_mem_span_range_leading_iff`,
  `PaperLib.Matrix.IsReducedRowEchelon.le_of_row_ne_zero`,
  `PaperLib.Matrix.IsReducedRowEchelon.linearIndependent`,
  `PaperLib.Matrix.IsReducedRowEchelon.finrank_span_range`,
  `PaperLib.Matrix.IsReducedRowEchelon.eq_of_span_range_eq`,
  `PaperLib.Submodule.existsUnique_isReducedRowEchelon_of_finrank_eq`,
  `PaperLib.Matrix.reducedRowEchelonEquivSubspace`: leading reduced row-echelon uniqueness and
  Grassmannian bijection over `[DivisionRing F]`.
- `PaperLib.Matrix.revRowCol`, `PaperLib.Matrix.revRowColEquiv`,
  `PaperLib.Matrix.IsTrailingEntry`, `PaperLib.Matrix.IsTrailingRowEchelon`,
  `PaperLib.Matrix.IsTrailingReducedRowEchelon`,
  `PaperLib.Matrix.IsTrailingReducedRowEchelon.eq_of_span_range_eq`,
  `PaperLib.Submodule.existsUnique_isTrailingReducedRowEchelon_of_finrank_eq`,
  `PaperLib.Matrix.trailingReducedRowEchelonEquivSubspace`: row-column reversal involution,
  trailing reduced row-echelon form, and trailing Grassmannian bijection.
- `PaperLib.Matrix.pivotBorder`, `PaperLib.Matrix.consCol`, `PaperLib.Matrix.consColEquiv`,
  `PaperLib.Matrix.trailingReducedRowEchelonSuccEquiv`,
  `PaperLib.Matrix.card_isTrailingReducedRowEchelon`,
  `PaperLib.Matrix.card_isReducedRowEchelon`,
  `PaperLib.Matrix.natCard_isTrailingReducedRowEchelon`,
  `PaperLib.Matrix.natCard_isReducedRowEchelon`: first-column block decomposition and
  finite-division-ring enumeration via `qBinom`.

## References

- Carl D. Meyer, *Matrix Analysis and Applied Linear Algebra*, SIAM, 2000.
- Richard P. Stanley, *Enumerative Combinatorics, Volume 1*, Cambridge University Press, 1997.
* Shalosh B. Ekhad, Doron Zeilberger, *Implementing and Experimenting with the Calabi-Wilf
  algorithm for random selection of a subspace over a finite field*, arXiv:2310.18153 (2023)
  (source licensed under CC BY 4.0).

## Tags

reduced row-echelon form, Grassmannian, Gaussian binomial coefficient, reversal duality
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Part 1: Leading Reduced Row-Echelon Uniqueness and Grassmannian Bijection -/

section LeadingGeneral

/-- Constructive decidability of `Matrix.IsRowEchelon` on `Fin k × Fin n` matrices. -/
instance instDecidableIsRowEchelon {k n : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin k) (Fin n) R) : Decidable A.IsRowEchelon :=
  have : ∀ i₁ i₂ : Fin k, Decidable
      (i₁ < i₂ → ∀ j₂ : Fin n, (∀ j₁ : Fin n, j₁ < j₂ → A i₁ j₁ = 0) → A i₂ j₂ = 0) := fun i₁ i₂ ↦
    have : DecidablePred fun j₂ : Fin n ↦
        (∀ j₁ : Fin n, j₁ < j₂ → A i₁ j₁ = 0) → A i₂ j₂ = 0 := fun _ ↦ inferInstance
    inferInstance
  have : DecidablePred fun i₁ : Fin k ↦ ∀ i₂ : Fin k,
      i₁ < i₂ → ∀ j₂ : Fin n, (∀ j₁ : Fin n, j₁ < j₂ → A i₁ j₁ = 0) → A i₂ j₂ = 0 :=
    fun _ ↦ inferInstance
  decidable_of_iff (∀ i₁ : Fin k, ∀ i₂ : Fin k,
    i₁ < i₂ → ∀ j₂ : Fin n, (∀ j₁ : Fin n, j₁ < j₂ → A i₁ j₁ = 0) → A i₂ j₂ = 0) Iff.rfl

/-- Constructive decidability of `Matrix.IsReducedRowEchelon` on `Fin k × Fin n` matrices. -/
instance instDecidableIsReducedRowEchelon {k n : ℕ} {R : Type*} [Zero R] [One R]
    [DecidableEq R] (A : Matrix (Fin k) (Fin n) R) : Decidable A.IsReducedRowEchelon :=
  have : DecidablePred fun i : Fin k ↦ ∀ c : Fin n, A.IsLeadingEntry i c → A i c = 1 :=
    fun _ ↦ inferInstance
  have : ∀ i₁ i₂ : Fin k, Decidable (∀ c : Fin n, i₁ < i₂ → A.IsLeadingEntry i₂ c → A i₁ c = 0) :=
    fun _ _ ↦ inferInstance
  have : DecidablePred fun i₁ : Fin k ↦
      ∀ i₂ : Fin k, ∀ c : Fin n, i₁ < i₂ → A.IsLeadingEntry i₂ c → A i₁ c = 0 :=
    fun _ ↦ inferInstance
  decidable_of_iff
    (A.IsRowEchelon ∧ (∀ i : Fin k, ∀ c : Fin n, A.IsLeadingEntry i c → A i c = 1) ∧
      (∀ i₁ : Fin k, ∀ i₂ : Fin k, ∀ c : Fin n, i₁ < i₂ → A.IsLeadingEntry i₂ c → A i₁ c = 0))
    ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun _ _ h ↦ h2 _ _ h, fun _ _ _ hlt h ↦ h3 _ _ _ hlt h⟩,
      fun h ↦ ⟨h.isRowEchelon, fun _ _ hc ↦ h.eq_one hc, fun _ _ _ hlt hc ↦ h.eq_zero hlt hc⟩⟩

/-- Leading column positions strictly increase with the row index in a row-echelon matrix. -/
theorem IsRowEchelon.lt_of_isLeadingEntry {m n R : Type*} [LT m] [LinearOrder n] [Zero R]
    {A : Matrix m n R} (hA : A.IsRowEchelon) {i₁ i₂ : m} {c₁ c₂ : n} (hlt : i₁ < i₂)
    (h₁ : A.IsLeadingEntry i₁ c₁) (h₂ : A.IsLeadingEntry i₂ c₂) : c₁ < c₂ :=
  not_le.mp fun hle ↦ h₂.2 (hA hlt fun j₁ hj₁ ↦ h₁.1 j₁ (hj₁.trans_le hle))

/-- Unique strictly increasing leading-column map for a `Fin k × Fin n` row-echelon matrix with no
zero rows. -/
theorem IsRowEchelon.existsUnique_strictMono_isLeadingEntry {k n : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin k) (Fin n) R} (hA : A.IsRowEchelon) (h0 : ∀ i, A i ≠ 0) :
    ∃! p : Fin k → Fin n, StrictMono p ∧ ∀ i, A.IsLeadingEntry i (p i) := by
  choose p hp using fun i ↦ row_ne_zero_iff_exists_isLeadingEntry.mp (h0 i)
  exact ⟨p, ⟨fun _ _ hlt ↦ IsRowEchelon.lt_of_isLeadingEntry hA hlt (hp _) (hp _), hp⟩,
    fun q hq ↦ funext fun i ↦ (hq.2 i).unique (hp i)⟩

/-- A `Fin k × Fin n` row-echelon matrix with no zero rows satisfies `k ≤ n`. -/
theorem IsRowEchelon.le_of_row_ne_zero {k n : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin k) (Fin n) R} (hA : A.IsRowEchelon) (h0 : ∀ i, A i ≠ 0) : k ≤ n := by
  obtain ⟨p, ⟨hp, -⟩, -⟩ := IsRowEchelon.existsUnique_strictMono_isLeadingEntry hA h0
  simpa using Fintype.card_le_of_injective p hp.injective

/-- A `Fin k × Fin n` reduced row-echelon matrix with no zero rows satisfies `k ≤ n`. -/
theorem IsReducedRowEchelon.le_of_row_ne_zero {k n : ℕ} {R : Type*} [Zero R] [One R]
    {A : Matrix (Fin k) (Fin n) R} (hA : A.IsReducedRowEchelon) (h0 : ∀ i, A i ≠ 0) : k ≤ n :=
  IsRowEchelon.le_of_row_ne_zero hA.isRowEchelon h0

/-- At the leading pivot columns `p s`, a reduced row-echelon matrix has Kronecker-delta entries
`A r (p s) = if r = s then 1 else 0`. -/
theorem IsReducedRowEchelon.apply_eq_ite_of_isLeadingEntry {m n R : Type*} [LinearOrder m] [LT n]
    [Zero R] [One R] {A : Matrix m n R} (hA : A.IsReducedRowEchelon) {p : m → n}
    (hp : ∀ i, A.IsLeadingEntry i (p i)) (r s : m) :
    A r (p s) = if r = s then 1 else 0 := by
  split_ifs with hrs; exacts [hrs ▸ hA.eq_one (hp r), hA.eq_zero_of_ne_of_isLeadingEntry hrs (hp s)]

end LeadingGeneral

section LeadingDivisionRing

variable {F : Type*} [DivisionRing F] {k n : ℕ}

/-- Evaluating a left `F`-linear combination `∑ r, u r • A r` of rows of a reduced row-echelon
matrix at the `s`-th leading pivot column `p s` recovers the coefficient `u s`. -/
theorem IsReducedRowEchelon.sum_smul_apply_of_isLeadingEntry {A : Matrix (Fin k) (Fin n) F}
    (hA : A.IsReducedRowEchelon) {p : Fin k → Fin n} (hp : ∀ i, A.IsLeadingEntry i (p i))
    (u : Fin k → F) (s : Fin k) : (∑ r : Fin k, u r • A r) (p s) = u s := by
  simp [Finset.sum_apply, IsReducedRowEchelon.apply_eq_ite_of_isLeadingEntry hA hp]

/-- Rows of a `Fin k × Fin n` reduced row-echelon matrix with no zero rows over a division ring are
left `F`-linearly independent. -/
theorem IsReducedRowEchelon.linearIndependent {A : Matrix (Fin k) (Fin n) F}
    (hA : A.IsReducedRowEchelon) (h0 : ∀ i, A i ≠ 0) : LinearIndependent F A := by
  obtain ⟨p, ⟨-, hp⟩, -⟩ :=
    IsRowEchelon.existsUnique_strictMono_isLeadingEntry hA.isRowEchelon h0
  exact Fintype.linearIndependent_iff.mpr fun u hu s ↦ by
    simpa [IsReducedRowEchelon.sum_smul_apply_of_isLeadingEntry hA hp u s] using congr_fun hu (p s)

/-- The left row space of a `Fin k × Fin n` reduced row-echelon matrix with no zero rows over a
division ring `F` has dimension `k`. -/
theorem IsReducedRowEchelon.finrank_span_range {A : Matrix (Fin k) (Fin n) F}
    (hA : A.IsReducedRowEchelon) (h0 : ∀ i, A i ≠ 0) :
    Module.finrank F (_root_.Submodule.span F (Set.range A)) = k := by
  rw [finrank_span_eq_card (IsReducedRowEchelon.linearIndependent hA h0), Fintype.card_fin]

/-- Every vector `w` in the left row space of a reduced row-echelon matrix `A` with leading pivot
map `p` expands canonically as `∑ r, w (p r) • A r`. -/
theorem IsReducedRowEchelon.eq_sum_apply_smul_of_mem_span_range {A : Matrix (Fin k) (Fin n) F}
    (hA : A.IsReducedRowEchelon) {p : Fin k → Fin n} (hp : ∀ i, A.IsLeadingEntry i (p i))
    {w : Fin n → F} (hw : w ∈ _root_.Submodule.span F (Set.range A)) :
    w = ∑ r : Fin k, w (p r) • A r := by
  obtain ⟨u, rfl⟩ := (_root_.Submodule.mem_span_range_iff_exists_fun F).mp hw
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [IsReducedRowEchelon.sum_smul_apply_of_isLeadingEntry hA hp u r]

/-- Any vector `w` in the left row space of a reduced row-echelon matrix `A` whose coordinates at
all leading pivot columns `p r` vanish is zero. -/
theorem IsReducedRowEchelon.eq_zero_of_mem_span_range_of_apply_eq_zero
    {A : Matrix (Fin k) (Fin n) F} (hA : A.IsReducedRowEchelon) {p : Fin k → Fin n}
    (hp : ∀ i, A.IsLeadingEntry i (p i)) {w : Fin n → F}
    (hw : w ∈ _root_.Submodule.span F (Set.range A)) (hz : ∀ r : Fin k, w (p r) = 0) : w = 0 := by
  rw [IsReducedRowEchelon.eq_sum_apply_smul_of_mem_span_range hA hp hw]
  simp [hz]

/-- A column `c` is the leading nonzero position of some vector in `Submodule.span F (Set.range A)`
if and only if `c` lies in the range of the leading pivot map `p`. -/
theorem IsReducedRowEchelon.exists_mem_span_range_leading_iff {A : Matrix (Fin k) (Fin n) F}
    (hA : A.IsReducedRowEchelon) {p : Fin k → Fin n} (hp : ∀ i, A.IsLeadingEntry i (p i))
    (c : Fin n) :
    (∃ w ∈ _root_.Submodule.span F (Set.range A), (∀ j < c, w j = 0) ∧ w c ≠ 0) ↔
      c ∈ Set.range p := by
  refine ⟨fun ⟨w, hw, hlt, hne⟩ ↦ ?_, fun ⟨i, hc⟩ ↦
    hc ▸ ⟨A i, _root_.Submodule.subset_span (Set.mem_range_self i), (hp i).1, (hp i).2⟩⟩
  by_contra hc; apply hne
  rw [IsReducedRowEchelon.eq_sum_apply_smul_of_mem_span_range hA hp hw, Finset.sum_apply]
  refine Finset.sum_eq_zero fun r _ ↦ (show p r ≠ c from fun h ↦ hc ⟨r, h⟩).lt_or_gt.elim
    (fun hr ↦ by simp [hlt (p r) hr]) fun hr ↦ by simp [(hp r).1 c hr]

/-- **Uniqueness of Reduced Row-Echelon Form**: two `Fin k × Fin n` reduced row-echelon matrices
over a division ring `F` with no zero rows and the same left row space are equal. -/
theorem IsReducedRowEchelon.eq_of_span_range_eq {A B : Matrix (Fin k) (Fin n) F}
    (hA : A.IsReducedRowEchelon) (hB : B.IsReducedRowEchelon)
    (hA0 : ∀ i, A i ≠ 0) (hB0 : ∀ i, B i ≠ 0)
    (hspan : _root_.Submodule.span F (Set.range A) = _root_.Submodule.span F (Set.range B)) :
    A = B := by
  obtain ⟨p, ⟨hp_mono, hp⟩, -⟩ :=
    IsRowEchelon.existsUnique_strictMono_isLeadingEntry hA.isRowEchelon hA0
  obtain ⟨q, ⟨hq_mono, hq⟩, -⟩ :=
    IsRowEchelon.existsUnique_strictMono_isLeadingEntry hB.isRowEchelon hB0
  have hrange : Set.range p = Set.range q := Set.ext fun c ↦ by
    rw [← IsReducedRowEchelon.exists_mem_span_range_leading_iff hA hp, hspan,
      IsReducedRowEchelon.exists_mem_span_range_leading_iff hB hq]
  obtain rfl : p = q := (StrictMono.range_inj_of_wellFoundedLT hp_mono hq_mono).mp hrange
  ext i j
  have hdiff : A i - B i = 0 :=
    IsReducedRowEchelon.eq_zero_of_mem_span_range_of_apply_eq_zero hA hp
      (sub_mem (_root_.Submodule.subset_span (Set.mem_range_self i))
        (hspan.symm ▸ _root_.Submodule.subset_span (Set.mem_range_self i)))
      fun r ↦ by
        simp [IsReducedRowEchelon.apply_eq_ite_of_isLeadingEntry hA hp,
          IsReducedRowEchelon.apply_eq_ite_of_isLeadingEntry hB hq]
  simpa [sub_eq_zero] using congr_fun hdiff j

end LeadingDivisionRing

/-! ### Part 2: Trailing Reduced Row-Echelon Form and Reversal Involution -/

section RevRowCol

variable {k n : ℕ} {R : Type*}

/-- Simultaneous reversal of row and column indices of a `Fin k × Fin n` matrix via `Fin.rev`. -/
@[expose] def revRowCol (A : Matrix (Fin k) (Fin n) R) : Matrix (Fin k) (Fin n) R :=
  A.submatrix Fin.rev Fin.rev

theorem revRowCol_def (A : Matrix (Fin k) (Fin n) R) :
    revRowCol A = A.submatrix Fin.rev Fin.rev := rfl

@[simp, grind =] theorem revRowCol_apply (A : Matrix (Fin k) (Fin n) R) (i : Fin k) (j : Fin n) :
    revRowCol A i j = A i.rev j.rev := rfl

@[simp] theorem revRowCol_revRowCol (A : Matrix (Fin k) (Fin n) R) :
    revRowCol (revRowCol A) = A := by
  ext i j; simp

/-- Row-and-column reversal on `Matrix (Fin k) (Fin n) R` is injective. -/
theorem revRowCol_injective : Function.Injective (@revRowCol k n R) :=
  Function.Involutive.injective revRowCol_revRowCol

/-- Row-and-column reversal bundled as a self-inverse equivalence on `Matrix (Fin k) (Fin n) R`. -/
def revRowColEquiv (k n : ℕ) (R : Type*) : Matrix (Fin k) (Fin n) R ≃ Matrix (Fin k) (Fin n) R :=
  ⟨revRowCol, revRowCol, revRowCol_revRowCol, revRowCol_revRowCol⟩

@[simp] theorem revRowColEquiv_apply (k n : ℕ) (R : Type*) (A : Matrix (Fin k) (Fin n) R) :
    revRowColEquiv k n R A = revRowCol A := by rfl

@[simp] theorem revRowColEquiv_symm (k n : ℕ) (R : Type*) :
    (revRowColEquiv k n R).symm = revRowColEquiv k n R := by rfl

@[simp] theorem revRowCol_row_eq_zero_iff [Zero R] (A : Matrix (Fin k) (Fin n) R) (i : Fin k) :
    revRowCol A i = 0 ↔ A i.rev = 0 :=
  ⟨fun h ↦ funext fun j ↦ by simpa using congr_fun h j.rev,
    fun h ↦ funext fun j ↦ by simpa using congr_fun h j.rev⟩

/-- Reversing rows and columns preserves the property that every row is nonzero. -/
theorem forall_revRowCol_row_ne_zero_iff [Zero R] (A : Matrix (Fin k) (Fin n) R) :
    (∀ i, revRowCol A i ≠ 0) ↔ ∀ i, A i ≠ 0 := by
  simp only [ne_eq, revRowCol_row_eq_zero_iff]
  exact ⟨fun h i ↦ by simpa using h i.rev, fun h i ↦ h i.rev⟩

end RevRowCol

section TrailingDefs

variable {m n R : Type*}

/-- `c` is the trailing (rightmost nonzero) position of row `i` of `A`. -/
def IsTrailingEntry [LT n] [Zero R] (A : Matrix m n R) (i : m) (c : n) : Prop :=
  (∀ j, c < j → A i j = 0) ∧ A i c ≠ 0

theorem isTrailingEntry_def [LT n] [Zero R] (A : Matrix m n R) (i : m) (c : n) :
    IsTrailingEntry A i c = ((∀ j, c < j → A i j = 0) ∧ A i c ≠ 0) := by rfl

@[grind =] theorem isTrailingEntry_iff [LT n] [Zero R] {A : Matrix m n R} {i : m} {c : n} :
    IsTrailingEntry A i c ↔ (∀ j, c < j → A i j = 0) ∧ A i c ≠ 0 := Iff.rfl

/-- A row admitting a trailing entry is nonzero. -/
theorem IsTrailingEntry.row_ne_zero [LT n] [Zero R] {A : Matrix m n R} {i : m} {c : n}
    (hc : IsTrailingEntry A i c) : A i ≠ 0 := fun h0 ↦ hc.2 (congr_fun h0 c)

/-- On `Fin n` columns (or any column type with well-founded `>`), row `i` is nonzero iff it admits
a trailing entry. -/
theorem row_ne_zero_iff_exists_isTrailingEntry [LT n] [WellFoundedGT n] [Zero R]
    {A : Matrix m n R} {i : m} : A i ≠ 0 ↔ ∃ c, IsTrailingEntry A i c := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ hc.row_ne_zero⟩
  obtain ⟨c, hc, hmax⟩ := wellFounded_gt.has_min {j | A i j ≠ 0} (Function.ne_iff.mp h)
  exact ⟨c, fun j hj ↦ Classical.not_not.mp fun hne ↦ hmax j hne hj, hc⟩

/-- When column indices are linearly ordered, each row has at most one trailing entry. -/
theorem IsTrailingEntry.unique [LinearOrder n] [Zero R] {A : Matrix m n R} {i : m} {c₁ c₂ : n}
    (h₁ : IsTrailingEntry A i c₁) (h₂ : IsTrailingEntry A i c₂) : c₁ = c₂ :=
  le_antisymm (not_lt.mp fun hlt ↦ h₁.2 (h₂.1 c₁ hlt)) (not_lt.mp fun hlt ↦ h₂.2 (h₁.1 c₂ hlt))

/-- Constructive decidability of `PaperLib.Matrix.IsTrailingEntry` over finite column index types.
-/
instance instDecidableIsTrailingEntry [Fintype n] [LT n] [DecidableLT n] [Zero R]
    [DecidableEq R] (A : Matrix m n R) (i : m) (c : n) : Decidable (IsTrailingEntry A i c) :=
  decidable_of_iff ((∀ j, c < j → A i j = 0) ∧ A i c ≠ 0) isTrailingEntry_iff.symm

/-- `A` is in trailing (right-pivoted) row-echelon form. -/
def IsTrailingRowEchelon [LT m] [LT n] [Zero R] (A : Matrix m n R) : Prop :=
  ∀ ⦃i₁ i₂⦄, i₁ < i₂ → ∀ ⦃j₁⦄, (∀ j₂, j₁ < j₂ → A i₂ j₂ = 0) → A i₁ j₁ = 0

theorem isTrailingRowEchelon_def [LT m] [LT n] [Zero R] (A : Matrix m n R) :
    IsTrailingRowEchelon A =
      (∀ ⦃i₁ i₂⦄, i₁ < i₂ → ∀ ⦃j₁⦄, (∀ j₂, j₁ < j₂ → A i₂ j₂ = 0) → A i₁ j₁ = 0) := by rfl

/-- `A` is in trailing reduced row-echelon form: trailing row-echelon, trailing entries equal to
`1`, and entries strictly below a trailing entry equal to `0`. -/
structure IsTrailingReducedRowEchelon [LT m] [LT n] [Zero R] [One R] (A : Matrix m n R) :
    Prop where
  /-- `A` is in trailing row-echelon form. -/
  isTrailingRowEchelon : IsTrailingRowEchelon A
  /-- Every trailing entry of `A` equals `1`. -/
  eq_one : ∀ ⦃i : m⦄ ⦃c : n⦄, IsTrailingEntry A i c → A i c = 1
  /-- Every entry strictly below a trailing entry vanishes. -/
  eq_zero : ∀ ⦃i₁ i₂ : m⦄ ⦃c : n⦄, i₁ < i₂ → IsTrailingEntry A i₁ c → A i₂ c = 0

/-- Every entry in a trailing pivot column vanishes except the trailing pivot itself. -/
theorem IsTrailingReducedRowEchelon.eq_zero_of_ne_of_isTrailingEntry [LinearOrder m] [LT n]
    [Zero R] [One R] {A : Matrix m n R} (hA : IsTrailingReducedRowEchelon A) {i₁ i₂ : m} {c : n}
    (hne : i₁ ≠ i₂) (htrail : IsTrailingEntry A i₂ c) : A i₁ c = 0 :=
  hne.lt_or_gt.elim (fun hlt ↦ hA.isTrailingRowEchelon hlt htrail.1)
    fun hlt ↦ hA.eq_zero hlt htrail

/-- Trailing column positions strictly increase with the row index in a trailing row-echelon matrix.
-/
theorem IsTrailingRowEchelon.lt_of_isTrailingEntry [LT m] [LinearOrder n] [Zero R]
    {A : Matrix m n R} (hA : IsTrailingRowEchelon A) {i₁ i₂ : m} {c₁ c₂ : n} (hlt : i₁ < i₂)
    (h₁ : IsTrailingEntry A i₁ c₁) (h₂ : IsTrailingEntry A i₂ c₂) : c₁ < c₂ := by
  by_contra! hle
  exact h₁.2 (hA hlt fun j₂ hj₂ ↦ h₂.1 j₂ (hle.trans_lt hj₂))

end TrailingDefs

section TrailingFin

variable {k n : ℕ} {R : Type*} [Zero R]

@[simp] theorem isLeadingEntry_revRowCol_iff {A : Matrix (Fin k) (Fin n) R} {i : Fin k}
    {c : Fin n} : (revRowCol A).IsLeadingEntry i c ↔ IsTrailingEntry A i.rev c.rev := by
  simp only [IsLeadingEntry, revRowCol_apply, isTrailingEntry_iff, and_congr_left_iff]
  exact fun _ ↦ ⟨fun h j hj ↦ by simpa using h j.rev (Fin.rev_lt_iff.mpr hj),
    fun h j hj ↦ h j.rev (Fin.rev_lt_rev.mpr hj)⟩

/-- `c` is a trailing entry of `(A, i)` iff `c.rev` is a leading entry of `(revRowCol A, i.rev)`. -/
theorem isTrailingEntry_iff_isLeadingEntry_revRowCol {A : Matrix (Fin k) (Fin n) R} {i : Fin k}
    {c : Fin n} : IsTrailingEntry A i c ↔ (revRowCol A).IsLeadingEntry i.rev c.rev := by
  rw [isLeadingEntry_revRowCol_iff, Fin.rev_rev, Fin.rev_rev]

/-- `A` is in trailing row-echelon form iff `revRowCol A` is in leading row-echelon form. -/
theorem isTrailingRowEchelon_iff_isRowEchelon_revRowCol {A : Matrix (Fin k) (Fin n) R} :
    IsTrailingRowEchelon A ↔ (revRowCol A).IsRowEchelon := by
  refine ⟨fun hA i₁ i₂ hlt j₂ hz ↦ hA (Fin.rev_lt_rev.mpr hlt) fun j₁ hj₁ ↦
    by simpa using hz j₁.rev (Fin.rev_lt_iff.mpr hj₁), fun hA i₁ i₂ hlt j₁ hz ↦ ?_⟩
  have h := hA (i₁ := i₂.rev) (i₂ := i₁.rev) (Fin.rev_lt_rev.mpr hlt) (j₂ := j₁.rev) fun j₂ hj₂ ↦
    by simpa using hz j₂.rev (by simpa using Fin.rev_lt_rev.mpr hj₂)
  simpa using h

/-- `A` is in trailing reduced row-echelon form iff `revRowCol A` is in leading reduced row-echelon
form. -/
theorem isTrailingReducedRowEchelon_iff_isReducedRowEchelon_revRowCol [One R]
    {A : Matrix (Fin k) (Fin n) R} :
    IsTrailingReducedRowEchelon A ↔ (revRowCol A).IsReducedRowEchelon := by
  refine ⟨fun hA ↦ ⟨isTrailingRowEchelon_iff_isRowEchelon_revRowCol.mp hA.isTrailingRowEchelon,
    fun i c hc ↦ hA.eq_one (isLeadingEntry_revRowCol_iff.mp hc),
    fun i₁ i₂ c hlt hc ↦ hA.eq_zero (Fin.rev_lt_rev.mpr hlt)
      (isLeadingEntry_revRowCol_iff.mp hc)⟩, fun hA ↦ ?_⟩
  refine ⟨isTrailingRowEchelon_iff_isRowEchelon_revRowCol.mpr hA.isRowEchelon,
    fun i c hc ↦ ?_, fun i₁ i₂ c hlt hc ↦ ?_⟩
  · simpa using hA.eq_one (isTrailingEntry_iff_isLeadingEntry_revRowCol.mp hc)
  · simpa using hA.eq_zero (i₁ := i₂.rev) (Fin.rev_lt_rev.mpr hlt)
      (isTrailingEntry_iff_isLeadingEntry_revRowCol.mp hc)

/-- Unique strictly increasing trailing-column map for a `Fin k × Fin n` trailing row-echelon
matrix with no zero rows. -/
theorem IsTrailingRowEchelon.existsUnique_strictMono_isTrailingEntry
    {A : Matrix (Fin k) (Fin n) R} (hA : IsTrailingRowEchelon A) (h0 : ∀ i, A i ≠ 0) :
    ∃! p : Fin k → Fin n, StrictMono p ∧ ∀ i, IsTrailingEntry A i (p i) := by
  choose p hp using fun i ↦ row_ne_zero_iff_exists_isTrailingEntry.mp (h0 i)
  exact ⟨p, ⟨fun _ _ hlt ↦ hA.lt_of_isTrailingEntry hlt (hp _) (hp _), hp⟩,
    fun q hq ↦ funext fun i ↦ (hq.2 i).unique (hp i)⟩

/-- A `Fin k × Fin n` trailing row-echelon matrix with no zero rows satisfies `k ≤ n`. -/
theorem IsTrailingRowEchelon.le_of_row_ne_zero {A : Matrix (Fin k) (Fin n) R}
    (hA : IsTrailingRowEchelon A) (h0 : ∀ i, A i ≠ 0) : k ≤ n := by
  obtain ⟨p, ⟨hp, -⟩, -⟩ := hA.existsUnique_strictMono_isTrailingEntry h0
  simpa using Fintype.card_le_of_injective p hp.injective

/-- A `Fin k × Fin n` trailing reduced row-echelon matrix with no zero rows satisfies `k ≤ n`. -/
theorem IsTrailingReducedRowEchelon.le_of_row_ne_zero [One R] {A : Matrix (Fin k) (Fin n) R}
    (hA : IsTrailingReducedRowEchelon A) (h0 : ∀ i, A i ≠ 0) : k ≤ n :=
  hA.isTrailingRowEchelon.le_of_row_ne_zero h0

/-- Constructive decidability of `PaperLib.Matrix.IsTrailingRowEchelon` on `Fin k × Fin n` matrices.
-/
instance instDecidableIsTrailingRowEchelon [DecidableEq R]
    (A : Matrix (Fin k) (Fin n) R) : Decidable (IsTrailingRowEchelon A) :=
  decidable_of_iff _ isTrailingRowEchelon_iff_isRowEchelon_revRowCol.symm

/-- Constructive decidability of `PaperLib.Matrix.IsTrailingReducedRowEchelon` on `Fin k × Fin n`
matrices. -/
instance instDecidableIsTrailingReducedRowEchelon [One R] [DecidableEq R]
    (A : Matrix (Fin k) (Fin n) R) : Decidable (IsTrailingReducedRowEchelon A) :=
  decidable_of_iff _ isTrailingReducedRowEchelon_iff_isReducedRowEchelon_revRowCol.symm

end TrailingFin

section TrailingDivisionRing

variable {F : Type*} [DivisionRing F] {k n : ℕ}

private lemma span_range_revRowCol_eq_map (B : Matrix (Fin k) (Fin n) F) :
    _root_.Submodule.span F (Set.range (revRowCol B)) =
      (_root_.Submodule.span F (Set.range B)).map
        (LinearEquiv.funCongrLeft F F Fin.revPerm).toLinearMap := by
  rw [_root_.Submodule.map_span]; congr 1; ext v
  simp only [Set.mem_image, LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_apply]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨B i.rev, ⟨i.rev, rfl⟩, hi ▸ funext fun j ↦ by simp⟩, ?_⟩
  rintro ⟨_, ⟨i, rfl⟩, rfl⟩
  exact ⟨i.rev, funext fun j ↦ by simp⟩

/-- Rows of a `Fin k × Fin n` trailing reduced row-echelon matrix with no zero rows over a division
ring `F` are left `F`-linearly independent. -/
theorem IsTrailingReducedRowEchelon.linearIndependent {B : Matrix (Fin k) (Fin n) F}
    (hB : IsTrailingReducedRowEchelon B) (h0 : ∀ i, B i ≠ 0) : LinearIndependent F B := by
  have hrev := IsReducedRowEchelon.linearIndependent
    (isTrailingReducedRowEchelon_iff_isReducedRowEchelon_revRowCol.mp hB)
    ((forall_revRowCol_row_ne_zero_iff B).mpr h0)
  let e : (Fin n → F) ≃ₗ[F] (Fin n → F) := LinearEquiv.funCongrLeft F F Fin.revPerm
  have hcomp : B = e ∘ revRowCol B ∘ Fin.rev := funext fun i ↦ funext fun j ↦ by
    change B i j = e (revRowCol B i.rev) j; simp [e]
  rw [hcomp]
  exact (hrev.comp Fin.rev Fin.rev_injective).map' e.toLinearMap e.ker

/-- The left row space of a `Fin k × Fin n` trailing reduced row-echelon matrix with no zero rows
over a division ring `F` has dimension `k`. -/
theorem IsTrailingReducedRowEchelon.finrank_span_range {B : Matrix (Fin k) (Fin n) F}
    (hB : IsTrailingReducedRowEchelon B) (h0 : ∀ i, B i ≠ 0) :
    Module.finrank F (_root_.Submodule.span F (Set.range B)) = k := by
  rw [finrank_span_eq_card (hB.linearIndependent h0), Fintype.card_fin]

/-- **Uniqueness of Trailing Reduced Row-Echelon Form**: two `Fin k × Fin n` trailing reduced
row-echelon matrices over a division ring `F` with no zero rows and equal left row spaces coincide.
-/
theorem IsTrailingReducedRowEchelon.eq_of_span_range_eq {B C : Matrix (Fin k) (Fin n) F}
    (hB : IsTrailingReducedRowEchelon B) (hC : IsTrailingReducedRowEchelon C)
    (hB0 : ∀ i, B i ≠ 0) (hC0 : ∀ i, C i ≠ 0)
    (hspan : _root_.Submodule.span F (Set.range B) = _root_.Submodule.span F (Set.range C)) :
    B = C := by
  apply revRowCol_injective
  refine IsReducedRowEchelon.eq_of_span_range_eq
    (isTrailingReducedRowEchelon_iff_isReducedRowEchelon_revRowCol.mp hB)
    (isTrailingReducedRowEchelon_iff_isReducedRowEchelon_revRowCol.mp hC)
    ((forall_revRowCol_row_ne_zero_iff B).mpr hB0)
    ((forall_revRowCol_row_ne_zero_iff C).mpr hC0) ?_
  rw [span_range_revRowCol_eq_map, span_range_revRowCol_eq_map, hspan]

end TrailingDivisionRing
end PaperLib.Matrix

/-! ### Subspace Existence-Uniqueness and Grassmannian Bijections -/

namespace PaperLib.Submodule
section DivisionRing
variable {F : Type*} [DivisionRing F] {k n : ℕ}

/-- Every `k`-dimensional left subspace `W ≤ (Fin n → F)` over a division ring `F` is spanned by
the rows of a unique `Fin k × Fin n` reduced row-echelon matrix with no zero rows. -/
theorem existsUnique_isReducedRowEchelon_of_finrank_eq {W : _root_.Submodule F (Fin n → F)}
    (hW : Module.finrank F W = k) :
    ∃! A : _root_.Matrix (Fin k) (Fin n) F,
      (A.IsReducedRowEchelon ∧ ∀ i, A i ≠ 0) ∧ _root_.Submodule.span F (Set.range A) = W := by
  classical
  let b : Module.Basis (Fin k) F W := Module.finBasisOfFinrankEq F W hW
  let L : List (Fin n → F) := List.ofFn fun i : Fin k ↦ (b i : Fin n → F)
  have hLspan : _root_.Submodule.span F {v | v ∈ L} = W := by
    rw [show {v | v ∈ L} = Set.range (W.subtype ∘ b) from Set.ext fun v ↦ List.mem_ofFn' _ v,
      Set.range_comp, ← _root_.Submodule.map_span, b.span_eq, _root_.Submodule.map_top,
      _root_.Submodule.range_subtype]
  have hex : ∃ (m : ℕ) (M : _root_.Matrix (Fin m) (Fin n) F),
      M.IsReducedRowEchelon ∧ (∀ i, M i ≠ 0) ∧ _root_.Submodule.span F (Set.range M) = W := by
    refine ⟨(TauCeti.rowReduce L).length, TauCeti.rowReduceMatrix L,
      TauCeti.isReducedRowEchelon_rowReduceMatrix L,
      fun i ↦ (TauCeti.isLeadingEntry_rowReduceMatrix L i).row_ne_zero, ?_⟩
    have hr := TauCeti.range_row_rowReduceMatrix L
    rw [_root_.Matrix.row_def] at hr; rw [hr, TauCeti.span_rowReduce, hLspan]
  obtain ⟨m, M, hM1, hM0, hMspan⟩ := hex
  obtain rfl : m = k :=
    (PaperLib.Matrix.IsReducedRowEchelon.finrank_span_range hM1 hM0).symm.trans (hMspan.symm ▸ hW)
  exact ⟨M, ⟨⟨hM1, hM0⟩, hMspan⟩, fun B ⟨⟨hB1, hB0⟩, hBspan⟩ ↦
    PaperLib.Matrix.IsReducedRowEchelon.eq_of_span_range_eq hB1 hM1 hB0 hM0
      (hBspan.trans hMspan.symm)⟩

/-- Every `k`-dimensional left subspace `W ≤ (Fin n → F)` over a division ring `F` is spanned by
the rows of a unique `Fin k × Fin n` trailing reduced row-echelon matrix with no zero rows. -/
theorem existsUnique_isTrailingReducedRowEchelon_of_finrank_eq
    {W : _root_.Submodule F (Fin n → F)} (hW : Module.finrank F W = k) :
    ∃! B : _root_.Matrix (Fin k) (Fin n) F,
      (PaperLib.Matrix.IsTrailingReducedRowEchelon B ∧ ∀ i, B i ≠ 0) ∧
        _root_.Submodule.span F (Set.range B) = W := by
  let e : (Fin n → F) ≃ₗ[F] (Fin n → F) := LinearEquiv.funCongrLeft F F Fin.revPerm
  obtain ⟨A, ⟨⟨hA1, hA0⟩, hAspan⟩, -⟩ :=
    existsUnique_isReducedRowEchelon_of_finrank_eq ((e.finrank_map_eq W).trans hW)
  have hB1 : PaperLib.Matrix.IsTrailingReducedRowEchelon (PaperLib.Matrix.revRowCol A) := by
    rwa [PaperLib.Matrix.isTrailingReducedRowEchelon_iff_isReducedRowEchelon_revRowCol,
      PaperLib.Matrix.revRowCol_revRowCol]
  have hB0 : ∀ i, PaperLib.Matrix.revRowCol A i ≠ 0 :=
    (PaperLib.Matrix.forall_revRowCol_row_ne_zero_iff A).mpr hA0
  have hBspan : _root_.Submodule.span F (Set.range (PaperLib.Matrix.revRowCol A)) = W := by
    apply _root_.Submodule.map_injective_of_injective e.injective
    rw [← PaperLib.Matrix.span_range_revRowCol_eq_map, PaperLib.Matrix.revRowCol_revRowCol, hAspan]
  exact ⟨PaperLib.Matrix.revRowCol A, ⟨⟨hB1, hB0⟩, hBspan⟩, fun C ⟨⟨hC1, hC0⟩, hCspan⟩ ↦
    hC1.eq_of_span_range_eq hB1 hC0 hB0 (hCspan.trans hBspan.symm)⟩

end DivisionRing
end PaperLib.Submodule

namespace PaperLib.Matrix

open _root_.Matrix

section GrassmannianEquiv
variable (F : Type*) [DivisionRing F] (k n : ℕ)

/-- Canonical bijection between `Fin k × Fin n` leading reduced row-echelon matrices over `F` with
no zero rows and `k`-dimensional left subspaces of `Fin n → F`. -/
noncomputable def reducedRowEchelonEquivSubspace :
    {A : Matrix (Fin k) (Fin n) F // A.IsReducedRowEchelon ∧ ∀ i, A i ≠ 0} ≃
      {W : _root_.Submodule F (Fin n → F) // Module.finrank F W = k} where
  toFun A :=
    ⟨_root_.Submodule.span F (Set.range A.val),
      IsReducedRowEchelon.finrank_span_range A.property.1 A.property.2⟩
  invFun W :=
    ⟨(PaperLib.Submodule.existsUnique_isReducedRowEchelon_of_finrank_eq W.property).exists.choose,
      (PaperLib.Submodule.existsUnique_isReducedRowEchelon_of_finrank_eq
          W.property).exists.choose_spec.1⟩
  left_inv A := by
    have hs := (PaperLib.Submodule.existsUnique_isReducedRowEchelon_of_finrank_eq
      (IsReducedRowEchelon.finrank_span_range A.property.1 A.property.2)).exists.choose_spec
    exact Subtype.ext (IsReducedRowEchelon.eq_of_span_range_eq hs.1.1 A.property.1 hs.1.2
        A.property.2 hs.2)
  right_inv W := Subtype.ext
    (PaperLib.Submodule.existsUnique_isReducedRowEchelon_of_finrank_eq
        W.property).exists.choose_spec.2

@[simp] theorem reducedRowEchelonEquivSubspace_apply
    (A : {A : Matrix (Fin k) (Fin n) F // A.IsReducedRowEchelon ∧ ∀ i, A i ≠ 0}) :
    reducedRowEchelonEquivSubspace F k n A =
      ⟨_root_.Submodule.span F (Set.range A.val),
        IsReducedRowEchelon.finrank_span_range A.property.1 A.property.2⟩ := by rfl

@[simp] theorem span_range_reducedRowEchelonEquivSubspace_symm_apply
    (W : {W : _root_.Submodule F (Fin n → F) // Module.finrank F W = k}) :
    _root_.Submodule.span F (Set.range ((reducedRowEchelonEquivSubspace F k n).symm W).val) =
        W.val :=
  congr_arg Subtype.val ((reducedRowEchelonEquivSubspace F k n).apply_symm_apply W)

/-- Canonical bijection between `Fin k × Fin n` trailing reduced row-echelon matrices over `F` with
no zero rows and `k`-dimensional left subspaces of `Fin n → F`. -/
noncomputable def trailingReducedRowEchelonEquivSubspace :
    {B : Matrix (Fin k) (Fin n) F // IsTrailingReducedRowEchelon B ∧ ∀ i, B i ≠ 0} ≃
      {W : _root_.Submodule F (Fin n → F) // Module.finrank F W = k} where
  toFun B := ⟨_root_.Submodule.span F
      (Set.range B.val), B.property.1.finrank_span_range B.property.2⟩
  invFun W :=
    ⟨(PaperLib.Submodule.existsUnique_isTrailingReducedRowEchelon_of_finrank_eq
        W.property).exists.choose,
      (PaperLib.Submodule.existsUnique_isTrailingReducedRowEchelon_of_finrank_eq
        W.property).exists.choose_spec.1⟩
  left_inv B := by
    have hs := (PaperLib.Submodule.existsUnique_isTrailingReducedRowEchelon_of_finrank_eq
      (B.property.1.finrank_span_range B.property.2)).exists.choose_spec
    exact Subtype.ext (hs.1.1.eq_of_span_range_eq B.property.1 hs.1.2 B.property.2 hs.2)
  right_inv W := Subtype.ext
    (PaperLib.Submodule.existsUnique_isTrailingReducedRowEchelon_of_finrank_eq
      W.property).exists.choose_spec.2

@[simp] theorem trailingReducedRowEchelonEquivSubspace_apply
    (B : {B : Matrix (Fin k) (Fin n) F // IsTrailingReducedRowEchelon B ∧ ∀ i, B i ≠ 0}) :
    trailingReducedRowEchelonEquivSubspace F k n B =
      ⟨_root_.Submodule.span F
          (Set.range B.val), B.property.1.finrank_span_range B.property.2⟩ := by rfl

@[simp] theorem span_range_trailingReducedRowEchelonEquivSubspace_symm_apply
    (W : {W : _root_.Submodule F (Fin n → F) // Module.finrank F W = k}) :
    _root_.Submodule.span F
      (Set.range ((trailingReducedRowEchelonEquivSubspace F k n).symm W).val) = W.val :=
  congr_arg Subtype.val ((trailingReducedRowEchelonEquivSubspace F k n).apply_symm_apply W)

end GrassmannianEquiv

section GrassmannianEquivIff

variable {F : Type*} [DivisionRing F] {k n : ℕ}

/-- Characterization of `(PaperLib.Matrix.reducedRowEchelonEquivSubspace F k n).symm W = A`. -/
theorem reducedRowEchelonEquivSubspace_symm_apply_eq_iff
    (W : {W : _root_.Submodule F (Fin n → F) // Module.finrank F W = k})
    (A : {A : Matrix (Fin k) (Fin n) F // A.IsReducedRowEchelon ∧ ∀ i, A i ≠ 0}) :
    (reducedRowEchelonEquivSubspace F k n).symm W = A ↔
      _root_.Submodule.span F (Set.range A.val) = W.val := by
  rw [Equiv.symm_apply_eq, Subtype.ext_iff, reducedRowEchelonEquivSubspace_apply, eq_comm]

/-- Characterization of `(PaperLib.Matrix.trailingReducedRowEchelonEquivSubspace F k n).symm W = B`.
-/
theorem trailingReducedRowEchelonEquivSubspace_symm_apply_eq_iff
    (W : {W : _root_.Submodule F (Fin n → F) // Module.finrank F W = k})
    (B : {B : Matrix (Fin k) (Fin n) F // IsTrailingReducedRowEchelon B ∧ ∀ i, B i ≠ 0}) :
    (trailingReducedRowEchelonEquivSubspace F k n).symm W = B ↔
      _root_.Submodule.span F (Set.range B.val) = W.val := by
  rw [Equiv.symm_apply_eq, Subtype.ext_iff, trailingReducedRowEchelonEquivSubspace_apply, eq_comm]

end GrassmannianEquivIff

/-! ### Part 3: First-Column Block Decomposition and Finite Enumeration -/

section ConsCol

variable {k n : ℕ} {R : Type*}

/-- Prepend a column vector `v : Fin k → R` as column `0` of `M : Matrix (Fin k) (Fin n) R`. -/
@[expose] def consCol (v : Fin k → R) (M : Matrix (Fin k) (Fin n) R) :
    Matrix (Fin k) (Fin (n + 1)) R :=
  _root_.Matrix.of fun i j ↦ Fin.cases (v i) (M i) j

theorem consCol_def (v : Fin k → R) (M : Matrix (Fin k) (Fin n) R) :
    consCol v M = _root_.Matrix.of fun i j ↦ Fin.cases (v i) (M i) j := rfl

@[simp, grind =] theorem consCol_zero (v : Fin k → R) (M : Matrix (Fin k) (Fin n) R) (i : Fin k) :
    consCol v M i 0 = v i := rfl

@[simp, grind =] theorem consCol_succ (v : Fin k → R) (M : Matrix (Fin k) (Fin n) R) (i : Fin k)
    (j : Fin n) : consCol v M i j.succ = M i j := rfl

@[simp] theorem submatrix_id_succ_consCol (v : Fin k → R) (M : Matrix (Fin k) (Fin n) R) :
    (consCol v M).submatrix id Fin.succ = M := by ext i j; simp

/-- Every `Fin k × Fin (n + 1)` matrix decomposes as `consCol` of column `0` and its `Fin.succ`
column submatrix. -/
theorem consCol_eq_self (B : Matrix (Fin k) (Fin (n + 1)) R) :
    consCol (fun i ↦ B i 0) (B.submatrix id Fin.succ) = B := by
  ext i j; exact Fin.cases rfl (fun _ ↦ rfl) j

@[simp] theorem consCol_inj {v₁ v₂ : Fin k → R} {M₁ M₂ : Matrix (Fin k) (Fin n) R} :
    consCol v₁ M₁ = consCol v₂ M₂ ↔ v₁ = v₂ ∧ M₁ = M₂ :=
  ⟨fun h ↦ ⟨funext fun i ↦ by simpa using congr_arg (fun A ↦ A i 0) h,
    by simpa using congr_arg (submatrix · id Fin.succ) h⟩, fun ⟨hv, hM⟩ ↦ hv ▸ hM ▸ rfl⟩

/-- Uncurried `PaperLib.Matrix.consCol` is injective in both arguments jointly. -/
theorem consCol_injective : Function.Injective (Function.uncurry (@consCol k n R)) :=
  fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext_iff.mpr (consCol_inj.mp h)

/-- Bundled equivalence splitting a `Fin k × Fin (n + 1)` matrix into column `0` and its remaining
`Fin k × Fin n` submatrix. -/
def consColEquiv (k n : ℕ) (R : Type*) :
    ((Fin k → R) × Matrix (Fin k) (Fin n) R) ≃ Matrix (Fin k) (Fin (n + 1)) R where
  toFun p := consCol p.1 p.2
  invFun B := (fun i ↦ B i 0, B.submatrix id Fin.succ)
  left_inv p := Prod.ext (funext fun i ↦ consCol_zero p.1 p.2 i) (submatrix_id_succ_consCol p.1 p.2)
  right_inv B := consCol_eq_self B

@[simp] theorem consColEquiv_apply (p : (Fin k → R) × Matrix (Fin k) (Fin n) R) :
    consColEquiv k n R p = consCol p.1 p.2 := by rfl

@[simp] theorem consColEquiv_symm_apply (B : Matrix (Fin k) (Fin (n + 1)) R) :
    (consColEquiv k n R).symm B = (fun i ↦ B i 0, B.submatrix id Fin.succ) := by rfl

/-- Uncurried `PaperLib.Matrix.consCol` is a bijection `(Fin k → R) × Matrix (Fin k) (Fin n) R →
Matrix (Fin k) (Fin (n + 1)) R`. -/
theorem consCol_bijective : Function.Bijective (Function.uncurry (@consCol k n R)) :=
  (consColEquiv k n R).bijective

end ConsCol

section PivotBorder

variable {k n : ℕ} {R : Type*} [Zero R] [One R]

/-- Border `M : Matrix (Fin k) (Fin n) R` on the top and left as `[[1, 0], [0, M]]`. -/
@[expose] def pivotBorder (M : Matrix (Fin k) (Fin n) R) : Matrix (Fin (k + 1)) (Fin (n + 1)) R :=
  _root_.Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (M i') j) i

theorem pivotBorder_def (M : Matrix (Fin k) (Fin n) R) :
    pivotBorder M =
      _root_.Matrix.of fun i j ↦
        Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (M i') j) i := rfl

@[simp, grind =] theorem pivotBorder_zero_zero (M : Matrix (Fin k) (Fin n) R) :
    pivotBorder M 0 0 = 1 := rfl

@[simp, grind =] theorem pivotBorder_zero_succ (M : Matrix (Fin k) (Fin n) R) (j : Fin n) :
    pivotBorder M 0 j.succ = 0 := rfl

@[simp, grind =] theorem pivotBorder_succ_zero (M : Matrix (Fin k) (Fin n) R) (i : Fin k) :
    pivotBorder M i.succ 0 = 0 := rfl

@[simp, grind =] theorem pivotBorder_succ_succ (M : Matrix (Fin k) (Fin n) R) (i : Fin k)
    (j : Fin n) : pivotBorder M i.succ j.succ = M i j := rfl

@[simp] theorem submatrix_succ_succ_pivotBorder (M : Matrix (Fin k) (Fin n) R) :
    (pivotBorder M).submatrix Fin.succ Fin.succ = M := by ext i j; simp

/-- `PaperLib.Matrix.pivotBorder` is injective. -/
theorem pivotBorder_injective : Function.Injective (@pivotBorder k n R _ _) := fun _ _ h ↦ by
  simpa using congr_arg (submatrix · Fin.succ Fin.succ) h

end PivotBorder

section FirstColZero

variable {k n : ℕ} {R : Type*} [Zero R]

private lemma isTrailingEntry_consCol_succ {v : Fin k → R} {M : Matrix (Fin k) (Fin n) R}
    {i : Fin k} {c : Fin n} (hc : IsTrailingEntry M i c) :
    IsTrailingEntry (consCol v M) i c.succ :=
  ⟨fun j hj ↦ Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero _))
    (fun j' hj' ↦ hc.1 j' (Fin.succ_lt_succ_iff.mp hj')) j hj, by simpa using hc.2⟩

/-- If row `i` of `M` is nonzero, column `0` is never a trailing entry of row `i` in `consCol v M`.
-/
theorem not_isTrailingEntry_consCol_zero {v : Fin k → R} {M : Matrix (Fin k) (Fin n) R}
    {i : Fin k} (hi : M i ≠ 0) : ¬ IsTrailingEntry (consCol v M) i 0 := by
  obtain ⟨c, hc⟩ := row_ne_zero_iff_exists_isTrailingEntry.mp hi
  exact fun h0 ↦ Fin.succ_ne_zero c ((isTrailingEntry_consCol_succ hc).unique h0)

/-- When `M : Matrix (Fin (k + 1)) (Fin n) R` has no zero rows, `(0, 0)` is not a trailing entry of
`consCol v M`. -/
theorem not_isTrailingEntry_consCol_zero_zero {v : Fin (k + 1) → R}
    {M : Matrix (Fin (k + 1)) (Fin n) R} (h0 : ∀ i, M i ≠ 0) :
    ¬ IsTrailingEntry (consCol v M) 0 0 := not_isTrailingEntry_consCol_zero (h0 0)

end FirstColZero

section FirstColZeroOne

variable {k n : ℕ} {R : Type*} [Zero R] [One R]

private lemma isTrailingReducedRowEchelon_iff_of_isTrailingEntry {A : Matrix (Fin k) (Fin n) R}
    {p : Fin k → Fin n} (hp : ∀ i, IsTrailingEntry A i (p i)) :
    IsTrailingReducedRowEchelon A ↔
      StrictMono p ∧ (∀ i, A i (p i) = 1) ∧ ∀ ⦃i₁ i₂⦄, i₁ < i₂ → A i₂ (p i₁) = 0 := by
  refine ⟨fun hA ↦ ⟨fun _ _ hlt ↦ hA.isTrailingRowEchelon.lt_of_isTrailingEntry hlt (hp _) (hp _),
    fun i ↦ hA.eq_one (hp i), fun _ _ hlt ↦ hA.eq_zero hlt (hp _)⟩, fun ⟨hmono, h1, h0⟩ ↦
    ⟨fun i₁ i₂ hlt j₁ hz ↦ ?_, fun i c hc ↦ hc.unique (hp i) ▸ h1 i,
      fun i₁ i₂ c hlt hc ↦ hc.unique (hp i₁) ▸ h0 hlt⟩⟩
  exact (lt_or_ge (p i₁) j₁).elim (fun hj ↦ (hp i₁).1 j₁ hj)
    fun hj ↦ absurd (hz (p i₂) (hj.trans_lt (hmono hlt))) (hp i₂).2

/-- Prepending any column `v` to a trailing reduced row-echelon matrix `M` with no zero rows yields
a trailing reduced row-echelon matrix with no zero rows. -/
theorem isTrailingReducedRowEchelon_consCol {v : Fin k → R} {M : Matrix (Fin k) (Fin n) R}
    (hM : IsTrailingReducedRowEchelon M) (h0 : ∀ i, M i ≠ 0) :
    IsTrailingReducedRowEchelon (consCol v M) ∧ ∀ i, consCol v M i ≠ 0 := by
  obtain ⟨p, ⟨hp_mono, hp⟩, -⟩ := hM.isTrailingRowEchelon.existsUnique_strictMono_isTrailingEntry h0
  have hpc : ∀ i, IsTrailingEntry (consCol v M) i (p i).succ :=
    fun i ↦ isTrailingEntry_consCol_succ (hp i)
  rw [isTrailingReducedRowEchelon_iff_of_isTrailingEntry hpc]
  exact ⟨⟨fun _ _ hlt ↦ Fin.succ_lt_succ_iff.mpr (hp_mono hlt), fun i ↦ hM.eq_one (hp i),
    fun _ _ hlt ↦ hM.eq_zero hlt (hp _)⟩, fun i ↦ (hpc i).row_ne_zero⟩

/-- If `B : Matrix (Fin (k + 1)) (Fin (n + 1)) R` is in trailing reduced row-echelon form with no
zero rows and `¬ IsTrailingEntry B 0 0`, then `B.submatrix id Fin.succ` is also in trailing reduced
row-echelon form with no zero rows. -/
theorem IsTrailingReducedRowEchelon.submatrix_id_succ_of_not_isTrailingEntry_zero_zero
    {B : Matrix (Fin (k + 1)) (Fin (n + 1)) R} (hB : IsTrailingReducedRowEchelon B)
    (h0 : ∀ i, B i ≠ 0) (hn00 : ¬ IsTrailingEntry B 0 0) :
    IsTrailingReducedRowEchelon (B.submatrix id Fin.succ) ∧
      ∀ i, B.submatrix id Fin.succ i ≠ 0 := by
  obtain ⟨p, ⟨hp_mono, hp⟩, -⟩ :=
    hB.isTrailingRowEchelon.existsUnique_strictMono_isTrailingEntry h0
  have hp0 : 0 < p 0 := Nat.pos_iff_ne_zero.mpr
    (Fin.val_ne_of_ne fun h : p 0 = 0 ↦ hn00 (by rw [← h]; exact hp 0))
  choose q hq using fun i ↦
    Fin.eq_succ_of_ne_zero (Fin.ne_of_gt (lt_of_lt_of_le hp0 (hp_mono.monotone (Fin.zero_le i))))
  have hqM : ∀ i, IsTrailingEntry (B.submatrix id Fin.succ) i (q i) := fun i ↦ by
    have hpi := hp i; rw [hq i] at hpi
    exact ⟨fun j hj ↦ hpi.1 j.succ (Fin.succ_lt_succ_iff.mpr hj), hpi.2⟩
  rw [isTrailingReducedRowEchelon_iff_of_isTrailingEntry hqM]
  refine ⟨⟨fun i₁ i₂ hlt ↦ ?_, fun i ↦ ?_, fun i₁ i₂ hlt ↦ ?_⟩, fun i ↦ (hqM i).row_ne_zero⟩
  · have h := hp_mono hlt; rwa [hq i₁, hq i₂, Fin.succ_lt_succ_iff] at h
  · simpa [hq i] using hB.eq_one (hp i)
  · simpa [hq i₁] using hB.eq_zero hlt (hp i₁)

/-- If `B : Matrix (Fin (k + 1)) (Fin (n + 1)) R` is in trailing reduced row-echelon form with no
zero rows and `¬ IsTrailingEntry B 0 0`, then `k + 1 ≤ n`. -/
theorem IsTrailingReducedRowEchelon.succ_le_of_not_isTrailingEntry_zero_zero
    {B : Matrix (Fin (k + 1)) (Fin (n + 1)) R} (hB : IsTrailingReducedRowEchelon B)
    (h0 : ∀ i, B i ≠ 0) (hn00 : ¬ IsTrailingEntry B 0 0) : k + 1 ≤ n := by
  obtain ⟨hM, hM0⟩ := hB.submatrix_id_succ_of_not_isTrailingEntry_zero_zero h0 hn00
  exact hM.le_of_row_ne_zero hM0

end FirstColZeroOne

section FirstColNeZeroOne

variable {k n : ℕ} {R : Type*} [Zero R] [One R] [NeZero (1 : R)]

/-- Over any type with `0 ≠ 1`, `(0, 0)` is always a trailing entry of `pivotBorder M`. -/
theorem isTrailingEntry_pivotBorder_zero_zero (M : Matrix (Fin k) (Fin n) R) :
    IsTrailingEntry (pivotBorder M) 0 0 :=
  ⟨fun j hj ↦ Fin.cases (fun h ↦ absurd h (lt_irrefl 0)) (fun _ _ ↦ rfl) j hj, by simp⟩

/-- Over any type with `0 ≠ 1`, `pivotBorder M` is in trailing reduced row-echelon form with no
zero rows if and only if `M` is in trailing reduced row-echelon form with no zero rows. -/
theorem isTrailingReducedRowEchelon_pivotBorder_iff (M : Matrix (Fin k) (Fin n) R) :
    (IsTrailingReducedRowEchelon (pivotBorder M) ∧ ∀ i, pivotBorder M i ≠ 0) ↔
      IsTrailingReducedRowEchelon M ∧ ∀ i, M i ≠ 0 := by
  have hsucc_ne : ∀ i : Fin k, pivotBorder M i.succ ≠ 0 ↔ M i ≠ 0 := fun i ↦ by
    simp [ne_eq, funext_iff, Fin.forall_fin_succ]
  have hsucc_tr : ∀ (i : Fin k) (c : Fin n),
      IsTrailingEntry (pivotBorder M) i.succ c.succ ↔ IsTrailingEntry M i c := fun i c ↦ by
    simp only [isTrailingEntry_iff, pivotBorder_succ_succ, and_congr_left_iff]
    exact fun _ ↦ ⟨fun h j hj ↦ h j.succ (Fin.succ_lt_succ_iff.mpr hj), fun h j hj ↦
      Fin.cases (fun hlt ↦ absurd hlt (Fin.not_lt_zero _))
        (fun j' hj' ↦ h j' (Fin.succ_lt_succ_iff.mp hj')) j hj⟩
  constructor
  · rintro ⟨hB, hB0⟩
    have hM0 : ∀ i, M i ≠ 0 := fun i ↦ (hsucc_ne i).mp (hB0 i.succ)
    choose p hp using fun i ↦ row_ne_zero_iff_exists_isTrailingEntry.mp (hM0 i)
    have hpB : ∀ i, IsTrailingEntry (pivotBorder M) i.succ (p i).succ :=
      fun i ↦ (hsucc_tr i (p i)).mpr (hp i)
    rw [isTrailingReducedRowEchelon_iff_of_isTrailingEntry hp]
    exact ⟨⟨fun i₁ i₂ hlt ↦ Fin.succ_lt_succ_iff.mp
        (hB.isTrailingRowEchelon.lt_of_isTrailingEntry
          (Fin.succ_lt_succ_iff.mpr hlt) (hpB i₁) (hpB i₂)),
      fun i ↦ by simpa using hB.eq_one (hpB i),
      fun i₁ i₂ hlt ↦ by simpa using hB.eq_zero (Fin.succ_lt_succ_iff.mpr hlt) (hpB i₁)⟩, hM0⟩
  · rintro ⟨hM, hM0⟩
    obtain ⟨p, ⟨hp_mono, hp⟩, -⟩ :=
      hM.isTrailingRowEchelon.existsUnique_strictMono_isTrailingEntry hM0
    let q : Fin (k + 1) → Fin (n + 1) := Fin.cases 0 fun i ↦ (p i).succ
    have hq : ∀ i, IsTrailingEntry (pivotBorder M) i (q i) :=
      Fin.cases (isTrailingEntry_pivotBorder_zero_zero M) fun i ↦ (hsucc_tr i (p i)).mpr (hp i)
    rw [isTrailingReducedRowEchelon_iff_of_isTrailingEntry hq]
    refine ⟨⟨?_, Fin.forall_fin_succ.mpr ⟨rfl, fun i ↦ hM.eq_one (hp i)⟩, ?_⟩,
      fun i ↦ (hq i).row_ne_zero⟩
    · intro i₁ i₂
      refine Fin.cases (fun hlt ↦ Fin.cases (fun h ↦ absurd h (lt_irrefl 0))
        (fun i₂' _ ↦ Fin.succ_pos (p i₂')) i₂ hlt) (fun i₁' hlt ↦ ?_) i₁
      exact Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero _))
        (fun _ hlt' ↦ Fin.succ_lt_succ_iff.mpr (hp_mono (Fin.succ_lt_succ_iff.mp hlt'))) i₂ hlt
    · intro i₁ i₂
      refine Fin.cases (fun hlt ↦ Fin.cases (fun h ↦ absurd h (lt_irrefl 0))
        (fun _ _ ↦ rfl) i₂ hlt) (fun i₁' hlt ↦ ?_) i₁
      exact Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero _))
        (fun _ hlt' ↦ hM.eq_zero (Fin.succ_lt_succ_iff.mp hlt') (hp i₁')) i₂ hlt

/-- In a trailing reduced row-echelon matrix `B` over a type with `0 ≠ 1`, `(0, 0)` is a trailing
entry iff `B 0 0 = 1` and all remaining entries of column `0` and row `0` vanish. -/
theorem IsTrailingReducedRowEchelon.isTrailingEntry_zero_zero_iff
    {B : Matrix (Fin (k + 1)) (Fin (n + 1)) R} (hB : IsTrailingReducedRowEchelon B) :
    IsTrailingEntry B 0 0 ↔
      B 0 0 = 1 ∧ (∀ i : Fin k, B i.succ 0 = 0) ∧ (∀ j : Fin n, B 0 j.succ = 0) :=
  ⟨fun h00 ↦ ⟨hB.eq_one h00, fun i ↦ hB.eq_zero (Fin.succ_pos i) h00,
    fun j ↦ h00.1 j.succ (Fin.succ_pos j)⟩,
    fun h ↦ ⟨fun j hj ↦ Fin.cases (fun h0 ↦ absurd h0 (lt_irrefl 0))
      (fun j' _ ↦ h.2.2 j') j hj, h.1 ▸ one_ne_zero⟩⟩

/-- If `B` is in trailing reduced row-echelon form with `(0, 0)` as a trailing entry, then
`B = pivotBorder (B.submatrix Fin.succ Fin.succ)`. -/
theorem IsTrailingReducedRowEchelon.eq_pivotBorder_of_isTrailingEntry_zero_zero
    {B : Matrix (Fin (k + 1)) (Fin (n + 1)) R} (hB : IsTrailingReducedRowEchelon B)
    (h00 : IsTrailingEntry B 0 0) : B = pivotBorder (B.submatrix Fin.succ Fin.succ) := by
  obtain ⟨h1, hc, hr⟩ := hB.isTrailingEntry_zero_zero_iff.mp h00
  ext i j
  exact Fin.cases (Fin.cases (by simpa using h1) (fun j' ↦ by simpa using hr j') j)
    (fun i' ↦ Fin.cases (by simpa using hc i') (fun _ ↦ rfl) j) i

/-- If `B` is in trailing reduced row-echelon form with no zero rows and `IsTrailingEntry B 0 0`,
then `B.submatrix Fin.succ Fin.succ` is in trailing reduced row-echelon form with no zero rows. -/
theorem IsTrailingReducedRowEchelon.submatrix_succ_succ_of_isTrailingEntry_zero_zero
    {B : Matrix (Fin (k + 1)) (Fin (n + 1)) R} (hB : IsTrailingReducedRowEchelon B)
    (h0 : ∀ i, B i ≠ 0) (h00 : IsTrailingEntry B 0 0) :
    IsTrailingReducedRowEchelon (B.submatrix Fin.succ Fin.succ) ∧
      ∀ i, B.submatrix Fin.succ Fin.succ i ≠ 0 := by
  rw [← isTrailingReducedRowEchelon_pivotBorder_iff,
    ← hB.eq_pivotBorder_of_isTrailingEntry_zero_zero h00]
  exact ⟨hB, h0⟩

end FirstColNeZeroOne

section SumEquivAndEnumeration

/-- Canonical first-column ($q$-Pascal) decomposition of `(k + 1) × (n + 1)` trailing reduced
row-echelon matrices with no zero rows over a division ring `F`. -/
noncomputable def trailingReducedRowEchelonSuccEquiv (F : Type*) [DivisionRing F] (k n : ℕ) :
    {B : Matrix (Fin (k + 1)) (Fin (n + 1)) F //
      IsTrailingReducedRowEchelon B ∧ ∀ i, B i ≠ 0} ≃
      {M : Matrix (Fin k) (Fin n) F // IsTrailingReducedRowEchelon M ∧ ∀ i, M i ≠ 0} ⊕
        ((Fin (k + 1) → F) ×
          {M : Matrix (Fin (k + 1)) (Fin n) F //
            IsTrailingReducedRowEchelon M ∧ ∀ i, M i ≠ 0}) where
  toFun B :=
    @dite _ (IsTrailingEntry B.val 0 0) (Classical.propDecidable _)
      (fun h ↦ Sum.inl ⟨B.val.submatrix Fin.succ Fin.succ,
        B.property.1.submatrix_succ_succ_of_isTrailingEntry_zero_zero B.property.2 h⟩)
      (fun h ↦ Sum.inr (fun i ↦ B.val i 0, ⟨B.val.submatrix id Fin.succ,
        B.property.1.submatrix_id_succ_of_not_isTrailingEntry_zero_zero B.property.2 h⟩))
  invFun
    | Sum.inl M => ⟨pivotBorder M.val,
        (isTrailingReducedRowEchelon_pivotBorder_iff M.val).mpr M.property⟩
    | Sum.inr p => ⟨consCol p.1 p.2.val, isTrailingReducedRowEchelon_consCol p.2.property.1
        p.2.property.2⟩
  left_inv B := by
    classical dsimp only; split_ifs with h
    · exact Subtype.ext (B.property.1.eq_pivotBorder_of_isTrailingEntry_zero_zero h).symm
    · exact Subtype.ext (consCol_eq_self B.val)
  right_inv
    | Sum.inl M => by
        dsimp only; rw [dite_eq_left (isTrailingEntry_pivotBorder_zero_zero M.val)]
        exact congr_arg Sum.inl (Subtype.ext (submatrix_succ_succ_pivotBorder M.val))
    | Sum.inr ⟨v, M⟩ => by
        dsimp only; rw [dite_eq_right (not_isTrailingEntry_consCol_zero_zero M.property.2)]; simp

@[simp] theorem trailingReducedRowEchelonSuccEquiv_symm_inl (F : Type*) [DivisionRing F] (k n : ℕ)
    (M : {M : Matrix (Fin k) (Fin n) F // IsTrailingReducedRowEchelon M ∧ ∀ i, M i ≠ 0}) :
    (trailingReducedRowEchelonSuccEquiv F k n).symm (Sum.inl M) =
      ⟨pivotBorder M.val, (isTrailingReducedRowEchelon_pivotBorder_iff M.val).mpr M.property⟩ :=
          by rfl

@[simp] theorem trailingReducedRowEchelonSuccEquiv_symm_inr (F : Type*) [DivisionRing F] (k n : ℕ)
    (p : (Fin (k + 1) → F) ×
      {M : Matrix (Fin (k + 1)) (Fin n) F // IsTrailingReducedRowEchelon M ∧ ∀ i, M i ≠ 0}) :
    (trailingReducedRowEchelonSuccEquiv F k n).symm (Sum.inr p) =
      ⟨consCol p.1 p.2.val, isTrailingReducedRowEchelon_consCol p.2.property.1 p.2.property.2⟩ :=
          by rfl

/-- Evaluation of `PaperLib.Matrix.trailingReducedRowEchelonSuccEquiv` when
`IsTrailingEntry B.1 0 0`. -/
theorem trailingReducedRowEchelonSuccEquiv_apply_of_isTrailingEntry {F : Type*} [DivisionRing F]
    {k n : ℕ} (B : {B : Matrix (Fin (k + 1)) (Fin (n + 1)) F //
      IsTrailingReducedRowEchelon B ∧ ∀ i, B i ≠ 0}) (h : IsTrailingEntry B.val 0 0) :
    trailingReducedRowEchelonSuccEquiv F k n B = Sum.inl ⟨B.val.submatrix Fin.succ Fin.succ,
      B.property.1.submatrix_succ_succ_of_isTrailingEntry_zero_zero B.property.2 h⟩ := by
  classical rw [trailingReducedRowEchelonSuccEquiv]; exact dite_eq_left h

/-- Evaluation of `PaperLib.Matrix.trailingReducedRowEchelonSuccEquiv` when
`¬ IsTrailingEntry B.1 0 0`. -/
theorem trailingReducedRowEchelonSuccEquiv_apply_of_not_isTrailingEntry {F : Type*}
    [DivisionRing F] {k n : ℕ} (B : {B : Matrix (Fin (k + 1)) (Fin (n + 1)) F //
      IsTrailingReducedRowEchelon B ∧ ∀ i, B i ≠ 0}) (h : ¬ IsTrailingEntry B.val 0 0) :
    trailingReducedRowEchelonSuccEquiv F k n B = Sum.inr (fun i ↦ B.val i 0,
      ⟨B.val.submatrix id Fin.succ,
        B.property.1.submatrix_id_succ_of_not_isTrailingEntry_zero_zero B.property.2 h⟩) := by
  classical rw [trailingReducedRowEchelonSuccEquiv]; exact dite_eq_right h

/-- Over a finite division ring `F`, the number of `Fin k × Fin n` trailing reduced row-echelon
matrices with no zero rows equals `qBinom (Fintype.card F) n k`. -/
theorem card_isTrailingReducedRowEchelon {F : Type*} [DivisionRing F] [Fintype F] (k n : ℕ)
    [DecidablePred fun B : Matrix (Fin k) (Fin n) F ↦
      IsTrailingReducedRowEchelon B ∧ ∀ i, B i ≠ 0] :
    (Finset.univ.filter fun B : Matrix (Fin k) (Fin n) F ↦
      IsTrailingReducedRowEchelon B ∧ ∀ i, B i ≠ 0).card = qBinom (Fintype.card F) n k := by
  classical rw [← Fintype.card_subtype,
    Fintype.card_congr (trailingReducedRowEchelonEquivSubspace F k n), Fintype.card_subtype,
    _root_.Submodule.card_finrank_eq k, Module.finrank_fin_fun]

/-- Over a finite division ring `F`, the number of `Fin k × Fin n` leading reduced row-echelon
matrices with no zero rows equals `qBinom (Fintype.card F) n k`. -/
theorem card_isReducedRowEchelon {F : Type*} [DivisionRing F] [Fintype F] (k n : ℕ)
    [DecidablePred fun A : Matrix (Fin k) (Fin n) F ↦ A.IsReducedRowEchelon ∧ ∀ i, A i ≠ 0] :
    (Finset.univ.filter fun A : Matrix (Fin k) (Fin n) F ↦
      A.IsReducedRowEchelon ∧ ∀ i, A i ≠ 0).card = qBinom (Fintype.card F) n k := by
  classical rw [← Fintype.card_subtype, Fintype.card_congr (reducedRowEchelonEquivSubspace F k n),
    Fintype.card_subtype, _root_.Submodule.card_finrank_eq k, Module.finrank_fin_fun]

/-- Over a finite division ring `F`, the `Nat.card` of `Fin k × Fin n` trailing reduced row-echelon
matrices with no zero rows equals `qBinom (Nat.card F) n k`. -/
theorem natCard_isTrailingReducedRowEchelon {F : Type*} [DivisionRing F] [Finite F] (k n : ℕ) :
    Nat.card {B : Matrix (Fin k) (Fin n) F // IsTrailingReducedRowEchelon B ∧ ∀ i, B i ≠ 0} =
      qBinom (Nat.card F) n k := by
  rw [Nat.card_congr (trailingReducedRowEchelonEquivSubspace F k n),
    _root_.Submodule.natCard_finrank_eq k, Module.finrank_fin_fun]

/-- Over a finite division ring `F`, the `Nat.card` of `Fin k × Fin n` leading reduced row-echelon
matrices with no zero rows equals `qBinom (Nat.card F) n k`. -/
theorem natCard_isReducedRowEchelon {F : Type*} [DivisionRing F] [Finite F] (k n : ℕ) :
    Nat.card {A : Matrix (Fin k) (Fin n) F // A.IsReducedRowEchelon ∧ ∀ i, A i ≠ 0} =
      qBinom (Nat.card F) n k := by
  rw [Nat.card_congr (reducedRowEchelonEquivSubspace F k n),
    _root_.Submodule.natCard_finrank_eq k, Module.finrank_fin_fun]

end SumEquivAndEnumeration

section ConcreteWitnesses

/-- Concrete `2 × 3` matrix `[[1, 0, 1], [0, 1, 1]]` over `ZMod 2`. -/
@[expose] def echelonWitnessLead : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
  _root_.Matrix.of fun i j ↦
    if (i = 0 ∧ (j = 0 ∨ j = 2)) ∨ (i = 1 ∧ (j = 1 ∨ j = 2)) then 1 else 0

/-- `PaperLib.Matrix.echelonWitnessLead` is in leading reduced row-echelon form with nonzero rows.
-/
theorem isReducedRowEchelon_echelonWitnessLead :
    echelonWitnessLead.IsReducedRowEchelon ∧ ∀ i, echelonWitnessLead i ≠ 0 :=
  ⟨by decide, Fin.forall_fin_two.mpr
    ⟨fun h ↦ absurd (congr_fun h 0) (by decide), fun h ↦ absurd (congr_fun h 1) (by decide)⟩⟩

/-- `PaperLib.Matrix.echelonWitnessLead` is not in trailing reduced row-echelon form. -/
theorem not_isTrailingReducedRowEchelon_echelonWitnessLead :
    ¬ IsTrailingReducedRowEchelon echelonWitnessLead := by decide

/-- `revRowCol echelonWitnessLead` is in trailing reduced row-echelon form with nonzero rows. -/
theorem isTrailingReducedRowEchelon_revRowCol_echelonWitnessLead :
    IsTrailingReducedRowEchelon (revRowCol echelonWitnessLead) ∧
      ∀ i, revRowCol echelonWitnessLead i ≠ 0 :=
  ⟨by decide, Fin.forall_fin_two.mpr
    ⟨fun h ↦ absurd (congr_fun h 0) (by decide), fun h ↦ absurd (congr_fun h 0) (by decide)⟩⟩

/-- `(0, 0)` is not a trailing entry of `revRowCol echelonWitnessLead`. -/
theorem not_isTrailingEntry_revRowCol_echelonWitnessLead_zero_zero :
    ¬ IsTrailingEntry (revRowCol echelonWitnessLead) 0 0 := by decide

/-- `revRowCol echelonWitnessLead` is not in leading reduced row-echelon form. -/
theorem not_isReducedRowEchelon_revRowCol_echelonWitnessLead :
    ¬ (revRowCol echelonWitnessLead).IsReducedRowEchelon := by decide

/-- Concrete `2 × 3` matrix `[[1, 0, 0], [0, 0, 1]]` over `ZMod 2` constructed via `pivotBorder`. -/
@[expose] def echelonWitnessBorder : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
  pivotBorder (_root_.Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 1 then (1 : ZMod 2) else 0)

/-- `PaperLib.Matrix.echelonWitnessBorder` is in trailing reduced row-echelon form with nonzero
rows. -/
theorem isTrailingReducedRowEchelon_echelonWitnessBorder :
    IsTrailingReducedRowEchelon echelonWitnessBorder ∧ ∀ i, echelonWitnessBorder i ≠ 0 :=
  ⟨by decide, Fin.forall_fin_two.mpr
    ⟨fun h ↦ absurd (congr_fun h 0) (by decide), fun h ↦ absurd (congr_fun h 2) (by decide)⟩⟩

/-- `PaperLib.Matrix.echelonWitnessBorder` is also in leading reduced row-echelon form with nonzero
rows. -/
theorem isReducedRowEchelon_echelonWitnessBorder :
    echelonWitnessBorder.IsReducedRowEchelon ∧ ∀ i, echelonWitnessBorder i ≠ 0 :=
  ⟨by decide, isTrailingReducedRowEchelon_echelonWitnessBorder.2⟩

/-- `(0, 0)` is a trailing entry of `PaperLib.Matrix.echelonWitnessBorder`. -/
theorem isTrailingEntry_echelonWitnessBorder_zero_zero :
    IsTrailingEntry echelonWitnessBorder 0 0 := by decide

/-- There are `7` leading reduced row-echelon `2 × 3` matrices with nonzero rows over `ZMod 2`. -/
theorem natCard_isReducedRowEchelon_fin_two_fin_three_zmod_two :
    Nat.card {A : Matrix (Fin 2) (Fin 3) (ZMod 2) // A.IsReducedRowEchelon ∧ ∀ i, A i ≠ 0} = 7 := by
  rw [natCard_isReducedRowEchelon (F := ZMod 2) 2 3, Nat.card_zmod]
  exact (qBinom_symm (2 : ℕ) (by decide : 1 ≤ 3)).trans qBinom_two_three_one

/-- There are `7` trailing reduced row-echelon `2 × 3` matrices with nonzero rows over `ZMod 2`. -/
theorem natCard_isTrailingReducedRowEchelon_fin_two_fin_three_zmod_two :
    Nat.card {B : Matrix (Fin 2) (Fin 3) (ZMod 2) //
      IsTrailingReducedRowEchelon B ∧ ∀ i, B i ≠ 0} = 7 := by
  rw [natCard_isTrailingReducedRowEchelon (F := ZMod 2) 2 3, Nat.card_zmod]
  exact (qBinom_symm (2 : ℕ) (by decide : 1 ≤ 3)).trans qBinom_two_three_one

end ConcreteWitnesses

end PaperLib.Matrix
