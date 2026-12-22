module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Ferrers Diagram Rank-Metric Codes and Skew-Polynomial Kernel Bounds

This module develops the general theory of top-right justified Ferrers diagrams, their supported
matrix spaces, Ferrers diagram rank-metric codes, the Etzion--Silberstein Singleton-like bound and
open Maximum Ferrers Diagram (MFD) code conjecture, and the Gow--Quinlan--Delsarte skew-polynomial
kernel bound for $F$-linear operators on field extensions.

## Main declarations

* `RankMetric.FerrersDiagram`: top-right justified Ferrers diagrams on `Fin n × Fin n`, with
  `colHeight`, `ofColHeight`, `empty`, `full`, `upperTriangular`, and antidiagonal `adjoint`.
* `RankMetric.FerrersDiagram.matrixSpace`: the $R$-submodule of $n \times n$ matrices supported on
  a Ferrers diagram, with `finrank_matrixSpace`.
* `RankMetric.antidiagTranspose`, `RankMetric.antidiagTransposeLinearEquiv`,
  `RankMetric.rank_antidiagTranspose`: antidiagonal matrix reflection preserving rank and matching
  the diagram adjoint.
* `RankMetric.FerrersDiagram.nuAt`, `RankMetric.FerrersDiagram.nuMin`: deletion counts and the
  Etzion--Silberstein upper bound $\nu_{\min}(D, d)$, with exact formulas for `empty`, `full`, and
  `upperTriangular`, adjoint invariance `nuMin_adjoint`, and strict monotonicity `nuMin_succ_lt`.
* `RankMetric.IsFerrersCode`, `RankMetric.IsMFDCode`, `RankMetric.finrank_le_nuMin`,
  `RankMetric.isMFDCode_iff_rank_ge`: Ferrers diagram rank-metric codes, the Singleton-like
  dimension bound, and the MFD characterization.
* `RankMetric.EtzionSilbersteinConjectureFor`, `RankMetric.EtzionSilbersteinConjecture`,
  `RankMetric.etzionSilbersteinConjectureFor_adjoint_iff`,
  `RankMetric.etzionSilbersteinConjectureFor_one`,
  `RankMetric.etzionSilbersteinConjectureFor_of_nuMin_eq_zero`: the canonical open
  Etzion--Silberstein conjecture with adjoint symmetry and unconditional base cases.
* `RankMetric.skewPolyEval`, `RankMetric.finrank_ker_skewPolyEval_le_of_last_ne_zero`,
  `RankMetric.finrank_ker_skewPolyEval_le`, `RankMetric.fixedPoints_eq_range_of_zpowers_eq_top`,
  `RankMetric.rank_toMatrix_add_finrank_ker`, `RankMetric.le_rank_toMatrix_of_finrank_ker_le`:
  skew-polynomial evaluation operators, the Gow--Quinlan--Delsarte kernel bound, Galois
  fixed-field criterion, and matrix rank corollary.
* Concrete positive and negative witnesses on `upperTriangular 3` and `upperTriangular 2`.

## References

* Alessandro Neri, Mima Stanojkovski, *A proof of the Etzion-Silberstein conjecture for monotone
  and MDS-constructible Ferrers diagrams*, arXiv:2306.16407 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped Matrix

namespace RankMetric

/-! ### 1. Top-Right Justified Ferrers Diagrams -/

/-- A top-right justified *Ferrers diagram* of order `n` is a subset of cells in `Fin n × Fin n`
that is closed to the right and upward. -/
@[ext]
structure FerrersDiagram (n : ℕ) where
  /-- The set of active matrix positions `(i, j)` in the diagram. -/
  cells : Finset (Fin n × Fin n)
  /-- Closure to the right: if `(i, j)` belongs to the diagram and `j ≤ j'`, so does `(i, j')`. -/
  right_closed : ∀ {i j j' : Fin n}, (i, j) ∈ cells → j ≤ j' → (i, j') ∈ cells
  /-- Closure upward: if `(i, j)` belongs to the diagram and `i' ≤ i`, so does `(i', j)`. -/
  top_closed : ∀ {i i' j : Fin n}, (i, j) ∈ cells → i' ≤ i → (i', j) ∈ cells

namespace FerrersDiagram

private lemma card_fin_filter_lt {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ i.val < m)).card = m := by
  refine (Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_).trans (Finset.card_range m)
  · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  · intro a _ b _ hab; exact Fin.ext hab
  · intro r hr; exact ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hm⟩, by simpa using hr, rfl⟩

/-- Decidable equality on `FerrersDiagram n` induced by cell-set equality. -/
instance instDecidableEq {n : ℕ} : DecidableEq (FerrersDiagram n) :=
  fun D₁ D₂ ↦ decidable_of_iff (D₁.cells = D₂.cells) ⟨fun h ↦ FerrersDiagram.ext h, congrArg cells⟩

/-- Inclusion partial order on `FerrersDiagram n`: `D₁ ≤ D₂ ↔ D₁.cells ⊆ D₂.cells`. -/
instance instPartialOrder {n : ℕ} : PartialOrder (FerrersDiagram n) where
  le D₁ D₂ := D₁.cells ⊆ D₂.cells
  le_refl D := Finset.Subset.refl D.cells
  le_trans _ _ _ h₁₂ h₂₃ := Finset.Subset.trans h₁₂ h₂₃
  le_antisymm _ _ h₁₂ h₂₁ := FerrersDiagram.ext (Finset.Subset.antisymm h₁₂ h₂₁)

@[simp, grind =] lemma le_iff_cells_subset {n : ℕ} {D₁ D₂ : FerrersDiagram n} :
    D₁ ≤ D₂ ↔ D₁.cells ⊆ D₂.cells := Iff.rfl

/-- The height (number of active cells) in column `j` of a Ferrers diagram `D`. -/
def colHeight {n : ℕ} (D : FerrersDiagram n) (j : Fin n) : ℕ :=
  (D.cells.filter (fun p ↦ p.2 = j)).card

/-- Unfolding characterization of `FerrersDiagram.colHeight`. -/
lemma colHeight_def {n : ℕ} (D : FerrersDiagram n) (j : Fin n) :
    D.colHeight j = (D.cells.filter (fun p ↦ p.2 = j)).card := rfl

/-- The column height at column `j` equals the number of rows `i` with `(i, j) ∈ D.cells`. -/
lemma colHeight_eq_card_rows {n : ℕ} (D : FerrersDiagram n) (j : Fin n) :
    D.colHeight j = (Finset.univ.filter (fun i : Fin n ↦ (i, j) ∈ D.cells)).card := by
  rw [colHeight_def]
  refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hmem, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
  · intro p hp q hq hpq
    exact Prod.ext hpq ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
  · intro i hi
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, rfl⟩, rfl⟩

/-- Every column height of a Ferrers diagram of order `n` is at most `n`. -/
theorem colHeight_le {n : ℕ} (D : FerrersDiagram n) (j : Fin n) : D.colHeight j ≤ n := by
  rw [colHeight_eq_card_rows]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Column heights of a top-right justified Ferrers diagram are monotonically nondecreasing. -/
theorem colHeight_mono {n : ℕ} (D : FerrersDiagram n) : Monotone D.colHeight := by
  intro j₁ j₂ hj
  rw [colHeight_eq_card_rows, colHeight_eq_card_rows]
  exact Finset.card_le_card fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.right_closed (Finset.mem_filter.mp hi).2 hj⟩

/-- A cell `(i, j)` lies in `D` if and only if `i.val < D.colHeight j`. -/
theorem mem_cells_iff_lt_colHeight {n : ℕ} (D : FerrersDiagram n) (i j : Fin n) :
    (i, j) ∈ D.cells ↔ i.val < D.colHeight j := by
  let S : Finset (Fin n) := Finset.univ.filter (fun r : Fin n ↦ (r, j) ∈ D.cells)
  have hS : D.colHeight j = S.card := colHeight_eq_card_rows D j
  have hS_le : S.card ≤ n := by simpa [hS] using D.colHeight_le j
  have hS_sub : S ⊆ Finset.univ.filter (fun r : Fin n ↦ r.val < S.card) := by
    intro r hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hge
    have hsub : Finset.univ.filter (fun a : Fin n ↦ a.val < r.val + 1) ⊆ S := fun a ha ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        D.top_closed (Finset.mem_filter.mp hr).2
          (Fin.le_def.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp ha).2))⟩
    have hcard := Finset.card_le_card hsub
    rw [card_fin_filter_lt r.isLt] at hcard
    omega
  have hS_eq : S = Finset.univ.filter (fun r : Fin n ↦ r.val < S.card) :=
    Finset.eq_of_subset_of_card_le hS_sub (card_fin_filter_lt hS_le).le
  have hi : (i, j) ∈ D.cells ↔ i ∈ S := by simp [S]
  rw [hi, hS]; conv_lhs => rw [hS_eq]
  simp

/-- Construct a top-right justified Ferrers diagram from a monotone column-height vector
`c : Fin n → ℕ`. When `∀ j, c j ≤ n`, `colHeight_ofColHeight` shows that column `j` has height
`c j`. -/
def ofColHeight {n : ℕ} (c : Fin n → ℕ) (hmono : Monotone c) :
    FerrersDiagram n where
  cells := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1.val < c p.2)
  right_closed := fun hmem hj ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hmem).2 (hmono hj)⟩
  top_closed := fun hmem hi ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, lt_of_le_of_lt hi (Finset.mem_filter.mp hmem).2⟩

@[simp, grind =] lemma mem_ofColHeight {n : ℕ} (c : Fin n → ℕ) (hmono : Monotone c)
    (i j : Fin n) :
    (i, j) ∈ (ofColHeight c hmono).cells ↔ i.val < c j := by
  simp [ofColHeight]

@[simp, grind =] lemma colHeight_ofColHeight {n : ℕ} (c : Fin n → ℕ) (hmono : Monotone c)
    (hle : ∀ j, c j ≤ n) (j : Fin n) :
    (ofColHeight c hmono).colHeight j = c j := by
  rw [colHeight_eq_card_rows]
  simpa [ofColHeight] using card_fin_filter_lt (hle j)

@[simp] lemma ofColHeight_colHeight {n : ℕ} (D : FerrersDiagram n) :
    ofColHeight D.colHeight D.colHeight_mono = D := by
  ext ⟨i, j⟩
  rw [mem_ofColHeight, mem_cells_iff_lt_colHeight]

/-- Two Ferrers diagrams are equal if and only if they have the same column heights. -/
theorem ext_colHeight {n : ℕ} {D₁ D₂ : FerrersDiagram n} :
    D₁ = D₂ ↔ ∀ j : Fin n, D₁.colHeight j = D₂.colHeight j :=
  ⟨fun h j ↦ h ▸ rfl, fun h ↦ by ext ⟨i, j⟩; simp [mem_cells_iff_lt_colHeight, h j]⟩

/-- Order on Ferrers diagrams is pointwise order on column-height vectors. -/
theorem le_iff_colHeight {n : ℕ} {D₁ D₂ : FerrersDiagram n} :
    D₁ ≤ D₂ ↔ ∀ j : Fin n, D₁.colHeight j ≤ D₂.colHeight j := by
  refine ⟨fun h j ↦ ?_, fun h ⟨i, j⟩ hij ↦ ?_⟩
  · rw [colHeight_eq_card_rows, colHeight_eq_card_rows]
    exact Finset.card_le_card fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h (Finset.mem_filter.mp hi).2⟩
  · rw [mem_cells_iff_lt_colHeight] at hij ⊢
    exact lt_of_lt_of_le hij (h j)

/-- The total number of cells in `D` equals the sum of its column heights. -/
theorem card_eq_sum_colHeight {n : ℕ} (D : FerrersDiagram n) :
    D.cells.card = ∑ j : Fin n, D.colHeight j := by
  classical
  have hpart :
      D.cells = Finset.univ.biUnion (fun j : Fin n ↦ D.cells.filter (fun p ↦ p.2 = j)) := by
    ext ⟨i, j⟩; simp
  rw [hpart, Finset.card_biUnion]
  · rfl
  · intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)

/-! #### Standard Ferrers diagrams -/

/-- The empty Ferrers diagram of order `n`. -/
def empty (n : ℕ) : FerrersDiagram n where
  cells := ∅
  right_closed := fun h _ ↦ absurd h (Finset.notMem_empty _)
  top_closed := fun h _ ↦ absurd h (Finset.notMem_empty _)

@[simp, grind =] lemma cells_empty (n : ℕ) : (empty n).cells = ∅ := rfl

@[simp, grind =] lemma colHeight_empty (n : ℕ) (j : Fin n) : (empty n).colHeight j = 0 := by
  simp [colHeight_def]

/-- The full `n × n` Ferrers diagram containing every cell of `Fin n × Fin n`. -/
def full (n : ℕ) : FerrersDiagram n where
  cells := Finset.univ
  right_closed := fun _ _ ↦ Finset.mem_univ _
  top_closed := fun _ _ ↦ Finset.mem_univ _

@[simp, grind =] lemma cells_full (n : ℕ) : (full n).cells = Finset.univ := rfl

@[simp, grind =] lemma colHeight_full (n : ℕ) (j : Fin n) : (full n).colHeight j = n := by
  rw [colHeight_eq_card_rows]; simp

/-- The upper-triangular Ferrers diagram `{(i, j) | i ≤ j}` of order `n`. -/
def upperTriangular (n : ℕ) : FerrersDiagram n where
  cells := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≤ p.2)
  right_closed := fun hmem hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2.trans hj⟩
  top_closed := fun hmem hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.trans (Finset.mem_filter.mp hmem).2⟩

@[simp, grind =] lemma mem_upperTriangular {n : ℕ} (i j : Fin n) :
    (i, j) ∈ (upperTriangular n).cells ↔ i ≤ j := by
  simp [upperTriangular]

@[simp, grind =] lemma colHeight_upperTriangular {n : ℕ} (j : Fin n) :
    (upperTriangular n).colHeight j = j.val + 1 := by
  rw [colHeight_eq_card_rows]
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ (i, j) ∈ (upperTriangular n).cells) =
      Finset.univ.filter (fun i : Fin n ↦ i.val < j.val + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_upperTriangular, Nat.lt_succ_iff]
    exact Fin.le_def
  rw [hfilt, card_fin_filter_lt j.isLt]

/-! #### Adjoint (antidiagonal transpose) of a Ferrers diagram -/

/-- The *adjoint* (antidiagonal transpose) of a Ferrers diagram `D`, obtained by reflecting cells
across the anti-diagonal: `(i, j) ∈ D.adjoint.cells ↔ (j.rev, i.rev) ∈ D.cells`. -/
def adjoint {n : ℕ} (D : FerrersDiagram n) : FerrersDiagram n where
  cells := Finset.univ.filter (fun p : Fin n × Fin n ↦ (p.2.rev, p.1.rev) ∈ D.cells)
  right_closed := fun hmem hj ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, D.top_closed (Finset.mem_filter.mp hmem).2 (Fin.rev_le_rev.mpr hj)⟩
  top_closed := fun hmem hi ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, D.right_closed (Finset.mem_filter.mp hmem).2 (Fin.rev_le_rev.mpr hi)⟩

@[simp, grind =] lemma mem_adjoint {n : ℕ} (D : FerrersDiagram n) (i j : Fin n) :
    (i, j) ∈ D.adjoint.cells ↔ (j.rev, i.rev) ∈ D.cells := by
  simp [adjoint]

@[simp] lemma adjoint_adjoint {n : ℕ} (D : FerrersDiagram n) : D.adjoint.adjoint = D := by
  ext ⟨i, j⟩; simp

@[simp] lemma card_adjoint {n : ℕ} (D : FerrersDiagram n) :
    D.adjoint.cells.card = D.cells.card := by
  refine Finset.card_bij (fun p _ ↦ (p.2.rev, p.1.rev)) (fun p hp ↦ (mem_adjoint D p.1 p.2).mp hp)
    (fun _ _ _ _ hpq ↦ ?_) (fun q hq ↦ ⟨(q.2.rev, q.1.rev), by simp [hq], by simp⟩)
  simp only [Prod.mk.injEq, Fin.rev_inj] at hpq
  exact Prod.ext hpq.2 hpq.1

/-- The adjoint operation is monotone with respect to diagram inclusion. -/
lemma adjoint_mono {n : ℕ} : Monotone (@adjoint n) := fun _ _ h ⟨i, j⟩ hij ↦
  (mem_adjoint _ i j).mpr (h ((mem_adjoint _ i j).mp hij))

@[simp] lemma adjoint_empty (n : ℕ) : (empty n).adjoint = empty n := by ext ⟨i, j⟩; simp

@[simp] lemma adjoint_full (n : ℕ) : (full n).adjoint = full n := by ext ⟨i, j⟩; simp

@[simp] lemma adjoint_upperTriangular (n : ℕ) :
    (upperTriangular n).adjoint = upperTriangular n := by
  ext ⟨i, j⟩; simp [Fin.rev_le_rev]

/-- Column height formula for the adjoint Ferrers diagram. -/
theorem colHeight_adjoint {n : ℕ} (D : FerrersDiagram n) (j : Fin n) :
    D.adjoint.colHeight j =
      (Finset.univ.filter (fun k : Fin n ↦ j.rev.val < D.colHeight k)).card := by
  rw [colHeight_eq_card_rows]
  refine Finset.card_bij (fun i _ ↦ i.rev) ?_ (fun _ _ _ _ h ↦ Fin.rev_inj.mp h) ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (D.mem_cells_iff_lt_colHeight j.rev i.rev).mp
        ((mem_adjoint D i j).mp (Finset.mem_filter.mp hi).2)⟩
  · intro k hk
    refine ⟨k.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.rev_rev k⟩
    rw [mem_adjoint, Fin.rev_rev, D.mem_cells_iff_lt_colHeight]
    exact (Finset.mem_filter.mp hk).2

end FerrersDiagram

/-! ### 2. Matrix Support Submodule & Antidiagonal Reflection -/

namespace FerrersDiagram

/-- The `R`-submodule of `n × n` matrices supported on the cells of `D` (all entries outside
`D.cells` vanish). -/
def matrixSpace (R : Type*) [Semiring R] {n : ℕ} (D : FerrersDiagram n) :
    Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := {A | ∀ i j, (i, j) ∉ D.cells → A i j = 0}
  add_mem' := fun hA hB i j hij ↦ by simp [hA i j hij, hB i j hij]
  zero_mem' := fun _ _ _ ↦ rfl
  smul_mem' := fun c _ hA i j hij ↦ by simp [hA i j hij]

@[simp, grind =] lemma mem_matrixSpace_iff {R : Type*} [Semiring R] {n : ℕ}
    (D : FerrersDiagram n) (A : Matrix (Fin n) (Fin n) R) :
    A ∈ D.matrixSpace R ↔ ∀ i j, (i, j) ∉ D.cells → A i j = 0 := Iff.rfl

/-- Column-height characterization of membership in `FerrersDiagram.matrixSpace`. -/
lemma mem_matrixSpace_iff_colHeight {R : Type*} [Semiring R] {n : ℕ}
    (D : FerrersDiagram n) (A : Matrix (Fin n) (Fin n) R) :
    A ∈ D.matrixSpace R ↔ ∀ i j, D.colHeight j ≤ i.val → A i j = 0 := by
  simp only [mem_matrixSpace_iff, mem_cells_iff_lt_colHeight, not_lt]

/-- `FerrersDiagram.matrixSpace` is monotone with respect to diagram inclusion. -/
lemma matrixSpace_mono {R : Type*} [Semiring R] {n : ℕ} {D₁ D₂ : FerrersDiagram n}
    (h : D₁ ≤ D₂) : D₁.matrixSpace R ≤ D₂.matrixSpace R :=
  fun _ hA i j hij ↦ hA i j (fun hmem ↦ hij (h hmem))

@[simp] lemma matrixSpace_empty (R : Type*) [Semiring R] (n : ℕ) :
    (empty n).matrixSpace R = ⊥ := by
  ext A
  simp only [mem_matrixSpace_iff, cells_empty, Finset.notMem_empty, not_false_eq_true,
    forall_true_left, Submodule.mem_bot]
  exact ⟨fun h ↦ by ext i j; exact h i j, fun h i j ↦ by simp [h]⟩

@[simp] lemma matrixSpace_full (R : Type*) [Semiring R] (n : ℕ) :
    (full n).matrixSpace R = ⊤ := by
  ext A; simp

/-- The dimension of `D.matrixSpace F` over a field `F` equals the number of cells of `D`. -/
theorem finrank_matrixSpace (F : Type*) [Field F] {n : ℕ} (D : FerrersDiagram n) :
    Module.finrank F (D.matrixSpace F) = D.cells.card := by
  let e : (D.cells → F) ≃ₗ[F] D.matrixSpace F :=
    { toFun := fun v ↦
        ⟨fun i j ↦ if h : (i, j) ∈ D.cells then v ⟨(i, j), h⟩ else 0,
          fun i j hij ↦ dite_eq_right_iff.mpr fun h ↦ absurd h hij⟩
      map_add' := fun u v ↦ by
        ext i j
        change (if h : (i, j) ∈ D.cells then u ⟨(i, j), h⟩ + v ⟨(i, j), h⟩ else 0) =
          (if h : (i, j) ∈ D.cells then u ⟨(i, j), h⟩ else 0) +
          (if h : (i, j) ∈ D.cells then v ⟨(i, j), h⟩ else 0)
        by_cases h : (i, j) ∈ D.cells <;> simp [h]
      map_smul' := fun c v ↦ by
        ext i j
        change (if h : (i, j) ∈ D.cells then c * v ⟨(i, j), h⟩ else 0) =
          c * (if h : (i, j) ∈ D.cells then v ⟨(i, j), h⟩ else 0)
        by_cases h : (i, j) ∈ D.cells <;> simp [h]
      invFun := fun A p ↦ A.val p.val.1 p.val.2
      left_inv := fun v ↦ by ext ⟨⟨i, j⟩, h⟩; simp [h]
      right_inv := fun A ↦ by
        ext i j
        by_cases h : (i, j) ∈ D.cells
        · simp [h]
        · simp [h, A.property i j h] }
  rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

end FerrersDiagram

/-- The antidiagonal transpose of an `n × n` matrix, sending `(i, j)` to `A j.rev i.rev`. -/
def antidiagTranspose {R : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  fun i j ↦ A j.rev i.rev

@[simp, grind =] lemma antidiagTranspose_apply {R : Type*} {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    antidiagTranspose A i j = A j.rev i.rev := rfl

@[simp] lemma antidiagTranspose_zero {R : Type*} [Zero R] {n : ℕ} :
    antidiagTranspose (0 : Matrix (Fin n) (Fin n) R) = 0 := rfl

@[simp] lemma antidiagTranspose_antidiagTranspose {R : Type*} {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    antidiagTranspose (antidiagTranspose A) = A := by
  ext i j; simp

/-- Antidiagonal transposition as an `R`-linear equivalence on `Matrix (Fin n) (Fin n) R`. -/
def antidiagTransposeLinearEquiv (R : Type*) [Semiring R] (n : ℕ) :
    Matrix (Fin n) (Fin n) R ≃ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun := antidiagTranspose
  map_add' := fun _ _ ↦ by ext i j; rfl
  map_smul' := fun _ _ ↦ by ext i j; rfl
  invFun := antidiagTranspose
  left_inv := antidiagTranspose_antidiagTranspose
  right_inv := antidiagTranspose_antidiagTranspose

@[simp, grind =] lemma antidiagTransposeLinearEquiv_apply {R : Type*} [Semiring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    antidiagTransposeLinearEquiv R n A = antidiagTranspose A := rfl

@[simp, grind =] lemma antidiagTransposeLinearEquiv_symm_apply {R : Type*} [Semiring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    (antidiagTransposeLinearEquiv R n).symm A = antidiagTranspose A := rfl

/-- Antidiagonal transposition preserves matrix rank over any field. -/
theorem rank_antidiagTranspose {F : Type*} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    (antidiagTranspose A).rank = A.rank := by
  have heq : antidiagTranspose A = (A.submatrix Fin.revPerm Fin.revPerm)ᵀ := by ext i j; rfl
  rw [heq, Matrix.rank_transpose, Matrix.rank_submatrix]

/-- Antidiagonal transposition identifies `D.matrixSpace R` with `D.adjoint.matrixSpace R`. -/
theorem antidiagTranspose_mem_matrixSpace_adjoint_iff {R : Type*} [Semiring R] {n : ℕ}
    (D : FerrersDiagram n) (A : Matrix (Fin n) (Fin n) R) :
    antidiagTranspose A ∈ D.adjoint.matrixSpace R ↔ A ∈ D.matrixSpace R := by
  simp only [FerrersDiagram.mem_matrixSpace_iff, FerrersDiagram.mem_adjoint,
    antidiagTranspose_apply]
  exact ⟨fun h i j hij ↦ by simpa using h j.rev i.rev (by simpa using hij),
    fun h i j hij ↦ h j.rev i.rev hij⟩

/-! ### 3. Deletion Counts, Singleton-like Bound & Etzion--Silberstein Conjecture -/

namespace FerrersDiagram

/-- The number of surviving cells of `D` after deleting the first `d - 1 - j` rows and the last `j`
columns (for `0 ≤ j < d`), given by the sum over the first `n - j` columns of
`max(0, D.colHeight i + j + 1 - d)`. -/
def nuAt {n : ℕ} (D : FerrersDiagram n) (d j : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n - j), (D.colHeight i + j + 1 - d)

/-- Unfolding characterization of `FerrersDiagram.nuAt`. -/
lemma nuAt_def {n : ℕ} (D : FerrersDiagram n) (d j : ℕ) :
    D.nuAt d j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n - j), (D.colHeight i + j + 1 - d) :=
  rfl

/-- The Etzion--Silberstein upper bound `ν_min(D, d)` on the dimension of a Ferrers diagram
rank-metric code in `D` with minimum rank distance at least `d`. -/
def nuMin {n : ℕ} (D : FerrersDiagram n) (d : ℕ) : ℕ :=
  if h : 0 < d then
    (Finset.range d).inf' (Finset.nonempty_range_iff.mpr h.ne') (D.nuAt d)
  else
    D.cells.card

/-- Unfolding characterization of `FerrersDiagram.nuMin` for positive `d`. -/
lemma nuMin_pos_def {n : ℕ} (D : FerrersDiagram n) {d : ℕ} (hd : 0 < d) :
    D.nuMin d = (Finset.range d).inf' (Finset.nonempty_range_iff.mpr hd.ne') (D.nuAt d) := by
  simp [nuMin, hd]

@[simp] lemma nuMin_zero {n : ℕ} (D : FerrersDiagram n) : D.nuMin 0 = D.cells.card := by
  simp [nuMin]

/-- For `j < d`, `D.nuAt d j` counts the cells `(i, k) ∈ D.cells` with
`d - j - 1 ≤ i.val` and `k.val < n - j`. -/
theorem nuAt_eq_card_inter {n : ℕ} (D : FerrersDiagram n) {d j : ℕ} (hj : j < d) :
    D.nuAt d j = (D.cells.filter (fun p ↦ d - j - 1 ≤ p.1.val ∧ p.2.val < n - j)).card := by
  classical
  let S := D.cells.filter (fun p ↦ d - j - 1 ≤ p.1.val ∧ p.2.val < n - j)
  have hpart : S = (Finset.univ.filter (fun k : Fin n ↦ k.val < n - j)).biUnion
      (fun k ↦ S.filter (fun p ↦ p.2 = k)) := by
    ext ⟨i, k⟩
    simp only [S, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hmem, hi, hk⟩ ↦ ⟨k, hk, ⟨hmem, hi, hk⟩, rfl⟩,
      fun ⟨_, _, ⟨hmem, hi, hk⟩, rfl⟩ ↦ ⟨hmem, hi, hk⟩⟩
  rw [show (D.cells.filter (fun p ↦ d - j - 1 ≤ p.1.val ∧ p.2.val < n - j)).card = S.card from rfl,
    hpart, Finset.card_biUnion]
  · rw [nuAt_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k.val < n - j := (Finset.mem_filter.mp hk).2
    have hcard : (S.filter (fun p ↦ p.2 = k)).card =
        (Finset.Ico (d - j - 1) (D.colHeight k)).card := by
      refine Finset.card_bij (fun p _ ↦ p.1.val) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hS, rfl⟩
        rcases Finset.mem_filter.mp hS with ⟨hmem, hi, _⟩
        exact Finset.mem_Ico.mpr ⟨hi, (D.mem_cells_iff_lt_colHeight p.1 p.2).mp hmem⟩
      · intro p hp q hq hpq
        exact Prod.ext (Fin.ext hpq) ((Finset.mem_filter.mp hp).2.trans
          (Finset.mem_filter.mp hq).2.symm)
      · intro m hm
        rcases Finset.mem_Ico.mp hm with ⟨hm1, hm2⟩
        have hm_lt : m < n := lt_of_lt_of_le hm2 (D.colHeight_le k)
        exact ⟨(⟨m, hm_lt⟩, k), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨(D.mem_cells_iff_lt_colHeight ⟨m, hm_lt⟩ k).mpr hm2, hm1, hk'⟩, rfl⟩, rfl⟩
    rw [hcard, Nat.card_Ico]; omega
  · intro k₁ _ k₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)

/-- `D.nuMin d` is at most `D.nuAt d j` for every `j < d`. -/
lemma nuMin_le_nuAt {n : ℕ} (D : FerrersDiagram n) {d j : ℕ} (hj : j < d) :
    D.nuMin d ≤ D.nuAt d j := by
  rw [nuMin_pos_def D (lt_of_le_of_lt (Nat.zero_le j) hj)]
  exact Finset.inf'_le (D.nuAt d) (Finset.mem_range.mpr hj)

/-- For `0 < d`, the minimum `D.nuMin d` is attained at some index `j < d`. -/
lemma exists_nuAt_eq_nuMin {n : ℕ} (D : FerrersDiagram n) {d : ℕ} (hd : 0 < d) :
    ∃ j < d, D.nuAt d j = D.nuMin d := by
  rw [nuMin_pos_def D hd]
  obtain ⟨j, hj, heq⟩ :=
    Finset.exists_mem_eq_inf' (Finset.nonempty_range_iff.mpr hd.ne') (D.nuAt d)
  exact ⟨j, Finset.mem_range.mp hj, heq.symm⟩

/-- For `0 < d`, `k ≤ D.nuMin d` if and only if `k ≤ D.nuAt d j` for all `j < d`. -/
lemma le_nuMin_iff {n : ℕ} (D : FerrersDiagram n) {d k : ℕ} (hd : 0 < d) :
    k ≤ D.nuMin d ↔ ∀ j < d, k ≤ D.nuAt d j := by
  rw [nuMin_pos_def D hd, Finset.le_inf'_iff]
  simp only [Finset.mem_range]

@[simp] lemma nuMin_one {n : ℕ} (D : FerrersDiagram n) : D.nuMin 1 = D.cells.card := by
  have h0 : D.nuAt 1 0 = D.cells.card := by
    rw [nuAt_def]
    simp only [Nat.sub_zero, Fin.is_lt, Finset.filter_true, add_zero, Nat.add_sub_cancel]
    exact D.card_eq_sum_colHeight.symm
  refine le_antisymm ((nuMin_le_nuAt D Nat.zero_lt_one).trans_eq h0)
    ((le_nuMin_iff D Nat.zero_lt_one).mpr fun j hj ↦ ?_)
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  exact h0.ge

@[simp] lemma nuMin_empty (n d : ℕ) : (empty n).nuMin d = 0 := by
  by_cases hd : 0 < d
  · exact Nat.eq_zero_of_le_zero ((nuMin_le_nuAt (empty n) hd).trans_eq
      (Finset.sum_eq_zero fun i _ ↦ by simp; omega))
  · obtain rfl : d = 0 := by omega
    simp

/-- For the full `n × n` diagram and `1 ≤ d ≤ n`, `nuMin` recovers the classic Singleton bound
`n * (n - d + 1)`. -/
theorem nuMin_full {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    (full n).nuMin d = n * (n - d + 1) := by
  have hnuAt : ∀ j < d, (full n).nuAt d j = (n - j) * (n + j + 1 - d) := fun j _ ↦ by
    rw [nuAt_def]
    simp only [colHeight_full, Finset.sum_const, smul_eq_mul, card_fin_filter_lt (Nat.sub_le n j)]
  refine le_antisymm ?_ ((le_nuMin_iff (full n) hd).mpr fun j hj ↦ ?_)
  · calc (full n).nuMin d ≤ (full n).nuAt d 0 := nuMin_le_nuAt (full n) hd
      _ = n * (n - d + 1) := by rw [hnuAt 0 hd, Nat.sub_zero]; congr 1; omega
  · rw [hnuAt j hj]
    have hdiff : n * (n - d + 1) + j * (d - 1 - j) = (n - j) * (n + j + 1 - d) := by
      zify [hd, hdn, show j ≤ n by omega, show j ≤ d - 1 by omega, show d ≤ n + j + 1 by omega]
      ring
    omega

/-- For the upper-triangular diagram of order `n` and `1 ≤ d ≤ n`,
`(upperTriangular n).nuMin d = (n - d + 1) * (n - d + 2) / 2`. -/
theorem nuMin_upperTriangular {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    (upperTriangular n).nuMin d = (n - d + 1) * (n - d + 2) / 2 := by
  have hconst : ∀ j < d, (upperTriangular n).nuAt d j = (n - d + 1) * (n - d + 2) / 2 := by
    intro j hj
    rw [nuAt_def]
    have hsum1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n - j),
        ((upperTriangular n).colHeight i + j + 1 - d) =
        ∑ m ∈ Finset.range (n - j), (m + j + 2 - d) := by
      refine Finset.sum_bij (fun i _ ↦ i.val)
        (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩, by simpa using hm, rfl⟩)
        (fun i _ ↦ by simp only [colHeight_upperTriangular]; omega)
    rw [hsum1]
    set M := n - d + 1
    have hsum2 : ∑ m ∈ Finset.range (n - j), (m + j + 2 - d) = ∑ r ∈ Finset.range (M + 1), r := by
      rw [show n - j = (d - 1 - j) + M by omega, Finset.sum_range_add,
        Finset.sum_eq_zero fun x hx ↦ by have := Finset.mem_range.mp hx; omega, zero_add]
      rw [Finset.sum_congr rfl fun x _ ↦ show d - 1 - j + x + j + 2 - d = x + 1 by omega]
      symm; rw [Finset.sum_range_succ', add_zero]
    rw [hsum2, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]
  exact le_antisymm ((nuMin_le_nuAt (upperTriangular n) hd).trans_eq (hconst 0 hd))
    ((le_nuMin_iff (upperTriangular n) hd).mpr fun j hj ↦ (hconst j hj).ge)

/-- Binomial form of `nuMin_upperTriangular`:
`(upperTriangular n).nuMin d = Nat.choose (n - d + 2) 2`. -/
theorem nuMin_upperTriangular_eq_choose {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    (upperTriangular n).nuMin d = Nat.choose (n - d + 2) 2 := by
  rw [nuMin_upperTriangular hd hdn, Nat.choose_two_right,
    show n - d + 2 - 1 = n - d + 1 by omega, mul_comm]

/-- Adjoint duality for deletion counts: `D.adjoint.nuAt d j = D.nuAt d (d - 1 - j)` for `j < d`. -/
theorem nuAt_adjoint {n : ℕ} (D : FerrersDiagram n) {d j : ℕ} (hj : j < d) :
    D.adjoint.nuAt d j = D.nuAt d (d - 1 - j) := by
  have hj' : d - 1 - j < d := by omega
  rw [nuAt_eq_card_inter D.adjoint hj, nuAt_eq_card_inter D hj']
  refine Finset.card_bij (fun p _ ↦ (p.2.rev, p.1.rev)) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hmem, hp1, hp2⟩
    refine Finset.mem_filter.mpr ⟨(mem_adjoint D p.1 p.2).mp hmem, ?_, ?_⟩ <;>
      · simp only [Fin.val_rev]; omega
  · intro _ _ _ _ hpq
    simp only [Prod.mk.injEq, Fin.rev_inj] at hpq
    exact Prod.ext hpq.2 hpq.1
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hmem, hq1, hq2⟩
    refine ⟨(q.2.rev, q.1.rev), Finset.mem_filter.mpr
      ⟨by simpa [mem_adjoint] using hmem, ?_, ?_⟩, by simp⟩ <;>
      · simp only [Fin.val_rev]; omega

/-- Adjoint invariance of `FerrersDiagram.nuMin`. -/
@[simp] theorem nuMin_adjoint {n : ℕ} (D : FerrersDiagram n) (d : ℕ) :
    D.adjoint.nuMin d = D.nuMin d := by
  by_cases hd : 0 < d
  · refine le_antisymm ((le_nuMin_iff D hd).mpr fun j hj ↦ ?_)
      ((le_nuMin_iff D.adjoint hd).mpr fun j hj ↦ ?_)
    · have hj' : d - 1 - j < d := by omega
      calc D.adjoint.nuMin d ≤ D.adjoint.nuAt d (d - 1 - j) := nuMin_le_nuAt D.adjoint hj'
        _ = D.nuAt d j := by rw [nuAt_adjoint D hj', show d - 1 - (d - 1 - j) = j by omega]
    · exact (nuMin_le_nuAt D (by omega : d - 1 - j < d)).trans_eq (nuAt_adjoint D hj).symm
  · obtain rfl : d = 0 := by omega
    simp

/-- Whenever `1 ≤ d` and `D.nuMin d > 0`, increasing the distance by `1` strictly decreases
`nuMin`. -/
theorem nuMin_succ_lt {n : ℕ} (D : FerrersDiagram n) {d : ℕ} (hd : 1 ≤ d)
    (hpos : 0 < D.nuMin d) : D.nuMin (d + 1) < D.nuMin d := by
  obtain ⟨j, hj, hmin⟩ := exists_nuAt_eq_nuMin D hd
  have hnuAt_pos : 0 < D.nuAt d j := hmin.symm ▸ hpos
  have hle : D.nuMin (d + 1) ≤ D.nuAt (d + 1) j := nuMin_le_nuAt D (Nat.lt_succ_of_lt hj)
  have hex : ∃ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n - j),
      0 < D.colHeight i + j + 1 - d := by
    by_contra hall; push Not at hall
    have : D.nuAt d j = 0 := Finset.sum_eq_zero fun i hi ↦ Nat.eq_zero_of_le_zero (hall i hi)
    omega
  obtain ⟨i₀, hi₀, hi₀_pos⟩ := hex
  have hlt : D.nuAt (d + 1) j < D.nuAt d j :=
    Finset.sum_lt_sum (fun i _ ↦ by omega) ⟨i₀, hi₀, by omega⟩
  omega

end FerrersDiagram

/-! #### Ferrers diagram rank-metric codes and the Singleton-like bound -/

/-- A linear subspace `C ≤ M_n(F)` is a *Ferrers diagram rank-metric code* with parameters
`(D, k, d)` if `C ≤ D.matrixSpace F`, `Module.finrank F C = k`, every nonzero matrix in `C` has
rank at least `d`, and whenever `k ≠ 0` some nonzero matrix in `C` attains rank `d`. -/
def IsFerrersCode (F : Type*) [Field F] {n : ℕ} (D : FerrersDiagram n) (k d : ℕ)
    (C : Submodule F (Matrix (Fin n) (Fin n) F)) : Prop :=
  C ≤ D.matrixSpace F ∧ Module.finrank F C = k ∧
    (∀ A ∈ C, A ≠ 0 → d ≤ A.rank) ∧ (k ≠ 0 → ∃ A ∈ C, A ≠ 0 ∧ A.rank = d)

@[simp, grind =] lemma isFerrersCode_iff {F : Type*} [Field F] {n : ℕ} {D : FerrersDiagram n}
    {k d : ℕ} {C : Submodule F (Matrix (Fin n) (Fin n) F)} :
    IsFerrersCode F D k d C ↔
      C ≤ D.matrixSpace F ∧ Module.finrank F C = k ∧
        (∀ A ∈ C, A ≠ 0 → d ≤ A.rank) ∧ (k ≠ 0 → ∃ A ∈ C, A ≠ 0 ∧ A.rank = d) := Iff.rfl

/-- A *Maximum Ferrers Diagram (MFD) code* for `(D, d)` is a Ferrers diagram rank-metric code
attaining the Etzion--Silberstein upper bound `k = D.nuMin d`. -/
def IsMFDCode (F : Type*) [Field F] {n : ℕ} (D : FerrersDiagram n) (d : ℕ)
    (C : Submodule F (Matrix (Fin n) (Fin n) F)) : Prop :=
  IsFerrersCode F D (D.nuMin d) d C

@[simp, grind =] lemma isMFDCode_iff {F : Type*} [Field F] {n : ℕ} {D : FerrersDiagram n}
    {d : ℕ} {C : Submodule F (Matrix (Fin n) (Fin n) F)} :
    IsMFDCode F D d C ↔ IsFerrersCode F D (D.nuMin d) d C := Iff.rfl

private lemma rank_le_card_support_cols {F : Type*} [Field F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (cols : Finset (Fin n))
    (hzero : ∀ j : Fin n, j ∉ cols → M.col j = 0) : M.rank ≤ cols.card := by
  have hsub : Submodule.span F (Set.range M.col) ≤
      Submodule.span F (Set.range (fun j : cols ↦ M.col j.val)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : j ∈ cols
    · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    · rw [hzero j hj]; exact Submodule.zero_mem _
  calc M.rank = Module.finrank F (Submodule.span F (Set.range M.col)) :=
        Matrix.finrank_span_range_col M
    _ ≤ Module.finrank F (Submodule.span F (Set.range (fun j : cols ↦ M.col j.val))) :=
        Submodule.finrank_mono hsub
    _ ≤ Fintype.card cols := finrank_range_le_card (fun j : cols ↦ M.col j.val)
    _ = cols.card := Fintype.card_coe cols

private lemma rank_le_card_support_rows {F : Type*} [Field F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (rows : Finset (Fin n))
    (hzero : ∀ i : Fin n, i ∉ rows → M.row i = 0) : M.rank ≤ rows.card := by
  rw [← Matrix.rank_transpose]
  exact rank_le_card_support_cols Mᵀ rows fun i hi ↦ by ext j; exact congr_fun (hzero i hi) j

private lemma rank_add_le_rank_add_rank {F : Type*} [Field F] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) F) : (A + B).rank ≤ A.rank + B.rank := by
  have hsub : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    have hadd : (A + B).mulVecLin v = A.mulVecLin v + B.mulVecLin v := by simp
    rw [hadd]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have hmono := Submodule.finrank_mono hsub
  rw [Matrix.finrank_range_mulVecLin] at hmono
  rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin] at hsup
  omega

/-- **Etzion--Silberstein Singleton-like bound**: for any field `F`, Ferrers diagram `D` of order
`n`, distance `d ≥ 1`, and subspace `C ≤ D.matrixSpace F` whose nonzero matrices all have rank at
least `d`, the dimension of `C` satisfies `Module.finrank F C ≤ D.nuMin d`. -/
theorem finrank_le_nuMin {F : Type*} [Field F] {n : ℕ} (D : FerrersDiagram n) {d : ℕ}
    (hd : 1 ≤ d) {C : Submodule F (Matrix (Fin n) (Fin n) F)}
    (hC : C ≤ D.matrixSpace F) (hrank : ∀ A ∈ C, A ≠ 0 → d ≤ A.rank) :
    Module.finrank F C ≤ D.nuMin d := by
  rw [FerrersDiagram.le_nuMin_iff D hd]
  intro j hj
  let S : Finset (Fin n × Fin n) :=
    D.cells.filter (fun p ↦ d - j - 1 ≤ p.1.val ∧ p.2.val < n - j)
  let π : C →ₗ[F] (S → F) :=
    { toFun := fun A p ↦ A.val p.val.1 p.val.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective π := by
    rw [injective_iff_map_eq_zero]
    intro ⟨A, hAC⟩ hπ
    apply Subtype.ext
    by_contra hAne
    have hA_zero : ∀ i j' : Fin n, d - j - 1 ≤ i.val → j'.val < n - j → A i j' = 0 := by
      intro i j' hi hj'
      by_cases hmem : (i, j') ∈ D.cells
      · exact congr_fun hπ ⟨(i, j'), Finset.mem_filter.mpr ⟨hmem, hi, hj'⟩⟩
      · exact hC hAC i j' hmem
    let A₁ : Matrix (Fin n) (Fin n) F := fun i j' ↦ if i.val < d - j - 1 then A i j' else 0
    let A₂ : Matrix (Fin n) (Fin n) F := A - A₁
    have hA_eq : A = A₁ + A₂ := (add_sub_cancel A₁ A).symm
    let rows : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < d - j - 1)
    have hA1_rank : A₁.rank ≤ d - j - 1 := by
      have h1 : A₁.rank ≤ rows.card := rank_le_card_support_rows A₁ rows fun i hi ↦ by
        ext j'
        have hi' : ¬ i.val < d - j - 1 := by simpa [rows] using hi
        change A₁ i j' = 0; simp [A₁, hi']
      have h2 : rows.card ≤ d - j - 1 := by
        refine (Finset.card_le_card_of_injOn (fun i : Fin n ↦ i.val) ?_ ?_).trans_eq
          (Finset.card_range (d - j - 1))
        · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro a _ b _ hab; exact Fin.ext hab
      exact h1.trans h2
    let cols : Finset (Fin n) := Finset.univ.filter (fun j' : Fin n ↦ n - j ≤ j'.val)
    have hA2_rank : A₂.rank ≤ j := by
      have h1 : A₂.rank ≤ cols.card := rank_le_card_support_cols A₂ cols fun j' hj' ↦ by
        ext i
        have hj_lt : j'.val < n - j := by
          have : ¬ n - j ≤ j'.val := by simpa [cols] using hj'
          omega
        change A i j' - A₁ i j' = 0
        by_cases hi : i.val < d - j - 1
        · simp [A₁, hi]
        · simp [A₁, hi, hA_zero i j' (by omega) hj_lt]
      have h2 : cols.card ≤ j := by
        refine (Finset.card_le_card_of_injOn (fun j' : Fin n ↦ j'.val - (n - j)) ?_ ?_).trans_eq
          (Finset.card_range j)
        · intro j' hj'
          have hj1 : n - j ≤ j'.val := (Finset.mem_filter.mp hj').2
          have hj2 : j'.val < n := j'.isLt
          exact Finset.mem_range.mpr (by dsimp only; omega)
        · intro a ha b hb hab
          have ha1 : n - j ≤ a.val := (Finset.mem_filter.mp ha).2
          have hb1 : n - j ≤ b.val := (Finset.mem_filter.mp hb).2
          have hab' : a.val - (n - j) = b.val - (n - j) := hab
          exact Fin.ext (by omega)
      exact h1.trans h2
    have hA_le : A.rank ≤ A₁.rank + A₂.rank := by
      rw [hA_eq]; exact rank_add_le_rank_add_rank A₁ A₂
    have hA_ge : d ≤ A.rank := hrank A hAC hAne
    omega
  calc Module.finrank F C ≤ Module.finrank F (S → F) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = Fintype.card S := Module.finrank_fintype_fun_eq_card F
    _ = S.card := Fintype.card_coe S
    _ = D.nuAt d j := (FerrersDiagram.nuAt_eq_card_inter D hj).symm

/-- Corollary of the Singleton-like bound for a Ferrers diagram code `IsFerrersCode F D k d C`. -/
theorem IsFerrersCode.le_nuMin {F : Type*} [Field F] {n : ℕ} {D : FerrersDiagram n} {k d : ℕ}
    {C : Submodule F (Matrix (Fin n) (Fin n) F)} (hd : 1 ≤ d) (hC : IsFerrersCode F D k d C) :
    k ≤ D.nuMin d :=
  hC.2.1 ▸ finrank_le_nuMin D hd hC.1 hC.2.2.1

/-- For `1 ≤ d`, a subspace `C ≤ D.matrixSpace F` of dimension `D.nuMin d` whose nonzero matrices
have rank at least `d` automatically attains rank `d` (whenever `D.nuMin d ≠ 0`), hence is an MFD
code. -/
theorem isMFDCode_iff_rank_ge {F : Type*} [Field F] {n : ℕ} {D : FerrersDiagram n} {d : ℕ}
    (hd : 1 ≤ d) {C : Submodule F (Matrix (Fin n) (Fin n) F)} :
    IsMFDCode F D d C ↔
      C ≤ D.matrixSpace F ∧ Module.finrank F C = D.nuMin d ∧ ∀ A ∈ C, A ≠ 0 → d ≤ A.rank := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩,
    fun ⟨hsub, hdim, hrank⟩ ↦ ⟨hsub, hdim, hrank, fun hne ↦ ?_⟩⟩
  by_contra hno; push Not at hno
  have hle : Module.finrank F C ≤ D.nuMin (d + 1) :=
    finrank_le_nuMin D (Nat.le_succ_of_le hd) hsub fun A hAC hA0 ↦ by
      have := hrank A hAC hA0; have := hno A hAC hA0; omega
  have hlt : D.nuMin (d + 1) < D.nuMin d :=
    FerrersDiagram.nuMin_succ_lt D hd (Nat.pos_of_ne_zero hne)
  omega

/-- Antidiagonal transposition maps a `(D, k, d)` Ferrers diagram code to a `(D.adjoint, k, d)`
Ferrers diagram code. -/
theorem IsFerrersCode.adjoint_map {F : Type*} [Field F] {n : ℕ} {D : FerrersDiagram n} {k d : ℕ}
    {C : Submodule F (Matrix (Fin n) (Fin n) F)} (hC : IsFerrersCode F D k d C) :
    IsFerrersCode F D.adjoint k d (C.map (antidiagTransposeLinearEquiv F n).toLinearMap) := by
  refine ⟨?_, by rw [LinearEquiv.finrank_map_eq, hC.2.1], ?_, ?_⟩
  · rintro _ ⟨A, hAC, rfl⟩
    exact (antidiagTranspose_mem_matrixSpace_adjoint_iff D A).mpr (hC.1 hAC)
  · rintro _ ⟨A, hAC, rfl⟩ hne
    simpa [rank_antidiagTranspose] using hC.2.2.1 A hAC (fun h ↦ hne (by simp [h]))
  · intro hk
    obtain ⟨A, hAC, hA0, hr⟩ := hC.2.2.2 hk
    refine ⟨antidiagTranspose A, ⟨A, hAC, rfl⟩,
      fun h ↦ hA0 (by simpa using congrArg antidiagTranspose h),
      by simpa [rank_antidiagTranspose] using hr⟩

/-- Antidiagonal transposition preserves MFD codes (transporting `D` to `D.adjoint`). -/
theorem IsMFDCode.adjoint_map {F : Type*} [Field F] {n : ℕ} {D : FerrersDiagram n} {d : ℕ}
    {C : Submodule F (Matrix (Fin n) (Fin n) F)} (hC : IsMFDCode F D d C) :
    IsMFDCode F D.adjoint d (C.map (antidiagTransposeLinearEquiv F n).toLinearMap) := by
  rw [isMFDCode_iff, FerrersDiagram.nuMin_adjoint]
  exact IsFerrersCode.adjoint_map hC

/-! #### The Etzion--Silberstein Conjecture -/

/-- Object-wise Etzion--Silberstein predicate: there exists an MFD code over `F` for the Ferrers
diagram `D` and minimum rank distance `d`. -/
def EtzionSilbersteinConjectureFor (F : Type*) [Field F] {n : ℕ} (D : FerrersDiagram n)
    (d : ℕ) : Prop :=
  ∃ C : Submodule F (Matrix (Fin n) (Fin n) F), IsMFDCode F D d C

@[simp, grind =] lemma etzionSilbersteinConjectureFor_iff {F : Type*} [Field F] {n : ℕ}
    {D : FerrersDiagram n} {d : ℕ} :
    EtzionSilbersteinConjectureFor F D d ↔
      ∃ C : Submodule F (Matrix (Fin n) (Fin n) F), IsMFDCode F D d C := Iff.rfl

/-- **Etzion--Silberstein Conjecture (2009)**: for every finite field `F`, every order `n`, every
Ferrers diagram `D` of order `n`, and every `1 ≤ d ≤ n`, there exists an MFD code over `F` for
`(D, d)`. -/
def EtzionSilbersteinConjecture : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (n : ℕ) (D : FerrersDiagram n) (d : ℕ),
    1 ≤ d → d ≤ n → EtzionSilbersteinConjectureFor F D d

/-- Unfolding characterization of `RankMetric.EtzionSilbersteinConjecture`. -/
lemma etzionSilbersteinConjecture_def :
    EtzionSilbersteinConjecture ↔
      ∀ (F : Type) [Field F] [Finite F] (n : ℕ) (D : FerrersDiagram n) (d : ℕ),
        1 ≤ d → d ≤ n → EtzionSilbersteinConjectureFor F D d := Iff.rfl

/-- The Etzion--Silberstein conjecture for `D.adjoint` is equivalent to the conjecture for `D`. -/
theorem etzionSilbersteinConjectureFor_adjoint_iff {F : Type*} [Field F] {n : ℕ}
    (D : FerrersDiagram n) (d : ℕ) :
    EtzionSilbersteinConjectureFor F D.adjoint d ↔ EtzionSilbersteinConjectureFor F D d := by
  refine ⟨fun ⟨C, hC⟩ ↦ ?_, fun ⟨C, hC⟩ ↦ ⟨_, hC.adjoint_map⟩⟩
  have h := hC.adjoint_map
  rw [FerrersDiagram.adjoint_adjoint] at h
  exact ⟨_, h⟩

/-- Unconditional base case `D.nuMin d = 0`: the zero subspace `⊥` is an MFD code. -/
theorem etzionSilbersteinConjectureFor_of_nuMin_eq_zero (F : Type*) [Field F] {n : ℕ}
    (D : FerrersDiagram n) {d : ℕ} (h0 : D.nuMin d = 0) :
    EtzionSilbersteinConjectureFor F D d := by
  refine ⟨⊥, ?_⟩
  rw [isMFDCode_iff, h0, isFerrersCode_iff]
  exact ⟨bot_le, finrank_bot F _, fun A hA hne ↦ (hne ((Submodule.mem_bot F).mp hA)).elim,
    fun h ↦ (h rfl).elim⟩

/-- Unconditional base case `d = 1`: for any field `F` and any Ferrers diagram `D`,
`D.matrixSpace F` itself is an MFD code for `(D, 1)`. -/
theorem etzionSilbersteinConjectureFor_one (F : Type*) [Field F] {n : ℕ}
    (D : FerrersDiagram n) : EtzionSilbersteinConjectureFor F D 1 := by
  refine ⟨D.matrixSpace F, ?_⟩
  rw [isMFDCode_iff_rank_ge le_rfl]
  refine ⟨le_rfl, by rw [FerrersDiagram.finrank_matrixSpace, FerrersDiagram.nuMin_one],
    fun A _ hne ↦ ?_⟩
  by_contra hlt
  have hr0 : A.rank = 0 := by omega
  apply hne; ext i j
  have hcol : A.mulVec (Pi.single j (1 : F)) = 0 :=
    (Submodule.mem_bot F).mp
      ((Submodule.finrank_eq_zero.mp (Matrix.finrank_range_mulVecLin A ▸ hr0)) ▸
        ⟨Pi.single j (1 : F), rfl⟩)
  simpa [Matrix.mulVec_single] using congr_fun hcol i

/-! ### 4. Skew-Polynomial Kernel Bound (Gow--Quinlan / Delsarte) & Matrix Rank Bound -/

/-- The `F`-linear evaluation operator on `L` associated to a skew polynomial
`∑_{i < k} a_i σ^i`, where `σ : L ≃ₐ[F] L` is an `F`-algebra automorphism of `L`. -/
def skewPolyEval (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) {k : ℕ} (a : Fin k → L) : Module.End F L :=
  ∑ i : Fin k, (LinearMap.mulLeft F (a i)).comp (σ ^ i.val).toLinearMap

/-- Unfolding characterization of `RankMetric.skewPolyEval`. -/
lemma skewPolyEval_def (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) {k : ℕ} (a : Fin k → L) :
    skewPolyEval F σ a =
      ∑ i : Fin k, (LinearMap.mulLeft F (a i)).comp (σ ^ i.val).toLinearMap := rfl

@[simp, grind =] lemma skewPolyEval_apply (F : Type*) {L : Type*} [Field F] [Field L]
    [Algebra F L] (σ : L ≃ₐ[F] L) {k : ℕ} (a : Fin k → L) (x : L) :
    skewPolyEval F σ a x = ∑ i : Fin k, a i * (σ ^ i.val) x := by
  simp [skewPolyEval_def]

private lemma skewPolyEval_right_factor {F L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) {k : ℕ} (a : Fin (k + 1) → L) (y : L) (hy : y ≠ 0) :
    let β : L := σ y / y
    let g : Module.End F L := σ.toLinearMap - LinearMap.mulLeft F β
    let b : Fin k → L := fun i ↦
      ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ i.val < j.val),
        a j * ((σ ^ j.val) y / (σ ^ (i.val + 1)) y)
    ∀ x : L,
      skewPolyEval F σ a x =
        skewPolyEval F σ b (g x) + skewPolyEval F σ a y * (x / y) := by
  intro β g b x
  have hσpow_ne : ∀ m : ℕ, (σ ^ m) y ≠ 0 := fun m h0 ↦
    hy ((σ ^ m).injective (h0.trans (map_zero (σ ^ m)).symm))
  have hgx : g x = σ x - (σ y / y) * x := by simp [g, β]
  have hterm : ∀ j : Fin (k + 1),
      (σ ^ j.val) x - ((σ ^ j.val) y / y) * x =
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < j.val),
          ((σ ^ j.val) y / (σ ^ (i.val + 1)) y) * (σ ^ i.val) (g x) := by
    intro ⟨m, hm⟩
    induction m with
    | zero => simp [div_self hy]
    | succ m ih =>
      have hm_lt : m < k := Nat.lt_of_succ_lt_succ hm
      have hsplit : Finset.univ.filter (fun i : Fin k ↦ i.val < m + 1) =
          insert ⟨m, hm_lt⟩ (Finset.univ.filter (fun i : Fin k ↦ i.val < m)) := by
        ext ⟨r, hr⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.mk.injEq]
        omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hrec : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < m),
          ((σ ^ (m + 1)) y / (σ ^ (i.val + 1)) y) * (σ ^ i.val) (g x) =
          ((σ ^ (m + 1)) y / (σ ^ m) y) *
            ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < m),
              ((σ ^ m) y / (σ ^ (i.val + 1)) y) * (σ ^ i.val) (g x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hmy := hσpow_ne m; have hiy := hσpow_ne (i.val + 1)
        field_simp [hmy, hiy]
      rw [hrec, ← ih (Nat.lt_of_succ_lt hm)]
      have hpow_succ : ∀ z : L, (σ ^ (m + 1)) z = (σ ^ m) (σ z) := fun z ↦ by
        rw [pow_succ, AlgEquiv.mul_apply]
      have hgx_m : (σ ^ m) (g x) = (σ ^ (m + 1)) x - ((σ ^ (m + 1)) y / (σ ^ m) y) * (σ ^ m) x := by
        rw [hgx, map_sub, map_mul, map_div₀, hpow_succ x, hpow_succ y]
      rw [hgx_m]
      have hmy := hσpow_ne m; have hmy1 := hσpow_ne (m + 1)
      field_simp [hy, hmy, hmy1]; ring
  have h1 : skewPolyEval F σ a x - skewPolyEval F σ a y * (x / y) =
      ∑ j : Fin (k + 1), a j * ((σ ^ j.val) x - ((σ ^ j.val) y / y) * x) := by
    simp only [skewPolyEval_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hy]
  have h2 : skewPolyEval F σ b (g x) =
      ∑ j : Fin (k + 1), a j * ((σ ^ j.val) x - ((σ ^ j.val) y / y) * x) := by
    simp only [skewPolyEval_apply, b, Finset.sum_mul]
    calc ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ i.val < j.val),
            a j * ((σ ^ j.val) y / (σ ^ (i.val + 1)) y) * (σ ^ i.val) (g x)
        = ∑ i : Fin k, ∑ j : Fin (k + 1), if i.val < j.val then
            a j * ((σ ^ j.val) y / (σ ^ (i.val + 1)) y) * (σ ^ i.val) (g x) else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_filter _ _
      _ = ∑ j : Fin (k + 1), ∑ i : Fin k, if i.val < j.val then
            a j * ((σ ^ j.val) y / (σ ^ (i.val + 1)) y) * (σ ^ i.val) (g x) else 0 :=
          Finset.sum_comm
      _ = ∑ j : Fin (k + 1), a j *
            ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < j.val),
              ((σ ^ j.val) y / (σ ^ (i.val + 1)) y) * (σ ^ i.val) (g x) :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [← Finset.sum_filter, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ j : Fin (k + 1), a j * ((σ ^ j.val) x - ((σ ^ j.val) y / y) * x) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hterm j]
  linear_combination h1 - h2

private lemma finrank_ker_first_order_le_one {F L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L)
    (hfix : ∀ x : L, σ x = x → x ∈ Set.range (algebraMap F L)) (y : L) (hy : y ≠ 0) :
    Module.finrank F (LinearMap.ker (σ.toLinearMap - LinearMap.mulLeft F (σ y / y))) ≤ 1 := by
  let g : Module.End F L := σ.toLinearMap - LinearMap.mulLeft F (σ y / y)
  have hsub : LinearMap.ker g ≤ Submodule.span F ({y} : Set L) := by
    intro x hx
    have hσx : σ x = (σ y / y) * x := sub_eq_zero.mp (by simpa [g] using LinearMap.mem_ker.mp hx)
    have hinv : σ (x / y) = x / y := by
      rw [map_div₀, hσx]
      have hσy : σ y ≠ 0 := fun h0 ↦ hy (σ.injective (h0.trans (map_zero σ).symm))
      field_simp [hy, hσy]
    obtain ⟨c, hc⟩ := hfix (x / y) hinv
    have hxy : x = c • y := by rw [Algebra.smul_def, hc]; field_simp [hy]
    rw [hxy]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton y))
  calc Module.finrank F (LinearMap.ker g)
      ≤ Module.finrank F (Submodule.span F ({y} : Set L)) := Submodule.finrank_mono hsub
    _ = 1 := finrank_span_singleton hy

/-- **Gow--Quinlan / Delsarte skew-polynomial kernel bound (monic/nonzero-top form)**: if `σ` is an
`F`-automorphism of a finite extension `L/F` whose fixed field is `F`, and `a : Fin (k + 1) → L`
has nonzero top coefficient `a ⟨k, _⟩ ≠ 0`, then `dim_F ker(skewPolyEval F σ a) ≤ k`. -/
theorem finrank_ker_skewPolyEval_le_of_last_ne_zero {F L : Type*} [Field F] [Field L]
    [Algebra F L] [FiniteDimensional F L] (σ : L ≃ₐ[F] L)
    (hfix : ∀ x : L, σ x = x → x ∈ Set.range (algebraMap F L)) :
    ∀ {k : ℕ} (a : Fin (k + 1) → L), a ⟨k, Nat.lt_succ_self k⟩ ≠ 0 →
      Module.finrank F (LinearMap.ker (skewPolyEval F σ a)) ≤ k
  | 0, a, ha => by
    have hker : LinearMap.ker (skewPolyEval F σ a) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker, skewPolyEval_apply, Fin.sum_univ_one] at hx
      simp only [Fin.val_zero, pow_zero, AlgEquiv.one_apply] at hx
      exact (mul_eq_zero.mp hx).resolve_left ha
    rw [hker, finrank_bot]
  | k + 1, a, ha => by
    by_cases hbot : LinearMap.ker (skewPolyEval F σ a) = ⊥
    · rw [hbot, finrank_bot]; exact Nat.zero_le _
    · obtain ⟨y, hy_ker, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hy_eval : skewPolyEval F σ a y = 0 := LinearMap.mem_ker.mp hy_ker
      let g : Module.End F L := σ.toLinearMap - LinearMap.mulLeft F (σ y / y)
      let b : Fin (k + 1) → L := fun i ↦
        ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) ↦ i.val < j.val),
          a j * ((σ ^ j.val) y / (σ ^ (i.val + 1)) y)
      have hfactor : skewPolyEval F σ a = (skewPolyEval F σ b).comp g := by
        ext x
        have h := skewPolyEval_right_factor σ a y hy0 x
        simp only [LinearMap.comp_apply]
        rw [h, hy_eval, zero_mul, add_zero]
      have hb_top : b ⟨k, Nat.lt_succ_self k⟩ ≠ 0 := by
        have hfilt : Finset.univ.filter (fun j : Fin (k + 2) ↦ k < j.val) =
            {⟨k + 1, Nat.lt_succ_self (k + 1)⟩} := by
          ext ⟨j, hj⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.mk.injEq]
          omega
        have hval : b ⟨k, Nat.lt_succ_self k⟩ =
            a ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ *
              ((σ ^ (k + 1)) y / (σ ^ (k + 1)) y) := by
          simp only [b, hfilt, Finset.sum_singleton]
        have hσy : (σ ^ (k + 1)) y ≠ 0 := fun h0 ↦
          hy0 ((σ ^ (k + 1)).injective (h0.trans (map_zero (σ ^ (k + 1))).symm))
        rw [hval, div_self hσy, mul_one]
        exact ha
      have hih := finrank_ker_skewPolyEval_le_of_last_ne_zero σ hfix b hb_top
      have hker_g : Module.finrank F (LinearMap.ker g) ≤ 1 :=
        finrank_ker_first_order_le_one σ hfix y hy0
      have hcomp : Module.finrank F (LinearMap.ker ((skewPolyEval F σ b).comp g)) ≤
          Module.finrank F (LinearMap.ker g) +
            Module.finrank F (LinearMap.ker (skewPolyEval F σ b)) := by
        let gK : LinearMap.ker ((skewPolyEval F σ b).comp g) →ₗ[F]
            LinearMap.ker (skewPolyEval F σ b) :=
          { toFun := fun x ↦ ⟨g x.val, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.property)⟩
            map_add' := fun _ _ ↦ by ext; simp
            map_smul' := fun _ _ ↦ by ext; simp }
        have hker_gK :
            Module.finrank F (LinearMap.ker gK) ≤ Module.finrank F (LinearMap.ker g) := by
          let ι : LinearMap.ker gK →ₗ[F] LinearMap.ker g :=
            { toFun := fun x ↦ ⟨x.val.val, LinearMap.mem_ker.mpr (congrArg Subtype.val
                (LinearMap.mem_ker.mp x.property))⟩
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          have hι : Function.Injective ι := by
            intro u v h
            have hval : (ι u : L) = (ι v : L) := congrArg (fun z : LinearMap.ker g ↦ z.val) h
            exact Subtype.ext (Subtype.ext hval)
          exact LinearMap.finrank_le_finrank_of_injective hι
        have hrn := LinearMap.finrank_range_add_finrank_ker gK
        have hrange : Module.finrank F (LinearMap.range gK) ≤
            Module.finrank F (LinearMap.ker (skewPolyEval F σ b)) :=
          Submodule.finrank_le (LinearMap.range gK)
        omega
      rw [hfactor]; omega

/-- **Gow--Quinlan / Delsarte skew-polynomial kernel bound (general form)**: if `σ` is an
`F`-automorphism of a finite extension `L/F` whose fixed field is `F`, and `a : Fin (k + 1) → L`
defines a nonzero operator `skewPolyEval F σ a ≠ 0`, then
`Module.finrank F (LinearMap.ker (skewPolyEval F σ a)) ≤ k`. -/
theorem finrank_ker_skewPolyEval_le {F L : Type*} [Field F] [Field L]
    [Algebra F L] [FiniteDimensional F L] (σ : L ≃ₐ[F] L)
    (hfix : ∀ x : L, σ x = x → x ∈ Set.range (algebraMap F L))
    {k : ℕ} (a : Fin (k + 1) → L) (hne : skewPolyEval F σ a ≠ 0) :
    Module.finrank F (LinearMap.ker (skewPolyEval F σ a)) ≤ k := by
  classical
  have hne_coeff : ∃ i : Fin (k + 1), a i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (by ext x; simp [hall])
  let S : Finset (Fin (k + 1)) := Finset.univ.filter (fun i : Fin (k + 1) ↦ a i ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hne_coeff
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let m : Fin (k + 1) := S.max' hS
  have hm_ne : a m ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hm_max : ∀ i : Fin (k + 1), m < i → a i = 0 := fun i hi ↦ by
    by_contra hai
    exact not_lt_of_ge (Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩)) hi
  let a' : Fin (m.val + 1) → L := fun i ↦ a ⟨i.val, lt_of_lt_of_le i.isLt m.isLt⟩
  have heq : skewPolyEval F σ a = skewPolyEval F σ a' := by
    ext x
    simp only [skewPolyEval_apply, a']
    have hsplit : ∑ i : Fin (k + 1), a i * (σ ^ i.val) x =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ i.val < m.val + 1),
          a i * (σ ^ i.val) x := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
      have hgt : m < i := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        exact Fin.lt_def.mpr (by omega)
      simp [hm_max i hgt]
    rw [hsplit]
    symm
    refine Finset.sum_bij
      (fun i _ ↦ (⟨i.val, lt_of_lt_of_le i.isLt m.isLt⟩ : Fin (k + 1)))
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun _ _ _ _ hij ↦ Fin.ext (by simpa using congrArg Fin.val hij))
      (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [heq]
  exact (finrank_ker_skewPolyEval_le_of_last_ne_zero σ hfix a' (by simpa [a'] using hm_ne)).trans
    (Nat.lt_succ_iff.mp m.isLt)

/-- If `L / F` is a Galois extension and `σ` generates the Galois group (`Subgroup.zpowers σ = ⊤`),
then every element of `L` fixed by `σ` belongs to the image of `algebraMap F L`. -/
theorem fixedPoints_eq_range_of_zpowers_eq_top {F L : Type*} [Field F] [Field L] [Algebra F L]
    [IsGalois F L] (σ : L ≃ₐ[F] L) (hgen : Subgroup.zpowers σ = ⊤) :
    ∀ x : L, σ x = x → x ∈ Set.range (algebraMap F L) := by
  intro x hx
  rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
  intro τ
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hgen ▸ Subgroup.mem_top τ)
  have hpow : ∀ k : ℕ, (σ ^ k) x = x := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, AlgEquiv.mul_apply, hx, ih]
  cases n with
  | ofNat k => simpa using hpow k
  | negSucc k =>
    have hinv : σ⁻¹ x = x := σ.injective (by simpa using hx.symm)
    have hpow_inv : ∀ r : ℕ, (σ⁻¹ ^ r) x = x := fun r ↦ by
      induction r with
      | zero => rfl
      | succ r ih => rw [pow_succ, AlgEquiv.mul_apply, hinv, ih]
    simpa [zpow_negSucc, inv_pow] using hpow_inv (k + 1)

/-- Rank-nullity identity for the matrix of an `F`-linear endomorphism in a `Fin n`-indexed
basis. -/
theorem rank_toMatrix_add_finrank_ker {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
    {n : ℕ} (B : Module.Basis (Fin n) F L) (f : Module.End F L) :
    (LinearMap.toMatrix B B f).rank + Module.finrank F (LinearMap.ker f) = n := by
  have : FiniteDimensional F L := Module.Finite.of_basis B
  have hmat : LinearMap.range (LinearMap.toMatrix B B f).mulVecLin =
      (LinearMap.range f).map B.equivFun.toLinearMap := by
    ext v
    simp only [LinearMap.mem_range, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨f (B.equivFun.symm w), ⟨B.equivFun.symm w, rfl⟩, ?_⟩
      have hmul := LinearMap.toMatrix_mulVec_repr B B f (B.equivFun.symm w)
      have hrepr : (B.repr (B.equivFun.symm w) : Fin n → F) = w := by
        ext i
        change B.equivFun (B.equivFun.symm w) i = w i
        exact congr_fun (B.equivFun.apply_symm_apply w) i
      rw [hrepr] at hmul
      exact hmul.symm
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨B.equivFun x, LinearMap.toMatrix_mulVec_repr B B f x⟩
  have hrank : (LinearMap.toMatrix B B f).rank = Module.finrank F (LinearMap.range f) := by
    rw [← Matrix.finrank_range_mulVecLin, hmat, LinearEquiv.finrank_map_eq]
  rw [hrank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_eq_card_basis B,
    Fintype.card_fin]

/-- Matrix rank lower bound from a kernel dimension upper bound: if `B` is a `Fin n`-basis of `L`
over `F`, `d ≤ n`, and `Module.finrank F (LinearMap.ker f) ≤ n - d`, then
`d ≤ (LinearMap.toMatrix B B f).rank`. -/
theorem le_rank_toMatrix_of_finrank_ker_le {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
    {n d : ℕ} (B : Module.Basis (Fin n) F L) (f : Module.End F L) (hd : d ≤ n)
    (hker : Module.finrank F (LinearMap.ker f) ≤ n - d) :
    d ≤ (LinearMap.toMatrix B B f).rank := by
  have hsum := rank_toMatrix_add_finrank_ker B f
  omega

/-! ### 5. Concrete Witnesses -/

section ConcreteWitnesses

/-- Concrete upper-triangular evaluation: for `n = 3` and `d = 2`,
`(FerrersDiagram.upperTriangular 3).nuMin 2 = 3`. -/
theorem nuMin_upperTriangular_three_two :
    (FerrersDiagram.upperTriangular 3).nuMin 2 = 3 := by
  rw [FerrersDiagram.nuMin_upperTriangular (by omega) (by omega)]

/-- Positive witness over `ZMod 2`: the one-dimensional code spanned by the identity matrix is an
MFD code for `(FerrersDiagram.upperTriangular 2, 2)`. -/
theorem exists_isMFDCode_upperTriangular_two :
    ∃ C : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)),
      IsMFDCode (ZMod 2) (FerrersDiagram.upperTriangular 2) 2 C := by
  let I : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1
  have hI_mem : I ∈ (FerrersDiagram.upperTriangular 2).matrixSpace (ZMod 2) := by
    intro i j hij
    have hne : i ≠ j := fun h ↦ (by simpa using hij : ¬ i ≤ j) (le_of_eq h)
    simp [I, hne]
  have hnu : (FerrersDiagram.upperTriangular 2).nuMin 2 = 1 := by
    rw [FerrersDiagram.nuMin_upperTriangular (by omega) (by omega)]
  refine ⟨Submodule.span (ZMod 2) {I}, ?_⟩
  rw [isMFDCode_iff_rank_ge (by omega), hnu]
  refine ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hI_mem),
    finrank_span_singleton (one_ne_zero : I ≠ 0), fun A hA hAne ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hA
  have hc : c = 1 := by
    have hc0 : c ≠ 0 := fun h0 ↦ hAne (by simp [h0])
    fin_cases c
    · exact (hc0 rfl).elim
    · rfl
  subst hc; rw [one_smul]
  exact (Matrix.rank_of_det_ne_zero (by simp [I] : I.det ≠ 0)).ge

/-- Negative witness over any nontrivial semiring `R`: the strictly lower-triangular matrix unit
`Matrix.single 1 0 1` does not belong to `(FerrersDiagram.upperTriangular 2).matrixSpace R`. -/
theorem not_mem_matrixSpace_upperTriangular_two (R : Type*) [Semiring R] [Nontrivial R] :
    Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : R) ∉
      (FerrersDiagram.upperTriangular 2).matrixSpace R := by
  intro hmem
  have h0 := hmem 1 0 (by simp)
  simp [Matrix.single] at h0

end ConcreteWitnesses

end RankMetric
