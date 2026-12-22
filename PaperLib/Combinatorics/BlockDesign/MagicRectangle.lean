module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Function
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Magic Rectangles and Odd-by-Odd Column-Magic Existence

Column-magic rectangles (`Matrix.IsColumnMagicRectangle`) and full magic rectangles
(`Matrix.IsMagicRectangle`) over arbitrary finite row and column index types `ρ` and `col`,
together with equivalence reindexing, transpose invariance, constant-sum characterizations,
parity obstructions, an explicit construction establishing existence of `n × m` column-magic
rectangles for all odd `n ≥ 3` and odd `m ≥ 1`, and concrete nontrivial positive, separation,
and negative witnesses.

## Main declarations

- **Column-magic rectangles**: `Matrix.IsColumnMagicRectangle`,
  `Matrix.isColumnMagicRectangle_def`, `Matrix.isColumnMagicRectangle_iff`, projection lemmas
  (`bijOn`, `one_le`, `pos`, `le_card`, `injective`, `surjOn`, `exists_entry_eq`,
  `two_mul_sum_col`, `sum_col`, `even_mul_succ`), `Matrix.isColumnMagicRectangle_iff_exists_const`,
  `Matrix.isColumnMagicRectangle_reindex_iff`, `Matrix.IsColumnMagicRectangle.reindex`, and
  `Matrix.not_isColumnMagicRectangle_of_odd_of_even`.
- **Full magic rectangles**: `Matrix.IsMagicRectangle`, `Matrix.isMagicRectangle_def`,
  `Matrix.isMagicRectangle_iff`, projection lemmas (`isColumnMagicRectangle`, `two_mul_sum_row`,
  `sum_row`, `transpose`), `Matrix.transpose_isMagicRectangle_iff`,
  `Matrix.isMagicRectangle_reindex_iff`, `Matrix.IsMagicRectangle.reindex`,
  `Matrix.isMagicRectangle_iff_exists_const`, and `Matrix.not_isMagicRectangle_of_even_of_odd`.
- **Odd-by-odd existence**: `Matrix.exists_isColumnMagicRectangle_of_odd` for all odd `n ≥ 3` and
  odd `m ≥ 1`.
- **Concrete witnesses**: `Matrix.loShuSquare` (`3 × 3` Lo Shu magic square),
  `Matrix.threeByOneColumnMagic` (`3 × 1` column-magic separation witness),
  `Matrix.not_isColumnMagicRectangle_zero`, `Matrix.not_isColumnMagicRectangle_zero_fin_two`, and
  `Matrix.not_isColumnMagicRectangle_fin_three_two`.

## References

* Maurice Genevieva Almeida, Tarkeshwar Singh, *Some Results on Local Distance Antimagic
  Chromatic Number of Graphs*, arXiv:2410.19674 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

section ColumnMagic

variable {ρ col : Type*} [Fintype ρ] [Fintype col]

/-- A matrix `A : Matrix ρ col ℕ` is a *column-magic rectangle* if its entries form a bijection
from `ρ × col` onto `{1, …, Fintype.card ρ * Fintype.card col}` and every column sum satisfies
`2 * ∑ i : ρ, A i j = Fintype.card ρ * (Fintype.card ρ * Fintype.card col + 1)`. -/
def IsColumnMagicRectangle (A : Matrix ρ col ℕ) : Prop :=
  Set.BijOn (fun p : ρ × col ↦ A p.1 p.2) Set.univ
      (Set.Icc 1 (Fintype.card ρ * Fintype.card col)) ∧
    ∀ j : col, 2 * ∑ i : ρ, A i j = Fintype.card ρ * (Fintype.card ρ * Fintype.card col + 1)

/-- Definitional equality for `Matrix.IsColumnMagicRectangle`. -/
theorem isColumnMagicRectangle_def (A : Matrix ρ col ℕ) :
    A.IsColumnMagicRectangle =
      (Set.BijOn (fun p : ρ × col ↦ A p.1 p.2) Set.univ
          (Set.Icc 1 (Fintype.card ρ * Fintype.card col)) ∧
        ∀ j : col,
          2 * ∑ i : ρ, A i j = Fintype.card ρ * (Fintype.card ρ * Fintype.card col + 1)) :=
  (rfl)

/-- Characterization of `Matrix.IsColumnMagicRectangle`. -/
theorem isColumnMagicRectangle_iff {A : Matrix ρ col ℕ} :
    A.IsColumnMagicRectangle ↔
      Set.BijOn (fun p : ρ × col ↦ A p.1 p.2) Set.univ
          (Set.Icc 1 (Fintype.card ρ * Fintype.card col)) ∧
        ∀ j : col,
          2 * ∑ i : ρ, A i j = Fintype.card ρ * (Fintype.card ρ * Fintype.card col + 1) :=
  Iff.rfl

/-- The entry map of a column-magic rectangle is a bijection onto
`Set.Icc 1 (Fintype.card ρ * Fintype.card col)`. -/
theorem IsColumnMagicRectangle.bijOn {A : Matrix ρ col ℕ} (hA : A.IsColumnMagicRectangle) :
    Set.BijOn (fun p : ρ × col ↦ A p.1 p.2) Set.univ
      (Set.Icc 1 (Fintype.card ρ * Fintype.card col)) :=
  hA.1

/-- Every entry of a column-magic rectangle is at least `1`. -/
theorem IsColumnMagicRectangle.one_le {A : Matrix ρ col ℕ} (hA : A.IsColumnMagicRectangle)
    (i : ρ) (j : col) : 1 ≤ A i j :=
  (hA.bijOn.mapsTo (Set.mem_univ (i, j))).1

/-- Every entry of a column-magic rectangle is strictly positive. -/
theorem IsColumnMagicRectangle.pos {A : Matrix ρ col ℕ} (hA : A.IsColumnMagicRectangle)
    (i : ρ) (j : col) : 0 < A i j :=
  hA.one_le i j

/-- Every entry of a column-magic rectangle is at most `Fintype.card ρ * Fintype.card col`. -/
theorem IsColumnMagicRectangle.le_card {A : Matrix ρ col ℕ} (hA : A.IsColumnMagicRectangle)
    (i : ρ) (j : col) : A i j ≤ Fintype.card ρ * Fintype.card col :=
  (hA.bijOn.mapsTo (Set.mem_univ (i, j))).2

/-- The entry map `(i, j) ↦ A i j` of a column-magic rectangle is injective. -/
theorem IsColumnMagicRectangle.injective {A : Matrix ρ col ℕ} (hA : A.IsColumnMagicRectangle) :
    Function.Injective (fun p : ρ × col ↦ A p.1 p.2) :=
  Set.injOn_univ.mp hA.bijOn.injOn

/-- The entry map `(i, j) ↦ A i j` of a column-magic rectangle is surjective onto
`Set.Icc 1 (Fintype.card ρ * Fintype.card col)`. -/
theorem IsColumnMagicRectangle.surjOn {A : Matrix ρ col ℕ} (hA : A.IsColumnMagicRectangle) :
    Set.SurjOn (fun p : ρ × col ↦ A p.1 p.2) Set.univ
      (Set.Icc 1 (Fintype.card ρ * Fintype.card col)) :=
  hA.bijOn.surjOn

/-- Every integer in `1, …, Fintype.card ρ * Fintype.card col` occurs in a column-magic
rectangle. -/
theorem IsColumnMagicRectangle.exists_entry_eq {A : Matrix ρ col ℕ}
    (hA : A.IsColumnMagicRectangle) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ Fintype.card ρ * Fintype.card col) : ∃ i : ρ, ∃ j : col, A i j = k := by
  obtain ⟨⟨i, j⟩, -, hij⟩ := hA.surjOn ⟨hk1, hk2⟩
  exact ⟨i, j, hij⟩

/-- Twice any column sum of a column-magic rectangle equals
`Fintype.card ρ * (Fintype.card ρ * Fintype.card col + 1)`. -/
theorem IsColumnMagicRectangle.two_mul_sum_col {A : Matrix ρ col ℕ}
    (hA : A.IsColumnMagicRectangle) (j : col) :
    2 * ∑ i : ρ, A i j = Fintype.card ρ * (Fintype.card ρ * Fintype.card col + 1) :=
  hA.2 j

/-- Every column sum of a column-magic rectangle equals
`Fintype.card ρ * (Fintype.card ρ * Fintype.card col + 1) / 2`. -/
theorem IsColumnMagicRectangle.sum_col {A : Matrix ρ col ℕ}
    (hA : A.IsColumnMagicRectangle) (j : col) :
    ∑ i : ρ, A i j = Fintype.card ρ * (Fintype.card ρ * Fintype.card col + 1) / 2 := by
  have h := hA.two_mul_sum_col j
  omega

/-- When `col` is nonempty, `Fintype.card ρ * (Fintype.card ρ * Fintype.card col + 1)` is even
for every column-magic rectangle. -/
theorem IsColumnMagicRectangle.even_mul_succ [Nonempty col] {A : Matrix ρ col ℕ}
    (hA : A.IsColumnMagicRectangle) :
    Even (Fintype.card ρ * (Fintype.card ρ * Fintype.card col + 1)) := by
  obtain ⟨j⟩ := ‹Nonempty col›
  refine ⟨∑ i : ρ, A i j, ?_⟩
  have h := hA.two_mul_sum_col j
  omega

private lemma two_mul_sum_Icc_one (N : ℕ) :
    2 * ∑ x ∈ Finset.Icc 1 N, x = N * (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hins : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hins, Finset.sum_insert (by simp)]
      calc
        2 * ((N + 1) + ∑ x ∈ Finset.Icc 1 N, x)
            = 2 * ∑ x ∈ Finset.Icc 1 N, x + 2 * (N + 1) := by ring
        _ = N * (N + 1) + 2 * (N + 1) := by rw [ih]
        _ = (N + 1) * (N + 1 + 1) := by ring

private lemma two_mul_sum_entries_of_bijOn {A : Matrix ρ col ℕ}
    (hbij : Set.BijOn (fun p : ρ × col ↦ A p.1 p.2) Set.univ
      (Set.Icc 1 (Fintype.card ρ * Fintype.card col))) :
    2 * ∑ p : ρ × col, A p.1 p.2 =
      (Fintype.card ρ * Fintype.card col) * (Fintype.card ρ * Fintype.card col + 1) := by
  have hsum :
      ∑ p : ρ × col, A p.1 p.2 =
        ∑ x ∈ Finset.Icc 1 (Fintype.card ρ * Fintype.card col), x := by
    refine Finset.sum_bij (fun p _ ↦ A p.1 p.2)
      (fun p _ ↦ Finset.mem_Icc.mpr (hbij.mapsTo (Set.mem_univ p)))
      (fun p₁ _ p₂ _ h ↦ hbij.injOn (Set.mem_univ p₁) (Set.mem_univ p₂) h)
      (fun b hb ↦ by
        obtain ⟨p, -, hp⟩ := hbij.surjOn (Finset.mem_Icc.mp hb)
        exact ⟨p, Finset.mem_univ p, hp⟩)
      (fun _ _ ↦ rfl)
  rw [hsum, two_mul_sum_Icc_one]

/-- A matrix is a column-magic rectangle iff its entries biject onto
`1, …, Fintype.card ρ * Fintype.card col` and all columns have a common sum. -/
theorem isColumnMagicRectangle_iff_exists_const (A : Matrix ρ col ℕ) :
    A.IsColumnMagicRectangle ↔
      Set.BijOn (fun p : ρ × col ↦ A p.1 p.2) Set.univ
          (Set.Icc 1 (Fintype.card ρ * Fintype.card col)) ∧
        ∃ k : ℕ, ∀ j : col, ∑ i : ρ, A i j = k := by
  refine ⟨fun hA ↦ ⟨hA.bijOn, _, hA.sum_col⟩, ?_⟩
  rintro ⟨hbij, k, hk⟩
  refine ⟨hbij, fun j ↦ ?_⟩
  have : Nonempty col := ⟨j⟩
  have htot := two_mul_sum_entries_of_bijOn hbij
  have hcolsum : ∑ p : ρ × col, A p.1 p.2 = Fintype.card col * k := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [hk, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hmul :
      Fintype.card col * (2 * k) =
        Fintype.card col * (Fintype.card ρ * (Fintype.card ρ * Fintype.card col + 1)) := by
    calc
      Fintype.card col * (2 * k) = 2 * (Fintype.card col * k) := by ring
      _ = 2 * ∑ p : ρ × col, A p.1 p.2 := by rw [hcolsum]
      _ = (Fintype.card ρ * Fintype.card col) * (Fintype.card ρ * Fintype.card col + 1) := htot
      _ = Fintype.card col * (Fintype.card ρ * (Fintype.card ρ * Fintype.card col + 1)) := by ring
  have hk2 := Nat.eq_of_mul_eq_mul_left Fintype.card_pos hmul
  rw [hk j, hk2]

private lemma bijOn_reindex_iff {ρ col ρ' col' : Type*}
    (A : Matrix ρ col ℕ) (eρ : ρ ≃ ρ') (ecol : col ≃ col') (S : Set ℕ) :
    Set.BijOn (fun p' : ρ' × col' ↦ (A.reindex eρ ecol) p'.1 p'.2) Set.univ S ↔
      Set.BijOn (fun p : ρ × col ↦ A p.1 p.2) Set.univ S := by
  let e : ρ × col ≃ ρ' × col' := Equiv.prodCongr eρ ecol
  have hcomp1 :
      (fun p' : ρ' × col' ↦ (A.reindex eρ ecol) p'.1 p'.2) =
        (fun p : ρ × col ↦ A p.1 p.2) ∘ e.symm := by
    ext ⟨i', j'⟩
    simp [e, Matrix.reindex_apply]
  have hcomp2 :
      (fun p : ρ × col ↦ A p.1 p.2) =
        (fun p' : ρ' × col' ↦ (A.reindex eρ ecol) p'.1 p'.2) ∘ e := by
    ext ⟨i, j⟩
    simp [e, Matrix.reindex_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hcomp2]
    exact h.comp e.bijective.bijOn_univ
  · rw [hcomp1]
    exact h.comp e.symm.bijective.bijOn_univ

/-- Reindexing rows and columns along equivalences preserves `Matrix.IsColumnMagicRectangle`. -/
theorem isColumnMagicRectangle_reindex_iff {ρ' col' : Type*} [Fintype ρ'] [Fintype col']
    (A : Matrix ρ col ℕ) (eρ : ρ ≃ ρ') (ecol : col ≃ col') :
    (A.reindex eρ ecol).IsColumnMagicRectangle ↔ A.IsColumnMagicRectangle := by
  have hcardρ : Fintype.card ρ' = Fintype.card ρ := Fintype.card_congr eρ.symm
  have hcardcol : Fintype.card col' = Fintype.card col := Fintype.card_congr ecol.symm
  have hsum1 : ∀ j : col,
      ∑ i : ρ, A i j = ∑ i' : ρ', (A.reindex eρ ecol) i' (ecol j) := fun j ↦
    Fintype.sum_equiv eρ _ _ fun i ↦ by simp [Matrix.reindex_apply]
  have hsum2 : ∀ j' : col',
      ∑ i' : ρ', (A.reindex eρ ecol) i' j' = ∑ i : ρ, A i (ecol.symm j') := fun j' ↦
    Fintype.sum_equiv eρ.symm _ _ fun i' ↦ by simp [Matrix.reindex_apply]
  rw [isColumnMagicRectangle_iff, isColumnMagicRectangle_iff, hcardρ, hcardcol, bijOn_reindex_iff]
  refine and_congr Iff.rfl ⟨fun h j ↦ ?_, fun h j' ↦ ?_⟩
  · rw [hsum1 j]
    exact h (ecol j)
  · rw [hsum2 j']
    exact h (ecol.symm j')

/-- Reindexing a column-magic rectangle along row and column equivalences yields a column-magic
rectangle. -/
theorem IsColumnMagicRectangle.reindex {ρ' col' : Type*} [Fintype ρ'] [Fintype col']
    {A : Matrix ρ col ℕ} (hA : A.IsColumnMagicRectangle) (eρ : ρ ≃ ρ') (ecol : col ≃ col') :
    (A.reindex eρ ecol).IsColumnMagicRectangle :=
  (isColumnMagicRectangle_reindex_iff A eρ ecol).mpr hA

/-- Parity obstruction: no matrix with an odd number of rows and a nonzero even number of columns
can be column-magic. -/
theorem not_isColumnMagicRectangle_of_odd_of_even [Nonempty col]
    (hρ : Odd (Fintype.card ρ)) (hcol : Even (Fintype.card col)) (A : Matrix ρ col ℕ) :
    ¬ A.IsColumnMagicRectangle := by
  intro hA
  have heven : Even (Fintype.card ρ * (Fintype.card ρ * Fintype.card col + 1)) :=
    hA.even_mul_succ
  have hodd : Odd (Fintype.card ρ * (Fintype.card ρ * Fintype.card col + 1)) :=
    hρ.mul (hcol.mul_left (Fintype.card ρ)).add_one
  exact (Nat.not_odd_iff_even.mpr heven) hodd

end ColumnMagic

section FullMagic

variable {ρ col : Type*} [Fintype ρ] [Fintype col]

/-- A matrix `A : Matrix ρ col ℕ` is a *magic rectangle* if it is column-magic and every row sum
satisfies `2 * ∑ j : col, A i j = Fintype.card col * (Fintype.card ρ * Fintype.card col + 1)`. -/
def IsMagicRectangle (A : Matrix ρ col ℕ) : Prop :=
  A.IsColumnMagicRectangle ∧
    ∀ i : ρ, 2 * ∑ j : col, A i j = Fintype.card col * (Fintype.card ρ * Fintype.card col + 1)

/-- Definitional equality for `Matrix.IsMagicRectangle`. -/
theorem isMagicRectangle_def (A : Matrix ρ col ℕ) :
    A.IsMagicRectangle =
      (A.IsColumnMagicRectangle ∧
        ∀ i : ρ,
          2 * ∑ j : col, A i j = Fintype.card col * (Fintype.card ρ * Fintype.card col + 1)) :=
  (rfl)

/-- Characterization of `Matrix.IsMagicRectangle`. -/
theorem isMagicRectangle_iff {A : Matrix ρ col ℕ} :
    A.IsMagicRectangle ↔
      Set.BijOn (fun p : ρ × col ↦ A p.1 p.2) Set.univ
          (Set.Icc 1 (Fintype.card ρ * Fintype.card col)) ∧
        (∀ j : col,
          2 * ∑ i : ρ, A i j = Fintype.card ρ * (Fintype.card ρ * Fintype.card col + 1)) ∧
        (∀ i : ρ,
          2 * ∑ j : col, A i j = Fintype.card col * (Fintype.card ρ * Fintype.card col + 1)) := by
  rw [isMagicRectangle_def, isColumnMagicRectangle_def, and_assoc]

/-- Every magic rectangle is column-magic. -/
theorem IsMagicRectangle.isColumnMagicRectangle {A : Matrix ρ col ℕ}
    (hA : A.IsMagicRectangle) : A.IsColumnMagicRectangle :=
  hA.1

/-- Twice any row sum of a magic rectangle equals
`Fintype.card col * (Fintype.card ρ * Fintype.card col + 1)`. -/
theorem IsMagicRectangle.two_mul_sum_row {A : Matrix ρ col ℕ} (hA : A.IsMagicRectangle)
    (i : ρ) :
    2 * ∑ j : col, A i j = Fintype.card col * (Fintype.card ρ * Fintype.card col + 1) :=
  hA.2 i

/-- Every row sum of a magic rectangle equals
`Fintype.card col * (Fintype.card ρ * Fintype.card col + 1) / 2`. -/
theorem IsMagicRectangle.sum_row {A : Matrix ρ col ℕ} (hA : A.IsMagicRectangle) (i : ρ) :
    ∑ j : col, A i j = Fintype.card col * (Fintype.card ρ * Fintype.card col + 1) / 2 := by
  have h := hA.two_mul_sum_row i
  omega

/-- The transpose of a matrix is a magic rectangle iff the matrix itself is a magic rectangle. -/
theorem transpose_isMagicRectangle_iff (A : Matrix ρ col ℕ) :
    A.transpose.IsMagicRectangle ↔ A.IsMagicRectangle := by
  let e : ρ × col ≃ col × ρ := Equiv.prodComm ρ col
  have hbij :
      Set.BijOn (fun p : col × ρ ↦ A.transpose p.1 p.2) Set.univ
          (Set.Icc 1 (Fintype.card col * Fintype.card ρ)) ↔
        Set.BijOn (fun p : ρ × col ↦ A p.1 p.2) Set.univ
          (Set.Icc 1 (Fintype.card ρ * Fintype.card col)) := by
    rw [mul_comm (Fintype.card col) (Fintype.card ρ)]
    have hcomp1 :
        (fun p : col × ρ ↦ A.transpose p.1 p.2) = (fun p : ρ × col ↦ A p.1 p.2) ∘ e.symm := rfl
    have hcomp2 :
        (fun p : ρ × col ↦ A p.1 p.2) = (fun p : col × ρ ↦ A.transpose p.1 p.2) ∘ e := rfl
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [hcomp2]; exact h.comp e.bijective.bijOn_univ
    · rw [hcomp1]; exact h.comp e.symm.bijective.bijOn_univ
  rw [isMagicRectangle_iff, isMagicRectangle_iff, hbij,
    mul_comm (Fintype.card col) (Fintype.card ρ)]
  simp only [Matrix.transpose_apply]
  tauto

/-- Transposing a magic rectangle produces a magic rectangle. -/
theorem IsMagicRectangle.transpose {A : Matrix ρ col ℕ} (hA : A.IsMagicRectangle) :
    A.transpose.IsMagicRectangle :=
  (transpose_isMagicRectangle_iff A).mpr hA

/-- Reindexing rows and columns along equivalences preserves `Matrix.IsMagicRectangle`. -/
theorem isMagicRectangle_reindex_iff {ρ' col' : Type*} [Fintype ρ'] [Fintype col']
    (A : Matrix ρ col ℕ) (eρ : ρ ≃ ρ') (ecol : col ≃ col') :
    (A.reindex eρ ecol).IsMagicRectangle ↔ A.IsMagicRectangle := by
  have hcardρ : Fintype.card ρ' = Fintype.card ρ := Fintype.card_congr eρ.symm
  have hcardcol : Fintype.card col' = Fintype.card col := Fintype.card_congr ecol.symm
  have hsum1 : ∀ i : ρ,
      ∑ j : col, A i j = ∑ j' : col', (A.reindex eρ ecol) (eρ i) j' := fun i ↦
    Fintype.sum_equiv ecol _ _ fun j ↦ by simp [Matrix.reindex_apply]
  have hsum2 : ∀ i' : ρ',
      ∑ j' : col', (A.reindex eρ ecol) i' j' = ∑ j : col, A (eρ.symm i') j := fun i' ↦
    Fintype.sum_equiv ecol.symm _ _ fun j' ↦ by simp [Matrix.reindex_apply]
  rw [isMagicRectangle_def, isMagicRectangle_def, isColumnMagicRectangle_reindex_iff,
    hcardρ, hcardcol]
  refine and_congr Iff.rfl ⟨fun h i ↦ ?_, fun h i' ↦ ?_⟩
  · rw [hsum1 i]
    exact h (eρ i)
  · rw [hsum2 i']
    exact h (eρ.symm i')

/-- Reindexing a magic rectangle along row and column equivalences yields a magic rectangle. -/
theorem IsMagicRectangle.reindex {ρ' col' : Type*} [Fintype ρ'] [Fintype col']
    {A : Matrix ρ col ℕ} (hA : A.IsMagicRectangle) (eρ : ρ ≃ ρ') (ecol : col ≃ col') :
    (A.reindex eρ ecol).IsMagicRectangle :=
  (isMagicRectangle_reindex_iff A eρ ecol).mpr hA

/-- A matrix is a magic rectangle iff its entries biject onto
`1, …, Fintype.card ρ * Fintype.card col`, all columns share a constant sum, and all rows share a
constant sum. -/
theorem isMagicRectangle_iff_exists_const (A : Matrix ρ col ℕ) :
    A.IsMagicRectangle ↔
      Set.BijOn (fun p : ρ × col ↦ A p.1 p.2) Set.univ
          (Set.Icc 1 (Fintype.card ρ * Fintype.card col)) ∧
        (∃ k : ℕ, ∀ j : col, ∑ i : ρ, A i j = k) ∧
        (∃ r : ℕ, ∀ i : ρ, ∑ j : col, A i j = r) := by
  refine ⟨fun hA ↦ ⟨hA.isColumnMagicRectangle.bijOn,
    ⟨_, hA.isColumnMagicRectangle.sum_col⟩, ⟨_, hA.sum_row⟩⟩, ?_⟩
  rintro ⟨hbij, ⟨k, hk⟩, ⟨r, hr⟩⟩
  have htot := two_mul_sum_entries_of_bijOn hbij
  refine isMagicRectangle_iff.mpr ⟨hbij, fun j ↦ ?_, fun i ↦ ?_⟩
  · have hcol : Nonempty col := ⟨j⟩
    have hcolsum : ∑ p : ρ × col, A p.1 p.2 = Fintype.card col * k := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [hk, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hmul :
        Fintype.card col * (2 * k) =
          Fintype.card col * (Fintype.card ρ * (Fintype.card ρ * Fintype.card col + 1)) := by
      calc
        Fintype.card col * (2 * k) = 2 * (Fintype.card col * k) := by ring
        _ = 2 * ∑ p : ρ × col, A p.1 p.2 := by rw [hcolsum]
        _ = (Fintype.card ρ * Fintype.card col) * (Fintype.card ρ * Fintype.card col + 1) := htot
        _ = Fintype.card col * (Fintype.card ρ * (Fintype.card ρ * Fintype.card col + 1)) := by
          ring
    rw [hk j, Nat.eq_of_mul_eq_mul_left Fintype.card_pos hmul]
  · have hρ : Nonempty ρ := ⟨i⟩
    have hrowsum : ∑ p : ρ × col, A p.1 p.2 = Fintype.card ρ * r := by
      rw [Fintype.sum_prod_type]
      simp only [hr, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hmul :
        Fintype.card ρ * (2 * r) =
          Fintype.card ρ * (Fintype.card col * (Fintype.card ρ * Fintype.card col + 1)) := by
      calc
        Fintype.card ρ * (2 * r) = 2 * (Fintype.card ρ * r) := by ring
        _ = 2 * ∑ p : ρ × col, A p.1 p.2 := by rw [hrowsum]
        _ = (Fintype.card ρ * Fintype.card col) * (Fintype.card ρ * Fintype.card col + 1) := htot
        _ = Fintype.card ρ * (Fintype.card col * (Fintype.card ρ * Fintype.card col + 1)) := by
          ring
    rw [hr i, Nat.eq_of_mul_eq_mul_left Fintype.card_pos hmul]

/-- Parity obstruction: no matrix with a nonzero even number of rows and an odd number of columns
can be a full magic rectangle. -/
theorem not_isMagicRectangle_of_even_of_odd [Nonempty ρ]
    (hρ : Even (Fintype.card ρ)) (hcol : Odd (Fintype.card col)) (A : Matrix ρ col ℕ) :
    ¬ A.IsMagicRectangle := by
  intro hA
  exact not_isColumnMagicRectangle_of_odd_of_even hcol hρ A.transpose
    hA.transpose.isColumnMagicRectangle

end FullMagic

section OddExistence

private lemma bijOn_Icc_of_injective {ρ col : Type*} [Fintype ρ] [Fintype col]
    {A : Matrix ρ col ℕ} (h1 : ∀ i j, 1 ≤ A i j)
    (h2 : ∀ i j, A i j ≤ Fintype.card ρ * Fintype.card col)
    (hinj : Function.Injective fun p : ρ × col ↦ A p.1 p.2) :
    Set.BijOn (fun p : ρ × col ↦ A p.1 p.2) Set.univ
      (Set.Icc 1 (Fintype.card ρ * Fintype.card col)) := by
  let f : ρ × col → ℕ := fun p ↦ A p.1 p.2
  let N : ℕ := Fintype.card ρ * Fintype.card col
  let im : Finset ℕ := Finset.univ.image f
  have hsub : im ⊆ Finset.Icc 1 N :=
    Finset.image_subset_iff.mpr fun p _ ↦ Finset.mem_Icc.mpr ⟨h1 p.1 p.2, h2 p.1 p.2⟩
  have hcard : (Finset.Icc 1 N).card ≤ im.card := by
    rw [Nat.card_Icc, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod]
    omega
  have him : im = Finset.Icc 1 N := Finset.eq_of_subset_of_card_le hsub hcard
  refine ⟨fun p _ ↦ ⟨h1 p.1 p.2, h2 p.1 p.2⟩, hinj.injOn, fun y hy ↦ ?_⟩
  obtain ⟨p, -, hp⟩ := Finset.mem_image.mp (him ▸ Finset.mem_Icc.mpr hy)
  exact ⟨p, Set.mem_univ p, hp⟩

private lemma mod_two_mul_add_one_lt (k j : ℕ) (hj : j ≤ 2 * k) :
    (j + k + 1) % (2 * k + 1) = if j < k then j + k + 1 else j - k := by
  split_ifs with hjk
  · exact Nat.mod_eq_of_lt (by omega)
  · have h1 : j + k + 1 = (j - k) + (2 * k + 1) := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private def oddColOffset (t k i j : ℕ) : ℕ :=
  if i ≤ t then j
  else if i = t + 1 then (j + k + 1) % (2 * k + 1)
  else if i = t + 2 then 3 * k - j - (j + k + 1) % (2 * k + 1)
  else 2 * k - j

private lemma oddColOffset_lt (t k i j : ℕ) (hj : j < 2 * k + 1) :
    oddColOffset t k i j < 2 * k + 1 := by
  unfold oddColOffset
  split_ifs with h1 h2 h3
  · exact hj
  · exact Nat.mod_lt _ (by omega)
  · rw [mod_two_mul_add_one_lt k j (by omega)]
    split_ifs <;> omega
  · omega

private lemma oddColOffset_inj (t k i j₁ j₂ : ℕ) (hj₁ : j₁ < 2 * k + 1) (hj₂ : j₂ < 2 * k + 1)
    (heq : oddColOffset t k i j₁ = oddColOffset t k i j₂) : j₁ = j₂ := by
  unfold oddColOffset at heq
  split_ifs at heq with h1 h2 h3
  · exact heq
  · rw [mod_two_mul_add_one_lt k j₁ (by omega), mod_two_mul_add_one_lt k j₂ (by omega)] at heq
    split_ifs at heq <;> omega
  · rw [mod_two_mul_add_one_lt k j₁ (by omega), mod_two_mul_add_one_lt k j₂ (by omega)] at heq
    split_ifs at heq <;> omega
  · omega

private def oddColMagic (t k : ℕ) : Matrix (Fin (t + (3 + t))) (Fin (2 * k + 1)) ℕ :=
  Matrix.of fun i j ↦ 1 + (i.val * (2 * k + 1) + oddColOffset t k i.val j.val)

private lemma oddColMagic_one_le (t k : ℕ) (i : Fin (t + (3 + t))) (j : Fin (2 * k + 1)) :
    1 ≤ oddColMagic t k i j := by
  simp only [oddColMagic, Matrix.of_apply]
  omega

private lemma oddColMagic_le_card (t k : ℕ) (i : Fin (t + (3 + t))) (j : Fin (2 * k + 1)) :
    oddColMagic t k i j ≤ Fintype.card (Fin (t + (3 + t))) * Fintype.card (Fin (2 * k + 1)) := by
  simp only [oddColMagic, Matrix.of_apply, Fintype.card_fin]
  have hc : oddColOffset t k i.val j.val < 2 * k + 1 := oddColOffset_lt t k i.val j.val j.isLt
  have hi : i.val + 1 ≤ t + (3 + t) := i.isLt
  have hmul : (i.val + 1) * (2 * k + 1) ≤ (t + (3 + t)) * (2 * k + 1) :=
    Nat.mul_le_mul_right _ hi
  have hstep : i.val * (2 * k + 1) + oddColOffset t k i.val j.val + 1 ≤
    (i.val + 1) * (2 * k + 1) := by
    rw [add_mul, one_mul]
    omega
  omega

private lemma oddColMagic_injective (t k : ℕ) :
    Function.Injective fun p : Fin (t + (3 + t)) × Fin (2 * k + 1) ↦ oddColMagic t k p.1 p.2 := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  simp only [oddColMagic, Matrix.of_apply] at h
  have heq :
      i₁.val * (2 * k + 1) + oddColOffset t k i₁.val j₁.val =
        i₂.val * (2 * k + 1) + oddColOffset t k i₂.val j₂.val := by omega
  have hc₁ : oddColOffset t k i₁.val j₁.val < 2 * k + 1 := oddColOffset_lt t k i₁.val j₁.val j₁.isLt
  have hc₂ : oddColOffset t k i₂.val j₂.val < 2 * k + 1 := oddColOffset_lt t k i₂.val j₂.val j₂.isLt
  have hdiv := congrArg (· / (2 * k + 1)) heq
  rw [mul_comm i₁.val, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc₁, add_zero,
    mul_comm i₂.val, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc₂, add_zero] at hdiv
  have hi : i₁ = i₂ := Fin.ext hdiv
  subst hi
  have hrem : oddColOffset t k i₁.val j₁.val = oddColOffset t k i₁.val j₂.val :=
    Nat.add_left_cancel heq
  have hj : j₁ = j₂ := Fin.ext (oddColOffset_inj t k i₁.val j₁.val j₂.val j₁.isLt j₂.isLt hrem)
  rw [hj]

private lemma oddColMagic_two_mul_sum_col (t k : ℕ) (j : Fin (2 * k + 1)) :
    2 * ∑ i : Fin (t + (3 + t)), oddColMagic t k i j =
      (t + (3 + t)) * ((t + (3 + t)) * (2 * k + 1) + 1) := by
  have hsplit :
      ∑ i : Fin (t + (3 + t)), oddColMagic t k i j =
        (∑ i : Fin t, oddColMagic t k (Fin.castAdd (3 + t) i) j) +
          ((∑ i : Fin 3, oddColMagic t k (Fin.natAdd t (Fin.castAdd t i)) j) +
            ∑ i : Fin t, oddColMagic t k (Fin.natAdd t (Fin.natAdd 3 i)) j) := by
    rw [Fin.sum_univ_add]
    congr 1
    rw [Fin.sum_univ_add]
  have hrev :
      ∑ i : Fin t, oddColMagic t k (Fin.natAdd t (Fin.natAdd 3 i)) j =
        ∑ i : Fin t, oddColMagic t k (Fin.natAdd t (Fin.natAdd 3 (Fin.rev i))) j :=
    (Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl).symm
  have houter :
      (∑ i : Fin t, oddColMagic t k (Fin.castAdd (3 + t) i) j) +
          ∑ i : Fin t, oddColMagic t k (Fin.natAdd t (Fin.natAdd 3 (Fin.rev i))) j =
        t * ((t + (3 + t)) * (2 * k + 1) + 1) := by
    rw [← Finset.sum_add_distrib]
    have hpair : ∀ i : Fin t,
        oddColMagic t k (Fin.castAdd (3 + t) i) j +
            oddColMagic t k (Fin.natAdd t (Fin.natAdd 3 (Fin.rev i))) j =
          (t + (3 + t)) * (2 * k + 1) + 1 := fun i ↦ by
      have hi : i.val < t := i.isLt
      have hrevval : (Fin.rev i).val = t - (i.val + 1) := Fin.val_rev i
      have hj : j.val ≤ 2 * k := by omega
      have hc1 : oddColOffset t k i.val j.val = j.val := by
        simp [oddColOffset, show i.val ≤ t by omega]
      have hc2 : oddColOffset t k (t + (3 + (t - (i.val + 1)))) j.val = 2 * k - j.val := by
        unfold oddColOffset
        split_ifs <;> omega
      simp only [oddColMagic, Matrix.of_apply, Fin.val_castAdd, Fin.val_natAdd, hrevval, hc1, hc2]
      have hrow : i.val + (t + (3 + (t - (i.val + 1)))) = t + (2 + t) := by omega
      have hmul :
          i.val * (2 * k + 1) + (t + (3 + (t - (i.val + 1)))) * (2 * k + 1) =
            (t + (2 + t)) * (2 * k + 1) := by
        rw [← add_mul, hrow]
      have hmid : 1 + j.val + 1 + (2 * k - j.val) = (2 * k + 1) + 1 := by omega
      calc
        1 + (i.val * (2 * k + 1) + j.val) + (1 + ((t + (3 + (t - (i.val + 1)))) * (2 * k + 1) +
            (2 * k - j.val)))
            = (i.val * (2 * k + 1) + (t + (3 + (t - (i.val + 1)))) * (2 * k + 1)) +
                (1 + j.val + 1 + (2 * k - j.val)) := by ring
        _ = (t + (2 + t)) * (2 * k + 1) + ((2 * k + 1) + 1) := by rw [hmul, hmid]
        _ = (t + (3 + t)) * (2 * k + 1) + 1 := by ring
    simp [hpair]
  have hmid :
      2 * ∑ i : Fin 3, oddColMagic t k (Fin.natAdd t (Fin.castAdd t i)) j =
        3 * ((t + (3 + t)) * (2 * k + 1) + 1) := by
    rw [Fin.sum_univ_three]
    have hj : j.val ≤ 2 * k := by omega
    have hr : j.val + (j.val + k + 1) % (2 * k + 1) ≤ 3 * k := by
      rw [mod_two_mul_add_one_lt k j.val hj]
      split_ifs <;> omega
    have h0 : oddColOffset t k (t + 0) j.val = j.val := by simp [oddColOffset]
    have h1 : oddColOffset t k (t + 1) j.val = (j.val + k + 1) % (2 * k + 1) := by
      simp [oddColOffset, show ¬ t + 1 ≤ t by omega]
    have h2 : oddColOffset t k (t + 2) j.val = 3 * k - j.val - (j.val + k + 1) % (2 * k + 1) := by
      unfold oddColOffset
      split_ifs <;> omega
    simp only [oddColMagic, Matrix.of_apply, Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero,
      Fin.val_one, Fin.val_two, h0, h1, h2]
    set r := (j.val + k + 1) % (2 * k + 1)
    have hcancel : j.val + r + (3 * k - j.val - r) = 3 * k := by omega
    calc
      2 * ((1 + ((t + 0) * (2 * k + 1) + j.val)) +
          (1 + ((t + 1) * (2 * k + 1) + r)) +
          (1 + ((t + 2) * (2 * k + 1) + (3 * k - j.val - r))))
          = 2 * (3 + (t + 0) * (2 * k + 1) + (t + 1) * (2 * k + 1) + (t + 2) * (2 * k + 1) +
              (j.val + r + (3 * k - j.val - r))) := by ring
      _ = 2 * (3 + (t + 0) * (2 * k + 1) + (t + 1) * (2 * k + 1) + (t + 2) * (2 * k + 1) +
            3 * k) := by rw [hcancel]
      _ = 3 * ((t + (3 + t)) * (2 * k + 1) + 1) := by ring
  calc
    2 * ∑ i : Fin (t + (3 + t)), oddColMagic t k i j
        = 2 * ((∑ i : Fin t, oddColMagic t k (Fin.castAdd (3 + t) i) j +
              ∑ i : Fin t, oddColMagic t k (Fin.natAdd t (Fin.natAdd 3 (Fin.rev i))) j) +
            ∑ i : Fin 3, oddColMagic t k (Fin.natAdd t (Fin.castAdd t i)) j) := by
          rw [hsplit, hrev]; ring
    _ = 2 * (t * ((t + (3 + t)) * (2 * k + 1) + 1)) +
          2 * ∑ i : Fin 3, oddColMagic t k (Fin.natAdd t (Fin.castAdd t i)) j := by
          rw [houter]; ring
    _ = 2 * (t * ((t + (3 + t)) * (2 * k + 1) + 1)) +
          3 * ((t + (3 + t)) * (2 * k + 1) + 1) := by rw [hmid]
    _ = (t + (3 + t)) * ((t + (3 + t)) * (2 * k + 1) + 1) := by ring

private lemma isColumnMagicRectangle_oddColMagic (t k : ℕ) :
    (oddColMagic t k).IsColumnMagicRectangle := by
  refine ⟨bijOn_Icc_of_injective (oddColMagic_one_le t k) (oddColMagic_le_card t k)
    (oddColMagic_injective t k), fun j ↦ ?_⟩
  simp only [Fintype.card_fin]
  exact oddColMagic_two_mul_sum_col t k j

/-- Existence of odd-by-odd column-magic rectangles: for all odd `n ≥ 3` and odd `m ≥ 1`, there
exists an `n × m` matrix over `ℕ` satisfying `Matrix.IsColumnMagicRectangle`. -/
theorem exists_isColumnMagicRectangle_of_odd {n m : ℕ} (hn3 : 3 ≤ n) (hn : Odd n)
    (hm1 : 1 ≤ m) (hm : Odd m) :
    ∃ A : Matrix (Fin n) (Fin m) ℕ, A.IsColumnMagicRectangle := by
  obtain ⟨r, rfl⟩ := hn
  obtain ⟨k, rfl⟩ := hm
  have hr : 1 ≤ r := by omega
  let t := r - 1
  have hn_eq : t + (3 + t) = 2 * r + 1 := by omega
  refine ⟨(oddColMagic t k).reindex (finCongr hn_eq) (Equiv.refl _),
    (isColumnMagicRectangle_oddColMagic t k).reindex _ _⟩

end OddExistence

section Witnesses

private lemma bijOn_Icc_of_image_eq {ρ col : Type*} [Fintype ρ] [Fintype col]
    {A : Matrix ρ col ℕ}
    (him : (Finset.univ.image fun p : ρ × col ↦ A p.1 p.2) =
      Finset.Icc 1 (Fintype.card ρ * Fintype.card col)) :
    Set.BijOn (fun p : ρ × col ↦ A p.1 p.2) Set.univ
      (Set.Icc 1 (Fintype.card ρ * Fintype.card col)) := by
  let f : ρ × col → ℕ := fun p ↦ A p.1 p.2
  have hinjOn : Set.InjOn f Set.univ := by
    rw [← Finset.coe_univ]
    refine Finset.card_image_iff.mp ?_
    rw [him, Nat.card_Icc, Finset.card_univ, Fintype.card_prod]
    omega
  refine ⟨fun p _ ↦ Finset.mem_Icc.mp (him ▸ Finset.mem_image_of_mem _ (Finset.mem_univ p)),
    hinjOn, fun y hy ↦ ?_⟩
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (him.symm ▸ Finset.mem_Icc.mpr hy)
  exact ⟨p, Set.mem_univ p, hp⟩

/-- The classical `3 × 3` Lo Shu magic square. -/
def loShuSquare : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of ![![8, 1, 6], ![3, 5, 7], ![4, 9, 2]]

/-- Definitional equality for `Matrix.loShuSquare`. -/
theorem loShuSquare_def :
    loShuSquare = Matrix.of ![![8, 1, 6], ![3, 5, 7], ![4, 9, 2]] :=
  (rfl)

/-- Entrywise evaluation of `Matrix.loShuSquare`. -/
@[simp]
theorem loShuSquare_apply (i j : Fin 3) :
    loShuSquare i j = ![![8, 1, 6], ![3, 5, 7], ![4, 9, 2]] i j :=
  (rfl)

/-- Positive witness: `Matrix.loShuSquare` is a full magic rectangle. -/
theorem isMagicRectangle_loShuSquare : loShuSquare.IsMagicRectangle := by
  refine isMagicRectangle_iff.mpr ⟨bijOn_Icc_of_image_eq (by decide), ?_, ?_⟩
  · intro j
    fin_cases j <;> decide
  · intro i
    fin_cases i <;> decide

/-- Positive witness: `Matrix.loShuSquare` is a column-magic rectangle. -/
theorem isColumnMagicRectangle_loShuSquare : loShuSquare.IsColumnMagicRectangle :=
  isMagicRectangle_loShuSquare.isColumnMagicRectangle

/-- The `3 × 1` matrix with entries `1, 2, 3` down its single column. -/
def threeByOneColumnMagic : Matrix (Fin 3) (Fin 1) ℕ :=
  Matrix.of ![![1], ![2], ![3]]

/-- Definitional equality for `Matrix.threeByOneColumnMagic`. -/
theorem threeByOneColumnMagic_def :
    threeByOneColumnMagic = Matrix.of ![![1], ![2], ![3]] :=
  (rfl)

/-- Entrywise evaluation of `Matrix.threeByOneColumnMagic`. -/
@[simp]
theorem threeByOneColumnMagic_apply (i : Fin 3) (j : Fin 1) :
    threeByOneColumnMagic i j = ![![1], ![2], ![3]] i j :=
  (rfl)

/-- Separation witness: `Matrix.threeByOneColumnMagic` is a column-magic rectangle. -/
theorem isColumnMagicRectangle_threeByOneColumnMagic :
    threeByOneColumnMagic.IsColumnMagicRectangle := by
  refine ⟨bijOn_Icc_of_image_eq (by decide), ?_⟩
  intro j
  fin_cases j
  decide

/-- Separation witness: `Matrix.threeByOneColumnMagic` is not a full magic rectangle. -/
theorem not_isMagicRectangle_threeByOneColumnMagic :
    ¬ threeByOneColumnMagic.IsMagicRectangle := by
  intro h
  have hrow := h.two_mul_sum_row 0
  simp only [threeByOneColumnMagic_apply, Fintype.card_fin] at hrow
  revert hrow
  decide

/-- Negative witness: when `ρ` and `col` are both nonempty, the zero matrix is not column-magic. -/
theorem not_isColumnMagicRectangle_zero {ρ col : Type*} [Fintype ρ] [Fintype col]
    [Nonempty ρ] [Nonempty col] :
    ¬ (0 : Matrix ρ col ℕ).IsColumnMagicRectangle := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty ρ›
  obtain ⟨j⟩ := ‹Nonempty col›
  have hpos := h.pos i j
  simp at hpos

/-- Negative witness: the `2 × 2` zero matrix is not column-magic. -/
theorem not_isColumnMagicRectangle_zero_fin_two :
    ¬ (0 : Matrix (Fin 2) (Fin 2) ℕ).IsColumnMagicRectangle :=
  not_isColumnMagicRectangle_zero

/-- Negative witness via the parity obstruction: no `3 × 2` matrix over `ℕ` is column-magic. -/
theorem not_isColumnMagicRectangle_fin_three_two (A : Matrix (Fin 3) (Fin 2) ℕ) :
    ¬ A.IsColumnMagicRectangle :=
  not_isColumnMagicRectangle_of_odd_of_even (by decide) (by decide) A

end Witnesses

end Matrix
