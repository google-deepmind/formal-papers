/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GaleRyser.Basic
public import PaperLib.Combinatorics.GaleRyser.BipartiteFlow

import TauCeti.Combinatorics.Network.ShortestAugmentation

/-!
# Bounded Integer Matrix Realizations with Prescribed Line Sums

Generalizes the bipartite network-flow model of `{0, 1}`-matrices (`Matrix.bipartiteFlowCap`) from
unit arc capacities to an arbitrary uniform upper bound `p : ℕ` on every `(row i, col j)` arc,
characterizing `{0, 1, …, p}`-valued matrices with prescribed row sums `r : Fin m → ℕ` and column
sums `c : Fin n → ℕ` via integral maximum flows and min-cut inequalities:

1. **Bounded bipartite capacity network (`Matrix.bipartiteBoundedCap`)**: capacity `(r i : ℤ)` on
   `source → row i`, `(p : ℤ)` on `row i → col j`, and `(c j : ℤ)` on `col j → sink`, with cut
   capacity evaluation on `Matrix.bipartiteFlowCut` and source/sink weak-duality bounds.
2. **Saturating-flow correspondence (`Matrix.bipartiteBoundedFlowEquivMatrix`)**: explicit forward
   and inverse constructions `Matrix.bipartiteBoundedFlowToMatrix` and
   `Matrix.matrixToBipartiteBoundedFlow`, assembling into a bijection between saturating integral
   flows of value `∑ i, (r i : ℤ)` and matrices `A : Matrix (Fin m) (Fin n) ℕ` satisfying
   `∀ i j, A i j ≤ p`, `A.rowSum = r`, and `A.colSum = c` when `∑ i, r i = ∑ j, c j`.
3. **Brualdi--Ryser bounded realization criteria**:
   - Two-sided cut criterion (`Matrix.exists_le_rowSum_colSum_iff_forall_cut`),
   - Column-subset and row-subset min-sum criteria
     (`Matrix.exists_le_rowSum_colSum_iff_forall_subset`,
     `Matrix.exists_le_rowSum_colSum_iff_forall_row_subset`),
   - Antitone column-sum prefix criteria (`Matrix.exists_le_rowSum_colSum_iff_of_antitone`,
     `Matrix.exists_le_rowSum_colSum_iff_of_antitone_fin`),
   - Integer-matrix transfer on `[0, p] ⊆ ℤ`
     (`Matrix.exists_int_icc_zero_rowSum_colSum_iff_forall_subset`,
     `Matrix.exists_int_icc_zero_rowSum_colSum_iff_le_of_antitone`,
     `Matrix.exists_int_icc_zero_rowSum_colSum_iff_of_antitone`).
4. **Sharpness witnesses at `p = 2` on `Fin 2`**: concrete realizable witness separating `p = 2`
   from `p = 1`, non-realizable cut-obstruction witness, and sharpness witness for `Antitone c`.

## Main declarations

* `Matrix.bipartiteBoundedCap`, `Matrix.bipartiteBoundedCap_nonneg`,
  `Matrix.bipartiteBoundedCap_one`, `Matrix.arrowSum_bipartiteBoundedCap_cut`,
  `Matrix.bipartiteBoundedFlow_val_le_sum_rows`, `Matrix.bipartiteBoundedFlow_val_le_sum_cols`
* `Matrix.matrixToBipartiteBoundedFlow`, `Matrix.val_matrixToBipartiteBoundedFlow`,
  `Matrix.isMaximum_matrixToBipartiteBoundedFlow`, `Matrix.bipartiteBoundedFlowToMatrix`,
  `Matrix.bipartiteBoundedFlowToMatrix_le`, `Matrix.bipartiteBoundedFlowEquivMatrix`
* `Matrix.exists_isMaximum_bipartiteBoundedFlow`,
  `Matrix.exists_le_rowSum_colSum_iff_exists_bipartiteBoundedFlow`,
  `Matrix.exists_le_rowSum_colSum_iff_forall_isMaximum_val_eq`,
  `Matrix.exists_le_rowSum_colSum_iff_forall_cut`,
  `Matrix.exists_le_rowSum_colSum_iff_forall_subset`,
  `Matrix.exists_le_rowSum_colSum_iff_forall_row_subset`,
  `Matrix.exists_le_rowSum_colSum_iff_of_antitone`,
  `Matrix.exists_le_rowSum_colSum_iff_of_antitone_fin`
* `Matrix.exists_int_icc_zero_rowSum_colSum_iff_forall_subset`,
  `Matrix.exists_int_icc_zero_rowSum_colSum_iff_le_of_antitone`,
  `Matrix.exists_int_icc_zero_rowSum_colSum_iff_of_antitone`
* `Matrix.exists_bounded_realization_fin2_two`,
  `Matrix.not_exists_bounded_realization_fin2_two_obstruction`,
  `Matrix.not_exists_bounded_realization_fin2_two_not_antitone`

## References

* Richard A. Brualdi, Geir Dahl, *Sign-restricted matrices of $0$'s, $1$'s, and $-1$'s*,
  arXiv:2101.04150 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

open Finset

/-! ### 1. Bounded bipartite capacities and cut evaluation -/

section CapacitiesAndCuts

variable {m n : ℕ}

/-- The integral capacity assignment on `BipartiteFlowArrow m n` for uniform entry upper bound
`p : ℕ`, row sums `r : Fin m → ℕ`, and column sums `c : Fin n → ℕ`: capacity `(r i : ℤ)` on
`source → row i`, `(p : ℤ)` on `row i → col j`, and `(c j : ℤ)` on `col j → sink`. -/
def bipartiteBoundedCap (p : ℕ) (r : Fin m → ℕ) (c : Fin n → ℕ) :
    TauCeti.Assignment (BipartiteFlowArrow m n) ℤ := fun ⦃u v⦄ e ↦
  match u, v, e with
  | .source, .row i, _ => (r i : ℤ)
  | .row _, .col _, _ => (p : ℤ)
  | .col j, .sink, _ => (c j : ℤ)

lemma bipartiteBoundedCap_def (p : ℕ) (r : Fin m → ℕ) (c : Fin n → ℕ) :
    bipartiteBoundedCap p r c = fun ⦃u v⦄ e ↦
      match u, v, e with
      | .source, .row i, _ => (r i : ℤ)
      | .row _, .col _, _ => (p : ℤ)
      | .col j, .sink, _ => (c j : ℤ) := rfl

@[simp, grind =]
lemma bipartiteBoundedCap_source_row (p : ℕ) (r : Fin m → ℕ) (c : Fin n → ℕ) (i : Fin m) :
    bipartiteBoundedCap p r c (x := .source) (y := .row i) PUnit.unit = (r i : ℤ) := rfl

@[simp, grind =]
lemma bipartiteBoundedCap_row_col (p : ℕ) (r : Fin m → ℕ) (c : Fin n → ℕ)
    (i : Fin m) (j : Fin n) :
    bipartiteBoundedCap p r c (x := .row i) (y := .col j) PUnit.unit = (p : ℤ) := rfl

@[simp, grind =]
lemma bipartiteBoundedCap_col_sink (p : ℕ) (r : Fin m → ℕ) (c : Fin n → ℕ) (j : Fin n) :
    bipartiteBoundedCap p r c (x := .col j) (y := .sink) PUnit.unit = (c j : ℤ) := rfl

/-- At `p = 1`, `bipartiteBoundedCap` specializes to the `{0, 1}` capacity network
`bipartiteFlowCap`. -/
@[simp, grind =]
theorem bipartiteBoundedCap_one (r : Fin m → ℕ) (c : Fin n → ℕ) :
    bipartiteBoundedCap 1 r c = bipartiteFlowCap r c := by
  ext u v e
  cases u <;> cases v <;> cases e <;> simp

/-- The bounded bipartite capacity assignment is pointwise nonnegative. -/
theorem bipartiteBoundedCap_nonneg (p : ℕ) (r : Fin m → ℕ) (c : Fin n → ℕ) :
    0 ≤ bipartiteBoundedCap p r c := by
  intro u v e
  change 0 ≤ bipartiteBoundedCap p r c e
  cases u <;> cases v <;> cases e <;> simp

private lemma sum_arrow_bipartiteBoundedCap (p : ℕ) (r : Fin m → ℕ) (c : Fin n → ℕ) :
    (∀ i : Fin m,
      (∑ e : BipartiteFlowArrow m n .source (.row i), bipartiteBoundedCap p r c e) = (r i : ℤ)) ∧
    (∀ (i : Fin m) (j : Fin n),
      (∑ e : BipartiteFlowArrow m n (.row i) (.col j), bipartiteBoundedCap p r c e) = (p : ℤ)) ∧
    (∀ j : Fin n,
      (∑ e : BipartiteFlowArrow m n (.col j) .sink, bipartiteBoundedCap p r c e) = (c j : ℤ)) :=
  ⟨fun _ ↦ Fintype.sum_eq_single PUnit.unit fun ⟨⟩ h ↦ (h rfl).elim,
    fun _ _ ↦ Fintype.sum_eq_single PUnit.unit fun ⟨⟩ h ↦ (h rfl).elim,
    fun _ ↦ Fintype.sum_eq_single PUnit.unit fun ⟨⟩ h ↦ (h rfl).elim⟩

private lemma sum_ite_notMem_eq_sum_compl {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (w : α → ℤ) : (∑ a : α, if a ∈ s then 0 else w a) = ∑ a ∈ sᶜ, w a := by
  have hite (a : α) : (if a ∈ s then 0 else w a) = if a ∈ sᶜ then w a else 0 := by
    by_cases ha : a ∈ s <;> simp [ha]
  simp_rw [hite, sum_ite_mem, univ_inter]

/-- The capacity leaving `bipartiteFlowCut I J` in `bipartiteBoundedCap p r c` equals
`(∑ i ∈ Iᶜ, (r i : ℤ)) + (p * I.card * J.card : ℤ) + ∑ j ∈ Jᶜ, (c j : ℤ)`. -/
theorem arrowSum_bipartiteBoundedCap_cut (p : ℕ) (r : Fin m → ℕ) (c : Fin n → ℕ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    TauCeti.arrowSum (bipartiteBoundedCap p r c) (bipartiteFlowCut I J) (bipartiteFlowCut I J)ᶜ =
      (∑ i ∈ Iᶜ, (r i : ℤ)) + (p * I.card * J.card : ℤ) + ∑ j ∈ Jᶜ, (c j : ℤ) := by
  obtain ⟨hsrc, hmid, hsnk⟩ := sum_arrow_bipartiteBoundedCap p r c
  have hemp {u v : BipartiteFlowVertex m n} (h : IsEmpty (BipartiteFlowArrow m n u v)) :
      (∑ e : BipartiteFlowArrow m n u v, bipartiteBoundedCap p r c e) = 0 :=
    Fintype.sum_eq_zero _ fun e ↦ (h.false e).elim
  have hsrcc (j : Fin n) :
      (∑ e : BipartiteFlowArrow m n .source (.col j), bipartiteBoundedCap p r c e) = 0 :=
    hemp ⟨fun e ↦ nomatch e⟩
  have hsrcs : (∑ e : BipartiteFlowArrow m n .source .sink, bipartiteBoundedCap p r c e) = 0 :=
    hemp ⟨fun e ↦ nomatch e⟩
  have hrowr (i i' : Fin m) :
      (∑ e : BipartiteFlowArrow m n (.row i) (.row i'), bipartiteBoundedCap p r c e) = 0 :=
    hemp ⟨fun e ↦ nomatch e⟩
  have hrowt (i : Fin m) :
      (∑ e : BipartiteFlowArrow m n (.row i) .sink, bipartiteBoundedCap p r c e) = 0 :=
    hemp ⟨fun e ↦ nomatch e⟩
  have hcolr (j : Fin n) (i : Fin m) :
      (∑ e : BipartiteFlowArrow m n (.col j) (.row i), bipartiteBoundedCap p r c e) = 0 :=
    hemp ⟨fun e ↦ nomatch e⟩
  have hcolc (j j' : Fin n) :
      (∑ e : BipartiteFlowArrow m n (.col j) (.col j'), bipartiteBoundedCap p r c e) = 0 :=
    hemp ⟨fun e ↦ nomatch e⟩
  have hgrid : (∑ i : Fin m, ∑ j : Fin n, if i ∈ I ∧ j ∈ J then (p : ℤ) else 0) =
      (p * I.card * J.card : ℤ) := by
    have hinner (i : Fin m) :
        (∑ j : Fin n, if i ∈ I ∧ j ∈ J then (p : ℤ) else 0) =
          if i ∈ I then (J.card : ℤ) * (p : ℤ) else 0 := by
      by_cases hi : i ∈ I <;> simp [hi, sum_ite_mem]
    simp_rw [hinner, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    ring
  rw [TauCeti.arrowSum_eq_sum_ite]
  simp [sum_bipartiteFlowVertex, hsrc, hmid, hsnk, hsrcc, hsrcs, hrowr, hrowt,
    hcolr, hcolc, sum_ite_notMem_eq_sum_compl, hgrid]

/-- Weak duality across the source cut `{source}`: every flow in `bipartiteBoundedCap p r c` has
value at most `∑ i, (r i : ℤ)`. -/
theorem bipartiteBoundedFlow_val_le_sum_rows {p : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    (f : TauCeti.Flow (bipartiteBoundedCap p r c) .source .sink) :
    f.val ≤ ∑ i : Fin m, (r i : ℤ) := by
  have hcut := f.val_le_arrowSum (S := bipartiteFlowCut (∅ : Finset (Fin m)) univ)
    (source_mem_bipartiteFlowCut _ _) (sink_notMem_bipartiteFlowCut _ _)
  rw [arrowSum_bipartiteBoundedCap_cut] at hcut
  simpa using hcut

/-- Weak duality across the sink cut `{sink}ᶜ`: every flow in `bipartiteBoundedCap p r c` has
value at most `∑ j, (c j : ℤ)`. -/
theorem bipartiteBoundedFlow_val_le_sum_cols {p : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    (f : TauCeti.Flow (bipartiteBoundedCap p r c) .source .sink) :
    f.val ≤ ∑ j : Fin n, (c j : ℤ) := by
  have hcut := f.val_le_arrowSum (S := bipartiteFlowCut univ (∅ : Finset (Fin n)))
    (source_mem_bipartiteFlowCut _ _) (sink_notMem_bipartiteFlowCut _ _)
  rw [arrowSum_bipartiteBoundedCap_cut] at hcut
  simpa using hcut

end CapacitiesAndCuts

/-! ### 2. Correspondence between bounded matrices and saturating flows -/

section Correspondence

variable {m n p : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}

/-- Construct the canonical saturating `TauCeti.Flow` in `bipartiteBoundedCap p r c` from a matrix
`A : Matrix (Fin m) (Fin n) ℕ` with entries bounded by `p`, row sums `r`, and column sums `c`. -/
def matrixToBipartiteBoundedFlow (A : Matrix (Fin m) (Fin n) ℕ) (hA : ∀ i j, A i j ≤ p)
    (hr : A.rowSum = r) (hc : A.colSum = c) :
    TauCeti.Flow (bipartiteBoundedCap p r c) .source .sink where
  toFun := fun ⦃u v⦄ e ↦ match u, v, e with
    | .source, .row i, _ => (r i : ℤ)
    | .row i, .col j, _ => (A i j : ℤ)
    | .col j, .sink, _ => (c j : ℤ)
  mem_Icc := ⟨fun u v e ↦ by cases u <;> cases v <;> cases e <;> exact Int.natCast_nonneg _,
    fun u v e ↦ by
      cases u <;> cases v <;> cases e
      · exact le_rfl
      · rename_i i j; exact Int.ofNat_le.mpr (hA i j)
      · exact le_rfl⟩
  conserve v hvs hvt := by
    cases v with
    | source => exact (hvs rfl).elim
    | sink => exact (hvt rfl).elim
    | row i =>
      rw [excessAt_bipartiteFlow_row]
      dsimp only
      have hri : ∑ j : Fin n, A i j = r i := by rw [← rowSum_apply, hr]
      exact sub_eq_zero.mpr (by exact_mod_cast hri.symm)
    | col j =>
      rw [excessAt_bipartiteFlow_col]
      dsimp only
      have hcj : ∑ i : Fin m, A i j = c j := by rw [← colSum_apply, hc]
      exact sub_eq_zero.mpr (by exact_mod_cast hcj)
  excessAt_sink_nonneg := by
    rw [excessAt_bipartiteFlow_sink]
    exact sum_nonneg fun j _ ↦ Int.natCast_nonneg (c j)

lemma matrixToBipartiteBoundedFlow_toFun_def (A : Matrix (Fin m) (Fin n) ℕ)
    (hA : ∀ i j, A i j ≤ p) (hr : A.rowSum = r) (hc : A.colSum = c) :
    (matrixToBipartiteBoundedFlow A hA hr hc).toFun = fun ⦃u v⦄ e ↦ match u, v, e with
      | .source, .row i, _ => (r i : ℤ)
      | .row i, .col j, _ => (A i j : ℤ)
      | .col j, .sink, _ => (c j : ℤ) := rfl

@[simp, grind =]
lemma matrixToBipartiteBoundedFlow_toFun_source_row (A : Matrix (Fin m) (Fin n) ℕ)
    (hA : ∀ i j, A i j ≤ p) (hr : A.rowSum = r) (hc : A.colSum = c) (i : Fin m) :
    (matrixToBipartiteBoundedFlow A hA hr hc).toFun (x := .source) (y := .row i) .unit =
      (r i : ℤ) := rfl

@[simp, grind =]
lemma matrixToBipartiteBoundedFlow_toFun_row_col (A : Matrix (Fin m) (Fin n) ℕ)
    (hA : ∀ i j, A i j ≤ p) (hr : A.rowSum = r) (hc : A.colSum = c) (i : Fin m) (j : Fin n) :
    (matrixToBipartiteBoundedFlow A hA hr hc).toFun (x := .row i) (y := .col j) .unit =
      (A i j : ℤ) := rfl

@[simp, grind =]
lemma matrixToBipartiteBoundedFlow_toFun_col_sink (A : Matrix (Fin m) (Fin n) ℕ)
    (hA : ∀ i j, A i j ≤ p) (hr : A.rowSum = r) (hc : A.colSum = c) (j : Fin n) :
    (matrixToBipartiteBoundedFlow A hA hr hc).toFun (x := .col j) (y := .sink) .unit =
      (c j : ℤ) := rfl

/-- The flow induced by a realizing bounded matrix saturates the total row sum `∑ i, (r i : ℤ)`. -/
@[simp, grind =]
theorem val_matrixToBipartiteBoundedFlow (A : Matrix (Fin m) (Fin n) ℕ) (hA : ∀ i j, A i j ≤ p)
    (hr : A.rowSum = r) (hc : A.colSum = c) :
    (matrixToBipartiteBoundedFlow A hA hr hc).val = ∑ i : Fin m, (r i : ℤ) := by
  have hsrc := (matrixToBipartiteBoundedFlow A hA hr hc).excessAt_source
  rw [excessAt_bipartiteFlow_source] at hsrc
  simpa using neg_inj.mp hsrc.symm

/-- The flow induced by a realizing bounded matrix is a maximum flow. -/
theorem isMaximum_matrixToBipartiteBoundedFlow (A : Matrix (Fin m) (Fin n) ℕ)
    (hA : ∀ i j, A i j ≤ p) (hr : A.rowSum = r) (hc : A.colSum = c) :
    (matrixToBipartiteBoundedFlow A hA hr hc).IsMaximum :=
  TauCeti.Flow.isMaximum_iff.mpr fun g ↦
    (bipartiteBoundedFlow_val_le_sum_rows g).trans_eq
      (val_matrixToBipartiteBoundedFlow A hA hr hc).symm

/-- Extract the `m × n` natural-number matrix from an integral flow in `bipartiteBoundedCap p r c`
via its `row i → col j` arc values. -/
def bipartiteBoundedFlowToMatrix (f : TauCeti.Flow (bipartiteBoundedCap p r c) .source .sink) :
    Matrix (Fin m) (Fin n) ℕ :=
  Matrix.of fun i j ↦ (f.toFun (x := .row i) (y := .col j) PUnit.unit).toNat

lemma bipartiteBoundedFlowToMatrix_def
    (f : TauCeti.Flow (bipartiteBoundedCap p r c) .source .sink) :
    bipartiteBoundedFlowToMatrix f =
      Matrix.of fun i j ↦ (f.toFun (x := .row i) (y := .col j) PUnit.unit).toNat := rfl

@[simp, grind =]
lemma bipartiteBoundedFlowToMatrix_apply
    (f : TauCeti.Flow (bipartiteBoundedCap p r c) .source .sink) (i : Fin m) (j : Fin n) :
    bipartiteBoundedFlowToMatrix f i j =
      (f.toFun (x := .row i) (y := .col j) PUnit.unit).toNat := rfl

/-- Casting `bipartiteBoundedFlowToMatrix f i j` to `ℤ` recovers `f.toFun (.row i → .col j)`. -/
theorem intCast_bipartiteBoundedFlowToMatrix
    (f : TauCeti.Flow (bipartiteBoundedCap p r c) .source .sink) (i : Fin m) (j : Fin n) :
    (bipartiteBoundedFlowToMatrix f i j : ℤ) =
      f.toFun (x := .row i) (y := .col j) PUnit.unit :=
  Int.toNat_of_nonneg (f.nonneg (x := .row i) (y := .col j) PUnit.unit)

/-- Every integral flow in `bipartiteBoundedCap p r c` induces a matrix with entries at most `p`. -/
theorem bipartiteBoundedFlowToMatrix_le
    (f : TauCeti.Flow (bipartiteBoundedCap p r c) .source .sink) (i : Fin m) (j : Fin n) :
    bipartiteBoundedFlowToMatrix f i j ≤ p := by
  have hhi : f.toFun (x := .row i) (y := .col j) PUnit.unit ≤ (p : ℤ) :=
    f.le_upper (x := .row i) (y := .col j) PUnit.unit
  rw [← intCast_bipartiteBoundedFlowToMatrix f i j] at hhi
  exact Int.ofNat_le.mp hhi

/-- The value of a bounded bipartite flow equals the total flow leaving `source`. -/
theorem bipartiteBoundedFlow_val_eq_sum_source_row
    (f : TauCeti.Flow (bipartiteBoundedCap p r c) .source .sink) :
    f.val = ∑ i : Fin m, f.toFun (x := .source) (y := .row i) PUnit.unit := by
  have hsrc := f.excessAt_source
  rw [excessAt_bipartiteFlow_source] at hsrc
  exact neg_inj.mp hsrc.symm

/-- The value of a bounded bipartite flow equals the total flow entering `sink`. -/
theorem bipartiteBoundedFlow_val_eq_sum_col_sink
    (f : TauCeti.Flow (bipartiteBoundedCap p r c) .source .sink) :
    f.val = ∑ j : Fin n, f.toFun (x := .col j) (y := .sink) PUnit.unit := by
  rw [TauCeti.BoundedFlow.val_def, excessAt_bipartiteFlow_sink]

/-- Flow conservation at `row i`: flow from `source` equals the row sum of bipartite edge flows. -/
theorem bipartiteBoundedFlow_toFun_source_row_eq_sum
    (f : TauCeti.Flow (bipartiteBoundedCap p r c) .source .sink) (i : Fin m) :
    f.toFun (x := .source) (y := .row i) PUnit.unit =
      ∑ j : Fin n, f.toFun (x := .row i) (y := .col j) PUnit.unit := by
  have h := f.conserve (.row i) (by simp) (by simp)
  rw [excessAt_bipartiteFlow_row] at h
  exact sub_eq_zero.mp h

/-- Flow conservation at `col j`: flow to `sink` equals the column sum of bipartite edge flows. -/
theorem bipartiteBoundedFlow_toFun_col_sink_eq_sum
    (f : TauCeti.Flow (bipartiteBoundedCap p r c) .source .sink) (j : Fin n) :
    f.toFun (x := .col j) (y := .sink) PUnit.unit =
      ∑ i : Fin m, f.toFun (x := .row i) (y := .col j) PUnit.unit := by
  have h := f.conserve (.col j) (by simp) (by simp)
  rw [excessAt_bipartiteFlow_col] at h
  exact (sub_eq_zero.mp h).symm

/-- A flow of value `∑ i, (r i : ℤ)` saturates every `source → row i` edge. -/
theorem bipartiteBoundedFlow_toFun_source_row_eq_of_val_eq
    (f : TauCeti.Flow (bipartiteBoundedCap p r c) .source .sink)
    (hval : f.val = ∑ i : Fin m, (r i : ℤ)) (i : Fin m) :
    f.toFun (x := .source) (y := .row i) PUnit.unit = (r i : ℤ) :=
  (sum_eq_sum_iff_of_le (s := univ) fun i' _ ↦
    f.le_upper (x := .source) (y := .row i') PUnit.unit).mp
    ((bipartiteBoundedFlow_val_eq_sum_source_row f).symm.trans hval) i (mem_univ i)

/-- When `∑ i, r i = ∑ j, c j`, a flow of value `∑ i, (r i : ℤ)` saturates every `col j → sink`
edge. -/
theorem bipartiteBoundedFlow_toFun_col_sink_eq_of_val_eq
    (f : TauCeti.Flow (bipartiteBoundedCap p r c) .source .sink)
    (hsum : ∑ i, r i = ∑ j, c j) (hval : f.val = ∑ i : Fin m, (r i : ℤ)) (j : Fin n) :
    f.toFun (x := .col j) (y := .sink) PUnit.unit = (c j : ℤ) := by
  have hrc : (∑ i : Fin m, (r i : ℤ)) = ∑ j' : Fin n, (c j' : ℤ) := by exact_mod_cast hsum
  exact (sum_eq_sum_iff_of_le (s := univ) fun j' _ ↦
    f.le_upper (x := .col j') (y := .sink) PUnit.unit).mp
    ((bipartiteBoundedFlow_val_eq_sum_col_sink f).symm.trans (hval.trans hrc)) j (mem_univ j)

/-- A flow of value `∑ i, (r i : ℤ)` induces a matrix with row-sum vector `r`. -/
theorem rowSum_bipartiteBoundedFlowToMatrix_of_val_eq
    (f : TauCeti.Flow (bipartiteBoundedCap p r c) .source .sink)
    (hval : f.val = ∑ i : Fin m, (r i : ℤ)) :
    (bipartiteBoundedFlowToMatrix f).rowSum = r := by
  ext i
  rw [rowSum_apply]
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_sum, sum_congr rfl fun j _ ↦ intCast_bipartiteBoundedFlowToMatrix f i j,
    ← bipartiteBoundedFlow_toFun_source_row_eq_sum,
    bipartiteBoundedFlow_toFun_source_row_eq_of_val_eq f hval]

/-- When `∑ i, r i = ∑ j, c j`, a flow of value `∑ i, (r i : ℤ)` induces a matrix with column-sum
vector `c`. -/
theorem colSum_bipartiteBoundedFlowToMatrix_of_val_eq
    (f : TauCeti.Flow (bipartiteBoundedCap p r c) .source .sink)
    (hsum : ∑ i, r i = ∑ j, c j) (hval : f.val = ∑ i : Fin m, (r i : ℤ)) :
    (bipartiteBoundedFlowToMatrix f).colSum = c := by
  ext j
  rw [colSum_apply]
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_sum, sum_congr rfl fun i _ ↦ intCast_bipartiteBoundedFlowToMatrix f i j,
    ← bipartiteBoundedFlow_toFun_col_sink_eq_sum,
    bipartiteBoundedFlow_toFun_col_sink_eq_of_val_eq f hsum hval]

/-- Round-trip identity: extracting a matrix from `matrixToBipartiteBoundedFlow` recovers `A`. -/
@[simp, grind =]
theorem bipartiteBoundedFlowToMatrix_matrixToBipartiteBoundedFlow (A : Matrix (Fin m) (Fin n) ℕ)
    (hA : ∀ i j, A i j ≤ p) (hr : A.rowSum = r) (hc : A.colSum = c) :
    bipartiteBoundedFlowToMatrix (matrixToBipartiteBoundedFlow A hA hr hc) = A := by
  ext i j; simp

/-- Round-trip identity: reconstructing a flow from `bipartiteBoundedFlowToMatrix` recovers any
saturating flow when `∑ i, r i = ∑ j, c j`. -/
theorem matrixToBipartiteBoundedFlow_bipartiteBoundedFlowToMatrix
    (f : TauCeti.Flow (bipartiteBoundedCap p r c) .source .sink)
    (hsum : ∑ i, r i = ∑ j, c j) (hval : f.val = ∑ i : Fin m, (r i : ℤ)) :
    matrixToBipartiteBoundedFlow (bipartiteBoundedFlowToMatrix f)
      (bipartiteBoundedFlowToMatrix_le f)
      (rowSum_bipartiteBoundedFlowToMatrix_of_val_eq f hval)
      (colSum_bipartiteBoundedFlowToMatrix_of_val_eq f hsum hval) = f := by
  ext u v e
  cases u <;> cases v <;> cases e
  · exact (bipartiteBoundedFlow_toFun_source_row_eq_of_val_eq f hval _).symm
  · exact intCast_bipartiteBoundedFlowToMatrix f _ _
  · exact (bipartiteBoundedFlow_toFun_col_sink_eq_of_val_eq f hsum hval _).symm

/-- Canonical bijection between saturating integral flows of value `∑ i, (r i : ℤ)` in
`bipartiteBoundedCap p r c` and `{0, 1, …, p}`-valued matrices with row sums `r` and column sums
`c`, assuming `∑ i, r i = ∑ j, c j`. -/
def bipartiteBoundedFlowEquivMatrix (p : ℕ) (hsum : ∑ i, r i = ∑ j, c j) :
    {f : TauCeti.Flow (bipartiteBoundedCap p r c) .source .sink // f.val = ∑ i, (r i : ℤ)} ≃
      {A : Matrix (Fin m) (Fin n) ℕ // (∀ i j, A i j ≤ p) ∧ A.rowSum = r ∧ A.colSum = c} where
  toFun f := ⟨bipartiteBoundedFlowToMatrix f.val, bipartiteBoundedFlowToMatrix_le f.val,
    rowSum_bipartiteBoundedFlowToMatrix_of_val_eq f.val f.property,
    colSum_bipartiteBoundedFlowToMatrix_of_val_eq f.val hsum f.property⟩
  invFun A := ⟨matrixToBipartiteBoundedFlow A.val A.property.1 A.property.2.1 A.property.2.2,
    val_matrixToBipartiteBoundedFlow A.val A.property.1 A.property.2.1 A.property.2.2⟩
  left_inv f := Subtype.ext
      (matrixToBipartiteBoundedFlow_bipartiteBoundedFlowToMatrix f.val hsum f.property)
  right_inv A := Subtype.ext
    (bipartiteBoundedFlowToMatrix_matrixToBipartiteBoundedFlow A.val A.property.1 A.property.2.1
        A.property.2.2)

@[simp, grind =]
lemma bipartiteBoundedFlowEquivMatrix_apply_coe (p : ℕ) (hsum : ∑ i, r i = ∑ j, c j)
    (f : {f : TauCeti.Flow (bipartiteBoundedCap p r c) .source .sink // f.val = ∑ i, (r i : ℤ)}) :
    (bipartiteBoundedFlowEquivMatrix p hsum f).val = bipartiteBoundedFlowToMatrix f.val := rfl

@[simp, grind =]
lemma bipartiteBoundedFlowEquivMatrix_symm_apply_coe (p : ℕ) (hsum : ∑ i, r i = ∑ j, c j)
    (A : {A : Matrix (Fin m) (Fin n) ℕ // (∀ i j, A i j ≤ p) ∧ A.rowSum = r ∧ A.colSum = c}) :
    ((bipartiteBoundedFlowEquivMatrix p hsum).symm A).val =
      matrixToBipartiteBoundedFlow A.val A.property.1 A.property.2.1 A.property.2.2 := rfl

end Correspondence

/-! ### 3. Brualdi--Ryser bounded matrix realization criteria -/

section BoundedRealization

variable {m n : ℕ}

/-- An integral maximum flow always exists in the bounded bipartite capacity network. -/
theorem exists_isMaximum_bipartiteBoundedFlow (p : ℕ) (r : Fin m → ℕ) (c : Fin n → ℕ) :
    ∃ f : TauCeti.Flow (bipartiteBoundedCap p r c) .source .sink, f.IsMaximum :=
  TauCeti.Flow.exists_isMaximum (bipartiteBoundedCap_nonneg p r c)

/-- When `∑ i, r i = ∑ j, c j`, a `{0, 1, …, p}`-matrix realizing `(r, c)` exists iff an integral
flow of value `∑ i, (r i : ℤ)` exists in `bipartiteBoundedCap p r c`. -/
theorem exists_le_rowSum_colSum_iff_exists_bipartiteBoundedFlow (p : ℕ) {r : Fin m → ℕ}
    {c : Fin n → ℕ} (hsum : ∑ i, r i = ∑ j, c j) :
    (∃ A : Matrix (Fin m) (Fin n) ℕ, (∀ i j, A i j ≤ p) ∧ A.rowSum = r ∧ A.colSum = c) ↔
      ∃ f : TauCeti.Flow (bipartiteBoundedCap p r c) .source .sink,
        f.val = ∑ i : Fin m, (r i : ℤ) :=
  ⟨fun ⟨A, hA, hr, hc⟩ ↦
      ⟨matrixToBipartiteBoundedFlow A hA hr hc, val_matrixToBipartiteBoundedFlow A hA hr hc⟩,
    fun ⟨f, hval⟩ ↦
      ⟨bipartiteBoundedFlowToMatrix f, bipartiteBoundedFlowToMatrix_le f,
        rowSum_bipartiteBoundedFlowToMatrix_of_val_eq f hval,
        colSum_bipartiteBoundedFlowToMatrix_of_val_eq f hsum hval⟩⟩

/-- When `∑ i, r i = ∑ j, c j`, a `{0, 1, …, p}`-matrix realizing `(r, c)` exists iff every maximum
integral flow in `bipartiteBoundedCap p r c` has value `∑ i, (r i : ℤ)`. -/
theorem exists_le_rowSum_colSum_iff_forall_isMaximum_val_eq (p : ℕ) {r : Fin m → ℕ}
    {c : Fin n → ℕ} (hsum : ∑ i, r i = ∑ j, c j) :
    (∃ A : Matrix (Fin m) (Fin n) ℕ, (∀ i j, A i j ≤ p) ∧ A.rowSum = r ∧ A.colSum = c) ↔
      ∀ f : TauCeti.Flow (bipartiteBoundedCap p r c) .source .sink,
        f.IsMaximum → f.val = ∑ i : Fin m, (r i : ℤ) := by
  rw [exists_le_rowSum_colSum_iff_exists_bipartiteBoundedFlow p hsum]
  refine ⟨fun ⟨g, hg⟩ f hf ↦ le_antisymm (bipartiteBoundedFlow_val_le_sum_rows f)
    (hg ▸ TauCeti.Flow.isMaximum_iff.mp hf g), fun h ↦ ?_⟩
  obtain ⟨f, hf⟩ := exists_isMaximum_bipartiteBoundedFlow p r c
  exact ⟨f, h f hf⟩

/-- **Max-flow / min-cut bounded matrix realization criterion.** When `∑ i, r i = ∑ j, c j`, a
`{0, 1, …, p}`-valued matrix with row sums `r` and column sums `c` exists iff for every row subset
`I` and column subset `J`, `∑ j ∈ J, c j ≤ p * |I| * |J| + ∑ i ∈ Iᶜ, r i`. -/
theorem exists_le_rowSum_colSum_iff_forall_cut (p : ℕ) {r : Fin m → ℕ} {c : Fin n → ℕ}
    (hsum : ∑ i, r i = ∑ j, c j) :
    (∃ A : Matrix (Fin m) (Fin n) ℕ, (∀ i j, A i j ≤ p) ∧ A.rowSum = r ∧ A.colSum = c) ↔
      ∀ (I : Finset (Fin m)) (J : Finset (Fin n)),
        ∑ j ∈ J, c j ≤ p * I.card * J.card + ∑ i ∈ Iᶜ, r i := by
  have hrc : (∑ i : Fin m, (r i : ℤ)) = ∑ j : Fin n, (c j : ℤ) := by exact_mod_cast hsum
  rw [exists_le_rowSum_colSum_iff_exists_bipartiteBoundedFlow p hsum]
  refine ⟨fun ⟨f, hval⟩ I J ↦ ?_, fun hcut ↦ ?_⟩
  · have hle := f.val_le_arrowSum (S := bipartiteFlowCut I J)
      (source_mem_bipartiteFlowCut I J) (sink_notMem_bipartiteFlowCut I J)
    rw [hval, hrc, arrowSum_bipartiteBoundedCap_cut,
      ← sum_add_sum_compl J (fun j ↦ (c j : ℤ))] at hle
    have hZ : (∑ j ∈ J, (c j : ℤ)) ≤ (p * I.card * J.card : ℤ) + ∑ i ∈ Iᶜ, (r i : ℤ) := by omega
    exact_mod_cast hZ
  · obtain ⟨f, S, hs, ht, hfS⟩ := TauCeti.Flow.exists_val_eq_arrowSum
      (show (BipartiteFlowVertex.source : BipartiteFlowVertex m n) ≠ .sink by simp)
      (bipartiteBoundedCap_nonneg p r c)
    refine ⟨f, le_antisymm (bipartiteBoundedFlow_val_le_sum_rows f) ?_⟩
    set I : Finset (Fin m) := univ.filter fun i ↦ BipartiteFlowVertex.row i ∈ S
    set J : Finset (Fin n) := univ.filter fun j ↦ BipartiteFlowVertex.col j ∉ S
    have hS : S = bipartiteFlowCut I J := eq_bipartiteFlowCut hs ht
    rw [hfS, hS, arrowSum_bipartiteBoundedCap_cut, hrc,
      ← sum_add_sum_compl J (fun j ↦ (c j : ℤ))]
    have hIJ : (∑ j ∈ J, (c j : ℤ)) ≤ (p * I.card * J.card : ℤ) + ∑ i ∈ Iᶜ, (r i : ℤ) := by
      exact_mod_cast hcut I J
    omega

/-- **Brualdi--Ryser bounded matrix realization theorem (column-subset criterion).** There exists a
matrix `A : Matrix (Fin m) (Fin n) ℕ` with entries at most `p`, row sums `r`, and column sums `c`
if and only if `∑ i, r i = ∑ j, c j` and `∑ j ∈ J, c j ≤ ∑ i, min (r i) (p * |J|)` for every
column subset `J : Finset (Fin n)`. -/
theorem exists_le_rowSum_colSum_iff_forall_subset (p : ℕ) (r : Fin m → ℕ) (c : Fin n → ℕ) :
    (∃ A : Matrix (Fin m) (Fin n) ℕ, (∀ i j, A i j ≤ p) ∧ A.rowSum = r ∧ A.colSum = c) ↔
      ∑ i, r i = ∑ j, c j ∧
        ∀ J : Finset (Fin n), ∑ j ∈ J, c j ≤ ∑ i : Fin m, min (r i) (p * J.card) := by
  refine ⟨fun ⟨A, hA, hr, hc⟩ ↦ ?_, fun ⟨hsum, hsub⟩ ↦ ?_⟩
  · have hsum : ∑ i, r i = ∑ j, c j := by
      rw [← hr, ← hc]
      exact sum_rowSum_eq_sum_colSum A
    have hcut := (exists_le_rowSum_colSum_iff_forall_cut p hsum).mp ⟨A, hA, hr, hc⟩
    refine ⟨hsum, fun J ↦ ?_⟩
    set I : Finset (Fin m) := univ.filter fun i ↦ p * J.card ≤ r i
    have hmin : ∑ i : Fin m, min (r i) (p * J.card) = p * I.card * J.card + ∑ i ∈ Iᶜ, r i := by
      rw [← sum_add_sum_compl I (fun i ↦ min (r i) (p * J.card))]
      congr 1
      · calc ∑ i ∈ I, min (r i) (p * J.card)
            = ∑ _i ∈ I, p * J.card := sum_congr rfl fun i hi ↦ min_eq_right (mem_filter.mp hi).2
          _ = I.card * (p * J.card) := by simp
          _ = p * I.card * J.card := by ring
      · refine sum_congr rfl fun i hi ↦ min_eq_left ?_
        have hnot : ¬ p * J.card ≤ r i := by simpa [I] using hi
        omega
    exact hmin ▸ hcut I J
  · rw [exists_le_rowSum_colSum_iff_forall_cut p hsum]
    intro I J
    refine (hsub J).trans ?_
    rw [← sum_add_sum_compl I (fun i ↦ min (r i) (p * J.card))]
    refine add_le_add ?_ (sum_le_sum fun _ _ ↦ min_le_left _ _)
    calc ∑ i ∈ I, min (r i) (p * J.card)
        ≤ ∑ _i ∈ I, p * J.card := sum_le_sum fun _ _ ↦ min_le_right _ _
      _ = I.card * (p * J.card) := by simp
      _ = p * I.card * J.card := by ring

/-- **Brualdi--Ryser bounded matrix realization theorem (row-subset criterion).** By transposition,
there exists `A : Matrix (Fin m) (Fin n) ℕ` with entries at most `p`, row sums `r`, and column sums
`c` if and only if `∑ i, r i = ∑ j, c j` and `∑ i ∈ I, r i ≤ ∑ j, min (c j) (p * |I|)` for every
row subset `I : Finset (Fin m)`. -/
theorem exists_le_rowSum_colSum_iff_forall_row_subset (p : ℕ) (r : Fin m → ℕ) (c : Fin n → ℕ) :
    (∃ A : Matrix (Fin m) (Fin n) ℕ, (∀ i j, A i j ≤ p) ∧ A.rowSum = r ∧ A.colSum = c) ↔
      ∑ i, r i = ∑ j, c j ∧
        ∀ I : Finset (Fin m), ∑ i ∈ I, r i ≤ ∑ j : Fin n, min (c j) (p * I.card) := by
  have htr : (∃ A : Matrix (Fin m) (Fin n) ℕ, (∀ i j, A i j ≤ p) ∧ A.rowSum = r ∧ A.colSum = c) ↔
      ∃ B : Matrix (Fin n) (Fin m) ℕ, (∀ j i, B j i ≤ p) ∧ B.rowSum = c ∧ B.colSum = r :=
    ⟨fun ⟨A, hA, hr, hc⟩ ↦ ⟨Aᵀ, fun j i ↦ hA i j, by simpa using hc, by simpa using hr⟩,
      fun ⟨B, hB, hr, hc⟩ ↦ ⟨Bᵀ, fun i j ↦ hB j i, by simpa using hc, by simpa using hr⟩⟩
  rw [htr, exists_le_rowSum_colSum_iff_forall_subset p c r, eq_comm]

private lemma card_filter_fin_lt_eq {k : ℕ} (hk : k ≤ n) :
    (univ.filter fun j : Fin n ↦ j.val < k).card = k := by
  have hbij : (univ.filter fun j : Fin n ↦ j.val < k) = univ.map (Fin.castLEEmb hk) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨l, hl⟩ ↦ hl ▸ l.isLt⟩
  rw [hbij, card_map, card_fin]

private lemma sum_le_sum_filter_lt_of_antitone {c : Fin n → ℕ} (hc : Antitone c)
    (J : Finset (Fin n)) :
    ∑ j ∈ J, c j ≤ ∑ j : Fin n with j.val < J.card, c j := by
  have hcR : Antitone (fun j : Fin n ↦ (c j : ℝ)) := Nat.mono_cast.comp_antitone hc
  have hreal := TauCeti.sum_le_prefixSum_decSort (fun j : Fin n ↦ (c j : ℝ)) J
  rw [TauCeti.decSort_eq_self_of_antitone hcR, TauCeti.prefixSum_def] at hreal
  exact_mod_cast hreal

/-- **Brualdi--Ryser bounded matrix realization theorem for antitone column sums.** When `c` is
antitone (nonincreasing), a matrix `A : Matrix (Fin m) (Fin n) ℕ` with entries at most `p`, row
sums `r`, and column sums `c` exists if and only if `∑ i, r i = ∑ j, c j` and
`∑ j with j.1 < k, c j ≤ ∑ i, min (r i) (p * k)` for every `k ≤ n`. -/
theorem exists_le_rowSum_colSum_iff_of_antitone (p : ℕ) {r : Fin m → ℕ} {c : Fin n → ℕ}
    (hc : Antitone c) :
    (∃ A : Matrix (Fin m) (Fin n) ℕ, (∀ i j, A i j ≤ p) ∧ A.rowSum = r ∧ A.colSum = c) ↔
      ∑ i, r i = ∑ j, c j ∧
        ∀ k ≤ n, ∑ j : Fin n with j.val < k, c j ≤ ∑ i : Fin m, min (r i) (p * k) := by
  rw [exists_le_rowSum_colSum_iff_forall_subset p r c]
  refine and_congr_right' ⟨fun h k hk ↦ ?_, fun h J ↦ ?_⟩
  · have hk' := h (univ.filter fun j : Fin n ↦ j.val < k)
    rwa [card_filter_fin_lt_eq hk] at hk'
  · have hJ : J.card ≤ n := by simpa using card_le_univ J
    exact (sum_le_sum_filter_lt_of_antitone hc J).trans (h J.card hJ)

/-- **`Fin n` prefix form of Brualdi--Ryser bounded matrix realization.** When `c` is antitone,
a matrix `A : Matrix (Fin m) (Fin n) ℕ` with entries at most `p`, row sums `r`, and column sums
`c` exists if and only if `∑ i, r i = ∑ j, c j` and
`∑ j with j ≤ k, c j ≤ ∑ i, min (r i) (p * (k.1 + 1))` for every `k : Fin n`. -/
theorem exists_le_rowSum_colSum_iff_of_antitone_fin (p : ℕ) {r : Fin m → ℕ} {c : Fin n → ℕ}
    (hc : Antitone c) :
    (∃ A : Matrix (Fin m) (Fin n) ℕ, (∀ i j, A i j ≤ p) ∧ A.rowSum = r ∧ A.colSum = c) ↔
      ∑ i, r i = ∑ j, c j ∧
        ∀ k : Fin n, ∑ j : Fin n with j ≤ k, c j ≤ ∑ i : Fin m, min (r i) (p * (k.val + 1)) := by
  rw [exists_le_rowSum_colSum_iff_of_antitone p hc]
  refine and_congr_right' ⟨fun h k ↦ ?_, fun h k hk ↦ ?_⟩
  · have hk := h (k.val + 1) k.isLt
    have hfilt : (univ.filter fun j : Fin n ↦ j ≤ k) =
        univ.filter fun j : Fin n ↦ j.val < k.val + 1 := by
      ext j
      simp only [mem_filter, mem_univ, true_and, ← Fin.val_fin_le]
      omega
    rwa [hfilt]
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · let k' : Fin n := ⟨k - 1, by omega⟩
      have hk_eq : k'.val + 1 = k := by simp [k']; omega
      have hfilt : (univ.filter fun j : Fin n ↦ j.val < k) =
          univ.filter fun j : Fin n ↦ j ≤ k' := by
        ext j
        simp only [mem_filter, mem_univ, true_and, ← Fin.val_fin_le, k']
        omega
      rw [hfilt, ← hk_eq]
      exact h k'

end BoundedRealization

/-! ### 4. Integer-matrix transfer on `[0, p] ⊆ ℤ` -/

section IntTransfer

variable {m n : ℕ}

private lemma exists_int_icc_zero_iff_exists_nat (p : ℕ) {r : Fin m → ℤ} {c : Fin n → ℤ}
    (hr : ∀ i, 0 ≤ r i) (hc0 : ∀ j, 0 ≤ c j) :
    (∃ A : Matrix (Fin m) (Fin n) ℤ,
      (∀ i j, 0 ≤ A i j ∧ A i j ≤ (p : ℤ)) ∧ A.rowSum = r ∧ A.colSum = c) ↔
      ∃ B : Matrix (Fin m) (Fin n) ℕ,
        (∀ i j, B i j ≤ p) ∧ B.rowSum = (fun i ↦ (r i).toNat) ∧
          B.colSum = (fun j ↦ (c j).toNat) := by
  constructor
  · rintro ⟨A, hA, rfl, rfl⟩
    refine ⟨Matrix.of fun i j ↦ (A i j).toNat, fun i j ↦ ?_, ?_, ?_⟩
    · have hcast : (((A i j).toNat : ℕ) : ℤ) = A i j := Int.toNat_of_nonneg (hA i j).1
      exact Int.ofNat_le.mp (hcast.trans_le (hA i j).2)
    · ext i
      apply Nat.cast_injective (R := ℤ)
      rw [rowSum_apply, Nat.cast_sum, Int.toNat_of_nonneg (hr i), rowSum_apply]
      exact sum_congr rfl fun j _ ↦ Int.toNat_of_nonneg (hA i j).1
    · ext j
      apply Nat.cast_injective (R := ℤ)
      rw [colSum_apply, Nat.cast_sum, Int.toNat_of_nonneg (hc0 j), colSum_apply]
      exact sum_congr rfl fun i _ ↦ Int.toNat_of_nonneg (hA i j).1
  · rintro ⟨B, hB, hrB, hcB⟩
    refine ⟨Matrix.of fun i j ↦ (B i j : ℤ),
      fun i j ↦ ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (hB i j)⟩, ?_, ?_⟩
    · ext i
      have hri := congr_fun hrB i
      rw [rowSum_apply] at hri ⊢
      calc ∑ j : Fin n, (B i j : ℤ) = ((∑ j : Fin n, B i j : ℕ) : ℤ) := (Nat.cast_sum _ _).symm
        _ = ((r i).toNat : ℤ) := by rw [hri]
        _ = r i := Int.toNat_of_nonneg (hr i)
    · ext j
      have hcj := congr_fun hcB j
      rw [colSum_apply] at hcj ⊢
      calc ∑ i : Fin m, (B i j : ℤ) = ((∑ i : Fin m, B i j : ℕ) : ℤ) := (Nat.cast_sum _ _).symm
        _ = ((c j).toNat : ℤ) := by rw [hcj]
        _ = c j := Int.toNat_of_nonneg (hc0 j)

private lemma nat_sum_toNat_eq_iff {r : Fin m → ℤ} {c : Fin n → ℤ}
    (hr : ∀ i : Fin m, 0 ≤ r i) (hc0 : ∀ j : Fin n, 0 ≤ c j) :
    (∑ i : Fin m, (r i).toNat = ∑ j : Fin n, (c j).toNat) ↔ ∑ i, r i = ∑ j, c j := by
  rw [← Nat.cast_inj (R := ℤ), Nat.cast_sum, Nat.cast_sum]
  simp_rw [Int.toNat_of_nonneg (hr _), Int.toNat_of_nonneg (hc0 _)]

private lemma nat_sum_toNat_le_min_iff {r : Fin m → ℤ} {c : Fin n → ℤ}
    {s : Finset (Fin n)} {t : ℕ} {p : ℕ}
    (hr : ∀ i : Fin m, 0 ≤ r i) (hc0 : ∀ j : Fin n, 0 ≤ c j) :
    (∑ j ∈ s, (c j).toNat ≤ ∑ i : Fin m, min (r i).toNat (p * t)) ↔
      ∑ j ∈ s, c j ≤ ∑ i : Fin m, min (r i) ((p : ℤ) * (t : ℤ)) := by
  rw [← Nat.cast_le (α := ℤ), Nat.cast_sum, Nat.cast_sum]
  have hL : (∑ j ∈ s, ((c j).toNat : ℤ)) = ∑ j ∈ s, c j :=
    sum_congr rfl fun j _ ↦ Int.toNat_of_nonneg (hc0 j)
  have hR : (∑ i : Fin m, ((min (r i).toNat (p * t) : ℕ) : ℤ)) =
      ∑ i : Fin m, min (r i) ((p : ℤ) * (t : ℤ)) := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_min, Int.toNat_of_nonneg (hr i), Nat.cast_mul]
  rw [hL, hR]

/-- **Integer-matrix bounded realization theorem (column-subset criterion).** For nonnegative
vectors `r : Fin m → ℤ` and `c : Fin n → ℤ`, an integer matrix `A : Matrix (Fin m) (Fin n) ℤ` with
`0 ≤ A i j ≤ p`, `A.rowSum = r`, and `A.colSum = c` exists if and only if `∑ i, r i = ∑ j, c j` and
`∑ j ∈ J, c j ≤ ∑ i, min (r i) ((p : ℤ) * |J|)` for every `J : Finset (Fin n)`. -/
theorem exists_int_icc_zero_rowSum_colSum_iff_forall_subset (p : ℕ) {r : Fin m → ℤ}
    {c : Fin n → ℤ} (hr : ∀ i, 0 ≤ r i) (hc0 : ∀ j, 0 ≤ c j) :
    (∃ A : Matrix (Fin m) (Fin n) ℤ,
      (∀ i j, 0 ≤ A i j ∧ A i j ≤ (p : ℤ)) ∧ A.rowSum = r ∧ A.colSum = c) ↔
      ∑ i, r i = ∑ j, c j ∧
        ∀ J : Finset (Fin n), ∑ j ∈ J, c j ≤ ∑ i : Fin m, min (r i) ((p : ℤ) * J.card) := by
  rw [exists_int_icc_zero_iff_exists_nat p hr hc0,
    exists_le_rowSum_colSum_iff_forall_subset p, nat_sum_toNat_eq_iff hr hc0]
  exact and_congr_right' (forall_congr' fun J ↦ nat_sum_toNat_le_min_iff hr hc0)

/-- **Integer-matrix bounded realization theorem (`k ≤ n` prefix form).** For nonnegative vectors
`r : Fin m → ℤ` and `c : Fin n → ℤ` with `c` antitone, an integer matrix
`A : Matrix (Fin m) (Fin n) ℤ` satisfying `0 ≤ A i j ≤ p`, `A.rowSum = r`, and `A.colSum = c`
exists if and only if `∑ i, r i = ∑ j, c j` and
`∑ j with j.1 < k, c j ≤ ∑ i, min (r i) ((p : ℤ) * k)` for every `k ≤ n`. -/
theorem exists_int_icc_zero_rowSum_colSum_iff_le_of_antitone (p : ℕ) {r : Fin m → ℤ}
    {c : Fin n → ℤ} (hr : ∀ i, 0 ≤ r i) (hc0 : ∀ j, 0 ≤ c j) (hc : Antitone c) :
    (∃ A : Matrix (Fin m) (Fin n) ℤ,
      (∀ i j, 0 ≤ A i j ∧ A i j ≤ (p : ℤ)) ∧ A.rowSum = r ∧ A.colSum = c) ↔
      ∑ i, r i = ∑ j, c j ∧
        ∀ k ≤ n, ∑ j : Fin n with j.val < k, c j ≤ ∑ i : Fin m, min (r i) ((p : ℤ) * k) := by
  have hcN : Antitone (fun j : Fin n ↦ (c j).toNat) := fun j₁ j₂ hle ↦ by
    rw [← Int.ofNat_le, Int.toNat_of_nonneg (hc0 j₁), Int.toNat_of_nonneg (hc0 j₂)]
    exact hc hle
  rw [exists_int_icc_zero_iff_exists_nat p hr hc0,
    exists_le_rowSum_colSum_iff_of_antitone p hcN, nat_sum_toNat_eq_iff hr hc0]
  exact and_congr_right' (forall₂_congr fun k _ ↦ nat_sum_toNat_le_min_iff hr hc0)

/-- **Integer-matrix bounded realization theorem (`Fin n` prefix form).** For nonnegative vectors
`r : Fin m → ℤ` and `c : Fin n → ℤ` with `c` antitone, an integer matrix
`A : Matrix (Fin m) (Fin n) ℤ` satisfying `0 ≤ A i j ≤ p`, `A.rowSum = r`, and `A.colSum = c`
exists if and only if `∑ i, r i = ∑ j, c j` and
`∑ j with j ≤ k, c j ≤ ∑ i, min (r i) ((p : ℤ) * (k.1 + 1))` for every `k : Fin n`. -/
theorem exists_int_icc_zero_rowSum_colSum_iff_of_antitone (p : ℕ) {r : Fin m → ℤ}
    {c : Fin n → ℤ} (hr : ∀ i, 0 ≤ r i) (hc0 : ∀ j, 0 ≤ c j) (hc : Antitone c) :
    (∃ A : Matrix (Fin m) (Fin n) ℤ,
      (∀ i j, 0 ≤ A i j ∧ A i j ≤ (p : ℤ)) ∧ A.rowSum = r ∧ A.colSum = c) ↔
      ∑ i, r i = ∑ j, c j ∧
        ∀ k : Fin n,
          ∑ j : Fin n with j ≤ k, c j ≤ ∑ i : Fin m, min (r i) ((p : ℤ) * (k.val + 1)) := by
  have hcN : Antitone (fun j : Fin n ↦ (c j).toNat) := fun j₁ j₂ hle ↦ by
    rw [← Int.ofNat_le, Int.toNat_of_nonneg (hc0 j₁), Int.toNat_of_nonneg (hc0 j₂)]
    exact hc hle
  rw [exists_int_icc_zero_iff_exists_nat p hr hc0,
    exists_le_rowSum_colSum_iff_of_antitone_fin p hcN, nat_sum_toNat_eq_iff hr hc0]
  refine and_congr_right' (forall_congr' fun k ↦ ?_)
  simpa only [Nat.cast_add, Nat.cast_one] using
    (nat_sum_toNat_le_min_iff (s := univ.filter fun j : Fin n ↦ j ≤ k) (t := k.val + 1) hr hc0)

end IntTransfer

/-! ### 5. Nontrivial positive and negative sharpness witnesses at `p = 2` on `Fin 2` -/

section Witnesses

/-- Nontrivial positive witness at `p = 2` on `Fin 2 × Fin 2` with antitone line sums
`r = ![3, 2]` and `c = ![3, 2]`: realized by a `{0, 1, 2}`-matrix and a maximum integral flow of
value `5`, whereas no `{0, 1}`-matrix (`p = 1`) realizes `(r, c)`. -/
theorem exists_bounded_realization_fin2_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℕ)
      (f : TauCeti.Flow (bipartiteBoundedCap 2 ![3, 2] ![3, 2]) .source .sink),
      (∀ i j, A i j ≤ 2) ∧ A.rowSum = ![3, 2] ∧ A.colSum = ![3, 2] ∧
        f.val = 5 ∧ f.IsMaximum ∧ bipartiteBoundedFlowToMatrix f = A ∧
        ¬∃ B : Matrix (Fin 2) (Fin 2) ℕ,
          (∀ i j, B i j ≤ 1) ∧ B.rowSum = ![3, 2] ∧ B.colSum = ![3, 2] := by
  let A : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else 1
  have hA : ∀ i j, A i j ≤ 2 := fun i j ↦ by dsimp [A]; split_ifs <;> omega
  have hr : A.rowSum = ![3, 2] := by
    ext i; fin_cases i <;> simp [A, rowSum_apply, Fin.sum_univ_two]
  have hc : A.colSum = ![3, 2] := by
    ext j; fin_cases j <;> simp [A, colSum_apply, Fin.sum_univ_two]
  refine ⟨A, matrixToBipartiteBoundedFlow A hA hr hc, hA, hr, hc, ?_,
    isMaximum_matrixToBipartiteBoundedFlow A hA hr hc,
    bipartiteBoundedFlowToMatrix_matrixToBipartiteBoundedFlow A hA hr hc, ?_⟩
  · rw [val_matrixToBipartiteBoundedFlow]; simp [Fin.sum_univ_two]
  · rintro ⟨B, hB, hrB, -⟩
    have h0 : B.rowSum 0 = 3 := by rw [hrB]; rfl
    rw [rowSum_apply, Fin.sum_univ_two] at h0
    have h00 := hB 0 0
    have h01 := hB 0 1
    omega

/-- Nontrivial negative sharpness witness at `p = 2` on `Fin 2 × Fin 2` with antitone line sums
`r = ![3, 1]` and `c = ![4, 0]`: every entry of `r` and `c` is at most `2 * 2 = 4`, total sums
agree (`∑ i, r i = 4 = ∑ j, c j`), and `(r, c)` is realizable at `p = 3`, yet the `k = 1` prefix
bound fails (`4 > min 3 2 + min 1 2 = 3`), so neither a `{0, 1, 2}`-matrix nor a flow of value `4`
exists at `p = 2`. -/
theorem not_exists_bounded_realization_fin2_two_obstruction :
    Antitone (![3, 1] : Fin 2 → ℕ) ∧ Antitone (![4, 0] : Fin 2 → ℕ) ∧
      (∀ i : Fin 2, (![3, 1] : Fin 2 → ℕ) i ≤ 4) ∧
      (∀ j : Fin 2, (![4, 0] : Fin 2 → ℕ) j ≤ 4) ∧
      (∑ i : Fin 2, (![3, 1] : Fin 2 → ℕ) i) = (∑ j : Fin 2, (![4, 0] : Fin 2 → ℕ) j) ∧
      (∃ B : Matrix (Fin 2) (Fin 2) ℕ,
        (∀ i j, B i j ≤ 3) ∧ B.rowSum = ![3, 1] ∧ B.colSum = ![4, 0]) ∧
      (¬∃ A : Matrix (Fin 2) (Fin 2) ℕ,
        (∀ i j, A i j ≤ 2) ∧ A.rowSum = ![3, 1] ∧ A.colSum = ![4, 0]) ∧
      (¬∃ f : TauCeti.Flow (bipartiteBoundedCap 2 ![3, 1] ![4, 0]) .source .sink,
        f.val = ∑ i : Fin 2, ((![3, 1] : Fin 2 → ℕ) i : ℤ)) := by
  have hr_anti : Antitone (![3, 1] : Fin 2 → ℕ) := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hc_anti : Antitone (![4, 0] : Fin 2 → ℕ) := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hr_le : ∀ i : Fin 2, (![3, 1] : Fin 2 → ℕ) i ≤ 4 := fun i ↦ by fin_cases i <;> simp
  have hc_le : ∀ j : Fin 2, (![4, 0] : Fin 2 → ℕ) j ≤ 4 := fun j ↦ by fin_cases j <;> simp
  have hsum : (∑ i : Fin 2, (![3, 1] : Fin 2 → ℕ) i) = ∑ j : Fin 2, (![4, 0] : Fin 2 → ℕ) j := rfl
  have hp3 : ∃ B : Matrix (Fin 2) (Fin 2) ℕ,
      (∀ i j, B i j ≤ 3) ∧ B.rowSum = ![3, 1] ∧ B.colSum = ![4, 0] := by
    refine ⟨Matrix.of fun i j ↦ if j = 0 then (if i = 0 then 3 else 1) else 0,
      fun i j ↦ by dsimp; split_ifs <;> omega, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [rowSum_apply]
    · ext j; fin_cases j <;> simp [colSum_apply, Fin.sum_univ_two]
  have hno : ¬∃ A : Matrix (Fin 2) (Fin 2) ℕ,
      (∀ i j, A i j ≤ 2) ∧ A.rowSum = ![3, 1] ∧ A.colSum = ![4, 0] := by
    rw [exists_le_rowSum_colSum_iff_of_antitone_fin 2 hc_anti]
    rintro ⟨-, hpref⟩
    have h0 := hpref 0
    simp [sum_filter, Fin.sum_univ_two] at h0
  exact ⟨hr_anti, hc_anti, hr_le, hc_le, hsum, hp3, hno,
    fun hf ↦ hno ((exists_le_rowSum_colSum_iff_exists_bipartiteBoundedFlow 2 hsum).mpr hf)⟩

/-- Sharpness of the `Antitone c` hypothesis in `exists_le_rowSum_colSum_iff_of_antitone` at
`p = 2` on `Fin 2 × Fin 2`: for `r = ![3, 1]` and non-antitone `c = ![0, 4]`, total sums agree and
every prefix inequality `k ≤ 2` holds, yet no `{0, 1, 2}`-matrix realizes `(r, c)`. -/
theorem not_exists_bounded_realization_fin2_two_not_antitone :
    (∑ i : Fin 2, (![3, 1] : Fin 2 → ℕ) i) = (∑ j : Fin 2, (![0, 4] : Fin 2 → ℕ) j) ∧
      (∀ k ≤ 2, ∑ j : Fin 2 with j.val < k, (![0, 4] : Fin 2 → ℕ) j ≤
        ∑ i : Fin 2, min ((![3, 1] : Fin 2 → ℕ) i) (2 * k)) ∧
      ¬∃ A : Matrix (Fin 2) (Fin 2) ℕ,
        (∀ i j, A i j ≤ 2) ∧ A.rowSum = ![3, 1] ∧ A.colSum = ![0, 4] := by
  refine ⟨rfl, fun k hk ↦ ?_, ?_⟩
  · interval_cases k <;> simp [sum_filter, Fin.sum_univ_two]
  · rw [exists_le_rowSum_colSum_iff_forall_subset 2]
    rintro ⟨-, hsub⟩
    have h1 := hsub {1}
    simp [Fin.sum_univ_two] at h1

end Witnesses

end Matrix
