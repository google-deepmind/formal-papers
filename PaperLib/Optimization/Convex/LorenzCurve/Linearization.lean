/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.EquivFin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.SuccPred
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Big-$M$ Permutation Sorting and Secant Lorenz Valid Inequalities

Reusable mixed-integer optimization infrastructure for decision-driven Lorenz curves and Gini
objectives over finite sets:

1. **Canonical ascending rearrangement (`PaperLib.Optimization.sortedOnFinset`)**: enumeration
   invariance (`Fin m ≃ S`), monotonicity, sum preservation, value attainment, and extremal bounds.
2. **Binary/fractional rank matrices & Big-$M$ sorting (`PaperLib.Optimization.IsBinaryRankMatrix`,
   `PaperLib.Optimization.IsLPFractionalRankMatrix`, `PaperLib.Optimization.IsBigMSorted`)**:
   bijection round-trips and uniqueness, existence, and bilinear equivalence
   (`PaperLib.Optimization.IsSummedRanked`).
3. **Secant Lorenz valid inequalities & LP tightening**: trapezoid weights, three-trapezoid
   identity, monotone secant bounds, `m ≤ 3` equality, `m = 4` strictness, and LP separation.

## Main declarations

- `PaperLib.Optimization.sortedOnFinset`, `PaperLib.Optimization.incSort_comp_equiv_card`,
  `PaperLib.Optimization.incSort_comp_equiv`, `PaperLib.Optimization.sortedOnFinset_monotone`,
  `PaperLib.Optimization.sum_sortedOnFinset`,
  `PaperLib.Optimization.sortedOnFinset_zero_le_of_mem`,
  `PaperLib.Optimization.exists_mem_eq_sortedOnFinset_zero`,
  `PaperLib.Optimization.le_sortedOnFinset_last_of_mem`,
  `PaperLib.Optimization.exists_mem_eq_sortedOnFinset_last`
- `PaperLib.Optimization.IsBinaryRankMatrix`, `PaperLib.Optimization.IsLPFractionalRankMatrix`,
  `PaperLib.Optimization.IsBinaryRankMatrix.isLPFractionalRankMatrix`,
  `PaperLib.Optimization.IsLPFractionalRankMatrix.card_eq`,
  `PaperLib.Optimization.IsBinaryRankMatrix.card_eq`,
  `PaperLib.Optimization.rankEquivOfBinaryMatrix`,
  `PaperLib.Optimization.binaryRankMatrixOfEquiv`,
  `PaperLib.Optimization.binaryRankMatrixOfEquiv_isBinaryRankMatrix`
- `PaperLib.Optimization.IsBigMSorted`, `PaperLib.Optimization.isBigMSorted_one_iff`,
  `PaperLib.Optimization.IsSummedRanked`,
  `PaperLib.Optimization.IsBigMSorted.eq_apply_rankEquiv`,
  `PaperLib.Optimization.IsBigMSorted.eq_incSort_rankEquiv`,
  `PaperLib.Optimization.IsBigMSorted.eq_sortedOnFinset`,
  `PaperLib.Optimization.exists_isBinaryRankMatrix_isBigMSorted`,
  `PaperLib.Optimization.exists_isBigMSorted_iff_isSummedRanked`
- `PaperLib.Optimization.trapezoid_sum_eq_lorenz_weights`,
  `PaperLib.Optimization.three_trapezoid_secant_identity`,
  `PaperLib.Optimization.secantLorenz_ineq_endpoints`,
  `PaperLib.Optimization.secantLorenz_ineq`,
  `PaperLib.Optimization.secantLorenz_valid_sortedOnFinset`,
  `PaperLib.Optimization.secantLorenz_valid_of_card_eq`,
  `PaperLib.Optimization.exists_secantLorenz_bounds`,
  `PaperLib.Optimization.secantLorenz_eq_of_le_three`,
  `PaperLib.Optimization.secantLorenz_strict_fin4`,
  `PaperLib.Optimization.not_secantLorenz_of_loose_bounds`,
  `PaperLib.Optimization.lorenz_obj_le_sum_of_nonempty`,
  `PaperLib.Optimization.lorenz_obj_le_sum_of_secant`,
  `PaperLib.Optimization.lpRelaxation_secant_gap`

## References

- Joseph L. Gastwirth, *A General Definition of the Lorenz Curve*, Econometrica 39 (1971),
  1037–1039, doi:10.2307/1909675.
- Albert W. Marshall, Ingram Olkin, Barry C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications* (2nd ed.), Springer, 2011, doi:10.1007/978-0-387-68276-1.
- George L. Nemhauser, Laurence A. Wolsey, *Integer and Combinatorial Optimization*, Wiley, 1988,
  doi:10.1002/9781118627372.
* Douglas Alem, Aakil M. Caunhye, Alfredo Moreno, *Revisiting Gini for equitable humanitarian
  logistics*, arXiv:2106.12686 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace PaperLib.Optimization

/-! ### 1. Canonical ascending rearrangement on a `Finset` -/

section SortedOnFinset

variable {α : Type*}

/-- Canonical ascending rearrangement of `c : α → ℝ` on `S : Finset α`, defined via
`TauCeti.incSort` along `S.equivFin.symm : Fin S.card ≃ S`. -/
noncomputable def sortedOnFinset (S : Finset α) (c : α → ℝ) : Fin S.card → ℝ :=
  TauCeti.incSort (fun i ↦ c (S.equivFin.symm i))

/-- Definitional unfolding of `sortedOnFinset`. -/
theorem sortedOnFinset_def (S : Finset α) (c : α → ℝ) :
    sortedOnFinset S c = TauCeti.incSort (fun i ↦ c (S.equivFin.symm i)) := by
  rw [sortedOnFinset]

/-- Enumeration invariance on `Fin S.card`: sorting along any `e : Fin S.card ≃ S` yields
`sortedOnFinset S c`. -/
theorem incSort_comp_equiv_card (S : Finset α) (c : α → ℝ) (e : Fin S.card ≃ S) :
    TauCeti.incSort (fun i ↦ c (e i).val) = sortedOnFinset S c := by
  have hcomp : (fun i ↦ c (e i).val) =
    (fun k ↦ c (S.equivFin.symm k).val) ∘ e.trans S.equivFin := by
    ext i; simp
  rw [hcomp, TauCeti.incSort_comp_perm, sortedOnFinset_def]

/-- Enumeration invariance for `hm : S.card = m`: sorting along any `e : Fin m ≃ S` equals
`sortedOnFinset S c ∘ finCongr hm.symm`. -/
theorem incSort_comp_equiv {m : ℕ} (S : Finset α) (c : α → ℝ) (hm : S.card = m) (e : Fin m ≃ S) :
    TauCeti.incSort (fun i ↦ c (e i).val) = sortedOnFinset S c ∘ finCongr hm.symm := by
  cases hm; rw [finCongr_refl, Equiv.coe_refl, Function.comp_id]
  exact incSort_comp_equiv_card S c e

/-- `sortedOnFinset S c` is monotone (nondecreasing). -/
theorem sortedOnFinset_monotone (S : Finset α) (c : α → ℝ) : Monotone (sortedOnFinset S c) :=
  TauCeti.incSort_monotone _

/-- Summing `sortedOnFinset S c` over `Fin S.card` recovers `∑ a ∈ S, c a`. -/
@[simp, grind =]
theorem sum_sortedOnFinset (S : Finset α) (c : α → ℝ) :
    ∑ j : Fin S.card, sortedOnFinset S c j = ∑ a ∈ S, c a := by
  rw [sortedOnFinset_def, TauCeti.sum_incSort,
    Fintype.sum_equiv S.equivFin.symm _ (fun a : S ↦ c a.val) fun _ ↦ rfl, Finset.sum_coe_sort]

/-- Every coordinate of `sortedOnFinset S c` equals `c a` for some `a ∈ S`. -/
theorem sortedOnFinset_mem_image (S : Finset α) (c : α → ℝ) (j : Fin S.card) :
    ∃ a ∈ S, sortedOnFinset S c j = c a := by
  rw [sortedOnFinset_def, TauCeti.incSort_def]
  exact ⟨(S.equivFin.symm (Tuple.sort (fun i ↦ c (S.equivFin.symm i).val) j)).val,
    (S.equivFin.symm _).property, rfl⟩

/-- Every value `c a` for `a ∈ S` appears in `sortedOnFinset S c`. -/
theorem exists_eq_sortedOnFinset_of_mem (S : Finset α) (c : α → ℝ) {a : α} (ha : a ∈ S) :
    ∃ j : Fin S.card, sortedOnFinset S c j = c a := by
  refine ⟨(Tuple.sort (fun i ↦ c (S.equivFin.symm i).val)).symm (S.equivFin ⟨a, ha⟩), ?_⟩
  rw [sortedOnFinset_def, TauCeti.incSort_def]; simp

/-- Uniform lower bounds on `S` transfer to every coordinate of `sortedOnFinset S c`. -/
theorem le_sortedOnFinset_of_forall_le {S : Finset α} {c : α → ℝ} {L : ℝ}
    (hL : ∀ a ∈ S, L ≤ c a) (j : Fin S.card) : L ≤ sortedOnFinset S c j := by
  obtain ⟨a, ha, hja⟩ := sortedOnFinset_mem_image S c j; exact hja ▸ hL a ha

/-- Nonnegativity on `S` transfers to every coordinate of `sortedOnFinset S c`. -/
theorem sortedOnFinset_nonneg {S : Finset α} {c : α → ℝ}
    (hc : ∀ a ∈ S, 0 ≤ c a) (j : Fin S.card) : 0 ≤ sortedOnFinset S c j :=
  le_sortedOnFinset_of_forall_le hc j

/-- Uniform upper bounds on `S` transfer to every coordinate of `sortedOnFinset S c`. -/
theorem sortedOnFinset_le_of_forall_le {S : Finset α} {c : α → ℝ} {M : ℝ}
    (hM : ∀ a ∈ S, c a ≤ M) (j : Fin S.card) : sortedOnFinset S c j ≤ M := by
  obtain ⟨a, ha, hja⟩ := sortedOnFinset_mem_image S c j; exact hja ▸ hM a ha

/-- The first entry `sortedOnFinset S c ⟨0, h⟩` is at most `c a` for every `a ∈ S`. -/
theorem sortedOnFinset_zero_le_of_mem {S : Finset α} {c : α → ℝ} {a : α} (ha : a ∈ S)
    (h : 0 < S.card) : sortedOnFinset S c ⟨0, h⟩ ≤ c a := by
  obtain ⟨j, hj⟩ := exists_eq_sortedOnFinset_of_mem S c ha
  exact hj ▸ sortedOnFinset_monotone S c (Fin.le_def.mpr (Nat.zero_le _))

/-- There exists `a ∈ S` attaining `sortedOnFinset S c ⟨0, h⟩`. -/
theorem exists_mem_eq_sortedOnFinset_zero (S : Finset α) (c : α → ℝ) (h : 0 < S.card) :
    ∃ a ∈ S, sortedOnFinset S c ⟨0, h⟩ = c a := sortedOnFinset_mem_image S c ⟨0, h⟩

/-- Every `c a` for `a ∈ S` is at most `sortedOnFinset S c ⟨S.card - 1, _⟩`. -/
theorem le_sortedOnFinset_last_of_mem {S : Finset α} {c : α → ℝ} {a : α} (ha : a ∈ S)
    (h : 0 < S.card) : c a ≤ sortedOnFinset S c ⟨S.card - 1, Nat.sub_lt h Nat.one_pos⟩ := by
  obtain ⟨j, hj⟩ := exists_eq_sortedOnFinset_of_mem S c ha
  exact hj ▸ sortedOnFinset_monotone S c (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt))

/-- There exists `a ∈ S` attaining `sortedOnFinset S c ⟨S.card - 1, _⟩`. -/
theorem exists_mem_eq_sortedOnFinset_last (S : Finset α) (c : α → ℝ) (h : 0 < S.card) :
    ∃ a ∈ S, sortedOnFinset S c ⟨S.card - 1, Nat.sub_lt h Nat.one_pos⟩ = c a :=
  sortedOnFinset_mem_image S c ⟨S.card - 1, Nat.sub_lt h Nat.one_pos⟩

end SortedOnFinset

/-! ### 2. Binary and fractional rank matrices -/

section RankMatrix

variable {α : Type*} {m : ℕ}

/-- Binary rank assignment matrix on `S × Fin m`: `{0, 1}` entries on `S` with unit row and
column sums. -/
def IsBinaryRankMatrix (S : Finset α) (O : α → Fin m → ℝ) : Prop :=
  (∀ a ∈ S, ∀ j : Fin m, O a j = 0 ∨ O a j = 1) ∧
    (∀ a ∈ S, ∑ j : Fin m, O a j = 1) ∧ (∀ j : Fin m, ∑ a ∈ S, O a j = 1)

/-- Definitional unfolding of `IsBinaryRankMatrix`. -/
theorem isBinaryRankMatrix_def (S : Finset α) (O : α → Fin m → ℝ) :
    IsBinaryRankMatrix S O = ((∀ a ∈ S, ∀ j : Fin m, O a j = 0 ∨ O a j = 1) ∧
      (∀ a ∈ S, ∑ j : Fin m, O a j = 1) ∧ (∀ j : Fin m, ∑ a ∈ S, O a j = 1)) := by
  rw [IsBinaryRankMatrix]

@[grind =]
theorem isBinaryRankMatrix_iff (S : Finset α) (O : α → Fin m → ℝ) :
    IsBinaryRankMatrix S O ↔ (∀ a ∈ S, ∀ j : Fin m, O a j = 0 ∨ O a j = 1) ∧
      (∀ a ∈ S, ∑ j : Fin m, O a j = 1) ∧ (∀ j : Fin m, ∑ a ∈ S, O a j = 1) := by
  rw [IsBinaryRankMatrix]

/-- LP-fractional rank assignment matrix on `S × Fin m`: `[0, 1]` entries on `S` with unit row
and column sums. -/
def IsLPFractionalRankMatrix (S : Finset α) (O : α → Fin m → ℝ) : Prop :=
  (∀ a ∈ S, ∀ j : Fin m, 0 ≤ O a j ∧ O a j ≤ 1) ∧
    (∀ a ∈ S, ∑ j : Fin m, O a j = 1) ∧ (∀ j : Fin m, ∑ a ∈ S, O a j = 1)

/-- Definitional unfolding of `IsLPFractionalRankMatrix`. -/
theorem isLPFractionalRankMatrix_def (S : Finset α) (O : α → Fin m → ℝ) :
    IsLPFractionalRankMatrix S O = ((∀ a ∈ S, ∀ j : Fin m, 0 ≤ O a j ∧ O a j ≤ 1) ∧
      (∀ a ∈ S, ∑ j : Fin m, O a j = 1) ∧ (∀ j : Fin m, ∑ a ∈ S, O a j = 1)) := by
  rw [IsLPFractionalRankMatrix]

@[grind =]
theorem isLPFractionalRankMatrix_iff (S : Finset α) (O : α → Fin m → ℝ) :
    IsLPFractionalRankMatrix S O ↔ (∀ a ∈ S, ∀ j : Fin m, 0 ≤ O a j ∧ O a j ≤ 1) ∧
      (∀ a ∈ S, ∑ j : Fin m, O a j = 1) ∧ (∀ j : Fin m, ∑ a ∈ S, O a j = 1) := by
  rw [IsLPFractionalRankMatrix]

/-- Every binary rank matrix is an LP-fractional rank matrix. -/
theorem IsBinaryRankMatrix.isLPFractionalRankMatrix {S : Finset α} {O : α → Fin m → ℝ}
    (hO : IsBinaryRankMatrix S O) : IsLPFractionalRankMatrix S O :=
  ⟨fun a ha j ↦ by rcases hO.1 a ha j with h | h <;> rw [h] <;> norm_num, hO.2.1, hO.2.2⟩

/-- Entries of a binary rank matrix on `S` are nonnegative. -/
theorem IsBinaryRankMatrix.nonneg {S : Finset α} {O : α → Fin m → ℝ}
    (hO : IsBinaryRankMatrix S O) {a : α} (ha : a ∈ S) (j : Fin m) : 0 ≤ O a j :=
  (hO.isLPFractionalRankMatrix.1 a ha j).1

/-- Entries of a binary rank matrix on `S` are at most `1`. -/
theorem IsBinaryRankMatrix.le_one {S : Finset α} {O : α → Fin m → ℝ}
    (hO : IsBinaryRankMatrix S O) {a : α} (ha : a ∈ S) (j : Fin m) : O a j ≤ 1 :=
  (hO.isLPFractionalRankMatrix.1 a ha j).2

/-- Any LP-fractional rank matrix on `S × Fin m` forces `S.card = m`. -/
theorem IsLPFractionalRankMatrix.card_eq {S : Finset α} {O : α → Fin m → ℝ}
    (hO : IsLPFractionalRankMatrix S O) : S.card = m := by
  have hrows : ∑ a ∈ S, ∑ j : Fin m, O a j = (S.card : ℝ) := by
    rw [Finset.sum_congr rfl fun a ha ↦ hO.2.1 a ha]; simp
  have hcols : ∑ a ∈ S, ∑ j : Fin m, O a j = (m : ℝ) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ ↦ hO.2.2 j]; simp
  exact Nat.cast_injective (R := ℝ) (hrows.symm.trans hcols)

/-- Any binary rank matrix on `S × Fin m` forces `S.card = m`. -/
theorem IsBinaryRankMatrix.card_eq {S : Finset α} {O : α → Fin m → ℝ}
    (hO : IsBinaryRankMatrix S O) : S.card = m := hO.isLPFractionalRankMatrix.card_eq

/-- Every `a ∈ S` is assigned a unique rank `j : Fin m` with `O a j = 1`. -/
theorem IsBinaryRankMatrix.existsUnique_rank {S : Finset α} {O : α → Fin m → ℝ}
    (hO : IsBinaryRankMatrix S O) {a : α} (ha : a ∈ S) : ∃! j : Fin m, O a j = 1 := by
  have hex : ∃ j : Fin m, O a j = 1 := by
    by_contra hnone; push Not at hnone
    have hsum := hO.2.1 a ha
    rw [Finset.sum_eq_zero fun j _ ↦ (hO.1 a ha j).resolve_right (hnone j)] at hsum
    norm_num at hsum
  rcases hex with ⟨j₀, hj₀⟩
  refine ⟨j₀, hj₀, fun j hj ↦ ?_⟩
  by_contra hne
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {j, j₀})
    fun k _ _ ↦ hO.nonneg ha k
  rw [Finset.sum_pair hne] at hle; linarith [hO.2.1 a ha]

/-- For `a ∈ S` with `O a j₀ = 1`, every other rank `j ≠ j₀` satisfies `O a j = 0`. -/
theorem IsBinaryRankMatrix.eq_zero_of_rank_ne {S : Finset α} {O : α → Fin m → ℝ}
    (hO : IsBinaryRankMatrix S O) {a : α} (ha : a ∈ S) {j₀ j : Fin m}
    (hj₀ : O a j₀ = 1) (hne : j ≠ j₀) : O a j = 0 :=
  (hO.1 a ha j).resolve_right fun h1 ↦ hne ((hO.existsUnique_rank ha).unique h1 hj₀)

/-- Every rank `j : Fin m` is assigned to a unique element `a : S` with `O a.1 j = 1`. -/
theorem IsBinaryRankMatrix.existsUnique_elem {S : Finset α} {O : α → Fin m → ℝ}
    (hO : IsBinaryRankMatrix S O) (j : Fin m) : ∃! a : S, O a.val j = 1 := by
  classical
  have hex : ∃ a ∈ S, O a j = 1 := by
    by_contra hnone; push Not at hnone
    have hsum := hO.2.2 j
    rw [Finset.sum_eq_zero fun a ha ↦ (hO.1 a ha j).resolve_right (hnone a ha)] at hsum
    norm_num at hsum
  rcases hex with ⟨a₀, ha₀, hOa₀⟩
  refine ⟨⟨a₀, ha₀⟩, hOa₀, fun ⟨a, ha⟩ hOa ↦ Subtype.ext ?_⟩
  by_contra hne
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr ha₀⟩)
    fun b hb _ ↦ hO.nonneg hb j
  rw [Finset.sum_pair hne] at hle; linarith [hO.2.2 j]

/-- For `a ∈ S` with `O a j = 1`, every `b ∈ S` with `b ≠ a` satisfies `O b j = 0`. -/
theorem IsBinaryRankMatrix.eq_zero_of_elem_ne {S : Finset α} {O : α → Fin m → ℝ}
    (hO : IsBinaryRankMatrix S O) {a b : α} (ha : a ∈ S) (hb : b ∈ S) {j : Fin m}
    (ha1 : O a j = 1) (hne : b ≠ a) : O b j = 0 :=
  (hO.1 b hb j).resolve_right fun h1 ↦ hne <| congrArg Subtype.val <|
    ExistsUnique.unique (hO.existsUnique_elem j) (y₁ := ⟨b, hb⟩) (y₂ := ⟨a, ha⟩) h1 ha1

/-- Unbundled unique-element characterization for each rank `j : Fin m`. -/
theorem IsBinaryRankMatrix.exists_mem_eq_one_and_eq_zero {S : Finset α} {O : α → Fin m → ℝ}
    (hO : IsBinaryRankMatrix S O) (j : Fin m) :
    ∃ a ∈ S, O a j = 1 ∧ ∀ b ∈ S, b ≠ a → O b j = 0 := by
  obtain ⟨⟨a, ha⟩, ha1, _⟩ := hO.existsUnique_elem j
  exact ⟨a, ha, ha1, fun b hb hne ↦ hO.eq_zero_of_elem_ne ha hb ha1 hne⟩

/-- Bijection `Fin m ≃ S` extracted from `hO : IsBinaryRankMatrix S O`, mapping rank `j` to the
unique element `a ∈ S` with `O a j = 1`. -/
noncomputable def rankEquivOfBinaryMatrix {S : Finset α} {O : α → Fin m → ℝ}
    (hO : IsBinaryRankMatrix S O) : Fin m ≃ S where
  toFun j := (hO.existsUnique_elem j).choose
  invFun a := (hO.existsUnique_rank a.property).choose
  left_inv j := ((hO.existsUnique_rank ((hO.existsUnique_elem j).choose).property).choose_spec.2 j
    (hO.existsUnique_elem j).choose_spec.1).symm
  right_inv a := ((hO.existsUnique_elem _).choose_spec.2 a
    (hO.existsUnique_rank a.property).choose_spec.1).symm

/-- For every `j : Fin m`, `O (rankEquivOfBinaryMatrix hO j).1 j = 1`. -/
theorem rankEquivOfBinaryMatrix_apply_eq_one {S : Finset α} {O : α → Fin m → ℝ}
    (hO : IsBinaryRankMatrix S O) (j : Fin m) : O (rankEquivOfBinaryMatrix hO j).val j = 1 :=
  (hO.existsUnique_elem j).choose_spec.1

/-- For `a ∈ S`, `O a j = 1 ↔ (rankEquivOfBinaryMatrix hO j).1 = a`. -/
theorem matrix_eq_one_iff_rankEquiv {S : Finset α} {O : α → Fin m → ℝ}
    (hO : IsBinaryRankMatrix S O) {a : α} (ha : a ∈ S) (j : Fin m) :
    O a j = 1 ↔ (rankEquivOfBinaryMatrix hO j).val = a :=
  ⟨fun h1 ↦ congrArg Subtype.val ((hO.existsUnique_elem j).choose_spec.2 ⟨a, ha⟩ h1).symm,
    fun heq ↦ heq ▸ rankEquivOfBinaryMatrix_apply_eq_one hO j⟩

/-- For `a ∈ S`, `O a j = 0 ↔ (rankEquivOfBinaryMatrix hO j).1 ≠ a`. -/
theorem matrix_eq_zero_iff_rankEquiv {S : Finset α} {O : α → Fin m → ℝ}
    (hO : IsBinaryRankMatrix S O) {a : α} (ha : a ∈ S) (j : Fin m) :
    O a j = 0 ↔ (rankEquivOfBinaryMatrix hO j).val ≠ a :=
  ⟨fun h0 heq ↦ by linarith [(matrix_eq_one_iff_rankEquiv hO ha j).mpr heq],
    fun hne ↦ hO.eq_zero_of_elem_ne (rankEquivOfBinaryMatrix hO j).property ha
      (rankEquivOfBinaryMatrix_apply_eq_one hO j) (Ne.symm hne)⟩

/-- For every `a : S`, `O a.1 ((rankEquivOfBinaryMatrix hO).symm a) = 1`. -/
theorem matrix_apply_symm_rankEquiv {S : Finset α} {O : α → Fin m → ℝ}
    (hO : IsBinaryRankMatrix S O) (a : S) : O a.val ((rankEquivOfBinaryMatrix hO).symm a) = 1 :=
  (matrix_eq_one_iff_rankEquiv hO a.property _).mpr (by simp)

/-- For `a : S` and `j : Fin m`, `(rankEquivOfBinaryMatrix hO).symm a = j ↔ O a.1 j = 1`. -/
theorem rankEquiv_symm_eq_iff {S : Finset α} {O : α → Fin m → ℝ}
    (hO : IsBinaryRankMatrix S O) (a : S) (j : Fin m) :
    (rankEquivOfBinaryMatrix hO).symm a = j ↔ O a.val j = 1 := by
  rw [Equiv.symm_apply_eq, matrix_eq_one_iff_rankEquiv hO a.property j, Subtype.ext_iff, eq_comm]

/-- Binary rank assignment matrix constructed from any bijection `e : Fin m ≃ S`. -/
noncomputable def binaryRankMatrixOfEquiv {S : Finset α} (e : Fin m ≃ S) : α → Fin m → ℝ := by
  classical
  exact fun a j ↦ if (e j).val = a then 1 else 0

/-- Definitional unfolding of `binaryRankMatrixOfEquiv`. -/
theorem binaryRankMatrixOfEquiv_def {S : Finset α} (e : Fin m ≃ S) (a : α) (j : Fin m) :
    binaryRankMatrixOfEquiv e a j = @ite ℝ ((e j).val = a) (Classical.propDecidable _) 1 0 := by
  rw [binaryRankMatrixOfEquiv]

@[simp, grind =]
theorem binaryRankMatrixOfEquiv_apply_self {S : Finset α} (e : Fin m ≃ S) (j : Fin m) :
    binaryRankMatrixOfEquiv e (e j).val j = 1 := by
  classical
  simp [binaryRankMatrixOfEquiv]

@[simp]
theorem binaryRankMatrixOfEquiv_apply_of_ne {S : Finset α} (e : Fin m ≃ S) {a : α} {j : Fin m}
    (hne : (e j).val ≠ a) : binaryRankMatrixOfEquiv e a j = 0 := by
  classical
  simp [binaryRankMatrixOfEquiv, hne]

@[simp, grind =]
theorem binaryRankMatrixOfEquiv_eq_one_iff {S : Finset α} (e : Fin m ≃ S) (a : α) (j : Fin m) :
    binaryRankMatrixOfEquiv e a j = 1 ↔ (e j).val = a := by
  classical
  simp [binaryRankMatrixOfEquiv]

@[simp, grind =]
theorem binaryRankMatrixOfEquiv_eq_zero_iff {S : Finset α} (e : Fin m ≃ S) (a : α) (j : Fin m) :
    binaryRankMatrixOfEquiv e a j = 0 ↔ (e j).val ≠ a := by
  classical
  simp [binaryRankMatrixOfEquiv]

/-- The matrix `binaryRankMatrixOfEquiv e` is a valid binary rank assignment matrix on `S`. -/
theorem binaryRankMatrixOfEquiv_isBinaryRankMatrix {S : Finset α} (e : Fin m ≃ S) :
    IsBinaryRankMatrix S (binaryRankMatrixOfEquiv e) := by
  classical
  refine ⟨fun a _ j ↦ ?_, fun a ha ↦ ?_, fun j ↦ ?_⟩
  · by_cases h : (e j).val = a <;> simp [binaryRankMatrixOfEquiv, h]
  · have hrow : ∀ j : Fin m, binaryRankMatrixOfEquiv e a j =
        if j = e.symm ⟨a, ha⟩ then (1 : ℝ) else 0 := fun j ↦ by
      by_cases hj : j = e.symm ⟨a, ha⟩
      · subst hj; simp
      · have hne : (e j).val ≠ a := fun h ↦ hj ((e.symm_apply_eq.mpr (Subtype.ext h.symm)).symm)
        simp [hj, hne]
    simp_rw [hrow]; simp
  · have hcol : ∀ a ∈ S, binaryRankMatrixOfEquiv e a j =
        if (e j).val = a then (1 : ℝ) else 0 := fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl hcol, Finset.sum_ite_eq S (e j).val (fun _ ↦ (1 : ℝ))]
    simp [(e j).property]

@[simp, grind =]
theorem rankEquivOfBinaryMatrix_binaryRankMatrixOfEquiv {S : Finset α} (e : Fin m ≃ S) :
    rankEquivOfBinaryMatrix (binaryRankMatrixOfEquiv_isBinaryRankMatrix e) = e := by
  ext j
  exact ((binaryRankMatrixOfEquiv_eq_one_iff e _ j).mp
    (rankEquivOfBinaryMatrix_apply_eq_one (binaryRankMatrixOfEquiv_isBinaryRankMatrix e) j)).symm

@[simp, grind =]
theorem binaryRankMatrixOfEquiv_rankEquivOfBinaryMatrix {S : Finset α} {O : α → Fin m → ℝ}
    (hO : IsBinaryRankMatrix S O) {a : α} (ha : a ∈ S) (j : Fin m) :
    binaryRankMatrixOfEquiv (rankEquivOfBinaryMatrix hO) a j = O a j := by
  by_cases h : (rankEquivOfBinaryMatrix hO j).val = a
  · rw [(binaryRankMatrixOfEquiv_eq_one_iff _ a j).mpr h,
      (matrix_eq_one_iff_rankEquiv hO ha j).mpr h]
  · rw [binaryRankMatrixOfEquiv_apply_of_ne _ h, (matrix_eq_zero_iff_rankEquiv hO ha j).mpr h]

/-- Under a binary rank matrix `O`, `∑ a ∈ S, c a * O a j = c (rankEquivOfBinaryMatrix hO j).1`.
-/
theorem IsBinaryRankMatrix.sum_mul_eq_apply_rankEquiv {S : Finset α} {O : α → Fin m → ℝ}
    (hO : IsBinaryRankMatrix S O) (c : α → ℝ) (j : Fin m) :
    ∑ a ∈ S, c a * O a j = c (rankEquivOfBinaryMatrix hO j).val := by
  classical
  rw [← Finset.add_sum_erase S (fun a ↦ c a * O a j) (rankEquivOfBinaryMatrix hO j).property]
  have h1 : O (rankEquivOfBinaryMatrix hO j).val j = 1 := rankEquivOfBinaryMatrix_apply_eq_one hO j
  have hrest : ∑ a ∈ S.erase (rankEquivOfBinaryMatrix hO j).val, c a * O a j = 0 :=
    Finset.sum_eq_zero fun a ha ↦ by
      have ha' := Finset.mem_erase.mp ha
      rw [hO.eq_zero_of_elem_ne (rankEquivOfBinaryMatrix hO j).property ha'.2 h1 ha'.1, mul_zero]
  rw [h1, mul_one, hrest, add_zero]

/-- Under a binary rank matrix `O`, for `a ∈ S`,
`∑ j : Fin m, c (rankEquivOfBinaryMatrix hO j).1 * O a j = c a`. -/
theorem IsBinaryRankMatrix.sum_rank_mul_eq {S : Finset α} {O : α → Fin m → ℝ}
    (hO : IsBinaryRankMatrix S O) (c : α → ℝ) {a : α} (ha : a ∈ S) :
    ∑ j : Fin m, c (rankEquivOfBinaryMatrix hO j).val * O a j = c a := by
  let j₀ : Fin m := (rankEquivOfBinaryMatrix hO).symm ⟨a, ha⟩
  rw [← Finset.add_sum_erase Finset.univ
    (fun j ↦ c (rankEquivOfBinaryMatrix hO j).val * O a j) (Finset.mem_univ j₀)]
  have h1 : O a j₀ = 1 := matrix_apply_symm_rankEquiv hO ⟨a, ha⟩
  have hrest : ∑ j ∈ Finset.univ.erase j₀,
      c (rankEquivOfBinaryMatrix hO j).val * O a j = 0 := Finset.sum_eq_zero fun j hj ↦ by
    rw [hO.eq_zero_of_rank_ne ha h1 (Finset.mem_erase.mp hj).1, mul_zero]
  have heq : (rankEquivOfBinaryMatrix hO j₀).val = a := by simp [j₀]
  rw [h1, heq, mul_one, hrest, add_zero]

end RankMatrix

/-! ### 3. Big-$M$ sorting linearization and main exactness theorems -/

section BigMSorting

variable {α : Type*} {m : ℕ}

/-- Big-$M$ sorting linearization: `Z : Fin m → ℝ` is monotone nonnegative with
`Z j ≤ c a + M * (1 - O a j)` and `c a - M * (1 - O a j) ≤ Z j` for all `a ∈ S`, `j : Fin m`. -/
def IsBigMSorted (S : Finset α) (M : ℝ) (c : α → ℝ)
    (O : α → Fin m → ℝ) (Z : Fin m → ℝ) : Prop :=
  (∀ a ∈ S, ∀ j : Fin m, Z j ≤ c a + M * (1 - O a j)) ∧
    (∀ a ∈ S, ∀ j : Fin m, c a - M * (1 - O a j) ≤ Z j) ∧
    Monotone Z ∧ (∀ j : Fin m, 0 ≤ Z j)

/-- Definitional unfolding of `IsBigMSorted`. -/
theorem isBigMSorted_def (S : Finset α) (M : ℝ) (c : α → ℝ)
    (O : α → Fin m → ℝ) (Z : Fin m → ℝ) :
    IsBigMSorted S M c O Z = ((∀ a ∈ S, ∀ j : Fin m, Z j ≤ c a + M * (1 - O a j)) ∧
      (∀ a ∈ S, ∀ j : Fin m, c a - M * (1 - O a j) ≤ Z j) ∧
      Monotone Z ∧ (∀ j : Fin m, 0 ≤ Z j)) := by
  rw [IsBigMSorted]

@[grind =]
theorem isBigMSorted_iff (S : Finset α) (M : ℝ) (c : α → ℝ)
    (O : α → Fin m → ℝ) (Z : Fin m → ℝ) :
    IsBigMSorted S M c O Z ↔ (∀ a ∈ S, ∀ j : Fin m, Z j ≤ c a + M * (1 - O a j)) ∧
      (∀ a ∈ S, ∀ j : Fin m, c a - M * (1 - O a j) ≤ Z j) ∧
      Monotone Z ∧ (∀ j : Fin m, 0 ≤ Z j) := by
  rw [IsBigMSorted]

/-- Unit big-$M$ (`M = 1`) specialization matching `c a + 1 - O a j` and `c a - 1 + O a j`. -/
theorem isBigMSorted_one_iff (S : Finset α) (c : α → ℝ) (O : α → Fin m → ℝ) (Z : Fin m → ℝ) :
    IsBigMSorted S 1 c O Z ↔ (∀ a ∈ S, ∀ j : Fin m, Z j ≤ c a + 1 - O a j) ∧
      (∀ a ∈ S, ∀ j : Fin m, c a - 1 + O a j ≤ Z j) ∧ Monotone Z ∧ (∀ j : Fin m, 0 ≤ Z j) := by
  rw [isBigMSorted_iff]; simp only [one_mul]
  exact ⟨fun ⟨h1, h2, hm, h0⟩ ↦
      ⟨fun a ha j ↦ by linarith [h1 a ha j], fun a ha j ↦ by linarith [h2 a ha j], hm, h0⟩,
    fun ⟨h1, h2, hm, h0⟩ ↦
      ⟨fun a ha j ↦ by linarith [h1 a ha j], fun a ha j ↦ by linarith [h2 a ha j], hm, h0⟩⟩

/-- Increasing the Big-$M$ constant preserves `IsBigMSorted` whenever `O a j ≤ 1` on `S`. -/
theorem IsBigMSorted.mono_bigM {S : Finset α} {M M' : ℝ} {c : α → ℝ}
    {O : α → Fin m → ℝ} {Z : Fin m → ℝ}
    (hZ : IsBigMSorted S M c O Z) (hO : ∀ a ∈ S, ∀ j : Fin m, O a j ≤ 1) (hM : M ≤ M') :
    IsBigMSorted S M' c O Z :=
  ⟨fun a ha j ↦ by
      linarith [hZ.1 a ha j, mul_le_mul_of_nonneg_right hM (sub_nonneg.mpr (hO a ha j))],
   fun a ha j ↦ by
      linarith [hZ.2.1 a ha j, mul_le_mul_of_nonneg_right hM (sub_nonneg.mpr (hO a ha j))],
   hZ.2.2.1, hZ.2.2.2⟩

/-- Bilinear rank-ordering constraints: `∑ a ∈ S, c a * O a j` is nondecreasing in `j`. -/
def IsSummedRanked (S : Finset α) (c : α → ℝ) (O : α → Fin m → ℝ) : Prop :=
  ∀ j : Fin m, ∀ hj : j.val + 1 < m,
    ∑ a ∈ S, c a * O a j ≤ ∑ a ∈ S, c a * O a ⟨j.val + 1, hj⟩

/-- Definitional unfolding of `IsSummedRanked`. -/
theorem isSummedRanked_def (S : Finset α) (c : α → ℝ) (O : α → Fin m → ℝ) :
    IsSummedRanked S c O = (∀ j : Fin m, ∀ hj : j.val + 1 < m,
      ∑ a ∈ S, c a * O a j ≤ ∑ a ∈ S, c a * O a ⟨j.val + 1, hj⟩) := by
  rw [IsSummedRanked]

@[grind =]
theorem isSummedRanked_iff (S : Finset α) (c : α → ℝ) (O : α → Fin m → ℝ) :
    IsSummedRanked S c O ↔ ∀ j : Fin m, ∀ hj : j.val + 1 < m,
      ∑ a ∈ S, c a * O a j ≤ ∑ a ∈ S, c a * O a ⟨j.val + 1, hj⟩ := by
  rw [IsSummedRanked]

/-- Under a binary rank matrix `O`, `IsSummedRanked S c O` holds iff
`j ↦ c (rankEquivOfBinaryMatrix hO j).1` is monotone. -/
theorem IsBinaryRankMatrix.isSummedRanked_iff_monotone {S : Finset α} {O : α → Fin m → ℝ}
    (hO : IsBinaryRankMatrix S O) (c : α → ℝ) :
    IsSummedRanked S c O ↔ Monotone (fun j : Fin m ↦ c (rankEquivOfBinaryMatrix hO j).val) := by
  rw [isSummedRanked_iff]
  simp_rw [hO.sum_mul_eq_apply_rankEquiv]
  rcases m with _ | n
  · exact ⟨fun _ i ↦ Fin.elim0 i, fun _ j ↦ Fin.elim0 j⟩
  · rw [Fin.monotone_iff_le_succ]
    refine ⟨fun h i ↦ ?_, fun h j hj ↦ ?_⟩
    · have hi := h i.castSucc (by simp)
      rwa [show (⟨i.castSucc.val + 1, by simp⟩ : Fin (n + 1)) = i.succ from Fin.ext rfl] at hi
    · have hlt : j.val < n := Nat.lt_of_succ_lt_succ hj
      have hi := h ⟨j.val, hlt⟩
      rwa [show (⟨j.val, hlt⟩ : Fin n).castSucc = j from Fin.ext rfl,
        show (⟨j.val, hlt⟩ : Fin n).succ = ⟨j.val + 1, hj⟩ from Fin.ext rfl] at hi

/-- **Uniqueness (pointwise rank identification):** under `IsBinaryRankMatrix S O` and
`IsBigMSorted S M c O Z`, `Z j = c (rankEquivOfBinaryMatrix hO j).1`. -/
theorem IsBigMSorted.eq_apply_rankEquiv {S : Finset α} {M : ℝ} {c : α → ℝ}
    {O : α → Fin m → ℝ} {Z : Fin m → ℝ}
    (hO : IsBinaryRankMatrix S O) (hZ : IsBigMSorted S M c O Z) (j : Fin m) :
    Z j = c (rankEquivOfBinaryMatrix hO j).val := by
  have h1 : O (rankEquivOfBinaryMatrix hO j).val j = 1 := rankEquivOfBinaryMatrix_apply_eq_one hO j
  have hle := hZ.1 _ (rankEquivOfBinaryMatrix hO j).property j
  have hge := hZ.2.1 _ (rankEquivOfBinaryMatrix hO j).property j
  rw [h1, sub_self, mul_zero] at hle hge; linarith

/-- **Uniqueness (rearrangement identification):** under `IsBinaryRankMatrix S O` and
`IsBigMSorted S M c O Z`, `Z = TauCeti.incSort (fun j ↦ c (rankEquivOfBinaryMatrix hO j).1)`. -/
theorem IsBigMSorted.eq_incSort_rankEquiv {S : Finset α} {M : ℝ} {c : α → ℝ}
    {O : α → Fin m → ℝ} {Z : Fin m → ℝ}
    (hO : IsBinaryRankMatrix S O) (hZ : IsBigMSorted S M c O Z) :
    Z = TauCeti.incSort (fun j ↦ c (rankEquivOfBinaryMatrix hO j).val) := by
  have hfun : (fun j ↦ c (rankEquivOfBinaryMatrix hO j).val) = Z :=
    funext fun j ↦ (hZ.eq_apply_rankEquiv hO j).symm
  rw [hfun, TauCeti.incSort_eq_self_of_monotone hZ.2.2.1]

/-- **Uniqueness (canonical `Finset` rearrangement up to `finCongr`):** under `hm : S.card = m`,
`IsBinaryRankMatrix S O`, and `IsBigMSorted S M c O Z`, `Z = sortedOnFinset S c ∘ finCongr hm.symm`.
-/
theorem IsBigMSorted.eq_sortedOnFinset_comp {S : Finset α} {M : ℝ} {c : α → ℝ}
    {O : α → Fin m → ℝ} {Z : Fin m → ℝ}
    (hm : S.card = m) (hO : IsBinaryRankMatrix S O) (hZ : IsBigMSorted S M c O Z) :
    Z = sortedOnFinset S c ∘ finCongr hm.symm := by
  rw [hZ.eq_incSort_rankEquiv hO, incSort_comp_equiv S c hm (rankEquivOfBinaryMatrix hO)]

/-- **Uniqueness (`m = S.card` canonical form):** under `IsBinaryRankMatrix S O` and
`IsBigMSorted S M c O Z`, `Z = sortedOnFinset S c`. -/
theorem IsBigMSorted.eq_sortedOnFinset {S : Finset α} {M : ℝ} {c : α → ℝ}
    {O : α → Fin S.card → ℝ} {Z : Fin S.card → ℝ}
    (hO : IsBinaryRankMatrix S O) (hZ : IsBigMSorted S M c O Z) :
    Z = sortedOnFinset S c := by
  rw [hZ.eq_incSort_rankEquiv hO, incSort_comp_equiv_card S c (rankEquivOfBinaryMatrix hO)]

/-- Under `IsBinaryRankMatrix S O` and `IsBigMSorted S M c O Z`, `∑ j, Z j = ∑ a ∈ S, c a`. -/
theorem IsBigMSorted.sum_eq {S : Finset α} {M : ℝ} {c : α → ℝ}
    {O : α → Fin m → ℝ} {Z : Fin m → ℝ}
    (hO : IsBinaryRankMatrix S O) (hZ : IsBigMSorted S M c O Z) :
    ∑ j : Fin m, Z j = ∑ a ∈ S, c a := by
  have hm : S.card = m := hO.card_eq
  cases hm; rw [hZ.eq_sortedOnFinset hO, sum_sortedOnFinset]

private lemma isBigMSorted_of_equiv_sort {S : Finset α} {M : ℝ} {c : α → ℝ}
    (e' : Fin m ≃ S) (hc : ∀ a ∈ S, 0 ≤ c a ∧ c a ≤ M)
    (hmono : Monotone (fun j ↦ c (e' j).val)) :
    IsBigMSorted S M c (binaryRankMatrixOfEquiv e') (fun j ↦ c (e' j).val) := by
  refine ⟨fun a ha j ↦ ?_, fun a ha j ↦ ?_, hmono, fun j ↦ (hc _ (e' j).property).1⟩
  · dsimp only; by_cases h : (e' j).val = a
    · rw [h, (binaryRankMatrixOfEquiv_eq_one_iff e' a j).mpr h]; linarith
    · rw [binaryRankMatrixOfEquiv_apply_of_ne e' h]; linarith [(hc a ha).1,
      (hc _ (e' j).property).2]
  · dsimp only; by_cases h : (e' j).val = a
    · rw [h, (binaryRankMatrixOfEquiv_eq_one_iff e' a j).mpr h]; linarith
    · rw [binaryRankMatrixOfEquiv_apply_of_ne e' h]; linarith [(hc a ha).2,
      (hc _ (e' j).property).1]

/-- **Existence (arbitrary enumeration):** for any bijection `e : Fin m ≃ S` and `0 ≤ c a ≤ M` on
`S`, there exists `O` with `IsBinaryRankMatrix S O` and
`IsBigMSorted S M c O (TauCeti.incSort (fun i ↦ c (e i).1))`. -/
theorem exists_isBinaryRankMatrix_isBigMSorted {S : Finset α} {M : ℝ} {c : α → ℝ}
    (e : Fin m ≃ S) (hc : ∀ a ∈ S, 0 ≤ c a ∧ c a ≤ M) :
    ∃ O : α → Fin m → ℝ, IsBinaryRankMatrix S O ∧
      IsBigMSorted S M c O (TauCeti.incSort (fun i ↦ c (e i).val)) := by
  let x : Fin m → ℝ := fun i ↦ c (e i).val
  let e' : Fin m ≃ S := (Tuple.sort x).trans e
  have he' : (fun j ↦ c (e' j).val) = TauCeti.incSort x := by
    ext j; simp [e', x, TauCeti.incSort_def]
  refine ⟨binaryRankMatrixOfEquiv e', binaryRankMatrixOfEquiv_isBinaryRankMatrix e', ?_⟩
  rw [← he']
  exact isBigMSorted_of_equiv_sort e' hc (he'.symm ▸ TauCeti.incSort_monotone x)

/-- **Existence (canonical `Fin S.card` form):** whenever `0 ≤ c a ≤ M` on `S`, there exists a
binary rank matrix `O` satisfying `IsBigMSorted S M c O (sortedOnFinset S c)`. -/
theorem exists_isBinaryRankMatrix_isBigMSorted_sortedOnFinset {S : Finset α} {M : ℝ} {c : α → ℝ}
    (hc : ∀ a ∈ S, 0 ≤ c a ∧ c a ≤ M) :
    ∃ O : α → Fin S.card → ℝ, IsBinaryRankMatrix S O ∧
      IsBigMSorted S M c O (sortedOnFinset S c) :=
  exists_isBinaryRankMatrix_isBigMSorted S.equivFin.symm hc

/-- **Bilinear Equivalence:** under `IsBinaryRankMatrix S O` and `0 ≤ c a ≤ M` on `S`,
`(∃ Z, IsBigMSorted S M c O Z) ↔ IsSummedRanked S c O`. -/
theorem exists_isBigMSorted_iff_isSummedRanked {S : Finset α} {M : ℝ} {c : α → ℝ}
    {O : α → Fin m → ℝ} (hO : IsBinaryRankMatrix S O) (hc : ∀ a ∈ S, 0 ≤ c a ∧ c a ≤ M) :
    (∃ Z : Fin m → ℝ, IsBigMSorted S M c O Z) ↔ IsSummedRanked S c O := by
  rw [hO.isSummedRanked_iff_monotone c]
  constructor
  · rintro ⟨Z, hZ⟩
    have hfun : (fun j ↦ c (rankEquivOfBinaryMatrix hO j).val) = Z :=
      funext fun j ↦ (hZ.eq_apply_rankEquiv hO j).symm
    exact hfun ▸ hZ.2.2.1
  · intro hmono
    let e := rankEquivOfBinaryMatrix hO
    let Z : Fin m → ℝ := fun j ↦ c (e j).val
    refine ⟨Z, fun a ha j ↦ ?_, fun a ha j ↦ ?_, hmono, fun j ↦ (hc _ (e j).property).1⟩
    · rcases hO.1 a ha j with h0 | h1
      · rw [h0]; linarith [(hc a ha).1, (hc _ (e j).property).2]
      · rw [h1]; dsimp [Z]; rw [(matrix_eq_one_iff_rankEquiv hO ha j).mp h1]; linarith
    · rcases hO.1 a ha j with h0 | h1
      · rw [h0]; linarith [(hc a ha).2, (hc _ (e j).property).1]
      · rw [h1]; dsimp [Z]; rw [(matrix_eq_one_iff_rankEquiv hO ha j).mp h1]; linarith

end BigMSorting

/-! ### 4. Secant upper-bounding Lorenz valid inequality and LP relaxation tightening -/

section SecantLorenzValidInequality

private lemma fin_rev_real_sub {k : ℕ} (i : Fin k) :
    ((i.rev : ℕ) : ℝ) = (k : ℝ) - 1 - (i.val : ℝ) := by
  rw [Fin.val_rev, Nat.cast_sub i.isLt, Nat.cast_succ]; ring

/-- Discrete Lorenz trapezoid sum equals `∑ j, (2 * m - 1 - 2 * j) * Z j`. -/
theorem trapezoid_sum_eq_lorenz_weights (m : ℕ) (Z : Fin m → ℝ) :
    ∑ j : Fin m, (∑ i ∈ Finset.Iio j, Z i + ∑ i ∈ Finset.Iic j, Z i) =
      ∑ j : Fin m, (2 * (m : ℝ) - 1 - 2 * (j.val : ℝ)) * Z j := by
  have h1 : ∑ j : Fin m, ∑ i ∈ Finset.Iio j, Z i =
      ∑ i : Fin m, ((m : ℝ) - 1 - (i.val : ℝ)) * Z i := by
    calc ∑ j : Fin m, ∑ i ∈ Finset.Iio j, Z i
        = ∑ j : Fin m, ∑ i : Fin m, if i < j then Z i else 0 := Finset.sum_congr rfl fun j _ ↦ by
            rw [← Finset.sum_filter]; congr 1; ext i; simp [Finset.mem_Iio]
      _ = ∑ i : Fin m, ∑ j : Fin m, if i < j then Z i else 0 := Finset.sum_comm
      _ = ∑ i : Fin m, ((m : ℝ) - 1 - (i.val : ℝ)) * Z i := Finset.sum_congr rfl fun i _ ↦ by
            have hfilt : (Finset.univ.filter fun j : Fin m ↦ i < j) = Finset.Ioi i := by
              ext j; simp [Finset.mem_Ioi]
            rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, Fin.card_Ioi,
              Nat.cast_sub (Nat.le_sub_one_of_lt i.isLt),
              Nat.cast_sub (Nat.one_le_of_lt i.isLt), Nat.cast_one]
  have h2 : ∑ j : Fin m, ∑ i ∈ Finset.Iic j, Z i =
      ∑ i : Fin m, ((m : ℝ) - (i.val : ℝ)) * Z i := by
    calc ∑ j : Fin m, ∑ i ∈ Finset.Iic j, Z i
        = ∑ j : Fin m, ∑ i : Fin m, if i ≤ j then Z i else 0 := Finset.sum_congr rfl fun j _ ↦ by
            rw [← Finset.sum_filter]; congr 1; ext i; simp [Finset.mem_Iic]
      _ = ∑ i : Fin m, ∑ j : Fin m, if i ≤ j then Z i else 0 := Finset.sum_comm
      _ = ∑ i : Fin m, ((m : ℝ) - (i.val : ℝ)) * Z i := Finset.sum_congr rfl fun i _ ↦ by
            have hfilt : (Finset.univ.filter fun j : Fin m ↦ i ≤ j) = Finset.Ici i := by
              ext j; simp [Finset.mem_Ici]
            rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, Fin.card_Ici,
              Nat.cast_sub i.isLt.le]
  rw [Finset.sum_add_distrib, h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Algebraic simplification of the three-trapezoid upper-bounding Lorenz area expression. -/
theorem three_trapezoid_secant_identity (m : ℕ) (hL hU U : ℝ) :
    hL + ((m : ℝ) - 2) * (hL + U - hU) + 2 * U - hU =
      (m : ℝ) * U + ((m : ℝ) - 1) * (hL - hU) := by
  ring

private lemma middle_pairing_nonneg (k : ℕ) {Z : Fin (k + 2) → ℝ} (hZ : Monotone Z) :
    0 ≤ ∑ i : Fin k, (2 * (i.val : ℝ) + 1 - (k : ℝ)) * Z i.succ.castSucc := by
  let a : Fin k → ℝ := fun i ↦ 2 * (i.val : ℝ) + 1 - (k : ℝ)
  have harev : ∀ i : Fin k, a i.rev = -a i := fun i ↦ by simp only [a, fin_rev_real_sub]; ring
  have hsum_rev : ∑ i : Fin k, a i * Z i.succ.castSucc =
      ∑ i : Fin k, (-a i) * Z i.rev.succ.castSucc := by
    rw [← Equiv.sum_comp Fin.revPerm fun i : Fin k ↦ a i * Z i.succ.castSucc]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Fin.revPerm_apply]; rw [harev i]
  have hdouble : 2 * ∑ i : Fin k, a i * Z i.succ.castSucc =
      ∑ i : Fin k, a i * (Z i.succ.castSucc - Z i.rev.succ.castSucc) := by
    rw [two_mul]; nth_rw 2 [hsum_rev]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hterm : ∀ i : Fin k, 0 ≤ a i * (Z i.succ.castSucc - Z i.rev.succ.castSucc) := fun i ↦ by
    rcases le_total i i.rev with hle | hge
    · have hval : (i.val : ℝ) ≤ (i.rev.val : ℝ) := by exact_mod_cast Fin.le_def.mp hle
      rw [fin_rev_real_sub] at hval
      exact mul_nonneg_of_nonpos_of_nonpos (by dsimp [a]; linarith)
        (sub_nonpos.mpr (hZ (Fin.le_def.mpr (by simpa using Nat.succ_le_succ (Fin.le_def.mp hle)))))
    · have hval : (i.rev.val : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast Fin.le_def.mp hge
      rw [fin_rev_real_sub] at hval
      exact mul_nonneg (by dsimp [a]; linarith)
        (sub_nonneg.mpr (hZ (Fin.le_def.mpr (by simpa using Nat.succ_le_succ (Fin.le_def.mp hge)))))
  have h0 : 0 ≤ ∑ i : Fin k, a i * (Z i.succ.castSucc - Z i.rev.succ.castSucc) :=
    Finset.sum_nonneg fun i _ ↦ hterm i
  linarith

/-- Symmetric pairing inequality at the exact extremal endpoints `Z ⟨0, hm⟩` and `Z ⟨m - 1, _⟩`:
for any `m > 0` and monotone `Z : Fin m → ℝ`,
`∑ j, (2 * m - 1 - 2 * j) * Z j ≤ m * (∑ j, Z j) + (m - 1) * (Z 0 - Z (m - 1))`. -/
theorem secantLorenz_ineq_endpoints {m : ℕ} (hm : 0 < m) {Z : Fin m → ℝ} (hZ : Monotone Z) :
    ∑ j : Fin m, (2 * (m : ℝ) - 1 - 2 * (j.val : ℝ)) * Z j ≤
      (m : ℝ) * (∑ j : Fin m, Z j) +
        ((m : ℝ) - 1) * (Z ⟨0, hm⟩ - Z ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩) := by
  rcases Nat.exists_eq_succ_of_ne_zero hm.ne' with ⟨n, rfl⟩
  rcases n with _ | k
  · simp only [Nat.cast_one, Fin.sum_univ_one, Fin.val_zero, Nat.cast_zero]
    exact le_of_eq (by ring)
  · have hsplit :
        ∑ j : Fin (k + 2), (2 * (j.val : ℝ) + 1 - ((k + 2 : ℕ) : ℝ)) * Z j =
          (-(((k + 2 : ℕ) : ℝ) - 1)) * Z 0 +
            (∑ i : Fin k, (2 * (i.val : ℝ) + 1 - (k : ℝ)) * Z i.succ.castSucc) +
            (((k + 2 : ℕ) : ℝ) - 1) * Z (Fin.last (k + 1)) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have h0 : (2 * ((0 : Fin (k + 2)).val : ℝ) + 1 - ((k + 2 : ℕ) : ℝ)) * Z 0 =
          (-(((k + 2 : ℕ) : ℝ) - 1)) * Z 0 := by
        simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_add, Nat.cast_ofNat]; ring
      have hlast :
          (2 * (((Fin.last k).succ : Fin (k + 2)).val : ℝ) + 1 - ((k + 2 : ℕ) : ℝ)) *
              Z (Fin.last k).succ =
            (((k + 2 : ℕ) : ℝ) - 1) * Z (Fin.last (k + 1)) := by
        rw [Fin.succ_last, Fin.val_last]; push_cast; ring
      have hmid :
          ∑ i : Fin k,
              (2 * ((i.castSucc.succ : Fin (k + 2)).val : ℝ) + 1 - ((k + 2 : ℕ) : ℝ)) *
                Z i.castSucc.succ =
            ∑ i : Fin k, (2 * (i.val : ℝ) + 1 - (k : ℝ)) * Z i.succ.castSucc :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Fin.castSucc_succ]; simp only [Fin.val_castSucc, Fin.val_succ]; push_cast; ring
      rw [h0, hlast, hmid]; ring
    have hdiff :
        ((k + 2 : ℕ) : ℝ) * (∑ j : Fin (k + 2), Z j) -
            ∑ j : Fin (k + 2), (2 * ((k + 2 : ℕ) : ℝ) - 1 - 2 * (j.val : ℝ)) * Z j =
          ∑ j : Fin (k + 2), (2 * (j.val : ℝ) + 1 - ((k + 2 : ℕ) : ℝ)) * Z j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hmid_nonneg := middle_pairing_nonneg k hZ
    rw [show (⟨0, hm⟩ : Fin (k + 2)) = 0 from Fin.ext rfl,
      show (⟨k + 2 - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin (k + 2)) = Fin.last (k + 1) from
        Fin.ext rfl]
    linarith

/-- Secant Lorenz valid inequality under inner bounds `Z ⟨0, hm⟩ ≤ hL` and `hU ≤ Z ⟨m - 1, _⟩`.
See `PaperLib.Optimization.not_secantLorenz_of_loose_bounds` for failure under the opposite
bounds. -/
theorem secantLorenz_ineq {m : ℕ} (hm : 0 < m) {Z : Fin m → ℝ} (hZ : Monotone Z)
    {hL hU : ℝ} (hhL : Z ⟨0, hm⟩ ≤ hL)
    (hhU : hU ≤ Z ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩) :
    ∑ j : Fin m, (2 * (m : ℝ) - 1 - 2 * (j.val : ℝ)) * Z j ≤
      (m : ℝ) * (∑ j : Fin m, Z j) + ((m : ℝ) - 1) * (hL - hU) := by
  have hm1 : 0 ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hbound : ((m : ℝ) - 1) * (Z ⟨0, hm⟩ - Z ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩) ≤
      ((m : ℝ) - 1) * (hL - hU) := mul_le_mul_of_nonneg_left (by linarith) hm1
  linarith [secantLorenz_ineq_endpoints hm hZ]

/-- **Lifting validity on `Fin S.card`:** setting `hL := sortedOnFinset S c ⟨0, hS⟩` and
`hU := sortedOnFinset S c ⟨S.card - 1, _⟩` gives `hL ≤ c a ≤ hU` for all `a ∈ S` and the secant
valid inequality for `sortedOnFinset S c`. -/
theorem secantLorenz_valid_sortedOnFinset {α : Type*} {S : Finset α} (hS : 0 < S.card)
    (c : α → ℝ) :
    let hL := sortedOnFinset S c ⟨0, hS⟩
    let hU := sortedOnFinset S c ⟨S.card - 1, Nat.sub_lt hS Nat.one_pos⟩
    (∀ a ∈ S, hL ≤ c a ∧ c a ≤ hU) ∧
      ∑ j : Fin S.card, (2 * (S.card : ℝ) - 1 - 2 * (j.val : ℝ)) * sortedOnFinset S c j ≤
        (S.card : ℝ) * (∑ a ∈ S, c a) + ((S.card : ℝ) - 1) * (hL - hU) := by
  refine ⟨fun a ha ↦ ⟨sortedOnFinset_zero_le_of_mem ha hS, le_sortedOnFinset_last_of_mem ha hS⟩,
    ?_⟩
  simpa [sum_sortedOnFinset] using secantLorenz_ineq_endpoints hS (sortedOnFinset_monotone S c)

/-- **Lifting validity for `hm : S.card = m`:** `hL := sortedOnFinset S c ⟨0, hS⟩` and
`hU := sortedOnFinset S c ⟨S.card - 1, _⟩` satisfy `hL ≤ c a ≤ hU` on `S` and the secant valid
inequality for `Z := sortedOnFinset S c ∘ finCongr hm.symm`. -/
theorem secantLorenz_valid_of_card_eq {α : Type*} {m : ℕ} {S : Finset α}
    (hS : 0 < S.card) (hm : S.card = m) (c : α → ℝ) :
    let hL := sortedOnFinset S c ⟨0, hS⟩
    let hU := sortedOnFinset S c ⟨S.card - 1, Nat.sub_lt hS Nat.one_pos⟩
    let Z : Fin m → ℝ := sortedOnFinset S c ∘ finCongr hm.symm
    (∀ a ∈ S, hL ≤ c a ∧ c a ≤ hU) ∧
      ∑ j : Fin m, (2 * (m : ℝ) - 1 - 2 * (j.val : ℝ)) * Z j ≤
        (m : ℝ) * (∑ a ∈ S, c a) + ((m : ℝ) - 1) * (hL - hU) := by
  cases hm
  have hval := secantLorenz_valid_sortedOnFinset hS c
  refine ⟨hval.1, ?_⟩
  simpa [finCongr_refl] using hval.2

/-- **Existential MILP validity of the secant Lorenz cut:** for any nonempty `S` with
`hm : S.card = m` and `Z := sortedOnFinset S c ∘ finCongr hm.symm`, there exist `hL, hU`
satisfying `hL ≤ c a ≤ hU` on `S` and the secant inequality. -/
theorem exists_secantLorenz_bounds {α : Type*} {m : ℕ} {S : Finset α}
    (hm : S.card = m) (hpos : 0 < m) (c : α → ℝ) :
    let Z : Fin m → ℝ := sortedOnFinset S c ∘ finCongr hm.symm
    ∃ hL hU : ℝ, (∀ a ∈ S, hL ≤ c a ∧ c a ≤ hU) ∧
      ∑ j : Fin m, (2 * (m : ℝ) - 1 - 2 * (j.val : ℝ)) * Z j ≤
        (m : ℝ) * (∑ a ∈ S, c a) + ((m : ℝ) - 1) * (hL - hU) :=
  ⟨_, _, secantLorenz_valid_of_card_eq (hm ▸ hpos) hm c⟩

/-- Exactness of the three-trapezoid secant bound for `1 ≤ m ≤ 3`. -/
theorem secantLorenz_eq_of_le_three {m : ℕ} (hm0 : 0 < m) (hm3 : m ≤ 3) (Z : Fin m → ℝ) :
    ∑ j : Fin m, (2 * (m : ℝ) - 1 - 2 * (j.val : ℝ)) * Z j =
      (m : ℝ) * (∑ j : Fin m, Z j) +
        ((m : ℝ) - 1) * (Z ⟨0, hm0⟩ - Z ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩) := by
  have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm_cases with rfl | rfl | rfl
  · simp only [Nat.cast_one, Fin.sum_univ_one, Fin.val_zero, Nat.cast_zero]; ring
  · rw [show (⟨0, hm0⟩ : Fin 2) = 0 from rfl,
      show (⟨2 - 1, Nat.sub_lt hm0 Nat.one_pos⟩ : Fin 2) = 1 from rfl]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_ofNat]; ring
  · rw [show (⟨0, hm0⟩ : Fin 3) = 0 from rfl,
      show (⟨3 - 1, Nat.sub_lt hm0 Nat.one_pos⟩ : Fin 3) = 2 from rfl]
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_ofNat]; ring

/-- Strict inequality witness for `m = 4`: on `Z = ![0, 0, 1, 1]`, `4 < 5`. -/
theorem secantLorenz_strict_fin4 :
    let Z : Fin 4 → ℝ := ![0, 0, 1, 1]
    Monotone Z ∧
      ∑ j : Fin 4, (2 * (4 : ℝ) - 1 - 2 * (j.val : ℝ)) * Z j <
        (4 : ℝ) * (∑ j : Fin 4, Z j) + ((4 : ℝ) - 1) * (Z 0 - Z 3) := by
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, ?_⟩
  rw [Fin.sum_univ_four, Fin.sum_univ_four]; norm_num

/-- Sharpness counterexample for loose outer bounds `hL ≤ Z 0` and `Z (m - 1) ≤ hU`: at
`Z = ![1 / 2, 1 / 2]`, `hL = 0`, `hU = 1`, `LHS = 2 > 1 = RHS`. -/
theorem not_secantLorenz_of_loose_bounds :
    ∃ (Z : Fin 2 → ℝ) (hL hU : ℝ), Monotone Z ∧ (∀ j, 0 ≤ Z j ∧ Z j ≤ 1) ∧
      hL ≤ Z 0 ∧ Z 1 ≤ hU ∧
      ¬ (∑ j : Fin 2, (2 * (2 : ℝ) - 1 - 2 * (j.val : ℝ)) * Z j ≤
          (2 : ℝ) * (∑ j : Fin 2, Z j) + ((2 : ℝ) - 1) * (hL - hU)) := by
  refine ⟨![1 / 2, 1 / 2], 0, 1,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun j ↦ by fin_cases j <;> norm_num, by norm_num, by norm_num, ?_⟩
  rw [Fin.sum_univ_two, Fin.sum_univ_two]; norm_num

/-- **LP-relaxation tightening with the valid inequality (arbitrary `0 < m` and `S.Nonempty`):**
for any `S.Nonempty`, `0 < m`, `hL, hU` satisfying `hL ≤ c a ≤ hU` on `S`, and `Z : Fin m → ℝ`
satisfying `∑ j, (2 * m - 1 - 2 * j) * Z j ≤ m * (∑ a ∈ S, c a) + (m - 1) * (hL - hU)`, we have
`(1 / m) * ∑ j, (2 * m - 1 - 2 * j) * Z j ≤ ∑ a ∈ S, c a`. -/
theorem lorenz_obj_le_sum_of_nonempty {α : Type*} {m : ℕ} {S : Finset α}
    (hS : S.Nonempty) (hm : 0 < m) {c : α → ℝ} {Z : Fin m → ℝ} {hL hU : ℝ}
    (hbounds : ∀ a ∈ S, hL ≤ c a ∧ c a ≤ hU)
    (hvalid : ∑ j : Fin m, (2 * (m : ℝ) - 1 - 2 * (j.val : ℝ)) * Z j ≤
      (m : ℝ) * (∑ a ∈ S, c a) + ((m : ℝ) - 1) * (hL - hU)) :
    (1 / (m : ℝ)) * ∑ j : Fin m, (2 * (m : ℝ) - 1 - 2 * (j.val : ℝ)) * Z j ≤ ∑ a ∈ S, c a := by
  obtain ⟨a₀, ha₀⟩ := hS
  have hLU : hL - hU ≤ 0 := by linarith [(hbounds a₀ ha₀).1, (hbounds a₀ ha₀).2]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1_nonneg : 0 ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hle : ∑ j : Fin m, (2 * (m : ℝ) - 1 - 2 * (j.val : ℝ)) * Z j ≤
      (m : ℝ) * (∑ a ∈ S, c a) := by
    linarith [mul_nonpos_of_nonneg_of_nonpos hm1_nonneg hLU]
  calc (1 / (m : ℝ)) * ∑ j : Fin m, (2 * (m : ℝ) - 1 - 2 * (j.val : ℝ)) * Z j
      ≤ (1 / (m : ℝ)) * ((m : ℝ) * (∑ a ∈ S, c a)) :=
          mul_le_mul_of_nonneg_left hle (div_nonneg zero_le_one hm_pos.le)
    _ = ∑ a ∈ S, c a := by field_simp [hm_pos.ne']

/-- **LP-relaxation tightening with the valid inequality (`S.card = m` specialization):** for
`0 < S.card` and `S.card = m`, if `hL ≤ c a ≤ hU` on `S` and `Z` satisfies the secant valid
inequality with `U = ∑ a ∈ S, c a`, then `(1 / m) * ∑ j, (2 * m - 1 - 2 * j) * Z j ≤ ∑ a ∈ S, c a`.
-/
theorem lorenz_obj_le_sum_of_secant {α : Type*} {m : ℕ} {S : Finset α}
    (hpos : 0 < S.card) (hm : S.card = m) {c : α → ℝ} {Z : Fin m → ℝ} {hL hU : ℝ}
    (hbounds : ∀ a ∈ S, hL ≤ c a ∧ c a ≤ hU)
    (hvalid : ∑ j : Fin m, (2 * (m : ℝ) - 1 - 2 * (j.val : ℝ)) * Z j ≤
      (m : ℝ) * (∑ a ∈ S, c a) + ((m : ℝ) - 1) * (hL - hU)) :
    (1 / (m : ℝ)) * ∑ j : Fin m, (2 * (m : ℝ) - 1 - 2 * (j.val : ℝ)) * Z j ≤ ∑ a ∈ S, c a :=
  lorenz_obj_le_sum_of_nonempty (Finset.card_pos.mp hpos) (hm ▸ hpos) hbounds hvalid

/-- **LP-relaxation separation without the valid inequality:** for `2 ≤ m` and `S.card = m` with
`c := fun _ ↦ 1 / (m : ℝ)`, `O := fun _ _ ↦ 1 / (m : ℝ)`, and `Z := fun _ ↦ 1`, both
`IsLPFractionalRankMatrix S O` and `IsBigMSorted S 1 c O Z` hold, yet the relaxed Lorenz
objective equals `(m : ℝ) > 1 = ∑ a ∈ S, c a`. -/
theorem lpRelaxation_secant_gap {α : Type*} {m : ℕ} (hm2 : 2 ≤ m) {S : Finset α}
    (hcard : S.card = m) :
    let c : α → ℝ := fun _ ↦ 1 / (m : ℝ)
    let O : α → Fin m → ℝ := fun _ _ ↦ 1 / (m : ℝ)
    let Z : Fin m → ℝ := fun _ ↦ 1
    IsLPFractionalRankMatrix S O ∧ IsBigMSorted S 1 c O Z ∧
      (1 / (m : ℝ)) * ∑ j : Fin m, (2 * (m : ℝ) - 1 - 2 * (j.val : ℝ)) * Z j = (m : ℝ) ∧
      ∑ a ∈ S, c a = 1 ∧
      ∑ a ∈ S, c a <
        (1 / (m : ℝ)) * ∑ j : Fin m, (2 * (m : ℝ) - 1 - 2 * (j.val : ℝ)) * Z j := by
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hm_ne : (m : ℝ) ≠ 0 := by linarith
  let c : α → ℝ := fun _ ↦ 1 / (m : ℝ)
  let O : α → Fin m → ℝ := fun _ _ ↦ 1 / (m : ℝ)
  let Z : Fin m → ℝ := fun _ ↦ 1
  have hLP : IsLPFractionalRankMatrix S O := by
    refine ⟨fun _ _ _ ↦ ⟨by positivity, div_le_one_of_le₀ (by linarith) (by linarith)⟩,
      fun _ _ ↦ ?_, fun _ ↦ ?_⟩
    · simp only [O, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_ne]
    · simp only [O, Finset.sum_const, hcard, nsmul_eq_mul]; field_simp [hm_ne]
  have hBM : IsBigMSorted S 1 c O Z := by
    refine ⟨fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ _ ↦ le_rfl, fun _ ↦ zero_le_one⟩
    · dsimp [c, O, Z]; linarith
    · dsimp [c, O, Z]; have : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
      linarith
  have hsum_j : 2 * ∑ j : Fin m, (j.val : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
    have hnat : (∑ i ∈ Finset.range m, i) * 2 = m * (m - 1) := Finset.sum_range_id_mul_two m
    have hfin : ∑ j : Fin m, j.val = ∑ i ∈ Finset.range m, i :=
      Fin.sum_univ_eq_sum_range (fun i ↦ i) m
    have hcast : (2 : ℝ) * ∑ j : Fin m, (j.val : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by
      rw [← hnat, ← hfin]; push_cast; ring
    rw [hcast, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hobj :
      (1 / (m : ℝ)) * ∑ j : Fin m, (2 * (m : ℝ) - 1 - 2 * (j.val : ℝ)) * Z j = (m : ℝ) := by
    have hsum_w : ∑ j : Fin m, (2 * (m : ℝ) - 1 - 2 * (j.val : ℝ)) * Z j = (m : ℝ) * (m : ℝ) := by
      simp only [Z, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      rw [hsum_j]; ring
    rw [hsum_w]; field_simp [hm_ne]
  have hc_sum : ∑ a ∈ S, c a = 1 := by
    simp only [c, Finset.sum_const, hcard, nsmul_eq_mul]; field_simp [hm_ne]
  refine ⟨hLP, hBM, hobj, hc_sum, ?_⟩
  rw [hobj, hc_sum]; linarith

end SecantLorenzValidInequality

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `Fin 3` feasibility witness with unsorted costs `c = ![4, 1, 2]`. -/
private theorem bigMSorted_fin3_witness :
    let S : Finset (Fin 3) := Finset.univ
    let c : Fin 3 → ℝ := ![4, 1, 2]
    let e : Fin 3 ≃ S :=
      { toFun := fun j ↦ ⟨![1, 2, 0] j, Finset.mem_univ _⟩
        invFun := fun a ↦ ![2, 0, 1] a.val
        left_inv := fun j ↦ by fin_cases j <;> rfl
        right_inv := fun ⟨a, _⟩ ↦ by fin_cases a <;> rfl }
    let O := binaryRankMatrixOfEquiv e
    IsBinaryRankMatrix S O ∧ IsBigMSorted S 4 c O ![1, 2, 4] ∧
      sortedOnFinset S c = ![1, 2, 4] := by
  intro S c e O
  have hO : IsBinaryRankMatrix S O := binaryRankMatrixOfEquiv_isBinaryRankMatrix e
  have hZeq : (fun j : Fin 3 ↦ c (e j).val) = ![1, 2, 4] := by ext j; fin_cases j <;> rfl
  have hZ : IsBigMSorted S 4 c O ![1, 2, 4] := by
    rw [← hZeq]
    exact isBigMSorted_of_equiv_sort e (fun a _ ↦ by fin_cases a <;> norm_num [c])
      (by rw [hZeq]; intro i j hij; fin_cases i <;> fin_cases j <;> simp_all; norm_num)
  exact ⟨hO, hZ, (hZ.eq_sortedOnFinset hO).symm⟩

/-- Sharpness of `IsSummedRanked`: for an out-of-order binary rank matrix on `Fin 2`,
no vector `Z : Fin 2 → ℝ` satisfies `IsBigMSorted`. -/
theorem not_exists_isBigMSorted_of_unsorted :
    let S : Finset (Fin 2) := Finset.univ
    let c : Fin 2 → ℝ := ![3, 1]
    let e : Fin 2 ≃ S :=
      { toFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let O := binaryRankMatrixOfEquiv e
    ¬ IsSummedRanked S c O ∧ ¬ ∃ Z : Fin 2 → ℝ, IsBigMSorted S 3 c O Z := by
  intro S c e O
  have hO : IsBinaryRankMatrix S O := binaryRankMatrixOfEquiv_isBinaryRankMatrix e
  have hnot : ¬ IsSummedRanked S c O := by
    intro hsr
    have h01 := hsr 0 (by decide)
    have h0 : ∑ a ∈ S, c a * O a 0 = 3 := by
      rw [hO.sum_mul_eq_apply_rankEquiv]
      change c (rankEquivOfBinaryMatrix (binaryRankMatrixOfEquiv_isBinaryRankMatrix e) 0).val = 3
      rw [rankEquivOfBinaryMatrix_binaryRankMatrixOfEquiv]; rfl
    have h1 : ∑ a ∈ S, c a * O a 1 = 1 := by
      rw [hO.sum_mul_eq_apply_rankEquiv]
      change c (rankEquivOfBinaryMatrix (binaryRankMatrixOfEquiv_isBinaryRankMatrix e) 1).val = 1
      rw [rankEquivOfBinaryMatrix_binaryRankMatrixOfEquiv]; rfl
    have hidx : (⟨(0 : Fin 2).val + 1, by decide⟩ : Fin 2) = 1 := rfl
    rw [hidx] at h01; linarith
  refine ⟨hnot, fun ⟨Z, hZ⟩ ↦ hnot ((exists_isBigMSorted_iff_isSummedRanked hO
    (fun a _ ↦ by fin_cases a <;> norm_num [c])).mp ⟨Z, hZ⟩)⟩

/-- Sharpness of `c a ≤ M`: if `c = ![0, 2]` and `M = 1 < 2`, no `(O, Z)` satisfies
`IsBinaryRankMatrix` and `IsBigMSorted`. -/
theorem not_exists_isBigMSorted_small_bigM :
    ¬ ∃ (O : Fin 2 → Fin 2 → ℝ) (Z : Fin 2 → ℝ),
      IsBinaryRankMatrix Finset.univ O ∧ IsBigMSorted Finset.univ 1 ![0, 2] O Z := by
  rintro ⟨O, Z, hO, hZ⟩
  have hZeq : Z = sortedOnFinset (Finset.univ : Finset (Fin 2)) ![0, 2] := hZ.eq_sortedOnFinset hO
  have hlast : (⟨(Finset.univ : Finset (Fin 2)).card - 1, by decide⟩ : Fin 2) = 1 := rfl
  have h2 : (![0, 2] : Fin 2 → ℝ) 1 ≤ Z 1 := by
    rw [hZeq, ← hlast]
    exact le_sortedOnFinset_last_of_mem (c := ![0, 2]) (Finset.mem_univ (1 : Fin 2)) (by decide)
  have hbm := hZ.1 0 (Finset.mem_univ 0) 1
  have hnonneg := hO.nonneg (Finset.mem_univ 0) 1
  simp only [Matrix.cons_val_zero] at hbm
  linarith [show (2 : ℝ) ≤ Z 1 by simpa using h2]

end Witnesses

end PaperLib.Optimization
