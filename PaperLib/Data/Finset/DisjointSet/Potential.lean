/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Data.Finset.DisjointSet.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tarjan--van Leeuwen Potential Function and Amortized Union-Find Bound

This module defines the Tarjan--van Leeuwen node level `PaperLib.DisjointSet.level`, iteration
index `PaperLib.DisjointSet.iter`, node potential `PaperLib.DisjointSet.nodePot`, and total forest
potential `PaperLib.DisjointSet.potential` on `PaperLib.DisjointSet.Forest`, establishes potential
bounds for initialization, `PaperLib.DisjointSet.Forest.link`,
`PaperLib.DisjointSet.Forest.findCompress`, and `PaperLib.DisjointSet.Forest.union`, proves
Tarjan's $O((m + n)\,\alpha(m, n))$ amortized step bound for operation sequences
(`PaperLib.DisjointSet.runOps_steps_le_invAckermann`) and connected-component construction
(`PaperLib.DisjointSet.componentsOfEdges_steps_le`), and supplies a concrete nontrivial witness on
`Fin 5` (`PaperLib.DisjointSet.exampleComponents`). All results are proved under standard Lean
axioms.

## Main definitions

* `PaperLib.DisjointSet.level`, `PaperLib.DisjointSet.iter`, `PaperLib.DisjointSet.nodePot`,
  `PaperLib.DisjointSet.potential`: Tarjan--van Leeuwen node level, iteration index, node
  potential, and forest potential.
* `PaperLib.DisjointSet.exampleComponents`: concrete connected-component forest on `Fin 5`.

## Main results

* `PaperLib.DisjointSet.potential_init`, `PaperLib.DisjointSet.potential_link_le`,
  `PaperLib.DisjointSet.findCompress_amortized`, `PaperLib.DisjointSet.union_amortized`: potential
  accounting for initialization, union by rank, path compression, and full union.
* `PaperLib.DisjointSet.runOps_steps_le_invAckermann`,
  `PaperLib.DisjointSet.componentsOfEdges_steps_le`: Tarjan's $12(m + n)\,\alpha(m, n)$ step bound
  for arbitrary find/union operation lists and edge lists.
* `PaperLib.DisjointSet.exampleComponents_equiv_zero_two`,
  `PaperLib.DisjointSet.exampleComponents_equiv_three_four`,
  `PaperLib.DisjointSet.exampleComponents_not_equiv_zero_three`: concrete connected-component
  verification on `Fin 5`.

## References

* R. E. Tarjan, *Efficiency of a Good But Not Linear Set Union Algorithm*, J. ACM **22** (1975),
  215–225. DOI: 10.1145/321879.321884.
* T. H. Cormen, C. E. Leiserson, R. L. Rivest, C. Stein, *Introduction to Algorithms*, 3rd ed.,
  MIT Press, 2009. ISBN: 978-0-262-03384-8.
* Lhouari Nourine, Simon Vilmin, *Hierarchical decompositions of implicational bases for the
  enumeration of meet-irreducible elements*, arXiv:2202.05536 (2022) (source licensed under CC
  BY 4.0).
-/

public section

namespace PaperLib.DisjointSet

open Forest

/-! ### Part 4: Tarjan–van Leeuwen Potential Function and Amortized Analysis -/

section Potential

private lemma exists_not_fastGrow_le {d : ℕ} (hd : 1 ≤ d) {r : ℕ} (hr : 1 ≤ r) (p : ℕ) :
    ∃ k, p < fastGrow d k r := by
  have hstep : ∀ k, k + 1 ≤ fastGrow d k r := by
    intro k
    induction k with
    | zero => rw [fastGrow_zero]; omega
    | succ k ih =>
      have hlt := fastGrow_lt_succ hd k hr
      omega
  exact ⟨p + 1, lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right p 1)) (hstep (p + 1))⟩

private noncomputable def levelAux (d r p : ℕ) : ℕ :=
  if hd : 1 ≤ d then
    if hr : 1 ≤ r then
      if fastGrow d 0 r ≤ p then
        let _ := Classical.decPred fun k ↦ p < fastGrow d k r
        Nat.find (exists_not_fastGrow_le hd hr p) - 1
      else 0
    else 0
  else 0

private lemma levelAux_spec {d r p : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hle : fastGrow d 0 r ≤ p) :
    fastGrow d (levelAux d r p) r ≤ p ∧ p < fastGrow d (levelAux d r p + 1) r := by
  unfold levelAux
  simp only [hd, hr, hle, ↓reduceDIte, ↓reduceIte]
  let dec := Classical.decPred fun k ↦ p < fastGrow d k r
  set m := @Nat.find _ dec (exists_not_fastGrow_le hd hr p)
  have hm0 : m ≠ 0 := fun hm ↦ by
    have hspec := @Nat.find_spec _ dec (exists_not_fastGrow_le hd hr p)
    change p < fastGrow d m r at hspec
    rw [hm] at hspec; omega
  have hnot := @Nat.find_min _ dec (exists_not_fastGrow_le hd hr p) (m - 1)
    (Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.one_pos)
  refine ⟨Nat.le_of_not_lt hnot, ?_⟩
  rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]
  exact @Nat.find_spec _ dec (exists_not_fastGrow_le hd hr p)

/-- Level of a non-root node `x` with positive rank: the largest `k` such that
`fastGrow d k (ds.rank x) ≤ ds.rank (ds.parent x)` (defaulting to `0` at roots, when
`ds.rank x = 0`, or when `d = 0`). -/
noncomputable def level {n : ℕ} (d : ℕ) (ds : Forest n) (x : Fin n) : ℕ :=
  levelAux d (ds.rank x) (ds.rank (ds.parent x))

/-- At any root `x`, `level d ds x = 0`. -/
lemma level_of_isRoot {n : ℕ} (d : ℕ) {ds : Forest n} {x : Fin n} (hx : ds.IsRoot x) :
    level d ds x = 0 := by
  rw [level, levelAux, isRoot_iff.1 hx, fastGrow_zero]
  split_ifs with h1 h2 h3
  · omega
  · rfl
  · rfl
  · rfl

/-- When `ds.rank x = 0`, `level d ds x = 0`. -/
lemma level_of_rank_eq_zero {n : ℕ} (d : ℕ) {ds : Forest n} {x : Fin n} (hr : ds.rank x = 0) :
    level d ds x = 0 := by
  rw [level, levelAux, hr]; simp

@[simp, grind =]
lemma level_zero_left {n : ℕ} (ds : Forest n) (x : Fin n) : level 0 ds x = 0 := by rfl

@[simp, grind =]
lemma level_init (d n : ℕ) (x : Fin n) : level d (Forest.init n) x = 0 :=
  level_of_rank_eq_zero d (init_rank n x)

private lemma level_congr {n : ℕ} (d : ℕ) {ds₁ ds₂ : Forest n} {x : Fin n}
    (hr : ds₁.rank x = ds₂.rank x) (hpr : ds₁.rank (ds₁.parent x) = ds₂.rank (ds₂.parent x)) :
    level d ds₁ x = level d ds₂ x := by
  rw [level, level, hr, hpr]

/-- For a non-root node `x` with positive rank and `1 ≤ d`,
`fastGrow d (level d ds x) (rank x) ≤ rank (parent x)`. -/
lemma fastGrow_level_le {n : ℕ} {d : ℕ} (hd : 1 ≤ d) {ds : Forest n} {x : Fin n}
    (hx : ¬ ds.IsRoot x) (hr : 1 ≤ ds.rank x) :
    fastGrow d (level d ds x) (ds.rank x) ≤ ds.rank (ds.parent x) := by
  have h0 : fastGrow d 0 (ds.rank x) ≤ ds.rank (ds.parent x) := by
    rw [fastGrow_zero]; exact ds.rank_lt_parent x (isRoot_iff.not.1 hx)
  exact (levelAux_spec hd hr h0).1

/-- Maximality of `level`: for a non-root node `x` with positive rank,
`rank (parent x) < fastGrow d (level d ds x + 1) (rank x)`. -/
lemma rank_parent_lt_fastGrow_level_succ {n : ℕ} {d : ℕ} (hd : 1 ≤ d) {ds : Forest n}
    {x : Fin n} (hx : ¬ ds.IsRoot x) (hr : 1 ≤ ds.rank x) :
    ds.rank (ds.parent x) < fastGrow d (level d ds x + 1) (ds.rank x) := by
  have h0 : fastGrow d 0 (ds.rank x) ≤ ds.rank (ds.parent x) := by
    rw [fastGrow_zero]; exact ds.rank_lt_parent x (isRoot_iff.not.1 hx)
  exact (levelAux_spec hd hr h0).2

/-- If `ds.rank (ds.parent x) < fastGrow d α 1` for a non-root node `x` with positive rank and
`1 ≤ d`, then `level d ds x < α`. -/
lemma level_lt_of_rank_lt {n : ℕ} {d α : ℕ} (hd : 1 ≤ d) {ds : Forest n} {x : Fin n}
    (hx : ¬ ds.IsRoot x) (hr : 1 ≤ ds.rank x)
    (hα : ds.rank (ds.parent x) < fastGrow d α 1) :
    level d ds x < α := by
  by_contra hge; push Not at hge
  have h1 := le_trans (fastGrow_mono_mid hd hge le_rfl)
    (fastGrow_mono_right hd (level d ds x) hr)
  have h2 := fastGrow_level_le hd hx hr
  omega

private lemma level_mono_parent_rank {n : ℕ} {d : ℕ} (hd : 1 ≤ d) {ds₁ ds₂ : Forest n}
    {x : Fin n} (hx₁ : ¬ ds₁.IsRoot x) (hx₂ : ¬ ds₂.IsRoot x)
    (hr : ds₁.rank x = ds₂.rank x) (hr1 : 1 ≤ ds₁.rank x)
    (hp : ds₁.rank (ds₁.parent x) ≤ ds₂.rank (ds₂.parent x)) :
    level d ds₁ x ≤ level d ds₂ x := by
  by_contra hlt; push Not at hlt
  have h1 : fastGrow d (level d ds₂ x + 1) (ds₂.rank x) ≤
      fastGrow d (level d ds₁ x) (ds₁.rank x) := by
    rw [← hr]; exact fastGrow_mono_mid hd hlt hr1
  have h2 := fastGrow_level_le hd hx₁ hr1
  have h3 := rank_parent_lt_fastGrow_level_succ hd hx₂ (hr ▸ hr1)
  omega

private lemma exists_not_iterate_fastGrow_le {d : ℕ} (hd : 1 ≤ d) (k r p : ℕ) :
    ∃ i, p < (fastGrow d k)^[i] r := by
  refine ⟨p + 1, ?_⟩
  have h : ∀ t, r + t ≤ (fastGrow d k)^[t] r := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      have hlt := lt_fastGrow hd k ((fastGrow d k)^[t] r)
      omega
  have := h (p + 1)
  omega

private noncomputable def iterAux (d k r p : ℕ) : ℕ :=
  if hd : 1 ≤ d then
    if 1 ≤ r then
      if fastGrow d k r ≤ p then
        let _ := Classical.decPred fun i ↦ p < (fastGrow d k)^[i] r
        Nat.find (exists_not_iterate_fastGrow_le hd k r p) - 1
      else 0
    else 0
  else 0

private lemma iterAux_spec {d k r p : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (hle : fastGrow d k r ≤ p) :
    1 ≤ iterAux d k r p ∧
    (fastGrow d k)^[iterAux d k r p] r ≤ p ∧
    p < (fastGrow d k)^[iterAux d k r p + 1] r := by
  unfold iterAux
  simp only [hd, hr, hle, ↓reduceDIte, ↓reduceIte]
  let dec := Classical.decPred fun i ↦ p < (fastGrow d k)^[i] r
  set m := @Nat.find _ dec (exists_not_iterate_fastGrow_le hd k r p)
  have hm2 : 2 ≤ m := by
    by_contra hlt; push Not at hlt
    have hspec := @Nat.find_spec _ dec (exists_not_iterate_fastGrow_le hd k r p)
    change p < (fastGrow d k)^[m] r at hspec
    have hr_lt : r < p := lt_of_lt_of_le (lt_fastGrow hd k r) hle
    rcases (by omega : m = 0 ∨ m = 1) with hm | hm <;> rw [hm] at hspec <;> simp at hspec <;> omega
  have hnot := @Nat.find_min _ dec (exists_not_iterate_fastGrow_le hd k r p) (m - 1)
    (Nat.sub_lt (by omega) Nat.one_pos)
  refine ⟨by omega, Nat.le_of_not_lt hnot, ?_⟩
  rw [Nat.sub_add_cancel (by omega)]
  exact @Nat.find_spec _ dec (exists_not_iterate_fastGrow_le hd k r p)

/-- Iteration index of a non-root node `x` with positive rank: the largest `i` such that
`(fastGrow d (level d ds x))^[i] (ds.rank x) ≤ ds.rank (ds.parent x)` (defaulting to `0` at roots,
when `ds.rank x = 0`, or when `d = 0`). -/
noncomputable def iter {n : ℕ} (d : ℕ) (ds : Forest n) (x : Fin n) : ℕ :=
  iterAux d (level d ds x) (ds.rank x) (ds.rank (ds.parent x))

/-- At any root `x`, `iter d ds x = 0`. -/
lemma iter_of_isRoot {n : ℕ} (d : ℕ) {ds : Forest n} {x : Fin n} (hx : ds.IsRoot x) :
    iter d ds x = 0 := by
  rw [iter, level_of_isRoot d hx, iterAux, isRoot_iff.1 hx, fastGrow_zero]
  split_ifs with h1 h2 h3
  · omega
  · rfl
  · rfl
  · rfl

/-- When `ds.rank x = 0`, `iter d ds x = 0`. -/
lemma iter_of_rank_eq_zero {n : ℕ} (d : ℕ) {ds : Forest n} {x : Fin n} (hr : ds.rank x = 0) :
    iter d ds x = 0 := by
  rw [iter, iterAux, hr]; simp

@[simp, grind =]
lemma iter_zero_left {n : ℕ} (ds : Forest n) (x : Fin n) : iter 0 ds x = 0 := by rfl

@[simp, grind =]
lemma iter_init (d n : ℕ) (x : Fin n) : iter d (Forest.init n) x = 0 :=
  iter_of_rank_eq_zero d (init_rank n x)

private lemma iter_congr {n : ℕ} (d : ℕ) {ds₁ ds₂ : Forest n} {x : Fin n}
    (hr : ds₁.rank x = ds₂.rank x) (hpr : ds₁.rank (ds₁.parent x) = ds₂.rank (ds₂.parent x)) :
    iter d ds₁ x = iter d ds₂ x := by
  rw [iter, iter, level_congr d hr hpr, hr, hpr]

/-- For a non-root node `x` with positive rank and `1 ≤ d`, `1 ≤ iter d ds x`. -/
lemma one_le_iter {n : ℕ} {d : ℕ} (hd : 1 ≤ d) {ds : Forest n} {x : Fin n}
    (hx : ¬ ds.IsRoot x) (hr : 1 ≤ ds.rank x) : 1 ≤ iter d ds x :=
  (iterAux_spec hd hr (fastGrow_level_le hd hx hr)).1

/-- For a non-root node `x` with positive rank and `1 ≤ d`,
`(fastGrow d (level d ds x))^[iter d ds x] (ds.rank x) ≤ ds.rank (ds.parent x)`. -/
lemma iterate_fastGrow_iter_le {n : ℕ} {d : ℕ} (hd : 1 ≤ d) {ds : Forest n} {x : Fin n}
    (hx : ¬ ds.IsRoot x) (hr : 1 ≤ ds.rank x) :
    (fastGrow d (level d ds x))^[iter d ds x] (ds.rank x) ≤ ds.rank (ds.parent x) :=
  (iterAux_spec hd hr (fastGrow_level_le hd hx hr)).2.1

/-- Maximality of `iter`: for a non-root node `x` with positive rank and `1 ≤ d`,
`ds.rank (ds.parent x) < (fastGrow d (level d ds x))^[iter d ds x + 1] (ds.rank x)`. -/
lemma rank_parent_lt_iterate_fastGrow_iter_succ {n : ℕ} {d : ℕ} (hd : 1 ≤ d)
    {ds : Forest n} {x : Fin n} (hx : ¬ ds.IsRoot x) (hr : 1 ≤ ds.rank x) :
    ds.rank (ds.parent x) < (fastGrow d (level d ds x))^[iter d ds x + 1] (ds.rank x) :=
  (iterAux_spec hd hr (fastGrow_level_le hd hx hr)).2.2

/-- At level `0`, `iter d ds x < ds.rank x + d`. -/
lemma iter_lt_rank_add_d_of_level_zero {n : ℕ} {d : ℕ} (hd : 1 ≤ d) {ds : Forest n}
    {x : Fin n} (hx : ¬ ds.IsRoot x) (hr : 1 ≤ ds.rank x) (hlev : level d ds x = 0) :
    iter d ds x < ds.rank x + d := by
  have hle := iterate_fastGrow_iter_le hd hx hr
  have hlt := rank_parent_lt_fastGrow_level_succ hd hx hr
  rw [hlev] at hle hlt
  rw [fastGrow_zero_iterate] at hle
  rw [fastGrow_one] at hlt
  omega

/-- At positive level `1 ≤ level d ds x`, `iter d ds x ≤ ds.rank x`. -/
lemma iter_le_rank_of_level_pos {n : ℕ} {d : ℕ} (hd : 1 ≤ d) {ds : Forest n}
    {x : Fin n} (hx : ¬ ds.IsRoot x) (hr : 1 ≤ ds.rank x) (hlev : 1 ≤ level d ds x) :
    iter d ds x ≤ ds.rank x := by
  have hle := iterate_fastGrow_iter_le hd hx hr
  have hlt := rank_parent_lt_fastGrow_level_succ hd hx hr
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hlev
  rw [hk, show k + 1 + 1 = k + 2 by omega, fastGrow_succ_succ] at hlt
  rw [hk] at hle
  by_contra hgt; push Not at hgt
  have hmono := fastGrow_iterate_mono hd (k + 1) (by omega : ds.rank x + 1 ≤ iter d ds x)
    (ds.rank x)
  exact absurd (lt_of_le_of_lt hle hlt) (not_lt_of_ge hmono)

/-- Tarjan--van Leeuwen per-node potential `nodePot d α ds x`. -/
noncomputable def nodePot {n : ℕ} (d α : ℕ) (ds : Forest n) (x : Fin n) : ℕ :=
  if ds.IsRoot x ∨ ds.rank x = 0 then (α + 1) * ds.rank x + d
  else if level d ds x = 0 then (α + 1) * ds.rank x + d - iter d ds x
  else (α + 1 - level d ds x) * ds.rank x - iter d ds x

lemma nodePot_def {n : ℕ} (d α : ℕ) (ds : Forest n) (x : Fin n) :
    nodePot d α ds x =
      if ds.IsRoot x ∨ ds.rank x = 0 then (α + 1) * ds.rank x + d
      else if level d ds x = 0 then (α + 1) * ds.rank x + d - iter d ds x
      else (α + 1 - level d ds x) * ds.rank x - iter d ds x := by rfl

private lemma nodePot_of_root_or_zero {n : ℕ} (d α : ℕ) (ds : Forest n) (x : Fin n)
    (h : ds.IsRoot x ∨ ds.rank x = 0) :
    nodePot d α ds x = (α + 1) * ds.rank x + d := by
  rw [nodePot_def, ite_eq_left_iff]; intro hnot; exact absurd h hnot

@[simp, grind =]
lemma nodePot_init (d α n : ℕ) (x : Fin n) : nodePot d α (Forest.init n) x = d := by
  rw [nodePot_of_root_or_zero d α (init n) x (Or.inl (isRoot_init n x)), init_rank]
  simp

private lemma nodePot_congr {n : ℕ} (d α : ℕ) {ds₁ ds₂ : Forest n} {x : Fin n}
    (hroot : ds₁.IsRoot x ↔ ds₂.IsRoot x) (hr : ds₁.rank x = ds₂.rank x)
    (hpr : ds₁.rank (ds₁.parent x) = ds₂.rank (ds₂.parent x)) :
    nodePot d α ds₁ x = nodePot d α ds₂ x := by
  have hlev := level_congr d hr hpr
  have hit := iter_congr d hr hpr
  rw [nodePot_def, nodePot_def]; simp only [hroot, hr, hlev, hit]

/-- Total Tarjan--van Leeuwen potential summed over all nodes. -/
noncomputable def potential {n : ℕ} (d α : ℕ) (ds : Forest n) : ℕ :=
  ∑ x : Fin n, nodePot d α ds x

lemma potential_def {n : ℕ} (d α : ℕ) (ds : Forest n) :
    potential d α ds = ∑ x : Fin n, nodePot d α ds x := by rfl

/-- Initial potential of `Forest.init n` equals `n * d`. -/
@[simp, grind =]
theorem potential_init (n d α : ℕ) : potential d α (Forest.init n) = n * d := by
  simp [potential_def]

private lemma nodePot_le_root_val {n : ℕ} (d α : ℕ) (ds : Forest n) (x : Fin n) :
    nodePot d α ds x ≤ (α + 1) * ds.rank x + d := by
  rw [nodePot_def]
  split_ifs
  · exact le_rfl
  · exact Nat.sub_le _ _
  · exact le_trans (Nat.sub_le _ _)
      (le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (Nat.le_add_right _ _))

private lemma nodePot_pos_arith {n : ℕ} {d α : ℕ} (hd : 1 ≤ d) {ds : Forest n} {x : Fin n}
    (hx : ¬ ds.IsRoot x) (hr : 1 ≤ ds.rank x) (hα : level d ds x < α) :
    (level d ds x = 0 → iter d ds x ≤ (α + 1) * ds.rank x + d) ∧
    (1 ≤ level d ds x → iter d ds x ≤ (α + 1 - level d ds x) * ds.rank x) := by
  constructor
  · intro h0
    have hi := iter_lt_rank_add_d_of_level_zero hd hx hr h0
    have hmul : ds.rank x ≤ (α + 1) * ds.rank x := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · intro hpos
    have hi := iter_le_rank_of_level_pos hd hx hr hpos
    have hmul : ds.rank x ≤ (α + 1 - level d ds x) * ds.rank x :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega

private lemma nodePot_antitone_parent_rank {n : ℕ} {d α : ℕ} (hd : 1 ≤ d)
    {ds₁ ds₂ : Forest n} {x : Fin n}
    (hx₁ : ¬ ds₁.IsRoot x) (hx₂ : ¬ ds₂.IsRoot x)
    (hr : ds₁.rank x = ds₂.rank x) (hr1 : 1 ≤ ds₁.rank x)
    (hp : ds₁.rank (ds₁.parent x) ≤ ds₂.rank (ds₂.parent x))
    (hα₁ : level d ds₁ x < α) (hα₂ : level d ds₂ x < α) :
    nodePot d α ds₂ x ≤ nodePot d α ds₁ x := by
  have hlev : level d ds₁ x ≤ level d ds₂ x := level_mono_parent_rank hd hx₁ hx₂ hr hr1 hp
  have hr2 : 1 ≤ ds₂.rank x := hr ▸ hr1
  have hnr1 : ¬ (ds₁.IsRoot x ∨ ds₁.rank x = 0) := fun h ↦ h.elim hx₁ (by omega)
  have hnr2 : ¬ (ds₂.IsRoot x ∨ ds₂.rank x = 0) := fun h ↦ h.elim hx₂ (by omega)
  rw [nodePot_def, nodePot_def]; simp only [hnr1, hnr2, ↓reduceIte]
  by_cases hl1 : level d ds₁ x = 0
  · by_cases hl2 : level d ds₂ x = 0
    · simp only [hl1, hl2, ↓reduceIte, hr]
      have hle1 := iterate_fastGrow_iter_le hd hx₁ hr1
      have hlt2 := rank_parent_lt_iterate_fastGrow_iter_succ hd hx₂ hr2
      rw [hl1, fastGrow_zero_iterate, hr] at hle1
      rw [hl2, fastGrow_zero_iterate] at hlt2
      exact Nat.sub_le_sub_left (by omega) _
    · simp only [hl1, hl2, ↓reduceIte, hr]
      have hi1 := iter_lt_rank_add_d_of_level_zero hd hx₁ hr1 hl1
      have hi2 := one_le_iter hd hx₂ hr2
      have hsub : (α + 1 - level d ds₂ x) * ds₂.rank x ≤ α * ds₂.rank x :=
        Nat.mul_le_mul_right _ (by omega)
      have hmul : (α + 1) * ds₂.rank x = α * ds₂.rank x + ds₂.rank x := by rw [add_mul, one_mul]
      omega
  · have hpos1 : 1 ≤ level d ds₁ x := Nat.pos_of_ne_zero hl1
    have hl2 : level d ds₂ x ≠ 0 := by omega
    simp only [hl1, hl2, ↓reduceIte, hr]
    by_cases hEq : level d ds₁ x = level d ds₂ x
    · rw [hEq]
      have hi : iter d ds₁ x ≤ iter d ds₂ x := by
        by_contra hgt; push Not at hgt
        have hle1 := iterate_fastGrow_iter_le hd hx₁ hr1
        have hlt2 := rank_parent_lt_iterate_fastGrow_iter_succ hd hx₂ hr2
        rw [hEq, hr] at hle1
        have hmono := fastGrow_iterate_mono hd (level d ds₂ x) (Nat.add_one_le_iff.2 hgt)
          (ds₂.rank x)
        exact absurd (lt_of_le_of_lt (le_trans hle1 hp) hlt2) (not_lt_of_ge hmono)
      exact Nat.sub_le_sub_left hi _
    · have hi1 := iter_le_rank_of_level_pos hd hx₁ hr1 hpos1
      have hi2 := one_le_iter hd hx₂ hr2
      have hdiff : α + 1 - level d ds₂ x + 1 ≤ α + 1 - level d ds₁ x := by omega
      have hmul : (α + 1 - level d ds₂ x) * ds₂.rank x + ds₂.rank x ≤
          (α + 1 - level d ds₁ x) * ds₂.rank x := by
        have := Nat.mul_le_mul_right (ds₂.rank x) hdiff; rwa [add_mul, one_mul] at this
      omega

private lemma nodePot_lt_of_reparent_same_level {n : ℕ} {d α : ℕ} (hd : 1 ≤ d)
    {ds₁ ds₂ : Forest n} {x y : Fin n}
    (hx₁ : ¬ ds₁.IsRoot x) (hy₁ : ¬ ds₁.IsRoot y) (hx₂ : ¬ ds₂.IsRoot x)
    (hr : ds₁.rank x = ds₂.rank x) (hrx : 1 ≤ ds₁.rank x)
    (hxy : ds₁.rank (ds₁.parent x) ≤ ds₁.rank y)
    (hlevEq : level d ds₁ x = level d ds₁ y)
    (hnew : ds₁.rank (ds₁.parent y) ≤ ds₂.rank (ds₂.parent x))
    (hα₁ : level d ds₁ x < α) (hα₂ : level d ds₂ x < α) :
    nodePot d α ds₂ x + 1 ≤ nodePot d α ds₁ x := by
  have hry : 1 ≤ ds₁.rank y := by
    have := ds₁.rank_lt_parent x (isRoot_iff.not.1 hx₁)
    omega
  have hp_le : ds₁.rank (ds₁.parent x) ≤ ds₂.rank (ds₂.parent x) :=
    le_trans hxy (le_trans (le_of_lt (ds₁.rank_lt_parent y (isRoot_iff.not.1 hy₁))) hnew)
  have hlev_le : level d ds₁ x ≤ level d ds₂ x :=
    level_mono_parent_rank hd hx₁ hx₂ hr hrx hp_le
  have hr2 : 1 ≤ ds₂.rank x := hr ▸ hrx
  have hnr1 : ¬ (ds₁.IsRoot x ∨ ds₁.rank x = 0) := fun h ↦ h.elim hx₁ (by omega)
  have hnr2 : ¬ (ds₂.IsRoot x ∨ ds₂.rank x = 0) := fun h ↦ h.elim hx₂ (by omega)
  rw [nodePot_def, nodePot_def]; simp only [hnr1, hnr2, ↓reduceIte]
  by_cases hEq : level d ds₁ x = level d ds₂ x
  · have hiter_lt : iter d ds₁ x + 1 ≤ iter d ds₂ x := by
      set k := level d ds₁ x
      have h1 := iterate_fastGrow_iter_le hd hx₁ hrx
      have h2 : (fastGrow d k)^[iter d ds₁ x + 1] (ds₁.rank x) ≤ fastGrow d k (ds₁.rank y) := by
        rw [Function.iterate_succ_apply']
        exact fastGrow_mono_right hd k (le_trans h1 hxy)
      have h3 : fastGrow d k (ds₁.rank y) ≤ ds₁.rank (ds₁.parent y) :=
        hlevEq ▸ fastGrow_level_le hd hy₁ hry
      have h4 : (fastGrow d (level d ds₂ x))^[iter d ds₁ x + 1] (ds₂.rank x) ≤
          ds₂.rank (ds₂.parent x) := by
        rw [← hEq, ← hr]; exact le_trans h2 (le_trans h3 hnew)
      have h5 := rank_parent_lt_iterate_fastGrow_iter_succ hd hx₂ hr2
      by_contra hgt; push Not at hgt
      have hmono := fastGrow_iterate_mono hd (level d ds₂ x) (Nat.add_one_le_iff.2 hgt)
        (ds₂.rank x)
      exact absurd (lt_of_le_of_lt h4 h5) (not_lt_of_ge hmono)
    have harith := nodePot_pos_arith hd hx₂ hr2 hα₂
    by_cases hl : level d ds₁ x = 0
    · have hl2 : level d ds₂ x = 0 := hEq.symm.trans hl
      simp only [hl, hl2, ↓reduceIte, hr]
      have hle2 := harith.1 hl2; omega
    · have hl2 : level d ds₂ x ≠ 0 := by omega
      simp only [hl2, ↓reduceIte, hr, hEq]
      have hle2 := harith.2 (Nat.pos_of_ne_zero hl2); omega
  · have hl2 : level d ds₂ x ≠ 0 := by omega
    have hi2 := one_le_iter hd hx₂ hr2
    by_cases hl1 : level d ds₁ x = 0
    · simp only [hl1, hl2, ↓reduceIte, hr]
      have hi1 := iter_lt_rank_add_d_of_level_zero hd hx₁ hrx hl1
      have hsub : (α + 1 - level d ds₂ x) * ds₂.rank x ≤ α * ds₂.rank x :=
        Nat.mul_le_mul_right _ (by omega)
      have hmul : (α + 1) * ds₂.rank x = α * ds₂.rank x + ds₂.rank x := by rw [add_mul, one_mul]
      have hge1 : 1 ≤ α * ds₂.rank x := Nat.mul_pos (by omega) hr2
      omega
    · have hpos1 : 1 ≤ level d ds₁ x := Nat.pos_of_ne_zero hl1
      simp only [hl1, hl2, ↓reduceIte, hr]
      have hi1 := iter_le_rank_of_level_pos hd hx₁ hrx hpos1
      have hdiff : α + 1 - level d ds₂ x + 1 ≤ α + 1 - level d ds₁ x := by omega
      have hmul : (α + 1 - level d ds₂ x) * ds₂.rank x + ds₂.rank x ≤
          (α + 1 - level d ds₁ x) * ds₂.rank x := by
        have := Nat.mul_le_mul_right (ds₂.rank x) hdiff; rwa [add_mul, one_mul] at this
      have hge1 : 1 ≤ (α + 1 - level d ds₂ x) * ds₂.rank x := Nat.mul_pos (by omega) hr2
      omega

/-- Potential change of `Forest.link`: linking two roots increases the potential by at most
`α + 1`. -/
theorem potential_link_le {n : ℕ} {d α : ℕ} (hd : 1 ≤ d) {ds : Forest n}
    (hbound : ∀ x : Fin n, ds.rank x < fastGrow d α 1)
    {r₁ r₂ : Fin n} (h₁ : ds.IsRoot r₁) (h₂ : ds.IsRoot r₂)
    (hbound' : ∀ x : Fin n, (ds.link r₁ r₂ h₂).rank x < fastGrow d α 1) :
    potential d α (ds.link r₁ r₂ h₂) ≤ potential d α ds + (α + 1) := by
  by_cases hEq : r₁ = r₂
  · subst hEq; rw [link_self]; omega
  · set ds' := ds.link r₁ r₂ h₂
    by_cases hlt : ds.rank r₁ < ds.rank r₂
    · have hle : ds.rank r₁ ≤ ds.rank r₂ := le_of_lt hlt
      have hle_z : ∀ z : Fin n, nodePot d α ds' z ≤ nodePot d α ds z := fun z ↦ by
        by_cases hzr1 : z = r₁
        · subst hzr1
          have hr1 : ds'.rank z = ds.rank z := ds.rank_link_of_rank_lt h₂ hEq hlt z
          rw [nodePot_of_root_or_zero d α ds z (Or.inl h₁), ← hr1]
          exact nodePot_le_root_val d α ds' z
        · have hp : ds'.parent z = ds.parent z := by
            rw [ds.parent_link_of_rank_le h₂ hEq hle z]; simp [hzr1]
          have hr : ds'.rank z = ds.rank z := ds.rank_link_of_rank_lt h₂ hEq hlt z
          have hpr : ds'.rank (ds'.parent z) = ds.rank (ds.parent z) := by
            rw [hp]; exact ds.rank_link_of_rank_lt h₂ hEq hlt (ds.parent z)
          have hroot : ds'.IsRoot z ↔ ds.IsRoot z := by simp only [isRoot_iff, hp]
          exact le_of_eq (nodePot_congr d α hroot hr hpr)
      rw [potential_def, potential_def]
      exact le_trans (Finset.sum_le_sum fun z _ ↦ hle_z z) (Nat.le_add_right _ _)
    · by_cases hgt : ds.rank r₂ < ds.rank r₁
      · have hle_z : ∀ z : Fin n, nodePot d α ds' z ≤ nodePot d α ds z := fun z ↦ by
          by_cases hzr2 : z = r₂
          · subst hzr2
            have hr2 : ds'.rank z = ds.rank z := ds.rank_link_of_rank_gt h₂ hgt z
            rw [nodePot_of_root_or_zero d α ds z (Or.inl h₂), ← hr2]
            exact nodePot_le_root_val d α ds' z
          · have hp : ds'.parent z = ds.parent z := by
              rw [ds.parent_link_of_rank_gt h₂ hgt z]; simp [hzr2]
            have hr : ds'.rank z = ds.rank z := ds.rank_link_of_rank_gt h₂ hgt z
            have hpr : ds'.rank (ds'.parent z) = ds.rank (ds.parent z) := by
              rw [hp]; exact ds.rank_link_of_rank_gt h₂ hgt (ds.parent z)
            have hroot : ds'.IsRoot z ↔ ds.IsRoot z := by simp only [isRoot_iff, hp]
            exact le_of_eq (nodePot_congr d α hroot hr hpr)
        rw [potential_def, potential_def]
        exact le_trans (Finset.sum_le_sum fun z _ ↦ hle_z z) (Nat.le_add_right _ _)
      · have hrEq : ds.rank r₁ = ds.rank r₂ := by omega
        have hle : ds.rank r₁ ≤ ds.rank r₂ := le_of_eq hrEq
        have hle_ne : ∀ z : Fin n, z ≠ r₂ → nodePot d α ds' z ≤ nodePot d α ds z := by
          intro z hzr2
          by_cases hzr1 : z = r₁
          · subst hzr1
            have hr1 : ds'.rank z = ds.rank z := by
              rw [ds.rank_link_of_rank_eq h₂ hEq hrEq z]; simp [hzr2]
            rw [nodePot_of_root_or_zero d α ds z (Or.inl h₁), ← hr1]
            exact nodePot_le_root_val d α ds' z
          · have hp : ds'.parent z = ds.parent z := by
              rw [ds.parent_link_of_rank_le h₂ hEq hle z]; simp [hzr1]
            have hr : ds'.rank z = ds.rank z := by
              rw [ds.rank_link_of_rank_eq h₂ hEq hrEq z]; simp [hzr2]
            have hpr : ds.rank (ds.parent z) ≤ ds'.rank (ds'.parent z) := by
              rw [hp, ds.rank_link_of_rank_eq h₂ hEq hrEq (ds.parent z)]
              split_ifs with heq
              · rw [heq]; omega
              · exact le_rfl
            by_cases hrz : ds.IsRoot z
            · have hrz' : ds'.IsRoot z := by rw [isRoot_iff, hp]; exact isRoot_iff.1 hrz
              rw [nodePot_of_root_or_zero d α ds' z (Or.inl hrz'),
                nodePot_of_root_or_zero d α ds z (Or.inl hrz), hr]
            · have hrz' : ¬ ds'.IsRoot z := by rw [isRoot_iff, hp]; exact isRoot_iff.not.1 hrz
              by_cases hr0 : ds.rank z = 0
              · have hr0' : ds'.rank z = 0 := hr.trans hr0
                rw [nodePot_of_root_or_zero d α ds' z (Or.inr hr0'),
                  nodePot_of_root_or_zero d α ds z (Or.inr hr0), hr0', hr0]
              · have hr1 : 1 ≤ ds.rank z := Nat.pos_of_ne_zero hr0
                exact nodePot_antitone_parent_rank hd hrz hrz' hr.symm hr1 hpr
                  (level_lt_of_rank_lt hd hrz hr1 (hbound (ds.parent z)))
                  (level_lt_of_rank_lt hd hrz' (hr ▸ hr1) (hbound' (ds'.parent z)))
        have hr2_root : ds'.IsRoot r₂ :=
          (ds.isRoot_link_of_rank_le h₂ hEq hle r₂).2 ⟨h₂, Ne.symm hEq⟩
        have hr2_rank : ds'.rank r₂ = ds.rank r₂ + 1 := by
          rw [ds.rank_link_of_rank_eq h₂ hEq hrEq r₂]; simp
        have hr2_pot : nodePot d α ds' r₂ = nodePot d α ds r₂ + (α + 1) := by
          rw [nodePot_of_root_or_zero d α ds' r₂ (Or.inl hr2_root),
            nodePot_of_root_or_zero d α ds r₂ (Or.inl h₂), hr2_rank]
          ring
        have hsum_eq : ∀ f : Fin n → ℕ,
            ∑ z : Fin n, f z = f r₂ + ∑ z ∈ Finset.univ.erase r₂, f z :=
          fun f ↦ (Finset.add_sum_erase Finset.univ f (Finset.mem_univ r₂)).symm
        rw [potential_def, potential_def, hsum_eq (nodePot d α ds'), hsum_eq (nodePot d α ds),
          hr2_pot]
        have hrest : ∑ z ∈ Finset.univ.erase r₂, nodePot d α ds' z ≤
            ∑ z ∈ Finset.univ.erase r₂, nodePot d α ds z :=
          Finset.sum_le_sum fun z hz ↦ hle_ne z (Finset.ne_of_mem_erase hz)
        omega

private lemma rank_gap_lt {n : ℕ} (ds : Forest n) {x : Fin n} (hx : ds.parent x ≠ x) :
    ds.maxRank - ds.rank (ds.parent x) < ds.maxRank - ds.rank x := by
  have := ds.rank_lt_parent x hx
  have := ds.rank_le_maxRank (ds.parent x)
  omega

private lemma pathNodes_eq_append_of_mem {n : ℕ} (ds : Forest n) {x y : Fin n}
    (hy : y ∈ ds.pathNodes x) :
    ∃ pre, ds.pathNodes x = pre ++ ds.pathNodes y := by
  by_cases hx : ds.IsRoot x
  · rw [pathNodes_of_isRoot hx, List.mem_singleton] at hy
    subst hy; exact ⟨[], by rw [List.nil_append, pathNodes_of_isRoot hx]⟩
  · rw [pathNodes_of_not_isRoot hx, List.mem_cons] at hy
    rcases hy with rfl | hy'
    · exact ⟨[], by rw [List.nil_append, pathNodes_of_not_isRoot hx]⟩
    · obtain ⟨pre, hpre⟩ := pathNodes_eq_append_of_mem ds hy'
      exact ⟨x :: pre, by rw [pathNodes_of_not_isRoot hx, hpre, List.cons_append]⟩
termination_by ds.maxRank - ds.rank x
decreasing_by exact rank_gap_lt ds (isRoot_iff.not.1 hx)

private lemma mem_pathNodes_self {n : ℕ} (ds : Forest n) (u : Fin n) :
    u ∈ ds.pathNodes u := by
  by_cases hu : ds.IsRoot u
  · rw [pathNodes_of_isRoot hu]; exact List.mem_singleton_self u
  · rw [pathNodes_of_not_isRoot hu]; exact List.mem_cons_self

private lemma prefix_rank_lt_of_pathNodes_append {n : ℕ} (ds : Forest n) (u z : Fin n) :
    ∀ p, ds.pathNodes z = p ++ ds.pathNodes u → ∀ a ∈ p, ds.rank a < ds.rank u := by
  intro p hp a ha
  cases p with
  | nil => cases ha
  | cons b bs =>
    by_cases hz : ds.IsRoot z
    · rw [pathNodes_of_isRoot hz] at hp
      have hlen := congr_arg List.length hp
      simp only [List.length_cons, List.length_nil, List.length_append, length_pathNodes] at hlen
      have := ds.one_le_findSteps u; omega
    · rw [pathNodes_of_not_isRoot hz, List.cons_append] at hp
      injection hp with hzb htail; subst hzb
      rw [List.mem_cons] at ha
      rcases ha with rfl | habs
      · exact ds.rank_lt_of_mem_pathNodes_parent hz
          (htail ▸ List.mem_append_right bs (mem_pathNodes_self ds u))
      · exact prefix_rank_lt_of_pathNodes_append ds u (ds.parent z) bs htail a habs
termination_by ds.maxRank - ds.rank z
decreasing_by exact rank_gap_lt ds (isRoot_iff.not.1 hz)

private lemma rank_parent_le_of_mem_pathNodes_of_rank_lt {n : ℕ} (ds : Forest n)
    {x u v : Fin n} (hu : u ∈ ds.pathNodes x) (hv : v ∈ ds.pathNodes x)
    (hlt : ds.rank u < ds.rank v) :
    ds.rank (ds.parent u) ≤ ds.rank v := by
  obtain ⟨pre, hpre⟩ := pathNodes_eq_append_of_mem ds hu
  have hnot_pre : v ∉ pre := fun hvpre ↦
    lt_asymm hlt (prefix_rank_lt_of_pathNodes_append ds u x pre hpre v hvpre)
  rw [hpre, List.mem_append] at hv
  have hv_tail : v ∈ ds.pathNodes u := hv.resolve_left hnot_pre
  have hur : ¬ ds.IsRoot u := fun hr ↦ by
    rw [pathNodes_of_isRoot hr, List.mem_singleton] at hv_tail
    subst hv_tail; exact lt_irrefl _ hlt
  rw [pathNodes_of_not_isRoot hur, List.mem_cons] at hv_tail
  have hv_par : v ∈ ds.pathNodes (ds.parent u) :=
    hv_tail.resolve_left fun h ↦ by subst h; exact lt_irrefl _ hlt
  exact ds.rank_le_of_mem_pathNodes (ds.parent u) v hv_par

/-- Amortized bound for `Forest.findCompress`: if every node's rank is strictly less than
`fastGrow d α 1`, then `steps + potential d α ds' ≤ potential d α ds + (α + 3)`. -/
theorem findCompress_amortized {n : ℕ} {d α : ℕ} (hd : 1 ≤ d) {ds : Forest n}
    (hbound : ∀ z : Fin n, ds.rank z < fastGrow d α 1) (x : Fin n) :
    (ds.findCompress x).2.2 + potential d α (ds.findCompress x).1 ≤
      potential d α ds + (α + 3) := by
  set ds' := (ds.findCompress x).1
  set P : Finset (Fin n) := (ds.pathNodes x).toFinset
  have hP_card : P.card = ds.findSteps x := by
    rw [List.toFinset_card_of_nodup (ds.nodup_pathNodes x), ds.length_pathNodes x]
  let isDrop (y : Fin n) : Prop :=
    (¬ ds.IsRoot y ∧ 1 ≤ ds.rank y) ∧
      ∃ z ∈ P, ¬ ds.IsRoot z ∧ ds.rank y < ds.rank z ∧ level d ds y = level d ds z
  classical
  set D : Finset (Fin n) := P.filter isDrop
  set G : Finset (Fin n) := P.filter fun y ↦ ¬ isDrop y
  have hDG_card : D.card + G.card = P.card := Finset.card_filter_add_card_filter_not _
  have hmono_all : ∀ z : Fin n, nodePot d α ds' z ≤ nodePot d α ds z := by
    intro z
    by_cases hmem : z ∈ ds.pathNodes x
    · by_cases hrz : ds.IsRoot z
      · have hrz' : ds'.IsRoot z := (ds.isRoot_findCompress x z).2 hrz
        rw [nodePot_of_root_or_zero d α ds' z (Or.inl hrz'),
          nodePot_of_root_or_zero d α ds z (Or.inl hrz), rank_findCompress]
      · have hrz' : ¬ ds'.IsRoot z := by rwa [isRoot_findCompress]
        by_cases hr0 : ds.rank z = 0
        · have hr0' : ds'.rank z = 0 := by rw [rank_findCompress, hr0]
          rw [nodePot_of_root_or_zero d α ds' z (Or.inr hr0'),
            nodePot_of_root_or_zero d α ds z (Or.inr hr0), hr0', hr0]
        · have hr1 : 1 ≤ ds.rank z := Nat.pos_of_ne_zero hr0
          have hp_le : ds.rank (ds.parent z) ≤ ds'.rank (ds'.parent z) := by
            rw [rank_findCompress, ds.parent_findCompress_of_mem hmem,
              ← ds.root_eq_of_mem_pathNodes hmem, ← ds.root_parent z]
            exact ds.rank_le_rank_root (ds.parent z)
          exact nodePot_antitone_parent_rank hd hrz hrz' (ds.rank_findCompress x z).symm hr1 hp_le
            (level_lt_of_rank_lt hd hrz hr1 (hbound (ds.parent z)))
            (level_lt_of_rank_lt hd hrz' ((ds.rank_findCompress x z).symm ▸ hr1)
              (by rw [rank_findCompress]; exact hbound (ds'.parent z)))
    · have hp : ds'.parent z = ds.parent z := ds.parent_findCompress_of_notMem hmem
      have hroot : ds'.IsRoot z ↔ ds.IsRoot z := by simp only [isRoot_iff, hp]
      have hpr : ds'.rank (ds'.parent z) = ds.rank (ds.parent z) := by
        rw [rank_findCompress, hp]
      exact le_of_eq (nodePot_congr d α hroot (rank_findCompress ds x z) hpr)
  have hdrop : ∀ y ∈ D, nodePot d α ds' y + 1 ≤ nodePot d α ds y := by
    intro y hy
    simp only [D, Finset.mem_filter, isDrop] at hy
    obtain ⟨hyP, ⟨hy_nr, hy_r1⟩, z, hzP, hz_nr, hlt_yz, hlevEq⟩ := hy
    have hy_mem : y ∈ ds.pathNodes x := List.mem_toFinset.1 hyP
    have hz_mem : z ∈ ds.pathNodes x := List.mem_toFinset.1 hzP
    have hy_nr' : ¬ ds'.IsRoot y := by rwa [isRoot_findCompress]
    have hxy := rank_parent_le_of_mem_pathNodes_of_rank_lt ds hy_mem hz_mem hlt_yz
    have hnew : ds.rank (ds.parent z) ≤ ds'.rank (ds'.parent y) := by
      rw [rank_findCompress, ds.parent_findCompress_of_mem hy_mem,
        ← ds.root_eq_of_mem_pathNodes hz_mem, ← ds.root_parent z]
      exact ds.rank_le_rank_root (ds.parent z)
    exact nodePot_lt_of_reparent_same_level hd hy_nr hz_nr hy_nr' (ds.rank_findCompress x y).symm
      hy_r1 hxy hlevEq hnew (level_lt_of_rank_lt hd hy_nr hy_r1 (hbound (ds.parent y)))
      (level_lt_of_rank_lt hd hy_nr' ((ds.rank_findCompress x y).symm ▸ hy_r1)
        (by rw [rank_findCompress]; exact hbound (ds'.parent y)))
  have hG_card : G.card ≤ α + 2 := by
    set G_root := G.filter fun y ↦ ds.IsRoot y
    set G_zero := G.filter fun y ↦ ¬ ds.IsRoot y ∧ ds.rank y = 0
    set G_act := G.filter fun y ↦ ¬ ds.IsRoot y ∧ 1 ≤ ds.rank y
    have hG_sub : G ⊆ G_root ∪ (G_zero ∪ G_act) := fun y hy ↦ by
      simp only [Finset.mem_union, G_root, G_zero, G_act, Finset.mem_filter]
      by_cases h1 : ds.IsRoot y
      · exact Or.inl ⟨hy, h1⟩
      · by_cases h2 : ds.rank y = 0
        · exact Or.inr (Or.inl ⟨hy, h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hy, h1, Nat.pos_of_ne_zero h2⟩)
    have hroot_le : G_root.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb ↦ by
      simp only [G_root, G, Finset.mem_filter] at ha hb
      have ha' := ds.root_eq_of_mem_pathNodes (List.mem_toFinset.1 ha.1.1)
      have hb' := ds.root_eq_of_mem_pathNodes (List.mem_toFinset.1 hb.1.1)
      rw [ds.root_of_isRoot ha.2] at ha'; rw [ds.root_of_isRoot hb.2] at hb'
      exact ha'.trans hb'.symm
    have hzero_le : G_zero.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb ↦ by
      simp only [G_zero, G, Finset.mem_filter] at ha hb
      exact ds.rank_inj_on_pathNodes x a b (List.mem_toFinset.1 ha.1.1)
        (List.mem_toFinset.1 hb.1.1) (ha.2.2.trans hb.2.2.symm)
    have hact_le : G_act.card ≤ α := by
      have himg : G_act.image (level d ds) ⊆ Finset.range α := fun k hk ↦ by
        rw [Finset.mem_image] at hk; obtain ⟨y, hy, rfl⟩ := hk
        simp only [G_act, Finset.mem_filter] at hy
        exact Finset.mem_range.2 (level_lt_of_rank_lt hd hy.2.1 hy.2.2 (hbound (ds.parent y)))
      have hinj : Set.InjOn (level d ds) (G_act : Set (Fin n)) := fun a ha b hb hlev ↦ by
        simp only [Finset.mem_coe, G_act, G, Finset.mem_filter, isDrop] at ha hb
        by_contra hne
        have hrank_ne : ds.rank a ≠ ds.rank b := fun hrv ↦
          hne (ds.rank_inj_on_pathNodes x a b (List.mem_toFinset.1 ha.1.1)
            (List.mem_toFinset.1 hb.1.1) hrv)
        rcases lt_or_gt_of_ne hrank_ne with hlt | hgt
        · exact ha.1.2 ⟨⟨ha.2.1, ha.2.2⟩, b, hb.1.1, hb.2.1, hlt, hlev⟩
        · exact hb.1.2 ⟨⟨hb.2.1, hb.2.2⟩, a, ha.1.1, ha.2.1, hgt, hlev.symm⟩
      calc G_act.card = (G_act.image (level d ds)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range α).card := Finset.card_le_card himg
        _ = α := Finset.card_range α
    calc G.card ≤ (G_root ∪ (G_zero ∪ G_act)).card := Finset.card_le_card hG_sub
      _ ≤ G_root.card + (G_zero ∪ G_act).card := Finset.card_union_le _ _
      _ ≤ G_root.card + (G_zero.card + G_act.card) :=
        Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ α + 2 := by omega
  have hpot_drop : D.card + potential d α ds' ≤ potential d α ds := by
    have hsplit : ∀ f : Fin n → ℕ,
        ∑ z : Fin n, f z = (∑ z ∈ D, f z) + (∑ z ∈ Finset.univ \ D, f z) := fun f ↦ by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1; ext z; simp
    rw [potential_def, potential_def, hsplit (nodePot d α ds'), hsplit (nodePot d α ds)]
    have hD_sum : D.card + ∑ z ∈ D, nodePot d α ds' z ≤ ∑ z ∈ D, nodePot d α ds z := by
      calc D.card + ∑ z ∈ D, nodePot d α ds' z
          = ∑ z ∈ D, (nodePot d α ds' z + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one,
              add_comm]
        _ ≤ ∑ z ∈ D, nodePot d α ds z := Finset.sum_le_sum hdrop
    have hrest_sum : ∑ z ∈ Finset.univ \ D, nodePot d α ds' z ≤
        ∑ z ∈ Finset.univ \ D, nodePot d α ds z :=
      Finset.sum_le_sum fun z _ ↦ hmono_all z
    omega
  rw [findCompress_snd_snd, ← hP_card, ← hDG_card]
  omega

/-- Amortized bound for `Forest.union`: one union operation satisfies
`steps + potential d α ds' ≤ potential d α ds + (3 * α + 8)`. -/
lemma union_amortized {n : ℕ} {d α : ℕ} (hd : 1 ≤ d) {ds : Forest n}
    (hds : ds.HasExpSubtree) (hlog : Nat.log 2 n < fastGrow d α 1) (x y : Fin n) :
    (ds.union x y).2 + potential d α (ds.union x y).1 ≤
      potential d α ds + (3 * α + 8) := by
  have hbd : ∀ ds0 : Forest n, ds0.HasExpSubtree → ∀ z : Fin n, ds0.rank z < fastGrow d α 1 :=
    fun ds0 h0 z ↦ lt_of_le_of_lt (rank_le_log h0 z) hlog
  rw [union_fst, union_snd]
  set ds₁ := (ds.findCompress x).1
  set ds₂ := (ds₁.findCompress y).1
  have hds₁ : ds₁.HasExpSubtree := hasExpSubtree_findCompress hds x
  have hds₂ : ds₂.HasExpSubtree := hasExpSubtree_findCompress hds₁ y
  have h1 := findCompress_amortized hd (hbd ds hds) x
  have h2 := findCompress_amortized hd (hbd ds₁ hds₁) y
  have hroot1 : ds₂.IsRoot (ds.findCompress x).2.1 := by
    rw [isRoot_findCompress, isRoot_findCompress, findCompress_fst_snd]; exact ds.isRoot_root x
  have hroot2 : ds₂.IsRoot (ds₁.findCompress y).2.1 := by
    rw [isRoot_findCompress, findCompress_fst_snd]; exact ds₁.isRoot_root y
  have h3 := potential_link_le hd (hbd ds₂ hds₂) hroot1 hroot2
    (hbd _ (hasExpSubtree_link hds₂ hroot1 hroot2))
  linarith

private lemma runOps_amortized {n : ℕ} {d α : ℕ} (hd : 1 ≤ d) {ds : Forest n}
    (hds : ds.HasExpSubtree) (hlog : Nat.log 2 n < fastGrow d α 1) (ops : List (Op n)) :
    (ds.runOps ops).2 + potential d α (ds.runOps ops).1 ≤
      potential d α ds + ops.length * (3 * α + 8) := by
  induction ops generalizing ds with
  | nil => rw [runOps_nil]; simp
  | cons op ops ih =>
    cases op with
    | find x =>
      simp only [runOps_cons_find, List.length_cons]
      have h1 := findCompress_amortized hd
        (fun z ↦ lt_of_le_of_lt (rank_le_log hds z) hlog) x
      have h2 := ih (hasExpSubtree_findCompress hds x)
      nlinarith
    | union x y =>
      simp only [runOps_cons_union, List.length_cons]
      have h1 := union_amortized hd hds hlog x y
      have h2 := ih (hasExpSubtree_union hds x y)
      nlinarith

/-- Tarjan's inverse Ackermann amortized complexity theorem: executing `ops` of length `m` on
`Forest.init n` takes at most `12 * (m + n) * invAckermann m n` total steps. -/
theorem runOps_steps_le_invAckermann (n : ℕ) (ops : List (Forest.Op n)) :
    ((Forest.init n).runOps ops).2 ≤ 12 * (ops.length + n) * invAckermann ops.length n := by
  set m := ops.length
  set d := max 1 (m / max 1 n)
  set α := invAckermann m n
  have hd : 1 ≤ d := le_max_left 1 _
  have hα : 1 ≤ α := one_le_invAckermann m n
  have hrun := runOps_amortized hd (hasExpSubtree_init n) (log_lt_fastGrow_invAckermann m n) ops
  rw [potential_init] at hrun
  have hnd : n * d ≤ m + n := by
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hmax : max 1 n = n := max_eq_right (Nat.pos_of_ne_zero hn0)
      have hd_le : d ≤ 1 + m / n := by
        simp only [d, hmax]; exact max_le (Nat.le_add_right 1 _) (Nat.le_add_left _ 1)
      calc n * d ≤ n * (1 + m / n) := Nat.mul_le_mul_left n hd_le
        _ = n + n * (m / n) := by rw [mul_add, mul_one]
        _ ≤ n + m := Nat.add_le_add_left (Nat.mul_div_le m n) n
        _ = m + n := add_comm n m
  have hsteps : ((init n).runOps ops).2 ≤ (m + n) + m * (3 * α + 8) := by linarith
  have h38 : 3 * α + 8 ≤ 11 * α := by omega
  have h1 : m * (3 * α + 8) ≤ m * (11 * α) := Nat.mul_le_mul_left m h38
  have h2 : m + n ≤ (m + n) * α := Nat.le_mul_of_pos_right _ hα
  calc ((init n).runOps ops).2 ≤ (m + n) + m * (3 * α + 8) := hsteps
    _ ≤ (m + n) * α + m * (11 * α) := Nat.add_le_add h2 h1
    _ ≤ (m + n) * α + (m + n) * (11 * α) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right m n)) _
    _ = 12 * (m + n) * α := by ring

/-- Connected-component construction via `Forest.componentsOfEdges` runs in
`O((edges.length + n) * invAckermann edges.length n)` steps. -/
theorem componentsOfEdges_steps_le (n : ℕ) (edges : List (Fin n × Fin n)) :
    (Forest.componentsOfEdges n edges).2 ≤
      12 * (edges.length + n) * invAckermann edges.length n := by
  rw [componentsOfEdges_def]
  simpa only [List.length_map] using
    runOps_steps_le_invAckermann n (edges.map fun e ↦ Op.union e.1 e.2)

end Potential

/-! ### Part 5: Concrete Nontrivial Witnesses -/

section Examples

/-- Concrete connected-component disjoint-set forest on `Fin 5` from edges
`(0, 1), (1, 2), (3, 4)`. -/
def exampleComponents : Forest 5 :=
  (Forest.componentsOfEdges 5 [(0, 1), (1, 2), (3, 4)]).1

lemma exampleComponents_def :
    exampleComponents = (Forest.componentsOfEdges 5 [(0, 1), (1, 2), (3, 4)]).1 := by rfl

/-- In `exampleComponents`, vertices `0` and `2` lie in the same component. -/
theorem exampleComponents_equiv_zero_two : exampleComponents.equivRel 0 2 := by
  rw [exampleComponents_def, equivRel_componentsOfEdges]
  exact Relation.EqvGen.trans 0 1 2
    (Relation.EqvGen.rel 0 1 (by simp))
    (Relation.EqvGen.rel 1 2 (by simp))

/-- In `exampleComponents`, vertices `3` and `4` lie in the same component. -/
theorem exampleComponents_equiv_three_four : exampleComponents.equivRel 3 4 := by
  rw [exampleComponents_def, equivRel_componentsOfEdges]
  exact Relation.EqvGen.rel 3 4 (by simp)

/-- In `exampleComponents`, vertices `0` and `3` lie in distinct components. -/
theorem exampleComponents_not_equiv_zero_three : ¬ exampleComponents.equivRel 0 3 := by
  rw [exampleComponents_def, equivRel_componentsOfEdges]
  intro h
  have hpart : ∀ a b : Fin 5,
      Relation.EqvGen (fun u v ↦ (u, v) ∈ ([(0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5))) a b →
      (a.val < 3 ↔ b.val < 3) := by
    intro a b hab
    induction hab with
    | rel u v huv =>
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have := (hpart 0 3 h).1 (by decide)
  omega

end Examples

end PaperLib.DisjointSet
