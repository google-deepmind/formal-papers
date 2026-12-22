/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.Extension.LinearExtension
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Rank Intervals of Finite Posets and Interval-Order Representations

This module develops rank intervals of finite partially ordered sets and selector representations
for finite interval orders under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
formalized in 1-to-1 correspondence:

1. **Minimum and maximum positions and ranks**: zero-based position bounds `Order.minPos` and
   `Order.maxPos` and one-based rank bounds `Order.minRank` and `Order.maxRank` for elements of a
   finite poset, their exact offset identities (`Order.minRank_eq_minPos_add_one`,
   `Order.maxRank_eq_maxPos_add_one`), and necessity of the interval bounds for every linear
   extension (`Order.minPos_le_symm_of_isLinearExtension`,
   `Order.symm_le_maxPos_of_isLinearExtension`).
2. **Patil–Taillie intermediate rank attainment**: every integer position
   $k \in [\mathrm{minPos}(x), \mathrm{maxPos}(x)]$ (and every integer rank
   $r \in [\mathrm{minRank}(x), \mathrm{maxRank}(x)]$) is realized by a linear extension of $P$
   (`Order.exists_isLinearExtension_symm_eq`, `Order.exists_isLinearExtension_rank_eq`), proved by
   partitioning $P \setminus \{x\}$ into strict predecessors, incomparable elements, and strict
   successors and splicing a linear extension of the incomparable part around $x$.
3. **Interval orders and prefix-minimum selectors**: decreasing-value strict and weak interval
   relations (`Order.intervalLT`, `Order.intervalLE`), the induced partial order on
   `Order.IntervalOrdered`, interval linear extensions (`Order.IsIntervalLinearExt`) and their
   equivalence with poset linear extensions (`Order.isIntervalLinearExt_iff_isLinearExtension`),
   the cumulative prefix-minimum selector (`Order.prefixMin`, `Order.intervalSelector`) with its
   iterative recurrence (`Order.prefixMin_zero`, `Order.prefixMin_succ`), the characterization of
   interval linear extensions via antitone interval selectors
   (`Order.isIntervalLinearExt_iff_exists_antitone_selector`), and concrete witnesses on
   `Fin 3` and `Fin 4`.

## Main definitions

- `Order.minPos`, `Order.maxPos`, `Order.minRank`, `Order.maxRank`: minimum and maximum zero-based
  positions and one-based ranks of an element in a finite poset.
- `Order.intervalLT`, `Order.intervalLE`, `Order.IntervalOrdered`, `Order.intervalOrderedEquiv`,
  `Order.instPartialOrderIntervalOrdered`: decreasing-value interval order on real intervals.
- `Order.IsIntervalLinearExt`: interval linear extension predicate for bijections
  `Fin (Fintype.card ι) ≃ ι`.
- `Order.prefixMin`, `Order.intervalSelector`: cumulative prefix-minimum sequence and canonical
  antitone interval selector.
- `Order.fin3Lo`, `Order.fin3Hi`, `Order.fin4Lo`, `Order.fin4Hi`: endpoint families for concrete
  `Fin 3` and `Fin 4` interval-order witnesses.

## Main results

- `Order.minRank_eq_minPos_add_one`, `Order.maxRank_eq_maxPos_add_one`: offset relations between
  one-based ranks and zero-based positions.
- `Order.minPos_le_symm_of_isLinearExtension`, `Order.symm_le_maxPos_of_isLinearExtension`,
  `Order.minRank_le_rank_of_isLinearExtension`, `Order.rank_le_maxRank_of_isLinearExtension`,
  `Order.minPos_le_maxPos`, `Order.minRank_le_maxRank`: validity, nonemptiness, and cardinality
  bounds for poset rank intervals.
- `Order.exists_isLinearExtension_symm_eq`, `Order.exists_isLinearExtension_rank_eq`: Patil–Taillie
  intermediate rank attainment theorems for finite posets.
- `Order.isIntervalLinearExt_iff_isLinearExtension`,
  `Order.rank_mem_interval_of_isIntervalLinearExt`: equivalence between interval linear extensions
  and linear extensions of `Order.IntervalOrdered`, yielding poset rank-interval containment.
- `Order.prefixMin_antitone`, `Order.prefixMin_le_hi`, `Order.le_prefixMin_of_isIntervalLinearExt`,
  `Order.prefixMin_zero`, `Order.prefixMin_succ`: monotonicity, endpoint bounds, and iterative
  recurrence for `Order.prefixMin`.
- `Order.isIntervalLinearExt_iff_exists_antitone_selector`: characterization of interval linear
  extensions via antitone real selectors.
- `Order.fin3_swap01_isIntervalLinearExt`, `Order.fin3_not_isIntervalLinearExt_swap02`,
  `Order.fin4_refl_isIntervalLinearExt`, `Order.fin4_box_rank_not_isIntervalLinearExt`: positive
  and negative witnesses separating interval linear extensions from box rank bounds.

## References

- G. P. Patil and C. Taillie, *Multiple indicators, partially ordered sets, and linear
  extensions: Multi-criterion ranking and prioritization*, Environmental and Ecological Statistics
  **11** (2004), 199–228, `doi:10.1023/b:eest.0000027209.93218.d9`.
- Peter C. Fishburn, *Interval Orders and Interval Graphs: A Study of Partially Ordered Sets*,
  Wiley, 1985, ISBN `978-0-471-81284-5`, `Zbl 0551.06001`.
- William T. Trotter, *Combinatorics and Partially Ordered Sets: Dimension Theory*, Johns Hopkins
  University Press, 2001, `doi:10.56021/9780801844256`.
* Yonatan Carlos Carranza Alarcón, Vu-Linh Nguyen, *Skeptical inferences in multi-label ranking
  with sets of probabilities*, arXiv:2210.08576 (2022) (source licensed under CC BY 4.0).

## Tags

poset, linear extension, rank interval, interval order, prefix minimum, antitone selector
-/

public section

namespace Order

/-! ### 1. Poset Rank Intervals and Intermediate Rank Attainment -/

section PosetRankInterval

variable {P : Type*} [PartialOrder P] [Fintype P]

/-- Minimum zero-based position of $x \in P$ across all linear extensions of a finite poset $P$,
defined as the number of elements strictly below $x$. -/
@[expose] noncomputable def minPos (x : P) : ℕ :=
  let _ : DecidablePred (· < x) := Classical.decPred _
  (Finset.univ.filter (· < x)).card

/-- Maximum zero-based position of $x \in P$ across all linear extensions of a finite poset $P$,
defined as $|P| - 1 - |\{y \in P \mid x < y\}|$. -/
@[expose] noncomputable def maxPos (x : P) : ℕ :=
  let _ : DecidablePred (x < ·) := Classical.decPred _
  Fintype.card P - 1 - (Finset.univ.filter (x < ·)).card

/-- Minimum one-based rank of $x \in P$ across all linear extensions of a finite poset $P$,
defined as $|\{y \in P \mid y \le x\}|$. -/
@[expose] noncomputable def minRank (x : P) : ℕ :=
  let _ : DecidablePred (· ≤ x) := Classical.decPred _
  (Finset.univ.filter (· ≤ x)).card

/-- Maximum one-based rank of $x \in P$ across all linear extensions of a finite poset $P$,
defined as $|P| + 1 - |\{y \in P \mid x \le y\}|$. -/
@[expose] noncomputable def maxRank (x : P) : ℕ :=
  let _ : DecidablePred (x ≤ ·) := Classical.decPred _
  Fintype.card P + 1 - (Finset.univ.filter (x ≤ ·)).card

/-- Unfolding identity for `Order.minPos` with respect to any decidable predicate for `· < x`. -/
lemma minPos_def (x : P) [DecidablePred (· < x)] :
    minPos x = (Finset.univ.filter (· < x)).card := by
  dsimp only [minPos]
  congr!

/-- Unfolding identity for `Order.maxPos` with respect to any decidable predicate for `x < ·`. -/
lemma maxPos_def (x : P) [DecidablePred (x < ·)] :
    maxPos x = Fintype.card P - 1 - (Finset.univ.filter (x < ·)).card := by
  dsimp only [maxPos]
  congr!

/-- Unfolding identity for `Order.minRank` with respect to any decidable predicate for `· ≤ x`. -/
lemma minRank_def (x : P) [DecidablePred (· ≤ x)] :
    minRank x = (Finset.univ.filter (· ≤ x)).card := by
  dsimp only [minRank]
  congr!

/-- Unfolding identity for `Order.maxRank` with respect to any decidable predicate for `x ≤ ·`. -/
lemma maxRank_def (x : P) [DecidablePred (x ≤ ·)] :
    maxRank x = Fintype.card P + 1 - (Finset.univ.filter (x ≤ ·)).card := by
  dsimp only [maxRank]
  congr!

/-- One-based minimum rank equals zero-based minimum position plus one. -/
@[simp, grind =]
theorem minRank_eq_minPos_add_one (x : P) : minRank x = minPos x + 1 := by
  classical
  rw [minRank_def, minPos_def]
  have hsub : Finset.univ.filter (· ≤ x) = insert x (Finset.univ.filter (· < x)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_lt_or_eq.trans or_comm
  have hnot : x ∉ Finset.univ.filter (· < x) := by simp
  rw [hsub, Finset.card_insert_of_notMem hnot]

/-- One-based maximum rank equals zero-based maximum position plus one. -/
@[simp, grind =]
theorem maxRank_eq_maxPos_add_one (x : P) : maxRank x = maxPos x + 1 := by
  classical
  rw [maxRank_def x, maxPos_def x]
  set s := Finset.univ.filter (x ≤ ·)
  set t := Finset.univ.filter (x < ·)
  have hsub : s = insert x t := by
    ext y
    simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact (@le_iff_eq_or_lt P _ x y).trans (or_congr_left eq_comm)
  have hnot : x ∉ t := by
    intro hx
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact lt_irrefl x hx
  have hcard_le : (insert x t).card ≤ Fintype.card P := by
    simpa only [Finset.card_univ] using Finset.card_le_univ (insert x t)
  rw [Finset.card_insert_of_notMem hnot] at hcard_le
  rw [hsub, Finset.card_insert_of_notMem hnot]
  omega

/-- Every linear extension $e : \mathrm{Fin}\,|P| \simeq P$ places $x$ at index at least
`Order.minPos x`. -/
theorem minPos_le_symm_of_isLinearExtension {e : Fin (Fintype.card P) ≃ P}
    (he : e.IsLinearExtension) (x : P) :
    minPos x ≤ (e.symm x : ℕ) := by
  classical
  rw [minPos_def]
  have hinj : Set.InjOn e.symm (Finset.univ.filter (· < x) : Set P) :=
    e.symm.injective.injOn
  have hmap : Set.MapsTo e.symm (Finset.univ.filter (· < x) : Set P)
      (Finset.Iio (e.symm x) : Set (Fin (Fintype.card P))) := by
    intro y hy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy
    simp only [Finset.coe_Iio, Set.mem_Iio]
    exact he.symm_lt_of_lt hy
  simpa only [Fin.card_Iio] using Finset.card_le_card_of_injOn e.symm hmap hinj

/-- Every linear extension $e : \mathrm{Fin}\,|P| \simeq P$ places $x$ at index at most
`Order.maxPos x`. -/
theorem symm_le_maxPos_of_isLinearExtension {e : Fin (Fintype.card P) ≃ P}
    (he : e.IsLinearExtension) (x : P) :
    (e.symm x : ℕ) ≤ maxPos x := by
  classical
  rw [maxPos_def]
  have hinj : Set.InjOn e.symm (Finset.univ.filter (x < ·) : Set P) :=
    e.symm.injective.injOn
  have hmap : Set.MapsTo e.symm (Finset.univ.filter (x < ·) : Set P)
      (Finset.Ioi (e.symm x) : Set (Fin (Fintype.card P))) := by
    intro y hy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy
    simp only [Finset.coe_Ioi, Set.mem_Ioi]
    exact he.symm_lt_of_lt hy
  have hcard : (Finset.univ.filter (x < ·)).card ≤ (Finset.Ioi (e.symm x)).card :=
    Finset.card_le_card_of_injOn e.symm hmap hinj
  rw [Fin.card_Ioi] at hcard
  have hlt : (e.symm x : ℕ) < Fintype.card P := (e.symm x).isLt
  omega

/-- Every linear extension $e : \mathrm{Fin}\,|P| \simeq P$ assigns $x$ a one-based rank at least
`Order.minRank x`. -/
theorem minRank_le_rank_of_isLinearExtension {e : Fin (Fintype.card P) ≃ P}
    (he : e.IsLinearExtension) (x : P) :
    minRank x ≤ (e.symm x : ℕ) + 1 := by
  rw [minRank_eq_minPos_add_one]
  exact Nat.add_le_add_right (minPos_le_symm_of_isLinearExtension he x) 1

/-- Every linear extension $e : \mathrm{Fin}\,|P| \simeq P$ assigns $x$ a one-based rank at most
`Order.maxRank x`. -/
theorem rank_le_maxRank_of_isLinearExtension {e : Fin (Fintype.card P) ≃ P}
    (he : e.IsLinearExtension) (x : P) :
    (e.symm x : ℕ) + 1 ≤ maxRank x := by
  rw [maxRank_eq_maxPos_add_one]
  exact Nat.add_le_add_right (symm_le_maxPos_of_isLinearExtension he x) 1

/-- For every element $x$ of a finite poset $P$, `Order.minPos x ≤ Order.maxPos x`. -/
theorem minPos_le_maxPos (x : P) : minPos x ≤ maxPos x := by
  obtain ⟨e, he⟩ := Equiv.exists_isLinearExtension P
  exact (minPos_le_symm_of_isLinearExtension he x).trans
    (symm_le_maxPos_of_isLinearExtension he x)

/-- For every element $x$ of a finite poset $P$, `Order.minRank x ≤ Order.maxRank x`. -/
theorem minRank_le_maxRank (x : P) : minRank x ≤ maxRank x := by
  rw [minRank_eq_minPos_add_one, maxRank_eq_maxPos_add_one]
  exact Nat.add_le_add_right (minPos_le_maxPos x) 1

/-- For every element $x$ of a finite poset $P$, `Order.maxPos x < Fintype.card P`. -/
theorem maxPos_lt_card (x : P) : maxPos x < Fintype.card P := by
  classical
  rw [maxPos_def]
  have hpos : 0 < Fintype.card P := Fintype.card_pos_iff.mpr ⟨x⟩
  omega

/-- For every element $x$ of a finite poset $P$, `Order.minPos x < Fintype.card P`. -/
theorem minPos_lt_card (x : P) : minPos x < Fintype.card P :=
  (minPos_le_maxPos x).trans_lt (maxPos_lt_card x)

/-- For every element $x$ of a finite poset $P$, `1 ≤ Order.minRank x`. -/
theorem one_le_minRank (x : P) : 1 ≤ minRank x := by
  rw [minRank_eq_minPos_add_one]
  omega

/-- For every element $x$ of a finite poset $P$, `Order.maxRank x ≤ Fintype.card P`. -/
theorem maxRank_le_card (x : P) : maxRank x ≤ Fintype.card P := by
  rw [maxRank_eq_maxPos_add_one]
  exact maxPos_lt_card x

omit [Fintype P] in
private lemma pairwise_not_ge_subtype {p : P → Prop} {n : ℕ}
    (f : Fin n ≃ {y : P // p y}) (hf : f.IsLinearExtension) :
    ((List.finRange n).map (fun i ↦ (f i).val)).Pairwise (fun a b : P ↦ ¬(b ≤ a)) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij hle
  simp only [List.length_map, List.length_finRange] at hi hj
  simp only [List.getElem_map, List.getElem_finRange] at hle
  have hle_sub : f ⟨j, hj⟩ ≤ f ⟨i, hi⟩ := Subtype.coe_le_coe.mp hle
  have hji : (⟨j, hj⟩ : Fin n) ≤ ⟨i, hi⟩ := hf hle_sub
  exact Nat.not_lt_of_ge (Fin.le_def.mp hji) hij

omit [PartialOrder P] [Fintype P] in
private lemma mem_subtype_list_prop {p : P → Prop} {n : ℕ}
    (f : Fin n ≃ {y : P // p y}) {a : P}
    (ha : a ∈ (List.finRange n).map (fun i ↦ (f i).val)) : p a := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
  exact (f i).property

omit [Fintype P] in
private lemma pairwise_spliced_blocks {x : P}
    {LD LM₁ LM₂ LU : List P}
    (hPW_LD : LD.Pairwise (fun a b : P ↦ ¬(b ≤ a)))
    (hPW_LM : (LM₁ ++ LM₂).Pairwise (fun a b : P ↦ ¬(b ≤ a)))
    (hPW_LU : LU.Pairwise (fun a b : P ↦ ¬(b ≤ a)))
    (hLD_mem : ∀ a ∈ LD, a < x)
    (hLM₁_mem : ∀ a ∈ LM₁, a ≠ x ∧ ¬(a < x) ∧ ¬(x < a))
    (hLM₂_mem : ∀ a ∈ LM₂, a ≠ x ∧ ¬(a < x) ∧ ¬(x < a))
    (hLU_mem : ∀ a ∈ LU, x < a) :
    (LD ++ LM₁ ++ [x] ++ LM₂ ++ LU).Pairwise (fun a b : P ↦ ¬(b ≤ a)) := by
  obtain ⟨hPW_LM₁, hPW_LM₂, hPW_LM₁₂⟩ := List.pairwise_append.mp hPW_LM
  refine List.pairwise_append.mpr ⟨?_, hPW_LU, fun a ha b hb hba ↦ ?_⟩
  · refine List.pairwise_append.mpr ⟨?_, hPW_LM₂, fun a ha b hb hba ↦ ?_⟩
    · refine List.pairwise_append.mpr ⟨?_, List.pairwise_singleton _ _, fun a ha b hb hba ↦ ?_⟩
      · refine List.pairwise_append.mpr ⟨hPW_LD, hPW_LM₁, fun a ha b hb hba ↦ ?_⟩
        exact (hLM₁_mem b hb).2.1 (lt_of_le_of_lt hba (hLD_mem a ha))
      · rw [List.mem_singleton] at hb
        subst hb
        rcases List.mem_append.mp ha with ha | ha
        · exact (hLD_mem a ha).not_ge hba
        · obtain ⟨hne, _, hxa⟩ := hLM₁_mem a ha
          exact hxa (lt_of_le_of_ne hba hne.symm)
    · have hbM := hLM₂_mem b hb
      rcases List.mem_append.mp ha with ha | ha
      · rcases List.mem_append.mp ha with ha | ha
        · exact hbM.2.1 (lt_of_le_of_lt hba (hLD_mem a ha))
        · exact hPW_LM₁₂ a ha b hb hba
      · rw [List.mem_singleton] at ha
        subst ha
        exact hbM.2.1 (lt_of_le_of_ne hba hbM.1)
  · have hxb : x < b := hLU_mem b hb
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · rcases List.mem_append.mp ha with ha | ha
        · exact ((hLD_mem a ha).trans (hxb.trans_le hba)).false
        · exact (hLM₁_mem a ha).2.2 (lt_of_lt_of_le hxb hba)
      · rw [List.mem_singleton] at ha
        subst ha
        exact hxb.not_ge hba
    · exact (hLM₂_mem a ha).2.2 (lt_of_lt_of_le hxb hba)

omit [Fintype P] in
private def posetSplitEquiv [DecidableEq P] [DecidableRel ((· < ·) : P → P → Prop)] (x : P) :
    P ≃ ({y : P // y < x} ⊕ Unit) ⊕
      ({y : P // y ≠ x ∧ ¬(y < x) ∧ ¬(x < y)} ⊕ {y : P // x < y}) where
  toFun y :=
    if hyx : y < x then Sum.inl (Sum.inl ⟨y, hyx⟩)
    else if heq : y = x then Sum.inl (Sum.inr ())
    else if hxy : x < y then Sum.inr (Sum.inr ⟨y, hxy⟩)
    else Sum.inr (Sum.inl ⟨y, heq, hyx, hxy⟩)
  invFun
    | Sum.inl (Sum.inl y) => y.val
    | Sum.inl (Sum.inr _) => x
    | Sum.inr (Sum.inl y) => y.val
    | Sum.inr (Sum.inr y) => y.val
  left_inv y := by
    by_cases hyx : y < x
    · simp [hyx]
    · by_cases heq : y = x
      · simp [heq]
      · by_cases hxy : x < y <;> simp [hyx, heq, hxy]
  right_inv s := by
    rcases s with (⟨y, hyx⟩ | _) | (⟨y, hne, hyx, hxy⟩ | ⟨y, hxy⟩)
    · simp [hyx]
    · simp
    · simp [hyx, hne, hxy]
    · simp [hxy, hxy.not_gt, hxy.ne']

omit [Fintype P] in
private lemma isLinearExtension_of_pairwise_list {n : ℕ} {L : List P}
    (hPW : L.Pairwise (fun a b : P ↦ ¬(b ≤ a)))
    (hlen : L.length = n) (hmem : ∀ y : P, y ∈ L) :
    ∃ e : Fin n ≃ P, e.IsLinearExtension ∧
      ∀ (i : Fin n), e i = L[i.val]'(i.isLt.trans_eq hlen.symm) := by
  have hNodup : L.Nodup := hPW.imp fun h hab ↦ by
    subst hab
    exact h le_rfl
  let getL : Fin n → P := fun i ↦ L[i.val]'(i.isLt.trans_eq hlen.symm)
  have hbij : Function.Bijective getL := by
    refine ⟨fun i j hij ↦ Fin.ext (hNodup.getElem_inj_iff.mp hij), fun y ↦ ?_⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (hmem y)
    exact ⟨⟨idx, hidx.trans_eq hlen⟩, rfl⟩
  let e : Fin n ≃ P := Equiv.ofBijective getL hbij
  refine ⟨e, fun i j hij ↦ ?_, fun i ↦ rfl⟩
  by_contra! hlt
  exact (List.pairwise_iff_getElem.mp hPW) j.val i.val
    (j.isLt.trans_eq hlen.symm) (i.isLt.trans_eq hlen.symm) hlt hij

/-- **Patil–Taillie Intermediate Rank Attainment Theorem** (zero-based position form): for any
element $x$ of a finite poset $P$ and any $k \in \mathbb{N}$ with
$\mathrm{minPos}(x) \le k \le \mathrm{maxPos}(x)$, there exists a linear extension
$e : \mathrm{Fin}\,|P| \simeq P$ satisfying $e^{-1}(x) = k$. -/
theorem exists_isLinearExtension_symm_eq (x : P) (k : ℕ)
    (hlo : minPos x ≤ k) (hhi : k ≤ maxPos x) :
    ∃ e : Fin (Fintype.card P) ≃ P, e.IsLinearExtension ∧ (e.symm x : ℕ) = k := by
  classical
  -- Step 1: Partition P into D = {y < x}, {x}, incomparable M, and U = {x < y}.
  let D := {y : P // y < x}
  let U := {y : P // x < y}
  let M := {y : P // y ≠ x ∧ ¬(y < x) ∧ ¬(x < y)}
  obtain ⟨eD, heD⟩ := Equiv.exists_isLinearExtension D
  obtain ⟨eM, heM⟩ := Equiv.exists_isLinearExtension M
  obtain ⟨eU, heU⟩ := Equiv.exists_isLinearExtension U
  have hcardD : Fintype.card D = minPos x := by
    rw [minPos_def, Fintype.card_subtype]
  have hcardU : Fintype.card U = (Finset.univ.filter (x < ·)).card := by
    rw [Fintype.card_subtype]
  have hcardP : Fintype.card P = Fintype.card D + 1 + Fintype.card M + Fintype.card U := by
    have hc := Fintype.card_congr (posetSplitEquiv x)
    simp only [Fintype.card_sum, Fintype.card_unit] at hc
    dsimp only [D, M, U] at *
    omega
  -- Step 2: Split the incomparable list LM at t = k - minPos x and splice x between LM₁ and LM₂.
  let t : ℕ := k - minPos x
  have hk_eq : minPos x + t = k := Nat.add_sub_cancel' hlo
  have ht_le : t ≤ Fintype.card M := by
    rw [maxPos_def] at hhi
    omega
  have hk_lt : k < Fintype.card P := by
    rw [maxPos_def] at hhi
    omega
  let LD : List P := (List.finRange (Fintype.card D)).map (fun i ↦ (eD i).val)
  let LM : List P := (List.finRange (Fintype.card M)).map (fun i ↦ (eM i).val)
  let LU : List P := (List.finRange (Fintype.card U)).map (fun i ↦ (eU i).val)
  let LM₁ : List P := LM.take t
  let LM₂ : List P := LM.drop t
  let L : List P := LD ++ LM₁ ++ [x] ++ LM₂ ++ LU
  have hLM_split : LM₁ ++ LM₂ = LM := List.take_append_drop t LM
  -- Step 3: Verify blockwise order-respecting condition, exact length |P|, and exhaustiveness.
  have hPW_L : L.Pairwise (fun a b : P ↦ ¬(b ≤ a)) :=
    pairwise_spliced_blocks
      (pairwise_not_ge_subtype eD heD)
      (hLM_split ▸ pairwise_not_ge_subtype eM heM)
      (pairwise_not_ge_subtype eU heU)
      (fun _ ha ↦ mem_subtype_list_prop eD ha)
      (fun _ ha ↦ mem_subtype_list_prop eM (List.mem_of_mem_take ha))
      (fun _ ha ↦ mem_subtype_list_prop eM (List.mem_of_mem_drop ha))
      (fun _ ha ↦ mem_subtype_list_prop eU ha)
  have hlen : L.length = Fintype.card P := by
    have hLM_len : LM.length = Fintype.card M := by simp [LM]
    have h1 : LM₁.length = t := List.length_take_of_le (hLM_len ▸ ht_le)
    have h2 : LM₂.length = Fintype.card M - t := by simp [LM₂, hLM_len]
    simp only [L, List.length_append, List.length_singleton, LD, LU, List.length_map,
      List.length_finRange, h1, h2]
    omega
  have hmem : ∀ y : P, y ∈ L := by
    intro y
    dsimp only [L]
    by_cases hyx : y < x
    · refine List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ ?_)))
      exact List.mem_map.mpr ⟨eD.symm ⟨y, hyx⟩, List.mem_finRange _, by simp⟩
    · by_cases heq : y = x
      · subst heq
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp)))
      · by_cases hxy : x < y
        · refine List.mem_append_right _ ?_
          exact List.mem_map.mpr ⟨eU.symm ⟨y, hxy⟩, List.mem_finRange _, by simp⟩
        · have hyM : y ∈ LM :=
            List.mem_map.mpr ⟨eM.symm ⟨y, heq, hyx, hxy⟩, List.mem_finRange _, by simp⟩
          rw [← hLM_split] at hyM
          rcases List.mem_append.mp hyM with hy1 | hy2
          · exact List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_left _ (List.mem_append_right _ hy1)))
          · exact List.mem_append_left _ (List.mem_append_right _ hy2)
  -- Step 4: Turn L into an equivalence Fin |P| ≃ P and locate x at index k = |LD ++ LM₁|.
  obtain ⟨e, he, he_get⟩ := isLinearExtension_of_pairwise_list hPW_L hlen hmem
  refine ⟨e, he, ?_⟩
  have hpref_len : (LD ++ LM₁).length = k := by
    have hLM_len : LM.length = Fintype.card M := by simp [LM]
    have h1 : LM₁.length = t := List.length_take_of_le (hLM_len ▸ ht_le)
    simp only [List.length_append, LD, List.length_map, List.length_finRange, h1, hcardD, hk_eq]
  have hL_eq : L = (LD ++ LM₁) ++ ([x] ++ LM₂ ++ LU) := by
    simp only [L, List.append_assoc]
  have hek : e ⟨k, hk_lt⟩ = x := by
    rw [he_get]
    simp only [hL_eq]
    rw [List.getElem_append_right (by omega)]
    simp [hpref_len]
  exact congr_arg Fin.val (e.symm_apply_eq.mpr hek.symm)

/-- **Patil–Taillie Intermediate Rank Attainment Theorem** (one-based rank form): for any
element $x$ of a finite poset $P$ and any $r \in \mathbb{N}$ with
$\mathrm{minRank}(x) \le r \le \mathrm{maxRank}(x)$, there exists a linear extension
$e : \mathrm{Fin}\,|P| \simeq P$ satisfying $e^{-1}(x) + 1 = r$. -/
theorem exists_isLinearExtension_rank_eq (x : P) (r : ℕ)
    (hlo : minRank x ≤ r) (hhi : r ≤ maxRank x) :
    ∃ e : Fin (Fintype.card P) ≃ P, e.IsLinearExtension ∧ (e.symm x : ℕ) + 1 = r := by
  rw [minRank_eq_minPos_add_one] at hlo
  rw [maxRank_eq_maxPos_add_one] at hhi
  obtain ⟨e, he, hsymm⟩ := exists_isLinearExtension_symm_eq x (r - 1) (by omega) (by omega)
  exact ⟨e, he, by omega⟩

end PosetRankInterval

/-! ### 2. Interval-Order Posets and Prefix-Minimum Selectors -/

section IntervalOrder

variable {ι : Type*}

/-- Decreasing-value strict interval relation on an index type $\iota$ equipped with lower and
upper endpoint maps $\mathrm{lo}, \mathrm{hi} : \iota \to \mathbb{R}$: index $i$ strictly precedes
$j$ when every value in $[\mathrm{lo}(i), \mathrm{hi}(i)]$ lies strictly above every value in
$[\mathrm{lo}(j), \mathrm{hi}(j)]$, i.e., $\mathrm{hi}(j) < \mathrm{lo}(i)$. -/
@[expose] def intervalLT (lo hi : ι → ℝ) (i j : ι) : Prop :=
  hi j < lo i

/-- Decreasing-value weak interval relation on $\iota$: $i \le j$ if and only if $i = j$ or
$\mathrm{hi}(j) < \mathrm{lo}(i)$. -/
@[expose] def intervalLE (lo hi : ι → ℝ) (i j : ι) : Prop :=
  i = j ∨ hi j < lo i

/-- Unfolding equality for `Order.intervalLT`. -/
lemma intervalLT_def (lo hi : ι → ℝ) (i j : ι) :
    intervalLT lo hi i j = (hi j < lo i) :=
  rfl

/-- Unfolding equality for `Order.intervalLE`. -/
lemma intervalLE_def (lo hi : ι → ℝ) (i j : ι) :
    intervalLE lo hi i j = (i = j ∨ hi j < lo i) :=
  rfl

/-- Logical characterization of `Order.intervalLT`. -/
@[simp, grind =]
lemma intervalLT_iff (lo hi : ι → ℝ) (i j : ι) :
    intervalLT lo hi i j ↔ hi j < lo i :=
  Iff.rfl

/-- Logical characterization of `Order.intervalLE`. -/
@[simp, grind =]
lemma intervalLE_iff (lo hi : ι → ℝ) (i j : ι) :
    intervalLE lo hi i j ↔ i = j ∨ hi j < lo i :=
  Iff.rfl

/-- When $\mathrm{lo}(i) \le \mathrm{hi}(i)$ for all $i$, `Order.intervalLT` is irreflexive. -/
theorem intervalLT_irrefl {lo hi : ι → ℝ} (hle : ∀ i, lo i ≤ hi i) (i : ι) :
    ¬ intervalLT lo hi i i :=
  not_lt_of_ge (hle i)

/-- When $\mathrm{lo}(i) \le \mathrm{hi}(i)$ for all $i$, `Order.intervalLT` is transitive. -/
theorem intervalLT_trans {lo hi : ι → ℝ} (hle : ∀ i, lo i ≤ hi i) {i j k : ι}
    (hij : intervalLT lo hi i j) (hjk : intervalLT lo hi j k) :
    intervalLT lo hi i k :=
  (hjk.trans_le (hle j)).trans hij

/-- `Order.intervalLE` is reflexive on any index type. -/
theorem intervalLE_refl (lo hi : ι → ℝ) (i : ι) : intervalLE lo hi i i :=
  Or.inl rfl

/-- When $\mathrm{lo}(i) \le \mathrm{hi}(i)$ for all $i$, `Order.intervalLE` is transitive. -/
theorem intervalLE_trans {lo hi : ι → ℝ} (hle : ∀ i, lo i ≤ hi i) {i j k : ι}
    (hij : intervalLE lo hi i j) (hjk : intervalLE lo hi j k) :
    intervalLE lo hi i k := by
  rcases hij with rfl | hij
  · exact hjk
  · rcases hjk with rfl | hjk
    · exact Or.inr hij
    · exact Or.inr (intervalLT_trans hle hij hjk)

/-- When $\mathrm{lo}(i) \le \mathrm{hi}(i)$ for all $i$, `Order.intervalLE` is antisymmetric. -/
theorem intervalLE_antisymm {lo hi : ι → ℝ} (hle : ∀ i, lo i ≤ hi i) {i j : ι}
    (hij : intervalLE lo hi i j) (hji : intervalLE lo hi j i) :
    i = j := by
  rcases hij with rfl | hij
  · rfl
  · rcases hji with rfl | hji
    · rfl
    · exact ((intervalLT_irrefl hle i) (intervalLT_trans hle hij hji)).elim

/-- Wrapper carrier equipping an index type $\iota$ with the decreasing-value interval order
induced by closed intervals $[\mathrm{lo}(i), \mathrm{hi}(i)] \subseteq \mathbb{R}$. -/
@[ext]
structure IntervalOrdered {ι : Type*} (lo hi : ι → ℝ) where
  /-- Underlying index in $\iota$. -/
  val : ι

/-- Canonical bijection between `Order.IntervalOrdered lo hi` and $\iota$. -/
@[expose] def intervalOrderedEquiv (lo hi : ι → ℝ) : IntervalOrdered lo hi ≃ ι where
  toFun := IntervalOrdered.val
  invFun := IntervalOrdered.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `Order.intervalOrderedEquiv` on `⟨i⟩`. -/
@[simp, grind =]
lemma intervalOrderedEquiv_apply (lo hi : ι → ℝ) (x : IntervalOrdered lo hi) :
    intervalOrderedEquiv lo hi x = x.val :=
  rfl

/-- Evaluation of `(Order.intervalOrderedEquiv lo hi).symm` on $i \in \iota$. -/
@[simp, grind =]
lemma intervalOrderedEquiv_symm_apply (lo hi : ι → ℝ) (i : ι) :
    (intervalOrderedEquiv lo hi).symm i = ⟨i⟩ :=
  rfl

/-- Partial order structure on `Order.IntervalOrdered lo hi` given by `Order.intervalLE` whenever
$\mathrm{lo}(i) \le \mathrm{hi}(i)$ for all $i \in \iota$. -/
@[expose, instance_reducible]
def instPartialOrderIntervalOrdered {lo hi : ι → ℝ} (hle : ∀ i, lo i ≤ hi i) :
    PartialOrder (IntervalOrdered lo hi) where
  le x y := intervalLE lo hi x.val y.val
  lt x y := intervalLT lo hi x.val y.val
  le_refl x := intervalLE_refl lo hi x.val
  le_trans _ _ _ := intervalLE_trans hle
  le_antisymm _ _ hxy hyx := IntervalOrdered.ext (intervalLE_antisymm hle hxy hyx)
  lt_iff_le_not_ge x y := by
    rw [intervalLT_iff, intervalLE_iff, intervalLE_iff]
    refine ⟨fun h ↦ ⟨Or.inr h, fun hge ↦ ?_⟩, fun ⟨hle', hnot⟩ ↦ ?_⟩
    · rcases hge with heq | hji
      · rw [heq] at h
        exact (hle x.val).not_gt h
      · exact (hle y.val).not_gt (h.trans ((hle x.val).trans_lt hji))
    · rcases hle' with heq | hij
      · exact (hnot (Or.inl heq.symm)).elim
      · exact hij

/-- `Order.IntervalOrdered lo hi` is finite whenever $\iota$ is finite. -/
instance instFintypeIntervalOrdered {lo hi : ι → ℝ} [Fintype ι] :
    Fintype (IntervalOrdered lo hi) :=
  Fintype.ofEquiv ι (intervalOrderedEquiv lo hi).symm

/-- Cardinality of `Order.IntervalOrdered lo hi` equals `Fintype.card ι`. -/
lemma card_intervalOrdered (lo hi : ι → ℝ) [Fintype ι] :
    Fintype.card (IntervalOrdered lo hi) = Fintype.card ι :=
  Fintype.card_congr (intervalOrderedEquiv lo hi)

/-- Order comparison `≤` on `Order.IntervalOrdered lo hi` unfolds to `Order.intervalLE`. -/
@[simp, grind =]
lemma intervalOrdered_le_iff {lo hi : ι → ℝ} (hle : ∀ i, lo i ≤ hi i)
    (x y : IntervalOrdered lo hi) :
    @LE.le (IntervalOrdered lo hi) (instPartialOrderIntervalOrdered hle).toLE x y ↔
      intervalLE lo hi x.val y.val :=
  Iff.rfl

/-- Strict order comparison `<` on `Order.IntervalOrdered lo hi` unfolds to `Order.intervalLT`. -/
@[simp, grind =]
lemma intervalOrdered_lt_iff {lo hi : ι → ℝ} (hle : ∀ i, lo i ≤ hi i)
    (x y : IntervalOrdered lo hi) :
    @LT.lt (IntervalOrdered lo hi) (instPartialOrderIntervalOrdered hle).toLT x y ↔
      intervalLT lo hi x.val y.val :=
  Iff.rfl

/-- A bijection $\sigma : \mathrm{Fin}\,|\iota| \simeq \iota$ is an *interval linear extension* of
$(\mathrm{lo}, \mathrm{hi})$ if whenever $a < b$ in $\mathrm{Fin}\,|\iota|$, we have
$\mathrm{lo}(\sigma(b)) \le \mathrm{hi}(\sigma(a))$ (no strict interval inversion). -/
@[expose] def IsIntervalLinearExt [Fintype ι] (lo hi : ι → ℝ)
    (σ : Fin (Fintype.card ι) ≃ ι) : Prop :=
  ∀ ⦃a b : Fin (Fintype.card ι)⦄, a < b → lo (σ b) ≤ hi (σ a)

/-- Unfolding equality for `Order.IsIntervalLinearExt`. -/
lemma isIntervalLinearExt_def [Fintype ι] (lo hi : ι → ℝ) (σ : Fin (Fintype.card ι) ≃ ι) :
    IsIntervalLinearExt lo hi σ =
      ∀ ⦃a b : Fin (Fintype.card ι)⦄, a < b → lo (σ b) ≤ hi (σ a) :=
  rfl

/-- Logical characterization of `Order.IsIntervalLinearExt`. -/
@[simp, grind =]
lemma isIntervalLinearExt_iff [Fintype ι] (lo hi : ι → ℝ) (σ : Fin (Fintype.card ι) ≃ ι) :
    IsIntervalLinearExt lo hi σ ↔
      ∀ ⦃a b : Fin (Fintype.card ι)⦄, a < b → lo (σ b) ≤ hi (σ a) :=
  Iff.rfl

/-- A bijection $\sigma : \mathrm{Fin}\,|\iota| \simeq \iota$ is an interval linear extension if
and only if its composition with `(Order.intervalOrderedEquiv lo hi).symm` is a poset linear
extension of `Order.IntervalOrdered lo hi`. -/
theorem isIntervalLinearExt_iff_isLinearExtension [Fintype ι] {lo hi : ι → ℝ}
    (hle : ∀ i, lo i ≤ hi i) (σ : Fin (Fintype.card ι) ≃ ι) :
    IsIntervalLinearExt lo hi σ ↔
      let _ := instPartialOrderIntervalOrdered hle
      (σ.trans (intervalOrderedEquiv lo hi).symm).IsLinearExtension := by
  let _ := instPartialOrderIntervalOrdered hle
  rw [isIntervalLinearExt_iff, Equiv.isLinearExtension_iff]
  refine ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ ?_⟩
  · change intervalLE lo hi (σ a) (σ b) at hab
    rw [intervalLE_iff] at hab
    rcases hab with heq | hlt
    · exact (σ.injective heq).le
    · by_contra! hba
      exact hlt.not_ge (h hba)
  · by_contra! hlt
    have hle_ab :
        (σ.trans (intervalOrderedEquiv lo hi).symm) b ≤
          (σ.trans (intervalOrderedEquiv lo hi).symm) a := by
      change intervalLE lo hi (σ b) (σ a)
      exact Or.inr hlt
    exact hab.not_ge (h hle_ab)

/-- Every interval linear extension $\sigma$ places each $i \in \iota$ inside the poset rank
interval $[\mathrm{minRank}(i), \mathrm{maxRank}(i)]$ of `Order.IntervalOrdered lo hi`. -/
theorem rank_mem_interval_of_isIntervalLinearExt [Fintype ι] {lo hi : ι → ℝ}
    (hle : ∀ i, lo i ≤ hi i) {σ : Fin (Fintype.card ι) ≃ ι}
    (hσ : IsIntervalLinearExt lo hi σ) (i : ι) :
    let _ := instPartialOrderIntervalOrdered hle
    minRank (⟨i⟩ : IntervalOrdered lo hi) ≤ (σ.symm i : ℕ) + 1 ∧
      (σ.symm i : ℕ) + 1 ≤ maxRank (⟨i⟩ : IntervalOrdered lo hi) := by
  let _ := instPartialOrderIntervalOrdered hle
  let e : Fin (Fintype.card (IntervalOrdered lo hi)) ≃ IntervalOrdered lo hi :=
    (finCongr (card_intervalOrdered lo hi)).trans (σ.trans (intervalOrderedEquiv lo hi).symm)
  have he : e.IsLinearExtension := by
    rw [Equiv.isLinearExtension_iff]
    intro a b hab
    have hbase :
        (σ.trans (intervalOrderedEquiv lo hi).symm)
            (finCongr (card_intervalOrdered lo hi) a) ≤
          (σ.trans (intervalOrderedEquiv lo hi).symm)
            (finCongr (card_intervalOrdered lo hi) b) := hab
    have hlin := (isIntervalLinearExt_iff_isLinearExtension hle σ).mp hσ hbase
    exact Fin.le_def.mpr hlin
  have hsymm : (e.symm ⟨i⟩ : ℕ) = (σ.symm i : ℕ) := rfl
  rw [← hsymm]
  exact ⟨minRank_le_rank_of_isLinearExtension he ⟨i⟩,
    rank_le_maxRank_of_isLinearExtension he ⟨i⟩⟩

/-- Cumulative prefix minimum of upper endpoints $\mathrm{hi} \circ \sigma$ over indices
$b \le a$ in $\mathrm{Fin}\, m$. -/
@[expose] noncomputable def prefixMin {m : ℕ} (hi : ι → ℝ) (σ : Fin m ≃ ι) (a : Fin m) : ℝ :=
  (Finset.univ.filter (· ≤ a)).inf' ⟨a, by simp⟩ (fun b ↦ hi (σ b))

/-- Canonical selector $p_\sigma : \iota \to \mathbb{R}$ associated with an ordering
$\sigma : \mathrm{Fin}\,|\iota| \simeq \iota$, defined by
$p_\sigma(i) = \mathrm{prefixMin}\,\mathrm{hi}\,\sigma\,(\sigma^{-1}(i))$. -/
@[expose] noncomputable def intervalSelector [Fintype ι] (hi : ι → ℝ)
    (σ : Fin (Fintype.card ι) ≃ ι) (i : ι) : ℝ :=
  prefixMin hi σ (σ.symm i)

/-- Unfolding equality for `Order.prefixMin`. -/
lemma prefixMin_def {m : ℕ} (hi : ι → ℝ) (σ : Fin m ≃ ι) (a : Fin m) :
    prefixMin hi σ a = (Finset.univ.filter (· ≤ a)).inf' ⟨a, by simp⟩ (fun b ↦ hi (σ b)) :=
  rfl

/-- Unfolding equality for `Order.intervalSelector`. -/
lemma intervalSelector_def [Fintype ι] (hi : ι → ℝ) (σ : Fin (Fintype.card ι) ≃ ι) (i : ι) :
    intervalSelector hi σ i = prefixMin hi σ (σ.symm i) :=
  rfl

/-- Evaluation of `Order.intervalSelector` at $\sigma(a)$. -/
@[simp, grind =]
lemma intervalSelector_apply [Fintype ι] (hi : ι → ℝ) (σ : Fin (Fintype.card ι) ≃ ι)
    (a : Fin (Fintype.card ι)) :
    intervalSelector hi σ (σ a) = prefixMin hi σ a := by
  rw [intervalSelector_def, Equiv.symm_apply_apply]

/-- `Order.prefixMin hi σ` is antitone on $\mathrm{Fin}\, m$: $a \le b$ implies
$\mathrm{prefixMin}\,\mathrm{hi}\,\sigma\, b \le \mathrm{prefixMin}\,\mathrm{hi}\,\sigma\, a$. -/
theorem prefixMin_antitone {m : ℕ} (hi : ι → ℝ) (σ : Fin m ≃ ι) :
    Antitone (prefixMin hi σ) := by
  intro a b hab
  rw [prefixMin_def, prefixMin_def]
  refine Finset.inf'_mono (fun b ↦ hi (σ b)) (fun c hc ↦ ?_) ⟨a, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  exact hc.trans hab

/-- `Order.prefixMin hi σ a` is bounded above by the upper endpoint $\mathrm{hi}(\sigma(a))$. -/
theorem prefixMin_le_hi {m : ℕ} (hi : ι → ℝ) (σ : Fin m ≃ ι) (a : Fin m) :
    prefixMin hi σ a ≤ hi (σ a) := by
  rw [prefixMin_def]
  exact Finset.inf'_le (fun b ↦ hi (σ b)) (by simp)

/-- If $\sigma$ is an interval linear extension of $(\mathrm{lo}, \mathrm{hi})$, then
$\mathrm{lo}(\sigma(a)) \le \mathrm{prefixMin}\,\mathrm{hi}\,\sigma\, a$ for every index $a$. -/
theorem le_prefixMin_of_isIntervalLinearExt [Fintype ι] {lo hi : ι → ℝ}
    (hle : ∀ i, lo i ≤ hi i) {σ : Fin (Fintype.card ι) ≃ ι}
    (hσ : IsIntervalLinearExt lo hi σ) (a : Fin (Fintype.card ι)) :
    lo (σ a) ≤ prefixMin hi σ a := by
  rw [prefixMin_def]
  refine Finset.le_inf' _ _ fun b hb ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
  rcases eq_or_lt_of_le hb with rfl | hlt
  · exact hle (σ b)
  · exact hσ hlt

/-- Base case of the iterative recurrence for `Order.prefixMin`: at $0 \in \mathrm{Fin}\,(m + 1)$,
$\mathrm{prefixMin}\,\mathrm{hi}\,\sigma\, 0 = \mathrm{hi}(\sigma(0))$. -/
@[simp, grind =]
theorem prefixMin_zero {m : ℕ} (hi : ι → ℝ) (σ : Fin (m + 1) ≃ ι) :
    prefixMin hi σ 0 = hi (σ 0) := by
  rw [prefixMin_def]
  have hsub : Finset.univ.filter (· ≤ (0 : Fin (m + 1))) = {0} := by
    ext b
    simp
  simpa only [Finset.inf'_singleton] using
    Finset.inf'_congr (s := Finset.univ.filter (· ≤ (0 : Fin (m + 1)))) (t := {0})
      ⟨0, by simp⟩ hsub fun _ _ ↦ rfl

/-- Inductive step of the iterative recurrence for `Order.prefixMin`: at $a + 1$,
$\mathrm{prefixMin}\,\mathrm{hi}\,\sigma\,(a.\mathrm{succ}) =
\min(\mathrm{prefixMin}\,\mathrm{hi}\,\sigma\,(a.\mathrm{castSucc}),
\mathrm{hi}(\sigma(a.\mathrm{succ})))$. -/
theorem prefixMin_succ {m : ℕ} (hi : ι → ℝ) (σ : Fin (m + 1) ≃ ι) (a : Fin m) :
    prefixMin hi σ a.succ = min (prefixMin hi σ a.castSucc) (hi (σ a.succ)) := by
  rw [prefixMin_def, prefixMin_def]
  have hsub : Finset.univ.filter (· ≤ a.succ) =
      insert a.succ (Finset.univ.filter (· ≤ a.castSucc)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.le_def, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  have hne : (Finset.univ.filter (· ≤ a.castSucc)).Nonempty := ⟨a.castSucc, by simp⟩
  have hcongr :
      (Finset.univ.filter (· ≤ a.succ)).inf' ⟨a.succ, by simp⟩ (fun b ↦ hi (σ b)) =
        (insert a.succ (Finset.univ.filter (· ≤ a.castSucc))).inf'
          ⟨a.succ, by simp⟩ (fun b ↦ hi (σ b)) :=
    Finset.inf'_congr ⟨a.succ, by simp⟩ hsub fun _ _ ↦ rfl
  rw [hcongr]
  simp [hne, min_comm]

/-- **Interval-Order Selector Equivalence**: a bijection
$\sigma : \mathrm{Fin}\,|\iota| \simeq \iota$ is an interval linear extension of
$(\mathrm{lo}, \mathrm{hi})$ if and only if there exists a pointwise selector
$p : \iota \to \mathbb{R}$ with $p(i) \in [\mathrm{lo}(i), \mathrm{hi}(i)]$ for all $i$ such
that $p \circ \sigma$ is antitone. -/
theorem isIntervalLinearExt_iff_exists_antitone_selector [Fintype ι] {lo hi : ι → ℝ}
    (hle : ∀ i, lo i ≤ hi i) (σ : Fin (Fintype.card ι) ≃ ι) :
    IsIntervalLinearExt lo hi σ ↔
      ∃ p : ι → ℝ, (∀ i, p i ∈ Set.Icc (lo i) (hi i)) ∧ Antitone (p ∘ σ) := by
  refine ⟨fun hσ ↦ ⟨intervalSelector hi σ, fun i ↦ ?_, ?_⟩, fun ⟨p, hp, hant⟩ a b hab ↦ ?_⟩
  · rw [intervalSelector_def]
    refine ⟨?_, ?_⟩
    · simpa only [Equiv.apply_symm_apply] using
        le_prefixMin_of_isIntervalLinearExt hle hσ (σ.symm i)
    · simpa only [Equiv.apply_symm_apply] using prefixMin_le_hi hi σ (σ.symm i)
  · intro a b hab
    simp only [Function.comp_apply, intervalSelector_apply]
    exact prefixMin_antitone hi σ hab
  · exact ((hp (σ b)).1.trans (hant hab.le)).trans (hp (σ a)).2

/-! ### 3. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Lower endpoints on $\mathrm{Fin}\, 3$ for the $1 + 2$ interval order
$[2, 3], [1, 2], [0, 1]$. -/
@[expose] noncomputable def fin3Lo : Fin 3 → ℝ := ![2, 1, 0]

/-- Upper endpoints on $\mathrm{Fin}\, 3$ for the $1 + 2$ interval order
$[2, 3], [1, 2], [0, 1]$. -/
@[expose] noncomputable def fin3Hi : Fin 3 → ℝ := ![3, 2, 1]

/-- Endpoint ordering `fin3Lo i ≤ fin3Hi i` on $\mathrm{Fin}\, 3$. -/
lemma fin3Lo_le_fin3Hi : ∀ i : Fin 3, fin3Lo i ≤ fin3Hi i := by
  intro i
  fin_cases i <;> norm_num [fin3Lo, fin3Hi]

/-- Lower endpoints on $\mathrm{Fin}\, 4$ for the $2 + 1 + 1$ interval order
$[2, 3], [0, 1], [0, 3], [0, 3]$. -/
@[expose] noncomputable def fin4Lo : Fin 4 → ℝ := ![2, 0, 0, 0]

/-- Upper endpoints on $\mathrm{Fin}\, 4$ for the $2 + 1 + 1$ interval order
$[2, 3], [0, 1], [0, 3], [0, 3]$. -/
@[expose] noncomputable def fin4Hi : Fin 4 → ℝ := ![3, 1, 3, 3]

/-- Endpoint ordering `fin4Lo i ≤ fin4Hi i` on $\mathrm{Fin}\, 4$. -/
lemma fin4Lo_le_fin4Hi : ∀ i : Fin 4, fin4Lo i ≤ fin4Hi i := by
  intro i
  fin_cases i <;> norm_num [fin4Lo, fin4Hi]

private lemma fin3_swap01_apply (a : Fin 3) :
    Equiv.swap (0 : Fin 3) 1 a = ![1, 0, 2] a := by
  fin_cases a <;> decide

private lemma intervalLE_fin4_iff (i j : Fin 4) :
    intervalLE fin4Lo fin4Hi i j ↔
      (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨
      (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) := by
  fin_cases i <;> fin_cases j <;> simp [intervalLE, fin4Lo, fin4Hi] <;> norm_num

/-- Positive non-vacuity witness on $\mathrm{Fin}\, 3$: for intervals $[2, 3], [1, 2], [0, 1]$,
swapping $0$ and $1$ is an interval linear extension whose cumulative prefix-minimum selector
evaluates to $(2, 2, 1) \in [1, 2] \times [2, 3] \times [0, 1]$. -/
theorem fin3_swap01_isIntervalLinearExt :
    IsIntervalLinearExt fin3Lo fin3Hi (Equiv.swap (0 : Fin 3) 1) ∧
      prefixMin fin3Hi (Equiv.swap (0 : Fin 3) 1) 0 = 2 ∧
      prefixMin fin3Hi (Equiv.swap (0 : Fin 3) 1) 1 = 2 ∧
      prefixMin fin3Hi (Equiv.swap (0 : Fin 3) 1) 2 = 1 := by
  have h0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
  have h1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
  have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ∀ a b : Fin 3, a < b →
      fin3Lo (Equiv.swap (0 : Fin 3) 1 b) ≤ fin3Hi (Equiv.swap (0 : Fin 3) 1 a)
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp only [Fin.lt_def] at hab
    all_goals first | omega | (simp only [fin3_swap01_apply]; norm_num [fin3Lo, fin3Hi])
  · rw [prefixMin_zero, h0]
    norm_num [fin3Hi]
  · rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, prefixMin_succ,
      show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl, prefixMin_zero,
      show (Fin.succ 0 : Fin 3) = 1 from rfl, h0, h1]
    norm_num [fin3Hi]
  · rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, prefixMin_succ,
      show (1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl, prefixMin_succ,
      show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl, prefixMin_zero,
      show (Fin.succ 0 : Fin 3) = 1 from rfl, show (Fin.succ 1 : Fin 3) = 2 from rfl,
      h0, h1, h2]
    norm_num [fin3Hi]

/-- Negative sharpness witness on $\mathrm{Fin}\, 3$: for intervals $[2, 3], [1, 2], [0, 1]$,
swapping $0$ and $2$ reverses the strict interval relation $0 < 2$ and therefore fails to be an
interval linear extension. -/
theorem fin3_not_isIntervalLinearExt_swap02 :
    ¬ IsIntervalLinearExt fin3Lo fin3Hi (Equiv.swap (0 : Fin 3) 2) := by
  intro h
  have hle : fin3Lo (Equiv.swap (0 : Fin 3) 2 2) ≤ fin3Hi (Equiv.swap (0 : Fin 3) 2 0) :=
    h (by decide : (0 : Fin 3) < 2)
  have h2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
  have h0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
  rw [h2, h0] at hle
  simp [fin3Lo, fin3Hi] at hle

/-- Positive non-vacuity witness on $\mathrm{Fin}\, 4$: for intervals
$[2, 3], [0, 1], [0, 3], [0, 3]$, the identity ordering is an interval linear extension. -/
theorem fin4_refl_isIntervalLinearExt :
    IsIntervalLinearExt fin4Lo fin4Hi (Equiv.refl (Fin 4)) := by
  change ∀ a b : Fin 4, a < b →
    fin4Lo (Equiv.refl (Fin 4) b) ≤ fin4Hi (Equiv.refl (Fin 4) a)
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp at hab ⊢
  all_goals norm_num [fin4Lo, fin4Hi]

private lemma fin4_rank_bounds_aux (i : Fin 4) :
    let _ := instPartialOrderIntervalOrdered fin4Lo_le_fin4Hi
    minRank (⟨i⟩ : IntervalOrdered fin4Lo fin4Hi) ≤
        ((Equiv.swap (0 : Fin 4) 2).symm i : ℕ) + 1 ∧
      ((Equiv.swap (0 : Fin 4) 2).symm i : ℕ) + 1 ≤
        maxRank (⟨i⟩ : IntervalOrdered fin4Lo fin4Hi) := by
  intro _
  classical
  rw [minRank_def, maxRank_def]
  have hle_card :
      (Finset.univ.filter (· ≤ (⟨i⟩ : IntervalOrdered fin4Lo fin4Hi))).card =
        (Finset.univ.filter (fun j : Fin 4 ↦
          (j = 0 ∧ i = 0) ∨ (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 1) ∨
          (j = 2 ∧ i = 2) ∨ (j = 3 ∧ i = 3))).card := by
    refine Finset.card_bij (fun x _ ↦ x.val) (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ IntervalOrdered.ext h) (fun j hj ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact (intervalLE_fin4_iff x.val i).mp hx
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (intervalLE_fin4_iff j i).mpr hj⟩, rfl⟩
  have hge_card :
      (Finset.univ.filter ((⟨i⟩ : IntervalOrdered fin4Lo fin4Hi) ≤ ·)).card =
        (Finset.univ.filter (fun j : Fin 4 ↦
          (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨
          (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3))).card := by
    refine Finset.card_bij (fun x _ ↦ x.val) (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ IntervalOrdered.ext h) (fun j hj ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact (intervalLE_fin4_iff i x.val).mp hx
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (intervalLE_fin4_iff i j).mpr hj⟩, rfl⟩
  rw [hle_card, hge_card, card_intervalOrdered]
  fin_cases i <;> decide

/-- Sharpness witness on the $4$-element interval order $[2, 3], [0, 1], [0, 3], [0, 3]$:
swapping $0$ and $2$ places every element $i \in \mathrm{Fin}\, 4$ inside its poset rank interval
$[\mathrm{minRank}(i), \mathrm{maxRank}(i)]$ (`1 ≤ 3 ≤ 3`, `2 ≤ 2 ≤ 4`, `1 ≤ 1 ≤ 4`, `1 ≤ 4 ≤ 4`),
yet violates `Order.IsIntervalLinearExt` (and hence admits no antitone interval selector). -/
theorem fin4_box_rank_not_isIntervalLinearExt :
    ∃ σ : Fin 4 ≃ Fin 4,
      (let _ := instPartialOrderIntervalOrdered fin4Lo_le_fin4Hi
        ∀ i : Fin 4,
          minRank (⟨i⟩ : IntervalOrdered fin4Lo fin4Hi) ≤ (σ.symm i : ℕ) + 1 ∧
          (σ.symm i : ℕ) + 1 ≤ maxRank (⟨i⟩ : IntervalOrdered fin4Lo fin4Hi)) ∧
      ¬ IsIntervalLinearExt fin4Lo fin4Hi σ :=
  ⟨Equiv.swap 0 2, fin4_rank_bounds_aux, fun h ↦ by
    have hle : fin4Lo (Equiv.swap (0 : Fin 4) 2 2) ≤ fin4Hi (Equiv.swap (0 : Fin 4) 2 1) :=
      h (by decide : (1 : Fin 4) < 2)
    have h2 : Equiv.swap (0 : Fin 4) 2 2 = 0 := by decide
    have h1 : Equiv.swap (0 : Fin 4) 2 1 = 1 := by decide
    rw [h2, h1] at hle
    simp [fin4Lo, fin4Hi] at hle⟩

end Witnesses

end IntervalOrder

end Order
