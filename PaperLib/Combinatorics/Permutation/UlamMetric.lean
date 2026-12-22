module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Ulam Metric and Rank Aggregation on Finite Alphabets

This module develops the metric and combinatorial theory of rankings (linear orderings of a finite
alphabet) under the Ulam distance, proved under standard Lean axioms.

Given a finite set `S : Finset α`, a ranking `Ranking S` is a duplicate-free list enumerating `S`.
For two rankings `π, σ : Ranking S`, their Ulam distance is
`ulamDist π σ = S.card - lcsLength π.toList σ.toList`, which equals half their insertion-deletion
edit distance and equips `Ranking S` with a `MetricSpace` structure. We establish the two-ranking
longest-common-subsequence maximization identity, disjoint-block and common-block-order
decompositions, the Lipschitz difference bound for restricted two-ranking scores, and the cyclic
block duality equating the optimal Ulam center radius of cyclically shifted block copies with the
optimal Ulam median cost.

## Main definitions

* `PaperLib.Ranking`: duplicate-free lists enumerating a finite set `S : Finset α`.
* `PaperLib.Ranking.restrict`, `PaperLib.Ranking.restrictSubset`, `PaperLib.Ranking.append`,
  `PaperLib.Ranking.flatMapBlocks`, `PaperLib.Ranking.mapEmbedding`: order-preserving operations on
  rankings.
* `PaperLib.Ranking.ulamDist`: Ulam distance `|S| - LCS(π, σ)` on `Ranking S`, with a canonical
  `MetricSpace (Ranking S)` instance.
* `PaperLib.Ranking.twoRankingScore`, `PaperLib.Ranking.subsetPairScore`: maximum sum of LCS
  lengths against two rankings, globally and on subsets.
* `PaperLib.Ranking.medianCost`, `PaperLib.Ranking.optMedian`,
  `PaperLib.Ranking.centerRadius`, `PaperLib.Ranking.optCenter`: Ulam median and Ulam center
  objectives and optimal values.
* `PaperLib.Ranking.cyclicCenterInstance`: cyclic `m`-block construction mapping `m` rankings of
  `S` to `m` rankings of `Fin m × S`.

## Main results

* `PaperLib.Ranking.equivFinEquiv`, `PaperLib.Ranking.card_ranking`: `Ranking S ≃ (Fin S.card ≃ S)`
  and `Fintype.card (Ranking S) = S.card.factorial`.
* `PaperLib.Ranking.lcsLength_comm`, `PaperLib.Ranking.lcsLength_self`,
  `PaperLib.Ranking.lcsLength_map_injective`, `PaperLib.Ranking.lcsLength_filter_right_of_mem`,
  `PaperLib.Ranking.lcsLength_filter_left_of_mem`: symmetry, reflexivity, injective renaming, and
  predicate-filtering invariance of longest-common-subsequence length.
* `PaperLib.Ranking.ulamDist_triangle`, `PaperLib.Ranking.two_mul_ulamDist_eq_editDist_indel`:
  triangle inequality and insertion-deletion duality for Ulam distance.
* `PaperLib.Ranking.twoRankingScore_eq_card_add_lcsLength`:
  `max_τ (LCS(τ, π) + LCS(τ, σ)) = |S| + LCS(π, σ)`.
* `PaperLib.Ranking.lcsLength_flatMap_of_pairwiseDisjoint`,
  `PaperLib.Ranking.max_sum_lcsLength_commonBlockOrder`: exact blockwise decomposition of LCS and
  common-block-order two-ranking maximization.
* `PaperLib.Ranking.subsetPairScore_sub_le`:
  `subsetPairScore π σ B - subsetPairScore π σ A ≤ 2 * |B \ A| - |A \ B|`.
* `PaperLib.Ranking.optCenter_cyclicCenterInstance`,
  `PaperLib.Ranking.exists_block_medianCost_le_centerRadius`: cyclic block reduction preserves the
  exact optimum between Ulam median and Ulam center and extracts a median candidate of cost at most
  any center radius.

## References

* S. M. Ulam, *Monte Carlo calculations in problems of mathematical physics*, Modern Mathematics
  for the Engineer: Second Series, McGraw-Hill, 1961, ISBN 978-0-486-49788-4.
* D. Aldous and P. Diaconis, *Longest increasing subsequences: from patience sorting to the
  Baik–Deift–Johansson theorem*, Bull. Amer. Math. Soc. **36** (1999), 413–432,
  doi:10.1090/S0273-0979-99-00796-X.
* G. Cormode, S. Muthukrishnan, and S. C. Sahinalp, *Permutation editing and matching via
  embeddings*, ICALP 2001, LNCS **2076**, 481–492, doi:10.1007/3-540-48224-5_40.
* M. Charikar and R. Krauthgamer, *Embedding the Ulam metric into `ℓ₁`*, Theory Comput. **2**
  (2006), 207–224, doi:10.4086/toc.2006.v002a011.

## Tags

permutation, ranking, Ulam metric, longest common subsequence, rank aggregation
-/

public section

namespace PaperLib

open Finset
open scoped List BigOperators

section LCSDefs

variable {α : Type*} [DecidableEq α]

/-- Length of a longest common subsequence of two lists. -/
@[expose] def lcsLength : List α → List α → ℕ
  | [], _ => 0
  | a :: x, y => lcsLengthAux a x (lcsLength x) y
where
  /-- Helper computing `lcsLength (a :: x) y` given `f = lcsLength x`. -/
  lcsLengthAux (a : α) (x : List α) (f : List α → ℕ) : List α → ℕ
    | [] => 0
    | b :: y =>
      if a = b then f y + 1
      else max (f (b :: y)) (lcsLengthAux a x f y)

@[simp] private theorem lcsLength_nil_left (y : List α) : lcsLength [] y = 0 := rfl

@[simp] private theorem lcsLength_nil_right (x : List α) : lcsLength x [] = 0 := by
  cases x <;> rfl

private theorem lcsLength_cons_cons (a b : α) (x y : List α) :
    lcsLength (a :: x) (b :: y) =
      if a = b then lcsLength x y + 1
      else max (lcsLength x (b :: y)) (lcsLength (a :: x) y) := rfl

/-- Every common subsequence of `x` and `y` has length at most `lcsLength x y`. -/
theorem length_le_lcsLength : ∀ {x y z : List α}, z <+ x → z <+ y → z.length ≤ lcsLength x y
  | [], _, z, hx, _ => by simp [List.sublist_nil.1 hx]
  | _ :: _, [], z, _, hy => by simp [List.sublist_nil.1 hy]
  | a :: x, b :: y, [], _, _ => Nat.zero_le _
  | a :: x, b :: y, c :: z, hx, hy => by
    rw [lcsLength_cons_cons]
    split_ifs with hab
    · subst hab
      have := length_le_lcsLength hx.of_cons_cons hy.of_cons_cons
      rw [List.length_cons]
      omega
    · by_cases hca : c = a
      · subst hca
        exact (length_le_lcsLength hx (hy.of_cons_of_ne hab)).trans (le_max_right _ _)
      · exact (length_le_lcsLength (hx.of_cons_of_ne hca) hy).trans (le_max_left _ _)
termination_by x y => x.length + y.length

/-- A longest common subsequence of `x` and `y`. -/
@[expose] def lcs : List α → List α → List α
  | [], _ => []
  | a :: x, y => lcsAux a x (lcs x) y
where
  /-- Helper computing `lcs (a :: x) y` given `f = lcs x`. -/
  lcsAux (a : α) (x : List α) (f : List α → List α) : List α → List α
    | [] => []
    | b :: y =>
      if a = b then a :: f y
      else if lcsLength (a :: x) y ≤ lcsLength x (b :: y) then f (b :: y)
      else lcsAux a x f y

@[simp] private theorem lcs_nil_left (y : List α) : lcs [] y = [] := rfl

@[simp] private theorem lcs_nil_right (x : List α) : lcs x [] = [] := by
  cases x <;> rfl

private theorem lcs_cons_cons (a b : α) (x y : List α) :
    lcs (a :: x) (b :: y) =
      if a = b then a :: lcs x y
      else if lcsLength (a :: x) y ≤ lcsLength x (b :: y) then lcs x (b :: y)
      else lcs (a :: x) y := rfl

/-- `lcs x y` is a common subsequence of `x` and `y` of length `lcsLength x y`. -/
theorem lcs_spec : ∀ x y : List α,
    lcs x y <+ x ∧ lcs x y <+ y ∧ (lcs x y).length = lcsLength x y
  | [], y => ⟨List.nil_sublist _, List.nil_sublist _, rfl⟩
  | a :: x, [] => by
    rw [lcs_nil_right, lcsLength_nil_right]
    exact ⟨List.nil_sublist _, List.nil_sublist _, rfl⟩
  | a :: x, b :: y => by
    rw [lcs_cons_cons, lcsLength_cons_cons]
    split_ifs with hab h
    · subst hab
      obtain ⟨h1, h2, h3⟩ := lcs_spec x y
      exact ⟨h1.cons_cons a, h2.cons_cons a, by rw [List.length_cons, h3]⟩
    · obtain ⟨h1, h2, h3⟩ := lcs_spec x (b :: y)
      exact ⟨h1.cons a, h2, by rw [h3]; omega⟩
    · obtain ⟨h1, h2, h3⟩ := lcs_spec (a :: x) y
      exact ⟨h1, h2.cons b, by rw [h3]; omega⟩
termination_by x y => x.length + y.length

theorem lcsLength_le_left (x y : List α) : lcsLength x y ≤ x.length := by
  obtain ⟨hx, _, hlen⟩ := lcs_spec x y
  exact hlen ▸ hx.length_le

theorem lcsLength_le_right (x y : List α) : lcsLength x y ≤ y.length := by
  obtain ⟨_, hy, hlen⟩ := lcs_spec x y
  exact hlen ▸ hy.length_le

/-- Insertion-deletion edit distance between two lists (cost `1` per insertion or deletion). -/
@[expose] def indelEditDist : List α → List α → ℕ
  | [], y => y.length
  | a :: x, [] => (a :: x).length
  | a :: x, b :: y =>
    if a = b then indelEditDist x y
    else min (indelEditDist x (b :: y) + 1) (indelEditDist (a :: x) y + 1)
termination_by x y => x.length + y.length

theorem indelEditDist_add_two_mul_lcsLength : ∀ x y : List α,
    indelEditDist x y + 2 * lcsLength x y = x.length + y.length
  | [], y => by simp [indelEditDist]
  | a :: x, [] => by simp [indelEditDist]
  | a :: x, b :: y => by
    rw [indelEditDist, lcsLength_cons_cons]
    split_ifs with hab
    · have ih := indelEditDist_add_two_mul_lcsLength x y
      simp only [List.length_cons]; omega
    · have ih1 := indelEditDist_add_two_mul_lcsLength x (b :: y)
      have ih2 := indelEditDist_add_two_mul_lcsLength (a :: x) y
      simp only [List.length_cons] at ih1 ih2 ⊢; omega
termination_by x y => x.length + y.length

end LCSDefs

/-- A **ranking** (linear ordering) of a finite alphabet `S : Finset α` is a duplicate-free list
whose elements are precisely the members of `S`. -/
@[ext]
structure Ranking {α : Type*} (S : Finset α) where
  /-- The ordered sequence of symbols of `S`. -/
  toList : List α
  /-- Every symbol appears at most once in `toList`. -/
  nodup : toList.Nodup
  /-- Membership in `toList` coincides with membership in `S`. -/
  mem_iff : ∀ x, x ∈ toList ↔ x ∈ S

namespace Ranking

/-! ### 1. Longest-Common-Subsequence Combinatorics and Disjoint Block Decompositions -/

section Subsequence

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Symmetry of longest-common-subsequence length. -/
theorem lcsLength_comm (x y : List α) : lcsLength x y = lcsLength y x := by
  refine le_antisymm ?_ ?_
  · obtain ⟨hx, hy, hlen⟩ := lcs_spec x y
    exact hlen ▸ length_le_lcsLength hy hx
  · obtain ⟨hy, hx, hlen⟩ := lcs_spec y x
    exact hlen ▸ length_le_lcsLength hx hy

/-- The longest common subsequence of a list with itself has length equal to the list length. -/
@[simp]
theorem lcsLength_self (x : List α) : lcsLength x x = x.length :=
  le_antisymm (lcsLength_le_left x x)
    (length_le_lcsLength (List.Sublist.refl x) (List.Sublist.refl x))

/-- Monotonicity of `lcsLength` in the left argument under taking sublists. -/
@[gcongr]
theorem lcsLength_mono_left {x₁ x₂ : List α} (h : x₁ <+ x₂) (y : List α) :
    lcsLength x₁ y ≤ lcsLength x₂ y := by
  obtain ⟨hx₁, hy, hlen⟩ := lcs_spec x₁ y
  exact hlen ▸ length_le_lcsLength (hx₁.trans h) hy

/-- Monotonicity of `lcsLength` in the right argument under taking sublists. -/
@[gcongr]
theorem lcsLength_mono_right (x : List α) {y₁ y₂ : List α} (h : y₁ <+ y₂) :
    lcsLength x y₁ ≤ lcsLength x y₂ := by
  rw [lcsLength_comm x y₁, lcsLength_comm x y₂]
  exact lcsLength_mono_left h x

omit [DecidableEq α] [DecidableEq β] in
private lemma sublist_of_map_sublist_injective {f : α → β} (hf : Function.Injective f)
    {z y : List α} (h : z.map f <+ y.map f) : z <+ y := by
  induction y generalizing z with
  | nil =>
    simp only [List.map_nil, List.sublist_nil, List.map_eq_nil_iff] at h
    exact h ▸ List.nil_sublist []
  | cons b ys ih =>
    simp only [List.map_cons] at h
    rcases List.sublist_cons_iff.mp h with h' | ⟨t, hzt, h'⟩
    · exact (ih h').cons b
    · cases z with
      | nil => simp at hzt
      | cons a zs =>
        simp only [List.map_cons, List.cons.injEq] at hzt
        obtain ⟨hab, hzs⟩ := hzt
        exact hf hab ▸ (ih (hzs ▸ h')).cons_cons a

/-- Injective symbol renaming preserves longest-common-subsequence length. -/
theorem lcsLength_map_injective {f : α → β} (hf : Function.Injective f) (x y : List α) :
    lcsLength (x.map f) (y.map f) = lcsLength x y := by
  refine le_antisymm ?_ ?_
  · obtain ⟨hx, hy, hlen⟩ := lcs_spec (x.map f) (y.map f)
    obtain ⟨z, hzx, hzeq⟩ := List.sublist_map_iff.mp hx
    have hzy : z <+ y := sublist_of_map_sublist_injective hf (hzeq ▸ hy)
    have hzlen : (lcs (x.map f) (y.map f)).length = z.length := by simp [hzeq]
    exact (hlen.symm.trans hzlen) ▸ length_le_lcsLength hzx hzy
  · obtain ⟨hx, hy, hlen⟩ := lcs_spec x y
    have hmap : ((lcs x y).map f).length = lcsLength x y := by simp [hlen]
    exact hmap ▸ length_le_lcsLength (hx.map f) (hy.map f)

/-- Filtering the right list to a predicate satisfied by every symbol of the left list leaves
`lcsLength` unchanged. -/
theorem lcsLength_filter_right_of_mem {x y : List α} (p : α → Bool)
    (hx : ∀ a ∈ x, p a = true) : lcsLength x (y.filter p) = lcsLength x y := by
  refine le_antisymm (lcsLength_mono_right x List.filter_sublist) ?_
  obtain ⟨h1, h2, hlen⟩ := lcs_spec x y
  have hfilt : (lcs x y).filter p = lcs x y :=
    List.filter_eq_self.mpr fun a ha => hx a (h1.subset ha)
  have hsub2 : lcs x y <+ y.filter p := hfilt ▸ h2.filter p
  exact hlen ▸ length_le_lcsLength h1 hsub2

/-- Filtering the left list to a predicate satisfied by every symbol of the right list leaves
`lcsLength` unchanged. -/
theorem lcsLength_filter_left_of_mem {x y : List α} (p : α → Bool)
    (hy : ∀ b ∈ y, p b = true) : lcsLength (x.filter p) y = lcsLength x y := by
  rw [lcsLength_comm, lcsLength_filter_right_of_mem p hy, lcsLength_comm]

omit [DecidableEq α] in
private lemma append_eq_append_of_disjoint {u₁ u₂ v₁ v₂ : List α}
    (heq : u₁ ++ u₂ = v₁ ++ v₂)
    (h₁ : ∀ a ∈ u₁, a ∉ v₂) (h₂ : ∀ b ∈ v₁, b ∉ u₂) :
    u₁ = v₁ ∧ u₂ = v₂ := by
  induction u₁ generalizing v₁ with
  | nil =>
    cases v₁ with
    | nil => exact ⟨rfl, heq⟩
    | cons b vs =>
      simp only [List.nil_append, List.cons_append] at heq
      exact False.elim (h₂ b List.mem_cons_self (heq ▸ List.mem_cons_self))
  | cons a us ih =>
    cases v₁ with
    | nil =>
      simp only [List.cons_append, List.nil_append] at heq
      exact False.elim (h₁ a List.mem_cons_self (heq ▸ List.mem_cons_self))
    | cons b vs =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, htail⟩ := heq
      obtain ⟨rfl, rfl⟩ := ih htail
        (fun x hx => h₁ x (List.mem_cons_of_mem _ hx))
        (fun y hy => h₂ y (List.mem_cons_of_mem _ hy))
      exact ⟨rfl, rfl⟩

/-- **Two-Block LCS Decomposition**: when the first block of each word shares no symbol with the
second block of the other word, `lcsLength` is additive across concatenation. -/
theorem lcsLength_append_of_disjoint {x₁ x₂ y₁ y₂ : List α}
    (h₁ : ∀ a ∈ x₁, a ∉ y₂) (h₂ : ∀ b ∈ y₁, b ∉ x₂) :
    lcsLength (x₁ ++ x₂) (y₁ ++ y₂) = lcsLength x₁ y₁ + lcsLength x₂ y₂ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨hx, hy, hlen⟩ := lcs_spec (x₁ ++ x₂) (y₁ ++ y₂)
    obtain ⟨u₁, u₂, hu, hu₁, hu₂⟩ := List.sublist_append_iff.mp hx
    obtain ⟨v₁, v₂, hv, hv₁, hv₂⟩ := List.sublist_append_iff.mp hy
    obtain ⟨rfl, rfl⟩ := append_eq_append_of_disjoint (hu.symm.trans hv)
      (fun a ha hav₂ => h₁ a (hu₁.subset ha) (hv₂.subset hav₂))
      (fun b hb hbu₂ => h₂ b (hv₁.subset hb) (hu₂.subset hbu₂))
    have hsum : (lcs (x₁ ++ x₂) (y₁ ++ y₂)).length = u₁.length + u₂.length := by
      rw [hu, List.length_append]
    linarith [length_le_lcsLength hu₁ hv₁, length_le_lcsLength hu₂ hv₂]
  · obtain ⟨hx₁, hy₁, hlen₁⟩ := lcs_spec x₁ y₁
    obtain ⟨hx₂, hy₂, hlen₂⟩ := lcs_spec x₂ y₂
    have happ := length_le_lcsLength (hx₁.append hx₂) (hy₁.append hy₂)
    rwa [List.length_append, hlen₁, hlen₂] at happ

/-- **Multi-Block LCS Decomposition**: across a list of blocks whose cross-terms share no symbols,
`lcsLength` equals the sum of the blockwise `lcsLength` values. -/
theorem lcsLength_flatMap_of_pairwiseDisjoint {ι : Type*} (blocks : List ι)
    (fx fy : ι → List α)
    (hdisj : blocks.Pairwise fun i j => (∀ a ∈ fx i, a ∉ fy j) ∧ (∀ b ∈ fy i, b ∉ fx j)) :
    lcsLength (blocks.flatMap fx) (blocks.flatMap fy) =
      (blocks.map fun i => lcsLength (fx i) (fy i)).sum := by
  induction blocks with
  | nil => simp
  | cons i bs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hdisj
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    rw [lcsLength_append_of_disjoint, ih htail]
    · intro a ha hmem
      obtain ⟨j, hj, haj⟩ := List.mem_flatMap.mp hmem
      exact (hhead j hj).1 a ha haj
    · intro b hb hmem
      obtain ⟨j, hj, hbj⟩ := List.mem_flatMap.mp hmem
      exact (hhead j hj).2 b hb hbj

omit [DecidableEq α] in
/-- **Stable Block-Sorting Monotonicity**: any common subsequence of `τ` and a block-ordered list
`blocks.flatMap Q` remains a subsequence after stably bucket-sorting `τ` into `blocks`. -/
theorem sublist_flatMap_filter_of_sublist {ι : Type*} (blocks : List ι)
    (pred : ι → α → Bool) (Q : ι → List α)
    (hQ : ∀ i ∈ blocks, ∀ a ∈ Q i, pred i a = true)
    {τ c : List α} (hcτ : c <+ τ) (hcQ : c <+ blocks.flatMap Q) :
    c <+ blocks.flatMap fun i => τ.filter (pred i) := by
  induction blocks generalizing c with
  | nil =>
    simp only [List.flatMap_nil, List.sublist_nil] at hcQ ⊢
    exact hcQ
  | cons i bs ih =>
    simp only [List.flatMap_cons] at hcQ ⊢
    obtain ⟨c₁, c₂, rfl, hc₁, hc₂⟩ := List.sublist_append_iff.mp hcQ
    have hc₁τ : c₁ <+ τ := (List.sublist_append_left c₁ c₂).trans hcτ
    have hc₂τ : c₂ <+ τ := (List.sublist_append_right c₁ c₂).trans hcτ
    have hc₁f : c₁.filter (pred i) = c₁ :=
      List.filter_eq_self.mpr fun a ha =>
        hQ i List.mem_cons_self a (hc₁.subset ha)
    exact (hc₁f ▸ hc₁τ.filter (pred i)).append
      (ih (fun j hj => hQ j (List.mem_cons_of_mem _ hj)) hc₂τ hc₂)

/-- Stably bucket-sorting `τ` according to `blocks` never decreases `lcsLength` against any
sequence `blocks.flatMap Q` visiting `blocks` in the same order. -/
theorem lcsLength_le_flatMap_filter {ι : Type*} (blocks : List ι)
    (pred : ι → α → Bool) (Q : ι → List α)
    (hQ : ∀ i ∈ blocks, ∀ a ∈ Q i, pred i a = true) (τ : List α) :
    lcsLength τ (blocks.flatMap Q) ≤
      lcsLength (blocks.flatMap fun i => τ.filter (pred i)) (blocks.flatMap Q) := by
  obtain ⟨hcτ, hcQ, hlen⟩ := lcs_spec τ (blocks.flatMap Q)
  exact hlen ▸ length_le_lcsLength (sublist_flatMap_filter_of_sublist blocks pred Q hQ hcτ hcQ) hcQ

/-- For two disjoint words `x` and `y`, the longest common subsequence of `x ++ y` and `y ++ x` has
length `max x.length y.length`. -/
theorem lcsLength_append_swap_of_disjoint {x y : List α} (h : ∀ a ∈ x, a ∉ y) :
    lcsLength (x ++ y) (y ++ x) = max x.length y.length := by
  have hleft : x.length ≤ lcsLength (x ++ y) (y ++ x) :=
    length_le_lcsLength (List.sublist_append_left x y) (List.sublist_append_right y x)
  have hright : y.length ≤ lcsLength (x ++ y) (y ++ x) :=
    length_le_lcsLength (List.sublist_append_right x y) (List.sublist_append_left y x)
  refine le_antisymm ?_ (max_le hleft hright)
  obtain ⟨hz1, hz2, hlen⟩ := lcs_spec (x ++ y) (y ++ x)
  obtain ⟨u₁, u₂, hu, hu₁, hu₂⟩ := List.sublist_append_iff.mp hz1
  obtain ⟨v₁, v₂, hv, hv₁, hv₂⟩ := List.sublist_append_iff.mp hz2
  cases u₁ with
  | nil =>
    simp only [List.nil_append] at hu
    exact hlen ▸ hu ▸ hu₂.length_le.trans (le_max_right _ _)
  | cons a us =>
    cases v₁ with
    | nil =>
      simp only [List.nil_append] at hv
      exact hlen ▸ hv ▸ hv₂.length_le.trans (le_max_left _ _)
    | cons b vs =>
      have hab : a = b := by
        have hcons := hu.symm.trans hv
        simp only [List.cons_append, List.cons.injEq] at hcons
        exact hcons.1
      exact False.elim (h a (hu₁.subset List.mem_cons_self)
        (hab ▸ hv₁.subset List.mem_cons_self))

end Subsequence

/-! ### 2. Basic API, Finiteness, and Structural Operations on `Ranking S` -/

section Basic

variable {α β : Type*} {S T S₁ S₂ : Finset α}

/-- Every finite set `S` admits at least one ranking. -/
instance instNonempty (S : Finset α) : Nonempty (Ranking S) := by
  classical
  exact ⟨⟨S.toList, S.nodup_toList, fun _ => Finset.mem_toList⟩⟩

/-- Decidable equality on `Ranking S` inherited from `List α`. -/
instance instDecidableEq [DecidableEq α] : DecidableEq (Ranking S) :=
  fun π σ => decidable_of_iff (π.toList = σ.toList) Ranking.ext_iff.symm

/-- Every ranking of `S` has `toFinset` equal to `S` when equality on `α` is decidable. -/
@[simp]
theorem toFinset_toList [DecidableEq α] (π : Ranking S) : π.toList.toFinset = S := by
  ext x
  simp [π.mem_iff]

/-- Every ranking of `S` has length `S.card`. -/
@[simp]
theorem length_toList (π : Ranking S) : π.toList.length = S.card := by
  classical
  have hfin : π.toList.toFinset = S := π.toFinset_toList
  have hcard := congrArg Finset.card hfin
  rwa [List.toFinset_card_of_nodup π.nodup] at hcard

/-- Two rankings of the same set `S` are permutations of one another as lists. -/
theorem perm_toList (π σ : Ranking S) : π.toList.Perm σ.toList :=
  (List.perm_ext_iff_of_nodup π.nodup σ.nodup).mpr fun x =>
    (π.mem_iff x).trans (σ.mem_iff x).symm

/-- Canonical bijection between rankings of `S` and bijections `Fin S.card ≃ S`. -/
noncomputable def equivFinEquiv (S : Finset α) : Ranking S ≃ (Fin S.card ≃ S) where
  toFun π :=
    Equiv.ofBijective
      (fun i : Fin S.card =>
        ⟨π.toList[i.val]'(i.isLt.trans_eq π.length_toList.symm),
          (π.mem_iff _).mp (List.getElem_mem _)⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun i j hij => Fin.ext <|
            (π.nodup.getElem_inj_iff
              (hi := i.isLt.trans_eq π.length_toList.symm)
              (hj := j.isLt.trans_eq π.length_toList.symm)).mp (Subtype.mk.inj hij),
          by simp⟩)
  invFun e :=
    { toList := (List.finRange S.card).map fun i => (e i).val
      nodup := (List.nodup_finRange S.card).map (Subtype.val_injective.comp e.injective)
      mem_iff := fun x => by
        simp only [List.mem_map, List.mem_finRange, true_and]
        exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).property, fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩ }
  left_inv π := by
    ext1
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    simp
  right_inv e := by
    ext i
    simp

/-- Finite enumeration of all rankings of `S`. -/
noncomputable instance instFintype : Fintype (Ranking S) := by
  classical
  exact Fintype.ofEquiv (Fin S.card ≃ S) (equivFinEquiv S).symm

/-- The number of rankings of a finite set `S` is `S.card.factorial`. -/
theorem card_ranking (S : Finset α) : Fintype.card (Ranking S) = S.card.factorial := by
  classical
  have h1 : Fintype.card (Ranking S) = Fintype.card (Fin S.card ≃ S) :=
    Fintype.card_congr (equivFinEquiv S)
  have h2 : Fintype.card (Fin S.card ≃ S) = Fintype.card (Equiv.Perm (Fin S.card)) := by
    refine Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) ?_)
    exact Fintype.equivOfCardEq (by simp)
  rw [h1, h2, Fintype.card_perm, Fintype.card_fin]

/-- The unique ranking of the empty alphabet `∅`. -/
def empty : Ranking (∅ : Finset α) where
  toList := []
  nodup := List.nodup_nil
  mem_iff _ := by simp

@[simp]
theorem empty_toList : (empty : Ranking (∅ : Finset α)).toList = [] := by
  unfold empty; rfl

/-- Restrict a ranking `π : Ranking S` to `S ∩ T`, preserving the relative order of symbols. -/
def restrict [DecidableEq α] (π : Ranking S) (T : Finset α) : Ranking (S ∩ T) where
  toList := π.toList.filter (· ∈ T)
  nodup := π.nodup.filter _
  mem_iff x := by simp [π.mem_iff]

@[simp]
theorem restrict_toList [DecidableEq α] (π : Ranking S) (T : Finset α) :
    (π.restrict T).toList = π.toList.filter (· ∈ T) := by
  unfold restrict; rfl

/-- Restrict a ranking `π : Ranking S` to a subset `T ⊆ S`, preserving relative order. -/
def restrictSubset [DecidableEq α] (π : Ranking S) {T : Finset α} (hT : T ⊆ S) : Ranking T where
  toList := π.toList.filter (· ∈ T)
  nodup := π.nodup.filter _
  mem_iff x := by
    simp only [List.mem_filter, decide_eq_true_eq, π.mem_iff]
    exact ⟨fun h => h.2, fun hx => ⟨hT hx, hx⟩⟩

@[simp]
theorem restrictSubset_toList [DecidableEq α] (π : Ranking S) {T : Finset α} (hT : T ⊆ S) :
    (π.restrictSubset hT).toList = π.toList.filter (· ∈ T) := by
  unfold restrictSubset; rfl

/-- Concatenate two rankings over disjoint alphabets `S₁` and `S₂`. -/
def append [DecidableEq α] (h : Disjoint S₁ S₂) (π₁ : Ranking S₁) (π₂ : Ranking S₂) :
    Ranking (S₁ ∪ S₂) where
  toList := π₁.toList ++ π₂.toList
  nodup := π₁.nodup.append π₂.nodup fun x hx₁ hx₂ =>
    Finset.disjoint_left.mp h ((π₁.mem_iff x).mp hx₁) ((π₂.mem_iff x).mp hx₂)
  mem_iff x := by simp [π₁.mem_iff, π₂.mem_iff]

@[simp]
theorem append_toList [DecidableEq α] (h : Disjoint S₁ S₂) (π₁ : Ranking S₁) (π₂ : Ranking S₂) :
    (append h π₁ π₂).toList = π₁.toList ++ π₂.toList := by
  unfold append; rfl

/-- Concatenate a family of rankings indexed by a list of pairwise-disjoint blocks. -/
def flatMapBlocks {ι : Type*} [DecidableEq α] (blocks : List ι) (V : ι → Finset α)
    (hdisj : blocks.Pairwise fun i j => Disjoint (V i) (V j))
    (Q : ∀ i, Ranking (V i)) :
    Ranking (blocks.foldr (fun i acc => V i ∪ acc) ∅) where
  toList := blocks.flatMap fun i => (Q i).toList
  nodup := by
    induction blocks with
    | nil => exact List.nodup_nil
    | cons i bs ih =>
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hdisj
      simp only [List.flatMap_cons]
      refine (Q i).nodup.append (ih htail) fun x hxi hxbs => ?_
      obtain ⟨j, hj, hxj⟩ := List.mem_flatMap.mp hxbs
      exact Finset.disjoint_left.mp (hhead j hj) ((Q i).mem_iff x |>.mp hxi)
        ((Q j).mem_iff x |>.mp hxj)
  mem_iff x := by
    induction blocks with
    | nil => simp
    | cons i bs ih =>
      obtain ⟨_, htail⟩ := List.pairwise_cons.mp hdisj
      simp only [List.flatMap_cons, List.mem_append, (Q i).mem_iff, List.foldr_cons,
        Finset.mem_union, ih htail]

@[simp]
theorem flatMapBlocks_toList {ι : Type*} [DecidableEq α] (blocks : List ι) (V : ι → Finset α)
    (hdisj : blocks.Pairwise fun i j => Disjoint (V i) (V j))
    (Q : ∀ i, Ranking (V i)) :
    (flatMapBlocks blocks V hdisj Q).toList = blocks.flatMap fun i => (Q i).toList := by
  unfold flatMapBlocks; rfl

/-- Transport a ranking along an embedding `f : α ↪ β`. -/
def mapEmbedding (f : α ↪ β) (π : Ranking S) : Ranking (S.map f) where
  toList := π.toList.map f
  nodup := π.nodup.map f.injective
  mem_iff y := by simp only [List.mem_map, π.mem_iff, Finset.mem_map]

@[simp]
theorem mapEmbedding_toList (f : α ↪ β) (π : Ranking S) :
    (mapEmbedding f π).toList = π.toList.map f := by
  unfold mapEmbedding; rfl

/-- Cast a ranking across an equality of finite sets. -/
def castSet {S₁ S₂ : Finset α} (h : S₁ = S₂) (π : Ranking S₁) : Ranking S₂ where
  toList := π.toList
  nodup := π.nodup
  mem_iff x := h ▸ π.mem_iff x

@[simp]
theorem castSet_toList {S₁ S₂ : Finset α} (h : S₁ = S₂) (π : Ranking S₁) :
    (castSet h π).toList = π.toList := by
  unfold castSet; rfl

end Basic

/-! ### 3. The Ulam Metric on `Ranking S` -/

section UlamMetric

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {S : Finset α}

/-- The **Ulam distance** between two rankings `π, σ : Ranking S`, equal to `|S|` minus the length
of their longest common subsequence. -/
def ulamDist (π σ : Ranking S) : ℕ :=
  S.card - lcsLength π.toList σ.toList

@[simp]
theorem ulamDist_self (π : Ranking S) : ulamDist π π = 0 := by
  simp [ulamDist]

theorem ulamDist_comm (π σ : Ranking S) : ulamDist π σ = ulamDist σ π := by
  simp only [ulamDist, lcsLength_comm]

theorem lcsLength_toList_le_card (π σ : Ranking S) : lcsLength π.toList σ.toList ≤ S.card :=
  (lcsLength_le_left π.toList σ.toList).trans_eq π.length_toList

theorem ulamDist_add_lcsLength (π σ : Ranking S) :
    ulamDist π σ + lcsLength π.toList σ.toList = S.card :=
  Nat.sub_add_cancel (lcsLength_toList_le_card π σ)

theorem ulamDist_le_card (π σ : Ranking S) : ulamDist π σ ≤ S.card :=
  Nat.sub_le _ _

/-- Two rankings have Ulam distance zero if and only if they are equal. -/
@[simp]
theorem ulamDist_eq_zero_iff {π σ : Ranking S} : ulamDist π σ = 0 ↔ π = σ := by
  refine ⟨fun h => ?_, fun h => h ▸ ulamDist_self π⟩
  have hle : S.card ≤ lcsLength π.toList σ.toList := Nat.sub_eq_zero_iff_le.mp h
  have heq : lcsLength π.toList σ.toList = S.card :=
    le_antisymm (lcsLength_toList_le_card π σ) hle
  obtain ⟨hπ, hσ, hlen⟩ := lcs_spec π.toList σ.toList
  have hlπ := hπ.eq_of_length (hlen.trans (heq.trans π.length_toList.symm))
  have hlσ := hσ.eq_of_length (hlen.trans (heq.trans σ.length_toList.symm))
  exact Ranking.ext (hlπ.symm.trans hlσ)

/-- Two times the Ulam distance equals the insertion-deletion edit distance. -/
theorem two_mul_ulamDist_eq_editDist_indel (π σ : Ranking S) :
    2 * ulamDist π σ = indelEditDist π.toList σ.toList := by
  have hindel := indelEditDist_add_two_mul_lcsLength π.toList σ.toList
  have hadd := ulamDist_add_lcsLength π σ
  rw [π.length_toList, σ.length_toList] at hindel
  omega

/-- Embedding invariance of `ulamDist`. -/
@[simp]
theorem ulamDist_mapEmbedding (f : α ↪ β) (π σ : Ranking S) :
    ulamDist (π.mapEmbedding f) (σ.mapEmbedding f) = ulamDist π σ := by
  simp only [ulamDist, Finset.card_map, mapEmbedding_toList, lcsLength_map_injective f.injective]

omit [DecidableEq α] in
private lemma sublist_of_sublist_nodup {y w v : List α} (hy : y.Nodup)
    (hw : w <+ y) (hv : v <+ y) (hmem : ∀ a ∈ w, a ∈ v) : w <+ v := by
  induction y generalizing w v with
  | nil =>
    rw [List.sublist_nil.mp hw]
    exact List.nil_sublist v
  | cons b ys ih =>
    obtain ⟨hbys, hys⟩ := List.nodup_cons.mp hy
    rcases List.sublist_cons_iff.mp hw with hw' | ⟨w', rfl, hw'⟩
    · rcases List.sublist_cons_iff.mp hv with hv' | ⟨v', rfl, hv'⟩
      · exact ih hys hw' hv' hmem
      · refine (ih hys hw' hv' fun a ha => ?_).cons b
        rcases List.mem_cons.mp (hmem a ha) with rfl | hav
        · exact False.elim (hbys (hw'.subset ha))
        · exact hav
    · rcases List.sublist_cons_iff.mp hv with hv' | ⟨v', rfl, hv'⟩
      · exact False.elim (hbys (hv'.subset (hmem b List.mem_cons_self)))
      · refine (ih hys hw' hv' fun a ha => ?_).cons_cons b
        rcases List.mem_cons.mp (hmem a (List.mem_cons_of_mem _ ha)) with rfl | hav
        · exact False.elim (hbys (hw'.subset ha))
        · exact hav

/-- **Triangle Inequality for Ulam Distance**: for any three rankings `π, σ, ρ : Ranking S`,
`ulamDist π ρ ≤ ulamDist π σ + ulamDist σ ρ`. -/
theorem ulamDist_triangle (π σ ρ : Ranking S) :
    ulamDist π ρ ≤ ulamDist π σ + ulamDist σ ρ := by
  obtain ⟨huπ, huσ, hulen⟩ := lcs_spec π.toList σ.toList
  obtain ⟨hvσ, hvρ, hvlen⟩ := lcs_spec σ.toList ρ.toList
  set u := lcs π.toList σ.toList
  set v := lcs σ.toList ρ.toList
  let w := u.filter (· ∈ v)
  have hwπ : w <+ π.toList := List.filter_sublist.trans huπ
  have hwv : w <+ v := sublist_of_sublist_nodup σ.nodup (List.filter_sublist.trans huσ) hvσ
    fun a ha => decide_eq_true_eq.mp (List.mem_filter.mp ha).2
  have hw_le : w.length ≤ lcsLength π.toList ρ.toList :=
    length_le_lcsLength hwπ (hwv.trans hvρ)
  have hu_nodup : u.Nodup := σ.nodup.sublist huσ
  have hv_nodup : v.Nodup := σ.nodup.sublist hvσ
  have hw_nodup : w.Nodup := hu_nodup.filter _
  have hw_finset : w.toFinset = u.toFinset ∩ v.toFinset := by
    ext a
    simp [w]
  have hunion_sub : u.toFinset ∪ v.toFinset ⊆ S := by
    intro a ha
    rcases Finset.mem_union.mp ha with hau | hav
    · exact (σ.mem_iff a).mp (huσ.subset (List.mem_toFinset.mp hau))
    · exact (σ.mem_iff a).mp (hvσ.subset (List.mem_toFinset.mp hav))
  have hcard_ie := Finset.card_union_add_card_inter u.toFinset v.toFinset
  have hcard_union : (u.toFinset ∪ v.toFinset).card ≤ S.card := Finset.card_le_card hunion_sub
  rw [← hw_finset, List.toFinset_card_of_nodup hw_nodup,
    List.toFinset_card_of_nodup hu_nodup, List.toFinset_card_of_nodup hv_nodup,
    hulen, hvlen] at hcard_ie
  have h1 := lcsLength_toList_le_card π σ
  have h2 := lcsLength_toList_le_card σ ρ
  have h3 := lcsLength_toList_le_card π ρ
  simp only [ulamDist]
  omega

/-- Canonical `MetricSpace` structure on `Ranking S` induced by `ulamDist`. -/
instance instMetricSpace : MetricSpace (Ranking S) where
  dist π σ := (ulamDist π σ : ℝ)
  dist_self π := by simp
  dist_comm π σ := by simp [ulamDist_comm]
  dist_triangle π σ ρ := by exact_mod_cast ulamDist_triangle π σ ρ
  edist_dist π σ := by simp [ENNReal.ofReal_natCast]
  eq_of_dist_eq_zero {π σ} h := ulamDist_eq_zero_iff.mp (by exact_mod_cast h)

@[simp]
theorem dist_eq_ulamDist (π σ : Ranking S) : dist π σ = (ulamDist π σ : ℝ) := rfl

end UlamMetric

/-! ### 4. Two-Ranking LCS Optimization, Common Block Order, and Subset Lipschitz Bounds -/

section TwoRankingScore

variable {α : Type*} [DecidableEq α] {S V : Finset α}

private lemma mem_foldr_union {ι : Type*} (l : List ι) (f : ι → Finset α) (x : α) :
    x ∈ l.foldr (fun i acc => f i ∪ acc) ∅ ↔ ∃ i ∈ l, x ∈ f i := by
  induction l with
  | nil => simp
  | cons i bs ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
    exact ⟨fun h => h.elim (fun hx => ⟨i, Or.inl rfl, hx⟩)
        (fun ⟨j, hj, hx⟩ => ⟨j, Or.inr hj, hx⟩),
      fun ⟨j, hj, hx⟩ => hj.elim (fun hji => Or.inl (hji ▸ hx))
        (fun hjbs => Or.inr ⟨j, hjbs, hx⟩)⟩

/-- Maximum sum of LCS lengths of a candidate ranking `τ : Ranking S` against two fixed rankings
`π, σ : Ranking S`. -/
noncomputable def twoRankingScore (π σ : Ranking S) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty fun τ : Ranking S =>
    lcsLength τ.toList π.toList + lcsLength τ.toList σ.toList

theorem le_twoRankingScore (π σ τ : Ranking S) :
    lcsLength τ.toList π.toList + lcsLength τ.toList σ.toList ≤ twoRankingScore π σ :=
  Finset.le_sup' (fun ρ : Ranking S => lcsLength ρ.toList π.toList + lcsLength ρ.toList σ.toList)
    (Finset.mem_univ τ)

theorem exists_eq_twoRankingScore (π σ : Ranking S) :
    ∃ τ : Ranking S,
      lcsLength τ.toList π.toList + lcsLength τ.toList σ.toList = twoRankingScore π σ := by
  obtain ⟨τ, _, hτ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun ρ : Ranking S => lcsLength ρ.toList π.toList + lcsLength ρ.toList σ.toList
  exact ⟨τ, hτ.symm⟩

/-- **Two-Ranking Score Identity**: for any two rankings `π, σ : Ranking S`, the maximum over
`τ : Ranking S` of `LCS(τ, π) + LCS(τ, σ)` equals `|S| + LCS(π, σ)`. -/
theorem twoRankingScore_eq_card_add_lcsLength (π σ : Ranking S) :
    twoRankingScore π σ = S.card + lcsLength π.toList σ.toList := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun τ _ => ?_
    have htri := ulamDist_triangle π τ σ
    have h1 := lcsLength_toList_le_card τ π
    have h2 := lcsLength_toList_le_card τ σ
    have h3 := lcsLength_toList_le_card π σ
    rw [ulamDist_comm π τ] at htri
    simp only [ulamDist] at htri
    omega
  · have hatt := le_twoRankingScore π σ π
    simpa only [lcsLength_self, length_toList] using hatt

/-- `IsGreatest` formulation of the two-ranking LCS identity. -/
theorem isGreatest_lcsLength_add_lcsLength (π σ : Ranking S) :
    IsGreatest
      {k : ℕ | ∃ τ : Ranking S,
        lcsLength τ.toList π.toList + lcsLength τ.toList σ.toList = k}
      (S.card + lcsLength π.toList σ.toList) := by
  rw [← twoRankingScore_eq_card_add_lcsLength]
  refine ⟨exists_eq_twoRankingScore π σ, ?_⟩
  rintro _ ⟨τ, rfl⟩
  exact le_twoRankingScore π σ τ

/-- **Common Block Order Decomposition**: when `V` is partitioned into pairwise-disjoint blocks
`B i` (`i ∈ blocks`) and both `Q₁` and `Q₂` visit those blocks in the same order `blocks`, the
two-ranking subset score over `S ⊆ V` decomposes into the sum of independent blockwise scores. -/
theorem max_sum_lcsLength_commonBlockOrder {ι : Type*} (blocks : List ι)
    (B : ι → Finset α)
    (hdisj : blocks.Pairwise fun i j => Disjoint (B i) (B j))
    (Q₁ Q₂ : ∀ i, Ranking (B i))
    {S : Finset α}
    (hS : S ⊆ blocks.foldr (fun i acc => B i ∪ acc) ∅) :
    twoRankingScore
      ((flatMapBlocks blocks B hdisj Q₁).restrictSubset hS)
      ((flatMapBlocks blocks B hdisj Q₂).restrictSubset hS) =
      (blocks.map fun i =>
        twoRankingScore ((Q₁ i).restrict (S ∩ B i)) ((Q₂ i).restrict (S ∩ B i))).sum := by
  set R₁ := (flatMapBlocks blocks B hdisj Q₁).restrictSubset hS
  set R₂ := (flatMapBlocks blocks B hdisj Q₂).restrictSubset hS
  have hfilter_flat (Q : ∀ i, Ranking (B i)) :
      ((flatMapBlocks blocks B hdisj Q).restrictSubset hS).toList =
        blocks.flatMap fun i => ((Q i).restrict (S ∩ B i)).toList := by
    simp only [restrictSubset_toList, flatMapBlocks_toList, List.filter_flatMap, restrict_toList]
    refine List.flatMap_congr fun i _ => List.filter_congr fun x hx => ?_
    have hxB : x ∈ B i := ((Q i).mem_iff x).mp hx
    simp [hxB]
  have hpair_sub : blocks.Pairwise fun i j => Disjoint (B i ∩ (S ∩ B i)) (B j ∩ (S ∩ B j)) :=
    hdisj.imp fun {i j} hij => hij.mono inter_subset_left inter_subset_left
  have hfold_eq : blocks.foldr (fun i acc => (B i ∩ (S ∩ B i)) ∪ acc) ∅ = S := by
    ext x
    rw [mem_foldr_union]
    refine ⟨fun ⟨i, _, hx⟩ => (Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).1, fun hxS => ?_⟩
    obtain ⟨i, hi, hxB⟩ := (mem_foldr_union blocks B x).mp (hS hxS)
    exact ⟨i, hi, Finset.mem_inter.mpr ⟨hxB, Finset.mem_inter.mpr ⟨hxS, hxB⟩⟩⟩
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun τ _ => ?_
    have hsort_le (Q : ∀ i, Ranking (B i)) :
        lcsLength τ.toList ((flatMapBlocks blocks B hdisj Q).restrictSubset hS).toList ≤
          (blocks.map fun i =>
            lcsLength (τ.toList.filter (· ∈ B i)) ((Q i).restrict (S ∩ B i)).toList).sum := by
      rw [hfilter_flat Q]
      refine (lcsLength_le_flatMap_filter blocks (fun i x => decide (x ∈ B i))
        (fun i => ((Q i).restrict (S ∩ B i)).toList)
        (fun i _ x hx => decide_eq_true
          (Finset.mem_inter.mp (((Q i).restrict (S ∩ B i)).mem_iff x |>.mp hx)).1)
        τ.toList).trans_eq ?_
      refine lcsLength_flatMap_of_pairwiseDisjoint blocks
        (fun i => τ.toList.filter (· ∈ B i))
        (fun i => ((Q i).restrict (S ∩ B i)).toList) ?_
      refine hdisj.imp fun {i j} hij => ⟨fun a ha hay => ?_, fun b hb hbx => ?_⟩
      · have haB : a ∈ B i := decide_eq_true_eq.mp (List.mem_filter.mp ha).2
        have haBj : a ∈ B j :=
          (Finset.mem_inter.mp (((Q j).restrict (S ∩ B j)).mem_iff a |>.mp hay)).1
        exact Finset.disjoint_left.mp hij haB haBj
      · have hbB : b ∈ B i :=
          (Finset.mem_inter.mp (((Q i).restrict (S ∩ B i)).mem_iff b |>.mp hb)).1
        have hbBj : b ∈ B j := decide_eq_true_eq.mp (List.mem_filter.mp hbx).2
        exact Finset.disjoint_left.mp hij hbB hbBj
    calc lcsLength τ.toList R₁.toList + lcsLength τ.toList R₂.toList
        ≤ (blocks.map fun i =>
            lcsLength (τ.toList.filter (· ∈ B i)) ((Q₁ i).restrict (S ∩ B i)).toList).sum +
          (blocks.map fun i =>
            lcsLength (τ.toList.filter (· ∈ B i)) ((Q₂ i).restrict (S ∩ B i)).toList).sum :=
          Nat.add_le_add (hsort_le Q₁) (hsort_le Q₂)
      _ = (blocks.map fun i =>
            lcsLength (τ.toList.filter (· ∈ B i)) ((Q₁ i).restrict (S ∩ B i)).toList +
            lcsLength (τ.toList.filter (· ∈ B i)) ((Q₂ i).restrict (S ∩ B i)).toList).sum := by
          rw [← List.sum_map_add]
      _ ≤ (blocks.map fun i =>
            twoRankingScore ((Q₁ i).restrict (S ∩ B i)) ((Q₂ i).restrict (S ∩ B i))).sum := by
          refine List.sum_le_sum fun i _ => ?_
          let τi : Ranking (B i ∩ (S ∩ B i)) :=
            { toList := τ.toList.filter (· ∈ B i)
              nodup := τ.nodup.filter _
              mem_iff := fun x => by
                simp only [List.mem_filter, decide_eq_true_eq, τ.mem_iff, Finset.mem_inter]
                tauto }
          exact le_twoRankingScore ((Q₁ i).restrict (S ∩ B i)) ((Q₂ i).restrict (S ∩ B i)) τi
  · choose τOpt hτOpt using fun i =>
      exists_eq_twoRankingScore ((Q₁ i).restrict (S ∩ B i)) ((Q₂ i).restrict (S ∩ B i))
    let τStar : Ranking S :=
      castSet hfold_eq (flatMapBlocks blocks (fun i => B i ∩ (S ∩ B i)) hpair_sub τOpt)
    have hstar_eq (Q : ∀ i, Ranking (B i)) :
        lcsLength τStar.toList ((flatMapBlocks blocks B hdisj Q).restrictSubset hS).toList =
          (blocks.map fun i =>
            lcsLength (τOpt i).toList ((Q i).restrict (S ∩ B i)).toList).sum := by
      rw [hfilter_flat Q]
      simp only [τStar, castSet_toList, flatMapBlocks_toList]
      refine lcsLength_flatMap_of_pairwiseDisjoint blocks
        (fun i => (τOpt i).toList)
        (fun i => ((Q i).restrict (S ∩ B i)).toList) ?_
      refine hdisj.imp fun {i j} hij => ⟨fun a ha hay => ?_, fun b hb hbx => ?_⟩
      · exact Finset.disjoint_left.mp hij
          (Finset.mem_inter.mp (((τOpt i).mem_iff a).mp ha)).1
          (Finset.mem_inter.mp (((Q j).restrict (S ∩ B j)).mem_iff a |>.mp hay)).1
      · exact Finset.disjoint_left.mp hij
          (Finset.mem_inter.mp (((Q i).restrict (S ∩ B i)).mem_iff b |>.mp hb)).1
          (Finset.mem_inter.mp (((τOpt j).mem_iff b).mp hbx)).1
    calc (blocks.map fun i =>
          twoRankingScore ((Q₁ i).restrict (S ∩ B i)) ((Q₂ i).restrict (S ∩ B i))).sum
        = (blocks.map fun i =>
            lcsLength (τOpt i).toList ((Q₁ i).restrict (S ∩ B i)).toList +
            lcsLength (τOpt i).toList ((Q₂ i).restrict (S ∩ B i)).toList).sum := by
          simp_rw [hτOpt]
      _ = lcsLength τStar.toList R₁.toList + lcsLength τStar.toList R₂.toList := by
          rw [List.sum_map_add, ← hstar_eq Q₁, ← hstar_eq Q₂]
      _ ≤ twoRankingScore R₁ R₂ := le_twoRankingScore R₁ R₂ τStar

/-- Restricted two-ranking score `h(T)` of a subset `T : Finset α` with respect to two ambient
rankings `π, σ : Ranking V`. -/
noncomputable def subsetPairScore (π σ : Ranking V) (T : Finset α) : ℕ :=
  twoRankingScore (π.restrict T) (σ.restrict T)

theorem subsetPairScore_eq (π σ : Ranking V) (T : Finset α) :
    subsetPairScore π σ T =
      (V ∩ T).card + lcsLength (π.toList.filter (· ∈ T)) (σ.toList.filter (· ∈ T)) := by
  simp [subsetPairScore, twoRankingScore_eq_card_add_lcsLength]

private lemma length_le_length_filter_ne_add_one {l : List α} (hl : l.Nodup) (x : α) :
    l.length ≤ (l.filter (· != x)).length + 1 := by
  induction l with
  | nil => simp
  | cons a as ih =>
    obtain ⟨haas, has⟩ := List.nodup_cons.mp hl
    by_cases hax : a = x
    · subst hax
      have hfilt : as.filter (· != a) = as :=
        List.filter_eq_self.mpr fun b hb => bne_iff_ne.mpr fun hba => haas (hba ▸ hb)
      simp [hfilt]
    · simp only [List.filter_cons, bne_iff_ne.mpr hax, ↓reduceIte, List.length_cons]
      have := ih has
      omega

/-- Inserting a fresh element `x ∈ V \ U` increases `subsetPairScore π σ` by either `1` or `2`. -/
theorem subsetPairScore_insert_bounds (π σ : Ranking V) {U : Finset α} (hU : U ⊆ V)
    {x : α} (hxV : x ∈ V) (hxU : x ∉ U) :
    subsetPairScore π σ U + 1 ≤ subsetPairScore π σ (insert x U) ∧
      subsetPairScore π σ (insert x U) ≤ subsetPairScore π σ U + 2 := by
  rw [subsetPairScore_eq, subsetPairScore_eq]
  have hinterU : V ∩ U = U := Finset.inter_eq_right.mpr hU
  have hinterIns : V ∩ insert x U = insert x U :=
    Finset.inter_eq_right.mpr (Finset.insert_subset_iff.mpr ⟨hxV, hU⟩)
  rw [hinterU, hinterIns, Finset.card_insert_of_notMem hxU]
  have hsub_filter (l : List α) : l.filter (· ∈ U) <+ l.filter (· ∈ insert x U) := by
    have hcomp : l.filter (· ∈ U) = (l.filter (· ∈ insert x U)).filter (· ∈ U) := by
      rw [List.filter_filter]
      refine List.filter_congr fun a _ => ?_
      by_cases ha : a ∈ U <;> simp [ha]
    rw [hcomp]
    exact List.filter_sublist
  have hmono : lcsLength (π.toList.filter (· ∈ U)) (σ.toList.filter (· ∈ U)) ≤
      lcsLength (π.toList.filter (· ∈ insert x U)) (σ.toList.filter (· ∈ insert x U)) :=
    (lcsLength_mono_left (hsub_filter π.toList) _).trans
      (lcsLength_mono_right _ (hsub_filter σ.toList))
  have hub : lcsLength (π.toList.filter (· ∈ insert x U)) (σ.toList.filter (· ∈ insert x U)) ≤
      lcsLength (π.toList.filter (· ∈ U)) (σ.toList.filter (· ∈ U)) + 1 := by
    obtain ⟨hz1, hz2, hlen⟩ :=
      lcs_spec (π.toList.filter (· ∈ insert x U)) (σ.toList.filter (· ∈ insert x U))
    set z := lcs (π.toList.filter (· ∈ insert x U)) (σ.toList.filter (· ∈ insert x U))
    have hz_nodup : z.Nodup := (π.nodup.filter _).sublist hz1
    have hfilt_sub (l : List α) (hz : z <+ l.filter (· ∈ insert x U)) :
        z.filter (· != x) <+ l.filter (· ∈ U) := by
      have h1 : z.filter (· != x) <+ (l.filter (· ∈ insert x U)).filter (· != x) :=
        hz.filter (· != x)
      have h2 : (l.filter (· ∈ insert x U)).filter (· != x) = l.filter (· ∈ U) := by
        rw [List.filter_filter]
        refine List.filter_congr fun a _ => ?_
        by_cases hax : a = x
        · subst hax; simp [hxU]
        · simp [bne_iff_ne.mpr hax, hax]
      rwa [h2] at h1
    have hle := length_le_lcsLength (hfilt_sub π.toList hz1) (hfilt_sub σ.toList hz2)
    have hzlen := length_le_length_filter_ne_add_one hz_nodup x
    omega
  omega

private lemma subsetPairScore_union_bounds (π σ : Ranking V) {U D : Finset α}
    (hU : U ⊆ V) (hD : D ⊆ V) (hdisj : Disjoint U D) :
    subsetPairScore π σ U + D.card ≤ subsetPairScore π σ (U ∪ D) ∧
      subsetPairScore π σ (U ∪ D) ≤ subsetPairScore π σ U + 2 * D.card := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert x D hxD ih =>
    have hxV : x ∈ V := hD (Finset.mem_insert_self x D)
    have hD' : D ⊆ V := (Finset.subset_insert x D).trans hD
    have hdisj' : Disjoint U D := hdisj.mono_right (Finset.subset_insert x D)
    have hxU : x ∉ U := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self x D)
    have hxUD : x ∉ U ∪ D := by simp [hxU, hxD]
    obtain ⟨ih1, ih2⟩ := ih hD' hdisj'
    have hUD_sub : U ∪ D ⊆ V := Finset.union_subset hU hD'
    obtain ⟨hb1, hb2⟩ := subsetPairScore_insert_bounds π σ hUD_sub hxV hxUD
    rw [Finset.union_insert, Finset.card_insert_of_notMem hxD]
    omega

/-- **Lipschitz Replacement Bound**: for any `A, B ⊆ V` and any two rankings `π, σ : Ranking V`,
`subsetPairScore π σ B - subsetPairScore π σ A ≤ 2 * |B \ A| - |A \ B|`. -/
theorem subsetPairScore_sub_le (π σ : Ranking V) {A B : Finset α} (hA : A ⊆ V) (hB : B ⊆ V) :
    (subsetPairScore π σ B : ℤ) - (subsetPairScore π σ A : ℤ) ≤
      2 * ((B \ A).card : ℤ) - ((A \ B).card : ℤ) := by
  have hAB_sub : A ∩ B ⊆ V := inter_subset_left.trans hA
  have hBA_eq : (A ∩ B) ∪ (B \ A) = B := by
    ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have hAB_eq : (A ∩ B) ∪ (A \ B) = A := by
    ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have hdisjB : Disjoint (A ∩ B) (B \ A) :=
    disjoint_left.mpr fun x hxAB hxBA => (mem_sdiff.mp hxBA).2 (mem_inter.mp hxAB).1
  have hdisjA : Disjoint (A ∩ B) (A \ B) :=
    disjoint_left.mpr fun x hxAB hxAB' => (mem_sdiff.mp hxAB').2 (mem_inter.mp hxAB).2
  have hB_upper := (subsetPairScore_union_bounds π σ hAB_sub (sdiff_subset.trans hB) hdisjB).2
  have hA_lower := (subsetPairScore_union_bounds π σ hAB_sub (sdiff_subset.trans hA) hdisjA).1
  rw [hBA_eq] at hB_upper
  rw [hAB_eq] at hA_lower
  omega

end TwoRankingScore

/-! ### 5. Rank Aggregation Objectives and Cyclic Block Median-to-Center Duality -/

section RankAggregation

variable {α : Type*} [DecidableEq α] {S : Finset α}

/-- Total Ulam distance from candidate ranking `σ` to the list `insts` of input rankings. -/
def medianCost (insts : List (Ranking S)) (σ : Ranking S) : ℕ :=
  (insts.map (ulamDist σ)).sum

@[simp]
theorem medianCost_nil (σ : Ranking S) : medianCost [] σ = 0 := by
  unfold medianCost; rfl

@[simp]
theorem medianCost_cons (π : Ranking S) (insts : List (Ranking S)) (σ : Ranking S) :
    medianCost (π :: insts) σ = ulamDist σ π + medianCost insts σ := by
  simp [medianCost]

/-- Optimal **Ulam median** cost `min_{σ ∈ Ranking S} medianCost insts σ`. -/
noncomputable def optMedian (insts : List (Ranking S)) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (medianCost insts)

theorem optMedian_le (insts : List (Ranking S)) (σ : Ranking S) :
    optMedian insts ≤ medianCost insts σ :=
  Finset.inf'_le (medianCost insts) (Finset.mem_univ σ)

theorem exists_eq_optMedian (insts : List (Ranking S)) :
    ∃ σ : Ranking S, medianCost insts σ = optMedian insts := by
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (medianCost insts)
  exact ⟨σ, hσ.symm⟩

/-- Maximum Ulam distance (radius) from candidate ranking `σ` to the list `insts` of input
rankings. -/
def centerRadius (insts : List (Ranking S)) (σ : Ranking S) : ℕ :=
  (insts.map (ulamDist σ)).foldr max 0

@[simp]
theorem centerRadius_nil (σ : Ranking S) : centerRadius [] σ = 0 := by
  unfold centerRadius; rfl

@[simp]
theorem centerRadius_cons (π : Ranking S) (insts : List (Ranking S)) (σ : Ranking S) :
    centerRadius (π :: insts) σ = max (ulamDist σ π) (centerRadius insts σ) := by
  simp [centerRadius]

@[simp]
theorem centerRadius_mapEmbedding {β : Type*} [DecidableEq β] (f : α ↪ β)
    (insts : List (Ranking S)) (σ : Ranking S) :
    centerRadius (insts.map (mapEmbedding f)) (σ.mapEmbedding f) = centerRadius insts σ := by
  induction insts with
  | nil => simp
  | cons π ps ih => simp [ih]

/-- Optimal **Ulam center** radius `min_{σ ∈ Ranking S} centerRadius insts σ`. -/
noncomputable def optCenter (insts : List (Ranking S)) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (centerRadius insts)

theorem optCenter_le (insts : List (Ranking S)) (σ : Ranking S) :
    optCenter insts ≤ centerRadius insts σ :=
  Finset.inf'_le (centerRadius insts) (Finset.mem_univ σ)

theorem exists_eq_optCenter (insts : List (Ranking S)) :
    ∃ σ : Ranking S, centerRadius insts σ = optCenter insts := by
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (centerRadius insts)
  exact ⟨σ, hσ.symm⟩

theorem ulamDist_le_centerRadius {insts : List (Ranking S)} (σ : Ranking S) {π : Ranking S}
    (hπ : π ∈ insts) : ulamDist σ π ≤ centerRadius insts σ := by
  induction insts with
  | nil => nomatch hπ
  | cons p ps ih =>
    simp only [centerRadius, List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hπ with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

theorem centerRadius_le_iff {insts : List (Ranking S)} {σ : Ranking S} {R : ℕ} :
    centerRadius insts σ ≤ R ↔ ∀ π ∈ insts, ulamDist σ π ≤ R := by
  induction insts with
  | nil => simp [centerRadius]
  | cons p ps ih =>
    simp only [centerRadius, List.map_cons, List.foldr_cons, max_le_iff, List.forall_mem_cons]
    exact and_congr_right fun _ => ih

omit [DecidableEq α] in
/-- Tag a ranking `π : Ranking S` into the `i`-th disjoint alphabet copy `{i} ×ˢ S`. -/
def tagCopy {m : ℕ} (i : Fin m) (π : Ranking S) :
    Ranking (({i} : Finset (Fin m)) ×ˢ S) where
  toList := π.toList.map fun x => (i, x)
  nodup := π.nodup.map fun _ _ h => (Prod.mk.inj h).2
  mem_iff := fun ⟨j, x⟩ => by
    simp only [List.mem_map, π.mem_iff, Prod.mk.injEq, Finset.mem_product, Finset.mem_singleton]
    exact ⟨fun ⟨a, ha, hij, hax⟩ => ⟨hij.symm, hax ▸ ha⟩,
      fun ⟨hji, hx⟩ => ⟨x, hx, hji.symm, rfl⟩⟩

omit [DecidableEq α] in
@[simp]
theorem tagCopy_toList {m : ℕ} (i : Fin m) (π : Ranking S) :
    (tagCopy i π).toList = π.toList.map (fun x => (i, x)) := by
  unfold tagCopy; rfl

private lemma foldr_product_finRange (m : ℕ) (S : Finset α) :
    (List.finRange m).foldr (fun i acc => (({i} : Finset (Fin m)) ×ˢ S) ∪ acc) ∅ =
      (Finset.univ : Finset (Fin m)) ×ˢ S := by
  ext ⟨i, x⟩
  rw [mem_foldr_union]
  simp only [List.mem_finRange, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ,
    true_and]
  exact ⟨fun ⟨_, _, hx⟩ => hx, fun hx => ⟨i, rfl, hx⟩⟩

omit [DecidableEq α] in
private lemma pairwise_disjoint_copies (m : ℕ) (S : Finset α) :
    (List.finRange m).Pairwise fun i j =>
      Disjoint (({i} : Finset (Fin m)) ×ˢ S) (({j} : Finset (Fin m)) ×ˢ S) :=
  (List.nodup_finRange m).pairwise_of_forall_ne fun _ _ _ _ hij =>
    Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 =>
      hij (((Finset.mem_singleton.mp (Finset.mem_product.mp h1).1).symm).trans
        (Finset.mem_singleton.mp (Finset.mem_product.mp h2).1))

/-- Concatenate `m` rankings `ρ : Fin m → Ranking S` across the common block order
`({0} ×ˢ S), …, ({m - 1} ×ˢ S)` on `Fin m × α`. -/
def concatCopies {m : ℕ} (ρ : Fin m → Ranking S) :
    Ranking ((Finset.univ : Finset (Fin m)) ×ˢ S) :=
  castSet (foldr_product_finRange m S)
    (flatMapBlocks (List.finRange m) (fun i => ({i} : Finset (Fin m)) ×ˢ S)
      (pairwise_disjoint_copies m S) fun i => tagCopy i (ρ i))

@[simp]
theorem concatCopies_toList {m : ℕ} (ρ : Fin m → Ranking S) :
    (concatCopies ρ).toList = (List.finRange m).flatMap fun i => (tagCopy i (ρ i)).toList := by
  unfold concatCopies; simp

omit [DecidableEq α] in
private lemma nodup_map_snd_of_fst_eq {m : ℕ} (i : Fin m) :
    ∀ {l : List (Fin m × α)}, l.Nodup → (∀ p ∈ l, p.1 = i) → (l.map Prod.snd).Nodup
  | [], _, _ => List.nodup_nil
  | ⟨j, x⟩ :: ps, hl, hall => by
    obtain ⟨hnotmem, hps⟩ := List.nodup_cons.mp hl
    simp only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists]
    refine ⟨fun ⟨k, y, hmem, hyx⟩ => ?_,
      nodup_map_snd_of_fst_eq i hps fun p hp => hall p (List.mem_cons_of_mem _ hp)⟩
    have hj : j = i := hall (j, x) List.mem_cons_self
    have hk : k = i := hall (k, y) (List.mem_cons_of_mem _ hmem)
    exact hnotmem (hj ▸ hk ▸ hyx ▸ hmem)

omit [DecidableEq α] in
/-- Extract the `i`-th block ranking of `S` from any ranking `τ` of `Fin m × S` by restricting to
copy `i` and projecting to `α`. -/
def extractCopy {m : ℕ} (τ : Ranking ((Finset.univ : Finset (Fin m)) ×ˢ S)) (i : Fin m) :
    Ranking S where
  toList := (τ.toList.filter fun p => decide (p.1 = i)).map Prod.snd
  nodup := nodup_map_snd_of_fst_eq i (τ.nodup.filter _) fun _ hp =>
    decide_eq_true_eq.mp (List.mem_filter.mp hp).2
  mem_iff x := by
    simp only [List.mem_map, List.mem_filter, τ.mem_iff, Finset.mem_product, Finset.mem_univ,
      true_and, decide_eq_true_eq, Prod.exists]
    exact ⟨fun ⟨_, _, ⟨hy, _⟩, hyx⟩ => hyx ▸ hy, fun hx => ⟨i, x, ⟨hx, rfl⟩, rfl⟩⟩

omit [DecidableEq α] in
@[simp]
theorem extractCopy_toList {m : ℕ} (τ : Ranking ((Finset.univ : Finset (Fin m)) ×ˢ S))
    (i : Fin m) :
    (extractCopy τ i).toList = (τ.toList.filter fun p => decide (p.1 = i)).map Prod.snd := by
  unfold extractCopy; rfl

/-- **Cyclic Block Center Instance**: given `insts : List (Ranking S)` of length `m`, construct
`m` rankings of `Fin m × S` whose `j`-th ranking places `insts[(j + i) % m]` in block `i`. -/
def cyclicCenterInstance (insts : List (Ranking S)) :
    List (Ranking ((Finset.univ : Finset (Fin insts.length)) ×ˢ S)) :=
  (List.finRange insts.length).map fun j =>
    concatCopies fun i =>
      insts[(j.val + i.val) % insts.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by
        have := j.isLt; omega))

theorem length_cyclicCenterInstance (insts : List (Ranking S)) :
    (cyclicCenterInstance insts).length = insts.length := by
  simp [cyclicCenterInstance]

theorem getElem_cyclicCenterInstance (insts : List (Ranking S)) (j : ℕ)
    (hj : j < (cyclicCenterInstance insts).length) :
    (cyclicCenterInstance insts)[j]'hj =
      concatCopies fun i =>
        insts[(j + i.val) % insts.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by
          rw [length_cyclicCenterInstance] at hj; omega)) := by
  simp [cyclicCenterInstance]

/-- Exact Ulam distance between two block-aligned rankings `concatCopies ρ` and `concatCopies π`. -/
theorem ulamDist_concatCopies {m : ℕ} (ρ π : Fin m → Ranking S) :
    ulamDist (concatCopies ρ) (concatCopies π) =
      ((List.finRange m).map fun i => ulamDist (ρ i) (π i)).sum := by
  have hlcs : lcsLength (concatCopies ρ).toList (concatCopies π).toList =
      ((List.finRange m).map fun i => lcsLength (ρ i).toList (π i).toList).sum := by
    simp only [concatCopies_toList]
    rw [lcsLength_flatMap_of_pairwiseDisjoint (List.finRange m)
      (fun i => (tagCopy i (ρ i)).toList) (fun i => (tagCopy i (π i)).toList)]
    · refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
      rw [tagCopy_toList, tagCopy_toList]
      exact lcsLength_map_injective (fun _ _ h => (Prod.mk.inj h).2) (ρ i).toList (π i).toList
    · refine (pairwise_disjoint_copies m S).imp fun {i j} hij => ⟨fun a ha hay => ?_,
        fun b hb hbx => ?_⟩
      · exact Finset.disjoint_left.mp hij (((tagCopy i (ρ i)).mem_iff a).mp ha)
          (((tagCopy j (π j)).mem_iff a).mp hay)
      · exact Finset.disjoint_left.mp hij (((tagCopy i (π i)).mem_iff b).mp hb)
          (((tagCopy j (ρ j)).mem_iff b).mp hbx)
  have hcard : ((Finset.univ : Finset (Fin m)) ×ˢ S).card =
      ((List.finRange m).map fun _ : Fin m => S.card).sum := by
    simp
  have hsum_add : ((List.finRange m).map fun i => ulamDist (ρ i) (π i)).sum +
      ((List.finRange m).map fun i => lcsLength (ρ i).toList (π i).toList).sum =
      ((List.finRange m).map fun _ : Fin m => S.card).sum := by
    rw [← List.sum_map_add]
    exact congrArg List.sum (List.map_congr_left fun i _ => ulamDist_add_lcsLength (ρ i) (π i))
  simp only [ulamDist] at *
  omega

/-- Stable block-sorting `concatCopies (extractCopy τ)` never increases Ulam distance to any
block-aligned ranking `concatCopies π`. -/
theorem ulamDist_concatCopies_extractCopy_le {m : ℕ}
    (τ : Ranking ((Finset.univ : Finset (Fin m)) ×ˢ S)) (π : Fin m → Ranking S) :
    ulamDist (concatCopies (extractCopy τ)) (concatCopies π) ≤ ulamDist τ (concatCopies π) := by
  have hsort_eq : (concatCopies (extractCopy τ)).toList =
      (List.finRange m).flatMap fun i => τ.toList.filter fun p => decide (p.1 = i) := by
    simp only [concatCopies_toList, tagCopy_toList, extractCopy_toList, List.map_map]
    refine List.flatMap_congr fun i _ => ?_
    calc List.map ((fun x => (i, x)) ∘ Prod.snd) (τ.toList.filter fun p => decide (p.1 = i))
        = List.map id (τ.toList.filter fun p => decide (p.1 = i)) :=
          List.map_congr_left fun ⟨j, x⟩ hmem => by
            have hj : j = i := decide_eq_true_eq.mp (List.mem_filter.mp hmem).2
            simp [hj]
      _ = τ.toList.filter fun p => decide (p.1 = i) := List.map_id _
  have hlcs_le : lcsLength τ.toList (concatCopies π).toList ≤
      lcsLength (concatCopies (extractCopy τ)).toList (concatCopies π).toList := by
    rw [hsort_eq, concatCopies_toList]
    exact lcsLength_le_flatMap_filter (List.finRange m) (fun i p => decide (p.1 = i))
      (fun i => (tagCopy i (π i)).toList)
      (fun i _ ⟨j, x⟩ hmem => by
        have := ((tagCopy i (π i)).mem_iff (j, x)).mp hmem
        simp only [Finset.mem_product, Finset.mem_singleton] at this
        exact decide_eq_true this.1)
      τ.toList
  simp only [ulamDist]
  omega

omit [DecidableEq α] in
private lemma sum_map_finRange_eq {n : ℕ} (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  have huniv : (Finset.univ : Finset (Fin n)) = (List.finRange n).toFinset := by
    ext i; simp
  rw [huniv, List.sum_toFinset f (List.nodup_finRange n)]

omit [DecidableEq α] in
private lemma sum_map_eq_sum_fin {β : Type*} (l : List β) (f : β → ℕ) :
    (l.map f).sum = ∑ k : Fin l.length, f (l[k.val]'k.isLt) := by
  rw [← sum_map_finRange_eq]
  have hget : ((List.finRange l.length).map fun k : Fin l.length => l[k.val]'k.isLt) = l := by
    induction l with
    | nil => rfl
    | cons a tl ih =>
      change List.map (fun k : Fin (tl.length + 1) => (a :: tl)[k.val]'k.isLt)
        (List.finRange (tl.length + 1)) = a :: tl
      rw [List.finRange_succ, List.map_cons, List.map_map]
      exact congrArg (a :: ·) ih
  conv_lhs => rw [← hget, List.map_map]
  rfl

private lemma cyclic_sum_ulamDist {insts : List (Ranking S)} (hinsts : insts ≠ [])
    (ρ : Fin insts.length → Ranking S) :
    ((List.finRange insts.length).map fun j =>
      ((List.finRange insts.length).map fun i =>
        ulamDist (ρ i) (insts[(j.val + i.val) % insts.length]'(Nat.mod_lt _
          (List.length_pos_iff.mpr hinsts)))).sum).sum =
      ((List.finRange insts.length).map fun i => medianCost insts (ρ i)).sum := by
  have hm : 0 < insts.length := List.length_pos_iff.mpr hinsts
  simp_rw [sum_map_finRange_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hbij : ∑ j : Fin insts.length,
      ulamDist (ρ i) (insts[(j.val + i.val) % insts.length]'(Nat.mod_lt _ hm)) =
      ∑ k : Fin insts.length, ulamDist (ρ i) (insts[k.val]'k.isLt) := by
    let shift : Fin insts.length ≃ Fin insts.length :=
      { toFun := fun j => ⟨(j.val + i.val) % insts.length, Nat.mod_lt _ hm⟩
        invFun := fun k => ⟨(k.val + (insts.length - i.val)) % insts.length, Nat.mod_lt _ hm⟩
        left_inv := fun j => by
          ext
          simp only [Nat.mod_add_mod]
          have : j.val + i.val + (insts.length - i.val) = j.val + insts.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        right_inv := fun k => by
          ext
          simp only [Nat.mod_add_mod]
          have : k.val + (insts.length - i.val) + i.val = k.val + insts.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt] }
    exact Equiv.sum_comp shift fun k => ulamDist (ρ i) (insts[k.val]'k.isLt)
  rw [hbij]
  exact (sum_map_eq_sum_fin insts (ulamDist (ρ i))).symm

/-- **Lossless Block Extraction**: for every candidate center ranking `τ` of
`cyclicCenterInstance insts` (`insts ≠ []`), at least one extracted block `extractCopy τ i` has Ulam
median cost at most `centerRadius (cyclicCenterInstance insts) τ`. -/
theorem exists_block_medianCost_le_centerRadius {insts : List (Ranking S)} (hinsts : insts ≠ [])
    (τ : Ranking ((Finset.univ : Finset (Fin insts.length)) ×ˢ S)) :
    ∃ i : Fin insts.length, medianCost insts (extractCopy τ i) ≤
      centerRadius (cyclicCenterInstance insts) τ := by
  have hm : 0 < insts.length := List.length_pos_iff.mpr hinsts
  set R := centerRadius (cyclicCenterInstance insts) τ
  have hsum_le :
      ((List.finRange insts.length).map fun i => medianCost insts (extractCopy τ i)).sum ≤
        insts.length * R := by
    rw [← cyclic_sum_ulamDist hinsts (extractCopy τ)]
    calc ((List.finRange insts.length).map fun j =>
          ((List.finRange insts.length).map fun i =>
            ulamDist (extractCopy τ i)
              (insts[(j.val + i.val) % insts.length]'(Nat.mod_lt _ hm))).sum).sum
        = ((List.finRange insts.length).map fun j =>
            ulamDist (concatCopies (extractCopy τ))
              (concatCopies fun i =>
                insts[(j.val + i.val) % insts.length]'(Nat.mod_lt _ hm))).sum := by
          refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
          exact (ulamDist_concatCopies _ _).symm
      _ ≤ ((List.finRange insts.length).map fun j =>
            ulamDist τ (concatCopies fun i =>
              insts[(j.val + i.val) % insts.length]'(Nat.mod_lt _ hm))).sum :=
          List.sum_le_sum fun j _ => ulamDist_concatCopies_extractCopy_le τ _
      _ ≤ ((List.finRange insts.length).map fun _ : Fin insts.length => R).sum := by
          refine List.sum_le_sum fun j hj => ulamDist_le_centerRadius τ ?_
          exact List.mem_map.mpr ⟨j, hj, rfl⟩
      _ = insts.length * R := by simp
  by_contra! hgt
  have hsum_gt : insts.length * (R + 1) ≤
      ((List.finRange insts.length).map fun i => medianCost insts (extractCopy τ i)).sum := by
    calc insts.length * (R + 1)
        = ((List.finRange insts.length).map fun _ : Fin insts.length => R + 1).sum := by simp
      _ ≤ ((List.finRange insts.length).map fun i => medianCost insts (extractCopy τ i)).sum :=
          List.sum_le_sum fun i _ => hgt i
  rw [Nat.mul_add, Nat.mul_one] at hsum_gt
  omega

/-- Repeating a single ranking `ρ` in every block of `cyclicCenterInstance insts` achieves center
radius equal to `medianCost insts ρ`. -/
theorem centerRadius_concatCopies_const {insts : List (Ranking S)} (hinsts : insts ≠ [])
    (ρ : Ranking S) :
    centerRadius (cyclicCenterInstance insts) (concatCopies fun _ : Fin insts.length => ρ) =
      medianCost insts ρ := by
  have hm : 0 < insts.length := List.length_pos_iff.mpr hinsts
  have row_eq (j : Fin insts.length) :
      ulamDist (concatCopies fun _ : Fin insts.length => ρ)
        (concatCopies fun i : Fin insts.length =>
          insts[(j.val + i.val) % insts.length]'(Nat.mod_lt _ hm)) =
        medianCost insts ρ := by
    rw [ulamDist_concatCopies]
    let shift : Fin insts.length ≃ Fin insts.length :=
      { toFun := fun i => ⟨(j.val + i.val) % insts.length, Nat.mod_lt _ hm⟩
        invFun := fun k => ⟨(k.val + (insts.length - j.val)) % insts.length, Nat.mod_lt _ hm⟩
        left_inv := fun i => by
          ext
          simp only [Nat.mod_add_mod]
          have : j.val + i.val + (insts.length - j.val) = i.val + insts.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        right_inv := fun k => by
          ext
          simp only [Nat.add_mod_mod]
          have : j.val + (k.val + (insts.length - j.val)) = k.val + insts.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt] }
    rw [sum_map_finRange_eq]
    calc ∑ i : Fin insts.length, ulamDist ρ (insts[(j.val +
      i.val) % insts.length]'(Nat.mod_lt _ hm))
        = ∑ k : Fin insts.length, ulamDist ρ (insts[k.val]'k.isLt) :=
          Equiv.sum_comp shift fun k => ulamDist ρ (insts[k.val]'k.isLt)
      _ = medianCost insts ρ := (sum_map_eq_sum_fin insts (ulamDist ρ)).symm
  refine le_antisymm ?_ ?_
  · rw [centerRadius_le_iff]
    intro σ hσ
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hσ
    exact (row_eq j).le
  · obtain ⟨j₀⟩ : Nonempty (Fin insts.length) := ⟨⟨0, hm⟩⟩
    exact (row_eq j₀).symm.trans_le
      (ulamDist_le_centerRadius _ (List.mem_map.mpr ⟨j₀, List.mem_finRange j₀, rfl⟩))

/-- **Cyclic Block Median-to-Center Optimum Identity**: for any nonempty list `insts` of rankings of
`S`, the optimal Ulam center radius of `cyclicCenterInstance insts` equals `optMedian insts`. -/
theorem optCenter_cyclicCenterInstance {insts : List (Ranking S)} (hinsts : insts ≠ []) :
    optCenter (cyclicCenterInstance insts) = optMedian insts := by
  refine le_antisymm ?_ ?_
  · obtain ⟨ρ, hρ⟩ := exists_eq_optMedian insts
    exact (optCenter_le (cyclicCenterInstance insts) (concatCopies fun _ => ρ)).trans
      ((centerRadius_concatCopies_const hinsts ρ).trans hρ).le
  · obtain ⟨τ, hτ⟩ := exists_eq_optCenter (cyclicCenterInstance insts)
    obtain ⟨i, hi⟩ := exists_block_medianCost_le_centerRadius hinsts τ
    exact (optMedian_le insts (extractCopy τ i)).trans (hi.trans_eq hτ)

end RankAggregation

/-! ### Non-vacuity sanity check (kept `private`) -/

private example :
    let S : Finset (Fin 3) := Finset.univ
    let π₁ : Ranking S := ⟨[0, 1, 2], by decide, by decide⟩
    let π₂ : Ranking S := ⟨[1, 2, 0], by decide, by decide⟩
    ulamDist π₁ π₂ = 1 ∧ twoRankingScore π₁ π₂ = 5 := by
  intro S π₁ π₂
  refine ⟨by decide, ?_⟩
  rw [twoRankingScore_eq_card_add_lcsLength]
  decide

end Ranking

end PaperLib
