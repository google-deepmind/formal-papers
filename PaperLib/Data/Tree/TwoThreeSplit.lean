/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Data.Tree.TwoThreeTree
public import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Monotone Prefix Search and $O(\log n)$ Structural Split for Augmented 2-3 Trees

This module builds on `PaperLib.Data.Tree.TwoThreeTree` to formalize $O(\log n)$ worst-case
monotone prefix search, suffix-discarding prefix extraction, and full structural two-way splitting
over any monoid-augmented balanced 2-3 tree (`Data.TwoThreeTree`). All results are proved
unconditionally under standard Lean axioms.

- **Monotone prefix boundary (`Data.TwoThreeTree.findPrefixIdx`,
  `searchPrefixWithVisits`, `searchPrefix`)**: finds the earliest index at which a right-monotone
  Boolean predicate on accumulated monoid prefix summaries turns `true` in at most
  `t.height + 1 ≤ Nat.clog 2 (t.size + 1) + 1` node visits by reading cached root sizes and
  monoid summaries.
- **Prefix extraction (`Data.TwoThreeTree.takePrefixWithVisits`, `takePrefix`)**: structurally
  extracts a balanced, cache-valid tree storing `t.toList.take (findPrefixIdx ...)` while
  discarding right subtrees in $O(1)$ pointer steps (no traversal of discarded nodes), visiting at
  most `4 * t.height + 2 ≤ 4 * Nat.clog 2 (t.size + 1) + 2` nodes in the worst case via
  telescoping height-graded joins.
- **Full structural split (`Data.TwoThreeTree.splitWithVisits`, `split`)**: decomposes `t` into
  two balanced, cache-valid trees `(l, r)` storing `take`/`drop` at `findPrefixIdx ...`, visiting
  at most `7 * t.height + 2 ≤ 7 * Nat.clog 2 (t.size + 1) + 2` nodes in the worst case via a
  telescoping rank potential `visits ≤ 5 * h + l.rank + r.rank`.
- **Non-degenerate witness (`Data.TwoThreeTree.split_heightTwo_witness`)**: verifies search,
  prefix extraction, and split on a height-2 balanced 2-3 tree over `Multiplicative ℕ`.

## Main definitions

- `Data.TwoThreeTree.findPrefixIdx`, `Data.TwoThreeTree.searchPrefixWithVisits`,
  `Data.TwoThreeTree.searchPrefix`: specification index and $O(\log n)$ spine search for monotone
  prefix summaries.
- `Data.TwoThreeTree.takePrefixWithVisits`, `Data.TwoThreeTree.takePrefix`: $O(\log n)$ structural
  prefix extraction discarding dominated suffixes without traversal.
- `Data.TwoThreeTree.splitWithVisits`, `Data.TwoThreeTree.split`: $O(\log n)$ structural two-way
  split.

## Main results

- `Data.TwoThreeTree.findPrefixIdx_nil`, `Data.TwoThreeTree.findPrefixIdx_cons`,
  `Data.TwoThreeTree.findPrefixIdx_le_length`: basic properties of the specification prefix index.
- `Data.TwoThreeTree.searchPrefixWithVisits_fst_eq`,
  `Data.TwoThreeTree.searchPrefixWithVisits_visits_le`,
  `Data.TwoThreeTree.searchPrefixWithVisits_visits_le_clog`,
  `PaperLib.Data.TwoThreeTree.searchPrefix_eq_findPrefixIdx`: exactness and $O(\log n)$ visit
  bounds for prefix boundary search.
- `Data.TwoThreeTree.takePrefixWithVisits_spec`, `Data.TwoThreeTree.takePrefixWithVisits_toList`,
  `Data.TwoThreeTree.takePrefixWithVisits_isBalanced`,
  `Data.TwoThreeTree.takePrefixWithVisits_isValidCache`,
  `Data.TwoThreeTree.takePrefixWithVisits_visits_le`,
  `Data.TwoThreeTree.takePrefixWithVisits_visits_le_clog`,
  `PaperLib.Data.TwoThreeTree.takePrefix_toList`,
  `PaperLib.Data.TwoThreeTree.takePrefix_isBalanced`,
  `PaperLib.Data.TwoThreeTree.takePrefix_isValidCache`: correctness, balance, cache preservation,
  and $O(\log n)$ visit bounds for prefix extraction.
- `Data.TwoThreeTree.splitWithVisits_spec`, `Data.TwoThreeTree.splitWithVisits_fst_toList`,
  `Data.TwoThreeTree.splitWithVisits_snd_toList`, `Data.TwoThreeTree.splitWithVisits_isBalanced`,
  `Data.TwoThreeTree.splitWithVisits_isValidCache`,
  `Data.TwoThreeTree.splitWithVisits_visits_le`,
  `Data.TwoThreeTree.splitWithVisits_visits_le_clog`,
  `PaperLib.Data.TwoThreeTree.split_fst_toList`, `PaperLib.Data.TwoThreeTree.split_snd_toList`,
  `PaperLib.Data.TwoThreeTree.split_isBalanced`, `PaperLib.Data.TwoThreeTree.split_isValidCache`:
  correctness, balance, cache preservation, and $O(\log n)$ visit bounds for structural two-way
  splitting.
- `Data.TwoThreeTree.split_heightTwo_witness`: non-degenerate height-2 `Multiplicative ℕ` witness.

## References

- S. Huddleston and K. Mehlhorn, *A new data structure for representing sorted lists*,
  Acta Informatica 17(2) (1982), 157–184, doi:10.1007/bf00288968.
- R. E. Tarjan, *Amortized computational complexity*,
  SIAM Journal on Algebraic and Discrete Methods 6(2) (1985), 306–318,
  doi:10.1137/0606031.
* Piotr Frydrych, *The Extremum Stack as Optimal Memory for Rate-Independent Sequence Models:
  Information-Theoretic Foundations and Online Complexity*, arXiv:2606.05245 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace Data

namespace TwoThreeTree

section PrefixIndex

variable {α : Type*} {μ : Type*}

/-- Earliest 0-based index in `xs` at which the accumulated monoid summary
`acc * ((xs.take (i + 1)).map meas).prod` satisfies `p`, or `xs.length` if it never holds. -/
@[expose] def findPrefixIdx [Mul μ] (meas : α → μ) (p : μ → Bool) (acc : μ) : List α → ℕ
  | [] => 0
  | x :: xs => if p (acc * meas x) then 0 else findPrefixIdx meas p (acc * meas x) xs + 1

/-- `findPrefixIdx` on the empty list is `0`. -/
@[simp, grind =] lemma findPrefixIdx_nil [Mul μ] (meas : α → μ) (p : μ → Bool) (acc : μ) :
    findPrefixIdx meas p acc [] = 0 := rfl

/-- Recursion equation for `findPrefixIdx` on `x :: xs`. -/
@[simp, grind =] lemma findPrefixIdx_cons [Mul μ] (meas : α → μ) (p : μ → Bool) (acc : μ)
    (x : α) (xs : List α) :
    findPrefixIdx meas p acc (x :: xs) =
      if p (acc * meas x) then 0 else findPrefixIdx meas p (acc * meas x) xs + 1 := rfl

/-- `findPrefixIdx` never exceeds `xs.length`. -/
lemma findPrefixIdx_le_length [Mul μ] (meas : α → μ) (p : μ → Bool) (acc : μ) (xs : List α) :
    findPrefixIdx meas p acc xs ≤ xs.length := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
      simp only [findPrefixIdx_cons, List.length_cons]
      split_ifs
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (ih _)

private lemma take_append_add {β : Type*} (l r : List β) (k : ℕ) :
    (l ++ r).take (l.length + k) = l ++ r.take k := by
  simp [List.take_append]

private lemma drop_append_add {β : Type*} (l r : List β) (k : ℕ) :
    (l ++ r).drop (l.length + k) = r.drop k := by
  simp

private lemma not_prefix_of_prod_false [Monoid μ] (meas : α → μ) {p : μ → Bool}
    (hp : ∀ a b : μ, p a = true → p (a * b) = true) :
    ∀ (l : List α) (acc : μ),
      p (acc * (l.map meas).prod) = false → p (acc * (l.head?.elim 1 meas)) = false
  | [], _, h => h
  | x :: xs, acc, h => by
      by_cases hx : p (acc * meas x) = true
      · have htrue : p (acc * ((x :: xs).map meas).prod) = true := by
          simpa [mul_assoc] using hp (acc * meas x) (xs.map meas).prod hx
        rw [htrue] at h
        cases h
      · exact Bool.eq_false_iff.mpr hx

private lemma findPrefixIdx_append_of_false [Monoid μ] (meas : α → μ) {p : μ → Bool}
    (hp : ∀ a b : μ, p a = true → p (a * b) = true) (l r : List α) (acc : μ)
    (hfalse : p (acc * (l.map meas).prod) = false) :
    findPrefixIdx meas p acc (l ++ r) =
      l.length + findPrefixIdx meas p (acc * (l.map meas).prod) r := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
      have hx : p (acc * meas x) = false :=
        not_prefix_of_prod_false meas hp (x :: xs) acc hfalse
      have hfalse' : p ((acc * meas x) * (xs.map meas).prod) = false := by
        simpa [mul_assoc] using hfalse
      simp only [List.cons_append, findPrefixIdx_cons, hx, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, List.map_cons, List.prod_cons]
      rw [ih (acc * meas x) hfalse', mul_assoc]
      omega

private lemma findPrefixIdx_append_of_true [Monoid μ] (meas : α → μ) {p : μ → Bool}
    (l r : List α) (acc : μ)
    (hne : l ≠ []) (htrue : p (acc * (l.map meas).prod) = true) :
    findPrefixIdx meas p acc (l ++ r) = findPrefixIdx meas p acc l ∧
      findPrefixIdx meas p acc l < l.length := by
  induction l generalizing acc with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
      simp only [List.cons_append, findPrefixIdx_cons, List.length_cons]
      by_cases hx : p (acc * meas x) = true
      · simp only [hx, ↓reduceIte, Nat.zero_lt_succ, and_self]
      · have hxfalse : p (acc * meas x) = false := Bool.eq_false_iff.mpr hx
        rcases xs with - | ⟨y, ys⟩
        · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at htrue
          exact absurd htrue hx
        · have hne' : y :: ys ≠ [] := List.cons_ne_nil y ys
          have htrue' : p ((acc * meas x) * ((y :: ys).map meas).prod) = true := by
            simpa [mul_assoc] using htrue
          rcases ih (acc * meas x) hne' htrue' with ⟨heq, hlt⟩
          simp only [hxfalse, Bool.false_eq_true, ↓reduceIte]
          exact ⟨congrArg (· + 1) heq, Nat.succ_lt_succ hlt⟩

end PrefixIndex

section SearchPrefix

variable {α : Type*} {μ : Type*}

/-- Monotone prefix boundary search descending one root-to-leaf spine using only `cachedSize`
and `cachedMeasure`, returning `(prefixIdx, visitedNodes)`. -/
def searchPrefixWithVisits [Mul μ] [One μ] (p : μ → Bool) (acc : μ) :
    TwoThreeTree α μ → ℕ × ℕ
  | .empty => (0, 1)
  | .leaf _ c => (if p (acc * c) then 0 else 1, 1)
  | .node2 _ _ _ l r =>
      let al := acc * l.cachedMeasure
      if p al then
        let (i, v) := searchPrefixWithVisits p acc l
        (i, v + 1)
      else
        let (i, v) := searchPrefixWithVisits p al r
        (l.cachedSize + i, v + 1)
  | .node3 _ _ _ l m r =>
      let al := acc * l.cachedMeasure
      if p al then
        let (i, v) := searchPrefixWithVisits p acc l
        (i, v + 1)
      else
        let am := al * m.cachedMeasure
        if p am then
          let (i, v) := searchPrefixWithVisits p al m
          (l.cachedSize + i, v + 1)
        else
          let (i, v) := searchPrefixWithVisits p am r
          (l.cachedSize + m.cachedSize + i, v + 1)

/-- Monotone prefix boundary index discarding visit counts. -/
def searchPrefix [Mul μ] [One μ] (p : μ → Bool) (acc : μ) (t : TwoThreeTree α μ) : ℕ :=
  (searchPrefixWithVisits p acc t).1

/-- `searchPrefixWithVisits` visits at most `t.height + 1` nodes along a single spine. -/
theorem searchPrefixWithVisits_visits_le [Mul μ] [One μ] (p : μ → Bool) (acc : μ)
    (t : TwoThreeTree α μ) :
    (searchPrefixWithVisits p acc t).2 ≤ t.height + 1 := by
  induction t generalizing acc with
  | empty => simp [searchPrefixWithVisits]
  | leaf => simp [searchPrefixWithVisits]
  | node2 _ _ _ l r ihl ihr =>
      simp only [searchPrefixWithVisits, height_node2]
      split_ifs
      · have := ihl acc; omega
      · have := ihr (acc * l.cachedMeasure); omega
  | node3 _ _ _ l m r ihl ihm ihr =>
      simp only [searchPrefixWithVisits, height_node3]
      split_ifs
      · have := ihl acc; omega
      · have := ihm ((acc * l.cachedMeasure)); omega
      · have := ihr ((acc * l.cachedMeasure) * m.cachedMeasure); omega

/-- On balanced trees, `searchPrefixWithVisits` visits at most `Nat.clog 2 (t.size + 1) + 1`
nodes. -/
theorem searchPrefixWithVisits_visits_le_clog [Mul μ] [One μ] (p : μ → Bool) (acc : μ)
    {t : TwoThreeTree α μ} (hb : t.IsBalanced) :
    (searchPrefixWithVisits p acc t).2 ≤ Nat.clog 2 (t.size + 1) + 1 :=
  (searchPrefixWithVisits_visits_le p acc t).trans (Nat.add_le_add_right hb.height_le_clog 1)

private theorem searchPrefixWithVisits_fst_eq_balancedAt [Monoid μ] (meas : α → μ)
    {p : μ → Bool} (hp : ∀ a b : μ, p a = true → p (a * b) = true)
    {t : TwoThreeTree α μ} {h : ℕ} (hb : IsBalancedAt t h) (hv : IsValidCache meas t)
    (acc : μ) :
    (searchPrefixWithVisits p acc t).1 = findPrefixIdx meas p acc t.toList := by
  induction hb generalizing acc with
  | leaf x c =>
      have hvc : c = meas x := by cases hv; rfl
      simp [searchPrefixWithVisits, findPrefixIdx_cons, hvc]
  | @node2 n cs ch c l r hl hr ihl ihr =>
      have hvl := hv.left_of_node2
      have hvr := hv.right_of_node2
      rw [searchPrefixWithVisits]
      simp only [toList_node2, hvl.cachedSize_eq, hvl.cachedMeasure_eq_prod]
      rw [← length_toList l]
      by_cases hpa : p (acc * (l.toList.map meas).prod) = true
      · simp only [hpa, ↓reduceIte]
        rw [ihl hvl acc, (findPrefixIdx_append_of_true meas l.toList r.toList acc
          hl.toList_ne_nil hpa).1]
      · have hpf : p (acc * (l.toList.map meas).prod) = false := Bool.eq_false_iff.mpr hpa
        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
        rw [ihr hvr (acc * (l.toList.map meas).prod),
          findPrefixIdx_append_of_false meas hp l.toList r.toList acc hpf]
  | @node3 n cs ch c l m r hl hm hr ihl ihm ihr =>
      have hvl := hv.left_of_node3
      have hvm := hv.mid_of_node3
      have hvr := hv.right_of_node3
      rw [searchPrefixWithVisits]
      simp only [toList_node3, hvl.cachedSize_eq, hvm.cachedSize_eq,
        hvl.cachedMeasure_eq_prod, hvm.cachedMeasure_eq_prod]
      rw [← length_toList l, ← length_toList m]
      by_cases hpa : p (acc * (l.toList.map meas).prod) = true
      · simp only [hpa, ↓reduceIte, List.append_assoc]
        rw [ihl hvl acc, (findPrefixIdx_append_of_true meas l.toList (m.toList ++ r.toList) acc
          hl.toList_ne_nil hpa).1]
      · have hpaf : p (acc * (l.toList.map meas).prod) = false := Bool.eq_false_iff.mpr hpa
        simp only [hpaf, Bool.false_eq_true, ↓reduceIte]
        by_cases hpm : p (acc * (l.toList.map meas).prod * (m.toList.map meas).prod) = true
        · simp only [hpm, ↓reduceIte, List.append_assoc]
          rw [findPrefixIdx_append_of_false meas hp l.toList (m.toList ++ r.toList) acc hpaf,
            (findPrefixIdx_append_of_true meas m.toList r.toList
              (acc * (l.toList.map meas).prod) hm.toList_ne_nil hpm).1,
            ihm hvm (acc * (l.toList.map meas).prod)]
        · have hpmf : p (acc * (l.toList.map meas).prod * (m.toList.map meas).prod) = false :=
            Bool.eq_false_iff.mpr hpm
          simp only [hpmf, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
          rw [findPrefixIdx_append_of_false meas hp l.toList (m.toList ++ r.toList) acc hpaf,
            findPrefixIdx_append_of_false meas hp m.toList r.toList
              (acc * (l.toList.map meas).prod) hpmf,
            ihr hvr (acc * (l.toList.map meas).prod * (m.toList.map meas).prod),
            Nat.add_assoc]

/-- Exactness of `searchPrefixWithVisits` against `findPrefixIdx` for any balanced, cache-valid
2-3 tree and right-monotone summary predicate `p`. -/
theorem searchPrefixWithVisits_fst_eq [Monoid μ] (meas : α → μ)
    {p : μ → Bool} (hp : ∀ a b : μ, p a = true → p (a * b) = true)
    {t : TwoThreeTree α μ} (hb : t.IsBalanced) (hv : IsValidCache meas t) (acc : μ) :
    (searchPrefixWithVisits p acc t).1 = findPrefixIdx meas p acc t.toList := by
  rcases hb with rfl | ⟨h, hb⟩
  · rfl
  · exact searchPrefixWithVisits_fst_eq_balancedAt meas hp hb hv acc

end SearchPrefix

section SplitAndTakePrefix

variable {α : Type*} {μ : Type*}

/-- Structural prefix extraction returning `(prefixTree, visitedNodes)`. Discards right subtrees
in $O(1)$ without traversing them and re-joins left subtrees using `joinWithVisits`. -/
def takePrefixWithVisits [MulOneClass μ] (p : μ → Bool) (acc : μ) :
    TwoThreeTree α μ → TwoThreeTree α μ × ℕ
  | .empty => (.empty, 1)
  | .leaf x c => (if p (acc * c) then .empty else .leaf x c, 1)
  | .node2 _ _ _ l r =>
      let al := acc * l.cachedMeasure
      if p al then
        let (ll, vs) := takePrefixWithVisits p acc l
        (ll, vs + 1)
      else
        let (rl, vs) := takePrefixWithVisits p al r
        let (ll, vj) := joinWithVisits l rl
        (ll, vs + vj + 1)
  | .node3 _ _ _ l m r =>
      let al := acc * l.cachedMeasure
      if p al then
        let (ll, vs) := takePrefixWithVisits p acc l
        (ll, vs + 1)
      else
        let am := al * m.cachedMeasure
        if p am then
          let (ml, vs) := takePrefixWithVisits p al m
          let (ll, vj) := joinWithVisits l ml
          (ll, vs + vj + 1)
        else
          let (rl, vs) := takePrefixWithVisits p am r
          let (ll, vj) := joinWithVisits (mkNode2 l m) rl
          (ll, vs + vj + 1)

/-- Prefix extraction discarding visit counts. -/
def takePrefix [MulOneClass μ] (p : μ → Bool) (acc : μ) (t : TwoThreeTree α μ) :
    TwoThreeTree α μ :=
  (takePrefixWithVisits p acc t).1

private lemma takePrefixWithVisits_left_branch [Monoid μ] (meas : α → μ)
    {p : μ → Bool} {l : TwoThreeTree α μ} {n : ℕ} (hl : IsBalancedAt l n)
    (tail : List α) (acc : μ) (hpa : p (acc * (l.toList.map meas).prod) = true)
    (ih :
      let (ll, v) := takePrefixWithVisits p acc l
      ll.toList = l.toList.take (findPrefixIdx meas p acc l.toList) ∧
        ll.IsBalanced ∧ IsValidCache meas ll ∧ ll.rank ≤ n + 1 ∧ v ≤ 3 * n + ll.rank + 1) :
    let (ll, vs) := takePrefixWithVisits p acc l
    ll.toList = (l.toList ++ tail).take (findPrefixIdx meas p acc (l.toList ++ tail)) ∧
      ll.IsBalanced ∧ IsValidCache meas ll ∧ ll.rank ≤ n + 2 ∧
      vs + 1 ≤ 3 * (n + 1) + ll.rank + 1 := by
  rcases hres : takePrefixWithVisits p acc l with ⟨ll, vs⟩
  simp only [hres] at ih ⊢
  rcases ih with ⟨hl_list, hl_bal, hl_val, hl_rank, hl_v⟩
  have hidx := findPrefixIdx_append_of_true meas l.toList tail acc hl.toList_ne_nil hpa
  refine ⟨?_, hl_bal, hl_val, by omega, by omega⟩
  rw [hl_list, hidx.1, List.take_append_of_le_length hidx.2.le]

private lemma takePrefixWithVisits_spec_balancedAt [Monoid μ] (meas : α → μ)
    {p : μ → Bool} (hp : ∀ a b : μ, p a = true → p (a * b) = true)
    {t : TwoThreeTree α μ} {h : ℕ} (hb : IsBalancedAt t h) (hv : IsValidCache meas t)
    (acc : μ) :
    let (ll, v) := takePrefixWithVisits p acc t
    ll.toList = t.toList.take (findPrefixIdx meas p acc t.toList) ∧
      ll.IsBalanced ∧
      IsValidCache meas ll ∧
      ll.rank ≤ h + 1 ∧
      v ≤ 3 * h + ll.rank + 1 := by
  induction hb generalizing acc with
  | leaf x c =>
      have hvc : c = meas x := by cases hv; rfl
      subst hvc
      rw [takePrefixWithVisits]
      simp only [toList_leaf, findPrefixIdx_cons]
      split_ifs with hpx
      · refine ⟨rfl, .empty, .empty, by simp, by simp⟩
      · refine ⟨rfl, IsBalanced.leaf x (meas x), hv, by simp, by simp⟩
  | @node2 n cs ch c l r hl hr ihl ihr =>
      have hvl := hv.left_of_node2
      have hvr := hv.right_of_node2
      rw [takePrefixWithVisits]
      simp only [toList_node2, hvl.cachedMeasure_eq_prod]
      by_cases hpa : p (acc * (l.toList.map meas).prod) = true
      · -- Step: 2-node split falls in left child `l`; discard `r` without traversal.
        simp only [hpa, ↓reduceIte]
        exact takePrefixWithVisits_left_branch meas hl r.toList acc hpa (ihl hvl acc)
      · -- Step: 2-node split falls in right child `r`; prefix `r` and join onto `l`.
        have hpaf : p (acc * (l.toList.map meas).prod) = false := Bool.eq_false_iff.mpr hpa
        simp only [hpaf, Bool.false_eq_true, ↓reduceIte]
        rcases ihr hvr (acc * (l.toList.map meas).prod) with
          ⟨hr_list, hr_bal, hr_val, hr_rank, hr_v⟩
        rcases hres : takePrefixWithVisits p (acc * (l.toList.map meas).prod) r with ⟨rl, vs⟩
        simp only [hres] at hr_list hr_bal hr_val hr_rank hr_v
        have hjoin := joinWithVisits_spec meas hl.isBalanced hr_bal hvl hr_val
        rcases hjres : joinWithVisits l rl with ⟨ll, vj⟩
        simp only [hjres] at hjoin ⊢
        rcases hjoin with ⟨hj_list, hj_bal, hj_val, hj_min, hj_max, hj_v⟩
        have hlr : l.rank = n + 1 := hl.rank_eq
        have hidx := findPrefixIdx_append_of_false meas hp l.toList r.toList acc hpaf
        refine ⟨?_, hj_bal, hj_val, by rw [hlr] at hj_max; omega, ?_⟩
        · rw [hj_list, hr_list, hidx, take_append_add]
        · have hj_min' : n + 1 ≤ ll.rank := by rw [hlr] at hj_min; omega
          have hj_v' : vj ≤ n + 1 - rl.rank + 2 := by rw [hlr] at hj_v; omega
          omega
  | @node3 n cs ch c l m r hl hm hr ihl ihm ihr =>
      have hvl := hv.left_of_node3
      have hvm := hv.mid_of_node3
      have hvr := hv.right_of_node3
      rw [takePrefixWithVisits]
      simp only [toList_node3, hvl.cachedMeasure_eq_prod, hvm.cachedMeasure_eq_prod]
      by_cases hpa : p (acc * (l.toList.map meas).prod) = true
      · -- Step: 3-node split falls in left child `l`; discard `m` and `r`.
        simp only [hpa, ↓reduceIte, List.append_assoc]
        exact takePrefixWithVisits_left_branch meas hl (m.toList ++ r.toList) acc hpa
          (ihl hvl acc)
      · have hpaf : p (acc * (l.toList.map meas).prod) = false := Bool.eq_false_iff.mpr hpa
        simp only [hpaf, Bool.false_eq_true, ↓reduceIte]
        by_cases hpm : p (acc * (l.toList.map meas).prod * (m.toList.map meas).prod) = true
        · -- Step: 3-node split falls in middle child `m`; discard `r` and join `l` with `ml`.
          simp only [hpm, ↓reduceIte, List.append_assoc]
          rcases ihm hvm (acc * (l.toList.map meas).prod) with
            ⟨hm_list, hm_bal, hm_val, hm_rank, hm_v⟩
          rcases hres : takePrefixWithVisits p (acc * (l.toList.map meas).prod) m with ⟨ml, vs⟩
          simp only [hres] at hm_list hm_bal hm_val hm_rank hm_v
          have hjoin := joinWithVisits_spec meas hl.isBalanced hm_bal hvl hm_val
          rcases hjres : joinWithVisits l ml with ⟨ll, vj⟩
          simp only [hjres] at hjoin ⊢
          rcases hjoin with ⟨hj_list, hj_bal, hj_val, hj_min, hj_max, hj_v⟩
          have hlr : l.rank = n + 1 := hl.rank_eq
          have hidx₁ := findPrefixIdx_append_of_false meas hp l.toList (m.toList ++ r.toList) acc
            hpaf
          have hidx₂ := findPrefixIdx_append_of_true meas m.toList r.toList
            (acc * (l.toList.map meas).prod) hm.toList_ne_nil hpm
          refine ⟨?_, hj_bal, hj_val, by rw [hlr] at hj_max; omega, ?_⟩
          · rw [hj_list, hm_list, hidx₁, take_append_add, hidx₂.1,
              List.take_append_of_le_length hidx₂.2.le]
          · have hj_min' : n + 1 ≤ ll.rank := by rw [hlr] at hj_min; omega
            have hj_v' : vj ≤ n + 1 - ml.rank + 2 := by rw [hlr] at hj_v; omega
            omega
        · -- Step: 3-node split falls in right child `r`; prefix `r` and join onto `mkNode2 l m`.
          have hpmf : p (acc * (l.toList.map meas).prod * (m.toList.map meas).prod) = false :=
            Bool.eq_false_iff.mpr hpm
          simp only [hpmf, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
          rcases ihr hvr (acc * (l.toList.map meas).prod * (m.toList.map meas).prod) with
            ⟨hr_list, hr_bal, hr_val, hr_rank, hr_v⟩
          rcases hres : takePrefixWithVisits p
              (acc * (l.toList.map meas).prod * (m.toList.map meas).prod) r with ⟨rl, vs⟩
          simp only [hres] at hr_list hr_bal hr_val hr_rank hr_v
          have hbm2 : IsBalancedAt (mkNode2 l m) (n + 1) := hl.mkNode2 hm
          have hvm2 : IsValidCache meas (mkNode2 l m) := hvl.mkNode2 hvm
          have hjoin := joinWithVisits_spec meas hbm2.isBalanced hr_bal hvm2 hr_val
          have hrank_eq := joinWithVisits_right_mkNode2_rank_eq meas hl hm hr_bal hvl hvm hr_val
            hr_rank
          rcases hjres : joinWithVisits (mkNode2 l m) rl with ⟨ll, vj⟩
          simp only [hjres] at hjoin hrank_eq ⊢
          rcases hjoin with ⟨hj_list, hj_bal, hj_val, _, _, hj_v⟩
          have hm2r : (mkNode2 l m).rank = n + 2 := hbm2.rank_eq
          have hidx₁ := findPrefixIdx_append_of_false meas hp l.toList (m.toList ++ r.toList) acc
            hpaf
          have hidx₂ := findPrefixIdx_append_of_false meas hp m.toList r.toList
            (acc * (l.toList.map meas).prod) hpmf
          refine ⟨?_, hj_bal, hj_val, by omega, ?_⟩
          · rw [hj_list, toList_mkNode2, hr_list, hidx₁, take_append_add, hidx₂,
              take_append_add, List.append_assoc]
          · have hj_v' : vj ≤ n + 2 - rl.rank + 2 := by rw [hm2r] at hj_v; omega
            omega

/-- Complete correctness, balance, cache validity, and $O(\log n)$ worst-case visit-count
specification for `takePrefixWithVisits`. -/
theorem takePrefixWithVisits_spec [Monoid μ] (meas : α → μ)
    {p : μ → Bool} (hp : ∀ a b : μ, p a = true → p (a * b) = true)
    {t : TwoThreeTree α μ} (hb : t.IsBalanced) (hv : IsValidCache meas t) (acc : μ) :
    let (ll, v) := takePrefixWithVisits p acc t
    ll.toList = t.toList.take (findPrefixIdx meas p acc t.toList) ∧
      ll.IsBalanced ∧
      IsValidCache meas ll ∧
      v ≤ 4 * t.height + 2 := by
  rcases hb with rfl | ⟨h, hb⟩
  · simp [takePrefixWithVisits, IsValidCache.empty]
  · have hspec := takePrefixWithVisits_spec_balancedAt meas hp hb hv acc
    rcases hres : takePrefixWithVisits p acc t with ⟨ll, v⟩
    simp only [hres] at hspec
    rcases hspec with ⟨hlist, hbal, hval, hrank, hv_le⟩
    rw [hb.height_eq]
    exact ⟨hlist, hbal, hval, by omega⟩

/-- `takePrefixWithVisits` extracts `t.toList.take (findPrefixIdx meas p acc t.toList)`. -/
theorem takePrefixWithVisits_toList [Monoid μ] (meas : α → μ)
    {p : μ → Bool} (hp : ∀ a b : μ, p a = true → p (a * b) = true)
    {t : TwoThreeTree α μ} (hb : t.IsBalanced) (hv : IsValidCache meas t) (acc : μ) :
    (takePrefixWithVisits p acc t).1.toList =
      t.toList.take (findPrefixIdx meas p acc t.toList) :=
  (takePrefixWithVisits_spec meas hp hb hv acc).1

/-- `takePrefixWithVisits` preserves `IsBalanced`. -/
theorem takePrefixWithVisits_isBalanced [Monoid μ] (meas : α → μ)
    {p : μ → Bool} (hp : ∀ a b : μ, p a = true → p (a * b) = true)
    {t : TwoThreeTree α μ} (hb : t.IsBalanced) (hv : IsValidCache meas t) (acc : μ) :
    (takePrefixWithVisits p acc t).1.IsBalanced :=
  (takePrefixWithVisits_spec meas hp hb hv acc).2.1

/-- `takePrefixWithVisits` preserves `IsValidCache`. -/
theorem takePrefixWithVisits_isValidCache [Monoid μ] (meas : α → μ)
    {p : μ → Bool} (hp : ∀ a b : μ, p a = true → p (a * b) = true)
    {t : TwoThreeTree α μ} (hb : t.IsBalanced) (hv : IsValidCache meas t) (acc : μ) :
    IsValidCache meas (takePrefixWithVisits p acc t).1 :=
  (takePrefixWithVisits_spec meas hp hb hv acc).2.2.1

/-- `takePrefixWithVisits` visits at most `4 * t.height + 2` nodes in the worst case. -/
theorem takePrefixWithVisits_visits_le [Monoid μ] (meas : α → μ)
    {p : μ → Bool} (hp : ∀ a b : μ, p a = true → p (a * b) = true)
    {t : TwoThreeTree α μ} (hb : t.IsBalanced) (hv : IsValidCache meas t) (acc : μ) :
    (takePrefixWithVisits p acc t).2 ≤ 4 * t.height + 2 :=
  (takePrefixWithVisits_spec meas hp hb hv acc).2.2.2

/-- On balanced trees, `takePrefixWithVisits` visits at most `4 * Nat.clog 2 (t.size + 1) + 2`
nodes. -/
theorem takePrefixWithVisits_visits_le_clog [Monoid μ] (meas : α → μ)
    {p : μ → Bool} (hp : ∀ a b : μ, p a = true → p (a * b) = true)
    {t : TwoThreeTree α μ} (hb : t.IsBalanced) (hv : IsValidCache meas t) (acc : μ) :
    (takePrefixWithVisits p acc t).2 ≤ 4 * Nat.clog 2 (t.size + 1) + 2 := by
  have h1 := takePrefixWithVisits_visits_le meas hp hb hv acc
  have h2 := hb.height_le_clog
  omega

/-- Structural two-way split returning `(leftTree, rightTree, visitedNodes)`. -/
def splitWithVisits [MulOneClass μ] (p : μ → Bool) (acc : μ) :
    TwoThreeTree α μ → TwoThreeTree α μ × TwoThreeTree α μ × ℕ
  | .empty => (.empty, .empty, 1)
  | .leaf x c =>
      if p (acc * c) then (.empty, .leaf x c, 1)
      else (.leaf x c, .empty, 1)
  | .node2 _ _ _ l r =>
      let al := acc * l.cachedMeasure
      if p al then
        let (ll, lr, vs) := splitWithVisits p acc l
        let (rr, vj) := joinWithVisits lr r
        (ll, rr, vs + vj + 1)
      else
        let (rl, rr, vs) := splitWithVisits p al r
        let (ll, vj) := joinWithVisits l rl
        (ll, rr, vs + vj + 1)
  | .node3 _ _ _ l m r =>
      let al := acc * l.cachedMeasure
      if p al then
        let (ll, lr, vs) := splitWithVisits p acc l
        let (rr, vj) := joinWithVisits lr (mkNode2 m r)
        (ll, rr, vs + vj + 1)
      else
        let am := al * m.cachedMeasure
        if p am then
          let (ml, mr, vs) := splitWithVisits p al m
          let (ll, vj₁) := joinWithVisits l ml
          let (rr, vj₂) := joinWithVisits mr r
          (ll, rr, vs + vj₁ + vj₂ + 1)
        else
          let (rl, rr, vs) := splitWithVisits p am r
          let (ll, vj) := joinWithVisits (mkNode2 l m) rl
          (ll, rr, vs + vj + 1)

/-- Two-way structural split discarding visit counts. -/
def split [MulOneClass μ] (p : μ → Bool) (acc : μ) (t : TwoThreeTree α μ) :
    TwoThreeTree α μ × TwoThreeTree α μ :=
  let (l, r, _) := splitWithVisits p acc t
  (l, r)

private lemma splitWithVisits_spec_balancedAt [Monoid μ] (meas : α → μ)
    {p : μ → Bool} (hp : ∀ a b : μ, p a = true → p (a * b) = true)
    {t : TwoThreeTree α μ} {h : ℕ} (hb : IsBalancedAt t h) (hv : IsValidCache meas t)
    (acc : μ) :
    let (ll, rr, v) := splitWithVisits p acc t
    ll.toList = t.toList.take (findPrefixIdx meas p acc t.toList) ∧
      rr.toList = t.toList.drop (findPrefixIdx meas p acc t.toList) ∧
      ll.IsBalanced ∧ rr.IsBalanced ∧
      IsValidCache meas ll ∧ IsValidCache meas rr ∧
      ll.rank ≤ h + 1 ∧ rr.rank ≤ h + 1 ∧
      v ≤ 5 * h + ll.rank + rr.rank := by
  induction hb generalizing acc with
  | leaf x c =>
      have hvc : c = meas x := by cases hv; rfl
      subst hvc
      rw [splitWithVisits]
      simp only [toList_leaf, findPrefixIdx_cons]
      split_ifs with hpx
      · refine ⟨rfl, rfl, .empty, IsBalanced.leaf x (meas x), .empty, hv,
          by simp, by simp, by simp⟩
      · refine ⟨rfl, rfl, IsBalanced.leaf x (meas x), .empty, hv, .empty,
          by simp, by simp, by simp⟩
  | @node2 n cs ch c l r hl hr ihl ihr =>
      have hvl := hv.left_of_node2
      have hvr := hv.right_of_node2
      rw [splitWithVisits]
      simp only [toList_node2, hvl.cachedMeasure_eq_prod]
      by_cases hpa : p (acc * (l.toList.map meas).prod) = true
      · -- Step: 2-node split falls in left child `l`; split `l` and join `lr` with `r`.
        simp only [hpa, ↓reduceIte]
        rcases ihl hvl acc with
          ⟨hll, hlr, hbl, hbr, hvll, hvlr, hrl, hrr, hvs⟩
        rcases hres : splitWithVisits p acc l with ⟨ll, lr, vs⟩
        simp only [hres] at hll hlr hbl hbr hvll hvlr hrl hrr hvs
        have hjoin := joinWithVisits_spec meas hbr hr.isBalanced hvlr hvr
        rcases hjres : joinWithVisits lr r with ⟨rr, vj⟩
        simp only [hjres] at hjoin ⊢
        rcases hjoin with ⟨hjl, hjb, hjv, hj_min, hj_max, hj_v⟩
        have hrr_eq : r.rank = n + 1 := hr.rank_eq
        have hidx := findPrefixIdx_append_of_true meas l.toList r.toList acc
          hl.toList_ne_nil hpa
        refine ⟨?_, ?_, hbl, hjb, hvll, hjv, by omega, by rw [hrr_eq] at hj_max; omega, ?_⟩
        · rw [hll, hidx.1, List.take_append_of_le_length hidx.2.le]
        · rw [hjl, hlr, hidx.1, List.drop_append_of_le_length hidx.2.le]
        · have hj_min' : n + 1 ≤ rr.rank := by rw [hrr_eq] at hj_min; omega
          have hj_v' : vj ≤ n + 1 - lr.rank + 2 := by rw [hrr_eq] at hj_v; omega
          omega
      · -- Step: 2-node split falls in right child `r`; split `r` and join `l` with `rl`.
        have hpaf : p (acc * (l.toList.map meas).prod) = false := Bool.eq_false_iff.mpr hpa
        simp only [hpaf, Bool.false_eq_true, ↓reduceIte]
        rcases ihr hvr (acc * (l.toList.map meas).prod) with
          ⟨hrl, hrr, hbl, hbr, hvrl, hvrr, hrl_rk, hrr_rk, hvs⟩
        rcases hres : splitWithVisits p (acc * (l.toList.map meas).prod) r with ⟨rl, rr, vs⟩
        simp only [hres] at hrl hrr hbl hbr hvrl hvrr hrl_rk hrr_rk hvs
        have hjoin := joinWithVisits_spec meas hl.isBalanced hbl hvl hvrl
        rcases hjres : joinWithVisits l rl with ⟨ll, vj⟩
        simp only [hjres] at hjoin ⊢
        rcases hjoin with ⟨hjl, hjb, hjv, hj_min, hj_max, hj_v⟩
        have hlr_eq : l.rank = n + 1 := hl.rank_eq
        have hidx := findPrefixIdx_append_of_false meas hp l.toList r.toList acc hpaf
        refine ⟨?_, ?_, hjb, hbr, hjv, hvrr, by rw [hlr_eq] at hj_max; omega, by omega, ?_⟩
        · rw [hjl, hrl, hidx, take_append_add]
        · rw [hrr, hidx, drop_append_add]
        · have hj_min' : n + 1 ≤ ll.rank := by rw [hlr_eq] at hj_min; omega
          have hj_v' : vj ≤ n + 1 - rl.rank + 2 := by rw [hlr_eq] at hj_v; omega
          omega
  | @node3 n cs ch c l m r hl hm hr ihl ihm ihr =>
      have hvl := hv.left_of_node3
      have hvm := hv.mid_of_node3
      have hvr := hv.right_of_node3
      rw [splitWithVisits]
      simp only [toList_node3, hvl.cachedMeasure_eq_prod, hvm.cachedMeasure_eq_prod]
      by_cases hpa : p (acc * (l.toList.map meas).prod) = true
      · -- Step: 3-node split falls in left child `l`; join `lr` onto `mkNode2 m r`.
        simp only [hpa, ↓reduceIte, List.append_assoc]
        rcases ihl hvl acc with ⟨hll, hlr, hbl, hbr, hvll, hvlr, hrl, hrr, hvs⟩
        rcases hres : splitWithVisits p acc l with ⟨ll, lr, vs⟩
        simp only [hres] at hll hlr hbl hbr hvll hvlr hrl hrr hvs
        have hbm2 : IsBalancedAt (mkNode2 m r) (n + 1) := hm.mkNode2 hr
        have hvm2 : IsValidCache meas (mkNode2 m r) := hvm.mkNode2 hvr
        have hjoin := joinWithVisits_spec meas hbr hbm2.isBalanced hvlr hvm2
        have hrank_eq := joinWithVisits_left_mkNode2_rank_eq meas hbr hm hr hvlr hvm hvr hrr
        rcases hjres : joinWithVisits lr (mkNode2 m r) with ⟨rr, vj⟩
        simp only [hjres] at hjoin hrank_eq ⊢
        rcases hjoin with ⟨hjl, hjb, hjv, _, _, hj_v⟩
        have hm2r : (mkNode2 m r).rank = n + 2 := hbm2.rank_eq
        have hidx := findPrefixIdx_append_of_true meas l.toList (m.toList ++ r.toList) acc
          hl.toList_ne_nil hpa
        refine ⟨?_, ?_, hbl, hjb, hvll, hjv, by omega, by omega, ?_⟩
        · rw [hll, hidx.1, List.take_append_of_le_length hidx.2.le]
        · rw [hjl, hlr, toList_mkNode2, hidx.1, List.drop_append_of_le_length hidx.2.le]
        · have hj_v' : vj ≤ n + 2 - lr.rank + 2 := by rw [hm2r] at hj_v; omega
          omega
      · have hpaf : p (acc * (l.toList.map meas).prod) = false := Bool.eq_false_iff.mpr hpa
        simp only [hpaf, Bool.false_eq_true, ↓reduceIte]
        by_cases hpm : p (acc * (l.toList.map meas).prod * (m.toList.map meas).prod) = true
        · -- Step: 3-node split falls in middle child `m`; perform two height-matched joins.
          simp only [hpm, ↓reduceIte, List.append_assoc]
          rcases ihm hvm (acc * (l.toList.map meas).prod) with
            ⟨hml, hmr, hbm, hbmr, hvml, hvmr, hml_rk, hmr_rk, hvs⟩
          rcases hres : splitWithVisits p (acc * (l.toList.map meas).prod) m with ⟨ml, mr, vs⟩
          simp only [hres] at hml hmr hbm hbmr hvml hvmr hml_rk hmr_rk hvs
          have hjoin₁ := joinWithVisits_spec meas hl.isBalanced hbm hvl hvml
          have hjoin₂ := joinWithVisits_spec meas hbmr hr.isBalanced hvmr hvr
          rcases hjres₁ : joinWithVisits l ml with ⟨ll, vj₁⟩
          rcases hjres₂ : joinWithVisits mr r with ⟨rr, vj₂⟩
          simp only [hjres₁, hjres₂] at hjoin₁ hjoin₂ ⊢
          rcases hjoin₁ with ⟨hj₁_l, hj₁_b, hj₁_v, hj₁_min, hj₁_max, hj₁_vs⟩
          rcases hjoin₂ with ⟨hj₂_l, hj₂_b, hj₂_v, hj₂_min, hj₂_max, hj₂_vs⟩
          have hlr_eq : l.rank = n + 1 := hl.rank_eq
          have hrr_eq : r.rank = n + 1 := hr.rank_eq
          have hidx₁ := findPrefixIdx_append_of_false meas hp l.toList (m.toList ++ r.toList) acc
            hpaf
          have hidx₂ := findPrefixIdx_append_of_true meas m.toList r.toList
            (acc * (l.toList.map meas).prod) hm.toList_ne_nil hpm
          refine ⟨?_, ?_, hj₁_b, hj₂_b, hj₁_v, hj₂_v,
            by rw [hlr_eq] at hj₁_max; omega, by rw [hrr_eq] at hj₂_max; omega, ?_⟩
          · rw [hj₁_l, hml, hidx₁, take_append_add, hidx₂.1,
              List.take_append_of_le_length hidx₂.2.le]
          · rw [hj₂_l, hmr, hidx₁, drop_append_add, hidx₂.1,
              List.drop_append_of_le_length hidx₂.2.le]
          · have hmin₁ : n + 1 ≤ ll.rank := by rw [hlr_eq] at hj₁_min; omega
            have hmin₂ : n + 1 ≤ rr.rank := by rw [hrr_eq] at hj₂_min; omega
            have hv₁' : vj₁ ≤ n + 1 - ml.rank + 2 := by rw [hlr_eq] at hj₁_vs; omega
            have hv₂' : vj₂ ≤ n + 1 - mr.rank + 2 := by rw [hrr_eq] at hj₂_vs; omega
            omega
        · -- Step: 3-node split falls in right child `r`; join `mkNode2 l m` with `rl`.
          have hpmf : p (acc * (l.toList.map meas).prod * (m.toList.map meas).prod) = false :=
            Bool.eq_false_iff.mpr hpm
          simp only [hpmf, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
          rcases ihr hvr (acc * (l.toList.map meas).prod * (m.toList.map meas).prod) with
            ⟨hrl, hrr, hbrl, hbrr, hvrl, hvrr, hrl_rk, hrr_rk, hvs⟩
          rcases hres : splitWithVisits p
              (acc * (l.toList.map meas).prod * (m.toList.map meas).prod) r with ⟨rl, rr, vs⟩
          simp only [hres] at hrl hrr hbrl hbrr hvrl hvrr hrl_rk hrr_rk hvs
          have hbm2 : IsBalancedAt (mkNode2 l m) (n + 1) := hl.mkNode2 hm
          have hvm2 : IsValidCache meas (mkNode2 l m) := hvl.mkNode2 hvm
          have hjoin := joinWithVisits_spec meas hbm2.isBalanced hbrl hvm2 hvrl
          have hrank_eq := joinWithVisits_right_mkNode2_rank_eq meas hl hm hbrl hvl hvm hvrl
            hrl_rk
          rcases hjres : joinWithVisits (mkNode2 l m) rl with ⟨ll, vj⟩
          simp only [hjres] at hjoin hrank_eq ⊢
          rcases hjoin with ⟨hjl, hjb, hjv, _, _, hj_v⟩
          have hm2r : (mkNode2 l m).rank = n + 2 := hbm2.rank_eq
          have hidx₁ := findPrefixIdx_append_of_false meas hp l.toList (m.toList ++ r.toList) acc
            hpaf
          have hidx₂ := findPrefixIdx_append_of_false meas hp m.toList r.toList
            (acc * (l.toList.map meas).prod) hpmf
          refine ⟨?_, ?_, hjb, hbrr, hjv, hvrr, by omega, by omega, ?_⟩
          · rw [hjl, toList_mkNode2, hrl, hidx₁, take_append_add, hidx₂,
              take_append_add, List.append_assoc]
          · rw [hrr, hidx₁, drop_append_add, hidx₂, drop_append_add]
          · have hj_v' : vj ≤ n + 2 - rl.rank + 2 := by rw [hm2r] at hj_v; omega
            omega

/-- Complete correctness, balance, cache validity, and $O(\log n)$ worst-case visit-count
specification for `splitWithVisits`. -/
theorem splitWithVisits_spec [Monoid μ] (meas : α → μ)
    {p : μ → Bool} (hp : ∀ a b : μ, p a = true → p (a * b) = true)
    {t : TwoThreeTree α μ} (hb : t.IsBalanced) (hv : IsValidCache meas t) (acc : μ) :
    let (ll, rr, v) := splitWithVisits p acc t
    ll.toList = t.toList.take (findPrefixIdx meas p acc t.toList) ∧
      rr.toList = t.toList.drop (findPrefixIdx meas p acc t.toList) ∧
      ll.IsBalanced ∧ rr.IsBalanced ∧
      IsValidCache meas ll ∧ IsValidCache meas rr ∧
      v ≤ 7 * t.height + 2 := by
  rcases hb with rfl | ⟨h, hb⟩
  · simp [splitWithVisits, IsValidCache.empty]
  · have hspec := splitWithVisits_spec_balancedAt meas hp hb hv acc
    rcases hres : splitWithVisits p acc t with ⟨ll, rr, v⟩
    simp only [hres] at hspec
    rcases hspec with ⟨hll, hrr, hbl, hbr, hvl, hvr, hrl, hrrk, hv_le⟩
    rw [hb.height_eq]
    exact ⟨hll, hrr, hbl, hbr, hvl, hvr, by omega⟩

/-- Left subtree of `splitWithVisits` equals `t.toList.take (findPrefixIdx meas p acc t.toList)`.
-/
theorem splitWithVisits_fst_toList [Monoid μ] (meas : α → μ)
    {p : μ → Bool} (hp : ∀ a b : μ, p a = true → p (a * b) = true)
    {t : TwoThreeTree α μ} (hb : t.IsBalanced) (hv : IsValidCache meas t) (acc : μ) :
    (splitWithVisits p acc t).1.toList = t.toList.take (findPrefixIdx meas p acc t.toList) :=
  (splitWithVisits_spec meas hp hb hv acc).1

/-- Right subtree of `splitWithVisits` equals `t.toList.drop (findPrefixIdx meas p acc t.toList)`.
-/
theorem splitWithVisits_snd_toList [Monoid μ] (meas : α → μ)
    {p : μ → Bool} (hp : ∀ a b : μ, p a = true → p (a * b) = true)
    {t : TwoThreeTree α μ} (hb : t.IsBalanced) (hv : IsValidCache meas t) (acc : μ) :
    (splitWithVisits p acc t).2.1.toList = t.toList.drop (findPrefixIdx meas p acc t.toList) :=
  (splitWithVisits_spec meas hp hb hv acc).2.1

/-- Both subtrees produced by `splitWithVisits` are balanced. -/
theorem splitWithVisits_isBalanced [Monoid μ] (meas : α → μ)
    {p : μ → Bool} (hp : ∀ a b : μ, p a = true → p (a * b) = true)
    {t : TwoThreeTree α μ} (hb : t.IsBalanced) (hv : IsValidCache meas t) (acc : μ) :
    (splitWithVisits p acc t).1.IsBalanced ∧ (splitWithVisits p acc t).2.1.IsBalanced :=
  ⟨(splitWithVisits_spec meas hp hb hv acc).2.2.1,
    (splitWithVisits_spec meas hp hb hv acc).2.2.2.1⟩

/-- Both subtrees produced by `splitWithVisits` have valid caches. -/
theorem splitWithVisits_isValidCache [Monoid μ] (meas : α → μ)
    {p : μ → Bool} (hp : ∀ a b : μ, p a = true → p (a * b) = true)
    {t : TwoThreeTree α μ} (hb : t.IsBalanced) (hv : IsValidCache meas t) (acc : μ) :
    IsValidCache meas (splitWithVisits p acc t).1 ∧
      IsValidCache meas (splitWithVisits p acc t).2.1 :=
  ⟨(splitWithVisits_spec meas hp hb hv acc).2.2.2.2.1,
    (splitWithVisits_spec meas hp hb hv acc).2.2.2.2.2.1⟩

/-- `splitWithVisits` visits at most `7 * t.height + 2` nodes in the worst case. -/
theorem splitWithVisits_visits_le [Monoid μ] (meas : α → μ)
    {p : μ → Bool} (hp : ∀ a b : μ, p a = true → p (a * b) = true)
    {t : TwoThreeTree α μ} (hb : t.IsBalanced) (hv : IsValidCache meas t) (acc : μ) :
    (splitWithVisits p acc t).2.2 ≤ 7 * t.height + 2 :=
  (splitWithVisits_spec meas hp hb hv acc).2.2.2.2.2.2

/-- On balanced trees, `splitWithVisits` visits at most `7 * Nat.clog 2 (t.size + 1) + 2` nodes.
-/
theorem splitWithVisits_visits_le_clog [Monoid μ] (meas : α → μ)
    {p : μ → Bool} (hp : ∀ a b : μ, p a = true → p (a * b) = true)
    {t : TwoThreeTree α μ} (hb : t.IsBalanced) (hv : IsValidCache meas t) (acc : μ) :
    (splitWithVisits p acc t).2.2 ≤ 7 * Nat.clog 2 (t.size + 1) + 2 := by
  have h1 := splitWithVisits_visits_le meas hp hb hv acc
  have h2 := hb.height_le_clog
  omega

end SplitAndTakePrefix

section Witness

private lemma isBalancedAt_size_le_pow_three {α μ : Type*} :
    ∀ {t : TwoThreeTree α μ} {h : ℕ}, IsBalancedAt t h → t.size ≤ 3 ^ h
  | _, _, .leaf _ _ => by simp
  | _, _, .node2 hl hr => by
      have h1 := isBalancedAt_size_le_pow_three hl
      have h2 := isBalancedAt_size_le_pow_three hr
      simp only [size_node2, Nat.pow_succ']
      omega
  | _, _, .node3 hl hm hr => by
      have h1 := isBalancedAt_size_le_pow_three hl
      have h2 := isBalancedAt_size_le_pow_three hm
      have h3 := isBalancedAt_size_le_pow_three hr
      simp only [size_node3, Nat.pow_succ']
      omega

/-- Non-degenerate height-2 balanced 2-3 tree witness over `Multiplicative ℕ` verifying
`searchPrefixWithVisits`, `takePrefixWithVisits`, and `splitWithVisits` together with height,
balance, cache validity, and visit bounds. -/
theorem split_heightTwo_witness :
    let meas : ℕ → Multiplicative ℕ := Multiplicative.ofAdd
    let p : Multiplicative ℕ → Bool := fun m ↦ decide (6 ≤ m.toAdd)
    let xs : List ℕ := [1, 2, 3, 4, 5]
    let t := ofList meas xs
    t.height = 2 ∧
      t.IsBalanced ∧
      IsValidCache meas t ∧
      (searchPrefixWithVisits p 1 t).1 = 2 ∧
      (takePrefixWithVisits p 1 t).1.toList = [1, 2] ∧
      (splitWithVisits p 1 t).1.toList = [1, 2] ∧
      (splitWithVisits p 1 t).2.1.toList = [3, 4, 5] ∧
      (takePrefixWithVisits p 1 t).2 ≤ 4 * t.height + 2 ∧
      (splitWithVisits p 1 t).2.2 ≤ 7 * t.height + 2 := by
  intro meas p xs t
  have hb : t.IsBalanced := ofList_isBalanced meas xs
  have hv : IsValidCache meas t := ofList_isValidCache meas xs
  have hp : ∀ a b : Multiplicative ℕ, p a = true → p (a * b) = true := by
    intro a b ha
    simp only [p, decide_eq_true_eq] at ha ⊢
    exact ha.trans (Nat.le_add_right _ _)
  have hht : t.height = 2 := by
    have hsize : t.size = 5 := by
      rw [← length_toList, ofList_toList]
      rfl
    rcases hb with hemp | ⟨h, hbat⟩
    · simp [hemp] at hsize
    · have hlo : 2 ^ h ≤ 5 := hsize ▸ hbat.pow_two_le_size
      have hhi : 5 ≤ 3 ^ h := hsize ▸ isBalancedAt_size_le_pow_three hbat
      have hh : h = 2 := by
        match h with
        | 0 | 1 => simp at hhi
        | 2 => rfl
        | h'' + 3 =>
            have h8 : 8 ≤ 2 ^ (h'' + 3) :=
              (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide) (by omega))
            exact absurd (h8.trans hlo) (by decide)
      exact hbat.height_eq.trans hh
  have hidx : findPrefixIdx meas p 1 xs = 2 := by decide
  refine ⟨hht, hb, hv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [searchPrefixWithVisits_fst_eq meas hp hb hv 1, ofList_toList, hidx]
  · rw [takePrefixWithVisits_toList meas hp hb hv 1, ofList_toList, hidx]
    rfl
  · rw [splitWithVisits_fst_toList meas hp hb hv 1, ofList_toList, hidx]
    rfl
  · rw [splitWithVisits_snd_toList meas hp hb hv 1, ofList_toList, hidx]
    rfl
  · exact takePrefixWithVisits_visits_le meas hp hb hv 1
  · exact splitWithVisits_visits_le meas hp hb hv 1

end Witness

end TwoThreeTree

end Data

section ConvenienceAPI

open Data
open Data.TwoThreeTree

namespace PaperLib.Data.TwoThreeTree

variable {α : Type*} {μ : Type*}

/-- Exactness of `searchPrefix` against `findPrefixIdx` for any balanced, cache-valid
2-3 tree and right-monotone summary predicate `p`. -/
theorem searchPrefix_eq_findPrefixIdx [Monoid μ] (meas : α → μ)
    {p : μ → Bool} (hp : ∀ a b : μ, p a = true → p (a * b) = true)
    {t : TwoThreeTree α μ} (hb : t.IsBalanced) (hv : IsValidCache meas t)
    (acc : μ) :
    searchPrefix p acc t = findPrefixIdx meas p acc t.toList :=
  searchPrefixWithVisits_fst_eq meas hp hb hv acc

/-- `takePrefix` extracts `t.toList.take (findPrefixIdx meas p acc t.toList)`. -/
theorem takePrefix_toList [Monoid μ] (meas : α → μ)
    {p : μ → Bool} (hp : ∀ a b : μ, p a = true → p (a * b) = true)
    {t : TwoThreeTree α μ} (hb : t.IsBalanced) (hv : IsValidCache meas t)
    (acc : μ) :
    (takePrefix p acc t).toList = t.toList.take (findPrefixIdx meas p acc t.toList) :=
  takePrefixWithVisits_toList meas hp hb hv acc

/-- `takePrefix` preserves `IsBalanced`. -/
theorem takePrefix_isBalanced [Monoid μ] (meas : α → μ)
    {p : μ → Bool} (hp : ∀ a b : μ, p a = true → p (a * b) = true)
    {t : TwoThreeTree α μ} (hb : t.IsBalanced) (hv : IsValidCache meas t)
    (acc : μ) :
    (takePrefix p acc t).IsBalanced :=
  takePrefixWithVisits_isBalanced meas hp hb hv acc

/-- `takePrefix` preserves `IsValidCache`. -/
theorem takePrefix_isValidCache [Monoid μ] (meas : α → μ)
    {p : μ → Bool} (hp : ∀ a b : μ, p a = true → p (a * b) = true)
    {t : TwoThreeTree α μ} (hb : t.IsBalanced) (hv : IsValidCache meas t)
    (acc : μ) :
    IsValidCache meas (takePrefix p acc t) :=
  takePrefixWithVisits_isValidCache meas hp hb hv acc

/-- Left subtree of `split` equals `t.toList.take (findPrefixIdx meas p acc t.toList)`. -/
theorem split_fst_toList [Monoid μ] (meas : α → μ)
    {p : μ → Bool} (hp : ∀ a b : μ, p a = true → p (a * b) = true)
    {t : TwoThreeTree α μ} (hb : t.IsBalanced) (hv : IsValidCache meas t)
    (acc : μ) :
    (split p acc t).1.toList = t.toList.take (findPrefixIdx meas p acc t.toList) :=
  splitWithVisits_fst_toList meas hp hb hv acc

/-- Right subtree of `split` equals `t.toList.drop (findPrefixIdx meas p acc t.toList)`. -/
theorem split_snd_toList [Monoid μ] (meas : α → μ)
    {p : μ → Bool} (hp : ∀ a b : μ, p a = true → p (a * b) = true)
    {t : TwoThreeTree α μ} (hb : t.IsBalanced) (hv : IsValidCache meas t)
    (acc : μ) :
    (split p acc t).2.toList = t.toList.drop (findPrefixIdx meas p acc t.toList) :=
  splitWithVisits_snd_toList meas hp hb hv acc

/-- Both subtrees produced by `split` are balanced. -/
theorem split_isBalanced [Monoid μ] (meas : α → μ)
    {p : μ → Bool} (hp : ∀ a b : μ, p a = true → p (a * b) = true)
    {t : TwoThreeTree α μ} (hb : t.IsBalanced) (hv : IsValidCache meas t)
    (acc : μ) :
    (split p acc t).1.IsBalanced ∧ (split p acc t).2.IsBalanced :=
  splitWithVisits_isBalanced meas hp hb hv acc

/-- Both subtrees produced by `split` have valid caches. -/
theorem split_isValidCache [Monoid μ] (meas : α → μ)
    {p : μ → Bool} (hp : ∀ a b : μ, p a = true → p (a * b) = true)
    {t : TwoThreeTree α μ} (hb : t.IsBalanced) (hv : IsValidCache meas t)
    (acc : μ) :
    IsValidCache meas (split p acc t).1 ∧ IsValidCache meas (split p acc t).2 :=
  splitWithVisits_isValidCache meas hp hb hv acc

end PaperLib.Data.TwoThreeTree

end ConvenienceAPI

end
