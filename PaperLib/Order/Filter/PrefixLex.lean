/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.PiLex

/-!
# Finite-Prefix Nondecreasing Rearrangements and Lexicographic Filter Orders

This module develops nondecreasing rearrangements of finite tuples and initial sequence prefixes
over an arbitrary linearly ordered type `α`, establishes lexicographic comparison criteria under
pointwise dominance and threshold-raising perturbations, and constructs filter-induced
lexicographic preorders and ultrafilter total orders on infinite sequences `ℕ → α`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Order.sortedTuple`: the nondecreasing rearrangement `x ∘ Tuple.sort x` of a finite tuple
  `x : Fin n → α`.
* `Order.sortedPrefix`: the nondecreasing rearrangement of the initial `n` coordinates of a
  sequence `x : ℕ → α`.
* `Order.prefixLexLE`: the filter-induced lexicographic preorder on `ℕ → α` comparing sorted
  finite prefixes along a filter `F : Filter ℕ`.

## Main results

* `Order.monotone_sortedTuple`, `Order.sortedTuple_comp_perm`,
  `Order.sortedTuple_eq_self_of_monotone`, `Order.sortedTuple_apply_le_iff`,
  `Order.sortedTuple_apply_lt_iff`: monotonicity, permutation invariance, uniqueness, and
  sublevel-set cardinality characterizations of `Order.sortedTuple`.
* `Order.sortedTuple_mono`, `Order.toLex_sortedTuple_le_of_pointwise_le`,
  `Order.toLex_sortedTuple_lt_of_threshold`: pointwise and strict threshold-raising lexicographic
  comparison theorems for sorted finite tuples.
* `Order.sortedPrefix_swap`, `Order.sortedPrefix_le_of_pointwise_le`,
  `Order.sortedPrefix_lt_lex_of_threshold`: transposition invariance, pointwise dominance, and
  eventual strict threshold increase for sorted sequence prefixes.
* `Order.prefixLexLE_refl`, `Order.prefixLexLE_trans`, `Order.prefixLexLT_of_eventually_lt`,
  `Order.prefixLexLT_of_cofinite_le`, `Order.prefixLexLE_total_ultrafilter`: preorder structure,
  strict monotonicity along proper and cofinite filters, and ultrafilter totality of
  `Order.prefixLexLE`.

## References

* B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, ISBN 978-0-521-78451-1, doi:10.1017/CBO9780511809088.
* W. W. Comfort and S. Negrepontis, *The Theory of Ultrafilters*, Springer, 1974,
  ISBN 3-540-06604-7, doi:10.1007/978-3-642-65780-1.
* Ram S. Dubey, Giorgio Laguzzi, *Equitable preference relations on infinite utility streams*,
  arXiv:2012.06481 (2020) (source licensed under CC BY 4.0).

## Tags

finite tuple sorting, nondecreasing rearrangement, lexicographic order, filter, ultrafilter
-/

public section

namespace Order

section SortedTuple

variable {α : Type*} [LinearOrder α]

/-- The nondecreasing rearrangement `x ∘ Tuple.sort x` of a finite tuple `x : Fin n → α`. -/
@[expose] noncomputable def sortedTuple {n : ℕ} (x : Fin n → α) : Fin n → α :=
  x ∘ Tuple.sort x

/-- Definitional unfolding of `Order.sortedTuple`. -/
theorem sortedTuple_def {n : ℕ} (x : Fin n → α) :
    sortedTuple x = x ∘ Tuple.sort x :=
  rfl

/-- `Order.sortedTuple x` is monotone nondecreasing. -/
theorem monotone_sortedTuple {n : ℕ} (x : Fin n → α) : Monotone (sortedTuple x) :=
  Tuple.monotone_sort x

/-- Permuting coordinates does not change `Order.sortedTuple x`. -/
@[simp, grind =]
theorem sortedTuple_comp_perm {n : ℕ} (x : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    sortedTuple (x ∘ σ) = sortedTuple x :=
  Tuple.comp_perm_comp_sort_eq_comp_sort

/-- If `x` is already nondecreasing, then `Order.sortedTuple x = x`. -/
theorem sortedTuple_eq_self_of_monotone {n : ℕ} {x : Fin n → α} (hx : Monotone x) :
    sortedTuple x = x :=
  @Tuple.unique_monotone n α _ x (Tuple.sort x) (Equiv.refl (Fin n))
    (monotone_sortedTuple x) hx

private lemma card_filter_sortedTuple {n : ℕ} (x : Fin n → α) (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i : Fin n ↦ p (sortedTuple x i)).card =
      (Finset.univ.filter fun i : Fin n ↦ p (x i)).card := by
  refine Finset.card_bij (fun i _ ↦ Tuple.sort x i) (fun i hi ↦ ?_)
    (fun _ _ _ _ heq ↦ (Tuple.sort x).injective heq) (fun k hk ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨(Tuple.sort x).symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      (Tuple.sort x).apply_symm_apply k⟩
    simpa only [sortedTuple, Function.comp_apply, Equiv.apply_symm_apply] using hk

private lemma card_filter_le_eq_card_lt_add_card_eq {n : ℕ} (z : Fin n → α) (h : α) :
    (Finset.univ.filter fun i : Fin n ↦ z i ≤ h).card =
      (Finset.univ.filter fun i : Fin n ↦ z i < h).card +
        (Finset.univ.filter fun i : Fin n ↦ z i = h).card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, le_iff_lt_or_eq]
  · rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact hi₁.ne hi₂

/-- Sublevel-set cardinality characterization of `Order.sortedTuple x j ≤ a`. -/
theorem sortedTuple_apply_le_iff {n : ℕ} (x : Fin n → α) (j : Fin n) (a : α) :
    sortedTuple x j ≤ a ↔
      (j : ℕ) < (Finset.univ.filter fun i : Fin n ↦ x i ≤ a).card := by
  classical
  rw [← card_filter_sortedTuple x (· ≤ a),
    Tuple.lt_card_le_iff_apply_le_of_monotone (monotone_sortedTuple x)]

/-- Strict sublevel-set cardinality characterization of `Order.sortedTuple x j < a`. -/
theorem sortedTuple_apply_lt_iff {n : ℕ} (x : Fin n → α) (j : Fin n) (a : α) :
    sortedTuple x j < a ↔
      (j : ℕ) < (Finset.univ.filter fun i : Fin n ↦ x i < a).card := by
  classical
  rw [← card_filter_sortedTuple x (· < a),
    Tuple.lt_card_lt_iff_apply_lt_of_monotone (monotone_sortedTuple x)]

/-- Pointwise dominance `∀ j, x j ≤ y j` is preserved by `Order.sortedTuple`. -/
theorem sortedTuple_mono {n : ℕ} {x y : Fin n → α} (h : ∀ j, x j ≤ y j) :
    ∀ j, sortedTuple x j ≤ sortedTuple y j := by
  classical
  intro j
  rw [sortedTuple_apply_le_iff]
  have hj : (j : ℕ) < (Finset.univ.filter fun i : Fin n ↦ y i ≤ sortedTuple y j).card :=
    (sortedTuple_apply_le_iff y j (sortedTuple y j)).mp le_rfl
  refine hj.trans_le (Finset.card_le_card fun i hi ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact (h i).trans hi

/-- Lexicographic monotonicity under pointwise dominance for `Order.sortedTuple`. -/
theorem toLex_sortedTuple_le_of_pointwise_le {n : ℕ} {x y : Fin n → α} (h : ∀ j, x j ≤ y j) :
    toLex (sortedTuple x) ≤ toLex (sortedTuple y) :=
  Pi.toLex_monotone (sortedTuple_mono h)

/-- Strict lexicographic increase of `Order.sortedTuple` when values below `h` stay fixed, values
above `h` stay above `h`, values at `h` never drop below `h`, and strictly fewer coordinates equal
`h` in `y` than in `x`. -/
theorem toLex_sortedTuple_lt_of_threshold {n : ℕ} {x y : Fin n → α} (h : α)
    (hlt_eq : ∀ i, x i < h → y i = x i)
    (heq_ge : ∀ i, x i = h → h ≤ y i)
    (hgt_gt : ∀ i, h < x i → h < y i)
    (hcard : (Finset.univ.filter fun i : Fin n ↦ y i = h).card <
      (Finset.univ.filter fun i : Fin n ↦ x i = h).card) :
    toLex (sortedTuple x) < toLex (sortedTuple y) := by
  classical
  -- Step 1: Identify sublevel counts below and at the threshold `h`.
  have hy_lt_iff : ∀ i, y i < h ↔ x i < h := by
    intro i
    refine ⟨fun hy ↦ ?_, fun hx ↦ (hlt_eq i hx).symm ▸ hx⟩
    rcases lt_trichotomy (x i) h with hx | hx | hx
    · exact hx
    · exact ((heq_ge i hx).not_gt hy).elim
    · exact ((hgt_gt i hx).not_gt hy).elim
  have hfilter_lt_eq :
      (Finset.univ.filter fun i : Fin n ↦ y i < h) =
        (Finset.univ.filter fun i : Fin n ↦ x i < h) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hy_lt_iff i]
  have hfilter_le_y :
      (Finset.univ.filter fun i : Fin n ↦ y i ≤ h).card =
        (Finset.univ.filter fun i : Fin n ↦ x i < h).card +
          (Finset.univ.filter fun i : Fin n ↦ y i = h).card := by
    rw [card_filter_le_eq_card_lt_add_card_eq, hfilter_lt_eq]
  have hfilter_le_x :
      (Finset.univ.filter fun i : Fin n ↦ x i ≤ h).card =
        (Finset.univ.filter fun i : Fin n ↦ x i < h).card +
          (Finset.univ.filter fun i : Fin n ↦ x i = h).card :=
    card_filter_le_eq_card_lt_add_card_eq x h
  set p := (Finset.univ.filter fun i : Fin n ↦ x i < h).card
  set q := (Finset.univ.filter fun i : Fin n ↦ y i = h).card
  set r := (Finset.univ.filter fun i : Fin n ↦ x i = h).card
  have hle_card_x : p + r ≤ n := by
    rw [← hfilter_le_x]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ x i ≤ h)
  let k₀ : Fin n := ⟨p + q, by omega⟩
  refine ⟨k₀, fun i hik ↦ ?_, ?_⟩
  -- Step 2: Show agreement on all sorted coordinates `i < p + q`.
  · change sortedTuple x i = sortedTuple y i
    have hi_lt : (i : ℕ) < p + q := hik
    by_cases hip : (i : ℕ) < p
    · have hxi_lt : sortedTuple x i < h := (sortedTuple_apply_lt_iff x i h).mpr hip
      have hyi_lt : sortedTuple y i < h :=
        (sortedTuple_apply_lt_iff y i h).mpr (by rw [hfilter_lt_eq]; exact hip)
      have hsub_eq : ∀ a : α, a < h →
          (Finset.univ.filter fun j : Fin n ↦ x j ≤ a).card =
            (Finset.univ.filter fun j : Fin n ↦ y j ≤ a).card := by
        intro a ha
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
        · rw [hlt_eq j (lt_of_le_of_lt hj ha)]
          exact hj
        · have hjx : x j < h := (hy_lt_iff j).mp (lt_of_le_of_lt hj ha)
          rwa [← hlt_eq j hjx]
      have hle₁ : sortedTuple x i ≤ sortedTuple y i := by
        rw [sortedTuple_apply_le_iff, hsub_eq _ hyi_lt, ← sortedTuple_apply_le_iff]
      have hle₂ : sortedTuple y i ≤ sortedTuple x i := by
        rw [sortedTuple_apply_le_iff, ← hsub_eq _ hxi_lt, ← sortedTuple_apply_le_iff]
      exact le_antisymm hle₁ hle₂
    · push Not at hip
      have hxi_le : sortedTuple x i ≤ h :=
        (sortedTuple_apply_le_iff x i h).mpr (by rw [hfilter_le_x]; omega)
      have hxi_ge : h ≤ sortedTuple x i :=
        not_lt.mp fun hlt ↦ not_lt_of_ge hip ((sortedTuple_apply_lt_iff x i h).mp hlt)
      have hyi_le : sortedTuple y i ≤ h :=
        (sortedTuple_apply_le_iff y i h).mpr (by rw [hfilter_le_y]; omega)
      have hyi_ge : h ≤ sortedTuple y i :=
        not_lt.mp fun hlt ↦ by
          have hy_lt_p : (i : ℕ) < p := by
            dsimp only [p]
            rw [← hfilter_lt_eq]
            exact (sortedTuple_apply_lt_iff y i h).mp hlt
          exact not_lt_of_ge hip hy_lt_p
      exact (le_antisymm hxi_le hxi_ge).trans (le_antisymm hyi_le hyi_ge).symm
  -- Step 3: Establish strict separation `sortedTuple x k₀ ≤ h < sortedTuple y k₀` at `k₀ = p + q`.
  · change sortedTuple x k₀ < sortedTuple y k₀
    have hxk₀_le : sortedTuple x k₀ ≤ h :=
      (sortedTuple_apply_le_iff x k₀ h).mpr (by rw [hfilter_le_x]; change p + q < p + r; omega)
    have hyk₀_gt : h < sortedTuple y k₀ :=
      not_le.mp fun hle ↦ by
        have hlt_le : p + q < (Finset.univ.filter fun i : Fin n ↦ y i ≤ h).card :=
          (sortedTuple_apply_le_iff y k₀ h).mp hle
        rw [hfilter_le_y] at hlt_le
        omega
    exact lt_of_le_of_lt hxk₀_le hyk₀_gt

end SortedTuple

section SortedPrefix

variable {α : Type*} [LinearOrder α]

/-- Nondecreasing rearrangement of the initial `n` coordinates `(x 0, ..., x (n - 1))` of a
sequence `x : ℕ → α`. -/
@[expose] noncomputable def sortedPrefix (x : ℕ → α) (n : ℕ) : Fin n → α :=
  sortedTuple fun i : Fin n ↦ x i.val

/-- Definitional unfolding of `Order.sortedPrefix`. -/
theorem sortedPrefix_def (x : ℕ → α) (n : ℕ) :
    sortedPrefix x n = sortedTuple fun i : Fin n ↦ x i.val :=
  rfl

/-- Swapping two coordinates `i, j < n` leaves `Order.sortedPrefix x n` unchanged. -/
theorem sortedPrefix_swap (x : ℕ → α) {i j n : ℕ} (hi : i < n) (hj : j < n) :
    sortedPrefix (fun k ↦ x (Equiv.swap i j k)) n = sortedPrefix x n := by
  let i' : Fin n := ⟨i, hi⟩
  let j' : Fin n := ⟨j, hj⟩
  have hcomp : (fun k : Fin n ↦ x (Equiv.swap i j k.val)) =
      (fun k : Fin n ↦ x k.val) ∘ Equiv.swap i' j' := by
    ext k
    simp only [Function.comp_apply]
    congr 1
    by_cases hki : k.val = i
    · have hk' : k = i' := Fin.ext hki
      simp only [hk', i', j', Equiv.swap_apply_left]
    · by_cases hkj : k.val = j
      · have hk' : k = j' := Fin.ext hkj
        simp only [hk', i', j', Equiv.swap_apply_right]
      · have hk'1 : k ≠ i' := fun h ↦ hki (congrArg Fin.val h)
        have hk'2 : k ≠ j' := fun h ↦ hkj (congrArg Fin.val h)
        rw [Equiv.swap_apply_of_ne_of_ne hki hkj, Equiv.swap_apply_of_ne_of_ne hk'1 hk'2]
  rw [sortedPrefix_def, sortedPrefix_def, hcomp, sortedTuple_comp_perm]

/-- Pointwise dominance `∀ k, x k ≤ y k` implies lexicographic dominance of all sorted
prefixes. -/
theorem sortedPrefix_le_of_pointwise_le {x y : ℕ → α} (h : ∀ k, x k ≤ y k) (n : ℕ) :
    toLex (sortedPrefix x n) ≤ toLex (sortedPrefix y n) :=
  toLex_sortedTuple_le_of_pointwise_le fun j ↦ h j.val

/-- Strict lexicographic increase of `Order.sortedPrefix` for all `n > K` when `x K = h` and
`y K > h` while all coordinates `< h` are unchanged and no coordinate drops into or below `h`. -/
theorem sortedPrefix_lt_lex_of_threshold {x y : ℕ → α} (h : α) (K : ℕ)
    (hxK : x K = h) (hyK : h < y K)
    (hlt_eq : ∀ k, x k < h → y k = x k)
    (heq_ge : ∀ k, x k = h → h ≤ y k)
    (hgt_gt : ∀ k, h < x k → h < y k)
    {n : ℕ} (hn : K < n) :
    toLex (sortedPrefix x n) < toLex (sortedPrefix y n) := by
  classical
  refine toLex_sortedTuple_lt_of_threshold h (fun i hi ↦ hlt_eq i.val hi)
    (fun i hi ↦ heq_ge i.val hi) (fun i hi ↦ hgt_gt i.val hi) ?_
  refine Finset.card_lt_card ⟨fun i hi ↦ ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases lt_trichotomy (x i.val) h with hx | hx | hx
    · exact ((hlt_eq i.val hx ▸ hx).ne hi).elim
    · exact hx
    · exact ((hgt_gt i.val hx).ne' hi).elim
  · rw [Finset.not_subset]
    refine ⟨⟨K, hn⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hxK]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hyK.ne', not_false_eq_true]

end SortedPrefix

section PrefixLexFilter

variable {α : Type*} [LinearOrder α]

/-- Lexicographic preorder relation on `ℕ → α` induced by a filter `F : Filter ℕ` on sorted finite
prefixes: `x ≤_F y` iff `{n | toLex (sortedPrefix x n) ≤ toLex (sortedPrefix y n)} ∈ F`. -/
@[expose] def prefixLexLE (F : Filter ℕ) (x y : ℕ → α) : Prop :=
  {n : ℕ | toLex (sortedPrefix x n) ≤ toLex (sortedPrefix y n)} ∈ F

/-- Definitional unfolding of `Order.prefixLexLE`. -/
theorem prefixLexLE_def (F : Filter ℕ) (x y : ℕ → α) :
    prefixLexLE F x y ↔ {n : ℕ | toLex (sortedPrefix x n) ≤ toLex (sortedPrefix y n)} ∈ F :=
  Iff.rfl

/-- `Order.prefixLexLE F` is reflexive for any filter `F : Filter ℕ`. -/
theorem prefixLexLE_refl (F : Filter ℕ) (x : ℕ → α) : prefixLexLE F x x := by
  simp only [prefixLexLE, le_refl, Set.ofPred_true, Filter.univ_mem]

/-- `Order.prefixLexLE F` is transitive for any filter `F : Filter ℕ`. -/
theorem prefixLexLE_trans (F : Filter ℕ) {x y z : ℕ → α}
    (hxy : prefixLexLE F x y) (hyz : prefixLexLE F y z) : prefixLexLE F x z := by
  rw [prefixLexLE_def] at hxy hyz ⊢
  filter_upwards [hxy, hyz] with n hnxy hnyz
  exact hnxy.trans hnyz

/-- If `F` is a proper filter and `sortedPrefix x n < sortedPrefix y n` lexicographically
`F`-almost everywhere, then `x` is strictly below `y` in `Order.prefixLexLE F`. -/
theorem prefixLexLT_of_eventually_lt {F : Filter ℕ} [Filter.NeBot F] {x y : ℕ → α}
    (h : {n : ℕ | toLex (sortedPrefix x n) < toLex (sortedPrefix y n)} ∈ F) :
    prefixLexLE F x y ∧ ¬ prefixLexLE F y x := by
  refine ⟨?_, ?_⟩
  · rw [prefixLexLE_def]
    filter_upwards [h] with n hn
    exact le_of_lt hn
  · intro hyx
    rw [prefixLexLE_def] at hyx
    have hemp : (∅ : Set ℕ) ∈ F := by
      filter_upwards [h, hyx] with n hlt hle
      exact hlt.not_ge hle
    exact Filter.empty_notMem F hemp

/-- If `F` is a proper filter containing all cofinite subsets (`F ≤ Filter.cofinite`) and
`sortedPrefix x n < sortedPrefix y n` lexicographically for all sufficiently large `n`, then `x` is
strictly below `y` in `Order.prefixLexLE F`. -/
theorem prefixLexLT_of_cofinite_le {F : Filter ℕ} [Filter.NeBot F]
    (hF : F ≤ Filter.cofinite) {x y : ℕ → α}
    (h : ∃ K, ∀ n ≥ K, toLex (sortedPrefix x n) < toLex (sortedPrefix y n)) :
    prefixLexLE F x y ∧ ¬ prefixLexLE F y x := by
  rcases h with ⟨K, hK⟩
  have hcof : {n : ℕ | K ≤ n} ∈ (Filter.cofinite : Filter ℕ) := by
    rw [Filter.mem_cofinite]
    refine (Finset.finite_toSet (Finset.range K)).subset fun n hn ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Finset.mem_coe, Finset.mem_range]
      at hn ⊢
    exact hn
  refine prefixLexLT_of_eventually_lt ?_
  filter_upwards [hF hcof] with n hn
  exact hK n hn

/-- When `U : Ultrafilter ℕ`, `Order.prefixLexLE (U : Filter ℕ)` is total. -/
theorem prefixLexLE_total_ultrafilter (U : Ultrafilter ℕ) (x y : ℕ → α) :
    prefixLexLE (U : Filter ℕ) x y ∨ prefixLexLE (U : Filter ℕ) y x := by
  rcases U.mem_or_compl_mem {n : ℕ | toLex (sortedPrefix x n) ≤ toLex (sortedPrefix y n)} with
    h | h
  · exact Or.inl h
  · refine Or.inr ?_
    rw [prefixLexLE_def]
    filter_upwards [h] with n hn
    exact le_of_not_ge hn

end PrefixLexFilter

end Order
