module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Sort

import Mathlib.Data.List.Chain

/-!
# Canonical Interval Partitions of Finite Sets of Natural Numbers

Decomposition of any finite set `s : Finset ℕ` into its unique strictly increasing chain of
maximal-length contiguous closed intervals `[i_x, j_x]` with `i_x ≤ j_x` and `j_x + 2 ≤ i_{x+1}`,
together with big-operator splitting, cardinality bounds, shift/union compatibility, and explicit
complement interval decompositions inside `Finset.Icc 1 r`.

## Main definitions

* `Finset.intervalPartition`: the canonical list of pairs `(i_x, j_x)` forming the maximal
  contiguous closed intervals of `s : Finset ℕ`.
* `Finset.intervalCount`: the number of maximal contiguous intervals `s.intervalPartition.length`.

## Main results

* `Finset.le_of_mem_intervalPartition`, `Finset.isChain_intervalPartition`,
  `Finset.mem_iff_exists_mem_intervalPartition`, `Finset.pairwise_disjoint_intervalPartition`:
  basic structural properties of `s.intervalPartition`.
* `Finset.intervalPartition_eq_of_isChain`: uniqueness of the maximal-interval chain covering `s`.
* `Finset.sum_eq_sum_intervalPartition`, `Finset.prod_eq_prod_intervalPartition`: splitting sums
  and products over `s` across `s.intervalPartition`.
* `Finset.card_eq_sum_intervalPartition`, `Finset.card_add_intervalCount_eq`,
  `Finset.card_add_intervalCount_le`: cardinality formulas and the bound
  `s.card + s.intervalCount ≤ b + 2 - a` for `s ⊆ Finset.Icc a b`.
* `Finset.intervalPartition_Icc`, `Finset.intervalCount_Icc`,
  `Finset.intervalPartition_map_addRightEmbedding`, `Finset.intervalCount_map_addRightEmbedding`,
  `Finset.intervalPartition_union_of_separated`, `Finset.intervalCount_union_of_separated`:
  behavior on intervals, right shifts, and separated unions.
* `Finset.intervalPartition_sdiff_Icc_one`, `Finset.intervalCount_sdiff_Icc_one`: explicit
  complement interval decomposition and interval count for `Finset.Icc 1 r \ s`.

## References

* Matt McClinton, *On the $q$-multiplicity of sums of distinct simple roots of
  $\mathfrak{sl}_{r+1}(\mathbb{C})$*, arXiv:2603.20053 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Finset

private def groupConsecutiveAux (lo hi : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => [(lo, hi)]
  | x :: xs =>
    if x = hi + 1 then groupConsecutiveAux lo x xs
    else (lo, hi) :: groupConsecutiveAux x x xs

/-- Tail-recursive grouping with the completed intervals accumulated in reverse order. -/
private def groupConsecutiveGo (lo hi : ℕ) (acc : List (ℕ × ℕ)) : List ℕ → List (ℕ × ℕ)
  | [] => ((lo, hi) :: acc).reverse
  | x :: xs =>
    if x = hi + 1 then groupConsecutiveGo lo x acc xs
    else groupConsecutiveGo x x ((lo, hi) :: acc) xs

private theorem groupConsecutiveGo_spec (lo hi : ℕ) (acc : List (ℕ × ℕ)) (xs : List ℕ) :
    groupConsecutiveGo lo hi acc xs = acc.reverse ++ groupConsecutiveAux lo hi xs := by
  induction xs generalizing lo hi acc with
  | nil => simp [groupConsecutiveGo, groupConsecutiveAux]
  | cons x xs ih =>
    simp only [groupConsecutiveGo, groupConsecutiveAux]
    split_ifs with h
    · exact ih lo x acc
    · rw [ih x x ((lo, hi) :: acc)]
      simp [List.reverse_cons, List.append_assoc]

private def groupConsecutive : List ℕ → List (ℕ × ℕ)
  | [] => []
  | x :: xs => groupConsecutiveGo x x [] xs

private lemma groupConsecutive_nil : groupConsecutive [] = [] := by
  rw [groupConsecutive]

private lemma groupConsecutive_cons (x : ℕ) (xs : List ℕ) :
    groupConsecutive (x :: xs) = groupConsecutiveAux x x xs := by
  simpa [groupConsecutive] using groupConsecutiveGo_spec x x [] xs

private lemma pairwise_lt_sort (s : Finset ℕ) : List.Pairwise (· < ·) (s.sort (· ≤ ·)) :=
  ((s.pairwise_sort (· ≤ ·)).and (s.sort_nodup (· ≤ ·))).imp
    fun h ↦ lt_of_le_of_ne h.1 h.2

/-- Canonical partition of `s : Finset ℕ` into maximal-length non-adjacent closed intervals
`[i_x, j_x]` with `i_x ≤ j_x` and `j_x + 2 ≤ i_{x+1}`. -/
def intervalPartition (s : Finset ℕ) : List (ℕ × ℕ) :=
  groupConsecutive (s.sort (· ≤ ·))

/-- Number of maximal contiguous intervals in the interval partition of `s : Finset ℕ`. -/
def intervalCount (s : Finset ℕ) : ℕ :=
  s.intervalPartition.length

/-- Defining equation for `Finset.intervalCount`. -/
theorem intervalCount_def (s : Finset ℕ) :
    s.intervalCount = s.intervalPartition.length := by
  rw [intervalCount]

@[simp]
theorem intervalPartition_empty : (∅ : Finset ℕ).intervalPartition = [] := by
  rw [intervalPartition, Finset.sort_empty, groupConsecutive_nil]

@[simp]
theorem intervalCount_empty : (∅ : Finset ℕ).intervalCount = 0 := by
  rw [intervalCount_def, intervalPartition_empty, List.length_nil]

@[simp]
theorem intervalPartition_singleton (a : ℕ) : ({a} : Finset ℕ).intervalPartition = [(a, a)] := by
  rw [intervalPartition, Finset.sort_singleton, groupConsecutive_cons, groupConsecutiveAux]

@[simp]
theorem intervalCount_singleton (a : ℕ) : ({a} : Finset ℕ).intervalCount = 1 := by
  rw [intervalCount_def, intervalPartition_singleton, List.length_singleton]

private lemma groupConsecutiveAux_ne_nil (lo hi : ℕ) (xs : List ℕ) :
    groupConsecutiveAux lo hi xs ≠ [] := by
  induction xs generalizing lo hi with
  | nil => simp [groupConsecutiveAux]
  | cons x xs ih =>
    unfold groupConsecutiveAux
    split_ifs
    · exact ih lo x
    · simp

theorem intervalPartition_eq_nil_iff {s : Finset ℕ} :
    s.intervalPartition = [] ↔ s = ∅ := by
  rw [intervalPartition]
  cases h : s.sort (· ≤ ·) with
  | nil =>
    have hs : s = ∅ := by
      rw [← Finset.card_eq_zero, ← Finset.length_sort (r := (· ≤ ·)), h, List.length_nil]
    simp [groupConsecutive_nil, hs]
  | cons x xs =>
    have hs : s ≠ ∅ := by
      intro hempty
      simp [hempty] at h
    rw [groupConsecutive_cons]
    simp [groupConsecutiveAux_ne_nil, hs]

theorem intervalPartition_ne_nil_of_nonempty {s : Finset ℕ} (hs : s.Nonempty) :
    s.intervalPartition ≠ [] :=
  mt intervalPartition_eq_nil_iff.mp hs.ne_empty

theorem intervalCount_pos_iff {s : Finset ℕ} :
    0 < s.intervalCount ↔ s.Nonempty := by
  rw [intervalCount_def, List.length_pos_iff, ne_eq, intervalPartition_eq_nil_iff,
    ← Finset.ne_empty_iff_nonempty]

private lemma groupConsecutiveAux_head_fst (lo hi : ℕ) (xs : List ℕ) :
    ((groupConsecutiveAux lo hi xs).head (groupConsecutiveAux_ne_nil lo hi xs)).1 = lo := by
  induction xs generalizing lo hi with
  | nil => simp [groupConsecutiveAux]
  | cons x xs ih =>
    unfold groupConsecutiveAux
    split_ifs
    · exact ih lo x
    · rfl

private lemma groupConsecutiveAux_spec (lo hi : ℕ) (hlohi : lo ≤ hi) (xs : List ℕ)
    (hpw : List.Pairwise (· < ·) (hi :: xs)) :
    (∀ p ∈ groupConsecutiveAux lo hi xs, p.1 ≤ p.2) ∧
    (groupConsecutiveAux lo hi xs).IsChain (fun p q : ℕ × ℕ ↦ p.2 + 2 ≤ q.1) ∧
    (∀ k, (k ∈ Finset.Icc lo hi ∨ k ∈ xs) ↔
      ∃ p ∈ groupConsecutiveAux lo hi xs, k ∈ Finset.Icc p.1 p.2) := by
  induction xs generalizing lo hi with
  | nil =>
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      simp only [groupConsecutiveAux, List.mem_singleton] at hp
      exact hp ▸ hlohi
    · simp [groupConsecutiveAux]
    · intro k
      simp [groupConsecutiveAux]
  | cons x xs ih =>
    have hhi_lt_x : hi < x := (List.pairwise_cons.mp hpw).1 x (by simp)
    have hpw_tail : List.Pairwise (· < ·) (x :: xs) := (List.pairwise_cons.mp hpw).2
    unfold groupConsecutiveAux
    split_ifs with hstep
    · subst hstep
      obtain ⟨hle, hch, hmem⟩ := ih lo (hi + 1) (by omega) hpw_tail
      refine ⟨hle, hch, fun k ↦ ?_⟩
      rw [← hmem k]
      by_cases hk : k ∈ xs <;> simp [hk]; omega
    · obtain ⟨hle, hch, hmem⟩ := ih x x le_rfl hpw_tail
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hlohi
        · exact hle p hp
      · rw [List.isChain_cons]
        refine ⟨fun q hq ↦ ?_, hch⟩
        have hq_eq : q = (groupConsecutiveAux x x xs).head (groupConsecutiveAux_ne_nil x x xs) :=
          Option.some.inj (hq.symm.trans (List.head?_eq_some_head _))
        rw [hq_eq, groupConsecutiveAux_head_fst]
        omega
      · intro k
        have hk_iff := hmem k
        simp only [List.mem_cons, Finset.mem_Icc] at hk_iff ⊢
        constructor
        · rintro (⟨hk1, hk2⟩ | rfl | hkxs)
          · exact ⟨(lo, hi), Or.inl rfl, hk1, hk2⟩
          · obtain ⟨p, hp, hkp⟩ := hk_iff.mp (Or.inl ⟨le_rfl, le_rfl⟩)
            exact ⟨p, Or.inr hp, hkp⟩
          · obtain ⟨p, hp, hkp⟩ := hk_iff.mp (Or.inr hkxs)
            exact ⟨p, Or.inr hp, hkp⟩
        · rintro ⟨p, rfl | hp, hk1, hk2⟩
          · exact Or.inl ⟨hk1, hk2⟩
          · rcases hk_iff.mpr ⟨p, hp, hk1, hk2⟩ with ⟨hx1, hx2⟩ | hkxs
            · exact Or.inr (Or.inl (by omega))
            · exact Or.inr (Or.inr hkxs)

/-- Every interval `(i, j)` in `s.intervalPartition` satisfies `i ≤ j`. -/
theorem le_of_mem_intervalPartition {s : Finset ℕ} {p : ℕ × ℕ} (hp : p ∈ s.intervalPartition) :
    p.1 ≤ p.2 := by
  have hpw := pairwise_lt_sort s
  rw [intervalPartition] at hp
  cases h : s.sort (· ≤ ·) with
  | nil =>
    rw [h, groupConsecutive_nil] at hp
    simp at hp
  | cons x xs =>
    rw [h] at hpw
    rw [h, groupConsecutive_cons] at hp
    exact (groupConsecutiveAux_spec x x le_rfl xs hpw).1 p hp

/-- Adjacent intervals `(i_x, j_x)` and `(i_{x+1}, j_{x+1})` in `s.intervalPartition` satisfy
`j_x + 2 ≤ i_{x+1}`. -/
theorem isChain_intervalPartition (s : Finset ℕ) :
    s.intervalPartition.IsChain (fun p q : ℕ × ℕ ↦ p.2 + 2 ≤ q.1) := by
  have hpw := pairwise_lt_sort s
  rw [intervalPartition]
  cases h : s.sort (· ≤ ·) with
  | nil => rw [groupConsecutive_nil]; simp
  | cons x xs =>
    rw [h] at hpw
    rw [groupConsecutive_cons]
    exact (groupConsecutiveAux_spec x x le_rfl xs hpw).2.1

/-- `k ∈ s` iff `k` belongs to `[p.1, p.2]` for some `p ∈ s.intervalPartition`. -/
theorem mem_iff_exists_mem_intervalPartition {s : Finset ℕ} {k : ℕ} :
    k ∈ s ↔ ∃ p ∈ s.intervalPartition, k ∈ Finset.Icc p.1 p.2 := by
  have hpw := pairwise_lt_sort s
  rw [← Finset.mem_sort (r := (· ≤ ·)), intervalPartition]
  cases h : s.sort (· ≤ ·) with
  | nil =>
    rw [groupConsecutive_nil]
    simp
  | cons x xs =>
    rw [h] at hpw
    rw [groupConsecutive_cons]
    have hmem := (groupConsecutiveAux_spec x x le_rfl xs hpw).2.2 k
    simpa [Finset.mem_Icc, List.mem_cons] using hmem

private lemma pairwise_of_isChain_gap {L : List (ℕ × ℕ)} (hle : ∀ p ∈ L, p.1 ≤ p.2)
    (h : L.IsChain (fun p q : ℕ × ℕ ↦ p.2 + 2 ≤ q.1)) :
    L.Pairwise (fun p q : ℕ × ℕ ↦ p.2 + 2 ≤ q.1) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases L with
    | nil => simp
    | cons b L' =>
      rw [List.isChain_cons_cons] at h
      have hle_tail : ∀ p ∈ b :: L', p.1 ≤ p.2 := fun p hp ↦ hle p (List.mem_cons_of_mem a hp)
      have ih' := ih hle_tail h.2
      rw [List.pairwise_cons]
      refine ⟨fun c hc ↦ ?_, ih'⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · have hbc := (List.pairwise_cons.mp ih').1 c hc
        have hble : b.1 ≤ b.2 := hle_tail b List.mem_cons_self
        omega

/-- The intervals in `s.intervalPartition` are pairwise disjoint. -/
theorem pairwise_disjoint_intervalPartition (s : Finset ℕ) :
    s.intervalPartition.Pairwise
      (fun p q : ℕ × ℕ ↦ Disjoint (Finset.Icc p.1 p.2) (Finset.Icc q.1 q.2)) := by
  have hchain := pairwise_of_isChain_gap (fun p hp ↦ le_of_mem_intervalPartition hp)
    (isChain_intervalPartition s)
  exact hchain.imp fun {p q} hpq ↦ Finset.disjoint_left.mpr fun k hkp hkq ↦ by
    rw [Finset.mem_Icc] at hkp hkq
    omega

private lemma mem_foldr_union_Icc_iff (L : List (ℕ × ℕ)) (k : ℕ) :
    k ∈ (L.map (fun p : ℕ × ℕ ↦ Finset.Icc p.1 p.2)).foldr (· ∪ ·) (∅ : Finset ℕ) ↔
      ∃ p ∈ L, k ∈ Finset.Icc p.1 p.2 := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.foldr_cons, Finset.mem_union, ih, List.mem_cons,
      exists_eq_or_imp]

private lemma sum_foldr_union_Icc {M : Type*} [AddCommMonoid M] (L : List (ℕ × ℕ))
    (hdisj : L.Pairwise (fun p q : ℕ × ℕ ↦ Disjoint (Finset.Icc p.1 p.2) (Finset.Icc q.1 q.2)))
    (f : ℕ → M) :
    ∑ k ∈ (L.map (fun p : ℕ × ℕ ↦ Finset.Icc p.1 p.2)).foldr (· ∪ ·) (∅ : Finset ℕ), f k =
      (L.map (fun p : ℕ × ℕ ↦ ∑ k ∈ Finset.Icc p.1 p.2, f k)).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.pairwise_cons] at hdisj
    have hdisj_union :
        Disjoint (Finset.Icc p.1 p.2)
          ((L.map (fun q : ℕ × ℕ ↦ Finset.Icc q.1 q.2)).foldr (· ∪ ·) (∅ : Finset ℕ)) := by
      rw [Finset.disjoint_left]
      intro k hkp hkL
      obtain ⟨q, hqL, hkq⟩ := (mem_foldr_union_Icc_iff L k).mp hkL
      exact Finset.disjoint_left.mp (hdisj.1 q hqL) hkp hkq
    simp only [List.map_cons, List.foldr_cons, List.sum_cons,
      Finset.sum_union hdisj_union, ih hdisj.2]

private lemma eq_foldr_union_Icc_intervalPartition (s : Finset ℕ) :
    s = (s.intervalPartition.map
      (fun p : ℕ × ℕ ↦ Finset.Icc p.1 p.2)).foldr (· ∪ ·) (∅ : Finset ℕ) := by
  ext k
  rw [mem_foldr_union_Icc_iff]
  exact mem_iff_exists_mem_intervalPartition

/-- Big-operator sum over `s : Finset ℕ` splits across `s.intervalPartition`. -/
theorem sum_eq_sum_intervalPartition {M : Type*} [AddCommMonoid M] (s : Finset ℕ) (f : ℕ → M) :
    ∑ k ∈ s, f k =
      (s.intervalPartition.map (fun p : ℕ × ℕ ↦ ∑ k ∈ Finset.Icc p.1 p.2, f k)).sum := by
  conv_lhs => rw [eq_foldr_union_Icc_intervalPartition s]
  exact sum_foldr_union_Icc s.intervalPartition (pairwise_disjoint_intervalPartition s) f

private lemma prod_foldr_union_Icc {M : Type*} [CommMonoid M] (L : List (ℕ × ℕ))
    (hdisj : L.Pairwise (fun p q : ℕ × ℕ ↦ Disjoint (Finset.Icc p.1 p.2) (Finset.Icc q.1 q.2)))
    (f : ℕ → M) :
    ∏ k ∈ (L.map (fun p : ℕ × ℕ ↦ Finset.Icc p.1 p.2)).foldr (· ∪ ·) (∅ : Finset ℕ), f k =
      (L.map (fun p : ℕ × ℕ ↦ ∏ k ∈ Finset.Icc p.1 p.2, f k)).prod := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.pairwise_cons] at hdisj
    have hdisj_union :
        Disjoint (Finset.Icc p.1 p.2)
          ((L.map (fun q : ℕ × ℕ ↦ Finset.Icc q.1 q.2)).foldr (· ∪ ·) (∅ : Finset ℕ)) := by
      rw [Finset.disjoint_left]
      intro k hkp hkL
      obtain ⟨q, hqL, hkq⟩ := (mem_foldr_union_Icc_iff L k).mp hkL
      exact Finset.disjoint_left.mp (hdisj.1 q hqL) hkp hkq
    simp only [List.map_cons, List.foldr_cons, List.prod_cons,
      Finset.prod_union hdisj_union, ih hdisj.2]

/-- Big-operator product over `s : Finset ℕ` splits across `s.intervalPartition`. -/
theorem prod_eq_prod_intervalPartition {M : Type*} [CommMonoid M] (s : Finset ℕ) (f : ℕ → M) :
    ∏ k ∈ s, f k =
      (s.intervalPartition.map (fun p : ℕ × ℕ ↦ ∏ k ∈ Finset.Icc p.1 p.2, f k)).prod := by
  conv_lhs => rw [eq_foldr_union_Icc_intervalPartition s]
  exact prod_foldr_union_Icc s.intervalPartition (pairwise_disjoint_intervalPartition s) f

/-- The cardinality of `s : Finset ℕ` is the sum of the lengths of its maximal intervals. -/
theorem card_eq_sum_intervalPartition (s : Finset ℕ) :
    s.card = (s.intervalPartition.map (fun p : ℕ × ℕ ↦ p.2 + 1 - p.1)).sum := by
  have h := sum_eq_sum_intervalPartition s (fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc] at h
  exact h

/-- `s.card + s.intervalCount` equals the sum of `(p.2 + 2 - p.1)` over `s.intervalPartition`. -/
theorem card_add_intervalCount_eq (s : Finset ℕ) :
    s.card + s.intervalCount =
      (s.intervalPartition.map (fun p : ℕ × ℕ ↦ p.2 + 2 - p.1)).sum := by
  rw [card_eq_sum_intervalPartition, intervalCount_def]
  have hle : ∀ p ∈ s.intervalPartition, p.1 ≤ p.2 :=
    fun p hp ↦ le_of_mem_intervalPartition hp
  generalize s.intervalPartition = L at hle ⊢
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hp_le : p.1 ≤ p.2 := hle p (by simp)
    have ih' := ih (fun q hq ↦ hle q (List.mem_cons_of_mem p hq))
    omega

private lemma mem_foldr_union_Icc_succ_iff (L : List (ℕ × ℕ)) (k : ℕ) :
    k ∈ (L.map (fun p : ℕ × ℕ ↦ Finset.Icc p.1 (p.2 + 1))).foldr (· ∪ ·) (∅ : Finset ℕ) ↔
      ∃ p ∈ L, k ∈ Finset.Icc p.1 (p.2 + 1) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.foldr_cons, Finset.mem_union, ih, List.mem_cons,
      exists_eq_or_imp]

private lemma sum_Icc_succ_foldr (L : List (ℕ × ℕ)) (hle : ∀ p ∈ L, p.1 ≤ p.2)
    (hdisj : L.Pairwise
      (fun p q : ℕ × ℕ ↦ Disjoint (Finset.Icc p.1 (p.2 + 1)) (Finset.Icc q.1 (q.2 + 1)))) :
    (L.map (fun p : ℕ × ℕ ↦ p.2 + 2 - p.1)).sum =
      ((L.map (fun p : ℕ × ℕ ↦ Finset.Icc p.1 (p.2 + 1))).foldr (· ∪ ·) (∅ : Finset ℕ)).card := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.pairwise_cons] at hdisj
    have hdisj_union :
        Disjoint (Finset.Icc p.1 (p.2 + 1))
          ((L.map (fun q : ℕ × ℕ ↦ Finset.Icc q.1 (q.2 + 1))).foldr (· ∪ ·) (∅ : Finset ℕ)) := by
      rw [Finset.disjoint_left]
      intro k hkp hkL
      obtain ⟨q, hqL, hkq⟩ := (mem_foldr_union_Icc_succ_iff L k).mp hkL
      exact Finset.disjoint_left.mp (hdisj.1 q hqL) hkp hkq
    have hp_le : p.1 ≤ p.2 := hle p (by simp)
    have ih' := ih (fun q hq ↦ hle q (List.mem_cons_of_mem p hq)) hdisj.2
    simp only [List.map_cons, List.sum_cons, List.foldr_cons,
      Finset.card_union_of_disjoint hdisj_union, Nat.card_Icc, ih']

/-- For any subset `s ⊆ Finset.Icc a b`, `s.card + s.intervalCount ≤ b + 2 - a`.
In particular, for `s ⊆ Finset.Icc 1 r`, `s.card + s.intervalCount ≤ r + 1`. -/
theorem card_add_intervalCount_le {s : Finset ℕ} {a b : ℕ}
    (hs : s ⊆ Finset.Icc a b) :
    s.card + s.intervalCount ≤ b + 2 - a := by
  rw [card_add_intervalCount_eq]
  have hle : ∀ p ∈ s.intervalPartition, p.1 ≤ p.2 :=
    fun p hp ↦ le_of_mem_intervalPartition hp
  have hsub : ∀ p ∈ s.intervalPartition, Finset.Icc p.1 (p.2 + 1) ⊆ Finset.Icc a (b + 1) := by
    intro p hp x hx
    have hp1 : p.1 ∈ Finset.Icc a b :=
      hs (mem_iff_exists_mem_intervalPartition.mpr ⟨p, hp, Finset.left_mem_Icc.mpr (hle p hp)⟩)
    have hp2 : p.2 ∈ Finset.Icc a b :=
      hs (mem_iff_exists_mem_intervalPartition.mpr ⟨p, hp, Finset.right_mem_Icc.mpr (hle p hp)⟩)
    rw [Finset.mem_Icc] at hp1 hp2 hx ⊢
    omega
  have hpw := pairwise_of_isChain_gap hle (isChain_intervalPartition s)
  have hdisj : s.intervalPartition.Pairwise
      (fun p q : ℕ × ℕ ↦ Disjoint (Finset.Icc p.1 (p.2 + 1)) (Finset.Icc q.1 (q.2 + 1))) :=
    hpw.imp fun {p q} hpq ↦ Finset.disjoint_left.mpr fun k hkp hkq ↦ by
      rw [Finset.mem_Icc] at hkp hkq
      omega
  rw [sum_Icc_succ_foldr s.intervalPartition hle hdisj]
  have hunion_sub : ∀ L : List (ℕ × ℕ),
      (∀ p ∈ L, Finset.Icc p.1 (p.2 + 1) ⊆ Finset.Icc a (b + 1)) →
      (L.map (fun p : ℕ × ℕ ↦ Finset.Icc p.1 (p.2 + 1))).foldr (· ∪ ·) (∅ : Finset ℕ) ⊆
        Finset.Icc a (b + 1) := by
    intro L hL
    induction L with
    | nil => simp
    | cons p L ih =>
      simp only [List.map_cons, List.foldr_cons, Finset.union_subset_iff]
      exact ⟨hL p (by simp), ih (fun q hq ↦ hL q (List.mem_cons_of_mem p hq))⟩
  calc
    ((s.intervalPartition.map
        (fun p : ℕ × ℕ ↦ Finset.Icc p.1 (p.2 + 1))).foldr (· ∪ ·) (∅ : Finset ℕ)).card
      ≤ (Finset.Icc a (b + 1)).card := Finset.card_le_card (hunion_sub s.intervalPartition hsub)
    _ = b + 2 - a := by rw [Nat.card_Icc]

private lemma groupConsecutiveAux_append_range' (lo hi m : ℕ) (ys : List ℕ)
    (hy : ∀ y ∈ ys, hi + m + 2 ≤ y) :
    groupConsecutiveAux lo hi (List.range' (hi + 1) m ++ ys) =
      (lo, hi + m) :: groupConsecutive ys := by
  induction m generalizing lo hi with
  | zero =>
    simp only [List.range'_zero, List.nil_append, Nat.add_zero]
    cases ys with
    | nil => simp [groupConsecutiveAux, groupConsecutive_nil]
    | cons y ys' =>
      have hy1 : y ≠ hi + 1 := by
        have := hy y (by simp)
        omega
      simp [groupConsecutiveAux, groupConsecutive_cons, hy1]
  | succ m ih =>
    rw [List.range'_succ, List.cons_append]
    unfold groupConsecutiveAux
    rw [ite_eq_left rfl]
    have h1 := ih lo (hi + 1) (fun y hy' ↦ by have := hy y hy'; omega)
    have h2 : hi + 1 + m = hi + (m + 1) := by omega
    rwa [h2] at h1

private lemma groupConsecutive_append_range' (a b : ℕ) (hab : a ≤ b) (ys : List ℕ)
    (hy : ∀ y ∈ ys, b + 2 ≤ y) :
    groupConsecutive (List.range' a (b + 1 - a) ++ ys) =
      (a, b) :: groupConsecutive ys := by
  have hlen : b + 1 - a = (b - a) + 1 := by omega
  rw [hlen, List.range'_succ, List.cons_append, groupConsecutive_cons]
  have h := groupConsecutiveAux_append_range' a a (b - a) ys (fun y hy' ↦ by
    have := hy y hy'
    omega)
  have hab_eq : a + (b - a) = b := by omega
  rwa [hab_eq] at h

/-- **Uniqueness of the interval partition**: any chain of nonempty closed intervals `[i_x, j_x]`
with `j_x + 2 ≤ i_{x+1}` covering `s` coincides with `s.intervalPartition`. -/
theorem intervalPartition_eq_of_isChain {s : Finset ℕ} {L : List (ℕ × ℕ)}
    (hle : ∀ p ∈ L, p.1 ≤ p.2)
    (hchain : L.IsChain (fun p q : ℕ × ℕ ↦ p.2 + 2 ≤ q.1))
    (hmem : ∀ k, k ∈ s ↔ ∃ p ∈ L, k ∈ Finset.Icc p.1 p.2) :
    L = s.intervalPartition := by
  induction L generalizing s with
  | nil =>
    have hs : s = ∅ := by
      ext k
      simp [hmem k]
    simp [hs]
  | cons p L ih =>
    have hp_le : p.1 ≤ p.2 := hle p (by simp)
    have hpw := pairwise_of_isChain_gap hle hchain
    rw [List.pairwise_cons] at hpw
    have hchain_tail : L.IsChain (fun u v : ℕ × ℕ ↦ u.2 + 2 ≤ v.1) :=
      (List.isChain_cons.mp hchain).2
    let s' : Finset ℕ := s.filter (fun k ↦ p.2 + 2 ≤ k)
    have hmem' : ∀ k, k ∈ s' ↔ ∃ q ∈ L, k ∈ Finset.Icc q.1 q.2 := by
      intro k
      simp only [s', Finset.mem_filter, hmem k, List.mem_cons, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨q, rfl | hqL, hqk⟩, hkge⟩
        · omega
        · exact ⟨q, hqL, hqk⟩
      · rintro ⟨q, hqL, hqk⟩
        have hpq := hpw.1 q hqL
        exact ⟨⟨q, Or.inr hqL, hqk⟩, by omega⟩
    have ih_eq : L = s'.intervalPartition :=
      ih (fun q hq ↦ hle q (List.mem_cons_of_mem p hq)) hchain_tail hmem'
    have hsort : s.sort (· ≤ ·) = List.range' p.1 (p.2 + 1 - p.1) ++ s'.sort (· ≤ ·) := by
      have hpw_lhs : (s.sort (· ≤ ·)).Pairwise (· < ·) := pairwise_lt_sort s
      have hpw_rhs : (List.range' p.1 (p.2 + 1 - p.1) ++ s'.sort (· ≤ ·)).Pairwise (· < ·) := by
        rw [List.pairwise_append]
        refine ⟨@List.pairwise_lt_range' p.1 (p.2 + 1 - p.1) 1 Nat.one_pos, pairwise_lt_sort s',
          fun x hx y hy ↦ ?_⟩
        rw [List.mem_range'] at hx
        rw [Finset.mem_sort, Finset.mem_filter] at hy
        omega
      have hperm : List.Perm (s.sort (· ≤ ·))
          (List.range' p.1 (p.2 + 1 - p.1) ++ s'.sort (· ≤ ·)) := by
        refine (List.perm_ext_iff_of_nodup hpw_lhs.nodup hpw_rhs.nodup).mpr fun k ↦ ?_
        rw [Finset.mem_sort, List.mem_append, Finset.mem_sort, Finset.mem_filter, hmem k]
        constructor
        · rintro ⟨q, hq_mem, hqk⟩
          rw [Finset.mem_Icc] at hqk
          cases hq_mem with
          | head => exact Or.inl (List.mem_range'.mpr ⟨k - p.1, by omega, by omega⟩)
          | tail _ hqL =>
            have hpq := hpw.1 q hqL
            exact Or.inr ⟨⟨q, List.mem_cons_of_mem p hqL, Finset.mem_Icc.mpr hqk⟩, by omega⟩
        · rintro (hk_range | ⟨⟨q, hqL, hqk⟩, _⟩)
          · rw [List.mem_range'] at hk_range
            exact ⟨p, List.mem_cons_self, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
          · exact ⟨q, hqL, hqk⟩
      exact hperm.eq_of_pairwise' (s.pairwise_sort (· ≤ ·)) (hpw_rhs.imp fun h ↦ le_of_lt h)
    rw [intervalPartition, hsort, groupConsecutive_append_range' p.1 p.2 hp_le _ (fun y hy ↦ ?_),
      ← intervalPartition, ← ih_eq]
    rw [Finset.mem_sort, Finset.mem_filter] at hy
    exact hy.2

/-- The interval partition of a nonempty closed interval `Finset.Icc a b` is `[(a, b)]`. -/
theorem intervalPartition_Icc {a b : ℕ} (hab : a ≤ b) :
    (Finset.Icc a b).intervalPartition = [(a, b)] := by
  symm
  refine intervalPartition_eq_of_isChain (by simp [hab]) (by simp) (fun k ↦ ?_)
  simp

/-- The interval count of a nonempty closed interval `Finset.Icc a b` is `1`. -/
theorem intervalCount_Icc {a b : ℕ} (hab : a ≤ b) :
    (Finset.Icc a b).intervalCount = 1 := by
  rw [intervalCount_def, intervalPartition_Icc hab, List.length_singleton]

/-- Shifting `s : Finset ℕ` by `+ k` shifts every interval `(u, v)` in `s.intervalPartition`
to `(u + k, v + k)`. -/
theorem intervalPartition_map_addRightEmbedding (s : Finset ℕ) (k : ℕ) :
    (s.map (addRightEmbedding k)).intervalPartition =
      s.intervalPartition.map (fun p : ℕ × ℕ ↦ (p.1 + k, p.2 + k)) := by
  symm
  refine intervalPartition_eq_of_isChain ?_ ?_ ?_
  · intro q hq
    rw [List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    have := le_of_mem_intervalPartition hp
    omega
  · rw [List.isChain_map]
    exact (isChain_intervalPartition s).imp fun {p q} hpq ↦ by dsimp only; omega
  · intro x
    simp only [Finset.mem_map, addRightEmbedding_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨p, hp, hyp⟩ := mem_iff_exists_mem_intervalPartition.mp hy
      rw [Finset.mem_Icc] at hyp
      exact ⟨(p.1 + k, p.2 + k), List.mem_map.mpr ⟨p, hp, rfl⟩,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    · rintro ⟨q, hq, hxq⟩
      rw [List.mem_map] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      rw [Finset.mem_Icc] at hxq
      refine ⟨x - k, mem_iff_exists_mem_intervalPartition.mpr
        ⟨p, hp, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, by omega⟩

/-- Shifting `s : Finset ℕ` by `+ k` preserves `intervalCount`. -/
@[simp]
theorem intervalCount_map_addRightEmbedding (s : Finset ℕ) (k : ℕ) :
    (s.map (addRightEmbedding k)).intervalCount = s.intervalCount := by
  rw [intervalCount_def, intervalPartition_map_addRightEmbedding, List.length_map,
    ← intervalCount_def]

/-- For separated sets `s, t : Finset ℕ` (`∀ a ∈ s, ∀ b ∈ t, a + 2 ≤ b`), the interval partition
of `s ∪ t` is `s.intervalPartition ++ t.intervalPartition`. -/
theorem intervalPartition_union_of_separated {s t : Finset ℕ}
    (hsep : ∀ a ∈ s, ∀ b ∈ t, a + 2 ≤ b) :
    (s ∪ t).intervalPartition = s.intervalPartition ++ t.intervalPartition := by
  symm
  refine intervalPartition_eq_of_isChain ?_ ?_ ?_
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact le_of_mem_intervalPartition hp
    · exact le_of_mem_intervalPartition hp
  · rw [List.isChain_append]
    refine ⟨isChain_intervalPartition s, isChain_intervalPartition t, fun p hp q hq ↦ ?_⟩
    have hp_mem := mem_iff_exists_mem_intervalPartition.mpr
      ⟨p, List.mem_of_getLast? hp, Finset.right_mem_Icc.mpr
        (le_of_mem_intervalPartition (List.mem_of_getLast? hp))⟩
    have hq_mem := mem_iff_exists_mem_intervalPartition.mpr
      ⟨q, List.mem_of_head? hq, Finset.left_mem_Icc.mpr
        (le_of_mem_intervalPartition (List.mem_of_head? hq))⟩
    exact hsep p.2 hp_mem q.1 hq_mem
  · intro k
    rw [Finset.mem_union, mem_iff_exists_mem_intervalPartition,
      mem_iff_exists_mem_intervalPartition]
    simp only [List.mem_append]
    constructor
    · rintro (⟨p, hp, hkp⟩ | ⟨p, hp, hkp⟩)
      · exact ⟨p, Or.inl hp, hkp⟩
      · exact ⟨p, Or.inr hp, hkp⟩
    · rintro ⟨p, hp | hp, hkp⟩
      · exact Or.inl ⟨p, hp, hkp⟩
      · exact Or.inr ⟨p, hp, hkp⟩

/-- For separated sets `s, t : Finset ℕ` (`∀ a ∈ s, ∀ b ∈ t, a + 2 ≤ b`),
`(s ∪ t).intervalCount = s.intervalCount + t.intervalCount`. -/
theorem intervalCount_union_of_separated {s t : Finset ℕ}
    (hsep : ∀ a ∈ s, ∀ b ∈ t, a + 2 ≤ b) :
    (s ∪ t).intervalCount = s.intervalCount + t.intervalCount := by
  rw [intervalCount_def, intervalPartition_union_of_separated hsep, List.length_append,
    ← intervalCount_def, ← intervalCount_def]

/-! ### Complement interval partitions in `Finset.Icc 1 r` -/

private lemma zip_tail_isChain {α : Type*} {R : α → α → Prop} {L : List α}
    (h : L.IsChain R) : ∀ pq ∈ L.zip L.tail, R pq.1 pq.2 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases L with
    | nil => simp
    | cons b L' =>
      rw [List.isChain_cons_cons] at h
      intro pq hpq
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hpq
      rcases hpq with rfl | hpq
      · exact h.1
      · exact ih h.2 pq hpq

private lemma zip_tail_length {α : Type*} (L : List α) :
    (L.zip L.tail).length = L.length - 1 := by
  cases L with
  | nil => simp
  | cons a L => simp [List.length_zip]

private lemma getLast_snd_le_of_mem (L : List (ℕ × ℕ)) (hL : L ≠ [])
    (hch : L.IsChain (fun u v : ℕ × ℕ ↦ u.2 + 2 ≤ v.1))
    (hle : ∀ q ∈ L, q.1 ≤ q.2) :
    ∀ q ∈ L, q.2 ≤ (L.getLast hL).2 := by
  induction L with
  | nil => exact absurd rfl hL
  | cons a L ih =>
    cases L with
    | nil =>
      intro q hq
      simp only [List.mem_singleton] at hq
      rw [hq]
      simp
    | cons b L' =>
      have hch_cons := List.isChain_cons_cons.mp hch
      have hle_tail : ∀ u ∈ b :: L', u.1 ≤ u.2 :=
        fun u hu ↦ hle u (List.mem_cons_of_mem a hu)
      have hne' : b :: L' ≠ [] := List.cons_ne_nil b L'
      have hlast_eq : ((a :: b :: L').getLast hL) = ((b :: L').getLast hne') := rfl
      rw [hlast_eq]
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · have hb := ih hne' hch_cons.2 hle_tail b List.mem_cons_self
        have hb_le : b.1 ≤ b.2 := hle_tail b List.mem_cons_self
        omega
      · exact ih hne' hch_cons.2 hle_tail q hq'

private lemma mem_iff_exists_or_zip_tail (L : List (ℕ × ℕ)) (hL : L ≠ [])
    (hle : ∀ p ∈ L, p.1 ≤ p.2)
    (hchain : L.IsChain (fun p q : ℕ × ℕ ↦ p.2 + 2 ≤ q.1)) (k : ℕ) :
    (L.head hL).1 ≤ k ∧ k ≤ (L.getLast hL).2 ↔
      (∃ p ∈ L, k ∈ Finset.Icc p.1 p.2) ∨
        (∃ pq ∈ L.zip L.tail, k ∈ Finset.Icc (pq.1.2 + 1) (pq.2.1 - 1)) := by
  induction L with
  | nil => exact absurd rfl hL
  | cons p L ih =>
    have hp_le : p.1 ≤ p.2 := hle p List.mem_cons_self
    cases L with
    | nil =>
      simp [Finset.mem_Icc]
    | cons q L' =>
      have hne : q :: L' ≠ [] := List.cons_ne_nil q L'
      have hchain_cons := List.isChain_cons_cons.mp hchain
      have hle_tail : ∀ u ∈ q :: L', u.1 ≤ u.2 := fun u hu ↦ hle u (List.mem_cons_of_mem p hu)
      have ih_res := ih hne hle_tail hchain_cons.2
      have hhead : (p :: q :: L').head hL = p := rfl
      have hlast : (p :: q :: L').getLast hL = (q :: L').getLast hne := rfl
      have hhead2 : (q :: L').head hne = q := rfl
      rw [hhead, hlast]
      rw [hhead2] at ih_res
      have hq_le : q.1 ≤ q.2 := hle_tail q List.mem_cons_self
      have hpq : p.2 + 2 ≤ q.1 := hchain_cons.1
      have hqlast : q.2 ≤ ((q :: L').getLast hne).2 :=
        getLast_snd_le_of_mem (q :: L') hne hchain_cons.2 hle_tail q List.mem_cons_self
      constructor
      · rintro ⟨hk1, hk2⟩
        rcases le_or_gt k p.2 with hkp2 | hkp2
        · exact Or.inl ⟨p, List.mem_cons_self, Finset.mem_Icc.mpr ⟨hk1, hkp2⟩⟩
        · rcases lt_or_ge k q.1 with hkq1 | hkq1
          · refine Or.inr ⟨(p, q), List.mem_cons_self, Finset.mem_Icc.mpr ?_⟩
            dsimp only
            omega
          · rcases ih_res.mp ⟨hkq1, hk2⟩ with ⟨u, hu, hku⟩ | ⟨uv, huv, hkuv⟩
            · exact Or.inl ⟨u, List.mem_cons_of_mem p hu, hku⟩
            · exact Or.inr ⟨uv, List.mem_cons_of_mem (p, q) huv, hkuv⟩
      · rintro (⟨u, hu, hku⟩ | ⟨uv, huv, hkuv⟩)
        · rw [Finset.mem_Icc] at hku
          rw [List.mem_cons] at hu
          rcases hu with rfl | hu
          · exact ⟨hku.1, by omega⟩
          · have h_ok := ih_res.mpr (Or.inl ⟨u, hu, Finset.mem_Icc.mpr hku⟩)
            exact ⟨by omega, h_ok.2⟩
        · rw [Finset.mem_Icc] at hkuv
          simp only [List.tail_cons, List.zip_cons_cons] at huv
          rw [List.mem_cons] at huv
          rcases huv with rfl | huv
          · dsimp only at hkuv
            exact ⟨by omega, by omega⟩
          · have h_ok := ih_res.mpr (Or.inr ⟨uv, huv, Finset.mem_Icc.mpr hkuv⟩)
            exact ⟨by omega, h_ok.2⟩

lemma head_fst_mem_of_nonempty {s : Finset ℕ} (hs : s.Nonempty) :
    (s.intervalPartition.head (intervalPartition_ne_nil_of_nonempty hs)).1 ∈ s := by
  have hne := intervalPartition_ne_nil_of_nonempty hs
  have hmem := List.head_mem hne
  exact mem_iff_exists_mem_intervalPartition.mpr
    ⟨_, hmem, Finset.left_mem_Icc.mpr (le_of_mem_intervalPartition hmem)⟩

lemma getLast_snd_mem_of_nonempty {s : Finset ℕ} (hs : s.Nonempty) :
    (s.intervalPartition.getLast (intervalPartition_ne_nil_of_nonempty hs)).2 ∈ s := by
  have hne := intervalPartition_ne_nil_of_nonempty hs
  have hmem := List.getLast_mem hne
  exact mem_iff_exists_mem_intervalPartition.mpr
    ⟨_, hmem, Finset.right_mem_Icc.mpr (le_of_mem_intervalPartition hmem)⟩

lemma head_fst_le_of_mem {s : Finset ℕ} (hs : s.Nonempty) {k : ℕ} (hk : k ∈ s) :
    (s.intervalPartition.head (intervalPartition_ne_nil_of_nonempty hs)).1 ≤ k := by
  have hne := intervalPartition_ne_nil_of_nonempty hs
  have hle_all : ∀ q ∈ s.intervalPartition, q.1 ≤ q.2 :=
    fun q hq ↦ le_of_mem_intervalPartition hq
  have hpw := pairwise_of_isChain_gap hle_all (isChain_intervalPartition s)
  obtain ⟨p, hp, hkp⟩ := mem_iff_exists_mem_intervalPartition.mp hk
  rw [Finset.mem_Icc] at hkp
  have hhead_le : ∀ L : List (ℕ × ℕ), (hL : L ≠ []) →
      L.Pairwise (fun u v : ℕ × ℕ ↦ u.2 + 2 ≤ v.1) →
      (∀ q ∈ L, q.1 ≤ q.2) →
      ∀ q ∈ L, (L.head hL).1 ≤ q.1 := by
    intro L hL hpw_L hle_L q hq
    cases L with
    | nil => exact absurd rfl hL
    | cons p₀ L' =>
      simp only [List.head_cons, List.mem_cons] at hq ⊢
      rcases hq with rfl | hq
      · exact le_rfl
      · rw [List.pairwise_cons] at hpw_L
        have hp₀q := hpw_L.1 q hq
        have hp₀le : p₀.1 ≤ p₀.2 := hle_L p₀ (by simp)
        omega
  exact le_trans (hhead_le s.intervalPartition hne hpw hle_all p hp) hkp.1

lemma le_getLast_snd_of_mem {s : Finset ℕ} (hs : s.Nonempty) {k : ℕ} (hk : k ∈ s) :
    k ≤ (s.intervalPartition.getLast (intervalPartition_ne_nil_of_nonempty hs)).2 := by
  have hne := intervalPartition_ne_nil_of_nonempty hs
  obtain ⟨p, hp, hkp⟩ := mem_iff_exists_mem_intervalPartition.mp hk
  rw [Finset.mem_Icc] at hkp
  exact le_trans hkp.2
    (getLast_snd_le_of_mem s.intervalPartition hne (isChain_intervalPartition s)
      (fun q hq ↦ le_of_mem_intervalPartition hq) p hp)

private lemma midGaps_isChain (L : List (ℕ × ℕ)) (hle : ∀ p ∈ L, p.1 ≤ p.2)
    (hch : L.IsChain (fun p q : ℕ × ℕ ↦ p.2 + 2 ≤ q.1)) :
    ((L.zip L.tail).map (fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦ (pq.1.2 + 1, pq.2.1 - 1))).IsChain
      (fun u v : ℕ × ℕ ↦ u.2 + 2 ≤ v.1) := by
  have hpw := pairwise_of_isChain_gap hle hch
  induction L with
  | nil => simp
  | cons a L ih =>
    cases L with
    | nil => simp
    | cons b L' =>
      have hch_cons := List.isChain_cons_cons.mp hch
      have hle_tail : ∀ u ∈ b :: L', u.1 ≤ u.2 := fun u hu ↦ hle u (List.mem_cons_of_mem a hu)
      have hpw_cons := List.pairwise_cons.mp hpw
      have ih' := ih hle_tail hch_cons.2 hpw_cons.2
      cases L' with
      | nil => simp
      | cons c L'' =>
        have hch_cons2 := List.isChain_cons_cons.mp hch_cons.2
        simp only [List.tail_cons, List.zip_cons_cons, List.map_cons] at ih' ⊢
        rw [List.isChain_cons_cons]
        refine ⟨?_, ih'⟩
        have hle_b : b.1 ≤ b.2 := hle_tail b (by simp)
        omega

private lemma exists_getElem_of_mem_zip_tail {α : Type*} (L : List α) (pq : α × α)
    (hpq : pq ∈ L.zip L.tail) :
    ∃ (i : ℕ) (hi : i + 1 < L.length), L[i] = pq.1 ∧ L[i + 1] = pq.2 := by
  induction L with
  | nil => simp at hpq
  | cons a L ih =>
    cases L with
    | nil => simp at hpq
    | cons b L' =>
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hpq
      rcases hpq with rfl | hpq
      · exact ⟨0, by simp, rfl, rfl⟩
      · obtain ⟨i, hi, h1, h2⟩ := ih hpq
        exact ⟨i + 1, Nat.succ_lt_succ hi, h1, h2⟩

/-- Explicit interval partition of the complement `Finset.Icc 1 r \ s` for any nonempty
`s ⊆ Finset.Icc 1 r`. -/
theorem intervalPartition_sdiff_Icc_one {r : ℕ} {s : Finset ℕ}
    (hs_sub : s ⊆ Finset.Icc 1 r) (hs_ne : s.Nonempty) :
    (Finset.Icc 1 r \ s).intervalPartition =
      (if 1 < (s.intervalPartition.head (intervalPartition_ne_nil_of_nonempty hs_ne)).1 then
          [(1, (s.intervalPartition.head (intervalPartition_ne_nil_of_nonempty hs_ne)).1 - 1)]
        else []) ++
      ((s.intervalPartition.zip s.intervalPartition.tail).map
        (fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦ (pq.1.2 + 1, pq.2.1 - 1))) ++
      (if (s.intervalPartition.getLast (intervalPartition_ne_nil_of_nonempty hs_ne)).2 < r then
          [((s.intervalPartition.getLast (intervalPartition_ne_nil_of_nonempty hs_ne)).2 + 1, r)]
        else []) := by
  have hne : s.intervalPartition ≠ [] := intervalPartition_ne_nil_of_nonempty hs_ne
  set p₀ := s.intervalPartition.head hne
  set p₁ := s.intervalPartition.getLast hne
  have hp₀_mem : p₀.1 ∈ Finset.Icc 1 r := hs_sub (head_fst_mem_of_nonempty hs_ne)
  have hp₁_mem : p₁.2 ∈ Finset.Icc 1 r := hs_sub (getLast_snd_mem_of_nonempty hs_ne)
  rw [Finset.mem_Icc] at hp₀_mem hp₁_mem
  have hle_L : ∀ p ∈ s.intervalPartition, p.1 ≤ p.2 := fun p hp ↦ le_of_mem_intervalPartition hp
  have hch_L : s.intervalPartition.IsChain (fun p q : ℕ × ℕ ↦ p.2 + 2 ≤ q.1) :=
    isChain_intervalPartition s
  have hzip_ch : ∀ pq ∈ s.intervalPartition.zip s.intervalPartition.tail, pq.1.2 + 2 ≤ pq.2.1 :=
    zip_tail_isChain hch_L
  let leftGap : List (ℕ × ℕ) := if 1 < p₀.1 then [(1, p₀.1 - 1)] else []
  let midGaps : List (ℕ × ℕ) :=
    (s.intervalPartition.zip s.intervalPartition.tail).map (fun pq ↦ (pq.1.2 + 1, pq.2.1 - 1))
  let rightGap : List (ℕ × ℕ) := if p₁.2 < r then [(p₁.2 + 1, r)] else []
  change (Finset.Icc 1 r \ s).intervalPartition = leftGap ++ midGaps ++ rightGap
  symm
  refine intervalPartition_eq_of_isChain ?_ ?_ ?_
  · intro q hq
    simp only [leftGap, midGaps, rightGap, List.mem_append, List.mem_map] at hq
    rcases hq with (hq | ⟨pq, hpq, rfl⟩) | hq
    · split_ifs at hq with h1
      · simp only [List.mem_singleton] at hq
        rw [hq]
        omega
      · simp at hq
    · have := hzip_ch pq hpq
      omega
    · split_ifs at hq with h2
      · simp only [List.mem_singleton] at hq
        rw [hq]
        omega
      · simp at hq
  · have hch_mid : midGaps.IsChain (fun u v : ℕ × ℕ ↦ u.2 + 2 ≤ v.1) :=
      midGaps_isChain s.intervalPartition hle_L hch_L
    have hch_lm : (leftGap ++ midGaps).IsChain (fun u v : ℕ × ℕ ↦ u.2 + 2 ≤ v.1) := by
      rw [List.isChain_append]
      refine ⟨by dsimp [leftGap]; split_ifs <;> simp, hch_mid, fun u hu v hv ↦ ?_⟩
      dsimp [leftGap] at hu
      split_ifs at hu with h1
      · simp only [List.getLast?_singleton, Option.mem_def] at hu
        injection hu with hu
        rw [← hu]
        have hv_mem : v ∈ midGaps := List.mem_of_head? hv
        rw [List.mem_map] at hv_mem
        obtain ⟨pq, hpq, rfl⟩ := hv_mem
        have hpq1_mem : pq.1 ∈ s.intervalPartition := (List.of_mem_zip hpq).1
        have hpq1_le : pq.1.1 ≤ pq.1.2 := hle_L pq.1 hpq1_mem
        have hp₀_le : p₀.1 ≤ pq.1.1 := head_fst_le_of_mem hs_ne
          (mem_iff_exists_mem_intervalPartition.mpr
            ⟨pq.1, hpq1_mem, Finset.left_mem_Icc.mpr hpq1_le⟩)
        omega
      · simp at hu
    rw [List.isChain_append]
    refine ⟨hch_lm, by dsimp [rightGap]; split_ifs <;> simp, fun u hu v hv ↦ ?_⟩
    dsimp [rightGap] at hv
    split_ifs at hv with h2
    · simp only [List.head?_singleton, Option.mem_def] at hv
      injection hv with hv
      rw [← hv]
      have hu_mem : u ∈ leftGap ++ midGaps := List.mem_of_getLast? hu
      rcases List.mem_append.mp hu_mem with huL | huM
      · dsimp [leftGap] at huL
        split_ifs at huL with h1
        · simp only [List.mem_singleton] at huL
          rw [huL]
          have hp₀_le : p₀.1 ≤ p₁.2 :=
            head_fst_le_of_mem hs_ne (getLast_snd_mem_of_nonempty hs_ne)
          omega
        · simp at huL
      · rw [List.mem_map] at huM
        obtain ⟨pq, hpq, rfl⟩ := huM
        have hpq2_mem : pq.2 ∈ s.intervalPartition :=
          List.mem_of_mem_tail (List.of_mem_zip hpq).2
        have hpq2_le : pq.2.1 ≤ pq.2.2 := hle_L pq.2 hpq2_mem
        have hpq2_le_p₁ : pq.2.2 ≤ p₁.2 := le_getLast_snd_of_mem hs_ne
          (mem_iff_exists_mem_intervalPartition.mpr
            ⟨pq.2, hpq2_mem, Finset.right_mem_Icc.mpr hpq2_le⟩)
        omega
    · simp at hv
  · intro k
    rw [Finset.mem_sdiff, Finset.mem_Icc, mem_iff_exists_mem_intervalPartition]
    have hcover := mem_iff_exists_or_zip_tail s.intervalPartition hne hle_L hch_L k
    change p₀.1 ≤ k ∧ k ≤ p₁.2 ↔ _ at hcover
    simp_rw [List.mem_append]
    have hleft_mem : (∃ q ∈ leftGap, k ∈ Finset.Icc q.1 q.2) ↔
        1 < p₀.1 ∧ 1 ≤ k ∧ k ≤ p₀.1 - 1 := by
      dsimp [leftGap]
      split_ifs with h1 <;> simp [h1]
    have hmid_mem : (∃ q ∈ midGaps, k ∈ Finset.Icc q.1 q.2) ↔
        ∃ pq ∈ s.intervalPartition.zip s.intervalPartition.tail,
          pq.1.2 + 1 ≤ k ∧ k ≤ pq.2.1 - 1 := by
      simp [midGaps]
    have hright_mem : (∃ q ∈ rightGap, k ∈ Finset.Icc q.1 q.2) ↔
        p₁.2 < r ∧ p₁.2 + 1 ≤ k ∧ k ≤ r := by
      dsimp [rightGap]
      split_ifs with h2 <;> simp [h2]
    have hex_split : (∃ q, ((q ∈ leftGap ∨ q ∈ midGaps) ∨ q ∈ rightGap) ∧
        k ∈ Finset.Icc q.1 q.2) ↔
        (1 < p₀.1 ∧ 1 ≤ k ∧ k ≤ p₀.1 - 1) ∨
        (∃ pq ∈ s.intervalPartition.zip s.intervalPartition.tail,
          pq.1.2 + 1 ≤ k ∧ k ≤ pq.2.1 - 1) ∨
        (p₁.2 < r ∧ p₁.2 + 1 ≤ k ∧ k ≤ r) := by
      simp only [or_and_right, exists_or, hleft_mem, hmid_mem, hright_mem, or_assoc]
    rw [hex_split]
    constructor
    · rintro ⟨⟨hk1, hkr⟩, hnot_s⟩
      rcases lt_trichotomy k p₀.1 with hlt | rfl | hgt
      · exact Or.inl ⟨by omega, hk1, by omega⟩
      · exact absurd ⟨p₀, List.head_mem hne,
          Finset.mem_Icc.mpr ⟨le_rfl, hle_L p₀ (List.head_mem hne)⟩⟩ hnot_s
      · rcases le_or_gt k p₁.2 with hle1 | hgt1
        · rcases hcover.mp ⟨by omega, hle1⟩ with hs' | ⟨pq, hpq, hkpq⟩
          · exact absurd hs' hnot_s
          · rw [Finset.mem_Icc] at hkpq
            exact Or.inr (Or.inl ⟨pq, hpq, hkpq⟩)
        · exact Or.inr (Or.inr ⟨by omega, by omega, hkr⟩)
    · rintro (⟨h1, hk1, hkp⟩ | ⟨pq, hpq, hk1, hk2⟩ | ⟨h2, hkp, hkr⟩)
      · refine ⟨⟨hk1, by omega⟩, ?_⟩
        rintro ⟨p, hpL, hkp_mem⟩
        have hp_mem : p.1 ∈ s := mem_iff_exists_mem_intervalPartition.mpr
          ⟨p, hpL, Finset.left_mem_Icc.mpr (hle_L p hpL)⟩
        have hp₀_le := head_fst_le_of_mem hs_ne hp_mem
        have hp₀_eq : (s.intervalPartition.head (intervalPartition_ne_nil_of_nonempty hs_ne)).1 =
            p₀.1 := rfl
        rw [hp₀_eq] at hp₀_le
        rw [Finset.mem_Icc] at hkp_mem
        omega
      · have hpq2_mem : pq.2 ∈ s.intervalPartition :=
          List.mem_of_mem_tail (List.of_mem_zip hpq).2
        have hmem_pq1 : pq.1.2 ∈ Finset.Icc 1 r := hs_sub (mem_iff_exists_mem_intervalPartition.mpr
          ⟨pq.1, (List.of_mem_zip hpq).1,
            Finset.right_mem_Icc.mpr (hle_L pq.1 (List.of_mem_zip hpq).1)⟩)
        have hmem_pq2 : pq.2.1 ∈ Finset.Icc 1 r := hs_sub (mem_iff_exists_mem_intervalPartition.mpr
          ⟨pq.2, hpq2_mem, Finset.left_mem_Icc.mpr (hle_L pq.2 hpq2_mem)⟩)
        rw [Finset.mem_Icc] at hmem_pq1 hmem_pq2
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rintro ⟨p, hpL, hkp_mem⟩
        rw [Finset.mem_Icc] at hkp_mem
        have hpw_L := pairwise_of_isChain_gap hle_L hch_L
        obtain ⟨i, hi, hpq1_eq, hpq2_eq⟩ :=
          exists_getElem_of_mem_zip_tail s.intervalPartition pq hpq
        obtain ⟨j, hj, hp_eq⟩ := List.mem_iff_getElem.mp hpL
        rcases lt_trichotomy j i with hji | rfl | hij
        · have hpw_ji := List.pairwise_iff_getElem.mp hpw_L j i hj (by omega) hji
          rw [hp_eq, hpq1_eq] at hpw_ji
          have hle_p : p.1 ≤ p.2 := hle_L p hpL
          have hle_pq1 : pq.1.1 ≤ pq.1.2 := hle_L pq.1 (List.of_mem_zip hpq).1
          omega
        · have hp_pq1 : p = pq.1 := hp_eq.symm.trans hpq1_eq
          rw [hp_pq1] at hkp_mem
          omega
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with rfl | hj_gt
          · have hp_pq2 : p = pq.2 := hp_eq.symm.trans hpq2_eq
            rw [hp_pq2] at hkp_mem
            omega
          · have hpw_ij := List.pairwise_iff_getElem.mp hpw_L (i + 1) j hi hj hj_gt
            rw [hpq2_eq, hp_eq] at hpw_ij
            have hle_pq2 : pq.2.1 ≤ pq.2.2 := hle_L pq.2 hpq2_mem
            omega
      · refine ⟨⟨by omega, hkr⟩, ?_⟩
        rintro ⟨p, hpL, hkp_mem⟩
        have hp_mem : p.2 ∈ s := mem_iff_exists_mem_intervalPartition.mpr
          ⟨p, hpL, Finset.right_mem_Icc.mpr (hle_L p hpL)⟩
        have hle_p₁ := le_getLast_snd_of_mem hs_ne hp_mem
        have hp₁_eq :
            (s.intervalPartition.getLast (intervalPartition_ne_nil_of_nonempty hs_ne)).2 = p₁.2 :=
          rfl
        rw [hp₁_eq] at hle_p₁
        rw [Finset.mem_Icc] at hkp_mem
        omega

/-- Number of intervals in `Finset.Icc 1 r \ s` for any nonempty `s ⊆ Finset.Icc 1 r`. -/
theorem intervalCount_sdiff_Icc_one {r : ℕ} {s : Finset ℕ}
    (hs_sub : s ⊆ Finset.Icc 1 r) (hs_ne : s.Nonempty) :
    (Finset.Icc 1 r \ s).intervalCount =
      (if 1 ∈ s then 0 else 1) + (s.intervalCount - 1) + (if r ∈ s then 0 else 1) := by
  rw [intervalCount_def, intervalPartition_sdiff_Icc_one hs_sub hs_ne,
    List.length_append, List.length_append, List.length_map, zip_tail_length, ← intervalCount_def]
  have hne := intervalPartition_ne_nil_of_nonempty hs_ne
  have hp₀_mem : (s.intervalPartition.head hne).1 ∈ Finset.Icc 1 r :=
    hs_sub (head_fst_mem_of_nonempty hs_ne)
  have hp₁_mem : (s.intervalPartition.getLast hne).2 ∈ Finset.Icc 1 r :=
    hs_sub (getLast_snd_mem_of_nonempty hs_ne)
  rw [Finset.mem_Icc] at hp₀_mem hp₁_mem
  have h1_iff : 1 ∈ s ↔ (s.intervalPartition.head hne).1 = 1 := by
    constructor
    · intro h1
      have hle := head_fst_le_of_mem hs_ne h1
      omega
    · intro h1
      have hmem := head_fst_mem_of_nonempty hs_ne
      rwa [h1] at hmem
  have hr_iff : r ∈ s ↔ (s.intervalPartition.getLast hne).2 = r := by
    constructor
    · intro hr
      have hle := le_getLast_snd_of_mem hs_ne hr
      omega
    · intro hr
      have hmem := getLast_snd_mem_of_nonempty hs_ne
      rwa [hr] at hmem
  by_cases h1 : 1 ∈ s <;> by_cases hr : r ∈ s
  · have h1' := h1_iff.mp h1
    have hr' := hr_iff.mp hr
    simp [h1, hr, h1', hr']
  · have h1' := h1_iff.mp h1
    have hr' : (s.intervalPartition.getLast hne).2 < r := by
      have : (s.intervalPartition.getLast hne).2 ≠ r := mt hr_iff.mpr hr
      omega
    simp [h1, hr, h1', hr']
  · have h1' : 1 < (s.intervalPartition.head hne).1 := by
      have : (s.intervalPartition.head hne).1 ≠ 1 := mt h1_iff.mpr h1
      omega
    have hr' := hr_iff.mp hr
    simp [h1, hr, h1', hr']
  · have h1' : 1 < (s.intervalPartition.head hne).1 := by
      have : (s.intervalPartition.head hne).1 ≠ 1 := mt h1_iff.mpr h1
      omega
    have hr' : (s.intervalPartition.getLast hne).2 < r := by
      have : (s.intervalPartition.getLast hne).2 ≠ r := mt hr_iff.mpr hr
      omega
    simp [h1, hr, h1', hr']

end Finset
