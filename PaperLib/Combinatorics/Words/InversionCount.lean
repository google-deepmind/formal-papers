module

public import PaperLib.InformationTheory.Coding.InsertionBall

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Finite-Word Inversion Counts, Type-A Differences, and Shift Identities

This module defines the inversion count $\mathrm{inv}(w)$ of a finite word $w \in \alpha^*$ over
any linear order (`List.inversionCount`) and proves the concatenation formula, exact
middle-permutation invariance, the Type-A alternating-block swap difference
`List.inversionCount_typeA_diff`, and the binary-pair shift-difference identity
`List.inversionCount_shift_diff`.

## Main declarations

* `List.inversionCount`, `List.inversionCount_def`, `List.inversionCount_nil`,
  `List.inversionCount_singleton`, `List.inversionCount_cons`, `List.inversionCount_append`:
  word inversion count $\mathrm{inv}(w)$ and recursive / concatenation decompositions.
* `List.inversionCount_typeA_diff`: swapping an even-length alternating block
  `altWord a b (2 * k)` for `altWord b a (2 * k)` changes `inversionCount` by `k`.
* `List.inversionCount_shift_diff`: shifting `a` across `[b] ++ v ++ [b]` where `v` takes values
  in `{a, b}` changes `inversionCount` by `v.count b + 2`.
* `List.inversionCount_bool_witness`: positive evaluation and concrete Type-A / shift-difference
  `Bool` witnesses.

## References

* Zuo Ye, Xin Liu, Xiande Zhang, Gennian Ge, *Reconstruction of Sequences Distorted by Two
  Insertions*, arXiv:2302.09798 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace List

/-- The *inversion count* $\mathrm{inv}(w)$ of a finite word $w \in \alpha^*$ over a linear order:
the number of index pairs $i < j$ with $w[j] < w[i]$. -/
def inversionCount {α : Type*} [LinearOrder α] (w : List α) : ℕ :=
  ((Finset.univ : Finset (Fin w.length × Fin w.length)).filter
    fun p ↦ p.1 < p.2 ∧ w[p.2] < w[p.1]).card

/-- Definitional expansion of `List.inversionCount`. -/
theorem inversionCount_def {α : Type*} [LinearOrder α] (w : List α) :
    w.inversionCount = ((Finset.univ : Finset (Fin w.length × Fin w.length)).filter
      fun p ↦ p.1 < p.2 ∧ w[p.2] < w[p.1]).card := by rfl

/-- The empty word has inversion count `0`. -/
@[simp]
theorem inversionCount_nil {α : Type*} [LinearOrder α] :
    ([] : List α).inversionCount = 0 := by
  simp [inversionCount]

/-- Any length-`1` word has inversion count `0`. -/
@[simp]
theorem inversionCount_singleton {α : Type*} [LinearOrder α] (a : α) :
    [a].inversionCount = 0 := by
  rw [inversionCount_def, Finset.card_filter]
  simp only [length_singleton, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.lt_def,
    lt_self_iff_false, false_and, ↓reduceIte]

private def crossInversions {α : Type*} [LinearOrder α] (u v : List α) : ℕ :=
  ((Finset.univ : Finset (Fin u.length × Fin v.length)).filter fun p ↦ v[p.2] < u[p.1]).card

private lemma card_filter_getElem_lt {α : Type*} [LinearOrder α] (a : α) :
    ∀ w : List α,
      (Finset.univ.filter fun j : Fin w.length ↦ w[j] < a).card = w.countP (fun b ↦ decide (b < a))
  | [] => by simp
  | c :: w => by
    have ih := card_filter_getElem_lt a w
    rw [Finset.card_filter] at ih ⊢
    change (∑ j : Fin (w.length + 1), if (c :: w)[j] < a then 1 else 0) = _
    rw [Fin.sum_univ_succ, countP_cons]
    simp only [Fin.getElem_fin] at ih ⊢
    simp only [Fin.val_zero, getElem_cons_zero, Fin.val_succ, getElem_cons_succ, ih]
    by_cases hca : c < a <;> simp [hca, Nat.add_comm]

/-- Recursive formula for the inversion count of `a :: w`. -/
theorem inversionCount_cons {α : Type*} [LinearOrder α] (a : α) (w : List α) :
    (a :: w).inversionCount = w.inversionCount + w.countP (fun b ↦ decide (b < a)) := by
  rw [← card_filter_getElem_lt a w, inversionCount_def, inversionCount_def]
  simp only [Finset.card_filter, Fintype.sum_prod_type]
  change (∑ i : Fin (w.length + 1), ∑ j : Fin (w.length + 1),
    if i < j ∧ (a :: w)[j] < (a :: w)[i] then 1 else 0) = _
  rw [Fin.sum_univ_succ, Nat.add_comm]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.lt_def, Fin.val_zero, Fin.val_succ, Nat.not_lt_zero,
      false_and, ↓reduceIte, zero_add, Nat.add_lt_add_iff_right, getElem_cons_succ]
  · rw [Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.lt_def, Fin.val_zero, Fin.val_succ, lt_self_iff_false,
      false_and, ↓reduceIte, zero_add, Nat.zero_lt_succ, true_and, getElem_cons_zero,
      getElem_cons_succ]

private lemma crossInversions_cons_left {α : Type*} [LinearOrder α] (a : α) (u v : List α) :
    crossInversions (a :: u) v = crossInversions u v + v.countP (fun b ↦ decide (b < a)) := by
  rw [← card_filter_getElem_lt a v, crossInversions, crossInversions]
  simp only [Finset.card_filter, Fintype.sum_prod_type]
  change (∑ i : Fin (u.length + 1), ∑ j : Fin v.length,
    if v[j] < (a :: u)[i] then 1 else 0) = _
  rw [Fin.sum_univ_succ, Nat.add_comm]
  simp only [Fin.getElem_fin, Fin.val_zero, getElem_cons_zero, Fin.val_succ, getElem_cons_succ]
  rfl

private lemma crossInversions_eq_sum_map {α : Type*} [LinearOrder α] (u v : List α) :
    crossInversions u v = (u.map fun a ↦ v.countP (fun b ↦ decide (b < a))).sum := by
  induction u with
  | nil => simp [crossInversions]
  | cons a u ih => rw [crossInversions_cons_left, ih, map_cons, sum_cons, Nat.add_comm]

/-- Concatenation formula for `List.inversionCount`:
`inv(u ++ v) = inv(u) + inv(v) + #{(i, j) | v[j] < u[i]}`. -/
theorem inversionCount_append {α : Type*} [LinearOrder α] (u v : List α) :
    (u ++ v).inversionCount = u.inversionCount + v.inversionCount +
      ((Finset.univ : Finset (Fin u.length × Fin v.length)).filter
        fun p ↦ v[p.2] < u[p.1]).card := by
  change (u ++ v).inversionCount = u.inversionCount + v.inversionCount + crossInversions u v
  induction u with
  | nil => simp [crossInversions]
  | cons a u ih =>
    rw [cons_append, inversionCount_cons, inversionCount_cons, crossInversions_cons_left, ih,
      countP_append]; omega

private lemma inversionCount_eq_of_middle_perm {α : Type*} [LinearOrder α] (u v : List α)
    {c₁ c₂ : List α} (h : c₁.Perm c₂) :
    ((u ++ c₁ ++ v).inversionCount : ℤ) - ((u ++ c₂ ++ v).inversionCount : ℤ) =
      (c₁.inversionCount : ℤ) - (c₂.inversionCount : ℤ) := by
  have expand (c : List α) : (u ++ c ++ v).inversionCount = u.inversionCount + v.inversionCount +
      crossInversions u v + crossInversions u c + crossInversions c v + c.inversionCount := by
    have h1 : (u ++ c ++ v).inversionCount =
        (u ++ c).inversionCount + v.inversionCount + crossInversions (u ++ c) v :=
      inversionCount_append (u ++ c) v
    have h2 : (u ++ c).inversionCount =
        u.inversionCount + c.inversionCount + crossInversions u c :=
      inversionCount_append u c
    have happ : crossInversions (u ++ c) v = crossInversions u v + crossInversions c v := by
      simp only [crossInversions_eq_sum_map, map_append, sum_append]
    rw [h1, h2, happ]; omega
  rw [expand c₁, expand c₂,
    show crossInversions u c₁ = crossInversions u c₂ by
      simp only [crossInversions_eq_sum_map]
      exact congrArg sum (map_congr_left fun _ _ ↦ h.countP_eq _),
    show crossInversions c₁ v = crossInversions c₂ v by
      simp only [crossInversions_eq_sum_map]; exact (h.map _).sum_eq]
  push_cast; ring

private lemma natAbs_sub_add_eq (a k : ℕ) : Int.natAbs ((a : ℤ) - ((a + k : ℕ) : ℤ)) = k := by
  push_cast; rw [show (a : ℤ) - ((a : ℤ) + (k : ℤ)) = -(k : ℤ) by ring,
    Int.natAbs_neg, Int.natAbs_natCast]

private lemma natAbs_add_sub_eq (a k : ℕ) : Int.natAbs (((a + k : ℕ) : ℤ) - (a : ℤ)) = k := by
  push_cast; rw [show (a : ℤ) + (k : ℤ) - (a : ℤ) = (k : ℤ) by ring, Int.natAbs_natCast]

private lemma perm_altWord_two_mul {α : Type*} (a b : α) :
    ∀ k : ℕ, (altWord a b (2 * k)).Perm (altWord b a (2 * k))
  | 0 => by simp [altWord_zero]
  | k + 1 => by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, altWord_succ, altWord_succ,
      altWord_succ, altWord_succ]
    exact (Perm.swap b a _).trans (((perm_altWord_two_mul a b k).cons a).cons b)

private lemma countP_lt_altWord_two_mul {α : Type*} [LinearOrder α] {a b : α} (hab : a < b) :
    ∀ k : ℕ, (altWord a b (2 * k)).countP (fun z ↦ decide (z < a)) = 0 ∧
      (altWord b a (2 * k)).countP (fun z ↦ decide (z < a)) = 0 ∧
      (altWord a b (2 * k)).countP (fun z ↦ decide (z < b)) = k ∧
      (altWord b a (2 * k)).countP (fun z ↦ decide (z < b)) = k
  | 0 => by simp
  | k + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := countP_lt_altWord_two_mul hab k
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    simp only [altWord_succ, countP_cons, decide_eq_true_eq]
    exact ⟨by simp [hab.asymm, h1], by simp [hab.asymm, h2],
      by simp [hab, h3], by simp [hab, h4]⟩

private lemma inversionCount_altWord_two_mul_lt {α : Type*} [LinearOrder α] {a b : α}
    (hab : a < b) :
    ∀ k : ℕ, (altWord b a (2 * k)).inversionCount = (altWord a b (2 * k)).inversionCount + k
  | 0 => by simp
  | k + 1 => by
    have ih := inversionCount_altWord_two_mul_lt hab k
    obtain ⟨ha1, ha2, hb1, hb2⟩ := countP_lt_altWord_two_mul hab k
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, altWord_succ, altWord_succ,
      altWord_succ, altWord_succ, inversionCount_cons, inversionCount_cons,
      inversionCount_cons, inversionCount_cons]
    simp only [countP_cons, decide_eq_true_eq, hab, hab.asymm, ↓reduceIte]
    rw [ha1, ha2, hb1, hb2, ih]

/-- **Type-A inversion difference**: swapping an even-length alternating block `altWord a b (2 * k)`
for `altWord b a (2 * k)` changes `inversionCount` by exactly `k` in absolute value. -/
theorem inversionCount_typeA_diff {α : Type*} [LinearOrder α] (u v : List α) {a b : α}
    (hab : a ≠ b) (k : ℕ) :
    Int.natAbs (((u ++ altWord a b (2 * k) ++ v).inversionCount : ℤ) -
      ((u ++ altWord b a (2 * k) ++ v).inversionCount : ℤ)) = k := by
  rw [inversionCount_eq_of_middle_perm u v (perm_altWord_two_mul a b k)]
  rcases hab.lt_or_gt with hlt | hgt <;>
    [rw [inversionCount_altWord_two_mul_lt hlt k]; rw [inversionCount_altWord_two_mul_lt hgt k]]
  exacts [natAbs_sub_add_eq _ k, natAbs_add_sub_eq _ k]

private lemma countP_pair_inv {α : Type*} [LinearOrder α] {a b : α} (hab : a < b) :
    ∀ v : List α, (∀ z ∈ v, z = a ∨ z = b) →
      v.countP (fun z ↦ decide (z < a)) = 0 ∧ v.countP (fun z ↦ decide (z < b)) = v.count a ∧
      crossInversions v [b] = 0 ∧ crossInversions v [b, a] = v.count b ∧
      crossInversions v [a] = v.count b ∧ crossInversions v [a, b] = v.count b
  | [], _ => by simp [crossInversions]
  | c :: v, hmem => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      countP_pair_inv hab v fun z hz ↦ hmem z (mem_cons_of_mem c hz)
    rcases hmem c mem_cons_self with rfl | rfl
    · simp [crossInversions_cons_left, hab, hab.asymm, hab.ne, h1, h2, h3, h4, h5, h6]
    · have hc0 : ([c] : List α).countP (fun z ↦ decide (z < c)) = 0 := by simp
      have hca : ([c, a] : List α).countP (fun z ↦ decide (z < c)) = 1 := by simp [hab]
      have ha1 : ([a] : List α).countP (fun z ↦ decide (z < c)) = 1 := by simp [hab]
      have hac : ([a, c] : List α).countP (fun z ↦ decide (z < c)) = 1 := by simp [hab]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hab.asymm, h1]
      · simp [count_cons_of_ne hab.ne.symm, h2]
      · rw [crossInversions_cons_left, h3, hc0]
      · rw [crossInversions_cons_left, h4, hca, count_cons_self]
      · rw [crossInversions_cons_left, h5, ha1, count_cons_self]
      · rw [crossInversions_cons_left, h6, hac, count_cons_self]

/-- **Shift inversion identity**: shifting `a` across `[b] ++ v ++ [b]` where `v` consists only of
`a` and `b` (`a ≠ b`) changes `inversionCount` by `v.count b + 2` in absolute value. -/
theorem inversionCount_shift_diff {α : Type*} [LinearOrder α] (u v w : List α) {a b : α}
    (hab : a ≠ b) (hmem : ∀ z ∈ v, z = a ∨ z = b) :
    Int.natAbs (((u ++ [a, b] ++ v ++ [b] ++ w).inversionCount : ℤ) -
      ((u ++ [b] ++ v ++ [b, a] ++ w).inversionCount : ℤ)) = v.count b + 2 := by
  have hperm : ([a, b] ++ v ++ [b]).Perm ([b] ++ v ++ [b, a]) := by
    simpa [append_assoc] using
      (Perm.swap b a (v ++ [b])).trans ((perm_append_singleton a (v ++ [b])).symm.cons b)
  rw [show u ++ [a, b] ++ v ++ [b] ++ w = u ++ ([a, b] ++ v ++ [b]) ++ w by simp [append_assoc],
    show u ++ [b] ++ v ++ [b, a] ++ w = u ++ ([b] ++ v ++ [b, a]) ++ w by simp [append_assoc],
    inversionCount_eq_of_middle_perm u w hperm]
  have hnil : ([] : List α).inversionCount = 0 := inversionCount_nil
  have ex₂ (x₁ x₂ : α) (z : List α) : (x₁ :: x₂ :: (v ++ z)).inversionCount = v.inversionCount +
      z.inversionCount + crossInversions v z + (v ++ z).countP (fun t ↦ decide (t < x₂)) +
      (x₂ :: (v ++ z)).countP (fun t ↦ decide (t < x₁)) := by
    rw [inversionCount_cons, inversionCount_cons, inversionCount_append]; rfl
  have ex₁ (x₁ : α) (z : List α) : (x₁ :: (v ++ z)).inversionCount = v.inversionCount +
      z.inversionCount + crossInversions v z + (v ++ z).countP (fun t ↦ decide (t < x₁)) := by
    rw [inversionCount_cons, inversionCount_append]; rfl
  rcases hab.lt_or_gt with hlt | hgt
  · obtain ⟨h1, h2, h3, h4, _, _⟩ := countP_pair_inv hlt v hmem
    rw [show ([a, b] ++ v ++ [b]).inversionCount = v.inversionCount + v.count a by
        change (a :: b :: (v ++ [b])).inversionCount = _
        rw [ex₂ a b [b], inversionCount_cons, hnil, h3]
        simp [countP_append, hlt.asymm, h1, h2],
      show ([b] ++ v ++ [b, a]).inversionCount = v.inversionCount + v.count a + (v.count b + 2) by
        change (b :: (v ++ [b, a])).inversionCount = _
        rw [ex₁ b [b, a], inversionCount_cons, inversionCount_cons, hnil, h4]
        simp only [countP_append, countP_cons, countP_nil, decide_eq_true_eq, lt_self_iff_false,
          ↓reduceIte, hlt, add_zero, h2]
        omega]
    exact natAbs_sub_add_eq _ _
  · obtain ⟨h1, h2, _, _, h5, h6⟩ := countP_pair_inv hgt v fun z hz ↦ (hmem z hz).symm
    rw [show ([a, b] ++ v ++ [b]).inversionCount = v.inversionCount + v.count a + (v.count b + 2) by
        change (a :: b :: (v ++ [b])).inversionCount = _
        rw [ex₂ a b [b], inversionCount_cons, hnil, h5]
        simp only [countP_append, countP_cons, countP_nil, decide_eq_true_eq, lt_self_iff_false,
          ↓reduceIte, hgt, add_zero, h1, h2],
      show ([b] ++ v ++ [b, a]).inversionCount = v.inversionCount + v.count a by
        change (b :: (v ++ [b, a])).inversionCount = _
        rw [ex₁ b [b, a], inversionCount_cons, inversionCount_cons, hnil, h6]
        simp [countP_append, hgt.asymm, h1]]
    exact natAbs_add_sub_eq _ _

/-- Concrete `Bool` witnesses for `List.inversionCount`, `List.inversionCount_typeA_diff`, and
`List.inversionCount_shift_diff`. -/
theorem inversionCount_bool_witness :
    [true, false, true, false].inversionCount = 3 ∧
      Int.natAbs (([false, true, false, true].inversionCount : ℤ) -
        ([true, false, true, false].inversionCount : ℤ)) = 2 ∧
      Int.natAbs (([true, false, true, false, false].inversionCount : ℤ) -
        ([false, true, false, false, true].inversionCount : ℤ)) = 3 := by
  have h1 : [true, false, true, false].inversionCount = 3 := by decide
  have h2 := inversionCount_typeA_diff ([] : List Bool) ([] : List Bool)
    (by decide : false ≠ true) 2
  have h3 := inversionCount_shift_diff ([] : List Bool) [true, false] ([] : List Bool)
    (by decide : true ≠ false) (by simp)
  simp only [nil_append, append_nil, altWord_succ, altWord_zero, cons_append] at h2 h3
  have hcnt : [true, false].count false + 2 = 3 := by decide
  rw [hcnt] at h3
  exact ⟨h1, h2, h3⟩

end List
