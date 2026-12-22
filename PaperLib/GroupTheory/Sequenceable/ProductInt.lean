/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.GroupTheory.Sequenceable.Subset
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Subset Sequenceability in `ℤ` and Products with `ℤ`

Foundational results on additive subset sequenceability in `ℤ` and product groups `ℤ × H`:

1. **Unconditional sequenceability in `ℤ`**: every finite subset `S ⊆ ℤ \ {0}` is additively
   subset-sequenceable (`Finset.isAddSubsetSequenceable_int`,
   `AddCommGroup.grahamSubsetConjectureFor_int`), proved via reduction to positive sum and a
   two-pointer walk separating suffix sums of positive parts from prefix sums of negated negative
   parts.
2. **Unconditional base cases and sharpness in products with `ℤ`**:
   `GrahamSubsetConjectureFor (ℤ × PUnit)`, one-sided-sign subsets of `ℤ × H`
   (`Finset.isAddSubsetSequenceable_int_prod_of_pos_fst`,
   `Finset.isAddSubsetSequenceable_int_prod_of_neg_fst`), and explicit mixed-sign and
   zero-exclusion sharpness checks in `ℤ × ZMod 2`.

## Main declarations

- `Finset.isAddSubsetSequenceable_int`, `AddCommGroup.grahamSubsetConjectureFor_int`: every
  finite subset of `ℤ \ {0}` is additively subset-sequenceable.
- `AddCommGroup.grahamSubsetConjectureFor_int_prod_punit`,
  `Finset.isAddSubsetSequenceable_int_prod_of_pos_fst`,
  `Finset.isAddSubsetSequenceable_int_prod_of_neg_fst`,
  `AddCommGroup.not_isAddSubsetSequenceable_int_prod_zmod_two_zero`: unconditional base cases and
  sharpness results in products with `ℤ`.

## References

- B. Alspach and G. Liversidge, "On strongly sequenceable abelian groups", *The Art of Discrete
  and Applied Mathematics* 3 (2020), no. 1, #P1.02.
- P. Erdős and R. L. Graham, *Old and New Problems and Results in Combinatorial Number Theory*,
  Monographies de L'Enseignement Mathématique, vol. 28, 1980.
- A. B. Evans, *Orthogonal Latin Squares Based on Groups*, Springer, 2018.
- A. D. Keedwell and J. Dénes, *Latin Squares and their Applications*, Elsevier, 2015.
* Simone Costa, Stefano Della Fiore, *Weak Freiman isomorphisms and sequencings of small sets*,
  arXiv:2407.15785 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace Finset

section OneSidedProd

private lemma fst_partialSum {H : Type*} [AddGroup H] {n : ℕ} (a : Fin n → ℤ × H) (i : Fin n) :
    (partialSum a i).1 = partialSum (fun k ↦ (a k).1) i := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [partialSum_mk_succ, Prod.fst_add, ih (Nat.lt_of_succ_lt hk), partialSum_mk_succ]

private lemma partialSum_pos_of_pos {n : ℕ} {c : Fin n → ℤ} (hc : ∀ k, 0 < c k) (i : Fin n) :
    0 < partialSum c i := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => simpa [partialSum_mk_zero] using hc ⟨0, hk⟩
  | succ k ih =>
    rw [partialSum_mk_succ]
    exact add_pos (ih (Nat.lt_of_succ_lt hk)) (hc ⟨k + 1, hk⟩)

private lemma partialSum_strictMono_of_pos {n : ℕ} {c : Fin n → ℤ} (hc : ∀ k, 0 < c k) :
    StrictMono (partialSum c) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  change i < j at hij
  induction j with
  | zero => exact absurd hij (Nat.not_lt_zero i)
  | succ j ih =>
    rw [partialSum_mk_succ]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
    · exact lt_trans (ih (Nat.lt_of_succ_lt hj) hlt)
        (lt_add_of_pos_right _ (hc ⟨j + 1, hj⟩))
    · exact lt_add_of_pos_right _ (hc ⟨i + 1, hj⟩)

private lemma partialSum_neg_of_neg {n : ℕ} {c : Fin n → ℤ} (hc : ∀ k, c k < 0) (i : Fin n) :
    partialSum c i < 0 := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => simpa [partialSum_mk_zero] using hc ⟨0, hk⟩
  | succ k ih =>
    rw [partialSum_mk_succ]
    exact add_neg (ih (Nat.lt_of_succ_lt hk)) (hc ⟨k + 1, hk⟩)

private lemma partialSum_strictAnti_of_neg {n : ℕ} {c : Fin n → ℤ} (hc : ∀ k, c k < 0) :
    StrictAnti (partialSum c) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  change i < j at hij
  induction j with
  | zero => exact absurd hij (Nat.not_lt_zero i)
  | succ j ih =>
    rw [partialSum_mk_succ]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
    · exact lt_trans (add_lt_iff_neg_left _ |>.mpr (hc ⟨j + 1, hj⟩))
        (ih (Nat.lt_of_succ_lt hj) hlt)
    · exact add_lt_iff_neg_left _ |>.mpr (hc ⟨i + 1, hj⟩)

/-- Every finite subset `S ⊆ ℤ × H` whose elements all have strictly positive first coordinate is
additively subset-sequenceable. -/
theorem isAddSubsetSequenceable_int_prod_of_pos_fst {H : Type*} [AddGroup H]
    (S : Finset (ℤ × H)) (hpos : ∀ x ∈ S, (0 : ℤ) < x.1) :
    IsAddSubsetSequenceable (S : Set (ℤ × H)) := by
  let e : Fin S.card ≃ S := S.equivFin.symm
  let a : Fin S.card → ℤ × H := fun i ↦ (e i).val
  have ha_inj : Function.Injective a := Subtype.val_injective.comp e.injective
  have ha_rng : Set.range a = (S : Set (ℤ × H)) := by
    ext x
    simp only [Set.mem_range, SetLike.mem_coe, a]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  have hfst : ∀ i, 0 < (a i).1 := fun i ↦ hpos _ (e i).property
  refine ⟨S.card, a, ha_inj, ha_rng, fun i j hij ↦ ?_, fun i _ h0 ↦ ?_⟩
  · have h1 : partialSum (fun k ↦ (a k).1) i = partialSum (fun k ↦ (a k).1) j := by
      rw [← fst_partialSum, ← fst_partialSum, hij]
    exact (partialSum_strictMono_of_pos hfst).injective h1
  · have h1 : (partialSum a i).1 = 0 := by rw [h0, Prod.fst_zero]
    rw [fst_partialSum] at h1
    exact (partialSum_pos_of_pos hfst i).ne' h1

/-- Every finite subset `S ⊆ ℤ × H` whose elements all have strictly negative first coordinate is
additively subset-sequenceable. -/
theorem isAddSubsetSequenceable_int_prod_of_neg_fst {H : Type*} [AddGroup H]
    (S : Finset (ℤ × H)) (hneg : ∀ x ∈ S, x.1 < (0 : ℤ)) :
    IsAddSubsetSequenceable (S : Set (ℤ × H)) := by
  let e : Fin S.card ≃ S := S.equivFin.symm
  let a : Fin S.card → ℤ × H := fun i ↦ (e i).val
  have ha_inj : Function.Injective a := Subtype.val_injective.comp e.injective
  have ha_rng : Set.range a = (S : Set (ℤ × H)) := by
    ext x
    simp only [Set.mem_range, SetLike.mem_coe, a]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  have hfst : ∀ i, (a i).1 < 0 := fun i ↦ hneg _ (e i).property
  refine ⟨S.card, a, ha_inj, ha_rng, fun i j hij ↦ ?_, fun i _ h0 ↦ ?_⟩
  · have h1 : partialSum (fun k ↦ (a k).1) i = partialSum (fun k ↦ (a k).1) j := by
      rw [← fst_partialSum, ← fst_partialSum, hij]
    exact (partialSum_strictAnti_of_neg hfst).injective h1
  · have h1 : (partialSum a i).1 = 0 := by rw [h0, Prod.fst_zero]
    rw [fst_partialSum] at h1
    exact (partialSum_neg_of_neg hfst i).ne h1

end OneSidedProd

section IntSequencing

private lemma isAddSubsetSequenceable_int_of_pos (S : Finset ℤ) (hpos : ∀ x ∈ S, (0 : ℤ) < x) :
    IsAddSubsetSequenceable (S : Set ℤ) := by
  let e : ℤ ≃+ ℤ × PUnit.{1} :=
    { toFun := fun z ↦ (z, PUnit.unit)
      invFun := fun p ↦ p.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have himg : (e '' (S : Set ℤ)) =
      ((S.image (fun z ↦ (z, PUnit.unit)) : Finset (ℤ × PUnit.{1})) : Set (ℤ × PUnit.{1})) := by
    ext ⟨z, u⟩
    simp [e]
  rw [← e.isAddSubsetSequenceable_image, himg]
  refine isAddSubsetSequenceable_int_prod_of_pos_fst _ (fun p hp ↦ ?_)
  rcases Finset.mem_image.mp hp with ⟨z, hz, rfl⟩
  exact hpos z hz

private lemma perm_toList_cons {α : Type*} [DecidableEq α] {a : α} {A : Finset α}
    (ha : a ∈ A) {l : List α} (hl : l.Perm (A.erase a).toList) :
    (a :: l).Perm A.toList := by
  have hl_nd : l.Nodup := hl.nodup_iff.mpr (A.erase a).nodup_toList
  have ha_not : a ∉ l := by
    intro h
    have := hl.mem_iff.mp h
    simp at this
  refine (List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨ha_not, hl_nd⟩) A.nodup_toList).mpr
    fun x ↦ ?_
  simp only [List.mem_cons, hl.mem_iff, Finset.mem_toList, Finset.mem_erase]
  exact ⟨fun h ↦ h.elim (fun hx ↦ hx ▸ ha) (fun hx ↦ hx.2),
    fun hx ↦ by by_cases hax : x = a <;> simp_all⟩

private lemma perm_toList_append_singleton {α : Type*} [DecidableEq α] {a : α} {A : Finset α}
    (ha : a ∈ A) {l : List α} (hl : l.Perm (A.erase a).toList) :
    (l ++ [a]).Perm A.toList :=
  (List.perm_append_singleton a l).trans (perm_toList_cons ha hl)

private lemma list_drop_sum_pos {l : List ℕ} (hl : ∀ x ∈ l, 0 < x) {i : ℕ} (hi : i < l.length) :
    0 < (l.drop i).sum := by
  have hlen : 0 < (l.drop i).length := by simp; omega
  obtain ⟨x, hx_rest, hx_eq⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hlen)
  have hx_mem : x ∈ l := List.mem_of_mem_drop (hx_eq ▸ List.mem_cons_self)
  have hx_pos : 0 < x := hl x hx_mem
  rw [hx_eq, List.sum_cons]
  omega

private lemma list_take_succ_sum_pos {l : List ℕ} (hl : ∀ x ∈ l, 0 < x) {j : ℕ}
    (hj : j < l.length) : 0 < (l.take (j + 1)).sum := by
  have hlen : 0 < (l.take (j + 1)).length := by
    rw [List.length_take_of_le (by omega)]
    omega
  obtain ⟨y, hy_rest, hy_eq⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hlen)
  have hy_mem : y ∈ l := List.mem_of_mem_take (hy_eq ▸ List.mem_cons_self)
  have hy_pos : 0 < y := hl y hy_mem
  rw [hy_eq, List.sum_cons]
  omega

private lemma list_sum_drop_eq_sum_filter (lp : List ℕ) (r : ℕ) :
    (lp.drop r).sum =
      ∑ k ∈ (Finset.univ : Finset (Fin lp.length)).filter (r ≤ ·.val), lp[k] := by
  induction lp generalizing r with
  | nil => simp
  | cons x xs ih =>
    cases r with
    | zero =>
      simp only [List.drop_zero, List.sum_cons, Nat.zero_le, Finset.filter_true]
      have h0 := ih 0
      simp only [List.drop_zero, Nat.zero_le, Finset.filter_true] at h0
      rw [h0]
      change x + ∑ k : Fin xs.length, xs[k] = ∑ k : Fin (xs.length + 1), (x :: xs)[k]
      rw [Fin.sum_univ_succ]
      rfl
    | succ r =>
      simp only [List.drop_succ_cons, ih r]
      rw [Finset.sum_filter, Finset.sum_filter]
      change (∑ k : Fin xs.length, if r ≤ k.val then xs[k] else 0) =
        ∑ k : Fin (xs.length + 1), if r + 1 ≤ k.val then (x :: xs)[k] else 0
      rw [Fin.sum_univ_succ]
      simp

private lemma list_sum_take_eq_sum_filter (lq : List ℕ) (s : ℕ) :
    (lq.take s).sum =
      ∑ k ∈ (Finset.univ : Finset (Fin lq.length)).filter (·.val < s), lq[k] := by
  induction lq generalizing s with
  | nil => simp
  | cons y ys ih =>
    cases s with
    | zero =>
      simp only [List.take_zero, List.sum_nil]
      symm
      apply Finset.sum_eq_zero
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      omega
    | succ s =>
      simp only [List.take_succ_cons, List.sum_cons, ih s]
      rw [Finset.sum_filter, Finset.sum_filter]
      change (y + ∑ k : Fin ys.length, if k.val < s then ys[k] else 0) =
        ∑ k : Fin (ys.length + 1), if k.val < s + 1 then (y :: ys)[k] else 0
      rw [Fin.sum_univ_succ]
      simp [List.getElem_cons_zero, List.getElem_cons_succ]

private lemma exists_perm_suffix_sum_ne (l : List ℕ) (hl_nd : l.Nodup) (hl_pos : ∀ x ∈ l, 0 < x)
    {t : ℕ} (ht : t < l.sum) :
    ∃ l' : List ℕ, l'.Perm l ∧ ∀ i < l'.length, (l'.drop i).sum ≠ t := by
  by_cases hno : ∀ i < l.length, (l.drop i).sum ≠ t
  · exact ⟨l, List.Perm.refl l, hno⟩
  push Not at hno
  rcases hno with ⟨i, hi_lt, hi_eq⟩
  have hi0 : i ≠ 0 := by
    intro h0
    subst h0
    simp only [List.drop_zero] at hi_eq
    omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
  let pref := l.take k
  let a := l[k]
  let b := l[k + 1]
  let rest := l.drop (k + 2)
  have hl_eq : l = pref ++ a :: b :: rest := by
    have h1 : l.take k ++ l.drop k = l := List.take_append_drop k l
    have h2 : l.drop k = a :: l.drop (k + 1) := List.drop_eq_getElem_cons (by omega)
    have h3 : l.drop (k + 1) = b :: rest := List.drop_eq_getElem_cons hi_lt
    rw [h2, h3] at h1
    exact h1.symm
  have hab : a ≠ b := by
    have hnd : (pref ++ a :: b :: rest).Nodup := hl_eq ▸ hl_nd
    have hnd2 : (a :: b :: rest).Nodup := hnd.of_append_right
    exact fun h ↦ (List.nodup_cons.mp hnd2).1 (h ▸ List.mem_cons_self)
  have ha_pos : 0 < a := hl_pos a (List.getElem_mem (by omega))
  have hb_pos : 0 < b := hl_pos b (List.getElem_mem hi_lt)
  have hpref_len : pref.length = k := List.length_take_of_le (by omega)
  let l' := pref ++ b :: a :: rest
  refine ⟨l', ?_, fun r hr ↦ ?_⟩
  · rw [hl_eq]
    exact List.Perm.append_left pref (List.Perm.swap a b rest)
  · have hbrest : b + rest.sum = t := by
      have h3 : l.drop (k + 1) = b :: rest := List.drop_eq_getElem_cons hi_lt
      simpa [h3] using hi_eq
    rcases lt_trichotomy r (k + 1) with hr_lt | rfl | hr_gt
    · have hr_le : r ≤ pref.length := by omega
      have hd1 : l'.drop r = pref.drop r ++ b :: a :: rest := List.drop_append_of_le_length hr_le
      have hd2 : l.drop r = pref.drop r ++ a :: b :: rest := by
        conv_lhs => rw [hl_eq]
        exact List.drop_append_of_le_length hr_le
      have hsum_eq : (l'.drop r).sum = (l.drop r).sum := by
        rw [hd1, hd2]
        simp only [List.sum_append, List.sum_cons]
        omega
      rw [hsum_eq, hd2]
      simp only [List.sum_append, List.sum_cons]
      omega
    · have hpk : (pref ++ [b]).length = k + 1 := by simp [hpref_len]
      have hd : l'.drop (k + 1) = a :: rest := by
        have h : l' = (pref ++ [b]) ++ (a :: rest) := by simp [l']
        rw [h, List.drop_append, List.drop_eq_nil_of_le hpk.le, List.nil_append, hpk,
          Nat.sub_self, List.drop_zero]
      rw [hd, List.sum_cons]
      omega
    · have hpba : (pref ++ [b, a]).length = k + 2 := by simp [hpref_len]
      have hd : l'.drop r = rest.drop (r - (k + 2)) := by
        have h : l' = (pref ++ [b, a]) ++ rest := by simp [l']
        rw [h, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hpba]
      have hdrop_le : (rest.drop (r - (k + 2))).sum ≤ rest.sum := by
        have hs := congrArg List.sum (List.take_append_drop (r - (k + 2)) rest)
        rw [List.sum_append] at hs
        omega
      rw [hd]
      omega

private lemma exists_perm_prefix_sum_ne (l : List ℕ) (hl_nd : l.Nodup) (hl_pos : ∀ x ∈ l, 0 < x)
    {t : ℕ} (ht : t < l.sum) :
    ∃ l' : List ℕ, l'.Perm l ∧ ∀ j < l'.length, (l'.take (j + 1)).sum ≠ t := by
  obtain ⟨r, hr_perm, hr_avoid⟩ := exists_perm_suffix_sum_ne l.reverse
    (List.nodup_reverse.mpr hl_nd) (fun x hx ↦ hl_pos x (List.mem_reverse.mp hx))
    (by simpa [List.sum_reverse] using ht)
  refine ⟨r.reverse, ?_, fun j hj ↦ ?_⟩
  · exact (List.reverse_perm r).trans (hr_perm.trans (List.reverse_perm l))
  · rw [List.length_reverse] at hj
    rw [List.take_reverse, List.sum_reverse]
    exact hr_avoid (r.length - (j + 1)) (by omega)

private lemma exists_perm_split_avoiding (l : List ℕ) (hl_nd : l.Nodup)
    (hl_pos : ∀ x ∈ l, 0 < x) {t : ℕ} (ht : t < l.sum) :
    ∃ t_pref t_rest : List ℕ, (t_pref ++ t_rest).Perm l ∧ 0 < t_pref.length ∧
      t < t_pref.sum ∧ (∀ j < t_pref.length - 1, (t_pref.take (j + 1)).sum < t) := by
  classical
  obtain ⟨l', hl'_perm, hl'_avoid⟩ := exists_perm_prefix_sum_ne l hl_nd hl_pos ht
  have hl'_sum : t < l'.sum := hl'_perm.sum_eq.symm ▸ ht
  have hl'_len : 0 < l'.length := by
    by_contra h0
    have hnil : l' = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hnil] at hl'_sum
  have hex : ∃ k : ℕ, k < l'.length ∧ t < (l'.take (k + 1)).sum :=
    ⟨l'.length - 1, by omega, by
      rwa [show l'.length - 1 + 1 = l'.length by omega, List.take_length]⟩
  let k := Nat.find hex
  have hk_spec : k < l'.length ∧ t < (l'.take (k + 1)).sum := Nat.find_spec hex
  refine ⟨l'.take (k + 1), l'.drop (k + 1), ?_, ?_, hk_spec.2, fun j hj ↦ ?_⟩
  · simpa [List.take_append_drop] using hl'_perm
  · rw [List.length_take_of_le (by omega)]
    omega
  · rw [List.length_take_of_le (by omega)] at hj
    have hj_lt_k : j < k := by omega
    have hnot : ¬(j < l'.length ∧ t < (l'.take (j + 1)).sum) := Nat.find_min hex hj_lt_k
    have hle : (l'.take (j + 1)).sum ≤ t := by
      by_contra hgt
      exact hnot ⟨by omega, by omega⟩
    have hne := hl'_avoid j (by omega)
    rw [List.take_take, min_eq_left (by omega)]
    omega

private lemma twoPointer_exists (B_sum d : ℕ) (hd : 0 < d) :
    ∀ n : ℕ, ∀ (u v : ℕ) (A B : Finset ℕ), A.card + B.card = n →
      (∀ a ∈ A, 0 < a) → (∀ b ∈ B, 0 < b) →
      u + ∑ a ∈ A, a = B_sum + d →
      v + ∑ b ∈ B, b = B_sum →
      u ≠ v → (A.Nonempty → u ≠ B_sum) → d ∉ A →
      ∃ lp lq : List ℕ, lp.Perm A.toList ∧ lq.Perm B.toList ∧
        (∀ i < lp.length, ∀ j < lq.length,
          (lp.drop i).sum + u ≠ v + (lq.take (j + 1)).sum) ∧
        (u < v → ∀ i < lp.length, (lp.drop i).sum + u ≠ v) ∧
        (v < u → ∀ j < lq.length, v + (lq.take (j + 1)).sum ≠ u) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u v A B hcard hApos hBpos hA hB huv huB hdA
    by_cases hAne : A = ∅
    · subst hAne
      simp only [sum_empty, add_zero] at hA
      have hvu : v < u := by
        have hle : v ≤ B_sum := by omega
        omega
      refine ⟨[], B.toList, by simp, List.Perm.refl _, fun i hi ↦ by simp at hi,
        fun huv' ↦ by omega, fun _ j hj ↦ ?_⟩
      have htake_le : (B.toList.take (j + 1)).sum ≤ B.toList.sum := by
        have hs := congrArg List.sum (List.take_append_drop (j + 1) B.toList)
        rw [List.sum_append] at hs
        omega
      have hBsum : B.toList.sum = ∑ b ∈ B, b := Finset.sum_toList B
      omega
    have hA_ne : A.Nonempty := Finset.ne_empty_iff_nonempty.mp hAne
    by_cases hBne : B = ∅
    · subst hBne
      simp only [sum_empty, add_zero] at hB
      subst hB
      rcases lt_or_gt_of_ne huv with huv_lt | hvu_lt
      · have htarget : v - u < A.toList.sum := by
          rw [Finset.sum_toList]
          omega
        obtain ⟨lp, hlp_perm, hlp_avoid⟩ := exists_perm_suffix_sum_ne A.toList A.nodup_toList
          (fun a ha ↦ hApos a (Finset.mem_toList.mp ha)) htarget
        refine ⟨lp, [], hlp_perm, by simp, fun _ _ _ hj ↦ by simp at hj,
          fun _ i hi ↦ ?_, fun hvu' ↦ by omega⟩
        have := hlp_avoid i hi
        omega
      · refine ⟨A.toList, [], List.Perm.refl _, by simp, fun _ _ _ hj ↦ by simp at hj,
          fun huv' ↦ by omega, fun _ j hj ↦ by simp at hj⟩
    have hB_ne : B.Nonempty := Finset.ne_empty_iff_nonempty.mp hBne
    rcases lt_or_gt_of_ne huv with huv_lt | hvu_lt
    · have hsumB_pos : 0 < ∑ b ∈ B, b :=
        Finset.sum_pos (fun b hb ↦ hBpos b hb) hB_ne
      have hv_lt_B : v < B_sum := by omega
      have hchoose : ∃ a ∈ A, u + a ≠ v ∧ ((A.erase a).Nonempty → u + a ≠ B_sum) := by
        by_cases hAc1 : A.card = 1
        · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hAc1
          refine ⟨a, Finset.mem_singleton_self a, ?_, fun hne ↦ by simp at hne⟩
          simp only [Finset.sum_singleton] at hA
          omega
        by_cases hAc2 : A.card = 2
        · obtain ⟨a₁, a₂, ha12, rfl⟩ := Finset.card_eq_two.mp hAc2
          have hsumA : ∑ a ∈ ({a₁, a₂} : Finset ℕ), a = a₁ + a₂ := Finset.sum_pair ha12
          rw [hsumA] at hA
          by_cases h1 : u + a₁ ≠ v ∧ u + a₁ ≠ B_sum
          · exact ⟨a₁, Finset.mem_insert_self _ _, h1.1, fun _ ↦ h1.2⟩
          · refine ⟨a₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_, fun _ ↦ ?_⟩
            · intro h2v
              rcases not_and_or.mp h1 with h1v | h1B
              · have : u + a₁ = v := by omega
                exact ha12 (by omega)
              · have h1B' : u + a₁ = B_sum := by omega
                have ha2d : a₂ = d := by omega
                exact hdA (ha2d ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            · intro h2B
              rcases not_and_or.mp h1 with h1v | h1B
              · have h1v' : u + a₁ = v := by omega
                have ha1d : a₁ = d := by omega
                exact hdA (ha1d ▸ Finset.mem_insert_self _ _)
              · have : u + a₁ = B_sum := by omega
                exact ha12 (by omega)
        · have hAc3 : 3 ≤ A.card := by
            have := hA_ne.card_pos
            omega
          let A' := (A.erase (v - u)).erase (B_sum - u)
          have hcard1 : A.card - 1 ≤ (A.erase (v - u)).card := Finset.pred_card_le_card_erase
          have hcard2 : (A.erase (v - u)).card - 1 ≤ A'.card := Finset.pred_card_le_card_erase
          have hA'ne : A'.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨a, ha⟩ := hA'ne
          have haA : a ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)
          have hane1 : a ≠ v - u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)
          have hane2 : a ≠ B_sum - u := Finset.ne_of_mem_erase ha
          exact ⟨a, haA, by omega, fun _ ↦ by omega⟩
      obtain ⟨a, haA, hauv, hauB⟩ := hchoose
      let A' := A.erase a
      have hcard' : A'.card + B.card < n := by
        have hlt : A'.card < A.card := Finset.card_erase_lt_of_mem haA
        omega
      have hA' : (u + a) + ∑ x ∈ A', x = B_sum + d := by
        have hsum := Finset.add_sum_erase A id haA
        simp only [id_eq] at hsum
        change a + ∑ x ∈ A', x = ∑ x ∈ A, x at hsum
        omega
      have hdA' : d ∉ A' := fun h ↦ hdA (Finset.mem_of_mem_erase h)
      obtain ⟨lp', lq, hlp'_perm, hlq_perm, hdisj, hl_avoid, hq_avoid⟩ :=
        ih (A'.card + B.card) hcard' (u + a) v A' B rfl
          (fun x hx ↦ hApos x (Finset.mem_of_mem_erase hx)) hBpos hA' hB hauv hauB hdA'
      have hA'pos : ∀ x ∈ lp', 0 < x := fun x hx ↦
        hApos x (Finset.mem_of_mem_erase (Finset.mem_toList.mp (hlp'_perm.mem_iff.mp hx)))
      have hBpos' : ∀ y ∈ lq, 0 < y := fun y hy ↦
        hBpos y (Finset.mem_toList.mp (hlq_perm.mem_iff.mp hy))
      refine ⟨lp' ++ [a], lq, perm_toList_append_singleton haA hlp'_perm, hlq_perm,
        fun i hi j hj ↦ ?_, fun _ i hi ↦ ?_, fun hvu' ↦ by omega⟩
      · rw [List.length_append, List.length_singleton] at hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
        · rw [List.drop_append_of_le_length hilt.le]
          simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero]
          have h := hdisj i hilt j hj
          omega
        · rw [List.drop_left]
          simp only [List.sum_cons, List.sum_nil, add_zero]
          rcases lt_or_gt_of_ne hauv with hlt | hgt
          · have hp := list_take_succ_sum_pos hBpos' hj
            omega
          · have hq := hq_avoid hgt j hj
            omega
      · rw [List.length_append, List.length_singleton] at hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
        · rw [List.drop_append_of_le_length hilt.le]
          simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero]
          rcases lt_or_gt_of_ne hauv with hlt | hgt
          · have hl := hl_avoid hlt i hilt
            omega
          · have hp := list_drop_sum_pos hA'pos hilt
            omega
        · rw [List.drop_left]
          simp only [List.sum_cons, List.sum_nil, add_zero]
          omega
    · have hchoose : ∃ b ∈ B, v + b ≠ u := by
        by_cases hBc1 : B.card = 1
        · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hBc1
          simp only [Finset.sum_singleton] at hB
          exact ⟨b, Finset.mem_singleton_self b, fun h ↦ huB hA_ne (by omega)⟩
        · have hBc2 : 1 < B.card := by
            have := hB_ne.card_pos
            omega
          obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := Finset.one_lt_card.mp hBc2
          by_cases h1 : v + b₁ = u
          · exact ⟨b₂, hb₂, by omega⟩
          · exact ⟨b₁, hb₁, h1⟩
      obtain ⟨b, hbB, hbuv⟩ := hchoose
      let B' := B.erase b
      have hcard' : A.card + B'.card < n := by
        have hlt : B'.card < B.card := Finset.card_erase_lt_of_mem hbB
        omega
      have hB' : (v + b) + ∑ y ∈ B', y = B_sum := by
        have hsum := Finset.add_sum_erase B id hbB
        simp only [id_eq] at hsum
        change b + ∑ y ∈ B', y = ∑ y ∈ B, y at hsum
        omega
      obtain ⟨lp, lq', hlp_perm, hlq'_perm, hdisj, hl_avoid, hq_avoid⟩ :=
        ih (A.card + B'.card) hcard' u (v + b) A B' rfl hApos
          (fun y hy ↦ hBpos y (Finset.mem_of_mem_erase hy)) hA hB' hbuv.symm huB hdA
      have hApos' : ∀ x ∈ lp, 0 < x := fun x hx ↦
        hApos x (Finset.mem_toList.mp (hlp_perm.mem_iff.mp hx))
      have hB'pos : ∀ y ∈ lq', 0 < y := fun y hy ↦
        hBpos y (Finset.mem_of_mem_erase (Finset.mem_toList.mp (hlq'_perm.mem_iff.mp hy)))
      refine ⟨lp, b :: lq', hlp_perm, perm_toList_cons hbB hlq'_perm,
        fun i hi j hj ↦ ?_, fun huv' ↦ by omega, fun _ j hj ↦ ?_⟩
      · cases j with
        | zero =>
          simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero]
          rcases lt_or_gt_of_ne hbuv with hlt | hgt
          · have hp := list_drop_sum_pos hApos' hi
            omega
          · have hl := hl_avoid hgt i hi
            omega
        | succ j' =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
          simp only [List.take_succ_cons, List.sum_cons]
          have h := hdisj i hi j' hj
          omega
      · cases j with
        | zero =>
          simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero]
          exact hbuv
        | succ j' =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
          simp only [List.take_succ_cons, List.sum_cons]
          rcases lt_or_gt_of_ne hbuv with hlt | hgt
          · have hq := hq_avoid hlt j' hj
            omega
          · have hp := list_take_succ_sum_pos hB'pos hj
            omega

private lemma exists_perm_disjoint_sums :
    ∀ n : ℕ, ∀ (P Q : Finset ℕ), P.card = n → P.Nonempty → Q.Nonempty →
      (∀ a ∈ P, 0 < a) → (∀ b ∈ Q, 0 < b) → ∑ b ∈ Q, b < ∑ a ∈ P, a →
      ∃ lp lq : List ℕ, lp.Perm P.toList ∧ lq.Perm Q.toList ∧
        ∀ i < lp.length, ∀ j < lq.length, (lp.drop i).sum ≠ (lq.take (j + 1)).sum := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P Q hPcard hPne hQne hPpos hQpos hlt
    let B_sum := ∑ b ∈ Q, b
    let d := (∑ a ∈ P, a) - B_sum
    have hd_pos : 0 < d := by omega
    have hB_pos : 0 < B_sum := Finset.sum_pos (fun b hb ↦ hQpos b hb) hQne
    by_cases hP1 : P.card = 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hP1
      refine ⟨[a], Q.toList, by simp, List.Perm.refl _, fun i hi j hj ↦ ?_⟩
      simp only [List.length_singleton, Nat.lt_one_iff] at hi
      subst hi
      simp only [List.drop_zero, List.sum_cons, List.sum_nil, add_zero]
      have htake_le : (Q.toList.take (j + 1)).sum ≤ Q.toList.sum := by
        have hs := congrArg List.sum (List.take_append_drop (j + 1) Q.toList)
        rw [List.sum_append] at hs
        omega
      have hQsum : Q.toList.sum = B_sum := Finset.sum_toList Q
      simp only [Finset.sum_singleton] at hlt
      omega
    by_cases hlt_d : ∃ a ∈ P, a < d
    · obtain ⟨a, haP, had⟩ := hlt_d
      let P' := P.erase a
      have hP'sum : B_sum < ∑ x ∈ P', x := by
        have hsum := Finset.add_sum_erase P id haP
        simp only [id_eq] at hsum
        change a + ∑ x ∈ P', x = ∑ x ∈ P, x at hsum
        omega
      have hP'ne : P'.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hP'sum
        omega
      have hP'card : P'.card < n := by
        rw [← hPcard]
        exact Finset.card_erase_lt_of_mem haP
      obtain ⟨lp', lq, hlp'_perm, hlq_perm, hdisj⟩ :=
        ih P'.card hP'card P' Q rfl hP'ne hQne
          (fun x hx ↦ hPpos x (Finset.mem_of_mem_erase hx)) hQpos hP'sum
      refine ⟨a :: lp', lq, perm_toList_cons haP hlp'_perm, hlq_perm, fun i hi j hj ↦ ?_⟩
      cases i with
      | zero =>
        simp only [List.drop_zero, List.sum_cons]
        have hlp'_sum : lp'.sum = ∑ x ∈ P', x := by
          rw [hlp'_perm.sum_eq, Finset.sum_toList]
        have htake_le : (lq.take (j + 1)).sum ≤ lq.sum := by
          have hs := congrArg List.sum (List.take_append_drop (j + 1) lq)
          rw [List.sum_append] at hs
          omega
        have hlq_sum : lq.sum = B_sum := by rw [hlq_perm.sum_eq, Finset.sum_toList]
        have hsum := Finset.add_sum_erase P id haP
        simp only [id_eq] at hsum
        change a + ∑ x ∈ P', x = ∑ x ∈ P, x at hsum
        omega
      | succ i' =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
        simp only [List.drop_succ_cons]
        exact hdisj i' hi j hj
    · by_cases hdP : d ∈ P
      · let P' := P.erase d
        have hP'sum : ∑ x ∈ P', x = B_sum := by
          have hsum := Finset.add_sum_erase P id hdP
          simp only [id_eq] at hsum
          change d + ∑ x ∈ P', x = ∑ x ∈ P, x at hsum
          omega
        have hP'ne : P'.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hP'sum
          omega
        obtain ⟨a₁, ha₁⟩ := hP'ne
        have ha₁P : a₁ ∈ P := Finset.mem_of_mem_erase ha₁
        have ha₁_ne : a₁ ≠ d := Finset.ne_of_mem_erase ha₁
        have ha₁_ge : d ≤ a₁ := by
          by_contra hlt_a₁
          exact hlt_d ⟨a₁, ha₁P, by omega⟩
        have hd_lt_B : d < B_sum := by
          have hle : a₁ ≤ ∑ x ∈ P', x :=
            Finset.single_le_sum (fun x _ ↦ Nat.zero_le x) ha₁
          omega
        have hQ_sum : d < Q.toList.sum := by
          rw [Finset.sum_toList]
          exact hd_lt_B
        obtain ⟨t_pref, t_rest, ht_perm, ht_len, ht_sum, ht_less⟩ :=
          exists_perm_split_avoiding Q.toList Q.nodup_toList
            (fun b hb ↦ hQpos b (Finset.mem_toList.mp hb)) hQ_sum
        have ht_nd : (t_pref ++ t_rest).Nodup := ht_perm.nodup_iff.mpr Q.nodup_toList
        have ht_rest_nd : t_rest.Nodup := ht_nd.of_append_right
        have ht_rest_perm : t_rest.toFinset.toList.Perm t_rest :=
          (List.perm_ext_iff_of_nodup t_rest.toFinset.nodup_toList ht_rest_nd).mpr fun x ↦ by
            simp
        have ht_rest_sum : ∑ b ∈ t_rest.toFinset, b = t_rest.sum := by
          rw [← Finset.sum_toList, ht_rest_perm.sum_eq]
        have ht_both_sum : t_pref.sum + t_rest.sum = B_sum := by
          rw [← List.sum_append, ht_perm.sum_eq, Finset.sum_toList]
        have ht_rest_pos : ∀ b ∈ t_rest.toFinset, 0 < b := fun b hb ↦ by
          have hb1 : b ∈ t_rest := List.mem_toFinset.mp hb
          have hb2 : b ∈ t_pref ++ t_rest := List.mem_append_right _ hb1
          exact hQpos b (Finset.mem_toList.mp (ht_perm.mem_iff.mp hb2))
        obtain ⟨lp', lq', hlp'_perm, hlq'_perm, hdisj, hl_avoid, _⟩ :=
          twoPointer_exists B_sum d hd_pos (P'.card + t_rest.toFinset.card) d t_pref.sum
            P' t_rest.toFinset rfl (fun x hx ↦ hPpos x (Finset.mem_of_mem_erase hx))
            ht_rest_pos (by omega) (by omega) (by omega) (fun _ ↦ by omega)
            (Finset.notMem_erase d P)
        have hP'pos : ∀ x ∈ lp', 0 < x := fun x hx ↦
          hPpos x (Finset.mem_of_mem_erase (Finset.mem_toList.mp (hlp'_perm.mem_iff.mp hx)))
        refine ⟨lp' ++ [d], t_pref ++ lq', perm_toList_append_singleton hdP hlp'_perm, ?_,
          fun i hi j hj ↦ ?_⟩
        · exact (List.Perm.append_left t_pref (hlq'_perm.trans ht_rest_perm)).trans ht_perm
        · rw [List.length_append, List.length_singleton] at hi
          rw [List.length_append] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
          · rw [List.drop_append_of_le_length hilt.le]
            simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero]
            have hp := list_drop_sum_pos hP'pos hilt
            rcases lt_trichotomy j (t_pref.length - 1) with hj_lt | hj_eq | hj_gt
            · have hj_le : j + 1 ≤ t_pref.length := by omega
              rw [List.take_append_of_le_length hj_le]
              have hlt_d := ht_less j hj_lt
              omega
            · have hj_le : j + 1 ≤ t_pref.length := by omega
              rw [List.take_append_of_le_length hj_le, show j + 1 = t_pref.length by omega,
                List.take_length]
              exact hl_avoid ht_sum i hilt
            · have hle_j : t_pref.length ≤ j + 1 := by omega
              rw [List.take_append, List.take_of_length_le hle_j]
              rw [show lq'.take (j + 1 - t_pref.length) =
                lq'.take ((j - t_pref.length) + 1) from by congr 1; omega, List.sum_append]
              exact hdisj i hilt (j - t_pref.length) (by omega)
          · rw [List.drop_left]
            simp only [List.sum_cons, List.sum_nil, add_zero]
            rcases lt_trichotomy j (t_pref.length - 1) with hj_lt | hj_eq | hj_gt
            · have hj_le : j + 1 ≤ t_pref.length := by omega
              rw [List.take_append_of_le_length hj_le]
              have hlt_d := ht_less j hj_lt
              omega
            · have hj_le : j + 1 ≤ t_pref.length := by omega
              rw [List.take_append_of_le_length hj_le, show j + 1 = t_pref.length by omega,
                List.take_length]
              omega
            · have hle_j : t_pref.length ≤ j + 1 := by omega
              rw [List.take_append, List.take_of_length_le hle_j, List.sum_append]
              omega
      · obtain ⟨b₀, hb₀Q⟩ := hQne
        let Q' := Q.erase b₀
        have hb₀_pos : 0 < b₀ := hQpos b₀ hb₀Q
        have hQ'sum : b₀ + ∑ b ∈ Q', b = B_sum := by
          have hsum := Finset.add_sum_erase Q id hb₀Q
          simp only [id_eq] at hsum
          change b₀ + ∑ b ∈ Q', b = ∑ b ∈ Q, b at hsum
          omega
        obtain ⟨lp, lq', hlp_perm, hlq'_perm, hdisj, hl_avoid, _⟩ :=
          twoPointer_exists B_sum d hd_pos (P.card + Q'.card) 0 b₀ P Q' rfl hPpos
            (fun b hb ↦ hQpos b (Finset.mem_of_mem_erase hb)) (by omega) hQ'sum hb₀_pos.ne
            (fun _ ↦ hB_pos.ne) hdP
        refine ⟨lp, b₀ :: lq', hlp_perm, perm_toList_cons hb₀Q hlq'_perm, fun i hi j hj ↦ ?_⟩
        cases j with
        | zero =>
          simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero]
          have h := hl_avoid hb₀_pos i hi
          omega
        | succ j' =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
          simp only [List.take_succ_cons, List.sum_cons]
          have h := hdisj i hi j' hj
          omega

private lemma isAddSubsetSequenceable_int_of_pos_sum (S : Finset ℤ) (h0 : (0 : ℤ) ∉ S)
    (hsum : (0 : ℤ) < ∑ x ∈ S, x) : IsAddSubsetSequenceable (S : Set ℤ) := by
  let Spos := S.filter (0 < ·)
  let Sneg := S.filter (· < 0)
  let P : Finset ℕ := Spos.image Int.natAbs
  let Q : Finset ℕ := Sneg.image Int.natAbs
  have hPpos : ∀ a ∈ P, 0 < a := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    have hxpos : 0 < x := (Finset.mem_filter.mp hx).2
    exact Int.natAbs_pos.mpr hxpos.ne'
  have hQpos : ∀ b ∈ Q, 0 < b := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨x, hx, rfl⟩
    have hxneg : x < 0 := (Finset.mem_filter.mp hx).2
    exact Int.natAbs_pos.mpr hxneg.ne
  have hPsum : (∑ a ∈ P, (a : ℤ)) = ∑ x ∈ Spos, x := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxpos : 0 < x := (Finset.mem_filter.mp hx).2
      exact Int.natAbs_of_nonneg hxpos.le
    · intro x hx y hy hxy
      have hxpos : 0 < x := (Finset.mem_filter.mp hx).2
      have hypos : 0 < y := (Finset.mem_filter.mp hy).2
      omega
  have hQsum : (∑ b ∈ Q, (b : ℤ)) = - ∑ x ∈ Sneg, x := by
    rw [Finset.sum_image]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxneg : x < 0 := (Finset.mem_filter.mp hx).2
      omega
    · intro x hx y hy hxy
      have hxneg : x < 0 := (Finset.mem_filter.mp hx).2
      have hyneg : y < 0 := (Finset.mem_filter.mp hy).2
      omega
  have hS_union : S = Spos ∪ Sneg := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Spos, Sneg]
    constructor
    · intro hx
      have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · right; exact ⟨hx, hlt⟩
      · exact absurd rfl hx0
      · left; exact ⟨hx, hgt⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hS_disj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 : 0 < x := (Finset.mem_filter.mp hx1).2
    have h2 : x < 0 := (Finset.mem_filter.mp hx2).2
    omega
  have hSsum_split : ∑ x ∈ S, x = (∑ a ∈ P, (a : ℤ)) - (∑ b ∈ Q, (b : ℤ)) := by
    rw [hS_union, Finset.sum_union hS_disj, hPsum, hQsum]
    omega
  have hQP_lt : ∑ b ∈ Q, b < ∑ a ∈ P, a := by
    have h1 : ((∑ b ∈ Q, b : ℕ) : ℤ) = ∑ b ∈ Q, (b : ℤ) := by push_cast; rfl
    have h2 : ((∑ a ∈ P, a : ℕ) : ℤ) = ∑ a ∈ P, (a : ℤ) := by push_cast; rfl
    omega
  by_cases hQe : Q = ∅
  · refine isAddSubsetSequenceable_int_of_pos S fun x hx ↦ ?_
    have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · have : x.natAbs ∈ Q := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, hlt⟩)
      simp [hQe] at this
    · exact absurd rfl hx0
    · exact hgt
  have hQne : Q.Nonempty := Finset.ne_empty_iff_nonempty.mp hQe
  have hPne : P.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hQP_lt
    omega
  obtain ⟨lp, lq, hlp_perm, hlq_perm, hdisj⟩ :=
    exists_perm_disjoint_sums P.card P Q rfl hPne hQne hPpos hQpos hQP_lt
  let wp : List ℤ := lp.map (fun a : ℕ ↦ (a : ℤ))
  let wq : List ℤ := lq.map (fun y : ℕ ↦ -(y : ℤ))
  let w : List ℤ := wp ++ wq
  have hlp_nd : lp.Nodup := hlp_perm.nodup_iff.mpr P.nodup_toList
  have hlq_nd : lq.Nodup := hlq_perm.nodup_iff.mpr Q.nodup_toList
  have hwp_nd : wp.Nodup := hlp_nd.map (fun _ _ h ↦ Int.ofNat.inj h)
  have hwq_nd : wq.Nodup := hlq_nd.map (fun _ _ h ↦ Int.ofNat.inj (neg_inj.mp h))
  have hw_nd : w.Nodup := by
    refine List.nodup_append.mpr ⟨hwp_nd, hwq_nd, fun x hx y hy hxy ↦ ?_⟩
    rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
    have ha_pos : 0 < a := hPpos a (Finset.mem_toList.mp (hlp_perm.mem_iff.mp ha))
    have hb_pos : 0 < b := hQpos b (Finset.mem_toList.mp (hlq_perm.mem_iff.mp hb))
    omega
  let f : Fin w.length → ℤ := fun k ↦ w[k]
  have hf_inj : Function.Injective f := fun i j hij ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hw_nd).mp hij)
  have hf_rng : Set.range f = (S : Set ℤ) := by
    ext x
    simp only [Set.mem_range, SetLike.mem_coe, f]
    constructor
    · rintro ⟨⟨k, hk⟩, rfl⟩
      have hmem : w[k] ∈ w := List.getElem_mem hk
      rcases List.mem_append.mp hmem with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨a, ha, haeq⟩
        have haP : a ∈ P := Finset.mem_toList.mp (hlp_perm.mem_iff.mp ha)
        rcases Finset.mem_image.mp haP with ⟨z, hz, hz_abs⟩
        have hzpos : 0 < z := (Finset.mem_filter.mp hz).2
        have hx_eq : w[k] = z := by
          rw [← haeq, ← hz_abs, Int.natAbs_of_nonneg hzpos.le]
        exact hx_eq ▸ (Finset.mem_filter.mp hz).1
      · rcases List.mem_map.mp h2 with ⟨b, hb, hbeq⟩
        have hbQ : b ∈ Q := Finset.mem_toList.mp (hlq_perm.mem_iff.mp hb)
        rcases Finset.mem_image.mp hbQ with ⟨z, hz, hz_abs⟩
        have hzneg : z < 0 := (Finset.mem_filter.mp hz).2
        have hx_eq : w[k] = z := by
          rw [← hbeq, ← hz_abs, Int.ofNat_natAbs_of_nonpos hzneg.le, neg_neg]
        exact hx_eq ▸ (Finset.mem_filter.mp hz).1
    · intro hxS
      have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hxS)
      have hmem_w : x ∈ w := by
        rcases lt_trichotomy x 0 with hlt | rfl | hgt
        · apply List.mem_append_right
          apply List.mem_map.mpr
          refine ⟨x.natAbs, ?_, ?_⟩
          · apply hlq_perm.mem_iff.mpr
            rw [Finset.mem_toList]
            exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hxS, hlt⟩)
          · rw [Int.ofNat_natAbs_of_nonpos hlt.le, neg_neg]
        · exact absurd rfl hx0
        · apply List.mem_append_left
          apply List.mem_map.mpr
          refine ⟨x.natAbs, ?_, ?_⟩
          · apply hlp_perm.mem_iff.mpr
            rw [Finset.mem_toList]
            exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hxS, hgt⟩)
          · exact Int.natAbs_of_nonneg hgt.le
      obtain ⟨k, hk, hwk⟩ := List.mem_iff_getElem.mp hmem_w
      exact ⟨⟨k, hk⟩, hwk⟩
  have hwp_len : wp.length = lp.length := List.length_map _
  have hw_len : w.length = lp.length + lq.length := by
    simp [w, wp, wq]
  have hf_lt : ∀ {k : Fin w.length} (hk : k.val < lp.length), f k = (lp[k.val] : ℤ) := by
    intro k hk
    have hk_wp : k.val < wp.length := hwp_len ▸ hk
    simp [f, w, List.getElem_append_left hk_wp, wp]
  have hf_ge : ∀ {k : Fin w.length} (hk : lp.length ≤ k.val),
      f k = -(lq[k.val - lp.length]'(by omega) : ℤ) := by
    intro k hk
    have hk_wp : wp.length ≤ k.val := hwp_len ▸ hk
    simp [f, w, List.getElem_append_right hk_wp, wq, hwp_len]
  refine ⟨w.length, f, hf_inj, hf_rng, ?_⟩
  refine (isAddSubsetSequencing_iff_forall_subinterval_sum_ne_zero f).mpr fun i j hij _ ↦ ?_
  by_cases hj_lt : j.val < lp.length
  · have hpos_k : ∀ k ∈ Finset.Icc i j, 0 < f k := by
      intro k hk
      have hk_le : k.val ≤ j.val := (Finset.mem_Icc.mp hk).2
      rw [hf_lt (by omega)]
      exact_mod_cast hPpos lp[k.val]
        (Finset.mem_toList.mp (hlp_perm.mem_iff.mp (List.getElem_mem (by omega))))
    exact (Finset.sum_pos hpos_k ⟨i, Finset.mem_Icc.mpr ⟨le_rfl, hij⟩⟩).ne'
  by_cases hi_ge : lp.length ≤ i.val
  · have hneg_k : ∀ k ∈ Finset.Icc i j, f k < 0 := by
      intro k hk
      have hk_ge : i.val ≤ k.val := (Finset.mem_Icc.mp hk).1
      rw [hf_ge (by omega)]
      have hq_pos := hQpos lq[k.val - lp.length]
        (Finset.mem_toList.mp (hlq_perm.mem_iff.mp (List.getElem_mem (by omega))))
      omega
    exact (Finset.sum_neg hneg_k ⟨i, Finset.mem_Icc.mpr ⟨le_rfl, hij⟩⟩).ne
  have hi_lt : i.val < lp.length := by omega
  have hj_ge : lp.length ≤ j.val := by omega
  let I₁ := (Finset.Icc i j).filter (·.val < lp.length)
  let I₂ := (Finset.Icc i j).filter (fun k ↦ ¬ k.val < lp.length)
  have hsplit : ∑ k ∈ Finset.Icc i j, f k = (∑ k ∈ I₁, f k) + (∑ k ∈ I₂, f k) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc i j) (·.val < lp.length)]
  have hsum1 : ∑ k ∈ I₁, f k = ((lp.drop i.val).sum : ℤ) := by
    rw [list_sum_drop_eq_sum_filter, Nat.cast_sum]
    refine Finset.sum_bij' (fun k hk ↦ ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
      (fun m _ ↦ ⟨m.val, by omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [I₁, Finset.mem_filter, Finset.mem_Icc, Fin.le_def, Finset.mem_univ,
        true_and] at hk ⊢
      exact hk.1.1
    · intro m hm
      simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc,
        Fin.le_def] at hm ⊢
      exact ⟨⟨hm, by omega⟩, m.isLt⟩
    · intro k _; exact Fin.ext rfl
    · intro m _; exact Fin.ext rfl
    · intro k hk
      exact hf_lt (Finset.mem_filter.mp hk).2
  have hsum2 : ∑ k ∈ I₂, f k = -((lq.take (j.val - lp.length + 1)).sum : ℤ) := by
    rw [list_sum_take_eq_sum_filter, Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij'
      (fun k hk ↦ ⟨k.val - lp.length, by
        have hk1 := (Finset.mem_filter.mp hk).1
        have hk_le : k.val ≤ j.val := (Finset.mem_Icc.mp hk1).2
        omega⟩)
      (fun m _ ↦ ⟨lp.length + m.val, by omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [I₂, Finset.mem_filter, Finset.mem_Icc, Fin.le_def, Finset.mem_univ,
        true_and] at hk ⊢
      omega
    · intro m hm
      simp only [I₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc,
        Fin.le_def] at hm ⊢
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      have hk2 : ¬ k.val < lp.length := (Finset.mem_filter.mp hk).2
      exact Fin.ext (by dsimp only; omega)
    · intro m _
      exact Fin.ext (by dsimp only; omega)
    · intro k hk
      have hk2 : ¬ k.val < lp.length := (Finset.mem_filter.mp hk).2
      exact hf_ge (by omega)
  rw [hsplit, hsum1, hsum2]
  have hne := hdisj i.val hi_lt (j.val - lp.length) (by omega)
  intro hzero
  apply hne
  omega

private lemma isAddSubsetSequenceable_int_of_sum_ne_zero (S : Finset ℤ) (h0 : (0 : ℤ) ∉ S)
    (hsum : ∑ x ∈ S, x ≠ 0) : IsAddSubsetSequenceable (S : Set ℤ) := by
  rcases lt_or_gt_of_ne hsum with hneg | hpos
  · let e : ℤ ≃+ ℤ := AddEquiv.neg ℤ
    let S' : Finset ℤ := S.image (- ·)
    have himg : (e '' (S : Set ℤ)) = (S' : Set ℤ) := by
      ext x
      simp [e, S']
    have h0' : (0 : ℤ) ∉ S' := by
      intro h
      rcases Finset.mem_image.mp h with ⟨x, hx, hx0⟩
      exact h0 (by simp_all)
    have hsum' : (0 : ℤ) < ∑ y ∈ S', y := by
      have h : ∑ y ∈ S', y = ∑ x ∈ S, (-x) := Finset.sum_image (fun x _ y _ hxy ↦ by omega)
      rw [h, Finset.sum_neg_distrib]
      omega
    rw [← e.isAddSubsetSequenceable_image, himg]
    exact isAddSubsetSequenceable_int_of_pos_sum S' h0' hsum'
  · exact isAddSubsetSequenceable_int_of_pos_sum S h0 hpos

/-- Every finite subset `S ⊆ ℤ \ {0}` is additively subset-sequenceable. -/
theorem isAddSubsetSequenceable_int (S : Finset ℤ) (h0 : (0 : ℤ) ∉ S) :
    IsAddSubsetSequenceable (S : Set ℤ) := by
  by_cases hS : S = ∅
  · subst hS
    simp only [Finset.coe_empty]
    exact isAddSubsetSequenceable_empty
  have hSne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp hS
  by_cases hsum : ∑ x ∈ S, x = 0
  · obtain ⟨x₀, hx₀⟩ := hSne
    have hx₀_ne : x₀ ≠ 0 := fun h ↦ h0 (h ▸ hx₀)
    let S' := S.erase x₀
    have h0' : (0 : ℤ) ∉ S' := fun h ↦ h0 (Finset.mem_of_mem_erase h)
    have hS'sum : ∑ x ∈ S', x = -x₀ := by
      have hsum := Finset.add_sum_erase S id hx₀
      simp only [id_eq] at hsum
      change x₀ + ∑ x ∈ S', x = ∑ x ∈ S, x at hsum
      omega
    have hS'ne0 : ∑ x ∈ S', x ≠ 0 := by omega
    obtain ⟨n, a, ha⟩ := isAddSubsetSequenceable_int_of_sum_ne_zero S' h0' hS'ne0
    let b : Fin (n + 1) → ℤ := Fin.snoc a x₀
    have hb_inj : Function.Injective b := by
      intro i j hij
      revert hij
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · intro _; rfl
      · intro h
        exfalso
        have hmem : a j' ∈ S' := Finset.mem_coe.mp (ha.range_eq ▸ ⟨j', rfl⟩)
        have hxa : x₀ = a j' := by simpa [b] using h
        exact (Finset.mem_erase.mp hmem).1 hxa.symm
      · intro h
        exfalso
        have hmem : a i' ∈ S' := Finset.mem_coe.mp (ha.range_eq ▸ ⟨i', rfl⟩)
        have hax : a i' = x₀ := by simpa [b] using h
        exact (Finset.mem_erase.mp hmem).1 hax
      · intro h
        have heq : a i' = a j' := by simpa [b] using h
        rw [ha.injective heq]
    have hb_rng : Set.range b = (S : Set ℤ) := by
      rw [Fin.range_snoc, ha.range_eq]
      ext x
      simp [S', hx₀]
    have ha_sum_univ : ∑ k : Fin n, a k = ∑ x ∈ S', x := by
      let e : Fin n ≃ S' :=
        Equiv.ofBijective (fun k ↦ ⟨a k, Finset.mem_coe.mp (ha.range_eq ▸ ⟨k, rfl⟩)⟩)
          ⟨fun i j hij ↦ ha.injective (congrArg Subtype.val hij), fun ⟨x, hx⟩ ↦ by
            have hx' : x ∈ Set.range a := ha.range_eq ▸ hx
            obtain ⟨k, rfl⟩ := hx'
            exact ⟨k, rfl⟩⟩
      rw [← Finset.sum_coe_sort S']
      exact Fintype.sum_equiv e _ (fun s ↦ (s : ℤ)) (fun _ ↦ rfl)
    have hb_sum_univ : ∑ k : Fin (n + 1), b k = 0 := by
      rw [Fin.sum_univ_castSucc]
      have hcast : ∀ k : Fin n, b k.castSucc = a k := fun k ↦
        Fin.snoc_castSucc (α := fun _ ↦ ℤ) x₀ a k
      simp_rw [hcast]
      have hlast : b (Fin.last n) = x₀ := Fin.snoc_last (α := fun _ ↦ ℤ) x₀ a
      rw [hlast, ha_sum_univ, hS'sum]
      omega
    have ha_sub := (isAddSubsetSequencing_iff_forall_subinterval_sum_ne_zero a).mp
      ⟨ha.partialSum_injective, fun i hi ↦ ha.partialSum_ne_zero hi⟩
    refine ⟨n + 1, b, hb_inj, hb_rng, ?_⟩
    refine (isAddSubsetSequencing_iff_forall_subinterval_sum_ne_zero b).mpr
      fun i j hij hnot ↦ ?_
    by_cases hj_lt : j.val < n
    · let i' : Fin n := ⟨i.val, by omega⟩
      let j' : Fin n := ⟨j.val, hj_lt⟩
      have hsum_eq : ∑ k ∈ Finset.Icc i j, b k = ∑ k ∈ Finset.Icc i' j', a k := by
        refine Finset.sum_bij' (fun k hk ↦ ⟨k.val, by
            have := (Finset.mem_Icc.mp hk).2; omega⟩)
          (fun m _ ↦ m.castSucc) ?_ ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_Icc, Fin.le_def] at hk ⊢
          exact hk
        · intro m hm
          simp only [Finset.mem_Icc, Fin.le_def] at hm ⊢
          exact hm
        · intro k _; exact Fin.ext rfl
        · intro m _; exact Fin.ext rfl
        · intro k hk
          have hk_lt : k.val < n := by
            have := (Finset.mem_Icc.mp hk).2; omega
          change b (Fin.castSucc ⟨k.val, hk_lt⟩) = a ⟨k.val, hk_lt⟩
          exact Fin.snoc_castSucc (α := fun _ ↦ ℤ) x₀ a ⟨k.val, hk_lt⟩
      rw [hsum_eq]
      by_cases hfull : i'.val = 0 ∧ j'.val + 1 = n
      · have huniv : Finset.Icc i' j' = Finset.univ := by
          ext m
          simp only [Finset.mem_Icc, Fin.le_def, Finset.mem_univ, iff_true]
          omega
        rw [huniv, ha_sum_univ]
        exact hS'ne0
      · exact ha_sub i' j' hij hfull
    · have hj_eq_n : j.val = n := by
        have := j.isLt
        omega
      have hj_last : j = Fin.last n := Fin.ext hj_eq_n
      have hi_pos : 0 < i.val := by
        by_contra h0i
        exact hnot ⟨by omega, by omega⟩
      by_cases hi_last : i.val = n
      · have hil : i = Fin.last n := Fin.ext hi_last
        subst hil hj_last
        simp [b, Fin.snoc_last, hx₀_ne]
      · have hi_lt : i.val < n := by omega
        let z₀ : Fin n := ⟨0, by omega⟩
        let z₀' : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
        let p : Fin n := ⟨i.val - 1, by omega⟩
        let p' : Fin (n + 1) := ⟨i.val - 1, by omega⟩
        have huniv_split : Finset.Icc z₀' p' ∪ Finset.Icc i j = Finset.univ := by
          ext m
          simp only [Finset.mem_union, Finset.mem_Icc, Fin.le_def, Fin.val_last,
            Finset.mem_univ, iff_true, z₀', p', hj_last]
          omega
        have hdisj_split : Disjoint (Finset.Icc z₀' p') (Finset.Icc i j) := by
          rw [Finset.disjoint_left]
          intro m hm1 hm2
          simp only [Finset.mem_Icc, Fin.le_def, p'] at hm1 hm2
          omega
        have hsum_add : ∑ k ∈ Finset.Icc z₀' p', b k + ∑ k ∈ Finset.Icc i j, b k = 0 := by
          rw [← Finset.sum_union hdisj_split, huniv_split, hb_sum_univ]
        have hpref_eq : ∑ k ∈ Finset.Icc z₀' p', b k =
            ∑ k ∈ Finset.Icc z₀ p, a k := by
          refine Finset.sum_bij' (fun k hk ↦ ⟨k.val, by
              have := (Finset.mem_Icc.mp hk).2; simp only [Fin.le_def, p'] at this; omega⟩)
            (fun m _ ↦ m.castSucc) ?_ ?_ ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_Icc, Fin.le_def, z₀, z₀'] at hk ⊢
            exact hk
          · intro m hm
            simp only [Finset.mem_Icc, Fin.le_def, z₀, z₀'] at hm ⊢
            exact hm
          · intro k _; exact Fin.ext rfl
          · intro m _; exact Fin.ext rfl
          · intro k hk
            have hk_lt : k.val < n := by
              have := (Finset.mem_Icc.mp hk).2; simp only [Fin.le_def, p'] at this; omega
            change b (Fin.castSucc ⟨k.val, hk_lt⟩) = a ⟨k.val, hk_lt⟩
            exact Fin.snoc_castSucc (α := fun _ ↦ ℤ) x₀ a ⟨k.val, hk_lt⟩
        have hp_ne : ∑ k ∈ Finset.Icc z₀ p, a k ≠ 0 := by
          refine ha_sub z₀ p (by simp [Fin.le_def, z₀]) ?_
          simp [z₀, p]
          omega
        intro hzero
        rw [hzero, add_zero, hpref_eq] at hsum_add
        exact hp_ne hsum_add
  · exact isAddSubsetSequenceable_int_of_sum_ne_zero S h0 hsum

end IntSequencing

end Finset

namespace AddCommGroup

/-- Graham's subset sequenceability conjecture holds unconditionally for `ℤ`. -/
theorem grahamSubsetConjectureFor_int : GrahamSubsetConjectureFor ℤ :=
  fun A h0 ↦ Finset.isAddSubsetSequenceable_int A h0

/-- Graham's subset sequenceability conjecture holds unconditionally for `ℤ × PUnit.{u + 1}`. -/
theorem grahamSubsetConjectureFor_int_prod_punit :
    GrahamSubsetConjectureFor (ℤ × PUnit.{u + 1}) := by
  intro A h0
  let e : ℤ × PUnit.{u + 1} ≃+ ℤ :=
    { toFun := fun p ↦ p.1
      invFun := fun z ↦ (z, PUnit.unit)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let S : Finset ℤ := A.image e
  have himg : (e '' (A : Set (ℤ × PUnit.{u + 1}))) = (S : Set ℤ) := by
    ext z
    simp [S]
  have hS0 : (0 : ℤ) ∉ S := by
    intro h
    rcases Finset.mem_image.mp h with ⟨⟨z, u⟩, hzu, hz0⟩
    have hz : z = 0 := hz0
    subst hz
    exact h0 hzu
  rw [← e.isAddSubsetSequenceable_image, himg]
  exact Finset.isAddSubsetSequenceable_int S hS0

-- Concrete mixed-sign example in `ℤ × ZMod 2` (containing an element with zero first coordinate
-- as well as both positive and negative first coordinates) that is additively subset-sequenceable.
example :
    IsAddSubsetSequenceable
      ({((0 : ℤ), (1 : ZMod 2)), ((1 : ℤ), (0 : ZMod 2)), ((-1 : ℤ), (1 : ZMod 2))} :
        Set (ℤ × ZMod 2)) := by
  let a : Fin 3 → ℤ × ZMod 2 :=
    ![((1 : ℤ), (0 : ZMod 2)), ((0 : ℤ), (1 : ZMod 2)), ((-1 : ℤ), (1 : ZMod 2))]
  refine ⟨3, a, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [a]
  · ext ⟨x, y⟩
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i <;> simp_all [a]
    · rintro (h | h | h)
      · exact ⟨1, by simp [a, h]⟩
      · exact ⟨0, by simp [a, h]⟩
      · exact ⟨2, by simp [a, h]⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | (exfalso; revert hij; decide)
  · intro i hi
    fin_cases i
    · decide
    · decide
    · exact absurd hi (by decide)

/-- Zero-exclusion sharpness witness in `ℤ × ZMod 2`: `{(0, 0), (1, 1)}` is not additively
subset-sequenceable. -/
theorem not_isAddSubsetSequenceable_int_prod_zmod_two_zero :
    ¬ IsAddSubsetSequenceable
      ({((0 : ℤ), (0 : ZMod 2)), ((1 : ℤ), (1 : ZMod 2))} : Set (ℤ × ZMod 2)) :=
  not_isAddSubsetSequenceable_pair_zero (by decide)

end AddCommGroup
