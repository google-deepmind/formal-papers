module

public import PaperLib.Topology.BorsukUlam.KuhnParity

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.List.Rotate

/-!
# Even Words, Fair Factor Splittings, and the Goldberg–West Necklace Theorem

This module develops even words (`List.IsEvenWord`), fair two-family factor splittings
(`List.IsFairSplitting`), the Alon–West piecewise-affine letter-count profile and antipodal sphere
balance map (`List.cumLetterCount`, `List.cutPos`, `List.signedInc`), algebraic integrality
rounding of alternating cut sequences, and the unconditional Goldberg–West necklace splitting
theorem (`List.IsEvenWord.exists_alternating_isFairSplitting_eq`,
`List.IsEvenWord.exists_isFairSplitting_le`), together with binary/ternary specializations and
sharpness on the paired `k`-letter word (`List.pairedWord`).

## Main declarations

* `List.IsEvenWord`, `List.isEvenWord_iff_forall_mem_toFinset`, `List.instDecidableIsEvenWord`,
  `List.IsEvenWord.append`, `List.IsEvenWord.of_perm`, `List.IsEvenWord.reverse`,
  `List.IsEvenWord.rotate`, `List.IsEvenWord.even_length`, `List.IsEvenWord.map`:
  even words, decidability without `[Fintype α]`, and closure properties.
* `List.IsFairSplitting`, `List.IsFairSplitting.two_mul_sum_count_true`,
  `List.isEvenWord_iff_exists_isFairSplitting`: fair factor splittings and equivalence.
* `List.cumLetterCount`, `List.continuous_cumLetterCount`, `List.abs_cumLetterCount_sub_le`,
  `List.cumLetterCount_natCast`, `List.cumLetterCount_eq_on_unit_interval`, `List.cutPos`,
  `List.signedInc`, `List.continuous_signedInc`, `List.signedInc_smul`,
  `List.exists_sum_signedInc_eq_zero`: piecewise-affine profile and Borsuk–Ulam zero.
* `List.IsEvenWord.exists_real_alternating_cuts`, `List.exists_nat_cuts_of_real_cuts`,
  `List.IsEvenWord.exists_nat_alternating_cuts_eq`: cut compression and integrality rounding.
* `List.IsEvenWord.exists_alternating_isFairSplitting_eq`,
  `List.IsEvenWord.exists_isFairSplitting_le`, `List.IsEvenWord.exists_three_factor_splitting`,
  `List.IsEvenWord.exists_four_factor_splitting`: Goldberg–West's theorem and specializations.
* `List.pairedWord`, `List.le_length_of_isFairSplitting_pairedWord`,
  `List.not_exists_isFairSplitting_pairedWord_lt`: sharpness of the `k + 1` bound.

## References

* Jarosław Grytczuk, Bartłomiej Pawlik, Mariusz Pleszczyński, *Variations on shuffle squares*,
  arXiv:2308.13882 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace List

/-! ### Even words and fair two-family factor splittings -/

section EvenWordsAndFairSplittings

variable {α : Type*} [DecidableEq α]

/-- A word `w : List α` is an **even word** if every letter `a : α` has even count in `w`. -/
def IsEvenWord (w : List α) : Prop := ∀ a : α, Even (w.count a)

/-- Defining equation for `List.IsEvenWord`. -/
theorem isEvenWord_def (w : List α) : w.IsEvenWord = ∀ a : α, Even (w.count a) := rfl

/-- Unfolding characterization of `List.IsEvenWord`. -/
theorem isEvenWord_iff {w : List α} : w.IsEvenWord ↔ ∀ a : α, Even (w.count a) := Iff.rfl

/-- `w` is even iff every letter in `w.toFinset` has even multiplicity in `w`. -/
theorem isEvenWord_iff_forall_mem_toFinset {w : List α} :
    w.IsEvenWord ↔ ∀ a ∈ w.toFinset, Even (w.count a) := by
  refine ⟨fun hw a _ ↦ hw a, fun h a ↦ ?_⟩
  by_cases ha : a ∈ w.toFinset; · exact h a ha
  · rw [List.count_eq_zero_of_not_mem (List.mem_toFinset.not.mp ha)]; exact Even.zero

/-- Decidability of `List.IsEvenWord` over any alphabet with `[DecidableEq α]`. -/
instance instDecidableIsEvenWord (w : List α) : Decidable w.IsEvenWord :=
  decidable_of_iff (∀ a ∈ w.toFinset, Even (w.count a)) isEvenWord_iff_forall_mem_toFinset.symm

/-- The empty word is an even word. -/
@[simp] theorem isEvenWord_nil : ([] : List α).IsEvenWord := fun _ ↦ Even.zero

/-- Concatenating two even words produces an even word. -/
theorem IsEvenWord.append {u v : List α} (hu : u.IsEvenWord) (hv : v.IsEvenWord) :
    (u ++ v).IsEvenWord := fun a ↦ by rw [List.count_append]; exact (hu a).add (hv a)

/-- Concatenating any word `w` with itself produces an even word `w ++ w`. -/
theorem isEvenWord_self_append (w : List α) : (w ++ w).IsEvenWord :=
  fun a ↦ by rw [List.count_append]; exact ⟨w.count a, rfl⟩

/-- Evenness of words is invariant under coordinate permutations (`List.Perm`). -/
theorem IsEvenWord.of_perm {u v : List α} (h : u.Perm v) (hu : u.IsEvenWord) :
    v.IsEvenWord := fun a ↦ h.count_eq a ▸ hu a

/-- Reversing an even word produces an even word. -/
theorem IsEvenWord.reverse {w : List α} (hw : w.IsEvenWord) : w.reverse.IsEvenWord :=
  hw.of_perm w.reverse_perm.symm

/-- `w.reverse` is an even word iff `w` is an even word. -/
@[simp] theorem isEvenWord_reverse_iff {w : List α} : w.reverse.IsEvenWord ↔ w.IsEvenWord :=
  ⟨fun h ↦ by simpa using h.reverse, IsEvenWord.reverse⟩

/-- Cyclically rotating an even word by `n` positions produces an even word. -/
theorem IsEvenWord.rotate {w : List α} (hw : w.IsEvenWord) (n : ℕ) : (w.rotate n).IsEvenWord :=
  hw.of_perm (List.rotate_perm w n).symm

/-- `w.rotate n` is an even word iff `w` is an even word. -/
@[simp] theorem isEvenWord_rotate_iff {w : List α} {n : ℕ} :
    (w.rotate n).IsEvenWord ↔ w.IsEvenWord :=
  ⟨fun h ↦ h.of_perm (List.rotate_perm w n), fun h ↦ h.rotate n⟩

private lemma count_cons_eq_add_ite (x a : α) (xs : List α) :
    (x :: xs).count a = xs.count a + if a = x then 1 else 0 := by
  by_cases h : x = a <;> simp [h, Ne.symm]

private lemma sum_count_eq_length (w : List α) {S : Finset α} (hS : ∀ x ∈ w, x ∈ S) :
    (∑ a ∈ S, w.count a) = w.length := by
  induction w with | nil => simp | cons x xs ih =>
    rw [Finset.sum_congr rfl (fun a _ ↦ count_cons_eq_add_ite x a xs), Finset.sum_add_distrib,
      ih (fun y hy ↦ hS y (List.mem_cons_of_mem x hy)), Finset.sum_ite_eq' S x]
    simp [hS x List.mem_cons_self]

/-- Every even word has even total length. -/
theorem IsEvenWord.even_length {w : List α} (hw : w.IsEvenWord) : Even w.length := by
  rw [← sum_count_eq_length w (fun x hx ↦ List.mem_toFinset.mpr hx)]
  exact Finset.even_sum _ (fun a _ ↦ hw a)

private lemma count_map_eq_sum_filter {β : Type*} [DecidableEq β]
    (w : List α) (f : α → β) (b : β) {S : Finset α} (hS : ∀ x ∈ w, x ∈ S) :
    (w.map f).count b = ∑ a ∈ S with f a = b, w.count a := by
  induction w with | nil => simp | cons x xs ih =>
    have hxS : x ∈ S := hS x List.mem_cons_self
    rw [Finset.sum_congr rfl (fun a _ ↦ count_cons_eq_add_ite x a xs), Finset.sum_add_distrib,
      ← ih (fun y hy ↦ hS y (List.mem_cons_of_mem x hy)), Finset.sum_ite_eq',
      List.map_cons, List.count_cons]
    by_cases hfx : f x = b <;> simp [Finset.mem_filter, hfx, hxS]

/-- Mapping an even word letterwise along `f : α → β` produces an even word. -/
theorem IsEvenWord.map {β : Type*} [DecidableEq β] {w : List α}
    (hw : w.IsEvenWord) (f : α → β) : (w.map f).IsEvenWord := fun b ↦ by
  rw [count_map_eq_sum_filter w f b (fun x hx ↦ List.mem_toFinset.mpr hx)]
  exact Finset.even_sum _ (fun a _ ↦ hw a)

/-- `w.IsFairSplitting factors part` states that `factors.flatten = w` and both Boolean parts
`{i | part i = true}` and `{i | part i = false}` contain equal counts of every letter `a : α`. -/
def IsFairSplitting (w : List α) (factors : List (List α))
    (part : Fin factors.length → Bool) : Prop :=
  factors.flatten = w ∧ ∀ a : α, (∑ i : Fin factors.length with part i = true,
    (factors.get i).count a) = ∑ i : Fin factors.length with part i = false, (factors.get i).count a

/-- Defining equation for `List.IsFairSplitting`. -/
theorem isFairSplitting_def (w : List α) (factors : List (List α))
    (part : Fin factors.length → Bool) : w.IsFairSplitting factors part = (factors.flatten = w ∧
      ∀ a : α, (∑ i : Fin factors.length with part i = true, (factors.get i).count a) =
        ∑ i : Fin factors.length with part i = false, (factors.get i).count a) := rfl

/-- Unfolding characterization of `List.IsFairSplitting`. -/
theorem isFairSplitting_iff {w : List α} {factors : List (List α)}
    {part : Fin factors.length → Bool} : w.IsFairSplitting factors part ↔ factors.flatten = w ∧
      ∀ a : α, (∑ i : Fin factors.length with part i = true, (factors.get i).count a) =
        ∑ i : Fin factors.length with part i = false, (factors.get i).count a := Iff.rfl

/-- In any fair splitting `(factors, part)` of `w`, `factors.flatten = w`. -/
theorem IsFairSplitting.flatten_eq {w : List α} {factors : List (List α)}
    {part : Fin factors.length → Bool} (h : w.IsFairSplitting factors part) :
    factors.flatten = w := h.1

/-- Both Boolean parts of any fair splitting contain equal counts of each letter `a : α`. -/
theorem IsFairSplitting.count_true_eq_count_false {w : List α} {factors : List (List α)}
    {part : Fin factors.length → Bool} (h : w.IsFairSplitting factors part) (a : α) :
    (∑ i : Fin factors.length with part i = true, (factors.get i).count a) =
      (∑ i : Fin factors.length with part i = false, (factors.get i).count a) := h.2 a

private lemma count_flatten_eq_sum_get (factors : List (List α)) (a : α) :
    factors.flatten.count a = ∑ i : Fin factors.length, (factors.get i).count a := by
  induction factors with | nil => simp | cons u us ih =>
    rw [List.flatten_cons, List.count_append, ih]
    change u.count a + ∑ i : Fin us.length, (us.get i).count a =
      ∑ i : Fin (us.length + 1), ((u :: us).get i).count a
    rw [Fin.sum_univ_succ]; rfl

/-- Twice the `true`-family letter count of any fair splitting equals `w.count a`. -/
theorem IsFairSplitting.two_mul_sum_count_true {w : List α} {factors : List (List α)}
    {part : Fin factors.length → Bool} (h : w.IsFairSplitting factors part) (a : α) :
    2 * (∑ i : Fin factors.length with part i = true, (factors.get i).count a) = w.count a := by
  have htot : w.count a = ∑ i : Fin factors.length, (factors.get i).count a :=
    h.flatten_eq ▸ count_flatten_eq_sum_get factors a
  have hpart : (∑ i : Fin factors.length, (factors.get i).count a) =
      (∑ i : Fin factors.length with part i = true, (factors.get i).count a) +
      (∑ i : Fin factors.length with part i = false, (factors.get i).count a) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ part i = true)]; simp
  rw [htot, hpart, ← h.count_true_eq_count_false a, two_mul]

/-- Any word admitting a fair splitting is an even word. -/
theorem IsFairSplitting.isEvenWord {w : List α} {factors : List (List α)}
    {part : Fin factors.length → Bool} (h : w.IsFairSplitting factors part) :
    w.IsEvenWord := fun a ↦ h.two_mul_sum_count_true a ▸ even_two_mul _

omit [DecidableEq α] in
private def singletonFactors (w : List α) : List (List α) := w.map (fun x ↦ [x])

private def suffixParityPart (w : List α) (i : Fin (singletonFactors w).length) : Bool :=
  have _hi : i.val < w.length := by simpa [singletonFactors] using i.isLt
  decide (Even ((w.drop (i.val + 1)).count w[i.val]))

private lemma sum_singletonFactors_count (w : List α) (a : α) :
    ((∑ i : Fin (singletonFactors w).length with suffixParityPart w i = true,
        ((singletonFactors w).get i).count a) = (w.count a + 1) / 2) ∧
    ((∑ i : Fin (singletonFactors w).length with suffixParityPart w i = false,
        ((singletonFactors w).get i).count a) = w.count a / 2) := by
  induction w with | nil => simp [singletonFactors] | cons b u ih =>
    let i0 : Fin (singletonFactors (b :: u)).length := ⟨0, by simp [singletonFactors]⟩
    have hsum_bool : ∀ v : Bool,
        (∑ i : Fin (singletonFactors (b :: u)).length with suffixParityPart (b :: u) i = v,
          ((singletonFactors (b :: u)).get i).count a) =
        (if suffixParityPart (b :: u) i0 = v then ([b] : List α).count a else 0) +
        (∑ j : Fin (singletonFactors u).length with suffixParityPart u j = v,
          ((singletonFactors u).get j).count a) := fun v ↦ by
      rw [Finset.sum_filter]; change (∑ i : Fin ((singletonFactors u).length + 1), _) = _
      rw [Fin.sum_univ_succ]; congr 1; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show suffixParityPart (b :: u) j.succ = suffixParityPart u j by simp [suffixParityPart]]
      rfl
    rw [hsum_bool true, hsum_bool false, ih.1, ih.2,
      show suffixParityPart (b :: u) i0 = decide (Even (u.count b)) by simp [suffixParityPart, i0]]
    by_cases hba : b = a
    · subst hba; rw [List.count_singleton_self, show (b :: u).count b = u.count b + 1 by simp]
      by_cases hev : Even (u.count b)
      · obtain ⟨q, hq⟩ := hev; rw [decide_eq_true ⟨q, hq⟩, hq]; simp; omega
      · obtain ⟨q, hq⟩ := Nat.not_even_iff_odd.mp hev; rw [decide_eq_false hev, hq]; simp; omega
    · rw [List.count_cons_of_ne hba, List.count_nil, List.count_cons_of_ne hba]
      simp only [ite_self, zero_add, and_self]

/-- `w` is an even word iff it admits at least one fair splitting. -/
theorem isEvenWord_iff_exists_isFairSplitting {w : List α} :
    w.IsEvenWord ↔ ∃ (factors : List (List α)) (part : Fin factors.length → Bool),
      w.IsFairSplitting factors part := by
  refine ⟨fun hw ↦ ⟨singletonFactors w, suffixParityPart w, ?_, fun a ↦ ?_⟩,
    fun ⟨_, _, h⟩ ↦ h.isEvenWord⟩
  · clear hw; induction w with | nil => rfl | cons b u ih => simpa [singletonFactors] using ih
  · obtain ⟨ht, hf⟩ := sum_singletonFactors_count w a; obtain ⟨q, hq⟩ := hw a
    rw [ht, hf, hq]; omega

end EvenWordsAndFairSplittings

/-! ### Piecewise-affine cumulative letter counts and Borsuk–Ulam zero -/

section AlonWestContinuousZero

private lemma continuous_sum_fin {X : Type*} [TopologicalSpace X] :
    ∀ {n : ℕ} {f : Fin n → X → ℝ}, (∀ i, Continuous (f i)) →
      Continuous (fun x ↦ ∑ i : Fin n, f i x)
  | 0, _, _ => by simpa using continuous_const
  | _ + 1, f, hf => by
    simp only [Fin.sum_univ_castSucc]; exact (continuous_sum_fin fun i ↦ hf i.castSucc).add (hf _)

/-- `w.cumLetterCount a t` is the piecewise-affine cumulative occurrence profile of `a` in `w`. -/
noncomputable def cumLetterCount {α : Type*} [DecidableEq α] (w : List α) (a : α) (t : ℝ) : ℝ :=
  ∑ i : Fin w.length, if w.get i = a then max 0 (min 1 (t - (i : ℝ))) else 0

/-- Defining equation for `List.cumLetterCount`. -/
theorem cumLetterCount_def {α : Type*} [DecidableEq α] (w : List α) (a : α) (t : ℝ) :
    w.cumLetterCount a t =
      ∑ i : Fin w.length, if w.get i = a then max 0 (min 1 (t - (i : ℝ))) else 0 := rfl

/-- `w.cumLetterCount a` is continuous on `ℝ`. -/
theorem continuous_cumLetterCount {α : Type*} [DecidableEq α] (w : List α) (a : α) :
    Continuous (w.cumLetterCount a) := by
  refine continuous_sum_fin fun i ↦ ?_; split_ifs
  · exact continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))
  · exact continuous_const

/-- `w.cumLetterCount a` is monotone nondecreasing on `ℝ`. -/
theorem monotone_cumLetterCount {α : Type*} [DecidableEq α] (w : List α) (a : α) :
    Monotone (w.cumLetterCount a) := fun _ _ htu ↦
  Finset.sum_le_sum fun _ _ ↦ by
    split_ifs
    · exact max_le_max_left 0 (min_le_min_left 1 (sub_le_sub_right htu _))
    · exact le_rfl

private lemma sum_clamp_unit_eq {L : ℕ} (t : ℝ) :
    (∑ i : Fin L, max (0 : ℝ) (min 1 (t - (i : ℝ)))) = max 0 (min (L : ℝ) t) := by
  induction L with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_add, Nat.cast_one]
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    rcases le_total t 0 with ht0 | ht0
    · rw [min_eq_right (ht0.trans hm), min_eq_right (by linarith), min_eq_right (by linarith),
        max_eq_left ht0, max_eq_left (by linarith), add_zero]
    · rcases le_total t (m : ℝ) with htm | htm
      · rw [min_eq_right htm, min_eq_right (by linarith), min_eq_right (by linarith),
          max_eq_right ht0, max_eq_left (by linarith), add_zero]
      · rcases le_total t ((m : ℝ) + 1) with htm1 | htm1
        · rw [min_eq_left htm, min_eq_right htm1, min_eq_right (by linarith),
            max_eq_right hm, max_eq_right (by linarith), max_eq_right ht0]; ring
        · rw [min_eq_left htm, min_eq_left htm1, min_eq_left (by linarith),
            max_eq_right hm, max_eq_right zero_le_one, max_eq_right (by linarith)]

/-- `w.cumLetterCount a` is `1`-Lipschitz on `ℝ`. -/
theorem abs_cumLetterCount_sub_le {α : Type*} [DecidableEq α] (w : List α) (a : α) (u t : ℝ) :
    |w.cumLetterCount a u - w.cumLetterCount a t| ≤ |u - t| := by
  suffices hmono_lip : ∀ x y : ℝ, x ≤ y → w.cumLetterCount a y - w.cumLetterCount a x ≤ y - x by
    rcases le_total t u with htu | hut
    · rw [abs_of_nonneg (sub_nonneg.mpr (monotone_cumLetterCount w a htu)),
        abs_of_nonneg (sub_nonneg.mpr htu)]; exact hmono_lip t u htu
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (monotone_cumLetterCount w a hut)),
        abs_sub_comm u t, abs_of_nonneg (sub_nonneg.mpr hut)]; exact hmono_lip u t hut
  intro x y hxy
  have hstep : w.cumLetterCount a y - w.cumLetterCount a x ≤
      (∑ i : Fin w.length, max (0 : ℝ) (min 1 (y - (i : ℝ)))) -
      (∑ i : Fin w.length, max (0 : ℝ) (min 1 (x - (i : ℝ)))) := by
    rw [cumLetterCount_def, cumLetterCount_def, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_; split_ifs
    · exact le_rfl
    · rw [sub_zero]
      exact sub_nonneg.mpr (max_le_max_left 0 (min_le_min_left 1 (sub_le_sub_right hxy _)))
  rw [sum_clamp_unit_eq, sum_clamp_unit_eq] at hstep; refine hstep.trans ?_
  set L : ℝ := (w.length : ℝ)
  rcases le_total 0 (min L y) with hy0 | hy0 <;> rcases le_total 0 (min L x) with hx0 | hx0
  · rw [max_eq_right hy0, max_eq_right hx0]
    rcases le_total L y with hLy | hLy <;> rcases le_total L x with hLx | hLx <;>
      simp only [min_eq_left, min_eq_right, hLy, hLx] <;> linarith
  · rw [max_eq_right hy0, max_eq_left hx0, sub_zero]
    rcases min_cases L x with ⟨_, _⟩ | ⟨_, _⟩
    · have := min_le_left L y; linarith
    · have := min_le_right L y; linarith
  · rw [max_eq_left hy0, le_antisymm ((min_le_min_left L hxy).trans hy0) hx0, max_self]; linarith
  · rw [max_eq_left hy0, max_eq_left hx0]; linarith

/-- For `t ≤ 0`, `w.cumLetterCount a t = 0`. -/
theorem cumLetterCount_of_nonpos {α : Type*} [DecidableEq α] (w : List α) (a : α) {t : ℝ}
    (ht : t ≤ 0) : w.cumLetterCount a t = 0 := by
  rw [cumLetterCount_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg i.val
  rw [max_eq_left ((min_le_right _ _).trans (by linarith)), ite_self]

/-- Evaluating `w.cumLetterCount a` at `0` gives `0`. -/
@[simp]
theorem cumLetterCount_zero {α : Type*} [DecidableEq α] (w : List α) (a : α) :
    w.cumLetterCount a 0 = 0 := cumLetterCount_of_nonpos w a le_rfl

/-- On `[]`, `cumLetterCount` vanishes identically. -/
@[simp]
theorem cumLetterCount_nil {α : Type*} [DecidableEq α] (a : α) (t : ℝ) :
    ([] : List α).cumLetterCount a t = 0 := by simp [cumLetterCount]

/-- When `a ∉ w`, `w.cumLetterCount a` vanishes identically on `ℝ`. -/
theorem cumLetterCount_eq_zero_of_not_mem {α : Type*} [DecidableEq α] {w : List α} {a : α}
    (ha : a ∉ w) (t : ℝ) : w.cumLetterCount a t = 0 := by
  rw [cumLetterCount_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (ha (h ▸ List.get_mem w i))

private lemma count_take_eq_sum_lt {α : Type*} [DecidableEq α] (w : List α) (a : α) :
    ∀ {m : ℕ}, m ≤ w.length → ((w.take m).count a : ℝ) =
      ∑ i : Fin w.length with i.val < m, if w.get i = a then (1 : ℝ) else 0
  | 0, _ => by simp
  | m + 1, hm => by
    have hm_lt : m < w.length := hm
    have htake : w.take (m + 1) = w.take m ++ [w[m]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hm_lt, Option.toList_some]
    have hfilt : (Finset.univ.filter (fun i : Fin w.length ↦ i.val < m + 1)) =
        insert ⟨m, hm_lt⟩ (Finset.univ.filter (fun i : Fin w.length ↦ i.val < m)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [htake, List.count_append, Nat.cast_add, count_take_eq_sum_lt w a hm_lt.le, hfilt,
      Finset.sum_insert (by simp), add_comm]
    congr 1; by_cases h : w[m] = a <;> simp [h, List.count_eq_zero_of_not_mem]

/-- At `m ≤ w.length`, `w.cumLetterCount a (m : ℝ) = ((w.take m).count a : ℝ)`. -/
theorem cumLetterCount_natCast {α : Type*} [DecidableEq α] (w : List α) (a : α) {m : ℕ}
    (hm : m ≤ w.length) : w.cumLetterCount a (m : ℝ) = ((w.take m).count a : ℝ) := by
  rw [cumLetterCount_def, count_take_eq_sum_lt w a hm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hlt : i.val < m
  · have : (i.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    simp [hlt, min_eq_left (by linarith : (1 : ℝ) ≤ (m : ℝ) - (i.val : ℝ))]
  · have : (m : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast Nat.le_of_not_lt hlt
    simp [hlt, max_eq_left ((min_le_right _ _).trans (by linarith : (m : ℝ) - (i.val : ℝ) ≤ 0))]

/-- For `(w.length : ℝ) ≤ t`, `w.cumLetterCount a t = (w.count a : ℝ)`. -/
theorem cumLetterCount_of_length_le {α : Type*} [DecidableEq α] (w : List α) (a : α) {t : ℝ}
    (ht : (w.length : ℝ) ≤ t) : w.cumLetterCount a t = (w.count a : ℝ) := by
  have hlen : (w.count a : ℝ) = w.cumLetterCount a (w.length : ℝ) := by
    rw [cumLetterCount_natCast w a le_rfl, List.take_length]
  refine le_antisymm ?_ (hlen ▸ monotone_cumLetterCount w a ht)
  rw [hlen, cumLetterCount_def, cumLetterCount_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_; split_ifs
  · have : (i.val : ℝ) + 1 ≤ (w.length : ℝ) := by exact_mod_cast i.isLt
    rw [min_eq_left (by linarith : (1 : ℝ) ≤ (w.length : ℝ) - (i.val : ℝ)),
      max_eq_right zero_le_one]; exact max_le zero_le_one (min_le_left 1 _)
  · exact le_rfl

/-- On `[m, m + 1]` (`m : Fin w.length`), `w.cumLetterCount a t` is affine. -/
theorem cumLetterCount_eq_on_unit_interval {α : Type*} [DecidableEq α] (w : List α) (a : α)
    (m : Fin w.length) {t : ℝ} (ht₀ : (m.val : ℝ) ≤ t) (ht₁ : t ≤ (m.val : ℝ) + 1) :
    w.cumLetterCount a t =
      ((w.take m.val).count a : ℝ) + if w.get m = a then t - (m.val : ℝ) else 0 := by
  rw [← cumLetterCount_natCast w a m.isLt.le, cumLetterCount_def, cumLetterCount_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
  have hm_term : (if w.get m = a then max 0 (min 1 (t - (m.val : ℝ))) else 0) =
      (if w.get m = a then max 0 (min 1 ((m.val : ℝ) - (m.val : ℝ))) else 0) +
      (if w.get m = a then t - (m.val : ℝ) else 0) := by
    split_ifs <;> simp [min_eq_right (by linarith : t - (m.val : ℝ) ≤ 1),
      max_eq_right (by linarith : 0 ≤ t - (m.val : ℝ))]
  have hrest : (∑ i ∈ Finset.univ.erase m,
      if w.get i = a then max 0 (min 1 (t - (i.val : ℝ))) else 0) =
      ∑ i ∈ Finset.univ.erase m,
        if w.get i = a then max 0 (min 1 ((m.val : ℝ) - (i.val : ℝ))) else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hi)) with hlt | hgt
    · have : (i.val : ℝ) + 1 ≤ (m.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      simp [min_eq_left (by linarith : (1 : ℝ) ≤ (m.val : ℝ) - (i.val : ℝ)),
        min_eq_left (by linarith : (1 : ℝ) ≤ t - (i.val : ℝ))]
    · have : (m.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      simp [max_eq_left ((min_le_right _ _).trans (by linarith : t - (i.val : ℝ) ≤ 0)),
        max_eq_left ((min_le_right _ _).trans (by linarith : (m.val : ℝ) - (i.val : ℝ) ≤ 0))]
  linarith

/-- `w.cutPos x j` is `(w.length : ℝ) * ∑ r with r.1 < j, (x.1 r) ^ 2`. -/
noncomputable def cutPos {α : Type*} (w : List α) {k : ℕ} (x : AntipodalSphere (k + 1))
    (j : ℕ) : ℝ := (w.length : ℝ) * ∑ r : Fin (k + 1) with r.val < j, (x.val r) ^ 2

/-- Defining equation for `List.cutPos`. -/
theorem cutPos_def {α : Type*} (w : List α) {k : ℕ} (x : AntipodalSphere (k + 1)) (j : ℕ) :
    w.cutPos x j = (w.length : ℝ) * ∑ r : Fin (k + 1) with r.val < j, (x.val r) ^ 2 := rfl

/-- At `j = 0`, `w.cutPos x 0 = 0`. -/
@[simp]
theorem cutPos_zero {α : Type*} (w : List α) {k : ℕ} (x : AntipodalSphere (k + 1)) :
    w.cutPos x 0 = 0 := by simp [cutPos]

/-- Stepping from `j` to `j + 1` increases `w.cutPos x` by `(w.length : ℝ) * (x.1 j) ^ 2`. -/
theorem cutPos_succ {α : Type*} (w : List α) {k : ℕ} (x : AntipodalSphere (k + 1))
    (j : Fin (k + 1)) : w.cutPos x (j.val + 1) =
        w.cutPos x j.val + (w.length : ℝ) * (x.val j) ^ 2 := by
  have hfilt : (Finset.univ.filter (fun r : Fin (k + 1) ↦ r.val < j.val + 1)) =
      insert j (Finset.univ.filter (fun r : Fin (k + 1) ↦ r.val < j.val)) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  rw [cutPos_def, cutPos_def, hfilt, Finset.sum_insert (by simp)]; ring

/-- At `j = k + 1`, `w.cutPos x (k + 1) = (w.length : ℝ)`. -/
theorem cutPos_last {α : Type*} (w : List α) {k : ℕ} (x : AntipodalSphere (k + 1)) :
    w.cutPos x (k + 1) = (w.length : ℝ) := by
  rw [cutPos_def, Finset.filter_true_of_mem
      (fun r _ ↦ r.isLt), AntipodalSphere.sum_sq_val x, mul_one]

/-- `w.cutPos` is invariant under the antipodal `Multiplicative (ZMod 2)` action. -/
@[simp]
theorem cutPos_smul {α : Type*} (w : List α) {k : ℕ} (g : Multiplicative (ZMod 2))
    (x : AntipodalSphere (k + 1)) (j : ℕ) : w.cutPos (g • x) j = w.cutPos x j := by
  rw [cutPos_def, cutPos_def]; congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [AntipodalSphere.val_smul_apply, mul_pow, zmod2Sign_sq, one_mul]

/-- `w.signedInc a j x` is the signed increment of `w.cumLetterCount a` across slab `j`. -/
noncomputable def signedInc {α : Type*} [DecidableEq α] (w : List α) (a : α) {k : ℕ}
    (j : Fin (k + 1)) (x : AntipodalSphere (k + 1)) : ℝ :=
  if 0 ≤ x.val j then
    w.cumLetterCount a (w.cutPos x (j.val + 1)) - w.cumLetterCount a (w.cutPos x j.val)
  else -(w.cumLetterCount a (w.cutPos x (j.val + 1)) - w.cumLetterCount a (w.cutPos x j.val))

/-- Defining equation for `List.signedInc`. -/
theorem signedInc_def {α : Type*} [DecidableEq α] (w : List α) (a : α) {k : ℕ}
    (j : Fin (k + 1)) (x : AntipodalSphere (k + 1)) :
    w.signedInc a j x =
      if 0 ≤ x.val j then
        w.cumLetterCount a (w.cutPos x (j.val + 1)) - w.cumLetterCount a (w.cutPos x j.val)
      else -(w.cumLetterCount a (w.cutPos x (j.val +
          1)) - w.cumLetterCount a (w.cutPos x j.val)) := rfl

private lemma continuous_cutPos {α : Type*} (w : List α) {k : ℕ} (j : ℕ) :
    Continuous (fun x : AntipodalSphere (k + 1) ↦ w.cutPos x j) := by
  have heq : (fun x : AntipodalSphere (k + 1) ↦ w.cutPos x j) =
      fun x ↦ (w.length : ℝ) * ∑ r : Fin (k + 1), if r.val < j then (x.val r) ^ 2 else 0 := by
    ext x; rw [cutPos_def, Finset.sum_filter]
  rw [heq]; refine continuous_const.mul (continuous_sum_fin fun r ↦ ?_); split_ifs
  · exact ((EuclideanSpace.proj r).continuous.comp AntipodalSphere.continuous_val).pow 2
  · exact continuous_const

/-- `w.signedInc a j` is continuous on `AntipodalSphere (k + 1)`. -/
theorem continuous_signedInc {α : Type*} [DecidableEq α] (w : List α) (a : α) {k : ℕ}
    (j : Fin (k + 1)) : Continuous (w.signedInc a j) := by
  rw [continuous_iff_continuousAt]; intro x₀
  let d : AntipodalSphere (k + 1) → ℝ :=
    fun x ↦ w.cumLetterCount a (w.cutPos x (j.val + 1)) - w.cumLetterCount a (w.cutPos x j.val)
  have hd_cont : Continuous d :=
    ((continuous_cumLetterCount w a).comp (continuous_cutPos w (j.val + 1))).sub
      ((continuous_cumLetterCount w a).comp (continuous_cutPos w j.val))
  have hproj : Continuous (fun x : AntipodalSphere (k + 1) ↦ x.val j) :=
    (EuclideanSpace.proj j).continuous.comp AntipodalSphere.continuous_val
  rcases lt_trichotomy (x₀.val j) 0 with hneg | hzero | hpos
  · refine hd_cont.neg.continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [hproj.continuousAt.eventually (gt_mem_nhds hneg)] with x hx
    simp [signedInc, not_le.mpr hx, d]
  · have hx₀_val : w.signedInc a j x₀ = 0 := by
      have hcut : w.cutPos x₀ (j.val + 1) = w.cutPos x₀ j.val := by rw [cutPos_succ, hzero]; ring
      simp [signedInc, hcut]
    rw [ContinuousAt, hx₀_val, tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ x : AntipodalSphere (k + 1),
        ‖w.signedInc a j x‖ ≤ (w.length : ℝ) * (x.val j) ^ 2 := fun x ↦ by
      rw [Real.norm_eq_abs, show |w.signedInc a j x| = |d x| by
        rw [signedInc_def]; split_ifs <;> simp [d, abs_sub_comm]]
      calc |d x| ≤ |w.cutPos x (j.val + 1) - w.cutPos x j.val| := abs_cumLetterCount_sub_le w a _ _
        _ = (w.length : ℝ) * (x.val j) ^ 2 := by
          rw [cutPos_succ, add_sub_cancel_left,
            abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))]
    have hmaj_tendsto : Filter.Tendsto
        (fun x : AntipodalSphere (k + 1) ↦ (w.length : ℝ) * (x.val j) ^ 2) (nhds x₀) (nhds 0) := by
      rw [← (show (w.length : ℝ) * (x₀.val j) ^ 2 = 0 by rw [hzero]; ring)]
      exact (continuous_const.mul (hproj.pow 2)).continuousAt.tendsto
    exact squeeze_zero (fun x ↦ norm_nonneg _) hbound hmaj_tendsto
  · refine hd_cont.continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [hproj.continuousAt.eventually (lt_mem_nhds hpos)] with x hx
    simp [signedInc, hx.le, d]

/-- `w.signedInc a j` transforms by `zmod2Sign g` under the antipodal action. -/
theorem signedInc_smul {α : Type*} [DecidableEq α] (w : List α) (a : α) {k : ℕ}
    (j : Fin (k + 1)) (g : Multiplicative (ZMod 2)) (x : AntipodalSphere (k + 1)) :
    w.signedInc a j (g • x) = zmod2Sign g * w.signedInc a j x := by
  rcases eq_or_ne g 1 with rfl | hg; · simp
  · rw [signedInc_def, signedInc_def, cutPos_smul, cutPos_smul, AntipodalSphere.val_smul_apply,
      SignCharacter.zmod2Sign_of_ne_one hg]
    rcases lt_trichotomy (x.val j) 0 with hneg | hzero | hpos
    · split_ifs <;> linarith
    · simp [hzero, show w.cutPos x (j.val + 1) = w.cutPos x j.val by rw [cutPos_succ, hzero]; ring]
    · split_ifs <;> linarith

/-- **Alon–West Borsuk–Ulam zero**: for any `w : List α` and `letters : Fin k → α`, there exists
`x : AntipodalSphere (k + 1)` at which `∑ j, w.signedInc (letters c) j x = 0` for all `c`. -/
theorem exists_sum_signedInc_eq_zero {α : Type*} [DecidableEq α] (w : List α) {k : ℕ}
    (letters : Fin k → α) :
    ∃ x : AntipodalSphere (k + 1),
      ∀ c : Fin k, ∑ j : Fin (k + 1), w.signedInc (letters c) j x = 0 := by
  let Φ : AntipodalSphere (k + 1) → EuclideanSpace ℝ (Fin k) :=
    fun x ↦ WithLp.toLp 2 (fun c : Fin k ↦ ∑ j : Fin (k + 1), w.signedInc (letters c) j x)
  have hΦ_cont : Continuous Φ := by
    rw [← (EuclideanSpace.equiv (Fin k) ℝ).comp_continuous_iff, continuous_pi_iff]
    exact fun c ↦ continuous_sum_fin fun j ↦ continuous_signedInc w (letters c) j
  have hΦ_smul : ∀ (g : Multiplicative (ZMod 2)) (x : AntipodalSphere (k + 1)),
      Φ (g • x) = zmod2Sign g • Φ x := fun g x ↦ by
    ext c; simp only [Φ, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, signedInc_smul]
  by_contra hnone; push Not at hnone
  have hnorm_ne : ∀ x : AntipodalSphere (k + 1), ‖Φ x‖ ≠ 0 := fun x ↦
    norm_ne_zero_iff.mpr fun hx0 ↦ by
      obtain ⟨c, hc⟩ := hnone x
      exact hc (by simpa [Φ] using congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v c) hx0)
  let f : AntipodalSphere (k + 1) → AntipodalSphere k := fun x ↦
    ⟨(‖Φ x‖)⁻¹ • Φ x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (hnorm_ne x)]⟩
  refine no_antipodal_map_sphere_succ k f
    (Continuous.subtype_mk ((hΦ_cont.norm.inv₀ hnorm_ne).smul hΦ_cont) _) fun g x ↦ ?_
  apply AntipodalSphere.ext; intro c
  have hnorm_smul : ‖Φ (g • x)‖ = ‖Φ x‖ := by
    rw [hΦ_smul, norm_smul, Real.norm_eq_abs, abs_zmod2Sign, one_mul]
  rw [AntipodalSphere.val_smul_apply]
  change (‖Φ (g • x)‖⁻¹ • Φ (g • x)) c = zmod2Sign g * (‖Φ x‖⁻¹ • Φ x) c
  rw [hnorm_smul, hΦ_smul]; simp only [PiLp.smul_apply, smul_eq_mul]; ring

end AlonWestContinuousZero

/-! ### Alternating-cut compression and algebraic integrality rounding -/

section AlternatingCutRounding

private lemma sum_neg_one_pow_mul_sub {R : Type*} [CommRing R] :
    ∀ (n : ℕ) (f : Fin (n + 2) → R),
      (∑ q : Fin (n + 1), (-1 : R) ^ q.val * (f q.succ - f q.castSucc)) =
        -f 0 + 2 * (∑ r : Fin n, (-1 : R) ^ r.val * f r.succ.castSucc) +
          (-1 : R) ^ n * f (Fin.last (n + 1))
  | 0, f => by simp; ring
  | p + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have hfirst : (∑ i : Fin (p + 1), (-1 : R) ^ (i.castSucc : ℕ) *
        (f i.castSucc.succ - f i.castSucc.castSucc)) =
        ∑ i : Fin (p + 1), (-1 : R) ^ i.val *
          ((f ∘ Fin.castSucc) i.succ - (f ∘ Fin.castSucc) i.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [Fin.castSucc_succ]
    rw [hfirst, sum_neg_one_pow_mul_sub p (f ∘ Fin.castSucc)]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp only [Function.comp_apply, Fin.castSucc_zero, Fin.val_castSucc, Fin.val_last,
      Fin.succ_last, Fin.castSucc_succ, pow_add, pow_one]; ring

private def boolSign (b : Bool) : ℝ := if b then 1 else -1

private lemma compress_signed_slabs {α : Type*} [DecidableEq α] {w : List α}
    (hw : w.IsEvenWord) :
    ∀ (p : ℕ) (z : Fin (p + 2) → ℝ) (η : Fin (p + 1) → Bool),
      Monotone z → z 0 = 0 → z (Fin.last (p + 1)) = (w.length : ℝ) →
      (∀ a : α, ∑ q : Fin (p + 1),
        boolSign (η q) * (w.cumLetterCount a (z q.succ) - w.cumLetterCount a (z q.castSucc)) = 0) →
      ∃ (s : ℕ) (y : Fin s → ℝ),
        s ≤ p ∧ Monotone y ∧ (∀ r : Fin s, 0 ≤ y r ∧ y r ≤ (w.length : ℝ)) ∧
        ∀ a : α, ∑ r : Fin s, (-1 : ℝ) ^ r.val * w.cumLetterCount a (y r) =
          -(-1 : ℝ) ^ s * ((w.count a / 2 : ℕ) : ℝ) := by
  intro p; induction p with
  | zero =>
    intro z η _ hz0 hzl hbal
    refine ⟨0, Fin.elim0, le_rfl, fun i ↦ i.elim0, fun i ↦ i.elim0, fun a ↦ ?_⟩
    have ha0 := hbal a; rw [Fin.sum_univ_one] at ha0
    have hdiff := (mul_eq_zero.mp ha0).resolve_left (by cases η 0 <;> simp [boolSign])
    rw [show (0 : Fin 1).succ = Fin.last 1 from rfl, show (0 : Fin 1).castSucc = 0 from rfl, hzl,
      hz0, cumLetterCount_zero, cumLetterCount_natCast w a le_rfl,
      List.take_length, sub_zero] at hdiff
    simp [show w.count a = 0 by exact_mod_cast hdiff]
  | succ p' ih =>
    intro z η hz_mono hz0 hzl hbal
    by_cases heq : ∃ j₀ : Fin (p' + 1), η j₀.castSucc = η j₀.succ
    · obtain ⟨j₀, hj₀⟩ := heq
      let z' : Fin (p' + 2) → ℝ := z ∘ j₀.castSucc.succ.succAbove
      let η' : Fin (p' + 1) → Bool := η ∘ j₀.succ.succAbove
      have hz'_mono : Monotone z' := fun _ _ hij ↦ hz_mono (Fin.succAbove_le_succAbove_iff.mpr hij)
      have hz'0 : z' 0 = 0 := by
        change z (j₀.castSucc.succ.succAbove 0) = 0
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.pos_iff_ne_zero.mpr (Fin.succ_ne_zero _)),
          Fin.castSucc_zero, hz0]
      have hz'l : z' (Fin.last (p' + 1)) = (w.length : ℝ) := by
        change z (j₀.castSucc.succ.succAbove (Fin.last (p' + 1))) = (w.length : ℝ)
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr j₀.isLt),
          Fin.succ_last, hzl]
      have hbal' : ∀ a : α, ∑ i : Fin (p' + 1), boolSign (η' i) *
          (w.cumLetterCount a (z' i.succ) - w.cumLetterCount a (z' i.castSucc)) = 0 := fun a ↦ by
        let term : Fin (p' + 2) → ℝ := fun q ↦
          boolSign (η q) * (w.cumLetterCount a (z q.succ) - w.cumLetterCount a (z q.castSucc))
        have htot := hbal a; change (∑ q : Fin (p' + 2), term q) = 0 at htot
        rw [Fin.sum_univ_succAbove term j₀.succ,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), ← add_assoc] at htot
        rw [← htot, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]; congr 1
        · dsimp only [term, z', η', Function.comp_apply]
          rw [Fin.succAbove_of_castSucc_lt j₀.succ j₀ Fin.castSucc_lt_succ,
            Fin.succAbove_of_castSucc_lt j₀.castSucc.succ j₀.castSucc Fin.castSucc_lt_succ,
            Fin.succAbove_of_le_castSucc j₀.castSucc.succ j₀.succ le_rfl,
            ← hj₀, Fin.castSucc_succ]; ring
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          dsimp only [term, z', η', Function.comp_apply]
          rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with hlt | hgt
          · rw [Fin.succAbove_of_castSucc_lt j₀.succ i
                ((Fin.castSucc_lt_castSucc_iff.mpr hlt).trans Fin.castSucc_lt_succ),
              Fin.succAbove_of_castSucc_lt j₀.castSucc.succ i.castSucc
                ((Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr hlt)).trans
                  Fin.castSucc_lt_succ),
              Fin.succAbove_of_castSucc_lt j₀.castSucc.succ i.succ (by
                simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hlt ⊢; omega),
              Fin.castSucc_succ]
          · rw [Fin.succAbove_of_le_castSucc j₀.succ i (Fin.succ_le_castSucc_iff.mpr hgt),
              Fin.succAbove_of_le_castSucc j₀.castSucc.succ i.castSucc (by
                simp only [Fin.le_def, Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at hgt ⊢; omega),
              Fin.succAbove_of_le_castSucc j₀.castSucc.succ i.succ (by
                simp only [Fin.le_def, Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at hgt ⊢; omega),
              Fin.castSucc_succ]
      obtain ⟨s, y, hs, hy_mono, hy_mem, hy_sum⟩ := ih z' η' hz'_mono hz'0 hz'l hbal'
      exact ⟨s, y, hs.trans (Nat.le_succ p'), hy_mono, hy_mem, hy_sum⟩
    · push Not at heq; let p := p' + 1
      have hsign : ∀ q : Fin (p + 1), boolSign (η q) = boolSign (η 0) * (-1 : ℝ) ^ q.val := by
        intro ⟨q, hq⟩; induction q with
        | zero => change boolSign (η 0) = boolSign (η 0) * (-1 : ℝ) ^ 0; ring
        | succ m ihm =>
          have hm_lt : m < p := Nat.lt_of_succ_lt_succ hq
          have hstep : η ⟨m, Nat.lt_succ_of_lt hm_lt⟩ ≠ η ⟨m + 1, hq⟩ := heq ⟨m, hm_lt⟩
          rw [pow_succ, ← mul_assoc, ← ihm (Nat.lt_succ_of_lt hm_lt)]
          rcases hb1 : η ⟨m, Nat.lt_succ_of_lt hm_lt⟩ <;> rcases hb2 : η ⟨m + 1, hq⟩
          · exact absurd (hb1.trans hb2.symm) hstep
          · simp [boolSign]
          · simp [boolSign]
          · exact absurd (hb1.trans hb2.symm) hstep
      refine ⟨p, (fun r ↦ z r.succ.castSucc), le_rfl,
        fun _ _ hr ↦ hz_mono (Fin.castSucc_le_castSucc_iff.mpr (Fin.succ_le_succ_iff.mpr hr)),
        fun _ ↦ ⟨hz0 ▸ hz_mono (Fin.zero_le _), hzl ▸ hz_mono (Fin.le_last _)⟩, fun a ↦ ?_⟩
      have hfact : (∑ q : Fin (p + 1), boolSign (η q) *
          (w.cumLetterCount a (z q.succ) - w.cumLetterCount a (z q.castSucc))) =
          boolSign (η 0) * ∑ q : Fin (p + 1), (-1 : ℝ) ^ q.val *
            (w.cumLetterCount a (z q.succ) - w.cumLetterCount a (z q.castSucc)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by rw [hsign q, mul_assoc]
      have htel := (mul_eq_zero.mp (hfact ▸ hbal a)).resolve_left (by cases η 0 <;> simp [boolSign])
      rw [sum_neg_one_pow_mul_sub p (fun i ↦ w.cumLetterCount a (z i)), hz0, cumLetterCount_zero,
        hzl, cumLetterCount_natCast w a le_rfl, List.take_length] at htel
      obtain ⟨half, hhalf⟩ := hw a
      have hcast : (w.count a : ℝ) = 2 * ((w.count a / 2 : ℕ) : ℝ) := by
        rw [show w.count a / 2 = half by omega, hhalf]; push_cast; ring
      rw [hcast] at htel; linarith

/-- **Alternating-cut reduction**: for any even word `w` with `w.toFinset.card ≤ k`, there exist
`s ≤ k` nondecreasing cuts `0 ≤ y_0 ≤ ... ≤ y_{s-1} ≤ w.length` with alternating half-count sum. -/
theorem IsEvenWord.exists_real_alternating_cuts {α : Type*} [DecidableEq α] {w : List α}
    (hw : w.IsEvenWord) (k : ℕ) (hk : w.toFinset.card ≤ k) :
    ∃ (s : ℕ) (y : Fin s → ℝ),
      s ≤ k ∧ Monotone y ∧ (∀ r : Fin s, 0 ≤ y r ∧ y r ≤ (w.length : ℝ)) ∧
      ∀ a : α, ∑ r : Fin s, (-1 : ℝ) ^ r.val * w.cumLetterCount a (y r) =
        -(-1 : ℝ) ^ s * ((w.count a / 2 : ℕ) : ℝ) := by
  rcases eq_or_ne w [] with rfl | hw_ne
  · exact ⟨0, Fin.elim0, Nat.zero_le k, fun i ↦ i.elim0, fun i ↦ i.elim0, fun _ ↦ by simp⟩
  · let a₀ : α := w.head hw_ne; let alphList : List α := w.toFinset.toList
    let letters : Fin k → α := fun c ↦ alphList.getD c.val a₀
    have hcov : ∀ a ∈ w, ∃ c : Fin k, letters c = a := fun a ha ↦ by
      obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr (List.mem_toFinset.mpr ha))
      refine ⟨⟨idx.val, idx.isLt.trans_le (by simpa [alphList] using hk)⟩, ?_⟩
      dsimp only [letters]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem idx.isLt]; exact hidx
    obtain ⟨x, hx⟩ := exists_sum_signedInc_eq_zero w letters
    let z : Fin (k + 2) → ℝ := fun i ↦ w.cutPos x i.val
    let η : Fin (k + 1) → Bool := fun j ↦ decide (0 ≤ x.val j)
    have hz_mono : Monotone z := Fin.monotone_iff_le_succ.mpr fun j ↦ by
      dsimp only [z]; rw [Fin.val_succ, Fin.val_castSucc, cutPos_succ]
      linarith [mul_nonneg (Nat.cast_nonneg w.length) (sq_nonneg (x.val j))]
    have hbal : ∀ a : α, ∑ j : Fin (k + 1),
        boolSign (η j) *
          (w.cumLetterCount a (z j.succ) - w.cumLetterCount a (z j.castSucc)) = 0 := fun a ↦ by
      have hterm : ∀ j : Fin (k + 1),
          boolSign (η j) * (w.cumLetterCount a (z j.succ) - w.cumLetterCount a (z j.castSucc)) =
            w.signedInc a j x := fun j ↦ by
        simp only [boolSign, η, z, signedInc_def, Fin.val_succ, Fin.val_castSucc]
        by_cases h0 : 0 ≤ x.val j <;> simp [h0]
      simp_rw [hterm]
      by_cases ha : a ∈ w
      · obtain ⟨c, rfl⟩ := hcov a ha; exact hx c
      · exact Finset.sum_eq_zero fun j _ ↦ by
          simp [signedInc_def, cumLetterCount_eq_zero_of_not_mem ha]
    exact compress_signed_slabs hw k z η hz_mono (cutPos_zero w x) (cutPos_last w x) hbal

private def IsBoundedNatReal (L : ℕ) (t : ℝ) : Prop := ∃ m : ℕ, m ≤ L ∧ t = (m : ℝ)

private noncomputable def nonIntCutFinset (L : ℕ) {s : ℕ} (y : Fin s → ℝ) : Finset (Fin s) := by
  classical
  exact Finset.univ.filter (fun r : Fin s ↦ ¬ IsBoundedNatReal L (y r))

private lemma mem_nonIntCutFinset {L s : ℕ} {y : Fin s → ℝ} {r : Fin s} :
    r ∈ nonIntCutFinset L y ↔ ¬ IsBoundedNatReal L (y r) := by
  classical
  simp [nonIntCutFinset]

private lemma floor_lt_and_open_of_not_isBoundedNatReal {L : ℕ} {t : ℝ}
    (ht0 : 0 ≤ t) (htL : t ≤ (L : ℝ)) (hnot : ¬ IsBoundedNatReal L t) :
    ⌊t⌋₊ < L ∧ (⌊t⌋₊ : ℝ) < t ∧ t < (⌊t⌋₊ : ℝ) + 1 := by
  have ht_lt_L : t < (L : ℝ) := lt_of_le_of_ne htL fun heq ↦ hnot ⟨L, le_rfl, heq⟩
  have hfl_lt_L : ⌊t⌋₊ < L := by
    by_contra hge; exact absurd (Nat.floor_le ht0)
      (not_le.mpr (ht_lt_L.trans_le (by exact_mod_cast Nat.le_of_not_lt hge)))
  exact ⟨hfl_lt_L, lt_of_le_of_ne (Nat.floor_le ht0) fun heq ↦ hnot ⟨⌊t⌋₊, hfl_lt_L.le, heq.symm⟩,
    Nat.lt_floor_add_one t⟩

private lemma exists_second_nonint_same_letter {α : Type*} [DecidableEq α] {w : List α}
    {s : ℕ} {y : Fin s → ℝ} (hy_mem : ∀ r : Fin s, 0 ≤ y r ∧ y r ≤ (w.length : ℝ))
    (hy_sum : ∀ a : α, ∑ r : Fin s, (-1 : ℝ) ^ r.val * w.cumLetterCount a (y r) =
      -(-1 : ℝ) ^ s * ((w.count a / 2 : ℕ) : ℝ))
    (r₀ : Fin s) (hr₀ : ¬ IsBoundedNatReal w.length (y r₀)) :
    ∃ (r₁ : Fin s) (hm₁ : ⌊y r₁⌋₊ < w.length) (hm₀ : ⌊y r₀⌋₊ < w.length),
      r₁ ≠ r₀ ∧ ¬ IsBoundedNatReal w.length (y r₁) ∧
      w.get ⟨⌊y r₁⌋₊, hm₁⟩ = w.get ⟨⌊y r₀⌋₊, hm₀⟩ := by
  obtain ⟨hm₀_lt, hm₀_lo, hm₀_hi⟩ :=
    floor_lt_and_open_of_not_isBoundedNatReal (hy_mem r₀).1 (hy_mem r₀).2 hr₀
  set m₀ : ℕ := ⌊y r₀⌋₊; set b : α := w.get ⟨m₀, hm₀_lt⟩; set half_b : ℕ := w.count b / 2
  by_contra hnone; push Not at hnone
  have hint_other : ∀ r ∈ Finset.univ.erase r₀,
      ∃ z : ℤ, (-1 : ℝ) ^ r.val * w.cumLetterCount b (y r) = (z : ℝ) := fun r hr ↦ by
    have hr_ne : r ≠ r₀ := Finset.ne_of_mem_erase hr
    by_cases hnat : IsBoundedNatReal w.length (y r)
    · obtain ⟨m, hm, hym⟩ := hnat; refine ⟨(-1 : ℤ) ^ r.val * ((w.take m).count b : ℤ), ?_⟩
      rw [hym, cumLetterCount_natCast w b hm]; push_cast; rfl
    · obtain ⟨hm_lt, hm_lo, hm_hi⟩ :=
        floor_lt_and_open_of_not_isBoundedNatReal (hy_mem r).1 (hy_mem r).2 hnat
      have hne_b : w[⌊y r⌋₊]'hm_lt ≠ b := hnone r hm_lt hm₀_lt hr_ne hnat
      refine ⟨(-1 : ℤ) ^ r.val * ((w.take ⌊y r⌋₊).count b : ℤ), ?_⟩
      rw [cumLetterCount_eq_on_unit_interval w b ⟨⌊y r⌋₊, hm_lt⟩ hm_lo.le hm_hi.le]; simp [hne_b]
  choose zf hzf using hint_other
  have hsum_erase : ∑ r ∈ Finset.univ.erase r₀, (-1 : ℝ) ^ r.val * w.cumLetterCount b (y r) =
      ((∑ r : {x // x ∈ Finset.univ.erase r₀}, zf r.val r.property : ℤ) : ℝ) := by
    rw [Int.cast_sum, ← Finset.sum_attach]; exact Finset.sum_congr rfl fun r _ ↦ hzf r.val
        r.property
  let Z_rhs : ℤ := -(-1 : ℤ) ^ s * (half_b : ℤ) -
    ∑ r : {x // x ∈ Finset.univ.erase r₀}, zf r.val r.property
  have hr₀_term : (-1 : ℝ) ^ r₀.val * w.cumLetterCount b (y r₀) = (Z_rhs : ℝ) := by
    have htot := hy_sum b
    rw [← Finset.add_sum_erase Finset.univ
      (fun r : Fin s ↦ (-1 : ℝ) ^ r.val * w.cumLetterCount b (y r)) (Finset.mem_univ r₀),
      hsum_erase] at htot
    change _ + _ = -(-1 : ℝ) ^ s * (half_b : ℝ) at htot
    dsimp only [Z_rhs]; push_cast; rw [← Int.cast_sum]; linarith
  let Z_val : ℤ := (-1 : ℤ) ^ r₀.val * Z_rhs - ((w.take m₀).count b : ℤ) + (m₀ : ℤ)
  have hy_eq_Z : y r₀ = (Z_val : ℝ) := by
    have hsq : ((-1 : ℝ) ^ r₀.val) * ((-1 : ℝ) ^ r₀.val) = 1 := by
      rw [← pow_add, ← two_mul]; exact Even.neg_one_pow ⟨r₀.val, two_mul r₀.val⟩
    have hmul : w.cumLetterCount b (y r₀) = (-1 : ℝ) ^ r₀.val * (Z_rhs : ℝ) := by
      calc w.cumLetterCount b (y r₀) = ((-1 : ℝ) ^ r₀.val * (-1 : ℝ) ^ r₀.val) *
            w.cumLetterCount b (y r₀) := by rw [hsq, one_mul]
        _ = (-1 : ℝ) ^ r₀.val * (Z_rhs : ℝ) := by rw [mul_assoc, hr₀_term]
    have hunit := cumLetterCount_eq_on_unit_interval w b ⟨m₀, hm₀_lt⟩ hm₀_lo.le hm₀_hi.le
    change w.cumLetterCount b (y r₀) = (((w.take m₀).count b : ℝ)) +
      if b = b then y r₀ - (m₀ : ℝ) else 0 at hunit
    simp only [↓reduceIte] at hunit
    dsimp only [Z_val]; push_cast; linarith
  have h1 : (m₀ : ℤ) < Z_val := by exact_mod_cast (hy_eq_Z ▸ hm₀_lo)
  have h2 : Z_val < (m₀ : ℤ) + 1 := by
    exact_mod_cast (by push_cast; exact hy_eq_Z ▸ hm₀_hi : (Z_val : ℝ) < ((m₀ + 1 : ℕ) : ℝ))
  omega

private lemma sum_shift_two_eq {α : Type*} [DecidableEq α] {w : List α} {s : ℕ}
    {y y' : Fin s → ℝ} {r₁ r₂ : Fin s} (hne : r₁ ≠ r₂) {m₁ m₂ : Fin w.length}
    {δ₁ δ₂ : ℝ} (hy1 : y' r₁ = y r₁ + δ₁) (hy2 : y' r₂ = y r₂ + δ₂)
    (hother : ∀ r : Fin s, r ≠ r₁ → r ≠ r₂ → y' r = y r)
    (h1_in : (m₁.val : ℝ) ≤ y r₁ ∧ y r₁ ≤ (m₁.val : ℝ) + 1)
    (h1'_in : (m₁.val : ℝ) ≤ y' r₁ ∧ y' r₁ ≤ (m₁.val : ℝ) + 1)
    (h2_in : (m₂.val : ℝ) ≤ y r₂ ∧ y r₂ ≤ (m₂.val : ℝ) + 1)
    (h2'_in : (m₂.val : ℝ) ≤ y' r₂ ∧ y' r₂ ≤ (m₂.val : ℝ) + 1)
    (hlet : w.get m₁ = w.get m₂)
    (hcancel : (-1 : ℝ) ^ r₁.val * δ₁ + (-1 : ℝ) ^ r₂.val * δ₂ = 0) (a : α) :
    (∑ r : Fin s, (-1 : ℝ) ^ r.val * w.cumLetterCount a (y' r)) =
      ∑ r : Fin s, (-1 : ℝ) ^ r.val * w.cumLetterCount a (y r) := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  have h1_diff : w.cumLetterCount a (y' r₁) - w.cumLetterCount a (y r₁) =
      if w.get m₁ = a then δ₁ else 0 := by
    rw [cumLetterCount_eq_on_unit_interval w a m₁ h1'_in.1 h1'_in.2,
      cumLetterCount_eq_on_unit_interval w a m₁ h1_in.1 h1_in.2, hy1]; split_ifs <;> ring
  have h2_diff : w.cumLetterCount a (y' r₂) - w.cumLetterCount a (y r₂) =
      if w.get m₁ = a then δ₂ else 0 := by
    rw [cumLetterCount_eq_on_unit_interval w a m₂ h2'_in.1 h2'_in.2,
      cumLetterCount_eq_on_unit_interval w a m₂ h2_in.1 h2_in.2, hy2, ← hlet]; split_ifs <;> ring
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r₂⟩)]
  have herase0 : (∑ x ∈ (Finset.univ.erase r₁).erase r₂,
      ((-1 : ℝ) ^ x.val * w.cumLetterCount a (y' x) -
        (-1 : ℝ) ^ x.val * w.cumLetterCount a (y x))) = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by
      rw [hother r (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr))
        (Finset.ne_of_mem_erase hr), sub_self]
  rw [herase0, add_zero, ← mul_sub, ← mul_sub, h1_diff, h2_diff]
  split_ifs <;> [exact hcancel; ring]

private lemma card_nonInt_lt_of_two_shift {L s : ℕ} {y y' : Fin s → ℝ} {r₁ r₂ : Fin s}
    (hr₁ : ¬ IsBoundedNatReal L (y r₁)) (hr₂ : ¬ IsBoundedNatReal L (y r₂))
    (hother : ∀ r : Fin s, r ≠ r₁ → r ≠ r₂ → y' r = y r)
    (hhit : IsBoundedNatReal L (y' r₁) ∨ IsBoundedNatReal L (y' r₂)) :
    (nonIntCutFinset L y').card < (nonIntCutFinset L y).card := by
  have h1 : r₁ ∈ nonIntCutFinset L y := mem_nonIntCutFinset.mpr hr₁
  have h2 : r₂ ∈ nonIntCutFinset L y := mem_nonIntCutFinset.mpr hr₂
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun r hr ↦ ?_, fun heq ↦ ?_⟩)
  · by_cases h1r : r = r₁; · exact h1r ▸ h1
    · by_cases h2r : r = r₂; · exact h2r ▸ h2
      · rw [mem_nonIntCutFinset] at hr ⊢; rwa [← hother r h1r h2r]
  · rcases hhit with hh1 | hh2
    · exact absurd hh1 (mem_nonIntCutFinset.mp (heq ▸ h1))
    · exact absurd hh2 (mem_nonIntCutFinset.mp (heq ▸ h2))

private lemma perturb_same_interval {α : Type*} [DecidableEq α] {w : List α}
    {s : ℕ} {y : Fin s → ℝ} (hy_mono : Monotone y)
    (hy_mem : ∀ r : Fin s, 0 ≤ y r ∧ y r ≤ (w.length : ℝ))
    (hy_sum : ∀ a : α, ∑ r : Fin s, (-1 : ℝ) ^ r.val * w.cumLetterCount a (y r) =
      -(-1 : ℝ) ^ s * ((w.count a / 2 : ℕ) : ℝ))
    {m : ℕ} (hm_lt : m < w.length) {i₁ i₂ : Fin s} (hi₁₂ : i₁ < i₂)
    (hmi₁ : (m : ℝ) < y i₁) (hi₂m : y i₂ < (m : ℝ) + 1) :
    ∃ y' : Fin s → ℝ,
      Monotone y' ∧ (∀ r : Fin s, 0 ≤ y' r ∧ y' r ≤ (w.length : ℝ)) ∧
      (∀ a : α, ∑ r : Fin s, (-1 : ℝ) ^ r.val * w.cumLetterCount a (y' r) =
        -(-1 : ℝ) ^ s * ((w.count a / 2 : ℕ) : ℝ)) ∧
      (nonIntCutFinset w.length y').card < (nonIntCutFinset w.length y).card := by
  classical
  let S := Finset.univ.filter (fun r : Fin s ↦ y r < (m : ℝ) + 1)
  let rmax : Fin s := S.max' ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, hi₂m⟩⟩
  have hi₁_lt_rmax : i₁ < rmax :=
    hi₁₂.trans_le (Finset.le_max' S i₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, hi₂m⟩))
  have hrmax_pos : 0 < rmax.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hi₁_lt_rmax
  let j : Fin s := ⟨rmax.val - 1, by omega⟩; let j1 : Fin s := rmax
  have hj_lt_j1 : j < j1 := by simp [j, j1, Fin.lt_def]; omega
  have hj_val : j.val + 1 = j1.val := by simp [j, j1]; omega
  have hj_lo : (m : ℝ) < y j := hmi₁.trans_le (hy_mono (by
    rw [Fin.le_def]; have : i₁.val < rmax.val := hi₁_lt_rmax; dsimp [j]; omega))
  have hj1_hi : y j1 < (m : ℝ) + 1 := (Finset.mem_filter.mp (Finset.max'_mem S _)).2
  have hj_le_j1 : y j ≤ y j1 := hy_mono hj_lt_j1.le
  have hj1_lo : (m : ℝ) < y j1 := hj_lo.trans_le hj_le_j1
  let δ : ℝ := ((m : ℝ) + 1) - y j1; have hδ_pos : 0 < δ := sub_pos.mpr hj1_hi
  let y' : Fin s → ℝ := fun r ↦ if r = j ∨ r = j1 then y r + δ else y r
  have hy'_j : y' j = y j + δ := by simp [y']
  have hy'_j1 : y' j1 = y j1 + δ := by simp [y']
  have hbad : ∀ {m : ℕ} {t : ℝ}, (m : ℝ) < t → t < (m : ℝ) + 1 → ¬ IsBoundedNatReal w.length t :=
    fun {m t} hlo hhi ⟨q, _, hq⟩ ↦ by
      have h1 : m < q := by exact_mod_cast (hq ▸ hlo : (m : ℝ) < (q : ℝ))
      have h2 : q < m + 1 := by
        exact_mod_cast (by push_cast; exact hq ▸ hhi : (q : ℝ) < ((m + 1 : ℕ) : ℝ))
      omega
  have hy'_j1_nat : y' j1 = ((m + 1 : ℕ) : ℝ) := by rw [hy'_j1]; push_cast; dsimp [δ]; ring
  have hy'_other : ∀ r : Fin s, r ≠ j → r ≠ j1 → y' r = y r := fun r h1 h2 ↦ by simp [y', h1, h2]
  have hy'_le_m1 : ∀ r : Fin s, r ≤ j1 → y' r ≤ (m : ℝ) + 1 := fun r hr ↦ by
    by_cases hrj : r = j
    · subst hrj; rw [hy'_j]; dsimp [δ]; linarith
    · by_cases hrj1 : r = j1
      · subst hrj1; rw [hy'_j1]; dsimp [δ]; linarith
      · rw [hy'_other r hrj hrj1]; exact (hy_mono hr).trans hj1_hi.le
  have hy_ge_m1 : ∀ r : Fin s, j1 < r → (m : ℝ) + 1 ≤ y r := fun r hr ↦
    not_lt.mp (by simpa [S] using fun hm ↦ (Finset.le_max' S _ hm).not_gt hr)
  refine ⟨y', fun u v huv ↦ ?_, fun r ↦ ?_, fun a ↦ ?_,
    card_nonInt_lt_of_two_shift (hbad hj_lo (hj_le_j1.trans_lt hj1_hi))
      (hbad hj1_lo hj1_hi) hy'_other (Or.inr ⟨m + 1, hm_lt, hy'_j1_nat⟩)⟩
  · rcases eq_or_lt_of_le huv with rfl | hlt; · exact le_rfl
    · by_cases hv1 : j1 < v
      · rw [hy'_other v (Fin.ne_of_val_ne (by have := hj_lt_j1.trans hv1; omega)) hv1.ne']
        by_cases hu1 : u ≤ j1
        · exact (hy'_le_m1 u hu1).trans (hy_ge_m1 v hv1)
        · have hu_gt : j1 < u := not_le.mp hu1
          rw [hy'_other u (Fin.ne_of_val_ne (by have := hj_lt_j1.trans hu_gt; omega)) hu_gt.ne']
          exact hy_mono hlt.le
      · have hv_le : v ≤ j1 := not_lt.mp hv1; have hu_lt : u < j1 := hlt.trans_le hv_le
        by_cases hvj1 : v = j1
        · subst hvj1; by_cases huj : u = j
          · rw [huj, hy'_j, hy'_j1]; linarith
          · rw [hy'_other u huj hu_lt.ne, hy'_j1]; linarith [hy_mono hlt.le, hδ_pos]
        · have hv_le_j : v ≤ j := Fin.le_def.mpr (by
            have : v.val ≤ j1.val := hv_le; have := Fin.val_ne_of_ne hvj1
            have : j.val + 1 = j1.val := hj_val; omega)
          rw [hy'_other u (hlt.trans_le hv_le_j).ne hu_lt.ne]
          by_cases hvj : v = j
          · rw [hvj, hy'_j]; rw [hvj] at hlt; linarith [hy_mono hlt.le, hδ_pos]
          · rw [hy'_other v hvj hvj1]; exact hy_mono hlt.le
  · by_cases hrj : r = j
    · subst hrj; rw [hy'_j]; exact ⟨by linarith [(hy_mem j).1],
        by dsimp [δ]; linarith [(show (m : ℝ) + 1 ≤ (w.length : ℝ) by exact_mod_cast hm_lt)]⟩
    · by_cases hrj1 : r = j1
      · subst hrj1; rw [hy'_j1_nat]; exact ⟨Nat.cast_nonneg _, by exact_mod_cast hm_lt⟩
      · rw [hy'_other r hrj hrj1]; exact hy_mem r
  · rw [sum_shift_two_eq (m₁ := ⟨m, hm_lt⟩) (m₂ := ⟨m, hm_lt⟩) hj_lt_j1.ne hy'_j hy'_j1 hy'_other
      ⟨hj_lo.le, (hj_le_j1.trans_lt hj1_hi).le⟩ ⟨by linarith, by rw [hy'_j]; dsimp [δ]; linarith⟩
      ⟨hj1_lo.le, hj1_hi.le⟩ ⟨by linarith, by rw [hy'_j1]; dsimp [δ]; linarith⟩ rfl
      (by rw [← hj_val, pow_succ]; ring), hy_sum a]

private lemma perturb_distinct_intervals {α : Type*} [DecidableEq α] {w : List α}
    {s : ℕ} {y : Fin s → ℝ} (hy_mono : Monotone y)
    (hy_mem : ∀ r : Fin s, 0 ≤ y r ∧ y r ≤ (w.length : ℝ))
    (hy_sum : ∀ a : α, ∑ r : Fin s, (-1 : ℝ) ^ r.val * w.cumLetterCount a (y r) =
      -(-1 : ℝ) ^ s * ((w.count a / 2 : ℕ) : ℝ))
    (hsame : ¬ ∃ (m : ℕ) (_ : m < w.length) (i₁ i₂ : Fin s),
      i₁ < i₂ ∧ (m : ℝ) < y i₁ ∧ y i₂ < (m : ℝ) + 1)
    (r₀ : Fin s) (hr₀ : ¬ IsBoundedNatReal w.length (y r₀)) :
    ∃ y' : Fin s → ℝ,
      Monotone y' ∧ (∀ r : Fin s, 0 ≤ y' r ∧ y' r ≤ (w.length : ℝ)) ∧
      (∀ a : α, ∑ r : Fin s, (-1 : ℝ) ^ r.val * w.cumLetterCount a (y' r) =
        -(-1 : ℝ) ^ s * ((w.count a / 2 : ℕ) : ℝ)) ∧
      (nonIntCutFinset w.length y').card < (nonIntCutFinset w.length y).card := by
  obtain ⟨r₀', _, _, hr₀'_ne, hr₀', hbeq⟩ := exists_second_nonint_same_letter hy_mem hy_sum r₀ hr₀
  let r₁ : Fin s := min r₀ r₀'; let r₂ : Fin s := max r₀ r₀'
  have hr₁_lt_r₂ : r₁ < r₂ := min_lt_max.mpr hr₀'_ne.symm
  have hr₁ : ¬ IsBoundedNatReal w.length (y r₁) := by
    rcases min_choice r₀ r₀' with h | h <;> simpa [r₁, h]
  have hr₂ : ¬ IsBoundedNatReal w.length (y r₂) := by
    rcases max_choice r₀ r₀' with h | h <;> simpa [r₂, h]
  obtain ⟨hm₁_lt, hm₁_lo, hm₁_hi⟩ :=
    floor_lt_and_open_of_not_isBoundedNatReal (hy_mem r₁).1 (hy_mem r₁).2 hr₁
  obtain ⟨hm₂_lt, hm₂_lo, hm₂_hi⟩ :=
    floor_lt_and_open_of_not_isBoundedNatReal (hy_mem r₂).1 (hy_mem r₂).2 hr₂
  set m₁ : ℕ := ⌊y r₁⌋₊; set m₂ : ℕ := ⌊y r₂⌋₊
  have hw_eq : w.get ⟨m₁, hm₁_lt⟩ = w.get ⟨m₂, hm₂_lt⟩ := by
    rcases lt_or_gt_of_ne hr₀'_ne with hlt | hgt
    · have h1 : r₁ = r₀' := min_eq_right hlt.le; have h2 : r₂ = r₀ := max_eq_left hlt.le
      simp only [m₁, m₂, h1, h2]; exact hbeq
    · have h1 : r₁ = r₀ := min_eq_left hgt.le; have h2 : r₂ = r₀' := max_eq_right hgt.le
      simp only [m₁, m₂, h1, h2]; exact hbeq.symm
  have hsep_lo : ∀ {r : Fin s} {m : ℕ} (hm : m < w.length),
      (m : ℝ) < y r → y r < (m : ℝ) + 1 → ∀ u : Fin s, u < r → y u ≤ (m : ℝ) :=
    fun hm _ hhi u hur ↦ by by_contra hgt; exact hsame ⟨_, hm, u, _, hur, not_le.mp hgt, hhi⟩
  have hsep_hi : ∀ {r : Fin s} {m : ℕ} (hm : m < w.length),
      (m : ℝ) < y r → y r < (m : ℝ) + 1 → ∀ u : Fin s, r < u → (m : ℝ) + 1 ≤ y u :=
    fun hm hlo _ u hru ↦ by by_contra hlt; exact hsame ⟨_, hm, _, u, hru, hlo, not_le.mp hlt⟩
  let σ : ℝ := -((-1 : ℝ) ^ r₁.val * (-1 : ℝ) ^ r₂.val)
  have hσ_cancel : (-1 : ℝ) ^ r₁.val + (-1 : ℝ) ^ r₂.val * σ = 0 := by
    have hsq : ((-1 : ℝ) ^ r₂.val) * ((-1 : ℝ) ^ r₂.val) = 1 := by
      rw [← pow_add, ← two_mul]; exact Even.neg_one_pow ⟨r₂.val, two_mul r₂.val⟩
    calc (-1 : ℝ) ^ r₁.val + (-1 : ℝ) ^ r₂.val * σ
        = (-1 : ℝ) ^ r₁.val * (1 - ((-1 : ℝ) ^ r₂.val * (-1 : ℝ) ^ r₂.val)) := by dsimp [σ]; ring
      _ = 0 := by rw [hsq, sub_self, mul_zero]
  have hσ_cases : σ = 1 ∨ σ = -1 := by
    rcases Nat.even_or_odd (r₁.val + r₂.val) with hev | hodd
    · right; dsimp [σ]; rw [← pow_add, hev.neg_one_pow]
    · left; dsimp [σ]; rw [← pow_add, hodd.neg_one_pow]; ring
  let δ : ℝ := if σ = 1 then min (((m₁ : ℝ) + 1) - y r₁) (((m₂ : ℝ) + 1) - y r₂)
    else min (((m₁ : ℝ) + 1) - y r₁) (y r₂ - (m₂ : ℝ))
  let y' : Fin s → ℝ := fun r ↦ if r = r₁ then y r₁ + δ else if r = r₂ then y r₂ + σ * δ else y r
  have hy'_r₁ : y' r₁ = y r₁ + δ := by simp [y']
  have hy'_r₂ : y' r₂ = y r₂ + σ * δ := by simp [y', hr₁_lt_r₂.ne']
  have hy'_other : ∀ r : Fin s, r ≠ r₁ → r ≠ r₂ → y' r = y r :=
    fun r h1 h2 ↦ by simp [y', h1, h2]
  have hy'_r₁_in : (m₁ : ℝ) ≤ y' r₁ ∧ y' r₁ ≤ (m₁ : ℝ) + 1 := by
    rw [hy'_r₁]; rcases hσ_cases with hσ | hσ <;> simp only [δ, hσ, ↓reduceIte,
      (by norm_num : (-1 : ℝ) ≠ 1)]
    · exact ⟨by linarith [lt_min (sub_pos.mpr hm₁_hi) (sub_pos.mpr hm₂_hi)],
        by linarith [min_le_left (((m₁ : ℝ) + 1) - y r₁) (((m₂ : ℝ) + 1) - y r₂)]⟩
    · exact ⟨by linarith [lt_min (sub_pos.mpr hm₁_hi) (sub_pos.mpr hm₂_lo)],
        by linarith [min_le_left (((m₁ : ℝ) + 1) - y r₁) (y r₂ - (m₂ : ℝ))]⟩
  have hy'_r₂_in : (m₂ : ℝ) ≤ y' r₂ ∧ y' r₂ ≤ (m₂ : ℝ) + 1 := by
    rw [hy'_r₂]; rcases hσ_cases with hσ | hσ <;> simp only [δ, hσ, ↓reduceIte,
      (by norm_num : (-1 : ℝ) ≠ 1)]
    · exact ⟨by linarith [lt_min (sub_pos.mpr hm₁_hi) (sub_pos.mpr hm₂_hi)],
        by linarith [min_le_right (((m₁ : ℝ) + 1) - y r₁) (((m₂ : ℝ) + 1) - y r₂)]⟩
    · exact ⟨by linarith [min_le_right (((m₁ : ℝ) + 1) - y r₁) (y r₂ - (m₂ : ℝ))],
        by linarith [lt_min (sub_pos.mpr hm₁_hi) (sub_pos.mpr hm₂_lo)]⟩
  have hy'_hit : IsBoundedNatReal w.length (y' r₁) ∨ IsBoundedNatReal w.length (y' r₂) := by
    rcases hσ_cases with hσ | hσ
    · have hδ_eq : δ = min (((m₁ : ℝ) + 1) - y r₁) (((m₂ : ℝ) + 1) - y r₂) := by simp [δ, hσ]
      rcases min_cases (((m₁ : ℝ) + 1) - y r₁) (((m₂ : ℝ) + 1) - y r₂) with ⟨hd, _⟩ | ⟨hd, _⟩
      · left; refine ⟨m₁ + 1, hm₁_lt, ?_⟩; rw [hy'_r₁, hδ_eq, hd]; push_cast; ring
      · right; refine ⟨m₂ + 1, hm₂_lt, ?_⟩; rw [hy'_r₂, hσ, hδ_eq, hd]; push_cast; ring
    · have hne1 : σ ≠ 1 := by rw [hσ]; norm_num
      have hδ_eq : δ = min (((m₁ : ℝ) + 1) - y r₁) (y r₂ - (m₂ : ℝ)) := by simp [δ, hne1]
      rcases min_cases (((m₁ : ℝ) + 1) - y r₁) (y r₂ - (m₂ : ℝ)) with ⟨hd, _⟩ | ⟨hd, _⟩
      · left; refine ⟨m₁ + 1, hm₁_lt, ?_⟩; rw [hy'_r₁, hδ_eq, hd]; push_cast; ring
      · right; refine ⟨m₂, hm₂_lt.le, ?_⟩; rw [hy'_r₂, hσ, hδ_eq, hd]; ring
  have hm₁_lt_m₂ : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by
    have : (m₁ : ℝ) + 1 ≤ y r₂ := hsep_hi hm₁_lt hm₁_lo hm₁_hi r₂ hr₁_lt_r₂
    exact_mod_cast Nat.le_of_lt_succ (by exact_mod_cast this.trans_lt hm₂_hi : m₁ + 1 < m₂ + 1)
  refine ⟨y', fun u v huv ↦ ?_, fun r ↦ ?_, fun a ↦ ?_,
    card_nonInt_lt_of_two_shift hr₁ hr₂ hy'_other hy'_hit⟩
  · rcases eq_or_lt_of_le huv with rfl | hlt; · exact le_rfl
    · by_cases hu1 : u = r₁
      · subst hu1; by_cases hv2 : v = r₂; · subst hv2; linarith [hy'_r₁_in.2, hy'_r₂_in.1]
        · rw [hy'_other v hlt.ne' hv2]; linarith [hy'_r₁_in.2, hsep_hi hm₁_lt hm₁_lo hm₁_hi v hlt]
      · by_cases hu2 : u = r₂
        · subst hu2; rw [hy'_other v (hr₁_lt_r₂.trans hlt).ne' hlt.ne']
          linarith [hy'_r₂_in.2, hsep_hi hm₂_lt hm₂_lo hm₂_hi v hlt]
        · rw [hy'_other u hu1 hu2]; by_cases hv1 : v = r₁
          · subst hv1; linarith [hy'_r₁_in.1, hsep_lo hm₁_lt hm₁_lo hm₁_hi u hlt]
          · by_cases hv2 : v = r₂
            · subst hv2; linarith [hy'_r₂_in.1, hsep_lo hm₂_lt hm₂_lo hm₂_hi u hlt]
            · rw [hy'_other v hv1 hv2]; exact hy_mono hlt.le
  · by_cases hr1 : r = r₁
    · subst hr1; exact ⟨(Nat.cast_nonneg m₁).trans hy'_r₁_in.1,
        hy'_r₁_in.2.trans (by exact_mod_cast hm₁_lt : (m₁ : ℝ) + 1 ≤ (w.length : ℝ))⟩
    · by_cases hr2 : r = r₂
      · subst hr2; exact ⟨(Nat.cast_nonneg m₂).trans hy'_r₂_in.1,
          hy'_r₂_in.2.trans (by exact_mod_cast hm₂_lt : (m₂ : ℝ) + 1 ≤ (w.length : ℝ))⟩
      · rw [hy'_other r hr1 hr2]; exact hy_mem r
  · rw [sum_shift_two_eq (m₁ := ⟨m₁, hm₁_lt⟩) (m₂ := ⟨m₂, hm₂_lt⟩) hr₁_lt_r₂.ne hy'_r₁ hy'_r₂
      hy'_other ⟨hm₁_lo.le, hm₁_hi.le⟩ hy'_r₁_in ⟨hm₂_lo.le, hm₂_hi.le⟩ hy'_r₂_in hw_eq
      (by linear_combination δ * hσ_cancel), hy_sum a]

private lemma round_cuts_le {α : Type*} [DecidableEq α] {w : List α} :
    ∀ (n : ℕ) {s : ℕ} (y : Fin s → ℝ), (nonIntCutFinset w.length y).card ≤ n →
      Monotone y → (∀ r : Fin s, 0 ≤ y r ∧ y r ≤ (w.length : ℝ)) →
      (∀ a : α, ∑ r : Fin s, (-1 : ℝ) ^ r.val * w.cumLetterCount a (y r) =
        -(-1 : ℝ) ^ s * ((w.count a / 2 : ℕ) : ℝ)) →
      ∃ m : Fin s → ℕ, Monotone m ∧ (∀ r : Fin s, m r ≤ w.length) ∧
        ∀ a : α, ∑ r : Fin s, (-1 : ℤ) ^ r.val * ((w.take (m r)).count a : ℤ) =
          -(-1 : ℤ) ^ s * ((w.count a / 2 : ℕ) : ℤ) := by
  intro n; induction n with
  | zero =>
    intro s y hcard hy_mono _ hy_sum
    have hall : ∀ r : Fin s, IsBoundedNatReal w.length (y r) := fun r ↦ by
      by_contra hnot; have : 0 < (nonIntCutFinset w.length y).card :=
        Finset.card_pos.mpr ⟨r, mem_nonIntCutFinset.mpr hnot⟩; omega
    choose m hm_le hym using hall
    refine ⟨m, fun i j hij ↦ ?_, hm_le, fun a ↦ ?_⟩
    · exact_mod_cast (by rw [← hym i, ← hym j]; exact hy_mono hij : (m i : ℝ) ≤ (m j : ℝ))
    · have hreal := hy_sum a; set half_a : ℕ := w.count a / 2
      have hcast : (∑ r : Fin s, (-1 : ℝ) ^ r.val * w.cumLetterCount a (y r)) =
          ((∑ r : Fin s, (-1 : ℤ) ^ r.val * ((w.take (m r)).count a : ℤ) : ℤ) : ℝ) := by
        rw [Int.cast_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hym r, cumLetterCount_natCast w a (hm_le r)]; push_cast; rfl
      have hrhs : -(-1 : ℝ) ^ s * (half_a : ℝ) =
          ((-(-1 : ℤ) ^ s * (half_a : ℤ) : ℤ) : ℝ) := by push_cast; rfl
      rw [hcast, hrhs] at hreal; exact_mod_cast hreal
  | succ n ih =>
    intro s y hcard hy_mono hy_mem hy_sum
    rcases Nat.eq_zero_or_pos (nonIntCutFinset w.length y).card with h0 | hpos
    · exact ih y (by omega) hy_mono hy_mem hy_sum
    · by_cases hsame : ∃ (m : ℕ) (_ : m < w.length) (i₁ i₂ : Fin s),
          i₁ < i₂ ∧ (m : ℝ) < y i₁ ∧ y i₂ < (m : ℝ) + 1
      · obtain ⟨m, hm_lt, i₁, i₂, hi₁₂, hmi₁, hi₂m⟩ := hsame
        obtain ⟨y', hy'_mono, hy'_mem, hy'_sum, _⟩ :=
          perturb_same_interval hy_mono hy_mem hy_sum hm_lt hi₁₂ hmi₁ hi₂m
        exact ih y' (by omega) hy'_mono hy'_mem hy'_sum
      · obtain ⟨r₀, hr₀_mem⟩ := Finset.card_pos.mp hpos
        obtain ⟨y', hy'_mono, hy'_mem, hy'_sum, _⟩ :=
          perturb_distinct_intervals hy_mono hy_mem hy_sum hsame r₀
            (mem_nonIntCutFinset.mp hr₀_mem)
        exact ih y' (by omega) hy'_mono hy'_mem hy'_sum

/-- **Algebraic integrality rounding**: any nondecreasing real sequence `y : Fin s → ℝ` in
`[0, w.length]` with alternating half-count sum rounds to an integer cut sequence. -/
theorem exists_nat_cuts_of_real_cuts {α : Type*} [DecidableEq α] {w : List α}
    {s : ℕ} {y : Fin s → ℝ} (hy_mono : Monotone y)
    (hy_mem : ∀ r : Fin s, 0 ≤ y r ∧ y r ≤ (w.length : ℝ))
    (hy_sum : ∀ a : α, ∑ r : Fin s, (-1 : ℝ) ^ r.val * w.cumLetterCount a (y r) =
      -(-1 : ℝ) ^ s * ((w.count a / 2 : ℕ) : ℝ)) :
    ∃ m : Fin s → ℕ, Monotone m ∧ (∀ r : Fin s, m r ≤ w.length) ∧
      ∀ a : α, ∑ r : Fin s, (-1 : ℤ) ^ r.val * ((w.take (m r)).count a : ℤ) =
        -(-1 : ℤ) ^ s * ((w.count a / 2 : ℕ) : ℤ) :=
  round_cuts_le (nonIntCutFinset w.length y).card y le_rfl hy_mono hy_mem hy_sum

private lemma pad_nat_cuts {α : Type*} [DecidableEq α] {w : List α} (hw : w.IsEvenWord) :
    ∀ (d : ℕ) {s : ℕ} (m : Fin s → ℕ), Monotone m → (∀ r : Fin s, m r ≤ w.length) →
      (∀ a : α, ∑ r : Fin s, (-1 : ℤ) ^ r.val * ((w.take (m r)).count a : ℤ) =
        -(-1 : ℤ) ^ s * ((w.count a / 2 : ℕ) : ℤ)) →
      ∃ m' : Fin (s + d) → ℕ, Monotone m' ∧ (∀ r : Fin (s + d), m' r ≤ w.length) ∧
        ∀ a : α, ∑ r : Fin (s + d), (-1 : ℤ) ^ r.val * ((w.take (m' r)).count a : ℤ) =
          -(-1 : ℤ) ^ (s + d) * ((w.count a / 2 : ℕ) : ℤ) := by
  intro d; induction d with
  | zero => intro s m hm_mono hm_le hm_sum; exact ⟨m, hm_mono, hm_le, hm_sum⟩
  | succ d ih =>
    intro s m hm_mono hm_le hm_sum
    let m1 : Fin (s + 1) → ℕ := fun i ↦ if h : i.val < s then m ⟨i.val, h⟩ else w.length
    have hm1_mono : Monotone m1 := fun i j hij ↦ by
      dsimp only [m1]; split_ifs with hi hj hj
      · exact hm_mono hij
      · exact hm_le ⟨i.val, hi⟩
      · exact absurd (Nat.lt_of_le_of_lt hij hj) hi
      · exact le_rfl
    have hm1_le : ∀ r : Fin (s + 1), m1 r ≤ w.length := fun r ↦ by
      dsimp only [m1]
      split_ifs with hr
      · exact hm_le ⟨r.val, hr⟩
      · exact le_rfl
    have hm1_sum : ∀ a : α, ∑ r : Fin (s + 1), (-1 : ℤ) ^ r.val * ((w.take (m1 r)).count a : ℤ) =
        -(-1 : ℤ) ^ (s + 1) * ((w.count a / 2 : ℕ) : ℤ) := fun a ↦ by
      rw [Fin.sum_univ_castSucc, Finset.sum_congr rfl (fun r (_ : r ∈ Finset.univ) ↦
          show (-1 : ℤ) ^ (r.castSucc : ℕ) * ((w.take (m1 r.castSucc)).count a : ℤ) =
            (-1 : ℤ) ^ r.val * ((w.take (m r)).count a : ℤ) by simp [m1, r.isLt]),
        hm_sum a, show m1 (Fin.last s) = w.length by simp [m1], Fin.val_last, List.take_length]
      obtain ⟨half, hhalf⟩ := hw a
      have hcnt : (w.count a : ℤ) = 2 * ((w.count a / 2 : ℕ) : ℤ) := by
        rw [show w.count a / 2 = half by omega, hhalf]; push_cast; ring
      rw [hcnt, pow_succ]; ring
    obtain ⟨m', hm'_mono, hm'_le, hm'_sum⟩ := ih m1 hm1_mono hm1_le hm1_sum
    have heq : s + 1 + d = s + (d + 1) := by omega
    refine ⟨fun r ↦ m' (r.cast heq.symm), fun _ _ hij ↦ hm'_mono hij,
      fun r ↦ hm'_le (r.cast heq.symm), fun a ↦
      (Fintype.sum_equiv (Fin.castOrderIso heq.symm).toEquiv
        (fun r : Fin (s + (d +
            1)) ↦ (-1 : ℤ) ^ r.val * ((w.take (m' (r.cast heq.symm))).count a : ℤ))
        (fun r' : Fin (s + 1 + d) ↦ (-1 : ℤ) ^ r'.val * ((w.take (m' r')).count a : ℤ))
        (fun _ ↦ rfl)).trans (by rw [hm'_sum a, heq])⟩

/-- For any even word `w : List α` and `k ≥ w.toFinset.card`, there exist `k` nondecreasing integer
cut positions `0 ≤ m_0 ≤ ... ≤ m_{k-1} ≤ w.length` with alternating prefix-count sum. -/
theorem IsEvenWord.exists_nat_alternating_cuts_eq {α : Type*} [DecidableEq α] {w : List α}
    (hw : w.IsEvenWord) (k : ℕ) (hk : w.toFinset.card ≤ k) :
    ∃ m : Fin k → ℕ, Monotone m ∧ (∀ r : Fin k, m r ≤ w.length) ∧
      ∀ a : α, ∑ r : Fin k, (-1 : ℤ) ^ r.val * ((w.take (m r)).count a : ℤ) =
        -(-1 : ℤ) ^ k * ((w.count a / 2 : ℕ) : ℤ) := by
  obtain ⟨s, y, hsk, hy_mono, hy_mem, hy_sum⟩ := hw.exists_real_alternating_cuts k hk
  obtain ⟨m₀, hm₀_mono, hm₀_le, hm₀_sum⟩ := exists_nat_cuts_of_real_cuts hy_mono hy_mem hy_sum
  obtain ⟨m', hm'_mono, hm'_le, hm'_sum⟩ := pad_nat_cuts hw (k - s) m₀ hm₀_mono hm₀_le hm₀_sum
  have hadd : s + (k - s) = k := Nat.add_sub_of_le hsk
  refine ⟨fun r ↦ m' (r.cast hadd.symm), fun _ _ hij ↦ hm'_mono hij,
    fun r ↦ hm'_le (r.cast hadd.symm), fun a ↦
    (Fintype.sum_equiv (Fin.castOrderIso hadd.symm).toEquiv
      (fun r : Fin k ↦ (-1 : ℤ) ^ r.val * ((w.take (m' (r.cast hadd.symm))).count a : ℤ))
      (fun r' : Fin (s + (k - s)) ↦ (-1 : ℤ) ^ r'.val * ((w.take (m' r')).count a : ℤ))
      (fun _ ↦ rfl)).trans (by rw [hm'_sum a, hadd])⟩

end AlternatingCutRounding

/-! ### The Goldberg–West necklace splitting theorem and small-alphabet corollaries -/

section GoldbergWestTheorem

private lemma drop_take_append_drop_take {α : Type*} (w : List α) {p q r : ℕ}
    (hpq : p ≤ q) (hqr : q ≤ r) (hr : r ≤ w.length) :
    (w.take q).drop p ++ (w.take r).drop q = (w.take r).drop p := by
  let u : List α := w.take r
  have hu_take : u.take q = w.take q := by dsimp only [u]; rw [List.take_take, Nat.min_eq_left hqr]
  have hp_le : p ≤ (u.take q).length := by
    rw [List.length_take, List.length_take_of_le hr, Nat.min_eq_left hqr]; exact hpq
  calc (w.take q).drop p ++ (w.take r).drop q
      = (u.take q).drop p ++ u.drop q := by rw [hu_take]
    _ = (u.take q ++ u.drop q).drop p := (List.drop_append_of_le_length hp_le).symm
    _ = (w.take r).drop p := by rw [List.take_append_drop]

private lemma count_drop_take_int {α : Type*} [DecidableEq α] (w : List α) {p q : ℕ}
    (hpq : p ≤ q) (hq : q ≤ w.length) (a : α) : (((w.take q).drop p).count a : ℤ) =
      ((w.take q).count a : ℤ) - ((w.take p).count a : ℤ) := by
  have happ := drop_take_append_drop_take w (Nat.zero_le p) hpq hq
  simp only [List.drop_zero] at happ
  have hcnt := congrArg (fun l : List α ↦ (l.count a : ℤ)) happ
  rw [List.count_append, Nat.cast_add] at hcnt; linarith

private lemma flatten_ofFn_drop_take {α : Type*} (w : List α) :
    ∀ (n : ℕ) (b : Fin (n + 1) → ℕ), Monotone b → (∀ i : Fin (n + 1), b i ≤ w.length) →
      (List.ofFn (fun i : Fin n ↦ (w.take (b i.succ)).drop (b i.castSucc))).flatten =
        (w.take (b (Fin.last n))).drop (b 0)
  | 0, b, _, hb_le => by
    simp only [List.ofFn_zero, List.flatten_nil]
    symm; rw [← List.length_take_of_le (hb_le 0)]; exact List.drop_length
  | p + 1, b, hb_mono, hb_le => by
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
    have hinit : (fun i : Fin p ↦ (w.take (b i.castSucc.succ)).drop (b i.castSucc.castSucc)) =
        fun i : Fin p ↦
          (w.take ((b ∘ Fin.castSucc) i.succ)).drop ((b ∘ Fin.castSucc) i.castSucc) :=
      funext fun i ↦ by simp [Fin.castSucc_succ]
    rw [hinit, flatten_ofFn_drop_take w p (b ∘ Fin.castSucc)
      (fun _ _ hij ↦ hb_mono (Fin.castSucc_le_castSucc_iff.mpr hij)) (fun i ↦ hb_le i.castSucc)]
    simp only [Function.comp_apply, Fin.castSucc_zero]
    exact drop_take_append_drop_take w
      (hb_mono (Fin.zero_le _)) (hb_mono (Fin.castSucc_le_succ _)) (hb_le (Fin.last (p + 1)))

private lemma sum_filter_even_sub_odd {m : ℕ} (g : Fin m → ℕ) :
    ((∑ j : Fin m with decide (Even j.val) = true, g j : ℕ) : ℤ) -
      ((∑ j : Fin m with decide (Even j.val) = false, g j : ℕ) : ℤ) =
      ∑ j : Fin m, (-1 : ℤ) ^ j.val * (g j : ℤ) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m ↦ decide (Even j.val) =
      true)]
  simp only [Bool.not_eq_true, Nat.cast_sum]
  have h1 : (∑ x ∈ Finset.univ.filter (fun j : Fin m ↦ decide (Even j.val) = true),
      (-1 : ℤ) ^ x.val * (g x : ℤ)) =
      ∑ x ∈ Finset.univ.filter (fun j : Fin m ↦ decide (Even j.val) = true), (g x : ℤ) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [(of_decide_eq_true (Finset.mem_filter.mp hj).2).neg_one_pow, one_mul]
  have h2 : (∑ x ∈ Finset.univ.filter (fun j : Fin m ↦ decide (Even j.val) = false),
      (-1 : ℤ) ^ x.val * (g x : ℤ)) =
      -(∑ x ∈ Finset.univ.filter (fun j : Fin m ↦ decide (Even j.val) = false), (g x : ℤ)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(Nat.not_even_iff_odd.mp (of_decide_eq_false (Finset.mem_filter.mp hj).2)).neg_one_pow,
      neg_one_mul]
  rw [h1, h2, sub_eq_add_neg]

/-- **Goldberg–West necklace splitting theorem (exact `(k + 1)`-factor alternating form)**:
every even word `w : List α` with at most `k` distinct letters admits an alternating fair splitting
into `k + 1` contiguous factors. -/
theorem IsEvenWord.exists_alternating_isFairSplitting_eq {α : Type*} [DecidableEq α] {w : List α}
    (hw : w.IsEvenWord) (k : ℕ) (hk : w.toFinset.card ≤ k) :
    ∃ factors : List (List α),
      factors.length = k + 1 ∧ w.IsFairSplitting factors (fun i ↦ decide (Even i.val)) := by
  obtain ⟨m, hm_mono, hm_le, hm_sum⟩ := hw.exists_nat_alternating_cuts_eq k hk
  let b : Fin (k + 2) → ℕ :=
    fun i ↦ if i.val = 0 then 0 else if h : i.val - 1 < k then m ⟨i.val - 1, h⟩ else w.length
  have hb0 : b 0 = 0 := by simp [b]
  have hblast : b (Fin.last (k + 1)) = w.length := by simp [b]
  have hb_mid : ∀ r : Fin k, b r.succ.castSucc = m r := fun r ↦ by simp [b, r.isLt]
  have hb_le : ∀ i : Fin (k + 2), b i ≤ w.length := fun i ↦ by
    dsimp only [b]; split_ifs
    · exact Nat.zero_le _
    · exact hm_le _
    · exact le_rfl
  have hb_mono : Monotone b := fun i j hij ↦ by
    have hij' : i.val ≤ j.val := hij; dsimp only [b]; split_ifs with hi0 hik hj0 hjk hj0' hjk'
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · omega
    · exact hm_mono (by simp only [Fin.le_def]; omega)
    · exact hm_le _
    · omega
    · omega
    · exact le_rfl
  let factors : List (List α) :=
    List.ofFn (fun i : Fin (k + 1) ↦ (w.take (b i.succ)).drop (b i.castSucc))
  have hlen : factors.length = k + 1 := List.length_ofFn
  refine ⟨factors, hlen, ?_, fun a ↦ ?_⟩
  · dsimp only [factors]
    rw [flatten_ofFn_drop_take w (k + 1) b hb_mono hb_le, hb0, hblast, List.drop_zero,
      List.take_length]
  · let g : Fin (k + 1) → ℕ := fun j ↦ (factors.get (j.cast hlen.symm)).count a
    suffices hdiff : ((∑ j : Fin (k + 1) with decide (Even j.val) = true, g j : ℕ) : ℤ) -
        ((∑ j : Fin (k + 1) with decide (Even j.val) = false, g j : ℕ) : ℤ) = 0 by
      have hlin : (∑ j : Fin (k + 1) with decide (Even j.val) = true, g j) =
          (∑ j : Fin (k + 1) with decide (Even j.val) = false, g j) := by omega
      have hbij : ∀ v : Bool,
          (∑ i : Fin factors.length with decide (Even i.val) = v, (factors.get i).count a) =
          (∑ j : Fin (k + 1) with decide (Even j.val) = v, g j) := fun v ↦ by
        rw [Finset.sum_filter, Finset.sum_filter]
        exact Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun _ ↦ rfl
      rw [hbij true, hbij false, hlin]
    rw [sum_filter_even_sub_odd g]
    have hg_eq : ∀ j : Fin (k + 1), (g j : ℤ) =
        ((w.take (b j.succ)).count a : ℤ) - ((w.take (b j.castSucc)).count a : ℤ) := fun j ↦ by
      have hget : factors.get (j.cast hlen.symm) = (w.take (b j.succ)).drop (b j.castSucc) := by
        dsimp only [factors]; rw [List.get_eq_getElem, List.getElem_ofFn]; rfl
      dsimp only [g]; rw [hget]
      exact count_drop_take_int w (hb_mono (Fin.castSucc_le_succ j)) (hb_le j.succ) a
    simp_rw [hg_eq]
    rw [sum_neg_one_pow_mul_sub k (fun i ↦ ((w.take (b i)).count a : ℤ)), hb0, hblast,
      List.take_zero, List.count_nil, Nat.cast_zero, neg_zero, zero_add, List.take_length]
    have hmid_sum : (∑ r : Fin k, (-1 : ℤ) ^ r.val * ((w.take (b r.succ.castSucc)).count a : ℤ)) =
        -(-1 : ℤ) ^ k * ((w.count a / 2 : ℕ) : ℤ) := by simp_rw [hb_mid]; exact hm_sum a
    obtain ⟨half, hhalf⟩ := hw a
    have hcnt : (w.count a : ℤ) = 2 * ((w.count a / 2 : ℕ) : ℤ) := by
      rw [show w.count a / 2 = half by omega, hhalf]; push_cast; ring
    rw [hmid_sum, hcnt]; ring

/-- **Goldberg–West necklace splitting theorem (bounded factor count)**:
every even word `w : List α` admits a fair splitting into at most `w.toFinset.card + 1` factors. -/
theorem IsEvenWord.exists_isFairSplitting_le {α : Type*} [DecidableEq α] {w : List α}
    (hw : w.IsEvenWord) :
    ∃ (factors : List (List α)) (part : Fin factors.length → Bool),
      w.IsFairSplitting factors part ∧ factors.length ≤ w.toFinset.card + 1 := by
  obtain ⟨factors, hlen, hfair⟩ := hw.exists_alternating_isFairSplitting_eq w.toFinset.card le_rfl
  exact ⟨factors, fun i ↦ decide (Even i.val), hfair, hlen.le⟩

/-- **Binary three-factor necklace splitting**: every even word `w` with `w.toFinset.card ≤ 2`
decomposes as `w = x ++ v ++ y` with `(x ++ y).count a = v.count a` for all `a`. -/
theorem IsEvenWord.exists_three_factor_splitting {α : Type*} [DecidableEq α] {w : List α}
    (hw : w.IsEvenWord) (hk : w.toFinset.card ≤ 2) :
    ∃ x v y : List α, w = x ++ v ++ y ∧ ∀ a : α, (x ++ y).count a = v.count a := by
  obtain ⟨factors, hlen, hflat, hbal⟩ := hw.exists_alternating_isFairSplitting_eq 2 hk
  rcases factors with _ | ⟨x, _ | ⟨v, _ | ⟨y, _ | _⟩⟩⟩ <;> try (simp at hlen; done)
  refine ⟨x, v, y, by simpa [List.append_assoc] using hflat.symm, fun a ↦ ?_⟩
  have ha := hbal a; rw [Finset.sum_filter, Finset.sum_filter] at ha
  change (∑ i : Fin 3, if decide (Even i.val) = true then ([x, v, y].get i).count a else 0) =
    (∑ i : Fin 3, if decide (Even i.val) = false then ([x, v, y].get i).count a else 0) at ha
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at ha; simpa [List.count_append] using ha

/-- **Ternary four-factor necklace splitting**: every even word `w` with `w.toFinset.card ≤ 3`
decomposes as `w = x ++ y ++ z ++ t` with `(x ++ z).count a = (y ++ t).count a` for all `a`. -/
theorem IsEvenWord.exists_four_factor_splitting {α : Type*} [DecidableEq α] {w : List α}
    (hw : w.IsEvenWord) (hk : w.toFinset.card ≤ 3) :
    ∃ x y z t : List α,
      w = x ++ y ++ z ++ t ∧ ∀ a : α, (x ++ z).count a = (y ++ t).count a := by
  obtain ⟨factors, hlen, hflat, hbal⟩ := hw.exists_alternating_isFairSplitting_eq 3 hk
  rcases factors with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨t, _ | _⟩⟩⟩⟩ <;> try (simp at hlen; done)
  refine ⟨x, y, z, t, by simpa [List.append_assoc] using hflat.symm, fun a ↦ ?_⟩
  have ha := hbal a; rw [Finset.sum_filter, Finset.sum_filter] at ha
  change (∑ i : Fin 4, if decide (Even i.val) = true then ([x, y, z, t].get i).count a else 0) =
    (∑ i : Fin 4, if decide (Even i.val) = false then ([x, y, z, t].get i).count a else 0) at ha
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at ha
  rw [show decide (Even (0 : Fin 4).val) = true from rfl,
    show decide (Even (1 : Fin 4).val) = false from rfl,
    show decide (Even (2 : Fin 4).val) = true from rfl,
    show decide (Even (3 : Fin 4).val) = false from rfl] at ha
  simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, add_zero, zero_add] at ha
  simpa [List.count_append] using ha

end GoldbergWestTheorem

/-! ### Sharpness of the `k + 1` factor bound on paired words -/

section PairedWordSharpness

/-- `pairedWord k` is `0 0 1 1 ... (k - 1) (k - 1)` over `Fin k`. -/
def pairedWord (k : ℕ) : List (Fin k) := (List.finRange k).flatMap (fun c ↦ [c, c])

/-- Defining equation for `List.pairedWord`. -/
theorem pairedWord_def (k : ℕ) : pairedWord k = (List.finRange k).flatMap (fun c ↦ [c, c]) := rfl

private lemma length_flatMap_pair {α : Type*} (l : List α) :
    (l.flatMap (fun c ↦ [c, c])).length = 2 * l.length := by
  induction l with | nil => simp | cons x xs ih => simp [List.flatMap_cons, ih]; omega

/-- `pairedWord k` has length `2 * k`. -/
@[simp]
theorem length_pairedWord (k : ℕ) : (pairedWord k).length = 2 * k := by
  rw [pairedWord_def, length_flatMap_pair, List.length_finRange]

private lemma count_flatMap_pair {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    (l.flatMap (fun c ↦ [c, c])).count a = 2 * l.count a := by
  induction l with | nil => simp | cons x xs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.count_cons, ih]
    by_cases h : x == a
    · simp [h]; omega
    · simp [h]

/-- Every letter `c : Fin k` occurs twice in `pairedWord k`. -/
@[simp] theorem count_pairedWord {k : ℕ} (c : Fin k) : (pairedWord k).count c = 2 := by
  rw [pairedWord_def, count_flatMap_pair,
    List.count_eq_one_of_mem (List.nodup_finRange k) (List.mem_finRange c)]

/-- `pairedWord k` is an even word for every `k : ℕ`. -/
theorem isEvenWord_pairedWord (k : ℕ) : (pairedWord k).IsEvenWord :=
  fun c ↦ by rw [count_pairedWord c]; exact ⟨1, rfl⟩

/-- `(pairedWord k).toFinset.card = k`. -/
@[simp] theorem card_toFinset_pairedWord (k : ℕ) : (pairedWord k).toFinset.card = k := by
  have huniv : (pairedWord k).toFinset = Finset.univ := by
    ext c; simp only [List.mem_toFinset, Finset.mem_univ, iff_true, ← List.count_pos_iff,
      count_pairedWord]; omega
  rw [huniv, Finset.card_univ, Fintype.card_fin]

private lemma getElem_flatMap_pair {α : Type*} :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length),
      (l.flatMap (fun c ↦ [c, c]))[2 * i]'(by rw [length_flatMap_pair]; omega) = l[i] ∧
      (l.flatMap (fun c ↦ [c, c]))[2 * i + 1]'(by rw [length_flatMap_pair]; omega) = l[i]
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _ => ⟨rfl, rfl⟩
  | _ :: xs, j + 1, hi => by
    obtain ⟨h0, h1⟩ := getElem_flatMap_pair xs j (Nat.lt_of_succ_lt_succ hi)
    exact ⟨by simp only [List.flatMap_cons, List.cons_append, List.nil_append,
      show 2 * (j + 1) = (2 * j + 1) + 1 by omega, List.getElem_cons_succ, h0],
      by simp only [List.flatMap_cons, List.cons_append, List.nil_append,
        show 2 * (j + 1) + 1 = (2 * j + 1 + 1) + 1 by omega, List.getElem_cons_succ, h1]⟩

private lemma two_le_count_of_two_indices {α : Type*} [DecidableEq α] (v : List α)
    {p₁ p₂ : ℕ} (hp : p₁ < p₂) (hp₂ : p₂ < v.length) {a : α}
    (h₁ : v[p₁]'(hp.trans hp₂) = a) (h₂ : v[p₂]'hp₂ = a) : 2 ≤ v.count a := by
  have hv : v = v.take (p₁ + 1) ++ v.drop (p₁ + 1) := (List.take_append_drop (p₁ + 1) v).symm
  have hmem₁ : a ∈ v.take (p₁ + 1) :=
    (by rw [List.getElem_take, h₁] : (v.take (p₁ + 1))[p₁]'(by rw [List.length_take]; omega) = a) ▸
      List.getElem_mem _
  have hmem₂ : a ∈ v.drop (p₁ + 1) := by
    have hidx : (v.drop (p₁ + 1))[p₂ - (p₁ + 1)]'(by rw [List.length_drop]; omega) = a := by
      rw [List.getElem_drop]; simpa [show p₁ + 1 + (p₂ - (p₁ + 1)) = p₂ by omega] using h₂
    exact hidx ▸ List.getElem_mem _
  rw [hv, List.count_append]
  have hc₁ : 1 ≤ (v.take (p₁ + 1)).count a := List.count_pos_iff.mpr hmem₁
  have hc₂ : 1 ≤ (v.drop (p₁ + 1)).count a := List.count_pos_iff.mpr hmem₂
  omega

/-- Every nonempty fair splitting `(factors, part)` of `pairedWord k` has `≥ k + 1` factors. -/
theorem le_length_of_isFairSplitting_pairedWord_of_ne_nil {k : ℕ}
    {factors : List (List (Fin k))} {part : Fin factors.length → Bool}
    (h : (pairedWord k).IsFairSplitting factors part) (hne : factors ≠ []) :
    k + 1 ≤ factors.length := by
  have hm_pos : 0 < factors.length := List.length_pos_of_ne_nil hne
  let d : ℕ := factors.length - 1; have hm_eq : factors.length = d + 1 := by omega
  have hcnt_le_one : ∀ (i : Fin factors.length) (c : Fin k), (factors.get i).count c ≤ 1 := by
    intro i c; have h2 := h.two_mul_sum_count_true c; rw [count_pairedWord c] at h2
    have htrue : (∑ j : Fin factors.length with part j = true, (factors.get j).count c) = 1 :=
      by omega
    have hfalse : (∑ j : Fin factors.length with part j = false, (factors.get j).count c) = 1 :=
      (h.count_true_eq_count_false c).symm.trans htrue
    have hle_part : ∀ v : Bool, part i = v → (factors.get i).count c ≤
        ∑ j : Fin factors.length with part j = v, (factors.get j).count c := fun v hv ↦
      Finset.single_le_sum (s := Finset.univ.filter (fun j : Fin factors.length ↦ part j = v))
        (f := fun j : Fin factors.length ↦ (factors.get j).count c)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv⟩)
    cases hp : part i
    · have := hle_part false hp; omega
    · have := hle_part true hp; omega
  let Q : ℕ → ℕ := fun r ↦ (factors.take r).flatten.length
  have hQ_end : Q factors.length = 2 * k := by
    dsimp only [Q]; rw [List.take_length, h.flatten_eq, length_pairedWord]
  have hQ_succ : ∀ i : ℕ, (hi : i < factors.length) →
      Q (i + 1) = Q i + (factors[i]'hi).length := fun i hi ↦ by
    dsimp only [Q]; rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
      List.flatten_append, List.length_append, List.flatten_singleton]
  have hQ_mono : Monotone Q := fun a b hab ↦ by
    dsimp only [Q]
    have hsplit : factors.take b = factors.take a ++ (factors.take b).drop a := by
      conv_lhs => rw [← List.take_append_drop a (factors.take b)]
      rw [List.take_take, Nat.min_eq_left hab]
    rw [hsplit, List.flatten_append, List.length_append]; omega
  have hex_boundary : ∀ c : Fin k, ∃ j : Fin d, Q (j.val + 1) = 2 * c.val + 1 := fun c ↦ by
    let S := Finset.univ.filter (fun r : Fin (factors.length + 1) ↦ Q r.val ≤ 2 * c.val)
    let rmax := S.max' ⟨0, by simp [S, Q]⟩
    have hrmax_le : Q rmax.val ≤ 2 * c.val := (Finset.mem_filter.mp (Finset.max'_mem S _)).2
    have hrmax_lt_len : rmax.val < factors.length := by
      by_contra hge; rw [show rmax.val = factors.length by omega, hQ_end] at hrmax_le; omega
    let rnext : Fin (factors.length + 1) := ⟨rmax.val + 1, by omega⟩
    have hrnext_not : rnext ∉ S := fun hmem ↦ by
      have hle := Finset.le_max' S rnext hmem; rw [Fin.le_def] at hle; dsimp [rnext] at hle; omega
    have hgt : 2 * c.val < Q (rmax.val + 1) := not_le.mp (by simpa [S, rnext] using hrnext_not)
    have hQ_eq : Q (rmax.val + 1) = 2 * c.val + 1 := by
      by_contra hne_odd; have hge2 : 2 * c.val + 2 ≤ Q (rmax.val + 1) := by omega
      have hsucc_eq : Q (rmax.val + 1) = Q rmax.val + factors[rmax.val].length :=
        hQ_succ rmax.val hrmax_lt_len
      have hQ_le_2k : Q rmax.val + factors[rmax.val].length ≤ 2 * k := by
        rw [← hsucc_eq]; exact hQ_end ▸ hQ_mono (Nat.succ_le_of_lt hrmax_lt_len)
      have hdecomp : pairedWord k = (factors.take rmax.val).flatten ++ factors[rmax.val] ++
          (factors.drop (rmax.val + 1)).flatten := by
        conv_lhs => rw [← h.flatten_eq, ← List.take_append_drop rmax.val factors,
          List.drop_eq_getElem_cons hrmax_lt_len]
        rw [List.flatten_append, List.flatten_cons, List.append_assoc]
      have hget_at : ∀ (p : ℕ) (hp1 : Q rmax.val ≤
          p) (hp2 : p < Q rmax.val + factors[rmax.val].length),
          factors[rmax.val][p - Q rmax.val]'(by omega) =
            (pairedWord k)[p]'(by rw [length_pairedWord]; omega) := fun p hp1 hp2 ↦ by
        have hlen1 : ((factors.take rmax.val).flatten).length = Q rmax.val := rfl
        have hlen2 : ((factors.take rmax.val).flatten ++ factors[rmax.val]).length =
            Q rmax.val + factors[rmax.val].length := by simp [hlen1]
        have hget_de : (pairedWord k)[p]'(by rw [length_pairedWord]; omega) =
            ((factors.take rmax.val).flatten ++ factors[rmax.val] ++
              (factors.drop (rmax.val + 1)).flatten)[p]'(by
                rw [← hdecomp, length_pairedWord]; omega) := by congr 1
        rw [hget_de, List.getElem_append_left (by rw [hlen2]; exact hp2),
          List.getElem_append_right (by rw [hlen1]; exact hp1)]
      obtain ⟨heven, hodd⟩ := getElem_flatMap_pair (List.finRange k) c.val (by simp [c.isLt])
      simp only [← pairedWord_def, List.getElem_finRange] at heven hodd
      have hp1 : factors[rmax.val][2 * c.val - Q rmax.val]'(by omega) = c := by
        rw [hget_at (2 * c.val) hrmax_le (by omega), heven]; exact Fin.ext rfl
      have hp2 : factors[rmax.val][2 * c.val + 1 - Q rmax.val]'(by omega) = c := by
        rw [hget_at (2 * c.val + 1) (by omega) (by omega), hodd]; exact Fin.ext rfl
      have h2le : 2 ≤ factors[rmax.val].count c :=
        two_le_count_of_two_indices factors[rmax.val] (by omega) (by omega) hp1 hp2
      have h1le := hcnt_le_one ⟨rmax.val, hrmax_lt_len⟩ c
      simp only [List.get_eq_getElem] at h1le; omega
    have hrmax_lt_d : rmax.val < d := by
      by_contra hge_d; rw [show rmax.val + 1 = factors.length by omega, hQ_end] at hQ_eq; omega
    exact ⟨⟨rmax.val, hrmax_lt_d⟩, hQ_eq⟩
  choose f hf using hex_boundary
  have hk_le_d : k ≤ d := by
    simpa using Fintype.card_le_of_injective f fun c₁ c₂ heq ↦ by
      have h1 := hf c₁; have h2 := hf c₂; rw [heq] at h1; exact Fin.ext (by omega)
  omega

/-- For `0 < k`, every fair splitting `(factors, part)` of `pairedWord k` has `≥ k + 1` factors. -/
theorem le_length_of_isFairSplitting_pairedWord {k : ℕ} (hk : 0 < k)
    {factors : List (List (Fin k))} {part : Fin factors.length → Bool}
    (h : (pairedWord k).IsFairSplitting factors part) : k + 1 ≤ factors.length :=
  le_length_of_isFairSplitting_pairedWord_of_ne_nil h fun hnil ↦ by
    have hlen := congrArg List.length (hnil ▸ h.flatten_eq)
    simp only [List.flatten_nil, List.length_nil, length_pairedWord] at hlen; omega

/-- **Sharpness of Goldberg–West**: `pairedWord k` (`0 < k`) admits no `< k + 1` fair splitting. -/
theorem not_exists_isFairSplitting_pairedWord_lt {k : ℕ} (hk : 0 < k) :
    ¬ ∃ (factors : List (List (Fin k))) (part : Fin factors.length → Bool),
      (pairedWord k).IsFairSplitting factors part ∧ factors.length < k + 1 :=
  fun ⟨_, _, hfair, hlt⟩ ↦ (le_length_of_isFairSplitting_pairedWord hk hfair).not_gt hlt

end PairedWordSharpness

end List
