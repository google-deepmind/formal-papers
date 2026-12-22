module

public import PaperLib.Combinatorics.Words.PatternOccurrence
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.FunLike.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.OfMap
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Sort
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-!
# Ascent Sequences, Run-Length Compression, and Word Pattern Avoidance

This module develops the combinatorial theory of ascents on words, positive run-length expansion
and stutter invariance, $210$-avoidance (and its equivalence with canonical word pattern avoidance
`List.AvoidsWordPattern`), ascent sequences, and primitive ascent sequences under standard Lean
axioms, following Bousquet-Mélou, Claesson, Dukes, and Kitaev (2010) and Duncan and Steingrímsson
(2011).

## Main declarations

- `List.ascentCount`, `List.ascentCount_append_cons`, `List.ascentCount_append_singleton`,
  `List.ascentCount_take_succ`, `List.ascentCount_take_add_two`, `List.ascentCount_take_le`,
  `List.ascentCount_le_pred_length`, `List.ascentCount_eq_pred_length_iff_sortedLT`,
  `List.ascentCount_take_eq_add_drop`, `List.ascentCount_take_sub_le`.
- `List.expandRunList`, `List.ascentCount_expandRunList`, `Combinatorics.expandRunsFin`,
  `Combinatorics.ascentCount_expandRunsFin`, `Combinatorics.ascentCount_take_expandRunsFin`.
- `List.Avoids210`, `List.avoidsWordPattern_twoOneZero_iff_avoids210`, `List.Avoids210.sublist`,
  `Combinatorics.avoids210_expandRunsFin_iff`.
- `List.IsAscentSequence`, `List.IsAscentSequence.getElem_le_ascentCount_take_succ`,
  `List.IsPrimitiveAscentSequence`, `List.IsPrimitiveAscentSequence.getElem_zero`,
  `List.IsPrimitiveAscentSequence.getElem_one`,
  `Combinatorics.isAscentSequence_expandRunsFin_iff`.
- `Combinatorics.AscentSequence`, `Combinatorics.PrimitiveAscentSequence`,
  `Combinatorics.ascentSequenceRunEquiv`, `Combinatorics.avoids210_ascentSequenceRunEquiv_iff`,
  `Combinatorics.card_ascentSequence_zero`, `Combinatorics.card_ascentSequence_one`,
  `Combinatorics.card_ascentSequence_two`, `Combinatorics.card_ascentSequence_three`,
  `Combinatorics.isAscentSequence_witness_not_avoids210`.

## References

* Sherry H. F. Yan, *Ascent sequences and 3-nonnesting set partitions*, arXiv:1208.1915 (2012)
  (source licensed under CC BY 3.0).
-/

public section

namespace List

/-! ### Ascents on general lists -/

section AscentCount

variable {α : Type*} [LT α] [DecidableLT α]

/-- Number of adjacent strict ascents `w[i] < w[i + 1]` in a list `w`. -/
def ascentCount : List α → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: xs => (if a < b then 1 else 0) + ascentCount (b :: xs)

/-- One-step recursive unfolding of `List.ascentCount`. -/
theorem ascentCount_def (w : List α) :
    w.ascentCount =
      match w with
      | [] => 0
      | [_] => 0
      | a :: b :: xs => (if a < b then 1 else 0) + (b :: xs).ascentCount := by
  rcases w with _ | ⟨a, _ | ⟨b, xs⟩⟩ <;> rfl

/-- The empty list has `0` ascents. -/
@[simp]
theorem ascentCount_nil : ([] : List α).ascentCount = 0 := by rfl

/-- A singleton list has `0` ascents. -/
@[simp]
theorem ascentCount_singleton (a : α) : [a].ascentCount = 0 := by rfl

/-- Recursive step for `List.ascentCount` on a list of length at least `2`. -/
@[simp]
theorem ascentCount_cons_cons (a b : α) (xs : List α) :
    (a :: b :: xs).ascentCount = (if a < b then 1 else 0) + (b :: xs).ascentCount := by rfl

/-- Splitting `ascentCount` across an overlapping pivot element `x`. -/
theorem ascentCount_append_cons (l₁ : List α) (x : α) (l₂ : List α) :
    (l₁ ++ x :: l₂).ascentCount = (l₁ ++ [x]).ascentCount + (x :: l₂).ascentCount := by
  induction l₁ with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b ys =>
      have ih' := ih
      simp only [cons_append, ascentCount_cons_cons] at ih' ⊢
      omega

/-- Appending a single element increments `ascentCount` by `1` iff the previous last element is
strictly smaller than `x`. -/
theorem ascentCount_append_singleton {w : List α} (x : α) (h : w ≠ []) :
    (w ++ [x]).ascentCount = w.ascentCount + if w.getLast h < x then 1 else 0 := by
  induction w with
  | nil => contradiction
  | cons a xs ih =>
    cases xs with
    | nil =>
      simp only [singleton_append, ascentCount_cons_cons, ascentCount_singleton,
        getLast_singleton, Nat.add_zero, Nat.zero_add]
      rfl
    | cons b ys =>
      have hne : b :: ys ≠ [] := cons_ne_nil b ys
      have ih' := ih hne
      simp only [cons_append, ascentCount_cons_cons, getLast_cons hne] at ih' ⊢
      omega

/-- Taking `0` elements yields `ascentCount = 0`. -/
theorem ascentCount_take_zero (w : List α) : (w.take 0).ascentCount = 0 := by
  simp

/-- Taking `1` element yields `ascentCount = 0`. -/
@[simp]
theorem ascentCount_take_one (w : List α) : (w.take 1).ascentCount = 0 := by
  cases w <;> simp

/-- Step recurrence for `ascentCount` on prefixes `w.take (i + 1)` when `0 < i < w.length`. -/
theorem ascentCount_take_succ {w : List α} {i : ℕ} (h0 : 0 < i) (hi : i < w.length) :
    (w.take (i + 1)).ascentCount =
      (w.take i).ascentCount + if w[i - 1] < w[i] then 1 else 0 := by
  have htake : w.take (i + 1) = w.take i ++ [w[i]] := take_succ_eq_append_getElem hi
  have hne : w.take i ≠ [] := by
    intro hempty
    have hlen := congrArg length hempty
    simp only [length_take, length_nil] at hlen
    omega
  have hlast : (w.take i).getLast hne = w[i - 1] := by
    rw [getLast_eq_getElem]
    simp only [length_take, Nat.min_eq_left (Nat.le_of_lt hi), getElem_take]
  rw [htake, ascentCount_append_singleton w[i] hne, hlast]

/-- Step recurrence for `ascentCount` on prefixes `w.take (i + 2)` when `i + 1 < w.length`. -/
theorem ascentCount_take_add_two {w : List α} {i : ℕ} (hi : i + 1 < w.length) :
    (w.take (i + 2)).ascentCount =
      (w.take (i + 1)).ascentCount + if w[i] < w[i + 1] then 1 else 0 :=
  ascentCount_take_succ (Nat.succ_pos i) hi

/-- Extending a prefix by one position increases `ascentCount` by at most `1`. -/
theorem ascentCount_take_succ_le (w : List α) (i : ℕ) :
    (w.take (i + 1)).ascentCount ≤ (w.take i).ascentCount + 1 := by
  by_cases hi : i < w.length
  · cases i with
    | zero => simp
    | succ j =>
      rw [ascentCount_take_add_two hi]
      split_ifs <;> omega
  · rw [take_of_length_le (by omega), take_of_length_le (Nat.not_lt.mp hi)]
    omega

/-- Prefix monotonicity of `List.ascentCount`. -/
theorem ascentCount_take_mono {w : List α} {i j : ℕ} (hij : i ≤ j) :
    (w.take i).ascentCount ≤ (w.take j).ascentCount := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij
    exact le_rfl
  | succ k ih =>
    rcases Nat.of_le_succ hij with hik | rfl
    · refine (ih hik).trans ?_
      by_cases hk : k < w.length
      · cases k with
        | zero => simp
        | succ m =>
          rw [ascentCount_take_add_two hk]
          omega
      · rw [take_of_length_le (by omega), take_of_length_le (by omega)]
    · exact le_rfl

/-- Taking a prefix never increases `List.ascentCount`. -/
theorem ascentCount_take_le (w : List α) (i : ℕ) :
    (w.take i).ascentCount ≤ w.ascentCount := by
  have h := ascentCount_take_mono (w := w) (Nat.le_max_left i w.length)
  rwa [take_of_length_le (Nat.le_max_right i w.length)] at h

/-- A list of length `n` has at most `n - 1` ascents. -/
theorem ascentCount_le_pred_length (w : List α) : w.ascentCount ≤ w.length - 1 := by
  induction w with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b ys =>
      simp only [length_cons] at ih ⊢
      rw [ascentCount_cons_cons]
      split_ifs <;> omega

/-- Exact prefix-drop splitting of `ascentCount` over an overlapping boundary index `i`. -/
theorem ascentCount_take_eq_add_drop {w : List α} {i j : ℕ} (hij : i + 1 ≤ j)
    (hj : j ≤ w.length) :
    (w.take j).ascentCount =
      (w.take (i + 1)).ascentCount + ((w.take j).drop i).ascentCount := by
  let u := w.take j
  have hu_len : u.length = j := length_take_of_le hj
  have hi_u : i < u.length := by omega
  have hdrop : u[i] :: u.drop (i + 1) = u.drop i := cons_getElem_drop_succ (h := hi_u)
  have hsplit : u = u.take i ++ u[i] :: u.drop (i + 1) := by
    rw [hdrop, take_append_drop]
  have htake1 : u.take i ++ [u[i]] = w.take (i + 1) := by
    rw [← take_succ_eq_append_getElem hi_u]
    simp [u, take_take, Nat.min_eq_left hij]
  calc
    (w.take j).ascentCount = (u.take i ++ u[i] :: u.drop (i + 1)).ascentCount :=
      congrArg ascentCount hsplit
    _ = (u.take i ++ [u[i]]).ascentCount + (u[i] :: u.drop (i + 1)).ascentCount :=
      ascentCount_append_cons _ _ _
    _ = (w.take (i + 1)).ascentCount + ((w.take j).drop i).ascentCount := by
      rw [htake1, hdrop]

/-- Subinterval increment bound for `ascentCount` on prefixes. -/
theorem ascentCount_take_sub_le (w : List α) {i j : ℕ} (hij : i ≤ j) :
    (w.take j).ascentCount - (w.take i).ascentCount ≤ j - i := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij
    simp
  | succ k ih =>
    rcases Nat.of_le_succ hij with hik | rfl
    · have h1 := ih hik
      have h2 := ascentCount_take_succ_le w k
      omega
    · simp

end AscentCount

/-- A nonempty list achieves the maximum possible ascent count `w.length - 1` if and only if it is
strictly increasing (`List.SortedLT`). -/
theorem ascentCount_eq_pred_length_iff_sortedLT {α : Type*} [Preorder α] [DecidableLT α]
    {w : List α} (hw : w ≠ []) :
    w.ascentCount = w.length - 1 ↔ w.SortedLT := by
  rw [sortedLT_iff_isChain]
  induction w with
  | nil => contradiction
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b ys =>
      have hne : b :: ys ≠ [] := cons_ne_nil b ys
      have hbound : (b :: ys).ascentCount ≤ ys.length := by
        simpa using ascentCount_le_pred_length (b :: ys)
      rw [ascentCount_cons_cons, isChain_cons_cons, ← ih hne]
      simp only [length_cons, Nat.add_sub_cancel]
      split_ifs with hab
      · exact ⟨fun h ↦ ⟨hab, by omega⟩, fun ⟨_, h⟩ ↦ by omega⟩
      · exact ⟨fun h ↦ by omega, fun ⟨hab', _⟩ ↦ (hab hab').elim⟩

/-! ### Run-length expansion on lists -/

/-- Run-length expansion repeating each element of `xs` according to the corresponding
multiplicity in `cs`. -/
def expandRunList {α : Type*} (xs : List α) (cs : List ℕ) : List α :=
  (xs.zipWith (fun x c ↦ List.replicate c x) cs).flatten

/-- Definitional unfolding of `List.expandRunList`. -/
theorem expandRunList_def {α : Type*} (xs : List α) (cs : List ℕ) :
    expandRunList xs cs = (xs.zipWith (fun x c ↦ List.replicate c x) cs).flatten := by
  rfl

/-- Expanding an empty list yields `[]`. -/
@[simp]
theorem expandRunList_nil_left {α : Type*} (cs : List ℕ) :
    expandRunList ([] : List α) cs = [] := by
  rfl

/-- Expanding with empty multiplicities yields `[]`. -/
@[simp]
theorem expandRunList_nil_right {α : Type*} (xs : List α) :
    expandRunList xs [] = [] := by
  cases xs <;> rfl

/-- Recursive step for `List.expandRunList` on nonempty value and multiplicity lists. -/
@[simp]
theorem expandRunList_cons_cons {α : Type*} (x : α) (xs : List α) (c : ℕ) (cs : List ℕ) :
    expandRunList (x :: xs) (c :: cs) = List.replicate c x ++ expandRunList xs cs := by
  rfl

private theorem length_expandRunList {α : Type*} {xs : List α} {cs : List ℕ}
    (hlen : xs.length = cs.length) :
    (expandRunList xs cs).length = cs.sum := by
  induction xs generalizing cs with
  | nil => cases cs <;> simp_all
  | cons a xs ih =>
    cases cs with
    | nil => simp at hlen
    | cons c cs =>
      simp only [length_cons, Nat.add_right_cancel_iff] at hlen
      simp [ih hlen]

private theorem ascentCount_replicate_succ_append {α : Type*} [Preorder α] [DecidableLT α]
    (m : ℕ) (a : α) (ys : List α) :
    (List.replicate (m + 1) a ++ ys).ascentCount = (a :: ys).ascentCount := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have hrep : List.replicate (k + 2) a ++ ys = a :: (List.replicate (k + 1) a ++ ys) := rfl
    have hrep' : List.replicate (k + 1) a ++ ys = a :: (List.replicate k a ++ ys) := rfl
    have hlt : (if a < a then 1 else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ (lt_irrefl a h).elim
    rw [hrep, hrep', ascentCount_cons_cons, hlt, Nat.zero_add, ← hrep', ih]

/-- Stutter invariance of `List.ascentCount`: repeating each entry of `xs` a positive number of
times leaves `ascentCount` unchanged. -/
theorem ascentCount_expandRunList {α : Type*} [Preorder α] [DecidableLT α] {xs : List α}
    {cs : List ℕ} (hlen : xs.length = cs.length) (hpos : ∀ c ∈ cs, 1 ≤ c) :
    (expandRunList xs cs).ascentCount = xs.ascentCount := by
  induction xs generalizing cs with
  | nil => simp
  | cons a xs ih =>
    cases cs with
    | nil => simp at hlen
    | cons c cs =>
      simp only [length_cons, Nat.add_right_cancel_iff] at hlen
      have hcs : ∀ d ∈ cs, 1 ≤ d := fun d hd ↦ hpos d (mem_cons_of_mem c hd)
      obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by have := hpos c mem_cons_self; omega⟩
      rw [expandRunList_cons_cons, ascentCount_replicate_succ_append]
      cases xs with
      | nil => cases cs <;> simp_all
      | cons b ys =>
        cases cs with
        | nil => simp at hlen
        | cons d ds =>
          obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by have := hcs d mem_cons_self; omega⟩
          have hexp :
              expandRunList (b :: ys) ((k + 1) :: ds) =
                b :: (List.replicate k b ++ expandRunList ys ds) := rfl
          rw [hexp, ascentCount_cons_cons, ← hexp, ih hlen hcs, ascentCount_cons_cons]

private theorem take_expandRunList_sum_take_add {α : Type*} {xs : List α} {cs : List ℕ}
    {m r : ℕ} (hlen : xs.length = cs.length) (hm : m < cs.length) (hr : r ≤ cs[m]) :
    (expandRunList xs cs).take ((cs.take m).sum + r) =
      expandRunList (xs.take (m + 1)) (cs.take m ++ [r]) := by
  induction m generalizing xs cs with
  | zero =>
    cases xs with
    | nil => simp [← hlen] at hm
    | cons a xs =>
      cases cs with
      | nil => simp at hm
      | cons d cs =>
        simp only [getElem_cons_zero] at hr
        simp only [take_zero, sum_nil, Nat.zero_add, expandRunList_cons_cons]
        rw [take_append_of_le_length (by rw [length_replicate]; exact hr), take_replicate,
          Nat.min_eq_left hr]
        simp
  | succ k ih =>
    cases xs with
    | nil => simp [← hlen] at hm
    | cons a xs =>
      cases cs with
      | nil => simp at hm
      | cons d cs =>
        simp only [length_cons, Nat.add_right_cancel_iff] at hlen
        simp only [length_cons, Nat.add_lt_add_iff_right] at hm
        simp only [getElem_cons_succ] at hr
        simp only [take_succ_cons, sum_cons, expandRunList_cons_cons, cons_append]
        rw [Nat.add_assoc, List.take_append]
        simp [ih hlen hm hr]

private theorem getElem_expandRunList_sum_take_add {α : Type*} {xs : List α} {cs : List ℕ}
    {m q : ℕ} (hlen : xs.length = cs.length) (hm : m < cs.length) (hq : q < cs[m]) :
    ∃ hp : (cs.take m).sum + q < (expandRunList xs cs).length,
      (expandRunList xs cs)[(cs.take m).sum + q]'hp = xs[m]'(hm.trans_eq hlen.symm) := by
  induction m generalizing xs cs with
  | zero =>
    cases xs with
    | nil => simp [← hlen] at hm
    | cons a xs =>
      cases cs with
      | nil => simp at hm
      | cons d cs =>
        simp only [getElem_cons_zero] at hq
        have hp : q < (expandRunList (a :: xs) (d :: cs)).length := by
          rw [expandRunList_cons_cons, length_append, length_replicate]; omega
        refine ⟨by simpa using hp, ?_⟩
        simp only [take_zero, sum_nil, Nat.zero_add, expandRunList_cons_cons, getElem_cons_zero]
        rw [getElem_append_left (by rw [length_replicate]; exact hq), getElem_replicate]
  | succ k ih =>
    cases xs with
    | nil => simp [← hlen] at hm
    | cons a xs =>
      cases cs with
      | nil => simp at hm
      | cons d cs =>
        simp only [length_cons, Nat.add_right_cancel_iff] at hlen
        simp only [length_cons, Nat.add_lt_add_iff_right] at hm
        simp only [getElem_cons_succ] at hq
        obtain ⟨hp', heq⟩ := ih hlen hm hq
        have hp : (d + (cs.take k).sum) + q < (expandRunList (a :: xs) (d :: cs)).length := by
          rw [expandRunList_cons_cons, length_append, length_replicate]; omega
        refine ⟨by simpa [Nat.add_assoc] using hp, ?_⟩
        simp only [take_succ_cons, sum_cons, expandRunList_cons_cons, getElem_cons_succ]
        rw [getElem_append_right (by rw [length_replicate]; omega)]
        convert heq using 2
        rw [length_replicate]; omega

private theorem exists_run_offset_of_lt_length_expandRunList {α : Type*} {xs : List α}
    {cs : List ℕ} {p : ℕ} (hlen : xs.length = cs.length) (hp : p < (expandRunList xs cs).length) :
    ∃ (m : ℕ) (hm : m < cs.length) (q : ℕ), q < cs[m] ∧ p = (cs.take m).sum + q := by
  induction xs generalizing cs p with
  | nil => simp at hp
  | cons a xs ih =>
    cases cs with
    | nil => simp at hlen
    | cons d cs =>
      simp only [length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [expandRunList_cons_cons, length_append, length_replicate] at hp
      by_cases hpd : p < d
      · exact ⟨0, Nat.zero_lt_succ _, p, hpd, by simp⟩
      · obtain ⟨m, hm, q, hq, heq⟩ := ih hlen (p := p - d) (by omega)
        refine ⟨m + 1, Nat.succ_lt_succ hm, q, hq, ?_⟩
        simp only [take_succ_cons, sum_cons]; omega

/-! ### `210`-avoidance and equivalence with `List.AvoidsWordPattern` -/

/-- Three-index $210$-avoidance: `w` has no indices `i < j < k` with `w[k] < w[j] < w[i]`. -/
def Avoids210 {α : Type*} [Preorder α] (w : List α) : Prop :=
  ¬ ∃ (i j k : ℕ) (hi : i < w.length) (hj : j < w.length) (hk : k < w.length),
      i < j ∧ j < k ∧ w[k] < w[j] ∧ w[j] < w[i]

/-- Definitional unfolding of `List.Avoids210`. -/
theorem avoids210_def {α : Type*} [Preorder α] (w : List α) :
    w.Avoids210 =
      ¬ ∃ (i j k : ℕ) (hi : i < w.length) (hj : j < w.length) (hk : k < w.length),
          i < j ∧ j < k ∧ w[k] < w[j] ∧ w[j] < w[i] := by
  rfl

/-- Universal-quantifier reformulation of `List.Avoids210`. -/
theorem avoids210_iff_forall {α : Type*} [Preorder α] (w : List α) :
    w.Avoids210 ↔
      ∀ (i j k : ℕ) (hi : i < w.length) (hj : j < w.length) (hk : k < w.length),
        i < j → j < k → w[k] < w[j] → ¬ w[j] < w[i] := by
  rw [avoids210_def]
  push Not
  rfl

/-- The empty list vacuously avoids `210`. -/
@[simp]
theorem avoids210_nil {α : Type*} [Preorder α] : ([] : List α).Avoids210 := by
  rw [avoids210_iff_forall]; intro i _ _ hi; simp at hi

/-- Every singleton list avoids `210`. -/
@[simp]
theorem avoids210_singleton {α : Type*} [Preorder α] (a : α) : [a].Avoids210 := by
  rw [avoids210_iff_forall]; intro i j _ _ hj _ hij; simp at hj; omega

/-- Every two-element list avoids `210`. -/
@[simp]
theorem avoids210_pair {α : Type*} [Preorder α] (a b : α) : [a, b].Avoids210 := by
  rw [avoids210_iff_forall]; intro i j k _ _ hk hij hjk; simp at hk; omega

/-- Computable decidability of `List.Avoids210` over preorders with decidable `<`. -/
instance instDecidableAvoids210 {α : Type*} [Preorder α] [DecidableLT α] (w : List α) :
    Decidable w.Avoids210 :=
  decidable_of_iff
    (¬ ∃ (i j k : Fin w.length),
        (i : ℕ) < j ∧ (j : ℕ) < k ∧ w[(k : ℕ)] < w[(j : ℕ)] ∧ w[(j : ℕ)] < w[(i : ℕ)])
    (by
      rw [avoids210_def]
      exact ⟨fun h ⟨i, j, k, hi, hj, hk, hij, hjk, hkj, hji⟩ ↦
        h ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, hij, hjk, hkj, hji⟩,
       fun h ⟨i, j, k, hij, hjk, hkj, hji⟩ ↦
        h ⟨i, j, k, i.isLt, j.isLt, k.isLt, hij, hjk, hkj, hji⟩⟩)

/-- Sublist heredity of `List.Avoids210`. -/
theorem Avoids210.sublist {α : Type*} [Preorder α] {s w : List α} (hsub : s <+ w)
    (hw : w.Avoids210) : s.Avoids210 := by
  obtain ⟨f, hf⟩ := sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsub
  intro ⟨i, j, k, hi, hj, hk, hij, hjk, hkj, hji⟩
  refine hw ⟨f ⟨i, hi⟩, f ⟨j, hj⟩, f ⟨k, hk⟩, (f ⟨i, hi⟩).isLt, (f ⟨j, hj⟩).isLt,
    (f ⟨k, hk⟩).isLt, f.strictMono hij, f.strictMono hjk, ?_, ?_⟩
  · have h1 := hf ⟨k, hk⟩; have h2 := hf ⟨j, hj⟩
    simpa [get_eq_getElem] using h1.symm.trans_lt (hkj.trans_eq h2)
  · have h1 := hf ⟨j, hj⟩; have h2 := hf ⟨i, hi⟩
    simpa [get_eq_getElem] using h1.symm.trans_lt (hji.trans_eq h2)

/-- Over a linear order, avoiding the word pattern `[2, 1, 0]` in the sense of
`List.AvoidsWordPattern` is equivalent to `List.Avoids210`. -/
theorem avoidsWordPattern_twoOneZero_iff_avoids210 {α : Type*} [LinearOrder α] (w : List α) :
    AvoidsWordPattern ([2, 1, 0] : List ℕ) w ↔ w.Avoids210 := by
  rw [avoidsWordPattern_iff_forall, avoids210_def]
  constructor
  · rintro h ⟨i, j, k, hi, hj, hk, hij, hjk, hkj, hji⟩
    let g : Fin ([2, 1, 0] : List ℕ).length → Fin w.length := ![⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩]
    have hg_mono : StrictMono g := by
      intro a b hab
      fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | exact hij | exact hjk | exact hij.trans hjk
    refine h (OrderEmbedding.ofStrictMono g hg_mono) ?_
    rw [isOrderIsomorphic_def]
    intro a b
    have hki : w[k] < w[i] := hkj.trans hji
    fin_cases a <;> fin_cases b <;>
      simp [g, get_eq_getElem, hji, hkj, hki, not_lt_of_gt hji, not_lt_of_gt hkj,
        not_lt_of_gt hki]
  · intro hw f hiso
    have hlt := (isOrderIsomorphic_def _ _).mp hiso
    let i0 : Fin ([2, 1, 0] : List ℕ).length := ⟨0, by decide⟩
    let i1 : Fin ([2, 1, 0] : List ℕ).length := ⟨1, by decide⟩
    let i2 : Fin ([2, 1, 0] : List ℕ).length := ⟨2, by decide⟩
    have h21 : w.get (f i2) < w.get (f i1) := (hlt i2 i1).mpr (by decide)
    have h10 : w.get (f i1) < w.get (f i0) := (hlt i1 i0).mpr (by decide)
    exact hw ⟨(f i0).val, (f i1).val, (f i2).val, (f i0).isLt, (f i1).isLt, (f i2).isLt,
      f.strictMono (by decide : i0 < i1), f.strictMono (by decide : i1 < i2),
      by simpa [get_eq_getElem] using h21, by simpa [get_eq_getElem] using h10⟩

/-! ### Ascent sequences and primitive ascent sequences on `List ℕ` -/

/-- A word `w : List ℕ` is an ascent sequence if `w[0] = 0` when nonempty and every subsequent
entry satisfies `w[i] ≤ (w.take i).ascentCount + 1`. -/
def IsAscentSequence (w : List ℕ) : Prop :=
  (∀ h : 0 < w.length, w[0] = 0) ∧
    ∀ (i : ℕ) (hi : i < w.length), 0 < i → w[i] ≤ (w.take i).ascentCount + 1

/-- Definitional unfolding of `List.IsAscentSequence`. -/
theorem isAscentSequence_def (w : List ℕ) :
    w.IsAscentSequence =
      ((∀ h : 0 < w.length, w[0] = 0) ∧
        ∀ (i : ℕ) (hi : i < w.length), 0 < i → w[i] ≤ (w.take i).ascentCount + 1) := by rfl

/-- Equivalence unfolding `List.IsAscentSequence`. -/
theorem isAscentSequence_iff (w : List ℕ) :
    w.IsAscentSequence ↔
      (∀ h : 0 < w.length, w[0] = 0) ∧
        ∀ (i : ℕ) (hi : i < w.length), 0 < i → w[i] ≤ (w.take i).ascentCount + 1 := by rfl

/-- The empty list is vacuously an ascent sequence. -/
@[simp]
theorem isAscentSequence_nil : ([] : List ℕ).IsAscentSequence :=
  ⟨fun h ↦ by simp at h, fun _ hi ↦ by simp at hi⟩

/-- A singleton list `[a]` is an ascent sequence if and only if `a = 0`. -/
@[simp]
theorem isAscentSequence_singleton_iff (a : ℕ) : [a].IsAscentSequence ↔ a = 0 := by
  rw [isAscentSequence_iff]
  exact ⟨fun h ↦ h.1 (by simp), fun h ↦ ⟨fun _ ↦ h, fun i hi h0 ↦ by simp at hi; omega⟩⟩

/-- Computable decidability of `List.IsAscentSequence`. -/
instance instDecidableIsAscentSequence (w : List ℕ) : Decidable w.IsAscentSequence :=
  decidable_of_iff
    ((∀ h : 0 < w.length, w[0] = 0) ∧
      ∀ i : Fin w.length, 0 < (i : ℕ) → w[(i : ℕ)] ≤ (w.take i).ascentCount + 1)
    (by
      rw [isAscentSequence_iff]
      exact ⟨fun ⟨h0, hstep⟩ ↦ ⟨h0, fun i hi hipos ↦ hstep ⟨i, hi⟩ hipos⟩,
       fun ⟨h0, hstep⟩ ↦ ⟨h0, fun i hipos ↦ hstep i i.isLt hipos⟩⟩)

/-- Initial entry of a nonempty ascent sequence equals `0`. -/
theorem IsAscentSequence.getElem_zero {w : List ℕ} (hw : w.IsAscentSequence)
    (h : 0 < w.length) : w[0] = 0 :=
  hw.1 h

/-- Stepwise upper bound `w[i] ≤ (w.take i).ascentCount + 1` for `0 < i < w.length`. -/
theorem IsAscentSequence.getElem_le_ascentCount_take_add_one {w : List ℕ}
    (hw : w.IsAscentSequence) {i : ℕ} (hi : i < w.length) (h0 : 0 < i) :
    w[i] ≤ (w.take i).ascentCount + 1 :=
  hw.2 i hi h0

/-- Prefix closure of `List.IsAscentSequence`. -/
theorem IsAscentSequence.take {w : List ℕ} (hw : w.IsAscentSequence) (k : ℕ) :
    (w.take k).IsAscentSequence := by
  refine ⟨fun h ↦ ?_, fun i hi h0 ↦ ?_⟩
  · have hw0 : 0 < w.length := by simp at h; omega
    simpa using hw.getElem_zero hw0
  · have hiw : i < w.length := by simp at hi; omega
    have hik : i ≤ k := by simp at hi; omega
    simpa [take_take, Nat.min_eq_left hik] using hw.getElem_le_ascentCount_take_add_one hiw h0

/-- Characterization of `IsAscentSequence` upon appending one final entry `x`. -/
theorem isAscentSequence_append_singleton_iff {w : List ℕ} {x : ℕ} :
    (w ++ [x]).IsAscentSequence ↔
      w.IsAscentSequence ∧ (w = [] → x = 0) ∧ (w ≠ [] → x ≤ w.ascentCount + 1) := by
  constructor
  · intro hwx
    have hw : w.IsAscentSequence := by simpa [take_append_of_le_length] using hwx.take w.length
    refine ⟨hw, fun h ↦ by subst h; exact (isAscentSequence_singleton_iff x).mp hwx, fun hne ↦ ?_⟩
    have hbound := hwx.getElem_le_ascentCount_take_add_one (by simp) (length_pos_iff.mpr hne)
    simpa [getElem_append_right] using hbound
  · rintro ⟨hw, hnil, hne⟩
    rcases eq_or_ne w [] with rfl | hw_ne
    · simpa using (isAscentSequence_singleton_iff x).mpr (hnil rfl)
    · have hw_pos : 0 < w.length := length_pos_iff.mpr hw_ne
      refine ⟨fun _ ↦ by rw [getElem_append_left hw_pos]; exact hw.getElem_zero hw_pos,
        fun i hi h0 ↦ ?_⟩
      simp only [length_append, length_singleton] at hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hiw | rfl
      · rw [getElem_append_left hiw, take_append_of_le_length (Nat.le_of_lt hiw)]
        exact hw.getElem_le_ascentCount_take_add_one hiw h0
      · simpa [getElem_append_right] using hne hw_ne

/-- Key prefix-growth bound: for every ascent sequence `w` and every `i < w.length`,
`w[i] ≤ (w.take (i + 1)).ascentCount`. -/
theorem IsAscentSequence.getElem_le_ascentCount_take_succ {w : List ℕ}
    (hw : w.IsAscentSequence) {i : ℕ} (hi : i < w.length) :
    w[i] ≤ (w.take (i + 1)).ascentCount := by
  induction i with
  | zero => rw [hw.getElem_zero hi]; exact Nat.zero_le _
  | succ j ih =>
    have hprev : w[j] ≤ (w.take (j + 1)).ascentCount := ih (Nat.lt_of_succ_lt hi)
    have hstep : w[j + 1] ≤ (w.take (j + 1)).ascentCount + 1 :=
      hw.getElem_le_ascentCount_take_add_one hi (Nat.succ_pos j)
    rw [ascentCount_take_add_two hi]
    split_ifs <;> omega

/-- Every entry of an ascent sequence is bounded above by the total ascent count of the
sequence. -/
theorem IsAscentSequence.getElem_le_ascentCount {w : List ℕ} (hw : w.IsAscentSequence)
    {i : ℕ} (hi : i < w.length) :
    w[i] ≤ w.ascentCount :=
  (hw.getElem_le_ascentCount_take_succ hi).trans (ascentCount_take_le w (i + 1))

/-- A word `w : List ℕ` is a primitive ascent sequence if it is an ascent sequence with no equal
adjacent entries (`w.IsChain (· ≠ ·)`). -/
def IsPrimitiveAscentSequence (w : List ℕ) : Prop :=
  w.IsAscentSequence ∧ w.IsChain (· ≠ ·)

/-- Definitional unfolding of `List.IsPrimitiveAscentSequence`. -/
theorem isPrimitiveAscentSequence_def (w : List ℕ) :
    w.IsPrimitiveAscentSequence = (w.IsAscentSequence ∧ w.IsChain (· ≠ ·)) := by
  rfl

/-- Equivalence unfolding `List.IsPrimitiveAscentSequence`. -/
theorem isPrimitiveAscentSequence_iff (w : List ℕ) :
    w.IsPrimitiveAscentSequence ↔ w.IsAscentSequence ∧ w.IsChain (· ≠ ·) := by
  rfl

/-- The empty list is vacuously a primitive ascent sequence. -/
@[simp]
theorem isPrimitiveAscentSequence_nil : ([] : List ℕ).IsPrimitiveAscentSequence :=
  ⟨isAscentSequence_nil, IsChain.nil⟩

/-- A singleton list `[a]` is a primitive ascent sequence if and only if `a = 0`. -/
@[simp]
theorem isPrimitiveAscentSequence_singleton_iff (a : ℕ) :
    [a].IsPrimitiveAscentSequence ↔ a = 0 := by
  simp [isPrimitiveAscentSequence_iff]

/-- Computable decidability of `List.IsPrimitiveAscentSequence`. -/
instance instDecidableIsPrimitiveAscentSequence (w : List ℕ) :
    Decidable w.IsPrimitiveAscentSequence :=
  decidable_of_iff (w.IsAscentSequence ∧ w.IsChain (· ≠ ·)) (isPrimitiveAscentSequence_iff w).symm

/-- A nonempty primitive ascent sequence starts with `0`. -/
theorem IsPrimitiveAscentSequence.getElem_zero {w : List ℕ}
    (hw : w.IsPrimitiveAscentSequence) (h : 0 < w.length) : w[0] = 0 :=
  hw.1.getElem_zero h

/-- Every primitive ascent sequence of length at least `2` satisfies `w[1] = 1`. -/
theorem IsPrimitiveAscentSequence.getElem_one {w : List ℕ}
    (hw : w.IsPrimitiveAscentSequence) (h : 2 ≤ w.length) : w[1] = 1 := by
  have h0 : w[0]'(by omega) = 0 := hw.getElem_zero (by omega)
  have hle : w[1] ≤ (w.take 1).ascentCount + 1 :=
    hw.1.getElem_le_ascentCount_take_add_one (by omega) Nat.one_pos
  rw [ascentCount_take_one, Nat.zero_add] at hle
  have hne : w[0]'(by omega) ≠ w[1] := isChain_iff_getElem.mp hw.2 0 (by omega)
  omega

end List

namespace Combinatorics

/-! ### Indexed run-length expansion and stutter invariance -/

/-- Run-length expansion of an indexed word `x : Fin k → α` with multiplicity profile
`c : Fin k → ℕ`. -/
def expandRunsFin {α : Type*} {k : ℕ} (x : Fin k → α) (c : Fin k → ℕ) : List α :=
  (List.finRange k).flatMap fun i ↦ List.replicate (c i) (x i)

/-- Definitional unfolding of `Combinatorics.expandRunsFin`. -/
theorem expandRunsFin_def {α : Type*} {k : ℕ} (x : Fin k → α) (c : Fin k → ℕ) :
    expandRunsFin x c = (List.finRange k).flatMap fun i ↦ List.replicate (c i) (x i) := by rfl

/-- `Combinatorics.expandRunsFin` agrees with `List.expandRunList` applied to `List.ofFn`. -/
theorem expandRunsFin_eq_expandRunList {α : Type*} {k : ℕ} (x : Fin k → α) (c : Fin k → ℕ) :
    expandRunsFin x c = List.expandRunList (List.ofFn x) (List.ofFn c) := by
  induction k with
  | zero => simp [expandRunsFin_def]
  | succ m ih =>
    rw [expandRunsFin_def, List.finRange_succ, List.flatMap_cons, List.ofFn_succ, List.ofFn_succ,
      List.expandRunList_cons_cons, ← ih (fun i ↦ x i.succ) (fun i ↦ c i.succ), expandRunsFin_def,
      List.flatMap_map]

/-- Length of `Combinatorics.expandRunsFin` equals the sum of the run lengths. -/
@[simp]
theorem length_expandRunsFin {α : Type*} {k : ℕ} (x : Fin k → α) (c : Fin k → ℕ) :
    (expandRunsFin x c).length = ∑ i, c i := by
  rw [expandRunsFin_eq_expandRunList, List.length_expandRunList (by simp), List.sum_ofFn]

/-- Stutter invariance of `List.ascentCount` for `Combinatorics.expandRunsFin`. -/
theorem ascentCount_expandRunsFin {α : Type*} [Preorder α] [DecidableLT α] {k : ℕ}
    (x : Fin k → α) (c : Fin k → ℕ) (hc : ∀ i, 1 ≤ c i) :
    (expandRunsFin x c).ascentCount = (List.ofFn x).ascentCount := by
  rw [expandRunsFin_eq_expandRunList]
  refine List.ascentCount_expandRunList (by simp) fun d hd ↦ ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
  exact hc i

private theorem sum_Iio_eq_sum_take_ofFn {k : ℕ} (c : Fin k → ℕ) (m : Fin k) :
    (∑ j < m, c j) = ((List.ofFn c).take m.val).sum := by
  induction k with
  | zero => exact m.elim0
  | succ n ih =>
    refine Fin.cases ?_ ?_ m
    · have hIio : Finset.Iio (0 : Fin (n + 1)) = ∅ := by ext j; simp
      simp [hIio]
    · intro i
      have hIio :
          Finset.Iio i.succ =
            insert 0 ((Finset.Iio i).map ⟨Fin.succ, Fin.succ_injective _⟩) := by
        ext j; refine Fin.cases ?_ ?_ j <;> simp
      rw [hIio, Finset.sum_insert (by simp), Finset.sum_map, Function.Embedding.coeFn_mk,
        List.ofFn_succ, Fin.val_succ, List.take_succ_cons, List.sum_cons, ih (fun j ↦ c j.succ) i]

/-- Prefix stutter invariance at run boundaries: for any run index `m : Fin k` and offset
`0 < r ≤ c m`, the prefix of `expandRunsFin x c` of length `(∑ j < m, c j) + r` has the same
ascent count as `(List.ofFn x).take (m + 1)`. -/
theorem ascentCount_take_expandRunsFin {α : Type*} [Preorder α] [DecidableLT α] {k : ℕ}
    (x : Fin k → α) (c : Fin k → ℕ) (hc : ∀ i, 1 ≤ c i) (m : Fin k) {r : ℕ}
    (hr0 : 0 < r) (hr : r ≤ c m) :
    ((expandRunsFin x c).take ((∑ j < m, c j) + r)).ascentCount =
      ((List.ofFn x).take ((m : ℕ) + 1)).ascentCount := by
  rw [expandRunsFin_eq_expandRunList, sum_Iio_eq_sum_take_ofFn]
  have hm : (m : ℕ) < (List.ofFn c).length := by simp [m.isLt]
  rw [List.take_expandRunList_sum_take_add (by simp) hm (by simpa using hr)]
  refine List.ascentCount_expandRunList (by simp [Nat.succ_le_of_lt m.isLt]) fun d hd ↦ ?_
  simp only [List.mem_append, List.mem_singleton] at hd
  rcases hd with hd | rfl
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take hd)
    exact hc i
  · exact hr0

private theorem ofFn_sublist_expandRunsFin {α : Type*} {k : ℕ} (x : Fin k → α) (c : Fin k → ℕ)
    (hc : ∀ i, 1 ≤ c i) :
    (List.ofFn x).Sublist (expandRunsFin x c) := by
  rw [expandRunsFin_eq_expandRunList]
  induction k with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.expandRunList_cons_cons]
    obtain ⟨m, hm⟩ : ∃ m, c 0 = m + 1 := ⟨c 0 - 1, by have := hc 0; omega⟩
    rw [hm, List.replicate_succ]
    exact List.Sublist.cons_cons (x 0)
      ((ih (fun i ↦ x i.succ) (fun i ↦ c i.succ) fun i ↦ hc i.succ).trans
        (List.sublist_append_right _ _))

/-- Stutter invariance of `List.Avoids210` under positive run-length expansion. -/
theorem avoids210_expandRunsFin_iff {α : Type*} [Preorder α] {k : ℕ}
    (x : Fin k → α) (c : Fin k → ℕ) (hc : ∀ i, 1 ≤ c i) :
    (expandRunsFin x c).Avoids210 ↔ (List.ofFn x).Avoids210 := by
  refine ⟨List.Avoids210.sublist (ofFn_sublist_expandRunsFin x c hc), fun hx ⟨p, q, r, hp, hq,
    hr, hpq, hqr, hrq, hqp⟩ ↦ ?_⟩
  let xs := List.ofFn x
  let cs := List.ofFn c
  have hexp : expandRunsFin x c = List.expandRunList xs cs := expandRunsFin_eq_expandRunList x c
  have hlen : xs.length = cs.length := by simp [xs, cs]
  have hp' : p < (List.expandRunList xs cs).length := hexp ▸ hp
  have hq' : q < (List.expandRunList xs cs).length := hexp ▸ hq
  have hr' : r < (List.expandRunList xs cs).length := hexp ▸ hr
  obtain ⟨m₁, hm₁, q₁, hq₁, hp_eq⟩ := List.exists_run_offset_of_lt_length_expandRunList hlen hp'
  obtain ⟨m₂, hm₂, q₂, hq₂, hq_eq⟩ := List.exists_run_offset_of_lt_length_expandRunList hlen hq'
  obtain ⟨m₃, hm₃, q₃, hq₃, hr_eq⟩ := List.exists_run_offset_of_lt_length_expandRunList hlen hr'
  obtain ⟨_, hval₁⟩ := List.getElem_expandRunList_sum_take_add hlen hm₁ hq₁
  obtain ⟨_, hval₂⟩ := List.getElem_expandRunList_sum_take_add hlen hm₂ hq₂
  obtain ⟨_, hval₃⟩ := List.getElem_expandRunList_sum_take_add hlen hm₃ hq₃
  have hget₁ : (expandRunsFin x c)[p] = xs[m₁]'(hm₁.trans_eq hlen.symm) := by
    simpa [hexp, hp_eq] using hval₁
  have hget₂ : (expandRunsFin x c)[q] = xs[m₂]'(hm₂.trans_eq hlen.symm) := by
    simpa [hexp, hq_eq] using hval₂
  have hget₃ : (expandRunsFin x c)[r] = xs[m₃]'(hm₃.trans_eq hlen.symm) := by
    simpa [hexp, hr_eq] using hval₃
  have hmono_idx : ∀ {a b qa qb : ℕ} (ha : a < cs.length) (hb : b < cs.length),
      qa < cs[a] → qb < cs[b] → (cs.take a).sum + qa < (cs.take b).sum + qb → a ≤ b := by
    intro a b qa qb _ hb _ _ hlt
    by_contra hnot
    have hba : b + 1 ≤ a := Nat.lt_of_not_ge hnot
    have hsub : (cs.take (b + 1)).Sublist (cs.take a) := by
      rw [← Nat.min_eq_left hba, ← List.take_take]
      exact List.take_sublist _ _
    have hsum_le : (cs.take (b + 1)).sum ≤ (cs.take a).sum :=
      hsub.sum_le_sum fun _ _ ↦ Nat.zero_le _
    have hsum_eq : (cs.take (b + 1)).sum = (cs.take b).sum + cs[b] := by
      rw [List.take_succ_eq_append_getElem hb, List.sum_append, List.sum_singleton]
    omega
  have hm12 : m₁ ≤ m₂ := hmono_idx hm₁ hm₂ hq₁ hq₂ (hp_eq ▸ hq_eq ▸ hpq)
  have hm23 : m₂ ≤ m₃ := hmono_idx hm₂ hm₃ hq₂ hq₃ (hq_eq ▸ hr_eq ▸ hqr)
  have hne12 : m₁ ≠ m₂ := fun h ↦ by subst h; rw [hget₁, hget₂] at hqp; exact lt_irrefl _ hqp
  have hne23 : m₂ ≠ m₃ := fun h ↦ by subst h; rw [hget₂, hget₃] at hrq; exact lt_irrefl _ hrq
  exact hx ⟨m₁, m₂, m₃, hm₁.trans_eq hlen.symm, hm₂.trans_eq hlen.symm, hm₃.trans_eq hlen.symm,
    Nat.lt_of_le_of_ne hm12 hne12, Nat.lt_of_le_of_ne hm23 hne23,
    hget₃ ▸ hget₂ ▸ hrq, hget₂ ▸ hget₁ ▸ hqp⟩

/-- Positive run-length expansion preserves `List.IsAscentSequence`. -/
theorem isAscentSequence_expandRunsFin_iff {k : ℕ} (x : Fin k → ℕ) (c : Fin k → ℕ)
    (hc : ∀ i, 1 ≤ c i) :
    (expandRunsFin x c).IsAscentSequence ↔ (List.ofFn x).IsAscentSequence := by
  cases k with
  | zero => simp [expandRunsFin_def]
  | succ n =>
    let xs := List.ofFn x
    let cs := List.ofFn c
    have hexp : expandRunsFin x c = List.expandRunList xs cs := expandRunsFin_eq_expandRunList x c
    have hxs_len : xs.length = n + 1 := List.length_ofFn
    have hcs_len : cs.length = n + 1 := List.length_ofFn
    have hlen : xs.length = cs.length := hxs_len.trans hcs_len.symm
    have h0xs : 0 < xs.length := by omega
    have h0cs : 0 < cs.length := by omega
    have hboundary :
        ∀ (m : Fin (n + 1)), 0 < (m : ℕ) →
          ((expandRunsFin x c).take (∑ j < m, c j)).ascentCount = (xs.take m).ascentCount := by
      intro m hm_pos
      let m' : Fin (n + 1) := ⟨(m : ℕ) - 1, by omega⟩
      have hIio : Finset.Iio m = insert m' (Finset.Iio m') := by
        ext j; simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, m']; omega
      rw [hIio, Finset.sum_insert (by simp), Nat.add_comm,
        ascentCount_take_expandRunsFin x c hc m' (hc m') le_rfl]
      have hm_eq : (m' : ℕ) + 1 = (m : ℕ) := by simp [m']; omega
      simp [xs, hm_eq]
    have hzero_eq : ∃ hp0 : 0 < (expandRunsFin x c).length,
        (expandRunsFin x c)[0]'hp0 = xs[0]'h0xs := by
      have hq0 : 0 < cs[0]'h0cs := by
        change 0 < (List.ofFn c)[0]'h0cs
        rw [List.getElem_ofFn]
        exact hc 0
      obtain ⟨hp0, hval0⟩ := List.getElem_expandRunList_sum_take_add hlen h0cs hq0
      exact ⟨by simpa [hexp] using hp0, by simpa [hexp] using hval0⟩
    obtain ⟨hp0, hval0⟩ := hzero_eq
    constructor
    · intro hw
      refine ⟨fun _ ↦ hval0.symm.trans (hw.getElem_zero hp0), fun m hm hm_pos ↦ ?_⟩
      have hm_lt : m < n + 1 := hm.trans_eq hxs_len
      have hm_cs : m < cs.length := hm_lt.trans_eq hcs_len.symm
      let mf : Fin (n + 1) := ⟨m, hm_lt⟩
      have hqm : 0 < cs[m]'hm_cs := by
        change 0 < (List.ofFn c)[m]'hm_cs
        rw [List.getElem_ofFn]
        exact hc mf
      obtain ⟨hpm, hvalm⟩ := List.getElem_expandRunList_sum_take_add hlen hm_cs hqm
      have hsum_eq : (cs.take m).sum = ∑ j < mf, c j := (sum_Iio_eq_sum_take_ofFn c mf).symm
      have h0mem : (0 : Fin (n + 1)) ∈ Finset.Iio mf := by simp [Fin.lt_def, mf, hm_pos]
      have hsum_pos : 0 < ∑ j < mf, c j :=
        lt_of_lt_of_le (hc 0) (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (c j)) h0mem)
      have hpm' : (∑ j < mf, c j) < (expandRunsFin x c).length := by
        simpa [hexp, hsum_eq] using hpm
      have hgetm : (expandRunsFin x c)[∑ j < mf, c j]'hpm' = xs[m] := by
        simpa [hexp, hsum_eq] using hvalm
      rw [← hgetm, ← hboundary mf hm_pos]
      exact hw.getElem_le_ascentCount_take_add_one hpm' hsum_pos
    · intro hx
      refine ⟨fun _ ↦ hval0.trans (hx.getElem_zero h0xs), fun p hp _ ↦ ?_⟩
      obtain ⟨m, hm, q, hq, hp_eq⟩ :=
        List.exists_run_offset_of_lt_length_expandRunList hlen (by simpa [hexp] using hp)
      obtain ⟨_, hval⟩ := List.getElem_expandRunList_sum_take_add hlen hm hq
      have hget : (expandRunsFin x c)[p] = xs[m]'(hm.trans_eq hlen.symm) := by
        simpa [hexp, hp_eq] using hval
      rw [hget]
      cases m with
      | zero => rw [hx.getElem_zero h0xs]; exact Nat.zero_le _
      | succ m' =>
        let mf : Fin (n + 1) := ⟨m' + 1, hm.trans_eq hcs_len⟩
        have hstep :=
          hx.getElem_le_ascentCount_take_add_one (hm.trans_eq hlen.symm) (Nat.succ_pos m')
        have hsum_eq : (cs.take (m' + 1)).sum = ∑ j < mf, c j :=
          (sum_Iio_eq_sum_take_ofFn c mf).symm
        have hmono :
            ((expandRunsFin x c).take (∑ j < mf, c j)).ascentCount ≤
              ((expandRunsFin x c).take p).ascentCount :=
          List.ascentCount_take_mono (by omega)
        rw [← hboundary mf (Nat.succ_pos m')] at hstep
        exact hstep.trans (Nat.add_le_add_right hmono 1)

/-! ### Bundled finite carriers: `AscentSequence` and `PrimitiveAscentSequence` -/

/-- Bundled ascent sequence of length `n`. -/
structure AscentSequence (n : ℕ) where
  /-- Underlying list of natural numbers. -/
  toList : List ℕ
  /-- Length specification `toList.length = n`. -/
  length_toList : toList.length = n
  /-- Proof that `toList` satisfies `List.IsAscentSequence`. -/
  isAscentSequence : toList.IsAscentSequence

namespace AscentSequence

/-- Coercion of `AscentSequence n` to functions `Fin n → ℕ` via list indexing. -/
instance instFunLike (n : ℕ) : FunLike (AscentSequence n) (Fin n) ℕ where
  coe x i := x.toList[i.val]'(i.isLt.trans_eq x.length_toList.symm)
  coe_injective x y h := by
    cases x with
    | mk lx hlx _ =>
      cases y with
      | mk ly hly _ =>
        congr
        exact List.ext_getElem (hlx.trans hly.symm) fun i hix _ ↦ congrFun h ⟨i, hix.trans_eq hlx⟩

/-- Evaluation of `x : AscentSequence n` at `i : Fin n`. -/
theorem apply_eq_getElem {n : ℕ} (x : AscentSequence n) (i : Fin n) :
    x i = x.toList[i.val]'(i.isLt.trans_eq x.length_toList.symm) := by rfl

/-- Indexing `x.toList` agrees with function application on `Fin n`. -/
theorem getElem_toList {n : ℕ} (x : AscentSequence n) (i : ℕ) (hi : i < x.toList.length) :
    x.toList[i] = x ⟨i, hi.trans_eq x.length_toList⟩ := by rfl

@[simp]
theorem ofFn_apply {n : ℕ} (x : AscentSequence n) :
    List.ofFn (x : Fin n → ℕ) = x.toList := by
  refine List.ext_getElem (by simp [x.length_toList]) fun i _ _ ↦ ?_
  simp [apply_eq_getElem]

/-- Pointwise extensionality for `AscentSequence n`. -/
@[ext]
theorem ext {n : ℕ} {x y : AscentSequence n} (h : ∀ i : Fin n, x i = y i) : x = y :=
  DFunLike.ext x y h

/-- Underlying-list extensionality for `AscentSequence n`. -/
theorem ext_toList {n : ℕ} {x y : AscentSequence n} (h : x.toList = y.toList) : x = y := by
  cases x; cases y; cases h; rfl

/-- Decidable equality on `AscentSequence n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (AscentSequence n) :=
  fun x y ↦ decidable_of_iff (x.toList = y.toList) ⟨ext_toList, congrArg toList⟩

/-- Computable `Fintype` instance on `AscentSequence n`. -/
instance instFintype (n : ℕ) : Fintype (AscentSequence n) :=
  Fintype.ofEquiv {f : Fin n → Fin n // (List.ofFn fun i ↦ (f i : ℕ)).IsAscentSequence}
    { toFun := fun ⟨f, hf⟩ ↦ ⟨List.ofFn fun i ↦ (f i : ℕ), by simp, hf⟩
      invFun := fun x ↦
        ⟨fun i ↦
          ⟨x i, by
            have hi : i.val < x.toList.length := i.isLt.trans_eq x.length_toList.symm
            have h1 := x.isAscentSequence.getElem_le_ascentCount_take_succ hi
            have h2 := List.ascentCount_le_pred_length (x.toList.take (i.val + 1))
            have h3 : (x.toList.take (i.val + 1)).length ≤ i.val + 1 := List.length_take_le _ _
            have h4 : x i = x.toList[i.val] := apply_eq_getElem x i
            have h5 : i.val < n := i.isLt
            omega⟩,
          by rw [ofFn_apply]; exact x.isAscentSequence⟩
      left_inv := fun ⟨f, _⟩ ↦ by ext i; simp [apply_eq_getElem]
      right_inv := fun x ↦ by apply ext_toList; simp [ofFn_apply] }

/-- Three-index $210$-avoidance predicate on `AscentSequence n`. -/
def Avoids210 {n : ℕ} (x : AscentSequence n) : Prop :=
  x.toList.Avoids210

/-- Definitional unfolding of `AscentSequence.Avoids210`. -/
theorem avoids210_def {n : ℕ} (x : AscentSequence n) :
    x.Avoids210 = x.toList.Avoids210 := by rfl

@[simp]
theorem avoids210_iff {n : ℕ} (x : AscentSequence n) :
    x.Avoids210 ↔ x.toList.Avoids210 := by rfl

/-- Computable decidability of `AscentSequence.Avoids210`. -/
instance instDecidablePredAvoids210 (n : ℕ) : DecidablePred (@Avoids210 n) :=
  fun x ↦ decidable_of_iff x.toList.Avoids210 (avoids210_iff x).symm

end AscentSequence

/-- Bundled primitive ascent sequence of length `n` (an ascent sequence with no equal adjacent
entries). -/
structure PrimitiveAscentSequence (n : ℕ) extends AscentSequence n where
  /-- Adjacent entries of `toList` are distinct. -/
  isPrimitive : toList.IsChain (· ≠ ·)

namespace PrimitiveAscentSequence

/-- Coercion of `PrimitiveAscentSequence n` to functions `Fin n → ℕ`. -/
instance instFunLike (n : ℕ) : FunLike (PrimitiveAscentSequence n) (Fin n) ℕ where
  coe x := x.toAscentSequence
  coe_injective x y h := by cases x; cases y; congr; exact DFunLike.coe_injective h

@[simp]
theorem coe_toAscentSequence {n : ℕ} (x : PrimitiveAscentSequence n) :
    ⇑x.toAscentSequence = ⇑x := by rfl

/-- Underlying list of a `PrimitiveAscentSequence` satisfies `List.IsPrimitiveAscentSequence`. -/
theorem isPrimitiveAscentSequence {n : ℕ} (x : PrimitiveAscentSequence n) :
    x.toList.IsPrimitiveAscentSequence :=
  ⟨x.isAscentSequence, x.isPrimitive⟩

/-- Pointwise extensionality for `PrimitiveAscentSequence n`. -/
@[ext]
theorem ext {n : ℕ} {x y : PrimitiveAscentSequence n} (h : ∀ i : Fin n, x i = y i) : x = y :=
  DFunLike.ext x y h

/-- Underlying-list extensionality for `PrimitiveAscentSequence n`. -/
theorem ext_toList {n : ℕ} {x y : PrimitiveAscentSequence n} (h : x.toList = y.toList) :
    x = y := by
  cases x; cases y; congr; exact AscentSequence.ext_toList h

/-- Decidable equality on `PrimitiveAscentSequence n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (PrimitiveAscentSequence n) :=
  fun x y ↦ decidable_of_iff (x.toList = y.toList) ⟨ext_toList, fun h ↦ h ▸ rfl⟩

/-- Computable `Fintype` instance on `PrimitiveAscentSequence n`. -/
instance instFintype (n : ℕ) : Fintype (PrimitiveAscentSequence n) :=
  Fintype.ofEquiv {x : AscentSequence n // x.toList.IsChain (· ≠ ·)}
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x, hx⟩
      invFun := fun y ↦ ⟨y.toAscentSequence, y.isPrimitive⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Three-index $210$-avoidance predicate on `PrimitiveAscentSequence n`. -/
def Avoids210 {n : ℕ} (x : PrimitiveAscentSequence n) : Prop :=
  x.toList.Avoids210

/-- Definitional unfolding of `PrimitiveAscentSequence.Avoids210`. -/
theorem avoids210_def {n : ℕ} (x : PrimitiveAscentSequence n) :
    x.Avoids210 = x.toList.Avoids210 := by rfl

@[simp]
theorem avoids210_iff {n : ℕ} (x : PrimitiveAscentSequence n) :
    x.Avoids210 ↔ x.toList.Avoids210 := by rfl

/-- Computable decidability of `PrimitiveAscentSequence.Avoids210`. -/
instance instDecidablePredAvoids210 (n : ℕ) : DecidablePred (@Avoids210 n) :=
  fun x ↦ decidable_of_iff x.toList.Avoids210 (avoids210_iff x).symm

end PrimitiveAscentSequence

/-! ### Canonical run-length equivalence -/

section RunEquiv

private def runStep {α : Type*} [DecidableEq α] (a : α) : List (α × ℕ) → List (α × ℕ)
  | [] => [(a, 1)]
  | (b, c) :: rest => if a = b then (a, c + 1) :: rest else (a, 1) :: (b, c) :: rest

private def runCompress {α : Type*} [DecidableEq α] : List α → List (α × ℕ)
  | [] => []
  | a :: xs => runStep a (runCompress xs)

private theorem runCompress_eq_nil_iff {α : Type*} [DecidableEq α] {w : List α} :
    runCompress w = [] ↔ w = [] := by
  cases w with
  | nil => simp [runCompress]
  | cons a xs =>
    simp only [runCompress, List.cons_ne_nil, iff_false]
    rcases runCompress xs with _ | ⟨⟨b, c⟩, rest⟩
    · simp [runStep]
    · simp only [runStep]; split_ifs <;> simp

private theorem head_fst_runCompress {α : Type*} [DecidableEq α] (a : α) (xs : List α) :
    ((runCompress (a :: xs)).map Prod.fst).head? = some a := by
  rw [runCompress]
  rcases runCompress xs with _ | ⟨⟨b, c⟩, rest⟩
  · rfl
  · simp only [runStep]; split_ifs <;> rfl

private theorem pos_of_mem_runCompress {α : Type*} [DecidableEq α] {w : List α} {p : α × ℕ}
    (hp : p ∈ runCompress w) : 1 ≤ p.2 := by
  induction w generalizing p with
  | nil => simp [runCompress] at hp
  | cons a xs ih =>
    rw [runCompress] at hp
    rcases hrc : runCompress xs with _ | ⟨⟨b, c⟩, rest⟩
    · rw [hrc, runStep, List.mem_singleton] at hp; subst hp; exact le_rfl
    · rw [hrc, runStep] at hp
      split_ifs at hp with hab
      · rcases List.mem_cons.mp hp with rfl | hp
        · omega
        · exact ih (hrc ▸ List.mem_cons_of_mem _ hp)
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact le_rfl
        · exact ih (hrc ▸ hp)

private theorem sum_snd_runCompress {α : Type*} [DecidableEq α] (w : List α) :
    ((runCompress w).map Prod.snd).sum = w.length := by
  induction w with
  | nil => rfl
  | cons a xs ih =>
    rw [runCompress, List.length_cons]
    rcases hrc : runCompress xs with _ | ⟨⟨b, c⟩, rest⟩
    · rw [hrc] at ih; simp at ih; simp [runStep, ← ih]
    · rw [hrc, List.map_cons, List.sum_cons] at ih
      simp only [runStep]
      split_ifs <;> simp <;> omega

private theorem isChain_fst_runCompress {α : Type*} [DecidableEq α] (w : List α) :
    ((runCompress w).map Prod.fst).IsChain (· ≠ ·) := by
  induction w with
  | nil => exact List.IsChain.nil
  | cons a xs ih =>
    rw [runCompress]
    rcases hrc : runCompress xs with _ | ⟨⟨b, c⟩, rest⟩
    · simp [runStep]
    · rw [hrc, List.map_cons] at ih
      simp only [runStep]
      split_ifs with hab
      · subst hab; simpa using ih
      · exact List.isChain_cons_cons.mpr ⟨hab, ih⟩

private theorem expandRunList_runCompress {α : Type*} [DecidableEq α] (w : List α) :
    List.expandRunList ((runCompress w).map Prod.fst) ((runCompress w).map Prod.snd) = w := by
  induction w with
  | nil => rfl
  | cons a xs ih =>
    rw [runCompress]
    rcases hrc : runCompress xs with _ | ⟨⟨b, c⟩, rest⟩
    · obtain rfl : xs = [] := runCompress_eq_nil_iff.mp hrc; rfl
    · rw [hrc, List.map_cons, List.map_cons, List.expandRunList_cons_cons] at ih
      simp only [runStep]
      split_ifs with hab
      · subst hab; simp [List.replicate_succ, ih]
      · simp [ih]

private theorem runCompress_replicate_succ_append {α : Type*} [DecidableEq α] (m : ℕ) (a : α)
    (ys : List α) (hne : ∀ y ∈ ys.head?, a ≠ y) :
    runCompress (List.replicate (m + 1) a ++ ys) = (a, m + 1) :: runCompress ys := by
  induction m with
  | zero =>
    rw [List.replicate_one, List.singleton_append]
    cases ys with
    | nil => rfl
    | cons y ys' =>
      have hay : a ≠ y := hne y rfl
      have hhead := head_fst_runCompress y ys'
      rw [runCompress]
      rcases hrc : runCompress (y :: ys') with _ | ⟨⟨b, c⟩, rest⟩
      · simp [hrc] at hhead
      · rw [hrc, List.map_cons, List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        simp only [runStep, ite_eq_right_iff]
        exact fun h ↦ (hay h).elim
  | succ k ih =>
    have hrep : List.replicate (k + 2) a ++ ys = a :: (List.replicate (k + 1) a ++ ys) := rfl
    rw [hrep, runCompress, ih, runStep, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

private theorem runCompress_expandRunList {α : Type*} [DecidableEq α] {xs : List α} {cs : List ℕ}
    (hlen : xs.length = cs.length) (hchain : xs.IsChain (· ≠ ·)) (hpos : ∀ c ∈ cs, 1 ≤ c) :
    runCompress (List.expandRunList xs cs) = xs.zip cs := by
  induction xs generalizing cs with
  | nil => cases cs <;> simp_all [runCompress]
  | cons a xs ih =>
    cases cs with
    | nil => simp at hlen
    | cons c cs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hcs : ∀ d ∈ cs, 1 ≤ d := fun d hd ↦ hpos d (List.mem_cons_of_mem c hd)
      obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by have := hpos c List.mem_cons_self; omega⟩
      rw [List.expandRunList_cons_cons, List.zip_cons_cons]
      have hne : ∀ y ∈ (List.expandRunList xs cs).head?, a ≠ y := by
        cases xs with
        | nil => simp
        | cons b ys =>
          cases cs with
          | nil => simp at hlen
          | cons d ds =>
            obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 :=
              ⟨d - 1, by have := hcs d List.mem_cons_self; omega⟩
            have hab : a ≠ b := (List.isChain_cons_cons.mp hchain).1
            intro y hy
            simp only [List.expandRunList_cons_cons, List.replicate_succ, List.cons_append,
              List.head?_cons, Option.mem_def, Option.some.injEq] at hy
            exact hy ▸ hab
      rw [runCompress_replicate_succ_append m a _ hne, ih hlen hchain.tail hcs]

private theorem ofFn_getElem_eq {α : Type*} (l : List α) {m : ℕ} (hm : l.length = m) :
    (List.ofFn fun i : Fin m ↦ l[i.val]'(i.isLt.trans_eq hm.symm)) = l := by
  subst hm; simp

private theorem sigma_prim_ext {k₁ k₂ : ℕ}
    {p₁ : PrimitiveAscentSequence (k₁ + 1)} {c₁ : Fin (k₁ + 1) → ℕ}
    {p₂ : PrimitiveAscentSequence (k₂ + 1)} {c₂ : Fin (k₂ + 1) → ℕ}
    (hk : k₁ = k₂) (hp : p₁.toList = p₂.toList) (hc : List.ofFn c₁ = List.ofFn c₂) :
    (⟨k₁, p₁, c₁⟩ : Σ k, PrimitiveAscentSequence (k + 1) × (Fin (k + 1) → ℕ)) =
      ⟨k₂, p₂, c₂⟩ := by
  subst hk
  congr 1
  exact Prod.ext (PrimitiveAscentSequence.ext_toList hp) (List.ofFn_injective hc)

private def packAscentRuns {n : ℕ} (x : AscentSequence (n + 1)) :
    {p : Σ k : ℕ, PrimitiveAscentSequence (k + 1) × (Fin (k + 1) → ℕ) //
      (∀ i, 1 ≤ p.2.2 i) ∧ ∑ i, p.2.2 i = n + 1} :=
  let runs := runCompress x.toList
  have hruns_ne : runs ≠ [] := fun h ↦ by
    have hx_nil := runCompress_eq_nil_iff.mp h
    have hlen := x.length_toList; simp [hx_nil] at hlen
  let k := runs.length - 1
  have hk : runs.length = k + 1 := by
    have hpos : 0 < runs.length := List.length_pos_iff.mpr hruns_ne; omega
  let v := runs.map Prod.fst
  let cs := runs.map Prod.snd
  let xf : Fin (k + 1) → ℕ := fun i ↦ v[i.val]'(i.isLt.trans_eq (by simp [v, hk]))
  let cf : Fin (k + 1) → ℕ := fun i ↦ cs[i.val]'(i.isLt.trans_eq (by simp [cs, hk]))
  have hof_x : List.ofFn xf = v := ofFn_getElem_eq v (by simp [v, hk])
  have hof_c : List.ofFn cf = cs := ofFn_getElem_eq cs (by simp [cs, hk])
  have hc_pos : ∀ i : Fin (k + 1), 1 ≤ cf i := fun i ↦ by
    have hmem : runs[i.val]'(i.isLt.trans_eq hk.symm) ∈ runs := List.getElem_mem _
    simpa [cf, cs] using pos_of_mem_runCompress hmem
  have hexp : expandRunsFin xf cf = x.toList := by
    rw [expandRunsFin_eq_expandRunList, hof_x, hof_c, expandRunList_runCompress]
  have hv_asc : v.IsAscentSequence := by
    rw [← hof_x, ← isAscentSequence_expandRunsFin_iff xf cf hc_pos, hexp]
    exact x.isAscentSequence
  have hc_sum : ∑ i, cf i = n + 1 := by
    rw [← List.sum_ofFn, hof_c, sum_snd_runCompress, x.length_toList]
  ⟨⟨k, ⟨⟨v, by simp [v, hk], hv_asc⟩, isChain_fst_runCompress x.toList⟩, cf⟩, hc_pos, hc_sum⟩

private theorem packAscentRuns_fst {n : ℕ} (x : AscentSequence (n + 1)) :
    (packAscentRuns x).val.1 = (runCompress x.toList).length - 1 := rfl

private theorem packAscentRuns_toList {n : ℕ} (x : AscentSequence (n + 1)) :
    (packAscentRuns x).val.2.1.toList = (runCompress x.toList).map Prod.fst := rfl

private theorem ofFn_packAscentRuns_snd {n : ℕ} (x : AscentSequence (n + 1)) :
    List.ofFn (packAscentRuns x).val.2.2 = (runCompress x.toList).map Prod.snd := by
  have hne : runCompress x.toList ≠ [] := fun h ↦ by
    have hx_nil := runCompress_eq_nil_iff.mp h
    have hlen := x.length_toList; simp [hx_nil] at hlen
  have hpos : 0 < (runCompress x.toList).length := List.length_pos_iff.mpr hne
  exact ofFn_getElem_eq ((runCompress x.toList).map Prod.snd)
    (by rw [packAscentRuns_fst]; simp; omega)

/-- Canonical run-length bijection decomposing every nonempty ascent sequence of length `n + 1`
uniquely into a primitive ascent sequence of length `k + 1` paired with a positive multiplicity
composition `Fin (k + 1) → ℕ` summing to `n + 1`. -/
def ascentSequenceRunEquiv (n : ℕ) :
    AscentSequence (n + 1) ≃
      {p : Σ k : ℕ, PrimitiveAscentSequence (k + 1) × (Fin (k + 1) → ℕ) //
        (∀ i, 1 ≤ p.2.2 i) ∧ ∑ i, p.2.2 i = n + 1} where
  toFun := packAscentRuns
  invFun p :=
    ⟨expandRunsFin p.val.2.1 p.val.2.2, by rw [length_expandRunsFin, p.property.2], by
      rw [isAscentSequence_expandRunsFin_iff p.val.2.1 p.val.2.2 p.property.1,
        ← PrimitiveAscentSequence.coe_toAscentSequence, AscentSequence.ofFn_apply]
      exact p.val.2.1.isAscentSequence⟩
  left_inv x := by
    apply AscentSequence.ext_toList
    change expandRunsFin (packAscentRuns x).val.2.1 (packAscentRuns x).val.2.2 = x.toList
    rw [expandRunsFin_eq_expandRunList, ← PrimitiveAscentSequence.coe_toAscentSequence,
      AscentSequence.ofFn_apply, packAscentRuns_toList, ofFn_packAscentRuns_snd,
      expandRunList_runCompress]
  right_inv := by
    rintro ⟨⟨k, prim, cf⟩, hc_pos, hc_sum⟩
    apply Subtype.ext
    set y : AscentSequence (n + 1) :=
      ⟨expandRunsFin prim cf, by rw [length_expandRunsFin, hc_sum], by
        rw [isAscentSequence_expandRunsFin_iff prim cf hc_pos,
          ← PrimitiveAscentSequence.coe_toAscentSequence, AscentSequence.ofFn_apply]
        exact prim.isAscentSequence⟩
    change (packAscentRuns y).val = ⟨k, prim, cf⟩
    have hrc : runCompress y.toList = prim.toList.zip (List.ofFn cf) := by
      change runCompress (expandRunsFin prim cf) = prim.toList.zip (List.ofFn cf)
      rw [expandRunsFin_eq_expandRunList, ← PrimitiveAscentSequence.coe_toAscentSequence,
        AscentSequence.ofFn_apply]
      refine runCompress_expandRunList (by simp [prim.length_toList]) prim.isPrimitive fun d hd ↦ ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
      exact hc_pos i
    refine sigma_prim_ext ?_ ?_ ?_
    · rw [hrc]; simp [prim.length_toList]
    · change (runCompress y.toList).map Prod.fst = prim.toList
      rw [hrc, List.map_fst_zip (by simp [prim.length_toList])]
    · rw [ofFn_getElem_eq ((runCompress y.toList).map Prod.snd)
          (by rw [hrc]; simp [prim.length_toList]),
        hrc, List.map_snd_zip (by simp [prim.length_toList])]

/-- Under `ascentSequenceRunEquiv`, $210$-avoidance on a nonempty ascent sequence is equivalent
to $210$-avoidance on its underlying primitive ascent sequence. -/
theorem avoids210_ascentSequenceRunEquiv_iff (n : ℕ) (x : AscentSequence (n + 1)) :
    (ascentSequenceRunEquiv n x).val.2.1.Avoids210 ↔ x.Avoids210 := by
  rw [PrimitiveAscentSequence.avoids210_iff, AscentSequence.avoids210_iff]
  have hlist : (ascentSequenceRunEquiv n x).val.2.1.toList =
      List.ofFn ⇑(packAscentRuns x).val.2.1 := by
    rw [← PrimitiveAscentSequence.coe_toAscentSequence, AscentSequence.ofFn_apply]
    rfl
  have hexp : expandRunsFin (packAscentRuns x).val.2.1 (packAscentRuns x).val.2.2 = x.toList :=
    congrArg AscentSequence.toList ((ascentSequenceRunEquiv n).left_inv x)
  rw [hlist, ← avoids210_expandRunsFin_iff _ _ (packAscentRuns x).property.1, hexp]

/-- Underlying list of `(ascentSequenceRunEquiv n).symm p` is `expandRunsFin`. -/
@[simp]
theorem ascentSequenceRunEquiv_symm_toList (n : ℕ)
    (p : {p : Σ k : ℕ, PrimitiveAscentSequence (k + 1) × (Fin (k + 1) → ℕ) //
      (∀ i, 1 ≤ p.2.2 i) ∧ ∑ i, p.2.2 i = n + 1}) :
    ((ascentSequenceRunEquiv n).symm p).toList = expandRunsFin p.val.2.1 p.val.2.2 := by
  rfl

/-- Expanding the run decomposition `(ascentSequenceRunEquiv n x)` recovers `x.toList`. -/
@[simp]
theorem expandRunsFin_ascentSequenceRunEquiv (n : ℕ) (x : AscentSequence (n + 1)) :
    expandRunsFin (ascentSequenceRunEquiv n x).val.2.1 (ascentSequenceRunEquiv n x).val.2.2 =
      x.toList :=
  congrArg AscentSequence.toList ((ascentSequenceRunEquiv n).left_inv x)

end RunEquiv

/-! ### Small-length Fishburn counts and concrete pattern-containment witness -/

/-- There is `1` ascent sequence of length `0` (the empty sequence). -/
@[simp]
theorem card_ascentSequence_zero : Fintype.card (AscentSequence 0) = 1 :=
  Fintype.card_eq_one_iff.mpr
    ⟨⟨[], rfl, List.isAscentSequence_nil⟩, fun x ↦ by ext i; exact i.elim0⟩

/-- There is `1` ascent sequence of length `1` (`[0]`). -/
@[simp]
theorem card_ascentSequence_one : Fintype.card (AscentSequence 1) = 1 :=
  Fintype.card_eq_one_iff.mpr
    ⟨⟨[0], rfl, (List.isAscentSequence_singleton_iff 0).mpr rfl⟩, fun x ↦ by
      ext i
      fin_cases i
      simpa [AscentSequence.apply_eq_getElem] using
        x.isAscentSequence.getElem_zero (by simp [x.length_toList])⟩

/-- There are `2` ascent sequences of length `2` (`[0, 0]` and `[0, 1]`). -/
@[simp]
theorem card_ascentSequence_two : Fintype.card (AscentSequence 2) = 2 := by
  have heq : AscentSequence 2 ≃ Bool :=
    { toFun := fun x ↦ x 1 == 1
      invFun := fun b ↦
        if b then ⟨[0, 1], rfl, by decide⟩ else ⟨[0, 0], rfl, by decide⟩
      left_inv := fun x ↦ by
        have hx0 : x 0 = 0 := by
          simpa [AscentSequence.apply_eq_getElem] using
            x.isAscentSequence.getElem_zero (by simp [x.length_toList])
        have hx1 : x 1 ≤ 1 := by
          have h := x.isAscentSequence.getElem_le_ascentCount_take_add_one
            (i := 1) (by simp [x.length_toList]) Nat.one_pos
          simpa [AscentSequence.apply_eq_getElem] using h
        ext i
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx1 with h10 | h11
        · fin_cases i <;> simp [h10, hx0, AscentSequence.apply_eq_getElem]
        · fin_cases i <;> simp [h11, hx0, AscentSequence.apply_eq_getElem]
      right_inv := fun b ↦ by cases b <;> rfl }
  simpa using Fintype.card_congr heq

/-- There are `5` ascent sequences of length `3` (the third Fishburn number). -/
@[simp]
theorem card_ascentSequence_three : Fintype.card (AscentSequence 3) = 5 := by
  let a0 : AscentSequence 3 := ⟨[0, 0, 0], rfl, by decide⟩
  let a1 : AscentSequence 3 := ⟨[0, 0, 1], rfl, by decide⟩
  let a2 : AscentSequence 3 := ⟨[0, 1, 0], rfl, by decide⟩
  let a3 : AscentSequence 3 := ⟨[0, 1, 1], rfl, by decide⟩
  let a4 : AscentSequence 3 := ⟨[0, 1, 2], rfl, by decide⟩
  have huniv : (Finset.univ : Finset (AscentSequence 3)) = {a0, a1, a2, a3, a4} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases x with ⟨l, hl, hasc⟩
    rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hl
    have h0 : x0 = 0 := hasc.getElem_zero (by simp)
    have h1 : x1 ≤ 1 := by
      simpa using hasc.getElem_le_ascentCount_take_add_one (i := 1) (by simp) Nat.one_pos
    have h2 : x2 ≤ (if x0 < x1 then 1 else 0) + 1 := by
      simpa using hasc.getElem_le_ascentCount_take_add_one (i := 2) (by simp) (by decide)
    subst h0
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl
    · have h2' : x2 ≤ 1 := by simpa using h2
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · have h2' : x2 ≤ 2 := by simpa using h2
      have h2cases : x2 = 0 ∨ x2 = 1 ∨ x2 = 2 := by omega
      rcases h2cases with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  rw [← Finset.card_univ, huniv]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [a3, a4]
  · simp [a2, a3, a4]
  · simp [a1, a2, a3, a4]
  · simp [a0, a1, a2, a3, a4]

/-- The word `[0, 1, 2, 1, 0]` is a primitive ascent sequence that contains the pattern `210`
(at indices `2 < 3 < 4`). -/
theorem isAscentSequence_witness_not_avoids210 :
    ([0, 1, 2, 1, 0] : List ℕ).IsPrimitiveAscentSequence ∧
      ¬ ([0, 1, 2, 1, 0] : List ℕ).Avoids210 := by
  decide

end Combinatorics
