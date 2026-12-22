module

public import PaperLib.Combinatorics.Words.InfiniteWord
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Pansiot's Binary Morphism and Permutation Frame Coding

This module constructs Pansiot's binary substitution morphism `InfiniteWord.pansiotStep` /
`InfiniteWord.pansiotMorph` (`0 ↦ 101101`, `1 ↦ 10`), its fixed-point infinite binary sequence
`InfiniteWord.pansiotBinary : ℕ → Bool`, factor avoidance bounds (`00` and `111` never occur),
and the `S₄` permutation frame coding `InfiniteWord.pansiotPerm`, `InfiniteWord.pansiotWordPerm`,
and `InfiniteWord.pansiotWord : ℕ → Fin 4`, all proved under standard Lean axioms.

## Main declarations

* `InfiniteWord.pansiotStep`, `InfiniteWord.pansiotMorph`, `InfiniteWord.pansiotIter`,
  `InfiniteWord.pansiotBinary`: Pansiot's binary morphism, finite iterates, and limit binary word.
* `InfiniteWord.pansiotMorph_avoids_false_false`,
  `InfiniteWord.pansiotMorph_avoids_true_true_true`: avoidance of `00` and `111` in images of
  `pansiotMorph` and all finite iterates `pansiotIter m`.
* `InfiniteWord.pansiotPerm`, `InfiniteWord.pansiotWordPerm`, `InfiniteWord.pansiotTau`:
  single-step `Equiv.Perm (Fin 4)` generators, word homomorphism, and conjugation by
  `(0 3 1)(2)`.
* `InfiniteWord.pansiotFrame`, `InfiniteWord.pansiotWord`: Pansiot's `4`-letter infinite word
  `ℕ → Fin 4` induced by the permutation frame action of `pansiotBinary`, together with the
  three-letter frame rigidity and factor-period characterization.

## Formalization notes

None.

## References

* Michał Dębski, Jarosław Grytczuk, Bartłomiej Pawlik, *Extensions and reductions of squarefree
  words*, arXiv:2209.08507 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace InfiniteWord

section PansiotMorphism

/-- Pansiot's binary substitution rule: `false ↦ [true, false, true, true, false, true]` and
`true ↦ [true, false]`. -/
def pansiotStep : Bool → List Bool
  | false => [true, false, true, true, false, true]
  | true => [true, false]

/-- Definitional unfolding of `InfiniteWord.pansiotStep`. -/
lemma pansiotStep_def (b : Bool) :
    pansiotStep b =
      if b then [true, false] else [true, false, true, true, false, true] := by
  cases b <;> rfl

/-- Pansiot's binary substitution morphism on `List Bool`. -/
def pansiotMorph (w : List Bool) : List Bool :=
  w.flatMap pansiotStep

/-- Definitional unfolding of `InfiniteWord.pansiotMorph`. -/
lemma pansiotMorph_def (w : List Bool) : pansiotMorph w = w.flatMap pansiotStep := by
  rfl

@[simp]
lemma pansiotMorph_nil : pansiotMorph [] = [] := by
  rfl

@[simp]
lemma pansiotMorph_cons (b : Bool) (w : List Bool) :
    pansiotMorph (b :: w) = pansiotStep b ++ pansiotMorph w := by
  rfl

@[simp]
lemma pansiotMorph_append (w₁ w₂ : List Bool) :
    pansiotMorph (w₁ ++ w₂) = pansiotMorph w₁ ++ pansiotMorph w₂ := by
  simp [pansiotMorph_def, List.flatMap_append]

/-- Monotonicity of `InfiniteWord.pansiotMorph` under the prefix order. -/
theorem pansiotMorph_prefix_of_prefix {w₁ w₂ : List Bool} (h : w₁ <+: w₂) :
    pansiotMorph w₁ <+: pansiotMorph w₂ := by
  rcases h with ⟨t, rfl⟩
  exact ⟨pansiotMorph t, (pansiotMorph_append w₁ t).symm⟩

/-- Monotonicity of `InfiniteWord.pansiotMorph` under the infix (factor) order. -/
theorem pansiotMorph_infix_of_infix {w₁ w₂ : List Bool} (h : w₁ <:+: w₂) :
    pansiotMorph w₁ <:+: pansiotMorph w₂ := by
  rcases h with ⟨l, r, rfl⟩
  exact ⟨pansiotMorph l, pansiotMorph r, by simp⟩

@[simp]
theorem count_false_pansiotMorph (w : List Bool) :
    (pansiotMorph w).count false = 2 * w.count false + w.count true := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [pansiotStep, ih] <;> omega

@[simp]
theorem count_true_pansiotMorph (w : List Bool) :
    (pansiotMorph w).count true = 4 * w.count false + w.count true := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [pansiotStep, ih] <;> omega

@[simp]
theorem length_pansiotMorph (w : List Bool) :
    (pansiotMorph w).length = 6 * w.count false + 2 * w.count true := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [pansiotStep, ih] <;> omega

/-- Length expansion lower bound `2 * |w| ≤ |pansiotMorph w|`. -/
theorem two_mul_length_le_length_pansiotMorph (w : List Bool) :
    2 * w.length ≤ (pansiotMorph w).length := by
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simp [pansiotStep] at * <;> omega

/-- The `m`-th finite Pansiot binary iterate starting from `[true]`. -/
def pansiotIter : ℕ → List Bool
  | 0 => [true]
  | m + 1 => pansiotMorph (pansiotIter m)

/-- Definitional equation for `InfiniteWord.pansiotIter`. -/
lemma pansiotIter_def (m : ℕ) :
    pansiotIter m = match m with | 0 => [true] | k + 1 => pansiotMorph (pansiotIter k) := by
  cases m <;> rfl

@[simp]
lemma pansiotIter_zero : pansiotIter 0 = [true] := by
  rfl

@[simp]
lemma pansiotIter_succ (m : ℕ) : pansiotIter (m + 1) = pansiotMorph (pansiotIter m) := by
  rfl

/-- Each iterate `pansiotIter m` is a prefix of `pansiotIter (m + 1)`. -/
theorem pansiotIter_prefix_succ (m : ℕ) : pansiotIter m <+: pansiotIter (m + 1) := by
  induction m with
  | zero => exact ⟨[false], rfl⟩
  | succ m ih => exact pansiotMorph_prefix_of_prefix ih

/-- Prefix monotonicity `m ≤ n → pansiotIter m <+: pansiotIter n`. -/
theorem pansiotIter_prefix_of_le {m n : ℕ} (h : m ≤ n) : pansiotIter m <+: pansiotIter n := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (pansiotIter_prefix_succ _)

/-- Exponential lower bound `2 ^ m ≤ (pansiotIter m).length`. -/
theorem two_pow_le_length_pansiotIter (m : ℕ) : 2 ^ m ≤ (pansiotIter m).length := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      2 ^ (m + 1) = 2 * 2 ^ m := by ring
      _ ≤ 2 * (pansiotIter m).length := Nat.mul_le_mul_left 2 ih
      _ ≤ (pansiotIter (m + 1)).length := two_mul_length_le_length_pansiotMorph _

/-- The infinite Pansiot binary word `ℕ → Bool`, defined as the limit of `pansiotIter m`. -/
def pansiotBinary (n : ℕ) : Bool :=
  (pansiotIter (n + 1))[n]'(by
    have h1 : n < 2 ^ (n + 1) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))
    exact h1.trans_le (two_pow_le_length_pansiotIter (n + 1)))

/-- Definitional equation for `InfiniteWord.pansiotBinary`. -/
lemma pansiotBinary_def (n : ℕ) :
    pansiotBinary n = (pansiotIter (n + 1))[n]'(by
      have h1 : n < 2 ^ (n + 1) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))
      exact h1.trans_le (two_pow_le_length_pansiotIter (n + 1))) := by
  rfl

/-- Agreement between `pansiotBinary n` and `(pansiotIter m)[n]` when
`n < (pansiotIter m).length`. -/
theorem pansiotBinary_eq_getElem {m n : ℕ} (hn : n < (pansiotIter m).length) :
    pansiotBinary n = (pansiotIter m)[n] := by
  rw [pansiotBinary_def]
  rcases le_total m (n + 1) with hle | hle
  · exact ((pansiotIter_prefix_of_le hle).getElem hn).symm
  · exact (pansiotIter_prefix_of_le hle).getElem _

/-- Every contiguous slice of `pansiotBinary` lying inside `(pansiotIter m).length` is an infix of
`pansiotIter m`. -/
theorem infSlice_pansiotBinary_infix_pansiotIter {i L m : ℕ}
    (hm : i + L ≤ (pansiotIter m).length) :
    infSlice pansiotBinary i L <:+: pansiotIter m := by
  refine ⟨(pansiotIter m).take i, (pansiotIter m).drop (i + L), ?_⟩
  have hmid : ((pansiotIter m).drop i).take L = infSlice pansiotBinary i L := by
    refine List.ext_getElem (by simp; omega) fun j hj₁ hj₂ ↦ ?_
    rw [List.getElem_take, List.getElem_drop, getElem_infSlice,
      pansiotBinary_eq_getElem (m := m) (by simp at hj₂; omega)]
  rw [← hmid, List.append_assoc]
  conv_rhs => rw [← List.take_append_drop i (pansiotIter m)]
  congr 1
  conv_rhs => rw [← List.take_append_drop L ((pansiotIter m).drop i), List.drop_drop]

private def hasAdjFalse : List Bool → Bool
  | false :: false :: _ => true
  | _ :: rest => hasAdjFalse rest
  | [] => false

private lemma hasAdjFalse_cons_of_eq_true {a : Bool} {w : List Bool}
    (h : hasAdjFalse w = true) : hasAdjFalse (a :: w) = true := by
  cases a <;> cases w with
  | nil => cases h
  | cons b w => cases b <;> first | rfl | exact h

private lemma hasAdjFalse_of_infix {w : List Bool} (h : [false, false] <:+: w) :
    hasAdjFalse w = true := by
  rcases h with ⟨l, r, hlr⟩
  subst hlr
  induction l with
  | nil => rfl
  | cons a l ih => exact hasAdjFalse_cons_of_eq_true ih

private lemma hasAdjFalse_eq_false_of_not_infix {w : List Bool}
    (h : ¬ [false, false] <:+: w) : hasAdjFalse w = false := by
  match w with
  | [] | [false] | [true] => rfl
  | false :: false :: rest => exact absurd ⟨[], rest, rfl⟩ h
  | false :: true :: rest =>
    exact hasAdjFalse_eq_false_of_not_infix (w := true :: rest)
      fun h' ↦ h (h'.trans ⟨[false], [], by simp⟩)
  | true :: b :: rest =>
    exact hasAdjFalse_eq_false_of_not_infix (w := b :: rest)
      fun h' ↦ h (h'.trans ⟨[true], [], by simp⟩)

private def hasThreeTrue : List Bool → Bool
  | true :: true :: true :: _ => true
  | _ :: rest => hasThreeTrue rest
  | [] => false

private lemma hasThreeTrue_cons_of_eq_true {a : Bool} {w : List Bool}
    (h : hasThreeTrue w = true) : hasThreeTrue (a :: w) = true := by
  cases a <;> cases w with
  | nil => cases h
  | cons b w =>
    cases b <;> cases w with
    | nil => cases h
    | cons c w => cases c <;> first | rfl | exact h

private lemma hasThreeTrue_of_infix {w : List Bool} (h : [true, true, true] <:+: w) :
    hasThreeTrue w = true := by
  rcases h with ⟨l, r, hlr⟩
  subst hlr
  induction l with
  | nil => rfl
  | cons a l ih => exact hasThreeTrue_cons_of_eq_true ih

private lemma hasThreeTrue_eq_false_of_not_infix {w : List Bool}
    (h : ¬ [true, true, true] <:+: w) : hasThreeTrue w = false := by
  match w with
  | [] => rfl
  | [a] => cases a <;> rfl
  | [a, b] => cases a <;> cases b <;> rfl
  | true :: true :: true :: rest => exact absurd ⟨[], rest, rfl⟩ h
  | true :: true :: false :: rest =>
    exact hasThreeTrue_eq_false_of_not_infix (w := true :: false :: rest)
      fun h' ↦ h (h'.trans ⟨[true], [], by simp⟩)
  | true :: false :: c :: rest =>
    exact hasThreeTrue_eq_false_of_not_infix (w := false :: c :: rest)
      fun h' ↦ h (h'.trans ⟨[true], [], by simp⟩)
  | false :: b :: c :: rest =>
    exact hasThreeTrue_eq_false_of_not_infix (w := b :: c :: rest)
      fun h' ↦ h (h'.trans ⟨[false], [], by simp⟩)

private lemma pansiotStep_starts_with (b : Bool) :
    ∃ rest, pansiotStep b = true :: false :: rest := by
  cases b <;> [exact ⟨[true, true, false, true], rfl⟩; exact ⟨[], rfl⟩]

private lemma pansiotMorph_starts_with (c : Bool) (w : List Bool) :
    ∃ rest, pansiotMorph (c :: w) = true :: false :: rest := by
  obtain ⟨r, hr⟩ := pansiotStep_starts_with c
  exact ⟨r ++ pansiotMorph w, by rw [pansiotMorph_cons, hr]; rfl⟩

/-- Every image `pansiotMorph w` avoids `[false, false]`. -/
theorem pansiotMorph_avoids_false_false (w : List Bool) :
    ¬ [false, false] <:+: pansiotMorph w := by
  have hmain : ∀ u : List Bool, hasAdjFalse (pansiotMorph u) = false := by
    intro u
    induction u with
    | nil => rfl
    | cons b u ih =>
      cases u with
      | nil => cases b <;> rfl
      | cons c u' =>
        obtain ⟨rest, hrest⟩ := pansiotMorph_starts_with c u'
        rw [hrest] at ih
        rw [pansiotMorph_cons, hrest]
        cases b <;> exact ih
  intro h
  have := hasAdjFalse_of_infix h
  rw [hmain] at this
  cases this

/-- Every image `pansiotMorph w` avoids `[true, true, true]`. -/
theorem pansiotMorph_avoids_true_true_true (w : List Bool) :
    ¬ [true, true, true] <:+: pansiotMorph w := by
  have hmain : ∀ u : List Bool, hasThreeTrue (pansiotMorph u) = false := by
    intro u
    induction u with
    | nil => rfl
    | cons b u ih =>
      cases u with
      | nil => cases b <;> rfl
      | cons c u' =>
        obtain ⟨rest, hrest⟩ := pansiotMorph_starts_with c u'
        rw [hrest] at ih
        rw [pansiotMorph_cons, hrest]
        cases b <;> exact ih
  intro h
  have := hasThreeTrue_of_infix h
  rw [hmain] at this
  cases this

/-- Every finite iterate `pansiotIter m` avoids `[false, false]`. -/
theorem pansiotIter_avoids_false_false (m : ℕ) : ¬ [false, false] <:+: pansiotIter m := by
  cases m with
  | zero => decide
  | succ m => exact pansiotMorph_avoids_false_false _

/-- Every finite iterate `pansiotIter m` avoids `[true, true, true]`. -/
theorem pansiotIter_avoids_true_true_true (m : ℕ) :
    ¬ [true, true, true] <:+: pansiotIter m := by
  cases m with
  | zero => decide
  | succ m => exact pansiotMorph_avoids_true_true_true _

private lemma infix_cons_self {α : Type*} (a : α) (w : List α) : w <:+: a :: w :=
  ⟨[a], [], by simp⟩

/-- Counting bound on `false` in any binary word avoiding `[false, false]`. -/
theorem two_mul_count_false_le_length_add_one {w : List Bool}
    (hw : ¬ [false, false] <:+: w) : 2 * w.count false ≤ w.length + 1 := by
  match w with
  | [] => simp
  | [a] => cases a <;> simp
  | a :: b :: w =>
    have hw' : ¬ [false, false] <:+: w :=
      fun h ↦ hw (h.trans ((infix_cons_self b w).trans (infix_cons_self a _)))
    have hbw : ¬ [false, false] <:+: (b :: w) :=
      fun h ↦ hw (h.trans (infix_cons_self a _))
    cases a <;> cases b
    · exact absurd ⟨[], w, rfl⟩ hw
    · have := two_mul_count_false_le_length_add_one hw'
      simp at this ⊢; omega
    · have := two_mul_count_false_le_length_add_one hbw
      simp at this ⊢; omega
    · have := two_mul_count_false_le_length_add_one hw'
      simp at this ⊢; omega

/-- Length bound on any binary word avoiding `[true, true, true]` in terms of its `false`
count. -/
theorem length_le_three_mul_count_false_add_two {w : List Bool}
    (hw : ¬ [true, true, true] <:+: w) : w.length ≤ 3 * w.count false + 2 := by
  match w with
  | [] => simp
  | [a] => simp
  | [a, b] => simp
  | a :: b :: c :: rest =>
    have hbc : ¬ [true, true, true] <:+: (b :: c :: rest) :=
      fun h ↦ hw (h.trans (infix_cons_self a _))
    have hc : ¬ [true, true, true] <:+: (c :: rest) :=
      fun h ↦ hbc (h.trans (infix_cons_self b _))
    have hrest : ¬ [true, true, true] <:+: rest :=
      fun h ↦ hc (h.trans (infix_cons_self c _))
    cases a
    · have := length_le_three_mul_count_false_add_two hbc
      simp at this ⊢; omega
    · cases b
      · have := length_le_three_mul_count_false_add_two hc
        simp at this ⊢; omega
      · cases c
        · have := length_le_three_mul_count_false_add_two hrest
          simp at this ⊢; omega
        · exact absurd ⟨[], rest, rfl⟩ hw

/-- Any finite slice of `pansiotBinary` avoids `[false, false]`. -/
theorem infSlice_pansiotBinary_avoids_false_false (i L : ℕ) :
    ¬ [false, false] <:+: infSlice pansiotBinary i L := by
  have hm := infSlice_pansiotBinary_infix_pansiotIter (i := i) (L := L) (m := i + L)
    (by
      have h1 : i + L ≤ 2 ^ (i + L) := by
        simpa using Nat.lt_two_pow_self (n := i + L) |>.le
      exact h1.trans (two_pow_le_length_pansiotIter (i + L)))
  exact fun h ↦ pansiotIter_avoids_false_false (i + L) (h.trans hm)

/-- Any finite slice of `pansiotBinary` avoids `[true, true, true]`. -/
theorem infSlice_pansiotBinary_avoids_true_true_true (i L : ℕ) :
    ¬ [true, true, true] <:+: infSlice pansiotBinary i L := by
  have hm := infSlice_pansiotBinary_infix_pansiotIter (i := i) (L := L) (m := i + L)
    (by
      have h1 : i + L ≤ 2 ^ (i + L) := by
        simpa using Nat.lt_two_pow_self (n := i + L) |>.le
      exact h1.trans (two_pow_le_length_pansiotIter (i + L)))
  exact fun h ↦ pansiotIter_avoids_true_true_true (i + L) (h.trans hm)

end PansiotMorphism

section PermutationFrameCoding

/-- Single-letter permutation generator on `Fin 4` in Pansiot's frame coding:
`false ↦ (0 ↦ 1 ↦ 2 ↦ 0, 3 ↦ 3)` and `true ↦ (0 ↦ 1 ↦ 2 ↦ 3 ↦ 0)`. -/
def pansiotPerm (b : Bool) : Equiv.Perm (Fin 4) :=
  if b then
    ⟨fun | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0,
     fun | 0 => 3 | 1 => 0 | 2 => 1 | 3 => 2, by decide, by decide⟩
  else
    ⟨fun | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3,
     fun | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 3, by decide, by decide⟩

/-- Definitional unfolding of `InfiniteWord.pansiotPerm`. -/
lemma pansiotPerm_def (b : Bool) :
    pansiotPerm b = if b then
      ⟨fun | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0,
       fun | 0 => 3 | 1 => 0 | 2 => 1 | 3 => 2, by decide, by decide⟩
    else
      ⟨fun | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3,
       fun | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 3, by decide, by decide⟩ := by
  rfl

/-- Evaluation of `pansiotPerm` at `0` is always `1`. -/
@[simp]
lemma pansiotPerm_apply_zero (b : Bool) : pansiotPerm b 0 = 1 := by
  cases b <;> decide

/-- Evaluation of `pansiotPerm` at `1` is always `2`. -/
@[simp]
lemma pansiotPerm_apply_one (b : Bool) : pansiotPerm b 1 = 2 := by
  cases b <;> decide

/-- Evaluation of `pansiotPerm` at `2` distinguishes `false` (`0`) and `true` (`3`). -/
@[simp]
lemma pansiotPerm_apply_two (b : Bool) : pansiotPerm b 2 = if b then 3 else 0 := by
  cases b <;> decide

/-- Evaluation of `pansiotPerm` at `3` distinguishes `false` (`3`) and `true` (`0`). -/
@[simp]
lemma pansiotPerm_apply_three (b : Bool) : pansiotPerm b 3 = if b then 0 else 3 := by
  cases b <;> decide

/-- Product of `pansiotPerm` along a finite binary word `u : List Bool`. -/
def pansiotWordPerm (u : List Bool) : Equiv.Perm (Fin 4) :=
  u.foldl (fun p b ↦ p * pansiotPerm b) 1

/-- Definitional unfolding of `InfiniteWord.pansiotWordPerm`. -/
lemma pansiotWordPerm_def (u : List Bool) :
    pansiotWordPerm u = u.foldl (fun p b ↦ p * pansiotPerm b) 1 := by
  rfl

private lemma foldl_pansiotPerm_eq (u : List Bool) (a : Equiv.Perm (Fin 4)) :
    u.foldl (fun p b ↦ p * pansiotPerm b) a = a * pansiotWordPerm u := by
  induction u generalizing a with
  | nil => simp [pansiotWordPerm]
  | cons b u ih =>
    simp only [pansiotWordPerm, List.foldl_cons, one_mul] at ih ⊢
    rw [ih (a * pansiotPerm b), ih (pansiotPerm b), mul_assoc]

@[simp]
lemma pansiotWordPerm_nil : pansiotWordPerm [] = 1 := by
  rfl

@[simp]
lemma pansiotWordPerm_cons (b : Bool) (u : List Bool) :
    pansiotWordPerm (b :: u) = pansiotPerm b * pansiotWordPerm u := by
  simpa [pansiotWordPerm] using foldl_pansiotPerm_eq u (pansiotPerm b)

@[simp]
theorem pansiotWordPerm_append (u v : List Bool) :
    pansiotWordPerm (u ++ v) = pansiotWordPerm u * pansiotWordPerm v := by
  rw [pansiotWordPerm, List.foldl_append]
  exact foldl_pansiotPerm_eq v (u.foldl (fun p b ↦ p * pansiotPerm b) 1)

/-- Conjugation permutation `τ = (0 3 1)(2)` relating `pansiotMorph` to single-step generators. -/
def pansiotTau : Equiv.Perm (Fin 4) :=
  ⟨fun | 0 => 3 | 1 => 0 | 2 => 2 | 3 => 1,
   fun | 0 => 1 | 1 => 3 | 2 => 2 | 3 => 0, by decide, by decide⟩

/-- Definitional unfolding of `InfiniteWord.pansiotTau`. -/
lemma pansiotTau_def :
    pansiotTau =
      ⟨fun | 0 => 3 | 1 => 0 | 2 => 2 | 3 => 1,
       fun | 0 => 1 | 1 => 3 | 2 => 2 | 3 => 0, by decide, by decide⟩ := by
  rfl

/-- Conjugation identity for `pansiotStep` under `pansiotTau = (0 3 1)(2)`. -/
theorem pansiotWordPerm_pansiotStep (b : Bool) :
    pansiotWordPerm (pansiotStep b) = pansiotTau * pansiotPerm b * pansiotTau⁻¹ := by
  cases b <;> ext i <;> fin_cases i <;> rfl

/-- Conjugation identity for `pansiotMorph` on arbitrary binary words. -/
theorem pansiotWordPerm_pansiotMorph (u : List Bool) :
    pansiotWordPerm (pansiotMorph u) = pansiotTau * pansiotWordPerm u * pansiotTau⁻¹ := by
  induction u with
  | nil => simp
  | cons b u ih =>
    rw [pansiotMorph_cons, pansiotWordPerm_append, pansiotWordPerm_pansiotStep, ih,
      pansiotWordPerm_cons]
    group

/-- `pansiotMorph` preserves triviality of the frame permutation `pansiotWordPerm`. -/
theorem pansiotWordPerm_pansiotMorph_eq_one_iff (u : List Bool) :
    pansiotWordPerm (pansiotMorph u) = 1 ↔ pansiotWordPerm u = 1 := by
  rw [pansiotWordPerm_pansiotMorph]
  constructor
  · intro h
    have h' := congrArg (fun x ↦ pansiotTau⁻¹ * x * pansiotTau) h
    simpa [mul_assoc] using h'
  · intro h
    simp [h]

/-- Conjugate words have simultaneously trivial or nontrivial frame permutations. -/
theorem pansiotWordPerm_eq_one_iff_of_conj {pref A B : List Bool}
    (h : pref ++ A = B ++ pref) : pansiotWordPerm A = 1 ↔ pansiotWordPerm B = 1 := by
  have hp := congrArg pansiotWordPerm h
  rw [pansiotWordPerm_append, pansiotWordPerm_append] at hp
  constructor
  · intro hA
    rw [hA, mul_one] at hp
    simpa [mul_assoc] using congrArg (· * (pansiotWordPerm pref)⁻¹) hp.symm
  · intro hB
    rw [hB, one_mul] at hp
    simpa [mul_assoc] using congrArg ((pansiotWordPerm pref)⁻¹ * ·) hp

/-- The frame permutation at index `n` along `pansiotBinary`. -/
def pansiotFrame (n : ℕ) : Equiv.Perm (Fin 4) :=
  pansiotWordPerm (infSlice pansiotBinary 0 n)

/-- Definitional unfolding of `InfiniteWord.pansiotFrame`. -/
lemma pansiotFrame_def (n : ℕ) :
    pansiotFrame n = pansiotWordPerm (infSlice pansiotBinary 0 n) := by
  rfl

@[simp]
lemma pansiotFrame_zero : pansiotFrame 0 = 1 := by
  simp [pansiotFrame_def]

/-- Recurrence relation for `InfiniteWord.pansiotFrame`. -/
theorem pansiotFrame_succ (n : ℕ) :
    pansiotFrame (n + 1) = pansiotFrame n * pansiotPerm (pansiotBinary n) := by
  rw [pansiotFrame_def, pansiotFrame_def, infSlice_add, pansiotWordPerm_append]
  simp

/-- Multiplicative cocycle law for `InfiniteWord.pansiotFrame`. -/
theorem pansiotFrame_add (i d : ℕ) :
    pansiotFrame (i + d) = pansiotFrame i * pansiotWordPerm (infSlice pansiotBinary i d) := by
  rw [pansiotFrame_def, pansiotFrame_def, infSlice_add, zero_add, pansiotWordPerm_append]

/-- Pansiot's `7/5`-power-free infinite quaternary word `ℕ → Fin 4`, obtained by evaluating
the frame permutation `pansiotFrame n` at `0`. -/
def pansiotWord (n : ℕ) : Fin 4 :=
  pansiotFrame n 0

/-- Definitional unfolding of `InfiniteWord.pansiotWord`. -/
lemma pansiotWord_def (n : ℕ) : pansiotWord n = pansiotFrame n 0 := by
  rfl

/-- Initial value `pansiotWord 0 = 0`. -/
@[simp]
lemma pansiotWord_zero : pansiotWord 0 = 0 := by
  simp [pansiotWord_def]

/-- Initial value `pansiotWord 1 = 1`. -/
@[simp]
lemma pansiotWord_one : pansiotWord 1 = 1 := by
  rw [pansiotWord_def, pansiotFrame_succ, pansiotFrame_zero, one_mul]
  exact pansiotPerm_apply_zero _

/-- Initial value `pansiotWord 2 = 2`. -/
@[simp]
lemma pansiotWord_two : pansiotWord 2 = 2 := by
  rw [pansiotWord_def, pansiotFrame_succ, pansiotFrame_succ, pansiotFrame_zero, one_mul]
  rw [Equiv.Perm.mul_apply, pansiotPerm_apply_zero, pansiotPerm_apply_one]

private lemma pansiotBinary_zero_eq : pansiotBinary 0 = true := by
  rw [pansiotBinary_eq_getElem (m := 1) (by decide)]
  rfl

private lemma pansiotBinary_one_eq : pansiotBinary 1 = false := by
  rw [pansiotBinary_eq_getElem (m := 1) (by decide)]
  rfl

private lemma pansiotBinary_two_eq : pansiotBinary 2 = true := by
  rw [pansiotBinary_eq_getElem (m := 2) (by decide)]
  rfl

private lemma pansiotBinary_three_eq : pansiotBinary 3 = false := by
  rw [pansiotBinary_eq_getElem (m := 2) (by decide)]
  rfl

/-- Initial value `pansiotWord 3 = 3`. -/
@[simp]
lemma pansiotWord_three : pansiotWord 3 = 3 := by
  rw [pansiotWord_def, pansiotFrame_succ, pansiotFrame_succ, pansiotFrame_succ,
    pansiotFrame_zero, one_mul]
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, pansiotPerm_apply_zero, pansiotPerm_apply_one,
    pansiotBinary_zero_eq, pansiotPerm_apply_two]
  rfl

/-- Initial value `pansiotWord 4 = 1`. -/
@[simp]
lemma pansiotWord_four : pansiotWord 4 = 1 := by
  rw [pansiotWord_def, pansiotFrame_succ, pansiotFrame_succ, pansiotFrame_succ,
    pansiotFrame_succ, pansiotFrame_zero, one_mul]
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, pansiotPerm_apply_zero,
    pansiotPerm_apply_one, pansiotBinary_one_eq, pansiotPerm_apply_two, pansiotBinary_zero_eq]
  rfl

/-- Frame evaluation at offset `0`: `pansiotWord i = pansiotFrame i 0`. -/
theorem pansiotWord_add_zero (i : ℕ) : pansiotWord i = pansiotFrame i 0 := by
  rfl

/-- Frame evaluation at offset `1`: `pansiotWord (i + 1) = pansiotFrame i 1`. -/
theorem pansiotWord_add_one (i : ℕ) : pansiotWord (i + 1) = pansiotFrame i 1 := by
  rw [pansiotWord_def, pansiotFrame_succ, Equiv.Perm.mul_apply, pansiotPerm_apply_zero]

/-- Frame evaluation at offset `2`: `pansiotWord (i + 2) = pansiotFrame i 2`. -/
theorem pansiotWord_add_two (i : ℕ) : pansiotWord (i + 2) = pansiotFrame i 2 := by
  rw [pansiotWord_def, pansiotFrame_succ, pansiotFrame_succ, Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply, pansiotPerm_apply_zero, pansiotPerm_apply_one]

/-- Frame evaluation at offset `3`:
`pansiotWord (i + 3) = pansiotFrame i (if pansiotBinary i then 3 else 0)`. -/
theorem pansiotWord_add_three (i : ℕ) :
    pansiotWord (i + 3) = pansiotFrame i (if pansiotBinary i then 3 else 0) := by
  rw [pansiotWord_def, pansiotFrame_succ, pansiotFrame_succ, pansiotFrame_succ,
    Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, pansiotPerm_apply_zero,
    pansiotPerm_apply_one, pansiotPerm_apply_two]

/-- Any two letters at distance `2` in `pansiotWord` are distinct:
`pansiotWord n ≠ pansiotWord (n + 2)`. -/
theorem pansiotWord_ne_add_two (n : ℕ) : pansiotWord n ≠ pansiotWord (n + 2) := by
  rw [pansiotWord_add_zero, pansiotWord_add_two]
  intro h
  exact absurd ((pansiotFrame n).injective h) (by decide)

private lemma perm_fin4_eq_of_eq_012 {g h : Equiv.Perm (Fin 4)}
    (h0 : g 0 = h 0) (h1 : g 1 = h 1) (h2 : g 2 = h 2) : g = h := by
  ext i
  fin_cases i
  · exact congrArg Fin.val h0
  · exact congrArg Fin.val h1
  · exact congrArg Fin.val h2
  · have hm : ∀ x : Fin 4, x = g 0 ∨ x = g 1 ∨ x = g 2 ∨ x = g 3 := by
      intro x
      obtain ⟨k, hk⟩ := g.surjective x
      fin_cases k
      · left; exact hk.symm
      · right; left; exact hk.symm
      · right; right; left; exact hk.symm
      · right; right; right; exact hk.symm
    rcases hm (h 3) with e | e | e | e
    · exfalso; exact absurd (h.injective (e.trans h0)) (by decide)
    · exfalso; exact absurd (h.injective (e.trans h1)) (by decide)
    · exfalso; exact absurd (h.injective (e.trans h2)) (by decide)
    · exact congrArg Fin.val e.symm

private lemma infSlice_getElem_eq_of_eq {α : Type*} {w : ℕ → α} {i j L r : ℕ}
    (h : infSlice w i L = infSlice w j L) (hr : r < L) : w (i + r) = w (j + r) := by
  have h1 : r < (infSlice w i L).length := by rw [length_infSlice]; exact hr
  have h2 : r < (infSlice w j L).length := by rw [length_infSlice]; exact hr
  have hget := congrArg (·[r]?) h
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    getElem_infSlice, getElem_infSlice] at hget
  exact Option.some.inj hget

/-- **Frame rigidity and binary-period correspondence**: for `k : ℕ`, `i : ℕ`, and `n ≥ 1`,
two slices of `pansiotWord` of length `k + 3` starting at `i` and `i + n` agree if and only if
the permutation product over `infSlice pansiotBinary i n` is trivial and the length-`k` binary
slices `infSlice pansiotBinary i k` and `infSlice pansiotBinary (i + n) k` agree. -/
theorem pansiotWord_match_ge_three_iff (i n k : ℕ) :
    infSlice pansiotWord i (k + 3) = infSlice pansiotWord (i + n) (k + 3) ↔
      pansiotWordPerm (infSlice pansiotBinary i n) = 1 ∧
        infSlice pansiotBinary i k = infSlice pansiotBinary (i + n) k := by
  constructor
  · intro h
    have hf0 : pansiotFrame i 0 = pansiotFrame (i + n) 0 := by
      simpa only [pansiotWord_add_zero, Nat.add_zero] using
        infSlice_getElem_eq_of_eq h (by omega : 0 < k + 3)
    have hf1 : pansiotFrame i 1 = pansiotFrame (i + n) 1 := by
      simpa only [pansiotWord_add_one] using infSlice_getElem_eq_of_eq h (by omega : 1 < k + 3)
    have hf2 : pansiotFrame i 2 = pansiotFrame (i + n) 2 := by
      simpa only [pansiotWord_add_two] using infSlice_getElem_eq_of_eq h (by omega : 2 < k + 3)
    have hfeq : pansiotFrame i = pansiotFrame (i + n) := perm_fin4_eq_of_eq_012 hf0 hf1 hf2
    have hperm1 : pansiotWordPerm (infSlice pansiotBinary i n) = 1 := by
      rw [pansiotFrame_add] at hfeq
      have := congrArg ((pansiotFrame i)⁻¹ * ·) hfeq
      simpa [mul_assoc] using this.symm
    refine ⟨hperm1, List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_⟩
    have hj : j < k := by simpa using hj₁
    have hframe_j : pansiotFrame (i + j) = pansiotFrame (i + n + j) := by
      clear hj₁ hj₂
      induction j with
      | zero => simpa using hfeq
      | succ j ih =>
        have hjm : j < k := by omega
        have hstep := ih hjm
        have hw3 : pansiotWord (i + j + 3) = pansiotWord (i + n + j + 3) := by
          simpa only [Nat.add_assoc] using infSlice_getElem_eq_of_eq h (by omega : j + 3 < k + 3)
        rw [pansiotWord_add_three, pansiotWord_add_three, hstep] at hw3
        have hbin : pansiotBinary (i + j) = pansiotBinary (i + n + j) := by
          have hinj := (pansiotFrame (i + n + j)).injective hw3
          cases h1 : pansiotBinary (i + j) <;> cases h2 : pansiotBinary (i + n + j) <;>
            simp_all
        rw [← Nat.add_assoc, ← Nat.add_assoc, pansiotFrame_succ, pansiotFrame_succ, hstep, hbin]
    have hw3 : pansiotWord (i + j + 3) = pansiotWord (i + n + j + 3) := by
      simpa only [Nat.add_assoc] using infSlice_getElem_eq_of_eq h (by omega : j + 3 < k + 3)
    rw [pansiotWord_add_three, pansiotWord_add_three, hframe_j] at hw3
    have hinj := (pansiotFrame (i + n + j)).injective hw3
    rw [getElem_infSlice, getElem_infSlice]
    cases h1 : pansiotBinary (i + j) <;> cases h2 : pansiotBinary (i + n + j) <;> simp_all
  · rintro ⟨hperm1, hbin⟩
    have hfeq : pansiotFrame i = pansiotFrame (i + n) := by
      rw [pansiotFrame_add, hperm1, mul_one]
    have hframes : ∀ r ≤ k, pansiotFrame (i + r) = pansiotFrame (i + n + r) := fun r hr ↦ by
      induction r with
      | zero => simpa using hfeq
      | succ r ih =>
        have hrk : r < k := by omega
        have hbin_r : pansiotBinary (i + r) = pansiotBinary (i + n + r) :=
          infSlice_getElem_eq_of_eq hbin hrk
        rw [← Nat.add_assoc, ← Nat.add_assoc, pansiotFrame_succ, pansiotFrame_succ, ih hrk.le,
          hbin_r]
    refine List.ext_getElem (by simp) fun r hr₁ hr₂ ↦ ?_
    have hrk : r < k + 3 := by simpa using hr₁
    rw [getElem_infSlice, getElem_infSlice]
    rcases (by omega : r ≤ k ∨ r = k + 1 ∨ r = k + 2) with hle | rfl | rfl
    · have hf := hframes r hle
      rw [pansiotWord_add_zero, pansiotWord_add_zero, hf]
    · have hf := hframes k le_rfl
      rw [show i + (k + 1) = i + k + 1 by omega, show i + n + (k + 1) = i + n + k + 1 by omega,
        pansiotWord_add_one, pansiotWord_add_one, hf]
    · have hf := hframes k le_rfl
      rw [show i + (k + 2) = i + k + 2 by omega, show i + n + (k + 2) = i + n + k + 2 by omega,
        pansiotWord_add_two, pansiotWord_add_two, hf]

private lemma pansiotPerm_short_match_two_three_aux :
    ∀ b0 b1 b2 : Bool,
      hasAdjFalse [b0, b1, b2] = false →
      hasThreeTrue [b0, b1, b2] = false →
      ¬ ((pansiotPerm b0 * pansiotPerm b1 * pansiotPerm b2) 0 = 0 ∧
         (pansiotPerm b0 * pansiotPerm b1 * pansiotPerm b2) 1 = 1) := by
  decide

private lemma pansiotPerm_short_match_two_four_aux :
    ∀ b0 b1 b2 b3 : Bool,
      hasAdjFalse [b0, b1, b2, b3] = false →
      hasThreeTrue [b0, b1, b2, b3] = false →
      ¬ ((pansiotPerm b0 * pansiotPerm b1 * pansiotPerm b2 * pansiotPerm b3) 0 = 0 ∧
         (pansiotPerm b0 * pansiotPerm b1 * pansiotPerm b2 * pansiotPerm b3) 1 = 1) := by
  decide

private lemma infSlice_three_eq (w : ℕ → Bool) (i : ℕ) :
    infSlice w i 3 = [w i, w (i + 1), w (i + 2)] := by
  rfl

private lemma infSlice_four_eq (w : ℕ → Bool) (i : ℕ) :
    infSlice w i 4 = [w i, w (i + 1), w (i + 2), w (i + 3)] := by
  rfl

/-- Period-length lower bounds when two factors of `pansiotWord` share a prefix of length `1` or
`2`: matching of length `1` at distance `n ≥ 1` forces `3 ≤ n`, and matching of length `2` forces
`5 ≤ n`. -/
theorem pansiotWord_match_one_or_two_cases (i n p : ℕ) (hn : 1 ≤ n)
    (hp : p = 1 ∨ p = 2) (hmatch : infSlice pansiotWord i p = infSlice pansiotWord (i + n) p) :
    (p = 1 → 3 ≤ n) ∧ (p = 2 → 5 ≤ n) := by
  have h0 : pansiotWord i = pansiotWord (i + n) := by
    simpa only [Nat.add_zero] using infSlice_getElem_eq_of_eq hmatch (by omega : 0 < p)
  have hne1 : n ≠ 1 := by
    rintro rfl
    rw [pansiotWord_add_zero, pansiotWord_add_one] at h0
    exact absurd ((pansiotFrame i).injective h0) (by decide)
  have hne2 : n ≠ 2 := by
    rintro rfl
    exact pansiotWord_ne_add_two i h0
  refine ⟨fun _ ↦ by omega, fun hp2 ↦ ?_⟩
  subst hp2
  have h1 : pansiotWord (i + 1) = pansiotWord (i + n + 1) :=
    infSlice_getElem_eq_of_eq hmatch (by omega : 1 < 2)
  have hne3 : n ≠ 3 := by
    rintro rfl
    rw [pansiotWord_add_zero, pansiotWord_def,
      show i + 3 = ((i + 1) + 1) + 1 by omega,
      pansiotFrame_succ, pansiotFrame_succ, pansiotFrame_succ,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at h0
    rw [pansiotWord_add_one, pansiotWord_def,
      show i + 3 + 1 = (((i + 1) + 1) + 1) + 1 by omega,
      pansiotFrame_succ, pansiotFrame_succ, pansiotFrame_succ, pansiotFrame_succ,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      pansiotPerm_apply_zero] at h1
    have hf0 := (pansiotFrame i).injective h0
    have hf1 := (pansiotFrame i).injective h1
    have hadj : hasAdjFalse [pansiotBinary i, pansiotBinary (i + 1), pansiotBinary (i + 2)] =
        false := by
      rw [← infSlice_three_eq]
      exact hasAdjFalse_eq_false_of_not_infix (infSlice_pansiotBinary_avoids_false_false i 3)
    have httt : hasThreeTrue [pansiotBinary i, pansiotBinary (i + 1), pansiotBinary (i + 2)] =
        false := by
      rw [← infSlice_three_eq]
      exact hasThreeTrue_eq_false_of_not_infix (infSlice_pansiotBinary_avoids_true_true_true i 3)
    exact pansiotPerm_short_match_two_three_aux (pansiotBinary i) (pansiotBinary (i + 1))
      (pansiotBinary (i + 2)) hadj httt
      ⟨by simpa [Equiv.Perm.mul_apply] using hf0.symm,
       by simpa [Equiv.Perm.mul_apply] using hf1.symm⟩
  have hne4 : n ≠ 4 := by
    rintro rfl
    rw [pansiotWord_add_zero, pansiotWord_def,
      show i + 4 = (((i + 1) + 1) + 1) + 1 by omega,
      pansiotFrame_succ, pansiotFrame_succ, pansiotFrame_succ, pansiotFrame_succ,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply] at h0
    rw [pansiotWord_add_one, pansiotWord_def,
      show i + 4 + 1 = ((((i + 1) + 1) + 1) + 1) + 1 by omega,
      pansiotFrame_succ, pansiotFrame_succ, pansiotFrame_succ, pansiotFrame_succ,
      pansiotFrame_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, pansiotPerm_apply_zero] at h1
    have hf0 := (pansiotFrame i).injective h0
    have hf1 := (pansiotFrame i).injective h1
    have hadj : hasAdjFalse [pansiotBinary i, pansiotBinary (i + 1), pansiotBinary (i + 2),
        pansiotBinary (i + 3)] = false := by
      rw [← infSlice_four_eq]
      exact hasAdjFalse_eq_false_of_not_infix (infSlice_pansiotBinary_avoids_false_false i 4)
    have httt : hasThreeTrue [pansiotBinary i, pansiotBinary (i + 1), pansiotBinary (i + 2),
        pansiotBinary (i + 3)] = false := by
      rw [← infSlice_four_eq]
      exact hasThreeTrue_eq_false_of_not_infix (infSlice_pansiotBinary_avoids_true_true_true i 4)
    exact pansiotPerm_short_match_two_four_aux (pansiotBinary i) (pansiotBinary (i + 1))
      (pansiotBinary (i + 2)) (pansiotBinary (i + 3)) hadj httt
      ⟨by simpa [Equiv.Perm.mul_apply] using hf0.symm,
       by simpa [Equiv.Perm.mul_apply] using hf1.symm⟩
  omega

end PermutationFrameCoding

end InfiniteWord
