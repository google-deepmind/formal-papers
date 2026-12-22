module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.List.Infix
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Tactic.Ring

/-!
# Tribonacci Numbers, Carlitz–Scoville–Hoggatt Representations, and the Tribonacci Shift

This module develops the Tribonacci sequence `(Nat.trib n)_{n ∈ ℕ}` (`T_0 = 0`, `T_1 = T_2 = 1`,
`T_{n + 3} = T_{n + 2} + T_{n + 1} + T_n`), the Carlitz–Scoville–Hoggatt (tribonacci) binary
representation of natural numbers avoiding three consecutive `1`-bits (`111`), the MSB-first
companion-matrix linear-algebra state `List.tribState`, the LSB-first `+1` carry automaton
`List.tribCarryLSB`, and the tribonacci shift `Nat.tribShift`.

## Main declarations

* `Nat.trib`: the Tribonacci sequence `T_0 = 0`, `T_1 = T_2 = 1`, `T_{n + 3} = T_{n + 2} +
  T_{n + 1} + T_n`, with monotonicity (`trib_mono`), strict monotonicity on `{n | 2 ≤ n}`
  (`trib_strictMonoOn`), and positivity (`trib_pos`, `trib_pos_iff`).
* `List.leadingOnes`, `List.leadingZeros`, `List.trailingOnes`, `List.trailingZeros`: leading and
  trailing run lengths of `true` and `false` in binary lists.
* `List.No111`, `List.IsTribRep`, `List.tribVal`: binary words avoiding `111`, canonical nonempty
  leading-`1` representations, MSB-first weighted value, sharp upper/lower bounds
  (`tribVal_lt_trib_length_add_two`, `trib_length_add_one_le_tribVal`), and fixed-length and
  canonical uniqueness (`No111.eq_of_length_eq_of_tribVal_eq`, `IsTribRep.eq_of_tribVal_eq`).
* `List.tribStep`, `List.tribState`: MSB-first companion-matrix state on `ℤ × ℤ × ℤ`, with
  leading-`0` invariance (`tribState_false_cons`), block append law (`tribState_append`),
  nonnegativity (`tribState_nonneg`), and linear value formulas (`tribVal_eq_tribState`,
  `tribVal_append_false_eq_tribState`).
* `List.tribCarryLSB`: LSB-first `+1` carry automaton preserving `No111`
  (`No111.no111_tribCarryLSB`) and no-trailing-zero (`tribCarryLSB_noTrailingZero`), unified
  state-delta theorem (`tribState_reverse_tribCarryLSB`), `+1` value increment
  (`tribVal_reverse_tribCarryLSB`), and trailing-zero modulo-`3` law
  (`leadingZeros_tribCarryLSB_mod_three`).
* `Nat.tribRep`, `Nat.tribRepEquiv`: canonical tribonacci representation and bijection
  `ℕ ≃ {w : List Bool // w.IsTribRep}`.
* `Nat.tribShift`: tribonacci successor-bit shift `σ(n) := (n.tribRep ++ [false]).tribVal`, with
  exact step law `tribShift (m + 1) - tribShift m = if m.tribRep.trailingOnes = 2 then 1 else 2`,
  strict monotonicity (`tribShift_strictMono`), range characterization (`mem_range_tribShift_iff`),
  and trailing-zero modulo-`3` theorem (`trailingZeros_tribRep_mod_three`).

## References

* Jeffrey Shallit, *Some Tribonacci Conjectures*, arXiv:2210.03996 (2022) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace Nat

/-! ### Tribonacci numbers -/

/-- The Tribonacci sequence `(T_n)_{n ∈ ℕ}`, defined by `trib 0 = 0`, `trib 1 = 1`, `trib 2 = 1`,
and `trib (n + 3) = trib (n + 2) + trib (n + 1) + trib n` via iterated state transition on
`ℕ × ℕ × ℕ`. -/
def trib (n : ℕ) : ℕ :=
  ((fun p : ℕ × ℕ × ℕ ↦ (p.2.1, p.2.2, p.1 + p.2.1 + p.2.2))^[n] (0, 1, 1)).1

/-- Base value `trib 0 = 0`. -/
@[simp, grind =]
theorem trib_zero : trib 0 = 0 := by rfl

/-- Base value `trib 1 = 1`. -/
@[simp, grind =]
theorem trib_one : trib 1 = 1 := by rfl

/-- Base value `trib 2 = 1`. -/
@[simp, grind =]
theorem trib_two : trib 2 = 1 := by rfl

/-- Third-order recurrence `trib (n + 3) = trib (n + 2) + trib (n + 1) + trib n`. -/
@[simp, grind =]
theorem trib_add_three (n : ℕ) : trib (n + 3) = trib (n + 2) + trib (n + 1) + trib n := by
  simp [trib, Function.iterate_succ_apply']
  omega

/-- Explicit recursive characterization of `Nat.trib`. -/
theorem trib_def (n : ℕ) :
    trib n = match n with
      | 0 => 0
      | 1 => 1
      | 2 => 1
      | n + 3 => trib (n + 2) + trib (n + 1) + trib n := by
  rcases n with _ | _ | _ | k <;> simp

/-- Value `trib 3 = 2`. -/
@[grind =]
theorem trib_three : trib 3 = 2 := by rfl

/-- Value `trib 4 = 4`. -/
@[grind =]
theorem trib_four : trib 4 = 4 := by rfl

/-- Value `trib 5 = 7`. -/
@[grind =]
theorem trib_five : trib 5 = 7 := by rfl

/-- Value `trib 6 = 13`. -/
@[grind =]
theorem trib_six : trib 6 = 13 := by rfl

/-- Value `trib 7 = 24`. -/
@[grind =]
theorem trib_seven : trib 7 = 24 := by rfl

/-- Value `trib 8 = 44`. -/
@[grind =]
theorem trib_eight : trib 8 = 44 := by rfl

/-- Value `trib 9 = 81`. -/
@[grind =]
theorem trib_nine : trib 9 = 81 := by rfl

/-- Value `trib 10 = 149`. -/
@[grind =]
theorem trib_ten : trib 10 = 149 := by rfl

/-- Every positive-index Tribonacci number is at least `1`. -/
theorem one_le_trib : ∀ {n : ℕ}, 0 < n → 1 ≤ trib n
  | 1, _ => by decide
  | 2, _ => by decide
  | k + 3, _ => by
    have hk : 1 ≤ trib (k + 2) := one_le_trib (Nat.succ_pos _)
    rw [trib_add_three]
    omega

/-- Every positive-index Tribonacci number is strictly positive. -/
theorem trib_pos {n : ℕ} (hn : 0 < n) : 0 < trib n :=
  one_le_trib hn

/-- Positivity characterization for `Nat.trib`. -/
@[simp]
theorem trib_pos_iff {n : ℕ} : 0 < trib n ↔ 0 < n := by
  refine ⟨fun h ↦ ?_, trib_pos⟩
  by_contra h0
  have hn : n = 0 := by omega
  subst hn
  simp at h

/-- Vanishing characterization for `Nat.trib`. -/
@[simp]
theorem trib_eq_zero_iff {n : ℕ} : trib n = 0 ↔ n = 0 := by
  have h := trib_pos_iff (n := n)
  omega

/-- Non-decreasing step inequality `trib n ≤ trib (n + 1)`. -/
theorem trib_le_succ : ∀ n : ℕ, trib n ≤ trib (n + 1)
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
    rw [show k + 2 + 1 = k + 3 from rfl, trib_add_three]
    omega

/-- The Tribonacci sequence is monotone on `ℕ`. -/
theorem trib_mono : Monotone trib :=
  monotone_nat_of_le_succ trib_le_succ

/-- For `2 ≤ n`, the Tribonacci sequence strictly increases from `n` to `n + 1`. -/
theorem trib_lt_succ {n : ℕ} (hn : 2 ≤ n) : trib n < trib (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hk : 0 < trib (k + 1) := trib_pos (Nat.succ_pos k)
  rw [show k + 2 + 1 = k + 3 from rfl, trib_add_three]
  omega

/-- The shifted Tribonacci sequence `n ↦ trib (n + 2)` is strictly monotone on `ℕ`. -/
theorem trib_add_two_strictMono : StrictMono fun n ↦ trib (n + 2) :=
  strictMono_nat_of_lt_succ fun n ↦ trib_lt_succ (Nat.le_add_left 2 n)

/-- The Tribonacci sequence is strictly increasing on `{n : ℕ | 2 ≤ n}`. -/
theorem trib_strictMonoOn : StrictMonoOn trib (Set.Ici 2) := by
  intro m hm n hn hmn
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact trib_add_two_strictMono (by omega)

/-- Integer-cast third-order Tribonacci recurrence. -/
theorem trib_add_three_int (n : ℕ) :
    (trib (n + 3) : ℤ) = trib (n + 2) + trib (n + 1) + trib n := by
  exact_mod_cast trib_add_three n

end Nat

namespace List

/-! ### Leading/trailing bit runs and binary words avoiding `111` -/

/-- Number of leading `true` bits in a binary list. -/
def leadingOnes : List Bool → ℕ
  | true :: r => leadingOnes r + 1
  | _ => 0

/-- Number of leading `false` bits in a binary list. -/
def leadingZeros : List Bool → ℕ
  | false :: r => leadingZeros r + 1
  | _ => 0

/-- Number of trailing `true` bits in a binary list. -/
def trailingOnes (w : List Bool) : ℕ :=
  leadingOnes w.reverse

/-- Number of trailing `false` bits in a binary list. -/
def trailingZeros (w : List Bool) : ℕ :=
  leadingZeros w.reverse

@[simp]
theorem leadingOnes_nil : leadingOnes [] = 0 := by rfl

@[simp]
theorem leadingOnes_cons_true (r : List Bool) :
    leadingOnes (true :: r) = leadingOnes r + 1 := by rfl

@[simp]
theorem leadingOnes_cons_false (r : List Bool) :
    leadingOnes (false :: r) = 0 := by rfl

@[simp]
theorem leadingZeros_nil : leadingZeros [] = 0 := by rfl

@[simp]
theorem leadingZeros_cons_false (r : List Bool) :
    leadingZeros (false :: r) = leadingZeros r + 1 := by rfl

@[simp]
theorem leadingZeros_cons_true (r : List Bool) :
    leadingZeros (true :: r) = 0 := by rfl

/-- Definitional expansion of `List.trailingOnes`. -/
theorem trailingOnes_def (w : List Bool) : trailingOnes w = leadingOnes w.reverse := by rfl

/-- Definitional expansion of `List.trailingZeros`. -/
theorem trailingZeros_def (w : List Bool) : trailingZeros w = leadingZeros w.reverse := by rfl

@[simp]
theorem trailingOnes_nil : trailingOnes [] = 0 := by rfl

@[simp]
theorem trailingOnes_append_true (w : List Bool) :
    trailingOnes (w ++ [true]) = trailingOnes w + 1 := by
  simp [trailingOnes]

@[simp]
theorem trailingOnes_append_false (w : List Bool) :
    trailingOnes (w ++ [false]) = 0 := by
  simp [trailingOnes]

@[simp]
theorem trailingZeros_nil : trailingZeros [] = 0 := by rfl

@[simp]
theorem trailingZeros_append_false (w : List Bool) :
    trailingZeros (w ++ [false]) = trailingZeros w + 1 := by
  simp [trailingZeros]

@[simp]
theorem trailingZeros_append_true (w : List Bool) :
    trailingZeros (w ++ [true]) = 0 := by
  simp [trailingZeros]

@[simp]
theorem trailingOnes_reverse (w : List Bool) :
    trailingOnes w.reverse = leadingOnes w := by
  simp [trailingOnes]

@[simp]
theorem trailingZeros_reverse (w : List Bool) :
    trailingZeros w.reverse = leadingZeros w := by
  simp [trailingZeros]

/-- Characterization of `leadingOnes w = 0`. -/
theorem leadingOnes_eq_zero_iff {w : List Bool} :
    leadingOnes w = 0 ↔ w.head? ≠ some true := by
  rcases w with _ | ⟨_ | _, _⟩ <;> simp

/-- Characterization of `1 ≤ leadingZeros w`. -/
theorem one_le_leadingZeros_iff {w : List Bool} :
    1 ≤ leadingZeros w ↔ w.head? = some false := by
  rcases w with _ | ⟨_ | _, _⟩ <;> simp

/-- Characterization of `1 ≤ trailingZeros w`. -/
theorem one_le_trailingZeros_iff {w : List Bool} :
    1 ≤ trailingZeros w ↔ w.getLast? = some false := by
  rw [trailingZeros_def, one_le_leadingZeros_iff, head?_reverse]

/-- A binary word avoids three consecutive `1`-bits (`111`) if `[true, true, true]` is not a
contiguous infix. -/
def No111 (w : List Bool) : Prop :=
  ¬ ([true, true, true] <:+: w)

/-- Definitional expansion of `List.No111`. -/
theorem no111_def (w : List Bool) : No111 w = ¬ ([true, true, true] <:+: w) := by rfl

/-- Logical characterization of `List.No111`. -/
@[grind =]
theorem no111_iff {w : List Bool} : No111 w ↔ ¬ ([true, true, true] <:+: w) := by rfl

/-- Decidability of `List.No111`. -/
instance instDecidablePredNo111 : DecidablePred No111 :=
  fun w ↦ inferInstanceAs (Decidable (¬ ([true, true, true] <:+: w)))

/-- Any infix of a `No111` word satisfies `No111`. -/
theorem No111.of_infix {u w : List Bool} (huw : u <:+: w) (hw : No111 w) : No111 u :=
  fun h ↦ hw (h.trans huw)

/-- Any prefix of a `No111` word satisfies `No111`. -/
theorem No111.of_prefix {u w : List Bool} (huw : u <+: w) (hw : No111 w) : No111 u :=
  hw.of_infix huw.isInfix

/-- Any suffix of a `No111` word satisfies `No111`. -/
theorem No111.of_suffix {u w : List Bool} (huw : u <:+ w) (hw : No111 w) : No111 u :=
  hw.of_infix huw.isInfix

/-- Removing the first bit of a `No111` word preserves `No111`. -/
theorem No111.of_cons {b : Bool} {w : List Bool} (hw : No111 (b :: w)) : No111 w :=
  hw.of_suffix (suffix_cons b w)

@[simp]
theorem no111_nil : No111 [] :=
  fun h ↦ by have hlen := h.length_le; simp at hlen

@[simp]
theorem no111_singleton (b : Bool) : No111 [b] :=
  fun h ↦ by have hlen := h.length_le; simp at hlen

@[simp]
theorem no111_pair (a b : Bool) : No111 [a, b] :=
  fun h ↦ by have hlen := h.length_le; simp at hlen

private theorem no111_cons_of_not_prefix {a : Bool} {w : List Bool}
    (hpre : ¬ ([true, true, true] <+: a :: w)) : No111 (a :: w) ↔ No111 w :=
  ⟨No111.of_cons, fun hw h ↦ by
    rcases infix_cons_iff.mp h with hp | hi
    · exact hpre hp
    · exact hw hi⟩

@[simp]
theorem no111_cons_false (w : List Bool) : No111 (false :: w) ↔ No111 w :=
  no111_cons_of_not_prefix fun ⟨t, ht⟩ ↦ by simp at ht

@[simp]
theorem no111_cons_true_false (w : List Bool) : No111 (true :: false :: w) ↔ No111 w :=
  (no111_cons_of_not_prefix fun ⟨t, ht⟩ ↦ by simp at ht).trans (no111_cons_false w)

@[simp]
theorem no111_cons_true_true_false (w : List Bool) :
    No111 (true :: true :: false :: w) ↔ No111 w :=
  (no111_cons_of_not_prefix fun ⟨t, ht⟩ ↦ by simp at ht).trans (no111_cons_true_false w)

@[simp]
theorem no111_cons_true_true_true (w : List Bool) : ¬ No111 (true :: true :: true :: w) :=
  fun h ↦ h (prefix_append [true, true, true] w).isInfix

@[simp]
theorem no111_reverse_iff (w : List Bool) : No111 w.reverse ↔ No111 w := by
  simp only [No111, not_iff_not]
  rw [← reverse_infix]
  simp

@[simp]
theorem no111_append_false (w : List Bool) : No111 (w ++ [false]) ↔ No111 w := by
  rw [← no111_reverse_iff, reverse_append, reverse_singleton, singleton_append, no111_cons_false,
    no111_reverse_iff]

/-- Appending a `false`-separated block preserves `No111` if and only if both factors avoid
`111`. -/
theorem no111_append_false_append : ∀ u v : List Bool,
    No111 (u ++ false :: v) ↔ No111 u ∧ No111 v
  | [], v => by simp
  | false :: u', v => by
    simp only [cons_append, no111_cons_false]
    exact (no111_append_false_append u' v).trans (by simp)
  | [true], v => by simp
  | true :: false :: u', v => by
    simp only [cons_append, no111_cons_true_false]
    exact (no111_append_false_append u' v).trans (by simp)
  | [true, true], v => by simp
  | true :: true :: false :: u', v => by
    simp only [cons_append, no111_cons_true_true_false]
    exact (no111_append_false_append u' v).trans (by simp)
  | true :: true :: true :: u', v => by simp

@[simp]
theorem no111_replicate_false (k : ℕ) : No111 (List.replicate k false) := by
  induction k with
  | zero => simp
  | succ k ih => simpa [List.replicate_succ]

@[simp]
theorem no111_replicate_false_append (k : ℕ) (w : List Bool) :
    No111 (List.replicate k false ++ w) ↔ No111 w := by
  induction k with
  | zero => simp
  | succ k ih => simpa [List.replicate_succ] using ih

@[simp]
theorem no111_append_replicate_false (w : List Bool) (k : ℕ) :
    No111 (w ++ List.replicate k false) ↔ No111 w := by
  rw [← no111_reverse_iff, reverse_append, reverse_replicate, no111_replicate_false_append,
    no111_reverse_iff]

/-- Every `No111` word begins with at most two `true` bits. -/
theorem No111.leadingOnes_le_two {w : List Bool} (hw : No111 w) : w.leadingOnes ≤ 2 := by
  rcases w with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩⟩ <;> simp_all

/-- Every `No111` word ends with at most two `true` bits. -/
theorem No111.trailingOnes_le_two {w : List Bool} (hw : No111 w) : w.trailingOnes ≤ 2 :=
  ((no111_reverse_iff w).mpr hw).leadingOnes_le_two

/-- A canonical Tribonacci representation is a binary word avoiding `111` that has no leading
`false` (`[]` represents `0`, and every nonempty representation starts with `true`). -/
def IsTribRep (w : List Bool) : Prop :=
  w.No111 ∧ w.head? ≠ some false

/-- Definitional expansion of `List.IsTribRep`. -/
theorem isTribRep_def (w : List Bool) : IsTribRep w = (w.No111 ∧ w.head? ≠ some false) := by rfl

/-- Logical characterization of `List.IsTribRep`. -/
@[grind =]
theorem isTribRep_iff {w : List Bool} : IsTribRep w ↔ w.No111 ∧ w.head? ≠ some false := by rfl

/-- Decidability of `List.IsTribRep`. -/
instance instDecidablePredIsTribRep : DecidablePred IsTribRep :=
  fun w ↦ inferInstanceAs (Decidable (w.No111 ∧ w.head? ≠ some false))

/-- A canonical Tribonacci representation avoids `111`. -/
theorem IsTribRep.no111 {w : List Bool} (hw : IsTribRep w) : w.No111 := hw.1

/-- A canonical Tribonacci representation does not start with `false`. -/
theorem IsTribRep.head?_ne_false {w : List Bool} (hw : IsTribRep w) : w.head? ≠ some false := hw.2

/-- Every nonempty canonical Tribonacci representation has head `true`. -/
theorem IsTribRep.head_eq_true {w : List Bool} (hw : IsTribRep w) (hne : w ≠ []) :
    w.head hne = true := by
  cases w with
  | nil => contradiction
  | cons b u =>
    cases b
    · exact absurd rfl hw.2
    · rfl

/-- Every nonempty canonical Tribonacci representation satisfies `w.head? = some true`. -/
theorem IsTribRep.head?_eq_some_true {w : List Bool} (hw : IsTribRep w) (hne : w ≠ []) :
    w.head? = some true := by
  cases w with
  | nil => contradiction
  | cons b u =>
    cases b
    · exact absurd rfl hw.2
    · rfl

@[simp]
theorem isTribRep_nil : IsTribRep [] := by
  simp [IsTribRep]

@[simp]
theorem isTribRep_singleton_true : IsTribRep [true] := by
  simp [IsTribRep]

@[simp]
theorem not_isTribRep_cons_false (w : List Bool) : ¬ IsTribRep (false :: w) := by
  simp [IsTribRep]

/-- A `true`-headed list is a canonical Tribonacci representation if and only if it avoids `111`. -/
theorem isTribRep_cons_true_iff (w : List Bool) : IsTribRep (true :: w) ↔ No111 (true :: w) := by
  simp [IsTribRep]

@[simp]
theorem isTribRep_true_append_replicate_false (k : ℕ) :
    IsTribRep (true :: List.replicate k false) := by
  rw [isTribRep_cons_true_iff, ← singleton_append, ← no111_reverse_iff, reverse_append,
    reverse_replicate, no111_replicate_false_append]
  simp

/-- Appending `false` to a nonempty canonical Tribonacci representation preserves `IsTribRep`. -/
theorem IsTribRep.append_false {w : List Bool} (hw : IsTribRep w) (hne : w ≠ []) :
    IsTribRep (w ++ [false]) := by
  refine ⟨(no111_append_false w).mpr hw.1, ?_⟩
  cases w with
  | nil => contradiction
  | cons b u =>
    cases b
    · exact absurd rfl hw.2
    · simp

/-- Reversing an LSB-first `No111` word whose final bit is not `false` yields a canonical MSB-first
Tribonacci representation. -/
theorem No111.reverse_isTribRep {w : List Bool} (hw : w.No111) (hlast : w.getLast? ≠ some false) :
    IsTribRep w.reverse :=
  ⟨(no111_reverse_iff w).mpr hw, by simpa [head?_reverse] using hlast⟩

/-- Reversing a canonical Tribonacci representation yields an LSB-first list whose last bit is not
`false`. -/
theorem IsTribRep.reverse_getLast?_ne_false {w : List Bool} (hw : IsTribRep w) :
    w.reverse.getLast? ≠ some false := by
  simpa [getLast?_reverse] using hw.2

/-! ### MSB-first Tribonacci value and uniqueness -/

/-- MSB-first Tribonacci value of a binary word `x₁ ... xₜ`: bit `i` (`0 ≤ i < t`) has weight
`Nat.trib (t + 1 - i)`, so the last bit has weight `Nat.trib 2 = 1`. -/
def tribVal : List Bool → ℕ
  | [] => 0
  | b :: u => (if b then Nat.trib (u.length + 2) else 0) + tribVal u

@[simp]
theorem tribVal_nil : tribVal [] = 0 := by rfl

/-- Recursive step of `List.tribVal`. -/
theorem tribVal_cons (b : Bool) (u : List Bool) :
    tribVal (b :: u) = (if b then Nat.trib (u.length + 2) else 0) + tribVal u := by rfl

@[simp]
theorem tribVal_false_cons (u : List Bool) : tribVal (false :: u) = tribVal u := by
  simp [tribVal]

@[simp]
theorem tribVal_true_cons (u : List Bool) :
    tribVal (true :: u) = Nat.trib (u.length + 2) + tribVal u := by
  simp [tribVal]

@[simp]
theorem tribVal_singleton (b : Bool) : tribVal [b] = if b then 1 else 0 := by
  cases b <;> simp

@[simp]
theorem tribVal_replicate_false (k : ℕ) : tribVal (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

@[simp]
theorem tribVal_replicate_false_append (k : ℕ) (u : List Bool) :
    tribVal (List.replicate k false ++ u) = tribVal u := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

/-- Value of a single leading `true` followed by `k` `false` bits. -/
theorem tribVal_true_append_replicate_false (k : ℕ) :
    tribVal (true :: List.replicate k false) = Nat.trib (k + 2) := by
  simp

/-- Shifting additivity of `List.tribVal` under concatenation. -/
theorem tribVal_append (u v : List Bool) :
    tribVal (u ++ v) = tribVal (u ++ List.replicate v.length false) + tribVal v := by
  induction u with
  | nil => simp
  | cons b u ih =>
    simp only [cons_append, tribVal_cons, length_append, length_replicate]
    rw [ih]
    omega

/-- Explicit `Fin`-indexed summation formula for `List.tribVal (u ++ List.replicate k false)`. -/
theorem tribVal_append_replicate_false (u : List Bool) (k : ℕ) :
    tribVal (u ++ List.replicate k false) =
      ∑ i : Fin u.length, if u[i] then Nat.trib (u.length + k + 1 - i) else 0 := by
  induction u with
  | nil => simp
  | cons b u ih =>
    simp only [cons_append, tribVal_cons, length_append, length_replicate, ih, length_cons]
    rw [Fin.sum_univ_succ]
    have hhead : (b :: u)[(0 : Fin (u.length + 1))] = b := rfl
    have hidx : u.length + 1 + k + 1 = u.length + k + 2 := by omega
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, hhead, hidx]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have htail : (b :: u)[i.succ] = u[i] := rfl
    rw [htail, show u.length + k + 2 - ((i : ℕ) + 1) = u.length + k + 1 - i by omega]

/-- Explicit `Fin`-indexed summation formula for `List.tribVal`. -/
theorem tribVal_eq_sum (w : List Bool) :
    tribVal w = ∑ i : Fin w.length, if w[i] then Nat.trib (w.length + 1 - i) else 0 := by
  simpa using tribVal_append_replicate_false w 0

/-- Lower bound `Nat.trib (w.length + 1) ≤ w.tribVal` for nonempty canonical representations. -/
theorem trib_length_add_one_le_tribVal {w : List Bool} (hw : IsTribRep w) (hne : w ≠ []) :
    Nat.trib (w.length + 1) ≤ tribVal w := by
  cases w with
  | nil => contradiction
  | cons b u =>
    have hb : b = true := hw.head_eq_true hne
    subst hb
    simp

/-- A canonical representation evaluates to `0` if and only if it is empty. -/
theorem tribVal_eq_zero_iff_of_isTribRep {w : List Bool} (hw : IsTribRep w) :
    tribVal w = 0 ↔ w = [] := by
  refine ⟨fun h ↦ ?_, by rintro rfl; rfl⟩
  by_contra hne
  have h1 : 1 ≤ Nat.trib (w.length + 1) := Nat.one_le_trib (Nat.succ_pos _)
  have h2 := trib_length_add_one_le_tribVal hw hne
  omega

/-- Strict upper bound `w.tribVal < Nat.trib (w.length + 2)` for every `No111` word `w`. -/
theorem tribVal_lt_trib_length_add_two : ∀ {w : List Bool}, No111 w →
    tribVal w < Nat.trib (w.length + 2)
  | [], _ => by decide
  | false :: u, hw => by
    have hu : tribVal u < Nat.trib (u.length + 2) := tribVal_lt_trib_length_add_two hw.of_cons
    have hle : Nat.trib (u.length + 2) ≤ Nat.trib (u.length + 3) := Nat.trib_le_succ _
    simpa [tribVal_false_cons, length_cons] using lt_of_lt_of_le hu hle
  | [true], _ => by decide
  | true :: false :: u, hw => by
    have hu : tribVal u < Nat.trib (u.length + 2) :=
      tribVal_lt_trib_length_add_two ((no111_cons_true_false u).mp hw)
    have hpos : 0 < Nat.trib (u.length + 1) := Nat.trib_pos (Nat.succ_pos _)
    have hrec : Nat.trib (u.length + 4) =
        Nat.trib (u.length + 3) + Nat.trib (u.length + 2) + Nat.trib (u.length + 1) :=
      Nat.trib_add_three (u.length + 1)
    simp only [tribVal_true_cons, tribVal_false_cons, length_cons]
    have ha : u.length + 1 + 2 = u.length + 3 := rfl
    have hb : u.length + 1 + 1 + 2 = u.length + 4 := rfl
    rw [ha, hb]
    omega
  | [true, true], _ => by decide
  | true :: true :: false :: u, hw => by
    have hu : tribVal u < Nat.trib (u.length + 2) :=
      tribVal_lt_trib_length_add_two ((no111_cons_true_true_false u).mp hw)
    have hrec : Nat.trib (u.length + 5) =
        Nat.trib (u.length + 4) + Nat.trib (u.length + 3) + Nat.trib (u.length + 2) :=
      Nat.trib_add_three (u.length + 2)
    simp only [tribVal_true_cons, tribVal_false_cons, length_cons]
    have ha : u.length + 1 + 1 + 2 = u.length + 4 := rfl
    have hb : u.length + 1 + 2 = u.length + 3 := rfl
    have hc : u.length + 1 + 1 + 1 + 2 = u.length + 5 := rfl
    rw [ha, hb, hc]
    omega
  | true :: true :: true :: u, hw => absurd hw (no111_cons_true_true_true u)

/-- Fixed-length uniqueness of `No111` words with equal Tribonacci values. -/
theorem No111.eq_of_length_eq_of_tribVal_eq :
    ∀ {u v : List Bool}, No111 u → No111 v → u.length = v.length → tribVal u = tribVal v →
      u = v
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | a :: u', b :: v', hu, hv, hlen, hval => by
    have hlen' : u'.length = v'.length := by simpa using hlen
    have hu' : No111 u' := hu.of_cons
    have hv' : No111 v' := hv.of_cons
    cases a <;> cases b
    · congr 1
      exact No111.eq_of_length_eq_of_tribVal_eq hu' hv' hlen' (by simpa using hval)
    · exfalso
      have hlt : tribVal u' < Nat.trib (u'.length + 2) := tribVal_lt_trib_length_add_two hu'
      simp only [tribVal_false_cons, tribVal_true_cons, ← hlen'] at hval
      omega
    · exfalso
      have hlt : tribVal v' < Nat.trib (v'.length + 2) := tribVal_lt_trib_length_add_two hv'
      simp only [tribVal_true_cons, tribVal_false_cons, hlen'] at hval
      omega
    · congr 1
      refine No111.eq_of_length_eq_of_tribVal_eq hu' hv' hlen' ?_
      simp only [tribVal_true_cons, hlen'] at hval
      omega

/-- Uniqueness of canonical Tribonacci representations: two `IsTribRep` words with the same
Tribonacci value are equal. -/
theorem IsTribRep.eq_of_tribVal_eq {u v : List Bool} (hu : IsTribRep u) (hv : IsTribRep v)
    (hval : tribVal u = tribVal v) : u = v := by
  by_cases hu0 : u = []
  · subst hu0
    have hv0 : v = [] := (tribVal_eq_zero_iff_of_isTribRep hv).mp (by simpa using hval.symm)
    exact hv0.symm
  · by_cases hv0 : v = []
    · subst hv0
      exact absurd hval (ne_of_gt (lt_of_lt_of_le (Nat.trib_pos (Nat.succ_pos _))
        (trib_length_add_one_le_tribVal hu hu0)))
    · have hlen : u.length = v.length := by
        have h1 : Nat.trib (u.length + 1) < Nat.trib (v.length + 2) :=
          lt_of_le_of_lt (trib_length_add_one_le_tribVal hu hu0)
            (hval ▸ tribVal_lt_trib_length_add_two hv.1)
        have h2 : Nat.trib (v.length + 1) < Nat.trib (u.length + 2) :=
          lt_of_le_of_lt (trib_length_add_one_le_tribVal hv hv0)
            (hval.symm ▸ tribVal_lt_trib_length_add_two hu.1)
        have hle1 : u.length ≤ v.length := by
          by_contra hgt
          have : Nat.trib (v.length + 2) ≤ Nat.trib (u.length + 1) := Nat.trib_mono (by omega)
          omega
        have hle2 : v.length ≤ u.length := by
          by_contra hgt
          have : Nat.trib (u.length + 2) ≤ Nat.trib (v.length + 1) := Nat.trib_mono (by omega)
          omega
        omega
      exact No111.eq_of_length_eq_of_tribVal_eq hu.1 hv.1 hlen hval

end List

/-! ### MSB-first companion-matrix linear state -/

namespace List

/-- One-step affine transition of the MSB-first Tribonacci companion-matrix state on
`ℤ × ℤ × ℤ`. -/
def tribStep (s : ℤ × ℤ × ℤ) (b : Bool) : ℤ × ℤ × ℤ :=
  (s.1 + s.2.1, s.1 + s.2.2 + if b then 1 else 0, s.1)

/-- Definitional expansion of `List.tribStep`. -/
theorem tribStep_def (s : ℤ × ℤ × ℤ) (b : Bool) :
    tribStep s b = (s.1 + s.2.1, s.1 + s.2.2 + if b then 1 else 0, s.1) := by rfl

/-- MSB-first companion-matrix linear state `List.tribState w` computed by folding `List.tribStep`
from `(0, 0, 0)`. -/
def tribState (w : List Bool) : ℤ × ℤ × ℤ :=
  w.foldl tribStep (0, 0, 0)

/-- Definitional expansion of `List.tribState`. -/
theorem tribState_def (w : List Bool) : tribState w = w.foldl tribStep (0, 0, 0) := by rfl

@[simp]
theorem tribState_nil : tribState [] = (0, 0, 0) := by rfl

/-- Appending one bit applies `List.tribStep` to the current state. -/
theorem tribState_append_singleton (w : List Bool) (b : Bool) :
    tribState (w ++ [b]) = tribStep (tribState w) b := by
  simp [tribState]

@[simp]
theorem tribState_false_cons (w : List Bool) : tribState (false :: w) = tribState w := by
  rfl

@[simp]
theorem tribState_replicate_false_append (k : ℕ) (w : List Bool) :
    tribState (List.replicate k false ++ w) = tribState w := by
  induction k with
  | zero => simp
  | succ k ih => simpa [List.replicate_succ] using ih

private theorem tribStep_add (s₁ s₂ : ℤ × ℤ × ℤ) (b : Bool) :
    tribStep (s₁ + s₂) b = tribStep s₁ b + tribStep s₂ false := by
  cases b <;> dsimp [tribStep] <;> refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

private theorem foldl_tribStep_add (v : List Bool) (s₁ s₂ : ℤ × ℤ × ℤ) :
    v.foldl tribStep (s₁ + s₂) =
      v.foldl tribStep s₁ + (fun s ↦ tribStep s false)^[v.length] s₂ := by
  induction v generalizing s₁ s₂ with
  | nil => simp
  | cons b v ih =>
    simp only [foldl_cons, length_cons, Function.iterate_succ_apply]
    rw [tribStep_add, ih]

private theorem foldl_tribStep_false_replicate (k : ℕ) (s : ℤ × ℤ × ℤ) :
    (List.replicate k false).foldl tribStep s = (fun s ↦ tribStep s false)^[k] s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, foldl_cons, Function.iterate_succ_apply]
    exact ih (tribStep s false)

private theorem tribState_cons_true (u : List Bool) :
    tribState (true :: u) =
      tribState u + (fun s ↦ tribStep s false)^[u.length] (0, 1, 0) := by
  have h0 : tribStep (0, 0, 0) true = (0, 0, 0) + (0, 1, 0) := by
    simp [tribStep]
  simpa [tribState, foldl_cons] using
    (h0 ▸ foldl_tribStep_add u (0, 0, 0) (0, 1, 0))

/-- Concatenation law for `List.tribState` in `ℤ × ℤ × ℤ` (coordinatewise additivity after shifting
`u` by `v.length` trailing `false` bits). -/
theorem tribState_append (u v : List Bool) :
    tribState (u ++ v) = tribState (u ++ List.replicate v.length false) + tribState v := by
  have h0 : (0 : ℤ × ℤ × ℤ) = (0, 0, 0) := rfl
  have h1 : tribState (u ++ v) = v.foldl tribStep ((0, 0, 0) + tribState u) := by
    rw [← h0, zero_add]
    simp [tribState, foldl_append]
  have h2 : tribState (u ++ List.replicate v.length false) =
      (fun s ↦ tribStep s false)^[v.length] (tribState u) := by
    simp [tribState, foldl_append, foldl_tribStep_false_replicate]
  rw [h1, h2, foldl_tribStep_add, add_comm]
  rfl

/-- Every coordinate of `List.tribState w` is nonnegative. -/
theorem tribState_nonneg (w : List Bool) :
    0 ≤ (tribState w).1 ∧ 0 ≤ (tribState w).2.1 ∧ 0 ≤ (tribState w).2.2 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    rw [tribState_append_singleton]
    rcases ih with ⟨h1, h2, h3⟩
    cases b <;> simp [tribStep] <;> omega

private theorem iterate_tribStep_false_unit (k : ℕ) :
    (fun s ↦ tribStep s false)^[k] (0, 1, 0) =
      ((Nat.trib k : ℤ), (Nat.trib (k + 1) : ℤ) - Nat.trib k,
        if k = 0 then 0 else (Nat.trib (k - 1) : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    cases k with
    | zero => simp [tribStep]
    | succ m =>
      have hrec := Nat.trib_add_three_int m
      have h1 : (m + 1 = 0) = False := by simp
      have h2 : (m + 1 + 1 = 0) = False := by simp
      simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel, tribStep, Bool.false_eq_true]
      refine Prod.ext (by dsimp only; omega) (Prod.ext ?_ rfl)
      dsimp only
      rw [show m + 1 + 1 + 1 = m + 3 from rfl, show m + 1 + 1 = m + 2 from rfl]
      omega

private def tribLinear (s : ℤ × ℤ × ℤ) : ℤ :=
  2 * s.1 + s.2.1 + s.2.2

private theorem tribLinear_iterate_unit (k : ℕ) :
    tribLinear ((fun s ↦ tribStep s false)^[k] (0, 1, 0)) = (Nat.trib (k + 2) : ℤ) := by
  rw [iterate_tribStep_false_unit]
  cases k with
  | zero => simp [tribLinear]
  | succ m =>
    have hrec := Nat.trib_add_three_int m
    have ha : m + 1 + 2 = m + 3 := rfl
    have hb : m + 1 + 1 = m + 2 := rfl
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      tribLinear, ha, hb]
    omega

/-- Fundamental linear-algebra value formula: `(w.tribVal : ℤ) = 2 * s.1 + s.2.1 + s.2.2` where
`s = w.tribState`. -/
theorem tribVal_eq_tribState (w : List Bool) :
    (tribVal w : ℤ) = 2 * (tribState w).1 + (tribState w).2.1 + (tribState w).2.2 := by
  change (tribVal w : ℤ) = tribLinear (tribState w)
  induction w with
  | nil => simp [tribLinear]
  | cons b u ih =>
    cases b with
    | false => simpa using ih
    | true =>
      rw [tribState_cons_true, tribVal_true_cons, Nat.cast_add, ih]
      have hlin : ∀ s₁ s₂ : ℤ × ℤ × ℤ,
          tribLinear (s₁ + s₂) = tribLinear s₁ + tribLinear s₂ := by
        intro s₁ s₂
        simp [tribLinear]
        ring
      rw [hlin, tribLinear_iterate_unit]
      omega

/-- Shifted linear-algebra value formula:
`((w ++ [false]).tribVal : ℤ) = 4 * s.1 + 2 * s.2.1 + s.2.2` where `s = w.tribState`. -/
theorem tribVal_append_false_eq_tribState (w : List Bool) :
    (tribVal (w ++ [false]) : ℤ) =
      4 * (tribState w).1 + 2 * (tribState w).2.1 + (tribState w).2.2 := by
  rw [tribVal_eq_tribState, tribState_append_singleton]
  simp [tribStep]
  ring

/-! ### LSB-first `+1` carry automaton -/

/-- LSB-first `+1` carry automaton on binary Tribonacci words. On `No111` inputs, it increments the
represented integer by `1` while preserving `No111` and the absence of a trailing `false` bit. -/
def tribCarryLSB : List Bool → List Bool
  | [] => [true]
  | false :: true :: true :: r => false :: false :: false :: tribCarryLSB r
  | false :: r => true :: r
  | [true] => [false, true]
  | true :: false :: true :: true :: r =>
      false :: false :: false :: false :: tribCarryLSB r
  | true :: false :: r => false :: true :: r
  | [true, true] => [false, false, true]
  | true :: true :: false :: true :: true :: r =>
      false :: false :: false :: false :: false :: tribCarryLSB r
  | true :: true :: false :: r => false :: false :: true :: r
  | true :: true :: true :: r => true :: true :: true :: r

@[simp]
theorem tribCarryLSB_nil : tribCarryLSB [] = [true] := by rfl

@[simp]
theorem tribCarryLSB_singleton_true : tribCarryLSB [true] = [false, true] := by rfl

@[simp]
theorem tribCarryLSB_pair_true : tribCarryLSB [true, true] = [false, false, true] := by rfl

@[simp]
theorem tribCarryLSB_false_true_true (r : List Bool) :
    tribCarryLSB (false :: true :: true :: r) = false :: false :: false :: tribCarryLSB r := by
  rfl

@[simp]
theorem tribCarryLSB_true_false_true_true (r : List Bool) :
    tribCarryLSB (true :: false :: true :: true :: r) =
      false :: false :: false :: false :: tribCarryLSB r := by
  rfl

@[simp]
theorem tribCarryLSB_true_true_false_true_true (r : List Bool) :
    tribCarryLSB (true :: true :: false :: true :: true :: r) =
      false :: false :: false :: false :: false :: tribCarryLSB r := by
  rfl

/-- Non-carry branch of `tribCarryLSB` on `false :: r` when `¬ ([true, true] <+: r)`. -/
theorem tribCarryLSB_false_of_not_prefix {r : List Bool} (hr : ¬ ([true, true] <+: r)) :
    tribCarryLSB (false :: r) = true :: r := by
  rcases r with _ | ⟨_ | _, _ | ⟨_ | _, r'⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd ⟨r', rfl⟩ hr

/-- Non-carry branch of `tribCarryLSB` on `true :: false :: r` when `¬ ([true, true] <+: r)`. -/
theorem tribCarryLSB_true_false_of_not_prefix {r : List Bool} (hr : ¬ ([true, true] <+: r)) :
    tribCarryLSB (true :: false :: r) = false :: true :: r := by
  rcases r with _ | ⟨_ | _, _ | ⟨_ | _, r'⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd ⟨r', rfl⟩ hr

/-- Non-carry branch of `tribCarryLSB` on `true :: true :: false :: r` when
`¬ ([true, true] <+: r)`. -/
theorem tribCarryLSB_true_true_false_of_not_prefix {r : List Bool}
    (hr : ¬ ([true, true] <+: r)) :
    tribCarryLSB (true :: true :: false :: r) = false :: false :: true :: r := by
  rcases r with _ | ⟨_ | _, _ | ⟨_ | _, r'⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd ⟨r', rfl⟩ hr

private theorem no111_cons_true_of_not_prefix {r : List Bool} (hr : r.No111)
    (hpre : ¬ ([true, true] <+: r)) : (true :: r).No111 := by
  intro h
  rcases infix_cons_iff.mp h with hp | hi
  · rcases hp with ⟨t, ht⟩
    simp only [cons_append, cons.injEq, true_and] at ht
    exact hpre ⟨t, by simpa using ht⟩
  · exact hr hi

private theorem head?_ne_true_of_cons_true_true_no111 {r : List Bool}
    (h : (true :: true :: r).No111) : r.head? ≠ some true := by
  intro hhead
  cases r with
  | nil => simp at hhead
  | cons b r' =>
    simp only [head?_cons, Option.some.injEq] at hhead
    subst hhead
    exact no111_cons_true_true_true r' h

private theorem no111_carry_ind {P : List Bool → Prop}
    (h0 : P [])
    (h1 : P [true])
    (h2 : P [true, true])
    (hc0 : ∀ r, r.No111 → r.head? ≠ some true → P r → P (false :: true :: true :: r))
    (hc1 : ∀ r, r.No111 → r.head? ≠ some true → P r → P (true :: false :: true :: true :: r))
    (hc2 : ∀ r, r.No111 → r.head? ≠ some true → P r →
      P (true :: true :: false :: true :: true :: r))
    (hs0 : ∀ r, r.No111 → ¬ ([true, true] <+: r) → P (false :: r))
    (hs1 : ∀ r, r.No111 → ¬ ([true, true] <+: r) → P (true :: false :: r))
    (hs2 : ∀ r, r.No111 → ¬ ([true, true] <+: r) → P (true :: true :: false :: r)) :
    ∀ rev, rev.No111 → P rev
  | [], _ => h0
  | [true], _ => h1
  | [true, true], _ => h2
  | false :: r, hr => by
    by_cases hpre : [true, true] <+: r
    · rcases hpre with ⟨r', rfl⟩
      have hno : r'.No111 := hr.of_cons.of_cons.of_cons
      have hhead : r'.head? ≠ some true := head?_ne_true_of_cons_true_true_no111 hr.of_cons
      exact hc0 r' hno hhead (no111_carry_ind h0 h1 h2 hc0 hc1 hc2 hs0 hs1 hs2 r' hno)
    · exact hs0 r hr.of_cons hpre
  | true :: false :: r, hr => by
    by_cases hpre : [true, true] <+: r
    · rcases hpre with ⟨r', rfl⟩
      have hno : r'.No111 := hr.of_cons.of_cons.of_cons.of_cons
      have hhead : r'.head? ≠ some true :=
        head?_ne_true_of_cons_true_true_no111 hr.of_cons.of_cons
      exact hc1 r' hno hhead (no111_carry_ind h0 h1 h2 hc0 hc1 hc2 hs0 hs1 hs2 r' hno)
    · exact hs1 r hr.of_cons.of_cons hpre
  | true :: true :: false :: r, hr => by
    by_cases hpre : [true, true] <+: r
    · rcases hpre with ⟨r', rfl⟩
      have hno : r'.No111 := hr.of_cons.of_cons.of_cons.of_cons.of_cons
      have hhead : r'.head? ≠ some true :=
        head?_ne_true_of_cons_true_true_no111 hr.of_cons.of_cons.of_cons
      exact hc2 r' hno hhead (no111_carry_ind h0 h1 h2 hc0 hc1 hc2 hs0 hs1 hs2 r' hno)
    · exact hs2 r hr.of_cons.of_cons.of_cons hpre
  | true :: true :: true :: r, hr => absurd hr (no111_cons_true_true_true r)
termination_by rev _ => rev.length

/-- `List.tribCarryLSB` preserves the `111`-free property `No111`. -/
theorem No111.no111_tribCarryLSB {rev : List Bool} (hrev : rev.No111) :
    (tribCarryLSB rev).No111 := by
  refine no111_carry_ind (P := fun w ↦ (tribCarryLSB w).No111)
    (by simp) (by simp) (by simp) ?_ ?_ ?_ ?_ ?_ ?_ rev hrev
  · intro r _ _ ihr; simpa using ihr
  · intro r _ _ ihr; simpa using ihr
  · intro r _ _ ihr; simpa using ihr
  · intro r hr hpre
    rw [tribCarryLSB_false_of_not_prefix hpre]
    exact no111_cons_true_of_not_prefix hr hpre
  · intro r hr hpre
    rw [tribCarryLSB_true_false_of_not_prefix hpre, no111_cons_false]
    exact no111_cons_true_of_not_prefix hr hpre
  · intro r hr hpre
    rw [tribCarryLSB_true_true_false_of_not_prefix hpre, no111_cons_false, no111_cons_false]
    exact no111_cons_true_of_not_prefix hr hpre

private theorem carry_noTrailingZero_step {p q r : List Bool}
    (hlast : (p ++ r).getLast? ≠ some false)
    (ihr : r.getLast? ≠ some false → (tribCarryLSB r).getLast? ≠ some false ∧ tribCarryLSB r ≠ []) :
    (q ++ tribCarryLSB r).getLast? ≠ some false ∧ q ++ tribCarryLSB r ≠ [] := by
  have hr : r.getLast? ≠ some false := by
    rcases eq_or_ne r [] with rfl | hr0
    · simp
    · rwa [getLast?_append_of_ne_nil _ hr0] at hlast
  have h := ihr hr
  exact ⟨by rw [getLast?_append_of_ne_nil _ h.2]; exact h.1,
    append_ne_nil_of_right_ne_nil q h.2⟩

private theorem nonCarry_noTrailingZero_step {p q r : List Bool}
    (hlast : (p ++ r).getLast? ≠ some false) (hpe : p.getLast? = some false) :
    (q ++ r).getLast? ≠ some false ∧ q ++ r ≠ [] := by
  cases r with
  | nil => simp only [append_nil] at hlast; exact absurd hpe hlast
  | cons b r' =>
    have hne : b :: r' ≠ [] := cons_ne_nil b r'
    exact ⟨by simpa [getLast?_append_of_ne_nil _ hne] using hlast,
      append_ne_nil_of_right_ne_nil q hne⟩

/-- `List.tribCarryLSB` preserves the absence of a trailing `false` bit (and always returns a
nonempty word). -/
theorem tribCarryLSB_noTrailingZero : ∀ rev : List Bool,
    rev.getLast? ≠ some false → (tribCarryLSB rev).getLast? ≠ some false ∧ tribCarryLSB rev ≠ []
  | [], _ => by simp
  | [true], _ => by simp
  | [true, true], _ => by simp
  | false :: r, hlast => by
    by_cases hpre : [true, true] <+: r
    · rcases hpre with ⟨r', rfl⟩
      exact carry_noTrailingZero_step (p := [false, true, true]) (q := [false, false, false])
        hlast (fun h ↦ tribCarryLSB_noTrailingZero r' h)
    · rw [tribCarryLSB_false_of_not_prefix hpre]
      exact nonCarry_noTrailingZero_step (p := [false]) (q := [true]) hlast rfl
  | true :: false :: r, hlast => by
    by_cases hpre : [true, true] <+: r
    · rcases hpre with ⟨r', rfl⟩
      exact carry_noTrailingZero_step (p := [true, false, true, true])
        (q := [false, false, false, false]) hlast (fun h ↦ tribCarryLSB_noTrailingZero r' h)
    · rw [tribCarryLSB_true_false_of_not_prefix hpre]
      exact nonCarry_noTrailingZero_step (p := [true, false]) (q := [false, true]) hlast rfl
  | true :: true :: false :: r, hlast => by
    by_cases hpre : [true, true] <+: r
    · rcases hpre with ⟨r', rfl⟩
      exact carry_noTrailingZero_step (p := [true, true, false, true, true])
        (q := [false, false, false, false, false]) hlast (fun h ↦ tribCarryLSB_noTrailingZero r' h)
    · rw [tribCarryLSB_true_true_false_of_not_prefix hpre]
      exact nonCarry_noTrailingZero_step (p := [true, true, false]) (q := [false, false, true])
        hlast rfl
  | true :: true :: true :: r, hlast => by
    have heq : tribCarryLSB (true :: true :: true :: r) = true :: true :: true :: r := rfl
    rw [heq]
    exact ⟨hlast, by simp⟩
termination_by rev _ => rev.length

private theorem tribState_append_list (u v : List Bool) :
    tribState (u ++ v) = v.foldl tribStep (tribState u) := by
  simp [tribState, foldl_append]

/-- **Unified state-delta theorem for `List.tribCarryLSB`.** For every `No111` LSB-first word
`rev`, applying `tribCarryLSB` modifies the MSB-first companion state `s = tribState rev.reverse`
solely according to `rev.leadingOnes ∈ {0, 1, 2}`:
* `leadingOnes = 0`: `s' = (s.1, s.2.1 + 1, s.2.2)`;
* `leadingOnes = 1`: `s' = (s.1 + 1, s.2.1 - 1, s.2.2)`;
* `leadingOnes = 2`: `s' = (s.1, s.2.1, s.2.2 + 1)`. -/
theorem tribState_reverse_tribCarryLSB {rev : List Bool} (hrev : rev.No111) :
    tribState (tribCarryLSB rev).reverse =
      if rev.leadingOnes = 0 then
        ((tribState rev.reverse).1, (tribState rev.reverse).2.1 + 1,
          (tribState rev.reverse).2.2)
      else if rev.leadingOnes = 1 then
        ((tribState rev.reverse).1 + 1, (tribState rev.reverse).2.1 - 1,
          (tribState rev.reverse).2.2)
      else
        ((tribState rev.reverse).1, (tribState rev.reverse).2.1,
          (tribState rev.reverse).2.2 + 1) := by
  refine no111_carry_ind (P := fun w ↦ tribState (tribCarryLSB w).reverse =
      if w.leadingOnes = 0 then
        ((tribState w.reverse).1, (tribState w.reverse).2.1 + 1, (tribState w.reverse).2.2)
      else if w.leadingOnes = 1 then
        ((tribState w.reverse).1 + 1, (tribState w.reverse).2.1 - 1, (tribState w.reverse).2.2)
      else
        ((tribState w.reverse).1, (tribState w.reverse).2.1, (tribState w.reverse).2.2 + 1))
    (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ rev hrev
  · intro r _ hhead ihr
    have hr0 : r.leadingOnes = 0 := leadingOnes_eq_zero_iff.mpr hhead
    simp only [hr0, ↓reduceIte] at ihr
    simp only [leadingOnes_cons_false, ↓reduceIte, tribCarryLSB_false_true_true, reverse_cons,
      append_assoc, cons_append, nil_append, tribState_append_list, ihr]
    rcases tribState r.reverse with ⟨x, y, z⟩
    simp only [foldl_cons, foldl_nil, tribStep, Bool.false_eq_true, ↓reduceIte]
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  · intro r _ hhead ihr
    have hr0 : r.leadingOnes = 0 := leadingOnes_eq_zero_iff.mpr hhead
    simp only [hr0, ↓reduceIte] at ihr
    simp only [leadingOnes_cons_true, leadingOnes_cons_false, Nat.zero_add,
      tribCarryLSB_true_false_true_true, reverse_cons, append_assoc, cons_append, nil_append,
      tribState_append_list, ihr]
    split_ifs <;> try contradiction
    rcases tribState r.reverse with ⟨x, y, z⟩
    simp only [foldl_cons, foldl_nil, tribStep, Bool.false_eq_true, ↓reduceIte]
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  · intro r _ hhead ihr
    have hr0 : r.leadingOnes = 0 := leadingOnes_eq_zero_iff.mpr hhead
    simp only [hr0, ↓reduceIte] at ihr
    simp only [leadingOnes_cons_true, leadingOnes_cons_false, Nat.zero_add,
      tribCarryLSB_true_true_false_true_true, reverse_cons, append_assoc, cons_append, nil_append,
      tribState_append_list, ihr]
    split_ifs <;> try contradiction
    rcases tribState r.reverse with ⟨x, y, z⟩
    simp only [foldl_cons, foldl_nil, tribStep, Bool.false_eq_true, ↓reduceIte]
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  · intro r _ hpre
    rw [tribCarryLSB_false_of_not_prefix hpre]
    simp only [leadingOnes_cons_false, ↓reduceIte, reverse_cons, tribState_append_list]
    rcases tribState r.reverse with ⟨x, y, z⟩
    simp only [foldl_cons, foldl_nil, tribStep, Bool.false_eq_true, ↓reduceIte]
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  · intro r _ hpre
    rw [tribCarryLSB_true_false_of_not_prefix hpre]
    simp only [leadingOnes_cons_true, leadingOnes_cons_false, Nat.zero_add, reverse_cons,
      append_assoc, cons_append, nil_append, tribState_append_list]
    split_ifs <;> try contradiction
    rcases tribState r.reverse with ⟨x, y, z⟩
    simp only [foldl_cons, foldl_nil, tribStep, Bool.false_eq_true, ↓reduceIte]
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  · intro r _ hpre
    rw [tribCarryLSB_true_true_false_of_not_prefix hpre]
    simp only [leadingOnes_cons_true, leadingOnes_cons_false, Nat.zero_add, reverse_cons,
      append_assoc, cons_append, nil_append, tribState_append_list]
    split_ifs <;> try contradiction
    rcases tribState r.reverse with ⟨x, y, z⟩
    simp only [foldl_cons, foldl_nil, tribStep, Bool.false_eq_true, ↓reduceIte]
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- Applying `List.tribCarryLSB` increments the MSB-first Tribonacci value by `1` on every `No111`
word. -/
theorem tribVal_reverse_tribCarryLSB {rev : List Bool} (hrev : rev.No111) :
    (tribCarryLSB rev).reverse.tribVal = rev.reverse.tribVal + 1 := by
  have h1 := tribVal_eq_tribState (tribCarryLSB rev).reverse
  have h2 := tribVal_eq_tribState rev.reverse
  have hs := tribState_reverse_tribCarryLSB hrev
  split_ifs at hs with h0 h1' <;>
    (rw [hs] at h1; dsimp only at h1; omega)

/-- Modulo-`3` run-length law for `List.tribCarryLSB`: for every `No111` word `rev`,
`(tribCarryLSB rev).leadingZeros % 3 = rev.leadingOnes % 3`. -/
theorem leadingZeros_tribCarryLSB_mod_three {rev : List Bool} (hrev : rev.No111) :
    (tribCarryLSB rev).leadingZeros % 3 = rev.leadingOnes % 3 := by
  refine no111_carry_ind (P := fun w ↦ (tribCarryLSB w).leadingZeros % 3 = w.leadingOnes % 3)
    (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ rev hrev
  · intro r _ hhead ihr
    rw [leadingOnes_eq_zero_iff.mpr hhead] at ihr
    simp only [tribCarryLSB_false_true_true, leadingZeros_cons_false, leadingOnes_cons_false]
    omega
  · intro r _ hhead ihr
    rw [leadingOnes_eq_zero_iff.mpr hhead] at ihr
    simp only [tribCarryLSB_true_false_true_true, leadingZeros_cons_false, leadingOnes_cons_true,
      leadingOnes_cons_false]
    omega
  · intro r _ hhead ihr
    rw [leadingOnes_eq_zero_iff.mpr hhead] at ihr
    simp only [tribCarryLSB_true_true_false_true_true, leadingZeros_cons_false,
      leadingOnes_cons_true, leadingOnes_cons_false]
    omega
  · intro r _ hpre; rw [tribCarryLSB_false_of_not_prefix hpre]; simp
  · intro r _ hpre; rw [tribCarryLSB_true_false_of_not_prefix hpre]; simp
  · intro r _ hpre; rw [tribCarryLSB_true_true_false_of_not_prefix hpre]; simp

end List

namespace Nat

/-! ### Canonical Tribonacci representations and the Tribonacci shift -/

/-- Canonical MSB-first Carlitz–Scoville–Hoggatt (Tribonacci) binary representation of `n : ℕ`. -/
def tribRep (n : ℕ) : List Bool :=
  (List.tribCarryLSB^[n] []).reverse

@[simp, grind =]
theorem tribRep_zero : tribRep 0 = [] := by rfl

/-- Successor recurrence `tribRep (n + 1) = (List.tribCarryLSB (tribRep n).reverse).reverse`. -/
theorem tribRep_succ (n : ℕ) :
    tribRep (n + 1) = (List.tribCarryLSB (tribRep n).reverse).reverse := by
  simp [tribRep, Function.iterate_succ_apply']

private theorem no111_iterate_tribCarryLSB : ∀ n : ℕ, (List.tribCarryLSB^[n] []).No111
  | 0 => List.no111_nil
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact (no111_iterate_tribCarryLSB n).no111_tribCarryLSB

private theorem noTrailingZero_iterate_tribCarryLSB :
    ∀ n : ℕ, (List.tribCarryLSB^[n] []).getLast? ≠ some false
  | 0 => by simp
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact (List.tribCarryLSB_noTrailingZero _ (noTrailingZero_iterate_tribCarryLSB n)).1

/-- Every `n.tribRep` avoids three consecutive `1`-bits. -/
theorem no111_tribRep (n : ℕ) : (tribRep n).No111 :=
  (List.no111_reverse_iff _).mpr (no111_iterate_tribCarryLSB n)

/-- Every `n.tribRep` is a valid canonical Tribonacci representation (`IsTribRep`). -/
theorem isTribRep_tribRep (n : ℕ) : (tribRep n).IsTribRep :=
  (no111_iterate_tribCarryLSB n).reverse_isTribRep (noTrailingZero_iterate_tribCarryLSB n)

/-- Decoding `n.tribRep` via `List.tribVal` recovers `n`. -/
@[simp]
theorem tribVal_tribRep (n : ℕ) : (tribRep n).tribVal = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tribRep_succ, List.tribVal_reverse_tribCarryLSB ((List.no111_reverse_iff _).mpr
      (no111_tribRep n)), List.reverse_reverse, ih]

/-- Any canonical Tribonacci representation `w` is recovered by `tribRep w.tribVal`. -/
theorem tribRep_tribVal {w : List Bool} (hw : w.IsTribRep) : tribRep w.tribVal = w :=
  (isTribRep_tribRep w.tribVal).eq_of_tribVal_eq hw (tribVal_tribRep w.tribVal)

@[simp]
theorem tribRep_eq_nil_iff {n : ℕ} : tribRep n = [] ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; rfl⟩
  have hval := tribVal_tribRep n
  rw [h, List.tribVal_nil] at hval
  exact hval.symm

/-- Nonemptiness characterization for `Nat.tribRep`. -/
theorem tribRep_ne_nil_iff {n : ℕ} : tribRep n ≠ [] ↔ 0 < n := by
  rw [ne_eq, tribRep_eq_nil_iff, Nat.pos_iff_ne_zero]

/-- `Nat.tribRep` is injective. -/
theorem tribRep_injective : Function.Injective tribRep := by
  intro m n h
  have hm := tribVal_tribRep m
  have hn := tribVal_tribRep n
  rw [h] at hm
  exact hm.symm.trans hn

@[simp, grind =]
theorem tribRep_one : tribRep 1 = [true] := by rfl

@[simp, grind =]
theorem tribRep_two : tribRep 2 = [true, false] := by rfl

@[simp, grind =]
theorem tribRep_three : tribRep 3 = [true, true] := by rfl

@[simp, grind =]
theorem tribRep_four : tribRep 4 = [true, false, false] := by rfl

/-- Canonical Tribonacci representation of `trib k` for `2 ≤ k`. -/
theorem tribRep_trib {k : ℕ} (hk : 2 ≤ k) :
    tribRep (trib k) = true :: List.replicate (k - 2) false := by
  have hrep : (true :: List.replicate (k - 2) false).IsTribRep :=
    List.isTribRep_true_append_replicate_false (k - 2)
  have hval : (true :: List.replicate (k - 2) false).tribVal = trib k := by
    rw [List.tribVal_true_append_replicate_false, Nat.sub_add_cancel hk]
  simpa [hval] using tribRep_tribVal hrep

/-- **Carlitz–Scoville–Hoggatt Bijection** between `ℕ` and canonical Tribonacci representations
`{w : List Bool // w.IsTribRep}`. -/
def tribRepEquiv : ℕ ≃ {w : List Bool // w.IsTribRep} where
  toFun n := ⟨tribRep n, isTribRep_tribRep n⟩
  invFun w := w.val.tribVal
  left_inv := tribVal_tribRep
  right_inv w := Subtype.ext (tribRep_tribVal w.property)

@[simp]
theorem tribRepEquiv_apply (n : ℕ) :
    tribRepEquiv n = ⟨tribRep n, isTribRep_tribRep n⟩ := by rfl

/-- Underlying binary word of `tribRepEquiv n`. -/
theorem coe_tribRepEquiv_apply (n : ℕ) : (tribRepEquiv n : List Bool) = tribRep n := by rfl

@[simp]
theorem tribRepEquiv_symm_apply (w : {w : List Bool // w.IsTribRep}) :
    tribRepEquiv.symm w = w.val.tribVal := by rfl

/-- The Tribonacci shift `σ(n) := (n.tribRep ++ [false]).tribVal`, shifting every `1`-bit of
`n.tribRep` one index higher in the Tribonacci basis. -/
def tribShift (n : ℕ) : ℕ :=
  List.tribVal (n.tribRep ++ [false])

/-- Definitional expansion of `Nat.tribShift`. -/
theorem tribShift_def (n : ℕ) : tribShift n = List.tribVal (n.tribRep ++ [false]) := by rfl

@[simp, grind =]
theorem tribShift_zero : tribShift 0 = 0 := by rfl

/-- Linear-algebra companion-state evaluation of `Nat.tribShift n`. -/
theorem tribShift_eq_tribState (n : ℕ) :
    (tribShift n : ℤ) =
      4 * (List.tribState n.tribRep).1 + 2 * (List.tribState n.tribRep).2.1 +
        (List.tribState n.tribRep).2.2 :=
  List.tribVal_append_false_eq_tribState n.tribRep

/-- Canonical representation of `tribShift n`: appends `false` when `n > 0` and stays `[]` at
`n = 0`. -/
@[simp]
theorem tribRep_tribShift (n : ℕ) :
    tribRep (tribShift n) = if n = 0 then [] else n.tribRep ++ [false] := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn), tribShift_def]
    exact tribRep_tribVal ((isTribRep_tribRep n).append_false (tribRep_ne_nil_iff.mpr
      (Nat.pos_of_ne_zero hn)))

/-- Positive-input canonical representation of `tribShift n`. -/
theorem tribRep_tribShift_of_pos {n : ℕ} (hn : 0 < n) :
    tribRep (tribShift n) = n.tribRep ++ [false] := by
  simp [hn.ne']

/-- Exact step equation for `Nat.tribShift`: `tribShift (m + 1) = tribShift m + 1` when
`m.tribRep` ends with `11`, and `tribShift m + 2` otherwise. -/
theorem tribShift_eq_add_step (m : ℕ) :
    tribShift (m + 1) = tribShift m + if m.tribRep.trailingOnes = 2 then 1 else 2 := by
  have hrev : m.tribRep.reverse.No111 := (List.no111_reverse_iff _).mpr (no111_tribRep m)
  have hs := List.tribState_reverse_tribCarryLSB hrev
  have hm1 := tribShift_eq_tribState (m + 1)
  have hm0 := tribShift_eq_tribState m
  rw [tribRep_succ] at hm1
  rw [List.reverse_reverse] at hs
  have hle : m.tribRep.trailingOnes ≤ 2 := (no111_tribRep m).trailingOnes_le_two
  change m.tribRep.reverse.leadingOnes ≤ 2 at hle
  rw [List.trailingOnes_def]
  split_ifs at hs with h0 h1 <;>
    (rw [hs] at hm1; dsimp only at hm1; split_ifs <;> omega)

/-- Exact step difference `tribShift (m + 1) - tribShift m`. -/
theorem tribShift_succ_sub (m : ℕ) :
    tribShift (m + 1) - tribShift m = if m.tribRep.trailingOnes = 2 then 1 else 2 := by
  rw [tribShift_eq_add_step]
  omega

/-- One-step strict increase `tribShift m < tribShift (m + 1)`. -/
theorem tribShift_lt_succ (m : ℕ) : tribShift m < tribShift (m + 1) := by
  rw [tribShift_eq_add_step]
  split_ifs <;> omega

/-- `Nat.tribShift` is strictly monotone on `ℕ`. -/
theorem tribShift_strictMono : StrictMono tribShift :=
  strictMono_nat_of_lt_succ tribShift_lt_succ

/-- `Nat.tribShift` is injective. -/
theorem tribShift_injective : Function.Injective tribShift :=
  tribShift_strictMono.injective

@[simp]
theorem tribShift_lt_iff {m n : ℕ} : tribShift m < tribShift n ↔ m < n :=
  tribShift_strictMono.lt_iff_lt

@[simp]
theorem tribShift_le_iff {m n : ℕ} : tribShift m ≤ tribShift n ↔ m ≤ n :=
  tribShift_strictMono.le_iff_le

/-- Inflation bound `n ≤ tribShift n` for all `n : ℕ`. -/
theorem le_tribShift (n : ℕ) : n ≤ tribShift n :=
  tribShift_strictMono.id_le n

/-- Strict inflation bound `n < tribShift n` for all `0 < n`. -/
theorem lt_tribShift {n : ℕ} (hn : 0 < n) : n < tribShift n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k _ ih => exact lt_of_le_of_lt ih (tribShift_lt_succ k)

/-- On Tribonacci numbers `trib k` (`2 ≤ k`), `tribShift` shifts the index by `+1`. -/
theorem tribShift_trib {k : ℕ} (hk : 2 ≤ k) : tribShift (trib k) = trib (k + 1) := by
  rw [tribShift_def, tribRep_trib hk, List.cons_append, ← List.replicate_succ',
    List.tribVal_true_append_replicate_false, show k - 2 + 1 + 2 = k + 1 by omega]

/-- Range characterization for `Nat.tribShift`: `m ∈ Set.range tribShift` if and only if
`m = 0` or `m.tribRep.getLast? = some false` (equivalently `1 ≤ m.tribRep.trailingZeros`). -/
theorem mem_range_tribShift_iff {m : ℕ} :
    m ∈ Set.range tribShift ↔ m = 0 ∨ m.tribRep.getLast? = some false := by
  constructor
  · rintro ⟨n, rfl⟩
    rcases eq_or_ne n 0 with rfl | hn
    · exact Or.inl rfl
    · right
      simp [tribRep_tribShift, hn]
  · rintro (rfl | hlast)
    · exact ⟨0, tribShift_zero⟩
    · have hne : m.tribRep ≠ [] := fun hnil ↦ by simp [hnil] at hlast
      have hlast_val : m.tribRep.getLast hne = false := by
        rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hlast
        exact hlast
      have hsplit : m.tribRep.dropLast ++ [false] = m.tribRep := by
        simpa [hlast_val] using List.dropLast_append_getLast hne
      have hdrop_no : m.tribRep.dropLast.No111 :=
        (no111_tribRep m).of_prefix (List.dropLast_prefix m.tribRep)
      have hdrop_head : m.tribRep.dropLast.head? ≠ some false := by
        rcases hrep : m.tribRep with _ | ⟨b, u⟩
        · exact absurd hrep hne
        · have hb : b = true := by
            simpa [hrep] using (isTribRep_tribRep m).head_eq_true hne
          subst hb
          cases u with
          | nil => simp [hrep] at hlast
          | cons c u' => simp
      refine ⟨m.tribRep.dropLast.tribVal, ?_⟩
      rw [tribShift_def, tribRep_tribVal ⟨hdrop_no, hdrop_head⟩, hsplit, tribVal_tribRep]

/-- Equivalence between `m ∈ Set.range tribShift` and `m = 0 ∨ 1 ≤ m.tribRep.trailingZeros`. -/
theorem mem_range_tribShift_iff_trailingZeros {m : ℕ} :
    m ∈ Set.range tribShift ↔ m = 0 ∨ 1 ≤ m.tribRep.trailingZeros := by
  rw [mem_range_tribShift_iff, List.one_le_trailingZeros_iff]

/-- For every `1 ≤ n`, the trailing-zero run length of `n.tribRep` modulo `3` equals the
trailing-one run length of `(n - 1).tribRep`. -/
theorem trailingZeros_tribRep_mod_three {n : ℕ} (hn : 1 ≤ n) :
    n.tribRep.trailingZeros % 3 = (n - 1).tribRep.trailingOnes := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, tribRep_succ, List.trailingZeros_reverse, List.trailingOnes_def]
  have hrev : m.tribRep.reverse.No111 := (List.no111_reverse_iff _).mpr (no111_tribRep m)
  rw [List.leadingZeros_tribCarryLSB_mod_three hrev]
  exact Nat.mod_eq_of_lt (by have hle := hrev.leadingOnes_le_two; omega)

/-! ### Benchmark witnesses and non-vacuity -/

/-- Canonical Tribonacci benchmark: `[true, true, false, true, true, false]` represents `43`
(`24 + 13 + 4 + 2`), and its linear-algebra companion state is `(13, 10, 7)`. -/
theorem tribRep_43_witness :
    tribRep 43 = [true, true, false, true, true, false] ∧
      List.tribState [true, true, false, true, true, false] = (13, 10, 7) := by
  decide

/-- Non-vacuity witness for the two-step law of `Nat.tribShift`: `tribShift 3 = 6`,
`tribShift 4 = 7` (step `1`, since `3.tribRep = [true, true]`), and `tribShift 5 = 9` (step `2`). -/
theorem tribShift_step_witnesses :
    tribShift 3 = 6 ∧ tribShift 4 = 7 ∧ tribShift 5 = 9 := by
  decide

/-- Non-tautology witness: `1` does not lie in `Set.range tribShift` (its representation `[true]`
ends in `true`), whereas `2 = tribShift 1` does. -/
theorem exists_mem_and_not_mem_range_tribShift :
    (∃ m > 0, m ∈ Set.range tribShift) ∧ (∃ m, m ∉ Set.range tribShift) := by
  refine ⟨⟨2, by decide, 1, by decide⟩, ⟨1, ?_⟩⟩
  rw [mem_range_tribShift_iff]
  decide

end Nat
