module

public import PaperLib.Combinatorics.Words.Bifix
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Run-Length Constrained Words, Binary Solus and Multus Words, and Positional Cantor Values

This module develops general contiguous run lengths on finite words `List α` over an alphabet with
decidable equality, binary bit weights, bitwise complements, and the two complementary run-length
constrained binary word families:

- **solus words** (`List.IsSolus`): binary words with no adjacent `true` entries (equivalently,
  longest `true`-run at most `1`), enumerated by the Fibonacci sequence `Nat.fib (m + 2)`;
- **multus words** (`List.IsMultus`): binary words with no isolated `true` entries (every `true`
  has at least one `true` neighbor), characterized by a disjoint prefix grammar and a fourth-order
  linear recurrence.

Finally, we define the positional Cantor value `List.cantorVal ϑ ω` in base `ϑ : ℝ`, prove its
finite-sum representation, prefix and complement laws, universal and solus upper bounds, and strict
interval separation at the first letter for `0 ≤ ϑ ≤ 1 / 2`.

## Main declarations

- `List.leadingRun`, `List.longestRun`, `List.HasMaxRun`:
  leading and longest contiguous `a`-run lengths, injective letterwise-map invariance, and upper
  run-length bounds with concrete and polymorphic witnesses.
- `List.bitVal`, `List.bitSum`, `List.bitCompl`:
  binary bit values, `true`-counts, and involutive bitwise complementation with sum and run-length
  duality.
- `List.IsSolus`, `List.IsMultus`, `List.solusWords`, `List.multusWords`:
  solus and multus predicates, exact disjoint prefix decompositions, finite word sets of fixed
  length, disjoint-union recurrences, and exact cardinalities (`List.card_solusWords`,
  `List.card_multusWords_add_four`).
- `List.cantorVal`:
  positional Cantor value in base `ϑ : ℝ`, finite-sum expansion `List.cantorVal_eq_sum`,
  complement symmetry `List.cantorVal_bitCompl`, solus upper bound `List.cantorVal_le_of_isSolus`,
  and strict prefix separation `List.cantorVal_cons_false_lt_cons_true`.
-/

@[expose] public section

namespace List

section RunLength

variable {α : Type*} [DecidableEq α]

/-- The length of the maximal prefix of `ω` consisting entirely of copies of `a`. -/
def leadingRun (a : α) : List α → ℕ
  | [] => 0
  | b :: ω => if b = a then leadingRun a ω + 1 else 0

lemma leadingRun_def (a : α) (ω : List α) :
    leadingRun a ω = match ω with
      | [] => 0
      | b :: ω' => if b = a then leadingRun a ω' + 1 else 0 := by cases ω <;> rfl

@[simp, grind =] lemma leadingRun_nil (a : α) : leadingRun a [] = 0 := rfl

@[simp, grind =] lemma leadingRun_cons (a b : α) (ω : List α) :
    leadingRun a (b :: ω) = if b = a then leadingRun a ω + 1 else 0 := rfl

lemma leadingRun_cons_self (a : α) (ω : List α) : leadingRun a (a :: ω) = leadingRun a ω + 1 := by
  simp only [leadingRun_cons, ↓reduceIte]

lemma leadingRun_cons_of_ne {a b : α} (h : b ≠ a) (ω : List α) : leadingRun a (b :: ω) = 0 := by
  simp only [leadingRun_cons, h, ↓reduceIte]

/-- The leading `a`-run of `ω` never exceeds the length of `ω`. -/
lemma leadingRun_le_length (a : α) (ω : List α) : leadingRun a ω ≤ ω.length := by
  induction ω with
  | nil => simp
  | cons b ω ih => simp only [leadingRun_cons, length_cons]; split_ifs <;> omega

/-- The leading `a`-run of `ω` vanishes iff `ω` does not begin with `a`. -/
lemma leadingRun_eq_zero_iff (a : α) (ω : List α) :
    leadingRun a ω = 0 ↔ ω.head? ≠ some a := by
  cases ω with
  | nil => simp
  | cons b ω =>
    simp only [leadingRun_cons, head?_cons, ne_eq, Option.some.injEq]
    split_ifs with h <;> simp [h]

/-- The leading `a`-run of `replicate n a` equals `n`. -/
@[simp, grind =] lemma leadingRun_replicate (a : α) (n : ℕ) :
    leadingRun a (replicate n a) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [replicate_succ, ih]

/-- An injective letterwise map preserves leading run lengths. -/
lemma leadingRun_map_of_injective {β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (a : α) (ω : List α) :
    leadingRun (f a) (ω.map f) = leadingRun a ω := by
  induction ω with
  | nil => rfl
  | cons b ω ih => simp only [map_cons, leadingRun_cons, hf.eq_iff, ih]

/-- The length of the longest contiguous run of copies of `a` in `ω`. -/
def longestRun (a : α) : List α → ℕ
  | [] => 0
  | b :: ω => max (leadingRun a (b :: ω)) (longestRun a ω)

lemma longestRun_def (a : α) (ω : List α) :
    longestRun a ω = match ω with
      | [] => 0
      | b :: ω' => max (leadingRun a (b :: ω')) (longestRun a ω') := by cases ω <;> rfl

@[simp, grind =] lemma longestRun_nil (a : α) : longestRun a [] = 0 := rfl

@[simp, grind =] lemma longestRun_cons (a b : α) (ω : List α) :
    longestRun a (b :: ω) = max (leadingRun a (b :: ω)) (longestRun a ω) := rfl

/-- The leading `a`-run of `ω` is at most the longest `a`-run of `ω`. -/
lemma leadingRun_le_longestRun (a : α) (ω : List α) : leadingRun a ω ≤ longestRun a ω := by
  cases ω with
  | nil => simp
  | cons b ω => exact le_max_left _ _

/-- The longest `a`-run of `ω` never exceeds the length of `ω`. -/
lemma longestRun_le_length (a : α) (ω : List α) : longestRun a ω ≤ ω.length := by
  induction ω with
  | nil => simp
  | cons b ω ih =>
    rw [longestRun_cons]
    exact max_le (leadingRun_le_length a (b :: ω)) (ih.trans (Nat.le_succ _))

/-- Prepending a letter distinct from `a` does not change `longestRun a`. -/
lemma longestRun_cons_of_ne {a b : α} (h : b ≠ a) (ω : List α) :
    longestRun a (b :: ω) = longestRun a ω := by
  simp only [longestRun_cons, leadingRun_cons_of_ne h, Nat.zero_max]

/-- The longest `a`-run of `ω` is `0` if and only if `a` does not occur in `ω`. -/
lemma longestRun_eq_zero_iff (a : α) (ω : List α) : longestRun a ω = 0 ↔ a ∉ ω := by
  induction ω with
  | nil => simp
  | cons b ω ih =>
    by_cases h : b = a
    · subst h
      simp only [longestRun_cons, leadingRun_cons_self, mem_cons, true_or, not_true_eq_false,
        iff_false]
      omega
    · rw [longestRun_cons_of_ne h, ih, mem_cons]; simp [Ne.symm h]

/-- The longest `a`-run of `replicate n a` equals `n`. -/
@[simp, grind =] lemma longestRun_replicate (a : α) (n : ℕ) :
    longestRun a (replicate n a) = n :=
  le_antisymm
    (by simpa [length_replicate] using longestRun_le_length a (replicate n a))
    (by simpa [leadingRun_replicate] using leadingRun_le_longestRun a (replicate n a))

/-- An injective letterwise map preserves longest run lengths. -/
lemma longestRun_map_of_injective {β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (a : α) (ω : List α) :
    longestRun (f a) (ω.map f) = longestRun a ω := by
  induction ω with
  | nil => rfl
  | cons b ω ih =>
    rw [map_cons, longestRun_cons, longestRun_cons, ← map_cons,
      leadingRun_map_of_injective hf, ih]

/-- Predicate asserting that every contiguous run of copies of `a` in `ω` has length at most `k`. -/
def HasMaxRun (a : α) (k : ℕ) (ω : List α) : Prop := longestRun a ω ≤ k

lemma hasMaxRun_def (a : α) (k : ℕ) (ω : List α) : HasMaxRun a k ω ↔ longestRun a ω ≤ k := Iff.rfl

/-- Decidability of `List.HasMaxRun`. -/
instance instDecidableHasMaxRun (a : α) (k : ℕ) (ω : List α) : Decidable (HasMaxRun a k ω) :=
  inferInstanceAs (Decidable (longestRun a ω ≤ k))

/-- The empty word satisfies `HasMaxRun a k` for every letter `a` and bound `k`. -/
@[simp] lemma hasMaxRun_nil (a : α) (k : ℕ) : HasMaxRun a k [] := by simp [HasMaxRun]

/-- An injective letterwise map preserves and reflects `HasMaxRun`. -/
lemma hasMaxRun_map_of_injective {β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (a : α) (k : ℕ) (ω : List α) :
    HasMaxRun (f a) k (ω.map f) ↔ HasMaxRun a k ω := by
  simp only [HasMaxRun, longestRun_map_of_injective hf]

/-- Over any nontrivial alphabet with decidable equality, there exists a word with maximum
`a`-run `≤ 1` containing `a` twice non-adjacently. -/
lemma exists_hasMaxRun_of_nontrivial [Nontrivial α] (a : α) :
    ∃ ω : List α, HasMaxRun a 1 ω ∧ 2 ≤ ω.count a := by
  obtain ⟨b, hba⟩ := exists_ne a
  exact ⟨[a, b, a], by simp [HasMaxRun, hba], by simp [hba]⟩

/-- For every letter `a` and bound `k`, `replicate (k + 1) a` violates `HasMaxRun a k`. -/
lemma not_hasMaxRun_replicate_succ (a : α) (k : ℕ) :
    ¬ HasMaxRun a k (replicate (k + 1) a) := by simp [HasMaxRun]

end RunLength

section BinaryWords

/-- The binary digit value (`false ↦ 0`, `true ↦ 1`) as a natural number. -/
def bitVal (b : Bool) : ℕ := if b then 1 else 0

lemma bitVal_def (b : Bool) : bitVal b = if b then 1 else 0 := rfl

@[simp, grind =] lemma bitVal_false : bitVal false = 0 := rfl

@[simp, grind =] lemma bitVal_true : bitVal true = 1 := rfl

/-- The Hamming weight (number of `true` entries) of a binary word `ω : List Bool`. -/
def bitSum (ω : List Bool) : ℕ := ω.count true

lemma bitSum_def (ω : List Bool) : bitSum ω = ω.count true := rfl

@[simp, grind =] lemma bitSum_nil : bitSum [] = 0 := rfl

@[simp, grind =] lemma bitSum_cons_false (ω : List Bool) : bitSum (false :: ω) = bitSum ω := by
  simp [bitSum]

@[simp, grind =] lemma bitSum_cons_true (ω : List Bool) : bitSum (true :: ω) = bitSum ω + 1 := by
  simp [bitSum]

/-- Concatenation is additive for `List.bitSum`. -/
@[simp, grind =] lemma bitSum_append (ω₁ ω₂ : List Bool) :
    bitSum (ω₁ ++ ω₂) = bitSum ω₁ + bitSum ω₂ := by simp [bitSum, count_append]

/-- The bit sum of a binary word does not exceed its length. -/
lemma bitSum_le_length (ω : List Bool) : bitSum ω ≤ ω.length := by
  simpa [bitSum] using count_le_length (a := true) (l := ω)

/-- The bit sum of `ω` equals the sum of `bitVal` mapped across `ω`. -/
lemma bitSum_eq_sum_map_bitVal (ω : List Bool) : bitSum ω = (ω.map bitVal).sum := by
  induction ω with
  | nil => rfl
  | cons b ω ih => cases b <;> simp [ih, Nat.add_comm]

/-- Letterwise Boolean negation (bitwise complement) on binary words. -/
def bitCompl (ω : List Bool) : List Bool := ω.map (!·)

lemma bitCompl_def (ω : List Bool) : bitCompl ω = ω.map (!·) := rfl

@[simp, grind =] lemma bitCompl_nil : bitCompl [] = [] := rfl

@[simp, grind =] lemma bitCompl_cons (b : Bool) (ω : List Bool) :
    bitCompl (b :: ω) = (!b) :: bitCompl ω := rfl

@[simp, grind =] lemma length_bitCompl (ω : List Bool) : (bitCompl ω).length = ω.length := by
  simp [bitCompl]

@[simp, grind =] lemma bitCompl_bitCompl (ω : List Bool) : bitCompl (bitCompl ω) = ω := by
  simp [bitCompl, Function.comp_def]

/-- Bitwise complementation is an involution on `List Bool`. -/
lemma bitCompl_involutive : Function.Involutive bitCompl := bitCompl_bitCompl

/-- Bitwise complementation is a bijection on `List Bool`. -/
lemma bitCompl_bijective : Function.Bijective bitCompl := bitCompl_involutive.bijective

/-- The bit sums of a binary word and its complement sum to the word length. -/
lemma bitSum_bitCompl (ω : List Bool) : (bitCompl ω).bitSum + ω.bitSum = ω.length := by
  induction ω with
  | nil => rfl
  | cons b ω ih =>
    cases b with
    | false =>
      simp only [bitCompl_cons, Bool.not_false, bitSum_cons_true, bitSum_cons_false, length_cons]
      omega
    | true =>
      simp only [bitCompl_cons, Bool.not_true, bitSum_cons_false, bitSum_cons_true, length_cons]
      omega

/-- Bitwise complementation exchanges the longest `b`-run and longest `(!b)`-run. -/
lemma longestRun_bitCompl (b : Bool) (ω : List Bool) :
    longestRun (!b) (bitCompl ω) = longestRun b ω :=
  longestRun_map_of_injective (Function.Involutive.injective Bool.not_not) b ω

end BinaryWords

section SolusWords

/-- A binary word `ω : List Bool` is *solus* if no two adjacent entries are both `true`. -/
def IsSolus (ω : List Bool) : Prop :=
  ∀ i (h : i + 1 < ω.length), ¬ (ω[i] = true ∧ ω[i + 1] = true)

lemma isSolus_def (ω : List Bool) :
    IsSolus ω ↔ ∀ i (h : i + 1 < ω.length), ¬ (ω[i] = true ∧ ω[i + 1] = true) := Iff.rfl

@[simp] lemma isSolus_nil : IsSolus [] := fun _ h ↦ by simp at h

@[simp] lemma isSolus_singleton (b : Bool) : IsSolus [b] := fun _ h ↦ by simp at h

@[simp] lemma isSolus_cons_false (ω : List Bool) : IsSolus (false :: ω) ↔ IsSolus ω :=
  ⟨fun h i hi ↦ h (i + 1) (Nat.succ_lt_succ hi),
    fun h i hi ↦ match i with
      | 0 => by simp
      | j + 1 => h j (Nat.lt_of_succ_lt_succ hi)⟩

@[simp] lemma isSolus_cons_true_cons_false (ω : List Bool) :
    IsSolus (true :: false :: ω) ↔ IsSolus ω :=
  ⟨fun h i hi ↦ h (i + 2) (Nat.succ_lt_succ (Nat.succ_lt_succ hi)),
    fun h i hi ↦ match i with
      | 0 | 1 => by simp
      | j + 2 => h j (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi))⟩

@[simp] lemma not_isSolus_cons_true_cons_true (ω : List Bool) :
    ¬ IsSolus (true :: true :: ω) := fun h ↦ h 0 (by simp) ⟨rfl, rfl⟩

/-- A binary word is solus if and only if its longest `true`-run has length at most `1`. -/
theorem isSolus_iff_longestRun_le_one (ω : List Bool) : ω.IsSolus ↔ ω.longestRun true ≤ 1 := by
  induction ω with
  | nil => simp
  | cons b ω ih =>
    cases b with
    | false => rw [isSolus_cons_false, longestRun_cons_of_ne Bool.false_ne_true, ih]
    | true =>
      cases ω with
      | nil => simp
      | cons c ω' =>
        cases c with
        | false =>
          rw [isSolus_cons_false, longestRun_cons_of_ne Bool.false_ne_true] at ih
          rw [isSolus_cons_true_cons_false, longestRun_cons,
            longestRun_cons_of_ne Bool.false_ne_true]
          have hlead : leadingRun true (true :: false :: ω') = 1 := rfl
          rw [hlead, max_le_iff]; simp [ih]
        | true =>
          simp only [not_isSolus_cons_true_cons_true, false_iff, not_le]
          calc 1 < leadingRun true (true :: true :: ω') := by
                simp only [leadingRun_cons, ↓reduceIte]; omega
            _ ≤ longestRun true (true :: true :: ω') :=
                leadingRun_le_longestRun true (true :: true :: ω')

/-- Decidability of `List.IsSolus`. -/
instance instDecidablePredIsSolus : DecidablePred IsSolus :=
  fun ω ↦ decidable_of_iff (ω.longestRun true ≤ 1) (isSolus_iff_longestRun_le_one ω).symm

/-- Every all-`false` binary word is solus. -/
lemma isSolus_replicate_false (m : ℕ) : IsSolus (replicate m false) := by
  induction m with
  | zero => exact isSolus_nil
  | succ m ih => simpa [replicate_succ] using ih

/-- Disjoint prefix characterization of solus binary words. -/
theorem isSolus_prefix_cases (ω : List Bool) :
    ω.IsSolus ↔
      ω = [] ∨ ω = [true] ∨
        ∃ ω', ω'.IsSolus ∧ (ω = false :: ω' ∨ ω = true :: false :: ω') := by
  constructor
  · intro h
    match ω with
    | [] => exact Or.inl rfl
    | false :: ω' => exact Or.inr (Or.inr ⟨ω', (isSolus_cons_false ω').mp h, Or.inl rfl⟩)
    | [true] => exact Or.inr (Or.inl rfl)
    | true :: false :: ω' =>
      exact Or.inr (Or.inr ⟨ω', (isSolus_cons_true_cons_false ω').mp h, Or.inr rfl⟩)
    | true :: true :: ω' => exact absurd h (not_isSolus_cons_true_cons_true ω')
  · rintro (rfl | rfl | ⟨ω', hω', rfl | rfl⟩)
    · exact isSolus_nil
    · exact isSolus_singleton true
    · exact (isSolus_cons_false ω').mpr hω'
    · exact (isSolus_cons_true_cons_false ω').mpr hω'

end SolusWords

section MultusWords

/-- A binary word `ω : List Bool` is *multus* if every `true` entry has at least one adjacent
`true` neighbor (i.e., `ω` has no isolated `true`). -/
def IsMultus (ω : List Bool) : Prop :=
  ∀ i (hi : i < ω.length), ω[i] = true →
    (∃ h : 0 < i, ω[i - 1] = true) ∨ (∃ h : i + 1 < ω.length, ω[i + 1] = true)

lemma isMultus_def (ω : List Bool) :
    IsMultus ω ↔
      ∀ i (hi : i < ω.length), ω[i] = true →
        (∃ h : 0 < i, ω[i - 1] = true) ∨ (∃ h : i + 1 < ω.length, ω[i + 1] = true) :=
  Iff.rfl

/-- Decidability of `List.IsMultus`. -/
instance instDecidablePredIsMultus : DecidablePred IsMultus := fun ω ↦
  decidable_of_iff
    (∀ i : Fin ω.length, ω[i.val] = true →
      (if h : 0 < i.val then ω[i.val - 1] = true else False) ∨
      (if h : i.val + 1 < ω.length then ω[i.val + 1] = true else False))
    ⟨fun h i hi hval ↦ (h ⟨i, hi⟩ hval).elim
      (fun hL ↦ by split_ifs at hL with h0; exact Or.inl ⟨h0, hL⟩)
      (fun hR ↦ by split_ifs at hR with h1; exact Or.inr ⟨h1, hR⟩),
    fun h i hval ↦ (h i.val i.isLt hval).elim
      (fun ⟨h0, hp⟩ ↦ Or.inl (by simp [h0, hp]))
      (fun ⟨h1, hn⟩ ↦ Or.inr (by simp [h1, hn]))⟩

@[simp] lemma isMultus_nil : IsMultus [] := fun _ hi ↦ by simp at hi

@[simp] lemma not_isMultus_singleton_true : ¬ IsMultus [true] := by
  intro h
  rcases h 0 (by simp) rfl with ⟨h0, _⟩ | ⟨h1, _⟩
  · omega
  · simp at h1

lemma isMultus_singleton_false : IsMultus [false] := by
  intro i hi hval
  cases i with
  | zero => simp at hval
  | succ j => simp at hi

@[simp] lemma isMultus_pair_true : IsMultus [true, true] := by
  intro i hi _
  match i with
  | 0 => exact Or.inr ⟨by simp, rfl⟩
  | 1 => exact Or.inl ⟨by omega, rfl⟩
  | j + 2 => simp at hi

@[simp] lemma isMultus_triple_true : IsMultus [true, true, true] := by
  intro i hi _
  match i with
  | 0 => exact Or.inr ⟨by simp, rfl⟩
  | 1 | 2 => exact Or.inl ⟨by omega, rfl⟩
  | j + 3 => simp at hi

@[simp] lemma not_isMultus_cons_true_cons_false (ω : List Bool) :
    ¬ IsMultus (true :: false :: ω) := by
  intro h
  rcases h 0 (by simp) rfl with ⟨h0, _⟩ | ⟨_, hnext⟩
  · omega
  · simp at hnext

@[simp] lemma isMultus_cons_false (ω : List Bool) : IsMultus (false :: ω) ↔ IsMultus ω := by
  constructor
  · intro h i hi hval
    rcases h (i + 1) (Nat.succ_lt_succ hi) hval with ⟨_, hprev⟩ | ⟨hnext, hval'⟩
    · cases i with
      | zero => simp at hprev
      | succ j => exact Or.inl ⟨Nat.succ_pos j, hprev⟩
    · exact Or.inr ⟨Nat.lt_of_succ_lt_succ hnext, hval'⟩
  · intro h i hi hval
    cases i with
    | zero => simp at hval
    | succ j =>
      rcases h j (Nat.lt_of_succ_lt_succ hi) hval with ⟨h0, hprev⟩ | ⟨hnext, hval'⟩
      · cases j with
        | zero => omega
        | succ k => exact Or.inl ⟨Nat.succ_pos _, hprev⟩
      · exact Or.inr ⟨Nat.succ_lt_succ hnext, hval'⟩

/-- Prepending `true :: true` preserves `List.IsMultus`. -/
lemma isMultus_cons_true_true_of_isMultus {ω : List Bool} (h : ω.IsMultus) :
    (true :: true :: ω).IsMultus := by
  intro i hi hval
  match i with
  | 0 => exact Or.inr ⟨by simp, rfl⟩
  | 1 | 2 => exact Or.inl ⟨by omega, rfl⟩
  | j + 3 =>
    have hj : j + 1 < ω.length := by simp only [length_cons] at hi; omega
    rcases h (j + 1) hj hval with ⟨_, hprev⟩ | ⟨hnext, hval'⟩
    · exact Or.inl ⟨by omega, hprev⟩
    · exact Or.inr ⟨by simp only [length_cons]; omega, hval'⟩

/-- Prepending `true :: true :: true :: false` preserves and reflects `List.IsMultus`. -/
@[simp] lemma isMultus_cons_true_true_true_false (ω : List Bool) :
    IsMultus (true :: true :: true :: false :: ω) ↔ IsMultus ω := by
  constructor
  · intro h i hi hval
    have hi' : i + 4 < (true :: true :: true :: false :: ω).length := by
      simp only [length_cons]; omega
    rcases h (i + 4) hi' hval with ⟨_, hprev⟩ | ⟨hnext, hval'⟩
    · cases i with
      | zero => simp at hprev
      | succ j => exact Or.inl ⟨Nat.succ_pos j, hprev⟩
    · exact Or.inr ⟨by simp only [length_cons] at hnext; omega, hval'⟩
  · intro h i hi hval
    match i with
    | 0 => exact Or.inr ⟨by simp, rfl⟩
    | 1 | 2 => exact Or.inl ⟨by omega, rfl⟩
    | 3 => simp at hval
    | j + 4 =>
      have hj : j < ω.length := by simp only [length_cons] at hi; omega
      rcases h j hj hval with ⟨h0, hprev⟩ | ⟨hnext, hval'⟩
      · cases j with
        | zero => omega
        | succ k => exact Or.inl ⟨by omega, hprev⟩
      · exact Or.inr ⟨by simp only [length_cons]; omega, hval'⟩

private lemma isMultus_of_cons_true_true_cons_false {ω : List Bool}
    (h : IsMultus (true :: true :: false :: ω)) : IsMultus (false :: ω) := by
  rw [isMultus_cons_false]
  intro i hi hval
  have hi' : i + 3 < (true :: true :: false :: ω).length := by simp only [length_cons]; omega
  rcases h (i + 3) hi' hval with ⟨_, hprev⟩ | ⟨hnext, hval'⟩
  · cases i with
    | zero => simp at hprev
    | succ j => exact Or.inl ⟨Nat.succ_pos j, hprev⟩
  · exact Or.inr ⟨by simp only [length_cons] at hnext; omega, hval'⟩

private lemma isMultus_of_cons_four_true {ω : List Bool}
    (h : IsMultus (true :: true :: true :: true :: ω)) : IsMultus (true :: true :: ω) := by
  intro i hi hval
  match i with
  | 0 => exact Or.inr ⟨by simp, rfl⟩
  | 1 | 2 => exact Or.inl ⟨by omega, rfl⟩
  | j + 3 =>
    have hj : j + 5 < (true :: true :: true :: true :: ω).length := by
      simp only [length_cons] at hi ⊢; omega
    rcases h (j + 5) hj hval with ⟨_, hprev⟩ | ⟨hnext, hval'⟩
    · exact Or.inl ⟨by omega, hprev⟩
    · exact Or.inr ⟨by simp only [length_cons] at hnext ⊢; omega, hval'⟩

/-- Every all-`false` binary word is multus. -/
lemma isMultus_replicate_false (m : ℕ) : IsMultus (replicate m false) := by
  induction m with
  | zero => exact isMultus_nil
  | succ m ih => simpa [replicate_succ] using ih

/-- Exact prefix grammar characterizing multus binary words. -/
theorem isMultus_prefix_cases (ω : List Bool) :
    ω.IsMultus ↔
      ω = [] ∨ ω = [true, true, true] ∨
        ∃ ω', ω'.IsMultus ∧
          (ω = false :: ω' ∨ ω = true :: true :: ω' ∨ ω = true :: true :: true :: false :: ω') := by
  constructor
  · intro h
    match ω with
    | [] => exact Or.inl rfl
    | false :: ω' => exact Or.inr (Or.inr ⟨ω', (isMultus_cons_false ω').mp h, Or.inl rfl⟩)
    | [true] => exact absurd h not_isMultus_singleton_true
    | true :: false :: ω' => exact absurd h (not_isMultus_cons_true_cons_false ω')
    | [true, true] => exact Or.inr (Or.inr ⟨[], isMultus_nil, Or.inr (Or.inl rfl)⟩)
    | true :: true :: false :: ω'' =>
      exact Or.inr (Or.inr ⟨false :: ω'', isMultus_of_cons_true_true_cons_false h,
        Or.inr (Or.inl rfl)⟩)
    | [true, true, true] => exact Or.inr (Or.inl rfl)
    | true :: true :: true :: false :: ω'' =>
      exact Or.inr (Or.inr ⟨ω'', (isMultus_cons_true_true_true_false ω'').mp h,
        Or.inr (Or.inr rfl)⟩)
    | true :: true :: true :: true :: ω'' =>
      exact Or.inr (Or.inr ⟨true :: true :: ω'', isMultus_of_cons_four_true h,
        Or.inr (Or.inl rfl)⟩)
  · rintro (rfl | rfl | ⟨ω', hω', rfl | rfl | rfl⟩)
    · exact isMultus_nil
    · exact isMultus_triple_true
    · exact (isMultus_cons_false ω').mpr hω'
    · exact isMultus_cons_true_true_of_isMultus hω'
    · exact (isMultus_cons_true_true_true_false ω').mpr hω'

end MultusWords

section WordSetsAndEnumeration

/-- Splitting binary words of length `m + 1` into the disjoint union of words starting with
`false` and words starting with `true`. -/
theorem wordsOfLength_succ_eq_disjUnion (m : ℕ) :
    wordsOfLength Bool (m + 1) =
      ((wordsOfLength Bool m).map ⟨(false :: ·), cons_injective⟩).disjUnion
        ((wordsOfLength Bool m).map ⟨(true :: ·), cons_injective⟩)
        (Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
          rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_map.mp h₂ with ⟨_, _, h⟩
          cases h) := by
  ext ω
  simp only [mem_wordsOfLength, Finset.mem_disjUnion, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · intro hlen
    cases ω with
    | nil => simp at hlen
    | cons b ω' =>
      cases b with
      | false => exact Or.inl ⟨ω', by simpa using hlen, rfl⟩
      | true => exact Or.inr ⟨ω', by simpa using hlen, rfl⟩
  · rintro (⟨ω', hlen, rfl⟩ | ⟨ω', hlen, rfl⟩) <;> simp [hlen]

/-- The finite set of solus binary words of exact length `m`. -/
def solusWords (m : ℕ) : Finset (List Bool) := (wordsOfLength Bool m).filter IsSolus

lemma solusWords_def (m : ℕ) : solusWords m = (wordsOfLength Bool m).filter IsSolus := rfl

@[simp, grind =] lemma mem_solusWords {m : ℕ} {ω : List Bool} :
    ω ∈ solusWords m ↔ ω.length = m ∧ ω.IsSolus := by
  rw [solusWords_def, Finset.mem_filter, mem_wordsOfLength]

/-- The finite set of multus binary words of exact length `m`. -/
def multusWords (m : ℕ) : Finset (List Bool) := (wordsOfLength Bool m).filter IsMultus

lemma multusWords_def (m : ℕ) : multusWords m = (wordsOfLength Bool m).filter IsMultus := rfl

@[simp, grind =] lemma mem_multusWords {m : ℕ} {ω : List Bool} :
    ω ∈ multusWords m ↔ ω.length = m ∧ ω.IsMultus := by
  rw [multusWords_def, Finset.mem_filter, mem_wordsOfLength]

lemma solusWords_zero : solusWords 0 = {[]} := by
  ext ω
  simp only [mem_solusWords, length_eq_zero_iff, Finset.mem_singleton]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ isSolus_nil⟩⟩

lemma solusWords_one : solusWords 1 = {[false], [true]} := by
  ext ω
  simp only [mem_solusWords, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hlen, _⟩
    obtain ⟨b, rfl⟩ := length_eq_one_iff.mp hlen
    cases b <;> simp
  · rintro (rfl | rfl) <;> simp

/-- Disjoint-union decomposition of `solusWords (m + 2)` by prefix `false` or `true :: false`. -/
theorem solusWords_add_two_eq_disjUnion (m : ℕ) :
    solusWords (m + 2) =
      ((solusWords (m + 1)).map ⟨(false :: ·), cons_injective⟩).disjUnion
        ((solusWords m).map ⟨(true :: false :: ·), cons_injective.comp cons_injective⟩)
        (Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
          rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_map.mp h₂ with ⟨_, _, h⟩
          cases h) := by
  ext ω
  simp only [mem_solusWords, Finset.mem_disjUnion, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨hlen, hsol⟩
    rcases (isSolus_prefix_cases ω).mp hsol with rfl | rfl | ⟨ω', hω', rfl | rfl⟩
    · simp at hlen
    · simp at hlen
    · exact Or.inl ⟨ω', ⟨by simpa using hlen, hω'⟩, rfl⟩
    · exact Or.inr ⟨ω', ⟨by simpa using hlen, hω'⟩, rfl⟩
  · rintro (⟨ω', ⟨hlen, hω'⟩, rfl⟩ | ⟨ω', ⟨hlen, hω'⟩, rfl⟩)
    · exact ⟨by simpa using hlen, (isSolus_cons_false ω').mpr hω'⟩
    · exact ⟨by simpa using hlen, (isSolus_cons_true_cons_false ω').mpr hω'⟩

/-- Solus binary words of length `m` are enumerated by `Nat.fib (m + 2)`. -/
theorem card_solusWords (m : ℕ) : (solusWords m).card = Nat.fib (m + 2) := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rw [solusWords_zero, Finset.card_singleton]; rfl
    | 1 => rw [solusWords_one, Finset.card_pair (by decide)]; rfl
    | k + 2 =>
      rw [solusWords_add_two_eq_disjUnion k, Finset.card_disjUnion, Finset.card_map,
        Finset.card_map, ih (k + 1) (by omega), ih k (by omega)]
      have hidx : k + 1 + 2 = k + 2 + 1 := by omega
      rw [hidx, Nat.add_comm, ← Nat.fib_add_two]

lemma solusWords_nonempty (m : ℕ) : (solusWords m).Nonempty :=
  ⟨replicate m false, mem_solusWords.mpr ⟨length_replicate, isSolus_replicate_false m⟩⟩

lemma card_solusWords_pos (m : ℕ) : 0 < (solusWords m).card := (solusWords_nonempty m).card_pos

lemma multusWords_zero : multusWords 0 = {[]} := by
  ext ω
  simp only [mem_multusWords, length_eq_zero_iff, Finset.mem_singleton]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ isMultus_nil⟩⟩

lemma multusWords_one : multusWords 1 = {[false]} := by
  ext ω
  simp only [mem_multusWords, Finset.mem_singleton]
  constructor
  · rintro ⟨hlen, hmul⟩
    obtain ⟨b, rfl⟩ := length_eq_one_iff.mp hlen
    cases b with
    | false => rfl
    | true => exact absurd hmul not_isMultus_singleton_true
  · rintro rfl; exact ⟨rfl, isMultus_singleton_false⟩

lemma multusWords_two : multusWords 2 = {[false, false], [true, true]} := by
  ext ω
  simp only [mem_multusWords, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hlen, hmul⟩
    match ω with
    | [b₁, b₂] =>
      cases b₁ <;> cases b₂
      · exact Or.inl rfl
      · exact absurd ((isMultus_cons_false [true]).mp hmul) not_isMultus_singleton_true
      · exact absurd hmul (not_isMultus_cons_true_cons_false [])
      · exact Or.inr rfl
    | [] | [_] | _ :: _ :: _ :: _ => simp at hlen
  · rintro (rfl | rfl)
    · exact ⟨rfl, (isMultus_cons_false [false]).mpr isMultus_singleton_false⟩
    · exact ⟨rfl, isMultus_pair_true⟩

lemma multusWords_three :
    multusWords 3 = {[false, false, false], [false, true, true],
      [true, true, false], [true, true, true]} := by
  ext ω
  simp only [mem_multusWords, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hlen, hmul⟩
    match ω with
    | [b₁, b₂, b₃] =>
      cases b₁ <;> cases b₂ <;> cases b₃
      · exact Or.inl rfl
      · exact absurd ((isMultus_cons_false [true]).mp ((isMultus_cons_false [false, true]).mp hmul))
          not_isMultus_singleton_true
      · exact absurd ((isMultus_cons_false [true, false]).mp hmul)
          (not_isMultus_cons_true_cons_false [])
      · exact Or.inr (Or.inl rfl)
      · exact absurd hmul (not_isMultus_cons_true_cons_false [false])
      · exact absurd hmul (not_isMultus_cons_true_cons_false [true])
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hlen
  · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨rfl, by decide⟩

lemma card_multusWords_zero : (multusWords 0).card = 1 := by
  rw [multusWords_zero, Finset.card_singleton]

lemma card_multusWords_one : (multusWords 1).card = 1 := by
  rw [multusWords_one, Finset.card_singleton]

lemma card_multusWords_two : (multusWords 2).card = 2 := by
  rw [multusWords_two, Finset.card_pair (by decide)]

lemma card_multusWords_three : (multusWords 3).card = 4 := by
  rw [multusWords_three]; decide

/-- Disjoint-union decomposition of `multusWords (m + 4)` by prefixes `false`, `true :: true`,
and `true :: true :: true :: false`. -/
theorem multusWords_add_four_eq_disjUnion (m : ℕ) :
    multusWords (m + 4) =
      (((multusWords (m + 3)).map ⟨(false :: ·), cons_injective⟩).disjUnion
        ((multusWords (m + 2)).map ⟨(true :: true :: ·), cons_injective.comp cons_injective⟩)
        (Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
          rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_map.mp h₂ with ⟨_, _, h⟩
          cases h)).disjUnion
        ((multusWords m).map
          ⟨(true :: true :: true :: false :: ·),
            cons_injective.comp (cons_injective.comp (cons_injective.comp cons_injective))⟩)
        (Finset.disjoint_left.mpr fun _ h₁₂ h₃ ↦ by
          rcases Finset.mem_map.mp h₃ with ⟨ω₃, _, rfl⟩
          rcases Finset.mem_disjUnion.mp h₁₂ with h₁ | h₂
          · rcases Finset.mem_map.mp h₁ with ⟨_, _, h⟩; cases h
          · rcases Finset.mem_map.mp h₂ with ⟨ω₂, hω₂, h⟩
            have hω₂_eq : ω₂ = true :: false :: ω₃ := (cons.inj (cons.inj h).2).2
            exact not_isMultus_cons_true_cons_false ω₃
              (hω₂_eq ▸ (mem_multusWords.mp hω₂).2)) := by
  ext ω
  simp only [mem_multusWords, Finset.mem_disjUnion, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨hlen, hmul⟩
    rcases (isMultus_prefix_cases ω).mp hmul with rfl | rfl | ⟨ω', hω', rfl | rfl | rfl⟩
    · simp at hlen
    · simp at hlen
    · exact Or.inl (Or.inl ⟨ω', ⟨by simpa using hlen, hω'⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨ω', ⟨by simpa using hlen, hω'⟩, rfl⟩)
    · exact Or.inr ⟨ω', ⟨by simpa using hlen, hω'⟩, rfl⟩
  · rintro ((⟨ω', ⟨hlen, hω'⟩, rfl⟩ | ⟨ω', ⟨hlen, hω'⟩, rfl⟩) | ⟨ω', ⟨hlen, hω'⟩, rfl⟩)
    · exact ⟨by simpa using hlen, (isMultus_cons_false ω').mpr hω'⟩
    · exact ⟨by simpa using hlen, isMultus_cons_true_true_of_isMultus hω'⟩
    · exact ⟨by simpa using hlen, (isMultus_cons_true_true_true_false ω').mpr hω'⟩

/-- Fourth-order cardinality recurrence for multus binary words. -/
theorem card_multusWords_add_four (m : ℕ) :
    (multusWords (m + 4)).card =
      (multusWords (m + 3)).card + (multusWords (m + 2)).card + (multusWords m).card := by
  rw [multusWords_add_four_eq_disjUnion m, Finset.card_disjUnion, Finset.card_disjUnion,
    Finset.card_map, Finset.card_map, Finset.card_map]

lemma multusWords_nonempty (m : ℕ) : (multusWords m).Nonempty :=
  ⟨replicate m false, mem_multusWords.mpr ⟨length_replicate, isMultus_replicate_false m⟩⟩

lemma card_multusWords_pos (m : ℕ) : 0 < (multusWords m).card := (multusWords_nonempty m).card_pos

end WordSetsAndEnumeration

section CantorVal

/-- Positional Cantor value of a binary word `ω : List Bool` at contraction parameter `ϑ : ℝ`,
given recursively by `[] ↦ 0` and `b :: ω ↦ (if b then 1 - ϑ else 0) + ϑ * cantorVal ϑ ω`. -/
def cantorVal (ϑ : ℝ) : List Bool → ℝ
  | [] => 0
  | b :: ω => (if b then 1 - ϑ else 0) + ϑ * cantorVal ϑ ω

lemma cantorVal_def (ϑ : ℝ) (ω : List Bool) :
    cantorVal ϑ ω = match ω with
      | [] => 0
      | b :: ω' => (if b then 1 - ϑ else 0) + ϑ * cantorVal ϑ ω' := by cases ω <;> rfl

@[simp, grind =] lemma cantorVal_nil (ϑ : ℝ) : cantorVal ϑ [] = 0 := rfl

@[simp, grind =] lemma cantorVal_cons_false (ϑ : ℝ) (ω : List Bool) :
    cantorVal ϑ (false :: ω) = ϑ * cantorVal ϑ ω := by simp [cantorVal]

@[simp, grind =] lemma cantorVal_cons_true (ϑ : ℝ) (ω : List Bool) :
    cantorVal ϑ (true :: ω) = (1 - ϑ) + ϑ * cantorVal ϑ ω := by simp [cantorVal]

lemma cantorVal_singleton_false (ϑ : ℝ) : cantorVal ϑ [false] = 0 := by simp

lemma cantorVal_singleton_true (ϑ : ℝ) : cantorVal ϑ [true] = 1 - ϑ := by simp

lemma cantorVal_cons_true_false (ϑ : ℝ) (ω : List Bool) :
    cantorVal ϑ (true :: false :: ω) = (1 - ϑ) + ϑ ^ 2 * cantorVal ϑ ω := by
  simp only [cantorVal_cons_true, cantorVal_cons_false]; ring

lemma cantorVal_cons_true_true (ϑ : ℝ) (ω : List Bool) :
    cantorVal ϑ (true :: true :: ω) = (1 - ϑ ^ 2) + ϑ ^ 2 * cantorVal ϑ ω := by
  simp only [cantorVal_cons_true]; ring

lemma cantorVal_cons_true_true_true (ϑ : ℝ) (ω : List Bool) :
    cantorVal ϑ (true :: true :: true :: ω) = (1 - ϑ ^ 3) + ϑ ^ 3 * cantorVal ϑ ω := by
  simp only [cantorVal_cons_true]; ring

lemma cantorVal_cons_true_true_true_false (ϑ : ℝ) (ω : List Bool) :
    cantorVal ϑ (true :: true :: true :: false :: ω) = (1 - ϑ ^ 3) + ϑ ^ 4 * cantorVal ϑ ω := by
  simp only [cantorVal_cons_true, cantorVal_cons_false]; ring

/-- Finite-sum representation of `List.cantorVal`. -/
theorem cantorVal_eq_sum (ϑ : ℝ) (ω : List Bool) :
    cantorVal ϑ ω = (1 - ϑ) * ∑ i : Fin ω.length, (if ω[i] then ϑ ^ (i : ℕ) else 0) := by
  induction ω with
  | nil => simp
  | cons b ω ih =>
    change cantorVal ϑ (b :: ω) =
      (1 - ϑ) * ∑ i : Fin (ω.length + 1), (if (b :: ω)[i.val] then ϑ ^ (i : ℕ) else 0)
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, getElem_cons_zero, pow_zero, Fin.val_succ, getElem_cons_succ,
      pow_succ']
    have htail : (∑ x : Fin ω.length, if ω[x.val] then ϑ * ϑ ^ (x : ℕ) else 0) =
        ϑ * ∑ x : Fin ω.length, if ω[x] then ϑ ^ (x : ℕ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change (if ω[x] then ϑ * ϑ ^ (x : ℕ) else 0) = ϑ * if ω[x] then ϑ ^ (x : ℕ) else 0
      split_ifs <;> ring
    rw [htail]
    cases b with
    | false =>
      simp only [cantorVal_cons_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [ih]; ring
    | true =>
      simp only [cantorVal_cons_true, ↓reduceIte]
      rw [ih]; ring

/-- Bitwise complement symmetry of `List.cantorVal`. -/
theorem cantorVal_bitCompl (ϑ : ℝ) (ω : List Bool) :
    cantorVal ϑ (bitCompl ω) = (1 - ϑ ^ ω.length) - cantorVal ϑ ω := by
  induction ω with
  | nil => simp
  | cons b ω ih =>
    cases b with
    | false =>
      simp only [bitCompl_cons, Bool.not_false, cantorVal_cons_true, cantorVal_cons_false,
        length_cons, ih]
      ring
    | true =>
      simp only [bitCompl_cons, Bool.not_true, cantorVal_cons_false, cantorVal_cons_true,
        length_cons, ih]
      ring

/-- For `0 ≤ ϑ ≤ 1`, every positional Cantor value is nonnegative. -/
lemma cantorVal_nonneg {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1) (ω : List Bool) :
    0 ≤ cantorVal ϑ ω := by
  induction ω with
  | nil => simp
  | cons b ω ih =>
    cases b with
    | false => rw [cantorVal_cons_false]; exact mul_nonneg hϑ0 ih
    | true => rw [cantorVal_cons_true]; linarith [mul_nonneg hϑ0 ih]

/-- For `0 ≤ ϑ ≤ 1`, `cantorVal ϑ ω ≤ 1 - ϑ ^ ω.length`. -/
lemma cantorVal_le_one_sub_pow {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1) (ω : List Bool) :
    cantorVal ϑ ω ≤ 1 - ϑ ^ ω.length := by
  have hcomp := cantorVal_nonneg hϑ0 hϑ1 (bitCompl ω)
  rw [cantorVal_bitCompl] at hcomp
  linarith

/-- For `0 ≤ ϑ ≤ 1`, every positional Cantor value is at most `1`. -/
lemma cantorVal_le_one {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1) (ω : List Bool) :
    cantorVal ϑ ω ≤ 1 := by
  have hpow : 0 ≤ ϑ ^ ω.length := pow_nonneg hϑ0 _
  linarith [cantorVal_le_one_sub_pow hϑ0 hϑ1 ω]

/-- Upper bound on positional Cantor values of solus binary words for `0 ≤ ϑ ≤ 1`. -/
theorem cantorVal_le_of_isSolus {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1) {ω : List Bool}
    (hsol : ω.IsSolus) : cantorVal ϑ ω ≤ 1 / (1 + ϑ) := by
  have hpos : 0 < 1 + ϑ := by linarith
  suffices ∀ n (u : List Bool), u.length ≤ n → u.IsSolus → cantorVal ϑ u ≤ 1 / (1 + ϑ) from
    this ω.length ω le_rfl hsol
  intro n
  induction n with
  | zero =>
    intro u hlen _
    obtain rfl : u = [] := length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    rw [cantorVal_nil]; positivity
  | succ n ih =>
    intro u hlen hu
    rcases (isSolus_prefix_cases u).mp hu with rfl | rfl | ⟨u', hu', rfl | rfl⟩
    · rw [cantorVal_nil]; positivity
    · rw [cantorVal_singleton_true, le_div_iff₀ hpos]; nlinarith
    · rw [cantorVal_cons_false]
      have hsub := ih u' (by simp only [length_cons] at hlen; omega) hu'
      have h1 : ϑ * cantorVal ϑ u' ≤ ϑ * (1 / (1 + ϑ)) := mul_le_mul_of_nonneg_left hsub hϑ0
      have h2 : ϑ * (1 / (1 + ϑ)) ≤ 1 * (1 / (1 + ϑ)) :=
        mul_le_mul_of_nonneg_right hϑ1 (by positivity)
      linarith
    · rw [cantorVal_cons_true_false]
      have hsub := ih u' (by simp only [length_cons] at hlen; omega) hu'
      have hmul : ϑ ^ 2 * cantorVal ϑ u' ≤ ϑ ^ 2 * (1 / (1 + ϑ)) :=
        mul_le_mul_of_nonneg_left hsub (sq_nonneg ϑ)
      have hid : (1 - ϑ) + ϑ ^ 2 * (1 / (1 + ϑ)) = 1 / (1 + ϑ) := by
        apply mul_left_cancel₀ hpos.ne'
        rw [mul_add, mul_left_comm, mul_one_div_cancel hpos.ne']
        ring
      linarith

/-- Strict interval separation at the first letter for `0 ≤ ϑ ≤ 1 / 2`: every word beginning with
`false` has strictly smaller Cantor value than every word beginning with `true`. -/
theorem cantorVal_cons_false_lt_cons_true {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1 / 2)
    (ω₁ ω₂ : List Bool) :
    cantorVal ϑ (false :: ω₁) < cantorVal ϑ (true :: ω₂) := by
  have hϑ_le1 : ϑ ≤ 1 := by linarith
  rw [cantorVal_cons_false, cantorVal_cons_true]
  have hnonneg₂ := cantorVal_nonneg hϑ0 hϑ_le1 ω₂
  have hle₁ := cantorVal_le_one_sub_pow hϑ0 hϑ_le1 ω₁
  rcases hϑ0.eq_or_lt with rfl | hϑ_pos
  · simp
  · have hpow_pos : 0 < ϑ ^ ω₁.length := pow_pos hϑ_pos _
    have hlt₁ : cantorVal ϑ ω₁ < 1 := by linarith
    have hmul : ϑ * cantorVal ϑ ω₁ < ϑ := by nlinarith
    have hmul₂ : 0 ≤ ϑ * cantorVal ϑ ω₂ := mul_nonneg hϑ_pos.le hnonneg₂
    linarith

/-- Non-strict interval separation at the first letter for `0 ≤ ϑ ≤ 1 / 2`. -/
lemma cantorVal_cons_false_le_cons_true {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1 / 2)
    (ω₁ ω₂ : List Bool) :
    cantorVal ϑ (false :: ω₁) ≤ cantorVal ϑ (true :: ω₂) :=
  (cantorVal_cons_false_lt_cons_true hϑ0 hϑ1 ω₁ ω₂).le

end CantorVal

section Witnesses

/-- Non-vacuity witness: `[true, false, true]` has maximum `true`-run length at most `1`. -/
lemma hasMaxRun_true_one_witness : HasMaxRun true 1 [true, false, true] := by decide

/-- Non-tautology witness: `[true, true]` fails `HasMaxRun true 1`. -/
lemma not_hasMaxRun_true_one_witness : ¬ HasMaxRun true 1 [true, true] := by decide

/-- Non-vacuity witness: `[true, false, true]` is a solus binary word. -/
lemma isSolus_witness : IsSolus [true, false, true] := by decide

/-- Non-tautology witness: `[true, true, false]` is not a solus binary word. -/
lemma not_isSolus_witness : ¬ IsSolus [true, true, false] := by decide

/-- Non-vacuity witness: `[false, true, true, false]` is a multus binary word. -/
lemma isMultus_witness : IsMultus [false, true, true, false] := by decide

/-- Non-tautology witness: `[false, true, false]` is not a multus binary word. -/
lemma not_isMultus_witness : ¬ IsMultus [false, true, false] := by decide

end Witnesses

end List
