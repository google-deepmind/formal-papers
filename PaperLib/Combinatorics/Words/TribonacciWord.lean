module

public import PaperLib.Combinatorics.Words.Morphic
public import PaperLib.Data.Nat.Tribonacci
public import Mathlib.Computability.DFA
public import Mathlib.Order.Lattice.Nat
public import TauCeti.Computability.DFAO

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The Infinite Tribonacci Word, Prefix Counts, Automata, and Lambek–Moser Partitions

This module develops the 3-symbol Tribonacci morphism `0 ↦ 01`, `1 ↦ 02`, `2 ↦ 0`, the finite
iterated Tribonacci words `List.tribWordIter`, the infinite Tribonacci word `List.tribWord`,
prefix letter counts (`List.tribZeroCount`, `List.tribOneCount`, `List.tribTwoCount`), 1-indexed
occurrence-position sequences (`List.tribZeroPos`, `List.tribOnePos`, `List.tribTwoPos`),
recognizing automata (`List.tribWordDFAO`, `Nat.tribShiftDFA`), and the general elementary
Lambek–Moser complementary partition theorem (`Nat.lambekMoserDual`, `Nat.lambekMoser_partition`)
with direct instantiations to the Tribonacci letter counts.

## Main declarations

* `List.tribMorphism`, `List.tribWordIter`, `List.tribWord`: the Tribonacci morphism on `Fin 3`,
  iterated Tribonacci words satisfying `tribWordIter (k + 3) = tribWordIter (k + 2) ++
  tribWordIter (k + 1) ++ tribWordIter k` and `(tribWordIter k).length = Nat.trib (k + 2)`,
  the infinite Tribonacci word `tribWord n = ⟨n.tribRep.trailingOnes, _⟩`, its identification
  with the prolongable fixed point of `tribMorphism`, and its `Nat.tribShift` level sets.
* `List.tribZeroCount`, `List.tribOneCount`, `List.tribTwoCount`: prefix letter counts `D, E, F`,
  exact linear formulas via `List.tribState`, `No111` concatenation homomorphisms, `Nat.tribShift`
  recurrences, and surjectivity.
* `List.tribLetterPos`, `List.tribZeroPos`, `List.tribOnePos`, `List.tribTwoPos`: 1-indexed
  occurrence positions `a, b, c`, exact `Nat.tribShift` formulas, and strict monotonicity.
* `List.tribWordDFAO`, `Nat.tribShiftDFA`: a 4-state `TauCeti.DFAO` evaluating `tribWord` on
  `No111` binary representations and a 3-state `DFA` recognizing `z.tribVal = Nat.tribShift
  w.tribVal`.
* `Nat.lambekMoserDual`, `Nat.lambekMoser_disjoint`, `Nat.lambekMoser_partition`,
  `Nat.lambekMoserDual_tribZeroCount`, `Nat.lambekMoserDual_tribOneCount`: the general
  elementary Lambek–Moser dual theorem and its Tribonacci complementary partitions.

## References

* Jeffrey Shallit, *Some Tribonacci Conjectures*, arXiv:2210.03996 (2022) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace List

/-! ### 1. The Tribonacci Morphism and Infinite Tribonacci Word -/

section MorphismAndWord

/-- The Tribonacci word morphism on `Fin 3`, sending `0 ↦ [0, 1]`, `1 ↦ [0, 2]`, and `2 ↦ [0]`. -/
def tribMorphism : WordMorphism (Fin 3) :=
  ⟨fun a ↦ match a.val with | 0 => [0, 1] | 1 => [0, 2] | _ => [0]⟩

/-- Definitional expansion of `List.tribMorphism`. -/
theorem tribMorphism_def :
    tribMorphism = ⟨fun a ↦ match a.val with | 0 => [0, 1] | 1 => [0, 2] | _ => [0]⟩ := rfl

/-- Image of `0` under `List.tribMorphism`. -/
@[simp, grind =] theorem tribMorphism_mapLetter_zero : tribMorphism.mapLetter 0 = [0, 1] := rfl

/-- Image of `1` under `List.tribMorphism`. -/
@[simp, grind =] theorem tribMorphism_mapLetter_one : tribMorphism.mapLetter 1 = [0, 2] := rfl

/-- Image of `2` under `List.tribMorphism`. -/
@[simp, grind =] theorem tribMorphism_mapLetter_two : tribMorphism.mapLetter 2 = [0] := rfl

/-- The number of `0`s in `tribMorphism.expand w` equals `w.length`. -/
theorem count_zero_expand_tribMorphism (w : List (Fin 3)) :
    (tribMorphism.expand w).count 0 = w.length := by
  induction w with
  | nil => simp
  | cons a u ih =>
    rw [WordMorphism.expand_cons, List.count_append, ih, List.length_cons]
    fin_cases a <;> simp <;> omega

/-- The number of `1`s in `tribMorphism.expand w` equals the number of `0`s in `w`. -/
theorem count_one_expand_tribMorphism (w : List (Fin 3)) :
    (tribMorphism.expand w).count 1 = w.count 0 := by
  induction w with
  | nil => simp
  | cons a u ih =>
    rw [WordMorphism.expand_cons, List.count_append, ih, List.count_cons]
    fin_cases a <;> simp; omega

/-- The number of `2`s in `tribMorphism.expand w` equals the number of `1`s in `w`. -/
theorem count_two_expand_tribMorphism (w : List (Fin 3)) :
    (tribMorphism.expand w).count 2 = w.count 1 := by
  induction w with
  | nil => simp
  | cons a u ih =>
    rw [WordMorphism.expand_cons, List.count_append, ih, List.count_cons]
    fin_cases a <;> simp; omega

/-- The length of `tribMorphism.expand w` equals `w.length + w.count 0 + w.count 1`. -/
theorem length_expand_tribMorphism (w : List (Fin 3)) :
    (tribMorphism.expand w).length = w.length + w.count 0 + w.count 1 := by
  induction w with
  | nil => simp
  | cons a u ih =>
    rw [WordMorphism.expand_cons, List.length_append, ih, List.length_cons,
      List.count_cons, List.count_cons]
    fin_cases a <;> simp <;> omega

/-- The `k`-th finite Tribonacci word, obtained by iterating `List.tribMorphism` from `[0]`. -/
def tribWordIter : ℕ → List (Fin 3)
  | 0 => [0]
  | k + 1 => tribMorphism.expand (tribWordIter k)

/-- Definitional equations of `List.tribWordIter`. -/
theorem tribWordIter_def (k : ℕ) :
    tribWordIter k = match k with | 0 => [0] | j + 1 => tribMorphism.expand (tribWordIter j) := by
  cases k <;> rfl

/-- Base finite Tribonacci word `tribWordIter 0 = [0]`. -/
@[simp, grind =] theorem tribWordIter_zero : tribWordIter 0 = [0] := rfl

/-- Inductive step of `List.tribWordIter`. -/
@[simp, grind =] theorem tribWordIter_succ (k : ℕ) :
    tribWordIter (k + 1) = tribMorphism.expand (tribWordIter k) := rfl

/-- Explicit word `tribWordIter 1 = [0, 1]`. -/
theorem tribWordIter_one : tribWordIter 1 = [0, 1] := by
  rw [tribWordIter_succ, tribWordIter_zero, WordMorphism.expand_singleton,
    tribMorphism_mapLetter_zero]

/-- Explicit word `tribWordIter 2 = [0, 1, 0, 2]`. -/
theorem tribWordIter_two : tribWordIter 2 = [0, 1, 0, 2] := by
  rw [tribWordIter_succ, tribWordIter_one, WordMorphism.expand_cons, WordMorphism.expand_singleton,
    tribMorphism_mapLetter_zero, tribMorphism_mapLetter_one]
  rfl

/-- Third-order concatenation recurrence `tribWordIter (k + 3) = tribWordIter (k + 2) ++
tribWordIter (k + 1) ++ tribWordIter k`. -/
theorem tribWordIter_add_three (k : ℕ) :
    tribWordIter (k + 3) = tribWordIter (k + 2) ++ tribWordIter (k + 1) ++ tribWordIter k := by
  induction k with
  | zero =>
    rw [tribWordIter_succ, tribWordIter_two, tribWordIter_one, tribWordIter_zero]
    simp [WordMorphism.expand_cons]
  | succ k ih =>
    calc tribWordIter (k + 4) = tribMorphism.expand (tribWordIter (k + 3)) := rfl
      _ = tribMorphism.expand (tribWordIter (k + 2) ++ tribWordIter (k + 1) ++ tribWordIter k) :=
        by rw [ih]
      _ = tribWordIter (k + 3) ++ tribWordIter (k + 2) ++ tribWordIter (k + 1) := by
        rw [WordMorphism.expand_append, WordMorphism.expand_append, ← tribWordIter_succ,
          ← tribWordIter_succ, ← tribWordIter_succ]

/-- The `k`-th finite Tribonacci word has length `Nat.trib (k + 2)`. -/
theorem length_tribWordIter (k : ℕ) : (tribWordIter k).length = Nat.trib (k + 2) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => decide
    | 1 => rw [tribWordIter_one]; decide
    | 2 => rw [tribWordIter_two]; decide
    | j + 3 =>
      have h2 := ih (j + 2) (by omega)
      have h1 := ih (j + 1) (by omega)
      have h0 := ih j (by omega)
      rw [tribWordIter_add_three, List.length_append, List.length_append, h2, h1, h0,
        show j + 3 + 2 = (j + 2) + 3 from rfl, Nat.trib_add_three (j + 2)]

/-- The `k`-th finite Tribonacci word contains `Nat.trib (k + 1)` occurrences of `0`. -/
theorem count_zero_tribWordIter (k : ℕ) : (tribWordIter k).count 0 = Nat.trib (k + 1) := by
  cases k with
  | zero => decide
  | succ j => rw [tribWordIter_succ, count_zero_expand_tribMorphism, length_tribWordIter]

/-- The `k`-th finite Tribonacci word contains `Nat.trib k` occurrences of `1`. -/
theorem count_one_tribWordIter (k : ℕ) : (tribWordIter k).count 1 = Nat.trib k := by
  cases k with
  | zero => decide
  | succ j => rw [tribWordIter_succ, count_one_expand_tribMorphism, count_zero_tribWordIter]

/-- The `(k + 1)`-th finite Tribonacci word contains `Nat.trib k` occurrences of `2`. -/
theorem count_two_tribWordIter_succ (k : ℕ) : (tribWordIter (k + 1)).count 2 = Nat.trib k := by
  rw [tribWordIter_succ, count_two_expand_tribMorphism, count_one_tribWordIter]

/-- The `k`-th finite Tribonacci word contains `Nat.trib (k - 1)` occurrences of `2`. -/
theorem count_two_tribWordIter (k : ℕ) : (tribWordIter k).count 2 = Nat.trib (k - 1) := by
  cases k with
  | zero => decide
  | succ j => simpa using count_two_tribWordIter_succ j

/-- Successive finite Tribonacci words form prefixes. -/
theorem tribWordIter_prefix_succ (k : ℕ) : tribWordIter k <+: tribWordIter (k + 1) := by
  induction k with
  | zero => rw [tribWordIter_zero, tribWordIter_one]; exact ⟨[1], rfl⟩
  | succ k ih =>
    rw [tribWordIter_succ, tribWordIter_succ]; exact tribMorphism.expand_prefix_of_prefix ih

/-- Prefix monotonicity of `List.tribWordIter`. -/
theorem tribWordIter_prefix_of_le {m n : ℕ} (h : m ≤ n) : tribWordIter m <+: tribWordIter n := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (tribWordIter_prefix_succ _)

/-- Iterating `List.tribMorphism` from `0` yields `List.tribWordIter`. -/
@[simp, grind =]
theorem iterWord_tribMorphism (k : ℕ) : tribMorphism.iterWord 0 k = tribWordIter k := by
  induction k with
  | zero => rw [WordMorphism.iterWord_zero, tribWordIter_zero]
  | succ k ih => rw [WordMorphism.iterWord_succ, ih, tribWordIter_succ]

private lemma lt_trib_add_two (n : ℕ) : n < Nat.trib (n + 2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hlt : Nat.trib (n + 2) < Nat.trib (n + 1 + 2) :=
      Nat.trib_add_two_strictMono (Nat.lt_succ_self n)
    omega

/-- `List.tribMorphism` is prolongable on the letter `0`. -/
theorem isProlongable_tribMorphism : tribMorphism.IsProlongable 0 :=
  ⟨⟨[1], rfl⟩, fun n ↦ ⟨n, by
    rw [iterWord_tribMorphism, length_tribWordIter]; exact lt_trib_add_two n⟩⟩

/-- The infinite Tribonacci word `ℕ → Fin 3`, defined directly at index `n` as the trailing
run length of `1`-bits in the canonical Carlitz–Scoville–Hoggatt representation `n.tribRep`. -/
def tribWord (n : ℕ) : Fin 3 :=
  ⟨n.tribRep.trailingOnes, Nat.lt_succ_of_le (Nat.no111_tribRep n).trailingOnes_le_two⟩

/-- Definitional expansion of `List.tribWord`. -/
theorem tribWord_def (n : ℕ) :
    tribWord n =
      ⟨n.tribRep.trailingOnes, Nat.lt_succ_of_le (Nat.no111_tribRep n).trailingOnes_le_two⟩ :=
  rfl

/-- Underlying `ℕ`-value of `tribWord n` equals `n.tribRep.trailingOnes`. -/
theorem tribWord_val_eq_trailingOnes (n : ℕ) : (tribWord n).val = n.tribRep.trailingOnes := rfl

/-- Initial value `tribWord 0 = 0`. -/
@[simp, grind =] theorem tribWord_zero : tribWord 0 = 0 := by decide

/-- Initial value `tribWord 1 = 1`. -/
@[grind =] theorem tribWord_one : tribWord 1 = 1 := by decide

/-- Initial value `tribWord 2 = 0`. -/
@[grind =] theorem tribWord_two : tribWord 2 = 0 := by decide

/-- Initial value `tribWord 3 = 2`. -/
@[grind =] theorem tribWord_three : tribWord 3 = 2 := by decide

/-- Initial value `tribWord 4 = 0`. -/
@[grind =] theorem tribWord_four : tribWord 4 = 0 := by decide

/-- Initial value `tribWord 5 = 1`. -/
@[grind =] theorem tribWord_five : tribWord 5 = 1 := by decide

/-- Initial value `tribWord 6 = 0`. -/
@[grind =] theorem tribWord_six : tribWord 6 = 0 := by decide

private lemma leadingOnes_append_false (r t : List Bool) :
    (r ++ false :: t).leadingOnes = r.leadingOnes := by
  induction r with
  | nil => simp
  | cons b r ih => cases b <;> simp [ih]

private lemma trailingOnes_append_false_append (u v : List Bool) :
    (u ++ false :: v).trailingOnes = v.trailingOnes := by
  rw [List.trailingOnes_def, List.trailingOnes_def, List.reverse_append, List.reverse_cons]
  simp only [List.append_assoc, List.singleton_append]
  exact leadingOnes_append_false v.reverse u.reverse

private lemma tribRep_length_le_of_lt_trib {m d : ℕ} (hm : m < Nat.trib (d + 2)) :
    m.tribRep.length ≤ d := by
  by_cases hm0 : m = 0
  · subst hm0; simp [Nat.tribRep_zero]
  · have hne : m.tribRep ≠ [] := Nat.tribRep_ne_nil_iff.mpr (Nat.pos_of_ne_zero hm0)
    have hlow : Nat.trib (m.tribRep.length + 1) ≤ m := by
      simpa only [Nat.tribVal_tribRep] using
        List.trib_length_add_one_le_tribVal (Nat.isTribRep_tribRep m) hne
    by_contra! hgt
    have hmono : Nat.trib (d + 2) ≤ Nat.trib (m.tribRep.length + 1) := Nat.trib_mono (by omega)
    omega

private lemma tribWord_add_trib_of_lt {m d : ℕ} (hm : m < Nat.trib (d + 2)) :
    tribWord (Nat.trib (d + 3) + m) = tribWord m := by
  have hm_len : m.tribRep.length ≤ d := tribRep_length_le_of_lt_trib hm
  let r := d - m.tribRep.length
  let w : List Bool := true :: (List.replicate (r + 1) false ++ m.tribRep)
  have hw_rep : w.IsTribRep := by
    dsimp only [w]
    rw [List.isTribRep_cons_true_iff, List.replicate_succ, List.cons_append,
      List.no111_cons_true_false, List.no111_replicate_false_append]
    exact Nat.no111_tribRep m
  have hw_val : w.tribVal = Nat.trib (d + 3) + m := by
    dsimp only [w]
    have hlen : (List.replicate (r + 1) false ++ m.tribRep).length = d + 1 := by
      rw [List.length_append, List.length_replicate]; omega
    rw [List.tribVal_true_cons, hlen, List.tribVal_replicate_false_append, Nat.tribVal_tribRep]
  apply Fin.ext
  rw [tribWord_val_eq_trailingOnes, tribWord_val_eq_trailingOnes, ← hw_val,
    Nat.tribRep_tribVal hw_rep]
  have hw' : w = ([true] ++ List.replicate r false) ++ false :: m.tribRep := by
    simp [w, List.replicate_succ']
  rw [hw', trailingOnes_append_false_append]

private lemma tribWord_add_two_trib_of_lt {m d : ℕ} (hm : m < Nat.trib (d + 2)) :
    tribWord (Nat.trib (d + 4) + Nat.trib (d + 3) + m) = tribWord m := by
  have hm_len : m.tribRep.length ≤ d := tribRep_length_le_of_lt_trib hm
  let r := d - m.tribRep.length
  let w : List Bool := true :: true :: (List.replicate (r + 1) false ++ m.tribRep)
  have hw_rep : w.IsTribRep := by
    dsimp only [w]
    rw [List.isTribRep_cons_true_iff, List.replicate_succ, List.cons_append,
      List.no111_cons_true_true_false, List.no111_replicate_false_append]
    exact Nat.no111_tribRep m
  have hw_val : w.tribVal = Nat.trib (d + 4) + Nat.trib (d + 3) + m := by
    dsimp only [w]
    have hlen : (List.replicate (r + 1) false ++ m.tribRep).length = d + 1 := by
      rw [List.length_append, List.length_replicate]; omega
    rw [List.tribVal_true_cons, List.length_cons, List.tribVal_true_cons, hlen,
      List.tribVal_replicate_false_append, Nat.tribVal_tribRep]
    simp only [Nat.add_assoc]
  apply Fin.ext
  rw [tribWord_val_eq_trailingOnes, tribWord_val_eq_trailingOnes, ← hw_val,
    Nat.tribRep_tribVal hw_rep]
  have hw' : w = ([true, true] ++ List.replicate r false) ++ false :: m.tribRep := by
    simp [w, List.replicate_succ']
  rw [hw', trailingOnes_append_false_append]

/-- Every finite Tribonacci word `tribWordIter k` agrees entrywise with `tribWord`. -/
theorem tribWord_eq_getElem_tribWordIter {k n : ℕ} (hn : n < (tribWordIter k).length) :
    tribWord n = (tribWordIter k)[n] := by
  induction k using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    match k with
    | 0 =>
      have h0 : n < 1 := by simpa [length_tribWordIter] using hn
      have hn0 : n = 0 := by omega
      subst hn0; rfl
    | 1 =>
      have h1 : n < 2 := by simpa [length_tribWordIter] using hn
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> rfl
    | 2 =>
      have h2 : n < 4 := by simpa [length_tribWordIter] using hn
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;> rfl
    | j + 3 =>
      have hlen : (tribWordIter (j + 3)).length =
          (tribWordIter (j + 2)).length + (tribWordIter (j + 1)).length +
            (tribWordIter j).length := by
        rw [tribWordIter_add_three, List.length_append, List.length_append]
      by_cases h1 : n < (tribWordIter (j + 2)).length
      · have heq : (tribWordIter (j + 3))[n] = (tribWordIter (j + 2))[n] := by
          simp only [tribWordIter_add_three]
          rw [List.getElem_append_left (by rw [List.length_append]; omega),
            List.getElem_append_left h1]
        rw [heq]; exact ih (j + 2) (by omega) h1
      · by_cases h2 : n < (tribWordIter (j + 2)).length + (tribWordIter (j + 1)).length
        · let m := n - (tribWordIter (j + 2)).length
          have hm : m < (tribWordIter (j + 1)).length := by omega
          have hL2 : (tribWordIter (j + 2)).length = Nat.trib (j + 4) := length_tribWordIter _
          have hm_lt : m < Nat.trib (j + 3) := by rwa [← length_tribWordIter]
          have hw_eq : tribWord n = tribWord m := by
            rw [show n = Nat.trib (j + 4) + m by omega]; exact tribWord_add_trib_of_lt hm_lt
          have heq : (tribWordIter (j + 3))[n] = (tribWordIter (j + 1))[m] := by
            simp only [tribWordIter_add_three]
            rw [List.getElem_append_left (by rw [List.length_append]; omega),
              List.getElem_append_right (by omega)]
          rw [heq, hw_eq]; exact ih (j + 1) (by omega) hm
        · let m := n - ((tribWordIter (j + 2)).length + (tribWordIter (j + 1)).length)
          have hm : m < (tribWordIter j).length := by omega
          have hL2 : (tribWordIter (j + 2)).length = Nat.trib (j + 4) := length_tribWordIter _
          have hL1 : (tribWordIter (j + 1)).length = Nat.trib (j + 3) := length_tribWordIter _
          have hm_lt : m < Nat.trib (j + 2) := by rwa [← length_tribWordIter]
          have hw_eq : tribWord n = tribWord m := by
            rw [show n = Nat.trib (j + 4) + Nat.trib (j + 3) + m by omega]
            exact tribWord_add_two_trib_of_lt hm_lt
          have heq : (tribWordIter (j + 3))[n] = (tribWordIter j)[m] := by
            simp only [tribWordIter_add_three]
            rw [List.getElem_append_right (by rw [List.length_append]; omega)]
            congr 1; simp [m, List.length_append]
          rw [heq, hw_eq]; exact ih j (by omega) hm

/-- Prefix of `List.tribWord` of length `Nat.trib (k + 2)` equals `List.tribWordIter k`. -/
theorem ofFn_tribWord_eq_iter (k : ℕ) :
    List.ofFn (fun i : Fin (Nat.trib (k + 2)) ↦ tribWord i) = tribWordIter k := by
  refine List.ext_getElem (by rw [List.length_ofFn, length_tribWordIter]) fun i _ hi₂ ↦ ?_
  rw [List.getElem_ofFn, tribWord_eq_getElem_tribWordIter hi₂]

/-- The prolongable fixed point of `List.tribMorphism` at `0` equals `List.tribWord`. -/
theorem fixedPoint_tribMorphism :
    tribMorphism.fixedPoint isProlongable_tribMorphism = tribWord :=
  ((WordMorphism.eq_fixedPoint_iff isProlongable_tribMorphism).2 fun k ↦ by
    rw [iterWord_tribMorphism, length_tribWordIter, List.infPrefix_eq_ofFn,
      ofFn_tribWord_eq_iter]).symm

/-- `List.tribWord` is pure morphic. -/
theorem isPureMorphic_tribWord : InfiniteWord.IsPureMorphic tribWord :=
  ⟨inferInstance, tribMorphism, 0, isProlongable_tribMorphism, fixedPoint_tribMorphism.symm⟩

/-- `List.tribWord` is morphic. -/
theorem isMorphic_tribWord : InfiniteWord.IsMorphic tribWord :=
  isPureMorphic_tribWord.isMorphic

/-- Every value of `Nat.tribShift` lies in the `0`-locus of `List.tribWord`. -/
theorem tribWord_tribShift (m : ℕ) : tribWord (Nat.tribShift m) = 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · apply Fin.ext
    rw [tribWord_val_eq_trailingOnes, Nat.tribRep_tribShift_of_pos (Nat.pos_of_ne_zero hm),
      List.trailingOnes_append_false]
    rfl

/-- `tribWord n = 0` if and only if `n` is in the range of `Nat.tribShift`. -/
theorem tribWord_eq_zero_iff {n : ℕ} : tribWord n = 0 ↔ n ∈ Set.range Nat.tribShift := by
  rw [Nat.mem_range_tribShift_iff, Fin.ext_iff, tribWord_val_eq_trailingOnes, Fin.val_zero,
    List.trailingOnes_def, List.leadingOnes_eq_zero_iff, List.head?_reverse]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Nat.tribRep_zero]
  · have hne : n.tribRep ≠ [] := Nat.tribRep_ne_nil_iff.mpr (Nat.pos_of_ne_zero hn)
    obtain ⟨b, hb⟩ : ∃ b, n.tribRep.getLast? = some b := by
      rw [List.getLast?_eq_some_getLast hne]; exact ⟨_, rfl⟩
    cases b <;> simp [hb, hn]

/-- `tribWord (Nat.tribShift (Nat.tribShift m) + 1) = 1` for every `m : ℕ`. -/
theorem tribWord_succ_tribShift_sq (m : ℕ) :
    tribWord (Nat.tribShift (Nat.tribShift m) + 1) = 1 := by
  rcases eq_or_ne m 0 with rfl | hm
  · decide
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hs_pos : 0 < Nat.tribShift m := Nat.lt_of_lt_of_le hm_pos (Nat.le_tribShift m)
    have hnot : ¬ ([true, true] <+: false :: m.tribRep.reverse) := by rintro ⟨_, ht⟩; simp at ht
    have hrev : (m.tribRep ++ [false] ++ [false]).reverse =
        false :: false :: m.tribRep.reverse := by simp
    apply Fin.ext
    rw [tribWord_val_eq_trailingOnes, Nat.tribRep_succ, Nat.tribRep_tribShift_of_pos hs_pos,
      Nat.tribRep_tribShift_of_pos hm_pos, hrev, List.tribCarryLSB_false_of_not_prefix hnot,
      List.reverse_cons, List.reverse_cons, List.reverse_reverse, List.trailingOnes_append_true,
      List.trailingOnes_append_false]
    rfl

private lemma isTribRep_tribRep_append_false_true {m : ℕ} (hm : 0 < m) (tail : List Bool)
    (ht : tail.No111) : (m.tribRep ++ false :: tail).IsTribRep := by
  have hno := (List.no111_append_false_append m.tribRep tail).2 ⟨Nat.no111_tribRep m, ht⟩
  have hne : m.tribRep ≠ [] := Nat.tribRep_ne_nil_iff.mpr hm
  rcases h : m.tribRep with _ | ⟨b, u⟩
  · exact absurd h hne
  · have hb : b = true := by simpa [h] using (Nat.isTribRep_tribRep m).head_eq_true hne
    subst hb; rw [List.cons_append, List.isTribRep_cons_true_iff]; simpa [h] using hno

private lemma tribVal_tribRep_append_cube {m : ℕ} (a b c : Bool) :
    (m.tribRep ++ [a, b, c]).tribVal =
      (m.tribRep ++ [false, false, false]).tribVal + [a, b, c].tribVal := by
  have h1 := List.tribVal_append m.tribRep [a, b, c]
  have h2 := List.tribVal_append m.tribRep [false, false, false]
  have hlen : ([a, b, c] : List Bool).length = ([false, false, false] : List Bool).length := rfl
  rw [h1, h2, ← hlen, show ([false, false, false] : List Bool).tribVal = 0 by decide, Nat.add_zero]

private lemma tribShift_cube_eq {m : ℕ} (hm : 0 < m) :
    Nat.tribShift (Nat.tribShift (Nat.tribShift m)) =
      (m.tribRep ++ [false, false, false]).tribVal := by
  have hs1 : 0 < Nat.tribShift m := hm.trans_le (Nat.le_tribShift m)
  rw [Nat.tribShift_def, Nat.tribRep_tribShift_of_pos hs1, Nat.tribRep_tribShift_of_pos hm,
    List.append_assoc, List.append_assoc]
  rfl

private lemma tribWord_add_two_tribShift_cube (m : ℕ) :
    tribWord (Nat.tribShift (Nat.tribShift (Nat.tribShift m)) + 2) = 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · decide
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hrep := isTribRep_tribRep_append_false_true hm_pos [true, false] (by decide)
    have hval : (m.tribRep ++ [false, true, false]).tribVal =
        Nat.tribShift (Nat.tribShift (Nat.tribShift m)) + 2 := by
      rw [tribVal_tribRep_append_cube, tribShift_cube_eq hm_pos]; rfl
    apply Fin.ext
    rw [tribWord_val_eq_trailingOnes, ← hval, Nat.tribRep_tribVal hrep,
      show m.tribRep ++ [false, true, false] = (m.tribRep ++ [false, true]) ++ [false] by simp,
      List.trailingOnes_append_false]
    rfl

/-- `tribWord (Nat.tribShift (Nat.tribShift (Nat.tribShift m)) + 3) = 2` for every `m : ℕ`. -/
theorem tribWord_add_three_tribShift_cube (m : ℕ) :
    tribWord (Nat.tribShift (Nat.tribShift (Nat.tribShift m)) + 3) = 2 := by
  rcases eq_or_ne m 0 with rfl | hm
  · decide
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hrep := isTribRep_tribRep_append_false_true hm_pos [true, true] (by decide)
    have hval : (m.tribRep ++ [false, true, true]).tribVal =
        Nat.tribShift (Nat.tribShift (Nat.tribShift m)) + 3 := by
      rw [tribVal_tribRep_append_cube, tribShift_cube_eq hm_pos]; rfl
    apply Fin.ext
    rw [tribWord_val_eq_trailingOnes, ← hval, Nat.tribRep_tribVal hrep,
      show m.tribRep ++ [false, true, true] = ((m.tribRep ++ [false]) ++ [true]) ++ [true] by
        simp,
      List.trailingOnes_append_true, List.trailingOnes_append_true, List.trailingOnes_append_false]
    rfl

end MorphismAndWord

/-! ### 2. Prefix Letter Counts D, E, F -/

section PrefixCounts

/-- Number `D(n)` of occurrences of `0` among the first `n` letters of `List.tribWord`. -/
def tribZeroCount (n : ℕ) : ℕ := ((Finset.range n).filter (fun i ↦ tribWord i = 0)).card

/-- Number `E(n)` of occurrences of `1` among the first `n` letters of `List.tribWord`. -/
def tribOneCount (n : ℕ) : ℕ := ((Finset.range n).filter (fun i ↦ tribWord i = 1)).card

/-- Number `F(n)` of occurrences of `2` among the first `n` letters of `List.tribWord`. -/
def tribTwoCount (n : ℕ) : ℕ := ((Finset.range n).filter (fun i ↦ tribWord i = 2)).card

/-- Definitional expansion of `List.tribZeroCount`. -/
theorem tribZeroCount_def (n : ℕ) :
    tribZeroCount n = ((Finset.range n).filter (fun i ↦ tribWord i = 0)).card := rfl

/-- Definitional expansion of `List.tribOneCount`. -/
theorem tribOneCount_def (n : ℕ) :
    tribOneCount n = ((Finset.range n).filter (fun i ↦ tribWord i = 1)).card := rfl

/-- Definitional expansion of `List.tribTwoCount`. -/
theorem tribTwoCount_def (n : ℕ) :
    tribTwoCount n = ((Finset.range n).filter (fun i ↦ tribWord i = 2)).card := rfl

/-- Base value `tribZeroCount 0 = 0`. -/
@[simp, grind =] theorem tribZeroCount_zero : tribZeroCount 0 = 0 := rfl

/-- Base value `tribOneCount 0 = 0`. -/
@[simp, grind =] theorem tribOneCount_zero : tribOneCount 0 = 0 := rfl

/-- Base value `tribTwoCount 0 = 0`. -/
@[simp, grind =] theorem tribTwoCount_zero : tribTwoCount 0 = 0 := rfl

private lemma card_filter_tribWord_succ (v : Fin 3) (n : ℕ) :
    ((Finset.range (n + 1)).filter (fun i ↦ tribWord i = v)).card =
      ((Finset.range n).filter (fun i ↦ tribWord i = v)).card +
        if tribWord n = v then 1 else 0 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

/-- Step equation for `List.tribZeroCount`. -/
theorem tribZeroCount_succ (n : ℕ) :
    tribZeroCount (n + 1) = tribZeroCount n + if tribWord n = 0 then 1 else 0 :=
  card_filter_tribWord_succ 0 n

/-- Step equation for `List.tribOneCount`. -/
theorem tribOneCount_succ (n : ℕ) :
    tribOneCount (n + 1) = tribOneCount n + if tribWord n = 1 then 1 else 0 :=
  card_filter_tribWord_succ 1 n

/-- Step equation for `List.tribTwoCount`. -/
theorem tribTwoCount_succ (n : ℕ) :
    tribTwoCount (n + 1) = tribTwoCount n + if tribWord n = 2 then 1 else 0 :=
  card_filter_tribWord_succ 2 n

/-- Monotonicity of `List.tribZeroCount`. -/
theorem tribZeroCount_mono : Monotone tribZeroCount :=
  monotone_nat_of_le_succ fun n ↦ by rw [tribZeroCount_succ]; omega

/-- Monotonicity of `List.tribOneCount`. -/
theorem tribOneCount_mono : Monotone tribOneCount :=
  monotone_nat_of_le_succ fun n ↦ by rw [tribOneCount_succ]; omega

/-- Monotonicity of `List.tribTwoCount`. -/
theorem tribTwoCount_mono : Monotone tribTwoCount :=
  monotone_nat_of_le_succ fun n ↦ by rw [tribTwoCount_succ]; omega

/-- Upper bound `tribZeroCount n ≤ n`. -/
theorem tribZeroCount_le (n : ℕ) : tribZeroCount n ≤ n := by
  rw [tribZeroCount_def]; simpa using Finset.card_filter_le (Finset.range n) _

/-- Upper bound `tribOneCount n ≤ n`. -/
theorem tribOneCount_le (n : ℕ) : tribOneCount n ≤ n := by
  rw [tribOneCount_def]; simpa using Finset.card_filter_le (Finset.range n) _

/-- Upper bound `tribTwoCount n ≤ n`. -/
theorem tribTwoCount_le (n : ℕ) : tribTwoCount n ≤ n := by
  rw [tribTwoCount_def]; simpa using Finset.card_filter_le (Finset.range n) _

private lemma tribWord_cases (n : ℕ) :
    tribWord n = 0 ∨ tribWord n = 1 ∨ tribWord n = 2 := by
  obtain ⟨v, hv⟩ := tribWord n
  interval_cases v <;> simp [Fin.ext_iff]

/-- Partition identity `D(n) + E(n) + F(n) = n`. -/
theorem tribZeroCount_add_tribOneCount_add_tribTwoCount (n : ℕ) :
    tribZeroCount n + tribOneCount n + tribTwoCount n = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [tribZeroCount_succ, tribOneCount_succ, tribTwoCount_succ]
    rcases tribWord_cases n with h | h | h <;> simp [h] <;> omega

private lemma card_filter_tribWord_eq_count_ofFn (n : ℕ) (v : Fin 3) :
    ((Finset.range n).filter (fun i ↦ tribWord i = v)).card =
      (List.ofFn (fun i : Fin n ↦ tribWord i)).count v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [card_filter_tribWord_succ, ih, List.ofFn_succ', List.concat_eq_append, List.count_append,
      List.count_singleton]
    simp

/-- Prefix count `tribZeroCount n` equals `List.count 0` of the length-`n` prefix. -/
theorem count_zero_ofFn_tribWord (n : ℕ) :
    (List.ofFn (fun i : Fin n ↦ tribWord i)).count 0 = tribZeroCount n :=
  (card_filter_tribWord_eq_count_ofFn n 0).symm

/-- Prefix count `tribOneCount n` equals `List.count 1` of the length-`n` prefix. -/
theorem count_one_ofFn_tribWord (n : ℕ) :
    (List.ofFn (fun i : Fin n ↦ tribWord i)).count 1 = tribOneCount n :=
  (card_filter_tribWord_eq_count_ofFn n 1).symm

/-- Prefix count `tribTwoCount n` equals `List.count 2` of the length-`n` prefix. -/
theorem count_two_ofFn_tribWord (n : ℕ) :
    (List.ofFn (fun i : Fin n ↦ tribWord i)).count 2 = tribTwoCount n :=
  (card_filter_tribWord_eq_count_ofFn n 2).symm

private lemma tribCounts_int_eq_tribState (n : ℕ) :
    (tribZeroCount n : ℤ) = (List.tribState n.tribRep).1 + (List.tribState n.tribRep).2.1 ∧
      (tribOneCount n : ℤ) = (List.tribState n.tribRep).1 ∧
      (tribTwoCount n : ℤ) = (List.tribState n.tribRep).2.2 := by
  induction n with
  | zero => simp [Nat.tribRep_zero, List.tribState_nil]
  | succ n ih =>
    rcases ih with ⟨ih0, ih1, ih2⟩
    have hrev : n.tribRep.reverse.No111 := (List.no111_reverse_iff _).mpr (Nat.no111_tribRep n)
    have hs := List.tribState_reverse_tribCarryLSB hrev
    rw [List.reverse_reverse] at hs
    have hlead : n.tribRep.reverse.leadingOnes = (tribWord n).val := by
      rw [tribWord_val_eq_trailingOnes, List.trailingOnes_def]
    rw [Nat.tribRep_succ, tribZeroCount_succ, tribOneCount_succ, tribTwoCount_succ]
    rcases tribWord_cases n with h | h | h
    · rw [h, Fin.val_zero] at hlead
      rw [hlead] at hs; simp only [↓reduceIte] at hs; rw [hs, h]; simp; omega
    · rw [h, Fin.val_one] at hlead
      rw [hlead] at hs
      simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hs
      rw [hs, h]; simp; omega
    · rw [h, Fin.val_two] at hlead
      rw [hlead] at hs
      simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hs
      rw [hs, h]; simp; omega

/-- Linear companion-state formula `(tribZeroCount n : ℤ) = s.1 + s.2.1`. -/
theorem tribZeroCount_int_eq_tribState (n : ℕ) :
    (tribZeroCount n : ℤ) = (List.tribState n.tribRep).1 + (List.tribState n.tribRep).2.1 :=
  (tribCounts_int_eq_tribState n).1

/-- Linear companion-state formula `(tribOneCount n : ℤ) = s.1`. -/
theorem tribOneCount_int_eq_tribState (n : ℕ) :
    (tribOneCount n : ℤ) = (List.tribState n.tribRep).1 :=
  (tribCounts_int_eq_tribState n).2.1

/-- Linear companion-state formula `(tribTwoCount n : ℤ) = s.2.2`. -/
theorem tribTwoCount_int_eq_tribState (n : ℕ) :
    (tribTwoCount n : ℤ) = (List.tribState n.tribRep).2.2 :=
  (tribCounts_int_eq_tribState n).2.2

/-- Leading `false` bits do not change `List.tribState`, so `w.tribVal.tribRep` has the same
companion state as `w` for every `No111` word `w`. -/
theorem tribState_tribRep_tribVal {w : List Bool} (hw : w.No111) :
    List.tribState w.tribVal.tribRep = List.tribState w := by
  induction w with
  | nil => simp [List.tribVal_nil, Nat.tribRep_zero]
  | cons b u ih =>
    cases b with
    | false => rw [List.tribVal_false_cons, List.tribState_false_cons]; exact ih hw.of_cons
    | true => rw [Nat.tribRep_tribVal ((List.isTribRep_cons_true_iff u).2 hw)]

/-- Companion-state formula for `tribZeroCount w.tribVal` on any `No111` word `w`. -/
theorem tribZeroCount_tribVal_of_no111 {w : List Bool} (hw : w.No111) :
    (tribZeroCount w.tribVal : ℤ) = (List.tribState w).1 + (List.tribState w).2.1 := by
  rw [tribZeroCount_int_eq_tribState, tribState_tribRep_tribVal hw]

/-- Companion-state formula for `tribOneCount w.tribVal` on any `No111` word `w`. -/
theorem tribOneCount_tribVal_of_no111 {w : List Bool} (hw : w.No111) :
    (tribOneCount w.tribVal : ℤ) = (List.tribState w).1 := by
  rw [tribOneCount_int_eq_tribState, tribState_tribRep_tribVal hw]

/-- Companion-state formula for `tribTwoCount w.tribVal` on any `No111` word `w`. -/
theorem tribTwoCount_tribVal_of_no111 {w : List Bool} (hw : w.No111) :
    (tribTwoCount w.tribVal : ℤ) = (List.tribState w).2.2 := by
  rw [tribTwoCount_int_eq_tribState, tribState_tribRep_tribVal hw]

private lemma no111_parts_of_append {u v : List Bool} (huv : (u ++ v).No111) :
    v.No111 ∧ (u ++ List.replicate v.length false).No111 :=
  ⟨huv.of_suffix (List.suffix_append u v),
    (List.no111_append_replicate_false u v.length).2 (huv.of_prefix (List.prefix_append u v))⟩

/-- Concatenation homomorphism for `tribZeroCount` on `No111` block concatenations. -/
theorem tribZeroCount_tribVal_append {u v : List Bool} (huv : (u ++ v).No111) :
    tribZeroCount (u ++ v).tribVal =
      tribZeroCount (u ++ List.replicate v.length false).tribVal + tribZeroCount v.tribVal := by
  obtain ⟨hv, hup⟩ := no111_parts_of_append huv
  have hz : (tribZeroCount (u ++ v).tribVal : ℤ) =
      (tribZeroCount (u ++ List.replicate v.length false).tribVal : ℤ) +
        (tribZeroCount v.tribVal : ℤ) := by
    rw [tribZeroCount_tribVal_of_no111 huv, tribZeroCount_tribVal_of_no111 hup,
      tribZeroCount_tribVal_of_no111 hv, List.tribState_append]
    dsimp only [Prod.fst_add, Prod.snd_add]; omega
  exact_mod_cast hz

/-- Concatenation homomorphism for `tribOneCount` on `No111` block concatenations. -/
theorem tribOneCount_tribVal_append {u v : List Bool} (huv : (u ++ v).No111) :
    tribOneCount (u ++ v).tribVal =
      tribOneCount (u ++ List.replicate v.length false).tribVal + tribOneCount v.tribVal := by
  obtain ⟨hv, hup⟩ := no111_parts_of_append huv
  have hz : (tribOneCount (u ++ v).tribVal : ℤ) =
      (tribOneCount (u ++ List.replicate v.length false).tribVal : ℤ) +
        (tribOneCount v.tribVal : ℤ) := by
    rw [tribOneCount_tribVal_of_no111 huv, tribOneCount_tribVal_of_no111 hup,
      tribOneCount_tribVal_of_no111 hv, List.tribState_append]
    rfl
  exact_mod_cast hz

/-- Concatenation homomorphism for `tribTwoCount` on `No111` block concatenations. -/
theorem tribTwoCount_tribVal_append {u v : List Bool} (huv : (u ++ v).No111) :
    tribTwoCount (u ++ v).tribVal =
      tribTwoCount (u ++ List.replicate v.length false).tribVal + tribTwoCount v.tribVal := by
  obtain ⟨hv, hup⟩ := no111_parts_of_append huv
  have hz : (tribTwoCount (u ++ v).tribVal : ℤ) =
      (tribTwoCount (u ++ List.replicate v.length false).tribVal : ℤ) +
        (tribTwoCount v.tribVal : ℤ) := by
    rw [tribTwoCount_tribVal_of_no111 huv, tribTwoCount_tribVal_of_no111 hup,
      tribTwoCount_tribVal_of_no111 hv, List.tribState_append]
    rfl
  exact_mod_cast hz

private lemma tribVal_tribRep_int (m : ℕ) :
    (m : ℤ) = 2 * (List.tribState m.tribRep).1 + (List.tribState m.tribRep).2.1 +
      (List.tribState m.tribRep).2.2 := by
  have h := List.tribVal_eq_tribState m.tribRep
  rw [Nat.tribVal_tribRep] at h; exact h

/-- Shifting invariance for `D`: `tribZeroCount (Nat.tribShift m) = m`. -/
theorem tribZeroCount_tribShift (m : ℕ) : tribZeroCount (Nat.tribShift m) = m := by
  have hno := (List.no111_append_false m.tribRep).2 (Nat.no111_tribRep m)
  have hz : (tribZeroCount (Nat.tribShift m) : ℤ) = (m : ℤ) := by
    rw [Nat.tribShift_def, tribZeroCount_tribVal_of_no111 hno, List.tribState_append_singleton,
      List.tribStep_def, tribVal_tribRep_int m]
    dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    ring
  exact_mod_cast hz

/-- Shifting relation between `E` and `D`: `tribOneCount (Nat.tribShift m) = tribZeroCount m`. -/
theorem tribOneCount_tribShift (m : ℕ) : tribOneCount (Nat.tribShift m) = tribZeroCount m := by
  have hno := (List.no111_append_false m.tribRep).2 (Nat.no111_tribRep m)
  have hz : (tribOneCount (Nat.tribShift m) : ℤ) = (tribZeroCount m : ℤ) := by
    rw [Nat.tribShift_def, tribOneCount_tribVal_of_no111 hno, tribZeroCount_int_eq_tribState,
      List.tribState_append_singleton, List.tribStep_def]
  exact_mod_cast hz

/-- Shifting relation between `F` and `E`: `tribTwoCount (Nat.tribShift m) = tribOneCount m`. -/
theorem tribTwoCount_tribShift (m : ℕ) : tribTwoCount (Nat.tribShift m) = tribOneCount m := by
  have hno := (List.no111_append_false m.tribRep).2 (Nat.no111_tribRep m)
  have hz : (tribTwoCount (Nat.tribShift m) : ℤ) = (tribOneCount m : ℤ) := by
    rw [Nat.tribShift_def, tribTwoCount_tribVal_of_no111 hno, tribOneCount_int_eq_tribState,
      List.tribState_append_singleton, List.tribStep_def]
  exact_mod_cast hz

/-- Exact value of `E` at `Nat.tribShift (Nat.tribShift m) + 1`: equals `m`. -/
theorem tribOneCount_succ_tribShift_sq (m : ℕ) :
    tribOneCount (Nat.tribShift (Nat.tribShift m) + 1) = m := by
  rw [tribOneCount_succ, tribWord_tribShift, show (if (0 : Fin 3) = 1 then 1 else 0) = 0 by decide,
    Nat.add_zero, tribOneCount_tribShift, tribZeroCount_tribShift]

/-- Exact value of `F` at `Nat.tribShift (Nat.tribShift (Nat.tribShift m)) + 3`: equals `m`. -/
theorem tribTwoCount_add_three_tribShift_cube (m : ℕ) :
    tribTwoCount (Nat.tribShift (Nat.tribShift (Nat.tribShift m)) + 3) = m := by
  let q := Nat.tribShift (Nat.tribShift (Nat.tribShift m))
  have h0 : tribWord q = 0 := tribWord_tribShift _
  have h1 : tribWord (q + 1) = 1 := tribWord_succ_tribShift_sq (Nat.tribShift m)
  have h2 : tribWord (q + 2) = 0 := tribWord_add_two_tribShift_cube m
  rw [show q + 3 = (q + 2) + 1 by rfl, tribTwoCount_succ, h2,
    show (if (0 : Fin 3) = 2 then 1 else 0) = 0 by decide, Nat.add_zero,
    show q + 2 = (q + 1) + 1 by rfl, tribTwoCount_succ, h1,
    show (if (1 : Fin 3) = 2 then 1 else 0) = 0 by decide, Nat.add_zero,
    tribTwoCount_succ, h0, show (if (0 : Fin 3) = 2 then 1 else 0) = 0 by decide, Nat.add_zero,
    tribTwoCount_tribShift, tribOneCount_tribShift, tribZeroCount_tribShift]

/-- Shift decomposition `Nat.tribShift m = m + tribZeroCount m + tribOneCount m`. -/
theorem tribShift_eq_add_tribZeroCount_tribOneCount (m : ℕ) :
    Nat.tribShift m = m + tribZeroCount m + tribOneCount m := by
  have hz : (Nat.tribShift m : ℤ) = (m : ℤ) + (tribZeroCount m : ℤ) + (tribOneCount m : ℤ) := by
    rw [Nat.tribShift_eq_tribState, tribZeroCount_int_eq_tribState, tribOneCount_int_eq_tribState,
      tribVal_tribRep_int m]
    omega
  exact_mod_cast hz

/-- `List.tribZeroCount` is surjective onto `ℕ`. -/
theorem tribZeroCount_surjective : Function.Surjective tribZeroCount :=
  fun m ↦ ⟨Nat.tribShift m, tribZeroCount_tribShift m⟩

/-- `List.tribOneCount` is surjective onto `ℕ`. -/
theorem tribOneCount_surjective : Function.Surjective tribOneCount :=
  fun m ↦ ⟨Nat.tribShift (Nat.tribShift m), by rw [tribOneCount_tribShift, tribZeroCount_tribShift]⟩

/-- `List.tribTwoCount` is surjective onto `ℕ`. -/
theorem tribTwoCount_surjective : Function.Surjective tribTwoCount :=
  fun m ↦ ⟨Nat.tribShift (Nat.tribShift (Nat.tribShift m)), by
    rw [tribTwoCount_tribShift, tribOneCount_tribShift, tribZeroCount_tribShift]⟩

private lemma count_lt_iff_le_of_step {c : ℕ → ℕ} (hc : Monotone c) {n p : ℕ}
    (hp1 : c p = n - 1) (hp2 : c (p + 1) = n) (hn : 1 ≤ n) (k : ℕ) :
    c k < n ↔ k ≤ p := by
  constructor
  · intro hk; by_contra! hgt; have := hc (show p + 1 ≤ k by omega); omega
  · intro hle; have := hc hle; omega

/-- Sharp threshold characterization for `D`: for `1 ≤ n`,
`tribZeroCount k < n ↔ k ≤ Nat.tribShift (n - 1)`. -/
theorem tribZeroCount_lt_iff_le_tribShift {k n : ℕ} (hn : 1 ≤ n) :
    tribZeroCount k < n ↔ k ≤ Nat.tribShift (n - 1) :=
  count_lt_iff_le_of_step tribZeroCount_mono (tribZeroCount_tribShift (n - 1))
    (by rw [tribZeroCount_succ, tribWord_tribShift, tribZeroCount_tribShift]
        simp only [↓reduceIte]; omega) hn k

/-- Sharp threshold characterization for `E`: for `1 ≤ n`,
`tribOneCount k < n ↔ k ≤ Nat.tribShift (Nat.tribShift (n - 1)) + 1`. -/
theorem tribOneCount_lt_iff_le_tribShift {k n : ℕ} (hn : 1 ≤ n) :
    tribOneCount k < n ↔ k ≤ Nat.tribShift (Nat.tribShift (n - 1)) + 1 :=
  count_lt_iff_le_of_step tribOneCount_mono (tribOneCount_succ_tribShift_sq (n - 1))
    (by rw [show Nat.tribShift (Nat.tribShift (n - 1)) + 2 =
          (Nat.tribShift (Nat.tribShift (n - 1)) + 1) + 1 by rfl,
        tribOneCount_succ, tribWord_succ_tribShift_sq, tribOneCount_succ_tribShift_sq]
        simp only [↓reduceIte]; omega) hn k

/-- Sharp threshold characterization for `F`: for `1 ≤ n`,
`tribTwoCount k < n ↔ k ≤ Nat.tribShift (Nat.tribShift (Nat.tribShift (n - 1))) + 3`. -/
theorem tribTwoCount_lt_iff_le_tribShift {k n : ℕ} (hn : 1 ≤ n) :
    tribTwoCount k < n ↔ k ≤ Nat.tribShift (Nat.tribShift (Nat.tribShift (n - 1))) + 3 :=
  count_lt_iff_le_of_step tribTwoCount_mono (tribTwoCount_add_three_tribShift_cube (n - 1))
    (by rw [show Nat.tribShift (Nat.tribShift (Nat.tribShift (n - 1))) + 4 =
          (Nat.tribShift (Nat.tribShift (Nat.tribShift (n - 1))) + 3) + 1 by rfl,
        tribTwoCount_succ, tribWord_add_three_tribShift_cube,
        tribTwoCount_add_three_tribShift_cube]
        simp only [↓reduceIte]; omega) hn k

end PrefixCounts

/-! ### 3. Occurrence Position Sequences a, b, c -/

section OccurrencePositions

/-- The 1-indexed occurrence-position sequence for letter `v : Fin 3` in `List.tribWord`. -/
noncomputable def tribLetterPos (v : Fin 3) (n : ℕ) : ℕ :=
  if n = 0 then 0 else sInf {j : ℕ | n ≤ ((Finset.range j).filter (fun i ↦ tribWord i = v)).card}

/-- Definitional expansion of `List.tribLetterPos`. -/
theorem tribLetterPos_def (v : Fin 3) (n : ℕ) :
    tribLetterPos v n =
      if n = 0 then 0
      else sInf {j : ℕ | n ≤ ((Finset.range j).filter (fun i ↦ tribWord i = v)).card} := rfl

/-- Base value `tribLetterPos v 0 = 0`. -/
@[simp, grind =] theorem tribLetterPos_zero (v : Fin 3) : tribLetterPos v 0 = 0 := by
  simp [tribLetterPos_def]

/-- The 1-indexed occurrence-position sequence `a(n)` of letter `0` in `List.tribWord`. -/
noncomputable def tribZeroPos : ℕ → ℕ := tribLetterPos 0

/-- The 1-indexed occurrence-position sequence `b(n)` of letter `1` in `List.tribWord`. -/
noncomputable def tribOnePos : ℕ → ℕ := tribLetterPos 1

/-- The 1-indexed occurrence-position sequence `c(n)` of letter `2` in `List.tribWord`. -/
noncomputable def tribTwoPos : ℕ → ℕ := tribLetterPos 2

/-- Definitional expansion of `List.tribZeroPos`. -/
theorem tribZeroPos_def : tribZeroPos = tribLetterPos 0 := rfl

/-- Definitional expansion of `List.tribOnePos`. -/
theorem tribOnePos_def : tribOnePos = tribLetterPos 1 := rfl

/-- Definitional expansion of `List.tribTwoPos`. -/
theorem tribTwoPos_def : tribTwoPos = tribLetterPos 2 := rfl

/-- Pointwise unfolding of `List.tribZeroPos`. -/
@[simp, grind =] theorem tribZeroPos_apply (n : ℕ) : tribZeroPos n = tribLetterPos 0 n := rfl

/-- Pointwise unfolding of `List.tribOnePos`. -/
@[simp, grind =] theorem tribOnePos_apply (n : ℕ) : tribOnePos n = tribLetterPos 1 n := rfl

/-- Pointwise unfolding of `List.tribTwoPos`. -/
@[simp, grind =] theorem tribTwoPos_apply (n : ℕ) : tribTwoPos n = tribLetterPos 2 n := rfl

/-- Base value `tribZeroPos 0 = 0`. -/
@[grind =] theorem tribZeroPos_zero : tribZeroPos 0 = 0 := tribLetterPos_zero 0

/-- Base value `tribOnePos 0 = 0`. -/
@[grind =] theorem tribOnePos_zero : tribOnePos 0 = 0 := tribLetterPos_zero 1

/-- Base value `tribTwoPos 0 = 0`. -/
@[grind =] theorem tribTwoPos_zero : tribTwoPos 0 = 0 := tribLetterPos_zero 2

/-- Characterization of `tribLetterPos v n = k + 1` for `1 ≤ n`: `k` is the 0-indexed position
where the `n`-th occurrence of `v` appears. -/
theorem tribLetterPos_eq_add_one_iff {v : Fin 3} {n k : ℕ} (hn : 1 ≤ n) :
    tribLetterPos v n = k + 1 ↔
      tribWord k = v ∧ ((Finset.range k).filter (fun i ↦ tribWord i = v)).card = n - 1 := by
  let count : ℕ → ℕ := fun j ↦ ((Finset.range j).filter (fun i ↦ tribWord i = v)).card
  have hmono : Monotone count := monotone_nat_of_le_succ fun j ↦ by
    dsimp only [count]; rw [card_filter_tribWord_succ]; omega
  have hup : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₁ ∈ {j : ℕ | n ≤ count j} → k₂ ∈ {j : ℕ | n ≤ count j} :=
    fun _ _ hle hk₁ ↦ hk₁.trans (hmono hle)
  have hne : n ≠ 0 := by omega
  rw [tribLetterPos_def]
  simp only [hne, ↓reduceIte]
  rw [Nat.sInf_upward_closed_eq_succ_iff hup k]
  simp only [Set.mem_ofPred_eq, not_le]
  have hstep : count (k + 1) = count k + if tribWord k = v then 1 else 0 :=
    card_filter_tribWord_succ v k
  change (n ≤ count (k + 1) ∧ count k < n) ↔ (tribWord k = v ∧ count k = n - 1)
  constructor
  · rintro ⟨hk1, hk⟩
    split_ifs at hstep with hv
    · exact ⟨hv, by omega⟩
    · omega
  · rintro ⟨hv, hcnt⟩
    rw [hstep, hv, hcnt]
    simp only [↓reduceIte]
    omega

/-- Closed formula for `a(n) = tribZeroPos n` in terms of `Nat.tribShift`. -/
theorem tribZeroPos_eq_tribShift (n : ℕ) :
    tribZeroPos n = if n = 0 then 0 else Nat.tribShift (n - 1) + 1 := by
  split_ifs with hn
  · subst hn; exact tribZeroPos_zero
  · rw [tribZeroPos_apply, tribLetterPos_eq_add_one_iff (Nat.pos_of_ne_zero hn)]
    exact ⟨tribWord_tribShift (n - 1), tribZeroCount_tribShift (n - 1)⟩

/-- Closed formula for `b(n) = tribOnePos n` in terms of `Nat.tribShift`. -/
theorem tribOnePos_eq_tribShift (n : ℕ) :
    tribOnePos n = if n = 0 then 0 else Nat.tribShift (Nat.tribShift (n - 1)) + 2 := by
  split_ifs with hn
  · subst hn; exact tribOnePos_zero
  · rw [tribOnePos_apply, tribLetterPos_eq_add_one_iff (Nat.pos_of_ne_zero hn)]
    exact ⟨tribWord_succ_tribShift_sq (n - 1), tribOneCount_succ_tribShift_sq (n - 1)⟩

/-- Closed formula for `c(n) = tribTwoPos n` in terms of `Nat.tribShift`. -/
theorem tribTwoPos_eq_tribShift (n : ℕ) :
    tribTwoPos n =
      if n = 0 then 0 else Nat.tribShift (Nat.tribShift (Nat.tribShift (n - 1))) + 4 := by
  split_ifs with hn
  · subst hn; exact tribTwoPos_zero
  · rw [tribTwoPos_apply, tribLetterPos_eq_add_one_iff (Nat.pos_of_ne_zero hn)]
    exact ⟨tribWord_add_three_tribShift_cube (n - 1),
      tribTwoCount_add_three_tribShift_cube (n - 1)⟩

/-- `List.tribZeroPos` is strictly monotone on `ℕ`. -/
theorem tribZeroPos_strictMono : StrictMono tribZeroPos := by
  intro m n hmn; rw [tribZeroPos_eq_tribShift, tribZeroPos_eq_tribShift]
  split_ifs <;> try omega
  exact Nat.add_lt_add_right (Nat.tribShift_strictMono (by omega)) 1

/-- `List.tribOnePos` is strictly monotone on `ℕ`. -/
theorem tribOnePos_strictMono : StrictMono tribOnePos := by
  intro m n hmn; rw [tribOnePos_eq_tribShift, tribOnePos_eq_tribShift]
  split_ifs <;> try omega
  exact Nat.add_lt_add_right (Nat.tribShift_strictMono (Nat.tribShift_strictMono (by omega))) 2

/-- `List.tribTwoPos` is strictly monotone on `ℕ`. -/
theorem tribTwoPos_strictMono : StrictMono tribTwoPos := by
  intro m n hmn; rw [tribTwoPos_eq_tribShift, tribTwoPos_eq_tribShift]
  split_ifs <;> try omega
  exact Nat.add_lt_add_right
    (Nat.tribShift_strictMono (Nat.tribShift_strictMono (Nat.tribShift_strictMono (by omega)))) 4

/-- Benchmark value `tribZeroPos 1 = 1`. -/
theorem tribZeroPos_one : tribZeroPos 1 = 1 := by
  rw [tribZeroPos_eq_tribShift]; simp [Nat.tribShift_zero]

/-- Benchmark value `tribOnePos 1 = 2`. -/
theorem tribOnePos_one : tribOnePos 1 = 2 := by
  rw [tribOnePos_eq_tribShift]; simp [Nat.tribShift_zero]

/-- Benchmark value `tribTwoPos 1 = 4`. -/
theorem tribTwoPos_one : tribTwoPos 1 = 4 := by
  rw [tribTwoPos_eq_tribShift]; simp [Nat.tribShift_zero]

end OccurrencePositions

/-! ### 4. Tribonacci Automata (`List.tribWordDFAO` and `Nat.tribShiftDFA`) -/

section Automata

/-- The 4-state `TauCeti.DFAO` evaluating `tribWord` from MSB-first `No111` binary words. -/
def tribWordDFAO : TauCeti.DFAO Bool (Fin 4) (Fin 3) where
  step q b :=
    match q.val with
    | 0 => if b then 1 else 0
    | 1 => if b then 2 else 0
    | 2 => if b then 3 else 0
    | _ => 3
  start := 0
  output q := if h : q.val < 3 then ⟨q.val, h⟩ else 0

/-- Definitional expansion of `List.tribWordDFAO`. -/
theorem tribWordDFAO_def :
    tribWordDFAO =
      { step := fun q b ↦ match q.val with
          | 0 => if b then 1 else 0
          | 1 => if b then 2 else 0
          | 2 => if b then 3 else 0
          | _ => 3
        start := 0
        output := fun q ↦ if h : q.val < 3 then ⟨q.val, h⟩ else 0 } := rfl

/-- Initial state of `List.tribWordDFAO`. -/
@[simp, grind =] theorem tribWordDFAO_start : tribWordDFAO.start = 0 := rfl

/-- Transition table of `List.tribWordDFAO` on state `0`. -/
@[simp, grind =] theorem tribWordDFAO_step_zero (b : Bool) :
    tribWordDFAO.step 0 b = if b then 1 else 0 := rfl

/-- Transition table of `List.tribWordDFAO` on state `1`. -/
@[simp, grind =] theorem tribWordDFAO_step_one (b : Bool) :
    tribWordDFAO.step 1 b = if b then 2 else 0 := rfl

/-- Transition table of `List.tribWordDFAO` on state `2`. -/
@[simp, grind =] theorem tribWordDFAO_step_two (b : Bool) :
    tribWordDFAO.step 2 b = if b then 3 else 0 := rfl

/-- Transition table of `List.tribWordDFAO` on sink state `3`. -/
@[simp, grind =] theorem tribWordDFAO_step_three (b : Bool) : tribWordDFAO.step 3 b = 3 := rfl

/-- Output function of `List.tribWordDFAO`. -/
@[simp, grind =] theorem tribWordDFAO_output (q : Fin 4) :
    tribWordDFAO.output q = if h : q.val < 3 then ⟨q.val, h⟩ else 0 := rfl

private lemma tribWordDFAO_eval_replicate_false (k : ℕ) :
    tribWordDFAO.eval (List.replicate k false) = 0 := by
  induction k with
  | zero => simp [TauCeti.DFAO.eval_nil]
  | succ k ih =>
    rw [List.replicate_succ', TauCeti.DFAO.eval_append_singleton, ih, tribWordDFAO_step_zero]
    rfl

/-- Leading `false` bits leave the state reached by `List.tribWordDFAO` invariant. -/
theorem tribWordDFAO_eval_replicate_false_append (k : ℕ) (w : List Bool) :
    tribWordDFAO.eval (List.replicate k false ++ w) = tribWordDFAO.eval w := by
  rw [TauCeti.DFAO.eval_append, tribWordDFAO_eval_replicate_false, ← tribWordDFAO_start,
    ← TauCeti.DFAO.eval_eq_evalFrom]

/-- Leading `false` bits leave the output of `List.tribWordDFAO` invariant. -/
theorem tribWordDFAO_output_eval_replicate_false_append (k : ℕ) (w : List Bool) :
    tribWordDFAO.output (tribWordDFAO.eval (List.replicate k false ++ w)) =
      tribWordDFAO.output (tribWordDFAO.eval w) := by
  rw [tribWordDFAO_eval_replicate_false_append]

private lemma tribWordDFAO_eval_of_no111 :
    ∀ {w : List Bool}, w.No111 →
      (tribWordDFAO.eval w).val = w.trailingOnes ∧ tribWordDFAO.eval w ≠ 3 := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro _
    rw [TauCeti.DFAO.eval_nil, tribWordDFAO_start, List.trailingOnes_nil]
    decide
  | append_singleton u b ih =>
    intro hno
    have hu : u.No111 := hno.of_prefix (List.prefix_append u [b])
    obtain ⟨ihv, ih3⟩ := ih hu
    rw [TauCeti.DFAO.eval_append_singleton]
    rcases hq : tribWordDFAO.eval u with ⟨q, hq_lt⟩
    have hq3 : q ≠ 3 := fun h ↦ ih3 (by rw [hq]; exact Fin.ext h)
    cases b with
    | false =>
      rw [List.trailingOnes_append_false]
      have h0 : tribWordDFAO.step ⟨q, hq_lt⟩ false = 0 := by
        interval_cases q <;> first | rfl | exact absurd rfl hq3
      rw [h0]; exact ⟨rfl, by simp [Fin.ext_iff]⟩
    | true =>
      rw [List.trailingOnes_append_true]
      have hlt2 : u.trailingOnes < 2 := by
        have hle2 : u.trailingOnes ≤ 2 := hu.trailingOnes_le_two
        by_contra! hge
        have heq2 : u.trailingOnes = 2 := by omega
        rw [List.trailingOnes_def] at heq2
        rcases hr : u.reverse with _ | ⟨b₁, _ | ⟨b₂, rest⟩⟩
        · simp [hr] at heq2
        · cases b₁ <;> simp [hr] at heq2
        · cases b₁ <;> cases b₂ <;> simp [hr] at heq2
          have hrev_eq : (u ++ [true]).reverse = true :: true :: true :: rest := by
            rw [List.reverse_append, hr]; rfl
          exact (List.no111_cons_true_true_true rest)
            (hrev_eq ▸ (List.no111_reverse_iff _).2 hno)
      have hq2 : q < 2 := by rw [hq] at ihv; dsimp only at ihv; omega
      have hstep : (tribWordDFAO.step ⟨q, hq_lt⟩ true).val = q + 1 ∧
          tribWordDFAO.step ⟨q, hq_lt⟩ true ≠ 3 := by
        interval_cases q <;> exact ⟨rfl, by simp [Fin.ext_iff]⟩
      rw [hq] at ihv; dsimp only at ihv
      exact ⟨by rw [hstep.1, ihv], hstep.2⟩

private lemma trailingOnes_tribRep_tribVal_of_no111 {w : List Bool} (hw : w.No111) :
    w.tribVal.tribRep.trailingOnes = w.trailingOnes := by
  induction w with
  | nil => simp [List.tribVal_nil, Nat.tribRep_zero]
  | cons b u ih =>
    cases b with
    | false =>
      have hrev : (false :: u).trailingOnes = u.trailingOnes := by
        rw [List.trailingOnes_def, List.trailingOnes_def, List.reverse_cons]
        exact leadingOnes_append_false u.reverse []
      rw [List.tribVal_false_cons, hrev]; exact ih hw.of_cons
    | true =>
      rw [Nat.tribRep_tribVal ((List.isTribRep_cons_true_iff u).2 hw)]

/-- On every `No111` binary word `w`, `List.tribWordDFAO` outputs `List.tribWord w.tribVal`. -/
theorem tribWordDFAO_output_eval_of_no111 {w : List Bool} (hw : w.No111) :
    tribWordDFAO.output (tribWordDFAO.eval w) = tribWord w.tribVal := by
  obtain ⟨hval, _⟩ := tribWordDFAO_eval_of_no111 hw
  have hlt : (tribWordDFAO.eval w).val < 3 := by
    rw [hval]; exact Nat.lt_succ_of_le hw.trailingOnes_le_two
  apply Fin.ext
  rw [tribWordDFAO_output]
  simp only [hlt, ↓reduceDIte, tribWord_val_eq_trailingOnes,
    trailingOnes_tribRep_tribVal_of_no111 hw, ← hval]

/-- `List.tribWordDFAO` evaluates `n.tribRep` directly to `List.tribWord n`. -/
theorem tribWordDFAO_output_eval_tribRep (n : ℕ) :
    tribWordDFAO.output (tribWordDFAO.eval n.tribRep) = tribWord n := by
  rw [tribWordDFAO_output_eval_of_no111 (Nat.no111_tribRep n), Nat.tribVal_tribRep]

end Automata

end List

namespace Nat

section ShiftAutomaton

/-- The 3-state `DFA` over `Bool × Bool` recognizing MSB-first bit-aligned pairs `(w, z)` satisfying
`false :: z = w ++ [false]`. -/
def tribShiftDFA : DFA (Bool × Bool) (Fin 3) where
  step q ab :=
    if q = 0 then
      if ab.1 = false then (if ab.2 then 1 else 0) else 2
    else if q = 1 then
      if ab.1 = true then (if ab.2 then 1 else 0) else 2
    else 2
  start := 0
  accept := {0}

/-- Definitional expansion of `Nat.tribShiftDFA`. -/
theorem tribShiftDFA_def :
    tribShiftDFA =
      { step := fun q ab ↦
          if q = 0 then
            if ab.1 = false then (if ab.2 then 1 else 0) else 2
          else if q = 1 then
            if ab.1 = true then (if ab.2 then 1 else 0) else 2
          else 2
        start := 0
        accept := {0} } := rfl

/-- Initial state of `Nat.tribShiftDFA`. -/
@[simp, grind =] theorem tribShiftDFA_start : tribShiftDFA.start = 0 := rfl

/-- Accepting set of `Nat.tribShiftDFA`. -/
@[simp, grind =] theorem tribShiftDFA_accept : tribShiftDFA.accept = {0} := rfl

/-- Transition formula of `Nat.tribShiftDFA` on state `0`. -/
@[simp, grind =] theorem tribShiftDFA_step_zero (ab : Bool × Bool) :
    tribShiftDFA.step 0 ab = if ab.1 = false then (if ab.2 then 1 else 0) else 2 := rfl

/-- Transition formula of `Nat.tribShiftDFA` on state `1`. -/
@[simp, grind =] theorem tribShiftDFA_step_one (ab : Bool × Bool) :
    tribShiftDFA.step 1 ab = if ab.1 = true then (if ab.2 then 1 else 0) else 2 := rfl

/-- Transition formula of `Nat.tribShiftDFA` on sink state `2`. -/
@[simp, grind =] theorem tribShiftDFA_step_two (ab : Bool × Bool) :
    tribShiftDFA.step 2 ab = 2 := rfl

private lemma tribShiftDFA_eval_spec (p : List (Bool × Bool)) :
    (tribShiftDFA.eval p = 0 ↔ false :: p.map Prod.snd = p.map Prod.fst ++ [false]) ∧
      (tribShiftDFA.eval p = 1 ↔ false :: p.map Prod.snd = p.map Prod.fst ++ [true]) ∧
      (tribShiftDFA.eval p = 2 ↔
        false :: p.map Prod.snd ≠ p.map Prod.fst ++ [false] ∧
        false :: p.map Prod.snd ≠ p.map Prod.fst ++ [true]) := by
  induction p using List.reverseRecOn with
  | nil => simp [DFA.eval_nil]
  | append_singleton p ab ih =>
    rcases ab with ⟨a, b⟩
    rcases ih with ⟨ih0, ih1, ih2⟩
    rw [DFA.eval_append_singleton, List.map_append, List.map_append, List.map_singleton,
      List.map_singleton]
    generalize hq : tribShiftDFA.eval p = q at ih0 ih1 ih2
    fin_cases q
    · have hp0 : false :: p.map Prod.snd = p.map Prod.fst ++ [false] := ih0.mp rfl
      simp only [ne_eq, ← List.cons_append, hp0, List.append_assoc, List.append_cancel_left_eq]
      cases a <;> cases b <;> simp [tribShiftDFA_step_zero]
    · have hp1 : false :: p.map Prod.snd = p.map Prod.fst ++ [true] := ih1.mp rfl
      simp only [ne_eq, ← List.cons_append, hp1, List.append_assoc, List.append_cancel_left_eq]
      cases a <;> cases b <;> simp [tribShiftDFA_step_one]
    · obtain ⟨hp0, hp1⟩ := ih2.mp rfl
      have ha : false :: p.map Prod.snd ≠ p.map Prod.fst ++ [a] := by cases a <;> assumption
      have hc (c : Bool) :
          false :: (p.map Prod.snd ++ [b]) ≠ p.map Prod.fst ++ [a, c] := fun h ↦
        ha (List.append_inj (by simpa [List.cons_append] using h) (by simp)).1
      simp [hc, tribShiftDFA_step_two]

/-- Exact language characterization for `Nat.tribShiftDFA`: `p` is accepted if and only if
`false :: p.map Prod.snd = p.map Prod.fst ++ [false]`. -/
theorem mem_accepts_tribShiftDFA_iff (p : List (Bool × Bool)) :
    p ∈ tribShiftDFA.accepts ↔ false :: p.map Prod.snd = p.map Prod.fst ++ [false] := by
  rw [DFA.mem_accepts, tribShiftDFA_accept, Set.mem_singleton_iff]
  exact (tribShiftDFA_eval_spec p).1

/-- For any `No111` binary word `w`, `Nat.tribShift w.tribVal = (w ++ [false]).tribVal`. -/
theorem tribShift_tribVal_of_no111 {w : List Bool} (hw : w.No111) :
    tribShift w.tribVal = (w ++ [false]).tribVal := by
  have hz : (tribShift w.tribVal : ℤ) = ((w ++ [false]).tribVal : ℤ) := by
    rw [tribShift_eq_tribState, List.tribState_tribRep_tribVal hw,
      List.tribVal_append_false_eq_tribState]
  exact_mod_cast hz

/-- On aligned `No111` pairs `(w, z)` of equal length, `Nat.tribShiftDFA` accepts `w.zip z` if
and only if `z.tribVal = Nat.tribShift w.tribVal`. -/
theorem zip_mem_accepts_tribShiftDFA_iff {w z : List Bool} (hlen : w.length = z.length)
    (hw : w.No111) (hz : z.No111) :
    w.zip z ∈ tribShiftDFA.accepts ↔ z.tribVal = tribShift w.tribVal := by
  rw [mem_accepts_tribShiftDFA_iff, List.map_fst_zip hlen.le, List.map_snd_zip hlen.symm.le]
  constructor
  · intro heq; rw [← List.tribVal_false_cons z, heq, tribShift_tribVal_of_no111 hw]
  · intro hval
    have hval' : (false :: z).tribVal = (w ++ [false]).tribVal := by
      rw [List.tribVal_false_cons, hval, tribShift_tribVal_of_no111 hw]
    exact List.No111.eq_of_length_eq_of_tribVal_eq ((List.no111_cons_false z).2 hz)
      ((List.no111_append_false w).2 hw) (by simp [hlen]) hval'

end ShiftAutomaton

/-! ### 5. General Elementary Lambek–Moser Theorem -/

section LambekMoser

/-- The Lambek–Moser dual of `f : ℕ → ℕ`, defined as `f*(n) := inf {m ∈ ℕ | n ≤ f m}`. -/
noncomputable def lambekMoserDual (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  sInf {m : ℕ | n ≤ f m}

/-- Definitional expansion of `Nat.lambekMoserDual`. -/
theorem lambekMoserDual_def (f : ℕ → ℕ) (n : ℕ) :
    lambekMoserDual f n = sInf {m : ℕ | n ≤ f m} := rfl

/-- At `n = 0`, the Lambek–Moser dual vanishes: `lambekMoserDual f 0 = 0`. -/
@[simp, grind =]
theorem lambekMoserDual_zero (f : ℕ → ℕ) : lambekMoserDual f 0 = 0 := by
  rw [lambekMoserDual_def, Nat.sInf_eq_zero]
  exact Or.inl (Nat.zero_le _)

/-- Monotonicity of `Nat.lambekMoserDual f` when `f` is unbounded (`∀ k, ∃ m, k ≤ f m`). -/
theorem lambekMoserDual_mono {f : ℕ → ℕ} (hunb : ∀ k : ℕ, ∃ m : ℕ, k ≤ f m) :
    Monotone (lambekMoserDual f) := by
  intro a b hab
  obtain ⟨m, hm⟩ := hunb b
  have hmem : lambekMoserDual f b ∈ {k : ℕ | a ≤ f k} :=
    hab.trans (Nat.sInf_mem (⟨m, hm⟩ : {k : ℕ | b ≤ f k}.Nonempty))
  exact Nat.sInf_le hmem

/-- Sharp threshold equivalence `m < lambekMoserDual f n ↔ f m < n` for monotone unbounded `f`. -/
theorem lt_lambekMoserDual_iff {f : ℕ → ℕ} (hf : Monotone f)
    (hunb : ∀ k : ℕ, ∃ m : ℕ, k ≤ f m) (m n : ℕ) :
    m < lambekMoserDual f n ↔ f m < n := by
  constructor
  · intro hlt; exact Nat.lt_of_not_ge (Nat.notMem_of_lt_sInf hlt)
  · intro hfm
    obtain ⟨m₀, hm₀⟩ := hunb n
    have hmem : n ≤ f (lambekMoserDual f n) :=
      Nat.sInf_mem (⟨m₀, hm₀⟩ : {j : ℕ | n ≤ f j}.Nonempty)
    by_contra! hle
    have hle' := hf hle
    omega

/-- Galois characterization `lambekMoserDual f n ≤ m ↔ n ≤ f m` for monotone unbounded `f`. -/
theorem lambekMoserDual_le_iff {f : ℕ → ℕ} (hf : Monotone f)
    (hunb : ∀ k : ℕ, ∃ m : ℕ, k ≤ f m) (m n : ℕ) :
    lambekMoserDual f n ≤ m ↔ n ≤ f m := by
  simpa only [not_lt] using (lt_lambekMoserDual_iff hf hunb m n).not

/-- Finite cardinality formula `lambekMoserDual f n = #{m < k | f m < n}` whenever `n ≤ f k`. -/
theorem lambekMoserDual_eq_card_lt {f : ℕ → ℕ} (hf : Monotone f)
    (hunb : ∀ k : ℕ, ∃ m : ℕ, k ≤ f m) {n k : ℕ} (hk : n ≤ f k) :
    lambekMoserDual f n = ((Finset.range k).filter (fun m ↦ f m < n)).card := by
  have hle : lambekMoserDual f n ≤ k := (lambekMoserDual_le_iff hf hunb k n).mpr hk
  have hset : (Finset.range k).filter (fun m ↦ f m < n) = Finset.range (lambekMoserDual f n) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨_, hm⟩ ↦ (lt_lambekMoserDual_iff hf hunb m n).mpr hm,
      fun hm ↦ ⟨lt_of_lt_of_le hm hle, (lt_lambekMoserDual_iff hf hunb m n).mp hm⟩⟩
  rw [hset, Finset.card_range]

/-- Set cardinality formula `lambekMoserDual f n = Set.ncard {m : ℕ | f m < n}`. -/
theorem lambekMoserDual_eq_ncard_lt {f : ℕ → ℕ} (hf : Monotone f)
    (hunb : ∀ k : ℕ, ∃ m : ℕ, k ≤ f m) (n : ℕ) :
    lambekMoserDual f n = Set.ncard {m : ℕ | f m < n} := by
  have hset : {m : ℕ | f m < n} = (Finset.range (lambekMoserDual f n) : Set ℕ) := by
    ext m; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range]
    exact (lt_lambekMoserDual_iff hf hunb m n).symm
  rw [hset, Set.ncard_coe_finset, Finset.card_range]

/-- Strict monotonicity of `n ↦ n + f (n - 1)` on `{n : ℕ | 1 ≤ n}` for monotone `f`. -/
theorem strictMonoOn_add_sub_one {f : ℕ → ℕ} (hf : Monotone f) :
    StrictMonoOn (fun n ↦ n + f (n - 1)) (Set.Ici 1) := by
  intro a _ b _ hab; have := hf (show a - 1 ≤ b - 1 by omega); dsimp only; omega

/-- Strict monotonicity of `n ↦ n + lambekMoserDual f n` on `{n : ℕ | 1 ≤ n}` for unbounded
`f`. -/
theorem strictMonoOn_add_lambekMoserDual {f : ℕ → ℕ} (hunb : ∀ k : ℕ, ∃ m : ℕ, k ≤ f m) :
    StrictMonoOn (fun n ↦ n + lambekMoserDual f n) (Set.Ici 1) := by
  intro a _ b _ hab; have := lambekMoserDual_mono hunb hab.le; dsimp only; omega

/-- **Lambek–Moser Disjointness Theorem.** For monotone unbounded `f : ℕ → ℕ`, the images of
`Set.Ici 1` under `F n = n + f (n - 1)` and `G n = n + lambekMoserDual f n` are disjoint. -/
theorem lambekMoser_disjoint {f : ℕ → ℕ} (hf : Monotone f)
    (hunb : ∀ k : ℕ, ∃ m : ℕ, k ≤ f m) :
    Disjoint ((fun n ↦ n + f (n - 1)) '' Set.Ici 1)
      ((fun n ↦ n + lambekMoserDual f n) '' Set.Ici 1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ ⟨b, _, hab⟩
  rw [Set.mem_Ici] at ha; dsimp only at hab
  by_cases hlt : a - 1 < lambekMoserDual f b
  · have := (lt_lambekMoserDual_iff hf hunb (a - 1) b).mp hlt; omega
  · have := (lambekMoserDual_le_iff hf hunb (a - 1) b).mp (by omega); omega

/-- **Lambek–Moser Complementary Partition Theorem.** For any monotone unbounded `f : ℕ → ℕ`,
the sequences `F n := n + f (n - 1)` and `G n := n + lambekMoserDual f n` (`n ≥ 1`) are strictly
increasing on `Set.Ici 1` and partition `Set.Ici 1 = {1, 2, 3, ...}`. -/
theorem lambekMoser_partition {f : ℕ → ℕ} (hf : Monotone f)
    (hunb : ∀ k : ℕ, ∃ m : ℕ, k ≤ f m) :
    Disjoint ((fun n ↦ n + f (n - 1)) '' Set.Ici 1)
        ((fun n ↦ n + lambekMoserDual f n) '' Set.Ici 1) ∧
      ((fun n ↦ n + f (n - 1)) '' Set.Ici 1) ∪
        ((fun n ↦ n + lambekMoserDual f n) '' Set.Ici 1) = Set.Ici 1 := by
  refine ⟨lambekMoser_disjoint hf hunb, Set.ext fun N ↦ ⟨?_, fun hN ↦ ?_⟩⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · rw [Set.mem_Ici] at ha ⊢; dsimp only; omega
    · rw [Set.mem_Ici] at hb ⊢; dsimp only; omega
  · rw [Set.mem_Ici] at hN
    let S : Set ℕ := {x : ℕ | 1 ≤ x ∧ N < x + f (x - 1)}
    have hS : S.Nonempty := ⟨N + 1, by simp only [S, Set.mem_ofPred_eq]; omega⟩
    let a₀ := sInf S
    have ha₀_mem : a₀ ∈ S := Nat.sInf_mem hS
    have ha₀_1 : 1 ≤ a₀ := ha₀_mem.1
    have hN_lt : N < a₀ + f (a₀ - 1) := ha₀_mem.2
    by_cases ha₀_eq : a₀ = 1
    · rw [ha₀_eq, Nat.sub_self] at hN_lt
      have hgN : lambekMoserDual f N = 0 :=
        Nat.eq_zero_of_le_zero ((lambekMoserDual_le_iff hf hunb 0 N).mpr (by omega))
      exact Or.inr ⟨N, hN, by dsimp only; rw [hgN, Nat.add_zero]⟩
    · have ha_pos : 1 ≤ a₀ - 1 := by omega
      have ha_not : a₀ - 1 ∉ S := Nat.notMem_of_lt_sInf (by omega)
      have ha_le : a₀ - 1 + f (a₀ - 1 - 1) ≤ N := by
        by_contra! hgt; exact ha_not ⟨ha_pos, hgt⟩
      by_cases heq : a₀ - 1 + f (a₀ - 1 - 1) = N
      · exact Or.inl ⟨a₀ - 1, ha_pos, heq⟩
      · have hb_pos : 1 ≤ N - (a₀ - 1) := by omega
        have hg_lt : a₀ - 1 - 1 < lambekMoserDual f (N - (a₀ - 1)) :=
          (lt_lambekMoserDual_iff hf hunb _ _).mpr (by omega)
        have hg_le : lambekMoserDual f (N - (a₀ - 1)) ≤ a₀ - 1 :=
          (lambekMoserDual_le_iff hf hunb _ _).mpr (by omega)
        have hg_eq : lambekMoserDual f (N - (a₀ - 1)) = a₀ - 1 := by omega
        exact Or.inr ⟨N - (a₀ - 1), hb_pos, by dsimp only; rw [hg_eq]; omega⟩

private lemma lambekMoserDual_eq_of_lt_iff {f g : ℕ → ℕ} (hf : Monotone f)
    (hunb : ∀ k : ℕ, ∃ m : ℕ, k ≤ f m) (hg0 : g 0 = 0)
    (hiff : ∀ n k : ℕ, 1 ≤ n → (f k < n ↔ k < g n)) :
    lambekMoserDual f = g := by
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · rw [lambekMoserDual_zero, hg0]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    apply le_antisymm
    · exact Nat.le_of_not_lt fun hgt ↦ by
        have := (hiff n (g n) hn1).mp ((lt_lambekMoserDual_iff hf hunb (g n) n).mp hgt); omega
    · by_cases hg_pos : g n = 0
      · simp [hg_pos]
      · have h2 := (lt_lambekMoserDual_iff hf hunb (g n - 1) n).mpr
          ((hiff n (g n - 1) hn1).mpr (by omega))
        omega

/-- The Lambek–Moser dual of `List.tribZeroCount` equals `List.tribZeroPos`. -/
theorem lambekMoserDual_tribZeroCount :
    lambekMoserDual List.tribZeroCount = List.tribZeroPos := by
  refine lambekMoserDual_eq_of_lt_iff List.tribZeroCount_mono
    (fun k ↦ ⟨tribShift k, (List.tribZeroCount_tribShift k).ge⟩) List.tribZeroPos_zero
    fun n k hn ↦ ?_
  rw [List.tribZeroCount_lt_iff_le_tribShift hn, List.tribZeroPos_eq_tribShift,
    ite_eq_right (fun h ↦ absurd h (by omega))]
  omega

/-- The Lambek–Moser dual of `List.tribOneCount` equals `List.tribOnePos`. -/
theorem lambekMoserDual_tribOneCount :
    lambekMoserDual List.tribOneCount = List.tribOnePos := by
  refine lambekMoserDual_eq_of_lt_iff List.tribOneCount_mono
    (fun k ↦ ⟨tribShift (tribShift k), by
      rw [List.tribOneCount_tribShift, List.tribZeroCount_tribShift]⟩)
    List.tribOnePos_zero fun n k hn ↦ ?_
  rw [List.tribOneCount_lt_iff_le_tribShift hn, List.tribOnePos_eq_tribShift,
    ite_eq_right (fun h ↦ absurd h (by omega))]
  omega

/-- The Lambek–Moser dual of `List.tribTwoCount` equals `List.tribTwoPos`. -/
theorem lambekMoserDual_tribTwoCount :
    lambekMoserDual List.tribTwoCount = List.tribTwoPos := by
  refine lambekMoserDual_eq_of_lt_iff List.tribTwoCount_mono
    (fun k ↦ ⟨tribShift (tribShift (tribShift k)), by
      rw [List.tribTwoCount_tribShift, List.tribOneCount_tribShift,
        List.tribZeroCount_tribShift]⟩)
    List.tribTwoPos_zero fun n k hn ↦ ?_
  rw [List.tribTwoCount_lt_iff_le_tribShift hn, List.tribTwoPos_eq_tribShift,
    ite_eq_right (fun h ↦ absurd h (by omega))]
  omega

/-- Tribonacci complementary partition induced by `List.tribZeroCount` and `List.tribZeroPos`. -/
theorem lambekMoser_partition_tribZero :
    Disjoint ((fun n ↦ n + List.tribZeroCount (n - 1)) '' Set.Ici 1)
        ((fun n ↦ n + List.tribZeroPos n) '' Set.Ici 1) ∧
      ((fun n ↦ n + List.tribZeroCount (n - 1)) '' Set.Ici 1) ∪
        ((fun n ↦ n + List.tribZeroPos n) '' Set.Ici 1) = Set.Ici 1 := by
  simpa only [lambekMoserDual_tribZeroCount] using
    lambekMoser_partition List.tribZeroCount_mono
      (fun k ↦ ⟨tribShift k, (List.tribZeroCount_tribShift k).ge⟩)

/-- Tribonacci complementary partition induced by `List.tribOneCount` and `List.tribOnePos`. -/
theorem lambekMoser_partition_tribOne :
    Disjoint ((fun n ↦ n + List.tribOneCount (n - 1)) '' Set.Ici 1)
        ((fun n ↦ n + List.tribOnePos n) '' Set.Ici 1) ∧
      ((fun n ↦ n + List.tribOneCount (n - 1)) '' Set.Ici 1) ∪
        ((fun n ↦ n + List.tribOnePos n) '' Set.Ici 1) = Set.Ici 1 := by
  simpa only [lambekMoserDual_tribOneCount] using
    lambekMoser_partition List.tribOneCount_mono
      (fun k ↦ ⟨tribShift (tribShift k), by
        rw [List.tribOneCount_tribShift, List.tribZeroCount_tribShift]⟩)

end LambekMoser

end Nat
