/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecificLimits.Basic
import PaperLib.LinearAlgebra.Trace.UnimodularTrace.ChebyshevPower

/-!
# Generalised Fibonacci Substitution Words, Asymptotics, and Coupled Trace Maps

This module develops generalised Fibonacci substitution words on a binary alphabet (`true` = `A`,
`false` = `B`), their letter-count and length recurrences, the closed Binet formula and asymptotic
growth ratio for the generalised Fibonacci numbers, and the contravariant `SL(2, R)` transfer-matrix
realization leading to the coupled Kolář–Ali trace map and its classical mean specializations:

1. **Generalised Fibonacci words and numbers**: the substitution morphism
   `PaperLib.List.genFibSubst` (`A ↦ A^m B^l`, `B ↦ A`), finite words `PaperLib.List.genFibWord`,
   the concatenation recurrence `PaperLib.List.genFibWord_add_two`, exact length equality with
   `PaperLib.Nat.genFib`, and coupled/decoupled letter-count recurrences.
2. **Asymptotic growth ratio**: the quadratic characteristic roots `PaperLib.Nat.genFibLimitRatio`
   and `PaperLib.Nat.genFibConjRatio`, the explicit Binet representation
   `PaperLib.Nat.genFib_eq_binet`, and convergence of consecutive quotients
   `(genFib m l (n + 1) : ℝ) / genFib m l n → genFibLimitRatio m l`.
3. **Contravariant `SL(2, R)` transfer realization and coupled Kolář–Ali trace map**: word
   evaluation `PaperLib.Matrix.SpecialLinearGroup.evalTransferWord`, the transfer sequence
   `PaperLib.Matrix.SpecialLinearGroup.genFibTransfer`, traces
   `PaperLib.Matrix.SpecialLinearGroup.genFibTrace` and auxiliary traces
   `PaperLib.Matrix.SpecialLinearGroup.genFibAuxTrace`, the general coupled trace map
   (`PaperLib.Matrix.SpecialLinearGroup.genFibTrace_add_two`,
   `PaperLib.Matrix.SpecialLinearGroup.genFibAuxTrace_add_three`), and explicit specializations
   for precious means (`l = 1`), the silver mean (`m = 2, l = 1`), the golden mean
   (`m = 1, l = 1`), and metal means (`m = 1`).

## Main definitions

* `PaperLib.List.genFibSubst`: the generalised Fibonacci substitution morphism on binary words.
* `PaperLib.List.genFibWord`: the `n`-th finite generalised Fibonacci word.
* `PaperLib.Nat.genFib`: the generalised Fibonacci number sequence `F_n`.
* `PaperLib.Nat.genFibLimitRatio`, `PaperLib.Nat.genFibConjRatio`: dominant and conjugate
  characteristic roots `(m ± √(m^2 + 4l)) / 2`.
* `PaperLib.Matrix.SpecialLinearGroup.evalTransferWord`: contravariant `SL(2, R)` realization of a
  binary word.
* `PaperLib.Matrix.SpecialLinearGroup.genFibTransfer`: the `n`-th generalised Fibonacci transfer
  matrix in `SL(2, R)`.
* `PaperLib.Matrix.SpecialLinearGroup.genFibTrace`,
  `PaperLib.Matrix.SpecialLinearGroup.genFibAuxTrace`: main trace `x_n = tr(T_n)` and auxiliary
  trace `t_n = tr(T_{n-2} * T_{n-1})`.

## Main results

* `PaperLib.List.genFibWord_add_two`, `PaperLib.List.length_genFibWord`,
  `PaperLib.List.count_true_genFibWord_succ`, `PaperLib.List.count_false_genFibWord_succ`,
  `PaperLib.List.count_true_genFibWord_add_two`, `PaperLib.List.count_false_genFibWord_add_two`,
  `PaperLib.List.count_true_add_count_false_genFibWord`, `PaperLib.List.genFibWord_ne_nil`.
* `PaperLib.Nat.genFib_pos`, `PaperLib.Nat.genFibLimitRatio_sq`,
  `PaperLib.Nat.lt_genFibLimitRatio`, `PaperLib.Nat.abs_genFibConjRatio_lt_genFibLimitRatio`,
  `PaperLib.Nat.genFib_eq_binet`, `PaperLib.Nat.tendsto_genFib_div_atTop`.
* `PaperLib.Matrix.SpecialLinearGroup.genFibTransfer_add_two`,
  `PaperLib.Matrix.SpecialLinearGroup.genFibTrace_add_two`,
  `PaperLib.Matrix.SpecialLinearGroup.genFibAuxTrace_add_three`.
* `PaperLib.Matrix.SpecialLinearGroup.genFibTrace_precious_add_two`,
  `PaperLib.Matrix.SpecialLinearGroup.genFibAuxTrace_precious_add_three`,
  `PaperLib.Matrix.SpecialLinearGroup.genFibAuxTrace_precious_add_three_eq`,
  `PaperLib.Matrix.SpecialLinearGroup.genFibTrace_silver_add_two`,
  `PaperLib.Matrix.SpecialLinearGroup.genFibAuxTrace_silver_add_three`,
  `PaperLib.Matrix.SpecialLinearGroup.genFibAuxTrace_golden_eq_trace`,
  `PaperLib.Matrix.SpecialLinearGroup.genFibTrace_golden_add_three`,
  `PaperLib.Matrix.SpecialLinearGroup.genFibTrace_metal_add_three`.

## References

* S. Lang, *Algebra*, revised 3rd ed., Springer, 2002, DOI `10.1007/978-1-4613-0041-0`.
* M. Kolář and M. K. Ali, *Trace maps associated with general two-letter substitution rules*,
  Phys. Rev. A **42** (1990), 7112–7124, DOI `10.1103/physreva.42.7112`.
* M. Kolář and M. K. Ali, *Trace maps of general substitutional sequences*, Phys. Rev. B **42**
  (1990), 1062–1067, DOI `10.1103/physrevb.42.1062`.
* Bryn Davies, Lorenzo Morini, *Super band gaps and periodic approximants of generalised
  Fibonacci tilings*, arXiv:2302.10063 (2023) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Generalised Fibonacci Substitution Words, Counts, and Asymptotic Growth -/

namespace PaperLib.List

section GenFibWord

private lemma length_eq_count_true_add_count_false (w : List Bool) :
    w.length = w.count true + w.count false := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [ih] <;> omega

private lemma length_flatten_replicate {α : Type*} (k : ℕ) (w : List α) :
    (_root_.List.replicate k w).flatten.length = k * w.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp [_root_.List.replicate_succ, _root_.List.flatten_cons, ih, _root_.Nat.succ_mul, add_comm]

private lemma count_flatten_replicate {α : Type*} [BEq α]
    (k : ℕ) (w : List α) (a : α) :
    (_root_.List.replicate k w).flatten.count a = k * w.count a := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp [_root_.List.replicate_succ, _root_.List.flatten_cons, _root_.List.count_append, ih,
      _root_.Nat.succ_mul, add_comm]

/-- The generalised Fibonacci substitution morphism on binary words (`true` = `A`, `false` = `B`),
sending `true ↦ replicate m true ++ replicate l false` and `false ↦ [true]`. -/
@[expose]
def genFibSubst (m l : ℕ) (w : List Bool) : List Bool :=
  w.flatMap fun b ↦
    if b then _root_.List.replicate m true ++ _root_.List.replicate l false else [true]

/-- Definitional expansion of `PaperLib.List.genFibSubst`. -/
theorem genFibSubst_def (m l : ℕ) (w : List Bool) :
    genFibSubst m l w =
      w.flatMap fun b ↦
        if b then _root_.List.replicate m true ++ _root_.List.replicate l false else [true] :=
  rfl

/-- `PaperLib.List.genFibSubst` maps the empty word to the empty word. -/
@[simp, grind =]
theorem genFibSubst_nil (m l : ℕ) : genFibSubst m l [] = [] :=
  rfl

/-- Action of `PaperLib.List.genFibSubst` on a cons cell. -/
@[simp, grind =]
theorem genFibSubst_cons (m l : ℕ) (b : Bool) (w : List Bool) :
    genFibSubst m l (b :: w) =
      (if b then _root_.List.replicate m true ++ _root_.List.replicate l false else [true]) ++
        genFibSubst m l w :=
  rfl

/-- `PaperLib.List.genFibSubst` is a monoid homomorphism with respect to list concatenation. -/
@[simp, grind =]
theorem genFibSubst_append (m l : ℕ) (u v : List Bool) :
    genFibSubst m l (u ++ v) = genFibSubst m l u ++ genFibSubst m l v := by
  simp [genFibSubst_def, _root_.List.flatMap_append]

private lemma genFibSubst_flatten_replicate (m l k : ℕ) (w : List Bool) :
    genFibSubst m l (_root_.List.replicate k w).flatten =
      (_root_.List.replicate k (genFibSubst m l w)).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp [_root_.List.replicate_succ, _root_.List.flatten_cons, ih]

/-- Count of `true` letters in `genFibSubst m l w`: `m * w.count true + w.count false`. -/
theorem count_true_genFibSubst (m l : ℕ) (w : List Bool) :
    (genFibSubst m l w).count true = m * w.count true + w.count false := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [ih, _root_.List.count_append, _root_.List.count_replicate] <;> ring

/-- Count of `false` letters in `genFibSubst m l w`: `l * w.count true`. -/
theorem count_false_genFibSubst (m l : ℕ) (w : List Bool) :
    (genFibSubst m l w).count false = l * w.count true := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [ih, _root_.List.count_append, _root_.List.count_replicate]
    ring

/-- Total length of `genFibSubst m l w`: `(m + l) * w.count true + w.count false`. -/
theorem length_genFibSubst (m l : ℕ) (w : List Bool) :
    (genFibSubst m l w).length = (m + l) * w.count true + w.count false := by
  rw [length_eq_count_true_add_count_false, count_true_genFibSubst, count_false_genFibSubst]
  ring

/-- The `n`-th finite generalised Fibonacci word, obtained by iterating `genFibSubst m l` starting
from `[false]`. -/
@[expose]
def genFibWord (m l : ℕ) : ℕ → List Bool
  | 0 => [false]
  | n + 1 => genFibSubst m l (genFibWord m l n)

/-- The `0`-th generalised Fibonacci word is `[false]`. -/
@[simp, grind =]
theorem genFibWord_zero (m l : ℕ) : genFibWord m l 0 = [false] :=
  rfl

/-- Successor step of `PaperLib.List.genFibWord`. -/
@[simp, grind =]
theorem genFibWord_succ (m l n : ℕ) :
    genFibWord m l (n + 1) = genFibSubst m l (genFibWord m l n) :=
  rfl

/-- The `1`-st generalised Fibonacci word is `[true]`. -/
theorem genFibWord_one (m l : ℕ) : genFibWord m l 1 = [true] :=
  rfl

/-- The `2`-nd generalised Fibonacci word is `replicate m true ++ replicate l false`. -/
theorem genFibWord_two (m l : ℕ) :
    genFibWord m l 2 = _root_.List.replicate m true ++ _root_.List.replicate l false := by
  simp [genFibWord_succ, genFibWord_zero]

/-- Concatenation recurrence for generalised Fibonacci words:
`genFibWord m l (n + 2) = (replicate m (genFibWord m l (n + 1))).flatten ++`
`(replicate l (genFibWord m l n)).flatten`. -/
theorem genFibWord_add_two (m l n : ℕ) :
    genFibWord m l (n + 2) =
      (_root_.List.replicate m (genFibWord m l (n + 1))).flatten ++
        (_root_.List.replicate l (genFibWord m l n)).flatten := by
  induction n with
  | zero =>
    rw [genFibWord_two, genFibWord_one, genFibWord_zero,
      _root_.List.flatten_replicate_singleton, _root_.List.flatten_replicate_singleton]
  | succ n ih =>
    calc
      genFibWord m l (n + 3) = genFibSubst m l (genFibWord m l (n + 2)) := rfl
      _ = genFibSubst m l
            ((_root_.List.replicate m (genFibWord m l (n + 1))).flatten ++
              (_root_.List.replicate l (genFibWord m l n)).flatten) := by rw [ih]
      _ = (_root_.List.replicate m (genFibWord m l (n + 2))).flatten ++
            (_root_.List.replicate l (genFibWord m l (n + 1))).flatten := by
        rw [genFibSubst_append, genFibSubst_flatten_replicate, genFibSubst_flatten_replicate]
        rfl

/-- Coupled recurrence for `true`-letter counts in `genFibWord m l`:
`a_{n+1} = m * a_n + b_n`. -/
theorem count_true_genFibWord_succ (m l n : ℕ) :
    (genFibWord m l (n + 1)).count true =
      m * (genFibWord m l n).count true + (genFibWord m l n).count false := by
  rw [genFibWord_succ, count_true_genFibSubst]

/-- Coupled recurrence for `false`-letter counts in `genFibWord m l`:
`b_{n+1} = l * a_n`. -/
theorem count_false_genFibWord_succ (m l n : ℕ) :
    (genFibWord m l (n + 1)).count false = l * (genFibWord m l n).count true := by
  rw [genFibWord_succ, count_false_genFibSubst]

/-- Second-order recurrence for `true`-letter counts in `genFibWord m l`:
`a_{n+2} = m * a_{n+1} + l * a_n`. -/
theorem count_true_genFibWord_add_two (m l n : ℕ) :
    (genFibWord m l (n + 2)).count true =
      m * (genFibWord m l (n + 1)).count true + l * (genFibWord m l n).count true := by
  rw [genFibWord_add_two, _root_.List.count_append, count_flatten_replicate,
    count_flatten_replicate]

/-- Second-order recurrence for `false`-letter counts in `genFibWord m l`:
`b_{n+2} = m * b_{n+1} + l * b_n`. -/
theorem count_false_genFibWord_add_two (m l n : ℕ) :
    (genFibWord m l (n + 2)).count false =
      m * (genFibWord m l (n + 1)).count false + l * (genFibWord m l n).count false := by
  rw [genFibWord_add_two, _root_.List.count_append, count_flatten_replicate,
    count_flatten_replicate]

end GenFibWord

end PaperLib.List

namespace PaperLib.Nat

section GenFibSeq

/-- The generalised Fibonacci numbers `F_n` satisfying `F_0 = 1`, `F_1 = 1`, and
`F_{n+2} = m * F_{n+1} + l * F_n`. -/
@[expose]
def genFib (m l : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => m * genFib m l (n + 1) + l * genFib m l n

/-- `PaperLib.Nat.genFib m l 0 = 1`. -/
@[simp, grind =]
theorem genFib_zero (m l : ℕ) : genFib m l 0 = 1 :=
  rfl

/-- `PaperLib.Nat.genFib m l 1 = 1`. -/
@[simp, grind =]
theorem genFib_one (m l : ℕ) : genFib m l 1 = 1 :=
  rfl

/-- Second-order recurrence for `PaperLib.Nat.genFib`: `F_{n+2} = m * F_{n+1} + l * F_n`. -/
theorem genFib_add_two (m l n : ℕ) :
    genFib m l (n + 2) = m * genFib m l (n + 1) + l * genFib m l n :=
  rfl

/-- Every generalised Fibonacci number `genFib m l n` is strictly positive whenever `1 ≤ m` or
`1 ≤ l`. -/
theorem genFib_pos {m l : ℕ} (hml : 1 ≤ m ∨ 1 ≤ l) (n : ℕ) : 0 < genFib m l n := by
  induction n using _root_.Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [genFib_add_two]
    rcases hml with hm | hl
    · exact _root_.Nat.add_pos_left (_root_.Nat.mul_pos hm ih1) _
    · exact _root_.Nat.add_pos_right _ (_root_.Nat.mul_pos hl ih0)

end GenFibSeq

end PaperLib.Nat

namespace PaperLib.List

section GenFibLength

/-- The length of the `n`-th generalised Fibonacci word equals `PaperLib.Nat.genFib m l n`. -/
theorem length_genFibWord (m l n : ℕ) :
    (PaperLib.List.genFibWord m l n).length = PaperLib.Nat.genFib m l n := by
  induction n using _root_.Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih0 ih1 =>
    rw [genFibWord_add_two, _root_.List.length_append, length_flatten_replicate,
      length_flatten_replicate, ih1, ih0, PaperLib.Nat.genFib_add_two]

/-- The sum of `true` and `false` letter counts in `genFibWord m l n` equals
`PaperLib.Nat.genFib m l n`. -/
theorem count_true_add_count_false_genFibWord (m l n : ℕ) :
    (genFibWord m l n).count true + (genFibWord m l n).count false =
      PaperLib.Nat.genFib m l n := by
  rw [← length_eq_count_true_add_count_false, length_genFibWord]

/-- Every generalised Fibonacci word `genFibWord m l n` is nonempty whenever `1 ≤ m` or
`1 ≤ l`. -/
theorem genFibWord_ne_nil {m l : ℕ} (hml : 1 ≤ m ∨ 1 ≤ l) (n : ℕ) :
    PaperLib.List.genFibWord m l n ≠ [] := by
  rw [← _root_.List.length_pos_iff_ne_nil, length_genFibWord]
  exact PaperLib.Nat.genFib_pos hml n

end GenFibLength

end PaperLib.List

namespace PaperLib.Nat

section GenFibAsymptotics

/-- Dominant characteristic root `σ_+(m, l) = (m + √(m^2 + 4l)) / 2` of the generalised Fibonacci
recurrence `F_{n+2} = m F_{n+1} + l F_n`. -/
@[expose]
noncomputable def genFibLimitRatio (m l : ℕ) : ℝ :=
  ((m : ℝ) + Real.sqrt ((m : ℝ) ^ 2 + 4 * (l : ℝ))) / 2

/-- Conjugate characteristic root `σ_-(m, l) = (m - √(m^2 + 4l)) / 2` of the generalised Fibonacci
recurrence `F_{n+2} = m F_{n+1} + l F_n`. -/
@[expose]
noncomputable def genFibConjRatio (m l : ℕ) : ℝ :=
  ((m : ℝ) - Real.sqrt ((m : ℝ) ^ 2 + 4 * (l : ℝ))) / 2

/-- Definitional expansion of `PaperLib.Nat.genFibLimitRatio`. -/
theorem genFibLimitRatio_def (m l : ℕ) :
    genFibLimitRatio m l = ((m : ℝ) + Real.sqrt ((m : ℝ) ^ 2 + 4 * (l : ℝ))) / 2 :=
  rfl

/-- Definitional expansion of `PaperLib.Nat.genFibConjRatio`. -/
theorem genFibConjRatio_def (m l : ℕ) :
    genFibConjRatio m l = ((m : ℝ) - Real.sqrt ((m : ℝ) ^ 2 + 4 * (l : ℝ))) / 2 :=
  rfl

/-- The dominant characteristic root satisfies `σ_+(m, l)^2 = m * σ_+(m, l) + l`. -/
theorem genFibLimitRatio_sq (m l : ℕ) :
    genFibLimitRatio m l ^ 2 = (m : ℝ) * genFibLimitRatio m l + (l : ℝ) := by
  rw [genFibLimitRatio_def]
  have hsq : Real.sqrt ((m : ℝ) ^ 2 + 4 * (l : ℝ)) ^ 2 = (m : ℝ) ^ 2 + 4 * (l : ℝ) :=
    Real.sq_sqrt (by positivity)
  linear_combination hsq / 4

/-- The conjugate characteristic root satisfies `σ_-(m, l)^2 = m * σ_-(m, l) + l`. -/
theorem genFibConjRatio_sq (m l : ℕ) :
    genFibConjRatio m l ^ 2 = (m : ℝ) * genFibConjRatio m l + (l : ℝ) := by
  rw [genFibConjRatio_def]
  have hsq : Real.sqrt ((m : ℝ) ^ 2 + 4 * (l : ℝ)) ^ 2 = (m : ℝ) ^ 2 + 4 * (l : ℝ) :=
    Real.sq_sqrt (by positivity)
  linear_combination hsq / 4

/-- Difference of the two characteristic roots equals `√(m^2 + 4l)`. -/
theorem genFibLimitRatio_sub_genFibConjRatio (m l : ℕ) :
    genFibLimitRatio m l - genFibConjRatio m l = Real.sqrt ((m : ℝ) ^ 2 + 4 * (l : ℝ)) := by
  rw [genFibLimitRatio_def, genFibConjRatio_def]
  ring

/-- When `1 ≤ l`, the dominant root strictly exceeds `m`: `(m : ℝ) < genFibLimitRatio m l`. -/
theorem lt_genFibLimitRatio {m l : ℕ} (hl : 1 ≤ l) : (m : ℝ) < genFibLimitRatio m l := by
  have hl' : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hlt : (m : ℝ) ^ 2 < (m : ℝ) ^ 2 + 4 * (l : ℝ) := by linarith
  have hsqrt : (m : ℝ) < Real.sqrt ((m : ℝ) ^ 2 + 4 * (l : ℝ)) :=
    Real.lt_sqrt_of_sq_lt hlt
  rw [genFibLimitRatio_def]
  linarith

/-- When `1 ≤ m` and `1 ≤ l`, the conjugate root is strictly smaller in absolute value than the
dominant root: `|genFibConjRatio m l| < genFibLimitRatio m l`. -/
theorem abs_genFibConjRatio_lt_genFibLimitRatio {m l : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ l) :
    |genFibConjRatio m l| < genFibLimitRatio m l := by
  have hl' : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlt : (m : ℝ) < Real.sqrt ((m : ℝ) ^ 2 + 4 * (l : ℝ)) :=
    Real.lt_sqrt_of_sq_lt (by linarith)
  have hneg : genFibConjRatio m l < 0 := by
    rw [genFibConjRatio_def]
    linarith
  rw [abs_of_neg hneg, genFibConjRatio_def, genFibLimitRatio_def]
  linarith

/-- Explicit Binet formula for `PaperLib.Nat.genFib m l n` whenever `1 ≤ m` or `1 ≤ l`. -/
theorem genFib_eq_binet {m l : ℕ} (hml : 1 ≤ m ∨ 1 ≤ l) (n : ℕ) :
    (genFib m l n : ℝ) =
      ((1 - genFibConjRatio m l) / Real.sqrt ((m : ℝ) ^ 2 + 4 * (l : ℝ))) *
          genFibLimitRatio m l ^ n +
        ((genFibLimitRatio m l - 1) / Real.sqrt ((m : ℝ) ^ 2 + 4 * (l : ℝ))) *
          genFibConjRatio m l ^ n := by
  set s : ℝ := Real.sqrt ((m : ℝ) ^ 2 + 4 * (l : ℝ))
  have hdisc_pos : 0 < (m : ℝ) ^ 2 + 4 * (l : ℝ) := by
    rcases hml with hm | hl
    · have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    · have hl' : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      nlinarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc_pos
  have hdiff : genFibLimitRatio m l - genFibConjRatio m l = s :=
    genFibLimitRatio_sub_genFibConjRatio m l
  induction n using _root_.Nat.twoStepInduction with
  | zero =>
    simp only [genFib_zero, _root_.Nat.cast_one, pow_zero, mul_one]
    field_simp [hs_pos.ne']
    linarith [hdiff]
  | one =>
    simp only [genFib_one, _root_.Nat.cast_one, pow_one]
    field_simp [hs_pos.ne']
    linarith [hdiff]
  | more k ih0 ih1 =>
    have hrec : (genFib m l (k + 2) : ℝ) =
        (m : ℝ) * (genFib m l (k + 1) : ℝ) + (l : ℝ) * (genFib m l k : ℝ) := by
      exact_mod_cast genFib_add_two m l k
    rw [hrec, ih1, ih0]
    have hsq1 : genFibLimitRatio m l ^ 2 = (m : ℝ) * genFibLimitRatio m l + (l : ℝ) :=
      genFibLimitRatio_sq m l
    have hsq2 : genFibConjRatio m l ^ 2 = (m : ℝ) * genFibConjRatio m l + (l : ℝ) :=
      genFibConjRatio_sq m l
    linear_combination
      -((1 - genFibConjRatio m l) / s) * genFibLimitRatio m l ^ k * hsq1 -
        ((genFibLimitRatio m l - 1) / s) * genFibConjRatio m l ^ k * hsq2

/-- When `1 ≤ m` and `1 ≤ l`, the consecutive ratio `genFib m l (n + 1) / genFib m l n` converges
to `genFibLimitRatio m l = (m + √(m^2 + 4l)) / 2`. -/
theorem tendsto_genFib_div_atTop {m l : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ l) :
    Filter.Tendsto (fun n ↦ (genFib m l (n + 1) : ℝ) / (genFib m l n : ℝ))
      Filter.atTop (nhds (genFibLimitRatio m l)) := by
  set σ₁ : ℝ := genFibLimitRatio m l
  set σ₂ : ℝ := genFibConjRatio m l
  set s : ℝ := Real.sqrt ((m : ℝ) ^ 2 + 4 * (l : ℝ))
  set α : ℝ := (1 - σ₂) / s
  set β : ℝ := (σ₁ - 1) / s
  set r : ℝ := σ₂ / σ₁
  have hσ₁_pos : 0 < σ₁ := lt_of_le_of_lt (_root_.Nat.cast_nonneg m) (lt_genFibLimitRatio hl)
  have hlt_abs : |σ₂| < σ₁ := abs_genFibConjRatio_lt_genFibLimitRatio hm hl
  have hr_abs : |r| < 1 := by
    rw [show r = σ₂ / σ₁ from rfl, abs_div, abs_of_pos hσ₁_pos]
    exact (div_lt_one hσ₁_pos).mpr hlt_abs
  have hr_tendsto : Filter.Tendsto (fun n ↦ r ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_iff.mpr hr_abs
  have hl' : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hsqrt_gt : (m : ℝ) < s := Real.lt_sqrt_of_sq_lt (by linarith)
  have hs_pos : 0 < s := lt_of_le_of_lt (_root_.Nat.cast_nonneg m) hsqrt_gt
  have hσ₂_neg : σ₂ < 0 := by
    rw [show σ₂ = genFibConjRatio m l from rfl, genFibConjRatio_def]
    linarith
  have hα_pos : 0 < α := _root_.div_pos (sub_pos.mpr (hσ₂_neg.trans zero_lt_one)) hs_pos
  have hnum : Filter.Tendsto (fun n ↦ α + β * r ^ (n + 1)) Filter.atTop (nhds α) := by
    simpa [mul_zero, add_zero] using
      ((hr_tendsto.comp (Filter.tendsto_add_atTop_nat 1)).const_mul β).const_add α
  have hden : Filter.Tendsto (fun n ↦ α + β * r ^ n) Filter.atTop (nhds α) := by
    simpa [mul_zero, add_zero] using (hr_tendsto.const_mul β).const_add α
  have hquot :
      Filter.Tendsto (fun n ↦ σ₁ * ((α + β * r ^ (n + 1)) / (α + β * r ^ n)))
        Filter.atTop (nhds σ₁) := by
    simpa [div_self hα_pos.ne', mul_one] using (hnum.div hden hα_pos.ne').const_mul σ₁
  refine hquot.congr fun n ↦ ?_
  have hbinet : ∀ k : ℕ, (genFib m l k : ℝ) = σ₁ ^ k * (α + β * r ^ k) := fun k ↦ by
    rw [genFib_eq_binet (Or.inl hm) k]
    have hpow : σ₁ ^ k ≠ 0 := pow_ne_zero k hσ₁_pos.ne'
    change α * σ₁ ^ k + β * σ₂ ^ k = σ₁ ^ k * (α + β * r ^ k)
    dsimp only [r]; rw [div_pow]; field_simp [hpow]
  have hgen_pos : (0 : ℝ) < (genFib m l n : ℝ) := by exact_mod_cast genFib_pos (Or.inl hm) n
  have hden_ne : α + β * r ^ n ≠ 0 := fun hzero ↦ by
    rw [hbinet n, hzero, mul_zero] at hgen_pos; exact lt_irrefl 0 hgen_pos
  have hpow_ne : σ₁ ^ n ≠ 0 := pow_ne_zero n hσ₁_pos.ne'
  rw [hbinet (n + 1), hbinet n, show σ₁ ^ (n + 1) = σ₁ * σ₁ ^ n by ring]
  field_simp [hpow_ne, hden_ne]

end GenFibAsymptotics

end PaperLib.Nat

/-! ### 2. Contravariant `SL(2, R)` Transfer Realization and Coupled Kolář–Ali Trace Map -/

namespace PaperLib.Matrix.SpecialLinearGroup

open _root_.Matrix
open scoped MatrixGroups

section TransferWord

variable {R : Type*} [CommRing R]

/-- Contravariant matrix realization of a binary word `w : List Bool` (`true` = `A`, `false` = `B`)
in `SL(2, R)`: `evalTransferWord T_A T_B (w₁ ⋯ w_r) = Φ(w_r) ⋯ Φ(w₁)`. -/
@[expose]
def evalTransferWord (T_A T_B : SL(2, R)) (w : List Bool) : SL(2, R) :=
  (w.reverse.map fun b ↦ if b then T_A else T_B).prod

/-- Definitional expansion of `PaperLib.Matrix.SpecialLinearGroup.evalTransferWord`. -/
theorem evalTransferWord_def (T_A T_B : SL(2, R)) (w : List Bool) :
    evalTransferWord T_A T_B w = (w.reverse.map fun b ↦ if b then T_A else T_B).prod :=
  rfl

/-- The empty word evaluates to the identity matrix in `SL(2, R)`. -/
@[simp, grind =]
theorem evalTransferWord_nil (T_A T_B : SL(2, R)) : evalTransferWord T_A T_B [] = 1 := rfl

/-- The singleton word `[true]` evaluates to `T_A`. -/
@[simp, grind =]
theorem evalTransferWord_singleton_true (T_A T_B : SL(2, R)) :
    evalTransferWord T_A T_B [true] = T_A := by simp [evalTransferWord_def]

/-- The singleton word `[false]` evaluates to `T_B`. -/
@[simp, grind =]
theorem evalTransferWord_singleton_false (T_A T_B : SL(2, R)) :
    evalTransferWord T_A T_B [false] = T_B := by simp [evalTransferWord_def]

/-- Contravariant multiplicativity of `evalTransferWord`:
`evalTransferWord T_A T_B (u ++ v) = evalTransferWord T_A T_B v * evalTransferWord T_A T_B u`. -/
@[simp, grind =]
theorem evalTransferWord_append (T_A T_B : SL(2, R)) (u v : List Bool) :
    evalTransferWord T_A T_B (u ++ v) =
      evalTransferWord T_A T_B v * evalTransferWord T_A T_B u := by
  simp [evalTransferWord_def, _root_.List.reverse_append, _root_.List.map_append,
    _root_.List.prod_append]

/-- Evaluation of a flattened repetition of `k` copies of `w` equals the `k`-th power of
`evalTransferWord T_A T_B w`. -/
theorem evalTransferWord_replicate (T_A T_B : SL(2, R)) (k : ℕ) (w : List Bool) :
    evalTransferWord T_A T_B (_root_.List.replicate k w).flatten =
      evalTransferWord T_A T_B w ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [_root_.List.replicate_succ, _root_.List.flatten_cons, evalTransferWord_append, ih,
      pow_succ]

/-- The `n`-th generalised Fibonacci transfer matrix `evalTransferWord T_A T_B (genFibWord m l n)`
in `SL(2, R)`. -/
@[expose]
def genFibTransfer (m l : ℕ) (T_A T_B : SL(2, R)) (n : ℕ) : SL(2, R) :=
  evalTransferWord T_A T_B (PaperLib.List.genFibWord m l n)

/-- Definitional expansion of `PaperLib.Matrix.SpecialLinearGroup.genFibTransfer`. -/
theorem genFibTransfer_def (m l : ℕ) (T_A T_B : SL(2, R)) (n : ℕ) :
    genFibTransfer m l T_A T_B n = evalTransferWord T_A T_B (PaperLib.List.genFibWord m l n) :=
  rfl

/-- `genFibTransfer m l T_A T_B 0 = T_B`. -/
@[simp, grind =]
theorem genFibTransfer_zero (m l : ℕ) (T_A T_B : SL(2, R)) :
    genFibTransfer m l T_A T_B 0 = T_B := by
  simp [genFibTransfer_def]

/-- `genFibTransfer m l T_A T_B 1 = T_A`. -/
@[simp, grind =]
theorem genFibTransfer_one (m l : ℕ) (T_A T_B : SL(2, R)) :
    genFibTransfer m l T_A T_B 1 = T_A := by
  rw [genFibTransfer_def, PaperLib.List.genFibWord_one, evalTransferWord_singleton_true]

/-- Contravariant matrix recurrence `T_{n+2} = T_n^l * T_{n+1}^m`. -/
theorem genFibTransfer_add_two (m l : ℕ) (T_A T_B : SL(2, R)) (n : ℕ) :
    genFibTransfer m l T_A T_B (n + 2) =
      genFibTransfer m l T_A T_B n ^ l * genFibTransfer m l T_A T_B (n + 1) ^ m := by
  rw [genFibTransfer_def, PaperLib.List.genFibWord_add_two, evalTransferWord_append,
    evalTransferWord_replicate, evalTransferWord_replicate, ← genFibTransfer_def,
    ← genFibTransfer_def]

/-- The main trace sequence `x_n = tr(T_n)` of the generalised Fibonacci transfer matrices. -/
@[expose]
def genFibTrace (m l : ℕ) (T_A T_B : SL(2, R)) (n : ℕ) : R :=
  (genFibTransfer m l T_A T_B n : _root_.Matrix (Fin 2) (Fin 2) R).trace

/-- Definitional expansion of `PaperLib.Matrix.SpecialLinearGroup.genFibTrace`. -/
theorem genFibTrace_def (m l : ℕ) (T_A T_B : SL(2, R)) (n : ℕ) :
    genFibTrace m l T_A T_B n =
      (genFibTransfer m l T_A T_B n : _root_.Matrix (Fin 2) (Fin 2) R).trace :=
  rfl

/-- `genFibTrace m l T_A T_B 0 = tr(T_B)`. -/
@[simp, grind =]
theorem genFibTrace_zero (m l : ℕ) (T_A T_B : SL(2, R)) :
    genFibTrace m l T_A T_B 0 = (T_B : _root_.Matrix (Fin 2) (Fin 2) R).trace := by
  simp [genFibTrace_def]

/-- `genFibTrace m l T_A T_B 1 = tr(T_A)`. -/
@[simp, grind =]
theorem genFibTrace_one (m l : ℕ) (T_A T_B : SL(2, R)) :
    genFibTrace m l T_A T_B 1 = (T_A : _root_.Matrix (Fin 2) (Fin 2) R).trace := by
  simp [genFibTrace_def]

/-- The auxiliary trace sequence `t_n = tr(T_{n-2} * T_{n-1})`. Intended for `2 ≤ n`; values at
`n < 2` are totalized defaults and unused in the coupled trace map. -/
@[expose]
def genFibAuxTrace (m l : ℕ) (T_A T_B : SL(2, R)) (n : ℕ) : R :=
  ((genFibTransfer m l T_A T_B (n - 2) *
      genFibTransfer m l T_A T_B (n - 1) : SL(2, R)) : _root_.Matrix (Fin 2) (Fin 2) R).trace

/-- Definitional expansion of `PaperLib.Matrix.SpecialLinearGroup.genFibAuxTrace`. -/
theorem genFibAuxTrace_def (m l : ℕ) (T_A T_B : SL(2, R)) (n : ℕ) :
    genFibAuxTrace m l T_A T_B n =
      ((genFibTransfer m l T_A T_B (n - 2) *
          genFibTransfer m l T_A T_B (n - 1) : SL(2, R)) :
        _root_.Matrix (Fin 2) (Fin 2) R).trace :=
  rfl

/-- Explicit un-truncated formula for `genFibAuxTrace` at `n + 2`: `tr(T_n * T_{n+1})`. -/
theorem genFibAuxTrace_add_two (m l : ℕ) (T_A T_B : SL(2, R)) (n : ℕ) :
    genFibAuxTrace m l T_A T_B (n + 2) =
      ((genFibTransfer m l T_A T_B n *
          genFibTransfer m l T_A T_B (n + 1) : SL(2, R)) :
        _root_.Matrix (Fin 2) (Fin 2) R).trace :=
  rfl

/-- `genFibAuxTrace m l T_A T_B 2 = tr(T_B * T_A)`. -/
@[simp, grind =]
theorem genFibAuxTrace_two (m l : ℕ) (T_A T_B : SL(2, R)) :
    genFibAuxTrace m l T_A T_B 2 =
      ((T_B * T_A : SL(2, R)) : _root_.Matrix (Fin 2) (Fin 2) R).trace := by
  rw [genFibAuxTrace_add_two m l T_A T_B 0, genFibTransfer_zero, genFibTransfer_one]

end TransferWord

section CoupledTraceMap

variable {R : Type*} [CommRing R]

/-- **Coupled Kolář–Ali trace map (first equation)**: for all `m l n : ℕ`,
`x_{n+2} = S_{m-1}(x_{n+1}) * (S_{l-1}(x_n) * t_{n+2} - S_{l-2}(x_n) * x_{n+1})`
`- S_{m-2}(x_{n+1}) * (S_l(x_n) - S_{l-2}(x_n))`. -/
theorem genFibTrace_add_two (m l : ℕ) (T_A T_B : SL(2, R)) (n : ℕ) :
    genFibTrace m l T_A T_B (n + 2) =
      (Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval (genFibTrace m l T_A T_B (n + 1)) *
          ((Polynomial.Chebyshev.S R ((l : ℤ) - 1)).eval (genFibTrace m l T_A T_B n) *
              genFibAuxTrace m l T_A T_B (n + 2) -
            (Polynomial.Chebyshev.S R ((l : ℤ) - 2)).eval (genFibTrace m l T_A T_B n) *
              genFibTrace m l T_A T_B (n + 1)) -
        (Polynomial.Chebyshev.S R ((m : ℤ) - 2)).eval (genFibTrace m l T_A T_B (n + 1)) *
          ((Polynomial.Chebyshev.S R (l : ℤ)).eval (genFibTrace m l T_A T_B n) -
            (Polynomial.Chebyshev.S R ((l : ℤ) - 2)).eval (genFibTrace m l T_A T_B n)) := by
  rw [genFibTrace_def, genFibTransfer_add_two,
    PaperLib.Matrix.SpecialLinearGroup.trace_pow_mul_pow_eq,
    ← genFibTrace_def, ← genFibTrace_def, ← genFibAuxTrace_add_two]

/-- **Coupled Kolář–Ali trace map (second equation)**: for all `m l n : ℕ`,
`t_{n+3} = S_m(x_{n+1}) * (S_{l-1}(x_n) * t_{n+2} - S_{l-2}(x_n) * x_{n+1})`
`- S_{m-1}(x_{n+1}) * (S_l(x_n) - S_{l-2}(x_n))`. -/
theorem genFibAuxTrace_add_three (m l : ℕ) (T_A T_B : SL(2, R)) (n : ℕ) :
    genFibAuxTrace m l T_A T_B (n + 3) =
      (Polynomial.Chebyshev.S R (m : ℤ)).eval (genFibTrace m l T_A T_B (n + 1)) *
          ((Polynomial.Chebyshev.S R ((l : ℤ) - 1)).eval (genFibTrace m l T_A T_B n) *
              genFibAuxTrace m l T_A T_B (n + 2) -
            (Polynomial.Chebyshev.S R ((l : ℤ) - 2)).eval (genFibTrace m l T_A T_B n) *
              genFibTrace m l T_A T_B (n + 1)) -
        (Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval (genFibTrace m l T_A T_B (n + 1)) *
          ((Polynomial.Chebyshev.S R (l : ℤ)).eval (genFibTrace m l T_A T_B n) -
            (Polynomial.Chebyshev.S R ((l : ℤ) - 2)).eval (genFibTrace m l T_A T_B n)) := by
  have hcyc :
      genFibAuxTrace m l T_A T_B (n + 3) =
        ((genFibTransfer m l T_A T_B n ^ l *
            genFibTransfer m l T_A T_B (n + 1) ^ (m + 1) : SL(2, R)) :
          _root_.Matrix (Fin 2) (Fin 2) R).trace := by
    rw [show n + 3 = (n + 1) + 2 by ring, genFibAuxTrace_add_two, genFibTransfer_add_two,
      _root_.Matrix.SpecialLinearGroup.coe_mul, _root_.Matrix.trace_mul_comm,
      ← _root_.Matrix.SpecialLinearGroup.coe_mul, mul_assoc, ← pow_succ]
  rw [hcyc, PaperLib.Matrix.SpecialLinearGroup.trace_pow_mul_pow_succ_eq, ← genFibTrace_def,
    ← genFibTrace_def, ← genFibAuxTrace_add_two]

/-- **Precious means (`l = 1`), first trace equation**:
`x_{n+2} = S_{m-1}(x_{n+1}) * t_{n+2} - S_{m-2}(x_{n+1}) * x_n`. -/
theorem genFibTrace_precious_add_two (m : ℕ) (T_A T_B : SL(2, R)) (n : ℕ) :
    genFibTrace m 1 T_A T_B (n + 2) =
      (Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval (genFibTrace m 1 T_A T_B (n + 1)) *
          genFibAuxTrace m 1 T_A T_B (n + 2) -
        (Polynomial.Chebyshev.S R ((m : ℤ) - 2)).eval (genFibTrace m 1 T_A T_B (n + 1)) *
          genFibTrace m 1 T_A T_B n := by
  have h := genFibTrace_add_two m 1 T_A T_B n
  simpa using h

/-- **Precious means (`l = 1`), second trace equation**:
`t_{n+3} = S_m(x_{n+1}) * t_{n+2} - S_{m-1}(x_{n+1}) * x_n`. -/
theorem genFibAuxTrace_precious_add_three (m : ℕ) (T_A T_B : SL(2, R)) (n : ℕ) :
    genFibAuxTrace m 1 T_A T_B (n + 3) =
      (Polynomial.Chebyshev.S R (m : ℤ)).eval (genFibTrace m 1 T_A T_B (n + 1)) *
          genFibAuxTrace m 1 T_A T_B (n + 2) -
        (Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval (genFibTrace m 1 T_A T_B (n + 1)) *
          genFibTrace m 1 T_A T_B n := by
  have h := genFibAuxTrace_add_three m 1 T_A T_B n
  simpa using h

/-- **Precious means (`l = 1`), rearranged auxiliary trace identity**:
`t_{n+3} = x_{n+1} * x_{n+2} + S_{m-3}(x_{n+1}) * x_n - S_{m-2}(x_{n+1}) * t_{n+2}`. -/
theorem genFibAuxTrace_precious_add_three_eq (m : ℕ) (T_A T_B : SL(2, R)) (n : ℕ) :
    genFibAuxTrace m 1 T_A T_B (n + 3) =
      genFibTrace m 1 T_A T_B (n + 1) * genFibTrace m 1 T_A T_B (n + 2) +
        (Polynomial.Chebyshev.S R ((m : ℤ) - 3)).eval (genFibTrace m 1 T_A T_B (n + 1)) *
          genFibTrace m 1 T_A T_B n -
        (Polynomial.Chebyshev.S R ((m : ℤ) - 2)).eval (genFibTrace m 1 T_A T_B (n + 1)) *
          genFibAuxTrace m 1 T_A T_B (n + 2) := by
  set y : R := genFibTrace m 1 T_A T_B (n + 1)
  have h1 := genFibTrace_precious_add_two m T_A T_B n
  have h2 := genFibAuxTrace_precious_add_three m T_A T_B n
  have hS1 :
      (Polynomial.Chebyshev.S R (m : ℤ)).eval y =
        y * (Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval y -
          (Polynomial.Chebyshev.S R ((m : ℤ) - 2)).eval y := by
    have h := congrArg (Polynomial.eval y) (Polynomial.Chebyshev.S_eq R (m : ℤ))
    simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X] using h
  have hS2 :
      (Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval y =
        y * (Polynomial.Chebyshev.S R ((m : ℤ) - 2)).eval y -
          (Polynomial.Chebyshev.S R ((m : ℤ) - 3)).eval y := by
    have h := congrArg (Polynomial.eval y) (Polynomial.Chebyshev.S_eq R ((m : ℤ) - 1))
    rw [show (m : ℤ) - 1 - 1 = (m : ℤ) - 2 by ring,
      show (m : ℤ) - 1 - 2 = (m : ℤ) - 3 by ring] at h
    simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X] using h
  linear_combination h2 - y * h1 + genFibAuxTrace m 1 T_A T_B (n + 2) * hS1 -
    genFibTrace m 1 T_A T_B n * hS2

/-- **Silver mean (`m = 2, l = 1`), first trace equation**:
`x_{n+2} = x_{n+1} * t_{n+2} - x_n`. -/
theorem genFibTrace_silver_add_two (T_A T_B : SL(2, R)) (n : ℕ) :
    genFibTrace 2 1 T_A T_B (n + 2) =
      genFibTrace 2 1 T_A T_B (n + 1) * genFibAuxTrace 2 1 T_A T_B (n + 2) -
        genFibTrace 2 1 T_A T_B n := by
  have h := genFibTrace_precious_add_two 2 T_A T_B n
  norm_num at h
  exact h

/-- **Silver mean (`m = 2, l = 1`), second trace equation**:
`t_{n+3} = x_{n+2} * x_{n+1} - t_{n+2}`. -/
theorem genFibAuxTrace_silver_add_three (T_A T_B : SL(2, R)) (n : ℕ) :
    genFibAuxTrace 2 1 T_A T_B (n + 3) =
      genFibTrace 2 1 T_A T_B (n + 2) * genFibTrace 2 1 T_A T_B (n + 1) -
        genFibAuxTrace 2 1 T_A T_B (n + 2) := by
  have h := genFibAuxTrace_precious_add_three_eq 2 T_A T_B n
  norm_num at h
  linear_combination h

/-- **Golden mean (`m = 1, l = 1`), auxiliary trace collapse**:
`genFibAuxTrace 1 1 T_A T_B (n + 2) = genFibTrace 1 1 T_A T_B (n + 2)`. -/
theorem genFibAuxTrace_golden_eq_trace (T_A T_B : SL(2, R)) (n : ℕ) :
    genFibAuxTrace 1 1 T_A T_B (n + 2) = genFibTrace 1 1 T_A T_B (n + 2) := by
  rw [genFibAuxTrace_add_two, genFibTrace_def, genFibTransfer_add_two, pow_one, pow_one]

/-- **Golden mean (`m = 1, l = 1`), scalar trace recurrence**:
`x_{n+3} = x_{n+2} * x_{n+1} - x_n`. -/
theorem genFibTrace_golden_add_three (T_A T_B : SL(2, R)) (n : ℕ) :
    genFibTrace 1 1 T_A T_B (n + 3) =
      genFibTrace 1 1 T_A T_B (n + 2) * genFibTrace 1 1 T_A T_B (n + 1) -
        genFibTrace 1 1 T_A T_B n := by
  have h := genFibAuxTrace_precious_add_three 1 T_A T_B n
  rw [genFibAuxTrace_golden_eq_trace T_A T_B (n + 1),
    genFibAuxTrace_golden_eq_trace T_A T_B n] at h
  norm_num at h
  linear_combination h

/-- **Metal means (`m = 1`), decoupled scalar trace recurrence**:
`x_{n+3} = S_{l-1}(x_{n+1}) * (x_{n+2} * x_{n+1} - S_l(x_n) + S_{l-2}(x_n)) -`
`x_{n+2} * S_{l-2}(x_{n+1})`. -/
theorem genFibTrace_metal_add_three (l : ℕ) (T_A T_B : SL(2, R)) (n : ℕ) :
    genFibTrace 1 l T_A T_B (n + 3) =
      (Polynomial.Chebyshev.S R ((l : ℤ) - 1)).eval (genFibTrace 1 l T_A T_B (n + 1)) *
          (genFibTrace 1 l T_A T_B (n + 2) * genFibTrace 1 l T_A T_B (n + 1) -
            (Polynomial.Chebyshev.S R (l : ℤ)).eval (genFibTrace 1 l T_A T_B n) +
            (Polynomial.Chebyshev.S R ((l : ℤ) - 2)).eval (genFibTrace 1 l T_A T_B n)) -
        genFibTrace 1 l T_A T_B (n + 2) *
          (Polynomial.Chebyshev.S R ((l : ℤ) - 2)).eval (genFibTrace 1 l T_A T_B (n + 1)) := by
  have h1 := genFibTrace_add_two 1 l T_A T_B n
  have h2 := genFibAuxTrace_add_three 1 l T_A T_B n
  have h3 := genFibTrace_add_two 1 l T_A T_B (n + 1)
  norm_num at h1 h2 h3
  linear_combination h3 +
    (Polynomial.Chebyshev.S R ((l : ℤ) - 1)).eval (genFibTrace 1 l T_A T_B (n + 1)) *
      (h2 - genFibTrace 1 l T_A T_B (n + 1) * h1)

end CoupledTraceMap

section ConcreteWitnesses

/-- Concrete non-commuting `SL(2, ℤ)` witness for the silver mean (`m = 2, l = 1`), verifying
both `genFibTransfer` and the coupled trace sequence `genFibTrace` / `genFibAuxTrace`. -/
private theorem sl2_silver_trace_witness :
    ∃ T_A T_B : SL(2, ℤ),
      T_A * T_B ≠ T_B * T_A ∧
      genFibTransfer 2 1 T_A T_B 2 = T_B * T_A ^ 2 ∧
      (genFibTransfer 2 1 T_A T_B 2 : _root_.Matrix (Fin 2) (Fin 2) ℤ) =
        _root_.Matrix.of ![![21, 13], ![8, 5]] ∧
      genFibTrace 2 1 T_A T_B 0 = 4 ∧
      genFibTrace 2 1 T_A T_B 1 = 3 ∧
      genFibAuxTrace 2 1 T_A T_B 2 = 10 ∧
      genFibTrace 2 1 T_A T_B 2 = 26 ∧
      genFibAuxTrace 2 1 T_A T_B 3 = 68 ∧
      genFibTrace 2 1 T_A T_B 3 = 1765 := by
  let MA : _root_.Matrix (Fin 2) (Fin 2) ℤ := _root_.Matrix.of ![![2, 1], ![1, 1]]
  let MB : _root_.Matrix (Fin 2) (Fin 2) ℤ := _root_.Matrix.of ![![3, 2], ![1, 1]]
  let T_A : SL(2, ℤ) := ⟨MA, by decide⟩
  let T_B : SL(2, ℤ) := ⟨MB, by decide⟩
  have htr0 : genFibTrace 2 1 T_A T_B 0 = 4 := by rw [genFibTrace_zero]; decide
  have htr1 : genFibTrace 2 1 T_A T_B 1 = 3 := by rw [genFibTrace_one]; decide
  have haux2 : genFibAuxTrace 2 1 T_A T_B 2 = 10 := by rw [genFibAuxTrace_two]; decide
  have hT2 : genFibTransfer 2 1 T_A T_B 2 = T_B * T_A ^ 2 := by
    rw [genFibTransfer_add_two 2 1 T_A T_B 0, genFibTransfer_zero, genFibTransfer_one, pow_one]
  have htr2 : genFibTrace 2 1 T_A T_B 2 = 26 := by
    rw [genFibTrace_silver_add_two, htr1, haux2, htr0]; norm_num
  have haux3 : genFibAuxTrace 2 1 T_A T_B 3 = 68 := by
    rw [genFibAuxTrace_silver_add_three T_A T_B 0, htr2, htr1, haux2]; norm_num
  have htr3 : genFibTrace 2 1 T_A T_B 3 = 1765 := by
    rw [genFibTrace_silver_add_two T_A T_B 1, htr2, haux3, htr1]; norm_num
  refine ⟨T_A, T_B, ?_, hT2, ?_, htr0, htr1, haux2, htr2, haux3, htr3⟩
  · intro h; exact absurd (congrArg (fun g : SL(2, ℤ) ↦ g 0 0) h) (by decide)
  · rw [hT2]; ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Concrete non-commuting `SL(2, ℤ)` witness for the `m = 1, l = 2` metal mean, verifying both
`genFibTransfer` and the decoupled trace recurrence `genFibTrace`. -/
private theorem sl2_metal_trace_witness :
    ∃ T_A T_B : SL(2, ℤ),
      T_A * T_B ≠ T_B * T_A ∧
      genFibTransfer 1 2 T_A T_B 2 = T_B ^ 2 * T_A ∧
      (genFibTransfer 1 2 T_A T_B 2 : _root_.Matrix (Fin 2) (Fin 2) ℤ) =
        _root_.Matrix.of ![![30, 19], ![11, 7]] ∧
      genFibTrace 1 2 T_A T_B 2 = 37 ∧
      genFibTrace 1 2 T_A T_B 3 = 254 := by
  let MA : _root_.Matrix (Fin 2) (Fin 2) ℤ := _root_.Matrix.of ![![2, 1], ![1, 1]]
  let MB : _root_.Matrix (Fin 2) (Fin 2) ℤ := _root_.Matrix.of ![![3, 2], ![1, 1]]
  let T_A : SL(2, ℤ) := ⟨MA, by decide⟩
  let T_B : SL(2, ℤ) := ⟨MB, by decide⟩
  have htr0 : genFibTrace 1 2 T_A T_B 0 = 4 := by rw [genFibTrace_zero]; decide
  have htr1 : genFibTrace 1 2 T_A T_B 1 = 3 := by rw [genFibTrace_one]; decide
  have haux2 : genFibAuxTrace 1 2 T_A T_B 2 = 10 := by rw [genFibAuxTrace_two]; decide
  have hT2 : genFibTransfer 1 2 T_A T_B 2 = T_B ^ 2 * T_A := by
    rw [genFibTransfer_add_two 1 2 T_A T_B 0, genFibTransfer_zero, genFibTransfer_one, pow_one]
  have htr2 : genFibTrace 1 2 T_A T_B 2 = 37 := by
    have h := genFibTrace_add_two 1 2 T_A T_B 0
    rw [htr0, htr1, haux2] at h; norm_num [Polynomial.Chebyshev.S_two] at h; exact h
  have htr3 : genFibTrace 1 2 T_A T_B 3 = 254 := by
    have h := genFibTrace_metal_add_three 2 T_A T_B 0
    rw [htr0, htr1, htr2] at h; norm_num [Polynomial.Chebyshev.S_two] at h; exact h
  refine ⟨T_A, T_B, ?_, hT2, ?_, htr2, htr3⟩
  · intro h; exact absurd (congrArg (fun g : SL(2, ℤ) ↦ g 0 0) h) (by decide)
  · rw [hT2]; ext i j; fin_cases i <;> fin_cases j <;> decide

end ConcreteWitnesses

end PaperLib.Matrix.SpecialLinearGroup
