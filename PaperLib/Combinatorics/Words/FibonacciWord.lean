module

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.IntervalCases

/-!
# The Infinite Fibonacci Word

This module develops the binary Fibonacci substitution morphism `0 ↦ 01`, `1 ↦ 0` (encoded on
`Bool` as `false ↦ [false, true]`, `true ↦ [false]`), the sequence of finite Fibonacci words
obtained by iterating the substitution from `[false]`, and their unique right-infinite limit
`List.fibonacciWord : ℕ → Bool`, starting `0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, ...`.

We establish the concatenation recurrence, exact lengths and letter counts in terms of `Nat.fib`,
prefix monotonicity, absence of adjacent `true` letters, the sharp uniform discrepancy bound
bounded by `1`, exact asymptotic density `1 - 1 / φ = (3 - √5) / 2` of `true` letters,
irrationality of this limiting density, and consequent eventual aperiodicity of the Fibonacci word.

## Main declarations

- `List.fibonacciSubst`: the Fibonacci substitution morphism on `List Bool`.
- `List.fibonacciWordIter`: the `n`-th finite Fibonacci word starting from `[false]`, satisfying
  `List.fibonacciWordIter_add_two`, `List.length_fibonacciWordIter`,
  `List.count_true_fibonacciWordIter`, `List.count_false_fibonacciWordIter`,
  `List.fibonacciWordIter_prefix_succ`, `List.fibonacciWordIter_prefix_of_le`, and
  `List.fibonacciWordIter_no_adj_true`.
- `List.fibonacciWord`: the infinite Fibonacci word `ℕ → Bool`, with prefix agreement
  `List.fibonacciWord_eq_getElem` and `List.ofFn_fibonacciWord_eq_iter`, initial values
  `List.fibonacciWord_zero` through `List.fibonacciWord_four`, avoidance of adjacent `true`s
  `List.fibonacciWord_no_adj_true`, and the substitution fixed-point identity
  `List.fibonacciSubst_ofFn_fibonacciWord`.
- `List.abs_card_filter_fibonacciWord_sub_le_one`, `List.tendsto_fibonacciWord_density`,
  `List.one_sub_inv_goldenRatio_eq`, `List.irrational_one_sub_inv_goldenRatio`, and
  `List.fibonacciWord_not_eventually_periodic`: sharp discrepancy, exact limiting density of
  `true` letters, irrationality of `1 - 1 / Real.goldenRatio`, and non-eventual-periodicity.

## References

* Jorge Almeida, Ondřej Klíma, *Binary patterns in the Prouhet-Thue-Morse sequence*,
  arXiv:1904.07137 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace List

section FibonacciMorphism

/-- The Fibonacci substitution morphism on binary words (`false ↦ [false, true]`,
`true ↦ [false]`). -/
def fibonacciSubst (ω : List Bool) : List Bool :=
  ω.flatMap fun b ↦ if b then [false] else [false, true]

/-- Definitional unfolding of `fibonacciSubst`. -/
lemma fibonacciSubst_def (ω : List Bool) :
    fibonacciSubst ω = ω.flatMap fun b ↦ if b then [false] else [false, true] :=
  rfl

/-- The Fibonacci substitution maps the empty word to the empty word. -/
@[simp]
lemma fibonacciSubst_nil : fibonacciSubst [] = [] :=
  rfl

/-- Action of the Fibonacci substitution on a cons cell. -/
@[simp]
lemma fibonacciSubst_cons (b : Bool) (ω : List Bool) :
    fibonacciSubst (b :: ω) = (if b then [false] else [false, true]) ++ fibonacciSubst ω :=
  rfl

/-- The Fibonacci substitution is a monoid homomorphism with respect to concatenation. -/
@[simp]
lemma fibonacciSubst_append (ω₁ ω₂ : List Bool) :
    fibonacciSubst (ω₁ ++ ω₂) = fibonacciSubst ω₁ ++ fibonacciSubst ω₂ := by
  simp [fibonacciSubst_def, List.flatMap_append]

/-- The number of `true` letters in `fibonacciSubst ω` equals the number of `false` letters
in `ω`. -/
theorem count_true_fibonacciSubst (ω : List Bool) :
    (fibonacciSubst ω).count true = ω.count false := by
  induction ω with
  | nil => rfl
  | cons b ω ih =>
    cases b <;> simp [ih]

/-- The number of `false` letters in `fibonacciSubst ω` equals the length of `ω`. -/
theorem count_false_fibonacciSubst (ω : List Bool) :
    (fibonacciSubst ω).count false = ω.length := by
  induction ω with
  | nil => rfl
  | cons b ω ih =>
    cases b <;> simp [ih]

/-- The length of `fibonacciSubst ω` equals `ω.length + ω.count false`. -/
theorem length_fibonacciSubst (ω : List Bool) :
    (fibonacciSubst ω).length = ω.length + ω.count false := by
  induction ω with
  | nil => rfl
  | cons b ω ih =>
    cases b <;> simp [ih] <;> omega

/-- The Fibonacci substitution morphism preserves the prefix relation. -/
theorem fibonacciSubst_prefix_of_prefix {ω₁ ω₂ : List Bool} (h : ω₁ <+: ω₂) :
    fibonacciSubst ω₁ <+: fibonacciSubst ω₂ := by
  rcases h with ⟨t, rfl⟩
  exact ⟨fibonacciSubst t, (fibonacciSubst_append ω₁ t).symm⟩

private lemma fibonacciSubst_getElem_zero {ω : List Bool} (h : 0 < (fibonacciSubst ω).length) :
    (fibonacciSubst ω)[0] = false := by
  cases ω with
  | nil => simp at h
  | cons b ω' => cases b <;> rfl

/-- The image of any binary word under `fibonacciSubst` contains no two adjacent `true`
letters. -/
theorem fibonacciSubst_no_adj_true (ω : List Bool) (i : ℕ)
    (h : i + 1 < (fibonacciSubst ω).length) :
    ¬ ((fibonacciSubst ω)[i] = true ∧ (fibonacciSubst ω)[i + 1] = true) := by
  induction ω generalizing i with
  | nil => simp at h
  | cons b ω ih =>
    cases b with
    | true =>
      cases i with
      | zero => simp
      | succ j =>
        simpa using ih j (by simpa using h)
    | false =>
      cases i with
      | zero => simp
      | succ j =>
        cases j with
        | zero =>
          simp only [fibonacciSubst_cons, Bool.false_eq_true, ↓reduceIte, cons_append,
            nil_append, getElem_cons_succ, getElem_cons_zero, true_and]
          have hpos : 0 < (fibonacciSubst ω).length := by
            simp only [fibonacciSubst_cons, Bool.false_eq_true, ↓reduceIte, cons_append,
              nil_append, length_cons] at h
            omega
          rw [fibonacciSubst_getElem_zero hpos]
          decide
        | succ k =>
          simpa using ih k (by simpa using h)

/-- The `n`-th finite Fibonacci word, obtained by iterating `fibonacciSubst` starting from
`[false]`. -/
def fibonacciWordIter : ℕ → List Bool
  | 0 => [false]
  | n + 1 => fibonacciSubst (fibonacciWordIter n)

/-- The `0`-th finite Fibonacci word is `[false]`. -/
@[simp]
lemma fibonacciWordIter_zero : fibonacciWordIter 0 = [false] :=
  rfl

/-- Successor step of `fibonacciWordIter`. -/
@[simp]
lemma fibonacciWordIter_succ (n : ℕ) :
    fibonacciWordIter (n + 1) = fibonacciSubst (fibonacciWordIter n) :=
  rfl

/-- Concatenation recurrence for finite Fibonacci words:
`F_{n+2} = F_{n+1} ++ F_n`. -/
theorem fibonacciWordIter_add_two (n : ℕ) :
    fibonacciWordIter (n + 2) = fibonacciWordIter (n + 1) ++ fibonacciWordIter n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      fibonacciWordIter (n + 3) = fibonacciSubst (fibonacciWordIter (n + 2)) := rfl
      _ = fibonacciSubst (fibonacciWordIter (n + 1) ++ fibonacciWordIter n) := by rw [ih]
      _ = fibonacciSubst (fibonacciWordIter (n + 1)) ++ fibonacciSubst (fibonacciWordIter n) :=
        fibonacciSubst_append _ _
      _ = fibonacciWordIter (n + 2) ++ fibonacciWordIter (n + 1) := rfl

/-- The `n`-th finite Fibonacci word has length `Nat.fib (n + 2)`. -/
theorem length_fibonacciWordIter (n : ℕ) :
    (fibonacciWordIter n).length = Nat.fib (n + 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      rw [fibonacciWordIter_add_two, List.length_append, ih (k + 1) (by omega), ih k (by omega),
        show k + 1 + 2 = k + 3 from rfl, show k + 2 + 2 = k + 4 from rfl,
        Nat.fib_add_two (n := k + 2), add_comm]

/-- The `n`-th finite Fibonacci word contains `Nat.fib n` occurrences of `true`. -/
theorem count_true_fibonacciWordIter (n : ℕ) :
    (fibonacciWordIter n).count true = Nat.fib n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      rw [fibonacciWordIter_add_two, List.count_append, ih (k + 1) (by omega), ih k (by omega),
        Nat.fib_add_two, add_comm]

/-- The `n`-th finite Fibonacci word contains `Nat.fib (n + 1)` occurrences of `false`. -/
theorem count_false_fibonacciWordIter (n : ℕ) :
    (fibonacciWordIter n).count false = Nat.fib (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      rw [fibonacciWordIter_add_two, List.count_append, ih (k + 1) (by omega), ih k (by omega),
        show k + 1 + 1 = k + 2 from rfl, show k + 2 + 1 = k + 3 from rfl,
        Nat.fib_add_two (n := k + 1), add_comm]

/-- Each finite Fibonacci word is a prefix of the next. -/
theorem fibonacciWordIter_prefix_succ (n : ℕ) :
    fibonacciWordIter n <+: fibonacciWordIter (n + 1) := by
  cases n with
  | zero => exact ⟨[true], rfl⟩
  | succ k => exact ⟨fibonacciWordIter k, (fibonacciWordIter_add_two k).symm⟩

/-- Finite Fibonacci words are monotone under the prefix order. -/
theorem fibonacciWordIter_prefix_of_le {m n : ℕ} (h : m ≤ n) :
    fibonacciWordIter m <+: fibonacciWordIter n := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (fibonacciWordIter_prefix_succ _)

/-- No finite Fibonacci word contains two adjacent `true` letters. -/
theorem fibonacciWordIter_no_adj_true (n i : ℕ) (h : i + 1 < (fibonacciWordIter n).length) :
    ¬ ((fibonacciWordIter n)[i] = true ∧ (fibonacciWordIter n)[i + 1] = true) := by
  cases n with
  | zero =>
    simp [fibonacciWordIter_zero] at h
  | succ k =>
    exact fibonacciSubst_no_adj_true (fibonacciWordIter k) i h

end FibonacciMorphism

section InfiniteFibonacciWord

private lemma lt_fib_add_two (k : ℕ) : k < Nat.fib (k + 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hlt : Nat.fib (k + 2) < Nat.fib (k + 1 + 2) :=
      Nat.fib_add_two_strictMono (Nat.lt_succ_self k)
    omega

/-- The infinite Fibonacci word `ℕ → Bool`, defined as the common limit of the finite Fibonacci
words `fibonacciWordIter n`. -/
def fibonacciWord (k : ℕ) : Bool :=
  (fibonacciWordIter k)[k]'(by rw [length_fibonacciWordIter]; exact lt_fib_add_two k)

/-- Definitional unfolding of `fibonacciWord`. -/
lemma fibonacciWord_def (k : ℕ) :
    fibonacciWord k =
      (fibonacciWordIter k)[k]'(by rw [length_fibonacciWordIter]; exact lt_fib_add_two k) :=
  rfl

/-- Every finite Fibonacci word agrees entrywise with `fibonacciWord` on its indices. -/
theorem fibonacciWord_eq_getElem {n k : ℕ} (hk : k < (fibonacciWordIter n).length) :
    fibonacciWord k = (fibonacciWordIter n)[k] := by
  rw [fibonacciWord_def]
  rcases le_total k n with hkn | hnk
  · exact (fibonacciWordIter_prefix_of_le hkn).getElem _
  · exact ((fibonacciWordIter_prefix_of_le hnk).getElem hk).symm

/-- The length-`Nat.fib (n + 2)` prefix of `fibonacciWord` equals `fibonacciWordIter n`. -/
theorem ofFn_fibonacciWord_eq_iter (n : ℕ) :
    List.ofFn (fun i : Fin (Nat.fib (n + 2)) ↦ fibonacciWord i) = fibonacciWordIter n := by
  refine List.ext_getElem ?_ ?_
  · rw [List.length_ofFn, length_fibonacciWordIter]
  · intro i hi₁ hi₂
    rw [List.getElem_ofFn, fibonacciWord_eq_getElem hi₂]

/-- The first letter of the infinite Fibonacci word is `false`. -/
@[simp]
lemma fibonacciWord_zero : fibonacciWord 0 = false :=
  rfl

/-- The second letter of the infinite Fibonacci word is `true`. -/
theorem fibonacciWord_one : fibonacciWord 1 = true :=
  rfl

/-- The third letter of the infinite Fibonacci word is `false`. -/
theorem fibonacciWord_two : fibonacciWord 2 = false :=
  rfl

/-- The fourth letter of the infinite Fibonacci word is `false`. -/
theorem fibonacciWord_three : fibonacciWord 3 = false :=
  rfl

/-- The fifth letter of the infinite Fibonacci word is `true`. -/
theorem fibonacciWord_four : fibonacciWord 4 = true :=
  rfl

/-- The infinite Fibonacci word contains no two adjacent `true` letters. -/
theorem fibonacciWord_no_adj_true (i : ℕ) :
    ¬ (fibonacciWord i = true ∧ fibonacciWord (i + 1) = true) := by
  have hi₁ : i + 1 < (fibonacciWordIter (i + 1)).length := by
    rw [length_fibonacciWordIter]
    exact lt_fib_add_two (i + 1)
  have hi₀ : i < (fibonacciWordIter (i + 1)).length := Nat.lt_of_succ_lt hi₁
  rw [fibonacciWord_eq_getElem hi₀, fibonacciWord_eq_getElem hi₁]
  exact fibonacciWordIter_no_adj_true (i + 1) i hi₁

/-- Fixed-point property of `fibonacciWord` under `fibonacciSubst` on Fibonacci-length prefixes. -/
theorem fibonacciSubst_ofFn_fibonacciWord (n : ℕ) :
    fibonacciSubst (List.ofFn (fun i : Fin (Nat.fib (n + 2)) ↦ fibonacciWord i)) =
      List.ofFn (fun i : Fin (Nat.fib (n + 3)) ↦ fibonacciWord i) := by
  rw [ofFn_fibonacciWord_eq_iter, ofFn_fibonacciWord_eq_iter, ← fibonacciWordIter_succ]

end InfiniteFibonacciWord

section DensityAndAperiodicity

/-- Exact value of the limiting density `1 - 1 / φ = (3 - √5) / 2`. -/
theorem one_sub_inv_goldenRatio_eq :
    1 - 1 / Real.goldenRatio = (3 - Real.sqrt 5) / 2 := by
  rw [one_div, Real.inv_goldenRatio, Real.goldenConj]
  ring

/-- The limiting density `1 - 1 / φ` of `true` letters in the Fibonacci word is irrational. -/
theorem irrational_one_sub_inv_goldenRatio :
    Irrational (1 - 1 / Real.goldenRatio) := by
  rw [one_div, Real.inv_goldenRatio, sub_neg_eq_add]
  simpa using Real.goldenConj_irrational.ratCast_add 1

/-- The number of `true` letters in the first `N` entries of `fibonacciWord` equals the `true`
count in `(fibonacciWordIter n).take N` whenever `N ≤ Nat.fib (n + 2)`. -/
theorem card_filter_fibonacciWord_eq_count_take {n N : ℕ} (hN : N ≤ Nat.fib (n + 2)) :
    ((Finset.range N).filter (fun i ↦ fibonacciWord i = true)).card =
      ((fibonacciWordIter n).take N).count true := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < (fibonacciWordIter n).length := by
      rw [length_fibonacciWordIter]
      omega
    rw [Finset.range_add_one, Finset.filter_insert, List.take_add_one,
      List.getElem?_eq_getElem hk_lt, Option.toList_some, List.count_append,
      ← fibonacciWord_eq_getElem hk_lt, ← ih (by omega)]
    by_cases h : fibonacciWord k = true
    · simp [h]
    · simp [h]

private lemma fib_sub_density_mul_fib_add_two (n : ℕ) :
    (Nat.fib n : ℝ) - (1 - 1 / Real.goldenRatio) * (Nat.fib (n + 2) : ℝ) =
      -Real.goldenConj ^ (n + 2) := by
  have hα : 1 - 1 / Real.goldenRatio = Real.goldenConj ^ 2 := by
    rw [one_div, Real.inv_goldenRatio, sub_neg_eq_add, Real.goldenConj_sq, add_comm]
  rw [hα]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 =>
      have hsq : Real.goldenConj ^ 2 = Real.goldenConj + 1 := Real.goldenConj_sq
      have hcube : Real.goldenConj ^ 3 = 2 * Real.goldenConj + 1 := by
        calc
          Real.goldenConj ^ 3 = Real.goldenConj * Real.goldenConj ^ 2 := by ring
          _ = Real.goldenConj * (Real.goldenConj + 1) := by rw [hsq]
          _ = Real.goldenConj ^ 2 + Real.goldenConj := by ring
          _ = 2 * Real.goldenConj + 1 := by rw [hsq]; ring
      norm_num [Nat.fib_add_two]
      linarith
    | k + 2 =>
      have h1 := ih k (by omega)
      have h2 := ih (k + 1) (by omega)
      have hfib1 : (Nat.fib (k + 2) : ℝ) = (Nat.fib k : ℝ) + (Nat.fib (k + 1) : ℝ) := by
        exact_mod_cast Nat.fib_add_two (n := k)
      have hfib2 : (Nat.fib (k + 4) : ℝ) = (Nat.fib (k + 2) : ℝ) + (Nat.fib (k + 3) : ℝ) := by
        exact_mod_cast Nat.fib_add_two (n := k + 2)
      have hsq : Real.goldenConj ^ 2 = Real.goldenConj + 1 := Real.goldenConj_sq
      calc
        (Nat.fib (k + 2) : ℝ) - Real.goldenConj ^ 2 * (Nat.fib (k + 2 + 2) : ℝ)
            = ((Nat.fib k : ℝ) - Real.goldenConj ^ 2 * (Nat.fib (k + 2) : ℝ)) +
                ((Nat.fib (k + 1) : ℝ) - Real.goldenConj ^ 2 * (Nat.fib (k + 1 + 2) : ℝ)) := by
              rw [show k + 2 + 2 = k + 4 from rfl, show k + 1 + 2 = k + 3 from rfl, hfib2, hfib1]
              ring
        _ = -Real.goldenConj ^ (k + 2) + -Real.goldenConj ^ (k + 1 + 2) := by rw [h1, h2]
        _ = -Real.goldenConj ^ (k + 2) * (Real.goldenConj + 1) := by ring
        _ = -Real.goldenConj ^ (k + 2) * Real.goldenConj ^ 2 := by rw [hsq]
        _ = -Real.goldenConj ^ (k + 2 + 2) := by ring

private lemma abs_count_take_sub_density_le (n m : ℕ) (hm : m ≤ Nat.fib (n + 2)) :
    |(((fibonacciWordIter n).take m).count true : ℝ) - (m : ℝ) * (1 - 1 / Real.goldenRatio)| ≤
      1 - (-Real.goldenConj) ^ (n + 1) := by
  set r : ℝ := -Real.goldenConj with hr_def
  have hr_pos : 0 < r := by linarith [Real.goldenConj_neg]
  have hr_lt_one : r < 1 := by linarith [Real.neg_one_lt_goldenConj]
  have hr_sq : r ^ 2 = 1 - r := by
    have hsq : Real.goldenConj ^ 2 = Real.goldenConj + 1 := Real.goldenConj_sq
    rw [hr_def]
    linarith [show (-Real.goldenConj) ^ 2 = Real.goldenConj ^ 2 by ring]
  have hα : 1 - 1 / Real.goldenRatio = r ^ 2 := by
    rw [one_div, Real.inv_goldenRatio, ← hr_def, hr_sq]
  have htwo_r_sq : 2 * r ^ 2 ≤ 1 := by
    have hsqrt : (2 : ℝ) ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
    have hval : r ^ 2 = (3 - Real.sqrt 5) / 2 := by
      rw [← hα, one_sub_inv_goldenRatio_eq]
    linarith
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    match n with
    | 0 =>
      have hm1 : m ≤ 1 := hm
      interval_cases m
      · have hc : ((fibonacciWordIter 0).take 0).count true = 0 := by decide
        rw [hc]
        norm_num
        linarith
      · have hc : ((fibonacciWordIter 0).take 1).count true = 0 := by decide
        rw [hc, hα]
        norm_num [abs_of_nonneg (sq_nonneg r)]
        linarith
    | 1 =>
      have hm2 : m ≤ 2 := by simpa [Nat.fib_add_two] using hm
      interval_cases m
      · have hc : ((fibonacciWordIter 1).take 0).count true = 0 := by decide
        rw [hc]
        norm_num [abs_of_pos hr_pos]
        linarith
      · have hc : ((fibonacciWordIter 1).take 1).count true = 0 := by decide
        rw [hc, hα]
        norm_num [abs_of_nonneg (sq_nonneg r)]
        linarith
      · have hc : ((fibonacciWordIter 1).take 2).count true = 1 := by decide
        rw [hc, hα]
        norm_num [abs_of_nonneg (show 0 ≤ 1 - 2 * r ^ 2 by linarith)]
        nlinarith
    | k + 2 =>
      rw [fibonacciWordIter_add_two]
      by_cases hle : m ≤ Nat.fib (k + 3)
      · have htake : (fibonacciWordIter (k + 1) ++ fibonacciWordIter k).take m =
            (fibonacciWordIter (k + 1)).take m := by
          rw [List.take_append_of_le_length (by rw [length_fibonacciWordIter]; exact hle)]
        rw [htake]
        have hstep := ih (k + 1) (by omega) m hle
        have hpow : r ^ (k + 3) ≤ r ^ (k + 2) := by
          rw [pow_succ]
          exact mul_le_of_le_one_right (pow_nonneg hr_pos.le _) hr_lt_one.le
        linarith
      · push Not at hle
        set m' : ℕ := m - Nat.fib (k + 3) with hm'_def
        have hm_eq : m = Nat.fib (k + 3) + m' := by omega
        have hm'_le : m' ≤ Nat.fib (k + 2) := by
          have hfib : Nat.fib (k + 2 + 2) = Nat.fib (k + 2) + Nat.fib (k + 3) :=
            Nat.fib_add_two (n := k + 2)
          omega
        have hlen : (fibonacciWordIter (k + 1)).length = Nat.fib (k + 3) :=
          length_fibonacciWordIter (k + 1)
        have htake : (fibonacciWordIter (k + 1) ++ fibonacciWordIter k).take m =
            fibonacciWordIter (k + 1) ++ (fibonacciWordIter k).take m' := by
          rw [List.take_append, hlen, List.take_of_length_le (by rw [hlen]; omega)]
        rw [htake, List.count_append, count_true_fibonacciWordIter]
        have hdecomp :
            ((Nat.fib (k + 1) + ((fibonacciWordIter k).take m').count true : ℕ) : ℝ) -
                (m : ℝ) * (1 - 1 / Real.goldenRatio) =
              ((Nat.fib (k + 1) : ℝ) - (1 - 1 / Real.goldenRatio) * (Nat.fib (k + 3) : ℝ)) +
                ((((fibonacciWordIter k).take m').count true : ℝ) -
                  (m' : ℝ) * (1 - 1 / Real.goldenRatio)) := by
          have hm_cast : (m : ℝ) = (Nat.fib (k + 3) : ℝ) + (m' : ℝ) := by exact_mod_cast hm_eq
          push_cast
          rw [hm_cast]
          ring
        rw [hdecomp, fib_sub_density_mul_fib_add_two (k + 1)]
        have hstep := ih k (by omega) m' hm'_le
        have habs_psi : |-Real.goldenConj ^ (k + 3)| = r ^ (k + 3) := by
          rw [abs_neg, abs_pow, abs_of_neg Real.goldenConj_neg]
        have hbound : r ^ (k + 3) + (1 - r ^ (k + 1)) ≤ 1 - r ^ (k + 3) := by
          have hdiff :
              (1 - r ^ (k + 3)) - (r ^ (k + 3) + (1 - r ^ (k + 1))) =
                r ^ (k + 1) * (1 - 2 * r ^ 2) := by
            ring
          nlinarith [pow_nonneg hr_pos.le (k + 1)]
        calc
          |-Real.goldenConj ^ (k + 3) +
              ((((fibonacciWordIter k).take m').count true : ℝ) -
                (m' : ℝ) * (1 - 1 / Real.goldenRatio))|
              ≤ |-Real.goldenConj ^ (k + 3)| +
                |(((fibonacciWordIter k).take m').count true : ℝ) -
                  (m' : ℝ) * (1 - 1 / Real.goldenRatio)| := abs_add_le _ _
          _ ≤ r ^ (k + 3) + (1 - r ^ (k + 1)) := by rw [habs_psi]; linarith
          _ ≤ 1 - r ^ (k + 3) := hbound

/-- The count of `true` letters in any prefix of `fibonacciWord` differs from `N * (1 - 1 / φ)`
by at most `1`. -/
theorem abs_card_filter_fibonacciWord_sub_le_one (N : ℕ) :
    |(((Finset.range N).filter (fun i ↦ fibonacciWord i = true)).card : ℝ) -
        (N : ℝ) * (1 - 1 / Real.goldenRatio)| ≤ 1 := by
  have hle : N ≤ Nat.fib (N + 2) := (lt_fib_add_two N).le
  rw [card_filter_fibonacciWord_eq_count_take hle]
  have hbound := abs_count_take_sub_density_le N N hle
  have hr_nonneg : 0 ≤ (-Real.goldenConj) ^ (N + 1) :=
    pow_nonneg (by linarith [Real.goldenConj_neg]) _
  linarith

/-- The asymptotic density of `true` letters in the infinite Fibonacci word equals
`1 - 1 / Real.goldenRatio`. -/
theorem tendsto_fibonacciWord_density :
    Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.range N).filter (fun i ↦ fibonacciWord i = true)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 - 1 / Real.goldenRatio)) := by
  set α : ℝ := 1 - 1 / Real.goldenRatio
  have hsub : Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.range N).filter (fun i ↦ fibonacciWord i = true)).card : ℝ) / (N : ℝ) - α)
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      tendsto_one_div_atTop_nhds_zero_nat
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    dsimp only [Function.comp_apply]
    rw [div_sub' hN_pos.ne', abs_div, abs_of_pos hN_pos]
    exact div_le_div_of_nonneg_right (abs_card_filter_fibonacciWord_sub_le_one N) hN_pos.le
  simpa using hsub.add_const α

private lemma eventually_periodic_add_mul {w : ℕ → Bool} {p N₀ : ℕ}
    (hper : ∀ k ≥ N₀, w (k + p) = w k) (m : ℕ) :
    ∀ k ≥ N₀, w (k + m * p) = w k := by
  induction m with
  | zero =>
    intro k _
    simp
  | succ m ih =>
    intro k hk
    rw [Nat.succ_mul, ← Nat.add_assoc, hper (k + m * p) (by omega), ih k hk]

private lemma card_filter_range_add_mul_of_periodic {w : ℕ → Bool} {p N₀ : ℕ}
    (hper : ∀ k ≥ N₀, w (k + p) = w k) (m : ℕ) :
    ((Finset.range (N₀ + m * p)).filter (fun i ↦ w i = true)).card =
      ((Finset.range N₀).filter (fun i ↦ w i = true)).card +
        m * ((Finset.range p).filter (fun i ↦ w (N₀ + i) = true)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsum :
        ((Finset.range (N₀ + (m + 1) * p)).filter (fun i ↦ w i = true)).card =
          ((Finset.range (N₀ + m * p)).filter (fun i ↦ w i = true)).card +
            ((Finset.range p).filter (fun i ↦ w (N₀ + m * p + i) = true)).card := by
      simp only [Finset.card_filter]
      rw [Nat.succ_mul, ← Nat.add_assoc, Finset.sum_range_add]
    have hblock :
        ((Finset.range p).filter (fun i ↦ w (N₀ + m * p + i) = true)).card =
          ((Finset.range p).filter (fun i ↦ w (N₀ + i) = true)).card := by
      congr 1
      ext i
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      have heq : N₀ + m * p + i = (N₀ + i) + m * p := by omega
      rw [heq, eventually_periodic_add_mul hper m (N₀ + i) (by omega)]
    rw [hsum, ih, hblock, Nat.succ_mul, Nat.add_assoc]

/-- The infinite Fibonacci word is not eventually periodic. -/
theorem fibonacciWord_not_eventually_periodic (p : ℕ) (hp : 0 < p) (N₀ : ℕ) :
    ¬ ∀ k ≥ N₀, fibonacciWord (k + p) = fibonacciWord k := by
  intro hper
  set c₀ : ℕ := ((Finset.range N₀).filter (fun i ↦ fibonacciWord i = true)).card
  set c : ℕ := ((Finset.range p).filter (fun i ↦ fibonacciWord (N₀ + i) = true)).card
  have hsubseq_tendsto :
      Filter.Tendsto (fun m : ℕ ↦ N₀ + m * p) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ ?_⟩
    have : m ≤ m * p := Nat.le_mul_of_pos_right m hp
    omega
  have hlim₁ :
      Filter.Tendsto
        (fun m : ℕ ↦ ((c₀ + m * c : ℕ) : ℝ) / ((N₀ + m * p : ℕ) : ℝ))
        Filter.atTop (nhds (1 - 1 / Real.goldenRatio)) := by
    have hcomp := tendsto_fibonacciWord_density.comp hsubseq_tendsto
    refine hcomp.congr fun m ↦ ?_
    simp only [Function.comp_apply]
    rw [card_filter_range_add_mul_of_periodic hper m]
  have hlim₂ :
      Filter.Tendsto
        (fun m : ℕ ↦ ((c₀ + m * c : ℕ) : ℝ) / ((N₀ + m * p : ℕ) : ℝ))
        Filter.atTop (nhds ((c : ℝ) / (p : ℝ))) := by
    have hnum : Filter.Tendsto (fun m : ℕ ↦ (c₀ : ℝ) * (1 / (m : ℝ)) + (c : ℝ))
        Filter.atTop (nhds (c : ℝ)) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat.const_mul (c₀ : ℝ)).add_const (c : ℝ)
    have hden : Filter.Tendsto (fun m : ℕ ↦ (N₀ : ℝ) * (1 / (m : ℝ)) + (p : ℝ))
        Filter.atTop (nhds (p : ℝ)) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat.const_mul (N₀ : ℝ)).add_const (p : ℝ)
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    refine (hnum.div hden hp_ne).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Pi.div_apply]
    push_cast
    field_simp [hm_ne]
  have heq : 1 - 1 / Real.goldenRatio = (c : ℝ) / (p : ℝ) :=
    tendsto_nhds_unique hlim₁ hlim₂
  apply irrational_one_sub_inv_goldenRatio
  refine ⟨(c : ℚ) / (p : ℚ), ?_⟩
  push_cast
  exact heq.symm

end DensityAndAperiodicity

end List
