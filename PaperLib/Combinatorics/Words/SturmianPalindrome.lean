module

public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.Combinatorics.Words.Christoffel
public import PaperLib.Combinatorics.Words.FibonacciWord
public import PaperLib.Combinatorics.Words.PalindromeComplexity

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Palindromic Factor Complexity of Characteristic Sturmian Words and Fibonacci Correspondence

This module develops two structural bridges in the combinatorics of binary Sturmian words:

1. **Fibonacci–Sturmian correspondence**: proves that the morphic infinite Fibonacci word
   `List.fibonacciWord` (`0 ↦ 01`, `1 ↦ 0`) equals `List.characteristicSturmian (1 - 1 / φ)`,
   and that its bitwise complement equals `List.characteristicSturmian (1 / φ)` (matching the
   concatenation recursion `f_0 = 0`, `f_1 = 1`, `f_n = f_{n-1} f_{n-2}`).
2. **Droubay–Pirillo palindromic factor complexity theorem**: for every irrational slope
   `α ∈ Set.Ioo 0 1` and every factor length `L ≥ 1`, proves that:
   - `List.characteristicSturmian α` is non-eventually-periodic and has subword complexity `L + 1`;
   - its factor language `InfiniteWord.oneSidedWordFactors (List.characteristicSturmian α)` is
     closed under word reversal;
   - its palindromic complexity `InfiniteWord.oneSidedPalindromeComplexity` equals `2` when `L` is
     odd and `1` when `L` is even.

## Main declarations

- `List.characteristicSturmian_one_sub_inv_goldenRatio_eq`:
  `List.characteristicSturmian (1 - 1 / Real.goldenRatio) = List.fibonacciWord`.
- `List.characteristicSturmian_inv_goldenRatio_eq`:
  `List.characteristicSturmian (1 / Real.goldenRatio) = Bool.not ∘ List.fibonacciWord`.
- `List.characteristicSturmian_not_eventually_periodic`:
  irrational characteristic Sturmian words are not eventually periodic.
- `InfiniteWord.oneSidedComplexity_characteristicSturmian`:
  `InfiniteWord.oneSidedComplexity (List.characteristicSturmian α) L = L + 1`.
- `InfiniteWord.isClosedUnderReversalOneSided_characteristicSturmian`,
  `List.isFactorOfInf_characteristicSturmian_reverse_iff`:
  reversal closure of the factor language of `List.characteristicSturmian α`.
- `InfiniteWord.oneSidedPalindromeComplexity_characteristicSturmian_eq`:
  Droubay–Pirillo's theorem:
  `oneSidedPalindromeComplexity (List.characteristicSturmian α) L = if Odd L then 2 else 1`
  for irrational `α ∈ Set.Ioo 0 1` and `1 ≤ L`.
- `InfiniteWord.oneSidedPalindromeComplexity_fibonacciWord`:
  specialization to `List.fibonacciWord`.

## References

* Duaa Abdullah, Jasem Hamoud, *The Density of Zero and One in Fibonacci Word for Subwords and
  Their Palindromes*, arXiv:2507.19351 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace List

/-! ### 1. Exact Fibonacci–Sturmian Correspondence -/

section FibonacciSturmianBridge

private lemma goldenConj_neg_sq (r : ℝ) (hr : r = -Real.goldenConj) : r ^ 2 = 1 - r := by
  rw [hr]; linarith [Real.goldenConj_sq, show (-Real.goldenConj) ^ 2 = Real.goldenConj ^ 2 by ring]

private lemma fib_sub_alpha_mul_fib_add_two (n : ℕ) :
    (Nat.fib n : ℝ) - (1 - 1 / Real.goldenRatio) * (Nat.fib (n + 2) : ℝ) =
      (-1 : ℝ) ^ (n + 1) * (-Real.goldenConj) ^ (n + 2) := by
  set r : ℝ := -Real.goldenConj
  have hr_sq : r ^ 2 = 1 - r := goldenConj_neg_sq r rfl
  have hα : 1 - 1 / Real.goldenRatio = r ^ 2 := by
    rw [one_div, Real.inv_goldenRatio, ← hr_sq]
  rw [hα]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [Nat.fib_two, hr_sq]
    | 1 =>
      have hr3 : r ^ 3 = 2 * r - 1 := by
        calc r ^ 3 = r * r ^ 2 := by ring
          _ = r * (1 - r) := by rw [hr_sq]
          _ = r - r ^ 2 := by ring
          _ = 2 * r - 1 := by rw [hr_sq]; ring
      norm_num [Nat.fib_add_two]; linarith
    | k + 2 =>
      have h1 := ih k (by omega)
      have h2 := ih (k + 1) (by omega)
      have hfib1 : (Nat.fib (k + 2) : ℝ) = (Nat.fib k : ℝ) + (Nat.fib (k + 1) : ℝ) := by
        exact_mod_cast Nat.fib_add_two (n := k)
      have hfib2 : (Nat.fib (k + 4) : ℝ) = (Nat.fib (k + 2) : ℝ) + (Nat.fib (k + 3) : ℝ) := by
        exact_mod_cast Nat.fib_add_two (n := k + 2)
      have hr_pow : r ^ (k + 2) - r ^ (k + 3) = r ^ (k + 4) := by
        calc r ^ (k + 2) - r ^ (k + 3) = r ^ (k + 2) * (1 - r) := by ring
          _ = r ^ (k + 2) * r ^ 2 := by rw [hr_sq]
          _ = r ^ (k + 4) := by ring
      have hp1 : (-1 : ℝ) ^ (k + 3) = (-1 : ℝ) ^ (k + 1) := by
        rw [show k + 3 = (k + 1) + 2 from rfl, pow_add]; norm_num
      have hp2 : (-1 : ℝ) ^ (k + 2) = -(-1 : ℝ) ^ (k + 3) := by
        rw [pow_succ]; ring
      calc
        (Nat.fib (k + 2) : ℝ) - r ^ 2 * (Nat.fib (k + 2 + 2) : ℝ)
            = ((Nat.fib k : ℝ) - r ^ 2 * (Nat.fib (k + 2) : ℝ)) +
                ((Nat.fib (k + 1) : ℝ) - r ^ 2 * (Nat.fib (k + 1 + 2) : ℝ)) := by
              rw [show k + 2 + 2 = k + 4 from rfl, show k + 1 + 2 = k + 3 from rfl, hfib2, hfib1]
              ring
        _ = (-1 : ℝ) ^ (k + 1) * r ^ (k + 2) + (-1 : ℝ) ^ (k + 2) * r ^ (k + 3) := by rw [h1, h2]
        _ = (-1 : ℝ) ^ (k + 3) * (r ^ (k + 2) - r ^ (k + 3)) := by rw [hp1, hp2]; ring
        _ = (-1 : ℝ) ^ (k + 2 + 1) * r ^ (k + 2 + 2) := by rw [hr_pow]

private lemma count_take_fibonacciWordIter_bounds (n m : ℕ) (hm : m ≤ Nat.fib (n + 2)) :
    let r : ℝ := -Real.goldenConj;
    let α : ℝ := 1 - 1 / Real.goldenRatio;
    -r + (if Even n then r ^ (n + 3) else r ^ (n + 2)) ≤
        (((fibonacciWordIter n).take m).count true : ℝ) - (m : ℝ) * α ∧
      (((fibonacciWordIter n).take m).count true : ℝ) - (m : ℝ) * α ≤
        r ^ 2 - (if Even n then r ^ (n + 2) else r ^ (n + 3)) := by
  set r : ℝ := -Real.goldenConj with hr_def
  set α : ℝ := 1 - 1 / Real.goldenRatio with hα_def
  have hr_pos : 0 < r := by linarith [Real.goldenConj_neg]
  have hr_lt_one : r < 1 := by linarith [Real.neg_one_lt_goldenConj]
  have hr_sq : r ^ 2 = 1 - r := goldenConj_neg_sq r hr_def
  have hα_eq : α = r ^ 2 := by rw [hα_def, one_div, Real.inv_goldenRatio, ← hr_def, hr_sq]
  have hr_cube : r ^ 3 = 2 * r - 1 := by nlinarith [hr_sq]
  have hr_four : r ^ 4 = 2 - 3 * r := by nlinarith [hr_sq, hr_cube]
  have hr_pow_sub : ∀ k : ℕ, r ^ k - r ^ (k + 1) = r ^ (k + 2) := fun k ↦ by
    calc r ^ k - r ^ (k + 1) = r ^ k * (1 - r) := by ring
      _ = r ^ k * r ^ 2 := by rw [hr_sq]
      _ = r ^ (k + 2) := by ring
  have hr_mono : ∀ k : ℕ, r ^ (k + 5) ≤ r ^ (k + 3) := fun k ↦ by
    have h1 : r ^ (k + 5) ≤ r ^ (k + 4) := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hr_pos.le _) hr_lt_one.le
    have h2 : r ^ (k + 4) ≤ r ^ (k + 3) := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hr_pos.le _) hr_lt_one.le
    linarith
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    match n with
    | 0 =>
      have hm1 : m ≤ 1 := hm
      interval_cases m
      · have hc : ((fibonacciWordIter 0).take 0).count true = 0 := by decide
        rw [hc]; dsimp only; norm_num
        linarith [pow_pos hr_pos 2, hr_pos, hr_lt_one, hr_sq, hr_cube]
      · have hc : ((fibonacciWordIter 0).take 1).count true = 0 := by decide
        rw [hc]; dsimp only; norm_num; rw [hα_eq]; constructor <;> linarith [hr_sq, hr_cube]
    | 1 =>
      have hm2 : m ≤ 2 := by simpa [Nat.fib_add_two] using hm
      have hnot : ¬ Even 1 := by decide
      have hr12 : r ^ (1 + 2) = r ^ 3 := rfl
      have hr13 : r ^ (1 + 3) = r ^ 4 := rfl
      interval_cases m
      · have hc : ((fibonacciWordIter 1).take 0).count true = 0 := by decide
        rw [hc]; dsimp only; simp only [hnot, ↓reduceIte, Nat.cast_zero, zero_mul, sub_self,
          hr12, hr13]
        constructor <;> linarith [hr_pos, hr_lt_one, hr_sq, hr_cube, hr_four, pow_pos hr_pos 3]
      · have hc : ((fibonacciWordIter 1).take 1).count true = 0 := by decide
        rw [hc]; dsimp only; simp only [hnot, ↓reduceIte, Nat.cast_zero, Nat.cast_one, one_mul,
          zero_sub, hr12, hr13]
        rw [hα_eq]; constructor <;> linarith [hr_pos, hr_sq, hr_cube, hr_four]
      · have hc : ((fibonacciWordIter 1).take 2).count true = 1 := by decide
        rw [hc]; dsimp only; simp only [hnot, ↓reduceIte, Nat.cast_one, Nat.cast_ofNat, hr12, hr13]
        rw [hα_eq]; constructor <;> linarith [hr_pos, hr_sq, hr_cube, hr_four]
    | k + 2 =>
      rw [fibonacciWordIter_add_two]
      have hpar_k2 : Even (k + 2) ↔ Even k := by simp [Nat.even_add]
      have hpar_k1 : Even (k + 1) ↔ ¬ Even k := by simp [Nat.even_add]
      by_cases hle : m ≤ Nat.fib (k + 3)
      · rw [List.take_append_of_le_length (by rw [length_fibonacciWordIter]; exact hle)]
        obtain ⟨hstep₁, hstep₂⟩ := ih (k + 1) (by omega) m hle
        dsimp only at hstep₁ hstep₂ ⊢
        have hpm := hr_mono k
        by_cases hk : Even k
        · have hk1 : ¬ Even (k + 1) := by simpa [hpar_k1] using hk
          have hk2 : Even (k + 2) := hpar_k2.mpr hk
          simp only [hk1, hk2, ↓reduceIte] at hstep₁ hstep₂ ⊢
          have hsub_k1 : r ^ (k + 2) - r ^ (k + 3) = r ^ (k + 4) := hr_pow_sub (k + 2)
          have hpow_le_step : r ^ (k + 4) ≤ r ^ (k + 2) := by
            linarith [pow_pos hr_pos (k + 3)]
          rw [show k + 1 + 2 = k + 3 from rfl] at hstep₁
          rw [show k + 1 + 3 = k + 4 from rfl] at hstep₂
          rw [show k + 2 + 3 = k + 5 from rfl, show k + 2 + 2 = k + 4 from rfl]
          constructor <;> linarith
        · have hk1 : Even (k + 1) := hpar_k1.mpr hk
          have hk2 : ¬ Even (k + 2) := by simpa [hpar_k2] using hk
          simp only [hk1, hk2, ↓reduceIte] at hstep₁ hstep₂ ⊢
          have hsub_k1 : r ^ (k + 2) - r ^ (k + 3) = r ^ (k + 4) := hr_pow_sub (k + 2)
          have hpow_le_step : r ^ (k + 4) ≤ r ^ (k + 2) := by
            linarith [pow_pos hr_pos (k + 3)]
          rw [show k + 1 + 3 = k + 4 from rfl] at hstep₁
          rw [show k + 1 + 2 = k + 3 from rfl] at hstep₂
          rw [show k + 2 + 2 = k + 4 from rfl, show k + 2 + 3 = k + 5 from rfl]
          constructor <;> linarith
      · push Not at hle
        set m' : ℕ := m - Nat.fib (k + 3)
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
        dsimp only
        have hdecomp :
            ((Nat.fib (k + 1) + ((fibonacciWordIter k).take m').count true : ℕ) : ℝ) -
                (m : ℝ) * α =
              ((Nat.fib (k + 1) : ℝ) - α * (Nat.fib (k + 3) : ℝ)) +
                ((((fibonacciWordIter k).take m').count true : ℝ) - (m' : ℝ) * α) := by
          have hm_cast : (m : ℝ) = (Nat.fib (k + 3) : ℝ) + (m' : ℝ) := by exact_mod_cast hm_eq
          push_cast; rw [hm_cast]; ring
        rw [hdecomp]
        have hfib_err := fib_sub_alpha_mul_fib_add_two (k + 1)
        change (Nat.fib (k + 1) : ℝ) - α * (Nat.fib (k + 3) : ℝ) =
          (-1 : ℝ) ^ (k + 2) * r ^ (k + 3) at hfib_err
        rw [hfib_err]
        obtain ⟨hstep₁, hstep₂⟩ := ih k (by omega) m' hm'_le
        have hsub1 : r ^ (k + 3) - r ^ (k + 4) = r ^ (k + 5) := hr_pow_sub (k + 3)
        have hsub2 : r ^ (k + 2) - r ^ (k + 3) = r ^ (k + 4) := hr_pow_sub (k + 2)
        have hpow_le : r ^ (k + 5) ≤ r ^ (k + 3) + r ^ (k + 3) := by
          linarith [hr_mono k, pow_pos hr_pos (k + 3)]
        by_cases hk : Even k
        · have hk2 : Even (k + 2) := hpar_k2.mpr hk
          have hone : (-1 : ℝ) ^ (k + 2) = 1 := hk2.neg_one_pow
          simp only [hk, hk2, ↓reduceIte, hone, one_mul] at hstep₁ hstep₂ ⊢
          rw [show k + 2 + 3 = k + 5 from rfl, show k + 2 + 2 = k + 4 from rfl]
          constructor <;> linarith
        · have hk2 : ¬ Even (k + 2) := by simpa [hpar_k2] using hk
          have hone : (-1 : ℝ) ^ (k + 2) = -1 := by
            obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hk2
            rw [hj, pow_add, pow_mul]; norm_num
          simp only [hk, hk2, ↓reduceIte, hone, neg_mul, one_mul] at hstep₁ hstep₂ ⊢
          rw [show k + 2 + 2 = k + 4 from rfl, show k + 2 + 3 = k + 5 from rfl]
          constructor <;> linarith

private lemma lt_fib_add_two_pal (k : ℕ) : k < Nat.fib (k + 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hlt : Nat.fib (k + 2) < Nat.fib (k + 1 + 2) :=
      Nat.fib_add_two_strictMono (Nat.lt_succ_self k)
    omega

private lemma prefixCount_fibonacciWord_eq_take (m : ℕ) :
    prefixCount fibonacciWord m = ((fibonacciWordIter m).take m).count true := by
  have hm_le : m ≤ Nat.fib (m + 2) := (lt_fib_add_two_pal m).le
  have hof : List.ofFn (fun i : Fin m ↦ fibonacciWord i) = (fibonacciWordIter m).take m := by
    refine List.ext_getElem ?_ ?_
    · rw [List.length_ofFn, List.length_take, length_fibonacciWordIter, Nat.min_eq_left hm_le]
    · intro i hi₁ hi₂
      rw [List.length_ofFn] at hi₁
      have hi_iter : i < (fibonacciWordIter m).length := by rw [length_fibonacciWordIter]; omega
      rw [List.getElem_ofFn, List.getElem_take, fibonacciWord_eq_getElem hi_iter]
  rw [prefixCount_def, hof]

private lemma prefixCount_fibonacciWord_eq_floor (m : ℕ) :
    (prefixCount fibonacciWord m : ℤ) =
      ⌊((m + 1 : ℕ) : ℝ) * (1 - 1 / Real.goldenRatio)⌋ := by
  set α : ℝ := 1 - 1 / Real.goldenRatio with hα_def
  set r : ℝ := -Real.goldenConj with hr_def
  have hr_pos : 0 < r := by linarith [Real.goldenConj_neg]
  have hr_sq : r ^ 2 = 1 - r := goldenConj_neg_sq r rfl
  have hα_eq : α = r ^ 2 := by
    rw [show α = 1 - 1 / Real.goldenRatio from rfl, one_div, Real.inv_goldenRatio, ← hr_sq]
  obtain ⟨hlo, hhi⟩ := count_take_fibonacciWordIter_bounds m m (lt_fib_add_two_pal m).le
  rw [← prefixCount_fibonacciWord_eq_take m, ← hr_def, ← hα_def] at hlo hhi
  have hpow_pos : ∀ k : ℕ, 0 < r ^ k := fun k ↦ pow_pos hr_pos k
  have hlo_strict : -r < (prefixCount fibonacciWord m : ℝ) - (m : ℝ) * α := by
    by_cases hm : Even m
    · simp only [hm, ↓reduceIte] at hlo; linarith [hpow_pos (m + 3)]
    · simp only [hm, ↓reduceIte] at hlo; linarith [hpow_pos (m + 2)]
  have hhi_strict : (prefixCount fibonacciWord m : ℝ) - (m : ℝ) * α < r ^ 2 := by
    by_cases hm : Even m
    · simp only [hm, ↓reduceIte] at hhi; linarith [hpow_pos (m + 2)]
    · simp only [hm, ↓reduceIte] at hhi; linarith [hpow_pos (m + 3)]
  have hcast : ((m + 1 : ℕ) : ℝ) * α = (m : ℝ) * α + r ^ 2 := by push_cast; rw [hα_eq]; ring
  symm; rw [Int.floor_eq_iff, hcast]; push_cast; constructor <;> linarith [hr_sq]

private lemma one_sub_inv_goldenRatio_mem_Ioo :
    1 - 1 / Real.goldenRatio ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [one_sub_inv_goldenRatio_eq]
  have hlt : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hgt : 1 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  exact ⟨by linarith, by linarith⟩

/-- The characteristic Sturmian word of slope `1 - 1 / φ` coincides pointwise with the
infinite Fibonacci word `List.fibonacciWord`. -/
theorem characteristicSturmian_one_sub_inv_goldenRatio_eq :
    characteristicSturmian (1 - 1 / Real.goldenRatio) = fibonacciWord := by
  funext n
  have hmem := one_sub_inv_goldenRatio_mem_Ioo
  have hc1 := prefixCount_lowerSturmian hmem.1.le hmem.2 (n + 1)
  have hc2 := prefixCount_lowerSturmian hmem.1.le hmem.2 (n + 1 + 1)
  have hf1 := prefixCount_fibonacciWord_eq_floor n
  have hf2 := prefixCount_fibonacciWord_eq_floor (n + 1)
  have hdiff := prefixCount_succ fibonacciWord n
  have hsdiff := prefixCount_succ (lowerSturmian (1 - 1 / Real.goldenRatio)) (n + 1)
  have hbool : (if lowerSturmian (1 - 1 / Real.goldenRatio) (n + 1) then (1 : ℕ) else 0) =
      (if fibonacciWord n then 1 else 0) := by omega
  rw [characteristicSturmian_def]
  cases h1 : lowerSturmian (1 - 1 / Real.goldenRatio) (n + 1) <;>
    cases h2 : fibonacciWord n <;> simp_all

private lemma floor_mul_one_sub_eq_of_irrational {α : ℝ} (hα : Irrational α) {m : ℕ}
    (hm : 0 < m) :
    ⌊(m : ℝ) * (1 - α)⌋ = (m : ℤ) - 1 - ⌊(m : ℝ) * α⌋ := by
  have hne : (m : ℝ) * α ≠ (⌊(m : ℝ) * α⌋ : ℝ) := fun heq ↦
    hα ⟨(⌊(m : ℝ) * α⌋ : ℚ) / (m : ℚ), by
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      push_cast; field_simp [hm0]; linarith⟩
  have hlt_floor : (⌊(m : ℝ) * α⌋ : ℝ) < (m : ℝ) * α :=
    lt_of_le_of_ne (Int.floor_le _) hne.symm
  have hfloor_lt : (m : ℝ) * α < (⌊(m : ℝ) * α⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith

/-- The characteristic Sturmian word of slope `1 / φ` is the bitwise complement of
`List.fibonacciWord` (`false ↔ true`), corresponding to the concatenation recursion
`f_0 = 0`, `f_1 = 1`, `f_n = f_{n-1} f_{n-2}`. -/
theorem characteristicSturmian_inv_goldenRatio_eq :
    characteristicSturmian (1 / Real.goldenRatio) = Bool.not ∘ fibonacciWord := by
  have hirr : Irrational (1 - 1 / Real.goldenRatio) := irrational_one_sub_inv_goldenRatio
  have hmem := one_sub_inv_goldenRatio_mem_Ioo
  funext n
  rw [Function.comp_apply, ← characteristicSturmian_one_sub_inv_goldenRatio_eq,
    characteristicSturmian_def, characteristicSturmian_def, lowerSturmian_def, lowerSturmian_def]
  have hc1 := prefixCount_lowerSturmian hmem.1.le hmem.2 (n + 1)
  have hc2 := prefixCount_lowerSturmian hmem.1.le hmem.2 (n + 1 + 1)
  have hsdiff := prefixCount_succ (lowerSturmian (1 - 1 / Real.goldenRatio)) (n + 1)
  have hstep : ⌊(((n + 1 + 1 : ℕ) : ℝ)) * (1 - 1 / Real.goldenRatio)⌋ =
      ⌊(((n + 1 : ℕ) : ℝ)) * (1 - 1 / Real.goldenRatio)⌋ +
        (if lowerSturmian (1 - 1 / Real.goldenRatio) (n + 1) then (1 : ℤ) else 0) := by
    cases hval : lowerSturmian (1 - 1 / Real.goldenRatio) (n + 1) <;>
      simp only [hval, Bool.false_eq_true, ↓reduceIte] at hsdiff ⊢ <;> omega
  have hsub1 : (n + 1 : ℝ) * (1 / Real.goldenRatio) =
      (((n + 1 : ℕ) : ℝ)) * (1 - (1 - 1 / Real.goldenRatio)) := by push_cast; ring
  have hsub2 : ((n + 1 + 1 : ℕ) : ℝ) * (1 / Real.goldenRatio) =
      (((n + 1 + 1 : ℕ) : ℝ)) * (1 - (1 - 1 / Real.goldenRatio)) := by push_cast; ring
  have hf1 : ⌊(((n + 1 : ℕ) : ℝ)) * (1 / Real.goldenRatio)⌋ =
      ((n + 1 : ℕ) : ℤ) - 1 - ⌊(((n + 1 : ℕ) : ℝ)) * (1 - 1 / Real.goldenRatio)⌋ := by
    rw [show (((n + 1 : ℕ) : ℝ)) * (1 / Real.goldenRatio) =
        (((n + 1 : ℕ) : ℝ)) * (1 - (1 - 1 / Real.goldenRatio)) by push_cast; ring]
    exact floor_mul_one_sub_eq_of_irrational hirr (Nat.succ_pos n)
  have hf2 : ⌊(((n + 1 + 1 : ℕ) : ℝ)) * (1 / Real.goldenRatio)⌋ =
      ((n + 1 + 1 : ℕ) : ℤ) - 1 - ⌊(((n + 1 + 1 : ℕ) : ℝ)) * (1 - 1 / Real.goldenRatio)⌋ := by
    rw [show (((n + 1 + 1 : ℕ) : ℝ)) * (1 / Real.goldenRatio) =
        (((n + 1 + 1 : ℕ) : ℝ)) * (1 - (1 - 1 / Real.goldenRatio)) by push_cast; ring]
    exact floor_mul_one_sub_eq_of_irrational hirr (Nat.succ_pos (n + 1))
  change decide (⌊(((n + 1 + 1 : ℕ) : ℝ)) * (1 / Real.goldenRatio)⌋ >
      ⌊(((n + 1 : ℕ) : ℝ)) * (1 / Real.goldenRatio)⌋) =
    !decide (⌊(((n + 1 + 1 : ℕ) : ℝ)) * (1 - 1 / Real.goldenRatio)⌋ >
      ⌊(((n + 1 : ℕ) : ℝ)) * (1 - 1 / Real.goldenRatio)⌋)
  rw [hf1, hf2, hstep]
  cases hval : lowerSturmian (1 - 1 / Real.goldenRatio) (n + 1) <;> simp

end FibonacciSturmianBridge

/-! ### 2. Factor Complexity and Reversal Closure of Characteristic Sturmian Words -/

private lemma prefixCount_characteristicSturmian {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (N : ℕ) :
    (prefixCount (characteristicSturmian α) N : ℤ) =
      ⌊((N + 1 : ℕ) : ℝ) * α⌋ - ⌊α⌋ := by
  have hadd : prefixCount (lowerSturmian α) (N + 1) =
      prefixCount (lowerSturmian α) 1 + prefixCount (characteristicSturmian α) N := by
    rw [prefixCount_eq_sum, prefixCount_eq_sum, prefixCount_eq_sum, Nat.add_comm N 1,
      Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [characteristicSturmian_def, Nat.add_comm 1 i]
  have h1 := prefixCount_lowerSturmian hα0 hα1 1
  have hN := prefixCount_lowerSturmian hα0 hα1 (N + 1)
  have h1_mul : ((1 : ℕ) : ℝ) * α = α := by simp
  rw [h1_mul] at h1
  omega

private lemma eventually_periodic_add_mul_sturm {w : ℕ → Bool} {p N₀ : ℕ}
    (hper : ∀ k ≥ N₀, w (k + p) = w k) (m : ℕ) :
    ∀ k ≥ N₀, w (k + m * p) = w k := by
  induction m with
  | zero => intro k _; simp
  | succ m ih =>
    intro k hk
    rw [Nat.succ_mul, ← Nat.add_assoc, hper (k + m * p) (by omega), ih k hk]

private lemma prefixCount_add_mul_of_eventually_periodic {w : ℕ → Bool} {p N₀ : ℕ}
    (hper : ∀ k ≥ N₀, w (k + p) = w k) (m : ℕ) :
    prefixCount w (N₀ + m * p) =
      prefixCount w N₀ + m * prefixCount (fun i ↦ w (N₀ + i)) p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prefixCount_eq_sum, Nat.succ_mul, ← Nat.add_assoc, Finset.sum_range_add,
      ← prefixCount_eq_sum, ih]
    have hblk : ∑ i ∈ Finset.range p, (if w (N₀ + m * p + i) then 1 else 0) =
        prefixCount (fun i ↦ w (N₀ + i)) p := by
      rw [prefixCount_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show N₀ + m * p + i = (N₀ + i) + m * p by omega,
        eventually_periodic_add_mul_sturm hper m (N₀ + i) (by omega)]
    rw [hblk, Nat.succ_mul, Nat.add_assoc]

/-- For every irrational slope `α ∈ Set.Ioo 0 1`, `List.characteristicSturmian α` is not
eventually periodic. -/
theorem characteristicSturmian_not_eventually_periodic {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hα_irr : Irrational α) :
    ¬ InfiniteWord.IsEventuallyPeriodicOneSided (characteristicSturmian α) := by
  rintro ⟨p, hp, N₀, hper⟩
  set c₀ : ℕ := prefixCount (characteristicSturmian α) N₀
  set c : ℕ := prefixCount (fun i ↦ characteristicSturmian α (N₀ + i)) p
  have hfl : ⌊α⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hα.1.le, hα.2⟩
  have hfreq_lim : Filter.Tendsto
      (fun N : ℕ ↦ (prefixCount (characteristicSturmian α) N : ℝ) / (N : ℝ))
      Filter.atTop (nhds α) := by
    have hsub : Filter.Tendsto
        (fun N : ℕ ↦ (prefixCount (characteristicSturmian α) N : ℝ) / (N : ℝ) - α)
        Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
        tendsto_one_div_atTop_nhds_zero_nat
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hcnt : (prefixCount (characteristicSturmian α) N : ℝ) =
          (⌊((N + 1 : ℕ) : ℝ) * α⌋ : ℝ) := by
        exact_mod_cast by
          rw [prefixCount_characteristicSturmian hα.1.le hα.2 N, hfl, sub_zero]
      have habs : |(prefixCount (characteristicSturmian α) N : ℝ) - (N : ℝ) * α| ≤ 1 := by
        rw [hcnt, abs_le]
        have h1 : (⌊((N + 1 : ℕ) : ℝ) * α⌋ : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * α := Int.floor_le _
        have h2 : ((N + 1 : ℕ) : ℝ) * α < (⌊((N + 1 : ℕ) : ℝ) * α⌋ : ℝ) + 1 :=
          Int.lt_floor_add_one _
        push_cast at h1 h2 ⊢
        constructor <;> linarith [hα.1, hα.2]
      dsimp only [Function.comp_apply]
      rw [div_sub' hN_pos.ne', abs_div, abs_of_pos hN_pos]
      exact div_le_div_of_nonneg_right habs hN_pos.le
    simpa using hsub.add_const α
  have hsubseq : Filter.Tendsto (fun m : ℕ ↦ N₀ + m * p) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ ?_⟩
    have : m ≤ m * p := Nat.le_mul_of_pos_right m hp
    omega
  have hlim₁ : Filter.Tendsto
      (fun m : ℕ ↦ ((c₀ + m * c : ℕ) : ℝ) / ((N₀ + m * p : ℕ) : ℝ))
      Filter.atTop (nhds α) := by
    refine (hfreq_lim.comp hsubseq).congr fun m ↦ ?_
    simp only [Function.comp_apply]
    rw [prefixCount_add_mul_of_eventually_periodic hper m]
  have hlim₂ : Filter.Tendsto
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
    dsimp only [Pi.div_apply]; push_cast; field_simp [hm_ne]
  have heq : α = (c : ℝ) / (p : ℝ) := tendsto_nhds_unique hlim₁ hlim₂
  exact hα_irr ⟨(c : ℚ) / (p : ℚ), by push_cast; exact heq.symm⟩

end List

namespace InfiniteWord

private lemma one_sub_le_fract_iff_fract_add_lt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (y : ℝ) :
    1 - α ≤ Int.fract y ↔ Int.fract (y + α) < α := by
  have h0 : 0 ≤ Int.fract y := Int.fract_nonneg y
  have h1 : Int.fract y < 1 := Int.fract_lt_one y
  by_cases hle : 1 - α ≤ Int.fract y
  · have hfr : Int.fract (y + α) = Int.fract y + α - 1 := by
      refine Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨⌊y⌋ + 1, ?_⟩⟩
      push_cast; linarith [Int.fract_add_floor y]
    simp [hle, hfr]; linarith
  · push Not at hle
    have hfr : Int.fract (y + α) = Int.fract y + α := by
      refine Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨⌊y⌋, ?_⟩⟩
      linarith [Int.fract_add_floor y]
    simp [not_le.mpr hle, hfr]

private noncomputable def sturmianFactorWord (α x : ℝ) (L : ℕ) : List Bool :=
  List.ofFn fun j : Fin L ↦ decide (Int.fract (x + ((j.val + 1 : ℕ) : ℝ) * α) < α)

private lemma infSlice_characteristicSturmian_eq_factorWord {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (i L : ℕ) :
    infSlice (List.characteristicSturmian α) i L =
      sturmianFactorWord α (Int.fract (((i + 1 : ℕ) : ℝ) * α)) L := by
  refine List.ext_getElem (by simp [sturmianFactorWord]) fun j hj _ ↦ ?_
  rw [length_infSlice] at hj
  rw [getElem_infSlice, List.characteristicSturmian_def, List.lowerSturmian_def]
  simp only [sturmianFactorWord, List.getElem_ofFn]
  have hstep_gt : (⌊(((i + j + 1 : ℕ) + 1 : ℕ) : ℝ) * α⌋ >
      ⌊(((i + j + 1 : ℕ) : ℝ) * α)⌋) ↔
      1 - α ≤ Int.fract (((i + j + 1 : ℕ) : ℝ) * α) := by
    have hcast : (((i + j + 1 + 1 : ℕ) : ℝ) * α) = (((i + j + 1 : ℕ) : ℝ) * α) + α := by
      push_cast; ring
    have hfr0 := Int.fract_nonneg (((i + j + 1 : ℕ) : ℝ) * α)
    have hfr1 := Int.fract_lt_one (((i + j + 1 : ℕ) : ℝ) * α)
    have hsum := Int.fract_add_floor (((i + j + 1 : ℕ) : ℝ) * α)
    by_cases hle : 1 - α ≤ Int.fract (((i + j + 1 : ℕ) : ℝ) * α)
    · have hfl : ⌊(((i + j + 1 + 1 : ℕ) : ℝ) * α)⌋ =
          ⌊(((i + j + 1 : ℕ) : ℝ) * α)⌋ + 1 := by
        rw [hcast, Int.floor_eq_iff]
        push_cast at hsum hfr0 hfr1 hle ⊢
        constructor <;> linarith [hα.1, hα.2]
      rw [hfl]
      exact iff_of_true (by omega) hle
    · push Not at hle
      have hfl : ⌊(((i + j + 1 + 1 : ℕ) : ℝ) * α)⌋ = ⌊(((i + j + 1 : ℕ) : ℝ) * α)⌋ := by
        rw [hcast, Int.floor_eq_iff]; constructor <;> linarith [hα.1]
      rw [hfl]
      exact iff_of_false (by omega) (not_le.mpr hle)
  have hfr_add : Int.fract (Int.fract (((i + 1 : ℕ) : ℝ) * α) + ((j + 1 : ℕ) : ℝ) * α) =
      Int.fract ((((i + j + 1 : ℕ) : ℝ) * α) + α) := by
    have hsum := Int.fract_add_floor (((i + 1 : ℕ) : ℝ) * α)
    have h1 : Int.fract (((i + 1 : ℕ) : ℝ) * α) + ((j + 1 : ℕ) : ℝ) * α +
        (⌊((i + 1 : ℕ) : ℝ) * α⌋ : ℝ) = (((i + j + 1 : ℕ) : ℝ) * α) + α := by
      push_cast at hsum ⊢; linarith
    rw [← h1, Int.fract_add_intCast]
  have hlt_iff := one_sub_le_fract_iff_fract_add_lt hα.1 hα.2 (((i + j + 1 : ℕ) : ℝ) * α)
  rw [← hfr_add] at hlt_iff
  have hgt2 : (⌊((i + j + 1 + 1 : ℕ) : ℝ) * α⌋ > ⌊((i + j + 1 : ℕ) : ℝ) * α⌋) ↔
      Int.fract (Int.fract (((i + 1 : ℕ) : ℝ) * α) + ((j + 1 : ℕ) : ℝ) * α) < α :=
    hstep_gt.trans hlt_iff
  change decide (⌊((i + j + 1 + 1 : ℕ) : ℝ) * α⌋ > ⌊((i + j + 1 : ℕ) : ℝ) * α⌋) =
    decide (Int.fract (Int.fract (((i + 1 : ℕ) : ℝ) * α) + ((j + 1 : ℕ) : ℝ) * α) < α)
  congr 1; exact propext hgt2

private lemma fract_neg_mul_injOn {α : ℝ} (hα_irr : Irrational α) :
    Function.Injective (fun k : ℕ ↦ Int.fract (-(k : ℝ) * α)) := by
  intro a b hab
  have hdiff : ((a : ℝ) - (b : ℝ)) * α = (⌊-(b : ℝ) * α⌋ - ⌊-(a : ℝ) * α⌋ : ℤ) := by
    have ha := Int.fract_add_floor (-(a : ℝ) * α)
    have hb := Int.fract_add_floor (-(b : ℝ) * α)
    push_cast; linarith
  by_contra hne
  have hne' : (a : ℝ) - (b : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hne)
  exact hα_irr ⟨((⌊-(b : ℝ) * α⌋ - ⌊-(a : ℝ) * α⌋ : ℤ) : ℚ) / ((a : ℚ) - (b : ℚ)), by
    push_cast; rw [div_eq_iff hne']; push_cast at hdiff; linarith [hdiff]⟩

private lemma fract_neg_mul_pos {α : ℝ} (hα_irr : Irrational α) {k : ℕ} (hk : 0 < k) :
    0 < Int.fract (-(k : ℝ) * α) := by
  have hne : Int.fract (-(k : ℝ) * α) ≠ 0 := fun h0 ↦ by
    have heq : k = 0 := (fract_neg_mul_injOn hα_irr) (by simpa using h0)
    omega
  exact lt_of_le_of_ne (Int.fract_nonneg _) hne.symm

private noncomputable def sturmianCutFinset (α : ℝ) (L : ℕ) : Finset ℝ :=
  (Finset.range (L + 1)).image fun k : ℕ ↦ Int.fract (-(k : ℝ) * α)

private noncomputable def sturmianCutPoints (α : ℝ) (L : ℕ) : List ℝ :=
  (sturmianCutFinset α L).sort (· ≤ ·) ++ [1]

private lemma card_sturmianCutFinset {α : ℝ} (hα_irr : Irrational α) (L : ℕ) :
    (sturmianCutFinset α L).card = L + 1 := by
  rw [sturmianCutFinset, Finset.card_image_of_injective _ (fract_neg_mul_injOn hα_irr),
    Finset.card_range]

private lemma length_sturmianCutPoints {α : ℝ} (hα_irr : Irrational α) (L : ℕ) :
    (sturmianCutPoints α L).length = L + 2 := by
  rw [sturmianCutPoints, List.length_append, Finset.length_sort, card_sturmianCutFinset hα_irr L]
  simp

private lemma sturmianCutPoints_sortedLT (α : ℝ) (L : ℕ) :
    (sturmianCutPoints α L).SortedLT := by
  have h1 := (sturmianCutFinset α L).sortedLT_sort
  rw [sturmianCutPoints, List.sortedLT_iff_pairwise]
  refine List.pairwise_append.mpr ⟨h1.pairwise, List.pairwise_singleton _ _, ?_⟩
  intro x hx y hy
  rw [List.mem_singleton.mp hy, Finset.mem_sort] at *
  rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
  exact Int.fract_lt_one _

private lemma sturmianCutPoints_getElem_lt {α : ℝ} (L : ℕ) {i j : ℕ}
    (hij : i < j) (hj : j < (sturmianCutPoints α L).length) :
    (sturmianCutPoints α L)[i]'(by omega) < (sturmianCutPoints α L)[j]'hj :=
  (sturmianCutPoints_sortedLT α L).pairwise.rel_get_of_lt (a := ⟨i, by omega⟩) (b := ⟨j, hj⟩) hij

private lemma sturmianCutPoints_getElem_zero {α : ℝ} (hα_irr : Irrational α) (L : ℕ) :
    (sturmianCutPoints α L)[0]'(by rw [length_sturmianCutPoints hα_irr L]; omega) = 0 := by
  have hlen_s : ((sturmianCutFinset α L).sort (· ≤ ·)).length = L + 1 := by
    rw [Finset.length_sort, card_sturmianCutFinset hα_irr L]
  have hget : (sturmianCutPoints α L)[0]'(by rw [length_sturmianCutPoints hα_irr L]; omega) =
      ((sturmianCutFinset α L).sort (· ≤ ·))[0]'(by rw [hlen_s]; omega) := by
    simp only [sturmianCutPoints]; exact List.getElem_append_left (by omega)
  have hmem : ((sturmianCutFinset α L).sort (· ≤ ·))[0]'(by rw [hlen_s]; omega) ∈
      sturmianCutFinset α L :=
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  rcases Finset.mem_image.mp hmem with ⟨k₀, _, hk₀⟩
  have hnn : (0 : ℝ) ≤
      (sturmianCutPoints α L)[0]'(by rw [length_sturmianCutPoints hα_irr L]; omega) := by
    rw [hget, ← hk₀]; exact Int.fract_nonneg (-(k₀ : ℝ) * α)
  have h0_mem : (0 : ℝ) ∈ sturmianCutFinset α L :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ L), by simp⟩
  have h0_pts : (0 : ℝ) ∈ sturmianCutPoints α L :=
    List.mem_append_left [1] ((Finset.mem_sort (· ≤ ·)).mpr h0_mem)
  rcases List.getElem_of_mem h0_pts with ⟨i, hi, hi0⟩
  have hle : (sturmianCutPoints α L)[0]'(by rw [length_sturmianCutPoints hα_irr L]; omega) ≤ 0 := by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact hi0.le
    · rw [← hi0]; exact (sturmianCutPoints_getElem_lt L hpos hi).le
  linarith

private lemma sturmianCutPoints_getElem_last {α : ℝ} (hα_irr : Irrational α) (L : ℕ) :
    (sturmianCutPoints α L)[L + 1]'(by rw [length_sturmianCutPoints hα_irr L]; omega) = 1 := by
  have hlen_s : ((sturmianCutFinset α L).sort (· ≤ ·)).length = L + 1 := by
    rw [Finset.length_sort, card_sturmianCutFinset hα_irr L]
  simp only [sturmianCutPoints]
  rw [List.getElem_append_right (by omega)]
  simp [hlen_s]

private lemma sturmianCutPoints_getElem_nonneg {α : ℝ} (hα_irr : Irrational α) (L : ℕ)
    {m : ℕ} (hm : m < L + 2) :
    0 ≤ (sturmianCutPoints α L)[m]'(by rw [length_sturmianCutPoints hα_irr L]; omega) := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · rw [sturmianCutPoints_getElem_zero hα_irr L]
  · rw [← sturmianCutPoints_getElem_zero hα_irr L]
    exact (sturmianCutPoints_getElem_lt L hpos
      (by rw [length_sturmianCutPoints hα_irr L]; omega)).le

private lemma sturmianCutPoints_getElem_le_one {α : ℝ} (hα_irr : Irrational α) (L : ℕ)
    {m : ℕ} (hm : m < L + 2) :
    (sturmianCutPoints α L)[m]'(by rw [length_sturmianCutPoints hα_irr L]; omega) ≤ 1 := by
  rcases eq_or_lt_of_le (show m ≤ L + 1 by omega) with rfl | hlt
  · rw [sturmianCutPoints_getElem_last hα_irr L]
  · rw [← sturmianCutPoints_getElem_last hα_irr L]
    exact (sturmianCutPoints_getElem_lt L hlt
      (by rw [length_sturmianCutPoints hα_irr L]; omega)).le

private lemma sturmianCutPoints_no_cut_in_Ioo {α : ℝ} (hα_irr : Irrational α) (L : ℕ)
    {m : ℕ} (hm : m < L + 1) {x : ℝ}
    (hx1 : (sturmianCutPoints α L)[m]'(by rw [length_sturmianCutPoints hα_irr L]; omega) < x)
    (hx2 : x < (sturmianCutPoints α L)[m + 1]'(by rw [length_sturmianCutPoints hα_irr L]; omega)) :
    x ∉ sturmianCutFinset α L := by
  intro hx_mem
  have hx_pts : x ∈ sturmianCutPoints α L :=
    List.mem_append_left [1] ((Finset.mem_sort (· ≤ ·)).mpr hx_mem)
  rcases List.getElem_of_mem hx_pts with ⟨r, hr, hrx⟩
  rcases lt_trichotomy r m with hrm | rfl | hmr
  · have := sturmianCutPoints_getElem_lt L hrm (by rw [length_sturmianCutPoints hα_irr L]; omega)
    linarith
  · linarith
  · have hm1 : m + 1 ≤ r := hmr
    rcases eq_or_lt_of_le hm1 with rfl | hlt
    · linarith
    · have := sturmianCutPoints_getElem_lt L hlt hr; linarith

private lemma sturmianFactorWord_eq_of_no_cut {α : ℝ} (L : ℕ)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Ico (0 : ℝ) 1) (hx₂ : x₂ ∈ Set.Ico (0 : ℝ) 1) (hle : x₁ ≤ x₂)
    (hno : ∀ k ≤ L, ¬ (x₁ < Int.fract (-(k : ℝ) * α) ∧ Int.fract (-(k : ℝ) * α) ≤ x₂)) :
    sturmianFactorWord α x₁ L = sturmianFactorWord α x₂ L := by
  refine List.ext_getElem (by simp [sturmianFactorWord]) fun j hj _ ↦ ?_
  rw [sturmianFactorWord, List.length_ofFn] at hj
  simp only [sturmianFactorWord, List.getElem_ofFn]
  set t : ℕ := j + 1
  set δ : ℝ := x₂ - x₁
  have hu_lt1 : Int.fract (x₁ + (t : ℝ) * α) + δ < 1 := by
    by_contra hge1; push Not at hge1
    set x' : ℝ := x₁ + (1 - Int.fract (x₁ + (t : ℝ) * α))
    have hx'_gt : x₁ < x' := by linarith [Int.fract_lt_one (x₁ + (t : ℝ) * α)]
    have hx'_le : x' ≤ x₂ := by dsimp [x', δ] at *; linarith
    have hx'_eq : x' = Int.fract (-(t : ℝ) * α) := by
      refine (Int.fract_eq_iff.mpr ⟨by linarith [hx₁.1], by linarith [hx₂.2],
        ⟨-(⌊x₁ + (t : ℝ) * α⌋ + 1), ?_⟩⟩).symm
      push_cast; dsimp [x']; linarith [Int.fract_add_floor (x₁ + (t : ℝ) * α)]
    exact hno t (by omega) ⟨hx'_gt.trans_eq hx'_eq, hx'_eq ▸ hx'_le⟩
  have hfr2 : Int.fract (x₂ + (t : ℝ) * α) = Int.fract (x₁ + (t : ℝ) * α) + δ := by
    rw [show x₂ + (t : ℝ) * α = (x₁ + (t : ℝ) * α) + δ by dsimp [δ]; ring]
    refine Int.fract_eq_iff.mpr
      ⟨by linarith [Int.fract_nonneg (x₁ + (t : ℝ) * α), sub_nonneg.mpr hle],
        hu_lt1, ⟨⌊x₁ + (t : ℝ) * α⌋, ?_⟩⟩
    linarith [Int.fract_add_floor (x₁ + (t : ℝ) * α)]
  rw [show ((j + 1 : ℕ) : ℝ) = (t : ℝ) from rfl, hfr2]
  by_cases hlt1 : Int.fract (x₁ + (t : ℝ) * α) < α
  · have hlt2 : Int.fract (x₁ + (t : ℝ) * α) + δ < α := by
      by_contra hge_a; push Not at hge_a
      set x' : ℝ := x₁ + (α - Int.fract (x₁ + (t : ℝ) * α))
      have hx'_gt : x₁ < x' := by linarith
      have hx'_le : x' ≤ x₂ := by dsimp [x', δ] at *; linarith
      have hx'_eq : x' = Int.fract (-(j : ℝ) * α) := by
        refine (Int.fract_eq_iff.mpr ⟨by linarith [hx₁.1], by linarith [hx₂.2],
          ⟨-⌊x₁ + (t : ℝ) * α⌋, ?_⟩⟩).symm
        push_cast; dsimp [x', t]
        have hf := Int.fract_add_floor (x₁ + ((j + 1 : ℕ) : ℝ) * α)
        push_cast at hf; push_cast; linarith
      exact hno j (by omega) ⟨hx'_gt.trans_eq hx'_eq, hx'_eq ▸ hx'_le⟩
    simp [hlt1, hlt2]
  · have hge2 : ¬ Int.fract (x₁ + (t : ℝ) * α) + δ < α := by linarith [sub_nonneg.mpr hle]
    simp [hlt1, hge2]

private lemma exists_interval_of_mem_Ico {α : ℝ} (hα_irr : Irrational α) (L : ℕ)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ∃ m : Fin (L + 1),
      (sturmianCutPoints α L)[m.val]'(by rw [length_sturmianCutPoints hα_irr L]; omega) ≤ x ∧
      x < (sturmianCutPoints α L)[m.val +
          1]'(by rw [length_sturmianCutPoints hα_irr L]; omega) := by
  classical
  let P : ℕ → Prop := fun m ↦ ∃ hm : m < L + 2,
    (sturmianCutPoints α L)[m]'(by rw [length_sturmianCutPoints hα_irr L]; omega) ≤ x
  have hP0 : P 0 := ⟨by omega, by rw [sturmianCutPoints_getElem_zero hα_irr L]; exact hx.1⟩
  let S : Finset ℕ := (Finset.range (L + 1)).filter P
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP0⟩⟩
  set m := S.max' hS_ne
  have hm_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
  have hm_lt : m < L + 1 := Finset.mem_range.mp hm_mem.1
  rcases hm_mem.2 with ⟨_, hle⟩
  refine ⟨⟨m, hm_lt⟩, hle, ?_⟩
  by_contra hge; push Not at hge
  rcases eq_or_lt_of_le (show m + 1 ≤ L + 1 by omega) with hm1 | hm1
  · have h1 := sturmianCutPoints_getElem_last hα_irr L
    have hle1 : 1 ≤ x := by simpa [hm1, h1] using hge
    linarith [hx.2]
  · have hm1_S : m + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm1, ⟨by omega, hge⟩⟩
    have := Finset.le_max' S (m + 1) hm1_S
    omega

private noncomputable def sturmianIntervalMid (α : ℝ) (L : ℕ) (m : Fin (L + 1)) : ℝ :=
  ((sturmianCutPoints α L)[m.val]! + (sturmianCutPoints α L)[m.val + 1]!) / 2

private lemma sturmianIntervalMid_mem_Ioo {α : ℝ} (hα_irr : Irrational α) (L : ℕ)
    (m : Fin (L + 1)) :
    (sturmianCutPoints α L)[m.val]'(by rw [length_sturmianCutPoints hα_irr L]; omega) <
        sturmianIntervalMid α L m ∧
      sturmianIntervalMid α L m <
        (sturmianCutPoints α L)[m.val + 1]'(by rw [length_sturmianCutPoints hα_irr L]; omega) := by
  have hm1 : m.val < (sturmianCutPoints α L).length := by
    rw [length_sturmianCutPoints hα_irr L]; omega
  have hm2 : m.val + 1 < (sturmianCutPoints α L).length := by
    rw [length_sturmianCutPoints hα_irr L]; omega
  have hlt := sturmianCutPoints_getElem_lt L (Nat.lt_succ_self m.val) hm2
  rw [sturmianIntervalMid, getElem!_pos (sturmianCutPoints α L) m.val hm1,
    getElem!_pos (sturmianCutPoints α L) (m.val + 1) hm2]
  constructor <;> linarith

private lemma sturmianIntervalMid_mem_Ioo_zero_one {α : ℝ} (hα_irr : Irrational α) (L : ℕ)
    (m : Fin (L + 1)) :
    sturmianIntervalMid α L m ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := sturmianIntervalMid_mem_Ioo hα_irr L m
  have h0 := sturmianCutPoints_getElem_nonneg hα_irr L (by omega : m.val < L + 2)
  have h3 := sturmianCutPoints_getElem_le_one hα_irr L (by omega : m.val + 1 < L + 2)
  exact ⟨by linarith, by linarith⟩

private lemma sturmianIntervalMid_not_mem_cut {α : ℝ} (hα_irr : Irrational α) (L : ℕ)
    (m : Fin (L + 1)) :
    sturmianIntervalMid α L m ∉ sturmianCutFinset α L := by
  obtain ⟨h1, h2⟩ := sturmianIntervalMid_mem_Ioo hα_irr L m
  exact sturmianCutPoints_no_cut_in_Ioo hα_irr L m.isLt h1 h2

private lemma sturmianFactorWord_eq_mid_of_mem_Ioo {α : ℝ} (hα_irr : Irrational α) (L : ℕ)
    (m : Fin (L + 1)) {x : ℝ}
    (hx1 :
      (sturmianCutPoints α L)[m.val]'(by rw [length_sturmianCutPoints hα_irr L]; omega) ≤ x)
    (hx2 :
      x < (sturmianCutPoints α L)[m.val + 1]'(by rw [length_sturmianCutPoints hα_irr L]; omega)) :
    sturmianFactorWord α x L = sturmianFactorWord α (sturmianIntervalMid α L m) L := by
  have h0 := sturmianCutPoints_getElem_nonneg hα_irr L (by omega : m.val < L + 2)
  have h3 := sturmianCutPoints_getElem_le_one hα_irr L (by omega : m.val + 1 < L + 2)
  have hx_Ico : x ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hmid_Ioo := sturmianIntervalMid_mem_Ioo_zero_one hα_irr L m
  have hmid_Ico : sturmianIntervalMid α L m ∈ Set.Ico (0 : ℝ) 1 := ⟨hmid_Ioo.1.le, hmid_Ioo.2⟩
  obtain ⟨hm1, hm2⟩ := sturmianIntervalMid_mem_Ioo hα_irr L m
  rcases le_total x (sturmianIntervalMid α L m) with hle | hge
  · refine sturmianFactorWord_eq_of_no_cut L hx_Ico hmid_Ico hle fun k hk ⟨hk1, hk2⟩ ↦
      sturmianCutPoints_no_cut_in_Ioo hα_irr L m.isLt (by linarith) (by linarith)
        (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)
  · refine (sturmianFactorWord_eq_of_no_cut L hmid_Ico hx_Ico hge fun k hk ⟨hk1, hk2⟩ ↦
      sturmianCutPoints_no_cut_in_Ioo hα_irr L m.isLt (by linarith) (by linarith)
        (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)).symm

private noncomputable def sturmianIntervalWord (α : ℝ) (L : ℕ) (m : Fin (L + 1)) : List Bool :=
  sturmianFactorWord α (sturmianIntervalMid α L m) L

private lemma oneSidedLanguageOfLength_characteristicSturmian_subset {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hα_irr : Irrational α) (L : ℕ) :
    oneSidedLanguageOfLength (List.characteristicSturmian α) L ⊆
      ((Finset.univ : Finset (Fin (L + 1))).image (sturmianIntervalWord α L) :
        Set (List Bool)) := by
  rintro u ⟨i, rfl⟩
  rw [infSlice_characteristicSturmian_eq_factorWord hα i L]
  obtain ⟨m, hm1, hm2⟩ := exists_interval_of_mem_Ico hα_irr L
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, sturmianIntervalWord]
  exact ⟨m, (sturmianFactorWord_eq_mid_of_mem_Ioo hα_irr L m hm1 hm2).symm⟩

/-- For every irrational slope `α ∈ Set.Ioo 0 1` and every length `L : ℕ`, the subword complexity
of `List.characteristicSturmian α` equals `L + 1`. -/
theorem oneSidedComplexity_characteristicSturmian {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hα_irr : Irrational α) (L : ℕ) :
    oneSidedComplexity (List.characteristicSturmian α) L = L + 1 := by
  have hge := add_one_le_oneSidedComplexity_of_not_eventually_periodic
    (List.characteristicSturmian α)
    (List.characteristicSturmian_not_eventually_periodic hα hα_irr) L
  have hle : oneSidedComplexity (List.characteristicSturmian α) L ≤ L + 1 := by
    rw [oneSidedComplexity_def]
    calc
      (oneSidedLanguageOfLength (List.characteristicSturmian α) L).ncard
          ≤ (((Finset.univ : Finset (Fin (L + 1))).image
              (sturmianIntervalWord α L) : Set (List Bool))).ncard :=
            Set.ncard_le_ncard
              (oneSidedLanguageOfLength_characteristicSturmian_subset hα hα_irr L)
              (Finset.finite_toSet _)
      _ = ((Finset.univ : Finset (Fin (L + 1))).image (sturmianIntervalWord α L)).card :=
            Set.ncard_coe_finset _
      _ ≤ (Finset.univ : Finset (Fin (L + 1))).card := Finset.card_image_le
      _ = L + 1 := Finset.card_fin (L + 1)
  exact le_antisymm hle hge

private lemma sturmianIntervalWord_injective {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hα_irr : Irrational α) (L : ℕ) :
    Function.Injective (sturmianIntervalWord α L) := by
  have hge := add_one_le_oneSidedComplexity_of_not_eventually_periodic
    (List.characteristicSturmian α)
    (List.characteristicSturmian_not_eventually_periodic hα hα_irr) L
  have hcard_ge : L + 1 ≤
      ((Finset.univ : Finset (Fin (L + 1))).image (sturmianIntervalWord α L)).card := by
    rw [← Set.ncard_coe_finset]
    exact hge.trans (Set.ncard_le_ncard
      (oneSidedLanguageOfLength_characteristicSturmian_subset hα hα_irr L)
      (Finset.finite_toSet _))
  have hcard_eq : ((Finset.univ : Finset (Fin (L + 1))).image (sturmianIntervalWord α L)).card =
      (Finset.univ : Finset (Fin (L + 1))).card :=
    le_antisymm Finset.card_image_le (by simpa [Finset.card_fin] using hcard_ge)
  intro m₁ m₂ hm
  exact Finset.injOn_of_card_image_eq hcard_eq (Finset.mem_univ m₁) (Finset.mem_univ m₂) hm

private lemma oneSidedLanguageOfLength_characteristicSturmian_eq_image {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hα_irr : Irrational α) (L : ℕ) :
    oneSidedLanguageOfLength (List.characteristicSturmian α) L =
      ((Finset.univ : Finset (Fin (L + 1))).image (sturmianIntervalWord α L) :
        Set (List Bool)) := by
  refine Set.eq_of_subset_of_ncard_le
    (oneSidedLanguageOfLength_characteristicSturmian_subset hα hα_irr L) ?_
    (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Finset.card_image_of_injective _
    (sturmianIntervalWord_injective hα hα_irr L), Finset.card_fin,
    ← oneSidedComplexity_def,
    oneSidedComplexity_characteristicSturmian hα hα_irr L]

private noncomputable def sturmianReflect (α : ℝ) (L : ℕ) (x : ℝ) : ℝ :=
  Int.fract (-(L : ℝ) * α - x)

private lemma sturmianReflect_mem_Ioo_not_cut {α : ℝ} (L : ℕ)
    {x : ℝ} (hx_Ioo : x ∈ Set.Ioo (0 : ℝ) 1) (hx_cut : x ∉ sturmianCutFinset α L) :
    sturmianReflect α L x ∈ Set.Ioo (0 : ℝ) 1 ∧
      sturmianReflect α L x ∉ sturmianCutFinset α L := by
  have hne0 : sturmianReflect α L x ≠ 0 := fun h0 ↦ hx_cut <| by
    refine Finset.mem_image.mpr ⟨L, Finset.mem_range.mpr (Nat.lt_succ_self L), ?_⟩
    dsimp [sturmianReflect] at h0
    have hz : -(L : ℝ) * α - x = (⌊-(L : ℝ) * α - x⌋ : ℝ) := by
      linarith [Int.fract_add_floor (-(L : ℝ) * α - x)]
    refine Int.fract_eq_iff.mpr
      ⟨hx_Ioo.1.le, hx_Ioo.2, ⟨⌊-(L : ℝ) * α - x⌋, by linarith⟩⟩
  have hIoo : sturmianReflect α L x ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne (Int.fract_nonneg _) hne0.symm, Int.fract_lt_one _⟩
  refine ⟨hIoo, fun hmem ↦ ?_⟩
  rcases Finset.mem_image.mp hmem with ⟨k, hk, hkeq⟩
  have hkL : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  apply hx_cut
  refine Finset.mem_image.mpr ⟨L - k, Finset.mem_range.mpr (by omega), ?_⟩
  have hcast : ((L - k : ℕ) : ℝ) = (L : ℝ) - (k : ℝ) := Nat.cast_sub hkL
  have hf1 := Int.fract_add_floor (-(L : ℝ) * α - x)
  have hf2 := Int.fract_add_floor (-(k : ℝ) * α)
  dsimp [sturmianReflect] at hkeq
  refine Int.fract_eq_iff.mpr
    ⟨hx_Ioo.1.le, hx_Ioo.2, ⟨⌊-(L : ℝ) * α - x⌋ - ⌊-(k : ℝ) * α⌋, ?_⟩⟩
  rw [hcast]; push_cast; linarith

private lemma fract_sub_lt_iff {α t : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (ht_ne : t ≠ α) :
    Int.fract (α - t) < α ↔ t < α := by
  by_cases hlt : t < α
  · have hfr : Int.fract (α - t) = α - t :=
      Int.fract_eq_iff.mpr ⟨by linarith, by linarith [hα.2, ht.1], ⟨0, by simp⟩⟩
    rw [hfr]
    exact ⟨fun _ ↦ hlt, fun _ ↦ by linarith [ht.1]⟩
  · have hgt : α < t := lt_of_le_of_ne (not_lt.mp hlt) ht_ne.symm
    have hfr : Int.fract (α - t) = 1 + α - t :=
      Int.fract_eq_iff.mpr ⟨by linarith [hα.1, ht.2], by linarith, ⟨-1, by push_cast; ring⟩⟩
    rw [hfr]
    exact ⟨fun h ↦ by linarith [ht.2], fun h ↦ absurd h hlt⟩

private lemma sturmianFactorWord_reflect {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (L : ℕ)
    {x : ℝ} (hx_Ioo : x ∈ Set.Ioo (0 : ℝ) 1) (hx_cut : x ∉ sturmianCutFinset α L) :
    sturmianFactorWord α (sturmianReflect α L x) L = (sturmianFactorWord α x L).reverse := by
  refine List.ext_getElem (by simp [sturmianFactorWord]) fun j hj _ ↦ ?_
  rw [sturmianFactorWord, List.length_ofFn] at hj
  simp only [sturmianFactorWord, List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
  set r := L - 1 - j
  set t : ℝ := Int.fract (x + ((r + 1 : ℕ) : ℝ) * α)
  have ht_ne0 : t ≠ 0 := fun h0 ↦ hx_cut <| by
    refine Finset.mem_image.mpr ⟨r + 1, Finset.mem_range.mpr (by omega), ?_⟩
    have hf := Int.fract_add_floor (x + ((r + 1 : ℕ) : ℝ) * α)
    refine Int.fract_eq_iff.mpr
      ⟨hx_Ioo.1.le, hx_Ioo.2, ⟨-⌊x + ((r + 1 : ℕ) : ℝ) * α⌋, ?_⟩⟩
    dsimp [t] at h0; push_cast at h0 hf ⊢; linarith
  have ht_ne_α : t ≠ α := fun hα_eq ↦ hx_cut <| by
    refine Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (by omega), ?_⟩
    have hf := Int.fract_add_floor (x + ((r + 1 : ℕ) : ℝ) * α)
    refine Int.fract_eq_iff.mpr
      ⟨hx_Ioo.1.le, hx_Ioo.2, ⟨-⌊x + ((r + 1 : ℕ) : ℝ) * α⌋, ?_⟩⟩
    dsimp [t] at hα_eq; push_cast at hα_eq hf ⊢; linarith
  have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne (Int.fract_nonneg _) ht_ne0.symm, Int.fract_lt_one _⟩
  have hfr_lhs : Int.fract (sturmianReflect α L x + ((j + 1 : ℕ) : ℝ) * α) =
      Int.fract (α - t) := by
    have hL : (L : ℝ) = ((r + 1 : ℕ) : ℝ) + ((j : ℕ) : ℝ) := by
      exact_mod_cast (by omega : L = (r + 1) + j)
    have hsub : (sturmianReflect α L x + ((j + 1 : ℕ) : ℝ) * α) - (α - t) =
        (-⌊-(L : ℝ) * α - x⌋ - ⌊x + ((r + 1 : ℕ) : ℝ) * α⌋ : ℤ) := by
      have hf1 := Int.fract_add_floor (-(L : ℝ) * α - x)
      have hf2 := Int.fract_add_floor (x + ((r + 1 : ℕ) : ℝ) * α)
      have hj1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      dsimp [sturmianReflect, t]
      have hf1' : Int.fract (-(L : ℝ) * α - x) =
          -(L : ℝ) * α - x - (⌊-(L : ℝ) * α - x⌋ : ℝ) := by linarith
      have hf2' : Int.fract (x + ((r + 1 : ℕ) : ℝ) * α) =
          x + ((r + 1 : ℕ) : ℝ) * α - (⌊x + ((r + 1 : ℕ) : ℝ) * α⌋ : ℝ) := by linarith
      rw [hf1', hf2', hL, hj1]
      push_cast
      ring
    have hadd : sturmianReflect α L x + ((j + 1 : ℕ) : ℝ) * α =
        (α - t) + ((-⌊-(L : ℝ) * α - x⌋ - ⌊x + ((r + 1 : ℕ) : ℝ) * α⌋ : ℤ) : ℝ) := by linarith
    rw [hadd, Int.fract_add_intCast]
  rw [hfr_lhs]
  congr 1; exact propext (fract_sub_lt_iff hα ht_Ioo ht_ne_α)

private noncomputable def sturmianReflectInterval {α : ℝ} (hα_irr : Irrational α) (L : ℕ)
    (m : Fin (L + 1)) : Fin (L + 1) :=
  let y := sturmianReflect α L (sturmianIntervalMid α L m)
  have hy_Ioo : y ∈ Set.Ioo (0 : ℝ) 1 :=
    (sturmianReflect_mem_Ioo_not_cut L (sturmianIntervalMid_mem_Ioo_zero_one hα_irr L m)
      (sturmianIntervalMid_not_mem_cut hα_irr L m)).1
  (exists_interval_of_mem_Ico hα_irr L ⟨hy_Ioo.1.le, hy_Ioo.2⟩).choose

private lemma sturmianIntervalWord_reflect {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) (L : ℕ) (m : Fin (L + 1)) :
    sturmianIntervalWord α L (sturmianReflectInterval hα_irr L m) =
      (sturmianIntervalWord α L m).reverse := by
  have hy_prop := sturmianReflect_mem_Ioo_not_cut L
    (sturmianIntervalMid_mem_Ioo_zero_one hα_irr L m)
    (sturmianIntervalMid_not_mem_cut hα_irr L m)
  have hspec := (exists_interval_of_mem_Ico hα_irr L ⟨hy_prop.1.1.le, hy_prop.1.2⟩).choose_spec
  change sturmianIntervalWord α L
      (exists_interval_of_mem_Ico hα_irr L ⟨hy_prop.1.1.le, hy_prop.1.2⟩).choose = _
  rw [sturmianIntervalWord, ← sturmianFactorWord_eq_mid_of_mem_Ioo hα_irr L _ hspec.1 hspec.2]
  exact sturmianFactorWord_reflect hα L (sturmianIntervalMid_mem_Ioo_zero_one hα_irr L m)
    (sturmianIntervalMid_not_mem_cut hα_irr L m)

/-- The one-sided factor language of an irrational characteristic Sturmian word
`List.characteristicSturmian α` is closed under word reversal. -/
theorem isClosedUnderReversalOneSided_characteristicSturmian {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hα_irr : Irrational α) :
    IsClosedUnderReversalOneSided (List.characteristicSturmian α) := by
  rw [isClosedUnderReversalOneSided_iff_languageOfLength]
  intro L v hv
  rw [oneSidedLanguageOfLength_characteristicSturmian_eq_image hα hα_irr] at hv ⊢
  simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hv ⊢
  rcases hv with ⟨m, rfl⟩
  exact ⟨sturmianReflectInterval hα_irr L m, sturmianIntervalWord_reflect hα hα_irr L m⟩

end InfiniteWord

namespace List

private lemma mem_oneSidedWordFactors_iff_isFactorOfInf {β : Type*} {w : ℕ → β} {u : List β} :
    u ∈ InfiniteWord.oneSidedWordFactors w ↔ IsFactorOfInf u w := by
  rw [InfiniteWord.mem_oneSidedWordFactors_iff, isFactorOfInf_iff]
  constructor <;> rintro ⟨i, hi⟩ <;> refine ⟨i, ?_⟩
  · rw [← hi]; exact ext_getElem (by simp) fun j _ _ ↦ by simp
  · rw [← hi]; exact ext_getElem (by simp) fun j _ _ ↦ by simp

/-- A finite binary word `u` is a factor of `List.characteristicSturmian α` if and only if
`u.reverse` is a factor of `List.characteristicSturmian α`. -/
theorem isFactorOfInf_characteristicSturmian_reverse_iff {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hα_irr : Irrational α) {u : List Bool} :
    IsFactorOfInf u.reverse (characteristicSturmian α) ↔
      IsFactorOfInf u (characteristicSturmian α) := by
  have hcl := InfiniteWord.isClosedUnderReversalOneSided_iff.mp
    (InfiniteWord.isClosedUnderReversalOneSided_characteristicSturmian hα hα_irr)
  constructor
  · intro h
    have hrev := hcl u.reverse (mem_oneSidedWordFactors_iff_isFactorOfInf.mpr h)
    rw [List.reverse_reverse] at hrev
    exact mem_oneSidedWordFactors_iff_isFactorOfInf.mp hrev
  · intro h
    exact mem_oneSidedWordFactors_iff_isFactorOfInf.mp
      (hcl u (mem_oneSidedWordFactors_iff_isFactorOfInf.mpr h))

end List

/-! ### 3. Droubay–Pirillo Theorem for Characteristic Sturmian Words -/

namespace InfiniteWord

section DroubayPirillo

private lemma sturmianReflect_eq_const_sub_on_interval {α : ℝ} (hα_irr : Irrational α) (L : ℕ)
    (m : Fin (L + 1)) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ Set.Ioo
      ((sturmianCutPoints α L)[m.val]'(by rw [length_sturmianCutPoints hα_irr L]; omega))
      ((sturmianCutPoints α L)[m.val + 1]'(by rw [length_sturmianCutPoints hα_irr L]; omega)))
    (hx₂ : x₂ ∈ Set.Ioo
      ((sturmianCutPoints α L)[m.val]'(by rw [length_sturmianCutPoints hα_irr L]; omega))
      ((sturmianCutPoints α L)[m.val + 1]'(by rw [length_sturmianCutPoints hα_irr L]; omega))) :
    ⌊-(L : ℝ) * α - x₁⌋ = ⌊-(L : ℝ) * α - x₂⌋ := by
  wlog hle : x₁ ≤ x₂ generalizing x₁ x₂
  · exact (this hx₂ hx₁ (le_of_not_ge hle)).symm
  have hfl_le : ⌊-(L : ℝ) * α - x₂⌋ ≤ ⌊-(L : ℝ) * α - x₁⌋ := Int.floor_mono (by linarith)
  by_contra hne
  have hlt : ⌊-(L : ℝ) * α - x₂⌋ < ⌊-(L : ℝ) * α - x₁⌋ := lt_of_le_of_ne hfl_le (Ne.symm hne)
  set z : ℤ := ⌊-(L : ℝ) * α - x₁⌋
  have hz_le1 : (z : ℝ) ≤ -(L : ℝ) * α - x₁ := Int.floor_le _
  have hz_gt2 : -(L : ℝ) * α - x₂ < (z : ℝ) := by
    have h1 : -(L : ℝ) * α - x₂ < (⌊-(L : ℝ) * α - x₂⌋ + 1 : ℤ) := by
      push_cast; exact Int.lt_floor_add_one _
    have h2 : (⌊-(L : ℝ) * α - x₂⌋ + 1 : ℤ) ≤ z := by omega
    have h3 : ((⌊-(L : ℝ) * α - x₂⌋ + 1 : ℤ) : ℝ) ≤ (z : ℝ) := Int.cast_le.mpr h2
    linarith
  set x' : ℝ := -(L : ℝ) * α - (z : ℝ)
  have hx'1 : x₁ ≤ x' := by dsimp [x']; linarith
  have hx'2 : x' < x₂ := by dsimp [x']; linarith
  have h0 := sturmianCutPoints_getElem_nonneg hα_irr L (by omega : m.val < L + 2)
  have h3 := sturmianCutPoints_getElem_le_one hα_irr L (by omega : m.val + 1 < L + 2)
  have hx'_mem : x' ∈ sturmianCutFinset α L := by
    refine Finset.mem_image.mpr ⟨L, Finset.mem_range.mpr (Nat.lt_succ_self L), ?_⟩
    refine Int.fract_eq_iff.mpr
      ⟨by linarith [h0, hx₁.1, hx'1], by linarith [h3, hx₂.2, hx'2], ⟨z, ?_⟩⟩
    dsimp [x']; ring
  exact sturmianCutPoints_no_cut_in_Ioo hα_irr L m.isLt (lt_of_lt_of_le hx₁.1 hx'1)
    (lt_trans hx'2 hx₂.2) hx'_mem

private lemma sturmianReflectInterval_self_iff {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) (L : ℕ) (m : Fin (L + 1)) :
    sturmianReflectInterval hα_irr L m = m ↔
      ∃ x ∈ Set.Ioo
        ((sturmianCutPoints α L)[m.val]'(by rw [length_sturmianCutPoints hα_irr L]; omega))
        ((sturmianCutPoints α L)[m.val + 1]'(by rw [length_sturmianCutPoints hα_irr L]; omega)),
        sturmianReflect α L x = x := by
  set a := (sturmianCutPoints α L)[m.val]'(by rw [length_sturmianCutPoints hα_irr L]; omega)
  set b := (sturmianCutPoints α L)[m.val + 1]'(by rw [length_sturmianCutPoints hα_irr L]; omega)
  set x₀ := sturmianIntervalMid α L m
  have hx₀_Ioo : x₀ ∈ Set.Ioo a b := sturmianIntervalMid_mem_Ioo hα_irr L m
  have ha0 : 0 ≤ a := sturmianCutPoints_getElem_nonneg hα_irr L (by omega : m.val < L + 2)
  have hb1 : b ≤ 1 := sturmianCutPoints_getElem_le_one hα_irr L (by omega : m.val + 1 < L + 2)
  constructor
  · intro heq
    set y₀ := sturmianReflect α L x₀
    have hy₀_Ioo : y₀ ∈ Set.Ioo a b := by
      have hy_prop := sturmianReflect_mem_Ioo_not_cut L
        (sturmianIntervalMid_mem_Ioo_zero_one hα_irr L m)
        (sturmianIntervalMid_not_mem_cut hα_irr L m)
      have hspec :=
        (exists_interval_of_mem_Ico hα_irr L ⟨hy_prop.1.1.le, hy_prop.1.2⟩).choose_spec
      set r := sturmianReflectInterval hα_irr L m
      have hr : r = m := heq
      have hr1 : (sturmianCutPoints α L)[r.val]'(by
          rw [length_sturmianCutPoints hα_irr L]; omega) ≤ y₀ := hspec.1
      have hr2 : y₀ < (sturmianCutPoints α L)[r.val + 1]'(by
          rw [length_sturmianCutPoints hα_irr L]; omega) := hspec.2
      have hle_a : a ≤ y₀ := by simpa [a, hr] using hr1
      have hlt_b : y₀ < b := by simpa [b, hr] using hr2
      have hne_a : y₀ ≠ a := fun hya ↦ hy_prop.2 <| by
        have ha_mem : a ∈ sturmianCutPoints α L := List.getElem_mem _
        change y₀ ∈ sturmianCutFinset α L
        rw [hya]
        rcases List.mem_append.mp ha_mem with h_sort | h_one
        · exact (Finset.mem_sort (· ≤ ·)).mp h_sort
        · exfalso; rw [List.mem_singleton.mp h_one] at hya; linarith [hy_prop.1.2]
      exact ⟨lt_of_le_of_ne hle_a hne_a.symm, hlt_b⟩
    set x_star : ℝ := (x₀ + y₀) / 2
    have hx_star_Ioo : x_star ∈ Set.Ioo a b := by
      dsimp [x_star]; exact ⟨by linarith [hx₀_Ioo.1, hy₀_Ioo.1], by linarith [hx₀_Ioo.2, hy₀_Ioo.2]⟩
    refine ⟨x_star, hx_star_Ioo, ?_⟩
    have hy₀_val : y₀ = -(L : ℝ) * α - x₀ - (⌊-(L : ℝ) * α - x₀⌋ : ℝ) := by
      have hf := Int.fract_add_floor (-(L : ℝ) * α - x₀)
      change Int.fract (-(L : ℝ) * α - x₀) = _
      linarith
    have hx_star_eq : x_star = (-(L : ℝ) * α - (⌊-(L : ℝ) * α - x₀⌋ : ℝ)) / 2 := by
      dsimp [x_star]; rw [hy₀_val]; ring
    dsimp [sturmianReflect]
    refine Int.fract_eq_iff.mpr ⟨by linarith [hx_star_Ioo.1], by linarith [hx_star_Ioo.2],
      ⟨⌊-(L : ℝ) * α - x₀⌋, ?_⟩⟩
    rw [hx_star_eq]; ring
  · rintro ⟨x, hx_Ioo, hx_fix⟩
    have hword_x := sturmianFactorWord_eq_mid_of_mem_Ioo hα_irr L m hx_Ioo.1.le hx_Ioo.2
    have hx_Ioo01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx_Ioo.1], by linarith [hx_Ioo.2]⟩
    have hx_not_cut := sturmianCutPoints_no_cut_in_Ioo hα_irr L m.isLt hx_Ioo.1 hx_Ioo.2
    have hrev := sturmianFactorWord_reflect hα L hx_Ioo01 hx_not_cut
    rw [hx_fix, hword_x] at hrev
    change sturmianIntervalWord α L m = (sturmianIntervalWord α L m).reverse at hrev
    rw [← sturmianIntervalWord_reflect hα hα_irr L m] at hrev
    exact (sturmianIntervalWord_injective hα hα_irr L hrev).symm

private lemma sturmianReflect_fixed_eq_of_mem_Ioo {α : ℝ} (hα_irr : Irrational α) (L : ℕ)
    (m : Fin (L + 1)) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ Set.Ioo
      ((sturmianCutPoints α L)[m.val]'(by rw [length_sturmianCutPoints hα_irr L]; omega))
      ((sturmianCutPoints α L)[m.val + 1]'(by rw [length_sturmianCutPoints hα_irr L]; omega)))
    (hx₂ : x₂ ∈ Set.Ioo
      ((sturmianCutPoints α L)[m.val]'(by rw [length_sturmianCutPoints hα_irr L]; omega))
      ((sturmianCutPoints α L)[m.val + 1]'(by rw [length_sturmianCutPoints hα_irr L]; omega)))
    (hf₁ : sturmianReflect α L x₁ = x₁) (hf₂ : sturmianReflect α L x₂ = x₂) :
    x₁ = x₂ := by
  have hfl := sturmianReflect_eq_const_sub_on_interval hα_irr L m hx₁ hx₂
  have h1 := Int.fract_add_floor (-(L : ℝ) * α - x₁)
  have h2 := Int.fract_add_floor (-(L : ℝ) * α - x₂)
  dsimp [sturmianReflect] at hf₁ hf₂
  rw [hf₁] at h1
  rw [hf₂] at h2
  rw [hfl] at h1
  linarith

private noncomputable def sturmianReflectFixedSet (α : ℝ) (L : ℕ) : Finset ℝ :=
  {Int.fract (-(L : ℝ) * α) / 2, (Int.fract (-(L : ℝ) * α) + 1) / 2} \ sturmianCutFinset α L

private lemma mem_sturmianReflectFixedSet_iff {α : ℝ} (hα_irr : Irrational α) {L : ℕ}
    (hL : 1 ≤ L) {x : ℝ} :
    x ∈ sturmianReflectFixedSet α L ↔
      x ∈ Set.Ioo (0 : ℝ) 1 ∧ x ∉ sturmianCutFinset α L ∧ sturmianReflect α L x = x := by
  set θ : ℝ := Int.fract (-(L : ℝ) * α)
  have hθ_pos : 0 < θ := fract_neg_mul_pos hα_irr (by omega)
  have hθ_lt1 : θ < 1 := Int.fract_lt_one _
  constructor
  · intro hx
    rw [sturmianReflectFixedSet, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with ⟨rfl | rfl, hx_cut⟩
    · have hx_Ioo : θ / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      refine ⟨hx_Ioo, hx_cut, ?_⟩
      dsimp [sturmianReflect]
      refine Int.fract_eq_iff.mpr ⟨hx_Ioo.1.le, hx_Ioo.2, ⟨⌊-(L : ℝ) * α⌋, ?_⟩⟩
      linarith [Int.fract_add_floor (-(L : ℝ) * α)]
    · have hx_Ioo : (θ + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      refine ⟨hx_Ioo, hx_cut, ?_⟩
      dsimp [sturmianReflect]
      refine Int.fract_eq_iff.mpr ⟨hx_Ioo.1.le, hx_Ioo.2, ⟨⌊-(L : ℝ) * α⌋ - 1, ?_⟩⟩
      push_cast; linarith [Int.fract_add_floor (-(L : ℝ) * α)]
  · rintro ⟨hx_Ioo, hx_cut, hx_fix⟩
    rw [sturmianReflectFixedSet, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, hx_cut⟩
    dsimp [sturmianReflect] at hx_fix
    have hf1 := Int.fract_add_floor (-(L : ℝ) * α - x)
    have hf2 := Int.fract_add_floor (-(L : ℝ) * α)
    set k : ℤ := ⌊-(L : ℝ) * α⌋ - ⌊-(L : ℝ) * α - x⌋
    have hk_eq : (k : ℝ) = 2 * x - θ := by push_cast [k]; linarith
    have hk_int : k = 0 ∨ k = 1 := by
      have hk1 : -1 < k := by exact_mod_cast (by linarith [hx_Ioo.1] : (-1 : ℝ) < (k : ℝ))
      have hk2 : k < 2 := by exact_mod_cast (by linarith [hx_Ioo.2] : (k : ℝ) < 2)
      omega
    rcases hk_int with hk0 | hk1
    · left; rw [hk0, Int.cast_zero] at hk_eq; linarith
    · right; rw [hk1, Int.cast_one] at hk_eq; linarith

private lemma card_sturmianReflectFixedSet {α : ℝ} (hα_irr : Irrational α) {L : ℕ} (hL : 1 ≤ L) :
    (sturmianReflectFixedSet α L).card = if Odd L then 2 else 1 := by
  set θ : ℝ := Int.fract (-(L : ℝ) * α)
  set x₁ : ℝ := θ / 2
  set x₂ : ℝ := (θ + 1) / 2
  have hx_ne : x₁ ≠ x₂ := by dsimp [x₁, x₂]; linarith
  have hθ_pos : 0 < θ := fract_neg_mul_pos hα_irr (by omega)
  have hθ_lt1 : θ < 1 := Int.fract_lt_one _
  have h_only_half : ∀ x ∈ ({x₁, x₂} : Finset ℝ), x ∈ sturmianCutFinset α L →
      ∃ j : ℕ, j ≤ L ∧ 2 * j = L ∧ x = Int.fract (-(j : ℝ) * α) := by
    intro x hx hcut
    rcases Finset.mem_image.mp hcut with ⟨j, hj, rfl⟩
    have hjL : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hx_fix : ∃ z : ℤ, 2 * Int.fract (-(j : ℝ) * α) + (L : ℝ) * α = (z : ℝ) := by
      rcases Finset.mem_insert.mp hx with h1 | h2
      · have h1' : Int.fract (-(j : ℝ) * α) = θ / 2 := by simpa [x₁] using h1
        refine ⟨-⌊-(L : ℝ) * α⌋, ?_⟩
        push_cast; linarith [Int.fract_add_floor (-(L : ℝ) * α)]
      · have h2' : Int.fract (-(j : ℝ) * α) = (θ + 1) / 2 := by simpa [x₂] using h2
        refine ⟨1 - ⌊-(L : ℝ) * α⌋, ?_⟩
        push_cast; linarith [Int.fract_add_floor (-(L : ℝ) * α)]
    rcases hx_fix with ⟨z, hz⟩
    have hmul : ((2 * (j : ℤ) - (L : ℤ)) : ℤ) * α = (-2 * ⌊-(j : ℝ) * α⌋ - z : ℤ) := by
      push_cast; linarith [Int.fract_add_floor (-(j : ℝ) * α)]
    have h2j_eq : 2 * (j : ℤ) = (L : ℤ) := by
      by_contra hne
      have hneR : (2 * (j : ℝ) - (L : ℝ)) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
      exact hα_irr ⟨((-2 * ⌊-(j : ℝ) * α⌋ - z : ℤ) : ℚ) /
        (((2 * (j : ℤ) - (L : ℤ)) : ℤ) : ℚ), by
        push_cast; rw [div_eq_iff hneR]; push_cast at hmul; linarith [hmul]⟩
    exact ⟨j, hjL, by omega, rfl⟩
  by_cases hodd : Odd L
  · simp only [hodd, ↓reduceIte]
    have hdisj : _root_.Disjoint ({x₁, x₂} : Finset ℝ) (sturmianCutFinset α L) :=
      Finset.disjoint_left.mpr fun x hx hcut ↦ by
        rcases h_only_half x hx hcut with ⟨j, _, hj2, _⟩
        obtain ⟨k, hk⟩ := hodd; omega
    rw [sturmianReflectFixedSet, Finset.sdiff_eq_self_of_disjoint hdisj, Finset.card_pair hx_ne]
  · simp only [hodd, ↓reduceIte]
    obtain ⟨j₀, hj₀⟩ := Nat.not_odd_iff_even.mp hodd
    have hj₀_L : 2 * j₀ = L := by omega
    set c : ℝ := Int.fract (-(j₀ : ℝ) * α)
    have hc_cut : c ∈ sturmianCutFinset α L :=
      Finset.mem_image.mpr ⟨j₀, Finset.mem_range.mpr (by omega), rfl⟩
    have hc_Ioo : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨fract_neg_mul_pos hα_irr (by omega), Int.fract_lt_one _⟩
    have hc_in_pair : c = x₁ ∨ c = x₂ := by
      have hL_cast : -(L : ℝ) * α = 2 * (-(j₀ : ℝ) * α) := by
        have h : (L : ℝ) = 2 * (j₀ : ℝ) := by exact_mod_cast hj₀_L.symm
        rw [h]; ring
      have hf1 := Int.fract_add_floor (-(j₀ : ℝ) * α)
      have hf2 := Int.fract_add_floor (-(L : ℝ) * α)
      rw [hL_cast] at hf2
      set k : ℤ := ⌊-(L : ℝ) * α⌋ - 2 * ⌊-(j₀ : ℝ) * α⌋
      have hk_eq : (k : ℝ) = 2 * c - θ := by
        dsimp [c, θ]
        push_cast [k]
        rw [hL_cast]
        linarith [hf1, hf2]
      have hk_int : k = 0 ∨ k = 1 := by
        have hk1 : -1 < k := by exact_mod_cast (by linarith [hc_Ioo.1] : (-1 : ℝ) < (k : ℝ))
        have hk2 : k < 2 := by exact_mod_cast (by linarith [hc_Ioo.2] : (k : ℝ) < 2)
        omega
      rcases hk_int with hk0 | hk1
      · left; rw [hk0, Int.cast_zero] at hk_eq; dsimp [x₁]; linarith
      · right; rw [hk1, Int.cast_one] at hk_eq; dsimp [x₂]; linarith
    rcases hc_in_pair with hc1 | hc2
    · have h1_cut : x₁ ∈ sturmianCutFinset α L := hc1 ▸ hc_cut
      have h2_not_cut : x₂ ∉ sturmianCutFinset α L := fun h2 ↦ by
        rcases h_only_half x₂ (by simp) h2 with ⟨j, _, hj2, hjx⟩
        have hjj₀ : j = j₀ := by omega
        subst hjj₀; exact hx_ne (hc1.symm.trans hjx.symm)
      have hsdiff : sturmianReflectFixedSet α L = {x₂} := by
        ext x
        simp only [sturmianReflectFixedSet, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_singleton]
        exact ⟨fun ⟨h, hnot⟩ ↦ h.elim (fun hx1 ↦ absurd (hx1 ▸ h1_cut) hnot) id,
          fun h ↦ h ▸ ⟨Or.inr rfl, h2_not_cut⟩⟩
      rw [hsdiff, Finset.card_singleton]
    · have h2_cut : x₂ ∈ sturmianCutFinset α L := hc2 ▸ hc_cut
      have h1_not_cut : x₁ ∉ sturmianCutFinset α L := fun h1 ↦ by
        rcases h_only_half x₁ (by simp) h1 with ⟨j, _, hj2, hjx⟩
        have hjj₀ : j = j₀ := by omega
        subst hjj₀; exact hx_ne (hjx.trans hc2)
      have hsdiff : sturmianReflectFixedSet α L = {x₁} := by
        ext x
        simp only [sturmianReflectFixedSet, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_singleton]
        exact ⟨fun ⟨h, hnot⟩ ↦ h.elim id (fun hx2 ↦ absurd (hx2 ▸ h2_cut) hnot),
          fun h ↦ h ▸ ⟨Or.inl rfl, h1_not_cut⟩⟩
      rw [hsdiff, Finset.card_singleton]

/-- **Droubay–Pirillo Theorem**: for every irrational slope `α ∈ Set.Ioo 0 1` and every positive
length `L ≥ 1`, the characteristic Sturmian word `List.characteristicSturmian α` has `2`
palindromic factors of length `L` if `L` is odd, and `1` palindromic factor of length `L` if `L`
is even. -/
theorem oneSidedPalindromeComplexity_characteristicSturmian_eq {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hα_irr : Irrational α) {L : ℕ} (hL : 1 ≤ L) :
    oneSidedPalindromeComplexity (List.characteristicSturmian α) L =
      if Odd L then 2 else 1 := by
  classical
  have hpal_set :
      oneSidedPalindromicLanguageOfLength (List.characteristicSturmian α) L =
        (((Finset.univ.filter
            (fun m : Fin (L + 1) ↦ sturmianReflectInterval hα_irr L m = m)).image
          (sturmianIntervalWord α L) : Finset (List Bool)) : Set (List Bool)) := by
    ext u
    rw [mem_oneSidedPalindromicLanguageOfLength_iff,
      oneSidedLanguageOfLength_characteristicSturmian_eq_image hα hα_irr L]
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨m, rfl⟩, hpal⟩
      refine ⟨m, ?_, rfl⟩
      have hrev := hpal.reverse_eq
      rw [← sturmianIntervalWord_reflect hα hα_irr L m] at hrev
      exact sturmianIntervalWord_injective hα hα_irr L hrev
    · rintro ⟨m, hm, rfl⟩
      refine ⟨⟨m, rfl⟩, List.Palindrome.of_reverse_eq ?_⟩
      rw [← sturmianIntervalWord_reflect hα hα_irr L m, hm]
  rw [oneSidedPalindromeComplexity_def, hpal_set, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ (sturmianIntervalWord_injective hα hα_irr L)]
  set P_idx : Finset (Fin (L + 1)) :=
    Finset.univ.filter (fun m : Fin (L + 1) ↦ sturmianReflectInterval hα_irr L m = m)
  let pick : Fin (L + 1) → ℝ := fun m ↦
    if h : ∃ x ∈ Set.Ioo
        ((sturmianCutPoints α L)[m.val]'(by rw [length_sturmianCutPoints hα_irr L]; omega))
        ((sturmianCutPoints α L)[m.val + 1]'(by rw [length_sturmianCutPoints hα_irr L]; omega)),
        sturmianReflect α L x = x
      then h.choose else 0
  have hpick_eq : ∀ (m : Fin (L + 1))
      (hex : ∃ x ∈ Set.Ioo
        ((sturmianCutPoints α L)[m.val]'(by rw [length_sturmianCutPoints hα_irr L]; omega))
        ((sturmianCutPoints α L)[m.val + 1]'(by rw [length_sturmianCutPoints hα_irr L]; omega)),
        sturmianReflect α L x = x), pick m = hex.choose := fun m hex ↦ by
      simp only [pick, hex, ↓reduceDIte]
  have hbij : P_idx.card = (sturmianReflectFixedSet α L).card := by
    refine Finset.card_bij (fun m _ ↦ pick m) ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter] at hm
      have hex := (sturmianReflectInterval_self_iff hα hα_irr L m).mp hm.2
      rw [hpick_eq m hex]
      rcases hex.choose_spec with ⟨hx_Ioo, hx_fix⟩
      have ha0 := sturmianCutPoints_getElem_nonneg hα_irr L (by omega : m.val < L + 2)
      have hb1 := sturmianCutPoints_getElem_le_one hα_irr L (by omega : m.val + 1 < L + 2)
      exact (mem_sturmianReflectFixedSet_iff hα_irr hL).mpr
        ⟨⟨by linarith [hx_Ioo.1], by linarith [hx_Ioo.2]⟩,
          sturmianCutPoints_no_cut_in_Ioo hα_irr L m.isLt hx_Ioo.1 hx_Ioo.2, hx_fix⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_filter] at hm₁ hm₂
      have hex₁ := (sturmianReflectInterval_self_iff hα hα_irr L m₁).mp hm₁.2
      have hex₂ := (sturmianReflectInterval_self_iff hα hα_irr L m₂).mp hm₂.2
      rw [hpick_eq m₁ hex₁, hpick_eq m₂ hex₂] at heq
      have hx₁ := hex₁.choose_spec.1
      have hx₂ := hex₂.choose_spec.1
      rw [← heq] at hx₂
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : (sturmianCutPoints α L)[m₁.val + 1]'(by
            rw [length_sturmianCutPoints hα_irr L]; omega) ≤
            (sturmianCutPoints α L)[m₂.val]'(by
              rw [length_sturmianCutPoints hα_irr L]; omega) := by
          rcases eq_or_lt_of_le (show m₁.val + 1 ≤ m₂.val by omega) with he | hlt'
          · simp [he]
          · exact (sturmianCutPoints_getElem_lt L hlt'
              (by rw [length_sturmianCutPoints hα_irr L]; omega)).le
        linarith [hx₁.2, hx₂.1]
      · have hle : (sturmianCutPoints α L)[m₂.val + 1]'(by
            rw [length_sturmianCutPoints hα_irr L]; omega) ≤
            (sturmianCutPoints α L)[m₁.val]'(by
              rw [length_sturmianCutPoints hα_irr L]; omega) := by
          rcases eq_or_lt_of_le (show m₂.val + 1 ≤ m₁.val by omega) with he | hlt'
          · simp [he]
          · exact (sturmianCutPoints_getElem_lt L hlt'
              (by rw [length_sturmianCutPoints hα_irr L]; omega)).le
        linarith [hx₁.1, hx₂.2]
    · intro x hx
      rcases (mem_sturmianReflectFixedSet_iff hα_irr hL).mp hx with ⟨hx_Ioo, hx_cut, hx_fix⟩
      obtain ⟨m, hm1, hm2⟩ := exists_interval_of_mem_Ico hα_irr L ⟨hx_Ioo.1.le, hx_Ioo.2⟩
      have hm_lt : x ≠ (sturmianCutPoints α L)[m.val]'(by
          rw [length_sturmianCutPoints hα_irr L]; omega) := fun heq ↦ by
        have hmem := List.getElem_mem (l := sturmianCutPoints α L) (n := m.val)
          (by rw [length_sturmianCutPoints hα_irr L]; omega)
        rw [← heq] at hmem
        rcases List.mem_append.mp hmem with h_sort | h_one
        · exact hx_cut ((Finset.mem_sort (· ≤ ·)).mp h_sort)
        · linarith [hx_Ioo.2, List.mem_singleton.mp h_one]
      have hx_open : x ∈ Set.Ioo
          ((sturmianCutPoints α L)[m.val]'(by rw [length_sturmianCutPoints hα_irr L]; omega))
          ((sturmianCutPoints α L)[m.val + 1]'(by rw [length_sturmianCutPoints hα_irr L]; omega)) :=
        ⟨lt_of_le_of_ne hm1 hm_lt.symm, hm2⟩
      have hm_fix : sturmianReflectInterval hα_irr L m = m :=
        (sturmianReflectInterval_self_iff hα hα_irr L m).mpr ⟨x, hx_open, hx_fix⟩
      refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm_fix⟩, ?_⟩
      have hex : ∃ y ∈ Set.Ioo
          ((sturmianCutPoints α L)[m.val]'(by rw [length_sturmianCutPoints hα_irr L]; omega))
          ((sturmianCutPoints α L)[m.val + 1]'(by rw [length_sturmianCutPoints hα_irr L]; omega)),
          sturmianReflect α L y = y := ⟨x, hx_open, hx_fix⟩
      rw [hpick_eq m hex]
      exact sturmianReflect_fixed_eq_of_mem_Ioo hα_irr L m hex.choose_spec.1 hx_open
        hex.choose_spec.2 hx_fix
  rw [hbij, card_sturmianReflectFixedSet hα_irr hL]

/-- For every length `L ≥ 1`, the infinite Fibonacci word `List.fibonacciWord` has
`2` palindromic factors of length `L` if `L` is odd, and `1` if `L` is even. -/
theorem oneSidedPalindromeComplexity_fibonacciWord {L : ℕ} (hL : 1 ≤ L) :
    oneSidedPalindromeComplexity List.fibonacciWord L = if Odd L then 2 else 1 := by
  rw [← List.characteristicSturmian_one_sub_inv_goldenRatio_eq]
  exact oneSidedPalindromeComplexity_characteristicSturmian_eq
    List.one_sub_inv_goldenRatio_mem_Ioo List.irrational_one_sub_inv_goldenRatio hL

end DroubayPirillo

end InfiniteWord
