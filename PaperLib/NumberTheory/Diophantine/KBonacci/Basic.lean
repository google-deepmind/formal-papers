module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Generalized Fibonacci Sequences and Dominance Inequalities

This module develops the foundational arithmetic theory of the **$k$-generalized Fibonacci** (or
**$k$-bonacci**) sequence `PaperLib.Nat.kBonacci k n` ($F_n^{(k)}$), its order-$3$ specialization
`PaperLib.Nat.tribonacci n` ($T_n = F_n^{(3)}$), and the auxiliary threshold sequence
`PaperLib.Nat.tribonacciStar n` ($T_n^{\star}$).

For $k = 0$, $F_n^{(0)} = 0$ for all $n \in \mathbb{N}$. For $k \ge 1$, the sequence satisfies the
initial conditions $F_0^{(k)} = \cdots = F_{k-2}^{(k)} = 0$, $F_{k-1}^{(k)} = 1$, and the order-$k$
linear recurrence $F_n^{(k)} = \sum_{j = n - k}^{n - 1} F_j^{(k)}$ for $n \ge k$. When $k = 2$,
`PaperLib.Nat.kBonacci 2` coincides with `Nat.fib`.

## Main declarations

* `PaperLib.Nat.kBonacci`, `PaperLib.Nat.kBonacci_def`, `PaperLib.Nat.kBonacci_zero_left`,
  `PaperLib.Nat.kBonacci_one_left`, `PaperLib.Nat.kBonacci_eq_zero_of_lt`,
  `PaperLib.Nat.kBonacci_sub_one`, `PaperLib.Nat.kBonacci_eq_sum`,
  `PaperLib.Nat.kBonacci_add_eq_sum`, `PaperLib.Nat.kBonacci_two_eq_fib`: the $k$-generalized
  Fibonacci sequence, its piecewise characterization, recurrence equations, and identification with
  `Nat.fib` at $k = 2$.
* `PaperLib.Nat.tribonacci`, `PaperLib.Nat.tribonacci_def`, `PaperLib.Nat.tribonacci_zero`,
  `PaperLib.Nat.tribonacci_one`, `PaperLib.Nat.tribonacci_two`,
  `PaperLib.Nat.tribonacci_add_three`, `PaperLib.Nat.tribonacci_three`,
  `PaperLib.Nat.tribonacci_four`, `PaperLib.Nat.tribonacci_five`, `PaperLib.Nat.tribonacci_six`,
  `PaperLib.Nat.tribonacci_seven`: the Tribonacci sequence $T_n = F_n^{(3)}$ and its initial
  values.
* `PaperLib.Nat.tribonacciStar`, `PaperLib.Nat.tribonacciStar_def`,
  `PaperLib.Nat.tribonacciStar_two`, `PaperLib.Nat.tribonacciStar_succ`,
  `PaperLib.Nat.two_mul_tribonacciStar`, `PaperLib.Nat.tribonacciStar_eq_div`,
  `PaperLib.Nat.one_le_tribonacciStar`: the sequence $T_n^{\star} = 1 + \sum_{j = 2}^{n - 1} T_j$
  and its closed form $(T_{n+1} + T_{n-1} + 1) / 2$ for $n \ge 2$.
* `PaperLib.Nat.kBonacci_add_eq_two_pow`, `PaperLib.Nat.kBonacci_eq_two_pow_sub`,
  `PaperLib.Nat.kBonacci_pos_iff`, `PaperLib.Nat.kBonacci_pos`, `PaperLib.Nat.tribonacci_pos`,
  `PaperLib.Nat.kBonacci_le_succ`, `PaperLib.Nat.kBonacci_mono`, `PaperLib.Nat.kBonacci_lt_succ`,
  `PaperLib.Nat.kBonacci_strictMonoOn`, `PaperLib.Nat.tribonacci_mono`,
  `PaperLib.Nat.tribonacci_lt_succ`, `PaperLib.Nat.tribonacci_strictMonoOn`: initial powers of two,
  positivity, monotonicity, and strict monotonicity on $[k, \infty)$.
* `PaperLib.Nat.kBonacci_succ_le_two_mul`, `PaperLib.Nat.kBonacci_succ_le_two_mul_of_le`,
  `PaperLib.Nat.not_kBonacci_sub_one_le_two_mul`, `PaperLib.Nat.sum_range_succ_kBonacci_lt`,
  `PaperLib.Nat.sum_Icc_kBonacci_lt`, `PaperLib.Nat.not_sum_range_succ_kBonacci_lt_one`: doubling
  and partial-sum dominance inequalities with sharpness witnesses.
* `PaperLib.Nat.mul_sum_range_succ_kBonacci`, `PaperLib.Nat.sum_range_succ_kBonacci_eq_div`,
  `PaperLib.Nat.sum_range_succ_kBonacci_two`, `PaperLib.Nat.two_mul_sum_range_succ_tribonacci`,
  `PaperLib.Nat.sum_range_succ_tribonacci_eq_div`,
  `PaperLib.Nat.three_mul_sum_range_succ_kBonacci_four`,
  `PaperLib.Nat.sum_range_succ_kBonacci_four_eq_div`,
  `PaperLib.Nat.two_mul_sum_Ico_two_tribonacci`, `PaperLib.Nat.exists_subset_sum_tribonacci`,
  `PaperLib.Nat.exists_subset_sum_tribonacci_of_lt_tribonacciStar`: closed partial-sum identities
  for all $k \ge 2$, small-$k$ specializations, and Tribonacci subset-sum completeness.

## References

* E. P. Miles, *Generalized Fibonacci Numbers and Associated Matrices*, The American Mathematical
  Monthly **67** (1960), 745–752, `doi:10.1080/00029890.1960.11989593`.
* I. Flores, *Direct Calculation of $k$-Generalized Fibonacci Numbers*, The Fibonacci Quarterly
  **5** (1967), 259–266, `doi:10.1080/00150517.1967.12431301`.
* D. Kalman, *Generalized Fibonacci Numbers by Matrix Methods*, The Fibonacci Quarterly **20**
  (1982), 73–76, `doi:10.1080/00150517.1982.12430034`.
* D. A. Wolfram, *Solving Generalized Fibonacci Recurrences*, The Fibonacci Quarterly **36**
  (1998), 129–145, `doi:10.1080/00150517.1998.12428948`.
* T. Koshy, *Fibonacci and Lucas Numbers with Applications*, Wiley, 2001,
  `doi:10.1002/9781118033067`.
* G. Everest, A. van der Poorten, I. Shparlinski, and T. Ward, *Recurrence Sequences*,
  Mathematical Surveys and Monographs **104**, American Mathematical Society, 2003,
  `doi:10.1090/surv/104`.
* Taboka Prince Chalebgwa, Laszlo Szalay, *Representations with k-generalized Fibonacci
  numbers*, arXiv:2608.23193 (2026) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.Nat

/-! ### 1. Definition and Basic Recurrence API -/

private def kBonacciStep (w : List ℕ) : List ℕ :=
  w.tail ++ [w.sum]

private def kBonacciWindow (k n : ℕ) : List ℕ :=
  kBonacciStep^[n] (List.replicate (k - 1) 0 ++ [1])

/-- The $k$-generalized Fibonacci (or $k$-bonacci) sequence `F_n^{(k)}`. For `k = 0`, it is
identically `0`. For `k ≥ 1`, it satisfies `F_n^{(k)} = 0` for `n < k - 1`, `F_{k-1}^{(k)} = 1`,
and the order-`k` recurrence `F_n^{(k)} = ∑ j ∈ Finset.Ico (n - k) n, F_j^{(k)}` for `n ≥ k`.
Implemented via a sliding window of length `k` for efficient kernel reduction. -/
@[expose]
def kBonacci (k n : ℕ) : ℕ :=
  if k = 0 then 0
  else ((fun w : List ℕ ↦ w.tail ++ [w.sum])^[n] (List.replicate (k - 1) 0 ++ [1])).headD 0

private lemma kBonacci_eq_headD {k n : ℕ} (hk : 1 ≤ k) :
    kBonacci k n = (kBonacciWindow k n).headD 0 := by
  have hne : k ≠ 0 := by omega
  simp only [kBonacci, hne, ↓reduceIte]
  rfl

private lemma length_kBonacciWindow {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (kBonacciWindow k n).length = k := by
  induction n with
  | zero =>
    simp [kBonacciWindow, _root_.Nat.sub_add_cancel hk]
  | succ n ih =>
    rw [kBonacciWindow, Function.iterate_succ_apply']
    change (kBonacciStep (kBonacciWindow k n)).length = k
    simp [kBonacciStep, ih, _root_.Nat.sub_add_cancel hk]

private lemma kBonacciWindow_ne_nil {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    kBonacciWindow k n ≠ [] := by
  intro h
  have hl := length_kBonacciWindow hk n
  rw [h, List.length_nil] at hl
  omega

private lemma headD_kBonacciWindow {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (kBonacciWindow k n).headD 0 = (kBonacciWindow k n)[0]'(by
      rw [length_kBonacciWindow hk n]; exact hk) := by
  obtain ⟨a, t, h⟩ := List.exists_cons_of_ne_nil (kBonacciWindow_ne_nil hk n)
  simp [h]

private lemma kBonacciWindow_succ_getElem {k : ℕ} (hk : 1 ≤ k) (n i : ℕ) (hi : i + 1 < k) :
    (kBonacciWindow k (n + 1))[i]'(by rw [length_kBonacciWindow hk (n + 1)]; omega) =
      (kBonacciWindow k n)[i + 1]'(by rw [length_kBonacciWindow hk n]; omega) := by
  have hw := length_kBonacciWindow hk n
  obtain ⟨a, t, h⟩ := List.exists_cons_of_ne_nil (kBonacciWindow_ne_nil hk n)
  have hstep : kBonacciWindow k (n + 1) = (kBonacciWindow k n).tail ++ [(kBonacciWindow k n).sum] :=
    Function.iterate_succ_apply' kBonacciStep n _
  have ht : t.length = k - 1 := by
    rw [h] at hw
    simp only [List.length_cons] at hw
    omega
  simp only [hstep, h, List.tail_cons]
  rw [List.getElem_append_left (by omega)]
  rfl

private lemma kBonacciWindow_getElem_eq {k : ℕ} (hk : 1 ≤ k) :
    ∀ (i n : ℕ) (hi : i < k),
      (kBonacciWindow k n)[i]'(by rw [length_kBonacciWindow hk n]; exact hi) =
        kBonacci k (n + i)
  | 0, n, hi => by
    rw [add_zero, kBonacci_eq_headD hk, headD_kBonacciWindow hk n]
  | i + 1, n, hi => by
    have ih := kBonacciWindow_getElem_eq hk i (n + 1) (by omega)
    rw [← kBonacciWindow_succ_getElem hk n i hi, ih, add_assoc, add_comm 1 i]

private lemma kBonacciWindow_succ_last {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (kBonacciWindow k (n + 1))[k - 1]'(by rw [length_kBonacciWindow hk (n + 1)]; omega) =
      (kBonacciWindow k n).sum := by
  have hw := length_kBonacciWindow hk n
  obtain ⟨a, t, h⟩ := List.exists_cons_of_ne_nil (kBonacciWindow_ne_nil hk n)
  have hstep : kBonacciWindow k (n + 1) = (kBonacciWindow k n).tail ++ [(kBonacciWindow k n).sum] :=
    Function.iterate_succ_apply' kBonacciStep n _
  have ht : t.length = k - 1 := by
    rw [h] at hw
    simp only [List.length_cons] at hw
    omega
  simp only [hstep, h, List.tail_cons]
  rw [List.getElem_append_right (by omega)]
  simp [ht]

private lemma list_sum_eq_sum_range (l : List ℕ) :
    l.sum = ∑ i ∈ Finset.range l.length, l[i]?.getD 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.length_cons, Finset.sum_range_succ',
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [add_comm a t.sum, ih]

/-- When `k = 0`, `PaperLib.Nat.kBonacci 0 n = 0` for all `n`. -/
@[simp, grind =]
theorem kBonacci_zero_left (n : ℕ) : kBonacci 0 n = 0 :=
  rfl

private lemma kBonacciWindow_one : ∀ m, kBonacciWindow 1 m = [1]
  | 0 => rfl
  | m + 1 => by
    rw [kBonacciWindow, Function.iterate_succ_apply']
    change kBonacciStep (kBonacciWindow 1 m) = [1]
    rw [kBonacciWindow_one m]
    rfl

/-- When `k = 1`, `PaperLib.Nat.kBonacci 1 n = 1` for all `n`. -/
@[simp, grind =]
theorem kBonacci_one_left (n : ℕ) : kBonacci 1 n = 1 := by
  rw [kBonacci_eq_headD (le_refl 1), kBonacciWindow_one n]
  rfl

/-- Initial vanishing values: `PaperLib.Nat.kBonacci k n = 0` whenever `n < k - 1`. -/
@[simp, grind =]
theorem kBonacci_eq_zero_of_lt {k n : ℕ} (hn : n < k - 1) : kBonacci k n = 0 := by
  have hk : 1 ≤ k := by omega
  have h := kBonacciWindow_getElem_eq hk n 0 (by omega)
  rw [zero_add] at h
  rw [← h]
  have h0 : kBonacciWindow k 0 = List.replicate (k - 1) 0 ++ [1] := rfl
  simp only [h0]
  rw [List.getElem_append_left (by simp; omega)]
  simp

/-- First unit value: `PaperLib.Nat.kBonacci k (k - 1) = 1` whenever `1 ≤ k`. -/
@[simp, grind =]
theorem kBonacci_sub_one {k : ℕ} (hk : 1 ≤ k) : kBonacci k (k - 1) = 1 := by
  have h := kBonacciWindow_getElem_eq hk (k - 1) 0 (by omega)
  rw [zero_add] at h
  rw [← h]
  have h0 : kBonacciWindow k 0 = List.replicate (k - 1) 0 ++ [1] := rfl
  simp only [h0]
  rw [List.getElem_append_right (by simp)]
  simp

/-- Recurrence equation for `PaperLib.Nat.kBonacci` in shifted form: for `1 ≤ k`,
`kBonacci k (n + k) = ∑ j ∈ Finset.Ico n (n + k), kBonacci k j`. -/
theorem kBonacci_add_eq_sum {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    kBonacci k (n + k) = ∑ j ∈ Finset.Ico n (n + k), kBonacci k j := by
  have h1 := kBonacciWindow_getElem_eq hk (k - 1) (n + 1) (by omega)
  rw [show n + 1 + (k - 1) = n + k by omega] at h1
  rw [← h1, kBonacciWindow_succ_last hk n, list_sum_eq_sum_range, length_kBonacciWindow hk n]
  have hsum : (∑ i ∈ Finset.range k, (kBonacciWindow k n)[i]?.getD 0) =
      ∑ i ∈ Finset.range k, kBonacci k (n + i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    have hil : i < (kBonacciWindow k n).length := by rw [length_kBonacciWindow hk n]; exact hik
    rw [List.getElem?_eq_getElem hil, Option.getD_some]
    exact kBonacciWindow_getElem_eq hk i n hik
  rw [hsum, Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left]

/-- Recurrence equation for `PaperLib.Nat.kBonacci`: for `1 ≤ k` and `k ≤ n`,
`kBonacci k n = ∑ j ∈ Finset.Ico (n - k) n, kBonacci k j`. -/
theorem kBonacci_eq_sum {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    kBonacci k n = ∑ j ∈ Finset.Ico (n - k) n, kBonacci k j := by
  obtain ⟨m, rfl⟩ := _root_.Nat.exists_eq_add_of_le' hn
  rw [kBonacci_add_eq_sum hk m, add_tsub_cancel_right]

/-- Piecewise defining equation for `PaperLib.Nat.kBonacci`. -/
theorem kBonacci_def (k n : ℕ) :
    kBonacci k n =
      if k = 0 then 0
      else if n < k - 1 then 0
      else if n = k - 1 then 1
      else ∑ j ∈ Finset.Ico (n - k) n, kBonacci k j := by
  split_ifs with hk hlt heq
  · subst hk; exact kBonacci_zero_left n
  · exact kBonacci_eq_zero_of_lt hlt
  · subst heq; exact kBonacci_sub_one (_root_.Nat.pos_of_ne_zero hk)
  · exact kBonacci_eq_sum (_root_.Nat.pos_of_ne_zero hk) (by omega)

/-- At `k = 2`, `PaperLib.Nat.kBonacci 2` coincides with the classical Fibonacci sequence
`Nat.fib`. -/
@[simp, grind =]
theorem kBonacci_two_eq_fib : ∀ n, kBonacci 2 n = _root_.Nat.fib n := by
  intro n
  induction n using _root_.Nat.twoStepInduction with
  | zero => simp
  | one => simpa using kBonacci_sub_one (k := 2) (by decide)
  | more n ih0 ih1 =>
    rw [_root_.Nat.fib_add_two, ← ih0, ← ih1, kBonacci_add_eq_sum (by decide) n]
    rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega)]
    simp

/-! ### 2. The Tribonacci Sequence and `tribonacciStar` -/

/-- The Tribonacci sequence `T_n = F_n^{(3)}`, satisfying `T_0 = T_1 = 0`, `T_2 = 1`, and
`T_{n+3} = T_n + T_{n+1} + T_{n+2}`. -/
@[expose]
def tribonacci (n : ℕ) : ℕ :=
  kBonacci 3 n

/-- Definitional unfolding of `PaperLib.Nat.tribonacci`. -/
theorem tribonacci_def (n : ℕ) : tribonacci n = kBonacci 3 n :=
  rfl

/-- `tribonacci 0 = 0`. -/
@[simp, grind =]
theorem tribonacci_zero : tribonacci 0 = 0 :=
  rfl

/-- `tribonacci 1 = 0`. -/
@[simp, grind =]
theorem tribonacci_one : tribonacci 1 = 0 :=
  rfl

/-- `tribonacci 2 = 1`. -/
@[simp, grind =]
theorem tribonacci_two : tribonacci 2 = 1 :=
  rfl

/-- Order-3 linear recurrence `T_{n+3} = T_n + T_{n+1} + T_{n+2}` for
`PaperLib.Nat.tribonacci`. -/
@[simp, grind =]
theorem tribonacci_add_three (n : ℕ) :
    tribonacci (n + 3) = tribonacci n + tribonacci (n + 1) + tribonacci (n + 2) := by
  simp only [tribonacci_def]
  rw [kBonacci_add_eq_sum (by decide) n]
  rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega),
    Finset.sum_Ico_succ_top (by omega)]
  simp [add_assoc]

/-- `tribonacci 3 = 1`. -/
theorem tribonacci_three : tribonacci 3 = 1 :=
  rfl

/-- `tribonacci 4 = 2`. -/
theorem tribonacci_four : tribonacci 4 = 2 :=
  rfl

/-- `tribonacci 5 = 4`. -/
theorem tribonacci_five : tribonacci 5 = 4 :=
  rfl

/-- `tribonacci 6 = 7`. -/
theorem tribonacci_six : tribonacci 6 = 7 :=
  rfl

/-- `tribonacci 7 = 13`. -/
theorem tribonacci_seven : tribonacci 7 = 13 :=
  rfl

/-- The auxiliary Tribonacci threshold sequence `T_n^{\star} = 1 + ∑ j ∈ Finset.Ico 2 n, T_j`,
which equals `(T_{n+1} + T_{n-1} + 1) / 2` for all `n ≥ 2`. -/
@[expose]
def tribonacciStar (n : ℕ) : ℕ :=
  1 + ∑ j ∈ Finset.Ico 2 n, tribonacci j

/-- Definitional unfolding of `PaperLib.Nat.tribonacciStar`. -/
theorem tribonacciStar_def (n : ℕ) :
    tribonacciStar n = 1 + ∑ j ∈ Finset.Ico 2 n, tribonacci j :=
  rfl

/-- `tribonacciStar 2 = 1`. -/
@[simp, grind =]
theorem tribonacciStar_two : tribonacciStar 2 = 1 := by
  simp [tribonacciStar_def]

/-- One-step recurrence `T_{n+1}^{\star} = T_n^{\star} + T_n` for `n ≥ 2`. -/
theorem tribonacciStar_succ {n : ℕ} (hn : 2 ≤ n) :
    tribonacciStar (n + 1) = tribonacciStar n + tribonacci n := by
  simp only [tribonacciStar_def, Finset.sum_Ico_succ_top hn]
  omega

/-- Lower bound `1 ≤ tribonacciStar n` for all `n`. -/
@[simp]
theorem one_le_tribonacciStar (n : ℕ) : 1 ≤ tribonacciStar n := by
  rw [tribonacciStar_def]
  exact _root_.Nat.le_add_right 1 _

/-- Positivity `0 < tribonacciStar n` for all `n`. -/
theorem tribonacciStar_pos (n : ℕ) : 0 < tribonacciStar n :=
  one_le_tribonacciStar n

/-! ### 3. Elementary Growth, Powers of Two, and Monotonicity -/

private lemma one_add_sum_range_two_pow (m : ℕ) :
    1 + ∑ r ∈ Finset.range m, 2 ^ r = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

/-- Initial powers of two: for `k ≥ 2` and `m < k`, `F_{k+m}^{(k)} = 2^m`. -/
theorem kBonacci_add_eq_two_pow {k m : ℕ} (hk : 2 ≤ k) (hm : m < k) :
    kBonacci k (k + m) = 2 ^ m := by
  induction m using _root_.Nat.strong_induction_on with
  | ind m ih =>
    rw [kBonacci_eq_sum (by omega) (by omega), add_tsub_cancel_left]
    rcases eq_or_ne m 0 with rfl | _hm0
    · have hk_ico : Finset.Ico 0 k = insert (k - 1) (Finset.Ico 0 (k - 1)) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [add_zero, hk_ico, Finset.sum_insert (by simp)]
      have h0 : ∑ j ∈ Finset.Ico 0 (k - 1), kBonacci k j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ kBonacci_eq_zero_of_lt (Finset.mem_Ico.mp hj).2
      rw [h0, add_zero, kBonacci_sub_one (by omega), pow_zero]
    · have hsplit : Finset.Ico m (k + m) =
          Finset.Ico m (k - 1) ∪ insert (k - 1) (Finset.Ico k (k + m)) := by
        ext j
        simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert]
        omega
      have hdisj1 : Disjoint (Finset.Ico m (k - 1)) (insert (k - 1) (Finset.Ico k (k + m))) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_Ico, Finset.mem_insert] at hj1 hj2
        omega
      have hdisj2 : (k - 1) ∉ Finset.Ico k (k + m) := by
        simp only [Finset.mem_Ico]
        omega
      rw [hsplit, Finset.sum_union hdisj1, Finset.sum_insert hdisj2]
      have h0 : ∑ j ∈ Finset.Ico m (k - 1), kBonacci k j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ kBonacci_eq_zero_of_lt (Finset.mem_Ico.mp hj).2
      have htail : ∑ j ∈ Finset.Ico k (k + m), kBonacci k j = ∑ r ∈ Finset.range m, 2 ^ r := by
        rw [Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrm : r < m := Finset.mem_range.mp hr
        exact ih r hrm (hrm.trans hm)
      rw [h0, zero_add, kBonacci_sub_one (by omega), htail]
      exact one_add_sum_range_two_pow m

/-- Initial powers of two in interval form: for `k ≥ 2` and `k ≤ n < 2 * k`,
`F_n^{(k)} = 2^{n - k}`. -/
theorem kBonacci_eq_two_pow_sub {k n : ℕ} (hk : 2 ≤ k) (hlo : k ≤ n) (hhi : n < 2 * k) :
    kBonacci k n = 2 ^ (n - k) := by
  obtain ⟨m, rfl⟩ := _root_.Nat.exists_eq_add_of_le hlo
  rw [add_tsub_cancel_left]
  exact kBonacci_add_eq_two_pow hk (by omega)

/-- For `k ≥ 2`, `F_n^{(k)} > 0` if and only if `n ≥ k - 1`. -/
theorem kBonacci_pos_iff {k n : ℕ} (hk : 2 ≤ k) : 0 < kBonacci k n ↔ k - 1 ≤ n := by
  constructor
  · intro hpos
    by_contra hlt
    have h0 : kBonacci k n = 0 := kBonacci_eq_zero_of_lt (by omega)
    omega
  · intro hn
    induction n using _root_.Nat.strong_induction_on with
    | ind n ih =>
      rcases eq_or_lt_of_le hn with rfl | hgt
      · rw [kBonacci_sub_one (by omega)]
        exact one_pos
      · have hkn : k ≤ n := by omega
        rw [kBonacci_eq_sum (by omega) hkn]
        have hmem : n - 1 ∈ Finset.Ico (n - k) n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hpos : 0 < kBonacci k (n - 1) := ih (n - 1) (by omega) (by omega)
        exact lt_of_lt_of_le hpos
          (Finset.single_le_sum (fun _ _ ↦ _root_.Nat.zero_le _) hmem)

/-- Positivity of `kBonacci k n` for `k ≥ 2` and `k - 1 ≤ n`. -/
theorem kBonacci_pos {k n : ℕ} (hk : 2 ≤ k) (hn : k - 1 ≤ n) : 0 < kBonacci k n :=
  (kBonacci_pos_iff hk).mpr hn

/-- Positivity of `tribonacci n` for `n ≥ 2`. -/
theorem tribonacci_pos {n : ℕ} (hn : 2 ≤ n) : 0 < tribonacci n :=
  kBonacci_pos (k := 3) (by decide) hn

/-- Adjacent monotonicity: `kBonacci k n ≤ kBonacci k (n + 1)` for `k ≥ 2`. -/
theorem kBonacci_le_succ {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    kBonacci k n ≤ kBonacci k (n + 1) := by
  rcases lt_trichotomy n (k - 1) with hlt | rfl | hgt
  · rw [kBonacci_eq_zero_of_lt hlt]
    exact _root_.Nat.zero_le _
  · rw [kBonacci_sub_one (by omega), show k - 1 + 1 = k by omega]
    have h1 : kBonacci k k = 1 := by
      simpa using kBonacci_add_eq_two_pow hk (m := 0) (by omega)
    rw [h1]
  · have hkn : k ≤ n + 1 := by omega
    rw [kBonacci_eq_sum (by omega) hkn]
    have hmem : n ∈ Finset.Ico (n + 1 - k) (n + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    exact Finset.single_le_sum (fun _ _ ↦ _root_.Nat.zero_le _) hmem

/-- For `k ≥ 2`, `n ↦ kBonacci k n` is monotone on `ℕ`. -/
@[gcongr, mono]
theorem kBonacci_mono {k : ℕ} (hk : 2 ≤ k) : Monotone (kBonacci k) :=
  monotone_nat_of_le_succ (kBonacci_le_succ hk)

/-- Strict step growth for `n ≥ k ≥ 2`: `kBonacci k n < kBonacci k (n + 1)`. -/
theorem kBonacci_lt_succ {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    kBonacci k n < kBonacci k (n + 1) := by
  conv_rhs => rw [kBonacci_eq_sum (by omega) (by omega)]
  have hn_mem : n ∈ Finset.Ico (n + 1 - k) (n + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hn1_mem : n - 1 ∈ Finset.Ico (n + 1 - k) (n + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hne : n - 1 ≠ n := by omega
  have hsub : ({n - 1, n} : Finset ℕ) ⊆ Finset.Ico (n + 1 - k) (n + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hsum_ge : kBonacci k (n - 1) + kBonacci k n ≤
      ∑ j ∈ Finset.Ico (n + 1 - k) (n + 1), kBonacci k j := by
    calc
      kBonacci k (n - 1) + kBonacci k n = ∑ j ∈ ({n - 1, n} : Finset ℕ), kBonacci k j := by
        rw [Finset.sum_pair hne]
      _ ≤ ∑ j ∈ Finset.Ico (n + 1 - k) (n + 1), kBonacci k j :=
        Finset.sum_le_sum_of_subset hsub
  have hpos : 0 < kBonacci k (n - 1) := kBonacci_pos hk (by omega)
  omega

/-- For `k ≥ 2`, `n ↦ kBonacci k n` is strictly monotone on `Set.Ici k`. -/
theorem kBonacci_strictMonoOn {k : ℕ} (hk : 2 ≤ k) : StrictMonoOn (kBonacci k) (Set.Ici k) := by
  intro a ha b hb hab
  have hsucc : ∀ m, k ≤ m → kBonacci k m < kBonacci k (m + 1) := fun _ hm ↦ kBonacci_lt_succ hk hm
  clear hb
  induction b with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le (_root_.Nat.lt_succ_iff.mp hab) with rfl | hlt
    · exact hsucc a ha
    · exact lt_trans (ih hlt) (hsucc b (le_trans ha hlt.le))

/-- Adjacent monotonicity `tribonacci n ≤ tribonacci (n + 1)`. -/
theorem tribonacci_le_succ (n : ℕ) : tribonacci n ≤ tribonacci (n + 1) :=
  kBonacci_le_succ (by decide) n

/-- `tribonacci` is monotone on `ℕ`. -/
@[gcongr, mono]
theorem tribonacci_mono : Monotone tribonacci :=
  kBonacci_mono (by decide)

/-- Strict step growth `tribonacci n < tribonacci (n + 1)` for `n ≥ 3`. -/
theorem tribonacci_lt_succ {n : ℕ} (hn : 3 ≤ n) : tribonacci n < tribonacci (n + 1) :=
  kBonacci_lt_succ (by decide) hn

/-- `tribonacci` is strictly monotone on `Set.Ici 3`. -/
theorem tribonacci_strictMonoOn : StrictMonoOn tribonacci (Set.Ici 3) :=
  kBonacci_strictMonoOn (by decide)

/-! ### 4. Dominance Inequalities -/

/-- Doubling bound: for `k ≥ 2` and `n ≠ k - 2`, `kBonacci k (n + 1) ≤ 2 * kBonacci k n`. -/
theorem kBonacci_succ_le_two_mul {k n : ℕ} (hk : 2 ≤ k) (hn : n ≠ k - 2) :
    kBonacci k (n + 1) ≤ 2 * kBonacci k n := by
  rcases lt_or_ge n (k - 1) with hlt | hge
  · have hlt2 : n < k - 2 := by omega
    rw [kBonacci_eq_zero_of_lt hlt, kBonacci_eq_zero_of_lt (by omega : n + 1 < k - 1)]
  · rcases eq_or_lt_of_le hge with rfl | hgt
    · rw [kBonacci_sub_one (by omega), show k - 1 + 1 = k by omega]
      have h1 : kBonacci k k = 1 := by
        simpa using kBonacci_add_eq_two_pow hk (m := 0) (by omega)
      rw [h1]
      omega
    · have hkn : k ≤ n := by omega
      have h1 : kBonacci k (n + 1) =
          ∑ j ∈ Finset.Ico (n + 1 - k) n, kBonacci k j + kBonacci k n := by
        rw [kBonacci_eq_sum (by omega) (by omega), Finset.sum_Ico_succ_top (by omega)]
      have h2 : ∑ j ∈ Finset.Ico (n + 1 - k) n, kBonacci k j ≤ kBonacci k n := by
        rw [kBonacci_eq_sum (by omega) hkn]
        exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left (by omega))
      omega

/-- Doubling bound for `k - 1 ≤ n`: `kBonacci k (n + 1) ≤ 2 * kBonacci k n`. -/
theorem kBonacci_succ_le_two_mul_of_le {k n : ℕ} (hk : 2 ≤ k) (hn : k - 1 ≤ n) :
    kBonacci k (n + 1) ≤ 2 * kBonacci k n :=
  kBonacci_succ_le_two_mul hk (by omega)

/-- Sharpness of the doubling bound: at `n = k - 2`, `kBonacci k (k - 1) = 1 > 0 = 2 * F_{k-2}`. -/
theorem not_kBonacci_sub_one_le_two_mul {k : ℕ} (hk : 2 ≤ k) :
    ¬ kBonacci k (k - 1) ≤ 2 * kBonacci k (k - 2) := by
  rw [kBonacci_sub_one (by omega), kBonacci_eq_zero_of_lt (by omega)]
  omega

/-- Partial-sum bound: for `k ≥ 2` and `n ≥ k - 1`,
`∑ j ∈ Finset.range (n + 1), kBonacci k j < kBonacci k (n + 2)`. -/
theorem sum_range_succ_kBonacci_lt {k n : ℕ} (hk : 2 ≤ k) (hn : k - 1 ≤ n) :
    ∑ j ∈ Finset.range (n + 1), kBonacci k j < kBonacci k (n + 2) := by
  induction n, hn using _root_.Nat.le_induction with
  | base =>
    rw [Finset.sum_range_succ]
    have h0 : ∑ j ∈ Finset.range (k - 1), kBonacci k j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ kBonacci_eq_zero_of_lt (Finset.mem_range.mp hj)
    rw [h0, zero_add, kBonacci_sub_one (by omega), show k - 1 + 2 = k + 1 by omega,
      kBonacci_add_eq_two_pow hk (by omega)]
    norm_num
  | succ n hn ih =>
    rw [Finset.sum_range_succ, show n + 1 + 2 = n + 3 by omega]
    have hstep : kBonacci k (n + 2) + kBonacci k (n + 1) ≤ kBonacci k (n + 3) := by
      conv_rhs => rw [kBonacci_eq_sum (by omega) (by omega)]
      have h1 : n + 1 ∈ Finset.Ico (n + 3 - k) (n + 3) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have h2 : n + 2 ∈ Finset.Ico (n + 3 - k) (n + 3) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hne : n + 1 ≠ n + 2 := by omega
      have hsub : ({n + 1, n + 2} : Finset ℕ) ⊆ Finset.Ico (n + 3 - k) (n + 3) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      calc
        kBonacci k (n + 2) + kBonacci k (n + 1)
          = kBonacci k (n + 1) + kBonacci k (n + 2) := add_comm _ _
        _ = ∑ j ∈ ({n + 1, n + 2} : Finset ℕ), kBonacci k j := (Finset.sum_pair hne).symm
        _ ≤ ∑ j ∈ Finset.Ico (n + 3 - k) (n + 3), kBonacci k j :=
            Finset.sum_le_sum_of_subset hsub
    omega

/-- Interval partial-sum bound: for `k ≥ 2`, `n ≥ k - 1`, and any `m`,
`∑ j ∈ Finset.Icc m n, kBonacci k j < kBonacci k (n + 2)`. -/
theorem sum_Icc_kBonacci_lt {k m n : ℕ} (hk : 2 ≤ k) (hn : k - 1 ≤ n) :
    ∑ j ∈ Finset.Icc m n, kBonacci k j < kBonacci k (n + 2) := by
  have hsub : Finset.Icc m n ⊆ Finset.range (n + 1) := by
    intro j hj
    exact Finset.mem_range.mpr (_root_.Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
  exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset hsub) (sum_range_succ_kBonacci_lt hk hn)

/-- Sharpness of `sum_range_succ_kBonacci_lt`: the hypothesis `2 ≤ k` cannot be weakened to
`1 ≤ k`, since at `k = 1` and `n = 0` both sides equal `1`. -/
theorem not_sum_range_succ_kBonacci_lt_one :
    ¬ ∑ j ∈ Finset.range 1, kBonacci 1 j < kBonacci 1 2 := by
  simp

/-! ### 5. Closed Summation Identities and Tribonacci Completeness -/

private lemma kBonacci_tail_sum_eq {k n : ℕ} (hk : 4 ≤ k) :
    ∑ j ∈ Finset.Ico (n + 2) (n + k - 1), kBonacci k j =
      ∑ i ∈ Finset.Icc 1 (k - 3), kBonacci k (n + k - 1 - i) := by
  refine Finset.sum_bij (fun j _ ↦ n + k - 1 - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_Icc]
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_Ico] at hj₁ hj₂
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    refine ⟨n + k - 1 - i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    rw [Finset.mem_Ico] at hj
    congr 1
    omega

private lemma kBonacci_shift_weighted_sum {k n : ℕ} (hk : 4 ≤ k) :
    ∑ i ∈ Finset.Icc 1 (k - 3), i * kBonacci k (n + k - 2 - i) +
        ∑ i ∈ Finset.Icc 1 (k - 3), kBonacci k (n + k - 1 - i) =
      (k - 3) * kBonacci k (n + 1) +
        ∑ i ∈ Finset.Icc 1 (k - 3), i * kBonacci k (n + 1 + k - 2 - i) := by
  have hk3 : 1 ≤ k - 3 := by omega
  have hsplit_left :
      ∑ i ∈ Finset.Icc 1 (k - 3), i * kBonacci k (n + k - 2 - i) =
        ∑ i ∈ Finset.Icc 1 (k - 4), i * kBonacci k (n + k - 2 - i) +
          (k - 3) * kBonacci k (n + 1) := by
    rw [show Finset.Icc 1 (k - 3) = Finset.Ico 1 ((k - 3) + 1) from
        (Finset.Ico_succ_right_eq_Icc 1 (k - 3)).symm,
      Finset.sum_Ico_succ_top hk3]
    have heq1 : Finset.Ico 1 (k - 3) = Finset.Icc 1 (k - 4) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    have hidx : n + k - 2 - (k - 3) = n + 1 := by omega
    rw [heq1, hidx]
  have hshift :
      ∑ i ∈ Finset.Icc 1 (k - 4), i * kBonacci k (n + k - 2 - i) =
        ∑ i ∈ Finset.Icc 1 (k - 3), (i - 1) * kBonacci k (n + k - 1 - i) := by
    have hzero :
        ∑ i ∈ Finset.Icc 1 (k - 3), (i - 1) * kBonacci k (n + k - 1 - i) =
          ∑ i ∈ Finset.Icc 2 (k - 3), (i - 1) * kBonacci k (n + k - 1 - i) := by
      have hsplit : Finset.Icc 1 (k - 3) = insert 1 (Finset.Icc 2 (k - 3)) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp
    rw [hzero]
    refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi ⊢
      omega
    · intro i₁ _ i₂ _ h
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      rw [Finset.mem_Icc] at hi
      simp [show n + k - 1 - (i + 1) = n + k - 2 - i by omega]
  rw [hsplit_left, add_right_comm, hshift, ← Finset.sum_add_distrib]
  rw [add_comm ((k - 3) * kBonacci k (n + 1))]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hidx : n + 1 + k - 2 - i = n + k - 1 - i := by omega
  rw [hidx]
  calc
    (i - 1) * kBonacci k (n + k - 1 - i) + kBonacci k (n + k - 1 - i)
      = (i - 1 + 1) * kBonacci k (n + k - 1 - i) := by ring
    _ = i * kBonacci k (n + k - 1 - i) := by rw [_root_.Nat.sub_add_cancel hi1]

/-- General closed summation identity over `ℕ`: for `k ≥ 2` and `n : ℕ`,
`(k - 1) * ∑ j ∈ Finset.range (n + 1), kBonacci k j + 1 +
  ∑ i ∈ Finset.Icc 1 (k - 3), i * kBonacci k (n + k - 2 - i) =
  kBonacci k (n + k - 1) + kBonacci k n`. -/
theorem mul_sum_range_succ_kBonacci {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (k - 1) * ∑ j ∈ Finset.range (n + 1), kBonacci k j + 1 +
        ∑ i ∈ Finset.Icc 1 (k - 3), i * kBonacci k (n + k - 2 - i) =
      kBonacci k (n + k - 1) + kBonacci k n := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton]
    have h0 : kBonacci k 0 = 0 := kBonacci_eq_zero_of_lt (by omega)
    have hsum0 : ∑ i ∈ Finset.Icc 1 (k - 3), i * kBonacci k (k - 2 - i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      rw [kBonacci_eq_zero_of_lt (by omega), mul_zero]
    rw [h0, mul_zero, zero_add, hsum0, add_zero, add_zero, kBonacci_sub_one (by omega)]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add]
    rcases lt_or_ge k 4 with hk4 | hk4
    · have hk23 : k = 2 ∨ k = 3 := by omega
      have hIcc : Finset.Icc 1 (k - 3) = ∅ := by
        ext i; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hIcc, Finset.sum_empty, add_zero] at ih ⊢
      rcases hk23 with rfl | rfl
      · simp only [show 2 - 1 = 1 by decide, one_mul, show n + 1 + 2 - 1 = n + 2 by omega,
          show n + 2 - 1 = n + 1 by omega] at ih ⊢
        have hrec : kBonacci 2 (n + 2) = kBonacci 2 n + kBonacci 2 (n + 1) := by
          rw [kBonacci_two_eq_fib, kBonacci_two_eq_fib, kBonacci_two_eq_fib,
            _root_.Nat.fib_add_two]
        omega
      · simp only [show 3 - 1 = 2 by decide, show n + 1 + 3 - 1 = n + 3 by omega,
          show n + 3 - 1 = n + 2 by omega] at ih ⊢
        have hrec : kBonacci 3 (n + 3) =
            kBonacci 3 n + kBonacci 3 (n + 1) + kBonacci 3 (n + 2) := by
          simp only [← tribonacci_def]
          exact tribonacci_add_three n
        omega
    · have hrec : kBonacci k (n + k) =
          kBonacci k n + kBonacci k (n + 1) +
            ∑ j ∈ Finset.Ico (n + 2) (n + k - 1), kBonacci k j + kBonacci k (n + k - 1) := by
        rw [kBonacci_add_eq_sum (by omega) n,
          Finset.sum_eq_sum_Ico_succ_bot (by omega),
          Finset.sum_eq_sum_Ico_succ_bot (by omega),
          show n + 1 + 1 = n + 2 by omega]
        conv_lhs =>
          rw [show n + k = (n + k - 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
        omega
      have hshift := kBonacci_shift_weighted_sum (n := n) hk4
      rw [← kBonacci_tail_sum_eq hk4] at hshift
      have hidx : n + 1 + k - 1 = n + k := by omega
      rw [hidx, hrec]
      have hk1 : k - 1 = 2 + (k - 3) := by omega
      have hmul : (k - 1) * kBonacci k (n + 1) =
          2 * kBonacci k (n + 1) + (k - 3) * kBonacci k (n + 1) := by
        rw [hk1, add_mul]
      calc
        (k - 1) * ∑ x ∈ Finset.range (n + 1), kBonacci k x + (k - 1) * kBonacci k (n + 1) + 1 +
            ∑ i ∈ Finset.Icc 1 (k - 3), i * kBonacci k (n + 1 + k - 2 - i)
          = (k - 1) * ∑ x ∈ Finset.range (n + 1), kBonacci k x + 1 +
              (2 * kBonacci k (n + 1) + (k - 3) * kBonacci k (n + 1) +
                ∑ i ∈ Finset.Icc 1 (k - 3), i * kBonacci k (n + 1 + k - 2 - i)) := by
            rw [hmul]; ring
        _ = (k - 1) * ∑ x ∈ Finset.range (n + 1), kBonacci k x + 1 +
              ∑ i ∈ Finset.Icc 1 (k - 3), i * kBonacci k (n + k - 2 - i) +
              ∑ j ∈ Finset.Ico (n + 2) (n + k - 1), kBonacci k j +
              2 * kBonacci k (n + 1) := by
            rw [add_assoc (2 * kBonacci k (n + 1)), ← hshift]; ring
        _ = kBonacci k (n + k - 1) + kBonacci k n +
              ∑ j ∈ Finset.Ico (n + 2) (n + k - 1), kBonacci k j +
              2 * kBonacci k (n + 1) := by
            rw [ih]
        _ = kBonacci k n + kBonacci k (n + 1) +
              ∑ j ∈ Finset.Ico (n + 2) (n + k - 1), kBonacci k j +
              kBonacci k (n + k - 1) + kBonacci k (n + 1) := by
            ring

/-- Closed summation formula in any characteristic-zero field `K`: for `k ≥ 2` and `n : ℕ`,
`∑ j ∈ Finset.range (n + 1), (kBonacci k j : K) =
  ((kBonacci k (n + k - 1) : K) + (kBonacci k n : K) - 1 -
    ∑ i ∈ Finset.Icc 1 (k - 3), (i : K) * (kBonacci k (n + k - 2 - i) : K)) / ((k : K) - 1)`. -/
theorem sum_range_succ_kBonacci_eq_div {K : Type*} [Field K] [CharZero K] {k : ℕ}
    (hk : 2 ≤ k) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (kBonacci k j : K)) =
      ((kBonacci k (n + k - 1) : K) + (kBonacci k n : K) - 1 -
        ∑ i ∈ Finset.Icc 1 (k - 3), (i : K) * (kBonacci k (n + k - 2 - i) : K)) /
          ((k : K) - 1) := by
  have hk_ne : (k : K) - 1 ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast (by omega : k ≠ 1)
  have hnat := congrArg (_root_.Nat.cast (R := K)) (mul_sum_range_succ_kBonacci hk n)
  have hk1 : ((k - 1 : ℕ) : K) = (k : K) - 1 := by
    rw [_root_.Nat.cast_sub (by omega), _root_.Nat.cast_one]
  simp only [_root_.Nat.cast_add, _root_.Nat.cast_mul, _root_.Nat.cast_sum,
    _root_.Nat.cast_one] at hnat
  rw [hk1] at hnat
  rw [eq_div_iff hk_ne]
  have hlin : (∑ j ∈ Finset.range (n + 1), (kBonacci k j : K)) * ((k : K) - 1) =
      ((k : K) - 1) * ∑ j ∈ Finset.range (n + 1), (kBonacci k j : K) := mul_comm _ _
  rw [hlin, ← hnat]
  ring

/-- Fibonacci partial sum identity (`k = 2`):
`∑ j ∈ Finset.range (n + 1), kBonacci 2 j = kBonacci 2 (n + 2) - 1`. -/
theorem sum_range_succ_kBonacci_two (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), kBonacci 2 j = kBonacci 2 (n + 2) - 1 := by
  have h := mul_sum_range_succ_kBonacci (k := 2) (by decide) n
  have hIcc : Finset.Icc 1 (2 - 3) = ∅ := by decide
  rw [hIcc, Finset.sum_empty, add_zero, show 2 - 1 = 1 by decide, one_mul,
    show n + 2 - 1 = n + 1 by omega] at h
  have hrec : kBonacci 2 (n + 2) = kBonacci 2 n + kBonacci 2 (n + 1) := by
    rw [kBonacci_two_eq_fib, kBonacci_two_eq_fib, kBonacci_two_eq_fib, _root_.Nat.fib_add_two]
  omega

/-- Tribonacci partial sum identity over `ℕ`:
`2 * ∑ j ∈ Finset.range (n + 1), tribonacci j + 1 = tribonacci (n + 2) + tribonacci n`. -/
theorem two_mul_sum_range_succ_tribonacci (n : ℕ) :
    2 * ∑ j ∈ Finset.range (n + 1), tribonacci j + 1 = tribonacci (n + 2) + tribonacci n := by
  have h := mul_sum_range_succ_kBonacci (k := 3) (by decide) n
  have hIcc : Finset.Icc 1 (3 - 3) = ∅ := by decide
  rw [hIcc, Finset.sum_empty, add_zero, show 3 - 1 = 2 by decide,
    show n + 3 - 1 = n + 2 by omega] at h
  simpa [tribonacci_def] using h

/-- Tribonacci partial sum identity in any characteristic-zero field `K`:
`∑ j ∈ Finset.range (n + 1), (tribonacci j : K) =
  ((tribonacci (n + 2) : K) + (tribonacci n : K) - 1) / 2`. -/
theorem sum_range_succ_tribonacci_eq_div {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (tribonacci j : K)) =
      ((tribonacci (n + 2) : K) + (tribonacci n : K) - 1) / 2 := by
  have h := sum_range_succ_kBonacci_eq_div (K := K) (k := 3) (by decide) n
  have hIcc : Finset.Icc 1 (3 - 3) = ∅ := by decide
  rw [hIcc, Finset.sum_empty, sub_zero, show n + 3 - 1 = n + 2 by omega] at h
  norm_num at h
  simpa [tribonacci_def] using h

/-- Tetranacci partial sum identity (`k = 4`) over `ℕ`:
`3 * ∑ j ∈ Finset.range (n + 1), kBonacci 4 j + 1 + kBonacci 4 (n + 1) =
  kBonacci 4 (n + 3) + kBonacci 4 n`. -/
theorem three_mul_sum_range_succ_kBonacci_four (n : ℕ) :
    3 * ∑ j ∈ Finset.range (n + 1), kBonacci 4 j + 1 + kBonacci 4 (n + 1) =
      kBonacci 4 (n + 3) + kBonacci 4 n := by
  have h := mul_sum_range_succ_kBonacci (k := 4) (by decide) n
  have hIcc : Finset.Icc 1 (4 - 3) = {1} := by decide
  rw [hIcc, Finset.sum_singleton, one_mul, show 4 - 1 = 3 by decide,
    show n + 4 - 2 - 1 = n + 1 by omega, show n + 4 - 1 = n + 3 by omega] at h
  exact h

/-- Tetranacci partial sum identity (`k = 4`) in any characteristic-zero field `K`:
`∑ j ∈ Finset.range (n + 1), (kBonacci 4 j : K) =
  ((kBonacci 4 (n + 3) : K) + (kBonacci 4 n : K) - 1 - (kBonacci 4 (n + 1) : K)) / 3`. -/
theorem sum_range_succ_kBonacci_four_eq_div {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (kBonacci 4 j : K)) =
      ((kBonacci 4 (n + 3) : K) + (kBonacci 4 n : K) - 1 - (kBonacci 4 (n + 1) : K)) / 3 := by
  have h := sum_range_succ_kBonacci_eq_div (K := K) (k := 4) (by decide) n
  have hIcc : Finset.Icc 1 (4 - 3) = {1} := by decide
  rw [hIcc, Finset.sum_singleton, _root_.Nat.cast_one, one_mul,
    show n + 4 - 2 - 1 = n + 1 by omega, show n + 4 - 1 = n + 3 by omega] at h
  norm_num at h
  exact h

/-- Shifted Tribonacci partial sum over `Finset.Ico 2 n` for `n ≥ 2`:
`2 * ∑ j ∈ Finset.Ico 2 n, tribonacci j + 1 = tribonacci (n + 1) + tribonacci (n - 1)`. -/
theorem two_mul_sum_Ico_two_tribonacci {n : ℕ} (hn : 2 ≤ n) :
    2 * ∑ j ∈ Finset.Ico 2 n, tribonacci j + 1 = tribonacci (n + 1) + tribonacci (n - 1) := by
  have hsplit : Finset.range ((n - 1) + 1) = Finset.range 2 ∪ Finset.Ico 2 n := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range 2) (Finset.Ico 2 n) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2
    omega
  have h0 : ∑ j ∈ Finset.range 2, tribonacci j = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  have h := two_mul_sum_range_succ_tribonacci (n - 1)
  rw [hsplit, Finset.sum_union hdisj, h0, zero_add] at h
  rw [show n - 1 + 2 = n + 1 by omega] at h
  exact h

/-- Closed form for `2 * tribonacciStar n` (`n ≥ 2`):
`2 * tribonacciStar n = tribonacci (n + 1) + tribonacci (n - 1) + 1`. -/
theorem two_mul_tribonacciStar {n : ℕ} (hn : 2 ≤ n) :
    2 * tribonacciStar n = tribonacci (n + 1) + tribonacci (n - 1) + 1 := by
  rw [tribonacciStar_def, mul_add, mul_one]
  have h := two_mul_sum_Ico_two_tribonacci hn
  omega

/-- Division form for `tribonacciStar n` (`n ≥ 2`):
`tribonacciStar n = (tribonacci (n + 1) + tribonacci (n - 1) + 1) / 2`. -/
theorem tribonacciStar_eq_div {n : ℕ} (hn : 2 ≤ n) :
    tribonacciStar n = (tribonacci (n + 1) + tribonacci (n - 1) + 1) / 2 := by
  rw [← two_mul_tribonacciStar hn]
  omega

/-- Tribonacci subset-sum completeness: for `n ≥ 2` and `m ≤ ∑ j ∈ Finset.Ico 2 n, tribonacci j`,
there exists a subset `S ⊆ Finset.Ico 2 n` such that `∑ j ∈ S, tribonacci j = m`. -/
theorem exists_subset_sum_tribonacci {n m : ℕ} (hn : 2 ≤ n)
    (hm : m ≤ ∑ j ∈ Finset.Ico 2 n, tribonacci j) :
    ∃ S ⊆ Finset.Ico 2 n, ∑ j ∈ S, tribonacci j = m := by
  induction n, hn using _root_.Nat.le_induction generalizing m with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty, _root_.Nat.le_zero] at hm
    subst hm
    exact ⟨∅, Finset.Subset.refl _, rfl⟩
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn] at hm
    by_cases hle : m ≤ ∑ j ∈ Finset.Ico 2 n, tribonacci j
    · obtain ⟨S, hSsub, hSsum⟩ := ih hle
      exact ⟨S, hSsub.trans (Finset.Ico_subset_Ico_right (_root_.Nat.le_succ n)), hSsum⟩
    · have hTn : tribonacci n ≤ 1 + ∑ j ∈ Finset.Ico 2 n, tribonacci j := by
        rcases eq_or_lt_of_le hn with rfl | hn3
        · simp
        · rcases eq_or_lt_of_le (show 3 ≤ n by omega) with rfl | hn4
          · simp
          · rcases eq_or_lt_of_le (show 4 ≤ n by omega) with rfl | hn5
            · rw [tribonacci_four]
              have h23 : Finset.Ico 2 4 = {2, 3} := by decide
              rw [h23, Finset.sum_pair (by decide), tribonacci_two, tribonacci_three]
              omega
            · have hsub3 : ({n - 3, n - 2, n - 1} : Finset ℕ) ⊆ Finset.Ico 2 n := by
                intro j hj
                simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at hj ⊢
                rcases hj with rfl | rfl | rfl <;> omega
              have hsum_ge : tribonacci (n - 3) + tribonacci (n - 2) + tribonacci (n - 1) ≤
                  ∑ j ∈ Finset.Ico 2 n, tribonacci j := by
                have hpair :
                    ∑ j ∈ ({n - 3, n - 2, n - 1} : Finset ℕ), tribonacci j =
                      tribonacci (n - 3) + (tribonacci (n - 2) + tribonacci (n - 1)) := by
                  rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]
                calc
                  tribonacci (n - 3) + tribonacci (n - 2) + tribonacci (n - 1)
                    = ∑ j ∈ ({n - 3, n - 2, n - 1} : Finset ℕ), tribonacci j := by
                      rw [hpair, add_assoc]
                  _ ≤ ∑ j ∈ Finset.Ico 2 n, tribonacci j :=
                      Finset.sum_le_sum_of_subset hsub3
              have hrec : tribonacci n =
                  tribonacci (n - 3) + tribonacci (n - 2) + tribonacci (n - 1) := by
                rw [show n = (n - 3) + 3 by omega, tribonacci_add_three]
                simp [show n - 3 + 1 = n - 2 by omega, show n - 3 + 2 = n - 1 by omega]
              omega
      have hm_ge : tribonacci n ≤ m := by omega
      have hrem : m - tribonacci n ≤ ∑ j ∈ Finset.Ico 2 n, tribonacci j := by omega
      obtain ⟨S', hS'sub, hS'sum⟩ := ih hrem
      have hn_not_mem : n ∉ S' := fun hmem ↦ (Finset.mem_Ico.mp (hS'sub hmem)).2.ne rfl
      refine ⟨insert n S', ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjS'
        · exact Finset.mem_Ico.mpr ⟨hn, _root_.Nat.lt_succ_self j⟩
        · exact Finset.Ico_subset_Ico_right (_root_.Nat.le_succ n) (hS'sub hjS')
      · rw [Finset.sum_insert hn_not_mem, hS'sum]
        omega

/-- Tribonacci subset-sum completeness in `tribonacciStar` threshold form: for `n ≥ 2` and
`m < tribonacciStar n`, there exists `S ⊆ Finset.Ico 2 n` with `∑ j ∈ S, tribonacci j = m`. -/
theorem exists_subset_sum_tribonacci_of_lt_tribonacciStar {n m : ℕ} (hn : 2 ≤ n)
    (hm : m < tribonacciStar n) :
    ∃ S ⊆ Finset.Ico 2 n, ∑ j ∈ S, tribonacci j = m := by
  rw [tribonacciStar_def] at hm
  exact exists_subset_sum_tribonacci hn (_root_.Nat.lt_succ_iff.mp (by omega))

end PaperLib.Nat
