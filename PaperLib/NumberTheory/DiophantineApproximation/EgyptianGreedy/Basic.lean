module

public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Infinite Greedy Egyptian Fraction Algorithm

This module develops the foundational theory of the **infinite greedy Egyptian fraction algorithm**
on the real numbers (Sylvester 1880; Curtiss 1922; Soundararajan 2005; Nathanson 2023). Given a
target real number $\theta \in (0, 1]$, the greedy step function
$$G(\theta) = \lfloor 1 / \theta \rfloor + 1$$
selects the smallest positive integer denominator whose reciprocal is strictly smaller than
$\theta$, so that $\frac{1}{G(\theta)} < \theta \le \frac{1}{G(\theta) - 1}$. Iterating on the
positive remainders $r_0 = \theta$ and $r_{n + 1} = r_n - \frac{1}{G(r_n)}$ produces the
0-indexed denominator sequence $a_n = G(r_n)$ (`Real.egyptianGreedy θ n`).

For every $\theta \in (0, 1]$, the sequence $(a_n)_{n \ge 0}$ satisfies $a_0 \ge 2$ and the
quadratic growth inequality $a_{n + 1} \ge a_n^2 - a_n + 1$, and the infinite Egyptian series
$\sum_{n = 0}^\infty \frac{1}{a_n}$ converges unconditionally to $\theta$. Conversely, Nathanson's
growth characterization asserts that every sequence $(c_n)_{n \ge 0}$ of natural numbers with
$c_0 \ge 2$ and $c_{n + 1} \ge c_n^2 - c_n + 1$ arises as `Real.egyptianGreedy θ` for the unique
real number $\theta = \sum_{n = 0}^\infty \frac{1}{c_n} \in (0, 1]$. Specializing to unit-fraction
seeds $\theta = 1 / q$ ($q \ge 1$) yields the exact product-plus-one and quadratic recurrences,
recovering Sylvester's sequence $2, 3, 7, 43, 1807, \dots$ at $\theta = 1$ together with its
termwise minimality among all quadratically growing greedy sequences.

Every declaration in this module is proved under standard Lean axioms.

## Main declarations

- Greedy step function:
  `Real.egyptianGreedyStep`, `Real.egyptianGreedyStep_def`, `Real.egyptianGreedyStep_pos`,
  `Real.two_le_egyptianGreedyStep`, `Real.one_div_egyptianGreedyStep_lt`,
  `Real.le_one_div_egyptianGreedyStep_sub_one`, `Real.one_div_lt_iff_egyptianGreedyStep_le`,
  `Real.egyptianGreedyStep_eq_iff`, `Real.egyptianGreedyStep_inv_nat`,
  `Real.egyptianGreedyStep_one_div_nat`, `Real.egyptianGreedyStep_one`.
- Remainder and denominator sequences:
  `Real.egyptianGreedyRem`, `Real.egyptianGreedy`, `Real.egyptianGreedy_def`,
  `Real.egyptianGreedyRem_zero`, `Real.egyptianGreedyRem_succ`, `Real.egyptianGreedy_zero`,
  `Real.egyptianGreedy_pos`, `Real.egyptianGreedyRem_add`, `Real.egyptianGreedy_add`,
  `Real.egyptianGreedyRem_eq_sub_sum`, `Real.sum_egyptianGreedy_add_rem`.
- Positivity, quadratic growth, and convergence on `(0, 1]`:
  `Real.egyptianGreedyRem_pos`, `Real.egyptianGreedyRem_le_one`,
  `Real.one_div_egyptianGreedy_lt_rem`, `Real.egyptianGreedyRem_le_one_div_sub_one`,
  `Real.sum_range_egyptianGreedy_lt`, `Real.two_le_egyptianGreedy`,
  `Real.sq_sub_add_one_le_egyptianGreedy_succ`, `Real.strictMono_egyptianGreedy`,
  `Real.add_two_le_egyptianGreedy`, `Real.hasSum_one_div_egyptianGreedy`,
  `Real.summable_one_div_egyptianGreedy`, `Real.tsum_one_div_egyptianGreedy`,
  `Real.egyptianGreedyRem_eq_tsum_shift`.
- Nathanson's growth-condition characterization:
  `Real.summable_one_div_of_sq_sub_add_one_le`, `Real.tsum_one_div_pos_of_sq_sub_add_one_le`,
  `Real.tsum_one_div_le_one_of_sq_sub_add_one_le`,
  `Real.egyptianGreedy_tsum_eq_of_sq_sub_add_one_le`,
  `Real.exists_mem_Ioc_egyptianGreedy_eq_iff`.
- Unit-fraction seeds and Sylvester's sequence:
  `Real.egyptianGreedyRem_one_div_nat`, `Real.egyptianGreedy_one_div_nat_eq_prod_add_one`,
  `Real.egyptianGreedy_one_div_nat_succ`, `Real.egyptianGreedyRem_one`,
  `Real.egyptianGreedy_one_zero`, `Real.egyptianGreedy_one_succ`,
  `Real.egyptianGreedy_one_eq_prod_add_one`, `Real.egyptianGreedy_one_le_of_sq_sub_add_one_le`,
  `Real.egyptianGreedy_one_le`, `Real.egyptianGreedy_one_one`, `Real.egyptianGreedy_one_two`,
  `Real.egyptianGreedy_one_three`, `Real.egyptianGreedy_one_four`.

## References

* Hung Viet Chu, *A Threshold for the Best Two-term Underapproximation by Egyptian Fractions*,
  arXiv:2306.12564 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology

namespace Real

/-! ### 1. The Greedy Step Function -/

/-- The greedy Egyptian step function `G(θ) = ⌊1 / θ⌋₊ + 1`, selecting for `θ > 0` the smallest
positive integer denominator whose reciprocal is strictly less than `θ`. -/
noncomputable def egyptianGreedyStep (θ : ℝ) : ℕ :=
  ⌊1 / θ⌋₊ + 1

/-- Definitional equality for `Real.egyptianGreedyStep`. -/
theorem egyptianGreedyStep_def (θ : ℝ) : egyptianGreedyStep θ = ⌊1 / θ⌋₊ + 1 := by
  rfl

/-- Positivity of the greedy step denominator `egyptianGreedyStep θ` for every real `θ`. -/
@[simp, grind .]
theorem egyptianGreedyStep_pos (θ : ℝ) : 0 < egyptianGreedyStep θ := by
  exact Nat.succ_pos _

/-- For `θ ∈ (0, 1]`, the greedy step denominator satisfies `2 ≤ egyptianGreedyStep θ`. -/
theorem two_le_egyptianGreedyStep {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    2 ≤ egyptianGreedyStep θ := by
  rw [egyptianGreedyStep_def]
  have hdiv : (1 : ℝ) ≤ 1 / θ := one_le_one_div h0 h1
  have hfl : 1 ≤ ⌊1 / θ⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hdiv)
  omega

/-- Strict underapproximation `1 / G(θ) < θ` for every `θ > 0`. -/
theorem one_div_egyptianGreedyStep_lt {θ : ℝ} (h0 : 0 < θ) :
    1 / (egyptianGreedyStep θ : ℝ) < θ := by
  have hg_pos : (0 : ℝ) < egyptianGreedyStep θ := Nat.cast_pos.mpr (egyptianGreedyStep_pos θ)
  rw [one_div_lt hg_pos h0, egyptianGreedyStep_def, Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one (1 / θ)

/-- Upper sandwich bound `θ ≤ 1 / (G(θ) - 1)` for every `θ ∈ (0, 1]`. -/
theorem le_one_div_egyptianGreedyStep_sub_one {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    θ ≤ 1 / ((egyptianGreedyStep θ : ℝ) - 1) := by
  have hg2 : 2 ≤ egyptianGreedyStep θ := two_le_egyptianGreedyStep h0 h1
  have hsub : (egyptianGreedyStep θ : ℝ) - 1 = (⌊1 / θ⌋₊ : ℝ) := by
    rw [egyptianGreedyStep_def, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have hfl_pos : (0 : ℝ) < ⌊1 / θ⌋₊ := by
    rw [← hsub]
    have hg_real : (2 : ℝ) ≤ egyptianGreedyStep θ := by exact_mod_cast hg2
    linarith
  rw [hsub, le_one_div h0 hfl_pos]
  exact Nat.floor_le (by positivity)

/-- Minimality of `G(θ)`: for `θ > 0` and `x > 0`, `1 / x < θ` if and only if `G(θ) ≤ x`. -/
theorem one_div_lt_iff_egyptianGreedyStep_le {θ : ℝ} (h0 : 0 < θ) {x : ℕ} (hx : 0 < x) :
    1 / (x : ℝ) < θ ↔ egyptianGreedyStep θ ≤ x := by
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr hx
  rw [one_div_lt hx_pos h0, ← Nat.floor_lt (by positivity), egyptianGreedyStep_def]
  omega

/-- Sandwich characterization of `G(θ)`: for `θ > 0` and `a ≥ 2`, `G(θ) = a` if and only if
`1 / a < θ` and `θ ≤ 1 / (a - 1)`. -/
theorem egyptianGreedyStep_eq_iff {θ : ℝ} (h0 : 0 < θ) {a : ℕ} (ha : 2 ≤ a) :
    egyptianGreedyStep θ = a ↔ 1 / (a : ℝ) < θ ∧ θ ≤ 1 / ((a : ℝ) - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, a = m + 1 := ⟨a - 1, by omega⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hsub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have hcast1 : (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; rfl
  rw [egyptianGreedyStep_def, Nat.add_right_cancel_iff, Nat.floor_eq_iff (by positivity), hsub,
    ← le_one_div h0 hm_pos, hcast1, ← one_div_lt hm1_pos h0, and_comm]

/-- Evaluation of `egyptianGreedyStep` at the reciprocal `(q : ℝ)⁻¹` of a positive natural
number. -/
@[simp, grind =]
theorem egyptianGreedyStep_inv_nat {q : ℕ} (hq : 0 < q) :
    egyptianGreedyStep (q : ℝ)⁻¹ = q + 1 := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  refine (egyptianGreedyStep_eq_iff (inv_pos.mpr hq_pos) (by omega)).mpr ⟨?_, ?_⟩
  · rw [one_div]
    exact inv_strictAnti₀ hq_pos (by exact_mod_cast Nat.lt_succ_self q)
  · rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, one_div]

/-- Evaluation of `egyptianGreedyStep` at a unit fraction `1 / q` (`0 < q`). -/
@[grind =]
theorem egyptianGreedyStep_one_div_nat {q : ℕ} (hq : 0 < q) :
    egyptianGreedyStep (1 / (q : ℝ)) = q + 1 := by
  rw [one_div, egyptianGreedyStep_inv_nat hq]

/-- At `θ = 1`, the greedy step denominator is `G(1) = 2`. -/
@[simp, grind =]
theorem egyptianGreedyStep_one : egyptianGreedyStep 1 = 2 := by
  simpa only [Nat.cast_one, inv_one] using egyptianGreedyStep_inv_nat Nat.one_pos

/-! ### 2. Greedy Remainder and Denominator Sequences -/

/-- The 0-indexed sequence of remainders in the infinite greedy Egyptian fraction expansion of `θ`,
defined recursively by `r₀ = θ` and `r_{n + 1} = r_n - 1 / G(r_n)`. -/
noncomputable def egyptianGreedyRem (θ : ℝ) : ℕ → ℝ
  | 0 => θ
  | n + 1 => egyptianGreedyRem θ n - 1 / (egyptianGreedyStep (egyptianGreedyRem θ n) : ℝ)

/-- The 0-indexed sequence of denominators produced by the infinite greedy Egyptian fraction
algorithm applied to `θ`, defined by `a_n = G(r_n)`. -/
noncomputable def egyptianGreedy (θ : ℝ) (n : ℕ) : ℕ :=
  egyptianGreedyStep (egyptianGreedyRem θ n)

/-- Definitional equality for `Real.egyptianGreedy`. -/
theorem egyptianGreedy_def (θ : ℝ) (n : ℕ) :
    egyptianGreedy θ n = egyptianGreedyStep (egyptianGreedyRem θ n) := by
  rfl

/-- Initial greedy remainder `egyptianGreedyRem θ 0 = θ`. -/
@[simp, grind =]
theorem egyptianGreedyRem_zero (θ : ℝ) : egyptianGreedyRem θ 0 = θ := by
  rfl

/-- One-step recurrence `r_{n + 1} = r_n - 1 / a_n` for the greedy remainder. -/
@[simp, grind =]
theorem egyptianGreedyRem_succ (θ : ℝ) (n : ℕ) :
    egyptianGreedyRem θ (n + 1) = egyptianGreedyRem θ n - 1 / (egyptianGreedy θ n : ℝ) := by
  rfl

/-- Initial greedy denominator `egyptianGreedy θ 0 = egyptianGreedyStep θ`. -/
@[simp, grind =]
theorem egyptianGreedy_zero (θ : ℝ) : egyptianGreedy θ 0 = egyptianGreedyStep θ := by
  rfl

/-- Every greedy denominator `egyptianGreedy θ n` is strictly positive. -/
@[simp, grind .]
theorem egyptianGreedy_pos (θ : ℝ) (n : ℕ) : 0 < egyptianGreedy θ n := by
  exact egyptianGreedyStep_pos _

/-- Semigroup shift property for greedy remainders: advancing `m + k` steps from `θ` coincides with
advancing `k` steps from the `m`-th remainder `egyptianGreedyRem θ m`. -/
theorem egyptianGreedyRem_add (θ : ℝ) (m k : ℕ) :
    egyptianGreedyRem θ (m + k) = egyptianGreedyRem (egyptianGreedyRem θ m) k := by
  induction k with
  | zero => simp only [Nat.add_zero, egyptianGreedyRem_zero]
  | succ k ih =>
    rw [Nat.add_succ, egyptianGreedyRem_succ, egyptianGreedyRem_succ, egyptianGreedy_def,
      egyptianGreedy_def, ih]

/-- Shift equivariance of greedy denominators: the `(m + k)`-th greedy denominator of `θ` equals
the `k`-th greedy denominator of `egyptianGreedyRem θ m`. -/
theorem egyptianGreedy_add (θ : ℝ) (m k : ℕ) :
    egyptianGreedy θ (m + k) = egyptianGreedy (egyptianGreedyRem θ m) k := by
  rw [egyptianGreedy_def, egyptianGreedy_def, egyptianGreedyRem_add]

/-- Explicit partial-sum formula `r_m = θ - ∑_{i < m} 1 / a_i` for the `m`-th greedy remainder. -/
theorem egyptianGreedyRem_eq_sub_sum (θ : ℝ) (m : ℕ) :
    egyptianGreedyRem θ m = θ - ∑ i ∈ Finset.range m, 1 / (egyptianGreedy θ i : ℝ) := by
  induction m with
  | zero => simp only [egyptianGreedyRem_zero, Finset.range_zero, Finset.sum_empty, sub_zero]
  | succ m ih => rw [egyptianGreedyRem_succ, ih, Finset.sum_range_succ, sub_sub]

/-- Conservation identity `(∑_{i < m} 1 / a_i) + r_m = θ` at step `m` of the greedy algorithm. -/
theorem sum_egyptianGreedy_add_rem (θ : ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range m, 1 / (egyptianGreedy θ i : ℝ)) + egyptianGreedyRem θ m = θ := by
  rw [egyptianGreedyRem_eq_sub_sum, add_sub_cancel]

/-! ### 3. Positivity, Quadratic Growth, and Series Convergence on `(0, 1]` -/

private lemma egyptianGreedyRem_mem_Ioc {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (n : ℕ) :
    egyptianGreedyRem θ n ∈ Set.Ioc 0 1 := by
  induction n with
  | zero => exact ⟨h0, h1⟩
  | succ n ih =>
    rw [egyptianGreedyRem_succ, egyptianGreedy_def]
    have hlt : 1 / (egyptianGreedyStep (egyptianGreedyRem θ n) : ℝ) < egyptianGreedyRem θ n :=
      one_div_egyptianGreedyStep_lt ih.1
    have hnonneg : 0 ≤ 1 / (egyptianGreedyStep (egyptianGreedyRem θ n) : ℝ) := by positivity
    exact ⟨sub_pos.mpr hlt, by linarith [ih.2]⟩

/-- Strict positivity `0 < r_n` of all greedy remainders when `θ ∈ (0, 1]`. -/
theorem egyptianGreedyRem_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (n : ℕ) :
    0 < egyptianGreedyRem θ n :=
  (egyptianGreedyRem_mem_Ioc h0 h1 n).1

/-- Upper bound `r_n ≤ 1` on all greedy remainders when `θ ∈ (0, 1]`. -/
theorem egyptianGreedyRem_le_one {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (n : ℕ) :
    egyptianGreedyRem θ n ≤ 1 :=
  (egyptianGreedyRem_mem_Ioc h0 h1 n).2

/-- Stepwise strict underapproximation `1 / a_n < r_n` for `θ ∈ (0, 1]`. -/
theorem one_div_egyptianGreedy_lt_rem {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (n : ℕ) :
    1 / (egyptianGreedy θ n : ℝ) < egyptianGreedyRem θ n :=
  one_div_egyptianGreedyStep_lt (egyptianGreedyRem_pos h0 h1 n)

/-- Stepwise upper bound `r_n ≤ 1 / (a_n - 1)` on the `n`-th greedy remainder for `θ ∈ (0, 1]`. -/
theorem egyptianGreedyRem_le_one_div_sub_one {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (n : ℕ) :
    egyptianGreedyRem θ n ≤ 1 / ((egyptianGreedy θ n : ℝ) - 1) :=
  le_one_div_egyptianGreedyStep_sub_one (egyptianGreedyRem_pos h0 h1 n)
    (egyptianGreedyRem_le_one h0 h1 n)

/-- Every finite partial sum `∑_{i < m} 1 / a_i` strictly underapproximates `θ ∈ (0, 1]`. -/
theorem sum_range_egyptianGreedy_lt {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (m : ℕ) :
    ∑ i ∈ Finset.range m, 1 / (egyptianGreedy θ i : ℝ) < θ := by
  have hrem : 0 < egyptianGreedyRem θ m := egyptianGreedyRem_pos h0 h1 m
  have hsum : (∑ i ∈ Finset.range m, 1 / (egyptianGreedy θ i : ℝ)) + egyptianGreedyRem θ m = θ :=
    sum_egyptianGreedy_add_rem θ m
  linarith

/-- Every greedy denominator satisfies `2 ≤ a_n` when `θ ∈ (0, 1]`. -/
theorem two_le_egyptianGreedy {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (n : ℕ) :
    2 ≤ egyptianGreedy θ n :=
  two_le_egyptianGreedyStep (egyptianGreedyRem_pos h0 h1 n) (egyptianGreedyRem_le_one h0 h1 n)

/-- Quadratic growth inequality `a_n^2 - a_n + 1 ≤ a_{n + 1}` for consecutive denominators of the
greedy Egyptian expansion of any `θ ∈ (0, 1]`. -/
theorem sq_sub_add_one_le_egyptianGreedy_succ {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (n : ℕ) :
    (egyptianGreedy θ n) ^ 2 - egyptianGreedy θ n + 1 ≤ egyptianGreedy θ (n + 1) := by
  set a : ℕ := egyptianGreedy θ n
  have ha2 : 2 ≤ a := two_le_egyptianGreedy h0 h1 n
  have ha_lt_sq : a < a ^ 2 := by nlinarith
  have ha_le_sq : a ≤ a ^ 2 := ha_lt_sq.le
  set m : ℕ := a ^ 2 - a
  have hm_pos_nat : 0 < m := Nat.sub_pos_of_lt ha_lt_sq
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos_nat
  have ha_real : (2 : ℝ) ≤ a := by exact_mod_cast ha2
  have ha_ne : (a : ℝ) ≠ 0 := by linarith
  have ha1_ne : (a : ℝ) - 1 ≠ 0 := by linarith
  have hm_cast : (m : ℝ) = (a : ℝ) * ((a : ℝ) - 1) := by
    rw [Nat.cast_sub ha_le_sq, Nat.cast_pow]
    ring
  have hr_next_pos : 0 < egyptianGreedyRem θ (n + 1) := egyptianGreedyRem_pos h0 h1 (n + 1)
  have hr_le : egyptianGreedyRem θ n ≤ 1 / ((a : ℝ) - 1) :=
    egyptianGreedyRem_le_one_div_sub_one h0 h1 n
  have hr_next_le : egyptianGreedyRem θ (n + 1) ≤ 1 / (m : ℝ) := by
    calc egyptianGreedyRem θ (n + 1)
        = egyptianGreedyRem θ n - 1 / (a : ℝ) := egyptianGreedyRem_succ θ n
      _ ≤ 1 / ((a : ℝ) - 1) - 1 / (a : ℝ) := sub_le_sub_right hr_le _
      _ = 1 / ((a : ℝ) * ((a : ℝ) - 1)) := by field_simp; ring
      _ = 1 / (m : ℝ) := by rw [hm_cast]
  have hm_le_inv : (m : ℝ) ≤ 1 / egyptianGreedyRem θ (n + 1) :=
    (le_one_div hr_next_pos hm_pos).mp hr_next_le
  have hm_le_fl : m ≤ ⌊1 / egyptianGreedyRem θ (n + 1)⌋₊ := Nat.le_floor hm_le_inv
  rw [egyptianGreedy_def, egyptianGreedyStep_def]
  omega

/-- Strict monotonicity of the greedy denominator sequence `egyptianGreedy θ` for `θ ∈ (0, 1]`. -/
theorem strictMono_egyptianGreedy {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    StrictMono (egyptianGreedy θ) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have ha2 : 2 ≤ egyptianGreedy θ n := two_le_egyptianGreedy h0 h1 n
  have hsq : 2 * egyptianGreedy θ n ≤ (egyptianGreedy θ n) ^ 2 := by nlinarith
  have hstep := sq_sub_add_one_le_egyptianGreedy_succ h0 h1 n
  omega

/-- Linear lower bound `n + 2 ≤ a_n` on greedy denominators for `θ ∈ (0, 1]`. -/
theorem add_two_le_egyptianGreedy {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (n : ℕ) :
    n + 2 ≤ egyptianGreedy θ n := by
  induction n with
  | zero => exact two_le_egyptianGreedy h0 h1 0
  | succ n ih =>
    have hlt : egyptianGreedy θ n < egyptianGreedy θ (n + 1) :=
      strictMono_egyptianGreedy h0 h1 (Nat.lt_succ_self n)
    omega

/-- For `θ ∈ (0, 1]`, the infinite Egyptian series `∑_{n ≥ 0} 1 / a_n` has sum `θ`. -/
theorem hasSum_one_div_egyptianGreedy {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    HasSum (fun n ↦ 1 / (egyptianGreedy θ n : ℝ)) θ := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by positivity)]
  have hrem_zero : Tendsto (egyptianGreedyRem θ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (fun m ↦ (egyptianGreedyRem_pos h0 h1 m).le) fun m ↦ ?_
    have hm_le : (m : ℝ) + 1 ≤ (egyptianGreedy θ m : ℝ) - 1 := by
      have hm2 : ((m + 2 : ℕ) : ℝ) ≤ egyptianGreedy θ m :=
        Nat.cast_le.mpr (add_two_le_egyptianGreedy h0 h1 m)
      rw [Nat.cast_add, Nat.cast_ofNat] at hm2
      linarith
    exact (egyptianGreedyRem_le_one_div_sub_one h0 h1 m).trans
      (one_div_le_one_div_of_le (by positivity) hm_le)
  have hsub : (fun m ↦ ∑ i ∈ Finset.range m, 1 / (egyptianGreedy θ i : ℝ)) =
      fun m ↦ θ - egyptianGreedyRem θ m := by
    ext m
    linarith [sum_egyptianGreedy_add_rem θ m]
  rw [hsub]
  simpa only [sub_zero] using tendsto_const_nhds.sub hrem_zero

/-- Summability of the reciprocal greedy denominator series `∑_{n ≥ 0} 1 / a_n` for `θ ∈ (0, 1]`. -/
theorem summable_one_div_egyptianGreedy {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    Summable (fun n ↦ 1 / (egyptianGreedy θ n : ℝ)) :=
  (hasSum_one_div_egyptianGreedy h0 h1).summable

/-- Evaluation `(∑' n, 1 / a_n) = θ` of the greedy Egyptian fraction series for `θ ∈ (0, 1]`. -/
theorem tsum_one_div_egyptianGreedy {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    (∑' n : ℕ, 1 / (egyptianGreedy θ n : ℝ)) = θ :=
  (hasSum_one_div_egyptianGreedy h0 h1).tsum_eq

/-- Tail-series formula `r_m = ∑'_{k ≥ 0} 1 / a_{m + k}` for the `m`-th greedy remainder when
`θ ∈ (0, 1]`. -/
theorem egyptianGreedyRem_eq_tsum_shift {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (m : ℕ) :
    egyptianGreedyRem θ m = ∑' k : ℕ, 1 / (egyptianGreedy θ (m + k) : ℝ) := by
  simp_rw [egyptianGreedy_add]
  exact (tsum_one_div_egyptianGreedy (egyptianGreedyRem_pos h0 h1 m)
    (egyptianGreedyRem_le_one h0 h1 m)).symm

/-! ### 4. Nathanson's Growth-Condition Characterization -/

private lemma add_two_le_of_sq_sub_add_one_le {c : ℕ → ℕ} (hc0 : 2 ≤ c 0)
    (hstep : ∀ n, (c n) ^ 2 - c n + 1 ≤ c (n + 1)) (n : ℕ) :
    n + 2 ≤ c n := by
  induction n with
  | zero => exact hc0
  | succ n ih =>
    have hsq : 2 * c n ≤ (c n) ^ 2 := by nlinarith
    have hst := hstep n
    omega

private lemma one_div_le_sub_of_sq_sub_add_one_le {c : ℕ → ℕ} (hc0 : 2 ≤ c 0)
    (hstep : ∀ n, (c n) ^ 2 - c n + 1 ≤ c (n + 1)) (k : ℕ) :
    1 / (c k : ℝ) ≤ 1 / ((c k : ℝ) - 1) - 1 / ((c (k + 1) : ℝ) - 1) := by
  have hck2 : 2 ≤ c k := le_trans (by omega) (add_two_le_of_sq_sub_add_one_le hc0 hstep k)
  have hck_real : (2 : ℝ) ≤ c k := by exact_mod_cast hck2
  have hck_ne : (c k : ℝ) ≠ 0 := by linarith
  have hck1_ne : (c k : ℝ) - 1 ≠ 0 := by linarith
  have hprod_pos : 0 < (c k : ℝ) * ((c k : ℝ) - 1) := by nlinarith
  have hle_sq : c k ≤ (c k) ^ 2 := by nlinarith
  have hstep_nat : (c k) ^ 2 - c k ≤ c (k + 1) - 1 := by have := hstep k; omega
  have hstep_real : (c k : ℝ) * ((c k : ℝ) - 1) ≤ (c (k + 1) : ℝ) - 1 := by
    have hcast : (((c k) ^ 2 - c k : ℕ) : ℝ) ≤ ((c (k + 1) - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hstep_nat
    have hck1_ge1 : 1 ≤ c (k + 1) :=
      le_trans (by omega) (add_two_le_of_sq_sub_add_one_le hc0 hstep (k + 1))
    rw [Nat.cast_sub hle_sq, Nat.cast_pow, Nat.cast_sub hck1_ge1, Nat.cast_one] at hcast
    linarith
  have hinv : 1 / ((c (k + 1) : ℝ) - 1) ≤ 1 / ((c k : ℝ) * ((c k : ℝ) - 1)) :=
    one_div_le_one_div_of_le hprod_pos hstep_real
  have hdiff : 1 / ((c k : ℝ) * ((c k : ℝ) - 1)) = 1 / ((c k : ℝ) - 1) - 1 / (c k : ℝ) := by
    field_simp
    ring
  linarith

private lemma sum_range_shift_le_of_sq_sub_add_one_le {c : ℕ → ℕ} (hc0 : 2 ≤ c 0)
    (hstep : ∀ n, (c n) ^ 2 - c n + 1 ≤ c (n + 1)) (n M : ℕ) :
    ∑ j ∈ Finset.range M, 1 / (c (n + j) : ℝ) ≤ 1 / ((c n : ℝ) - 1) := by
  suffices htel : ∑ j ∈ Finset.range M, 1 / (c (n + j) : ℝ) ≤
      1 / ((c n : ℝ) - 1) - 1 / ((c (n + M) : ℝ) - 1) by
    have hcM : 2 ≤ c (n + M) :=
      le_trans (by omega) (add_two_le_of_sq_sub_add_one_le hc0 hstep (n + M))
    have hcM_real : (2 : ℝ) ≤ c (n + M) := by exact_mod_cast hcM
    have hpos : 0 ≤ 1 / ((c (n + M) : ℝ) - 1) := one_div_nonneg.mpr (by linarith)
    linarith
  induction M with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.add_zero, sub_self, le_rfl]
  | succ M ih =>
    rw [Finset.sum_range_succ, Nat.add_succ]
    linarith [one_div_le_sub_of_sq_sub_add_one_le hc0 hstep (n + M)]

private lemma summable_shift_of_sq_sub_add_one_le {c : ℕ → ℕ} (hc0 : 2 ≤ c 0)
    (hstep : ∀ n, (c n) ^ 2 - c n + 1 ≤ c (n + 1)) (n : ℕ) :
    Summable (fun k ↦ 1 / (c (n + k) : ℝ)) :=
  summable_of_sum_range_le (fun _ ↦ by positivity)
    (sum_range_shift_le_of_sq_sub_add_one_le hc0 hstep n)

/-- Any sequence `c : ℕ → ℕ` satisfying `2 ≤ c 0` and `c n ^ 2 - c n + 1 ≤ c (n + 1)` has a
summable reciprocal series `∑_{n ≥ 0} 1 / c n`. -/
theorem summable_one_div_of_sq_sub_add_one_le {c : ℕ → ℕ} (hc0 : 2 ≤ c 0)
    (hstep : ∀ n, (c n) ^ 2 - c n + 1 ≤ c (n + 1)) :
    Summable (fun n ↦ 1 / (c n : ℝ)) := by
  simpa only [Nat.zero_add] using summable_shift_of_sq_sub_add_one_le hc0 hstep 0

private lemma one_div_lt_tsum_shift_of_sq_sub_add_one_le {c : ℕ → ℕ} (hc0 : 2 ≤ c 0)
    (hstep : ∀ n, (c n) ^ 2 - c n + 1 ≤ c (n + 1)) (n : ℕ) :
    1 / (c n : ℝ) < ∑' k : ℕ, 1 / (c (n + k) : ℝ) := by
  have hsum := summable_shift_of_sq_sub_add_one_le hc0 hstep n
  have hle : ∑ k ∈ Finset.range 2, 1 / (c (n + k) : ℝ) ≤ ∑' k : ℕ, 1 / (c (n + k) : ℝ) :=
    hsum.sum_le_tsum (Finset.range 2) fun _ _ ↦ by positivity
  rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.add_zero] at hle
  have hc1_pos : (0 : ℝ) < c (n + 1) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (add_two_le_of_sq_sub_add_one_le hc0 hstep (n + 1)))
  have hterm_pos : 0 < 1 / (c (n + 1) : ℝ) := one_div_pos.mpr hc1_pos
  linarith

private lemma tsum_shift_le_one_div_sub_one_of_sq_sub_add_one_le {c : ℕ → ℕ} (hc0 : 2 ≤ c 0)
    (hstep : ∀ n, (c n) ^ 2 - c n + 1 ≤ c (n + 1)) (n : ℕ) :
    (∑' k : ℕ, 1 / (c (n + k) : ℝ)) ≤ 1 / ((c n : ℝ) - 1) :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity)
    (sum_range_shift_le_of_sq_sub_add_one_le hc0 hstep n)

/-- For any sequence `c : ℕ → ℕ` with `2 ≤ c 0` and `c n ^ 2 - c n + 1 ≤ c (n + 1)`, the sum
`∑'_{n ≥ 0} 1 / c n` is strictly positive. -/
theorem tsum_one_div_pos_of_sq_sub_add_one_le {c : ℕ → ℕ} (hc0 : 2 ≤ c 0)
    (hstep : ∀ n, (c n) ^ 2 - c n + 1 ≤ c (n + 1)) :
    0 < ∑' n : ℕ, 1 / (c n : ℝ) := by
  have hc0_pos : (0 : ℝ) < 1 / (c 0 : ℝ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hc0))
  have hlt := one_div_lt_tsum_shift_of_sq_sub_add_one_le hc0 hstep 0
  simp only [Nat.zero_add] at hlt
  exact hc0_pos.trans hlt

/-- For any sequence `c : ℕ → ℕ` with `2 ≤ c 0` and `c n ^ 2 - c n + 1 ≤ c (n + 1)`, the sum
`∑'_{n ≥ 0} 1 / c n` is at most `1`. -/
theorem tsum_one_div_le_one_of_sq_sub_add_one_le {c : ℕ → ℕ} (hc0 : 2 ≤ c 0)
    (hstep : ∀ n, (c n) ^ 2 - c n + 1 ≤ c (n + 1)) :
    (∑' n : ℕ, 1 / (c n : ℝ)) ≤ 1 := by
  have hle := tsum_shift_le_one_div_sub_one_of_sq_sub_add_one_le hc0 hstep 0
  simp only [Nat.zero_add] at hle
  have hc0_real : (2 : ℝ) ≤ c 0 := by exact_mod_cast hc0
  exact hle.trans (div_le_one_of_le₀ (by linarith) (by linarith))

/-- If `2 ≤ c 0` and `c n ^ 2 - c n + 1 ≤ c (n + 1)` for all `n`, then the greedy Egyptian
algorithm applied to `∑'_{n ≥ 0} 1 / c n` recovers `c` termwise. -/
theorem egyptianGreedy_tsum_eq_of_sq_sub_add_one_le {c : ℕ → ℕ} (hc0 : 2 ≤ c 0)
    (hstep : ∀ n, (c n) ^ 2 - c n + 1 ≤ c (n + 1)) :
    egyptianGreedy (∑' n : ℕ, 1 / (c n : ℝ)) = c := by
  let s : ℕ → ℝ := fun n ↦ ∑' k : ℕ, 1 / (c (n + k) : ℝ)
  have hs_step : ∀ n, egyptianGreedyStep (s n) = c n := fun n ↦ by
    have hcn2 : 2 ≤ c n := le_trans (by omega) (add_two_le_of_sq_sub_add_one_le hc0 hstep n)
    have hlt : 1 / (c n : ℝ) < s n := one_div_lt_tsum_shift_of_sq_sub_add_one_le hc0 hstep n
    have hcn_pos : 0 < 1 / (c n : ℝ) :=
      one_div_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hcn2))
    exact (egyptianGreedyStep_eq_iff (hcn_pos.trans hlt) hcn2).mpr
      ⟨hlt, tsum_shift_le_one_div_sub_one_of_sq_sub_add_one_le hc0 hstep n⟩
  have hs_rem : ∀ n, egyptianGreedyRem (s 0) n = s n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [egyptianGreedyRem_succ, egyptianGreedy_def, ih, hs_step n]
      have hsplit := (summable_shift_of_sq_sub_add_one_le hc0 hstep n).tsum_eq_zero_add
      have htail : (∑' k : ℕ, 1 / (c (n + (k + 1)) : ℝ)) = s (n + 1) :=
        tsum_congr fun k ↦ by rw [Nat.add_assoc, Nat.add_comm 1 k]
      dsimp only [s] at hsplit ⊢
      rw [Nat.add_zero, htail] at hsplit
      linarith
  have hs0 : (∑' n : ℕ, 1 / (c n : ℝ)) = s 0 :=
    tsum_congr fun n ↦ by rw [Nat.zero_add]
  rw [hs0]
  ext n
  rw [egyptianGreedy_def, hs_rem n, hs_step n]

/-- A sequence `c : ℕ → ℕ` equals `egyptianGreedy θ` for some `θ ∈ (0, 1]` if and only if
`2 ≤ c 0` and `c n ^ 2 - c n + 1 ≤ c (n + 1)` for every `n`. -/
theorem exists_mem_Ioc_egyptianGreedy_eq_iff {c : ℕ → ℕ} :
    (∃ θ ∈ Set.Ioc (0 : ℝ) 1, egyptianGreedy θ = c) ↔
      2 ≤ c 0 ∧ ∀ n, (c n) ^ 2 - c n + 1 ≤ c (n + 1) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    exact ⟨two_le_egyptianGreedy h0 h1 0, sq_sub_add_one_le_egyptianGreedy_succ h0 h1⟩
  · rintro ⟨hc0, hstep⟩
    exact ⟨∑' n : ℕ, 1 / (c n : ℝ),
      ⟨tsum_one_div_pos_of_sq_sub_add_one_le hc0 hstep,
        tsum_one_div_le_one_of_sq_sub_add_one_le hc0 hstep⟩,
      egyptianGreedy_tsum_eq_of_sq_sub_add_one_le hc0 hstep⟩

/-! ### 5. Unit-Fraction Seeds and Sylvester's Sequence -/

/-- Closed-form product formula for the `n`-th greedy remainder of a unit fraction `1 / q`
(`0 < q`): `r_n = 1 / (q * ∏_{i < n} a_i)`. -/
theorem egyptianGreedyRem_one_div_nat {q : ℕ} (hq : 0 < q) (n : ℕ) :
    egyptianGreedyRem (1 / (q : ℝ)) n =
      1 / ((q : ℝ) * ∏ i ∈ Finset.range n, (egyptianGreedy (1 / (q : ℝ)) i : ℝ)) := by
  induction n with
  | zero => simp only [egyptianGreedyRem_zero, Finset.range_zero, Finset.prod_empty, mul_one]
  | succ n ih =>
    set P : ℕ := q * ∏ i ∈ Finset.range n, egyptianGreedy (1 / (q : ℝ)) i
    have hP_pos : 0 < P :=
      Nat.mul_pos hq (Finset.prod_pos fun i _ ↦ egyptianGreedy_pos (1 / (q : ℝ)) i)
    have hP_cast : (P : ℝ) = (q : ℝ) * ∏ i ∈ Finset.range n, (egyptianGreedy (1 / (q : ℝ)) i : ℝ) :=
      by simp only [P, Nat.cast_mul, Nat.cast_prod]
    have han : egyptianGreedy (1 / (q : ℝ)) n = P + 1 := by
      rw [egyptianGreedy_def, ih, ← hP_cast, egyptianGreedyStep_one_div_nat hP_pos]
    have hP_ne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP_pos.ne'
    have hP1_ne : (P : ℝ) + 1 ≠ 0 := by positivity
    rw [egyptianGreedyRem_succ, ih, ← hP_cast, Finset.prod_range_succ, ← mul_assoc, ← hP_cast,
      han, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

/-- Product-plus-one formula `a_n = q * (∏_{i < n} a_i) + 1` for the greedy denominators of a unit
fraction `1 / q` (`0 < q`). -/
theorem egyptianGreedy_one_div_nat_eq_prod_add_one {q : ℕ} (hq : 0 < q) (n : ℕ) :
    egyptianGreedy (1 / (q : ℝ)) n =
      q * (∏ i ∈ Finset.range n, egyptianGreedy (1 / (q : ℝ)) i) + 1 := by
  set P : ℕ := q * ∏ i ∈ Finset.range n, egyptianGreedy (1 / (q : ℝ)) i
  have hP_pos : 0 < P :=
    Nat.mul_pos hq (Finset.prod_pos fun i _ ↦ egyptianGreedy_pos (1 / (q : ℝ)) i)
  have hP_cast : (P : ℝ) = (q : ℝ) * ∏ i ∈ Finset.range n, (egyptianGreedy (1 / (q : ℝ)) i : ℝ) :=
    by simp only [P, Nat.cast_mul, Nat.cast_prod]
  rw [egyptianGreedy_def, egyptianGreedyRem_one_div_nat hq n, ← hP_cast,
    egyptianGreedyStep_one_div_nat hP_pos]

/-- Exact quadratic recurrence `a_{n + 1} = a_n^2 - a_n + 1` for the greedy denominators of any
unit fraction `1 / q` (`0 < q`). -/
theorem egyptianGreedy_one_div_nat_succ {q : ℕ} (hq : 0 < q) (n : ℕ) :
    egyptianGreedy (1 / (q : ℝ)) (n + 1) =
      (egyptianGreedy (1 / (q : ℝ)) n) ^ 2 - egyptianGreedy (1 / (q : ℝ)) n + 1 := by
  set P : ℕ := q * ∏ i ∈ Finset.range n, egyptianGreedy (1 / (q : ℝ)) i
  have han : egyptianGreedy (1 / (q : ℝ)) n = P + 1 :=
    egyptianGreedy_one_div_nat_eq_prod_add_one hq n
  rw [egyptianGreedy_one_div_nat_eq_prod_add_one hq (n + 1), Finset.prod_range_succ, ← mul_assoc,
    show q * ∏ i ∈ Finset.range n, egyptianGreedy (1 / (q : ℝ)) i = P from rfl, han,
    show (P + 1) ^ 2 = P * (P + 1) + (P + 1) by ring, Nat.add_sub_cancel]

/-- Closed-form remainder `r_n = 1 / ∏_{i < n} a_i` for Sylvester's sequence `egyptianGreedy 1`. -/
theorem egyptianGreedyRem_one (n : ℕ) :
    egyptianGreedyRem 1 n = 1 / ∏ i ∈ Finset.range n, (egyptianGreedy 1 i : ℝ) := by
  simpa only [Nat.cast_one, div_one, one_mul] using egyptianGreedyRem_one_div_nat Nat.one_pos n

/-- Initial term `egyptianGreedy 1 0 = 2` of Sylvester's sequence. -/
@[grind =]
theorem egyptianGreedy_one_zero : egyptianGreedy 1 0 = 2 := by
  simp only [egyptianGreedy_zero, egyptianGreedyStep_one]

/-- Sylvester's quadratic recurrence `a_{n + 1} = a_n^2 - a_n + 1` at `θ = 1`. -/
theorem egyptianGreedy_one_succ (n : ℕ) :
    egyptianGreedy 1 (n + 1) = (egyptianGreedy 1 n) ^ 2 - egyptianGreedy 1 n + 1 := by
  simpa only [Nat.cast_one, div_one] using egyptianGreedy_one_div_nat_succ Nat.one_pos n

/-- Sylvester's product-plus-one identity `a_n = (∏_{i < n} a_i) + 1` at `θ = 1`. -/
theorem egyptianGreedy_one_eq_prod_add_one (n : ℕ) :
    egyptianGreedy 1 n = (∏ i ∈ Finset.range n, egyptianGreedy 1 i) + 1 := by
  simpa only [Nat.cast_one, div_one, one_mul] using
    egyptianGreedy_one_div_nat_eq_prod_add_one Nat.one_pos n

/-- Termwise minimality of Sylvester's sequence `egyptianGreedy 1`: for every sequence `c : ℕ → ℕ`
with `2 ≤ c 0` and `c n ^ 2 - c n + 1 ≤ c (n + 1)`, one has `egyptianGreedy 1 n ≤ c n` for all
`n`. -/
theorem egyptianGreedy_one_le_of_sq_sub_add_one_le {c : ℕ → ℕ} (hc0 : 2 ≤ c 0)
    (hstep : ∀ n, (c n) ^ 2 - c n + 1 ≤ c (n + 1)) (n : ℕ) :
    egyptianGreedy 1 n ≤ c n := by
  induction n with
  | zero => simpa only [egyptianGreedy_one_zero] using hc0
  | succ n ih =>
    rw [egyptianGreedy_one_succ]
    set a : ℕ := egyptianGreedy 1 n
    have ha1 : 1 ≤ a := Nat.succ_le_of_lt (egyptianGreedy_pos 1 n)
    have hb1 : 1 ≤ c n := le_trans ha1 ih
    have ha_mul : a ^ 2 - a = a * (a - 1) := by
      obtain ⟨k, hk⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel, show (k + 1) ^ 2 = (k + 1) * k + (k + 1) by ring,
        Nat.add_sub_cancel]
    have hb_mul : (c n) ^ 2 - c n = c n * (c n - 1) := by
      obtain ⟨k, hcn⟩ : ∃ k, c n = k + 1 := ⟨c n - 1, by omega⟩
      rw [hcn, Nat.add_sub_cancel, show (k + 1) ^ 2 = (k + 1) * k + (k + 1) by ring,
        Nat.add_sub_cancel]
    have hmono : a ^ 2 - a ≤ (c n) ^ 2 - c n := by
      rw [ha_mul, hb_mul]
      exact Nat.mul_le_mul ih (Nat.sub_le_sub_right ih 1)
    exact (Nat.add_le_add_right hmono 1).trans (hstep n)

/-- For every `θ ∈ (0, 1]` and `n : ℕ`, Sylvester's sequence bounds `egyptianGreedy θ` from
below: `egyptianGreedy 1 n ≤ egyptianGreedy θ n`. -/
theorem egyptianGreedy_one_le {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (n : ℕ) :
    egyptianGreedy 1 n ≤ egyptianGreedy θ n :=
  egyptianGreedy_one_le_of_sq_sub_add_one_le (two_le_egyptianGreedy h0 h1 0)
    (sq_sub_add_one_le_egyptianGreedy_succ h0 h1) n

/-- Second term `egyptianGreedy 1 1 = 3` of Sylvester's sequence. -/
@[simp, grind =]
theorem egyptianGreedy_one_one : egyptianGreedy 1 1 = 3 := by
  rw [egyptianGreedy_one_succ, egyptianGreedy_one_zero]
  norm_num

/-- Third term `egyptianGreedy 1 2 = 7` of Sylvester's sequence. -/
@[simp, grind =]
theorem egyptianGreedy_one_two : egyptianGreedy 1 2 = 7 := by
  rw [egyptianGreedy_one_succ, egyptianGreedy_one_one]
  norm_num

/-- Fourth term `egyptianGreedy 1 3 = 43` of Sylvester's sequence. -/
@[simp, grind =]
theorem egyptianGreedy_one_three : egyptianGreedy 1 3 = 43 := by
  rw [egyptianGreedy_one_succ, egyptianGreedy_one_two]
  norm_num

/-- Fifth term `egyptianGreedy 1 4 = 1807` of Sylvester's sequence. -/
@[simp, grind =]
theorem egyptianGreedy_one_four : egyptianGreedy 1 4 = 1807 := by
  rw [egyptianGreedy_one_succ, egyptianGreedy_one_three]
  norm_num

end Real
