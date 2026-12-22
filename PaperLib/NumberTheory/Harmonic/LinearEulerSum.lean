module

public import PaperLib.NumberTheory.Harmonic.OddHarmonic
public import PaperLib.NumberTheory.MultipleZeta.Basic

/-!
# Linear Euler Sums, Depth-Two Multiple Zeta Bridges, and Dyadic Parity

This module defines the classical linear Euler sum $S_{n,m} = \sum_{k=1}^\infty \frac{H_{k,n}}{k^m}$
and its three level-$2$ odd-harmonic companions $T^1_{n,m}$, $O_{n,m}$, and $M_{n,m}$, following:
* canonical series definitions (`Harmonic.linearEulerSum`, `Harmonic.oddHarmonicEulerSum`,
  `Harmonic.oddEulerSum`, `Harmonic.genHarmonicOddEulerSum`) and convergent weight-reduction
  evaluations at numerator order $0$ for $m \ge 3$;
* summability for $n \ge 1, m \ge 2$, sharp divergence for $m < 2$ and at $(0, 2)$, nonnegativity,
  strict positivity ($S_{n,m} > 1 > 0$), and antitonicity in both exponents;
* strict-tail shift identities and bridges identifying $S_{n,m} = \zeta^\ast(m, n)$
  (`MultipleZeta.multipleZetaStar`) and $\sum_{k=0}^\infty \frac{H_{k,n}}{(k + 1)^m} = \zeta(m, n)$
  (`MultipleZeta.multipleZeta`);
* stuffle reflection, diagonal evaluations, and dyadic parity decompositions linking all four
  linear Euler sum families.

## Main declarations

- `Harmonic.linearEulerSum`, `Harmonic.oddHarmonicEulerSum`, `Harmonic.oddEulerSum`,
  `Harmonic.genHarmonicOddEulerSum`: classical and level-$2$ odd-harmonic linear Euler sums
- `Harmonic.summable_linearEulerSum`, `Harmonic.not_summable_linearEulerSum_of_lt_two`,
  `Harmonic.not_summable_linearEulerSum_zero_two`, `Harmonic.one_lt_linearEulerSum`,
  `Harmonic.linearEulerSum_anti_left`, `Harmonic.linearEulerSum_anti_right`: sharp convergence
  thresholds, positivity, and monotonicity
- `Harmonic.linearEulerSum_eq_multipleZetaStar`,
  `Harmonic.tsum_genHarmonic_sub_one_div_pow_eq_multipleZeta`: bridges to
  `MultipleZeta.multipleZetaStar` and `MultipleZeta.multipleZeta`
- `Harmonic.linearEulerSum_add_symm`, `Harmonic.oddEulerSum_add_symm`,
  `Harmonic.linearEulerSum_dyadic_decomp`: stuffle reflection, diagonal identities, and dyadic
  parity decompositions

## References

* Rusen Li, *Euler sums of generalized alternating hyperharmonic numbers II*, arXiv:2108.00826
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Harmonic

section LinearEulerSumDefs
open Finset

/-- Classical linear Euler sum $S_{n,m} = \sum_{k=0}^\infty \frac{H_{k+1,n}}{(k + 1)^m}$. -/
noncomputable def linearEulerSum (n m : ℕ) : ℝ :=
  ∑' k : ℕ, genHarmonic (k + 1) (n : ℝ) / ((k : ℝ) + 1) ^ m

/-- Unfolding equation for `linearEulerSum`. -/
lemma linearEulerSum_def (n m : ℕ) :
    linearEulerSum n m = ∑' k : ℕ, genHarmonic (k + 1) (n : ℝ) / ((k : ℝ) + 1) ^ m := rfl

/-- Odd-numerator linear Euler sum $T^1_{n,m} = \sum_{k=0}^\infty \frac{h_{k+1,n}}{(k + 1)^m}$. -/
noncomputable def oddHarmonicEulerSum (n m : ℕ) : ℝ :=
  ∑' k : ℕ, oddHarmonic (k + 1) (n : ℝ) / ((k : ℝ) + 1) ^ m

/-- Unfolding equation for `oddHarmonicEulerSum`. -/
lemma oddHarmonicEulerSum_def (n m : ℕ) :
    oddHarmonicEulerSum n m = ∑' k : ℕ, oddHarmonic (k + 1) (n : ℝ) / ((k : ℝ) + 1) ^ m := rfl

/-- Pure odd linear Euler sum $O_{n,m} = \sum_{k=0}^\infty \frac{h_{k+1,n}}{(2k + 1)^m}$. -/
noncomputable def oddEulerSum (n m : ℕ) : ℝ :=
  ∑' k : ℕ, oddHarmonic (k + 1) (n : ℝ) / (2 * (k : ℝ) + 1) ^ m

/-- Unfolding equation for `oddEulerSum`. -/
lemma oddEulerSum_def (n m : ℕ) :
    oddEulerSum n m = ∑' k : ℕ, oddHarmonic (k + 1) (n : ℝ) / (2 * (k : ℝ) + 1) ^ m := rfl

/-- Mixed odd-denominator linear Euler sum
$M_{n,m} = \sum_{k=0}^\infty \frac{H_{k+1,n}}{(2k + 1)^m}$. -/
noncomputable def genHarmonicOddEulerSum (n m : ℕ) : ℝ :=
  ∑' k : ℕ, genHarmonic (k + 1) (n : ℝ) / (2 * (k : ℝ) + 1) ^ m

/-- Unfolding equation for `genHarmonicOddEulerSum`. -/
lemma genHarmonicOddEulerSum_def (n m : ℕ) :
    genHarmonicOddEulerSum n m =
      ∑' k : ℕ, genHarmonic (k + 1) (n : ℝ) / (2 * (k : ℝ) + 1) ^ m := rfl

/-- Convergent specialization $S_{0,m+3} = \mathrm{Re}\,\zeta(m + 2)$ via $H_{k+1,0} = k + 1$. -/
@[simp, grind =]
theorem linearEulerSum_zero_add_three (m : ℕ) :
    linearEulerSum 0 (m + 3) = (riemannZeta (((m + 2 : ℕ) : ℂ))).re := by
  rw [linearEulerSum_def, Nat.cast_zero, ← tsum_one_div_nat_add_one_pow (n := m + 2) (by omega)]
  refine tsum_congr fun k ↦ ?_
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [genHarmonic_zero, Nat.cast_add, Nat.cast_one, pow_succ' ((k : ℝ) + 1) (m + 2),
    div_mul_eq_div_div, div_self hk]

/-- Convergent specialization $T^1_{0,m+3} = \mathrm{Re}\,\zeta(m + 2)$ via $h_{k+1,0} = k + 1$. -/
@[simp, grind =]
theorem oddHarmonicEulerSum_zero_add_three (m : ℕ) :
    oddHarmonicEulerSum 0 (m + 3) = (riemannZeta (((m + 2 : ℕ) : ℂ))).re := by
  rw [oddHarmonicEulerSum_def, Nat.cast_zero,
    ← tsum_one_div_nat_add_one_pow (n := m + 2) (by omega)]
  refine tsum_congr fun k ↦ ?_
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [oddHarmonic_zero_right, Nat.cast_add, Nat.cast_one, pow_succ' ((k : ℝ) + 1) (m + 2),
    div_mul_eq_div_div, div_self hk]

/-- For $n \ge 1$ and $m \ge 2$, the series defining `linearEulerSum` at $(n, m)$ is summable. -/
theorem summable_linearEulerSum {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    Summable (fun k : ℕ ↦ genHarmonic (k + 1) (n : ℝ) / ((k : ℝ) + 1) ^ m) :=
  summable_genHarmonic_div_pow hm (Nat.cast_pos.mpr hn)

/-- For $n \ge 1$ and $m \ge 2$, the `oddHarmonicEulerSum` series at $(n, m)$ is summable. -/
theorem summable_oddHarmonicEulerSum {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    Summable (fun k : ℕ ↦ oddHarmonic (k + 1) (n : ℝ) / ((k : ℝ) + 1) ^ m) :=
  summable_oddHarmonic_div_pow hm (Nat.cast_pos.mpr hn)

/-- For $n \ge 1$ and $m \ge 2$, the series defining `oddEulerSum` at $(n, m)$ is summable. -/
theorem summable_oddEulerSum {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    Summable (fun k : ℕ ↦ oddHarmonic (k + 1) (n : ℝ) / (2 * (k : ℝ) + 1) ^ m) :=
  summable_oddHarmonic_div_odd_pow hm (Nat.cast_pos.mpr hn)

/-- For $n \ge 1$ and $m \ge 2$, the `genHarmonicOddEulerSum` series at $(n, m)$ is summable. -/
theorem summable_genHarmonicOddEulerSum {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    Summable (fun k : ℕ ↦ genHarmonic (k + 1) (n : ℝ) / (2 * (k : ℝ) + 1) ^ m) :=
  summable_genHarmonic_div_odd_pow hm (Nat.cast_pos.mpr hn)

private lemma one_le_genHarmonic_succ (k n : ℕ) : 1 ≤ genHarmonic (k + 1) (n : ℝ) := by
  rw [genHarmonic_eq_sum_range]
  exact le_trans (by simp)
    (single_le_sum (fun j _ ↦ by positivity) (mem_range.mpr (Nat.succ_pos k)))

private lemma one_le_oddHarmonic_succ (k n : ℕ) : 1 ≤ oddHarmonic (k + 1) (n : ℝ) := by
  rw [oddHarmonic_eq_sum_range]
  exact le_trans (by simp)
    (single_le_sum (fun j _ ↦ by positivity) (mem_range.mpr (Nat.succ_pos k)))

private lemma not_summable_div_linear_pow_of_lt_two {g : ℕ → ℝ} (hg : ∀ k : ℕ, 1 ≤ g k)
    {c : ℝ} (hc : 0 < c) (hc2 : c ≤ 2) {m : ℕ} (hm : m < 2) :
    ¬ Summable (fun k : ℕ ↦ g k / (c * (k : ℝ) + 1) ^ m) := by
  intro hs
  have hle : Summable (fun k : ℕ ↦ (1 / 2 ^ m : ℝ) * (1 / ((k + 1 : ℕ) : ℝ) ^ m)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hs
    have hden : (0 : ℝ) < c * (k : ℝ) + 1 := by positivity
    have hbd : c * (k : ℝ) + 1 ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
      push_cast; linarith [mul_le_mul_of_nonneg_right hc2 (Nat.cast_nonneg (α := ℝ) k)]
    calc (1 / 2 ^ m : ℝ) * (1 / ((k + 1 : ℕ) : ℝ) ^ m)
        = 1 / (2 * ((k + 1 : ℕ) : ℝ)) ^ m := by rw [mul_pow, one_div_mul_one_div]
      _ ≤ 1 / (c * (k : ℝ) + 1) ^ m :=
          one_div_le_one_div_of_le (pow_pos hden m) (pow_le_pow_left₀ hden.le hbd m)
      _ ≤ g k / (c * (k : ℝ) + 1) ^ m := div_le_div_of_nonneg_right (hg k) (by positivity)
  have hpos : (1 / 2 ^ m : ℝ) ≠ 0 := by positivity
  have hp : 1 < m := Real.summable_one_div_nat_pow.mp
    ((summable_nat_add_iff 1).mp ((summable_mul_left_iff hpos).mp hle))
  omega

/-- For $n \in \mathbb{N}$ and $m < 2$, $\sum_{k=0}^\infty \frac{H_{k+1,n}}{(k + 1)^m}$ is not
summable. -/
theorem not_summable_linearEulerSum_of_lt_two (n : ℕ) {m : ℕ} (hm : m < 2) :
    ¬ Summable (fun k : ℕ ↦ genHarmonic (k + 1) (n : ℝ) / ((k : ℝ) + 1) ^ m) := by
  simpa only [one_mul] using not_summable_div_linear_pow_of_lt_two
    (fun k ↦ one_le_genHarmonic_succ k n) zero_lt_one (by norm_num) hm

/-- For $n \in \mathbb{N}$ and $m < 2$, $\sum_{k=0}^\infty \frac{h_{k+1,n}}{(k + 1)^m}$ is not
summable. -/
theorem not_summable_oddHarmonicEulerSum_of_lt_two (n : ℕ) {m : ℕ} (hm : m < 2) :
    ¬ Summable (fun k : ℕ ↦ oddHarmonic (k + 1) (n : ℝ) / ((k : ℝ) + 1) ^ m) := by
  simpa only [one_mul] using not_summable_div_linear_pow_of_lt_two
    (fun k ↦ one_le_oddHarmonic_succ k n) zero_lt_one (by norm_num) hm

/-- For $n \in \mathbb{N}$ and $m < 2$, $\sum_{k=0}^\infty \frac{h_{k+1,n}}{(2k + 1)^m}$ is not
summable. -/
theorem not_summable_oddEulerSum_of_lt_two (n : ℕ) {m : ℕ} (hm : m < 2) :
    ¬ Summable (fun k : ℕ ↦ oddHarmonic (k + 1) (n : ℝ) / (2 * (k : ℝ) + 1) ^ m) :=
  not_summable_div_linear_pow_of_lt_two (fun k ↦ one_le_oddHarmonic_succ k n) zero_lt_two le_rfl hm

/-- For $n \in \mathbb{N}$ and $m < 2$, $\sum_{k=0}^\infty \frac{H_{k+1,n}}{(2k + 1)^m}$ is not
summable. -/
theorem not_summable_genHarmonicOddEulerSum_of_lt_two (n : ℕ) {m : ℕ} (hm : m < 2) :
    ¬ Summable (fun k : ℕ ↦ genHarmonic (k + 1) (n : ℝ) / (2 * (k : ℝ) + 1) ^ m) :=
  not_summable_div_linear_pow_of_lt_two (fun k ↦ one_le_genHarmonic_succ k n) zero_lt_two le_rfl hm

/-- At $(n, m) = (0, 2)$, $\sum_{k=0}^\infty \frac{H_{k+1,0}}{(k + 1)^2}$ reduces to the harmonic
series and is not summable. -/
theorem not_summable_linearEulerSum_zero_two :
    ¬ Summable (fun k : ℕ ↦ genHarmonic (k + 1) (0 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
  intro hs
  have heq : (fun k : ℕ ↦ genHarmonic (k + 1) (0 : ℝ) / ((k : ℝ) + 1) ^ 2) =
      fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ))⁻¹ := funext fun k ↦ by
    rw [genHarmonic_zero, Nat.cast_add, Nat.cast_one, sq, div_mul_eq_div_div,
      div_self (by positivity), one_div]
  exact Real.not_summable_natCast_inv
    ((summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) 1).mp (heq ▸ hs))

/-- For all $n, m \in \mathbb{N}$, `linearEulerSum` at $(n, m)$ is nonnegative. -/
theorem linearEulerSum_nonneg (n m : ℕ) : 0 ≤ linearEulerSum n m :=
  tsum_nonneg fun k ↦ div_nonneg (genHarmonic_nonneg (k + 1) (n : ℝ)) (by positivity)

/-- For all $n, m \in \mathbb{N}$, `oddHarmonicEulerSum` at $(n, m)$ is nonnegative. -/
theorem oddHarmonicEulerSum_nonneg (n m : ℕ) : 0 ≤ oddHarmonicEulerSum n m :=
  tsum_nonneg fun k ↦ div_nonneg (oddHarmonic_nonneg (k + 1) (n : ℝ)) (by positivity)

/-- For all $n, m \in \mathbb{N}$, `oddEulerSum` at $(n, m)$ is nonnegative. -/
theorem oddEulerSum_nonneg (n m : ℕ) : 0 ≤ oddEulerSum n m :=
  tsum_nonneg fun k ↦ div_nonneg (oddHarmonic_nonneg (k + 1) (n : ℝ)) (by positivity)

/-- For all $n, m \in \mathbb{N}$, `genHarmonicOddEulerSum` at $(n, m)$ is nonnegative. -/
theorem genHarmonicOddEulerSum_nonneg (n m : ℕ) : 0 ≤ genHarmonicOddEulerSum n m :=
  tsum_nonneg fun k ↦ div_nonneg (genHarmonic_nonneg (k + 1) (n : ℝ)) (by positivity)

/-- For $n \ge 1$ and $m \ge 2$, `linearEulerSum` at $(n, m)$ strictly exceeds $1$. -/
theorem one_lt_linearEulerSum {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    1 < linearEulerSum n m := by
  have hsum := (summable_linearEulerSum hn hm).sum_le_tsum ({0, 1} : Finset ℕ) fun k _ ↦
    div_nonneg (genHarmonic_nonneg (k + 1) (n : ℝ)) (by positivity)
  rw [sum_pair (by decide), ← linearEulerSum_def] at hsum
  have h0 : genHarmonic (0 + 1) (n : ℝ) / (((0 : ℕ) : ℝ) + 1) ^ m = 1 := by simp [genHarmonic_succ]
  have h2pos : (0 : ℝ) < ((1 + 1 : ℕ) : ℝ) ^ (-(n : ℝ)) := by positivity
  have h1 : 0 < genHarmonic (1 + 1) (n : ℝ) / (((1 : ℕ) : ℝ) + 1) ^ m :=
    div_pos (lt_of_lt_of_le h2pos (by
      rw [genHarmonic_succ]; exact le_add_of_nonneg_left (genHarmonic_nonneg 1 (n : ℝ))))
      (by positivity)
  linarith

/-- For $n \ge 1$ and $m \ge 2$, `linearEulerSum` at $(n, m)$ is strictly positive. -/
theorem linearEulerSum_pos {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) : 0 < linearEulerSum n m :=
  lt_trans zero_lt_one (one_lt_linearEulerSum hn hm)

/-- For $n \ge 1$ and $m \ge 2$, `oddHarmonicEulerSum` at $(n, m)$ is strictly positive. -/
theorem oddHarmonicEulerSum_pos {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    0 < oddHarmonicEulerSum n m := by
  have h0 : (0 : ℝ) < oddHarmonic (0 + 1) (n : ℝ) / (((0 : ℕ) : ℝ) + 1) ^ m := by simp
  exact lt_of_lt_of_le h0 ((summable_oddHarmonicEulerSum hn hm).le_tsum 0 fun k _ ↦
    div_nonneg (oddHarmonic_nonneg (k + 1) (n : ℝ)) (by positivity))

/-- For $n \ge 1$ and $m \ge 2$, `oddEulerSum` at $(n, m)$ is strictly positive. -/
theorem oddEulerSum_pos {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) : 0 < oddEulerSum n m := by
  have h0 : (0 : ℝ) < oddHarmonic (0 + 1) (n : ℝ) / (2 * ((0 : ℕ) : ℝ) + 1) ^ m := by simp
  exact lt_of_lt_of_le h0 ((summable_oddEulerSum hn hm).le_tsum 0 fun k _ ↦
    div_nonneg (oddHarmonic_nonneg (k + 1) (n : ℝ)) (by positivity))

/-- For $n \ge 1$ and $m \ge 2$, `genHarmonicOddEulerSum` at $(n, m)$ is strictly positive. -/
theorem genHarmonicOddEulerSum_pos {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    0 < genHarmonicOddEulerSum n m := by
  have h0 : (0 : ℝ) < genHarmonic (0 + 1) (n : ℝ) / (2 * ((0 : ℕ) : ℝ) + 1) ^ m := by simp
  exact lt_of_lt_of_le h0 ((summable_genHarmonicOddEulerSum hn hm).le_tsum 0 fun k _ ↦
    div_nonneg (genHarmonic_nonneg (k + 1) (n : ℝ)) (by positivity))

/-- Antitonicity of `linearEulerSum` in the first exponent: for $1 \le n_1 \le n_2$ and
$m \ge 2$, $S_{n_2,m} \le S_{n_1,m}$. -/
theorem linearEulerSum_anti_left {n₁ n₂ m : ℕ} (hn₁ : 1 ≤ n₁) (hn : n₁ ≤ n₂) (hm : 2 ≤ m) :
    linearEulerSum n₂ m ≤ linearEulerSum n₁ m :=
  (summable_linearEulerSum (le_trans hn₁ hn) hm).tsum_le_tsum
    (fun k ↦ div_le_div_of_nonneg_right
      (genHarmonic_anti_right (k + 1) (Nat.cast_le.mpr hn)) (by positivity))
    (summable_linearEulerSum hn₁ hm)

/-- Antitonicity of `linearEulerSum` in the second exponent: for $n \ge 1$ and
$2 \le m_1 \le m_2$, $S_{n,m_2} \le S_{n,m_1}$. -/
theorem linearEulerSum_anti_right {n m₁ m₂ : ℕ} (hn : 1 ≤ n) (hm₁ : 2 ≤ m₁) (hm : m₁ ≤ m₂) :
    linearEulerSum n m₂ ≤ linearEulerSum n m₁ :=
  (summable_linearEulerSum hn (le_trans hm₁ hm)).tsum_le_tsum
    (fun k ↦ div_le_div_of_nonneg_left (genHarmonic_nonneg (k + 1) (n : ℝ)) (by positivity)
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) hm))
    (summable_linearEulerSum hn hm₁)

end LinearEulerSumDefs

section StuffleDyadicParity
open Finset

/-- For $n + m \ge 2$, $\sum_{k=0}^\infty \frac{1}{(k + 1)^n (2k + 1)^m}$ is summable. -/
theorem summable_one_div_pow_mul_odd_pow {n m : ℕ} (hnm : 2 ≤ n + m) :
    Summable (fun k : ℕ ↦ 1 / (((k : ℝ) + 1) ^ n * (2 * (k : ℝ) + 1) ^ m)) := by
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    (summable_one_div_nat_add_one_pow hnm)
  have hle : ((k : ℝ) + 1) ^ m ≤ (2 * (k : ℝ) + 1) ^ m := by
    gcongr; linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [pow_add]; gcongr

/-- For $n \ge 1$ and $m \ge 2$, $\sum_{k=0}^\infty \frac{H_{k,n}}{(k + 1)^m}$ is summable. -/
theorem summable_genHarmonic_sub_one_div_pow {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    Summable (fun k : ℕ ↦ genHarmonic k (n : ℝ) / ((k : ℝ) + 1) ^ m) :=
  Summable.of_nonneg_of_le
    (fun k ↦ div_nonneg (genHarmonic_nonneg k (n : ℝ)) (by positivity))
    (fun k ↦ div_le_div_of_nonneg_right (genHarmonic_mono_left (Nat.le_succ k) (n : ℝ))
      (by positivity))
    (summable_linearEulerSum hn hm)

/-- For $n \ge 1$ and $m \ge 2$,
$\sum_{k=0}^\infty \frac{H_{k,n}}{(k + 1)^m} = S_{n,m} - \mathrm{Re}\,\zeta(n + m)$. -/
theorem tsum_genHarmonic_sub_one_div_pow {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    (∑' k : ℕ, genHarmonic k (n : ℝ) / ((k : ℝ) + 1) ^ m) =
      linearEulerSum n m - (riemannZeta (((n + m : ℕ) : ℂ))).re := by
  have hadd := (summable_genHarmonic_sub_one_div_pow hn hm).hasSum.add
    (hasSum_one_div_nat_add_one_pow (n := n + m) (by omega))
  have heq : (fun k : ℕ ↦ genHarmonic k (n : ℝ) / ((k : ℝ) + 1) ^ m +
      1 / ((k : ℝ) + 1) ^ (n + m)) =
      fun k : ℕ ↦ genHarmonic (k + 1) (n : ℝ) / ((k : ℝ) + 1) ^ m := funext fun k ↦ by
    rw [genHarmonic_succ, Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity),
      Real.rpow_natCast, pow_add]
    field_simp
  rw [heq] at hadd
  linarith [hadd.tsum_eq, linearEulerSum_def n m]

/-- For $n \ge 1$ and $m \ge 2$, $\sum_{k=0}^\infty \frac{h_{k,n}}{(2k + 1)^m}$ is summable. -/
theorem summable_oddHarmonic_sub_one_div_odd_pow {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    Summable (fun k : ℕ ↦ oddHarmonic k (n : ℝ) / (2 * (k : ℝ) + 1) ^ m) :=
  Summable.of_nonneg_of_le
    (fun k ↦ div_nonneg (oddHarmonic_nonneg k (n : ℝ)) (by positivity))
    (fun k ↦ div_le_div_of_nonneg_right (oddHarmonic_mono_left (Nat.le_succ k) (n : ℝ))
      (by positivity))
    (summable_oddEulerSum hn hm)

/-- For $n \ge 1$ and $m \ge 2$,
$\sum_{k=0}^\infty \frac{h_{k,n}}{(2k + 1)^m} = O_{n,m} - \lambda(n + m)$. -/
theorem tsum_oddHarmonic_sub_one_div_odd_pow {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    (∑' k : ℕ, oddHarmonic k (n : ℝ) / (2 * (k : ℝ) + 1) ^ m) =
      oddEulerSum n m - oddZeta (n + m) := by
  have hadd := (summable_oddHarmonic_sub_one_div_odd_pow hn hm).hasSum.add
    (hasSum_one_div_two_mul_add_one_pow_oddZeta (n := n + m) (by omega))
  have heq : (fun k : ℕ ↦ oddHarmonic k (n : ℝ) / (2 * (k : ℝ) + 1) ^ m +
      1 / (2 * (k : ℝ) + 1) ^ (n + m)) =
      fun k : ℕ ↦ oddHarmonic (k + 1) (n : ℝ) / (2 * (k : ℝ) + 1) ^ m := funext fun k ↦ by
    rw [oddHarmonic_succ, Real.rpow_neg (by positivity), Real.rpow_natCast, pow_add]; field_simp
  rw [heq] at hadd
  linarith [hadd.tsum_eq, oddEulerSum_def n m]

/-- For $n \ge 1$ and $m \ge 2$, $\sum_{k=0}^\infty \frac{H_{k,n}}{(2k + 1)^m}$ is summable. -/
theorem summable_genHarmonic_sub_one_div_odd_pow {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    Summable (fun k : ℕ ↦ genHarmonic k (n : ℝ) / (2 * (k : ℝ) + 1) ^ m) :=
  Summable.of_nonneg_of_le
    (fun k ↦ div_nonneg (genHarmonic_nonneg k (n : ℝ)) (by positivity))
    (fun k ↦ div_le_div_of_nonneg_right (genHarmonic_mono_left (Nat.le_succ k) (n : ℝ))
      (by positivity))
    (summable_genHarmonicOddEulerSum hn hm)

/-- For $n \ge 1$ and $m \ge 2$, $\sum_{k=0}^\infty \frac{H_{k,n}}{(2k + 1)^m} = M_{n,m} -
\sum_{k=0}^\infty \frac{1}{(k + 1)^n (2k + 1)^m}$. -/
theorem tsum_genHarmonic_sub_one_div_odd_pow {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    (∑' k : ℕ, genHarmonic k (n : ℝ) / (2 * (k : ℝ) + 1) ^ m) =
      genHarmonicOddEulerSum n m -
        ∑' k : ℕ, 1 / (((k : ℝ) + 1) ^ n * (2 * (k : ℝ) + 1) ^ m) := by
  have hadd := (summable_genHarmonic_sub_one_div_odd_pow hn hm).hasSum.add
    (summable_one_div_pow_mul_odd_pow (n := n) (m := m) (by omega)).hasSum
  have heq : (fun k : ℕ ↦ genHarmonic k (n : ℝ) / (2 * (k : ℝ) + 1) ^ m +
      1 / (((k : ℝ) + 1) ^ n * (2 * (k : ℝ) + 1) ^ m)) =
      fun k : ℕ ↦ genHarmonic (k + 1) (n : ℝ) / (2 * (k : ℝ) + 1) ^ m := funext fun k ↦ by
    rw [genHarmonic_succ, Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
    field_simp
  rw [heq] at hadd
  linarith [hadd.tsum_eq, genHarmonicOddEulerSum_def n m]

/-- For $n \ge 1$ and $m \ge 2$, $S_{n,m} = \zeta^\ast(m, n)$ (`MultipleZeta.multipleZetaStar`). -/
theorem linearEulerSum_eq_multipleZetaStar {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    linearEulerSum n m = MultipleZeta.multipleZetaStar [m, n] := by
  have hsum : Summable (fun z : Σ k : ℕ, MultipleZeta.BoundedAntitone 1 k ↦
      (1 / (((((MultipleZeta.antitoneSuccEquiv 1).symm z).val 0 : ℕ) + 1 : ℝ) ^ m)) *
        (1 / (((((MultipleZeta.antitoneSuccEquiv 1).symm z).val 1 : ℕ) + 1 : ℝ) ^ n))) := by
    refine ((MultipleZeta.antitoneSuccEquiv 1).symm.summable_iff.mpr
      (MultipleZeta.summable_multipleZetaStar_pair hm hn)).congr fun z ↦ ?_
    rw [Function.comp_apply, Fin.prod_univ_two]; dsimp
  rw [linearEulerSum_def, MultipleZeta.multipleZetaStar_def]
  dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
  have heq : (fun p : {f : Fin 2 → ℕ // Antitone f} ↦
      ∏ i : Fin 2, 1 / ((p.val i + 1 : ℝ) ^ ([m, n] : List ℕ)[i])) =
      fun p : {f : Fin 2 → ℕ // Antitone f} ↦
        (1 / ((p.val 0 + 1 : ℝ) ^ m)) * (1 / ((p.val 1 + 1 : ℝ) ^ n)) := by
    ext p; rw [Fin.prod_univ_two]; simp
  rw [heq, ← (MultipleZeta.antitoneSuccEquiv 1).symm.tsum_eq,
    hsum.tsum_sigma' (fun k ↦ (hasSum_fintype _).summable)]
  refine tsum_congr fun k ↦ ?_
  rw [tsum_fintype, ← (MultipleZeta.boundedAntitoneSuccEquiv 0 k).symm.sum_comp,
    Fintype.sum_sigma, genHarmonic_eq_sum_range (k + 1) (n : ℝ), ← Fin.sum_univ_eq_sum_range,
    sum_div]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← (MultipleZeta.boundedAntitoneZeroEquiv j.val).symm.sum_comp]
  simp only [univ_unique, PUnit.default_eq_unit, sum_singleton,
    MultipleZeta.antitoneSuccEquiv_symm_apply_zero]
  have h1 : (((MultipleZeta.antitoneSuccEquiv 1).symm
      ⟨k, (MultipleZeta.boundedAntitoneSuccEquiv 0 k).symm
        ⟨j, (MultipleZeta.boundedAntitoneZeroEquiv j.val).symm ()⟩⟩).val 1) = j.val := by
    simpa using MultipleZeta.antitoneSuccEquiv_symm_apply_succ 1
      ⟨k, (MultipleZeta.boundedAntitoneSuccEquiv 0 k).symm
        ⟨j, (MultipleZeta.boundedAntitoneZeroEquiv j.val).symm ()⟩⟩ 0
  rw [h1, Real.rpow_neg (by positivity), Real.rpow_natCast, div_eq_mul_inv, one_div, one_div,
    mul_comm]

/-- For $n \ge 1$ and $m \ge 2$, $\sum_{k=0}^\infty \frac{H_{k,n}}{(k + 1)^m} = \zeta(m, n)$
(`MultipleZeta.multipleZeta`). -/
theorem tsum_genHarmonic_sub_one_div_pow_eq_multipleZeta {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    (∑' k : ℕ, genHarmonic k (n : ℝ) / ((k : ℝ) + 1) ^ m) =
      MultipleZeta.multipleZeta [m, n] := by
  rw [tsum_genHarmonic_sub_one_div_pow hn hm, linearEulerSum_eq_multipleZetaStar hn hm,
    MultipleZeta.multipleZetaStar_pair hm hn]
  have hre : MultipleZeta.multipleZeta [m + n] = (riemannZeta (((n + m : ℕ) : ℂ))).re := by
    simpa [Nat.add_comm] using congrArg Complex.re
      (MultipleZeta.multipleZeta_singleton_eq_riemannZeta (s := m + n) (by omega))
  linarith

/-- Stuffle reflection for `linearEulerSum` ($n, m \ge 2$):
$S_{n,m} + S_{m,n} = \mathrm{Re}\,\zeta(n)\,\mathrm{Re}\,\zeta(m) + \mathrm{Re}\,\zeta(n + m)$. -/
theorem linearEulerSum_add_symm {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    linearEulerSum n m + linearEulerSum m n =
      (riemannZeta (n : ℂ)).re * (riemannZeta (m : ℂ)).re +
        (riemannZeta (((n + m : ℕ) : ℂ))).re :=
  tsum_genHarmonic_stuffle hn hm

/-- Diagonal identity for `linearEulerSum` ($n \ge 2$):
$S_{n,n} = \frac{(\mathrm{Re}\,\zeta(n))^2 + \mathrm{Re}\,\zeta(2n)}{2}$. -/
theorem linearEulerSum_diag {n : ℕ} (hn : 2 ≤ n) :
    linearEulerSum n n =
      ((riemannZeta (n : ℂ)).re ^ 2 + (riemannZeta (((2 * n : ℕ) : ℂ))).re) / 2 := by
  have h := linearEulerSum_add_symm hn hn
  have h2 : n + n = 2 * n := by omega
  rw [h2, ← sq] at h; linarith

/-- Stuffle reflection for `oddEulerSum` ($n, m \ge 2$):
$O_{n,m} + O_{m,n} = \lambda(n)\lambda(m) + \lambda(n + m)$. -/
theorem oddEulerSum_add_symm {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    oddEulerSum n m + oddEulerSum m n = oddZeta n * oddZeta m + oddZeta (n + m) :=
  tsum_oddHarmonic_stuffle hn hm

/-- Diagonal identity for `oddEulerSum` ($n \ge 2$):
$O_{n,n} = \frac{\lambda(n)^2 + \lambda(2n)}{2}$. -/
theorem oddEulerSum_diag {n : ℕ} (hn : 2 ≤ n) :
    oddEulerSum n n = (oddZeta n ^ 2 + oddZeta (2 * n)) / 2 := by
  have h := oddEulerSum_add_symm hn hn
  have h2 : n + n = 2 * n := by omega
  rw [h2, ← sq] at h; linarith

/-- Mixed stuffle identity ($n, m \ge 2$):
$T^1_{n,m} + M_{m,n} = \lambda(n)\,\mathrm{Re}\,\zeta(m) +
\sum_{k=0}^\infty \frac{1}{(k + 1)^m (2k + 1)^n}$. -/
theorem oddHarmonicEulerSum_add_genHarmonicOddEulerSum {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    oddHarmonicEulerSum n m + genHarmonicOddEulerSum m n =
      oddZeta n * (riemannZeta (m : ℂ)).re +
        ∑' k : ℕ, 1 / (((k : ℝ) + 1) ^ m * (2 * (k : ℝ) + 1) ^ n) := by
  simpa [oddHarmonicEulerSum_def, genHarmonicOddEulerSum_def, oddZeta_def] using
    tsum_oddHarmonic_add_tsum_genHarmonic_odd_pow hm hn

/-- Strict-tail mixed stuffle identity ($n, m \ge 2$):
$T^1_{n,m} + \sum_{k=0}^\infty \frac{H_{k,m}}{(2k + 1)^n} = \lambda(n)\,\mathrm{Re}\,\zeta(m)$. -/
theorem oddHarmonicEulerSum_add_tsum_genHarmonic_sub_one_div_odd_pow {n m : ℕ}
    (hn : 2 ≤ n) (hm : 2 ≤ m) :
    oddHarmonicEulerSum n m + (∑' k : ℕ, genHarmonic k (m : ℝ) / (2 * (k : ℝ) + 1) ^ n) =
      oddZeta n * (riemannZeta (m : ℂ)).re := by
  rw [tsum_genHarmonic_sub_one_div_odd_pow (by omega) hn]
  linarith [oddHarmonicEulerSum_add_genHarmonicOddEulerSum hn hm]

/-- Strict-tail dyadic parity decomposition ($n \ge 1, m \ge 2$):
$(1 - 2^{-(n+m)}) S_{n,m} = O_{n,m} + 2^{-n} \sum_{k=0}^\infty \frac{H_{k,n}}{(2k + 1)^m} +
2^{-m} T^1_{n,m}$. -/
theorem linearEulerSum_dyadic_sub_one {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    (1 - 1 / (2 : ℝ) ^ (n + m)) * linearEulerSum n m =
      oddEulerSum n m +
        1 / (2 : ℝ) ^ n * (∑' k : ℕ, genHarmonic k (n : ℝ) / (2 * (k : ℝ) + 1) ^ m) +
        1 / (2 : ℝ) ^ m * oddHarmonicEulerSum n m := by
  let f : ℕ → ℝ := fun r ↦ genHarmonic (r + 1) (n : ℝ) / ((r : ℝ) + 1) ^ m
  have hf : Summable f := summable_linearEulerSum hn hm
  have he : Summable (fun k : ℕ ↦ f (2 * k)) :=
    hf.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have ho : Summable (fun k : ℕ ↦ f (2 * k + 1)) :=
    hf.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  have hsplit : linearEulerSum n m = (∑' k : ℕ, f (2 * k)) + ∑' k : ℕ, f (2 * k + 1) :=
    (tsum_even_add_odd he ho).symm
  have hpow2 : (2 : ℝ) ^ (-(n : ℝ)) = 1 / (2 : ℝ) ^ n := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div]
  have he_congr : (fun k : ℕ ↦ f (2 * k)) = fun k : ℕ ↦
      oddHarmonic (k + 1) (n : ℝ) / (2 * (k : ℝ) + 1) ^ m +
        1 / (2 : ℝ) ^ n * (genHarmonic k (n : ℝ) / (2 * (k : ℝ) + 1) ^ m) := funext fun k ↦ by
    dsimp [f]
    have hcast : ((2 * k : ℕ) : ℝ) + 1 = 2 * (k : ℝ) + 1 := by push_cast; ring
    rw [genHarmonic_two_mul_add_one, hpow2, hcast, add_div, mul_div_assoc]
  have ho_congr : (fun k : ℕ ↦ f (2 * k + 1)) = fun k : ℕ ↦
      1 / (2 : ℝ) ^ m * (oddHarmonic (k + 1) (n : ℝ) / ((k : ℝ) + 1) ^ m) +
        1 / (2 : ℝ) ^ (n + m) * (genHarmonic (k + 1) (n : ℝ) / ((k : ℝ) + 1) ^ m) :=
    funext fun k ↦ by
      dsimp [f]
      have h2k : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      have hcast : ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * ((k : ℝ) + 1) := by push_cast; ring
      rw [h2k, genHarmonic_two_mul, hpow2, hcast, mul_pow, add_div, pow_add]; ring
  rw [he_congr, ((summable_oddEulerSum hn hm).hasSum.add
      ((summable_genHarmonic_sub_one_div_odd_pow hn hm).hasSum.mul_left _)).tsum_eq,
    ho_congr, (((summable_oddHarmonicEulerSum hn hm).hasSum.mul_left _).add
      ((summable_linearEulerSum hn hm).hasSum.mul_left _)).tsum_eq] at hsplit
  rw [linearEulerSum_def] at hsplit
  rw [linearEulerSum_def, oddEulerSum_def, oddHarmonicEulerSum_def]
  linarith

/-- Dyadic parity decomposition ($n \ge 1, m \ge 2$):
$(1 - 2^{-(n+m)}) S_{n,m} = O_{n,m} + 2^{-n} M_{n,m} + 2^{-m} T^1_{n,m} -
2^{-n} \sum_{k=0}^\infty \frac{1}{(k + 1)^n (2k + 1)^m}$. -/
theorem linearEulerSum_dyadic_decomp {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    (1 - 1 / (2 : ℝ) ^ (n + m)) * linearEulerSum n m =
      oddEulerSum n m + 1 / (2 : ℝ) ^ n * genHarmonicOddEulerSum n m +
        1 / (2 : ℝ) ^ m * oddHarmonicEulerSum n m -
        1 / (2 : ℝ) ^ n * ∑' k : ℕ, 1 / (((k : ℝ) + 1) ^ n * (2 * (k : ℝ) + 1) ^ m) := by
  rw [linearEulerSum_dyadic_sub_one hn hm, tsum_genHarmonic_sub_one_div_odd_pow hn hm]; ring

end StuffleDyadicParity

end Harmonic
