module

public import PaperLib.NumberTheory.Harmonic.LinearEulerSum

import PaperLib.NumberTheory.Harmonic.EulerSum
import PaperLib.NumberTheory.Harmonic.LogarithmicBound
import PaperLib.NumberTheory.Harmonic.OddEulerSum

/-!
# Skew-Harmonic Numbers, Euler Integrals, and Alternating Euler Sums

This module develops skew-harmonic numbers $\widetilde{H}_n = \sum_{k=1}^n (-1)^{k-1}/k$, Euler
integral representations for harmonic and skew-harmonic numbers, quantitative Riemann zeta tail
bounds, level-two odd-numerator linear Euler sums of weight $5$, and alternating linear Euler sums
$A_{p,q} = \sum_{k=0}^\infty (-1)^k H_{k+1,p} / (k + 1)^q$, following:
* skew-harmonic numbers (`Harmonic.skewHarmonic`), parity decompositions into classical harmonic
  differences $\widetilde{H}_{2n} = H_{2n} - H_n$ and $\widetilde{H}_{2n+1} = H_{2n+1} - H_n$,
  uniform bounds $0 \le \widetilde{H}_n \le 1$, positivity for $n \ge 1$, and convergence to
  $\log 2$;
* Euler finite integral representations (`Harmonic.harmonic_eq_integral`,
  `Harmonic.skewHarmonic_eq_integral`) and quantitative zeta tail estimates
  (`Harmonic.riemannZeta_two_re_le_genHarmonic_add_inv`, `Harmonic.genHarmonic_lt_riemannZeta_re`);
* weight-$5$ level-two odd-numerator Euler sums $T^1_{3,2}$ and $T^1_{2,3}$ via
  `Harmonic.hurwitzDoubleSum_eq_head_add_sum` and `Harmonic.tsum_inv_pow_mul_tsum_inv_pow_eq`;
* alternating linear Euler sums (`Harmonic.altEulerSum`), absolute summability for $p \ge 1$ and
  $q \ge 2$, the dyadic reduction formula expressing $A_{p,q}$ in terms of $S_{p,q}$ and
  $T^1_{p,q}$, and closed-form evaluations at weights $3$ and $5$.

## Main declarations

- `Harmonic.skewHarmonic`, `Harmonic.skewHarmonic_two_mul`, `Harmonic.skewHarmonic_two_mul_add_one`,
  `Harmonic.skewHarmonic_nonneg`, `Harmonic.skewHarmonic_le_one`, `Harmonic.skewHarmonic_pos`,
  `Harmonic.tendsto_skewHarmonic_atTop`: skew-harmonic numbers, parity identities, bounds, and
  Mercator limit $\log 2$
- `Harmonic.harmonic_eq_integral`, `Harmonic.skewHarmonic_eq_integral`,
  `Harmonic.riemannZeta_two_re_le_genHarmonic_add_inv`, `Harmonic.genHarmonic_lt_riemannZeta_re`:
  Euler integral representations and Riemann zeta tail inequalities
- `Harmonic.oddHarmonicEulerSum_three_two`, `Harmonic.oddHarmonicEulerSum_two_three`: weight-$5$
  level-two odd-numerator linear Euler sum evaluations
- `Harmonic.altEulerSum`, `Harmonic.summable_altEulerSum`, `Harmonic.altEulerSum_eq_dyadic`,
  `Harmonic.altEulerSum_one_two`, `Harmonic.altEulerSum_one_four`,
  `Harmonic.altEulerSum_two_three`, `Harmonic.altEulerSum_three_two`,
  `Harmonic.tsum_neg_one_pow_succ_mul_genHarmonic_div_pow`: alternating Euler sums, dyadic
  reduction, and closed-form weight-$3$ and weight-$5$ evaluations

## References

* Vincent Nguyen, *On Some Series Involving Harmonic and Skew-Harmonic Numbers*,
  arXiv:2304.11614 (2023) (source licensed under CC BY 4.0).
-/

namespace Harmonic

/-! ### Skew-Harmonic Numbers, Parity Identities, Bounds, and Limit -/

section SkewHarmonicNumbers

open Filter Finset
open scoped Topology

/-- For $n \in \mathbb{N}$, the $n$-th skew-harmonic number $\widetilde{H}_n$ is the finite
alternating reciprocal sum $\sum_{k=1}^n \frac{(-1)^{k - 1}}{k}$. -/
@[expose] public noncomputable def skewHarmonic (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 n, (-1 : ℝ) ^ (k - 1) / (k : ℝ)

/-- Unfolding equation for `Harmonic.skewHarmonic`. -/
public lemma skewHarmonic_def (n : ℕ) :
    skewHarmonic n = ∑ k ∈ Icc 1 n, (-1 : ℝ) ^ (k - 1) / (k : ℝ) := rfl

/-- At $n = 0$, the skew-harmonic number $\widetilde{H}_0$ vanishes. -/
@[simp, grind =]
public lemma skewHarmonic_zero : skewHarmonic 0 = 0 := by simp [skewHarmonic_def]

/-- At $n = 1$, the skew-harmonic number $\widetilde{H}_1$ equals $1$. -/
@[simp, grind =]
public lemma skewHarmonic_one : skewHarmonic 1 = 1 := by simp [skewHarmonic_def]

/-- Step recursion $\widetilde{H}_{n+1} = \widetilde{H}_n + \frac{(-1)^n}{n + 1}$ for
$n \in \mathbb{N}$. -/
public lemma skewHarmonic_succ (n : ℕ) :
    skewHarmonic (n + 1) = skewHarmonic n + (-1 : ℝ) ^ n / ((n : ℝ) + 1) := by
  rw [skewHarmonic_def, sum_Icc_succ_top (Nat.succ_pos n), ← skewHarmonic_def]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]

/-- Reindexed `Finset.range` representation
$\widetilde{H}_n = \sum_{k=0}^{n-1} \frac{(-1)^k}{k + 1}$. -/
public lemma skewHarmonic_eq_sum_range (n : ℕ) :
    skewHarmonic n = ∑ k ∈ range n, (-1 : ℝ) ^ k / ((k : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [skewHarmonic_succ, sum_range_succ, ih]

/-- Even-index parity relation $\widetilde{H}_{2n} = H_{2n} - H_n$ for every $n \in \mathbb{N}$. -/
public theorem skewHarmonic_two_mul (n : ℕ) :
    skewHarmonic (2 * n) = (harmonic (2 * n) : ℝ) - (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    have hstep : skewHarmonic (2 * (n + 1)) =
        skewHarmonic (2 * n) + 1 / (2 * (n : ℝ) + 1) - 1 / (2 * (n : ℝ) + 2) := by
      rw [h2, skewHarmonic_succ, skewHarmonic_succ]
      have hpow1 : (-1 : ℝ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
      have hpow2 : (-1 : ℝ) ^ (2 * n + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [hpow1, hpow2]
      push_cast
      ring
    rw [hstep, ih, h2, harmonic_succ, harmonic_succ, harmonic_succ]
    push_cast
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring

/-- Odd-index parity relation $\widetilde{H}_{2n+1} = H_{2n+1} - H_n$ for every
$n \in \mathbb{N}$. -/
public theorem skewHarmonic_two_mul_add_one (n : ℕ) :
    skewHarmonic (2 * n + 1) = (harmonic (2 * n + 1) : ℝ) - (harmonic n : ℝ) := by
  have hpow : (-1 : ℝ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
  rw [skewHarmonic_succ, skewHarmonic_two_mul, hpow, harmonic_succ]
  push_cast
  ring

private lemma skewHarmonic_two_mul_nonneg (m : ℕ) : 0 ≤ skewHarmonic (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    have hpow1 : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    have hpow2 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [h2, skewHarmonic_succ, skewHarmonic_succ, hpow1, hpow2]
    have h1 : (0 : ℝ) < ((2 * m : ℕ) : ℝ) + 1 := by positivity
    have hdiff : 0 ≤ 1 / (((2 * m : ℕ) : ℝ) + 1) + (-1 : ℝ) / (((2 * m + 1 : ℕ) : ℝ) + 1) := by
      rw [neg_div, ← sub_eq_add_neg, sub_nonneg]
      exact one_div_le_one_div_of_le h1 (by push_cast; linarith)
    linarith

private lemma skewHarmonic_two_mul_add_one_le_one (m : ℕ) : skewHarmonic (2 * m + 1) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
    have h2 : 2 * m + 2 = (2 * m + 1) + 1 := by omega
    have hpow1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have hpow2 : (-1 : ℝ) ^ (2 * m + 2) = 1 := by
      rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]; norm_num
    rw [hstep, skewHarmonic_succ, h2, skewHarmonic_succ, hpow1, hpow2]
    have hpos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) + 1 := by positivity
    have hle : (((2 * m + 1 : ℕ) : ℝ) + 1) ≤ (((2 * m + 1 + 1 : ℕ) : ℝ) + 1) := by
      push_cast; linarith
    have hdiff : (-1 : ℝ) / (((2 * m + 1 : ℕ) : ℝ) + 1) + 1 / (((2 * m + 1 + 1 : ℕ) : ℝ) + 1) ≤
        0 := by
      rw [neg_div, add_comm, ← sub_eq_add_neg, sub_nonpos]
      exact one_div_le_one_div_of_le hpos hle
    linarith

/-- For every $n \in \mathbb{N}$, the skew-harmonic number $\widetilde{H}_n$ is nonnegative. -/
public theorem skewHarmonic_nonneg (n : ℕ) : 0 ≤ skewHarmonic n := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact skewHarmonic_two_mul_nonneg m
  · have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    rw [skewHarmonic_succ, hpow]
    have hpos : 0 ≤ 1 / (((2 * m : ℕ) : ℝ) + 1) := by positivity
    linarith [skewHarmonic_two_mul_nonneg m]

/-- For every $n \in \mathbb{N}$, the skew-harmonic number $\widetilde{H}_n$ is bounded above
by $1$. -/
public theorem skewHarmonic_le_one (n : ℕ) : skewHarmonic n ≤ 1 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rcases m with _ | m
    · simp
    · have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [h2, skewHarmonic_succ, hpow, neg_div]
      have hpos : 0 ≤ 1 / (((2 * m + 1 : ℕ) : ℝ) + 1) := by positivity
      linarith [skewHarmonic_two_mul_add_one_le_one m]
  · exact skewHarmonic_two_mul_add_one_le_one m

/-- For every natural number $n \ge 1$, the skew-harmonic number $\widetilde{H}_n$ is strictly
positive. -/
public theorem skewHarmonic_pos {n : ℕ} (hn : 1 ≤ n) : 0 < skewHarmonic n := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    have hpow1 : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    have hpow2 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [h2, skewHarmonic_succ, skewHarmonic_succ, hpow1, hpow2]
    have h1 : (0 : ℝ) < (((2 * k : ℕ) : ℝ) + 1) := by positivity
    have h2' : (((2 * k : ℕ) : ℝ) + 1) < (((2 * k + 1 : ℕ) : ℝ) + 1) := by
      push_cast; linarith
    have hdiff : 0 < 1 / (((2 * k : ℕ) : ℝ) + 1) + (-1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1) := by
      rw [neg_div, ← sub_eq_add_neg, sub_pos]
      exact one_div_lt_one_div_of_lt h1 h2'
    linarith [skewHarmonic_two_mul_nonneg k]
  · have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    rw [skewHarmonic_succ, hpow]
    have hpos : 0 < 1 / (((2 * m : ℕ) : ℝ) + 1) := by positivity
    linarith [skewHarmonic_two_mul_nonneg m]

/-- The skew-harmonic sequence $\widetilde{H}_n = \sum_{k=1}^n (-1)^{k-1}/k$ converges to
$\log 2$ as $n \to \infty$. -/
public theorem tendsto_skewHarmonic_atTop :
    Tendsto skewHarmonic atTop (𝓝 (Real.log 2)) := by
  have heven : Tendsto (fun n : ℕ ↦ skewHarmonic (2 * n)) atTop (𝓝 (Real.log 2)) := by
    refine tendsto_genHarmonic_two_mul_sub_genHarmonic.congr fun n ↦ ?_
    rw [genHarmonic_one, genHarmonic_one, skewHarmonic_two_mul]
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * (n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds)
  have hodd : Tendsto (fun n : ℕ ↦ skewHarmonic (2 * n + 1)) atTop (𝓝 (Real.log 2)) := by
    have hadd := heven.add hinv
    rw [add_zero] at hadd
    refine hadd.congr fun n ↦ ?_
    have hpow : (-1 : ℝ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
    rw [skewHarmonic_succ, hpow]
    push_cast
    rfl
  rw [tendsto_atTop_nhds]
  intro U hU hmem
  rw [tendsto_atTop_nhds] at heven hodd
  obtain ⟨N₁, hN₁⟩ := heven U hU hmem
  obtain ⟨N₂, hN₂⟩ := hodd U hU hmem
  refine ⟨2 * max N₁ N₂, fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact hN₁ m (by omega)
  · exact hN₂ m (by omega)

end SkewHarmonicNumbers

/-! ### Euler Integral Representations and Zeta Tail Bounds -/

section EulerIntegralsAndZetaBounds

open Finset intervalIntegral Set

/-- Euler integral representation for classical harmonic numbers: for every $n \in \mathbb{N}$,
$H_n = \int_0^1 \frac{1 - x^n}{1 - x}\,dx$. -/
public theorem harmonic_eq_integral (n : ℕ) :
    (harmonic n : ℝ) = ∫ x in (0 : ℝ)..1, (1 - x ^ n) / (1 - x) := by
  have heq : EqOn (fun x : ℝ ↦ (1 - x ^ n) / (1 - x))
      (fun x : ℝ ↦ ∑ k ∈ range n, x ^ k) (Ioo 0 1) := fun x hx ↦ by
    dsimp only
    have hne : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
    rw [← geom_sum_mul_neg x n, mul_div_cancel_right₀ _ hne]
  rw [integral_congr_Ioo_of_le zero_le_one heq,
    integral_finsetSum fun k _ ↦ (continuous_pow k).intervalIntegrable 0 1]
  have hsum : (∑ k ∈ range n, ∫ x in (0 : ℝ)..1, x ^ k) =
      ∑ k ∈ range n, 1 / ((k : ℝ) + 1) := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
  rw [hsum, harmonic]
  push_cast
  simp only [one_div]

/-- Euler integral representation for skew-harmonic numbers: for every $n \in \mathbb{N}$,
$\widetilde{H}_n = \int_0^1 \frac{1 - (-x)^n}{1 + x}\,dx$. -/
public theorem skewHarmonic_eq_integral (n : ℕ) :
    skewHarmonic n = ∫ x in (0 : ℝ)..1, (1 - (-x) ^ n) / (1 + x) := by
  have heq : EqOn (fun x : ℝ ↦ (1 - (-x) ^ n) / (1 + x))
      (fun x : ℝ ↦ ∑ k ∈ range n, (-1 : ℝ) ^ k * x ^ k) (Ioo 0 1) := fun x hx ↦ by
    dsimp only
    have hne : 1 + x ≠ 0 := by linarith [hx.1]
    have hgeom := geom_sum_mul_neg (-x) n
    rw [sub_neg_eq_add] at hgeom
    rw [← hgeom, mul_div_cancel_right₀ _ hne]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [neg_eq_neg_one_mul, mul_pow]
  rw [integral_congr_Ioo_of_le zero_le_one heq,
    integral_finsetSum fun k _ ↦ ((continuous_pow k).const_mul _).intervalIntegrable 0 1,
    skewHarmonic_eq_sum_range]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero,
    mul_one_div]

/-- Quantitative tail upper bound for $\mathrm{Re}\,\zeta(2)$: for every integer $n \ge 1$,
$\mathrm{Re}\,\zeta(2) \le H_{n,2} + \frac{1}{n}$. -/
public theorem riemannZeta_two_re_le_genHarmonic_add_inv {n : ℕ} (hn : 1 ≤ n) :
    (riemannZeta 2).re ≤ genHarmonic n 2 + 1 / (n : ℝ) := by
  have htail : (riemannZeta 2).re - genHarmonic n 2 =
      ∑' k : ℕ, 1 / ((k : ℝ) + (n : ℝ) + 1) ^ 2 := by
    simpa using (tsum_one_div_nat_add_pow (n := 2) le_rfl n).symm
  have hle : (∑' k : ℕ, 1 / ((k : ℝ) + (n : ℝ) + 1) ^ 2) ≤ 1 / (n : ℝ) := by
    have htele := Real.tsum_one_div_nat_add_mul_sub_one (M := n + 1) (by omega)
    have hsub : ∀ k : ℕ, k + (n + 1) - 1 = k + n := fun k ↦ by omega
    simp only [Nat.add_sub_cancel, hsub] at htele
    rw [← htele]
    refine ((hasSum_one_div_nat_add_pow (n := 2) le_rfl n).summable).tsum_le_tsum (fun k ↦ ?_)
      ((Real.summable_one_div_nat_add_mul_sub_one (M := n + 1) (by omega)).congr fun k ↦ by
        rw [hsub])
    have hpos1 : (0 : ℝ) < ((k + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + n)
    have hpos2 : (0 : ℝ) < ((k + (n + 1) : ℕ) : ℝ) := by positivity
    have hprod : ((k + (n + 1) : ℕ) : ℝ) * ((k + n : ℕ) : ℝ) ≤
        ((k : ℝ) + (n : ℝ) + 1) ^ 2 := by
      have h1 : ((k + (n + 1) : ℕ) : ℝ) = (k : ℝ) + (n : ℝ) + 1 := by push_cast; ring
      have h2 : ((k + n : ℕ) : ℝ) ≤ (k : ℝ) + (n : ℝ) + 1 := by push_cast; linarith
      rw [h1, sq]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    exact one_div_le_one_div_of_le (mul_pos hpos2 hpos1) hprod
  linarith

/-- Strict partial-sum bound for $\mathrm{Re}\,\zeta(p)$: for every integer $p \ge 2$ and every
$n \in \mathbb{N}$, $H_{n,p} < \mathrm{Re}\,\zeta(p)$. -/
public theorem genHarmonic_lt_riemannZeta_re {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    genHarmonic n (p : ℝ) < (riemannZeta (p : ℂ)).re := by
  have htail := tsum_one_div_nat_add_pow hp n
  have hpos0 : (0 : ℝ) < 1 / (((0 : ℕ) : ℝ) + (n : ℝ) + 1) ^ p := by positivity
  have hpos_tsum : 0 < ∑' k : ℕ, 1 / ((k : ℝ) + (n : ℝ) + 1) ^ p :=
    lt_of_lt_of_le hpos0 ((hasSum_one_div_nat_add_pow hp n).summable.le_tsum 0
      fun _ _ ↦ by positivity)
  linarith

end EulerIntegralsAndZetaBounds

/-! ### Weight-Five Level-Two Odd-Numerator Euler Sums -/

section LevelTwoOddNumeratorWeightFive

open Finset

private lemma nat_add_one_le_two_mul_add_one' (j : ℕ) : (j : ℝ) + 1 ≤ 2 * (j : ℝ) + 1 := by
  linarith [Nat.cast_nonneg (α := ℝ) j]

/-- Weight-$5$ odd-numerator linear Euler sum evaluation
$T^1_{3,2} = \frac{93}{8}\,\mathrm{Re}\,\zeta(5) -
\frac{21}{4}\,\mathrm{Re}\,\zeta(2)\,\mathrm{Re}\,\zeta(3)$. -/
public theorem oddHarmonicEulerSum_three_two :
    oddHarmonicEulerSum 3 2 =
      93 / 8 * (riemannZeta 5).re - 21 / 4 * (riemannZeta 2).re * (riemannZeta 3).re := by
  have hhead_sum : Summable (fun r : ℕ ↦ (1 / 2 * genHarmonic r 1 + Real.log 2) /
      (2 * (r : ℝ) + 1) ^ (2 + 3 - 1)) := by
    have h1 := (summable_genHarmonic_sub_one_div_odd_pow (n := 1) (m := 4)
      le_rfl (by omega)).mul_left (1 / 2)
    have h2 := (summable_one_div_two_mul_add_one_pow (n := 4) (by omega)).mul_right (Real.log 2)
    refine (h1.add h2).congr fun r ↦ ?_
    rw [Nat.cast_one]
    have hexp : 2 + 3 - 1 = 4 := by omega
    rw [hexp]
    ring
  have hhead_val : (∑' r : ℕ, (1 / 2 * genHarmonic r 1 + Real.log 2) /
      (2 * (r : ℝ) + 1) ^ (2 + 3 - 1)) =
      31 / 16 * (riemannZeta 5).re - 21 / 32 * (riemannZeta 2).re * (riemannZeta 3).re := by
    have hs1 := summable_genHarmonic_sub_one_div_odd_pow (n := 1) (m := 4) le_rfl (by omega)
    have hs2 := summable_one_div_two_mul_add_one_pow (n := 4) (by omega)
    have heq : (fun r : ℕ ↦ (1 / 2 * genHarmonic r 1 + Real.log 2) /
        (2 * (r : ℝ) + 1) ^ (2 + 3 - 1)) =
        fun r : ℕ ↦ 1 / 2 * (genHarmonic r ((1 : ℕ) : ℝ) / (2 * (r : ℝ) + 1) ^ 4) +
          Real.log 2 * (1 / (2 * (r : ℝ) + 1) ^ 4) := funext fun r ↦ by
      rw [Nat.cast_one]
      have hexp : 2 + 3 - 1 = 4 := by omega
      rw [hexp]
      ring
    rw [heq, (hs1.mul_left (1 / 2)).tsum_add (hs2.mul_left (Real.log 2))]
    simp_rw [tsum_mul_left]
    rw [Nat.cast_one, tsum_genHarmonic_one_div_odd_pow_four,
      tsum_one_div_two_mul_add_one_pow (n := 4) (by omega)]
    norm_num
    ring
  have hP := hurwitzDoubleSum_eq_head_add_sum
    (x := fun j : ℕ ↦ 2 * (j : ℝ) + 1) (y := fun r : ℕ ↦ 2 * (r : ℝ) + 1)
    (g := fun r : ℕ ↦ 1 / 2 * genHarmonic r 1 + Real.log 2)
    nat_add_one_le_two_mul_add_one' nat_add_one_le_two_mul_add_one' (a := 2) (b := 3)
    (by omega) (by omega) hasSum_one_div_two_mul_add_one_sub_two_mul_add_two hhead_sum
  have hIcc_c : Icc (2 : ℕ) 2 = {2} := by decide
  have hIcc_d : Icc (2 : ℕ) 3 = {2, 3} := by decide
  rw [hhead_val, hIcc_c, sum_singleton, hIcc_d, sum_insert (by decide), sum_singleton] at hP
  norm_num [Nat.choose] at hP
  simp_rw [← one_div] at hP
  rw [tsum_one_div_two_mul_add_one_pow (n := 2) (by omega),
    tsum_one_div_two_mul_add_one_pow (n := 3) (by omega),
    hurwitzDoubleSum_two_mul_add_one (a := 3) (b := 2) (by omega) (by omega)] at hP
  norm_num at hP
  linarith

/-- Weight-$5$ odd-numerator linear Euler sum evaluation
$T^1_{2,3} = -\frac{31}{2}\,\mathrm{Re}\,\zeta(5) +
\frac{35}{4}\,\mathrm{Re}\,\zeta(2)\,\mathrm{Re}\,\zeta(3)$. -/
public theorem oddHarmonicEulerSum_two_three :
    oddHarmonicEulerSum 2 3 =
      -(31 / 2) * (riemannZeta 5).re + 35 / 4 * (riemannZeta 2).re * (riemannZeta 3).re := by
  have hQ := tsum_inv_pow_mul_tsum_inv_pow_eq
    (x := fun j : ℕ ↦ 2 * (j : ℝ) + 1) (y := fun r : ℕ ↦ 2 * (r : ℝ) + 1)
    nat_add_one_le_two_mul_add_one' nat_add_one_le_two_mul_add_one' (a := 2) (b := 3)
    (by omega) (by omega)
  have hIcc2 : Icc (1 : ℕ) 2 = {1, 2} := by decide
  have hIcc3 : Icc (1 : ℕ) 3 = {1, 2, 3} := by decide
  rw [tsum_one_div_two_mul_add_one_pow (n := 2) (by omega),
    tsum_one_div_two_mul_add_one_pow (n := 3) (by omega), hIcc2, hIcc3] at hQ
  simp only [sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), sum_singleton] at hQ
  norm_num [Nat.choose] at hQ
  rw [hurwitzDoubleSum_two_mul_add_one (a := 1) (b := 4) (by omega) (by omega),
    hurwitzDoubleSum_two_mul_add_one (a := 2) (b := 3) (by omega) (by omega),
    hurwitzDoubleSum_two_mul_add_one (a := 3) (b := 2) (by omega) (by omega),
    oddHarmonicEulerSum_one_four, oddHarmonicEulerSum_three_two] at hQ
  linarith

end LevelTwoOddNumeratorWeightFive

/-! ### Alternating Linear Euler Sums and Closed-Form Evaluations -/

section AlternatingEulerSums

open Finset

/-- Alternating linear Euler sum
$A_{p,q} = \sum_{k=0}^\infty (-1)^k \frac{H_{k+1,p}}{(k + 1)^q}$. -/
@[expose] public noncomputable def altEulerSum (p q : ℕ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * genHarmonic (k + 1) (p : ℝ) / ((k : ℝ) + 1) ^ q

/-- Unfolding equation for `Harmonic.altEulerSum`. -/
public lemma altEulerSum_def (p q : ℕ) :
    altEulerSum p q =
      ∑' k : ℕ, (-1 : ℝ) ^ k * genHarmonic (k + 1) (p : ℝ) / ((k : ℝ) + 1) ^ q := rfl

/-- For integers $p \ge 1$ and $q \ge 2$, the alternating Euler series defining
`Harmonic.altEulerSum` at $(p, q)$ is summable. -/
public theorem summable_altEulerSum {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k * genHarmonic (k + 1) (p : ℝ) / ((k : ℝ) + 1) ^ q) := by
  refine Summable.of_norm_bounded (summable_linearEulerSum hp hq) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (genHarmonic_nonneg (k + 1) (p : ℝ)), abs_of_nonneg (by positivity)]

/-- Dyadic reduction of alternating Euler sums: for all integers $p \ge 1$ and $q \ge 2$,
$A_{p,q} = (1 - 2^{-(p+q-1)}) S_{p,q} - 2^{-(q-1)} T^1_{p,q}$. -/
public theorem altEulerSum_eq_dyadic {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    altEulerSum p q =
      (1 - 1 / (2 : ℝ) ^ (p + q - 1)) * linearEulerSum p q -
        1 / (2 : ℝ) ^ (q - 1) * oddHarmonicEulerSum p q := by
  let f : ℕ → ℝ := fun r ↦ genHarmonic (r + 1) (p : ℝ) / ((r : ℝ) + 1) ^ q
  let g : ℕ → ℝ := fun r ↦ (-1 : ℝ) ^ r * genHarmonic (r + 1) (p : ℝ) / ((r : ℝ) + 1) ^ q
  have hf : Summable f := summable_linearEulerSum hp hq
  have hg : Summable g := summable_altEulerSum hp hq
  have hfe : Summable (fun k : ℕ ↦ f (2 * k)) :=
    hf.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have hfo : Summable (fun k : ℕ ↦ f (2 * k + 1)) :=
    hf.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  have hge : Summable (fun k : ℕ ↦ g (2 * k)) :=
    hg.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have hgo : Summable (fun k : ℕ ↦ g (2 * k + 1)) :=
    hg.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  have hS : linearEulerSum p q = (∑' k : ℕ, f (2 * k)) + ∑' k : ℕ, f (2 * k + 1) := by
    rw [linearEulerSum_def]; exact (tsum_even_add_odd hfe hfo).symm
  have hA : altEulerSum p q = (∑' k : ℕ, g (2 * k)) + ∑' k : ℕ, g (2 * k + 1) := by
    rw [altEulerSum_def]; exact (tsum_even_add_odd hge hgo).symm
  have hge_eq : (∑' k : ℕ, g (2 * k)) = ∑' k : ℕ, f (2 * k) := by
    refine tsum_congr fun k ↦ ?_
    dsimp [g, f]
    rw [pow_mul]; norm_num
  have hgo_eq : (∑' k : ℕ, g (2 * k + 1)) = -∑' k : ℕ, f (2 * k + 1) := by
    have hcongr : (fun k : ℕ ↦ g (2 * k + 1)) = fun k : ℕ ↦ -f (2 * k + 1) := funext fun k ↦ by
      dsimp [g, f]
      have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [hpow]; ring
    rw [hcongr, tsum_neg]
  have hpow2 : (2 : ℝ) ^ (-(p : ℝ)) = 1 / (2 : ℝ) ^ p := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div]
  have hfo_congr : (fun k : ℕ ↦ f (2 * k + 1)) = fun k : ℕ ↦
      1 / (2 : ℝ) ^ q * (oddHarmonic (k + 1) (p : ℝ) / ((k : ℝ) + 1) ^ q) +
        1 / (2 : ℝ) ^ (p + q) * (genHarmonic (k + 1) (p : ℝ) / ((k : ℝ) + 1) ^ q) :=
    funext fun k ↦ by
      dsimp [f]
      have h2k : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      have hcast : ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * ((k : ℝ) + 1) := by push_cast; ring
      rw [h2k, genHarmonic_two_mul, hpow2, hcast, mul_pow, add_div, pow_add]; ring
  have hfo_val : (∑' k : ℕ, f (2 * k + 1)) =
      1 / (2 : ℝ) ^ q * oddHarmonicEulerSum p q + 1 / (2 : ℝ) ^ (p + q) * linearEulerSum p q := by
    rw [hfo_congr, (((summable_oddHarmonicEulerSum hp hq).hasSum.mul_left _).add
      ((summable_linearEulerSum hp hq).hasSum.mul_left _)).tsum_eq,
      ← oddHarmonicEulerSum_def, ← linearEulerSum_def]
  have hdiff : linearEulerSum p q - altEulerSum p q = 2 * ∑' k : ℕ, f (2 * k + 1) := by
    rw [hS, hA, hge_eq, hgo_eq]; ring
  have h2q : (2 : ℝ) * (1 / (2 : ℝ) ^ q) = 1 / (2 : ℝ) ^ (q - 1) := by
    have hq_eq : q = (q - 1) + 1 := by omega
    conv_lhs => rw [hq_eq, pow_succ]
    field_simp
  have h2pq : (2 : ℝ) * (1 / (2 : ℝ) ^ (p + q)) = 1 / (2 : ℝ) ^ (p + q - 1) := by
    have hpq_eq : p + q = (p + q - 1) + 1 := by omega
    conv_lhs => rw [hpq_eq, pow_succ]
    field_simp
  rw [hfo_val, mul_add, ← mul_assoc, ← mul_assoc, h2q, h2pq] at hdiff
  linarith

/-- Weight-$3$ alternating Euler sum evaluation $A_{1,2} = \frac{5}{8}\,\mathrm{Re}\,\zeta(3)$. -/
theorem altEulerSum_one_two : altEulerSum 1 2 = 5 / 8 * (riemannZeta 3).re := by
  rw [altEulerSum_eq_dyadic le_rfl (by omega), linearEulerSum_one_two, oddHarmonicEulerSum_one_two]
  norm_num; ring

/-- Weight-$5$ alternating Euler sum evaluation
$A_{1,4} = \frac{59}{32}\,\mathrm{Re}\,\zeta(5) -
\frac{1}{2}\,\mathrm{Re}\,\zeta(2)\,\mathrm{Re}\,\zeta(3)$. -/
theorem altEulerSum_one_four :
    altEulerSum 1 4 =
      59 / 32 * (riemannZeta 5).re - 1 / 2 * (riemannZeta 2).re * (riemannZeta 3).re := by
  rw [altEulerSum_eq_dyadic le_rfl (by omega), linearEulerSum_one_four,
    oddHarmonicEulerSum_one_four]
  norm_num; ring

/-- Weight-$5$ alternating Euler sum evaluation
$A_{2,3} = -\frac{11}{32}\,\mathrm{Re}\,\zeta(5) +
\frac{5}{8}\,\mathrm{Re}\,\zeta(2)\,\mathrm{Re}\,\zeta(3)$. -/
theorem altEulerSum_two_three :
    altEulerSum 2 3 =
      -(11 / 32) * (riemannZeta 5).re + 5 / 8 * (riemannZeta 2).re * (riemannZeta 3).re := by
  rw [altEulerSum_eq_dyadic (by omega) (by omega), linearEulerSum_two_three,
    oddHarmonicEulerSum_two_three]
  norm_num; ring

/-- Weight-$5$ alternating Euler sum evaluation
$A_{3,2} = -\frac{21}{32}\,\mathrm{Re}\,\zeta(5) +
\frac{3}{4}\,\mathrm{Re}\,\zeta(2)\,\mathrm{Re}\,\zeta(3)$. -/
theorem altEulerSum_three_two :
    altEulerSum 3 2 =
      -(21 / 32) * (riemannZeta 5).re + 3 / 4 * (riemannZeta 2).re * (riemannZeta 3).re := by
  rw [altEulerSum_eq_dyadic (by omega) (by omega), linearEulerSum_three_two,
    oddHarmonicEulerSum_three_two]
  norm_num; ring

/-- Sign-shifted alternating Euler series: for integers $p \ge 1$ and $q \ge 2$,
$\sum_{n=0}^\infty (-1)^{n+1} \frac{H_{n+1,p}}{(n + 1)^q} = -A_{p,q}$. -/
theorem tsum_neg_one_pow_succ_mul_genHarmonic_div_pow {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * genHarmonic (n + 1) (p : ℝ) / ((n : ℝ) + 1) ^ q) =
      -altEulerSum p q := by
  have hsum := (summable_altEulerSum hp hq).hasSum.neg
  rw [← altEulerSum_def] at hsum
  exact (hsum.congr_fun fun n ↦ by rw [pow_succ]; ring).tsum_eq

end AlternatingEulerSums

end Harmonic
