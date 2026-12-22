module

public import PaperLib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.NumberTheory.Bernoulli.Values

/-!
# Odd Generalized Harmonic Series, Odd Zeta Values, and Quasi-Shuffle Identities

This module develops real Riemann zeta and odd Riemann zeta ($\lambda$-series) evaluations,
dyadic $\log 2$ limits, shifted reciprocal telescoping series, binomial partial fractions for
mixed reciprocal power series, and finite and infinite quasi-shuffle (stuffle) identities for
$H_{p,s}$ (`Harmonic.genHarmonic`) and $h_{p,s}$ (`Harmonic.oddHarmonic`), following.

## Main declarations

- `Harmonic.tsum_one_div_nat_add_one_pow`, `Harmonic.riemannZeta_two_mul_nat_re`,
  `Harmonic.tsum_one_div_two_mul_add_one_pow`, `Harmonic.oddZeta`,
  `Harmonic.tsum_one_div_nat_add_one_mul_two_mul_add_one`: real Riemann zeta series, odd zeta
  values $\lambda(n)$, even-zeta evaluations, and the $\log 2$ reciprocal series
- `Harmonic.tsum_one_div_nat_add_pow`, `Harmonic.tsum_one_div_two_mul_add_pow`,
  `Harmonic.tsum_one_div_nat_add_one_mul_add`, `Harmonic.tsum_one_div_two_mul_add_one_mul_add`,
  `Harmonic.tsum_one_div_nat_add_one_mul_two_mul_add`,
  `Harmonic.tsum_one_div_nat_add_mul_two_mul_add_one`: shifted reciprocal and telescoping series
- `Harmonic.one_div_pow_mul_pow_eq_of_sub_eq_one`,
  `Harmonic.one_div_pow_mul_two_mul_sub_one_pow`,
  `Harmonic.tsum_one_div_pow_mul_two_mul_add_one_pow`: binomial partial fractions and mixed
  reciprocal power series evaluations
- `Harmonic.sum_mul_sum_range_eq`, `Harmonic.sum_stuffle_range_eq`, `Harmonic.tsum_stuffle_eq`,
  `Harmonic.tsum_genHarmonic_stuffle`, `Harmonic.tsum_oddHarmonic_stuffle`,
  `Harmonic.tsum_oddHarmonic_add_tsum_genHarmonic_odd_pow`: finite and infinite stuffle identities

## References

* Xiaowei Wang, *On Some Integral Representation Of $\zeta(n)$ Involving Nielsen's Generalized
  Polylogarithms And The Related Partition Problem*, arXiv:2101.03421 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Harmonic

section RealRiemannZeta
open Filter Finset
open scoped Topology

/-- For $n \ge 2$, the real $p$-series $\sum_{k=0}^\infty \frac{1}{(k + 1)^n}$ is summable. -/
theorem summable_one_div_nat_add_one_pow {n : ℕ} (hn : 2 ≤ n) :
    Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ n) := by
  simpa [Function.comp_def, one_div, Nat.cast_add, Nat.cast_one] using
    ((Real.summable_nat_pow_inv (p := n)).mpr (by omega)).comp_injective (add_left_injective 1)

private lemma ofReal_tsum_one_div_nat_add_one_pow {n : ℕ} (hn : 2 ≤ n) :
    Complex.ofReal (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ n) = riemannZeta (n : ℂ) := by
  have hs : 1 < ((n : ℕ) : ℂ).re := by
    simp only [Complex.natCast_re]; exact_mod_cast (by omega : 1 < n)
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, Complex.ofReal_tsum]
  exact tsum_congr fun k ↦ by rw [Complex.cpow_natCast]; push_cast; rfl

/-- For $n \ge 2$, $\sum_{k=0}^\infty \frac{1}{(k + 1)^n} = \mathrm{Re}\,\zeta(n)$. -/
theorem tsum_one_div_nat_add_one_pow {n : ℕ} (hn : 2 ≤ n) :
    (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ n) = (riemannZeta (n : ℂ)).re := by
  simpa using congrArg Complex.re (ofReal_tsum_one_div_nat_add_one_pow hn)

/-- For $n \ge 2$, coercing $\mathrm{Re}\,\zeta(n)$ to $\mathbb{C}$ recovers $\zeta(n)$. -/
theorem coe_re_riemannZeta_nat {n : ℕ} (hn : 2 ≤ n) :
    (((riemannZeta (n : ℂ)).re : ℝ) : ℂ) = riemannZeta (n : ℂ) :=
  tsum_one_div_nat_add_one_pow hn ▸ ofReal_tsum_one_div_nat_add_one_pow hn

/-- For $n \ge 2$, the imaginary part of $\zeta(n)$ vanishes. -/
theorem im_riemannZeta_nat {n : ℕ} (hn : 2 ≤ n) : (riemannZeta (n : ℂ)).im = 0 := by
  rw [← coe_re_riemannZeta_nat hn, Complex.ofReal_im]

/-- For $n \ge 2$, $\sum_{k=0}^\infty \frac{1}{(k + 1)^n}$ has sum $\mathrm{Re}\,\zeta(n)$. -/
theorem hasSum_one_div_nat_add_one_pow {n : ℕ} (hn : 2 ≤ n) :
    HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ n) (riemannZeta (n : ℂ)).re :=
  tsum_one_div_nat_add_one_pow hn ▸ (summable_one_div_nat_add_one_pow hn).hasSum

/-- For $n \ge 2$, $\mathrm{Re}\,\zeta(n) > 0$. -/
theorem riemannZeta_nat_re_pos {n : ℕ} (hn : 2 ≤ n) : 0 < (riemannZeta (n : ℂ)).re := by
  rw [← tsum_one_div_nat_add_one_pow hn]
  refine lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (((0 : ℕ) : ℝ) + 1) ^ n) ?_
  exact (summable_one_div_nat_add_one_pow hn).le_tsum 0 fun _ _ ↦ by positivity

/-- For $k \neq 0$, $\mathrm{Re}\,\zeta(2k) = (-1)^{k+1} 2^{2k-1} \pi^{2k} B_{2k} / (2k)!$. -/
theorem riemannZeta_two_mul_nat_re {k : ℕ} (hk : k ≠ 0) :
    (riemannZeta (2 * (k : ℂ))).re =
      (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
        (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ) := by
  have hrhs : ((-1 : ℂ) ^ (k + 1) * (2 : ℂ) ^ (2 * k - 1) * (Real.pi : ℂ) ^ (2 * k) *
      (bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) =
      (((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
        (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [riemannZeta_two_mul_nat hk, hrhs, Complex.ofReal_re]

/-- At $s = 2$, $\mathrm{Re}\,\zeta(2) = \pi^2 / 6$. -/
theorem riemannZeta_two_re : (riemannZeta 2).re = Real.pi ^ 2 / 6 := by
  have h : riemannZeta 2 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by rw [riemannZeta_two]; push_cast; rfl
  rw [h, Complex.ofReal_re]

/-- At $s = 4$, $\mathrm{Re}\,\zeta(4) = \pi^4 / 90$. -/
theorem riemannZeta_four_re : (riemannZeta 4).re = Real.pi ^ 4 / 90 := by
  have h : riemannZeta 4 = ((Real.pi ^ 4 / 90 : ℝ) : ℂ) := by rw [riemannZeta_four]; push_cast; rfl
  rw [h, Complex.ofReal_re]

/-- At $s = 6$, $\mathrm{Re}\,\zeta(6) = \pi^6 / 945$. -/
theorem riemannZeta_six_re : (riemannZeta 6).re = Real.pi ^ 6 / 945 := by
  have h6 : (6 : ℂ) = 2 * ((3 : ℕ) : ℂ) := by norm_num
  rw [h6, riemannZeta_two_mul_nat_re (by decide)]; norm_num [bernoulli_six, Nat.factorial]; ring

/-- At $s = 8$, $\mathrm{Re}\,\zeta(8) = \pi^8 / 9450$. -/
theorem riemannZeta_eight_re : (riemannZeta 8).re = Real.pi ^ 8 / 9450 := by
  have h8 : (8 : ℂ) = 2 * ((4 : ℕ) : ℂ) := by norm_num
  rw [h8, riemannZeta_two_mul_nat_re (by decide)]
  norm_num [TauCeti.bernoulli_eight, Nat.factorial]; ring

/-- Polynomial relation $(\mathrm{Re}\,\zeta(2))^2 = \frac{5}{2}\mathrm{Re}\,\zeta(4)$. -/
theorem riemannZeta_two_re_sq : (riemannZeta 2).re ^ 2 = 5 / 2 * (riemannZeta 4).re := by
  rw [riemannZeta_two_re, riemannZeta_four_re]; ring

/-- Relation $\mathrm{Re}\,\zeta(2)\,\mathrm{Re}\,\zeta(4) = \frac{7}{4}\mathrm{Re}\,\zeta(6)$. -/
theorem riemannZeta_two_re_mul_four_re :
    (riemannZeta 2).re * (riemannZeta 4).re = 7 / 4 * (riemannZeta 6).re := by
  rw [riemannZeta_two_re, riemannZeta_four_re, riemannZeta_six_re]; ring

/-- Polynomial relation $(\mathrm{Re}\,\zeta(2))^3 = \frac{35}{8}\mathrm{Re}\,\zeta(6)$. -/
theorem riemannZeta_two_re_pow_three : (riemannZeta 2).re ^ 3 = 35 / 8 * (riemannZeta 6).re := by
  rw [riemannZeta_two_re, riemannZeta_six_re]; ring

/-- Relation $\mathrm{Re}\,\zeta(2)\,\mathrm{Re}\,\zeta(6) = \frac{5}{3}\mathrm{Re}\,\zeta(8)$. -/
theorem riemannZeta_two_re_mul_six_re :
    (riemannZeta 2).re * (riemannZeta 6).re = 5 / 3 * (riemannZeta 8).re := by
  rw [riemannZeta_two_re, riemannZeta_six_re, riemannZeta_eight_re]; ring

/-- Polynomial relation $(\mathrm{Re}\,\zeta(4))^2 = \frac{7}{6}\mathrm{Re}\,\zeta(8)$. -/
theorem riemannZeta_four_re_sq : (riemannZeta 4).re ^ 2 = 7 / 6 * (riemannZeta 8).re := by
  rw [riemannZeta_four_re, riemannZeta_eight_re]; ring

/-- Convergence of $H_{p,n}$ to $\mathrm{Re}\,\zeta(n)$ as $p \to \infty$ for $n \ge 2$. -/
lemma tendsto_genHarmonic_natCast_atTop {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun p : ℕ ↦ genHarmonic p (n : ℝ)) atTop (𝓝 (riemannZeta (n : ℂ)).re) := by
  simp_rw [genHarmonic_natCast_eq_sum_range]
  exact (hasSum_one_div_nat_add_one_pow hn).tendsto_sum_nat

/-- Limit $h_{p,n} \to (1 - 2^{-n})\mathrm{Re}\,\zeta(n)$ as $p \to \infty$ ($n \ge 2$). -/
lemma tendsto_oddHarmonic_natCast_atTop {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun p : ℕ ↦ oddHarmonic p (n : ℝ)) atTop
      (𝓝 ((1 - 1 / (2 : ℝ) ^ n) * (riemannZeta (n : ℂ)).re)) := by
  have h2_atTop : Tendsto (fun p : ℕ ↦ 2 * p) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have h_even : Tendsto (fun p : ℕ ↦ genHarmonic (2 * p) (n : ℝ)) atTop
      (𝓝 (riemannZeta (n : ℂ)).re) := (tendsto_genHarmonic_natCast_atTop hn).comp h2_atTop
  have h_id (p : ℕ) : oddHarmonic p (n : ℝ) =
      genHarmonic (2 * p) (n : ℝ) - (1 / (2 : ℝ) ^ n) * genHarmonic p (n : ℝ) := by
    rw [genHarmonic_two_mul, Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div]; ring
  simp_rw [h_id]
  convert h_even.sub ((tendsto_genHarmonic_natCast_atTop hn).const_mul (1 / (2 : ℝ) ^ n)) using 2
  ring

/-- For $n \ge 2$, $\sum_{k=0}^\infty (2k + 1)^{-n}$ has sum $(1 - 2^{-n})\mathrm{Re}\,\zeta(n)$. -/
theorem hasSum_one_div_two_mul_add_one_pow {n : ℕ} (hn : 2 ≤ n) :
    HasSum (fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 1) ^ n)
      ((1 - 1 / (2 : ℝ) ^ n) * (riemannZeta (n : ℂ)).re) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by positivity]
  simpa [oddHarmonic_natCast_eq_sum_range] using tendsto_oddHarmonic_natCast_atTop hn

/-- For $n \ge 2$, $\sum_{k=0}^\infty \frac{1}{(2k + 1)^n}$ is summable. -/
theorem summable_one_div_two_mul_add_one_pow {n : ℕ} (hn : 2 ≤ n) :
    Summable (fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 1) ^ n) :=
  (hasSum_one_div_two_mul_add_one_pow hn).summable

/-- For $n \ge 2$, $\sum_{k=0}^\infty \frac{1}{(2k + 1)^n} = (1 - 2^{-n})\mathrm{Re}\,\zeta(n)$. -/
theorem tsum_one_div_two_mul_add_one_pow {n : ℕ} (hn : 2 ≤ n) :
    (∑' k : ℕ, 1 / (2 * (k : ℝ) + 1) ^ n) = (1 - 1 / (2 : ℝ) ^ n) * (riemannZeta (n : ℂ)).re :=
  (hasSum_one_div_two_mul_add_one_pow hn).tsum_eq

/-- The dyadic harmonic difference $H_{2N,1} - H_{N,1}$ converges to $\log 2$ as $N \to \infty$. -/
theorem tendsto_genHarmonic_two_mul_sub_genHarmonic :
    Tendsto (fun N : ℕ ↦ genHarmonic (2 * N) 1 - genHarmonic N 1) atTop (𝓝 (Real.log 2)) := by
  have h2 : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have hlim := ((Real.tendsto_harmonic_sub_log.comp h2).sub
    Real.tendsto_harmonic_sub_log).add_const (Real.log 2)
  rw [sub_self, zero_add] at hlim; refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  dsimp only [Function.comp_apply]
  rw [genHarmonic_one, genHarmonic_one, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul two_ne_zero (Nat.cast_ne_zero.mpr hN)]; ring

/-- The difference $h_{N,1} - \frac{1}{2} H_{N,1}$ converges to $\log 2$ as $N \to \infty$. -/
theorem tendsto_oddHarmonic_sub_half_genHarmonic :
    Tendsto (fun N : ℕ ↦ oddHarmonic N 1 - genHarmonic N 1 / 2) atTop (𝓝 (Real.log 2)) :=
  tendsto_genHarmonic_two_mul_sub_genHarmonic.congr fun N ↦ by
    rw [genHarmonic_two_mul N 1, Real.rpow_neg_one]; ring

/-- The reciprocal series $\sum_{k=0}^\infty \frac{1}{(k + 1)(2k + 1)}$ has sum $2 \log 2$. -/
theorem hasSum_one_div_nat_add_one_mul_two_mul_add_one :
    HasSum (fun k : ℕ ↦ 1 / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1))) (2 * Real.log 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by positivity]
  have hpart (N : ℕ) : (∑ k ∈ range N, 1 / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1))) =
      2 * (oddHarmonic N 1 - genHarmonic N 1 / 2) := by
    rw [oddHarmonic_eq_sum_range, genHarmonic_eq_sum_range, sum_div, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    rw [Real.rpow_neg_one, Real.rpow_neg_one]; field_simp; ring
  simp_rw [hpart]; exact tendsto_oddHarmonic_sub_half_genHarmonic.const_mul 2

/-- The reciprocal series $\sum_{k=0}^\infty \frac{1}{(k + 1)(2k + 1)}$ is summable. -/
theorem summable_one_div_nat_add_one_mul_two_mul_add_one :
    Summable (fun k : ℕ ↦ 1 / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1))) :=
  hasSum_one_div_nat_add_one_mul_two_mul_add_one.summable

/-- The reciprocal series $\sum_{k=0}^\infty \frac{1}{(k + 1)(2k + 1)}$ evaluates to $2 \log 2$. -/
theorem tsum_one_div_nat_add_one_mul_two_mul_add_one :
    (∑' k : ℕ, 1 / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1))) = 2 * Real.log 2 :=
  hasSum_one_div_nat_add_one_mul_two_mul_add_one.tsum_eq

/-- Odd zeta value $\lambda(n) = (1 - 2^{-n})\mathrm{Re}\,\zeta(n)$. -/
noncomputable def oddZeta (n : ℕ) : ℝ := (1 - 1 / (2 : ℝ) ^ n) * (riemannZeta (n : ℂ)).re

/-- Unfolding equation for `oddZeta`. -/
lemma oddZeta_def (n : ℕ) : oddZeta n = (1 - 1 / (2 : ℝ) ^ n) * (riemannZeta (n : ℂ)).re := rfl

/-- At $n = 0$, `oddZeta` vanishes. -/
@[simp, grind =] lemma oddZeta_zero : oddZeta 0 = 0 := by simp [oddZeta_def]

/-- For $n \ge 2$, $\sum_{k=0}^\infty \frac{1}{(2k + 1)^n}$ has sum `oddZeta` at $n$. -/
theorem hasSum_one_div_two_mul_add_one_pow_oddZeta {n : ℕ} (hn : 2 ≤ n) :
    HasSum (fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 1) ^ n) (oddZeta n) :=
  hasSum_one_div_two_mul_add_one_pow hn

/-- For $n \ge 2$, $\sum_{k=0}^\infty \frac{1}{(2k + 1)^n}$ equals `oddZeta` at $n$. -/
theorem tsum_one_div_two_mul_add_one_pow_eq_oddZeta {n : ℕ} (hn : 2 ≤ n) :
    (∑' k : ℕ, 1 / (2 * (k : ℝ) + 1) ^ n) = oddZeta n :=
  tsum_one_div_two_mul_add_one_pow hn

/-- For $n \ge 2$, `oddZeta` at $n$ is strictly positive. -/
theorem oddZeta_pos {n : ℕ} (hn : 2 ≤ n) : 0 < oddZeta n := by
  rw [← tsum_one_div_two_mul_add_one_pow_eq_oddZeta hn]
  refine lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (2 * ((0 : ℕ) : ℝ) + 1) ^ n) ?_
  exact (summable_one_div_two_mul_add_one_pow hn).le_tsum 0 fun k _ ↦ by positivity

/-- Antitonicity of `oddZeta`: for $2 \le n_1 \le n_2$, $\lambda(n_2) \le \lambda(n_1)$. -/
theorem oddZeta_anti {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn : n₁ ≤ n₂) :
    oddZeta n₂ ≤ oddZeta n₁ := by
  have hn₂ : 2 ≤ n₂ := le_trans hn₁ hn
  rw [← tsum_one_div_two_mul_add_one_pow_eq_oddZeta hn₂,
    ← tsum_one_div_two_mul_add_one_pow_eq_oddZeta hn₁]
  refine (summable_one_div_two_mul_add_one_pow hn₂).tsum_le_tsum (fun k ↦ ?_)
    (summable_one_div_two_mul_add_one_pow hn₁)
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) hn)

/-- At $n = 2$, $\lambda(2) = \frac{3}{4}\mathrm{Re}\,\zeta(2)$. -/
theorem oddZeta_two : oddZeta 2 = 3 / 4 * (riemannZeta 2).re := by rw [oddZeta_def]; norm_num

/-- At $n = 4$, $\lambda(4) = \frac{15}{16}\mathrm{Re}\,\zeta(4)$. -/
theorem oddZeta_four : oddZeta 4 = 15 / 16 * (riemannZeta 4).re := by rw [oddZeta_def]; norm_num

/-- At $n = 6$, $\lambda(6) = \frac{63}{64}\mathrm{Re}\,\zeta(6)$. -/
theorem oddZeta_six : oddZeta 6 = 63 / 64 * (riemannZeta 6).re := by rw [oddZeta_def]; norm_num

/-- At $n = 8$, $\lambda(8) = \frac{255}{256}\mathrm{Re}\,\zeta(8)$. -/
theorem oddZeta_eight : oddZeta 8 = 255 / 256 * (riemannZeta 8).re := by rw [oddZeta_def]; norm_num

end RealRiemannZeta

section ShiftedReciprocalSeries
open Filter Finset
open scoped Topology

/-- Shifted $p$-series `HasSum` ($n \ge 2$) to $\mathrm{Re}\,\zeta(n) - H_{m,n}$. -/
theorem hasSum_one_div_nat_add_pow {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + (m : ℝ) + 1) ^ n)
      ((riemannZeta (n : ℂ)).re - genHarmonic m (n : ℝ)) :=
  ((hasSum_nat_add_iff (f := fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ n) m).mpr
    (by rw [← genHarmonic_natCast_eq_sum_range, sub_add_cancel]
        exact hasSum_one_div_nat_add_one_pow hn)).congr_fun fun k ↦ by push_cast; rfl

/-- For $n \ge 2$, $\sum_{k=0}^\infty (k + m + 1)^{-n} = \mathrm{Re}\,\zeta(n) - H_{m,n}$. -/
theorem tsum_one_div_nat_add_pow {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    (∑' k : ℕ, 1 / ((k : ℝ) + (m : ℝ) + 1) ^ n) =
      (riemannZeta (n : ℂ)).re - genHarmonic m (n : ℝ) :=
  (hasSum_one_div_nat_add_pow hn m).tsum_eq

/-- Shifted odd $p$-series `HasSum` ($n \ge 2$) to $(1 - 2^{-n})\mathrm{Re}\,\zeta(n) - h_{m,n}$. -/
theorem hasSum_one_div_two_mul_add_pow {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    HasSum (fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 2 * (m : ℝ) + 1) ^ n)
      ((1 - 1 / (2 : ℝ) ^ n) * (riemannZeta (n : ℂ)).re - oddHarmonic m (n : ℝ)) :=
  ((hasSum_nat_add_iff (f := fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 1) ^ n) m).mpr
    (by rw [← oddHarmonic_natCast_eq_sum_range, sub_add_cancel]
        exact hasSum_one_div_two_mul_add_one_pow hn)).congr_fun fun k ↦ by
    congr 2; push_cast; ring

/-- For $n \ge 2$, $\sum_{k=0}^\infty (2k + 2m + 1)^{-n} =
(1 - 2^{-n})\mathrm{Re}\,\zeta(n) - h_{m,n}$. -/
theorem tsum_one_div_two_mul_add_pow {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    (∑' k : ℕ, 1 / (2 * (k : ℝ) + 2 * (m : ℝ) + 1) ^ n) =
      (1 - 1 / (2 : ℝ) ^ n) * (riemannZeta (n : ℂ)).re - oddHarmonic m (n : ℝ) :=
  (hasSum_one_div_two_mul_add_pow hn m).tsum_eq

private lemma genHarmonic_one_add_sub (N m : ℕ) :
    genHarmonic (N + m) 1 - genHarmonic m 1 = ∑ k ∈ range N, 1 / ((k : ℝ) + (m : ℝ) + 1) := by
  rw [genHarmonic_eq_sum_range (N + m) 1, genHarmonic_eq_sum_range m 1,
    add_comm N m, sum_range_add, add_sub_cancel_left]
  exact sum_congr rfl fun k _ ↦ by rw [Real.rpow_neg_one, one_div]; push_cast; ring

private lemma oddHarmonic_one_add_sub (N m : ℕ) :
    oddHarmonic (N + m) 1 - oddHarmonic m 1 =
      ∑ k ∈ range N, 1 / (2 * (k : ℝ) + 2 * (m : ℝ) + 1) := by
  rw [oddHarmonic_eq_sum_range (N + m) 1, oddHarmonic_eq_sum_range m 1,
    add_comm N m, sum_range_add, add_sub_cancel_left]
  exact sum_congr rfl fun k _ ↦ by rw [Real.rpow_neg_one, one_div]; push_cast; ring

private lemma tendsto_genHarmonic_add_sub_genHarmonic (m : ℕ) :
    Tendsto (fun N : ℕ ↦ genHarmonic (N + m) 1 - genHarmonic N 1) atTop (𝓝 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : (fun N : ℕ ↦ genHarmonic (N + (m + 1)) 1 - genHarmonic N 1) =
        fun N : ℕ ↦ (genHarmonic (N + m) 1 - genHarmonic N 1) + (((N + m + 1 : ℕ) : ℝ))⁻¹ := by
      ext N; rw [← add_assoc, genHarmonic_succ, Real.rpow_neg_one]; ring
    rw [hstep, ← add_zero (0 : ℝ)]
    exact ih.add ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp
      (tendsto_add_atTop_nat (m + 1)))

private lemma tendsto_oddHarmonic_add_sub_oddHarmonic (m : ℕ) :
    Tendsto (fun N : ℕ ↦ oddHarmonic (N + m) 1 - oddHarmonic N 1) atTop (𝓝 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : (fun N : ℕ ↦ oddHarmonic (N + (m + 1)) 1 - oddHarmonic N 1) =
        fun N : ℕ ↦ (oddHarmonic (N + m) 1 - oddHarmonic N 1) + (2 * ((N + m : ℕ) : ℝ) + 1)⁻¹ := by
      ext N; rw [← add_assoc, oddHarmonic_succ, Real.rpow_neg_one]; ring
    rw [hstep, ← add_zero (0 : ℝ)]
    have hlin : Tendsto (fun N : ℕ ↦ 2 * (N : ℝ) + 1) atTop atTop :=
      Filter.Tendsto.atTop_add (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
        tendsto_const_nhds
    exact ih.add ((tendsto_inv_atTop_zero.comp hlin).comp (tendsto_add_atTop_nat m))

/-- For $m \ge 1$, $\sum_{k=0}^\infty \frac{1}{(k + 1)(k + m + 1)}$ has sum $\frac{H_{m,1}}{m}$. -/
theorem hasSum_one_div_nat_add_one_mul_add {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ 1 / (((k : ℝ) + 1) * ((k : ℝ) + (m : ℝ) + 1)))
      (genHarmonic m 1 / (m : ℝ)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by positivity]
  have hpart (N : ℕ) : (∑ k ∈ range N, 1 / (((k : ℝ) + 1) * ((k : ℝ) + (m : ℝ) + 1))) =
      (genHarmonic m 1 - (genHarmonic (N + m) 1 - genHarmonic N 1)) / (m : ℝ) := by
    rw [show genHarmonic m 1 - (genHarmonic (N + m) 1 - genHarmonic N 1) =
      genHarmonic N 1 - (genHarmonic (N + m) 1 - genHarmonic m 1) by ring,
      genHarmonic_one_add_sub, genHarmonic_eq_sum_range N 1, ← sum_sub_distrib, sum_div]
    exact sum_congr rfl fun k _ ↦ by
      have : (k : ℝ) + 1 ≠ 0 := by positivity
      have : (k : ℝ) + (m : ℝ) + 1 ≠ 0 := by positivity
      rw [Real.rpow_neg_one]; field_simp; ring
  simp_rw [hpart]
  simpa using (tendsto_const_nhds.sub (tendsto_genHarmonic_add_sub_genHarmonic m)).div_const _

/-- For $m \ge 1$, $\sum_{k=0}^\infty \frac{1}{(k + 1)(k + m + 1)} = \frac{H_{m,1}}{m}$. -/
theorem tsum_one_div_nat_add_one_mul_add {m : ℕ} (hm : 1 ≤ m) :
    (∑' k : ℕ, 1 / (((k : ℝ) + 1) * ((k : ℝ) + (m : ℝ) + 1))) = genHarmonic m 1 / (m : ℝ) :=
  (hasSum_one_div_nat_add_one_mul_add hm).tsum_eq

/-- For $m \ge 1$, $\sum_{k=0}^\infty ((2k + 1)(2k + 2m + 1))^{-1}$ has sum $\frac{h_{m,1}}{2m}$. -/
theorem hasSum_one_div_two_mul_add_one_mul_add {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ 1 / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2 * (m : ℝ) + 1)))
      (oddHarmonic m 1 / (2 * (m : ℝ))) := by
  have hm_ne : 2 * (m : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm))
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by positivity]
  have hpart (N : ℕ) :
      (∑ k ∈ range N, 1 / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2 * (m : ℝ) + 1))) =
        (oddHarmonic m 1 - (oddHarmonic (N + m) 1 - oddHarmonic N 1)) / (2 * (m : ℝ)) := by
    rw [show oddHarmonic m 1 - (oddHarmonic (N + m) 1 - oddHarmonic N 1) =
      oddHarmonic N 1 - (oddHarmonic (N + m) 1 - oddHarmonic m 1) by ring,
      oddHarmonic_one_add_sub, oddHarmonic_eq_sum_range N 1, ← sum_sub_distrib, sum_div]
    exact sum_congr rfl fun k _ ↦ by
      have : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
      have : 2 * (k : ℝ) + 2 * (m : ℝ) + 1 ≠ 0 := by positivity
      rw [Real.rpow_neg_one]; field_simp; ring
  simp_rw [hpart]
  simpa using (tendsto_const_nhds.sub (tendsto_oddHarmonic_add_sub_oddHarmonic m)).div_const _

/-- For $m \ge 1$, $\sum_{k=0}^\infty \frac{1}{(2k + 1)(2k + 2m + 1)} = \frac{h_{m,1}}{2m}$. -/
theorem tsum_one_div_two_mul_add_one_mul_add {m : ℕ} (hm : 1 ≤ m) :
    (∑' k : ℕ, 1 / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2 * (m : ℝ) + 1))) =
      oddHarmonic m 1 / (2 * (m : ℝ)) :=
  (hasSum_one_div_two_mul_add_one_mul_add hm).tsum_eq

/-- Mixed shifted series `HasSum`: $\sum_{k=0}^\infty ((k + 1)(2k + 2m + 1))^{-1}$ has sum
$\frac{2}{2m - 1}(h_{m,1} - \log 2)$. -/
theorem hasSum_one_div_nat_add_one_mul_two_mul_add (m : ℕ) :
    HasSum (fun k : ℕ ↦ 1 / (((k : ℝ) + 1) * (2 * (k : ℝ) + 2 * (m : ℝ) + 1)))
      (2 / (2 * (m : ℝ) - 1) * (oddHarmonic m 1 - Real.log 2)) := by
  have hm_ne : 2 * (m : ℝ) - 1 ≠ 0 := by
    rcases m with _ | m; · norm_num
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by positivity]
  have hpart (N : ℕ) : (∑ k ∈ range N, 1 / (((k : ℝ) + 1) * (2 * (k : ℝ) + 2 * (m : ℝ) + 1))) =
      2 / (2 * (m : ℝ) - 1) * (oddHarmonic m 1 - (oddHarmonic N 1 - genHarmonic N 1 / 2) -
        (oddHarmonic (N + m) 1 - oddHarmonic N 1)) := by
    rw [div_mul_eq_mul_div, show 2 * (oddHarmonic m 1 - (oddHarmonic N 1 - genHarmonic N 1 / 2) -
      (oddHarmonic (N + m) 1 - oddHarmonic N 1)) =
      genHarmonic N 1 - 2 * (oddHarmonic (N + m) 1 - oddHarmonic m 1) by ring,
      oddHarmonic_one_add_sub, genHarmonic_eq_sum_range N 1, mul_sum, ← sum_sub_distrib, sum_div]
    exact sum_congr rfl fun k _ ↦ by
      have : (k : ℝ) + 1 ≠ 0 := by positivity
      have : 2 * (k : ℝ) + 2 * (m : ℝ) + 1 ≠ 0 := by positivity
      rw [Real.rpow_neg_one]; field_simp; ring
  simp_rw [hpart]
  simpa using tendsto_const_nhds.mul ((tendsto_const_nhds.sub
    tendsto_oddHarmonic_sub_half_genHarmonic).sub (tendsto_oddHarmonic_add_sub_oddHarmonic m))

/-- Evaluation $\sum_{k=0}^\infty \frac{1}{(k + 1)(2k + 2m + 1)} =
\frac{2}{2m - 1}(h_{m,1} - \log 2)$. -/
theorem tsum_one_div_nat_add_one_mul_two_mul_add (m : ℕ) :
    (∑' k : ℕ, 1 / (((k : ℝ) + 1) * (2 * (k : ℝ) + 2 * (m : ℝ) + 1))) =
      2 / (2 * (m : ℝ) - 1) * (oddHarmonic m 1 - Real.log 2) :=
  (hasSum_one_div_nat_add_one_mul_two_mul_add m).tsum_eq

/-- Mixed shifted series `HasSum`: $\sum_{k=0}^\infty ((k + m + 1)(2k + 1))^{-1}$ has sum
$\frac{H_{m,1} + 2 \log 2}{2m + 1}$. -/
theorem hasSum_one_div_nat_add_mul_two_mul_add_one (m : ℕ) :
    HasSum (fun k : ℕ ↦ 1 / (((k : ℝ) + (m : ℝ) + 1) * (2 * (k : ℝ) + 1)))
      ((genHarmonic m 1 + 2 * Real.log 2) / (2 * (m : ℝ) + 1)) := by
  have hm_ne : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by positivity]
  have hpart (N : ℕ) : (∑ k ∈ range N, 1 / (((k : ℝ) + (m : ℝ) + 1) * (2 * (k : ℝ) + 1))) =
      (genHarmonic m 1 + 2 * (oddHarmonic N 1 - genHarmonic N 1 / 2) -
        (genHarmonic (N + m) 1 - genHarmonic N 1)) / (2 * (m : ℝ) + 1) := by
    rw [show genHarmonic m 1 + 2 * (oddHarmonic N 1 - genHarmonic N 1 / 2) -
      (genHarmonic (N + m) 1 - genHarmonic N 1) =
      2 * oddHarmonic N 1 - (genHarmonic (N + m) 1 - genHarmonic m 1) by ring,
      genHarmonic_one_add_sub, oddHarmonic_eq_sum_range N 1, mul_sum, ← sum_sub_distrib, sum_div]
    exact sum_congr rfl fun k _ ↦ by
      have : (k : ℝ) + (m : ℝ) + 1 ≠ 0 := by positivity
      have : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
      rw [Real.rpow_neg_one]; field_simp; ring
  simp_rw [hpart]
  simpa using ((tendsto_const_nhds.add (tendsto_const_nhds.mul
    tendsto_oddHarmonic_sub_half_genHarmonic)).sub
      (tendsto_genHarmonic_add_sub_genHarmonic m)).div_const _

/-- Evaluation $\sum_{k=0}^\infty \frac{1}{(k + m + 1)(2k + 1)} =
\frac{H_{m,1} + 2 \log 2}{2m + 1}$. -/
theorem tsum_one_div_nat_add_mul_two_mul_add_one (m : ℕ) :
    (∑' k : ℕ, 1 / (((k : ℝ) + (m : ℝ) + 1) * (2 * (k : ℝ) + 1))) =
      (genHarmonic m 1 + 2 * Real.log 2) / (2 * (m : ℝ) + 1) :=
  (hasSum_one_div_nat_add_mul_two_mul_add_one m).tsum_eq

end ShiftedReciprocalSeries

section MixedReciprocalPartialFractions
open Finset

private lemma one_div_pow_mul_pow_succ_eq_of_sub_eq_one {K : Type*} [Field K] {u v : K}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u - v = 1) (n a b : ℕ) (hab : a + b = n) :
    1 / (u ^ (a + 1) * v ^ (b + 1)) =
      (∑ p ∈ range (a + 1), (-1 : K) ^ (b + 1) * ((p + b).choose b : K) / u ^ (a + 1 - p)) +
        ∑ q ∈ range (b + 1), (-1 : K) ^ q * ((a + q).choose a : K) / v ^ (b + 1 - q) := by
  induction n generalizing a b with
  | zero =>
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := Nat.add_eq_zero_iff.mp hab
    simp only [zero_add, pow_one, range_one, sum_singleton, Nat.choose_self, Nat.cast_one, pow_zero]
    (conv_lhs => rw [← huv]); field_simp; ring
  | succ n ih =>
    rcases a with _ | a
    · simp only [zero_add] at hab ⊢; subst hab; have hrec := ih 0 n (by omega)
      simp only [zero_add, pow_one, range_one, sum_singleton, Nat.choose_zero_right,
        Nat.choose_self, Nat.cast_one, Nat.sub_zero] at hrec ⊢
      have hsplit : 1 / (u * v ^ (n + 2)) = 1 / v ^ (n + 2) - 1 / (u * v ^ (n + 1)) := by
        (conv_lhs => rw [← huv]); field_simp; ring
      rw [hsplit, hrec, sum_range_succ' (fun q ↦ (-1 : K) ^ q * 1 / v ^ (n + 2 - q))]
      simp only [pow_zero, Nat.sub_zero, Nat.succ_sub_succ_eq_sub, pow_succ, mul_neg, mul_one,
        neg_div, sum_neg_distrib]; ring
    · rcases b with _ | b
      · obtain rfl : a = n := by omega
        have hrec := ih a 0 (by omega)
        simp only [zero_add, add_zero, pow_one, range_one, sum_singleton, Nat.choose_zero_right,
          Nat.cast_one, pow_zero, Nat.sub_zero, Nat.choose_self] at hrec ⊢
        have hsplit : 1 / (u ^ (a + 2) * v) = 1 / (u ^ (a + 1) * v) - 1 / u ^ (a + 2) := by
          (conv_lhs => rw [← huv]); field_simp; ring
        rw [hsplit, hrec, sum_range_succ' (fun p ↦ (-1 : K) * 1 / u ^ (a + 2 - p))]
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; ring
      · have hsplit : 1 / (u ^ (a + 2) * v ^ (b + 2)) =
            1 / (u ^ (a + 1) * v ^ (b + 2)) - 1 / (u ^ (a + 2) * v ^ (b + 1)) := by
          (conv_lhs => rw [← huv]); field_simp; ring
        rw [hsplit, ih a (b + 1) (by omega), ih (a + 1) b (by omega),
          sum_range_succ' (fun p ↦ (-1 : K) ^ (b + 1) * ((p + b).choose b : K) / u ^ (a + 2 - p)),
          sum_range_succ' (fun q ↦ (-1 : K) ^ q * ((a + q).choose a : K) / v ^ (b + 2 - q)),
          sum_range_succ' (fun p ↦ (-1 : K) ^ (b + 2) * ((p + (b + 1)).choose (b + 1) : K) /
            u ^ (a + 2 - p)),
          sum_range_succ' (fun q ↦ (-1 : K) ^ q * ((a + 1 + q).choose (a + 1) : K) /
            v ^ (b + 2 - q))]
        simp only [zero_add, add_zero, Nat.choose_self, Nat.cast_one, Nat.sub_zero,
          Nat.succ_sub_succ_eq_sub, pow_zero]
        have hu_sum : (∑ p ∈ range (a + 1), (-1 : K) ^ (b + 2) *
              ((p + (b + 1)).choose (b + 1) : K) / u ^ (a + 1 - p)) -
            (∑ p ∈ range (a + 1), (-1 : K) ^ (b + 1) * ((p + 1 + b).choose b : K) /
              u ^ (a + 1 - p)) =
            ∑ p ∈ range (a + 1), (-1 : K) ^ (b + 2) *
              ((p + 1 + (b + 1)).choose (b + 1) : K) / u ^ (a + 1 - p) := by
          rw [← sum_sub_distrib]; refine sum_congr rfl fun p _ ↦ ?_
          have hch : (p + 1 + (b + 1)).choose (b + 1) =
              (p + b + 1).choose (b + 1) + (p + b + 1).choose b := by
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
              Nat.choose_succ_succ (p + b + 1) b
          have h1 : p + (b + 1) = p + b + 1 := by omega
          have h2 : p + 1 + b = p + b + 1 := by omega
          rw [h1, h2, hch, Nat.cast_add, pow_succ (-1 : K) (b + 1)]; ring
        have hv_sum : (∑ q ∈ range (b + 1), (-1 : K) ^ (q + 1) * ((a + (q + 1)).choose a : K) /
              v ^ (b + 1 - q)) -
            (∑ q ∈ range (b + 1), (-1 : K) ^ q * ((a + 1 + q).choose (a + 1) : K) /
              v ^ (b + 1 - q)) =
            ∑ q ∈ range (b + 1), (-1 : K) ^ (q + 1) * ((a + 1 + (q + 1)).choose (a + 1) : K) /
              v ^ (b + 1 - q) := by
          rw [← sum_sub_distrib]; refine sum_congr rfl fun q _ ↦ ?_
          have hch : (a + 1 + (q + 1)).choose (a + 1) =
              (a + q + 1).choose (a + 1) + (a + q + 1).choose a := by
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
              Nat.choose_succ_succ (a + q + 1) a
          have h1 : a + (q + 1) = a + q + 1 := by omega
          have h2 : a + 1 + q = a + q + 1 := by omega
          rw [h1, h2, hch, Nat.cast_add, pow_succ (-1 : K) q]; ring
        linear_combination hu_sum + hv_sum

/-- For a field $K$, nonzero $u, v \in K$ satisfying $u - v = 1$, and $r, s \ge 1$,
$\frac{1}{u^r v^s} = \sum_{j=1}^r (-1)^s \binom{r + s - 1 - j}{s - 1} \frac{1}{u^j} +
\sum_{i=1}^s (-1)^{s - i} \binom{r + s - 1 - i}{r - 1} \frac{1}{v^i}$. -/
theorem one_div_pow_mul_pow_eq_of_sub_eq_one {K : Type*} [Field K] {u v : K}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u - v = 1) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    1 / (u ^ r * v ^ s) =
      (∑ j ∈ Icc 1 r, (-1 : K) ^ s * ((r + s - 1 - j).choose (s - 1) : K) / u ^ j) +
        ∑ i ∈ Icc 1 s, (-1 : K) ^ (s - i) * ((r + s - 1 - i).choose (r - 1) : K) / v ^ i := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hr; obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [one_div_pow_mul_pow_succ_eq_of_sub_eq_one hu hv huv (a + b) a b rfl]; congr 1
  · refine sum_bij (fun p _ ↦ a + 1 - p)
      (fun p hp ↦ by rw [mem_range] at hp; rw [mem_Icc]; omega)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by rw [mem_range] at hp₁ hp₂; omega)
      (fun j hj ↦ by rw [mem_Icc] at hj; exact ⟨a + 1 - j, mem_range.mpr (by omega), by omega⟩)
      fun p hp ↦ ?_
    rw [mem_range] at hp; have hsub : a + 1 + (b + 1) - 1 - (a + 1 - p) = p + b := by omega
    simp only [hsub, Nat.add_sub_cancel]
  · refine sum_bij (fun q _ ↦ b + 1 - q)
      (fun q hq ↦ by rw [mem_range] at hq; rw [mem_Icc]; omega)
      (fun q₁ hq₁ q₂ hq₂ heq ↦ by rw [mem_range] at hq₁ hq₂; omega)
      (fun i hi ↦ by rw [mem_Icc] at hi; exact ⟨b + 1 - i, mem_range.mpr (by omega), by omega⟩)
      fun q hq ↦ ?_
    rw [mem_range] at hq; have h1 : b + 1 - (b + 1 - q) = q := by omega
    have h2 : a + 1 + (b + 1) - 1 - (b + 1 - q) = a + q := by omega
    simp only [h1, h2, Nat.add_sub_cancel]

/-- Partial fractions for $\frac{1}{x^r (2x - 1)^s}$ ($x \neq 0$, $2x - 1 \neq 0$, $r, s \ge 1$). -/
theorem one_div_pow_mul_two_mul_sub_one_pow {x : ℝ} (hx : x ≠ 0) (h2x : 2 * x - 1 ≠ 0)
    {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    1 / (x ^ r * (2 * x - 1) ^ s) =
      (-1 : ℝ) ^ (s - 1) * (2 : ℝ) ^ (r - 1) * ((r + s - 2).choose (r - 1) : ℝ) *
        (1 / (x * (2 * x - 1))) +
      (∑ j ∈ Icc 2 r, (-1 : ℝ) ^ s * (2 : ℝ) ^ (r - j) * ((r + s - 1 - j).choose (s - 1) : ℝ) *
        (1 / x ^ j)) +
      ∑ i ∈ Icc 2 s, (-1 : ℝ) ^ (s - i) * (2 : ℝ) ^ r * ((r + s - 1 - i).choose (r - 1) : ℝ) *
        (1 / (2 * x - 1) ^ i) := by
  have hscale : 1 / (x ^ r * (2 * x - 1) ^ s) =
      (2 : ℝ) ^ r * (1 / ((2 * x) ^ r * (2 * x - 1) ^ s)) := by rw [mul_pow]; field_simp
  rw [hscale, one_div_pow_mul_pow_eq_of_sub_eq_one (mul_ne_zero two_ne_zero hx) h2x (by ring)
    hr hs, mul_add, mul_sum, mul_sum]
  have hIr : Icc 1 r = insert 1 (Icc 2 r) := by ext j; simp only [mem_Icc, mem_insert]; omega
  have hIs : Icc 1 s = insert 1 (Icc 2 s) := by ext i; simp only [mem_Icc, mem_insert]; omega
  rw [hIr, sum_insert (by simp), hIs, sum_insert (by simp)]
  have hu_tail : (∑ j ∈ Icc 2 r, (2 : ℝ) ^ r *
        ((-1 : ℝ) ^ s * ((r + s - 1 - j).choose (s - 1) : ℝ) / (2 * x) ^ j)) =
      ∑ j ∈ Icc 2 r, (-1 : ℝ) ^ s * (2 : ℝ) ^ (r - j) *
        ((r + s - 1 - j).choose (s - 1) : ℝ) * (1 / x ^ j) :=
    sum_congr rfl fun j hj ↦ by
      have hpow2 : (2 : ℝ) ^ r = (2 : ℝ) ^ (r - j) * (2 : ℝ) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel (mem_Icc.mp hj).2]
      rw [mul_pow, hpow2]; field_simp
  have hv_tail : (∑ i ∈ Icc 2 s, (2 : ℝ) ^ r *
        ((-1 : ℝ) ^ (s - i) * ((r + s - 1 - i).choose (r - 1) : ℝ) / (2 * x - 1) ^ i)) =
      ∑ i ∈ Icc 2 s, (-1 : ℝ) ^ (s - i) * (2 : ℝ) ^ r *
        ((r + s - 1 - i).choose (r - 1) : ℝ) * (1 / (2 * x - 1) ^ i) :=
    sum_congr rfl fun i _ ↦ by ring
  rw [hu_tail, hv_tail]
  have hpow_r : (2 : ℝ) ^ r = (2 : ℝ) ^ (r - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ]
  have hpow_s : (-1 : ℝ) ^ s = -((-1 : ℝ) ^ (s - 1)) := by
    (conv_lhs => rw [← Nat.sub_add_cancel hs, pow_succ]); ring
  have hsub1 : r + s - 1 - 1 = r + s - 2 := by omega
  have hsum1 : r + s - 2 = (r - 1) + (s - 1) := by omega
  have hch_symm : (r + s - 2).choose (s - 1) = (r + s - 2).choose (r - 1) := by
    rw [hsum1, Nat.choose_symm_add]
  have hhead :
      (2 : ℝ) ^ r * ((-1 : ℝ) ^ s * ((r + s - 1 - 1).choose (s - 1) : ℝ) / (2 * x) ^ 1) +
        (2 : ℝ) ^ r *
          ((-1 : ℝ) ^ (s - 1) * ((r + s - 1 - 1).choose (r - 1) : ℝ) / (2 * x - 1) ^ 1) =
      (-1 : ℝ) ^ (s - 1) * (2 : ℝ) ^ (r - 1) * ((r + s - 2).choose (r - 1) : ℝ) *
        (1 / (x * (2 * x - 1))) := by
    rw [hsub1, hch_symm, hpow_r, hpow_s, pow_one, pow_one]; field_simp; ring
  linear_combination hhead

/-- Closed-form `HasSum` of $\sum_{k=0}^\infty ((k + 1)^r (2k + 1)^s)^{-1}$ ($r, s \ge 1$). -/
theorem hasSum_one_div_pow_mul_two_mul_add_one_pow {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    HasSum (fun k : ℕ ↦ 1 / (((k : ℝ) + 1) ^ r * (2 * (k : ℝ) + 1) ^ s))
      ((-1 : ℝ) ^ (s - 1) * (2 : ℝ) ^ r * ((r + s - 2).choose (r - 1) : ℝ) * Real.log 2 +
        (∑ j ∈ Icc 2 r, (-1 : ℝ) ^ s * (2 : ℝ) ^ (r - j) *
          ((r + s - 1 - j).choose (s - 1) : ℝ) * (riemannZeta (j : ℂ)).re) +
        ∑ i ∈ Icc 2 s, (-1 : ℝ) ^ (s - i) * (2 : ℝ) ^ r *
          ((r + s - 1 - i).choose (r - 1) : ℝ) * (1 - 1 / (2 : ℝ) ^ i) *
          (riemannZeta (i : ℂ)).re) := by
  have hlog : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ (s - 1) * (2 : ℝ) ^ (r - 1) *
        ((r + s - 2).choose (r - 1) : ℝ) * (1 / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1))))
      ((-1 : ℝ) ^ (s - 1) * (2 : ℝ) ^ r * ((r + s - 2).choose (r - 1) : ℝ) * Real.log 2) := by
    have hpow_r : (2 : ℝ) ^ r = (2 : ℝ) ^ (r - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ]
    convert hasSum_one_div_nat_add_one_mul_two_mul_add_one.mul_left
      ((-1 : ℝ) ^ (s - 1) * (2 : ℝ) ^ (r - 1) * ((r + s - 2).choose (r - 1) : ℝ)) using 1
    rw [hpow_r]; ring
  have hzeta := hasSum_sum (s := Icc 2 r) fun j hj ↦
    (hasSum_one_div_nat_add_one_pow (mem_Icc.mp hj).1).mul_left
      ((-1 : ℝ) ^ s * (2 : ℝ) ^ (r - j) * ((r + s - 1 - j).choose (s - 1) : ℝ))
  have hodd : HasSum (fun k : ℕ ↦ ∑ i ∈ Icc 2 s, (-1 : ℝ) ^ (s - i) * (2 : ℝ) ^ r *
        ((r + s - 1 - i).choose (r - 1) : ℝ) * (1 / (2 * (k : ℝ) + 1) ^ i))
      (∑ i ∈ Icc 2 s, (-1 : ℝ) ^ (s - i) * (2 : ℝ) ^ r * ((r + s - 1 - i).choose (r - 1) : ℝ) *
        (1 - 1 / (2 : ℝ) ^ i) * (riemannZeta (i : ℂ)).re) :=
    hasSum_sum fun i hi ↦ by
      simpa [mul_assoc] using (hasSum_one_div_two_mul_add_one_pow (mem_Icc.mp hi).1).mul_left
        ((-1 : ℝ) ^ (s - i) * (2 : ℝ) ^ r * ((r + s - 1 - i).choose (r - 1) : ℝ))
  refine ((hlog.add hzeta).add hodd).congr_fun fun k ↦ ?_
  have h2k : 2 * ((k : ℝ) + 1) - 1 = 2 * (k : ℝ) + 1 := by ring
  simpa [h2k] using one_div_pow_mul_two_mul_sub_one_pow (x := (k : ℝ) + 1)
    (by positivity) (by rw [h2k]; positivity) hr hs

/-- For $r, s \ge 1$, $\sum_{k=0}^\infty \frac{1}{(k + 1)^r (2k + 1)^s}$ is summable. -/
theorem summable_one_div_pow_mul_two_mul_add_one_pow {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    Summable (fun k : ℕ ↦ 1 / (((k : ℝ) + 1) ^ r * (2 * (k : ℝ) + 1) ^ s)) :=
  (hasSum_one_div_pow_mul_two_mul_add_one_pow hr hs).summable

/-- Closed-form `tsum` of $\sum_{k=0}^\infty \frac{1}{(k + 1)^r (2k + 1)^s}$ for $r, s \ge 1$. -/
theorem tsum_one_div_pow_mul_two_mul_add_one_pow {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (∑' k : ℕ, 1 / (((k : ℝ) + 1) ^ r * (2 * (k : ℝ) + 1) ^ s)) =
      (-1 : ℝ) ^ (s - 1) * (2 : ℝ) ^ r * ((r + s - 2).choose (r - 1) : ℝ) * Real.log 2 +
        (∑ j ∈ Icc 2 r, (-1 : ℝ) ^ s * (2 : ℝ) ^ (r - j) *
          ((r + s - 1 - j).choose (s - 1) : ℝ) * (riemannZeta (j : ℂ)).re) +
        ∑ i ∈ Icc 2 s, (-1 : ℝ) ^ (s - i) * (2 : ℝ) ^ r *
          ((r + s - 1 - i).choose (r - 1) : ℝ) * (1 - 1 / (2 : ℝ) ^ i) *
          (riemannZeta (i : ℂ)).re :=
  (hasSum_one_div_pow_mul_two_mul_add_one_pow hr hs).tsum_eq

/-- For $r \ge 1$, $\sum_{k=0}^\infty \frac{1}{(k + 1)^r (2k + 1)} = 2^r \log 2 -
\sum_{j=2}^r 2^{r - j} \mathrm{Re}\,\zeta(j)$. -/
theorem tsum_one_div_pow_mul_two_mul_add_one {r : ℕ} (hr : 1 ≤ r) :
    (∑' k : ℕ, 1 / (((k : ℝ) + 1) ^ r * (2 * (k : ℝ) + 1))) =
      (2 : ℝ) ^ r * Real.log 2 - ∑ j ∈ Icc 2 r, (2 : ℝ) ^ (r - j) * (riemannZeta (j : ℂ)).re := by
  have h := tsum_one_div_pow_mul_two_mul_add_one_pow hr (le_refl 1)
  have hsub : r + 1 - 2 = r - 1 := by omega
  simp only [pow_one, Nat.sub_self, pow_zero, one_mul, hsub, Nat.choose_self, Nat.cast_one,
    Icc_eq_empty (by decide : ¬ 2 ≤ 1), sum_empty, add_zero, Nat.choose_zero_right, mul_one] at h
  rw [h, sub_eq_add_neg, ← sum_neg_distrib]; exact congrArg _ (sum_congr rfl fun j _ ↦ by ring)

/-- For $s \ge 1$, $\sum_{k=0}^\infty \frac{1}{(k + 1)(2k + 1)^s} = (-1)^{s - 1} 2 \log 2 +
\sum_{i=2}^s (-1)^{s - i} 2 (1 - 2^{-i}) \mathrm{Re}\,\zeta(i)$. -/
theorem tsum_one_div_nat_add_one_mul_two_mul_add_one_pow {s : ℕ} (hs : 1 ≤ s) :
    (∑' k : ℕ, 1 / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1) ^ s)) =
      (-1 : ℝ) ^ (s - 1) * 2 * Real.log 2 +
        ∑ i ∈ Icc 2 s,
          (-1 : ℝ) ^ (s - i) * 2 * (1 - 1 / (2 : ℝ) ^ i) * (riemannZeta (i : ℂ)).re := by
  have h := tsum_one_div_pow_mul_two_mul_add_one_pow (le_refl 1) hs
  have hsub : 1 + s - 2 = s - 1 := by omega
  simpa [pow_one, hsub, Icc_eq_empty (by decide : ¬ 2 ≤ 1)] using h

/-- Series $\sum_{k=0}^\infty ((k + 1)^2 (2k + 1)^2)^{-1} = 4 \mathrm{Re}\,\zeta(2) - 8 \log 2$. -/
theorem tsum_one_div_sq_mul_two_mul_add_one_sq :
    (∑' k : ℕ, 1 / (((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1) ^ 2)) =
      4 * (riemannZeta 2).re - 8 * Real.log 2 := by
  rw [tsum_one_div_pow_mul_two_mul_add_one_pow (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)]
  simp only [Icc_self, sum_singleton]; norm_num [Nat.choose]; ring

end MixedReciprocalPartialFractions

section StuffleIdentities
open Finset

/-- Finite triangular exchange: $(\sum_{j < N} a_j)(\sum_{k < N} b_k) =
\sum_{k < N} b_k \sum_{j \le k} a_j + \sum_{k < N} a_k \sum_{j < k} b_j$. -/
theorem sum_mul_sum_range_eq {R : Type*} [CommSemiring R] (a b : ℕ → R) (N : ℕ) :
    (∑ j ∈ range N, a j) * (∑ k ∈ range N, b k) =
      (∑ k ∈ range N, b k * ∑ j ∈ range (k + 1), a j) +
        ∑ k ∈ range N, a k * ∑ j ∈ range k, b j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ a N, sum_range_succ b N, add_mul, mul_add, mul_add, ih,
      sum_range_succ (fun k ↦ b k * ∑ j ∈ range (k + 1), a j) N,
      sum_range_succ (fun k ↦ a k * ∑ j ∈ range k, b j) N, sum_range_succ a N]; ring

/-- Symmetric finite stuffle: $\sum_{k < N} b_k \sum_{j \le k} a_j +
\sum_{k < N} a_k \sum_{j \le k} b_j =
(\sum_{j < N} a_j)(\sum_{k < N} b_k) + \sum_{k < N} a_k b_k$. -/
theorem sum_stuffle_range_eq {R : Type*} [CommSemiring R] (a b : ℕ → R) (N : ℕ) :
    (∑ k ∈ range N, b k * ∑ j ∈ range (k + 1), a j) +
        (∑ k ∈ range N, a k * ∑ j ∈ range (k + 1), b j) =
      (∑ j ∈ range N, a j) * (∑ k ∈ range N, b k) + ∑ k ∈ range N, a k * b k := by
  have hsplit : (∑ k ∈ range N, a k * ∑ j ∈ range (k + 1), b j) =
      (∑ k ∈ range N, a k * ∑ j ∈ range k, b j) + ∑ k ∈ range N, a k * b k := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun k _ ↦ by rw [sum_range_succ, mul_add]
  rw [hsplit, ← add_assoc, ← sum_mul_sum_range_eq]

private lemma sum_Icc_one_eq_sum_range {R : Type*} [AddCommMonoid R] (f : ℕ → R) (N : ℕ) :
    (∑ k ∈ Icc 1 N, f k) = ∑ k ∈ range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_Icc_succ_top (Nat.succ_pos N), ih, sum_range_succ]

/-- For $N \in \mathbb{N}$ and $r, s \in \mathbb{R}$,
$\sum_{k=1}^N h_{k,r} k^{-s} + \sum_{k=1}^N H_{k-1,s} (2k - 1)^{-r} = h_{N,r} H_{N,s}$. -/
theorem sum_oddHarmonic_mul_rpow_add_genHarmonic (N : ℕ) (r s : ℝ) :
    (∑ k ∈ Icc 1 N, oddHarmonic k r * (k : ℝ) ^ (-s)) +
        (∑ k ∈ Icc 1 N, genHarmonic (k - 1) s * (2 * (k : ℝ) - 1) ^ (-r)) =
      oddHarmonic N r * genHarmonic N s := by
  rw [sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range, oddHarmonic_eq_sum_range N r,
    genHarmonic_eq_sum_range N s,
    sum_mul_sum_range_eq (fun j ↦ (2 * (j : ℝ) + 1) ^ (-r)) (fun k ↦ ((k : ℝ) + 1) ^ (-s)) N]
  refine congrArg₂ (· + ·) (sum_congr rfl fun k _ ↦ ?_) (sum_congr rfl fun k _ ↦ ?_)
  · rw [oddHarmonic_eq_sum_range (k + 1) r, Nat.cast_add, Nat.cast_one, mul_comm]
  · have h2k : 2 * ((k + 1 : ℕ) : ℝ) - 1 = 2 * (k : ℝ) + 1 := by push_cast; ring
    rw [Nat.add_sub_cancel, genHarmonic_eq_sum_range k s, h2k, mul_comm]

/-- For $N, r, s \in \mathbb{N}$,
$\sum_{k=1}^N \frac{h_{k,r}}{k^s} + \sum_{k=1}^N \frac{H_{k-1,s}}{(2k - 1)^r} = h_{N,r} H_{N,s}$. -/
theorem sum_oddHarmonic_div_pow_add_genHarmonic (N r s : ℕ) :
    (∑ k ∈ Icc 1 N, oddHarmonic k (r : ℝ) / (k : ℝ) ^ s) +
        (∑ k ∈ Icc 1 N, genHarmonic (k - 1) (s : ℝ) / (2 * (k : ℝ) - 1) ^ r) =
      oddHarmonic N (r : ℝ) * genHarmonic N (s : ℝ) := by
  rw [← sum_oddHarmonic_mul_rpow_add_genHarmonic N (r : ℝ) (s : ℝ)]
  refine congrArg₂ (· + ·) (sum_congr rfl fun k _ ↦ ?_) (sum_congr rfl fun k hk ↦ ?_)
  · rw [Real.rpow_neg (Nat.cast_nonneg k), Real.rpow_natCast, div_eq_mul_inv]
  · have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (mem_Icc.mp hk).1
    rw [Real.rpow_neg (by linarith), Real.rpow_natCast, div_eq_mul_inv]

/-- Identity $\sum_{k=1}^N h_{k,1}/k + \sum_{k=1}^N H_{k-1,1}/(2k - 1) = h_{N,1} H_{N,1}$. -/
theorem sum_oddHarmonic_div_add_genHarmonic (N : ℕ) :
    (∑ k ∈ Icc 1 N, oddHarmonic k 1 / (k : ℝ)) +
        (∑ k ∈ Icc 1 N, genHarmonic (k - 1) 1 / (2 * (k : ℝ) - 1)) =
      oddHarmonic N 1 * genHarmonic N 1 := by
  simpa using sum_oddHarmonic_div_pow_add_genHarmonic N 1 1

/-- Pure odd finite stuffle: $\sum_{k=1}^N h_{k,r} (2k - 1)^{-s} +
\sum_{k=1}^N h_{k,s} (2k - 1)^{-r} = h_{N,r} h_{N,s} + h_{N,r+s}$. -/
theorem sum_oddHarmonic_stuffle_rpow (N : ℕ) (r s : ℝ) :
    (∑ k ∈ Icc 1 N, oddHarmonic k r * (2 * (k : ℝ) - 1) ^ (-s)) +
        (∑ k ∈ Icc 1 N, oddHarmonic k s * (2 * (k : ℝ) - 1) ^ (-r)) =
      oddHarmonic N r * oddHarmonic N s + oddHarmonic N (r + s) := by
  have hst := sum_stuffle_range_eq (fun j ↦ (2 * (j : ℝ) + 1) ^ (-r))
    (fun k ↦ (2 * (k : ℝ) + 1) ^ (-s)) N
  simp_rw [← oddHarmonic_eq_sum_range] at hst
  rw [sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range, oddHarmonic_eq_sum_range N (r + s)]
  refine Eq.trans ?_ (hst.trans ?_)
  · have h2k (k : ℕ) : 2 * ((k + 1 : ℕ) : ℝ) - 1 = 2 * (k : ℝ) + 1 := by push_cast; ring
    refine congrArg₂ (· + ·) (sum_congr rfl fun k _ ↦ ?_) (sum_congr rfl fun k _ ↦ ?_) <;>
      rw [h2k, mul_comm]
  · exact congrArg _ (sum_congr rfl fun k _ ↦ by rw [← Real.rpow_add (by positivity), neg_add])

/-- Diagonal odd finite stuffle: $2 \sum_{k=1}^N h_{k,r} (2k - 1)^{-r} = h_{N,r}^2 + h_{N,2r}$. -/
theorem two_mul_sum_oddHarmonic_diag_rpow (N : ℕ) (r : ℝ) :
    2 * (∑ k ∈ Icc 1 N, oddHarmonic k r * (2 * (k : ℝ) - 1) ^ (-r)) =
      oddHarmonic N r ^ 2 + oddHarmonic N (2 * r) := by
  have h := sum_oddHarmonic_stuffle_rpow N r r; rw [← two_mul, ← sq, ← two_mul] at h; exact h

/-- Classical finite stuffle: $\sum_{k=1}^N H_{k,r} k^{-s} + \sum_{k=1}^N H_{k,s} k^{-r} =
H_{N,r} H_{N,s} + H_{N,r+s}$. -/
theorem sum_genHarmonic_stuffle_rpow (N : ℕ) (r s : ℝ) :
    (∑ k ∈ Icc 1 N, genHarmonic k r * (k : ℝ) ^ (-s)) +
        (∑ k ∈ Icc 1 N, genHarmonic k s * (k : ℝ) ^ (-r)) =
      genHarmonic N r * genHarmonic N s + genHarmonic N (r + s) := by
  have hst := sum_stuffle_range_eq (fun j ↦ ((j : ℝ) + 1) ^ (-r))
    (fun k ↦ ((k : ℝ) + 1) ^ (-s)) N
  simp_rw [← genHarmonic_eq_sum_range] at hst
  rw [sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range, genHarmonic_eq_sum_range N (r + s)]
  refine Eq.trans ?_ (hst.trans ?_)
  · refine congrArg₂ (· + ·) (sum_congr rfl fun k _ ↦ ?_) (sum_congr rfl fun k _ ↦ ?_) <;>
      rw [Nat.cast_add, Nat.cast_one, mul_comm]
  · exact congrArg _ (sum_congr rfl fun k _ ↦ by rw [← Real.rpow_add (by positivity), neg_add])

/-- Mixed finite stuffle: $\sum_{k=1}^N h_{k,r} k^{-s} + \sum_{k=1}^N H_{k,s} (2k - 1)^{-r} =
h_{N,r} H_{N,s} + \sum_{k=1}^N k^{-s} (2k - 1)^{-r}$. -/
theorem sum_oddHarmonic_add_sum_genHarmonic_rpow (N : ℕ) (r s : ℝ) :
    (∑ k ∈ Icc 1 N, oddHarmonic k r * (k : ℝ) ^ (-s)) +
        (∑ k ∈ Icc 1 N, genHarmonic k s * (2 * (k : ℝ) - 1) ^ (-r)) =
      oddHarmonic N r * genHarmonic N s +
        ∑ k ∈ Icc 1 N, (k : ℝ) ^ (-s) * (2 * (k : ℝ) - 1) ^ (-r) := by
  have hst := sum_stuffle_range_eq (fun j ↦ (2 * (j : ℝ) + 1) ^ (-r))
    (fun k ↦ ((k : ℝ) + 1) ^ (-s)) N
  simp_rw [← oddHarmonic_eq_sum_range, ← genHarmonic_eq_sum_range] at hst
  rw [sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range]
  have h2k (k : ℕ) : 2 * ((k + 1 : ℕ) : ℝ) - 1 = 2 * (k : ℝ) + 1 := by push_cast; ring
  refine Eq.trans ?_ (hst.trans ?_)
  · exact congrArg₂ (· + ·) (sum_congr rfl fun k _ ↦ by rw [Nat.cast_add, Nat.cast_one, mul_comm])
      (sum_congr rfl fun k _ ↦ by rw [h2k, mul_comm])
  · exact congrArg _ (sum_congr rfl fun k _ ↦ by rw [h2k, Nat.cast_add, Nat.cast_one, mul_comm])

/-- Summability of $k \mapsto b_k \sum_{j=0}^k a_j$ for summable $a, b$. -/
theorem summable_mul_sum_range_le {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b) :
    Summable (fun k : ℕ ↦ b k * ∑ j ∈ range (k + 1), a j) := by
  refine Summable.of_norm_bounded (hb.abs.mul_right (∑' j : ℕ, |a j|)) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (b k))
  exact (abs_sum_le_sum_abs _ _).trans (ha.abs.sum_le_tsum (range (k + 1)) fun _ _ ↦ abs_nonneg _)

/-- Summability of $k \mapsto a_k \sum_{j < k} b_j$ for summable $a, b$. -/
theorem summable_mul_sum_range_lt {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b) :
    Summable (fun k : ℕ ↦ a k * ∑ j ∈ range k, b j) := by
  refine Summable.of_norm_bounded (ha.abs.mul_right (∑' j : ℕ, |b j|)) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (a k))
  exact (abs_sum_le_sum_abs _ _).trans (hb.abs.sum_le_tsum (range k) fun _ _ ↦ abs_nonneg _)

private lemma summable_mul_of_summable {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b) :
    Summable (fun k : ℕ ↦ a k * b k) := by
  refine Summable.of_norm_bounded (hb.abs.mul_left (∑' j : ℕ, |a j|)) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg (b k))
  simpa using ha.abs.sum_le_tsum {k} fun _ _ ↦ abs_nonneg _

/-- Infinite triangular exchange: $\sum_{k=0}^\infty b_k \sum_{j=0}^k a_j +
\sum_{k=0}^\infty a_k \sum_{j=0}^{k-1} b_j = (\sum_{j=0}^\infty a_j)(\sum_{k=0}^\infty b_k)$. -/
theorem tsum_mul_sum_range_eq_mul_tsum {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b) :
    (∑' k : ℕ, b k * ∑ j ∈ range (k + 1), a j) + (∑' k : ℕ, a k * ∑ j ∈ range k, b j) =
      (∑' j : ℕ, a j) * (∑' k : ℕ, b k) := by
  have hadd := (summable_mul_sum_range_le ha hb).hasSum.tendsto_sum_nat.add
    (summable_mul_sum_range_lt ha hb).hasSum.tendsto_sum_nat
  have hprod := ha.hasSum.tendsto_sum_nat.mul hb.hasSum.tendsto_sum_nat
  have heq : (fun N : ℕ ↦ (∑ k ∈ range N, b k * ∑ j ∈ range (k + 1), a j) +
      ∑ k ∈ range N, a k * ∑ j ∈ range k, b j) =
      fun N : ℕ ↦ (∑ j ∈ range N, a j) * (∑ k ∈ range N, b k) :=
    funext fun N ↦ (sum_mul_sum_range_eq a b N).symm
  exact tendsto_nhds_unique hadd (heq ▸ hprod)

/-- Symmetric infinite stuffle: $\sum_{k=0}^\infty b_k \sum_{j=0}^k a_j +
\sum_{k=0}^\infty a_k \sum_{j=0}^k b_j =
(\sum_{j=0}^\infty a_j)(\sum_{k=0}^\infty b_k) + \sum_{k=0}^\infty a_k b_k$. -/
theorem tsum_stuffle_eq {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b) :
    (∑' k : ℕ, b k * ∑ j ∈ range (k + 1), a j) + (∑' k : ℕ, a k * ∑ j ∈ range (k + 1), b j) =
      (∑' j : ℕ, a j) * (∑' k : ℕ, b k) + ∑' k : ℕ, a k * b k := by
  have hsplit : (∑' k : ℕ, a k * ∑ j ∈ range (k + 1), b j) =
      (∑' k : ℕ, a k * ∑ j ∈ range k, b j) + ∑' k : ℕ, a k * b k := by
    rw [← (summable_mul_sum_range_lt ha hb).tsum_add (summable_mul_of_summable ha hb)]
    exact tsum_congr fun k ↦ by rw [sum_range_succ, mul_add]
  rw [hsplit, ← add_assoc, tsum_mul_sum_range_eq_mul_tsum ha hb]

/-- Classical infinite stuffle ($r, s \ge 2$): $\sum_{k=0}^\infty \frac{H_{k+1,r}}{(k + 1)^s} +
\sum_{k=0}^\infty \frac{H_{k+1,s}}{(k + 1)^r} =
\mathrm{Re}\,\zeta(r)\,\mathrm{Re}\,\zeta(s) + \mathrm{Re}\,\zeta(r + s)$. -/
theorem tsum_genHarmonic_stuffle {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    (∑' k : ℕ, genHarmonic (k + 1) (r : ℝ) / ((k : ℝ) + 1) ^ s) +
        (∑' k : ℕ, genHarmonic (k + 1) (s : ℝ) / ((k : ℝ) + 1) ^ r) =
      (riemannZeta (r : ℂ)).re * (riemannZeta (s : ℂ)).re +
        (riemannZeta (((r + s : ℕ) : ℂ))).re := by
  have hst := tsum_stuffle_eq (summable_one_div_nat_add_one_pow hr)
    (summable_one_div_nat_add_one_pow hs)
  simp_rw [← genHarmonic_natCast_eq_sum_range, one_div_mul_eq_div] at hst
  rw [tsum_one_div_nat_add_one_pow hr, tsum_one_div_nat_add_one_pow hs] at hst
  rw [hst, ← tsum_one_div_nat_add_one_pow (by omega : 2 ≤ r + s)]
  exact congrArg _ (tsum_congr fun k ↦ by rw [div_div, mul_comm, ← pow_add])

/-- Odd infinite stuffle ($r, s \ge 2$): $\sum_{k=0}^\infty \frac{h_{k+1,r}}{(2k + 1)^s} +
\sum_{k=0}^\infty \frac{h_{k+1,s}}{(2k + 1)^r} =
(1 - 2^{-r})\mathrm{Re}\,\zeta(r) \cdot (1 - 2^{-s})\mathrm{Re}\,\zeta(s) +
(1 - 2^{-(r+s)})\mathrm{Re}\,\zeta(r + s)$. -/
theorem tsum_oddHarmonic_stuffle {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    (∑' k : ℕ, oddHarmonic (k + 1) (r : ℝ) / (2 * (k : ℝ) + 1) ^ s) +
        (∑' k : ℕ, oddHarmonic (k + 1) (s : ℝ) / (2 * (k : ℝ) + 1) ^ r) =
      (1 - 1 / (2 : ℝ) ^ r) * (riemannZeta (r : ℂ)).re *
          ((1 - 1 / (2 : ℝ) ^ s) * (riemannZeta (s : ℂ)).re) +
        (1 - 1 / (2 : ℝ) ^ (r + s)) * (riemannZeta (((r + s : ℕ) : ℂ))).re := by
  have hst := tsum_stuffle_eq (summable_one_div_two_mul_add_one_pow hr)
    (summable_one_div_two_mul_add_one_pow hs)
  simp_rw [← oddHarmonic_natCast_eq_sum_range, one_div_mul_eq_div] at hst
  rw [tsum_one_div_two_mul_add_one_pow hr, tsum_one_div_two_mul_add_one_pow hs] at hst
  rw [hst, ← tsum_one_div_two_mul_add_one_pow (by omega : 2 ≤ r + s)]
  exact congrArg _ (tsum_congr fun k ↦ by rw [div_div, mul_comm, ← pow_add])

/-- Mixed infinite stuffle ($r, s \ge 2$): $\sum_{k=0}^\infty \frac{h_{k+1,s}}{(k + 1)^r} +
\sum_{k=0}^\infty \frac{H_{k+1,r}}{(2k + 1)^s} =
(1 - 2^{-s})\mathrm{Re}\,\zeta(s)\,\mathrm{Re}\,\zeta(r) +
\sum_{k=0}^\infty \frac{1}{(k + 1)^r (2k + 1)^s}$. -/
theorem tsum_oddHarmonic_add_tsum_genHarmonic_odd_pow {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    (∑' k : ℕ, oddHarmonic (k + 1) (s : ℝ) / ((k : ℝ) + 1) ^ r) +
        (∑' k : ℕ, genHarmonic (k + 1) (r : ℝ) / (2 * (k : ℝ) + 1) ^ s) =
      (1 - 1 / (2 : ℝ) ^ s) * (riemannZeta (s : ℂ)).re * (riemannZeta (r : ℂ)).re +
        ∑' k : ℕ, 1 / (((k : ℝ) + 1) ^ r * (2 * (k : ℝ) + 1) ^ s) := by
  have hst := tsum_stuffle_eq (summable_one_div_two_mul_add_one_pow hs)
    (summable_one_div_nat_add_one_pow hr)
  simp_rw [← oddHarmonic_natCast_eq_sum_range, ← genHarmonic_natCast_eq_sum_range,
    one_div_mul_eq_div] at hst
  rw [tsum_one_div_two_mul_add_one_pow hs, tsum_one_div_nat_add_one_pow hr] at hst
  rw [hst]; exact congrArg _ (tsum_congr fun k ↦ by rw [div_div])

end StuffleIdentities

end Harmonic
