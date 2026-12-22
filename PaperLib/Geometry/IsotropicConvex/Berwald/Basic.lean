module

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.IsotropicConvex.BallBody
public import PaperLib.Geometry.IsotropicConvex.PConcave
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic

/-!
# Real Binomial Coefficients, Harmonic-Mean Inequality, and Ball-Body Monotonicity

This module develops three foundational components of convex-geometric analysis under standard Lean
axioms (upon which `PaperLib.Geometry.IsotropicConvex.Berwald.Inequality` and
`PaperLib.Geometry.IsotropicConvex.Berwald.FullRange` build continuous Berwald's inequality):

- **Real binomial extension (`Convex.realBinom`)**: $\binom{n + p}{n}$ defined via
  `Ring.choose ((n : ℝ) + p) n`, with product, Gamma, and Beta representations,
  positivity and monotonicity for $p > -1$, the asymptotic
  $\binom{n + q}{n}^{1/q} \to 1$ as $q \to \infty$,
  exact cone-moment integrals on $(0, 1)$ and $(0, m)$, and Zhang-type identities.
- **One-dimensional harmonic-mean integral inequality (`Convex.negPowerMean_lintegral_Ioi_le`,
  `Convex.negPowerMean_integral_Ioi_le`)**: the Borell--Brascamp--Lieb / BGVV 1D inequality for
  weighted negative power means
  $M_{-\gamma}^{(\lambda)}(r, s) = (\lambda r^{-\gamma} + (1 - \lambda) s^{-\gamma})^{-1/\gamma}$
  ($\gamma > 0$), proved via quantile transport and 1D monotone change of variables without
  requiring log-concavity or measurability of the target function.
- **Ball-body $L_{-1/p}$-concavity and moment monotonicity**: sharp $L_{-1/p}$-concavity of
  Keith Ball's ray integral $x \mapsto I_p(g, x)$ for log-concave $g$, normalized exponential
  crossing moment monotonicity on $(0, \infty)$, and Gamma-normalized inclusion monotonicity
  $\Gamma(q + 1)^{-1/q} K_q(g) \subseteq \Gamma(p + 1)^{-1/p} K_p(g)$.

## Main declarations

- **Part 1 (Real binomial coefficients)**: `Convex.realBinom`,
  `Convex.realBinom_eq_prod_div_factorial`, `Convex.realBinom_eq_gamma_div`, `Convex.realBinom_pos`,
  `Convex.tendsto_realBinom_rpow_inv_atTop`, `Convex.realBinom_mul_integral_cone`,
  `Convex.realBinom_mul_integral_Ioi_cone`, `Convex.realBinom_mul_integral_dual_cone`.
- **Part 2 (1D harmonic-mean integral inequality)**: `Convex.negPowerMean`,
  `Convex.negPowerMean_lintegral_Ioi_le`, `Convex.negPowerMean_integral_Ioi_le`.
- **Part 3 (Ball-body monotonicity for log-concave functions)**:
  `Convex.ballBodyIntegral_negPowerMean_le_of_logConcave`,
  `Convex.rpow_inv_gamma_integral_Ioi_le_of_logConcave`,
  `Convex.ballBodyIntegral_rpow_inv_gamma_le_of_logConcave`,
  `Convex.ballBody_norm_subset_of_logConcave`.

## References

* David Alonso-Gutiérrez, Eduardo Lucas, Javier Martín Goñi, *A discrete approach to Zhang's
  projection inequality*, arXiv:2509.14986 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace Convex

/-! ### Part 1: Real binomial coefficients $\binom{n + p}{n}$ -/

section RealBinom

/-- The real binomial extension $\binom{n + p}{n} = \mathrm{Ring.choose}((n : \mathbb{R}) + p,\, n)$
for $n \in \mathbb{N}$ and $p \in \mathbb{R}$. -/
noncomputable def realBinom (n : ℕ) (p : ℝ) : ℝ :=
  Ring.choose ((n : ℝ) + p) n

/-- Definitional unfolding of `Convex.realBinom`. -/
theorem realBinom_def (n : ℕ) (p : ℝ) :
    realBinom n p = Ring.choose ((n : ℝ) + p) n :=
  rfl

@[simp, grind =]
theorem realBinom_zero (p : ℝ) : realBinom 0 p = 1 := by
  simp [realBinom_def]

@[simp, grind =]
theorem realBinom_natCast (n k : ℕ) :
    realBinom n (k : ℝ) = (Nat.choose (n + k) n : ℝ) := by
  rw [realBinom_def, ← Nat.cast_add, Ring.choose_natCast]

@[simp, grind =]
theorem realBinom_zero_right (n : ℕ) : realBinom n 0 = 1 := by
  simpa using realBinom_natCast n 0

@[simp, grind =]
theorem realBinom_one (n : ℕ) : realBinom n 1 = (n : ℝ) + 1 := by
  simpa [Nat.cast_add] using realBinom_natCast n 1

/-- Special integer evaluation $\binom{(n - 1) + (n + 1)}{n - 1} = \binom{2n}{n - 1}$ for
$1 \le n$. -/
theorem realBinom_sub_one_add_one {n : ℕ} (hn : 1 ≤ n) :
    realBinom (n - 1) ((n : ℝ) + 1) = (Nat.choose (2 * n) (n - 1) : ℝ) := by
  have hcast : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast, realBinom_natCast, show (n - 1) + (n + 1) = 2 * n by omega]

/-- Binomial identity $\frac{1}{n}\binom{2n}{n - 1} = \frac{1}{n + 1}\binom{2n}{n}$ for
$1 \le n$. -/
theorem inv_mul_choose_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ)⁻¹ * (Nat.choose (2 * n) (n - 1) : ℝ) =
      ((n : ℝ) + 1)⁻¹ * (Nat.choose (2 * n) n : ℝ) := by
  have hnat : n * Nat.choose (2 * n) n = (n + 1) * Nat.choose (2 * n) (n - 1) := by
    have h1 := Nat.choose_succ_right_eq (2 * n) (n - 1)
    rw [show (n - 1) + 1 = n by omega, show 2 * n - (n - 1) = n + 1 by omega] at h1
    linarith
  have hreal : (n : ℝ) * (Nat.choose (2 * n) n : ℝ) =
      ((n : ℝ) + 1) * (Nat.choose (2 * n) (n - 1) : ℝ) := by
    exact_mod_cast hnat
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn0, hn1]
  linarith

private lemma smeval_ascPochhammer_eq_prod (r : ℝ) (n : ℕ) :
    (ascPochhammer ℕ n).smeval r = ∏ j ∈ Finset.range n, (r + (j : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, Polynomial.smeval_mul, ih,
      Finset.prod_range_succ, Polynomial.smeval_add, Polynomial.smeval_X,
      Polynomial.smeval_natCast, pow_zero, pow_one, nsmul_eq_mul, mul_one]

/-- Product representation $\binom{n + p}{n} = \frac{1}{n!} \prod_{j=0}^{n-1} (p + 1 + j)$. -/
theorem realBinom_eq_prod_div_factorial (n : ℕ) (p : ℝ) :
    realBinom n p = (∏ j ∈ Finset.range n, (p + 1 + (j : ℝ))) / (Nat.factorial n : ℝ) := by
  rw [realBinom_def, Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    show (n : ℝ) + p - (n : ℝ) + 1 = p + 1 by ring, smeval_ascPochhammer_eq_prod, smul_eq_mul,
    div_eq_inv_mul]

/-- Step recursion in `n`: $\binom{n + 1 + p}{n + 1} = \frac{p + 1 + n}{n + 1} \binom{n + p}{n}$. -/
theorem realBinom_succ (n : ℕ) (p : ℝ) :
    realBinom (n + 1) p = (p + 1 + (n : ℝ)) / ((n : ℝ) + 1) * realBinom n p := by
  rw [realBinom_eq_prod_div_factorial, realBinom_eq_prod_div_factorial,
    Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), (by positivity : (n : ℝ) + 1 ≠ 0)]

/-- Positivity of $\binom{n + p}{n}$ for $p > -1$. -/
theorem realBinom_pos (n : ℕ) {p : ℝ} (hp : -1 < p) : 0 < realBinom n p := by
  rw [realBinom_eq_prod_div_factorial]
  refine div_pos (Finset.prod_pos fun j _ ↦ ?_) (Nat.cast_pos.mpr (Nat.factorial_pos n))
  linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

/-- Nonnegativity of $\binom{n + p}{n}$ for $p \ge -1$. -/
theorem realBinom_nonneg (n : ℕ) {p : ℝ} (hp : -1 ≤ p) : 0 ≤ realBinom n p := by
  rw [realBinom_eq_prod_div_factorial]
  refine div_nonneg (Finset.prod_nonneg fun j _ ↦ ?_) (Nat.cast_nonneg _)
  linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

/-- Monotonicity of $p \mapsto \binom{n + p}{n}$ on $[-1, \infty)$. -/
theorem realBinom_le_realBinom (n : ℕ) {p q : ℝ} (hp : -1 ≤ p) (hpq : p ≤ q) :
    realBinom n p ≤ realBinom n q := by
  rw [realBinom_eq_prod_div_factorial, realBinom_eq_prod_div_factorial]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    refine mul_le_mul ih (by linarith) ?_ ?_
    · linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · refine Finset.prod_nonneg fun j _ ↦ by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

/-- For $p \ge 0$, $1 \le \binom{n + p}{n}$. -/
theorem one_le_realBinom (n : ℕ) {p : ℝ} (hp : 0 ≤ p) : 1 ≤ realBinom n p := by
  simpa using realBinom_le_realBinom n (by norm_num) hp

/-- Upper polynomial bound $\binom{n + p}{n} \le (1 + p)^n$ for $p \ge 0$. -/
theorem realBinom_le_one_add_pow (n : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    realBinom n p ≤ (1 + p) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [realBinom_succ, pow_succ']
    have hfrac : (p + 1 + (n : ℝ)) / ((n : ℝ) + 1) ≤ 1 + p := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact mul_le_mul hfrac ih (realBinom_nonneg n (by linarith)) (by linarith)

/-- Asymptotic limit $\binom{n + q}{n}^{1/q} \to 1$ as $q \to \infty$. -/
theorem tendsto_realBinom_rpow_inv_atTop (n : ℕ) :
    Tendsto (fun q : ℝ ↦ (realBinom n q) ^ (1 / q)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hbase : Tendsto (fun q : ℝ ↦ ((1 + q) ^ (1 / q)) ^ n) atTop (𝓝 1) := by
    have hpow : Tendsto (fun q : ℝ ↦ (1 + q) ^ (1 / q)) atTop (𝓝 1) := by
      have hlog : Tendsto (fun q : ℝ ↦ Real.log (1 + q) / q) atTop (𝓝 0) := by
        have hl := (Real.isLittleO_log_id_atTop.comp_tendsto
          (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)).tendsto_div_nhds_zero
        have hratio : Tendsto (fun q : ℝ ↦ (1 + q) / q) atTop (𝓝 1) := by
          have hinv : Tendsto (fun q : ℝ ↦ 1 + 1 / q) atTop (𝓝 (1 + 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
          rw [add_zero] at hinv
          refine hinv.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
          field_simp [hq.ne']
          ring
        have hmul := hl.mul hratio
        rw [zero_mul] at hmul
        refine hmul.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
        simp only [Function.comp_apply, id_eq]
        field_simp [hq.ne', (by linarith : 1 + q ≠ 0)]
      have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog
      rw [Real.exp_zero] at hexp
      refine hexp.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
      rw [Function.comp_apply, Real.rpow_def_of_pos (by linarith), mul_one_div]
    simpa using hpow.pow n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 hbase ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with q hq
    exact Real.one_le_rpow (one_le_realBinom n (by linarith)) (by positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with q hq
    have hle := Real.rpow_le_rpow (realBinom_nonneg n (by linarith))
      (realBinom_le_one_add_pow n (by linarith)) (by positivity : (0 : ℝ) ≤ 1 / q)
    rwa [← Real.rpow_natCast (1 + q) n, ← Real.rpow_mul (by linarith),
      mul_comm (n : ℝ) (1 / q), Real.rpow_mul (by linarith), Real.rpow_natCast] at hle

/-- Gamma representation $\binom{n + p}{n} = \frac{\Gamma(1 + n + p)}{\Gamma(1 + n)\Gamma(1 + p)}$
for $p > -1$. -/
theorem realBinom_eq_gamma_div (n : ℕ) {p : ℝ} (hp : -1 < p) :
    realBinom n p =
      Real.Gamma (1 + (n : ℝ) + p) / (Real.Gamma (1 + (n : ℝ)) * Real.Gamma (1 + p)) := by
  induction n with
  | zero =>
    have hΓp : Real.Gamma (1 + p) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    simp [Real.Gamma_one, hΓp]
  | succ n ih =>
    rw [realBinom_succ, ih]
    have hnp : (0 : ℝ) < 1 + (n : ℝ) + p := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hn1 : (0 : ℝ) < 1 + (n : ℝ) := by positivity
    have h1 : Real.Gamma (1 + ((n + 1 : ℕ) : ℝ) + p) =
        (1 + (n : ℝ) + p) * Real.Gamma (1 + (n : ℝ) + p) := by
      rw [show 1 + ((n + 1 : ℕ) : ℝ) + p = (1 + (n : ℝ) + p) + 1 by push_cast; ring]
      exact Real.Gamma_add_one hnp.ne'
    have h2 : Real.Gamma (1 + ((n + 1 : ℕ) : ℝ)) =
        (1 + (n : ℝ)) * Real.Gamma (1 + (n : ℝ)) := by
      rw [show 1 + ((n + 1 : ℕ) : ℝ) = (1 + (n : ℝ)) + 1 by push_cast; ring]
      exact Real.Gamma_add_one hn1.ne'
    rw [h1, h2]
    have hΓ1 : Real.Gamma (1 + (n : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hn1).ne'
    have hΓp : Real.Gamma (1 + p) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp [hΓ1, hΓp, hn1.ne']
    ring

/-- Beta representation $\binom{n + p}{n} = \bigl(n \cdot B(n, p + 1)\bigr)^{-1}$ for
$1 \le n$ and $p > -1$. -/
theorem realBinom_eq_inv_natCast_mul_beta {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : -1 < p) :
    realBinom n p = ((n : ℝ) * ProbabilityTheory.beta (n : ℝ) (p + 1))⁻¹ := by
  rw [realBinom_eq_gamma_div n hp, ProbabilityTheory.beta]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hΓn : Real.Gamma (1 + (n : ℝ)) = (n : ℝ) * Real.Gamma (n : ℝ) := by
    rw [add_comm]; exact Real.Gamma_add_one hn0.ne'
  rw [hΓn, show 1 + (n : ℝ) + p = (n : ℝ) + (p + 1) by ring,
    show 1 + p = p + 1 by ring]
  have h1 : Real.Gamma (n : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hn0).ne'
  have h2 : Real.Gamma (p + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h3 : Real.Gamma ((n : ℝ) + (p + 1)) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [hn0.ne', h1, h2, h3]

/-- Beta representation valid for all $n \in \mathbb{N}$:
$\binom{n + p}{n} = \bigl((n + p + 1) \cdot B(n + 1, p + 1)\bigr)^{-1}$ for $p > -1$. -/
theorem realBinom_eq_inv_add_mul_beta_add_one (n : ℕ) {p : ℝ} (hp : -1 < p) :
    realBinom n p = (((n : ℝ) + p + 1) * ProbabilityTheory.beta ((n : ℝ) + 1) (p + 1))⁻¹ := by
  rw [realBinom_eq_gamma_div n hp, ProbabilityTheory.beta]
  have hnp : (0 : ℝ) < 1 + (n : ℝ) + p := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hsum : (0 : ℝ) < (n : ℝ) + p + 1 := by linarith
  have hΓ : Real.Gamma ((n : ℝ) + 1 + (p + 1)) =
      (1 + (n : ℝ) + p) * Real.Gamma (1 + (n : ℝ) + p) := by
    rw [show (n : ℝ) + 1 + (p + 1) = (1 + (n : ℝ) + p) + 1 by ring]
    exact Real.Gamma_add_one hnp.ne'
  rw [hΓ, show (n : ℝ) + 1 = 1 + (n : ℝ) by ring, show p + 1 = 1 + p by ring]
  have h1 : Real.Gamma (1 + (n : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h2 : Real.Gamma (1 + p) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h3 : Real.Gamma (1 + (n : ℝ) + p) ≠ 0 := (Real.Gamma_pos_of_pos hnp).ne'
  field_simp [hsum.ne', h1, h2, h3]
  ring

/-- Cone moment on $[0, 1]$: $\binom{n + q}{n} \int_0^1 q s^{q - 1} (1 - s)^n\,ds = 1$ for
$q > 0$. -/
theorem realBinom_mul_integral_cone (n : ℕ) {q : ℝ} (hq : 0 < q) :
    realBinom n q * ∫ s in (0 : ℝ)..1, q * s ^ (q - 1) * (1 - s) ^ n = 1 := by
  have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow hq (by positivity : (0 : ℝ) < (n : ℝ) + 1)
  have hint : ∫ s in (0 : ℝ)..1, q * s ^ (q - 1) * (1 - s) ^ n =
      q * ProbabilityTheory.beta q ((n : ℝ) + 1) := by
    rw [← hbeta, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [mul_assoc, ← Real.rpow_natCast (1 - s) n, show (n : ℝ) + 1 - 1 = (n : ℝ) by ring]
  rw [hint, ProbabilityTheory.beta_comm, realBinom_eq_inv_add_mul_beta_add_one n (by linarith)]
  have hadd : ProbabilityTheory.beta ((n : ℝ) + 1) (q + 1) =
      (q / ((n : ℝ) + 1 + q)) * ProbabilityTheory.beta ((n : ℝ) + 1) q := by
    rw [ProbabilityTheory.beta_comm, ProbabilityTheory.beta_add_one_left hq.ne' (by positivity),
      ProbabilityTheory.beta_comm, add_comm q ((n : ℝ) + 1)]
  rw [hadd]
  have hpos : 0 < ProbabilityTheory.beta ((n : ℝ) + 1) q :=
    ProbabilityTheory.beta_pos (by positivity) hq
  have hsum : (n : ℝ) + q + 1 ≠ 0 := by positivity
  have hsum' : (n : ℝ) + 1 + q ≠ 0 := by positivity
  field_simp [hpos.ne', hq.ne', hsum, hsum']
  ring

/-- Half-line indicator cone moment for $q > 0$:
$\binom{n + q}{n} \int_0^\infty \mathbf{1}_{[0, 1]}(s)\, q s^{q - 1} (1 - s)^n\,ds = 1$. -/
theorem realBinom_mul_integral_Ioi_cone (n : ℕ) {q : ℝ} (hq : 0 < q) :
    realBinom n q *
      ∫ s in Ioi (0 : ℝ),
        (Icc (0 : ℝ) 1).indicator (fun s ↦ q * s ^ (q - 1) * (1 - s) ^ n) s = 1 := by
  have hIoc : ∫ s in Ioi (0 : ℝ),
      (Icc (0 : ℝ) 1).indicator (fun s ↦ q * s ^ (q - 1) * (1 - s) ^ n) s =
      ∫ s in (0 : ℝ)..1, q * s ^ (q - 1) * (1 - s) ^ n := by
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator measurableSet_Icc,
      show Ioi (0 : ℝ) ∩ Icc 0 1 = Ioc 0 1 by
        ext x; simp only [mem_inter_iff, mem_Ioi]
        exact ⟨fun ⟨hx0, hx⟩ ↦ ⟨hx0, hx.2⟩, fun ⟨hx0, hx1⟩ ↦ ⟨hx0, hx0.le, hx1⟩⟩]
  rw [hIoc, realBinom_mul_integral_cone n hq]

/-- Scaled half-line cone moment for $q > 0$ and $m > 0$. -/
theorem realBinom_mul_integral_scaled_cone (n : ℕ) {q m : ℝ} (hq : 0 < q) (hm : 0 < m) :
    realBinom n q *
      ∫ r in Ioi (0 : ℝ),
        (Icc (0 : ℝ) m).indicator (fun r ↦ q * r ^ (q - 1) * (1 - r / m) ^ n) r = m ^ q := by
  have hsub : ∫ r in Ioi (0 : ℝ),
      (Icc (0 : ℝ) m).indicator (fun r ↦ q * r ^ (q - 1) * (1 - r / m) ^ n) r =
      m ^ q * ∫ s in Ioi (0 : ℝ),
        (Icc (0 : ℝ) 1).indicator (fun s ↦ q * s ^ (q - 1) * (1 - s) ^ n) s := by
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi'
      (fun r ↦ (Icc (0 : ℝ) m).indicator (fun r ↦ q * r ^ (q - 1) * (1 - r / m) ^ n) r) 0 hm
    simp only [mul_zero, smul_eq_mul] at hcomp
    have hmq : m ^ q = m * m ^ (q - 1) := by
      rw [show m * m ^ (q - 1) = m ^ (1 : ℝ) * m ^ (q - 1) by rw [Real.rpow_one],
        ← Real.rpow_add hm, add_sub_cancel]
    calc
      ∫ r in Ioi (0 : ℝ),
          (Icc (0 : ℝ) m).indicator (fun r ↦ q * r ^ (q - 1) * (1 - r / m) ^ n) r
        = m * ∫ s in Ioi (0 : ℝ),
            (Icc (0 : ℝ) m).indicator (fun r ↦ q * r ^ (q - 1) * (1 - r / m) ^ n) (m * s) :=
          hcomp.symm
      _ = m * ∫ s in Ioi (0 : ℝ),
            m ^ (q - 1) *
              (Icc (0 : ℝ) 1).indicator (fun s ↦ q * s ^ (q - 1) * (1 - s) ^ n) s := by
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
          by_cases hs1 : s ≤ 1
          · have hm_mem : m * s ∈ Icc (0 : ℝ) m :=
              ⟨mul_nonneg hm.le hs.le, mul_le_of_le_one_right hm.le hs1⟩
            have h1_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs.le, hs1⟩
            rw [indicator_of_mem hm_mem, indicator_of_mem h1_mem, mul_div_cancel_left₀ _ hm.ne',
              Real.mul_rpow hm.le hs.le]
            ring
          · have hm_nmem : m * s ∉ Icc (0 : ℝ) m := fun h ↦
              hs1 (by nlinarith [h.2])
            have h1_nmem : s ∉ Icc (0 : ℝ) 1 := fun h ↦ hs1 h.2
            rw [indicator_of_notMem hm_nmem, indicator_of_notMem h1_nmem, mul_zero]
      _ = m * (m ^ (q - 1) * ∫ s in Ioi (0 : ℝ),
            (Icc (0 : ℝ) 1).indicator (fun s ↦ q * s ^ (q - 1) * (1 - s) ^ n) s) := by
          rw [integral_const_mul]
      _ = m ^ q * ∫ s in Ioi (0 : ℝ),
            (Icc (0 : ℝ) 1).indicator (fun s ↦ q * s ^ (q - 1) * (1 - s) ^ n) s := by
          rw [← mul_assoc, ← hmq]
  rw [hsub, mul_left_comm, realBinom_mul_integral_Ioi_cone n hq, mul_one]

/-- Dual cone moment on $[0, 1]$ for $1 \le n$ and $p > -1$:
$\binom{n + p}{n} \int_0^1 n (1 - t)^{n - 1} t^p\,dt = 1$. -/
theorem realBinom_mul_integral_dual_cone {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : -1 < p) :
    realBinom n p * ∫ t in (0 : ℝ)..1, (n : ℝ) * (1 - t) ^ (n - 1) * t ^ p = 1 := by
  have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow
    (by linarith : (0 : ℝ) < p + 1) (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < n)
  have hint : ∫ t in (0 : ℝ)..1, (n : ℝ) * (1 - t) ^ (n - 1) * t ^ p =
      (n : ℝ) * ProbabilityTheory.beta (p + 1) (n : ℝ) := by
    rw [← hbeta, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hnat : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    rw [add_sub_cancel_right, ← Real.rpow_natCast (1 - t) (n - 1), hnat]
    ring
  rw [hint, ProbabilityTheory.beta_comm, realBinom_eq_inv_natCast_mul_beta hn hp]
  have hpos : 0 < (n : ℝ) * ProbabilityTheory.beta (n : ℝ) (p + 1) :=
    mul_pos (Nat.cast_pos.mpr (by omega))
      (ProbabilityTheory.beta_pos (Nat.cast_pos.mpr (by omega)) (by linarith))
  exact inv_mul_cancel₀ hpos.ne'

end RealBinom

/-! ### Part 2: One-dimensional harmonic-mean integral inequality -/

section NegPowerMean

/-- The negative power mean
$M_{-\gamma}^{(\lambda)}(r, s) = (\lambda r^{-\gamma} + (1 - \lambda) s^{-\gamma})^{-1/\gamma}$
for $r, s > 0$, $\gamma > 0$, and $\lambda \in (0, 1)$. -/
noncomputable def negPowerMean (γ lam r s : ℝ) : ℝ :=
  (lam * r ^ (-γ) + (1 - lam) * s ^ (-γ)) ^ (-γ⁻¹)

/-- Definitional unfolding of `Convex.negPowerMean`. -/
theorem negPowerMean_def (γ lam r s : ℝ) :
    negPowerMean γ lam r s = (lam * r ^ (-γ) + (1 - lam) * s ^ (-γ)) ^ (-γ⁻¹) :=
  rfl

/-- Positivity of `negPowerMean γ lam r s` when $r, s > 0$ and $\lambda \in [0, 1]$. -/
theorem negPowerMean_pos (γ : ℝ) {lam r s : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hr : 0 < r) (hs : 0 < s) : 0 < negPowerMean γ lam r s := by
  have h1 : 0 ≤ lam * r ^ (-γ) := mul_nonneg hlam0 (Real.rpow_pos_of_pos hr _).le
  have h2 : 0 ≤ (1 - lam) * s ^ (-γ) :=
    mul_nonneg (sub_nonneg.mpr hlam1) (Real.rpow_pos_of_pos hs _).le
  have hne : lam * r ^ (-γ) + (1 - lam) * s ^ (-γ) ≠ 0 := by
    rcases hlam0.eq_or_lt with rfl | h0
    · linarith [mul_pos zero_lt_one (Real.rpow_pos_of_pos hs (-γ))]
    · linarith [mul_pos h0 (Real.rpow_pos_of_pos hr (-γ))]
  exact Real.rpow_pos_of_pos (lt_of_le_of_ne (add_nonneg h1 h2) (Ne.symm hne)) _

/-- Range inclusion for `negPowerMean`: if $r \in [c_1, d_1]$ and $s \in [c_2, d_2]$ with
$c_1, c_2 > 0$, $\gamma > 0$, and $\lambda \in [0, 1]$, then
`negPowerMean γ lam r s` lies between `negPowerMean γ lam c₁ c₂` and `negPowerMean γ lam d₁ d₂`. -/
theorem negPowerMean_mem_Icc {γ lam c₁ d₁ c₂ d₂ r s : ℝ} (hγ : 0 < γ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hr : r ∈ Icc c₁ d₁) (hs : s ∈ Icc c₂ d₂) :
    negPowerMean γ lam r s ∈ Icc (negPowerMean γ lam c₁ c₂) (negPowerMean γ lam d₁ d₂) := by
  have hrp : 0 < r := hc₁.trans_le hr.1
  have hsp : 0 < s := hc₂.trans_le hs.1
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  have hpos_r : ∀ a b : ℝ, 0 < a → a ≤ b → b ^ (-γ) ≤ a ^ (-γ) := fun a b ha hab ↦ by
    rw [Real.rpow_neg ha.le, Real.rpow_neg (ha.trans_le hab).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos ha γ) (Real.rpow_le_rpow ha.le hab hγ.le)
  have hlo_den : lam * r ^ (-γ) + (1 - lam) * s ^ (-γ) ≤
      lam * c₁ ^ (-γ) + (1 - lam) * c₂ ^ (-γ) :=
    add_le_add (mul_le_mul_of_nonneg_left (hpos_r c₁ r hc₁ hr.1) hlam0)
      (mul_le_mul_of_nonneg_left (hpos_r c₂ s hc₂ hs.1) h1lam)
  have hhi_den : lam * d₁ ^ (-γ) + (1 - lam) * d₂ ^ (-γ) ≤
      lam * r ^ (-γ) + (1 - lam) * s ^ (-γ) :=
    add_le_add (mul_le_mul_of_nonneg_left (hpos_r r d₁ hrp hr.2) hlam0)
      (mul_le_mul_of_nonneg_left (hpos_r s d₂ hsp hs.2) h1lam)
  have hden_pos : 0 < lam * r ^ (-γ) + (1 - lam) * s ^ (-γ) := by
    have := negPowerMean_pos γ hlam0 hlam1 hrp hsp
    rcases hlam0.eq_or_lt with rfl | h0
    · linarith [mul_pos zero_lt_one (Real.rpow_pos_of_pos hsp (-γ))]
    · have h1 := mul_pos h0 (Real.rpow_pos_of_pos hrp (-γ))
      have h2 := mul_nonneg h1lam (Real.rpow_pos_of_pos hsp (-γ)).le
      linarith
  have hd_pos : 0 < lam * d₁ ^ (-γ) + (1 - lam) * d₂ ^ (-γ) := by
    have hd₁ : 0 < d₁ := hc₁.trans_le (hr.1.trans hr.2)
    have hd₂ : 0 < d₂ := hc₂.trans_le (hs.1.trans hs.2)
    rcases hlam0.eq_or_lt with rfl | h0
    · linarith [mul_pos zero_lt_one (Real.rpow_pos_of_pos hd₂ (-γ))]
    · have h1 := mul_pos h0 (Real.rpow_pos_of_pos hd₁ (-γ))
      have h2 := mul_nonneg h1lam (Real.rpow_pos_of_pos hd₂ (-γ)).le
      linarith
  constructor
  · rw [negPowerMean_def, negPowerMean_def, Real.rpow_neg hden_pos.le,
      Real.rpow_neg (hden_pos.trans_le hlo_den).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hden_pos _)
      (Real.rpow_le_rpow hden_pos.le hlo_den (inv_nonneg.mpr hγ.le))
  · rw [negPowerMean_def, negPowerMean_def, Real.rpow_neg hd_pos.le,
      Real.rpow_neg hden_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hd_pos _)
      (Real.rpow_le_rpow hd_pos.le hhi_den (inv_nonneg.mpr hγ.le))

private lemma convex_support_inter_Ioi_of_logConcave {f : ℝ → ℝ} (hf_nn : ∀ t, 0 ≤ f t)
    (hf : TauCeti.LogConcave fun t ↦ ENNReal.ofReal (f t)) :
    Convex ℝ (Function.support f ∩ Ioi (0 : ℝ)) := by
  have hsupp : Function.support f = Function.support (fun t ↦ ENNReal.ofReal (f t)) := by
    ext t; simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact ⟨fun h ↦ lt_of_le_of_ne (hf_nn t) (Ne.symm h), fun h ↦ h.ne'⟩
  exact (hsupp ▸ hf.convex_support).inter (convex_Ioi 0)

private lemma continuousOn_interior_pos_of_logConcave_Ioi {f : ℝ → ℝ}
    (hf_nn : ∀ t, 0 ≤ f t) (hf : TauCeti.LogConcave fun t ↦ ENNReal.ofReal (f t)) :
    ContinuousOn f (interior (Function.support f ∩ Ioi (0 : ℝ))) := by
  have hconc : ConcaveOn ℝ (interior (Function.support f ∩ Ioi (0 : ℝ))) (Real.log ∘ f) := by
    refine ⟨(convex_support_inter_Ioi_of_logConcave hf_nn hf).interior,
      fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hfx : 0 < f x := lt_of_le_of_ne (hf_nn x) (Ne.symm (interior_subset hx).1)
    have hfy : 0 < f y := lt_of_le_of_ne (hf_nn y) (Ne.symm (interior_subset hy).1)
    have hle := hf.rpow_mul_rpow_le (x := x) (y := y) ha hb hab
    rw [ENNReal.ofReal_rpow_of_nonneg hfx.le ha, ENNReal.ofReal_rpow_of_nonneg hfy.le hb,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hfx.le a),
      ENNReal.ofReal_le_ofReal_iff (hf_nn _)] at hle
    have hlog := Real.log_le_log
      (mul_pos (Real.rpow_pos_of_pos hfx a) (Real.rpow_pos_of_pos hfy b)) hle
    rw [Real.log_mul (Real.rpow_pos_of_pos hfx a).ne' (Real.rpow_pos_of_pos hfy b).ne',
      Real.log_rpow hfx, Real.log_rpow hfy] at hlog
    simpa only [Function.comp_apply, smul_eq_mul] using hlog
  exact (Real.continuous_exp.comp_continuousOn (hconc.continuousOn isOpen_interior)).congr
    fun t ht ↦ (Real.exp_log (lt_of_le_of_ne (hf_nn t) (Ne.symm (interior_subset ht).1))).symm

private lemma countable_sdiff_interior_convex_Ioi {S : Set ℝ} (hS : Convex ℝ S) :
    (S \ interior S).Countable := by
  refine ((show Set.Subsingleton {t ∈ S | ∀ x ∈ S, t ≤ x} from
    fun _ ha _ hb ↦ le_antisymm (ha.2 _ hb.1) (hb.2 _ ha.1)).countable.union
    (show Set.Subsingleton {t ∈ S | ∀ x ∈ S, x ≤ t} from
    fun _ ha _ hb ↦ le_antisymm (hb.2 _ ha.1) (ha.2 _ hb.1)).countable).mono fun t ht ↦ ?_
  by_contra h; simp only [mem_union, mem_ofPred_eq, not_or, not_and] at h; push Not at h
  obtain ⟨x, hxS, hxt⟩ := h.1 ht.1; obtain ⟨z, hzS, htz⟩ := h.2 ht.1
  exact ht.2 (mem_interior.mpr ⟨Ioo x z,
    fun _ hy ↦ hS.ordConnected.out hxS hzS ⟨hy.1.le, hy.2.le⟩, isOpen_Ioo, ⟨hxt, htz⟩⟩)

private lemma exists_quantile_inverse_Icc {h : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (hh_cont : ContinuousOn h (Icc c d)) (hh_pos : ∀ x ∈ Icc c d, 0 < h x) :
    let A := ∫ t in c..d, h t
    0 < A ∧ ∃ r : ℝ → ℝ, Continuous r ∧ r 0 = c ∧ r 1 = d ∧
      (∀ u ∈ Icc (0 : ℝ) 1, r u ∈ Icc c d) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt r (A / h (r u)) u) := by
  intro A
  set F : ℝ → ℝ := fun x ↦ ∫ t in c..x, h t
  have hint_cd : IntervalIntegrable h volume c d := hh_cont.intervalIntegrable_of_Icc hcd.le
  have hA_pos : 0 < A := intervalIntegral.integral_pos hcd hh_cont
    (fun x hx ↦ (hh_pos x ⟨hx.1.le, hx.2⟩).le) ⟨c, left_mem_Icc.mpr hcd.le, hh_pos c
      (left_mem_Icc.mpr hcd.le)⟩
  have hF_deriv : ∀ x ∈ Ioo c d, HasDerivAt F (h x) x := fun x hx ↦
    intervalIntegral.integral_hasDerivAt_right
      (hint_cd.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hcd.le ▸ Ioo_subset_Icc_self hx)))
      ((hh_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hh_cont.continuousAt (Icc_mem_nhds hx.1 hx.2))
  have hF_mono : StrictMonoOn F (Icc c d) := fun x hx y hy hxy ↦ by
    have hpos := intervalIntegral.integral_pos hxy (hh_cont.mono (Icc_subset_Icc hx.1 hy.2))
      (fun t ht ↦ (hh_pos t ⟨hx.1.trans ht.1.le, ht.2.trans hy.2⟩).le)
      ⟨x, left_mem_Icc.mpr hxy.le, hh_pos x hx⟩
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hint_cd.mono_set (by
        rw [uIcc_of_le hx.1, uIcc_of_le hcd.le]; exact Icc_subset_Icc_right hx.2))
      (hint_cd.mono_set (by
        rw [uIcc_of_le hxy.le, uIcc_of_le hcd.le]; exact Icc_subset_Icc hx.1 hy.2))]
  have hF_cont : ContinuousOn F (Icc c d) :=
    uIcc_of_le hcd.le ▸ intervalIntegral.continuousOn_primitive_interval' hint_cd left_mem_uIcc
  have hFc : F c = 0 := intervalIntegral.integral_same
  have hbij : BijOn F (Icc c d) (Icc 0 A) :=
    ⟨fun x hx ↦ ⟨hFc ▸ hF_mono.monotoneOn (left_mem_Icc.mpr hcd.le) hx hx.1,
      hF_mono.monotoneOn hx (right_mem_Icc.mpr hcd.le) hx.2⟩,
      hF_mono.injOn, by
        have hsurj : Icc (F c) (F d) ⊆ F '' Icc c d := intermediate_value_Icc hcd.le hF_cont
        rw [hFc] at hsurj; exact hsurj⟩
  let e : Icc c d ≃ Icc 0 A := hbij.equiv F
  have he_cont : Continuous e :=
    (hF_cont.comp_continuous continuous_subtypeVal fun x ↦ x.property).subtype_mk _
  have : CompactSpace (Icc c d) := isCompact_iff_compactSpace.mp isCompact_Icc
  let he : Icc c d ≃ₜ Icc 0 A := he_cont.homeoOfEquivCompactToT2
  let clamp : ℝ → Icc (0 : ℝ) A := fun y ↦
    ⟨max 0 (min A y), le_max_left _ _, max_le hA_pos.le (min_le_left _ _)⟩
  let r : ℝ → ℝ := fun u ↦ (he.symm (clamp (A * u))).val
  have hr_cont : Continuous r := continuous_subtypeVal.comp (he.symm.continuous.comp
    ((continuous_const.max (continuous_const.min
      (continuous_const.mul continuous_id))).subtype_mk _))
  have hFr : ∀ u ∈ Icc (0 : ℝ) 1, F (r u) = A * u := fun u hu ↦ by
    have hau : A * u ∈ Icc 0 A := ⟨mul_nonneg hA_pos.le hu.1, mul_le_of_le_one_right hA_pos.le hu.2⟩
    have hcl : clamp (A * u) = ⟨A * u, hau⟩ := by
      ext; dsimp [clamp]; rw [min_eq_right hau.2, max_eq_right hau.1]
    exact (congrArg Subtype.val (he.apply_symm_apply (clamp (A * u)))).trans (by rw [hcl])
  have hr_mem : ∀ u ∈ Icc (0 : ℝ) 1, r u ∈ Icc c d := fun _ _ ↦ (he.symm _).property
  refine ⟨hA_pos, r, hr_cont,
    hF_mono.injOn (hr_mem 0 ⟨le_rfl, zero_le_one⟩) (left_mem_Icc.mpr hcd.le)
      (by rw [hFr 0 ⟨le_rfl, zero_le_one⟩, mul_zero, hFc]),
    hF_mono.injOn (hr_mem 1 ⟨zero_le_one, le_rfl⟩) (right_mem_Icc.mpr hcd.le)
      (by rw [hFr 1 ⟨zero_le_one, le_rfl⟩, mul_one]), hr_mem, fun u hu ↦ ?_⟩
  have hru_Ioo : r u ∈ Ioo c d := by
    have hm := hr_mem u (Ioo_subset_Icc_self hu); have h0 := hFr u (Ioo_subset_Icc_self hu)
    refine ⟨lt_of_le_of_ne hm.1 fun heq ↦ ?_, lt_of_le_of_ne hm.2 fun heq ↦ ?_⟩
    · rw [← heq, hFc] at h0; nlinarith [hu.1]
    · rw [heq] at h0; nlinarith [hu.2]
  have hinv_ev : ∀ᶠ v in 𝓝 u, F (r v) / A = v := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    rw [hFr v (Ioo_subset_Icc_self hv), mul_div_cancel_left₀ _ hA_pos.ne']
  simpa only [inv_div] using ((hF_deriv (r u) hru_Ioo).div_const A).of_local_left_inverse
    hr_cont.continuousAt
    (div_ne_zero (hh_pos (r u) (hr_mem u (Ioo_subset_Icc_self hu))).ne' hA_pos.ne') hinv_ev

private lemma negPowerMean_pointwise_step {γ lam r s r' s' f₁ f₂ f₃ A B : ℝ}
    (hγ : 0 < γ) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hr : 0 < r) (hs : 0 < s) (hr' : 0 < r') (hs' : 0 < s')
    (hf₁ : 0 < f₁) (hf₂ : 0 < f₂)
    (hA : A = f₁ * r') (hB : B = f₂ * s')
    (hmix :
      let τ := negPowerMean γ lam r s
      let θ := lam * (τ / r) ^ γ
      f₁ ^ θ * f₂ ^ (1 - θ) ≤ f₃) :
    let τ := negPowerMean γ lam r s
    let τ' := τ ^ (γ + 1) * (lam * r ^ (-(γ + 1)) * r' + (1 - lam) * s ^ (-(γ + 1)) * s')
    negPowerMean γ lam A B ≤ f₃ * τ' := by
  intro τ τ'
  have hden_pos : 0 < lam * r ^ (-γ) + (1 - lam) * s ^ (-γ) := by positivity
  have hτ : 0 < τ := negPowerMean_pos γ hlam0.le hlam1.le hr hs
  have hA_pos : 0 < A := hA ▸ mul_pos hf₁ hr'
  have hB_pos : 0 < B := hB ▸ mul_pos hf₂ hs'
  have hτ_pow : τ ^ (-γ) = lam * r ^ (-γ) + (1 - lam) * s ^ (-γ) := by
    dsimp [τ, negPowerMean]
    rw [← Real.rpow_mul hden_pos.le, neg_mul_neg, inv_mul_cancel₀ hγ.ne', Real.rpow_one]
  set θ : ℝ := lam * (τ / r) ^ γ
  have hθ0 : 0 < θ := by positivity
  have h1θ : 1 - θ = (1 - lam) * (τ / s) ^ γ := by
    have hsum : θ + (1 - lam) * (τ / s) ^ γ = 1 := by
      calc θ + (1 - lam) * (τ / s) ^ γ
          = τ ^ γ * (lam * r ^ (-γ) + (1 - lam) * s ^ (-γ)) := by
            rw [show θ = lam * (τ / r) ^ γ by rfl, Real.div_rpow hτ.le hr.le,
              Real.div_rpow hτ.le hs.le, Real.rpow_neg hr.le, Real.rpow_neg hs.le]
            ring
        _ = τ ^ γ * τ ^ (-γ) := by rw [hτ_pow]
        _ = 1 := by rw [← Real.rpow_add hτ, add_neg_cancel, Real.rpow_zero]
    linarith
  have hθ1 : θ < 1 := sub_pos.mp (by rw [h1θ]; positivity)
  have hτ'_eq : θ * (τ * r' / r) + (1 - θ) * (τ * s' / s) = τ' := by
    rw [h1θ]
    dsimp [θ, τ']
    have hr_id : (r ^ (γ + 1))⁻¹ * r' = (r ^ γ)⁻¹ * (r' / r) := by
      rw [Real.rpow_add hr, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos hr γ).ne', hr.ne']
    have hs_id : (s ^ (γ + 1))⁻¹ * s' = (s ^ γ)⁻¹ * (s' / s) := by
      rw [Real.rpow_add hs, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos hs γ).ne', hs.ne']
    have hτ_id : τ ^ (γ + 1) = τ ^ γ * τ := by rw [Real.rpow_add hτ, Real.rpow_one]
    rw [Real.div_rpow hτ.le hr.le, Real.div_rpow hτ.le hs.le,
      Real.rpow_neg hr.le, Real.rpow_neg hs.le, hτ_id]
    simp only [mul_assoc, hr_id, hs_id]
    simp only [div_eq_mul_inv]
    ring
  have ham1 : (τ * r' / r) ^ θ * (τ * s' / s) ^ (1 - θ) ≤ τ' := by
    rw [← hτ'_eq]
    exact Real.geom_mean_le_arith_mean2_weighted hθ0.le (sub_pos.mpr hθ1).le
      (by positivity) (by positivity) (add_sub_cancel _ _)
  set z₁ : ℝ := (r / (τ * A)) ^ γ
  set z₂ : ℝ := (s / (τ * B)) ^ γ
  have hz₁ : 0 < z₁ := Real.rpow_pos_of_pos (div_pos hr (mul_pos hτ hA_pos)) _
  have hz₂ : 0 < z₂ := Real.rpow_pos_of_pos (div_pos hs (mul_pos hτ hB_pos)) _
  have hθz : θ * z₁ + (1 - θ) * z₂ = lam * A ^ (-γ) + (1 - lam) * B ^ (-γ) := by
    rw [h1θ]; dsimp [θ, z₁, z₂]
    rw [Real.div_rpow hτ.le hr.le, Real.div_rpow hτ.le hs.le,
      Real.div_rpow hr.le (mul_pos hτ hA_pos).le, Real.div_rpow hs.le (mul_pos hτ hB_pos).le,
      Real.mul_rpow hτ.le hA_pos.le, Real.mul_rpow hτ.le hB_pos.le,
      Real.rpow_neg hA_pos.le, Real.rpow_neg hB_pos.le]
    field_simp [(Real.rpow_pos_of_pos hr γ).ne', (Real.rpow_pos_of_pos hs γ).ne',
      (Real.rpow_pos_of_pos hτ γ).ne', (Real.rpow_pos_of_pos hA_pos γ).ne',
      (Real.rpow_pos_of_pos hB_pos γ).ne']
  have ham2 : z₁ ^ θ * z₂ ^ (1 - θ) ≤ lam * A ^ (-γ) + (1 - lam) * B ^ (-γ) := by
    rw [← hθz]
    exact Real.geom_mean_le_arith_mean2_weighted hθ0.le (sub_pos.mpr hθ1).le
      hz₁.le hz₂.le (add_sub_cancel _ _)
  have hprod_z_pos : 0 < z₁ ^ θ * z₂ ^ (1 - θ) := by positivity
  have hpow2 : negPowerMean γ lam A B ≤ (z₁ ^ θ * z₂ ^ (1 - θ)) ^ (-γ⁻¹) := by
    rw [negPowerMean_def]
    exact Real.rpow_le_rpow_of_nonpos hprod_z_pos ham2 (neg_nonpos.mpr (inv_nonneg.mpr hγ.le))
  have hpow_z₁ : (z₁ ^ θ) ^ (-γ⁻¹) = f₁ ^ θ * (τ * r' / r) ^ θ := by
    rw [← Real.mul_rpow hf₁.le (by positivity), ← Real.rpow_mul hz₁.le, mul_comm θ,
      Real.rpow_mul hz₁.le]
    congr 1
    dsimp [z₁]
    rw [← Real.rpow_mul (div_pos hr (mul_pos hτ hA_pos)).le, mul_neg, mul_inv_cancel₀ hγ.ne',
      Real.rpow_neg_one, inv_div, hA]
    ring
  have hpow_z₂ : (z₂ ^ (1 - θ)) ^ (-γ⁻¹) = f₂ ^ (1 - θ) * (τ * s' / s) ^ (1 - θ) := by
    rw [← Real.mul_rpow hf₂.le (by positivity), ← Real.rpow_mul hz₂.le, mul_comm (1 - θ),
      Real.rpow_mul hz₂.le]
    congr 1
    dsimp [z₂]
    rw [← Real.rpow_mul (div_pos hs (mul_pos hτ hB_pos)).le, mul_neg, mul_inv_cancel₀ hγ.ne',
      Real.rpow_neg_one, inv_div, hB]
    ring
  have hprod_eq : (z₁ ^ θ * z₂ ^ (1 - θ)) ^ (-γ⁻¹) =
      (f₁ ^ θ * f₂ ^ (1 - θ)) * ((τ * r' / r) ^ θ * (τ * s' / s) ^ (1 - θ)) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hz₁.le _) (Real.rpow_nonneg hz₂.le _), hpow_z₁, hpow_z₂]
    ring
  rw [hprod_eq] at hpow2
  have hf₃_nn : 0 ≤ f₃ := (mul_nonneg (Real.rpow_nonneg hf₁.le _) (Real.rpow_nonneg hf₂.le _)).trans
    hmix
  exact hpow2.trans (mul_le_mul hmix ham1 (by positivity) hf₃_nn)

private lemma negPowerMean_compact_le {γ lam c₁ d₁ c₂ d₂ : ℝ}
    (hγ : 0 < γ) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hc₁ : 0 < c₁) (hcd₁ : c₁ < d₁) (hc₂ : 0 < c₂) (hcd₂ : c₂ < d₂)
    {f₁ f₂ f₃ : ℝ → ℝ} (hf₁_cont : ContinuousOn f₁ (Icc c₁ d₁))
    (hf₁_pos : ∀ x ∈ Icc c₁ d₁, 0 < f₁ x)
    (hf₂_cont : ContinuousOn f₂ (Icc c₂ d₂))
    (hf₂_pos : ∀ x ∈ Icc c₂ d₂, 0 < f₂ x)
    (hmix : ∀ r ∈ Icc c₁ d₁, ∀ s ∈ Icc c₂ d₂,
      let τ := negPowerMean γ lam r s
      let θ := lam * (τ / r) ^ γ
      f₁ r ^ θ * f₂ s ^ (1 - θ) ≤ f₃ τ) :
    ENNReal.ofReal (negPowerMean γ lam (∫ t in c₁..d₁, f₁ t) (∫ t in c₂..d₂, f₂ t)) ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f₃ t) := by
  obtain ⟨hA_pos, r, hr_cont, _, _, hr_mem, hr_deriv⟩ :=
    exists_quantile_inverse_Icc hcd₁ hf₁_cont hf₁_pos
  obtain ⟨hB_pos, s, hs_cont, _, _, hs_mem, hs_deriv⟩ :=
    exists_quantile_inverse_Icc hcd₂ hf₂_cont hf₂_pos
  set A : ℝ := ∫ t in c₁..d₁, f₁ t
  set B : ℝ := ∫ t in c₂..d₂, f₂ t
  set τ : ℝ → ℝ := fun u ↦ negPowerMean γ lam (r u) (s u)
  set r' : ℝ → ℝ := fun u ↦ A / f₁ (r u)
  set s' : ℝ → ℝ := fun u ↦ B / f₂ (s u)
  set τ' : ℝ → ℝ := fun u ↦
    τ u ^ (γ + 1) * (lam * r u ^ (-(γ + 1)) * r' u + (1 - lam) * s u ^ (-(γ + 1)) * s' u)
  have hr_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < r u := fun u hu ↦ hc₁.trans_le (hr_mem u hu).1
  have hs_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < s u := fun u hu ↦ hc₂.trans_le (hs_mem u hu).1
  have hden_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < lam * r u ^ (-γ) + (1 - lam) * s u ^ (-γ) :=
    fun u hu ↦ by have := hr_pos u hu; have := hs_pos u hu; positivity
  have hτ_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < τ u := fun u hu ↦
    negPowerMean_pos γ hlam0.le hlam1.le (hr_pos u hu) (hs_pos u hu)
  have hτ_cont : ContinuousOn τ (Icc 0 1) := by
    refine ContinuousOn.rpow_const ?_ fun u hu ↦ Or.inl (hden_pos u hu).ne'
    exact (continuousOn_const.mul (hr_cont.continuousOn.rpow_const fun u hu ↦
        Or.inl (hr_pos u hu).ne')).add
      (continuousOn_const.mul (hs_cont.continuousOn.rpow_const fun u hu ↦
        Or.inl (hs_pos u hu).ne'))
  have hτ_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt τ (τ' u) u := fun u hu ↦ by
    have hu' := Ioo_subset_Icc_self hu
    have hru := hr_pos u hu'; have hsu := hs_pos u hu'; have hdu := hden_pos u hu'
    have hden_deriv : HasDerivAt (fun v ↦ lam * r v ^ (-γ) + (1 - lam) * s v ^ (-γ))
        (lam * (-γ * r u ^ (-γ - 1) * r' u) + (1 - lam) * (-γ * s u ^ (-γ - 1) * s' u)) u := by
      have hd1 := ((hr_deriv u hu).rpow_const (p := -γ) (Or.inl hru.ne')).const_mul lam
      have hd2 := ((hs_deriv u hu).rpow_const (p := -γ) (Or.inl hsu.ne')).const_mul (1 - lam)
      exact (hd1.add hd2).congr_deriv (by ring)
    have hpow := hden_deriv.rpow_const (p := -γ⁻¹) (Or.inl hdu.ne')
    refine hpow.congr_deriv ?_
    have hpow_id : (lam * r u ^ (-γ) + (1 - lam) * s u ^ (-γ)) ^ (-γ⁻¹ - 1) =
        τ u ^ (γ + 1) := by
      dsimp [τ, negPowerMean]
      rw [show -γ⁻¹ - 1 = (-γ⁻¹) * (γ + 1) by field_simp [hγ.ne']; ring,
        Real.rpow_mul hdu.le]
    dsimp [τ']
    rw [hpow_id, show -γ - 1 = -(γ + 1) by ring]
    field_simp [hγ.ne']
    ring
  have hτ'_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < τ' u := fun u hu ↦ by
    have h1 := hr_pos u hu; have h2 := hs_pos u hu; have h3 := hτ_pos u hu
    have h4 : 0 < r' u := div_pos hA_pos (hf₁_pos (r u) (hr_mem u hu))
    have h5 : 0 < s' u := div_pos hB_pos (hf₂_pos (s u) (hs_mem u hu))
    dsimp [τ']
    positivity
  have hint_Icc : interior (Icc (0 : ℝ) 1) = Ioo 0 1 := interior_Icc
  have hτ_mono : MonotoneOn τ (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hτ_cont
      (fun u hu ↦ (hτ_deriv u (hint_Icc ▸ hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        have hu' : u ∈ Ioo (0 : ℝ) 1 := hint_Icc ▸ hu
        rw [(hτ_deriv u hu').deriv]
        exact (hτ'_pos u (Ioo_subset_Icc_self hu')).le)
  set C : ℝ := negPowerMean γ lam A B
  have hLHS : ENNReal.ofReal C = ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal C := by
    rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
  have hmono_int : ENNReal.ofReal C ≤
      ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (τ' u) * ENNReal.ofReal (f₃ (τ u)) := by
    rw [hLHS]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu' := Ioo_subset_Icc_self hu
    have hpw := negPowerMean_pointwise_step hγ hlam0 hlam1 (hr_pos u hu') (hs_pos u hu')
      (div_pos hA_pos (hf₁_pos (r u) (hr_mem u hu')))
      (div_pos hB_pos (hf₂_pos (s u) (hs_mem u hu')))
      (hf₁_pos (r u) (hr_mem u hu')) (hf₂_pos (s u) (hs_mem u hu'))
      (mul_div_cancel₀ _ (hf₁_pos (r u) (hr_mem u hu')).ne').symm
      (mul_div_cancel₀ _ (hf₂_pos (s u) (hs_mem u hu')).ne').symm
      (hmix (r u) (hr_mem u hu') (s u) (hs_mem u hu'))
    rw [← ENNReal.ofReal_mul (hτ'_pos u hu').le, mul_comm (τ' u)]
    exact ENNReal.ofReal_le_ofReal hpw
  have hchg := MeasureTheory.lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
    measurableSet_Ioo (fun u hu ↦ (hτ_deriv u hu).hasDerivWithinAt)
    (hτ_mono.mono Ioo_subset_Icc_self) (fun x ↦ ENNReal.ofReal (f₃ x))
  have himg_sub : τ '' Ioo (0 : ℝ) 1 ⊆ Ioi (0 : ℝ) := by
    rintro _ ⟨u, hu, rfl⟩
    exact hτ_pos u (Ioo_subset_Icc_self hu)
  exact hmono_int.trans (hchg.symm.le.trans (lintegral_mono_set himg_sub))

/-- **One-dimensional harmonic-mean integral inequality (`ℝ≥0∞` form)**:
if $h_1, h_2 \colon \mathbb{R} \to [0, \infty)$ have `LogConcave` `ENNReal.ofReal ∘ hᵢ` and
finite positive integrals $I_i = \int_0^\infty h_i \in (0, \infty)$, and $h_3 \colon \mathbb{R} \to
\mathbb{R}$ satisfies $h_1(r)^\theta h_2(s)^{1 - \theta} \le h_3(\tau)$ for all $r, s > 0$ with
$h_1(r) > 0$ and $h_2(s) > 0$ (where
$\tau = (\lambda r^{-\gamma} + (1 - \lambda) s^{-\gamma})^{-1/\gamma}$ and
$\theta = \lambda (\tau / r)^\gamma \in (0, 1)$), then
$M_{-\gamma}^{(\lambda)}(I_1, I_2) \le \int_{(0, \infty)}^- \mathrm{ofReal}(h_3)$
(with no log-concavity or measurability assumption on $h_3$). -/
theorem negPowerMean_lintegral_Ioi_le {γ lam : ℝ} (hγ : 0 < γ)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {h₁ h₂ h₃ : ℝ → ℝ}
    (hh₁_nn : ∀ t, 0 ≤ h₁ t) (hh₂_nn : ∀ t, 0 ≤ h₂ t)
    (hh₁_lc : TauCeti.LogConcave fun t ↦ ENNReal.ofReal (h₁ t))
    (hh₂_lc : TauCeti.LogConcave fun t ↦ ENNReal.ofReal (h₂ t))
    (hI₁_pos : 0 < ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h₁ t))
    (hI₁_top : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h₁ t)) ≠ ⊤)
    (hI₂_pos : 0 < ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h₂ t))
    (hI₂_top : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h₂ t)) ≠ ⊤)
    (hmix : ∀ {r s : ℝ}, 0 < r → 0 < s → 0 < h₁ r → 0 < h₂ s →
      let τ := negPowerMean γ lam r s
      let θ := lam * (τ / r) ^ γ
      h₁ r ^ θ * h₂ s ^ (1 - θ) ≤ h₃ τ) :
    ENNReal.ofReal (negPowerMean γ lam
        (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h₁ t)).toReal
        (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h₂ t)).toReal) ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h₃ t) := by
  have lintegral_eq_iSup : ∀ {f : ℝ → ℝ}, (∀ t, 0 ≤ f t) →
      (TauCeti.LogConcave fun t ↦ ENNReal.ofReal (f t)) →
      let U := interior (Function.support f ∩ Ioi (0 : ℝ))
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f t)) =
        ⨆ pq : {pq : ℚ × ℚ // pq.1 < pq.2 ∧ Icc (pq.1 : ℝ) (pq.2 : ℝ) ⊆ U},
          ENNReal.ofReal (∫ t in (pq.val.1 : ℝ)..(pq.val.2 : ℝ), f t) := fun {f} hf_nn hf_lc ↦ by
    intro U
    have hS_conv := convex_support_inter_Ioi_of_logConcave hf_nn hf_lc
    have hU_sub : U ⊆ Ioi (0 : ℝ) := interior_subset.trans inter_subset_right
    have hcont := continuousOn_interior_pos_of_logConcave_Ioi hf_nn hf_lc
    have hIoi_eq_U : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f t) =
        ∫⁻ t in U, ENNReal.ofReal (f t) := by
      rw [← lintegral_indicator measurableSet_Ioi,
        ← lintegral_indicator isOpen_interior.measurableSet]
      refine lintegral_congr_ae (ae_iff.mpr (measure_mono_null (fun t ht ↦ ?_)
        ((countable_sdiff_interior_convex_Ioi hS_conv).measure_zero volume)))
      simp only [mem_ofPred_eq] at ht; by_contra hnot
      by_cases htU : t ∈ U
      · exact ht (by rw [indicator_of_mem (hU_sub htU), indicator_of_mem htU])
      · by_cases htI : t ∈ Ioi (0 : ℝ)
        · have hft : f t = 0 := Function.notMem_support.mp fun hs ↦ hnot ⟨⟨hs, htI⟩, htU⟩
          exact ht (by rw [indicator_of_mem htI, indicator_of_notMem htU]; simp [hft])
        · exact ht (by rw [indicator_of_notMem htI, indicator_of_notMem htU])
    let J := {pq : ℚ × ℚ // pq.1 < pq.2 ∧ Icc (pq.1 : ℝ) (pq.2 : ℝ) ⊆ U}
    have hunion : (⋃ pq : J, Icc (pq.val.1 : ℝ) (pq.val.2 : ℝ)) = U := by
      ext t; refine ⟨fun h ↦ by obtain ⟨_, ⟨pq, rfl⟩, ht⟩ := h; exact pq.property.2 ht, fun ht ↦ ?_⟩
      obtain ⟨δ, hδ, hB⟩ := Metric.isOpen_iff.mp isOpen_interior t ht
      obtain ⟨q₁, h1, h1'⟩ := exists_rat_btwn (show t - δ < t by linarith)
      obtain ⟨q₂, h2, h2'⟩ := exists_rat_btwn (show t < t + δ by linarith)
      exact mem_iUnion.mpr ⟨⟨(q₁, q₂), Rat.cast_lt.mp (h1'.trans h2), fun s hs ↦ hB (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])⟩,
        ⟨h1'.le, h2.le⟩⟩
    have hdir : Directed (· ⊆ ·) (fun pq : J ↦ Icc (pq.val.1 : ℝ) (pq.val.2 : ℝ)) := fun x y ↦ by
      have haU : ((min x.val.1 y.val.1 : ℚ) : ℝ) ∈ U := by
        rcases min_choice x.val.1 y.val.1 with ha | ha <;> rw [ha]
        · exact x.property.2 (left_mem_Icc.mpr (Rat.cast_le.mpr x.property.1.le))
        · exact y.property.2 (left_mem_Icc.mpr (Rat.cast_le.mpr y.property.1.le))
      have hbU : ((max x.val.2 y.val.2 : ℚ) : ℝ) ∈ U := by
        rcases max_choice x.val.2 y.val.2 with hb | hb <;> rw [hb]
        · exact x.property.2 (right_mem_Icc.mpr (Rat.cast_le.mpr x.property.1.le))
        · exact y.property.2 (right_mem_Icc.mpr (Rat.cast_le.mpr y.property.1.le))
      refine ⟨⟨(min x.val.1 y.val.1, max x.val.2 y.val.2),
        (min_le_left _ _).trans_lt (x.property.1.trans_le (le_max_left _ _)),
        fun _ hs ↦ hS_conv.interior.ordConnected.out haU hbU hs⟩,
        Icc_subset_Icc (Rat.cast_le.mpr (min_le_left _ _)) (Rat.cast_le.mpr (le_max_left _ _)),
        Icc_subset_Icc (Rat.cast_le.mpr (min_le_right _ _)) (Rat.cast_le.mpr (le_max_right _ _))⟩
    conv_lhs =>
      rw [hIoi_eq_U, ← hunion, setLIntegral_iUnion_of_directed (fun t ↦ ENNReal.ofReal (f t)) hdir]
    refine iSup_congr (α := ℝ≥0∞) fun pq ↦ ?_
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        ((hcont.mono pq.property.2).integrableOn_Icc)
        (ae_restrict_of_forall_mem measurableSet_Icc fun t _ ↦ hf_nn t),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
          (Rat.cast_le.mpr pq.property.1.le)]
  set I₁ : ℝ := (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h₁ t)).toReal
  set I₂ : ℝ := (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h₂ t)).toReal
  have hI₁ : 0 < I₁ := ENNReal.toReal_pos hI₁_pos.ne' hI₁_top
  have hI₂ : 0 < I₂ := ENNReal.toReal_pos hI₂_pos.ne' hI₂_top
  set M : ℝ := negPowerMean γ lam I₁ I₂
  have hM : 0 < M := negPowerMean_pos γ hlam0.le hlam1.le hI₁ hI₂
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  have hc_ne : c ≠ ⊤ := ne_top_of_lt hc
  have hc_lt : c.toReal < M := by
    rw [← ENNReal.ofReal_toReal hc_ne] at hc
    exact (ENNReal.ofReal_lt_ofReal_iff hM).mp hc
  set δ : ℝ := max (c.toReal / M) (1 / 2)
  have hδ_pos : 0 < δ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_right _ _)
  have hδ_lt : δ < 1 := max_lt ((div_lt_one hM).mpr hc_lt) (by norm_num)
  have hc_le : c ≤ ENNReal.ofReal (δ * M) := by
    rw [← ENNReal.ofReal_toReal hc_ne]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : c.toReal / M ≤ δ := le_max_left _ _
    exact (div_le_iff₀ hM).mp h1
  have hlt₁_e : ENNReal.ofReal (δ * I₁) < ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h₁ t) := by
    rw [← ENNReal.ofReal_toReal hI₁_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hI₁).mpr (by nlinarith)
  have hlt₂_e : ENNReal.ofReal (δ * I₂) < ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h₂ t) := by
    rw [← ENNReal.ofReal_toReal hI₂_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hI₂).mpr (by nlinarith)
  rw [lintegral_eq_iSup hh₁_nn hh₁_lc] at hlt₁_e
  rw [lintegral_eq_iSup hh₂_nn hh₂_lc] at hlt₂_e
  obtain ⟨pq₁, hn₁⟩ := lt_iSup_iff.mp hlt₁_e
  obtain ⟨pq₂, hn₂⟩ := lt_iSup_iff.mp hlt₂_e
  set c₁ : ℝ := (pq₁.val.1 : ℝ); set d₁ : ℝ := (pq₁.val.2 : ℝ)
  set c₂ : ℝ := (pq₂.val.1 : ℝ); set d₂ : ℝ := (pq₂.val.2 : ℝ)
  have hlt₁ : c₁ < d₁ := Rat.cast_lt.mpr pq₁.property.1
  have hlt₂ : c₂ < d₂ := Rat.cast_lt.mpr pq₂.property.1
  have hU₁ : ∀ t ∈ Icc c₁ d₁, 0 < t ∧ 0 < h₁ t := fun t ht ↦
    ⟨(interior_subset (pq₁.property.2 ht)).2,
      lt_of_le_of_ne (hh₁_nn _) (Ne.symm (interior_subset (pq₁.property.2 ht)).1)⟩
  have hU₂ : ∀ t ∈ Icc c₂ d₂, 0 < t ∧ 0 < h₂ t := fun t ht ↦
    ⟨(interior_subset (pq₂.property.2 ht)).2,
      lt_of_le_of_ne (hh₂_nn _) (Ne.symm (interior_subset (pq₂.property.2 ht)).1)⟩
  have hc₁_pos : 0 < c₁ := (hU₁ c₁ (left_mem_Icc.mpr hlt₁.le)).1
  have hc₂_pos : 0 < c₂ := (hU₂ c₂ (left_mem_Icc.mpr hlt₂.le)).1
  set A₁ : ℝ := ∫ t in c₁..d₁, h₁ t
  set A₂ : ℝ := ∫ t in c₂..d₂, h₂ t
  have hA₁_le : δ * I₁ ≤ A₁ := by
    have hnn : 0 ≤ A₁ := intervalIntegral.integral_nonneg hlt₁.le fun t _ ↦ hh₁_nn t
    exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hn₁.le
  have hA₂_le : δ * I₂ ≤ A₂ := by
    have hnn : 0 ≤ A₂ := intervalIntegral.integral_nonneg hlt₂.le fun t _ ↦ hh₂_nn t
    exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hn₂.le
  have hscale : δ * M ≤ negPowerMean γ lam A₁ A₂ := by
    have hA₁_pos : 0 < A₁ := (mul_pos hδ_pos hI₁).trans_le hA₁_le
    have hA₂_pos : 0 < A₂ := (mul_pos hδ_pos hI₂).trans_le hA₂_le
    have hpow1 : A₁ ^ (-γ) ≤ (δ * I₁) ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hδ_pos hI₁) hA₁_le (neg_nonpos.mpr hγ.le)
    have hpow2 : A₂ ^ (-γ) ≤ (δ * I₂) ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hδ_pos hI₂) hA₂_le (neg_nonpos.mpr hγ.le)
    have hsum_le : lam * A₁ ^ (-γ) + (1 - lam) * A₂ ^ (-γ) ≤
        δ ^ (-γ) * (lam * I₁ ^ (-γ) + (1 - lam) * I₂ ^ (-γ)) := by
      have h1 : (δ * I₁) ^ (-γ) = δ ^ (-γ) * I₁ ^ (-γ) := Real.mul_rpow hδ_pos.le hI₁.le
      have h2 : (δ * I₂) ^ (-γ) = δ ^ (-γ) * I₂ ^ (-γ) := Real.mul_rpow hδ_pos.le hI₂.le
      calc lam * A₁ ^ (-γ) + (1 - lam) * A₂ ^ (-γ)
          ≤ lam * (δ * I₁) ^ (-γ) + (1 - lam) * (δ * I₂) ^ (-γ) :=
            add_le_add (mul_le_mul_of_nonneg_left hpow1 hlam0.le)
              (mul_le_mul_of_nonneg_left hpow2 (sub_nonneg.mpr hlam1.le))
        _ = δ ^ (-γ) * (lam * I₁ ^ (-γ) + (1 - lam) * I₂ ^ (-γ)) := by rw [h1, h2]; ring
    have hdenA_pos : 0 < lam * A₁ ^ (-γ) + (1 - lam) * A₂ ^ (-γ) := by positivity
    have hdenI_pos : 0 < lam * I₁ ^ (-γ) + (1 - lam) * I₂ ^ (-γ) := by positivity
    have hmain := Real.rpow_le_rpow_of_nonpos hdenA_pos hsum_le
      (neg_nonpos.mpr (inv_nonneg.mpr hγ.le))
    rw [Real.mul_rpow (Real.rpow_nonneg hδ_pos.le _) hdenI_pos.le,
      ← Real.rpow_mul hδ_pos.le, neg_mul_neg, mul_inv_cancel₀ hγ.ne', Real.rpow_one] at hmain
    exact hmain
  have hcomp := negPowerMean_compact_le hγ hlam0 hlam1 hc₁_pos hlt₁ hc₂_pos hlt₂
    ((continuousOn_interior_pos_of_logConcave_Ioi hh₁_nn hh₁_lc).mono pq₁.property.2)
    (fun t ht ↦ (hU₁ t ht).2)
    ((continuousOn_interior_pos_of_logConcave_Ioi hh₂_nn hh₂_lc).mono pq₂.property.2)
    (fun t ht ↦ (hU₂ t ht).2)
    (fun r hr s hs ↦ hmix (hU₁ r hr).1 (hU₂ s hs).1 (hU₁ r hr).2 (hU₂ s hs).2)
  exact hc_le.trans ((ENNReal.ofReal_le_ofReal hscale).trans hcomp)

/-- **One-dimensional harmonic-mean integral inequality (Bochner form)**:
under the hypotheses of `negPowerMean_lintegral_Ioi_le` with integrable $h_1, h_2, h_3$ on
$(0, \infty)$ ($h_3 \ge 0$ on $(0, \infty)$) and positive integrals $\int_0^\infty h_1,
\int_0^\infty h_2 > 0$,
$M_{-\gamma}^{(\lambda)}\bigl(\int_0^\infty h_1, \int_0^\infty h_2\bigr) \le \int_0^\infty h_3$. -/
theorem negPowerMean_integral_Ioi_le {γ lam : ℝ} (hγ : 0 < γ)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {h₁ h₂ h₃ : ℝ → ℝ}
    (hh₁_nn : ∀ t, 0 ≤ h₁ t) (hh₂_nn : ∀ t, 0 ≤ h₂ t) (hh₃_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ h₃ t)
    (hh₁_int : IntegrableOn h₁ (Ioi (0 : ℝ)))
    (hh₂_int : IntegrableOn h₂ (Ioi (0 : ℝ)))
    (hh₃_int : IntegrableOn h₃ (Ioi (0 : ℝ)))
    (hh₁_pos : 0 < ∫ t in Ioi (0 : ℝ), h₁ t)
    (hh₂_pos : 0 < ∫ t in Ioi (0 : ℝ), h₂ t)
    (hh₁_lc : TauCeti.LogConcave fun t ↦ ENNReal.ofReal (h₁ t))
    (hh₂_lc : TauCeti.LogConcave fun t ↦ ENNReal.ofReal (h₂ t))
    (hmix : ∀ {r s : ℝ}, 0 < r → 0 < s → 0 < h₁ r → 0 < h₂ s →
      let τ := negPowerMean γ lam r s
      let θ := lam * (τ / r) ^ γ
      h₁ r ^ θ * h₂ s ^ (1 - θ) ≤ h₃ τ) :
    negPowerMean γ lam (∫ t in Ioi (0 : ℝ), h₁ t) (∫ t in Ioi (0 : ℝ), h₂ t) ≤
      ∫ t in Ioi (0 : ℝ), h₃ t := by
  have heq₁ : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h₁ t) =
      ENNReal.ofReal (∫ t in Ioi (0 : ℝ), h₁ t) :=
    (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hh₁_int (Eventually.of_forall hh₁_nn)).symm
  have heq₂ : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h₂ t) =
      ENNReal.ofReal (∫ t in Ioi (0 : ℝ), h₂ t) :=
    (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hh₂_int (Eventually.of_forall hh₂_nn)).symm
  have heq₃ : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h₃ t) =
      ENNReal.ofReal (∫ t in Ioi (0 : ℝ), h₃ t) :=
    (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hh₃_int
      (ae_restrict_of_forall_mem measurableSet_Ioi hh₃_nn)).symm
  have hle := negPowerMean_lintegral_Ioi_le hγ hlam0 hlam1 hh₁_nn hh₂_nn hh₁_lc hh₂_lc
    (by rw [heq₁]; exact ENNReal.ofReal_pos.mpr hh₁_pos) (by rw [heq₁]; exact ENNReal.ofReal_ne_top)
    (by rw [heq₂]; exact ENNReal.ofReal_pos.mpr hh₂_pos) (by rw [heq₂]; exact ENNReal.ofReal_ne_top)
    hmix
  rw [heq₁, heq₂, heq₃, ENNReal.toReal_ofReal hh₁_pos.le, ENNReal.toReal_ofReal hh₂_pos.le,
    ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg measurableSet_Ioi hh₃_nn)] at hle
  exact hle

end NegPowerMean

/-! ### Part 3: Ball-body $L_{-1/p}$-concavity, monotonicity, and volume bounds -/

section BallBodyMonotonicity

/-- **Sharp $L_{-1/p}$-concavity of Keith Ball's ray integral**:
for $p > 0$, log-concave $x \mapsto \mathrm{ofReal}(g(x))$, and $a, b > 0$ with $a + b = 1$,
$\bigl(a I_p(g, x)^{-1/p} + b I_p(g, y)^{-1/p}\bigr)^{-p} \le I_p(g, a x + b y)$,
proved directly from scaling homogeneity and `min_ballBodyIntegral_le_of_logConcave`. -/
theorem ballBodyIntegral_negPowerMean_le_of_logConcave {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {p : ℝ} (hp : 0 < p) {g : E → ℝ}
    (hg : TauCeti.LogConcave fun x ↦ ENNReal.ofReal (g x))
    {x y : E} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx_pos : 0 < ballBodyIntegral p g x) (hx_fin : ballBodyIntegral p g x < ⊤)
    (hy_pos : 0 < ballBodyIntegral p g y) (hy_fin : ballBodyIntegral p g y < ⊤) :
    ENNReal.ofReal (negPowerMean p⁻¹ a (ballBodyIntegral p g x).toReal
        (ballBodyIntegral p g y).toReal) ≤
      ballBodyIntegral p g (a • x + b • y) := by
  set Ix : ℝ := (ballBodyIntegral p g x).toReal
  set Iy : ℝ := (ballBodyIntegral p g y).toReal
  have hIx : 0 < Ix := ENNReal.toReal_pos hx_pos.ne' hx_fin.ne
  have hIy : 0 < Iy := ENNReal.toReal_pos hy_pos.ne' hy_fin.ne
  set α : ℝ := Ix ^ p⁻¹
  set β : ℝ := Iy ^ p⁻¹
  have hα : 0 < α := Real.rpow_pos_of_pos hIx _
  have hβ : 0 < β := Real.rpow_pos_of_pos hIy _
  set den : ℝ := a / α + b / β
  have hden : 0 < den := by positivity
  set τ : ℝ := den⁻¹
  have hτ : 0 < τ := inv_pos.mpr hden
  have hmean_eq : negPowerMean p⁻¹ a Ix Iy = τ ^ p := by
    rw [negPowerMean_def, inv_inv, show 1 - a = b by linarith]
    have hα_neg : α ^ (-1 : ℝ) = Ix ^ (-p⁻¹) := by
      rw [Real.rpow_neg_one, Real.rpow_neg hIx.le]
    have hβ_neg : β ^ (-1 : ℝ) = Iy ^ (-p⁻¹) := by
      rw [Real.rpow_neg_one, Real.rpow_neg hIy.le]
    have hden_eq : a * Ix ^ (-p⁻¹) + b * Iy ^ (-p⁻¹) = den := by
      dsimp [den]
      rw [← hα_neg, ← hβ_neg, Real.rpow_neg_one, Real.rpow_neg_one, div_eq_mul_inv,
        div_eq_mul_inv]
    rw [hden_eq, Real.rpow_neg hden.le, Real.inv_rpow hden.le, inv_eq_one_div, one_div]
  have hIx_unit : ballBodyIntegral p g (α • x) = 1 := by
    rw [ballBodyIntegral_smul hα g x, ← ENNReal.ofReal_toReal hx_fin.ne,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hα.le _)]
    have hmul : α ^ (-p) * Ix = 1 := by
      rw [Real.rpow_neg hα.le, show α ^ p = Ix from Real.rpow_inv_rpow hIx.le hp.ne',
        inv_mul_cancel₀ hIx.ne']
    rw [hmul, ENNReal.ofReal_one]
  have hIy_unit : ballBodyIntegral p g (β • y) = 1 := by
    rw [ballBodyIntegral_smul hβ g y, ← ENNReal.ofReal_toReal hy_fin.ne,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hβ.le _)]
    have hmul : β ^ (-p) * Iy = 1 := by
      rw [Real.rpow_neg hβ.le, show β ^ p = Iy from Real.rpow_inv_rpow hIy.le hp.ne',
        inv_mul_cancel₀ hIy.ne']
    rw [hmul, ENNReal.ofReal_one]
  set lam₁ : ℝ := a * τ / α
  set lam₂ : ℝ := b * τ / β
  have hlam₁ : 0 ≤ lam₁ := by positivity
  have hlam₂ : 0 ≤ lam₂ := by positivity
  have hlam : lam₁ + lam₂ = 1 := by
    calc lam₁ + lam₂ = (a / α + b / β) * τ := by dsimp [lam₁, lam₂]; ring
      _ = den * den⁻¹ := rfl
      _ = 1 := mul_inv_cancel₀ hden.ne'
  have hcomb : lam₁ • (α • x) + lam₂ • (β • y) = τ • (a • x + b • y) := by
    rw [smul_smul, smul_smul, smul_add, smul_smul, smul_smul,
      show lam₁ * α = τ * a by dsimp [lam₁]; field_simp [hα.ne'],
      show lam₂ * β = τ * b by dsimp [lam₂]; field_simp [hβ.ne']]
  have hmin :=
    min_ballBodyIntegral_le_of_logConcave hp hg hlam₁ hlam₂ hlam (x := α • x) (y := β • y)
  rw [hIx_unit, hIy_unit, min_self, hcomb, ballBodyIntegral_smul hτ g (a • x + b • y)] at hmin
  have hcancel : ENNReal.ofReal (τ ^ p) * ENNReal.ofReal (τ ^ (-p)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hτ.le _), ← Real.rpow_add hτ, add_neg_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  have hmul := mul_le_mul_left hmin (ENNReal.ofReal (τ ^ p))
  rw [one_mul] at hmul
  calc ENNReal.ofReal (negPowerMean p⁻¹ a Ix Iy) = ENNReal.ofReal (τ ^ p) := by rw [hmean_eq]
    _ ≤ ENNReal.ofReal (τ ^ (-p)) * ballBodyIntegral p g (a • x + b • y) *
          ENNReal.ofReal (τ ^ p) := hmul
    _ = (ENNReal.ofReal (τ ^ p) * ENNReal.ofReal (τ ^ (-p))) *
          ballBodyIntegral p g (a • x + b • y) := by ring
    _ = ballBodyIntegral p g (a • x + b • y) := by rw [hcancel, one_mul]

private lemma integrableOn_Ioi_rpow_mul_exp_neg {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ p * t ^ (p - 1) * Real.exp (-a * t)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), p * t ^ (p - 1) * Real.exp (-a * t) =
        Real.Gamma (p + 1) / a ^ p := by
  have hint0 : IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * Real.exp (-(a * t))) (Ioi 0) := by
    have heq := Real.integral_rpow_mul_exp_neg_mul_Ioi hp ha
    by_contra hnot
    have hzero : ∫ t : ℝ in Ioi 0, t ^ (p - 1) * Real.exp (-(a * t)) = 0 :=
      MeasureTheory.integral_undef hnot
    rw [hzero] at heq
    have hpos : 0 < (1 / a) ^ p * Real.Gamma p :=
      mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr ha) p) (Real.Gamma_pos_of_pos hp)
    linarith
  have hint : IntegrableOn (fun t : ℝ ↦ p * t ^ (p - 1) * Real.exp (-a * t)) (Ioi 0) :=
    (hint0.const_mul p).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ by
      simp only [neg_mul, mul_assoc])
  refine ⟨hint, ?_⟩
  calc ∫ t in Ioi (0 : ℝ), p * t ^ (p - 1) * Real.exp (-a * t)
      = p * ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-(a * t)) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
            simp only [neg_mul, mul_assoc]
    _ = p * ((1 / a) ^ p * Real.Gamma p) := by
          rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hp ha]
    _ = (p * Real.Gamma p) / a ^ p := by
          rw [one_div, Real.inv_rpow ha.le]; ring
    _ = Real.Gamma (p + 1) / a ^ p := by
          rw [Real.Gamma_add_one hp.ne']

/-- **Normalized 1D exponential crossing inequality (Ball's moment monotonicity)**:
if $f \colon \mathbb{R} \to \mathbb{R}$ is nonnegative with $f(0) = 1$,
`TauCeti.LogConcave (ENNReal.ofReal ∘ f)`, and $0 < p \le q$ with
`IntegrableOn` $t \mapsto r t^{r - 1} f(t)$ on $(0, \infty)$ for $r \in \{p, q\}$, then
$\bigl(\Gamma(q + 1)^{-1} \int_0^\infty q t^{q - 1} f(t)\,dt\bigr)^{1/q} \le
 \bigl(\Gamma(p + 1)^{-1} \int_0^\infty p t^{p - 1} f(t)\,dt\bigr)^{1/p}$. -/
theorem rpow_inv_gamma_integral_Ioi_le_of_logConcave {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    {f : ℝ → ℝ} (hf0 : f 0 = 1) (hf_nn : ∀ t, 0 ≤ f t)
    (hf_lc : TauCeti.LogConcave fun t ↦ ENNReal.ofReal (f t))
    (hintp : IntegrableOn (fun t : ℝ ↦ p * t ^ (p - 1) * f t) (Ioi 0))
    (hintq : IntegrableOn (fun t : ℝ ↦ q * t ^ (q - 1) * f t) (Ioi 0)) :
    ((∫ t in Ioi (0 : ℝ), q * t ^ (q - 1) * f t) / Real.Gamma (q + 1)) ^ q⁻¹ ≤
      ((∫ t in Ioi (0 : ℝ), p * t ^ (p - 1) * f t) / Real.Gamma (p + 1)) ^ p⁻¹ := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  set Ip : ℝ := ∫ t in Ioi (0 : ℝ), p * t ^ (p - 1) * f t
  set Iq : ℝ := ∫ t in Ioi (0 : ℝ), q * t ^ (q - 1) * f t
  have hIp_nn : 0 ≤ Ip :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦ mul_nonneg
      (mul_nonneg hp.le (Real.rpow_nonneg (mem_Ioi.mp ht).le _)) (hf_nn t)
  have hIq_nn : 0 ≤ Iq :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦ mul_nonneg
      (mul_nonneg hq.le (Real.rpow_nonneg (mem_Ioi.mp ht).le _)) (hf_nn t)
  have hΓp : 0 < Real.Gamma (p + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hΓq : 0 < Real.Gamma (q + 1) := Real.Gamma_pos_of_pos (by positivity)
  set Ap : ℝ := (Ip / Real.Gamma (p + 1)) ^ p⁻¹
  set Aq : ℝ := (Iq / Real.Gamma (q + 1)) ^ q⁻¹
  rcases hIq_nn.eq_or_lt with hIq0 | hIq_pos
  · have hAq0 : Aq = 0 := by
      dsimp [Aq]; rw [← hIq0, zero_div, Real.zero_rpow (inv_ne_zero hq.ne')]
    change Aq ≤ Ap
    rw [hAq0]
    exact Real.rpow_nonneg (div_nonneg hIp_nn hΓp.le) _
  have hIp_pos : 0 < Ip := by
    by_contra hnp
    have hIp0 : Ip = 0 := le_antisymm (le_of_not_gt hnp) hIp_nn
    have hae : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), p * t ^ (p - 1) * f t = 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ mul_nonneg
          (mul_nonneg hp.le (Real.rpow_nonneg (mem_Ioi.mp ht).le _)) (hf_nn t)) hintp).mp hIp0
    have hae_q : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), q * t ^ (q - 1) * f t = 0 := by
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with t ht htp
      have ht_pos : 0 < t := mem_Ioi.mp htp
      have hfac : p * t ^ (p - 1) ≠ 0 :=
        mul_ne_zero hp.ne' (Real.rpow_pos_of_pos ht_pos _).ne'
      have hft0 : f t = 0 := (mul_eq_zero.mp ht).resolve_left hfac
      simp [hft0]
    have hIq0 : Iq = 0 := MeasureTheory.integral_eq_zero_of_ae hae_q
    linarith
  have hAp : 0 < Ap := Real.rpow_pos_of_pos (div_pos hIp_pos hΓp) _
  set a : ℝ := Ap⁻¹
  have ha : 0 < a := inv_pos.mpr hAp
  have hIp_eq : Ip = Real.Gamma (p + 1) / a ^ p := by
    have hap : a ^ p = Real.Gamma (p + 1) / Ip := by
      dsimp [a, Ap]
      rw [Real.inv_rpow (Real.rpow_nonneg (div_nonneg hIp_pos.le hΓp.le) _),
        Real.rpow_inv_rpow (div_nonneg hIp_pos.le hΓp.le) hp.ne', inv_div]
    rw [hap, div_div_eq_mul_div, mul_div_cancel_left₀ _ hΓp.ne']
  obtain ⟨hint_ep, hval_ep⟩ := integrableOn_Ioi_rpow_mul_exp_neg hp ha
  obtain ⟨hint_eq, hval_eq⟩ := integrableOn_Ioi_rpow_mul_exp_neg hq ha
  have hdiff_p : ∫ t in Ioi (0 : ℝ), p * t ^ (p - 1) * (f t - Real.exp (-a * t)) = 0 := by
    have hsub : (fun t ↦ p * t ^ (p - 1) * (f t - Real.exp (-a * t))) =
        fun t ↦ p * t ^ (p - 1) * f t - p * t ^ (p - 1) * Real.exp (-a * t) := by
      ext t; ring
    rw [hsub, integral_sub hintp hint_ep, hval_ep, ← hIp_eq, sub_self]
  let T : Set ℝ := {t : ℝ | 0 < t ∧ f t < Real.exp (-a * t)}
  have hT_bdd : BddBelow T := ⟨0, fun _ h ↦ h.1.le⟩
  have hIq_le_exp : Iq ≤ Real.Gamma (q + 1) / a ^ q := by
    by_cases hT : T.Nonempty
    · set t_star : ℝ := sInf T
      have ht_star_nn : 0 ≤ t_star := Real.sInf_nonneg fun _ ht ↦ ht.1.le
      have hge_below : ∀ t ∈ Ioo (0 : ℝ) t_star, Real.exp (-a * t) ≤ f t := by
        intro t ht
        by_contra hbad
        push Not at hbad
        exact not_lt_of_ge (csInf_le hT_bdd ⟨ht.1, hbad⟩) ht.2
      have hle_above : ∀ t ∈ Ioi t_star, f t ≤ Real.exp (-a * t) := by
        intro t ht
        obtain ⟨s, hsT, hst⟩ := (csInf_lt_iff hT_bdd hT).mp ht
        by_contra hbad
        push Not at hbad
        have ht_pos : 0 < t := hsT.1.trans hst
        set lam : ℝ := s / t
        have hlam0 : 0 ≤ lam := div_nonneg hsT.1.le ht_pos.le
        have hlam1 : lam ≤ 1 := (div_le_one ht_pos).mpr hst.le
        have hlc := hf_lc.rpow_mul_rpow_le (x := (0 : ℝ)) (y := t)
          (sub_nonneg.mpr hlam1) hlam0 (sub_add_cancel 1 lam)
        rw [smul_zero, zero_add, smul_eq_mul,
          show lam * t = s by dsimp [lam]; field_simp [ht_pos.ne'],
          hf0, ENNReal.ofReal_one, ENNReal.one_rpow, one_mul,
          ENNReal.ofReal_rpow_of_nonneg (hf_nn t) hlam0,
          ENNReal.ofReal_le_ofReal_iff (hf_nn s)] at hlc
        have hlt : Real.exp (-a * s) < f t ^ lam := by
          have hexp_eq : Real.exp (-a * s) = Real.exp (-a * t) ^ lam := by
            rw [← Real.exp_mul, show (-a * t) * lam = -a * s by
              dsimp [lam]; field_simp [ht_pos.ne']]
          rw [hexp_eq]
          exact Real.rpow_lt_rpow (Real.exp_pos _).le hbad (div_pos hsT.1 ht_pos)
        exact not_lt_of_ge hlc (hsT.2.trans hlt)
      rcases ht_star_nn.eq_or_lt with ht0 | ht_star_pos
      · have hle_ae : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
            q * t ^ (q - 1) * f t ≤ q * t ^ (q - 1) * Real.exp (-a * t) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht' : t ∈ Ioi t_star := by simpa [← ht0] using ht
          exact mul_le_mul_of_nonneg_left (hle_above t ht')
            (mul_nonneg hq.le (Real.rpow_nonneg (mem_Ioi.mp ht).le _))
        exact (integral_mono_ae hintq hint_eq hle_ae).trans_eq hval_eq
      · set c : ℝ := (q / p) * t_star ^ (q - p)
        have hc : 0 ≤ c := by positivity
        have hdiff_q_bound : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
            q * t ^ (q - 1) * (f t - Real.exp (-a * t)) ≤
              c * (p * t ^ (p - 1) * (f t - Real.exp (-a * t))) := by
          have hne : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), t ≠ t_star := by
            rw [ae_iff]
            have hsub : {x : ℝ | ¬x ≠ t_star} ⊆ {t_star} := fun x hx ↦ not_not.mp hx
            exact measure_mono_null hsub (measure_singleton t_star)
          filter_upwards [ae_restrict_mem measurableSet_Ioi, hne] with t ht htne
          have ht_pos : 0 < t := mem_Ioi.mp ht
          rcases lt_or_gt_of_ne htne with hlt | hgt
          · have hfn : 0 ≤ f t - Real.exp (-a * t) := sub_nonneg.mpr (hge_below t ⟨ht_pos, hlt⟩)
            have hpow : t ^ (q - 1) ≤ t_star ^ (q - p) * t ^ (p - 1) := by
              rw [show t ^ (q - 1) = t ^ (q - p) * t ^ (p - 1) by
                rw [← Real.rpow_add ht_pos]; congr 1; ring]
              exact mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow ht_pos.le hlt.le (sub_nonneg.mpr hpq))
                (Real.rpow_nonneg ht_pos.le _)
            have hfac : q * t ^ (q - 1) ≤ c * (p * t ^ (p - 1)) := by
              calc q * t ^ (q - 1) ≤ q * (t_star ^ (q - p) * t ^ (p - 1)) :=
                    mul_le_mul_of_nonneg_left hpow hq.le
                _ = c * (p * t ^ (p - 1)) := by dsimp [c]; field_simp [hp.ne']
            exact (mul_le_mul_of_nonneg_right hfac hfn).trans_eq (mul_assoc _ _ _)
          · have hfn : f t - Real.exp (-a * t) ≤ 0 := sub_nonpos.mpr (hle_above t hgt)
            have hpow : t_star ^ (q - p) * t ^ (p - 1) ≤ t ^ (q - 1) := by
              rw [show t ^ (q - 1) = t ^ (q - p) * t ^ (p - 1) by
                rw [← Real.rpow_add ht_pos]; congr 1; ring]
              exact mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow ht_star_pos.le hgt.le (sub_nonneg.mpr hpq))
                (Real.rpow_nonneg ht_pos.le _)
            have hfac : c * (p * t ^ (p - 1)) ≤ q * t ^ (q - 1) := by
              calc c * (p * t ^ (p - 1)) = q * (t_star ^ (q - p) * t ^ (p - 1)) := by
                    dsimp [c]; field_simp [hp.ne']
                _ ≤ q * t ^ (q - 1) := mul_le_mul_of_nonneg_left hpow hq.le
            nlinarith
        have hint_diff_p : IntegrableOn
            (fun t : ℝ ↦ c * (p * t ^ (p - 1) * (f t - Real.exp (-a * t)))) (Ioi 0) :=
          ((hintp.sub hint_ep).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ by
            simp only [Pi.sub_apply]; ring)).const_mul c
        have hint_diff_q : IntegrableOn
            (fun t : ℝ ↦ q * t ^ (q - 1) * (f t - Real.exp (-a * t))) (Ioi 0) :=
          (hintq.sub hint_eq).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ by
            simp only [Pi.sub_apply]; ring)
        have hle_int := integral_mono_ae hint_diff_q hint_diff_p hdiff_q_bound
        rw [integral_const_mul, hdiff_p, mul_zero] at hle_int
        have hsub : (fun t ↦ q * t ^ (q - 1) * (f t - Real.exp (-a * t))) =
            fun t ↦ q * t ^ (q - 1) * f t - q * t ^ (q - 1) * Real.exp (-a * t) := by
          ext t; ring
        rw [hsub, integral_sub hintq hint_eq, hval_eq, sub_nonpos] at hle_int
        exact hle_int
    · have hge : ∀ t ∈ Ioi (0 : ℝ), Real.exp (-a * t) ≤ f t := by
        intro t ht
        by_contra hbad
        push Not at hbad
        exact hT ⟨t, ht, hbad⟩
      have hae : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
          p * t ^ (p - 1) * (f t - Real.exp (-a * t)) = 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ mul_nonneg
            (mul_nonneg hp.le (Real.rpow_nonneg (mem_Ioi.mp ht).le _))
            (sub_nonneg.mpr (hge t ht)))
          ((hintp.sub hint_ep).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ by
            simp only [Pi.sub_apply]; ring))).mp hdiff_p
      have hae_q : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
          q * t ^ (q - 1) * f t = q * t ^ (q - 1) * Real.exp (-a * t) := by
        filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with t ht htp
        have hfac : p * t ^ (p - 1) ≠ 0 :=
          mul_ne_zero hp.ne' (Real.rpow_pos_of_pos (mem_Ioi.mp htp) _).ne'
        have hft : f t = Real.exp (-a * t) := sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hfac)
        rw [hft]
      exact (integral_congr_ae hae_q |>.trans hval_eq).le
  have hIq_div : Iq / Real.Gamma (q + 1) ≤ a ^ (-q) := by
    rw [div_le_iff₀ hΓq] at *
    calc Iq ≤ Real.Gamma (q + 1) / a ^ q := hIq_le_exp
      _ = a ^ (-q) * Real.Gamma (q + 1) := by rw [Real.rpow_neg ha.le, div_eq_mul_inv, mul_comm]
  have hrpow := Real.rpow_le_rpow (div_nonneg hIq_nn hΓq.le) hIq_div (inv_nonneg.mpr hq.le)
  have ha_inv : (a ^ (-q)) ^ q⁻¹ = Ap := by
    rw [← Real.rpow_mul ha.le, neg_mul, mul_inv_cancel₀ hq.ne', Real.rpow_neg_one, inv_inv]
  exact hrpow.trans_eq ha_inv

/-- **Normalized inclusion monotonicity of ball bodies for log-concave $g$**:
if $0 < p \le q$ and $g \colon E \to \mathbb{R}$ is nonnegative with $0 < g(0)$ and
log-concave $x \mapsto \mathrm{ofReal}(g(x))$, then
$\Gamma(q + 1)^{-1/q} K_q(g) \subseteq \Gamma(p + 1)^{-1/p} K_p(g)$,
and for every direction $x \in E$ with integrable $p$- and $q$-ray moments,
$\bigl(I_q(g, x) / (g(0)\,\Gamma(q + 1))\bigr)^{1/q} \le
 \bigl(I_p(g, x) / (g(0)\,\Gamma(p + 1))\bigr)^{1/p}$. -/
theorem ballBodyIntegral_rpow_inv_gamma_le_of_logConcave {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {g : E → ℝ} (hg0 : 0 < g 0)
    (hg_nn : ∀ x, 0 ≤ g x)
    (hg : TauCeti.LogConcave fun x ↦ ENNReal.ofReal (g x))
    {x : E}
    (hintp : IntegrableOn (fun t : ℝ ↦ p * t ^ (p - 1) * g (t • x)) (Ioi 0))
    (hintq : IntegrableOn (fun t : ℝ ↦ q * t ^ (q - 1) * g (t • x)) (Ioi 0)) :
    ((ballBodyIntegral q g x).toReal / (g 0 * Real.Gamma (q + 1))) ^ q⁻¹ ≤
      ((ballBodyIntegral p g x).toReal / (g 0 * Real.Gamma (p + 1))) ^ p⁻¹ := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  let f : ℝ → ℝ := fun t ↦ g (t • x) / g 0
  have hf0 : f 0 = 1 := by simp [f, hg0.ne']
  have hf_nn : ∀ t, 0 ≤ f t := fun t ↦ div_nonneg (hg_nn _) hg0.le
  have hf_lc : TauCeti.LogConcave fun t ↦ ENNReal.ofReal (f t) := by
    have hL : TauCeti.LogConcave fun t : ℝ ↦ ENNReal.ofReal (g (t • x)) :=
      TauCeti.logConcave_def.mpr fun t₁ t₂ a b ha hb hab ↦ by
        simpa only [smul_eq_mul, add_smul, mul_smul] using
          hg.rpow_mul_rpow_le (x := t₁ • x) (y := t₂ • x) ha hb hab
    have hc : TauCeti.LogConcave fun _ : ℝ ↦ ENNReal.ofReal (g 0)⁻¹ :=
      TauCeti.logConcave_const (E := ℝ) (ENNReal.ofReal (g 0)⁻¹)
    have hmul : (fun t : ℝ ↦ ENNReal.ofReal (f t)) =
        (fun _ : ℝ ↦ ENNReal.ofReal (g 0)⁻¹) * (fun t : ℝ ↦ ENNReal.ofReal (g (t • x))) := by
      ext t; dsimp [f]; rw [div_eq_mul_inv, mul_comm, ENNReal.ofReal_mul (inv_nonneg.mpr hg0.le)]
    rw [hmul]
    exact hc.mul hL
  have hint_fn : ∀ {r : ℝ}, 0 < r →
      IntegrableOn (fun t : ℝ ↦ r * t ^ (r - 1) * g (t • x)) (Ioi 0) →
      IntegrableOn (fun t : ℝ ↦ r * t ^ (r - 1) * f t) (Ioi 0) ∧
        (∫ t in Ioi (0 : ℝ), r * t ^ (r - 1) * f t) / Real.Gamma (r + 1) =
          (ballBodyIntegral r g x).toReal / (g 0 * Real.Gamma (r + 1)) := fun {r} hr hintr ↦ by
    have hintf : IntegrableOn (fun t : ℝ ↦ r * t ^ (r - 1) * f t) (Ioi 0) :=
      (hintr.div_const (g 0)).congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ by dsimp [f]; ring)
    refine ⟨hintf, ?_⟩
    rw [show (fun t : ℝ ↦ r * t ^ (r - 1) * f t) =
        fun t ↦ (r * t ^ (r - 1) * g (t • x)) / g 0 from funext fun _ ↦ by dsimp [f]; ring,
      integral_div, ← toReal_ballBodyIntegral_eq_integral hr (fun _ _ ↦ hg_nn _) hintr,
      div_div]
  obtain ⟨hintfp, hvalp⟩ := hint_fn hp hintp
  obtain ⟨hintfq, hvalq⟩ := hint_fn hq hintq
  have hle := rpow_inv_gamma_integral_Ioi_le_of_logConcave hp hpq hf0 hf_nn hf_lc hintfp hintfq
  rwa [hvalp, hvalq] at hle

/-- **Normalized inclusion monotonicity of `ballBody` for log-concave $g$**:
if $0 < p \le q$ and $g \colon E \to \mathbb{R}$ is nonnegative with $0 < g(0)$ and
log-concave $x \mapsto \mathrm{ofReal}(g(x))$, then
$\Gamma(q + 1)^{-1/q} K_q(g) \subseteq \Gamma(p + 1)^{-1/p} K_p(g)$,
i.e. $x \in K_q(g) \implies \bigl(\Gamma(p + 1)^{1/p} / \Gamma(q + 1)^{1/q}\bigr) x \in K_p(g)$. -/
theorem ballBody_norm_subset_of_logConcave {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {g : E → ℝ} (hg0 : 0 < g 0)
    (hg_nn : ∀ x, 0 ≤ g x)
    (hg : TauCeti.LogConcave fun x ↦ ENNReal.ofReal (g x))
    {x : E} (hx : x ∈ ballBody q g)
    (hintp : IntegrableOn (fun t : ℝ ↦ p * t ^ (p - 1) * g (t • x)) (Ioi 0))
    (hintq : IntegrableOn (fun t : ℝ ↦ q * t ^ (q - 1) * g (t • x)) (Ioi 0)) :
    (Real.Gamma (p + 1) ^ p⁻¹ / Real.Gamma (q + 1) ^ q⁻¹) • x ∈ ballBody p g := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hΓp : 0 < Real.Gamma (p + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hΓq : 0 < Real.Gamma (q + 1) := Real.Gamma_pos_of_pos (by positivity)
  set c : ℝ := Real.Gamma (p + 1) ^ p⁻¹ / Real.Gamma (q + 1) ^ q⁻¹
  have hc : 0 < c := by positivity
  have hfin_p := ballBodyIntegral_lt_top_of_integrableOn hp (fun _ _ ↦ hg_nn _) hintp
  have hfin_q := ballBodyIntegral_lt_top_of_integrableOn hq (fun _ _ ↦ hg_nn _) hintq
  rw [smul_mem_ballBody_iff hc, ← ENNReal.ofReal_toReal hfin_p.ne,
    ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
  have hratio_ge : 1 ≤ ((ballBodyIntegral q g x).toReal / (g 0 * Real.Gamma (q + 1))) ^ q⁻¹ *
      (Real.Gamma (q + 1)) ^ q⁻¹ := by
    have h1 : 1 ≤ (ballBodyIntegral q g x).toReal / g 0 := by
      have hx' := hx
      rw [mem_ballBody_iff, ← ENNReal.ofReal_toReal hfin_q.ne,
        ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hx'
      exact (one_le_div hg0).mpr hx'
    have h2 : (ballBodyIntegral q g x).toReal / g 0 =
        ((ballBodyIntegral q g x).toReal / (g 0 * Real.Gamma (q + 1))) * Real.Gamma (q + 1) := by
      field_simp [hg0.ne', hΓq.ne']
    have hpow := Real.rpow_le_rpow zero_le_one h1 (inv_nonneg.mpr hq.le)
    rw [Real.one_rpow, h2,
      Real.mul_rpow (div_nonneg ENNReal.toReal_nonneg (mul_pos hg0 hΓq).le) hΓq.le] at hpow
    exact hpow
  have hmon := ballBodyIntegral_rpow_inv_gamma_le_of_logConcave hp hpq hg0 hg_nn hg hintp hintq
  have h1 : (Real.Gamma (q + 1)) ^ (-q⁻¹) ≤
      ((ballBodyIntegral p g x).toReal / (g 0 * Real.Gamma (p + 1))) ^ p⁻¹ := by
    have h' := mul_le_mul_of_nonneg_right hmon (Real.rpow_nonneg hΓq.le q⁻¹)
    have hle' := hratio_ge.trans (by
      calc ((ballBodyIntegral q g x).toReal / (g 0 * Real.Gamma (q + 1))) ^ q⁻¹ *
              (Real.Gamma (q + 1)) ^ q⁻¹
          ≤ ((ballBodyIntegral p g x).toReal / (g 0 * Real.Gamma (p + 1))) ^ p⁻¹ *
              (Real.Gamma (q + 1)) ^ q⁻¹ := h')
    calc (Real.Gamma (q + 1)) ^ (-q⁻¹)
        = 1 * ((Real.Gamma (q + 1)) ^ q⁻¹)⁻¹ := by rw [one_mul, Real.rpow_neg hΓq.le]
      _ ≤ (((ballBodyIntegral p g x).toReal / (g 0 * Real.Gamma (p + 1))) ^ p⁻¹ *
            (Real.Gamma (q + 1)) ^ q⁻¹) * ((Real.Gamma (q + 1)) ^ q⁻¹)⁻¹ :=
          mul_le_mul_of_nonneg_right hle' (inv_nonneg.mpr (Real.rpow_nonneg hΓq.le q⁻¹))
      _ = ((ballBodyIntegral p g x).toReal / (g 0 * Real.Gamma (p + 1))) ^ p⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hΓq _).ne', mul_one]
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hΓq.le _) h1 hp.le
  rw [← Real.rpow_mul hΓq.le,
    Real.rpow_inv_rpow (div_nonneg ENNReal.toReal_nonneg (mul_pos hg0 hΓp).le) hp.ne'] at hrpow
  have hc_pow : c ^ p = Real.Gamma (p + 1) * (Real.Gamma (q + 1)) ^ (-q⁻¹ * p) := by
    dsimp [c]
    rw [Real.div_rpow (Real.rpow_nonneg hΓp.le _) (Real.rpow_nonneg hΓq.le _),
      Real.rpow_inv_rpow hΓp.le hp.ne', ← Real.rpow_mul hΓq.le, div_eq_mul_inv,
      ← Real.rpow_neg hΓq.le, neg_mul]
  have hr2 : (Real.Gamma (q + 1)) ^ (-q⁻¹ * p) * (g 0 * Real.Gamma (p + 1)) ≤
      (ballBodyIntegral p g x).toReal := (le_div_iff₀ (mul_pos hg0 hΓp)).mp hrpow
  rw [hc_pow]
  linarith

end BallBodyMonotonicity

end Convex
