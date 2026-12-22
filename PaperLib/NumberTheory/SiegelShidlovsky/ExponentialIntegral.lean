module

public import PaperLib.NumberTheory.SiegelShidlovsky.Defs
public import PaperLib.NumberTheory.SiegelShidlovsky.DiffEq
public import Mathlib.NumberTheory.Chebyshev

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.NumberTheory.LcmUpto

/-!
# The Entire Exponential-Integral Series, $E$-Function Property, and Functional Independence

This module formalizes the real and complex entire exponential-integral power series
$S(x) = \sum_{n=0}^{\infty} \frac{x^{n+1}}{(n + 1)(n + 1)!}$ and
$E(z) = \sum_{n=0}^{\infty} \frac{z^{n+1}}{(n + 1)(n + 1)!}$, establishes their absolute
convergence, positivity on $(0, \infty)$, real-complex compatibility, entire differentiability, and
cleared differential equations $x S'(x) = \exp(x) - 1$ and $z E'(z) = \exp(z) - 1$, proves
subfactorial growth of `Nat.lcmUpto` via Chebyshev's bound $\psi(n) = \log \mathrm{lcm}(1, \dots, n)
\le (\log 4 + 4) n \le 6 n$ to show that $E(z)$ is a Siegel $E$-function over $\mathbb{Q}$, and
proves unconditionally via prolonged differential elimination and Wronskian root-multiplicity
analysis (Fel'dman–Shidlovskii 1967, §5) that $(\exp(z), E(z))$ satisfies a canonical rank-$2$
cleared inhomogeneous linear differential system over $\mathbb{C}[z]$ and is functionally
algebraically independent over $\mathbb{C}(z)$.

## Main declarations

- `Real.expIntegralSeries`, `Real.le_expIntegralSeries`, `Real.expIntegralSeries_pos`,
  `Real.hasDerivAt_expIntegralSeries_tsum`, `Real.differentiable_expIntegralSeries`,
  `Real.mul_deriv_expIntegralSeries`: real entire exponential-integral series $S(x)$, lower bound
  $S(x) \ge x$ on $[0, \infty)$, positivity, derivative, and $x S'(x) = \exp(x) - 1$.
- `Nat.log_lcmUpto_le`, `Nat.lcmUpto_le_exp_six_mul`, `Nat.exists_lcmUpto_subfactorial_growth`:
  Chebyshev bound on $\log \mathrm{lcm}(1, \dots, n)$, $\mathrm{lcm}(1, \dots, n) \le e^{6 n}$, and
  subfactorial growth $\mathrm{lcm}(1, \dots, n) \le C (n + 1)^{\varepsilon n}$.
- `SiegelShidlovsky.complexExpIntegralSeries`, `SiegelShidlovsky.complexExpIntegralSeries_ofReal`,
  `SiegelShidlovsky.differentiable_complexExpIntegralSeries`,
  `SiegelShidlovsky.mul_deriv_complexExpIntegralSeries`,
  `SiegelShidlovsky.isSiegelEFunction_complexExpIntegralSeries`: complex entire
  exponential-integral series $E(z)$, real bridge, entire differentiability,
  $z E'(z) = \exp(z) - 1$, and Siegel $E$-function property.
- `SiegelShidlovsky.expIntegralSystemMatrix`, `SiegelShidlovsky.expIntegralSystemInhom`,
  `SiegelShidlovsky.isSiegelEFunction_exp_and_complexExpIntegralSeries`,
  `SiegelShidlovsky.satisfiesClearedLinearDiffEq_exp_and_complexExpIntegralSeries`,
  `SiegelShidlovsky.isAlgIndepOverRatFunc_exp_and_complexExpIntegralSeries`: rank-$2$ cleared
  inhomogeneous differential system and functional algebraic independence over $\mathbb{C}(z)$.
-/

@[expose] public section

section ExpIntegralSeriesCalculus

open Finset Filter Set
open scoped Topology

private lemma summable_norm_expIntegralTerm {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    Summable (fun n : ℕ ↦ ‖z ^ (n + 1) / (((n + 1 : ℕ) : 𝕜) * ((n + 1).factorial : 𝕜))‖) := by
  have hexp : Summable (fun n : ℕ ↦ ‖z‖ ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial ‖z‖)
  refine hexp.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  have hfac_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [norm_div, norm_pow, norm_mul, RCLike.norm_natCast, RCLike.norm_natCast]
  exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg z) _) hfac_pos
    (le_mul_of_one_le_left hfac_pos.le (by exact_mod_cast Nat.succ_pos n))

private lemma summable_expIntegralDerivTerm {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    Summable (fun n : ℕ ↦ z ^ n / ((n + 1).factorial : 𝕜)) := by
  refine Summable.of_norm ((Real.summable_pow_div_factorial ‖z‖).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  rw [norm_div, norm_pow, RCLike.norm_natCast]
  exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg z) n)
    (Nat.cast_pos.mpr (Nat.factorial_pos n))
    (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ n)))

private lemma hasDerivAt_expIntegralTsum {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    HasDerivAt
      (fun w : 𝕜 ↦ ∑' n : ℕ, w ^ (n + 1) / (((n + 1 : ℕ) : 𝕜) * ((n + 1).factorial : 𝕜)))
      (∑' n : ℕ, z ^ n / ((n + 1).factorial : 𝕜)) z := by
  let R : ℝ := ‖z‖ + 1
  have hR : 0 < R := by positivity
  refine hasDerivAt_tsum_of_isPreconnected (summable_expIntegralDerivTerm R)
    Metric.isOpen_ball (convex_ball 0 R).isPreconnected
    (g := fun (n : ℕ) (w : 𝕜) ↦ w ^ (n + 1) / (((n + 1 : ℕ) : 𝕜) * ((n + 1).factorial : 𝕜)))
    (g' := fun (n : ℕ) (w : 𝕜) ↦ w ^ n / ((n + 1).factorial : 𝕜))
    (y₀ := 0) ?_ ?_ (Metric.mem_ball_self hR)
    (summable_norm_expIntegralTerm (0 : 𝕜)).of_norm (by simp [Metric.mem_ball, R])
  · intro n w _
    have hd : HasDerivAt (fun u : 𝕜 ↦ u ^ (n + 1)) (((n + 1 : ℕ) : 𝕜) * w ^ n) w :=
      hasDerivAt_pow (n + 1) w
    refine (hd.div_const (((n + 1 : ℕ) : 𝕜) * ((n + 1).factorial : 𝕜))).congr_deriv ?_
    have hn1 : ((n + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hfac : ((n + 1).factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hn1, hfac]
  · intro n w hw
    rw [norm_div, norm_pow, RCLike.norm_natCast]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw).le n) (Nat.cast_nonneg _)

private lemma mul_tsum_expIntegralDerivTerm {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    z * (∑' n : ℕ, z ^ n / ((n + 1).factorial : 𝕜)) = NormedSpace.exp z - 1 := by
  have hexp : HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : 𝕜)) (NormedSpace.exp z) :=
    NormedSpace.expSeries_div_hasSum_exp z
  have hshift : HasSum (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1).factorial : 𝕜))
      (NormedSpace.exp z - 1) := by
    simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hexp
  have heq : (fun n : ℕ ↦ z * (z ^ n / ((n + 1).factorial : 𝕜))) =
      fun n : ℕ ↦ z ^ (n + 1) / ((n + 1).factorial : 𝕜) := by
    ext n; rw [pow_succ']; ring
  rw [← ((summable_expIntegralDerivTerm z).hasSum.mul_left z).tsum_eq, heq]
  exact hshift.tsum_eq

namespace Real

/-- Real entire exponential-integral series
$S(x) = \sum_{n=0}^\infty \frac{x^{n+1}}{(n + 1)(n + 1)!}$, representing the entire analytic part
of the classical exponential integral $\mathrm{Ei}(x) - \gamma - \log x$ on $(0, \infty)$. -/
noncomputable def expIntegralSeries (x : ℝ) : ℝ :=
  ∑' n : ℕ, x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))

/-- Definitional unfolding lemma for `Real.expIntegralSeries`. -/
lemma expIntegralSeries_def :
    expIntegralSeries =
      fun x : ℝ ↦ ∑' n : ℕ, x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)) := rfl

/-- Pointwise `tsum` evaluation of `Real.expIntegralSeries`. -/
@[simp, grind =]
lemma expIntegralSeries_apply (x : ℝ) :
    expIntegralSeries x =
      ∑' n : ℕ, x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)) := rfl

/-- At the origin $x = 0$, the real exponential-integral series vanishes: $S(0) = 0$. -/
theorem expIntegralSeries_zero : expIntegralSeries 0 = 0 := by simp

/-- Absolute summability of the series defining `Real.expIntegralSeries` for every
$x \in \mathbb{R}$. -/
theorem summable_abs_expIntegralSeries_term (x : ℝ) :
    Summable (fun n : ℕ ↦ |x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))|) := by
  simpa only [Real.norm_eq_abs] using summable_norm_expIntegralTerm x

/-- Unconditional summability of the terms of `Real.expIntegralSeries` for every
$x \in \mathbb{R}$. -/
theorem summable_expIntegralSeries_term (x : ℝ) :
    Summable (fun n : ℕ ↦ x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))) :=
  (summable_abs_expIntegralSeries_term x).of_abs

/-- `HasSum` characterization of `Real.expIntegralSeries` for every $x \in \mathbb{R}$. -/
theorem hasSum_expIntegralSeries (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)))
      (expIntegralSeries x) :=
  (summable_expIntegralSeries_term x).hasSum

/-- Lower bound $S(x) \ge x$ for every nonnegative real number $x \ge 0$, obtained from the $n = 0$
term of the nonnegative series `Real.expIntegralSeries`. -/
theorem le_expIntegralSeries {x : ℝ} (hx : 0 ≤ x) : x ≤ expIntegralSeries x := by
  rw [expIntegralSeries_apply]
  simpa using (summable_expIntegralSeries_term x).le_tsum 0 fun n _ ↦ by positivity

/-- Strict positivity $S(x) > 0$ of `Real.expIntegralSeries` for every positive real argument
$x > 0$. -/
theorem expIntegralSeries_pos {x : ℝ} (hx : 0 < x) : 0 < expIntegralSeries x :=
  hx.trans_le (le_expIntegralSeries hx.le)

/-- Summability of the termwise derivative series $\sum_{n=0}^\infty \frac{x^n}{(n + 1)!}$ of
`Real.expIntegralSeries` for every $x \in \mathbb{R}$. -/
theorem summable_expIntegralSeries_deriv_term (x : ℝ) :
    Summable (fun n : ℕ ↦ x ^ n / ((n + 1).factorial : ℝ)) :=
  summable_expIntegralDerivTerm x

/-- Term-by-term real derivative of `Real.expIntegralSeries`:
$S'(x) = \sum_{n=0}^\infty \frac{x^n}{(n + 1)!}$ for all $x \in \mathbb{R}$. -/
theorem hasDerivAt_expIntegralSeries_tsum (x : ℝ) :
    HasDerivAt expIntegralSeries (∑' n : ℕ, x ^ n / ((n + 1).factorial : ℝ)) x :=
  hasDerivAt_expIntegralTsum x

/-- The real exponential-integral series `Real.expIntegralSeries` is differentiable on all of
$\mathbb{R}$. -/
theorem differentiable_expIntegralSeries : Differentiable ℝ expIntegralSeries :=
  fun x ↦ (hasDerivAt_expIntegralSeries_tsum x).differentiableAt

/-- Cleared first-order differential equation $x S'(x) = \exp(x) - 1$ for
`Real.expIntegralSeries` on all of $\mathbb{R}$. -/
theorem mul_deriv_expIntegralSeries (x : ℝ) :
    x * deriv expIntegralSeries x = Real.exp x - 1 := by
  rw [(hasDerivAt_expIntegralSeries_tsum x).deriv, Real.exp_eq_exp_ℝ]
  exact mul_tsum_expIntegralDerivTerm x

end Real

end ExpIntegralSeriesCalculus

section LcmUptoGrowth

namespace Nat

private lemma log_four_lt_two : Real.log 4 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hsq : (2 : ℝ) * 2 < Real.exp 1 * Real.exp 1 := by nlinarith
  rw [← Real.exp_add] at hsq
  norm_num at hsq; exact hsq

/-- Chebyshev logarithmic upper bound for the least common multiple `Nat.lcmUpto n` of
$\{1, \dots, n\}$: $\log \mathrm{lcm}(1, \dots, n) = \psi(n) \le (\log 4 + 4) n$ for all
$n \in \mathbb{N}$. -/
theorem log_lcmUpto_le (n : ℕ) :
    Real.log (Nat.lcmUpto n : ℝ) ≤ (Real.log 4 + 4) * (n : ℝ) := by
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)

/-- Exponential upper bound $\mathrm{lcm}(1, \dots, n) \le \exp(6 n)$ for all $n \in \mathbb{N}$. -/
theorem lcmUpto_le_exp_six_mul (n : ℕ) :
    (Nat.lcmUpto n : ℝ) ≤ Real.exp (6 * (n : ℝ)) := by
  rw [← Real.log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.lcmUpto_pos n))]
  calc Real.log (Nat.lcmUpto n : ℝ)
    _ ≤ (Real.log 4 + 4) * (n : ℝ) := Nat.log_lcmUpto_le n
    _ ≤ 6 * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [log_four_lt_two]) (Nat.cast_nonneg n)

/-- Subfactorial growth of `Nat.lcmUpto`: for every real $\varepsilon > 0$, there exists $C > 0$
such that $\mathrm{lcm}(1, \dots, n) \le C (n + 1)^{\varepsilon n}$ for all $n \in \mathbb{N}$. -/
theorem exists_lcmUpto_subfactorial_growth (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (Nat.lcmUpto n : ℝ) ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (6 / ε))
  refine ⟨Real.exp (6 * (N : ℝ)), Real.exp_pos _, fun n ↦ ?_⟩
  have hlcm := Nat.lcmUpto_le_exp_six_mul n
  rcases lt_or_ge n N with hlt | hge
  · have hexp_le : Real.exp (6 * (n : ℝ)) ≤ Real.exp (6 * (N : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlt.le) (by norm_num))
    have hrpow_ge : (1 : ℝ) ≤ (n + 1 : ℝ) ^ (ε * (n : ℝ)) :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n])
        (mul_nonneg hε.le (Nat.cast_nonneg n))
    calc (Nat.lcmUpto n : ℝ)
      _ ≤ Real.exp (6 * (N : ℝ)) * 1 := by linarith
      _ ≤ Real.exp (6 * (N : ℝ)) * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hrpow_ge (Real.exp_nonneg _)
  · have hlt_n1 : Real.exp (6 / ε) < (n + 1 : ℝ) :=
      hN.trans_le (by linarith [Nat.cast_le (α := ℝ).mpr hge])
    have hlog : 6 / ε < Real.log (n + 1 : ℝ) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlt_n1
    have h6 : 6 < ε * Real.log (n + 1 : ℝ) := by rwa [div_lt_iff₀ hε, mul_comm] at hlog
    have hexp_rpow : Real.exp (6 * (n : ℝ)) ≤ (n + 1 : ℝ) ^ (ε * (n : ℝ)) := by
      rw [Real.rpow_def_of_pos (by positivity)]
      refine Real.exp_le_exp.mpr ?_
      calc 6 * (n : ℝ)
        _ ≤ (ε * Real.log (n + 1 : ℝ)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right h6.le (Nat.cast_nonneg n)
        _ = Real.log (n + 1 : ℝ) * (ε * (n : ℝ)) := by ring
    have hC1 : (1 : ℝ) ≤ Real.exp (6 * (N : ℝ)) :=
      Real.one_le_exp (mul_nonneg (by norm_num) (Nat.cast_nonneg N))
    calc (Nat.lcmUpto n : ℝ)
      _ ≤ 1 * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := by linarith
      _ ≤ Real.exp (6 * (N : ℝ)) * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hC1 (by positivity)

end Nat

end LcmUptoGrowth

section ComplexExpIntegralSeries

open Finset Filter Set
open scoped Topology

namespace SiegelShidlovsky

/-- Complex entire exponential-integral series
$E(z) = \sum_{n=0}^\infty \frac{z^{n+1}}{(n + 1)(n + 1)!}$. -/
noncomputable def complexExpIntegralSeries (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ (n + 1) / (((n + 1 : ℕ) : ℂ) * ((n + 1).factorial : ℂ))

/-- Definitional unfolding lemma for `SiegelShidlovsky.complexExpIntegralSeries`. -/
lemma complexExpIntegralSeries_def :
    complexExpIntegralSeries =
      fun z : ℂ ↦ ∑' n : ℕ, z ^ (n + 1) / (((n + 1 : ℕ) : ℂ) * ((n + 1).factorial : ℂ)) := rfl

/-- Pointwise `tsum` evaluation of `SiegelShidlovsky.complexExpIntegralSeries`. -/
@[simp, grind =]
lemma complexExpIntegralSeries_apply (z : ℂ) :
    complexExpIntegralSeries z =
      ∑' n : ℕ, z ^ (n + 1) / (((n + 1 : ℕ) : ℂ) * ((n + 1).factorial : ℂ)) := rfl

/-- At the origin $z = 0$, the complex exponential-integral series vanishes: $E(0) = 0$. -/
theorem complexExpIntegralSeries_zero : complexExpIntegralSeries 0 = 0 := by simp

/-- Absolute summability of the series defining `SiegelShidlovsky.complexExpIntegralSeries` for
every $z \in \mathbb{C}$. -/
theorem summable_norm_complexExpIntegralSeries_term (z : ℂ) :
    Summable (fun n : ℕ ↦ ‖z ^ (n + 1) / (((n + 1 : ℕ) : ℂ) * ((n + 1).factorial : ℂ))‖) :=
  summable_norm_expIntegralTerm z

/-- Unconditional summability of the terms of `SiegelShidlovsky.complexExpIntegralSeries` for every
$z \in \mathbb{C}$. -/
theorem summable_complexExpIntegralSeries_term (z : ℂ) :
    Summable (fun n : ℕ ↦ z ^ (n + 1) / (((n + 1 : ℕ) : ℂ) * ((n + 1).factorial : ℂ))) :=
  (summable_norm_complexExpIntegralSeries_term z).of_norm

/-- `HasSum` characterization of `SiegelShidlovsky.complexExpIntegralSeries` for every
$z \in \mathbb{C}$. -/
theorem hasSum_complexExpIntegralSeries (z : ℂ) :
    HasSum (fun n : ℕ ↦ z ^ (n + 1) / (((n + 1 : ℕ) : ℂ) * ((n + 1).factorial : ℂ)))
      (complexExpIntegralSeries z) :=
  (summable_complexExpIntegralSeries_term z).hasSum

/-- Summability of the termwise derivative series $\sum_{n=0}^\infty \frac{z^n}{(n + 1)!}$ of
`SiegelShidlovsky.complexExpIntegralSeries` for every $z \in \mathbb{C}$. -/
theorem summable_complexExpIntegralSeries_deriv_term (z : ℂ) :
    Summable (fun n : ℕ ↦ z ^ n / ((n + 1).factorial : ℂ)) :=
  summable_expIntegralDerivTerm z

/-- Term-by-term complex derivative of `SiegelShidlovsky.complexExpIntegralSeries`:
$E'(z) = \sum_{n=0}^\infty \frac{z^n}{(n + 1)!}$ for all $z \in \mathbb{C}$. -/
theorem hasDerivAt_complexExpIntegralSeries_tsum (z : ℂ) :
    HasDerivAt complexExpIntegralSeries (∑' n : ℕ, z ^ n / ((n + 1).factorial : ℂ)) z :=
  hasDerivAt_expIntegralTsum z

/-- The complex exponential-integral series `SiegelShidlovsky.complexExpIntegralSeries` is entire
(complex-differentiable on all of $\mathbb{C}$). -/
theorem differentiable_complexExpIntegralSeries : Differentiable ℂ complexExpIntegralSeries :=
  fun z ↦ (hasDerivAt_complexExpIntegralSeries_tsum z).differentiableAt

/-- Cleared first-order differential equation $z E'(z) = \exp(z) - 1$ for
`SiegelShidlovsky.complexExpIntegralSeries` on all of $\mathbb{C}$. -/
theorem mul_deriv_complexExpIntegralSeries (z : ℂ) :
    z * deriv complexExpIntegralSeries z = Complex.exp z - 1 := by
  rw [(hasDerivAt_complexExpIntegralSeries_tsum z).deriv, Complex.exp_eq_exp_ℂ]
  exact mul_tsum_expIntegralDerivTerm z

/-- Compatibility of `SiegelShidlovsky.complexExpIntegralSeries` with `Real.expIntegralSeries`
along $\mathbb{R} \hookrightarrow \mathbb{C}$: $E(x) = S(x)$ for all $x \in \mathbb{R}$. -/
theorem complexExpIntegralSeries_ofReal (x : ℝ) :
    complexExpIntegralSeries (x : ℂ) = (Real.expIntegralSeries x : ℂ) := by
  have hcast : HasSum
      (fun n : ℕ ↦ ((x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)) : ℝ) : ℂ))
      (Real.expIntegralSeries x : ℂ) :=
    Complex.ofRealCLM.hasSum (Real.hasSum_expIntegralSeries x)
  exact (hasSum_complexExpIntegralSeries (x : ℂ)).unique
    (hcast.congr_fun fun n ↦ by push_cast; rfl)

/-- For every positive real number $x > 0$, $E(x) \neq 0$ in $\mathbb{C}$. -/
theorem complexExpIntegralSeries_ne_zero_of_pos {x : ℝ} (hx : 0 < x) :
    complexExpIntegralSeries (x : ℂ) ≠ 0 := by
  rw [complexExpIntegralSeries_ofReal, Complex.ofReal_ne_zero]
  exact (Real.expIntegralSeries_pos hx).ne'

/-- The entire complex exponential-integral series `SiegelShidlovsky.complexExpIntegralSeries` is a
Siegel $E$-function over $\mathbb{Q}$. -/
theorem isSiegelEFunction_complexExpIntegralSeries :
    IsSiegelEFunction complexExpIntegralSeries := by
  let a_Q : ℕ → ℚ := fun n ↦ if n = 0 then 0 else (n : ℚ)⁻¹
  refine isSiegelEFunction_of_ratSeq a_Q ?_ zero_lt_one ?_ Nat.lcmUpto
    (fun n ↦ Nat.succ_le_of_lt (Nat.lcmUpto_pos n)) ?_ Nat.exists_lcmUpto_subfactorial_growth
  · intro z
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, a_Q, ↓reduceIte, Rat.cast_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_zero, zero_mul, sub_zero, Nat.add_eq_zero_iff,
      one_ne_zero, and_false]
    exact (hasSum_complexExpIntegralSeries z).congr_fun fun n ↦ by push_cast; field_simp
  · intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [a_Q]
    · simp only [a_Q, hn, ↓reduceIte, Rat.cast_inv, Rat.cast_natCast, abs_inv, Nat.abs_cast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)
  · intro n k hkn
    rcases eq_or_ne k 0 with rfl | hk
    · exact ⟨0, by simp [a_Q]⟩
    · obtain ⟨m, hm⟩ := Nat.dvd_lcmUpto (Nat.pos_of_ne_zero hk) hkn
      refine ⟨(m : ℤ), ?_⟩
      simp only [a_Q, hk, ↓reduceIte, hm, Nat.cast_mul, Int.cast_natCast]
      have hk_q : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk
      field_simp [hk_q]

end SiegelShidlovsky

end ComplexExpIntegralSeries

section ExpAndExpIntegralIndependence

open Finset Polynomial

namespace SiegelShidlovsky

/-- Homogeneous coefficient matrix $A(z) = \begin{pmatrix} z & 0 \\ 1 & 0 \end{pmatrix}$ in
$M_2(\mathbb{C}[z])$ for the cleared rank-$2$ differential system satisfied by
`![Complex.exp, complexExpIntegralSeries]`. -/
noncomputable def expIntegralSystemMatrix : Matrix (Fin 2) (Fin 2) (Polynomial ℂ) :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Polynomial.X else 0) else (if j = 0 then 1 else 0)

/-- Definitional unfolding lemma for `SiegelShidlovsky.expIntegralSystemMatrix`. -/
lemma expIntegralSystemMatrix_def :
    expIntegralSystemMatrix = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then Polynomial.X else 0) else (if j = 0 then 1 else 0) := rfl

/-- Entrywise evaluation of `SiegelShidlovsky.expIntegralSystemMatrix`. -/
@[simp, grind =]
lemma expIntegralSystemMatrix_apply (i j : Fin 2) :
    expIntegralSystemMatrix i j =
      if i = 0 then (if j = 0 then Polynomial.X else 0) else (if j = 0 then 1 else 0) := rfl

/-- Inhomogeneous polynomial vector $b(z) = (0, -1)^T \in \mathbb{C}[z]^2$ for the cleared rank-$2$
differential system satisfied by `![Complex.exp, complexExpIntegralSeries]`. -/
noncomputable def expIntegralSystemInhom : Fin 2 → Polynomial ℂ := fun i ↦ if i = 0 then 0 else -1

/-- Definitional unfolding lemma for `SiegelShidlovsky.expIntegralSystemInhom`. -/
lemma expIntegralSystemInhom_def :
    expIntegralSystemInhom = fun i : Fin 2 ↦ if i = 0 then 0 else -1 := rfl

/-- Coordinatewise evaluation of `SiegelShidlovsky.expIntegralSystemInhom`. -/
@[simp, grind =]
lemma expIntegralSystemInhom_apply (i : Fin 2) :
    expIntegralSystemInhom i = if i = 0 then 0 else -1 := rfl

/-- Both coordinates of the rank-$2$ tuple `![Complex.exp, complexExpIntegralSeries]` are Siegel
$E$-functions. -/
theorem isSiegelEFunction_exp_and_complexExpIntegralSeries (i : Fin 2) :
    IsSiegelEFunction (![Complex.exp, complexExpIntegralSeries] i) := by
  fin_cases i
  · exact isSiegelEFunction_exp
  · exact isSiegelEFunction_complexExpIntegralSeries

/-- The pair `![Complex.exp, complexExpIntegralSeries]` satisfies the cleared rank-$2$ first-order
inhomogeneous linear differential system $(X, A, b)$ given by $z y_0'(z) = z y_0(z)$ and
$z y_1'(z) = -1 + y_0(z)$ on all of $\mathbb{C}$. -/
theorem satisfiesClearedLinearDiffEq_exp_and_complexExpIntegralSeries :
    SatisfiesClearedLinearDiffEq Polynomial.X expIntegralSystemMatrix expIntegralSystemInhom
      ![Complex.exp, complexExpIntegralSeries] := by
  rw [satisfiesClearedLinearDiffEq_iff, Fin.forall_fin_two, Fin.forall_fin_two]
  refine ⟨⟨Complex.differentiable_exp, differentiable_complexExpIntegralSeries⟩,
    ⟨fun z ↦ by simp [Fin.sum_univ_two, Complex.deriv_exp], fun z ↦ ?_⟩⟩
  rw [Fin.sum_univ_two]
  simp only [eval_X, Matrix.cons_val_one, Matrix.cons_val_zero, expIntegralSystemInhom_apply,
    one_ne_zero, ↓reduceIte, eval_neg, eval_one, expIntegralSystemMatrix_apply, eval_zero,
    zero_mul, add_zero, one_mul, mul_deriv_complexExpIntegralSeries]
  ring

private noncomputable def expBaseDeriv (B : Polynomial (Polynomial ℂ)) :
    Polynomial (Polynomial ℂ) :=
  ∑ k ∈ B.support, monomial k ((B.coeff k).derivative + (k : Polynomial ℂ) * B.coeff k)

private lemma coeff_expBaseDeriv (B : Polynomial (Polynomial ℂ)) (k : ℕ) :
    (expBaseDeriv B).coeff k = (B.coeff k).derivative + (k : Polynomial ℂ) * B.coeff k := by
  dsimp only [expBaseDeriv]
  rw [finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · rw [notMem_support_iff.mp hk]; simp

private lemma expBaseDeriv_zero : expBaseDeriv 0 = 0 :=
  AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ by simp [coeff_expBaseDeriv]

private lemma expBaseDeriv_add (B₁ B₂ : Polynomial (Polynomial ℂ)) :
    expBaseDeriv (B₁ + B₂) = expBaseDeriv B₁ + expBaseDeriv B₂ :=
  AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ by
    rw [coeff_add (expBaseDeriv B₁), coeff_expBaseDeriv, coeff_expBaseDeriv, coeff_expBaseDeriv,
      coeff_add, derivative_add]; ring

private lemma expBaseDeriv_monomial (k : ℕ) (p : Polynomial ℂ) :
    expBaseDeriv (monomial k p) = monomial k (p.derivative + (k : Polynomial ℂ) * p) :=
  AddMonoidAlgebra.ext <| Finsupp.ext fun m ↦ by
    rw [coeff_expBaseDeriv, coeff_monomial, coeff_monomial]
    simp only [Finsupp.single_apply]
    split_ifs with hmk
    · subst hmk; rfl
    · simp

private noncomputable def evalExpBaseHom (z : ℂ) : Polynomial (Polynomial ℂ) →+* ℂ :=
  (Polynomial.evalRingHom (Complex.exp z)).comp (Polynomial.mapRingHom (Polynomial.evalRingHom z))

private lemma evalExpBaseHom_apply (z : ℂ) (B : Polynomial (Polynomial ℂ)) :
    evalExpBaseHom z B = Polynomial.eval (Complex.exp z) (B.map (Polynomial.evalRingHom z)) := rfl

private lemma hasDerivAt_evalExpBaseHom (B : Polynomial (Polynomial ℂ)) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ evalExpBaseHom w B) (evalExpBaseHom z (expBaseDeriv B)) z := by
  induction B using Polynomial.induction_on' with
  | add B₁ B₂ h₁ h₂ =>
    rw [expBaseDeriv_add, map_add]
    exact (h₁.add h₂).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ map_add _ _ _)
  | monomial k p =>
    have heq_fun : (fun w : ℂ ↦ evalExpBaseHom w (monomial k p)) =
        fun w : ℂ ↦ p.eval w * Complex.exp w ^ k := by
      ext w; simp [evalExpBaseHom_apply, Polynomial.map_monomial, Polynomial.eval_monomial]
    rw [heq_fun, expBaseDeriv_monomial]
    simp only [evalExpBaseHom_apply, Polynomial.map_monomial, Polynomial.coe_evalRingHom,
      Polynomial.eval_monomial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_natCast]
    rcases eq_or_ne k 0 with rfl | hk
    · simpa using p.hasDerivAt z
    · have hexp_pow : HasDerivAt (fun w : ℂ ↦ Complex.exp w ^ k)
          ((k : ℂ) * Complex.exp z ^ k) z := by
        refine (HasDerivAt.pow (Complex.hasDerivAt_exp z) k).congr_deriv ?_
        have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)
        calc (k : ℂ) * Complex.exp z ^ (k - 1) * Complex.exp z
          _ = (k : ℂ) * (Complex.exp z ^ (k - 1) * Complex.exp z ^ 1) := by rw [pow_one]; ring
          _ = (k : ℂ) * Complex.exp z ^ k := by rw [← pow_add, hk1]
      exact ((p.hasDerivAt z).mul hexp_pow).congr_deriv (by ring)

private noncomputable def evalExpPairHom (z : ℂ) :
    Polynomial (Polynomial (Polynomial ℂ)) →+* ℂ :=
  (Polynomial.evalRingHom (complexExpIntegralSeries z)).comp
    (Polynomial.mapRingHom (evalExpBaseHom z))

private lemma evalExpPairHom_C (z : ℂ) (B : Polynomial (Polynomial ℂ)) :
    evalExpPairHom z (C B) = evalExpBaseHom z B := by simp [evalExpPairHom]

private lemma evalExpPairHom_X (z : ℂ) :
    evalExpPairHom z X = complexExpIntegralSeries z := by simp [evalExpPairHom]

private noncomputable def expIntegralPolyProlong
    (Q : Polynomial (Polynomial (Polynomial ℂ))) : Polynomial (Polynomial (Polynomial ℂ)) :=
  ∑ j ∈ Q.support, (monomial j (C (X : Polynomial ℂ) * expBaseDeriv (Q.coeff j)) +
    if j = 0 then 0 else monomial (j - 1) ((j : Polynomial (Polynomial ℂ)) * (X - 1) * Q.coeff j))

private lemma coeff_expIntegralPolyProlong
    (Q : Polynomial (Polynomial (Polynomial ℂ))) (m : ℕ) :
    (expIntegralPolyProlong Q).coeff m = C (X : Polynomial ℂ) * expBaseDeriv (Q.coeff m) +
      ((m + 1 : ℕ) : Polynomial (Polynomial ℂ)) * (X - 1) * Q.coeff (m + 1) := by
  dsimp only [expIntegralPolyProlong]
  rw [finsetSum_coeff]
  simp_rw [coeff_add]; rw [Finset.sum_add_distrib]
  congr 1
  · simp only [coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq]
    split_ifs with hm
    · rfl
    · rw [notMem_support_iff.mp hm, expBaseDeriv_zero, mul_zero]
  · have hite : ∀ j : ℕ, (if j = 0 then (0 : Polynomial (Polynomial (Polynomial ℂ)))
        else monomial (j - 1) ((j : Polynomial (Polynomial ℂ)) * (X - 1) * Q.coeff j)).coeff m =
        if m + 1 = j then ((j : Polynomial (Polynomial ℂ)) * (X - 1) * Q.coeff j) else 0 := by
      rintro (_ | j)
      · simp
      · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, coeff_monomial,
          Finsupp.single_apply, Nat.add_right_cancel_iff]
    simp_rw [hite]; rw [Finset.sum_ite_eq]
    split_ifs with hm1
    · rfl
    · rw [notMem_support_iff.mp hm1, mul_zero]

private lemma expIntegralPolyProlong_add (Q₁ Q₂ : Polynomial (Polynomial (Polynomial ℂ))) :
    expIntegralPolyProlong (Q₁ + Q₂) =
      expIntegralPolyProlong Q₁ + expIntegralPolyProlong Q₂ :=
  AddMonoidAlgebra.ext <| Finsupp.ext fun m ↦ by
    rw [coeff_add (expIntegralPolyProlong Q₁), coeff_expIntegralPolyProlong,
      coeff_expIntegralPolyProlong, coeff_expIntegralPolyProlong, coeff_add, coeff_add,
      expBaseDeriv_add]; ring

private lemma expIntegralPolyProlong_monomial (j : ℕ) (A : Polynomial (Polynomial ℂ)) :
    expIntegralPolyProlong (monomial j A) = monomial j (C (X : Polynomial ℂ) * expBaseDeriv A) +
      if j = 0 then 0 else monomial (j - 1) ((j : Polynomial (Polynomial ℂ)) * (X - 1) * A) :=
  AddMonoidAlgebra.ext <| Finsupp.ext fun m ↦ by
    rw [coeff_expIntegralPolyProlong, coeff_add]
    rcases j with _ | j
    · simp only [↓reduceIte, coeff_zero, add_zero, coeff_monomial, Finsupp.single_apply]
      have h1 : (if m + 1 = 0 then A else 0) = 0 := by simp
      rw [h1, mul_zero, add_zero]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · simp [hm0, expBaseDeriv_zero]
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, coeff_monomial,
        Finsupp.single_apply]
      congr 1
      · by_cases hmj : m = j + 1
        · subst hmj; simp
        · simp [hmj, expBaseDeriv_zero]
      · by_cases hmj : m = j
        · subst hmj; simp
        · simp [hmj]

private lemma mul_deriv_evalExpPairHom
    (Q : Polynomial (Polynomial (Polynomial ℂ))) (z : ℂ) :
    ∃ d : ℂ, HasDerivAt (fun w : ℂ ↦ evalExpPairHom w Q) d z ∧
      z * d = evalExpPairHom z (expIntegralPolyProlong Q) := by
  induction Q using Polynomial.induction_on' with
  | add Q₁ Q₂ h₁ h₂ =>
    obtain ⟨d₁, hd₁, hzd₁⟩ := h₁; obtain ⟨d₂, hd₂, hzd₂⟩ := h₂
    refine ⟨d₁ + d₂,
      (hd₁.add hd₂).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ map_add _ _ _), ?_⟩
    rw [mul_add, hzd₁, hzd₂, expIntegralPolyProlong_add, map_add]
  | monomial j A =>
    have heq_fun : (fun w : ℂ ↦ evalExpPairHom w (monomial j A)) =
        fun w : ℂ ↦ evalExpBaseHom w A * complexExpIntegralSeries w ^ j := by
      ext w; rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, evalExpPairHom_C, evalExpPairHom_X]
    rw [heq_fun, expIntegralPolyProlong_monomial]
    have hE_diff := (differentiable_complexExpIntegralSeries z).hasDerivAt
    rcases j with _ | j
    · exact ⟨evalExpBaseHom z (expBaseDeriv A), by simpa using hasDerivAt_evalExpBaseHom A z,
        by simp [evalExpPairHom_C, evalExpBaseHom_apply]⟩
    · have hpow : HasDerivAt (fun w : ℂ ↦ complexExpIntegralSeries w ^ (j + 1))
          (((j + 1 : ℕ) : ℂ) * complexExpIntegralSeries z ^ j *
            deriv complexExpIntegralSeries z) z :=
        (HasDerivAt.pow hE_diff (j + 1)).congr_deriv (by simp)
      refine ⟨evalExpBaseHom z (expBaseDeriv A) * complexExpIntegralSeries z ^ (j + 1) +
        evalExpBaseHom z A * (((j + 1 : ℕ) : ℂ) * complexExpIntegralSeries z ^ j *
          deriv complexExpIntegralSeries z),
        (hasDerivAt_evalExpBaseHom A z).mul hpow, ?_⟩
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, map_add,
        ← C_mul_X_pow_eq_monomial, map_mul, map_pow, evalExpPairHom_C, evalExpPairHom_X,
        map_sub, map_one, map_natCast]
      have hzE := mul_deriv_complexExpIntegralSeries z
      have hX_eval : evalExpBaseHom z X = Complex.exp z := by simp [evalExpBaseHom_apply]
      have hCX_eval : evalExpBaseHom z (C (X : Polynomial ℂ)) = z := by simp [evalExpBaseHom_apply]
      rw [hX_eval, hCX_eval]
      calc z * (evalExpBaseHom z (expBaseDeriv A) * complexExpIntegralSeries z ^ (j + 1) +
            evalExpBaseHom z A * (((j + 1 : ℕ) : ℂ) * complexExpIntegralSeries z ^ j *
              deriv complexExpIntegralSeries z))
        _ = z * evalExpBaseHom z (expBaseDeriv A) * complexExpIntegralSeries z ^ (j + 1) +
              ((j + 1 : ℕ) : ℂ) * (z * deriv complexExpIntegralSeries z) *
                evalExpBaseHom z A * complexExpIntegralSeries z ^ j := by ring
        _ = z * evalExpBaseHom z (expBaseDeriv A) * complexExpIntegralSeries z ^ (j + 1) +
              ((j + 1 : ℕ) : ℂ) * (Complex.exp z - 1) *
                evalExpBaseHom z A * complexExpIntegralSeries z ^ j := by rw [hzE]

private lemma coeff_mul_eq_zero_of_lt {R : Type*} [Semiring R] {P Q : Polynomial R} {r s n : ℕ}
    (hP : ∀ k < r, P.coeff k = 0) (hQ : ∀ k < s, Q.coeff k = 0) (hn : n < r + s) :
    (P * Q).coeff n = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  have hsum : ij.1 + ij.2 = n := mem_antidiagonal.mp hij
  rcases lt_or_ge ij.1 r with h1 | h1
  · rw [hP ij.1 h1, zero_mul]
  · rw [hQ ij.2 (by omega), mul_zero]

private lemma coeff_mul_lowest_eq {R : Type*} [Semiring R] {P Q : Polynomial R} {r s : ℕ}
    (hP : ∀ k < r, P.coeff k = 0) (hQ : ∀ k < s, Q.coeff k = 0) :
    (P * Q).coeff (r + s) = P.coeff r * Q.coeff s := by
  rw [coeff_mul]
  refine Finset.sum_eq_single (r, s) (fun ij hij hne ↦ ?_)
    fun hmem ↦ False.elim (hmem (mem_antidiagonal.mpr rfl))
  have hsum : ij.1 + ij.2 = r + s := mem_antidiagonal.mp hij
  rcases lt_trichotomy ij.1 r with h1 | h1 | h1
  · rw [hP ij.1 h1, zero_mul]
  · exfalso; apply hne; ext <;> omega
  · rw [hQ ij.2 (by omega), mul_zero]

private lemma natDegree_mul_derivative_lt {p q : Polynomial ℂ} (hp : p ≠ 0)
    (hpos : 0 < p.natDegree + q.natDegree) :
    (p * q.derivative).natDegree < p.natDegree + q.natDegree := by
  by_cases hdq : q.derivative = 0
  · rw [hdq, mul_zero, natDegree_zero]; exact hpos
  · rw [natDegree_mul hp hdq]
    have hq_pos : q.natDegree ≠ 0 := fun h0 ↦ hdq (derivative_of_natDegree_zero h0)
    have hdq_lt := natDegree_derivative_lt hq_pos; omega

private lemma not_wronskian_eq_pos_mul {u₀ v₀ : Polynomial ℂ} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0)
    {d : ℕ} (hd : d ≠ 0)
    (heq : u₀ * v₀.derivative - u₀.derivative * v₀ = (d : Polynomial ℂ) * (u₀ * v₀)) : False := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hrhs_ne : (d : Polynomial ℂ) * (u₀ * v₀) ≠ 0 := by
    rw [← C_eq_natCast]; exact mul_ne_zero (C_ne_zero.mpr hd_ne) (mul_ne_zero hu₀ hv₀)
  have hrhs_deg : ((d : Polynomial ℂ) * (u₀ * v₀)).natDegree = u₀.natDegree + v₀.natDegree := by
    rw [← C_eq_natCast, natDegree_C_mul hd_ne, natDegree_mul hu₀ hv₀]
  have hlhs_ne : u₀ * v₀.derivative - u₀.derivative * v₀ ≠ 0 := heq ▸ hrhs_ne
  rcases Nat.eq_zero_or_pos (u₀.natDegree + v₀.natDegree) with hdeg0 | hdeg_pos
  · have hu0 : u₀.natDegree = 0 := by omega
    have hv0 : v₀.natDegree = 0 := by omega
    simp [derivative_of_natDegree_zero hu0, derivative_of_natDegree_zero hv0] at hlhs_ne
  · have h1 := natDegree_mul_derivative_lt hu₀ hdeg_pos
    have h2 : (u₀.derivative * v₀).natDegree < u₀.natDegree + v₀.natDegree := by
      rw [mul_comm, Nat.add_comm]; exact natDegree_mul_derivative_lt hv₀ (by omega)
    have hlhs_lt := (natDegree_sub_le _ _).trans_lt (max_lt h1 h2)
    rw [heq, hrhs_deg] at hlhs_lt; exact lt_irrefl _ hlhs_lt

private lemma not_wronskian_eq_mul_sq {u₀ v₀ : Polynomial ℂ} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0)
    {m : ℕ} (hm : 1 ≤ m)
    (heq : X * (u₀ * v₀.derivative - u₀.derivative * v₀) = (m : Polynomial ℂ) * u₀ ^ 2) :
    False := by
  obtain ⟨u₁, hu_fac, hu_ndvd⟩ := u₀.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hu₀ 0
  obtain ⟨v₁, hv_fac, hv_ndvd⟩ := v₀.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hv₀ 0
  have hu₁0 : u₁.eval 0 ≠ 0 := fun h ↦ hu_ndvd (dvd_iff_isRoot.mpr h)
  have hv₁0 : v₁.eval 0 ≠ 0 := fun h ↦ hv_ndvd (dvd_iff_isRoot.mpr h)
  simp only [C_0, sub_zero] at hu_fac hv_fac
  set μ := u₀.rootMultiplicity 0; set ν := v₀.rootMultiplicity 0
  have hderiv_pow : ∀ (k : ℕ) (g : Polynomial ℂ), (X ^ k * g).derivative =
      (if k = 0 then 0 else (k : Polynomial ℂ) * X ^ (k - 1) * g) + X ^ k * g.derivative := by
    rintro (_ | k) g
    · simp
    · rw [derivative_mul, derivative_X_pow]; simp [mul_assoc]
  have hwronsk : X * (u₀ * v₀.derivative - u₀.derivative * v₀) =
      X ^ (μ + ν) * ((((ν : ℤ) - (μ : ℤ) : ℤ) : Polynomial ℂ) * u₁ * v₁ +
        X * (u₁ * v₁.derivative - u₁.derivative * v₁)) := by
    rw [hu_fac, hv_fac, hderiv_pow μ u₁, hderiv_pow ν v₁]; push_cast
    rcases μ with _ | μ <;> rcases ν with _ | ν <;>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_zero, pow_succ, pow_add,
        one_mul, zero_add, Nat.add_zero, sub_self, zero_mul] <;> push_cast <;> ring
  have hrhs : (m : Polynomial ℂ) * u₀ ^ 2 = X ^ (μ + μ) * ((m : Polynomial ℂ) * u₁ ^ 2) := by
    rw [hu_fac, mul_pow, ← pow_mul, Nat.mul_two]; ring
  rw [hwronsk, hrhs] at heq
  have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rcases lt_or_ge ν μ with hlt | hge
  · have hpow_split : (X : Polynomial ℂ) ^ (μ + μ) = X ^ (μ + ν) * X ^ (μ - ν) := by
      rw [← pow_add]; congr 1; omega
    have heq' : X ^ (μ + ν) * ((((ν : ℤ) - (μ : ℤ) : ℤ) : Polynomial ℂ) * u₁ * v₁ +
        X * (u₁ * v₁.derivative - u₁.derivative * v₁)) =
        X ^ (μ + ν) * (X ^ (μ - ν) * ((m : Polynomial ℂ) * u₁ ^ 2)) := by
      rw [← mul_assoc, ← hpow_split, heq]
    have heval := congrArg (Polynomial.eval 0)
      (mul_left_cancel₀ (pow_ne_zero (μ + ν) (X_ne_zero (R := ℂ))) heq')
    have hsub_pos : μ - ν ≠ 0 := by omega
    simp only [eval_add, eval_mul, eval_intCast, eval_X, zero_mul, add_zero, eval_pow,
      zero_pow hsub_pos, eval_natCast] at heval
    have hdiff_ne : (((ν : ℤ) - (μ : ℤ) : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero (mul_ne_zero hdiff_ne hu₁0) hv₁0 heval
  · have hpow_split : (X : Polynomial ℂ) ^ (μ + ν) = X ^ (μ + μ) * X ^ (ν - μ) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow_split, mul_assoc] at heq
    have heval := congrArg (Polynomial.eval 0)
      (mul_left_cancel₀ (pow_ne_zero (μ + μ) (X_ne_zero (R := ℂ))) heq)
    rcases eq_or_lt_of_le hge with hνμ | hgt
    · rw [hνμ] at heval
      simp only [Nat.sub_self, pow_zero, one_mul, sub_self, Int.cast_zero, zero_mul, zero_add,
        eval_mul, eval_X, eval_natCast, eval_pow] at heval
      exact mul_ne_zero hm_ne (pow_ne_zero 2 hu₁0) heval.symm
    · have hsub_pos : ν - μ ≠ 0 := by omega
      simp only [eval_mul, eval_pow, eval_X, zero_pow hsub_pos, zero_mul, eval_natCast] at heval
      exact mul_ne_zero hm_ne (pow_ne_zero 2 hu₁0) heval.symm

private lemma wronskian_expBase_ne_zero {Am Am1 : Polynomial (Polynomial ℂ)} (hAm : Am ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) :
    C (X : Polynomial ℂ) * (Am * expBaseDeriv Am1 - expBaseDeriv Am * Am1) +
      (m : Polynomial (Polynomial ℂ)) * (X - 1) * Am ^ 2 ≠ 0 := by
  intro hrel
  have hex_r : ∃ k : ℕ, Am.coeff k ≠ 0 := by
    by_contra hall; push Not at hall
    exact hAm (AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ by simpa using hall k))
  classical
  let r : ℕ := Nat.find hex_r
  have hur : Am.coeff r ≠ 0 := Nat.find_spec hex_r
  have hAm_lt : ∀ k < r, Am.coeff k = 0 :=
    fun k hk ↦ Classical.not_not.mp (Nat.find_min hex_r hk)
  have hDAm_lt : ∀ k < r, (expBaseDeriv Am).coeff k = 0 := fun k hk ↦ by
    rw [coeff_expBaseDeriv, hAm_lt k hk]; simp
  have hAm_sq_lt : ∀ n < r + r, (Am ^ 2).coeff n = 0 := fun n hn ↦ by
    rw [sq]; exact coeff_mul_eq_zero_of_lt hAm_lt hAm_lt hn
  have hAm_sq_diag : (Am ^ 2).coeff (r + r) = Am.coeff r * Am.coeff r := by
    rw [sq]; exact coeff_mul_lowest_eq hAm_lt hAm_lt
  have heq_p : (m : Polynomial (Polynomial ℂ)) * (X - 1) * Am ^ 2 =
      C (m : Polynomial ℂ) * (X * Am ^ 2 - Am ^ 2) := by rw [← C_eq_natCast]; ring
  have hterm2_lt : ∀ n < r + r,
      ((m : Polynomial (Polynomial ℂ)) * (X - 1) * Am ^ 2).coeff n = 0 := fun n hn ↦ by
    rw [heq_p, coeff_C_mul, coeff_sub, hAm_sq_lt n hn, sub_zero]
    rcases n with _ | n
    · simp
    · rw [mul_comm X, coeff_mul_X, hAm_sq_lt n (by omega)]; simp
  have hterm2_diag :
      ((m : Polynomial (Polynomial ℂ)) * (X - 1) * Am ^ 2).coeff (r + r) =
        -(m : Polynomial ℂ) * (Am.coeff r) ^ 2 := by
    rw [heq_p, coeff_C_mul, coeff_sub, hAm_sq_diag]
    have hX_part : (X * Am ^ 2).coeff (r + r) = 0 := by
      rcases eq_or_ne r 0 with hr0 | hr0
      · rw [hr0]; simp
      · obtain ⟨t, ht⟩ : ∃ t, r + r = t + 1 := ⟨r + r - 1, by omega⟩
        rw [ht, mul_comm X, coeff_mul_X, hAm_sq_lt t (by omega)]
    rw [hX_part, zero_sub, sq]; ring
  by_cases hAm1_low : ∀ k < r + 1, Am1.coeff k = 0
  · have hDAm1_low : ∀ k < r + 1, (expBaseDeriv Am1).coeff k = 0 := fun k hk ↦ by
      rw [coeff_expBaseDeriv, hAm1_low k hk]; simp
    have hprod1 := coeff_mul_eq_zero_of_lt hAm_lt hDAm1_low (n := r + r) (by omega)
    have hprod2 := coeff_mul_eq_zero_of_lt hDAm_lt hAm1_low (n := r + r) (by omega)
    have hc := congrArg (fun P ↦ P.coeff (r + r)) hrel
    rw [coeff_add, coeff_C_mul, coeff_sub, hprod1, hprod2, sub_self, mul_zero, zero_add,
      hterm2_diag, coeff_zero] at hc
    have hm_ne : (m : Polynomial ℂ) ≠ 0 := fun h0 ↦ by
      have hc0 := congrArg (Polynomial.eval 0) h0
      simp only [eval_natCast, eval_zero, Nat.cast_eq_zero] at hc0; omega
    exact mul_ne_zero (neg_ne_zero.mpr hm_ne) (pow_ne_zero 2 hur) hc
  · push Not at hAm1_low
    have hex_s : ∃ k : ℕ, Am1.coeff k ≠ 0 := let ⟨k, _, hk⟩ := hAm1_low; ⟨k, hk⟩
    let s : ℕ := Nat.find hex_s
    have hvs : Am1.coeff s ≠ 0 := Nat.find_spec hex_s
    have hAm1_lt : ∀ k < s, Am1.coeff k = 0 :=
      fun k hk ↦ Classical.not_not.mp (Nat.find_min hex_s hk)
    have hDAm1_lt : ∀ k < s, (expBaseDeriv Am1).coeff k = 0 := fun k hk ↦ by
      rw [coeff_expBaseDeriv, hAm1_lt k hk]; simp
    have hs_le_r : s ≤ r :=
      let ⟨_, hkr, hk_ne⟩ := hAm1_low
      (Nat.find_min' hex_s hk_ne).trans (Nat.lt_succ_iff.mp hkr)
    have hprod1_rs := coeff_mul_lowest_eq hAm_lt hDAm1_lt
    have hprod2_rs := coeff_mul_lowest_eq hDAm_lt hAm1_lt
    rcases lt_or_eq_of_le hs_le_r with hs_lt_r | hsr
    · have hc := congrArg (fun P ↦ P.coeff (r + s)) hrel
      rw [coeff_add, coeff_C_mul, coeff_sub, hprod1_rs, hprod2_rs,
        hterm2_lt (r + s) (by omega), add_zero, coeff_zero, coeff_expBaseDeriv,
        coeff_expBaseDeriv] at hc
      have hc_cancel := mul_left_cancel₀ (X_ne_zero (R := ℂ)) (hc.trans (mul_zero X).symm)
      have hdiff_eq : Am.coeff r * (Am1.coeff s).derivative -
          (Am.coeff r).derivative * Am1.coeff s =
          ((r - s : ℕ) : Polynomial ℂ) * (Am.coeff r * Am1.coeff s) := by
        calc Am.coeff r * (Am1.coeff s).derivative - (Am.coeff r).derivative * Am1.coeff s
          _ = (Am.coeff r * ((Am1.coeff s).derivative + (s : Polynomial ℂ) * Am1.coeff s) -
                ((Am.coeff r).derivative + (r : Polynomial ℂ) * Am.coeff r) * Am1.coeff s) +
              ((r : Polynomial ℂ) - (s : Polynomial ℂ)) * (Am.coeff r * Am1.coeff s) := by ring
          _ = ((r - s : ℕ) : Polynomial ℂ) * (Am.coeff r * Am1.coeff s) := by
            rw [hc_cancel, zero_add, Nat.cast_sub hs_lt_r.le]
      exact not_wronskian_eq_pos_mul hur hvs (by omega) hdiff_eq
    · rw [hsr] at hvs hprod1_rs hprod2_rs
      have hc := congrArg (fun P ↦ P.coeff (r + r)) hrel
      rw [coeff_add, coeff_C_mul, coeff_sub, hprod1_rs, hprod2_rs, hterm2_diag, coeff_zero,
        coeff_expBaseDeriv, coeff_expBaseDeriv] at hc
      exact not_wronskian_eq_mul_sq hur hvs hm (by linear_combination hc)

private lemma evalExpPairHom_eq_zero_imp_eq_zero
    {Q : Polynomial (Polynomial (Polynomial ℂ))}
    (hQ : ∀ z : ℂ, evalExpPairHom z Q = 0) : Q = 0 := by
  by_contra hQ0
  have hex : ∃ n : ℕ, ∃ R : Polynomial (Polynomial (Polynomial ℂ)),
      R ≠ 0 ∧ R.natDegree = n ∧ ∀ z : ℂ, evalExpPairHom z R = 0 :=
    ⟨Q.natDegree, Q, hQ0, rfl, hQ⟩
  classical
  let m : ℕ := Nat.find hex
  obtain ⟨R, hR_ne, hR_deg, hR_eval⟩ := Nat.find_spec hex
  have hR_deg' : R.natDegree = m := hR_deg
  have hmin : ∀ S : Polynomial (Polynomial (Polynomial ℂ)),
      S ≠ 0 → (∀ z : ℂ, evalExpPairHom z S = 0) → m ≤ S.natDegree :=
    fun S hS_ne hS_eval ↦ Nat.find_min' hex ⟨S, hS_ne, rfl, hS_eval⟩
  have hm_pos : 1 ≤ m := by
    by_contra hm0; push Not at hm0
    have hRC : R = C (R.coeff 0) :=
      eq_C_of_natDegree_eq_zero (hR_deg'.trans (Nat.lt_one_iff.mp hm0))
    have hc0 : R.coeff 0 = 0 := eval_poly_exp_eq_zero fun z ↦ by
      have hz := hR_eval z; rwa [hRC, evalExpPairHom_C] at hz
    exact hR_ne (hRC.trans (by rw [hc0, map_zero]))
  let Am : Polynomial (Polynomial ℂ) := R.coeff m
  have hAm_ne : Am ≠ 0 := by
    dsimp only [Am]; rw [← hR_deg']; exact leadingCoeff_ne_zero.mpr hR_ne
  let H : Polynomial (Polynomial (Polynomial ℂ)) :=
    C Am * expIntegralPolyProlong R - C (C (X : Polynomial ℂ) * expBaseDeriv Am) * R
  have hH_eval : ∀ z : ℂ, evalExpPairHom z H = 0 := fun z ↦ by
    obtain ⟨d, hd, hzd⟩ := mul_deriv_evalExpPairHom R z
    have hd_eq : d = 0 := hd.unique
      ((hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq (Filter.Eventually.of_forall hR_eval))
    have hprolong_z : evalExpPairHom z (expIntegralPolyProlong R) = 0 := by
      rw [← hzd, hd_eq, mul_zero]
    dsimp only [H]
    rw [map_sub (evalExpPairHom z), map_mul (evalExpPairHom z), map_mul (evalExpPairHom z),
      hprolong_z, hR_eval z, mul_zero, mul_zero, sub_self]
  have hH_coeff_ge : ∀ k ≥ m, H.coeff k = 0 := fun k hk ↦ by
    dsimp only [H]
    rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_expIntegralPolyProlong]
    rcases eq_or_lt_of_le hk with rfl | hgt
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < m + 1), mul_zero, add_zero]
      dsimp only [Am]; ring
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < k),
        coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < k + 1),
        expBaseDeriv_zero, mul_zero, mul_zero, add_zero, mul_zero, mul_zero, sub_self]
  have hH_zero : H = 0 := by
    by_contra hH_ne
    have hH_le : H.natDegree ≤ m - 1 :=
      natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ hH_coeff_ge k (by omega)
    exact (hmin H hH_ne hH_eval).not_gt (Nat.lt_of_le_of_lt hH_le (by omega))
  have hcoeff_m1 := congrArg (fun P ↦ P.coeff (m - 1)) hH_zero
  dsimp only [H] at hcoeff_m1
  rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_expIntegralPolyProlong,
    Nat.sub_add_cancel hm_pos, coeff_zero] at hcoeff_m1
  have hrel : C (X : Polynomial ℂ) * (Am * expBaseDeriv (R.coeff (m - 1)) -
      expBaseDeriv Am * R.coeff (m - 1)) +
      (m : Polynomial (Polynomial ℂ)) * (X - 1) * Am ^ 2 = 0 := by
    dsimp only [Am]; linear_combination hcoeff_m1
  exact wronskian_expBase_ne_zero hAm_ne hm_pos hrel

/-- Functional algebraic independence over $\mathbb{C}(z)$ of the rank-$2$ pair
`![Complex.exp, complexExpIntegralSeries]`. -/
theorem isAlgIndepOverRatFunc_exp_and_complexExpIntegralSeries :
    IsAlgIndepOverRatFunc ![Complex.exp, complexExpIntegralSeries] := by
  rw [isAlgIndepOverRatFunc_iff]
  intro Q hQ
  let e1 := MvPolynomial.finSuccEquiv (Polynomial ℂ) 1
  let e0 := MvPolynomial.uniqueAlgEquiv (Polynomial ℂ) (Fin 1)
  let swap01 := MvPolynomial.renameEquiv (Polynomial ℂ) (Equiv.swap (0 : Fin 2) 1)
  let Φ := (swap01.trans e1).trans (Polynomial.mapAlgEquiv e0)
  suffices hΦ0 : Φ Q = 0 from Φ.injective (hΦ0.trans (map_zero Φ).symm)
  refine evalExpPairHom_eq_zero_imp_eq_zero fun z ↦ ?_
  have hcomm : ∀ S : MvPolynomial (Fin 2) (Polynomial ℂ), evalExpPairHom z (Φ S) =
      MvPolynomial.eval (fun i : Fin 2 ↦ ![Complex.exp, complexExpIntegralSeries] i z)
        (MvPolynomial.map (Polynomial.evalRingHom z) S) := fun S ↦ by
    induction S using MvPolynomial.induction_on' with
    | add s₁ s₂ hs₁ hs₂ => rw [map_add, map_add, map_add, map_add, hs₁, hs₂]
    | monomial u p =>
      have hu : u = Finsupp.single 0 (u 0) + Finsupp.single 1 (u 1) :=
        Finsupp.ext fun i ↦ by fin_cases i <;> simp
      rw [hu, MvPolynomial.monomial_eq, Finsupp.prod_add_index' (fun _ ↦ pow_zero _)
        (fun _ _ _ ↦ pow_add _ _ _), Finsupp.prod_single_index (by simp),
        Finsupp.prod_single_index (by simp)]
      simp only [Φ, swap01, e1, e0, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
        map_mul, map_pow, MvPolynomial.rename_C, MvPolynomial.rename_X, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      have hX1 : MvPolynomial.finSuccEquiv (Polynomial ℂ) 1 (MvPolynomial.X 1) =
          Polynomial.C (MvPolynomial.X 0) := MvPolynomial.finSuccEquiv_X_succ (j := 0)
      have hX0 : MvPolynomial.finSuccEquiv (Polynomial ℂ) 1 (MvPolynomial.X 0) = Polynomial.X :=
        MvPolynomial.finSuccEquiv_X_zero
      have hC : MvPolynomial.finSuccEquiv (Polynomial ℂ) 1 (MvPolynomial.C p) =
          Polynomial.C (MvPolynomial.C p) := by simp [MvPolynomial.finSuccEquiv_apply]
      rw [hC, hX1, hX0]
      simp [Polynomial.mapAlgEquiv, MvPolynomial.uniqueAlgEquiv, evalExpPairHom,
        evalExpBaseHom_apply]
  exact (hcomm Q).trans (hQ z)

end SiegelShidlovsky

end ExpAndExpIntegralIndependence
