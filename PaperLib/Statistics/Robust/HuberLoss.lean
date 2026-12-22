/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.SilverStepsize
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.Analysis.Convex.Strong

/-!
# Adaptive Huber Loss, Conditional Moment Bounds, and Penalized M-Estimation

This module develops the real-analytic, probabilistic, and Hilbert-space M-estimation theory of
Huber's loss $\ell_\gamma$ and clamped score function $\psi_\gamma$ ($\gamma \ge 0$), building on
`Optimization.huber`, `Optimization.huberDeriv`, and `Optimization.monotone_huberDeriv` from
`PaperLib.Optimization.FirstOrder.SilverStepsize`:

1. **Huber loss and derivative**: `ProbabilityTheory.AdaptiveHuber.huberLoss` (alias of
   `Optimization.huber`), `ProbabilityTheory.AdaptiveHuber.huberDeriv` (alias of
   `Optimization.huberDeriv`), quadratic/linear regime characterizations, symmetry, nonnegativity,
   linear and quadratic domination, Lipschitz regularity, and exact scaling bridge to
   `VariationalAnalysis.huberLoss`.
2. **Calculus, convexity, and truncated quadratic coercivity**: global differentiability
   `ProbabilityTheory.AdaptiveHuber.hasDerivAt_huberLoss`, global convexity
   `ProbabilityTheory.AdaptiveHuber.convexOn_huberLoss`, monotonicity pairing via
   `Optimization.monotone_huberDeriv`, and the truncated quadratic coercivity inequality
   $\min(|u|, \gamma / 2) |u| \le (\psi_\gamma(e) - \psi_\gamma(e - u)) u$ for $|e| \le \gamma / 2$.
3. **Unconditional and conditional moment bounds and sharpness**: truncation bias bounds
   $|\mathbb{E}[\psi_\gamma(\varepsilon)]| \le v \gamma^{-\kappa}$ and
   $|\mathbb{E}[\psi_\gamma(\varepsilon) \mid \mathcal{G}]| \le v \gamma^{-\kappa}$, second-moment
   bounds $\mathbb{E}[\psi_\gamma(\varepsilon)^2] \le 2 v \gamma^{1 - \kappa}$ for
   $0 \le \kappa \le 1$, conditional Young/Lyapunov bridge for $\kappa \ge 1$, and a concrete
   Rademacher witness proving sharpness of the restriction $\kappa \le 1$.
4. **Penalized Huber M-estimation on real Hilbert spaces**:
   `ProbabilityTheory.AdaptiveHuber.huberEmpiricalObjective`, Fréchet differentiability and gradient
   formula, $(2\lambda)$-strong convexity, existence and uniqueness of the minimizer
   `ProbabilityTheory.AdaptiveHuber.huberEmpiricalMinimizer` on complete real Hilbert spaces,
   variational optimality and normal equations, finite-sample energy bound, and continuity and Borel
   measurability in the sample `(X, y)`.

## Main declarations

* `ProbabilityTheory.AdaptiveHuber.huberLoss`, `ProbabilityTheory.AdaptiveHuber.huberDeriv`,
  `ProbabilityTheory.AdaptiveHuber.huberLoss_def`,
  `ProbabilityTheory.AdaptiveHuber.huberDeriv_def`,
  `ProbabilityTheory.AdaptiveHuber.huberLoss_of_abs_le`,
  `ProbabilityTheory.AdaptiveHuber.huberLoss_of_lt_abs`,
  `ProbabilityTheory.AdaptiveHuber.huberLoss_zero_left`,
  `ProbabilityTheory.AdaptiveHuber.huberLoss_neg`,
  `ProbabilityTheory.AdaptiveHuber.huberLoss_abs`,
  `ProbabilityTheory.AdaptiveHuber.huberLoss_zero`,
  `ProbabilityTheory.AdaptiveHuber.huberLoss_nonneg`,
  `ProbabilityTheory.AdaptiveHuber.huberLoss_le_mul_abs`,
  `ProbabilityTheory.AdaptiveHuber.huberLoss_le_sq_div_two`,
  `ProbabilityTheory.AdaptiveHuber.huberLoss_eq_zero_iff`,
  `ProbabilityTheory.AdaptiveHuber.huberLoss_mul`,
  `ProbabilityTheory.AdaptiveHuber.huberDeriv_eq_ite`,
  `ProbabilityTheory.AdaptiveHuber.huberDeriv_zero_left`,
  `ProbabilityTheory.AdaptiveHuber.huberDeriv_zero`,
  `ProbabilityTheory.AdaptiveHuber.huberDeriv_of_abs_le`,
  `ProbabilityTheory.AdaptiveHuber.huberDeriv_of_le`,
  `ProbabilityTheory.AdaptiveHuber.huberDeriv_of_le_neg`,
  `ProbabilityTheory.AdaptiveHuber.huberDeriv_neg`,
  `ProbabilityTheory.AdaptiveHuber.abs_huberDeriv_le`,
  `ProbabilityTheory.AdaptiveHuber.abs_huberDeriv_le_abs`,
  `ProbabilityTheory.AdaptiveHuber.huberDeriv_mul`,
  `ProbabilityTheory.AdaptiveHuber.monotone_huberDeriv`,
  `ProbabilityTheory.AdaptiveHuber.continuous_huberDeriv`,
  `ProbabilityTheory.AdaptiveHuber.lipschitzWith_huberLoss`,
  `ProbabilityTheory.AdaptiveHuber.abs_huberLoss_sub_le`,
  `ProbabilityTheory.AdaptiveHuber.lipschitzWith_huberDeriv`,
  `ProbabilityTheory.AdaptiveHuber.huberLoss_eq_mul_variationalHuberLoss`.
* `ProbabilityTheory.AdaptiveHuber.hasDerivAt_huberLoss`,
  `ProbabilityTheory.AdaptiveHuber.differentiable_huberLoss`,
  `ProbabilityTheory.AdaptiveHuber.deriv_huberLoss`,
  `ProbabilityTheory.AdaptiveHuber.convexOn_huberLoss`,
  `ProbabilityTheory.AdaptiveHuber.abs_huberDeriv_sub_le`,
  `ProbabilityTheory.AdaptiveHuber.huberDeriv_sub_mul_nonneg`,
  `ProbabilityTheory.AdaptiveHuber.huberDeriv_sub_mul_eq_sq`,
  `ProbabilityTheory.AdaptiveHuber.min_abs_half_mul_abs_le_huberDeriv_sub_mul`.
* `ProbabilityTheory.AdaptiveHuber.abs_sub_huberDeriv_le_rpow`,
  `ProbabilityTheory.AdaptiveHuber.abs_integral_huberDeriv_le`,
  `ProbabilityTheory.AdaptiveHuber.abs_condExp_huberDeriv_ae_le`,
  `ProbabilityTheory.AdaptiveHuber.huberDeriv_sq_le_two_mul_rpow`,
  `ProbabilityTheory.AdaptiveHuber.integral_huberDeriv_sq_le`,
  `ProbabilityTheory.AdaptiveHuber.condExp_huberDeriv_sq_ae_le`,
  `ProbabilityTheory.AdaptiveHuber.sq_le_young_rpow`,
  `ProbabilityTheory.AdaptiveHuber.condExp_sq_ae_le_rpow_of_one_le`,
  `ProbabilityTheory.AdaptiveHuber.exists_integral_huberDeriv_sq_gt_of_gt_one`.
* `ProbabilityTheory.AdaptiveHuber.huberEmpiricalObjective`,
  `ProbabilityTheory.AdaptiveHuber.huberEmpiricalObjective_def`,
  `ProbabilityTheory.AdaptiveHuber.huberEmpiricalObjective_empty`,
  `ProbabilityTheory.AdaptiveHuber.huberEmpiricalObjective_nonneg`,
  `ProbabilityTheory.AdaptiveHuber.hasFDerivAt_huberLoss_inner`,
  `ProbabilityTheory.AdaptiveHuber.hasFDerivAt_huberEmpiricalObjective`,
  `ProbabilityTheory.AdaptiveHuber.hasGradientAt_huberEmpiricalObjective`,
  `ProbabilityTheory.AdaptiveHuber.huberEmpiricalObjective_convexOn`,
  `ProbabilityTheory.AdaptiveHuber.strongConvexOn_huberEmpiricalObjective`,
  `ProbabilityTheory.AdaptiveHuber.huberEmpiricalObjective_strongConvex_ineq`,
  `ProbabilityTheory.AdaptiveHuber.existsUnique_huberEmpiricalMinimizer`,
  `ProbabilityTheory.AdaptiveHuber.huberEmpiricalMinimizer`,
  `ProbabilityTheory.AdaptiveHuber.huberEmpiricalMinimizer_spec`,
  `ProbabilityTheory.AdaptiveHuber.huberEmpiricalMinimizer_unique`,
  `ProbabilityTheory.AdaptiveHuber.huberEmpiricalObjective_le_of_huberEmpiricalMinimizer`,
  `ProbabilityTheory.AdaptiveHuber.huberEmpiricalMinimizer_variational`,
  `ProbabilityTheory.AdaptiveHuber.huberEmpiricalMinimizer_normal_eq`,
  `ProbabilityTheory.AdaptiveHuber.continuous_huberEmpiricalMinimizer`,
  `ProbabilityTheory.AdaptiveHuber.measurable_huberEmpiricalMinimizer`,
  `ProbabilityTheory.AdaptiveHuber.norm_sq_huberEmpiricalMinimizer_le`.

## References

* P. J. Huber, *Robust Estimation of a Location Parameter*,
  Ann. Math. Statist. 35 (1964), 73–101, doi:10.1214/aoms/1177703732.
* P. J. Huber, *Robust Regression: Asymptotics, Conjectures and Monte Carlo*,
  Ann. Statist. 1 (1973), 799–821, doi:10.1214/aos/1176342503.
* P. J. Huber and E. M. Ronchetti, *Robust Statistics*, 2nd ed.,
  John Wiley & Sons, 2009, doi:10.1002/9780470434697.
* Q. Sun, W.-X. Zhou, and J. Fan, *Adaptive Huber Regression*,
  J. Amer. Statist. Assoc. 115 (2020), 254–265, doi:10.1080/01621459.2018.1543124.
* Ling Peng, Xiaohui Liu, Heng Lian, *Functional Adaptive Huber Linear Regression*,
  arXiv:2409.11053 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace ProbabilityTheory.AdaptiveHuber

/-! ### 1. Huber loss, clamped derivative, and variational bridge -/

section HuberLossBasic

/-- The Huber loss function $\ell_\gamma : \mathbb{R} \to \mathbb{R}$ with robustness threshold
$\gamma$: $\frac{1}{2} u^2$ for $|u| \le \gamma$ and $\gamma |u| - \frac{1}{2}\gamma^2$ for
$|u| > \gamma$, defined directly as `Optimization.huber`. -/
@[expose]
noncomputable def huberLoss (γ u : ℝ) : ℝ :=
  Optimization.huber γ u

/-- The Huber score (clamped derivative) $\psi_\gamma(u) := \max(-\gamma, \min(\gamma, u))$,
defined directly as `Optimization.huberDeriv`. -/
@[expose]
noncomputable def huberDeriv (γ u : ℝ) : ℝ :=
  Optimization.huberDeriv γ u

/-- Definitional unfolding of `ProbabilityTheory.AdaptiveHuber.huberLoss`. -/
theorem huberLoss_def (γ u : ℝ) :
    huberLoss γ u = if |u| ≤ γ then u ^ 2 / 2 else γ * |u| - γ ^ 2 / 2 := by
  dsimp only [huberLoss]
  rw [Optimization.huber_def]
  split_ifs <;> ring

/-- Definitional unfolding of `ProbabilityTheory.AdaptiveHuber.huberDeriv`. -/
theorem huberDeriv_def (γ u : ℝ) :
    huberDeriv γ u = max (-γ) (min γ u) :=
  Optimization.huberDeriv_def γ u

/-- Quadratic-regime formula for `ProbabilityTheory.AdaptiveHuber.huberLoss` when $|u| \le \gamma$.
-/
@[simp, grind =]
theorem huberLoss_of_abs_le {γ u : ℝ} (h : |u| ≤ γ) : huberLoss γ u = u ^ 2 / 2 := by
  dsimp only [huberLoss]
  rw [Optimization.huber_of_abs_le h]; ring

/-- Linear-regime formula for `ProbabilityTheory.AdaptiveHuber.huberLoss` when $\gamma < |u|$. -/
theorem huberLoss_of_lt_abs {γ u : ℝ} (h : γ < |u|) :
    huberLoss γ u = γ * |u| - γ ^ 2 / 2 := by
  dsimp only [huberLoss]
  rw [Optimization.huber_of_lt_abs h]; ring

/-- Vanishing of `ProbabilityTheory.AdaptiveHuber.huberLoss` at threshold $\gamma = 0$. -/
@[simp]
theorem huberLoss_zero_left (u : ℝ) : huberLoss 0 u = 0 := by
  rcases le_or_gt |u| 0 with h | h
  · rw [huberLoss_of_abs_le h, abs_eq_zero.mp (le_antisymm h (abs_nonneg u))]; ring
  · rw [huberLoss_of_lt_abs h]; ring

/-- Evenness of `ProbabilityTheory.AdaptiveHuber.huberLoss`: $\ell_\gamma(-u) = \ell_\gamma(u)$. -/
@[simp]
theorem huberLoss_neg (γ u : ℝ) : huberLoss γ (-u) = huberLoss γ u :=
  Optimization.huber_neg γ u

/-- Dependence of `ProbabilityTheory.AdaptiveHuber.huberLoss` on $|u|$ alone. -/
@[simp]
theorem huberLoss_abs (γ u : ℝ) : huberLoss γ |u| = huberLoss γ u := by
  simp [huberLoss_def]

/-- Vanishing of `ProbabilityTheory.AdaptiveHuber.huberLoss` at the origin for $\gamma \ge 0$. -/
theorem huberLoss_zero {γ : ℝ} (hγ : 0 ≤ γ) : huberLoss γ 0 = 0 :=
  Optimization.huber_zero hγ

/-- Nonnegativity of `ProbabilityTheory.AdaptiveHuber.huberLoss` for $\gamma \ge 0$. -/
theorem huberLoss_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (u : ℝ) : 0 ≤ huberLoss γ u :=
  Optimization.huber_nonneg hγ u

/-- Linear domination of `ProbabilityTheory.AdaptiveHuber.huberLoss` for $\gamma \ge 0$:
$\ell_\gamma(u) \le \gamma |u|$. -/
theorem huberLoss_le_mul_abs {γ : ℝ} (hγ : 0 ≤ γ) (u : ℝ) : huberLoss γ u ≤ γ * |u| := by
  by_cases h : |u| ≤ γ
  · rw [huberLoss_of_abs_le h, ← sq_abs u]
    nlinarith [abs_nonneg u]
  · rw [huberLoss_of_lt_abs (lt_of_not_ge h)]
    linarith [sq_nonneg γ]

/-- Global quadratic upper bound for `ProbabilityTheory.AdaptiveHuber.huberLoss`:
$\ell_\gamma(u) \le u^2 / 2$. -/
theorem huberLoss_le_sq_div_two (γ u : ℝ) : huberLoss γ u ≤ u ^ 2 / 2 := by
  by_cases h : |u| ≤ γ
  · rw [huberLoss_of_abs_le h]
  · rw [huberLoss_of_lt_abs (lt_of_not_ge h), ← sq_abs u]
    nlinarith [sq_nonneg (|u| - γ)]

/-- For $\gamma > 0$, `ProbabilityTheory.AdaptiveHuber.huberLoss γ u` vanishes if and only if
$u = 0$. -/
theorem huberLoss_eq_zero_iff {γ : ℝ} (hγ : 0 < γ) {u : ℝ} : huberLoss γ u = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hu ↦ hu ▸ huberLoss_zero hγ.le⟩
  rcases le_or_gt |u| γ with h | h
  · rw [huberLoss_of_abs_le h] at h0; nlinarith
  · rw [huberLoss_of_lt_abs h] at h0
    have hpos : 0 < γ * (|u| - γ / 2) := mul_pos hγ (by linarith)
    linarith

/-- Quadratic homogeneity of `ProbabilityTheory.AdaptiveHuber.huberLoss` under nonnegative joint
rescaling of $(\gamma, u)$. -/
theorem huberLoss_mul {c : ℝ} (hc : 0 ≤ c) (γ u : ℝ) :
    huberLoss (c * γ) (c * u) = c ^ 2 * huberLoss γ u := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · simp only [huberLoss_def, abs_mul, abs_of_pos hc_pos, mul_le_mul_iff_right₀ hc_pos]
    split_ifs <;> ring

/-- Piecewise formula for `ProbabilityTheory.AdaptiveHuber.huberDeriv` when $\gamma \ge 0$. -/
theorem huberDeriv_eq_ite {γ : ℝ} (hγ : 0 ≤ γ) (u : ℝ) :
    huberDeriv γ u = if |u| ≤ γ then u else if 0 ≤ u then γ else -γ := by
  rw [huberDeriv_def]
  split_ifs with h1 h2
  · obtain ⟨hlo, hhi⟩ := abs_le.1 h1
    rw [min_eq_right hhi, max_eq_right hlo]
  · have hgt : γ < |u| := lt_of_not_ge h1
    rw [abs_of_nonneg h2] at hgt
    rw [min_eq_left hgt.le, max_eq_right (by linarith)]
  · have hlt : u < 0 := lt_of_not_ge h2
    have hgt : γ < -u := by simpa [abs_of_neg hlt] using lt_of_not_ge h1
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]

/-- Vanishing of `ProbabilityTheory.AdaptiveHuber.huberDeriv` at threshold $\gamma = 0$. -/
@[simp]
theorem huberDeriv_zero_left (u : ℝ) : huberDeriv 0 u = 0 := by
  rw [huberDeriv_def, neg_zero]
  rcases le_total 0 u with h | h
  · rw [min_eq_left h, max_self]
  · rw [min_eq_right h, max_eq_left h]

/-- Vanishing of `ProbabilityTheory.AdaptiveHuber.huberDeriv` at $u = 0$ for $\gamma \ge 0$. -/
theorem huberDeriv_zero {γ : ℝ} (hγ : 0 ≤ γ) : huberDeriv γ 0 = 0 :=
  Optimization.huberDeriv_of_abs_le (by simpa using hγ)

/-- Identity-regime formula for `ProbabilityTheory.AdaptiveHuber.huberDeriv` when $|u| \le \gamma$.
-/
@[simp, grind =]
theorem huberDeriv_of_abs_le {γ u : ℝ} (h : |u| ≤ γ) : huberDeriv γ u = u :=
  Optimization.huberDeriv_of_abs_le h

/-- Clamped value of `ProbabilityTheory.AdaptiveHuber.huberDeriv` for $u \ge \gamma \ge 0$. -/
theorem huberDeriv_of_le {γ u : ℝ} (hγ : 0 ≤ γ) (h : γ ≤ u) : huberDeriv γ u = γ :=
  Optimization.huberDeriv_of_le hγ h

/-- Clamped value of `ProbabilityTheory.AdaptiveHuber.huberDeriv` for $u \le -\gamma \le 0$. -/
theorem huberDeriv_of_le_neg {γ u : ℝ} (hγ : 0 ≤ γ) (h : u ≤ -γ) :
    huberDeriv γ u = -γ :=
  Optimization.huberDeriv_of_le_neg hγ h

/-- Oddness of `ProbabilityTheory.AdaptiveHuber.huberDeriv` when $\gamma \ge 0$:
$\psi_\gamma(-u) = -\psi_\gamma(u)$. -/
theorem huberDeriv_neg {γ : ℝ} (hγ : 0 ≤ γ) (u : ℝ) :
    huberDeriv γ (-u) = -huberDeriv γ u := by
  rcases le_total u (-γ) with h1 | h1
  · rw [huberDeriv_of_le_neg hγ h1, huberDeriv_of_le hγ (by linarith), neg_neg]
  · rcases le_total u γ with h2 | h2
    · have habs : |u| ≤ γ := abs_le.2 ⟨h1, h2⟩
      rw [huberDeriv_of_abs_le (by simpa using habs), huberDeriv_of_abs_le habs]
    · rw [huberDeriv_of_le hγ h2, huberDeriv_of_le_neg hγ (by linarith)]

/-- Uniform bound on `ProbabilityTheory.AdaptiveHuber.huberDeriv` for $\gamma \ge 0$:
$|\psi_\gamma(u)| \le \gamma$. -/
theorem abs_huberDeriv_le {γ : ℝ} (hγ : 0 ≤ γ) (u : ℝ) : |huberDeriv γ u| ≤ γ := by
  rw [huberDeriv_def, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Contraction bound on `ProbabilityTheory.AdaptiveHuber.huberDeriv` for $\gamma \ge 0$:
$|\psi_\gamma(u)| \le |u|$. -/
theorem abs_huberDeriv_le_abs {γ : ℝ} (hγ : 0 ≤ γ) (u : ℝ) :
    |huberDeriv γ u| ≤ |u| := by
  by_cases h : |u| ≤ γ
  · rw [huberDeriv_of_abs_le h]
  · exact (abs_huberDeriv_le hγ u).trans (le_of_not_ge h)

/-- Positive homogeneity of `ProbabilityTheory.AdaptiveHuber.huberDeriv` for $c \ge 0$. -/
theorem huberDeriv_mul {c : ℝ} (hc : 0 ≤ c) (γ u : ℝ) :
    huberDeriv (c * γ) (c * u) = c * huberDeriv γ u := by
  rw [huberDeriv_def, huberDeriv_def, ← mul_neg, ← mul_min_of_nonneg _ _ hc,
    ← mul_max_of_nonneg _ _ hc]

/-- Monotonicity of `ProbabilityTheory.AdaptiveHuber.huberDeriv γ` on $\mathbb{R}$. -/
theorem monotone_huberDeriv (γ : ℝ) : Monotone (huberDeriv γ) :=
  Optimization.monotone_huberDeriv γ

/-- Bridge between `ProbabilityTheory.AdaptiveHuber.huberLoss` and `VariationalAnalysis.huberLoss`:
$\ell_\gamma(u) = \gamma \, h_\gamma(u)$ for all $\gamma, u \in \mathbb{R}$. -/
theorem huberLoss_eq_mul_variationalHuberLoss (γ u : ℝ) :
    huberLoss γ u = γ * VariationalAnalysis.huberLoss γ u := by
  rw [huberLoss_def, VariationalAnalysis.huberLoss_def]
  split_ifs with h
  · rcases eq_or_ne γ 0 with rfl | hγ0
    · have hu0 : u = 0 := abs_nonpos_iff.1 h
      simp [hu0]
    · field_simp [hγ0]
  · ring

end HuberLossBasic

/-! ### 2. Calculus, convexity, Lipschitz continuity, and truncated quadratic coercivity -/

section CalculusAndCoercivity

/-- For $\gamma \ge 0$, `ProbabilityTheory.AdaptiveHuber.huberLoss γ` is everywhere differentiable
on $\mathbb{R}$ with derivative `ProbabilityTheory.AdaptiveHuber.huberDeriv γ`. -/
theorem hasDerivAt_huberLoss {γ : ℝ} (hγ : 0 ≤ γ) (u : ℝ) :
    HasDerivAt (huberLoss γ) (huberDeriv γ u) u :=
  Optimization.hasDerivAt_huber hγ u

/-- For $\gamma \ge 0$, `ProbabilityTheory.AdaptiveHuber.huberLoss γ` is everywhere differentiable
on $\mathbb{R}$. -/
theorem differentiable_huberLoss {γ : ℝ} (hγ : 0 ≤ γ) : Differentiable ℝ (huberLoss γ) :=
  fun u ↦ (hasDerivAt_huberLoss hγ u).differentiableAt

/-- Derivative formula `deriv (huberLoss γ) u = huberDeriv γ u` for $\gamma \ge 0$. -/
@[simp]
theorem deriv_huberLoss {γ : ℝ} (hγ : 0 ≤ γ) (u : ℝ) :
    deriv (huberLoss γ) u = huberDeriv γ u :=
  (hasDerivAt_huberLoss hγ u).deriv

/-- $1$-Lipschitz bound for `ProbabilityTheory.AdaptiveHuber.huberDeriv γ`. -/
theorem abs_huberDeriv_sub_le (γ u v : ℝ) :
    |huberDeriv γ u - huberDeriv γ v| ≤ |u - v| := by
  have hmin : |min γ u - min γ v| ≤ |u - v| := by
    rcases le_total γ u with hu | hu <;> rcases le_total γ v with hv | hv
    · rw [min_eq_left hu, min_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left hu, min_eq_right hv, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right hu, min_eq_left hv, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right hu, min_eq_right hv]
  set x := min γ u; set y := min γ v
  have hmax : |max (-γ) x - max (-γ) y| ≤ |x - y| := by
    rcases le_total (-γ) x with hx | hx <;> rcases le_total (-γ) y with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_right hy, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
  simpa only [huberDeriv_def] using hmax.trans hmin

/-- `ProbabilityTheory.AdaptiveHuber.huberDeriv γ` is globally $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_huberDeriv (γ : ℝ) : LipschitzWith 1 (huberDeriv γ) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    simpa [Real.dist_eq] using abs_huberDeriv_sub_le γ u v

/-- Continuity of `ProbabilityTheory.AdaptiveHuber.huberDeriv γ` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_huberDeriv (γ : ℝ) : Continuous (huberDeriv γ) :=
  (lipschitzWith_huberDeriv γ).continuous

/-- For $\gamma \ge 0$, `ProbabilityTheory.AdaptiveHuber.huberLoss γ` is globally $\gamma$-Lipschitz
on $\mathbb{R}$. -/
theorem lipschitzWith_huberLoss {γ : ℝ} (hγ : 0 ≤ γ) :
    LipschitzWith (Real.toNNReal γ) (huberLoss γ) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun u ↦ (hasDerivAt_huberLoss hγ u).differentiableAt) fun u ↦ ?_
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal γ hγ, coe_nnNorm, Real.norm_eq_abs,
    (hasDerivAt_huberLoss hγ u).deriv]
  exact abs_huberDeriv_le hγ u

/-- Lipschitz inequality for `ProbabilityTheory.AdaptiveHuber.huberLoss` ($\gamma \ge 0$):
$|\ell_\gamma(u) - \ell_\gamma(v)| \le \gamma |u - v|$. -/
theorem abs_huberLoss_sub_le {γ : ℝ} (hγ : 0 ≤ γ) (u v : ℝ) :
    |huberLoss γ u - huberLoss γ v| ≤ γ * |u - v| := by
  simpa [Real.dist_eq, Real.coe_toNNReal γ hγ] using (lipschitzWith_huberLoss hγ).dist_le_mul u v

/-- For $\gamma \ge 0$, `ProbabilityTheory.AdaptiveHuber.huberLoss γ` is globally convex on
$\mathbb{R}$. -/
theorem convexOn_huberLoss {γ : ℝ} (hγ : 0 ≤ γ) : ConvexOn ℝ Set.univ (huberLoss γ) :=
  Optimization.convexOn_huber hγ

/-- Monotonicity pairing inequality for `ProbabilityTheory.AdaptiveHuber.huberDeriv`:
$0 \le (\psi_\gamma(u) - \psi_\gamma(v)) (u - v)$. -/
theorem huberDeriv_sub_mul_nonneg (γ u v : ℝ) :
    0 ≤ (huberDeriv γ u - huberDeriv γ v) * (u - v) := by
  rcases le_total u v with huv | hvu
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (Optimization.monotone_huberDeriv γ huv))
      (sub_nonpos.2 huv)
  · exact mul_nonneg (sub_nonneg.2 (Optimization.monotone_huberDeriv γ hvu)) (sub_nonneg.2 hvu)

/-- Exact quadratic identity for `ProbabilityTheory.AdaptiveHuber.huberDeriv` when $|e| \le \gamma /
2$ and
$|u| \le \gamma / 2$: $(\psi_\gamma(e) - \psi_\gamma(e - u)) u = u^2$. -/
theorem huberDeriv_sub_mul_eq_sq {γ e u : ℝ} (hγ : 0 ≤ γ) (he : |e| ≤ γ / 2)
    (hu : |u| ≤ γ / 2) :
    (huberDeriv γ e - huberDeriv γ (e - u)) * u = u ^ 2 := by
  have heγ : |e| ≤ γ := he.trans (by linarith)
  have heu : |e - u| ≤ γ := (abs_sub e u).trans (by linarith)
  rw [huberDeriv_of_abs_le heγ, huberDeriv_of_abs_le heu]
  ring

/-- **Truncated quadratic coercivity of Huber score**: when $\gamma \ge 0$ and $|e| \le \gamma / 2$,
$\min(|u|, \gamma / 2) |u| \le (\psi_\gamma(e) - \psi_\gamma(e - u)) u$ for all
$u \in \mathbb{R}$. -/
theorem min_abs_half_mul_abs_le_huberDeriv_sub_mul {γ e u : ℝ} (hγ : 0 ≤ γ)
    (he : |e| ≤ γ / 2) :
    min |u| (γ / 2) * |u| ≤ (huberDeriv γ e - huberDeriv γ (e - u)) * u := by
  have heγ : |e| ≤ γ := he.trans (by linarith)
  rw [huberDeriv_of_abs_le heγ]
  by_cases hu : |u| ≤ γ / 2
  · rw [min_eq_left hu]
    have heu : |e - u| ≤ γ := (abs_sub e u).trans (by linarith)
    rw [huberDeriv_of_abs_le heu, ← sq, sq_abs]
    nlinarith
  · have hgu : γ / 2 < |u| := lt_of_not_ge hu
    rw [min_eq_right hgu.le]
    by_cases heu : |e - u| ≤ γ
    · rw [huberDeriv_of_abs_le heu]
      have hsq : u ^ 2 = |u| * |u| := by rw [← sq_abs u, sq]
      calc (γ / 2) * |u| ≤ |u| * |u| := mul_le_mul_of_nonneg_right hgu.le (abs_nonneg u)
        _ = (e - (e - u)) * u := by rw [← hsq]; ring
    · have hgt : γ < |e - u| := lt_of_not_ge heu
      have he_le := abs_le.1 he
      rcases le_or_gt 0 u with hu0 | hu0
      · rw [abs_of_nonneg hu0] at hgu
        have hneg : e - u < -γ := by
          linarith [abs_of_neg (by linarith : e - u < 0)]
        rw [huberDeriv_of_le_neg hγ hneg.le, abs_of_nonneg hu0]
        nlinarith
      · rw [abs_of_neg hu0] at hgu
        have hpos : γ < e - u := by
          linarith [abs_of_pos (by linarith : 0 < e - u)]
        rw [huberDeriv_of_le hγ hpos.le, abs_of_neg hu0]
        nlinarith

end CalculusAndCoercivity

/-! ### 3. Unconditional and conditional moment bounds and sharpness -/

section MomentBounds

/-- Pointwise truncation bias bound for `ProbabilityTheory.AdaptiveHuber.huberDeriv` ($\gamma > 0$,
$\kappa \ge 0$): $|u - \psi_\gamma(u)| \le |u|^{1 + \kappa} \gamma^{-\kappa}$. -/
theorem abs_sub_huberDeriv_le_rpow {γ κ : ℝ} (hγ : 0 < γ) (hκ : 0 ≤ κ) (u : ℝ) :
    |u - huberDeriv γ u| ≤ |u| ^ (1 + κ) * γ ^ (-κ) := by
  by_cases h : |u| ≤ γ
  · rw [huberDeriv_of_abs_le h, sub_self, abs_zero]
    positivity
  · have hlt : γ < |u| := lt_of_not_ge h
    have hu_pos : 0 < |u| := hγ.trans hlt
    have hdiff : |u - huberDeriv γ u| ≤ |u| := by
      rcases le_or_gt 0 u with hu0 | hu0
      · rw [abs_of_nonneg hu0] at hlt ⊢
        rw [huberDeriv_of_le hγ.le hlt.le, abs_of_nonneg (by linarith)]
        linarith
      · rw [abs_of_neg hu0] at hlt ⊢
        rw [huberDeriv_of_le_neg hγ.le (by linarith), abs_of_nonpos (by linarith)]
        linarith
    have hratio : 1 ≤ (|u| / γ) ^ κ := by
      have h1 : (1 : ℝ) ≤ |u| / γ := (one_le_div hγ).2 hlt.le
      simpa using Real.rpow_le_rpow zero_le_one h1 hκ
    have hpow : |u| ≤ |u| ^ (1 + κ) * γ ^ (-κ) := by
      calc |u| = |u| * 1 := (mul_one _).symm
        _ ≤ |u| * (|u| / γ) ^ κ := mul_le_mul_of_nonneg_left hratio hu_pos.le
        _ = |u| * (|u| ^ κ * γ ^ (-κ)) := by
            rw [Real.div_rpow hu_pos.le hγ.le, Real.rpow_neg hγ.le, div_eq_mul_inv]
        _ = (|u| ^ (1 : ℝ) * |u| ^ κ) * γ ^ (-κ) := by rw [Real.rpow_one, mul_assoc]
        _ = |u| ^ (1 + κ) * γ ^ (-κ) := by rw [← Real.rpow_add hu_pos]
    exact hdiff.trans hpow

private lemma integrable_huberDeriv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ε : Ω → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) (hε : Integrable ε μ) :
    Integrable (fun ω ↦ huberDeriv γ (ε ω)) μ := by
  refine hε.mono ((lipschitzWith_huberDeriv γ).continuous.comp_aestronglyMeasurable
    hε.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  simpa [Real.norm_eq_abs] using abs_huberDeriv_le_abs hγ (ε ω)

/-- **Unconditional first-moment truncation bias bound**: if $\mathbb{E}[\varepsilon] = 0$ and
$\mathbb{E}[|\varepsilon|^{1 + \kappa}] \le v$ ($\gamma > 0$, $\kappa \ge 0$), then
$|\mathbb{E}[\psi_\gamma(\varepsilon)]| \le v \gamma^{-\kappa}$. -/
theorem abs_integral_huberDeriv_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ε : Ω → ℝ} {γ κ v : ℝ} (hγ : 0 < γ) (hκ : 0 ≤ κ)
    (hε : Integrable ε μ) (hpow : Integrable (fun ω ↦ |ε ω| ^ (1 + κ)) μ)
    (hzero : ∫ ω, ε ω ∂μ = 0) (hmom : ∫ ω, |ε ω| ^ (1 + κ) ∂μ ≤ v) :
    |∫ ω, huberDeriv γ (ε ω) ∂μ| ≤ v * γ ^ (-κ) := by
  have hhub : Integrable (fun ω ↦ huberDeriv γ (ε ω)) μ :=
    integrable_huberDeriv hγ.le hε
  have hsub : ∫ ω, huberDeriv γ (ε ω) ∂μ = ∫ ω, (huberDeriv γ (ε ω) - ε ω) ∂μ := by
    rw [integral_sub hhub hε, hzero, sub_zero]
  rw [hsub]
  calc |∫ ω, (huberDeriv γ (ε ω) - ε ω) ∂μ|
      ≤ ∫ ω, |huberDeriv γ (ε ω) - ε ω| ∂μ := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun ω ↦ huberDeriv γ (ε ω) - ε ω)
    _ ≤ ∫ ω, |ε ω| ^ (1 + κ) * γ ^ (-κ) ∂μ :=
        integral_mono (hhub.sub hε).abs (hpow.mul_const _) fun ω ↦ by
          simpa [abs_sub_comm] using abs_sub_huberDeriv_le_rpow hγ hκ (ε ω)
    _ = (∫ ω, |ε ω| ^ (1 + κ) ∂μ) * γ ^ (-κ) := integral_mul_const _ _
    _ ≤ v * γ ^ (-κ) := mul_le_mul_of_nonneg_right hmom (by positivity)

/-- **Conditional first-moment truncation bias bound**: if $\mathbb{E}[\varepsilon \mid m] = 0$
and $\mathbb{E}[|\varepsilon|^{1 + \kappa} \mid m] \le v$ a.e. ($\gamma > 0$, $\kappa \ge 0$), then
$|\mathbb{E}[\psi_\gamma(\varepsilon) \mid m]| \le v \gamma^{-\kappa}$ a.e. -/
theorem abs_condExp_huberDeriv_ae_le {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} {ε : Ω → ℝ} {γ κ v : ℝ} (hγ : 0 < γ) (hκ : 0 ≤ κ)
    (hε : Integrable ε μ) (hpow : Integrable (fun ω ↦ |ε ω| ^ (1 + κ)) μ)
    (hzero : μ[ε | m] =ᵐ[μ] 0)
    (hmom : μ[fun ω ↦ |ε ω| ^ (1 + κ) | m] ≤ᵐ[μ] fun _ ↦ v) :
    |(μ[fun ω ↦ huberDeriv γ (ε ω) | m])| ≤ᵐ[μ] fun _ ↦ v * γ ^ (-κ) := by
  have hhub : Integrable (fun ω ↦ huberDeriv γ (ε ω)) μ :=
    integrable_huberDeriv hγ.le hε
  have hce_sub : μ[fun ω ↦ huberDeriv γ (ε ω) | m] =ᵐ[μ]
      μ[fun ω ↦ huberDeriv γ (ε ω) - ε ω | m] := by
    have h1 := condExp_sub hhub hε m
    filter_upwards [h1, hzero] with ω hω hz
    change μ[fun ω' ↦ huberDeriv γ (ε ω') - ε ω' | m] ω =
      μ[fun ω' ↦ huberDeriv γ (ε ω') | m] ω - μ[ε | m] ω at hω
    change μ[ε | m] ω = 0 at hz
    linarith
  have habs_ce := abs_condExp_ae_le_condExp_abs (m := m) (μ := μ)
    (fun ω ↦ huberDeriv γ (ε ω) - ε ω)
  have hmono : μ[fun ω ↦ |huberDeriv γ (ε ω) - ε ω| | m] ≤ᵐ[μ]
      μ[fun ω ↦ |ε ω| ^ (1 + κ) * γ ^ (-κ) | m] :=
    condExp_mono (hhub.sub hε).abs (hpow.mul_const _)
      (ae_of_all _ fun ω ↦ by simpa [abs_sub_comm] using abs_sub_huberDeriv_le_rpow hγ hκ (ε ω))
  have hsmul : μ[fun ω ↦ |ε ω| ^ (1 + κ) * γ ^ (-κ) | m] =ᵐ[μ]
      fun ω ↦ γ ^ (-κ) * μ[fun ω' ↦ |ε ω'| ^ (1 + κ) | m] ω := by
    rw [show (fun ω ↦ |ε ω| ^ (1 + κ) * γ ^ (-κ)) =
        (γ ^ (-κ)) • fun ω ↦ |ε ω| ^ (1 + κ) by ext ω; simp [smul_eq_mul, mul_comm]]
    exact condExp_smul (γ ^ (-κ)) (fun ω ↦ |ε ω| ^ (1 + κ)) m
  filter_upwards [hce_sub, habs_ce, hmono, hsmul, hmom] with ω hce habs hm hs hmv
  have h1 : |μ[fun ω' ↦ huberDeriv γ (ε ω') | m] ω| =
      |μ[fun ω' ↦ huberDeriv γ (ε ω') - ε ω' | m] ω| := congrArg abs hce
  have h2 : |μ[fun ω' ↦ huberDeriv γ (ε ω') - ε ω' | m] ω| ≤
      μ[fun ω' ↦ |huberDeriv γ (ε ω') - ε ω'| | m] ω := habs
  have h3 : γ ^ (-κ) * μ[fun ω' ↦ |ε ω'| ^ (1 + κ) | m] ω ≤ v * γ ^ (-κ) := by
    rw [mul_comm v (γ ^ (-κ))]
    exact mul_le_mul_of_nonneg_left hmv (by positivity)
  exact (h1.trans_le h2).trans (hm.trans (hs.trans_le h3))

private lemma huberDeriv_sq_le_rpow {γ κ : ℝ} (hγ : 0 < γ) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    (u : ℝ) : (huberDeriv γ u) ^ 2 ≤ γ ^ (1 - κ) * |u| ^ (1 + κ) := by
  by_cases h : |u| ≤ γ
  · rw [huberDeriv_of_abs_le h]
    rcases eq_or_lt_of_le (abs_nonneg u) with hu0 | hu_pos
    · have hu' : u = 0 := abs_eq_zero.1 hu0.symm
      rw [hu']; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, abs_zero]
      positivity
    · have h1 : |u| ^ (1 - κ) ≤ γ ^ (1 - κ) :=
        Real.rpow_le_rpow hu_pos.le h (sub_nonneg.2 hκ₁)
      have h2 : |u| ^ (2 : ℝ) = |u| ^ (1 - κ) * |u| ^ (1 + κ) := by
        rw [← Real.rpow_add hu_pos]; ring_nf
      calc u ^ 2 = |u| ^ (2 : ℕ) := (sq_abs u).symm
        _ = |u| ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
        _ = |u| ^ (1 - κ) * |u| ^ (1 + κ) := h2
        _ ≤ γ ^ (1 - κ) * |u| ^ (1 + κ) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hu_pos.le _)
  · have hlt : γ < |u| := lt_of_not_ge h
    have hsq : (huberDeriv γ u) ^ 2 ≤ γ ^ 2 := by
      rw [← sq_abs (huberDeriv γ u)]
      exact sq_le_sq' (by linarith [abs_huberDeriv_le hγ.le u, abs_nonneg (huberDeriv γ u)])
        (abs_huberDeriv_le hγ.le u)
    have hpow : γ ^ (1 + κ) ≤ |u| ^ (1 + κ) :=
      Real.rpow_le_rpow hγ.le hlt.le (by linarith)
    have hdecomp : γ ^ (2 : ℝ) = γ ^ (1 - κ) * γ ^ (1 + κ) := by
      rw [← Real.rpow_add hγ]; ring_nf
    calc (huberDeriv γ u) ^ 2 ≤ γ ^ (2 : ℕ) := hsq
      _ = γ ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      _ = γ ^ (1 - κ) * γ ^ (1 + κ) := hdecomp
      _ ≤ γ ^ (1 - κ) * |u| ^ (1 + κ) :=
          mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hγ.le _)

/-- Pointwise second-moment bound for `ProbabilityTheory.AdaptiveHuber.huberDeriv` ($\gamma > 0$,
$0 \le \kappa \le 1$): $\psi_\gamma(u)^2 \le 2 \gamma^{1 - \kappa} |u|^{1 + \kappa}$. -/
theorem huberDeriv_sq_le_two_mul_rpow {γ κ : ℝ} (hγ : 0 < γ) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    (u : ℝ) : (huberDeriv γ u) ^ 2 ≤ 2 * γ ^ (1 - κ) * |u| ^ (1 + κ) := by
  have h1 := huberDeriv_sq_le_rpow hγ hκ₀ hκ₁ u
  have hnn : 0 ≤ γ ^ (1 - κ) * |u| ^ (1 + κ) :=
    mul_nonneg (Real.rpow_nonneg hγ.le _) (Real.rpow_nonneg (abs_nonneg u) _)
  linarith

private lemma integrable_huberDeriv_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ε : Ω → ℝ} {γ κ : ℝ} (hγ : 0 < γ) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    (hε_meas : AEStronglyMeasurable ε μ) (hpow : Integrable (fun ω ↦ |ε ω| ^ (1 + κ)) μ) :
    Integrable (fun ω ↦ (huberDeriv γ (ε ω)) ^ 2) μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ (huberDeriv γ (ε ω)) ^ 2) μ :=
    ((lipschitzWith_huberDeriv γ).continuous.pow 2).comp_aestronglyMeasurable hε_meas
  refine (hpow.const_mul (γ ^ (1 - κ))).mono' hmeas (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact huberDeriv_sq_le_rpow hγ hκ₀ hκ₁ (ε ω)

/-- **Unconditional second-moment bound for Huber score**: for $\gamma > 0$ and
$0 \le \kappa \le 1$, if $\mathbb{E}[|\varepsilon|^{1 + \kappa}] \le v$, then
$\mathbb{E}[\psi_\gamma(\varepsilon)^2] \le 2 v \gamma^{1 - \kappa}$. -/
theorem integral_huberDeriv_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ε : Ω → ℝ} {γ κ v : ℝ} (hγ : 0 < γ) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    (hε_meas : AEStronglyMeasurable ε μ) (hpow : Integrable (fun ω ↦ |ε ω| ^ (1 + κ)) μ)
    (hmom : ∫ ω, |ε ω| ^ (1 + κ) ∂μ ≤ v) :
    ∫ ω, (huberDeriv γ (ε ω)) ^ 2 ∂μ ≤ 2 * v * γ ^ (1 - κ) := by
  have hsq : Integrable (fun ω ↦ (huberDeriv γ (ε ω)) ^ 2) μ :=
    integrable_huberDeriv_sq hγ hκ₀ hκ₁ hε_meas hpow
  calc ∫ ω, (huberDeriv γ (ε ω)) ^ 2 ∂μ
      ≤ ∫ ω, 2 * γ ^ (1 - κ) * |ε ω| ^ (1 + κ) ∂μ :=
        integral_mono hsq (hpow.const_mul _) fun ω ↦
          huberDeriv_sq_le_two_mul_rpow hγ hκ₀ hκ₁ (ε ω)
    _ = 2 * γ ^ (1 - κ) * ∫ ω, |ε ω| ^ (1 + κ) ∂μ := integral_const_mul _ _
    _ ≤ 2 * v * γ ^ (1 - κ) := by
        rw [mul_assoc 2 v (γ ^ (1 - κ)), mul_comm v (γ ^ (1 - κ)), ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hmom (by positivity)

/-- **Conditional second-moment bound for Huber score**: for $\gamma > 0$ and
$0 \le \kappa \le 1$, if $\mathbb{E}[|\varepsilon|^{1 + \kappa} \mid m] \le v$ a.e., then
$\mathbb{E}[\psi_\gamma(\varepsilon)^2 \mid m] \le 2 v \gamma^{1 - \kappa}$ a.e. -/
theorem condExp_huberDeriv_sq_ae_le {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} {ε : Ω → ℝ} {γ κ v : ℝ} (hγ : 0 < γ) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    (hε_meas : AEStronglyMeasurable ε μ) (hpow : Integrable (fun ω ↦ |ε ω| ^ (1 + κ)) μ)
    (hmom : μ[fun ω ↦ |ε ω| ^ (1 + κ) | m] ≤ᵐ[μ] fun _ ↦ v) :
    μ[fun ω ↦ (huberDeriv γ (ε ω)) ^ 2 | m] ≤ᵐ[μ] fun _ ↦ 2 * v * γ ^ (1 - κ) := by
  have hsq : Integrable (fun ω ↦ (huberDeriv γ (ε ω)) ^ 2) μ :=
    integrable_huberDeriv_sq hγ hκ₀ hκ₁ hε_meas hpow
  have hmono : μ[fun ω ↦ (huberDeriv γ (ε ω)) ^ 2 | m] ≤ᵐ[μ]
      μ[fun ω ↦ (2 * γ ^ (1 - κ)) * |ε ω| ^ (1 + κ) | m] :=
    condExp_mono hsq (hpow.const_mul _) (ae_of_all _ fun ω ↦
      huberDeriv_sq_le_two_mul_rpow hγ hκ₀ hκ₁ (ε ω))
  have hsmul : μ[fun ω ↦ (2 * γ ^ (1 - κ)) * |ε ω| ^ (1 + κ) | m] =ᵐ[μ]
      fun ω ↦ (2 * γ ^ (1 - κ)) * μ[fun ω' ↦ |ε ω'| ^ (1 + κ) | m] ω := by
    rw [show (fun ω ↦ (2 * γ ^ (1 - κ)) * |ε ω| ^ (1 + κ)) =
        (2 * γ ^ (1 - κ)) • fun ω ↦ |ε ω| ^ (1 + κ) by ext ω; simp [smul_eq_mul]]
    exact condExp_smul (2 * γ ^ (1 - κ)) (fun ω ↦ |ε ω| ^ (1 + κ)) m
  filter_upwards [hmono, hsmul, hmom] with ω hm hs hmv
  calc μ[fun ω' ↦ (huberDeriv γ (ε ω')) ^ 2 | m] ω
      ≤ (2 * γ ^ (1 - κ)) * μ[fun ω' ↦ |ε ω'| ^ (1 + κ) | m] ω := hm.trans_eq hs
    _ ≤ (2 * γ ^ (1 - κ)) * v := mul_le_mul_of_nonneg_left hmv (by positivity)
    _ = 2 * v * γ ^ (1 - κ) := by ring

/-- Scalar Young inequality for quadratic domination by $(1 + \kappa)$-moments ($\kappa > 1$,
$v > 0$):
$u^2 \le \frac{2}{1 + \kappa} v^{-\frac{\kappa - 1}{1 + \kappa}} |u|^{1 + \kappa}
+ \frac{\kappa - 1}{1 + \kappa} v^{\frac{2}{1 + \kappa}}$. -/
theorem sq_le_young_rpow {κ v : ℝ} (hκ : 1 < κ) (hv : 0 < v) (u : ℝ) :
    u ^ 2 ≤ (2 / (1 + κ)) * v ^ (-(κ - 1) / (1 + κ)) * |u| ^ (1 + κ) +
      ((κ - 1) / (1 + κ)) * v ^ (2 / (1 + κ)) := by
  set p : ℝ := (1 + κ) / 2
  set q : ℝ := (1 + κ) / (κ - 1)
  have hpq : p.HolderConjugate q := by
    refine ⟨?_, by dsimp [p]; linarith, div_pos (by linarith) (by linarith)⟩
    dsimp [p, q]
    field_simp
    ring
  set r : ℝ := v ^ (1 / (1 + κ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hv _
  set t : ℝ := |u| / r
  have hy := Real.young_inequality_of_nonneg (sq_nonneg t) zero_le_one hpq
  have htp : (t ^ 2) ^ p = t ^ (1 + κ) := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul (div_nonneg (abs_nonneg u) hr_pos.le)]
    congr 1
    dsimp [p]; ring
  have h1q : (1 : ℝ) ^ q = 1 := Real.one_rpow q
  rw [mul_one, htp, h1q] at hy
  have hr2 : r ^ 2 = v ^ (2 / (1 + κ)) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv.le]
    congr 1; ring
  have hr1k : r ^ (1 + κ) = v := by
    dsimp [r]
    rw [← Real.rpow_mul hv.le, one_div_mul_cancel (by linarith), Real.rpow_one]
  have hr_neg : v ^ (2 / (1 + κ)) * v⁻¹ = v ^ (-(κ - 1) / (1 + κ)) := by
    rw [← Real.rpow_neg_one v, ← Real.rpow_add hv]
    congr 1; field_simp; ring
  have hy_mul := mul_le_mul_of_nonneg_right hy (sq_nonneg r)
  have hlhs : t ^ 2 * r ^ 2 = u ^ 2 := by
    dsimp [t]; rw [div_pow, div_mul_cancel₀ _ (sq_pos_of_pos hr_pos).ne', sq_abs]
  have hrhs1 : (t ^ (1 + κ) / p) * r ^ 2 =
      (2 / (1 + κ)) * v ^ (-(κ - 1) / (1 + κ)) * |u| ^ (1 + κ) := by
    dsimp [t, p]
    rw [Real.div_rpow (abs_nonneg u) hr_pos.le, hr1k, hr2, ← hr_neg]
    field_simp [hv.ne']
  have hrhs2 : (1 / q) * r ^ 2 = ((κ - 1) / (1 + κ)) * v ^ (2 / (1 + κ)) := by
    dsimp [q]; rw [hr2]; field_simp
  rw [hlhs, add_mul, hrhs1, hrhs2] at hy_mul
  exact hy_mul

/-- **Conditional Lyapunov / Young bridge for $\kappa \ge 1$**: on a finite measure space with
$m \le m_0$, if $\mathbb{E}[|\varepsilon|^{1 + \kappa} \mid m] \le v$ a.e. for $v \ge 0$, then
$\mathbb{E}[\varepsilon^2 \mid m] \le v^{2 / (1 + \kappa)}$ a.e. -/
theorem condExp_sq_ae_le_rpow_of_one_le {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {ε : Ω → ℝ} {κ v : ℝ} (hκ : 1 ≤ κ) (hv : 0 ≤ v)
    (hε_meas : AEStronglyMeasurable ε μ) (hpow : Integrable (fun ω ↦ |ε ω| ^ (1 + κ)) μ)
    (hmom : μ[fun ω ↦ |ε ω| ^ (1 + κ) | m] ≤ᵐ[μ] fun _ ↦ v) :
    μ[fun ω ↦ (ε ω) ^ 2 | m] ≤ᵐ[μ] fun _ ↦ v ^ (2 / (1 + κ)) := by
  have hε_sq : Integrable (fun ω ↦ (ε ω) ^ 2) μ := by
    refine ((integrable_const (1 : ℝ)).add hpow).mono'
      ((continuous_pow 2).comp_aestronglyMeasurable hε_meas) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (ε ω)]
    change |ε ω| ^ 2 ≤ 1 + |ε ω| ^ (1 + κ)
    by_cases h1 : |ε ω| ≤ 1
    · have hsq1 : |ε ω| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (ε ω)]
      exact le_add_of_le_of_nonneg hsq1 (Real.rpow_nonneg (abs_nonneg (ε ω)) (1 + κ))
    · have hgt1 : 1 ≤ |ε ω| := (lt_of_not_ge h1).le
      have h2k : |ε ω| ^ (2 : ℕ) ≤ |ε ω| ^ (1 + κ) := by
        rw [← Real.rpow_natCast |ε ω| 2]
        exact Real.rpow_le_rpow_of_exponent_le hgt1 (by norm_num; linarith)
      exact le_add_of_nonneg_of_le zero_le_one h2k
  rcases hκ.eq_or_lt with rfl | hκgt
  · have h2 : (2 / (1 + (1 : ℝ))) = 1 := by norm_num
    rw [h2, Real.rpow_one]
    have heq : (fun ω ↦ (ε ω) ^ 2) = fun ω ↦ |ε ω| ^ (1 + (1 : ℝ)) := by
      ext ω
      rw [show (1 + (1 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rw [heq]
    exact hmom
  · rcases hv.eq_or_lt with rfl | hvpos
    · have h0 : μ[fun ω ↦ |ε ω| ^ (1 + κ) | m] =ᵐ[μ] 0 :=
        hmom.antisymm (condExp_nonneg (ae_of_all _ fun ω ↦
          Real.rpow_nonneg (abs_nonneg (ε ω)) _))
      have hint0 : ∫ ω, |ε ω| ^ (1 + κ) ∂μ = 0 := by
        calc ∫ ω, |ε ω| ^ (1 + κ) ∂μ
            = ∫ ω, μ[fun ω' ↦ |ε ω'| ^ (1 + κ) | m] ω ∂μ := (integral_condExp hm).symm
          _ = ∫ ω, (0 : ℝ) ∂μ := integral_congr_ae h0
          _ = 0 := integral_zero _ _
      have hae0 : (fun ω ↦ |ε ω| ^ (1 + κ)) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _) hpow).1
          hint0
      have hae_sq0 : (fun ω ↦ (ε ω) ^ 2) =ᵐ[μ] 0 := by
        filter_upwards [hae0] with ω hω
        simp only [Pi.zero_apply] at hω ⊢
        have habs0 : |ε ω| = 0 := by
          by_contra hne
          exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) _).ne' hω
        rw [abs_eq_zero.1 habs0]; norm_num
      have hce0 : μ[fun ω ↦ (ε ω) ^ 2 | m] =ᵐ[μ] 0 := by
        simpa using condExp_congr_ae (m := m) hae_sq0
      have hpow0 : (0 : ℝ) ^ (2 / (1 + κ)) = 0 :=
        Real.zero_rpow (div_ne_zero two_ne_zero (by linarith))
      filter_upwards [hce0] with ω hω
      simpa [hpow0] using hω.le
    · set c₁ : ℝ := (2 / (1 + κ)) * v ^ (-(κ - 1) / (1 + κ))
      set c₂ : ℝ := ((κ - 1) / (1 + κ)) * v ^ (2 / (1 + κ))
      have hc₁ : 0 ≤ c₁ := by positivity
      have hmono : μ[fun ω ↦ (ε ω) ^ 2 | m] ≤ᵐ[μ]
          μ[fun ω ↦ c₁ * |ε ω| ^ (1 + κ) + c₂ | m] :=
        condExp_mono hε_sq ((hpow.const_mul c₁).add (integrable_const c₂))
          (ae_of_all _ fun ω ↦ sq_le_young_rpow hκgt hvpos (ε ω))
      have hadd : μ[fun ω ↦ c₁ * |ε ω| ^ (1 + κ) + c₂ | m] =ᵐ[μ]
          μ[fun ω ↦ c₁ * |ε ω| ^ (1 + κ) | m] + μ[fun _ ↦ c₂ | m] :=
        condExp_add (hpow.const_mul c₁) (integrable_const c₂) m
      have hsmul : μ[fun ω ↦ c₁ * |ε ω| ^ (1 + κ) | m] =ᵐ[μ]
          fun ω ↦ c₁ * μ[fun ω' ↦ |ε ω'| ^ (1 + κ) | m] ω := by
        rw [show (fun ω ↦ c₁ * |ε ω| ^ (1 + κ)) = c₁ • fun ω ↦ |ε ω| ^ (1 + κ) by
          ext ω; simp [smul_eq_mul]]
        exact condExp_smul c₁ (fun ω ↦ |ε ω| ^ (1 + κ)) m
      have hconst : μ[fun _ : Ω ↦ c₂ | m] = fun _ ↦ c₂ := condExp_const hm c₂
      filter_upwards [hmono, hadd, hsmul, hmom] with ω hmω haddω hsmω hmvω
      have hcomb : μ[fun ω' ↦ (ε ω') ^ 2 | m] ω ≤
          c₁ * μ[fun ω' ↦ |ε ω'| ^ (1 + κ) | m] ω + c₂ := by
        calc μ[fun ω' ↦ (ε ω') ^ 2 | m] ω
            ≤ μ[fun ω' ↦ c₁ * |ε ω'| ^ (1 + κ) + c₂ | m] ω := hmω
          _ = μ[fun ω' ↦ c₁ * |ε ω'| ^ (1 + κ) | m] ω + μ[fun _ ↦ c₂ | m] ω := haddω
          _ = c₁ * μ[fun ω' ↦ |ε ω'| ^ (1 + κ) | m] ω + c₂ := by rw [hsmω, hconst]
      have hbound : c₁ * v + c₂ = v ^ (2 / (1 + κ)) := by
        dsimp [c₁, c₂]
        have hmul : v ^ (-(κ - 1) / (1 + κ)) * v = v ^ (2 / (1 + κ)) := by
          nth_rw 2 [← Real.rpow_one v]
          rw [← Real.rpow_add hvpos]
          congr 1; field_simp; ring
        calc (2 / (1 + κ)) * v ^ (-(κ - 1) / (1 + κ)) * v +
              ((κ - 1) / (1 + κ)) * v ^ (2 / (1 + κ))
            = (2 / (1 + κ)) * (v ^ (-(κ - 1) / (1 + κ)) * v) +
              ((κ - 1) / (1 + κ)) * v ^ (2 / (1 + κ)) := by ring
          _ = (2 / (1 + κ) + (κ - 1) / (1 + κ)) * v ^ (2 / (1 + κ)) := by rw [hmul]; ring
          _ = v ^ (2 / (1 + κ)) := by
              rw [show 2 / (1 + κ) + (κ - 1) / (1 + κ) = 1 by field_simp; ring, one_mul]
      exact hcomb.trans ((add_le_add (mul_le_mul_of_nonneg_left hmvω hc₁) le_rfl).trans_eq hbound)

/-- **Sharpness witness for $\kappa \le 1$**: on a symmetric Rademacher probability space,
$\varepsilon = \pm 1$ satisfies $\mathbb{E}[\varepsilon] = 0$ and
$\mathbb{E}[|\varepsilon|^{1 + 2}] = 1$, yet at $\gamma = 4$ and $\kappa = 2 > 1$,
$\mathbb{E}[\psi_4(\varepsilon)^2] = 1 > 1/2 = 2 \cdot 1 \cdot 4^{1 - 2}$. -/
theorem exists_integral_huberDeriv_sq_gt_of_gt_one :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ε : Ω → ℝ), Integrable ε μ ∧ Integrable (fun ω ↦ |ε ω| ^ (1 + 2 : ℝ)) μ ∧
      (∫ ω, ε ω ∂μ = 0) ∧ (∫ ω, |ε ω| ^ (1 + 2 : ℝ) ∂μ = 1) ∧
      (∫ ω, (huberDeriv 4 (ε ω)) ^ 2 ∂μ = 1) ∧
      2 * (1 : ℝ) * (4 : ℝ) ^ (1 - 2 : ℝ) < ∫ ω, (huberDeriv 4 (ε ω)) ^ 2 ∂μ := by
  let μ : Measure Bool :=
    ENNReal.ofReal (1 / 2) • Measure.dirac true + ENNReal.ofReal (1 / 2) • Measure.dirac false
  have h12 : ENNReal.ofReal (1 / 2 : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, mem_univ, indicator_of_mem, Pi.one_apply,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  let ε : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hint : ∀ f : Bool → ℝ, ∫ b, f b ∂μ = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false :=
    fun f ↦ by
      have hf1 : Integrable f (Measure.dirac true) := integrable_dirac (by simp)
      have hf2 : Integrable f (Measure.dirac false) := integrable_dirac (by simp)
      dsimp only [μ]
      rw [integral_add_measure (hf1.smul_measure h12) (hf2.smul_measure h12),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
        ENNReal.toReal_ofReal (by norm_num)]
      simp only [smul_eq_mul]
  have hε_int : Integrable ε μ := Integrable.of_finite
  have hpow_int : Integrable (fun b ↦ |ε b| ^ (1 + 2 : ℝ)) μ := Integrable.of_finite
  have hzero : ∫ b, ε b ∂μ = 0 := by
    rw [hint]; dsimp [ε]; norm_num
  have hmom : ∫ b, |ε b| ^ (1 + 2 : ℝ) ∂μ = 1 := by
    rw [hint]; dsimp [ε]; norm_num
  have hsq : ∫ b, (huberDeriv 4 (ε b)) ^ 2 ∂μ = 1 := by
    rw [hint]
    have ht : huberDeriv 4 (ε true) = 1 := huberDeriv_of_abs_le (by dsimp [ε]; norm_num)
    have hf : huberDeriv 4 (ε false) = -1 := huberDeriv_of_abs_le (by dsimp [ε]; norm_num)
    rw [ht, hf]; norm_num
  have hrhs : 2 * (1 : ℝ) * (4 : ℝ) ^ (1 - 2 : ℝ) = 1 / 2 := by
    rw [show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]; norm_num
  refine ⟨Bool, inferInstance, μ, hμ_prob, ε, hε_int, hpow_int, hzero, hmom, hsq, ?_⟩
  rw [hsq, hrhs]; norm_num

end MomentBounds

/-! ### 4. Penalized Huber M-estimation on real Hilbert spaces -/

section PenalizedEstimation

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Penalized empirical Huber M-estimation objective on a real inner product space $H$:
$\widehat{Q}_{n,\gamma,\lambda}(f) :=
|s|^{-1} \sum_{i \in s} \ell_\gamma(y_i - \langle X_i, f \rangle) + \lambda \|f\|^2$. -/
@[expose]
noncomputable def huberEmpiricalObjective (γ lam : ℝ) (X : ι → H) (y : ι → ℝ)
    (s : Finset ι) (f : H) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ i ∈ s, huberLoss γ (y i - ⟪X i, f⟫_ℝ) + lam * ‖f‖ ^ 2

/-- Definitional unfolding of `ProbabilityTheory.AdaptiveHuber.huberEmpiricalObjective`. -/
theorem huberEmpiricalObjective_def (γ lam : ℝ) (X : ι → H) (y : ι → ℝ) (s : Finset ι)
    (f : H) :
    huberEmpiricalObjective γ lam X y s f =
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, huberLoss γ (y i - ⟪X i, f⟫_ℝ) + lam * ‖f‖ ^ 2 := rfl

/-- Over the empty index finset, `ProbabilityTheory.AdaptiveHuber.huberEmpiricalObjective` reduces
to the
quadratic penalty $\lambda \|f\|^2$. -/
@[simp, grind =]
theorem huberEmpiricalObjective_empty (γ lam : ℝ) (X : ι → H) (y : ι → ℝ) (f : H) :
    huberEmpiricalObjective γ lam X y ∅ f = lam * ‖f‖ ^ 2 := by
  simp [huberEmpiricalObjective_def]

/-- Nonnegativity of `ProbabilityTheory.AdaptiveHuber.huberEmpiricalObjective` for $\gamma \ge 0$
and
$\lambda \ge 0$. -/
theorem huberEmpiricalObjective_nonneg {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 ≤ lam)
    (X : ι → H) (y : ι → ℝ) (s : Finset ι) (f : H) :
    0 ≤ huberEmpiricalObjective γ lam X y s f := by
  rw [huberEmpiricalObjective_def]
  refine add_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) ?_) (by positivity)
  exact Finset.sum_nonneg fun i _ ↦ huberLoss_nonneg hγ _

/-- Fréchet derivative of $f \mapsto \ell_\gamma(y_0 - \langle x_0, f \rangle)$ on a real inner
product space $H$ ($\gamma \ge 0$). -/
theorem hasFDerivAt_huberLoss_inner {γ : ℝ} (hγ : 0 ≤ γ) (x₀ : H) (y₀ : ℝ) (f : H) :
    HasFDerivAt (fun z : H ↦ huberLoss γ (y₀ - ⟪x₀, z⟫_ℝ))
      (-(huberDeriv γ (y₀ - ⟪x₀, f⟫_ℝ)) • innerSL ℝ x₀) f := by
  have hinner : HasFDerivAt (fun z : H ↦ ⟪x₀, z⟫_ℝ) (innerSL ℝ x₀) f :=
    (innerSL ℝ x₀).hasFDerivAt
  have hres : HasFDerivAt (fun z : H ↦ y₀ - ⟪x₀, z⟫_ℝ) (-innerSL ℝ x₀) f := by
    simpa using (hasFDerivAt_const y₀ f).fun_sub hinner
  have hcomp := (hasDerivAt_huberLoss hγ (y₀ - ⟪x₀, f⟫_ℝ)).comp_hasFDerivAt f hres
  simpa [Function.comp_def, smul_neg, neg_smul] using hcomp

/-- Fréchet derivative of `ProbabilityTheory.AdaptiveHuber.huberEmpiricalObjective` ($\gamma \ge
0$). -/
theorem hasFDerivAt_huberEmpiricalObjective {γ : ℝ} (hγ : 0 ≤ γ) (lam : ℝ) (X : ι → H)
    (y : ι → ℝ) (s : Finset ι) (f : H) :
    HasFDerivAt (huberEmpiricalObjective γ lam X y s)
      (innerSL ℝ ((s.card : ℝ)⁻¹ •
        ∑ i ∈ s, (-huberDeriv γ (y i - ⟪X i, f⟫_ℝ)) • X i + (2 * lam) • f)) f := by
  have hsum : HasFDerivAt (fun z : H ↦ ∑ i ∈ s, huberLoss γ (y i - ⟪X i, z⟫_ℝ))
      (∑ i ∈ s, -(huberDeriv γ (y i - ⟪X i, f⟫_ℝ)) • innerSL ℝ (X i)) f :=
    HasFDerivAt.fun_sum fun i _ ↦ hasFDerivAt_huberLoss_inner hγ (X i) (y i) f
  have havg : HasFDerivAt
      (fun z : H ↦ (s.card : ℝ)⁻¹ * ∑ i ∈ s, huberLoss γ (y i - ⟪X i, z⟫_ℝ))
      ((s.card : ℝ)⁻¹ • ∑ i ∈ s, -(huberDeriv γ (y i - ⟪X i, f⟫_ℝ)) • innerSL ℝ (X i)) f :=
    hsum.const_mul (s.card : ℝ)⁻¹
  have hpen : HasFDerivAt (fun z : H ↦ lam * ‖z‖ ^ 2) (lam • (2 • innerSL ℝ f)) f :=
    ((hasStrictFDerivAt_norm_sq f).hasFDerivAt).const_smul lam
  have htot := havg.fun_add hpen
  refine htot.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, sum_apply, innerSL_apply_apply, map_add, map_smul,
    sum_inner, real_inner_smul_left, nsmul_eq_mul, smul_eq_mul]
  ring

/-- Gradient of `ProbabilityTheory.AdaptiveHuber.huberEmpiricalObjective` on a complete real Hilbert
space
($\gamma \ge 0$). -/
theorem hasGradientAt_huberEmpiricalObjective [CompleteSpace H] {γ : ℝ} (hγ : 0 ≤ γ) (lam : ℝ)
    (X : ι → H) (y : ι → ℝ) (s : Finset ι) (f : H) :
    HasGradientAt (huberEmpiricalObjective γ lam X y s)
      ((s.card : ℝ)⁻¹ • ∑ i ∈ s, (-huberDeriv γ (y i - ⟪X i, f⟫_ℝ)) • X i + (2 * lam) • f)
      f := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual : InnerProductSpace.toDual ℝ H
      ((s.card : ℝ)⁻¹ • ∑ i ∈ s, (-huberDeriv γ (y i - ⟪X i, f⟫_ℝ)) • X i + (2 * lam) • f) =
      innerSL ℝ ((s.card : ℝ)⁻¹ •
        ∑ i ∈ s, (-huberDeriv γ (y i - ⟪X i, f⟫_ℝ)) • X i + (2 * lam) • f) := by
    ext v; simp
  rw [hdual]
  exact hasFDerivAt_huberEmpiricalObjective hγ lam X y s f

private lemma convexOn_huberLoss_inner {γ : ℝ} (hγ : 0 ≤ γ) (X : ι → H) (y : ι → ℝ)
    (s : Finset ι) :
    ConvexOn ℝ Set.univ
      (fun f : H ↦ (s.card : ℝ)⁻¹ * ∑ i ∈ s, huberLoss γ (y i - ⟪X i, f⟫_ℝ)) := by
  have hsum : ConvexOn ℝ Set.univ
      (fun f : H ↦ ∑ i ∈ s, huberLoss γ (y i - ⟪X i, f⟫_ℝ)) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hres : y i - ⟪X i, a • u + b • v⟫_ℝ =
        a * (y i - ⟪X i, u⟫_ℝ) + b * (y i - ⟪X i, v⟫_ℝ) := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      linear_combination -(y i) * hab
    rw [hres]
    simpa only [smul_eq_mul] using
      (convexOn_huberLoss hγ).2 (mem_univ (y i - ⟪X i, u⟫_ℝ))
        (mem_univ (y i - ⟪X i, v⟫_ℝ)) ha hb hab
  exact hsum.smul (inv_nonneg.2 (Nat.cast_nonneg _))

/-- $(2\lambda)$-strong convexity of `ProbabilityTheory.AdaptiveHuber.huberEmpiricalObjective` on
any real
inner product space ($\gamma \ge 0$). -/
theorem strongConvexOn_huberEmpiricalObjective {γ : ℝ} (hγ : 0 ≤ γ) (lam : ℝ) (X : ι → H)
    (y : ι → ℝ) (s : Finset ι) :
    StrongConvexOn Set.univ (2 * lam) (huberEmpiricalObjective γ lam X y s) := by
  rw [strongConvexOn_iff_convex]
  have hshift :
      (fun f : H ↦ huberEmpiricalObjective γ lam X y s f - (2 * lam) / 2 * ‖f‖ ^ 2) =
      fun f : H ↦ (s.card : ℝ)⁻¹ * ∑ i ∈ s, huberLoss γ (y i - ⟪X i, f⟫_ℝ) := by
    ext f; simp [huberEmpiricalObjective_def]
  rw [hshift]
  exact convexOn_huberLoss_inner hγ X y s

/-- Global convexity of `ProbabilityTheory.AdaptiveHuber.huberEmpiricalObjective` for $\gamma \ge 0$
and
$\lambda \ge 0$. -/
theorem huberEmpiricalObjective_convexOn {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 ≤ lam) (X : ι → H)
    (y : ι → ℝ) (s : Finset ι) :
    ConvexOn ℝ Set.univ (huberEmpiricalObjective γ lam X y s) :=
  strongConvexOn_zero.1
    ((strongConvexOn_huberEmpiricalObjective hγ lam X y s).mono (by linarith))

/-- First-order $(2\lambda)$-strong convexity tangent inequality for
`ProbabilityTheory.AdaptiveHuber.huberEmpiricalObjective` ($\gamma \ge 0$). -/
theorem huberEmpiricalObjective_strongConvex_ineq {γ : ℝ} (hγ : 0 ≤ γ) (lam : ℝ) (X : ι → H)
    (y : ι → ℝ) (s : Finset ι) (u v : H) :
    huberEmpiricalObjective γ lam X y s u +
      ⟪(s.card : ℝ)⁻¹ • ∑ i ∈ s, (-huberDeriv γ (y i - ⟪X i, u⟫_ℝ)) • X i + (2 * lam) • u,
        v - u⟫_ℝ +
      lam * ‖v - u‖ ^ 2 ≤ huberEmpiricalObjective γ lam X y s v := by
  have hsc := (strongConvexOn_huberEmpiricalObjective hγ lam X y s).add_add_le_of_hasFDerivWithinAt
    (mem_univ u) (mem_univ v) (hasFDerivAt_huberEmpiricalObjective hγ lam X y s u).hasFDerivWithinAt
  simpa only [innerSL_apply_apply, show (2 * lam) / 2 = lam by ring] using hsc

/-- **Existence and uniqueness of the penalized Huber M-estimator** on any complete real Hilbert
space $H$ ($\gamma \ge 0$, $\lambda > 0$). -/
theorem existsUnique_huberEmpiricalMinimizer [CompleteSpace H] {γ lam : ℝ} (hγ : 0 ≤ γ)
    (hlam : 0 < lam) (X : ι → H) (y : ι → ℝ) (s : Finset ι) :
    ∃! fstar : H, IsMinOn (huberEmpiricalObjective γ lam X y s) Set.univ fstar := by
  let F : H → ℝ := huberEmpiricalObjective γ lam X y s
  have hF_sc : StrongConvexOn Set.univ (2 * lam) F :=
    strongConvexOn_huberEmpiricalObjective hγ lam X y s
  have hF_cont : Continuous F :=
    continuous_iff_continuousAt.2 fun f ↦
      (hasFDerivAt_huberEmpiricalObjective hγ lam X y s f).continuousAt
  have hF_bdd : BddBelow (range F) :=
    ⟨0, by rintro _ ⟨f, rfl⟩; exact huberEmpiricalObjective_nonneg hγ hlam.le X y s f⟩
  set I : ℝ := sInf (range F)
  have hchoose : ∀ n : ℕ, ∃ f : H, F f < I + (n + 1 : ℝ)⁻¹ := fun n ↦ by
    obtain ⟨y₀, ⟨f, rfl⟩, hy₀⟩ := exists_lt_of_csInf_lt (range_nonempty F)
      (lt_add_of_pos_right I (inv_pos.2 (Nat.cast_add_one_pos n)))
    exact ⟨f, hy₀⟩
  choose seq hseq using hchoose
  have hmid : ∀ u v : H,
      (lam / 4) * ‖u - v‖ ^ 2 ≤ (F u + F v) / 2 - F ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) := by
    intro u v
    have hc := hF_sc.2 (mem_univ u) (mem_univ v)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hc
    linarith
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < lam / 4 * ε ^ 2 by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm' : (m + 1 : ℝ)⁻¹ < lam / 4 * ε ^ 2 := by
      have : (m + 1 : ℝ)⁻¹ ≤ (N + 1 : ℝ)⁻¹ :=
        inv_anti₀ (Nat.cast_add_one_pos N) (by exact_mod_cast Nat.succ_le_succ hm)
      exact this.trans_lt (by simpa [one_div] using hN)
    have hn' : (n + 1 : ℝ)⁻¹ < lam / 4 * ε ^ 2 := by
      have : (n + 1 : ℝ)⁻¹ ≤ (N + 1 : ℝ)⁻¹ :=
        inv_anti₀ (Nat.cast_add_one_pos N) (by exact_mod_cast Nat.succ_le_succ hn)
      exact this.trans_lt (by simpa [one_div] using hN)
    have hI : I ≤ F ((1 / 2 : ℝ) • seq m + (1 / 2 : ℝ) • seq n) :=
      csInf_le hF_bdd ⟨_, rfl⟩
    have hdist_sq : (lam / 4) * dist (seq m) (seq n) ^ 2 < (lam / 4) * ε ^ 2 := by
      rw [dist_eq_norm]
      have hmid' := hmid (seq m) (seq n)
      have hm_lt := hseq m
      have hn_lt := hseq n
      linarith
    have hlt_sq : dist (seq m) (seq n) ^ 2 < ε ^ 2 :=
      lt_of_mul_lt_mul_left hdist_sq (by positivity)
    nlinarith [dist_nonneg (x := seq m) (y := seq n)]
  obtain ⟨fstar, hfstar⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hF_tend : Tendsto (fun n ↦ F (seq n)) atTop (𝓝 (F fstar)) :=
    (hF_cont.tendsto fstar).comp hfstar
  have hI_tend : Tendsto (fun n : ℕ ↦ I + (n + 1 : ℝ)⁻¹) atTop (𝓝 I) := by
    simpa [one_div] using
      (tendsto_const_nhds (x := I)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hle_I : F fstar ≤ I :=
    le_of_tendsto_of_tendsto hF_tend hI_tend (Eventually.of_forall fun n ↦ (hseq n).le)
  have hmin : IsMinOn F Set.univ fstar := fun f _ ↦
    hle_I.trans (csInf_le hF_bdd ⟨f, rfl⟩)
  refine ⟨fstar, hmin, fun g hg ↦ ?_⟩
  by_contra hne
  have hnorm_pos : 0 < ‖g - fstar‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.2 hne)
  have h1 := hmid g fstar
  have hgf : F g = F fstar := le_antisymm (hg (mem_univ fstar)) (hmin (mem_univ g))
  have hmid_ge : F fstar ≤ F ((1 / 2 : ℝ) • g + (1 / 2 : ℝ) • fstar) := hmin (mem_univ _)
  nlinarith

/-- The unique minimizer of `ProbabilityTheory.AdaptiveHuber.huberEmpiricalObjective γ lam X y s` on
a
complete real Hilbert space $H$ (defaulting to $0$ when $\neg(0 \le \gamma \land 0 < \lambda)$). -/
noncomputable def huberEmpiricalMinimizer [CompleteSpace H] (γ lam : ℝ) (X : ι → H)
    (y : ι → ℝ) (s : Finset ι) : H := by
  classical
  exact if h : 0 ≤ γ ∧ 0 < lam then
    Classical.choose (existsUnique_huberEmpiricalMinimizer h.1 h.2 X y s)
  else 0

/-- Minimizing property of `ProbabilityTheory.AdaptiveHuber.huberEmpiricalMinimizer` ($\gamma \ge
0$,
$\lambda > 0$). -/
theorem huberEmpiricalMinimizer_spec [CompleteSpace H] {γ lam : ℝ} (hγ : 0 ≤ γ)
    (hlam : 0 < lam) (X : ι → H) (y : ι → ℝ) (s : Finset ι) :
    IsMinOn (huberEmpiricalObjective γ lam X y s) Set.univ
      (huberEmpiricalMinimizer γ lam X y s) := by
  classical
  have hcond : 0 ≤ γ ∧ 0 < lam := ⟨hγ, hlam⟩
  rw [huberEmpiricalMinimizer, dite_eq_left hcond]
  exact (Classical.choose_spec (existsUnique_huberEmpiricalMinimizer hγ hlam X y s)).1

/-- Uniqueness of `ProbabilityTheory.AdaptiveHuber.huberEmpiricalMinimizer` among global minimizers
($\gamma \ge 0$, $\lambda > 0$). -/
theorem huberEmpiricalMinimizer_unique [CompleteSpace H] {γ lam : ℝ} (hγ : 0 ≤ γ)
    (hlam : 0 < lam) (X : ι → H) (y : ι → ℝ) (s : Finset ι) {f : H}
    (hf : IsMinOn (huberEmpiricalObjective γ lam X y s) Set.univ f) :
    f = huberEmpiricalMinimizer γ lam X y s := by
  classical
  have hcond : 0 ≤ γ ∧ 0 < lam := ⟨hγ, hlam⟩
  rw [huberEmpiricalMinimizer, dite_eq_left hcond]
  exact (Classical.choose_spec (existsUnique_huberEmpiricalMinimizer hγ hlam X y s)).2 f hf

/-- Quadratic growth of `ProbabilityTheory.AdaptiveHuber.huberEmpiricalObjective` around
`ProbabilityTheory.AdaptiveHuber.huberEmpiricalMinimizer` ($\gamma \ge 0$, $\lambda > 0$). -/
theorem huberEmpiricalObjective_le_of_huberEmpiricalMinimizer [CompleteSpace H] {γ lam : ℝ}
    (hγ : 0 ≤ γ) (hlam : 0 < lam) (X : ι → H) (y : ι → ℝ) (s : Finset ι) (f : H) :
    huberEmpiricalObjective γ lam X y s (huberEmpiricalMinimizer γ lam X y s) +
      lam * ‖f - huberEmpiricalMinimizer γ lam X y s‖ ^ 2 ≤
      huberEmpiricalObjective γ lam X y s f := by
  set fhat := huberEmpiricalMinimizer γ lam X y s
  have hmin := huberEmpiricalMinimizer_spec hγ hlam X y s
  have hloc : IsLocalMin (huberEmpiricalObjective γ lam X y s) fhat :=
    Eventually.of_forall fun z ↦ hmin (mem_univ z)
  have hf0 := hloc.hasFDerivAt_eq_zero (hasFDerivAt_huberEmpiricalObjective hγ lam X y s fhat)
  have hgrad0 : (s.card : ℝ)⁻¹ • ∑ i ∈ s, (-huberDeriv γ (y i - ⟪X i, fhat⟫_ℝ)) • X i +
      (2 * lam) • fhat = 0 :=
    innerSL_inj.1 (hf0.trans (map_zero (innerSL ℝ)).symm)
  have hineq := huberEmpiricalObjective_strongConvex_ineq hγ lam X y s fhat f
  rw [hgrad0, inner_zero_left, add_zero] at hineq
  exact hineq

/-- **Normal equation for `ProbabilityTheory.AdaptiveHuber.huberEmpiricalMinimizer`** ($\gamma \ge
0$,
$\lambda > 0$):
$|s|^{-1} \sum_{i \in s} (-\psi_\gamma(y_i - \langle X_i, \hat{f} \rangle)) X_i
+ 2\lambda \hat{f} = 0$. -/
theorem huberEmpiricalMinimizer_normal_eq [CompleteSpace H] {γ lam : ℝ} (hγ : 0 ≤ γ)
    (hlam : 0 < lam) (X : ι → H) (y : ι → ℝ) (s : Finset ι) :
    (s.card : ℝ)⁻¹ •
      ∑ i ∈ s, (-huberDeriv γ (y i - ⟪X i, huberEmpiricalMinimizer γ lam X y s⟫_ℝ)) • X i +
      (2 * lam) • huberEmpiricalMinimizer γ lam X y s = 0 := by
  set fhat := huberEmpiricalMinimizer γ lam X y s
  have hloc : IsLocalMin (huberEmpiricalObjective γ lam X y s) fhat :=
    Eventually.of_forall fun z ↦ huberEmpiricalMinimizer_spec hγ hlam X y s (mem_univ z)
  have hf0 := hloc.hasFDerivAt_eq_zero (hasFDerivAt_huberEmpiricalObjective hγ lam X y s fhat)
  exact innerSL_inj.1 (hf0.trans (map_zero (innerSL ℝ)).symm)

/-- **Variational first-order optimality characterization** of
`ProbabilityTheory.AdaptiveHuber.huberEmpiricalMinimizer` ($\gamma \ge 0$, $\lambda > 0$):
$f$ minimizes `huberEmpiricalObjective γ lam X y s` on `Set.univ` if and only if the first-order
normal equation vanishes at $f$, and in particular the variational inner product with $v - \hat{f}$
is nonnegative for all $v \in H$. -/
theorem huberEmpiricalMinimizer_variational [CompleteSpace H] {γ lam : ℝ} (hγ : 0 ≤ γ)
    (hlam : 0 < lam) (X : ι → H) (y : ι → ℝ) (s : Finset ι) (f : H) :
    (IsMinOn (huberEmpiricalObjective γ lam X y s) Set.univ f ↔
      (s.card : ℝ)⁻¹ • ∑ i ∈ s, (-huberDeriv γ (y i - ⟪X i, f⟫_ℝ)) • X i +
        (2 * lam) • f = 0) ∧
      0 ≤ ⟪(s.card : ℝ)⁻¹ •
          ∑ i ∈ s, (-huberDeriv γ (y i - ⟪X i, huberEmpiricalMinimizer γ lam X y s⟫_ℝ)) • X i +
          (2 * lam) • huberEmpiricalMinimizer γ lam X y s,
        f - huberEmpiricalMinimizer γ lam X y s⟫_ℝ := by
  refine ⟨⟨fun hmin ↦ ?_, fun hgrad v _ ↦ ?_⟩, ?_⟩
  · have hloc : IsLocalMin (huberEmpiricalObjective γ lam X y s) f :=
      Eventually.of_forall fun z ↦ hmin (mem_univ z)
    have hf0 := hloc.hasFDerivAt_eq_zero (hasFDerivAt_huberEmpiricalObjective hγ lam X y s f)
    exact innerSL_inj.1 (hf0.trans (map_zero (innerSL ℝ)).symm)
  · have hineq := huberEmpiricalObjective_strongConvex_ineq hγ lam X y s f v
    rw [hgrad, inner_zero_left, add_zero] at hineq
    have hnn : 0 ≤ lam * ‖v - f‖ ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
    exact (le_add_of_nonneg_right hnn).trans hineq
  · rw [huberEmpiricalMinimizer_normal_eq hγ hlam X y s, inner_zero_left]

/-- **Finite-sample energy bound** for `ProbabilityTheory.AdaptiveHuber.huberEmpiricalMinimizer`
($\gamma \ge 0$,
$\lambda > 0$):
$\lambda \|\hat{f}\|^2 \le |s|^{-1} \sum_{i \in s} \gamma |y_i|$. -/
theorem norm_sq_huberEmpiricalMinimizer_le [CompleteSpace H] {γ lam : ℝ} (hγ : 0 ≤ γ)
    (hlam : 0 < lam) (X : ι → H) (y : ι → ℝ) (s : Finset ι) :
    lam * ‖huberEmpiricalMinimizer γ lam X y s‖ ^ 2 ≤
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, γ * |y i| := by
  set fhat := huberEmpiricalMinimizer γ lam X y s
  have hmin := huberEmpiricalMinimizer_spec hγ hlam X y s (mem_univ (0 : H))
  have hloss_nn : 0 ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, huberLoss γ (y i - ⟪X i, fhat⟫_ℝ) :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ huberLoss_nonneg hγ _)
  have hobj_0 : huberEmpiricalObjective γ lam X y s 0 =
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, huberLoss γ (y i) := by
    simp [huberEmpiricalObjective_def]
  have hsum_le : ∑ i ∈ s, huberLoss γ (y i) ≤ ∑ i ∈ s, γ * |y i| :=
    Finset.sum_le_sum fun i _ ↦ huberLoss_le_mul_abs hγ (y i)
  have hmul : (s.card : ℝ)⁻¹ * ∑ i ∈ s, huberLoss γ (y i) ≤
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, γ * |y i| :=
    mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 (Nat.cast_nonneg _))
  calc lam * ‖fhat‖ ^ 2
      ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, huberLoss γ (y i - ⟪X i, fhat⟫_ℝ) + lam * ‖fhat‖ ^ 2 :=
        le_add_of_nonneg_left hloss_nn
    _ = huberEmpiricalObjective γ lam X y s fhat := (huberEmpiricalObjective_def ..).symm
    _ ≤ huberEmpiricalObjective γ lam X y s 0 := hmin
    _ = (s.card : ℝ)⁻¹ * ∑ i ∈ s, huberLoss γ (y i) := hobj_0
    _ ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, γ * |y i| := hmul

/-- **Continuous dependence** of `ProbabilityTheory.AdaptiveHuber.huberEmpiricalMinimizer` on the
data pair
$(X, y) \in (\iota \to H) \times (\iota \to \mathbb{R})$ ($\gamma \ge 0$, $\lambda > 0$). -/
theorem continuous_huberEmpiricalMinimizer [CompleteSpace H] {γ lam : ℝ} (hγ : 0 ≤ γ)
    (hlam : 0 < lam) (s : Finset ι) :
    Continuous (fun p : (ι → H) × (ι → ℝ) ↦ huberEmpiricalMinimizer γ lam p.1 p.2 s) := by
  rw [continuous_iff_continuousAt]
  intro ⟨X₀, y₀⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  set f₀ : H := huberEmpiricalMinimizer γ lam X₀ y₀ s
  set R : ℝ := Real.sqrt (((s.card : ℝ)⁻¹ * ∑ i ∈ s, γ * (|y₀ i| + 1)) / lam)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hbound : ∀ p : (ι → H) × (ι → ℝ), (∀ i ∈ s, |p.2 i - y₀ i| ≤ 1) →
      2 * lam * ‖huberEmpiricalMinimizer γ lam p.1 p.2 s - f₀‖ ^ 2 ≤
        2 * (s.card : ℝ)⁻¹ * ∑ i ∈ s, γ * (|p.2 i - y₀ i| + R * ‖p.1 i - X₀ i‖) := by
    rintro ⟨X, y⟩ hy_close
    set f : H := huberEmpiricalMinimizer γ lam X y s
    have hnorm_y : ∀ i ∈ s, |y i| ≤ |y₀ i| + 1 := fun i hi ↦ by
      have := abs_sub_abs_le_abs_sub (y i) (y₀ i)
      linarith [hy_close i hi]
    have hf_R : ‖f‖ ≤ R := by
      have hen := norm_sq_huberEmpiricalMinimizer_le hγ hlam X y s
      have hsum : ∑ i ∈ s, γ * |y i| ≤ ∑ i ∈ s, γ * (|y₀ i| + 1) :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hnorm_y i hi) hγ
      have hdiv : ‖f‖ ^ 2 ≤ ((s.card : ℝ)⁻¹ * ∑ i ∈ s, γ * (|y₀ i| + 1)) / lam := by
        rw [le_div_iff₀ hlam, mul_comm]
        exact hen.trans (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (Nat.cast_nonneg _)))
      exact (Real.sqrt_sq (norm_nonneg f)).symm.trans_le (Real.sqrt_le_sqrt hdiv)
    have hf0_R : ‖f₀‖ ≤ R := by
      have hen := norm_sq_huberEmpiricalMinimizer_le hγ hlam X₀ y₀ s
      have hsum : ∑ i ∈ s, γ * |y₀ i| ≤ ∑ i ∈ s, γ * (|y₀ i| + 1) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (by linarith) hγ
      have hdiv : ‖f₀‖ ^ 2 ≤ ((s.card : ℝ)⁻¹ * ∑ i ∈ s, γ * (|y₀ i| + 1)) / lam := by
        rw [le_div_iff₀ hlam, mul_comm]
        exact hen.trans (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (Nat.cast_nonneg _)))
      exact (Real.sqrt_sq (norm_nonneg f₀)).symm.trans_le (Real.sqrt_le_sqrt hdiv)
    have hdiff_obj : ∀ (g : H), ‖g‖ ≤ R →
        |huberEmpiricalObjective γ lam X y s g - huberEmpiricalObjective γ lam X₀ y₀ s g| ≤
          (s.card : ℝ)⁻¹ * ∑ i ∈ s, γ * (|y i - y₀ i| + R * ‖X i - X₀ i‖) := by
      intro g hg
      have hsub : huberEmpiricalObjective γ lam X y s g -
          huberEmpiricalObjective γ lam X₀ y₀ s g =
          (s.card : ℝ)⁻¹ * ∑ i ∈ s,
            (huberLoss γ (y i - ⟪X i, g⟫_ℝ) - huberLoss γ (y₀ i - ⟪X₀ i, g⟫_ℝ)) := by
        rw [huberEmpiricalObjective_def, huberEmpiricalObjective_def,
          add_sub_add_right_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
      rw [hsub, abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      refine (abs_huberLoss_sub_le hγ _ _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hγ
      have hsplit : (y i - ⟪X i, g⟫_ℝ) - (y₀ i - ⟪X₀ i, g⟫_ℝ) =
          (y i - y₀ i) - ⟪X i - X₀ i, g⟫_ℝ := by
        rw [inner_sub_left]; ring
      rw [hsplit]
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      exact (abs_real_inner_le_norm (X i - X₀ i) g).trans
        (by rw [mul_comm R]; exact mul_le_mul_of_nonneg_left hg (norm_nonneg _))
    have hq1 := huberEmpiricalObjective_le_of_huberEmpiricalMinimizer hγ hlam X y s f₀
    have hq2 := huberEmpiricalObjective_le_of_huberEmpiricalMinimizer hγ hlam X₀ y₀ s f
    rw [norm_sub_rev f₀ f] at hq1
    have hd1 := (abs_le.1 (hdiff_obj f hf_R)).1
    have hd2 := (abs_le.1 (hdiff_obj f₀ hf0_R)).2
    dsimp only [f, f₀] at hd1 hd2
    change 2 * lam * ‖f - f₀‖ ^ 2 ≤
      2 * (s.card : ℝ)⁻¹ * ∑ i ∈ s, γ * (|y i - y₀ i| + R * ‖X i - X₀ i‖)
    dsimp only [f, f₀] at *
    linarith
  have hev_close : ∀ᶠ p : (ι → H) × (ι → ℝ) in 𝓝 (X₀, y₀), ∀ i ∈ s, |p.2 i - y₀ i| ≤ 1 := by
    rw [Finset.eventually_all]
    intro i _
    have htend : Tendsto (fun p : (ι → H) × (ι → ℝ) ↦ |p.2 i - y₀ i|) (𝓝 (X₀, y₀)) (𝓝 0) := by
      have hcont : Continuous (fun p : (ι → H) × (ι → ℝ) ↦ |p.2 i - y₀ i|) := by fun_prop
      simpa using hcont.tendsto (X₀, y₀)
    exact htend.eventually (Iic_mem_nhds zero_lt_one)
  have hG_tend : Tendsto
      (fun p : (ι → H) × (ι → ℝ) ↦
        (2 * (s.card : ℝ)⁻¹ * ∑ i ∈ s, γ * (|p.2 i - y₀ i| + R * ‖p.1 i - X₀ i‖)) / (2 * lam))
      (𝓝 (X₀, y₀)) (𝓝 0) := by
    have hcont : Continuous (fun p : (ι → H) × (ι → ℝ) ↦
        (2 * (s.card : ℝ)⁻¹ * ∑ i ∈ s, γ * (|p.2 i - y₀ i| + R * ‖p.1 i - X₀ i‖)) /
          (2 * lam)) := by fun_prop
    simpa using hcont.tendsto (X₀, y₀)
  have hsq_tend : Tendsto
      (fun p : (ι → H) × (ι → ℝ) ↦ ‖huberEmpiricalMinimizer γ lam p.1 p.2 s - f₀‖ ^ 2)
      (𝓝 (X₀, y₀)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG_tend
      (Eventually.of_forall fun p ↦ sq_nonneg _) ?_
    filter_upwards [hev_close] with p hp
    exact (le_div_iff₀ (by positivity)).2 (by rw [mul_comm]; exact hbound p hp)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- **Borel measurability** of `ProbabilityTheory.AdaptiveHuber.huberEmpiricalMinimizer` in the
sample pair
$(X, y) \in (\iota \to H) \times (\iota \to \mathbb{R})$ when $\iota$ is countable (in
particular $\iota = \mathrm{Fin}\,n$) and $H$ is a separable complete real Hilbert space
($\gamma \ge 0$, $\lambda > 0$). -/
theorem measurable_huberEmpiricalMinimizer [CompleteSpace H] [Countable ι]
    [MeasurableSpace H] [SecondCountableTopology H] [BorelSpace H]
    {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) (s : Finset ι) :
    Measurable (fun p : (ι → H) × (ι → ℝ) ↦ huberEmpiricalMinimizer γ lam p.1 p.2 s) :=
  (continuous_huberEmpiricalMinimizer hγ hlam s).measurable

-- Concrete non-vacuity witness on `ℝ` with one sample `(X_0, y_0) = (1, 1)`, `γ = 2`,
-- `λ = 1 / 2`: the unique minimizer is `f̂ = 1 / 2 ≠ 0`.
example :
    huberEmpiricalMinimizer (2 : ℝ) (1 / 2 : ℝ) (fun _ : Fin 1 ↦ (1 : ℝ))
      (fun _ : Fin 1 ↦ (1 : ℝ)) Finset.univ = (1 / 2 : ℝ) := by
  symm
  refine huberEmpiricalMinimizer_unique (by norm_num) (by norm_num) _ _ Finset.univ ?_
  rw [(huberEmpiricalMinimizer_variational (by norm_num) (by norm_num) _ _ Finset.univ
    (1 / 2 : ℝ)).1]
  have hinner : ⟪(1 : ℝ), (1 / 2 : ℝ)⟫_ℝ = 1 / 2 := by
    rw [Real.inner_apply]; norm_num
  rw [Fin.sum_univ_one]
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_one, inv_one, one_smul, hinner]
  rw [huberDeriv_of_abs_le (by norm_num)]
  norm_num

end PenalizedEstimation

end ProbabilityTheory.AdaptiveHuber
