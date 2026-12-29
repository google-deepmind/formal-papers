/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Quantitative Contraction Root Theorems on Banach Spaces

This module develops quantitative closed-ball root existence, uniqueness, and a priori error
estimates on Banach spaces via linear approximation and Banach's contraction principle.

Given a map $g : E_1 \to E_2$ between normed spaces over $\mathbb{K}$ (with $E_1$ complete), an
invertible continuous linear reference operator $L : E_1 \simeq_L E_2$ with inverse norm
$\gamma = \|L^{-1}\|$, a closed ball $\overline{B}(x_0, r)$ on which $g$ approximates $L$ with
Lipschitz error constant $\varepsilon \ge 0$ satisfying the contraction condition
$\varepsilon \gamma < 1$, and a target $y \in E_2$ satisfying the quantitative residual threshold
$\gamma \|g(x_0) - y\| \le r(1 - \varepsilon \gamma)$, there exists a unique root
$\theta \in \overline{B}(x_0, r)$ of $g(\theta) = y$, and it satisfies the sharp a priori bound
$\|\theta - x_0\| \le \|g(x_0) - y\| \gamma / (1 - \varepsilon \gamma)$.

From this core contraction principle we derive closed-ball specializations for functions that are
Fr\'echet differentiable within $\overline{B}(0, r)$, globally Fr\'echet differentiable on
$\overline{B}(0, r)$, of class $C^1$ on $\overline{B}(0, r)$, approximated by an invertible
continuous linear map $L : E_1 \to_L E_2$ (`L.IsInvertible`), or approximated on an arbitrary
finite-dimensional real normed space $(V, \|\cdot\|)$ by the linear operator of a unit matrix
$A \in \mathrm{GL}_n(\mathbb{R})$. Active quadratic localization and boundary-sharpness
counterexamples demonstrate that both $\varepsilon \gamma < 1$ and the residual threshold are sharp.

## Main declarations

* `ContractionRoot.approximatesLinearOn_of_hasFDerivWithinAt_closedBall`: convex mean-value
  reduction from $\|Dg(\theta) - L\| \le \varepsilon$ on $\overline{B}(x_0, r)$ to
  `ApproximatesLinearOn`.
* `ContractionRoot.norm_sub_le_of_approximatesLinearOn_eq`: a priori displacement estimate
  $\|\theta - x_0\| \le \|g(x_0) - y\| \|L^{-1}\| / (1 - \varepsilon \|L^{-1}\|)$.
* `ContractionRoot.exists_unique_eq_of_approximatesLinearOn_closedBall`,
  `ContractionRoot.existsUnique_eq_of_approximatesLinearOn_closedBall`,
  `ContractionRoot.existsUnique_eq_zero_of_approximatesLinearOn_closedBall`: quantitative
  closed-ball existence, uniqueness, and zero-target specialization for `ApproximatesLinearOn`
  maps on Banach spaces.
* `ContractionRoot.existsUnique_eq_of_hasFDerivWithinAt_closedBall`,
  `ContractionRoot.existsUnique_eq_zero_of_hasFDerivWithinAt_closedBall`,
  `ContractionRoot.existsUnique_eq_zero_of_hasFDerivAt_closedBall`,
  `ContractionRoot.existsUnique_eq_zero_of_contDiffOn_closedBall`,
  `ContractionRoot.existsUnique_eq_zero_of_isInvertible_clm_closedBall`,
  `ContractionRoot.existsUnique_eq_zero_of_matrix_isUnit_closedBall`: differentiable, $C^1$,
  invertible continuous linear operator, and finite-dimensional unit-matrix closed-ball
  specializations.
* `ContractionRoot.existsUnique_quadratic_contractionRoot_witness`: active localization witness for
  $g(x) = x^2 - 4x + 1$ on $\overline{B}(0, 1/2)$ with bound $|x| \le 1/3$ separating $2 - \sqrt{3}$
  from the outer root $2 + \sqrt{3}$.
* `ContractionRoot.not_exists_contractionRoot_of_eps_mul_gamma_eq_one`,
  `ContractionRoot.not_exists_contractionRoot_of_delta_gt_threshold`: sharpness counterexamples
  showing that neither $\varepsilon \gamma < 1$ nor the residual threshold can be relaxed to
  equality or exceeded.

## References

* William W. Hager, *Extension of Switch Point Algorithm to Boundary-Value Problems*,
  arXiv:2307.09722 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace ContractionRoot

noncomputable section

open Filter Metric Set Topology
open scoped NNReal

/-! ### 1. Closed-Ball Linear Approximation and A Priori Root Bounds -/

section LinearApproxAndAPriori

/-- A map $g : E_1 \to E_2$ Fr\'echet differentiable within $\overline{B}(x_0, r)$ whose
derivative stays within $\varepsilon \ge 0$ of $L : E_1 \to_L E_2$ on $\overline{B}(x_0, r)$
approximates $L$ linearly on $\overline{B}(x_0, r)$ with constant $\varepsilon$. -/
theorem approximatesLinearOn_of_hasFDerivWithinAt_closedBall
    {𝕜 : Type*} [RCLike 𝕜]
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    {g : E₁ → E₂} {Dg : E₁ → E₁ →L[𝕜] E₂} {L : E₁ →L[𝕜] E₂} {x₀ : E₁} {r ε : ℝ}
    (hε : 0 ≤ ε)
    (hderiv : ∀ θ ∈ closedBall x₀ r, HasFDerivWithinAt g (Dg θ) (closedBall x₀ r) θ)
    (hbound : ∀ θ ∈ closedBall x₀ r, ‖Dg θ - L‖ ≤ ε) :
    ApproximatesLinearOn g L (closedBall x₀ r) ε.toNNReal := by
  let _ : NormedSpace ℝ E₁ := NormedSpace.restrictScalars ℝ 𝕜 E₁
  intro x hx y hy
  have hsub : ∀ θ ∈ closedBall x₀ r,
      HasFDerivWithinAt (fun z ↦ g z - L z) (Dg θ - L) (closedBall x₀ r) θ :=
    fun θ hθ ↦ (hderiv θ hθ).sub L.hasFDerivWithinAt
  have hnorm : ∀ θ ∈ closedBall x₀ r, ‖Dg θ - L‖ ≤ (ε.toNNReal : ℝ) := fun θ hθ ↦ by
    rw [Real.coe_toNNReal ε hε]
    exact hbound θ hθ
  have hmv := (convex_closedBall x₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hsub hnorm hy hx
  have heq : g x - g y - L (x - y) = (g x - L x) - (g y - L y) := by
    rw [map_sub]
    abel
  rw [heq]
  exact hmv

/-- A priori displacement bound for any root $\theta \in \overline{B}(x_0, r)$ of $g(\theta) = y$
when $g$ linearly approximates $L : E_1 \simeq_L E_2$ with constant $\varepsilon \ge 0$ satisfying
$\varepsilon \|L^{-1}\| < 1$:
$\|\theta - x_0\| \le \|g(x_0) - y\| \|L^{-1}\| / (1 - \varepsilon \|L^{-1}\|)$. -/
theorem norm_sub_le_of_approximatesLinearOn_eq
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    {g : E₁ → E₂} {L : E₁ ≃L[𝕜] E₂} {x₀ θ : E₁} {y : E₂} {r ε : ℝ}
    (hε : 0 ≤ ε)
    (hg : ApproximatesLinearOn g (L : E₁ →L[𝕜] E₂) (closedBall x₀ r) ε.toNNReal)
    (hcontr : ε * ‖(L.symm : E₂ →L[𝕜] E₁)‖ < 1)
    (hθ : θ ∈ closedBall x₀ r) (hgθ : g θ = y) :
    ‖θ - x₀‖ ≤ ‖g x₀ - y‖ * ‖(L.symm : E₂ →L[𝕜] E₁)‖ /
      (1 - ε * ‖(L.symm : E₂ →L[𝕜] E₁)‖) := by
  have hr : 0 ≤ r := dist_nonneg.trans (mem_closedBall.1 hθ)
  have hx₀ : x₀ ∈ closedBall x₀ r := mem_closedBall_self hr
  rcases L.subsingleton_or_nnNorm_symm_pos with hE₁ | hγ_nn_pos
  · have hE₂ : Subsingleton E₂ := L.toEquiv.symm.subsingleton
    simp [Subsingleton.elim θ x₀, Subsingleton.elim (g x₀) y]
  · have hγ_pos : 0 < ‖(L.symm : E₂ →L[𝕜] E₁)‖ := NNReal.coe_pos.2 hγ_nn_pos
    have hε_lt : ε.toNNReal < ‖(L.symm : E₂ →L[𝕜] E₁)‖₊⁻¹ := by
      rw [NNReal.lt_inv_iff_mul_lt hγ_nn_pos.ne', ← NNReal.coe_lt_coe]
      simpa [Real.coe_toNNReal ε hε] using hcontr
    -- The canonical inverse Lipschitz bound already controls every pair in the ball.
    have hbound := (hg.antilipschitzWith (Or.inr hε_lt)).le_mul_dist ⟨θ, hθ⟩ ⟨x₀, hx₀⟩
    change dist θ x₀ ≤
      (((‖(L.symm : E₂ →L[𝕜] E₁)‖₊⁻¹ - ε.toNNReal)⁻¹ : ℝ≥0) : ℝ) *
        dist (g θ) (g x₀) at hbound
    rw [NNReal.coe_inv, NNReal.coe_sub hε_lt.le, NNReal.coe_inv, coe_nnNorm,
      Real.coe_toNNReal ε hε] at hbound
    have hc : ‖(L.symm : E₂ →L[𝕜] E₁)‖⁻¹ - ε =
        (1 - ε * ‖(L.symm : E₂ →L[𝕜] E₁)‖) / ‖(L.symm : E₂ →L[𝕜] E₁)‖ := by
      rw [sub_div, one_div, mul_div_cancel_right₀ _ hγ_pos.ne']
    rw [hc, inv_div] at hbound
    simpa only [dist_eq_norm, hgθ, norm_sub_rev y (g x₀), div_mul_eq_mul_div,
      mul_comm ‖(L.symm : E₂ →L[𝕜] E₁)‖ ‖g x₀ - y‖] using hbound

end LinearApproxAndAPriori

/-! ### 2. Quantitative Contraction Root Theorems on Banach Spaces -/

section BanachContractionRoot

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [CompleteSpace E₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]

/-- Quantitative contraction root theorem on a Banach space (existential-conjunction form):
if $g : E_1 \to E_2$ approximates $L : E_1 \simeq_L E_2$ on $\overline{B}(x_0, r)$ with
constant $\varepsilon \ge 0$ satisfying $\varepsilon \|L^{-1}\| < 1$ and
$\|L^{-1}\| \|g(x_0) - y\| \le r (1 - \varepsilon \|L^{-1}\|)$, then there exists
$\theta \in \overline{B}(x_0, r)$ satisfying $g(\theta) = y$, the quantitative displacement bound
$\|\theta - x_0\| \le \|g(x_0) - y\| \|L^{-1}\| / (1 - \varepsilon \|L^{-1}\|)$, and uniqueness on
$\overline{B}(x_0, r)$. -/
theorem exists_unique_eq_of_approximatesLinearOn_closedBall
    {g : E₁ → E₂} {L : E₁ ≃L[𝕜] E₂} {x₀ : E₁} {y : E₂} {r ε : ℝ}
    (hr : 0 ≤ r) (hε : 0 ≤ ε)
    (hg : ApproximatesLinearOn g (L : E₁ →L[𝕜] E₂) (closedBall x₀ r) ε.toNNReal)
    (hcontr : ε * ‖(L.symm : E₂ →L[𝕜] E₁)‖ < 1)
    (hres : ‖(L.symm : E₂ →L[𝕜] E₁)‖ * ‖g x₀ - y‖ ≤
      r * (1 - ε * ‖(L.symm : E₂ →L[𝕜] E₁)‖)) :
    ∃ θ ∈ closedBall x₀ r,
      g θ = y ∧
      ‖θ - x₀‖ ≤ ‖g x₀ - y‖ * ‖(L.symm : E₂ →L[𝕜] E₁)‖ /
        (1 - ε * ‖(L.symm : E₂ →L[𝕜] E₁)‖) ∧
      ∀ θ' ∈ closedBall x₀ r, g θ' = y → θ' = θ := by
  rcases L.subsingleton_or_nnNorm_symm_pos with hE₁ | hγ_nn_pos
  · have hE₂ : Subsingleton E₂ := L.toEquiv.symm.subsingleton
    refine ⟨x₀, mem_closedBall_self hr, Subsingleton.elim _ _, ?_, fun θ' _ _ ↦
      Subsingleton.elim _ _⟩
    simp [Subsingleton.elim (g x₀) y]
  · have hγ_pos : 0 < ‖(L.symm : E₂ →L[𝕜] E₁)‖ := NNReal.coe_pos.2 hγ_nn_pos
    have hε_lt : ε.toNNReal < ‖(L.symm : E₂ →L[𝕜] E₁)‖₊⁻¹ := by
      rw [NNReal.lt_inv_iff_mul_lt hγ_nn_pos.ne', ← NNReal.coe_lt_coe]
      simpa [Real.coe_toNNReal ε hε] using hcontr
    have hy_mem : y ∈ closedBall (g x₀)
        (((L.toNonlinearRightInverse.nnNorm : ℝ)⁻¹ - (ε.toNNReal : ℝ)) * r) := by
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
      change ‖g x₀ - y‖ ≤ (‖(L.symm : E₂ →L[𝕜] E₁)‖⁻¹ - (ε.toNNReal : ℝ)) * r
      rw [Real.coe_toNNReal ε hε]
      have heq : (‖(L.symm : E₂ →L[𝕜] E₁)‖⁻¹ - ε) * r =
          r * (1 - ε * ‖(L.symm : E₂ →L[𝕜] E₁)‖) / ‖(L.symm : E₂ →L[𝕜] E₁)‖ := by
        field_simp [hγ_pos.ne']
      rw [heq, le_div_iff₀' hγ_pos]
      exact hres
    obtain ⟨θ, hθ_mem, hθ_eq⟩ :=
      hg.surjOn_closedBall_of_nonlinearRightInverse L.toNonlinearRightInverse hr Subset.rfl hy_mem
    have hθ_bound := norm_sub_le_of_approximatesLinearOn_eq hε hg hcontr hθ_mem hθ_eq
    have hinj : InjOn g (closedBall x₀ r) := hg.injOn (Or.inr hε_lt)
    refine ⟨θ, hθ_mem, hθ_eq, hθ_bound, fun θ' hθ'_mem hθ'_eq ↦ ?_⟩
    exact hinj hθ'_mem hθ_mem (hθ'_eq.trans hθ_eq.symm)

/-- Quantitative contraction root theorem on a Banach space (`∃!` form): under the hypotheses of
`exists_unique_eq_of_approximatesLinearOn_closedBall`, there exists a unique
$\theta \in \overline{B}(x_0, r)$ solving $g(\theta) = y$. -/
theorem existsUnique_eq_of_approximatesLinearOn_closedBall
    {g : E₁ → E₂} {L : E₁ ≃L[𝕜] E₂} {x₀ : E₁} {y : E₂} {r ε : ℝ}
    (hr : 0 ≤ r) (hε : 0 ≤ ε)
    (hg : ApproximatesLinearOn g (L : E₁ →L[𝕜] E₂) (closedBall x₀ r) ε.toNNReal)
    (hcontr : ε * ‖(L.symm : E₂ →L[𝕜] E₁)‖ < 1)
    (hres : ‖(L.symm : E₂ →L[𝕜] E₁)‖ * ‖g x₀ - y‖ ≤
      r * (1 - ε * ‖(L.symm : E₂ →L[𝕜] E₁)‖)) :
    ∃! θ, θ ∈ closedBall x₀ r ∧ g θ = y := by
  obtain ⟨θ, hθ_mem, hθ_eq, -, huniq⟩ :=
    exists_unique_eq_of_approximatesLinearOn_closedBall hr hε hg hcontr hres
  exact ⟨θ, ⟨hθ_mem, hθ_eq⟩, fun θ' ⟨hθ'_mem, hθ'_eq⟩ ↦ huniq θ' hθ'_mem hθ'_eq⟩

/-- Zero-target specialization of `existsUnique_eq_of_approximatesLinearOn_closedBall` at $x_0 = 0$,
$y = 0$, $r > 0$ using the divided residual threshold
$\|g(0)\| \le r (1 - \|L^{-1}\| \varepsilon) / \|L^{-1}\|$. Handles `Subsingleton E₁` cleanly via
$\|L^{-1}\| = 0$ and $g(0) = 0$. -/
theorem existsUnique_eq_zero_of_approximatesLinearOn_closedBall
    {g : E₁ → E₂} {L : E₁ ≃L[𝕜] E₂} {r ε : ℝ}
    (hr : 0 < r) (hε : 0 ≤ ε)
    (hg : ApproximatesLinearOn g (L : E₁ →L[𝕜] E₂) (closedBall (0 : E₁) r) ε.toNNReal)
    (hcontr : ε * ‖(L.symm : E₂ →L[𝕜] E₁)‖ < 1)
    (hres : ‖g 0‖ ≤ r * (1 - ‖(L.symm : E₂ →L[𝕜] E₁)‖ * ε) / ‖(L.symm : E₂ →L[𝕜] E₁)‖) :
    ∃! θ, θ ∈ closedBall (0 : E₁) r ∧ g θ = 0 := by
  have hres' : ‖(L.symm : E₂ →L[𝕜] E₁)‖ * ‖g 0 - 0‖ ≤
      r * (1 - ε * ‖(L.symm : E₂ →L[𝕜] E₁)‖) := by
    rw [sub_zero, mul_comm ε ‖(L.symm : E₂ →L[𝕜] E₁)‖]
    rcases L.subsingleton_or_nnNorm_symm_pos with hE₁ | hγ_pos
    · have h0 : (L.symm : E₂ →L[𝕜] E₁) = 0 :=
        ContinuousLinearMap.ext fun y ↦ Subsingleton.elim _ 0
      rw [h0, norm_zero, zero_mul, zero_mul, sub_zero, mul_one]
      exact hr.le
    · exact (le_div_iff₀' (NNReal.coe_pos.2 hγ_pos)).1 hres
  exact existsUnique_eq_of_approximatesLinearOn_closedBall hr.le hε hg hcontr hres'

end BanachContractionRoot

/-! ### 3. Differentiable, $C^1$, Invertible Operator, and Matrix Specializations -/

section DifferentiableSpecializations

variable {𝕜 : Type*} [RCLike 𝕜]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [CompleteSpace E₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]

/-- Differentiable closed-ball contraction root theorem (`HasFDerivWithinAt` on
$\overline{B}(x_0, r)$ with arbitrary target $y \in E_2$). -/
theorem existsUnique_eq_of_hasFDerivWithinAt_closedBall
    {g : E₁ → E₂} {Dg : E₁ → E₁ →L[𝕜] E₂} {L : E₁ ≃L[𝕜] E₂} {x₀ : E₁} {y : E₂} {r ε : ℝ}
    (hr : 0 ≤ r) (hε : 0 ≤ ε)
    (hderiv : ∀ θ ∈ closedBall x₀ r, HasFDerivWithinAt g (Dg θ) (closedBall x₀ r) θ)
    (hbound : ∀ θ ∈ closedBall x₀ r, ‖Dg θ - (L : E₁ →L[𝕜] E₂)‖ ≤ ε)
    (hcontr : ε * ‖(L.symm : E₂ →L[𝕜] E₁)‖ < 1)
    (hres : ‖(L.symm : E₂ →L[𝕜] E₁)‖ * ‖g x₀ - y‖ ≤
      r * (1 - ε * ‖(L.symm : E₂ →L[𝕜] E₁)‖)) :
    ∃! θ, θ ∈ closedBall x₀ r ∧ g θ = y :=
  existsUnique_eq_of_approximatesLinearOn_closedBall hr hε
    (approximatesLinearOn_of_hasFDerivWithinAt_closedBall hε hderiv hbound) hcontr hres

/-- Zero-target specialization of `existsUnique_eq_of_hasFDerivWithinAt_closedBall` on
$\overline{B}(0, r)$ ($r > 0$) with divided residual threshold. -/
theorem existsUnique_eq_zero_of_hasFDerivWithinAt_closedBall
    {g : E₁ → E₂} {Dg : E₁ → E₁ →L[𝕜] E₂} {L : E₁ ≃L[𝕜] E₂} {r ε : ℝ}
    (hr : 0 < r) (hε : 0 ≤ ε)
    (hderiv : ∀ θ ∈ closedBall (0 : E₁) r, HasFDerivWithinAt g (Dg θ) (closedBall (0 : E₁) r) θ)
    (hbound : ∀ θ ∈ closedBall (0 : E₁) r, ‖Dg θ - (L : E₁ →L[𝕜] E₂)‖ ≤ ε)
    (hcontr : ε * ‖(L.symm : E₂ →L[𝕜] E₁)‖ < 1)
    (hres : ‖g 0‖ ≤ r * (1 - ‖(L.symm : E₂ →L[𝕜] E₁)‖ * ε) / ‖(L.symm : E₂ →L[𝕜] E₁)‖) :
    ∃! θ, θ ∈ closedBall (0 : E₁) r ∧ g θ = 0 :=
  existsUnique_eq_zero_of_approximatesLinearOn_closedBall hr hε
    (approximatesLinearOn_of_hasFDerivWithinAt_closedBall hε hderiv hbound) hcontr hres

/-- Zero-target specialization for maps globally Fr\'echet differentiable at every point of
$\overline{B}(0, r)$ ($r > 0$). -/
theorem existsUnique_eq_zero_of_hasFDerivAt_closedBall
    {g : E₁ → E₂} {Dg : E₁ → E₁ →L[𝕜] E₂} {L : E₁ ≃L[𝕜] E₂} {r ε : ℝ}
    (hr : 0 < r) (hε : 0 ≤ ε)
    (hderiv : ∀ θ ∈ closedBall (0 : E₁) r, HasFDerivAt g (Dg θ) θ)
    (hbound : ∀ θ ∈ closedBall (0 : E₁) r, ‖Dg θ - (L : E₁ →L[𝕜] E₂)‖ ≤ ε)
    (hcontr : ε * ‖(L.symm : E₂ →L[𝕜] E₁)‖ < 1)
    (hres : ‖g 0‖ ≤ r * (1 - ‖(L.symm : E₂ →L[𝕜] E₁)‖ * ε) / ‖(L.symm : E₂ →L[𝕜] E₁)‖) :
    ∃! θ, θ ∈ closedBall (0 : E₁) r ∧ g θ = 0 :=
  existsUnique_eq_zero_of_hasFDerivWithinAt_closedBall hr hε
    (fun θ hθ ↦ (hderiv θ hθ).hasFDerivWithinAt) hbound hcontr hres

/-- Invertible continuous linear operator form of
`existsUnique_eq_zero_of_hasFDerivWithinAt_closedBall` for $L : E_1 \to_L E_2$ satisfying
`L.IsInvertible`, expressed via `‖L.inverse‖`. -/
theorem existsUnique_eq_zero_of_isInvertible_clm_closedBall
    {g : E₁ → E₂} {Dg : E₁ → E₁ →L[𝕜] E₂} {L : E₁ →L[𝕜] E₂} {r ε : ℝ}
    (hr : 0 < r) (hε : 0 ≤ ε) (hL : L.IsInvertible)
    (hderiv : ∀ θ ∈ closedBall (0 : E₁) r, HasFDerivWithinAt g (Dg θ) (closedBall (0 : E₁) r) θ)
    (hbound : ∀ θ ∈ closedBall (0 : E₁) r, ‖Dg θ - L‖ ≤ ε)
    (hcontr : ε * ‖L.inverse‖ < 1)
    (hres : ‖g 0‖ ≤ r * (1 - ‖L.inverse‖ * ε) / ‖L.inverse‖) :
    ∃! θ, θ ∈ closedBall (0 : E₁) r ∧ g θ = 0 := by
  rcases hL with ⟨e, rfl⟩
  simp only [ContinuousLinearMap.inverse_equiv] at hcontr hres
  exact existsUnique_eq_zero_of_hasFDerivWithinAt_closedBall hr hε hderiv hbound hcontr hres

end DifferentiableSpecializations

section RealContDiffAndMatrix

/-- Real $C^1$ closed-ball contraction root theorem: if $g$ is of class $C^1$ on
$\overline{B}(0, r)$ ($r > 0$) and its within-ball derivative $D_{\overline{B}(0, r)} g$ remains
within $\varepsilon \ge 0$ of $L : E_1 \simeq_L E_2$, then $g$ has a unique zero in
$\overline{B}(0, r)$. -/
theorem existsUnique_eq_zero_of_contDiffOn_closedBall
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {g : E₁ → E₂} {L : E₁ ≃L[ℝ] E₂} {r ε : ℝ}
    (hr : 0 < r) (hε : 0 ≤ ε)
    (hg : ContDiffOn ℝ 1 g (closedBall (0 : E₁) r))
    (hbound : ∀ θ ∈ closedBall (0 : E₁) r,
      ‖fderivWithin ℝ g (closedBall (0 : E₁) r) θ - (L : E₁ →L[ℝ] E₂)‖ ≤ ε)
    (hcontr : ε * ‖(L.symm : E₂ →L[ℝ] E₁)‖ < 1)
    (hres : ‖g 0‖ ≤ r * (1 - ‖(L.symm : E₂ →L[ℝ] E₁)‖ * ε) / ‖(L.symm : E₂ →L[ℝ] E₁)‖) :
    ∃! θ, θ ∈ closedBall (0 : E₁) r ∧ g θ = 0 := by
  have hdiff : DifferentiableOn ℝ g (closedBall (0 : E₁) r) := hg.differentiableOn one_ne_zero
  have hderiv : ∀ θ ∈ closedBall (0 : E₁) r,
      HasFDerivWithinAt g (fderivWithin ℝ g (closedBall (0 : E₁) r) θ)
        (closedBall (0 : E₁) r) θ := fun θ hθ ↦ (hdiff θ hθ).hasFDerivWithinAt
  exact existsUnique_eq_zero_of_hasFDerivWithinAt_closedBall hr hε hderiv hbound hcontr hres

/-- Finite-dimensional arbitrary-norm matrix contraction root theorem: on any finite-dimensional
real normed space $V$ with basis $b$ indexed by $\mathrm{Fin}\;n$ and any unit matrix
$A \in M_n(\mathbb{R})$, if $g : V \to V$ is Fr\'echet differentiable within
$\overline{B}(0, r)$ ($r > 0$) with derivative within $\varepsilon \ge 0$ of the continuous linear
map $L_A$ induced by $A$ and satisfies the contraction and residual bounds for
$\gamma = \|L_A^{-1}\|$, then $g$ has a unique zero in $\overline{B}(0, r)$. -/
theorem existsUnique_eq_zero_of_matrix_isUnit_closedBall
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (b : Module.Basis (Fin n) ℝ V)
    {g : V → V} {Dg : V → V →L[ℝ] V} {A : Matrix (Fin n) (Fin n) ℝ} {r ε : ℝ}
    (hr : 0 < r) (hε : 0 ≤ ε) (hA : IsUnit A)
    (hderiv : ∀ θ ∈ closedBall (0 : V) r, HasFDerivWithinAt g (Dg θ) (closedBall (0 : V) r) θ)
    (hbound : ∀ θ ∈ closedBall (0 : V) r,
      ‖Dg θ - (Matrix.toLin b b A).toContinuousLinearMap‖ ≤ ε)
    (hcontr : ε * ‖(Matrix.toLin b b A).toContinuousLinearMap.inverse‖ < 1)
    (hres : ‖g 0‖ ≤ r * (1 - ‖(Matrix.toLin b b A).toContinuousLinearMap.inverse‖ * ε) /
      ‖(Matrix.toLin b b A).toContinuousLinearMap.inverse‖) :
    ∃! θ, θ ∈ closedBall (0 : V) r ∧ g θ = 0 := by
  have hcomp : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let L : V →L[ℝ] V := (Matrix.toLin b b A).toContinuousLinearMap
  let L_inv : V →L[ℝ] V :=
    (Matrix.toLin b b (↑hA.unit⁻¹ : Matrix (Fin n) (Fin n) ℝ)).toContinuousLinearMap
  have hmul_r : A * (↑hA.unit⁻¹ : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    calc
      A * (↑hA.unit⁻¹ : Matrix (Fin n) (Fin n) ℝ)
          = (↑hA.unit : Matrix (Fin n) (Fin n) ℝ) * ↑hA.unit⁻¹ := by rw [hA.unit_spec]
      _ = ↑(hA.unit * hA.unit⁻¹) := rfl
      _ = 1 := by simp
  have hmul_l : (↑hA.unit⁻¹ : Matrix (Fin n) (Fin n) ℝ) * A = 1 := by
    calc
      (↑hA.unit⁻¹ : Matrix (Fin n) (Fin n) ℝ) * A
          = (↑hA.unit⁻¹ : Matrix (Fin n) (Fin n) ℝ) * ↑hA.unit := by rw [hA.unit_spec]
      _ = ↑(hA.unit⁻¹ * hA.unit) := rfl
      _ = 1 := by simp
  have hL_inv : L.IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := L_inv) ?_ ?_
    · ext x
      change (Matrix.toLin b b A ∘ₗ
        Matrix.toLin b b (↑hA.unit⁻¹ : Matrix (Fin n) (Fin n) ℝ)) x = x
      rw [← Matrix.toLin_mul b b b, hmul_r, Matrix.toLin_one, LinearMap.id_apply]
    · ext x
      change (Matrix.toLin b b (↑hA.unit⁻¹ : Matrix (Fin n) (Fin n) ℝ) ∘ₗ
        Matrix.toLin b b A) x = x
      rw [← Matrix.toLin_mul b b b, hmul_l, Matrix.toLin_one, LinearMap.id_apply]
  exact existsUnique_eq_zero_of_isInvertible_clm_closedBall
    hr hε hL_inv hderiv hbound hcontr hres

end RealContDiffAndMatrix

/-! ### 4. Active Quadratic Witness and Sharpness Counterexamples -/

section Witnesses

/-- Active localization witness on $\mathbb{R}$: for $g(x) = x^2 - 4x + 1$ with $r = 1/2$,
$L = -4\,\mathrm{id}_{\mathbb{R}}$, $\varepsilon = 1$, and $\gamma = 1/4$, the contraction root
theorem guarantees a unique root $x \in \overline{B}(0, 1/2)$ satisfying $|x| \le 1/3$, isolating
$2 - \sqrt{3}$ from the distinct outer root $2 + \sqrt{3} \notin \overline{B}(0, 1/2)$. -/
theorem existsUnique_quadratic_contractionRoot_witness :
    (∃! x : ℝ, x ∈ closedBall (0 : ℝ) (1 / 2) ∧ x ^ 2 - 4 * x + 1 = 0) ∧
    (∀ x ∈ closedBall (0 : ℝ) (1 / 2), x ^ 2 - 4 * x + 1 = 0 →
      |x| ≤ (1 / 3 : ℝ) ∧ x ≠ 2 + Real.sqrt 3) ∧
    (2 + Real.sqrt 3) ^ 2 - 4 * (2 + Real.sqrt 3) + 1 = 0 ∧
    (2 + Real.sqrt 3) ∉ closedBall (0 : ℝ) (1 / 2) := by
  let g : ℝ → ℝ := fun x ↦ x ^ 2 - 4 * x + 1
  let Dg : ℝ → ℝ →L[ℝ] ℝ := fun θ ↦ (2 * θ - 4) • ContinuousLinearMap.id ℝ ℝ
  let L : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun x ↦ -4 * x
      invFun := fun x ↦ -(1 / 4 : ℝ) * x
      map_add' := fun x y ↦ by ring
      map_smul' := fun c x ↦ by simp; ring
      left_inv := fun x ↦ by ring
      right_inv := fun x ↦ by ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hsymm : (L.symm : ℝ →L[ℝ] ℝ) = (-(1 / 4 : ℝ)) • ContinuousLinearMap.id ℝ ℝ := by
    ext
    change -(1 / 4 : ℝ) * (1 : ℝ) = (-(1 / 4 : ℝ)) * (1 : ℝ)
    rfl
  have hγ : ‖(L.symm : ℝ →L[ℝ] ℝ)‖ = (1 / 4 : ℝ) := by
    rw [hsymm, norm_smul, ContinuousLinearMap.norm_id, Real.norm_eq_abs]
    norm_num
  have hderiv : ∀ θ ∈ closedBall (0 : ℝ) (1 / 2), HasFDerivAt g (Dg θ) θ := by
    intro θ _
    have hd : HasDerivAt g (2 * θ - 4) θ := by
      have h1 := ((hasDerivAt_pow 2 θ).sub ((hasDerivAt_id θ).const_mul 4)).add_const 1
      simpa [g, mul_one] using h1
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext
    simp [Dg]
  have hbound : ∀ θ ∈ closedBall (0 : ℝ) (1 / 2), ‖Dg θ - (L : ℝ →L[ℝ] ℝ)‖ ≤ (1 : ℝ) := by
    intro θ hθ
    have hθ_abs : |θ| ≤ 1 / 2 := by simpa [Real.norm_eq_abs] using mem_closedBall_zero_iff.1 hθ
    have hdiff : Dg θ - (L : ℝ →L[ℝ] ℝ) = (2 * θ) • ContinuousLinearMap.id ℝ ℝ := by
      ext
      change (2 * θ - 4) * 1 - (-4 * 1) = (2 * θ) * 1
      ring
    rw [hdiff, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hcontr : (1 : ℝ) * ‖(L.symm : ℝ →L[ℝ] ℝ)‖ < 1 := by
    rw [hγ]
    norm_num
  have hres : ‖g 0‖ ≤ (1 / 2 : ℝ) * (1 - ‖(L.symm : ℝ →L[ℝ] ℝ)‖ * 1) /
      ‖(L.symm : ℝ →L[ℝ] ℝ)‖ := by
    rw [hγ]
    norm_num [g]
  have hex : ∃! x : ℝ, x ∈ closedBall (0 : ℝ) (1 / 2) ∧ g x = 0 :=
    existsUnique_eq_zero_of_hasFDerivAt_closedBall
      (by norm_num) (by norm_num) hderiv hbound hcontr hres
  have happrox := approximatesLinearOn_of_hasFDerivWithinAt_closedBall
    (by norm_num : (0 : ℝ) ≤ 1)
    (fun θ hθ ↦ (hderiv θ hθ).hasFDerivWithinAt) hbound
  have houter_root : (2 + Real.sqrt 3) ^ 2 - 4 * (2 + Real.sqrt 3) + 1 = 0 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have houter_out : (2 + Real.sqrt 3) ∉ closedBall (0 : ℝ) (1 / 2) := by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, not_le]
    have hsq : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    rw [abs_of_nonneg (by linarith)]
    linarith
  refine ⟨hex, fun x hx hgx ↦ ⟨?_, fun heq ↦ houter_out (heq ▸ hx)⟩, houter_root, houter_out⟩
  have hbound_x := norm_sub_le_of_approximatesLinearOn_eq (by norm_num)
    (by simpa using happrox) hcontr hx hgx
  rw [hγ, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hbound_x
  norm_num [g] at hbound_x
  exact hbound_x

/-- Sharpness counterexample for the contraction threshold $\varepsilon \gamma < 1$: the constant
function $g(x) = 1$ on $\mathbb{R}$ with $L = \mathrm{id}_{\mathbb{R}}$, $\varepsilon = 1$, and
$\gamma = \|L^{-1}\| = 1$ satisfies `ApproximatesLinearOn g L (closedBall 0 1) 1`,
$\|Dg(\theta) - L\| \le 1$, and $\varepsilon \gamma = 1$, yet admits no root anywhere on
$\mathbb{R}$. -/
theorem not_exists_contractionRoot_of_eps_mul_gamma_eq_one :
    ApproximatesLinearOn (fun _ : ℝ ↦ (1 : ℝ))
      (ContinuousLinearEquiv.refl ℝ ℝ : ℝ →L[ℝ] ℝ) (closedBall (0 : ℝ) 1) 1 ∧
    (∀ θ : ℝ, HasFDerivAt (fun _ : ℝ ↦ (1 : ℝ)) (0 : ℝ →L[ℝ] ℝ) θ) ∧
    ‖(0 : ℝ →L[ℝ] ℝ) - (ContinuousLinearEquiv.refl ℝ ℝ : ℝ →L[ℝ] ℝ)‖ ≤ 1 ∧
    (1 : ℝ) * ‖((ContinuousLinearEquiv.refl ℝ ℝ).symm : ℝ →L[ℝ] ℝ)‖ = 1 ∧
    ¬ ∃ x : ℝ, (fun _ : ℝ ↦ (1 : ℝ)) x = 0 := by
  refine ⟨fun x _ y _ ↦ ?_, fun _ ↦ hasFDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [abs_sub_comm]
  · rw [zero_sub, norm_neg]
    exact ContinuousLinearMap.norm_id.le
  · simp [ContinuousLinearMap.norm_id]
  · rintro ⟨x, hx⟩
    norm_num at hx

/-- Sharpness counterexample for the residual threshold
$\delta \le r (1 - \gamma \varepsilon) / \gamma$: the affine map $g(x) = x + 2$ on
$\overline{B}(0, 1) \subseteq \mathbb{R}$ with $L = \mathrm{id}_{\mathbb{R}}$, $\varepsilon = 0$,
and $\gamma = 1$ satisfies $\varepsilon \gamma = 0 < 1$ and exact linear approximation on
$\overline{B}(0, 1)$, while $\delta = \|g(0)\| = 2 > 1 = r(1 - \gamma \varepsilon)/\gamma$, and
has no root in $\overline{B}(0, 1)$. -/
theorem not_exists_contractionRoot_of_delta_gt_threshold :
    ApproximatesLinearOn (fun x : ℝ ↦ x + 2)
      (ContinuousLinearEquiv.refl ℝ ℝ : ℝ →L[ℝ] ℝ) (closedBall (0 : ℝ) 1) 0 ∧
    (∀ θ : ℝ, HasFDerivAt (fun x : ℝ ↦ x + 2) (ContinuousLinearMap.id ℝ ℝ) θ) ∧
    (0 : ℝ) * ‖((ContinuousLinearEquiv.refl ℝ ℝ).symm : ℝ →L[ℝ] ℝ)‖ < 1 ∧
    (1 : ℝ) * (1 - ‖((ContinuousLinearEquiv.refl ℝ ℝ).symm : ℝ →L[ℝ] ℝ)‖ * 0) /
      ‖((ContinuousLinearEquiv.refl ℝ ℝ).symm : ℝ →L[ℝ] ℝ)‖ <
      ‖(fun x : ℝ ↦ x + 2) (0 : ℝ)‖ ∧
    ¬ ∃ x ∈ closedBall (0 : ℝ) 1, (fun x : ℝ ↦ x + 2) x = 0 := by
  refine ⟨fun x _ y _ ↦ ?_, fun θ ↦ ?_, ?_, ?_, ?_⟩
  · simp
  · simpa using (hasFDerivAt_id θ).add_const (2 : ℝ)
  · simp
  · simp [ContinuousLinearMap.norm_id]
  · rintro ⟨x, hx, hgx⟩
    have hx_abs : |x| ≤ 1 := by simpa [Real.norm_eq_abs] using mem_closedBall_zero_iff.1 hx
    linarith [abs_le.1 hx_abs]

end Witnesses

end

end ContractionRoot
