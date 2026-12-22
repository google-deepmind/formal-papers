/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Normed.SubmultiplicativeRay
public import PaperLib.Analysis.ODE.BarbalatSplit
public import Mathlib.Topology.Order.LiminfLimsup
public import TauCeti.Analysis.Calculus.Morse.GradientFlow

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Topology.Order.Monotone.Convergence
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Smooth Negative Gradient Flow Trajectories and Asymptotic Stationarity

This module develops energy dissipation, seminorm square-integrability, and asymptotic
stationarity for $C^1$ negative gradient flow trajectories on the half-line $[0, \infty)$ in a
real Hilbert space.

Building on `TauCeti.Analysis.Calculus.Morse.GradientFlow`,
`PaperLib.Analysis.ODE.BarbalatSplit`, and `PaperLib.Analysis.Normed.SubmultiplicativeRay`,
we define `Optimization.IsGradientFlowSol f x` as the predicate that $x \colon \mathbb{R} \to E$ is
$C^1$ on $[0, \infty)$ and satisfies $x'(t) = -\nabla f(x(t))$ within $[0, \infty)$ for all
$t \ge 0$, and establish:

1. **Equivalence with integral curves**: `IsGradientFlowSol f x` implies
   `IsIntegralCurveOn x (fun _ y ↦ -gradient f y) (Set.Ici 0)`, and the converse holds whenever
   $f \in C^1(E, \mathbb{R})$.
2. **Energy dissipation and seminorm bounds**: along a $C^1$ gradient flow trajectory,
   $\frac{d}{dt} f(x(t)) = -\|\nabla f(x(t))\|^2$, $f \circ x$ is antitone on $[0, \infty)$,
   constancy of $f \circ x$ forces $x$ to be constant, and
   $\int_0^t N(\nabla f(x(s)))^2 \, ds \le C (f(x(0)) - f(x(t)))$ for any seminorm bounded by a
   multiple of the Hilbert norm (in particular any definite seminorm in finite dimensions).
3. **Asymptotic convergence and bounded-trajectory stationarity**: when $E$ is
   finite-dimensional and $N$ is a definite seminorm on $E$, lower boundedness of $f \circ x$ on
   $[0, \infty)$ implies convergence of $f(x(t))$ and $L^1([0, \infty))$ integrability of
   $N(\nabla f(x(\cdot)))^2$; when $f \in C^1(E, \mathbb{R})$ and the trajectory image
   $x([0, \infty))$ is bounded, Barbalat's lemma yields $N(\nabla f(x(t))) \to 0$ and
   $\limsup_{t \to +\infty} N(\nabla f(x(t))) = 0$.
4. **Non-degenerate witness**: `Optimization.exists_isGradientFlowSol_exp_decay` exhibits the
   exponential-decay trajectory $x(t) = e^{-t}$ for $f(u) = \frac{1}{2} u^2$ on $\mathbb{R}$.

## References

* Arzu Ahmadova, *Convergence results for gradient flow and gradient descent systems in the
  artificial neural network training*, arXiv:2306.13086 (2023) (source licensed under CC BY
  4.0).
-/

noncomputable section

open Filter InnerProductSpace MeasureTheory Set
open scoped Gradient Interval Topology

namespace Optimization

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {x : ℝ → E}

public section

/-- A curve `x : ℝ → E` is a $C^1$ negative gradient flow trajectory of `f : E → ℝ` on
$[0, \infty)$ if `x` is continuously differentiable on $[0, \infty)$ and satisfies
$x'(t) = -\nabla f(x(t))$ within $[0, \infty)$ for every $t \ge 0$. -/
@[expose] def IsGradientFlowSol (f : E → ℝ) (x : ℝ → E) : Prop :=
  ContDiffOn ℝ 1 x (Set.Ici (0 : ℝ)) ∧
    ∀ t ∈ Set.Ici (0 : ℝ), derivWithin x (Set.Ici 0) t = -gradient f (x t)

/-- Unapplied defining equality for `IsGradientFlowSol`. -/
theorem isGradientFlowSol_def (f : E → ℝ) (x : ℝ → E) :
    IsGradientFlowSol f x =
      (ContDiffOn ℝ 1 x (Set.Ici (0 : ℝ)) ∧
        ∀ t ∈ Set.Ici (0 : ℝ), derivWithin x (Set.Ici 0) t = -gradient f (x t)) :=
  rfl

/-- Characterization of `IsGradientFlowSol` in terms of $C^1$ regularity and the within-domain
derivative equation on $[0, \infty)$. -/
@[simp, grind =]
theorem isGradientFlowSol_iff (f : E → ℝ) (x : ℝ → E) :
    IsGradientFlowSol f x ↔
      ContDiffOn ℝ 1 x (Set.Ici (0 : ℝ)) ∧
        ∀ t ∈ Set.Ici (0 : ℝ), derivWithin x (Set.Ici 0) t = -gradient f (x t) :=
  Iff.rfl

/-- A $C^1$ negative gradient flow trajectory is continuously differentiable on $[0, \infty)$. -/
theorem IsGradientFlowSol.contDiffOn (hx : IsGradientFlowSol f x) :
    ContDiffOn ℝ 1 x (Set.Ici (0 : ℝ)) :=
  hx.1

/-- A $C^1$ negative gradient flow trajectory satisfies $x'(t) = -\nabla f(x(t))$ within
$[0, \infty)$ at every $t \ge 0$. -/
theorem IsGradientFlowSol.derivWithin_eq (hx : IsGradientFlowSol f x) {t : ℝ}
    (ht : t ∈ Set.Ici (0 : ℝ)) :
    derivWithin x (Set.Ici 0) t = -gradient f (x t) :=
  hx.2 t ht

/-- Every $C^1$ negative gradient flow trajectory on $[0, \infty)$ is an integral curve of the
autonomous vector field $y \mapsto -\nabla f(y)$ on $[0, \infty)$. -/
theorem IsGradientFlowSol.isIntegralCurveOn (hx : IsGradientFlowSol f x) :
    IsIntegralCurveOn x (fun _ y ↦ -gradient f y) (Set.Ici (0 : ℝ)) := by
  intro t ht
  have hd : DifferentiableWithinAt ℝ x (Set.Ici (0 : ℝ)) t :=
    hx.1.differentiableOn one_ne_zero t ht
  simpa only [hx.2 t ht] using hd.hasDerivWithinAt

/-- When $f \in C^1(E, \mathbb{R})$, a curve $x \colon \mathbb{R} \to E$ is an integral curve of
$y \mapsto -\nabla f(y)$ on $[0, \infty)$ if and only if it is a $C^1$ negative gradient flow
trajectory on $[0, \infty)$. -/
theorem isIntegralCurveOn_neg_gradient_iff_isGradientFlowSol (hf : ContDiff ℝ 1 f) :
    IsIntegralCurveOn x (fun _ y ↦ -gradient f y) (Set.Ici (0 : ℝ)) ↔
      IsGradientFlowSol f x := by
  refine ⟨fun hγ ↦ ?_, IsGradientFlowSol.isIntegralCurveOn⟩
  have hdiff : DifferentiableOn ℝ x (Set.Ici (0 : ℝ)) :=
    fun t ht ↦ (hγ t ht).differentiableWithinAt
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin x (Set.Ici 0) t = -gradient f (x t) :=
    fun t ht ↦ (hγ t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hcont_grad : ContinuousOn (fun t ↦ -gradient f (x t)) (Set.Ici (0 : ℝ)) :=
    ((hf.continuous_gradient one_ne_zero).comp_continuousOn hdiff.continuousOn).neg
  have hcont_deriv : ContinuousOn (derivWithin x (Set.Ici (0 : ℝ))) (Set.Ici (0 : ℝ)) :=
    hcont_grad.congr (fun t ht ↦ hderiv t ht)
  exact ⟨(contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).2 ⟨hdiff, hcont_deriv⟩, hderiv⟩

/-- Along a $C^1$ negative gradient flow trajectory, the objective value satisfies
$\frac{d}{dt} f(x(t)) = -\|\nabla f(x(t))\|^2$ within $[0, \infty)$. -/
theorem IsGradientFlowSol.hasDerivWithinAt_comp (hx : IsGradientFlowSol f x) {t : ℝ}
    (ht : t ∈ Set.Ici (0 : ℝ)) (hf : DifferentiableAt ℝ f (x t)) :
    HasDerivWithinAt (f ∘ x) (-‖gradient f (x t)‖ ^ 2) (Set.Ici 0) t :=
  hx.isIntegralCurveOn.hasDerivWithinAt_comp_neg_gradient ht hf

/-- The objective function $t \mapsto f(x(t))$ is antitone along any $C^1$ negative gradient flow
trajectory on $[0, \infty)$. -/
theorem IsGradientFlowSol.antitoneOn_comp (hx : IsGradientFlowSol f x)
    (hf : ∀ t ∈ Set.Ici (0 : ℝ), DifferentiableAt ℝ f (x t)) :
    AntitoneOn (f ∘ x) (Set.Ici (0 : ℝ)) :=
  hx.isIntegralCurveOn.antitoneOn_comp_neg_gradient (convex_Ici 0) hf

/-- If the objective value $f(x(t))$ is constant along a $C^1$ negative gradient flow trajectory
on $[0, \infty)$, then the trajectory itself is constant on $[0, \infty)$. -/
theorem IsGradientFlowSol.eq_const_of_const_comp (hx : IsGradientFlowSol f x)
    (hf : ∀ t ∈ Set.Ici (0 : ℝ), DifferentiableAt ℝ f (x t))
    (hconst : ∀ t ∈ Set.Ici (0 : ℝ), f (x t) = f (x 0)) :
    ∀ t ∈ Set.Ici (0 : ℝ), x t = x 0 := by
  have hgrad_zero : ∀ t ∈ Set.Ici (0 : ℝ), gradient f (x t) = 0 := by
    intro t ht
    have hd1 : HasDerivWithinAt (f ∘ x) (-‖gradient f (x t)‖ ^ 2) (Set.Ici 0) t :=
      hx.hasDerivWithinAt_comp ht (hf t ht)
    have hd2 : HasDerivWithinAt (f ∘ x) 0 (Set.Ici (0 : ℝ)) t :=
      (hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (f (x 0))).congr
        (fun s hs ↦ hconst s hs) (hconst t ht)
    have heq : -‖gradient f (x t)‖ ^ 2 = 0 := by
      simpa using DFunLike.congr_fun ((uniqueDiffOn_Ici 0 t ht).eq hd1 hd2) (1 : ℝ)
    have hsq : ‖gradient f (x t)‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x 0 (Set.Ici (0 : ℝ)) t := by
    intro t ht
    have hd : HasDerivWithinAt x (-gradient f (x t)) (Set.Ici (0 : ℝ)) t :=
      hx.isIntegralCurveOn t ht
    simpa only [hgrad_zero t ht, neg_zero] using hd
  intro t ht
  have hnorm_le : ‖x t - x 0‖ ≤ (0 : ℝ) * ‖t - 0‖ :=
    (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv (fun _ _ ↦ by simp) (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht
  have hnorm_zero : ‖x t - x 0‖ = 0 :=
    le_antisymm (by simpa only [zero_mul] using hnorm_le) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)

/-- Energy dissipation identity: for every $t \ge 0$,
$\int_0^t \|\nabla f(x(s))\|^2 \, ds = f(x(0)) - f(x(t))$. -/
theorem IsGradientFlowSol.integral_norm_gradient_sq_eq_sub (hx : IsGradientFlowSol f x)
    (hf : ∀ t ∈ Set.Ici (0 : ℝ), DifferentiableAt ℝ f (x t)) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, ‖gradient f (x s)‖ ^ 2 = f (x 0) - f (x t) := by
  have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.Ici (0 : ℝ) := by
    rw [Set.uIcc_of_le ht]
    exact Set.Icc_subset_Ici_self
  exact hx.isIntegralCurveOn.integral_norm_gradient_sq_eq_sub hsub (fun s hs ↦ hf s (hsub hs))

end

omit [CompleteSpace E] in
private theorem seminorm_continuous_of_le_mul_norm {N : Seminorm ℝ E} {c₂ : ℝ}
    (hc₂ : 0 ≤ c₂) (hN_le : ∀ v : E, N v ≤ c₂ * ‖v‖) :
    Continuous N := by
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε / (c₂ + 1), div_pos hε (by linarith), fun v hv ↦ ?_⟩
  rw [dist_eq_norm] at hv
  rw [Real.dist_eq, abs_sub_lt_iff]
  have h1 : N v ≤ N (v - u) + N u := by
    simpa only [sub_add_cancel] using map_add_le_add N (v - u) u
  have h2 : N u ≤ N (u - v) + N v := by
    simpa only [sub_add_cancel] using map_add_le_add N (u - v) v
  have h3 : N (u - v) = N (v - u) := map_sub_rev N u v
  have h4 : N (v - u) ≤ c₂ * ‖v - u‖ := hN_le (v - u)
  have h5 : c₂ * ‖v - u‖ < ε := by
    calc
      c₂ * ‖v - u‖ ≤ (c₂ + 1) * ‖v - u‖ := by nlinarith [norm_nonneg (v - u)]
      _ < (c₂ + 1) * (ε / (c₂ + 1)) := mul_lt_mul_of_pos_left hv (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  constructor <;> linarith

private theorem IsGradientFlowSol.continuousOn_seminorm_gradient_sq (hx : IsGradientFlowSol f x)
    {N : Seminorm ℝ E} {c₂ : ℝ} (hc₂ : 0 ≤ c₂) (hN_le : ∀ v : E, N v ≤ c₂ * ‖v‖) :
    ContinuousOn (fun s ↦ N (gradient f (x s)) ^ 2) (Set.Ici (0 : ℝ)) := by
  have hcont_deriv : ContinuousOn (derivWithin x (Set.Ici (0 : ℝ))) (Set.Ici (0 : ℝ)) :=
    hx.1.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  have hcont_grad : ContinuousOn (fun s ↦ gradient f (x s)) (Set.Ici (0 : ℝ)) := by
    refine hcont_deriv.neg.congr (fun s hs ↦ ?_)
    simp [hx.2 s hs]
  exact ((seminorm_continuous_of_le_mul_norm hc₂ hN_le).comp_continuousOn hcont_grad).pow 2

public section

/-- Seminorm energy bound: if a seminorm $N$ satisfies $N(v) \le c_2 \|v\|$ for all $v \in E$
with $c_2 \ge 0$, then for every $t \ge 0$,
$\int_0^t N(\nabla f(x(s)))^2 \, ds \le c_2^2 (f(x(0)) - f(x(t)))$. -/
theorem IsGradientFlowSol.integral_seminorm_sq_le_mul_sub (hx : IsGradientFlowSol f x)
    (hf : ∀ t ∈ Set.Ici (0 : ℝ), DifferentiableAt ℝ f (x t)) {N : Seminorm ℝ E} {c₂ : ℝ}
    (hc₂ : 0 ≤ c₂) (hN_le : ∀ v : E, N v ≤ c₂ * ‖v‖) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, N (gradient f (x s)) ^ 2 ≤ c₂ ^ 2 * (f (x 0) - f (x t)) := by
  have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.Ici (0 : ℝ) := by
    rw [Set.uIcc_of_le ht]
    exact Set.Icc_subset_Ici_self
  have hint_left : IntervalIntegrable (fun s ↦ N (gradient f (x s)) ^ 2) volume 0 t :=
    ((hx.continuousOn_seminorm_gradient_sq hc₂ hN_le).mono hsub).intervalIntegrable
  have hint_right :
      IntervalIntegrable (fun s ↦ c₂ ^ 2 * ‖gradient f (x s)‖ ^ 2) volume 0 t :=
    ((hx.isIntegralCurveOn.mono hsub).intervalIntegrable_norm_gradient_sq 0 t
      (fun s hs ↦ hf s (hsub hs))).const_mul (c₂ ^ 2)
  have hmono :
      ∫ s in (0 : ℝ)..t, N (gradient f (x s)) ^ 2 ≤
        ∫ s in (0 : ℝ)..t, c₂ ^ 2 * ‖gradient f (x s)‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on ht hint_left hint_right (fun s _ ↦ ?_)
    have h0 : 0 ≤ N (gradient f (x s)) := apply_nonneg N _
    have h1 : N (gradient f (x s)) ≤ c₂ * ‖gradient f (x s)‖ := hN_le _
    nlinarith [norm_nonneg (gradient f (x s))]
  calc
    ∫ s in (0 : ℝ)..t, N (gradient f (x s)) ^ 2
        ≤ ∫ s in (0 : ℝ)..t, c₂ ^ 2 * ‖gradient f (x s)‖ ^ 2 := hmono
    _ = c₂ ^ 2 * ∫ s in (0 : ℝ)..t, ‖gradient f (x s)‖ ^ 2 :=
        intervalIntegral.integral_const_mul _ _
    _ = c₂ ^ 2 * (f (x 0) - f (x t)) := by
        rw [hx.integral_norm_gradient_sq_eq_sub hf ht]

/-- In a finite-dimensional real inner product space, every definite seminorm $N$ admits a
constant $C > 0$ such that $\int_0^t N(\nabla f(x(s)))^2 \, ds \le C (f(x(0)) - f(x(t)))$
for all $t \ge 0$. -/
theorem IsGradientFlowSol.exists_pos_integral_seminorm_sq_le_mul_sub [FiniteDimensional ℝ E]
    (hx : IsGradientFlowSol f x) (hf : ∀ t ∈ Set.Ici (0 : ℝ), DifferentiableAt ℝ f (x t))
    {N : Seminorm ℝ E} (hN : N.IsDefinite) :
    ∃ C : ℝ, 0 < C ∧
      ∀ t : ℝ, 0 ≤ t → ∫ s in (0 : ℝ)..t, N (gradient f (x s)) ^ 2 ≤ C * (f (x 0) - f (x t)) := by
  obtain ⟨_, c₂, _, hc₂, hbound⟩ :=
    Seminorm.exists_pos_le_le (Seminorm.isDefinite_normSeminorm ℝ E) hN
  refine ⟨c₂ ^ 2, sq_pos_of_pos hc₂, fun t ht ↦ ?_⟩
  exact hx.integral_seminorm_sq_le_mul_sub hf hc₂.le
    (fun v ↦ by simpa only [coe_normSeminorm] using (hbound v).2) ht

/-- Specializing the energy identity to the canonical Euclidean norm seminorm gives
$\int_0^t \|\nabla f(x(s))\|_{\mathrm{seminorm}}^2 \, ds = f(x(0)) - f(x(t))$ for $t \ge 0$. -/
theorem IsGradientFlowSol.integral_normSeminorm_sq_eq_sub (hx : IsGradientFlowSol f x)
    (hf : ∀ t ∈ Set.Ici (0 : ℝ), DifferentiableAt ℝ f (x t)) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, (normSeminorm ℝ E) (gradient f (x s)) ^ 2 = f (x 0) - f (x t) :=
  hx.integral_norm_gradient_sq_eq_sub hf ht

/-- If $E$ is finite-dimensional, $N$ is a definite seminorm on $E$, and $f \circ x$ is bounded
below on $[0, \infty)$, then $f(x(t))$ converges to a finite limit as $t \to +\infty$ and
$s \mapsto N(\nabla f(x(s)))^2$ is Lebesgue integrable on $[0, \infty)$. -/
theorem IsGradientFlowSol.converges [FiniteDimensional ℝ E] (hx : IsGradientFlowSol f x)
    (hf : ∀ t ∈ Set.Ici (0 : ℝ), DifferentiableAt ℝ f (x t)) {N : Seminorm ℝ E}
    (hN : N.IsDefinite) (hbdd : BddBelow ((fun t ↦ f (x t)) '' Set.Ici (0 : ℝ))) :
    (∃ L : ℝ, Tendsto (fun t ↦ f (x t)) atTop (𝓝 L)) ∧
      IntegrableOn (fun s ↦ N (gradient f (x s)) ^ 2) (Set.Ici 0) volume := by
  have hanti : AntitoneOn (f ∘ x) (Set.Ici (0 : ℝ)) := hx.antitoneOn_comp hf
  set L : ℝ := ⨅ t : Set.Ici (0 : ℝ), f (x t)
  have htend : Tendsto (fun t ↦ f (x t)) atTop (𝓝 L) :=
    TauCeti.tendsto_atTop_ciInf_of_antitoneOn_Ici hanti hbdd
  have hL_le : ∀ t ∈ Set.Ici (0 : ℝ), L ≤ f (x t) := by
    intro t ht
    have hbdd_range : BddBelow (Set.range (fun u : Set.Ici (0 : ℝ) ↦ f (x u))) :=
      hbdd.mono (by rintro _ ⟨u, rfl⟩; exact ⟨u.val, u.property, rfl⟩)
    exact ciInf_le hbdd_range ⟨t, ht⟩
  obtain ⟨_, c₂, _, hc₂, hbound⟩ :=
    Seminorm.exists_pos_le_le (Seminorm.isDefinite_normSeminorm ℝ E) hN
  have hN_le : ∀ v : E, N v ≤ c₂ * ‖v‖ :=
    fun v ↦ by simpa only [coe_normSeminorm] using (hbound v).2
  have hcont_sq : ContinuousOn (fun s ↦ N (gradient f (x s)) ^ 2) (Set.Ici (0 : ℝ)) :=
    hx.continuousOn_seminorm_gradient_sq hc₂.le hN_le
  have hint_Ioi : IntegrableOn (fun s ↦ N (gradient f (x s)) ^ 2) (Set.Ioi (0 : ℝ)) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (c₂ ^ 2 * (f (x 0) - L)) 0
      (b := fun t : ℝ ↦ t) (fun t ↦ ?_) tendsto_id ?_
    · by_cases ht : 0 ≤ t
      · exact ((hcont_sq.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
      · rw [Ioc_eq_empty (not_lt.mpr (le_of_not_ge ht))]
        exact integrableOn_empty
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hnorm_eq :
          ∫ s in (0 : ℝ)..t, ‖N (gradient f (x s)) ^ 2‖ =
            ∫ s in (0 : ℝ)..t, N (gradient f (x s)) ^ 2 := by
        refine intervalIntegral.integral_congr (fun s _ ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
      rw [hnorm_eq]
      calc
        ∫ s in (0 : ℝ)..t, N (gradient f (x s)) ^ 2
            ≤ c₂ ^ 2 * (f (x 0) - f (x t)) :=
            hx.integral_seminorm_sq_le_mul_sub hf hc₂.le hN_le ht
        _ ≤ c₂ ^ 2 * (f (x 0) - L) := by
            have hLt : L ≤ f (x t) := hL_le t ht
            nlinarith [sq_nonneg c₂]
  exact ⟨⟨L, htend⟩, (integrableOn_Ici_iff_integrableOn_Ioi).mpr hint_Ioi⟩

/-- If $E$ is finite-dimensional, $f \in C^1(E, \mathbb{R})$, $N$ is a definite seminorm on $E$,
and the trajectory image $x([0, \infty))$ is bounded, then $f(x(t))$ converges to a finite limit
and $N(\nabla f(x(t))) \to 0$ as $t \to +\infty$. -/
theorem IsGradientFlowSol.bounded_tendsto_zero [FiniteDimensional ℝ E] (hf : ContDiff ℝ 1 f)
    (hx : IsGradientFlowSol f x) (hbdd : Bornology.IsBounded (x '' Set.Ici (0 : ℝ)))
    {N : Seminorm ℝ E} (hN : N.IsDefinite) :
    (∃ L : ℝ, Tendsto (fun t ↦ f (x t)) atTop (𝓝 L)) ∧
      Tendsto (fun t ↦ N (gradient f (x t))) atTop (𝓝 0) := by
  let K : Set E := closure (x '' Set.Ici (0 : ℝ))
  have hK_comp : IsCompact K := hbdd.isCompact_closure
  have hxK : Set.MapsTo x (Set.Ici (0 : ℝ)) K :=
    fun _ ht ↦ subset_closure (Set.mem_image_of_mem x ht)
  have hbdd_f : BddBelow ((fun t ↦ f (x t)) '' Set.Ici (0 : ℝ)) := by
    refine (hK_comp.bddBelow_image hf.continuous.continuousOn).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨x t, hxK ht, rfl⟩
  obtain ⟨hL, hint_sq⟩ :=
    hx.converges (fun t _ ↦ (hf.differentiable one_ne_zero).differentiableAt) hN hbdd_f
  obtain ⟨_, c₂, _, hc₂, hbound⟩ :=
    Seminorm.exists_pos_le_le (Seminorm.isDefinite_normSeminorm ℝ E) hN
  have hN_cont : Continuous N :=
    seminorm_continuous_of_le_mul_norm hc₂.le
      (fun v ↦ by simpa only [coe_normSeminorm] using (hbound v).2)
  have hgrad_cont : Continuous (gradient f) := hf.continuous_gradient one_ne_zero
  obtain ⟨B, hB⟩ := (hK_comp.image hgrad_cont).isBounded.exists_norm_le
  have hx_lip : ∀ t₁ ∈ Set.Ici (0 : ℝ), ∀ t₂ ∈ Set.Ici (0 : ℝ),
      ‖x t₂ - x t₁‖ ≤ max B 0 * ‖t₂ - t₁‖ := by
    intro t₁ ht₁ t₂ ht₂
    refine (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ hx.isIntegralCurveOn t ht) (fun t ht ↦ ?_) ht₁ ht₂
    rw [norm_neg]
    exact (hB (gradient f (x t)) (Set.mem_image_of_mem _ (hxK ht))).trans (le_max_left B 0)
  have hx_uc : UniformContinuousOn x (Set.Ici (0 : ℝ)) := by
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    let M : ℝ := max B 0 + 1
    have hM_pos : 0 < M := by linarith [le_max_right B (0 : ℝ)]
    refine ⟨ε / M, div_pos hε hM_pos, fun t₂ ht₂ t₁ ht₁ hdist ↦ ?_⟩
    rw [dist_eq_norm] at hdist ⊢
    calc
      ‖x t₂ - x t₁‖ ≤ max B 0 * ‖t₂ - t₁‖ := hx_lip t₁ ht₁ t₂ ht₂
      _ ≤ M * ‖t₂ - t₁‖ := by
          have : max B 0 ≤ M := by linarith
          nlinarith [norm_nonneg (t₂ - t₁)]
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hdist hM_pos
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'
  have hphi_uc : UniformContinuousOn (fun y : E ↦ N (gradient f y) ^ 2) K :=
    hK_comp.uniformContinuousOn_of_continuous
      ((hN_cont.comp hgrad_cont).pow 2).continuousOn
  have hsq_uc : UniformContinuousOn (fun t ↦ N (gradient f (x t)) ^ 2) (Set.Ici (0 : ℝ)) :=
    hphi_uc.comp hx_uc hxK
  have htend_sq : Tendsto (fun t ↦ N (gradient f (x t)) ^ 2) atTop (𝓝 0) :=
    ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn hint_sq hsq_uc
  have htend_norm : Tendsto (fun t ↦ N (gradient f (x t))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at htend_sq ⊢
    intro ε hε
    obtain ⟨T, hT⟩ := htend_sq (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨T, fun t ht ↦ ?_⟩
    have h0 : 0 ≤ N (gradient f (x t)) := apply_nonneg N _
    have hlt : N (gradient f (x t)) ^ 2 < ε ^ 2 := by
      have hdist := hT t ht
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg (N (gradient f (x t))))] at hdist
      exact hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    nlinarith
  exact ⟨hL, htend_norm⟩

/-- Bounded-trajectory stationarity in limit-superior form: under the hypotheses of
`IsGradientFlowSol.bounded_tendsto_zero`, $f(x(t))$ converges to a finite limit,
$t \mapsto N(\nabla f(x(t)))$ is bounded above near $+\infty$, and
$\limsup_{t \to +\infty} N(\nabla f(x(t))) = 0$. -/
theorem IsGradientFlowSol.bounded_converges [FiniteDimensional ℝ E] (hf : ContDiff ℝ 1 f)
    (hx : IsGradientFlowSol f x) (hbdd : Bornology.IsBounded (x '' Set.Ici (0 : ℝ)))
    {N : Seminorm ℝ E} (hN : N.IsDefinite) :
    (∃ L : ℝ, Tendsto (fun t ↦ f (x t)) atTop (𝓝 L)) ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun t ↦ N (gradient f (x t))) ∧
      Filter.limsup (fun t ↦ N (gradient f (x t))) Filter.atTop = 0 := by
  obtain ⟨hL, htend⟩ := hx.bounded_tendsto_zero hf hbdd hN
  exact ⟨hL, htend.isBoundedUnder_le, htend.limsup_eq⟩

/-- Non-degenerate exponential-decay witness on `ℝ`: the quadratic potential
`f(u) = (1 / 2) * u ^ 2` admits the non-constant `C¹` gradient flow solution `x(t) = exp (-t)` on
`[0, ∞)` jointly satisfying every hypothesis of `IsGradientFlowSol.converges`,
`IsGradientFlowSol.bounded_tendsto_zero`, and `IsGradientFlowSol.bounded_converges` with
`x 0 = 1`, `gradient f (x 0) ≠ 0`, `x t ≠ 0` for all `t`, and
`normSeminorm ℝ ℝ (gradient f (x t)) → 0` as `t → +∞`. -/
theorem exists_isGradientFlowSol_exp_decay :
    ∃ (f : ℝ → ℝ) (x : ℝ → ℝ),
      (∀ u : ℝ, f u = (1 / 2 : ℝ) * u ^ 2) ∧
        (∀ t : ℝ, x t = Real.exp (-t)) ∧
        ContDiff ℝ 1 f ∧
        (normSeminorm ℝ ℝ).IsDefinite ∧
        Bornology.IsBounded (x '' Set.Ici (0 : ℝ)) ∧
        BddBelow ((fun t ↦ f (x t)) '' Set.Ici (0 : ℝ)) ∧
        IsGradientFlowSol f x ∧
        x 0 = 1 ∧
        gradient f (x 0) ≠ 0 ∧
        (∀ t : ℝ, x t ≠ 0) ∧
        Tendsto (fun t ↦ normSeminorm ℝ ℝ (gradient f (x t))) atTop (𝓝 0) := by
  let f : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * u ^ 2
  let x : ℝ → ℝ := fun t ↦ Real.exp (-t)
  have hgrad : ∀ u : ℝ, gradient f u = u := by
    intro u
    have hd : HasDerivAt f u u := by
      have hd0 := ((hasDerivAt_id u).mul (hasDerivAt_id u)).const_mul (1 / 2 : ℝ)
      convert hd0 using 1
      · ext v; simp [f, sq]
      · simp only [id_eq]; ring
    rw [gradient_eq_deriv, hd.deriv]
    simp
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (-Real.exp (-t)) t := by
    intro t
    convert (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t) using 1
    · rfl
    · ring
  have hx_cd : ContDiff ℝ 1 x := Real.contDiff_exp.comp contDiff_neg
  have hf_cd : ContDiff ℝ 1 f := by dsimp [f]; fun_prop
  have hx_bdd : Bornology.IsBounded (x '' Set.Ici (0 : ℝ)) := by
    refine (Metric.isBounded_Icc (0 : ℝ) 1).subset ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨(Real.exp_pos (-t)).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
  have hbdd_below : BddBelow ((fun t ↦ f (x t)) '' Set.Ici (0 : ℝ)) :=
    ⟨0, by rintro _ ⟨t, _, rfl⟩; dsimp [f]; positivity⟩
  have hsol : IsGradientFlowSol f x := by
    refine ⟨hx_cd.contDiffOn, fun t ht ↦ ?_⟩
    rw [hgrad, (hx_deriv t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)]
  have hgrad0 : gradient f (x 0) ≠ 0 := by
    rw [hgrad]; simp [x]
  have hgrad_lim : Tendsto (fun t ↦ normSeminorm ℝ ℝ (gradient f (x t))) atTop (𝓝 0) := by
    have hgrad_exp : ∀ t : ℝ, normSeminorm ℝ ℝ (gradient f (x t)) = Real.exp (-t) := fun t ↦ by
      rw [hgrad, coe_normSeminorm]
      simp [x, Real.norm_of_nonneg (Real.exp_pos _).le]
    simpa only [hgrad_exp] using ODE.barbalatSplit_exp_witness.2
  exact ⟨f, x, fun _ ↦ rfl, fun _ ↦ rfl, hf_cd, Seminorm.isDefinite_normSeminorm ℝ ℝ, hx_bdd,
    hbdd_below, hsol, by simp [x], hgrad0, fun t ↦ Real.exp_ne_zero (-t), hgrad_lim⟩

end

end

end Optimization
