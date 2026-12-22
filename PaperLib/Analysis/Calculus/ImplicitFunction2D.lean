/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Order.LocalExtr
public import TauCeti.Analysis.Calculus.ImplicitFunction.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Planar $C^1$ Implicit Function Theorem and Constrained Local Multiplier

This module specializes the Banach-space implicit function theorem from
`TauCeti.Analysis.Calculus.ImplicitFunctionTheorem` to planar $C^1$ equations $F(x, y) = 0$ on
open subsets $U \subseteq \mathbb{R} \times \mathbb{R}$ (Rudin, *Principles of Mathematical
Analysis*, Theorem 9.28), providing rectangular neighborhood existence, local uniqueness, implicit
differentiation, a first-order multiplier condition for constrained planar extrema, and concrete
circle/cusp witnesses.

## Main declarations

* `ContDiff.exists_implicitFunction_r2_at`: planar $C^1$ implicit function theorem around an
  arbitrary regular point $(x_0, y_0) \in U$ with $F(x_0, y_0) = 0$ and
  $\partial_y F(x_0, y_0) \neq 0$, yielding open intervals $(x_0 - \varepsilon, x_0 + \varepsilon)$
  and $(y_0 - \delta, y_0 + \delta)$ and a $C^1$ implicit curve $\eta$ satisfying
  $F(x, \eta(x)) = 0$, uniqueness in $(y_0 - \delta, y_0 + \delta)$, nonvanishing
  $\partial_y F(x, \eta(x))$, and
  $\eta'(x) = -\partial_x F(x, \eta(x)) / \partial_y F(x, \eta(x))$.
* `ContDiff.exists_implicitFunction_r2`: specialization of `ContDiff.exists_implicitFunction_r2_at`
  at the origin $(0, 0)$.
* `ContDiff.exists_local_multiplier_r2`, `ContDiff.exists_local_multiplier_r2_of_min`,
  `ContDiff.exists_local_multiplier_r2_of_max`: first-order necessary multiplier condition
  $\partial_x f(x_0, y_0)\,\partial_y F(x_0, y_0) -
  \partial_y f(x_0, y_0)\,\partial_x F(x_0, y_0) = 0$ at a constrained local extremum on
  $\{p \in U \mid F(p) = 0\}$.
* `ContDiff.exists_implicitFunction_circle_witness`: explicit upper-semicircle witness
  $\eta(x) = \sqrt{1 - x^2}$ for $F(x, y) = x^2 + y^2 - 1$ at $(0, 1)$.
* `ContDiff.exists_local_multiplier_circle_witness`,
  `ContDiff.not_exists_implicitFunction_cusp_witness`: constrained circle extremum witness and
  singular-derivative cusp counterexample $F(x, y) = y^2 - x$ at $(0, 0)$.

## References

* Jinghua Deng, Jianfeng Hou, *Fixed-density profiles for the semi-induced 4-vertex star*,
  arXiv:2606.23351 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace ContDiff

noncomputable section

open Filter Metric Set Topology

/-! ### 1. Private Helpers for Real Linear Maps and Open Intervals -/

private lemma clm_real_isInvertible_of_apply_one_ne_zero
    {L : ℝ →L[ℝ] ℝ} (h : L 1 ≠ 0) : L.IsInvertible := by
  have hLx : ∀ t : ℝ, L t = t * L 1 := fun t ↦ by
    simpa [smul_eq_mul] using L.map_smul t (1 : ℝ)
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
  · refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [hLx ((L 1)⁻¹ * x), mul_comm ((L 1)⁻¹ * x), mul_inv_cancel_left₀ h]
  · refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [hLx x, mul_comm x, inv_mul_cancel_left₀ h]

private lemma real_ball_eq_Ioo (c r : ℝ) : Metric.ball c r = Set.Ioo (c - r) (c + r) := by
  ext x
  simp only [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff, Set.mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-! ### 2. Planar C¹ Implicit Function Theorems -/

/-- Planar $C^1$ implicit function theorem around an arbitrary point $(x_0, y_0) \in U$:
if $F : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is $C^1$ on an open set $U$ containing
$(x_0, y_0)$, satisfies $F(x_0, y_0) = 0$, and has nonvanishing vertical partial derivative
$\partial_y F(x_0, y_0) \neq 0$, then there exist $\varepsilon, \delta > 0$ and a function
$\eta : \mathbb{R} \to \mathbb{R}$ such that $(x_0 - \varepsilon, x_0 + \varepsilon) \times
(y_0 - \delta, y_0 + \delta) \subseteq U$, $\eta$ is $C^1$ on $(x_0 - \varepsilon,
x_0 + \varepsilon)$ with $\eta(x_0) = y_0$, $\eta(x) \in (y_0 - \delta, y_0 + \delta)$ is the
unique root of $F(x, y) = 0$ in $(y_0 - \delta, y_0 + \delta)$ for each $x$, and
$\partial_y F(x, \eta(x)) \neq 0$ with
$\eta'(x) = -\partial_x F(x, \eta(x)) / \partial_y F(x, \eta(x))$. -/
theorem exists_implicitFunction_r2_at
    {U : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ} {x₀ y₀ : ℝ}
    (hU : IsOpen U) (h0 : (x₀, y₀) ∈ U)
    (hF : ContDiffOn ℝ 1 F U)
    (hF0 : F (x₀, y₀) = 0)
    (hFy : deriv (fun y ↦ F (x₀, y)) y₀ ≠ 0) :
    ∃ (ε δ : ℝ) (η : ℝ → ℝ),
      0 < ε ∧ 0 < δ ∧
      Set.Ioo (x₀ - ε) (x₀ + ε) ×ˢ Set.Ioo (y₀ - δ) (y₀ + δ) ⊆ U ∧
      ContDiffOn ℝ 1 η (Set.Ioo (x₀ - ε) (x₀ + ε)) ∧
      η x₀ = y₀ ∧
      (∀ x ∈ Set.Ioo (x₀ - ε) (x₀ + ε),
        η x ∈ Set.Ioo (y₀ - δ) (y₀ + δ) ∧ F (x, η x) = 0) ∧
      (∀ x ∈ Set.Ioo (x₀ - ε) (x₀ + ε),
        ∀ y ∈ Set.Ioo (y₀ - δ) (y₀ + δ), F (x, y) = 0 → y = η x) ∧
      (∀ x ∈ Set.Ioo (x₀ - ε) (x₀ + ε),
        deriv (fun y ↦ F (x, y)) (η x) ≠ 0 ∧
        deriv η x =
          - deriv (fun t ↦ F (t, η x)) x / deriv (fun y ↦ F (x, y)) (η x)) := by
  have hFu : ContDiffAt ℝ 1 F (x₀, y₀) := hF.contDiffAt (hU.mem_nhds h0)
  have hF_diff : DifferentiableAt ℝ F (x₀, y₀) := hFu.differentiableAt one_ne_zero
  let L : ℝ →L[ℝ] ℝ := fderiv ℝ F (x₀, y₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have hLy : HasFDerivAt (fun y ↦ F (x₀, y)) L y₀ :=
    hF_diff.hasFDerivAt.comp y₀ (hasFDerivAt_prodMk_right x₀ y₀)
  have hL1 : L 1 ≠ 0 := by
    rw [← hLy.hasDerivAt.deriv]
    exact hFy
  have hi : L.IsInvertible := clm_real_isInvertible_of_apply_one_ne_zero hL1
  obtain ⟨V, hV_open, hx₀V, hη_cont⟩ :=
    hF.exists_isOpen_contDiffOn_implicitFunction hU h0 one_ne_zero hi
  set η : ℝ → ℝ := hFu.implicitFunction one_ne_zero hi
  have hη0 : η x₀ = y₀ := hFu.implicitFunction_apply_self one_ne_zero hi
  have hη_iff : ∀ᶠ v in 𝓝 (x₀, y₀), F v = F (x₀, y₀) ↔ η v.1 = v.2 :=
    hFu.eventually_apply_eq_iff_implicitFunction one_ne_zero hi
  have hη_contAt : ContinuousAt η x₀ :=
    (hFu.contDiffAt_implicitFunction one_ne_zero hi).continuousAt
  let W : Set (ℝ × ℝ) := U ∩ {v : ℝ × ℝ | F v = F (x₀, y₀) ↔ η v.1 = v.2}
  have hW_nhds : W ∈ 𝓝 x₀ ×ˢ 𝓝 y₀ := by
    rw [← nhds_prod_eq]
    exact inter_mem (hU.mem_nhds h0) hη_iff
  obtain ⟨s₁, hs₁, s₂, hs₂, hs₁₂⟩ := mem_prod_iff.1 hW_nhds
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.1 hs₂
  rw [real_ball_eq_Ioo] at hδ_sub
  have hF_fderiv_cont : ContinuousOn (fderiv ℝ F) U :=
    hF.continuousOn_fderiv_of_isOpen hU le_rfl
  have hF_fderiv_at : ContinuousAt (fderiv ℝ F) (x₀, y₀) :=
    hF_fderiv_cont.continuousAt (hU.mem_nhds h0)
  let g : ℝ → ℝ := fun x ↦ fderiv ℝ F (x, η x) (0, 1)
  have hcomp_cont : ContinuousAt (fun x ↦ fderiv ℝ F (x, η x)) x₀ :=
    hF_fderiv_at.comp_of_eq (continuousAt_id.prodMk hη_contAt) (Prod.ext rfl hη0)
  have hg_cont : ContinuousAt g x₀ :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.continuousAt.comp hcomp_cont
  have hg_ne0 : g x₀ ≠ 0 := by
    simpa [g, hη0, L] using hL1
  have hg_nhds : {x : ℝ | g x ≠ 0} ∈ 𝓝 x₀ :=
    hg_cont.preimage_mem_nhds (isOpen_ne.mem_nhds hg_ne0)
  have hy₀_mem : η x₀ ∈ Set.Ioo (y₀ - δ) (y₀ + δ) := by
    rw [hη0]
    exact ⟨by linarith, by linarith⟩
  have hη_nhds : η ⁻¹' Set.Ioo (y₀ - δ) (y₀ + δ) ∈ 𝓝 x₀ :=
    hη_contAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hy₀_mem)
  have hx₀_nhds :
      s₁ ∩ V ∩ (η ⁻¹' Set.Ioo (y₀ - δ) (y₀ + δ)) ∩ {x : ℝ | g x ≠ 0} ∈ 𝓝 x₀ :=
    Filter.inter_mem
      (Filter.inter_mem (Filter.inter_mem hs₁ (hV_open.mem_nhds hx₀V)) hη_nhds) hg_nhds
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.1 hx₀_nhds
  rw [real_ball_eq_Ioo] at hε_sub
  have hrect : Set.Ioo (x₀ - ε) (x₀ + ε) ×ˢ Set.Ioo (y₀ - δ) (y₀ + δ) ⊆ U := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact (hs₁₂ (mk_mem_prod (hε_sub hx).1.1.1 (hδ_sub hy))).1
  have hη_sol : ∀ x ∈ Set.Ioo (x₀ - ε) (x₀ + ε),
      η x ∈ Set.Ioo (y₀ - δ) (y₀ + δ) ∧ F (x, η x) = 0 := by
    intro x hx
    have hη_mem : η x ∈ Set.Ioo (y₀ - δ) (y₀ + δ) := (hε_sub hx).1.2
    have hW_mem := hs₁₂ (mk_mem_prod (hε_sub hx).1.1.1 (hδ_sub hη_mem))
    refine ⟨hη_mem, ?_⟩
    rw [← hF0]
    exact hW_mem.2.2 rfl
  refine ⟨ε, δ, η, hε_pos, hδ_pos, hrect,
    hη_cont.mono (fun x hx ↦ (hε_sub hx).1.1.2), hη0, hη_sol, ?_, ?_⟩
  · intro x hx y hy hFxy
    have hW_mem := hs₁₂ (mk_mem_prod (hε_sub hx).1.1.1 (hδ_sub hy))
    rw [← hF0] at hFxy
    exact (hW_mem.2.1 hFxy).symm
  · intro x hx
    have hxηU : (x, η x) ∈ U := hrect (mk_mem_prod hx (hη_sol x hx).1)
    have hFx_diff : DifferentiableAt ℝ F (x, η x) :=
      (hF.contDiffAt (hU.mem_nhds hxηU)).differentiableAt one_ne_zero
    set A := fderiv ℝ F (x, η x)
    have hAy : HasFDerivAt (fun y ↦ F (x, y)) (A ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) (η x) :=
      hFx_diff.hasFDerivAt.comp (η x) (hasFDerivAt_prodMk_right x (η x))
    have hderiv_y : deriv (fun y ↦ F (x, y)) (η x) = g x := by
      simpa [g, A] using hAy.hasDerivAt.deriv
    have hne_y : deriv (fun y ↦ F (x, y)) (η x) ≠ 0 := by
      rw [hderiv_y]
      exact (hε_sub hx).2
    have hAx : HasFDerivAt (fun t ↦ F (t, η x)) (A ∘L ContinuousLinearMap.inl ℝ ℝ ℝ) x :=
      hFx_diff.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x (η x))
    have hderiv_x : deriv (fun t ↦ F (t, η x)) x = A (1, 0) := by
      simpa [A] using hAx.hasDerivAt.deriv
    have hη_diff : DifferentiableAt ℝ η x :=
      (hη_cont.contDiffAt (hV_open.mem_nhds (hε_sub hx).1.1.2)).differentiableAt one_ne_zero
    have hcomp_deriv : HasDerivAt (fun t ↦ F (t, η t)) (A (1, deriv η x)) x :=
      hFx_diff.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk hη_diff.hasDerivAt)
    have hcomp_zero : HasDerivAt (fun t ↦ F (t, η t)) 0 x := by
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      exact (hη_sol t ht).2
    have hA_eq : A (1, deriv η x) = 0 := HasDerivAt.unique hcomp_deriv hcomp_zero
    have hsplit : ((1 : ℝ), deriv η x) = (1, 0) + deriv η x • (0, 1) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul] at hA_eq
    have hlin : deriv (fun t ↦ F (t, η x)) x +
        deriv η x * deriv (fun y ↦ F (x, y)) (η x) = 0 := by
      simpa [hderiv_x, hderiv_y, g, A] using hA_eq
    have hneg : deriv η x * deriv (fun y ↦ F (x, y)) (η x) =
        - deriv (fun t ↦ F (t, η x)) x := eq_neg_of_add_eq_zero_right hlin
    refine ⟨hne_y, ?_⟩
    calc deriv η x
        = (deriv η x * deriv (fun y ↦ F (x, y)) (η x)) /
            deriv (fun y ↦ F (x, y)) (η x) := (mul_div_cancel_right₀ _ hne_y).symm
      _ = - deriv (fun t ↦ F (t, η x)) x /
            deriv (fun y ↦ F (x, y)) (η x) := by
          rw [hneg]

/-- Planar $C^1$ implicit function theorem at the origin $(0, 0)$:
if $F : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is $C^1$ on an open set $U$ containing
$(0, 0)$, satisfies $F(0, 0) = 0$, and has $\partial_y F(0, 0) \neq 0$, then there exist
$\varepsilon, \delta > 0$ and a $C^1$ function $\eta$ on $(-\varepsilon, \varepsilon)$ with
$\eta(0) = 0$ solving $F(x, \eta(x)) = 0$ uniquely in $(-\delta, \delta)$ and satisfying
$\eta'(x) = -\partial_x F(x, \eta(x)) / \partial_y F(x, \eta(x))$. -/
theorem exists_implicitFunction_r2
    {U : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (h0 : (0, 0) ∈ U)
    (hF : ContDiffOn ℝ 1 F U)
    (hF0 : F (0, 0) = 0)
    (hFy : deriv (fun y ↦ F (0, y)) 0 ≠ 0) :
    ∃ (ε δ : ℝ) (η : ℝ → ℝ),
      0 < ε ∧ 0 < δ ∧
      Set.Ioo (-ε) ε ×ˢ Set.Ioo (-δ) δ ⊆ U ∧
      ContDiffOn ℝ 1 η (Set.Ioo (-ε) ε) ∧
      η 0 = 0 ∧
      (∀ x ∈ Set.Ioo (-ε) ε, η x ∈ Set.Ioo (-δ) δ ∧ F (x, η x) = 0) ∧
      (∀ x ∈ Set.Ioo (-ε) ε, ∀ y ∈ Set.Ioo (-δ) δ, F (x, y) = 0 → y = η x) ∧
      (∀ x ∈ Set.Ioo (-ε) ε,
        deriv (fun y ↦ F (x, y)) (η x) ≠ 0 ∧
        deriv η x =
          - deriv (fun t ↦ F (t, η x)) x / deriv (fun y ↦ F (x, y)) (η x)) := by
  simpa only [zero_sub, zero_add] using
    exists_implicitFunction_r2_at hU h0 hF hF0 hFy

/-! ### 3. Constrained Local Extremum Multiplier on R × R -/

/-- First-order necessary multiplier condition for a constrained local extremum in the plane:
if $(x_0, y_0) \in U$ is a local extremum of `obj` restricted to $\{p \in U \mid F(p) = 0\}$
where both `obj` and `F` are $C^1$ on the open set $U$, $F(x_0, y_0) = 0$, and
$\partial_y F(x_0, y_0) \neq 0$, then the $2 \times 2$ Jacobian determinant vanishes:
$\partial_x \mathrm{obj}(x_0, y_0)\,\partial_y F(x_0, y_0) -
\partial_y \mathrm{obj}(x_0, y_0)\,\partial_x F(x_0, y_0) = 0$. -/
theorem exists_local_multiplier_r2
    {U : Set (ℝ × ℝ)} {obj F : ℝ × ℝ → ℝ} {x₀ y₀ : ℝ}
    (hU : IsOpen U) (h0 : (x₀, y₀) ∈ U)
    (hobj : ContDiffOn ℝ 1 obj U)
    (hF : ContDiffOn ℝ 1 F U)
    (hF0 : F (x₀, y₀) = 0)
    (hFy : deriv (fun y ↦ F (x₀, y)) y₀ ≠ 0)
    (hextr : IsLocalExtrOn obj {p ∈ U | F p = 0} (x₀, y₀)) :
    deriv (fun t ↦ obj (t, y₀)) x₀ * deriv (fun y ↦ F (x₀, y)) y₀ -
      deriv (fun y ↦ obj (x₀, y)) y₀ * deriv (fun t ↦ F (t, y₀)) x₀ = 0 := by
  obtain ⟨ε, δ, η, hε, _, hrect, hη_cont, hη0, hη_sol, _, hη_deriv⟩ :=
    exists_implicitFunction_r2_at hU h0 hF hF0 hFy
  let I : Set ℝ := Set.Ioo (x₀ - ε) (x₀ + ε)
  have hx₀I : x₀ ∈ I := ⟨by linarith, by linarith⟩
  let γ : ℝ → ℝ × ℝ := fun t ↦ (t, η t)
  have hsub : I ⊆ γ ⁻¹' {p ∈ U | F p = 0} := fun t ht ↦
    ⟨hrect (mk_mem_prod ht (hη_sol t ht).1), (hη_sol t ht).2⟩
  have hγ_cont : ContinuousOn γ I :=
    continuousOn_id.prodMk hη_cont.continuousOn
  have hextr_γ : IsLocalExtrOn (obj ∘ γ) I x₀ := by
    refine IsLocalExtrOn.comp_continuousOn γ ?_ hsub hγ_cont hx₀I
    simpa [γ, hη0] using hextr
  have hextr_x₀ : IsLocalExtr (obj ∘ γ) x₀ :=
    hextr_γ.isLocalExtr (isOpen_Ioo.mem_nhds hx₀I)
  have hη_diff : DifferentiableAt ℝ η x₀ :=
    (hη_cont.contDiffAt (isOpen_Ioo.mem_nhds hx₀I)).differentiableAt one_ne_zero
  have hobj_diff : DifferentiableAt ℝ obj (x₀, y₀) :=
    (hobj.contDiffAt (hU.mem_nhds h0)).differentiableAt one_ne_zero
  set B := fderiv ℝ obj (x₀, y₀)
  have hB : HasFDerivAt obj B (γ x₀) := by
    simpa [γ, hη0] using hobj_diff.hasFDerivAt
  have hcomp_deriv : HasDerivAt (obj ∘ γ) (B (1, deriv η x₀)) x₀ :=
    hB.comp_hasDerivAt x₀ ((hasDerivAt_id x₀).prodMk hη_diff.hasDerivAt)
  have hB_eq : B (1, deriv η x₀) = 0 := hextr_x₀.hasDerivAt_eq_zero hcomp_deriv
  have hBx : deriv (fun t ↦ obj (t, y₀)) x₀ = B (1, 0) := by
    have := (hobj_diff.hasFDerivAt.comp x₀ (hasFDerivAt_prodMk_left x₀ y₀)).hasDerivAt.deriv
    simpa [B, Function.comp_def] using this
  have hBy : deriv (fun y ↦ obj (x₀, y)) y₀ = B (0, 1) := by
    have := (hobj_diff.hasFDerivAt.comp y₀ (hasFDerivAt_prodMk_right x₀ y₀)).hasDerivAt.deriv
    simpa [B, Function.comp_def] using this
  have hsplit : ((1 : ℝ), deriv η x₀) = (1, 0) + deriv η x₀ • (0, 1) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, smul_eq_mul, ← hBx, ← hBy] at hB_eq
  have hη'_eq : deriv η x₀ =
      - deriv (fun t ↦ F (t, y₀)) x₀ / deriv (fun y ↦ F (x₀, y)) y₀ := by
    simpa [hη0] using (hη_deriv x₀ hx₀I).2
  rw [hη'_eq] at hB_eq
  field_simp at hB_eq
  linarith

/-- Specialization of `exists_local_multiplier_r2` for a constrained local minimum. -/
theorem exists_local_multiplier_r2_of_min
    {U : Set (ℝ × ℝ)} {obj F : ℝ × ℝ → ℝ} {x₀ y₀ : ℝ}
    (hU : IsOpen U) (h0 : (x₀, y₀) ∈ U)
    (hobj : ContDiffOn ℝ 1 obj U)
    (hF : ContDiffOn ℝ 1 F U)
    (hF0 : F (x₀, y₀) = 0)
    (hFy : deriv (fun y ↦ F (x₀, y)) y₀ ≠ 0)
    (hmin : IsLocalMinOn obj {p ∈ U | F p = 0} (x₀, y₀)) :
    deriv (fun t ↦ obj (t, y₀)) x₀ * deriv (fun y ↦ F (x₀, y)) y₀ -
      deriv (fun y ↦ obj (x₀, y)) y₀ * deriv (fun t ↦ F (t, y₀)) x₀ = 0 :=
  exists_local_multiplier_r2 hU h0 hobj hF hF0 hFy hmin.isExtrFilter

/-- Specialization of `exists_local_multiplier_r2` for a constrained local maximum. -/
theorem exists_local_multiplier_r2_of_max
    {U : Set (ℝ × ℝ)} {obj F : ℝ × ℝ → ℝ} {x₀ y₀ : ℝ}
    (hU : IsOpen U) (h0 : (x₀, y₀) ∈ U)
    (hobj : ContDiffOn ℝ 1 obj U)
    (hF : ContDiffOn ℝ 1 F U)
    (hF0 : F (x₀, y₀) = 0)
    (hFy : deriv (fun y ↦ F (x₀, y)) y₀ ≠ 0)
    (hmax : IsLocalMaxOn obj {p ∈ U | F p = 0} (x₀, y₀)) :
    deriv (fun t ↦ obj (t, y₀)) x₀ * deriv (fun y ↦ F (x₀, y)) y₀ -
      deriv (fun y ↦ obj (x₀, y)) y₀ * deriv (fun t ↦ F (t, y₀)) x₀ = 0 :=
  exists_local_multiplier_r2 hU h0 hobj hF hF0 hFy hmax.isExtrFilter

/-! ### 4. Concrete Circle and Cusp Witnesses -/

/-- Concrete unit-circle witness for `exists_implicitFunction_r2_at`:
for $F(x, y) = x^2 + y^2 - 1$ at $(0, 1)$, there exist $\varepsilon, \delta > 0$ and a $C^1$
implicit curve $\eta$ on $(-\varepsilon, \varepsilon)$ with $\eta(0) = 1$,
$\eta(x) = \sqrt{1 - x^2}$, and $\eta'(x) = -x / \eta(x)$. -/
theorem exists_implicitFunction_circle_witness :
    ∃ (ε δ : ℝ) (η : ℝ → ℝ),
      0 < ε ∧ 0 < δ ∧
      ContDiffOn ℝ 1 η (Set.Ioo (-ε) ε) ∧
      η 0 = 1 ∧
      (∀ x ∈ Set.Ioo (-ε) ε,
        η x ∈ Set.Ioo (1 - δ) (1 + δ) ∧
        x ^ 2 + η x ^ 2 - 1 = 0 ∧
        η x = √(1 - x ^ 2) ∧
        deriv η x = -x / η x) := by
  let F : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 + p.2 ^ 2 - 1
  have hF : ContDiffOn ℝ 1 F Set.univ := by fun_prop
  have hF0 : F (0, 1) = 0 := by norm_num [F]
  have hFy : deriv (fun y ↦ F (0, y)) 1 ≠ 0 := by
    have hy : HasDerivAt (fun y ↦ F (0, y)) 2 1 := by
      have h := ((hasDerivAt_pow 2 (1 : ℝ)).const_add ((0 : ℝ) ^ 2)).sub_const 1
      simpa [F] using h
    rw [hy.deriv]
    norm_num
  obtain ⟨ε₀, δ, η, hε₀, hδ, -, hη_cont, hη0, hη_sol, -, hη_deriv⟩ :=
    exists_implicitFunction_r2_at isOpen_univ (Set.mem_univ (0, 1)) hF hF0 hFy
  rw [zero_sub, zero_add] at hη_cont hη_sol hη_deriv
  have hη_contAt : ContinuousAt η 0 :=
    hη_cont.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  have hpos_nhds : {x : ℝ | 0 < η x} ∈ 𝓝 (0 : ℝ) :=
    hη_contAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by linarith [hη0] : 0 < η 0))
  obtain ⟨ε₁, hε₁, hε₁_sub⟩ := Metric.mem_nhds_iff.1 hpos_nhds
  rw [real_ball_eq_Ioo, zero_sub, zero_add] at hε₁_sub
  let ε : ℝ := min ε₀ ε₁
  have hε : 0 < ε := lt_min hε₀ hε₁
  have hsub₀ : Set.Ioo (-ε) ε ⊆ Set.Ioo (-ε₀) ε₀ := fun x hx ↦
    ⟨by linarith [hx.1, min_le_left ε₀ ε₁], by linarith [hx.2, min_le_left ε₀ ε₁]⟩
  refine ⟨ε, δ, η, hε, hδ, hη_cont.mono hsub₀, hη0, fun x hx ↦ ?_⟩
  have hx₀ := hsub₀ hx
  have hx₁ : x ∈ Set.Ioo (-ε₁) ε₁ :=
    ⟨by linarith [hx.1, min_le_right ε₀ ε₁], by linarith [hx.2, min_le_right ε₀ ε₁]⟩
  have hη_pos : 0 < η x := hε₁_sub hx₁
  have hcirc : x ^ 2 + η x ^ 2 - 1 = 0 := (hη_sol x hx₀).2
  have hsqrt : η x = √(1 - x ^ 2) := by
    have hsq : 1 - x ^ 2 = η x ^ 2 := by linarith [hcirc]
    rw [hsq, Real.sqrt_sq hη_pos.le]
  have hderiv_x : deriv (fun t ↦ F (t, η x)) x = 2 * x := by
    have hx_d : HasDerivAt (fun t : ℝ ↦ t ^ 2 + η x ^ 2 - 1) (2 * x) x := by
      have h := ((hasDerivAt_pow 2 x).add_const (η x ^ 2)).sub_const 1
      simpa using h
    exact hx_d.deriv
  have hderiv_y : deriv (fun y ↦ F (x, y)) (η x) = 2 * η x := by
    have hy_d : HasDerivAt (fun y : ℝ ↦ x ^ 2 + y ^ 2 - 1) (2 * η x) (η x) := by
      have h := ((hasDerivAt_pow 2 (η x)).const_add (x ^ 2)).sub_const 1
      simpa using h
    exact hy_d.deriv
  have hη' : deriv η x = -x / η x := by
    rw [(hη_deriv x hx₀).2, hderiv_x, hderiv_y]
    have hη_ne : η x ≠ 0 := hη_pos.ne'
    field_simp
  exact ⟨(hη_sol x hx₀).1, hcirc, hsqrt, hη'⟩

/-- Concrete constrained-extremum witness for `exists_local_multiplier_r2`:
the point $(1 / \sqrt{2}, 1 / \sqrt{2})$ is a constrained local maximum of $x + y$ on the
unit circle $x^2 + y^2 - 1 = 0$, and `exists_local_multiplier_r2` yields the vanishing
multiplier determinant at $(1 / \sqrt{2}, 1 / \sqrt{2})$. -/
theorem exists_local_multiplier_circle_witness :
    IsLocalMaxOn (fun p : ℝ × ℝ ↦ p.1 + p.2)
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 - 1 = 0} (1 / √2, 1 / √2) ∧
    deriv (fun t ↦ t + 1 / √2) (1 / √2) *
        deriv (fun y ↦ (1 / √2) ^ 2 + y ^ 2 - 1) (1 / √2) -
      deriv (fun y ↦ 1 / √2 + y) (1 / √2) *
        deriv (fun t ↦ t ^ 2 + (1 / √2) ^ 2 - 1) (1 / √2) = 0 := by
  let obj : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
  let F : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 + p.2 ^ 2 - 1
  let c : ℝ := 1 / √2
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hs2_pos : 0 < √2 := Real.sqrt_pos.2 h2
  have hs2_sq : √2 ^ 2 = 2 := Real.sq_sqrt h2.le
  have hmax_on : IsMaxOn obj {p : ℝ × ℝ | F p = 0} (c, c) := by
    intro p hp
    have hp_sum : p.1 ^ 2 + p.2 ^ 2 = 1 := sub_eq_zero.1 hp
    have hsq_le : (p.1 + p.2) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (p.1 - p.2)]
    have hle_sqrt : p.1 + p.2 ≤ √2 := by
      calc p.1 + p.2 ≤ √((p.1 + p.2) ^ 2) := Real.le_sqrt_of_sq_le le_rfl
        _ ≤ √2 := Real.sqrt_le_sqrt hsq_le
    have hcc : c + c = √2 := by
      dsimp [c]
      field_simp
      linarith [hs2_sq]
    simpa [obj, hcc] using hle_sqrt
  have hlocal_max : IsLocalMaxOn obj {p : ℝ × ℝ | F p = 0} (c, c) :=
    hmax_on.isLocalMaxOn
  refine ⟨hlocal_max, ?_⟩
  have hobj : ContDiffOn ℝ 1 obj Set.univ := by fun_prop
  have hF : ContDiffOn ℝ 1 F Set.univ := by fun_prop
  have hcirc : F (c, c) = 0 := by
    dsimp [F, c]
    field_simp
    linarith [hs2_sq]
  have hc_ne : c ≠ 0 := div_ne_zero one_ne_zero hs2_pos.ne'
  have hFy : deriv (fun y ↦ F (c, y)) c ≠ 0 := by
    have hy_d : HasDerivAt (fun y ↦ F (c, y)) (2 * c) c := by
      have h := ((hasDerivAt_pow 2 c).const_add (c ^ 2)).sub_const 1
      simpa [F] using h
    rw [hy_d.deriv]
    exact mul_ne_zero two_ne_zero hc_ne
  exact exists_local_multiplier_r2 isOpen_univ (Set.mem_univ (c, c)) hobj hF hcirc hFy
    (Or.inr (hlocal_max.mono fun _ hp ↦ hp.2))

/-- Sharpness counterexample for nonvanishing $\partial_y F(0, 0)$:
for $F(x, y) = y^2 - x$, we have $F(0, 0) = 0$ and $\partial_y F(0, 0) = 0$, and there exists
no $\varepsilon > 0$ and function $\eta : \mathbb{R} \to \mathbb{R}$ satisfying
$\eta(x)^2 - x = 0$ for all $x \in (-\varepsilon, \varepsilon)$. -/
theorem not_exists_implicitFunction_cusp_witness :
    ¬ ∃ (ε : ℝ) (η : ℝ → ℝ),
      0 < ε ∧ ∀ x ∈ Set.Ioo (-ε) ε, η x ^ 2 - x = 0 := by
  rintro ⟨ε, η, hε, hsol⟩
  have hmem : -(ε / 2) ∈ Set.Ioo (-ε) ε := ⟨by linarith, by linarith⟩
  have hsq : η (-(ε / 2)) ^ 2 = -(ε / 2) := sub_eq_zero.1 (hsol (-(ε / 2)) hmem)
  nlinarith [sq_nonneg (η (-(ε / 2)))]

end

end ContDiff

end
