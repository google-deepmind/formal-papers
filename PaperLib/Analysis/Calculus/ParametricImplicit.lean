/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Continuous-Parameter Implicit Function Theorem on Banach Spaces

This module formalizes the continuous-parameter implicit function theorem (Krantz–Parks,
*The Implicit Function Theorem*, Theorem 3.3.1): if $F : U \times V \to Z$ is continuous on a
product of open sets $U \subseteq X$ (in an arbitrary topological space $X$) and $V \subseteq Y$
(in a Banach space $Y$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$), admits a partial
Fréchet derivative $D_2 F : U \times V \to (Y \to_L Z)$ continuous on $U \times V$, satisfies
$F(x_0, y_0) = 0$, and $D_2 F(x_0, y_0)$ is a continuous linear isomorphism $L : Y \simeq_L Z$,
then there exist open neighborhoods $N_1 \subseteq U$ of $x_0$ and $N_2 \subseteq V$ of $y_0$ and
a continuous map $g : X \to Y$ on $N_1$ with $g(x_0) = y_0$ such that $g(x)$ is the unique zero
of $y \mapsto F(x, y)$ in $N_2$ for every $x \in N_1$.

Unlike `Mathlib.Analysis.Calculus.Implicit` and `TauCeti.Analysis.Calculus.ImplicitFunctionTheorem`,
which require joint strict Fréchet differentiability in $(x, y)$, the parameter variable $x$ needs
no linear or differentiable structure at all: continuity in $(x, y)$ together with continuous
partial Fréchet differentiability in $y$ suffices, proved via the Banach contraction mapping
theorem on $\Phi_x(y) = y - L^{-1}(F(x, y))$.

## Main declarations

* `exists_implicit_function_continuousOn`: main continuous-parameter implicit function theorem for
  an arbitrary topological parameter space $X$ and Banach spaces $Y, Z$ over $\mathbb{K} \in
  \{\mathbb{R}, \mathbb{C}\}$.
* `exists_implicit_function_ball`: metric-space parameter specialization yielding an explicit open
  ball `Metric.ball x₀ ε ⊆ U` around $x_0$.
* `exists_implicit_function_ball_zero`: normed-space parameter specialization at $(0, 0)$ yielding
  `ε > 0` with `‖x‖ < ε`.
* `exists_implicit_function_of_det_ne_zero`: finite-dimensional Jacobian determinant specialization
  on `Fin n → 𝕜` via `Matrix.toLin' J` and `J.det ≠ 0`.
* `exists_implicit_function_ball_zero_of_det_ne_zero`: normed-space parameter and finite-dimensional
  Jacobian determinant specialization at $(0, 0)$.
* `exists_implicit_function_abs_witness`, `not_differentiableAt_abs_witness`: positive witness on
  $\mathbb{R} \times \mathbb{R}$ ($F(x, y) = y + |x|$) strictly outside joint-$C^1$ implicit
  function theorems.
* `not_exists_implicit_function_sq_sub`: sharpness counterexample ($F(x, y) = y^2 - x$ at $(0, 0)$)
  showing that invertibility of $D_2 F(x_0, y_0)$ cannot be dropped.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped NNReal

/-! ### 1. Banach-Space Continuous-Parameter Implicit Function Theorem -/

section BanachParametricImplicit

/-- Contraction estimate for the Newton-type iteration map
$\Phi_x(y) = y - L^{-1}(F(x, y))$ on a closed ball where
$\|\mathrm{id}_Y - L^{-1} \circ D_2 F(x, y)\| \le 1/2$. -/
private lemma norm_newtonStep_sub_le {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    {U : Set X} {V : Set Y}
    {F : X × Y → Z} {D₂F : X × Y → (Y →L[𝕜] Z)} {L : Y ≃L[𝕜] Z}
    {x : X} {y₀ : Y} {r : ℝ} (hx : x ∈ U) (hrV : closedBall y₀ r ⊆ V)
    (hderiv : ∀ p ∈ U ×ˢ V, HasFDerivAt (fun y ↦ F (p.1, y)) (D₂F p) p.2)
    (hbound : ∀ y ∈ closedBall y₀ r,
      ‖ContinuousLinearMap.id 𝕜 Y - (L.symm : Z →L[𝕜] Y).comp (D₂F (x, y))‖ ≤ (1 / 2 : ℝ))
    {y₁ y₂ : Y} (hy₁ : y₁ ∈ closedBall y₀ r) (hy₂ : y₂ ∈ closedBall y₀ r) :
    ‖(y₁ - L.symm (F (x, y₁))) - (y₂ - L.symm (F (x, y₂)))‖ ≤ (1 / 2 : ℝ) * ‖y₁ - y₂‖ := by
  let _ : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ 𝕜 Y
  let Φ : Y → Y := fun y ↦ y - L.symm (F (x, y))
  have hΦ : ∀ y ∈ closedBall y₀ r,
      HasFDerivWithinAt Φ
        (ContinuousLinearMap.id 𝕜 Y - (L.symm : Z →L[𝕜] Y).comp (D₂F (x, y)))
        (closedBall y₀ r) y := by
    intro y hy
    have hF : HasFDerivAt (fun w ↦ F (x, w)) (D₂F (x, y)) y :=
      hderiv (x, y) ⟨hx, hrV hy⟩
    exact ((hasFDerivAt_id y).sub ((L.symm : Z →L[𝕜] Y).hasFDerivAt.comp y hF)).hasFDerivWithinAt
  exact (convex_closedBall y₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hΦ hbound hy₂ hy₁

variable {𝕜 : Type*} [RCLike 𝕜]
  {X : Type*} [TopologicalSpace X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- Continuous-parameter implicit function theorem on Banach spaces:
given a continuous map $F : U \times V \to Z$ on open sets $U \subseteq X$ (for an arbitrary
topological space $X$) and $V \subseteq Y$ (in a Banach space $Y$ over $\mathbb{K} \in
\{\mathbb{R}, \mathbb{C}\}$) whose partial Fréchet derivative $D_2 F : U \times V \to
(Y \to_L Z)$ exists and is continuous on $U \times V$, if $F(x_0, y_0) = 0$ and
$D_2 F(x_0, y_0)$ agrees with a continuous linear equivalence $L : Y \simeq_L Z$, then there exist
open neighborhoods $N_1 \subseteq U$ of $x_0$ and $N_2 \subseteq V$ of $y_0$ and a function
$g : X \to Y$ continuous on $N_1$ with $g(x_0) = y_0$ such that for every $x \in N_1$, $g(x)$ is
the unique solution in $N_2$ of $F(x, y) = 0$. -/
theorem exists_implicit_function_continuousOn
    {U : Set X} {V : Set Y} {x₀ : X} {y₀ : Y}
    {F : X × Y → Z} {D₂F : X × Y → (Y →L[𝕜] Z)}
    (hU : IsOpen U) (hV : IsOpen V) (hx₀ : x₀ ∈ U) (hy₀ : y₀ ∈ V)
    (hF_cont : ContinuousOn F (U ×ˢ V))
    (hD₂F_cont : ContinuousOn D₂F (U ×ˢ V))
    (hderiv : ∀ p ∈ U ×ˢ V, HasFDerivAt (fun y ↦ F (p.1, y)) (D₂F p) p.2)
    (hF0 : F (x₀, y₀) = 0)
    (L : Y ≃L[𝕜] Z) (hL : (L : Y →L[𝕜] Z) = D₂F (x₀, y₀)) :
    ∃ (N₁ : Set X) (N₂ : Set Y) (g : X → Y),
      IsOpen N₁ ∧ x₀ ∈ N₁ ∧ N₁ ⊆ U ∧
      IsOpen N₂ ∧ y₀ ∈ N₂ ∧ N₂ ⊆ V ∧
      g x₀ = y₀ ∧ ContinuousOn g N₁ ∧
      (∀ x ∈ N₁, g x ∈ N₂ ∧ F (x, g x) = 0) ∧
      (∀ x ∈ N₁, ∀ y ∈ N₂, F (x, y) = 0 → y = g x) := by
  -- Step 1: Choose an open neighborhood `W₁ ⊆ U` of `x₀` and a radius `r > 0` with
  -- `closedBall y₀ r ⊆ V` such that `‖id - L⁻¹ ∘ D₂F(x, y)‖ < 1/2` on `W₁ × closedBall y₀ r`.
  let G : X × Y → (Y →L[𝕜] Y) :=
    fun p ↦ ContinuousLinearMap.id 𝕜 Y - (L.symm : Z →L[𝕜] Y).comp (D₂F p)
  have hG_zero : G (x₀, y₀) = 0 := by
    ext v
    simp only [G, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, ← hL, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, sub_self, zero_apply]
  have hG_cont : ContinuousAt G (x₀, y₀) := by
    have hD_at : ContinuousAt D₂F (x₀, y₀) :=
      hD₂F_cont.continuousAt ((hU.prod hV).mem_nhds ⟨hx₀, hy₀⟩)
    have hcomp : ContinuousAt (fun p ↦ (L.symm : Z →L[𝕜] Y).comp (D₂F p)) (x₀, y₀) :=
      ((ContinuousLinearMap.compL 𝕜 Y Z Y) (L.symm : Z →L[𝕜] Y)).continuous.continuousAt.comp hD_at
    exact continuousAt_const.sub hcomp
  have hG_nhds : {p : X × Y | ‖G p‖ < (1 / 2 : ℝ)} ∈ 𝓝 (x₀, y₀) := by
    have hopen : IsOpen {T : Y →L[𝕜] Y | ‖T‖ < (1 / 2 : ℝ)} :=
      isOpen_lt continuous_norm continuous_const
    have hmem : G (x₀, y₀) ∈ {T : Y →L[𝕜] Y | ‖T‖ < (1 / 2 : ℝ)} := by
      simp [hG_zero]
    exact hG_cont.preimage_mem_nhds (hopen.mem_nhds hmem)
  have hprod_nhds :
      ((U ×ˢ V) ∩ {p : X × Y | ‖G p‖ < (1 / 2 : ℝ)}) ∈ 𝓝 x₀ ×ˢ 𝓝 y₀ := by
    rw [← nhds_prod_eq]
    exact inter_mem ((hU.prod hV).mem_nhds ⟨hx₀, hy₀⟩) hG_nhds
  rw [mem_prod_iff] at hprod_nhds
  rcases hprod_nhds with ⟨s₁, hs₁, s₂, hs₂, hs₁₂⟩
  rcases mem_nhds_iff.1 hs₁ with ⟨W₁, hW₁s₁, hW₁_open, hx₀W₁⟩
  rcases nhds_basis_closedBall.mem_iff.1 hs₂ with ⟨r, hr_pos, hr_sub⟩
  have hW₁U : W₁ ⊆ U := fun x hx ↦
    (hs₁₂ (mk_mem_prod (hW₁s₁ hx) (hr_sub (mem_closedBall_self hr_pos.le)))).1.1
  have hrV : closedBall y₀ r ⊆ V := fun y hy ↦
    (hs₁₂ (mk_mem_prod (hW₁s₁ hx₀W₁) (hr_sub hy))).1.2
  have hG_le : ∀ x ∈ W₁, ∀ y ∈ closedBall y₀ r, ‖G (x, y)‖ ≤ (1 / 2 : ℝ) := fun x hx y hy ↦
    (hs₁₂ (mk_mem_prod (hW₁s₁ hx) (hr_sub hy))).2.le
  -- Step 2: Shrink `W₁` to an open neighborhood `N₁` of `x₀` where `‖L⁻¹(F(x, y₀))‖ < r / 2`.
  have hF_slice_cont : ContinuousOn (fun x ↦ L.symm (F (x, y₀))) W₁ :=
    L.symm.continuous.comp_continuousOn <|
      hF_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hW₁U hx, hy₀⟩
  let N₁ : Set X := W₁ ∩ {x : X | ‖L.symm (F (x, y₀))‖ < r / 2}
  have hN₁_open : IsOpen N₁ := by
    have hcont_norm : ContinuousOn (fun x ↦ ‖L.symm (F (x, y₀))‖) W₁ :=
      continuous_norm.comp_continuousOn hF_slice_cont
    exact hcont_norm.isOpen_inter_preimage hW₁_open isOpen_Iio
  have hx₀N₁ : x₀ ∈ N₁ := by
    refine ⟨hx₀W₁, ?_⟩
    simp only [mem_ofPred_eq, hF0, map_zero, norm_zero]
    linarith
  have hN₁W₁ : N₁ ⊆ W₁ := inter_subset_left
  have hN₁U : N₁ ⊆ U := hN₁W₁.trans hW₁U
  -- Step 3: For each `x ∈ N₁`, `Φ_x(y) = y - L⁻¹(F(x, y))` maps `closedBall y₀ r` into
  -- `ball y₀ r ⊆ closedBall y₀ r` and is a `1/2`-contraction on `closedBall y₀ r`.
  let Φ : X → Y → Y := fun x y ↦ y - L.symm (F (x, y))
  have hΦ_lip : ∀ x ∈ N₁, ∀ y₁ ∈ closedBall y₀ r, ∀ y₂ ∈ closedBall y₀ r,
      ‖Φ x y₁ - Φ x y₂‖ ≤ (1 / 2 : ℝ) * ‖y₁ - y₂‖ := fun x hx y₁ hy₁ y₂ hy₂ ↦
    norm_newtonStep_sub_le (hN₁U hx) hrV hderiv (hG_le x (hN₁W₁ hx)) hy₁ hy₂
  have hΦ_maps_ball : ∀ x ∈ N₁, MapsTo (Φ x) (closedBall y₀ r) (ball y₀ r) := by
    intro x hx y hy
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖Φ x y - Φ x y₀‖ ≤ (1 / 2 : ℝ) * ‖y - y₀‖ :=
      hΦ_lip x hx y hy y₀ (mem_closedBall_self hr_pos.le)
    have h2 : ‖Φ x y₀ - y₀‖ < r / 2 := by
      simpa [Φ, sub_sub_cancel_left, norm_neg] using hx.2
    have hyr : ‖y - y₀‖ ≤ r := by rwa [mem_closedBall, dist_eq_norm] at hy
    calc
      ‖Φ x y - y₀‖ = ‖(Φ x y - Φ x y₀) + (Φ x y₀ - y₀)‖ := by congr 1; abel
      _ ≤ ‖Φ x y - Φ x y₀‖ + ‖Φ x y₀ - y₀‖ := norm_add_le _ _
      _ < (1 / 2 : ℝ) * r + r / 2 := by linarith
      _ = r := by ring
  have hΦ_maps : ∀ x ∈ N₁, MapsTo (Φ x) (closedBall y₀ r) (closedBall y₀ r) :=
    fun x hx ↦ (hΦ_maps_ball x hx).mono_right ball_subset_closedBall
  have hΦ_contr : ∀ x (hx : x ∈ N₁),
      ContractingWith (1 / 2 : ℝ≥0) ((hΦ_maps x hx).restrict (Φ x) _ _) := by
    intro x hx
    have hlip : LipschitzOnWith (1 / 2 : ℝ≥0) (Φ x) (closedBall y₀ r) := by
      refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
      simpa [dist_eq_norm] using hΦ_lip x hx y₁ hy₁ y₂ hy₂
    exact ⟨by norm_num, hlip.mapsToRestrict (hΦ_maps x hx)⟩
  -- Step 4: Extract the unique fixed point `g x ∈ ball y₀ r` for each `x ∈ N₁`.
  have hex : ∀ x ∈ N₁, ∃ y ∈ closedBall y₀ r, Function.IsFixedPt (Φ x) y := by
    intro x hx
    obtain ⟨y, hy, hfix, -, -⟩ := (hΦ_contr x hx).exists_fixedPoint'
      isClosed_closedBall.isComplete (hΦ_maps x hx) (mem_closedBall_self hr_pos.le)
      (edist_ne_top _ _)
    exact ⟨y, hy, hfix⟩
  classical
  let g : X → Y := fun x ↦ if hx : x ∈ N₁ then (hex x hx).choose else y₀
  have hg_closed : ∀ x ∈ N₁, g x ∈ closedBall y₀ r := fun x hx ↦ by
    simp only [g, dite_eq_left hx]
    exact (hex x hx).choose_spec.1
  have hg_fix : ∀ x ∈ N₁, Φ x (g x) = g x := fun x hx ↦ by
    simp only [g, dite_eq_left hx]
    exact (hex x hx).choose_spec.2
  have hg_ball : ∀ x ∈ N₁, g x ∈ ball y₀ r := fun x hx ↦ by
    rw [← hg_fix x hx]
    exact hΦ_maps_ball x hx (hg_closed x hx)
  have hfix_iff : ∀ x y, Φ x y = y ↔ F (x, y) = 0 := fun x y ↦ by
    simp only [Φ, sub_eq_self, map_eq_zero_iff L.symm (EquivLike.injective L.symm)]
  have hg_zero : ∀ x ∈ N₁, F (x, g x) = 0 := fun x hx ↦ (hfix_iff x (g x)).1 (hg_fix x hx)
  have hg_uniq : ∀ x ∈ N₁, ∀ y ∈ closedBall y₀ r, F (x, y) = 0 → y = g x := by
    intro x hx y hy hFy
    have hfy : Φ x y = y := (hfix_iff x y).2 hFy
    have hdist : ‖y - g x‖ ≤ (1 / 2 : ℝ) * ‖y - g x‖ := by
      simpa [hfy, hg_fix x hx] using hΦ_lip x hx y hy (g x) (hg_closed x hx)
    have hnorm0 : ‖y - g x‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
  have hg_x₀ : g x₀ = y₀ :=
    (hg_uniq x₀ hx₀N₁ y₀ (mem_closedBall_self hr_pos.le) hF0).symm
  -- Step 5: Prove continuity of `g` on `N₁` via the contraction bound
  -- `‖g x' - g x‖ ≤ 2 ‖L⁻¹(F(x', g x) - F(x, g x))‖`.
  have hg_cont : ContinuousOn g N₁ := by
    intro x hx
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    have hF_gx_cont : ContinuousAt (fun x' ↦ L.symm (F (x', g x))) x := by
      have hprod : ContinuousAt (fun x' ↦ (x', g x)) x :=
        continuousAt_id.prodMk continuousAt_const
      have hFat : ContinuousAt F (x, g x) :=
        hF_cont.continuousAt ((hU.prod hV).mem_nhds ⟨hN₁U hx, hrV (hg_closed x hx)⟩)
      have hFcomp : ContinuousAt (fun x' ↦ F (x', g x)) x :=
        ContinuousAt.comp (g := F) (f := fun x' ↦ (x', g x)) hFat hprod
      exact L.symm.continuous.continuousAt.comp hFcomp
    have hδ : ∀ᶠ x' in 𝓝 x, dist (L.symm (F (x', g x))) (L.symm (F (x, g x))) < ε / 2 :=
      (Metric.tendsto_nhds.1 hF_gx_cont.tendsto) (ε / 2) (half_pos hε)
    filter_upwards [nhdsWithin_le_nhds hδ, self_mem_nhdsWithin] with x' hx' hx'N₁
    have hlip : ‖Φ x' (g x') - Φ x' (g x)‖ ≤ (1 / 2 : ℝ) * ‖g x' - g x‖ :=
      hΦ_lip x' hx'N₁ (g x') (hg_closed x' hx'N₁) (g x) (hg_closed x hx)
    have htri : ‖g x' - g x‖ ≤ (1 / 2 : ℝ) * ‖g x' - g x‖ + ‖Φ x' (g x) - g x‖ := by
      calc
        ‖g x' - g x‖ = ‖(Φ x' (g x') - Φ x' (g x)) + (Φ x' (g x) - g x)‖ := by
          rw [hg_fix x' hx'N₁]; congr 1; abel
        _ ≤ ‖Φ x' (g x') - Φ x' (g x)‖ + ‖Φ x' (g x) - g x‖ := norm_add_le _ _
        _ ≤ (1 / 2 : ℝ) * ‖g x' - g x‖ + ‖Φ x' (g x) - g x‖ := by linarith
    have hdiff : ‖Φ x' (g x) - g x‖ = dist (L.symm (F (x', g x))) (L.symm (F (x, g x))) := by
      rw [dist_eq_norm, hg_zero x hx, map_zero, sub_zero]
      simp [Φ]
    rw [dist_eq_norm]
    linarith
  exact ⟨N₁, ball y₀ r, g, hN₁_open, hx₀N₁, hN₁U, isOpen_ball, mem_ball_self hr_pos,
    ball_subset_closedBall.trans hrV, hg_x₀, hg_cont,
    fun x hx ↦ ⟨hg_ball x hx, hg_zero x hx⟩,
    fun x hx y hy hFy ↦ hg_uniq x hx y (ball_subset_closedBall hy) hFy⟩

end BanachParametricImplicit

/-! ### 2. Metric and Normed Parameter Ball Specializations -/

section MetricAndNormedSpecializations

variable {𝕜 : Type*} [RCLike 𝕜]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- Metric-space parameter specialization of `exists_implicit_function_continuousOn`:
when the parameter space $X$ is a metric space, the parameter neighborhood can be taken to be an
explicit open ball $B(x_0, \varepsilon) \subseteq U$. -/
theorem exists_implicit_function_ball
    {X : Type*} [MetricSpace X]
    {U : Set X} {V : Set Y} {x₀ : X} {y₀ : Y}
    {F : X × Y → Z} {D₂F : X × Y → (Y →L[𝕜] Z)}
    (hU : IsOpen U) (hV : IsOpen V) (hx₀ : x₀ ∈ U) (hy₀ : y₀ ∈ V)
    (hF_cont : ContinuousOn F (U ×ˢ V))
    (hD₂F_cont : ContinuousOn D₂F (U ×ˢ V))
    (hderiv : ∀ p ∈ U ×ˢ V, HasFDerivAt (fun y ↦ F (p.1, y)) (D₂F p) p.2)
    (hF0 : F (x₀, y₀) = 0)
    (L : Y ≃L[𝕜] Z) (hL : (L : Y →L[𝕜] Z) = D₂F (x₀, y₀)) :
    ∃ (ε : ℝ) (N₂ : Set Y) (g : X → Y),
      0 < ε ∧ ball x₀ ε ⊆ U ∧
      IsOpen N₂ ∧ y₀ ∈ N₂ ∧ N₂ ⊆ V ∧
      g x₀ = y₀ ∧ ContinuousOn g (ball x₀ ε) ∧
      (∀ x ∈ ball x₀ ε, g x ∈ N₂ ∧ F (x, g x) = 0) ∧
      (∀ x ∈ ball x₀ ε, ∀ y ∈ N₂, F (x, y) = 0 → y = g x) := by
  obtain ⟨N₁, N₂, g, hN₁_open, hx₀N₁, hN₁U, hN₂_open, hy₀N₂, hN₂V,
      hgx₀, hg_cont, hg_sol, hg_uniq⟩ :=
    exists_implicit_function_continuousOn hU hV hx₀ hy₀ hF_cont hD₂F_cont hderiv hF0 L hL
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hN₁_open x₀ hx₀N₁
  exact ⟨ε, N₂, g, hε, hball.trans hN₁U, hN₂_open, hy₀N₂, hN₂V, hgx₀, hg_cont.mono hball,
    fun x hx ↦ hg_sol x (hball hx), fun x hx y hy hFy ↦ hg_uniq x (hball hx) y hy hFy⟩

/-- Normed-space parameter specialization of `exists_implicit_function_continuousOn` at $(0, 0)$:
produces $\varepsilon > 0$ and a continuous implicit solution $g$ on
$\{x \in X : \|x\| < \varepsilon\}$ with $g(0) = 0$. -/
theorem exists_implicit_function_ball_zero
    {X : Type*} [NormedAddCommGroup X]
    {U : Set X} {V : Set Y}
    {F : X × Y → Z} {D₂F : X × Y → (Y →L[𝕜] Z)}
    (hU : IsOpen U) (hV : IsOpen V) (h0U : (0 : X) ∈ U) (h0V : (0 : Y) ∈ V)
    (hF_cont : ContinuousOn F (U ×ˢ V))
    (hD₂F_cont : ContinuousOn D₂F (U ×ˢ V))
    (hderiv : ∀ p ∈ U ×ˢ V, HasFDerivAt (fun y ↦ F (p.1, y)) (D₂F p) p.2)
    (hF0 : F (0, 0) = 0)
    (L : Y ≃L[𝕜] Z) (hL : (L : Y →L[𝕜] Z) = D₂F (0, 0)) :
    ∃ (ε : ℝ) (N₂ : Set Y) (g : X → Y),
      0 < ε ∧ (∀ x : X, ‖x‖ < ε → x ∈ U) ∧
      IsOpen N₂ ∧ (0 : Y) ∈ N₂ ∧ N₂ ⊆ V ∧
      g 0 = 0 ∧ ContinuousOn g (ball 0 ε) ∧
      (∀ x : X, ‖x‖ < ε → g x ∈ N₂ ∧ F (x, g x) = 0) ∧
      (∀ x : X, ‖x‖ < ε → ∀ y ∈ N₂, F (x, y) = 0 → y = g x) := by
  obtain ⟨ε, N₂, g, hε, hballU, hN₂_open, h0N₂, hN₂V, hg0, hg_cont, hg_sol, hg_uniq⟩ :=
    exists_implicit_function_ball hU hV h0U h0V hF_cont hD₂F_cont hderiv hF0 L hL
  exact ⟨ε, N₂, g, hε,
    fun x hx ↦ hballU (mem_ball_zero_iff.2 hx),
    hN₂_open, h0N₂, hN₂V, hg0, hg_cont,
    fun x hx ↦ hg_sol x (mem_ball_zero_iff.2 hx),
    fun x hx y hy hFy ↦ hg_uniq x (mem_ball_zero_iff.2 hx) y hy hFy⟩

end MetricAndNormedSpecializations

/-! ### 3. Finite-Dimensional Jacobian Determinant Specialization -/

section FiniteDimensionalJacobian

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Finite-dimensional continuous-parameter implicit function theorem via a nonsingular Jacobian
matrix: for $Y = Z = (\mathrm{Fin}\;n \to \mathbb{K})$ and an arbitrary topological parameter space
$X$, if $D_2 F(x_0, y_0)$ agrees with the linear map of a matrix $J$ with $\det J \neq 0$, then a
unique continuous implicit function exists on open neighborhoods of $x_0$ and $y_0$. -/
theorem exists_implicit_function_of_det_ne_zero
    {X : Type*} [TopologicalSpace X] {n : ℕ}
    {U : Set X} {V : Set (Fin n → 𝕜)} {x₀ : X} {y₀ : Fin n → 𝕜}
    {F : X × (Fin n → 𝕜) → (Fin n → 𝕜)}
    {D₂F : X × (Fin n → 𝕜) → ((Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜))}
    (hU : IsOpen U) (hV : IsOpen V) (hx₀ : x₀ ∈ U) (hy₀ : y₀ ∈ V)
    (hF_cont : ContinuousOn F (U ×ˢ V))
    (hD₂F_cont : ContinuousOn D₂F (U ×ˢ V))
    (hderiv : ∀ p ∈ U ×ˢ V, HasFDerivAt (fun y ↦ F (p.1, y)) (D₂F p) p.2)
    (hF0 : F (x₀, y₀) = 0)
    (J : Matrix (Fin n) (Fin n) 𝕜) (hdet : J.det ≠ 0)
    (hJ : D₂F (x₀, y₀) = (Matrix.toLin' J).toContinuousLinearMap) :
    ∃ (N₁ : Set X) (N₂ : Set (Fin n → 𝕜)) (g : X → (Fin n → 𝕜)),
      IsOpen N₁ ∧ x₀ ∈ N₁ ∧ N₁ ⊆ U ∧
      IsOpen N₂ ∧ y₀ ∈ N₂ ∧ N₂ ⊆ V ∧
      g x₀ = y₀ ∧ ContinuousOn g N₁ ∧
      (∀ x ∈ N₁, g x ∈ N₂ ∧ F (x, g x) = 0) ∧
      (∀ x ∈ N₁, ∀ y ∈ N₂, F (x, y) = 0 → y = g x) := by
  have hdetL : (D₂F (x₀, y₀)).det ≠ 0 := by
    rw [hJ, LinearMap.det_toContinuousLinearMap]
    change LinearMap.det J.mulVecLin ≠ 0
    rw [Matrix.det_mulVecLin]
    exact hdet
  let L : (Fin n → 𝕜) ≃L[𝕜] (Fin n → 𝕜) :=
    (D₂F (x₀, y₀)).toContinuousLinearEquivOfDetNeZero hdetL
  exact exists_implicit_function_continuousOn hU hV hx₀ hy₀ hF_cont hD₂F_cont hderiv hF0 L
    (ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero (D₂F (x₀, y₀)) hdetL)

/-- Normed-space parameter and finite-dimensional Jacobian determinant specialization at $(0, 0)$:
for a normed parameter space $X$ and $F : U \times V \to (\mathrm{Fin}\;n \to \mathbb{K})$ with
$F(0, 0) = 0$ and $D_2 F(0, 0)$ represented by a nonsingular matrix $J$, yields $\varepsilon > 0$
and a continuous implicit solution $g$ on $\{x \in X : \|x\| < \varepsilon\}$. -/
theorem exists_implicit_function_ball_zero_of_det_ne_zero
    {X : Type*} [NormedAddCommGroup X] {n : ℕ}
    {U : Set X} {V : Set (Fin n → 𝕜)}
    {F : X × (Fin n → 𝕜) → (Fin n → 𝕜)}
    {D₂F : X × (Fin n → 𝕜) → ((Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜))}
    (hU : IsOpen U) (hV : IsOpen V) (h0U : (0 : X) ∈ U) (h0V : (0 : Fin n → 𝕜) ∈ V)
    (hF_cont : ContinuousOn F (U ×ˢ V))
    (hD₂F_cont : ContinuousOn D₂F (U ×ˢ V))
    (hderiv : ∀ p ∈ U ×ˢ V, HasFDerivAt (fun y ↦ F (p.1, y)) (D₂F p) p.2)
    (hF0 : F (0, 0) = 0)
    (J : Matrix (Fin n) (Fin n) 𝕜) (hdet : J.det ≠ 0)
    (hJ : D₂F (0, 0) = (Matrix.toLin' J).toContinuousLinearMap) :
    ∃ (ε : ℝ) (N₂ : Set (Fin n → 𝕜)) (g : X → (Fin n → 𝕜)),
      0 < ε ∧ (∀ x : X, ‖x‖ < ε → x ∈ U) ∧
      IsOpen N₂ ∧ (0 : Fin n → 𝕜) ∈ N₂ ∧ N₂ ⊆ V ∧
      g 0 = 0 ∧ ContinuousOn g (ball 0 ε) ∧
      (∀ x : X, ‖x‖ < ε → g x ∈ N₂ ∧ F (x, g x) = 0) ∧
      (∀ x : X, ‖x‖ < ε → ∀ y ∈ N₂, F (x, y) = 0 → y = g x) := by
  have hdetL : (D₂F (0, 0)).det ≠ 0 := by
    rw [hJ, LinearMap.det_toContinuousLinearMap]
    change LinearMap.det J.mulVecLin ≠ 0
    rw [Matrix.det_mulVecLin]
    exact hdet
  let L : (Fin n → 𝕜) ≃L[𝕜] (Fin n → 𝕜) :=
    (D₂F (0, 0)).toContinuousLinearEquivOfDetNeZero hdetL
  exact exists_implicit_function_ball_zero hU hV h0U h0V hF_cont hD₂F_cont hderiv hF0 L
    (ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero (D₂F (0, 0)) hdetL)

end FiniteDimensionalJacobian

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness strictly beyond joint-$C^1$ implicit function theorems:
for $F(x, y) = y + |x|$ on $\mathbb{R} \times \mathbb{R}$, `exists_implicit_function_continuousOn`
applies at $(0, 0)$ and yields an open neighborhood of $0$ on which $g(x) = -|x|$ is the unique
continuous implicit solution. -/
theorem exists_implicit_function_abs_witness :
    ∃ (N₁ : Set ℝ) (N₂ : Set ℝ) (g : ℝ → ℝ),
      IsOpen N₁ ∧ (0 : ℝ) ∈ N₁ ∧ IsOpen N₂ ∧ (0 : ℝ) ∈ N₂ ∧
      g 0 = 0 ∧ ContinuousOn g N₁ ∧
      (∀ x ∈ N₁, g x ∈ N₂ ∧ g x + |x| = 0 ∧ g x = -|x|) := by
  let F : ℝ × ℝ → ℝ := fun p ↦ p.2 + |p.1|
  let D₂F : ℝ × ℝ → (ℝ →L[ℝ] ℝ) := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  have hF_cont : ContinuousOn F (univ ×ˢ univ) :=
    (continuous_snd.add (continuous_abs.comp continuous_fst)).continuousOn
  have hD₂F_cont : ContinuousOn D₂F (univ ×ˢ univ) := continuousOn_const
  have hderiv : ∀ p ∈ (univ : Set ℝ) ×ˢ (univ : Set ℝ),
      HasFDerivAt (fun y ↦ F (p.1, y)) (D₂F p) p.2 := fun p _ ↦
    (hasFDerivAt_id p.2).add_const |p.1|
  have hF0 : F (0, 0) = 0 := by simp [F]
  obtain ⟨N₁, N₂, g, hN₁_open, h0N₁, -, hN₂_open, h0N₂, -, hg0, hg_cont, hg_sol, -⟩ :=
    exists_implicit_function_continuousOn isOpen_univ isOpen_univ (mem_univ 0) (mem_univ 0)
      hF_cont hD₂F_cont hderiv hF0 (ContinuousLinearEquiv.refl ℝ ℝ) rfl
  refine ⟨N₁, N₂, g, hN₁_open, h0N₁, hN₂_open, h0N₂, hg0, hg_cont, fun x hx ↦ ?_⟩
  obtain ⟨hgxN₂, hFgx⟩ := hg_sol x hx
  exact ⟨hgxN₂, hFgx, eq_neg_of_add_eq_zero_left hFgx⟩

/-- The witness $F(x, y) = y + |x|$ is not jointly Fréchet differentiable at $(0, 0)$, confirming
that `exists_implicit_function_continuousOn` strictly extends joint-$C^1$ implicit function
theorems. -/
theorem not_differentiableAt_abs_witness :
    ¬ DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.2 + |p.1|) (0, 0) := by
  intro hdiff
  have hcomp : DifferentiableAt ℝ (fun x : ℝ ↦ |x|) 0 := by
    have hι : DifferentiableAt ℝ (fun x : ℝ ↦ (x, (0 : ℝ))) 0 :=
      differentiableAt_id.prodMk (differentiableAt_const (0 : ℝ))
    have h1 := DifferentiableAt.comp (0 : ℝ) (g := fun p : ℝ × ℝ ↦ p.2 + |p.1|)
      (f := fun x : ℝ ↦ (x, (0 : ℝ))) hdiff hι
    simpa [Function.comp_def] using h1
  exact not_differentiableAt_abs_zero hcomp

/-- Sharpness counterexample for invertibility of $D_2 F(x_0, y_0)$:
for the smooth map $F(x, y) = y^2 - x$ on $\mathbb{R} \times \mathbb{R}$, we have $F(0, 0) = 0$
and singular partial derivative $D_2 F(0, 0) = 0$, and there exists no neighborhood $N_1$ of $0$
and function $g : \mathbb{R} \to \mathbb{R}$ satisfying $g(x)^2 - x = 0$ for all $x \in N_1$. -/
theorem not_exists_implicit_function_sq_sub :
    ¬ ∃ (N₁ : Set ℝ) (g : ℝ → ℝ),
      IsOpen N₁ ∧ (0 : ℝ) ∈ N₁ ∧ ∀ x ∈ N₁, g x ^ 2 - x = 0 := by
  rintro ⟨N₁, g, hN₁_open, h0N₁, hsol⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hN₁_open 0 h0N₁
  have hneg_mem : -(ε / 2) ∈ N₁ := by
    apply hball
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  have hsq : g (-(ε / 2)) ^ 2 = -(ε / 2) := sub_eq_zero.1 (hsol (-(ε / 2)) hneg_mem)
  nlinarith [sq_nonneg (g (-(ε / 2)))]

end Witnesses
