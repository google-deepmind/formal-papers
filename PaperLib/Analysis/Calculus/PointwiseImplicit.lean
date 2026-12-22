/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Pointwise-Continuity Quantitative Parametric Implicit Function Theorem

This module establishes the pointwise-continuity quantitative parametric implicit function theorem
on Banach spaces: given a map $F : X \times Y \to Z$ (with $X$ an arbitrary topological space, $Y$
a Banach space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, and $Z$ a normed space over
$\mathbb{K}$) on an open product neighborhood $U \times V$ of $(x_0, y_0)$, assuming only
continuity of the basepoint slice $x \mapsto F(x, y_0)$ at $x_0$ with $F(x_0, y_0) = 0$, existence
of the vertical partial Fréchet derivative $D_2 F(x, y)$ on $U \times V$, continuity of $D_2 F$ at
the single point $(x_0, y_0)$, and a continuous linear isomorphism $L : Y \simeq_L Z$ with
$L = D_2 F(x_0, y_0)$, the Newton contraction $\Phi_x(y) = y - L^{-1}(F(x, y))$ produces a locally
unique zero $g(x)$ on an open neighborhood $N_1 \subseteq U$ of $x_0$ together with the explicit
two-sided residual estimate
$\frac{2}{3}\|L^{-1}(F(x, y))\| \le \|g(x) - y\| \le 2\|L^{-1}(F(x, y))\|$.
Consequently $g$ is automatically continuous at $x_0$, transfers quantitative asymptotic bounds on
$\|F(x, y_0)\|$ directly to $\|g(x) - y_0\|$, and is continuous at any $x_1 \in N_1$ where the
horizontal slice $x \mapsto F(x, g(x_1))$ is continuous at $x_1$.

## Main declarations

* `ImplicitFunction.exists_unique_zero_newton_contraction`: quantitative Newton contraction
  fixed-point existence, uniqueness on a closed ball, membership in the open ball, and two-sided
  stability bounds.
* `ImplicitFunction.exists_implicit_function_continuousAt`: pointwise-continuity quantitative
  parametric implicit function theorem on Banach spaces for an arbitrary topological parameter
  space $X$.
* `ImplicitFunction.exists_implicit_function_ball_continuousAt`: metric-space parameter
  specialization on an open ball $B(x_0, \varepsilon_0) \subseteq U$ with explicit residual bounds.
* `ImplicitFunction.exists_implicit_function_ball_rate_transfer`: asymptotic rate transfer from
  $\|F(x, y_0)\|$ to $\|g(x) - y_0\|$ on a punctured ball $0 < d(x, x_0) < \varepsilon_1$.
* `ImplicitFunction.exists_implicit_function_dirichlet_witness`,
  `ImplicitFunction.not_continuousAt_dirichlet_witness`: positive witness
  $F(x, y) = y - x^2 \mathbf{1}_{\mathbb{Q}}(x)$ strictly beyond joint-continuity implicit function
  theorems.
* `ImplicitFunction.not_unique_zero_discontinuous_deriv_witness`: sharpness counterexample
  $F(x, y) = y$ if $x = 0$ else $0$ showing that continuity of $D_2 F$ at $(x_0, y_0)$ cannot be
  dropped.

## References

* Evgueni Dinvay, *Travelling waves in the Boussinesq type systems*, arXiv:2011.09543 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped NNReal

namespace ImplicitFunction

/-! ### 1. Quantitative Newton Contraction Fixed-Point Bounds -/

section NewtonContraction

variable {𝕜 : Type*} [RCLike 𝕜]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- Quantitative Newton contraction lemma on a Banach space:
if $f : Y \to Z$ has Fréchet derivative $D f(y)$ on $\overline{B}(y_0, r)$ with
$\|\mathrm{id}_Y - L^{-1} \circ D f(y)\| \le \frac{1}{2}$ for a continuous linear equivalence
$L : Y \simeq_L Z$ and $\|L^{-1}(f(y_0))\| < \frac{r}{2}$, then $f$ admits a unique zero $y_*$ in
$\overline{B}(y_0, r)$, which lies in the open ball $B(y_0, r)$ and satisfies the two-sided
stability estimate $\frac{2}{3}\|L^{-1}(f(y))\| \le \|y_* - y\| \le 2\|L^{-1}(f(y))\|$ for every
$y \in \overline{B}(y_0, r)$. -/
theorem exists_unique_zero_newton_contraction
    (L : Y ≃L[𝕜] Z) {y₀ : Y} {r : ℝ} (hr : 0 < r)
    {f : Y → Z} {df : Y → (Y →L[𝕜] Z)}
    (hderiv : ∀ y ∈ closedBall y₀ r, HasFDerivAt f (df y) y)
    (hbound : ∀ y ∈ closedBall y₀ r,
      ‖ContinuousLinearMap.id 𝕜 Y - (L.symm : Z →L[𝕜] Y).comp (df y)‖ ≤ (1 / 2 : ℝ))
    (hres : ‖L.symm (f y₀)‖ < r / 2) :
    ∃ y' ∈ ball y₀ r,
      f y' = 0 ∧
      (∀ y ∈ closedBall y₀ r, f y = 0 → y = y') ∧
      (∀ y ∈ closedBall y₀ r,
        (2 / 3 : ℝ) * ‖L.symm (f y)‖ ≤ ‖y' - y‖ ∧ ‖y' - y‖ ≤ 2 * ‖L.symm (f y)‖) := by
  let _ : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ 𝕜 Y
  let Φ : Y → Y := fun y ↦ y - L.symm (f y)
  have hΦ_deriv : ∀ y ∈ closedBall y₀ r,
      HasFDerivWithinAt Φ
        (ContinuousLinearMap.id 𝕜 Y - (L.symm : Z →L[𝕜] Y).comp (df y))
        (closedBall y₀ r) y := fun y hy ↦
    ((hasFDerivAt_id y).sub
      ((L.symm : Z →L[𝕜] Y).hasFDerivAt.comp y (hderiv y hy))).hasFDerivWithinAt
  have hΦ_lip : ∀ y₁ ∈ closedBall y₀ r, ∀ y₂ ∈ closedBall y₀ r,
      ‖Φ y₁ - Φ y₂‖ ≤ (1 / 2 : ℝ) * ‖y₁ - y₂‖ := fun y₁ hy₁ y₂ hy₂ ↦
    (convex_closedBall y₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hΦ_deriv hbound hy₂ hy₁
  have hΦ_maps_ball : MapsTo Φ (closedBall y₀ r) (ball y₀ r) := by
    intro y hy
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖Φ y - Φ y₀‖ ≤ (1 / 2 : ℝ) * ‖y - y₀‖ :=
      hΦ_lip y hy y₀ (mem_closedBall_self hr.le)
    have h2 : ‖Φ y₀ - y₀‖ < r / 2 := by
      simpa [Φ, sub_sub_cancel_left, norm_neg] using hres
    have hyr : ‖y - y₀‖ ≤ r := by rwa [mem_closedBall, dist_eq_norm] at hy
    calc
      ‖Φ y - y₀‖ = ‖(Φ y - Φ y₀) + (Φ y₀ - y₀)‖ := by congr 1; abel
      _ ≤ ‖Φ y - Φ y₀‖ + ‖Φ y₀ - y₀‖ := norm_add_le _ _
      _ < (1 / 2 : ℝ) * r + r / 2 := by linarith
      _ = r := by ring
  have hΦ_maps : MapsTo Φ (closedBall y₀ r) (closedBall y₀ r) :=
    hΦ_maps_ball.mono_right ball_subset_closedBall
  have hΦ_contr : ContractingWith (1 / 2 : ℝ≥0) (hΦ_maps.restrict Φ _ _) := by
    have hlip : LipschitzOnWith (1 / 2 : ℝ≥0) Φ (closedBall y₀ r) := by
      refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
      simpa [dist_eq_norm] using hΦ_lip y₁ hy₁ y₂ hy₂
    exact ⟨by norm_num, hlip.mapsToRestrict hΦ_maps⟩
  obtain ⟨y', hy'_closed, hfix_pt, -, -⟩ := hΦ_contr.exists_fixedPoint'
    isClosed_closedBall.isComplete hΦ_maps (mem_closedBall_self hr.le) (edist_ne_top _ _)
  have hfix : Φ y' = y' := hfix_pt
  have hy'_ball : y' ∈ ball y₀ r := by
    rw [← hfix]
    exact hΦ_maps_ball hy'_closed
  have hfix_iff : ∀ y, Φ y = y ↔ f y = 0 := fun y ↦ by
    simp only [Φ, sub_eq_self, map_eq_zero_iff L.symm (EquivLike.injective L.symm)]
  have hf_zero : f y' = 0 := (hfix_iff y').1 hfix
  have huniq : ∀ y ∈ closedBall y₀ r, f y = 0 → y = y' := by
    intro y hy hfy
    have hfy_fix : Φ y = y := (hfix_iff y).2 hfy
    have hdist : ‖y - y'‖ ≤ (1 / 2 : ℝ) * ‖y - y'‖ := by
      simpa [hfy_fix, hfix] using hΦ_lip y hy y' hy'_closed
    have hnorm0 : ‖y - y'‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
  have hbounds : ∀ y ∈ closedBall y₀ r,
      (2 / 3 : ℝ) * ‖L.symm (f y)‖ ≤ ‖y' - y‖ ∧ ‖y' - y‖ ≤ 2 * ‖L.symm (f y)‖ := by
    intro y hy
    have hlip : ‖Φ y' - Φ y‖ ≤ (1 / 2 : ℝ) * ‖y' - y‖ := hΦ_lip y' hy'_closed y hy
    have hres_eq : Φ y - y = -L.symm (f y) := by simp [Φ]
    have hupper : ‖y' - y‖ ≤ 2 * ‖L.symm (f y)‖ := by
      have htri : ‖y' - y‖ ≤ (1 / 2 : ℝ) * ‖y' - y‖ + ‖L.symm (f y)‖ := by
        calc
          ‖y' - y‖ = ‖(Φ y' - Φ y) + (Φ y - y)‖ := by rw [hfix]; congr 1; abel
          _ ≤ ‖Φ y' - Φ y‖ + ‖Φ y - y‖ := norm_add_le _ _
          _ ≤ (1 / 2 : ℝ) * ‖y' - y‖ + ‖L.symm (f y)‖ := by rw [hres_eq, norm_neg]; linarith
      linarith
    have hlower : (2 / 3 : ℝ) * ‖L.symm (f y)‖ ≤ ‖y' - y‖ := by
      have htri : ‖L.symm (f y)‖ ≤ (1 / 2 : ℝ) * ‖y' - y‖ + ‖y' - y‖ := by
        calc
          ‖L.symm (f y)‖ = ‖(Φ y' - Φ y) + (y - y')‖ := by
            rw [hfix]
            congr 1
            simp only [Φ]
            abel
          _ ≤ ‖Φ y' - Φ y‖ + ‖y - y'‖ := norm_add_le _ _
          _ = ‖Φ y' - Φ y‖ + ‖y' - y‖ := by rw [norm_sub_rev y y']
          _ ≤ (1 / 2 : ℝ) * ‖y' - y‖ + ‖y' - y‖ := by linarith
      linarith
    exact ⟨hlower, hupper⟩
  exact ⟨y', hy'_ball, hf_zero, huniq, hbounds⟩

end NewtonContraction

/-! ### 2. Pointwise-Continuity Quantitative Parametric Implicit Function Theorem -/

section PointwiseImplicit

variable {𝕜 : Type*} [RCLike 𝕜]
  {X : Type*} [TopologicalSpace X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- Pointwise-continuity quantitative parametric implicit function theorem on Banach spaces:
assuming only continuity of the basepoint slice $x \mapsto F(x, y_0)$ at $x_0$ with
$F(x_0, y_0) = 0$, existence of the vertical partial Fréchet derivative $D_2 F(x, y)$ on
$U \times V$, continuity of $D_2 F$ at the single point $(x_0, y_0)$, and a continuous linear
equivalence $L : Y \simeq_L Z$ with $L = D_2 F(x_0, y_0)$, there exist an open neighborhood
$N_1 \subseteq U$ of $x_0$, a radius $r > 0$ with $\overline{B}(y_0, r) \subseteq V$, and a map
$g : X \to Y$ satisfying $g(x_0) = y_0$, continuity at $x_0$, existence and uniqueness on
$\overline{B}(y_0, r)$, the two-sided quantitative stability estimate
$\frac{2}{3}\|L^{-1}(F(x, y))\| \le \|g(x) - y\| \le 2\|L^{-1}(F(x, y))\|$, and pointwise
continuity transfer at every $x_1 \in N_1$ where $x \mapsto F(x, g(x_1))$ is continuous at $x_1$. -/
theorem exists_implicit_function_continuousAt
    {U : Set X} {V : Set Y} {x₀ : X} {y₀ : Y}
    {F : X × Y → Z} {D₂F : X × Y → (Y →L[𝕜] Z)}
    (hU : IsOpen U) (hV : IsOpen V) (hx₀ : x₀ ∈ U) (hy₀ : y₀ ∈ V)
    (hF_slice : ContinuousAt (fun x ↦ F (x, y₀)) x₀)
    (hF0 : F (x₀, y₀) = 0)
    (hderiv : ∀ p ∈ U ×ˢ V, HasFDerivAt (fun y ↦ F (p.1, y)) (D₂F p) p.2)
    (hD₂F_cont : ContinuousAt D₂F (x₀, y₀))
    (L : Y ≃L[𝕜] Z) (hL : (L : Y →L[𝕜] Z) = D₂F (x₀, y₀)) :
    ∃ (N₁ : Set X) (r : ℝ) (g : X → Y),
      IsOpen N₁ ∧ x₀ ∈ N₁ ∧ N₁ ⊆ U ∧
      0 < r ∧ closedBall y₀ r ⊆ V ∧
      g x₀ = y₀ ∧ ContinuousAt g x₀ ∧
      (∀ x ∈ N₁, g x ∈ ball y₀ r ∧ F (x, g x) = 0) ∧
      (∀ x ∈ N₁, ∀ y ∈ closedBall y₀ r, F (x, y) = 0 → y = g x) ∧
      (∀ x ∈ N₁, ∀ y ∈ closedBall y₀ r,
        (2 / 3 : ℝ) * ‖L.symm (F (x, y))‖ ≤ ‖g x - y‖ ∧
        ‖g x - y‖ ≤ 2 * ‖L.symm (F (x, y))‖) ∧
      (∀ x₁ ∈ N₁, ContinuousAt (fun x ↦ F (x, g x₁)) x₁ → ContinuousAt g x₁) := by
  let G : X × Y → (Y →L[𝕜] Y) :=
    fun p ↦ ContinuousLinearMap.id 𝕜 Y - (L.symm : Z →L[𝕜] Y).comp (D₂F p)
  have hG_zero : G (x₀, y₀) = 0 := by
    ext v
    simp only [G, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, ← hL, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, sub_self, zero_apply]
  have hG_cont : ContinuousAt G (x₀, y₀) := by
    have hcomp : ContinuousAt (fun p ↦ (L.symm : Z →L[𝕜] Y).comp (D₂F p)) (x₀, y₀) :=
      ((ContinuousLinearMap.compL 𝕜 Y Z Y) (L.symm : Z →L[𝕜] Y)).continuous.continuousAt.comp
        hD₂F_cont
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
  have hres_cont : ContinuousAt (fun x ↦ ‖L.symm (F (x, y₀))‖) x₀ :=
    continuous_norm.continuousAt.comp (L.symm.continuous.continuousAt.comp hF_slice)
  have hres_nhds : {x : X | ‖L.symm (F (x, y₀))‖ < r / 2} ∈ 𝓝 x₀ := by
    have hmem : ‖L.symm (F (x₀, y₀))‖ < r / 2 := by
      simp only [hF0, map_zero, norm_zero]
      linarith
    exact hres_cont.preimage_mem_nhds (isOpen_Iio.mem_nhds hmem)
  rcases mem_nhds_iff.1 hres_nhds with ⟨W₂, hW₂_sub, hW₂_open, hx₀W₂⟩
  let N₁ : Set X := W₁ ∩ W₂
  have hN₁_open : IsOpen N₁ := hW₁_open.inter hW₂_open
  have hx₀N₁ : x₀ ∈ N₁ := ⟨hx₀W₁, hx₀W₂⟩
  have hN₁U : N₁ ⊆ U := inter_subset_left.trans hW₁U
  have hex : ∀ x ∈ N₁,
      ∃ y' ∈ ball y₀ r,
        F (x, y') = 0 ∧
        (∀ y ∈ closedBall y₀ r, F (x, y) = 0 → y = y') ∧
        (∀ y ∈ closedBall y₀ r,
          (2 / 3 : ℝ) * ‖L.symm (F (x, y))‖ ≤ ‖y' - y‖ ∧
          ‖y' - y‖ ≤ 2 * ‖L.symm (F (x, y))‖) := fun x hx ↦
    exists_unique_zero_newton_contraction L hr_pos
      (fun y hy ↦ hderiv (x, y) ⟨hN₁U hx, hrV hy⟩)
      (hG_le x hx.1)
      (hW₂_sub hx.2)
  classical
  let g : X → Y := fun x ↦ if hx : x ∈ N₁ then (hex x hx).choose else y₀
  have hg_spec : ∀ x (hx : x ∈ N₁),
      g x ∈ ball y₀ r ∧
      F (x, g x) = 0 ∧
      (∀ y ∈ closedBall y₀ r, F (x, y) = 0 → y = g x) ∧
      (∀ y ∈ closedBall y₀ r,
        (2 / 3 : ℝ) * ‖L.symm (F (x, y))‖ ≤ ‖g x - y‖ ∧
        ‖g x - y‖ ≤ 2 * ‖L.symm (F (x, y))‖) := fun x hx ↦ by
    simpa only [g, dite_eq_left hx] using (hex x hx).choose_spec
  have hg_ball : ∀ x ∈ N₁, g x ∈ ball y₀ r := fun x hx ↦ (hg_spec x hx).1
  have hg_zero : ∀ x ∈ N₁, F (x, g x) = 0 := fun x hx ↦ (hg_spec x hx).2.1
  have hg_uniq : ∀ x ∈ N₁, ∀ y ∈ closedBall y₀ r, F (x, y) = 0 → y = g x :=
    fun x hx ↦ (hg_spec x hx).2.2.1
  have hg_bounds : ∀ x ∈ N₁, ∀ y ∈ closedBall y₀ r,
      (2 / 3 : ℝ) * ‖L.symm (F (x, y))‖ ≤ ‖g x - y‖ ∧
      ‖g x - y‖ ≤ 2 * ‖L.symm (F (x, y))‖ :=
    fun x hx ↦ (hg_spec x hx).2.2.2
  have hg_x₀ : g x₀ = y₀ :=
    (hg_uniq x₀ hx₀N₁ y₀ (mem_closedBall_self hr_pos.le) hF0).symm
  have hg_cont_at : ∀ x₁ ∈ N₁, ContinuousAt (fun x ↦ F (x, g x₁)) x₁ → ContinuousAt g x₁ := by
    intro x₁ hx₁ hslice
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hLslice : ContinuousAt (fun x ↦ L.symm (F (x, g x₁))) x₁ :=
      L.symm.continuous.continuousAt.comp hslice
    have hδ : ∀ᶠ x in 𝓝 x₁, dist (L.symm (F (x, g x₁))) (L.symm (F (x₁, g x₁))) < ε / 2 :=
      (Metric.tendsto_nhds.1 hLslice.tendsto) (ε / 2) (half_pos hε)
    filter_upwards [hδ, hN₁_open.mem_nhds hx₁] with x hx_dist hxN₁
    have hbound := (hg_bounds x hxN₁ (g x₁) (ball_subset_closedBall (hg_ball x₁ hx₁))).2
    rw [dist_eq_norm, hg_zero x₁ hx₁, map_zero, sub_zero] at hx_dist
    rw [dist_eq_norm]
    linarith
  have hg_cont_x₀ : ContinuousAt g x₀ := by
    apply hg_cont_at x₀ hx₀N₁
    simpa [hg_x₀] using hF_slice
  exact ⟨N₁, r, g, hN₁_open, hx₀N₁, hN₁U, hr_pos, hrV, hg_x₀, hg_cont_x₀,
    fun x hx ↦ ⟨hg_ball x hx, hg_zero x hx⟩, hg_uniq, hg_bounds, hg_cont_at⟩

end PointwiseImplicit

/-! ### 3. Metric-Parameter Quantitative Implicit Branch and Rate Transfer -/

section MetricParameter

variable {𝕜 : Type*} [RCLike 𝕜]
  {X : Type*} [MetricSpace X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- Metric-space specialization of `exists_implicit_function_continuousAt`:
produces explicit radii $\varepsilon_0 > 0$ and $r > 0$ with $B(x_0, \varepsilon_0) \subseteq U$
and $\overline{B}(y_0, r) \subseteq V$, together with an implicit branch $g : X \to Y$ continuous
at $x_0$ satisfying $g(x_0) = y_0$, local uniqueness on $\overline{B}(y_0, r)$, and the two-sided
quantitative residual bound
$\frac{2}{3}\|L^{-1}(F(x, y_0))\| \le \|g(x) - y_0\| \le 2\|L^{-1}\|\|F(x, y_0)\|$. -/
theorem exists_implicit_function_ball_continuousAt
    {U : Set X} {V : Set Y} {x₀ : X} {y₀ : Y}
    {F : X × Y → Z} {D₂F : X × Y → (Y →L[𝕜] Z)}
    (hU : IsOpen U) (hV : IsOpen V) (hx₀ : x₀ ∈ U) (hy₀ : y₀ ∈ V)
    (hF_slice : ContinuousAt (fun x ↦ F (x, y₀)) x₀)
    (hF0 : F (x₀, y₀) = 0)
    (hderiv : ∀ p ∈ U ×ˢ V, HasFDerivAt (fun y ↦ F (p.1, y)) (D₂F p) p.2)
    (hD₂F_cont : ContinuousAt D₂F (x₀, y₀))
    (L : Y ≃L[𝕜] Z) (hL : (L : Y →L[𝕜] Z) = D₂F (x₀, y₀)) :
    ∃ (ε₀ : ℝ) (r : ℝ) (g : X → Y),
      0 < ε₀ ∧ ball x₀ ε₀ ⊆ U ∧
      0 < r ∧ closedBall y₀ r ⊆ V ∧
      g x₀ = y₀ ∧ ContinuousAt g x₀ ∧
      (∀ x ∈ ball x₀ ε₀,
        g x ∈ ball y₀ r ∧
        F (x, g x) = 0 ∧
        (∀ y ∈ closedBall y₀ r, F (x, y) = 0 → y = g x) ∧
        (2 / 3 : ℝ) * ‖L.symm (F (x, y₀))‖ ≤ ‖g x - y₀‖ ∧
        ‖g x - y₀‖ ≤ 2 * ‖(L.symm : Z →L[𝕜] Y)‖ * ‖F (x, y₀)‖) := by
  obtain ⟨N₁, r, g, hN₁_open, hx₀N₁, hN₁U, hr_pos, hrV, hgx₀, hg_cont, hg_sol, hg_uniq,
      hg_bounds, -⟩ :=
    exists_implicit_function_continuousAt hU hV hx₀ hy₀ hF_slice hF0 hderiv hD₂F_cont L hL
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 hN₁_open x₀ hx₀N₁
  refine ⟨ε₀, r, g, hε₀, hball.trans hN₁U, hr_pos, hrV, hgx₀, hg_cont, fun x hx ↦ ?_⟩
  have hxN₁ : x ∈ N₁ := hball hx
  obtain ⟨hg_ball, hg_zero⟩ := hg_sol x hxN₁
  obtain ⟨hlower, hupper⟩ := hg_bounds x hxN₁ y₀ (mem_closedBall_self hr_pos.le)
  have hop : ‖L.symm (F (x, y₀))‖ ≤ ‖(L.symm : Z →L[𝕜] Y)‖ * ‖F (x, y₀)‖ :=
    (L.symm : Z →L[𝕜] Y).le_opNorm (F (x, y₀))
  exact ⟨hg_ball, hg_zero, hg_uniq x hxN₁, hlower, by linarith⟩

/-- Quantitative asymptotic rate transfer for the metric-parameter implicit function theorem:
if $\|F(x, y_0)\| \le C \psi(x)$ on the punctured ball $0 < d(x, x_0) < \delta$ for some
$\delta > 0$ and $C \in \mathbb{R}$, then on a smaller punctured ball
$0 < d(x, x_0) < \varepsilon_1$ the locally unique implicit branch satisfies
$\|g(x) - y_0\| \le 2 \|L^{-1}\| C \psi(x)$. -/
theorem exists_implicit_function_ball_rate_transfer
    {U : Set X} {V : Set Y} {x₀ : X} {y₀ : Y}
    {F : X × Y → Z} {D₂F : X × Y → (Y →L[𝕜] Z)}
    (hU : IsOpen U) (hV : IsOpen V) (hx₀ : x₀ ∈ U) (hy₀ : y₀ ∈ V)
    (hF_slice : ContinuousAt (fun x ↦ F (x, y₀)) x₀)
    (hF0 : F (x₀, y₀) = 0)
    (hderiv : ∀ p ∈ U ×ˢ V, HasFDerivAt (fun y ↦ F (p.1, y)) (D₂F p) p.2)
    (hD₂F_cont : ContinuousAt D₂F (x₀, y₀))
    (L : Y ≃L[𝕜] Z) (hL : (L : Y →L[𝕜] Z) = D₂F (x₀, y₀))
    {ψ : X → ℝ} {δ C : ℝ} (hδ : 0 < δ)
    (hrate : ∀ x, 0 < dist x x₀ → dist x x₀ < δ → ‖F (x, y₀)‖ ≤ C * ψ x) :
    ∃ (ε₁ : ℝ) (r : ℝ) (g : X → Y),
      0 < ε₁ ∧ ball x₀ ε₁ ⊆ U ∧
      0 < r ∧ closedBall y₀ r ⊆ V ∧
      g x₀ = y₀ ∧ ContinuousAt g x₀ ∧
      (∀ x ∈ ball x₀ ε₁,
        g x ∈ ball y₀ r ∧
        F (x, g x) = 0 ∧
        (∀ y ∈ closedBall y₀ r, F (x, y) = 0 → y = g x) ∧
        (2 / 3 : ℝ) * ‖L.symm (F (x, y₀))‖ ≤ ‖g x - y₀‖ ∧
        ‖g x - y₀‖ ≤ 2 * ‖(L.symm : Z →L[𝕜] Y)‖ * ‖F (x, y₀)‖) ∧
      (∀ x, 0 < dist x x₀ → dist x x₀ < ε₁ →
        ‖g x - y₀‖ ≤ 2 * ‖(L.symm : Z →L[𝕜] Y)‖ * C * ψ x) := by
  obtain ⟨ε₀, r, g, hε₀, hballU, hr_pos, hrV, hgx₀, hg_cont, hg_prop⟩ :=
    exists_implicit_function_ball_continuousAt hU hV hx₀ hy₀ hF_slice hF0 hderiv hD₂F_cont L hL
  let ε₁ : ℝ := min ε₀ δ
  have hε₁ : 0 < ε₁ := lt_min hε₀ hδ
  have hsub : ball x₀ ε₁ ⊆ ball x₀ ε₀ := ball_subset_ball (min_le_left ε₀ δ)
  refine ⟨ε₁, r, g, hε₁, hsub.trans hballU, hr_pos, hrV, hgx₀, hg_cont,
    fun x hx ↦ hg_prop x (hsub hx), ?_⟩
  intro x hpos hlt
  have hx_ball : x ∈ ball x₀ ε₀ := hsub (mem_ball.2 hlt)
  have hx_δ : dist x x₀ < δ := lt_of_lt_of_le hlt (min_le_right ε₀ δ)
  have hupper := (hg_prop x hx_ball).2.2.2.2
  have hFbound : ‖F (x, y₀)‖ ≤ C * ψ x := hrate x hpos hx_δ
  have hnonneg : 0 ≤ 2 * ‖(L.symm : Z →L[𝕜] Y)‖ := by positivity
  calc
    ‖g x - y₀‖ ≤ 2 * ‖(L.symm : Z →L[𝕜] Y)‖ * ‖F (x, y₀)‖ := hupper
    _ ≤ 2 * ‖(L.symm : Z →L[𝕜] Y)‖ * (C * ψ x) :=
      mul_le_mul_of_nonneg_left hFbound hnonneg
    _ = 2 * ‖(L.symm : Z →L[𝕜] Y)‖ * C * ψ x := by ring

end MetricParameter

/-! ### 4. Discontinuous-Parameter Witness and Hypothesis Sharpness -/

section Witnesses

/-- Indicator function of the rationals in $\mathbb{R}$, taking value $1$ on rational reals and $0$
on irrational reals. -/
private def ratIndicator (x : ℝ) : ℝ :=
  Set.indicator (Set.range ((↑) : ℚ → ℝ)) (fun _ ↦ (1 : ℝ)) x

private lemma ratIndicator_of_rat (q : ℚ) : ratIndicator (q : ℝ) = 1 := by
  simp [ratIndicator]

private lemma ratIndicator_of_irrational {x : ℝ} (hx : Irrational x) : ratIndicator x = 0 := by
  have hmem : x ∉ Set.range ((↑) : ℚ → ℝ) := hx
  simp [ratIndicator, hmem]

private lemma abs_ratIndicator_le_one (x : ℝ) : |ratIndicator x| ≤ 1 := by
  classical
  by_cases hx : x ∈ Set.range ((↑) : ℚ → ℝ)
  · simp [ratIndicator, hx]
  · simp [ratIndicator, hx]

/-- Positive witness strictly separating `exists_implicit_function_continuousAt` from
joint-continuity implicit function theorems: for
$F(x, y) = y - x^2 \mathbf{1}_{\mathbb{Q}}(x)$ on $\mathbb{R} \times \mathbb{R}$,
`exists_implicit_function_continuousAt` applies at $(0, 0)$ with $D_2 F(x, y) = \mathrm{id}$ and
produces a neighborhood $N_1$ of $0$ on which the unique implicit branch is
$g(x) = x^2 \mathbf{1}_{\mathbb{Q}}(x)$, satisfying $|g(x)| \le x^2$ and `ContinuousAt g 0`. -/
theorem exists_implicit_function_dirichlet_witness :
    ∃ (N₁ : Set ℝ) (r : ℝ) (g : ℝ → ℝ),
      IsOpen N₁ ∧ (0 : ℝ) ∈ N₁ ∧ 0 < r ∧
      g 0 = 0 ∧ ContinuousAt g 0 ∧
      (∀ x ∈ N₁,
        g x ∈ ball (0 : ℝ) r ∧
        g x = x ^ 2 * Set.indicator (Set.range ((↑) : ℚ → ℝ)) (fun _ ↦ (1 : ℝ)) x ∧
        |g x| ≤ x ^ 2) := by
  let F : ℝ × ℝ → ℝ := fun p ↦ p.2 - p.1 ^ 2 * ratIndicator p.1
  let D₂F : ℝ × ℝ → (ℝ →L[ℝ] ℝ) := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  have hF0 : F (0, 0) = 0 := by simp [F]
  have hF_slice : ContinuousAt (fun x : ℝ ↦ F (x, 0)) 0 := by
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    rw [Metric.eventually_nhds_iff]
    refine ⟨min 1 ε, lt_min zero_lt_one hε, fun x hx ↦ ?_⟩
    rw [dist_zero_right, Real.norm_eq_abs] at hx
    have hx1 : |x| < 1 := lt_of_lt_of_le hx (min_le_left 1 ε)
    have hxε : |x| < ε := lt_of_lt_of_le hx (min_le_right 1 ε)
    rw [hF0, dist_zero_right, Real.norm_eq_abs]
    simp only [F, zero_sub, abs_neg, abs_mul, abs_pow]
    have hsq : |x| ^ 2 ≤ |x| := by nlinarith [abs_nonneg x]
    have hind : |ratIndicator x| ≤ 1 := abs_ratIndicator_le_one x
    nlinarith [sq_nonneg |x|]
  have hderiv : ∀ p ∈ (univ : Set ℝ) ×ˢ (univ : Set ℝ),
      HasFDerivAt (fun y ↦ F (p.1, y)) (D₂F p) p.2 := fun p _ ↦
    (hasFDerivAt_id p.2).sub_const (p.1 ^ 2 * ratIndicator p.1)
  have hD₂F_cont : ContinuousAt D₂F (0, 0) := continuousAt_const
  obtain ⟨N₁, r, g, hN₁_open, h0N₁, -, hr_pos, -, hg0, hg_cont, hg_sol, -, -, -⟩ :=
    exists_implicit_function_continuousAt isOpen_univ isOpen_univ (mem_univ 0) (mem_univ 0)
      hF_slice hF0 hderiv hD₂F_cont (ContinuousLinearEquiv.refl ℝ ℝ) rfl
  refine ⟨N₁, r, g, hN₁_open, h0N₁, hr_pos, hg0, hg_cont, fun x hx ↦ ?_⟩
  obtain ⟨hg_ball, hFgx⟩ := hg_sol x hx
  have hgx_eq : g x = x ^ 2 * ratIndicator x := sub_eq_zero.1 hFgx
  have hgx_abs : |g x| ≤ x ^ 2 := by
    rw [hgx_eq, abs_mul, abs_of_nonneg (sq_nonneg x)]
    nlinarith [sq_nonneg x, abs_ratIndicator_le_one x]
  exact ⟨hg_ball, hgx_eq, hgx_abs⟩

/-- The witness $F(x, y) = y - x^2 \mathbf{1}_{\mathbb{Q}}(x)$ is discontinuous at $(x, y)$ for
every $x \neq 0$ and every $y \in \mathbb{R}$, confirming strict separation from joint-continuity
implicit function theorems. -/
theorem not_continuousAt_dirichlet_witness :
    ∀ x : ℝ, x ≠ 0 → ∀ y : ℝ,
      ¬ ContinuousAt
          (fun p : ℝ × ℝ ↦
            p.2 - p.1 ^ 2 * Set.indicator (Set.range ((↑) : ℚ → ℝ)) (fun _ ↦ (1 : ℝ)) p.1)
          (x, y) := by
  intro x hx y hcont
  let F : ℝ × ℝ → ℝ := fun p ↦ p.2 - p.1 ^ 2 * ratIndicator p.1
  have hslice : ContinuousAt (fun t : ℝ ↦ F (t, y)) x :=
    ContinuousAt.comp (g := F) (f := fun t : ℝ ↦ (t, y)) hcont
      (continuousAt_id.prodMk continuousAt_const)
  have hpos : (0 : ℝ) < x ^ 2 := sq_pos_of_ne_zero hx
  have hδ_ev : ∀ᶠ t in 𝓝 x, |F (t, y) - F (x, y)| < x ^ 2 / 4 := by
    have h := (Metric.tendsto_nhds.1 hslice.tendsto) (x ^ 2 / 4) (by linarith)
    filter_upwards [h] with t ht
    simpa [Real.dist_eq] using ht
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.1 hδ_ev
  have hsq_cont : ContinuousAt (fun t : ℝ ↦ t ^ 2) x := (continuous_pow 2).continuousAt
  have hsq_ev : ∀ᶠ t in 𝓝 x, |t ^ 2 - x ^ 2| < x ^ 2 / 4 := by
    have h := (Metric.tendsto_nhds.1 hsq_cont.tendsto) (x ^ 2 / 4) (by linarith)
    filter_upwards [h] with t ht
    simpa [Real.dist_eq] using ht
  obtain ⟨δ', hδ'_pos, hsq_ball⟩ := Metric.eventually_nhds_iff.1 hsq_ev
  let η : ℝ := min δ δ'
  have hη_pos : 0 < η := lt_min hδ_pos hδ'_pos
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show x - η < x + η by linarith)
  have hq_dist : dist (q : ℝ) x < η := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hq_F : |F (q, y) - F (x, y)| < x ^ 2 / 4 :=
    hball (lt_of_lt_of_le hq_dist (min_le_left δ δ'))
  have hq_sq : |(q : ℝ) ^ 2 - x ^ 2| < x ^ 2 / 4 :=
    hsq_ball (lt_of_lt_of_le hq_dist (min_le_right δ δ'))
  obtain ⟨z, hz_irr, hz_lo, hz_hi⟩ := exists_irrational_btwn (show x - η < x + η by linarith)
  have hz_dist : dist z x < η := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hz_F : |F (z, y) - F (x, y)| < x ^ 2 / 4 :=
    hball (lt_of_lt_of_le hz_dist (min_le_left δ δ'))
  have hFq : F (q, y) = y - (q : ℝ) ^ 2 := by simp [F, ratIndicator_of_rat]
  have hFz : F (z, y) = y := by simp [F, ratIndicator_of_irrational hz_irr]
  have hdiff_lt : |F (z, y) - F (q, y)| < x ^ 2 / 2 := by
    have htri : |F (z, y) - F (q, y)| ≤ |F (z, y) - F (x, y)| + |F (q, y) - F (x, y)| := by
      calc
        |F (z, y) - F (q, y)| = |(F (z, y) - F (x, y)) - (F (q, y) - F (x, y))| := by
          congr 1; ring
        _ ≤ |F (z, y) - F (x, y)| + |F (q, y) - F (x, y)| := abs_sub _ _
    linarith
  have hdiff_eq : |F (z, y) - F (q, y)| = (q : ℝ) ^ 2 := by
    rw [hFz, hFq]
    have hsub : y - (y - (q : ℝ) ^ 2) = (q : ℝ) ^ 2 := by ring
    rw [hsub, abs_of_nonneg (sq_nonneg (q : ℝ))]
  have hq_sq_ge : x ^ 2 - x ^ 2 / 4 < (q : ℝ) ^ 2 := by
    have h1 := (abs_lt.1 hq_sq).1
    linarith
  linarith

/-- Sharpness counterexample for continuity of $D_2 F$ at $(x_0, y_0)$:
for $F(x, y) = y$ if $x = 0$ and $0$ if $x \neq 0$, the basepoint slice $x \mapsto F(x, 0)$ is
identically $0$ (hence smooth), $F(0, 0) = 0$, every vertical slice $y \mapsto F(x, y)$ has
Fréchet derivative $D_2 F(x, y)$ with $D_2 F(0, 0) = \mathrm{id}_{\mathbb{R}}$ invertible, $D_2 F$
is discontinuous at $(0, 0)$, and local uniqueness of zeros fails on every open neighborhood of
$0$ and every closed ball $\overline{B}(0, r)$ with $r > 0$. -/
theorem not_unique_zero_discontinuous_deriv_witness :
    let F : ℝ × ℝ → ℝ := fun p ↦ if p.1 = 0 then p.2 else 0
    let D₂F : ℝ × ℝ → (ℝ →L[ℝ] ℝ) := fun p ↦ if p.1 = 0 then ContinuousLinearMap.id ℝ ℝ else 0
    (∀ x : ℝ, F (x, 0) = 0) ∧
    (∀ p : ℝ × ℝ, HasFDerivAt (fun y ↦ F (p.1, y)) (D₂F p) p.2) ∧
    D₂F (0, 0) = ContinuousLinearMap.id ℝ ℝ ∧
    ¬ ContinuousAt D₂F (0, 0) ∧
    (∀ (N₁ : Set ℝ) (r : ℝ), IsOpen N₁ → (0 : ℝ) ∈ N₁ → 0 < r →
      ∃ x ∈ N₁, ∃ y₁ ∈ closedBall (0 : ℝ) r, ∃ y₂ ∈ closedBall (0 : ℝ) r,
        F (x, y₁) = 0 ∧ F (x, y₂) = 0 ∧ y₁ ≠ y₂) := by
  refine ⟨fun x ↦ by simp, ?_, by simp, ?_, ?_⟩
  · intro p
    by_cases hx : p.1 = 0
    · simp only [hx, ↓reduceIte]
      exact hasFDerivAt_id p.2
    · simp only [hx, ↓reduceIte]
      exact hasFDerivAt_const (0 : ℝ) p.2
  · intro hcont
    have hslice :
        ContinuousAt (fun x : ℝ ↦ if x = 0 then ContinuousLinearMap.id ℝ ℝ else 0) 0 :=
      ContinuousAt.comp
        (g := fun p : ℝ × ℝ ↦ if p.1 = 0 then ContinuousLinearMap.id ℝ ℝ else 0)
        (f := fun x : ℝ ↦ (x, (0 : ℝ))) hcont
        (continuousAt_id.prodMk continuousAt_const)
    have hδ_ev := (Metric.tendsto_nhds.1 hslice.tendsto) (1 / 2 : ℝ) (by norm_num)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.1 hδ_ev
    have hdist_x : dist (δ / 2) (0 : ℝ) < δ := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos)]
      linarith
    have hlt := hball hdist_x
    have hx_ne : δ / 2 ≠ 0 := ne_of_gt (half_pos hδ_pos)
    simp only [hx_ne, ↓reduceIte, dist_eq_norm, zero_sub, norm_neg,
      ContinuousLinearMap.norm_id] at hlt
    norm_num at hlt
  · intro N₁ r hN₁_open h0N₁ hr
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hN₁_open 0 h0N₁
    have hx_mem : ε / 2 ∈ N₁ := by
      apply hball
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      linarith
    have hx_ne : ε / 2 ≠ 0 := ne_of_gt (half_pos hε)
    have hy₂_mem : r / 2 ∈ closedBall (0 : ℝ) r := by
      rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      linarith
    exact ⟨ε / 2, hx_mem, 0, mem_closedBall_self hr.le, r / 2, hy₂_mem,
      by simp [hx_ne], by simp [hx_ne], ne_of_lt (half_pos hr)⟩

end Witnesses

end ImplicitFunction
