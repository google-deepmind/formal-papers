/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.MaximumPrinciple.NeedleVariation
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke

import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Mayer Value Function, Dynamic Programming, Free-Endpoint PMP, and Clarke–Vinter Sensitivity

Reachable sets, optimal value function, Bellman dynamic programming, spatial Lipschitz regularity,
infinite-dimensional normal free-endpoint Pontryagin Maximum Principle, and Clarke–Vinter costate /
generalized-gradient sensitivity (Clarke & Vinter, *SIAM J. Control Optim.* 25(5), 1291–1311, 1987)
for autonomous nonlinear Mayer optimal control problems governed by regular $C^1$ vector fields.

## Main declarations

* `Dynamics.mayerReachableSet`, `Dynamics.mayerValueFun`, `Dynamics.mayerValueFun_le_terminal_cost`,
  `Dynamics.le_mayerValueFun_iff`, `Dynamics.mayerValueFun_eq_iff_forall_le`.
* `Dynamics.EkelandControl.restrictIcc`, `Dynamics.EkelandControl.concat`,
  `Dynamics.controlTraj_restrict_left`, `Dynamics.controlTraj_restrict_right`,
  `Dynamics.controlTraj_concat_left`, `Dynamics.controlTraj_concat_right`,
  `Dynamics.mayerReachableSet_eq_iUnion`.
* `Dynamics.mayerValueFun_le_along_traj`, `Dynamics.mayerValueFun_eq_sInf_step`,
  `Dynamics.optimal_restrict_of_optimal`, `Dynamics.mayerValueFun_eq_along_optimal`,
  `Dynamics.abs_mayerValueFun_sub_le_of_lipschitzOnWith`, `Dynamics.lipschitzWith_mayerValueFun`,
  `Dynamics.isLocallyLipschitzAt_mayerValueFun`.
* `Dynamics.pontryagin_maximum_principle_freeEndpoint_of_isLocalMin`,
  `Dynamics.pontryagin_maximum_principle_freeEndpoint`,
  `Dynamics.neg_costate_mem_clarkeGradSubdiff_mayerValueFun`,
  `Dynamics.neg_costate_eq_of_hasGradientAt_mayerValueFun`,
  `Dynamics.neg_costate_eq_gradient_mayerValueFun`.
* `Dynamics.mayerValueFun_scalar_integrator_smooth_witness`,
  `Dynamics.not_differentiableAt_mayerValueFun_scalar_integrator_neg_sq`,
  `Dynamics.clarkeGradSubdiff_mayerValueFun_scalar_integrator_neg_sq_witness`.

## References

* Getachew K. Befekadu, *On characterizing optimal learning trajectories in a class of learning
  problems*, arXiv:2501.16521 (2025) (source licensed under CC BY 4.0).
-/

public section
open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Dynamics

/-! ### Mayer reachable set and value function -/
section ReachableAndValueBanach
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {U : Type*} [TopologicalSpace U] {f : E × U → E} {M L a b t : ℝ}

/-- The **Mayer terminal reachable set** at time `b` from `(a, x₀)` (`a ≤ b`). -/
@[expose] noncomputable def mayerReachableSet (hf : IsRegularControlField f M L) (hab : a ≤ b)
    (x₀ : E) : Set E := Set.range fun u : EkelandControl a b U ↦ controlTraj hf hab x₀ u b

/-- Definitional unfolding of `Dynamics.mayerReachableSet`. -/
theorem mayerReachableSet_def (hf : IsRegularControlField f M L) (hab : a ≤ b) (x₀ : E) :
    mayerReachableSet hf hab x₀ = Set.range fun u ↦ controlTraj hf hab x₀ u b := rfl

@[simp, grind =] theorem mem_mayerReachableSet_iff {hf : IsRegularControlField f M L} {hab : a ≤ b}
    {x₀ y : E} : y ∈ mayerReachableSet hf hab x₀ ↔
      ∃ u : EkelandControl a b U, controlTraj hf hab x₀ u b = y := Iff.rfl

/-- Every admissible terminal state `controlTraj hf hab x₀ u b` lies in `mayerReachableSet`. -/
theorem controlTraj_terminal_mem_mayerReachableSet (hf : IsRegularControlField f M L) (hab : a ≤ b)
    (x₀ : E) (u : EkelandControl a b U) :
    controlTraj hf hab x₀ u b ∈ mayerReachableSet hf hab x₀ := ⟨u, rfl⟩

/-- When `U` is nonempty, `mayerReachableSet hf hab x₀` is nonempty. -/
theorem nonempty_mayerReachableSet [Nonempty U] (hf : IsRegularControlField f M L) (hab : a ≤ b)
    (x₀ : E) : (mayerReachableSet hf hab x₀).Nonempty :=
  let ⟨v⟩ := ‹Nonempty U›
  ⟨_, controlTraj_terminal_mem_mayerReachableSet hf hab x₀ (EkelandControl.const a b v)⟩

/-- On a zero-length horizon `[a, a]` with `[Nonempty U]`, `mayerReachableSet` is `{x₀}`. -/
@[simp] theorem mayerReachableSet_self [Nonempty U] (hf : IsRegularControlField f M L) (a : ℝ)
    (x₀ : E) : mayerReachableSet hf (le_refl a) x₀ = {x₀} := by
  ext y; rw [mem_mayerReachableSet_iff, mem_singleton_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ by rw [← hu, controlTraj_initial], fun hy ↦ ?_⟩
  obtain ⟨v⟩ := ‹Nonempty U›; exact ⟨EkelandControl.const a a v, by rw [controlTraj_initial, hy]⟩

/-- Displacement bound along a controlled trajectory: `‖x(t) - x₀‖ ≤ M * (t - a)` on `[a, b]`. -/
theorem norm_controlTraj_sub_initial_le (hf : IsRegularControlField f M L) (hab : a ≤ b) (x₀ : E)
    (u : EkelandControl a b U) (ht : t ∈ Icc a b) :
    ‖controlTraj hf hab x₀ u t - x₀‖ ≤ M * (t - a) := by
  rw [controlTraj_eq_add_intervalIntegral hf hab x₀ u t ht, add_sub_cancel_left]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦
    hf.norm_le (controlTraj hf hab x₀ u s) (u.rep s)).trans_eq
    (by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)])

/-- Every state in `mayerReachableSet hf hab x₀` lies within distance `M * (b - a)` of `x₀`. -/
theorem norm_sub_le_of_mem_mayerReachableSet {hf : IsRegularControlField f M L} {hab : a ≤ b}
    {x₀ y : E} (hy : y ∈ mayerReachableSet hf hab x₀) : ‖y - x₀‖ ≤ M * (b - a) := by
  obtain ⟨u, rfl⟩ := hy; exact norm_controlTraj_sub_initial_le hf hab x₀ u (right_mem_Icc.mpr hab)

/-- Inclusion of `mayerReachableSet hf hab x₀` in `Metric.closedBall x₀ (M * (b - a))`. -/
theorem subset_closedBall_mayerReachableSet (hf : IsRegularControlField f M L) (hab : a ≤ b)
    (x₀ : E) : mayerReachableSet hf hab x₀ ⊆ Metric.closedBall x₀ (M * (b - a)) := fun _ hy ↦ by
  rw [Metric.mem_closedBall, dist_eq_norm]; exact norm_sub_le_of_mem_mayerReachableSet hy

/-- The **Mayer value function** `V(t, x)` for terminal time `b` and terminal cost `Φ : E → ℝ`,
equal to `sInf (Φ '' mayerReachableSet hf htb x)` for `t ≤ b` and `Φ x` for `b < t`. -/
@[expose] noncomputable def mayerValueFun (hf : IsRegularControlField f M L) (Φ : E → ℝ)
    (b t : ℝ) (x : E) : ℝ :=
  if htb : t ≤ b then sInf (Φ '' mayerReachableSet hf htb x) else Φ x

/-- Definitional unfolding of `Dynamics.mayerValueFun`. -/
theorem mayerValueFun_def (hf : IsRegularControlField f M L) (Φ : E → ℝ) (b t : ℝ) (x : E) :
    mayerValueFun hf Φ b t x =
      if htb : t ≤ b then sInf (Φ '' mayerReachableSet hf htb x) else Φ x := rfl

/-- Formula for `mayerValueFun` when `t ≤ b`. -/
theorem mayerValueFun_of_le (hf : IsRegularControlField f M L) (Φ : E → ℝ) (htb : t ≤ b) (x : E) :
    mayerValueFun hf Φ b t x = sInf (Φ '' mayerReachableSet hf htb x) := by
  rw [mayerValueFun_def]; simp only [htb, ↓reduceDIte]

/-- Formula for `mayerValueFun` when `b < t`. -/
theorem mayerValueFun_of_gt (hf : IsRegularControlField f M L) (Φ : E → ℝ) (hbt : b < t) (x : E) :
    mayerValueFun hf Φ b t x = Φ x := by
  rw [mayerValueFun_def]; simp only [hbt.not_ge, ↓reduceDIte]

/-- Terminal boundary condition `mayerValueFun hf Φ b b x = Φ x` under `[Nonempty U]`. -/
@[simp, grind =] theorem mayerValueFun_terminal [Nonempty U] (hf : IsRegularControlField f M L)
    (Φ : E → ℝ) (b : ℝ) (x : E) : mayerValueFun hf Φ b b x = Φ x := by
  rw [mayerValueFun_of_le hf Φ le_rfl x, mayerReachableSet_self, image_singleton, csInf_singleton]

/-- `Φ '' mayerReachableSet hf htb x` is bounded below whenever `Φ` is bounded below on
`Metric.closedBall x (M * (b - t))`. -/
theorem bddBelow_image_mayerReachableSet_of_closedBall (hf : IsRegularControlField f M L)
    {Φ : E → ℝ} (htb : t ≤ b) {x : E}
    (hbdd : BddBelow (Φ '' Metric.closedBall x (M * (b - t)))) :
    BddBelow (Φ '' mayerReachableSet hf htb x) :=
  hbdd.mono (image_mono (subset_closedBall_mayerReachableSet hf htb x))

/-- `Φ '' mayerReachableSet hf htb x` is bounded below whenever `Φ` is `K`-Lipschitz on
`Metric.closedBall x (M * (b - t))`. -/
theorem bddBelow_image_mayerReachableSet_of_lipschitzOnWith (hf : IsRegularControlField f M L)
    {Φ : E → ℝ} {K : ℝ≥0} (htb : t ≤ b) {x : E}
    (hΦ : LipschitzOnWith K Φ (Metric.closedBall x (M * (b - t)))) :
    BddBelow (Φ '' mayerReachableSet hf htb x) := by
  refine bddBelow_image_mayerReachableSet_of_closedBall hf htb ⟨Φ x - (K : ℝ) * (M * (b - t)), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hx := Metric.mem_closedBall_self (x := x) (mul_nonneg hf.nonneg_bound (sub_nonneg.mpr htb))
  have hd := (hΦ.dist_le_mul x hx y hy).trans
    (mul_le_mul_of_nonneg_left (by rwa [dist_comm, ← Metric.mem_closedBall]) K.val_nonneg)
  rw [Real.dist_eq] at hd; linarith [(le_abs_self _).trans hd]

/-- `Φ '' mayerReachableSet hf htb x` is bounded below whenever `Φ` is globally `K`-Lipschitz. -/
theorem bddBelow_image_mayerReachableSet_of_lipschitzWith (hf : IsRegularControlField f M L)
    {Φ : E → ℝ} {K : ℝ≥0} (htb : t ≤ b) (hΦ : LipschitzWith K Φ) (x : E) :
    BddBelow (Φ '' mayerReachableSet hf htb x) :=
  bddBelow_image_mayerReachableSet_of_lipschitzOnWith hf htb hΦ.lipschitzOnWith

/-- Under `BddBelow`, `mayerValueFun` is bounded above by every admissible terminal cost. -/
theorem mayerValueFun_le_terminal_cost (hf : IsRegularControlField f M L) {Φ : E → ℝ}
    (htb : t ≤ b) {x : E} (hbdd : BddBelow (Φ '' mayerReachableSet hf htb x))
    (u : EkelandControl t b U) : mayerValueFun hf Φ b t x ≤ Φ (controlTraj hf htb x u b) := by
  rw [mayerValueFun_of_le hf Φ htb x]
  exact csInf_le hbdd ⟨_, controlTraj_terminal_mem_mayerReachableSet hf htb x u, rfl⟩

/-- Greatest-lower-bound characterization of `c ≤ mayerValueFun hf Φ b t x`. -/
theorem le_mayerValueFun_iff [Nonempty U] (hf : IsRegularControlField f M L) {Φ : E → ℝ} {c : ℝ}
    (htb : t ≤ b) {x : E} (hbdd : BddBelow (Φ '' mayerReachableSet hf htb x)) :
    c ≤ mayerValueFun hf Φ b t x ↔ ∀ u : EkelandControl t b U, c ≤ Φ (controlTraj hf htb x u b) :=
  ⟨fun hc u ↦ hc.trans (mayerValueFun_le_terminal_cost hf htb hbdd u), fun h ↦ by
    rw [mayerValueFun_of_le hf Φ htb x]
    refine le_csInf ((nonempty_mayerReachableSet hf htb x).image Φ) ?_
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩; exact h u⟩

/-- If `u_bar` minimizes terminal cost from `(t, x)`, `mayerValueFun` equals `Φ(x_{u_bar}(b))`. -/
theorem mayerValueFun_eq_of_forall_le (hf : IsRegularControlField f M L) {Φ : E → ℝ} (htb : t ≤ b)
    {x : E} {u_bar : EkelandControl t b U}
    (h_opt : ∀ u : EkelandControl t b U,
      Φ (controlTraj hf htb x u_bar b) ≤ Φ (controlTraj hf htb x u b)) :
    mayerValueFun hf Φ b t x = Φ (controlTraj hf htb x u_bar b) := by
  rw [mayerValueFun_of_le hf Φ htb x]
  refine IsLeast.csInf_eq ⟨⟨_, controlTraj_terminal_mem_mayerReachableSet hf htb x u_bar, rfl⟩, ?_⟩
  rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩; exact h_opt u

/-- Optimality characterization of `mayerValueFun hf Φ b t x = Φ (controlTraj hf htb x u_bar b)`. -/
theorem mayerValueFun_eq_iff_forall_le (hf : IsRegularControlField f M L) {Φ : E → ℝ} (htb : t ≤ b)
    {x : E} (hbdd : BddBelow (Φ '' mayerReachableSet hf htb x)) (u_bar : EkelandControl t b U) :
    mayerValueFun hf Φ b t x = Φ (controlTraj hf htb x u_bar b) ↔
      ∀ u : EkelandControl t b U,
        Φ (controlTraj hf htb x u_bar b) ≤ Φ (controlTraj hf htb x u b) :=
  ⟨fun heq u ↦ heq ▸ mayerValueFun_le_terminal_cost hf htb hbdd u,
    mayerValueFun_eq_of_forall_le hf htb⟩
end ReachableAndValueBanach

/-! ### Ekeland control restriction, concatenation, and dynamic programming -/

section ControlRestrictionConcat
variable {U : Type*} [TopologicalSpace U] {a b c d e g s : ℝ}

private lemma ekelandControl_eq_of_rep_ae_eq {u v : EkelandControl a b U}
    (h : u.rep =ᵐ[volume.restrict (Icc a b)] v.rep) : u = v := by
  rw [← dist_eq_zero, EkelandControl.dist_eq, ae_iff.mp h, ENNReal.toReal_zero]

/-- Restriction of `u : EkelandControl a b U` to `[c, d] ⊆ [a, b]` (`a ≤ c`, `d ≤ b`). -/
@[expose] noncomputable def EkelandControl.restrictIcc (u : EkelandControl a b U)
    (hac : a ≤ c) (hdb : d ≤ b) : EkelandControl c d U :=
  EkelandControl.mk u.rep (u.aestronglyMeasurable_rep.mono_measure
    (Measure.restrict_mono (Icc_subset_Icc hac hdb) le_rfl))

/-- Definitional unfolding of `Dynamics.EkelandControl.restrictIcc`. -/
theorem EkelandControl.restrictIcc_def (u : EkelandControl a b U) (hac : a ≤ c) (hdb : d ≤ b) :
    u.restrictIcc hac hdb = EkelandControl.mk u.rep (u.aestronglyMeasurable_rep.mono_measure
      (Measure.restrict_mono (Icc_subset_Icc hac hdb) le_rfl)) := rfl

/-- Almost-everywhere agreement of `(u.restrictIcc hac hdb).rep` with `u.rep` on `[c, d]`. -/
theorem EkelandControl.rep_restrictIcc_ae (u : EkelandControl a b U) (hac : a ≤ c) (hdb : d ≤ b) :
    (u.restrictIcc hac hdb).rep =ᵐ[volume.restrict (Icc c d)] u.rep := EkelandControl.rep_mk_ae _ _

@[simp, grind =] theorem EkelandControl.restrictIcc_self (u : EkelandControl a b U) :
    u.restrictIcc (le_refl a) (le_refl b) = u :=
  ekelandControl_eq_of_rep_ae_eq (u.rep_restrictIcc_ae (le_refl a) (le_refl b))

@[simp] theorem EkelandControl.restrictIcc_restrictIcc (u : EkelandControl a b U)
    (hac : a ≤ c) (hdb : d ≤ b) (hce : c ≤ e) (hgd : g ≤ d) :
    (u.restrictIcc hac hdb).restrictIcc hce hgd =
      u.restrictIcc (hac.trans hce) (hgd.trans hdb) :=
  ekelandControl_eq_of_rep_ae_eq <| Filter.EventuallyEq.trans
    ((u.restrictIcc hac hdb).rep_restrictIcc_ae hce hgd) <| Filter.EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hce hgd) (u.rep_restrictIcc_ae hac hdb))
      (u.rep_restrictIcc_ae (hac.trans hce) (hgd.trans hdb)).symm

@[simp, grind =] theorem EkelandControl.restrictIcc_const (v : U) (hac : a ≤ c) (hdb : d ≤ b) :
    (EkelandControl.const a b v).restrictIcc hac hdb = EkelandControl.const c d v :=
  ekelandControl_eq_of_rep_ae_eq <| Filter.EventuallyEq.trans
    ((EkelandControl.const a b v).rep_restrictIcc_ae hac hdb) <| Filter.EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hac hdb)
        (EkelandControl.rep_const_ae (a := a) (b := b) v))
      (EkelandControl.rep_const_ae (a := c) (b := d) v).symm

/-- Restriction to `[c, d] ⊆ [a, b]` is `1`-Lipschitz in the Ekeland metric. -/
theorem EkelandControl.dist_restrictIcc_le (u₁ u₂ : EkelandControl a b U)
    (hac : a ≤ c) (hdb : d ≤ b) :
    dist (u₁.restrictIcc hac hdb) (u₂.restrictIcc hac hdb) ≤ dist u₁ u₂ := by
  rw [EkelandControl.restrictIcc_def, EkelandControl.restrictIcc_def, EkelandControl.dist_mk_mk,
    EkelandControl.dist_eq]
  have hfin : volume.restrict (Icc a b) {t | u₁.rep t ≠ u₂.rep t} ≠ ⊤ :=
    ((measure_mono (subset_univ _)).trans_lt
      (by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top)).ne
  exact ENNReal.toReal_mono hfin (Measure.restrict_mono (Icc_subset_Icc hac hdb) le_rfl _)

private lemma ite_le_ae_eq_left (u₁ : EkelandControl a s U) (u₂ : EkelandControl s b U) :
    (fun t ↦ if t ≤ s then u₁.rep t else u₂.rep t) =ᵐ[volume.restrict (Icc a s)] u₁.rep :=
  (ae_restrict_mem measurableSet_Icc).mono fun _ ht ↦ by simp only [ht.2, ↓reduceIte]

private lemma ite_le_ae_eq_right (u₁ : EkelandControl a s U) (u₂ : EkelandControl s b U) :
    (fun t ↦ if t ≤ s then u₁.rep t else u₂.rep t) =ᵐ[volume.restrict (Icc s b)] u₂.rep := by
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact (ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ by
    simp only [not_le.mpr ht.1, ↓reduceIte]

/-- **Concatenation** of `u₁ : EkelandControl a s U` and `u₂ : EkelandControl s b U` across `s`. -/
@[expose] noncomputable def EkelandControl.concat (has : a ≤ s) (hsb : s ≤ b)
    (u₁ : EkelandControl a s U) (u₂ : EkelandControl s b U) : EkelandControl a b U :=
  EkelandControl.mk (fun t ↦ if t ≤ s then u₁.rep t else u₂.rep t)
    (Icc_union_Icc_eq_Icc has hsb ▸ (u₁.stronglyMeasurable_rep.ite measurableSet_Iic
      u₂.stronglyMeasurable_rep).aestronglyMeasurable (μ := volume.restrict (Icc a s ∪ Icc s b)))

/-- Definitional unfolding of `Dynamics.EkelandControl.concat`. -/
theorem EkelandControl.concat_def (has : a ≤ s) (hsb : s ≤ b)
    (u₁ : EkelandControl a s U) (u₂ : EkelandControl s b U) :
    u₁.concat has hsb u₂ = EkelandControl.mk (fun t ↦ if t ≤ s then u₁.rep t else u₂.rep t)
      (Icc_union_Icc_eq_Icc has hsb ▸ (u₁.stronglyMeasurable_rep.ite measurableSet_Iic
        u₂.stronglyMeasurable_rep).aestronglyMeasurable
        (μ := volume.restrict (Icc a s ∪ Icc s b))) := rfl

/-- Pointwise a.e. formula for `(u₁.concat has hsb u₂).rep` on `[a, b]`. -/
theorem EkelandControl.rep_concat_ae (has : a ≤ s) (hsb : s ≤ b)
    (u₁ : EkelandControl a s U) (u₂ : EkelandControl s b U) :
    (u₁.concat has hsb u₂).rep =ᵐ[volume.restrict (Icc a b)]
      fun t ↦ if t ≤ s then u₁.rep t else u₂.rep t := EkelandControl.rep_mk_ae _ _

@[simp, grind =] theorem EkelandControl.restrictIcc_concat_left (has : a ≤ s) (hsb : s ≤ b)
    (u₁ : EkelandControl a s U) (u₂ : EkelandControl s b U) :
    (u₁.concat has hsb u₂).restrictIcc (le_refl a) hsb = u₁ :=
  ekelandControl_eq_of_rep_ae_eq <| Filter.EventuallyEq.trans
    ((u₁.concat has hsb u₂).rep_restrictIcc_ae (le_refl a) hsb) <| Filter.EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hsb)
        (u₁.rep_concat_ae has hsb u₂)) (ite_le_ae_eq_left u₁ u₂)

@[simp, grind =] theorem EkelandControl.restrictIcc_concat_right (has : a ≤ s) (hsb : s ≤ b)
    (u₁ : EkelandControl a s U) (u₂ : EkelandControl s b U) :
    (u₁.concat has hsb u₂).restrictIcc has (le_refl b) = u₂ :=
  ekelandControl_eq_of_rep_ae_eq <| Filter.EventuallyEq.trans
    ((u₁.concat has hsb u₂).rep_restrictIcc_ae has (le_refl b)) <| Filter.EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left has)
        (u₁.rep_concat_ae has hsb u₂)) (ite_le_ae_eq_right u₁ u₂)

@[simp] theorem EkelandControl.concat_restrictIcc (has : a ≤ s) (hsb : s ≤ b)
    (u : EkelandControl a b U) :
    (u.restrictIcc (le_refl a) hsb).concat has hsb (u.restrictIcc has (le_refl b)) = u := by
  refine ekelandControl_eq_of_rep_ae_eq ?_
  set u₁ := u.restrictIcc (le_refl a) hsb; set u₂ := u.restrictIcc has (le_refl b)
  have h1 := Filter.EventuallyEq.trans
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hsb) (u₁.rep_concat_ae has hsb u₂))
    ((ite_le_ae_eq_left u₁ u₂).trans (u.rep_restrictIcc_ae (le_refl a) hsb))
  have h2 := Filter.EventuallyEq.trans
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left has) (u₁.rep_concat_ae has hsb u₂))
    ((ite_le_ae_eq_right u₁ u₂).trans (u.rep_restrictIcc_ae has (le_refl b)))
  change ∀ᵐ t ∂volume.restrict (Icc a b), (u₁.concat has hsb u₂).rep t = u.rep t
  rw [← Icc_union_Icc_eq_Icc has hsb, ae_restrict_union_iff]; exact ⟨h1, h2⟩
end ControlRestrictionConcat

section TrajectoryAndDynamicProgramming
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {U : Type*} [TopologicalSpace U] {f : E × U → E} {M L a s t t₁ t₂ b : ℝ}

/-- Left trajectory restriction: restricting `u` to `[a, s]` agrees with `controlTraj` on `[a, s]`.
-/
theorem controlTraj_restrict_left (hf : IsRegularControlField f M L) (has : a ≤ s) (hsb : s ≤ b)
    (x₀ : E) (u : EkelandControl a b U) :
    EqOn (controlTraj hf has x₀ (u.restrictIcc (le_refl a) hsb))
      (controlTraj hf (has.trans hsb) x₀ u) (Icc a s) := by
  symm; refine eqOn_controlTraj_of_eq_add_intervalIntegral hf has
    ((continuousOn_controlTraj hf (has.trans hsb) x₀ u).mono (Icc_subset_Icc_right hsb))
    fun r hr ↦ ?_
  rw [controlTraj_eq_add_intervalIntegral hf (has.trans hsb) x₀ u r ⟨hr.1, hr.2.trans hsb⟩]
  congr 1; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
    (u.rep_restrictIcc_ae (le_refl a) hsb)] with q hq hqr
  rw [uIoc_of_le hr.1] at hqr; rw [hq ⟨hqr.1.le, hqr.2.trans hr.2⟩]

/-- Right trajectory restriction (flow semigroup): restarting at `s ∈ [a, b]` from `x(s)` under
`u.restrictIcc has (le_refl b)` agrees with `controlTraj` on `[s, b]`. -/
theorem controlTraj_restrict_right (hf : IsRegularControlField f M L) (has : a ≤ s) (hsb : s ≤ b)
    (x₀ : E) (u : EkelandControl a b U) :
    EqOn (controlTraj hf hsb (controlTraj hf (has.trans hsb) x₀ u s)
        (u.restrictIcc has (le_refl b)))
      (controlTraj hf (has.trans hsb) x₀ u) (Icc s b) := by
  symm; have hab : a ≤ b := has.trans hsb
  have hint := (hf.isCaratheodoryLipschitzOn_control hab
    u.aestronglyMeasurable_rep).integrableOn_comp (continuousOn_controlTraj hf hab x₀ u)
  refine eqOn_controlTraj_of_eq_add_intervalIntegral hf hsb
    ((continuousOn_controlTraj hf hab x₀ u).mono (Icc_subset_Icc_left has)) fun r hr ↦ ?_
  have hx_from : controlTraj hf hab x₀ u r = controlTraj hf hab x₀ u s +
      ∫ q in s..r, f (controlTraj hf hab x₀ u q, u.rep q) := by
    rw [controlTraj_eq_add_intervalIntegral hf hab x₀ u r ⟨has.trans hr.1, hr.2⟩,
      controlTraj_eq_add_intervalIntegral hf hab x₀ u s ⟨has, hsb⟩, add_assoc,
      intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le has).mpr
          (hint.mono_set (Icc_subset_Icc_right hsb)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (hint.mono_set (Icc_subset_Icc has hr.2)))]
  rw [hx_from]; congr 1; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
    (u.rep_restrictIcc_ae has (le_refl b))] with q hq hqr
  rw [uIoc_of_le hr.1] at hqr; rw [hq ⟨hqr.1.le, hqr.2.trans hr.2⟩]

/-- Trajectory of `u₁.concat has hsb u₂` on `[a, s]`. -/
theorem controlTraj_concat_left (hf : IsRegularControlField f M L) (has : a ≤ s) (hsb : s ≤ b)
    (x₀ : E) (u₁ : EkelandControl a s U) (u₂ : EkelandControl s b U) :
    EqOn (controlTraj hf (has.trans hsb) x₀ (u₁.concat has hsb u₂))
      (controlTraj hf has x₀ u₁) (Icc a s) := by
  have h := (controlTraj_restrict_left hf has hsb x₀ (u₁.concat has hsb u₂)).symm
  rwa [EkelandControl.restrictIcc_concat_left] at h

/-- Trajectory of `u₁.concat has hsb u₂` on `[s, b]`. -/
theorem controlTraj_concat_right (hf : IsRegularControlField f M L) (has : a ≤ s) (hsb : s ≤ b)
    (x₀ : E) (u₁ : EkelandControl a s U) (u₂ : EkelandControl s b U) :
    EqOn (controlTraj hf (has.trans hsb) x₀ (u₁.concat has hsb u₂))
      (controlTraj hf hsb (controlTraj hf has x₀ u₁ s) u₂) (Icc s b) := by
  have hs_eq := controlTraj_concat_left hf has hsb x₀ u₁ u₂ (right_mem_Icc.mpr has)
  have h := (controlTraj_restrict_right hf has hsb x₀ (u₁.concat has hsb u₂)).symm
  rwa [hs_eq, EkelandControl.restrictIcc_concat_right] at h

/-- Terminal state identity for `u₁.concat has hsb u₂` at time `b`. -/
theorem controlTraj_concat_terminal (hf : IsRegularControlField f M L) (has : a ≤ s) (hsb : s ≤ b)
    (x₀ : E) (u₁ : EkelandControl a s U) (u₂ : EkelandControl s b U) :
    controlTraj hf (has.trans hsb) x₀ (u₁.concat has hsb u₂) b =
      controlTraj hf hsb (controlTraj hf has x₀ u₁ s) u₂ b :=
  controlTraj_concat_right hf has hsb x₀ u₁ u₂ (right_mem_Icc.mpr hsb)

/-- **Chapman–Kolmogorov reachable-set decomposition** across `s ∈ [a, b]`. -/
theorem mayerReachableSet_eq_iUnion (hf : IsRegularControlField f M L) (has : a ≤ s) (hsb : s ≤ b)
    (x₀ : E) : mayerReachableSet hf (has.trans hsb) x₀ =
      ⋃ u₁ : EkelandControl a s U, mayerReachableSet hf hsb (controlTraj hf has x₀ u₁ s) := by
  ext y; simp only [mem_mayerReachableSet_iff, mem_iUnion]; constructor
  · rintro ⟨u, rfl⟩
    refine ⟨u.restrictIcc (le_refl a) hsb, u.restrictIcc has (le_refl b), ?_⟩
    rw [controlTraj_restrict_left hf has hsb x₀ u (right_mem_Icc.mpr has)]
    exact controlTraj_restrict_right hf has hsb x₀ u (right_mem_Icc.mpr hsb)
  · rintro ⟨u₁, u₂, rfl⟩
    exact ⟨u₁.concat has hsb u₂, controlTraj_concat_terminal hf has hsb x₀ u₁ u₂⟩

/-- **Nondecreasing property of `mayerValueFun` along a trajectory** (`a ≤ t₁ ≤ t₂ ≤ b`). -/
theorem mayerValueFun_le_along_traj (hf : IsRegularControlField f M L) {Φ : E → ℝ} {hab : a ≤ b}
    (hat₁ : a ≤ t₁) (ht₁t₂ : t₁ ≤ t₂) (ht₂b : t₂ ≤ b) (x₀ : E) (u : EkelandControl a b U)
    (hbdd : BddBelow
      (Φ '' mayerReachableSet hf (ht₁t₂.trans ht₂b) (controlTraj hf hab x₀ u t₁))) :
    mayerValueFun hf Φ b t₁ (controlTraj hf hab x₀ u t₁) ≤
      mayerValueFun hf Φ b t₂ (controlTraj hf hab x₀ u t₂) := by
  set x := controlTraj hf hab x₀ u
  have hsub : mayerReachableSet hf ht₂b (x t₂) ⊆
      mayerReachableSet hf (ht₁t₂.trans ht₂b) (x t₁) := by
    let u₁ : EkelandControl t₁ t₂ U := u.restrictIcc hat₁ ht₂b
    have hu₁_t₂ : controlTraj hf ht₁t₂ (x t₁) u₁ t₂ = x t₂ := by
      rw [show u₁ = (u.restrictIcc hat₁ (le_refl b)).restrictIcc (le_refl t₁) ht₂b from
        (u.restrictIcc_restrictIcc hat₁ (le_refl b) (le_refl t₁) ht₂b).symm]
      exact (controlTraj_restrict_left hf ht₁t₂ ht₂b (x t₁)
        (u.restrictIcc hat₁ (le_refl b)) (right_mem_Icc.mpr ht₁t₂)).trans
        (controlTraj_restrict_right hf hat₁ (ht₁t₂.trans ht₂b) x₀ u ⟨ht₁t₂, ht₂b⟩)
    rw [mayerReachableSet_eq_iUnion hf ht₁t₂ ht₂b (x t₁), ← hu₁_t₂]
    exact subset_iUnion
      (fun u' : EkelandControl t₁ t₂ U ↦
        mayerReachableSet hf ht₂b (controlTraj hf ht₁t₂ (x t₁) u' t₂)) u₁
  have hne := Set.Nonempty.image Φ ⟨_, controlTraj_terminal_mem_mayerReachableSet hf ht₂b (x t₂)
    (u.restrictIcc (hat₁.trans ht₁t₂) (le_refl b))⟩
  rw [mayerValueFun_of_le hf Φ (ht₁t₂.trans ht₂b) (x t₁), mayerValueFun_of_le hf Φ ht₂b (x t₂)]
  exact csInf_le_csInf hbdd hne (image_mono hsub)

/-- **Bellman Dynamic Programming Principle (Banach-space `BddBelow` form)** on `[a, b]`. -/
theorem mayerValueFun_eq_sInf_step_of_bddBelow [Nonempty U] (hf : IsRegularControlField f M L)
    {Φ : E → ℝ} (has : a ≤ s) (hsb : s ≤ b) {x₀ : E}
    (hbdd : BddBelow (Φ '' mayerReachableSet hf (has.trans hsb) x₀)) :
    mayerValueFun hf Φ b a x₀ = sInf (Set.range fun u₁ : EkelandControl a s U ↦
      mayerValueFun hf Φ b s (controlTraj hf has x₀ u₁ s)) := by
  obtain ⟨v₀⟩ := ‹Nonempty U›
  let S : EkelandControl a s U → Set ℝ := fun u₁ ↦
    Φ '' mayerReachableSet hf hsb (controlTraj hf has x₀ u₁ s)
  have hS_sub : ∀ u₁, S u₁ ⊆ Φ '' mayerReachableSet hf (has.trans hsb) x₀ := fun u₁ ↦ by
    rw [mayerReachableSet_eq_iUnion hf has hsb x₀]
    exact image_mono (subset_iUnion
      (fun u' : EkelandControl a s U ↦ mayerReachableSet hf hsb (controlTraj hf has x₀ u' s)) u₁)
  have hle_each : ∀ u₁, sInf (Φ '' mayerReachableSet hf (has.trans hsb) x₀) ≤ sInf (S u₁) :=
    fun u₁ ↦ csInf_le_csInf hbdd
      ((nonempty_mayerReachableSet hf hsb (controlTraj hf has x₀ u₁ s)).image Φ) (hS_sub u₁)
  have hbdd_step : BddBelow (Set.range fun u₁ ↦ sInf (S u₁)) :=
    ⟨sInf (Φ '' mayerReachableSet hf (has.trans hsb) x₀), by rintro _ ⟨u₁, rfl⟩; exact hle_each u₁⟩
  rw [mayerValueFun_of_le hf Φ (has.trans hsb) x₀, show (Set.range fun u₁ : EkelandControl a s U ↦
      mayerValueFun hf Φ b s (controlTraj hf has x₀ u₁ s)) = Set.range fun u₁ ↦ sInf (S u₁) by
    ext r; simp only [mem_range, mayerValueFun_of_le hf Φ hsb, S]]
  refine le_antisymm
    (le_csInf ⟨_, ⟨EkelandControl.const a s v₀, rfl⟩⟩ fun _ ⟨u₁, h⟩ ↦ h ▸ hle_each u₁) ?_
  refine le_csInf ((nonempty_mayerReachableSet hf (has.trans hsb) x₀).image Φ) ?_
  rw [mayerReachableSet_eq_iUnion hf has hsb x₀, image_iUnion]
  rintro _ ⟨_, ⟨u₁, rfl⟩, hy⟩
  exact (csInf_le hbdd_step ⟨u₁, rfl⟩).trans (csInf_le (hbdd.mono (hS_sub u₁)) hy)

/-- **Principle of Optimality**: the restriction of a globally optimal control `u_bar` on `[a, b]`
to `[t, b]` is globally optimal from `controlTraj hf hab x₀ u_bar t`. -/
theorem optimal_restrict_of_optimal (hf : IsRegularControlField f M L) {Φ : E → ℝ} {hab : a ≤ b}
    (hat : a ≤ t) (htb : t ≤ b) {x₀ : E} {u_bar : EkelandControl a b U}
    (h_opt : ∀ u : EkelandControl a b U,
      Φ (controlTraj hf hab x₀ u_bar b) ≤ Φ (controlTraj hf hab x₀ u b))
    (u₂ : EkelandControl t b U) :
    Φ (controlTraj hf htb (controlTraj hf hab x₀ u_bar t) (u_bar.restrictIcc hat (le_refl b)) b) ≤
      Φ (controlTraj hf htb (controlTraj hf hab x₀ u_bar t) u₂ b) := by
  let u₁ : EkelandControl a t U := u_bar.restrictIcc (le_refl a) htb
  rw [controlTraj_restrict_right hf hat htb x₀ u_bar (right_mem_Icc.mpr htb),
    ← controlTraj_restrict_left hf hat htb x₀ u_bar (right_mem_Icc.mpr hat),
    ← controlTraj_concat_terminal hf hat htb x₀ u₁ u₂]
  exact h_opt (u₁.concat hat htb u₂)

/-- **Constancy of `mayerValueFun` along an optimal trajectory**: `V(t, x̄(t)) = Φ(x̄(b))`. -/
theorem mayerValueFun_eq_along_optimal (hf : IsRegularControlField f M L) {Φ : E → ℝ} {hab : a ≤ b}
    (hat : a ≤ t) (htb : t ≤ b) {x₀ : E} {u_bar : EkelandControl a b U}
    (h_opt : ∀ u : EkelandControl a b U,
      Φ (controlTraj hf hab x₀ u_bar b) ≤ Φ (controlTraj hf hab x₀ u b)) :
    mayerValueFun hf Φ b t (controlTraj hf hab x₀ u_bar t) = Φ (controlTraj hf hab x₀ u_bar b) :=
  (mayerValueFun_eq_of_forall_le hf htb (optimal_restrict_of_optimal hf hat htb h_opt)).trans
    (congrArg Φ (controlTraj_restrict_right hf hat htb x₀ u_bar (right_mem_Icc.mpr htb)))

/-- **Quantitative local spatial Lipschitz continuity of `mayerValueFun`** on closed balls. -/
theorem abs_mayerValueFun_sub_le_of_lipschitzOnWith [Nonempty U] (hf : IsRegularControlField f M L)
    {Φ : E → ℝ} {K : ℝ≥0} {R : ℝ} (htb : t ≤ b) {x₀ x₁ x₂ : E}
    (hΦ : LipschitzOnWith K Φ (Metric.closedBall x₀ (R + M * (b - t))))
    (hx₁ : x₁ ∈ Metric.closedBall x₀ R) (hx₂ : x₂ ∈ Metric.closedBall x₀ R) :
    |mayerValueFun hf Φ b t x₁ - mayerValueFun hf Φ b t x₂| ≤
      (K : ℝ) * Real.exp (L * (b - t)) * ‖x₁ - x₂‖ := by
  have hball_sub : ∀ x ∈ Metric.closedBall x₀ R,
      Metric.closedBall x (M * (b - t)) ⊆ Metric.closedBall x₀ (R + M * (b - t)) := fun x hx y hy ↦
    by rw [Metric.mem_closedBall] at hx hy ⊢; exact (dist_triangle y x x₀).trans (by linarith)
  have hone : ∀ y₁ ∈ Metric.closedBall x₀ R, ∀ y₂ ∈ Metric.closedBall x₀ R,
      mayerValueFun hf Φ b t y₁ - mayerValueFun hf Φ b t y₂ ≤
        (K : ℝ) * Real.exp (L * (b - t)) * ‖y₁ - y₂‖ := fun y₁ hy₁ y₂ hy₂ ↦ by
    have hbdd₁ := bddBelow_image_mayerReachableSet_of_lipschitzOnWith hf htb
      (hΦ.mono (hball_sub y₁ hy₁))
    have hbdd₂ := bddBelow_image_mayerReachableSet_of_lipschitzOnWith hf htb
      (hΦ.mono (hball_sub y₂ hy₂))
    suffices hle : mayerValueFun hf Φ b t y₁ -
        (K : ℝ) * Real.exp (L * (b - t)) * ‖y₁ - y₂‖ ≤ mayerValueFun hf Φ b t y₂ by linarith
    rw [le_mayerValueFun_iff hf htb hbdd₂]; intro u
    have hval₁ := mayerValueFun_le_terminal_cost hf htb hbdd₁ u
    have hlip_Φ := hΦ.dist_le_mul _ (hball_sub y₁ hy₁ (subset_closedBall_mayerReachableSet hf htb y₁
      (controlTraj_terminal_mem_mayerReachableSet hf htb y₁ u))) _
      (hball_sub y₂ hy₂ (subset_closedBall_mayerReachableSet hf htb y₂
        (controlTraj_terminal_mem_mayerReachableSet hf htb y₂ u)))
    rw [Real.dist_eq, dist_eq_norm] at hlip_Φ
    have htraj := norm_controlTraj_sub_le hf htb y₁ y₂ u u b (right_mem_Icc.mpr htb)
    rw [dist_self, mul_zero, add_zero] at htraj
    have hdiff : Φ (controlTraj hf htb y₁ u b) - Φ (controlTraj hf htb y₂ u b) ≤
        (K : ℝ) * Real.exp (L * (b - t)) * ‖y₁ - y₂‖ :=
      ((le_abs_self _).trans hlip_Φ).trans ((mul_le_mul_of_nonneg_left htraj K.val_nonneg).trans_eq
        (by rw [mul_comm ‖y₁ - y₂‖, ← mul_assoc]; rfl))
    linarith
  exact abs_sub_le_iff.mpr ⟨hone x₁ hx₁ x₂ hx₂, norm_sub_rev x₁ x₂ ▸ hone x₂ hx₂ x₁ hx₁⟩

/-- **Global spatial Lipschitz continuity of `mayerValueFun`** from `LipschitzWith K Φ`. -/
theorem lipschitzWith_mayerValueFun [Nonempty U] (hf : IsRegularControlField f M L)
    {Φ : E → ℝ} {K : ℝ≥0} (htb : t ≤ b) (hΦ : LipschitzWith K Φ) :
    LipschitzWith (K * Real.toNNReal (Real.exp (L * (b - t)))) (mayerValueFun hf Φ b t) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_mul, Real.coe_toNNReal _ (Real.exp_nonneg _)]
  exact abs_mayerValueFun_sub_le_of_lipschitzOnWith hf htb hΦ.lipschitzOnWith
    (Metric.mem_closedBall_self (norm_nonneg (x₂ - x₁)))
    (by rw [Metric.mem_closedBall, dist_eq_norm])
end TrajectoryAndDynamicProgramming

section FiniteDimensionalValue
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {U : Type*} [TopologicalSpace U] {f : E × U → E} {M L a s t b : ℝ}

/-- In finite dimension, continuity of `Φ` implies `BddBelow (Φ '' mayerReachableSet hf htb x)`. -/
theorem bddBelow_image_mayerReachableSet_of_continuous (hf : IsRegularControlField f M L)
    {Φ : E → ℝ} (htb : t ≤ b) (hΦ : Continuous Φ) (x : E) :
    BddBelow (Φ '' mayerReachableSet hf htb x) :=
  bddBelow_image_mayerReachableSet_of_closedBall hf htb
    ((isCompact_closedBall x (M * (b - t))).image hΦ).bddBelow

/-- **Bellman Dynamic Programming Principle (finite-dimensional continuous-cost form)**. -/
theorem mayerValueFun_eq_sInf_step [Nonempty U] (hf : IsRegularControlField f M L) {Φ : E → ℝ}
    (has : a ≤ s) (hsb : s ≤ b) (hΦ : Continuous Φ) (x₀ : E) :
    mayerValueFun hf Φ b a x₀ = sInf (Set.range fun u₁ : EkelandControl a s U ↦
      mayerValueFun hf Φ b s (controlTraj hf has x₀ u₁ s)) :=
  mayerValueFun_eq_sInf_step_of_bddBelow hf has hsb
    (bddBelow_image_mayerReachableSet_of_continuous hf (has.trans hsb) hΦ x₀)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma exists_lipschitzOnWith_of_isCompact {Φ : E → ℝ} {S : Set E} (hS : IsCompact S)
    (hΦ : ∀ y ∈ S, VariationalAnalysis.IsLocallyLipschitzAt Φ y) :
    ∃ K : ℝ≥0, LipschitzOnWith K Φ S := by
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · exact ⟨0, lipschitzOnWith_empty 0 Φ⟩
  obtain ⟨C_Φ, hC_Φ⟩ := hS.exists_bound_of_continuousOn fun y hy ↦
    (hΦ y hy).continuousAt.continuousWithinAt
  have hloc : ∀ y : S, ∃ (K r : ℝ), 0 ≤ K ∧ 0 < r ∧
      ∀ z₁ ∈ Metric.ball (y : E) (2 * r), ∀ z₂ ∈ Metric.ball (y : E) (2 * r),
        |Φ z₁ - Φ z₂| ≤ K * ‖z₁ - z₂‖ := fun ⟨y, hy⟩ ↦ by
    obtain ⟨K, hK_nn, V, hV, hlip⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.mp (hΦ y hy)
    obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hV
    exact ⟨K, R / 2, hK_nn, half_pos hR, fun z₁ hz₁ z₂ hz₂ ↦
      hlip z₁ (hball (by rwa [mul_div_cancel₀ _ two_ne_zero] at hz₁))
        z₂ (hball (by rwa [mul_div_cancel₀ _ two_ne_zero] at hz₂))⟩
  choose K_pt r_pt hK_nn hr_pos hlip_ball using hloc
  obtain ⟨F, hcov⟩ := hS.elim_finite_subcover (fun y : S ↦ Metric.ball (y : E) (r_pt y))
    (fun _ ↦ Metric.isOpen_ball)
    (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_pos _)⟩)
  have hF_ne : F.Nonempty :=
    let ⟨_, hz⟩ := hS_ne; let ⟨y, hy⟩ := mem_iUnion₂.mp (hcov hz); ⟨y, hy.1⟩
  let δ : ℝ := F.inf' hF_ne r_pt
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hF_ne).mpr fun y _ ↦ hr_pos y
  let K_tot : ℝ := max (F.sup' hF_ne K_pt) (2 * max C_Φ 0 / δ)
  have hK_tot_nn : 0 ≤ K_tot :=
    ((hK_nn hF_ne.choose).trans (Finset.le_sup' K_pt hF_ne.choose_spec)).trans (le_max_left _ _)
  refine ⟨Real.toNNReal K_tot, LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hK_tot_nn]
  by_cases hnear : ‖z₁ - z₂‖ < δ
  · obtain ⟨y, hyF, hz₁_ball⟩ := mem_iUnion₂.mp (hcov hz₁)
    have hδ_le : δ ≤ r_pt y := Finset.inf'_le r_pt hyF
    have hz₁_2 := Metric.ball_subset_ball (by linarith [hr_pos y] : r_pt y ≤ 2 * r_pt y) hz₁_ball
    have hz₂_2 : z₂ ∈ Metric.ball (y : E) (2 * r_pt y) := by
      rw [Metric.mem_ball] at hz₁_ball ⊢
      exact (dist_triangle z₂ z₁ y).trans_lt (by rw [dist_comm z₂ z₁, dist_eq_norm]; linarith)
    exact (hlip_ball y z₁ hz₁_2 z₂ hz₂_2).trans (mul_le_mul_of_nonneg_right
      ((Finset.le_sup' K_pt hyF).trans (le_max_left _ _)) (norm_nonneg _))
  · push Not at hnear
    have h1 := (hC_Φ z₁ hz₁).trans (le_max_left C_Φ 0)
    have h2 := (hC_Φ z₂ hz₂).trans (le_max_left C_Φ 0); rw [Real.norm_eq_abs] at h1 h2
    calc |Φ z₁ - Φ z₂| ≤ 2 * max C_Φ 0 := by linarith [abs_sub (Φ z₁) (Φ z₂)]
      _ = (2 * max C_Φ 0 / δ) * δ := by rw [div_mul_cancel₀ _ hδ_pos.ne']
      _ ≤ K_tot * ‖z₁ - z₂‖ := mul_le_mul (le_max_right _ _) hnear hδ_pos.le hK_tot_nn

/-- **Pointwise local Lipschitz continuity of `mayerValueFun`** in finite dimension whenever `Φ` is
locally Lipschitz everywhere. -/
theorem isLocallyLipschitzAt_mayerValueFun [Nonempty U] (hf : IsRegularControlField f M L)
    {Φ : E → ℝ} (b t : ℝ) (hΦ : ∀ y : E, VariationalAnalysis.IsLocallyLipschitzAt Φ y) (x : E) :
    VariationalAnalysis.IsLocallyLipschitzAt (mayerValueFun hf Φ b t) x := by
  by_cases htb : t ≤ b
  · obtain ⟨K, hK⟩ := exists_lipschitzOnWith_of_isCompact
      (isCompact_closedBall x (1 + M * (b - t))) (fun y _ ↦ hΦ y)
    exact ⟨(K : ℝ) * Real.exp (L * (b - t)), VariationalAnalysis.isLocallyLipschitzWithAt_iff.mpr
      ⟨mul_nonneg K.val_nonneg (Real.exp_nonneg _), Metric.closedBall x 1,
        Metric.closedBall_mem_nhds x zero_lt_one, fun y₁ hy₁ y₂ hy₂ ↦
          abs_mayerValueFun_sub_le_of_lipschitzOnWith hf htb hK hy₁ hy₂⟩⟩
  · rw [show mayerValueFun hf Φ b t = Φ from
      funext fun y ↦ mayerValueFun_of_gt hf Φ (not_le.mp htb) y]
    exact hΦ x
end FiniteDimensionalValue

/-! ### Normal free-endpoint PMP and Clarke–Vinter costate sensitivity -/

section FreeEndpointPMPAndClarkeVinter
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {U : Type*} [TopologicalSpace U] {f : E × U → E} {M L a t b : ℝ}

omit [CompleteSpace E] in
private lemma tendsto_line_nhdsGT (x w : E) :
    Tendsto (fun ε : ℝ ↦ x + ε • w) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
  have h0 : Tendsto (fun ε : ℝ ↦ x + ε • w) (𝓝 (0 : ℝ)) (𝓝 (x + (0 : ℝ) • w)) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
  rw [zero_smul, add_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds

private lemma tendsto_inv_mul_sub_of_hasGradientAt {Φ : E → ℝ} {g_b q₀ : E} {q : ℝ → E} {C : ℝ}
    (hΦ : HasGradientAt Φ g_b q₀) (hbd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖q ε - q₀‖ ≤ C * ε) :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ * (Φ (q ε) - Φ q₀) - ε⁻¹ * inner ℝ g_b (q ε - q₀))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hbigO : (fun ε : ℝ ↦ q ε - q₀) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) :=
    Asymptotics.isBigO_iff.mpr ⟨C, by
      filter_upwards [self_mem_nhdsWithin, hbd] with ε hε hq
      rwa [Real.norm_of_nonneg (le_of_lt hε)]⟩
  have hqt : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 q₀) := tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd
      (by simpa only [id_eq, mul_zero] using
        (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).const_mul C)
  have hlo : (fun ε : ℝ ↦ Φ (q ε) - Φ q₀ - inner ℝ g_b (q ε - q₀)) =o[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦ ε) := (hΦ.hasFDerivAt.isLittleO.comp_tendsto hqt).trans_isBigO hbigO
  exact hlo.tendsto_div_nhds_zero.congr' (eventually_mem_nhdsWithin.mono fun _ _ ↦ by
    dsimp only; ring)

/-- **Normal Free-Endpoint Pontryagin Maximum Principle (local-minimum form).**
On any complete real inner product space `E` and topological control space `U` (`a ≤ b`), if
`u_bar` is a local minimizer in the Ekeland metric of `u ↦ Φ (controlTraj hf hab x₀ u b)` and `Φ`
has gradient `g_b` at `controlTraj hf hab x₀ u_bar b`, there exists a unique continuous (and
absolutely continuous) backward costate `p : ℝ → E` with `p b = -g_b` maximizing the Pontryagin
Hamiltonian almost everywhere on `[a, b]`. -/
theorem pontryagin_maximum_principle_freeEndpoint_of_isLocalMin (hab : a ≤ b)
    (hf : IsRegularControlField f M L) {Φ : E → ℝ} {g_b : E} (x₀ : E) (u_bar : EkelandControl a b U)
    (hΦ : HasGradientAt Φ g_b (controlTraj hf hab x₀ u_bar b))
    (h_opt : ∀ᶠ u in 𝓝 u_bar, Φ (controlTraj hf hab x₀ u_bar b) ≤ Φ (controlTraj hf hab x₀ u b)) :
    ∃ p : ℝ → E, AbsolutelyContinuousOnInterval p a b ∧ p b = -g_b ∧
      (∀ t ∈ Icc a b,
        p t = -g_b + ∫ s in t..b, (controlJacobian hf hab x₀ u_bar s).adjoint (p s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt p (-(controlJacobian hf hab x₀ u_bar t).adjoint (p t)) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), ∀ v : U,
        inner ℝ (p t) (f (controlTraj hf hab x₀ u_bar t, v)) ≤
          inner ℝ (p t) (f (controlTraj hf hab x₀ u_bar t, u_bar.rep t))) ∧
      ∀ q : ℝ → E, ContinuousOn q (Icc a b) →
        (∀ t ∈ Icc a b,
          q t = -g_b + ∫ s in t..b, (controlJacobian hf hab x₀ u_bar s).adjoint (q s)) →
        EqOn q p (Icc a b) := by
  obtain ⟨p, hp_ac, hpb, hp_sol, hp_deriv, hp_uniq⟩ :=
    existsUnique_controlAdjoint hf hab x₀ u_bar (-g_b)
  have hp_cont : ContinuousOn p (Icc a b) := hp_ac.continuousOn.mono (by rw [uIcc_of_le hab])
  refine ⟨p, hp_ac, hpb, hp_sol, hp_deriv, ?_, hp_uniq⟩
  set x_bar := controlTraj hf hab x₀ u_bar; rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_forall_tendsto_inner_needle_variation hf hab x₀ (-g_b) u_bar hp_cont hp_sol]
    with τ hτ v
  let q : ℝ → E := fun ε ↦ controlTraj hf hab x₀ (u_bar.needle τ ε v) b
  let C : ℝ := 2 * M * Real.exp (L * (b - a))
  have hbd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖q ε - x_bar b‖ ≤ C * ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have h1 := norm_controlTraj_sub_le hf hab x₀ x₀ (u_bar.needle τ ε v) u_bar b
      (right_mem_Icc.mpr hab)
    rw [sub_self, norm_zero, zero_add] at h1
    have hdn := (u_bar.dist_needle_le τ ε v).trans_eq (max_eq_left (le_of_lt hε))
    exact h1.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdn (by linarith [hf.nonneg_bound]))
      (Real.exp_nonneg _)).trans_eq (by dsimp only [C]; ring))
  have hneedle_tend : Tendsto (fun ε : ℝ ↦ u_bar.needle τ ε v) (𝓝[>] (0 : ℝ)) (𝓝 u_bar) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
      (eventually_mem_nhdsWithin.mono fun ε hε ↦
        (u_bar.dist_needle_le τ ε v).trans_eq (max_eq_left (le_of_lt hε)))
      (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ))))
  have hlin : Tendsto (fun ε : ℝ ↦ ε⁻¹ * inner ℝ g_b (q ε - x_bar b)) (𝓝[>] (0 : ℝ))
      (𝓝 (-inner ℝ (p τ) (f (x_bar τ, v) - f (x_bar τ, u_bar.rep τ)))) :=
    (hτ v).neg.congr' (eventually_mem_nhdsWithin.mono fun _ _ ↦ by
      dsimp only; rw [inner_neg_left, mul_neg, neg_neg])
  have hΦ_tend : Tendsto (fun ε : ℝ ↦ ε⁻¹ * (Φ (q ε) - Φ (x_bar b))) (𝓝[>] (0 : ℝ))
      (𝓝 (-inner ℝ (p τ) (f (x_bar τ, v) - f (x_bar τ, u_bar.rep τ)))) := by
    simpa only [zero_add, sub_add_cancel] using
      (tendsto_inv_mul_sub_of_hasGradientAt hΦ hbd).add hlin
  have hge : 0 ≤ -inner ℝ (p τ) (f (x_bar τ, v) - f (x_bar τ, u_bar.rep τ)) :=
    ge_of_tendsto hΦ_tend <| by
      filter_upwards [self_mem_nhdsWithin, hneedle_tend.eventually h_opt] with ε hε hle
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt hε)) (sub_nonneg.mpr hle)
  rw [inner_sub_right] at hge; linarith

/-- **Normal Free-Endpoint Pontryagin Maximum Principle (global-minimum / `gradient` form).** -/
theorem pontryagin_maximum_principle_freeEndpoint (hab : a ≤ b) (hf : IsRegularControlField f M L)
    {Φ : E → ℝ} (x₀ : E) (u_bar : EkelandControl a b U)
    (hΦ : DifferentiableAt ℝ Φ (controlTraj hf hab x₀ u_bar b))
    (h_opt : ∀ u : EkelandControl a b U,
      Φ (controlTraj hf hab x₀ u_bar b) ≤ Φ (controlTraj hf hab x₀ u b)) :
    ∃ p : ℝ → E, AbsolutelyContinuousOnInterval p a b ∧
      p b = -gradient Φ (controlTraj hf hab x₀ u_bar b) ∧
      (∀ t ∈ Icc a b, p t = -gradient Φ (controlTraj hf hab x₀ u_bar b) +
        ∫ s in t..b, (controlJacobian hf hab x₀ u_bar s).adjoint (p s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt p (-(controlJacobian hf hab x₀ u_bar t).adjoint (p t)) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), ∀ v : U,
        inner ℝ (p t) (f (controlTraj hf hab x₀ u_bar t, v)) ≤
          inner ℝ (p t) (f (controlTraj hf hab x₀ u_bar t, u_bar.rep t))) ∧
      ∀ q : ℝ → E, ContinuousOn q (Icc a b) →
        (∀ t ∈ Icc a b, q t = -gradient Φ (controlTraj hf hab x₀ u_bar b) +
          ∫ s in t..b, (controlJacobian hf hab x₀ u_bar s).adjoint (q s)) →
        EqOn q p (Icc a b) :=
  pontryagin_maximum_principle_freeEndpoint_of_isLocalMin hab hf x₀ u_bar
    hΦ.hasGradientAt (Eventually.of_forall h_opt)

private lemma tendsto_restrict_cost_initial_variation (hf : IsRegularControlField f M L)
    {Φ : E → ℝ} {hab : a ≤ b} (hat : a ≤ t) (htb : t ≤ b) {x₀ δx g_b : E}
    {u_bar : EkelandControl a b U} {p : ℝ → E}
    (hΦ : HasGradientAt Φ g_b (controlTraj hf hab x₀ u_bar b)) (hp_cont : ContinuousOn p (Icc a b))
    (hp_sol : ∀ s ∈ Icc a b,
      p s = -g_b + ∫ r in s..b, (controlJacobian hf hab x₀ u_bar r).adjoint (p r)) :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ *
        (Φ (controlTraj hf htb (controlTraj hf hab x₀ u_bar t + ε • δx)
            (u_bar.restrictIcc hat (le_refl b)) b) -
          Φ (controlTraj hf htb (controlTraj hf hab x₀ u_bar t)
            (u_bar.restrictIcc hat (le_refl b)) b)))
      (𝓝[>] (0 : ℝ)) (𝓝 (inner ℝ (-(p t)) δx)) := by
  have hx_end := controlTraj_restrict_right hf hat htb x₀ u_bar (right_mem_Icc.mpr htb)
  have hp_sub : ∀ s ∈ Icc t b, p s = -g_b + ∫ r in s..b,
      (controlJacobian hf htb (controlTraj hf hab x₀ u_bar t)
        (u_bar.restrictIcc hat (le_refl b)) r).adjoint (p r) := fun s hs ↦ by
    rw [hp_sol s ⟨hat.trans hs.1, hs.2⟩]; congr 1; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
      (u_bar.rep_restrictIcc_ae hat (le_refl b))] with r hr hrs
    rw [uIoc_of_le hs.2] at hrs; have hr_tb : r ∈ Icc t b := ⟨hs.1.trans hrs.1.le, hrs.2⟩
    simp only [controlJacobian_def, hr hr_tb, controlTraj_restrict_right hf hat htb x₀ u_bar hr_tb]
  let x_t := controlTraj hf hab x₀ u_bar t; let u_t := u_bar.restrictIcc hat (le_refl b)
  let q : ℝ → E := fun ε ↦ controlTraj hf htb (x_t + ε • δx) u_t b
  have hbd : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖q ε - controlTraj hf htb x_t u_t b‖ ≤ (‖δx‖ * Real.exp (L * (b - t))) * ε :=
    eventually_mem_nhdsWithin.mono fun ε hε ↦ by
      have h1 := norm_controlTraj_sub_le hf htb (x_t + ε • δx) x_t u_t u_t b (right_mem_Icc.mpr htb)
      rw [add_sub_cancel_left, dist_self, mul_zero, add_zero, norm_smul,
        Real.norm_of_nonneg (le_of_lt hε)] at h1
      exact h1.trans_eq (by ring)
  have hinit := tendsto_inner_initial_variation hf htb x_t δx (-g_b) u_t
    (hp_cont.mono (Icc_subset_Icc_left hat)) hp_sub
  have hlin : Tendsto (fun ε : ℝ ↦ ε⁻¹ * inner ℝ g_b (q ε - controlTraj hf htb x_t u_t b))
      (𝓝[>] (0 : ℝ)) (𝓝 (inner ℝ (-(p t)) δx)) := by
    rw [inner_neg_left]
    exact hinit.neg.congr' (eventually_mem_nhdsWithin.mono fun _ _ ↦ by
      dsimp only; rw [inner_neg_left, mul_neg, neg_neg])
  have hsum := (tendsto_inv_mul_sub_of_hasGradientAt (by rwa [hx_end]) hbd).add hlin
  dsimp only [x_t, u_t, q] at hsum; simpa only [zero_add, sub_add_cancel] using hsum

/-- **Clarke–Vinter Costate / Value-Function Generalized-Gradient Sensitivity** (Clarke & Vinter,
*SIAM J. Control Optim.* 25(5), 1291–1311, 1987): along any globally optimal trajectory `x̄` on
`[a, b]`, `-(p t) ∈ VariationalAnalysis.clarkeGradSubdiff (mayerValueFun hf Φ b t) (x̄(t))` at
every `t ∈ [a, b]`. -/
theorem neg_costate_mem_clarkeGradSubdiff_mayerValueFun (hf : IsRegularControlField f M L)
    {Φ : E → ℝ} {hab : a ≤ b} (hat : a ≤ t) (htb : t ≤ b) {x₀ g_b : E}
    {u_bar : EkelandControl a b U} {p : ℝ → E}
    (h_opt : ∀ u : EkelandControl a b U,
      Φ (controlTraj hf hab x₀ u_bar b) ≤ Φ (controlTraj hf hab x₀ u b))
    (hbdd : ∀ᶠ y in 𝓝 (controlTraj hf hab x₀ u_bar t),
      BddBelow (Φ '' mayerReachableSet hf htb y))
    (hΦ : HasGradientAt Φ g_b (controlTraj hf hab x₀ u_bar b)) (hp_cont : ContinuousOn p (Icc a b))
    (hp_sol : ∀ s ∈ Icc a b,
      p s = -g_b + ∫ r in s..b, (controlJacobian hf hab x₀ u_bar r).adjoint (p r)) :
    -(p t) ∈ VariationalAnalysis.clarkeGradSubdiff (mayerValueFun hf Φ b t)
      (controlTraj hf hab x₀ u_bar t) := by
  set x_t := controlTraj hf hab x₀ u_bar t
  set u_t := u_bar.restrictIcc hat (le_refl b); set V := mayerValueFun hf Φ b t
  have hV_xt : V x_t = Φ (controlTraj hf htb x_t u_t b) :=
    (mayerValueFun_eq_along_optimal hf hat htb h_opt).trans
      (congrArg Φ (controlTraj_restrict_right hf hat htb x₀ u_bar (right_mem_Icc.mpr htb)).symm)
  rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le]; intro v
  have hray := tendsto_line_nhdsGT x_t (-v)
  have hshear : Tendsto (fun ε : ℝ ↦ (x_t + ε • (-v), ε)) (𝓝[>] (0 : ℝ))
      (𝓝 x_t ×ˢ 𝓝[>] (0 : ℝ)) := hray.prodMk tendsto_id
  have hlim_real : Tendsto (fun ε : ℝ ↦
      -(ε⁻¹ * (Φ (controlTraj hf htb (x_t + ε • (-v)) u_t b) - Φ (controlTraj hf htb x_t u_t b))))
      (𝓝[>] (0 : ℝ)) (𝓝 (inner ℝ (-(p t)) v)) := by
    simpa only [inner_neg_right, neg_neg] using
      (tendsto_restrict_cost_initial_variation (δx := -v) hf hat htb hΦ hp_cont hp_sol).neg
  rw [← ((continuous_coe_real_ereal.tendsto _).comp hlim_real).limsup_eq,
    VariationalAnalysis.clarkeDirDeriv_def]
  refine (?_ : Filter.limsup _ (𝓝[>] (0 : ℝ)) ≤ Filter.limsup (fun ε : ℝ ↦
      (((V ((x_t + ε • (-v)) + ε • v) - V (x_t + ε • (-v))) / ε : ℝ) : EReal))
      (𝓝[>] (0 : ℝ))).trans ?_
  · rw [Filter.limsup_eq, Filter.limsup_eq]; refine sInf_le_sInf fun c hc ↦ ?_
    rw [Set.mem_ofPred_eq] at hc ⊢
    filter_upwards [self_mem_nhdsWithin, hray.eventually hbdd, hc] with ε hε hbdd_y hc_ε
    refine le_trans ?_ hc_ε; dsimp only [Function.comp_def]
    have hV_le := mayerValueFun_le_terminal_cost hf htb hbdd_y u_t
    rw [EReal.coe_le_coe_iff, smul_neg, neg_add_cancel_right, hV_xt, div_eq_inv_mul]
    rw [smul_neg] at hV_le
    exact (le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hV_le _) (inv_nonneg.mpr (le_of_lt hε)))
  · rw [Filter.limsup_eq, Filter.limsup_eq]; exact sInf_le_sInf fun _ hc ↦ hshear.eventually hc

/-- **Smoothness collapse of Clarke–Vinter costate sensitivity (`HasGradientAt` form)**: if
`mayerValueFun hf Φ b t` has Fréchet gradient `g_V` at `x̄(t)`, then `-(p t) = g_V`. -/
theorem neg_costate_eq_of_hasGradientAt_mayerValueFun (hf : IsRegularControlField f M L)
    {Φ : E → ℝ} {hab : a ≤ b} (hat : a ≤ t) (htb : t ≤ b) {x₀ g_b g_V : E}
    {u_bar : EkelandControl a b U} {p : ℝ → E}
    (h_opt : ∀ u : EkelandControl a b U,
      Φ (controlTraj hf hab x₀ u_bar b) ≤ Φ (controlTraj hf hab x₀ u b))
    (hbdd : ∀ᶠ y in 𝓝 (controlTraj hf hab x₀ u_bar t),
      BddBelow (Φ '' mayerReachableSet hf htb y))
    (hΦ : HasGradientAt Φ g_b (controlTraj hf hab x₀ u_bar b)) (hp_cont : ContinuousOn p (Icc a b))
    (hp_sol : ∀ s ∈ Icc a b,
      p s = -g_b + ∫ r in s..b, (controlJacobian hf hab x₀ u_bar r).adjoint (p r))
    (hV : HasGradientAt (mayerValueFun hf Φ b t) g_V (controlTraj hf hab x₀ u_bar t)) :
    -(p t) = g_V := by
  set x_t := controlTraj hf hab x₀ u_bar t
  set u_t := u_bar.restrictIcc hat (le_refl b); set V := mayerValueFun hf Φ b t
  have hV_xt : V x_t = Φ (controlTraj hf htb x_t u_t b) :=
    (mayerValueFun_eq_along_optimal hf hat htb h_opt).trans
      (congrArg Φ (controlTraj_restrict_right hf hat htb x₀ u_bar (right_mem_Icc.mpr htb)).symm)
  have hdir_le : ∀ v : E, inner ℝ g_V v ≤ inner ℝ (-(p t)) v := fun v ↦ by
    have hψ_tend := tendsto_restrict_cost_initial_variation (δx := v) hf hat htb hΦ hp_cont hp_sol
    have hbd_v : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖(x_t + ε • v) - x_t‖ ≤ ‖v‖ * ε :=
      eventually_mem_nhdsWithin.mono fun ε hε ↦ by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hε), mul_comm]
    have hV_lin : Tendsto (fun ε : ℝ ↦ ε⁻¹ * inner ℝ g_V ((x_t + ε • v) - x_t))
        (𝓝[>] (0 : ℝ)) (𝓝 (inner ℝ g_V v)) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun ε hε ↦ by
        dsimp only; rw [add_sub_cancel_left, inner_smul_right, inv_mul_cancel_left₀ (ne_of_gt hε)])
    have hV_tend : Tendsto (fun ε : ℝ ↦ ε⁻¹ * (V (x_t + ε • v) - V x_t))
        (𝓝[>] (0 : ℝ)) (𝓝 (inner ℝ g_V v)) := by
      simpa only [zero_add, sub_add_cancel] using
        (tendsto_inv_mul_sub_of_hasGradientAt hV hbd_v).add hV_lin
    refine le_of_tendsto_of_tendsto hV_tend hψ_tend ?_
    filter_upwards [self_mem_nhdsWithin, (tendsto_line_nhdsGT x_t v).eventually hbdd]
      with ε hε hbdd_y
    rw [hV_xt]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mayerValueFun_le_terminal_cost hf htb hbdd_y u_t) _)
      (inv_nonneg.mpr (le_of_lt hε))
  have hzero : inner ℝ (-(p t) - g_V) (-(p t) - g_V) = 0 := by
    have h1 := hdir_le (-(p t) - g_V); have h2 := hdir_le (-(-(p t) - g_V))
    rw [inner_neg_right, inner_neg_right] at h2; rw [inner_sub_left]; linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- **Smoothness collapse of Clarke–Vinter costate sensitivity (`gradient` form)**: if
`mayerValueFun hf Φ b t` is Fréchet differentiable at `x̄(t)`, then
`-(p t) = gradient (mayerValueFun hf Φ b t) (x̄(t))`. -/
theorem neg_costate_eq_gradient_mayerValueFun (hf : IsRegularControlField f M L) {Φ : E → ℝ}
    {hab : a ≤ b} (hat : a ≤ t) (htb : t ≤ b) {x₀ g_b : E} {u_bar : EkelandControl a b U}
    {p : ℝ → E}
    (h_opt : ∀ u : EkelandControl a b U,
      Φ (controlTraj hf hab x₀ u_bar b) ≤ Φ (controlTraj hf hab x₀ u b))
    (hbdd : ∀ᶠ y in 𝓝 (controlTraj hf hab x₀ u_bar t),
      BddBelow (Φ '' mayerReachableSet hf htb y))
    (hΦ : HasGradientAt Φ g_b (controlTraj hf hab x₀ u_bar b)) (hp_cont : ContinuousOn p (Icc a b))
    (hp_sol : ∀ s ∈ Icc a b,
      p s = -g_b + ∫ r in s..b, (controlJacobian hf hab x₀ u_bar r).adjoint (p r))
    (hV : DifferentiableAt ℝ (mayerValueFun hf Φ b t) (controlTraj hf hab x₀ u_bar t)) :
    -(p t) = gradient (mayerValueFun hf Φ b t) (controlTraj hf hab x₀ u_bar t) :=
  neg_costate_eq_of_hasGradientAt_mayerValueFun hf hat htb h_opt hbdd hΦ hp_cont hp_sol
    hV.hasGradientAt
end FreeEndpointPMPAndClarkeVinter

section ClarkeVinterFiniteDim
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {U : Type*} [TopologicalSpace U] {f : E × U → E} {M L a t b : ℝ}

/-- Finite-dimensional specialization of `neg_costate_mem_clarkeGradSubdiff_mayerValueFun` for
continuous `Φ : E → ℝ`. -/
theorem neg_costate_mem_clarkeGradSubdiff_mayerValueFun_of_continuous
    (hf : IsRegularControlField f M L) {Φ : E → ℝ} {hab : a ≤ b} (hat : a ≤ t) (htb : t ≤ b)
    {x₀ g_b : E} {u_bar : EkelandControl a b U} {p : ℝ → E}
    (h_opt : ∀ u : EkelandControl a b U,
      Φ (controlTraj hf hab x₀ u_bar b) ≤ Φ (controlTraj hf hab x₀ u b))
    (hΦ_cont : Continuous Φ) (hΦ : HasGradientAt Φ g_b (controlTraj hf hab x₀ u_bar b))
    (hp_cont : ContinuousOn p (Icc a b))
    (hp_sol : ∀ s ∈ Icc a b,
      p s = -g_b + ∫ r in s..b, (controlJacobian hf hab x₀ u_bar r).adjoint (p r)) :
    -(p t) ∈ VariationalAnalysis.clarkeGradSubdiff (mayerValueFun hf Φ b t)
      (controlTraj hf hab x₀ u_bar t) :=
  neg_costate_mem_clarkeGradSubdiff_mayerValueFun hf hat htb h_opt
    (Eventually.of_forall (bddBelow_image_mayerReachableSet_of_continuous hf htb hΦ_cont))
    hΦ hp_cont hp_sol

/-- Finite-dimensional specialization of `neg_costate_eq_gradient_mayerValueFun` for continuous
`Φ : E → ℝ`. -/
theorem neg_costate_eq_gradient_mayerValueFun_of_continuous (hf : IsRegularControlField f M L)
    {Φ : E → ℝ} {hab : a ≤ b} (hat : a ≤ t) (htb : t ≤ b) {x₀ g_b : E}
    {u_bar : EkelandControl a b U} {p : ℝ → E}
    (h_opt : ∀ u : EkelandControl a b U,
      Φ (controlTraj hf hab x₀ u_bar b) ≤ Φ (controlTraj hf hab x₀ u b))
    (hΦ_cont : Continuous Φ) (hΦ : HasGradientAt Φ g_b (controlTraj hf hab x₀ u_bar b))
    (hp_cont : ContinuousOn p (Icc a b))
    (hp_sol : ∀ s ∈ Icc a b,
      p s = -g_b + ∫ r in s..b, (controlJacobian hf hab x₀ u_bar r).adjoint (p r))
    (hV : DifferentiableAt ℝ (mayerValueFun hf Φ b t) (controlTraj hf hab x₀ u_bar t)) :
    -(p t) = gradient (mayerValueFun hf Φ b t) (controlTraj hf hab x₀ u_bar t) :=
  neg_costate_eq_gradient_mayerValueFun hf hat htb h_opt
    (Eventually.of_forall (bddBelow_image_mayerReachableSet_of_continuous hf htb hΦ_cont))
    hΦ hp_cont hp_sol hV
end ClarkeVinterFiniteDim

/-! ### Benchmark smooth and nonsmooth sharpness witnesses -/

section Witnesses
/-- The scalar integrator `f(x, u) = u` on `ℝ × [-1, 1]` is regular with `M = 1`, `L = 0`. -/
theorem isRegularControlField_scalar_integrator :
    IsRegularControlField (fun q : ℝ × Icc (-1 : ℝ) 1 ↦ (q.2 : ℝ)) 1 0 := by
  have hfd : ∀ (x : ℝ) (u : Icc (-1 : ℝ) 1), fderiv ℝ (fun _ : ℝ ↦ (u : ℝ)) x = 0 :=
    fun _ u ↦ fderiv_const_apply (u : ℝ)
  refine ⟨zero_le_one, le_rfl, continuous_subtypeVal.comp continuous_snd,
    fun _ ↦ by dsimp only; exact contDiff_const, ?_,
    fun _ u ↦ by rw [Real.norm_eq_abs, abs_le]; exact u.property, fun x u ↦ by rw [hfd x u,
        norm_zero]⟩
  rw [show (fun q : ℝ × Icc (-1 : ℝ) 1 ↦ fderiv ℝ (fun _ : ℝ ↦ (q.2 : ℝ)) q.1) = 0 from
    funext fun q ↦ hfd q.1 q.2]
  exact continuous_const

/-- For `x' = u` on `[0, 1]` with `u ∈ [-1, 1]`, the reachable set from `x` is `[x - 1, x + 1]`. -/
theorem mayerReachableSet_scalar_integrator (x : ℝ) :
    mayerReachableSet isRegularControlField_scalar_integrator (zero_le_one : (0 : ℝ) ≤ 1) x =
      Icc (x - 1) (x + 1) := by
  let hf := isRegularControlField_scalar_integrator
  ext y; rw [mem_mayerReachableSet_iff, mem_Icc]; constructor
  · rintro ⟨u, rfl⟩
    have hbd := norm_controlTraj_sub_initial_le hf zero_le_one x u (right_mem_Icc.mpr zero_le_one)
    rw [Real.norm_eq_abs, abs_le] at hbd; exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩
  · rintro ⟨hlo, hhi⟩
    let v : Icc (-1 : ℝ) 1 := ⟨y - x, by linarith, by linarith⟩
    refine ⟨EkelandControl.const 0 1 v, ?_⟩
    rw [controlTraj_eq_add_intervalIntegral_of_ae_eq hf zero_le_one x (EkelandControl.const 0 1 v)
      (EkelandControl.rep_const_ae v).symm 1 (right_mem_Icc.mpr zero_le_one)]
    simp [v]

private lemma const_adjoint_scalar_integrator (c : ℝ)
    (u : EkelandControl (0 : ℝ) 1 (Icc (-1 : ℝ) 1)) (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) :
    (fun _ : ℝ ↦ c) s = -(-c) + ∫ r in s..1,
      (controlJacobian isRegularControlField_scalar_integrator zero_le_one 0 u r).adjoint c := by
  have h0 : (∫ r in s..(1 : ℝ),
      (controlJacobian isRegularControlField_scalar_integrator zero_le_one 0 u r).adjoint c) = 0 :=
    by simp [controlJacobian_def]
  rw [h0]; ring

/-- **Smooth Mayer value function formula**: for `Φ(y) = -y`, `V(0, x) = -x - 1`. -/
theorem mayerValueFun_scalar_integrator_neg_id (x : ℝ) :
    mayerValueFun isRegularControlField_scalar_integrator (fun y : ℝ ↦ -y) 1 0 x = -x - 1 := by
  rw [mayerValueFun_of_le _ _ zero_le_one x, mayerReachableSet_scalar_integrator]
  exact IsLeast.csInf_eq ⟨⟨x + 1, ⟨by linarith, le_rfl⟩, by ring⟩,
    fun _ ⟨_, ⟨_, hy⟩, h⟩ ↦ by linarith⟩

/-- **Smooth positive witness for Clarke–Vinter sensitivity** (`Φ(y) = -y`, `x₀ = 0`, `u ≡ 1`). -/
theorem mayerValueFun_scalar_integrator_smooth_witness :
    let hf := isRegularControlField_scalar_integrator
    let u_bar : EkelandControl (0 : ℝ) 1 (Icc (-1 : ℝ) 1) :=
      EkelandControl.const 0 1 ⟨1, by norm_num, by norm_num⟩
    let p : ℝ → ℝ := fun _ ↦ 1
    DifferentiableAt ℝ (mayerValueFun hf (fun y : ℝ ↦ -y) 1 0) 0 ∧
      gradient (mayerValueFun hf (fun y : ℝ ↦ -y) 1 0) 0 = -1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, p s = -(-1 : ℝ) +
        ∫ r in s..1, (controlJacobian hf zero_le_one 0 u_bar r).adjoint (p r)) ∧
      -(p 0) = gradient (mayerValueFun hf (fun y : ℝ ↦ -y) 1 0) 0 := by
  intro hf u_bar p
  have hderiv : HasDerivAt (mayerValueFun hf (fun y : ℝ ↦ -y) 1 0) (-1) 0 := by
    rw [funext mayerValueFun_scalar_integrator_neg_id]
    exact (hasDerivAt_id (0 : ℝ)).neg.sub_const 1
  have hgrad : gradient (mayerValueFun hf (fun y : ℝ ↦ -y) 1 0) 0 = -1 := by
    rw [gradient_eq_deriv', hderiv.deriv]
  exact ⟨hderiv.differentiableAt, hgrad, const_adjoint_scalar_integrator 1 u_bar, by rw [hgrad]⟩

/-- **Nonsmooth Mayer value function formula**: for `Φ(y) = -y²`, `V(0, x) = -((|x| + 1) ^ 2)`. -/
theorem mayerValueFun_scalar_integrator_neg_sq (x : ℝ) :
    mayerValueFun isRegularControlField_scalar_integrator (fun y : ℝ ↦ -(y ^ 2)) 1 0 x =
      -((|x| + 1) ^ 2) := by
  rw [mayerValueFun_of_le _ _ zero_le_one x, mayerReachableSet_scalar_integrator]
  refine IsLeast.csInf_eq ⟨?_, fun _ ⟨y, ⟨hlo, hhi⟩, h⟩ ↦ ?_⟩
  · rcases le_or_gt 0 x with hx | hx
    · exact ⟨x + 1, ⟨by linarith, le_rfl⟩, by rw [abs_of_nonneg hx]⟩
    · exact ⟨x - 1, ⟨le_rfl, by linarith⟩, by rw [abs_of_neg hx]; ring⟩
  · have habs : |y| ≤ |x| + 1 :=
      abs_le.mpr ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    have hsq : y ^ 2 ≤ (|x| + 1) ^ 2 := by
      rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) habs 2
    linarith

/-- **Nonsmoothness sharpness witness**: although `f(x, u) = u` and `Φ(y) = -y²` are $C^\infty$,
`mayerValueFun` at `t = 0` is **not** differentiable at `x = 0`. -/
theorem not_differentiableAt_mayerValueFun_scalar_integrator_neg_sq :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦ q.2) ∧ ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ -(y ^ 2)) ∧
    ¬ DifferentiableAt ℝ
      (mayerValueFun isRegularControlField_scalar_integrator (fun y : ℝ ↦ -(y ^ 2)) 1 0) 0 := by
  refine ⟨contDiff_snd, (contDiff_id.pow 2).neg, fun hd ↦ not_differentiableAt_abs_zero ?_⟩
  rw [show (abs : ℝ → ℝ) = fun x ↦ (-1 / 2 : ℝ) *
    (mayerValueFun isRegularControlField_scalar_integrator (fun y : ℝ ↦ -(y ^ 2)) 1 0 x +
      x ^ 2 + 1) by ext x; rw [mayerValueFun_scalar_integrator_neg_sq]; linarith [sq_abs x]]
  exact ((hd.add (differentiableAt_id.pow 2)).add (differentiableAt_const 1)).const_mul (-1 / 2)

/-- **Clarke–Vinter nonsmooth costate witness** (`Φ(y) = -y²`, `x₀ = 0`, `u ≡ 1`, `-p(0) = -2`). -/
theorem clarkeGradSubdiff_mayerValueFun_scalar_integrator_neg_sq_witness :
    let hf := isRegularControlField_scalar_integrator
    let u_bar : EkelandControl (0 : ℝ) 1 (Icc (-1 : ℝ) 1) :=
      EkelandControl.const 0 1 ⟨1, by norm_num, by norm_num⟩
    let p : ℝ → ℝ := fun _ ↦ 2
    (∀ u : EkelandControl 0 1 (Icc (-1 : ℝ) 1),
      -((controlTraj hf zero_le_one 0 u_bar 1) ^ 2) ≤
        -((controlTraj hf zero_le_one 0 u 1) ^ 2)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, p s = -(-2 : ℝ) +
        ∫ r in s..1, (controlJacobian hf zero_le_one 0 u_bar r).adjoint (p r)) ∧
      -(p 0) = -2 ∧ (-2 : ℝ) ∈ VariationalAnalysis.clarkeGradSubdiff
        (mayerValueFun hf (fun y : ℝ ↦ -(y ^ 2)) 1 0) 0 := by
  intro hf u_bar p; let Φ : ℝ → ℝ := fun y ↦ -(y ^ 2)
  have hΦ_cont : Continuous Φ := (continuous_id.pow 2).neg
  let u₁ : Icc (-1 : ℝ) 1 := ⟨1, by norm_num, by norm_num⟩
  have hx1 : controlTraj hf zero_le_one 0 u_bar 1 = 1 := by
    rw [controlTraj_eq_add_intervalIntegral_of_ae_eq hf zero_le_one 0 u_bar
      (EkelandControl.rep_const_ae (a := 0) (b := 1) u₁).symm 1 (right_mem_Icc.mpr zero_le_one)]
    simp [u₁]
  have h_opt : ∀ u : EkelandControl 0 1 (Icc (-1 : ℝ) 1),
      Φ (controlTraj hf zero_le_one 0 u_bar 1) ≤ Φ (controlTraj hf zero_le_one 0 u 1) := fun u ↦ by
    have hle := mayerValueFun_le_terminal_cost (Φ := Φ) hf zero_le_one
      (bddBelow_image_mayerReachableSet_of_continuous hf zero_le_one hΦ_cont 0) u
    rw [mayerValueFun_scalar_integrator_neg_sq] at hle
    dsimp only [Φ] at hle ⊢; rw [hx1]; norm_num at hle ⊢; exact hle
  have hd_Φ : HasDerivAt Φ (-2) 1 := by convert (hasDerivAt_pow 2 (1 : ℝ)).neg using 2; norm_num
  have hΦ_grad : HasGradientAt Φ (-2) (controlTraj hf zero_le_one 0 u_bar 1) := by
    rw [hx1]; convert hd_Φ.differentiableAt.hasGradientAt using 1
    rw [gradient_eq_deriv', hd_Φ.deriv]
  have hmem := neg_costate_mem_clarkeGradSubdiff_mayerValueFun_of_continuous (Φ := Φ) hf
    (le_refl 0) zero_le_one h_opt hΦ_cont hΦ_grad continuousOn_const
    (const_adjoint_scalar_integrator 2 u_bar)
  rw [controlTraj_initial] at hmem; dsimp only [p, Φ] at hmem ⊢
  exact ⟨h_opt, const_adjoint_scalar_integrator 2 u_bar, by norm_num [p], hmem⟩
end Witnesses
end Dynamics
