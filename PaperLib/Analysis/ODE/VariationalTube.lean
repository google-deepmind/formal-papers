/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Analysis.ODE.ParametricLinear
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.Normed.Module.Ball.Retraction

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Local Tube Flows, Variational Propagators, and Adjoint Duality

Local smooth-tube ODE theory on arbitrary real Banach spaces `E`, linking tube-smooth vector
fields, radially cut-off flows, Fréchet differentiability along variational propagators,
dual/adjoint propagator equations, and piecewise absolutely continuous gluing:

1. **Closed tubes and spatial Fréchet calculus**: `ODE.tubeSet`, `ODE.isCompact_tubeSet`,
   `ODE.tubeSpatialDeriv`, `ODE.IsTubeSmooth`, interior spatial `C¹` continuity and
   `HasFDerivAt`, uniform operator-norm bounds on smaller tubes, local joint Lipschitz bounds,
   and quadratic spatial Taylor estimates.
2. **Radially cut-off tube flows**: `ODE.tubeCutField`, `ODE.tubeFlow`, Grönwall trapping
   inside `ball (x t) ρ'`, connectedness uniqueness on `[a, b]`, and the sharp `β`-rate
   exponential sensitivity bound.
3. **Variational linear propagators and Fréchet differentiability**: `ODE.variationalGenerator`,
   `ODE.variationalPropagator`, quadratic variational Taylor remainder, exact Fréchet
   differentiability of `ODE.tubeFlow` with respect to initial state, and generator comparison.
4. **Dual linear operators, adjoint propagators, and piecewise AC gluing**: `ODE.dualCompCLM`,
   pairing constancy, right-time adjoint propagator equation, and piecewise `C¹` AC gluing.
5. **Nontrivial active and sharpness witnesses**: `y' = y ^ 2` around `0` on `[0, 1]` vs.
   finite-time blow-up from `y(0) = 2`.

## Main declarations

* `ODE.tubeSet`, `ODE.tubeSet_def`, `ODE.mem_tubeSet_iff`, `ODE.tubeSet_mono_radius`,
  `ODE.tubeSet_mono_time`, `ODE.isCompact_tubeSet`.
* `ODE.tubeSpatialDeriv`, `ODE.tubeSpatialDeriv_def`,
  `ODE.tubeSpatialDeriv_eq_fderiv_of_mem_ball`,
  `ODE.tubeSpatialDeriv_eq_fderiv_of_differentiableAt`.
* `ODE.IsTubeSmooth`, `ODE.isTubeSmooth_def`, `ODE.isTubeSmooth_iff`,
  `ODE.IsTubeSmooth.of_contDiff`, `ODE.IsTubeSmooth.mono_time`, `ODE.IsTubeSmooth.mono_radius`,
  `ODE.IsTubeSmooth.continuousOn_uncurry`, `ODE.IsTubeSmooth.continuousOn_tubeSpatialDeriv_of_lt`,
  `ODE.IsTubeSmooth.exists_norm_fderiv_le_of_lt`, `ODE.IsTubeSmooth.exists_jointLipschitz_near`,
  `ODE.IsTubeSmooth.norm_image_sub_sub_fderiv_le`.
* `ODE.tubeCutField`, `ODE.tubeCutField_def`, `ODE.tubeCutField_apply`,
  `ODE.tubeCutField_eq_of_mem_closedBall`, `ODE.continuousOn_tubeCutField`,
  `ODE.lipschitzOn_tubeCutField`.
* `ODE.tubeFlow`, `ODE.tubeFlow_def`, `ODE.tubeFlow_init`, `ODE.continuousOn_tubeFlow`,
  `ODE.tubeFlow_eq_integral`, `ODE.hasDerivWithinAt_tubeFlow`, `ODE.hasDerivAt_tubeFlow`,
  `ODE.tubeFlow_mem_ball_of_isTubeSmooth`, `ODE.eqOn_tubeFlow_of_hasDerivAt`,
  `ODE.norm_sub_le_exp_of_mem_closedBall`, `ODE.norm_tubeFlow_sub_le_exp`.
* `ODE.variationalGenerator`, `ODE.variationalPropagator`, `ODE.variationalPropagator_self`,
  `ODE.variationalPropagator_comp`, `ODE.norm_tubeFlow_sub_sub_variationalPropagator_le`,
  `ODE.hasFDerivAt_tubeFlow`, `ODE.norm_linearPropagator_extendIcc_sub_le`.
* `ODE.dualCompCLM`, `ODE.dualCompCLM_def`, `ODE.dualCompCLM_apply`, `ODE.norm_dualCompCLM_le`,
  `ODE.hasDerivAt_dual_eval_zero`, `ODE.hasDerivAt_comp_linearPropagator_right`,
  `ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_of_piecewise`.
* `ODE.isTubeSmooth_sq_witness`, `ODE.tubeFlow_sq_local_not_global_witness`.

## References

* William W. Hager, *Extension of Switch Point Algorithm to Boundary-Value Problems*,
  arXiv:2307.09722 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped NNReal

namespace ODE

/-! ### 1. Closed Tubes, Spatial Fréchet Derivatives, and Tube Smoothness -/

section TubeSet

variable {E : Type*} [PseudoMetricSpace E]

/-- Closed space-time tube of spatial radius `ρ` around a curve `x : ℝ → E` over `[a, b]`:
`{(t, y) | t ∈ [a, b] ∧ y ∈ closedBall (x t) ρ}`. -/
def tubeSet (x : ℝ → E) (a b ρ : ℝ) : Set (ℝ × E) :=
  {p | p.1 ∈ Icc a b ∧ p.2 ∈ closedBall (x p.1) ρ}

/-- Defining formula for `ODE.tubeSet`. -/
theorem tubeSet_def (x : ℝ → E) (a b ρ : ℝ) :
    tubeSet x a b ρ = {p | p.1 ∈ Icc a b ∧ p.2 ∈ closedBall (x p.1) ρ} := rfl

/-- Membership characterization for `ODE.tubeSet`. -/
@[simp, grind =]
theorem mem_tubeSet_iff (x : ℝ → E) (a b ρ : ℝ) (p : ℝ × E) :
    p ∈ tubeSet x a b ρ ↔ p.1 ∈ Icc a b ∧ p.2 ∈ closedBall (x p.1) ρ := Iff.rfl

/-- Monotonicity of `ODE.tubeSet` in the spatial radius `ρ`. -/
theorem tubeSet_mono_radius {x : ℝ → E} {a b ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    tubeSet x a b ρ₁ ⊆ tubeSet x a b ρ₂ := fun _ hp ↦
  ⟨hp.1, closedBall_subset_closedBall hρ hp.2⟩

/-- Monotonicity of `ODE.tubeSet` in the time interval `[a, b]`. -/
theorem tubeSet_mono_time {x : ℝ → E} {a₁ a₂ b₁ b₂ ρ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    tubeSet x a₁ b₁ ρ ⊆ tubeSet x a₂ b₂ ρ := fun _ hp ↦
  ⟨Icc_subset_Icc ha hb hp.1, hp.2⟩

/-- In a proper pseudometric space, the closed tube `ODE.tubeSet x a b ρ` around a curve `x`
continuous on `[a, b]` is compact. -/
theorem isCompact_tubeSet [ProperSpace E] {x : ℝ → E} {a b ρ : ℝ}
    (hx : ContinuousOn x (Icc a b)) : IsCompact (tubeSet x a b ρ) := by
  rcases lt_or_ge b a with hba | _
  · have hempty : tubeSet x a b ρ = ∅ := by
      ext p; simp only [mem_tubeSet_iff, mem_empty_iff_false, iff_false, not_and]
      intro hp; linarith [hp.1, hp.2]
    exact hempty ▸ isCompact_empty
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hx).isBounded.subset_closedBall (x a)
  have hsub : tubeSet x a b ρ ⊆ Icc a b ×ˢ closedBall (x a) (ρ + R) := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    have hxt : dist (x t) (x a) ≤ R := mem_closedBall.mp (hR ⟨t, ht, rfl⟩)
    exact ⟨ht, mem_closedBall.mpr ((dist_triangle y (x t) (x a)).trans (add_le_add hy hxt))⟩
  have hcont : ContinuousOn (fun p : ℝ × E ↦ dist p.2 (x p.1)) (Icc a b ×ˢ univ) :=
    continuous_dist.comp_continuousOn
      (continuousOn_snd.prodMk
        (hx.comp (continuousOn_fst : ContinuousOn Prod.fst (Icc a b ×ˢ (univ : Set E)))
          fun _ hp ↦ hp.1))
  have heq : tubeSet x a b ρ =
      (Icc a b ×ˢ univ) ∩ (fun p : ℝ × E ↦ dist p.2 (x p.1)) ⁻¹' Iic ρ := by
    ext ⟨t, y⟩; simp [mem_tubeSet_iff, mem_closedBall]
  exact (isCompact_Icc.prod (isCompact_closedBall (x a) (ρ + R))).of_isClosed_subset
    (heq ▸ hcont.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_univ) isClosed_Iic) hsub

end TubeSet

section TubeSmoothDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Spatial Fréchet derivative within the closed ball `closedBall (x t) ρ` at `(t, y)`. -/
noncomputable def tubeSpatialDeriv (F : ℝ → E → E) (x : ℝ → E) (ρ t : ℝ) (y : E) : E →L[ℝ] E :=
  fderivWithin ℝ (F t) (closedBall (x t) ρ) y

/-- Defining formula for `ODE.tubeSpatialDeriv`. -/
theorem tubeSpatialDeriv_def (F : ℝ → E → E) (x : ℝ → E) (ρ t : ℝ) (y : E) :
    tubeSpatialDeriv F x ρ t y = fderivWithin ℝ (F t) (closedBall (x t) ρ) y := rfl

/-- Inside `ball (x t) ρ`, `ODE.tubeSpatialDeriv` coincides with `fderiv ℝ (F t) y`. -/
theorem tubeSpatialDeriv_eq_fderiv_of_mem_ball {F : ℝ → E → E} {x : ℝ → E} {ρ t : ℝ} {y : E}
    (hy : y ∈ ball (x t) ρ) : tubeSpatialDeriv F x ρ t y = fderiv ℝ (F t) y :=
  fderivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_ball.mem_nhds hy) ball_subset_closedBall)

private theorem uniqueDiffOn_closedBall_of_pos {c : E} {r : ℝ} (hr : 0 < r) :
    UniqueDiffOn ℝ (closedBall c r) :=
  uniqueDiffOn_convex (convex_closedBall c r)
    ⟨c, interior_mono ball_subset_closedBall (by simpa [isOpen_ball.interior_eq] using hr)⟩

/-- For `0 < ρ`, at any point `y ∈ closedBall (x t) ρ` where `F t` is differentiable,
`ODE.tubeSpatialDeriv` coincides with `fderiv ℝ (F t) y`. -/
theorem tubeSpatialDeriv_eq_fderiv_of_differentiableAt {F : ℝ → E → E} {x : ℝ → E} {ρ t : ℝ}
    {y : E} (hρ : 0 < ρ) (hy : y ∈ closedBall (x t) ρ) (hF : DifferentiableAt ℝ (F t) y) :
    tubeSpatialDeriv F x ρ t y = fderiv ℝ (F t) y :=
  hF.hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_closedBall_of_pos hρ y hy)

/-- A vector field `F : ℝ → E → E` is **tube-smooth** around `x : ℝ → E` on `[a, b]` with radius
`ρ` and spatial derivative Lipschitz constant `L : ℝ≥0` if `x` is continuous on `[a, b]`, `a < b`,
`0 < ρ`, `Function.uncurry F` is `C¹` on `tubeSet x a b ρ`, and `tubeSpatialDeriv F x ρ t` is
`L`-Lipschitz on `closedBall (x t) ρ` for all `t ∈ [a, b]`. -/
def IsTubeSmooth (F : ℝ → E → E) (x : ℝ → E) (a b ρ : ℝ) (L : ℝ≥0) : Prop :=
  ContinuousOn x (Icc a b) ∧ a < b ∧ 0 < ρ ∧
    ContDiffOn ℝ 1 (Function.uncurry F) (tubeSet x a b ρ) ∧
    ∀ t ∈ Icc a b, LipschitzOnWith L (tubeSpatialDeriv F x ρ t) (closedBall (x t) ρ)

/-- Defining formula for `ODE.IsTubeSmooth`. -/
theorem isTubeSmooth_def (F : ℝ → E → E) (x : ℝ → E) (a b ρ : ℝ) (L : ℝ≥0) :
    IsTubeSmooth F x a b ρ L =
      (ContinuousOn x (Icc a b) ∧ a < b ∧ 0 < ρ ∧
        ContDiffOn ℝ 1 (Function.uncurry F) (tubeSet x a b ρ) ∧
        ∀ t ∈ Icc a b, LipschitzOnWith L (tubeSpatialDeriv F x ρ t) (closedBall (x t) ρ)) := rfl

/-- Equivalence characterization for `ODE.IsTubeSmooth`. -/
@[simp, grind =]
theorem isTubeSmooth_iff (F : ℝ → E → E) (x : ℝ → E) (a b ρ : ℝ) (L : ℝ≥0) :
    IsTubeSmooth F x a b ρ L ↔
      ContinuousOn x (Icc a b) ∧ a < b ∧ 0 < ρ ∧
        ContDiffOn ℝ 1 (Function.uncurry F) (tubeSet x a b ρ) ∧
        ∀ t ∈ Icc a b, LipschitzOnWith L (tubeSpatialDeriv F x ρ t) (closedBall (x t) ρ) :=
  Iff.rfl

section Accessors

variable {F : ℝ → E → E} {x : ℝ → E} {a b ρ : ℝ} {L : ℝ≥0}

/-- Continuity of the center curve `x` on `[a, b]` from `ODE.IsTubeSmooth`. -/
theorem IsTubeSmooth.continuousOn_center (h : IsTubeSmooth F x a b ρ L) :
    ContinuousOn x (Icc a b) := h.1

/-- Strict ordering `a < b` of the time endpoints from `ODE.IsTubeSmooth`. -/
theorem IsTubeSmooth.lt (h : IsTubeSmooth F x a b ρ L) : a < b := h.2.1

/-- Positivity of the spatial tube radius `0 < ρ` from `ODE.IsTubeSmooth`. -/
theorem IsTubeSmooth.radius_pos (h : IsTubeSmooth F x a b ρ L) : 0 < ρ := h.2.2.1

/-- Joint `C¹` regularity of `uncurry F` on `tubeSet x a b ρ` from `ODE.IsTubeSmooth`. -/
theorem IsTubeSmooth.contDiffOn (h : IsTubeSmooth F x a b ρ L) :
    ContDiffOn ℝ 1 (Function.uncurry F) (tubeSet x a b ρ) := h.2.2.2.1

/-- Spatial `L`-Lipschitz regularity of `tubeSpatialDeriv F x ρ t` on `closedBall (x t) ρ`. -/
theorem IsTubeSmooth.lipschitzOnWith_tubeSpatialDeriv (h : IsTubeSmooth F x a b ρ L) {t : ℝ}
    (ht : t ∈ Icc a b) : LipschitzOnWith L (tubeSpatialDeriv F x ρ t) (closedBall (x t) ρ) :=
  h.2.2.2.2 t ht

/-- Joint continuity of `Function.uncurry F` on `tubeSet x a b ρ` from `ODE.IsTubeSmooth`. -/
theorem IsTubeSmooth.continuousOn_uncurry (h : IsTubeSmooth F x a b ρ L) :
    ContinuousOn (Function.uncurry F) (tubeSet x a b ρ) := h.contDiffOn.continuousOn

/-- Constructing `ODE.IsTubeSmooth` from a globally `C¹` vector field `Function.uncurry F` whose
spatial derivative `fderiv ℝ (F t)` is `L`-Lipschitz on `closedBall (x t) ρ` for `t ∈ [a, b]`. -/
theorem IsTubeSmooth.of_contDiff {F : ℝ → E → E} {x : ℝ → E} {a b ρ : ℝ} {L : ℝ≥0}
    (hx : ContinuousOn x (Icc a b)) (hab : a < b) (hρ : 0 < ρ)
    (hF : ContDiff ℝ 1 (Function.uncurry F))
    (hL : ∀ t ∈ Icc a b, LipschitzOnWith L (fun y ↦ fderiv ℝ (F t) y) (closedBall (x t) ρ)) :
    IsTubeSmooth F x a b ρ L := by
  refine ⟨hx, hab, hρ, hF.contDiffOn, fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  have hdiff : ∀ w, DifferentiableAt ℝ (F t) w := fun w ↦
    ((hF.differentiable one_ne_zero).comp (differentiable_const t |>.prodMk differentiable_id)) w
  rw [tubeSpatialDeriv_eq_fderiv_of_differentiableAt hρ hy (hdiff y),
    tubeSpatialDeriv_eq_fderiv_of_differentiableAt hρ hz (hdiff z)]
  exact (hL t ht).dist_le_mul y hy z hz

/-- Restricting `ODE.IsTubeSmooth` to a nondegenerate subinterval `[a', b'] ⊆ [a, b]`. -/
theorem IsTubeSmooth.mono_time (h : IsTubeSmooth F x a b ρ L) {a' b' : ℝ} (ha'b' : a' < b')
    (ha : a ≤ a') (hb : b' ≤ b) : IsTubeSmooth F x a' b' ρ L :=
  ⟨h.continuousOn_center.mono (Icc_subset_Icc ha hb), ha'b', h.radius_pos,
    h.contDiffOn.mono (tubeSet_mono_time ha hb), fun _ ht ↦
      h.lipschitzOnWith_tubeSpatialDeriv (Icc_subset_Icc ha hb ht)⟩

end Accessors

private lemma exists_local_tube_nbhd {x : ℝ → E} {a b ρ : ℝ}
    (hx : ContinuousOn x (Icc a b)) (hab : a < b) {t : ℝ} (ht : t ∈ Icc a b)
    {y : E} (hy : y ∈ ball (x t) ρ) :
    ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧
      (Icc a b ∩ ball t δ) ×ˢ ball y r ⊆ tubeSet x a b ρ ∧
      UniqueDiffOn ℝ ((Icc a b ∩ ball t δ) ×ˢ ball y r) := by
  set r := (ρ - dist y (x t)) / 2
  have hr : 0 < r := by have hlt : dist y (x t) < ρ := mem_ball.mp hy; dsimp [r]; linarith
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.continuousWithinAt_iff.mp (hx t ht) r hr
  refine ⟨δ, r, hδ, hr, ?_, ?_⟩
  · rintro ⟨τ, z⟩ ⟨⟨hτ_Icc, hτ_ball⟩, hz_ball⟩
    have hx_dist : dist (x τ) (x t) < r := by
      rcases eq_or_ne τ t with rfl | _
      · simpa only [dist_self] using hr
      · exact hδ_bound hτ_Icc hτ_ball
    rw [mem_ball] at hz_ball
    refine ⟨hτ_Icc, mem_closedBall.mpr ?_⟩
    calc dist z (x τ) ≤ dist z y + (dist y (x t) + dist (x t) (x τ)) :=
          (dist_triangle z y (x τ)).trans (by gcongr; exact dist_triangle y (x t) (x τ))
      _ ≤ r + dist y (x t) + r := by rw [dist_comm (x t) (x τ)]; linarith
      _ = ρ := by dsimp [r]; ring
  · have hleft : max a (t - δ) < min b (t + δ) := by
      simp only [lt_min_iff, max_lt_iff]
      exact ⟨⟨hab, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩
    set τ₀ := (max a (t - δ) + min b (t + δ)) / 2
    have h1 : max a (t - δ) < τ₀ := by dsimp [τ₀]; linarith
    have h2 : τ₀ < min b (t + δ) := by dsimp [τ₀]; linarith
    have hτ₀ : τ₀ ∈ Ioo a b ∩ ball t δ := ⟨⟨(le_max_left _ _).trans_lt h1,
      h2.trans_le (min_le_left _ _)⟩, mem_ball.mpr (by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right a (t - δ)], by linarith [min_le_right b (t + δ)]⟩)⟩
    have hsub : (Ioo a b ∩ ball t δ) ×ˢ ball y r ⊆ (Icc a b ∩ ball t δ) ×ˢ ball y r :=
      prod_mono (inter_subset_inter_left _ Ioo_subset_Icc_self) Subset.rfl
    refine uniqueDiffOn_convex (((convex_Icc a b).inter (convex_ball t δ)).prod (convex_ball y r))
      ⟨(τ₀, y), interior_mono hsub ?_⟩
    rw [((isOpen_Ioo.inter isOpen_ball).prod isOpen_ball).interior_eq]
    exact ⟨hτ₀, mem_ball_self hr⟩

/-- On any strictly smaller closed tube `ODE.tubeSet x a b ρ'` (`ρ' < ρ`), `F t` is Fréchet
differentiable everywhere in the tube and `(t, y) ↦ fderiv ℝ (F t) y` is jointly continuous on the
tube, on arbitrary real normed spaces without `[ProperSpace E]`. -/
theorem IsTubeSmooth.continuousOn_tubeSpatialDeriv_of_lt {F : ℝ → E → E} {x : ℝ → E}
    {a b ρ : ℝ} {L : ℝ≥0} (h : IsTubeSmooth F x a b ρ L) {ρ' : ℝ}
    (hρ' : ρ' < ρ) :
    ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (F p.1) p.2) (tubeSet x a b ρ') ∧
      ∀ p ∈ tubeSet x a b ρ', HasFDerivAt (F p.1) (fderiv ℝ (F p.1) p.2) p.2 := by
  have hslice : ∀ p ∈ tubeSet x a b ρ',
      ∃ U : Set (ℝ × E), U ∈ 𝓝[tubeSet x a b ρ'] p ∧
        ContinuousOn (fun q : ℝ × E ↦ fderiv ℝ (F q.1) q.2) U ∧
        ∀ q ∈ U, HasFDerivAt (F q.1) (fderiv ℝ (F q.1) q.2) q.2 := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    obtain ⟨δ, r, hδ, hr, hU_sub, hU_ud⟩ := exists_local_tube_nbhd h.continuousOn_center h.lt ht
      (mem_ball.mpr ((mem_closedBall.mp hy).trans_lt hρ'))
    set U := (Icc a b ∩ ball t δ) ×ˢ ball y r
    have hU_c1 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) (Function.uncurry F) U := by
      simpa only [zero_add] using h.contDiffOn.mono hU_sub
    have hU_diff := (contDiffOn_succ_iff_fderivWithin hU_ud).mp hU_c1
    have hderiv_eq : ∀ q ∈ U,
        HasFDerivAt (F q.1)
          ((fderivWithin ℝ (Function.uncurry F) U q).comp (ContinuousLinearMap.inr ℝ ℝ E)) q.2 ∧
        fderiv ℝ (F q.1) q.2 =
          (fderivWithin ℝ (Function.uncurry F) U q).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
      rintro ⟨τ, z⟩ hq
      have hcomp := (hU_diff.1 (τ, z) hq).hasFDerivWithinAt.comp z
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) τ z).hasFDerivWithinAt (fun w hw ↦ ⟨hq.1, hw⟩)
      have hfa := hcomp.hasFDerivAt (isOpen_ball.mem_nhds hq.2)
      exact ⟨hfa, hfa.fderiv⟩
    refine ⟨U, mem_nhdsWithin.mpr ⟨ball t δ ×ˢ ball y r, isOpen_ball.prod isOpen_ball,
        ⟨mem_ball_self hδ, mem_ball_self hr⟩,
        fun ⟨_, _⟩ ⟨⟨h1, h2⟩, ⟨h3, _⟩⟩ ↦ ⟨⟨h3, h1⟩, h2⟩⟩,
      (((ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip
          (ContinuousLinearMap.inr ℝ ℝ E)).continuous.comp_continuousOn
        hU_diff.2.2.continuousOn).congr fun q hq ↦ (hderiv_eq q hq).2,
      fun q hq ↦ by rw [(hderiv_eq q hq).2]; exact (hderiv_eq q hq).1⟩
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨U, hU_nhds, hU_cont, _⟩ := hslice p hp
    exact (hU_cont p (mem_of_mem_nhdsWithin hp hU_nhds)).mono_of_mem_nhdsWithin hU_nhds
  · obtain ⟨U, hU_nhds, _, hU_diff⟩ := hslice p hp
    exact hU_diff p (mem_of_mem_nhdsWithin hp hU_nhds)

/-- Shrinking the spatial radius of `ODE.IsTubeSmooth` preserves tube smoothness for all
`0 < ρ' ≤ ρ`. -/
theorem IsTubeSmooth.mono_radius {F : ℝ → E → E} {x : ℝ → E} {a b ρ : ℝ} {L : ℝ≥0}
    (h : IsTubeSmooth F x a b ρ L) {ρ' : ℝ} (hρ'₀ : 0 < ρ') (hρ' : ρ' ≤ ρ) :
    IsTubeSmooth F x a b ρ' L := by
  rcases hρ'.eq_or_lt with rfl | hlt
  · exact h
  have hreg := (h.continuousOn_tubeSpatialDeriv_of_lt hlt).2
  refine ⟨h.continuousOn_center, h.lt, hρ'₀, h.contDiffOn.mono (tubeSet_mono_radius hρ'),
    fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  have hdy : DifferentiableAt ℝ (F t) y := (hreg (t, y) ⟨ht, hy⟩).differentiableAt
  have hdz : DifferentiableAt ℝ (F t) z := (hreg (t, z) ⟨ht, hz⟩).differentiableAt
  rw [tubeSpatialDeriv_eq_fderiv_of_differentiableAt hρ'₀ hy hdy,
    tubeSpatialDeriv_eq_fderiv_of_differentiableAt hρ'₀ hz hdz,
    ← tubeSpatialDeriv_eq_fderiv_of_differentiableAt h.radius_pos
      (closedBall_subset_closedBall hρ' hy) hdy,
    ← tubeSpatialDeriv_eq_fderiv_of_differentiableAt h.radius_pos
      (closedBall_subset_closedBall hρ' hz) hdz]
  exact (h.lipschitzOnWith_tubeSpatialDeriv ht).dist_le_mul
    y (closedBall_subset_closedBall hρ' hy) z (closedBall_subset_closedBall hρ' hz)

/-- On any strictly smaller tube `ODE.tubeSet x a b ρ'` (`0 < ρ' < ρ`), the operator norm
`‖fderiv ℝ (F t) y‖` is uniformly bounded by a nonnegative constant `β`, without assuming
`[ProperSpace E]`. -/
theorem IsTubeSmooth.exists_norm_fderiv_le_of_lt {F : ℝ → E → E} {x : ℝ → E} {a b ρ : ℝ}
    {L : ℝ≥0} (h : IsTubeSmooth F x a b ρ L) {ρ' : ℝ} (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ p ∈ tubeSet x a b ρ', ‖fderiv ℝ (F p.1) p.2‖ ≤ β := by
  have hreg := h.continuousOn_tubeSpatialDeriv_of_lt hρ'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hreg.1.comp (continuousOn_id.prodMk h.continuousOn_center) fun t ht ↦
      ⟨ht, mem_closedBall_self hρ'₀.le⟩)
  refine ⟨max M 0 + (L : ℝ) * ρ', by positivity, fun ⟨t, y⟩ ⟨ht, hy⟩ ↦ ?_⟩
  have hdy : DifferentiableAt ℝ (F t) y := (hreg.2 (t, y) ⟨ht, hy⟩).differentiableAt
  have hdx : DifferentiableAt ℝ (F t) (x t) :=
    (hreg.2 (t, x t) ⟨ht, mem_closedBall_self hρ'₀.le⟩).differentiableAt
  have hlip := (h.lipschitzOnWith_tubeSpatialDeriv ht).dist_le_mul
    y (closedBall_subset_closedBall hρ'.le hy) (x t) (mem_closedBall_self h.radius_pos.le)
  rw [tubeSpatialDeriv_eq_fderiv_of_differentiableAt h.radius_pos
      (closedBall_subset_closedBall hρ'.le hy) hdy,
    tubeSpatialDeriv_eq_fderiv_of_differentiableAt h.radius_pos
      (mem_closedBall_self h.radius_pos.le) hdx, dist_eq_norm] at hlip
  exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add ((hM t ht).trans (le_max_left M 0))
    (hlip.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) L.coe_nonneg)))

/-- Near any point `(t₀, y₀)` with `t₀ ∈ [a, b]` and `y₀ ∈ ball (x t₀) ρ`, `Function.uncurry F`
is jointly Lipschitz on `(Icc a b ∩ closedBall t₀ δ) ×ˢ closedBall y₀ δ ⊆ tubeSet x a b ρ` for
some `δ > 0` and `M : ℝ≥0`, without assuming `[ProperSpace E]`. -/
theorem IsTubeSmooth.exists_jointLipschitz_near {F : ℝ → E → E} {x : ℝ → E} {a b ρ : ℝ}
    {L : ℝ≥0} (h : IsTubeSmooth F x a b ρ L) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    {y₀ : E} (hy₀ : y₀ ∈ ball (x t₀) ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℝ≥0,
      (Icc a b ∩ closedBall t₀ δ) ×ˢ closedBall y₀ δ ⊆ tubeSet x a b ρ ∧
      LipschitzOnWith M (Function.uncurry F)
        ((Icc a b ∩ closedBall t₀ δ) ×ˢ closedBall y₀ δ) := by
  obtain ⟨δ₁, r₁, hδ₁, hr₁, hU_sub, hU_ud⟩ :=
    exists_local_tube_nbhd h.continuousOn_center h.lt ht₀ hy₀
  set U := (Icc a b ∩ ball t₀ δ₁) ×ˢ ball y₀ r₁
  have hU_c1 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) (Function.uncurry F) U := by
    simpa only [zero_add] using h.contDiffOn.mono hU_sub
  have hU_diff := (contDiffOn_succ_iff_fderivWithin hU_ud).mp hU_c1
  obtain ⟨η, hη, hη_bound⟩ := Metric.continuousWithinAt_iff.mp
    (hU_diff.2.2.continuousOn (t₀, y₀) ⟨⟨ht₀, mem_ball_self hδ₁⟩, mem_ball_self hr₁⟩) 1 zero_lt_one
  set δ := min (δ₁ / 2) (min (r₁ / 2) (η / 2))
  have hδ : 0 < δ := lt_min (half_pos hδ₁) (lt_min (half_pos hr₁) (half_pos hη))
  set S := (Icc a b ∩ closedBall t₀ δ) ×ˢ closedBall y₀ δ
  have hSU : S ⊆ U := fun ⟨_, _⟩ ⟨⟨h1, h2⟩, h3⟩ ↦
    ⟨⟨h1, (mem_closedBall.mp h2).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁))⟩,
      (mem_closedBall.mp h3).trans_lt
        (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr₁))⟩
  set M : ℝ≥0 := ⟨‖fderivWithin ℝ (Function.uncurry F) U (t₀, y₀)‖ + 1, by positivity⟩
  refine ⟨δ, hδ, M, hSU.trans hU_sub, LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine (((convex_Icc a b).inter (convex_closedBall t₀ δ)).prod (convex_closedBall y₀ δ))
    |>.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun r hr ↦ (hU_diff.1 r (hSU hr)).hasFDerivWithinAt.mono hSU) (fun r hr ↦ ?_) hq hp
  have hδη : δ < η := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hη)
  have hr_dist : dist r (t₀, y₀) < η := by
    rw [Prod.dist_eq]
    exact max_lt ((mem_closedBall.mp hr.1.2).trans_lt hδη) ((mem_closedBall.mp hr.2).trans_lt hδη)
  have h1 := hη_bound (hSU hr) hr_dist
  rw [dist_eq_norm] at h1
  have hM_eq : (M : ℝ) = ‖fderivWithin ℝ (Function.uncurry F) U (t₀, y₀)‖ + 1 := rfl
  exact (norm_le_norm_add_norm_sub' _
    (fderivWithin ℝ (Function.uncurry F) U (t₀, y₀))).trans (by linarith)

/-- Second-order spatial Taylor remainder bound inside the open tube `ball (x t) ρ`:
`‖F t z - F t y - fderiv ℝ (F t) y (z - y)‖ ≤ (L : ℝ) * ‖z - y‖ ^ 2`. -/
theorem IsTubeSmooth.norm_image_sub_sub_fderiv_le {F : ℝ → E → E} {x : ℝ → E} {a b ρ : ℝ}
    {L : ℝ≥0} (h : IsTubeSmooth F x a b ρ L) {t : ℝ} (ht : t ∈ Icc a b)
    {y z : E} (hy : y ∈ ball (x t) ρ) (hz : z ∈ ball (x t) ρ) :
    ‖F t z - F t y - fderiv ℝ (F t) y (z - y)‖ ≤ (L : ℝ) * ‖z - y‖ ^ 2 := by
  set ρ' := max (max (dist y (x t)) (dist z (x t))) (ρ / 2)
  have hρ' : ρ' < ρ :=
    max_lt (max_lt (mem_ball.mp hy) (mem_ball.mp hz)) (half_lt_self h.radius_pos)
  have hreg := (h.continuousOn_tubeSpatialDeriv_of_lt hρ').2
  have hy_cb : y ∈ closedBall (x t) ρ' :=
    mem_closedBall.mpr ((le_max_left _ _).trans (le_max_left _ _))
  have hz_cb : z ∈ closedBall (x t) ρ' :=
    mem_closedBall.mpr ((le_max_right _ _).trans (le_max_left _ _))
  have hcb := convex_closedBall (x t) ρ'
  have hseg_bound : ∀ w ∈ segment ℝ y z,
      ‖fderiv ℝ (F t) w - fderiv ℝ (F t) y‖ ≤ (L : ℝ) * ‖z - y‖ := by
    intro w hw
    have hw_ball : w ∈ ball (x t) ρ :=
      closedBall_subset_ball hρ' (hcb.segment_subset hy_cb hz_cb hw)
    have hlip := (h.lipschitzOnWith_tubeSpatialDeriv ht).dist_le_mul
      w (ball_subset_closedBall hw_ball) y (ball_subset_closedBall hy)
    rw [tubeSpatialDeriv_eq_fderiv_of_mem_ball hw_ball,
      tubeSpatialDeriv_eq_fderiv_of_mem_ball hy, dist_eq_norm, dist_eq_norm] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hw) L.coe_nonneg)
  have hmvt := (convex_segment (𝕜 := ℝ) y z).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := F t) (f' := fun w ↦ fderiv ℝ (F t) w)
    (fun w hw ↦ by
      simpa only using (hreg (t, w) ⟨ht, hcb.segment_subset hy_cb hz_cb hw⟩).hasFDerivWithinAt)
    hseg_bound (left_mem_segment ℝ y z) (right_mem_segment ℝ y z)
  exact hmvt.trans_eq (by rw [mul_assoc, ← pow_two])

end TubeSmoothDefs

/-! ### 2. Radially Cut-Off Tube Flows, Trapping, and Sharp Sensitivity -/

section TubeFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radially cut-off vector field around a center curve `x : ℝ → E` of radius `ρ`:
`tubeCutField F x ρ t y = F t (TauCeti.centeredRadialRetraction (x t) ρ y)`. -/
noncomputable def tubeCutField (F : ℝ → E → E) (x : ℝ → E) (ρ t : ℝ) (y : E) : E :=
  F t (TauCeti.centeredRadialRetraction (x t) ρ y)

/-- Defining formula for `ODE.tubeCutField`. -/
theorem tubeCutField_def (F : ℝ → E → E) (x : ℝ → E) (ρ t : ℝ) (y : E) :
    tubeCutField F x ρ t y = F t (TauCeti.centeredRadialRetraction (x t) ρ y) := rfl

/-- Pointwise evaluation of `ODE.tubeCutField`. -/
@[simp, grind =]
theorem tubeCutField_apply (F : ℝ → E → E) (x : ℝ → E) (ρ t : ℝ) (y : E) :
    tubeCutField F x ρ t y = F t (TauCeti.centeredRadialRetraction (x t) ρ y) := rfl

/-- Inside `closedBall (x t) ρ`, `ODE.tubeCutField F x ρ t` coincides with `F t`. -/
theorem tubeCutField_eq_of_mem_closedBall {F : ℝ → E → E} {x : ℝ → E} {ρ t : ℝ} {y : E}
    (hy : y ∈ closedBall (x t) ρ) : tubeCutField F x ρ t y = F t y := by
  rw [tubeCutField_apply, TauCeti.centeredRadialRetraction_of_mem_closedBall hy]

/-- Joint continuity of `Function.uncurry (tubeCutField F x ρ)` on `Icc a b ×ˢ univ`. -/
theorem continuousOn_tubeCutField {F : ℝ → E → E} {x : ℝ → E} {a b ρ : ℝ}
    (hx : ContinuousOn x (Icc a b)) (hρ : 0 ≤ ρ)
    (hF : ContinuousOn (Function.uncurry F) (tubeSet x a b ρ)) :
    ContinuousOn (Function.uncurry (tubeCutField F x ρ)) (Icc a b ×ˢ univ) := by
  have hx_fst : ContinuousOn (fun p : ℝ × E ↦ x p.1) (Icc a b ×ˢ univ) :=
    hx.comp continuousOn_fst fun _ hp ↦ hp.1
  have hret := (TauCeti.lipschitzWith_radialRetraction hρ).continuous.comp_continuousOn
    (continuousOn_snd.sub hx_fst)
  have hmap_cont : ContinuousOn
      (fun p : ℝ × E ↦ (p.1, TauCeti.centeredRadialRetraction (x p.1) ρ p.2))
      (Icc a b ×ˢ univ) :=
    continuousOn_fst.prodMk
      ((hx_fst.add hret).congr fun p _ ↦ by
        rw [Pi.add_apply, TauCeti.centeredRadialRetraction_def]; rfl)
  exact (hF.comp hmap_cont fun p hp ↦
    ⟨hp.1, TauCeti.centeredRadialRetraction_mem_closedBall hρ p.2⟩).congr fun _ _ ↦ rfl

/-- Global spatial `(2 * β)`-Lipschitz estimate on `Icc a b` for `tubeCutField F x ρ'` when
`IsTubeSmooth F x a b ρ L`, `0 < ρ' < ρ`, and `‖fderiv ℝ (F t) y‖ ≤ β` on `tubeSet x a b ρ'`. -/
theorem lipschitzOn_tubeCutField {F : ℝ → E → E} {x : ℝ → E} {a b ρ ρ' β : ℝ} {L : ℝ≥0}
    (h : IsTubeSmooth F x a b ρ L) (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ)
    (hβ : ∀ p ∈ tubeSet x a b ρ', ‖fderiv ℝ (F p.1) p.2‖ ≤ β) :
    ∀ t ∈ Icc a b, ∀ y z : E,
      ‖tubeCutField F x ρ' t y - tubeCutField F x ρ' t z‖ ≤ (2 * β) * ‖y - z‖ := by
  have hreg := (h.continuousOn_tubeSpatialDeriv_of_lt hρ').2
  intro t ht y z
  have hβ_nn : 0 ≤ β := (norm_nonneg _).trans (hβ (t, x t) ⟨ht, mem_closedBall_self hρ'₀.le⟩)
  have hlip_ball : LipschitzOnWith β.toNNReal (F t) (closedBall (x t) ρ') := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hβ_nn]
    exact (convex_closedBall (x t) ρ').norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w hw ↦ (hreg (t, w) ⟨ht, hw⟩).hasFDerivWithinAt)
      (fun w hw ↦ hβ (t, w) ⟨ht, hw⟩) hz hy
  have hdist := (hlip_ball.comp_centeredRadialRetraction hρ'₀.le).dist_le_mul y z
  rw [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ hβ_nn, dist_eq_norm, dist_eq_norm]
    at hdist
  exact hdist.trans_eq (by ring)

/-- Canonical nonautonomous flow on `[a, b]` of `ODE.tubeCutField F x ρ`. -/
noncomputable def tubeFlow (F : ℝ → E → E) (x : ℝ → E) (a b ρ t₀ : ℝ) (ξ : E) : ℝ → E :=
  nonautFlow (tubeCutField F x ρ) a b t₀ ξ

/-- Defining formula for `ODE.tubeFlow`. -/
theorem tubeFlow_def (F : ℝ → E → E) (x : ℝ → E) (a b ρ t₀ : ℝ) (ξ : E) :
    tubeFlow F x a b ρ t₀ ξ = nonautFlow (tubeCutField F x ρ) a b t₀ ξ := rfl

/-- Initial value property for `ODE.tubeFlow` at `t₀ ∈ [a, b]`. -/
@[simp, grind =]
theorem tubeFlow_init (F : ℝ → E → E) (x : ℝ → E) {a b ρ t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (ξ : E) :
    tubeFlow F x a b ρ t₀ ξ t₀ = ξ :=
  nonautFlow_init (tubeCutField F x ρ) ht₀ ξ

private lemma continuousOn_tubeCutField_of_lt {F : ℝ → E → E} {x : ℝ → E} {a b ρ ρ' : ℝ}
    {L : ℝ≥0} (h : IsTubeSmooth F x a b ρ L) (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ) :
    ContinuousOn (Function.uncurry (tubeCutField F x ρ')) (Icc a b ×ˢ univ) :=
  continuousOn_tubeCutField h.continuousOn_center hρ'₀.le
    (h.continuousOn_uncurry.mono (tubeSet_mono_radius hρ'.le))

section CompleteTubeFlow

variable [CompleteSpace E]

/-- Continuity of `ODE.tubeFlow` on `[a, b]`. -/
theorem continuousOn_tubeFlow {F : ℝ → E → E} {x : ℝ → E} {a b ρ ρ' β t₀ : ℝ} {L : ℝ≥0}
    (h : IsTubeSmooth F x a b ρ L) (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ)
    (hβ : ∀ p ∈ tubeSet x a b ρ', ‖fderiv ℝ (F p.1) p.2‖ ≤ β)
    (ht₀ : t₀ ∈ Icc a b) (ξ : E) :
    ContinuousOn (tubeFlow F x a b ρ' t₀ ξ) (Icc a b) :=
  continuousOn_nonautFlow ht₀ (continuousOn_tubeCutField_of_lt h hρ'₀ hρ')
    (lipschitzOn_tubeCutField h hρ'₀ hρ' hβ) ξ

/-- Picard integral representation of `ODE.tubeFlow` on `[a, b]`. -/
theorem tubeFlow_eq_integral {F : ℝ → E → E} {x : ℝ → E} {a b ρ ρ' β t₀ : ℝ} {L : ℝ≥0}
    (h : IsTubeSmooth F x a b ρ L) (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ)
    (hβ : ∀ p ∈ tubeSet x a b ρ', ‖fderiv ℝ (F p.1) p.2‖ ≤ β)
    (ht₀ : t₀ ∈ Icc a b) (ξ : E) {t : ℝ} (ht : t ∈ Icc a b) :
    tubeFlow F x a b ρ' t₀ ξ t =
      ξ + ∫ s in t₀..t, tubeCutField F x ρ' s (tubeFlow F x a b ρ' t₀ ξ s) :=
  nonautFlow_eq_integral ht₀ (continuousOn_tubeCutField_of_lt h hρ'₀ hρ')
    (lipschitzOn_tubeCutField h hρ'₀ hρ' hβ) ξ ht

/-- Within-interval derivative of `ODE.tubeFlow` on `[a, b]`. -/
theorem hasDerivWithinAt_tubeFlow {F : ℝ → E → E} {x : ℝ → E} {a b ρ ρ' β t₀ : ℝ} {L : ℝ≥0}
    (h : IsTubeSmooth F x a b ρ L) (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ)
    (hβ : ∀ p ∈ tubeSet x a b ρ', ‖fderiv ℝ (F p.1) p.2‖ ≤ β)
    (ht₀ : t₀ ∈ Icc a b) (ξ : E) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (tubeFlow F x a b ρ' t₀ ξ)
      (tubeCutField F x ρ' t (tubeFlow F x a b ρ' t₀ ξ t)) (Icc a b) t :=
  hasDerivWithinAt_nonautFlow ht₀ (continuousOn_tubeCutField_of_lt h hρ'₀ hρ')
    (lipschitzOn_tubeCutField h hρ'₀ hρ' hβ) ξ ht

/-- Interior derivative of `ODE.tubeFlow` on `(a, b)`. -/
theorem hasDerivAt_tubeFlow {F : ℝ → E → E} {x : ℝ → E} {a b ρ ρ' β t₀ : ℝ} {L : ℝ≥0}
    (h : IsTubeSmooth F x a b ρ L) (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ)
    (hβ : ∀ p ∈ tubeSet x a b ρ', ‖fderiv ℝ (F p.1) p.2‖ ≤ β)
    (ht₀ : t₀ ∈ Icc a b) (ξ : E) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (tubeFlow F x a b ρ' t₀ ξ)
      (tubeCutField F x ρ' t (tubeFlow F x a b ρ' t₀ ξ t)) t :=
  hasDerivAt_nonautFlow ht₀ (continuousOn_tubeCutField_of_lt h hρ'₀ hρ')
    (lipschitzOn_tubeCutField h hρ'₀ hρ' hβ) ξ ht

private lemma hasDerivAt_tubeFlow_of_mem_closedBall {F : ℝ → E → E} {x : ℝ → E}
    {a b ρ ρ' β t₀ : ℝ} {L : ℝ≥0} (h : IsTubeSmooth F x a b ρ L) (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ)
    (hβ : ∀ p ∈ tubeSet x a b ρ', ‖fderiv ℝ (F p.1) p.2‖ ≤ β) (ht₀ : t₀ ∈ Icc a b) {ξ : E}
    (hmem : ∀ t ∈ Icc a b, tubeFlow F x a b ρ' t₀ ξ t ∈ closedBall (x t) ρ') :
    ∀ t ∈ Ioo a b, HasDerivAt (tubeFlow F x a b ρ' t₀ ξ)
      (F t (tubeFlow F x a b ρ' t₀ ξ t)) t := fun t ht ↦ by
  have hd := hasDerivAt_tubeFlow h hρ'₀ hρ' hβ ht₀ ξ ht
  rwa [tubeCutField_eq_of_mem_closedBall (hmem t (Ioo_subset_Icc_self ht))] at hd

/-- Whenever `x` solves `x'(t) = F t (x t)` on `(a, b)` and `‖ξ - x t₀‖ * exp (2 * β * (b - a)) <
ρ'`, the cut-off tube flow `ODE.tubeFlow F x a b ρ' t₀ ξ` stays strictly inside `ball (x t) ρ'` on
`[a, b]` and solves the uncut ODE `γ'(t) = F t (γ t)` on `(a, b)`. -/
theorem tubeFlow_mem_ball_of_isTubeSmooth {F : ℝ → E → E} {x : ℝ → E} {a b ρ ρ' β t₀ : ℝ}
    {L : ℝ≥0} (h : IsTubeSmooth F x a b ρ L) (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ)
    (hβ : ∀ p ∈ tubeSet x a b ρ', ‖fderiv ℝ (F p.1) p.2‖ ≤ β)
    (hx_sol : ∀ t ∈ Ioo a b, HasDerivAt x (F t (x t)) t)
    (ht₀ : t₀ ∈ Icc a b) {ξ : E} (hξ : ‖ξ - x t₀‖ * Real.exp (2 * β * (b - a)) < ρ') :
    (∀ t ∈ Icc a b, tubeFlow F x a b ρ' t₀ ξ t ∈ ball (x t) ρ') ∧
      ∀ t ∈ Ioo a b, HasDerivAt (tubeFlow F x a b ρ' t₀ ξ)
        (F t (tubeFlow F x a b ρ' t₀ ξ t)) t := by
  have hF_cont := continuousOn_tubeCutField_of_lt h hρ'₀ hρ'
  have hF_lip := lipschitzOn_tubeCutField h hρ'₀ hρ' hβ
  have hx_eq : EqOn x (tubeFlow F x a b ρ' t₀ (x t₀)) (Icc a b) :=
    eq_nonautFlow_of_hasDerivAt ht₀ hF_cont hF_lip h.continuousOn_center rfl fun t ht ↦ by
      rw [tubeCutField_eq_of_mem_closedBall (mem_closedBall_self hρ'₀.le)]; exact hx_sol t ht
  have hβ_nn : 0 ≤ β := (norm_nonneg _).trans (hβ (a, x a)
    ⟨left_mem_Icc.mpr h.lt.le, mem_closedBall_self hρ'₀.le⟩)
  have hball : ∀ t ∈ Icc a b, tubeFlow F x a b ρ' t₀ ξ t ∈ ball (x t) ρ' := by
    intro t ht
    have hdist := dist_nonautFlow_self_le ht₀ ht hF_cont hF_lip ξ (x t₀)
    have htabs : |t - t₀| ≤ b - a := abs_le.mpr
      ⟨by linarith [ht.1, ht₀.2], by linarith [ht.2, ht₀.1]⟩
    rw [← tubeFlow_def, ← tubeFlow_def, ← hx_eq ht, dist_eq_norm, dist_eq_norm] at hdist
    have hexp : Real.exp (2 * β * |t - t₀|) ≤ Real.exp (2 * β * (b - a)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htabs (by positivity))
    rw [mem_ball, dist_eq_norm]
    exact hdist.trans_lt ((mul_le_mul_of_nonneg_left hexp (norm_nonneg _)).trans_lt hξ)
  exact ⟨hball, hasDerivAt_tubeFlow_of_mem_closedBall h hρ'₀ hρ' hβ ht₀
    fun t ht ↦ ball_subset_closedBall (hball t ht)⟩

/-- **Connectedness uniqueness for `ODE.tubeFlow`**: if `γ` is continuous on `[a, b]` with
`γ t₀ = ξ`, solves `γ'(t) = F t (γ t)` on `(a, b)`, and `tubeFlow F x a b ρ' t₀ ξ` stays in
`ball (x t) ρ'` on `[a, b]`, then `γ` coincides with `tubeFlow F x a b ρ' t₀ ξ` on `[a, b]`. -/
theorem eqOn_tubeFlow_of_hasDerivAt {F : ℝ → E → E} {x γ : ℝ → E} {a b ρ ρ' t₀ : ℝ} {L : ℝ≥0}
    (h : IsTubeSmooth F x a b ρ L) (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ)
    (ht₀ : t₀ ∈ Icc a b) (hγ_cont : ContinuousOn γ (Icc a b)) {ξ : E} (hγ_init : γ t₀ = ξ)
    (hγ_deriv : ∀ t ∈ Ioo a b, HasDerivAt γ (F t (γ t)) t)
    (hflow_ball : ∀ t ∈ Icc a b, tubeFlow F x a b ρ' t₀ ξ t ∈ ball (x t) ρ') :
    EqOn γ (tubeFlow F x a b ρ' t₀ ξ) (Icc a b) := by
  obtain ⟨β, _, hβ⟩ := h.exists_norm_fderiv_le_of_lt hρ'₀ hρ'
  have hF_lip := lipschitzOn_tubeCutField h hρ'₀ hρ' hβ
  have hφ_cont := continuousOn_tubeFlow h hρ'₀ hρ' hβ ht₀ ξ
  let φ := tubeFlow F x a b ρ' t₀ ξ
  let S : Set (Icc a b) := {t | γ t.val = φ t.val}
  have hS_closed : IsClosed S := isClosed_eq
    (hγ_cont.comp_continuous continuous_subtypeVal Subtype.prop)
    (hφ_cont.comp_continuous continuous_subtypeVal Subtype.prop)
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨s, hs⟩ hs_eq
    have hγ_lt : dist (γ s) (x s) < ρ' := by
      rw [show γ s = φ s from hs_eq]; exact mem_ball.mp (hflow_ball s hs)
    have hγ_ev : ∀ᶠ t in 𝓝[Icc a b] s, dist (γ t) (x t) < ρ' :=
      ((hγ_cont s hs).dist (h.continuousOn_center s hs)).eventually (Iio_mem_nhds hγ_lt)
    have hφ_ev : ∀ᶠ t in 𝓝[Icc a b] s, dist (φ t) (x t) < ρ' :=
      ((hφ_cont s hs).dist (h.continuousOn_center s hs)).eventually
        (Iio_mem_nhds (mem_ball.mp (hflow_ball s hs)))
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhdsWithin_iff.mp (hγ_ev.and hφ_ev)
    refine Metric.mem_nhds_iff.mpr ⟨δ, hδ, ?_⟩
    rintro ⟨t, ht⟩ ht_ball
    have hsub_Icc : Icc (min s t) (max s t) ⊆ Icc a b := fun _ hτ ↦
      ⟨(le_min hs.1 ht.1).trans hτ.1, hτ.2.trans (max_le hs.2 ht.2)⟩
    have hsub_ball : Icc (min s t) (max s t) ⊆ ball s δ := fun τ hτ ↦ by
      have hts : |t - s| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using ht_ball
      rw [abs_lt] at hts; rw [mem_ball, Real.dist_eq, abs_lt]
      rcases le_total s t with hst | hts'
      · rw [min_eq_left hst, max_eq_right hst] at hτ
        exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      · rw [min_eq_right hts', max_eq_left hts'] at hτ
        exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := fun τ ↦ γ τ - φ τ)
      (f' := fun τ ↦ tubeCutField F x ρ' τ (γ τ) - tubeCutField F x ρ' τ (φ τ))
      (a := min s t) (b := max s t) (t₀ := s) (δ := 0) (K := 2 * β) (ε := 0)
      ⟨min_le_left _ _, le_max_left _ _⟩ ((hγ_cont.sub hφ_cont).mono hsub_Icc)
      (fun τ hτ ↦ by
        have hτ_Ioo : τ ∈ Ioo a b :=
          ⟨lt_of_le_of_lt (le_min hs.1 ht.1) hτ.1, lt_of_lt_of_le hτ.2 (max_le hs.2 ht.2)⟩
        have hmem := hδ_ball ⟨hsub_ball (Ioo_subset_Icc_self hτ),
          hsub_Icc (Ioo_subset_Icc_self hτ)⟩
        rw [tubeCutField_eq_of_mem_closedBall (ball_subset_closedBall hmem.1),
          tubeCutField_eq_of_mem_closedBall (ball_subset_closedBall hmem.2)]
        exact (hγ_deriv τ hτ_Ioo).sub ((hasDerivAt_tubeFlow h hρ'₀ hρ' hβ ht₀ ξ hτ_Ioo).congr_deriv
          (tubeCutField_eq_of_mem_closedBall (ball_subset_closedBall hmem.2))))
      (by simp [show γ s = φ s from hs_eq])
      (fun τ hτ ↦ by rw [add_zero]; exact hF_lip τ (hsub_Icc (Ioo_subset_Icc_self hτ)) _ _)
      t ⟨min_le_right _ _, le_max_right _ _⟩
    rw [gronwallBound_ε0_δ0] at hgr
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)
  have hS_univ : S = univ := @IsClopen.eq_univ (Icc a b) _
    (isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc) S ⟨hS_closed, hS_open⟩
    ⟨⟨t₀, ht₀⟩, by simp [S, φ, hγ_init, tubeFlow_init F x ht₀]⟩
  intro t ht
  exact (hS_univ ▸ mem_univ (⟨t, ht⟩ : Icc a b) : (⟨t, ht⟩ : Icc a b) ∈ S)

end CompleteTubeFlow

/-- Sharp `β`-Lipschitz distance bound for any two trajectories solving `γ' = F t (γ t)` on
`(a, b)` that remain in `closedBall (x t) ρ'` on `[a, b]` (with `ρ' < ρ`). -/
theorem norm_sub_le_exp_of_mem_closedBall {F : ℝ → E → E} {x γ₀ γ₁ : ℝ → E}
    {a b ρ ρ' β t₀ : ℝ} {L : ℝ≥0} (h : IsTubeSmooth F x a b ρ L)
    (hρ' : ρ' < ρ) (hβ : ∀ p ∈ tubeSet x a b ρ', ‖fderiv ℝ (F p.1) p.2‖ ≤ β)
    (ht₀ : t₀ ∈ Icc a b) (hγ₀_cont : ContinuousOn γ₀ (Icc a b))
    (hγ₁_cont : ContinuousOn γ₁ (Icc a b))
    (hγ₀_mem : ∀ t ∈ Icc a b, γ₀ t ∈ closedBall (x t) ρ')
    (hγ₁_mem : ∀ t ∈ Icc a b, γ₁ t ∈ closedBall (x t) ρ')
    (hγ₀_deriv : ∀ t ∈ Ioo a b, HasDerivAt γ₀ (F t (γ₀ t)) t)
    (hγ₁_deriv : ∀ t ∈ Ioo a b, HasDerivAt γ₁ (F t (γ₁ t)) t) :
    ∀ t ∈ Icc a b, ‖γ₁ t - γ₀ t‖ ≤ ‖γ₁ t₀ - γ₀ t₀‖ * Real.exp (β * |t - t₀|) := by
  have hreg := (h.continuousOn_tubeSpatialDeriv_of_lt hρ').2
  intro t ht
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := fun s ↦ γ₁ s - γ₀ s) (f' := fun s ↦ F s (γ₁ s) - F s (γ₀ s))
    ht₀ (hγ₁_cont.sub hγ₀_cont) (fun s hs ↦ (hγ₁_deriv s hs).sub (hγ₀_deriv s hs)) le_rfl
    (fun s hs ↦ by
      have hsIcc := Ioo_subset_Icc_self hs
      rw [add_zero]
      exact (convex_closedBall (x s) ρ').norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun w hw ↦ (hreg (s, w) ⟨hsIcc, hw⟩).hasFDerivWithinAt)
        (fun w hw ↦ hβ (s, w) ⟨hsIcc, hw⟩) (hγ₀_mem s hsIcc) (hγ₁_mem s hsIcc)) t ht
  simpa only [gronwallBound_ε0] using hgr

/-- Sharp `β`-Lipschitz sensitivity bound for two tube flows `ODE.tubeFlow F x a b ρ' t₀ ξ₀`
and `ODE.tubeFlow F x a b ρ' t₀ ξ₁` remaining inside `closedBall (x t) ρ'` on `[a, b]`. -/
theorem norm_tubeFlow_sub_le_exp [CompleteSpace E] {F : ℝ → E → E} {x : ℝ → E}
    {a b ρ ρ' β t₀ : ℝ} {L : ℝ≥0} (h : IsTubeSmooth F x a b ρ L) (hρ'₀ : 0 < ρ')
    (hρ' : ρ' < ρ) (hβ : ∀ p ∈ tubeSet x a b ρ', ‖fderiv ℝ (F p.1) p.2‖ ≤ β)
    (ht₀ : t₀ ∈ Icc a b) {ξ₀ ξ₁ : E}
    (hγ₀_mem : ∀ t ∈ Icc a b, tubeFlow F x a b ρ' t₀ ξ₀ t ∈ closedBall (x t) ρ')
    (hγ₁_mem : ∀ t ∈ Icc a b, tubeFlow F x a b ρ' t₀ ξ₁ t ∈ closedBall (x t) ρ') :
    ∀ t ∈ Icc a b,
      ‖tubeFlow F x a b ρ' t₀ ξ₁ t - tubeFlow F x a b ρ' t₀ ξ₀ t‖ ≤
        ‖ξ₁ - ξ₀‖ * Real.exp (β * |t - t₀|) := fun t ht ↦ by
  have hbound := norm_sub_le_exp_of_mem_closedBall h hρ' hβ ht₀
    (continuousOn_tubeFlow h hρ'₀ hρ' hβ ht₀ ξ₀) (continuousOn_tubeFlow h hρ'₀ hρ' hβ ht₀ ξ₁)
    hγ₀_mem hγ₁_mem
    (hasDerivAt_tubeFlow_of_mem_closedBall h hρ'₀ hρ' hβ ht₀ hγ₀_mem)
    (hasDerivAt_tubeFlow_of_mem_closedBall h hρ'₀ hρ' hβ ht₀ hγ₁_mem) t ht
  simpa only [tubeFlow_init F x ht₀] using hbound

end TubeFlow

/-! ### 3. Variational Linear Propagators and Fréchet Differentiability -/

section VariationalPropagator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Clamped variational generator `t ↦ fderiv ℝ (F t) (γ t)` extended from `[a, b]` to `ℝ` via
`TauCeti.extendIcc`. -/
noncomputable def variationalGenerator (F : ℝ → E → E) (γ : ℝ → E) (a b : ℝ) (hab : a ≤ b) :
    ℝ → E →L[ℝ] E :=
  TauCeti.extendIcc a b hab (fun t ↦ fderiv ℝ (F t) (γ t))

/-- Defining formula for `ODE.variationalGenerator`. -/
theorem variationalGenerator_def (F : ℝ → E → E) (γ : ℝ → E) (a b : ℝ) (hab : a ≤ b) :
    variationalGenerator F γ a b hab =
      TauCeti.extendIcc a b hab (fun t ↦ fderiv ℝ (F t) (γ t)) := rfl

/-- Pointwise evaluation of `ODE.variationalGenerator`. -/
@[simp, grind =]
theorem variationalGenerator_apply (F : ℝ → E → E) (γ : ℝ → E) (a b : ℝ) (hab : a ≤ b) (t : ℝ) :
    variationalGenerator F γ a b hab t =
      fderiv ℝ (F (Set.projIcc a b hab t)) (γ (Set.projIcc a b hab t)) :=
  TauCeti.extendIcc_apply a b hab (fun s ↦ fderiv ℝ (F s) (γ s)) t

/-- On `[a, b]`, `ODE.variationalGenerator` equals `fderiv ℝ (F t) (γ t)`. -/
theorem variationalGenerator_of_mem (F : ℝ → E → E) (γ : ℝ → E) {a b : ℝ} (hab : a ≤ b)
    {t : ℝ} (ht : t ∈ Icc a b) :
    variationalGenerator F γ a b hab t = fderiv ℝ (F t) (γ t) :=
  TauCeti.extendIcc_of_mem hab (fun s ↦ fderiv ℝ (F s) (γ s)) ht

/-- Global continuity of `ODE.variationalGenerator` along any continuous curve `γ` staying inside
`closedBall (x t) ρ'` (`ρ' < ρ`). -/
theorem continuous_variationalGenerator {F : ℝ → E → E} {x γ : ℝ → E} {a b ρ ρ' : ℝ} {L : ℝ≥0}
    (h : IsTubeSmooth F x a b ρ L) (hρ' : ρ' < ρ)
    (hγ_cont : ContinuousOn γ (Icc a b))
    (hγ_mem : ∀ t ∈ Icc a b, γ t ∈ closedBall (x t) ρ') :
    Continuous (variationalGenerator F γ a b h.lt.le) :=
  TauCeti.continuous_extendIcc_of_continuousOn h.lt.le
    ((h.continuousOn_tubeSpatialDeriv_of_lt hρ').1.comp
      (continuousOn_id.prodMk hγ_cont) fun t ht ↦ ⟨ht, hγ_mem t ht⟩)

/-- Two-parameter variational linear propagator `TauCeti.linearPropagator` of the clamped
variational generator `ODE.variationalGenerator F γ a b hab`. -/
noncomputable def variationalPropagator (F : ℝ → E → E) (γ : ℝ → E) (a b : ℝ) (hab : a ≤ b)
    (t t₀ : ℝ) : E →L[ℝ] E :=
  TauCeti.linearPropagator (variationalGenerator F γ a b hab) t t₀

/-- Defining formula for `ODE.variationalPropagator`. -/
theorem variationalPropagator_def (F : ℝ → E → E) (γ : ℝ → E) (a b : ℝ) (hab : a ≤ b)
    (t t₀ : ℝ) :
    variationalPropagator F γ a b hab t t₀ =
      TauCeti.linearPropagator (variationalGenerator F γ a b hab) t t₀ := rfl

section VariationalPropagatorAPI

variable [CompleteSpace E]

/-- At coinciding times, `ODE.variationalPropagator` equals the identity operator `1`. -/
@[simp]
theorem variationalPropagator_self {F : ℝ → E → E} {γ : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn (fun t ↦ fderiv ℝ (F t) (γ t)) (Icc a b)) (t : ℝ) :
    variationalPropagator F γ a b hab t t = 1 :=
  TauCeti.linearPropagator_self (TauCeti.continuous_extendIcc_of_continuousOn hab hcont) t

/-- Evaluating `ODE.variationalPropagator` at coinciding times on `v : E` returns `v`. -/
theorem variationalPropagator_init {F : ℝ → E → E} {γ : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn (fun t ↦ fderiv ℝ (F t) (γ t)) (Icc a b)) (t : ℝ) (v : E) :
    variationalPropagator F γ a b hab t t v = v := by
  rw [variationalPropagator_self hab hcont t, one_apply_eq_self]

/-- Chapman–Kolmogorov cocycle composition law for `ODE.variationalPropagator`. -/
theorem variationalPropagator_comp {F : ℝ → E → E} {γ : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn (fun t ↦ fderiv ℝ (F t) (γ t)) (Icc a b)) (t u s : ℝ) :
    variationalPropagator F γ a b hab t u * variationalPropagator F γ a b hab u s =
      variationalPropagator F γ a b hab t s :=
  TauCeti.linearPropagator_mul_linearPropagator
    (TauCeti.continuous_extendIcc_of_continuousOn hab hcont) t u s

/-- Pointwise vector application form of `ODE.variationalPropagator_comp`. -/
theorem variationalPropagator_comp_apply {F : ℝ → E → E} {γ : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn (fun t ↦ fderiv ℝ (F t) (γ t)) (Icc a b)) (t u s : ℝ) (v : E) :
    variationalPropagator F γ a b hab t u (variationalPropagator F γ a b hab u s v) =
      variationalPropagator F γ a b hab t s v := by
  rw [← mul_apply_eq_comp, variationalPropagator_comp hab hcont t u s]

/-- **Quadratic variational Taylor bound**: if `γ₀, γ₁` remain in `closedBall (x t) ρ₁` (`ρ₁ < ρ`)
on `[a, b]` and solve `γ' = F t (γ t)` on `(a, b)`, then the linear variational approximation
error at any `t ∈ [a, b]` is bounded quadratically in `‖γ₁ t₀ - γ₀ t₀‖`:
`‖γ₁ t - γ₀ t - variationalPropagator F γ₀ a b h.lt.le t t₀ (γ₁ t₀ - γ₀ t₀)‖ ≤
  (L : ℝ) * (b - a) * Real.exp (3 * max β 0 * (b - a)) * ‖γ₁ t₀ - γ₀ t₀‖ ^ 2`. -/
theorem norm_tubeFlow_sub_sub_variationalPropagator_le {F : ℝ → E → E} {x γ₀ γ₁ : ℝ → E}
    {a b ρ ρ₁ β t₀ : ℝ} {L : ℝ≥0} (h : IsTubeSmooth F x a b ρ L)
    (hρ₁ : ρ₁ < ρ) (hβ : ∀ p ∈ tubeSet x a b ρ₁, ‖fderiv ℝ (F p.1) p.2‖ ≤ β)
    (ht₀ : t₀ ∈ Icc a b) (hγ₀_cont : ContinuousOn γ₀ (Icc a b))
    (hγ₁_cont : ContinuousOn γ₁ (Icc a b))
    (hγ₀_mem : ∀ t ∈ Icc a b, γ₀ t ∈ closedBall (x t) ρ₁)
    (hγ₁_mem : ∀ t ∈ Icc a b, γ₁ t ∈ closedBall (x t) ρ₁)
    (hγ₀_deriv : ∀ t ∈ Ioo a b, HasDerivAt γ₀ (F t (γ₀ t)) t)
    (hγ₁_deriv : ∀ t ∈ Ioo a b, HasDerivAt γ₁ (F t (γ₁ t)) t) :
    ∀ t ∈ Icc a b,
      ‖γ₁ t - γ₀ t - variationalPropagator F γ₀ a b h.lt.le t t₀ (γ₁ t₀ - γ₀ t₀)‖ ≤
        (L : ℝ) * (b - a) * Real.exp (3 * max β 0 * (b - a)) * ‖γ₁ t₀ - γ₀ t₀‖ ^ 2 := by
  have hgen_cont := continuous_variationalGenerator h hρ₁ hγ₀_cont hγ₀_mem
  have hcont_on : ContinuousOn (fun t ↦ fderiv ℝ (F t) (γ₀ t)) (Icc a b) :=
    (h.continuousOn_tubeSpatialDeriv_of_lt hρ₁).1.comp
      (continuousOn_id.prodMk hγ₀_cont) fun t ht ↦ ⟨ht, hγ₀_mem t ht⟩
  let v : ℝ → E := fun s ↦ variationalPropagator F γ₀ a b h.lt.le s t₀ (γ₁ t₀ - γ₀ t₀)
  let w : ℝ → E := fun s ↦ γ₁ s - γ₀ s - v s
  have hv_cont : Continuous v := ((TauCeti.continuous_linearPropagator hgen_cont).comp
    (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  set K : ℝ := max β 0
  have hK : 0 ≤ K := le_max_right β 0
  have hba : 0 ≤ b - a := sub_nonneg.mpr h.lt.le
  set ε : ℝ := (L : ℝ) * Real.exp (2 * K * (b - a)) * ‖γ₁ t₀ - γ₀ t₀‖ ^ 2
  have hε : 0 ≤ ε := by positivity
  have hdiff_exp := norm_sub_le_exp_of_mem_closedBall h hρ₁ hβ ht₀ hγ₀_cont hγ₁_cont
    hγ₀_mem hγ₁_mem hγ₀_deriv hγ₁_deriv
  have hw_deriv : ∀ s ∈ Ioo a b, HasDerivAt w
      (fderiv ℝ (F s) (γ₀ s) (w s) +
        (F s (γ₁ s) - F s (γ₀ s) - fderiv ℝ (F s) (γ₀ s) (γ₁ s - γ₀ s))) s := fun s hs ↦ by
    have hv_d := TauCeti.hasDerivAt_linearPropagator_apply hgen_cont t₀ (γ₁ t₀ - γ₀ t₀) s
    rw [variationalGenerator_of_mem F γ₀ h.lt.le (Ioo_subset_Icc_self hs)] at hv_d
    refine (((hγ₁_deriv s hs).sub (hγ₀_deriv s hs)).sub hv_d).congr_deriv ?_
    have hlin : fderiv ℝ (F s) (γ₀ s) (γ₁ s - γ₀ s - v s) =
        fderiv ℝ (F s) (γ₀ s) (γ₁ s - γ₀ s) - fderiv ℝ (F s) (γ₀ s) (v s) := map_sub _ _ _
    dsimp only [w]
    rw [hlin]
    abel
  have hw_bound : ∀ s ∈ Ioo a b,
      ‖fderiv ℝ (F s) (γ₀ s) (w s) +
        (F s (γ₁ s) - F s (γ₀ s) - fderiv ℝ (F s) (γ₀ s) (γ₁ s - γ₀ s))‖ ≤
      K * ‖w s‖ + ε := fun s hs ↦ by
    have hsIcc := Ioo_subset_Icc_self hs
    have hlin_le : ‖fderiv ℝ (F s) (γ₀ s) (w s)‖ ≤ K * ‖w s‖ :=
      ((fderiv ℝ (F s) (γ₀ s)).le_opNorm (w s)).trans (mul_le_mul_of_nonneg_right
        ((hβ (s, γ₀ s) ⟨hsIcc, hγ₀_mem s hsIcc⟩).trans (le_max_left β 0)) (norm_nonneg _))
    have hrem_le := h.norm_image_sub_sub_fderiv_le hsIcc
      (closedBall_subset_ball hρ₁ (hγ₀_mem s hsIcc))
      (closedBall_subset_ball hρ₁ (hγ₁_mem s hsIcc))
    have hs_diff : ‖γ₁ s - γ₀ s‖ ≤ ‖γ₁ t₀ - γ₀ t₀‖ * Real.exp (K * (b - a)) := by
      have hsabs : |s - t₀| ≤ b - a := abs_le.mpr
        ⟨by linarith [hsIcc.1, ht₀.2], by linarith [hsIcc.2, ht₀.1]⟩
      have hexp := Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left β 0)
        (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left hsabs hK))
      exact (hdiff_exp s hsIcc).trans (mul_le_mul_of_nonneg_left hexp (norm_nonneg _))
    have hsq_le : ‖γ₁ s - γ₀ s‖ ^ 2 ≤ Real.exp (2 * K * (b - a)) * ‖γ₁ t₀ - γ₀ t₀‖ ^ 2 := by
      have hpow := pow_le_pow_left₀ (norm_nonneg _) hs_diff 2
      rw [mul_pow, ← Real.exp_natCast_mul] at hpow
      refine hpow.trans_eq ?_; rw [Nat.cast_ofNat, mul_comm (‖γ₁ t₀ - γ₀ t₀‖ ^ 2)]; ring_nf
    exact (norm_add_le _ _).trans (add_le_add hlin_le (hrem_le.trans
      ((mul_le_mul_of_nonneg_left hsq_le L.coe_nonneg).trans_eq (by dsimp [ε]; ring))))
  intro t ht
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := w) (δ := 0) ht₀
    ((hγ₁_cont.sub hγ₀_cont).sub hv_cont.continuousOn) hw_deriv
    (by
      simp only [w, v, variationalPropagator_init h.lt.le hcont_on t₀, sub_self, norm_zero, le_rfl])
    hw_bound t ht
  have htabs : |t - t₀| ≤ b - a := abs_le.mpr
    ⟨by linarith [ht.1, ht₀.2], by linarith [ht.2, ht₀.1]⟩
  have hexp1 : Real.exp (K * |t - t₀|) ≤ Real.exp (K * (b - a)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htabs hK)
  have hexp_sum : Real.exp (2 * K * (b - a)) * Real.exp (K * (b - a)) =
      Real.exp (3 * K * (b - a)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖w t‖ ≤ gronwallBound 0 K ε |t - t₀| := hgr
    _ ≤ ε * |t - t₀| * Real.exp (K * |t - t₀|) :=
        TauCeti.gronwallBound_zero_le_mul_exp hK hε
    _ ≤ ε * (b - a) * Real.exp (K * (b - a)) := by gcongr
    _ = (L : ℝ) * (b - a) * (Real.exp (2 * K * (b - a)) * Real.exp (K * (b - a))) *
          ‖γ₁ t₀ - γ₀ t₀‖ ^ 2 := by dsimp [ε]; ring
    _ = (L : ℝ) * (b - a) * Real.exp (3 * K * (b - a)) * ‖γ₁ t₀ - γ₀ t₀‖ ^ 2 := by
        rw [hexp_sum]

/-- **Fréchet differentiability of `ODE.tubeFlow` with respect to initial state**: at any `ξ₀`
whose trajectory `γ₀ := tubeFlow F x a b ρ₁ t₀ ξ₀` stays inside `ball (x s) ρ₁` (`0 < ρ₁ < ρ`)
on `[a, b]`, the map `ξ ↦ tubeFlow F x a b ρ₁ t₀ ξ t` is Fréchet differentiable at `ξ₀` with
derivative `ODE.variationalPropagator F γ₀ a b h.lt.le t t₀`. -/
theorem hasFDerivAt_tubeFlow {F : ℝ → E → E} {x : ℝ → E} {a b ρ ρ₁ t₀ t : ℝ} {L : ℝ≥0}
    (h : IsTubeSmooth F x a b ρ L) (hρ₁₀ : 0 < ρ₁) (hρ₁ : ρ₁ < ρ)
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) {ξ₀ : E}
    (hball : ∀ s ∈ Icc a b, tubeFlow F x a b ρ₁ t₀ ξ₀ s ∈ ball (x s) ρ₁) :
    HasFDerivAt (fun ξ ↦ tubeFlow F x a b ρ₁ t₀ ξ t)
      (variationalPropagator F (tubeFlow F x a b ρ₁ t₀ ξ₀) a b h.lt.le t t₀) ξ₀ := by
  obtain ⟨β, hβ₀, hβ⟩ := h.exists_norm_fderiv_le_of_lt hρ₁₀ hρ₁
  have hF_cont := continuousOn_tubeCutField_of_lt h hρ₁₀ hρ₁
  have hF_lip := lipschitzOn_tubeCutField h hρ₁₀ hρ₁ hβ
  set γ₀ := tubeFlow F x a b ρ₁ t₀ ξ₀
  have hγ₀_cont := continuousOn_tubeFlow h hρ₁₀ hρ₁ hβ ht₀ ξ₀
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨t₀, ht₀⟩
    (continuousOn_const.sub
      (continuous_dist.comp_continuousOn (hγ₀_cont.prodMk h.continuousOn_center)))
  set η : ℝ := ρ₁ - dist (γ₀ s₀) (x s₀)
  have hη : 0 < η := sub_pos.mpr (mem_ball.mp (hball s₀ hs₀_mem))
  set r : ℝ := η / Real.exp (2 * β * (b - a))
  have hr : 0 < r := div_pos hη (Real.exp_pos _)
  set C : ℝ := (L : ℝ) * (b - a) * Real.exp (3 * max β 0 * (b - a))
  have hC : 0 ≤ C :=
    mul_nonneg (mul_nonneg L.coe_nonneg (sub_nonneg.mpr h.lt.le)) (Real.exp_pos _).le
  have hquad : ∀ ξ ∈ ball ξ₀ r,
      ‖tubeFlow F x a b ρ₁ t₀ ξ t - γ₀ t -
          variationalPropagator F γ₀ a b h.lt.le t t₀ (ξ - ξ₀)‖ ≤ C * ‖ξ - ξ₀‖ ^ 2 := by
    intro ξ hξ
    have hξ_mem : ∀ s ∈ Icc a b, tubeFlow F x a b ρ₁ t₀ ξ s ∈ closedBall (x s) ρ₁ := by
      intro s hs
      have hsabs : |s - t₀| ≤ b - a := abs_le.mpr
        ⟨by linarith [hs.1, ht₀.2], by linarith [hs.2, ht₀.1]⟩
      have h1 : dist (tubeFlow F x a b ρ₁ t₀ ξ s) (γ₀ s) < η := by
        calc dist (tubeFlow F x a b ρ₁ t₀ ξ s) (γ₀ s)
            ≤ dist ξ ξ₀ * Real.exp (2 * β * |s - t₀|) :=
              dist_nonautFlow_self_le ht₀ hs hF_cont hF_lip ξ ξ₀
          _ ≤ dist ξ ξ₀ * Real.exp (2 * β * (b - a)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left hsabs (by positivity))) dist_nonneg
          _ < r * Real.exp (2 * β * (b - a)) := by gcongr; exact mem_ball.mp hξ
          _ = η := div_mul_cancel₀ η (Real.exp_ne_zero _)
      have h2 : η ≤ ρ₁ - dist (γ₀ s) (x s) := hs₀_min hs
      exact mem_closedBall.mpr ((dist_triangle _ (γ₀ s) (x s)).trans (by linarith))
    have hγ₀_mem := fun s hs ↦ ball_subset_closedBall (hball s hs)
    have hbound := norm_tubeFlow_sub_sub_variationalPropagator_le h hρ₁ hβ ht₀
      hγ₀_cont (continuousOn_tubeFlow h hρ₁₀ hρ₁ hβ ht₀ ξ) hγ₀_mem hξ_mem
      (hasDerivAt_tubeFlow_of_mem_closedBall h hρ₁₀ hρ₁ hβ ht₀ hγ₀_mem)
      (hasDerivAt_tubeFlow_of_mem_closedBall h hρ₁₀ hρ₁ hβ ht₀ hξ_mem) t ht
    have hγ₀_init : γ₀ t₀ = ξ₀ := tubeFlow_init F x ht₀ ξ₀
    simpa only [tubeFlow_init F x ht₀, hγ₀_init] using hbound
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [ball_mem_nhds ξ₀ (lt_min hr (by positivity : 0 < c / (C + 1)))] with ξ hξ
  have hξ_norm : ‖ξ - ξ₀‖ ≤ c / (C + 1) := by
    simpa only [dist_eq_norm] using (mem_ball.mp (ball_subset_ball (min_le_right _ _) hξ)).le
  calc ‖tubeFlow F x a b ρ₁ t₀ ξ t - γ₀ t -
          variationalPropagator F γ₀ a b h.lt.le t t₀ (ξ - ξ₀)‖
      ≤ C * ‖ξ - ξ₀‖ ^ 2 := hquad ξ (ball_subset_ball (min_le_left _ _) hξ)
    _ = C * ‖ξ - ξ₀‖ * ‖ξ - ξ₀‖ := by ring
    _ ≤ (C + 1) * (c / (C + 1)) * ‖ξ - ξ₀‖ := by gcongr; linarith
    _ = c * ‖ξ - ξ₀‖ := by
        have hC1 : C + 1 ≠ 0 := by linarith
        field_simp [hC1]

private lemma norm_linearPropagator_extendIcc_le {M : ℝ → E →L[ℝ] E}
    {a b K : ℝ} (hab : a ≤ b) (hM : ContinuousOn M (Icc a b))
    (hK : ∀ τ ∈ Icc a b, ‖M τ‖ ≤ K) (t s : ℝ) :
    ‖TauCeti.linearPropagator (TauCeti.extendIcc a b hab M) t s‖ ≤ Real.exp (K * |t - s|) := by
  have hM_ext := TauCeti.continuous_extendIcc_of_continuousOn hab hM
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := fun τ ↦ TauCeti.linearPropagator (TauCeti.extendIcc a b hab M) τ s)
    (f' := fun τ ↦ TauCeti.extendIcc a b hab M τ *
      TauCeti.linearPropagator (TauCeti.extendIcc a b hab M) τ s)
    (a := min t s) (b := max t s) (t₀ := s) (δ := 1) (K := K) (ε := 0)
    ⟨min_le_right _ _, le_max_right _ _⟩
    ((TauCeti.continuous_linearPropagator hM_ext).comp
      (continuous_id.prodMk continuous_const)).continuousOn
    (fun τ _ ↦ TauCeti.hasDerivAt_linearPropagator_left hM_ext τ s)
    (by rw [TauCeti.linearPropagator_self hM_ext s]; exact ContinuousLinearMap.norm_id_le)
    (fun τ _ ↦ by
      rw [add_zero, TauCeti.extendIcc_apply]
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (hK _ (Set.projIcc a b hab τ).property) (norm_nonneg _)))
    t ⟨min_le_left _ _, le_max_left _ _⟩
  simpa only [gronwallBound_ε0, one_mul] using hgr

/-- **Generator comparison bound for clamped linear propagators**: if `M₁, M₂ : ℝ → E →L[ℝ] E`
are continuous on `[a, b]` with `‖M₁ τ‖ ≤ K`, `‖M₂ τ‖ ≤ K`, and `‖M₁ τ - M₂ τ‖ ≤ ε` on
`[a, b]`, then for all `t₀, t ∈ [a, b]`:
`‖TauCeti.linearPropagator (TauCeti.extendIcc a b hab M₁) t t₀ -
  TauCeti.linearPropagator (TauCeti.extendIcc a b hab M₂) t t₀‖ ≤
  ε * |t - t₀| * Real.exp (K * |t - t₀|)`. -/
theorem norm_linearPropagator_extendIcc_sub_le {M₁ M₂ : ℝ → E →L[ℝ] E}
    {a b K ε t₀ t : ℝ} (hab : a ≤ b) (hM₁ : ContinuousOn M₁ (Icc a b))
    (hM₂ : ContinuousOn M₂ (Icc a b)) (hK₁ : ∀ τ ∈ Icc a b, ‖M₁ τ‖ ≤ K)
    (hK₂ : ∀ τ ∈ Icc a b, ‖M₂ τ‖ ≤ K) (hdiff : ∀ τ ∈ Icc a b, ‖M₁ τ - M₂ τ‖ ≤ ε)
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖TauCeti.linearPropagator (TauCeti.extendIcc a b hab M₁) t t₀ -
      TauCeti.linearPropagator (TauCeti.extendIcc a b hab M₂) t t₀‖ ≤
      ε * |t - t₀| * Real.exp (K * |t - t₀|) := by
  rw [norm_sub_rev, TauCeti.linearPropagator_sub_linearPropagator
    (TauCeti.continuous_extendIcc_of_continuousOn hab hM₁)
    (TauCeti.continuous_extendIcc_of_continuousOn hab hM₂) t t₀]
  have hbound : ∀ s ∈ uIoc t₀ t,
      ‖TauCeti.linearPropagator (TauCeti.extendIcc a b hab M₁) t s *
        (TauCeti.extendIcc a b hab M₂ s - TauCeti.extendIcc a b hab M₁ s) *
        TauCeti.linearPropagator (TauCeti.extendIcc a b hab M₂) s t₀‖ ≤
      ε * Real.exp (K * |t - t₀|) := fun s hs ↦ by
    have hs_uIcc := uIoc_subset_uIcc hs
    have hs_Icc := uIcc_subset_Icc ht₀ ht hs_uIcc
    have hMdiff : ‖TauCeti.extendIcc a b hab M₂ s - TauCeti.extendIcc a b hab M₁ s‖ ≤ ε := by
      rw [TauCeti.extendIcc_of_mem hab M₁ hs_Icc, TauCeti.extendIcc_of_mem hab M₂ hs_Icc,
        norm_sub_rev]
      exact hdiff s hs_Icc
    have hsum_abs : |t - s| + |s - t₀| = |t - t₀| := by
      rcases mem_uIcc.mp hs_uIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonneg (sub_nonneg.mpr h1),
          abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]; ring
      · rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (sub_nonpos.mpr h2),
          abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]; ring
    have hε_nn : 0 ≤ ε := (norm_nonneg _).trans (hdiff a (left_mem_Icc.mpr hab))
    calc ‖TauCeti.linearPropagator (TauCeti.extendIcc a b hab M₁) t s *
            (TauCeti.extendIcc a b hab M₂ s - TauCeti.extendIcc a b hab M₁ s) *
            TauCeti.linearPropagator (TauCeti.extendIcc a b hab M₂) s t₀‖
        ≤ ‖TauCeti.linearPropagator (TauCeti.extendIcc a b hab M₁) t s‖ *
            ‖TauCeti.extendIcc a b hab M₂ s - TauCeti.extendIcc a b hab M₁ s‖ *
            ‖TauCeti.linearPropagator (TauCeti.extendIcc a b hab M₂) s t₀‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ Real.exp (K * |t - s|) * ε * Real.exp (K * |s - t₀|) :=
          mul_le_mul (mul_le_mul (norm_linearPropagator_extendIcc_le hab hM₁ hK₁ t s) hMdiff
            (norm_nonneg _) (Real.exp_pos _).le)
            (norm_linearPropagator_extendIcc_le hab hM₂ hK₂ s t₀)
            (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le hε_nn)
      _ = ε * Real.exp (K * |t - t₀|) := by
          rw [mul_comm (Real.exp (K * |t - s|)) ε, mul_assoc, ← Real.exp_add, ← mul_add, hsum_abs]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans_eq (by ring)

end VariationalPropagatorAPI

end VariationalPropagator

/-! ### 4. Dual Linear Operators, Adjoint Propagators, and Piecewise AC Gluing -/

section DualPropagator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bounded linear operator `(E →L[ℝ] E) →L[ℝ] (StrongDual ℝ E →L[ℝ] StrongDual ℝ E)` sending
`A` to right-composition `p ↦ p ∘L A` on the continuous dual `StrongDual ℝ E`. -/
noncomputable def dualCompCLM : (E →L[ℝ] E) →L[ℝ] (StrongDual ℝ E →L[ℝ] StrongDual ℝ E) :=
  (ContinuousLinearMap.compL ℝ E E ℝ).flip

/-- Defining composition formula for `ODE.dualCompCLM`. -/
theorem dualCompCLM_def (A : E →L[ℝ] E) (p : StrongDual ℝ E) :
    dualCompCLM A p = p.comp A := rfl

/-- Pointwise evaluation formula for `ODE.dualCompCLM`. -/
@[simp, grind =]
theorem dualCompCLM_apply (A : E →L[ℝ] E) (p : StrongDual ℝ E) (v : E) :
    dualCompCLM A p v = p (A v) := rfl

/-- Operator-norm bound `‖ODE.dualCompCLM A‖ ≤ ‖A‖`. -/
theorem norm_dualCompCLM_le (A : E →L[ℝ] E) : ‖dualCompCLM A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun p ↦ by
    rw [dualCompCLM_def]; exact (ContinuousLinearMap.opNorm_comp_le p A).trans_eq (mul_comm _ _)

/-- **Dual–primal pairing constancy derivative**: if `p'(t) = -ODE.dualCompCLM (A t) (p t)` and
`z'(t) = A t (z t)`, then `s ↦ p s (z s)` has zero derivative at `t`. -/
theorem hasDerivAt_dual_eval_zero {A : ℝ → E →L[ℝ] E} {p : ℝ → StrongDual ℝ E} {z : ℝ → E}
    {t : ℝ} (hp : HasDerivAt p (-dualCompCLM (A t) (p t)) t) (hz : HasDerivAt z (A t (z t)) t) :
    HasDerivAt (fun s ↦ p s (z s)) 0 t :=
  (hp.clm_apply hz).congr_deriv (by simp)

/-- **Adjoint propagator equation**: for continuous `M : ℝ → E →L[ℝ] E` on `[a, b]` and
`p₀ : StrongDual ℝ E`, the pulled-back dual trajectory
`τ ↦ p₀.comp (TauCeti.linearPropagator (TauCeti.extendIcc a b hab M) t₀ τ)` solves the backward
dual linear equation `p'(t) = -ODE.dualCompCLM (M t) (p t)` at every `t ∈ [a, b]`. -/
theorem hasDerivAt_comp_linearPropagator_right [CompleteSpace E] {M : ℝ → E →L[ℝ] E}
    {a b t₀ t : ℝ} (hab : a ≤ b) (hM : ContinuousOn M (Icc a b)) (p₀ : StrongDual ℝ E)
    (ht : t ∈ Icc a b) :
    HasDerivAt
      (fun τ ↦ p₀.comp (TauCeti.linearPropagator (TauCeti.extendIcc a b hab M) t₀ τ))
      (-dualCompCLM (M t)
        (p₀.comp (TauCeti.linearPropagator (TauCeti.extendIcc a b hab M) t₀ t))) t := by
  refine ((hasDerivAt_const t p₀).clm_comp
    (TauCeti.hasDerivAt_linearPropagator_extendIcc_right hab hM t₀ ht)).congr_deriv ?_
  ext v
  simp only [ContinuousLinearMap.zero_comp, zero_add, ContinuousLinearMap.comp_apply,
    neg_apply, map_neg, dualCompCLM_apply, mul_apply_eq_comp]

end DualPropagator

section PiecewiseAC

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Piecewise `C¹` absolute-continuity gluing**: if `γ` is continuous on `[a, b]`, `c ∈ [a, b]`,
`g₀` is continuous on `[a, c]`, `g₁` is continuous on `[c, b]`, `HasDerivAt γ (g₀ t) t` on
`(a, c)`, and `HasDerivAt γ (g₁ t) t` on `(c, b)`, then `γ` is absolutely continuous on `[a, b]`
with `HasDerivAt γ (if t < c then g₀ t else g₁ t) t` for almost every `t ∈ [a, b]`. -/
theorem absolutelyContinuousOnInterval_and_ae_hasDerivAt_of_piecewise {γ g₀ g₁ : ℝ → E}
    {a b c : ℝ} (hc : c ∈ Icc a b) (hγ : ContinuousOn γ (Icc a b))
    (hg₀ : ContinuousOn g₀ (Icc a c)) (hg₁ : ContinuousOn g₁ (Icc c b))
    (hd₀ : ∀ t ∈ Ioo a c, HasDerivAt γ (g₀ t) t)
    (hd₁ : ∀ t ∈ Ioo c b, HasDerivAt γ (g₁ t) t) :
    AbsolutelyContinuousOnInterval γ a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt γ (if t < c then g₀ t else g₁ t) t := by
  let g : ℝ → E := fun t ↦ if t < c then g₀ t else g₁ t
  have hg_int_ac : IntegrableOn g (Icc a c) :=
    ((hg₀.integrableOn_Icc.mono_set Ico_subset_Icc_self).congr_fun
      (fun t ht ↦ by simp [g, ht.2]) measurableSet_Ico).congr_set_ae Ico_ae_eq_Icc.symm
  have hg_int_cb : IntegrableOn g (Icc c b) :=
    hg₁.integrableOn_Icc.congr_fun (fun t ht ↦ by simp [g, not_lt.mpr ht.1]) measurableSet_Icc
  have hg_int : IntegrableOn g (Icc a b) :=
    (Icc_union_Icc_eq_Icc hc.1 hc.2) ▸ hg_int_ac.union hg_int_cb
  have hleft : ∀ t ∈ Icc a c, γ t = γ a + ∫ s in a..t, g s := fun t ht ↦ by
    have hsub : Icc a t ⊆ Icc a c := Icc_subset_Icc_right ht.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hγ.mono (hsub.trans (Icc_subset_Icc_right hc.2)))
      (fun s hs ↦ hd₀ s ⟨hs.1, hs.2.trans_le ht.2⟩)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hg₀.mono hsub).integrableOn_Icc)
    have hcongr : ∫ s in a..t, g s = ∫ s in a..t, g₀ s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [show ∀ᵐ s : ℝ, s ≠ c by simp [ae_iff, measure_singleton]] with s hsc hs
      rw [uIoc_of_le ht.1] at hs
      simp [g, lt_of_le_of_ne (hs.2.trans ht.2) hsc]
    rw [hcongr, hftc]; abel
  have hright : ∀ t ∈ Icc c b, γ t = γ c + ∫ s in c..t, g s := fun t ht ↦ by
    have hsub : Icc c t ⊆ Icc c b := Icc_subset_Icc_right ht.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hγ.mono (hsub.trans (Icc_subset_Icc_left hc.1)))
      (fun s hs ↦ hd₁ s ⟨hs.1, hs.2.trans_le ht.2⟩)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hg₁.mono hsub).integrableOn_Icc)
    have hcongr : ∫ s in c..t, g s = ∫ s in c..t, g₁ s := intervalIntegral.integral_congr
      fun s hs ↦ by rw [uIcc_of_le ht.1] at hs; simp [g, not_lt.mpr hs.1]
    rw [hcongr, hftc]; abel
  refine (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (hc.1.trans hc.2) hg_int).mpr fun t ht ↦ ?_
  rcases le_total t c with htc | hct
  · exact hleft t ⟨ht.1, htc⟩
  · rw [hright t ⟨hct, ht.2⟩, hleft c ⟨hc.1, le_rfl⟩, add_assoc,
      intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hc.1).mpr hg_int_ac)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hct).mpr
          (hg_int_cb.mono_set (Icc_subset_Icc_right ht.2)))]

end PiecewiseAC

/-! ### 5. Nontrivial Active and Sharpness Witnesses -/

section Witnesses

private lemma fderiv_sq_eq (w : ℝ) :
    fderiv ℝ (fun u : ℝ ↦ u ^ 2) w = ContinuousLinearMap.toSpanSingleton ℝ (2 * w) :=
  (by simpa using hasDerivAt_pow 2 w : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * w) w).hasFDerivAt.fderiv

/-- **Active tube-smoothness witness**: `F t y = y ^ 2` around `x ≡ 0` on `[0, 1]` satisfies
`ODE.IsTubeSmooth` with radius `ρ = 1 / 2` and spatial derivative Lipschitz constant `L = 2`. -/
theorem isTubeSmooth_sq_witness :
    IsTubeSmooth (fun _ (y : ℝ) ↦ y ^ 2) (fun _ ↦ (0 : ℝ)) 0 1 (1 / 2) 2 := by
  refine IsTubeSmooth.of_contDiff continuousOn_const zero_lt_one (by norm_num)
    (contDiff_snd.pow 2) fun t _ ↦ LipschitzOnWith.of_dist_le_mul fun y _ z _ ↦ ?_
  have hsub : ContinuousLinearMap.toSpanSingleton ℝ (2 * y) -
      ContinuousLinearMap.toSpanSingleton ℝ (2 * z) =
      ContinuousLinearMap.toSpanSingleton ℝ (2 * (y - z)) :=
    ContinuousLinearMap.ext fun v ↦ by simp [mul_sub]
  rw [fderiv_sq_eq y, fderiv_sq_eq z, dist_eq_norm, hsub,
    ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, Real.dist_eq, abs_mul,
    abs_of_pos two_pos, NNReal.coe_ofNat]

/-- **Local tube flow vs. finite-time blow-up witness**: for `y' = y ^ 2` on `[0, 1]` around `0`:
1. Every `ξ` with `‖ξ‖ * Real.exp 1 < 1 / 4` admits a trapped `ODE.tubeFlow` staying in
   `ball 0 (1 / 4)` and solving `γ'(t) = γ(t) ^ 2` on `(0, 1)`.
2. At `ξ₀ = 0`, `ξ ↦ ODE.tubeFlow ... 0 ξ t` has Fréchet derivative `1 : ℝ →L[ℝ] ℝ` for all
   `t ∈ [0, 1]`.
3. By contrast, no continuous curve on `[0, 1]` starting at `γ(0) = 2` solves `γ'(t) = γ(t) ^ 2`
   on `(0, 1)` (finite-time blow-up at `t = 1 / 2 < 1`). -/
theorem tubeFlow_sq_local_not_global_witness :
    (∀ ξ : ℝ, ‖ξ‖ * Real.exp 1 < 1 / 4 →
      (∀ t ∈ Icc (0 : ℝ) 1,
        tubeFlow (fun _ y ↦ y ^ 2) (fun _ ↦ 0) 0 1 (1 / 4) 0 ξ t ∈ ball 0 (1 / 4)) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (tubeFlow (fun _ y ↦ y ^ 2) (fun _ ↦ 0) 0 1 (1 / 4) 0 ξ)
          (tubeFlow (fun _ y ↦ y ^ 2) (fun _ ↦ 0) 0 1 (1 / 4) 0 ξ t ^ 2) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      HasFDerivAt (fun ξ : ℝ ↦ tubeFlow (fun _ y ↦ y ^ 2) (fun _ ↦ 0) 0 1 (1 / 4) 0 ξ t)
        (1 : ℝ →L[ℝ] ℝ) 0) ∧
    ¬ ∃ γ : ℝ → ℝ, ContinuousOn γ (Icc 0 1) ∧ γ 0 = 2 ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (γ t ^ 2) t := by
  have hs := isTubeSmooth_sq_witness
  have hβ : ∀ p ∈ tubeSet (fun _ : ℝ ↦ (0 : ℝ)) 0 1 (1 / 4),
      ‖fderiv ℝ (fun u : ℝ ↦ u ^ 2) p.2‖ ≤ (1 / 2 : ℝ) := by
    rintro ⟨_, y⟩ ⟨_, hy⟩
    rw [fderiv_sq_eq y, ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, abs_mul,
      abs_of_pos two_pos]
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hy; linarith
  have hzero_sol : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) ((0 : ℝ) ^ 2) t :=
    fun t _ ↦ by simpa using hasDerivAt_const t (0 : ℝ)
  have htrap : ∀ ξ : ℝ, ‖ξ‖ * Real.exp 1 < 1 / 4 →
      (∀ t ∈ Icc (0 : ℝ) 1,
        tubeFlow (fun _ y ↦ y ^ 2) (fun _ ↦ 0) 0 1 (1 / 4) 0 ξ t ∈ ball 0 (1 / 4)) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (tubeFlow (fun _ y ↦ y ^ 2) (fun _ ↦ 0) 0 1 (1 / 4) 0 ξ)
          (tubeFlow (fun _ y ↦ y ^ 2) (fun _ ↦ 0) 0 1 (1 / 4) 0 ξ t ^ 2) t :=
    fun ξ hξ ↦ tubeFlow_mem_ball_of_isTubeSmooth hs (by norm_num) (by norm_num) hβ hzero_sol
      ⟨le_rfl, zero_le_one⟩ (by
        simpa only [sub_zero, show (2 : ℝ) * (1 / 2 : ℝ) * 1 = 1 by norm_num] using hξ)
  refine ⟨htrap, fun t ht ↦ ?_, ?_⟩
  · have h0_mem : ∀ s ∈ Icc (0 : ℝ) 1,
        tubeFlow (fun _ y ↦ y ^ 2) (fun _ ↦ (0 : ℝ)) 0 1 (1 / 4) 0 (0 : ℝ) s ∈
          ball (0 : ℝ) (1 / 4) := (htrap (0 : ℝ) (by simp)).1
    have h0_eq := eqOn_tubeFlow_of_hasDerivAt hs (by norm_num) (by norm_num) ⟨le_rfl, zero_le_one⟩
      continuousOn_const rfl hzero_sol h0_mem
    have hgen_zero : variationalGenerator (fun _ y ↦ y ^ 2)
        (tubeFlow (fun _ y ↦ y ^ 2) (fun _ ↦ (0 : ℝ)) 0 1 (1 / 4) 0 (0 : ℝ))
        0 1 zero_le_one = 0 := by
      ext s
      rw [variationalGenerator_apply,
        (h0_eq (Set.projIcc (0 : ℝ) 1 zero_le_one s).property).symm, fderiv_sq_eq 0, mul_zero]; simp
    have hprop_one : variationalPropagator (fun _ y ↦ y ^ 2)
        (tubeFlow (fun _ y ↦ y ^ 2) (fun _ ↦ (0 : ℝ)) 0 1 (1 / 4) 0 (0 : ℝ))
        0 1 zero_le_one t 0 = 1 := by
      rw [variationalPropagator_def, hgen_zero]
      change TauCeti.linearPropagator (fun _ : ℝ ↦ (0 : ℝ →L[ℝ] ℝ)) t 0 = 1
      simpa only [sub_zero, smul_zero, NormedSpace.exp_zero] using
        TauCeti.linearPropagator_const (0 : ℝ →L[ℝ] ℝ) t 0
    have hfd := hasFDerivAt_tubeFlow hs (by norm_num) (by norm_num) ⟨le_rfl, zero_le_one⟩ ht h0_mem
    rwa [hprop_one] at hfd
  · rintro ⟨γ, hγ_cont, hγ0, hγ_deriv⟩
    have hmono : MonotoneOn γ (Icc (0 : ℝ) 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) hγ_cont
        (fun s hs ↦ by
          have hs' : s ∈ Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at hs
          exact (hγ_deriv s hs').differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          have hs' : s ∈ Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at hs
          rw [(hγ_deriv s hs').deriv]; exact sq_nonneg _)
    have hge2 : ∀ s ∈ Icc (0 : ℝ) 1, 2 ≤ γ s := fun s hs ↦
      hγ0 ▸ hmono ⟨le_rfl, zero_le_one⟩ hs hs.1
    let g : ℝ → ℝ := fun s ↦ (γ s)⁻¹ + s
    have hg_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt g 0 s := fun s hs ↦ by
      have hne : γ s ≠ 0 := by linarith [hge2 s (Ioo_subset_Icc_self hs)]
      refine ((hγ_deriv s hs).inv hne |>.add (hasDerivAt_id s)).congr_deriv ?_
      rw [neg_div, div_self (pow_ne_zero 2 hne), neg_add_cancel]
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
      (f := fun s ↦ g s - g 0) (f' := fun _ ↦ (0 : ℝ))
      (a := 0) (b := 1) (t₀ := 0) (δ := 0) (K := 0) (ε := 0) ⟨le_rfl, zero_le_one⟩
      (((hγ_cont.inv₀ fun s hs ↦ by linarith [hge2 s hs]).add continuousOn_id).sub
        continuousOn_const)
      (fun s hs ↦ (hg_deriv s hs).sub_const (g 0)) (by simp) (fun _ _ ↦ by simp)
      1 ⟨zero_le_one, le_rfl⟩
    rw [gronwallBound_ε0_δ0, norm_le_zero_iff, sub_eq_zero] at hgr
    have h1 : (γ 1)⁻¹ = -1 / 2 := by simp only [g, hγ0] at hgr; linarith
    have hpos : 0 < (γ 1)⁻¹ := inv_pos.mpr (by linarith [hge2 1 ⟨zero_le_one, le_rfl⟩])
    linarith

end Witnesses

end ODE
