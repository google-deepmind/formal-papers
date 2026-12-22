/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Parametric Inactive-Constraint Insensitivity and Local Sensitivity

Parametric convex inactive-constraint stability and Fréchet differential sensitivity for
inequality-constrained nonlinear programs:

1. **Parametric inequality-constrained feasible sets & strict slackness**:
   `Optimization.paramIneqFeasibleSet` and `Optimization.IsStrictlySlackAt`, together with
   convexity, closedness, and open-neighborhood persistence under finite index sets `[Finite κ]`
   along primal points, parameters, and continuous base solution curves.
2. **Convex local-to-global inactive-constraint stability & zero Fréchet sensitivity**:
   when `x₀` minimizes a convex objective `J` on `paramIneqFeasibleSet C g p₀` and is strictly
   slack at `p₀`, open-neighborhood containment upgrades local optimality to global optimality over
   all of `C`, so `x₀` remains feasible and globally optimal for all `p` near `p₀`. Under
   `StrictConvexOn ℝ C J`, any local optimal selection `xStar` is eventually constant, yielding
   zero total and partial Fréchet derivatives at `p₀`.
3. **Parameter-varying base constraints & objectives**:
   when both the base feasible set `C : P → Set E` and objective `J : E → P → ℝ` vary with the
   parameter `p` and a continuous base-problem minimizer `xBase : P → E` satisfies strict
   slackness at `(xBase p₀, p₀)`, `xBase p` remains feasible and optimal for
   `paramIneqFeasibleSet (C p) g p` near `p₀`. Under strict convexity of `J · p` on `C p`, any
   local optimal selection `xStar` satisfies `xStar =ᶠ[𝓝 p₀] xBase` and inherits the exact
   Fréchet derivative of `xBase` at `p₀`.
4. **Scalar clamp example**:
   minimizing `(x - q) ^ 2` subject to `x - p ≤ 0` (`x*(p) = min q p`) exhibits zero derivative in
   the strictly slack regime `q < p₀`, unit non-zero derivative in the active regime `p₀ < q`, and
   non-differentiability at the boundary kink `p₀ = q` (showing strict slackness `< 0` cannot be
   weakened to `≤ 0`).

## Main definitions

* `Optimization.paramIneqFeasibleSet`: parametric inequality-constrained feasible set
  `{x ∈ C | ∀ k, g k x p ≤ 0}`.
* `Optimization.IsStrictlySlackAt`: strict slackness predicate `∀ k, g k x p < 0`.

## Main results

* `Optimization.paramIneqFeasibleSet_def`, `Optimization.mem_paramIneqFeasibleSet_iff`,
  `Optimization.paramIneqFeasibleSet_subset`, `Optimization.convex_paramIneqFeasibleSet`,
  `Optimization.isClosed_paramIneqFeasibleSet`: structural characterization, convexity, and
  closedness of parametric inequality-constrained feasible sets.
* `Optimization.isStrictlySlackAt_def`, `Optimization.isStrictlySlackAt_iff`,
  `Optimization.IsStrictlySlackAt.mem_paramIneqFeasibleSet`,
  `Optimization.IsStrictlySlackAt.eventually_primal`,
  `Optimization.IsStrictlySlackAt.eventually_param`,
  `Optimization.IsStrictlySlackAt.eventually_comp`: neighborhood persistence of strict slackness.
* `Optimization.isMinOn_of_isStrictlySlackAt`,
  `Optimization.lt_of_strictConvexOn_of_isStrictlySlackAt`,
  `Optimization.eq_of_strictConvexOn_of_isStrictlySlackAt`,
  `Optimization.isMinOn_paramIneqFeasibleSet_eventually_of_isStrictlySlackAt`,
  `Optimization.eventuallyEq_of_strictConvexOn_isStrictlySlackAt`: convex local-to-global
  inactive-constraint stability and local constancy of strictly convex minimizers.
* `Optimization.hasFDerivAt_zero_of_strictConvexOn_isStrictlySlackAt`,
  `Optimization.fderiv_eq_zero_of_strictConvexOn_isStrictlySlackAt`,
  `Optimization.hasFDerivAt_partial_zero_of_strictConvexOn_isStrictlySlackAt`,
  `Optimization.fderiv_partial_eq_zero_of_strictConvexOn_isStrictlySlackAt`: vanishing total and
  partial Fréchet sensitivity under strict slackness.
* `Optimization.isMinOn_paramIneqFeasibleSet_of_continuous_sol`,
  `Optimization.eventuallyEq_of_continuous_strictConvexOn_isStrictlySlackAt`,
  `Optimization.hasFDerivAt_of_continuous_strictConvexOn_isStrictlySlackAt`,
  `Optimization.fderiv_eq_of_continuous_strictConvexOn_isStrictlySlackAt`: parameter-varying
  base-problem optimality, local coincidence, and Fréchet derivative inheritance.
* `Optimization.isMinOn_sq_sub_paramIneqFeasibleSet_min`,
  `Optimization.hasDerivAt_min_zero_of_lt`, `Optimization.hasFDerivAt_min_zero_of_lt`,
  `Optimization.fderiv_min_eq_zero_of_lt`, `Optimization.hasDerivAt_min_one_of_gt`,
  `Optimization.fderiv_min_ne_zero_of_gt`, `Optimization.not_differentiableAt_min_self`: scalar
  clamp example and boundary kink non-differentiability.

## References

* [S. P. Boyd and L. Vandenberghe, *Convex Optimization*][boydVandenberghe2004] (2004), Cambridge
  University Press, Ch. 4 and Ch. 5, ISBN 978-0-521-83378-3.
* R. T. Rockafellar, *Convex Analysis* (1970), Princeton Mathematical Series **28**, Princeton
  University Press, Sections 4, 27, and 28, ISBN 0-691-08069-0.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis* (1998), Grundlehren der
  mathematischen Wissenschaften **317**, Springer-Verlag, Berlin, Ch. 1 and Ch. 10,
  ISBN 3-540-62772-3.
* Egon Peršak, Miguel F. Anjos, *Decision-Focused Forecasting: A Differentiable Multistage
  Optimisation Architecture*, arXiv:2405.14719 (2024) (source licensed under CC BY 4.0).

## Tags

nonlinear programming, inactive constraint, strict slackness, parametric optimization,
Frechet sensitivity, convex optimization
-/

public section

open Filter Set
open scoped Topology

namespace Optimization

/-! ### 1. Parametric Inequality-Constrained Feasible Sets and Strict Slackness -/

section FeasibleAndSlack

variable {E P κ : Type*}

/-- Parametric inequality-constrained feasible set
$\mathcal{F}(p) = \{x \in C \mid \forall k,\, g_k(x, p) \le 0\}$ over a base domain `C : Set E`. -/
@[expose] def paramIneqFeasibleSet (C : Set E) (g : κ → E → P → ℝ) (p : P) : Set E :=
  {x ∈ C | ∀ k, g k x p ≤ 0}

/-- Definitional equation for `Optimization.paramIneqFeasibleSet`. -/
lemma paramIneqFeasibleSet_def (C : Set E) (g : κ → E → P → ℝ) (p : P) :
    paramIneqFeasibleSet C g p = {x ∈ C | ∀ k, g k x p ≤ 0} := rfl

/-- Membership characterization for `Optimization.paramIneqFeasibleSet`. -/
lemma mem_paramIneqFeasibleSet_iff {C : Set E} {g : κ → E → P → ℝ}
    {p : P} {x : E} :
    x ∈ paramIneqFeasibleSet C g p ↔ x ∈ C ∧ ∀ k, g k x p ≤ 0 := Iff.rfl

/-- Every point of `paramIneqFeasibleSet C g p` belongs to the base domain `C`. -/
theorem paramIneqFeasibleSet_subset (C : Set E) (g : κ → E → P → ℝ) (p : P) :
    paramIneqFeasibleSet C g p ⊆ C := fun _ hx ↦ hx.1

/-- Strict slackness of all parametric inequality constraints at `(x, p)`:
$\forall k,\, g_k(x, p) < 0$. -/
@[expose] def IsStrictlySlackAt (g : κ → E → P → ℝ) (x : E) (p : P) : Prop :=
  ∀ k, g k x p < 0

/-- Definitional equation for `Optimization.IsStrictlySlackAt`. -/
lemma isStrictlySlackAt_def (g : κ → E → P → ℝ) (x : E) (p : P) :
    IsStrictlySlackAt g x p = (∀ k, g k x p < 0) := rfl

/-- Characterization of `Optimization.IsStrictlySlackAt`. -/
lemma isStrictlySlackAt_iff {g : κ → E → P → ℝ} {x : E} {p : P} :
    IsStrictlySlackAt g x p ↔ ∀ k, g k x p < 0 := Iff.rfl

/-- A point `x ∈ C` that is strictly slack at `p` belongs to `paramIneqFeasibleSet C g p`. -/
theorem IsStrictlySlackAt.mem_paramIneqFeasibleSet {C : Set E} {g : κ → E → P → ℝ}
    {x : E} {p : P} (h : IsStrictlySlackAt g x p) (hx : x ∈ C) :
    x ∈ paramIneqFeasibleSet C g p :=
  ⟨hx, fun k ↦ (h k).le⟩

/-- If `C` is convex and each `x ↦ g k x p` is convex on `C`, then `paramIneqFeasibleSet C g p`
is convex. -/
theorem convex_paramIneqFeasibleSet [AddCommMonoid E] [Module ℝ E] {C : Set E}
    {g : κ → E → P → ℝ} {p : P} (hC : Convex ℝ C)
    (hg : ∀ k, ConvexOn ℝ C (fun x ↦ g k x p)) :
    Convex ℝ (paramIneqFeasibleSet C g p) := by
  have heq : paramIneqFeasibleSet C g p = C ∩ ⋂ k, {x ∈ C | g k x p ≤ 0} := by
    ext x
    simp only [mem_inter_iff, mem_iInter, mem_paramIneqFeasibleSet_iff, mem_ofPred_eq]
    exact ⟨fun ⟨hxC, hgx⟩ ↦ ⟨hxC, fun k ↦ ⟨hxC, hgx k⟩⟩,
      fun ⟨hxC, hgx⟩ ↦ ⟨hxC, fun k ↦ (hgx k).2⟩⟩
  rw [heq]
  exact hC.inter (convex_iInter fun k ↦ (hg k).convex_le 0)

/-- If `C` is closed and each `x ↦ g k x p` is continuous, then `paramIneqFeasibleSet C g p`
is closed. -/
theorem isClosed_paramIneqFeasibleSet [TopologicalSpace E] {C : Set E}
    {g : κ → E → P → ℝ} {p : P} (hC : IsClosed C)
    (hg : ∀ k, Continuous (fun x ↦ g k x p)) :
    IsClosed (paramIneqFeasibleSet C g p) := by
  have heq : paramIneqFeasibleSet C g p = C ∩ ⋂ k, {x | g k x p ≤ 0} := by
    ext x
    simp only [mem_inter_iff, mem_iInter, mem_paramIneqFeasibleSet_iff, mem_ofPred_eq]
  rw [heq]
  exact hC.inter (isClosed_iInter fun k ↦ isClosed_le (hg k) continuous_const)

/-- Under finite constraint indexing `[Finite κ]` and primal continuity at `x₀`, strict slackness
at `(x₀, p₀)` persists on a neighborhood of `x₀`. -/
theorem IsStrictlySlackAt.eventually_primal [TopologicalSpace E] [Finite κ]
    {g : κ → E → P → ℝ} {x₀ : E} {p₀ : P} (hslack : IsStrictlySlackAt g x₀ p₀)
    (hgx : ∀ k, ContinuousAt (fun x ↦ g k x p₀) x₀) :
    ∀ᶠ x in 𝓝 x₀, IsStrictlySlackAt g x p₀ :=
  eventually_all.mpr fun k ↦ (hgx k).eventually (Iio_mem_nhds (hslack k))

/-- Under finite constraint indexing `[Finite κ]` and parameter continuity at `p₀`, strict
slackness at `(x₀, p₀)` persists on a neighborhood of `p₀`. -/
theorem IsStrictlySlackAt.eventually_param [TopologicalSpace P] [Finite κ]
    {g : κ → E → P → ℝ} {x₀ : E} {p₀ : P} (hslack : IsStrictlySlackAt g x₀ p₀)
    (hgp : ∀ k, ContinuousAt (fun p ↦ g k x₀ p) p₀) :
    ∀ᶠ p in 𝓝 p₀, IsStrictlySlackAt g x₀ p :=
  eventually_all.mpr fun k ↦ (hgp k).eventually (Iio_mem_nhds (hslack k))

/-- Under finite constraint indexing `[Finite κ]` and joint continuity at `(xBase p₀, p₀)`, strict
slackness along a continuous curve `xBase : P → E` at `p₀` persists on a neighborhood of `p₀`. -/
theorem IsStrictlySlackAt.eventually_comp [TopologicalSpace E] [TopologicalSpace P] [Finite κ]
    {g : κ → E → P → ℝ} {xBase : P → E} {p₀ : P} (hslack : IsStrictlySlackAt g (xBase p₀) p₀)
    (hxBase : ContinuousAt xBase p₀)
    (hg : ∀ k, ContinuousAt (Function.uncurry (g k)) (xBase p₀, p₀)) :
    ∀ᶠ p in 𝓝 p₀, IsStrictlySlackAt g (xBase p) p :=
  eventually_all.mpr fun k ↦ by
    have hcomp : ContinuousAt (fun p ↦ g k (xBase p) p) p₀ :=
      ContinuousAt.comp (g := Function.uncurry (g k)) (f := fun p ↦ (xBase p, p))
        (hg k) (hxBase.prodMk continuousAt_id)
    exact hcomp.eventually (Iio_mem_nhds (hslack k))

end FeasibleAndSlack

/-! ### 2. Convex Local-to-Global Inactive-Constraint Stability and Fréchet Sensitivity -/

section InactiveStability

section SeminormedPrimal

variable {E P κ : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Finite κ]

/-- Given `r > 0`, constructs an interpolation weight `t ∈ (0, 1)` placing `(1 - t) • x₀ + t • y`
inside `Metric.ball x₀ r` for any `y : E` (including zero-seminorm displacements). -/
private lemma exists_segment_mem_ball {x₀ y : E} {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1 - t) • x₀ + t • y ∈ Metric.ball x₀ r := by
  let denom : ℝ := 2 * (‖y - x₀‖ + 1)
  have hdenom_pos : 0 < denom := by positivity
  let t : ℝ := min (1 / 2) (r / denom)
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hr hdenom_pos)
  have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨t, ht_pos, ht_lt_one, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hdiff : (1 - t) • x₀ + t • y - x₀ = t • (y - x₀) := by
    rw [sub_smul, one_smul, sub_add_eq_add_sub, smul_sub]; abel
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
  have htle : t * ‖y - x₀‖ ≤ (r / denom) * ‖y - x₀‖ :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
  have hstrict : (r / denom) * ‖y - x₀‖ < (r / denom) * denom := by
    refine mul_lt_mul_of_pos_left ?_ (div_pos hr hdenom_pos)
    dsimp [denom]; linarith [norm_nonneg (y - x₀)]
  exact htle.trans_lt (by rwa [div_mul_cancel₀ r hdenom_pos.ne'] at hstrict)

/-- If `x₀ ∈ paramIneqFeasibleSet C g p₀` minimizes a convex function `J` on
`paramIneqFeasibleSet C g p₀` and is strictly slack at `p₀` with primal continuity at `x₀`, then
`x₀` globally minimizes `J` over the entire convex base domain `C`. -/
theorem isMinOn_of_isStrictlySlackAt {C : Set E} {J : E → ℝ} {g : κ → E → P → ℝ}
    {x₀ : E} {p₀ : P} (hJ : ConvexOn ℝ C J) (hx₀ : x₀ ∈ paramIneqFeasibleSet C g p₀)
    (hmin : IsMinOn J (paramIneqFeasibleSet C g p₀) x₀) (hslack : IsStrictlySlackAt g x₀ p₀)
    (hgx : ∀ k, ContinuousAt (fun x ↦ g k x p₀) x₀) :
    IsMinOn J C x₀ := by
  have hlocal : IsLocalMinOn J C x₀ :=
    (eventually_nhdsWithin_iff.mpr ((hslack.eventually_primal hgx).mono
      fun _ hx hxC ↦ hx.mem_paramIneqFeasibleSet hxC)).mono fun _ hy ↦ hmin hy
  exact IsMinOn.of_isLocalMinOn_of_convexOn hx₀.1 hlocal hJ

/-- Under `StrictConvexOn ℝ C J`, a strictly slack minimizer `x₀` of `J` on
`paramIneqFeasibleSet C g p₀` has strictly smaller objective value than every `y ∈ C` with
`y ≠ x₀`. -/
theorem lt_of_strictConvexOn_of_isStrictlySlackAt {C : Set E} {J : E → ℝ}
    {g : κ → E → P → ℝ} {x₀ y : E} {p₀ : P} (hJ : StrictConvexOn ℝ C J)
    (hx₀ : x₀ ∈ paramIneqFeasibleSet C g p₀)
    (hmin : IsMinOn J (paramIneqFeasibleSet C g p₀) x₀) (hslack : IsStrictlySlackAt g x₀ p₀)
    (hgx : ∀ k, ContinuousAt (fun x ↦ g k x p₀) x₀) (hy : y ∈ C) (hne : y ≠ x₀) :
    J x₀ < J y := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hslack.eventually_primal hgx)
  obtain ⟨t, ht0, ht1, hmem_ball⟩ := exists_segment_mem_ball (x₀ := x₀) (y := y) hr
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hzC : (1 - t) • x₀ + t • y ∈ C := hJ.1 hx₀.1 hy h1t.le ht0.le (sub_add_cancel 1 t)
  have hzF : (1 - t) • x₀ + t • y ∈ paramIneqFeasibleSet C g p₀ :=
    (hball _ hmem_ball).mem_paramIneqFeasibleSet hzC
  have hle1 : J x₀ ≤ J ((1 - t) • x₀ + t • y) := hmin hzF
  have hlt2 : J ((1 - t) • x₀ + t • y) < (1 - t) * J x₀ + t * J y := by
    simpa only [smul_eq_mul] using hJ.2 hx₀.1 hy hne.symm h1t ht0 (sub_add_cancel 1 t)
  have hmul : t * J x₀ < t * J y := by linarith
  exact lt_of_mul_lt_mul_left hmul ht0.le

/-- Under `StrictConvexOn ℝ C J`, a strictly slack minimizer `x₀` of `J` on
`paramIneqFeasibleSet C g p₀` is the unique global minimizer of `J` on `C`. -/
theorem eq_of_strictConvexOn_of_isStrictlySlackAt {C : Set E} {J : E → ℝ}
    {g : κ → E → P → ℝ} {x₀ y : E} {p₀ : P} (hJ : StrictConvexOn ℝ C J)
    (hx₀ : x₀ ∈ paramIneqFeasibleSet C g p₀)
    (hmin : IsMinOn J (paramIneqFeasibleSet C g p₀) x₀) (hslack : IsStrictlySlackAt g x₀ p₀)
    (hgx : ∀ k, ContinuousAt (fun x ↦ g k x p₀) x₀) (hy : y ∈ C) (hminy : IsMinOn J C y) :
    y = x₀ := by
  by_contra hne
  have hlt := lt_of_strictConvexOn_of_isStrictlySlackAt hJ hx₀ hmin hslack hgx hy hne
  have hle : J y ≤ J x₀ := hminy hx₀.1
  linarith

/-- **Convex local-to-global inactive-constraint stability**: if `J` is convex on a convex set `C`,
`x₀ ∈ paramIneqFeasibleSet C g p₀` minimizes `J` on `paramIneqFeasibleSet C g p₀`, and `x₀` is
strictly slack at `p₀` with primal continuity at `x₀` and parameter continuity at `p₀`, then for
all `p` in a neighborhood of `p₀`, `x₀` remains feasible and globally minimizes `J` on
`paramIneqFeasibleSet C g p`. -/
theorem isMinOn_paramIneqFeasibleSet_eventually_of_isStrictlySlackAt [TopologicalSpace P]
    {C : Set E} {J : E → ℝ} {g : κ → E → P → ℝ} {x₀ : E} {p₀ : P}
    (hJ : ConvexOn ℝ C J) (hx₀ : x₀ ∈ paramIneqFeasibleSet C g p₀)
    (hmin : IsMinOn J (paramIneqFeasibleSet C g p₀) x₀) (hslack : IsStrictlySlackAt g x₀ p₀)
    (hgx : ∀ k, ContinuousAt (fun x ↦ g k x p₀) x₀)
    (hgp : ∀ k, ContinuousAt (fun p ↦ g k x₀ p) p₀) :
    ∀ᶠ p in 𝓝 p₀, x₀ ∈ paramIneqFeasibleSet C g p ∧
      IsMinOn J (paramIneqFeasibleSet C g p) x₀ := by
  have hglobal : IsMinOn J C x₀ := isMinOn_of_isStrictlySlackAt hJ hx₀ hmin hslack hgx
  refine (hslack.eventually_param hgp).mono fun p hp ↦ ?_
  exact ⟨hp.mem_paramIneqFeasibleSet hx₀.1, fun y hy ↦
    hglobal (paramIneqFeasibleSet_subset C g p hy)⟩

/-- **Local constancy of strictly convex parametric minimizers under strict slackness**: if `J` is
strictly convex on `C`, `xStar p` is eventually feasible and optimal on
`paramIneqFeasibleSet C g p` near `p₀`, and `xStar p₀` is strictly slack at `p₀`, then `xStar` is
eventually constant equal to `xStar p₀` on `𝓝 p₀`. -/
theorem eventuallyEq_of_strictConvexOn_isStrictlySlackAt [TopologicalSpace P]
    {C : Set E} {J : E → ℝ} {g : κ → E → P → ℝ} {xStar : P → E} {p₀ : P}
    (hJ : StrictConvexOn ℝ C J)
    (hxStar : ∀ᶠ p in 𝓝 p₀, xStar p ∈ paramIneqFeasibleSet C g p ∧
      IsMinOn J (paramIneqFeasibleSet C g p) (xStar p))
    (hslack : IsStrictlySlackAt g (xStar p₀) p₀)
    (hgx : ∀ k, ContinuousAt (fun x ↦ g k x p₀) (xStar p₀))
    (hgp : ∀ k, ContinuousAt (fun p ↦ g k (xStar p₀) p) p₀) :
    xStar =ᶠ[𝓝 p₀] fun _ ↦ xStar p₀ := by
  have hx₀ := hxStar.self_of_nhds
  refine (hxStar.and (hslack.eventually_param hgp)).mono fun p ⟨⟨hfeas, hmin_p⟩, hslack_p⟩ ↦ ?_
  by_contra hne
  have hlt : J (xStar p₀) < J (xStar p) :=
    lt_of_strictConvexOn_of_isStrictlySlackAt hJ hx₀.1 hx₀.2 hslack hgx hfeas.1 hne
  have hle : J (xStar p) ≤ J (xStar p₀) :=
    hmin_p (hslack_p.mem_paramIneqFeasibleSet hx₀.1.1)
  linarith

end SeminormedPrimal

section NormedSensitivity

variable {E P P_L κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Finite κ]

/-- **Zero Fréchet derivative under inactive constraints**: if `J` is strictly convex on `C` and a
local optimal selection `xStar : P → E` is strictly slack at `p₀`, then `xStar` is Fréchet
differentiable at `p₀` with derivative `0 : P →L[ℝ] E`. -/
theorem hasFDerivAt_zero_of_strictConvexOn_isStrictlySlackAt
    {C : Set E} {J : E → ℝ} {g : κ → E → P → ℝ} {xStar : P → E} {p₀ : P}
    (hJ : StrictConvexOn ℝ C J)
    (hxStar : ∀ᶠ p in 𝓝 p₀, xStar p ∈ paramIneqFeasibleSet C g p ∧
      IsMinOn J (paramIneqFeasibleSet C g p) (xStar p))
    (hslack : IsStrictlySlackAt g (xStar p₀) p₀)
    (hgx : ∀ k, ContinuousAt (fun x ↦ g k x p₀) (xStar p₀))
    (hgp : ∀ k, ContinuousAt (fun p ↦ g k (xStar p₀) p) p₀) :
    HasFDerivAt xStar (0 : P →L[ℝ] E) p₀ :=
  (hasFDerivAt_const (xStar p₀) p₀).congr_of_eventuallyEq
    (eventuallyEq_of_strictConvexOn_isStrictlySlackAt hJ hxStar hslack hgx hgp)

/-- Under the hypotheses of `hasFDerivAt_zero_of_strictConvexOn_isStrictlySlackAt`, the total
Fréchet derivative `fderiv ℝ xStar p₀` vanishes. -/
theorem fderiv_eq_zero_of_strictConvexOn_isStrictlySlackAt
    {C : Set E} {J : E → ℝ} {g : κ → E → P → ℝ} {xStar : P → E} {p₀ : P}
    (hJ : StrictConvexOn ℝ C J)
    (hxStar : ∀ᶠ p in 𝓝 p₀, xStar p ∈ paramIneqFeasibleSet C g p ∧
      IsMinOn J (paramIneqFeasibleSet C g p) (xStar p))
    (hslack : IsStrictlySlackAt g (xStar p₀) p₀)
    (hgx : ∀ k, ContinuousAt (fun x ↦ g k x p₀) (xStar p₀))
    (hgp : ∀ k, ContinuousAt (fun p ↦ g k (xStar p₀) p) p₀) :
    fderiv ℝ xStar p₀ = 0 :=
  (hasFDerivAt_zero_of_strictConvexOn_isStrictlySlackAt hJ hxStar hslack hgx hgp).fderiv

/-- **Zero partial Fréchet sensitivity along a continuous linear parameter slice**: for any
`ι : P_L →L[ℝ] P`, under strict convexity of `J` and strict slackness at `p₀`, the slice
`δ ↦ xStar (p₀ + ι δ)` has zero Fréchet derivative at `0`. -/
theorem hasFDerivAt_partial_zero_of_strictConvexOn_isStrictlySlackAt
    [NormedAddCommGroup P_L] [NormedSpace ℝ P_L] (ι : P_L →L[ℝ] P)
    {C : Set E} {J : E → ℝ} {g : κ → E → P → ℝ} {xStar : P → E} {p₀ : P}
    (hJ : StrictConvexOn ℝ C J)
    (hxStar : ∀ᶠ p in 𝓝 p₀, xStar p ∈ paramIneqFeasibleSet C g p ∧
      IsMinOn J (paramIneqFeasibleSet C g p) (xStar p))
    (hslack : IsStrictlySlackAt g (xStar p₀) p₀)
    (hgx : ∀ k, ContinuousAt (fun x ↦ g k x p₀) (xStar p₀))
    (hgp : ∀ k, ContinuousAt (fun p ↦ g k (xStar p₀) p) p₀) :
    HasFDerivAt (fun δ ↦ xStar (p₀ + ι δ)) (0 : P_L →L[ℝ] E) 0 := by
  have htotal : HasFDerivAt xStar (0 : P →L[ℝ] E) (p₀ + ι 0) := by
    simpa only [map_zero, add_zero] using
      hasFDerivAt_zero_of_strictConvexOn_isStrictlySlackAt hJ hxStar hslack hgx hgp
  have hslice : HasFDerivAt (fun δ : P_L ↦ p₀ + ι δ) ι 0 :=
    (ι.hasFDerivAt (x := (0 : P_L))).const_add p₀
  simpa only [Function.comp_def, ContinuousLinearMap.zero_comp] using htotal.comp (0 : P_L) hslice

/-- Along any continuous linear parameter slice `ι : P_L →L[ℝ] P`, the partial Fréchet derivative
`fderiv ℝ (fun δ ↦ xStar (p₀ + ι δ)) 0` vanishes under strict convexity and strict slackness. -/
theorem fderiv_partial_eq_zero_of_strictConvexOn_isStrictlySlackAt
    [NormedAddCommGroup P_L] [NormedSpace ℝ P_L] (ι : P_L →L[ℝ] P)
    {C : Set E} {J : E → ℝ} {g : κ → E → P → ℝ} {xStar : P → E} {p₀ : P}
    (hJ : StrictConvexOn ℝ C J)
    (hxStar : ∀ᶠ p in 𝓝 p₀, xStar p ∈ paramIneqFeasibleSet C g p ∧
      IsMinOn J (paramIneqFeasibleSet C g p) (xStar p))
    (hslack : IsStrictlySlackAt g (xStar p₀) p₀)
    (hgx : ∀ k, ContinuousAt (fun x ↦ g k x p₀) (xStar p₀))
    (hgp : ∀ k, ContinuousAt (fun p ↦ g k (xStar p₀) p) p₀) :
    fderiv ℝ (fun δ ↦ xStar (p₀ + ι δ)) 0 = 0 :=
  (hasFDerivAt_partial_zero_of_strictConvexOn_isStrictlySlackAt ι hJ hxStar hslack hgx hgp).fderiv

end NormedSensitivity

section VaryingBase

variable {E P κ : Type*}

/-- **Parameter-varying inactive-constraint optimality**: if a continuous base-problem optimal
selection `xBase : P → E` satisfies `xBase p ∈ C p` and `IsMinOn (fun x ↦ J x p) (C p) (xBase p)`
near `p₀`, each `g k` is jointly continuous at `(xBase p₀, p₀)`, and `xBase p₀` is strictly slack
at `p₀`, then for all `p` in a neighborhood of `p₀`, `xBase p` remains strictly slack, belongs to
`paramIneqFeasibleSet (C p) g p`, and minimizes `fun x ↦ J x p` over
`paramIneqFeasibleSet (C p) g p`. -/
theorem isMinOn_paramIneqFeasibleSet_of_continuous_sol [TopologicalSpace E] [TopologicalSpace P]
    [Finite κ] {C : P → Set E} {J : E → P → ℝ} {g : κ → E → P → ℝ} {xBase : P → E} {p₀ : P}
    (hxBase : ∀ᶠ p in 𝓝 p₀, xBase p ∈ C p ∧ IsMinOn (fun x ↦ J x p) (C p) (xBase p))
    (hcont : ContinuousAt xBase p₀)
    (hg : ∀ k, ContinuousAt (Function.uncurry (g k)) (xBase p₀, p₀))
    (hslack : IsStrictlySlackAt g (xBase p₀) p₀) :
    ∀ᶠ p in 𝓝 p₀, IsStrictlySlackAt g (xBase p) p ∧
      xBase p ∈ paramIneqFeasibleSet (C p) g p ∧
      IsMinOn (fun x ↦ J x p) (paramIneqFeasibleSet (C p) g p) (xBase p) := by
  refine ((hslack.eventually_comp hcont hg).and hxBase).mono
    fun p ⟨hslack_p, hxC, hminC⟩ ↦ ?_
  exact ⟨hslack_p, hslack_p.mem_paramIneqFeasibleSet hxC,
    fun y hy ↦ hminC (paramIneqFeasibleSet_subset (C p) g p hy)⟩

/-- **Local coincidence of optimal selections under parameter-varying strict convexity and strict
slackness**: if `x ↦ J x p` is strictly convex on `C p` near `p₀`, `xBase : P → E` is a continuous
base-problem minimizer on `C p` that is strictly slack at `p₀`, and `xStar : P → E` is any local
minimizer selection on `paramIneqFeasibleSet (C p) g p`, then `xStar =ᶠ[𝓝 p₀] xBase`. -/
theorem eventuallyEq_of_continuous_strictConvexOn_isStrictlySlackAt [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [TopologicalSpace P] [Finite κ]
    {C : P → Set E} {J : E → P → ℝ} {g : κ → E → P → ℝ} {xBase xStar : P → E} {p₀ : P}
    (hJ : ∀ᶠ p in 𝓝 p₀, StrictConvexOn ℝ (C p) (fun x ↦ J x p))
    (hxBase : ∀ᶠ p in 𝓝 p₀, xBase p ∈ C p ∧ IsMinOn (fun x ↦ J x p) (C p) (xBase p))
    (hxStar : ∀ᶠ p in 𝓝 p₀, xStar p ∈ paramIneqFeasibleSet (C p) g p ∧
      IsMinOn (fun x ↦ J x p) (paramIneqFeasibleSet (C p) g p) (xStar p))
    (hcont : ContinuousAt xBase p₀)
    (hg : ∀ k, ContinuousAt (Function.uncurry (g k)) (xBase p₀, p₀))
    (hslack : IsStrictlySlackAt g (xBase p₀) p₀) :
    xStar =ᶠ[𝓝 p₀] xBase := by
  have hBaseF := isMinOn_paramIneqFeasibleSet_of_continuous_sol hxBase hcont hg hslack
  refine ((hJ.and hxBase).and (hBaseF.and hxStar)).mono
    fun p ⟨⟨hJp, hxBaseC, hminBaseC⟩, ⟨_, hxBaseF, _⟩, hxStarF, hminStarF⟩ ↦ ?_
  by_contra hne
  have hle1 : J (xStar p) p ≤ J (xBase p) p := hminStarF hxBaseF
  have hle2 : J (xBase p) p ≤ J (xStar p) p := hminBaseC hxStarF.1
  let z : E := (1 / 2 : ℝ) • xBase p + (1 / 2 : ℝ) • xStar p
  have hzC : z ∈ C p := hJp.1 hxBaseC hxStarF.1 (by norm_num) (by norm_num) (by norm_num)
  have hle3 : J (xBase p) p ≤ J z p := hminBaseC hzC
  have hlt : J z p < (1 / 2 : ℝ) * J (xBase p) p + (1 / 2 : ℝ) * J (xStar p) p := by
    simpa only [smul_eq_mul] using
      hJp.2 hxBaseC hxStarF.1 (Ne.symm hne) (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- **Fréchet derivative inheritance under parameter-varying strict convexity and strict
slackness**: if `x ↦ J x p` is strictly convex on `C p` near `p₀`, `xBase : P → E` is a base-problem
minimizer on `C p` that is strictly slack at `p₀` and has Fréchet derivative `D` at `p₀`, and
`xStar : P → E` is any local minimizer selection on `paramIneqFeasibleSet (C p) g p`, then `xStar`
has the same Fréchet derivative `D` at `p₀`. -/
theorem hasFDerivAt_of_continuous_strictConvexOn_isStrictlySlackAt
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P] [Finite κ]
    {C : P → Set E} {J : E → P → ℝ} {g : κ → E → P → ℝ} {xBase xStar : P → E} {p₀ : P}
    {D : P →L[ℝ] E}
    (hJ : ∀ᶠ p in 𝓝 p₀, StrictConvexOn ℝ (C p) (fun x ↦ J x p))
    (hxBase : ∀ᶠ p in 𝓝 p₀, xBase p ∈ C p ∧ IsMinOn (fun x ↦ J x p) (C p) (xBase p))
    (hxStar : ∀ᶠ p in 𝓝 p₀, xStar p ∈ paramIneqFeasibleSet (C p) g p ∧
      IsMinOn (fun x ↦ J x p) (paramIneqFeasibleSet (C p) g p) (xStar p))
    (hD : HasFDerivAt xBase D p₀)
    (hg : ∀ k, ContinuousAt (Function.uncurry (g k)) (xBase p₀, p₀))
    (hslack : IsStrictlySlackAt g (xBase p₀) p₀) :
    HasFDerivAt xStar D p₀ :=
  hD.congr_of_eventuallyEq
    (eventuallyEq_of_continuous_strictConvexOn_isStrictlySlackAt
      hJ hxBase hxStar hD.continuousAt hg hslack)

/-- Under the hypotheses of `hasFDerivAt_of_continuous_strictConvexOn_isStrictlySlackAt`, if `xBase`
is Fréchet differentiable at `p₀`, then `fderiv ℝ xStar p₀ = fderiv ℝ xBase p₀`. -/
theorem fderiv_eq_of_continuous_strictConvexOn_isStrictlySlackAt
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P] [Finite κ]
    {C : P → Set E} {J : E → P → ℝ} {g : κ → E → P → ℝ} {xBase xStar : P → E} {p₀ : P}
    (hJ : ∀ᶠ p in 𝓝 p₀, StrictConvexOn ℝ (C p) (fun x ↦ J x p))
    (hxBase : ∀ᶠ p in 𝓝 p₀, xBase p ∈ C p ∧ IsMinOn (fun x ↦ J x p) (C p) (xBase p))
    (hxStar : ∀ᶠ p in 𝓝 p₀, xStar p ∈ paramIneqFeasibleSet (C p) g p ∧
      IsMinOn (fun x ↦ J x p) (paramIneqFeasibleSet (C p) g p) (xStar p))
    (hDiff : DifferentiableAt ℝ xBase p₀)
    (hg : ∀ k, ContinuousAt (Function.uncurry (g k)) (xBase p₀, p₀))
    (hslack : IsStrictlySlackAt g (xBase p₀) p₀) :
    fderiv ℝ xStar p₀ = fderiv ℝ xBase p₀ :=
  (hasFDerivAt_of_continuous_strictConvexOn_isStrictlySlackAt
    hJ hxBase hxStar hDiff.hasFDerivAt hg hslack).fderiv

end VaryingBase

end InactiveStability

/-! ### 3. Scalar Clamp Example and Boundary Sharpness -/

section ScalarExample

/-- For every target `q : ℝ` and upper bound `p : ℝ`, `min q p` is feasible and globally minimizes
`(x - q) ^ 2` over `paramIneqFeasibleSet Set.univ (fun (_ : Unit) x p ↦ x - p) p`. -/
theorem isMinOn_sq_sub_paramIneqFeasibleSet_min (q p : ℝ) :
    min q p ∈ paramIneqFeasibleSet Set.univ (fun (_ : Unit) (x p : ℝ) ↦ x - p) p ∧
      IsMinOn (fun x : ℝ ↦ (x - q) ^ 2)
        (paramIneqFeasibleSet Set.univ (fun (_ : Unit) (x p : ℝ) ↦ x - p) p) (min q p) := by
  refine ⟨⟨trivial, fun _ ↦ sub_nonpos.mpr (min_le_right q p)⟩, fun x hx ↦ ?_⟩
  change (min q p - q) ^ 2 ≤ (x - q) ^ 2
  have hxp : x ≤ p := sub_nonpos.mp (hx.2 ())
  rcases le_or_gt q p with hqp | hpq
  · rw [min_eq_left hqp, sub_self, zero_pow two_ne_zero]
    exact sq_nonneg (x - q)
  · rw [min_eq_right hpq.le]
    nlinarith

/-- In the strictly slack regime `q < p₀`, the optimal solution map `p ↦ min q p` has scalar
derivative `0` at `p₀`. -/
theorem hasDerivAt_min_zero_of_lt {q p₀ : ℝ} (h : q < p₀) :
    HasDerivAt (fun p : ℝ ↦ min q p) 0 p₀ := by
  have heq : (fun p : ℝ ↦ min q p) =ᶠ[𝓝 p₀] fun _ ↦ q :=
    eventually_of_mem (Ioi_mem_nhds h) fun p hp ↦ min_eq_left (le_of_lt hp)
  exact (hasDerivAt_const p₀ q).congr_of_eventuallyEq heq

/-- In the strictly slack regime `q < p₀`, `p ↦ min q p` has zero Fréchet derivative at `p₀`. -/
theorem hasFDerivAt_min_zero_of_lt {q p₀ : ℝ} (h : q < p₀) :
    HasFDerivAt (fun p : ℝ ↦ min q p) (0 : ℝ →L[ℝ] ℝ) p₀ := by
  have heq : (fun p : ℝ ↦ min q p) =ᶠ[𝓝 p₀] fun _ ↦ q :=
    eventually_of_mem (Ioi_mem_nhds h) fun p hp ↦ min_eq_left (le_of_lt hp)
  exact (hasFDerivAt_const q p₀).congr_of_eventuallyEq heq

/-- In the strictly slack regime `q < p₀`, `fderiv ℝ (fun p ↦ min q p) p₀ = 0`. -/
theorem fderiv_min_eq_zero_of_lt {q p₀ : ℝ} (h : q < p₀) :
    fderiv ℝ (fun p : ℝ ↦ min q p) p₀ = 0 :=
  (hasFDerivAt_min_zero_of_lt h).fderiv

/-- In the strictly active regime `p₀ < q`, `p ↦ min q p` has unit scalar derivative `1` at
`p₀`. -/
theorem hasDerivAt_min_one_of_gt {q p₀ : ℝ} (h : p₀ < q) :
    HasDerivAt (fun p : ℝ ↦ min q p) 1 p₀ := by
  have heq : (fun p : ℝ ↦ min q p) =ᶠ[𝓝 p₀] fun p ↦ p :=
    eventually_of_mem (Iio_mem_nhds h) fun p hp ↦ min_eq_right (le_of_lt hp)
  exact (hasDerivAt_id p₀).congr_of_eventuallyEq heq

/-- In the strictly active regime `p₀ < q`, the Fréchet derivative `fderiv ℝ (fun p ↦ min q p) p₀`
is non-zero. -/
theorem fderiv_min_ne_zero_of_gt {q p₀ : ℝ} (h : p₀ < q) :
    fderiv ℝ (fun p : ℝ ↦ min q p) p₀ ≠ 0 := by
  have heq : (fun p : ℝ ↦ min q p) =ᶠ[𝓝 p₀] id :=
    eventually_of_mem (Iio_mem_nhds h) fun p hp ↦ min_eq_right (le_of_lt hp)
  have hfderiv : fderiv ℝ (fun p : ℝ ↦ min q p) p₀ = ContinuousLinearMap.id ℝ ℝ :=
    ((hasFDerivAt_id p₀).congr_of_eventuallyEq heq).fderiv
  intro hzero
  have h1 : ContinuousLinearMap.id ℝ ℝ 1 = (0 : ℝ →L[ℝ] ℝ) 1 := by rw [← hfderiv, hzero]
  simp at h1

/-- **Boundary kink sharpness**: at the active boundary `p₀ = q` where `min q q` is feasible
(`min q q - q = 0 ≤ 0`) but not strictly slack, `p ↦ min q p` is not differentiable at `q`. Hence
`IsStrictlySlackAt` (`< 0`) cannot be weakened to non-strict feasibility (`≤ 0`). -/
theorem not_differentiableAt_min_self (q : ℝ) :
    ¬ DifferentiableAt ℝ (fun p : ℝ ↦ min q p) q := by
  intro hd
  have hright : HasDerivWithinAt (fun p : ℝ ↦ min q p) 0 (Ici q) q :=
    (hasDerivWithinAt_const q (Ici q) q).congr (fun p hp ↦ min_eq_left hp) (min_self q)
  have hleft : HasDerivWithinAt (fun p : ℝ ↦ min q p) 1 (Iic q) q :=
    (hasDerivWithinAt_id q (Iic q)).congr (fun p hp ↦ min_eq_right hp) (min_self q)
  have hfd_right := (uniqueDiffWithinAt_Ici q).eq
    hd.hasFDerivAt.hasFDerivWithinAt hright.hasFDerivWithinAt
  have hfd_left := (uniqueDiffWithinAt_Iic q).eq
    hd.hasFDerivAt.hasFDerivWithinAt hleft.hasFDerivWithinAt
  have h := DFunLike.congr_fun (hfd_right.symm.trans hfd_left) (1 : ℝ)
  simp at h

end ScalarExample

end Optimization
