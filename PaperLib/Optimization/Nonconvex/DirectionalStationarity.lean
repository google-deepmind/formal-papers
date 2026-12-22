/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.DirectionalDerivative
public import PaperLib.Optimization.Nonconvex.WeaklyConvex
public import PaperLib.Optimization.TrustRegion.ProjectedGradient

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Directional Stationarity, Stationarity-Set Geometry, and Weakly Convex Subgradient Calculus

First-order directional stationarity of nonsmooth additive composite objectives `y ↦ f y + g y`
with `f` Fréchet differentiable and `g` `ρ`-weakly convex is governed by one-sided right-hand
directional derivatives along rays and by the distance from the origin to a shifted convex
subdifferential set. This module develops:

1. **Right-hand limit directional derivatives** (`PaperLib.Optimization.rightDirectionalDeriv`):
   limit calculus as `τ → 0⁺` under Fréchet differentiability, global convexity
   (`TauCeti.rightDirDeriv`), additivity, squared-norm shifts, `ρ`-weak convexity
   (`PaperLib.Optimization.IsWeaklyConvexOn`), and smooth plus weakly convex composite sums.
2. **Directional stationarity and stationarity measure** (`PaperLib.Optimization.IsDStationary`,
   `PaperLib.Optimization.dirStationarityMeasure`): `d`-stationarity
   `∀ d, 0 ≤ rightDirectionalDeriv φ x d` and unit-ball infimum gap
   `-sInf ((rightDirectionalDeriv φ x ·) '' Metric.closedBall 0 1)`.
3. **Hilbert-space composite stationarity set and projection representation**
   (`PaperLib.Optimization.compositeStationaritySet`): Riesz transport of the Moreau–Rockafellar
   max-formula to `TauCeti.subdifferential (innerₗ H)`, closedness, convexity, nonemptiness,
   attainment of the closed-unit-ball minimum at
   `-‖_root_.Optimization.metricProj (compositeStationaritySet ...) 0‖`, equality of
   `dirStationarityMeasure` with `‖metricProj ... 0‖` and `Metric.infDist 0 ...`, Pythagorean
   projection error bound, equivalence of `d`-stationarity with `0 ∈ S(x)`, and automatic
   continuity in finite dimensions.
4. **Weakly convex subgradient and cyclic monotonicity helpers**: two-point monotonicity,
   three-point cyclic monotonicity, quadratic subgradient upper/lower inequality for `ρ`-weakly
   convex functions, and singleton reduction when the quadratically shifted term is Fréchet
   differentiable.
5. **Non-vacuity and separation witnesses**: on any nontrivial real Hilbert space, `0 + ‖·‖` at `0`
   is `d`-stationary with measure `0`, whereas unit linear drift `⟪e, ·⟫_ℝ + 0` is not
   `d`-stationary and has measure `1`.

## Main definitions

* `PaperLib.Optimization.rightDirectionalDeriv`: right-hand limit directional derivative along a
  ray.
* `PaperLib.Optimization.IsDStationary`: directional stationarity (`d`-stationarity) at a point.
* `PaperLib.Optimization.dirStationarityMeasure`: unit-ball directional-stationarity measure.
* `PaperLib.Optimization.compositeStationaritySet`: shifted Hilbert-space subdifferential set for a
  smooth plus weakly convex composite objective.

## Main results

* `PaperLib.Optimization.rightDirectionalDeriv_of_hasFDerivAt`,
  `PaperLib.Optimization.rightDirectionalDeriv_of_convexOn`,
  `PaperLib.Optimization.rightDirectionalDeriv_of_isWeaklyConvexOn`,
  `PaperLib.Optimization.rightDirectionalDeriv_composite`: right-hand directional derivative
  calculus for smooth, convex, weakly convex, and composite objectives.
* `PaperLib.Optimization.isGreatest_inner_subdifferential_coe`,
  `PaperLib.Optimization.isGreatest_inner_compositeStationaritySet`,
  `PaperLib.Optimization.continuous_of_isWeaklyConvexOn_finiteDimensional`: Hilbert-space
  Moreau–Rockafellar support formulas and finite-dimensional continuity.
* `PaperLib.Optimization.isLeast_rightDirectionalDeriv_closedBall_composite`,
  `PaperLib.Optimization.dirStationarityMeasure_composite_eq_norm_metricProj`,
  `PaperLib.Optimization.dirStationarityMeasure_composite_eq_infDist`,
  `PaperLib.Optimization.norm_sub_metricProj_zero_sq_le`,
  `PaperLib.Optimization.dirStationarityMeasure_composite_eq_zero_iff_isDStationary`,
  `PaperLib.Optimization.isDStationary_composite_iff_zero_mem`: projection and distance formulas for
  the directional-stationarity measure and zero-in-stationarity-set equivalence.
* `PaperLib.Optimization.subdifferential_inner_mono`,
  `PaperLib.Optimization.subdifferential_three_cycle_nonneg`,
  `PaperLib.Optimization.le_add_inner_add_half_norm_sub_sq_of_mem_subdifferential_weaklyConvex`,
  `PaperLib.Optimization.subdifferential_innerₗ_coe_eq_singleton_of_hasFDerivAt`,
  `PaperLib.Optimization.compositeStationaritySet_eq_singleton_of_hasFDerivAt`,
  `PaperLib.Optimization.dirStationarityMeasure_composite_eq_norm_of_hasFDerivAt`: monotonicity,
  quadratic subgradient bounds, and smooth singleton reductions.
* `PaperLib.Optimization.isDStationary_zero_add_norm_zero`,
  `PaperLib.Optimization.dirStationarityMeasure_zero_add_norm_zero`,
  `PaperLib.Optimization.exists_not_isDStationary_and_dirStationarityMeasure_eq_one`: non-vacuity
  and separation witnesses.

## References

* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften, Vol. 317, Springer, Berlin, 1998, DOI: 10.1007/978-3-642-02431-3.
* J.-S. Pang, M. Razaviyayn, and A. Alvarado, *Computing B-Stationary Points of Nonsmooth DC
  Programs*, Math. Oper. Res. 42 (2017), 95–118, DOI: 10.1287/moor.2016.0795.
* D. Davis and D. Drusvyatskiy, *Stochastic Model-Based Minimization of Weakly Convex Functions*,
  SIAM J. Optim. 29 (2019), 207–239, DOI: 10.1137/18M1178244.
* Gregorio M. Sempere, Welington de Oliveira, Johannes O. Royset, *An implementable
  proximal-type method for computing critical points to minimization problems with a nonsmooth
  and nonconvex constraint*, arXiv:2407.07471 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set Topology TauCeti
open scoped InnerProductSpace

namespace PaperLib.Optimization

/-! ### Right-hand limit directional derivatives -/

section RightDirectionalDerivNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The right-hand limit directional derivative of `φ : E → ℝ` at `x : E` in direction `d : E`,
defined as the limit along `𝓝[>] (0 : ℝ)` of `(φ (x + τ • d) - φ x) / τ`. -/
def rightDirectionalDeriv (φ : E → ℝ) (x d : E) : ℝ :=
  Filter.limUnder (𝓝[>] (0 : ℝ)) (fun τ : ℝ ↦ (φ (x + τ • d) - φ x) / τ)

/-- Definitional unfolding of `PaperLib.Optimization.rightDirectionalDeriv`. -/
theorem rightDirectionalDeriv_def (φ : E → ℝ) (x d : E) :
    rightDirectionalDeriv φ x d =
      Filter.limUnder (𝓝[>] (0 : ℝ)) (fun τ : ℝ ↦ (φ (x + τ • d) - φ x) / τ) := by
  unfold rightDirectionalDeriv; rfl

/-- If the right-hand difference quotient `(φ (x + τ • d) - φ x) / τ` tends to `L` as `τ → 0⁺`,
then `rightDirectionalDeriv φ x d = L`. -/
theorem rightDirectionalDeriv_eq_of_tendsto {φ : E → ℝ} {x d : E} {L : ℝ}
    (h : Tendsto (fun τ : ℝ ↦ (φ (x + τ • d) - φ x) / τ) (𝓝[>] 0) (𝓝 L)) :
    rightDirectionalDeriv φ x d = L := by
  rw [rightDirectionalDeriv_def]
  exact h.limUnder_eq

/-- Along the zero direction `0`, `rightDirectionalDeriv` vanishes identically. -/
@[simp, grind =]
theorem rightDirectionalDeriv_zero_right (φ : E → ℝ) (x : E) :
    rightDirectionalDeriv φ x 0 = 0 := by
  refine rightDirectionalDeriv_eq_of_tendsto ?_
  simpa only [smul_zero, add_zero, sub_self, zero_div] using
    (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] 0) (𝓝 0))

/-- If `φ` has Fréchet derivative `L` at `x`, then `(φ (x + τ • d) - φ x) / τ` tends to `L d` as
`τ → 0⁺`. -/
theorem tendsto_rightDirectionalDeriv_of_hasFDerivAt {φ : E → ℝ} {L : E →L[ℝ] ℝ} {x : E}
    (hφ : HasFDerivAt φ L x) (d : E) :
    Tendsto (fun τ : ℝ ↦ (φ (x + τ • d) - φ x) / τ) (𝓝[>] 0) (𝓝 (L d)) := by
  refine hφ.hasLineDerivAt d |>.tendsto_slope_zero_right.congr' (Eventually.of_forall fun τ ↦ ?_)
  dsimp only
  rw [smul_eq_mul, inv_mul_eq_div]

/-- If `φ` has Fréchet derivative `L` at `x`, then `rightDirectionalDeriv φ x d = L d`. -/
theorem rightDirectionalDeriv_of_hasFDerivAt {φ : E → ℝ} {L : E →L[ℝ] ℝ} {x : E}
    (hφ : HasFDerivAt φ L x) (d : E) :
    rightDirectionalDeriv φ x d = L d :=
  rightDirectionalDeriv_eq_of_tendsto (tendsto_rightDirectionalDeriv_of_hasFDerivAt hφ d)

/-- For a globally convex function `h : E → ℝ`, the right-hand difference quotient tends to the
infimal directional derivative `rightDirDeriv h x d` as `τ → 0⁺`. -/
theorem tendsto_rightDirectionalDeriv_of_convexOn {h : E → ℝ} (hh : ConvexOn ℝ univ h)
    (x d : E) :
    Tendsto (fun τ : ℝ ↦ (h (x + τ • d) - h x) / τ) (𝓝[>] 0) (𝓝 (rightDirDeriv h x d)) := by
  simpa only [rightDirDerivOn_univ] using
    tendsto_rightDirDerivOn (u := d) hh (mem_univ x) ⟨1, zero_lt_one, mem_univ _, mem_univ _⟩

/-- For a globally convex function `h : E → ℝ`, `rightDirectionalDeriv h x d = rightDirDeriv h x d`.
-/
theorem rightDirectionalDeriv_of_convexOn {h : E → ℝ} (hh : ConvexOn ℝ univ h) (x d : E) :
    rightDirectionalDeriv h x d = rightDirDeriv h x d :=
  rightDirectionalDeriv_eq_of_tendsto (tendsto_rightDirectionalDeriv_of_convexOn hh x d)

/-- Additivity of right-hand difference-quotient limits when both limits exist. -/
theorem tendsto_rightDirectionalDeriv_add {φ₁ φ₂ : E → ℝ} {x d : E} {L₁ L₂ : ℝ}
    (h₁ : Tendsto (fun τ : ℝ ↦ (φ₁ (x + τ • d) - φ₁ x) / τ) (𝓝[>] 0) (𝓝 L₁))
    (h₂ : Tendsto (fun τ : ℝ ↦ (φ₂ (x + τ • d) - φ₂ x) / τ) (𝓝[>] 0) (𝓝 L₂)) :
    Tendsto (fun τ : ℝ ↦ ((φ₁ (x + τ • d) + φ₂ (x + τ • d)) - (φ₁ x + φ₂ x)) / τ)
      (𝓝[>] 0) (𝓝 (L₁ + L₂)) :=
  (h₁.add h₂).congr fun _ ↦ by rw [← add_div, add_sub_add_comm]

/-- Additivity of `rightDirectionalDeriv` when both right-hand difference-quotient limits exist. -/
theorem rightDirectionalDeriv_add {φ₁ φ₂ : E → ℝ} {x d : E} {L₁ L₂ : ℝ}
    (h₁ : Tendsto (fun τ : ℝ ↦ (φ₁ (x + τ • d) - φ₁ x) / τ) (𝓝[>] 0) (𝓝 L₁))
    (h₂ : Tendsto (fun τ : ℝ ↦ (φ₂ (x + τ • d) - φ₂ x) / τ) (𝓝[>] 0) (𝓝 L₂)) :
    rightDirectionalDeriv (fun y ↦ φ₁ y + φ₂ y) x d =
      rightDirectionalDeriv φ₁ x d + rightDirectionalDeriv φ₂ x d := by
  rw [rightDirectionalDeriv_eq_of_tendsto (φ := fun y ↦ φ₁ y + φ₂ y)
      (tendsto_rightDirectionalDeriv_add h₁ h₂),
    rightDirectionalDeriv_eq_of_tendsto h₁, rightDirectionalDeriv_eq_of_tendsto h₂]

end RightDirectionalDerivNormed

section RightDirectionalDerivInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma hasFDerivAt_mul_half_norm_sq (ρ : ℝ) (x : H) :
    HasFDerivAt (fun y : H ↦ ρ / 2 * ‖y‖ ^ 2) (innerSL ℝ (ρ • x)) x := by
  have hd : HasFDerivAt (fun y : H ↦ ρ / 2 * ‖y‖ ^ 2) ((ρ / 2) • (2 • innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (ρ / 2)
  refine hd.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, nsmul_eq_mul, smul_eq_mul]
  ring

/-- For `φ(y) = (ρ / 2) * ‖y‖ ^ 2` on a real inner product space, the right-hand difference
quotient at `x` along `d` tends to `ρ * ⟪x, d⟫_ℝ`. -/
theorem tendsto_rightDirectionalDeriv_half_norm_sq (ρ : ℝ) (x d : H) :
    Tendsto (fun τ : ℝ ↦ (ρ / 2 * ‖x + τ • d‖ ^ 2 - ρ / 2 * ‖x‖ ^ 2) / τ)
      (𝓝[>] 0) (𝓝 (ρ * ⟪x, d⟫_ℝ)) := by
  simpa only [innerSL_apply_apply, real_inner_smul_left] using
    tendsto_rightDirectionalDeriv_of_hasFDerivAt (hasFDerivAt_mul_half_norm_sq ρ x) d

/-- For a globally `ρ`-weakly convex function `g : H → ℝ`, the right-hand difference quotient at
`x` along `d` converges to `rightDirDeriv (fun y ↦ g y + ρ / 2 * ‖y‖ ^ 2) x d - ρ * ⟪x, d⟫_ℝ`. -/
theorem tendsto_rightDirectionalDeriv_of_isWeaklyConvexOn {ρ : ℝ} {g : H → ℝ}
    (hg : IsWeaklyConvexOn ρ g univ) (x d : H) :
    Tendsto (fun τ : ℝ ↦ (g (x + τ • d) - g x) / τ) (𝓝[>] 0)
      (𝓝 (rightDirDeriv (fun y ↦ g y + ρ / 2 * ‖y‖ ^ 2) x d - ρ * ⟪x, d⟫_ℝ)) := by
  have hconv := tendsto_rightDirectionalDeriv_of_convexOn hg.convexOn x d
  have hquad := tendsto_rightDirectionalDeriv_half_norm_sq ρ x d
  refine (hconv.sub hquad).congr fun τ ↦ ?_
  have hnum : ((g (x + τ • d) + ρ / 2 * ‖x + τ • d‖ ^ 2) - (g x + ρ / 2 * ‖x‖ ^ 2)) -
      (ρ / 2 * ‖x + τ • d‖ ^ 2 - ρ / 2 * ‖x‖ ^ 2) = g (x + τ • d) - g x := by ring
  rw [← sub_div, hnum]

/-- Formula for `rightDirectionalDeriv g x d` when `g` is globally `ρ`-weakly convex. -/
theorem rightDirectionalDeriv_of_isWeaklyConvexOn {ρ : ℝ} {g : H → ℝ}
    (hg : IsWeaklyConvexOn ρ g univ) (x d : H) :
    rightDirectionalDeriv g x d =
      rightDirDeriv (fun y ↦ g y + ρ / 2 * ‖y‖ ^ 2) x d - ρ * ⟪x, d⟫_ℝ :=
  rightDirectionalDeriv_eq_of_tendsto (tendsto_rightDirectionalDeriv_of_isWeaklyConvexOn hg x d)

/-- For `f` with Fréchet gradient `gradf x` at `x` and `g` globally `ρ`-weakly convex, the
composite sum `y ↦ f y + g y` has convergent right-hand difference quotient equal to
`⟪gradf x, d⟫_ℝ + rightDirDeriv (fun y ↦ g y + ρ / 2 * ‖y‖ ^ 2) x d - ρ * ⟪x, d⟫_ℝ`. -/
theorem tendsto_rightDirectionalDeriv_composite {ρ : ℝ} {f g : H → ℝ} {gradf : H → H} {x : H}
    (hf : HasFDerivAt f (innerSL ℝ (gradf x)) x) (hg : IsWeaklyConvexOn ρ g univ) (d : H) :
    Tendsto (fun τ : ℝ ↦ ((f (x + τ • d) + g (x + τ • d)) - (f x + g x)) / τ) (𝓝[>] 0)
      (𝓝 (⟪gradf x, d⟫_ℝ + rightDirDeriv (fun y ↦ g y + ρ / 2 * ‖y‖ ^ 2) x d - ρ * ⟪x, d⟫_ℝ)) := by
  have hf_lim : Tendsto (fun τ : ℝ ↦ (f (x + τ • d) - f x) / τ) (𝓝[>] 0) (𝓝 ⟪gradf x, d⟫_ℝ) := by
    simpa only [innerSL_apply_apply] using tendsto_rightDirectionalDeriv_of_hasFDerivAt hf d
  have hsum := tendsto_rightDirectionalDeriv_add hf_lim
    (tendsto_rightDirectionalDeriv_of_isWeaklyConvexOn hg x d)
  rwa [add_sub_assoc]

/-- Explicit formula for `rightDirectionalDeriv (fun y ↦ f y + g y) x d` when `f` has Fréchet
gradient `gradf x` at `x` and `g` is globally `ρ`-weakly convex. -/
theorem rightDirectionalDeriv_composite {ρ : ℝ} {f g : H → ℝ} {gradf : H → H} {x : H}
    (hf : HasFDerivAt f (innerSL ℝ (gradf x)) x) (hg : IsWeaklyConvexOn ρ g univ) (d : H) :
    rightDirectionalDeriv (fun y ↦ f y + g y) x d =
      ⟪gradf x, d⟫_ℝ + rightDirDeriv (fun y ↦ g y + ρ / 2 * ‖y‖ ^ 2) x d - ρ * ⟪x, d⟫_ℝ :=
  rightDirectionalDeriv_eq_of_tendsto (φ := fun y ↦ f y + g y)
    (tendsto_rightDirectionalDeriv_composite hf hg d)

end RightDirectionalDerivInner

/-! ### Directional stationarity and directional-stationarity measure -/

section StationarityDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Directional stationarity (`d`-stationarity) of `φ : E → ℝ` at `x : E`: every direction `d : E`
has nonnegative right-hand directional derivative `0 ≤ rightDirectionalDeriv φ x d`. -/
def IsDStationary (φ : E → ℝ) (x : E) : Prop :=
  ∀ d : E, 0 ≤ rightDirectionalDeriv φ x d

/-- Definitional unfolding of `PaperLib.Optimization.IsDStationary`. -/
theorem isDStationary_def (φ : E → ℝ) (x : E) :
    IsDStationary φ x = (∀ d : E, 0 ≤ rightDirectionalDeriv φ x d) := by
  unfold IsDStationary; rfl

@[grind =]
theorem isDStationary_iff {φ : E → ℝ} {x : E} :
    IsDStationary φ x ↔ ∀ d : E, 0 ≤ rightDirectionalDeriv φ x d := Iff.rfl

/-- The directional-stationarity measure of `φ : E → ℝ` at `x : E`, defined as minus the infimum
of `rightDirectionalDeriv φ x d` over the closed unit ball `Metric.closedBall 0 1`. -/
def dirStationarityMeasure (φ : E → ℝ) (x : E) : ℝ :=
  -sInf ((fun d : E ↦ rightDirectionalDeriv φ x d) '' closedBall 0 1)

/-- Definitional unfolding of `PaperLib.Optimization.dirStationarityMeasure`. -/
theorem dirStationarityMeasure_def (φ : E → ℝ) (x : E) :
    dirStationarityMeasure φ x =
      -sInf ((fun d : E ↦ rightDirectionalDeriv φ x d) '' closedBall 0 1) := by
  unfold dirStationarityMeasure; rfl

end StationarityDefs

/-! ### Hilbert-space inner-product subdifferential and composite stationarity set -/

section CompositeStationaritySet

private lemma continuousAt_regularized {X : Type*} [NormedAddCommGroup X] {ρ : ℝ} {g : X → ℝ}
    {x : X} (hcont : ContinuousAt g x) :
    ContinuousAt (fun y : X ↦ g y + ρ / 2 * ‖y‖ ^ 2) x :=
  hcont.add ((by fun_prop : Continuous fun y : X ↦ ρ / 2 * ‖y‖ ^ 2).continuousAt)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Automatic continuity of globally `ρ`-weakly convex functions on finite-dimensional real inner
product spaces. -/
theorem continuous_of_isWeaklyConvexOn_finiteDimensional [FiniteDimensional ℝ H] {ρ : ℝ}
    {g : H → ℝ} (hg : IsWeaklyConvexOn ρ g univ) : Continuous g := by
  have hhat : Continuous (fun y : H ↦ g y + ρ / 2 * ‖y‖ ^ 2) :=
    hg.convexOn.locallyLipschitz.continuous
  have hquad : Continuous (fun y : H ↦ ρ / 2 * ‖y‖ ^ 2) := by fun_prop
  have hsub : (fun y : H ↦ (g y + ρ / 2 * ‖y‖ ^ 2) - ρ / 2 * ‖y‖ ^ 2) = g :=
    funext fun _ ↦ add_sub_cancel_right _ _
  exact hsub ▸ hhat.sub hquad

/-- The composite stationarity set `{w | ∃ v ∈ ∂ĝ(x), w = gradf x + v - ρ • x}` at `x : H`, where
`ĝ(y) = g y + (ρ / 2) * ‖y‖ ^ 2` and the subdifferential uses `innerₗ H`. -/
def compositeStationaritySet (gradf : H → H) (g : H → ℝ) (ρ : ℝ) (x : H) : Set H :=
  {w : H | ∃ v ∈ subdifferential (innerₗ H) (fun y ↦ ((g y + ρ / 2 * ‖y‖ ^ 2 : ℝ) : EReal)) x,
    w = gradf x + v - ρ • x}

/-- Definitional unfolding of `PaperLib.Optimization.compositeStationaritySet`. -/
theorem compositeStationaritySet_def (gradf : H → H) (g : H → ℝ) (ρ : ℝ) (x : H) :
    compositeStationaritySet gradf g ρ x =
      {w : H | ∃ v ∈ subdifferential (innerₗ H) (fun y ↦ ((g y + ρ / 2 * ‖y‖ ^ 2 : ℝ) : EReal)) x,
        w = gradf x + v - ρ • x} := by
  unfold compositeStationaritySet; rfl

/-- Membership characterization for `compositeStationaritySet`. -/
theorem mem_compositeStationaritySet_iff {gradf : H → H} {g : H → ℝ} {ρ : ℝ} {x w : H} :
    w ∈ compositeStationaritySet gradf g ρ x ↔
      ∃ v ∈ subdifferential (innerₗ H) (fun y ↦ ((g y + ρ / 2 * ‖y‖ ^ 2 : ℝ) : EReal)) x,
        w = gradf x + v - ρ • x := Iff.rfl

/-- Translated-subgradient characterization: `w ∈ compositeStationaritySet gradf g ρ x` iff
`w - gradf x + ρ • x` lies in `∂ĝ(x)`. -/
theorem mem_compositeStationaritySet_iff_sub_add_mem {gradf : H → H} {g : H → ℝ} {ρ : ℝ}
    {x w : H} :
    w ∈ compositeStationaritySet gradf g ρ x ↔
      w - gradf x + ρ • x ∈
        subdifferential (innerₗ H) (fun y ↦ ((g y + ρ / 2 * ‖y‖ ^ 2 : ℝ) : EReal)) x := by
  rw [mem_compositeStationaritySet_iff]
  refine ⟨fun ⟨v, hv, hw⟩ ↦ ?_, fun hmem ↦ ⟨w - gradf x + ρ • x, hmem, by abel⟩⟩
  rwa [show w - gradf x + ρ • x = v by rw [hw]; abel]

/-- Convexity of `compositeStationaritySet gradf g ρ x` for arbitrary `gradf`, `g`, `ρ`, `x`. -/
theorem convex_compositeStationaritySet (gradf : H → H) (g : H → ℝ) (ρ : ℝ) (x : H) :
    Convex ℝ (compositeStationaritySet gradf g ρ x) := by
  have hpre : compositeStationaritySet gradf g ρ x =
      (fun w : H ↦ (-gradf x + ρ • x) + w) ⁻¹'
        subdifferential (innerₗ H) (fun y ↦ ((g y + ρ / 2 * ‖y‖ ^ 2 : ℝ) : EReal)) x := by
    ext w
    rw [mem_compositeStationaritySet_iff_sub_add_mem, mem_preimage]
    have heq : w - gradf x + ρ • x = -gradf x + ρ • x + w := by abel
    rw [heq]
  rw [hpre]
  exact (convex_subdifferential (innerₗ H) _ x).translate_preimage_right _

/-- Closedness of `compositeStationaritySet gradf g ρ x` for arbitrary `gradf`, `g`, `ρ`, `x`. -/
theorem isClosed_compositeStationaritySet (gradf : H → H) (g : H → ℝ) (ρ : ℝ) (x : H) :
    IsClosed (compositeStationaritySet gradf g ρ x) := by
  have hclosed : IsClosed
      (subdifferential (innerₗ H) (fun y ↦ ((g y + ρ / 2 * ‖y‖ ^ 2 : ℝ) : EReal)) x) :=
    isClosed_subdifferential (innerₗ H)
      (fun z ↦ by
        have hfun : (innerₗ H z : H → ℝ) = fun t ↦ ⟪z, t⟫_ℝ := rfl
        rw [hfun]
        exact continuous_const.inner continuous_id) _ x
  have hpre : compositeStationaritySet gradf g ρ x =
      (fun w : H ↦ w - gradf x + ρ • x) ⁻¹'
        subdifferential (innerₗ H) (fun y ↦ ((g y + ρ / 2 * ‖y‖ ^ 2 : ℝ) : EReal)) x := by
    ext w; exact mem_compositeStationaritySet_iff_sub_add_mem
  rw [hpre]
  exact hclosed.preimage (by fun_prop)

variable [CompleteSpace H]

private lemma mem_subdifferential_innerₗ_coe_iff_toDual {h : H → ℝ} {x v : H} :
    v ∈ subdifferential (innerₗ H) (fun y ↦ (h y : EReal)) x ↔
      InnerProductSpace.toDual ℝ H v ∈
        subdifferential (topDualPairing ℝ H).flip (fun y ↦ (h y : EReal)) x := by
  rw [mem_subdifferential_coe_iff, mem_subdifferential_coe_iff]
  refine forall_congr' fun y ↦ ?_
  simp only [innerₗ_apply_apply, LinearMap.flip_apply, topDualPairing_apply,
    InnerProductSpace.toDual_apply_apply, real_inner_comm]

/-- **Hilbert-space Moreau–Rockafellar max-formula.** For `h : H → ℝ` convex on `Set.univ` and
continuous at `x`, `rightDirDeriv h x d` is the greatest element of `⟪·, d⟫_ℝ` over
`subdifferential (innerₗ H) (fun y ↦ (h y : EReal)) x`. -/
theorem isGreatest_inner_subdifferential_coe {h : H → ℝ} (hh : ConvexOn ℝ univ h) {x : H}
    (hcont : ContinuousAt h x) (d : H) :
    IsGreatest ((fun v : H ↦ ⟪v, d⟫_ℝ) '' subdifferential (innerₗ H) (fun y ↦ (h y : EReal)) x)
      (rightDirDeriv h x d) := by
  have hmax := isGreatest_eval_subdifferential_coe hh hcont d
  have himg : ((fun v : H ↦ ⟪v, d⟫_ℝ) '' subdifferential (innerₗ H) (fun y ↦ (h y : EReal)) x) =
      ((fun ℓ : StrongDual ℝ H ↦ ℓ d) ''
        subdifferential (topDualPairing ℝ H).flip (fun y ↦ (h y : EReal)) x) := by
    ext r
    simp only [mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨InnerProductSpace.toDual ℝ H v, mem_subdifferential_innerₗ_coe_iff_toDual.1 hv, rfl⟩
    · rintro ⟨ℓ, hℓ, rfl⟩
      refine ⟨(InnerProductSpace.toDual ℝ H).symm ℓ, ?_, ?_⟩
      · rw [mem_subdifferential_innerₗ_coe_iff_toDual, LinearIsometryEquiv.apply_symm_apply]
        exact hℓ
      · exact InnerProductSpace.toDual_symm_apply
  rwa [himg]

/-- Nonemptiness of `subdifferential (innerₗ H) (fun y ↦ (h y : EReal)) x` when `h` is globally
convex and continuous at `x`. -/
theorem nonempty_subdifferential_innerₗ_coe {h : H → ℝ} (hh : ConvexOn ℝ univ h) {x : H}
    (hcont : ContinuousAt h x) :
    (subdifferential (innerₗ H) (fun y ↦ (h y : EReal)) x).Nonempty := by
  obtain ⟨v, hv, -⟩ := (isGreatest_inner_subdifferential_coe hh hcont 0).1
  exact ⟨v, hv⟩

/-- Nonemptiness of `compositeStationaritySet gradf g ρ x` when `g` is globally `ρ`-weakly convex
and continuous at `x`. -/
theorem nonempty_compositeStationaritySet (gradf : H → H) {g : H → ℝ} {ρ : ℝ}
    (hg : IsWeaklyConvexOn ρ g univ) {x : H} (hcont : ContinuousAt g x) :
    (compositeStationaritySet gradf g ρ x).Nonempty := by
  obtain ⟨v, hv⟩ := nonempty_subdifferential_innerₗ_coe hg.convexOn (continuousAt_regularized hcont)
  exact ⟨gradf x + v - ρ • x, v, hv, rfl⟩

/-- **Support-function formula for the composite stationarity set.** Under Fréchet gradient
`gradf x` for `f`, global `ρ`-weak convexity of `g`, and continuity of `g` at `x`,
`rightDirectionalDeriv (fun y ↦ f y + g y) x d` is the greatest value of `⟪w, d⟫_ℝ` over
`w ∈ compositeStationaritySet gradf g ρ x`. -/
theorem isGreatest_inner_compositeStationaritySet {f g : H → ℝ} {gradf : H → H} {ρ : ℝ} {x : H}
    (hf : HasFDerivAt f (innerSL ℝ (gradf x)) x) (hg : IsWeaklyConvexOn ρ g univ)
    (hcont : ContinuousAt g x) (d : H) :
    IsGreatest ((fun w : H ↦ ⟪w, d⟫_ℝ) '' compositeStationaritySet gradf g ρ x)
      (rightDirectionalDeriv (fun y ↦ f y + g y) x d) := by
  rw [rightDirectionalDeriv_composite hf hg d]
  obtain ⟨⟨v₀, hv₀, hv₀_eq⟩, hmax⟩ :=
    isGreatest_inner_subdifferential_coe hg.convexOn (continuousAt_regularized hcont) d
  dsimp only at hv₀_eq
  refine ⟨⟨gradf x + v₀ - ρ • x, ⟨v₀, hv₀, rfl⟩, ?_⟩, ?_⟩
  · dsimp only
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, hv₀_eq]
  · rintro _ ⟨w, ⟨v, hv, rfl⟩, rfl⟩
    have hv_le : ⟪v, d⟫_ℝ ≤ rightDirDeriv (fun y ↦ g y + ρ / 2 * ‖y‖ ^ 2) x d :=
      hmax ⟨v, hv, rfl⟩
    dsimp only
    rw [inner_sub_left, inner_add_left, real_inner_smul_left]
    linarith

/-- **Closed-unit-ball minimum of the composite directional derivative.** The minimum of
`d ↦ rightDirectionalDeriv (fun y ↦ f y + g y) x d` on `Metric.closedBall 0 1` is attained and
equals `-‖_root_.Optimization.metricProj (compositeStationaritySet gradf g ρ x) 0‖`. -/
theorem isLeast_rightDirectionalDeriv_closedBall_composite {f g : H → ℝ} {gradf : H → H} {ρ : ℝ}
    {x : H} (hf : HasFDerivAt f (innerSL ℝ (gradf x)) x) (hg : IsWeaklyConvexOn ρ g univ)
    (hcont : ContinuousAt g x) :
    IsLeast ((fun d : H ↦ rightDirectionalDeriv (fun y ↦ f y + g y) x d) '' closedBall 0 1)
      (-‖_root_.Optimization.metricProj (compositeStationaritySet gradf g ρ x) 0‖) := by
  set S := compositeStationaritySet gradf g ρ x
  have hne : S.Nonempty := nonempty_compositeStationaritySet gradf hg hcont
  have hclosed : IsClosed S := isClosed_compositeStationaritySet gradf g ρ x
  have hconv : Convex ℝ S := convex_compositeStationaritySet gradf g ρ x
  set wStar := _root_.Optimization.metricProj S 0
  have hwStar_mem : wStar ∈ S := _root_.Optimization.metricProj_mem hne hclosed hconv 0
  have hlow : ∀ d ∈ closedBall (0 : H) 1,
      -‖wStar‖ ≤ rightDirectionalDeriv (fun y ↦ f y + g y) x d := by
    intro d hd
    have hd_norm : ‖d‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hd
    have hge : ⟪wStar, d⟫_ℝ ≤ rightDirectionalDeriv (fun y ↦ f y + g y) x d :=
      (isGreatest_inner_compositeStationaritySet hf hg hcont d).2 ⟨wStar, hwStar_mem, rfl⟩
    have hcs : -‖wStar‖ ≤ ⟪wStar, d⟫_ℝ := by
      have h1 := neg_le_of_abs_le (abs_real_inner_le_norm wStar d)
      nlinarith [norm_nonneg wStar]
    exact hcs.trans hge
  refine ⟨?_, ?_⟩
  · by_cases hw0 : wStar = 0
    · refine ⟨0, mem_closedBall_self zero_le_one, ?_⟩
      simp [hw0]
    · have hpos : 0 < ‖wStar‖ := norm_pos_iff.2 hw0
      set dStar : H := (-‖wStar‖⁻¹) • wStar
      have hdStar_mem : dStar ∈ closedBall (0 : H) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos (inv_pos.2 hpos), inv_mul_cancel₀ hpos.ne']
      refine ⟨dStar, hdStar_mem, le_antisymm ?_ (hlow dStar hdStar_mem)⟩
      obtain ⟨⟨w, hw, hw_eq⟩, -⟩ :=
        isGreatest_inner_compositeStationaritySet hf hg hcont dStar
      dsimp only at hw_eq ⊢
      rw [← hw_eq]
      have hvi : ⟪(0 : H) - wStar, w - wStar⟫_ℝ ≤ 0 :=
        _root_.Optimization.inner_sub_metricProj_le_zero hne hclosed hconv 0 hw
      rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hvi
      have hinner : ‖wStar‖ ^ 2 ≤ ⟪w, wStar⟫_ℝ := by rw [real_inner_comm]; linarith
      dsimp only [dStar]
      rw [real_inner_smul_right, neg_mul]
      have hmul := mul_le_mul_of_nonneg_left hinner (inv_nonneg.2 hpos.le)
      have hsq : ‖wStar‖⁻¹ * ‖wStar‖ ^ 2 = ‖wStar‖ := by field_simp [hpos.ne']
      linarith
  · rintro _ ⟨d, hd, rfl⟩
    exact hlow d hd

/-- **Stationarity-set projection formula.** The directional-stationarity measure of `f + g` at `x`
equals `‖_root_.Optimization.metricProj (compositeStationaritySet gradf g ρ x) 0‖`. -/
theorem dirStationarityMeasure_composite_eq_norm_metricProj {f g : H → ℝ} {gradf : H → H} {ρ : ℝ}
    {x : H} (hf : HasFDerivAt f (innerSL ℝ (gradf x)) x) (hg : IsWeaklyConvexOn ρ g univ)
    (hcont : ContinuousAt g x) :
    dirStationarityMeasure (fun y ↦ f y + g y) x =
      ‖_root_.Optimization.metricProj (compositeStationaritySet gradf g ρ x) 0‖ := by
  rw [dirStationarityMeasure_def,
    (isLeast_rightDirectionalDeriv_closedBall_composite hf hg hcont).csInf_eq, neg_neg]

/-- **Stationarity-set distance formula.** The directional-stationarity measure of `f + g` at `x`
equals `Metric.infDist 0 (compositeStationaritySet gradf g ρ x)`. -/
theorem dirStationarityMeasure_composite_eq_infDist {f g : H → ℝ} {gradf : H → H} {ρ : ℝ}
    {x : H} (hf : HasFDerivAt f (innerSL ℝ (gradf x)) x) (hg : IsWeaklyConvexOn ρ g univ)
    (hcont : ContinuousAt g x) :
    dirStationarityMeasure (fun y ↦ f y + g y) x =
      infDist 0 (compositeStationaritySet gradf g ρ x) := by
  set S := compositeStationaritySet gradf g ρ x
  have hne : S.Nonempty := nonempty_compositeStationaritySet gradf hg hcont
  have hclosed : IsClosed S := isClosed_compositeStationaritySet gradf g ρ x
  have hconv : Convex ℝ S := convex_compositeStationaritySet gradf g ρ x
  rw [dirStationarityMeasure_composite_eq_norm_metricProj hf hg hcont,
    _root_.Optimization.metricProj_eq_hilbertProjection hne hclosed hconv 0]
  have hiInf := GameTheory.norm_sub_hilbertProjection_eq_iInf S hne hclosed.isComplete hconv 0
  rw [zero_sub, norm_neg] at hiInf
  rw [hiInf, infDist_eq_iInf]
  congr 1; ext y; simp [dist_zero_left]

/-- Nonnegativity of `dirStationarityMeasure (fun y ↦ f y + g y) x`. -/
theorem dirStationarityMeasure_composite_nonneg {f g : H → ℝ} {gradf : H → H} {ρ : ℝ} {x : H}
    (hf : HasFDerivAt f (innerSL ℝ (gradf x)) x) (hg : IsWeaklyConvexOn ρ g univ)
    (hcont : ContinuousAt g x) :
    0 ≤ dirStationarityMeasure (fun y ↦ f y + g y) x := by
  rw [dirStationarityMeasure_composite_eq_norm_metricProj hf hg hcont]
  exact norm_nonneg _

/-- Every vector `w` in `compositeStationaritySet gradf g ρ x` upper-bounds
`dirStationarityMeasure (fun y ↦ f y + g y) x` in norm. -/
theorem dirStationarityMeasure_composite_le_norm {f g : H → ℝ} {gradf : H → H} {ρ : ℝ} {x w : H}
    (hf : HasFDerivAt f (innerSL ℝ (gradf x)) x) (hg : IsWeaklyConvexOn ρ g univ)
    (hcont : ContinuousAt g x) (hw : w ∈ compositeStationaritySet gradf g ρ x) :
    dirStationarityMeasure (fun y ↦ f y + g y) x ≤ ‖w‖ := by
  rw [dirStationarityMeasure_composite_eq_infDist hf hg hcont]
  simpa only [dist_zero_left] using infDist_le_dist_of_mem (x := (0 : H)) hw

/-- **Pythagorean minimum-norm bound on `compositeStationaritySet`.** For every
`w ∈ compositeStationaritySet gradf g ρ x` and `wStar = metricProj S 0`,
`‖w - wStar‖ ^ 2 ≤ ‖w‖ ^ 2 - ‖wStar‖ ^ 2`. -/
theorem norm_sub_metricProj_zero_sq_le {gradf : H → H} {g : H → ℝ} {ρ : ℝ} {x w : H}
    (hw : w ∈ compositeStationaritySet gradf g ρ x) :
    ‖w - _root_.Optimization.metricProj (compositeStationaritySet gradf g ρ x) 0‖ ^ 2 ≤
      ‖w‖ ^ 2 - ‖_root_.Optimization.metricProj (compositeStationaritySet gradf g ρ x) 0‖ ^ 2 := by
  set S := compositeStationaritySet gradf g ρ x
  have hne : S.Nonempty := ⟨w, hw⟩
  have hclosed : IsClosed S := isClosed_compositeStationaritySet gradf g ρ x
  have hconv : Convex ℝ S := convex_compositeStationaritySet gradf g ρ x
  set wStar := _root_.Optimization.metricProj S 0
  have hvi : ⟪(0 : H) - wStar, w - wStar⟫_ℝ ≤ 0 :=
    _root_.Optimization.inner_sub_metricProj_le_zero hne hclosed hconv 0 hw
  rw [zero_sub, inner_neg_left] at hvi
  have hexp : ‖w‖ ^ 2 = ‖w - wStar‖ ^ 2 + 2 * ⟪w - wStar, wStar⟫_ℝ + ‖wStar‖ ^ 2 := by
    simpa only [sub_add_cancel] using norm_add_sq_real (w - wStar) wStar
  rw [real_inner_comm] at hvi
  linarith

/-- `dirStationarityMeasure (fun y ↦ f y + g y) x = 0` holds if and only if `f + g` is
directionally stationary at `x`. -/
theorem dirStationarityMeasure_composite_eq_zero_iff_isDStationary {f g : H → ℝ} {gradf : H → H}
    {ρ : ℝ} {x : H} (hf : HasFDerivAt f (innerSL ℝ (gradf x)) x) (hg : IsWeaklyConvexOn ρ g univ)
    (hcont : ContinuousAt g x) :
    dirStationarityMeasure (fun y ↦ f y + g y) x = 0 ↔
      IsDStationary (fun y ↦ f y + g y) x := by
  set S := compositeStationaritySet gradf g ρ x
  set wStar := _root_.Optimization.metricProj S 0
  rw [dirStationarityMeasure_composite_eq_norm_metricProj hf hg hcont, norm_eq_zero]
  constructor
  · intro hw0 d
    have hwStar_mem : wStar ∈ S := _root_.Optimization.metricProj_mem
      (nonempty_compositeStationaritySet gradf hg hcont)
      (isClosed_compositeStationaritySet gradf g ρ x)
      (convex_compositeStationaritySet gradf g ρ x) 0
    have h0_mem : (0 : H) ∈ S := hw0 ▸ hwStar_mem
    have hge := (isGreatest_inner_compositeStationaritySet hf hg hcont d).2 ⟨0, h0_mem, rfl⟩
    simpa only [inner_zero_left] using hge
  · intro hstat
    obtain ⟨⟨d₀, _, hd₀_eq⟩, -⟩ :=
      isLeast_rightDirectionalDeriv_closedBall_composite hf hg hcont
    have hnonneg : 0 ≤ -‖wStar‖ := hd₀_eq ▸ hstat d₀
    exact norm_le_zero_iff.1 (by linarith)

/-- **Zero-in-stationarity-set criterion.** `f + g` is directionally stationary at `x` if and only
if `0 ∈ compositeStationaritySet gradf g ρ x`. -/
theorem isDStationary_composite_iff_zero_mem {f g : H → ℝ} {gradf : H → H} {ρ : ℝ} {x : H}
    (hf : HasFDerivAt f (innerSL ℝ (gradf x)) x) (hg : IsWeaklyConvexOn ρ g univ)
    (hcont : ContinuousAt g x) :
    IsDStationary (fun y ↦ f y + g y) x ↔ 0 ∈ compositeStationaritySet gradf g ρ x := by
  rw [← dirStationarityMeasure_composite_eq_zero_iff_isDStationary hf hg hcont,
    dirStationarityMeasure_composite_eq_norm_metricProj hf hg hcont, norm_eq_zero]
  exact _root_.Optimization.metricProj_eq_self_iff
    (nonempty_compositeStationaritySet gradf hg hcont)
    (isClosed_compositeStationaritySet gradf g ρ x)
    (convex_compositeStationaritySet gradf g ρ x)

end CompositeStationaritySet

/-! ### Weakly convex subgradient descent, cyclic monotonicity, and smooth reduction -/

section SubgradientHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Two-point monotonicity of Hilbert subdifferentials.** For `v₁ ∈ ∂h(x₁)` and `v₂ ∈ ∂h(x₂)`,
`0 ≤ ⟪v₂ - v₁, x₂ - x₁⟫_ℝ`. -/
theorem subdifferential_inner_mono {h : H → EReal} {x₁ x₂ v₁ v₂ : H}
    (hv₁ : v₁ ∈ subdifferential (innerₗ H) h x₁) (hv₂ : v₂ ∈ subdifferential (innerₗ H) h x₂) :
    0 ≤ ⟪v₂ - v₁, x₂ - x₁⟫_ℝ := by
  have hle := apply_le_apply_of_mem_subdifferential (innerₗ H) hv₁ hv₂
  simp only [innerₗ_apply_apply] at hle
  rw [inner_sub_left, real_inner_comm (x₂ - x₁) v₂, real_inner_comm (x₂ - x₁) v₁]
  linarith

/-- **Three-point cyclic monotonicity of Hilbert subdifferentials.** For `p₀ ∈ ∂h(x₀)`,
`p₁ ∈ ∂h(x₁)`, and `p₂ ∈ ∂h(x₂)`,
`0 ≤ ⟪p₀, x₀ - x₂⟫_ℝ + ⟪p₂, x₂ - x₁⟫_ℝ + ⟪p₁, x₁ - x₀⟫_ℝ`. -/
theorem subdifferential_three_cycle_nonneg {h : H → EReal} {x₀ x₁ x₂ p₀ p₁ p₂ : H}
    (hp₀ : p₀ ∈ subdifferential (innerₗ H) h x₀) (hp₁ : p₁ ∈ subdifferential (innerₗ H) h x₁)
    (hp₂ : p₂ ∈ subdifferential (innerₗ H) h x₂) :
    0 ≤ ⟪p₀, x₀ - x₂⟫_ℝ + ⟪p₂, x₂ - x₁⟫_ℝ + ⟪p₁, x₁ - x₀⟫_ℝ := by
  have e₀ := toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hp₀
    (ne_top_of_mem_subdifferential (innerₗ H) hp₂)
  have e₂ := toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hp₂
    (ne_top_of_mem_subdifferential (innerₗ H) hp₁)
  have e₁ := toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hp₁
    (ne_top_of_mem_subdifferential (innerₗ H) hp₀)
  simp only [innerₗ_apply_apply] at e₀ e₁ e₂
  have h₀ : ⟪x₂ - x₀, p₀⟫_ℝ = -⟪p₀, x₀ - x₂⟫_ℝ := by
    rw [real_inner_comm, show x₂ - x₀ = -(x₀ - x₂) by abel, inner_neg_right]
  have h₂ : ⟪x₁ - x₂, p₂⟫_ℝ = -⟪p₂, x₂ - x₁⟫_ℝ := by
    rw [real_inner_comm, show x₁ - x₂ = -(x₂ - x₁) by abel, inner_neg_right]
  have h₁ : ⟪x₀ - x₁, p₁⟫_ℝ = -⟪p₁, x₁ - x₀⟫_ℝ := by
    rw [real_inner_comm, show x₀ - x₁ = -(x₁ - x₀) by abel, inner_neg_right]
  linarith

/-- **Quadratic subgradient inequality for regularized functions.** If `v` belongs to the convex
subdifferential of `y ↦ g y + (ρ / 2) * ‖y‖ ^ 2` at `z`, then for every `x : H`,
`g z ≤ g x + ⟪v - ρ • z, z - x⟫_ℝ + (ρ / 2) * ‖z - x‖ ^ 2`. -/
theorem le_add_inner_add_half_norm_sub_sq_of_mem_subdifferential_weaklyConvex {g : H → ℝ}
    {ρ : ℝ} {z x v : H}
    (hv : v ∈ subdifferential (innerₗ H) (fun y ↦ ((g y + ρ / 2 * ‖y‖ ^ 2 : ℝ) : EReal)) z) :
    g z ≤ g x + ⟪v - ρ • z, z - x⟫_ℝ + ρ / 2 * ‖z - x‖ ^ 2 := by
  have hsub := (mem_subdifferential_coe_iff (innerₗ H)
    (fun y ↦ g y + ρ / 2 * ‖y‖ ^ 2)).1 hv x
  simp only [innerₗ_apply_apply] at hsub
  have hv_inner : ⟪x - z, v⟫_ℝ = -⟪v, z - x⟫_ℝ := by
    rw [real_inner_comm, show x - z = -(z - x) by abel, inner_neg_right]
  have hnorm : ‖x‖ ^ 2 - ‖z‖ ^ 2 = ‖z - x‖ ^ 2 - 2 * ⟪z, z - x⟫_ℝ := by
    have hexp := norm_sub_sq_real z x
    have hzx : ⟪z, z - x⟫_ℝ = ‖z‖ ^ 2 - ⟪z, x⟫_ℝ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    linarith
  have hsplit : ⟪v - ρ • z, z - x⟫_ℝ = ⟪v, z - x⟫_ℝ - ρ * ⟪z, z - x⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left]
  have hquad : ρ / 2 * ‖x‖ ^ 2 - ρ / 2 * ‖z‖ ^ 2 =
      ρ / 2 * ‖z - x‖ ^ 2 - ρ * ⟪z, z - x⟫_ℝ := by
    calc ρ / 2 * ‖x‖ ^ 2 - ρ / 2 * ‖z‖ ^ 2
        = ρ / 2 * (‖x‖ ^ 2 - ‖z‖ ^ 2) := by ring
      _ = ρ / 2 * (‖z - x‖ ^ 2 - 2 * ⟪z, z - x⟫_ℝ) := by rw [hnorm]
      _ = ρ / 2 * ‖z - x‖ ^ 2 - ρ * ⟪z, z - x⟫_ℝ := by ring
  linarith

variable [CompleteSpace H]

/-- When a globally convex function `h : H → ℝ` has Fréchet derivative `innerSL ℝ v₀` at `x`, its
Hilbert subdifferential at `x` is the singleton `{v₀}`. -/
theorem subdifferential_innerₗ_coe_eq_singleton_of_hasFDerivAt {h : H → ℝ}
    (hh : ConvexOn ℝ univ h) {x v₀ : H} (hd : HasFDerivAt h (innerSL ℝ v₀) x) :
    subdifferential (innerₗ H) (fun y ↦ (h y : EReal)) x = {v₀} := by
  classical
  have hsing : subdifferential (topDualPairing ℝ H).flip (fun y ↦ (h y : EReal)) x =
      {InnerProductSpace.toDual ℝ H v₀} := by
    have hiff := subdifferential_ite_eq_singleton_iff_hasLineDerivAt (S := univ) hh
      (by simp : x ∈ interior (univ : Set H)) hd.continuousAt (InnerProductSpace.toDual ℝ H v₀)
    simpa only [mem_univ, ite_true] using hiff.2 fun d ↦ by
      simpa only [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply] using
        hd.hasLineDerivAt d
  ext v
  rw [mem_subdifferential_innerₗ_coe_iff_toDual, hsing, mem_singleton_iff, mem_singleton_iff,
    LinearIsometryEquiv.map_eq_iff]

/-- **Singleton stationarity set under smooth regularization.** When `y ↦ g y + (ρ / 2) * ‖y‖ ^ 2`
is convex on `Set.univ` and has Fréchet derivative `innerSL ℝ (vg x)` at `x`,
`compositeStationaritySet gradf g ρ x = {gradf x + vg x - ρ • x}`. -/
theorem compositeStationaritySet_eq_singleton_of_hasFDerivAt (gradf : H → H) {g : H → ℝ}
    {vg : H → H} {ρ : ℝ} {x : H}
    (hg_conv : ConvexOn ℝ univ (fun y ↦ g y + ρ / 2 * ‖y‖ ^ 2))
    (hvg : HasFDerivAt (fun y ↦ g y + ρ / 2 * ‖y‖ ^ 2) (innerSL ℝ (vg x)) x) :
    compositeStationaritySet gradf g ρ x = {gradf x + vg x - ρ • x} := by
  have hsub := subdifferential_innerₗ_coe_eq_singleton_of_hasFDerivAt hg_conv hvg
  ext w
  rw [mem_compositeStationaritySet_iff, hsub]
  simp

/-- When `f` has Fréchet gradient `gradf x` at `x`, `g` is globally `ρ`-weakly convex, and
`y ↦ g y + (ρ / 2) * ‖y‖ ^ 2` has Fréchet gradient `vg x` at `x`, the directional-stationarity
measure of `f + g` at `x` equals `‖gradf x + vg x - ρ • x‖`. -/
theorem dirStationarityMeasure_composite_eq_norm_of_hasFDerivAt {f g : H → ℝ} {gradf vg : H → H}
    {ρ : ℝ} {x : H} (hf : HasFDerivAt f (innerSL ℝ (gradf x)) x) (hg : IsWeaklyConvexOn ρ g univ)
    (hvg : HasFDerivAt (fun y ↦ g y + ρ / 2 * ‖y‖ ^ 2) (innerSL ℝ (vg x)) x) :
    dirStationarityMeasure (fun y ↦ f y + g y) x = ‖gradf x + vg x - ρ • x‖ := by
  have hcont_g : ContinuousAt g x := by
    have hquad : ContinuousAt (fun y : H ↦ ρ / 2 * ‖y‖ ^ 2) x :=
      (by fun_prop : Continuous fun y : H ↦ ρ / 2 * ‖y‖ ^ 2).continuousAt
    have hsub : (fun y : H ↦ (g y + ρ / 2 * ‖y‖ ^ 2) - ρ / 2 * ‖y‖ ^ 2) = g :=
      funext fun _ ↦ add_sub_cancel_right _ _
    exact hsub ▸ hvg.continuousAt.sub hquad
  rw [dirStationarityMeasure_composite_eq_norm_metricProj hf hg hcont_g,
    compositeStationaritySet_eq_singleton_of_hasFDerivAt gradf hg.convexOn hvg]
  have hproj : _root_.Optimization.metricProj ({gradf x + vg x - ρ • x} : Set H) 0 =
      gradf x + vg x - ρ • x := by
    symm
    exact (_root_.Optimization.eq_metricProj_iff (singleton_nonempty _) isClosed_singleton
      (convex_singleton _)).2 ⟨mem_singleton _, fun _ hy ↦ by rw [mem_singleton_iff.1 hy]; simp⟩
  rw [hproj]

end SubgradientHelpers

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Positive nonsmooth witness.** For `f = 0` and `g = norm` at `x = 0`, the composite sum is
directionally stationary (`ρ = 0`). -/
theorem isDStationary_zero_add_norm_zero :
    IsDStationary (fun y : H ↦ (0 : ℝ) + ‖y‖) 0 := by
  let gradf : H → H := fun _ ↦ 0
  have hf : HasFDerivAt (fun _ : H ↦ (0 : ℝ)) (innerSL ℝ (gradf 0)) 0 := by
    simpa only [gradf, map_zero] using hasFDerivAt_const (0 : ℝ) (0 : H)
  have hg : IsWeaklyConvexOn 0 (norm : H → ℝ) univ :=
    isWeaklyConvexOn_of_convexOn convexOn_univ_norm
  rw [isDStationary_composite_iff_zero_mem (gradf := gradf) hf hg continuous_norm.continuousAt,
    mem_compositeStationaritySet_iff_sub_add_mem, mem_subdifferential_coe_iff]
  intro y
  simp [gradf, innerₗ_apply_apply]

/-- For `f = 0` and `g = norm` at `x = 0`, the directional-stationarity measure vanishes. -/
theorem dirStationarityMeasure_zero_add_norm_zero :
    dirStationarityMeasure (fun y : H ↦ (0 : ℝ) + ‖y‖) 0 = 0 := by
  let gradf : H → H := fun _ ↦ 0
  have hf : HasFDerivAt (fun _ : H ↦ (0 : ℝ)) (innerSL ℝ (gradf 0)) 0 := by
    simpa only [gradf, map_zero] using hasFDerivAt_const (0 : ℝ) (0 : H)
  have hg : IsWeaklyConvexOn 0 (norm : H → ℝ) univ :=
    isWeaklyConvexOn_of_convexOn convexOn_univ_norm
  exact (dirStationarityMeasure_composite_eq_zero_iff_isDStationary (gradf := gradf) hf hg
    continuous_norm.continuousAt).2 isDStationary_zero_add_norm_zero

/-- **Negative separation witness.** On any nontrivial complete real inner product space `H`, there
exists a unit vector `e : H` (`‖e‖ = 1`) such that for `f(y) = ⟪e, y⟫_ℝ` and `g = 0`, the origin is
not directionally stationary for `f + g` and has directional-stationarity measure `1`. -/
theorem exists_not_isDStationary_and_dirStationarityMeasure_eq_one [Nontrivial H] :
    ∃ e : H, ‖e‖ = 1 ∧ ¬ IsDStationary (fun y : H ↦ ⟪e, y⟫_ℝ + 0) 0 ∧
      dirStationarityMeasure (fun y : H ↦ ⟪e, y⟫_ℝ + 0) 0 = 1 := by
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  set e : H := ‖u‖⁻¹ • u
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  let gradf : H → H := fun _ ↦ e
  let vg : H → H := fun _ ↦ 0
  have hf : HasFDerivAt (fun y : H ↦ ⟪e, y⟫_ℝ) (innerSL ℝ (gradf 0)) 0 :=
    (innerSL ℝ e).hasFDerivAt
  have hg : IsWeaklyConvexOn 0 (fun _ : H ↦ (0 : ℝ)) univ :=
    isWeaklyConvexOn_of_convexOn (convexOn_const 0 convex_univ)
  have hvg : HasFDerivAt (fun y : H ↦ (0 : ℝ) + (0 : ℝ) / 2 * ‖y‖ ^ 2) (innerSL ℝ (vg 0)) 0 := by
    simpa only [vg, zero_div, zero_mul, add_zero, map_zero] using hasFDerivAt_const (0 : ℝ) (0 : H)
  have hmeas : dirStationarityMeasure (fun y : H ↦ ⟪e, y⟫_ℝ + 0) 0 = 1 := by
    rw [dirStationarityMeasure_composite_eq_norm_of_hasFDerivAt (gradf := gradf) (vg := vg)
      hf hg hvg]
    simpa [gradf, vg] using he_norm
  have hnot : ¬ IsDStationary (fun y : H ↦ ⟪e, y⟫_ℝ + 0) 0 := by
    rw [← dirStationarityMeasure_composite_eq_zero_iff_isDStationary (gradf := gradf) hf hg
      continuous_const.continuousAt, hmeas]
    exact one_ne_zero
  exact ⟨e, he_norm, hnot, hmeas⟩

end Witnesses

end PaperLib.Optimization

end
