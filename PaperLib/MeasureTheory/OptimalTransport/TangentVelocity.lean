/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.MeasureTheory.Function.CurveAction.Basic
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.TangentSpace

import PaperLib.MeasureTheory.OptimalTransport.FirstOrderExpansion
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.MeasureTheory.Integral.Measurable
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.BenamouBrenier
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Endpoint
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.TestFunction
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Measurable
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Superposition

/-!
# Wasserstein Tangent Velocity Fields

This module defines the quadratic Wasserstein tangent-space membership predicate
`MeasureTheory.MemWassersteinTangentSpace` and establishes the finite-action speed lower bound,
projection existence of minimal-norm tangent velocity fields, and spatial divergence equality for
co-evolving solutions of the continuity equation in `TauCeti.WassersteinSpace 2 E` over a
finite-dimensional real inner product space `E`. The full `AC¹` arc-length existence, uniqueness,
tangent-space characterization, and open-interval extensions live in
`PaperLib.MeasureTheory.OptimalTransport.TangentVelocityCharacterization`.

## Main declarations

- `MeasureTheory.MemWassersteinTangentSpace` and its basic API (`memWassersteinTangentSpace_def`,
  `memWassersteinTangentSpace_iff`, `memWassersteinTangentSpace_coeFn`,
  `MemWassersteinTangentSpace.memLp`, `MemWassersteinTangentSpace.toLp_mem`,
  `MemWassersteinTangentSpace.congr_ae`, `memWassersteinTangentSpace_zero`,
  `MemWassersteinTangentSpace.smul`, `MemWassersteinTangentSpace.add`,
  `MemWassersteinTangentSpace.of_ae_eq_gradient`, `memWassersteinTangentSpace_const`).
- `MeasureTheory.ae_metricDerivative_le_eLpNorm_of_lintegral_sq_ne_top`: almost-everywhere lower
  bound `|μ'|(t) ≤ ‖v t‖_{L²(μ t)}` along continuity-equation solutions of finite action.
- `MeasureTheory.exists_tangentVelocity_of_curveAction_ne_top`: existence of a jointly measurable
  tangent velocity field achieving `‖v t‖_{L²(μ t)} = |μ'|(t)` almost everywhere for finite-action
  curves.
- `MeasureTheory.ae_integral_fderiv_eq_of_isContinuityEquation`: two velocity fields driving the
  same continuity equation share the same spatial divergence almost everywhere in time.

## References

* Nicholas Karris, Evangelos A. Nikitopoulos, Ioannis G. Kevrekidis, Seungjoon Lee, Alexander
  Cloninger, *Using Linearized Optimal Transport to Predict the Evolution of Stochastic Particle
  Systems*, arXiv:2408.01857 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Interval Gradient RealInnerProductSpace

namespace MeasureTheory

/-! ### Tangent Space Membership Predicate -/

section TangentSpacePredicate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E} {w w₁ w₂ : E → E}

/-- A vector field `w : E → E` lies in the quadratic Wasserstein tangent space at `μ` when it is
square-integrable with respect to `μ` and its `L²(μ)` class belongs to
`TauCeti.wassersteinTangentSpace μ`. -/
def MemWassersteinTangentSpace (μ : Measure E) (w : E → E) : Prop :=
  ∃ hw : MemLp w 2 μ, hw.toLp w ∈ TauCeti.wassersteinTangentSpace μ

/-- Definitional unfolding of `MeasureTheory.MemWassersteinTangentSpace`. -/
theorem memWassersteinTangentSpace_def :
    MemWassersteinTangentSpace μ w ↔
      ∃ hw : MemLp w 2 μ, hw.toLp w ∈ TauCeti.wassersteinTangentSpace μ :=
  Iff.rfl

/-- Given square-integrability, membership in the Wasserstein tangent space reduces to membership
of the `L²(μ)` class in `TauCeti.wassersteinTangentSpace μ`. -/
@[simp]
theorem memWassersteinTangentSpace_iff (hw : MemLp w 2 μ) :
    MemWassersteinTangentSpace μ w ↔ hw.toLp w ∈ TauCeti.wassersteinTangentSpace μ :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hw, h⟩⟩

/-- For an element of `L²(μ; E)`, pointwise tangent-space membership coincides with submodule
membership in `TauCeti.wassersteinTangentSpace μ`. -/
@[simp]
theorem memWassersteinTangentSpace_coeFn (f : Lp E 2 μ) :
    MemWassersteinTangentSpace μ f ↔ f ∈ TauCeti.wassersteinTangentSpace μ := by
  rw [memWassersteinTangentSpace_iff (Lp.memLp f), Lp.toLp_coeFn]

/-- A field in the Wasserstein tangent space at `μ` is square-integrable with respect to `μ`. -/
theorem MemWassersteinTangentSpace.memLp (h : MemWassersteinTangentSpace μ w) : MemLp w 2 μ :=
  h.1

/-- The `L²(μ)` class of a tangent field belongs to `TauCeti.wassersteinTangentSpace μ`. -/
theorem MemWassersteinTangentSpace.toLp_mem (h : MemWassersteinTangentSpace μ w) :
    h.memLp.toLp w ∈ TauCeti.wassersteinTangentSpace μ :=
  h.2

/-- Membership in the Wasserstein tangent space is invariant under `μ`-almost-everywhere
equality. -/
theorem MemWassersteinTangentSpace.congr_ae (h : MemWassersteinTangentSpace μ w₁)
    (h12 : w₁ =ᵐ[μ] w₂) : MemWassersteinTangentSpace μ w₂ := by
  obtain ⟨hw₁, hmem⟩ := h
  have hw₂ : MemLp w₂ 2 μ := hw₁.ae_eq h12
  refine ⟨hw₂, ?_⟩
  rwa [← (MemLp.toLp_eq_toLp_iff hw₁ hw₂).2 h12]

/-- The zero vector field belongs to the Wasserstein tangent space at every measure. -/
theorem memWassersteinTangentSpace_zero (μ : Measure E) :
    MemWassersteinTangentSpace μ (0 : E → E) := by
  refine ⟨MemLp.zero, ?_⟩
  rw [MemLp.toLp_zero]
  exact Submodule.zero_mem _

/-- The Wasserstein tangent space is closed under real scalar multiplication. -/
theorem MemWassersteinTangentSpace.smul (h : MemWassersteinTangentSpace μ w) (c : ℝ) :
    MemWassersteinTangentSpace μ (c • w) := by
  obtain ⟨hw, hmem⟩ := h
  refine ⟨hw.const_smul c, ?_⟩
  have heq : (hw.const_smul c).toLp (c • w) = c • hw.toLp w := Lp.ext <| by
    filter_upwards [(hw.const_smul c).coeFn_toLp, Lp.coeFn_smul c (hw.toLp w),
      hw.coeFn_toLp] with x h₁ h₂ h₃
    rw [h₁, h₂, Pi.smul_apply, Pi.smul_apply, h₃]
  exact heq ▸ Submodule.smul_mem _ c hmem

/-- The Wasserstein tangent space is closed under pointwise addition. -/
theorem MemWassersteinTangentSpace.add (h₁ : MemWassersteinTangentSpace μ w₁)
    (h₂ : MemWassersteinTangentSpace μ w₂) : MemWassersteinTangentSpace μ (w₁ + w₂) := by
  obtain ⟨hw₁, hm₁⟩ := h₁
  obtain ⟨hw₂, hm₂⟩ := h₂
  refine ⟨hw₁.add hw₂, ?_⟩
  have heq : (hw₁.add hw₂).toLp (w₁ + w₂) = hw₁.toLp w₁ + hw₂.toLp w₂ := Lp.ext <| by
    filter_upwards [(hw₁.add hw₂).coeFn_toLp, Lp.coeFn_add (hw₁.toLp w₁) (hw₂.toLp w₂),
      hw₁.coeFn_toLp, hw₂.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4]
  exact heq ▸ Submodule.add_mem _ hm₁ hm₂

/-- A square-integrable vector field agreeing `μ`-almost everywhere with the gradient of a smooth
compactly supported function lies in the Wasserstein tangent space at `μ`. -/
theorem MemWassersteinTangentSpace.of_ae_eq_gradient {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hw : MemLp w 2 μ) (h : w =ᵐ[μ] ∇ φ) :
    MemWassersteinTangentSpace μ w :=
  ⟨hw, TauCeti.mem_wassersteinTangentSpace_of_ae_eq_gradient hφ hφc (hw.coeFn_toLp.trans h)⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] in
private theorem eLpNorm_two_sq_eq_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → E} (hw : AEStronglyMeasurable w μ) :
    eLpNorm w 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖w x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hw]
  simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
    inv_mul_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num), ENNReal.rpow_one]

/-- Every constant vector field lies in the quadratic Wasserstein tangent space of any finite Borel
measure, by approximating `x ↦ ⟪w, x⟫` via dilated smooth bump cut-offs. -/
theorem memWassersteinTangentSpace_const [BorelSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    (w : E) : MemWassersteinTangentSpace μ (fun _ ↦ w) := by
  have hw : MemLp (fun _ : E ↦ w) 2 μ := memLp_const w
  refine ⟨hw, ?_⟩
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hDχ : Continuous (∇ χ) := (InnerProductSpace.toDual ℝ E).symm.continuous.comp
    ((χ.contDiff (n := 1)).continuous_fderiv one_ne_zero)
  have hDχ_cs : HasCompactSupport (∇ χ) :=
    (χ.hasCompactSupport.fderiv ℝ).comp_left (map_zero _)
  obtain ⟨D, hD⟩ := hDχ.bounded_above_of_compact_support hDχ_cs
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  let s (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hs0 (n : ℕ) : 0 < s n := by positivity
  let φ (n : ℕ) (x : E) : ℝ := χ (s n • x) * ⟪w, x⟫
  have hφ_cd (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (φ n) :=
    (χ.contDiff.comp (contDiff_id.const_smul (s n))).mul (contDiff_const.inner ℝ contDiff_id)
  have hφ_cs (n : ℕ) : HasCompactSupport (φ n) :=
    (χ.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero (s n) (hs0 n).ne')).mul_right
  have hgrad (n : ℕ) (x : E) :
      ∇ (φ n) x = χ (s n • x) • w + ⟪w, x⟫ • (s n • ∇ χ (s n • x)) := by
    refine (hasGradientAt_iff_hasFDerivAt.2 ?_).gradient
    have h1 := ((χ.contDiff (n := 1)).differentiable one_ne_zero (s n • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul (s n))
    refine (h1.mul (innerSL ℝ w).hasFDerivAt).congr_fderiv ?_
    ext y; simp [gradient, InnerProductSpace.toDual_apply_apply, mul_comm]
  have hmem (n : ℕ) : MemLp (∇ (φ n)) 2 μ :=
    (hφ_cs n).memLp_gradient ((hφ_cd n).of_le (by simp))
  let g (n : ℕ) : Lp E 2 μ := (hmem n).toLp (∇ (φ n))
  refine (TauCeti.isClosed_wassersteinTangentSpace μ).mem_of_tendsto (b := atTop) (f := g) ?_
    (Eventually.of_forall fun n ↦
      TauCeti.toLp_gradient_mem_wassersteinTangentSpace (hφ_cd n) (hφ_cs n) (hmem n))
  have hbound (n : ℕ) (x : E) : ‖∇ (φ n) x - w‖ ≤ 2 * ‖w‖ + 2 * ‖w‖ * D := by
    rw [hgrad]
    have h1 : ‖χ (s n • x) • w - w‖ ≤ 2 * ‖w‖ := calc
      ‖χ (s n • x) • w - w‖ ≤ ‖χ (s n • x) • w‖ + ‖w‖ := norm_sub_le _ _
      _ = |χ (s n • x)| * ‖w‖ + ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * ‖w‖ + ‖w‖ := by gcongr; exact (abs_of_nonneg χ.nonneg).trans_le χ.le_one
      _ = 2 * ‖w‖ := by ring
    have h2 : ‖⟪w, x⟫ • (s n • ∇ χ (s n • x))‖ ≤ 2 * ‖w‖ * D := by
      by_cases hx : s n • x ∈ Metric.closedBall (0 : E) 2
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (hs0 n).le] at hx
        calc ‖⟪w, x⟫ • (s n • ∇ χ (s n • x))‖
            = |⟪w, x⟫| * (s n * ‖∇ χ (s n • x)‖) := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (hs0 n).le]
          _ ≤ (‖w‖ * ‖x‖) * (s n * D) := by gcongr; exacts [abs_real_inner_le_norm w x, hD _]
          _ = (s n * ‖x‖) * (‖w‖ * D) := by ring
          _ ≤ 2 * (‖w‖ * D) := by gcongr
          _ = 2 * ‖w‖ * D := by ring
      · have hnot : s n • x ∉ tsupport χ := by rwa [χ.tsupport_eq]
        simp only [gradient, fderiv_of_notMem_tsupport ℝ hnot, map_zero, smul_zero, norm_zero]
        positivity
    calc ‖χ (s n • x) • w + ⟪w, x⟫ • (s n • ∇ χ (s n • x)) - w‖
        = ‖(χ (s n • x) • w - w) + ⟪w, x⟫ • (s n • ∇ χ (s n • x))‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 h2)
  have hlim (x : E) : Tendsto (fun n ↦ ‖∇ (φ n) x - w‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (Nat.ceil ‖x‖)] with n hn
    have hlt : s n * ‖x‖ < 1 := by
      have h1 : ‖x‖ < (n : ℝ) + 1 := by linarith [Nat.lt_of_ceil_lt hn]
      simpa [s, inv_mul_lt_iff₀ (show (0 : ℝ) < (n : ℝ) + 1 by positivity)] using h1
    have hball : s n • x ∈ Metric.ball (0 : E) 1 := by
      simpa [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (hs0 n).le] using hlt
    have hev : χ =ᶠ[𝓝 (s n • x)] fun _ ↦ (1 : ℝ) := Filter.eventually_of_mem
      (Metric.isOpen_ball.mem_nhds hball) fun _ hy ↦
        χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    rw [hgrad, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hball)]
    simp [gradient, hev.fderiv_eq]
  have hint_tendsto : Tendsto (fun n ↦ ∫ x, ‖∇ (φ n) x - w‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero E ℝ]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * ‖w‖ + 2 * ‖w‖ * D) ^ 2)
      (fun n ↦ ((hmem n).aestronglyMeasurable.sub aestronglyMeasurable_const).norm.pow 2)
      (integrable_const _) (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ hlim)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbound n x) 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_sq (n : ℕ) : ‖g n - hw.toLp (fun _ ↦ w)‖ ^ 2 = ∫ x, ‖∇ (φ n) x - w‖ ^ 2 ∂μ := by
    have hsub : ((g n - hw.toLp (fun _ ↦ w) : Lp E 2 μ) : E → E) =ᵐ[μ] fun x ↦ ∇ (φ n) x - w := by
      filter_upwards [Lp.coeFn_sub (g n) (hw.toLp (fun _ ↦ w)), (hmem n).coeFn_toLp,
        hw.coeFn_toLp] with x h1 h2 h3; rw [h1, Pi.sub_apply, h2, h3]
    have hsub_meas : AEStronglyMeasurable (fun x ↦ ∇ (φ n) x - w) μ :=
      (hmem n).aestronglyMeasurable.sub aestronglyMeasurable_const
    have hlint : ∫⁻ x, ‖∇ (φ n) x - w‖ₑ ^ (2 : ℝ) ∂μ =
        ∫⁻ x, ENNReal.ofReal (‖∇ (φ n) x - w‖ ^ 2) ∂μ := lintegral_congr fun x ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
    rw [Lp.norm_def, eLpNorm_congr_ae hsub, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast,
      Nat.cast_ofNat, eLpNorm_two_sq_eq_lintegral hsub_meas, hlint,
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        (hsub_meas.norm.pow 2)]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
    (by simpa only [hnorm_sq] using hint_tendsto :
      Tendsto (fun n ↦ ‖g n - hw.toLp (fun _ ↦ w)‖ ^ 2) atTop (𝓝 0))
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

end TangentSpacePredicate

/-! ### Finite-Action Lower Bound and Space-Time Projection -/

section FiniteAction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem measurable_toMeasure_iff {μ : ℝ → TauCeti.WassersteinSpace 2 E} :
    Measurable (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) ↔ Measurable μ := by
  refine ⟨fun h ↦ ?_, fun h ↦
    measurable_subtypeVal.comp (TauCeti.WassersteinSpace.measurable_toProbabilityMeasure.comp h)⟩
  have hmk : Measurable fun t ↦ TauCeti.WassersteinSpace.mk (p := 2) (μ t : ProbabilityMeasure E)
      (TauCeti.WassersteinSpace.hasFiniteMoment (μ t)) :=
    TauCeti.WassersteinSpace.measurable_mk h.subtype_mk fun t ↦
      TauCeti.WassersteinSpace.hasFiniteMoment (μ t)
  simpa only [TauCeti.WassersteinSpace.mk_coe] using hmk

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma enorm_le_one_add_rpow_two (x : ℝ≥0∞) : x ≤ 1 + x ^ (2 : ℝ) := by
  rcases le_or_gt x 1 with hx | hx
  · exact hx.trans le_self_add
  · exact ((ENNReal.rpow_one x).symm.trans_le
      (ENNReal.rpow_le_rpow_of_exponent_le hx.le (by norm_num))).trans le_add_self

/-- **Lower bound for finite-action solutions of the continuity equation.** Along a curve in
`TauCeti.WassersteinSpace 2 E` that is continuous on `[a, b]` and solves the continuity equation
with a velocity field `v` of finite quadratic action on `(a, b)`, the metric derivative is at most
`‖v t‖_{L²(μ t)}` for almost every `t ∈ (a, b)`. -/
theorem ae_metricDerivative_le_eLpNorm_of_lintegral_sq_ne_top
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E} {a b : ℝ}
    (hμ : ContinuousOn μ (Icc a b))
    (hc : TauCeti.IsContinuityEquation (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b)
    (hfin : ∫⁻ t in Ioo a b, ∫⁻ x, ‖v t x‖ₑ ^ (2 : ℝ) ∂((μ t : ProbabilityMeasure E) : Measure E) ≠
      ∞) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      TauCeti.metricDerivative μ t ≤
        eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba]
  have hle (t : ℝ) : eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤
      1 + ∫⁻ x, ‖v t x‖ₑ ^ (2 : ℝ) ∂((μ t : ProbabilityMeasure E) : Measure E) := by
    have hvt : AEStronglyMeasurable (v t) ((μ t : ProbabilityMeasure E) : Measure E) :=
      (hc.measurable_velocity.comp measurable_prodMk_left).aestronglyMeasurable
    rw [← eLpNorm_two_sq_eq_lintegral hvt]
    exact enorm_le_one_add_rpow_two _
  have hfin_eLp : ∫⁻ t in Ioo a b,
      eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) < ∞ :=
    calc ∫⁻ t in Ioo a b, eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E)
        ≤ ∫⁻ t in Ioo a b, (1 + ∫⁻ x, ‖v t x‖ₑ ^ (2 : ℝ)
            ∂((μ t : ProbabilityMeasure E) : Measure E)) := lintegral_mono hle
      _ < ∞ := by
          rw [lintegral_add_left measurable_const, setLIntegral_one]
          exact ENNReal.add_lt_top.2 ⟨measure_Ioo_lt_top, hfin.lt_top⟩
  exact ae_metricDerivative_le_eLpNorm_of_isContinuityEquation
    (uIcc_of_le hab.le ▸ hμ) hc hfin_eLp.ne

omit [MeasurableSpace E] [BorelSpace E] in
/-- For a smooth function `φ : ℝ × E → ℝ`, the spatial gradient at `(t, x)` pairs with `w : E`
to give `fderiv ℝ φ (t, x) (0, w)`. -/
private theorem inner_spatialGradient_eq_fderiv {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (t : ℝ) (x w : E) :
    ⟪∇ (fun y ↦ φ (t, y)) x, w⟫ = fderiv ℝ φ (t, x) (0, w) := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]
  have h1 : HasFDerivAt (fun y ↦ φ (t, y))
      ((fderiv ℝ φ (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
    (hφ.differentiable one_ne_zero (t, x)).hasFDerivAt.comp x
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  simpa using congrArg (fun L : E →L[ℝ] ℝ ↦ L w) h1.fderiv

omit [MeasurableSpace E] [BorelSpace E] in
/-- The spatial gradient of a `C¹` function on `ℝ × E` is continuous. -/
private theorem continuous_spatialGradient {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous fun q : ℝ × E ↦ ∇ (fun y ↦ φ (q.1, y)) q.2 := by
  have heq : (fun q : ℝ × E ↦ ∇ (fun y ↦ φ (q.1, y)) q.2) =
      fun q ↦ (InnerProductSpace.toDual ℝ E).symm
        ((fderiv ℝ φ q).comp (ContinuousLinearMap.inr ℝ ℝ E)) := by
    ext q
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_spatialGradient_eq_fderiv hφ q.1 q.2 w, InnerProductSpace.toDual_symm_apply]
    rfl
  rw [heq]
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp
    ((hφ.continuous_fderiv one_ne_zero).clm_comp continuous_const)

/-- **Existence of a tangent velocity field for finite-action curves.** Let
`μ : ℝ → TauCeti.WassersteinSpace 2 E` be a measurable curve that is absolutely continuous on
`[a, b]` (`a < b`) with finite quadratic action `TauCeti.curveAction 2 μ a b ≠ ∞`. Then there
exists a velocity field `v : ℝ → E → E` solving the continuity equation on `(a, b)` such that for
almost every `t ∈ (a, b)`:
- `eLpNorm (v t) 2 (μ t) = TauCeti.metricDerivative μ t`, and
- `MemWassersteinTangentSpace (μ t) (v t)`. -/
theorem exists_tangentVelocity_of_curveAction_ne_top
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {a b : ℝ} (hab : a < b)
    (hμ : AbsolutelyContinuousOnInterval μ a b) (hμm : Measurable μ)
    (hA : TauCeti.curveAction 2 μ a b ≠ ∞) :
    ∃ v : ℝ → E → E,
      TauCeti.IsContinuityEquation (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) =
          TauCeti.metricDerivative μ t) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        MemWassersteinTangentSpace ((μ t : ProbabilityMeasure E) : Measure E) (v t)) := by
  have hμ_meas : Measurable (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) :=
    measurable_toMeasure_iff.2 hμm
  obtain ⟨η, hηP, hηAC, hηmarg, hηAction, -⟩ :=
    TauCeti.exists_map_IccExtend_eq_lintegral_curveAction_eq (p := 2) (by norm_num) (by norm_num)
      hab hμ (by simpa using hA)
  let Γ : C(Icc a b, E) → ℝ → E := fun γ t ↦ IccExtend hab.le γ t
  have hΓ_cont : Continuous (uncurry Γ) := continuous_eval.comp
    (continuous_fst.prodMk ((continuous_projIcc (h := hab.le)).comp continuous_snd))
  let Vpath : C(Icc a b, E) → ℝ → E := fun γ t ↦ deriv (Γ γ) t
  have hVpath_meas : Measurable (uncurry Vpath) := measurable_deriv_with_param (f := Γ) hΓ_cont
  have hderiv : ∀ᵐ γ ∂η, ∀ᵐ t, t ∈ Ioo a b → HasDerivAt (Γ γ) (Vpath γ t) t :=
    hηAC.mono fun γ hγ ↦ hγ.boundedVariationOn.ae_differentiableAt_of_mem_uIcc.mono fun _ ht hm ↦
      (ht (uIcc_of_le hab.le ▸ Ioo_subset_Icc_self hm)).hasDerivAt
  have hsq_eq : ∀ᵐ γ ∂η,
      ∫⁻ t in Ioo a b, ‖Vpath γ t‖ₑ ^ (2 : ℝ) = TauCeti.curveAction 2 (Γ γ) a b := by
    filter_upwards [hηAC] with γ hγ
    rw [TauCeti.curveAction_def, uIoc_of_le hab.le, setLIntegral_congr Ioo_ae_eq_Ioc.symm]
    refine setLIntegral_congr_fun_ae measurableSet_Ioo ?_
    filter_upwards [hγ.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht hm
    rw [(ht (uIcc_of_le hab.le ▸ Ioo_subset_Icc_self hm)).hasDerivAt.metricDerivative_eq]
  have hV_sq_fin : ∫⁻ γ, (∫⁻ t in Ioo a b, ‖Vpath γ t‖ₑ ^ (2 : ℝ)) ∂η =
      TauCeti.curveAction 2 μ a b := by rwa [lintegral_congr_ae hsq_eq]
  have hV_L1_fin : ∫⁻ γ, (∫⁻ t in Ioo a b, ‖Vpath γ t‖ₑ) ∂η < ∞ := by
    calc ∫⁻ γ, (∫⁻ t in Ioo a b, ‖Vpath γ t‖ₑ) ∂η
        ≤ ∫⁻ γ, (∫⁻ t in Ioo a b, (1 + ‖Vpath γ t‖ₑ ^ (2 : ℝ))) ∂η :=
          lintegral_mono fun _ ↦ lintegral_mono fun _ ↦ enorm_le_one_add_rpow_two _
      _ = volume (Ioo a b) + TauCeti.curveAction 2 μ a b := by
          simp_rw [lintegral_add_left measurable_const, setLIntegral_one]
          rw [lintegral_const, measure_univ, mul_one, hV_sq_fin]
      _ < ∞ := ENNReal.add_lt_top.2 ⟨measure_Ioo_lt_top, hA.lt_top⟩
  obtain ⟨v₀, hc₀_map, -, hbound₀_map⟩ :=
    TauCeti.exists_isContinuityEquation_map η hΓ_cont.measurable hVpath_meas hηAC hderiv hV_L1_fin
  have hmarg_ioo (t : ℝ) (ht : t ∈ Ioo a b) :
      η.map (Γ · t) = ((μ t : ProbabilityMeasure E) : Measure E) :=
    hηmarg t (Ioo_subset_Icc_self ht)
  have hc₀ : TauCeti.IsContinuityEquation
      (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v₀ a b :=
    { measurable := hμ_meas
      measurable_velocity := hc₀_map.measurable_velocity
      lintegral_measure_univ_lt_top := by
        simp only [measure_univ, setLIntegral_one, measure_Ioo_lt_top]
      lintegral_lintegral_enorm_lt_top := by
        rw [setLIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ by rw [← hmarg_ioo t ht])]
        exact hc₀_map.lintegral_lintegral_enorm_lt_top
      integral_integral_fderiv_eq_zero := fun φ hφ hφc hφs ↦ by
        rw [setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ by rw [← hmarg_ioo t ht])]
        exact hc₀_map.integral_integral_fderiv_eq_zero hφ hφc hφs }
  have hbound₀ : ∫⁻ t in Ioo a b,
      ∫⁻ x, ‖v₀ t x‖ₑ ^ (2 : ℝ) ∂((μ t : ProbabilityMeasure E) : Measure E) ≤
        TauCeti.curveAction 2 μ a b := by
    rw [setLIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ by rw [← hmarg_ioo t ht]), ← hV_sq_fin]
    exact hbound₀_map 2 (by norm_num)
  let κ : ProbabilityTheory.Kernel ℝ E :=
    ProbabilityTheory.Kernel.mk (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) hμ_meas
  have _ : ProbabilityTheory.IsMarkovKernel κ := ⟨fun t ↦ by
    change IsProbabilityMeasure ((μ t : ProbabilityMeasure E) : Measure E); infer_instance⟩
  let μst : Measure (ℝ × E) := (volume.restrict (Ioo a b)).compProd κ
  have _ : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  have _ : IsFiniteMeasure μst := ⟨by rw [Measure.compProd_apply MeasurableSet.univ]; simp [κ]⟩
  have hV₀_memLp : MemLp (uncurry v₀) 2 μst := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hc₀.measurable_velocity.aestronglyMeasurable]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    rw [ENNReal.toReal_ofNat,
      Measure.lintegral_compProd (hc₀.measurable_velocity.eNorm.pow_const 2)]
    exact ne_top_of_le_ne_top hA (by simpa [κ] using hbound₀)
  let f₀ : Lp E 2 μst := hV₀_memLp.toLp (uncurry v₀)
  let S : Set (Lp E 2 μst) :=
    {g : Lp E 2 μst | ∃ ψ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Ioo a b ×ˢ univ ∧ g =ᵐ[μst] fun q ↦ ∇ (fun y ↦ ψ (q.1, y)) q.2}
  let K : Submodule ℝ (Lp E 2 μst) := (Submodule.span ℝ S).topologicalClosure
  have _ : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let f : Lp E 2 μst := K.starProjection f₀
  let V : ℝ × E → E := (Lp.aestronglyMeasurable f).mk f
  have hV_meas : Measurable V := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hfV : f =ᵐ[μst] V := (Lp.aestronglyMeasurable f).ae_eq_mk
  let v : ℝ → E → E := fun t x ↦ V (t, x)
  have hV_memLp : MemLp V 2 μst := (Lp.memLp f).ae_eq hfV
  have hv_sq_le : ∫⁻ t in Ioo a b,
      ∫⁻ x, ‖v t x‖ₑ ^ (2 : ℝ) ∂((μ t : ProbabilityMeasure E) : Measure E) ≤
        TauCeti.curveAction 2 μ a b := by
    have h1 : eLpNorm V 2 μst ≤ eLpNorm (uncurry v₀) 2 μst := by
      rw [← eLpNorm_congr_ae hfV, ← eLpNorm_congr_ae hV₀_memLp.coeFn_toLp,
        ← ENNReal.toReal_le_toReal (Lp.memLp f).eLpNorm_ne_top (Lp.memLp f₀).eLpNorm_ne_top]
      simpa only [Lp.norm_def] using K.norm_starProjection_apply_le f₀
    have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)
    rw [eLpNorm_two_sq_eq_lintegral hV_meas.aestronglyMeasurable,
      eLpNorm_two_sq_eq_lintegral hc₀.measurable_velocity.aestronglyMeasurable,
      Measure.lintegral_compProd (hV_meas.eNorm.pow_const 2),
      Measure.lintegral_compProd (hc₀.measurable_velocity.eNorm.pow_const 2)] at h2
    exact h2.trans (by simpa [κ] using hbound₀)
  have hc : TauCeti.IsContinuityEquation
      (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b :=
    { measurable := hμ_meas
      measurable_velocity := hV_meas
      lintegral_measure_univ_lt_top := by
        simp only [measure_univ, setLIntegral_one, measure_Ioo_lt_top]
      lintegral_lintegral_enorm_lt_top := by
        have hfin := (hV_memLp.mono_exponent one_le_two).eLpNorm_lt_top
        rw [eLpNorm_one_eq_lintegral_eNorm hV_meas.aestronglyMeasurable,
          Measure.lintegral_compProd hV_meas.eNorm] at hfin
        simpa [κ, v] using hfin
      integral_integral_fderiv_eq_zero := fun φ hφ hφc hφs ↦ by
        have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
        let G : ℝ × E → E := fun q ↦ ∇ (fun y ↦ φ (q.1, y)) q.2
        have hGc : Continuous G := continuous_spatialGradient hφ1
        have hGcs : HasCompactSupport G :=
          HasCompactSupport.of_support_subset_isCompact hφc.isCompact fun q hq ↦ by
            by_contra hnot
            exact hq <| ext_inner_right ℝ fun w ↦ by
              rw [inner_spatialGradient_eq_fderiv hφ1 q.1 q.2 w, fderiv_of_notMem_tsupport ℝ hnot]
              simp
        obtain ⟨MG, hMG⟩ := hGc.bounded_above_of_compact_support hGcs
        have hGmem : MemLp G 2 μst := MemLp.of_bound hGc.aestronglyMeasurable MG (ae_of_all _ hMG)
        let ψg : Lp E 2 μst := hGmem.toLp G
        have hψK : ψg ∈ K := Submodule.le_topologicalClosure _
          (Submodule.subset_span ⟨φ, hφ, hφc, hφs, hGmem.coeFn_toLp⟩)
        have hinner_eq : ⟪ψg, f⟫ = ⟪ψg, f₀⟫ := (sub_eq_zero.1 <| by
          simpa only [inner_sub_right] using Submodule.inner_right_of_mem_orthogonal hψK
            (K.sub_starProjection_mem_orthogonal f₀)).symm
        have hpair {u : ℝ × E → E} {g : Lp E 2 μst} (hgu : g =ᵐ[μst] u) :
            ⟪ψg, g⟫ = ∫ q, fderiv ℝ φ q (0, u q) ∂μst := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hGmem.coeFn_toLp, hgu] with q h1 h2
          rw [h1, h2, inner_spatialGradient_eq_fderiv hφ1 q.1 q.2 (u q)]
        obtain ⟨Mφ, hMφ⟩ :=
          (hφ1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hφc.fderiv ℝ)
        have htime_int : Integrable (fun q : ℝ × E ↦ fderiv ℝ φ q (1, 0)) μst :=
          Integrable.of_bound
            ((hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable
            Mφ (ae_of_all _ fun q ↦ by
              simpa using (fderiv ℝ φ q).le_of_opNorm_le_of_le (hMφ q)
                (show ‖((1 : ℝ), (0 : E))‖ ≤ 1 by simp [Prod.norm_def]))
        have hsp_int {u : ℝ × E → E} (hu : MemLp u 2 μst) :
            Integrable (fun q : ℝ × E ↦ fderiv ℝ φ q (0, u q)) μst := by
          refine (L2.integrable_inner (hGmem.toLp G) (hu.toLp u)).congr ?_
          filter_upwards [hGmem.coeFn_toLp, hu.coeFn_toLp] with q h1 h2
          rw [h1, h2, inner_spatialGradient_eq_fderiv hφ1 q.1 q.2 (u q)]
        have htot_eq {u : ℝ × E → E} (hu : MemLp u 2 μst) :
            ∫ t in Ioo a b,
              ∫ x, fderiv ℝ φ (t, x) (1, u (t, x)) ∂((μ t : ProbabilityMeasure E) : Measure E) =
              ∫ q, fderiv ℝ φ q (1, 0) ∂μst + ∫ q, fderiv ℝ φ q (0, u q) ∂μst := by
          have hadd : (fun q : ℝ × E ↦ fderiv ℝ φ q (1, u q)) =
              fun q ↦ fderiv ℝ φ q (1, 0) + fderiv ℝ φ q (0, u q) := by
            ext q; rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
          have hint : Integrable (fun q : ℝ × E ↦ fderiv ℝ φ q (1, u q)) μst :=
            (htime_int.add (hsp_int hu)).congr (ae_of_all _ fun q ↦ by
              dsimp; rw [← map_add, Prod.mk_add_mk, add_zero, zero_add])
          rw [← integral_add htime_int (hsp_int hu), ← hadd]
          simpa [μst, κ] using (Measure.integral_compProd hint).symm
        calc ∫ t in Ioo a b,
              ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂((μ t : ProbabilityMeasure E) : Measure E)
            = ∫ q, fderiv ℝ φ q (1, 0) ∂μst + ∫ q, fderiv ℝ φ q (0, V q) ∂μst := htot_eq hV_memLp
          _ = ∫ q, fderiv ℝ φ q (1, 0) ∂μst + ∫ q, fderiv ℝ φ q (0, uncurry v₀ q) ∂μst := by
              rw [← hpair hfV, ← hpair hV₀_memLp.coeFn_toLp, hinner_eq]
          _ = ∫ t in Ioo a b,
              ∫ x, fderiv ℝ φ (t, x) (1, v₀ t x) ∂((μ t : ProbabilityMeasure E) : Measure E) :=
              (htot_eq hV₀_memLp).symm
          _ = 0 := hc₀.integral_integral_fderiv_eq_zero hφ hφc hφs }
  have hspeed : ∀ᵐ t ∂volume.restrict (Ioo a b),
      eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) =
        TauCeti.metricDerivative μ t := by
    have hlow := ae_metricDerivative_le_eLpNorm_of_lintegral_sq_ne_top
      (hμ.continuousOn'.mono (uIcc_of_le hab.le ▸ subset_rfl)) hc (ne_top_of_le_ne_top hA hv_sq_le)
    have hvt_sq (t : ℝ) : eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ^ (2 : ℝ) =
        ∫⁻ x, ‖v t x‖ₑ ^ (2 : ℝ) ∂((μ t : ProbabilityMeasure E) : Measure E) :=
      eLpNorm_two_sq_eq_lintegral (hV_meas.comp measurable_prodMk_left).aestronglyMeasurable
    have hv_eLp_meas : AEMeasurable
        (fun t ↦ eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ^ (2 : ℝ))
        (volume.restrict (Ioo a b)) := by
      simp_rw [hvt_sq]
      exact (hV_meas.eNorm.pow_const 2).aemeasurable_lintegral_measure hμ_meas
        (ae_of_all _ fun t ↦ measure_ne_top _ _)
    have hmd_int : ∫⁻ t in Ioo a b, TauCeti.metricDerivative μ t ^ (2 : ℝ) =
        TauCeti.curveAction 2 μ a b := by
      rw [TauCeti.curveAction_def, uIoc_of_le hab.le, setLIntegral_congr Ioo_ae_eq_Ioc.symm]
    have hsq_eq_ae := ae_eq_of_ae_le_of_lintegral_le
      (hlow.mono fun t ht ↦ ENNReal.rpow_le_rpow ht (by norm_num))
      (by rwa [hmd_int]) hv_eLp_meas (by simpa only [hvt_sq, hmd_int] using hv_sq_le)
    exact hsq_eq_ae.mono fun t ht ↦
      ((ENNReal.strictMono_rpow_of_pos (by norm_num : (0 : ℝ) < 2)).injective ht).symm
  have hS_span : ∀ g ∈ Submodule.span ℝ S, g ∈ S := fun g hg ↦ by
    induction hg using Submodule.span_induction with
    | mem _ hg => exact hg
    | zero => exact ⟨0, contDiff_const, HasCompactSupport.zero, by simp,
        (Lp.coeFn_zero E 2 μst).mono fun q hq ↦ by simpa [gradient] using hq⟩
    | add g₁ g₂ _ _ h₁ h₂ =>
      obtain ⟨ψ₁, hψ₁, hψc₁, hψs₁, hg₁⟩ := h₁; obtain ⟨ψ₂, hψ₂, hψc₂, hψs₂, hg₂⟩ := h₂
      refine ⟨ψ₁ + ψ₂, hψ₁.add hψ₂, hψc₁.add hψc₂,
        (tsupport_add _ _).trans (union_subset hψs₁ hψs₂), ?_⟩
      filter_upwards [Lp.coeFn_add g₁ g₂, hg₁, hg₂] with q hq h1 h2
      have hd (u : ℝ × E → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
          DifferentiableAt ℝ (fun y ↦ u (q.1, y)) q.2 :=
        ((hu.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)).differentiable
          one_ne_zero q.2
      rw [hq, Pi.add_apply, h1, h2]
      simp_rw [gradient, show (fun y ↦ (ψ₁ + ψ₂) (q.1, y)) = (fun y ↦ ψ₁ (q.1, y)) +
        fun y ↦ ψ₂ (q.1, y) from rfl, fderiv_add (hd ψ₁ hψ₁) (hd ψ₂ hψ₂), map_add]
    | smul c g _ h =>
      obtain ⟨ψ, hψ, hψc, hψs, hg⟩ := h
      refine ⟨c • ψ, contDiff_const.smul hψ, hψc.smul_left,
        (tsupport_smul_subset_right (f := fun _ ↦ c) (g := ψ)).trans hψs, ?_⟩
      filter_upwards [Lp.coeFn_smul c g, hg] with q hq h1
      have hd : DifferentiableAt ℝ (fun y ↦ ψ (q.1, y)) q.2 :=
        ((hψ.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)).differentiable
          one_ne_zero q.2
      rw [hq, Pi.smul_apply, h1]
      simp_rw [gradient, show (fun y ↦ (c • ψ) (q.1, y)) = c • fun y ↦ ψ (q.1, y) from rfl,
        fderiv_const_smul hd c, map_smul]
  have hex_approx (n : ℕ) : ∃ ψ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      ∫⁻ t in Ioo a b, ∫⁻ x, ‖v t x - ∇ (fun y ↦ ψ (t, y)) x‖ₑ ^ (2 : ℝ)
        ∂((μ t : ProbabilityMeasure E) : Measure E) ≤ ((2⁻¹ : ℝ≥0∞) ^ n) := by
    obtain ⟨g, hg_span, hdist⟩ :=
      Metric.mem_closure_iff.1 (K.starProjection_apply_mem f₀) ((2⁻¹ : ℝ) ^ n) (by positivity)
    obtain ⟨ψ, hψ, hψc, -, hgψ⟩ := hS_span g hg_span
    refine ⟨ψ, hψ, hψc, ?_⟩
    have hdiff_ae : ((f - g : Lp E 2 μst) : ℝ × E → E) =ᵐ[μst]
        fun q ↦ V q - ∇ (fun y ↦ ψ (q.1, y)) q.2 := by
      filter_upwards [Lp.coeFn_sub f g, hfV, hgψ] with q h1 h2 h3; rw [h1, Pi.sub_apply, h2, h3]
    have hdiff_meas : Measurable fun q : ℝ × E ↦ V q - ∇ (fun y ↦ ψ (q.1, y)) q.2 :=
      hV_meas.sub (continuous_spatialGradient (hψ.of_le (by simp))).measurable
    rw [show (∫⁻ t in Ioo a b, ∫⁻ x, ‖v t x - ∇ (fun y ↦ ψ (t, y)) x‖ₑ ^ (2 : ℝ)
          ∂((μ t : ProbabilityMeasure E) : Measure E)) =
        eLpNorm ((f - g : Lp E 2 μst) : ℝ × E → E) 2 μst ^ (2 : ℝ) from by
      rw [eLpNorm_congr_ae hdiff_ae, eLpNorm_two_sq_eq_lintegral hdiff_meas.aestronglyMeasurable,
        Measure.lintegral_compProd (hdiff_meas.eNorm.pow_const 2)]; rfl]
    have hle1 : eLpNorm ((f - g : Lp E 2 μst) : ℝ × E → E) 2 μst ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
      rw [← ENNReal.ofReal_toReal (Lp.memLp (f - g)).eLpNorm_ne_top, ← Lp.norm_def]
      exact (ENNReal.ofReal_le_ofReal (by simpa [dist_eq_norm] using hdist.le)).trans_eq
        (by simp [← inv_pow])
    have hle2 : ((2⁻¹ : ℝ≥0∞) ^ n) ^ (2 : ℝ) ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, pow_two]
      exact mul_le_of_le_one_right' (pow_le_one₀ (by simp) (by norm_num))
    exact (ENNReal.rpow_le_rpow hle1 (by norm_num)).trans hle2
  choose ψ hψ_cd hψ_cs hψ_bound using hex_approx
  let err (n : ℕ) (t : ℝ) : ℝ≥0∞ :=
    ∫⁻ x, ‖v t x - ∇ (fun y ↦ ψ n (t, y)) x‖ₑ ^ (2 : ℝ) ∂((μ t : ProbabilityMeasure E) : Measure E)
  have herr_meas (n : ℕ) : AEMeasurable (err n) (volume.restrict (Ioo a b)) :=
    ((hV_meas.sub (continuous_spatialGradient ((hψ_cd n).of_le
      (by simp))).measurable).eNorm.pow_const 2).aemeasurable_lintegral_measure hμ_meas
      (ae_of_all _ fun t ↦ measure_ne_top _ _)
  have htsum_lt_top : ∫⁻ t in Ioo a b, ∑' n, err n t < ∞ := by
    rw [lintegral_tsum herr_meas]
    exact (tsum_le_tsum hψ_bound).trans_lt <| (ENNReal.tsum_geometric _).symm ▸
      ENNReal.inv_lt_top.2 (tsub_pos_iff_lt.2 (ENNReal.inv_lt_one.2 (by norm_num)))
  have hae_fin : ∀ᵐ t ∂volume.restrict (Ioo a b),
      eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) < ∞ := by
    have hlt := ae_lt_top' ((hV_meas.eNorm.pow_const 2).aemeasurable_lintegral_measure hμ_meas
      (ae_of_all _ fun t ↦ measure_ne_top _ _)) (ne_top_of_le_ne_top hA hv_sq_le)
    filter_upwards [hlt] with t ht
    have hvt : AEStronglyMeasurable (v t) ((μ t : ProbabilityMeasure E) : Measure E) :=
      (hV_meas.comp measurable_prodMk_left).aestronglyMeasurable
    rw [← eLpNorm_two_sq_eq_lintegral hvt] at ht
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 2)).1 ht
  have htan : ∀ᵐ t ∂volume.restrict (Ioo a b),
      MemWassersteinTangentSpace ((μ t : ProbabilityMeasure E) : Measure E) (v t) := by
    filter_upwards [(ae_lt_top' (AEMeasurable.tsum herr_meas) htsum_lt_top.ne).mono fun _ h ↦ h.ne,
      hae_fin] with t ht_tsum ht_fin
    have hw : MemLp (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) :=
      (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 ht_fin
    refine ⟨hw, ?_⟩
    have hslice_cd (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ ψ n (t, y)) :=
      (hψ_cd n).comp (contDiff_const.prodMk contDiff_id)
    have hslice_cs (n : ℕ) : HasCompactSupport (fun y ↦ ψ n (t, y)) :=
      HasCompactSupport.of_support_subset_isCompact ((hψ_cs n).isCompact.image continuous_snd)
        fun y hy ↦ ⟨(t, y), subset_tsupport _ hy, rfl⟩
    have hslice_mem (n : ℕ) : MemLp (∇ fun y ↦ ψ n (t, y)) 2
        ((μ t : ProbabilityMeasure E) : Measure E) :=
      (hslice_cs n).memLp_gradient ((hslice_cd n).of_le (by simp))
    let g_seq (n : ℕ) : Lp E 2 ((μ t : ProbabilityMeasure E) : Measure E) :=
      (hslice_mem n).toLp (∇ fun y ↦ ψ n (t, y))
    refine (TauCeti.isClosed_wassersteinTangentSpace _).mem_of_tendsto (b := atTop) (f := g_seq) ?_
      (Eventually.of_forall fun n ↦
        TauCeti.toLp_gradient_mem_wassersteinTangentSpace (hslice_cd n) (hslice_cs n)
          (hslice_mem n))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sq (n : ℕ) : ‖g_seq n - hw.toLp (v t)‖ ^ 2 = (err n t).toReal := by
      rw [norm_sub_rev, Lp.norm_def]
      let μt : Measure E := ((μ t : ProbabilityMeasure E) : Measure E)
      have hsub : ((hw.toLp (v t) - g_seq n : Lp E 2 μt) : E → E) =ᵐ[μt]
          fun x ↦ v t x - ∇ (fun y ↦ ψ n (t, y)) x := by
        filter_upwards [Lp.coeFn_sub (hw.toLp (v t)) (g_seq n), hw.coeFn_toLp,
          (hslice_mem n).coeFn_toLp] with x h1 h2 h3; rw [h1, Pi.sub_apply, h2, h3]
      have hsub_meas : AEStronglyMeasurable (fun x ↦ v t x - ∇ (fun y ↦ ψ n (t, y)) x) μt :=
        (hV_meas.comp measurable_prodMk_left).aestronglyMeasurable.sub
          (hslice_mem n).aestronglyMeasurable
      rw [eLpNorm_congr_ae hsub, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, Nat.cast_ofNat,
        eLpNorm_two_sq_eq_lintegral hsub_meas]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
      (by simpa only [hnorm_sq] using (ENNReal.summable_toReal ht_tsum).tendsto_atTop_zero :
        Tendsto (fun n ↦ ‖g_seq n - hw.toLp (v t)‖ ^ 2) atTop (𝓝 0))
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  exact ⟨v, hc, hspeed, htan⟩

end FiniteAction

section DivergenceEquality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_fderiv_apply_of_integrable
    {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (huc : HasCompactSupport u)
    {ν : Measure E} {w : E → E} (hwm : Measurable w) (hwi : Integrable w ν) :
    Integrable (fun x ↦ fderiv ℝ u x (w x)) ν := by
  obtain ⟨Cu, hCu⟩ := (hu.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (huc.fderiv ℝ)
  have hm : Measurable (fun x ↦ fderiv ℝ u x (w x)) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp
      ((hu.continuous_fderiv (by simp)).measurable.prodMk hwm)
  exact (hwi.norm.const_mul Cu).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ (fderiv ℝ u x).le_of_opNorm_le_of_le (hCu x) le_rfl)

/-- **Spatial divergence equality of co-evolving continuity solutions.** If two velocity fields
`v₁` and `v₂` solve the continuity equation on `(a, b)` for the same curve of measures `μ`, then
their spatial divergences agree for almost every time `t ∈ (a, b)`, simultaneously for every
smooth compactly supported test function `φ : E → ℝ`. -/
theorem ae_integral_fderiv_eq_of_isContinuityEquation
    {μ : ℝ → Measure E} {v₁ v₂ : ℝ → E → E} {a b : ℝ}
    (hc₁ : TauCeti.IsContinuityEquation μ v₁ a b)
    (hc₂ : TauCeti.IsContinuityEquation μ v₂ a b) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        ∫ x, fderiv ℝ φ x (v₁ t x) ∂(μ t) = ∫ x, fderiv ℝ φ x (v₂ t x) ∂(μ t) := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba]
  obtain ⟨ψ, hψ, hdense⟩ := exists_seq_contDiff_hasCompactSupport_dense_fderiv E
  have hψ_ae (n : ℕ) : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∫ x, fderiv ℝ (ψ n) x (v₁ t x) ∂(μ t) =
        ∫ x, fderiv ℝ (ψ n) x (v₂ t x) ∂(μ t) := by
    let g : ℝ → ℝ := fun t ↦
      ∫ x, fderiv ℝ (ψ n) x (v₁ t x) ∂(μ t) - ∫ x, fderiv ℝ (ψ n) x (v₂ t x) ∂(μ t)
    obtain ⟨Cn, hCn⟩ := ((hψ n).1.continuous_fderiv (by simp)).bounded_above_of_compact_support
      ((hψ n).2.fderiv ℝ)
    let u : ℝ × E → ℝ := fun q ↦ ψ n q.2
    have hu_fderiv (t : ℝ) (x : E) (s : ℝ) (w : E) :
        fderiv ℝ u (t, x) (s, w) = fderiv ℝ (ψ n) x w := by
      have hd : HasFDerivAt u
          ((fderiv ℝ (ψ n) x).comp (ContinuousLinearMap.snd ℝ ℝ E)) (t, x) :=
        (((hψ n).1.differentiable (by simp)) x).hasFDerivAt.comp (t, x)
          (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt
      rw [hd.fderiv]; rfl
    have hDu (q : ℝ × E) : ‖fderiv ℝ u q‖ ≤ Cn := by
      refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hCn 0)) fun p ↦ ?_
      rw [hu_fderiv]
      exact (fderiv ℝ (ψ n) q.2).le_of_opNorm_le_of_le (hCn q.2) (norm_snd_le p)
    have hg_int : IntegrableOn g (Ioo a b) := by
      refine IntegrableOn.sub ?_ ?_
      · simpa only [hu_fderiv] using hc₁.integrableOn_integral_fderiv_of_norm_fderiv_le hDu
      · simpa only [hu_fderiv] using hc₂.integrableOn_integral_fderiv_of_norm_fderiv_le hDu
    have hae_zero : ∀ᵐ t, t ∈ Ioo a b → g t = 0 := by
      refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hg_int.locallyIntegrableOn
        fun η hη hηc hηs ↦ ?_
      let φ : ℝ × E → ℝ := fun q ↦ η q.1 * ψ n q.2
      have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := (hη.comp contDiff_fst).mul ((hψ n).1.comp contDiff_snd)
      have hφc : HasCompactSupport φ :=
        HasCompactSupport.of_support_subset_isCompact (hηc.isCompact.prod (hψ n).2.isCompact)
          fun q hq ↦ by
            have hq' := (Function.support_mul (fun q : ℝ × E ↦ η q.1)
              fun q : ℝ × E ↦ ψ n q.2).subset hq
            exact ⟨subset_tsupport η hq'.1, subset_tsupport (ψ n) hq'.2⟩
      have hφs : tsupport φ ⊆ Ioo a b ×ˢ univ :=
        (closure_minimal (fun q hq ↦ by
            have hq' := (Function.support_mul (fun q : ℝ × E ↦ η q.1)
              fun q : ℝ × E ↦ ψ n q.2).subset hq
            exact ⟨subset_tsupport η hq'.1, mem_univ _⟩)
          ((isClosed_tsupport η).prod isClosed_univ)).trans (prod_mono hηs subset_rfl)
      have hdiff_eq : ∫ t in Ioo a b, (∫ x, fderiv ℝ φ (t, x) (1, v₁ t x) ∂(μ t) -
          ∫ x, fderiv ℝ φ (t, x) (1, v₂ t x) ∂(μ t)) = 0 := by
        rw [integral_sub (hc₁.integrableOn_integral_fderiv (hφ.of_le (by simp)) hφc)
          (hc₂.integrableOn_integral_fderiv (hφ.of_le (by simp)) hφc),
          hc₁.integral_integral_fderiv_eq_zero hφ hφc hφs,
          hc₂.integral_integral_fderiv_eq_zero hφ hφc hφs, sub_zero]
      have hη0 (t : ℝ) (ht : t ∉ Ioo a b) : η t = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ ht (hηs h)
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        rw [hη0 t ht, zero_smul], ← hdiff_eq]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [hc₁.ae_integrable_fderiv (hφ.of_le (by simp)) hφc,
        hc₂.ae_integrable_fderiv (hφ.of_le (by simp)) hφc,
        (ae_restrict_iff' measurableSet_Ioo).1 hc₁.ae_isFiniteMeasure_and_integrable,
        (ae_restrict_iff' measurableSet_Ioo).1 hc₂.ae_isFiniteMeasure_and_integrable]
        with t h1 h2 h1i h2i hmem
      have hsub_x (x : E) : fderiv ℝ φ (t, x) (1, v₁ t x) - fderiv ℝ φ (t, x) (1, v₂ t x) =
          η t * (fderiv ℝ (ψ n) x (v₁ t x) - fderiv ℝ (ψ n) x (v₂ t x)) := by
        have hmul : HasFDerivAt φ
            (η t • ((fderiv ℝ (ψ n) x).comp (ContinuousLinearMap.snd ℝ ℝ E)) +
              ψ n x • ((fderiv ℝ η t).comp (ContinuousLinearMap.fst ℝ ℝ E))) (t, x) :=
          ((hη.differentiable (by simp) t).hasFDerivAt.comp (t, x)
            (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt).mul
            (((hψ n).1.differentiable (by simp) x).hasFDerivAt.comp (t, x)
              (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt)
        rw [← map_sub, Prod.mk_sub_mk, sub_self, hmul.fderiv]
        simp [map_sub]
      rw [← integral_sub (h1 hmem) (h2 hmem)]
      simp_rw [hsub_x]
      rw [integral_const_mul, smul_eq_mul]
      congr 1
      exact (integral_sub
        (integrable_fderiv_apply_of_integrable (hψ n).1 (hψ n).2
          (hc₁.measurable_velocity.comp measurable_prodMk_left) (h1i hmem).2)
        (integrable_fderiv_apply_of_integrable (hψ n).1 (hψ n).2
          (hc₂.measurable_velocity.comp measurable_prodMk_left) (h2i hmem).2)).symm
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae_zero] with t ht hmem
    exact sub_eq_zero.1 (ht hmem)
  filter_upwards [ae_all_iff.2 hψ_ae, hc₁.ae_isFiniteMeasure_and_integrable,
    hc₂.ae_isFiniteMeasure_and_integrable] with t ht ⟨_, hv1i⟩ ⟨_, hv2i⟩ φ hφ hφc
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε ↦ ?_))
  rw [zero_add]
  set B₁ : ℝ := ∫ x, ‖v₁ t x‖ ∂(μ t)
  set B₂ : ℝ := ∫ x, ‖v₂ t x‖ ∂(μ t)
  have hB₁ : 0 ≤ B₁ := integral_nonneg fun _ ↦ norm_nonneg _
  have hB₂ : 0 ≤ B₂ := integral_nonneg fun _ ↦ norm_nonneg _
  set δ : ℝ := ε / (B₁ + B₂ + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨n, hn⟩ := hdense φ hφ hφc δ hδ
  have herr (u : E → E) (hum : Measurable u) (hu : Integrable u (μ t)) :
      |∫ x, fderiv ℝ (ψ n) x (u x) ∂(μ t) - ∫ x, fderiv ℝ φ x (u x) ∂(μ t)| ≤
        δ * ∫ x, ‖u x‖ ∂(μ t) := by
    rw [← integral_sub (integrable_fderiv_apply_of_integrable (hψ n).1 (hψ n).2 hum hu)
        (integrable_fderiv_apply_of_integrable hφ hφc hum hu), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hu.norm.const_mul δ) (ae_of_all _ fun x ↦ ?_)).trans_eq
      (integral_const_mul δ _)
    simpa only [Real.norm_eq_abs, sub_apply] using
      (fderiv ℝ (ψ n) x - fderiv ℝ φ x).le_of_opNorm_le_of_le (hn x) le_rfl
  have h1 := herr (v₁ t) (hc₁.measurable_velocity.comp measurable_prodMk_left) hv1i
  have h2 := herr (v₂ t) (hc₂.measurable_velocity.comp measurable_prodMk_left) hv2i
  calc |∫ x, fderiv ℝ φ x (v₁ t x) ∂(μ t) - ∫ x, fderiv ℝ φ x (v₂ t x) ∂(μ t)|
      ≤ |∫ x, fderiv ℝ φ x (v₁ t x) ∂(μ t) - ∫ x, fderiv ℝ (ψ n) x (v₁ t x) ∂(μ t)| +
          |∫ x, fderiv ℝ (ψ n) x (v₁ t x) ∂(μ t) - ∫ x, fderiv ℝ φ x (v₂ t x) ∂(μ t)| :=
        abs_sub_le _ _ _
    _ = |∫ x, fderiv ℝ (ψ n) x (v₁ t x) ∂(μ t) - ∫ x, fderiv ℝ φ x (v₁ t x) ∂(μ t)| +
          |∫ x, fderiv ℝ (ψ n) x (v₂ t x) ∂(μ t) - ∫ x, fderiv ℝ φ x (v₂ t x) ∂(μ t)| := by
        rw [abs_sub_comm (∫ x, fderiv ℝ φ x (v₁ t x) ∂(μ t)), ht n]
    _ ≤ δ * B₁ + δ * B₂ := add_le_add h1 h2
    _ = ε * ((B₁ + B₂) / (B₁ + B₂ + 1)) := by dsimp only [δ]; field_simp
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (div_le_one_of_le₀ (by linarith) (by positivity)) hε.le
    _ = ε := mul_one ε

end DivergenceEquality

end MeasureTheory
