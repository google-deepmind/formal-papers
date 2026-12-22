/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.MeasureTheory.Function.MetricDerivative.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Brenier
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Endpoint
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.TangentSpace

import PaperLib.MeasureTheory.OptimalTransport.FirstOrderExpansion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# First-Order Displacement Differentiability along Continuity-Equation Curves

This module establishes the first-order metric and displacement differentiability characterization
for absolutely continuous curves in the quadratic Wasserstein space `TauCeti.WassersteinSpace 2 E`
over a finite-dimensional real inner product space `E`, corresponding to Ambrosio–Gigli–Savaré
(2008), Proposition 8.4.6.

Along an absolutely continuous curve `μ : ℝ → TauCeti.WassersteinSpace 2 E` solving the continuity
equation with velocity field `v : ℝ → E → E` on `(a, b)` such that `‖v t‖_{L²(μ t)} ≤ |μ'|(t)` and
`v t ∈ Tan_{μ t} P₂(E)` almost everywhere:

1. **Speed equality (`MeasureTheory.ae_eLpNorm_eq_metricDerivative_of_isContinuityEquation`)**:
   `‖v t‖_{L²(μ t)} = |μ'|(t)` for almost every `t ∈ (a, b)`.
2. **Uniform optimal-coupling residual convergence
   (`MeasureTheory.ae_tendsto_integral_sub_smul_of_isOptimalCoupling`,
   `MeasureTheory.ae_tendsto_integral_sub_smul_sq_of_isOptimalCoupling`,
   `MeasureTheory.ae_tendsto_lintegral_sub_smul_of_isOptimalCoupling`)**: for almost every
   `t ∈ (a, b)`, as `h → 0` (`h ≠ 0`),
   `∫ ‖h⁻¹ • (y - x) - v t x‖² dπ → 0` uniformly over all quadratic optimal couplings `π` of
   `μ t` and `μ (t + h)`.
3. **First-order Wasserstein pushforward expansion
   (`MeasureTheory.ae_tendsto_dist_wassersteinPushforwardLinear_div`,
   `MeasureTheory.ae_tendsto_dist_pushforward_div`)**: for almost every `t ∈ (a, b)`,
   `dist (μ (t + h)) ((id + h • v t)_# (μ t)) / |h| → 0` as `h → 0` (`h ≠ 0`).
4. **Brenier optimal transport map `L²` derivative
   (`MeasureTheory.ae_tendsto_integral_brenier_sub_div`,
   `MeasureTheory.ae_tendsto_eLpNorm_brenier_sub_div`,
   `MeasureTheory.ae_tendsto_eLpNorm_brenier_edist_sq_sub_div`,
   `MeasureTheory.ae_exists_brenier_tendsto_eLpNorm_sub_div`)**: for any family of Kantorovich
   optimal transport maps `T h` from `μ t` to `μ (t + h)`, `‖h⁻¹ • (T h - id) - v t‖_{L²(μ t)} → 0`
   as `h → 0` (`h ≠ 0`), with existence and uniqueness supplied by Brenier's theorem when `μ t` is
   absolutely continuous with respect to an additive Haar measure.
5. **Open-domain formulations**: local versions for any open set `I : Set ℝ` on which `μ` and `v`
   satisfy the hypotheses on every compact subinterval `[a, b] ⊆ I`.

## Main declarations

* `MeasureTheory.isOptimalCoupling_edist_sq_iff`
* `MeasureTheory.wassersteinPushforwardLinear`, `MeasureTheory.coe_wassersteinPushforwardLinear`,
  `MeasureTheory.toProbabilityMeasure_wassersteinPushforwardLinear`,
  `MeasureTheory.wassersteinPushforwardLinear_zero`
* `MeasureTheory.tangentPushforward`, `MeasureTheory.tangentPushforward_def`,
  `MeasureTheory.tangentPushforward_of_memLp`, `MeasureTheory.coe_tangentPushforward_of_memLp`,
  `MeasureTheory.tangentPushforward_of_not_memLp`, `MeasureTheory.tangentPushforward_zero`
* `MeasureTheory.ae_eLpNorm_eq_metricDerivative_of_isContinuityEquation`
* `MeasureTheory.ae_tendsto_integral_sub_smul_of_isOptimalCoupling`,
  `MeasureTheory.ae_tendsto_integral_sub_smul_sq_of_isOptimalCoupling`,
  `MeasureTheory.ae_tendsto_lintegral_sub_smul_of_isOptimalCoupling`
* `MeasureTheory.ae_tendsto_dist_wassersteinPushforwardLinear_div`,
  `MeasureTheory.ae_tendsto_dist_pushforward_div`
* `MeasureTheory.ae_tendsto_integral_brenier_sub_div`,
  `MeasureTheory.ae_tendsto_eLpNorm_brenier_sub_div`,
  `MeasureTheory.ae_tendsto_eLpNorm_brenier_edist_sq_sub_div`,
  `MeasureTheory.ae_exists_brenier_tendsto_eLpNorm_sub_div`
* `MeasureTheory.ae_tendsto_integral_sub_smul_of_isOptimalCoupling_of_isOpen`,
  `MeasureTheory.ae_tendsto_dist_pushforward_div_of_isOpen`,
  `MeasureTheory.ae_tendsto_eLpNorm_brenier_sub_div_of_isOpen`

## References

* Nicholas Karris, Evangelos A. Nikitopoulos, Ioannis G. Kevrekidis, Seungjoon Lee, Alexander
  Cloninger, *Using Linearized Optimal Transport to Predict the Evolution of Stochastic Particle
  Systems*, arXiv:2408.01857 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Interval Gradient RealInnerProductSpace

namespace MeasureTheory

/-! ### Optimal coupling quadratic cost equivalence -/

/-- Equivalence between optimality for the squared-distance cost `edist x y ^ 2` and optimality for
the normalized quadratic Brenier cost `‖x - y‖ ^ 2 / 2`. -/
theorem isOptimalCoupling_edist_sq_iff {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ ν : Measure E} {π : Measure (E × E)} :
    TauCeti.IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) π μ ν ↔
      TauCeti.IsOptimalCoupling (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) π μ ν :=
  ⟨TauCeti.isOptimalCoupling_norm_sub_sq_div_two_of_edist_rpow_two,
    TauCeti.isOptimalCoupling_edist_rpow_two_of_norm_sub_sq_div_two⟩

/-! ### Linearized tangent pushforward in `WassersteinSpace 2 E` -/

section Pushforward

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- Pushforward of `μ ∈ P₂(E)` along the linearized flow map `x ↦ x + h • w x`, given
`w ∈ L²(μ; E)`. -/
def wassersteinPushforwardLinear (μ : TauCeti.WassersteinSpace 2 E) (w : E → E)
    (hw : MemLp w 2 ((μ : ProbabilityMeasure E) : Measure E)) (h : ℝ) :
    TauCeti.WassersteinSpace 2 E :=
  (TauCeti.exists_coe_eq_map_of_memLp
    ((μ.hasFiniteMoment.memLp_id).add (hw.const_smul h))).choose

/-- The underlying Borel measure of `MeasureTheory.wassersteinPushforwardLinear` is the pushforward
along `x ↦ x + h • w x`. -/
@[simp]
theorem coe_wassersteinPushforwardLinear (μ : TauCeti.WassersteinSpace 2 E) (w : E → E)
    (hw : MemLp w 2 ((μ : ProbabilityMeasure E) : Measure E)) (h : ℝ) :
    ((wassersteinPushforwardLinear μ w hw h : ProbabilityMeasure E) : Measure E) =
      ((μ : ProbabilityMeasure E) : Measure E).map (fun x ↦ x + h • w x) :=
  (TauCeti.exists_coe_eq_map_of_memLp
    ((μ.hasFiniteMoment.memLp_id).add (hw.const_smul h))).choose_spec

/-- The underlying probability measure of `MeasureTheory.wassersteinPushforwardLinear` is the
pushforward of `(μ : ProbabilityMeasure E)` along `x ↦ x + h • w x`. -/
theorem toProbabilityMeasure_wassersteinPushforwardLinear (μ : TauCeti.WassersteinSpace 2 E)
    (w : E → E) (hw : MemLp w 2 ((μ : ProbabilityMeasure E) : Measure E)) (h : ℝ) :
    (wassersteinPushforwardLinear μ w hw h : ProbabilityMeasure E) =
      (μ : ProbabilityMeasure E).map (fun x ↦ x + h • w x) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_wassersteinPushforwardLinear, ProbabilityMeasure.toMeasure_map]

/-- Pushing `μ` forward along `x ↦ x + 0 • w x` leaves `μ` unchanged. -/
@[simp]
theorem wassersteinPushforwardLinear_zero (μ : TauCeti.WassersteinSpace 2 E) (w : E → E)
    (hw : MemLp w 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    wassersteinPushforwardLinear μ w hw 0 = μ := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  simp [coe_wassersteinPushforwardLinear]

/-- Totalized linearized pushforward `(id + h • w)_# μ` in `P₂(E)`, defaulting to `μ` when
`w ∉ L²(μ; E)`. -/
def tangentPushforward (μ : TauCeti.WassersteinSpace 2 E) (w : E → E) (h : ℝ) :
    TauCeti.WassersteinSpace 2 E :=
  have := Classical.propDecidable (MemLp w 2 ((μ : ProbabilityMeasure E) : Measure E))
  if hw : MemLp w 2 ((μ : ProbabilityMeasure E) : Measure E) then
    wassersteinPushforwardLinear μ w hw h
  else μ

/-- Definitional unfolding of `MeasureTheory.tangentPushforward`. -/
theorem tangentPushforward_def (μ : TauCeti.WassersteinSpace 2 E) (w : E → E) (h : ℝ) :
    tangentPushforward μ w h =
      (have := Classical.propDecidable (MemLp w 2 ((μ : ProbabilityMeasure E) : Measure E))
       if hw : MemLp w 2 ((μ : ProbabilityMeasure E) : Measure E) then
         wassersteinPushforwardLinear μ w hw h
       else μ) := by
  rfl

/-- When `w ∈ L²(μ; E)`, `MeasureTheory.tangentPushforward` agrees with
`MeasureTheory.wassersteinPushforwardLinear`. -/
theorem tangentPushforward_of_memLp (μ : TauCeti.WassersteinSpace 2 E) (w : E → E)
    (hw : MemLp w 2 ((μ : ProbabilityMeasure E) : Measure E)) (h : ℝ) :
    tangentPushforward μ w h = wassersteinPushforwardLinear μ w hw h := by
  rw [tangentPushforward_def]
  dsimp only
  split_ifs
  rfl

/-- When `w ∈ L²(μ; E)`, the underlying measure of `MeasureTheory.tangentPushforward μ w h` is the
pushforward of `μ` along `x ↦ x + h • w x`. -/
@[simp]
theorem coe_tangentPushforward_of_memLp (μ : TauCeti.WassersteinSpace 2 E) (w : E → E)
    (hw : MemLp w 2 ((μ : ProbabilityMeasure E) : Measure E)) (h : ℝ) :
    ((tangentPushforward μ w h : ProbabilityMeasure E) : Measure E) =
      ((μ : ProbabilityMeasure E) : Measure E).map (fun x ↦ x + h • w x) := by
  rw [tangentPushforward_of_memLp μ w hw h, coe_wassersteinPushforwardLinear]

/-- When `w ∉ L²(μ; E)`, `MeasureTheory.tangentPushforward μ w h` defaults to `μ`. -/
@[simp]
theorem tangentPushforward_of_not_memLp (μ : TauCeti.WassersteinSpace 2 E) (w : E → E)
    (hw : ¬MemLp w 2 ((μ : ProbabilityMeasure E) : Measure E)) (h : ℝ) :
    tangentPushforward μ w h = μ := by
  rw [tangentPushforward_def]
  dsimp only
  split_ifs
  rfl

/-- At `h = 0`, `MeasureTheory.tangentPushforward μ w 0 = μ` without integrability hypotheses on
`w`. -/
@[simp]
theorem tangentPushforward_zero (μ : TauCeti.WassersteinSpace 2 E) (w : E → E) :
    tangentPushforward μ w 0 = μ := by
  classical
  by_cases hw : MemLp w 2 ((μ : ProbabilityMeasure E) : Measure E)
  · rw [tangentPushforward_of_memLp μ w hw 0, wassersteinPushforwardLinear_zero]
  · exact tangentPushforward_of_not_memLp μ w hw 0

end Pushforward

/-! ### Speed equality and optimal-coupling residual convergence -/

section Core

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Speed equality along minimal-velocity continuity-equation curves.** If `μ` is absolutely
continuous on `[a, b]` and solves the continuity equation on `(a, b)` with velocity `v` satisfying
`‖v t‖_{L²(μ t)} ≤ |μ'|(t)` almost everywhere, then `‖v t‖_{L²(μ t)} = |μ'|(t)` for almost every
`t ∈ (a, b)`. -/
theorem ae_eLpNorm_eq_metricDerivative_of_isContinuityEquation
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E} {a b : ℝ}
    (hμ : AbsolutelyContinuousOnInterval μ a b)
    (hc : TauCeti.IsContinuityEquation
      (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b)
    (hspeed : ∀ᵐ t ∂volume.restrict (Ioo a b),
      eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤ TauCeti.metricDerivative μ t) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) =
        TauCeti.metricDerivative μ t := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba]
  have hmd_lt : ∫⁻ r in Ioo a b, TauCeti.metricDerivative μ r < ∞ := by
    have hlt := hμ.lintegral_metricDerivative_lt_top
    rwa [uIoc_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hlt
  have hv_fin : ∫⁻ r in Ioo a b,
      eLpNorm (v r) 2 ((μ r : ProbabilityMeasure E) : Measure E) ≠ ∞ :=
    ((lintegral_mono_ae hspeed).trans_lt hmd_lt).ne
  have hlow := ae_metricDerivative_le_eLpNorm_of_isContinuityEquation hμ.continuousOn' hc hv_fin
  filter_upwards [hspeed, hlow] with t h1 h2
  exact le_antisymm h1 h2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A vector field in `L²(μ; E)` has square-integrable squared norm. -/
private lemma memLp_integrable_sq_norm {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → E} (hf : MemLp f 2 ν) : Integrable (fun x ↦ ‖f x‖ ^ 2) ν :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf

/-- A smooth compactly supported gradient approximation in `TauCeti.wassersteinTangentSpace` can be
taken as a single test function `φ ∈ C_c^∞(E)`, because gradients of `C_c^∞(E)` functions form a
linear subspace. -/
private lemma exists_contDiff_hasCompactSupport_norm_sub_lt
    {μ : Measure E} [IsFiniteMeasure μ] {v : E → E} (hv : MemLp v 2 μ)
    (htan : hv.toLp v ∈ TauCeti.wassersteinTangentSpace μ) {η : ℝ} (hη : 0 < η) :
    ∃ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      ∃ hφ_mem : MemLp (∇ φ) 2 μ, ‖hv.toLp v - hφ_mem.toLp (∇ φ)‖ < η := by
  let S : Set (Lp E 2 μ) :=
    {f : Lp E 2 μ | ∃ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ f =ᵐ[μ] ∇ φ}
  let K : Submodule ℝ (Lp E 2 μ) := (Submodule.span ℝ S).topologicalClosure
  have hK_le : TauCeti.wassersteinTangentSpace μ ≤ K :=
    (TauCeti.wassersteinTangentSpace_le_iff (Submodule.isClosed_topologicalClosure _)).2
      fun φ hφ hφc f hf ↦ Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, hφ, hφc, hf⟩)
  have hS_span : ∀ g ∈ Submodule.span ℝ S, g ∈ S := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg => exact hg
    | zero =>
      refine ⟨0, contDiff_const, HasCompactSupport.zero, ?_⟩
      filter_upwards [Lp.coeFn_zero E 2 μ] with x hx
      simpa [gradient] using hx
    | add g₁ g₂ _ _ h₁ h₂ =>
      obtain ⟨φ₁, hφ₁, hφc₁, hg₁⟩ := h₁
      obtain ⟨φ₂, hφ₂, hφc₂, hg₂⟩ := h₂
      refine ⟨φ₁ + φ₂, hφ₁.add hφ₂, hφc₁.add hφc₂, ?_⟩
      filter_upwards [Lp.coeFn_add g₁ g₂, hg₁, hg₂] with x hx h1 h2
      rw [hx, Pi.add_apply, h1, h2]
      have hd₁ : DifferentiableAt ℝ φ₁ x := (hφ₁.of_le (by simp)).differentiable one_ne_zero x
      have hd₂ : DifferentiableAt ℝ φ₂ x := (hφ₂.of_le (by simp)).differentiable one_ne_zero x
      simp_rw [gradient, fderiv_add hd₁ hd₂, map_add]
    | smul c g _ h =>
      obtain ⟨φ, hφ, hφc, hg⟩ := h
      refine ⟨c • φ, contDiff_const.smul hφ, hφc.smul_left, ?_⟩
      filter_upwards [Lp.coeFn_smul c g, hg] with x hx h1
      rw [hx, Pi.smul_apply, h1]
      have hd : DifferentiableAt ℝ φ x := (hφ.of_le (by simp)).differentiable one_ne_zero x
      simp_rw [gradient, fderiv_const_smul hd c, map_smul]
  have hcl : hv.toLp v ∈ closure (Submodule.span ℝ S : Set (Lp E 2 μ)) := hK_le htan
  obtain ⟨g, hg_span, hdist⟩ := Metric.mem_closure_iff.1 hcl η hη
  obtain ⟨φ, hφ, hφc, hgφ⟩ := hS_span g hg_span
  have hφ_mem : MemLp (∇ φ) 2 μ := hφc.memLp_gradient (hφ.of_le (by simp))
  have hg_eq : g = hφ_mem.toLp (∇ φ) := by
    apply Lp.ext
    exact hgφ.trans hφ_mem.coeFn_toLp.symm
  refine ⟨φ, hφ, hφc, hφ_mem, ?_⟩
  rw [← hg_eq, ← dist_eq_norm]
  exact hdist

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The squared `L²(μ)` norm of an `Lp E 2 μ` function equals the integral of its pointwise norm
squared. -/
private lemma norm_sq_eq_integral_sq {μ : Measure E} (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- For a continuous compactly supported function bounded in norm by `δ` everywhere, its `L²(μ)`
class against a probability measure has norm at most `δ`. -/
private lemma norm_toLp_le_of_norm_le {μ : Measure E} [IsProbabilityMeasure μ]
    {f : E → E} (hf : MemLp f 2 μ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ x, ‖f x‖ ≤ δ) :
    ‖hf.toLp f‖ ≤ δ := by
  have hsq : ‖hf.toLp f‖ ^ 2 ≤ δ ^ 2 := by
    rw [norm_sq_eq_integral_sq]
    have hle : ∫ x, ‖(hf.toLp f : E → E) x‖ ^ 2 ∂μ ≤ ∫ _ : E, δ ^ 2 ∂μ := by
      refine integral_mono_ae (memLp_integrable_sq_norm (Lp.memLp _)) (integrable_const _) ?_
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx]
      exact pow_le_pow_left₀ (norm_nonneg _) (hδ x) 2
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using hle
  nlinarith [norm_nonneg (hf.toLp f)]

/-- Along a continuity-equation solution, for every `φ ∈ C_c^∞(E)`, the spatial integral
`s ↦ ∫ x, fderiv ℝ φ x (v s x) ∂(μ s)` has derivative-of-primitive equal to its value at almost
every time `t ∈ (a, b)`, and its integral from `t` to `t + h` equals
`∫ φ d(μ (t + h)) - ∫ φ d(μ t)`. -/
private lemma ae_tendsto_fderiv_integral_and_sub_eq
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E} {a b : ℝ} (hab : a < b)
    (hμ : AbsolutelyContinuousOnInterval μ a b)
    (hc : TauCeti.IsContinuityEquation
      (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b)
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    (∀ s ∈ Icc a b, ∀ t' ∈ Icc a b,
      ∫ r in s..t', ∫ x, fderiv ℝ φ x (v r x) ∂((μ r : ProbabilityMeasure E) : Measure E) =
        ∫ x, φ x ∂((μ t' : ProbabilityMeasure E) : Measure E) -
          ∫ x, φ x ∂((μ s : ProbabilityMeasure E) : Measure E)) ∧
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      Tendsto (fun h ↦ h⁻¹ *
          ∫ r in t..(t + h),
            ∫ x, fderiv ℝ φ x (v r x) ∂((μ r : ProbabilityMeasure E) : Measure E))
        (𝓝[≠] 0) (𝓝 (∫ x, fderiv ℝ φ x (v t x) ∂((μ t : ProbabilityMeasure E) : Measure E))) := by
  let ν : ℝ → FiniteMeasure E := fun t ↦ (μ t : ProbabilityMeasure E).toFiniteMeasure
  have hν_coe (t : ℝ) : (ν t : Measure E) = ((μ t : ProbabilityMeasure E) : Measure E) :=
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure _
  have hν_cont : ContinuousOn ν (Icc a b) :=
    (ProbabilityMeasure.toFiniteMeasure_continuous.comp
      TauCeti.WassersteinSpace.continuous_toProbabilityMeasure).comp_continuousOn
      (hμ.continuousOn'.mono (uIcc_of_le hab.le ▸ subset_rfl))
  let u : ℝ × E → ℝ := fun q ↦ φ q.2
  have hu : ContDiff ℝ 1 u := (hφ.of_le (by simp)).comp contDiff_snd
  obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have huM (q : ℝ × E) : ‖u q‖ ≤ M := hM q.2
  obtain ⟨M', hM'⟩ :=
    ((hφ.of_le (by simp)).continuous_fderiv one_ne_zero).bounded_above_of_compact_support
      (hφc.fderiv ℝ)
  have hfderiv_u (r : ℝ) (x : E) :
      fderiv ℝ u (r, x) = (fderiv ℝ φ x).comp (ContinuousLinearMap.snd ℝ ℝ E) := by
    have hd : HasFDerivAt u ((fderiv ℝ φ x).comp (ContinuousLinearMap.snd ℝ ℝ E)) (r, x) :=
      ((hφ.differentiable (by simp) x).hasFDerivAt).comp (r, x)
        (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt
    exact hd.fderiv
  have hDu (q : ℝ × E) : ‖fderiv ℝ u q‖ ≤ M' := by
    rw [hfderiv_u q.1 q.2]
    refine ((fderiv ℝ φ q.2).opNorm_comp_le (ContinuousLinearMap.snd ℝ ℝ E)).trans ?_
    have h1 : ‖ContinuousLinearMap.snd ℝ ℝ E‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by simp [Prod.norm_def]
    simpa only [mul_one] using
      (mul_le_mul (hM' q.2) h1 (norm_nonneg _) ((norm_nonneg _).trans (hM' q.2))).trans_eq
        (mul_one _)
  have hc_ν : TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v a b := by
    simpa only [hν_coe] using hc
  have hint_eq (r : ℝ) (x : E) : fderiv ℝ u (r, x) (1, v r x) = fderiv ℝ φ x (v r x) := by
    rw [hfderiv_u]
    rfl
  refine ⟨fun s hs t' ht' ↦ ?_, ?_⟩
  · have heq := hc_ν.intervalIntegral_integral_fderiv_eq_sub hν_cont hu huM hDu hs ht'
    simpa only [hν_coe, hint_eq, u] using heq
  · have hg_intOn : IntegrableOn
        (fun r ↦ ∫ x, fderiv ℝ φ x (v r x) ∂((μ r : ProbabilityMeasure E) : Measure E))
        (Ioo a b) := by
      simpa only [hν_coe, hint_eq] using hc_ν.integrableOn_integral_fderiv_of_norm_fderiv_le hDu
    have hg_int : IntervalIntegrable
        (fun r ↦ ∫ x, fderiv ℝ φ x (v r x) ∂((μ r : ProbabilityMeasure E) : Measure E))
        volume a b := by
      rw [intervalIntegrable_iff, uIoc_of_le hab.le]
      exact hg_intOn.congr_set_ae Ioo_ae_eq_Ioc.symm
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hg_int.ae_hasDerivAt_integral] with t ht hmem
    have htab : t ∈ uIcc a b := uIcc_of_le hab.le ▸ Ioo_subset_Icc_self hmem
    have hderiv := ht htab t htab
    have hslope : Tendsto
        (fun s ↦ (s - t)⁻¹ •
          ((∫ r in t..s,
              ∫ x, fderiv ℝ φ x (v r x) ∂((μ r : ProbabilityMeasure E) : Measure E)) -
            (∫ r in t..t,
              ∫ x, fderiv ℝ φ x (v r x) ∂((μ r : ProbabilityMeasure E) : Measure E))))
        (𝓝[≠] t)
        (𝓝 (∫ x, fderiv ℝ φ x (v t x) ∂((μ t : ProbabilityMeasure E) : Measure E))) :=
      HasDerivAtFilter.tendsto_slope hderiv
    have hadd_t : Tendsto (fun h : ℝ ↦ t + h) (𝓝[≠] 0) (𝓝[≠] t) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hcont : ContinuousAt (fun h : ℝ ↦ t + h) 0 :=
          (continuous_const.add continuous_id).continuousAt
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
        simpa using hh
    refine (hslope.comp hadd_t).congr fun h ↦ ?_
    simp [intervalIntegral.integral_same, smul_eq_mul]

/-- Pointwise convergence of the metric difference quotients to
`(TauCeti.metricDerivative μ t).toReal` at a point `t` of differentiability with finite metric
derivative. -/
private lemma tendsto_dist_div_abs_of_metricDerivative
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {t : ℝ}
    (hmd_t : Tendsto (fun s ↦ edist (μ s) (μ t) / edist s t) (𝓝[≠] t)
      (𝓝 (TauCeti.metricDerivative μ t)))
    (hmd_fin : TauCeti.metricDerivative μ t < ∞) :
    Tendsto (fun h : ℝ ↦ dist (μ t) (μ (t + h)) / |h|) (𝓝[≠] 0)
      (𝓝 (TauCeti.metricDerivative μ t).toReal) := by
  have hadd_t : Tendsto (fun h : ℝ ↦ t + h) (𝓝[≠] 0) (𝓝[≠] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun h : ℝ ↦ t + h) 0 :=
        (continuous_const.add continuous_id).continuousAt
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      simpa using hh
  have h1 : Tendsto (fun h : ℝ ↦ edist (μ (t + h)) (μ t) / edist (t + h) t) (𝓝[≠] 0)
      (𝓝 (TauCeti.metricDerivative μ t)) :=
    hmd_t.comp hadd_t
  have h2 := (ENNReal.continuousAt_toReal hmd_fin.ne).tendsto.comp h1
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  simp only [Function.comp_apply, dist_comm (μ t) (μ (t + h))]
  rw [edist_dist (μ (t + h)) (μ t), edist_dist (t + h) t, Real.dist_eq, add_sub_cancel_left,
    ← ENNReal.ofReal_div_of_pos (abs_pos.2 hh), ENNReal.toReal_ofReal (by positivity)]

/-- Taylor-remainder bound on the cross-term discrepancy between the optimal-coupling
displacement integral `2 ∫ ⟪h⁻¹ (y - x), ∇φ(x)⟫ dπ` and the continuity-equation difference
quotient `2 h⁻¹ (∫ φ dμ₂ - ∫ φ dμ₁)`. -/
private lemma cross_term_sub_le_of_isOptimalCoupling
    {μ₁ μ₂ : TauCeti.WassersteinSpace 2 E} {v_t : E → E} {π : Measure (E × E)}
    (hπ : TauCeti.IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) π
      ((μ₁ : ProbabilityMeasure E) : Measure E) ((μ₂ : ProbabilityMeasure E) : Measure E))
    {φ : E → ℝ} (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cs : HasCompactSupport φ)
    {C : ℝ} (hCtaylor : ∀ x y : E, |φ y - φ x - fderiv ℝ φ x (y - x)| ≤ C * ‖y - x‖ ^ 2)
    {h I_cont : ℝ} (hh0 : 0 < |h|)
    (hsub_eq : I_cont = ∫ x, φ x ∂((μ₂ : ProbabilityMeasure E) : Measure E) -
      ∫ x, φ x ∂((μ₁ : ProbabilityMeasure E) : Measure E)) :
    |2 * ∫ z : E × E, ⟪h⁻¹ • (z.2 - z.1), ∇ φ z.1⟫ ∂π -
      2 * ∫ x, ⟪v_t x, ∇ φ x⟫ ∂((μ₁ : ProbabilityMeasure E) : Measure E)| ≤
      |2 * (h⁻¹ * I_cont) -
        2 * ∫ x, fderiv ℝ φ x (v_t x) ∂((μ₁ : ProbabilityMeasure E) : Measure E)| +
      2 * C * |h| * (dist μ₁ μ₂ / |h|) ^ 2 := by
  let μ₁m : Measure E := ((μ₁ : ProbabilityMeasure E) : Measure E)
  have _ : IsProbabilityMeasure π := hπ.toIsCoupling.isProbabilityMeasure
  have hdisp_mem : MemLp (fun z : E × E ↦ z.2 - z.1) 2 π :=
    TauCeti.memLp_sub_of_hasFiniteMoment (hπ.fst_eq ▸ μ₁.hasFiniteMoment)
      (hπ.snd_eq ▸ μ₂.hasFiniteMoment)
  have hφ_mem : MemLp (∇ φ) 2 μ₁m := hφ_cs.memLp_gradient (hφ_cd.of_le (by simp))
  have hgrad_mem : MemLp (fun z : E × E ↦ ∇ φ z.1) 2 π :=
    hφ_mem.comp_measurePreserving hπ.toIsCoupling.measurePreserving_fst
  have h_inner_eq (z : E × E) :
      ⟪h⁻¹ • (z.2 - z.1), ∇ φ z.1⟫ = h⁻¹ * fderiv ℝ φ z.1 (z.2 - z.1) := by
    rw [real_inner_comm, real_inner_smul_right, gradient, InnerProductSpace.toDual_symm_apply]
  have h_fderiv_eq (x : E) : ⟪v_t x, ∇ φ x⟫ = fderiv ℝ φ x (v_t x) := by
    rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
  simp_rw [h_inner_eq, h_fderiv_eq, integral_const_mul]
  obtain ⟨Mφ, hMφ⟩ := hφ_cd.continuous.bounded_above_of_compact_support hφ_cs
  have hφ_int1 : Integrable (fun z : E × E ↦ φ z.1) π :=
    Integrable.of_bound (hφ_cd.continuous.comp continuous_fst).aestronglyMeasurable Mφ
      (ae_of_all _ fun z ↦ hMφ z.1)
  have hφ_int2 : Integrable (fun z : E × E ↦ φ z.2) π :=
    Integrable.of_bound (hφ_cd.continuous.comp continuous_snd).aestronglyMeasurable Mφ
      (ae_of_all _ fun z ↦ hMφ z.2)
  have hfd_int : Integrable (fun z : E × E ↦ fderiv ℝ φ z.1 (z.2 - z.1)) π := by
    have heq : (fun z : E × E ↦ fderiv ℝ φ z.1 (z.2 - z.1)) =
        fun z ↦ ⟪∇ φ z.1, z.2 - z.1⟫ := by
      ext z
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    rw [heq]
    refine (((memLp_integrable_sq_norm hgrad_mem).add
      (memLp_integrable_sq_norm hdisp_mem)).div_const 2).mono'
      (hgrad_mem.aestronglyMeasurable.inner hdisp_mem.aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    change |⟪∇ φ z.1, z.2 - z.1⟫| ≤ (‖∇ φ z.1‖ ^ 2 + ‖z.2 - z.1‖ ^ 2) / 2
    nlinarith [abs_real_inner_le_norm (∇ φ z.1) (z.2 - z.1), sq_nonneg (‖∇ φ z.1‖ - ‖z.2 - z.1‖)]
  have hsub_int : ∫ z : E × E, (φ z.2 - φ z.1) ∂π = I_cont := by
    rw [integral_sub hφ_int2 hφ_int1,
      hπ.toIsCoupling.integral_comp_snd hφ_cd.continuous.aestronglyMeasurable,
      hπ.toIsCoupling.integral_comp_fst hφ_cd.continuous.aestronglyMeasurable, hsub_eq]
  have hrem_int :
      |∫ z : E × E, fderiv ℝ φ z.1 (z.2 - z.1) ∂π - I_cont| ≤ C * dist μ₁ μ₂ ^ 2 := by
    have hφ_sub_int : Integrable (fun z : E × E ↦ φ z.2 - φ z.1) π := hφ_int2.sub hφ_int1
    rw [← hsub_int, ← integral_sub hfd_int hφ_sub_int]
    have hle_pt (z : E × E) :
        ‖fderiv ℝ φ z.1 (z.2 - z.1) - (φ z.2 - φ z.1)‖ ≤ C * ‖z.1 - z.2‖ ^ 2 := by
      rw [Real.norm_eq_abs, abs_sub_comm, norm_sub_rev z.1 z.2]
      exact hCtaylor z.1 z.2
    have hsq_π : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) π :=
      TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment
        (hπ.fst_eq ▸ μ₁.hasFiniteMoment) (hπ.snd_eq ▸ μ₂.hasFiniteMoment)
    calc |∫ z : E × E, (fderiv ℝ φ z.1 (z.2 - z.1) - (φ z.2 - φ z.1)) ∂π|
        ≤ ∫ z : E × E, ‖fderiv ℝ φ z.1 (z.2 - z.1) - (φ z.2 - φ z.1)‖ ∂π :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ z : E × E, C * ‖z.1 - z.2‖ ^ 2 ∂π :=
          integral_mono (hfd_int.sub hφ_sub_int).norm (hsq_π.const_mul C) hle_pt
      _ = C * dist μ₁ μ₂ ^ 2 := by
          rw [integral_const_mul, ← TauCeti.WassersteinSpace.dist_sq_eq_integral hπ]
  set I_fd := ∫ z : E × E, fderiv ℝ φ z.1 (z.2 - z.1) ∂π
  set I_vt := ∫ x, fderiv ℝ φ x (v_t x) ∂μ₁m
  have hsplit : 2 * (h⁻¹ * I_fd) - 2 * I_vt =
      (2 * (h⁻¹ * I_cont) - 2 * I_vt) + 2 * h⁻¹ * (I_fd - I_cont) := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_inv]
  calc 2 * |h|⁻¹ * |I_fd - I_cont|
      ≤ 2 * |h|⁻¹ * (C * dist μ₁ μ₂ ^ 2) := mul_le_mul_of_nonneg_left hrem_int (by positivity)
    _ = 2 * C * |h| * (dist μ₁ μ₂ / |h|) ^ 2 := by field_simp [hh0.ne']

/-- Pointwise optimal-coupling residual bound given a smooth compactly supported gradient
approximating `v_t` in `L²(μ₁)` and smallness of the metric, cross-term, and Taylor remainder
errors. -/
private lemma integral_sub_smul_le_of_close_gradient
    {μ₁ μ₂ : TauCeti.WassersteinSpace 2 E} {v_t : E → E}
    (hv : MemLp v_t 2 ((μ₁ : ProbabilityMeasure E) : Measure E))
    {π : Measure (E × E)}
    (hπ : TauCeti.IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) π
      ((μ₁ : ProbabilityMeasure E) : Measure E) ((μ₂ : ProbabilityMeasure E) : Measure E))
    {φ : E → ℝ} (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cs : HasCompactSupport φ)
    {C : ℝ} (hCtaylor : ∀ x y : E, |φ y - φ x - fderiv ℝ φ x (y - x)| ≤ C * ‖y - x‖ ^ 2)
    {h I_cont ε : ℝ} (hh0 : 0 < |h|)
    (hsub_eq : I_cont = ∫ x, φ x ∂((μ₂ : ProbabilityMeasure E) : Measure E) -
      ∫ x, φ x ∂((μ₁ : ProbabilityMeasure E) : Measure E))
    (hIdiff_lt : ∫ x, ‖v_t x - ∇ φ x‖ ^ 2 ∂((μ₁ : ProbabilityMeasure E) : Measure E) < ε / 4)
    (h1_lt : |(dist μ₁ μ₂ / |h|) ^ 2 -
        ∫ x, ‖v_t x‖ ^ 2 ∂((μ₁ : ProbabilityMeasure E) : Measure E)| <
      (ε / 4 - ∫ x, ‖v_t x - ∇ φ x‖ ^ 2 ∂((μ₁ : ProbabilityMeasure E) : Measure E)) / 3)
    (h2_lt : |2 * (h⁻¹ * I_cont) -
        2 * ∫ x, fderiv ℝ φ x (v_t x) ∂((μ₁ : ProbabilityMeasure E) : Measure E)| <
      (ε / 4 - ∫ x, ‖v_t x - ∇ φ x‖ ^ 2 ∂((μ₁ : ProbabilityMeasure E) : Measure E)) / 3)
    (h3_lt : 2 * C * |h| * (dist μ₁ μ₂ / |h|) ^ 2 <
      (ε / 4 - ∫ x, ‖v_t x - ∇ φ x‖ ^ 2 ∂((μ₁ : ProbabilityMeasure E) : Measure E)) / 3) :
    ∫ z : E × E, ‖h⁻¹ • (z.2 - z.1) - v_t z.1‖ ^ 2 ∂π ≤ ε := by
  let μ₁m : Measure E := ((μ₁ : ProbabilityMeasure E) : Measure E)
  set I_diff : ℝ := ∫ x, ‖v_t x - ∇ φ x‖ ^ 2 ∂μ₁m
  set gap : ℝ := ε / 4 - I_diff
  have _ : IsProbabilityMeasure π := hπ.toIsCoupling.isProbabilityMeasure
  have hdisp_mem : MemLp (fun z : E × E ↦ z.2 - z.1) 2 π :=
    TauCeti.memLp_sub_of_hasFiniteMoment (hπ.fst_eq ▸ μ₁.hasFiniteMoment)
      (hπ.snd_eq ▸ μ₂.hasFiniteMoment)
  have hφ_mem : MemLp (∇ φ) 2 μ₁m := hφ_cs.memLp_gradient (hφ_cd.of_le (by simp))
  have hgrad_mem : MemLp (fun z : E × E ↦ ∇ φ z.1) 2 π :=
    hφ_mem.comp_measurePreserving hπ.toIsCoupling.measurePreserving_fst
  have hv_mem_π : MemLp (fun z : E × E ↦ v_t z.1) 2 π :=
    hv.comp_measurePreserving hπ.toIsCoupling.measurePreserving_fst
  let A : E × E → E := fun z ↦ h⁻¹ • (z.2 - z.1)
  let B : E × E → E := fun z ↦ ∇ φ z.1
  let V : E × E → E := fun z ↦ v_t z.1
  have hA_mem : MemLp A 2 π := hdisp_mem.const_smul h⁻¹
  have hAV_mem : MemLp (fun z ↦ A z - V z) 2 π := hA_mem.sub hv_mem_π
  have hAB_mem : MemLp (fun z ↦ A z - B z) 2 π := hA_mem.sub hgrad_mem
  have hBV_mem : MemLp (fun z ↦ B z - V z) 2 π := hgrad_mem.sub hv_mem_π
  have htri : ∫ z, ‖A z - V z‖ ^ 2 ∂π ≤
      2 * ∫ z, ‖A z - B z‖ ^ 2 ∂π + 2 * ∫ z, ‖B z - V z‖ ^ 2 ∂π := by
    have hpt (z : E × E) : ‖A z - V z‖ ^ 2 ≤ 2 * ‖A z - B z‖ ^ 2 + 2 * ‖B z - V z‖ ^ 2 := by
      have hle : ‖A z - V z‖ ≤ ‖A z - B z‖ + ‖B z - V z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      nlinarith [sq_nonneg (‖A z - B z‖ - ‖B z - V z‖), norm_nonneg (A z - V z)]
    have hi1 : Integrable (fun z ↦ ‖A z - V z‖ ^ 2) π := memLp_integrable_sq_norm hAV_mem
    have hi2 : Integrable (fun z ↦ 2 * ‖A z - B z‖ ^ 2 + 2 * ‖B z - V z‖ ^ 2) π :=
      ((memLp_integrable_sq_norm hAB_mem).const_mul 2).add
        ((memLp_integrable_sq_norm hBV_mem).const_mul 2)
    refine (integral_mono hi1 hi2 hpt).trans_eq ?_
    rw [integral_add ((memLp_integrable_sq_norm hAB_mem).const_mul 2)
      ((memLp_integrable_sq_norm hBV_mem).const_mul 2), integral_const_mul, integral_const_mul]
  have hBV_eq : ∫ z, ‖B z - V z‖ ^ 2 ∂π = I_diff := by
    have hf : AEStronglyMeasurable (fun x ↦ ‖∇ φ x - v_t x‖ ^ 2) μ₁m :=
      (memLp_integrable_sq_norm (hφ_mem.sub hv)).aestronglyMeasurable
    calc ∫ z, ‖B z - V z‖ ^ 2 ∂π = ∫ x, ‖∇ φ x - v_t x‖ ^ 2 ∂μ₁m :=
          hπ.toIsCoupling.integral_comp_fst hf
      _ = I_diff := integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [norm_sub_rev])
  have hA_sq_int : Integrable (fun z ↦ ‖A z‖ ^ 2) π := memLp_integrable_sq_norm hA_mem
  have hB_sq_int : Integrable (fun z ↦ ‖B z‖ ^ 2) π := memLp_integrable_sq_norm hgrad_mem
  have hAB_inn_int : Integrable (fun z ↦ ⟪A z, B z⟫) π := by
    refine ((hA_sq_int.add hB_sq_int).div_const 2).mono'
      (hA_mem.aestronglyMeasurable.inner hgrad_mem.aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    change |⟪A z, B z⟫| ≤ (‖A z‖ ^ 2 + ‖B z‖ ^ 2) / 2
    nlinarith [abs_real_inner_le_norm (A z) (B z), sq_nonneg (‖A z‖ - ‖B z‖)]
  have hv_sq_int : Integrable (fun x ↦ ‖v_t x‖ ^ 2) μ₁m := memLp_integrable_sq_norm hv
  have hφ_sq_int : Integrable (fun x ↦ ‖∇ φ x‖ ^ 2) μ₁m := memLp_integrable_sq_norm hφ_mem
  have hvφ_inn_int : Integrable (fun x ↦ ⟪v_t x, ∇ φ x⟫) μ₁m := by
    refine ((hv_sq_int.add hφ_sq_int).div_const 2).mono'
      (hv.aestronglyMeasurable.inner hφ_mem.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    change |⟪v_t x, ∇ φ x⟫| ≤ (‖v_t x‖ ^ 2 + ‖∇ φ x‖ ^ 2) / 2
    nlinarith [abs_real_inner_le_norm (v_t x) (∇ φ x), sq_nonneg (‖v_t x‖ - ‖∇ φ x‖)]
  have hAB_expand : ∫ z, ‖A z - B z‖ ^ 2 ∂π =
      ∫ z, ‖A z‖ ^ 2 ∂π - 2 * ∫ z, ⟪A z, B z⟫ ∂π + ∫ z, ‖B z‖ ^ 2 ∂π := by
    simp_rw [norm_sub_sq_real]
    have hsub_ab : Integrable (fun z ↦ ‖A z‖ ^ 2 - 2 * ⟪A z, B z⟫) π :=
      hA_sq_int.sub (hAB_inn_int.const_mul 2)
    rw [integral_add hsub_ab hB_sq_int, integral_sub hA_sq_int (hAB_inn_int.const_mul 2),
      integral_const_mul]
  have hIdiff_expand : I_diff =
      ∫ x, ‖v_t x‖ ^ 2 ∂μ₁m - 2 * ∫ x, ⟪v_t x, ∇ φ x⟫ ∂μ₁m + ∫ x, ‖∇ φ x‖ ^ 2 ∂μ₁m := by
    dsimp only [I_diff]
    simp_rw [norm_sub_sq_real]
    have hsub_v : Integrable (fun x ↦ ‖v_t x‖ ^ 2 - 2 * ⟪v_t x, ∇ φ x⟫) μ₁m :=
      hv_sq_int.sub (hvφ_inn_int.const_mul 2)
    rw [integral_add hsub_v hφ_sq_int, integral_sub hv_sq_int (hvφ_inn_int.const_mul 2),
      integral_const_mul]
  have hB_eq : ∫ z, ‖B z‖ ^ 2 ∂π = ∫ x, ‖∇ φ x‖ ^ 2 ∂μ₁m :=
    hπ.toIsCoupling.integral_comp_fst hφ_sq_int.aestronglyMeasurable
  have hA_eq : ∫ z, ‖A z‖ ^ 2 ∂π = (dist μ₁ μ₂ / |h|) ^ 2 := by
    have hnorm : ∀ z : E × E, ‖A z‖ ^ 2 = (h ^ 2)⁻¹ * ‖z.1 - z.2‖ ^ 2 := fun z ↦ by
      simp only [A, norm_smul, Real.norm_eq_abs, norm_sub_rev z.2 z.1, mul_pow, inv_pow, sq_abs]
    simp_rw [hnorm, integral_const_mul, ← TauCeti.WassersteinSpace.dist_sq_eq_integral hπ]
    rw [div_pow, sq_abs, div_eq_mul_inv, mul_comm]
  have hcross_bnd :=
    cross_term_sub_le_of_isOptimalCoupling (v_t := v_t) hπ hφ_cd hφ_cs hCtaylor hh0 hsub_eq
  have hAB_lt : ∫ z, ‖A z - B z‖ ^ 2 ∂π < ε / 4 := by
    have hsub_id : ∫ z, ‖A z - B z‖ ^ 2 ∂π - I_diff =
        (∫ z, ‖A z‖ ^ 2 ∂π - ∫ x, ‖v_t x‖ ^ 2 ∂μ₁m) -
          (2 * ∫ z, ⟪A z, B z⟫ ∂π - 2 * ∫ x, ⟪v_t x, ∇ φ x⟫ ∂μ₁m) := by
      rw [hAB_expand, hIdiff_expand, hB_eq]
      ring
    have hdiff_lt : ∫ z, ‖A z - B z‖ ^ 2 ∂π - I_diff < gap := by
      calc ∫ z, ‖A z - B z‖ ^ 2 ∂π - I_diff
          ≤ |∫ z, ‖A z‖ ^ 2 ∂π - ∫ x, ‖v_t x‖ ^ 2 ∂μ₁m| +
              |2 * ∫ z, ⟪A z, B z⟫ ∂π - 2 * ∫ x, ⟪v_t x, ∇ φ x⟫ ∂μ₁m| := by
            rw [hsub_id]
            linarith [le_abs_self (∫ z, ‖A z‖ ^ 2 ∂π - ∫ x, ‖v_t x‖ ^ 2 ∂μ₁m),
              neg_le_abs (2 * ∫ z, ⟪A z, B z⟫ ∂π - 2 * ∫ x, ⟪v_t x, ∇ φ x⟫ ∂μ₁m)]
        _ < gap / 3 + (gap / 3 + gap / 3) := by
            rw [hA_eq]
            exact add_lt_add h1_lt (hcross_bnd.trans_lt (add_lt_add h2_lt h3_lt))
        _ = gap := by ring
    dsimp only [gap] at hdiff_lt
    linarith
  calc ∫ z, ‖h⁻¹ • (z.2 - z.1) - v_t z.1‖ ^ 2 ∂π
      ≤ 2 * ∫ z, ‖A z - B z‖ ^ 2 ∂π + 2 * ∫ z, ‖B z - V z‖ ^ 2 ∂π := htri
    _ ≤ 2 * (ε / 4) + 2 * (ε / 4) := by
        rw [hBV_eq]
        exact add_le_add (mul_le_mul_of_nonneg_left hAB_lt.le zero_le_two)
          (mul_le_mul_of_nonneg_left hIdiff_lt.le zero_le_two)
    _ = ε := by ring

/-- **Second-moment residual convergence along all quadratic optimal couplings (real integral
form).** Along an absolutely continuous curve `μ` in `P₂(E)` solving the continuity equation on
`(a, b)` with minimal-norm tangent velocity `v`, at almost every `t ∈ (a, b)` we have
`∫ ‖h⁻¹ • (y - x) - v t x‖² dπ → 0` as `h → 0` (`h ≠ 0`), uniformly over all optimal quadratic
couplings `π` of `μ t` and `μ (t + h)`. -/
theorem ae_tendsto_integral_sub_smul_of_isOptimalCoupling
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E} {a b : ℝ}
    (hμ : AbsolutelyContinuousOnInterval μ a b)
    (hc : TauCeti.IsContinuityEquation
      (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b)
    (hspeed : ∀ᵐ t ∂volume.restrict (Ioo a b),
      eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤ TauCeti.metricDerivative μ t)
    (htan : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∃ hv : MemLp (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E),
        hv.toLp (v t) ∈
          TauCeti.wassersteinTangentSpace ((μ t : ProbabilityMeasure E) : Measure E)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < |h| → |h| < δ →
      t + h ∈ Ioo a b ∧ ∀ π : Measure (E × E),
        TauCeti.IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) π
          ((μ t : ProbabilityMeasure E) : Measure E)
          ((μ (t + h) : ProbabilityMeasure E) : Measure E) →
        ∫ z : E × E, ‖h⁻¹ • (z.2 - z.1) - v t z.1‖ ^ 2 ∂π ≤ ε := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba]
  obtain ⟨ψ, hψ_reg, hψ_dense⟩ := exists_seq_contDiff_hasCompactSupport_dense_gradient E
  have hsub_eq (n : ℕ) : ∀ s ∈ Icc a b, ∀ t' ∈ Icc a b,
      ∫ r in s..t', ∫ x, fderiv ℝ (ψ n) x (v r x) ∂((μ r : ProbabilityMeasure E) : Measure E) =
        ∫ x, ψ n x ∂((μ t' : ProbabilityMeasure E) : Measure E) -
          ∫ x, ψ n x ∂((μ s : ProbabilityMeasure E) : Measure E) :=
    (ae_tendsto_fderiv_integral_and_sub_eq hab hμ hc (hψ_reg n).1 (hψ_reg n).2).1
  have hld_all : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ n : ℕ,
      Tendsto (fun h ↦ h⁻¹ *
          ∫ r in t..(t + h),
            ∫ x, fderiv ℝ (ψ n) x (v r x) ∂((μ r : ProbabilityMeasure E) : Measure E))
        (𝓝[≠] 0)
        (𝓝 (∫ x, fderiv ℝ (ψ n) x (v t x) ∂((μ t : ProbabilityMeasure E) : Measure E))) :=
    ae_all_iff.2 fun n ↦
      (ae_tendsto_fderiv_integral_and_sub_eq hab hμ hc (hψ_reg n).1 (hψ_reg n).2).2
  have hspeed_eq := ae_eLpNorm_eq_metricDerivative_of_isContinuityEquation hμ hc hspeed
  have hmd_lt_ae : ∀ᵐ t ∂volume.restrict (Ioo a b), TauCeti.metricDerivative μ t < ∞ := by
    have hm : AEMeasurable (TauCeti.metricDerivative μ) (volume.restrict (Ioo a b)) := by
      have h1 := hμ.aemeasurable_metricDerivative
      rwa [uIoc_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h1
    have hfin : ∫⁻ r in Ioo a b, TauCeti.metricDerivative μ r ≠ ∞ := by
      have h1 := hμ.lintegral_metricDerivative_lt_top
      rw [uIoc_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h1
      exact h1.ne
    exact ae_lt_top' hm hfin
  have hmd_tendsto_ae : ∀ᵐ t ∂volume.restrict (Ioo a b),
      Tendsto (fun s ↦ edist (μ s) (μ t) / edist s t) (𝓝[≠] t)
        (𝓝 (TauCeti.metricDerivative μ t)) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hμ.ae_tendsto_metricDerivative] with t ht hmem
    exact ht (uIcc_of_le hab.le ▸ Ioo_subset_Icc_self hmem)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hld_all, hspeed_eq, hmd_lt_ae,
    hmd_tendsto_ae, htan] with t ht_mem hld hvt_eq hmd_lt hmd_t ⟨hv, hvt_tan⟩
  intro ε hε
  let μt : Measure E := ((μ t : ProbabilityMeasure E) : Measure E)
  have hη : 0 < Real.sqrt (ε / 4) / 2 := by positivity
  obtain ⟨φ, hφ_cd, hφ_cs, hφ_mem, hφ_close⟩ :=
    exists_contDiff_hasCompactSupport_norm_sub_lt hv hvt_tan hη
  obtain ⟨n, hn_close⟩ := hψ_dense φ hφ_cd hφ_cs (Real.sqrt (ε / 4) / 2) hη
  let ψn : E → ℝ := ψ n
  have hψn_cd : ContDiff ℝ (⊤ : ℕ∞) ψn := (hψ_reg n).1
  have hψn_cs : HasCompactSupport ψn := (hψ_reg n).2
  have hψn_mem : MemLp (∇ ψn) 2 μt := hψn_cs.memLp_gradient (hψn_cd.of_le (by simp))
  have hgrad_diff_mem : MemLp (fun x ↦ ∇ ψn x - ∇ φ x) 2 μt := hψn_mem.sub hφ_mem
  have hgrad_diff_norm : ‖hgrad_diff_mem.toLp (fun x ↦ ∇ ψn x - ∇ φ x)‖ ≤
      Real.sqrt (ε / 4) / 2 :=
    norm_toLp_le_of_norm_le hgrad_diff_mem hη.le hn_close
  have hgrad_diff_eq : hgrad_diff_mem.toLp (fun x ↦ ∇ ψn x - ∇ φ x) =
      hψn_mem.toLp (∇ ψn) - hφ_mem.toLp (∇ φ) := by
    apply Lp.ext
    filter_upwards [hgrad_diff_mem.coeFn_toLp, Lp.coeFn_sub (hψn_mem.toLp (∇ ψn))
      (hφ_mem.toLp (∇ φ)), hψn_mem.coeFn_toLp, hφ_mem.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.sub_apply, h3, h4]
  have hv_ψn_lt : ‖hv.toLp (v t) - hψn_mem.toLp (∇ ψn)‖ < Real.sqrt (ε / 4) := by
    calc ‖hv.toLp (v t) - hψn_mem.toLp (∇ ψn)‖
        ≤ ‖hv.toLp (v t) - hφ_mem.toLp (∇ φ)‖ +
            ‖hφ_mem.toLp (∇ φ) - hψn_mem.toLp (∇ ψn)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖hv.toLp (v t) - hφ_mem.toLp (∇ φ)‖ +
            ‖hgrad_diff_mem.toLp (fun x ↦ ∇ ψn x - ∇ φ x)‖ := by
          rw [hgrad_diff_eq, norm_sub_rev (hφ_mem.toLp (∇ φ))]
      _ < Real.sqrt (ε / 4) / 2 + Real.sqrt (ε / 4) / 2 :=
          add_lt_add_of_lt_of_le hφ_close hgrad_diff_norm
      _ = Real.sqrt (ε / 4) := add_halves _
  have hIdiff_lt : ∫ x, ‖v t x - ∇ ψn x‖ ^ 2 ∂μt < ε / 4 := by
    have hsq_eq : ‖hv.toLp (v t) - hψn_mem.toLp (∇ ψn)‖ ^ 2 =
        ∫ x, ‖v t x - ∇ ψn x‖ ^ 2 ∂μt := by
      rw [norm_sq_eq_integral_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hv.toLp (v t)) (hψn_mem.toLp (∇ ψn)), hv.coeFn_toLp,
        hψn_mem.coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    rw [← hsq_eq]
    calc ‖hv.toLp (v t) - hψn_mem.toLp (∇ ψn)‖ ^ 2
        < Real.sqrt (ε / 4) ^ 2 := pow_lt_pow_left₀ hv_ψn_lt (norm_nonneg _) two_ne_zero
      _ = ε / 4 := Real.sq_sqrt (by positivity)
  set I_diff : ℝ := ∫ x, ‖v t x - ∇ ψn x‖ ^ 2 ∂μt
  set gap : ℝ := ε / 4 - I_diff
  have hgap : 0 < gap := sub_pos.2 hIdiff_lt
  obtain ⟨C, hC0, hCtaylor⟩ :=
    exists_abs_sub_fderiv_le_mul_norm_sq (hψn_cd.of_le (by simp)) hψn_cs
  have hvt_norm_sq : (TauCeti.metricDerivative μ t).toReal ^ 2 = ∫ x, ‖v t x‖ ^ 2 ∂μt := by
    have htoReal : (TauCeti.metricDerivative μ t).toReal = ‖hv.toLp (v t)‖ := by
      rw [← hvt_eq, Lp.norm_toLp]
    rw [htoReal, norm_sq_eq_integral_sq]
    refine integral_congr_ae ?_
    filter_upwards [hv.coeFn_toLp] with x hx
    rw [hx]
  have hmd_sq_tendsto : Tendsto (fun h : ℝ ↦ (dist (μ t) (μ (t + h)) / |h|) ^ 2) (𝓝[≠] 0)
      (𝓝 (∫ x, ‖v t x‖ ^ 2 ∂μt)) := by
    rw [← hvt_norm_sq]
    exact (tendsto_dist_div_abs_of_metricDerivative hmd_t hmd_lt).pow 2
  have hrem_tendsto : Tendsto (fun h : ℝ ↦ 2 * C * |h| * (dist (μ t) (μ (t + h)) / |h|) ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    have h1 := ((tendsto_const_nhds (x := 2 * C)).mul
      (continuous_abs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).mul hmd_sq_tendsto
    rwa [abs_zero, mul_zero, zero_mul] at h1
  have hcross_tendsto : Tendsto (fun h : ℝ ↦
      2 * (h⁻¹ * ∫ r in t..(t + h), ∫ x, fderiv ℝ ψn x (v r x)
        ∂((μ r : ProbabilityMeasure E) : Measure E)))
      (𝓝[≠] 0) (𝓝 (2 * ∫ x, fderiv ℝ ψn x (v t x) ∂μt)) :=
    tendsto_const_nhds.mul (hld n)
  obtain ⟨δ₀, hδ₀, hIoo⟩ := Metric.isOpen_iff.1 isOpen_Ioo t ht_mem
  obtain ⟨δ₁, hδ₁, hδ₁_ev⟩ :=
    (Metric.tendsto_nhdsWithin_nhds.1 hmd_sq_tendsto) (gap / 3) (by positivity)
  obtain ⟨δ₂, hδ₂, hδ₂_ev⟩ :=
    (Metric.tendsto_nhdsWithin_nhds.1 hcross_tendsto) (gap / 3) (by positivity)
  obtain ⟨δ₃, hδ₃, hδ₃_ev⟩ :=
    (Metric.tendsto_nhdsWithin_nhds.1 hrem_tendsto) (gap / 3) (by positivity)
  refine ⟨min δ₀ (min δ₁ (min δ₂ δ₃)), lt_min hδ₀ (lt_min hδ₁ (lt_min hδ₂ hδ₃)),
    fun h hh0 hhδ ↦ ?_⟩
  have hmem_th : t + h ∈ Ioo a b := by
    refine hIoo ?_
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
    exact hhδ.trans_le (min_le_left _ _)
  refine ⟨hmem_th, fun π hπ ↦ ?_⟩
  have hne : h ≠ 0 := abs_pos.1 hh0
  have h1_lt : |(dist (μ t) (μ (t + h)) / |h|) ^ 2 - ∫ x, ‖v t x‖ ^ 2 ∂μt| < gap / 3 := by
    have hh1 : dist h 0 < δ₁ := by
      simpa only [Real.dist_eq, sub_zero] using
        hhδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    simpa only [Real.dist_eq] using hδ₁_ev hne hh1
  have h2_lt : |2 * (h⁻¹ * ∫ r in t..(t + h), ∫ x, fderiv ℝ ψn x (v r x)
        ∂((μ r : ProbabilityMeasure E) : Measure E)) -
        2 * ∫ x, fderiv ℝ ψn x (v t x) ∂μt| < gap / 3 := by
    have hh2 : dist h 0 < δ₂ := by
      simpa only [Real.dist_eq, sub_zero] using
        hhδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    simpa only [Real.dist_eq] using hδ₂_ev hne hh2
  have h3_lt : 2 * C * |h| * (dist (μ t) (μ (t + h)) / |h|) ^ 2 < gap / 3 := by
    have hh3 : dist h 0 < δ₃ := by
      simpa only [Real.dist_eq, sub_zero] using
        hhδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have := hδ₃_ev hne hh3
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  exact integral_sub_smul_le_of_close_gradient hv hπ hψn_cd hψn_cs hCtaylor hh0
    (hsub_eq n t (Ioo_subset_Icc_self ht_mem) (t + h) (Ioo_subset_Icc_self hmem_th))
    hIdiff_lt h1_lt h2_lt h3_lt

/-- **Second-moment residual convergence along all optimal couplings (unscaled form).** Equivalent
formulation of `MeasureTheory.ae_tendsto_integral_sub_smul_of_isOptimalCoupling`:
`∫ ‖(y - x) - h • v t x‖² dπ ≤ ε * h²`. -/
theorem ae_tendsto_integral_sub_smul_sq_of_isOptimalCoupling
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E} {a b : ℝ}
    (hμ : AbsolutelyContinuousOnInterval μ a b)
    (hc : TauCeti.IsContinuityEquation
      (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b)
    (hspeed : ∀ᵐ t ∂volume.restrict (Ioo a b),
      eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤ TauCeti.metricDerivative μ t)
    (htan : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∃ hv : MemLp (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E),
        hv.toLp (v t) ∈
          TauCeti.wassersteinTangentSpace ((μ t : ProbabilityMeasure E) : Measure E)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < |h| → |h| < δ →
      t + h ∈ Ioo a b ∧ ∀ π : Measure (E × E),
        TauCeti.IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) π
          ((μ t : ProbabilityMeasure E) : Measure E)
          ((μ (t + h) : ProbabilityMeasure E) : Measure E) →
        ∫ z : E × E, ‖(z.2 - z.1) - h • v t z.1‖ ^ 2 ∂π ≤ ε * h ^ 2 := by
  filter_upwards [ae_tendsto_integral_sub_smul_of_isOptimalCoupling hμ hc hspeed htan] with t ht
  intro ε hε
  obtain ⟨δ, hδ, hstep⟩ := ht ε hε
  refine ⟨δ, hδ, fun h hh0 hhδ ↦ ?_⟩
  obtain ⟨hth, hcoupl⟩ := hstep h hh0 hhδ
  refine ⟨hth, fun π hπ ↦ ?_⟩
  have hne : h ≠ 0 := abs_pos.1 hh0
  have hscale (z : E × E) :
      ‖(z.2 - z.1) - h • v t z.1‖ ^ 2 = h ^ 2 * ‖h⁻¹ • (z.2 - z.1) - v t z.1‖ ^ 2 := by
    have hvec : (z.2 - z.1) - h • v t z.1 = h • (h⁻¹ • (z.2 - z.1) - v t z.1) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hne, one_smul]
    rw [hvec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hscale, integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (hcoupl π hπ) (sq_nonneg h)).trans_eq (mul_comm _ _)

/-- **Second-moment residual convergence along all optimal couplings (`lintegral` form).** -/
theorem ae_tendsto_lintegral_sub_smul_of_isOptimalCoupling
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E} {a b : ℝ}
    (hμ : AbsolutelyContinuousOnInterval μ a b)
    (hc : TauCeti.IsContinuityEquation
      (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b)
    (hspeed : ∀ᵐ t ∂volume.restrict (Ioo a b),
      eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤ TauCeti.metricDerivative μ t)
    (htan : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∃ hv : MemLp (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E),
        hv.toLp (v t) ∈
          TauCeti.wassersteinTangentSpace ((μ t : ProbabilityMeasure E) : Measure E)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < |h| → |h| < δ →
      t + h ∈ Ioo a b ∧ ∀ π : Measure (E × E),
        TauCeti.IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) π
          ((μ t : ProbabilityMeasure E) : Measure E)
          ((μ (t + h) : ProbabilityMeasure E) : Measure E) →
        ∫⁻ z : E × E, ‖h⁻¹ • (z.2 - z.1) - v t z.1‖ₑ ^ (2 : ℝ) ∂π ≤ ENNReal.ofReal ε := by
  filter_upwards [ae_tendsto_integral_sub_smul_of_isOptimalCoupling hμ hc hspeed htan,
    htan] with t ht ⟨hv, _⟩
  intro ε hε
  obtain ⟨δ, hδ, hstep⟩ := ht ε hε
  refine ⟨δ, hδ, fun h hh0 hhδ ↦ ?_⟩
  obtain ⟨hth, hcoupl⟩ := hstep h hh0 hhδ
  refine ⟨hth, fun π hπ ↦ ?_⟩
  have _ : IsProbabilityMeasure π := hπ.toIsCoupling.isProbabilityMeasure
  have hdisp_mem : MemLp (fun z : E × E ↦ z.2 - z.1) 2 π :=
    TauCeti.memLp_sub_of_hasFiniteMoment (hπ.fst_eq ▸ (μ t).hasFiniteMoment)
      (hπ.snd_eq ▸ (μ (t + h)).hasFiniteMoment)
  have hv_mem_π : MemLp (fun z : E × E ↦ v t z.1) 2 π :=
    hv.comp_measurePreserving hπ.toIsCoupling.measurePreserving_fst
  have hint : Integrable (fun z : E × E ↦ ‖h⁻¹ • (z.2 - z.1) - v t z.1‖ ^ 2) π :=
    memLp_integrable_sq_norm ((hdisp_mem.const_smul h⁻¹).sub hv_mem_π)
  have heq : ∫⁻ z : E × E, ‖h⁻¹ • (z.2 - z.1) - v t z.1‖ₑ ^ (2 : ℝ) ∂π =
      ENNReal.ofReal (∫ z : E × E, ‖h⁻¹ • (z.2 - z.1) - v t z.1‖ ^ 2 ∂π) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun z ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
  rw [heq]
  exact ENNReal.ofReal_le_ofReal (hcoupl π hπ)

/-! ### First-order Wasserstein Taylor pushforward expansion -/

/-- **Wasserstein first-order Taylor pushforward expansion (explicit `MemLp` form).** Along an
absolutely continuous curve `μ` in `P₂(E)` solving the continuity equation on `(a, b)` with
minimal-norm tangent velocity `v`, at almost every `t ∈ (a, b)` the pushforward
`(id + h • v t)_# μ t` approximates `μ (t + h)` to first order:
`dist (μ (t + h)) ((id + h • v t)_# μ t) / |h| → 0` as `h → 0` (`h ≠ 0`). -/
theorem ae_tendsto_dist_wassersteinPushforwardLinear_div
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E} {a b : ℝ}
    (hμ : AbsolutelyContinuousOnInterval μ a b)
    (hc : TauCeti.IsContinuityEquation
      (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b)
    (hspeed : ∀ᵐ t ∂volume.restrict (Ioo a b),
      eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤ TauCeti.metricDerivative μ t)
    (htan : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∃ hv : MemLp (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E),
        hv.toLp (v t) ∈
          TauCeti.wassersteinTangentSpace ((μ t : ProbabilityMeasure E) : Measure E)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∀ hv : MemLp (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E),
        Tendsto (fun h ↦
            dist (μ (t + h)) (wassersteinPushforwardLinear (μ t) (v t) hv h) / |h|)
          (𝓝[≠] 0) (𝓝 0) := by
  filter_upwards [ae_tendsto_integral_sub_smul_sq_of_isOptimalCoupling hμ hc hspeed htan]
    with t ht hv
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hstep⟩ := ht ((ε / 2) ^ 2) (by positivity)
  refine ⟨δ, hδ, fun {h} hne hhδ ↦ ?_⟩
  have hh0 : 0 < |h| := abs_pos.2 hne
  have hh_lt : |h| < δ := by simpa only [Real.dist_eq, sub_zero] using hhδ
  obtain ⟨_, hcoupl⟩ := hstep h hh0 hh_lt
  obtain ⟨π, hπ⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow
    ((μ t : ProbabilityMeasure E) : Measure E) ((μ (t + h) : ProbabilityMeasure E) : Measure E) 2
  have hres := hcoupl π hπ
  let F : E × E → E × E := fun z ↦ (z.2, z.1 + h • v t z.1)
  have hvt_meas : Measurable (v t) := hc.measurable_velocity.comp measurable_prodMk_left
  have hF_meas : Measurable F :=
    measurable_snd.prodMk (measurable_fst.add ((hvt_meas.comp measurable_fst).const_smul h))
  let σ : Measure (E × E) := π.map F
  have hσ_coup : TauCeti.IsCoupling σ ((μ (t + h) : ProbabilityMeasure E) : Measure E)
      ((wassersteinPushforwardLinear (μ t) (v t) hv h : ProbabilityMeasure E) : Measure E) := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst hF_meas]
      exact hπ.snd_eq
    · rw [Measure.snd, Measure.map_map measurable_snd hF_meas, coe_wassersteinPushforwardLinear]
      have hg : Measurable (fun x : E ↦ x + h • v t x) :=
        measurable_id.add (hvt_meas.const_smul h)
      have hcomp : Prod.snd ∘ F = (fun x ↦ x + h • v t x) ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map hg measurable_fst, ← Measure.fst, hπ.fst_eq]
  have hW_le : dist (μ (t + h)) (wassersteinPushforwardLinear (μ t) (v t) hv h) ^ 2 ≤
      (ε / 2) ^ 2 * h ^ 2 := by
    refine (TauCeti.WassersteinSpace.dist_sq_le_integral hσ_coup).trans ?_
    have hf_aesm : AEStronglyMeasurable (fun w : E × E ↦ ‖w.1 - w.2‖ ^ 2) σ := by fun_prop
    rw [integral_map hF_meas.aemeasurable hf_aesm]
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun z ↦ ?_))) hres
    dsimp only [F]
    rw [sub_add_eq_sub_sub]
  have hdist_le : dist (μ (t + h)) (wassersteinPushforwardLinear (μ t) (v t) hv h) ≤
      (ε / 2) * |h| := by
    have hsq_le : dist (μ (t + h)) (wassersteinPushforwardLinear (μ t) (v t) hv h) ^ 2 ≤
        ((ε / 2) * |h|) ^ 2 := by
      simpa only [mul_pow, sq_abs] using hW_le
    nlinarith [dist_nonneg (x := μ (t + h)) (y := wassersteinPushforwardLinear (μ t) (v t) hv h),
      mul_nonneg (half_pos hε).le (abs_nonneg h)]
  have hdiv_le : dist (μ (t + h)) (wassersteinPushforwardLinear (μ t) (v t) hv h) / |h| ≤ ε / 2 :=
    (div_le_iff₀ hh0).2 hdist_le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg dist_nonneg (abs_nonneg h))]
  exact hdiv_le.trans_lt (half_lt_self hε)

/-- **Wasserstein first-order Taylor pushforward expansion (`MeasureTheory.tangentPushforward`
form).** For almost every `t ∈ (a, b)`,
`dist (μ (t + h)) (tangentPushforward (μ t) (v t) h) / |h| → 0` as `h → 0` (`h ≠ 0`). -/
theorem ae_tendsto_dist_pushforward_div
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E} {a b : ℝ}
    (hμ : AbsolutelyContinuousOnInterval μ a b)
    (hc : TauCeti.IsContinuityEquation
      (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b)
    (hspeed : ∀ᵐ t ∂volume.restrict (Ioo a b),
      eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤ TauCeti.metricDerivative μ t)
    (htan : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∃ hv : MemLp (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E),
        hv.toLp (v t) ∈
          TauCeti.wassersteinTangentSpace ((μ t : ProbabilityMeasure E) : Measure E)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      Tendsto (fun h ↦ dist (μ (t + h)) (tangentPushforward (μ t) (v t) h) / |h|)
        (𝓝[≠] 0) (𝓝 0) := by
  filter_upwards [ae_tendsto_dist_wassersteinPushforwardLinear_div hμ hc hspeed htan,
    htan] with t ht ⟨hv, _⟩
  refine (ht hv).congr fun h ↦ ?_
  rw [tangentPushforward_of_memLp (μ t) (v t) hv h]

/-! ### `L²` differentiability of Brenier optimal transport maps -/

/-- **Brenier transport map `L²` derivative (real integral form).** Along an absolutely continuous
curve `μ` in `P₂(E)` solving the continuity equation on `(a, b)` with minimal-norm tangent
velocity `v`, at almost every `t ∈ (a, b)`, every family of Kantorovich optimal transport maps `T h`
from `μ t` to `μ (t + h)` for the quadratic cost `‖x - y‖² / 2` satisfies
`(∫ x, ‖h⁻¹ • (T h x - x) - v t x‖² d(μ t))^(1/2) → 0` as `h → 0` (`h ≠ 0`). -/
theorem ae_tendsto_integral_brenier_sub_div
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E} {a b : ℝ}
    (hμ : AbsolutelyContinuousOnInterval μ a b)
    (hc : TauCeti.IsContinuityEquation
      (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b)
    (hspeed : ∀ᵐ t ∂volume.restrict (Ioo a b),
      eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤ TauCeti.metricDerivative μ t)
    (htan : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∃ hv : MemLp (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E),
        hv.toLp (v t) ∈
          TauCeti.wassersteinTangentSpace ((μ t : ProbabilityMeasure E) : Measure E)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ T : ℝ → E → E,
      (∀ᶠ h in 𝓝[≠] 0, TauCeti.IsKantorovichOptimalTransportMap
        (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        ((μ t : ProbabilityMeasure E) : Measure E)
        ((μ (t + h) : ProbabilityMeasure E) : Measure E) (T h)) →
      Tendsto (fun h ↦
          (∫ x, ‖h⁻¹ • (T h x - x) - v t x‖ ^ 2
            ∂((μ t : ProbabilityMeasure E) : Measure E)) ^ (1 / 2 : ℝ))
        (𝓝[≠] 0) (𝓝 0) := by
  filter_upwards [ae_tendsto_integral_sub_smul_of_isOptimalCoupling hμ hc hspeed htan] with t ht
  intro T hT_ev
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hstep⟩ := ht ((ε / 2) ^ 2) (by positivity)
  have hT_ball : ∃ δ₂ > 0, ∀ {h : ℝ}, h ≠ 0 → |h| < δ₂ →
      TauCeti.IsKantorovichOptimalTransportMap
        (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        ((μ t : ProbabilityMeasure E) : Measure E)
        ((μ (t + h) : ProbabilityMeasure E) : Measure E) (T h) := by
    have := Metric.mem_nhdsWithin_iff.1 hT_ev
    rcases this with ⟨δ₂, hδ₂, hsub⟩
    exact ⟨δ₂, hδ₂, fun {h} hne hh ↦
      hsub ⟨by simpa [Metric.mem_ball, Real.dist_eq] using hh, hne⟩⟩
  obtain ⟨δ₂, hδ₂, hT_ball⟩ := hT_ball
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {h} hne hhδ ↦ ?_⟩
  have hh_lt : |h| < min δ₁ δ₂ := by simpa only [Real.dist_eq, sub_zero] using hhδ
  have hTh := hT_ball hne (hh_lt.trans_le (min_le_right _ _))
  have hopt_half : TauCeti.IsOptimalCoupling
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      (TauCeti.graphPlan (T h) ((μ t : ProbabilityMeasure E) : Measure E))
      ((μ t : ProbabilityMeasure E) : Measure E)
      ((μ (t + h) : ProbabilityMeasure E) : Measure E) :=
    (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hTh.toHasLaw
      TauCeti.continuous_ofReal_norm_sub_sq_div_two.measurable.aemeasurable).1 hTh
  have hopt : TauCeti.IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
      (TauCeti.graphPlan (T h) ((μ t : ProbabilityMeasure E) : Measure E))
      ((μ t : ProbabilityMeasure E) : Measure E)
      ((μ (t + h) : ProbabilityMeasure E) : Measure E) :=
    isOptimalCoupling_edist_sq_iff.2 hopt_half
  have hbound := (hstep h (abs_pos.2 hne) (hh_lt.trans_le (min_le_left _ _))).2 _ hopt
  have hvt_meas : Measurable (v t) := hc.measurable_velocity.comp measurable_prodMk_left
  have hf_meas : Measurable (fun z : E × E ↦ ‖h⁻¹ • (z.2 - z.1) - v t z.1‖ ^ 2) := by
    refine ((measurable_const.smul (measurable_snd.sub measurable_fst)).sub
      (hvt_meas.comp measurable_fst)).norm.pow_const 2
  have heq : ∫ x, ‖h⁻¹ • (T h x - x) - v t x‖ ^ 2 ∂((μ t : ProbabilityMeasure E) : Measure E) =
      ∫ z, ‖h⁻¹ • (z.2 - z.1) - v t z.1‖ ^ 2
        ∂(TauCeti.graphPlan (T h) ((μ t : ProbabilityMeasure E) : Measure E)) :=
    (TauCeti.integral_graphPlan hTh.toHasLaw.aemeasurable hf_meas.aestronglyMeasurable).symm
  rw [heq]
  have hle_sqrt :
      (∫ z, ‖h⁻¹ • (z.2 - z.1) - v t z.1‖ ^ 2
        ∂(TauCeti.graphPlan (T h) ((μ t : ProbabilityMeasure E) : Measure E))) ^ (1 / 2 : ℝ) ≤
      ε / 2 := by
    calc (∫ z, ‖h⁻¹ • (z.2 - z.1) - v t z.1‖ ^ 2
            ∂(TauCeti.graphPlan (T h) ((μ t : ProbabilityMeasure E) : Measure E))) ^ (1 / 2 : ℝ)
        ≤ ((ε / 2) ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hbound (by norm_num)
      _ = ε / 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (half_pos hε).le]
          norm_num
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)]
  exact hle_sqrt.trans_lt (half_lt_self hε)

/-- **Brenier transport map `L²` derivative (`eLpNorm` form).** Under the hypotheses of
`MeasureTheory.ae_tendsto_integral_brenier_sub_div`,
`eLpNorm (fun x ↦ h⁻¹ • (T h x - x) - v t x) 2 (μ t) → 0` as `h → 0` (`h ≠ 0`). -/
theorem ae_tendsto_eLpNorm_brenier_sub_div
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E} {a b : ℝ}
    (hμ : AbsolutelyContinuousOnInterval μ a b)
    (hc : TauCeti.IsContinuityEquation
      (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b)
    (hspeed : ∀ᵐ t ∂volume.restrict (Ioo a b),
      eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤ TauCeti.metricDerivative μ t)
    (htan : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∃ hv : MemLp (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E),
        hv.toLp (v t) ∈
          TauCeti.wassersteinTangentSpace ((μ t : ProbabilityMeasure E) : Measure E)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ T : ℝ → E → E,
      (∀ᶠ h in 𝓝[≠] 0, TauCeti.IsKantorovichOptimalTransportMap
        (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        ((μ t : ProbabilityMeasure E) : Measure E)
        ((μ (t + h) : ProbabilityMeasure E) : Measure E) (T h)) →
      Tendsto (fun h ↦ eLpNorm (fun x ↦ h⁻¹ • (T h x - x) - v t x) 2
          ((μ t : ProbabilityMeasure E) : Measure E))
        (𝓝[≠] 0) (𝓝 0) := by
  filter_upwards [ae_tendsto_integral_brenier_sub_div hμ hc hspeed htan, htan] with t ht ⟨hv, _⟩
  intro T hT_ev
  have hreal := ht T hT_ev
  have hreal_ev : ∀ᶠ h in 𝓝[≠] 0,
      eLpNorm (fun x ↦ h⁻¹ • (T h x - x) - v t x) 2
        ((μ t : ProbabilityMeasure E) : Measure E) =
      ENNReal.ofReal ((∫ x, ‖h⁻¹ • (T h x - x) - v t x‖ ^ 2
        ∂((μ t : ProbabilityMeasure E) : Measure E)) ^ (1 / 2 : ℝ)) := by
    filter_upwards [hT_ev] with h hTh
    let μt : Measure E := ((μ t : ProbabilityMeasure E) : Measure E)
    have hTh_mem : MemLp (T h) 2 μt :=
      TauCeti.memLp_of_hasFiniteMoment_map hTh.toHasLaw.aemeasurable
        (hTh.toHasLaw.map_eq.symm ▸ (μ (t + h)).hasFiniteMoment)
    have hf_mem : MemLp (fun x ↦ h⁻¹ • (T h x - x) - v t x) 2 μt :=
      ((hTh_mem.sub (μ t).hasFiniteMoment.memLp_id).const_smul h⁻¹).sub hv
    have hsq : eLpNorm (fun x ↦ h⁻¹ • (T h x - x) - v t x) 2 μt ^ (2 : ℝ) =
        ENNReal.ofReal (∫ x, ‖h⁻¹ • (T h x - x) - v t x‖ ^ 2 ∂μt) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hf_mem.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, one_div]
      rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
      rw [ofReal_integral_eq_lintegral_ofReal (memLp_integrable_sq_norm hf_mem)
        (ae_of_all _ fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
    have hroot := congrArg (· ^ (1 / 2 : ℝ)) hsq
    rw [← ENNReal.rpow_mul, mul_one_div_cancel (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num)] at hroot
    exact hroot
  have hofReal : Tendsto (fun h ↦ ENNReal.ofReal
      ((∫ x, ‖h⁻¹ • (T h x - x) - v t x‖ ^ 2
        ∂((μ t : ProbabilityMeasure E) : Measure E)) ^ (1 / 2 : ℝ))) (𝓝[≠] 0) (𝓝 0) := by
    have hcmp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    rwa [ENNReal.ofReal_zero] at hcmp
  exact hofReal.congr' (hreal_ev.mono fun _ h ↦ h.symm)

/-- **Brenier transport map `L²` derivative (for `edist ^ 2` cost).** Variant of
`MeasureTheory.ae_tendsto_eLpNorm_brenier_sub_div` where `T h` is optimal for `edist x y ^ 2`. -/
theorem ae_tendsto_eLpNorm_brenier_edist_sq_sub_div
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E} {a b : ℝ}
    (hμ : AbsolutelyContinuousOnInterval μ a b)
    (hc : TauCeti.IsContinuityEquation
      (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b)
    (hspeed : ∀ᵐ t ∂volume.restrict (Ioo a b),
      eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤ TauCeti.metricDerivative μ t)
    (htan : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∃ hv : MemLp (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E),
        hv.toLp (v t) ∈
          TauCeti.wassersteinTangentSpace ((μ t : ProbabilityMeasure E) : Measure E)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ T : ℝ → E → E,
      (∀ᶠ h in 𝓝[≠] 0, TauCeti.IsKantorovichOptimalTransportMap
        (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
        ((μ t : ProbabilityMeasure E) : Measure E)
        ((μ (t + h) : ProbabilityMeasure E) : Measure E) (T h)) →
      Tendsto (fun h ↦ eLpNorm (fun x ↦ h⁻¹ • (T h x - x) - v t x) 2
          ((μ t : ProbabilityMeasure E) : Measure E))
        (𝓝[≠] 0) (𝓝 0) := by
  filter_upwards [ae_tendsto_eLpNorm_brenier_sub_div hμ hc hspeed htan] with t ht
  intro T hT_ev
  refine ht T (hT_ev.mono fun h hTh ↦ ?_)
  exact (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hTh.toHasLaw
    TauCeti.continuous_ofReal_norm_sub_sq_div_two.measurable.aemeasurable).2
    (isOptimalCoupling_edist_sq_iff.1
      ((TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hTh.toHasLaw
        (measurable_edist.pow_const 2).aemeasurable).1 hTh))

/-- **Existence, a.e. uniqueness, and `L²` differentiability of Brenier maps.** When `μ t` is
absolutely continuous with respect to an additive Haar measure `ρ` almost everywhere on `(a, b)`,
at almost every `t ∈ (a, b)` there exists a family `T : ℝ → E → E` of unique (up to `μ t`-a.e.
equality) Kantorovich optimal transport maps from `μ t` to `μ (t + h)` for all `h : ℝ`, and
`‖h⁻¹ • (T h - id) - v t‖_{L²(μ t)} → 0` as `h → 0` (`h ≠ 0`). -/
theorem ae_exists_brenier_tendsto_eLpNorm_sub_div
    {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E} {a b : ℝ}
    (hμ : AbsolutelyContinuousOnInterval μ a b)
    (hc : TauCeti.IsContinuityEquation
      (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b)
    (hspeed : ∀ᵐ t ∂volume.restrict (Ioo a b),
      eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤ TauCeti.metricDerivative μ t)
    (htan : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∃ hv : MemLp (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E),
        hv.toLp (v t) ∈
          TauCeti.wassersteinTangentSpace ((μ t : ProbabilityMeasure E) : Measure E))
    (hac : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ((μ t : ProbabilityMeasure E) : Measure E) ≪ ρ) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∃ T : ℝ → E → E,
        (∀ h : ℝ, TauCeti.IsKantorovichOptimalTransportMap
          (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
          ((μ t : ProbabilityMeasure E) : Measure E)
          ((μ (t + h) : ProbabilityMeasure E) : Measure E) (T h)) ∧
        (∀ h : ℝ, ∀ S : E → E, TauCeti.IsKantorovichOptimalTransportMap
          (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
          ((μ t : ProbabilityMeasure E) : Measure E)
          ((μ (t + h) : ProbabilityMeasure E) : Measure E) S →
          S =ᵐ[((μ t : ProbabilityMeasure E) : Measure E)] T h) ∧
        Tendsto (fun h ↦ eLpNorm (fun x ↦ h⁻¹ • (T h x - x) - v t x) 2
            ((μ t : ProbabilityMeasure E) : Measure E))
          (𝓝[≠] 0) (𝓝 0) := by
  filter_upwards [ae_tendsto_eLpNorm_brenier_sub_div hμ hc hspeed htan, hac] with t ht ht_ac
  have hex (h : ℝ) : ∃ T_h : E → E,
      TauCeti.IsKantorovichOptimalTransportMap
        (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        ((μ t : ProbabilityMeasure E) : Measure E)
        ((μ (t + h) : ProbabilityMeasure E) : Measure E) T_h ∧
      ∀ S : E → E, TauCeti.IsKantorovichOptimalTransportMap
        (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        ((μ t : ProbabilityMeasure E) : Measure E)
        ((μ (t + h) : ProbabilityMeasure E) : Measure E) S →
        S =ᵐ[((μ t : ProbabilityMeasure E) : Measure E)] T_h := by
    have hfin := TauCeti.transportCost_norm_sub_sq_div_two_ne_top (μ t) (μ (t + h))
    obtain ⟨u, -, -, -, -, hopt, -, huniq⟩ :=
      TauCeti.exists_isKantorovichOptimalTransportMap_gradient (ρ := ρ) ht_ac hfin
    exact ⟨_, hopt, huniq⟩
  choose T hT_opt hT_uniq using hex
  exact ⟨T, hT_opt, hT_uniq, ht T (Eventually.of_forall hT_opt)⟩

end Core

/-! ### Open-domain corollaries -/

section OpenDomain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- An open set `I ⊆ ℝ` is the countable union of open rational intervals `(q₁, q₂)` whose
closures `[q₁, q₂]` lie inside `I`. Hence a property holding almost everywhere on every such
`(a, b)` with `[a, b] ⊆ I` holds almost everywhere on `I`. -/
private lemma ae_restrict_of_isOpen_of_ae_Ioo {I : Set ℝ} (hI : IsOpen I) {P : ℝ → Prop}
    (h : ∀ a b : ℝ, a < b → Icc a b ⊆ I → ∀ᵐ t ∂volume.restrict (Ioo a b), P t) :
    ∀ᵐ t ∂volume.restrict I, P t := by
  let S : Set (ℚ × ℚ) := {p | (p.1 : ℝ) < p.2 ∧ Icc (p.1 : ℝ) (p.2 : ℝ) ⊆ I}
  have hcov : I = ⋃ p : S, Ioo (p.val.1 : ℝ) (p.val.2 : ℝ) := by
    refine Subset.antisymm (fun t ht ↦ ?_)
        (iUnion_subset fun p ↦ Ioo_subset_Icc_self.trans p.property.2)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hI t ht
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (sub_lt_self t (half_pos hδ))
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (lt_add_of_pos_right t (half_pos hδ))
    have hsub : Icc (q₁ : ℝ) (q₂ : ℝ) ⊆ I := fun x hx ↦ by
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [hx.1, hx.2]
    exact mem_iUnion.2 ⟨⟨(q₁, q₂), hq₁_hi.trans hq₂_lo, hsub⟩, hq₁_hi, hq₂_lo⟩
  rw [hcov, ae_restrict_iUnion_iff]
  intro p
  exact h p.val.1 p.val.2 p.property.1 p.property.2

/-- **Open-domain second-moment residual convergence along all optimal couplings.** Local version
of `MeasureTheory.ae_tendsto_integral_sub_smul_of_isOptimalCoupling` on an arbitrary open set
`I : Set ℝ`. -/
theorem ae_tendsto_integral_sub_smul_of_isOptimalCoupling_of_isOpen
    {I : Set ℝ} (hI : IsOpen I) {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E}
    (hμ : ∀ a b : ℝ, a < b → Icc a b ⊆ I → AbsolutelyContinuousOnInterval μ a b)
    (hc : ∀ a b : ℝ, a < b → Icc a b ⊆ I →
      TauCeti.IsContinuityEquation (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b)
    (hspeed : ∀ᵐ t ∂volume.restrict I,
      eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤ TauCeti.metricDerivative μ t)
    (htan : ∀ᵐ t ∂volume.restrict I,
      ∃ hv : MemLp (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E),
        hv.toLp (v t) ∈
          TauCeti.wassersteinTangentSpace ((μ t : ProbabilityMeasure E) : Measure E)) :
    ∀ᵐ t ∂volume.restrict I, ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < |h| → |h| < δ →
      t + h ∈ I ∧ ∀ π : Measure (E × E),
        TauCeti.IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) π
          ((μ t : ProbabilityMeasure E) : Measure E)
          ((μ (t + h) : ProbabilityMeasure E) : Measure E) →
        ∫ z : E × E, ‖h⁻¹ • (z.2 - z.1) - v t z.1‖ ^ 2 ∂π ≤ ε := by
  refine ae_restrict_of_isOpen_of_ae_Ioo hI fun a b hab hsub ↦ ?_
  have hIoo : Ioo a b ⊆ I := Ioo_subset_Icc_self.trans hsub
  have hae :=
    ae_tendsto_integral_sub_smul_of_isOptimalCoupling (hμ a b hab hsub) (hc a b hab hsub)
      (ae_restrict_of_ae_restrict_of_subset hIoo hspeed)
      (ae_restrict_of_ae_restrict_of_subset hIoo htan)
  filter_upwards [hae] with t ht ε hε
  obtain ⟨δ, hδ, hstep⟩ := ht ε hε
  refine ⟨δ, hδ, fun h hh0 hhδ ↦ ?_⟩
  obtain ⟨hth, hcoupl⟩ := hstep h hh0 hhδ
  exact ⟨hIoo hth, hcoupl⟩

/-- **Open-domain Wasserstein first-order Taylor pushforward expansion.** Local version of
`MeasureTheory.ae_tendsto_dist_pushforward_div` on an arbitrary open set `I : Set ℝ`. -/
theorem ae_tendsto_dist_pushforward_div_of_isOpen
    {I : Set ℝ} (hI : IsOpen I) {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E}
    (hμ : ∀ a b : ℝ, a < b → Icc a b ⊆ I → AbsolutelyContinuousOnInterval μ a b)
    (hc : ∀ a b : ℝ, a < b → Icc a b ⊆ I →
      TauCeti.IsContinuityEquation (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b)
    (hspeed : ∀ᵐ t ∂volume.restrict I,
      eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤ TauCeti.metricDerivative μ t)
    (htan : ∀ᵐ t ∂volume.restrict I,
      ∃ hv : MemLp (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E),
        hv.toLp (v t) ∈
          TauCeti.wassersteinTangentSpace ((μ t : ProbabilityMeasure E) : Measure E)) :
    ∀ᵐ t ∂volume.restrict I,
      Tendsto (fun h ↦ dist (μ (t + h)) (tangentPushforward (μ t) (v t) h) / |h|)
        (𝓝[≠] 0) (𝓝 0) := by
  refine ae_restrict_of_isOpen_of_ae_Ioo hI fun a b hab hsub ↦ ?_
  have hIoo : Ioo a b ⊆ I := Ioo_subset_Icc_self.trans hsub
  exact ae_tendsto_dist_pushforward_div (hμ a b hab hsub) (hc a b hab hsub)
    (ae_restrict_of_ae_restrict_of_subset hIoo hspeed)
    (ae_restrict_of_ae_restrict_of_subset hIoo htan)

/-- **Open-domain Brenier transport map `L²` derivative.** Local version of
`MeasureTheory.ae_tendsto_eLpNorm_brenier_sub_div` on an arbitrary open set `I : Set ℝ`. -/
theorem ae_tendsto_eLpNorm_brenier_sub_div_of_isOpen
    {I : Set ℝ} (hI : IsOpen I) {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E}
    (hμ : ∀ a b : ℝ, a < b → Icc a b ⊆ I → AbsolutelyContinuousOnInterval μ a b)
    (hc : ∀ a b : ℝ, a < b → Icc a b ⊆ I →
      TauCeti.IsContinuityEquation (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b)
    (hspeed : ∀ᵐ t ∂volume.restrict I,
      eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤ TauCeti.metricDerivative μ t)
    (htan : ∀ᵐ t ∂volume.restrict I,
      ∃ hv : MemLp (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E),
        hv.toLp (v t) ∈
          TauCeti.wassersteinTangentSpace ((μ t : ProbabilityMeasure E) : Measure E)) :
    ∀ᵐ t ∂volume.restrict I, ∀ T : ℝ → E → E,
      (∀ᶠ h in 𝓝[≠] 0, TauCeti.IsKantorovichOptimalTransportMap
        (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        ((μ t : ProbabilityMeasure E) : Measure E)
        ((μ (t + h) : ProbabilityMeasure E) : Measure E) (T h)) →
      Tendsto (fun h ↦ eLpNorm (fun x ↦ h⁻¹ • (T h x - x) - v t x) 2
          ((μ t : ProbabilityMeasure E) : Measure E))
        (𝓝[≠] 0) (𝓝 0) := by
  refine ae_restrict_of_isOpen_of_ae_Ioo hI fun a b hab hsub ↦ ?_
  have hIoo : Ioo a b ⊆ I := Ioo_subset_Icc_self.trans hsub
  exact ae_tendsto_eLpNorm_brenier_sub_div (hμ a b hab hsub) (hc a b hab hsub)
    (ae_restrict_of_ae_restrict_of_subset hIoo hspeed)
    (ae_restrict_of_ae_restrict_of_subset hIoo htan)

end OpenDomain

end MeasureTheory
