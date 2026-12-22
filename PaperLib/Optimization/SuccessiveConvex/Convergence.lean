/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.SuccessiveConvex.Basic
public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import PaperLib.Probability.StochasticApproximation.StepSize

/-!
# Stochastic Surrogate Tracking for Successive Convex Approximation

Robbins–Siegmund linear tracking and almost-sure quadratic surrogate tracking for Constrained
Successive Convex/Concave Approximation (SCA / CSSCA):

1. **Robbins–Siegmund linear surrogate tracking**:
   Exact Hilbert-space convex-combination perturbation identity
   `‖(1 - τ) • u + δ‖ ^ 2 + τ * (1 - τ) * ‖u - τ⁻¹ • δ‖ ^ 2 = (1 - τ) * ‖u‖ ^ 2 + ‖δ‖ ^ 2 / τ`
   (`Optimization.norm_one_sub_smul_add_sq_add_mul_norm_sq`), nonexpansive step bound
   (`Optimization.norm_one_sub_smul_add_sq_le`), and almost-sure convergence with weighted
   square-summability for adapted $L^2$ linear tracking recurrences
   (`Optimization.ae_tendsto_zero_and_summable_of_linear_tracking_of_condExp_le`,
   `Optimization.ae_tendsto_zero_and_summable_of_linear_tracking`).
2. **Almost-sure quadratic surrogate tracking for `Optimization.quadSurrogateEval`**:
   Almost-sure convergence and weighted square-summability of surrogate gradient errors and value
   errors at iterates, together with uniform convergence over bounded sets along bounded
   trajectories (`Optimization.tendsto_ae_quadSurrogate_trackingOn`,
   `Optimization.tendsto_ae_quadSurrogate_tracking`,
   `Optimization.tendsto_ae_quadSurrogate_tracking_of_second_moment`).

## Main declarations

- **Linear surrogate tracking**:
  `Optimization.norm_one_sub_smul_add_sq_add_mul_norm_sq`,
  `Optimization.norm_one_sub_smul_add_sq_le`,
  `Optimization.ae_tendsto_zero_and_summable_of_linear_tracking_of_condExp_le`,
  `Optimization.ae_tendsto_zero_and_summable_of_linear_tracking`.
- **Quadratic surrogate tracking**:
  `Optimization.tendsto_ae_quadSurrogate_trackingOn`,
  `Optimization.tendsto_ae_quadSurrogate_tracking`,
  `Optimization.tendsto_ae_quadSurrogate_tracking_of_second_moment`.

## References

* Minjie Tang, Photios A. Stavrou, Marios Kountouris, *CSI-Free Low-Complexity Remote State
  Estimation over Wireless MIMO Fading Channels using Semantic Analog Aggregation*,
  arXiv:2501.14358 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Optimization

/-! ### 1. Robbins–Siegmund Linear Surrogate Tracking -/

section LinearTracking

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Exact Hilbert-space algebraic identity for a convex-combination step with perturbation:
for any `τ ≠ 0` and `u, δ : F`,
`‖(1 - τ) • u + δ‖ ^ 2 + τ * (1 - τ) * ‖u - τ⁻¹ • δ‖ ^ 2 = (1 - τ) * ‖u‖ ^ 2 + ‖δ‖ ^ 2 / τ`. -/
theorem norm_one_sub_smul_add_sq_add_mul_norm_sq {τ : ℝ} (hτ : τ ≠ 0) (u δ : F) :
    ‖(1 - τ) • u + δ‖ ^ 2 + τ * (1 - τ) * ‖u - τ⁻¹ • δ‖ ^ 2 =
      (1 - τ) * ‖u‖ ^ 2 + ‖δ‖ ^ 2 / τ := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow,
    sq_abs, sq_abs]
  field_simp [hτ]
  ring

/-- Convex-combination perturbation norm-squared inequality: for `0 < τ` and `τ ≤ 1`,
`‖(1 - τ) • u + δ‖ ^ 2 ≤ (1 - τ) * ‖u‖ ^ 2 + ‖δ‖ ^ 2 / τ`. -/
theorem norm_one_sub_smul_add_sq_le {τ : ℝ} (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1) (u δ : F) :
    ‖(1 - τ) • u + δ‖ ^ 2 ≤ (1 - τ) * ‖u‖ ^ 2 + ‖δ‖ ^ 2 / τ := by
  have hid := norm_one_sub_smul_add_sq_add_mul_norm_sq hτ_pos.ne' u δ
  have hnonneg : 0 ≤ τ * (1 - τ) * ‖u - τ⁻¹ • δ‖ ^ 2 :=
    mul_nonneg (mul_nonneg hτ_pos.le (sub_nonneg.2 hτ_le)) (sq_nonneg _)
  linarith

end LinearTracking

section StochasticLinearTracking

private lemma integrable_inner_of_memLp_two {Ω F : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f g : Ω → F}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) μ :=
    AEStronglyMeasurable.inner hf.aestronglyMeasurable hg.aestronglyMeasurable
  have hprod : Integrable (fun ω ↦ ‖f ω‖ * ‖g ω‖) μ :=
    memLp_one_iff_integrable.1 (hf.norm.mul hg.norm)
  refine hprod.mono' hmeas (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_real_inner_le_norm (f ω) (g ω)

private lemma condExp_inner_eq_zero_of_stronglyMeasurable_left {Ω F : Type*}
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {u ξ : Ω → F}
    (hu_meas : StronglyMeasurable[m] u) (hu_memLp : MemLp u 2 μ)
    (hξ_memLp : MemLp ξ 2 μ) (hξ_mean : μ[ξ | m] =ᵐ[μ] 0) :
    μ[fun ω ↦ ⟪u ω, ξ ω⟫_ℝ | m] =ᵐ[μ] 0 := by
  have hint_inner : Integrable (fun ω ↦ ⟪u ω, ξ ω⟫_ℝ) μ :=
    integrable_inner_of_memLp_two hu_memLp hξ_memLp
  have hint_ξ : Integrable ξ μ := hξ_memLp.integrable one_le_two
  refine (condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hu_meas hint_inner hint_ξ).trans ?_
  filter_upwards [hξ_mean] with ω hω
  simp [hω]

private lemma condExp_norm_sub_sq_le_of_condExp_eq {Ω F : Type*}
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (hm : m ≤ mΩ) {Y Z : Ω → F}
    (hY_memLp : MemLp Y 2 μ) (hZ_meas : StronglyMeasurable[m] Z)
    (hYZ : μ[Y | m] =ᵐ[μ] Z) :
    μ[fun ω ↦ ‖Y ω - Z ω‖ ^ 2 | m] ≤ᵐ[μ] μ[fun ω ↦ ‖Y ω‖ ^ 2 | m] := by
  have hZ_memLp : MemLp Z 2 μ := (hY_memLp.condExp one_le_two).ae_eq hYZ
  have hY2_int : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ := hY_memLp.norm.integrable_sq
  have hZ2_int : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ := hZ_memLp.norm.integrable_sq
  have hZY_int : Integrable (fun ω ↦ ⟪Z ω, Y ω⟫_ℝ) μ :=
    integrable_inner_of_memLp_two hZ_memLp hY_memLp
  have hexp : (fun ω ↦ ‖Y ω - Z ω‖ ^ 2) =
      (fun ω ↦ ‖Y ω‖ ^ 2) + (fun ω ↦ (-2 : ℝ) * ⟪Z ω, Y ω⟫_ℝ) + (fun ω ↦ ‖Z ω‖ ^ 2) := by
    ext ω
    simp only [Pi.add_apply]
    rw [norm_sub_sq_real, real_inner_comm]
    ring
  rw [hexp]
  have h1 := condExp_add (μ := μ) (hY2_int.add (hZY_int.const_mul (-2))) hZ2_int m
  have h2 := condExp_add (μ := μ) hY2_int (hZY_int.const_mul (-2)) m
  have h3 := condExp_smul (μ := μ) (-2 : ℝ) (fun ω ↦ ⟪Z ω, Y ω⟫_ℝ) m
  have h4 := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hZ_meas hZY_int
    (hY_memLp.integrable one_le_two)
  have h4' : μ[fun x ↦ ⟪Z x, Y x⟫_ℝ | m] =ᵐ[μ] fun ω ↦ ⟪Z ω, μ[Y | m] ω⟫_ℝ := by
    have heq : (fun x ↦ ((innerSL ℝ) (Z x)) (Y x)) = (fun x ↦ ⟪Z x, Y x⟫_ℝ) :=
      funext fun x ↦ innerSL_apply_apply ℝ (Z x) (Y x)
    rw [heq] at h4
    filter_upwards [h4] with ω hω
    exact hω.trans (innerSL_apply_apply ℝ (Z ω) (μ[Y | m] ω))
  have h5 : μ[fun ω ↦ ‖Z ω‖ ^ 2 | m] = fun ω ↦ ‖Z ω‖ ^ 2 :=
    condExp_of_stronglyMeasurable hm ((continuous_norm.pow 2).comp_stronglyMeasurable hZ_meas)
      hZ2_int
  filter_upwards [h1, h2, h3, h4', hYZ] with ω hω1 hω2 hω3 hω4' hωZ
  have hω1' : μ[((fun ω ↦ ‖Y ω‖ ^ 2) + fun x ↦ (-2 : ℝ) * ⟪Z x, Y x⟫_ℝ) +
        fun ω ↦ ‖Z ω‖ ^ 2 | m] ω =
      μ[(fun ω ↦ ‖Y ω‖ ^ 2) + fun x ↦ (-2 : ℝ) * ⟪Z x, Y x⟫_ℝ | m] ω +
      μ[fun ω ↦ ‖Z ω‖ ^ 2 | m] ω := hω1
  have hω2' : μ[(fun ω ↦ ‖Y ω‖ ^ 2) + fun x ↦ (-2 : ℝ) * ⟪Z x, Y x⟫_ℝ | m] ω =
      μ[fun ω ↦ ‖Y ω‖ ^ 2 | m] ω + μ[fun x ↦ (-2 : ℝ) * ⟪Z x, Y x⟫_ℝ | m] ω := hω2
  have hω3' : μ[fun x ↦ (-2 : ℝ) * ⟪Z x, Y x⟫_ℝ | m] ω =
      (-2 : ℝ) * μ[fun x ↦ ⟪Z x, Y x⟫_ℝ | m] ω := hω3
  rw [hω1', hω2', hω3', hω4', h5]
  change μ[fun ω ↦ ‖Y ω‖ ^ 2 | m] ω + -2 * ⟪Z ω, μ[Y | m] ω⟫_ℝ + ‖Z ω‖ ^ 2 ≤ _
  rw [hωZ, real_inner_self_eq_norm_sq]
  linarith [sq_nonneg ‖Z ω‖]

private lemma condExp_indicator_eq_zero {Ω F : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set Ω} (hs : MeasurableSet[m] s) {ξ : Ω → F}
    (hξ_int : Integrable ξ μ) (hξ_mean : μ[ξ | m] =ᵐ[μ] 0) :
    μ[s.indicator ξ | m] =ᵐ[μ] 0 := by
  refine (condExp_indicator hξ_int hs).trans ?_
  filter_upwards [hξ_mean] with ω hω
  by_cases hmem : ω ∈ s <;> simp [hmem, hω]

private lemma condExp_indicator_sq_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {s : Set Ω} (hs : MeasurableSet[m] s) {f : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf_int : Integrable f μ) (hf_le : μ[f | m] ≤ᵐ[μ] fun _ ↦ c) :
    μ[s.indicator f | m] ≤ᵐ[μ] fun _ ↦ c := by
  refine (condExp_indicator hf_int hs).trans_le ?_
  filter_upwards [hf_le] with ω hω
  by_cases hmem : ω ∈ s
  · simpa [hmem] using hω
  · simp [hmem, hc]

/-- **Robbins–Siegmund linear surrogate tracking (conditional second-moment form)**: on a
probability space `(Ω, mΩ, μ)` with filtration `ℱ`, if `e : ℕ → Ω → F` is `ℱ`-adapted and
$L^2(\mu)$, `e (r + 1) ω = (1 - τ r) • e r ω + τ r • ξ r ω + δ r ω` where `0 < τ r ≤ 1`,
`¬ Summable τ`, `Summable (fun r ↦ τ r ^ 2)`, `ξ r` is $L^2(\mu)$ with
`μ[ξ r | ℱ r] =ᵐ[μ] 0` and `μ[fun ω ↦ ‖ξ r ω‖ ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ ^ 2`, and `δ r` is
`ℱ r`-measurable with `∀ᵐ ω ∂μ, Summable (fun r ↦ ‖δ r ω‖ ^ 2 / τ r)`, then
`∀ᵐ ω ∂μ, Summable (fun r ↦ τ r * ‖e r ω‖ ^ 2) ∧ Tendsto (fun r ↦ e r ω) atTop (𝓝 0)`. -/
theorem ae_tendsto_zero_and_summable_of_linear_tracking_of_condExp_le
    {Ω F : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {e ξ δ : ℕ → Ω → F} {τ : ℕ → ℝ} {σ : ℝ}
    (he_adp : StronglyAdapted ℱ e) (he_memLp : ∀ r, MemLp (e r) 2 μ)
    (hτ_pos : ∀ r, 0 < τ r) (hτ_le : ∀ r, τ r ≤ 1)
    (hτ_ns : ¬ Summable τ) (hτ_sq : Summable (fun r ↦ τ r ^ 2))
    (hξ_memLp : ∀ r, MemLp (ξ r) 2 μ)
    (hξ_mean : ∀ r, μ[ξ r | ℱ r] =ᵐ[μ] 0)
    (hξ_var : ∀ r, μ[fun ω ↦ ‖ξ r ω‖ ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ ^ 2)
    (hδ_meas : ∀ r, StronglyMeasurable[ℱ r] (δ r))
    (hδ_sum : ∀ᵐ ω ∂μ, Summable (fun r ↦ ‖δ r ω‖ ^ 2 / τ r))
    (hrec : ∀ r ω, e (r + 1) ω = (1 - τ r) • e r ω + τ r • ξ r ω + δ r ω) :
    ∀ᵐ ω ∂μ, Summable (fun r ↦ τ r * ‖e r ω‖ ^ 2) ∧
      Tendsto (fun r ↦ e r ω) atTop (𝓝 0) := by
  let V : ℕ → Ω → ℝ := fun r ω ↦ ‖e r ω‖ ^ 2
  let D : ℕ → Ω → ℝ := fun r ω ↦ τ r * ‖e r ω‖ ^ 2
  let η : ℕ → Ω → ℝ := fun r ω ↦ ‖δ r ω‖ ^ 2 / τ r + τ r ^ 2 * σ ^ 2
  have hδ_memLp : ∀ r, MemLp (δ r) 2 μ := by
    intro r
    have hδ_eq : δ r = e (r + 1) - (1 - τ r) • e r - τ r • ξ r := by
      ext ω; simp only [Pi.sub_apply, Pi.smul_apply]; rw [hrec r ω]; abel
    rw [hδ_eq]
    exact ((he_memLp (r + 1)).sub ((he_memLp r).const_smul (1 - τ r))).sub
      ((hξ_memLp r).const_smul (τ r))
  have hasm : IsAlmostSupermartingale V 0 D η ℱ μ := by
    rw [isAlmostSupermartingale_iff]
    refine ⟨fun r ↦ (continuous_norm.pow 2).comp_stronglyMeasurable (he_adp r),
      stronglyAdapted_zero ℝ ℱ,
      fun r ↦ ((continuous_norm.pow 2).comp_stronglyMeasurable (he_adp r)).const_mul (τ r),
      fun r ↦ (((continuous_norm.pow 2).comp_stronglyMeasurable (hδ_meas r)).mul
        stronglyMeasurable_const).add stronglyMeasurable_const,
      fun r ↦ (he_memLp r).norm.integrable_sq,
      fun _ ↦ ae_of_all _ fun _ ↦ sq_nonneg _,
      fun _ ↦ EventuallyLE.rfl,
      fun r ↦ ae_of_all _ fun _ ↦ mul_nonneg (hτ_pos r).le (sq_nonneg _),
      fun r ↦ ae_of_all _ fun _ ↦ add_nonneg
        (div_nonneg (sq_nonneg _) (hτ_pos r).le) (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      fun r ↦ ?_⟩
    let u : Ω → F := fun ω ↦ (1 - τ r) • e r ω + δ r ω
    have hu_meas : StronglyMeasurable[ℱ r] u :=
      ((he_adp r).const_smul (1 - τ r)).add (hδ_meas r)
    have hu_memLp : MemLp u 2 μ := ((he_memLp r).const_smul (1 - τ r)).add (hδ_memLp r)
    have he2_int : Integrable (fun ω ↦ ‖e r ω‖ ^ 2) μ := (he_memLp r).norm.integrable_sq
    have hδ2_int : Integrable (fun ω ↦ ‖δ r ω‖ ^ 2) μ := (hδ_memLp r).norm.integrable_sq
    have hξ2_int : Integrable (fun ω ↦ ‖ξ r ω‖ ^ 2) μ := (hξ_memLp r).norm.integrable_sq
    have h_inner_int : Integrable (fun ω ↦ ⟪u ω, ξ r ω⟫_ℝ) μ :=
      integrable_inner_of_memLp_two hu_memLp (hξ_memLp r)
    let rhs : Ω → ℝ := fun ω ↦ ((1 - τ r) * ‖e r ω‖ ^ 2 + ‖δ r ω‖ ^ 2 / τ r) +
      (2 * τ r) * ⟪u ω, ξ r ω⟫_ℝ + τ r ^ 2 * ‖ξ r ω‖ ^ 2
    have hrhs_int : Integrable rhs μ :=
      (((he2_int.const_mul (1 - τ r)).add (hδ2_int.div_const (τ r))).add
        (h_inner_int.const_mul (2 * τ r))).add (hξ2_int.const_mul (τ r ^ 2))
    have hV_le_rhs : V (r + 1) ≤ rhs := by
      intro ω
      dsimp only [V, rhs, u]
      have hsplit : e (r + 1) ω = ((1 - τ r) • e r ω + δ r ω) + τ r • ξ r ω := by
        rw [hrec r ω]; abel
      rw [hsplit, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (hτ_pos r).le,
        real_inner_smul_right, mul_pow]
      have hstep := norm_one_sub_smul_add_sq_le (hτ_pos r) (hτ_le r) (e r ω) (δ r ω)
      linarith
    have hcond_mono : μ[V (r + 1) | ℱ r] ≤ᵐ[μ] μ[rhs | ℱ r] :=
      condExp_mono (he_memLp (r + 1)).norm.integrable_sq hrhs_int hV_le_rhs.eventuallyLE
    have hg1_meas : StronglyMeasurable[ℱ r]
        (fun ω ↦ (1 - τ r) * ‖e r ω‖ ^ 2 + ‖δ r ω‖ ^ 2 / τ r) :=
      (((continuous_norm.pow 2).comp_stronglyMeasurable (he_adp r)).const_mul (1 - τ r)).add
        (((continuous_norm.pow 2).comp_stronglyMeasurable (hδ_meas r)).mul
          stronglyMeasurable_const)
    have hg1_int : Integrable (fun ω ↦ (1 - τ r) * ‖e r ω‖ ^ 2 + ‖δ r ω‖ ^ 2 / τ r) μ :=
      (he2_int.const_mul (1 - τ r)).add (hδ2_int.div_const (τ r))
    have hcond_g1 : μ[fun ω ↦ (1 - τ r) * ‖e r ω‖ ^ 2 + ‖δ r ω‖ ^ 2 / τ r | ℱ r] =
        fun ω ↦ (1 - τ r) * ‖e r ω‖ ^ 2 + ‖δ r ω‖ ^ 2 / τ r :=
      condExp_of_stronglyMeasurable (ℱ.le r) hg1_meas hg1_int
    have hcond_g2 : μ[fun ω ↦ (2 * τ r) * ⟪u ω, ξ r ω⟫_ℝ | ℱ r] =ᵐ[μ] 0 := by
      refine (condExp_smul (μ := μ) (2 * τ r) (fun ω ↦ ⟪u ω, ξ r ω⟫_ℝ) (ℱ r)).trans ?_
      filter_upwards [condExp_inner_eq_zero_of_stronglyMeasurable_left
        hu_meas hu_memLp (hξ_memLp r) (hξ_mean r)] with ω hω
      simp [hω]
    have hcond_g3 : μ[fun ω ↦ τ r ^ 2 * ‖ξ r ω‖ ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ τ r ^ 2 * σ ^ 2 := by
      refine (condExp_smul (μ := μ) (τ r ^ 2) (fun ω ↦ ‖ξ r ω‖ ^ 2) (ℱ r)).trans_le ?_
      filter_upwards [hξ_var r] with ω hω
      rw [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left hω (sq_nonneg (τ r))
    have hcond_add1 := condExp_add (μ := μ)
      (hg1_int.add (h_inner_int.const_mul (2 * τ r))) (hξ2_int.const_mul (τ r ^ 2)) (ℱ r)
    have hcond_add2 := condExp_add (μ := μ) hg1_int (h_inner_int.const_mul (2 * τ r)) (ℱ r)
    filter_upwards [hcond_mono, hcond_add1, hcond_add2, hcond_g2, hcond_g3] with
      ω hmono hadd1 hadd2 hg2 hg3
    have hadd1' : μ[rhs | ℱ r] ω =
        μ[fun ω ↦ ((1 - τ r) * ‖e r ω‖ ^ 2 + ‖δ r ω‖ ^ 2 / τ r) +
          (2 * τ r) * ⟪u ω, ξ r ω⟫_ℝ | ℱ r] ω +
        μ[fun ω ↦ τ r ^ 2 * ‖ξ r ω‖ ^ 2 | ℱ r] ω := hadd1
    have hadd2' : μ[fun ω ↦ ((1 - τ r) * ‖e r ω‖ ^ 2 + ‖δ r ω‖ ^ 2 / τ r) +
          (2 * τ r) * ⟪u ω, ξ r ω⟫_ℝ | ℱ r] ω =
        μ[fun ω ↦ (1 - τ r) * ‖e r ω‖ ^ 2 + ‖δ r ω‖ ^ 2 / τ r | ℱ r] ω +
        μ[fun ω ↦ (2 * τ r) * ⟪u ω, ξ r ω⟫_ℝ | ℱ r] ω := hadd2
    rw [hadd1', hadd2', hcond_g1] at hmono
    simp only [Pi.zero_apply] at hg2
    dsimp only [V, D, η] at hmono ⊢
    simp only [Pi.zero_apply]
    linarith
  have hη_sum : ∀ᵐ ω ∂μ, Summable (fun r ↦ η r ω) := by
    filter_upwards [hδ_sum] with ω hω
    exact hω.add (hτ_sq.mul_right (σ ^ 2))
  obtain ⟨hD_sum, hV_conv⟩ := hasm.ae_summable_and_exists_tendsto
    (ae_of_all _ fun _ ↦ summable_zero) hη_sum
  filter_upwards [hD_sum, hV_conv] with ω hDω ⟨v, hv_nonneg, hv_lim⟩
  refine ⟨hDω, ?_⟩
  have hv_zero : v = 0 := by
    by_contra hv_ne
    have hv_pos : 0 < v := lt_of_le_of_ne hv_nonneg (Ne.symm hv_ne)
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hv_lim.eventually (lt_mem_nhds (show v / 2 < v by linarith)))
    have hτ_shift : Summable (fun r ↦ τ (r + N)) := by
      refine Summable.of_nonneg_of_le (fun r ↦ (hτ_pos (r + N)).le) (fun r ↦ ?_)
        (((summable_nat_add_iff N).2 hDω).mul_left (2 / v))
      have hge : v / 2 ≤ ‖e (r + N) ω‖ ^ 2 := (hN (r + N) (Nat.le_add_left N r)).le
      have hmul : (v / 2) * τ (r + N) ≤ τ (r + N) * ‖e (r + N) ω‖ ^ 2 := by
        nlinarith [hτ_pos (r + N)]
      calc
        τ (r + N) = (2 / v) * ((v / 2) * τ (r + N)) := by field_simp [hv_pos.ne']
        _ ≤ (2 / v) * (τ (r + N) * ‖e (r + N) ω‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
    exact hτ_ns ((summable_nat_add_iff N).1 hτ_shift)
  rw [hv_zero] at hv_lim
  have hnorm_lim : Tendsto (fun r ↦ ‖e r ω‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hv_lim
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun r ↦ Real.sqrt_sq (norm_nonneg _)
  exact tendsto_zero_iff_norm_tendsto_zero.2 hnorm_lim

/-- **Robbins–Siegmund linear surrogate tracking (bounded-noise form)**: on a probability space
`(Ω, mΩ, μ)` with filtration `ℱ`, if `e : ℕ → Ω → F` is `ℱ`-adapted and $L^2(\mu)$,
`e (r + 1) ω = (1 - τ r) • e r ω + τ r • ξ r ω + δ r ω` where `0 < τ r ≤ 1`, `¬ Summable τ`,
`Summable (fun r ↦ τ r ^ 2)`, `ξ r` is $L^2(\mu)$ with
`μ[ξ r | ℱ r] =ᵐ[μ] 0` and `∀ᵐ ω ∂μ, ‖ξ r ω‖ ^ 2 ≤ σ ^ 2`, and `δ r` is `ℱ r`-measurable with
`∀ᵐ ω ∂μ, Summable (fun r ↦ ‖δ r ω‖ ^ 2 / τ r)`, then
`∀ᵐ ω ∂μ, Summable (fun r ↦ τ r * ‖e r ω‖ ^ 2) ∧ Tendsto (fun r ↦ e r ω) atTop (𝓝 0)`. -/
theorem ae_tendsto_zero_and_summable_of_linear_tracking
    {Ω F : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {e ξ δ : ℕ → Ω → F} {τ : ℕ → ℝ} {σ : ℝ}
    (he_adp : StronglyAdapted ℱ e) (he_memLp : ∀ r, MemLp (e r) 2 μ)
    (hτ_pos : ∀ r, 0 < τ r) (hτ_le : ∀ r, τ r ≤ 1)
    (hτ_ns : ¬ Summable τ) (hτ_sq : Summable (fun r ↦ τ r ^ 2))
    (hξ_memLp : ∀ r, MemLp (ξ r) 2 μ)
    (hξ_mean : ∀ r, μ[ξ r | ℱ r] =ᵐ[μ] 0)
    (hξ_bnd : ∀ r, ∀ᵐ ω ∂μ, ‖ξ r ω‖ ^ 2 ≤ σ ^ 2)
    (hδ_meas : ∀ r, StronglyMeasurable[ℱ r] (δ r))
    (hδ_sum : ∀ᵐ ω ∂μ, Summable (fun r ↦ ‖δ r ω‖ ^ 2 / τ r))
    (hrec : ∀ r ω, e (r + 1) ω = (1 - τ r) • e r ω + τ r • ξ r ω + δ r ω) :
    ∀ᵐ ω ∂μ, Summable (fun r ↦ τ r * ‖e r ω‖ ^ 2) ∧
      Tendsto (fun r ↦ e r ω) atTop (𝓝 0) := by
  refine ae_tendsto_zero_and_summable_of_linear_tracking_of_condExp_le (σ := σ)
    he_adp he_memLp hτ_pos hτ_le hτ_ns hτ_sq hξ_memLp hξ_mean (fun r ↦ ?_)
    hδ_meas hδ_sum hrec
  refine (condExp_mono (hξ_memLp r).norm.integrable_sq (integrable_const (σ ^ 2)) ?_).trans_eq
    (EventuallyEq.of_eq (condExp_const (ℱ.le r) (σ ^ 2)))
  exact hξ_bnd r

private lemma ae_tendsto_zero_and_summable_of_localized_linear_tracking
    {Ω F : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {e ξ δ : ℕ → Ω → F} {τ : ℕ → ℝ} {E_loc : ℕ → ℕ → Set Ω} {σ : ℕ → ℝ}
    (he_adp : StronglyAdapted ℱ e)
    (hτ_pos : ∀ r, 0 < τ r) (hτ_le : ∀ r, τ r ≤ 1)
    (hτ_ns : ¬ Summable τ) (hτ_sq : Summable (fun r ↦ τ r ^ 2))
    (hE_meas : ∀ K r, MeasurableSet[ℱ r] (E_loc K r))
    (hE_exhaust : ∀ᵐ ω ∂μ, ∃ K : ℕ, ∀ r, ω ∈ E_loc K r)
    (he0_memLp : ∀ K, MemLp ((E_loc K 0).indicator (e 0)) 2 μ)
    (hξ_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (ξ r))
    (hξ_ind_memLp : ∀ K r, MemLp ((E_loc K r).indicator (ξ r)) 2 μ)
    (hξ_ind_mean : ∀ K r, μ[(E_loc K r).indicator (ξ r) | ℱ r] =ᵐ[μ] 0)
    (hξ_ind_var : ∀ K r,
      μ[fun ω ↦ ‖(E_loc K r).indicator (ξ r) ω‖ ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ K ^ 2)
    (hδ_meas : ∀ r, StronglyMeasurable[ℱ r] (δ r))
    (hδ_ind_memLp : ∀ K r, MemLp ((E_loc K r).indicator (δ r)) 2 μ)
    (hδ_sum : ∀ᵐ ω ∂μ, Summable (fun r ↦ ‖δ r ω‖ ^ 2 / τ r))
    (hrec : ∀ r ω, e (r + 1) ω = (1 - τ r) • e r ω + τ r • ξ r ω + δ r ω) :
    ∀ᵐ ω ∂μ, Summable (fun r ↦ τ r * ‖e r ω‖ ^ 2) ∧
      Tendsto (fun r ↦ e r ω) atTop (𝓝 0) := by
  let e_K : ℕ → ℕ → Ω → F := fun K ↦ Nat.rec
    ((E_loc K 0).indicator (e 0))
    (fun r prev ω ↦ (1 - τ r) • prev ω +
      (E_loc K r).indicator (fun ω' ↦ τ r • ξ r ω' + δ r ω') ω)
  have he_K_adp : ∀ K, StronglyAdapted ℱ (e_K K) := by
    intro K r
    induction r with
    | zero => exact (he_adp 0).indicator (hE_meas K 0)
    | succ k ih =>
      have hξ_ind : StronglyMeasurable[ℱ (k + 1)]
          ((E_loc K k).indicator (fun ω ↦ τ k • ξ k ω)) :=
        ((hξ_meas k).const_smul (τ k)).indicator (ℱ.mono k.le_succ _ (hE_meas K k))
      have hδ_ind : StronglyMeasurable[ℱ (k + 1)] ((E_loc K k).indicator (δ k)) :=
        ((hδ_meas k).indicator (hE_meas K k)).mono (ℱ.mono k.le_succ)
      have hstep : e_K K (k + 1) = fun ω ↦ (1 - τ k) • e_K K k ω +
          (E_loc K k).indicator (fun ω ↦ τ k • ξ k ω) ω +
          (E_loc K k).indicator (δ k) ω := by
        ext ω; dsimp only [e_K]; by_cases hω : ω ∈ E_loc K k <;> simp [hω, add_assoc]
      rw [hstep]
      exact ((ih.mono (ℱ.mono k.le_succ)).const_smul (1 - τ k)).add hξ_ind |>.add hδ_ind
  have he_K_memLp : ∀ K r, MemLp (e_K K r) 2 μ := by
    intro K r
    induction r with
    | zero => exact he0_memLp K
    | succ k ih =>
      have hstep : e_K K (k + 1) = fun ω ↦ (1 - τ k) • e_K K k ω +
          τ k • ((E_loc K k).indicator (ξ k) ω) + (E_loc K k).indicator (δ k) ω := by
        ext ω; dsimp only [e_K]; by_cases hω : ω ∈ E_loc K k <;> simp [hω, add_assoc]
      rw [hstep]
      exact ((ih.const_smul (1 - τ k)).add ((hξ_ind_memLp K k).const_smul (τ k))).add
        (hδ_ind_memLp K k)
  have he_K_conv : ∀ K : ℕ, ∀ᵐ ω ∂μ,
      Summable (fun r ↦ τ r * ‖e_K K r ω‖ ^ 2) ∧ Tendsto (fun r ↦ e_K K r ω) atTop (𝓝 0) := by
    intro K
    refine ae_tendsto_zero_and_summable_of_linear_tracking_of_condExp_le
      (he_K_adp K) (he_K_memLp K) hτ_pos hτ_le hτ_ns hτ_sq
      (hξ_ind_memLp K) (hξ_ind_mean K) (hξ_ind_var K)
      (fun r ↦ (hδ_meas r).indicator (hE_meas K r))
      (?_) (fun r ω ↦ ?_)
    · filter_upwards [hδ_sum] with ω hω
      refine Summable.of_nonneg_of_le (fun r ↦ div_nonneg (sq_nonneg _) (hτ_pos r).le)
        (fun r ↦ ?_) hω
      by_cases hmem : ω ∈ E_loc K r
      · rw [indicator_of_mem hmem]
      · simp [hmem, div_nonneg (sq_nonneg _) (hτ_pos r).le]
    · change (1 - τ r) • e_K K r ω +
        (E_loc K r).indicator (fun ω' ↦ τ r • ξ r ω' + δ r ω') ω = _
      by_cases hmem : ω ∈ E_loc K r <;> simp [hmem, add_assoc]
  filter_upwards [ae_all_iff.2 he_K_conv, hE_exhaust] with ω hK ⟨K, hall⟩
  have heq : ∀ r, e r ω = e_K K r ω := by
    intro r
    induction r with
    | zero => exact (indicator_of_mem (hall 0) (e 0)).symm
    | succ m ihm =>
      change e (m + 1) ω = (1 - τ m) • e_K K m ω +
        (E_loc K m).indicator (fun ω' ↦ τ m • ξ m ω' + δ m ω') ω
      rw [← ihm, indicator_of_mem (hall m), hrec m ω]
      abel
  simpa only [heq] using hK K

section QuadSurrogateTracking

private lemma stronglyMeasurable_of_hx0_hx_succ {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} [TopologicalSpace E] {x : ℕ → Ω → E}
    (hx0 : StronglyMeasurable[ℱ 0] (x 0))
    (hx_succ : ∀ r, StronglyMeasurable[ℱ r] (x (r + 1))) (r : ℕ) :
    StronglyMeasurable[ℱ r] (x r) := by
  cases r with
  | zero => exact hx0
  | succ k => exact (hx_succ k).mono (ℱ.mono k.le_succ)

private lemma stronglyMeasurable_comp_on {Ω E G : Type*} {m : MeasurableSpace Ω}
    [MetricSpace E] [TopologicalSpace G]
    {S : Set E} {g : E → G} {u : Ω → E}
    (hg : ContinuousOn g S) (hu_meas : StronglyMeasurable[m] u) (hu_mem : ∀ ω, u ω ∈ S) :
    StronglyMeasurable[m] (fun ω ↦ g (u ω)) := by
  have hsub : StronglyMeasurable[m] (fun ω ↦ (⟨u ω, hu_mem ω⟩ : S)) :=
    (Embedding.comp_stronglyMeasurable_iff IsEmbedding.subtypeVal).1 hu_meas
  exact (continuousOn_iff_continuous_domRestrict.1 hg).comp_stronglyMeasurable hsub

private lemma stronglyMeasurable_quadSurrogateCoeff {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ε : ℝ) (τ : ℕ → ℝ) (p₀ : E) {x g : ℕ → Ω → E}
    (hx0 : StronglyMeasurable[ℱ 0] (x 0))
    (hx_succ : ∀ r, StronglyMeasurable[ℱ r] (x (r + 1)))
    (hg : ∀ r, StronglyMeasurable[ℱ (r + 1)] (g r)) (r : ℕ) :
    StronglyMeasurable[ℱ r] (fun ω ↦ quadSurrogateCoeff ε τ p₀ (x · ω) (g · ω) r) := by
  induction r with
  | zero => simpa only [quadSurrogateCoeff_zero] using stronglyMeasurable_const
  | succ k ih =>
    have hx_k : StronglyMeasurable[ℱ (k + 1)] (x k) :=
      (stronglyMeasurable_of_hx0_hx_succ hx0 hx_succ k).mono (ℱ.mono k.le_succ)
    have hcoeff : (fun ω ↦ quadSurrogateCoeff ε τ p₀ (x · ω) (g · ω) (k + 1)) =
        fun ω ↦ (1 - τ k) • quadSurrogateCoeff ε τ p₀ (x · ω) (g · ω) k +
          τ k • (g k ω - (2 * ε) • x k ω) :=
      funext fun ω ↦ quadSurrogateCoeff_succ ε τ p₀ (x · ω) (g · ω) k
    rw [hcoeff]
    exact ((ih.mono (ℱ.mono k.le_succ)).const_smul (1 - τ k)).add
      (((hg k).sub (hx_k.const_smul (2 * ε))).const_smul (τ k))

private lemma stronglyMeasurable_quadSurrogateConst {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ε : ℝ) (τ : ℕ → ℝ) (q₀ : ℝ) {x : ℕ → Ω → E} {v : ℕ → Ω → ℝ} {g : ℕ → Ω → E}
    (hx0 : StronglyMeasurable[ℱ 0] (x 0))
    (hx_succ : ∀ r, StronglyMeasurable[ℱ r] (x (r + 1)))
    (hv : ∀ r, StronglyMeasurable[ℱ (r + 1)] (v r))
    (hg : ∀ r, StronglyMeasurable[ℱ (r + 1)] (g r)) (r : ℕ) :
    StronglyMeasurable[ℱ r] (fun ω ↦ quadSurrogateConst ε τ q₀ (x · ω) (v · ω) (g · ω) r) := by
  induction r with
  | zero => simpa only [quadSurrogateConst_zero] using stronglyMeasurable_const
  | succ k ih =>
    have hx_k : StronglyMeasurable[ℱ (k + 1)] (x k) :=
      (stronglyMeasurable_of_hx0_hx_succ hx0 hx_succ k).mono (ℱ.mono k.le_succ)
    have hconst : (fun ω ↦ quadSurrogateConst ε τ q₀ (x · ω) (v · ω) (g · ω) (k + 1)) =
        fun ω ↦ (1 - τ k) * quadSurrogateConst ε τ q₀ (x · ω) (v · ω) (g · ω) k +
          τ k * (v k ω - ⟪g k ω, x k ω⟫_ℝ + ε * ‖x k ω‖ ^ 2) :=
      funext fun ω ↦ quadSurrogateConst_succ ε τ q₀ (x · ω) (v · ω) (g · ω) k
    rw [hconst]
    have hinner : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ ⟪g k ω, x k ω⟫_ℝ) :=
      continuous_inner.comp_stronglyMeasurable ((hg k).prodMk hx_k)
    have hnorm : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ ε * ‖x k ω‖ ^ 2) :=
      ((continuous_norm.pow 2).comp_stronglyMeasurable hx_k).const_mul ε
    exact ((ih.mono (ℱ.mono k.le_succ)).const_mul (1 - τ k)).add
      (((hv k).sub hinner |>.add hnorm).const_mul (τ k))

private lemma memLp_const_indicator_of_norm_le {α G : Type*} {mα : MeasurableSpace α}
    {ν : Measure α} [IsFiniteMeasure ν] [NormedAddCommGroup G]
    {s : Set α} (hs : MeasurableSet s) {f : α → G}
    (hf_meas : AEStronglyMeasurable f ν) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ ω ∈ s, ‖f ω‖ ≤ C) :
    MemLp (s.indicator f) 2 ν := by
  refine (memLp_const C (p := 2) (μ := ν)).mono' (hf_meas.indicator hs)
    (ae_of_all _ fun ω ↦ ?_)
  by_cases hω : ω ∈ s
  · rw [indicator_of_mem hω]; exact hbdd ω hω
  · rw [indicator_of_notMem hω, norm_zero]; exact hC

private lemma summable_of_le_const_mul_of_tendsto_zero {a b : ℕ → ℝ}
    (ha_nonneg : ∀ r, 0 ≤ a r) (hb_nonneg : ∀ r, 0 ≤ b r)
    (ha_sum : Summable a) (hb_lim : Tendsto b atTop (𝓝 0)) :
    Summable (fun r ↦ b r * a r) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hb_lim.eventually (gt_mem_nhds zero_lt_one))
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le
    (fun r ↦ mul_nonneg (hb_nonneg (r + N)) (ha_nonneg (r + N)))
    (fun r ↦ ?_) ((summable_nat_add_iff N).2 ha_sum)
  exact mul_le_of_le_one_left (ha_nonneg (r + N)) (hN (r + N) (Nat.le_add_left N r)).le

/-- **Almost-sure quadratic surrogate tracking on a convex set**: for `ε < 0` and a function
`f : E → ℝ` differentiable on a convex set `S : Set E` with `L`-Lipschitz gradient on `S`, if
iterates `x r ω ∈ S` are predictable (`x 0` is `ℱ 0`-measurable and `x (r + 1)` is
`ℱ r`-measurable), stochastic evaluations and gradients `(v r, g r)` are `ℱ (r + 1)`-measurable,
$L^2(\mu)$, unbiased, and have bounded conditional variance, `∑ τ r = ∞`, `∑ τ r ^ 2 < ∞`, and
`∑ ‖x (r + 1) - x r‖ ^ 2 / τ r < ∞` a.s., then almost surely:
1. the surrogate gradient error `gradient f_r (x r) - gradient f (x r)` tends to `0` and is
   `τ`-weighted square-summable;
2. the surrogate value error `f_r (x r) - f (x r)` tends to `0` and is `τ`-weighted
   square-summable;
3. whenever the sample path `r ↦ x r ω` is bounded, `f_r` approximates
   `y ↦ f (x r ω) + ⟪gradient f (x r ω), y - x r ω⟫_ℝ + ε * ‖y - x r ω‖ ^ 2` uniformly on any
   nonempty bounded set `K : Set E`. -/
theorem tendsto_ae_quadSurrogate_trackingOn
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} (hS : Convex ℝ S)
    {f : E → ℝ} {L ε q₀ σ_v σ_g : ℝ} {p₀ : E} {τ : ℕ → ℝ}
    {x : ℕ → Ω → E} {v : ℕ → Ω → ℝ} {g : ℕ → Ω → E}
    (hε : ε < 0)
    (hf_diff : ∀ y ∈ S, DifferentiableAt ℝ f y)
    (hf_lip : ∀ y ∈ S, ∀ z ∈ S, ‖gradient f y - gradient f z‖ ≤ L * ‖y - z‖)
    (hτ_pos : ∀ r, 0 < τ r) (hτ_le : ∀ r, τ r ≤ 1)
    (hτ_ns : ¬ Summable τ) (hτ_sq : Summable (fun r ↦ τ r ^ 2))
    (hx_mem : ∀ r ω, x r ω ∈ S)
    (hx0_meas : StronglyMeasurable[ℱ 0] (x 0))
    (hx_succ_meas : ∀ r, StronglyMeasurable[ℱ r] (x (r + 1)))
    (hv_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (v r))
    (hg_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (g r))
    (hv_memLp : ∀ r, MemLp (v r) 2 μ)
    (hg_memLp : ∀ r, MemLp (g r) 2 μ)
    (hv_unbiased : ∀ r, μ[v r | ℱ r] =ᵐ[μ] fun ω ↦ f (x r ω))
    (hg_unbiased : ∀ r, μ[g r | ℱ r] =ᵐ[μ] fun ω ↦ gradient f (x r ω))
    (hv_var : ∀ r, μ[fun ω ↦ |v r ω - f (x r ω)| ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_v ^ 2)
    (hg_var : ∀ r, μ[fun ω ↦ ‖g r ω - gradient f (x r ω)‖ ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_g ^ 2)
    (hx_step_sum : ∀ᵐ ω ∂μ, Summable (fun r ↦ ‖x (r + 1) ω - x r ω‖ ^ 2 / τ r)) :
    ∀ᵐ ω ∂μ,
      (Summable (fun r ↦
          τ r * ‖gradient (quadSurrogateEval ε τ p₀ q₀ (x · ω) (v · ω) (g · ω) r) (x r ω) -
            gradient f (x r ω)‖ ^ 2) ∧
        Tendsto (fun r ↦
          gradient (quadSurrogateEval ε τ p₀ q₀ (x · ω) (v · ω) (g · ω) r) (x r ω) -
            gradient f (x r ω)) atTop (𝓝 0)) ∧
      (Summable (fun r ↦
          τ r * (quadSurrogateEval ε τ p₀ q₀ (x · ω) (v · ω) (g · ω) r (x r ω) -
            f (x r ω)) ^ 2) ∧
        Tendsto (fun r ↦
          quadSurrogateEval ε τ p₀ q₀ (x · ω) (v · ω) (g · ω) r (x r ω) -
            f (x r ω)) atTop (𝓝 0)) ∧
      (Bornology.IsBounded (Set.range (x · ω)) →
        ∀ K : Set E, K.Nonempty → Bornology.IsBounded K →
          Tendsto (fun r ↦ sSup ((fun y ↦
            |quadSurrogateEval ε τ p₀ q₀ (x · ω) (v · ω) (g · ω) r y -
              (f (x r ω) + ⟪gradient f (x r ω), y - x r ω⟫_ℝ +
                ε * ‖y - x r ω‖ ^ 2)|) '' K)) atTop (𝓝 0)) := by
  by_cases hΩ : Nonempty Ω; swap
  · filter_upwards with ω
    exact False.elim (hΩ ⟨ω⟩)
  obtain ⟨ω₀⟩ := hΩ
  let x₀ : E := x 0 ω₀
  have hx₀ : x₀ ∈ S := hx_mem 0 ω₀
  let L₀ : ℝ := max L 0
  have hL₀_nonneg : 0 ≤ L₀ := le_max_right L 0
  have hf_lip' : ∀ y ∈ S, ∀ z ∈ S, ‖gradient f y - gradient f z‖ ≤ L₀ * ‖y - z‖ := fun y hy z hz ↦
    (hf_lip y hy z hz).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
  have hf_cont : ContinuousOn f S := fun y hy ↦ (hf_diff y hy).continuousAt.continuousWithinAt
  have hgf_cont : ContinuousOn (gradient f) S := by
    refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal L)
      fun y hy z hz ↦ ?_).continuousOn
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal']
    exact hf_lip' y hy z hz
  have hx_meas : ∀ r, StronglyMeasurable[ℱ r] (x r) :=
    stronglyMeasurable_of_hx0_hx_succ hx0_meas hx_succ_meas
  have hfx_meas : ∀ r, StronglyMeasurable[ℱ r] (fun ω ↦ f (x r ω)) := fun r ↦
    stronglyMeasurable_comp_on hf_cont (hx_meas r) (hx_mem r)
  have hgfx_meas : ∀ r, StronglyMeasurable[ℱ r] (fun ω ↦ gradient f (x r ω)) := fun r ↦
    stronglyMeasurable_comp_on hgf_cont (hx_meas r) (hx_mem r)
  have hfx_memLp : ∀ r, MemLp (fun ω ↦ f (x r ω)) 2 μ := fun r ↦
    ((hv_memLp r).condExp one_le_two).ae_eq (hv_unbiased r)
  have hgfx_memLp : ∀ r, MemLp (fun ω ↦ gradient f (x r ω)) 2 μ := fun r ↦
    ((hg_memLp r).condExp one_le_two).ae_eq (hg_unbiased r)
  have hv_err_memLp : ∀ r, MemLp (fun ω ↦ v r ω - f (x r ω)) 2 μ := fun r ↦
    (hv_memLp r).sub (hfx_memLp r)
  have hg_err_memLp : ∀ r, MemLp (fun ω ↦ g r ω - gradient f (x r ω)) 2 μ := fun r ↦
    (hg_memLp r).sub (hgfx_memLp r)
  have hv_err_mean : ∀ r, μ[fun ω ↦ v r ω - f (x r ω) | ℱ r] =ᵐ[μ] 0 := by
    intro r
    have hsub := condExp_sub (μ := μ) ((hv_memLp r).integrable one_le_two)
      ((hfx_memLp r).integrable one_le_two) (ℱ r)
    have hself : μ[fun ω ↦ f (x r ω) | ℱ r] = fun ω ↦ f (x r ω) :=
      condExp_of_stronglyMeasurable (ℱ.le r) (hfx_meas r) ((hfx_memLp r).integrable one_le_two)
    filter_upwards [hsub, hv_unbiased r] with ω hω1 hω2
    simp only [Pi.sub_apply] at hω1
    rw [hself, hω2, sub_self] at hω1
    exact hω1
  have hg_err_mean : ∀ r, μ[fun ω ↦ g r ω - gradient f (x r ω) | ℱ r] =ᵐ[μ] 0 := by
    intro r
    have hsub := condExp_sub (μ := μ) ((hg_memLp r).integrable one_le_two)
      ((hgfx_memLp r).integrable one_le_two) (ℱ r)
    have hself : μ[fun ω ↦ gradient f (x r ω) | ℱ r] = fun ω ↦ gradient f (x r ω) :=
      condExp_of_stronglyMeasurable (ℱ.le r) (hgfx_meas r) ((hgfx_memLp r).integrable one_le_two)
    filter_upwards [hsub, hg_unbiased r] with ω hω1 hω2
    simp only [Pi.sub_apply] at hω1
    rw [hself, hω2, sub_self] at hω1
    exact hω1
  let p_fun : ℕ → Ω → E := fun r ω ↦ quadSurrogateCoeff ε τ p₀ (x · ω) (g · ω) r
  let q_fun : ℕ → Ω → ℝ := fun r ω ↦ quadSurrogateConst ε τ q₀ (x · ω) (v · ω) (g · ω) r
  have hp_meas : ∀ r, StronglyMeasurable[ℱ r] (p_fun r) :=
    stronglyMeasurable_quadSurrogateCoeff ε τ p₀ hx0_meas hx_succ_meas hg_meas
  have hq_meas : ∀ r, StronglyMeasurable[ℱ r] (q_fun r) :=
    stronglyMeasurable_quadSurrogateConst ε τ q₀ hx0_meas hx_succ_meas hv_meas hg_meas
  let e_grad : ℕ → Ω → E := fun r ω ↦
    gradient (quadSurrogateEval ε τ p₀ q₀ (x · ω) (v · ω) (g · ω) r) (x r ω) -
      gradient f (x r ω)
  let e_val : ℕ → Ω → ℝ := fun r ω ↦
    quadSurrogateEval ε τ p₀ q₀ (x · ω) (v · ω) (g · ω) r (x r ω) - f (x r ω)
  have he_grad_eq : ∀ r ω, e_grad r ω = (2 * ε) • x r ω + p_fun r ω - gradient f (x r ω) := by
    intro r ω; dsimp only [e_grad, p_fun]; rw [gradient_quadSurrogateEval]
  have he_val_eq : ∀ r ω, e_val r ω =
      ε * ‖x r ω‖ ^ 2 + ⟪p_fun r ω, x r ω⟫_ℝ + q_fun r ω - f (x r ω) := by
    intro r ω; dsimp only [e_val, p_fun, q_fun]; rw [quadSurrogateEval_eq_quadratic]
  have he_grad_meas : ∀ r, StronglyMeasurable[ℱ r] (e_grad r) := fun r ↦ by
    have heq : e_grad r = fun ω ↦ (2 * ε) • x r ω + p_fun r ω - gradient f (x r ω) :=
      funext (he_grad_eq r)
    rw [heq]; exact (((hx_meas r).const_smul (2 * ε)).add (hp_meas r)).sub (hgfx_meas r)
  have he_val_meas : ∀ r, StronglyMeasurable[ℱ r] (e_val r) := fun r ↦ by
    have heq : e_val r = fun ω ↦ ε * ‖x r ω‖ ^ 2 + ⟪p_fun r ω, x r ω⟫_ℝ + q_fun r ω - f (x r ω) :=
      funext (he_val_eq r)
    rw [heq]
    exact ((((continuous_norm.pow 2).comp_stronglyMeasurable (hx_meas r)).const_mul ε).add
      (continuous_inner.comp_stronglyMeasurable ((hp_meas r).prodMk (hx_meas r)))).add
      (hq_meas r) |>.sub (hfx_meas r)
  let E_loc : ℕ → ℕ → Set Ω := fun K r ↦
    {ω | ‖x 0 ω‖ ≤ (K : ℝ) ∧ ∀ j ≤ r, ‖x (j + 1) ω - x j ω‖ ≤ (K : ℝ)}
  have hE_loc_meas : ∀ K r, MeasurableSet[ℱ r] (E_loc K r) := by
    intro K r
    have h0 : MeasurableSet[ℱ r] {ω | ‖x 0 ω‖ ≤ (K : ℝ)} :=
      measurableSet_le (continuous_norm.comp_stronglyMeasurable
        ((hx_meas 0).mono (ℱ.mono (Nat.zero_le r)))).measurable measurable_const
    have hall : MeasurableSet[ℱ r] (⋂ j ∈ Finset.range (r + 1),
        {ω | ‖x (j + 1) ω - x j ω‖ ≤ (K : ℝ)}) := by
      refine Finset.measurableSet_biInter _ fun j hj ↦ ?_
      have hjr : j ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hdiff : StronglyMeasurable[ℱ r] (fun ω ↦ x (j + 1) ω - x j ω) :=
        ((hx_succ_meas j).mono (ℱ.mono hjr)).sub ((hx_meas j).mono (ℱ.mono hjr))
      exact measurableSet_le (continuous_norm.comp_stronglyMeasurable hdiff).measurable
        measurable_const
    have heq : E_loc K r = {ω | ‖x 0 ω‖ ≤ (K : ℝ)} ∩
        ⋂ j ∈ Finset.range (r + 1), {ω | ‖x (j + 1) ω - x j ω‖ ≤ (K : ℝ)} := by
      ext ω; simp [E_loc, Finset.mem_range]
    rw [heq]; exact h0.inter hall
  have hE_loc_anti : ∀ K r, E_loc K (r + 1) ⊆ E_loc K r := fun K r ω hω ↦
    ⟨hω.1, fun j hj ↦ hω.2 j (hj.trans r.le_succ)⟩
  have hstep_sq_of_sum : ∀ {ω}, Summable (fun r ↦ ‖x (r + 1) ω - x r ω‖ ^ 2 / τ r) →
      Tendsto (fun r ↦ ‖x (r + 1) ω - x r ω‖ ^ 2) atTop (𝓝 0) := by
    intro ω hstep
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun r ↦ ?_) hstep.tendsto_atTop_zero
    calc
      ‖x (r + 1) ω - x r ω‖ ^ 2
        = (‖x (r + 1) ω - x r ω‖ ^ 2 / τ r) * τ r := by rw [div_mul_cancel₀ _ (hτ_pos r).ne']
      _ ≤ (‖x (r + 1) ω - x r ω‖ ^ 2 / τ r) * 1 :=
          mul_le_mul_of_nonneg_left (hτ_le r) (div_nonneg (sq_nonneg _) (hτ_pos r).le)
      _ = ‖x (r + 1) ω - x r ω‖ ^ 2 / τ r := mul_one _
  have hE_loc_exhaust : ∀ᵐ ω ∂μ, ∃ K : ℕ, ∀ r, ω ∈ E_loc K r := by
    filter_upwards [hx_step_sum] with ω hstep
    have hstep_norm : Tendsto (fun r ↦ ‖x (r + 1) ω - x r ω‖) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp (hstep_sq_of_sum hstep)
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun r ↦ Real.sqrt_sq (norm_nonneg _)
    obtain ⟨B, hB⟩ := hstep_norm.bddAbove_range
    obtain ⟨K, hK_ge⟩ := exists_nat_ge (max ‖x 0 ω‖ B)
    exact ⟨K, fun r ↦ ⟨(le_max_left _ _).trans hK_ge, fun j _ ↦
      (hB (Set.mem_range_self j)).trans ((le_max_right _ _).trans hK_ge)⟩⟩
  have hseg : ∀ r ω, ∀ t ∈ Icc (0 : ℝ) 1, x r ω + t • (x (r + 1) ω - x r ω) ∈ S := by
    intro r ω t ht
    have hconv : (1 - t) • x r ω + t • x (r + 1) ω ∈ S :=
      hS (hx_mem r ω) (hx_mem (r + 1) ω) (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    have heq : (1 - t) • x r ω + t • x (r + 1) ω = x r ω + t • (x (r + 1) ω - x r ω) := by module
    rwa [heq] at hconv
  -- Gradient error tracking
  let δ_grad : ℕ → Ω → E := fun r ω ↦
    (2 * ε) • (x (r + 1) ω - x r ω) + (gradient f (x r ω) - gradient f (x (r + 1) ω))
  have hδ_grad_meas : ∀ r, StronglyMeasurable[ℱ r] (δ_grad r) := fun r ↦
    (((hx_succ_meas r).sub (hx_meas r)).const_smul (2 * ε)).add
      ((hgfx_meas r).sub (stronglyMeasurable_comp_on hgf_cont (hx_succ_meas r) (hx_mem (r + 1))))
  have hδ_grad_norm : ∀ r ω, ‖δ_grad r ω‖ ≤ (2 * (-ε) + L₀) * ‖x (r + 1) ω - x r ω‖ := by
    intro r ω
    dsimp only [δ_grad]
    calc
      ‖(2 * ε) • (x (r + 1) ω - x r ω) + (gradient f (x r ω) - gradient f (x (r + 1) ω))‖
        ≤ ‖(2 * ε) • (x (r + 1) ω - x r ω)‖ +
            ‖gradient f (x r ω) - gradient f (x (r + 1) ω)‖ := norm_add_le _ _
      _ ≤ (2 * (-ε)) * ‖x (r + 1) ω - x r ω‖ + L₀ * ‖x r ω - x (r + 1) ω‖ := by
          rw [norm_smul, Real.norm_of_nonpos (by linarith)]
          gcongr
          · ring_nf; exact le_rfl
          · exact hf_lip' (x r ω) (hx_mem r ω) (x (r + 1) ω) (hx_mem (r + 1) ω)
      _ = (2 * (-ε) + L₀) * ‖x (r + 1) ω - x r ω‖ := by rw [norm_sub_rev]; ring
  have h_eg_ind_memLp : ∀ K r, MemLp ((E_loc K r).indicator (e_grad r)) 2 μ := by
    intro K r
    induction r with
    | zero =>
      let C₀ : ℝ := (2 * (-ε) + L₀) * (K : ℝ) + (2 * (-ε) + L₀) * ‖x₀‖ +
        ‖p₀‖ + ‖gradient f x₀‖
      have hC₀ : 0 ≤ C₀ := by
        dsimp only [C₀]
        have hpos : 0 ≤ 2 * (-ε) + L₀ := by linarith
        positivity
      refine memLp_const_indicator_of_norm_le (ℱ.le 0 _ (hE_loc_meas K 0))
        ((he_grad_meas 0).mono (ℱ.le 0)).aestronglyMeasurable hC₀ fun ω hω ↦ ?_
      rw [he_grad_eq 0 ω]
      have hp0 : p_fun 0 ω = p₀ := quadSurrogateCoeff_zero ε τ p₀ _ _
      rw [hp0]
      have hdiff_grad : ‖gradient f (x 0 ω) - gradient f x₀‖ ≤ L₀ * ‖x 0 ω - x₀‖ :=
        hf_lip' (x 0 ω) (hx_mem 0 ω) x₀ hx₀
      have htri : ‖x 0 ω - x₀‖ ≤ (K : ℝ) + ‖x₀‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact hω.1)
      have hgrad_le : ‖gradient f (x 0 ω)‖ ≤ L₀ * ((K : ℝ) + ‖x₀‖) + ‖gradient f x₀‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub (gradient f (x 0 ω)) (gradient f x₀) 0
        simp only [sub_zero] at this; nlinarith
      calc
        ‖(2 * ε) • x 0 ω + p₀ - gradient f (x 0 ω)‖
          ≤ ‖(2 * ε) • x 0 ω‖ + ‖p₀‖ + ‖gradient f (x 0 ω)‖ := by
            have h1 := norm_sub_le ((2 * ε) • x 0 ω + p₀) (gradient f (x 0 ω))
            have h2 := norm_add_le ((2 * ε) • x 0 ω) p₀
            linarith
        _ ≤ (2 * (-ε)) * (K : ℝ) + ‖p₀‖ + (L₀ * ((K : ℝ) + ‖x₀‖) + ‖gradient f x₀‖) := by
            rw [norm_smul, Real.norm_of_nonpos (by linarith)]
            nlinarith [hω.1]
        _ ≤ C₀ := by dsimp only [C₀]; nlinarith [norm_nonneg x₀]
    | succ m ihm =>
      have hEm : NullMeasurableSet (E_loc K m) μ := (ℱ.le m _ (hE_loc_meas K m)).nullMeasurableSet
      have hξm : MemLp ((E_loc K m).indicator (fun ω ↦ g m ω - gradient f (x m ω))) 2 μ :=
        (hg_err_memLp m).indicator hEm
      have hδm : MemLp ((E_loc K m).indicator (δ_grad m)) 2 μ := by
        have hpos : 0 ≤ (2 * (-ε) + L₀) * (K : ℝ) := by
          have h1 : 0 ≤ 2 * (-ε) + L₀ := by linarith
          positivity
        refine memLp_const_indicator_of_norm_le (ℱ.le m _ (hE_loc_meas K m))
          ((hδ_grad_meas m).mono (ℱ.le m)).aestronglyMeasurable hpos fun ω hω ↦ ?_
        exact (hδ_grad_norm m ω).trans
          (mul_le_mul_of_nonneg_left (hω.2 m le_rfl) (by linarith))
      have hsum := ((ihm.const_smul (1 - τ m)).add (hξm.const_smul (τ m))).add hδm
      have heq : (E_loc K (m + 1)).indicator (e_grad (m + 1)) =
          (E_loc K (m + 1)).indicator (fun ω ↦
            (1 - τ m) • ((E_loc K m).indicator (e_grad m) ω) +
            τ m • ((E_loc K m).indicator (fun ω' ↦ g m ω' - gradient f (x m ω')) ω) +
            (E_loc K m).indicator (δ_grad m) ω) := by
        ext ω
        by_cases hω : ω ∈ E_loc K (m + 1)
        · have hm := hE_loc_anti K m hω
          simp only [indicator_of_mem hω, indicator_of_mem hm]
          rw [he_grad_eq (m + 1) ω, he_grad_eq m ω]
          dsimp only [p_fun, δ_grad]
          rw [quadSurrogateCoeff_succ]; module
        · simp [hω]
      rw [heq]
      exact hsum.indicator (ℱ.le (m + 1) _ (hE_loc_meas K (m + 1))).nullMeasurableSet
  have he_grad_ae : ∀ᵐ ω ∂μ,
      Summable (fun r ↦ τ r * ‖e_grad r ω‖ ^ 2) ∧ Tendsto (fun r ↦ e_grad r ω) atTop (𝓝 0) := by
    refine ae_tendsto_zero_and_summable_of_localized_linear_tracking (σ := fun _ ↦ σ_g)
      he_grad_meas hτ_pos hτ_le hτ_ns hτ_sq hE_loc_meas hE_loc_exhaust
      (fun K ↦ h_eg_ind_memLp K 0)
      (fun r ↦ (hg_meas r).sub ((hgfx_meas r).mono (ℱ.mono r.le_succ)))
      (fun K r ↦ (hg_err_memLp r).indicator (ℱ.le r _ (hE_loc_meas K r)).nullMeasurableSet)
      (fun K r ↦ condExp_indicator_eq_zero (hE_loc_meas K r)
        ((hg_err_memLp r).integrable one_le_two) (hg_err_mean r))
      (fun K r ↦ ?_) hδ_grad_meas
      (fun K r ↦ ?_) (?_) (fun r ω ↦ ?_)
    · convert condExp_indicator_sq_le (hE_loc_meas K r) (sq_nonneg σ_g)
        (hg_err_memLp r).norm.integrable_sq (hg_var r) using 2
      ext ω
      by_cases hω : ω ∈ E_loc K r <;> simp [hω]
    · have hpos : 0 ≤ (2 * (-ε) + L₀) * (K : ℝ) :=
        mul_nonneg (by linarith) (Nat.cast_nonneg K)
      refine memLp_const_indicator_of_norm_le (ℱ.le r _ (hE_loc_meas K r))
        ((hδ_grad_meas r).mono (ℱ.le r)).aestronglyMeasurable hpos fun ω hω ↦ ?_
      exact (hδ_grad_norm r ω).trans (mul_le_mul_of_nonneg_left (hω.2 r le_rfl) (by linarith))
    · filter_upwards [hx_step_sum] with ω hω
      refine Summable.of_nonneg_of_le (fun r ↦ div_nonneg (sq_nonneg _) (hτ_pos r).le)
        (fun r ↦ ?_) (hω.mul_left ((2 * (-ε) + L₀) ^ 2))
      have hsq : ‖δ_grad r ω‖ ^ 2 ≤ ((2 * (-ε) + L₀) * ‖x (r + 1) ω - x r ω‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hδ_grad_norm r ω) 2
      calc
        ‖δ_grad r ω‖ ^ 2 / τ r
          ≤ ((2 * (-ε) + L₀) ^ 2 * ‖x (r + 1) ω - x r ω‖ ^ 2) / τ r := by
            rw [mul_pow] at hsq
            exact div_le_div_of_nonneg_right hsq (hτ_pos r).le
        _ = (2 * (-ε) + L₀) ^ 2 * (‖x (r + 1) ω - x r ω‖ ^ 2 / τ r) := mul_div_assoc _ _ _
    · rw [he_grad_eq (r + 1) ω, he_grad_eq r ω]
      dsimp only [p_fun, δ_grad]
      rw [quadSurrogateCoeff_succ]
      simp only [Pi.sub_apply, smul_add, smul_sub, sub_smul, one_smul, mul_smul]
      abel_nf
  -- Value error tracking
  let ξ_val : ℕ → Ω → ℝ := fun r ω ↦
    (v r ω - f (x r ω)) + ⟪g r ω - gradient f (x r ω), x (r + 1) ω - x r ω⟫_ℝ
  let δ_val : ℕ → Ω → ℝ := fun r ω ↦
    (1 - τ r) * ⟪e_grad r ω, x (r + 1) ω - x r ω⟫_ℝ + ε * ‖x (r + 1) ω - x r ω‖ ^ 2 -
      (f (x (r + 1) ω) - f (x r ω) - ⟪gradient f (x r ω), x (r + 1) ω - x r ω⟫_ℝ)
  have hδ_val_meas : ∀ r, StronglyMeasurable[ℱ r] (δ_val r) := fun r ↦ by
    have hfx_succ : StronglyMeasurable[ℱ r] (fun ω ↦ f (x (r + 1) ω)) :=
      stronglyMeasurable_comp_on hf_cont (hx_succ_meas r) (hx_mem (r + 1))
    have h1 : StronglyMeasurable[ℱ r]
        (fun ω ↦ (1 - τ r) * ⟪e_grad r ω, x (r + 1) ω - x r ω⟫_ℝ) :=
      (continuous_inner.comp_stronglyMeasurable
        ((he_grad_meas r).prodMk ((hx_succ_meas r).sub (hx_meas r)))).const_mul (1 - τ r)
    have h2 : StronglyMeasurable[ℱ r] (fun ω ↦ ε * ‖x (r + 1) ω - x r ω‖ ^ 2) :=
      ((continuous_norm.pow 2).comp_stronglyMeasurable
        ((hx_succ_meas r).sub (hx_meas r))).const_mul ε
    have h3 : StronglyMeasurable[ℱ r]
        (fun ω ↦ ⟪gradient f (x r ω), x (r + 1) ω - x r ω⟫_ℝ) :=
      continuous_inner.comp_stronglyMeasurable
        ((hgfx_meas r).prodMk ((hx_succ_meas r).sub (hx_meas r)))
    exact (h1.add h2).sub ((hfx_succ.sub (hfx_meas r)).sub h3)
  have hδ_val_abs : ∀ r ω, |δ_val r ω| ≤
      ‖e_grad r ω‖ * ‖x (r + 1) ω - x r ω‖ +
        ((-ε) + L₀ / 2) * ‖x (r + 1) ω - x r ω‖ ^ 2 := by
    intro r ω
    dsimp only [δ_val]
    have hrem := abs_sub_inner_gradient_le_of_gradient_lipschitzOn_segment zero_le_one
      (hseg r ω) hf_diff hf_lip'
    simp only [one_smul, one_mul, add_sub_cancel, one_pow] at hrem
    have h1 : |(1 - τ r) * ⟪e_grad r ω, x (r + 1) ω - x r ω⟫_ℝ| ≤
        ‖e_grad r ω‖ * ‖x (r + 1) ω - x r ω‖ := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hτ_le r))]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hτ_pos r])).trans
        (abs_real_inner_le_norm _ _)
    have h2 : |ε * ‖x (r + 1) ω - x r ω‖ ^ 2| = (-ε) * ‖x (r + 1) ω - x r ω‖ ^ 2 := by
      rw [abs_mul, abs_of_neg hε, abs_of_nonneg (sq_nonneg _)]
    have htri1 := abs_sub ((1 - τ r) * ⟪e_grad r ω, x (r + 1) ω - x r ω⟫_ℝ +
      ε * ‖x (r + 1) ω - x r ω‖ ^ 2)
      (f (x (r + 1) ω) - f (x r ω) - ⟪gradient f (x r ω), x (r + 1) ω - x r ω⟫_ℝ)
    have htri2 := abs_add_le ((1 - τ r) * ⟪e_grad r ω, x (r + 1) ω - x r ω⟫_ℝ)
      (ε * ‖x (r + 1) ω - x r ω‖ ^ 2)
    linarith
  have he_val_ae : ∀ᵐ ω ∂μ,
      Summable (fun r ↦ τ r * (e_val r ω) ^ 2) ∧ Tendsto (fun r ↦ e_val r ω) atTop (𝓝 0) := by
    let σ_K : ℕ → ℝ := fun K ↦ Real.sqrt (2 * σ_v ^ 2 + 2 * (K : ℝ) ^ 2 * σ_g ^ 2)
    have hσ_K_sq : ∀ K, σ_K K ^ 2 = 2 * σ_v ^ 2 + 2 * (K : ℝ) ^ 2 * σ_g ^ 2 := fun K ↦
      Real.sq_sqrt (by positivity)
    have hξ_meas' : ∀ r, StronglyMeasurable[ℱ (r + 1)] (ξ_val r) := fun r ↦ by
      have h1 : StronglyMeasurable[ℱ (r + 1)] (fun ω ↦ v r ω - f (x r ω)) :=
        (hv_meas r).sub ((hfx_meas r).mono (ℱ.mono r.le_succ))
      have h2 : StronglyMeasurable[ℱ (r + 1)]
          (fun ω ↦ ⟪g r ω - gradient f (x r ω), x (r + 1) ω - x r ω⟫_ℝ) :=
        continuous_inner.comp_stronglyMeasurable
          (((hg_meas r).sub ((hgfx_meas r).mono (ℱ.mono r.le_succ))).prodMk
            (((hx_succ_meas r).sub (hx_meas r)).mono (ℱ.mono r.le_succ)))
      exact h1.add h2
    have h := ae_tendsto_zero_and_summable_of_localized_linear_tracking (σ := σ_K)
      he_val_meas hτ_pos hτ_le hτ_ns hτ_sq hE_loc_meas hE_loc_exhaust
      (fun K ↦ ?_) hξ_meas' (fun K r ↦ ?_) (fun K r ↦ ?_) (fun K r ↦ ?_)
      hδ_val_meas (fun K r ↦ ?_) (?_) (fun r ω ↦ ?_)
    · filter_upwards [h] with ω hω
      simpa only [Real.norm_eq_abs, sq_abs] using hω
    · let R₀ : ℝ := (K : ℝ) + ‖x₀‖
      let C₀ : ℝ := (-ε) * (K : ℝ) ^ 2 + ‖p₀‖ * (K : ℝ) + |q₀| +
        |f x₀| + ‖gradient f x₀‖ * R₀ + (L₀ / 2) * R₀ ^ 2
      have hC₀ : 0 ≤ C₀ := by
        dsimp only [C₀]
        have : 0 ≤ -ε := by linarith
        positivity
      refine memLp_const_indicator_of_norm_le (ℱ.le 0 _ (hE_loc_meas K 0))
        ((he_val_meas 0).mono (ℱ.le 0)).aestronglyMeasurable hC₀ fun ω hω ↦ ?_
      rw [he_val_eq 0 ω]
      have hseg0 : ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • (x 0 ω - x₀) ∈ S := by
        intro t ht
        have hconv : (1 - t) • x₀ + t • x 0 ω ∈ S :=
          hS hx₀ (hx_mem 0 ω) (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
        have heq : (1 - t) • x₀ + t • x 0 ω = x₀ + t • (x 0 ω - x₀) := by module
        rwa [heq] at hconv
      have hrem := abs_sub_inner_gradient_le_of_gradient_lipschitzOn_segment zero_le_one hseg0
        hf_diff hf_lip'
      simp only [one_smul, one_mul, add_sub_cancel, one_pow, mul_one] at hrem
      have htri : ‖x 0 ω - x₀‖ ≤ R₀ := by dsimp only [R₀]; linarith [norm_sub_le (x 0 ω) x₀, hω.1]
      have hf_le : |f (x 0 ω)| ≤ |f x₀| + ‖gradient f x₀‖ * R₀ + (L₀ / 2) * R₀ ^ 2 := by
        have hdecomp : f (x 0 ω) =
            (f (x 0 ω) - f x₀ - ⟪gradient f x₀, x 0 ω - x₀⟫_ℝ) +
              (f x₀ + ⟪gradient f x₀, x 0 ω - x₀⟫_ℝ) := by ring
        have habs1 : |f (x 0 ω)| ≤
            |f (x 0 ω) - f x₀ - ⟪gradient f x₀, x 0 ω - x₀⟫_ℝ| +
              |f x₀ + ⟪gradient f x₀, x 0 ω - x₀⟫_ℝ| := by
          simpa only [← hdecomp] using abs_add_le
            (f (x 0 ω) - f x₀ - ⟪gradient f x₀, x 0 ω - x₀⟫_ℝ)
            (f x₀ + ⟪gradient f x₀, x 0 ω - x₀⟫_ℝ)
        have habs2 := abs_add_le (f x₀) ⟪gradient f x₀, x 0 ω - x₀⟫_ℝ
        have hin := (abs_real_inner_le_norm (gradient f x₀) (x 0 ω - x₀)).trans
          (mul_le_mul_of_nonneg_left htri (norm_nonneg _))
        have hsq : ‖x 0 ω - x₀‖ ^ 2 ≤ R₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith
      have hp0 : p_fun 0 ω = p₀ := quadSurrogateCoeff_zero ε τ p₀ _ _
      have hq0 : q_fun 0 ω = q₀ := quadSurrogateConst_zero ε τ q₀ _ _ _
      rw [hp0, hq0, Real.norm_eq_abs]
      have h1 : |ε * ‖x 0 ω‖ ^ 2| ≤ (-ε) * (K : ℝ) ^ 2 := by
        rw [abs_mul, abs_of_neg hε, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hω.1 2) (by linarith)
      have h2 : |⟪p₀, x 0 ω⟫_ℝ| ≤ ‖p₀‖ * (K : ℝ) :=
        (abs_real_inner_le_norm p₀ (x 0 ω)).trans (mul_le_mul_of_nonneg_left hω.1 (norm_nonneg p₀))
      have habs_a := abs_sub (ε * ‖x 0 ω‖ ^ 2 + ⟪p₀, x 0 ω⟫_ℝ + q₀) (f (x 0 ω))
      have habs_b := abs_add_le (ε * ‖x 0 ω‖ ^ 2 + ⟪p₀, x 0 ω⟫_ℝ) q₀
      have habs_c := abs_add_le (ε * ‖x 0 ω‖ ^ 2) ⟪p₀, x 0 ω⟫_ℝ
      dsimp only [C₀]; linarith
    · have hE : NullMeasurableSet (E_loc K r) μ := (ℱ.le r _ (hE_loc_meas K r)).nullMeasurableSet
      have h1 : MemLp ((E_loc K r).indicator (fun ω ↦ v r ω - f (x r ω))) 2 μ :=
        (hv_err_memLp r).indicator hE
      have h2 : MemLp ((E_loc K r).indicator
          (fun ω ↦ ⟪g r ω - gradient f (x r ω), x (r + 1) ω - x r ω⟫_ℝ)) 2 μ := by
        have hg2 := (hg_err_memLp r).indicator hE
        have hsm : StronglyMeasurable[ℱ (r + 1)]
            (fun ω ↦ ⟪g r ω - gradient f (x r ω), x (r + 1) ω - x r ω⟫_ℝ) :=
          continuous_inner.comp_stronglyMeasurable
            (((hg_meas r).sub ((hgfx_meas r).mono (ℱ.mono r.le_succ))).prodMk
              (((hx_succ_meas r).sub (hx_meas r)).mono (ℱ.mono r.le_succ)))
        refine (hg2.norm.const_mul (K : ℝ)).mono'
          ((hsm.indicator (ℱ.mono r.le_succ _ (hE_loc_meas K r))).mono
            (ℱ.le (r + 1))).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
        by_cases hω : ω ∈ E_loc K r
        · rw [indicator_of_mem hω, indicator_of_mem hω, Real.norm_eq_abs, mul_comm]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hω.2 r le_rfl) (norm_nonneg _))
        · simp [hω]
      have heq : (E_loc K r).indicator (ξ_val r) =
          (E_loc K r).indicator (fun ω ↦ v r ω - f (x r ω)) +
            (E_loc K r).indicator
              (fun ω ↦ ⟪g r ω - gradient f (x r ω), x (r + 1) ω - x r ω⟫_ℝ) := by
        ext ω; by_cases hω : ω ∈ E_loc K r <;> simp [ξ_val, hω]
      rw [heq]; exact h1.add h2
    · have hE := ℱ.le r _ (hE_loc_meas K r)
      have hv_ind : MemLp ((E_loc K r).indicator (fun ω ↦ v r ω - f (x r ω))) 2 μ :=
        (hv_err_memLp r).indicator hE.nullMeasurableSet
      have hg_ind : MemLp ((E_loc K r).indicator (fun ω ↦ g r ω - gradient f (x r ω))) 2 μ :=
        (hg_err_memLp r).indicator hE.nullMeasurableSet
      let dx : Ω → E := (E_loc K r).indicator (fun ω ↦ x (r + 1) ω - x r ω)
      have hdx_meas : StronglyMeasurable[ℱ r] dx :=
        ((hx_succ_meas r).sub (hx_meas r)).indicator (hE_loc_meas K r)
      have hdx_memLp : MemLp dx 2 μ := memLp_const_indicator_of_norm_le hE
        (((hx_succ_meas r).sub (hx_meas r)).mono (ℱ.le r)).aestronglyMeasurable
        (Nat.cast_nonneg K) fun ω hω ↦ hω.2 r le_rfl
      have hsplit : (E_loc K r).indicator (ξ_val r) =
          (E_loc K r).indicator (fun ω ↦ v r ω - f (x r ω)) +
            fun ω ↦ ⟪dx ω, (E_loc K r).indicator (fun ω' ↦ g r ω' - gradient f (x r ω')) ω⟫_ℝ := by
        ext ω
        by_cases hω : ω ∈ E_loc K r
        · simp only [Pi.add_apply, indicator_of_mem hω, dx, ξ_val]
          rw [real_inner_comm]
        · simp [dx, hω]
      rw [hsplit]
      have hc1 := condExp_indicator_eq_zero (hE_loc_meas K r)
        ((hv_err_memLp r).integrable one_le_two) (hv_err_mean r)
      have hg_ind_mean := condExp_indicator_eq_zero (hE_loc_meas K r)
        ((hg_err_memLp r).integrable one_le_two) (hg_err_mean r)
      have hc2 := condExp_inner_eq_zero_of_stronglyMeasurable_left
        hdx_meas hdx_memLp hg_ind hg_ind_mean
      filter_upwards [condExp_add (μ := μ) (hv_ind.integrable one_le_two)
        (integrable_inner_of_memLp_two hdx_memLp hg_ind) (ℱ r), hc1, hc2] with ω hadd h1 h2
      simp only [Pi.add_apply, Pi.zero_apply] at hadd h1 h2 ⊢
      rw [hadd, h1, h2, add_zero]
    · have hE := ℱ.le r _ (hE_loc_meas K r)
      have hv_sq_int : Integrable ((E_loc K r).indicator (fun ω ↦ |v r ω - f (x r ω)| ^ 2)) μ :=
        ((hv_err_memLp r).norm.integrable_sq.congr
          (ae_of_all _ fun ω ↦ by simp)).indicator hE
      have hg_sq_int : Integrable
          ((E_loc K r).indicator (fun ω ↦ ‖g r ω - gradient f (x r ω)‖ ^ 2)) μ :=
        (hg_err_memLp r).norm.integrable_sq.indicator hE
      have hdom_int : Integrable
          (fun ω ↦ 2 * (E_loc K r).indicator (fun ω' ↦ |v r ω' - f (x r ω')| ^ 2) ω +
            2 * (K : ℝ) ^ 2 *
              (E_loc K r).indicator (fun ω' ↦ ‖g r ω' - gradient f (x r ω')‖ ^ 2) ω) μ :=
        (hv_sq_int.const_mul 2).add (hg_sq_int.const_mul (2 * (K : ℝ) ^ 2))
      have hle_dom : (fun ω ↦ ‖(E_loc K r).indicator (ξ_val r) ω‖ ^ 2) ≤ᵐ[μ]
          fun ω ↦ 2 * (E_loc K r).indicator (fun ω' ↦ |v r ω' - f (x r ω')| ^ 2) ω +
            2 * (K : ℝ) ^ 2 *
              (E_loc K r).indicator (fun ω' ↦ ‖g r ω' - gradient f (x r ω')‖ ^ 2) ω := by
        refine ae_of_all _ fun ω ↦ ?_
        by_cases hω : ω ∈ E_loc K r
        · simp only [indicator_of_mem hω, Real.norm_eq_abs, sq_abs]
          dsimp only [ξ_val]
          have hin : |⟪g r ω - gradient f (x r ω), x (r + 1) ω - x r ω⟫_ℝ| ≤
              (K : ℝ) * ‖g r ω - gradient f (x r ω)‖ := by
            rw [mul_comm]
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (hω.2 r le_rfl) (norm_nonneg _))
          have hsq1 : ((v r ω - f (x r ω)) +
              ⟪g r ω - gradient f (x r ω), x (r + 1) ω - x r ω⟫_ℝ) ^ 2 ≤
              2 * (v r ω - f (x r ω)) ^ 2 +
                2 * ⟪g r ω - gradient f (x r ω), x (r + 1) ω - x r ω⟫_ℝ ^ 2 := by
            nlinarith [sq_nonneg ((v r ω - f (x r ω)) -
              ⟪g r ω - gradient f (x r ω), x (r + 1) ω - x r ω⟫_ℝ)]
          have hsq2 : ⟪g r ω - gradient f (x r ω), x (r + 1) ω - x r ω⟫_ℝ ^ 2 ≤
              (K : ℝ) ^ 2 * ‖g r ω - gradient f (x r ω)‖ ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) hin 2
            rwa [sq_abs, mul_pow] at this
          linarith
        · simp [hω]
      have hξ_ind_int : Integrable (fun ω ↦ ‖(E_loc K r).indicator (ξ_val r) ω‖ ^ 2) μ := by
        have hmeas : AEStronglyMeasurable
            (fun ω ↦ ‖(E_loc K r).indicator (ξ_val r) ω‖ ^ 2) μ :=
          ((continuous_norm.pow 2).comp_stronglyMeasurable
            ((hξ_meas' r).indicator (ℱ.mono r.le_succ _ (hE_loc_meas K r)))).mono
            (ℱ.le (r + 1)) |>.aestronglyMeasurable
        exact hdom_int.mono' hmeas (by filter_upwards [hle_dom] with ω hω; simpa using hω)
      have hmono := condExp_mono (m := ℱ r) hξ_ind_int hdom_int hle_dom
      have hadd := condExp_add (μ := μ) (hv_sq_int.const_mul 2)
        (hg_sq_int.const_mul (2 * (K : ℝ) ^ 2)) (ℱ r)
      have hsm1 := condExp_smul (μ := μ) (2 : ℝ)
        ((E_loc K r).indicator (fun ω ↦ |v r ω - f (x r ω)| ^ 2)) (ℱ r)
      have hsm2 := condExp_smul (μ := μ) (2 * (K : ℝ) ^ 2)
        ((E_loc K r).indicator (fun ω ↦ ‖g r ω - gradient f (x r ω)‖ ^ 2)) (ℱ r)
      have hv_sq_int' : Integrable (fun ω ↦ |v r ω - f (x r ω)| ^ 2) μ :=
        (hv_err_memLp r).norm.integrable_sq.congr
          (ae_of_all _ fun ω ↦ by dsimp only; rw [Real.norm_eq_abs])
      have hind1 := condExp_indicator hv_sq_int' (hE_loc_meas K r)
      have hind2 := condExp_indicator (hg_err_memLp r).norm.integrable_sq (hE_loc_meas K r)
      filter_upwards [hmono, hadd, hsm1, hsm2, hind1, hind2, hv_var r, hg_var r] with
        ω hm ha hs1 hs2 hi1 hi2 hvv hgv
      have ha' : μ[fun ω ↦ 2 * (E_loc K r).indicator (fun ω' ↦ |v r ω' - f (x r ω')| ^ 2) ω +
            2 * (K : ℝ) ^ 2 *
              (E_loc K r).indicator (fun ω' ↦ ‖g r ω' - gradient f (x r ω')‖ ^ 2) ω | ℱ r] ω =
          μ[fun ω ↦ 2 * (E_loc K r).indicator (fun ω' ↦ |v r ω' - f (x r ω')| ^ 2) ω | ℱ r] ω +
          μ[fun ω ↦ 2 * (K : ℝ) ^ 2 *
            (E_loc K r).indicator (fun ω' ↦ ‖g r ω' - gradient f (x r ω')‖ ^ 2) ω | ℱ r] ω := ha
      have hs1' : μ[fun ω ↦ 2 * (E_loc K r).indicator
            (fun ω' ↦ |v r ω' - f (x r ω')| ^ 2) ω | ℱ r] ω =
          2 * μ[(E_loc K r).indicator (fun ω' ↦ |v r ω' - f (x r ω')| ^ 2) | ℱ r] ω := hs1
      have hs2' : μ[fun ω ↦ 2 * (K : ℝ) ^ 2 *
            (E_loc K r).indicator (fun ω' ↦ ‖g r ω' - gradient f (x r ω')‖ ^ 2) ω | ℱ r] ω =
          2 * (K : ℝ) ^ 2 *
            μ[(E_loc K r).indicator (fun ω' ↦ ‖g r ω' - gradient f (x r ω')‖ ^ 2) | ℱ r] ω := hs2
      rw [ha', hs1', hs2', hi1, hi2] at hm
      rw [hσ_K_sq]
      by_cases hmem : ω ∈ E_loc K r
      · simp only [indicator_of_mem hmem] at hm
        have hgv' := mul_le_mul_of_nonneg_left hgv (by positivity : 0 ≤ 2 * (K : ℝ) ^ 2)
        linarith
      · simp only [indicator_of_notMem hmem, mul_zero, add_zero] at hm
        have hpos : 0 ≤ 2 * σ_v ^ 2 + 2 * (K : ℝ) ^ 2 * σ_g ^ 2 := by positivity
        linarith
    · have hmeas : AEStronglyMeasurable ((E_loc K r).indicator (δ_val r)) μ :=
        (((hδ_val_meas r).indicator (hE_loc_meas K r)).mono (ℱ.le r)).aestronglyMeasurable
      have hdom : MemLp (fun ω ↦ (K : ℝ) * ‖(E_loc K r).indicator (e_grad r) ω‖ +
          ((-ε) + L₀ / 2) * (K : ℝ) ^ 2) 2 μ :=
        ((h_eg_ind_memLp K r).norm.const_mul (K : ℝ)).add (memLp_const _)
      refine hdom.mono' hmeas (ae_of_all _ fun ω ↦ ?_)
      by_cases hω : ω ∈ E_loc K r
      · rw [indicator_of_mem hω, indicator_of_mem hω, Real.norm_eq_abs]
        have habs := hδ_val_abs r ω
        have hsq : ‖x (r + 1) ω - x r ω‖ ^ 2 ≤ (K : ℝ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hω.2 r le_rfl) 2
        nlinarith [norm_nonneg (e_grad r ω), hω.2 r le_rfl]
      · rw [indicator_of_notMem hω, norm_zero]
        have : 0 ≤ -ε := by linarith
        positivity
    · filter_upwards [he_grad_ae, hx_step_sum] with ω ⟨_, hgrad_lim⟩ hstep
      have hgrad_norm : Tendsto (fun r ↦ ‖e_grad r ω‖ ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_zero_iff_norm_tendsto_zero.1 hgrad_lim).pow 2
      have hsum1 : Summable (fun r ↦ ‖e_grad r ω‖ ^ 2 * (‖x (r + 1) ω - x r ω‖ ^ 2 / τ r)) :=
        summable_of_le_const_mul_of_tendsto_zero
          (fun r ↦ div_nonneg (sq_nonneg _) (hτ_pos r).le)
          (fun _ ↦ sq_nonneg _) hstep hgrad_norm
      have hsum2 : Summable (fun r ↦
          ((-ε) + L₀ / 2) ^ 2 * (‖x (r + 1) ω - x r ω‖ ^ 2 * (‖x (r + 1) ω - x r ω‖ ^ 2 / τ r))) :=
        (summable_of_le_const_mul_of_tendsto_zero
          (fun r ↦ div_nonneg (sq_nonneg _) (hτ_pos r).le)
          (fun _ ↦ sq_nonneg _) hstep (hstep_sq_of_sum hstep)).mul_left _
      refine Summable.of_nonneg_of_le
        (fun r ↦ div_nonneg (sq_nonneg _) (hτ_pos r).le)
        (fun r ↦ ?_) ((hsum1.mul_left 2).add (hsum2.mul_left 2))
      rw [Real.norm_eq_abs, sq_abs]
      have habs := hδ_val_abs r ω
      have hsq : δ_val r ω ^ 2 ≤
          (‖e_grad r ω‖ * ‖x (r + 1) ω - x r ω‖ +
            ((-ε) + L₀ / 2) * ‖x (r + 1) ω - x r ω‖ ^ 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hsq2 : (‖e_grad r ω‖ * ‖x (r + 1) ω - x r ω‖ +
            ((-ε) + L₀ / 2) * ‖x (r + 1) ω - x r ω‖ ^ 2) ^ 2 ≤
          2 * (‖e_grad r ω‖ * ‖x (r + 1) ω - x r ω‖) ^ 2 +
            2 * (((-ε) + L₀ / 2) * ‖x (r + 1) ω - x r ω‖ ^ 2) ^ 2 := by
        nlinarith [sq_nonneg (‖e_grad r ω‖ * ‖x (r + 1) ω - x r ω‖ -
          ((-ε) + L₀ / 2) * ‖x (r + 1) ω - x r ω‖ ^ 2)]
      refine (div_le_div_of_nonneg_right (hsq.trans hsq2) (hτ_pos r).le).trans_eq ?_
      ring
    · have hsur_succ : quadSurrogateEval ε τ p₀ q₀ (x · ω) (v · ω) (g · ω) (r + 1) (x (r + 1) ω) =
          (1 - τ r) * quadSurrogateEval ε τ p₀ q₀ (x · ω) (v · ω) (g · ω) r (x (r + 1) ω) +
            τ r * (v r ω + ⟪g r ω, x (r + 1) ω - x r ω⟫_ℝ + ε * ‖x (r + 1) ω - x r ω‖ ^ 2) :=
        quadSurrogateEval_succ _ _ _ _ _ _ _ r _
      have hsur_exp : quadSurrogateEval ε τ p₀ q₀ (x · ω) (v · ω) (g · ω) r (x (r + 1) ω) =
          quadSurrogateEval ε τ p₀ q₀ (x · ω) (v · ω) (g · ω) r (x r ω) +
            ⟪gradient (quadSurrogateEval ε τ p₀ q₀ (x · ω) (v · ω) (g · ω) r) (x r ω),
              x (r + 1) ω - x r ω⟫_ℝ + ε * ‖x (r + 1) ω - x r ω‖ ^ 2 :=
        quadSurrogateEval_eq_add_inner_add_sq _ _ _ _ _ _ _ r _ _
      dsimp only [e_val, e_grad, ξ_val, δ_val]
      rw [hsur_succ, hsur_exp, inner_sub_left, inner_sub_left, smul_eq_mul]
      ring
  filter_upwards [he_grad_ae, he_val_ae] with ω hgrad hval
  refine ⟨hgrad, hval, fun hx_bdd K hKne hK_bdd ↦ ?_⟩
  obtain ⟨Rx, hRx⟩ := hx_bdd.exists_norm_le
  obtain ⟨RK, hRK⟩ := hK_bdd.exists_norm_le
  let R : ℝ := max (max Rx RK) 0
  have hR_nonneg : 0 ≤ R := le_max_right _ _
  have hRx' : ∀ r, ‖x r ω‖ ≤ R := fun r ↦
    (hRx (x r ω) (Set.mem_range_self r)).trans ((le_max_left Rx RK).trans (le_max_left _ 0))
  have hRK' : ∀ y ∈ K, ‖y‖ ≤ R := fun y hy ↦
    (hRK y hy).trans ((le_max_right Rx RK).trans (le_max_left _ 0))
  have hpt : ∀ r, ∀ y ∈ K,
      |quadSurrogateEval ε τ p₀ q₀ (x · ω) (v · ω) (g · ω) r y -
        (f (x r ω) + ⟪gradient f (x r ω), y - x r ω⟫_ℝ + ε * ‖y - x r ω‖ ^ 2)| ≤
      |e_val r ω| + (2 * R) * ‖e_grad r ω‖ := by
    intro r y hy
    have hexp := quadSurrogateEval_eq_add_inner_add_sq ε τ p₀ q₀ (x · ω) (v · ω) (g · ω) r y
      (x r ω)
    have hdiff : quadSurrogateEval ε τ p₀ q₀ (x · ω) (v · ω) (g · ω) r y -
        (f (x r ω) + ⟪gradient f (x r ω), y - x r ω⟫_ℝ + ε * ‖y - x r ω‖ ^ 2) =
        e_val r ω + ⟪e_grad r ω, y - x r ω⟫_ℝ := by
      dsimp only [e_val, e_grad]; rw [hexp, inner_sub_left]; ring
    rw [hdiff]
    have htri := abs_add_le (e_val r ω) ⟪e_grad r ω, y - x r ω⟫_ℝ
    have hin := abs_real_inner_le_norm (e_grad r ω) (y - x r ω)
    have hnorm : ‖y - x r ω‖ ≤ 2 * R := by
      have := norm_sub_le y (x r ω); linarith [hRK' y hy, hRx' r]
    nlinarith [norm_nonneg (e_grad r ω)]
  have hbound : ∀ r, sSup ((fun y ↦
      |quadSurrogateEval ε τ p₀ q₀ (x · ω) (v · ω) (g · ω) r y -
        (f (x r ω) + ⟪gradient f (x r ω), y - x r ω⟫_ℝ + ε * ‖y - x r ω‖ ^ 2)|) '' K) ≤
      |e_val r ω| + (2 * R) * ‖e_grad r ω‖ := by
    intro r
    refine csSup_le (hKne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hpt r y hy
  have hnonneg : ∀ r, 0 ≤ sSup ((fun y ↦
      |quadSurrogateEval ε τ p₀ q₀ (x · ω) (v · ω) (g · ω) r y -
        (f (x r ω) + ⟪gradient f (x r ω), y - x r ω⟫_ℝ + ε * ‖y - x r ω‖ ^ 2)|) '' K) := by
    intro r
    obtain ⟨y₀, hy₀⟩ := hKne
    have hbdd_above : BddAbove ((fun y ↦
        |quadSurrogateEval ε τ p₀ q₀ (x · ω) (v · ω) (g · ω) r y -
          (f (x r ω) + ⟪gradient f (x r ω), y - x r ω⟫_ℝ + ε * ‖y - x r ω‖ ^ 2)|) '' K) := by
      refine ⟨|e_val r ω| + (2 * R) * ‖e_grad r ω‖, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact hpt r y hy
    exact (abs_nonneg _).trans (le_csSup hbdd_above (mem_image_of_mem _ hy₀))
  have hlim_rhs : Tendsto (fun r ↦ |e_val r ω| + (2 * R) * ‖e_grad r ω‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r ↦ |e_val r ω|) atTop (𝓝 0) := by simpa using hval.2.abs
    have h2 : Tendsto (fun r ↦ (2 * R) * ‖e_grad r ω‖) atTop (𝓝 0) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.1 hgrad.2).const_mul (2 * R)
    simpa using h1.add h2
  exact squeeze_zero hnonneg hbound hlim_rhs

/-- **Almost-sure quadratic surrogate tracking (global `E` form)**: specialization of
`Optimization.tendsto_ae_quadSurrogate_trackingOn` to `S = Set.univ` for globally differentiable
functions `f : E → ℝ` with `L`-Lipschitz gradient. -/
theorem tendsto_ae_quadSurrogate_tracking
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {L ε q₀ σ_v σ_g : ℝ} {p₀ : E} {τ : ℕ → ℝ}
    {x : ℕ → Ω → E} {v : ℕ → Ω → ℝ} {g : ℕ → Ω → E}
    (hε : ε < 0)
    (hf_diff : Differentiable ℝ f)
    (hf_lip : ∀ y z : E, ‖gradient f y - gradient f z‖ ≤ L * ‖y - z‖)
    (hτ_pos : ∀ r, 0 < τ r) (hτ_le : ∀ r, τ r ≤ 1)
    (hτ_ns : ¬ Summable τ) (hτ_sq : Summable (fun r ↦ τ r ^ 2))
    (hx0_meas : StronglyMeasurable[ℱ 0] (x 0))
    (hx_succ_meas : ∀ r, StronglyMeasurable[ℱ r] (x (r + 1)))
    (hv_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (v r))
    (hg_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (g r))
    (hv_memLp : ∀ r, MemLp (v r) 2 μ)
    (hg_memLp : ∀ r, MemLp (g r) 2 μ)
    (hv_unbiased : ∀ r, μ[v r | ℱ r] =ᵐ[μ] fun ω ↦ f (x r ω))
    (hg_unbiased : ∀ r, μ[g r | ℱ r] =ᵐ[μ] fun ω ↦ gradient f (x r ω))
    (hv_var : ∀ r, μ[fun ω ↦ |v r ω - f (x r ω)| ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_v ^ 2)
    (hg_var : ∀ r, μ[fun ω ↦ ‖g r ω - gradient f (x r ω)‖ ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_g ^ 2)
    (hx_step_sum : ∀ᵐ ω ∂μ, Summable (fun r ↦ ‖x (r + 1) ω - x r ω‖ ^ 2 / τ r)) :
    ∀ᵐ ω ∂μ,
      (Summable (fun r ↦
          τ r * ‖gradient (quadSurrogateEval ε τ p₀ q₀ (x · ω) (v · ω) (g · ω) r) (x r ω) -
            gradient f (x r ω)‖ ^ 2) ∧
        Tendsto (fun r ↦
          gradient (quadSurrogateEval ε τ p₀ q₀ (x · ω) (v · ω) (g · ω) r) (x r ω) -
            gradient f (x r ω)) atTop (𝓝 0)) ∧
      (Summable (fun r ↦
          τ r * (quadSurrogateEval ε τ p₀ q₀ (x · ω) (v · ω) (g · ω) r (x r ω) -
            f (x r ω)) ^ 2) ∧
        Tendsto (fun r ↦
          quadSurrogateEval ε τ p₀ q₀ (x · ω) (v · ω) (g · ω) r (x r ω) -
            f (x r ω)) atTop (𝓝 0)) ∧
      (Bornology.IsBounded (Set.range (x · ω)) →
        ∀ K : Set E, K.Nonempty → Bornology.IsBounded K →
          Tendsto (fun r ↦ sSup ((fun y ↦
            |quadSurrogateEval ε τ p₀ q₀ (x · ω) (v · ω) (g · ω) r y -
              (f (x r ω) + ⟪gradient f (x r ω), y - x r ω⟫_ℝ +
                ε * ‖y - x r ω‖ ^ 2)|) '' K)) atTop (𝓝 0)) :=
  tendsto_ae_quadSurrogate_trackingOn convex_univ hε (fun y _ ↦ hf_diff y)
    (fun y _ z _ ↦ hf_lip y z) hτ_pos hτ_le hτ_ns hτ_sq (fun _ _ ↦ mem_univ _)
    hx0_meas hx_succ_meas hv_meas hg_meas hv_memLp hg_memLp hv_unbiased hg_unbiased
    hv_var hg_var hx_step_sum

/-- **Almost-sure quadratic surrogate tracking under raw conditional second moments**:
variant of `Optimization.tendsto_ae_quadSurrogate_trackingOn` assuming raw conditional second-moment
bounds `μ[fun ω ↦ v r ω ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_v ^ 2` and
`μ[fun ω ↦ ‖g r ω‖ ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_g ^ 2`. -/
theorem tendsto_ae_quadSurrogate_tracking_of_second_moment
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} (hS : Convex ℝ S)
    {f : E → ℝ} {L ε q₀ σ_v σ_g : ℝ} {p₀ : E} {τ : ℕ → ℝ}
    {x : ℕ → Ω → E} {v : ℕ → Ω → ℝ} {g : ℕ → Ω → E}
    (hε : ε < 0)
    (hf_diff : ∀ y ∈ S, DifferentiableAt ℝ f y)
    (hf_lip : ∀ y ∈ S, ∀ z ∈ S, ‖gradient f y - gradient f z‖ ≤ L * ‖y - z‖)
    (hτ_pos : ∀ r, 0 < τ r) (hτ_le : ∀ r, τ r ≤ 1)
    (hτ_ns : ¬ Summable τ) (hτ_sq : Summable (fun r ↦ τ r ^ 2))
    (hx_mem : ∀ r ω, x r ω ∈ S)
    (hx0_meas : StronglyMeasurable[ℱ 0] (x 0))
    (hx_succ_meas : ∀ r, StronglyMeasurable[ℱ r] (x (r + 1)))
    (hv_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (v r))
    (hg_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (g r))
    (hv_memLp : ∀ r, MemLp (v r) 2 μ)
    (hg_memLp : ∀ r, MemLp (g r) 2 μ)
    (hv_unbiased : ∀ r, μ[v r | ℱ r] =ᵐ[μ] fun ω ↦ f (x r ω))
    (hg_unbiased : ∀ r, μ[g r | ℱ r] =ᵐ[μ] fun ω ↦ gradient f (x r ω))
    (hv_sec : ∀ r, μ[fun ω ↦ v r ω ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_v ^ 2)
    (hg_sec : ∀ r, μ[fun ω ↦ ‖g r ω‖ ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_g ^ 2)
    (hx_step_sum : ∀ᵐ ω ∂μ, Summable (fun r ↦ ‖x (r + 1) ω - x r ω‖ ^ 2 / τ r)) :
    ∀ᵐ ω ∂μ,
      (Summable (fun r ↦
          τ r * ‖gradient (quadSurrogateEval ε τ p₀ q₀ (x · ω) (v · ω) (g · ω) r) (x r ω) -
            gradient f (x r ω)‖ ^ 2) ∧
        Tendsto (fun r ↦
          gradient (quadSurrogateEval ε τ p₀ q₀ (x · ω) (v · ω) (g · ω) r) (x r ω) -
            gradient f (x r ω)) atTop (𝓝 0)) ∧
      (Summable (fun r ↦
          τ r * (quadSurrogateEval ε τ p₀ q₀ (x · ω) (v · ω) (g · ω) r (x r ω) -
            f (x r ω)) ^ 2) ∧
        Tendsto (fun r ↦
          quadSurrogateEval ε τ p₀ q₀ (x · ω) (v · ω) (g · ω) r (x r ω) -
            f (x r ω)) atTop (𝓝 0)) ∧
      (Bornology.IsBounded (Set.range (x · ω)) →
        ∀ K : Set E, K.Nonempty → Bornology.IsBounded K →
          Tendsto (fun r ↦ sSup ((fun y ↦
            |quadSurrogateEval ε τ p₀ q₀ (x · ω) (v · ω) (g · ω) r y -
              (f (x r ω) + ⟪gradient f (x r ω), y - x r ω⟫_ℝ +
                ε * ‖y - x r ω‖ ^ 2)|) '' K)) atTop (𝓝 0)) := by
  have hf_cont : ContinuousOn f S := fun y hy ↦ (hf_diff y hy).continuousAt.continuousWithinAt
  have hgf_cont : ContinuousOn (gradient f) S := by
    refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal L)
      fun y hy z hz ↦ ?_).continuousOn
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal']
    exact (hf_lip y hy z hz).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
  have hx_meas : ∀ r, StronglyMeasurable[ℱ r] (x r) :=
    stronglyMeasurable_of_hx0_hx_succ hx0_meas hx_succ_meas
  refine tendsto_ae_quadSurrogate_trackingOn (σ_v := σ_v) (σ_g := σ_g) hS hε hf_diff hf_lip
    hτ_pos hτ_le hτ_ns hτ_sq hx_mem hx0_meas hx_succ_meas hv_meas hg_meas hv_memLp hg_memLp
    hv_unbiased hg_unbiased (fun r ↦ ?_) (fun r ↦ ?_) hx_step_sum
  · have hfx_meas : StronglyMeasurable[ℱ r] (fun ω ↦ f (x r ω)) :=
      stronglyMeasurable_comp_on hf_cont (hx_meas r) (hx_mem r)
    have hle := condExp_norm_sub_sq_le_of_condExp_eq (ℱ.le r) (hv_memLp r) hfx_meas (hv_unbiased r)
    have hnorm_eq : (fun ω ↦ ‖v r ω - f (x r ω)‖ ^ 2) = (fun ω ↦ |v r ω - f (x r ω)| ^ 2) :=
      funext fun ω ↦ by rw [Real.norm_eq_abs]
    have hnorm_v : (fun ω ↦ ‖v r ω‖ ^ 2) = (fun ω ↦ v r ω ^ 2) :=
      funext fun ω ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [hnorm_eq, hnorm_v] at hle
    exact hle.trans (hv_sec r)
  · have hgfx_meas : StronglyMeasurable[ℱ r] (fun ω ↦ gradient f (x r ω)) :=
      stronglyMeasurable_comp_on hgf_cont (hx_meas r) (hx_mem r)
    exact (condExp_norm_sub_sq_le_of_condExp_eq (ℱ.le r) (hg_memLp r) hgfx_meas
      (hg_unbiased r)).trans (hg_sec r)

end QuadSurrogateTracking

end StochasticLinearTracking

end Optimization
