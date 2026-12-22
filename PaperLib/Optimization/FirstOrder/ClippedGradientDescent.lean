/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.BiasedSGD

/-!
# Clipped Gradient Descent under Symmetric Generalized Smoothness

Coordinate-free Hilbert-space theory of radius-`M` clipped gradient descent and regime-unified
clipped/unclipped first-order methods for symmetric-minimum `(L₀, L₁)`-smooth objectives under
deterministic biased and stochastic first-order oracles, formalized under standard Lean axioms.

## Main definitions

* `Optimization.clippedStep'`: radius-`M` clipped gradient step with base step size `η`.
* `Optimization.clippedGDStepsize`: variance-adaptive step-size schedule for stochastic ClippedGD
  under `(L₀, L₁)`-smoothness.
* `Optimization.clippedGDThreshold`: clipping threshold `M = (8 * L₁ * η)⁻¹` paired with
  `Optimization.clippedGDStepsize`.
* `Optimization.adaptiveClippedGDStep`: regime-unified clipped/unclipped stochastic first-order
  step handling all `0 ≤ L₁`.

## Main results

* `Optimization.norm_clippedStep_sub_le`: displacement bound for the radius-`M` clipped step.
* `Optimization.IsMinL0L1Smooth.exists_grad_le_of_clippedStep_biased`,
  `Optimization.IsMinL0L1Smooth.exists_grad_le_of_adaptiveClippedGDStep_det`: deterministic biased
  iteration complexity under symmetric-minimum `(L₀, L₁)`-smoothness.
* `Optimization.IsMinL0L1Smooth.clippedStep_one_step_expectation`,
  `Optimization.IsMinL0L1Smooth.stochastic_clippedGD_convergence`,
  `Optimization.IsMinL0L1Smooth.exists_step_stochastic_clippedGD_convergence`,
  `Optimization.IsMinL0L1Smooth.stochastic_adaptiveClippedGD_convergence`,
  `Optimization.IsMinL0L1Smooth.exists_step_stochastic_adaptiveClippedGD_convergence`: one-step
  conditional expectation decrease and finite-horizon average/minimum expected gradient-norm
  convergence for stochastic biased ClippedGD and adaptive ClippedGD.
* `Optimization.clippedStep_quadHalfNormSq_lt`: quadratic clipped descent witness.

## References

* J. Zhang, T. He, S. Sra, and A. Jadbabaie, *Why Gradient Clipping Accelerates Training: A
  Theoretical Justification for Adaptivity*, International Conference on Learning Representations
  (ICLR), 2020.
* B. Zhang, J. Jin, C. Fang, and L. Wang, *Improved Analysis of Clipping Algorithms for Non-convex
  Optimization*, Advances in Neural Information Processing Systems (NeurIPS), 2020.
* A. Nemirovski, A. Juditsky, G. Lan, and A. Shapiro, *Robust Stochastic Approximation Approach to
  Stochastic Programming*, SIAM Journal on Optimization **19** (2009), no. 4, 1574–1609,
  `doi:10.1137/070704277`.

## Tags

clipped gradient descent, generalized smoothness, biased oracle, stochastic optimization
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Gradient RealInnerProductSpace

namespace Optimization

open PaperLib.Optimization (stochasticTraj stochasticTraj_average_bound sgdStep sgdStepsize
  sgdStepsize_def exists_grad_le_of_sgdStep_biased stochastic_sgd_convergence)

section StepDefs

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- **Radius-`M` clipped gradient step** with base step size `η`. -/
noncomputable def clippedStep' (η M : ℝ) (x g : H) : H :=
  if ‖g‖ ≤ M then x - η • g else x - (η * M / ‖g‖) • g

private theorem clippedStep_def (η M : ℝ) (x g : H) :
    clippedStep' η M x g = if ‖g‖ ≤ M then x - η • g else x - (η * M / ‖g‖) • g := by rfl

@[simp, grind =] theorem clippedStep_apply' (η M : ℝ) (x g : H) :
    clippedStep' η M x g = if ‖g‖ ≤ M then x - η • g else x - (η * M / ‖g‖) • g := by rfl

/-- **Clipped displacement bound:** `‖clippedStep η M x g - x‖ ≤ min (η * ‖g‖) (η * M)`. -/
theorem norm_clippedStep_sub_le {η M : ℝ} (hη : 0 ≤ η) (hM : 0 ≤ M) (x g : H) :
    ‖clippedStep' η M x g - x‖ ≤ min (η * ‖g‖) (η * M) := by
  rw [clippedStep_def]; split_ifs with hle
  · rw [show x - η • g - x = -(η • g) by abel, norm_neg, norm_smul, Real.norm_of_nonneg hη]
    exact le_min le_rfl (mul_le_mul_of_nonneg_left hle hη)
  · push Not at hle; have hg : 0 < ‖g‖ := lt_of_le_of_lt hM hle
    rw [show x - (η * M / ‖g‖) • g - x = -((η * M / ‖g‖) • g) by abel, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hg.ne']
    exact le_min (mul_le_mul_of_nonneg_left hle.le hη) le_rfl

/-- Step-size schedule for stochastic ClippedGD under `(L₀, L₁)`-smoothness. -/
noncomputable def clippedGDStepsize (L₀ L₁ ε σ : ℝ) : ℝ :=
  let εTilde := if 0 < L₁ then min ε (L₀ / L₁) else ε
  if σ = 0 then (16 * L₀)⁻¹ else min ((16 * L₀)⁻¹) (εTilde ^ 2 / (8192 * L₀ * σ ^ 2))

theorem clippedGDStepsize_def (L₀ L₁ ε σ : ℝ) :
    clippedGDStepsize L₀ L₁ ε σ =
      (let εTilde := if 0 < L₁ then min ε (L₀ / L₁) else ε
       if σ = 0 then (16 * L₀)⁻¹ else min ((16 * L₀)⁻¹) (εTilde ^ 2 / (8192 * L₀ * σ ^ 2))) := by
  rfl

/-- Clipping threshold `M = (8 * L₁ * η)⁻¹` paired with `clippedGDStepsize`. -/
noncomputable def clippedGDThreshold (L₀ L₁ ε σ : ℝ) : ℝ :=
  (8 * L₁ * clippedGDStepsize L₀ L₁ ε σ)⁻¹

theorem clippedGDThreshold_def (L₀ L₁ ε σ : ℝ) :
    clippedGDThreshold L₀ L₁ ε σ = (8 * L₁ * clippedGDStepsize L₀ L₁ ε σ)⁻¹ := by rfl

/-- **Regime-unified clipped/unclipped stochastic first-order step** handling all `0 ≤ L₁`. -/
noncomputable def adaptiveClippedGDStep (L₀ L₁ ε σ : ℝ) (x g : H) : H :=
  if 0 < L₁ then clippedStep' (clippedGDStepsize L₀ L₁ ε σ) (clippedGDThreshold L₀ L₁ ε σ) x g
  else sgdStep (sgdStepsize L₀ ε σ) x g

theorem adaptiveClippedGDStep_def (L₀ L₁ ε σ : ℝ) (x g : H) :
    adaptiveClippedGDStep L₀ L₁ ε σ x g =
      if 0 < L₁ then clippedStep' (clippedGDStepsize L₀ L₁ ε σ) (clippedGDThreshold L₀ L₁ ε σ) x g
      else sgdStep (sgdStepsize L₀ ε σ) x g := by rfl

@[simp, grind =] theorem adaptiveClippedGDStep_apply (L₀ L₁ ε σ : ℝ) (x g : H) :
    adaptiveClippedGDStep L₀ L₁ ε σ x g =
      if 0 < L₁ then clippedStep' (clippedGDStepsize L₀ L₁ ε σ) (clippedGDThreshold L₀ L₁ ε σ) x g
      else sgdStep (sgdStepsize L₀ ε σ) x g := by rfl

end StepDefs

section Convergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem norm_add_sq_le_two {u v : H} : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2, sq_nonneg (‖u‖ - ‖v‖)]

omit [CompleteSpace H] in
private theorem unclipped_quad_bound {ℓ η b₀ : ℝ} (hℓ : 0 ≤ ℓ) (hη : 0 ≤ η) (hℓη : ℓ * η ≤ 1 / 8)
    (g : H) {e : H} (ξ : H) (he : ‖e‖ ≤ b₀) :
    -η * ⟪g, g + e + ξ⟫ + ℓ / 2 * (η * ‖g + e + ξ‖) ^ 2 ≤
      -(1 / 2) * η * ‖g‖ ^ 2 - η * ⟪g, ξ⟫ + 5 / 4 * η * b₀ ^ 2 + ℓ * η ^ 2 * ‖ξ‖ ^ 2 := by
  have hin : -⟪g, g + e + ξ⟫ ≤ -(3 / 4) * ‖g‖ ^ 2 - ⟪g, ξ⟫ + b₀ ^ 2 := by
    have : ⟪g, g + e + ξ⟫ = ‖g‖ ^ 2 + ⟪g, e⟫ + ⟪g, ξ⟫ := by
      rw [inner_add_right, inner_add_right, real_inner_self_eq_norm_sq]
    have hge : -⟪g, e⟫ ≤ ‖g‖ * b₀ := by
      linarith [neg_le_abs ⟪g, e⟫, abs_real_inner_le_norm g e,
        mul_le_mul_of_nonneg_left he (norm_nonneg g)]
    nlinarith [sq_nonneg (1 / 2 * ‖g‖ - b₀)]
  have hu_sq : ‖g + e + ξ‖ ^ 2 ≤ 4 * ‖g‖ ^ 2 + 4 * b₀ ^ 2 + 2 * ‖ξ‖ ^ 2 := by
    linarith [norm_add_sq_le_two (u := g + e) (v := ξ), norm_add_sq_le_two (u := g) (v := e),
      pow_le_pow_left₀ (norm_nonneg _) he 2]
  have hq : ℓ / 2 * (η * ‖g + e + ξ‖) ^ 2 ≤
      1 / 4 * η * ‖g‖ ^ 2 + 1 / 4 * η * b₀ ^ 2 + ℓ * η ^ 2 * ‖ξ‖ ^ 2 := by
    calc ℓ / 2 * (η * ‖g + e + ξ‖) ^ 2 = ℓ / 2 * η ^ 2 * ‖g + e + ξ‖ ^ 2 := by ring
      _ ≤ ℓ / 2 * η ^ 2 * (4 * ‖g‖ ^ 2 + 4 * b₀ ^ 2 + 2 * ‖ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hu_sq (by positivity)
      _ = 2 * (ℓ * η) * η * (‖g‖ ^ 2 + b₀ ^ 2) + ℓ * η ^ 2 * ‖ξ‖ ^ 2 := by ring
      _ ≤ 2 * (1 / 8) * η * (‖g‖ ^ 2 + b₀ ^ 2) + ℓ * η ^ 2 * ‖ξ‖ ^ 2 := by gcongr
      _ = 1 / 4 * η * ‖g‖ ^ 2 + 1 / 4 * η * b₀ ^ 2 + ℓ * η ^ 2 * ‖ξ‖ ^ 2 := by ring
  nlinarith [mul_le_mul_of_nonneg_left hin hη]

private theorem integral_sub_le_of_linear_quad {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    [IsProbabilityMeasure ρ] {f : α → ℝ} (hf : Integrable f ρ) {ξ : α → H} (hξ : MemLp ξ 2 ρ)
    (hξ_zero : ∫ s, ξ s ∂ρ = 0) {σ : ℝ} (hξ_var : ∫ s, ‖ξ s‖ ^ 2 ∂ρ ≤ σ ^ 2) (g : H)
    (c a η b : ℝ) (hb : 0 ≤ b) (hpt : ∀ s, f s - c ≤ a - η * ⟪g, ξ s⟫ + b * ‖ξ s‖ ^ 2) :
    ∫ s, f s ∂ρ - c ≤ a + b * σ ^ 2 := by
  have hξ_int : Integrable ξ ρ := hξ.integrable one_le_two
  have hin_int : Integrable (fun s ↦ ⟪g, ξ s⟫) ρ :=
    ⟨(continuous_const.inner continuous_id).comp_aestronglyMeasurable hξ_int.aestronglyMeasurable,
      HasFiniteIntegral.mono' (hξ_int.norm.const_mul ‖g‖).hasFiniteIntegral
        (Filter.Eventually.of_forall fun s ↦ abs_real_inner_le_norm g (ξ s))⟩
  have hin_zero : ∫ s, ⟪g, ξ s⟫ ∂ρ = 0 := by
    rw [integral_inner hξ_int g, hξ_zero, inner_zero_right]
  let lhs : α → ℝ := fun s ↦ f s - c
  let p₁ : α → ℝ := fun s ↦ a - η * ⟪g, ξ s⟫
  let p₂ : α → ℝ := fun s ↦ b * ‖ξ s‖ ^ 2
  have hp₁ : Integrable p₁ ρ := (integrable_const a).sub (hin_int.const_mul η)
  have hp₂ : Integrable p₂ ρ := hξ.norm.integrable_sq.const_mul b
  have hint : ∫ s, lhs s ∂ρ ≤ ∫ s, (p₁ s + p₂ s) ∂ρ :=
    integral_mono (hf.sub (integrable_const c)) (hp₁.add hp₂) hpt
  have hlhs : ∫ s, lhs s ∂ρ = ∫ s, f s ∂ρ - c := by
    rw [integral_sub hf (integrable_const c), integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hrhs : ∫ s, (p₁ s + p₂ s) ∂ρ = a + b * ∫ s, ‖ξ s‖ ^ 2 ∂ρ := by
    rw [integral_add hp₁ hp₂, integral_sub (integrable_const a) (hin_int.const_mul η),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hin_zero,
      mul_zero, sub_zero, integral_const_mul]
  linarith [mul_le_mul_of_nonneg_left hξ_var hb]

private theorem clippedStep_pointwise_quad {L₀ L₁ η M : ℝ} {F : H → ℝ}
    (hF : IsMinL0L1Smooth L₀ L₁ F) (hη : 0 < η) (hM : 0 < M) (hL₀η : L₀ * η ≤ 1 / 16)
    (hL₁M : L₁ * (η * M) = 1 / 8) (x u : H) :
    (F (clippedStep' η M x u) - F x ≤
        -(if ‖u‖ ≤ M then η else η * M / ‖u‖) * ⟪gradient F x, u⟫ +
          L₀ / 2 * (if ‖u‖ ≤ M then η else η * M / ‖u‖) ^ 2 * ‖u‖ ^ 2 +
          L₁ / 2 * ‖gradient F x‖ * ((if ‖u‖ ≤ M then η else η * M / ‖u‖) * ‖u‖) ^ 2) ∧
      (F (clippedStep' η M x u) - F x ≤
        ‖gradient F x‖ * (η * M) + 1 / 32 * η * M ^ 2 + 1 / 16 * ‖gradient F x‖ * (η * M)) := by
  set γ := if ‖u‖ ≤ M then η else η * M / ‖u‖
  have hγ_pos : 0 < γ := by
    dsimp [γ]; split_ifs with h
    · exact hη
    · have : 0 < ‖u‖ := hM.trans (not_le.mp h); positivity
  have hγu_le : γ * ‖u‖ ≤ η * M := by
    dsimp [γ]; split_ifs with h
    · exact mul_le_mul_of_nonneg_left h hη.le
    · rw [div_mul_cancel₀ _ (hM.trans (not_le.mp h)).ne']
  have hquad :=
    hF.isMinModulusSmooth.apply_le_add_inner_add_half_mul_norm_sq x (clippedStep' η M x u)
  have hsub : clippedStep' η M x u - x = -(γ • u) := by
    dsimp [γ]; rw [clippedStep_def]; split_ifs <;> abel
  rw [hsub, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
    Real.norm_of_nonneg hγ_pos.le] at hquad
  have h1 : F (clippedStep' η M x u) - F x ≤ -γ * ⟪gradient F x, u⟫ +
      L₀ / 2 * γ ^ 2 * ‖u‖ ^ 2 + L₁ / 2 * ‖gradient F x‖ * (γ * ‖u‖) ^ 2 := by
    linarith [show (L₀ + L₁ * ‖gradient F x‖) / 2 * (γ * ‖u‖) ^ 2 =
      L₀ / 2 * γ ^ 2 * ‖u‖ ^ 2 + L₁ / 2 * ‖gradient F x‖ * (γ * ‖u‖) ^ 2 by ring]
  refine ⟨h1, ?_⟩
  have hL₀ := (isMinL0L1Smooth_iff.mp hF).1; have hL₁ := (isMinL0L1Smooth_iff.mp hF).2.1
  have hsq : (γ * ‖u‖) ^ 2 ≤ (η * M) ^ 2 := pow_le_pow_left₀ (by positivity) hγu_le 2
  have hcs : -γ * ⟪gradient F x, u⟫ ≤ ‖gradient F x‖ * (η * M) := by
    nlinarith [neg_le_abs ⟪gradient F x, u⟫, abs_real_inner_le_norm (gradient F x) u,
      norm_nonneg (gradient F x)]
  have hq1 : L₀ / 2 * γ ^ 2 * ‖u‖ ^ 2 ≤ 1 / 32 * η * M ^ 2 := by
    calc L₀ / 2 * γ ^ 2 * ‖u‖ ^ 2 = L₀ / 2 * (γ * ‖u‖) ^ 2 := by ring
      _ ≤ L₀ / 2 * (η * M) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (L₀ * η) * (1 / 2 * η * M ^ 2) := by ring
      _ ≤ (1 / 16) * (1 / 2 * η * M ^ 2) := mul_le_mul_of_nonneg_right hL₀η (by positivity)
      _ = 1 / 32 * η * M ^ 2 := by ring
  have hq2 : L₁ / 2 * ‖gradient F x‖ * (γ * ‖u‖) ^ 2 ≤ 1 / 16 * ‖gradient F x‖ * (η * M) := by
    calc L₁ / 2 * ‖gradient F x‖ * (γ * ‖u‖) ^ 2
        ≤ L₁ / 2 * ‖gradient F x‖ * (η * M) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (L₁ * (η * M)) / 2 * ‖gradient F x‖ * (η * M) := by ring
      _ = 1 / 16 * ‖gradient F x‖ * (η * M) := by rw [hL₁M]; ring
  linarith

private theorem clippedStep_pointwise_large {L₀ L₁ η M b₀ : ℝ} {F : H → ℝ}
    (hF : IsMinL0L1Smooth L₀ L₁ F) (hη : 0 < η) (hM : 0 < M) (hL₀η : L₀ * η ≤ 1 / 16)
    (hL₁M : L₁ * (η * M) = 1 / 8) (x e ξ : H) (he : ‖e‖ ≤ b₀)
    (hM_le : M / 2 ≤ ‖gradient F x‖) (hb_le : 4 * b₀ ≤ ‖gradient F x‖) :
    F (clippedStep' η M x (gradient F x + e + ξ)) - F x ≤
      -(1 / 8) * η * M * ‖gradient F x‖ + 40 * η * ‖ξ‖ ^ 2 := by
  set g := gradient F x; set u := g + e + ξ; set γ := if ‖u‖ ≤ M then η else η * M / ‖u‖
  obtain ⟨hq_fine, hq_coarse⟩ := clippedStep_pointwise_quad hF hη hM hL₀η hL₁M x u
  by_cases hξ : ‖ξ‖ ≤ ‖g‖ / 4
  · have hδ : ‖e + ξ‖ ≤ ‖g‖ / 2 := by linarith [norm_add_le e ξ]
    have hu_le : ‖u‖ ≤ 3 / 2 * ‖g‖ := by
      rw [show u = g + (e + ξ) by simp [u, add_assoc]]; linarith [norm_add_le g (e + ξ)]
    have hγ_pos : 0 < γ := by
      dsimp [γ]; split_ifs with h
      · exact hη
      · have : 0 < ‖u‖ := hM.trans (not_le.mp h); positivity
    have hγ_le : γ ≤ η := by
      dsimp [γ]; split_ifs with h
      · exact le_rfl
      · rw [div_le_iff₀ (hM.trans (not_le.mp h))]; nlinarith
    have hγu_le : γ * ‖u‖ ≤ η * M := by
      dsimp [γ]; split_ifs with h
      · exact mul_le_mul_of_nonneg_left h hη.le
      · rw [div_mul_cancel₀ _ (hM.trans (not_le.mp h)).ne']
    have hin : -⟪g, u⟫ ≤ -(1 / 2) * ‖g‖ ^ 2 := by
      have : ⟪g, u⟫ = ‖g‖ ^ 2 + ⟪g, e + ξ⟫ := by
        rw [show u = g + (e + ξ) by simp [u, add_assoc], inner_add_right,
          real_inner_self_eq_norm_sq]
      nlinarith [abs_real_inner_le_norm g (e + ξ), neg_le_abs ⟪g, e + ξ⟫, norm_nonneg g]
    have hu_sq : ‖u‖ ^ 2 ≤ 9 / 4 * ‖g‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg u) hu_le 2; nlinarith
    have hL₀ := (isMinL0L1Smooth_iff.mp hF).1; have hL₁ := (isMinL0L1Smooth_iff.mp hF).2.1
    have hq1 : L₀ / 2 * γ ^ 2 * ‖u‖ ^ 2 ≤ 9 / 128 * γ * ‖g‖ ^ 2 := by
      have hL₀γ : L₀ * γ ≤ 1 / 16 := by nlinarith
      calc L₀ / 2 * γ ^ 2 * ‖u‖ ^ 2 ≤ L₀ / 2 * γ ^ 2 * (9 / 4 * ‖g‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hu_sq (by positivity)
        _ = (L₀ * γ) * (9 / 8 * γ * ‖g‖ ^ 2) := by ring
        _ ≤ (1 / 16) * (9 / 8 * γ * ‖g‖ ^ 2) := mul_le_mul_of_nonneg_right hL₀γ (by positivity)
        _ = 9 / 128 * γ * ‖g‖ ^ 2 := by ring
    have hq2 : L₁ / 2 * ‖g‖ * (γ * ‖u‖) ^ 2 ≤ 3 / 32 * γ * ‖g‖ ^ 2 := by
      have hsq_u : (γ * ‖u‖) ^ 2 ≤ η * M * (γ * ‖u‖) := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hγu_le (by positivity)
      calc L₁ / 2 * ‖g‖ * (γ * ‖u‖) ^ 2 ≤ L₁ / 2 * ‖g‖ * (η * M * (γ * ‖u‖)) :=
            mul_le_mul_of_nonneg_left hsq_u (by positivity)
        _ = (L₁ * (η * M)) / 2 * γ * (‖g‖ * ‖u‖) := by ring
        _ = 1 / 16 * γ * (‖g‖ * ‖u‖) := by rw [hL₁M]; ring
        _ ≤ 1 / 16 * γ * (‖g‖ * (3 / 2 * ‖g‖)) := by gcongr
        _ = 3 / 32 * γ * ‖g‖ ^ 2 := by ring
    have hγg_ge : 1 / 2 * η * M * ‖g‖ ≤ γ * ‖g‖ ^ 2 := by
      dsimp [γ]; split_ifs with h
      · have := mul_le_mul_of_nonneg_right hM_le (by positivity : 0 ≤ η * ‖g‖)
        linarith [show M / 2 * (η * ‖g‖) = 1 / 2 * η * M * ‖g‖ by ring,
          show ‖g‖ * (η * ‖g‖) = η * ‖g‖ ^ 2 by ring]
      · have hu0 : 0 < ‖u‖ := hM.trans (not_le.mp h)
        have := mul_le_mul_of_nonneg_left hu_le (by positivity : 0 ≤ 1 / 2 * η * M * ‖g‖ / ‖u‖)
        rw [div_mul_cancel₀ _ hu0.ne'] at this
        have hpos : 0 ≤ η * M / ‖u‖ * ‖g‖ ^ 2 := by positivity
        linarith [show 1 / 2 * η * M * ‖g‖ / ‖u‖ * (3 / 2 * ‖g‖) =
          3 / 4 * (η * M / ‖u‖ * ‖g‖ ^ 2) by ring]
    have hdesc : F (clippedStep' η M x u) - F x ≤ -(1 / 4) * (γ * ‖g‖ ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hin hγ_pos.le]
    linarith [show 0 ≤ 40 * η * ‖ξ‖ ^ 2 by positivity]
  · push Not at hξ
    have hM2 : η * M ^ 2 ≤ 2 * η * M * ‖g‖ := by
      nlinarith [mul_le_mul_of_nonneg_left hM_le (by positivity : 0 ≤ 2 * η * M)]
    have h1 : M * ‖g‖ ≤ 2 * ‖g‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hM_le (norm_nonneg g)]
    have h2 : ‖g‖ ^ 2 ≤ 16 * ‖ξ‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hξ.le 2; nlinarith
    have h3 : M * ‖g‖ ≤ 32 * ‖ξ‖ ^ 2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h3 hη.le]

private theorem clippedStep_pointwise_small {L₀ L₁ η M b₀ : ℝ} {F : H → ℝ}
    (hF : IsMinL0L1Smooth L₀ L₁ F) (hη : 0 < η) (hM : 0 < M) (hL₀η : L₀ * η ≤ 1 / 16)
    (hL₁M : L₁ * (η * M) = 1 / 8) (x e ξ : H) (he : ‖e‖ ≤ b₀)
    (hg_le : ‖gradient F x‖ ≤ M / 2) (hb_le : b₀ ≤ M / 8) :
    F (clippedStep' η M x (gradient F x + e + ξ)) - F x ≤
      -(1 / 2) * η * ‖gradient F x‖ ^ 2 - η * ⟪gradient F x, ξ⟫ + 5 / 4 * η * b₀ ^ 2 +
        (9 * L₀ * η ^ 2 + 9 * L₁ * ‖gradient F x‖ * η ^ 2 +
          8 * η * ‖gradient F x‖ ^ 2 / M ^ 2 + 20 * η * ‖gradient F x‖ / M) * ‖ξ‖ ^ 2 := by
  set g := gradient F x; set u := g + e + ξ
  have hL₀ := (isMinL0L1Smooth_iff.mp hF).1; have hL₁ := (isMinL0L1Smooth_iff.mp hF).2.1
  obtain ⟨hq_fine, _⟩ := clippedStep_pointwise_quad hF hη hM hL₀η hL₁M x u
  by_cases hle : ‖u‖ ≤ M
  · simp only [hle, ↓reduceIte] at hq_fine
    have hL₁g : L₁ * η * ‖g‖ ≤ 1 / 16 := by
      calc L₁ * η * ‖g‖ ≤ L₁ * η * (M / 2) := by gcongr
        _ = L₁ * (η * M) / 2 := by ring
        _ = 1 / 16 := by rw [hL₁M]; norm_num
    have huq := unclipped_quad_bound (ℓ := L₀ + L₁ * ‖g‖) (by positivity) hη.le (by linarith) g ξ he
    have hK_le : (L₀ + L₁ * ‖g‖) * η ^ 2 ≤ 9 * L₀ * η ^ 2 + 9 * L₁ * ‖g‖ * η ^ 2 +
        8 * η * ‖g‖ ^ 2 / M ^ 2 + 20 * η * ‖g‖ / M := by
      have : 0 ≤ 8 * L₀ * η ^ 2 + 8 * L₁ * ‖g‖ * η ^ 2 +
          8 * η * ‖g‖ ^ 2 / M ^ 2 + 20 * η * ‖g‖ / M := by positivity
      linarith
    linarith [mul_le_mul_of_nonneg_right hK_le (sq_nonneg ‖ξ‖),
      show L₀ / 2 * η ^ 2 * ‖u‖ ^ 2 + L₁ / 2 * ‖g‖ * (η * ‖u‖) ^ 2 =
        (L₀ + L₁ * ‖g‖) / 2 * (η * ‖u‖) ^ 2 by ring]
  · push Not at hle
    have hM4 : M ≤ 4 * ‖ξ‖ := by
      linarith [(norm_add_le (g + e) ξ).trans (add_le_add (norm_add_le g e) le_rfl)]
    have hM16 : M ^ 2 ≤ 16 * ‖ξ‖ ^ 2 := by have := pow_le_pow_left₀ hM.le hM4 2; nlinarith
    have hsn : ‖clippedStep' η M x u - x‖ ≤ η * M :=
      (norm_clippedStep_sub_le hη.le hM.le x u).trans (min_le_right _ _)
    have hquad :=
      hF.isMinModulusSmooth.apply_le_add_inner_add_half_mul_norm_sq x (clippedStep' η M x u)
    have hcs1 : ⟪g, clippedStep' η M x u - x⟫ ≤ ‖g‖ * (η * M) := (le_abs_self _).trans
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hsn (norm_nonneg g)))
    have ht1 : ‖g‖ * (η * M) ≤ 16 * η * ‖g‖ / M * ‖ξ‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hM]
      nlinarith [mul_le_mul_of_nonneg_left hM16 (by positivity : 0 ≤ η * ‖g‖)]
    have ht2 : (L₀ + L₁ * ‖g‖) / 2 * ‖clippedStep' η M x u - x‖ ^ 2 ≤
        (8 * L₀ * η ^ 2 + 8 * L₁ * ‖g‖ * η ^ 2) * ‖ξ‖ ^ 2 := by
      calc (L₀ + L₁ * ‖g‖) / 2 * ‖clippedStep' η M x u - x‖ ^ 2
          ≤ (L₀ + L₁ * ‖g‖) / 2 * (η * M) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsn 2) (by positivity)
        _ = (L₀ + L₁ * ‖g‖) / 2 * η ^ 2 * M ^ 2 := by ring
        _ ≤ (L₀ + L₁ * ‖g‖) / 2 * η ^ 2 * (16 * ‖ξ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hM16 (by positivity)
        _ = (8 * L₀ * η ^ 2 + 8 * L₁ * ‖g‖ * η ^ 2) * ‖ξ‖ ^ 2 := by ring
    have ht3 : 1 / 2 * η * ‖g‖ ^ 2 ≤ 8 * η * ‖g‖ ^ 2 / M ^ 2 * ‖ξ‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hM16 (by positivity : 0 ≤ 1 / 2 * η * ‖g‖ ^ 2 / M ^ 2)
      have h1 : 1 / 2 * η * ‖g‖ ^ 2 / M ^ 2 * M ^ 2 = 1 / 2 * η * ‖g‖ ^ 2 := by field_simp [hM.ne']
      linarith [show 1 / 2 * η * ‖g‖ ^ 2 / M ^ 2 * (16 * ‖ξ‖ ^ 2) =
        8 * η * ‖g‖ ^ 2 / M ^ 2 * ‖ξ‖ ^ 2 by ring]
    have ht4 : η * ⟪g, ξ⟫ ≤ 4 * η * ‖g‖ / M * ‖ξ‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hM]
      have hcs2 : ⟪g, ξ⟫ ≤ ‖g‖ * ‖ξ‖ := (le_abs_self _).trans (abs_real_inner_le_norm g ξ)
      have hmul : η * ⟪g, ξ⟫ * M ≤ η * (‖g‖ * ‖ξ‖) * (4 * ‖ξ‖) := by
        by_cases h0 : 0 ≤ ⟪g, ξ⟫
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hcs2 hη.le) hM4 hM.le (by positivity)
        · exact (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos hη.le (not_le.mp h0).le) hM.le).trans (by positivity)
      linarith [show η * (‖g‖ * ‖ξ‖) * (4 * ‖ξ‖) = 4 * η * ‖g‖ * ‖ξ‖ ^ 2 by ring]
    have hb_nn : 0 ≤ 5 / 4 * η * b₀ ^ 2 + (L₀ * η ^ 2 + L₁ * ‖g‖ * η ^ 2) * ‖ξ‖ ^ 2 := by positivity
    linarith [add_le_add (add_le_add ht1 ht2) (add_le_add ht3 ht4),
      show (16 * η * ‖g‖ / M * ‖ξ‖ ^ 2 + (8 * L₀ * η ^ 2 + 8 * L₁ * ‖g‖ * η ^ 2) * ‖ξ‖ ^ 2) +
        (8 * η * ‖g‖ ^ 2 / M ^ 2 * ‖ξ‖ ^ 2 + 4 * η * ‖g‖ / M * ‖ξ‖ ^ 2) +
        (L₀ * η ^ 2 + L₁ * ‖g‖ * η ^ 2) * ‖ξ‖ ^ 2 =
      (9 * L₀ * η ^ 2 + 9 * L₁ * ‖g‖ * η ^ 2 + 8 * η * ‖g‖ ^ 2 / M ^ 2 +
        20 * η * ‖g‖ / M) * ‖ξ‖ ^ 2 by ring]

/-- **Deterministic biased clipped gradient descent complexity** under `IsMinL0L1Smooth`. -/
theorem IsMinL0L1Smooth.exists_grad_le_of_clippedStep_biased {L₀ L₁ FStar ε b₀ : ℝ} {F : H → ℝ}
    (hF : IsMinL0L1Smooth L₀ L₁ F) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hε : 0 < ε) (hb₀ : 0 ≤ b₀)
    {x gHat : ℕ → H}
    (hx : ∀ t, x (t + 1) = clippedStep' (16 * L₀)⁻¹ (2 * L₀ / L₁) (x t) (gHat t))
    (hbias : ∀ t, ‖gHat t - gradient F (x t)‖ ≤ b₀) (hlow : ∀ z, FStar ≤ F z) {K : ℕ}
    (hK : 128 * (L₀ * (F (x 0) - FStar) / ε ^ 2 + L₁ ^ 2 * (F (x 0) - FStar) / L₀) < (K : ℝ)) :
    ∃ t < K, ‖gradient F (x t)‖ ≤ ε + 32 * b₀ := by
  by_contra! hgt
  set η : ℝ := (16 * L₀)⁻¹; set M : ℝ := 2 * L₀ / L₁
  have hη : 0 < η := by positivity
  have hM : 0 < M := by positivity
  have hL₀η : L₀ * η ≤ 1 / 16 := by
    have : L₀ * η = 1 / 16 := by dsimp [η]; field_simp [hL₀.ne']
    linarith
  have hL₁M : L₁ * (η * M) = 1 / 8 := by dsimp [η, M]; field_simp [hL₀.ne', hL₁.ne']; ring
  set δ : ℝ := (64 * L₀ / ε ^ 2 + 128 * L₁ ^ 2 / L₀)⁻¹; have hδ_pos : 0 < δ := by positivity
  have hstep : ∀ t ∈ Finset.range K, δ ≤ F (x t) - F (x (t + 1)) := fun t ht ↦ by
    have hlarge : ε + 32 * b₀ < ‖gradient F (x t)‖ := hgt t (Finset.mem_range.mp ht)
    let e : H := gHat t - gradient F (x t)
    rw [hx t, show gHat t = gradient F (x t) + e by simp [e]]
    by_cases hcase : M / 2 ≤ ‖gradient F (x t)‖
    · have hp := clippedStep_pointwise_large hF hη hM hL₀η hL₁M (x t) e 0 (hbias t) hcase
        (by linarith)
      simp only [add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero] at hp
      have h1 : L₀ / (64 * L₁ ^ 2) ≤ 1 / 8 * η * M * ‖gradient F (x t)‖ := by
        have hηM : η * M = (8 * L₁)⁻¹ := by dsimp [η, M]; field_simp [hL₀.ne', hL₁.ne']; ring
        have hcase' : L₀ / L₁ ≤ ‖gradient F (x t)‖ := by
          linarith [show M / 2 = L₀ / L₁ by dsimp [M]; ring]
        calc L₀ / (64 * L₁ ^ 2) = 1 / 8 * (8 * L₁)⁻¹ * (L₀ / L₁) := by
              field_simp [hL₁.ne']; ring
          _ ≤ 1 / 8 * (8 * L₁)⁻¹ * ‖gradient F (x t)‖ :=
              mul_le_mul_of_nonneg_left hcase' (by positivity)
          _ = 1 / 8 * η * M * ‖gradient F (x t)‖ := by rw [← hηM]; ring
      have h2 : δ ≤ L₀ / (64 * L₁ ^ 2) := by
        dsimp [δ]; rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 ≤ 64 * L₀ / ε ^ 2 * L₀ := by positivity
        have hEq : 128 * L₁ ^ 2 / L₀ * L₀ = 128 * L₁ ^ 2 := by field_simp [hL₀.ne']
        linarith [sq_nonneg L₁, show L₀ * (64 * L₀ / ε ^ 2 + 128 * L₁ ^ 2 / L₀) =
          64 * L₀ / ε ^ 2 * L₀ + 128 * L₁ ^ 2 / L₀ * L₀ by ring]
      linarith
    · push Not at hcase
      have hp := clippedStep_pointwise_small hF hη hM hL₀η hL₁M (x t) e 0 (hbias t) hcase.le
        (by linarith)
      simp only [add_zero, inner_zero_right, mul_zero, sub_zero, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hp
      have hb_sq : b₀ ^ 2 ≤ ‖gradient F (x t)‖ ^ 2 / 1024 := by
        have := pow_le_pow_left₀ (by positivity) (by linarith : 32 * b₀ ≤ ‖gradient F (x t)‖) 2
        linarith
      have h1 : ε ^ 2 / (64 * L₀) ≤ 1 / 2 * η * ‖gradient F (x t)‖ ^ 2 - 5 / 4 * η * b₀ ^ 2 := by
        have hg_sq : ε ^ 2 ≤ ‖gradient F (x t)‖ ^ 2 := pow_le_pow_left₀ hε.le (by linarith) 2
        have hEq : 1 / 4 * η * ε ^ 2 = ε ^ 2 / (64 * L₀) := by dsimp [η]; field_simp [hL₀.ne']; ring
        nlinarith [mul_le_mul_of_nonneg_left hb_sq hη.le, mul_le_mul_of_nonneg_left hg_sq hη.le]
      have h2 : δ ≤ ε ^ 2 / (64 * L₀) := by
        dsimp [δ]; rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 ≤ ε ^ 2 * (128 * L₁ ^ 2 / L₀) := by positivity
        have hEq : ε ^ 2 * (64 * L₀ / ε ^ 2) = 64 * L₀ := by field_simp [hε.ne']
        linarith [show ε ^ 2 * (64 * L₀ / ε ^ 2 + 128 * L₁ ^ 2 / L₀) =
          ε ^ 2 * (64 * L₀ / ε ^ 2) + ε ^ 2 * (128 * L₁ ^ 2 / L₀) by ring]
      linarith
  have hsum : (K : ℝ) * δ ≤ ∑ t ∈ Finset.range K, (F (x t) - F (x (t + 1))) := by
    simpa using Finset.sum_le_sum hstep
  rw [Finset.sum_range_sub' (fun t ↦ F (x t)) K] at hsum
  have hmul := mul_le_mul_of_nonneg_right
    (show (K : ℝ) * δ ≤ F (x 0) - FStar by linarith [hlow (x K)]) (inv_nonneg.mpr hδ_pos.le)
  rw [mul_assoc, mul_inv_cancel₀ hδ_pos.ne', mul_one] at hmul
  have hΔ : 0 ≤ F (x 0) - FStar := sub_nonneg.mpr (hlow (x 0))
  have hbound : (F (x 0) - FStar) * δ⁻¹ ≤
      128 * (L₀ * (F (x 0) - FStar) / ε ^ 2 + L₁ ^ 2 * (F (x 0) - FStar) / L₀) := by
    dsimp [δ]; rw [inv_inv]; have : 0 ≤ L₀ * (F (x 0) - FStar) / ε ^ 2 := by positivity
    linarith [show (F (x 0) - FStar) * (64 * L₀ / ε ^ 2 + 128 * L₁ ^ 2 / L₀) =
      64 * (L₀ * (F (x 0) - FStar) / ε ^ 2) + 128 * (L₁ ^ 2 * (F (x 0) - FStar) / L₀) by ring]
  linarith

/-- **Unified deterministic biased convergence of `adaptiveClippedGDStep`** at `σ = 0` across
all `0 ≤ L₁` (including `L₁ = 0`). -/
theorem IsMinL0L1Smooth.exists_grad_le_of_adaptiveClippedGDStep_det {L₀ L₁ FStar ε b₀ : ℝ}
    {F : H → ℝ} (hF : IsMinL0L1Smooth L₀ L₁ F) (hL₀ : 0 < L₀) (hε : 0 < ε) (hb₀ : 0 ≤ b₀)
    {x gHat : ℕ → H} (hx : ∀ t, x (t + 1) = adaptiveClippedGDStep L₀ L₁ ε 0 (x t) (gHat t))
    (hbias : ∀ t, ‖gHat t - gradient F (x t)‖ ≤ b₀) (hlow : ∀ z, FStar ≤ F z) {K : ℕ}
    (hK : 128 * (L₀ * (F (x 0) - FStar) / ε ^ 2 + L₁ ^ 2 * (F (x 0) - FStar) / L₀) < (K : ℝ)) :
    ∃ t < K, ‖gradient F (x t)‖ ≤ ε + 32 * b₀ := by
  rcases lt_or_eq_of_le (isMinL0L1Smooth_iff.mp hF).2.1 with hL₁ | hL₁₀
  · have hx' : ∀ t, x (t + 1) = clippedStep' (16 * L₀)⁻¹ (2 * L₀ / L₁) (x t) (gHat t) := fun t ↦ by
      simp only [hx t, adaptiveClippedGDStep_apply, hL₁, ↓reduceIte]
      have hη : clippedGDStepsize L₀ L₁ ε 0 = (16 * L₀)⁻¹ := by simp [clippedGDStepsize]
      have hM : clippedGDThreshold L₀ L₁ ε 0 = 2 * L₀ / L₁ := by
        rw [clippedGDThreshold_def, hη]; field_simp [hL₀.ne', hL₁.ne']; ring
      rw [hη, hM]
    exact hF.exists_grad_le_of_clippedStep_biased hL₀ hL₁ hε hb₀ hx' hbias hlow hK
  · subst hL₁₀
    have hLip : TauCeti.HasLipschitzGrad L₀ F (gradient F) :=
      hasLipschitzGrad_iff_isMinL0L1Smooth_zero.mpr hF
    have hx' : ∀ t, x (t + 1) = sgdStep (8 * L₀)⁻¹ (x t) (gHat t) := fun t ↦ by
      simp only [hx t, adaptiveClippedGDStep_apply, lt_irrefl, ↓reduceIte, sgdStepsize_def]
    have hK' : 32 * L₀ * (F (x 0) - FStar) / ε ^ 2 < (K : ℝ) := by
      have h1 : 0 ≤ L₀ * (F (x 0) - FStar) / ε ^ 2 :=
        div_nonneg (mul_nonneg hL₀.le (sub_nonneg.mpr (hlow (x 0)))) (sq_nonneg ε)
      have h32 : 32 * L₀ * (F (x 0) - FStar) / ε ^ 2 =
          32 * (L₀ * (F (x 0) - FStar) / ε ^ 2) := by ring
      linarith [show (0 : ℝ) ^ 2 * (F (x 0) - FStar) / L₀ = 0 by ring]
    obtain ⟨t, ht, hgt⟩ := exists_grad_le_of_sgdStep_biased hLip hL₀ hε hb₀ hx' hbias hlow hK'
    exact ⟨t, ht, hgt.trans (by linarith)⟩

private theorem clippedGDStepsize_bounds {L₀ L₁ ε σ : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁)
    (hε : 0 < ε) (hσ : 0 ≤ σ) :
    0 < min ε (L₀ / L₁) ∧ 0 < clippedGDStepsize L₀ L₁ ε σ ∧
      L₀ * clippedGDStepsize L₀ L₁ ε σ ≤ 1 / 16 ∧
      8192 * L₀ * clippedGDStepsize L₀ L₁ ε σ * σ ^ 2 ≤ min ε (L₀ / L₁) ^ 2 ∧
      0 < clippedGDThreshold L₀ L₁ ε σ ∧
      L₁ * (clippedGDStepsize L₀ L₁ ε σ * clippedGDThreshold L₀ L₁ ε σ) = 1 / 8 ∧
      2 * min ε (L₀ / L₁) ≤ clippedGDThreshold L₀ L₁ ε σ ∧
      1024 * σ ^ 2 ≤ clippedGDThreshold L₀ L₁ ε σ * min ε (L₀ / L₁) ∧
      2048 * σ ^ 2 ≤ clippedGDThreshold L₀ L₁ ε σ ^ 2 := by
  set εTilde := min ε (L₀ / L₁); set η := clippedGDStepsize L₀ L₁ ε σ
  set M := clippedGDThreshold L₀ L₁ ε σ
  have hεT : 0 < εTilde := lt_min hε (div_pos hL₀ hL₁)
  have hεT_L : L₁ * εTilde ≤ L₀ := (le_div_iff₀' hL₁).mp (min_le_right _ _)
  have hη_eq : η = if σ = 0 then (16 * L₀)⁻¹
      else min ((16 * L₀)⁻¹) (εTilde ^ 2 / (8192 * L₀ * σ ^ 2)) := by
    simp [η, clippedGDStepsize, hL₁, εTilde]
  have hη_pos : 0 < η := by
    rw [hη_eq]; split_ifs with h0
    · positivity
    · have : 0 < σ := lt_of_le_of_ne hσ (Ne.symm h0); positivity
  have hL₀η : L₀ * η ≤ 1 / 16 := by
    have hle : η ≤ (16 * L₀)⁻¹ := by rw [hη_eq]; split_ifs; exacts [le_rfl, min_le_left _ _]
    have hEq : L₀ * (16 * L₀)⁻¹ = 1 / 16 := by field_simp [hL₀.ne']
    linarith [mul_le_mul_of_nonneg_left hle hL₀.le]
  have hσ_b : 8192 * L₀ * η * σ ^ 2 ≤ εTilde ^ 2 := by
    rw [hη_eq]; split_ifs with h0
    · rw [h0]; norm_num; positivity
    · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm h0)
      calc 8192 * L₀ * min ((16 * L₀)⁻¹) (εTilde ^ 2 / (8192 * L₀ * σ ^ 2)) * σ ^ 2
          ≤ 8192 * L₀ * (εTilde ^ 2 / (8192 * L₀ * σ ^ 2)) * σ ^ 2 := by
            gcongr; exact min_le_right _ _
        _ = εTilde ^ 2 := by field_simp [hL₀.ne', hσ_pos.ne']
  have hM_def : M = (8 * L₁ * η)⁻¹ := rfl
  have hM_pos : 0 < M := by rw [hM_def]; positivity
  have hL₁M : L₁ * (η * M) = 1 / 8 := by rw [hM_def]; field_simp [hL₁.ne', hη_pos.ne']
  have hηM : η * M = (8 * L₁)⁻¹ := by rw [hM_def]; field_simp [hL₁.ne', hη_pos.ne']
  have h2εM : 2 * εTilde ≤ M := by
    have hML : 2 * (L₀ / L₁) ≤ M := by
      rw [← mul_le_mul_iff_right₀ hη_pos, hηM]
      linarith [mul_le_mul_of_nonneg_right hL₀η (inv_nonneg.mpr hL₁.le),
        show η * (2 * (L₀ / L₁)) = 2 * (L₀ * η * L₁⁻¹) by ring,
        show (8 * L₁)⁻¹ = 1 / 8 * L₁⁻¹ by ring]
    linarith [min_le_right ε (L₀ / L₁)]
  have h1024 : 1024 * σ ^ 2 ≤ M * εTilde := by
    have _hmul : 8192 * (L₁ * εTilde) * η * σ ^ 2 ≤ εTilde ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hεT_L (by positivity : 0 ≤ 8192 * η * σ ^ 2)]
    have hdiv : 8192 * L₁ * η * σ ^ 2 ≤ εTilde := by nlinarith
    rw [← mul_le_mul_iff_left₀ (by positivity : 0 < 8 * L₁ * η),
      show M * εTilde * (8 * L₁ * η) = εTilde by rw [hM_def]; field_simp [hL₁.ne', hη_pos.ne']]
    linarith
  exact ⟨hεT, hη_pos, hL₀η, hσ_b, hM_pos, hL₁M, h2εM, h1024, by nlinarith⟩

/-- **One-step conditional expectation decrease of biased stochastic `clippedStep`** on any
probability space `(α, ρ)` under `IsMinL0L1Smooth`. -/
theorem IsMinL0L1Smooth.clippedStep_one_step_expectation {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} [IsProbabilityMeasure ρ] {L₀ L₁ ε σ b₀ : ℝ} {F : H → ℝ}
    (hF : IsMinL0L1Smooth L₀ L₁ F) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hε : 0 < ε) (hσ : 0 ≤ σ)
    (hb₀ : 0 ≤ b₀) (x : H) {e ξ : α → H} (he : ∀ s, ‖e s‖ ≤ b₀) (hξ : MemLp ξ 2 ρ)
    (hξ_zero : ∫ s, ξ s ∂ρ = 0) (hξ_var : ∫ s, ‖ξ s‖ ^ 2 ∂ρ ≤ σ ^ 2)
    (hF_int : Integrable (fun s ↦
      F (clippedStep' (clippedGDStepsize L₀ L₁ ε σ) (clippedGDThreshold L₀ L₁ ε σ) x
        (gradient F x + e s + ξ s))) ρ) :
    min (1 / 4 * clippedGDStepsize L₀ L₁ ε σ * ‖gradient F x‖ ^ 2)
        (1 / 16 * clippedGDStepsize L₀ L₁ ε σ * clippedGDThreshold L₀ L₁ ε σ * ‖gradient F x‖) ≤
      F x - ∫ s, F (clippedStep' (clippedGDStepsize L₀ L₁ ε σ) (clippedGDThreshold L₀ L₁ ε σ) x
          (gradient F x + e s + ξ s)) ∂ρ +
        if b₀ ≤ clippedGDThreshold L₀ L₁ ε σ / 8 then
          5 / 4 * clippedGDStepsize L₀ L₁ ε σ * b₀ ^ 2 +
            1 / 64 * clippedGDStepsize L₀ L₁ ε σ * min ε (L₀ / L₁) ^ 2
        else 5 * clippedGDStepsize L₀ L₁ ε σ * clippedGDThreshold L₀ L₁ ε σ * b₀ := by
  obtain ⟨hεT, hη, hL₀η, hσ_b, hM, hL₁M, h2εM, h1024, h2048⟩ :=
    clippedGDStepsize_bounds hL₀ hL₁ hε hσ
  set εTilde := min ε (L₀ / L₁); set η := clippedGDStepsize L₀ L₁ ε σ
  set M := clippedGDThreshold L₀ L₁ ε σ; set g := gradient F x
  split_ifs with hb_case
  · by_cases hg_case : M / 2 ≤ ‖g‖
    · have hint := integral_sub_le_of_linear_quad hF_int hξ hξ_zero hξ_var g (F x)
        (-(1 / 8) * η * M * ‖g‖) 0 (40 * η) (by positivity) fun s ↦ by
          simpa using clippedStep_pointwise_large hF hη hM hL₀η hL₁M x (e s) (ξ s) (he s)
            hg_case (by linarith)
      have h1 : 1024 * σ ^ 2 ≤ M * ‖g‖ := by nlinarith
      have h40 : 40 * η * σ ^ 2 ≤ 1 / 16 * η * M * ‖g‖ := by
        nlinarith [mul_le_mul_of_nonneg_left h1 hη.le]
      have : 0 ≤ 5 / 4 * η * b₀ ^ 2 + 1 / 64 * η * εTilde ^ 2 := by positivity
      linarith [min_le_right (1 / 4 * η * ‖g‖ ^ 2) (1 / 16 * η * M * ‖g‖)]
    · push Not at hg_case
      set Kξ := 9 * L₀ * η ^ 2 + 9 * L₁ * ‖g‖ * η ^ 2 +
        8 * η * ‖g‖ ^ 2 / M ^ 2 + 20 * η * ‖g‖ / M
      have hint := integral_sub_le_of_linear_quad hF_int hξ hξ_zero hξ_var g (F x)
        (-(1 / 2) * η * ‖g‖ ^ 2 + 5 / 4 * η * b₀ ^ 2) η Kξ (by positivity) fun s ↦ by
          linarith [clippedStep_pointwise_small hF hη hM hL₀η hL₁M x (e s) (ξ s) (he s)
            hg_case.le hb_case]
      have hp1 : 9 * L₀ * η ^ 2 * σ ^ 2 ≤ 9 / 8192 * η * εTilde ^ 2 := by nlinarith
      have hp2 : 9 * L₁ * ‖g‖ * η ^ 2 * σ ^ 2 ≤
          9 / 16384 * η * ‖g‖ ^ 2 + 9 / 16384 * η * εTilde ^ 2 := by
        have hεT_L : L₁ * εTilde ≤ L₀ := (le_div_iff₀' hL₁).mp (min_le_right _ _)
        have hL₁_b : 8192 * L₁ * η * σ ^ 2 ≤ εTilde := by
          nlinarith [mul_le_mul_of_nonneg_right hεT_L (by positivity : 0 ≤ 8192 * η * σ ^ 2)]
        nlinarith [mul_le_mul_of_nonneg_left hL₁_b (by positivity : 0 ≤ 9 * η * ‖g‖),
          mul_nonneg hη.le (sq_nonneg (‖g‖ - εTilde))]
      have hp3 : 8 * η * ‖g‖ ^ 2 / M ^ 2 * σ ^ 2 ≤ 8 / 2048 * η * ‖g‖ ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hM)]
        nlinarith [mul_le_mul_of_nonneg_left h2048 (by positivity : 0 ≤ η * ‖g‖ ^ 2)]
      have hp4 : 20 * η * ‖g‖ / M * σ ^ 2 ≤
          10 / 1024 * η * ‖g‖ ^ 2 + 10 / 1024 * η * εTilde ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hM]
        nlinarith [mul_le_mul_of_nonneg_left h1024 (by positivity : 0 ≤ 20 * η * ‖g‖),
          mul_nonneg (sq_nonneg (‖g‖ - εTilde)) (mul_nonneg hη.le hM.le)]
      have _hK_eq : Kξ * σ ^ 2 = 9 * L₀ * η ^ 2 * σ ^ 2 + 9 * L₁ * ‖g‖ * η ^ 2 * σ ^ 2 +
          8 * η * ‖g‖ ^ 2 / M ^ 2 * σ ^ 2 + 20 * η * ‖g‖ / M * σ ^ 2 := by dsimp [Kξ]; ring
      have hpos1 : 0 ≤ η * ‖g‖ ^ 2 := by positivity
      have hpos2 : 0 ≤ η * εTilde ^ 2 := by positivity
      linarith [min_le_left (1 / 4 * η * ‖g‖ ^ 2) (1 / 16 * η * M * ‖g‖)]
  · push Not at hb_case
    by_cases hg4 : 4 * b₀ ≤ ‖g‖
    · have hint := integral_sub_le_of_linear_quad hF_int hξ hξ_zero hξ_var g (F x)
        (-(1 / 8) * η * M * ‖g‖) 0 (40 * η) (by positivity) fun s ↦ by
          simpa using clippedStep_pointwise_large hF hη hM hL₀η hL₁M x (e s) (ξ s) (he s)
            (by linarith) hg4
      have hMg_ge : M * εTilde ≤ M * ‖g‖ := mul_le_mul_of_nonneg_left (by linarith) hM.le
      have h40 : 40 * η * σ ^ 2 ≤ 1 / 16 * η * M * ‖g‖ := by
        have h2 := mul_le_mul_of_nonneg_left (h1024.trans hMg_ge) hη.le
        linarith [show 0 ≤ η * σ ^ 2 by positivity]
      linarith [min_le_right (1 / 4 * η * ‖g‖ ^ 2) (1 / 16 * η * M * ‖g‖),
        show 0 ≤ 5 * η * M * b₀ by positivity]
    · push Not at hg4
      have hint := integral_sub_le_of_linear_quad hF_int hξ hξ_zero hξ_var g (F x)
        (5 * η * M * b₀ - min (1 / 4 * η * ‖g‖ ^ 2) (1 / 16 * η * M * ‖g‖))
        0 0 le_rfl fun s ↦ by
          obtain ⟨_, hcoarse⟩ := clippedStep_pointwise_quad hF hη hM hL₀η hL₁M x (g + e s + ξ s)
          have h1 : 1 / 32 * η * M ^ 2 ≤ 1 / 4 * (η * M * b₀) := by
            have := mul_le_mul_of_nonneg_left (show M ≤ 8 * b₀ by linarith)
              (by positivity : 0 ≤ 1 / 32 * η * M)
            linarith [show 1 / 32 * η * M * M = 1 / 32 * η * M ^ 2 by ring,
              show 1 / 32 * η * M * (8 * b₀) = 1 / 4 * (η * M * b₀) by ring]
          have h2 : ‖gradient F x‖ * (η * M) ≤ 4 * (η * M * b₀) := by
            have := mul_le_mul_of_nonneg_right (show ‖gradient F x‖ ≤ 4 * b₀ from hg4.le)
              (by positivity : 0 ≤ η * M)
            linarith [show 4 * b₀ * (η * M) = 4 * (η * M * b₀) by ring]
          have _h3 : 1 / 16 * η * M * ‖g‖ = 1 / 16 * (‖gradient F x‖ * (η * M)) := by
            change 1 / 16 * η * M * ‖g‖ = 1 / 16 * (‖g‖ * (η * M)); ring
          linarith [min_le_right (1 / 4 * η * ‖g‖ ^ 2) (1 / 16 * η * M * ‖g‖),
            show 0 ≤ η * M * b₀ by positivity]
      linarith

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem le_half_add_sq_div_two {a β : ℝ} (hβ : 0 < β) :
    a ≤ β / 2 + a ^ 2 / (2 * β) := by
  rw [← sub_nonneg, show β / 2 + a ^ 2 / (2 * β) - a = (a - β) ^ 2 / (2 * β) by
    field_simp [hβ.ne']; ring]; positivity

private theorem clippedStep_one_step_linearized {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} [IsProbabilityMeasure ρ] {L₀ L₁ ε σ b₀ : ℝ} {F : H → ℝ}
    (hF : IsMinL0L1Smooth L₀ L₁ F) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hε : 0 < ε) (hσ : 0 ≤ σ)
    (hb₀ : 0 ≤ b₀) (x : H) {e ξ : α → H} (he : ∀ s, ‖e s‖ ≤ b₀) (hξ : MemLp ξ 2 ρ)
    (hξ_zero : ∫ s, ξ s ∂ρ = 0) (hξ_var : ∫ s, ‖ξ s‖ ^ 2 ∂ρ ≤ σ ^ 2)
    (hF_int : Integrable (fun s ↦
      F (clippedStep' (clippedGDStepsize L₀ L₁ ε σ) (clippedGDThreshold L₀ L₁ ε σ) x
        (gradient F x + e s + ξ s))) ρ) :
    let εTilde := min ε (L₀ / L₁); let η := clippedGDStepsize L₀ L₁ ε σ
    let M := clippedGDThreshold L₀ L₁ ε σ
    let W := max (2 / (η * max (εTilde / 2) (32 * b₀))) (16 / (η * M))
    0 < W ∧ W ≤ 8 / (η * εTilde) ∧
      ‖gradient F x‖ ≤
        W * (F x - ∫ s, F (clippedStep' η M x (gradient F x + e s + ξ s)) ∂ρ) +
          1 / 2 * εTilde + 96 * b₀ := by
  obtain ⟨hεT, hη, _, _, hM, _, h2εM, _, _⟩ := clippedGDStepsize_bounds hL₀ hL₁ hε hσ
  set εTilde := min ε (L₀ / L₁); set η := clippedGDStepsize L₀ L₁ ε σ
  set M := clippedGDThreshold L₀ L₁ ε σ; set β := max (εTilde / 2) (32 * b₀)
  set W := max (2 / (η * β)) (16 / (η * M))
  have hβ_pos : 0 < β := lt_of_lt_of_le (half_pos hεT) (le_max_left _ _)
  have hW_pos : 0 < W := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hW_le : W ≤ 8 / (η * εTilde) := max_le
    (by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [le_max_left (εTilde / 2) (32 * b₀)])
    (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
  have hone := hF.clippedStep_one_step_expectation hL₀ hL₁ hε hσ hb₀ x he hξ hξ_zero hξ_var hF_int
  set D := min (1 / 4 * η * ‖gradient F x‖ ^ 2) (1 / 16 * η * M * ‖gradient F x‖)
  have hu_le : ‖gradient F x‖ ≤ β / 2 + W * D := by
    rcases min_cases (1 / 4 * η * ‖gradient F x‖ ^ 2) (1 / 16 * η * M * ‖gradient F x‖) with
      ⟨hD, _⟩ | ⟨hD, _⟩
    · have hD_eq : D = 1 / 4 * η * ‖gradient F x‖ ^ 2 := hD
      have hmul := mul_le_mul_of_nonneg_right (le_max_left (2 / (η * β)) (16 / (η * M)))
        (show 0 ≤ D by rw [hD_eq]; positivity)
      have hEq : 2 / (η * β) * D = ‖gradient F x‖ ^ 2 / (2 * β) := by
        rw [hD_eq]; field_simp [hη.ne', hβ_pos.ne']; ring
      linarith [le_half_add_sq_div_two (a := ‖gradient F x‖) hβ_pos]
    · have hD_eq : D = 1 / 16 * η * M * ‖gradient F x‖ := hD
      have hmul := mul_le_mul_of_nonneg_right (le_max_right (2 / (η * β)) (16 / (η * M)))
        (show 0 ≤ D by rw [hD_eq]; positivity)
      have hEq : 16 / (η * M) * D = ‖gradient F x‖ := by rw [hD_eq]; field_simp [hη.ne', hM.ne']
      linarith
  have hβ_half : β / 2 ≤ 1 / 4 * εTilde + 16 * b₀ := by
    linarith [max_le (show εTilde / 2 ≤ εTilde / 2 + 32 * b₀ by linarith)
      (show 32 * b₀ ≤ εTilde / 2 + 32 * b₀ by linarith)]
  have hmul_one := mul_le_mul_of_nonneg_left hone hW_pos.le
  refine ⟨hW_pos, hW_le, ?_⟩
  split_ifs at hmul_one with hb_case
  · have hWb : W * (5 / 4 * η * b₀ ^ 2) ≤ 5 / 2 * b₀ := by
      rcases max_cases (2 / (η * β)) (16 / (η * M)) with ⟨hW_eq, _⟩ | ⟨hW_eq, _⟩
      · rw [show W = 2 / (η * β) from hW_eq,
          show 2 / (η * β) * (5 / 4 * η * b₀ ^ 2) = 5 / 2 * b₀ ^ 2 / β by
            field_simp [hη.ne', hβ_pos.ne']; ring, div_le_iff₀ hβ_pos]
        nlinarith [le_max_right (εTilde / 2) (32 * b₀)]
      · rw [show W = 16 / (η * M) from hW_eq,
          show 16 / (η * M) * (5 / 4 * η * b₀ ^ 2) = 20 * b₀ ^ 2 / M by
            field_simp [hη.ne', hM.ne']; ring, div_le_iff₀ hM]; nlinarith
    have hWε : W * (1 / 64 * η * εTilde ^ 2) ≤ 1 / 8 * εTilde := by
      linarith [mul_le_mul_of_nonneg_right hW_le (by positivity : 0 ≤ 1 / 64 * η * εTilde ^ 2),
        show 8 / (η * εTilde) * (1 / 64 * η * εTilde ^ 2) = 1 / 8 * εTilde by
          field_simp [hη.ne', hεT.ne']; ring]
    linarith
  · push Not at hb_case
    have hW_eq : W = 16 / (η * M) := max_eq_right <| by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [le_max_right (εTilde / 2) (32 * b₀)]
    have hWMb : W * (5 * η * M * b₀) = 80 * b₀ := by rw [hW_eq]; field_simp [hη.ne', hM.ne']; ring
    linarith

/-- **Multi-step stochastic biased clipped gradient descent convergence** over an arbitrary
probability space `(α, ρ)` (Zhang, Jin, Fang, and Wang, NeurIPS 2020). -/
theorem IsMinL0L1Smooth.stochastic_clippedGD_convergence {T : ℕ} {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} [IsProbabilityMeasure ρ] {L₀ L₁ FStar ε σ b₀ : ℝ} {F : H → ℝ}
    (hF : IsMinL0L1Smooth L₀ L₁ F) (hT : 0 < T) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hε : 0 < ε)
    (hσ : 0 ≤ σ) (hb₀ : 0 ≤ b₀) (x₀ : H) (hlow : ∀ z, FStar ≤ F z) {e ξ : ℕ → H → α → H}
    (he : ∀ t x s, ‖e t x s‖ ≤ b₀) (hξ_mem : ∀ t x, MemLp (ξ t x) 2 ρ)
    (hξ_zero : ∀ t x, ∫ s, ξ t x s ∂ρ = 0) (hξ_var : ∀ t x, ∫ s, ‖ξ t x s‖ ^ 2 ∂ρ ≤ σ ^ 2)
    (hF_step0 : Integrable (fun s ↦
      F (clippedStep' (clippedGDStepsize L₀ L₁ ε σ) (clippedGDThreshold L₀ L₁ ε σ) x₀
        (gradient F x₀ + e 0 x₀ s + ξ 0 x₀ s))) ρ)
    (hF_int : ∀ t ≤ T, Integrable (fun ω ↦ F (stochasticTraj x₀
      (fun k x s ↦ clippedStep' (clippedGDStepsize L₀ L₁ ε σ) (clippedGDThreshold L₀ L₁ ε σ) x
        (gradient F x + e k x s + ξ k x s)) t ω)) (Measure.pi fun _ : Fin T ↦ ρ))
    (hg_int : ∀ t : Fin T, Integrable (fun ω ↦ ‖gradient F (stochasticTraj x₀
      (fun k x s ↦ clippedStep' (clippedGDStepsize L₀ L₁ ε σ) (clippedGDThreshold L₀ L₁ ε σ) x
        (gradient F x + e k x s + ξ k x s)) t.val ω)‖) (Measure.pi fun _ : Fin T ↦ ρ))
    (hT_bound : 131072 * (L₀ * (F x₀ - FStar) / ε ^ 2 + L₁ ^ 2 * (F x₀ - FStar) / L₀ +
      (F x₀ - FStar) * σ ^ 2 * max (L₀ / ε ^ 4) (L₁ ^ 4 / L₀ ^ 3)) ≤ (T : ℝ)) :
    (T : ℝ)⁻¹ * ∑ t : Fin T, ∫ ω, ‖gradient F (stochasticTraj x₀
        (fun k x s ↦ clippedStep' (clippedGDStepsize L₀ L₁ ε σ) (clippedGDThreshold L₀ L₁ ε σ) x
          (gradient F x + e k x s + ξ k x s)) t.val ω)‖ ∂(Measure.pi fun _ : Fin T ↦ ρ) ≤
      ε + 96 * b₀ := by
  obtain ⟨hεT, hη, _, _, _, _, _, _, _⟩ := clippedGDStepsize_bounds hL₀ hL₁ hε hσ
  set εTilde := min ε (L₀ / L₁); set η := clippedGDStepsize L₀ L₁ ε σ
  set M := clippedGDThreshold L₀ L₁ ε σ
  set W := max (2 / (η * max (εTilde / 2) (32 * b₀))) (16 / (η * M))
  set step : ℕ → H → α → H := fun k x s ↦ clippedStep' η M x (gradient F x + e k x s + ξ k x s)
  have hlin0 := clippedStep_one_step_linearized hF hL₀ hL₁ hε hσ hb₀ x₀ (he 0 x₀)
    (hξ_mem 0 x₀) (hξ_zero 0 x₀) (hξ_var 0 x₀) hF_step0
  have havg := stochasticTraj_average_bound hT x₀ step (F := F) (ψ := fun z ↦ ‖gradient F z‖)
    (R := 1 / 2 * εTilde + 96 * b₀) hlin0.1 hlow hF_int hg_int
    fun t x hInt ↦ by
      linarith [(clippedStep_one_step_linearized hF hL₀ hL₁ hε hσ hb₀ x (he t.val x)
        (hξ_mem t.val x) (hξ_zero t.val x) (hξ_var t.val x) hInt).2.2]
  set Δ := F x₀ - FStar; have hΔ : 0 ≤ Δ := sub_nonneg.mpr (hlow x₀)
  have _hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hWΔ : W * Δ / (T : ℝ) ≤ 8 * Δ / ((T : ℝ) * η * εTilde) := by
    calc W * Δ / (T : ℝ) ≤ (8 / (η * εTilde)) * Δ / (T : ℝ) := by gcongr; exact hlin0.2.1
      _ = 8 * Δ / ((T : ℝ) * η * εTilde) := by ring
  have htele : 8 * Δ / ((T : ℝ) * η * εTilde) ≤ 1 / 2 * εTilde := by
    rw [div_le_iff₀ (by positivity)]
    suffices h16 : 16 * Δ / (η * εTilde ^ 2) ≤ (T : ℝ) by
      calc 8 * Δ = (16 * Δ / (η * εTilde ^ 2)) * (1 / 2 * η * εTilde ^ 2) := by
            field_simp [hη.ne', hεT.ne']; ring
        _ ≤ (T : ℝ) * (1 / 2 * η * εTilde ^ 2) := mul_le_mul_of_nonneg_right h16 (by positivity)
        _ = 1 / 2 * εTilde * ((T : ℝ) * η * εTilde) := by ring
    refine le_trans ?_ hT_bound
    have hη_inv : η⁻¹ ≤ 16 * L₀ + 8192 * L₀ * σ ^ 2 / εTilde ^ 2 := by
      have hη_eq : η = if σ = 0 then (16 * L₀)⁻¹
          else min ((16 * L₀)⁻¹) (εTilde ^ 2 / (8192 * L₀ * σ ^ 2)) := by
        simp [η, clippedGDStepsize, hL₁, εTilde]
      rw [hη_eq]; split_ifs with h0
      · simp [h0]
      · rcases min_cases ((16 * L₀)⁻¹) (εTilde ^ 2 / (8192 * L₀ * σ ^ 2)) with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm, inv_inv]; linarith [show 0 ≤ 8192 * L₀ * σ ^ 2 / εTilde ^ 2 by positivity]
        · rw [hm, inv_div]; linarith
    have hεT_sq : (εTilde ^ 2)⁻¹ ≤ (ε ^ 2)⁻¹ + L₁ ^ 2 / L₀ ^ 2 := by
      rcases min_cases ε (L₀ / L₁) with ⟨hm, _⟩ | ⟨hm, _⟩
      · change (min ε (L₀ / L₁) ^ 2)⁻¹ ≤ _
        rw [hm]; linarith [show 0 ≤ L₁ ^ 2 / L₀ ^ 2 by positivity]
      · change (min ε (L₀ / L₁) ^ 2)⁻¹ ≤ _; rw [hm, div_pow, inv_div]
        linarith [inv_nonneg.mpr (sq_nonneg ε)]
    have hεT_4 : L₀ / εTilde ^ 4 ≤ max (L₀ / ε ^ 4) (L₁ ^ 4 / L₀ ^ 3) := by
      rcases min_cases ε (L₀ / L₁) with ⟨hm, _⟩ | ⟨hm, _⟩
      · change L₀ / min ε (L₀ / L₁) ^ 4 ≤ _; rw [hm]; exact le_max_left _ _
      · change L₀ / min ε (L₀ / L₁) ^ 4 ≤ _; rw [hm]
        rw [show L₀ / (L₀ / L₁) ^ 4 = L₁ ^ 4 / L₀ ^ 3 by field_simp [hL₀.ne']]
        exact le_max_right _ _
    calc 16 * Δ / (η * εTilde ^ 2) = 16 * Δ * η⁻¹ * (εTilde ^ 2)⁻¹ := by ring
      _ ≤ 16 * Δ * (16 * L₀ + 8192 * L₀ * σ ^ 2 / εTilde ^ 2) * (εTilde ^ 2)⁻¹ := by gcongr
      _ = 256 * L₀ * Δ * (εTilde ^ 2)⁻¹ + 131072 * Δ * σ ^ 2 * (L₀ / εTilde ^ 4) := by ring
      _ ≤ 256 * L₀ * Δ * ((ε ^ 2)⁻¹ + L₁ ^ 2 / L₀ ^ 2) +
            131072 * Δ * σ ^ 2 * max (L₀ / ε ^ 4) (L₁ ^ 4 / L₀ ^ 3) := by gcongr
      _ ≤ 131072 * (L₀ * Δ / ε ^ 2 + L₁ ^ 2 * Δ / L₀ +
            Δ * σ ^ 2 * max (L₀ / ε ^ 4) (L₁ ^ 4 / L₀ ^ 3)) := by
          have h1 : L₀ * Δ * (L₁ ^ 2 / L₀ ^ 2) = L₁ ^ 2 * Δ / L₀ := by field_simp [hL₀.ne']
          have : 0 ≤ L₀ * Δ / ε ^ 2 := by positivity
          have : 0 ≤ L₁ ^ 2 * Δ / L₀ := by positivity
          linarith [show L₀ * Δ * (ε ^ 2)⁻¹ = L₀ * Δ / ε ^ 2 by ring]
  linarith [min_le_left ε (L₀ / L₁)]

/-- Existence of an iteration `t : Fin T` achieving expected gradient norm `≤ ε + 96 * b₀` under
stochastic biased clipped gradient descent over an arbitrary probability space `(α, ρ)`. -/
theorem IsMinL0L1Smooth.exists_step_stochastic_clippedGD_convergence {T : ℕ} {α : Type*}
    [MeasurableSpace α] {ρ : Measure α} [IsProbabilityMeasure ρ] {L₀ L₁ FStar ε σ b₀ : ℝ}
    {F : H → ℝ} (hF : IsMinL0L1Smooth L₀ L₁ F) (hT : 0 < T) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁)
    (hε : 0 < ε) (hσ : 0 ≤ σ) (hb₀ : 0 ≤ b₀) (x₀ : H) (hlow : ∀ z, FStar ≤ F z)
    {e ξ : ℕ → H → α → H} (he : ∀ t x s, ‖e t x s‖ ≤ b₀) (hξ_mem : ∀ t x, MemLp (ξ t x) 2 ρ)
    (hξ_zero : ∀ t x, ∫ s, ξ t x s ∂ρ = 0) (hξ_var : ∀ t x, ∫ s, ‖ξ t x s‖ ^ 2 ∂ρ ≤ σ ^ 2)
    (hF_step0 : Integrable (fun s ↦
      F (clippedStep' (clippedGDStepsize L₀ L₁ ε σ) (clippedGDThreshold L₀ L₁ ε σ) x₀
        (gradient F x₀ + e 0 x₀ s + ξ 0 x₀ s))) ρ)
    (hF_int : ∀ t ≤ T, Integrable (fun ω ↦ F (stochasticTraj x₀
      (fun k x s ↦ clippedStep' (clippedGDStepsize L₀ L₁ ε σ) (clippedGDThreshold L₀ L₁ ε σ) x
        (gradient F x + e k x s + ξ k x s)) t ω)) (Measure.pi fun _ : Fin T ↦ ρ))
    (hg_int : ∀ t : Fin T, Integrable (fun ω ↦ ‖gradient F (stochasticTraj x₀
      (fun k x s ↦ clippedStep' (clippedGDStepsize L₀ L₁ ε σ) (clippedGDThreshold L₀ L₁ ε σ) x
        (gradient F x + e k x s + ξ k x s)) t.val ω)‖) (Measure.pi fun _ : Fin T ↦ ρ))
    (hT_bound : 131072 * (L₀ * (F x₀ - FStar) / ε ^ 2 + L₁ ^ 2 * (F x₀ - FStar) / L₀ +
      (F x₀ - FStar) * σ ^ 2 * max (L₀ / ε ^ 4) (L₁ ^ 4 / L₀ ^ 3)) ≤ (T : ℝ)) :
    ∃ t : Fin T, ∫ ω, ‖gradient F (stochasticTraj x₀
        (fun k x s ↦ clippedStep' (clippedGDStepsize L₀ L₁ ε σ) (clippedGDThreshold L₀ L₁ ε σ) x
          (gradient F x + e k x s + ξ k x s)) t.val ω)‖ ∂(Measure.pi fun _ : Fin T ↦ ρ) ≤
      ε + 96 * b₀ := by
  have havg := hF.stochastic_clippedGD_convergence hT hL₀ hL₁ hε hσ hb₀ x₀ hlow he hξ_mem
    hξ_zero hξ_var hF_step0 hF_int hg_int hT_bound
  by_contra! hgt
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT; have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  have hsum := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
    fun t _ ↦ hgt t
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have := mul_lt_mul_of_pos_left hsum (inv_pos.mpr hT_pos)
  rw [inv_mul_cancel_left₀ hT_pos.ne'] at this; linarith

/-- **Unified `(L₀, L₁)`-smooth stochastic convergence** over an arbitrary probability space
`(α, ρ)` across all `0 ≤ L₁` (including `L₁ = 0`). -/
theorem IsMinL0L1Smooth.stochastic_adaptiveClippedGD_convergence {T : ℕ} {α : Type*}
    [MeasurableSpace α] {ρ : Measure α} [IsProbabilityMeasure ρ] {L₀ L₁ FStar ε σ b₀ : ℝ}
    {F : H → ℝ} (hF : IsMinL0L1Smooth L₀ L₁ F) (hT : 0 < T) (hL₀ : 0 < L₀) (hε : 0 < ε)
    (hσ : 0 ≤ σ) (hb₀ : 0 ≤ b₀) (x₀ : H) (hlow : ∀ z, FStar ≤ F z) {e ξ : ℕ → H → α → H}
    (he : ∀ t x s, ‖e t x s‖ ≤ b₀) (hξ_mem : ∀ t x, MemLp (ξ t x) 2 ρ)
    (hξ_zero : ∀ t x, ∫ s, ξ t x s ∂ρ = 0) (hξ_var : ∀ t x, ∫ s, ‖ξ t x s‖ ^ 2 ∂ρ ≤ σ ^ 2)
    (hF_step0 : Integrable (fun s ↦
      F (adaptiveClippedGDStep L₀ L₁ ε σ x₀ (gradient F x₀ + e 0 x₀ s + ξ 0 x₀ s))) ρ)
    (hF_int : ∀ t ≤ T, Integrable (fun ω ↦ F (stochasticTraj x₀
      (fun k x s ↦ adaptiveClippedGDStep L₀ L₁ ε σ x (gradient F x + e k x s + ξ k x s)) t ω))
      (Measure.pi fun _ : Fin T ↦ ρ))
    (hg_int : ∀ t : Fin T, Integrable (fun ω ↦ ‖gradient F (stochasticTraj x₀
      (fun k x s ↦ adaptiveClippedGDStep L₀ L₁ ε σ x (gradient F x + e k x s + ξ k x s)) t.val ω)‖)
      (Measure.pi fun _ : Fin T ↦ ρ))
    (hT_bound : 131072 * (L₀ * (F x₀ - FStar) / ε ^ 2 +
      L₁ ^ 2 * (F x₀ - FStar) / L₀ +
      (F x₀ - FStar) * σ ^ 2 * max (L₀ / ε ^ 4) (L₁ ^ 4 / L₀ ^ 3)) ≤ (T : ℝ)) :
    (T : ℝ)⁻¹ * ∑ t : Fin T, ∫ ω, ‖gradient F (stochasticTraj x₀
        (fun k x s ↦ adaptiveClippedGDStep L₀ L₁ ε σ x
          (gradient F x + e k x s + ξ k x s)) t.val ω)‖ ∂(Measure.pi fun _ : Fin T ↦ ρ) ≤
      ε + 96 * b₀ := by
  rcases lt_or_eq_of_le (isMinL0L1Smooth_iff.mp hF).2.1 with hL₁ | hL₁₀
  · simpa [adaptiveClippedGDStep, hL₁] using
      hF.stochastic_clippedGD_convergence hT hL₀ hL₁ hε hσ hb₀ x₀ hlow he hξ_mem hξ_zero
        hξ_var (by simpa [adaptiveClippedGDStep, hL₁] using hF_step0)
        (by simpa [adaptiveClippedGDStep, hL₁] using hF_int)
        (by simpa [adaptiveClippedGDStep, hL₁] using hg_int) hT_bound
  · subst hL₁₀
    have hLip : TauCeti.HasLipschitzGrad L₀ F (gradient F) :=
      hasLipschitzGrad_iff_isMinL0L1Smooth_zero.mpr hF
    have hΔ : 0 ≤ F x₀ - FStar := sub_nonneg.mpr (hlow x₀)
    have hT_sgd : 64 * (L₀ * (F x₀ - FStar) / ε ^ 2 +
        L₀ * (F x₀ - FStar) * σ ^ 2 / ε ^ 4) ≤ (T : ℝ) := by
      refine le_trans ?_ hT_bound
      have h1 : 0 ≤ L₀ * (F x₀ - FStar) / ε ^ 2 := by positivity
      have h2 : 0 ≤ L₀ * (F x₀ - FStar) * σ ^ 2 / ε ^ 4 := by positivity
      have h3 : L₀ * (F x₀ - FStar) * σ ^ 2 / ε ^ 4 ≤
          (F x₀ - FStar) * σ ^ 2 * max (L₀ / ε ^ 4) (0 ^ 4 / L₀ ^ 3) := by
        rw [show L₀ * (F x₀ - FStar) * σ ^ 2 / ε ^ 4 =
          (F x₀ - FStar) * σ ^ 2 * (L₀ / ε ^ 4) by ring]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      linarith [show 0 ^ 2 * (F x₀ - FStar) / L₀ = 0 by ring]
    have hstep_eq : (fun k x (s : α) ↦ adaptiveClippedGDStep L₀ 0 ε σ x
        (gradient F x + e k x s + ξ k x s)) =
        fun k x s ↦ sgdStep (sgdStepsize L₀ ε σ) x (gradient F x + e k x s + ξ k x s) := by
      funext k x s; simp [adaptiveClippedGDStep]
    have hsgd := stochastic_sgd_convergence hLip hT hL₀ hε hσ hb₀ x₀ hlow he hξ_mem hξ_zero
      hξ_var (hstep_eq ▸ hF_int) (hstep_eq ▸ hg_int) hT_sgd
    rw [hstep_eq]; linarith

/-- Existence of an iteration `t : Fin T` achieving expected gradient norm `≤ ε + 96 * b₀` under
regime-unified `adaptiveClippedGDStep` over an arbitrary probability space `(α, ρ)` across all
`0 ≤ L₁`. -/
theorem IsMinL0L1Smooth.exists_step_stochastic_adaptiveClippedGD_convergence {T : ℕ} {α : Type*}
    [MeasurableSpace α] {ρ : Measure α} [IsProbabilityMeasure ρ] {L₀ L₁ FStar ε σ b₀ : ℝ}
    {F : H → ℝ} (hF : IsMinL0L1Smooth L₀ L₁ F) (hT : 0 < T) (hL₀ : 0 < L₀) (hε : 0 < ε)
    (hσ : 0 ≤ σ) (hb₀ : 0 ≤ b₀) (x₀ : H) (hlow : ∀ z, FStar ≤ F z) {e ξ : ℕ → H → α → H}
    (he : ∀ t x s, ‖e t x s‖ ≤ b₀) (hξ_mem : ∀ t x, MemLp (ξ t x) 2 ρ)
    (hξ_zero : ∀ t x, ∫ s, ξ t x s ∂ρ = 0) (hξ_var : ∀ t x, ∫ s, ‖ξ t x s‖ ^ 2 ∂ρ ≤ σ ^ 2)
    (hF_step0 : Integrable (fun s ↦
      F (adaptiveClippedGDStep L₀ L₁ ε σ x₀ (gradient F x₀ + e 0 x₀ s + ξ 0 x₀ s))) ρ)
    (hF_int : ∀ t ≤ T, Integrable (fun ω ↦ F (stochasticTraj x₀
      (fun k x s ↦ adaptiveClippedGDStep L₀ L₁ ε σ x (gradient F x + e k x s + ξ k x s)) t ω))
      (Measure.pi fun _ : Fin T ↦ ρ))
    (hg_int : ∀ t : Fin T, Integrable (fun ω ↦ ‖gradient F (stochasticTraj x₀
      (fun k x s ↦ adaptiveClippedGDStep L₀ L₁ ε σ x (gradient F x + e k x s + ξ k x s)) t.val ω)‖)
      (Measure.pi fun _ : Fin T ↦ ρ))
    (hT_bound : 131072 * (L₀ * (F x₀ - FStar) / ε ^ 2 + L₁ ^ 2 * (F x₀ - FStar) / L₀ +
      (F x₀ - FStar) * σ ^ 2 * max (L₀ / ε ^ 4) (L₁ ^ 4 / L₀ ^ 3)) ≤ (T : ℝ)) :
    ∃ t : Fin T, ∫ ω, ‖gradient F (stochasticTraj x₀
        (fun k x s ↦ adaptiveClippedGDStep L₀ L₁ ε σ x
          (gradient F x + e k x s + ξ k x s)) t.val ω)‖ ∂(Measure.pi fun _ : Fin T ↦ ρ) ≤
      ε + 96 * b₀ := by
  have havg :=
    hF.stochastic_adaptiveClippedGD_convergence hT hL₀ hε hσ hb₀ x₀ hlow he hξ_mem hξ_zero
      hξ_var hF_step0 hF_int hg_int hT_bound
  by_contra! hgt
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT; have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  have hsum := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
    fun t _ ↦ hgt t
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have := mul_lt_mul_of_pos_left hsum (inv_pos.mpr hT_pos)
  rw [inv_mul_cancel_left₀ hT_pos.ne'] at this; linarith

end Convergence

section Witnesses

/-- **Strict descent witness:** on `F(x) = (L / 2) * ‖x‖ ^ 2` with `0 < L`, both
`adaptiveModulusStep` and `clippedStep` (for `0 < η < 2 / L`, `0 < M`) decrease `F` at `x ≠ 0`. -/
theorem clippedStep_quadHalfNormSq_lt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L L₁ η M : ℝ} (hL : 0 < L) (hL₁ : 0 ≤ L₁)
    (hη0 : 0 < η) (hη : η < 2 / L) (hM : 0 < M) {x : H} (hx : x ≠ 0) :
    let F : H → ℝ := fun z ↦ L / 2 * ‖z‖ ^ 2
    F (adaptiveModulusStep (fun z ↦ L + L₁ * ‖gradient F z‖) F x) < F x ∧
      F (clippedStep' η M x (gradient F x)) < F x := by
  intro F; obtain ⟨hgeq, _, _⟩ := isMinL0L1Smooth_quadHalfNormSq (H := H) hL.le hL₁
  have _hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hgpos : 0 < ‖gradient F x‖ := by
    rw [hgeq x, norm_smul, Real.norm_of_nonneg hL.le]; positivity
  refine ⟨adaptiveModulusStep_quadHalfNormSq_lt hL hL₁ hx, ?_⟩
  set γ := if ‖gradient F x‖ ≤ M then η else η * M / ‖gradient F x‖
  have hγpos : 0 < γ := by dsimp [γ]; split_ifs; exacts [hη0, by positivity]
  have hγle : γ ≤ η := by
    dsimp [γ]; split_ifs; exacts [le_rfl, by rw [div_le_iff₀ hgpos]; nlinarith]
  have hstep : clippedStep' η M x (gradient F x) = (1 - γ * L) • x := by
    dsimp [γ]; rw [clippedStep_def, hgeq x]; split_ifs <;> rw [smul_smul, sub_smul, one_smul]
  have hsq_lt : (1 - γ * L) ^ 2 < 1 := by
    have hγL : 0 < γ * L := mul_pos hγpos hL
    have hγL2 : γ * L < 2 := by
      have := mul_lt_mul_of_pos_right (lt_of_le_of_lt hγle hη) hL
      rwa [div_mul_cancel₀ _ hL.ne'] at this
    nlinarith
  have hF_eq : F (clippedStep' η M x (gradient F x)) = (1 - γ * L) ^ 2 * F x := by
    dsimp [F]; rw [hstep, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  rw [hF_eq]; nlinarith [show 0 < F x by dsimp [F]; positivity]

end Witnesses

end Optimization
