/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.SymmetricSmoothness
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Biased Stochastic Gradient Descent on Smooth Hilbert Objectives

Coordinate-free theory of discrete-time product-space stochastic optimization trajectories,
Fubini telescoping expectation inequalities, and convergence of biased stochastic gradient descent
(SGD) under canonical `TauCeti.HasLipschitzGrad` smoothness on complete real Hilbert spaces,
formalized under standard Lean axioms.

## Main definitions

* `PaperLib.Optimization.stochasticTraj`: discrete-time stochastic trajectory driven by `T`
  independent random draws `ω : Fin T → α`, holding constant for `t ≥ T`.
* `PaperLib.Optimization.sgdStep`: unclipped first-order gradient step `x - η • g`.
* `PaperLib.Optimization.sgdStepsize`: variance-adaptive step-size schedule for biased SGD under
  `L`-Lipschitz-gradient smoothness.

## Main results

* `PaperLib.Optimization.stochasticTraj_zero`,
  `PaperLib.Optimization.stochasticTraj_succ_of_lt`,
  `PaperLib.Optimization.stochasticTraj_succ_of_ge`,
  `PaperLib.Optimization.stochasticTraj_average_bound`: trajectory recurrence laws and
  product-measure Fubini telescoping expectation bound under a one-step Lyapunov drift condition.
* `PaperLib.Optimization.sgdStep_sub_self`, `PaperLib.Optimization.sgdStepsize_zero`,
  `PaperLib.Optimization.sgdStepsize_pos`,
  `PaperLib.Optimization.sgdStepsize_le_inv_eight_mul`,
  `PaperLib.Optimization.mul_sgdStepsize_le_one_eighth`,
  `PaperLib.Optimization.mul_sgdStepsize_mul_sq_le`,
  `PaperLib.Optimization.inv_sgdStepsize_le`: semantic bounds and algebraic identities for the
  unclipped step and variance-adaptive stepsize schedule.
* `PaperLib.Optimization.exists_grad_le_of_sgdStep_biased`: deterministic biased gradient descent
  iteration complexity under `TauCeti.HasLipschitzGrad`.
* `PaperLib.Optimization.sgdStep_one_step_expectation`,
  `PaperLib.Optimization.stochastic_sgd_convergence`,
  `PaperLib.Optimization.exists_step_stochastic_sgd_convergence`: one-step conditional expectation
  descent and finite-horizon average/minimum expected gradient-norm convergence for biased SGD.
* `PaperLib.Optimization.sgdStep_quadHalfNormSq_gt_of_two_div_lt`: quadratic step-size
  instability sharpness witness beyond `2 / L` versus strict descent of adaptive-modulus steps.

## References

* A. Nemirovski, A. Juditsky, G. Lan, and A. Shapiro, *Robust Stochastic Approximation Approach to
  Stochastic Programming*, SIAM Journal on Optimization **19** (2009), no. 4, 1574–1609,
  `doi:10.1137/070704277`.
* H. Robbins and S. Monro, *A Stochastic Approximation Method*, The Annals of Mathematical
  Statistics **22** (1951), no. 3, 400–407, `doi:10.1214/aoms/1177729586`.
* Y. E. Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Springer, 2014.

## Tags

stochastic gradient descent, biased oracle, L-smoothness, Fubini telescoping, Hilbert space
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Gradient RealInnerProductSpace

namespace PaperLib.Optimization

open _root_.Optimization (adaptiveModulusStep isMinL0L1Smooth_quadHalfNormSq
  adaptiveModulusStep_quadHalfNormSq_lt)

/-! ### Discrete-time stochastic trajectories and Fubini telescoping -/

section StochasticTraj

/-- **Discrete-time stochastic trajectory** driven by `T` independent random draws
`ω : Fin T → α`, holding constant for `t ≥ T`. -/
def stochasticTraj {T : ℕ} {α H : Type*} (x₀ : H) (step : ℕ → H → α → H) : ℕ → (Fin T → α) → H
  | 0, _ => x₀
  | t + 1, ω =>
    if ht : t < T then step t (stochasticTraj x₀ step t ω) (ω ⟨t, ht⟩)
    else stochasticTraj x₀ step t ω

/-- Initial value of `stochasticTraj` at time `0`. -/
@[simp, grind =] theorem stochasticTraj_zero {T : ℕ} {α H : Type*} (x₀ : H)
    (step : ℕ → H → α → H) (ω : Fin T → α) : stochasticTraj x₀ step 0 ω = x₀ := by rfl

/-- One-step recursion of `stochasticTraj` for `t < T`. -/
@[simp] theorem stochasticTraj_succ_of_lt {T : ℕ} {α H : Type*} (x₀ : H) (step : ℕ → H → α → H)
    {t : ℕ} (ht : t < T) (ω : Fin T → α) :
    stochasticTraj x₀ step (t + 1) ω = step t (stochasticTraj x₀ step t ω) (ω ⟨t, ht⟩) := by
  simp [stochasticTraj, ht]

/-- Stationarity of `stochasticTraj` once the horizon `T ≤ t` is reached. -/
theorem stochasticTraj_succ_of_ge {T : ℕ} {α H : Type*} (x₀ : H) (step : ℕ → H → α → H)
    {t : ℕ} (ht : T ≤ t) (ω : Fin T → α) :
    stochasticTraj x₀ step (t + 1) ω = stochasticTraj x₀ step t ω := by
  simp [stochasticTraj, not_lt.mpr ht]

private theorem stochasticTraj_congr {T : ℕ} {α H : Type*} (x₀ : H) (step : ℕ → H → α → H) :
    ∀ (t : ℕ) {ω₁ ω₂ : Fin T → α}, (∀ j : Fin T, j.val < t → ω₁ j = ω₂ j) →
      stochasticTraj x₀ step t ω₁ = stochasticTraj x₀ step t ω₂
  | 0, _, _, _ => rfl
  | t + 1, _, _, h => by
    by_cases ht : t < T
    · rw [stochasticTraj_succ_of_lt x₀ step ht, stochasticTraj_succ_of_lt x₀ step ht,
        stochasticTraj_congr x₀ step t (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)),
        h ⟨t, ht⟩ (Nat.lt_succ_self t)]
    · rw [stochasticTraj_succ_of_ge x₀ step (not_lt.mp ht),
        stochasticTraj_succ_of_ge x₀ step (not_lt.mp ht)]
      exact stochasticTraj_congr x₀ step t (fun j hj ↦ h j (Nat.lt_succ_of_lt hj))

private theorem stochasticTraj_succ_update_self {T : ℕ} {α H : Type*} (x₀ : H)
    (step : ℕ → H → α → H) (i : Fin T) (ω : Fin T → α) (s : α) :
    stochasticTraj x₀ step (i.val + 1) (Function.update ω i s) =
      step i.val (stochasticTraj x₀ step i.val ω) s := by
  classical
  rw [stochasticTraj_succ_of_lt x₀ step i.isLt, stochasticTraj_congr x₀ step i.val fun _ hj ↦
    Function.update_of_ne (Fin.ne_of_val_ne (Nat.ne_of_lt hj)) _ _]
  simp only [Function.update_self]

/-- **Fubini telescoping expectation bound** for `stochasticTraj` under a one-step Lyapunov
drift condition `ψ x ≤ W * (F x - ∫ s, F (step t x s) ∂ρ) + R`. -/
theorem stochasticTraj_average_bound {T : ℕ} {α H : Type*} [MeasurableSpace α]
    {ρ : Measure α} [IsProbabilityMeasure ρ] (hT : 0 < T) (x₀ : H) (step : ℕ → H → α → H)
    {F ψ : H → ℝ} {FStar W R : ℝ} (hW : 0 < W) (hlow : ∀ z, FStar ≤ F z)
    (hF_int : ∀ t ≤ T,
      Integrable (fun ω ↦ F (stochasticTraj x₀ step t ω)) (Measure.pi fun _ : Fin T ↦ ρ))
    (hψ_int : ∀ t : Fin T,
      Integrable (fun ω ↦ ψ (stochasticTraj x₀ step t.val ω)) (Measure.pi fun _ : Fin T ↦ ρ))
    (hone : ∀ (t : Fin T) (x : H), Integrable (fun s ↦ F (step t.val x s)) ρ →
      ψ x ≤ W * (F x - ∫ s, F (step t.val x s) ∂ρ) + R) :
    (T : ℝ)⁻¹ * ∑ t : Fin T,
        ∫ ω, ψ (stochasticTraj x₀ step t.val ω) ∂(Measure.pi fun _ : Fin T ↦ ρ) ≤
      W * (F x₀ - FStar) / (T : ℝ) + R := by
  classical
  set μT : Measure (Fin T → α) := Measure.pi fun _ : Fin T ↦ ρ
  -- Step 1: establish the unconditional one-step expectation inequality via Fubini on `μT × ρ`.
  have hstep : ∀ i : Fin T, ∫ ω, ψ (stochasticTraj x₀ step i.val ω) ∂μT ≤
      W * (∫ ω, F (stochasticTraj x₀ step i.val ω) ∂μT -
        ∫ ω, F (stochasticTraj x₀ step (i.val + 1) ω) ∂μT) + R := fun i ↦ by
    let upd : (Fin T → α) × α → (Fin T → α) := fun q ↦ Function.update q.1 i q.2
    have hmp : MeasurePreserving upd (μT.prod ρ) μT :=
      TauCeti.measurePreserving_update_prod_pi (fun _ : Fin T ↦ ρ) i
    let G : (Fin T → α) → ℝ := fun ω ↦ F (stochasticTraj x₀ step (i.val + 1) ω)
    have hG_map : Integrable G ((μT.prod ρ).map upd) :=
      hmp.map_eq.symm ▸ hF_int (i.val + 1) (Nat.succ_le_of_lt i.isLt)
    have hG_prod : Integrable (G ∘ upd) (μT.prod ρ) :=
      (integrable_map_measure hG_map.aestronglyMeasurable hmp.measurable.aemeasurable).mp hG_map
    have hcomp_eq : (G ∘ upd) = fun q : (Fin T → α) × α ↦
        F (step i.val (stochasticTraj x₀ step i.val q.1) q.2) :=
      funext fun q ↦ congrArg F (stochasticTraj_succ_update_self x₀ step i q.1 q.2)
    rw [hcomp_eq] at hG_prod
    have hFub : ∫ ω, F (stochasticTraj x₀ step (i.val + 1) ω) ∂μT =
        ∫ ω, (∫ s, F (step i.val (stochasticTraj x₀ step i.val ω) s) ∂ρ) ∂μT := by
      have h1 : ∫ ω, G ω ∂μT = ∫ q, (G ∘ upd) q ∂(μT.prod ρ) := by
        conv_lhs => rw [← hmp.map_eq]
        exact integral_map hmp.measurable.aemeasurable hG_map.aestronglyMeasurable
      rw [h1, hcomp_eq, integral_prod _ hG_prod]
    let f₀ : (Fin T → α) → ℝ := fun ω ↦ F (stochasticTraj x₀ step i.val ω)
    let f₁ : (Fin T → α) → ℝ := fun ω ↦ ∫ s, F (step i.val (stochasticTraj x₀ step i.val ω) s) ∂ρ
    have hf₀ : Integrable f₀ μT := hF_int i.val i.isLt.le
    have hf₁ : Integrable f₁ μT := hG_prod.integral_prod_left
    have hsub_int : Integrable (fun ω ↦ W * (f₀ ω - f₁ ω)) μT := (hf₀.sub hf₁).const_mul W
    have hae : ∀ᵐ ω ∂μT, ψ (stochasticTraj x₀ step i.val ω) ≤ W * (f₀ ω - f₁ ω) + R := by
      filter_upwards [hG_prod.prod_right_ae] with ω hω
      exact hone i (stochasticTraj x₀ step i.val ω) hω
    calc ∫ ω, ψ (stochasticTraj x₀ step i.val ω) ∂μT
        ≤ ∫ ω, (W * (f₀ ω - f₁ ω) + R) ∂μT :=
          integral_mono_ae (hψ_int i) (hsub_int.add (integrable_const R)) hae
      _ = W * ((∫ ω, f₀ ω ∂μT) - ∫ ω, f₁ ω ∂μT) + R := by
          rw [integral_add hsub_int (integrable_const R), integral_const_mul]
          rw [integral_sub hf₀ hf₁, integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ = W * (∫ ω, F (stochasticTraj x₀ step i.val ω) ∂μT -
            ∫ ω, F (stochasticTraj x₀ step (i.val + 1) ω) ∂μT) + R := by rw [hFub]
  -- Step 2: telescope the one-step bounds over `i : Fin T` and apply the lower bound `FStar`.
  have hsum : ∑ i : Fin T, ∫ ω, ψ (stochasticTraj x₀ step i.val ω) ∂μT ≤
      W * (F x₀ - FStar) + (T : ℝ) * R := by
    calc ∑ i : Fin T, ∫ ω, ψ (stochasticTraj x₀ step i.val ω) ∂μT
        ≤ ∑ i : Fin T, (W * (∫ ω, F (stochasticTraj x₀ step i.val ω) ∂μT -
            ∫ ω, F (stochasticTraj x₀ step (i.val + 1) ω) ∂μT) + R) :=
          Finset.sum_le_sum fun i _ ↦ hstep i
      _ = W * (∫ ω, F (stochasticTraj x₀ step 0 ω) ∂μT -
            ∫ ω, F (stochasticTraj x₀ step T ω) ∂μT) + (T : ℝ) * R := by
          rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun k ↦
            W * (∫ ω, F (stochasticTraj x₀ step k ω) ∂μT -
              ∫ ω, F (stochasticTraj x₀ step (k + 1) ω) ∂μT)) T, ← Finset.mul_sum,
            Finset.sum_range_sub' (fun k ↦ ∫ ω, F (stochasticTraj x₀ step k ω) ∂μT) T]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ W * (F x₀ - FStar) + (T : ℝ) * R := by
          have h0 : ∫ ω, F (stochasticTraj x₀ step 0 ω) ∂μT = F x₀ := by simp
          have hlowT : FStar ≤ ∫ ω, F (stochasticTraj x₀ step T ω) ∂μT := by
            simpa using integral_mono (integrable_const FStar) (hF_int T le_rfl) fun ω ↦
              hlow (stochasticTraj x₀ step T ω)
          nlinarith
  -- Step 3: divide by `T > 0`.
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  calc (T : ℝ)⁻¹ * ∑ i : Fin T, ∫ ω, ψ (stochasticTraj x₀ step i.val ω) ∂μT
      ≤ (T : ℝ)⁻¹ * (W * (F x₀ - FStar) + (T : ℝ) * R) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hTpos.le)
    _ = W * (F x₀ - FStar) / (T : ℝ) + R := by field_simp [hTpos.ne']

end StochasticTraj

/-! ### Unclipped SGD step and variance-adaptive stepsize schedule -/

section SGDStep

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- **Unclipped first-order stochastic gradient step** `x - η • g`. -/
def sgdStep (η : ℝ) (x g : H) : H := x - η • g

/-- Definitional unfolding of `sgdStep`. -/
theorem sgdStep_def (η : ℝ) (x g : H) : sgdStep η x g = x - η • g := by rfl

/-- Evaluation formula for `sgdStep`. -/
theorem sgdStep_apply (η : ℝ) (x g : H) : sgdStep η x g = x - η • g := by rfl

/-- Displacement identity `sgdStep η x g - x = -(η • g)`. -/
theorem sgdStep_sub_self (η : ℝ) (x g : H) : sgdStep η x g - x = -(η • g) := by
  rw [sgdStep_def]; abel

/-- Step-size schedule for biased stochastic gradient descent under `L`-smoothness. -/
noncomputable def sgdStepsize (L ε σ : ℝ) : ℝ :=
  if σ = 0 then (8 * L)⁻¹ else min ((8 * L)⁻¹) (ε ^ 2 / (16 * L * σ ^ 2))

/-- Definitional unfolding of `sgdStepsize`. -/
theorem sgdStepsize_def (L ε σ : ℝ) :
    sgdStepsize L ε σ =
      if σ = 0 then (8 * L)⁻¹ else min ((8 * L)⁻¹) (ε ^ 2 / (16 * L * σ ^ 2)) := by rfl

/-- In the noiseless regime `σ = 0`, `sgdStepsize L ε 0` equals `(8 * L)⁻¹`. -/
@[simp] theorem sgdStepsize_zero (L ε : ℝ) : sgdStepsize L ε 0 = (8 * L)⁻¹ := by
  simp only [sgdStepsize_def, ↓reduceIte]

/-- Positivity of `sgdStepsize L ε σ` for `0 < L`, `0 < ε`, and `0 ≤ σ`. -/
theorem sgdStepsize_pos {L ε σ : ℝ} (hL : 0 < L) (hε : 0 < ε) (hσ : 0 ≤ σ) :
    0 < sgdStepsize L ε σ := by
  rw [sgdStepsize_def]; split_ifs with h0
  · positivity
  · have : 0 < σ := lt_of_le_of_ne hσ (Ne.symm h0); positivity

/-- Upper bound `sgdStepsize L ε σ ≤ (8 * L)⁻¹`. -/
theorem sgdStepsize_le_inv_eight_mul (L ε σ : ℝ) : sgdStepsize L ε σ ≤ (8 * L)⁻¹ := by
  rw [sgdStepsize_def]; split_ifs; exacts [le_rfl, min_le_left _ _]

/-- Dimensionless step-size cap `L * sgdStepsize L ε σ ≤ 1 / 8` for `0 < L`. -/
theorem mul_sgdStepsize_le_one_eighth {L ε σ : ℝ} (hL : 0 < L) :
    L * sgdStepsize L ε σ ≤ 1 / 8 := by
  have hEq : L * (8 * L)⁻¹ = 1 / 8 := by field_simp [hL.ne']
  linarith [mul_le_mul_of_nonneg_left (sgdStepsize_le_inv_eight_mul L ε σ) hL.le]

/-- Variance-control cap `16 * L * sgdStepsize L ε σ * σ ^ 2 ≤ ε ^ 2` for `0 < L`, `0 ≤ σ`. -/
theorem mul_sgdStepsize_mul_sq_le {L ε σ : ℝ} (hL : 0 < L) (hσ : 0 ≤ σ) :
    16 * L * sgdStepsize L ε σ * σ ^ 2 ≤ ε ^ 2 := by
  rw [sgdStepsize_def]; split_ifs with h0
  · rw [h0]; norm_num; positivity
  · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm h0)
    calc 16 * L * min ((8 * L)⁻¹) (ε ^ 2 / (16 * L * σ ^ 2)) * σ ^ 2
        ≤ 16 * L * (ε ^ 2 / (16 * L * σ ^ 2)) * σ ^ 2 := by gcongr; exact min_le_right _ _
      _ = ε ^ 2 := by field_simp [hL.ne', hσ_pos.ne']

/-- Inverse step-size upper bound `(sgdStepsize L ε σ)⁻¹ ≤ 8 * L + 16 * L * σ ^ 2 / ε ^ 2`. -/
theorem inv_sgdStepsize_le {L ε σ : ℝ} (hL : 0 < L) (hε : 0 < ε) (hσ : 0 ≤ σ) :
    (sgdStepsize L ε σ)⁻¹ ≤ 8 * L + 16 * L * σ ^ 2 / ε ^ 2 := by
  rw [sgdStepsize_def]; split_ifs with h0
  · simp [h0]
  · rcases min_cases ((8 * L)⁻¹) (ε ^ 2 / (16 * L * σ ^ 2)) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm, inv_inv]; linarith [show 0 ≤ 16 * L * σ ^ 2 / ε ^ 2 by positivity]
    · rw [hm, inv_div]; linarith

end SGDStep

/-! ### Deterministic and stochastic convergence under `L`-smoothness -/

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

private theorem sgdStep_quad_descent {L η b₀ : ℝ} {F : H → ℝ}
    (hF : TauCeti.HasLipschitzGrad L F (gradient F)) (hL : 0 ≤ L) (hη : 0 ≤ η)
    (hLη : L * η ≤ 1 / 8) (x : H) {e : H} (ξ : H) (he : ‖e‖ ≤ b₀) :
    F (sgdStep η x (gradient F x + e + ξ)) - F x ≤
      -(1 / 2) * η * ‖gradient F x‖ ^ 2 - η * ⟪gradient F x, ξ⟫ +
        5 / 4 * η * b₀ ^ 2 + L * η ^ 2 * ‖ξ‖ ^ 2 := by
  set g := gradient F x
  have hquad := hF.apply_le_add_inner_add_div_norm_sq x (sgdStep η x (g + e + ξ))
  rw [sgdStep_sub_self, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
    Real.norm_of_nonneg hη] at hquad
  have huq := unclipped_quad_bound hL hη hLη g ξ he
  linarith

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

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem le_half_add_sq_div_two {a β : ℝ} (hβ : 0 < β) :
    a ≤ β / 2 + a ^ 2 / (2 * β) := by
  rw [← sub_nonneg, show β / 2 + a ^ 2 / (2 * β) - a = (a - β) ^ 2 / (2 * β) by
    field_simp [hβ.ne']; ring]; positivity

/-- **Deterministic biased gradient descent complexity** under `TauCeti.HasLipschitzGrad`. -/
theorem exists_grad_le_of_sgdStep_biased {L FStar ε b₀ : ℝ} {F : H → ℝ}
    (hF : TauCeti.HasLipschitzGrad L F (gradient F)) (hL : 0 < L) (hε : 0 < ε) (hb₀ : 0 ≤ b₀)
    {x gHat : ℕ → H} (hx : ∀ t, x (t + 1) = sgdStep (8 * L)⁻¹ (x t) (gHat t))
    (hbias : ∀ t, ‖gHat t - gradient F (x t)‖ ≤ b₀) (hlow : ∀ z, FStar ≤ F z) {K : ℕ}
    (hK : 32 * L * (F (x 0) - FStar) / ε ^ 2 < (K : ℝ)) :
    ∃ t < K, ‖gradient F (x t)‖ ≤ ε + 3 * b₀ := by
  by_contra! hgt
  set η : ℝ := (8 * L)⁻¹
  have hη : 0 < η := by positivity
  have hLη : L * η ≤ 1 / 8 := by
    have : L * η = 1 / 8 := by dsimp [η]; field_simp [hL.ne']
    linarith
  -- Step 1: every iterate with `‖∇ F (x t)‖ > ε + 3 b₀` decreases `F` by at least `ε² / (32 L)`.
  have hstep : ∀ t ∈ Finset.range K, ε ^ 2 / (32 * L) ≤ F (x t) - F (x (t + 1)) := fun t ht ↦ by
    have hlarge : ε + 3 * b₀ < ‖gradient F (x t)‖ := hgt t (Finset.mem_range.mp ht)
    have hdesc := sgdStep_quad_descent hF hL.le hη.le hLη (x t) 0 (hbias t)
    have hx_eq : sgdStep η (x t) (gradient F (x t) + (gHat t - gradient F (x t)) + 0) =
        x (t + 1) := by
      rw [hx t, add_zero, add_sub_cancel]
    rw [hx_eq, inner_zero_right, mul_zero, sub_zero, norm_zero,
      zero_pow (OfNat.ofNat_ne_zero 2), mul_zero, add_zero] at hdesc
    have hb_sq : b₀ ^ 2 ≤ ‖gradient F (x t)‖ ^ 2 / 9 := by
      have := pow_le_pow_left₀ (by positivity) (by linarith : 3 * b₀ ≤ ‖gradient F (x t)‖) 2
      linarith
    have hε_sq : ε ^ 2 ≤ ‖gradient F (x t)‖ ^ 2 := pow_le_pow_left₀ hε.le (by linarith) 2
    have hEq : 1 / 4 * η * ε ^ 2 = ε ^ 2 / (32 * L) := by
      dsimp [η]; field_simp [hL.ne']; ring
    nlinarith [mul_le_mul_of_nonneg_left hb_sq hη.le, mul_le_mul_of_nonneg_left hε_sq hη.le]
  -- Step 2: telescope over `Finset.range K` and contradict `hK`.
  have hsum : (K : ℝ) * (ε ^ 2 / (32 * L)) ≤ ∑ t ∈ Finset.range K, (F (x t) - F (x (t + 1))) := by
    simpa using Finset.sum_le_sum hstep
  rw [Finset.sum_range_sub' (fun t ↦ F (x t)) K] at hsum
  have hmul := mul_le_mul_of_nonneg_right
    (show (K : ℝ) * (ε ^ 2 / (32 * L)) ≤ F (x 0) - FStar by linarith [hlow (x K)])
    (by positivity : 0 ≤ 32 * L / ε ^ 2)
  have hEqL : (K : ℝ) * (ε ^ 2 / (32 * L)) * (32 * L / ε ^ 2) = K := by
    field_simp [hL.ne', hε.ne']
  have hEqR : (F (x 0) - FStar) * (32 * L / ε ^ 2) = 32 * L * (F (x 0) - FStar) / ε ^ 2 := by
    ring
  linarith

/-- **One-step conditional expectation decrease of biased `sgdStep`** under
`TauCeti.HasLipschitzGrad`. -/
theorem sgdStep_one_step_expectation {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} [IsProbabilityMeasure ρ] {L ε σ b₀ : ℝ} {F : H → ℝ}
    (hF : TauCeti.HasLipschitzGrad L F (gradient F)) (hL : 0 < L) (hε : 0 < ε) (hσ : 0 ≤ σ)
    (x : H) {e ξ : α → H} (he : ∀ s, ‖e s‖ ≤ b₀) (hξ : MemLp ξ 2 ρ) (hξ_zero : ∫ s, ξ s ∂ρ = 0)
    (hξ_var : ∫ s, ‖ξ s‖ ^ 2 ∂ρ ≤ σ ^ 2)
    (hF_int : Integrable (fun s ↦
      F (sgdStep (sgdStepsize L ε σ) x (gradient F x + e s + ξ s))) ρ) :
    1 / 2 * sgdStepsize L ε σ * ‖gradient F x‖ ^ 2 ≤
      F x - ∫ s, F (sgdStep (sgdStepsize L ε σ) x (gradient F x + e s + ξ s)) ∂ρ +
        5 / 4 * sgdStepsize L ε σ * b₀ ^ 2 + 1 / 16 * sgdStepsize L ε σ * ε ^ 2 := by
  set η := sgdStepsize L ε σ
  have hη_pos : 0 < η := sgdStepsize_pos hL hε hσ
  have hLη : L * η ≤ 1 / 8 := mul_sgdStepsize_le_one_eighth hL
  have hσ_b : 16 * L * η * σ ^ 2 ≤ ε ^ 2 := mul_sgdStepsize_mul_sq_le hL hσ
  set g := gradient F x
  have hint := integral_sub_le_of_linear_quad hF_int hξ hξ_zero hξ_var g (F x)
    (-(1 / 2) * η * ‖g‖ ^ 2 + 5 / 4 * η * b₀ ^ 2) η (L * η ^ 2) (by positivity) fun s ↦ by
      have hdesc := sgdStep_quad_descent hF hL.le hη_pos.le hLη x (ξ s) (he s)
      linarith
  nlinarith [mul_le_mul_of_nonneg_left hσ_b hη_pos.le]

/-- **Multi-step biased stochastic gradient descent convergence** over an arbitrary probability
space `(α, ρ)` under `TauCeti.HasLipschitzGrad`. -/
theorem stochastic_sgd_convergence {T : ℕ} {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    [IsProbabilityMeasure ρ] {L FStar ε σ b₀ : ℝ} {F : H → ℝ}
    (hF : TauCeti.HasLipschitzGrad L F (gradient F)) (hT : 0 < T) (hL : 0 < L)
    (hε : 0 < ε) (hσ : 0 ≤ σ) (hb₀ : 0 ≤ b₀) (x₀ : H) (hlow : ∀ z, FStar ≤ F z)
    {e ξ : ℕ → H → α → H} (he : ∀ t x s, ‖e t x s‖ ≤ b₀)
    (hξ_mem : ∀ t x, MemLp (ξ t x) 2 ρ)
    (hξ_zero : ∀ t x, ∫ s, ξ t x s ∂ρ = 0) (hξ_var : ∀ t x, ∫ s, ‖ξ t x s‖ ^ 2 ∂ρ ≤ σ ^ 2)
    (hF_int : ∀ t ≤ T, Integrable (fun ω ↦ F (stochasticTraj x₀
      (fun k x s ↦ sgdStep (sgdStepsize L ε σ) x (gradient F x + e k x s + ξ k x s)) t ω))
      (Measure.pi fun _ : Fin T ↦ ρ))
    (hg_int : ∀ t : Fin T, Integrable (fun ω ↦ ‖gradient F (stochasticTraj x₀
      (fun k x s ↦ sgdStep (sgdStepsize L ε σ) x (gradient F x + e k x s + ξ k x s)) t.val ω)‖)
      (Measure.pi fun _ : Fin T ↦ ρ))
    (hT_bound : 64 * (L * (F x₀ - FStar) / ε ^ 2 +
      L * (F x₀ - FStar) * σ ^ 2 / ε ^ 4) ≤ (T : ℝ)) :
    (T : ℝ)⁻¹ * ∑ t : Fin T, ∫ ω, ‖gradient F (stochasticTraj x₀
        (fun k x s ↦ sgdStep (sgdStepsize L ε σ) x
          (gradient F x + e k x s + ξ k x s)) t.val ω)‖ ∂(Measure.pi fun _ : Fin T ↦ ρ) ≤
      ε + 2 * b₀ := by
  set η := sgdStepsize L ε σ
  have hη_pos : 0 < η := sgdStepsize_pos hL hε hσ
  set γ_lin := ε / 2 + 2 * b₀; have hγ_pos : 0 < γ_lin := by positivity
  set W := (η * γ_lin)⁻¹; have hW_pos : 0 < W := by positivity
  set step : ℕ → H → α → H := fun k x s ↦ sgdStep η x (gradient F x + e k x s + ξ k x s)
  -- Step 1: linearize `‖∇ F x‖` and apply Fubini telescoping via `stochasticTraj_average_bound`.
  have havg := stochasticTraj_average_bound hT x₀ step (F := F) (ψ := fun z ↦ ‖gradient F z‖)
    (R := 1 / 2 * ε + 2 * b₀) hW_pos hlow hF_int hg_int fun t x hInt ↦ by
      have hmul := mul_le_mul_of_nonneg_left
        (sgdStep_one_step_expectation hF hL hε hσ x (he t.val x)
          (hξ_mem t.val x) (hξ_zero t.val x) (hξ_var t.val x) hInt) hW_pos.le
      have hEq1 : W * (1 / 2 * η * ‖gradient F x‖ ^ 2) = ‖gradient F x‖ ^ 2 / (2 * γ_lin) := by
        dsimp [W]; field_simp [hη_pos.ne', hγ_pos.ne']
      have hEq2 : W * (5 / 4 * η * b₀ ^ 2) ≤ 5 / 8 * b₀ := by
        rw [show W * (5 / 4 * η * b₀ ^ 2) = 5 / 4 * b₀ ^ 2 / γ_lin by
          dsimp [W]; field_simp [hη_pos.ne', hγ_pos.ne'], div_le_iff₀ hγ_pos]
        dsimp [γ_lin]; nlinarith
      have hEq3 : W * (1 / 16 * η * ε ^ 2) ≤ 1 / 8 * ε := by
        rw [show W * (1 / 16 * η * ε ^ 2) = 1 / 16 * ε ^ 2 / γ_lin by
          dsimp [W]; field_simp [hη_pos.ne', hγ_pos.ne'], div_le_iff₀ hγ_pos]
        dsimp [γ_lin]; nlinarith
      have hγ_def : γ_lin = ε / 2 + 2 * b₀ := rfl
      linarith [le_half_add_sq_div_two (a := ‖gradient F x‖) hγ_pos]
  -- Step 2: bound `W * Δ / T ≤ ε / 2` via `hT_bound` and `inv_sgdStepsize_le`.
  set Δ := F x₀ - FStar; have hΔ : 0 ≤ Δ := sub_nonneg.mpr (hlow x₀)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hW_le : W ≤ 2 / (η * ε) := by
    dsimp [W, γ_lin]
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hWΔ : W * Δ / (T : ℝ) ≤ 1 / 2 * ε := by
    calc W * Δ / (T : ℝ) ≤ (2 / (η * ε)) * Δ / (T : ℝ) := by gcongr
      _ = 2 * Δ / ((T : ℝ) * η * ε) := by ring
      _ ≤ 1 / 2 * ε := by
        rw [div_le_iff₀ (mul_pos (mul_pos hT_pos hη_pos) hε)]
        have hη_inv : η⁻¹ ≤ 8 * L + 16 * L * σ ^ 2 / ε ^ 2 := inv_sgdStepsize_le hL hε hσ
        have h4 : 4 * Δ / (η * ε ^ 2) ≤ (T : ℝ) := by
          refine le_trans ?_ hT_bound
          calc 4 * Δ / (η * ε ^ 2) = 4 * Δ * η⁻¹ * (ε ^ 2)⁻¹ := by ring
            _ ≤ 4 * Δ * (8 * L + 16 * L * σ ^ 2 / ε ^ 2) * (ε ^ 2)⁻¹ := by gcongr
            _ = 32 * (L * Δ / ε ^ 2) + 64 * (L * Δ * σ ^ 2 / ε ^ 4) := by ring
            _ ≤ 64 * (L * Δ / ε ^ 2 + L * Δ * σ ^ 2 / ε ^ 4) := by
                linarith [show 0 ≤ L * Δ / ε ^ 2 by positivity]
        calc 2 * Δ = (4 * Δ / (η * ε ^ 2)) * (1 / 2 * η * ε ^ 2) := by
              field_simp [hη_pos.ne', hε.ne']; ring
          _ ≤ (T : ℝ) * (1 / 2 * η * ε ^ 2) := mul_le_mul_of_nonneg_right h4 (by positivity)
          _ = 1 / 2 * ε * ((T : ℝ) * η * ε) := by ring
  linarith

/-- Existence of an iteration `t : Fin T` achieving expected gradient norm `≤ ε + 2 * b₀` under
biased stochastic gradient descent over an arbitrary probability space `(α, ρ)`. -/
theorem exists_step_stochastic_sgd_convergence {T : ℕ} {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} [IsProbabilityMeasure ρ] {L FStar ε σ b₀ : ℝ} {F : H → ℝ}
    (hF : TauCeti.HasLipschitzGrad L F (gradient F)) (hT : 0 < T) (hL : 0 < L)
    (hε : 0 < ε) (hσ : 0 ≤ σ) (hb₀ : 0 ≤ b₀) (x₀ : H) (hlow : ∀ z, FStar ≤ F z)
    {e ξ : ℕ → H → α → H} (he : ∀ t x s, ‖e t x s‖ ≤ b₀)
    (hξ_mem : ∀ t x, MemLp (ξ t x) 2 ρ)
    (hξ_zero : ∀ t x, ∫ s, ξ t x s ∂ρ = 0) (hξ_var : ∀ t x, ∫ s, ‖ξ t x s‖ ^ 2 ∂ρ ≤ σ ^ 2)
    (hF_int : ∀ t ≤ T, Integrable (fun ω ↦ F (stochasticTraj x₀
      (fun k x s ↦ sgdStep (sgdStepsize L ε σ) x (gradient F x + e k x s + ξ k x s)) t ω))
      (Measure.pi fun _ : Fin T ↦ ρ))
    (hg_int : ∀ t : Fin T, Integrable (fun ω ↦ ‖gradient F (stochasticTraj x₀
      (fun k x s ↦ sgdStep (sgdStepsize L ε σ) x (gradient F x + e k x s + ξ k x s)) t.val ω)‖)
      (Measure.pi fun _ : Fin T ↦ ρ))
    (hT_bound : 64 * (L * (F x₀ - FStar) / ε ^ 2 +
      L * (F x₀ - FStar) * σ ^ 2 / ε ^ 4) ≤ (T : ℝ)) :
    ∃ t : Fin T, ∫ ω, ‖gradient F (stochasticTraj x₀
        (fun k x s ↦ sgdStep (sgdStepsize L ε σ) x
          (gradient F x + e k x s + ξ k x s)) t.val ω)‖ ∂(Measure.pi fun _ : Fin T ↦ ρ) ≤
      ε + 2 * b₀ := by
  have havg := stochastic_sgd_convergence hF hT hL hε hσ hb₀ x₀ hlow he hξ_mem hξ_zero hξ_var
    hF_int hg_int hT_bound
  by_contra! hgt
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT; have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  have hsum := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
    fun t _ ↦ hgt t
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have := mul_lt_mul_of_pos_left hsum (inv_pos.mpr hT_pos)
  rw [inv_mul_cancel_left₀ hT_pos.ne'] at this; linarith

end Convergence

/-! ### Quadratic step-size instability sharpness -/

section Sharpness

/-- **Step-size instability sharpness:** for `2 / L < η`, unclipped `sgdStep η` strictly increases
`F(x) = (L / 2) * ‖x‖ ^ 2` at every `x ≠ 0`, whereas `adaptiveModulusStep` decreases it. -/
theorem sgdStep_quadHalfNormSq_gt_of_two_div_lt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L L₁ η : ℝ} (hL : 0 < L) (hL₁ : 0 ≤ L₁)
    (hη : 2 / L < η) {x : H} (hx : x ≠ 0) :
    let F : H → ℝ := fun z ↦ L / 2 * ‖z‖ ^ 2
    F x < F (sgdStep η x (gradient F x)) ∧
      F (adaptiveModulusStep (fun z ↦ L + L₁ * ‖gradient F z‖) F x) < F x := by
  intro F; obtain ⟨hgeq, _, _⟩ := isMinL0L1Smooth_quadHalfNormSq (H := H) hL.le hL₁
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hstep : sgdStep η x (gradient F x) = (1 - η * L) • x := by
    rw [sgdStep_def, hgeq x, smul_smul, sub_smul, one_smul]
  have hηL : 2 < η * L := by
    have := mul_lt_mul_of_pos_right hη hL; rwa [div_mul_cancel₀ _ hL.ne'] at this
  have hF_eq : F (sgdStep η x (gradient F x)) = (1 - η * L) ^ 2 * F x := by
    dsimp [F]; rw [hstep, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  refine ⟨?_, adaptiveModulusStep_quadHalfNormSq_lt hL hL₁ hx⟩
  have hsq_gt : 1 < (1 - η * L) ^ 2 := by nlinarith
  have hFx : 0 < F x := mul_pos (half_pos hL) (sq_pos_of_pos hxpos)
  rw [hF_eq]; nlinarith

end Sharpness

end PaperLib.Optimization
