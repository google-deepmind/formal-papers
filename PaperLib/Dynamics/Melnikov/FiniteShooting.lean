/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Melnikov.SaddleDecay

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Topology.ContinuousMap.Bounded.Normed

/-!
# Bielecki-Weighted Finite-Time Shooting Along an Orbit

This module constructs and differentiates the finite-time forward trajectory family on `[0, T]`
starting from a cross-section `u_h 0 + d • n₀` at initial time `t₀` under a `C²` nonautonomous
perturbation `ε_val • g t` of a `C²` vector field `X` on a real Banach space `E`. Using a
Bielecki-weighted Banach contraction on `ℝ≥0 →ᵇ E` clamped at `T`, the contraction factor is
strictly `1 / 2` for arbitrary shooting horizons `T > 0` without sub-stepping.

## Main declarations

* `PaperLib.Dynamics.homShootCLM`: Bielecki-weighted initial-offset linear operator.
* `PaperLib.Dynamics.bieleckiIntCLM`: Bielecki-weighted Volterra integration operator
  clamped at `T`.
* `PaperLib.Dynamics.shootGraw`, `PaperLib.Dynamics.shootGDt₀`, `PaperLib.Dynamics.shootGDx`:
  finite-time shooting nonlinearity and its partial derivatives.
* `PaperLib.Dynamics.exists_bielecki_finite_shooting`: existence, `O(|d| + ε)` tube bounds, ODE on
  `[0, T]`, joint `C¹` variational estimates wrt `(t₀, d)`, and the unperturbed variational ODE.

## References

* A. Bielecki, *Une remarque sur la méthode de Banach-Caccioppoli-Tikhonov dans la théorie des
  équations différentielles ordinaires*, Bull. Acad. Polon. Sci. 4 (1956), 261–264.
* Stephen Wiggins, *Lobe Dynamics, Phase-Space Transport, and Non-Adiabatic Leakage Thresholds
  in the Nonautonomous Kerr-Cat Qubit*, arXiv:2604.24042 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Filter MeasureTheory Metric NormedSpace Set Topology
open _root_.Dynamics (norm_image_sub_fderiv_le_sq hasFDerivAt_fixedPoint_of_contracting)
open scoped NNReal BoundedContinuousFunction

namespace PaperLib.Dynamics

section BieleckiOperators

/-- Bielecki-weighted initial-offset operator `d ↦ (σ ↦ (d * exp (-lam * min σ T)) • n₀)`. -/
@[expose]
noncomputable def homShootCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T lam : ℝ) (hT : 0 ≤ T) (hlam : 0 < lam) (n₀ : E) :
    ℝ →L[ℝ] (ℝ≥0 →ᵇ E) :=
  LinearMap.mkContinuous
    { toFun := fun d ↦ BoundedContinuousFunction.ofNormedAddCommGroup
        (fun σ : ℝ≥0 ↦ (d * Real.exp (-lam * min (σ : ℝ) T)) • n₀)
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (NNReal.continuous_coe.min continuous_const)))).smul
            continuous_const)
        (|d| * ‖n₀‖)
        (fun σ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hexp1 : Real.exp (-lam * min (σ : ℝ) T) ≤ 1 :=
            Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith)
                (le_min σ.val_nonneg hT))
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1 (abs_nonneg d))
            (norm_nonneg n₀)).trans_eq (by ring))
      map_add' := fun d₁ d₂ ↦ BoundedContinuousFunction.ext fun σ ↦ by
        change ((d₁ + d₂) * Real.exp (-lam * min (σ : ℝ) T)) • n₀ =
          (d₁ * Real.exp (-lam * min (σ : ℝ) T)) • n₀ +
            (d₂ * Real.exp (-lam * min (σ : ℝ) T)) • n₀
        rw [add_mul, add_smul]
      map_smul' := fun c d ↦ BoundedContinuousFunction.ext fun σ ↦ by
        change ((c * d) * Real.exp (-lam * min (σ : ℝ) T)) • n₀ =
          c • ((d * Real.exp (-lam * min (σ : ℝ) T)) • n₀)
        rw [mul_assoc, mul_smul] }
    ‖n₀‖
    (fun d ↦ by
      refine (BoundedContinuousFunction.norm_le
        (mul_nonneg (norm_nonneg n₀) (norm_nonneg d))).2 fun σ ↦ ?_
      change ‖(d * Real.exp (-lam * min (σ : ℝ) T)) • n₀‖ ≤ ‖n₀‖ * ‖d‖
      rw [Real.norm_eq_abs, mul_comm ‖n₀‖, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      have hexp1 : Real.exp (-lam * min (σ : ℝ) T) ≤ 1 := Real.exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_min σ.val_nonneg hT))
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1 (abs_nonneg d))
        (norm_nonneg n₀)).trans_eq (by ring))

/-- Pointwise evaluation of `PaperLib.Dynamics.homShootCLM`. -/
@[simp]
theorem homShootCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T lam : ℝ) (hT : 0 ≤ T) (hlam : 0 < lam) (n₀ : E) (d : ℝ) (σ : ℝ≥0) :
    homShootCLM T lam hT hlam n₀ d σ = (d * Real.exp (-lam * min (σ : ℝ) T)) • n₀ := rfl

/-- Operator norm bound `‖homShootCLM T lam hT hlam n₀‖ ≤ ‖n₀‖`. -/
theorem norm_homShootCLM_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T lam : ℝ) (hT : 0 ≤ T) (hlam : 0 < lam) (n₀ : E) :
    ‖homShootCLM T lam hT hlam n₀‖ ≤ ‖n₀‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg n₀) _

/-- Pointwise bound on the Bielecki-weighted Volterra integral. -/
theorem norm_bielecki_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (lam : ℝ) (hlam : 0 < lam)
    (f : ℝ≥0 →ᵇ E) {r : ℝ} (hr : 0 ≤ r) :
    ‖Real.exp (-lam * r) • ∫ τ in (0 : ℝ)..r, Real.exp (lam * τ) • f τ.toNNReal‖ ≤
      (1 / lam) * ‖f‖ := by
  have hf_cont : Continuous (fun τ : ℝ ↦ Real.exp (lam * τ) • f τ.toNNReal) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (f.continuous.comp continuous_real_toNNReal)
  have hnorm_int : ‖∫ τ in (0 : ℝ)..r, Real.exp (lam * τ) • f τ.toNNReal‖ ≤
      ∫ τ in (0 : ℝ)..r, Real.exp (lam * τ) * ‖f‖ := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun τ : ℝ ↦ Real.exp (lam * τ) • f τ.toNNReal) hr
    have h2 : ∫ τ in (0 : ℝ)..r, ‖Real.exp (lam * τ) • f τ.toNNReal‖ ≤
        ∫ τ in (0 : ℝ)..r, Real.exp (lam * τ) * ‖f‖ := by
      refine intervalIntegral.integral_mono_on hr
        (hf_cont.norm.intervalIntegrable 0 r)
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          continuous_const).intervalIntegrable 0 r)
        (fun τ _ ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm τ.toNNReal) (Real.exp_pos _).le
    exact h1.trans h2
  have hexp_int : ∫ τ in (0 : ℝ)..r, Real.exp (lam * τ) * ‖f‖ =
      (Real.exp (lam * r) - 1) / lam * ‖f‖ := by
    let F : ℝ → ℝ := fun τ ↦ Real.exp (lam * τ) / lam * ‖f‖
    have hF_deriv : ∀ τ ∈ uIcc 0 r, HasDerivAt F (Real.exp (lam * τ) * ‖f‖) τ := by
      intro τ _
      have hd1 : HasDerivAt (fun s : ℝ ↦ lam * s) lam τ := by
        simpa using (hasDerivAt_id τ).const_mul lam
      have hd2 := (Real.hasDerivAt_exp (lam * τ)).scomp τ hd1
      have hd3 := (hd2.div_const lam).mul_const ‖f‖
      refine hd3.congr_deriv ?_
      rw [smul_eq_mul]
      field_simp [hlam.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_const).intervalIntegrable 0 r)]
    dsimp only [F]
    rw [mul_zero, Real.exp_zero]
    ring
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hbound : Real.exp (-lam * r) * ((Real.exp (lam * r) - 1) / lam * ‖f‖) ≤
      (1 / lam) * ‖f‖ := by
    have hle1 : Real.exp (lam * r) - 1 ≤ Real.exp (lam * r) := by linarith
    have hle2 : (Real.exp (lam * r) - 1) / lam * ‖f‖ ≤ Real.exp (lam * r) / lam * ‖f‖ :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle1 hlam.le) (norm_nonneg f)
    calc Real.exp (-lam * r) * ((Real.exp (lam * r) - 1) / lam * ‖f‖)
        ≤ Real.exp (-lam * r) * (Real.exp (lam * r) / lam * ‖f‖) :=
          mul_le_mul_of_nonneg_left hle2 (Real.exp_pos _).le
      _ = (Real.exp (-lam * r + lam * r) / lam) * ‖f‖ := by
          rw [Real.exp_add]
          ring
      _ = (1 / lam) * ‖f‖ := by simp
  exact (mul_le_mul_of_nonneg_left (hnorm_int.trans_eq hexp_int) (Real.exp_pos _).le).trans hbound

/-- Bielecki-weighted Volterra integration operator clamped at `T`, with operator norm at most
`1 / lam`. -/
@[expose]
noncomputable def bieleckiIntCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T lam : ℝ) (hT : 0 ≤ T) (hlam : 0 < lam) :
    (ℝ≥0 →ᵇ E) →L[ℝ] (ℝ≥0 →ᵇ E) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ BoundedContinuousFunction.ofNormedAddCommGroup
        (fun σ : ℝ≥0 ↦ Real.exp (-lam * min (σ : ℝ) T) •
          ∫ τ in (0 : ℝ)..(min (σ : ℝ) T), Real.exp (lam * τ) • f τ.toNNReal)
        (by
          have hf_int_cont : Continuous (fun τ : ℝ ↦ Real.exp (lam * τ) • f τ.toNNReal) :=
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
              (f.continuous.comp continuous_real_toNNReal)
          have hprim_cont : Continuous (fun x : ℝ ↦
              ∫ τ in (0 : ℝ)..x, Real.exp (lam * τ) • f τ.toNNReal) :=
            (intervalIntegral.differentiable_integral_of_continuous hf_int_cont).continuous
          have hmin_cont : Continuous (fun σ : ℝ≥0 ↦ min (σ : ℝ) T) :=
            NNReal.continuous_coe.min continuous_const
          exact (Real.continuous_exp.comp (continuous_const.mul hmin_cont)).smul
            (hprim_cont.comp hmin_cont))
        ((1 / lam) * ‖f‖)
        (fun σ ↦ norm_bielecki_integral_le lam hlam f (le_min σ.val_nonneg hT))
      map_add' := fun f₁ f₂ ↦ by
        refine BoundedContinuousFunction.ext fun σ ↦ ?_
        have hc1 : Continuous (fun τ : ℝ ↦ Real.exp (lam * τ) • f₁ τ.toNNReal) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
            (f₁.continuous.comp continuous_real_toNNReal)
        have hc2 : Continuous (fun τ : ℝ ↦ Real.exp (lam * τ) • f₂ τ.toNNReal) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
            (f₂.continuous.comp continuous_real_toNNReal)
        change Real.exp (-lam * min (σ : ℝ) T) •
          (∫ τ in (0 : ℝ)..(min (σ : ℝ) T), Real.exp (lam * τ) • (f₁ τ.toNNReal + f₂ τ.toNNReal)) =
          Real.exp (-lam * min (σ : ℝ) T) •
            (∫ τ in (0 : ℝ)..(min (σ : ℝ) T), Real.exp (lam * τ) • f₁ τ.toNNReal) +
          Real.exp (-lam * min (σ : ℝ) T) •
            (∫ τ in (0 : ℝ)..(min (σ : ℝ) T), Real.exp (lam * τ) • f₂ τ.toNNReal)
        have hadd_f : (fun τ : ℝ ↦ Real.exp (lam * τ) • (f₁ τ.toNNReal + f₂ τ.toNNReal)) =
            fun τ : ℝ ↦ Real.exp (lam * τ) • f₁ τ.toNNReal +
              Real.exp (lam * τ) • f₂ τ.toNNReal := by
          funext τ
          exact smul_add _ _ _
        rw [hadd_f,
          intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
          smul_add]
      map_smul' := fun c f ↦ by
        refine BoundedContinuousFunction.ext fun σ ↦ ?_
        change Real.exp (-lam * min (σ : ℝ) T) •
          (∫ τ in (0 : ℝ)..(min (σ : ℝ) T), Real.exp (lam * τ) • (c • f τ.toNNReal)) =
          c • (Real.exp (-lam * min (σ : ℝ) T) •
            ∫ τ in (0 : ℝ)..(min (σ : ℝ) T), Real.exp (lam * τ) • f τ.toNNReal)
        have hcomm : (fun τ : ℝ ↦ Real.exp (lam * τ) • (c • f τ.toNNReal)) =
            fun τ : ℝ ↦ c • (Real.exp (lam * τ) • f τ.toNNReal) := by
          funext τ
          rw [smul_comm]
        rw [hcomm, intervalIntegral.integral_smul, smul_comm] }
    (1 / lam)
    (fun f ↦ (BoundedContinuousFunction.norm_le
      (mul_nonneg (by positivity) (norm_nonneg f))).2 fun σ ↦
        norm_bielecki_integral_le lam hlam f (le_min σ.val_nonneg hT))

/-- Pointwise evaluation of `PaperLib.Dynamics.bieleckiIntCLM`. -/
@[simp]
theorem bieleckiIntCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T lam : ℝ) (hT : 0 ≤ T) (hlam : 0 < lam)
    (f : ℝ≥0 →ᵇ E) (σ : ℝ≥0) :
    bieleckiIntCLM T lam hT hlam f σ =
      Real.exp (-lam * min (σ : ℝ) T) •
        ∫ τ in (0 : ℝ)..(min (σ : ℝ) T), Real.exp (lam * τ) • f τ.toNNReal := rfl

/-- `PaperLib.Dynamics.bieleckiIntCLM` vanishes at `σ = 0`. -/
theorem bieleckiIntCLM_apply_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T lam : ℝ) (hT : 0 ≤ T) (hlam : 0 < lam) (f : ℝ≥0 →ᵇ E) :
    bieleckiIntCLM T lam hT hlam f 0 = 0 := by
  rw [bieleckiIntCLM_apply, NNReal.coe_zero, min_eq_left hT, intervalIntegral.integral_same,
    smul_zero]

/-- Operator norm bound `‖bieleckiIntCLM T lam hT hlam‖ ≤ 1 / lam`. -/
theorem norm_bieleckiIntCLM_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T lam : ℝ) (hT : 0 ≤ T) (hlam : 0 < lam) :
    ‖bieleckiIntCLM (E := E) T lam hT hlam‖ ≤ 1 / lam :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Raw finite-time shooting nonlinearity centered around a base trajectory `u_h`. -/
@[expose]
noncomputable def shootGraw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : E → E) (u_h : ℝ → E) (g : ℝ → E → E) (ε_val t₀ τ : ℝ) (x : E) : E :=
  X (u_h τ + x) - X (u_h τ) + ε_val • g (τ + t₀) (u_h τ + x)

/-- At `ε_val = 0` and `x = 0`, `PaperLib.Dynamics.shootGraw` vanishes identically. -/
@[simp]
theorem shootGraw_zero_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : E → E) (u_h : ℝ → E) (g : ℝ → E → E) (t₀ τ : ℝ) :
    shootGraw X u_h g 0 t₀ τ 0 = 0 := by
  simp [shootGraw]

/-- Partial derivative of `PaperLib.Dynamics.shootGraw` with respect to the initial time `t₀`. -/
@[expose]
noncomputable def shootGDt₀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u_h : ℝ → E) (g : ℝ → E → E) (ε_val t₀ τ : ℝ) (x : E) : E :=
  ε_val • fderiv ℝ (Function.uncurry g) (τ + t₀, u_h τ + x) (1, 0)

/-- Partial Fréchet derivative of `PaperLib.Dynamics.shootGraw` wrt the displacement `x`. -/
@[expose]
noncomputable def shootGDx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : E → E) (u_h : ℝ → E) (g : ℝ → E → E) (ε_val t₀ τ : ℝ) (x : E) : E →L[ℝ] E :=
  fderiv ℝ X (u_h τ + x) +
    ε_val • ((fderiv ℝ (Function.uncurry g) (τ + t₀, u_h τ + x)).comp
      (ContinuousLinearMap.inr ℝ ℝ E))

/-- Joint Fréchet differentiability of `(t₀, x) ↦ shootGraw X u_h g ε_val t₀ τ x`. -/
theorem hasFDerivAt_shootGraw
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : E → E} {U V : Set E}
    (hV_open : IsOpen V) (hUV : closure U ⊆ V) (hX_c2 : ContDiffOn ℝ 2 X V)
    {u_h : ℝ → E} {δ₀ : ℝ} (hu_mem : ∀ t : ℝ, closedBall (u_h t) δ₀ ⊆ U)
    {g : ℝ → E → E}
    (hg_smooth : ContDiffOn ℝ 2 (Function.uncurry g) (Set.univ ×ˢ V))
    (ε_val t₀ τ : ℝ) {x : E} (hx : x ∈ closedBall (0 : E) δ₀) :
    HasFDerivAt (fun q : ℝ × E ↦ shootGraw X u_h g ε_val q.1 τ q.2)
      ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (shootGDt₀ u_h g ε_val t₀ τ x)).coprod (shootGDx X u_h g ε_val t₀ τ x))
      (t₀, x) := by
  have hUV_open : IsOpen ((Set.univ : Set ℝ) ×ˢ V) := isOpen_univ.prod hV_open
  have hux_U : u_h τ + x ∈ U := by
    refine hu_mem τ ?_
    simpa [mem_closedBall, dist_eq_norm] using mem_closedBall_zero_iff.1 hx
  have hux_V : u_h τ + x ∈ V := hUV (subset_closure hux_U)
  let fst_q := ContinuousLinearMap.fst ℝ ℝ E
  let snd_q := ContinuousLinearMap.snd ℝ ℝ E
  have h_ux : HasFDerivAt (fun q : ℝ × E ↦ u_h τ + q.2) snd_q (t₀, x) :=
    snd_q.hasFDerivAt.const_add (u_h τ)
  have h_time : HasFDerivAt (fun q : ℝ × E ↦ τ + q.1) fst_q (t₀, x) :=
    fst_q.hasFDerivAt.const_add τ
  have hX1 := (((hX_c2.differentiableOn (by norm_num) _ hux_V).differentiableAt
    (hV_open.mem_nhds hux_V)).hasFDerivAt).comp (t₀, x) h_ux
  have hg1 : HasFDerivAt (fun q : ℝ × E ↦ g (τ + q.1) (u_h τ + q.2))
      ((fderiv ℝ (Function.uncurry g) (τ + t₀, u_h τ + x)).comp (fst_q.prod snd_q)) (t₀, x) := by
    simpa [Function.comp_def] using
      (((hg_smooth.differentiableOn (by norm_num) (τ + t₀, u_h τ + x)
        ⟨trivial, hux_V⟩).differentiableAt
          (hUV_open.mem_nhds ⟨trivial, hux_V⟩)).hasFDerivAt).comp (t₀, x) (h_time.prodMk h_ux)
  have hcomb := (hX1.sub_const (X (u_h τ))).add (hg1.const_smul ε_val)
  refine hcomb.congr_fderiv (ContinuousLinearMap.ext fun dq ↦ ?_)
  rcases dq with ⟨δt₀, δx⟩
  have hpair : (δt₀, δx) = δt₀ • ((1 : ℝ), (0 : E)) + (0, δx) :=
    Prod.ext (by simp) (by simp)
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', fst_q, snd_q, shootGDt₀, shootGDx]
  rw [hpair, map_add (fderiv ℝ (Function.uncurry g) (τ + t₀, u_h τ + x)),
    map_smul (fderiv ℝ (Function.uncurry g) (τ + t₀, u_h τ + x)), smul_add, smul_comm ε_val δt₀]
  abel

end BieleckiOperators

private lemma norm_shoot_variational_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {IntOp : (ℝ≥0 →ᵇ E) →L[ℝ] (ℝ≥0 →ᵇ E)}
    {lam L_0 : ℝ} (hL0 : 0 < L_0) (hlam : lam = 4 * L_0) (hInt : ‖IntOp‖ ≤ 1 / lam)
    {hom1 v₁ v₀ : ℝ≥0 →ᵇ E}
    {φ_x φ_x0 : ℝ≥0 →ᵇ (E →L[ℝ] E)}
    {B_φ B_h : ℝ} (hBφ : 0 ≤ B_φ)
    (hhom : ‖hom1‖ ≤ B_h)
    (hv₁ : v₁ = hom1 + IntOp (BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x v₁))
    (hv₀ : v₀ = hom1 + IntOp (BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x0 v₀))
    (hφ0_bd : ∀ τ : ℝ≥0, ‖φ_x0 τ‖ ≤ L_0)
    (hφ_bd : ∀ τ : ℝ≥0, ‖φ_x τ‖ ≤ L_0)
    (hφ_diff : ‖φ_x - φ_x0‖ ≤ B_φ) :
    ‖v₁ - v₀‖ ≤ (2 / lam) * B_φ * (2 * B_h) := by
  have hlam_pos : 0 < lam := by linarith
  have hv₀_norm : ‖v₀‖ ≤ 2 * B_h := by
    have hφ0_norm : ‖φ_x0‖ ≤ L_0 := (BoundedContinuousFunction.norm_le hL0.le).2 hφ0_bd
    have ht1 : ‖IntOp (BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x0 v₀)‖ ≤ (1 / 2) * ‖v₀‖ := by
      have ha := ((BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x0).le_opNorm v₀).trans
        (mul_le_mul_of_nonneg_right
          ((BoundedContinuousFunction.norm_applyCLM_apply_le _).trans hφ0_norm) (norm_nonneg v₀))
      calc ‖IntOp (BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x0 v₀)‖
          ≤ (1 / lam) * (L_0 * ‖v₀‖) :=
            (IntOp.le_opNorm _).trans (mul_le_mul hInt ha (norm_nonneg _) (by positivity))
        _ = (1 / 4) * ‖v₀‖ := by
            rw [hlam]
            field_simp [hL0.ne']
        _ ≤ (1 / 2) * ‖v₀‖ := mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
    have htri0 : ‖v₀‖ ≤ B_h + (1 / 2) * ‖v₀‖ := by
      calc ‖v₀‖ = ‖hom1 + IntOp (BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x0 v₀)‖ :=
            congrArg norm hv₀
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := add_le_add hhom ht1
    linarith
  have hsub_v : v₁ - v₀ = IntOp (BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x (v₁ - v₀)) +
      IntOp (BoundedContinuousFunction.applyCLM (𝕜 := ℝ) (φ_x - φ_x0) v₀) := by
    conv_lhs => rw [hv₁, hv₀]
    rw [add_sub_add_left_eq_sub, ← map_sub IntOp, ← map_add IntOp]
    congr 1
    refine BoundedContinuousFunction.ext fun τ ↦ ?_
    simp only [FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply,
      BoundedContinuousFunction.applyCLM_apply, sub_apply, map_sub]
    abel
  have hφx_norm : ‖φ_x‖ ≤ L_0 := (BoundedContinuousFunction.norm_le hL0.le).2 hφ_bd
  have hterm1 : ‖IntOp (BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x (v₁ - v₀))‖ ≤
      (1 / 2) * ‖v₁ - v₀‖ := by
    have ha := ((BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x).le_opNorm (v₁ - v₀)).trans
      (mul_le_mul_of_nonneg_right
        ((BoundedContinuousFunction.norm_applyCLM_apply_le _).trans hφx_norm) (norm_nonneg _))
    calc ‖IntOp (BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x (v₁ - v₀))‖
        ≤ (1 / lam) * (L_0 * ‖v₁ - v₀‖) :=
          (IntOp.le_opNorm _).trans (mul_le_mul hInt ha (norm_nonneg _) (by positivity))
      _ = (1 / 4) * ‖v₁ - v₀‖ := by
          rw [hlam]
          field_simp [hL0.ne']
      _ ≤ (1 / 2) * ‖v₁ - v₀‖ := mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
  have hterm2 : ‖IntOp (BoundedContinuousFunction.applyCLM (𝕜 := ℝ) (φ_x - φ_x0) v₀)‖ ≤
      (1 / lam) * B_φ * (2 * B_h) := by
    have ha := ((BoundedContinuousFunction.applyCLM (𝕜 := ℝ) (φ_x - φ_x0)).le_opNorm v₀).trans
      (mul_le_mul ((BoundedContinuousFunction.norm_applyCLM_apply_le _).trans hφ_diff)
        hv₀_norm (norm_nonneg _) hBφ)
    calc ‖IntOp (BoundedContinuousFunction.applyCLM (𝕜 := ℝ) (φ_x - φ_x0) v₀)‖
        ≤ (1 / lam) * (B_φ * (2 * B_h)) :=
          (IntOp.le_opNorm _).trans (mul_le_mul hInt ha (norm_nonneg _) (by positivity))
      _ = (1 / lam) * B_φ * (2 * B_h) := by ring
  have htri_v : ‖v₁ - v₀‖ ≤ (1 / 2) * ‖v₁ - v₀‖ + (1 / lam) * B_φ * (2 * B_h) := by
    calc ‖v₁ - v₀‖
        = ‖IntOp (BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x (v₁ - v₀)) +
            IntOp (BoundedContinuousFunction.applyCLM (𝕜 := ℝ) (φ_x - φ_x0) v₀)‖ :=
          congrArg norm hsub_v
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add hterm1 hterm2
  have h2_eq : 2 * ((1 / lam) * B_φ * (2 * B_h)) = (2 / lam) * B_φ * (2 * B_h) := by ring
  linarith

private lemma fderiv_vectorField_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : E → E} {U V : Set E} (hV_open : IsOpen V) (hUV : closure U ⊆ V)
    (hX_c2 : ContDiffOn ℝ 2 X V) {M_X : ℝ} (hMX : 0 ≤ M_X)
    (hX_d2 : ∀ u ∈ U, ‖fderiv ℝ (fderiv ℝ X) u‖ ≤ M_X)
    {q : E} {r : ℝ} (hball : closedBall q r ⊆ U)
    {u₁ u₂ : E} (hu₁ : u₁ ∈ closedBall q r) (hu₂ : u₂ ∈ closedBall q r) :
    ‖fderiv ℝ X u₁ - fderiv ℝ X u₂‖ ≤ M_X * ‖u₁ - u₂‖ := by
  have hdX_c1 : ContDiffOn ℝ 1 (fderiv ℝ X) V := hX_c2.fderiv_of_isOpen hV_open (by norm_num)
  have hS_sub_V : ∀ u ∈ closedBall q r, u ∈ V := fun u hu ↦ hUV (subset_closure (hball hu))
  have h1 := (convex_closedBall q r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fderiv ℝ X)
    (fun u hu ↦ ((hdX_c1.differentiableOn (by norm_num) u (hS_sub_V u hu)).differentiableAt
      (hV_open.mem_nhds (hS_sub_V u hu))).hasFDerivAt.hasFDerivWithinAt)
    (fun u hu ↦ hX_d2 u (hball hu)) hu₂ hu₁
  exact h1.trans (mul_le_mul_of_nonneg_left le_rfl hMX)

private lemma fderiv_uncurry_perturbation_sub_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : Set E} (hV_open : IsOpen V) (hUV : closure U ⊆ V)
    {g : ℝ → E → E} (hg_smooth : ContDiffOn ℝ 2 (Function.uncurry g) (Set.univ ×ˢ V))
    {M_g : ℝ} (hMg : 0 ≤ M_g)
    (hg_d2 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (fderiv ℝ (Function.uncurry g)) (t, u)‖ ≤ M_g)
    {q : E} {r : ℝ} (hball : closedBall q r ⊆ U)
    {t₁ t₂ : ℝ} {u₁ u₂ : E} (hu₁ : u₁ ∈ closedBall q r) (hu₂ : u₂ ∈ closedBall q r) :
    ‖fderiv ℝ (Function.uncurry g) (t₁, u₁) - fderiv ℝ (Function.uncurry g) (t₂, u₂)‖ ≤
      M_g * (|t₁ - t₂| + ‖u₁ - u₂‖) := by
  let S : Set (ℝ × E) := Set.univ ×ˢ closedBall q r
  have hS_conv : Convex ℝ S := convex_univ.prod (convex_closedBall q r)
  have hUV_open : IsOpen ((Set.univ : Set ℝ) ×ˢ V) := isOpen_univ.prod hV_open
  have hS_sub_U : ∀ p ∈ S, p.2 ∈ U := fun _ hp ↦ hball hp.2
  have hS_sub_V : ∀ p ∈ S, p ∈ Set.univ ×ˢ V :=
    fun p hp ↦ ⟨mem_univ p.1, hUV (subset_closure (hS_sub_U p hp))⟩
  have hfg_c1 : ContDiffOn ℝ 1 (fderiv ℝ (Function.uncurry g)) (Set.univ ×ˢ V) :=
    hg_smooth.fderiv_of_isOpen hUV_open (by norm_num)
  have hnorm_le : ‖(t₁, u₁) - (t₂, u₂)‖ ≤ |t₁ - t₂| + ‖u₁ - u₂‖ := by
    rw [Prod.mk_sub_mk, Prod.norm_def, Real.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (abs_nonneg _))
  have h2 := hS_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fderiv ℝ (Function.uncurry g))
    (fun p hp ↦ ((hfg_c1.differentiableOn (by norm_num) p (hS_sub_V p hp)).differentiableAt
      (hUV_open.mem_nhds (hS_sub_V p hp))).hasFDerivAt.hasFDerivWithinAt)
    (fun p hp ↦ hg_d2 p.1 p.2 (hS_sub_U p hp))
    (⟨mem_univ t₂, hu₂⟩ : (t₂, u₂) ∈ S) (⟨mem_univ t₁, hu₁⟩ : (t₁, u₁) ∈ S)
  exact h2.trans (mul_le_mul_of_nonneg_left hnorm_le hMg)

private noncomputable def bieleckiUnweightCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T lam : ℝ) (_hT : 0 ≤ T) (hlam : 0 < lam) : (ℝ≥0 →ᵇ E) →L[ℝ] (ℝ≥0 →ᵇ E) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ BoundedContinuousFunction.ofNormedAddCommGroup
        (fun σ : ℝ≥0 ↦ Real.exp (lam * min (σ : ℝ) T) • u σ)
        ((Real.continuous_exp.comp (continuous_const.mul
          (NNReal.continuous_coe.min continuous_const))).smul u.continuous)
        (Real.exp (lam * T) * ‖u‖)
        (fun σ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          have hexp_le : Real.exp (lam * min (σ : ℝ) T) ≤ Real.exp (lam * T) :=
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (min_le_right _ _) hlam.le)
          exact mul_le_mul hexp_le (u.norm_coe_le_norm σ) (norm_nonneg _) (Real.exp_pos _).le)
      map_add' := fun u₁ u₂ ↦ BoundedContinuousFunction.ext fun σ ↦ smul_add _ _ _
      map_smul' := fun c u ↦ BoundedContinuousFunction.ext fun σ ↦ smul_comm _ _ _ }
    (Real.exp (lam * T))
    (fun u ↦ (BoundedContinuousFunction.norm_le
      (mul_nonneg (Real.exp_pos _).le (norm_nonneg u))).2 fun σ ↦ by
      change ‖Real.exp (lam * min (σ : ℝ) T) • u σ‖ ≤ Real.exp (lam * T) * ‖u‖
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp_le : Real.exp (lam * min (σ : ℝ) T) ≤ Real.exp (lam * T) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (min_le_right _ _) hlam.le)
      exact mul_le_mul hexp_le (u.norm_coe_le_norm σ) (norm_nonneg _) (Real.exp_pos _).le)

/-- Finite-time shooting theorem on `[0, T]` for a `C²` vector field `X` with `C²` nonautonomous
perturbation `ε_val • g` in a real Banach space `E`: returns an unweighted trajectory family
`φ_shoot(ε_val, t₀, d)` starting at `u_h 0 + d • n₀`, staying within `O(|d| + ε_val)` and
`r_bound` of `u_h` on `[0, T]`, solving the perturbed ODE on `Icc 0 T`, jointly Fréchet
differentiable wrt `(t₀, d)` with `O(|δd| + ε_val * |δt₀|)` derivative bounds, `O(|d| + ε_val)`
stability of `Dφ(0, 1)`, and the unperturbed variational ODE `v'(s) = dX(u_h s)(v s)` with
`v(0) = n₀` at `(ε_val, d) = (0, 0)`. -/
theorem exists_bielecki_finite_shooting
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {X : E → E} {U V : Set E}
    (hV_open : IsOpen V) (hUV : closure U ⊆ V) (hX_c2 : ContDiffOn ℝ 2 X V)
    {M_X : ℝ} (hMX : 0 ≤ M_X)
    (hX_d1 : ∀ u ∈ U, ‖fderiv ℝ X u‖ ≤ M_X)
    (hX_d2 : ∀ u ∈ U, ‖fderiv ℝ (fderiv ℝ X) u‖ ≤ M_X)
    {u_h : ℝ → E} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hu_mem : ∀ t : ℝ, closedBall (u_h t) δ₀ ⊆ U)
    (hu_sol : ∀ t : ℝ, HasDerivAt u_h (X (u_h t)) t)
    (n₀ : E)
    {g : ℝ → E → E}
    (hg_smooth : ContDiffOn ℝ 2 (Function.uncurry g) (Set.univ ×ˢ V))
    {M_g : ℝ} (hMg : 0 ≤ M_g)
    (hg_bd : ∀ t : ℝ, ∀ u ∈ U, ‖g t u‖ ≤ M_g)
    (hg_d1 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (Function.uncurry g) (t, u)‖ ≤ M_g)
    (hg_d2 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (fderiv ℝ (Function.uncurry g)) (t, u)‖ ≤ M_g)
    {T r_bound : ℝ} (hT : 0 < T) (hr_bound : 0 < r_bound) :
    ∃ ε_shoot > 0, ∃ δ_shoot > 0, ∃ C_shoot > 0,
      ∃ φ_shoot : ℝ → ℝ → ℝ → ℝ → E,
        (∀ t₀ : ℝ, ∀ s : ℝ, φ_shoot 0 t₀ 0 s = u_h s) ∧
        ∀ ε_val ∈ Icc 0 ε_shoot, ∀ t₀ : ℝ, ∀ d ∈ Icc (-δ_shoot) δ_shoot,
          φ_shoot ε_val t₀ d 0 = u_h 0 + d • n₀ ∧
          (∀ s ∈ Icc 0 T,
            ‖φ_shoot ε_val t₀ d s - u_h s‖ ≤ C_shoot * (|d| + ε_val) ∧
            ‖φ_shoot ε_val t₀ d s - u_h s‖ ≤ r_bound) ∧
          (∀ s ∈ Icc 0 T,
            HasDerivWithinAt (φ_shoot ε_val t₀ d)
              (X (φ_shoot ε_val t₀ d s) + ε_val • g (s + t₀) (φ_shoot ε_val t₀ d s))
              (Icc 0 T) s) ∧
          ∃ Dφ : (ℝ × ℝ) →L[ℝ] (ℝ≥0 →ᵇ E),
            (∀ s ≥ 0,
              HasFDerivAt (fun p : ℝ × ℝ ↦ φ_shoot ε_val p.1 p.2 s)
                ((BoundedContinuousFunction.evalCLM ℝ s.toNNReal).comp Dφ) (t₀, d)) ∧
            (∀ δt₀ δd : ℝ, ∀ σ : ℝ≥0,
              ‖Dφ (δt₀, δd) σ‖ ≤ C_shoot * (|δd| + ε_val * |δt₀|)) ∧
            (∀ Dφ₀ : (ℝ × ℝ) →L[ℝ] (ℝ≥0 →ᵇ E),
              (∀ s ≥ 0,
                HasFDerivAt (fun p : ℝ × ℝ ↦ φ_shoot 0 p.1 p.2 s)
                  ((BoundedContinuousFunction.evalCLM ℝ s.toNNReal).comp Dφ₀) (0, 0)) →
              (∀ σ : ℝ≥0, ‖Dφ (0, 1) σ - Dφ₀ (0, 1) σ‖ ≤ C_shoot * (|d| + ε_val)) ∧
              (let v : ℝ → E := fun s ↦ Dφ₀ (0, 1) s.toNNReal
               v 0 = n₀ ∧
               ∀ s ∈ Icc 0 T, HasDerivWithinAt v (fderiv ℝ X (u_h s) (v s)) (Icc 0 T) s)) := by
  have hu_cont : Continuous u_h :=
    continuous_iff_continuousAt.2 fun t ↦ (hu_sol t).continuousAt
  let r_cut : ℝ := min r_bound (δ₀ / 2)
  have hr_cut_pos : 0 < r_cut := lt_min hr_bound (half_pos hδ₀)
  let L_0 : ℝ := M_X + M_g + 1
  have hL0_pos : 0 < L_0 := by positivity
  let lam : ℝ := 4 * L_0
  have hlam_pos : 0 < lam := by positivity
  let IntOp : (ℝ≥0 →ᵇ E) →L[ℝ] (ℝ≥0 →ᵇ E) := bieleckiIntCLM T lam hT.le hlam_pos
  let HomOp : ℝ →L[ℝ] (ℝ≥0 →ᵇ E) := homShootCLM T lam hT.le hlam_pos n₀
  let UnwOp : (ℝ≥0 →ᵇ E) →L[ℝ] (ℝ≥0 →ᵇ E) := bieleckiUnweightCLM T lam hT.le hlam_pos
  have hInt_norm : ‖IntOp‖ ≤ 1 / lam := norm_bieleckiIntCLM_le (E := E) T lam hT.le hlam_pos
  let G_cut : ℝ → ℝ → ℝ → E → E := fun ε_val t₀ τ x ↦
    shootGraw X u_h g ε_val t₀ τ (TauCeti.radialRetraction r_cut x)
  have hGDx_bd : ∀ ε_val ∈ Icc (0 : ℝ) 1, ∀ t₀ τ : ℝ, ∀ x ∈ closedBall (0 : E) (7 * r_cut / 4),
      ‖shootGDx X u_h g ε_val t₀ τ x‖ ≤ L_0 := by
    intro ε_val hε t₀ τ x hx
    have hrc : r_cut ≤ δ₀ / 2 := min_le_right _ _
    have hx_δ : x ∈ closedBall (0 : E) δ₀ :=
      closedBall_subset_closedBall (by linarith) hx
    have hux_U : u_h τ + x ∈ U := by
      refine hu_mem τ ?_
      simpa [mem_closedBall, dist_eq_norm] using mem_closedBall_zero_iff.1 hx_δ
    have h1 : ‖fderiv ℝ X (u_h τ + x)‖ ≤ M_X := hX_d1 _ hux_U
    have h2 : ‖ε_val • ((fderiv ℝ (Function.uncurry g) (τ + t₀, u_h τ + x)).comp
        (ContinuousLinearMap.inr ℝ ℝ E))‖ ≤ M_g := by
      rw [norm_smul, Real.norm_of_nonneg hε.1]
      have hc := (ContinuousLinearMap.opNorm_comp_le
        (fderiv ℝ (Function.uncurry g) (τ + t₀, u_h τ + x))
        (ContinuousLinearMap.inr ℝ ℝ E)).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inr_le_one ℝ ℝ E)
          (norm_nonneg _))
      rw [mul_one] at hc
      calc ε_val * ‖(fderiv ℝ (Function.uncurry g) (τ + t₀, u_h τ + x)).comp
              (ContinuousLinearMap.inr ℝ ℝ E)‖
          ≤ 1 * M_g := mul_le_mul hε.2 (hc.trans (hg_d1 _ _ hux_U)) (norm_nonneg _) zero_le_one
        _ = M_g := one_mul M_g
    calc ‖shootGDx X u_h g ε_val t₀ τ x‖ ≤ M_X + M_g :=
          (norm_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ L_0 := by
          dsimp only [L_0]
          linarith
  have hG_lip : ∀ ε_val ∈ Icc (0 : ℝ) 1, ∀ t₀ τ : ℝ,
      LipschitzWith (Real.toNNReal (2 * L_0)) (G_cut ε_val t₀ τ) := by
    intro ε_val hε t₀ τ
    have hlip_on : LipschitzOnWith (Real.toNNReal L_0)
        (shootGraw X u_h g ε_val t₀ τ) (closedBall 0 r_cut) := by
      refine (convex_closedBall (0 : E) r_cut).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
        (f' := shootGDx X u_h g ε_val t₀ τ)
        (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · have hx_δ : x ∈ closedBall (0 : E) δ₀ :=
          closedBall_subset_closedBall ((min_le_right _ _).trans (by linarith)) hx
        have hd := (hasFDerivAt_shootGraw hV_open hUV hX_c2 hu_mem hg_smooth
          ε_val t₀ τ hx_δ).comp x (hasFDerivAt_prodMk_right t₀ x)
        exact hd.hasFDerivWithinAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
      · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hL0_pos.le]
        exact hGDx_bd ε_val hε t₀ τ x
          (closedBall_subset_closedBall (by linarith) hx)
    have hcomp := hlip_on.comp_radialRetraction hr_cut_pos.le
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    refine (hcomp.dist_le_mul x₁ x₂).trans_eq ?_
    rw [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ hL0_pos.le,
      Real.coe_toNNReal _ (by positivity)]
    ring
  have hNem_cont_bd : ∀ ε_val ∈ Icc (0 : ℝ) 1, ∀ t₀ : ℝ, ∀ u : ℝ≥0 →ᵇ E,
      Continuous (fun σ : ℝ≥0 ↦
        let r := min (σ : ℝ) T
        Real.exp (-lam * r) • G_cut ε_val t₀ r (Real.exp (lam * r) • u σ)) ∧
      ∀ σ : ℝ≥0,
        let r := min (σ : ℝ) T
        ‖Real.exp (-lam * r) • G_cut ε_val t₀ r (Real.exp (lam * r) • u σ)‖ ≤
          ε_val * M_g + 2 * L_0 * ‖u‖ := by
    intro ε_val hε t₀ u
    have hr_cont : Continuous (fun σ : ℝ≥0 ↦ min (σ : ℝ) T) :=
      NNReal.continuous_coe.min continuous_const
    have hx_cont : Continuous (fun σ : ℝ≥0 ↦
        TauCeti.radialRetraction r_cut (Real.exp (lam * min (σ : ℝ) T) • u σ)) :=
      (TauCeti.lipschitzWith_radialRetraction hr_cut_pos.le).continuous.comp
        ((Real.continuous_exp.comp (continuous_const.mul hr_cont)).smul u.continuous)
    have hu_r : Continuous (fun σ : ℝ≥0 ↦ u_h (min (σ : ℝ) T)) := hu_cont.comp hr_cont
    have hux_cont : Continuous (fun σ : ℝ≥0 ↦
        u_h (min (σ : ℝ) T) +
          TauCeti.radialRetraction r_cut (Real.exp (lam * min (σ : ℝ) T) • u σ)) :=
      hu_r.add hx_cont
    have hu_V : ∀ σ : ℝ≥0, u_h (min (σ : ℝ) T) ∈ V := fun σ ↦
      hUV (subset_closure (hu_mem _ (mem_closedBall_self hδ₀.le)))
    have hux_V : ∀ σ : ℝ≥0,
        u_h (min (σ : ℝ) T) +
          TauCeti.radialRetraction r_cut (Real.exp (lam * min (σ : ℝ) T) • u σ) ∈ V := by
      intro σ
      refine hUV (subset_closure (hu_mem (min (σ : ℝ) T) ?_))
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      have hrc : r_cut ≤ δ₀ / 2 := min_le_right _ _
      exact (mem_closedBall_zero_iff.1
        (TauCeti.radialRetraction_mem_closedBall hr_cut_pos.le _)).trans (by linarith)
    have hX1 := hX_c2.continuousOn.comp_continuous hux_cont hux_V
    have hX0 := hX_c2.continuousOn.comp_continuous hu_r hu_V
    have ht_cont : Continuous (fun σ : ℝ≥0 ↦ min (σ : ℝ) T + t₀) :=
      hr_cont.add continuous_const
    have hg1 := hg_smooth.continuousOn.comp_continuous
      (ht_cont.prodMk hux_cont) (fun σ ↦ ⟨trivial, hux_V σ⟩)
    have hcont_all : Continuous (fun σ : ℝ≥0 ↦
        let r := min (σ : ℝ) T
        Real.exp (-lam * r) • G_cut ε_val t₀ r (Real.exp (lam * r) • u σ)) :=
      (Real.continuous_exp.comp (continuous_const.mul hr_cont)).smul
        ((hX1.sub hX0).add (hg1.const_smul ε_val))
    refine ⟨hcont_all, fun σ ↦ ?_⟩
    let r := min (σ : ℝ) T
    have hr_nn : 0 ≤ r := le_min σ.val_nonneg hT.le
    have hr0 : TauCeti.radialRetraction r_cut (0 : E) = 0 :=
      TauCeti.radialRetraction_of_norm_eq_zero norm_zero
    have hG0 : ‖G_cut ε_val t₀ r 0‖ ≤ ε_val * M_g := by
      dsimp only [G_cut, shootGraw]
      rw [hr0, add_zero, sub_self, zero_add, norm_smul, Real.norm_of_nonneg hε.1]
      exact mul_le_mul_of_nonneg_left (hg_bd _ _ (hu_mem r (mem_closedBall_self hδ₀.le))) hε.1
    have hGlip := (hG_lip ε_val hε t₀ r).dist_le_mul (Real.exp (lam * r) • u σ) 0
    rw [dist_eq_norm, dist_zero_right, Real.coe_toNNReal _ (by positivity),
      norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at hGlip
    have hexp1 : Real.exp (-lam * r) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) hr_nn)
    change ‖Real.exp (-lam * r) • G_cut ε_val t₀ r (Real.exp (lam * r) • u σ)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have htri : ‖G_cut ε_val t₀ r (Real.exp (lam * r) • u σ)‖ ≤
        ε_val * M_g + 2 * L_0 * (Real.exp (lam * r) * ‖u‖) := by
      calc ‖G_cut ε_val t₀ r (Real.exp (lam * r) • u σ)‖
          ≤ ‖G_cut ε_val t₀ r 0‖ +
              ‖G_cut ε_val t₀ r (Real.exp (lam * r) • u σ) - G_cut ε_val t₀ r 0‖ :=
            norm_le_insert' _ _
        _ ≤ ε_val * M_g + 2 * L_0 * (Real.exp (lam * r) * ‖u σ‖) := add_le_add hG0 hGlip
        _ ≤ ε_val * M_g + 2 * L_0 * (Real.exp (lam * r) * ‖u‖) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm σ) (Real.exp_pos _).le)
              (by positivity))
    calc Real.exp (-lam * r) * ‖G_cut ε_val t₀ r (Real.exp (lam * r) • u σ)‖
        ≤ Real.exp (-lam * r) * (ε_val * M_g + 2 * L_0 * (Real.exp (lam * r) * ‖u‖)) :=
          mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
      _ = Real.exp (-lam * r) * (ε_val * M_g) +
          2 * L_0 * (Real.exp (-lam * r + lam * r) * ‖u‖) := by
          rw [Real.exp_add]
          ring
      _ ≤ 1 * (ε_val * M_g) + 2 * L_0 * (Real.exp 0 * ‖u‖) := by
          rw [show -lam * r + lam * r = 0 by ring]
          exact add_le_add (mul_le_mul_of_nonneg_right hexp1 (mul_nonneg hε.1 hMg)) le_rfl
      _ = ε_val * M_g + 2 * L_0 * ‖u‖ := by simp
  let Nem_s : ∀ ε_val, ε_val ∈ Icc (0 : ℝ) 1 → ℝ → (ℝ≥0 →ᵇ E) → (ℝ≥0 →ᵇ E) :=
    fun ε_val hε t₀ u ↦ BoundedContinuousFunction.ofNormedAddCommGroup
      (fun σ : ℝ≥0 ↦
        let r := min (σ : ℝ) T
        Real.exp (-lam * r) • G_cut ε_val t₀ r (Real.exp (lam * r) • u σ))
      (hNem_cont_bd ε_val hε t₀ u).1
      (ε_val * M_g + 2 * L_0 * ‖u‖)
      (hNem_cont_bd ε_val hε t₀ u).2
  let Top_s : ∀ ε_val, ε_val ∈ Icc (0 : ℝ) 1 → (ℝ × ℝ) × (ℝ≥0 →ᵇ E) → (ℝ≥0 →ᵇ E) :=
    fun ε_val hε pu ↦ HomOp pu.1.2 + IntOp (Nem_s ε_val hε pu.1.1 pu.2)
  have hTop_con : ∀ ε_val (hε : ε_val ∈ Icc (0 : ℝ) 1) (p : ℝ × ℝ),
      ContractingWith (1 / 2 : ℝ≥0) (fun u ↦ Top_s ε_val hε (p, u)) := by
    intro ε_val hε p
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    dsimp only [Top_s]
    rw [add_sub_add_left_eq_sub, ← map_sub IntOp]
    have hNem_diff : ‖Nem_s ε_val hε p.1 u₁ - Nem_s ε_val hε p.1 u₂‖ ≤
        2 * L_0 * ‖u₁ - u₂‖ := by
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun σ ↦ ?_
      let r := min (σ : ℝ) T
      change ‖Real.exp (-lam * r) • G_cut ε_val p.1 r (Real.exp (lam * r) • u₁ σ) -
        Real.exp (-lam * r) • G_cut ε_val p.1 r (Real.exp (lam * r) • u₂ σ)‖ ≤ _
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hl := (hG_lip ε_val hε p.1 r).dist_le_mul
        (Real.exp (lam * r) • u₁ σ) (Real.exp (lam * r) • u₂ σ)
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.coe_toNNReal _ (by positivity)] at hl
      calc Real.exp (-lam * r) *
              ‖G_cut ε_val p.1 r (Real.exp (lam * r) • u₁ σ) -
                G_cut ε_val p.1 r (Real.exp (lam * r) • u₂ σ)‖
          ≤ Real.exp (-lam * r) * (2 * L_0 * (Real.exp (lam * r) * ‖u₁ σ - u₂ σ‖)) :=
            mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le
        _ = 2 * L_0 * (Real.exp (-lam * r + lam * r) * ‖u₁ σ - u₂ σ‖) := by
            rw [Real.exp_add]
            ring
        _ = 2 * L_0 * ‖u₁ σ - u₂ σ‖ := by
            rw [show -lam * r + lam * r = 0 by ring, Real.exp_zero, one_mul]
        _ ≤ 2 * L_0 * ‖u₁ - u₂‖ :=
            mul_le_mul_of_nonneg_left ((u₁ - u₂).norm_coe_le_norm σ) (by positivity)
    calc ‖IntOp (Nem_s ε_val hε p.1 u₁ - Nem_s ε_val hε p.1 u₂)‖
        ≤ ‖IntOp‖ * ‖Nem_s ε_val hε p.1 u₁ - Nem_s ε_val hε p.1 u₂‖ := IntOp.le_opNorm _
      _ ≤ (1 / lam) * (2 * L_0 * ‖u₁ - u₂‖) :=
          mul_le_mul hInt_norm hNem_diff (norm_nonneg _) (by positivity)
      _ = (1 / 2) * ‖u₁ - u₂‖ := by
          dsimp only [lam]
          field_simp [hL0_pos.ne']
          ring
  classical
  let u_shoot : ℝ → ℝ → ℝ → (ℝ≥0 →ᵇ E) := fun ε_val t₀ d ↦
    if hε : ε_val ∈ Icc (0 : ℝ) 1 then
      ContractingWith.fixedPoint _ (hTop_con ε_val hε (t₀, d))
    else 0
  let φ_shoot : ℝ → ℝ → ℝ → ℝ → E := fun ε_val t₀ d s ↦
    u_h s + Real.exp (lam * min (s.toNNReal : ℝ) T) • u_shoot ε_val t₀ d s.toNNReal
  let C_u0 : ℝ := 2 * (‖n₀‖ + M_g / lam + 1)
  have hCu0_pos : 0 < C_u0 := by positivity
  let C_s0 : ℝ := Real.exp (lam * T) * C_u0
  have hCs0_pos : 0 < C_s0 := by positivity
  let δ_shoot : ℝ := r_cut / (4 * C_s0)
  have hδ_shoot_pos : 0 < δ_shoot := div_pos hr_cut_pos (by positivity)
  let ε_shoot : ℝ := min 1 (r_cut / (4 * C_s0))
  have hε_shoot_pos : 0 < ε_shoot := lt_min zero_lt_one (div_pos hr_cut_pos (by positivity))
  let C_var : ℝ := Real.exp (lam * T) * (2 * (‖n₀‖ + M_g / lam + 1))
  let K_dx : ℝ := M_X * C_s0 + M_g + 1
  let C_dx : ℝ := Real.exp (lam * T) * ((2 / lam) * K_dx * (2 * (‖n₀‖ + 1))) + 1
  let C_shoot : ℝ := max C_s0 (max C_var C_dx)
  have hCshoot_pos : 0 < C_shoot := lt_of_lt_of_le hCs0_pos (le_max_left _ _)
  have h0_mem1 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hu_norm_raw : ∀ ε_val (hε : ε_val ∈ Icc (0 : ℝ) 1) (t₀ d : ℝ),
      ‖ContractingWith.fixedPoint _ (hTop_con ε_val hε (t₀, d))‖ ≤
        C_u0 * (|d| + ε_val) := by
    intro ε_val hε t₀ d
    let u_fp := ContractingWith.fixedPoint _ (hTop_con ε_val hε (t₀, d))
    have hfix : Top_s ε_val hε ((t₀, d), u_fp) = u_fp :=
      (hTop_con ε_val hε (t₀, d)).fixedPoint_isFixedPt
    have hNem0 : ‖Nem_s ε_val hε t₀ 0‖ ≤ ε_val * M_g := by
      refine (BoundedContinuousFunction.norm_le (mul_nonneg hε.1 hMg)).2 fun σ ↦ ?_
      have hb := (hNem_cont_bd ε_val hε t₀ 0).2 σ
      rw [norm_zero, mul_zero, add_zero] at hb
      exact hb
    have hTop0 : ‖Top_s ε_val hε ((t₀, d), 0)‖ ≤
        ‖n₀‖ * |d| + (M_g / lam) * ε_val := by
      dsimp only [Top_s]
      have h1 : ‖HomOp d‖ ≤ ‖n₀‖ * |d| := by
        have h := (HomOp.le_opNorm d).trans
          (mul_le_mul_of_nonneg_right (norm_homShootCLM_le T lam hT.le hlam_pos n₀) (norm_nonneg d))
        simpa [Real.norm_eq_abs] using h
      have h2 : ‖IntOp (Nem_s ε_val hε t₀ 0)‖ ≤ (M_g / lam) * ε_val := by
        calc ‖IntOp (Nem_s ε_val hε t₀ 0)‖
            ≤ (1 / lam) * (ε_val * M_g) :=
              (IntOp.le_opNorm _).trans (mul_le_mul hInt_norm hNem0 (norm_nonneg _) (by positivity))
          _ = (M_g / lam) * ε_val := by ring
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have hstep := (hTop_con ε_val hε (t₀, d)).2.dist_le_mul u_fp 0
    rw [dist_eq_norm, dist_zero_right, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat] at hstep
    have htri : ‖u_fp‖ ≤ ‖Top_s ε_val hε ((t₀, d), 0)‖ + (1 / 2) * ‖u_fp‖ := by
      calc ‖u_fp‖ = ‖Top_s ε_val hε ((t₀, d), u_fp)‖ := congrArg norm hfix.symm
        _ ≤ ‖Top_s ε_val hε ((t₀, d), 0)‖ +
            ‖Top_s ε_val hε ((t₀, d), u_fp) - Top_s ε_val hε ((t₀, d), 0)‖ :=
          norm_le_insert' _ _
        _ ≤ ‖Top_s ε_val hε ((t₀, d), 0)‖ + (1 / 2) * ‖u_fp‖ := add_le_add le_rfl hstep
    have hu_le : ‖u_fp‖ ≤ 2 * (‖n₀‖ * |d| + (M_g / lam) * ε_val) := by linarith
    have hcoef : 2 * (‖n₀‖ * |d| + (M_g / lam) * ε_val) ≤ C_u0 * (|d| + ε_val) := by
      have hid : C_u0 * (|d| + ε_val) - 2 * (‖n₀‖ * |d| + (M_g / lam) * ε_val) =
          2 * ((M_g / lam + 1) * |d| + (‖n₀‖ + 1) * ε_val) := by
        dsimp only [C_u0]
        ring
      have hpos : 0 ≤ 2 * ((M_g / lam + 1) * |d| + (‖n₀‖ + 1) * ε_val) := by
        have h1 : 0 ≤ M_g / lam + 1 := by positivity
        have h2 : 0 ≤ ‖n₀‖ + 1 := by positivity
        have h3 : 0 ≤ (M_g / lam + 1) * |d| := mul_nonneg h1 (abs_nonneg d)
        have h4 : 0 ≤ (‖n₀‖ + 1) * ε_val := mul_nonneg h2 hε.1
        linarith
      linarith
    exact hu_le.trans hcoef
  have hu00_eq : ∀ t₀ : ℝ, u_shoot 0 t₀ 0 = 0 := by
    intro t₀
    simp only [u_shoot, h0_mem1, ↓reduceDIte]
    refine ((hTop_con 0 h0_mem1 (t₀, 0)).fixedPoint_unique ?_).symm
    refine BoundedContinuousFunction.ext fun σ ↦ ?_
    have hNem0 : Nem_s 0 h0_mem1 t₀ 0 = 0 := by
      refine BoundedContinuousFunction.ext fun τ ↦ ?_
      rw [FunLike.coe_zero, Pi.zero_apply]
      change Real.exp (-lam * min (τ : ℝ) T) •
        shootGraw X u_h g 0 t₀ (min (τ : ℝ) T)
          (TauCeti.radialRetraction r_cut (Real.exp (lam * min (τ : ℝ) T) • (0 : E))) = 0
      rw [smul_zero, TauCeti.radialRetraction_of_norm_eq_zero norm_zero,
        shootGraw_zero_zero, smul_zero]
    dsimp only [Top_s]
    rw [map_zero, zero_add, hNem0, map_zero]
  refine ⟨ε_shoot, hε_shoot_pos, δ_shoot, hδ_shoot_pos, C_shoot, hCshoot_pos, φ_shoot, ?_, ?_⟩
  · intro t₀ s
    dsimp only [φ_shoot]
    rw [hu00_eq t₀, FunLike.coe_zero, Pi.zero_apply, smul_zero, add_zero]
  · intro ε_val hε t₀ d hd
    have hε1 : ε_val ∈ Icc (0 : ℝ) 1 := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
    have hu_eq : ∀ t₀' d', u_shoot ε_val t₀' d' =
        ContractingWith.fixedPoint _ (hTop_con ε_val hε1 (t₀', d')) := by
      intro t₀' d'
      simp only [u_shoot, hε1, ↓reduceDIte]
    have hu0_eq : ∀ t₀' d', u_shoot 0 t₀' d' =
        ContractingWith.fixedPoint _ (hTop_con 0 h0_mem1 (t₀', d')) := by
      intro t₀' d'
      simp only [u_shoot, h0_mem1, ↓reduceDIte]
    let u_cur := ContractingWith.fixedPoint _ (hTop_con ε_val hε1 (t₀, d))
    have hcur_fix : Top_s ε_val hε1 ((t₀, d), u_cur) = u_cur :=
      (hTop_con ε_val hε1 (t₀, d)).fixedPoint_isFixedPt
    have hd_abs : |d| ≤ δ_shoot := abs_le.2 hd
    have hpart_init : φ_shoot ε_val t₀ d 0 = u_h 0 + d • n₀ := by
      dsimp only [φ_shoot]
      rw [Real.toNNReal_zero, NNReal.coe_zero, min_eq_left hT.le, mul_zero, Real.exp_zero,
        one_smul, hu_eq]
      change u_h 0 + u_cur 0 = u_h 0 + d • n₀
      rw [← hcur_fix]
      dsimp only [Top_s, HomOp, IntOp]
      rw [FunLike.coe_add, Pi.add_apply, bieleckiIntCLM_apply_zero, add_zero,
        homShootCLM_apply, NNReal.coe_zero, min_eq_left hT.le, mul_zero, Real.exp_zero, mul_one]
    have hpart_bd_raw : ∀ σ : ℝ≥0,
        ‖Real.exp (lam * min (σ : ℝ) T) • u_cur σ‖ ≤ C_s0 * (|d| + ε_val) ∧
        ‖Real.exp (lam * min (σ : ℝ) T) • u_cur σ‖ ≤ r_cut / 2 := by
      intro σ
      have hexp_le : Real.exp (lam * min (σ : ℝ) T) ≤ Real.exp (lam * T) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (min_le_right _ _) hlam_pos.le)
      have h1 : ‖Real.exp (lam * min (σ : ℝ) T) • u_cur σ‖ ≤ C_s0 * (|d| + ε_val) := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        calc Real.exp (lam * min (σ : ℝ) T) * ‖u_cur σ‖
            ≤ Real.exp (lam * T) * ‖u_cur‖ :=
              mul_le_mul hexp_le (u_cur.norm_coe_le_norm σ) (norm_nonneg _) (Real.exp_pos _).le
          _ ≤ Real.exp (lam * T) * (C_u0 * (|d| + ε_val)) :=
              mul_le_mul_of_nonneg_left (hu_norm_raw ε_val hε1 t₀ d) (Real.exp_pos _).le
          _ = C_s0 * (|d| + ε_val) := by
              dsimp only [C_s0]
              ring
      refine ⟨h1, ?_⟩
      have hd_le : |d| ≤ r_cut / (4 * C_s0) := hd_abs
      have hε_le : ε_val ≤ r_cut / (4 * C_s0) := hε.2.trans (min_le_right _ _)
      calc ‖Real.exp (lam * min (σ : ℝ) T) • u_cur σ‖
          ≤ C_s0 * (r_cut / (4 * C_s0) + r_cut / (4 * C_s0)) :=
            h1.trans (mul_le_mul_of_nonneg_left (add_le_add hd_le hε_le) hCs0_pos.le)
        _ = r_cut / 2 := by
            field_simp [hCs0_pos.ne']
            ring
    have hpart_bd : ∀ s ∈ Icc 0 T,
        ‖φ_shoot ε_val t₀ d s - u_h s‖ ≤ C_shoot * (|d| + ε_val) ∧
        ‖φ_shoot ε_val t₀ d s - u_h s‖ ≤ r_bound := by
      intro s _
      dsimp only [φ_shoot]
      rw [add_sub_cancel_left, hu_eq]
      exact ⟨(hpart_bd_raw s.toNNReal).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (add_nonneg (abs_nonneg d) hε.1)),
        (hpart_bd_raw s.toNNReal).2.trans ((by linarith : r_cut / 2 ≤ r_cut).trans
          (min_le_left _ _))⟩
    have hpart_ode : ∀ s ∈ Icc 0 T,
        HasDerivWithinAt (φ_shoot ε_val t₀ d)
          (X (φ_shoot ε_val t₀ d s) + ε_val • g (s + t₀) (φ_shoot ε_val t₀ d s))
          (Icc 0 T) s := by
      intro s hs
      let f_int : ℝ → E := fun τ ↦
        Real.exp (lam * τ) • (Nem_s ε_val hε1 t₀ u_cur) τ.toNNReal
      have hf_cont : Continuous f_int :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
          ((Nem_s ε_val hε1 t₀ u_cur).continuous.comp continuous_real_toNNReal)
      let Φ_sm : ℝ → E := fun τ ↦ u_h τ + d • n₀ + ∫ r in (0 : ℝ)..τ, f_int r
      have hΦ_deriv : HasDerivAt Φ_sm (X (u_h s) + f_int s) s := by
        have h1 := (hu_sol s).add_const (d • n₀)
        have h2 := (hf_cont.integral_hasStrictDerivAt 0 s).hasDerivAt
        exact h1.add h2
      have heq_on : EqOn (φ_shoot ε_val t₀ d) Φ_sm (Icc 0 T) := by
        intro τ hτ
        dsimp only [φ_shoot]
        rw [Real.coe_toNNReal τ hτ.1, min_eq_left hτ.2, hu_eq]
        have h := congrArg (fun u : ℝ≥0 →ᵇ E ↦ u τ.toNNReal) hcur_fix.symm
        dsimp only [Top_s, HomOp, IntOp] at h
        rw [FunLike.coe_add, Pi.add_apply, homShootCLM_apply,
          bieleckiIntCLM_apply, Real.coe_toNNReal τ hτ.1, min_eq_left hτ.2] at h
        dsimp only [Φ_sm]
        rw [h, smul_add, smul_smul, smul_smul]
        have hexp_cancel : Real.exp (lam * τ) * Real.exp (-lam * τ) = 1 := by
          rw [← Real.exp_add, show lam * τ + -lam * τ = 0 by ring, Real.exp_zero]
        have hexp_d : Real.exp (lam * τ) * (d * Real.exp (-lam * τ)) = d := by
          calc Real.exp (lam * τ) * (d * Real.exp (-lam * τ))
              = d * (Real.exp (lam * τ) * Real.exp (-lam * τ)) := by ring
            _ = d * 1 := by rw [hexp_cancel]
            _ = d := mul_one d
        rw [hexp_d, hexp_cancel, one_smul]
        abel
      have hd_within := hΦ_deriv.hasDerivWithinAt.congr heq_on (heq_on hs)
      refine hd_within.congr_deriv ?_
      have hφs_eq : φ_shoot ε_val t₀ d s =
          u_h s + Real.exp (lam * s) • u_shoot ε_val t₀ d s.toNNReal := by
        dsimp only [φ_shoot]
        rw [Real.coe_toNNReal s hs.1, min_eq_left hs.2]
      have hf_s : f_int s = shootGraw X u_h g ε_val t₀ s
          (Real.exp (lam * s) • u_shoot ε_val t₀ d s.toNNReal) := by
        dsimp only [f_int]
        change Real.exp (lam * s) •
          (Real.exp (-lam * min (s.toNNReal : ℝ) T) •
            G_cut ε_val t₀ (min (s.toNNReal : ℝ) T)
              (Real.exp (lam * min (s.toNNReal : ℝ) T) • u_cur s.toNNReal)) = _
        rw [Real.coe_toNNReal s hs.1, min_eq_left hs.2, smul_smul, ← Real.exp_add,
          show lam * s + -lam * s = 0 by ring, Real.exp_zero, one_smul]
        dsimp only [G_cut]
        have hbd_s := (hpart_bd_raw s.toNNReal).2
        rw [Real.coe_toNNReal s hs.1, min_eq_left hs.2] at hbd_s
        rw [TauCeti.radialRetraction_of_norm_le (hbd_s.trans (by linarith)), hu_eq]
      rw [hf_s, hφs_eq]
      dsimp only [shootGraw]
      abel
    have hexists_fderiv : ∀ ε' (hε' : ε' ∈ Icc (0 : ℝ) 1) (t₀' d' : ℝ),
        (∀ σ : ℝ≥0, ‖Real.exp (lam * min (σ : ℝ) T) •
          (ContractingWith.fixedPoint _ (hTop_con ε' hε' (t₀', d'))) σ‖ ≤ r_cut / 2) →
        ∃ (v_t0' : ℝ≥0 →ᵇ E)
          (φ_x' : ℝ≥0 →ᵇ (E →L[ℝ] E))
          (Du' : (ℝ × ℝ) →L[ℝ] (ℝ≥0 →ᵇ E)),
          (∀ σ : ℝ≥0, v_t0' σ = Real.exp (-lam * min (σ : ℝ) T) •
            shootGDt₀ u_h g ε' t₀' (min (σ : ℝ) T)
              (Real.exp (lam * min (σ : ℝ) T) •
                (ContractingWith.fixedPoint _ (hTop_con ε' hε' (t₀', d'))) σ)) ∧
          (∀ σ : ℝ≥0, φ_x' σ = shootGDx X u_h g ε' t₀' (min (σ : ℝ) T)
            (Real.exp (lam * min (σ : ℝ) T) •
              (ContractingWith.fixedPoint _ (hTop_con ε' hε' (t₀', d'))) σ)) ∧
          HasFDerivAt (fun p : ℝ × ℝ ↦
            ContractingWith.fixedPoint _ (hTop_con ε' hε' p)) Du' (t₀', d') ∧
          (∀ δt₀ δd : ℝ, Du' (δt₀, δd) =
            HomOp δd +
              IntOp (δt₀ • v_t0' + BoundedContinuousFunction.applyCLM φ_x' (Du' (δt₀, δd)))) ∧
          (∀ δt₀ δd : ℝ,
            ‖Du' (δt₀, δd)‖ ≤ 2 * (‖n₀‖ + M_g / lam + 1) * (|δd| + ε' * |δt₀|)) := by
      intro ε' hε' t₀' d' hu'_bd
      let u' := ContractingWith.fixedPoint _ (hTop_con ε' hε' (t₀', d'))
      have hr_c : Continuous (fun σ : ℝ≥0 ↦ min (σ : ℝ) T) :=
        NNReal.continuous_coe.min continuous_const
      have hux'_c : Continuous (fun σ : ℝ≥0 ↦
          u_h (min (σ : ℝ) T) + Real.exp (lam * min (σ : ℝ) T) • u' σ) :=
        (hu_cont.comp hr_c).add
          ((Real.continuous_exp.comp (continuous_const.mul hr_c)).smul u'.continuous)
      have hux'_U : ∀ σ : ℝ≥0,
          u_h (min (σ : ℝ) T) + Real.exp (lam * min (σ : ℝ) T) • u' σ ∈ U := by
        intro σ
        refine hu_mem (min (σ : ℝ) T) ?_
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        have hrc : r_cut ≤ δ₀ / 2 := min_le_right _ _
        exact (hu'_bd σ).trans (by linarith)
      have hux'_V : ∀ σ : ℝ≥0,
          u_h (min (σ : ℝ) T) + Real.exp (lam * min (σ : ℝ) T) • u' σ ∈ V :=
        fun σ ↦ hUV (subset_closure (hux'_U σ))
      have hdX_c1 : ContDiffOn ℝ 1 (fderiv ℝ X) V := hX_c2.fderiv_of_isOpen hV_open (by norm_num)
      have hUV_open : IsOpen ((Set.univ : Set ℝ) ×ˢ V) := isOpen_univ.prod hV_open
      have hdg_c1 : ContDiffOn ℝ 1 (fderiv ℝ (Function.uncurry g)) (Set.univ ×ˢ V) :=
        hg_smooth.fderiv_of_isOpen hUV_open (by norm_num)
      have hdX_c := hdX_c1.continuousOn.comp_continuous hux'_c hux'_V
      have ht'_c : Continuous (fun σ : ℝ≥0 ↦ min (σ : ℝ) T + t₀') :=
        hr_c.add continuous_const
      have hdg_c := hdg_c1.continuousOn.comp_continuous
        (ht'_c.prodMk hux'_c) (fun σ ↦ ⟨trivial, hux'_V σ⟩)
      have hv_t0_cont : Continuous (fun σ : ℝ≥0 ↦ Real.exp (-lam * min (σ : ℝ) T) •
          shootGDt₀ u_h g ε' t₀' (min (σ : ℝ) T) (Real.exp (lam * min (σ : ℝ) T) • u' σ)) :=
        (Real.continuous_exp.comp (continuous_const.mul hr_c)).smul
          ((hdg_c.clm_apply continuous_const).const_smul ε')
      have hv_t0_bd : ∀ σ : ℝ≥0, ‖Real.exp (-lam * min (σ : ℝ) T) •
          shootGDt₀ u_h g ε' t₀' (min (σ : ℝ) T) (Real.exp (lam * min (σ : ℝ) T) • u' σ)‖ ≤
          ε' * M_g := by
        intro σ
        have hexp1 : Real.exp (-lam * min (σ : ℝ) T) ≤ 1 :=
          Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith)
              (le_min σ.val_nonneg hT.le))
        dsimp only [shootGDt₀]
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
          Real.norm_of_nonneg hε'.1]
        have h10 : ‖((1 : ℝ), (0 : E))‖ ≤ 1 := by
          rw [Prod.norm_def, Real.norm_eq_abs, abs_one, norm_zero]
          exact max_le le_rfl zero_le_one
        have hdg_n : ‖fderiv ℝ (Function.uncurry g)
            (min (σ : ℝ) T + t₀',
              u_h (min (σ : ℝ) T) + Real.exp (lam * min (σ : ℝ) T) • u' σ) (1, 0)‖ ≤ M_g :=
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hg_d1 _ _ (hux'_U σ)) h10 (norm_nonneg _) hMg)).trans_eq (mul_one M_g)
        calc Real.exp (-lam * min (σ : ℝ) T) * (ε' * ‖_‖)
            ≤ 1 * (ε' * M_g) :=
              mul_le_mul hexp1 (mul_le_mul_of_nonneg_left hdg_n hε'.1)
                (mul_nonneg hε'.1 (norm_nonneg _)) zero_le_one
          _ = ε' * M_g := one_mul _
      let v_t0' : ℝ≥0 →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroup
        (fun σ : ℝ≥0 ↦ Real.exp (-lam * min (σ : ℝ) T) •
          shootGDt₀ u_h g ε' t₀' (min (σ : ℝ) T) (Real.exp (lam * min (σ : ℝ) T) • u' σ))
        hv_t0_cont (ε' * M_g) hv_t0_bd
      have hφx_cont : Continuous (fun σ : ℝ≥0 ↦ shootGDx X u_h g ε' t₀' (min (σ : ℝ) T)
          (Real.exp (lam * min (σ : ℝ) T) • u' σ)) := by
        let preInr := (ContinuousLinearMap.compSL E (ℝ × E) E
          (RingHom.id ℝ) (RingHom.id ℝ)).flip (ContinuousLinearMap.inr ℝ ℝ E)
        exact hdX_c.add ((preInr.continuous.comp hdg_c).const_smul ε')
      have hφx_bd : ∀ σ : ℝ≥0, ‖shootGDx X u_h g ε' t₀' (min (σ : ℝ) T)
          (Real.exp (lam * min (σ : ℝ) T) • u' σ)‖ ≤ L_0 :=
        fun σ ↦ hGDx_bd ε' hε' t₀' (min (σ : ℝ) T) _
          (mem_closedBall_zero_iff.2 ((hu'_bd σ).trans (by linarith)))
      let φ_x' : ℝ≥0 →ᵇ (E →L[ℝ] E) :=
        BoundedContinuousFunction.ofNormedAddCommGroup
          (fun σ : ℝ≥0 ↦ shootGDx X u_h g ε' t₀' (min (σ : ℝ) T)
            (Real.exp (lam * min (σ : ℝ) T) • u' σ)) hφx_cont L_0 hφx_bd
      let A_Nem_p : (ℝ × ℝ) →L[ℝ] (ℝ≥0 →ᵇ E) :=
        ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) v_t0'
      let A_Nem_u : (ℝ≥0 →ᵇ E) →L[ℝ] (ℝ≥0 →ᵇ E) :=
        BoundedContinuousFunction.applyCLM φ_x'
      let A_P' : (ℝ × ℝ) →L[ℝ] (ℝ≥0 →ᵇ E) :=
        HomOp.comp (ContinuousLinearMap.snd ℝ ℝ ℝ) + IntOp.comp A_Nem_p
      let A_X' : (ℝ≥0 →ᵇ E) →L[ℝ] (ℝ≥0 →ᵇ E) := IntOp.comp A_Nem_u
      have hAX'_norm : ‖A_X'‖ ≤ (1 / 2 : ℝ≥0) := by
        rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
        have hφ_norm : ‖φ_x'‖ ≤ L_0 :=
          (BoundedContinuousFunction.norm_le hL0_pos.le).2 hφx_bd
        have hAu_norm : ‖A_Nem_u‖ ≤ L_0 :=
          (BoundedContinuousFunction.norm_applyCLM_apply_le φ_x').trans hφ_norm
        calc ‖IntOp.comp A_Nem_u‖ ≤ ‖IntOp‖ * ‖A_Nem_u‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (1 / lam) * L_0 := mul_le_mul hInt_norm hAu_norm (norm_nonneg _) (by positivity)
          _ = 1 / 4 := by
              dsimp only [lam]
              field_simp [hL0_pos.ne']
          _ ≤ 1 / 2 := by norm_num
      let L_G2 : ℝ := M_X + 2 * M_g + 1
      have hLG2_pos : 0 < L_G2 := by positivity
      let K_sq : ℝ := L_G2 * (1 + Real.exp (lam * T)) ^ 2
      have hKsq_pos : 0 < K_sq := by positivity
      have hNem_fderiv : HasFDerivAt
          (fun pu : (ℝ × ℝ) × (ℝ≥0 →ᵇ E) ↦ Nem_s ε' hε' pu.1.1 pu.2)
          (A_Nem_p.coprod A_Nem_u) ((t₀', d'), u') := by
        rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
        intro c hc
        let δ_step : ℝ := min ((r_cut / 8) * Real.exp (-lam * T)) (c / K_sq)
        have hδ_pos : 0 < δ_step :=
          lt_min (mul_pos (div_pos hr_cut_pos (by norm_num)) (Real.exp_pos _)) (div_pos hc hKsq_pos)
        filter_upwards [ball_mem_nhds (0 : (ℝ × ℝ) × (ℝ≥0 →ᵇ E)) hδ_pos] with dp hdp
        rw [mem_ball_zero_iff] at hdp
        rcases dp with ⟨⟨δt₀, δd⟩, δu⟩
        have hδt₀_lt : |δt₀| < δ_step :=
          (le_max_left |δt₀| |δd|).trans_lt ((le_max_left _ _).trans_lt hdp)
        have hδu_lt : ‖δu‖ < δ_step := (le_max_right _ _).trans_lt hdp
        have hdp_le_c : K_sq * ‖((δt₀, δd), δu)‖ ≤ c := by
          have h1 : ‖((δt₀, δd), δu)‖ ≤ c / K_sq := hdp.le.trans (min_le_right _ _)
          exact (mul_le_mul_of_nonneg_left h1 hKsq_pos.le).trans_eq (mul_div_cancel₀ c hKsq_pos.ne')
        refine (BoundedContinuousFunction.norm_le (mul_nonneg hc.le (norm_nonneg _))).2 fun σ ↦ ?_
        let r := min (σ : ℝ) T
        have hr_nn : 0 ≤ r := le_min σ.val_nonneg hT.le
        have hr_le : r ≤ T := min_le_right _ _
        dsimp only [A_Nem_p, A_Nem_u]
        simp only [Prod.fst_add, Prod.snd_add, ContinuousLinearMap.coprod_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', FunLike.coe_sub,
          FunLike.coe_add, FunLike.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
          BoundedContinuousFunction.applyCLM_apply]
        dsimp only [Nem_s, v_t0', φ_x']
        simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, FunLike.coe_add,
          Pi.add_apply]
        change ‖Real.exp (-lam * r) • G_cut ε' (t₀' + δt₀) r (Real.exp (lam * r) • (u' σ + δu σ)) -
          Real.exp (-lam * r) • G_cut ε' t₀' r (Real.exp (lam * r) • u' σ) -
          (δt₀ • (Real.exp (-lam * r) • shootGDt₀ u_h g ε' t₀' r (Real.exp (lam * r) • u' σ)) +
            shootGDx X u_h g ε' t₀' r (Real.exp (lam * r) • u' σ) (δu σ))‖ ≤
          c * ‖((δt₀, δd), δu)‖
        let x₀ := Real.exp (lam * r) • u' σ
        let δx := Real.exp (lam * r) • δu σ
        have hx₀_n : ‖x₀‖ ≤ r_cut / 2 := hu'_bd σ
        have hδx_n : ‖δx‖ ≤ r_cut / 8 := by
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          have hexp_r : Real.exp (lam * r) ≤ Real.exp (lam * T) :=
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hr_le hlam_pos.le)
          have hdu_n : ‖δu σ‖ ≤ (r_cut / 8) * Real.exp (-lam * T) :=
            ((δu.norm_coe_le_norm σ).trans hδu_lt.le).trans (min_le_left _ _)
          exact (mul_le_mul hexp_r hdu_n (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by
            rw [mul_left_comm, ← Real.exp_add, show lam * T + -lam * T = 0 by ring,
              Real.exp_zero, mul_one])
        have hsum_n : ‖x₀ + δx‖ ≤ r_cut :=
          (norm_add_le _ _).trans ((add_le_add hx₀_n hδx_n).trans (by linarith))
        have hfactor :
            Real.exp (-lam * r) • G_cut ε' (t₀' + δt₀) r (Real.exp (lam * r) • (u' σ + δu σ)) -
            Real.exp (-lam * r) • G_cut ε' t₀' r (Real.exp (lam * r) • u' σ) -
            (δt₀ • (Real.exp (-lam * r) • shootGDt₀ u_h g ε' t₀' r (Real.exp (lam * r) • u' σ)) +
              shootGDx X u_h g ε' t₀' r (Real.exp (lam * r) • u' σ) (δu σ)) =
            Real.exp (-lam * r) • (shootGraw X u_h g ε' (t₀' + δt₀) r (x₀ + δx) -
              shootGraw X u_h g ε' t₀' r x₀ -
              (δt₀ • shootGDt₀ u_h g ε' t₀' r x₀ + shootGDx X u_h g ε' t₀' r x₀ δx)) := by
          have hexp_dx : Real.exp (-lam * r) • (shootGDx X u_h g ε' t₀' r x₀ δx) =
              shootGDx X u_h g ε' t₀' r x₀ (δu σ) := by
            dsimp only [δx]
            rw [map_smul, smul_smul, ← Real.exp_add,
              show -lam * r + lam * r = 0 by ring, Real.exp_zero, one_smul]
          have hadd_x : Real.exp (lam * r) • (u' σ + δu σ) = x₀ + δx := smul_add _ _ _
          dsimp only [G_cut]
          rw [hadd_x, TauCeti.radialRetraction_of_norm_le hsum_n,
            TauCeti.radialRetraction_of_norm_le (hx₀_n.trans (by linarith))]
          change Real.exp (-lam * r) • shootGraw X u_h g ε' (t₀' + δt₀) r (x₀ + δx) -
            Real.exp (-lam * r) • shootGraw X u_h g ε' t₀' r x₀ -
            (δt₀ • (Real.exp (-lam * r) • shootGDt₀ u_h g ε' t₀' r x₀) +
              shootGDx X u_h g ε' t₀' r x₀ (δu σ)) = _
          rw [← hexp_dx, smul_comm δt₀ (Real.exp (-lam * r)),
            ← smul_add (Real.exp (-lam * r)), ← smul_sub, ← smul_sub]
        rw [hfactor, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hexp1 : Real.exp (-lam * r) ≤ 1 :=
          Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) hr_nn)
        have hball_δ : ∀ q ∈ closedBall (t₀', x₀) (r_cut / 4), q.2 ∈ closedBall (0 : E) δ₀ := by
          intro q hq
          rw [mem_closedBall_zero_iff]
          have hdq : ‖q - (t₀', x₀)‖ ≤ r_cut / 4 := by
            simpa [mem_closedBall, dist_eq_norm] using hq
          have hrc_le : r_cut ≤ δ₀ / 2 := min_le_right _ _
          calc ‖q.2‖ = ‖x₀ + (q.2 - x₀)‖ := by abel_nf
            _ ≤ ‖x₀‖ + ‖q.2 - x₀‖ := norm_add_le _ _
            _ ≤ r_cut / 2 + r_cut / 4 := add_le_add hx₀_n ((le_max_right _ _).trans hdq)
            _ ≤ δ₀ := by linarith
        have hpt_in : (t₀' + δt₀, x₀ + δx) ∈ closedBall (t₀', x₀) (r_cut / 4) := by
          rw [mem_closedBall, dist_eq_norm, Prod.mk_sub_mk, add_sub_cancel_left,
            add_sub_cancel_left, Prod.norm_def, Real.norm_eq_abs]
          have ht_le : |δt₀| ≤ r_cut / 8 := by
            have h1 : |δt₀| ≤ (r_cut / 8) * Real.exp (-lam * T) :=
              hδt₀_lt.le.trans (min_le_left _ _)
            have hexp_T : Real.exp (-lam * T) ≤ 1 :=
              Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) hT.le)
            exact h1.trans ((mul_le_mul_of_nonneg_left hexp_T
              (div_nonneg hr_cut_pos.le (by norm_num))).trans_eq (mul_one _))
          exact max_le (ht_le.trans (by linarith)) (hδx_n.trans (by linarith))
        have hsq := norm_image_sub_fderiv_le_sq
          (f := fun q : ℝ × E ↦ shootGraw X u_h g ε' q.1 r q.2)
          (f' := fun q ↦ (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
            (shootGDt₀ u_h g ε' q.1 r q.2)).coprod (shootGDx X u_h g ε' q.1 r q.2))
          (x₀ := (t₀', x₀)) (R := r_cut / 4) (L := L_G2) hLG2_pos.le
          (fun q hq ↦
            hasFDerivAt_shootGraw hV_open hUV hX_c2 hu_mem hg_smooth ε' q.1 r (hball_δ q hq))
          (fun q hq ↦ by
            rcases q with ⟨t₁, x₁⟩
            have hx₁_δ : u_h r + x₁ ∈ closedBall (u_h r) δ₀ := by
              rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
              exact mem_closedBall_zero_iff.1 (hball_δ (t₁, x₁) hq)
            have hx₀_δ : u_h r + x₀ ∈ closedBall (u_h r) δ₀ := by
              rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
              exact mem_closedBall_zero_iff.1
                (hball_δ (t₀', x₀) (mem_closedBall_self (div_nonneg hr_cut_pos.le (by norm_num))))
            have hdg_lip := fderiv_uncurry_perturbation_sub_le hV_open hUV hg_smooth hMg
              hg_d2 (hu_mem r) (t₁ := r + t₁) (t₂ := r + t₀') hx₁_δ hx₀_δ
            rw [show (r + t₁) - (r + t₀') = t₁ - t₀' by ring, add_sub_add_left_eq_sub] at hdg_lip
            have hdX_lip := fderiv_vectorField_sub_le hV_open hUV hX_c2 hMX hX_d2 (hu_mem r)
              hx₁_δ hx₀_δ
            rw [add_sub_add_left_eq_sub] at hdX_lip
            let qn := ‖(t₁, x₁) - (t₀', x₀)‖
            have ht_q : |t₁ - t₀'| ≤ qn := le_max_left _ _
            have hx_q : ‖x₁ - x₀‖ ≤ qn := le_max_right _ _
            have hdg_qn : ‖fderiv ℝ (Function.uncurry g) (r + t₁, u_h r + x₁) -
                fderiv ℝ (Function.uncurry g) (r + t₀', u_h r + x₀)‖ ≤ 2 * M_g * qn :=
              (hdg_lip.trans (mul_le_mul_of_nonneg_left (add_le_add ht_q hx_q) hMg)).trans_eq
                (by ring)
            refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hLG2_pos.le (norm_nonneg _))
              fun dv ↦ ?_
            rcases dv with ⟨dt, dx⟩
            have hdx_le : ‖dx‖ ≤ ‖(dt, dx)‖ := le_max_right _ _
            have happ :
                (((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
                  (shootGDt₀ u_h g ε' t₁ r x₁)).coprod (shootGDx X u_h g ε' t₁ r x₁)) -
                ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
                  (shootGDt₀ u_h g ε' t₀' r x₀)).coprod (shootGDx X u_h g ε' t₀' r x₀)))
                  (dt, dx) =
                (fderiv ℝ X (u_h r + x₁) - fderiv ℝ X (u_h r + x₀)) dx +
                  ε' • ((fderiv ℝ (Function.uncurry g) (r + t₁, u_h r + x₁) -
                    fderiv ℝ (Function.uncurry g) (r + t₀', u_h r + x₀)) (dt, dx)) := by
              have hp_dv : dt • ((1 : ℝ), (0 : E)) + (0, dx) = (dt, dx) :=
                Prod.ext (by simp) (by simp)
              simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.coprod_apply,
                ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
                ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, shootGDt₀, shootGDx]
              rw [← hp_dv, map_add (fderiv ℝ (Function.uncurry g) (r + t₁, u_h r + x₁)),
                map_smul (fderiv ℝ (Function.uncurry g) (r + t₁, u_h r + x₁)),
                map_add (fderiv ℝ (Function.uncurry g) (r + t₀', u_h r + x₀)),
                map_smul (fderiv ℝ (Function.uncurry g) (r + t₀', u_h r + x₀)),
                smul_sub, smul_add, smul_add, smul_comm ε' dt, smul_comm ε' dt]
              abel
            rw [happ]
            have ht1 : ‖(fderiv ℝ X (u_h r + x₁) - fderiv ℝ X (u_h r + x₀)) dx‖ ≤
                M_X * qn * ‖(dt, dx)‖ :=
              ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul (hdX_lip.trans (mul_le_mul_of_nonneg_left hx_q hMX))
                  hdx_le (norm_nonneg _) (mul_nonneg hMX (norm_nonneg _)))).trans_eq (by ring)
            have ht2 : ‖ε' • ((fderiv ℝ (Function.uncurry g) (r + t₁, u_h r + x₁) -
                fderiv ℝ (Function.uncurry g) (r + t₀', u_h r + x₀)) (dt, dx))‖ ≤
                2 * M_g * qn * ‖(dt, dx)‖ := by
              rw [norm_smul, Real.norm_of_nonneg hε'.1]
              have h1 : ‖(fderiv ℝ (Function.uncurry g) (r + t₁, u_h r + x₁) -
                  fderiv ℝ (Function.uncurry g) (r + t₀', u_h r + x₀)) (dt, dx)‖ ≤
                  2 * M_g * qn * ‖(dt, dx)‖ :=
                (ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right hdg_qn (norm_nonneg _))
              exact (mul_le_mul hε'.2 h1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
            have hcoef_lg : M_X + 2 * M_g ≤ L_G2 := by
              dsimp only [L_G2]
              linarith
            exact (((norm_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by ring)).trans
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hcoef_lg (norm_nonneg _)) (norm_nonneg _)))
          hpt_in
        have hsub_pt : (t₀' + δt₀, x₀ + δx) - (t₀', x₀) = (δt₀, δx) :=
          Prod.ext (by simp) (by simp)
        rw [hsub_pt] at hsq
        simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.id_apply] at hsq
        have hnorm_dp : ‖(δt₀, δx)‖ ≤ (1 + Real.exp (lam * T)) * ‖((δt₀, δd), δu)‖ := by
          rw [Prod.norm_def]
          have h1 : |δt₀| ≤ (1 + Real.exp (lam * T)) * ‖((δt₀, δd), δu)‖ :=
            (one_mul |δt₀|).symm.trans_le (mul_le_mul (by linarith [Real.exp_pos (lam * T)])
              ((le_max_left |δt₀| |δd|).trans (le_max_left _ _)) (abs_nonneg _) (by positivity))
          have h2 : ‖δx‖ ≤ (1 + Real.exp (lam * T)) * ‖((δt₀, δd), δu)‖ := by
            dsimp only [δx]
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
            have hexp_r : Real.exp (lam * r) ≤ 1 + Real.exp (lam * T) :=
              (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hr_le hlam_pos.le)).trans
                (by linarith)
            exact mul_le_mul hexp_r ((δu.norm_coe_le_norm σ).trans (le_max_right _ _))
              (norm_nonneg _) (by positivity)
          simpa [Real.norm_eq_abs] using max_le h1 h2
        have hsq2 : L_G2 * ‖(δt₀, δx)‖ ^ 2 ≤ K_sq * ‖((δt₀, δd), δu)‖ ^ 2 :=
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_dp 2)
            hLG2_pos.le).trans_eq (by dsimp only [K_sq]; ring)
        calc Real.exp (-lam * r) * ‖_‖
            ≤ 1 * (K_sq * ‖((δt₀, δd), δu)‖ ^ 2) :=
              mul_le_mul hexp1 (hsq.trans hsq2) (norm_nonneg _) zero_le_one
          _ = (K_sq * ‖((δt₀, δd), δu)‖) * ‖((δt₀, δd), δu)‖ := by ring
          _ ≤ c * ‖((δt₀, δd), δu)‖ := mul_le_mul_of_nonneg_right hdp_le_c (norm_nonneg _)
      have hTop_fderiv : HasFDerivAt (Top_s ε' hε') (A_P'.coprod A_X') ((t₀', d'), u') := by
        have h1 := (HomOp.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).hasFDerivAt.comp
          ((t₀', d'), u') (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ≥0 →ᵇ E)).hasFDerivAt
        have h2 := IntOp.hasFDerivAt.comp ((t₀', d'), u') hNem_fderiv
        exact (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun dp ↦ by
          rcases dp with ⟨⟨δt₀, δd⟩, δu⟩
          simp only [A_P', A_X', add_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.coprod_apply, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.coe_snd', map_add]
          abel)
      have hTop_p_deriv : HasFDerivAt (fun p : ℝ × ℝ ↦ Top_s ε' hε' (p, u')) A_P' (t₀', d') := by
        have hd := hTop_fderiv.comp (t₀', d') (hasFDerivAt_prodMk_left (𝕜 := ℝ) (t₀', d') u')
        exact hd.congr_fderiv (ContinuousLinearMap.ext fun dp ↦ by
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
            ContinuousLinearMap.coprod_apply, map_zero, add_zero])
      have hlip_p : ∀ᶠ p in 𝓝 (t₀', d'),
          ‖Top_s ε' hε' (p, u') - Top_s ε' hε' ((t₀', d'), u')‖ ≤
            (‖A_P'‖ + 1) * ‖p - (t₀', d')‖ := by
        have ho := Asymptotics.isLittleO_iff.1
          (hasFDerivAt_iff_isLittleO_nhds_zero.1 hTop_p_deriv) zero_lt_one
        have hshift : Tendsto (fun dp : ℝ × ℝ ↦ dp - (t₀', d')) (𝓝 (t₀', d')) (𝓝 0) := by
          have h0 := (tendsto_id (x := 𝓝 (t₀', d'))).sub (tendsto_const_nhds (x := (t₀', d')))
          rwa [sub_self] at h0
        filter_upwards [hshift.eventually ho] with p hp
        have hpt : (t₀', d') + (p - (t₀', d')) = p := add_sub_cancel _ _
        change ‖Top_s ε' hε' ((t₀', d') + (p - (t₀', d')), u') -
          Top_s ε' hε' ((t₀', d'), u') - A_P' (p - (t₀', d'))‖ ≤ 1 * ‖p - (t₀', d')‖ at hp
        rw [hpt, one_mul] at hp
        calc ‖Top_s ε' hε' (p, u') - Top_s ε' hε' ((t₀', d'), u')‖
            ≤ ‖A_P' (p - (t₀', d'))‖ +
                ‖Top_s ε' hε' (p, u') - Top_s ε' hε' ((t₀', d'), u') -
                  A_P' (p - (t₀', d'))‖ := norm_le_insert' _ _
          _ ≤ ‖A_P'‖ * ‖p - (t₀', d')‖ + ‖p - (t₀', d')‖ := add_le_add (A_P'.le_opNorm _) hp
          _ = (‖A_P'‖ + 1) * ‖p - (t₀', d')‖ := by ring
      obtain ⟨Du', hDu'_deriv, hDu'_fix, hDu'_norm⟩ := hasFDerivAt_fixedPoint_of_contracting
        (hT := hTop_con ε' hε') (add_nonneg (norm_nonneg _) zero_le_one)
        hlip_p hAX'_norm hTop_fderiv
      refine ⟨v_t0', φ_x', Du', fun _ ↦ rfl, fun _ ↦ rfl, hDu'_deriv,
        fun δt₀ δd ↦ ?_, fun δt₀ δd ↦ ?_⟩
      · have hf := hDu'_fix (δt₀, δd)
        dsimp only [A_P', A_X', A_Nem_p, A_Nem_u] at hf
        simpa only [add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.coe_fst', ← map_add IntOp, add_assoc] using hf
      · have hAP_bd : ‖A_P' (δt₀, δd)‖ ≤ (‖n₀‖ + M_g / lam + 1) * (|δd| + ε' * |δt₀|) := by
          dsimp only [A_P', A_Nem_p]
          simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
            ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst']
          have h1 : ‖HomOp δd‖ ≤ ‖n₀‖ * |δd| := by
            simpa [Real.norm_eq_abs] using (HomOp.le_opNorm δd).trans
              (mul_le_mul_of_nonneg_right (norm_homShootCLM_le T lam hT.le hlam_pos n₀)
                (norm_nonneg δd))
          have hv_n : ‖v_t0'‖ ≤ ε' * M_g :=
            (BoundedContinuousFunction.norm_le (mul_nonneg hε'.1 hMg)).2 hv_t0_bd
          have h2 : ‖IntOp (δt₀ • v_t0')‖ ≤ (M_g / lam) * (ε' * |δt₀|) := by
            rw [map_smul, norm_smul, Real.norm_eq_abs]
            exact (mul_le_mul_of_nonneg_left ((IntOp.le_opNorm _).trans
              (mul_le_mul hInt_norm hv_n (norm_nonneg _) (by positivity)))
                (abs_nonneg δt₀)).trans_eq (by ring)
          have h1' : ‖n₀‖ * |δd| ≤ (‖n₀‖ + M_g / lam + 1) * |δd| :=
            mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ M_g / lam + 1 by positivity])
              (abs_nonneg δd)
          have h2' : (M_g / lam) * (ε' * |δt₀|) ≤
              (‖n₀‖ + M_g / lam + 1) * (ε' * |δt₀|) :=
            mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ ‖n₀‖ + 1 by positivity])
              (mul_nonneg hε'.1 (abs_nonneg δt₀))
          have hcoef : ‖n₀‖ * |δd| + (M_g / lam) * (ε' * |δt₀|) ≤
              (‖n₀‖ + M_g / lam + 1) * (|δd| + ε' * |δt₀|) :=
            ((add_le_add h1' h2').trans_eq (mul_add _ _ _).symm)
          exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans hcoef
        have hn := hDu'_norm (δt₀, δd)
        rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
          show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hn
        exact (hn.trans (div_le_div_of_nonneg_right hAP_bd (by norm_num))).trans_eq (by ring)
    obtain ⟨_, φ_x, Du, _, hφx_eq, hDu_fp, hDu_id, hDu_norm⟩ :=
      hexists_fderiv ε_val hε1 t₀ d (fun σ ↦ (hpart_bd_raw σ).2)
    have hDu_shoot : HasFDerivAt (fun p : ℝ × ℝ ↦ u_shoot ε_val p.1 p.2) Du (t₀, d) :=
      hDu_fp.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ hu_eq p.1 p.2)
    let Dφ : (ℝ × ℝ) →L[ℝ] (ℝ≥0 →ᵇ E) := UnwOp.comp Du
    have hDφ_deriv : ∀ ε_c : ℝ, ∀ Du_c : (ℝ × ℝ) →L[ℝ] (ℝ≥0 →ᵇ E),
        ∀ p₀ : ℝ × ℝ,
        HasFDerivAt (fun p : ℝ × ℝ ↦ u_shoot ε_c p.1 p.2) Du_c p₀ →
        ∀ s : ℝ,
        HasFDerivAt (fun p : ℝ × ℝ ↦ φ_shoot ε_c p.1 p.2 s)
          ((BoundedContinuousFunction.evalCLM ℝ s.toNNReal).comp (UnwOp.comp Du_c)) p₀ := by
      intro ε_c Du_c p₀ hDu_c s
      have hev := ((BoundedContinuousFunction.evalCLM ℝ s.toNNReal).hasFDerivAt.comp p₀
        (UnwOp.hasFDerivAt.comp p₀ hDu_c))
      refine (hev.const_add (u_h s)).congr_fderiv (ContinuousLinearMap.ext fun dp ↦ ?_)
      rfl
    refine ⟨hpart_init, hpart_bd, hpart_ode, Dφ,
      fun s _ ↦ hDφ_deriv ε_val Du (t₀, d) hDu_shoot s,
      fun δt₀ δd σ ↦ ?_,
      fun Dφ₀ hDφ₀ ↦ ?_⟩
    · change ‖Real.exp (lam * min (σ : ℝ) T) • Du (δt₀, δd) σ‖ ≤ C_shoot * (|δd| + ε_val * |δt₀|)
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp_le : Real.exp (lam * min (σ : ℝ) T) ≤ Real.exp (lam * T) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (min_le_right _ _) hlam_pos.le)
      have h1 : Real.exp (lam * min (σ : ℝ) T) * ‖Du (δt₀, δd) σ‖ ≤
          C_var * (|δd| + ε_val * |δt₀|) := by
        calc Real.exp (lam * min (σ : ℝ) T) * ‖Du (δt₀, δd) σ‖
            ≤ Real.exp (lam * T) * ‖Du (δt₀, δd)‖ :=
              mul_le_mul hexp_le ((Du (δt₀, δd)).norm_coe_le_norm σ) (norm_nonneg _)
                (Real.exp_pos _).le
          _ ≤ Real.exp (lam * T) *
                (2 * (‖n₀‖ + M_g / lam + 1) * (|δd| + ε_val * |δt₀|)) :=
              mul_le_mul_of_nonneg_left (hDu_norm δt₀ δd) (Real.exp_pos _).le
          _ = C_var * (|δd| + ε_val * |δt₀|) := by
              dsimp only [C_var]
              ring
      exact h1.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _))
        (add_nonneg (abs_nonneg δd) (mul_nonneg hε.1 (abs_nonneg δt₀))))
    · have hu0_bd : ∀ τ : ℝ≥0, ‖Real.exp (lam * min (τ : ℝ) T) •
          (ContractingWith.fixedPoint _ (hTop_con 0 h0_mem1 (0, 0))) τ‖ ≤ r_cut / 2 := by
        intro τ
        have h0_norm := hu_norm_raw 0 h0_mem1 0 0
        rw [abs_zero, add_zero, mul_zero, norm_le_zero_iff] at h0_norm
        rw [h0_norm, FunLike.coe_zero, Pi.zero_apply, smul_zero, norm_zero]
        positivity
      obtain ⟨_, φ_x0, Du₀', _, hφx0_eq, hDu₀'_fp, hDu₀'_id, _⟩ :=
        hexists_fderiv 0 h0_mem1 0 0 hu0_bd
      have hDu₀'_shoot : HasFDerivAt (fun p : ℝ × ℝ ↦ u_shoot 0 p.1 p.2) Du₀' (0, 0) :=
        hDu₀'_fp.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ hu0_eq p.1 p.2)
      have hDφ₀_pt : ∀ σ : ℝ≥0, Dφ₀ (0, 1) σ =
          Real.exp (lam * min (σ : ℝ) T) • Du₀' (0, 1) σ := by
        intro σ
        have h_eq_s := (hDφ₀ (σ : ℝ) σ.val_nonneg).unique (hDφ_deriv 0 Du₀' (0, 0) hDu₀'_shoot
            (σ : ℝ))
        have h_app := congrArg (fun L : (ℝ × ℝ) →L[ℝ] E ↦ L (0, 1)) h_eq_s
        change (Dφ₀ (0, 1)) (Real.toNNReal (σ : ℝ)) =
          Real.exp (lam * min ((Real.toNNReal (σ : ℝ) : ℝ≥0) : ℝ) T) •
            (Du₀' (0, 1)) (Real.toNNReal (σ : ℝ)) at h_app
        rwa [Real.toNNReal_coe] at h_app
      let v₁ := Du (0, 1)
      let v₀ := Du₀' (0, 1)
      have hv₁_eq : v₁ = HomOp 1 + IntOp (BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x v₁) := by
        simpa only [v₁, zero_smul, zero_add] using hDu_id 0 1
      have hv₀_eq : v₀ = HomOp 1 + IntOp (BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x0 v₀) := by
        simpa only [v₀, zero_smul, zero_add] using hDu₀'_id 0 1
      have hu0_zero : ContractingWith.fixedPoint _ (hTop_con 0 h0_mem1 (0, 0)) = 0 := by
        have h0_norm := hu_norm_raw 0 h0_mem1 0 0
        rwa [abs_zero, add_zero, mul_zero, norm_le_zero_iff] at h0_norm
      refine ⟨fun σ ↦ ?_, ?_, ?_⟩
      · have hKdx_nn : 0 ≤ K_dx :=
          add_nonneg (add_nonneg (mul_nonneg hMX hCs0_pos.le) hMg) zero_le_one
        have hφ_diff : ‖φ_x - φ_x0‖ ≤ K_dx * (|d| + ε_val) := by
          refine (BoundedContinuousFunction.norm_le
            (mul_nonneg hKdx_nn (add_nonneg (abs_nonneg d) hε.1))).2 fun τ ↦ ?_
          rw [FunLike.coe_sub, Pi.sub_apply, hφx_eq τ, hφx0_eq τ, hu0_zero,
            FunLike.coe_zero, Pi.zero_apply, smul_zero]
          let r := min (τ : ℝ) T
          let x_τ := Real.exp (lam * r) • u_cur τ
          have hx_bd1 : ‖x_τ‖ ≤ C_s0 * (|d| + ε_val) := (hpart_bd_raw τ).1
          have hx_δ : u_h r + x_τ ∈ closedBall (u_h r) δ₀ := by
            rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
            have hrc : r_cut ≤ δ₀ / 2 := min_le_right _ _
            exact (hpart_bd_raw τ).2.trans (by linarith)
          have h0_δ : u_h r ∈ closedBall (u_h r) δ₀ := mem_closedBall_self hδ₀.le
          have hsub_dx : shootGDx X u_h g ε_val t₀ r x_τ - shootGDx X u_h g 0 0 r 0 =
              (fderiv ℝ X (u_h r + x_τ) - fderiv ℝ X (u_h r)) +
                ε_val • ((fderiv ℝ (Function.uncurry g) (r + t₀, u_h r + x_τ)).comp
                  (ContinuousLinearMap.inr ℝ ℝ E)) := by
            dsimp only [shootGDx]
            rw [add_zero, zero_smul, add_zero]
            abel
          rw [hsub_dx]
          have hdX_d : ‖fderiv ℝ X (u_h r + x_τ) - fderiv ℝ X (u_h r)‖ ≤
              M_X * C_s0 * (|d| + ε_val) := by
            have hl := fderiv_vectorField_sub_le hV_open hUV hX_c2 hMX hX_d2 (hu_mem r) hx_δ h0_δ
            rw [add_sub_cancel_left] at hl
            exact (hl.trans (mul_le_mul_of_nonneg_left hx_bd1 hMX)).trans_eq (by ring)
          have hdg_d : ‖ε_val • ((fderiv ℝ (Function.uncurry g) (r + t₀, u_h r + x_τ)).comp
              (ContinuousLinearMap.inr ℝ ℝ E))‖ ≤ M_g * ε_val := by
            rw [norm_smul, Real.norm_of_nonneg hε.1, mul_comm]
            have hc := (ContinuousLinearMap.opNorm_comp_le
              (fderiv ℝ (Function.uncurry g) (r + t₀, u_h r + x_τ))
              (ContinuousLinearMap.inr ℝ ℝ E)).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inr_le_one ℝ ℝ E)
                (norm_nonneg _))
            rw [mul_one] at hc
            exact mul_le_mul_of_nonneg_right (hc.trans (hg_d1 _ _ (hu_mem r hx_δ))) hε.1
          have hcoef : M_X * C_s0 * (|d| + ε_val) + M_g * ε_val ≤ K_dx * (|d| + ε_val) := by
            have hid : K_dx * (|d| + ε_val) - (M_X * C_s0 * (|d| + ε_val) + M_g * ε_val) =
                (M_g + 1) * |d| + ε_val := by
              dsimp only [K_dx]
              ring
            have hpos : 0 ≤ (M_g + 1) * |d| + ε_val :=
              add_nonneg (mul_nonneg (add_nonneg hMg zero_le_one) (abs_nonneg d)) hε.1
            linarith
          exact ((norm_add_le _ _).trans (add_le_add hdX_d hdg_d)).trans hcoef
        have hh1 : ‖HomOp 1‖ ≤ ‖n₀‖ + 1 := by
          have h := (HomOp.le_opNorm 1).trans
            (mul_le_mul_of_nonneg_right
              (norm_homShootCLM_le T lam hT.le hlam_pos n₀) (norm_nonneg 1))
          rw [Real.norm_eq_abs, abs_one, mul_one] at h
          linarith
        have hφ0_pt : ∀ τ : ℝ≥0, ‖φ_x0 τ‖ ≤ L_0 := fun τ ↦ by
          rw [hφx0_eq τ]
          exact hGDx_bd 0 h0_mem1 0 (min (τ : ℝ) T) _
            (mem_closedBall_zero_iff.2 ((hu0_bd τ).trans (by linarith)))
        have hφx_pt : ∀ τ : ℝ≥0, ‖φ_x τ‖ ≤ L_0 := fun τ ↦ by
          rw [hφx_eq τ]
          exact hGDx_bd ε_val hε1 t₀ (min (τ : ℝ) T) _
            (mem_closedBall_zero_iff.2 ((hpart_bd_raw τ).2.trans (by linarith)))
        have hv_raw := norm_shoot_variational_sub_le hL0_pos rfl hInt_norm
          (mul_nonneg hKdx_nn (add_nonneg (abs_nonneg d) hε.1))
          hh1 hv₁_eq hv₀_eq hφ0_pt hφx_pt hφ_diff
        have hv_diff : ‖v₁ - v₀‖ ≤
            (2 / lam) * K_dx * (2 * (‖n₀‖ + 1)) * (|d| + ε_val) :=
          hv_raw.trans_eq (by ring)
        rw [hDφ₀_pt σ]
        change ‖Real.exp (lam * min (σ : ℝ) T) • v₁ σ -
            Real.exp (lam * min (σ : ℝ) T) • v₀ σ‖ ≤ C_shoot * (|d| + ε_val)
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hexp_le : Real.exp (lam * min (σ : ℝ) T) ≤ Real.exp (lam * T) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (min_le_right _ _) hlam_pos.le)
        have h1 : Real.exp (lam * min (σ : ℝ) T) * ‖v₁ σ - v₀ σ‖ ≤ C_dx * (|d| + ε_val) := by
          have hle_cdx : Real.exp (lam * T) * ((2 / lam) * K_dx * (2 * (‖n₀‖ + 1))) ≤ C_dx := by
            dsimp only [C_dx]
            linarith
          calc Real.exp (lam * min (σ : ℝ) T) * ‖v₁ σ - v₀ σ‖
              ≤ Real.exp (lam * T) * ‖v₁ - v₀‖ :=
                mul_le_mul hexp_le ((v₁ - v₀).norm_coe_le_norm σ)
                  (norm_nonneg _) (Real.exp_pos _).le
            _ ≤ Real.exp (lam * T) *
                  ((2 / lam) * K_dx * (2 * (‖n₀‖ + 1)) * (|d| + ε_val)) :=
                mul_le_mul_of_nonneg_left hv_diff (Real.exp_pos _).le
            _ = (Real.exp (lam * T) * ((2 / lam) * K_dx * (2 * (‖n₀‖ + 1)))) * (|d| + ε_val) := by
                ring
            _ ≤ C_dx * (|d| + ε_val) :=
                mul_le_mul_of_nonneg_right hle_cdx (add_nonneg (abs_nonneg d) hε.1)
        exact h1.trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (add_nonneg (abs_nonneg d) hε.1))
      · dsimp only
        rw [Real.toNNReal_zero, hDφ₀_pt 0, NNReal.coe_zero, min_eq_left hT.le, mul_zero,
          Real.exp_zero, one_smul]
        have h0 := congrArg (fun f : ℝ≥0 →ᵇ E ↦ f 0) hv₀_eq
        dsimp only [HomOp, IntOp] at h0
        rw [FunLike.coe_add, Pi.add_apply, bieleckiIntCLM_apply_zero, add_zero,
          homShootCLM_apply, NNReal.coe_zero, min_eq_left hT.le, mul_zero, Real.exp_zero,
          one_mul, one_smul] at h0
        exact h0
      · dsimp only
        intro s hs
        let fv : ℝ → E := fun τ ↦
          Real.exp (lam * τ) • BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x0 v₀ τ.toNNReal
        have hfv_cont : Continuous fv :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
            ((BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x0 v₀).continuous.comp
              continuous_real_toNNReal)
        let Ψ_v : ℝ → E := fun τ ↦ n₀ + ∫ r in (0 : ℝ)..τ, fv r
        have hΨ_deriv : HasDerivAt Ψ_v (fv s) s :=
          (hfv_cont.integral_hasStrictDerivAt 0 s).hasDerivAt.const_add n₀
        have heq_v : EqOn (fun τ : ℝ ↦ Dφ₀ (0, 1) τ.toNNReal) Ψ_v (Icc 0 T) := by
          intro τ hτ
          change Dφ₀ (0, 1) τ.toNNReal = n₀ + ∫ r in (0 : ℝ)..τ, fv r
          rw [hDφ₀_pt τ.toNNReal, Real.coe_toNNReal τ hτ.1, min_eq_left hτ.2]
          have h := congrArg (fun u : ℝ≥0 →ᵇ E ↦ u τ.toNNReal) hv₀_eq
          dsimp only [HomOp, IntOp] at h
          rw [FunLike.coe_add, Pi.add_apply, homShootCLM_apply,
            bieleckiIntCLM_apply, Real.coe_toNNReal τ hτ.1, min_eq_left hτ.2] at h
          have hexp_cancel : Real.exp (lam * τ) * Real.exp (-lam * τ) = 1 := by
            rw [← Real.exp_add, show lam * τ + -lam * τ = 0 by ring, Real.exp_zero]
          rw [h, smul_add, smul_smul, smul_smul, one_mul, hexp_cancel, one_smul, one_smul]
        have hd_within := hΨ_deriv.hasDerivWithinAt.congr heq_v (heq_v hs)
        refine hd_within.congr_deriv ?_
        dsimp only [fv]
        rw [BoundedContinuousFunction.applyCLM_apply, hφx0_eq s.toNNReal, hu0_zero,
          FunLike.coe_zero, Pi.zero_apply, smul_zero, Real.coe_toNNReal s hs.1, min_eq_left hs.2]
        dsimp only [shootGDx]
        rw [add_zero, zero_smul, add_zero, hDφ₀_pt s.toNNReal, Real.coe_toNNReal s hs.1,
          min_eq_left hs.2, ← map_smul]

end PaperLib.Dynamics
