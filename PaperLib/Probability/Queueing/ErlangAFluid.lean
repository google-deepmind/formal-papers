module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Linear Relaxation, Sinusoidal Staffing, Erlang-A Fluid, and Cascaded Two-Rate ODEs

Closed-form solutions, uniqueness via `TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul`,
hitting times, amplitude/derivative bounds, continuity across regime boundaries and resonance, and
peak analysis for scalar linear ODEs in queueing: (1) $x' = -\mu x$, (2) $x' = a - b x$,
(3) $m' + \mu m = a + b \sin(\omega t)$, (4) single-pool Erlang-A fluid models, and
(5) $q' = c z_0 e^{-\mu(t-t_0)} - \theta q$.

## Main declarations
- `ProbabilityTheory.expDecayFrom`, `ProbabilityTheory.expDecayHittingTime`,
  `ProbabilityTheory.eq_expDecayFrom_of_hasDerivWithinAt`, `ProbabilityTheory.sInf_expDecayFrom_le`,
  `ProbabilityTheory.expDecayFrom_ne_unshifted`, `ProbabilityTheory.affineRelaxationFrom`,
  `ProbabilityTheory.eq_affineRelaxationFrom_of_hasDerivWithinAt`,
  `ProbabilityTheory.affineRelaxationFrom_hitting_target`.
- `ProbabilityTheory.abs_mul_sin_add_mul_cos_le_sqrt`,
  `ProbabilityTheory.abs_mul_sin_sub_mul_cos_le_sqrt`,
  `ProbabilityTheory.exists_mul_sin_add_mul_cos_eq_sqrt`,
  `ProbabilityTheory.exists_mul_sin_sub_mul_cos_eq_sqrt`, `ProbabilityTheory.sinusoidalStaffing`,
  `ProbabilityTheory.sinusoidalStaffing_ode`,
  `ProbabilityTheory.eq_sinusoidalStaffing_add_expDecayFrom`,
  `ProbabilityTheory.abs_sinusoidalStaffing_sub_le`,
  `ProbabilityTheory.abs_deriv_sinusoidalStaffing_le`,
  `ProbabilityTheory.abs_deriv_sinusoidalStaffing_lt_mul`.
- `ProbabilityTheory.erlangAQueueEmptyingTime`, `ProbabilityTheory.erlangAQueue`,
  `ProbabilityTheory.erlangABusyShifted`,
  `ProbabilityTheory.eq_erlangAQueue_of_hasDerivWithinAt`,
  `ProbabilityTheory.eq_erlangABusyShifted_of_hasDerivWithinAt`.
- `ProbabilityTheory.cascadedExpNonRes`, `ProbabilityTheory.cascadedExpRes`,
  `ProbabilityTheory.cascadedExpSol`, `ProbabilityTheory.eq_cascadedExpSol_of_hasDerivWithinAt`,
  `ProbabilityTheory.tendsto_cascadedExpSol_resonance`,
  `ProbabilityTheory.sSup_cascadedExpRes_Ici_of_lt`,
  `ProbabilityTheory.sSup_cascadedExpNonRes_zero_Ici`.

## References
- H. Chen and D. D. Yao (2001), *Fundamentals of Queueing Networks*, Springer.
  DOI: 10.1007/978-1-4757-5301-1.
- Y. Liu and W. Whitt (2011), "Large-time asymptotics for the $G_t/M_t/s_t+GI_t$ many-server
  fluid queue with abandonment", *Queueing Systems* 67(2), 145–182.
  DOI: 10.1007/s11134-010-9208-8.
- A. Mandelbaum, W. A. Massey, and M. I. Reiman (1998), "Strong approximations for Markovian
  service networks", *Queueing Systems* 30(1–2), 149–201. DOI: 10.1023/a:1019112920622.
- W. Whitt (2002), *Stochastic-Process Limits*, Springer. DOI: 10.1007/b97479.
- J. Zhang (2013), "Fluid models of many-server queues with abandonment", *Queueing Systems*
  73(2), 147–193. DOI: 10.1007/s11134-012-9307-9.
-/

public section

open Filter Real Set
open scoped Topology

namespace ProbabilityTheory

private lemma hasDerivAt_exp_neg_mul (r t₀ t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ exp (-r * (u - t₀))) (-r * exp (-r * (t - t₀))) t := by
  simpa [mul_comm] using (show HasDerivAt (fun u : ℝ ↦ -r * (u - t₀)) (-r) t by
    simpa [mul_one] using ((hasDerivAt_id t).sub_const t₀).const_mul (-r)).exp

/-! ### 1. Autonomous exponential decay and hitting time -/

section ExpDecay
/-- Solution $x_0 e^{-\mu(t - t_0)}$ of $x'(t) = -\mu x(t)$ with $x(t_0) = x_0$. -/
@[expose] noncomputable def expDecayFrom (x₀ μ t₀ t : ℝ) : ℝ := x₀ * exp (-μ * (t - t₀))

@[simp, grind =] lemma expDecayFrom_apply (x₀ μ t₀ t : ℝ) :
    expDecayFrom x₀ μ t₀ t = x₀ * exp (-μ * (t - t₀)) := rfl

lemma expDecayFrom_self (x₀ μ t₀ : ℝ) : expDecayFrom x₀ μ t₀ t₀ = x₀ := by simp

lemma expDecayFrom_zero_left (μ t₀ t : ℝ) : expDecayFrom 0 μ t₀ t = 0 := by simp

lemma expDecayFrom_zero_rate (x₀ t₀ t : ℝ) : expDecayFrom x₀ 0 t₀ t = x₀ := by simp

lemma expDecayFrom_pos {x₀ : ℝ} (hx₀ : 0 < x₀) (μ t₀ t : ℝ) : 0 < expDecayFrom x₀ μ t₀ t :=
  mul_pos hx₀ (exp_pos _)

lemma expDecayFrom_nonneg {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (μ t₀ t : ℝ) : 0 ≤ expDecayFrom x₀ μ t₀ t :=
  mul_nonneg hx₀ (exp_nonneg _)

lemma expDecayFrom_add (x₀ μ t₀ t s : ℝ) :
    expDecayFrom x₀ μ t₀ (t + s) = expDecayFrom x₀ μ t₀ t * exp (-μ * s) := by
  simp only [expDecayFrom_apply, mul_assoc, ← exp_add]; congr 2; ring

lemma expDecayFrom_semigroup (x₀ μ t₀ s t : ℝ) :
    expDecayFrom (expDecayFrom x₀ μ t₀ s) μ s t = expDecayFrom x₀ μ t₀ t := by
  simp only [expDecayFrom_apply, mul_assoc, ← exp_add]; congr 2; ring

/-- Elapsed time $\log(x_0 / \tau) / \mu$ for `expDecayFrom x₀ μ t₀` to hit `τ`. -/
@[expose] noncomputable def expDecayHittingTime (x₀ τ μ : ℝ) : ℝ := log (x₀ / τ) / μ

@[simp, grind =] lemma expDecayHittingTime_apply (x₀ τ μ : ℝ) :
    expDecayHittingTime x₀ τ μ = log (x₀ / τ) / μ := rfl

lemma expDecayHittingTime_self {x₀ : ℝ} (hx₀ : x₀ ≠ 0) (μ : ℝ) :
    expDecayHittingTime x₀ x₀ μ = 0 := by simp [div_self hx₀]

lemma expDecayHittingTime_pos {x₀ τ μ : ℝ} (hτ : 0 < τ) (hτx : τ < x₀) (hμ : 0 < μ) :
    0 < expDecayHittingTime x₀ τ μ := div_pos (log_pos ((one_lt_div hτ).2 hτx)) hμ

lemma expDecayHittingTime_nonneg {x₀ τ μ : ℝ} (hτ : 0 < τ) (hτx : τ ≤ x₀) (hμ : 0 < μ) :
    0 ≤ expDecayHittingTime x₀ τ μ := div_nonneg (log_nonneg ((one_le_div hτ).2 hτx)) hμ.le

lemma expDecayHittingTime_mul_left {c : ℝ} (hc : c ≠ 0) (x₀ τ μ : ℝ) :
    expDecayHittingTime (c * x₀) (c * τ) μ = expDecayHittingTime x₀ τ μ := by
  simp [expDecayHittingTime_apply, mul_div_mul_left _ _ hc]

/-- Derivative of `expDecayFrom x₀ μ t₀` at any `t : ℝ`. -/
theorem hasDerivAt_expDecayFrom (x₀ μ t₀ t : ℝ) :
    HasDerivAt (expDecayFrom x₀ μ t₀) (-μ * expDecayFrom x₀ μ t₀ t) t := by
  rw [show -μ * expDecayFrom x₀ μ t₀ t = x₀ * (-μ * exp (-μ * (t - t₀))) by
    rw [expDecayFrom_apply]; ring]; exact (hasDerivAt_exp_neg_mul μ t₀ t).const_mul x₀

lemma continuous_expDecayFrom (x₀ μ t₀ : ℝ) : Continuous (expDecayFrom x₀ μ t₀) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_expDecayFrom x₀ μ t₀ t).continuousAt
section ExpUniq
variable {x : ℝ → ℝ} {x₀ τ μ t₀ t₁ t : ℝ}
/-- Uniqueness for $x'(t) = -\mu x(t)$ on any order-connected set `J` containing `t₀`. -/
theorem eq_expDecayFrom_of_hasDerivWithinAt {J : Set ℝ} (hJc : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (hx : ∀ u ∈ J, HasDerivWithinAt x (-μ * x u) J u) (ht : t ∈ J) :
    x t = expDecayFrom (x t₀) μ t₀ t := by
  have hx' : ∀ u ∈ J, HasDerivWithinAt x ((-μ) • x u) J u := fun u hu ↦ by
    simpa [smul_eq_mul] using hx u hu
  have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul hJc
    (g := fun _ ↦ -μ) continuousOn_const hx' ht₀ ht
  rw [intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul] at hsol
  rw [hsol, expDecayFrom_apply]; ring_nf

/-- Global uniqueness for $x'(t) = -\mu x(t)$ on `ℝ`. -/
theorem eq_expDecayFrom_of_hasDerivAt (hx : ∀ u : ℝ, HasDerivAt x (-μ * x u) u) (t : ℝ) :
    x t = expDecayFrom (x t₀) μ t₀ t := eq_expDecayFrom_of_hasDerivWithinAt ordConnected_univ
  (mem_univ t₀) (fun u _ ↦ (hx u).hasDerivWithinAt) (mem_univ t)

/-- Uniqueness for $x'(t) = -\mu x(t)$ on `[t₀, ∞)`. -/
theorem eq_expDecayFrom_of_hasDerivWithinAt_Ici
    (hx : ∀ u ∈ Ici t₀, HasDerivWithinAt x (-μ * x u) (Ici t₀) u) (ht : t₀ ≤ t) :
    x t = expDecayFrom (x t₀) μ t₀ t :=
  eq_expDecayFrom_of_hasDerivWithinAt ordConnected_Ici self_mem_Ici hx ht

/-- Uniqueness for $x'(t) = -\mu x(t)$ on `[t₀, t₁]`. -/
theorem eq_expDecayFrom_of_hasDerivWithinAt_Icc (ht₀₁ : t₀ ≤ t₁)
    (hx : ∀ u ∈ Icc t₀ t₁, HasDerivWithinAt x (-μ * x u) (Icc t₀ t₁) u) (ht : t ∈ Icc t₀ t₁) :
    x t = expDecayFrom (x t₀) μ t₀ t :=
  eq_expDecayFrom_of_hasDerivWithinAt ordConnected_Icc ⟨le_rfl, ht₀₁⟩ hx ht

/-- Strict decrease of `expDecayFrom` for `x₀ > 0` and `μ > 0`. -/
theorem strictAnti_expDecayFrom (hx₀ : 0 < x₀) (hμ : 0 < μ) (t₀ : ℝ) :
    StrictAnti (expDecayFrom x₀ μ t₀) := fun _ _ hst ↦
  mul_lt_mul_of_pos_left (exp_lt_exp.2 (by nlinarith)) hx₀

lemma expDecayFrom_le_of_le {s : ℝ} (hx₀ : 0 ≤ x₀) (hμ : 0 ≤ μ) (hst : s ≤ t) :
    expDecayFrom x₀ μ t₀ t ≤ expDecayFrom x₀ μ t₀ s :=
  mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) hx₀

/-- Asymptotic decay of `expDecayFrom x₀ μ t₀` to `0` as `t → ∞` for `0 < μ`. -/
theorem tendsto_expDecayFrom_atTop (hμ : 0 < μ) (t₀ : ℝ) :
    Tendsto (expDecayFrom x₀ μ t₀) atTop (𝓝 0) := by
  have hexp : Tendsto (fun t : ℝ ↦ x₀ * exp (-μ * (t - t₀))) atTop (𝓝 (x₀ * 0)) :=
    (tendsto_exp_atBot.comp ((tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hμ)).comp
      (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id))).const_mul x₀
  rwa [mul_zero] at hexp

/-- Exact hitting identity: `expDecayFrom x₀ μ t₀` hits `τ` at `t₀ + expDecayHittingTime`. -/
theorem expDecayFrom_hittingTime (hx₀ : 0 < x₀) (hτ : 0 < τ) (hμ : μ ≠ 0) (t₀ : ℝ) :
    expDecayFrom x₀ μ t₀ (t₀ + expDecayHittingTime x₀ τ μ) = τ := by
  simp only [expDecayFrom_apply, expDecayHittingTime_apply, add_sub_cancel_left]
  rw [show -μ * (log (x₀ / τ) / μ) = -log (x₀ / τ) by field_simp, exp_neg,
    exp_log (div_pos hx₀ hτ)]; field_simp

/-- Equivalence characterizing `expDecayFrom x₀ μ t₀ t ≤ τ`. -/
theorem expDecayFrom_le_iff (hx₀ : 0 < x₀) (hτ : 0 < τ) (hμ : 0 < μ) :
    expDecayFrom x₀ μ t₀ t ≤ τ ↔ t₀ + expDecayHittingTime x₀ τ μ ≤ t := by
  refine ⟨fun hle ↦ ?_, fun hle ↦ (expDecayFrom_le_of_le hx₀.le hμ.le hle).trans_eq
    (expDecayFrom_hittingTime hx₀ hτ hμ.ne' t₀)⟩
  by_contra hlt; push Not at hlt
  linarith [strictAnti_expDecayFrom hx₀ hμ t₀ hlt, expDecayFrom_hittingTime hx₀ hτ hμ.ne' t₀]

/-- `sInf` characterization of the hitting time for `expDecayFrom`. -/
theorem sInf_expDecayFrom_le (hτ : 0 < τ) (hτx : τ ≤ x₀) (hμ : 0 < μ) (t₀ : ℝ) :
    sInf {t : ℝ | t₀ ≤ t ∧ expDecayFrom x₀ μ t₀ t ≤ τ} = t₀ + expDecayHittingTime x₀ τ μ := by
  have hx₀ := lt_of_lt_of_le hτ hτx; have hnn := expDecayHittingTime_nonneg hτ hτx hμ
  rw [show {t : ℝ | t₀ ≤ t ∧ expDecayFrom x₀ μ t₀ t ≤ τ} = Ici (t₀ + expDecayHittingTime x₀ τ μ) by
    ext t; simp only [mem_ofPred_eq, mem_Ici, expDecayFrom_le_iff hx₀ hτ hμ]
    exact ⟨And.right, fun h ↦ ⟨by linarith, h⟩⟩, csInf_Ici]

lemma expDecayFrom_eq_unshifted_mul (x₀ μ t₀ t : ℝ) :
    expDecayFrom x₀ μ t₀ t = (x₀ * exp (-μ * t)) * exp (μ * t₀) := by
  simp only [expDecayFrom_apply, mul_assoc, ← exp_add]; congr 2; ring

/-- Shifted exponential decay strictly differs from `x₀ * exp (-μ * t)` when `x₀, μ, t₀ ≠ 0`. -/
theorem expDecayFrom_ne_unshifted (hx₀ : x₀ ≠ 0) (hμ : μ ≠ 0) (ht₀ : t₀ ≠ 0) (t : ℝ) :
    expDecayFrom x₀ μ t₀ t ≠ x₀ * exp (-μ * t) := fun heq ↦ mul_ne_zero hμ ht₀ <|
  (exp_eq_one_iff (μ * t₀)).mp <| mul_left_cancel₀ (mul_ne_zero hx₀ (exp_ne_zero _)) <| by
    rw [expDecayFrom_eq_unshifted_mul] at heq; simpa [mul_one] using heq
end ExpUniq
end ExpDecay

/-! ### 2. Affine relaxation ODE -/

section AffineRelaxation
/-- Solution $a/b + (x_0 - a/b) e^{-b(t - t_0)}$ of $x'(t) = a - b x(t)$, $x(t_0) = x_0$. -/
@[expose] noncomputable def affineRelaxationFrom (x₀ a b t₀ t : ℝ) : ℝ :=
  a / b + (x₀ - a / b) * exp (-b * (t - t₀))

@[simp, grind =] lemma affineRelaxationFrom_apply (x₀ a b t₀ t : ℝ) :
    affineRelaxationFrom x₀ a b t₀ t = a / b + (x₀ - a / b) * exp (-b * (t - t₀)) := rfl

lemma affineRelaxationFrom_self (x₀ a b t₀ : ℝ) : affineRelaxationFrom x₀ a b t₀ t₀ = x₀ := by simp

lemma affineRelaxationFrom_eq_const (a b t₀ t : ℝ) :
    affineRelaxationFrom (a / b) a b t₀ t = a / b := by simp

lemma affineRelaxationFrom_sub_eq (x₀ a b t₀ t : ℝ) :
    affineRelaxationFrom x₀ a b t₀ t - a / b = expDecayFrom (x₀ - a / b) b t₀ t := by
  simp only [affineRelaxationFrom_apply, expDecayFrom_apply]; ring

/-- Derivative of `affineRelaxationFrom x₀ a b t₀` for `b ≠ 0`. -/
theorem hasDerivAt_affineRelaxationFrom {b : ℝ} (hb : b ≠ 0) (x₀ a t₀ t : ℝ) :
    HasDerivAt (affineRelaxationFrom x₀ a b t₀) (a - b * affineRelaxationFrom x₀ a b t₀ t) t := by
  rw [show a - b * affineRelaxationFrom x₀ a b t₀ t = -b * expDecayFrom (x₀ - a / b) b t₀ t by
    simp only [affineRelaxationFrom_apply, expDecayFrom_apply]; field_simp; ring]
  exact (hasDerivAt_expDecayFrom (x₀ - a / b) b t₀ t).const_add (a / b)

lemma continuous_affineRelaxationFrom (x₀ a b t₀ : ℝ) :
    Continuous (affineRelaxationFrom x₀ a b t₀) :=
  continuous_const.add (continuous_expDecayFrom (x₀ - a / b) b t₀)
section AffineProps
variable {x : ℝ → ℝ} {x₀ a b y t₀ t₁ t : ℝ}
/-- Uniqueness for $x'(t) = a - b x(t)$ on any order-connected set `J` containing `t₀`. -/
theorem eq_affineRelaxationFrom_of_hasDerivWithinAt {J : Set ℝ} (hJc : J.OrdConnected)
    (hb : b ≠ 0) (ht₀ : t₀ ∈ J) (hx : ∀ u ∈ J, HasDerivWithinAt x (a - b * x u) J u)
    (ht : t ∈ J) : x t = affineRelaxationFrom (x t₀) a b t₀ t := by
  have hsol := eq_expDecayFrom_of_hasDerivWithinAt hJc ht₀ (μ := b) (x := fun v ↦ x v - a / b)
    (fun u hu ↦ by convert (hx u hu).sub_const (a / b) using 1; field_simp; ring) ht
  simp only [expDecayFrom_apply] at hsol; rw [affineRelaxationFrom_apply]; linarith

/-- Global uniqueness for $x'(t) = a - b x(t)$ on `ℝ`. -/
theorem eq_affineRelaxationFrom_of_hasDerivAt (hb : b ≠ 0)
    (hx : ∀ u : ℝ, HasDerivAt x (a - b * x u) u) (t : ℝ) :
    x t = affineRelaxationFrom (x t₀) a b t₀ t :=
  eq_affineRelaxationFrom_of_hasDerivWithinAt ordConnected_univ hb (mem_univ t₀)
    (fun u _ ↦ (hx u).hasDerivWithinAt) (mem_univ t)

/-- Uniqueness for $x'(t) = a - b x(t)$ on `[t₀, ∞)`. -/
theorem eq_affineRelaxationFrom_of_hasDerivWithinAt_Ici (hb : b ≠ 0)
    (hx : ∀ u ∈ Ici t₀, HasDerivWithinAt x (a - b * x u) (Ici t₀) u) (ht : t₀ ≤ t) :
    x t = affineRelaxationFrom (x t₀) a b t₀ t :=
  eq_affineRelaxationFrom_of_hasDerivWithinAt ordConnected_Ici hb self_mem_Ici hx ht

/-- Uniqueness for $x'(t) = a - b x(t)$ on `[t₀, t₁]`. -/
theorem eq_affineRelaxationFrom_of_hasDerivWithinAt_Icc (hb : b ≠ 0) (ht₀₁ : t₀ ≤ t₁)
    (hx : ∀ u ∈ Icc t₀ t₁, HasDerivWithinAt x (a - b * x u) (Icc t₀ t₁) u) (ht : t ∈ Icc t₀ t₁) :
    x t = affineRelaxationFrom (x t₀) a b t₀ t :=
  eq_affineRelaxationFrom_of_hasDerivWithinAt ordConnected_Icc hb ⟨le_rfl, ht₀₁⟩ hx ht

/-- Convergence of `affineRelaxationFrom x₀ a b t₀` to `a / b` as `t → ∞` for `0 < b`. -/
theorem tendsto_affineRelaxationFrom_atTop (hb : 0 < b) (t₀ : ℝ) :
    Tendsto (affineRelaxationFrom x₀ a b t₀) atTop (𝓝 (a / b)) := by
  have h := (tendsto_expDecayFrom_atTop (x₀ := x₀ - a / b) hb t₀).const_add (a / b)
  rwa [add_zero] at h

/-- Strict decrease of `affineRelaxationFrom` when `a / b < x₀` and `0 < b`. -/
theorem strictAnti_affineRelaxationFrom (hgt : a / b < x₀) (hb : 0 < b) (t₀ : ℝ) :
    StrictAnti (affineRelaxationFrom x₀ a b t₀) := fun _ _ hst ↦ by
  have h := strictAnti_expDecayFrom (sub_pos.2 hgt) hb t₀ hst
  simp only [affineRelaxationFrom_apply, expDecayFrom_apply] at h ⊢; linarith

/-- Strict increase of `affineRelaxationFrom` when `x₀ < a / b` and `0 < b`. -/
theorem strictMono_affineRelaxationFrom (hlt : x₀ < a / b) (hb : 0 < b) (t₀ : ℝ) :
    StrictMono (affineRelaxationFrom x₀ a b t₀) := fun _ _ hst ↦ by
  have h := strictAnti_expDecayFrom (sub_pos.2 hlt) hb t₀ hst
  simp only [affineRelaxationFrom_apply, expDecayFrom_apply] at h ⊢; linarith

/-- For `a / b ≤ x₀` and `0 < b`, `affineRelaxationFrom` stays in `[a / b, x₀]` for `t ≥ t₀`. -/
theorem affineRelaxationFrom_mem_Icc_of_ge (hge : a / b ≤ x₀) (hb : 0 < b) (ht : t₀ ≤ t) :
    affineRelaxationFrom x₀ a b t₀ t ∈ Icc (a / b) x₀ := by
  simp only [mem_Icc, affineRelaxationFrom_apply]
  have hexp := exp_le_one_iff.2 (show -b * (t - t₀) ≤ 0 by nlinarith)
  exact ⟨by linarith [mul_nonneg (sub_nonneg.2 hge) (exp_nonneg (-b * (t - t₀)))],
    by linarith [mul_le_of_le_one_right (sub_nonneg.2 hge) hexp]⟩

/-- For `x₀ ≤ a / b` and `0 < b`, `affineRelaxationFrom` stays in `[x₀, a / b]` for `t ≥ t₀`. -/
theorem affineRelaxationFrom_mem_Icc_of_le (hle : x₀ ≤ a / b) (hb : 0 < b) (ht : t₀ ≤ t) :
    affineRelaxationFrom x₀ a b t₀ t ∈ Icc x₀ (a / b) := by
  simp only [mem_Icc, affineRelaxationFrom_apply]
  have hexp := exp_le_one_iff.2 (show -b * (t - t₀) ≤ 0 by nlinarith)
  exact ⟨by nlinarith [mul_le_of_le_one_right (sub_nonneg.2 hle) hexp],
    by nlinarith [mul_nonneg (sub_nonneg.2 hle) (exp_nonneg (-b * (t - t₀)))]⟩

/-- Exact hitting-time formula for `affineRelaxationFrom` when `0 < (x₀ - a/b) / (y - a/b)`. -/
theorem affineRelaxationFrom_hitting_target (hb : b ≠ 0)
    (hpos : 0 < (x₀ - a / b) / (y - a / b)) (t₀ : ℝ) :
    affineRelaxationFrom x₀ a b t₀ (t₀ + log ((x₀ - a / b) / (y - a / b)) / b) = y := by
  set u := x₀ - a / b; set v := y - a / b; have hu : u ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  simp only [affineRelaxationFrom_apply, add_sub_cancel_left]
  change a / b + u * exp (-b * (log (u / v) / b)) = y
  rw [show -b * (log (u / v) / b) = -log (u / v) by field_simp, exp_neg, exp_log hpos, inv_div,
    mul_div_cancel₀ _ hu]; simp [v]

/-- Strictly positive hitting time when `a / b < y < x₀` and `0 < b`. -/
theorem affineRelaxationFrom_hitting_between_gt (hby : a / b < y) (hyx : y < x₀) (hb : 0 < b)
    (t₀ : ℝ) : 0 < log ((x₀ - a / b) / (y - a / b)) / b ∧
      affineRelaxationFrom x₀ a b t₀ (t₀ + log ((x₀ - a / b) / (y - a / b)) / b) = y := by
  have hr : 1 < (x₀ - a / b) / (y - a / b) := (one_lt_div (sub_pos.2 hby)).2 (by linarith)
  exact ⟨div_pos (log_pos hr) hb, affineRelaxationFrom_hitting_target hb.ne' (by linarith) t₀⟩

/-- Strictly positive hitting time when `x₀ < y < a / b` and `0 < b`. -/
theorem affineRelaxationFrom_hitting_between_lt (hxy : x₀ < y) (hyb : y < a / b) (hb : 0 < b)
    (t₀ : ℝ) : 0 < log ((x₀ - a / b) / (y - a / b)) / b ∧
      affineRelaxationFrom x₀ a b t₀ (t₀ + log ((x₀ - a / b) / (y - a / b)) / b) = y := by
  have hr : 1 < (x₀ - a / b) / (y - a / b) := by
    rw [show (x₀ - a / b) / (y - a / b) = (a / b - x₀) / (a / b - y) by
      rw [← neg_div_neg_eq]; congr 1 <;> ring]; exact (one_lt_div (sub_pos.2 hyb)).2 (by linarith)
  exact ⟨div_pos (log_pos hr) hb, affineRelaxationFrom_hitting_target hb.ne' (by linarith) t₀⟩
end AffineProps
end AffineRelaxation

/-! ### 3. General sinusoidal infinite-server staffing ODE -/

section SinusoidalStaffing
/-- Sharp Cauchy–Schwarz amplitude bound for $c_1 \sin x + c_2 \cos x$. -/
theorem abs_mul_sin_add_mul_cos_le_sqrt (c₁ c₂ x : ℝ) :
    |c₁ * sin x + c₂ * cos x| ≤ sqrt (c₁ ^ 2 + c₂ ^ 2) := by
  have hid : (c₁ * sin x + c₂ * cos x) ^ 2 + (c₁ * cos x - c₂ * sin x) ^ 2 = c₁ ^ 2 + c₂ ^ 2 := by
    linear_combination (c₁ ^ 2 + c₂ ^ 2) * sin_sq_add_cos_sq x
  rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt (by nlinarith [sq_nonneg (c₁ * cos x - c₂ * sin x)])

/-- Sharp Cauchy–Schwarz amplitude bound for $c_1 \sin x - c_2 \cos x$. -/
theorem abs_mul_sin_sub_mul_cos_le_sqrt (c₁ c₂ x : ℝ) :
    |c₁ * sin x - c₂ * cos x| ≤ sqrt (c₁ ^ 2 + c₂ ^ 2) := by
  simpa [sub_eq_add_neg, neg_sq] using abs_mul_sin_add_mul_cos_le_sqrt c₁ (-c₂) x

/-- Exact attainment witness for `abs_mul_sin_add_mul_cos_le_sqrt`. -/
theorem exists_mul_sin_add_mul_cos_eq_sqrt (c₁ c₂ : ℝ) :
    ∃ x : ℝ, c₁ * sin x + c₂ * cos x = sqrt (c₁ ^ 2 + c₂ ^ 2) := by
  let z : ℂ := ⟨c₂, c₁⟩; by_cases hz : z = 0
  · exact ⟨0, by simp [show c₁ = 0 from congr_arg Complex.im hz,
      show c₂ = 0 from congr_arg Complex.re hz]⟩
  · refine ⟨z.arg, ?_⟩
    have hn : ‖z‖ = sqrt (c₁ ^ 2 + c₂ ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]; congr 1; ring
    have hne : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    rw [Complex.sin_arg, Complex.cos_arg hz, ← hn]
    change c₁ * (c₁ / ‖z‖) + c₂ * (c₂ / ‖z‖) = ‖z‖; field_simp; rw [hn, sq_sqrt (by positivity)]

/-- Exact attainment witness for `abs_mul_sin_sub_mul_cos_le_sqrt`. -/
theorem exists_mul_sin_sub_mul_cos_eq_sqrt (c₁ c₂ : ℝ) :
    ∃ x : ℝ, c₁ * sin x - c₂ * cos x = sqrt (c₁ ^ 2 + c₂ ^ 2) := by
  obtain ⟨x, hx⟩ := exists_mul_sin_add_mul_cos_eq_sqrt c₁ (-c₂)
  exact ⟨x, by simpa [sub_eq_add_neg, neg_sq] using hx⟩

/-- Periodic steady-state solution of $m'(t) + \mu m(t) = a + b \sin(\omega t)$. -/
@[expose] noncomputable def sinusoidalStaffing (a b μ ω t : ℝ) : ℝ :=
  a / μ + (b / (μ ^ 2 + ω ^ 2)) * (μ * sin (ω * t) - ω * cos (ω * t))

@[simp, grind =] lemma sinusoidalStaffing_apply (a b μ ω t : ℝ) :
    sinusoidalStaffing a b μ ω t =
      a / μ + (b / (μ ^ 2 + ω ^ 2)) * (μ * sin (ω * t) - ω * cos (ω * t)) := rfl

/-- Exact derivative of `sinusoidalStaffing a b μ ω` at every `t : ℝ`. -/
theorem hasDerivAt_sinusoidalStaffing (a b μ ω t : ℝ) : HasDerivAt (sinusoidalStaffing a b μ ω)
    ((b * ω / (μ ^ 2 + ω ^ 2)) * (ω * sin (ω * t) + μ * cos (ω * t))) t := by
  have hlin : HasDerivAt (fun u : ℝ ↦ ω * u) ω t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul ω
  rw [show (b * ω / (μ ^ 2 + ω ^ 2)) * (ω * sin (ω * t) + μ * cos (ω * t)) =
      b / (μ ^ 2 + ω ^ 2) * (μ * (cos (ω * t) * ω) - ω * (-sin (ω * t) * ω)) by ring]
  exact (((hlin.sin.const_mul μ).sub (hlin.cos.const_mul ω)).const_mul
    (b / (μ ^ 2 + ω ^ 2))).const_add (a / μ)

/-- Explicit formula for `deriv (sinusoidalStaffing a b μ ω) t`. -/
theorem deriv_sinusoidalStaffing (a b μ ω t : ℝ) : deriv (sinusoidalStaffing a b μ ω) t =
    (b * ω / (μ ^ 2 + ω ^ 2)) * (ω * sin (ω * t) + μ * cos (ω * t)) :=
  (hasDerivAt_sinusoidalStaffing a b μ ω t).deriv

/-- `sinusoidalStaffing` satisfies $m'(t) + \mu m(t) = a + b \sin(\omega t)$ for $\mu \ne 0$. -/
theorem sinusoidalStaffing_ode {μ : ℝ} (hμ : μ ≠ 0) (a b ω t : ℝ) :
    deriv (sinusoidalStaffing a b μ ω) t + μ * sinusoidalStaffing a b μ ω t =
      a + b * sin (ω * t) := by
  rw [deriv_sinusoidalStaffing, sinusoidalStaffing_apply]; have : μ ^ 2 + ω ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- `HasDerivAt` form of the sinusoidal staffing ODE for $\mu \ne 0$. -/
theorem hasDerivAt_sinusoidalStaffing_ode {μ : ℝ} (hμ : μ ≠ 0) (a b ω t : ℝ) :
    HasDerivAt (sinusoidalStaffing a b μ ω)
      (a + b * sin (ω * t) - μ * sinusoidalStaffing a b μ ω t) t := by
  have hd := hasDerivAt_sinusoidalStaffing a b μ ω t
  convert hd using 1; linarith [sinusoidalStaffing_ode hμ a b ω t, hd.deriv]

/-- General solution characterization for $m'(t) + \mu m(t) = a + b \sin(\omega t)$ on `J`. -/
theorem eq_sinusoidalStaffing_add_expDecayFrom {J : Set ℝ} (hJc : J.OrdConnected)
    {m : ℝ → ℝ} {a b μ ω t₀ t : ℝ} (hμ : μ ≠ 0) (ht₀ : t₀ ∈ J)
    (hm : ∀ u ∈ J, HasDerivWithinAt m (a + b * sin (ω * u) - μ * m u) J u) (ht : t ∈ J) :
    m t = sinusoidalStaffing a b μ ω t +
      expDecayFrom (m t₀ - sinusoidalStaffing a b μ ω t₀) μ t₀ t := by
  linarith [eq_expDecayFrom_of_hasDerivWithinAt hJc ht₀ (μ := μ)
    (x := fun v ↦ m v - sinusoidalStaffing a b μ ω v) (fun u hu ↦ by
      convert (hm u hu).sub
        (hasDerivAt_sinusoidalStaffing_ode hμ a b ω u).hasDerivWithinAt using 1; ring) ht]

private lemma div_mul_sqrt_eq_div_sqrt {d c : ℝ} (hd : 0 < d) : c / d * sqrt d = c / sqrt d := by
  have : sqrt d ≠ 0 := (sqrt_pos.2 hd).ne'; field_simp; rw [sq_sqrt hd.le]

/-- Sharp amplitude bound on `sinusoidalStaffing a b μ ω t - a / μ`. -/
theorem abs_sinusoidalStaffing_sub_le {μ ω : ℝ} (h : 0 < μ ^ 2 + ω ^ 2) (a b t : ℝ) :
    |sinusoidalStaffing a b μ ω t - a / μ| ≤ |b| / sqrt (μ ^ 2 + ω ^ 2) := by
  rw [sinusoidalStaffing_apply, add_sub_cancel_left, abs_mul, abs_div, abs_of_pos h]
  exact (mul_le_mul_of_nonneg_left (abs_mul_sin_sub_mul_cos_le_sqrt μ ω (ω * t))
    (by positivity)).trans_eq (div_mul_sqrt_eq_div_sqrt h)

/-- Exact attainment of the sharp amplitude bound when `ω ≠ 0`. -/
theorem exists_abs_sinusoidalStaffing_sub_eq {ω : ℝ} (hω : ω ≠ 0) (a b μ : ℝ) :
    ∃ t : ℝ, |sinusoidalStaffing a b μ ω t - a / μ| = |b| / sqrt (μ ^ 2 + ω ^ 2) := by
  have hpos : 0 < μ ^ 2 + ω ^ 2 := by positivity
  obtain ⟨x, hx⟩ := exists_mul_sin_sub_mul_cos_eq_sqrt μ ω; refine ⟨x / ω, ?_⟩
  rw [sinusoidalStaffing_apply, add_sub_cancel_left, mul_div_cancel₀ x hω, hx, abs_mul, abs_div,
    abs_of_pos hpos, abs_of_nonneg (sqrt_nonneg _)]; exact div_mul_sqrt_eq_div_sqrt hpos

/-- Sharp derivative bound on `deriv (sinusoidalStaffing a b μ ω) t`. -/
theorem abs_deriv_sinusoidalStaffing_le {μ ω : ℝ} (h : 0 < μ ^ 2 + ω ^ 2) (a b t : ℝ) :
    |deriv (sinusoidalStaffing a b μ ω) t| ≤ |b| * |ω| / sqrt (μ ^ 2 + ω ^ 2) := by
  rw [deriv_sinusoidalStaffing, abs_mul, abs_div, abs_mul, abs_of_pos h]
  have htrig : |ω * sin (ω * t) + μ * cos (ω * t)| ≤ sqrt (μ ^ 2 + ω ^ 2) := by
    simpa [add_comm] using abs_mul_sin_add_mul_cos_le_sqrt ω μ (ω * t)
  exact (mul_le_mul_of_nonneg_left htrig (by positivity)).trans_eq (div_mul_sqrt_eq_div_sqrt h)

/-- Positivity of `sinusoidalStaffing` under `|b| / √(μ² + ω²) < a / μ`. -/
theorem sinusoidalStaffing_pos_of_lt_div {a b μ ω : ℝ} (hμ : 0 < μ)
    (h : |b| / sqrt (μ ^ 2 + ω ^ 2) < a / μ) (t : ℝ) : 0 < sinusoidalStaffing a b μ ω t := by
  linarith [(abs_le.1 (abs_sinusoidalStaffing_sub_le (μ := μ) (ω := ω) (by positivity) a b t)).1]

/-- Positivity of `sinusoidalStaffing` whenever `0 < μ` and `|b| < a`. -/
theorem sinusoidalStaffing_pos {a b μ ω : ℝ} (hμ : 0 < μ) (h : |b| < a) (t : ℝ) :
    0 < sinusoidalStaffing a b μ ω t := sinusoidalStaffing_pos_of_lt_div hμ
  ((div_le_div_of_nonneg_left (abs_nonneg b) hμ
    (le_sqrt_of_sq_le (by nlinarith [sq_nonneg ω]))).trans_lt (div_lt_div_of_pos_right h hμ)) t

/-- Non-preemptive removal feasibility: $-\mu m(t) < m'(t)$ whenever `μ ≠ 0` and `|b| < a`. -/
theorem sinusoidalStaffing_nonpreemptive_removal {a b μ ω : ℝ} (hμ : μ ≠ 0) (h : |b| < a) (t : ℝ) :
    -(μ * sinusoidalStaffing a b μ ω t) < deriv (sinusoidalStaffing a b μ ω) t := by
  have hsin : |b * sin (ω * t)| ≤ |b| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg b) (abs_sin_le_one _)
  linarith [sinusoidalStaffing_ode hμ a b ω t, (abs_le.1 hsin).1]

/-- Sharp symmetric bound `|m'(t)| < μ * m(t)` whenever `μ ≠ 0` and `|b| < a`. -/
theorem abs_deriv_sinusoidalStaffing_lt_mul {a b μ ω : ℝ} (hμ : μ ≠ 0) (h : |b| < a) (t : ℝ) :
    |deriv (sinusoidalStaffing a b μ ω) t| < μ * sinusoidalStaffing a b μ ω t := by
  have hpos : 0 < μ ^ 2 + ω ^ 2 := by positivity
  rw [abs_lt]; refine ⟨sinusoidalStaffing_nonpreemptive_removal hμ h t, ?_⟩
  set s := (μ ^ 2 - ω ^ 2) * sin (ω * t) - 2 * μ * ω * cos (ω * t)
  have hdiff : μ * sinusoidalStaffing a b μ ω t - deriv (sinusoidalStaffing a b μ ω) t =
      a + b / (μ ^ 2 + ω ^ 2) * s := by
    rw [sinusoidalStaffing_apply, deriv_sinusoidalStaffing]; simp only [s]; field_simp; ring
  have htrig : |s| ≤ μ ^ 2 + ω ^ 2 := by
    have := abs_mul_sin_sub_mul_cos_le_sqrt (μ ^ 2 - ω ^ 2) (2 * μ * ω) (ω * t)
    rwa [show (μ ^ 2 - ω ^ 2) ^ 2 + (2 * μ * ω) ^ 2 = (μ ^ 2 + ω ^ 2) ^ 2 by ring,
      sqrt_sq hpos.le] at this
  have hosc : |b / (μ ^ 2 + ω ^ 2) * s| ≤ |b| := by
    rw [abs_mul, abs_div, abs_of_pos hpos]
    exact (mul_le_mul_of_nonneg_left htrig (by positivity)).trans_eq (div_mul_cancel₀ _ hpos.ne')
  linarith [(abs_le.1 hosc).1]

/-- Corollary from the triangle-inequality condition `|b| * (|ω| + μ) < a * √(μ² + ω²)`. -/
theorem abs_deriv_sinusoidalStaffing_lt_of_triangle {a b μ ω : ℝ} (hμ : 0 < μ)
    (h : |b| * (|ω| + μ) < a * sqrt (μ ^ 2 + ω ^ 2)) (t : ℝ) :
    |deriv (sinusoidalStaffing a b μ ω) t| < μ * sinusoidalStaffing a b μ ω t := by
  have hrt : sqrt (μ ^ 2 + ω ^ 2) ≤ |ω| + μ :=
    (sqrt_le_sqrt (by have := (sq_abs ω).symm; nlinarith [abs_nonneg ω])).trans_eq
      (sqrt_sq (by linarith [abs_nonneg ω]))
  exact abs_deriv_sinusoidalStaffing_lt_mul hμ.ne' (by
    have := sqrt_pos.2 (show 0 < μ ^ 2 + ω ^ 2 by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hrt (abs_nonneg b)]) t

/-- Periodicity of `sinusoidalStaffing` with period $2\pi / \omega$ for $\omega \ne 0$. -/
theorem sinusoidalStaffing_periodic {ω : ℝ} (hω : ω ≠ 0) (a b μ t : ℝ) :
    sinusoidalStaffing a b μ ω (t + 2 * Real.pi / ω) = sinusoidalStaffing a b μ ω t := by
  simp only [sinusoidalStaffing_apply, mul_add, mul_div_cancel₀ _ hω,
    sin_add_two_pi, cos_add_two_pi]
end SinusoidalStaffing

/-! ### 4. Single-pool Erlang-A fluid model -/

section ErlangAFluid
/-- Underloaded Erlang-A emptying time $\log(1 + \theta q_0 / (\mu m - \lambda)) / \theta$. -/
@[expose] noncomputable def erlangAQueueEmptyingTime (q₀ lam μ θ m : ℝ) : ℝ :=
  log (1 + θ * q₀ / (μ * m - lam)) / θ

@[simp, grind =] lemma erlangAQueueEmptyingTime_apply (q₀ lam μ θ m : ℝ) :
    erlangAQueueEmptyingTime q₀ lam μ θ m = log (1 + θ * q₀ / (μ * m - lam)) / θ := rfl

lemma erlangAQueueEmptyingTime_zero (lam μ θ m : ℝ) :
    erlangAQueueEmptyingTime 0 lam μ θ m = 0 := by simp

/-- Single-pool Erlang-A fluid queue trajectory. -/
@[expose] noncomputable def erlangAQueue (q₀ lam μ θ m t₀ t : ℝ) : ℝ :=
  if t ≤ t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m then
    affineRelaxationFrom q₀ (lam - μ * m) θ t₀ t else 0

@[simp, grind =] lemma erlangAQueue_apply (q₀ lam μ θ m t₀ t : ℝ) :
    erlangAQueue q₀ lam μ θ m t₀ t = if t ≤ t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m then
      affineRelaxationFrom q₀ (lam - μ * m) θ t₀ t else 0 := rfl

/-- Correctly time-shifted Erlang-A busy-server trajectory. -/
@[expose] noncomputable def erlangABusyShifted (q₀ lam μ θ m t₀ t : ℝ) : ℝ :=
  if t ≤ t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m then m
  else affineRelaxationFrom m lam μ (t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m) t

@[simp, grind =] lemma erlangABusyShifted_apply (q₀ lam μ θ m t₀ t : ℝ) :
    erlangABusyShifted q₀ lam μ θ m t₀ t = if t ≤ t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m then m
      else affineRelaxationFrom m lam μ (t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m) t := rfl

section ErlangAProps
variable {q₀ lam μ θ m t₀ t u : ℝ}
lemma erlangAQueueEmptyingTime_pos (hq₀ : 0 < q₀) (hlam : lam < μ * m) (hθ : 0 < θ) :
    0 < erlangAQueueEmptyingTime q₀ lam μ θ m :=
  div_pos (log_pos (by linarith [div_pos (mul_pos hθ hq₀) (sub_pos.2 hlam)])) hθ

lemma erlangAQueueEmptyingTime_nonneg (hq₀ : 0 ≤ q₀) (hlam : lam < μ * m) (hθ : 0 < θ) :
    0 ≤ erlangAQueueEmptyingTime q₀ lam μ θ m :=
  div_nonneg (log_nonneg (by
    linarith [div_nonneg (mul_nonneg hθ.le hq₀) (sub_pos.2 hlam).le])) hθ.le

lemma erlangAQueue_of_le (ht : t ≤ t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m) :
    erlangAQueue q₀ lam μ θ m t₀ t = affineRelaxationFrom q₀ (lam - μ * m) θ t₀ t := by
  simp only [erlangAQueue_apply, ht, ↓reduceIte]

lemma erlangAQueue_of_gt (ht : t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m < t) :
    erlangAQueue q₀ lam μ θ m t₀ t = 0 := by simp only [erlangAQueue_apply, not_le.2 ht, ↓reduceIte]

/-- The affine queue relaxation hits `0` at `t₀ + erlangAQueueEmptyingTime`. -/
theorem affineRelaxationFrom_erlangAQueueEmptyingTime (hq₀ : 0 ≤ q₀) (hlam : lam < μ * m)
    (hθ : 0 < θ) (t₀ : ℝ) : affineRelaxationFrom q₀ (lam - μ * m) θ t₀
      (t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m) = 0 := by
  have hgap : 0 < μ * m - lam := sub_pos.2 hlam
  have harg : 0 < 1 + θ * q₀ / (μ * m - lam) := by
    linarith [div_nonneg (mul_nonneg hθ.le hq₀) hgap.le]
  simp only [affineRelaxationFrom_apply, erlangAQueueEmptyingTime_apply, add_sub_cancel_left]
  rw [show -θ * (log (1 + θ * q₀ / (μ * m - lam)) / θ) = -log (1 + θ * q₀ / (μ * m - lam)) by
    field_simp, exp_neg, exp_log harg]
  have := hθ.ne'; have := hgap.ne'; have : μ * m - lam + θ * q₀ ≠ 0 := by nlinarith
  field_simp; ring

lemma erlangAQueue_self (hq₀ : 0 ≤ q₀) (hlam : lam < μ * m) (hθ : 0 < θ) (t₀ : ℝ) :
    erlangAQueue q₀ lam μ θ m t₀ t₀ = q₀ := by
  rw [erlangAQueue_of_le (by linarith [erlangAQueueEmptyingTime_nonneg hq₀ hlam hθ]),
    affineRelaxationFrom_self]

/-- `erlangAQueue` equals `0` at the emptying time `t*`. -/
theorem erlangAQueue_at_emptyingTime (hq₀ : 0 ≤ q₀) (hlam : lam < μ * m) (hθ : 0 < θ) (t₀ : ℝ) :
    erlangAQueue q₀ lam μ θ m t₀ (t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m) = 0 := by
  rw [erlangAQueue_of_le le_rfl, affineRelaxationFrom_erlangAQueueEmptyingTime hq₀ hlam hθ t₀]

/-- Continuity of `erlangAQueue` on all of `ℝ` in the underloaded regime. -/
theorem continuous_erlangAQueue (hq₀ : 0 ≤ q₀) (hlam : lam < μ * m) (hθ : 0 < θ) (t₀ : ℝ) :
    Continuous (erlangAQueue q₀ lam μ θ m t₀) := Continuous.if_le
  (continuous_affineRelaxationFrom q₀ (lam - μ * m) θ t₀) continuous_const continuous_id
  continuous_const fun _ ht ↦ ht ▸ affineRelaxationFrom_erlangAQueueEmptyingTime hq₀ hlam hθ t₀

/-- Strict positivity of `erlangAQueue` strictly before the emptying time `t*`. -/
theorem erlangAQueue_pos_of_lt (hq₀ : 0 ≤ q₀) (hlam : lam < μ * m) (hθ : 0 < θ)
    (ht : t < t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m) : 0 < erlangAQueue q₀ lam μ θ m t₀ t := by
  rw [erlangAQueue_of_le ht.le]
  have hneg : (lam - μ * m) / θ < q₀ := lt_of_lt_of_le (div_neg_of_neg_of_pos (by linarith) hθ) hq₀
  linarith [strictAnti_affineRelaxationFrom hneg hθ t₀ ht,
    affineRelaxationFrom_erlangAQueueEmptyingTime hq₀ hlam hθ t₀]

/-- Nonnegativity of `erlangAQueue` for all `t : ℝ` in the underloaded regime. -/
theorem erlangAQueue_nonneg (hq₀ : 0 ≤ q₀) (hlam : lam < μ * m) (hθ : 0 < θ) (t₀ t : ℝ) :
    0 ≤ erlangAQueue q₀ lam μ θ m t₀ t := by
  rcases lt_trichotomy t (t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m) with h | rfl | h
  · exact (erlangAQueue_pos_of_lt hq₀ hlam hθ h).le
  · rw [erlangAQueue_at_emptyingTime hq₀ hlam hθ t₀]
  · rw [erlangAQueue_of_gt h]

/-- `erlangAQueue` satisfies $q' = \lambda - \mu m - \theta q$ within `(-∞, t*]`. -/
theorem hasDerivWithinAt_erlangAQueue_Iic (hθ : θ ≠ 0) (t₀ : ℝ)
    (hu : u ∈ Iic (t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m)) :
    HasDerivWithinAt (erlangAQueue q₀ lam μ θ m t₀)
      (lam - μ * m - θ * erlangAQueue q₀ lam μ θ m t₀ u)
      (Iic (t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m)) u := by
  rw [erlangAQueue_of_le hu]
  exact ((hasDerivAt_affineRelaxationFrom hθ q₀ (lam - μ * m) t₀ u).hasDerivWithinAt
    (s := Iic _)).congr (fun _ hv ↦ erlangAQueue_of_le hv) (erlangAQueue_of_le hu)

/-- `erlangAQueue` satisfies $q' = \lambda - \mu m - \theta q$ at every `u < t*`. -/
theorem hasDerivAt_erlangAQueue_of_lt (hθ : θ ≠ 0)
    (hu : u < t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m) :
    HasDerivAt (erlangAQueue q₀ lam μ θ m t₀)
      (lam - μ * m - θ * erlangAQueue q₀ lam μ θ m t₀ u) u :=
  (hasDerivWithinAt_erlangAQueue_Iic hθ t₀ hu.le).hasDerivAt (Iic_mem_nhds hu)

/-- `erlangAQueue` satisfies $q' = 0$ within `[t*, ∞)`. -/
theorem hasDerivWithinAt_erlangAQueue_Ici (hq₀ : 0 ≤ q₀) (hlam : lam < μ * m) (hθ : 0 < θ)
    (t₀ : ℝ) (hu : u ∈ Ici (t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m)) :
    HasDerivWithinAt (erlangAQueue q₀ lam μ θ m t₀) 0
      (Ici (t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m)) u := by
  have hz : ∀ v ∈ Ici (t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m),
      erlangAQueue q₀ lam μ θ m t₀ v = 0 := fun v hv ↦
    (eq_or_lt_of_le hv).elim (fun h ↦ h ▸ erlangAQueue_at_emptyingTime hq₀ hlam hθ t₀)
      erlangAQueue_of_gt
  exact (hasDerivWithinAt_const u _ (0 : ℝ)).congr hz (hz u hu)

/-- `erlangAQueue` satisfies $q' = 0$ at every `u > t*`. -/
theorem hasDerivAt_erlangAQueue_of_gt (hu : t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m < u) :
    HasDerivAt (erlangAQueue q₀ lam μ θ m t₀) 0 u :=
  (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
    (eventually_of_mem (Ioi_mem_nhds hu) fun _ hv ↦ erlangAQueue_of_gt hv)

/-- Two-regime uniqueness for the Erlang-A fluid queue trajectory on `[t₀, ∞)`. -/
theorem eq_erlangAQueue_of_hasDerivWithinAt {q : ℝ → ℝ} (hq₀ : 0 ≤ q₀) (hlam : lam < μ * m)
    (hθ : 0 < θ) (hinit : q t₀ = q₀)
    (hpre : ∀ v ∈ Icc t₀ (t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m),
      HasDerivWithinAt q (lam - μ * m - θ * q v)
        (Icc t₀ (t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m)) v)
    (hpost : ∀ v ∈ Ici (t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m),
      HasDerivWithinAt q 0 (Ici (t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m)) v)
    (ht : t₀ ≤ t) : q t = erlangAQueue q₀ lam μ θ m t₀ t := by
  set tstar := t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m
  have hge : t₀ ≤ tstar := by linarith [erlangAQueueEmptyingTime_nonneg hq₀ hlam hθ]
  have hpre_eq : ∀ v ∈ Icc t₀ tstar, q v = affineRelaxationFrom q₀ (lam - μ * m) θ t₀ v :=
    fun v hv ↦ hinit ▸ eq_affineRelaxationFrom_of_hasDerivWithinAt_Icc hθ.ne' hge hpre hv
  by_cases hle : t ≤ tstar
  · rw [erlangAQueue_of_le hle]; exact hpre_eq t ⟨ht, hle⟩
  · have hgt := lt_of_not_ge hle
    have hsol := eq_expDecayFrom_of_hasDerivWithinAt_Ici (x := q) (μ := 0) (t₀ := tstar)
      (by simpa using hpost) hgt.le
    rw [erlangAQueue_of_gt hgt, hsol, (hpre_eq tstar ⟨hge, le_rfl⟩).trans
      (affineRelaxationFrom_erlangAQueueEmptyingTime hq₀ hlam hθ t₀), expDecayFrom_zero_left]

lemma erlangABusyShifted_of_le (ht : t ≤ t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m) :
    erlangABusyShifted q₀ lam μ θ m t₀ t = m := by
  simp only [erlangABusyShifted_apply, ht, ↓reduceIte]

lemma erlangABusyShifted_of_gt (ht : t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m < t) :
    erlangABusyShifted q₀ lam μ θ m t₀ t =
      affineRelaxationFrom m lam μ (t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m) t := by
  simp only [erlangABusyShifted_apply, not_le.2 ht, ↓reduceIte]

/-- Continuity of `erlangABusyShifted` on all of `ℝ` (unconditional). -/
theorem continuous_erlangABusyShifted (q₀ lam μ θ m t₀ : ℝ) :
    Continuous (erlangABusyShifted q₀ lam μ θ m t₀) := Continuous.if_le continuous_const
  (continuous_affineRelaxationFrom m lam μ (t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m))
  continuous_id continuous_const fun _ ht ↦ by rw [ht, affineRelaxationFrom_self]

/-- `erlangABusyShifted` has derivative `0` within `(-∞, t*]`. -/
theorem hasDerivWithinAt_erlangABusyShifted_Iic (q₀ lam μ θ m t₀ : ℝ)
    (hu : u ∈ Iic (t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m)) :
    HasDerivWithinAt (erlangABusyShifted q₀ lam μ θ m t₀) 0
      (Iic (t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m)) u := (hasDerivWithinAt_const u _ m).congr
  (fun _ hv ↦ erlangABusyShifted_of_le hv) (erlangABusyShifted_of_le hu)

/-- `erlangABusyShifted` satisfies $z' = 0$ at every `u < t*`. -/
theorem hasDerivAt_erlangABusyShifted_of_lt (hu : u < t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m) :
    HasDerivAt (erlangABusyShifted q₀ lam μ θ m t₀) 0 u :=
  (hasDerivWithinAt_erlangABusyShifted_Iic q₀ lam μ θ m t₀ hu.le).hasDerivAt (Iic_mem_nhds hu)

/-- `erlangABusyShifted` satisfies $z' = \lambda - \mu z$ within `[t*, ∞)` for `μ ≠ 0`. -/
theorem hasDerivWithinAt_erlangABusyShifted_Ici (hμ : μ ≠ 0) (q₀ lam θ m t₀ : ℝ)
    (hu : u ∈ Ici (t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m)) :
    HasDerivWithinAt (erlangABusyShifted q₀ lam μ θ m t₀)
      (lam - μ * erlangABusyShifted q₀ lam μ θ m t₀ u)
      (Ici (t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m)) u := by
  set tstar := t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m
  have heq : ∀ v ∈ Ici tstar, erlangABusyShifted q₀ lam μ θ m t₀ v =
      affineRelaxationFrom m lam μ tstar v := fun v hv ↦ (eq_or_lt_of_le hv).elim
    (fun h ↦ by rw [← h, erlangABusyShifted_of_le le_rfl, affineRelaxationFrom_self])
    erlangABusyShifted_of_gt
  rw [heq u hu]
  exact ((hasDerivAt_affineRelaxationFrom hμ m lam tstar u).hasDerivWithinAt
    (s := Ici tstar)).congr heq (heq u hu)

/-- `erlangABusyShifted` satisfies $z' = \lambda - \mu z$ at every `u > t*` for `μ ≠ 0`. -/
theorem hasDerivAt_erlangABusyShifted_of_gt (hμ : μ ≠ 0)
    (hu : t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m < u) :
    HasDerivAt (erlangABusyShifted q₀ lam μ θ m t₀)
      (lam - μ * erlangABusyShifted q₀ lam μ θ m t₀ u) u :=
  (hasDerivWithinAt_erlangABusyShifted_Ici hμ q₀ lam θ m t₀ hu.le).hasDerivAt (Ici_mem_nhds hu)

/-- Underloaded `erlangABusyShifted` stays in `[lam / μ, m]` for all `t : ℝ`. -/
theorem erlangABusyShifted_mem_Icc (hlam : lam < μ * m) (hμ : 0 < μ) (t₀ t : ℝ) :
    erlangABusyShifted q₀ lam μ θ m t₀ t ∈ Icc (lam / μ) m := by
  have hle : lam / μ ≤ m := (div_le_iff₀ hμ).2 (by linarith)
  by_cases ht : t ≤ t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m
  · rw [erlangABusyShifted_of_le ht]; exact ⟨hle, le_rfl⟩
  · rw [erlangABusyShifted_of_gt (lt_of_not_ge ht)]
    exact affineRelaxationFrom_mem_Icc_of_ge hle hμ (le_of_not_ge ht)

/-- Asymptotic convergence of `erlangABusyShifted` to `lam / μ` as `t → ∞` for `0 < μ`. -/
theorem tendsto_erlangABusyShifted_atTop (hμ : 0 < μ) (t₀ : ℝ) :
    Tendsto (erlangABusyShifted q₀ lam μ θ m t₀) atTop (𝓝 (lam / μ)) :=
  (tendsto_affineRelaxationFrom_atTop hμ (t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m)).congr'
    (eventually_of_mem (eventually_gt_atTop _) fun _ ht ↦ (erlangABusyShifted_of_gt ht).symm)

/-- Two-regime uniqueness for `erlangABusyShifted` on `[t₀, ∞)`. -/
theorem eq_erlangABusyShifted_of_hasDerivWithinAt {z : ℝ → ℝ} (hq₀ : 0 ≤ q₀) (hlam : lam < μ * m)
    (hμ : μ ≠ 0) (hθ : 0 < θ) (hinit : z t₀ = m)
    (hpre : ∀ v ∈ Icc t₀ (t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m),
      HasDerivWithinAt z 0 (Icc t₀ (t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m)) v)
    (hpost : ∀ v ∈ Ici (t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m),
      HasDerivWithinAt z (lam - μ * z v) (Ici (t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m)) v)
    (ht : t₀ ≤ t) : z t = erlangABusyShifted q₀ lam μ θ m t₀ t := by
  set tstar := t₀ + erlangAQueueEmptyingTime q₀ lam μ θ m
  have hge : t₀ ≤ tstar := by linarith [erlangAQueueEmptyingTime_nonneg hq₀ hlam hθ]
  have hpre_eq : ∀ v ∈ Icc t₀ tstar, z v = m := fun v hv ↦ by
    have hsol := eq_expDecayFrom_of_hasDerivWithinAt_Icc (μ := 0) hge
      (fun w hw ↦ by simpa using hpre w hw) hv
    rwa [hinit, expDecayFrom_zero_rate] at hsol
  by_cases hle : t ≤ tstar
  · rw [erlangABusyShifted_of_le hle]; exact hpre_eq t ⟨ht, hle⟩
  · have hgt := lt_of_not_ge hle; rw [erlangABusyShifted_of_gt hgt]
    have hsol := eq_affineRelaxationFrom_of_hasDerivWithinAt_Ici hμ hpost hgt.le
    rwa [hpre_eq tstar ⟨hge, le_rfl⟩] at hsol

/-- Overloaded regime `μ * m ≤ lam`: queue stays nonnegative on `[t₀, ∞)`. -/
theorem affineRelaxationFrom_overloaded_nonneg (hq₀ : 0 ≤ q₀) (hlam : μ * m ≤ lam) (hθ : 0 < θ)
    (ht : t₀ ≤ t) : 0 ≤ affineRelaxationFrom q₀ (lam - μ * m) θ t₀ t := by
  have hlim : 0 ≤ (lam - μ * m) / θ := div_nonneg (sub_nonneg.2 hlam) hθ.le
  exact (le_total ((lam - μ * m) / θ) q₀).elim
    (fun h ↦ hlim.trans (affineRelaxationFrom_mem_Icc_of_ge h hθ ht).1)
    (fun h ↦ hq₀.trans (affineRelaxationFrom_mem_Icc_of_le h hθ ht).1)

/-- Overloaded convergence of `affineRelaxationFrom` to `(lam - μ * m) / θ`. -/
theorem tendsto_affineRelaxationFrom_overloaded (hθ : 0 < θ) (t₀ : ℝ) :
    Tendsto (affineRelaxationFrom q₀ (lam - μ * m) θ t₀) atTop (𝓝 ((lam - μ * m) / θ)) :=
  tendsto_affineRelaxationFrom_atTop hθ t₀
end ErlangAProps
end ErlangAFluid

/-! ### 5. Cascaded two-rate linear ODE -/

section CascadedExp
/-- Non-resonant ($\theta \ne \mu$) solution of $q'(t) = c z_0 e^{-\mu(t - t_0)} - \theta q(t)$. -/
@[expose] noncomputable def cascadedExpNonRes (q₀ c z₀ μ θ t₀ t : ℝ) : ℝ :=
  q₀ * exp (-θ * (t - t₀)) + (c * z₀ / (θ - μ)) * (exp (-μ * (t - t₀)) - exp (-θ * (t - t₀)))

@[simp, grind =] lemma cascadedExpNonRes_apply (q₀ c z₀ μ θ t₀ t : ℝ) :
    cascadedExpNonRes q₀ c z₀ μ θ t₀ t = q₀ * exp (-θ * (t - t₀)) +
      (c * z₀ / (θ - μ)) * (exp (-μ * (t - t₀)) - exp (-θ * (t - t₀))) := rfl

lemma cascadedExpNonRes_self (q₀ c z₀ μ θ t₀ : ℝ) :
    cascadedExpNonRes q₀ c z₀ μ θ t₀ t₀ = q₀ := by simp

/-- Resonant ($\theta = \mu$) solution of $q'(t) = c z_0 e^{-\mu(t - t_0)} - \mu q(t)$. -/
@[expose] noncomputable def cascadedExpRes (q₀ c z₀ μ t₀ t : ℝ) : ℝ :=
  (q₀ + c * z₀ * (t - t₀)) * exp (-μ * (t - t₀))

@[simp, grind =] lemma cascadedExpRes_apply (q₀ c z₀ μ t₀ t : ℝ) :
    cascadedExpRes q₀ c z₀ μ t₀ t = (q₀ + c * z₀ * (t - t₀)) * exp (-μ * (t - t₀)) := rfl

lemma cascadedExpRes_self (q₀ c z₀ μ t₀ : ℝ) : cascadedExpRes q₀ c z₀ μ t₀ t₀ = q₀ := by simp

/-- Unified solution of $q'(t) = c z_0 e^{-\mu(t - t_0)} - \theta q(t)$ for all `μ, θ : ℝ`. -/
@[expose] noncomputable def cascadedExpSol (q₀ c z₀ μ θ t₀ t : ℝ) : ℝ :=
  if θ = μ then cascadedExpRes q₀ c z₀ μ t₀ t else cascadedExpNonRes q₀ c z₀ μ θ t₀ t

@[simp, grind =] lemma cascadedExpSol_apply (q₀ c z₀ μ θ t₀ t : ℝ) :
    cascadedExpSol q₀ c z₀ μ θ t₀ t =
      if θ = μ then cascadedExpRes q₀ c z₀ μ t₀ t else cascadedExpNonRes q₀ c z₀ μ θ t₀ t := rfl

lemma cascadedExpSol_eq_res (q₀ c z₀ μ t₀ t : ℝ) :
    cascadedExpSol q₀ c z₀ μ μ t₀ t = cascadedExpRes q₀ c z₀ μ t₀ t := by simp

lemma cascadedExpSol_of_ne {μ θ : ℝ} (h : θ ≠ μ) (q₀ c z₀ t₀ t : ℝ) :
    cascadedExpSol q₀ c z₀ μ θ t₀ t = cascadedExpNonRes q₀ c z₀ μ θ t₀ t := by
  simp only [cascadedExpSol_apply, h, ↓reduceIte]

lemma cascadedExpSol_self (q₀ c z₀ μ θ t₀ : ℝ) : cascadedExpSol q₀ c z₀ μ θ t₀ t₀ = q₀ := by
  by_cases h : θ = μ <;> simp [h]

/-- Exact derivative of the non-resonant cascaded solution for `θ ≠ μ`. -/
theorem hasDerivAt_cascadedExpNonRes {μ θ : ℝ} (h : θ ≠ μ) (q₀ c z₀ t₀ t : ℝ) :
    HasDerivAt (cascadedExpNonRes q₀ c z₀ μ θ t₀)
      (c * z₀ * exp (-μ * (t - t₀)) - θ * cascadedExpNonRes q₀ c z₀ μ θ t₀ t) t := by
  have h1 := hasDerivAt_exp_neg_mul θ t₀ t; have := sub_ne_zero.2 h
  rw [show c * z₀ * exp (-μ * (t - t₀)) - θ * cascadedExpNonRes q₀ c z₀ μ θ t₀ t =
      q₀ * (-θ * exp (-θ * (t - t₀))) + c * z₀ / (θ - μ) *
        (-μ * exp (-μ * (t - t₀)) - -θ * exp (-θ * (t - t₀))) by
    simp only [cascadedExpNonRes_apply]; field_simp; ring]
  exact (h1.const_mul q₀).add
    (((hasDerivAt_exp_neg_mul μ t₀ t).sub h1).const_mul (c * z₀ / (θ - μ)))

/-- Exact derivative of the resonant cascaded solution (`θ = μ`). -/
theorem hasDerivAt_cascadedExpRes (q₀ c z₀ μ t₀ t : ℝ) :
    HasDerivAt (cascadedExpRes q₀ c z₀ μ t₀)
      (c * z₀ * exp (-μ * (t - t₀)) - μ * cascadedExpRes q₀ c z₀ μ t₀ t) t := by
  have hlin : HasDerivAt (fun u : ℝ ↦ q₀ + c * z₀ * (u - t₀)) (c * z₀) t := by
    simpa [mul_one] using (((hasDerivAt_id t).sub_const t₀).const_mul (c * z₀)).const_add q₀
  rw [show c * z₀ * exp (-μ * (t - t₀)) - μ * cascadedExpRes q₀ c z₀ μ t₀ t =
      c * z₀ * exp (-μ * (t - t₀)) + (q₀ + c * z₀ * (t - t₀)) * (-μ * exp (-μ * (t - t₀))) by
    simp only [cascadedExpRes_apply]; ring]; exact hlin.mul (hasDerivAt_exp_neg_mul μ t₀ t)

/-- Unified `HasDerivAt` for `cascadedExpSol` for all `μ, θ : ℝ`. -/
theorem hasDerivAt_cascadedExpSol (q₀ c z₀ μ θ t₀ t : ℝ) :
    HasDerivAt (cascadedExpSol q₀ c z₀ μ θ t₀)
      (c * z₀ * exp (-μ * (t - t₀)) - θ * cascadedExpSol q₀ c z₀ μ θ t₀ t) t := by
  by_cases h : θ = μ
  · subst h; rw [show cascadedExpSol q₀ c z₀ θ θ t₀ = cascadedExpRes q₀ c z₀ θ t₀ from
      funext (cascadedExpSol_eq_res q₀ c z₀ θ t₀)]; exact hasDerivAt_cascadedExpRes q₀ c z₀ θ t₀ t
  · rw [show cascadedExpSol q₀ c z₀ μ θ t₀ = cascadedExpNonRes q₀ c z₀ μ θ t₀ from
      funext (cascadedExpSol_of_ne h q₀ c z₀ t₀)]; exact hasDerivAt_cascadedExpNonRes h q₀ c z₀ t₀ t

lemma continuous_cascadedExpSol (q₀ c z₀ μ θ t₀ : ℝ) : Continuous (cascadedExpSol q₀ c z₀ μ θ t₀) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_cascadedExpSol q₀ c z₀ μ θ t₀ t).continuousAt
section CascadedProps
variable {q : ℝ → ℝ} {q₀ c z₀ μ θ t₀ t : ℝ}
/-- Uniqueness for the cascaded two-rate ODE on any order-connected set `J` containing `t₀`. -/
theorem eq_cascadedExpSol_of_hasDerivWithinAt {J : Set ℝ} (hJc : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (hq : ∀ u ∈ J, HasDerivWithinAt q (c * z₀ * exp (-μ * (u - t₀)) - θ * q u) J u) (ht : t ∈ J) :
    q t = cascadedExpSol (q t₀) c z₀ μ θ t₀ t := by
  have hsol := eq_expDecayFrom_of_hasDerivWithinAt hJc ht₀ (μ := θ)
    (x := fun v ↦ q v - cascadedExpSol (q t₀) c z₀ μ θ t₀ v) (fun u hu ↦ by
      convert (hq u hu).sub
        (hasDerivAt_cascadedExpSol (q t₀) c z₀ μ θ t₀ u).hasDerivWithinAt using 1; ring) ht
  rw [cascadedExpSol_self, sub_self, expDecayFrom_zero_left] at hsol; linarith

/-- Global uniqueness for the cascaded two-rate ODE on `ℝ`. -/
theorem eq_cascadedExpSol_of_hasDerivAt
    (hq : ∀ u : ℝ, HasDerivAt q (c * z₀ * exp (-μ * (u - t₀)) - θ * q u) u) (t : ℝ) :
    q t = cascadedExpSol (q t₀) c z₀ μ θ t₀ t := eq_cascadedExpSol_of_hasDerivWithinAt
  ordConnected_univ (mem_univ t₀) (fun u _ ↦ (hq u).hasDerivWithinAt) (mem_univ t)

/-- Uniqueness for the cascaded two-rate ODE on `[t₀, ∞)`. -/
theorem eq_cascadedExpSol_of_hasDerivWithinAt_Ici
    (hq : ∀ u ∈ Ici t₀, HasDerivWithinAt q (c * z₀ * exp (-μ * (u - t₀)) - θ * q u) (Ici t₀) u)
    (ht : t₀ ≤ t) : q t = cascadedExpSol (q t₀) c z₀ μ θ t₀ t :=
  eq_cascadedExpSol_of_hasDerivWithinAt ordConnected_Ici self_mem_Ici hq ht

/-- Continuity of `cascadedExpSol` across resonance `θ → μ`. -/
theorem tendsto_cascadedExpSol_resonance (q₀ c z₀ μ t₀ t : ℝ) :
    Tendsto (fun θ ↦ cascadedExpSol q₀ c z₀ μ θ t₀ t) (𝓝 μ)
      (𝓝 (cascadedExpRes q₀ c z₀ μ t₀ t)) := by
  let g : ℝ → ℝ := fun x ↦ exp (-x * (t - t₀))
  have hg : HasDerivAt g (-(t - t₀) * exp (-μ * (t - t₀))) μ := by
    convert (show HasDerivAt (fun x : ℝ ↦ -x * (t - t₀)) (-(t - t₀)) μ by
      simpa using ((hasDerivAt_id μ).neg).mul_const (t - t₀)).exp using 1; ring
  have hcomb : Tendsto (fun θ ↦ q₀ * g θ - c * z₀ * slope g μ θ) (𝓝[≠] μ)
      (𝓝 (cascadedExpRes q₀ c z₀ μ t₀ t)) := by
    rw [show cascadedExpRes q₀ c z₀ μ t₀ t = q₀ * g μ - c * z₀ * (-(t - t₀) * exp (-μ * (t - t₀)))
      by simp only [g, cascadedExpRes_apply]; ring]
    exact ((hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).const_mul q₀).sub
      (hg.tendsto_slope.const_mul (c * z₀))
  have hwithin : Tendsto (fun θ ↦ cascadedExpSol q₀ c z₀ μ θ t₀ t) (𝓝[≠] μ)
      (𝓝 (cascadedExpRes q₀ c z₀ μ t₀ t)) := hcomb.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with θ hne
    rw [cascadedExpSol_of_ne hne, cascadedExpNonRes_apply, slope_def_field]; simp only [g]; ring
  rw [← cascadedExpSol_eq_res q₀ c z₀ μ t₀ t] at hwithin ⊢
  exact (continuousAt_iff_punctured_nhds.2 hwithin).tendsto

/-- Nonnegativity of `cascadedExpSol` for `t ≥ t₀` whenever `0 ≤ q₀` and `0 ≤ c * z₀`. -/
theorem cascadedExpSol_nonneg (hq₀ : 0 ≤ q₀) (hcz : 0 ≤ c * z₀) (ht : t₀ ≤ t) :
    0 ≤ cascadedExpSol q₀ c z₀ μ θ t₀ t := by
  by_cases h : θ = μ
  · subst h; rw [cascadedExpSol_eq_res, cascadedExpRes_apply]
    exact mul_nonneg (add_nonneg hq₀ (mul_nonneg hcz (sub_nonneg.2 ht))) (exp_nonneg _)
  · rw [cascadedExpSol_of_ne h, cascadedExpNonRes_apply,
      show c * z₀ / (θ - μ) * (exp (-μ * (t - t₀)) - exp (-θ * (t - t₀))) =
        c * z₀ * ((exp (-μ * (t - t₀)) - exp (-θ * (t - t₀))) / (θ - μ)) by ring]
    exact add_nonneg (mul_nonneg hq₀ (exp_nonneg _)) (mul_nonneg hcz ((lt_or_gt_of_ne h).elim
      (fun hlt ↦ div_nonneg_of_nonpos
        (sub_nonpos.2 (exp_le_exp.2 (by nlinarith))) (sub_neg.2 hlt).le)
      (fun hgt ↦ div_nonneg (sub_nonneg.2 (exp_le_exp.2 (by nlinarith))) (sub_pos.2 hgt).le)))

/-- Asymptotic decay of `cascadedExpSol` to `0` as `t → ∞` for `0 < μ` and `0 < θ`. -/
theorem tendsto_cascadedExpSol_atTop (hμ : 0 < μ) (hθ : 0 < θ) (t₀ : ℝ) :
    Tendsto (cascadedExpSol q₀ c z₀ μ θ t₀) atTop (𝓝 0) := by
  by_cases h : θ = μ
  · subst h; rw [show cascadedExpSol q₀ c z₀ θ θ t₀ = fun t ↦ expDecayFrom q₀ θ t₀ t +
        (c * z₀ / θ) * ((θ * (t - t₀)) ^ 1 * exp (-(θ * (t - t₀)))) from funext fun t ↦ by
      rw [cascadedExpSol_eq_res, cascadedExpRes_apply, expDecayFrom_apply, pow_one, neg_mul]
      have := hθ.ne'; field_simp]
    have hscale : Tendsto (fun t : ℝ ↦ θ * (t - t₀)) atTop atTop :=
      (tendsto_id.const_mul_atTop hθ).comp (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)
    have h2 := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hscale).const_mul (c * z₀ / θ)
    rw [mul_zero] at h2; have hsum := (tendsto_expDecayFrom_atTop (x₀ := q₀) hθ t₀).add h2
    rwa [add_zero] at hsum
  · rw [show cascadedExpSol q₀ c z₀ μ θ t₀ = fun t ↦ expDecayFrom q₀ θ t₀ t +
        (c * z₀ / (θ - μ)) * (expDecayFrom 1 μ t₀ t - expDecayFrom 1 θ t₀ t) from funext fun t ↦ by
      rw [cascadedExpSol_of_ne h]; simp]
    simpa using (tendsto_expDecayFrom_atTop (x₀ := q₀) hθ t₀).add
      (((tendsto_expDecayFrom_atTop (x₀ := 1) hμ t₀).sub
        (tendsto_expDecayFrom_atTop (x₀ := 1) hθ t₀)).const_mul (c * z₀ / (θ - μ)))

/-- Resonant antitone regime: `cascadedExpRes` is antitone on `[t₀, ∞)` when `c * z₀ ≤ μ * q₀`. -/
theorem antitoneOn_cascadedExpRes_Ici (hμ : 0 < μ) (hcz : 0 ≤ c * z₀) (hle : c * z₀ ≤ μ * q₀)
    (t₀ : ℝ) : AntitoneOn (cascadedExpRes q₀ c z₀ μ t₀) (Ici t₀) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici t₀) (continuous_iff_continuousAt.2 fun t ↦
      (hasDerivAt_cascadedExpRes q₀ c z₀ μ t₀ t).continuousAt).continuousOn
    (fun x _ ↦ (hasDerivAt_cascadedExpRes q₀ c z₀ μ t₀ x).differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  rw [(hasDerivAt_cascadedExpRes q₀ c z₀ μ t₀ x).deriv, cascadedExpRes_apply,
    show c * z₀ * exp (-μ * (x - t₀)) - μ * ((q₀ + c * z₀ * (x - t₀)) * exp (-μ * (x - t₀))) =
      (c * z₀ - μ * q₀ - μ * (c * z₀) * (x - t₀)) * exp (-μ * (x - t₀)) by ring]
  have : 0 ≤ μ * (c * z₀) * (x - t₀) :=
    mul_nonneg (mul_nonneg hμ.le hcz) (sub_pos.2 (mem_Ioi.1 (by rwa [interior_Ici] at hx))).le
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (exp_nonneg _)

/-- In the antitone resonant regime (`c * z₀ ≤ μ * q₀`), `sSup` on `[t₀, ∞)` equals `q₀`. -/
theorem sSup_cascadedExpRes_Ici_of_ge (hμ : 0 < μ) (hcz : 0 ≤ c * z₀) (hle : c * z₀ ≤ μ * q₀)
    (t₀ : ℝ) : sSup (cascadedExpRes q₀ c z₀ μ t₀ '' Ici t₀) = q₀ :=
  IsGreatest.csSup_eq ⟨⟨t₀, self_mem_Ici, cascadedExpRes_self q₀ c z₀ μ t₀⟩, by
    rintro _ ⟨t, ht, rfl⟩; simpa [cascadedExpRes_self] using
      antitoneOn_cascadedExpRes_Ici hμ hcz hle t₀ self_mem_Ici ht ht⟩

/-- Value of `cascadedExpRes` at its critical point `t₀ + 1 / μ - q₀ / (c * z₀)`. -/
theorem cascadedExpRes_peak_val (hμ : μ ≠ 0) (hcz : c * z₀ ≠ 0) (t₀ : ℝ) :
    cascadedExpRes q₀ c z₀ μ t₀ (t₀ + 1 / μ - q₀ / (c * z₀)) =
      (c * z₀ / μ) * exp (μ * q₀ / (c * z₀) - 1) := by
  set K := c * z₀; rw [cascadedExpRes_apply]
  change (q₀ + K * (t₀ + 1 / μ - q₀ / K - t₀)) * exp (-μ * (t₀ + 1 / μ - q₀ / K - t₀)) = _
  congr 1; · field_simp; ring
  · congr 1; field_simp; ring

/-- Strict peak inequality: below the peak at every `t ≠ t₀ + 1 / μ - q₀ / (c * z₀)`. -/
theorem cascadedExpRes_lt_peak_of_ne (hμ : 0 < μ) (hcz : 0 < c * z₀)
    (hne : t ≠ t₀ + 1 / μ - q₀ / (c * z₀)) :
    cascadedExpRes q₀ c z₀ μ t₀ t < (c * z₀ / μ) * exp (μ * q₀ / (c * z₀) - 1) := by
  set K := c * z₀; set u := μ * q₀ / K + μ * (t - t₀); have := hμ.ne'; have := hcz.ne'
  have hune : u - 1 ≠ 0 := fun h0 ↦ hne <| by
    have hu1 : μ * q₀ / K + μ * (t - t₀) = 1 := by linarith
    field_simp at hu1 ⊢; nlinarith
  have hfac : cascadedExpRes q₀ c z₀ μ t₀ t = (K / μ) * (u * exp (-μ * (t - t₀))) := by
    change (q₀ + K * (t - t₀)) * exp (-μ * (t - t₀)) =
      (K / μ) * ((μ * q₀ / K + μ * (t - t₀)) * exp (-μ * (t - t₀))); field_simp
  have hexp : exp (u - 1) * exp (-μ * (t - t₀)) = exp (μ * q₀ / K - 1) := by
    rw [← exp_add]; congr 1; simp only [u]; ring
  rw [hfac]; exact mul_lt_mul_of_pos_left
    (hexp ▸ mul_lt_mul_of_pos_right (by linarith [add_one_lt_exp hune]) (exp_pos _))
    (div_pos hcz hμ)

/-- Global upper bound for `cascadedExpRes` at every `t : ℝ`. -/
theorem cascadedExpRes_le_peak (hμ : 0 < μ) (hcz : 0 < c * z₀) (t₀ t : ℝ) :
    cascadedExpRes q₀ c z₀ μ t₀ t ≤ (c * z₀ / μ) * exp (μ * q₀ / (c * z₀) - 1) := by
  by_cases h : t = t₀ + 1 / μ - q₀ / (c * z₀)
  · rw [h, cascadedExpRes_peak_val hμ.ne' hcz.ne' t₀]
  · exact (cascadedExpRes_lt_peak_of_ne hμ hcz h).le

/-- Interior-peak resonant regime (`μ * q₀ < c * z₀`): peak time `> t₀` and `sSup` on `[t₀, ∞)`. -/
theorem sSup_cascadedExpRes_Ici_of_lt (hμ : 0 < μ) (hcz : 0 < c * z₀) (hlt : μ * q₀ < c * z₀)
    (t₀ : ℝ) : t₀ < t₀ + 1 / μ - q₀ / (c * z₀) ∧
      sSup (cascadedExpRes q₀ c z₀ μ t₀ '' Ici t₀) =
        (c * z₀ / μ) * exp (μ * q₀ / (c * z₀) - 1) := by
  have htpeak : t₀ < t₀ + 1 / μ - q₀ / (c * z₀) := by
    linarith [(div_lt_div_iff₀ hcz hμ).2 (show q₀ * μ < 1 * (c * z₀) by linarith)]
  refine ⟨htpeak, IsGreatest.csSup_eq ⟨⟨_, htpeak.le,
    cascadedExpRes_peak_val hμ.ne' hcz.ne' t₀⟩, ?_⟩⟩
  rintro _ ⟨t, _, rfl⟩; exact cascadedExpRes_le_peak hμ hcz t₀ t

lemma nonRes_peak_offset_pos (hμ : 0 < μ) (hθ : 0 < θ) (hne : θ ≠ μ) : 0 < log (θ / μ) / (θ - μ) :=
  (lt_or_gt_of_ne hne).elim (fun hlt ↦ div_pos_of_neg_of_neg
    (log_neg (div_pos hθ hμ) ((div_lt_one hμ).2 hlt)) (sub_neg.2 hlt))
    (fun hgt ↦ div_pos (log_pos ((one_lt_div hμ).2 hgt)) (sub_pos.2 hgt))

private lemma one_sub_exp_div_neg {u : ℝ} (hu : u ≠ 0) : (1 - exp u) / u < 0 :=
  (lt_or_gt_of_ne hu).elim (fun h ↦ div_neg_of_pos_of_neg (by linarith [exp_lt_one_iff.2 h]) h)
    (fun h ↦ div_neg_of_neg_of_pos (by linarith [one_lt_exp_iff.2 h]) h)

private lemma deriv_cascadedExpNonRes_zero_factor (hμ : 0 < μ) (hθ : 0 < θ) (hne : θ ≠ μ)
    (c z₀ t₀ x : ℝ) (hd : x - (t₀ + log (θ / μ) / (θ - μ)) ≠ 0) :
    deriv (cascadedExpNonRes 0 c z₀ μ θ t₀) x =
      c * z₀ * θ * exp (-θ * (x - t₀)) * (x - (t₀ + log (θ / μ) / (θ - μ))) *
        ((1 - exp ((θ - μ) * (x - (t₀ + log (θ / μ) / (θ - μ))))) /
          ((θ - μ) * (x - (t₀ + log (θ / μ) / (θ - μ))))) := by
  set d := x - (t₀ + log (θ / μ) / (θ - μ)); have hθμ : θ - μ ≠ 0 := sub_ne_zero.2 hne
  rw [(hasDerivAt_cascadedExpNonRes hne 0 c z₀ t₀ x).deriv, cascadedExpNonRes_apply]
  have hexp : μ * exp (-μ * (x - t₀)) = θ * exp (-θ * (x - t₀)) * exp ((θ - μ) * d) := by
    rw [show -μ * (x - t₀) = -θ * (x - t₀) + log (θ / μ) + (θ - μ) * d by
      simp only [d]; field_simp; ring, exp_add, exp_add, exp_log (div_pos hθ hμ)]
    have := hμ.ne'; field_simp
  simp only [zero_mul, zero_add]; have : (θ - μ) * d ≠ 0 := mul_ne_zero hθμ hd
  rw [show c * z₀ * exp (-μ * (x - t₀)) - θ * (c * z₀ / (θ - μ) * (exp (-μ * (x - t₀)) -
        exp (-θ * (x - t₀)))) = (c * z₀ / (θ - μ)) * (θ * exp (-θ * (x - t₀)) -
        μ * exp (-μ * (x - t₀))) by field_simp; ring, hexp]; field_simp

/-- Value of the zero-start non-resonant curve at `t₀ + log (θ / μ) / (θ - μ)`. -/
theorem cascadedExpNonRes_zero_peak_val (hμ : 0 < μ) (hθ : 0 < θ) (hne : θ ≠ μ) (c z₀ t₀ : ℝ) :
    cascadedExpNonRes 0 c z₀ μ θ t₀ (t₀ + log (θ / μ) / (θ - μ)) =
      (c * z₀ / θ) * exp (-μ * (log (θ / μ) / (θ - μ))) := by
  set s := log (θ / μ) / (θ - μ); have hθμ : θ - μ ≠ 0 := sub_ne_zero.2 hne
  have := hθ.ne'; have := hμ.ne'
  have hexp_ratio : exp (-θ * s) = (μ / θ) * exp (-μ * s) := by
    have h1 : exp (-θ * s) * exp ((θ - μ) * s) = exp (-μ * s) := by rw [← exp_add]; congr 1; ring
    rw [mul_div_cancel₀ _ hθμ, exp_log (div_pos hθ hμ)] at h1; field_simp at h1 ⊢; linarith
  simp only [cascadedExpNonRes_apply, zero_mul, zero_add, add_sub_cancel_left]
  change (c * z₀ / (θ - μ)) * (exp (-μ * s) - exp (-θ * s)) = _; rw [hexp_ratio]; field_simp

/-- Strict monotonicity of the zero-start non-resonant cascaded curve on `(-∞, t_peak]`. -/
theorem strictMonoOn_cascadedExpNonRes_zero_Iic (hμ : 0 < μ) (hθ : 0 < θ) (hne : θ ≠ μ)
    (hcz : 0 < c * z₀) (t₀ : ℝ) :
    StrictMonoOn (cascadedExpNonRes 0 c z₀ μ θ t₀) (Iic (t₀ + log (θ / μ) / (θ - μ))) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic _) (continuous_iff_continuousAt.2 fun t ↦
    (hasDerivAt_cascadedExpNonRes hne 0 c z₀ t₀ t).continuousAt).continuousOn fun x hx ↦ ?_
  have hd : x - (t₀ + log (θ / μ) / (θ - μ)) < 0 := sub_neg.2 (by rwa [interior_Iic] at hx)
  rw [deriv_cascadedExpNonRes_zero_factor hμ hθ hne c z₀ t₀ x hd.ne]
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos (mul_pos hcz hθ) (exp_pos _)) hd)
    (one_sub_exp_div_neg (mul_ne_zero (sub_ne_zero.2 hne) hd.ne))

/-- Strict anti-monotonicity of the zero-start non-resonant cascaded curve on `[t_peak, ∞)`. -/
theorem strictAntiOn_cascadedExpNonRes_zero_Ici (hμ : 0 < μ) (hθ : 0 < θ) (hne : θ ≠ μ)
    (hcz : 0 < c * z₀) (t₀ : ℝ) :
    StrictAntiOn (cascadedExpNonRes 0 c z₀ μ θ t₀) (Ici (t₀ + log (θ / μ) / (θ - μ))) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (continuous_iff_continuousAt.2 fun t ↦
    (hasDerivAt_cascadedExpNonRes hne 0 c z₀ t₀ t).continuousAt).continuousOn fun x hx ↦ ?_
  have hd : 0 < x - (t₀ + log (θ / μ) / (θ - μ)) := sub_pos.2 (by rwa [interior_Ici] at hx)
  rw [deriv_cascadedExpNonRes_zero_factor hμ hθ hne c z₀ t₀ x hd.ne']
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (mul_pos hcz hθ) (exp_pos _)) hd)
    (one_sub_exp_div_neg (mul_ne_zero (sub_ne_zero.2 hne) hd.ne'))

/-- Exact peak time and `sSup` of the zero-start non-resonant cascaded solution on `[t₀, ∞)`. -/
theorem sSup_cascadedExpNonRes_zero_Ici (hμ : 0 < μ) (hθ : 0 < θ) (hne : θ ≠ μ) (hcz : 0 < c * z₀)
    (t₀ : ℝ) : t₀ < t₀ + log (θ / μ) / (θ - μ) ∧ sSup (cascadedExpNonRes 0 c z₀ μ θ t₀ '' Ici t₀) =
      (c * z₀ / θ) * exp (-μ * (log (θ / μ) / (θ - μ))) := by
  set tpeak := t₀ + log (θ / μ) / (θ - μ)
  have htpeak : t₀ < tpeak := lt_add_of_pos_right t₀ (nonRes_peak_offset_pos hμ hθ hne)
  have hval := cascadedExpNonRes_zero_peak_val hμ hθ hne c z₀ t₀
  refine ⟨htpeak, IsGreatest.csSup_eq ⟨⟨tpeak, htpeak.le, hval⟩, ?_⟩⟩
  rintro _ ⟨t, _, rfl⟩; rw [← hval]
  exact (le_total t tpeak).elim
    (fun h ↦ (strictMonoOn_cascadedExpNonRes_zero_Iic hμ hθ hne hcz t₀).monotoneOn h self_mem_Iic h)
    (fun h ↦ (strictAntiOn_cascadedExpNonRes_zero_Ici hμ hθ hne hcz t₀).antitoneOn self_mem_Ici h h)
end CascadedProps
end CascadedExp

end ProbabilityTheory
