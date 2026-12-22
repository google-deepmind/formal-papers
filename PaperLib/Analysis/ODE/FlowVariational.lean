/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.LogarithmicNorm
public import PaperLib.Analysis.ODE.NonautonomousFlow

import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Dynamics.Flow.Variational
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Autonomous Flow Variational Equations, Stability, and Nonlinear Variation

This module develops autonomous globally Lipschitz flows on real Banach spaces via
`ODE.nonautFlowGlobal`, the first-order variational ODE for their spatial Fréchet derivative,
Coppel--Lozinskii logarithmic-norm bounds and the $L^2$ flow sensitivity functional, Alekseev's
nonlinear variation-of-parameters formula for perturbed curves, and explicit contraction and
skew-rotation sharpness witnesses.

## Main declarations

* `ODE.autFlow`, `ODE.autFlow_def`, `ODE.autFlow_zero`, `ODE.fderiv_autFlow_zero`,
  `ODE.hasDerivAt_autFlow`, `ODE.eq_autFlow_of_hasDerivAt`, `ODE.autFlow_eq_nonautFlow`,
  `ODE.autFlow_add`, `ODE.nonautFlow_aut_eq_autFlow`, `ODE.contDiff_autFlow_joint`,
  `ODE.contDiff_autFlow`, `ODE.norm_fderiv_autFlow_le`: autonomous global flow API, group law,
  time-translation invariance, smoothness, and exponential spatial-derivative bound.
* `ODE.continuous_fderiv_autFlow_joint`, `ODE.hasDerivAt_fderiv_autFlow`: joint continuity and
  linearized variational ODE for the spatial derivative `s ↦ fderiv ℝ (ODE.autFlow f s) x₀`.
* `ODE.driftLogNormSup`, `ODE.driftLogNormSup_def`, `ODE.bddAbove_range_logNorm_fderiv`,
  `ODE.norm_fderiv_autFlow_le_exp_of_forall_logNorm_le`,
  `ODE.norm_fderiv_autFlow_le_exp_driftLogNormSup`, `ODE.flowSensitivity`,
  `ODE.flowSensitivity_def`, `ODE.flowSensitivity_nonneg`, `ODE.flowSensitivity_pos`,
  `ODE.flowSensitivity_le_exp`, `ODE.flowSensitivity_le_piecewise`: logarithmic-norm flow
  estimates and $L^2$ flow sensitivity bounds.
* `ODE.sub_autFlow_eq_integral_fderiv`, `ODE.norm_sub_autFlow_sq_le_flowSensitivity_mul`:
  Alekseev's nonlinear variation-of-parameters identity and its Cauchy--Schwarz squared-norm
  stability bound.
* `ODE.autFlow_neg_id`, `ODE.flowSensitivity_neg_id`, `ODE.autFlow_planarSkewMatrix`,
  `ODE.driftLogNormSup_planarSkewMatrix`, `ODE.flowSensitivity_planarSkewMatrix`,
  `ODE.planarSkewMatrix_sharpness_witness`: positive contraction and skew-rotation sharpness
  witnesses.

## References

* Tanya Veeravalli, Maxim Raginsky, *Nonlinear controllability and function representation by
  neural stochastic differential equations*, arXiv:2212.00896 (2022) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Real Set
open scoped ContDiff NNReal Topology

namespace ODE

/-! ### 1. Autonomous Global Flow -/

section AutFlowBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Autonomous global ODE flow** on a real normed space `E`, defined as
`ODE.nonautFlowGlobal (fun _ y ↦ f y) 0 x t`. -/
noncomputable def autFlow (f : E → E) (t : ℝ) (x : E) : E :=
  nonautFlowGlobal (fun _ y ↦ f y) 0 x t

/-- Defining equality for `ODE.autFlow`. -/
theorem autFlow_def (f : E → E) (t : ℝ) (x : E) :
    autFlow f t x = nonautFlowGlobal (fun _ y ↦ f y) 0 x t := rfl

/-- Initial condition `ODE.autFlow f 0 x = x` at time `0`. -/
@[simp, grind =]
theorem autFlow_zero (f : E → E) (x : E) : autFlow f 0 x = x :=
  nonautFlowGlobal_init (fun _ y ↦ f y) 0 x

/-- Spatial Fréchet derivative of `ODE.autFlow f 0` at `x₀` equals the identity `1`. -/
@[simp, grind =]
theorem fderiv_autFlow_zero (f : E → E) (x₀ : E) :
    fderiv ℝ (autFlow f 0) x₀ = (1 : E →L[ℝ] E) := by
  have h0 : autFlow f 0 = id := funext (autFlow_zero f)
  rw [h0, fderiv_id]
  rfl

end AutFlowBasic

section AutFlowComplete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Every trajectory `s ↦ ODE.autFlow f s x` of a globally Lipschitz autonomous vector field on a
real Banach space solves `γ'(s) = f (γ s)` everywhere on `ℝ`. -/
theorem hasDerivAt_autFlow {f : E → E} {K : ℝ≥0} (hf_lip : LipschitzWith K f)
    (x : E) (t : ℝ) :
    HasDerivAt (fun s ↦ autFlow f s x) (f (autFlow f t x)) t := by
  simpa only [autFlow_def] using
    hasDerivAt_nonautFlowGlobal (F := fun _ y ↦ f y) (K := K)
      (hf_lip.continuous.comp continuous_snd) (fun _ ↦ hf_lip.norm_sub_le) 0 x t

/-- Global uniqueness on `ℝ` for `ODE.autFlow`: any curve solving `γ'(t) = f (γ t)` everywhere
with `γ 0 = x₀` coincides with `t ↦ ODE.autFlow f t x₀`. -/
theorem eq_autFlow_of_hasDerivAt {f : E → E} {K : ℝ≥0} (hf_lip : LipschitzWith K f)
    {x₀ : E} {γ : ℝ → E} (hγ_init : γ 0 = x₀)
    (hγ_deriv : ∀ t : ℝ, HasDerivAt γ (f (γ t)) t) (t : ℝ) :
    γ t = autFlow f t x₀ :=
  eq_nonautFlowGlobal_of_hasDerivAt (F := fun _ y ↦ f y) (K := K)
    (hf_lip.continuous.comp continuous_snd) (fun _ ↦ hf_lip.norm_sub_le) hγ_init hγ_deriv t

/-- Agreement of `ODE.autFlow` with `ODE.nonautFlow` on any compact interval `[a, b]` containing
`0` and `t`. -/
theorem autFlow_eq_nonautFlow {f : E → E} {K : ℝ≥0} {a b t : ℝ}
    (h0 : (0 : ℝ) ∈ Icc a b) (ht : t ∈ Icc a b) (hf_lip : LipschitzWith K f) (x : E) :
    autFlow f t x = nonautFlow (fun _ y ↦ f y) a b 0 x t :=
  nonautFlowGlobal_eq_nonautFlow (F := fun _ y ↦ f y) (K := K) h0 ht
    (hf_lip.continuous.comp continuous_snd).continuousOn (fun _ _ ↦ hf_lip.norm_sub_le) x

/-- **One-parameter group law** `ODE.autFlow f (s + t) x = ODE.autFlow f s (ODE.autFlow f t x)`. -/
theorem autFlow_add {f : E → E} {K : ℝ≥0} (hf_lip : LipschitzWith K f) (s t : ℝ) (x : E) :
    autFlow f (s + t) x = autFlow f s (autFlow f t x) := by
  refine eq_autFlow_of_hasDerivAt hf_lip (γ := fun r ↦ autFlow f (r + t) x)
    (by simp) (fun r ↦ ?_) s
  simpa using (hasDerivAt_autFlow hf_lip x (r + t)).comp_add_const r t

/-- **Time-translation invariance**: for an autonomous globally Lipschitz vector field `f`,
`ODE.nonautFlow (fun _ y ↦ f y) a b t₀ x t = ODE.autFlow f (t - t₀) x`. -/
theorem nonautFlow_aut_eq_autFlow {f : E → E} {K : ℝ≥0} {a b t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) (hf_lip : LipschitzWith K f) (x : E) :
    nonautFlow (fun _ y ↦ f y) a b t₀ x t = autFlow f (t - t₀) x := by
  let γ : ℝ → E := fun s ↦ autFlow f (s - t₀) x
  have hγ_cont : ContinuousOn γ (Icc a b) :=
    (continuous_iff_continuousAt.mpr fun s ↦
      ((hasDerivAt_autFlow hf_lip x (s - t₀)).comp_sub_const s t₀).continuousAt).continuousOn
  have hγ_init : γ t₀ = x := by simp [γ]
  have hγ_deriv : ∀ s ∈ Ioo a b, HasDerivAt γ (f (γ s)) s := fun s _ ↦ by
    simpa [γ] using (hasDerivAt_autFlow hf_lip x (s - t₀)).comp_sub_const s t₀
  have hF_cont : ContinuousOn (uncurry fun _ y ↦ f y) (Icc a b ×ˢ univ) :=
    (hf_lip.continuous.comp continuous_snd).continuousOn
  exact (eq_nonautFlow_of_hasDerivAt (F := fun _ y ↦ f y) (K := K) ht₀ hF_cont
    (fun _ _ ↦ hf_lip.norm_sub_le) hγ_cont hγ_init hγ_deriv ht).symm

/-- Spatial `C^(n+1)` regularity of `ODE.autFlow f t` for any `n : ℕ∞` (including `n = ∞`). -/
theorem contDiff_autFlow {n : ℕ∞} {f : E → E} {K : ℝ≥0}
    (hf_smooth : ContDiff ℝ (n + 1) f) (hf_lip : LipschitzWith K f) (t : ℝ) :
    ContDiff ℝ (n + 1) (autFlow f t) := by
  have hfun : autFlow f t = fun x : E ↦ nonautFlow (fun _ y ↦ f y) (min 0 t) (max 0 t) 0 x t :=
    funext fun x ↦ autFlow_eq_nonautFlow ⟨min_le_left _ _, le_max_left _ _⟩
      ⟨min_le_right _ _, le_max_right _ _⟩ hf_lip x
  rw [hfun]
  exact contDiff_nonautFlow ⟨min_le_left _ _, le_max_left _ _⟩
    ⟨min_le_right _ _, le_max_right _ _⟩ (fun _ _ ↦ hf_smooth)
    (fun k hk ↦ (hf_smooth.continuous_iteratedFDeriv (by exact_mod_cast hk)).continuousOn.comp
      continuousOn_snd fun _ _ ↦ mem_univ _)
    (fun _ _ ↦ hf_lip.norm_sub_le)

/-- Exponential operator-norm bound `‖fderiv ℝ (ODE.autFlow f t) x‖ ≤ Real.exp (K * |t|)`. -/
theorem norm_fderiv_autFlow_le {f : E → E} {K : ℝ≥0} (hf_lip : LipschitzWith K f)
    (t : ℝ) (x : E) :
    ‖fderiv ℝ (autFlow f t) x‖ ≤ Real.exp (K * |t|) := by
  have hfun : autFlow f t = fun y : E ↦ nonautFlow (fun _ z ↦ f z) (min 0 t) (max 0 t) 0 y t :=
    funext fun y ↦ autFlow_eq_nonautFlow ⟨min_le_left _ _, le_max_left _ _⟩
      ⟨min_le_right _ _, le_max_right _ _⟩ hf_lip y
  have hF_cont : ContinuousOn (uncurry fun _ z ↦ f z) (Icc (min 0 t) (max 0 t) ×ˢ univ) :=
    (hf_lip.continuous.comp continuous_snd).continuousOn
  have hle := norm_fderiv_nonautFlow_le (F := fun _ z ↦ f z) (a := min 0 t) (b := max 0 t)
    (K := K) (t₀ := 0) (t := t) ⟨min_le_left _ _, le_max_left _ _⟩
    ⟨min_le_right _ _, le_max_right _ _⟩ hF_cont (fun _ _ ↦ hf_lip.norm_sub_le) x
  simpa only [hfun, sub_zero] using hle

private lemma autFlow_eq_flowOfLipschitz {f : E → E} {K : ℝ≥0} (hf_lip : LipschitzWith K f) :
    autFlow f = TauCeti.flowOfLipschitz f hf_lip := by
  ext t x
  simpa only [autFlow_zero] using
    TauCeti.eq_flowOfLipschitz hf_lip (fun s ↦ hasDerivAt_autFlow hf_lip x s) t

/-- Joint `C^(n+1)` regularity of `(t, x) ↦ ODE.autFlow f t x` on `ℝ × E` for `n : ℕ∞`. -/
theorem contDiff_autFlow_joint {n : ℕ∞} {f : E → E} {K : ℝ≥0}
    (hf_smooth : ContDiff ℝ (n + 1) f) (hf_lip : LipschitzWith K f) :
    ContDiff ℝ (n + 1) (uncurry (autFlow f)) := by
  rw [autFlow_eq_flowOfLipschitz hf_lip]
  induction n using ENat.recTopCoe with
  | top =>
    have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = ∞ := by
      rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
    rw [htop] at hf_smooth ⊢
    exact contDiff_infty.2 fun k ↦
      (TauCeti.contDiff_flowOfLipschitz k f hf_lip
        (hf_smooth.of_le (by exact_mod_cast le_top))).of_le (by exact_mod_cast le_self_add)
  | coe k =>
    exact_mod_cast TauCeti.contDiff_flowOfLipschitz k f hf_lip (by exact_mod_cast hf_smooth)

end AutFlowComplete

/-! ### 2. Variational ODE for the Flow Spatial Derivative -/

section VariationalEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Joint continuity of `(t, x) ↦ fderiv ℝ (ODE.autFlow f t) x` in operator norm when `f` is `C¹`
and globally Lipschitz on a real Banach space. -/
theorem continuous_fderiv_autFlow_joint {f : E → E} {K : ℝ≥0}
    (hf_smooth : ContDiff ℝ 1 f) (hf_lip : LipschitzWith K f) :
    Continuous (fun p : ℝ × E ↦ fderiv ℝ (autFlow f p.1) p.2) := by
  have hG : ContDiff ℝ 1 (uncurry (autFlow f)) :=
    contDiff_autFlow_joint (n := (0 : ℕ∞)) (by simpa using hf_smooth) hf_lip
  have hfun : (fun p : ℝ × E ↦ fderiv ℝ (autFlow f p.1) p.2) =
      fun p : ℝ × E ↦ (fderiv ℝ (uncurry (autFlow f)) p).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    ext p v
    have hdG : HasFDerivAt (uncurry (autFlow f)) (fderiv ℝ (uncurry (autFlow f)) p) p :=
      (hG.differentiable one_ne_zero p).hasFDerivAt
    have hdp : HasFDerivAt (fun y : E ↦ (p.1, y)) (ContinuousLinearMap.inr ℝ ℝ E) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have hcomp : HasFDerivAt (autFlow f p.1)
        ((fderiv ℝ (uncurry (autFlow f)) p).comp (ContinuousLinearMap.inr ℝ ℝ E)) p.2 :=
      (hdG.comp p.2 hdp).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact congrArg (fun L : E →L[ℝ] E ↦ L v) hcomp.fderiv
  rw [hfun]
  exact (hG.continuous_fderiv one_ne_zero).clm_comp continuous_const

/-- **Variational ODE for the flow spatial derivative**: for all `x₀ : E` and `t : ℝ`,
`HasDerivAt (fun s ↦ fderiv ℝ (ODE.autFlow f s) x₀)
  (fderiv ℝ f (ODE.autFlow f t x₀) ∘L fderiv ℝ (ODE.autFlow f t) x₀) t`. -/
theorem hasDerivAt_fderiv_autFlow {f : E → E} {K : ℝ≥0}
    (hf_smooth : ContDiff ℝ 1 f) (hf_lip : LipschitzWith K f) (x₀ : E) (t : ℝ) :
    HasDerivAt (fun s ↦ fderiv ℝ (autFlow f s) x₀)
      (fderiv ℝ f (autFlow f t x₀) ∘L fderiv ℝ (autFlow f t) x₀) t := by
  rw [autFlow_eq_flowOfLipschitz hf_lip]
  exact TauCeti.hasDerivAt_fderiv_flowOfLipschitz hf_lip hf_smooth x₀ t

end VariationalEquation

/-! ### 3. Logarithmic-Norm Bound and Flow Sensitivity -/

section FlowSensitivity

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Supremum of the operator logarithmic norm `(fderiv ℝ f x).logNorm` over `x : E`. -/
noncomputable def driftLogNormSup (f : E → E) : ℝ :=
  sSup (Set.range fun x ↦ (fderiv ℝ f x).logNorm)

/-- Defining equality for `ODE.driftLogNormSup`. -/
theorem driftLogNormSup_def (f : E → E) :
    driftLogNormSup f = sSup (Set.range fun x ↦ (fderiv ℝ f x).logNorm) := rfl

/-- Boundedness above of `{ (fderiv ℝ f x).logNorm | x : E }` for any globally Lipschitz `f`. -/
theorem bddAbove_range_logNorm_fderiv {f : E → E} {K : ℝ≥0} (hf_lip : LipschitzWith K f) :
    BddAbove (Set.range fun x ↦ (fderiv ℝ f x).logNorm) :=
  ⟨K, by
    rintro _ ⟨x, rfl⟩
    exact (ContinuousLinearMap.logNorm_le_norm _).trans (norm_fderiv_le_of_lipschitz ℝ hf_lip)⟩

/-- **Flow sensitivity functional** `S_T(f) = ∫ t in 0..T, sup_x ‖fderiv ℝ (autFlow f (T - t)) x‖²`
over `[0, T]`. -/
noncomputable def flowSensitivity (T : ℝ) (f : E → E) : ℝ :=
  ∫ t in (0 : ℝ)..T, sSup (Set.range fun x ↦ ‖fderiv ℝ (autFlow f (T - t)) x‖ ^ 2)

/-- Defining equality for `ODE.flowSensitivity`. -/
theorem flowSensitivity_def (T : ℝ) (f : E → E) :
    flowSensitivity T f =
      ∫ t in (0 : ℝ)..T, sSup (Set.range fun x ↦ ‖fderiv ℝ (autFlow f (T - t)) x‖ ^ 2) := rfl

/-- Nonnegativity of `ODE.flowSensitivity T f` for `0 ≤ T`. -/
theorem flowSensitivity_nonneg {T : ℝ} (hT : 0 ≤ T) (f : E → E) :
    0 ≤ flowSensitivity T f := by
  rw [flowSensitivity_def]
  refine intervalIntegral.integral_nonneg hT fun t _ ↦ Real.sSup_nonneg ?_
  rintro _ ⟨x, rfl⟩
  exact sq_nonneg _

end Basic

section Complete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Coppel--Lozinskii logarithmic-norm bound on `fderiv ℝ (ODE.autFlow f t)`**: if `0 ≤ t` and
`∀ x, (fderiv ℝ f x).logNorm ≤ M`, then `‖fderiv ℝ (ODE.autFlow f t) x₀‖ ≤ Real.exp (M * t)`. -/
theorem norm_fderiv_autFlow_le_exp_of_forall_logNorm_le {f : E → E} {K : ℝ≥0} {M t : ℝ}
    (hf_smooth : ContDiff ℝ 1 f) (hf_lip : LipschitzWith K f) (ht : 0 ≤ t)
    (hM : ∀ x : E, (fderiv ℝ f x).logNorm ≤ M) (x₀ : E) :
    ‖fderiv ℝ (autFlow f t) x₀‖ ≤ Real.exp (M * t) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun v ↦ ?_
  let A : ℝ → E →L[ℝ] E := fun s ↦ fderiv ℝ f (autFlow f s x₀)
  let z : ℝ → E := fun s ↦ fderiv ℝ (autFlow f s) x₀ v
  have hflow_cont : Continuous fun s ↦ autFlow f s x₀ :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_autFlow hf_lip x₀ s).continuousAt
  have hA_cont : Continuous A := (hf_smooth.continuous_fderiv one_ne_zero).comp hflow_cont
  have hz_deriv : ∀ s : ℝ, HasDerivAt z (A s (z s)) s := fun s ↦
    ((hasDerivAt_fderiv_autFlow hf_smooth hf_lip x₀ s).clm_apply (hasDerivAt_const s v)).congr_deriv
      (by simp [A, z])
  have hz_cont : Continuous z :=
    continuous_iff_continuousAt.mpr fun s ↦ (hz_deriv s).continuousAt
  have hAz_cont : Continuous fun s ↦ A s (z s) := hA_cont.clm_apply hz_cont
  have hz_ac : AbsolutelyContinuousOnInterval z 0 t :=
    hz_cont.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      countable_empty (fun s _ ↦ hz_deriv s) (hAz_cont.intervalIntegrable 0 t)
  have hAnorm_int : IntegrableOn (fun s ↦ ‖A s‖) (Icc 0 t) volume :=
    hA_cont.norm.integrableOn_Icc (μ := volume)
  have hbound := norm_le_mul_exp_integral_logNorm ht hA_cont.aestronglyMeasurable
    hAnorm_int hz_ac (Eventually.of_forall fun s ↦ hz_deriv s) t ⟨ht, le_rfl⟩
  have hz0 : z 0 = v := by simp [z, fderiv_autFlow_zero]
  have hint_le : ∫ s in (0 : ℝ)..t, (A s).logNorm ≤ M * t := by
    have hlog_cont : Continuous fun s ↦ (A s).logNorm :=
      ContinuousLinearMap.continuous_logNorm.comp hA_cont
    simpa [mul_comm] using intervalIntegral.integral_mono_on ht (hlog_cont.intervalIntegrable 0 t)
      (intervalIntegrable_const (μ := volume)) (fun s _ ↦ hM (autFlow f s x₀))
  rw [hz0] at hbound
  exact hbound.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_le)
    (norm_nonneg v)).trans_eq (mul_comm _ _))

/-- Specialization of `ODE.norm_fderiv_autFlow_le_exp_of_forall_logNorm_le` at
`M = ODE.driftLogNormSup f`. -/
theorem norm_fderiv_autFlow_le_exp_driftLogNormSup {f : E → E} {K : ℝ≥0} {t : ℝ}
    (hf_smooth : ContDiff ℝ 1 f) (hf_lip : LipschitzWith K f) (ht : 0 ≤ t) (x₀ : E) :
    ‖fderiv ℝ (autFlow f t) x₀‖ ≤ Real.exp (driftLogNormSup f * t) :=
  norm_fderiv_autFlow_le_exp_of_forall_logNorm_le hf_smooth hf_lip ht
    (fun x ↦ le_csSup (bddAbove_range_logNorm_fderiv hf_lip) (mem_range_self x)) x₀

private lemma bddAbove_range_norm_sq_fderiv_autFlow {f : E → E} {K : ℝ≥0}
    (hf_lip : LipschitzWith K f) (s : ℝ) :
    BddAbove (Set.range fun x : E ↦ ‖fderiv ℝ (autFlow f s) x‖ ^ 2) :=
  ⟨Real.exp (K * |s|) ^ 2, by
    rintro _ ⟨x, rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_autFlow_le hf_lip s x) 2⟩

private lemma continuous_sSup_norm_sq_fderiv_autFlow {f : E → E} {K : ℝ≥0}
    (hf_smooth : ContDiff ℝ 1 f) (hf_lip : LipschitzWith K f) :
    Continuous fun s : ℝ ↦ sSup (Set.range fun x : E ↦ ‖fderiv ℝ (autFlow f s) x‖ ^ 2) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  let R : ℝ := |s₀| + 1
  let L : ℝ := 2 * (K : ℝ) * Real.exp (K * R) ^ 2
  have hlip_on : ∀ s₁ ∈ Icc (-R) R, ∀ s₂ ∈ Icc (-R) R,
      |sSup (Set.range fun x : E ↦ ‖fderiv ℝ (autFlow f s₁) x‖ ^ 2) -
        sSup (Set.range fun x : E ↦ ‖fderiv ℝ (autFlow f s₂) x‖ ^ 2)| ≤ L * |s₁ - s₂| := by
    intro s₁ hs₁ s₂ hs₂
    have hpt : ∀ x : E,
        |‖fderiv ℝ (autFlow f s₁) x‖ ^ 2 - ‖fderiv ℝ (autFlow f s₂) x‖ ^ 2| ≤ L * |s₁ - s₂| := by
      intro x
      let φ : ℝ → E →L[ℝ] E := fun s ↦ fderiv ℝ (autFlow f s) x
      have hmvt : ‖φ s₁ - φ s₂‖ ≤ K * Real.exp (K * R) * |s₁ - s₂| := by
        have h := (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le (f := φ)
          (fun s _ ↦ (hasDerivAt_fderiv_autFlow hf_smooth hf_lip x s).differentiableAt)
          (fun s hs ↦ by
            rw [(hasDerivAt_fderiv_autFlow hf_smooth hf_lip x s).deriv]
            have hs_abs : |s| ≤ R := abs_le.mpr hs
            exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hf_lip)
                ((norm_fderiv_autFlow_le hf_lip s x).trans
                  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_abs K.val_nonneg)))
                (norm_nonneg _) K.val_nonneg))
          hs₂ hs₁
        simpa only [Real.norm_eq_abs] using h
      have hdiff_abs : |‖φ s₁‖ - ‖φ s₂‖| ≤ K * Real.exp (K * R) * |s₁ - s₂| :=
        (abs_norm_sub_norm_le _ _).trans hmvt
      have h1_le : ‖φ s₁‖ ≤ Real.exp (K * R) :=
        (norm_fderiv_autFlow_le hf_lip s₁ x).trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr hs₁) K.val_nonneg))
      have h2_le : ‖φ s₂‖ ≤ Real.exp (K * R) :=
        (norm_fderiv_autFlow_le hf_lip s₂ x).trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr hs₂) K.val_nonneg))
      calc |‖φ s₁‖ ^ 2 - ‖φ s₂‖ ^ 2|
        _ = (‖φ s₁‖ + ‖φ s₂‖) * |‖φ s₁‖ - ‖φ s₂‖| := by
            rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        _ ≤ (2 * Real.exp (K * R)) * (K * Real.exp (K * R) * |s₁ - s₂|) := by
            gcongr; linarith
        _ = L * |s₁ - s₂| := by simp only [L]; ring
    have hb1 := bddAbove_range_norm_sq_fderiv_autFlow hf_lip s₁
    have hb2 := bddAbove_range_norm_sq_fderiv_autFlow hf_lip s₂
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · have hle : sSup (Set.range fun x : E ↦ ‖fderiv ℝ (autFlow f s₁) x‖ ^ 2) ≤
          sSup (Set.range fun x : E ↦ ‖fderiv ℝ (autFlow f s₂) x‖ ^ 2) + L * |s₁ - s₂| :=
        csSup_le ⟨_, 0, rfl⟩ fun _ ⟨x, hx⟩ ↦ by
          subst hx
          have h1 := (abs_le.mp (hpt x)).2
          have h2 := le_csSup hb2 (mem_range_self x)
          linarith
      linarith
    · have hle : sSup (Set.range fun x : E ↦ ‖fderiv ℝ (autFlow f s₂) x‖ ^ 2) ≤
          sSup (Set.range fun x : E ↦ ‖fderiv ℝ (autFlow f s₁) x‖ ^ 2) + L * |s₁ - s₂| :=
        csSup_le ⟨_, 0, rfl⟩ fun _ ⟨x, hx⟩ ↦ by
          subst hx
          have h1 := (abs_le.mp (hpt x)).1
          have h2 := le_csSup hb1 (mem_range_self x)
          linarith
      linarith
  have hs₀ : s₀ ∈ Ioo (-R) R := by
    rw [mem_Ioo]
    exact ⟨by linarith [neg_abs_le s₀], by linarith [le_abs_self s₀]⟩
  have htend : Tendsto (fun s : ℝ ↦ L * |s - s₀|) (𝓝 s₀) (𝓝 0) := by
    have hc : Continuous fun s : ℝ ↦ L * |s - s₀| :=
      continuous_const.mul (continuous_id.sub continuous_const).abs
    simpa using (hc.continuousAt (x := s₀)).tendsto
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend)
  filter_upwards [Icc_mem_nhds hs₀.1 hs₀.2] with s hs
  simpa only [Real.norm_eq_abs] using hlip_on s hs s₀ (Ioo_subset_Icc_self hs₀)

/-- Strict positivity `0 < ODE.flowSensitivity T f` when `[Nontrivial E]`, `0 < T`,
`ContDiff ℝ 1 f`, and `LipschitzWith K f`. -/
theorem flowSensitivity_pos [Nontrivial E] {T : ℝ} (hT : 0 < T) {f : E → E} {K : ℝ≥0}
    (hf_smooth : ContDiff ℝ 1 f) (hf_lip : LipschitzWith K f) :
    0 < flowSensitivity T f := by
  rw [flowSensitivity_def]
  have hcont : Continuous fun t : ℝ ↦
      sSup (Set.range fun x : E ↦ ‖fderiv ℝ (autFlow f (T - t)) x‖ ^ 2) :=
    (continuous_sSup_norm_sq_fderiv_autFlow hf_smooth hf_lip).comp
      (continuous_const.sub continuous_id)
  refine intervalIntegral.integral_pos hT hcont.continuousOn (fun t _ ↦ Real.sSup_nonneg ?_) ?_
  · rintro _ ⟨x, rfl⟩
    exact sq_nonneg _
  · refine ⟨T, right_mem_Icc.mpr hT.le, ?_⟩
    have h1 : (1 : ℝ) ≤
        sSup (Set.range fun x : E ↦ ‖fderiv ℝ (autFlow f (T - T)) x‖ ^ 2) := by
      have h0 : ‖fderiv ℝ (autFlow f (T - T)) 0‖ ^ 2 = 1 := by
        simp [sub_self, fderiv_autFlow_zero]
      rw [← h0]
      exact le_csSup (bddAbove_range_norm_sq_fderiv_autFlow hf_lip (T - T)) (mem_range_self 0)
    linarith

/-- Exponential logarithmic-norm upper bound on `ODE.flowSensitivity T f` for `0 ≤ T`. -/
theorem flowSensitivity_le_exp {T : ℝ} (hT : 0 ≤ T) {f : E → E} {K : ℝ≥0} {M : ℝ}
    (hf_smooth : ContDiff ℝ 1 f) (hf_lip : LipschitzWith K f)
    (hM : ∀ x : E, (fderiv ℝ f x).logNorm ≤ M) :
    flowSensitivity T f ≤ if M = 0 then T else (Real.exp (2 * M * T) - 1) / (2 * M) := by
  rw [flowSensitivity_def]
  have hcont : Continuous fun t : ℝ ↦
      sSup (Set.range fun x : E ↦ ‖fderiv ℝ (autFlow f (T - t)) x‖ ^ 2) :=
    (continuous_sSup_norm_sq_fderiv_autFlow hf_smooth hf_lip).comp
      (continuous_const.sub continuous_id)
  have hmono : ∫ t in (0 : ℝ)..T,
      sSup (Set.range fun x : E ↦ ‖fderiv ℝ (autFlow f (T - t)) x‖ ^ 2) ≤
      ∫ t in (0 : ℝ)..T, Real.exp (2 * M * (T - t)) := by
    refine intervalIntegral.integral_mono_on hT (hcont.intervalIntegrable 0 T)
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (2 * M * (T - t))).intervalIntegrable 0 T)
      fun t ht ↦ csSup_le ⟨_, 0, rfl⟩ fun _ ⟨x, hx⟩ ↦ ?_
    subst hx
    have hnorm := norm_fderiv_autFlow_le_exp_of_forall_logNorm_le hf_smooth hf_lip
      (sub_nonneg.mpr ht.2) hM x
    calc ‖fderiv ℝ (autFlow f (T - t)) x‖ ^ 2
      _ ≤ Real.exp (M * (T - t)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = Real.exp (2 * M * (T - t)) := by
          rw [← exp_natCast_mul]; congr 1; push_cast; ring
  refine hmono.trans_eq ?_
  split_ifs with hM0
  · subst hM0
    simp
  · have hd : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt
        (fun r : ℝ ↦ -Real.exp (2 * M * (T - r)) / (2 * M)) (Real.exp (2 * M * (T - t))) t :=
      fun t _ ↦ by
        have h1 : HasDerivAt (fun r : ℝ ↦ 2 * M * (T - r)) (-(2 * M)) t := by
          simpa using ((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul (2 * M)
        convert (h1.exp.neg.div_const (2 * M)) using 1
        field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (2 * M * (T - t))).intervalIntegrable 0 T)]
    simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
    ring

/-- Piecewise uniform/exponential upper bound on `ODE.flowSensitivity T f` for `0 ≤ T`. -/
theorem flowSensitivity_le_piecewise {T : ℝ} (hT : 0 ≤ T) {f : E → E} {K : ℝ≥0} {M : ℝ}
    (hf_smooth : ContDiff ℝ 1 f) (hf_lip : LipschitzWith K f)
    (hM : ∀ x : E, (fderiv ℝ f x).logNorm ≤ M) :
    flowSensitivity T f ≤ if M = 0 then T else (2 * |M|)⁻¹ * Real.exp (2 * max M 0 * T) := by
  refine (flowSensitivity_le_exp hT hf_smooth hf_lip hM).trans ?_
  split_ifs with hM0
  · exact le_rfl
  · rcases lt_or_gt_of_ne hM0 with hM_neg | hM_pos
    · rw [abs_of_neg hM_neg, max_eq_right hM_neg.le, mul_zero, zero_mul, Real.exp_zero, mul_one]
      have heq :
          (Real.exp (2 * M * T) - 1) / (2 * M) = (1 - Real.exp (2 * M * T)) / (2 * (-M)) := by
        field_simp; ring
      rw [heq, div_le_iff₀ (by linarith)]
      have hexp_pos : 0 < Real.exp (2 * M * T) := Real.exp_pos _
      calc 1 - Real.exp (2 * M * T)
        _ ≤ 1 := by linarith
        _ = (2 * -M)⁻¹ * (2 * -M) := by field_simp
    · rw [abs_of_pos hM_pos, max_eq_left hM_pos.le, div_le_iff₀ (by positivity)]
      calc Real.exp (2 * M * T) - 1
        _ ≤ Real.exp (2 * M * T) := by linarith
        _ = (2 * M)⁻¹ * Real.exp (2 * M * T) * (2 * M) := by field_simp

end Complete

end FlowSensitivity

/-! ### 4. Alekseev's Nonlinear Variation-of-Parameters Formula -/

section NonlinearVariationOfParameters

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma fderiv_autFlow_apply_field {f : E → E} {K : ℝ≥0}
    (hf_smooth : ContDiff ℝ 1 f) (hf_lip : LipschitzWith K f) (s : ℝ) (x : E) :
    fderiv ℝ (autFlow f s) x (f x) = f (autFlow f s x) := by
  have hL : HasDerivAt (fun r : ℝ ↦ autFlow f (s + r) x) (f (autFlow f s x)) 0 := by
    simpa only [add_zero] using (hasDerivAt_autFlow hf_lip x (s + 0)).comp_const_add s 0
  have hR : HasDerivAt (fun r : ℝ ↦ autFlow f s (autFlow f r x))
      (fderiv ℝ (autFlow f s) x (f x)) 0 := by
    have hdiff : HasFDerivAt (autFlow f s) (fderiv ℝ (autFlow f s) x) (autFlow f 0 x) := by
      simpa only [autFlow_zero] using
        ((contDiff_autFlow (n := (0 : ℕ∞)) (by simpa using hf_smooth) hf_lip s).differentiable
          one_ne_zero x).hasFDerivAt
    have h0 : HasDerivAt (fun r : ℝ ↦ autFlow f r x) (f x) 0 := by
      simpa only [autFlow_zero] using hasDerivAt_autFlow hf_lip x 0
    exact hdiff.comp_hasDerivAt 0 h0
  have hfun : (fun r : ℝ ↦ autFlow f (s + r) x) = fun r : ℝ ↦ autFlow f s (autFlow f r x) :=
    funext fun r ↦ autFlow_add hf_lip s r x
  rw [hfun] at hL
  exact hR.unique hL

/-- **Alekseev's nonlinear variation-of-parameters formula** on a real Banach space `E`: for `C¹`
globally Lipschitz `f`, `0 ≤ T`, `γ` absolutely continuous on `[0, T]` with integrable derivative
`γ'` almost everywhere on `[0, T]`,
`γ T - ODE.autFlow f T (γ 0) =
  ∫ t in 0..T, fderiv ℝ (ODE.autFlow f (T - t)) (γ t) (γ' t - f (γ t))`. -/
theorem sub_autFlow_eq_integral_fderiv {f : E → E} {K : ℝ≥0}
    (hf_smooth : ContDiff ℝ 1 f) (hf_lip : LipschitzWith K f)
    {T : ℝ} (hT : 0 ≤ T) {γ γ' : ℝ → E}
    (hγ_ac : AbsolutelyContinuousOnInterval γ 0 T)
    (hγ'_int : IntegrableOn γ' (Icc 0 T))
    (hγ_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt γ (γ' t) t) :
    γ T - autFlow f T (γ 0) =
      ∫ t in (0 : ℝ)..T, fderiv ℝ (autFlow f (T - t)) (γ t) (γ' t - f (γ t)) := by
  let G : ℝ × E → E := uncurry (autFlow f)
  have hG : ContDiff ℝ 1 G :=
    contDiff_autFlow_joint (n := (0 : ℕ∞)) (by simpa using hf_smooth) hf_lip
  let Φ : ℝ → E := fun t ↦ autFlow f (T - t) (γ t)
  have h_rev_lip : LipschitzWith 1 (fun t : ℝ ↦ T - t) :=
    LipschitzWith.of_dist_le_mul fun s t ↦ by
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, sub_sub_sub_cancel_left,
        abs_sub_comm]
  have h_pair_ac : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ (T - t, γ t)) 0 T :=
    (h_rev_lip.lipschitzOnWith.absolutelyContinuousOnInterval).prodMk hγ_ac
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ 0 T :=
    h_pair_ac.comp_of_contDiffAt (φ := G) fun _ _ ↦ hG.contDiffAt
  have hG_partial_t (s : ℝ) (x : E) : fderiv ℝ G (s, x) (1, 0) = f (autFlow f s x) := by
    have h1 : HasDerivAt (fun r : ℝ ↦ G (r, x)) (f (autFlow f s x)) s :=
      hasDerivAt_autFlow hf_lip x s
    have h2 : HasDerivAt (fun r : ℝ ↦ G (r, x)) (fderiv ℝ G (s, x) (1, 0)) s := by
      have hc := (hG.differentiable one_ne_zero (s, x)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))
      exact hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact h2.unique h1
  have hG_partial_x (s : ℝ) (x w : E) : fderiv ℝ G (s, x) (0, w) = fderiv ℝ (autFlow f s) x w := by
    have h1 : HasFDerivAt (autFlow f s)
        ((fderiv ℝ G (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
      ((hG.differentiable one_ne_zero (s, x)).hasFDerivAt.comp x
        ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
    exact congrArg (fun L : E →L[ℝ] E ↦ L w) h1.fderiv.symm
  have hΦ_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt Φ (fderiv ℝ (autFlow f (T - t)) (γ t) (γ' t - f (γ t))) t := by
    filter_upwards [hγ_deriv] with t ht
    have h_comp : HasDerivAt Φ (fderiv ℝ G (T - t, γ t) (-1, γ' t)) t := by
      have hc := (hG.differentiable one_ne_zero (T - t, γ t)).hasFDerivAt.comp_hasDerivAt t
        (((hasDerivAt_const t T).fun_sub (hasDerivAt_id' t)).prodMk ht)
      have hc' : HasDerivAt (fun r : ℝ ↦ G (T - r, γ r))
          (fderiv ℝ G (T - t, γ t) (-1, γ' t)) t := by
        simpa only [Function.comp_def, zero_sub] using hc
      exact hc'.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    refine h_comp.congr_deriv ?_
    have hvec : ((-1 : ℝ), γ' t) = (-1 : ℝ) • ((1 : ℝ), (0 : E)) + ((0 : ℝ), γ' t) := by
      ext <;> simp
    rw [hvec, map_add, map_smul, neg_one_smul, hG_partial_t, hG_partial_x,
      ← fderiv_autFlow_apply_field hf_smooth hf_lip (T - t) (γ t), neg_add_eq_sub, ← map_sub]
  have hγ_cont : ContinuousOn γ (Icc 0 T) := uIcc_of_le hT ▸ hγ_ac.continuousOn
  have hfγ_cont : ContinuousOn (fun t : ℝ ↦ f (γ t)) (Icc 0 T) :=
    hf_lip.continuous.comp_continuousOn hγ_cont
  have hg_int : IntegrableOn (fun t : ℝ ↦ γ' t - f (γ t)) (Icc 0 T) :=
    hγ'_int.sub hfγ_cont.integrableOn_Icc
  have hA_cont : ContinuousOn (fun t : ℝ ↦ fderiv ℝ (autFlow f (T - t)) (γ t)) (Icc 0 T) :=
    (continuous_fderiv_autFlow_joint hf_smooth hf_lip).comp_continuousOn
      ((continuous_const.sub continuous_id).continuousOn.prodMk hγ_cont)
  have hint : IntegrableOn (fun t : ℝ ↦ fderiv ℝ (autFlow f (T - t)) (γ t) (γ' t - f (γ t)))
      (Icc 0 T) := by
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ fderiv ℝ (autFlow f (T - t)) (γ t) (γ' t - f (γ t)))
        (volume.restrict (Icc 0 T)) :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).continuous.comp_aestronglyMeasurable
        ((hA_cont.aestronglyMeasurable measurableSet_Icc).prodMk hg_int.aestronglyMeasurable)
    refine (hg_int.norm.const_mul (Real.exp (K * T))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hAT : ‖fderiv ℝ (autFlow f (T - t)) (γ t)‖ ≤ Real.exp (K * T) :=
      (norm_fderiv_autFlow_le hf_lip (T - t) (γ t)).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]; linarith [ht.1])
          K.val_nonneg))
    exact ((fderiv ℝ (autFlow f (T - t)) (γ t)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hAT (norm_nonneg _))
  have hftc := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT hint).mp ⟨hΦ_ac, hΦ_deriv⟩ T (right_mem_Icc.mpr hT)
  have hΦT : Φ T = γ T := by simp [Φ]
  have hΦ0 : Φ 0 = autFlow f T (γ 0) := by simp [Φ]
  rw [hΦT, hΦ0] at hftc
  exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact hftc)

/-- **Cauchy--Schwarz squared-norm stability bound** deduced from Alekseev's nonlinear
variation-of-parameters formula and `ODE.flowSensitivity`. -/
theorem norm_sub_autFlow_sq_le_flowSensitivity_mul {f : E → E} {K : ℝ≥0}
    (hf_smooth : ContDiff ℝ 1 f) (hf_lip : LipschitzWith K f)
    {T : ℝ} (hT : 0 ≤ T) {γ γ' : ℝ → E}
    (hγ_ac : AbsolutelyContinuousOnInterval γ 0 T)
    (hγ'_int : IntegrableOn γ' (Icc 0 T))
    (hγ_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt γ (γ' t) t)
    (hres_sq : IntegrableOn (fun t ↦ ‖γ' t - f (γ t)‖ ^ 2) (Icc 0 T)) :
    ‖γ T - autFlow f T (γ 0)‖ ^ 2 ≤
      flowSensitivity T f * ∫ t in (0 : ℝ)..T, ‖γ' t - f (γ t)‖ ^ 2 := by
  let a : ℝ → ℝ := fun t ↦ ‖fderiv ℝ (autFlow f (T - t)) (γ t)‖
  let b : ℝ → ℝ := fun t ↦ ‖γ' t - f (γ t)‖
  have hγ_cont : ContinuousOn γ (Icc 0 T) := uIcc_of_le hT ▸ hγ_ac.continuousOn
  have hA_cont : ContinuousOn (fun t : ℝ ↦ fderiv ℝ (autFlow f (T - t)) (γ t)) (Icc 0 T) :=
    (continuous_fderiv_autFlow_joint hf_smooth hf_lip).comp_continuousOn
      ((continuous_const.sub continuous_id).continuousOn.prodMk hγ_cont)
  have ha_cont : ContinuousOn a (Icc 0 T) := hA_cont.norm
  have hfγ_cont : ContinuousOn (fun t : ℝ ↦ f (γ t)) (Icc 0 T) :=
    hf_lip.continuous.comp_continuousOn hγ_cont
  have hb_meas_Icc : AEStronglyMeasurable b (volume.restrict (Icc 0 T)) :=
    (hγ'_int.sub hfγ_cont.integrableOn_Icc).aestronglyMeasurable.norm
  have hb_meas : AEStronglyMeasurable b (volume.restrict (Ioc 0 T)) :=
    hb_meas_Icc.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have ha_mem : MemLp a (ENNReal.ofReal 2) (volume.restrict (Ioc 0 T)) := by
    rw [ENNReal.ofReal_ofNat]
    have ha_meas : AEStronglyMeasurable a (volume.restrict (Ioc 0 T)) :=
      (ha_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    exact (memLp_two_iff_integrable_sq ha_meas).2
      (((ha_cont.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
  have hb_mem : MemLp b (ENNReal.ofReal 2) (volume.restrict (Ioc 0 T)) := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_two_iff_integrable_sq hb_meas).2 (hres_sq.mono_set Ioc_subset_Icc_self)
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := a) (g := b)
    (Eventually.of_forall fun t ↦ norm_nonneg (fderiv ℝ (autFlow f (T - t)) (γ t)))
    (Eventually.of_forall fun t ↦ norm_nonneg (γ' t - f (γ t))) ha_mem hb_mem
  simp only [Real.rpow_two, ← intervalIntegral.integral_of_le hT] at hholder
  have hnorm_le : ‖γ T - autFlow f T (γ 0)‖ ≤ ∫ t in (0 : ℝ)..T, a t * b t := by
    rw [sub_autFlow_eq_integral_fderiv hf_smooth hf_lip hT hγ_ac hγ'_int hγ_deriv]
    refine (intervalIntegral.norm_integral_le_integral_norm hT).trans ?_
    have ha_mem_Icc : MemLp a 2 (volume.restrict (Icc 0 T)) :=
      (memLp_two_iff_integrable_sq (ha_cont.aestronglyMeasurable measurableSet_Icc)).2
        (ha_cont.pow 2).integrableOn_Icc
    have hb_mem_Icc : MemLp b 2 (volume.restrict (Icc 0 T)) :=
      (memLp_two_iff_integrable_sq hb_meas_Icc).2 hres_sq
    have hprod_int : IntegrableOn (fun t : ℝ ↦ a t * b t) (Icc 0 T) :=
      MemLp.integrable_mul ha_mem_Icc hb_mem_Icc
    have hint_lhs : IntervalIntegrable
        (fun t : ℝ ↦ ‖fderiv ℝ (autFlow f (T - t)) (γ t) (γ' t - f (γ t))‖) volume 0 T := by
      have hmeas : AEStronglyMeasurable
          (fun t : ℝ ↦ fderiv ℝ (autFlow f (T - t)) (γ t) (γ' t - f (γ t)))
          (volume.restrict (Icc 0 T)) :=
        (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E)
          (F := E)).continuous.comp_aestronglyMeasurable
          ((hA_cont.aestronglyMeasurable measurableSet_Icc).prodMk
            (hγ'_int.sub hfγ_cont.integrableOn_Icc).aestronglyMeasurable)
      have hint_norm : IntegrableOn
          (fun t : ℝ ↦ ‖fderiv ℝ (autFlow f (T - t)) (γ t) (γ' t - f (γ t))‖) (Icc 0 T) :=
        hprod_int.mono' hmeas.norm (Eventually.of_forall fun t ↦ by
          rw [Real.norm_eq_abs, abs_norm]
          exact (fderiv ℝ (autFlow f (T - t)) (γ t)).le_opNorm _)
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hint_norm
    exact intervalIntegral.integral_mono_on hT hint_lhs
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hprod_int)
      fun t _ ↦ (fderiv ℝ (autFlow f (T - t)) (γ t)).le_opNorm _
  have hsq : ‖γ T - autFlow f T (γ 0)‖ ^ 2 ≤
      (∫ t in (0 : ℝ)..T, a t ^ 2) * ∫ t in (0 : ℝ)..T, b t ^ 2 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) (hnorm_le.trans hholder) 2
    rw [mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (integral_nonneg hT fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (integral_nonneg hT fun _ _ ↦ sq_nonneg _)] at hpow
    exact hpow
  have ha_le_S : ∫ t in (0 : ℝ)..T, a t ^ 2 ≤ flowSensitivity T f := by
    rw [flowSensitivity_def]
    have hS_cont : Continuous fun t : ℝ ↦
        sSup (Set.range fun x : E ↦ ‖fderiv ℝ (autFlow f (T - t)) x‖ ^ 2) :=
      (continuous_sSup_norm_sq_fderiv_autFlow hf_smooth hf_lip).comp
        (continuous_const.sub continuous_id)
    refine intervalIntegral.integral_mono_on hT
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (ha_cont.pow 2).integrableOn_Icc)
      (hS_cont.intervalIntegrable 0 T) fun t _ ↦ ?_
    exact le_csSup (bddAbove_range_norm_sq_fderiv_autFlow hf_lip (T - t)) (mem_range_self (γ t))
  exact hsq.trans (mul_le_mul_of_nonneg_right ha_le_S
    (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _))

end NonlinearVariationOfParameters

/-! ### 5. Positive Contraction and Sharpness Witnesses -/

section Witnesses

/-- **Positive witness on `ℝ`**: for `f(x) = -x`, `ODE.autFlow f t x = Real.exp (-t) * x`. -/
theorem autFlow_neg_id (t x : ℝ) :
    autFlow (fun y : ℝ ↦ -y) t x = Real.exp (-t) * x := by
  have hlip : LipschitzWith 1 (fun y : ℝ ↦ -y) := LipschitzWith.id.neg
  refine (eq_autFlow_of_hasDerivAt hlip (γ := fun s : ℝ ↦ Real.exp (-s) * x)
    (by simp) (fun s ↦ ?_) t).symm
  have hd := (hasDerivAt_id s).neg.exp.mul_const x
  simpa using hd

/-- **Exact flow sensitivity on `ℝ`** for `f(x) = -x`:
`ODE.flowSensitivity T (fun y ↦ -y) = (1 - Real.exp (-2 * T)) / 2`. -/
theorem flowSensitivity_neg_id (T : ℝ) :
    flowSensitivity T (fun y : ℝ ↦ -y) = (1 - Real.exp (-2 * T)) / 2 := by
  rw [flowSensitivity_def]
  have hfun : (fun t : ℝ ↦
      sSup (Set.range fun x : ℝ ↦ ‖fderiv ℝ (autFlow (fun y : ℝ ↦ -y) (T - t)) x‖ ^ 2)) =
      fun t : ℝ ↦ Real.exp (-2 * (T - t)) := by
    ext t
    have hmap : autFlow (fun y : ℝ ↦ -y) (T - t) = fun x : ℝ ↦ Real.exp (-(T - t)) * x :=
      funext (autFlow_neg_id (T - t))
    have hfderiv : ∀ x : ℝ,
        ‖fderiv ℝ (autFlow (fun y : ℝ ↦ -y) (T - t)) x‖ ^ 2 = Real.exp (-2 * (T - t)) := by
      intro x
      have hd : HasDerivAt (autFlow (fun y : ℝ ↦ -y) (T - t)) (Real.exp (-(T - t))) x := by
        rw [hmap]
        simpa using ((hasDerivAt_id x).const_mul (Real.exp (-(T - t))))
      rw [hd.hasFDerivAt.fderiv, ContinuousLinearMap.norm_toSpanSingleton,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← exp_natCast_mul]
      congr 1; push_cast; ring
    have hrng : (Set.range fun x : ℝ ↦ ‖fderiv ℝ (autFlow (fun y : ℝ ↦ -y) (T - t)) x‖ ^ 2) =
        {Real.exp (-2 * (T - t))} := by
      ext r; simp [hfderiv]
    rw [hrng, csSup_singleton]
  rw [hfun]
  have hd : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun r : ℝ ↦ Real.exp (-2 * (T - r)) / 2)
      (Real.exp (-2 * (T - t))) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ -2 * (T - r)) 2 t := by
      simpa using ((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul (-2 : ℝ)
    convert h1.exp.div_const 2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-2 * (T - t))).intervalIntegrable 0 T)]
  simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
  ring

private lemma lipschitzWith_one_planarSkewMatrix :
    LipschitzWith 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Matrix.toLpCLM 2 Matrix.planarSkewMatrix y) := by
  let J := Matrix.toLpCLM 2 Matrix.planarSkewMatrix
  have hJ1 : ‖J‖₊ = 1 :=
    NNReal.coe_injective (by simpa using Matrix.norm_toLpCLM_two_planarSkewMatrix)
  exact hJ1 ▸ J.lipschitzWith

/-- **Planar skew-rotation flow**: on `EuclideanSpace ℝ (Fin 2)`, the flow of
`J = Matrix.toLpCLM 2 Matrix.planarSkewMatrix` is `NormedSpace.exp (t • J) x`. -/
theorem autFlow_planarSkewMatrix (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    autFlow (fun y ↦ Matrix.toLpCLM 2 Matrix.planarSkewMatrix y) t x =
      NormedSpace.exp (t • Matrix.toLpCLM 2 Matrix.planarSkewMatrix) x := by
  let J := Matrix.toLpCLM 2 Matrix.planarSkewMatrix
  refine (eq_autFlow_of_hasDerivAt lipschitzWith_one_planarSkewMatrix
    (γ := fun s : ℝ ↦ NormedSpace.exp (s • J) x)
    (by simp only [zero_smul, NormedSpace.exp_zero, one_apply_eq_self]) (fun s ↦ ?_) t).symm
  have hd := (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) x).hasFDerivAt.comp_hasDerivAt
    s (hasDerivAt_exp_smul_const' J s)
  simpa only [Function.comp_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.comp_apply] using hd

/-- On `EuclideanSpace ℝ (Fin 2)`, `driftLogNormSup` of `Matrix.toLpCLM 2 Matrix.planarSkewMatrix`
vanishes. -/
theorem driftLogNormSup_planarSkewMatrix :
    driftLogNormSup (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Matrix.toLpCLM 2 Matrix.planarSkewMatrix y) = 0 := by
  let J := Matrix.toLpCLM 2 Matrix.planarSkewMatrix
  rw [driftLogNormSup_def]
  have hrng : (Set.range fun x : EuclideanSpace ℝ (Fin 2) ↦ (fderiv ℝ (fun y ↦ J y) x).logNorm) =
      {0} := by
    ext r
    simp only [Set.mem_range, Set.mem_singleton_iff]
    have hlog : J.logNorm = 0 := by
      simpa only [Matrix.lpLogNorm_def] using Matrix.lpLogNorm_two_planarSkewMatrix
    simp [J.fderiv, hlog, eq_comm]
  rw [hrng, csSup_singleton]

/-- Exact sensitivity `ODE.flowSensitivity T (Matrix.toLpCLM 2 Matrix.planarSkewMatrix) = T`
for `0 ≤ T` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem flowSensitivity_planarSkewMatrix {T : ℝ} (hT : 0 ≤ T) :
    flowSensitivity T (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Matrix.toLpCLM 2 Matrix.planarSkewMatrix y) = T := by
  let J := Matrix.toLpCLM 2 Matrix.planarSkewMatrix
  have hlip : LipschitzWith 1 (fun y ↦ J y) := lipschitzWith_one_planarSkewMatrix
  have hle_T : flowSensitivity T (fun y ↦ J y) ≤ T := by
    have h := flowSensitivity_le_exp hT J.contDiff hlip fun _ ↦ by
      rw [J.fderiv, ← Matrix.lpLogNorm_def, Matrix.lpLogNorm_two_planarSkewMatrix]
    simpa using h
  have hge_T : T ≤ flowSensitivity T (fun y ↦ J y) := by
    rw [flowSensitivity_def]
    have hone : ∀ s : ℝ, ‖fderiv ℝ (autFlow (fun y ↦ J y) s) 0‖ = 1 := fun s ↦ by
      have hfun : autFlow (fun y ↦ J y) s = fun y ↦ NormedSpace.exp (s • J) y :=
        funext (autFlow_planarSkewMatrix s)
      rw [hfun, (NormedSpace.exp (s • J)).fderiv]
      have h_le : ∀ r : ℝ, ‖NormedSpace.exp (r • J)‖ ≤ 1 := fun r ↦ by
        rcases le_total 0 r with hr | hr
        · have h := norm_fderiv_autFlow_le_exp_driftLogNormSup J.contDiff hlip hr 0
          rw [funext (autFlow_planarSkewMatrix r), (NormedSpace.exp (r • J)).fderiv,
            driftLogNormSup_planarSkewMatrix, zero_mul, Real.exp_zero] at h
          exact h
        · have hJneg1 : ‖-J‖₊ = 1 := NNReal.coe_injective
            (by simpa [norm_neg] using Matrix.norm_toLpCLM_two_planarSkewMatrix)
          have hlip_neg : LipschitzWith 1 (fun y ↦ (-J) y) := hJneg1 ▸ (-J).lipschitzWith
          have h := norm_fderiv_autFlow_le_exp_of_forall_logNorm_le (-J).contDiff hlip_neg
            (neg_nonneg.mpr hr) (M := 0) (fun x ↦ by
              rw [(-J).fderiv, ← Matrix.toLpCLM_neg, ← Matrix.lpLogNorm_def,
                Matrix.lpLogNorm_two_neg_planarSkewMatrix]) 0
          have heq_neg : autFlow (fun y ↦ (-J) y) (-r) = fun y ↦ NormedSpace.exp (r • J) y := by
            funext y
            have hsol : autFlow (fun y ↦ (-J) y) (-r) y = NormedSpace.exp ((-r) • (-J)) y := by
              refine (eq_autFlow_of_hasDerivAt hlip_neg
                (γ := fun u ↦ NormedSpace.exp (u • (-J)) y)
                (by simp only [zero_smul, NormedSpace.exp_zero, one_apply_eq_self])
                (fun u ↦ ?_) (-r)).symm
              have hd := (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2))
                y).hasFDerivAt.comp_hasDerivAt u (hasDerivAt_exp_smul_const' (-J) u)
              simpa only [Function.comp_def, ContinuousLinearMap.mul_def,
                ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply] using hd
            simpa only [smul_neg, neg_smul, neg_neg] using hsol
          rw [heq_neg, (NormedSpace.exp (r • J)).fderiv, zero_mul, Real.exp_zero] at h
          exact h
      refine le_antisymm (h_le s) ?_
      have hcomp : NormedSpace.exp ((-s) • J) ∘L NormedSpace.exp (s • J) =
          (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
        ext x i
        change ((NormedSpace.exp ((-s) • J)) ((NormedSpace.exp (s • J)) x)).ofLp i = x.ofLp i
        rw [← autFlow_planarSkewMatrix s x, ← autFlow_planarSkewMatrix (-s),
          ← autFlow_add hlip, neg_add_cancel, autFlow_zero]
      have h1 : (1 : ℝ) ≤ ‖NormedSpace.exp ((-s) • J)‖ * ‖NormedSpace.exp (s • J)‖ := by
        calc (1 : ℝ)
          _ = ‖(1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ :=
              ContinuousLinearMap.norm_id.symm
          _ = ‖NormedSpace.exp ((-s) • J) ∘L NormedSpace.exp (s • J)‖ := by rw [hcomp]
          _ ≤ ‖NormedSpace.exp ((-s) • J)‖ * ‖NormedSpace.exp (s • J)‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
      nlinarith [h_le (-s), norm_nonneg (NormedSpace.exp (s • J))]
    have hcont : Continuous fun t : ℝ ↦
        sSup (Set.range fun x : EuclideanSpace ℝ (Fin 2) ↦
          ‖fderiv ℝ (autFlow (fun y ↦ J y) (T - t)) x‖ ^ 2) :=
      (continuous_sSup_norm_sq_fderiv_autFlow J.contDiff hlip).comp
        (continuous_const.sub continuous_id)
    have hmono := intervalIntegral.integral_mono_on (f := fun _ ↦ (1 : ℝ)) hT
      (intervalIntegrable_const (μ := volume)) (hcont.intervalIntegrable 0 T) fun t _ ↦ by
        have hpt : (1 : ℝ) = ‖fderiv ℝ (autFlow (fun y ↦ J y) (T - t)) 0‖ ^ 2 := by
          rw [hone (T - t), one_pow]
        rw [hpt]
        exact le_csSup (bddAbove_range_norm_sq_fderiv_autFlow hlip (T - t)) (mem_range_self 0)
    simpa using hmono
  exact le_antisymm hle_T hge_T

/-- **Sharpness witness on `EuclideanSpace ℝ (Fin 2)`**: for
`J = Matrix.toLpCLM 2 Matrix.planarSkewMatrix`, the Lipschitz constant `1` is sharp and the crude
Lipschitz bound `(exp (2 * T) - 1) / 2` grows exponentially, whereas `driftLogNormSup J = 0` yields
the exact linear sensitivity `flowSensitivity T J = T`. -/
theorem planarSkewMatrix_sharpness_witness {T : ℝ} (hT : 0 < T) :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun y ↦ Matrix.toLpCLM 2 Matrix.planarSkewMatrix y
    ContDiff ℝ 1 f ∧ LipschitzWith 1 f ∧ (∀ K : ℝ≥0, LipschitzWith K f → 1 ≤ K) ∧
      driftLogNormSup f = 0 ∧ flowSensitivity T f = T ∧
      flowSensitivity T f < (Real.exp (2 * 1 * T) - 1) / (2 * 1) := by
  intro f
  let J := Matrix.toLpCLM 2 Matrix.planarSkewMatrix
  have hlip : LipschitzWith 1 f := lipschitzWith_one_planarSkewMatrix
  have hsharp : ∀ K : ℝ≥0, LipschitzWith K f → 1 ≤ K := fun K hK ↦ by
    have hnorm := norm_fderiv_le_of_lipschitz ℝ hK (x₀ := 0)
    rw [show fderiv ℝ f 0 = J from J.fderiv, Matrix.norm_toLpCLM_two_planarSkewMatrix] at hnorm
    exact_mod_cast hnorm
  have hS : flowSensitivity T f = T := flowSensitivity_planarSkewMatrix hT.le
  have hlt : T < (Real.exp (2 * 1 * T) - 1) / (2 * 1) := by
    have hexp : 2 * T + 1 < Real.exp (2 * T) := by
      simpa [add_comm] using Real.add_one_lt_exp (by positivity : (2 * T : ℝ) ≠ 0)
    linarith
  exact ⟨J.contDiff, hlip, hsharp, driftLogNormSup_planarSkewMatrix, hS, hS.symm ▸ hlt⟩

end Witnesses

end ODE
