/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar Log-Sum Proximal Calculus

This module develops the one-dimensional non-convex scalar log-sum proximal calculus:
the scalar objective `logProxScalarObj`, its symmetric extension `logProxSymmObj`, the quadratic
stationary discriminant `logProxDiscrim`, the stationary thresholding operator `logStatThresh`,
and the global-comparison proximal operator `logGlobalProx`.

## Main definitions

- `TubalTensor.logProxScalarObj`: `g_{τ, ε, y}(x) = (1 / 2) * (x - y) ^ 2 + τ * log (x + ε)`.
- `TubalTensor.logProxSymmObj`: `F_{τ, ε, y}(x) = (1 / 2) * (x - y) ^ 2 + τ * log (|x| + ε)`.
- `TubalTensor.logProxC1`, `TubalTensor.logProxDiscrim`, `TubalTensor.logProxRoot`:
  stationary quadratic coefficients and upper root.
- `TubalTensor.logStatThresh`: stationary thresholding map `T^{stat}_{τ, ε}(y)`.
- `TubalTensor.logGlobalProx`: global-comparison proximal map `T^{prox}_{τ, ε}(y)`.

## Main results

- `TubalTensor.logProxScalarObj_logGlobalProx_le`, `TubalTensor.monotoneOn_logGlobalProx`:
  universal global optimality on `[0, ∞)` and monotonicity of `logGlobalProx`.
- `TubalTensor.exists_pos_forall_lt_logProxScalarObj_logStatThresh`,
  `TubalTensor.isLocalMinOn_logStatThresh`, `TubalTensor.isLocalMin_logProxSymmObj_logStatThresh`,
  `TubalTensor.monotoneOn_logStatThresh`, `TubalTensor.logStatThresh_eq_logGlobalProx`:
  strict local optimality, monotonicity, and agreement regimes for `logStatThresh` when
  `τ = 0 ∨ ε ^ 2 ≤ τ`.
- `TubalTensor.logProxScalarObj_zero_lt_logStatThresh_four_one`,
  `TubalTensor.exists_pos_logStatThresh_neg_of_lt_sq`: phase-transition suboptimality and
  sharpness counterexamples across `0 < τ < ε ^ 2`.
- `TubalTensor.le_two_mul_abs_logStatThresh_add`, `TubalTensor.le_two_mul_logGlobalProx_add`:
  universal coercive linear growth bounds.

## References

* Pinghua Gong, Changshui Zhang, Zhaosong Lu, Jianhua Huang, and Jieping Ye,
  "A General Iterative Shrinkage and Thresholding Algorithm for Non-convex Regularized
  Optimization Problems", *Proceedings of the 30th International Conference on Machine Learning*,
  2013. DOI: 10.48550/arxiv.1303.4434.
* Canyi Lu, Jinhui Tang, Shuicheng Yan, and Zhouchen Lin, "Nonconvex Nonsmooth Low Rank
  Minimization via Iteratively Reweighted Nuclear Norm", *IEEE Transactions on Image Processing*,
  2016. DOI: 10.1109/tip.2015.2511584.
* Jun Zhang, Chao Yi, Mingxi Ma, Mengling He, Chao Wang, *Low-rankness and Smoothness Meet
  Subspace: A Unified Tensor Regularization for Hyperspectral Image Super-resolution*,
  arXiv:2508.03049 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace TubalTensor

/-- The scalar log-sum proximal objective
`g_{τ, ε, y}(x) = (1 / 2) * (x - y) ^ 2 + τ * log (x + ε)`. -/
@[expose] def logProxScalarObj (τ ε y x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x - y) ^ 2 + τ * Real.log (x + ε)

/-- Definitional unfolding of `TubalTensor.logProxScalarObj`. -/
theorem logProxScalarObj_def (τ ε y x : ℝ) :
    logProxScalarObj τ ε y x = (1 / 2 : ℝ) * (x - y) ^ 2 + τ * Real.log (x + ε) := rfl

/-- The symmetric extension `F_{τ, ε, y}(x) = (1 / 2) * (x - y) ^ 2 + τ * log (|x| + ε)`. -/
@[expose] def logProxSymmObj (τ ε y x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x - y) ^ 2 + τ * Real.log (|x| + ε)

/-- Definitional unfolding of `TubalTensor.logProxSymmObj`. -/
theorem logProxSymmObj_def (τ ε y x : ℝ) :
    logProxSymmObj τ ε y x = (1 / 2 : ℝ) * (x - y) ^ 2 + τ * Real.log (|x| + ε) := rfl

/-- The linear stationary coefficient `c₁(y, ε) = y - ε`. -/
@[expose] def logProxC1 (y ε : ℝ) : ℝ := y - ε

/-- Definitional unfolding of `TubalTensor.logProxC1`. -/
theorem logProxC1_def (y ε : ℝ) : logProxC1 y ε = y - ε := rfl

/-- The quadratic discriminant `c₂(τ, ε, y) = (y - ε) ^ 2 - 4 * (τ - ε * y)`. -/
@[expose] def logProxDiscrim (τ ε y : ℝ) : ℝ := (y - ε) ^ 2 - 4 * (τ - ε * y)

/-- Definitional unfolding of `TubalTensor.logProxDiscrim`. -/
theorem logProxDiscrim_def (τ ε y : ℝ) :
    logProxDiscrim τ ε y = (y - ε) ^ 2 - 4 * (τ - ε * y) := rfl

/-- Algebraic identity rewriting `logProxDiscrim τ ε y` as `(y + ε) ^ 2 - 4 * τ`. -/
theorem logProxDiscrim_eq_sq_sub (τ ε y : ℝ) :
    logProxDiscrim τ ε y = (y + ε) ^ 2 - 4 * τ := by rw [logProxDiscrim_def]; ring

/-- The upper quadratic stationary root `(c₁(y, ε) + √(c₂(τ, ε, y))) / 2`. -/
@[expose] def logProxRoot (τ ε y : ℝ) : ℝ :=
  (logProxC1 y ε + Real.sqrt (logProxDiscrim τ ε y)) / 2

/-- Definitional unfolding of `TubalTensor.logProxRoot`. -/
theorem logProxRoot_def (τ ε y : ℝ) :
    logProxRoot τ ε y = (logProxC1 y ε + Real.sqrt (logProxDiscrim τ ε y)) / 2 := rfl

/-- The Xie et al. (2016) stationary thresholding map `T^{stat}_{τ, ε}(y)`. -/
@[expose] def logStatThresh (τ ε y : ℝ) : ℝ :=
  if logProxDiscrim τ ε y ≤ 0 then 0 else logProxRoot τ ε y

/-- Definitional unfolding of `TubalTensor.logStatThresh`. -/
theorem logStatThresh_def (τ ε y : ℝ) :
    logStatThresh τ ε y = if logProxDiscrim τ ε y ≤ 0 then 0 else logProxRoot τ ε y := rfl

/-- The Gong et al. (2013) global-comparison proximal map `T^{prox}_{τ, ε}(y)`. -/
@[expose] def logGlobalProx (τ ε y : ℝ) : ℝ :=
  if 0 < logProxDiscrim τ ε y ∧ 0 < logProxRoot τ ε y ∧
      logProxScalarObj τ ε y (logProxRoot τ ε y) ≤ logProxScalarObj τ ε y 0
    then logProxRoot τ ε y else 0

/-- Definitional unfolding of `TubalTensor.logGlobalProx`. -/
theorem logGlobalProx_def (τ ε y : ℝ) :
    logGlobalProx τ ε y =
      if 0 < logProxDiscrim τ ε y ∧ 0 < logProxRoot τ ε y ∧
          logProxScalarObj τ ε y (logProxRoot τ ε y) ≤ logProxScalarObj τ ε y 0
        then logProxRoot τ ε y else 0 := rfl

/-! #### Private Calculus Helpers for `logProxScalarObj` and `logProxSymmObj` -/

private def logProxQuad (τ ε y x : ℝ) : ℝ := x ^ 2 - logProxC1 y ε * x + (τ - ε * y)

private def logProxLowerRoot (τ ε y : ℝ) : ℝ :=
  (logProxC1 y ε - Real.sqrt (logProxDiscrim τ ε y)) / 2

private lemma logProxQuad_complete_sq (τ ε y x : ℝ) :
    logProxQuad τ ε y x = (x - logProxC1 y ε / 2) ^ 2 - logProxDiscrim τ ε y / 4 := by
  dsimp [logProxQuad, logProxC1, logProxDiscrim]; ring

private lemma logProxQuad_factor {τ ε y : ℝ} (hΔ : 0 ≤ logProxDiscrim τ ε y) (x : ℝ) :
    logProxQuad τ ε y x = (x - logProxLowerRoot τ ε y) * (x - logProxRoot τ ε y) := by
  calc logProxQuad τ ε y x
      = (x - logProxC1 y ε / 2) ^ 2 - Real.sqrt (logProxDiscrim τ ε y) ^ 2 / 4 := by
          rw [Real.sq_sqrt hΔ, logProxQuad_complete_sq]
    _ = (x - logProxLowerRoot τ ε y) * (x - logProxRoot τ ε y) := by
          dsimp [logProxLowerRoot, logProxRoot]; ring

private lemma logProxLowerRoot_mul_logProxRoot {τ ε y : ℝ} (hΔ : 0 ≤ logProxDiscrim τ ε y) :
    logProxLowerRoot τ ε y * logProxRoot τ ε y = τ - ε * y := by
  have h := logProxQuad_factor hΔ 0; dsimp [logProxQuad] at h; linarith

private lemma hasDerivAt_half_sub_sq (y x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - y) ^ 2) (x - y) x := by
  have hp : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ((t - y) * (t - y)))
      ((1 / 2 : ℝ) * ((1 : ℝ) * (x - y) + (x - y) * 1)) x :=
    (((hasDerivAt_id x).sub_const y).mul ((hasDerivAt_id x).sub_const y)).const_mul (1 / 2 : ℝ)
  have hfun : (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - y) ^ 2) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * ((t - y) * (t - y)) := by ext t; ring
  rw [hfun]
  exact hp.congr_deriv (by ring)

private lemma hasDerivAt_logProxScalarObj {τ ε y x : ℝ} (hxε : x + ε ≠ 0) :
    HasDerivAt (logProxScalarObj τ ε y) (logProxQuad τ ε y x / (x + ε)) x := by
  have h1 := hasDerivAt_half_sub_sq y x
  have h2 : HasDerivAt (fun t : ℝ ↦ τ * Real.log (t + ε)) (τ * ((1 : ℝ) / (x + ε))) x :=
    (((hasDerivAt_id x).add_const ε).log hxε).const_mul τ
  have hfun : logProxScalarObj τ ε y =
      fun t : ℝ ↦ (1 / 2 : ℝ) * (t - y) ^ 2 + τ * Real.log (t + ε) := rfl
  rw [hfun]
  refine (h1.add h2).congr_deriv ?_
  change (x - y) + τ * (1 / (x + ε)) = (x ^ 2 - (y - ε) * x + (τ - ε * y)) / (x + ε)
  field_simp [hxε]; ring

private lemma continuousOn_logProxScalarObj {τ ε y : ℝ} (hε : 0 < ε) :
    ContinuousOn (logProxScalarObj τ ε y) (Set.Ici 0) := fun x hx ↦
  (hasDerivAt_logProxScalarObj (by linarith [Set.mem_Ici.1 hx])).continuousAt.continuousWithinAt

private lemma strictMonoOn_logProxScalarObj_of_discrim_nonpos {τ ε y : ℝ}
    (hε : 0 < ε) (hΔ : logProxDiscrim τ ε y ≤ 0) :
    StrictMonoOn (logProxScalarObj τ ε y) (Set.Ici 0) := by
  have hmono : MonotoneOn (logProxScalarObj τ ε y) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuousOn_logProxScalarObj hε)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Ici] at hx
      exact (hasDerivAt_logProxScalarObj (by linarith [Set.mem_Ioi.1 hx])).differentiableAt
        |>.differentiableWithinAt
    · rw [interior_Ici] at hx
      have hx_pos : 0 < x + ε := by linarith [Set.mem_Ioi.1 hx]
      rw [(hasDerivAt_logProxScalarObj hx_pos.ne').deriv, logProxQuad_complete_sq]
      exact div_nonneg (by nlinarith [sq_nonneg (x - logProxC1 y ε / 2)]) hx_pos.le
  intro a ha b hb hab
  let c : ℝ := logProxC1 y ε / 2
  let m : ℝ := (a + b) / 2
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  have hm0 : 0 ≤ m := by dsimp [m]; linarith [Set.mem_Ici.1 ha]
  by_cases hcm : c ≤ m
  · have hstrict : StrictMonoOn (logProxScalarObj τ ε y) (Set.Icc m b) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc m b)
        ((continuousOn_logProxScalarObj hε).mono
          (Set.Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hm0))) fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hx_pos : 0 < x + ε := by linarith [hx.1]
      rw [(hasDerivAt_logProxScalarObj hx_pos.ne').deriv, logProxQuad_complete_sq]
      have hxc : 0 < x - logProxC1 y ε / 2 := by dsimp [c] at hcm; linarith [hx.1]
      exact div_pos (by linarith [sq_pos_of_pos hxc]) hx_pos
    exact (hmono ha hm0 ham.le).trans_lt
      (hstrict (left_mem_Icc.2 hmb.le) (right_mem_Icc.2 hmb.le) hmb)
  · push Not at hcm
    have hstrict : StrictMonoOn (logProxScalarObj τ ε y) (Set.Icc a m) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc a m)
        ((continuousOn_logProxScalarObj hε).mono
          (Set.Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ha))) fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hx_pos : 0 < x + ε := by linarith [Set.mem_Ici.1 ha, hx.1]
      rw [(hasDerivAt_logProxScalarObj hx_pos.ne').deriv, logProxQuad_complete_sq]
      have hcx : 0 < logProxC1 y ε / 2 - x := by dsimp [c] at hcm; linarith [hx.2]
      have hsq : 0 < (x - logProxC1 y ε / 2) ^ 2 := by nlinarith [sq_pos_of_pos hcx]
      exact div_pos (by linarith) hx_pos
    exact (hstrict (left_mem_Icc.2 ham.le) (right_mem_Icc.2 ham.le) ham).trans_le
      (hmono hm0 hb hmb.le)

private lemma strictMonoOn_logProxScalarObj_Iic_lowerRoot {τ ε y : ℝ}
    (hε : 0 < ε) (hΔ : 0 < logProxDiscrim τ ε y) :
    StrictMonoOn (logProxScalarObj τ ε y) (Set.Icc 0 (logProxLowerRoot τ ε y)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 _)
    ((continuousOn_logProxScalarObj hε).mono Set.Icc_subset_Ici_self) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hx_pos : 0 < x + ε := by linarith [hx.1]
  have hlt_roots : logProxLowerRoot τ ε y < logProxRoot τ ε y := by
    dsimp [logProxLowerRoot, logProxRoot]; linarith [Real.sqrt_pos.2 hΔ]
  rw [(hasDerivAt_logProxScalarObj hx_pos.ne').deriv, logProxQuad_factor hΔ.le]
  exact div_pos (mul_pos_of_neg_of_neg (sub_neg.2 hx.2) (sub_neg.2 (hx.2.trans hlt_roots))) hx_pos

private lemma strictAntiOn_logProxScalarObj_between_roots {τ ε y : ℝ}
    (hε : 0 < ε) (hΔ : 0 < logProxDiscrim τ ε y) :
    StrictAntiOn (logProxScalarObj τ ε y)
      (Set.Icc (max 0 (logProxLowerRoot τ ε y)) (logProxRoot τ ε y)) := by
  have ha0 : 0 ≤ max 0 (logProxLowerRoot τ ε y) := le_max_left _ _
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    ((continuousOn_logProxScalarObj hε).mono
      (Set.Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ha0))) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hx_pos : 0 < x + ε := by linarith [ha0, hx.1]
  rw [(hasDerivAt_logProxScalarObj hx_pos.ne').deriv, logProxQuad_factor hΔ.le]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (sub_pos.2 ((le_max_right 0 _).trans_lt hx.1)) (sub_neg.2 hx.2)) hx_pos

private lemma strictMonoOn_logProxScalarObj_Ici_root {τ ε y : ℝ}
    (hε : 0 < ε) (hΔ : 0 < logProxDiscrim τ ε y) :
    StrictMonoOn (logProxScalarObj τ ε y) (Set.Ici (max 0 (logProxRoot τ ε y))) := by
  have ha0 : 0 ≤ max 0 (logProxRoot τ ε y) := le_max_left _ _
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    ((continuousOn_logProxScalarObj hε).mono (Ici_subset_Ici.2 ha0)) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx_pos : 0 < x + ε := by linarith [ha0, Set.mem_Ioi.1 hx]
  have hlt_roots : logProxLowerRoot τ ε y < logProxRoot τ ε y := by
    dsimp [logProxLowerRoot, logProxRoot]; linarith [Real.sqrt_pos.2 hΔ]
  have hgt_root : logProxRoot τ ε y < x := (le_max_right 0 _).trans_lt hx
  rw [(hasDerivAt_logProxScalarObj hx_pos.ne').deriv, logProxQuad_factor hΔ.le]
  exact div_pos (mul_pos (sub_pos.2 (hlt_roots.trans hgt_root)) (sub_pos.2 hgt_root)) hx_pos

private lemma hasDerivAt_logProxSymmObj_of_neg {τ ε y x : ℝ} (hx : x < 0) (hxε : -x + ε ≠ 0) :
    HasDerivAt (logProxSymmObj τ ε y) ((x - y) - τ / (-x + ε)) x := by
  have h1 := hasDerivAt_half_sub_sq y x
  have h2 : HasDerivAt (fun t : ℝ ↦ τ * Real.log (-t + ε)) (τ * ((-1 : ℝ) / (-x + ε))) x :=
    (((hasDerivAt_id x).neg.add_const ε).log hxε).const_mul τ
  have heq : (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - y) ^ 2 + τ * Real.log (-t + ε)) =ᶠ[𝓝 x]
      logProxSymmObj τ ε y := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with t ht
    rw [logProxSymmObj_def, abs_of_neg ht]
  exact ((h1.add h2).congr_of_eventuallyEq heq.symm).congr_deriv (by ring)

/-! #### 1. Universal Global Optimality and Monotonicity of `logGlobalProx` -/

/-- The global-comparison proximal map `logGlobalProx τ ε y` is always nonnegative. -/
theorem logGlobalProx_nonneg (τ ε y : ℝ) : 0 ≤ logGlobalProx τ ε y := by
  rw [logGlobalProx_def]; split_ifs with h; exacts [h.2.1.le, le_rfl]

/-- At `τ = 0`, `logGlobalProx 0 ε y = y` for all `ε > 0` and `y ≥ 0`. -/
@[simp]
theorem logGlobalProx_of_tau_zero {ε y : ℝ} (hε : 0 < ε) (hy : 0 ≤ y) :
    logGlobalProx 0 ε y = y := by
  have hΔ : logProxDiscrim 0 ε y = (y + ε) ^ 2 := by rw [logProxDiscrim_eq_sq_sub]; ring
  have hyε : 0 < y + ε := by linarith
  have hroot : logProxRoot 0 ε y = y := by
    rw [logProxRoot_def, logProxC1_def, hΔ, Real.sqrt_sq hyε.le]; ring
  rw [logGlobalProx_def, hΔ, hroot]
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp
  · refine ite_eq_left_iff.2 fun hnot ↦ False.elim (hnot ⟨sq_pos_of_pos hyε, hy_pos, ?_⟩)
    simp only [logProxScalarObj_def, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_mul, add_zero, zero_sub]
    positivity

/-- At `y = 0`, `logGlobalProx τ ε 0 = 0` for all `τ ≥ 0` and `ε > 0`. -/
theorem logGlobalProx_zero {τ ε : ℝ} (hτ : 0 ≤ τ) (hε : 0 < ε) :
    logGlobalProx τ ε 0 = 0 := by
  rw [logGlobalProx_def]
  refine ite_eq_right_iff.2 ?_
  rintro ⟨_, hroot_pos, hle⟩
  rw [logProxScalarObj_def, logProxScalarObj_def, zero_add, sub_self, sub_zero] at hle
  have hlog : τ * Real.log ε ≤ τ * Real.log (logProxRoot τ ε 0 + ε) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hε (by linarith)) hτ
  have hsq_pos : 0 < (1 / 2 : ℝ) * logProxRoot τ ε 0 ^ 2 := by positivity
  have hzero_sq : (1 / 2 : ℝ) * (0 : ℝ) ^ 2 = 0 := by ring
  linarith

/-- **Universal global optimality of `logGlobalProx`**: for all `τ ≥ 0`, `ε > 0`, `y ≥ 0`, and
`x ≥ 0`, `logGlobalProx τ ε y` globally minimizes `logProxScalarObj τ ε y` on `[0, ∞)`. -/
theorem logProxScalarObj_logGlobalProx_le {τ ε y x : ℝ}
    (hτ : 0 ≤ τ) (hε : 0 < ε) (hy : 0 ≤ y) (hx : 0 ≤ x) :
    logProxScalarObj τ ε y (logGlobalProx τ ε y) ≤ logProxScalarObj τ ε y x := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · rw [logGlobalProx_of_tau_zero hε hy, logProxScalarObj_def, logProxScalarObj_def]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_mul, add_zero]
    positivity
  · by_cases hΔ : logProxDiscrim τ ε y ≤ 0
    · have h0 : logGlobalProx τ ε y = 0 := by
        rw [logGlobalProx_def]; exact ite_eq_right_iff.2 fun h ↦ False.elim (not_lt_of_ge hΔ h.1)
      rw [h0]
      exact (strictMonoOn_logProxScalarObj_of_discrim_nonpos hε hΔ).monotoneOn le_rfl hx hx
    · push Not at hΔ
      by_cases hroot : logProxRoot τ ε y ≤ 0
      · have h0 : logGlobalProx τ ε y = 0 := by
          rw [logGlobalProx_def]
          exact ite_eq_right_iff.2 fun h ↦ False.elim (not_lt_of_ge hroot h.2.1)
        rw [h0]
        have hmono := strictMonoOn_logProxScalarObj_Ici_root hε hΔ
        rw [max_eq_left hroot] at hmono
        exact hmono.monotoneOn le_rfl hx hx
      · push Not at hroot
        have hor : logProxScalarObj τ ε y 0 ≤ logProxScalarObj τ ε y x ∨
            logProxScalarObj τ ε y (logProxRoot τ ε y) ≤ logProxScalarObj τ ε y x := by
          by_cases hx1 : x ≤ max 0 (logProxLowerRoot τ ε y)
          · left
            rcases le_total (logProxLowerRoot τ ε y) 0 with hlow | hlow
            · rw [max_eq_left hlow] at hx1; rw [le_antisymm hx1 hx]
            · rw [max_eq_right hlow] at hx1
              exact (strictMonoOn_logProxScalarObj_Iic_lowerRoot hε hΔ).monotoneOn
                ⟨le_rfl, hlow⟩ ⟨hx, hx1⟩ hx
          · right; push Not at hx1
            by_cases hx2 : x ≤ logProxRoot τ ε y
            · have hlt_max : max 0 (logProxLowerRoot τ ε y) < logProxRoot τ ε y :=
                max_lt hroot
                  (by dsimp [logProxLowerRoot, logProxRoot]; linarith [Real.sqrt_pos.2 hΔ])
              exact (strictAntiOn_logProxScalarObj_between_roots hε hΔ).antitoneOn
                ⟨hx1.le, hx2⟩ ⟨hlt_max.le, le_rfl⟩ hx2
            · push Not at hx2
              have hmono := strictMonoOn_logProxScalarObj_Ici_root hε hΔ
              rw [max_eq_right hroot.le] at hmono
              exact hmono.monotoneOn le_rfl hx2.le hx2.le
        rw [logGlobalProx_def]
        split_ifs with hcmp
        · exact hor.elim (fun h0 ↦ hcmp.2.2.trans h0) id
        · have hgt : logProxScalarObj τ ε y 0 < logProxScalarObj τ ε y (logProxRoot τ ε y) := by
            by_contra! hle; exact hcmp ⟨hΔ, hroot, hle⟩
          exact hor.elim id (fun hr ↦ hgt.le.trans hr)

/-- **Monotonicity of `logGlobalProx`**: for `τ ≥ 0` and `ε > 0`, `y ↦ logGlobalProx τ ε y` is
nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_logGlobalProx {τ ε y₁ y₂ : ℝ}
    (hτ : 0 ≤ τ) (hε : 0 < ε) (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂) :
    logGlobalProx τ ε y₁ ≤ logGlobalProx τ ε y₂ := by
  rcases eq_or_lt_of_le hy with rfl | hlt
  · exact le_rfl
  · set x₁ : ℝ := logGlobalProx τ ε y₁
    set x₂ : ℝ := logGlobalProx τ ε y₂
    have h₁ := logProxScalarObj_logGlobalProx_le hτ hε hy₁ (logGlobalProx_nonneg τ ε y₂)
    have h₂ := logProxScalarObj_logGlobalProx_le hτ hε (hy₁.trans hy) (logGlobalProx_nonneg τ ε y₁)
    change logProxScalarObj τ ε y₁ x₁ ≤ logProxScalarObj τ ε y₁ x₂ at h₁
    change logProxScalarObj τ ε y₂ x₂ ≤ logProxScalarObj τ ε y₂ x₁ at h₂
    rw [logProxScalarObj_def, logProxScalarObj_def] at h₁ h₂
    have hprod : (x₁ - x₂) * (y₂ - y₁) ≤ 0 := by linarith
    nlinarith [sub_pos.2 hlt]

/-! #### 2. Local Optimality and Monotonicity of `logStatThresh` when `τ = 0 ∨ ε ^ 2 ≤ τ` -/

/-- At `τ = 0`, `logStatThresh 0 ε y = y` for all `ε > 0` and `y ≥ 0`. -/
@[simp]
theorem logStatThresh_of_tau_zero {ε y : ℝ} (hε : 0 < ε) (hy : 0 ≤ y) :
    logStatThresh 0 ε y = y := by
  have hΔ : logProxDiscrim 0 ε y = (y + ε) ^ 2 := by rw [logProxDiscrim_eq_sq_sub]; ring
  have hyε : 0 < y + ε := by linarith
  rw [logStatThresh_def, hΔ,
    ite_eq_right_iff.2 (fun h ↦ False.elim (not_le_of_gt (sq_pos_of_pos hyε) h)),
    logProxRoot_def, logProxC1_def, hΔ, Real.sqrt_sq hyε.le]
  ring

private lemma logProxRoot_pos_of_le_tau_of_discrim_pos {τ ε y : ℝ}
    (hε : 0 < ε) (hy : 0 ≤ y) (hε2 : ε ^ 2 ≤ τ) (hΔ : 0 < logProxDiscrim τ ε y) :
    0 < logProxRoot τ ε y := by
  have hyε : 0 < y + ε := by linarith
  have hsq : (2 * ε) ^ 2 < (y + ε) ^ 2 := by rw [logProxDiscrim_eq_sq_sub] at hΔ; nlinarith
  have hc1 : 0 < logProxC1 y ε := by rw [logProxC1_def]; nlinarith
  rw [logProxRoot_def]; linarith [Real.sqrt_pos.2 hΔ]

/-- In the regime `τ = 0 ∨ ε ^ 2 ≤ τ`, `logStatThresh τ ε y` is nonnegative for `ε > 0`, `y ≥ 0`. -/
theorem logStatThresh_nonneg {τ ε y : ℝ}
    (hε : 0 < ε) (hreg : τ = 0 ∨ ε ^ 2 ≤ τ) (hy : 0 ≤ y) :
    0 ≤ logStatThresh τ ε y := by
  rcases hreg with rfl | hε2
  · rw [logStatThresh_of_tau_zero hε hy]; exact hy
  · rw [logStatThresh_def]
    split_ifs with hΔ
    · exact le_rfl
    · exact (logProxRoot_pos_of_le_tau_of_discrim_pos hε hy hε2 (lt_of_not_ge hΔ)).le

/-- In the regime `τ = 0 ∨ ε ^ 2 ≤ τ`, `logStatThresh τ ε 0 = 0` for all `ε > 0`. -/
theorem logStatThresh_zero {τ ε : ℝ} (hε : 0 < ε) (hreg : τ = 0 ∨ ε ^ 2 ≤ τ) :
    logStatThresh τ ε 0 = 0 := by
  rcases hreg with rfl | hε2
  · exact logStatThresh_of_tau_zero hε le_rfl
  · rw [logStatThresh_def]
    exact ite_eq_left_iff.2 fun hnot ↦
      False.elim (hnot (by rw [logProxDiscrim_eq_sq_sub]; nlinarith [sq_nonneg ε]))

/-- **Strict local optimality of `logStatThresh` on `[0, ∞)`** when `τ = 0 ∨ ε ^ 2 ≤ τ`. -/
theorem exists_pos_forall_lt_logProxScalarObj_logStatThresh {τ ε y : ℝ}
    (hε : 0 < ε) (hreg : τ = 0 ∨ ε ^ 2 ≤ τ) (hy : 0 ≤ y) :
    ∃ δ > (0 : ℝ), ∀ x : ℝ, 0 ≤ x → |x - logStatThresh τ ε y| < δ →
      x ≠ logStatThresh τ ε y →
      logProxScalarObj τ ε y (logStatThresh τ ε y) < logProxScalarObj τ ε y x := by
  rcases hreg with rfl | hε2
  · refine ⟨1, zero_lt_one, fun x _ _ hne ↦ ?_⟩
    rw [logStatThresh_of_tau_zero hε hy] at hne ⊢
    rw [logProxScalarObj_def, logProxScalarObj_def]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_mul, add_zero]
    have hsub : x - y ≠ 0 := sub_ne_zero.2 hne
    positivity
  · by_cases hΔ : logProxDiscrim τ ε y ≤ 0
    · have h0 : logStatThresh τ ε y = 0 := by
        rw [logStatThresh_def]; exact ite_eq_left_iff.2 fun hnot ↦ False.elim (hnot hΔ)
      refine ⟨1, zero_lt_one, fun x hx _ hne ↦ ?_⟩
      rw [h0] at hne ⊢
      exact strictMonoOn_logProxScalarObj_of_discrim_nonpos hε hΔ le_rfl hx
        (lt_of_le_of_ne hx (Ne.symm hne))
    · push Not at hΔ
      have hroot : 0 < logProxRoot τ ε y := logProxRoot_pos_of_le_tau_of_discrim_pos hε hy hε2 hΔ
      have hstat : logStatThresh τ ε y = logProxRoot τ ε y := by
        rw [logStatThresh_def]; exact ite_eq_right_iff.2 fun h ↦ False.elim (not_le_of_gt hΔ h)
      let a : ℝ := max 0 (logProxLowerRoot τ ε y)
      have ha_lt : a < logProxRoot τ ε y :=
        max_lt hroot (by dsimp [logProxLowerRoot, logProxRoot]; linarith [Real.sqrt_pos.2 hΔ])
      refine ⟨logProxRoot τ ε y - a, sub_pos.2 ha_lt, fun x _ hdist hne ↦ ?_⟩
      rw [hstat] at hdist hne ⊢
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hax : a < x := by linarith [(abs_lt.1 hdist).1]
        exact strictAntiOn_logProxScalarObj_between_roots hε hΔ
          ⟨hax.le, hlt.le⟩ ⟨ha_lt.le, le_rfl⟩ hlt
      · have hmono := strictMonoOn_logProxScalarObj_Ici_root hε hΔ
        rw [max_eq_right hroot.le] at hmono
        exact hmono le_rfl hgt.le hgt

/-- In the regime `τ = 0 ∨ ε ^ 2 ≤ τ`, `logStatThresh τ ε y` locally minimizes
`logProxScalarObj τ ε y` on `Set.Ici 0`. -/
theorem isLocalMinOn_logStatThresh {τ ε y : ℝ}
    (hε : 0 < ε) (hreg : τ = 0 ∨ ε ^ 2 ≤ τ) (hy : 0 ≤ y) :
    IsLocalMinOn (logProxScalarObj τ ε y) (Set.Ici 0) (logStatThresh τ ε y) := by
  obtain ⟨δ, hδ, hstrict⟩ := exists_pos_forall_lt_logProxScalarObj_logStatThresh hε hreg hy
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (logStatThresh τ ε y) hδ] with x hx_ball hx0
  by_cases hxeq : x = logStatThresh τ ε y
  · rw [hxeq]
  · rw [Metric.mem_ball, Real.dist_eq] at hx_ball
    exact (hstrict x hx0 hx_ball hxeq).le

/-- In the regime `τ = 0 ∨ ε ^ 2 ≤ τ`, `logStatThresh τ ε y` locally minimizes
`logProxSymmObj τ ε y` on `ℝ`. -/
theorem isLocalMin_logProxSymmObj_logStatThresh {τ ε y : ℝ}
    (hε : 0 < ε) (hreg : τ = 0 ∨ ε ^ 2 ≤ τ) (hy : 0 ≤ y) :
    IsLocalMin (logProxSymmObj τ ε y) (logStatThresh τ ε y) := by
  obtain ⟨δ, hδ, hstrict⟩ := exists_pos_forall_lt_logProxScalarObj_logStatThresh hε hreg hy
  have hstat_nonneg : 0 ≤ logStatThresh τ ε y := logStatThresh_nonneg hε hreg hy
  have hsymm_eq : ∀ z : ℝ, 0 ≤ z → logProxSymmObj τ ε y z = logProxScalarObj τ ε y z :=
    fun z hz ↦ by rw [logProxSymmObj_def, logProxScalarObj_def, abs_of_nonneg hz]
  rcases eq_or_lt_of_le hstat_nonneg with h0 | hpos
  · rw [← h0] at hstrict ⊢
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with x hx_ball
    by_cases hx0 : x = 0
    · rw [hx0]
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx_ball
      have habs_lt : logProxScalarObj τ ε y 0 < logProxScalarObj τ ε y |x| :=
        hstrict |x| (abs_nonneg x) (by rwa [sub_zero, abs_abs]) (abs_ne_zero.2 hx0)
      have hsymm_le : logProxScalarObj τ ε y |x| ≤ logProxSymmObj τ ε y x := by
        rw [logProxScalarObj_def, logProxSymmObj_def]
        nlinarith [le_abs_self x, sq_abs x]
      rw [hsymm_eq 0 le_rfl]
      exact (habs_lt.trans_le hsymm_le).le
  · filter_upwards [Metric.ball_mem_nhds (logStatThresh τ ε y) (lt_min hδ hpos)] with x hx_ball
    rw [Metric.mem_ball, Real.dist_eq] at hx_ball
    have hx_nonneg : 0 ≤ x := by
      linarith [(abs_lt.1 (hx_ball.trans_le (min_le_right _ _))).1]
    rw [hsymm_eq _ hstat_nonneg, hsymm_eq x hx_nonneg]
    by_cases hxeq : x = logStatThresh τ ε y
    · rw [hxeq]
    · exact (hstrict x hx_nonneg (hx_ball.trans_le (min_le_left _ _)) hxeq).le

/-- **Monotonicity of `logStatThresh`** in the regime `τ = 0 ∨ ε ^ 2 ≤ τ`. -/
theorem monotoneOn_logStatThresh {τ ε y₁ y₂ : ℝ}
    (hε : 0 < ε) (hreg : τ = 0 ∨ ε ^ 2 ≤ τ) (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂) :
    logStatThresh τ ε y₁ ≤ logStatThresh τ ε y₂ := by
  by_cases hΔ₁ : logProxDiscrim τ ε y₁ ≤ 0
  · rw [logStatThresh_def, ite_eq_left_iff.2 (fun hnot ↦ False.elim (hnot hΔ₁))]
    exact logStatThresh_nonneg hε hreg (hy₁.trans hy)
  · push Not at hΔ₁
    have hΔ_le : logProxDiscrim τ ε y₁ ≤ logProxDiscrim τ ε y₂ := by
      rw [logProxDiscrim_eq_sq_sub, logProxDiscrim_eq_sq_sub]
      have hpos : 0 < y₁ + ε := by linarith
      nlinarith
    have hΔ₂ : 0 < logProxDiscrim τ ε y₂ := hΔ₁.trans_le hΔ_le
    rw [logStatThresh_def, ite_eq_right_iff.2 (fun h ↦ False.elim (not_le_of_gt hΔ₁ h)),
      logStatThresh_def, ite_eq_right_iff.2 (fun h ↦ False.elim (not_le_of_gt hΔ₂ h)),
      logProxRoot_def, logProxRoot_def, logProxC1_def, logProxC1_def]
    linarith [Real.sqrt_le_sqrt hΔ_le]

/-- **Agreement of `logStatThresh` and `logGlobalProx`** when `τ = 0`, `y ≤ 2 * √τ - ε`, or
`τ / ε ≤ y`. -/
theorem logStatThresh_eq_logGlobalProx {τ ε y : ℝ}
    (hτ : 0 ≤ τ) (hε : 0 < ε) (hy : 0 ≤ y)
    (h : τ = 0 ∨ y ≤ 2 * Real.sqrt τ - ε ∨ τ / ε ≤ y) :
    logStatThresh τ ε y = logGlobalProx τ ε y := by
  rcases h with rfl | hsmall | hlarge
  · rw [logStatThresh_of_tau_zero hε hy, logGlobalProx_of_tau_zero hε hy]
  · have hΔ : logProxDiscrim τ ε y ≤ 0 := by
      rw [logProxDiscrim_eq_sq_sub]
      have hyε : 0 < y + ε := by linarith
      have hsq : (y + ε) ^ 2 ≤ (2 * Real.sqrt τ) ^ 2 :=
        pow_le_pow_left₀ hyε.le (by linarith) 2
      have h4 : (2 * Real.sqrt τ) ^ 2 = 4 * τ := by
        calc (2 * Real.sqrt τ) ^ 2 = 4 * Real.sqrt τ ^ 2 := by ring
          _ = 4 * τ := by rw [Real.sq_sqrt hτ]
      linarith
    rw [logStatThresh_def, ite_eq_left_iff.2 (fun hnot ↦ False.elim (hnot hΔ)),
      logGlobalProx_def, ite_eq_right_iff.2 (fun hc ↦ False.elim (not_lt_of_ge hΔ hc.1))]
  · by_cases hΔ : logProxDiscrim τ ε y ≤ 0
    · rw [logStatThresh_def, ite_eq_left_iff.2 (fun hnot ↦ False.elim (hnot hΔ)),
        logGlobalProx_def, ite_eq_right_iff.2 (fun hc ↦ False.elim (not_lt_of_ge hΔ hc.1))]
    · push Not at hΔ
      rw [logStatThresh_def, ite_eq_right_iff.2 (fun hc ↦ False.elim (not_le_of_gt hΔ hc))]
      have hτε : τ - ε * y ≤ 0 := by linarith [(div_le_iff₀ hε).1 hlarge]
      have hΔ_ge : (logProxC1 y ε) ^ 2 ≤ logProxDiscrim τ ε y := by
        rw [logProxDiscrim_def, logProxC1_def]; linarith
      have hroot_nonneg : 0 ≤ logProxRoot τ ε y := by
        have habs : |logProxC1 y ε| ≤ Real.sqrt (logProxDiscrim τ ε y) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hΔ_ge
        rw [logProxRoot_def]; linarith [neg_le_abs (logProxC1 y ε)]
      rcases eq_or_lt_of_le hroot_nonneg with hroot0 | hroot_pos
      · rw [← hroot0, logGlobalProx_def]
        exact (ite_eq_right_iff.2 fun hc ↦ False.elim ((ne_of_gt hc.2.1) hroot0.symm)).symm
      · have hlow_nonpos : logProxLowerRoot τ ε y ≤ 0 := by
          nlinarith [logProxLowerRoot_mul_logProxRoot hΔ.le]
        have hanti := strictAntiOn_logProxScalarObj_between_roots hε hΔ
        rw [max_eq_left hlow_nonpos] at hanti
        have hobj_lt : logProxScalarObj τ ε y (logProxRoot τ ε y) < logProxScalarObj τ ε y 0 :=
          hanti ⟨le_rfl, hroot_pos.le⟩ ⟨hroot_pos.le, le_rfl⟩ hroot_pos
        rw [logGlobalProx_def,
          ite_eq_left_iff.2 (fun hnot ↦ False.elim (hnot ⟨hΔ, hroot_pos, hobj_lt.le⟩))]

/-! #### 3. Phase-Transition Counterexamples -/

/-- At `(τ, ε, y) = (4, 1, 31 / 10)` inside `(3, 4)`, `logStatThresh 4 1 (31 / 10) = 3 / 2`. -/
theorem logStatThresh_four_one : logStatThresh 4 1 (31 / 10) = 3 / 2 := by
  have hΔ : logProxDiscrim 4 1 (31 / 10) = (9 / 10 : ℝ) ^ 2 := by
    rw [logProxDiscrim_def]; norm_num
  have hΔ_pos : 0 < logProxDiscrim 4 1 (31 / 10) := by rw [hΔ]; norm_num
  rw [logStatThresh_def, ite_eq_right_iff.2 (fun hc ↦ False.elim (not_le_of_gt hΔ_pos hc)),
    logProxRoot_def, logProxC1_def, hΔ, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10)]
  norm_num

private lemma nine_tenths_lt_log_five_halves : (9 / 10 : ℝ) < Real.log (5 / 2) := by
  rw [show (5 / 2 : ℝ) = 5 / 2 from rfl, Real.log_div (by norm_num) (by norm_num)]
  linarith [(abs_sub_le_iff.1 Real.log_five_near_10).2, Real.log_two_lt_d9]

/-- Strict global suboptimality of `logStatThresh` at `(τ, ε, y) = (4, 1, 31 / 10)`. -/
theorem logProxScalarObj_zero_lt_logStatThresh_four_one :
    logProxScalarObj 4 1 (31 / 10) 0 = 961 / 200 ∧
      (961 / 200 : ℝ) < 976 / 200 ∧
      (976 / 200 : ℝ) < logProxScalarObj 4 1 (31 / 10) (logStatThresh 4 1 (31 / 10)) ∧
      logProxScalarObj 4 1 (31 / 10) 0 <
        logProxScalarObj 4 1 (31 / 10) (logStatThresh 4 1 (31 / 10)) := by
  have h0 : logProxScalarObj 4 1 (31 / 10) 0 = 961 / 200 := by
    rw [logProxScalarObj_def]
    simp only [zero_sub, zero_add, Real.log_one, mul_zero, add_zero]
    norm_num
  have hstat : (976 / 200 : ℝ) < logProxScalarObj 4 1 (31 / 10) (logStatThresh 4 1 (31 / 10)) := by
    rw [logStatThresh_four_one, logProxScalarObj_def, show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num]
    linarith [nine_tenths_lt_log_five_halves]
  exact ⟨h0, by norm_num, hstat, by linarith⟩

/-- At `(τ, ε, y) = (4, 1, 31 / 10)`, `logGlobalProx 4 1 (31 / 10) = 0`. -/
theorem logGlobalProx_four_one : logGlobalProx 4 1 (31 / 10) = 0 := by
  have hlt := logProxScalarObj_zero_lt_logStatThresh_four_one.2.2.2
  have hroot : logProxRoot 4 1 (31 / 10) = logStatThresh 4 1 (31 / 10) := by
    have hΔ : 0 < logProxDiscrim 4 1 (31 / 10) := by rw [logProxDiscrim_def]; norm_num
    rw [logStatThresh_def, ite_eq_right_iff.2 (fun hc ↦ False.elim (not_le_of_gt hΔ hc))]
  rw [logGlobalProx_def]
  exact ite_eq_right_iff.2 fun ⟨_, _, hle⟩ ↦ False.elim (by rw [hroot] at hle; linarith)

/-! #### 4. Negative-Output and Non-Stationarity Counterexamples when `0 < τ < ε ^ 2` -/

/-- At `(τ, ε, y) = (1, 2, 1 / 6)` (with `0 < τ < ε ^ 2`),
`logProxDiscrim 1 2 (1 / 6) = 25 / 36`. -/
theorem logProxDiscrim_one_two : logProxDiscrim 1 2 (1 / 6) = 25 / 36 := by
  rw [logProxDiscrim_def]; norm_num

/-- At `(τ, ε, y) = (1, 2, 1 / 6)`, `logStatThresh 1 2 (1 / 6) = -1 / 2 < 0`. -/
theorem logStatThresh_one_two : logStatThresh 1 2 (1 / 6) = -1 / 2 := by
  have hΔ : logProxDiscrim 1 2 (1 / 6) = (5 / 6 : ℝ) ^ 2 := by
    rw [logProxDiscrim_one_two]; norm_num
  have hΔ_pos : 0 < logProxDiscrim 1 2 (1 / 6) := by rw [hΔ]; norm_num
  rw [logStatThresh_def, ite_eq_right_iff.2 (fun hc ↦ False.elim (not_le_of_gt hΔ_pos hc)),
    logProxRoot_def, logProxC1_def, hΔ, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 6)]
  norm_num

/-- At `(τ, ε, y) = (1, 2, 1 / 6)`, `deriv (logProxSymmObj 1 2 (1 / 6)) (-1 / 2) = -16 / 15`. -/
theorem deriv_logProxSymmObj_one_two :
    deriv (logProxSymmObj 1 2 (1 / 6)) (-1 / 2) = -16 / 15 := by
  rw [(hasDerivAt_logProxSymmObj_of_neg (by norm_num : (-1 / 2 : ℝ) < 0) (by norm_num)).deriv]
  norm_num

/-- At `(τ, ε, y) = (1, 2, 1 / 6)`, `deriv (logProxScalarObj 1 2 (1 / 6)) (1 / 2) = 11 / 15`. -/
theorem deriv_logProxScalarObj_one_two :
    deriv (logProxScalarObj 1 2 (1 / 6)) (1 / 2) = 11 / 15 := by
  rw [(hasDerivAt_logProxScalarObj (by norm_num : (1 / 2 : ℝ) + 2 ≠ 0)).deriv]
  dsimp [logProxQuad, logProxC1]; norm_num

/-- **Sharpness of `ε ^ 2 ≤ τ`**: whenever `0 < τ < ε ^ 2`, there exists `y > 0` with
`0 < logProxDiscrim τ ε y`, `logStatThresh τ ε y < 0`, and
`deriv (logProxSymmObj τ ε y) (logStatThresh τ ε y) < 0`. -/
theorem exists_pos_logStatThresh_neg_of_lt_sq {τ ε : ℝ}
    (hτ : 0 < τ) (hε : 0 < ε) (hlt : τ < ε ^ 2) :
    ∃ y > (0 : ℝ), 0 < logProxDiscrim τ ε y ∧ logStatThresh τ ε y < 0 ∧
      deriv (logProxSymmObj τ ε y) (logStatThresh τ ε y) < 0 := by
  let a : ℝ := max 0 (2 * Real.sqrt τ - ε)
  let b : ℝ := τ / ε
  have hsqrt_lt : Real.sqrt τ < ε := Real.sqrt_sq hε.le ▸ Real.sqrt_lt_sqrt hτ.le hlt
  have hsq_tau : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
  have hab : a < b := max_lt (div_pos hτ hε) (by
    rw [lt_div_iff₀ hε]; nlinarith [sq_pos_of_pos (sub_pos.2 hsqrt_lt)])
  let y : ℝ := (a + b) / 2
  have hay : a < y := by dsimp [y]; linarith
  have hyb : y < b := by dsimp [y]; linarith
  have hy_pos : 0 < y := lt_of_le_of_lt (le_max_left _ _) hay
  have hΔ_pos : 0 < logProxDiscrim τ ε y := by
    rw [logProxDiscrim_eq_sq_sub]
    have hgt : 2 * Real.sqrt τ < y + ε := by linarith [lt_of_le_of_lt (le_max_right _ _) hay]
    have hsq_lt : (2 * Real.sqrt τ) ^ 2 < (y + ε) ^ 2 :=
      sq_lt_sq₀ (by positivity) (by positivity) |>.2 hgt
    nlinarith
  have hy_lt_ε : y < ε := hyb.trans (by dsimp [b]; rw [div_lt_iff₀ hε]; nlinarith)
  have hτε_pos : 0 < τ - ε * y := by linarith [(lt_div_iff₀ hε).1 hyb]
  have hstat_neg : logStatThresh τ ε y < 0 := by
    rw [logStatThresh_def, ite_eq_right_iff.2 (fun hc ↦ False.elim (not_le_of_gt hΔ_pos hc)),
      logProxRoot_def, logProxC1_def]
    have hΔ_lt : logProxDiscrim τ ε y < (ε - y) ^ 2 := by rw [logProxDiscrim_def]; nlinarith
    have hsqrt_bound : Real.sqrt (logProxDiscrim τ ε y) < ε - y :=
      Real.sqrt_sq (sub_pos.2 hy_lt_ε).le ▸ Real.sqrt_lt_sqrt hΔ_pos.le hΔ_lt
    linarith
  have hderiv_neg : deriv (logProxSymmObj τ ε y) (logStatThresh τ ε y) < 0 := by
    set s : ℝ := logStatThresh τ ε y
    have hs_ε : 0 < -s + ε := by linarith
    rw [(hasDerivAt_logProxSymmObj_of_neg hstat_neg hs_ε.ne').deriv]
    linarith [div_pos hτ hs_ε]
  exact ⟨y, hy_pos, hΔ_pos, hstat_neg, hderiv_neg⟩

/-! #### 5. Universal Coercive Linear Growth Bounds -/

/-- **Universal coercive linear growth bound for `logStatThresh`**. -/
theorem le_two_mul_abs_logStatThresh_add {τ ε y : ℝ}
    (hτ : 0 ≤ τ) (hε : 0 < ε) (hy : 0 ≤ y) :
    y ≤ 2 * |logStatThresh τ ε y| + max (2 * Real.sqrt τ) (τ / ε) + ε := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · rw [logStatThresh_of_tau_zero hε hy, abs_of_nonneg hy, Real.sqrt_zero, mul_zero, zero_div,
      max_self]
    linarith
  · by_cases hΔ : logProxDiscrim τ ε y ≤ 0
    · rw [logProxDiscrim_eq_sq_sub] at hΔ
      have h4 : (2 * Real.sqrt τ) ^ 2 = 4 * τ := by
        calc (2 * Real.sqrt τ) ^ 2 = 4 * Real.sqrt τ ^ 2 := by ring
          _ = 4 * τ := by rw [Real.sq_sqrt hτ_pos.le]
      have hyε_le : y + ε ≤ 2 * Real.sqrt τ := by
        have h0 : 0 ≤ 2 * Real.sqrt τ := by positivity
        nlinarith [sq_nonneg (y + ε - 2 * Real.sqrt τ)]
      linarith [le_max_left (2 * Real.sqrt τ) (τ / ε), abs_nonneg (logStatThresh τ ε y)]
    · push Not at hΔ
      have hstat : logStatThresh τ ε y = logProxRoot τ ε y := by
        rw [logStatThresh_def]; exact ite_eq_right_iff.2 fun hc ↦ False.elim (not_le_of_gt hΔ hc)
      have h2 : y - ε ≤ 2 * logStatThresh τ ε y := by
        rw [hstat, logProxRoot_def, logProxC1_def]
        linarith [Real.sqrt_nonneg (logProxDiscrim τ ε y)]
      have hmax : 0 ≤ max (2 * Real.sqrt τ) (τ / ε) :=
        le_trans (by positivity) (le_max_left _ _)
      linarith [le_abs_self (logStatThresh τ ε y)]

/-- **Universal coercive linear growth bound for `logGlobalProx`**. -/
theorem le_two_mul_logGlobalProx_add {τ ε y : ℝ}
    (hτ : 0 ≤ τ) (hε : 0 < ε) (hy : 0 ≤ y) :
    y ≤ 2 * logGlobalProx τ ε y + max (2 * Real.sqrt τ) (τ / ε) + ε := by
  by_cases hle : y ≤ max (2 * Real.sqrt τ) (τ / ε)
  · linarith [logGlobalProx_nonneg τ ε y]
  · push Not at hle
    have hgt_sqrt : 2 * Real.sqrt τ < y := (le_max_left _ _).trans_lt hle
    have hgt_div : τ / ε < y := (le_max_right _ _).trans_lt hle
    have heq := logStatThresh_eq_logGlobalProx hτ hε hy (Or.inr (Or.inr hgt_div.le))
    have hΔ_pos : 0 < logProxDiscrim τ ε y := by
      rw [logProxDiscrim_eq_sq_sub]
      have h0 : 0 ≤ 2 * Real.sqrt τ := by positivity
      have hyε : 2 * Real.sqrt τ < y + ε := by linarith
      have h4 : (2 * Real.sqrt τ) ^ 2 = 4 * τ := by
        calc (2 * Real.sqrt τ) ^ 2 = 4 * Real.sqrt τ ^ 2 := by ring
          _ = 4 * τ := by rw [Real.sq_sqrt hτ]
      nlinarith
    have hprox_eq : logGlobalProx τ ε y = logProxRoot τ ε y := by
      rw [← heq, logStatThresh_def]
      exact ite_eq_right_iff.2 fun hc ↦ False.elim (not_le_of_gt hΔ_pos hc)
    have h2 : y - ε ≤ 2 * logGlobalProx τ ε y := by
      rw [hprox_eq, logProxRoot_def, logProxC1_def]
      linarith [Real.sqrt_nonneg (logProxDiscrim τ ε y)]
    have hmax : 0 ≤ max (2 * Real.sqrt τ) (τ / ε) :=
      le_trans (by positivity) (le_max_left _ _)
    linarith

end TubalTensor

end
