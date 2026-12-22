/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.NormedSpace.Smoothness
public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Lp.Matrix

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Operator Logarithmic Norms, Coppel--Lozinskii Estimates, and $L^1$ Linear Propagators

Develops the Lozinskii--Dahlquist logarithmic norm for bounded linear endomorphisms on real
seminormed and normed spaces, convexity and Bochner/interval-integral Jensen inequalities for the
logarithmic norm, induced $\ell^p$ matrix norms and logarithmic norms (including the Euclidean
spectral formula and $\ell^\infty$ row-sum formula), right-hand norm differentiation on arbitrary
real seminormed spaces, two-sided Coppel--Lozinskii norm inequalities for $L^1$-Carathéodory
linear ODEs without completeness or finite-dimensionality, and the two-time $L^1$-Carathéodory
linear propagator on Banach spaces.

## Main declarations

* `ContinuousLinearMap.logNorm`, `ContinuousLinearMap.lipschitzWith_one_logNorm`,
  `ContinuousLinearMap.logNorm_combo_le`, `ContinuousLinearMap.convexOn_logNorm`,
  `ContinuousLinearMap.logNorm_convex_combo_le`,
  `ContinuousLinearMap.normTangentPos_apply_le_logNorm_mul_norm`,
  `ContinuousLinearMap.neg_logNorm_neg_mul_norm_le_normTangentNeg_apply`,
  `ContinuousLinearMap.inner_le_logNorm_mul_norm_sq`,
  `ContinuousLinearMap.logNorm_eq_sSup_inner_sphere`,
  `ContinuousLinearMap.logNorm_eq_zero_of_forall_inner_eq_zero`,
  `ContinuousLinearMap.integrable_logNorm_comp`, `ContinuousLinearMap.logNorm_integral_le`,
  `ContinuousLinearMap.intervalIntegrable_logNorm_comp`,
  `ContinuousLinearMap.logNorm_intervalIntegral_zero_one_le`.
* `Matrix.toLpCLM`, `Matrix.lpLogNorm`, `Matrix.norm_toLpCLM_two`,
  `Matrix.norm_toLpCLM_diagonal`, `Matrix.lpLogNorm_diagonal`, `Matrix.lpLogNorm_neg_diagonal`,
  `Matrix.isHermitian_add_transpose`, `Matrix.lpLogNorm_two_eq_half_maxEigenvalue`,
  `Matrix.lpLogNorm_top_eq_sup'`.
* `ODE.hasDerivWithinAt_norm_Ici`, `ODE.integrableOn_logNorm`, `ODE.integrableOn_neg_logNorm`,
  `ODE.norm_le_mul_exp_integral_logNorm`, `ODE.mul_exp_neg_integral_logNorm_le_norm`,
  `ODE.norm_le_and_ge_exp_integral_logNorm`, `ODE.ne_zero_of_ae_hasDerivAt_linear`,
  `ODE.norm_le_and_ge_exp_integral_logNorm_Ico`.
* `ODE.l1LinearPropagator`, `ODE.l1LinearPropagator_self`,
  `ODE.l1LinearPropagator_eq_one_add_intervalIntegral`,
  `ODE.absolutelyContinuousOnInterval_l1LinearPropagator`, `ODE.ae_hasDerivAt_l1LinearPropagator`,
  `ODE.eq_l1LinearPropagator_apply`, `ODE.eq_l1LinearPropagator_apply_of_ae_hasDerivAt`,
  `ODE.l1LinearPropagator_comp`, `ODE.l1LinearPropagator_comp_swap`,
  `ODE.isUnit_l1LinearPropagator`, `ODE.norm_l1LinearPropagator_le_exp_logNorm`,
  `ODE.exp_neg_integral_logNorm_le_norm_l1LinearPropagator`, `ODE.norm_l1LinearPropagator_bounds`,
  `ODE.norm_l1LinearPropagator_le_exp_integral_norm`, `ODE.l1LinearPropagator_const`.
* `Matrix.planarSkewMatrix`, `ODE.l1LinearPropagator_indicator_zero_two`.

## References

* Gerhard Kirsten, Luca Saluzzi, *A multilinear HJB-POD method for the optimal control of PDEs*,
  arXiv:2305.08803 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Operator logarithmic norm (Lozinskii--Dahlquist measure) -/

namespace ContinuousLinearMap
section Seminormed
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **logarithmic norm** (Lozinskii--Dahlquist measure) of `T : E →L[ℝ] E`. -/
noncomputable def logNorm (T : E →L[ℝ] E) : ℝ := NormedSpace.normTangentPos (1 : E →L[ℝ] E) T

/-- Definitional unfolding of `ContinuousLinearMap.logNorm`. -/
theorem logNorm_def (T : E →L[ℝ] E) :
    logNorm T = NormedSpace.normTangentPos (1 : E →L[ℝ] E) T := by rfl

/-- Infimum difference-quotient formula for `ContinuousLinearMap.logNorm`. -/
theorem logNorm_eq_sInf (T : E →L[ℝ] E) :
    logNorm T = sInf ((fun h : ℝ ↦ (‖(1 : E →L[ℝ] E) + h • T‖ - ‖(1 : E →L[ℝ] E)‖) / h) ''
      Set.Ioi 0) := NormedSpace.normTangentPos_def (1 : E →L[ℝ] E) T

/-- Right-hand limit characterization of `ContinuousLinearMap.logNorm`. -/
theorem tendsto_div_norm_one_add_smul_nhdsGT (T : E →L[ℝ] E) :
    Tendsto (fun h : ℝ ↦ (‖(1 : E →L[ℝ] E) + h • T‖ - ‖(1 : E →L[ℝ] E)‖) / h)
      (𝓝[>] 0) (𝓝 (logNorm T)) := NormedSpace.tendsto_norm_sub_div_nhdsGT_zero (1 : E →L[ℝ] E) T

@[simp, grind =] theorem logNorm_zero : logNorm (0 : E →L[ℝ] E) = 0 :=
  NormedSpace.normTangentPos_zero_right (1 : E →L[ℝ] E)

/-- Positive homogeneity of `ContinuousLinearMap.logNorm`. -/
theorem logNorm_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (T : E →L[ℝ] E) :
    logNorm (c • T) = c * logNorm T :=
  NormedSpace.normTangentPos_smul_right_of_nonneg (1 : E →L[ℝ] E) T hc

/-- Subadditivity of `ContinuousLinearMap.logNorm`. -/
theorem logNorm_add_le (S T : E →L[ℝ] E) : logNorm (S + T) ≤ logNorm S + logNorm T :=
  NormedSpace.normTangentPos_add_le (1 : E →L[ℝ] E) S T

/-- Upper operator-norm bound `logNorm T ≤ ‖T‖`. -/
theorem logNorm_le_norm (T : E →L[ℝ] E) : logNorm T ≤ ‖T‖ :=
  NormedSpace.normTangentPos_le_norm (1 : E →L[ℝ] E) T

/-- Lower dual bound `-logNorm (-T) ≤ logNorm T`. -/
theorem neg_logNorm_neg_le_logNorm (T : E →L[ℝ] E) : -logNorm (-T) ≤ logNorm T := by
  have h := logNorm_add_le T (-T); rw [add_neg_cancel, logNorm_zero] at h; linarith

/-- Lower operator-norm bound `-‖T‖ ≤ logNorm T`. -/
theorem neg_norm_le_logNorm (T : E →L[ℝ] E) : -‖T‖ ≤ logNorm T := by
  have h1 := logNorm_le_norm (-T); rw [norm_neg] at h1; linarith [neg_logNorm_neg_le_logNorm T]

/-- `|logNorm T| ≤ ‖T‖`. -/
theorem abs_logNorm_le_norm (T : E →L[ℝ] E) : |logNorm T| ≤ ‖T‖ :=
  abs_le.mpr ⟨neg_norm_le_logNorm T, logNorm_le_norm T⟩

/-- `|logNorm S - logNorm T| ≤ ‖S - T‖`. -/
theorem abs_logNorm_sub_logNorm_le (S T : E →L[ℝ] E) : |logNorm S - logNorm T| ≤ ‖S - T‖ := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h := (logNorm_add_le T (S - T)).trans (add_le_add_right (logNorm_le_norm _) _)
    rw [add_sub_cancel] at h; linarith
  · have h := (logNorm_add_le S (T - S)).trans (add_le_add_right (logNorm_le_norm _) _)
    rw [add_sub_cancel, norm_sub_rev T S] at h; linarith

/-- `ContinuousLinearMap.logNorm` is `1`-Lipschitz on `E →L[ℝ] E`. -/
theorem lipschitzWith_one_logNorm : LipschitzWith 1 (logNorm : (E →L[ℝ] E) → ℝ) :=
  LipschitzWith.of_dist_le_mul fun S T ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]; exact abs_logNorm_sub_logNorm_le S T

/-- Continuity of `ContinuousLinearMap.logNorm`. -/
theorem continuous_logNorm : Continuous (logNorm : (E →L[ℝ] E) → ℝ) :=
  lipschitzWith_one_logNorm.continuous

/-- Nonnegative linear combinations satisfy
`logNorm (a • S + b • T) ≤ a * logNorm S + b * logNorm T`. -/
theorem logNorm_combo_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (S T : E →L[ℝ] E) :
    logNorm (a • S + b • T) ≤ a * logNorm S + b * logNorm T :=
  (logNorm_add_le (a • S) (b • T)).trans_eq
    (by rw [logNorm_smul_of_nonneg ha, logNorm_smul_of_nonneg hb])

/-- Convexity of `ContinuousLinearMap.logNorm` on `E →L[ℝ] E`. -/
theorem convexOn_logNorm : ConvexOn ℝ Set.univ (logNorm : (E →L[ℝ] E) → ℝ) :=
  ⟨convex_univ, fun S _ T _ _ _ ha hb _ ↦ logNorm_combo_le ha hb S T⟩

/-- Convex combinations satisfy
`logNorm (c • S + (1 - c) • T) ≤ c * logNorm S + (1 - c) * logNorm T` for `c ∈ [0, 1]`. -/
theorem logNorm_convex_combo_le {c : ℝ} (hc : c ∈ Set.Icc 0 1) (S T : E →L[ℝ] E) :
    logNorm (c • S + (1 - c) • T) ≤ c * logNorm S + (1 - c) * logNorm T :=
  logNorm_combo_le hc.1 (sub_nonneg.mpr hc.2) S T

/-- **Pointwise upper directional tangent bridge** `normTangentPos x (T x) ≤ logNorm T * ‖x‖`. -/
theorem normTangentPos_apply_le_logNorm_mul_norm (T : E →L[ℝ] E) (x : E) :
    NormedSpace.normTangentPos x (T x) ≤ logNorm T * ‖x‖ := by
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
  · have hTx : ‖T x‖ = 0 := le_antisymm (by simpa [← hx0] using T.le_opNorm x) (norm_nonneg _)
    exact (NormedSpace.normTangentPos_le_norm x (T x)).trans (by rw [hTx, ← hx0, mul_zero])
  · have hid1 : ‖(1 : E →L[ℝ] E)‖ = 1 := le_antisymm norm_id_le
      (by have h : ‖x‖ ≤ ‖(1 : E →L[ℝ] E)‖ * ‖x‖ := (1 : E →L[ℝ] E).le_opNorm x; nlinarith)
    refine le_of_tendsto_of_tendsto (NormedSpace.tendsto_norm_sub_div_nhdsGT_zero x (T x))
      ((tendsto_div_norm_one_add_smul_nhdsGT T).mul_const ‖x‖) ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hop : ‖x + h • T x‖ ≤ ‖(1 : E →L[ℝ] E) + h • T‖ * ‖x‖ := by
      simpa using ((1 : E →L[ℝ] E) + h • T).le_opNorm x
    rw [hid1, div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) hh.le

/-- **Pointwise lower directional tangent bridge** `-logNorm (-T) * ‖x‖ ≤ normTangentNeg x (T x)`.
-/
theorem neg_logNorm_neg_mul_norm_le_normTangentNeg_apply (T : E →L[ℝ] E) (x : E) :
    -logNorm (-T) * ‖x‖ ≤ NormedSpace.normTangentNeg x (T x) := by
  rw [NormedSpace.normTangentNeg_eq_neg_normTangentPos_neg]
  have h := normTangentPos_apply_le_logNorm_mul_norm (-T) x; simp only [neg_apply] at h; linarith
end Seminormed

section NormedNontrivial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- Infimum formula for `ContinuousLinearMap.logNorm` on a nontrivial normed space. -/
theorem logNorm_eq_sInf_sub_one (T : E →L[ℝ] E) :
    logNorm T = sInf ((fun h : ℝ ↦ (‖(1 : E →L[ℝ] E) + h • T‖ - 1) / h) '' Set.Ioi 0) := by
  rw [logNorm_eq_sInf, show ‖(1 : E →L[ℝ] E)‖ = 1 from norm_id]

/-- Right-hand limit `(‖1 + h • T‖ - 1) / h → logNorm T` on a nontrivial normed space. -/
theorem tendsto_div_norm_one_add_smul_sub_one_nhdsGT (T : E →L[ℝ] E) :
    Tendsto (fun h : ℝ ↦ (‖(1 : E →L[ℝ] E) + h • T‖ - 1) / h) (𝓝[>] 0) (𝓝 (logNorm T)) := by
  simpa only [show ‖(1 : E →L[ℝ] E)‖ = 1 from norm_id] using tendsto_div_norm_one_add_smul_nhdsGT T

/-- Scalar-identity shift law `logNorm (T + c • 1) = logNorm T + c` on a nontrivial normed space. -/
theorem logNorm_add_smul_one (T : E →L[ℝ] E) (c : ℝ) :
    logNorm (T + c • (1 : E →L[ℝ] E)) = logNorm T + c := by
  rw [logNorm_def, add_comm T, NormedSpace.normTangentPos_add_smul_self,
    show ‖(1 : E →L[ℝ] E)‖ = 1 from norm_id, mul_one, ← logNorm_def, add_comm]

@[simp, grind =] theorem logNorm_smul_one (c : ℝ) : logNorm (c • (1 : E →L[ℝ] E)) = c := by
  simpa using logNorm_add_smul_one (0 : E →L[ℝ] E) c

@[simp, grind =] theorem logNorm_one : logNorm (1 : E →L[ℝ] E) = 1 := by
  simpa using logNorm_smul_one (E := E) 1
end NormedNontrivial

section InnerProduct
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma inner_eq_norm_mul_normTangentPos (x y : H) :
    ⟪x, y⟫_ℝ = ‖x‖ * NormedSpace.normTangentPos x y := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hden : Tendsto (fun h : ℝ ↦ ‖x + h • y‖ + ‖x‖) (𝓝[>] 0) (𝓝 (2 * ‖x‖)) := by
      simpa [two_mul] using ((by fun_prop : Continuous fun h : ℝ ↦ ‖x + h • y‖ + ‖x‖).tendsto
        0).mono_left nhdsWithin_le_nhds
    have hlhs : Tendsto (fun h : ℝ ↦ 2 * ⟪x, y⟫_ℝ + h * ‖y‖ ^ 2) (𝓝[>] 0) (𝓝 (2 * ⟪x, y⟫_ℝ)) := by
      simpa using ((by fun_prop : Continuous fun h : ℝ ↦ 2 * ⟪x, y⟫_ℝ + h * ‖y‖ ^ 2).tendsto
        0).mono_left nhdsWithin_le_nhds
    have hev : (fun h : ℝ ↦ (‖x + h • y‖ + ‖x‖) * ((‖x + h • y‖ - ‖x‖) / h)) =ᶠ[𝓝[>] 0]
        fun h : ℝ ↦ 2 * ⟪x, y⟫_ℝ + h * ‖y‖ ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      have hsq := norm_add_sq_real x (h • y)
      rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg hh.le, mul_pow] at hsq
      rw [← mul_div_assoc, show (‖x + h • y‖ + ‖x‖) * (‖x + h • y‖ - ‖x‖) =
        2 * (h * ⟪x, y⟫_ℝ) + h ^ 2 * ‖y‖ ^ 2 by linarith]; field_simp [hh.ne']
    linarith [tendsto_nhds_unique
      ((hden.mul (NormedSpace.tendsto_norm_sub_div_nhdsGT_zero x y)).congr' hev) hlhs]

/-- On a real inner product space, `⟪x, T x⟫_ℝ ≤ logNorm T * ‖x‖ ^ 2`. -/
theorem inner_le_logNorm_mul_norm_sq (T : H →L[ℝ] H) (x : H) :
    ⟪x, T x⟫_ℝ ≤ logNorm T * ‖x‖ ^ 2 := by
  rw [inner_eq_norm_mul_normTangentPos]
  calc ‖x‖ * NormedSpace.normTangentPos x (T x)
    _ ≤ ‖x‖ * (logNorm T * ‖x‖) :=
        mul_le_mul_of_nonneg_left (normTangentPos_apply_le_logNorm_mul_norm T x) (norm_nonneg x)
    _ = logNorm T * ‖x‖ ^ 2 := by ring

/-- **Real numerical-range characterization**: on a nontrivial real inner product space `H`,
`logNorm T` equals the supremum of `⟪x, T x⟫_ℝ` over `Metric.sphere 0 1`. -/
theorem logNorm_eq_sSup_inner_sphere [Nontrivial H] (T : H →L[ℝ] H) :
    logNorm T = sSup ((fun x : H ↦ ⟪x, T x⟫_ℝ) '' Metric.sphere 0 1) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let u₀ : H := ‖v‖⁻¹ • v
  have hu₀ : u₀ ∈ Metric.sphere (0 : H) 1 := by
    simp [u₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hu₀1 : ‖u₀‖ = 1 := by simpa using hu₀
  have hbdd : BddAbove ((fun x : H ↦ ⟪x, T x⟫_ℝ) '' Metric.sphere 0 1) :=
    ⟨‖T‖, by rintro _ ⟨x, hx, rfl⟩; have hx1 : ‖x‖ = 1 := by simpa using hx
             exact (real_inner_le_norm x (T x)).trans (by simpa [hx1] using T.le_opNorm x)⟩
  set σ := sSup ((fun x : H ↦ ⟪x, T x⟫_ℝ) '' Metric.sphere 0 1)
  refine le_antisymm ?_ (csSup_le ⟨_, u₀, hu₀, rfl⟩ fun _ ⟨x, hx, hrx⟩ ↦ by
    subst hrx; simpa [show ‖x‖ = 1 by simpa using hx] using inner_le_logNorm_mul_norm_sq T x)
  have hquad : ∀ y : H, ⟪y, T y⟫_ℝ ≤ σ * ‖y‖ ^ 2 := fun y ↦ by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hw_le : ⟪‖y‖⁻¹ • y, T (‖y‖⁻¹ • y)⟫_ℝ ≤ σ :=
        le_csSup hbdd ⟨_, by simp [norm_smul, inv_mul_cancel₀ hy_pos.ne'], rfl⟩
      rw [map_smul, real_inner_smul_left, real_inner_smul_right] at hw_le
      have hmul := mul_le_mul_of_nonneg_left hw_le (sq_nonneg ‖y‖)
      have hcan : ‖y‖ ^ 2 * (‖y‖⁻¹ * (‖y‖⁻¹ * ⟪y, T y⟫_ℝ)) = ⟪y, T y⟫_ℝ := by
        field_simp [hy_pos.ne']
      linarith
  have hderiv : HasDerivAt (fun h : ℝ ↦ Real.sqrt (1 + (2 * σ) * h + ‖T‖ ^ 2 * h ^ 2)) σ 0 :=
    ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).const_mul (2 * σ))).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖T‖ ^ 2))).sqrt (by norm_num)).congr_deriv
        (by simp [Real.sqrt_one])
  have hlim_rhs : Tendsto (fun h : ℝ ↦ (Real.sqrt (1 + (2 * σ) * h + ‖T‖ ^ 2 * h ^ 2) - 1) / h)
      (𝓝[>] 0) (𝓝 σ) :=
    ((hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left
      (nhdsWithin_mono 0 fun _ hh ↦ ne_of_gt hh)).congr
      fun _ ↦ by simp [smul_eq_mul, div_eq_inv_mul]
  refine le_of_tendsto_of_tendsto (tendsto_div_norm_one_add_smul_sub_one_nhdsGT T) hlim_rhs ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hrad_nn : 0 ≤ 1 + (2 * σ) * h + ‖T‖ ^ 2 * h ^ 2 := by
    have hsq := norm_add_sq_real u₀ (h • T u₀)
    rw [hu₀1, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hh.le, mul_pow] at hsq
    have hq := hquad u₀; rw [hu₀1, one_pow, mul_one] at hq
    have hTn := pow_le_pow_left₀ (norm_nonneg _) (by simpa [hu₀1] using T.le_opNorm u₀) 2
    nlinarith [sq_nonneg ‖u₀ + h • T u₀‖]
  have hop_le : ‖(1 : H →L[ℝ] H) + h • T‖ ≤ Real.sqrt (1 + (2 * σ) * h + ‖T‖ ^ 2 * h ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun y ↦ ?_
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg y), ← Real.sqrt_mul hrad_nn]
    refine Real.sqrt_le_sqrt ?_
    rw [show ((1 : H →L[ℝ] H) + h • T) y = y + h • T y by simp, norm_add_sq_real,
      real_inner_smul_right, norm_smul, Real.norm_of_nonneg hh.le]
    have hTy : ‖T y‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖y‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm y) 2
    nlinarith [hquad y]
  exact div_le_div_of_nonneg_right (sub_le_sub_right hop_le 1) hh.le

/-- **Skew-symmetric logarithmic norm vanishing**: if `∀ x, ⟪x, T x⟫_ℝ = 0`, then `logNorm T = 0`.
-/
theorem logNorm_eq_zero_of_forall_inner_eq_zero [Nontrivial H] {T : H →L[ℝ] H}
    (hT : ∀ x : H, ⟪x, T x⟫_ℝ = 0) : logNorm T = 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hu₀ : (‖v‖⁻¹ • v) ∈ Metric.sphere (0 : H) 1 := by
    simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have himg : ((fun x : H ↦ ⟪x, T x⟫_ℝ) '' Metric.sphere 0 1) = {0} := by
    ext r; simp only [Set.mem_image, Set.mem_singleton_iff, hT]
    exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨‖v‖⁻¹ • v, hu₀, hr.symm⟩⟩
  rw [logNorm_eq_sSup_inner_sphere, himg, csSup_singleton]
end InnerProduct

section BochnerJensen

/-- Integrability of `ω ↦ (M ω).logNorm` for any integrable operator-valued family `M`. -/
theorem integrable_logNorm_comp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Ω → E →L[ℝ] E} (hM : Integrable M μ) :
    Integrable (fun ω ↦ (M ω).logNorm) μ :=
  hM.norm.mono' (continuous_logNorm.comp_aestronglyMeasurable hM.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_logNorm_le_norm (M ω))

/-- **Bochner-integral Jensen inequality for `ContinuousLinearMap.logNorm`** on a probability
space: `(∫ ω, M ω ∂μ).logNorm ≤ ∫ ω, (M ω).logNorm ∂μ`. -/
theorem logNorm_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {M : Ω → E →L[ℝ] E} (hM : Integrable M μ) :
    (∫ ω, M ω ∂μ).logNorm ≤ ∫ ω, (M ω).logNorm ∂μ :=
  convexOn_logNorm.map_integral_le continuous_logNorm.continuousOn isClosed_univ
    (Eventually.of_forall fun _ ↦ Set.mem_univ _) hM (integrable_logNorm_comp hM)

/-- Interval integrability of `ξ ↦ (M ξ).logNorm` for any interval-integrable operator family `M`.
-/
theorem intervalIntegrable_logNorm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : ℝ → E →L[ℝ] E} {μ : Measure ℝ} {a b : ℝ} (hM : IntervalIntegrable M μ a b) :
    IntervalIntegrable (fun ξ ↦ (M ξ).logNorm) μ a b :=
  ⟨integrable_logNorm_comp hM.1, integrable_logNorm_comp hM.2⟩

/-- **Interval-integral Jensen inequality on `[0, 1]`** for `ContinuousLinearMap.logNorm`:
`(∫ ξ in (0 : ℝ)..1, M ξ).logNorm ≤ ∫ ξ in (0 : ℝ)..1, (M ξ).logNorm`. -/
theorem logNorm_intervalIntegral_zero_one_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {M : ℝ → E →L[ℝ] E}
    (hM : IntervalIntegrable M volume 0 1) :
    (∫ ξ in (0 : ℝ)..1, M ξ).logNorm ≤ ∫ ξ in (0 : ℝ)..1, (M ξ).logNorm := by
  have : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  have hMint : Integrable M (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hM
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  exact logNorm_integral_le hMint

end BochnerJensen
end ContinuousLinearMap

/-! ### Induced matrix $p$-norms and matrix logarithmic norms -/

namespace Matrix
section LpCLM
variable {n : Type*} [Fintype n] [DecidableEq n] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The continuous real-linear endomorphism on `WithLp p (n → ℝ)` induced by `A : Matrix n n ℝ`. -/
noncomputable def toLpCLM (A : Matrix n n ℝ) : WithLp p (n → ℝ) →L[ℝ] WithLp p (n → ℝ) :=
  (Matrix.toLpLin p p A).toContinuousLinearMap

/-- Definitional unfolding of `Matrix.toLpCLM`. -/
theorem toLpCLM_def (A : Matrix n n ℝ) :
    toLpCLM p A = (Matrix.toLpLin p p A).toContinuousLinearMap := by rfl

@[simp, grind =] theorem toLpCLM_apply (A : Matrix n n ℝ) (x : WithLp p (n → ℝ)) :
    toLpCLM p A x = WithLp.toLp p (A *ᵥ WithLp.ofLp x) := by rfl

@[simp, grind =] theorem toLpCLM_zero : toLpCLM p (0 : Matrix n n ℝ) = 0 := by
  ext x i; simp [toLpCLM_apply]

@[simp, grind =] theorem toLpCLM_one : toLpCLM p (1 : Matrix n n ℝ) = 1 := by
  ext x i; simp [toLpCLM_apply]

@[simp, grind =] theorem toLpCLM_add (A B : Matrix n n ℝ) :
    toLpCLM p (A + B) = toLpCLM p A + toLpCLM p B := by ext x i; simp [toLpCLM_apply, add_mulVec]

@[simp, grind =] theorem toLpCLM_neg (A : Matrix n n ℝ) : toLpCLM p (-A) = -toLpCLM p A := by
  ext x i; simp [toLpCLM_apply, neg_mulVec]

@[simp, grind =] theorem toLpCLM_sub (A B : Matrix n n ℝ) :
    toLpCLM p (A - B) = toLpCLM p A - toLpCLM p B := by ext x i; simp [toLpCLM_apply, sub_mulVec]

@[simp, grind =] theorem toLpCLM_smul (c : ℝ) (A : Matrix n n ℝ) :
    toLpCLM p (c • A) = c • toLpCLM p A := by ext x i; simp [toLpCLM_apply, smul_mulVec]

@[simp, grind =] theorem toLpCLM_mul (A B : Matrix n n ℝ) :
    toLpCLM p (A * B) = toLpCLM p A ∘L toLpCLM p B := by
  ext x i; simp [toLpCLM_apply, mulVec_mulVec]

/-- Continuity of `A ↦ Matrix.toLpCLM p A`. -/
theorem continuous_toLpCLM :
    Continuous (toLpCLM p : Matrix n n ℝ → WithLp p (n → ℝ) →L[ℝ] WithLp p (n → ℝ)) :=
  LinearMap.continuous_of_finiteDimensional
    { toFun := toLpCLM p, map_add' := toLpCLM_add p, map_smul' := toLpCLM_smul p }

/-- At `p = 2`, `‖toLpCLM 2 A‖` coincides with `‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖`. -/
theorem norm_toLpCLM_two (A : Matrix n n ℝ) :
    ‖toLpCLM 2 A‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := by congr 1

/-- The **matrix $p$-logarithmic norm** (matrix measure) of `A : Matrix n n ℝ`. -/
noncomputable def lpLogNorm (A : Matrix n n ℝ) : ℝ := (toLpCLM p A).logNorm

/-- Definitional unfolding of `Matrix.lpLogNorm`. -/
theorem lpLogNorm_def (A : Matrix n n ℝ) : lpLogNorm p A = (toLpCLM p A).logNorm := by rfl

@[simp, grind =] theorem lpLogNorm_zero : lpLogNorm p (0 : Matrix n n ℝ) = 0 := by
  rw [lpLogNorm_def, toLpCLM_zero, ContinuousLinearMap.logNorm_zero]

@[simp, grind =] theorem lpLogNorm_one [Nonempty n] : lpLogNorm p (1 : Matrix n n ℝ) = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have : Nontrivial (WithLp p (n → ℝ)) := ⟨0, WithLp.toLp p (fun _ ↦ 1), fun h ↦
    zero_ne_one (congrArg (fun x : WithLp p (n → ℝ) ↦ x.ofLp i₀) h)⟩
  rw [lpLogNorm_def, toLpCLM_one, ContinuousLinearMap.logNorm_one]

/-- Subadditivity of `Matrix.lpLogNorm`. -/
theorem lpLogNorm_add_le (A B : Matrix n n ℝ) :
    lpLogNorm p (A + B) ≤ lpLogNorm p A + lpLogNorm p B := by
  rw [lpLogNorm_def, lpLogNorm_def, lpLogNorm_def, toLpCLM_add]
  exact ContinuousLinearMap.logNorm_add_le _ _

/-- Positive homogeneity of `Matrix.lpLogNorm`. -/
theorem lpLogNorm_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (A : Matrix n n ℝ) :
    lpLogNorm p (c • A) = c * lpLogNorm p A := by
  rw [lpLogNorm_def, lpLogNorm_def, toLpCLM_smul]
  exact ContinuousLinearMap.logNorm_smul_of_nonneg hc _

/-- `|lpLogNorm p A| ≤ ‖toLpCLM p A‖`. -/
theorem abs_lpLogNorm_le_norm (A : Matrix n n ℝ) : |lpLogNorm p A| ≤ ‖toLpCLM p A‖ :=
  ContinuousLinearMap.abs_logNorm_le_norm (toLpCLM p A)

/-- `|lpLogNorm p A - lpLogNorm p B| ≤ ‖toLpCLM p (A - B)‖`. -/
theorem abs_lpLogNorm_sub_le (A B : Matrix n n ℝ) :
    |lpLogNorm p A - lpLogNorm p B| ≤ ‖toLpCLM p (A - B)‖ := by
  rw [lpLogNorm_def, lpLogNorm_def, toLpCLM_sub]
  exact ContinuousLinearMap.abs_logNorm_sub_logNorm_le _ _

/-- Continuity of `A ↦ Matrix.lpLogNorm p A`. -/
theorem continuous_lpLogNorm : Continuous (lpLogNorm p : Matrix n n ℝ → ℝ) :=
  ContinuousLinearMap.continuous_logNorm.comp (continuous_toLpCLM p)

/-- Lower dual bound `-lpLogNorm p (-A) ≤ lpLogNorm p A`. -/
theorem neg_lpLogNorm_neg_le (A : Matrix n n ℝ) : -lpLogNorm p (-A) ≤ lpLogNorm p A := by
  rw [lpLogNorm_def, lpLogNorm_def, toLpCLM_neg]
  exact ContinuousLinearMap.neg_logNorm_neg_le_logNorm _

/-- **Induced `ℓ^p` operator norm of a diagonal matrix**: `‖toLpCLM p (diagonal d)‖ = max_i |d i|`.
-/
theorem norm_toLpCLM_diagonal [Nonempty n] (d : n → ℝ) :
    ‖toLpCLM p (Matrix.diagonal d)‖ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |d i|) := by
  set M := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |d i|)
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hM_nn : 0 ≤ M :=
    (abs_nonneg (d i₀)).trans (Finset.le_sup' (fun i ↦ |d i|) (Finset.mem_univ i₀))
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ hM_nn fun x ↦ ?_) ?_
  · rcases p.dichotomy with rfl | hp1
    · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]; refine ciSup_le fun i ↦ ?_
      calc ‖(toLpCLM ∞ (Matrix.diagonal d) x).ofLp i‖
        _ = |d i| * ‖x.ofLp i‖ := by simp [toLpCLM_apply, mulVec_diagonal]
        _ ≤ M * ⨆ j, ‖x.ofLp j‖ := mul_le_mul (Finset.le_sup' (fun j ↦ |d j|) (Finset.mem_univ i))
            (le_ciSup (Finite.bddAbove_range (fun j : n ↦ ‖x.ofLp j‖)) i) (norm_nonneg _) hM_nn
    · have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1
      rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
      have hM_eq : M * (∑ i, ‖x.ofLp i‖ ^ p.toReal) ^ (1 / p.toReal) =
          (∑ i, (M * ‖x.ofLp i‖) ^ p.toReal) ^ (1 / p.toReal) := by
        conv_lhs => rw [show M = (M ^ p.toReal) ^ (1 / p.toReal) by
          rw [← Real.rpow_mul hM_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one]]
        rw [← Real.mul_rpow (Real.rpow_nonneg hM_nn _)
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _), Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ (Real.mul_rpow hM_nn (norm_nonneg _)).symm
      rw [hM_eq]
      refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) ?_ hp_pos.le) (by positivity)
      calc ‖(toLpCLM p (Matrix.diagonal d) x).ofLp i‖
        _ = |d i| * ‖x.ofLp i‖ := by simp [toLpCLM_apply, mulVec_diagonal]
        _ ≤ M * ‖x.ofLp i‖ := mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun j ↦ |d j|) (Finset.mem_univ i)) (norm_nonneg _)
  · obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ |d i|)
    let e : WithLp p (n → ℝ) := PiLp.single p i_max 1
    have happ : toLpCLM p (Matrix.diagonal d) e = PiLp.single p i_max (d i_max) := by
      ext j; simp [e, toLpCLM_apply]
    have hle := (toLpCLM p (Matrix.diagonal d)).le_opNorm e
    rwa [happ, PiLp.norm_single, Real.norm_eq_abs, show ‖e‖ = 1 by simp [e], mul_one, ← hi_max]
      at hle

/-- **Matrix `p`-logarithmic norm of a diagonal matrix**: `lpLogNorm p (diagonal d) = max_i d i`. -/
theorem lpLogNorm_diagonal [Nonempty n] (d : n → ℝ) :
    lpLogNorm p (Matrix.diagonal d) = Finset.univ.sup' Finset.univ_nonempty d := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have : Nontrivial (WithLp p (n → ℝ)) := ⟨0, WithLp.toLp p (fun _ ↦ 1), fun h ↦
    zero_ne_one (congrArg (fun x : WithLp p (n → ℝ) ↦ x.ofLp i₀) h)⟩
  set m₁ := Finset.univ.sup' Finset.univ_nonempty d
  set B := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |d i|)
  have hB1_pos : 0 < B + 1 := by
    linarith [(abs_nonneg (d i₀)).trans (Finset.le_sup' (fun i ↦ |d i|) (Finset.mem_univ i₀))]
  have hev : (fun h : ℝ ↦ (‖(1 : WithLp p (n → ℝ) →L[ℝ] WithLp p (n → ℝ)) +
      h • toLpCLM p (Matrix.diagonal d)‖ - 1) / h) =ᶠ[𝓝[>] 0] fun _ ↦ m₁ := by
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hB1_pos)] with h ⟨hh_pos, hh_lt⟩
    have hhB : h * B < 1 := by
      have hm := mul_lt_mul_of_pos_right hh_lt hB1_pos
      rw [inv_mul_cancel₀ hB1_pos.ne'] at hm; nlinarith
    have hdiag_eq : (1 : WithLp p (n → ℝ) →L[ℝ] WithLp p (n → ℝ)) +
        h • toLpCLM p (Matrix.diagonal d) = toLpCLM p (Matrix.diagonal (fun i ↦ 1 + h * d i)) := by
      rw [← toLpCLM_one p, ← toLpCLM_smul, ← toLpCLM_add]
      congr 1; ext i j; by_cases hij : i = j <;> simp [hij, Matrix.diagonal]
    have h1pos : ∀ i : n, 0 ≤ 1 + h * d i := fun i ↦ by
      have := neg_le_of_abs_le (Finset.le_sup' (fun j ↦ |d j|) (Finset.mem_univ i)); nlinarith
    have hsup_eq :
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |1 + h * d i|) = 1 + h * m₁ := by
      obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
      have hm₁_eq : m₁ = d i_max := hi_max
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by
        rw [abs_of_nonneg (h1pos i)]; nlinarith [Finset.le_sup' d (Finset.mem_univ i)]) ?_
      calc 1 + h * m₁ = |1 + h * d i_max| := by rw [hm₁_eq, abs_of_nonneg (h1pos i_max)]
        _ ≤ _ := Finset.le_sup' (fun i ↦ |1 + h * d i|) (Finset.mem_univ i_max)
    rw [hdiag_eq, norm_toLpCLM_diagonal, hsup_eq]; field_simp [hh_pos.ne']; ring
  exact tendsto_nhds_unique (ContinuousLinearMap.tendsto_div_norm_one_add_smul_sub_one_nhdsGT _)
    ((tendsto_const_nhds (x := m₁)).congr' hev.symm)

/-- **Matrix `p`-logarithmic norm of a negated diagonal matrix**: `max_i (-d i)`. -/
theorem lpLogNorm_neg_diagonal [Nonempty n] (d : n → ℝ) :
    lpLogNorm p (-Matrix.diagonal d) = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -d i) := by
  rw [show -Matrix.diagonal d = Matrix.diagonal (fun i ↦ -d i) by
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.diagonal], lpLogNorm_diagonal]
end LpCLM

private lemma nontrivial_withLp {n : Type*} [Nonempty n] (p : ℝ≥0∞) :
    Nontrivial (WithLp p (n → ℝ)) := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  exact ⟨0, WithLp.toLp p (fun _ ↦ 1), fun h ↦
    zero_ne_one (congrArg (fun x : WithLp p (n → ℝ) ↦ x.ofLp i₀) h)⟩

/-- For any real square matrix `A`, the symmetrized matrix `A + Aᵀ` is Hermitian (symmetric). -/
theorem isHermitian_add_transpose {n : Type*} (A : Matrix n n ℝ) : (A + Aᵀ).IsHermitian := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_add_transpose_self A

section SpectralAndRowSum
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Euclidean matrix logarithmic norm spectral formula**: on a nonempty finite index type,
`lpLogNorm 2 A = (1 / 2) * (isHermitian_add_transpose A).maxEigenvalue`. -/
theorem lpLogNorm_two_eq_half_maxEigenvalue [Nonempty n] (A : Matrix n n ℝ) :
    lpLogNorm 2 A = (1 / 2 : ℝ) * (isHermitian_add_transpose A).maxEigenvalue := by
  have : Nontrivial (EuclideanSpace ℝ n) := nontrivial_withLp 2
  set hH := isHermitian_add_transpose A
  have hquad : ∀ x : EuclideanSpace ℝ n,
      ⟪x, toLpCLM 2 A x⟫_ℝ = (1 / 2 : ℝ) * ⟪x, (A + Aᵀ).toEuclideanLin x⟫_ℝ := fun x ↦ by
    have hT : ⟪x, Aᵀ.toEuclideanLin x⟫_ℝ = ⟪x, A.toEuclideanLin x⟫_ℝ := by
      rw [← conjTranspose_eq_transpose_of_trivial A, toEuclideanLin_conjTranspose_eq_adjoint,
        LinearMap.adjoint_inner_right, real_inner_comm]
    have hadd : (A + Aᵀ).toEuclideanLin x = A.toEuclideanLin x + Aᵀ.toEuclideanLin x := by
      simp [map_add]
    rw [hadd, inner_add_right, hT]
    change ⟪x, A.toEuclideanLin x⟫_ℝ = _
    ring
  obtain ⟨j, hj⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
  let u : EuclideanSpace ℝ n := hH.eigenvectorBasis j
  have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ n) 1 :=
    mem_sphere_zero_iff_norm.mpr (hH.eigenvectorBasis.norm_eq_one j)
  have hAu : (A + Aᵀ).toEuclideanLin u = hH.maxEigenvalue • u := by
    have hv := hH.mulVec_eigenvectorBasis j
    rw [hj] at hv
    exact congrArg (WithLp.toLp 2) hv
  have hu_val : ⟪u, toLpCLM 2 A u⟫_ℝ = (1 / 2 : ℝ) * hH.maxEigenvalue := by
    rw [hquad u, hAu, real_inner_smul_right, inner_self_eq_norm_sq_to_K,
      hH.eigenvectorBasis.norm_eq_one j]
    simp
  have h_upper : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ n) 1,
      ⟪x, toLpCLM 2 A x⟫_ℝ ≤ (1 / 2 : ℝ) * hH.maxEigenvalue := fun x hx ↦ by
    have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    rw [hquad x]
    have hray := hH.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq x
    rw [← hH.maxEigenvalue_def, hx1, one_pow, mul_one] at hray
    linarith
  have hbdd : BddAbove ((fun x : EuclideanSpace ℝ n ↦ ⟪x, toLpCLM 2 A x⟫_ℝ) ''
      Metric.sphere 0 1) :=
    ⟨(1 / 2 : ℝ) * hH.maxEigenvalue, by rintro _ ⟨x, hx, rfl⟩; exact h_upper x hx⟩
  rw [lpLogNorm_def, ContinuousLinearMap.logNorm_eq_sSup_inner_sphere]
  refine le_antisymm ?_ (le_csSup hbdd ⟨u, hu_mem, hu_val⟩)
  refine csSup_le ⟨_, u, hu_mem, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact h_upper x hx

/-- **$\ell^\infty$ matrix logarithmic norm row-sum formula**: on a nonempty finite index type,
`lpLogNorm ∞ A = sup_i (A i i + ∑_{j ≠ i} |A i j|)`. -/
theorem lpLogNorm_top_eq_sup' [Nonempty n] (A : Matrix n n ℝ) :
    lpLogNorm ∞ A =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ A i i + ∑ j ∈ Finset.univ.erase i, |A i j|) := by
  have : Nontrivial (WithLp ∞ (n → ℝ)) := nontrivial_withLp ∞
  set m := Finset.univ.sup' Finset.univ_nonempty
    (fun i ↦ A i i + ∑ j ∈ Finset.univ.erase i, |A i j|)
  set B := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |A i i|)
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hB1_pos : 0 < B + 1 := by
    linarith [(abs_nonneg (A i₀ i₀)).trans
      (Finset.le_sup' (fun i ↦ |A i i|) (Finset.mem_univ i₀))]
  have hev : (fun h : ℝ ↦ (‖(1 : WithLp ∞ (n → ℝ) →L[ℝ] WithLp ∞ (n → ℝ)) +
      h • toLpCLM ∞ A‖ - 1) / h) =ᶠ[𝓝[>] 0] fun _ ↦ m := by
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hB1_pos)] with h ⟨hh_pos, hh_lt⟩
    have hhB : h * B < 1 := by
      have hm := mul_lt_mul_of_pos_right hh_lt hB1_pos
      rw [inv_mul_cancel₀ hB1_pos.ne'] at hm
      nlinarith
    have hdiag_nn : ∀ i : n, 0 ≤ 1 + h * A i i := fun i ↦ by
      have := neg_le_of_abs_le (Finset.le_sup' (fun j ↦ |A j j|) (Finset.mem_univ i))
      nlinarith
    have hm_ge : -B ≤ m := by
      have h1 : -B ≤ A i₀ i₀ := neg_le_of_abs_le
        (Finset.le_sup' (fun j ↦ |A j j|) (Finset.mem_univ i₀))
      have h2 : 0 ≤ ∑ j ∈ Finset.univ.erase i₀, |A i₀ j| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have h3 := Finset.le_sup'
        (fun i ↦ A i i + ∑ j ∈ Finset.univ.erase i, |A i j|) (Finset.mem_univ i₀)
      linarith
    have h1hm_nn : 0 ≤ 1 + h * m := by nlinarith
    let L : WithLp ∞ (n → ℝ) →L[ℝ] WithLp ∞ (n → ℝ) :=
      (1 : WithLp ∞ (n → ℝ) →L[ℝ] WithLp ∞ (n → ℝ)) + h • toLpCLM ∞ A
    have hL_coord : ∀ (x : WithLp ∞ (n → ℝ)) (i : n), (L x).ofLp i =
        (1 + h * A i i) * x.ofLp i + h * ∑ j ∈ Finset.univ.erase i, A i j * x.ofLp j := by
      intro x i
      simp only [L, add_apply, one_apply_eq_self, smul_apply, toLpCLM_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mulVec, dotProduct]
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ A i j * x.ofLp j) (Finset.mem_univ i)]
      ring
    have hL_norm : ‖L‖ = 1 + h * m := by
      refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ h1hm_nn fun x ↦ ?_) ?_
      · rw [PiLp.norm_eq_ciSup]
        refine ciSup_le fun i ↦ ?_
        rw [Real.norm_eq_abs, hL_coord x i]
        have hxi : |x.ofLp i| ≤ ‖x‖ := PiLp.norm_apply_le x i
        have hsum_abs : |∑ j ∈ Finset.univ.erase i, A i j * x.ofLp j| ≤
            (∑ j ∈ Finset.univ.erase i, |A i j|) * ‖x‖ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (abs_nonneg _)
        have hrow : A i i + ∑ j ∈ Finset.univ.erase i, |A i j| ≤ m :=
          Finset.le_sup' (fun k ↦ A k k + ∑ j ∈ Finset.univ.erase k, |A k j|) (Finset.mem_univ i)
        calc |(1 + h * A i i) * x.ofLp i + h * ∑ j ∈ Finset.univ.erase i, A i j * x.ofLp j|
          _ ≤ |(1 + h * A i i) * x.ofLp i| +
              |h * ∑ j ∈ Finset.univ.erase i, A i j * x.ofLp j| := abs_add_le _ _
          _ = (1 + h * A i i) * |x.ofLp i| +
              h * |∑ j ∈ Finset.univ.erase i, A i j * x.ofLp j| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (hdiag_nn i), abs_of_nonneg hh_pos.le]
          _ ≤ (1 + h * A i i) * ‖x‖ + h * ((∑ j ∈ Finset.univ.erase i, |A i j|) * ‖x‖) := by
              gcongr; exact hdiag_nn i
          _ = (1 + h * (A i i + ∑ j ∈ Finset.univ.erase i, |A i j|)) * ‖x‖ := by ring
          _ ≤ (1 + h * m) * ‖x‖ := by gcongr
      · obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun i ↦ A i i + ∑ j ∈ Finset.univ.erase i, |A i j|)
        let x : WithLp ∞ (n → ℝ) := WithLp.toLp ∞
          (fun j ↦ if j = i_max then (1 : ℝ) else if 0 ≤ A i_max j then 1 else -1)
        have hx_abs : ∀ j : n, |x.ofLp j| = 1 := fun j ↦ by
          dsimp [x]
          split_ifs <;> norm_num
        have hx_norm : ‖x‖ = 1 := by
          rw [PiLp.norm_eq_ciSup]
          refine le_antisymm (ciSup_le fun j ↦ by rw [Real.norm_eq_abs, hx_abs j])
            (le_ciSup_of_le (Finite.bddAbove_range _) i_max
              (by rw [Real.norm_eq_abs, hx_abs i_max]))
        have hLx_val : (L x).ofLp i_max = 1 + h * m := by
          rw [hL_coord x i_max]
          have hxmax : x.ofLp i_max = 1 := by simp [x]
          have hsum_eq : ∑ j ∈ Finset.univ.erase i_max, A i_max j * x.ofLp j =
              ∑ j ∈ Finset.univ.erase i_max, |A i_max j| := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hne : j ≠ i_max := Finset.ne_of_mem_erase hj
            have hxj : x.ofLp j = if 0 ≤ A i_max j then 1 else -1 := by simp [x, hne]
            rw [hxj]
            split_ifs with h0
            · rw [mul_one, abs_of_nonneg h0]
            · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h0)]
          rw [hxmax, mul_one, hsum_eq]
          dsimp only [m]
          rw [hi_max]
          ring
        have h1hm_le : 1 + h * m ≤ ‖L x‖ := by
          calc 1 + h * m = ‖(L x).ofLp i_max‖ := by
                rw [hLx_val, Real.norm_eq_abs, abs_of_nonneg h1hm_nn]
            _ ≤ ‖L x‖ := PiLp.norm_apply_le (L x) i_max
        calc 1 + h * m ≤ ‖L x‖ := h1hm_le
          _ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
          _ = ‖L‖ := by rw [hx_norm, mul_one]
    change (‖L‖ - 1) / h = m
    rw [hL_norm]
    field_simp [hh_pos.ne']
    ring
  rw [lpLogNorm_def]
  exact tendsto_nhds_unique (ContinuousLinearMap.tendsto_div_norm_one_add_smul_sub_one_nhdsGT _)
    ((tendsto_const_nhds (x := m)).congr' hev.symm)

end SpectralAndRowSum
end Matrix

/-! ### Two-sided Coppel--Lozinskii $L^1$-Carathéodory ODE norm estimate -/

namespace ODE

section SeminormedNormDeriv
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Right-hand derivative of the norm** along a curve differentiable on `Ici t`:
if `HasDerivWithinAt z v (Ici t) t` on a real seminormed space, then
`s ↦ ‖z s‖` has right-hand derivative `NormedSpace.normTangentPos (z t) v` on `Ici t` at `t`. -/
theorem hasDerivWithinAt_norm_Ici {z : ℝ → E} {v : E} {t : ℝ}
    (hz : HasDerivWithinAt z v (Ici t) t) :
    HasDerivWithinAt (fun s ↦ ‖z s‖) (NormedSpace.normTangentPos (z t) v) (Ici t) t := by
  refine ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mpr ?_).Ici_of_Ioi
  have hsub : Tendsto (fun s : ℝ ↦ s - t) (𝓝[>] t) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(by simpa using (continuous_sub_right t).tendsto t :
          Tendsto (fun s : ℝ ↦ s - t) (𝓝 t) (𝓝 0)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun s (hs : t < s) ↦ sub_pos.mpr hs⟩
  have hmain : Tendsto (fun s : ℝ ↦ (‖z t + (s - t) • v‖ - ‖z t‖) / (s - t))
      (𝓝[>] t) (𝓝 (NormedSpace.normTangentPos (z t) v)) :=
    (NormedSpace.tendsto_norm_sub_div_nhdsGT_zero (z t) v).comp hsub
  have hlo : (fun s ↦ ‖z s - z t - (s - t) • v‖) =o[𝓝[>] t] fun s ↦ s - t := by
    have h0 := (hasFDerivWithinAt_iff_isLittleO.mp hz).norm_left
    simpa only [ContinuousLinearMap.toSpanSingleton_apply] using
      h0.mono (nhdsWithin_mono t Ioi_subset_Ici_self)
  have hrem : Tendsto (fun s : ℝ ↦ (‖z s‖ - ‖z t + (s - t) • v‖) / (s - t)) (𝓝[>] t) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlo.tendsto_div_nhds_zero)
    filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
    have hst : 0 < s - t := sub_pos.mpr hs
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hst]
    refine div_le_div_of_nonneg_right ?_ hst.le
    simpa only [sub_add_eq_sub_sub] using abs_norm_sub_norm_le (z s) (z t + (s - t) • v)
  refine ((hmain.add hrem).congr' ?_).trans (by rw [add_zero])
  filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
  have hst : s - t ≠ 0 := (sub_pos.mpr hs).ne'
  simp only [slope, vsub_eq_sub, smul_eq_mul]
  field_simp [hst]
  ring

end SeminormedNormDeriv

section CoppelLozinskii
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two-sided directional-tangent bounds on the derivative of the norm `s ↦ ‖z s‖` along a
differentiable curve `z : ℝ → E`: if `HasDerivAt z v t` and `s ↦ ‖z s‖` is differentiable at `t`,
then `NormedSpace.normTangentNeg (z t) v ≤ deriv (fun s ↦ ‖z s‖) t` and
`deriv (fun s ↦ ‖z s‖) t ≤ NormedSpace.normTangentPos (z t) v`. -/
theorem deriv_norm_comp_bounds {z : ℝ → E} {v : E} {t : ℝ}
    (hz : HasDerivAt z v t) (hn : DifferentiableAt ℝ (fun s ↦ ‖z s‖) t) :
    NormedSpace.normTangentNeg (z t) v ≤ deriv (fun s ↦ ‖z s‖) t ∧
      deriv (fun s ↦ ‖z s‖) t ≤ NormedSpace.normTangentPos (z t) v := by
  have hrem : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (z (t + h) - z t) - v‖) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (by
      simpa using (hasDerivAt_iff_tendsto_slope_zero.mp hz).sub (tendsto_const_nhds (x := v)))
  have hslope_n : Tendsto (fun h : ℝ ↦ (‖z (t + h)‖ - ‖z t‖) / h) (𝓝[≠] 0)
      (𝓝 (deriv (fun s ↦ ‖z s‖) t)) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hn.hasDerivAt
  have hdiff_ne : Tendsto (fun h : ℝ ↦
      (‖z (t + h)‖ - ‖z t‖) / h - (‖z t + h • v‖ - ‖z t‖) / h) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (eventually_nhdsWithin_of_forall fun h (hh : h ≠ 0) ↦ by
          have hsm : h • (h⁻¹ • (z (t + h) - z t) - v) = z (t + h) - (z t + h • v) := by
            rw [smul_sub, smul_smul, mul_inv_cancel₀ hh, one_smul]; abel
          rw [show (‖z (t + h)‖ - ‖z t‖) / h - (‖z t + h • v‖ - ‖z t‖) / h =
            (‖z (t + h)‖ - ‖z t + h • v‖) / h by ring, Real.norm_eq_abs, abs_div,
            div_le_iff₀ (abs_pos.mpr hh)]
          calc |‖z (t + h)‖ - ‖z t + h • v‖|
            _ ≤ ‖z (t + h) - (z t + h • v)‖ := abs_norm_sub_norm_le _ _
            _ = ‖h • (h⁻¹ • (z (t + h) - z t) - v)‖ := by rw [← hsm]
            _ = ‖h⁻¹ • (z (t + h) - z t) - v‖ * |h| := by
                rw [norm_smul, Real.norm_eq_abs, mul_comm]) hrem
  have hlim := fun {s : Set ℝ} (hs : s ⊆ {0}ᶜ) ↦ hdiff_ne.mono_left (nhdsWithin_mono 0 hs)
  have hgt := (NormedSpace.tendsto_norm_sub_div_nhdsGT_zero (z t) v).add (hlim fun _ ↦ ne_of_gt)
  have hlt := (NormedSpace.tendsto_norm_sub_div_nhdsLT_zero (z t) v).add (hlim fun _ ↦ ne_of_lt)
  simp only [add_zero] at hgt hlt
  exact ⟨(tendsto_nhds_unique (hslope_n.mono_left (nhdsWithin_mono 0 fun _ ↦ ne_of_lt))
      (hlt.congr fun _ ↦ by ring)).symm.le,
    (tendsto_nhds_unique (hslope_n.mono_left (nhdsWithin_mono 0 fun _ ↦ ne_of_gt))
      (hgt.congr fun _ ↦ by ring)).le⟩

/-- Integrability of `t ↦ (A t).logNorm` on `[a, b]` for `A ∈ L¹([a, b], E →L[ℝ] E)`. -/
theorem integrableOn_logNorm {A : ℝ → E →L[ℝ] E} {a b : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b)) :
    IntegrableOn (fun t ↦ (A t).logNorm) (Icc a b) :=
  hAnorm.mono' (ContinuousLinearMap.continuous_logNorm.comp_aestronglyMeasurable hA)
    (Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs]; exact ContinuousLinearMap.abs_logNorm_le_norm (A t))

/-- Integrability of `t ↦ (-A t).logNorm` on `[a, b]` for `A ∈ L¹([a, b], E →L[ℝ] E)`. -/
theorem integrableOn_neg_logNorm {A : ℝ → E →L[ℝ] E} {a b : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b)) :
    IntegrableOn (fun t ↦ (-A t).logNorm) (Icc a b) :=
  integrableOn_logNorm hA.neg (by simpa only [norm_neg] using hAnorm)

private lemma mul_exp_le_of_ae_deriv_le {v q : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hv_ac : AbsolutelyContinuousOnInterval v a b) (hq : IntervalIntegrable q volume a b)
    (hd : ∀ᵐ s ∂volume.restrict (Icc a b), DifferentiableAt ℝ v s → deriv v s + q s * v s ≤ 0)
    {t : ℝ} (ht : t ∈ Icc a b) : v t * Real.exp (∫ s in a..t, q s) ≤ v a := by
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2
  let K : ℝ → ℝ := fun r ↦ ∫ τ in a..r, q τ
  let Φ : ℝ → ℝ := fun r ↦ v r * Real.exp (K r)
  have hv_t : AbsolutelyContinuousOnInterval v a t := hv_ac.mono hsub
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ a t := hv_t.mul
    (((hq.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).comp_of_contDiffAt
      fun _ _ ↦ Real.contDiff_exp.contDiffAt).mono hsub)
  have hd_np : ∀ᵐ s ∂volume.restrict (Icc a t), deriv Φ s ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hd, hv_t.ae_differentiableAt,
      hq.ae_hasDerivAt_integral] with s hsd hsv hsK hst
    have hsb : s ∈ Icc a b := ⟨hst.1, hst.2.trans ht.2⟩
    have hsv_d : DifferentiableAt ℝ v s := hsv (uIcc_of_le ht.1 ▸ hst)
    have hdΦ : HasDerivAt Φ ((deriv v s + q s * v s) * Real.exp (K s)) s :=
      (hsv_d.hasDerivAt.mul (hsK (uIcc_of_le hab ▸ hsb) a left_mem_uIcc).exp).congr_deriv (by ring)
    rw [hdΦ.deriv]; exact mul_nonpos_of_nonpos_of_nonneg (hsd hsb hsv_d) (Real.exp_nonneg _)
  have hint_le : Φ t - Φ a ≤ 0 := by
    rw [← hΦ_ac.integral_deriv_eq_sub, ← intervalIntegral.integral_zero (a := a) (b := t)]
    exact intervalIntegral.integral_mono_ae_restrict ht.1 hΦ_ac.intervalIntegrable_deriv
      intervalIntegrable_const hd_np
  linarith [show Φ a = v a by simp [Φ, K]]

/-- **Upper Coppel--Lozinskii $L^1$-Carathéodory ODE norm estimate.** -/
theorem norm_le_mul_exp_integral_logNorm {A : ℝ → E →L[ℝ] E} {z : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b))
    (hz_ac : AbsolutelyContinuousOnInterval z a b)
    (hz_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt z (A t (z t)) t) :
    ∀ t ∈ Icc a b, ‖z t‖ ≤ ‖z a‖ * Real.exp (∫ s in a..t, (A s).logNorm) := by
  intro t ht
  have hk :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (integrableOn_logNorm hA hAnorm)
  have h1 := mul_exp_le_of_ae_deriv_le (v := fun r ↦ ‖z r‖) (q := fun s ↦ -(A s).logNorm) hab
    (lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hz_ac) hk.neg
    (hz_deriv.mono fun s hsz hsu ↦ by
      linarith [(deriv_norm_comp_bounds hsz hsu).2.trans
        (ContinuousLinearMap.normTangentPos_apply_le_logNorm_mul_norm (A s) (z s))]) ht
  rw [intervalIntegral.integral_neg] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (∫ s in a..t, (A s).logNorm))
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h2

/-- **Lower Coppel--Lozinskii $L^1$-Carathéodory ODE norm estimate.** -/
theorem mul_exp_neg_integral_logNorm_le_norm {A : ℝ → E →L[ℝ] E} {z : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b))
    (hz_ac : AbsolutelyContinuousOnInterval z a b)
    (hz_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt z (A t (z t)) t) :
    ∀ t ∈ Icc a b, ‖z a‖ * Real.exp (-∫ s in a..t, (-A s).logNorm) ≤ ‖z t‖ := by
  intro t ht
  have hk :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (integrableOn_neg_logNorm hA hAnorm)
  have h1 := mul_exp_le_of_ae_deriv_le (v := fun r ↦ -‖z r‖) (q := fun s ↦ (-A s).logNorm) hab
    (lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hz_ac).neg hk
    (hz_deriv.mono fun s hsz hsu ↦ by
      have hdu : DifferentiableAt ℝ (fun r ↦ ‖z r‖) s := by simpa using hsu.neg
      have hdn : deriv (fun r ↦ -‖z r‖) s = -deriv (fun r ↦ ‖z r‖) s := deriv.neg
      linarith [(ContinuousLinearMap.neg_logNorm_neg_mul_norm_le_normTangentNeg_apply
        (A s) (z s)).trans (deriv_norm_comp_bounds hsz hdu).1]) ht
  have h1' : ‖z a‖ ≤ ‖z t‖ * Real.exp (∫ s in a..t, (-A s).logNorm) := by linarith
  have h2 := mul_le_mul_of_nonneg_right h1' (Real.exp_nonneg (-∫ s in a..t, (-A s).logNorm))
  rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2

/-- **Two-sided Coppel--Lozinskii $L^1$-Carathéodory ODE norm estimate on `[a, b]`.** -/
theorem norm_le_and_ge_exp_integral_logNorm {A : ℝ → E →L[ℝ] E} {z : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b))
    (hz_ac : AbsolutelyContinuousOnInterval z a b)
    (hz_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt z (A t (z t)) t) :
    ∀ t ∈ Icc a b,
      ‖z a‖ * Real.exp (-∫ s in a..t, (-A s).logNorm) ≤ ‖z t‖ ∧
        ‖z t‖ ≤ ‖z a‖ * Real.exp (∫ s in a..t, (A s).logNorm) := fun t ht ↦
  ⟨mul_exp_neg_integral_logNorm_le_norm hab hA hAnorm hz_ac hz_deriv t ht,
    norm_le_mul_exp_integral_logNorm hab hA hAnorm hz_ac hz_deriv t ht⟩

/-- **Forward nonvanishing**: if `z a ≠ 0`, then `z t ≠ 0` on `[a, b]`. -/
theorem ne_zero_of_ae_hasDerivAt_linear {A : ℝ → E →L[ℝ] E} {z : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b))
    (hz_ac : AbsolutelyContinuousOnInterval z a b)
    (hz_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt z (A t (z t)) t) (hza : z a ≠ 0) :
    ∀ t ∈ Icc a b, z t ≠ 0 := fun t ht ↦
  norm_pos_iff.mp <| (mul_pos (norm_pos_iff.mpr hza) (Real.exp_pos _)).trans_le
    (mul_exp_neg_integral_logNorm_le_norm hab hA hAnorm hz_ac hz_deriv t ht)

/-- **Half-open `[a, T)` Coppel--Lozinskii $L^1$-Carathéodory ODE norm estimate.** -/
theorem norm_le_and_ge_exp_integral_logNorm_Ico {A : ℝ → E →L[ℝ] E} {z : ℝ → E} {a T : ℝ}
    (hA : ∀ b ∈ Ico a T, AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : ∀ b ∈ Ico a T, IntegrableOn (fun t ↦ ‖A t‖) (Icc a b))
    (hz_ac : ∀ b ∈ Ico a T, AbsolutelyContinuousOnInterval z a b)
    (hz_deriv : ∀ b ∈ Ico a T, ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt z (A t (z t)) t) :
    ∀ t ∈ Ico a T,
      ‖z a‖ * Real.exp (-∫ s in a..t, (-A s).logNorm) ≤ ‖z t‖ ∧
        ‖z t‖ ≤ ‖z a‖ * Real.exp (∫ s in a..t, (A s).logNorm) := fun t ht ↦
  norm_le_and_ge_exp_integral_logNorm ht.1 (hA t ht) (hAnorm t ht) (hz_ac t ht)
    (hz_deriv t ht) t ⟨ht.1, le_rfl⟩
end CoppelLozinskii

/-! ### Two-time $L^1$-Carathéodory linear propagator (evolution operator) -/

section LinearPropagator

private lemma isCaratheodoryLipschitzOn_compL {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E →L[ℝ] E} {a b : ℝ} (hab : a ≤ b)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b)) :
    IsCaratheodoryLipschitzOn (fun t (U : E →L[ℝ] E) ↦ A t ∘L U) a b (fun t ↦ ‖A t‖) :=
  ⟨hab, hAnorm, Eventually.of_forall fun _ ↦ norm_nonneg _,
    fun U ↦ (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) U).continuous.comp_aestronglyMeasurable
      ((ContinuousLinearMap.compL ℝ E E E).continuous.comp_aestronglyMeasurable hA),
    by simp, Eventually.of_forall fun t U₁ U₂ ↦ by
      rw [← ContinuousLinearMap.comp_sub]; exact (A t).opNorm_comp_le (U₁ - U₂)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The **two-time $L^1$-Carathéodory linear propagator** `ODE.l1LinearPropagator A t s : E →L[ℝ] E`
solving `(d/dt) U(t, s) = A(t) ∘L U(t, s)` a.e. with `U(s, s) = 1` via forward/backward
Carathéodory integration on `uIcc s t` (defaulting to `1` outside $L^1$). -/
noncomputable def l1LinearPropagator (A : ℝ → E →L[ℝ] E) (t s : ℝ) : E →L[ℝ] E := by
  classical
  exact
    if h : AEStronglyMeasurable A (volume.restrict (uIcc s t)) ∧
        IntegrableOn (fun τ ↦ ‖A τ‖) (uIcc s t) then
      if hst : s < t then
        (isCaratheodoryLipschitzOn_compL hst.le (by simpa only [uIcc_of_le hst.le] using h.1)
          (by simpa only [uIcc_of_le hst.le] using h.2)).forwardSol 1 t
      else if hts : t < s then
        (isCaratheodoryLipschitzOn_compL hts.le (by simpa only [uIcc_of_ge hts.le] using h.1)
          (by simpa only [uIcc_of_ge hts.le] using h.2)).backwardSol 1 t
      else 1
    else 1

@[simp, grind =] theorem l1LinearPropagator_self (A : ℝ → E →L[ℝ] E) (t : ℝ) :
    l1LinearPropagator A t t = 1 := by simp [l1LinearPropagator]

private lemma l1LinearPropagator_eq_sol_on_Icc {A : ℝ → E →L[ℝ] E} {a b : ℝ} (hab : a ≤ b)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc a b)) :
    (∀ r ∈ Icc a b, l1LinearPropagator A r a =
      (isCaratheodoryLipschitzOn_compL hab hA hAnorm).forwardSol 1 r) ∧
    (∀ r ∈ Icc a b, l1LinearPropagator A r b =
      (isCaratheodoryLipschitzOn_compL hab hA hAnorm).backwardSol 1 r) := by
  let hf := isCaratheodoryLipschitzOn_compL hab hA hAnorm
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rcases eq_or_lt_of_le hr.1 with rfl | har
    · rw [l1LinearPropagator_self, hf.forwardSol_initial]
    · have hsub : Icc a r ⊆ Icc a b := Icc_subset_Icc_right hr.2
      have hc : AEStronglyMeasurable A (volume.restrict (uIcc a r)) ∧
          IntegrableOn (fun τ ↦ ‖A τ‖) (uIcc a r) :=
        uIcc_of_le har.le ▸ ⟨hA.mono_set hsub, hAnorm.mono_set hsub⟩
      let hfs := isCaratheodoryLipschitzOn_compL har.le
        (by simpa only [uIcc_of_le har.le] using hc.1)
        (by simpa only [uIcc_of_le har.le] using hc.2)
      have hp : l1LinearPropagator A r a = hfs.forwardSol 1 r := by
        dsimp only [l1LinearPropagator]
        rw [dite_eq_left_of_eq_true (eq_true hc), dite_eq_left_of_eq_true (eq_true har)]
      exact hp.trans (hfs.eqOn_forwardSol_of_eq_add_intervalIntegral
        ((hf.continuousOn_forwardSol 1).mono hsub)
        (fun τ hτ ↦ hf.forwardSol_eq_add_intervalIntegral 1 τ (hsub hτ)) ⟨har.le, le_rfl⟩).symm
  · rcases eq_or_lt_of_le hr.2 with rfl | hrb
    · rw [l1LinearPropagator_self, hf.backwardSol_terminal]
    · have hsub : Icc r b ⊆ Icc a b := Icc_subset_Icc_left hr.1
      have hc : AEStronglyMeasurable A (volume.restrict (uIcc b r)) ∧
          IntegrableOn (fun τ ↦ ‖A τ‖) (uIcc b r) :=
        uIcc_of_ge hrb.le ▸ ⟨hA.mono_set hsub, hAnorm.mono_set hsub⟩
      let hfs := isCaratheodoryLipschitzOn_compL hrb.le
        (by simpa only [uIcc_of_ge hrb.le] using hc.1)
        (by simpa only [uIcc_of_ge hrb.le] using hc.2)
      have hp : l1LinearPropagator A r b = hfs.backwardSol 1 r := by
        dsimp only [l1LinearPropagator]
        rw [dite_eq_left_of_eq_true (eq_true hc),
          dite_eq_right_of_eq_false (eq_false (not_lt.mpr hrb.le)),
          dite_eq_left_of_eq_true (eq_true hrb)]
      exact hp.trans (hfs.eqOn_backwardSol_of_eq_sub_intervalIntegral
        ((hf.continuousOn_backwardSol 1).mono hsub)
        (fun τ hτ ↦ hf.backwardSol_eq_sub_intervalIntegral 1 τ (hsub hτ)) ⟨le_rfl, hrb.le⟩).symm

private lemma continuousOn_and_integral_l1LinearPropagator_Icc {A : ℝ → E →L[ℝ] E} {a b s : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc a b)) (hs : s ∈ Icc a b) :
    ContinuousOn (fun r ↦ l1LinearPropagator A r s) (Icc a b) ∧
      ∀ r ∈ Icc a b, l1LinearPropagator A r s =
        1 + ∫ τ in s..r, A τ ∘L l1LinearPropagator A τ s := by
  have hA_L := hA.mono_set (Icc_subset_Icc_right hs.2)
  have hAn_L := hAnorm.mono_set (Icc_subset_Icc_right hs.2)
  have hA_R := hA.mono_set (Icc_subset_Icc_left hs.1)
  have hAn_R := hAnorm.mono_set (Icc_subset_Icc_left hs.1)
  let hf_L := isCaratheodoryLipschitzOn_compL hs.1 hA_L hAn_L
  let hf_R := isCaratheodoryLipschitzOn_compL hs.2 hA_R hAn_R
  have heq_L := (l1LinearPropagator_eq_sol_on_Icc hs.1 hA_L hAn_L).2
  have heq_R := (l1LinearPropagator_eq_sol_on_Icc hs.2 hA_R hAn_R).1
  refine ⟨by rw [(Icc_union_Icc_eq_Icc hs.1 hs.2).symm]
             exact ((hf_L.continuousOn_backwardSol 1).congr heq_L).union_of_isClosed
               ((hf_R.continuousOn_forwardSol 1).congr heq_R) isClosed_Icc isClosed_Icc,
    fun r hr ↦ ?_⟩
  rcases le_total s r with hsr | hrs
  · rw [heq_R r ⟨hsr, hr.2⟩, hf_R.forwardSol_eq_add_intervalIntegral 1 r ⟨hsr, hr.2⟩]; congr 1
    exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ by
      rw [uIoc_of_le hsr] at hτ; rw [heq_R τ ⟨hτ.1.le, hτ.2.trans hr.2⟩])
  · rw [heq_L r ⟨hr.1, hrs⟩, hf_L.backwardSol_eq_sub_intervalIntegral 1 r ⟨hr.1, hrs⟩,
      intervalIntegral.integral_symm r s, sub_eq_add_neg]; congr 2
    exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ by
      rw [uIoc_of_le hrs] at hτ; rw [heq_L τ ⟨hr.1.trans hτ.1.le, hτ.2⟩])

private lemma l1LinearPropagator_ac_and_deriv_Icc {A : ℝ → E →L[ℝ] E} {a b s : ℝ} (hab : a ≤ b)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc a b)) (hs : s ∈ Icc a b) :
    AbsolutelyContinuousOnInterval (fun r ↦ l1LinearPropagator A r s) a b ∧
      ∀ᵐ r ∂volume.restrict (Icc a b),
        HasDerivAt (fun τ ↦ l1LinearPropagator A τ s) (A r ∘L l1LinearPropagator A r s) r := by
  obtain ⟨hcont, hint_eq⟩ := continuousOn_and_integral_l1LinearPropagator_Icc hA hAnorm hs
  have hg_int := (isCaratheodoryLipschitzOn_compL hab hA hAnorm).integrableOn_comp hcont
  have hg_iv := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg_int
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab
  refine (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
    hg_int).mpr fun r hr ↦ ?_
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hg_iv.mono_set (uIcc_subset_uIcc (uIcc_of_le hab ▸ ha_mem) (uIcc_of_le hab ▸ hs)))
    (hg_iv.mono_set (uIcc_subset_uIcc (uIcc_of_le hab ▸ hs) (uIcc_of_le hab ▸ hr)))
  rw [hint_eq r hr, hint_eq a ha_mem, ← hadj, intervalIntegral.integral_symm s a]; abel

/-- **Oriented Volterra integral equation for `ODE.l1LinearPropagator` on `uIcc s t`.** -/
theorem l1LinearPropagator_eq_one_add_intervalIntegral {A : ℝ → E →L[ℝ] E} {s t : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (uIcc s t)))
    (hAnorm : IntegrableOn (fun τ ↦ ‖A τ‖) (uIcc s t)) :
    ∀ r ∈ uIcc s t, l1LinearPropagator A r s =
      1 + ∫ τ in s..r, A τ ∘L l1LinearPropagator A τ s :=
  (continuousOn_and_integral_l1LinearPropagator_Icc hA hAnorm left_mem_uIcc).2

/-- **Absolute continuity of `r ↦ ODE.l1LinearPropagator A r s` on `[a, b]`.** -/
theorem absolutelyContinuousOnInterval_l1LinearPropagator {A : ℝ → E →L[ℝ] E} {a b s : ℝ}
    (hab : a ≤ b) (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc a b)) (hs : s ∈ Icc a b) :
    AbsolutelyContinuousOnInterval (fun r ↦ l1LinearPropagator A r s) a b :=
  (l1LinearPropagator_ac_and_deriv_Icc hab hA hAnorm hs).1

/-- **Almost-everywhere ODE for `r ↦ ODE.l1LinearPropagator A r s` on `[a, b]`.** -/
theorem ae_hasDerivAt_l1LinearPropagator {A : ℝ → E →L[ℝ] E} {a b s : ℝ}
    (hab : a ≤ b) (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc a b)) (hs : s ∈ Icc a b) :
    ∀ᵐ r ∂volume.restrict (Icc a b),
      HasDerivAt (fun τ ↦ l1LinearPropagator A τ s) (A r ∘L l1LinearPropagator A r s) r :=
  (l1LinearPropagator_ac_and_deriv_Icc hab hA hAnorm hs).2

private lemma apply_eq_add_intervalIntegral_of_propagator {A : ℝ → E →L[ℝ] E} {a b s r : ℝ}
    (hab : a ≤ b) (hAU_int : IntegrableOn (fun τ ↦ A τ ∘L l1LinearPropagator A τ s) (Icc a b))
    (hs : s ∈ Icc a b) (hr : r ∈ Icc a b)
    (hU : l1LinearPropagator A r s = 1 + ∫ τ in s..r, A τ ∘L l1LinearPropagator A τ s) (x : E) :
    l1LinearPropagator A r s x = x + ∫ τ in s..r, A τ (l1LinearPropagator A τ s x) := by
  let ev : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E x
  have hi := ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hAU_int).mono_set
    (uIcc_subset_uIcc (uIcc_of_le hab ▸ hs) (uIcc_of_le hab ▸ hr))
  have h1 := congrArg ev hU
  rwa [map_add, ContinuousLinearMap.apply_apply, ContinuousLinearMap.apply_apply,
    one_apply_eq_self, ← ev.intervalIntegral_comp_comm hi] at h1

/-- **Fundamental solution representation (integral form)** on `uIcc s t`. -/
theorem eq_l1LinearPropagator_apply {A : ℝ → E →L[ℝ] E} {z : ℝ → E} {s t : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (uIcc s t)))
    (hAnorm : IntegrableOn (fun τ ↦ ‖A τ‖) (uIcc s t))
    (hz_cont : ContinuousOn z (uIcc s t))
    (hz_int : ∀ r ∈ uIcc s t, z r = z s + ∫ τ in s..r, A τ (z τ)) :
    z t = l1LinearPropagator A t s (z s) := by
  obtain ⟨hU_cont, hU_int⟩ :=
    continuousOn_and_integral_l1LinearPropagator_Icc hA hAnorm left_mem_uIcc
  have hAU_int := (isCaratheodoryLipschitzOn_compL min_le_max hA hAnorm).integrableOn_comp hU_cont
  let w : ℝ → E := fun r ↦ l1LinearPropagator A r s (z s)
  have hw_cont : ContinuousOn w (uIcc s t) :=
    (ContinuousLinearMap.apply ℝ E (z s)).continuous.comp_continuousOn hU_cont
  have hw_int : ∀ r ∈ uIcc s t, w r = z s + ∫ τ in s..r, A τ (w τ) := fun r hr ↦
    apply_eq_add_intervalIntegral_of_propagator min_le_max hAU_int left_mem_uIcc hr (hU_int r hr) _
  rcases le_total s t with hst | hts
  · rw [uIcc_of_le hst] at hA hAnorm hz_cont hz_int hw_cont hw_int
    let hf := isCaratheodoryLipschitzOn_linear hst hA hAnorm (integrableOn_zero (μ := volume))
    exact (hf.eqOn_forwardSol_of_eq_add_intervalIntegral hz_cont
      (fun r hr ↦ by simpa only [add_zero] using hz_int r hr) ⟨hst, le_rfl⟩).trans
      (hf.eqOn_forwardSol_of_eq_add_intervalIntegral hw_cont
        (fun r hr ↦ by simpa only [add_zero] using hw_int r hr) ⟨hst, le_rfl⟩).symm
  · rw [uIcc_of_ge hts] at hA hAnorm hz_cont hz_int hw_cont hw_int
    let hf := isCaratheodoryLipschitzOn_linear hts hA hAnorm (integrableOn_zero (μ := volume))
    exact (hf.eqOn_backwardSol_of_eq_sub_intervalIntegral (p_b := z s) hz_cont
      (fun r hr ↦ by simp only [add_zero]; rw [hz_int r hr, intervalIntegral.integral_symm r s,
        sub_eq_add_neg]) ⟨le_rfl, hts⟩).trans
      (hf.eqOn_backwardSol_of_eq_sub_intervalIntegral (p_b := z s) hw_cont
        (fun r hr ↦ by simp only [add_zero]; rw [hw_int r hr, intervalIntegral.integral_symm r s,
          sub_eq_add_neg]) ⟨le_rfl, hts⟩).symm

/-- **Fundamental solution representation (AC + a.e. derivative form)** on `uIcc s t`. -/
theorem eq_l1LinearPropagator_apply_of_ae_hasDerivAt {A : ℝ → E →L[ℝ] E} {z : ℝ → E} {s t : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (uIcc s t)))
    (hAnorm : IntegrableOn (fun τ ↦ ‖A τ‖) (uIcc s t))
    (hz_ac : AbsolutelyContinuousOnInterval z s t)
    (hz_deriv : ∀ᵐ τ ∂volume.restrict (uIcc s t), HasDerivAt z (A τ (z τ)) τ) :
    z t = l1LinearPropagator A t s (z s) := by
  have hz_cont : ContinuousOn z (uIcc s t) := hz_ac.continuousOn
  have hAz_int : IntegrableOn (fun τ ↦ A τ (z τ)) (Icc (min s t) (max s t)) :=
    ((isCaratheodoryLipschitzOn_linear min_le_max hA hAnorm
      (integrableOn_zero (μ := volume))).integrableOn_comp hz_cont).congr_fun
      (fun _ _ ↦ by simp) measurableSet_Icc
  refine eq_l1LinearPropagator_apply hA hAnorm hz_cont ?_
  rcases le_total s t with hst | hts
  · rw [uIcc_of_le hst] at hz_deriv ⊢
    exact (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hst
      (by simpa only [min_eq_left hst, max_eq_right hst] using hAz_int)).mp ⟨hz_ac, hz_deriv⟩
  · rw [uIcc_of_ge hts] at hz_deriv ⊢
    have hback :=
      (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right hts
        (by simpa only [min_eq_right hts, max_eq_left hts] using hAz_int)).mp
          ⟨hz_ac.mono (by rw [uIcc_comm]), hz_deriv⟩
    intro r hr; rw [hback r hr, intervalIntegral.integral_symm s r]; abel

/-- **Cocycle (Chapman--Kolmogorov) identity** for `ODE.l1LinearPropagator` on `[a, b]`. -/
theorem l1LinearPropagator_comp {A : ℝ → E →L[ℝ] E} {a b r s t : ℝ}
    (hab : a ≤ b) (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc a b))
    (hr : r ∈ Icc a b) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    l1LinearPropagator A t s ∘L l1LinearPropagator A s r = l1LinearPropagator A t r := by
  have hsub : uIcc s t ⊆ Icc a b := by
    rw [← uIcc_of_le hab]; exact uIcc_subset_uIcc (uIcc_of_le hab ▸ hs) (uIcc_of_le hab ▸ ht)
  ext x
  let ev : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E x
  refine (eq_l1LinearPropagator_apply_of_ae_hasDerivAt (z := fun τ ↦ l1LinearPropagator A τ r x)
    (hA.mono_set hsub) (hAnorm.mono_set hsub)
    ((ev.lipschitzWith.comp_absolutelyContinuousOnInterval
      (absolutelyContinuousOnInterval_l1LinearPropagator hab hA hAnorm hr)).mono
      (uIcc_of_le hab ▸ hsub))
    ((ae_restrict_of_ae_restrict_of_subset hsub
      (ae_hasDerivAt_l1LinearPropagator hab hA hAnorm hr)).mono fun τ hτ ↦
        ev.hasFDerivAt.comp_hasDerivAt τ hτ)).symm

/-- **Time-reversal inverse**: `l1LinearPropagator A s t ∘L l1LinearPropagator A t s = 1`. -/
theorem l1LinearPropagator_comp_swap {A : ℝ → E →L[ℝ] E} {s t : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (uIcc s t)))
    (hAnorm : IntegrableOn (fun τ ↦ ‖A τ‖) (uIcc s t)) :
    l1LinearPropagator A s t ∘L l1LinearPropagator A t s = 1 := by
  simpa only [l1LinearPropagator_self] using
    l1LinearPropagator_comp min_le_max hA hAnorm left_mem_uIcc right_mem_uIcc left_mem_uIcc

/-- Every propagator `ODE.l1LinearPropagator A t s` is an invertible unit in `E →L[ℝ] E`. -/
theorem isUnit_l1LinearPropagator {A : ℝ → E →L[ℝ] E} {s t : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (uIcc s t)))
    (hAnorm : IntegrableOn (fun τ ↦ ‖A τ‖) (uIcc s t)) :
    IsUnit (l1LinearPropagator A t s) :=
  ⟨⟨l1LinearPropagator A t s, l1LinearPropagator A s t,
    l1LinearPropagator_comp_swap (uIcc_comm s t ▸ hA) (uIcc_comm s t ▸ hAnorm),
    l1LinearPropagator_comp_swap hA hAnorm⟩, rfl⟩

/-- **Forward logarithmic-norm exponential bound** on `ODE.l1LinearPropagator` for `s ≤ t`. -/
theorem norm_l1LinearPropagator_le_exp_logNorm {A : ℝ → E →L[ℝ] E} {s t : ℝ}
    (hst : s ≤ t) (hA : AEStronglyMeasurable A (volume.restrict (Icc s t)))
    (hAnorm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc s t)) :
    ‖l1LinearPropagator A t s‖ ≤ Real.exp (∫ τ in s..t, (A τ).logNorm) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun x ↦ ?_
  let ev : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E x
  simpa only [ev, Function.comp_apply, ContinuousLinearMap.apply_apply,
    l1LinearPropagator_self, one_apply_eq_self, mul_comm ‖x‖] using
    norm_le_mul_exp_integral_logNorm hst hA hAnorm
      (ev.lipschitzWith.comp_absolutelyContinuousOnInterval
        (absolutelyContinuousOnInterval_l1LinearPropagator hst hA hAnorm (left_mem_Icc.mpr hst)))
      ((ae_hasDerivAt_l1LinearPropagator hst hA hAnorm (left_mem_Icc.mpr hst)).mono
        fun τ hτ ↦ ev.hasFDerivAt.comp_hasDerivAt τ hτ) t (right_mem_Icc.mpr hst)

section
variable [Nontrivial E]

/-- **Lower Coppel--Lozinskii exponential bound** on `ODE.l1LinearPropagator` for `s ≤ t` on a
nontrivial Banach space `E`. -/
theorem exp_neg_integral_logNorm_le_norm_l1LinearPropagator {A : ℝ → E →L[ℝ] E} {s t : ℝ}
    (hst : s ≤ t) (hA : AEStronglyMeasurable A (volume.restrict (Icc s t)))
    (hAnorm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc s t)) :
    Real.exp (-∫ τ in s..t, (-A τ).logNorm) ≤ ‖l1LinearPropagator A t s‖ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let ev : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E v
  have hlow := mul_exp_neg_integral_logNorm_le_norm hst hA hAnorm
    (ev.lipschitzWith.comp_absolutelyContinuousOnInterval
      (absolutelyContinuousOnInterval_l1LinearPropagator hst hA hAnorm (left_mem_Icc.mpr hst)))
    ((ae_hasDerivAt_l1LinearPropagator hst hA hAnorm (left_mem_Icc.mpr hst)).mono
      fun τ hτ ↦ ev.hasFDerivAt.comp_hasDerivAt τ hτ) t (right_mem_Icc.mpr hst)
  simp only [ev, Function.comp_apply, ContinuousLinearMap.apply_apply,
    l1LinearPropagator_self, one_apply_eq_self] at hlow
  have hle : ‖v‖ * Real.exp (-∫ τ in s..t, (-A τ).logNorm) ≤ ‖l1LinearPropagator A t s‖ * ‖v‖ :=
    hlow.trans ((l1LinearPropagator A t s).le_opNorm v)
  rw [mul_comm ‖v‖] at hle
  exact le_of_mul_le_mul_right hle hv_pos

/-- **Two-sided Coppel--Lozinskii exponential bounds** on `ODE.l1LinearPropagator` for `s ≤ t`
on a nontrivial Banach space `E`. -/
theorem norm_l1LinearPropagator_bounds {A : ℝ → E →L[ℝ] E} {s t : ℝ} (hst : s ≤ t)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc s t)))
    (hAnorm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc s t)) :
    Real.exp (-∫ τ in s..t, (-A τ).logNorm) ≤ ‖l1LinearPropagator A t s‖ ∧
      ‖l1LinearPropagator A t s‖ ≤ Real.exp (∫ τ in s..t, (A τ).logNorm) :=
  ⟨exp_neg_integral_logNorm_le_norm_l1LinearPropagator hst hA hAnorm,
    norm_l1LinearPropagator_le_exp_logNorm hst hA hAnorm⟩

end

/-- **Two-sided $L^1$ norm exponential bound** on `ODE.l1LinearPropagator` for all `s, t : ℝ`. -/
theorem norm_l1LinearPropagator_le_exp_integral_norm {A : ℝ → E →L[ℝ] E} {s t : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (uIcc s t)))
    (hAnorm : IntegrableOn (fun τ ↦ ‖A τ‖) (uIcc s t)) :
    ‖l1LinearPropagator A t s‖ ≤ Real.exp (∫ τ in uIcc s t, ‖A τ‖) := by
  rcases le_total s t with hst | hts
  · rw [uIcc_of_le hst] at hA hAnorm ⊢
    refine (norm_l1LinearPropagator_le_exp_logNorm hst hA hAnorm).trans (Real.exp_le_exp.mpr ?_)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hst]
    exact intervalIntegral.integral_mono_on hst
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr (integrableOn_logNorm hA hAnorm))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr hAnorm)
      fun τ _ ↦ ContinuousLinearMap.logNorm_le_norm (A τ)
  · rw [uIcc_of_ge hts] at hA hAnorm ⊢
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun x ↦ ?_
    let ev : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E x
    have hlow := mul_exp_neg_integral_logNorm_le_norm hts hA hAnorm
      (ev.lipschitzWith.comp_absolutelyContinuousOnInterval
        (absolutelyContinuousOnInterval_l1LinearPropagator hts hA hAnorm (right_mem_Icc.mpr hts)))
      ((ae_hasDerivAt_l1LinearPropagator hts hA hAnorm (right_mem_Icc.mpr hts)).mono
        fun τ hτ ↦ ev.hasFDerivAt.comp_hasDerivAt τ hτ) s (right_mem_Icc.mpr hts)
    simp only [ev, Function.comp_apply, ContinuousLinearMap.apply_apply,
      l1LinearPropagator_self, one_apply_eq_self] at hlow
    have hm := mul_le_mul_of_nonneg_right hlow (Real.exp_nonneg (∫ τ in t..s, (-A τ).logNorm))
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, mul_comm ‖x‖] at hm
    refine hm.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg x))
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hts]
    exact intervalIntegral.integral_mono_on hts
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hts).mpr (integrableOn_neg_logNorm hA hAnorm))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hts).mpr hAnorm) fun τ _ ↦
        (ContinuousLinearMap.logNorm_le_norm (-A τ)).trans_eq (norm_neg _)

/-- **Autonomous specialization**: constant generator gives `NormedSpace.exp ((t - s) • A₀)`. -/
theorem l1LinearPropagator_const (A₀ : E →L[ℝ] E) (t s : ℝ) :
    l1LinearPropagator (fun _ ↦ A₀) t s = NormedSpace.exp ((t - s) • A₀) := by
  let Φ : ℝ → E →L[ℝ] E := fun r ↦ NormedSpace.exp ((r - s) • A₀)
  have hΦ_d : ∀ r : ℝ, HasDerivAt Φ (A₀ ∘L Φ r) r := fun r ↦ by
    have hd := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A₀ (r - s)).scomp r
      ((hasDerivAt_id r).sub_const s)
    dsimp only [Φ]; exact hd.congr_deriv (by simp [ContinuousLinearMap.mul_def])
  have hΦ_c : Continuous Φ := continuous_iff_continuousAt.mpr fun r ↦ (hΦ_d r).continuousAt
  ext x
  let ev : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E x
  have h1 := eq_l1LinearPropagator_apply (A := fun _ ↦ A₀) (z := fun r ↦ Φ r x) (s := s) (t := t)
    aestronglyMeasurable_const (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (ev.continuous.comp hΦ_c).continuousOn fun r _ ↦ by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ _ ↦ ev.hasFDerivAt.comp_hasDerivAt τ (hΦ_d τ))
        ((ev.continuous.comp ((ContinuousLinearMap.compL ℝ E E E A₀).continuous.comp
          hΦ_c)).intervalIntegrable s r)
      dsimp only [ev, Function.comp_apply, ContinuousLinearMap.apply_apply,
        ContinuousLinearMap.comp_apply] at hftc
      rw [hftc]; abel
  simpa [Φ, NormedSpace.exp_zero] using h1.symm
end LinearPropagator
end ODE

/-! ### Non-vacuity and non-tautology witnesses -/

namespace Matrix

/-- The planar quarter-turn skew-symmetric rotation matrix `J` on `Fin 2`. -/
def planarSkewMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0

/-- Definitional unfolding of `Matrix.planarSkewMatrix`. -/
theorem planarSkewMatrix_def :
    planarSkewMatrix =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0 := by
  rfl

@[simp, grind =]
theorem planarSkewMatrix_apply (i j : Fin 2) :
    planarSkewMatrix i j = if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0 := by
  rfl

private lemma toLpCLM_two_planarSkewMatrix_coords (x : EuclideanSpace ℝ (Fin 2)) :
    (toLpCLM 2 planarSkewMatrix x).ofLp 0 = -x.ofLp 1 ∧
      (toLpCLM 2 planarSkewMatrix x).ofLp 1 = x.ofLp 0 := by
  constructor <;> simp [toLpCLM_apply, planarSkewMatrix, mulVec, dotProduct]

/-- `planarSkewMatrix` has Euclidean operator norm `1`. -/
theorem norm_toLpCLM_two_planarSkewMatrix : ‖toLpCLM 2 planarSkewMatrix‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
  · rw [one_mul, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x)]
    refine Real.sqrt_le_sqrt ?_
    obtain ⟨h0, h1⟩ := toLpCLM_two_planarSkewMatrix_coords x
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      h0, h1, norm_neg, add_comm]
  · let e₀ : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 0 1
    have hle := (toLpCLM 2 planarSkewMatrix).le_opNorm e₀
    have hJe₀ : toLpCLM 2 planarSkewMatrix e₀ = PiLp.single 2 1 1 := by
      ext i; fin_cases i <;> simp [e₀, toLpCLM_apply, planarSkewMatrix, Function.swap]
    rwa [hJe₀, PiLp.norm_single, norm_one, show ‖e₀‖ = 1 by simp [e₀], mul_one] at hle

/-- `planarSkewMatrix` has Euclidean logarithmic norm `0` despite having operator norm `1`. -/
theorem lpLogNorm_two_planarSkewMatrix : lpLogNorm 2 planarSkewMatrix = 0 := by
  rw [lpLogNorm_def]
  refine ContinuousLinearMap.logNorm_eq_zero_of_forall_inner_eq_zero fun x ↦ ?_
  obtain ⟨h0, h1⟩ := toLpCLM_two_planarSkewMatrix_coords x
  rw [PiLp.inner_apply, Fin.sum_univ_two, h0, h1]
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-- `-planarSkewMatrix` also has Euclidean logarithmic norm `0`. -/
theorem lpLogNorm_two_neg_planarSkewMatrix : lpLogNorm 2 (-planarSkewMatrix) = 0 := by
  rw [lpLogNorm_def, toLpCLM_neg]
  refine ContinuousLinearMap.logNorm_eq_zero_of_forall_inner_eq_zero fun x ↦ ?_
  obtain ⟨h0, h1⟩ := toLpCLM_two_planarSkewMatrix_coords x
  rw [neg_apply, inner_neg_right, PiLp.inner_apply, Fin.sum_univ_two, h0, h1]
  simp only [RCLike.inner_apply, conj_trivial]; ring
end Matrix

namespace ODE

/-- **Discontinuous $L^1$ indicator witness for `ODE.l1LinearPropagator` on `[0, 2]`**. -/
theorem l1LinearPropagator_indicator_zero_two :
    let χ : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
    let A : ℝ → ℝ →L[ℝ] ℝ := fun t ↦ χ t • (1 : ℝ →L[ℝ] ℝ)
    ¬ ContinuousOn A (Icc 0 2) ∧
      l1LinearPropagator A 2 0 = Real.exp 1 • (1 : ℝ →L[ℝ] ℝ) ∧
      l1LinearPropagator A 0 2 = Real.exp (-1) • (1 : ℝ →L[ℝ] ℝ) := by
  intro χ A
  have h02 : (0 : ℝ) ≤ 2 := by norm_num
  have hχ_int : IntegrableOn χ (Icc 0 2) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Icc
  have hA_meas : AEStronglyMeasurable A (volume.restrict (Icc 0 2)) :=
    ((measurable_const.indicator measurableSet_Icc).smul_const
      (1 : ℝ →L[ℝ] ℝ)).aestronglyMeasurable
  have hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc 0 2) :=
    hχ_int.mono' hA_meas.norm (Eventually.of_forall fun τ ↦ by
      have hnn : 0 ≤ χ τ := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) τ
      rw [Real.norm_eq_abs, abs_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn]
      exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le hnn).trans_eq (mul_one _))
  have hnot_cont : ¬ ContinuousOn A (Icc 0 2) := fun hcont ↦ by
    have hχ_c : ContinuousOn χ (Icc 0 2) :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn hcont).congr
        fun _ _ ↦ by simp [A]
    have hseq : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 2)⁻¹) atTop (𝓝[Icc 0 2] 1) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
              (tendsto_inv_atTop_zero.comp
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)),
         Eventually.of_forall fun n : ℕ ↦ by
           have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
           exact ⟨by linarith [inv_pos.mpr (by linarith : (0 : ℝ) < n + 2)],
             by linarith [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ n + 2)]⟩⟩
    have hlim := (hχ_c 1 (by norm_num)).tendsto.comp hseq
    have hev0 : (χ ∘ fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 2)⁻¹) = fun _ ↦ (0 : ℝ) := by
      ext n; dsimp [χ]; refine Set.indicator_of_notMem (fun hm ↦ ?_) _
      linarith [hm.2, Nat.cast_nonneg (α := ℝ) n,
        inv_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n] : (0 : ℝ) < n + 2)]
    rw [show χ 1 = 1 from Set.indicator_of_mem (by norm_num) _, hev0] at hlim
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim)
  have hχ_iv := (intervalIntegrable_iff_integrableOn_Icc_of_le h02).mpr hχ_int
  have hint_02 : ∫ τ in (0 : ℝ)..2, χ τ = 1 := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := 1) (c := 2)
      (hχ_iv.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le h02]
                          exact Icc_subset_Icc_right (by norm_num)))
      (hχ_iv.mono_set (by rw [uIcc_of_le (by norm_num), uIcc_of_le h02]
                          exact Icc_subset_Icc_left zero_le_one))
    have h01 : ∫ τ in (0 : ℝ)..1, χ τ = 1 := by
      simpa using intervalIntegral.integral_congr (μ := volume) (a := (0 : ℝ)) (b := 1)
        (f := χ) (g := fun _ ↦ (1 : ℝ)) fun τ hτ ↦
          Set.indicator_of_mem (by rwa [uIcc_of_le zero_le_one] at hτ) _
    have h12 : ∫ τ in (1 : ℝ)..2, χ τ = 0 := by
      simpa using intervalIntegral.integral_congr_ae (μ := volume) (a := (1 : ℝ)) (b := 2)
        (f := χ) (g := fun _ ↦ (0 : ℝ)) (Eventually.of_forall fun τ hτ ↦ by
          rw [uIoc_of_le (by norm_num)] at hτ
          exact Set.indicator_of_notMem (fun hm ↦ by linarith [hτ.1, hm.2]) _)
    linarith
  let γ : ℝ → ℝ := fun t ↦ Real.exp (∫ τ in (0 : ℝ)..t, χ τ)
  have h20 : l1LinearPropagator A 2 0 = Real.exp 1 • (1 : ℝ →L[ℝ] ℝ) := by
    have heq := eq_l1LinearPropagator_apply_of_ae_hasDerivAt (z := γ) (s := 0) (t := 2)
      (by rwa [uIcc_of_le h02]) (by rwa [uIcc_of_le h02])
      ((hχ_iv.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).comp_of_contDiffAt
        fun _ _ ↦ Real.contDiff_exp.contDiffAt)
      (by rw [uIcc_of_le h02, ae_restrict_iff' measurableSet_Icc]
          filter_upwards [hχ_iv.ae_hasDerivAt_integral] with t htK ht
          exact (htK (uIcc_of_le h02 ▸ ht) 0 left_mem_uIcc).exp.congr_deriv
            (by simp [A, γ, mul_comm]))
    rw [show γ 0 = 1 by simp [γ], show γ 2 = Real.exp 1 by simp [γ, hint_02]] at heq
    ext; simp [← heq]
  have h02' : l1LinearPropagator A 0 2 = Real.exp (-1) • (1 : ℝ →L[ℝ] ℝ) := by
    have hswap := l1LinearPropagator_comp_swap (A := A) (s := 0) (t := 2)
      (by rwa [uIcc_of_le h02]) (by rwa [uIcc_of_le h02])
    rw [h20] at hswap; ext
    have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L (Real.exp (-1))) hswap
    simp only [ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self, smul_eq_mul] at h1
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1; simp [← h1]
  exact ⟨hnot_cont, h20, h02'⟩

end ODE
