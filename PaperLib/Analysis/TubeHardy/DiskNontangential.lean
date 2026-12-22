/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyMaximal
public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardySpace

import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Circle and Polydisc Stolz Maximal Inequalities on $\mathbb{T}^d$

This module establishes the 1D and multivariate product Stolz nontangential maximal inequalities
on `PolydiscHardy p d` ($0 < p < \infty$, $d \in \mathbb{N}$):

1. **1D Stolz-cone Poisson and maximal bounds (`PolydiscHardyMaximal`)**:
   - `PolydiscHardyMaximal.norm_circleChar_sub_le` and `PolydiscHardyMaximal.exists_circleChar_eq`:
     chord–arc Lipschitz bound and polar factorization on `AddCircle (1 : ℝ)`.
   - `PolydiscHardyMaximal.poissonKernel_stolz_le`: for `w = r * circleChar φ` (`0 ≤ r < 1`)
     satisfying `‖w - circleChar θ‖ ≤ β * (1 - r)`, the Poisson kernel satisfies
     `P_r(φ - ψ) ≤ (1 + 2 * β) ^ 2 * P_r(θ - ψ)`.
   - `PolydiscHardyMaximal.stolzMaximalE`, `PolydiscHardyMaximal.stolzOpenMaximalE`,
     `PolydiscHardyMaximal.measurable_stolzOpenMaximalE`,
     `PolydiscHardyMaximal.stolzOpenMaximalE_rpow_le_uncenteredMaximal`, and
     `PolydiscHardyMaximal.lintegral_stolzOpenMaximalE_rpow_le`: 1D Stolz nontangential maximal
     function and its $L^s(\mathbb{T})$ Hardy–Littlewood maximal bound for all `s > 0`.
2. **Product Stolz maximal inequality on $\mathbb{T}^d$ (`PolydiscHardy`)**:
   - `PolydiscHardy.productStolzCone` and `PolydiscHardy.productStolzMaximalE`, together with
     `measurable_productStolzMaximalE` and `polydiscRadialPoint_mem_productStolzCone`;
   - `PolydiscHardy.lintegral_productStolzMaximalE_rpow_le_of_continuousOn`: product $L^s$ Stolz
     maximal bound on the closed polydisc via coordinate-by-coordinate Fubini induction on `d`
     after slight radial dilation;
   - `PolydiscHardy.lintegral_productStolzMaximalE_rpow_le`: global $L^p$ product Stolz maximal
     inequality for every `f : PolydiscHardy p d` (`0 < p < ∞`).

## References

* Guantie Deng, Haichou Li, Tao Qian, *Hardy Space Decompositions of $L^p(\mathbb{R}^n)$ for
  $0<p<1$ with Rational Approximation*, arXiv:1711.04918 (2017) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real Uniformity

namespace PolydiscHardyMaximal

open PolydiscHardyCore

/-! ### 1. 1D Stolz-Cone Poisson Kernel Comparison and Maximal Inequality -/

section OneDimStolz

/-- Pointwise Lipschitz bound on `circleChar`: `‖circleChar φ - circleChar θ‖ ≤ 2 * π * ‖φ - θ‖`. -/
theorem norm_circleChar_sub_le (φ θ : AddCircle (1 : ℝ)) :
    ‖circleChar φ - circleChar θ‖ ≤ 2 * Real.pi * ‖φ - θ‖ := by
  have h1 : ‖circleChar (φ - θ) - 1‖ ≤ 2 * Real.pi * ‖φ - θ‖ := by
    induction (φ - θ) using QuotientAddGroup.induction_on with
    | H x =>
      set v : ℝ := x - round x
      have hv_coe : (v : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by
        change ((x - (round x : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ))
        rw [QuotientAddGroup.mk_sub, show ((round x : ℝ) : AddCircle (1 : ℝ)) = 0 by
          rw [show (round x : ℝ) = round x • (1 : ℝ) by simp, QuotientAddGroup.mk_zsmul,
            AddCircle.coe_period, smul_zero], sub_zero]
      have hv_norm : ‖(x : AddCircle (1 : ℝ))‖ = |v| := by
        simpa [v] using AddCircle.norm_eq' (p := (1 : ℝ)) zero_lt_one (x := x)
      rw [hv_norm, ← hv_coe, circleChar_coe_real]
      have harg : (2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) =
          ((2 * Real.pi * v : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg]
      set t : ℝ := 2 * Real.pi * v
      let f : ℝ → ℂ := fun s ↦ Complex.exp ((s : ℂ) * Complex.I)
      have hderiv (s : ℝ) : HasDerivAt f (Complex.exp ((s : ℂ) * Complex.I) * Complex.I) s := by
        have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * Complex.I) Complex.I s := by
          simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := s)).mul_const Complex.I
        simpa [f] using h1.cexp
      have hbd : ∀ s ∈ Set.univ, ‖deriv f s‖ ≤ (1 : ℝ) := fun s _ ↦ by
        rw [(hderiv s).deriv, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
      have hnorm_le : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
        simpa [f, Real.norm_eq_abs] using
          Convex.norm_image_sub_le_of_norm_deriv_le (fun s _ ↦ (hderiv s).differentiableAt)
            hbd convex_univ (Set.mem_univ 0) (Set.mem_univ t)
      exact hnorm_le.trans_eq (by dsimp [t]; rw [abs_mul, abs_of_pos Real.two_pi_pos])
  have hmul : circleChar φ - circleChar θ = (circleChar (φ - θ) - 1) * circleChar θ := by
    rw [sub_mul, one_mul, sub_eq_add_neg φ θ, circleChar_add, circleChar_neg]
    have hinv := circleChar_inv θ
    have heq : circleChar φ * star (circleChar θ) * circleChar θ = circleChar φ := by
      calc
        circleChar φ * star (circleChar θ) * circleChar θ
            = circleChar φ * ((circleChar θ)⁻¹ * circleChar θ) := by rw [← hinv]; ring
        _ = circleChar φ := by rw [inv_mul_cancel₀ (circleChar_ne_zero θ), mul_one]
    rw [heq]
  rw [hmul, norm_mul, norm_circleChar, mul_one]
  exact h1

/-- Every point `w : ℂ` admits a representation `w = (‖w‖ : ℂ) * circleChar φ` for some
`φ : AddCircle (1 : ℝ)`. -/
theorem exists_circleChar_eq {w : ℂ} :
    ∃ φ : AddCircle (1 : ℝ), ((‖w‖ : ℝ) : ℂ) * circleChar φ = w := by
  refine ⟨((Complex.arg w / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)), ?_⟩
  rw [circleChar_coe_real]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have harg : (2 * (Real.pi : ℂ) * Complex.I * ((Complex.arg w / (2 * Real.pi) : ℝ) : ℂ)) =
      (Complex.arg w : ℂ) * Complex.I := by
    push_cast; field_simp [hpi]
  rw [harg]
  exact Complex.norm_mul_exp_arg_mul_I w

/-- If `w = r * circleChar φ` (`0 ≤ r < 1`) satisfies `‖w - circleChar θ‖ ≤ β * (1 - r)`, then
for every `ψ : AddCircle (1 : ℝ)`,
`poissonKernel r (φ - ψ) ≤ (1 + 2 * β) ^ 2 * poissonKernel r (θ - ψ)`. -/
theorem poissonKernel_stolz_le {r β : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {φ θ : AddCircle (1 : ℝ)}
    (hstolz : ‖(r : ℂ) * circleChar φ - circleChar θ‖ ≤ β * (1 - r))
    (ψ : AddCircle (1 : ℝ)) :
    poissonKernel r (φ - ψ) ≤ (1 + 2 * β) ^ 2 * poissonKernel r (θ - ψ) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hchord : ‖circleChar φ - circleChar θ‖ ≤ 2 * β * (1 - r) := by
    have hsplit : circleChar φ - circleChar θ =
        ((1 - r : ℝ) : ℂ) * circleChar φ + ((r : ℂ) * circleChar φ - circleChar θ) := by
      push_cast; ring
    have hstep : ‖circleChar φ - circleChar θ‖ ≤ (1 + β) * (1 - r) := by
      calc
        ‖circleChar φ - circleChar θ‖
            ≤ ‖((1 - r : ℝ) : ℂ) * circleChar φ‖ + ‖(r : ℂ) * circleChar φ - circleChar θ‖ := by
              rw [hsplit]; exact norm_add_le _ _
        _ = (1 - r) + ‖(r : ℂ) * circleChar φ - circleChar θ‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1r.le, norm_circleChar, mul_one]
        _ ≤ (1 - r) + β * (1 - r) := add_le_add_right hstolz _
        _ = (1 + β) * (1 - r) := by ring
    have hβ1 : 1 ≤ β := by
      have hrev : 1 - r ≤ ‖(r : ℂ) * circleChar φ - circleChar θ‖ := by
        have h1 : 1 - r = ‖circleChar θ‖ - ‖(r : ℂ) * circleChar φ‖ := by
          rw [norm_circleChar, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
            norm_circleChar, mul_one]
        rw [h1, norm_sub_rev]
        exact norm_sub_norm_le _ _
      nlinarith
    exact hstep.trans (mul_le_mul_of_nonneg_right (by linarith) h1r.le)
  have hdiv : ‖circleChar φ - circleChar θ‖ / (1 - r) ≤ 2 * β :=
    (div_le_iff₀ h1r).mpr hchord
  refine (poissonKernel_shift_le hr0 hr1 θ φ ψ).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (poissonKernel_nonneg hr0 hr1 _)
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

/-- Extended-nonnegative 1D Stolz maximal function on `AddCircle (1 : ℝ)`:
`N_β(F)(θ) = sup_{‖w‖ < 1, ‖w - circleChar θ‖ ≤ β * (1 - ‖w‖)} ‖F w‖ₑ`. -/
noncomputable def stolzMaximalE {H : Type*} [NormedAddCommGroup H] (β : ℝ) (F : ℂ → H)
    (θ : AddCircle (1 : ℝ)) : ℝ≥0∞ :=
  ⨆ (w : ℂ) (_ : ‖w‖ < 1) (_ : ‖w - circleChar θ‖ ≤ β * (1 - ‖w‖)), ‖F w‖ₑ

theorem enorm_apply_le_stolzMaximalE {H : Type*} [NormedAddCommGroup H] {β : ℝ} (F : ℂ → H)
    {w : ℂ} (hw : ‖w‖ < 1) {θ : AddCircle (1 : ℝ)}
    (hst : ‖w - circleChar θ‖ ≤ β * (1 - ‖w‖)) :
    ‖F w‖ₑ ≤ stolzMaximalE β F θ :=
  le_iSup_of_le w (le_iSup_of_le hw (le_iSup_of_le hst le_rfl))

/-- Open-Stolz maximal function on `AddCircle (1 : ℝ)`:
`N_β^{open}(F)(θ) = sup_{‖w‖ < 1, ‖w - circleChar θ‖ < β * (1 - ‖w‖)} ‖F w‖ₑ`. -/
noncomputable def stolzOpenMaximalE {H : Type*} [NormedAddCommGroup H] (β : ℝ) (F : ℂ → H)
    (θ : AddCircle (1 : ℝ)) : ℝ≥0∞ :=
  ⨆ (w : ℂ) (_ : ‖w‖ < 1) (_ : ‖w - circleChar θ‖ < β * (1 - ‖w‖)), ‖F w‖ₑ

theorem stolzMaximalE_le_stolzOpenMaximalE {H : Type*} [NormedAddCommGroup H] {β₁ β₂ : ℝ}
    (hβ : β₁ < β₂) (F : ℂ → H) (θ : AddCircle (1 : ℝ)) :
    stolzMaximalE β₁ F θ ≤ stolzOpenMaximalE β₂ F θ :=
  iSup_le fun w ↦ iSup_le fun hw ↦ iSup_le fun hst ↦
    le_iSup_of_le w <| le_iSup_of_le hw <| le_iSup_of_le
      (hst.trans_lt (mul_lt_mul_of_pos_right hβ (sub_pos.mpr hw))) le_rfl

theorem measurable_stolzOpenMaximalE {H : Type*} [NormedAddCommGroup H] (β : ℝ) (F : ℂ → H) :
    Measurable (stolzOpenMaximalE β F) := by
  refine measurable_of_Ioi fun lam ↦ IsOpen.measurableSet ?_
  have heq : stolzOpenMaximalE β F ⁻¹' Set.Ioi lam =
      ⋃ (w : ℂ) (_ : ‖w‖ < 1) (_ : lam < ‖F w‖ₑ),
        {θ : AddCircle (1 : ℝ) | ‖w - circleChar θ‖ < β * (1 - ‖w‖)} := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_Ioi, stolzOpenMaximalE, lt_iSup_iff, exists_prop,
      Set.mem_iUnion, Set.mem_ofPred_eq]
    tauto
  rw [heq]
  exact isOpen_iUnion fun w ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
    isOpen_lt ((continuous_const.sub continuous_circleChar).norm) continuous_const

/-- Pointwise domination of `(stolzOpenMaximalE β F θ) ^ q` by a constant multiple of the
uncentered Hardy–Littlewood maximal function of `‖F ∘ circleChar‖ₑ ^ q` (`0 ≤ β`, `0 < q`). -/
theorem stolzOpenMaximalE_rpow_le_uncenteredMaximal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {F : ℂ → H}
    (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1))
    (hF_cont : ContinuousOn F (Metric.closedBall (0 : ℂ) 1))
    {β q : ℝ} (hβ : 0 ≤ β) (hq : 0 < q) (θ : AddCircle (1 : ℝ)) :
    stolzOpenMaximalE β F θ ^ q ≤
      ENNReal.ofReal (16 * (1 + 2 * β) ^ 2) *
        TauCeti.uncenteredMaximalFunction unitCircleMeasure
          (fun ψ ↦ ‖F (circleChar ψ)‖ₑ ^ q) θ := by
  set B : ℝ≥0∞ := ENNReal.ofReal (16 * (1 + 2 * β) ^ 2) *
    TauCeti.uncenteredMaximalFunction unitCircleMeasure (fun ψ ↦ ‖F (circleChar ψ)‖ₑ ^ q) θ
  have hle_inv : stolzOpenMaximalE β F θ ≤ B ^ q⁻¹ := by
    refine iSup_le fun w ↦ iSup_le fun hw ↦ iSup_le fun hst ↦ ?_
    obtain ⟨φ, hφ⟩ := exists_circleChar_eq (w := w)
    set r : ℝ := ‖w‖
    have hr0 : 0 ≤ r := norm_nonneg w
    have hr1 : r < 1 := hw
    have hst' : ‖(r : ℂ) * circleChar φ - circleChar θ‖ ≤ β * (1 - r) := by
      rw [hφ]; exact hst.le
    have hsub := norm_rpow_le_poissonIntegral_of_differentiableOn_ball hF_diff hF_cont
      hq hr0 hr1 φ
    rw [hφ] at hsub
    have hcF : Continuous (fun ψ : AddCircle (1 : ℝ) ↦ ‖F (circleChar ψ)‖ ^ q) :=
      ((hF_cont.comp_continuous continuous_circleChar fun _ ↦ by simp).norm).rpow_const
        fun _ ↦ Or.inr hq.le
    have hint1 : Integrable (fun ψ ↦ poissonKernel r (φ - ψ) * ‖F (circleChar ψ)‖ ^ q)
        unitCircleMeasure :=
      (((continuous_poissonKernel hr0 hr1).comp (continuous_const.sub continuous_id)).mul
        hcF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable
        (fun ψ ↦ (1 + 2 * β) ^ 2 * poissonKernel r (θ - ψ) * ‖F (circleChar ψ)‖ ^ q)
        unitCircleMeasure :=
      ((continuous_const.mul ((continuous_poissonKernel hr0 hr1).comp
        (continuous_const.sub continuous_id))).mul hcF).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsub2 : ‖F w‖ ^ q ≤
        (1 + 2 * β) ^ 2 *
          ∫ ψ, poissonKernel r (θ - ψ) * ‖F (circleChar ψ)‖ ^ q ∂unitCircleMeasure := by
      refine hsub.trans ((integral_mono hint1 hint2 fun ψ ↦ ?_).trans_eq ?_)
      · exact mul_le_mul_of_nonneg_right (poissonKernel_stolz_le hr0 hr1 hst' ψ)
          (Real.rpow_nonneg (norm_nonneg _) q)
      · simp_rw [mul_assoc]
        exact integral_const_mul _ _
    have hint_θ : Integrable (fun ψ ↦ poissonKernel r (θ - ψ) * ‖F (circleChar ψ)‖ ^ q)
        unitCircleMeasure :=
      (((continuous_poissonKernel hr0 hr1).comp (continuous_const.sub continuous_id)).mul
        hcF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hrpow_le : ‖F w‖ₑ ^ q ≤ B := by
      calc
        ‖F w‖ₑ ^ q = ENNReal.ofReal (‖F w‖ ^ q) := by
          rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
        _ ≤ ENNReal.ofReal ((1 + 2 * β) ^ 2 *
              ∫ ψ, poissonKernel r (θ - ψ) * ‖F (circleChar ψ)‖ ^ q ∂unitCircleMeasure) :=
            ENNReal.ofReal_le_ofReal hsub2
        _ = ENNReal.ofReal ((1 + 2 * β) ^ 2) *
              ∫⁻ ψ, ENNReal.ofReal (poissonKernel r (θ - ψ)) * (‖F (circleChar ψ)‖ₑ ^ q)
                ∂unitCircleMeasure := by
            rw [ENNReal.ofReal_mul (by positivity),
              ofReal_integral_eq_lintegral_ofReal hint_θ
                (Eventually.of_forall fun _ ↦
                  mul_nonneg (poissonKernel_nonneg hr0 hr1 _) (by positivity))]
            congr 1; refine lintegral_congr fun ψ ↦ ?_
            rw [ENNReal.ofReal_mul (poissonKernel_nonneg hr0 hr1 _),
              ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le, ofReal_norm]
        _ ≤ ENNReal.ofReal ((1 + 2 * β) ^ 2) *
              (16 * TauCeti.uncenteredMaximalFunction unitCircleMeasure
                (fun ψ ↦ ‖F (circleChar ψ)‖ₑ ^ q) θ) :=
            mul_le_mul_right
              (lintegral_poissonKernel_mul_le_sixteen_mul_uncenteredMaximal _ hr0 hr1 θ) _
        _ = B := by
            dsimp [B]
            rw [← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat,
              mul_comm (ENNReal.ofReal _) 16]
    calc
      ‖F w‖ₑ = (‖F w‖ₑ ^ q) ^ q⁻¹ := by
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hq.ne', ENNReal.rpow_one]
      _ ≤ B ^ q⁻¹ := ENNReal.rpow_le_rpow hrpow_le (inv_nonneg.mpr hq.le)
  calc
    stolzOpenMaximalE β F θ ^ q ≤ (B ^ q⁻¹) ^ q := ENNReal.rpow_le_rpow hle_inv hq.le
    _ = B := by rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one]

/-- **1D Stolz maximal inequality** in $L^s(\mathbb{T})$ for all `s > 0` and `0 ≤ β`. -/
theorem lintegral_stolzOpenMaximalE_rpow_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {F : ℂ → H}
    (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1))
    (hF_cont : ContinuousOn F (Metric.closedBall (0 : ℂ) 1))
    {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 < s) :
    ∫⁻ θ, stolzOpenMaximalE β F θ ^ s ∂unitCircleMeasure ≤
      ENNReal.ofReal (131072 * (1 + 2 * β) ^ 4) *
        ∫⁻ θ, ‖F (circleChar θ)‖ₑ ^ s ∂unitCircleMeasure := by
  set q : ℝ := s / 2
  have hq : 0 < q := half_pos hs
  have hg_meas : AEMeasurable (fun ψ : AddCircle (1 : ℝ) ↦ ‖F (circleChar ψ)‖ₑ ^ q)
      unitCircleMeasure :=
    (((hF_cont.comp_continuous continuous_circleChar fun _ ↦ by simp).eNorm).measurable.pow_const
      q).aemeasurable
  set C₁ : ℝ := 16 * (1 + 2 * β) ^ 2
  have hpt : ∀ θ : AddCircle (1 : ℝ),
      stolzOpenMaximalE β F θ ^ s ≤
        ENNReal.ofReal (C₁ ^ 2) * TauCeti.uncenteredMaximalFunction unitCircleMeasure
          (fun ψ ↦ ‖F (circleChar ψ)‖ₑ ^ q) θ ^ (2 : ℝ) := fun θ ↦ by
    have hs2 : s = q * 2 := by dsimp [q]; ring
    rw [hs2, ENNReal.rpow_mul]
    calc
      (stolzOpenMaximalE β F θ ^ q) ^ (2 : ℝ)
          ≤ (ENNReal.ofReal C₁ * TauCeti.uncenteredMaximalFunction unitCircleMeasure
              (fun ψ ↦ ‖F (circleChar ψ)‖ₑ ^ q) θ) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow
              (stolzOpenMaximalE_rpow_le_uncenteredMaximal hF_diff hF_cont hβ hq θ)
              zero_le_two
      _ = ENNReal.ofReal (C₁ ^ 2) * TauCeti.uncenteredMaximalFunction unitCircleMeasure
            (fun ψ ↦ ‖F (circleChar ψ)‖ₑ ^ q) θ ^ (2 : ℝ) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ENNReal.rpow_two,
              ← ENNReal.ofReal_pow (by positivity)]
  have hM2 := lintegral_rpow_uncenteredMaximal_circle_le hg_meas one_lt_two
  have hrhs_eq : (fun ψ : AddCircle (1 : ℝ) ↦ (‖F (circleChar ψ)‖ₑ ^ q) ^ (2 : ℝ)) =
      fun ψ ↦ ‖F (circleChar ψ)‖ₑ ^ s := by
    funext ψ; rw [← ENNReal.rpow_mul, show q * 2 = s by dsimp [q]; ring]
  rw [hrhs_eq] at hM2
  calc
    ∫⁻ θ, stolzOpenMaximalE β F θ ^ s ∂unitCircleMeasure
        ≤ ∫⁻ θ, ENNReal.ofReal (C₁ ^ 2) * TauCeti.uncenteredMaximalFunction unitCircleMeasure
            (fun ψ ↦ ‖F (circleChar ψ)‖ₑ ^ q) θ ^ (2 : ℝ) ∂unitCircleMeasure :=
          lintegral_mono hpt
    _ = ENNReal.ofReal (C₁ ^ 2) * ∫⁻ θ, TauCeti.uncenteredMaximalFunction unitCircleMeasure
          (fun ψ ↦ ‖F (circleChar ψ)‖ₑ ^ q) θ ^ (2 : ℝ) ∂unitCircleMeasure :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C₁ ^ 2) *
          (ENNReal.ofReal ((2 : ℝ) * 2 ^ (2 : ℝ) / (2 - 1)) * (2 : ℝ≥0∞) ^ 6 *
            ∫⁻ θ, ‖F (circleChar θ)‖ₑ ^ s ∂unitCircleMeasure) :=
          mul_le_mul_right hM2 _
    _ = ENNReal.ofReal (131072 * (1 + 2 * β) ^ 4) *
          ∫⁻ θ, ‖F (circleChar θ)‖ₑ ^ s ∂unitCircleMeasure := by
          rw [← mul_assoc]
          congr 1
          have h8 : (2 : ℝ) * 2 ^ (2 : ℝ) / (2 - 1) = 8 := by norm_num
          have h64 : (2 : ℝ≥0∞) ^ 6 = ENNReal.ofReal 64 := by norm_num
          rw [h8, h64, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp [C₁]; ring

end OneDimStolz

end PolydiscHardyMaximal

namespace PolydiscHardy

open PolydiscHardyCore PolydiscHardyMaximal

/-! ### 2. Product Stolz Maximal Inequality on $\mathbb{T}^d$ -/

section ProductStolzMaximal

/-- The open product Stolz region in `unitPolydisc d` with vertex `θ : Fin d → AddCircle (1 : ℝ)`
and aperture tuple `β : Fin d → ℝ`:
`{w ∈ unitPolydisc d | ∀ i, ‖w i - circleChar (θ i)‖ < β i * (1 - ‖w i‖)}`. -/
def productStolzCone {d : ℕ} (β : Fin d → ℝ) (θ : Fin d → AddCircle (1 : ℝ)) :
    Set (Fin d → ℂ) :=
  {w ∈ unitPolydisc d | ∀ i, ‖w i - circleChar (θ i)‖ < β i * (1 - ‖w i‖)}

theorem productStolzCone_def {d : ℕ} (β : Fin d → ℝ) (θ : Fin d → AddCircle (1 : ℝ)) :
    productStolzCone β θ =
      {w ∈ unitPolydisc d | ∀ i, ‖w i - circleChar (θ i)‖ < β i * (1 - ‖w i‖)} :=
  rfl

@[simp, grind =]
theorem mem_productStolzCone_iff {d : ℕ} {β : Fin d → ℝ} {θ : Fin d → AddCircle (1 : ℝ)}
    {w : Fin d → ℂ} :
    w ∈ productStolzCone β θ ↔
      w ∈ unitPolydisc d ∧ ∀ i, ‖w i - circleChar (θ i)‖ < β i * (1 - ‖w i‖) :=
  Iff.rfl

/-- Extended-nonnegative product Stolz maximal function on `Fin d → AddCircle (1 : ℝ)`:
`N_β(F)(θ) = sup_{w ∈ productStolzCone β θ} ‖F w‖ₑ`. -/
noncomputable def productStolzMaximalE {d : ℕ} (β : Fin d → ℝ) (F : (Fin d → ℂ) → ℂ)
    (θ : Fin d → AddCircle (1 : ℝ)) : ℝ≥0∞ :=
  ⨆ w ∈ productStolzCone β θ, ‖F w‖ₑ

theorem enorm_apply_le_productStolzMaximalE {d : ℕ} {β : Fin d → ℝ} (F : (Fin d → ℂ) → ℂ)
    {θ : Fin d → AddCircle (1 : ℝ)} {w : Fin d → ℂ} (hw : w ∈ productStolzCone β θ) :
    ‖F w‖ₑ ≤ productStolzMaximalE β F θ :=
  le_iSup₂_of_le w hw le_rfl

/-- Lower semicontinuity and Borel measurability of `productStolzMaximalE`. -/
theorem measurable_productStolzMaximalE {d : ℕ} (β : Fin d → ℝ) (F : (Fin d → ℂ) → ℂ) :
    Measurable (productStolzMaximalE β F) := by
  refine measurable_of_Ioi fun lam ↦ IsOpen.measurableSet ?_
  have heq : productStolzMaximalE β F ⁻¹' Set.Ioi lam =
      ⋃ (w : Fin d → ℂ) (_ : w ∈ unitPolydisc d) (_ : lam < ‖F w‖ₑ),
        ⋂ i : Fin d, {θ : Fin d → AddCircle (1 : ℝ) |
          ‖w i - circleChar (θ i)‖ < β i * (1 - ‖w i‖)} := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_Ioi, productStolzMaximalE, lt_iSup_iff,
      mem_productStolzCone_iff, exists_prop, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
    tauto
  rw [heq]
  refine isOpen_iUnion fun w ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
    isOpen_iInter_of_finite fun (i : Fin d) ↦ ?_
  exact isOpen_lt ((continuous_const.sub (continuous_circleChar.comp (continuous_apply i))).norm)
    continuous_const

/-- Poly-radial point at `r ∈ [0, 1)^d` lies in `productStolzCone β θ` for every `β` with
`1 < β i`. -/
theorem polydiscRadialPoint_mem_productStolzCone {d : ℕ} {β : Fin d → ℝ}
    (hβ : ∀ i, 1 < β i) {r : Fin d → ℝ} (hr : ∀ i, r i ∈ Set.Ico (0 : ℝ) 1)
    (θ : Fin d → AddCircle (1 : ℝ)) :
    polydiscRadialPoint r θ ∈ productStolzCone β θ := by
  refine ⟨polydiscRadialPoint_mem_unitPolydisc hr θ, fun i ↦ ?_⟩
  rw [polydiscRadialPoint_apply, ← circleChar_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (hr i).1, norm_circleChar, mul_one]
  have hsub : (r i : ℂ) * circleChar (θ i) - circleChar (θ i) =
      ((-(1 - r i) : ℝ) : ℂ) * circleChar (θ i) := by push_cast; ring
  have h1ri : 0 < 1 - r i := sub_pos.mpr (hr i).2
  rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg h1ri.le,
    norm_circleChar, mul_one]
  exact lt_mul_of_one_lt_left h1ri (hβ i)

private lemma lintegral_productStolzMaximalE_rpow_le_of_ball {d : ℕ} {R : ℝ} (hR : 1 < R)
    {F : (Fin d → ℂ) → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Set.univ.pi fun _ : Fin d ↦ Metric.ball (0 : ℂ) R))
    {β : Fin d → ℝ} (hβ : ∀ i, 0 ≤ β i) {s : ℝ} (hs : 0 < s) :
    ∫⁻ θ, productStolzMaximalE β F θ ^ s ∂polydiscTorusMeasure d ≤
      (∏ i : Fin d, ENNReal.ofReal (131072 * (1 + 2 * β i) ^ 4)) *
        ∫⁻ θ, ‖F (polydiscRadialPoint (fun _ ↦ 1) θ)‖ₑ ^ s ∂polydiscTorusMeasure d := by
  induction d with
  | zero =>
    rw [Fin.prod_univ_zero, one_mul]
    refine lintegral_mono fun θ ↦ ?_
    have hcone : productStolzCone β θ = {0} := by
      ext w
      simp only [mem_productStolzCone_iff, mem_unitPolydisc_iff, Set.mem_singleton_iff]
      exact ⟨fun _ ↦ Subsingleton.elim w 0, fun _ ↦ ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
    have hrad0 : polydiscRadialPoint (fun _ : Fin 0 ↦ (1 : ℝ)) θ = 0 := Subsingleton.elim _ 0
    have hsup : productStolzMaximalE β F θ = ‖F 0‖ₑ := by
      rw [productStolzMaximalE, hcone]
      simp only [iSup_singleton]
    rw [hsup, hrad0]
  | succ d ih =>
    have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    let μ' := polydiscTorusMeasure d
    let μ₀ := PolydiscHardyCore.unitCircleMeasure
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ AddCircle (1 : ℝ)) 0
    have hmp : MeasurePreserving e.symm (μ₀.prod μ') (polydiscTorusMeasure (d + 1)) := by
      dsimp only [μ₀, μ']
      rw [PolydiscHardyCore.unitCircleMeasure_def, polydiscTorusMeasure_def,
        polydiscTorusMeasure_def]
      exact (measurePreserving_piFinSuccAbove
        (fun _ : Fin (d + 1) ↦ @AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) 0).symm
    have hsymm_eq : ∀ p : AddCircle (1 : ℝ) × (Fin d → AddCircle (1 : ℝ)),
        e.symm p = Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) p.1 p.2 := fun p ↦ by
      ext i; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    have hq_pos : 0 < s / 2 := half_pos hs
    set q : ℝ := s / 2
    have hsub_closed : {z : Fin (d + 1) → ℂ | ∀ i, ‖z i‖ ≤ 1} ⊆
        Set.univ.pi fun _ : Fin (d + 1) ↦ Metric.ball (0 : ℂ) R := fun z hz i _ ↦ by
      simpa [Metric.mem_ball, dist_zero_right] using (hz i).trans_lt hR
    let G_sup : AddCircle (1 : ℝ) → (Fin d → AddCircle (1 : ℝ)) → ℝ≥0∞ := fun ψ₀ θ' ↦
      productStolzMaximalE (Fin.tail β) (fun w' ↦ F (Fin.cons (circleChar ψ₀) w')) θ'
    have hG_meas : Measurable (Function.uncurry G_sup) := by
      refine measurable_of_Ioi fun lam ↦ IsOpen.measurableSet ?_
      have heq : Function.uncurry G_sup ⁻¹' Set.Ioi lam =
          ⋃ (w' : Fin d → ℂ) (_ : w' ∈ unitPolydisc d),
            {p : AddCircle (1 : ℝ) × (Fin d → AddCircle (1 : ℝ)) |
              lam < ‖F (Fin.cons (circleChar p.1) w')‖ₑ} ∩
            {p : AddCircle (1 : ℝ) × (Fin d → AddCircle (1 : ℝ)) |
              ∀ j : Fin d, ‖w' j - circleChar (p.2 j)‖ < β j.succ * (1 - ‖w' j‖)} := by
        ext ⟨ψ₀, θ'⟩
        simp only [Set.mem_preimage, Set.mem_Ioi, Function.uncurry, G_sup, productStolzMaximalE,
          lt_iSup_iff, mem_productStolzCone_iff, exists_prop, Set.mem_iUnion, Set.mem_inter_iff,
          Set.mem_ofPred_eq]
        constructor
        · rintro ⟨w', ⟨hw', hcone⟩, hlt⟩
          exact ⟨w', hw', hlt, hcone⟩
        · rintro ⟨w', hw', hlt, hcone⟩
          exact ⟨w', ⟨hw', hcone⟩, hlt⟩
      rw [heq]
      refine isOpen_iUnion fun w' ↦ isOpen_iUnion fun hw' ↦ IsOpen.inter ?_ ?_
      · have hcont_w' : Continuous fun p : AddCircle (1 : ℝ) × (Fin d → AddCircle (1 : ℝ)) ↦
            ‖F (Fin.cons (circleChar p.1) w')‖ₑ := by
          refine Continuous.eNorm ?_
          refine hF_diff.continuousOn.comp_continuous ?_ fun p i _ ↦ ?_
          · exact continuous_pi fun i ↦ Fin.cases
              (continuous_circleChar.comp continuous_fst) (fun j ↦ continuous_const) i
          · refine Fin.cases ?_ (fun j ↦ ?_) i
            · simpa [Metric.mem_ball, dist_zero_right, norm_circleChar] using hR
            · simpa [Metric.mem_ball, dist_zero_right] using
                (mem_unitPolydisc_iff.mp hw' j).trans hR
        exact isOpen_lt continuous_const hcont_w'
      · have hpi_eq : {p : AddCircle (1 : ℝ) × (Fin d → AddCircle (1 : ℝ)) |
            ∀ j : Fin d, ‖w' j - circleChar (p.2 j)‖ < β j.succ * (1 - ‖w' j‖)} =
            ⋂ j : Fin d, {p : AddCircle (1 : ℝ) × (Fin d → AddCircle (1 : ℝ)) |
              ‖w' j - circleChar (p.2 j)‖ < β j.succ * (1 - ‖w' j‖)} := by
          ext p; simp
        rw [hpi_eq]
        refine isOpen_iInter_of_finite fun j ↦ ?_
        exact isOpen_lt
          ((continuous_const.sub (continuous_circleChar.comp
            ((continuous_apply j).comp continuous_snd))).norm)
          continuous_const
    set C₀ : ℝ := 16 * (1 + 2 * β 0) ^ 2
    have hpt_max : ∀ (θ₀ : AddCircle (1 : ℝ)) (θ' : Fin d → AddCircle (1 : ℝ)),
        productStolzMaximalE β F (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) θ₀ θ') ^ q ≤
          ENNReal.ofReal C₀ *
            TauCeti.uncenteredMaximalFunction unitCircleMeasure
              (fun ψ₀ ↦ G_sup ψ₀ θ' ^ q) θ₀ := by
      intro θ₀ θ'
      set B_rhs : ℝ≥0∞ := ENNReal.ofReal C₀ *
        TauCeti.uncenteredMaximalFunction unitCircleMeasure (fun ψ₀ ↦ G_sup ψ₀ θ' ^ q) θ₀
      have hle_inv : productStolzMaximalE β F
          (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) θ₀ θ') ≤ B_rhs ^ q⁻¹ := by
        refine iSup₂_le fun w hw ↦ ?_
        let w₀ : ℂ := w 0
        let w' : Fin d → ℂ := Fin.tail w
        have hw_cons : Fin.cons w₀ w' = w := Fin.cons_self_tail w
        have hw_unit : ∀ i, ‖w i‖ < 1 := mem_unitPolydisc_iff.mp hw.1
        have hw₀ : ‖w₀‖ < 1 := hw_unit 0
        have hst₀ : ‖w₀ - circleChar θ₀‖ < β 0 * (1 - ‖w₀‖) := by simpa using hw.2 0
        have hw'_cone : w' ∈ productStolzCone (Fin.tail β) θ' :=
          ⟨mem_unitPolydisc_iff.mpr fun j ↦ hw_unit j.succ, fun j ↦ by
            simpa [Fin.tail, w'] using hw.2 j.succ⟩
        have hslice_ball : DifferentiableOn ℂ (fun z₀ : ℂ ↦ F (Fin.cons z₀ w'))
            (Metric.ball (0 : ℂ) R) := by
          refine hF_diff.comp (differentiable_pi.mpr fun i ↦
            Fin.cases differentiable_id (fun j ↦ differentiable_const (w' j)) i).differentiableOn
            ?_
          intro z₀ hz₀ i _
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · exact hz₀
          · simpa [Fin.tail, w', Metric.mem_ball, dist_zero_right] using (hw_unit j.succ).trans hR
        have hslice_diff : DifferentiableOn ℂ (fun z₀ : ℂ ↦ F (Fin.cons z₀ w'))
            (Metric.ball (0 : ℂ) 1) :=
          hslice_ball.mono (Metric.ball_subset_ball hR.le)
        have hslice_cont : ContinuousOn (fun z₀ : ℂ ↦ F (Fin.cons z₀ w'))
            (Metric.closedBall (0 : ℂ) 1) :=
          hslice_ball.continuousOn.mono (Metric.closedBall_subset_ball hR)
        have h1d := stolzOpenMaximalE_rpow_le_uncenteredMaximal hslice_diff hslice_cont
          (hβ 0) hq_pos θ₀
        have hw₀_le_stolz : ‖F w‖ₑ ≤ stolzOpenMaximalE (β 0) (fun z₀ ↦ F (Fin.cons z₀ w')) θ₀ := by
          rw [← hw_cons]
          exact le_iSup_of_le w₀ (le_iSup_of_le hw₀ (le_iSup_of_le hst₀ le_rfl))
        have hmono_max :
            TauCeti.uncenteredMaximalFunction unitCircleMeasure
              (fun ψ₀ ↦ ‖F (Fin.cons (circleChar ψ₀) w')‖ₑ ^ q) θ₀ ≤
            TauCeti.uncenteredMaximalFunction unitCircleMeasure
              (fun ψ₀ ↦ G_sup ψ₀ θ' ^ q) θ₀ := by
          refine TauCeti.uncenteredMaximalFunction_mono_ae (Eventually.of_forall fun ψ₀ ↦ ?_)
          dsimp only [G_sup]
          simpa using ENNReal.rpow_le_rpow
            (enorm_apply_le_productStolzMaximalE
              (fun w'' : Fin d → ℂ ↦ F (Fin.cons (circleChar ψ₀) w'')) hw'_cone) hq_pos.le
        have hrpow_le : ‖F w‖ₑ ^ q ≤ B_rhs :=
          (ENNReal.rpow_le_rpow hw₀_le_stolz hq_pos.le).trans
            (h1d.trans (mul_le_mul_right hmono_max _))
        calc
          ‖F w‖ₑ = (‖F w‖ₑ ^ q) ^ q⁻¹ := by
            rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hq_pos.ne', ENNReal.rpow_one]
          _ ≤ B_rhs ^ q⁻¹ := ENNReal.rpow_le_rpow hrpow_le (inv_nonneg.mpr hq_pos.le)
      calc
        productStolzMaximalE β F (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) θ₀ θ') ^ q
            ≤ (B_rhs ^ q⁻¹) ^ q := ENNReal.rpow_le_rpow hle_inv hq_pos.le
        _ = B_rhs := by rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hq_pos.ne', ENNReal.rpow_one]
    have hpt_s : ∀ (θ₀ : AddCircle (1 : ℝ)) (θ' : Fin d → AddCircle (1 : ℝ)),
        productStolzMaximalE β F (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) θ₀ θ') ^ s ≤
          ENNReal.ofReal (C₀ ^ 2) *
            TauCeti.uncenteredMaximalFunction unitCircleMeasure
              (fun ψ₀ ↦ G_sup ψ₀ θ' ^ q) θ₀ ^ (2 : ℝ) := fun θ₀ θ' ↦ by
      have hs2 : s = q * 2 := by dsimp [q]; ring
      rw [hs2, ENNReal.rpow_mul]
      calc
        (productStolzMaximalE β F (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) θ₀ θ') ^ q) ^ (2 : ℝ)
            ≤ (ENNReal.ofReal C₀ *
                TauCeti.uncenteredMaximalFunction unitCircleMeasure
                  (fun ψ₀ ↦ G_sup ψ₀ θ' ^ q) θ₀) ^ (2 : ℝ) :=
              ENNReal.rpow_le_rpow (hpt_max θ₀ θ') zero_le_two
        _ = ENNReal.ofReal (C₀ ^ 2) *
              TauCeti.uncenteredMaximalFunction unitCircleMeasure
                (fun ψ₀ ↦ G_sup ψ₀ θ' ^ q) θ₀ ^ (2 : ℝ) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ENNReal.rpow_two,
                ← ENNReal.ofReal_pow (by positivity)]
    have hm_prod : Measurable (fun p : AddCircle (1 : ℝ) × (Fin d → AddCircle (1 : ℝ)) ↦
        productStolzMaximalE β F (e.symm p) ^ s) :=
      ((measurable_productStolzMaximalE β F).comp e.symm.measurable).pow_const s
    have hm_rhs_slice : ∀ θ' : Fin d → AddCircle (1 : ℝ),
        ∫⁻ θ₀ : AddCircle (1 : ℝ),
          TauCeti.uncenteredMaximalFunction unitCircleMeasure
            (fun ψ₀ ↦ G_sup ψ₀ θ' ^ q) θ₀ ^ (2 : ℝ) ∂μ₀ ≤
          ENNReal.ofReal 512 * ∫⁻ ψ₀ : AddCircle (1 : ℝ), G_sup ψ₀ θ' ^ s ∂μ₀ := fun θ' ↦ by
      have hg_meas : AEMeasurable (fun ψ₀ : AddCircle (1 : ℝ) ↦ G_sup ψ₀ θ' ^ q) μ₀ :=
        ((hG_meas.comp (measurable_id.prodMk measurable_const)).pow_const q).aemeasurable
      have hM2 := lintegral_rpow_uncenteredMaximal_circle_le hg_meas one_lt_two
      have hrhs_eq : (fun ψ₀ : AddCircle (1 : ℝ) ↦ (G_sup ψ₀ θ' ^ q) ^ (2 : ℝ)) =
          fun ψ₀ ↦ G_sup ψ₀ θ' ^ s := by
        funext ψ₀; rw [← ENNReal.rpow_mul, show q * 2 = s by dsimp [q]; ring]
      rw [hrhs_eq] at hM2
      refine hM2.trans_eq ?_
      congr 1
      have h8 : (2 : ℝ) * 2 ^ (2 : ℝ) / (2 - 1) = 8 := by norm_num
      have h64 : (2 : ℝ≥0∞) ^ 6 = ENNReal.ofReal 64 := by norm_num
      rw [h8, h64, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    have hsplit_lhs :
        ∫⁻ θ, productStolzMaximalE β F θ ^ s ∂polydiscTorusMeasure (d + 1) =
          ∫⁻ θ' : Fin d → AddCircle (1 : ℝ), ∫⁻ θ₀ : AddCircle (1 : ℝ),
            productStolzMaximalE β F (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) θ₀ θ') ^ s
            ∂μ₀ ∂μ' := by
      rw [← hmp.lintegral_comp_emb e.symm.measurableEmbedding,
        MeasureTheory.lintegral_prod_symm _ hm_prod.aemeasurable]
      refine lintegral_congr fun θ' ↦ lintegral_congr fun θ₀ ↦ ?_
      rw [hsymm_eq (θ₀, θ')]
    have hsplit_rhs :
        ∫⁻ θ, ‖F (polydiscRadialPoint (fun _ ↦ 1) θ)‖ₑ ^ s ∂polydiscTorusMeasure (d + 1) =
          ∫⁻ ψ₀ : AddCircle (1 : ℝ), ∫⁻ θ' : Fin d → AddCircle (1 : ℝ),
            ‖F (Fin.cons (circleChar ψ₀)
              (polydiscRadialPoint (fun _ ↦ 1) θ'))‖ₑ ^ s ∂μ' ∂μ₀ := by
      have hcontF : Continuous (fun θ : Fin (d + 1) → AddCircle (1 : ℝ) ↦
          ‖F (polydiscRadialPoint (fun _ ↦ 1) θ)‖ₑ ^ s) :=
        ENNReal.continuous_rpow_const.comp
          ((hF_diff.continuousOn.mono hsub_closed).comp_continuous
            (continuous_polydiscRadialPoint _)
            fun θ i ↦ by rw [norm_polydiscRadialPoint_apply, abs_one]).eNorm
      rw [← hmp.lintegral_comp_emb e.symm.measurableEmbedding]
      have hprod := MeasureTheory.lintegral_prod (μ := μ₀) (ν := μ')
        (fun p : AddCircle (1 : ℝ) × (Fin d → AddCircle (1 : ℝ)) ↦
          ‖F (polydiscRadialPoint (fun _ ↦ 1) (e.symm p))‖ₑ ^ s)
        (hcontF.measurable.comp e.symm.measurable).aemeasurable
      rw [hprod]
      refine lintegral_congr fun ψ₀ ↦ lintegral_congr fun θ' ↦ ?_
      have h1_cons : (fun _ : Fin (d + 1) ↦ (1 : ℝ)) = Fin.cons (α := fun _ ↦ ℝ) 1 (fun _ ↦ 1) := by
        ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      rw [hsymm_eq (ψ₀, θ'), h1_cons, polydiscRadialPoint_cons, Complex.ofReal_one, one_mul]
    have hG_s_meas : Measurable (fun p : AddCircle (1 : ℝ) × (Fin d → AddCircle (1 : ℝ)) ↦
        G_sup p.1 p.2 ^ s) :=
      hG_meas.pow_const s
    have hconst0 : ENNReal.ofReal (C₀ ^ 2) * ENNReal.ofReal 512 =
        ENNReal.ofReal (131072 * (1 + 2 * β 0) ^ 4) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp [C₀]; ring
    set K_tail : ℝ≥0∞ := ∏ j : Fin d, ENNReal.ofReal (131072 * (1 + 2 * β j.succ) ^ 4)
    have hK_tail_ne_top : K_tail ≠ ⊤ := ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top
    calc
      ∫⁻ θ, productStolzMaximalE β F θ ^ s ∂polydiscTorusMeasure (d + 1)
          = ∫⁻ θ', ∫⁻ θ₀, productStolzMaximalE β F
              (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) θ₀ θ') ^ s ∂μ₀ ∂μ' := hsplit_lhs
      _ ≤ ∫⁻ θ', ∫⁻ θ₀, ENNReal.ofReal (C₀ ^ 2) *
              TauCeti.uncenteredMaximalFunction unitCircleMeasure
                (fun ψ₀ ↦ G_sup ψ₀ θ' ^ q) θ₀ ^ (2 : ℝ) ∂μ₀ ∂μ' :=
            lintegral_mono fun θ' ↦ lintegral_mono fun θ₀ ↦ hpt_s θ₀ θ'
      _ = ∫⁻ θ', ENNReal.ofReal (C₀ ^ 2) * ∫⁻ θ₀,
              TauCeti.uncenteredMaximalFunction unitCircleMeasure
                (fun ψ₀ ↦ G_sup ψ₀ θ' ^ q) θ₀ ^ (2 : ℝ) ∂μ₀ ∂μ' := by
            refine lintegral_congr fun θ' ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (C₀ ^ 2) * ∫⁻ θ', ∫⁻ θ₀,
              TauCeti.uncenteredMaximalFunction unitCircleMeasure
                (fun ψ₀ ↦ G_sup ψ₀ θ' ^ q) θ₀ ^ (2 : ℝ) ∂μ₀ ∂μ' :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C₀ ^ 2) * ∫⁻ θ', ENNReal.ofReal 512 *
              ∫⁻ ψ₀, G_sup ψ₀ θ' ^ s ∂μ₀ ∂μ' :=
            mul_le_mul_right (lintegral_mono hm_rhs_slice) _
      _ = ENNReal.ofReal (131072 * (1 + 2 * β 0) ^ 4) *
              ∫⁻ θ', ∫⁻ ψ₀, G_sup ψ₀ θ' ^ s ∂μ₀ ∂μ' := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, hconst0]
      _ = ENNReal.ofReal (131072 * (1 + 2 * β 0) ^ 4) *
              ∫⁻ ψ₀, ∫⁻ θ', G_sup ψ₀ θ' ^ s ∂μ' ∂μ₀ := by
            congr 1
            rw [← MeasureTheory.lintegral_prod_symm _ hG_s_meas.aemeasurable,
              ← MeasureTheory.lintegral_prod _ hG_s_meas.aemeasurable]
      _ ≤ ENNReal.ofReal (131072 * (1 + 2 * β 0) ^ 4) *
              ∫⁻ ψ₀, K_tail * ∫⁻ θ',
                ‖F (Fin.cons (circleChar ψ₀)
                  (polydiscRadialPoint (fun _ ↦ 1) θ'))‖ₑ ^ s ∂μ' ∂μ₀ := by
            refine mul_le_mul_right (lintegral_mono fun ψ₀ ↦ ?_) _
            have hslice_d : DifferentiableOn ℂ
                (fun w' : Fin d → ℂ ↦ F (Fin.cons (circleChar ψ₀) w'))
                (Set.univ.pi fun _ : Fin d ↦ Metric.ball (0 : ℂ) R) := by
              refine hF_diff.comp (differentiable_pi.mpr fun i ↦
                Fin.cases (differentiable_const (circleChar ψ₀))
                  differentiable_apply i).differentiableOn ?_
              intro w' hw' i _
              refine Fin.cases ?_ (fun j ↦ hw' j trivial) i
              simpa [Metric.mem_ball, dist_zero_right, norm_circleChar] using hR
            exact ih hslice_d fun j ↦ hβ j.succ
      _ = (∏ i : Fin (d + 1), ENNReal.ofReal (131072 * (1 + 2 * β i) ^ 4)) *
              ∫⁻ θ, ‖F (polydiscRadialPoint (fun _ ↦ 1) θ)‖ₑ ^ s ∂polydiscTorusMeasure (d + 1) := by
            rw [lintegral_const_mul' _ _ hK_tail_ne_top, ← mul_assoc,
              Fin.prod_univ_succ
                (fun i : Fin (d + 1) ↦ ENNReal.ofReal (131072 * (1 + 2 * β i) ^ 4)),
              hsplit_rhs]

/-- **Iterated product Stolz maximal inequality** on the closed polydisc: for every `F`
holomorphic on `unitPolydisc d` and continuous on `{z | ∀ i, ‖z i‖ ≤ 1}`, every `s > 0`, and
every `β : Fin d → ℝ` with `0 ≤ β i`,
`∫⁻ θ, productStolzMaximalE β F θ ^ s ∂polydiscTorusMeasure d ≤
  (∏ i, ENNReal.ofReal (131072 * (1 + 2 * β i) ^ 4)) *
    ∫⁻ θ, ‖F (polydiscRadialPoint 1 θ)‖ₑ ^ s ∂polydiscTorusMeasure d`. -/
theorem lintegral_productStolzMaximalE_rpow_le_of_continuousOn {d : ℕ}
    {F : (Fin d → ℂ) → ℂ} (hF_diff : DifferentiableOn ℂ F (unitPolydisc d))
    (hF_cont : ContinuousOn F {z : Fin d → ℂ | ∀ i, ‖z i‖ ≤ 1})
    {β : Fin d → ℝ} (hβ : ∀ i, 0 ≤ β i) {s : ℝ} (hs : 0 < s) :
    ∫⁻ θ, productStolzMaximalE β F θ ^ s ∂polydiscTorusMeasure d ≤
      (∏ i : Fin d, ENNReal.ofReal (131072 * (1 + 2 * β i) ^ 4)) *
        ∫⁻ θ, ‖F (polydiscRadialPoint (fun _ ↦ 1) θ)‖ₑ ^ s ∂polydiscTorusMeasure d := by
  let ρ : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 2)
  have hρ_pos : ∀ m : ℕ, 0 < ρ m := fun m ↦ by
    have h1 : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp [ρ]; linarith
  have hρ_lt1 : ∀ m : ℕ, ρ m < 1 := fun m ↦ by
    have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    dsimp [ρ]; linarith
  have hρ_tend : Tendsto ρ atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).congr fun m ↦ by
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    simpa only [ρ, sub_zero] using tendsto_const_nhds.sub h1
  let Fm : ℕ → (Fin d → ℂ) → ℂ := fun m z ↦ F (fun i ↦ (ρ m : ℂ) * z i)
  have hstep : ∀ m : ℕ,
      ∫⁻ θ, productStolzMaximalE β (Fm m) θ ^ s ∂polydiscTorusMeasure d ≤
        (∏ i : Fin d, ENNReal.ofReal (131072 * (1 + 2 * β i) ^ 4)) *
          ∫⁻ θ, ‖Fm m (polydiscRadialPoint (fun _ ↦ 1) θ)‖ₑ ^ s ∂polydiscTorusMeasure d := by
    intro m
    have hR : 1 < (ρ m)⁻¹ := (one_lt_inv₀ (hρ_pos m)).mpr (hρ_lt1 m)
    have hFm_diff : DifferentiableOn ℂ (Fm m)
        (Set.univ.pi fun _ : Fin d ↦ Metric.ball (0 : ℂ) (ρ m)⁻¹) := by
      refine hF_diff.comp (differentiable_pi.mpr fun i ↦
        (differentiable_const _).mul (differentiable_apply i)).differentiableOn ?_
      intro z hz
      refine mem_unitPolydisc_iff.mpr fun i ↦ ?_
      have hzi : ‖z i‖ < (ρ m)⁻¹ := by simpa [Metric.mem_ball, dist_zero_right] using hz i trivial
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_pos m).le]
      exact (mul_lt_mul_of_pos_left hzi (hρ_pos m)).trans_eq (mul_inv_cancel₀ (hρ_pos m).ne')
    exact lintegral_productStolzMaximalE_rpow_le_of_ball hR hFm_diff hβ hs
  have hlim_pt : ∀ θ : Fin d → AddCircle (1 : ℝ),
      productStolzMaximalE β F θ ^ s ≤
        liminf (fun m : ℕ ↦ productStolzMaximalE β (Fm m) θ ^ s) atTop := fun θ ↦ by
    have hpow_le : ∀ w ∈ productStolzCone β θ,
        ‖F w‖ₑ ^ s ≤ liminf (fun m : ℕ ↦ productStolzMaximalE β (Fm m) θ ^ s) atTop := by
      intro w hw
      have harg : Tendsto (fun m : ℕ ↦ (fun i : Fin d ↦ (ρ m : ℂ) * w i)) atTop (𝓝 w) := by
        refine tendsto_pi_nhds.mpr fun i ↦ ?_
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hρ_tend).mul_const (w i)
      have htend : Tendsto (fun m : ℕ ↦ ‖Fm m w‖ₑ ^ s) atTop (𝓝 (‖F w‖ₑ ^ s)) := by
        have hFt := (hF_diff.continuousOn.continuousAt
          ((isOpen_unitPolydisc d).mem_nhds hw.1)).tendsto.comp harg
        exact (ENNReal.continuous_rpow_const.tendsto _).comp hFt.eNorm
      rw [← htend.liminf_eq]
      exact Filter.liminf_le_liminf (Eventually.of_forall fun m ↦
        ENNReal.rpow_le_rpow (enorm_apply_le_productStolzMaximalE (Fm m) hw) hs.le)
    have hsup_le : productStolzMaximalE β F θ ≤
        (liminf (fun m : ℕ ↦ productStolzMaximalE β (Fm m) θ ^ s) atTop) ^ s⁻¹ := by
      refine iSup₂_le fun w hw ↦ ?_
      calc
        ‖F w‖ₑ = (‖F w‖ₑ ^ s) ^ s⁻¹ := by
          rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hs.ne', ENNReal.rpow_one]
        _ ≤ (liminf (fun m : ℕ ↦ productStolzMaximalE β (Fm m) θ ^ s) atTop) ^ s⁻¹ :=
          ENNReal.rpow_le_rpow (hpow_le w hw) (inv_nonneg.mpr hs.le)
    calc
      productStolzMaximalE β F θ ^ s
          ≤ ((liminf (fun m : ℕ ↦ productStolzMaximalE β (Fm m) θ ^ s) atTop) ^ s⁻¹) ^ s :=
            ENNReal.rpow_le_rpow hsup_le hs.le
      _ = liminf (fun m : ℕ ↦ productStolzMaximalE β (Fm m) θ ^ s) atTop := by
            rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hs.ne', ENNReal.rpow_one]
  have hcompact : IsCompact {z : Fin d → ℂ | ∀ i, ‖z i‖ ≤ 1} := by
    have heq : {z : Fin d → ℂ | ∀ i, ‖z i‖ ≤ 1} =
        Set.univ.pi fun _ : Fin d ↦ Metric.closedBall (0 : ℂ) 1 := by
      ext z; simp [Metric.mem_closedBall, dist_zero_right]
    rw [heq]
    exact isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hF_cont
  set K_bnd : ℝ := (max M 0) ^ s
  have hrhs_tend : Tendsto
      (fun m : ℕ ↦ ∫⁻ θ, ‖Fm m (polydiscRadialPoint (fun _ ↦ 1) θ)‖ₑ ^ s ∂polydiscTorusMeasure d)
      atTop
      (𝓝 (∫⁻ θ, ‖F (polydiscRadialPoint (fun _ ↦ 1) θ)‖ₑ ^ s ∂polydiscTorusMeasure d)) := by
    have hcont_Fm : ∀ m : ℕ, Continuous (fun θ : Fin d → AddCircle (1 : ℝ) ↦
        ‖Fm m (polydiscRadialPoint (fun _ ↦ 1) θ)‖ ^ s) := fun m ↦ by
      refine (Continuous.norm ?_).rpow_const fun _ ↦ Or.inr hs.le
      refine hF_cont.comp_continuous (continuous_pi fun i ↦ continuous_const.mul
        ((continuous_apply i).comp (continuous_polydiscRadialPoint (fun _ ↦ 1)))) fun θ i ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_pos m).le,
        norm_polydiscRadialPoint_apply, abs_one, mul_one]
      exact (hρ_lt1 m).le
    have hcont_F : Continuous (fun θ : Fin d → AddCircle (1 : ℝ) ↦
        ‖F (polydiscRadialPoint (fun _ ↦ 1) θ)‖ ^ s) := by
      refine (Continuous.norm ?_).rpow_const fun _ ↦ Or.inr hs.le
      refine hF_cont.comp_continuous (continuous_polydiscRadialPoint (fun _ ↦ 1)) fun θ i ↦ ?_
      rw [norm_polydiscRadialPoint_apply, abs_one]
    have hEq_m : ∀ m : ℕ,
        ∫⁻ θ, ‖Fm m (polydiscRadialPoint (fun _ ↦ 1) θ)‖ₑ ^ s ∂polydiscTorusMeasure d =
          ENNReal.ofReal (∫ θ, ‖Fm m (polydiscRadialPoint (fun _ ↦ 1) θ)‖ ^ s
            ∂polydiscTorusMeasure d) := fun m ↦ by
      rw [ofReal_integral_eq_lintegral_ofReal
        ((hcont_Fm m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (Eventually.of_forall fun _ ↦ by dsimp only; positivity)]
      exact lintegral_congr fun θ ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hs.le]
    have hEq_F :
        ∫⁻ θ, ‖F (polydiscRadialPoint (fun _ ↦ 1) θ)‖ₑ ^ s ∂polydiscTorusMeasure d =
          ENNReal.ofReal (∫ θ, ‖F (polydiscRadialPoint (fun _ ↦ 1) θ)‖ ^ s
            ∂polydiscTorusMeasure d) := by
      rw [ofReal_integral_eq_lintegral_ofReal
        (hcont_F.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (Eventually.of_forall fun _ ↦ by dsimp only; positivity)]
      exact lintegral_congr fun θ ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hs.le]
    simp_rw [hEq_m]
    rw [hEq_F]
    refine ENNReal.tendsto_ofReal ?_
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ K_bnd)
      (fun m ↦ (hcont_Fm m).aestronglyMeasurable) (integrable_const K_bnd) ?_ ?_
    · intro m
      refine Eventually.of_forall fun θ ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) s)]
      have hmem : (fun i : Fin d ↦ (ρ m : ℂ) * polydiscRadialPoint (fun _ ↦ 1) θ i) ∈
          {z : Fin d → ℂ | ∀ i, ‖z i‖ ≤ 1} := fun i ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_pos m).le,
          norm_polydiscRadialPoint_apply, abs_one, mul_one]
        exact (hρ_lt1 m).le
      exact Real.rpow_le_rpow (_root_.norm_nonneg _) ((hM _ hmem).trans (le_max_left _ _)) hs.le
    · refine Eventually.of_forall fun θ ↦ ?_
      have harg : Tendsto (fun m : ℕ ↦
          (fun i : Fin d ↦ (ρ m : ℂ) * polydiscRadialPoint (fun _ ↦ 1) θ i)) atTop
          (𝓝[{z : Fin d → ℂ | ∀ i, ‖z i‖ ≤ 1}] (polydiscRadialPoint (fun _ ↦ 1) θ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun m i ↦ ?_)
        · refine tendsto_pi_nhds.mpr fun i ↦ ?_
          simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hρ_tend).mul_const
            (polydiscRadialPoint (fun _ ↦ 1) θ i)
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_pos m).le,
            norm_polydiscRadialPoint_apply, abs_one, mul_one]
          exact (hρ_lt1 m).le
      exact ((hF_cont (polydiscRadialPoint (fun _ ↦ 1) θ) fun i ↦ by
        rw [norm_polydiscRadialPoint_apply, abs_one]).tendsto.comp harg).norm.rpow_const
        (Or.inr hs.le)
  set K : ℝ≥0∞ := ∏ i : Fin d, ENNReal.ofReal (131072 * (1 + 2 * β i) ^ 4)
  have hK_ne_top : K ≠ ⊤ := ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top
  have hm_meas : ∀ m : ℕ, AEMeasurable (fun θ ↦ productStolzMaximalE β (Fm m) θ ^ s)
      (polydiscTorusMeasure d) := fun m ↦
    ((measurable_productStolzMaximalE β (Fm m)).pow_const s).aemeasurable
  calc
    ∫⁻ θ, productStolzMaximalE β F θ ^ s ∂polydiscTorusMeasure d
        ≤ ∫⁻ θ, liminf (fun m : ℕ ↦ productStolzMaximalE β (Fm m) θ ^ s) atTop
            ∂polydiscTorusMeasure d := lintegral_mono hlim_pt
    _ ≤ liminf (fun m : ℕ ↦ ∫⁻ θ, productStolzMaximalE β (Fm m) θ ^ s
            ∂polydiscTorusMeasure d) atTop :=
          lintegral_liminf_le' hm_meas
    _ ≤ liminf (fun m : ℕ ↦ K * ∫⁻ θ, ‖Fm m (polydiscRadialPoint (fun _ ↦ 1) θ)‖ₑ ^ s
            ∂polydiscTorusMeasure d) atTop :=
          Filter.liminf_le_liminf (Eventually.of_forall hstep)
    _ = K * ∫⁻ θ, ‖F (polydiscRadialPoint (fun _ ↦ 1) θ)‖ₑ ^ s ∂polydiscTorusMeasure d :=
          (ENNReal.Tendsto.const_mul hrhs_tend (Or.inr hK_ne_top)).liminf_eq

/-- **Global product Stolz maximal inequality** on `PolydiscHardy p d` (`0 < p < ∞`):
for any `β : Fin d → ℝ` (`∀ i, 0 ≤ β i`),
`∫⁻ θ, productStolzMaximalE β f θ ^ p ∂polydiscTorusMeasure d ≤
  (∏ i, ENNReal.ofReal (131072 * (1 + 2 * β i) ^ 4)) * ENNReal.ofReal (‖f‖ ^ p)`. -/
theorem lintegral_productStolzMaximalE_rpow_le {p : ℝ} [Fact (0 < p)] {d : ℕ}
    (f : PolydiscHardy p d) {β : Fin d → ℝ} (hβ : ∀ i, 0 ≤ β i) :
    ∫⁻ θ, productStolzMaximalE β f θ ^ p ∂polydiscTorusMeasure d ≤
      (∏ i : Fin d, ENNReal.ofReal (131072 * (1 + 2 * β i) ^ 4)) * ENNReal.ofReal (‖f‖ ^ p) := by
  have hp : 0 < p := Fact.out
  let ρ : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 2)
  have hρ_pos : ∀ m : ℕ, 0 < ρ m := fun m ↦ by
    have h1 : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp [ρ]; linarith
  have hρ_lt1 : ∀ m : ℕ, ρ m < 1 := fun m ↦ by
    have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    dsimp [ρ]; linarith
  have hρ_tend : Tendsto ρ atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).congr fun m ↦ by
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    simpa only [ρ, sub_zero] using tendsto_const_nhds.sub h1
  let Fm : ℕ → (Fin d → ℂ) → ℂ := fun m z ↦ f (fun i ↦ (ρ m : ℂ) * z i)
  have hstep : ∀ m : ℕ,
      ∫⁻ θ, productStolzMaximalE β (Fm m) θ ^ p ∂polydiscTorusMeasure d ≤
        (∏ i : Fin d, ENNReal.ofReal (131072 * (1 + 2 * β i) ^ 4)) *
          ENNReal.ofReal (‖f‖ ^ p) := by
    intro m
    have hR : 1 < (ρ m)⁻¹ := (one_lt_inv₀ (hρ_pos m)).mpr (hρ_lt1 m)
    have hFm_diff : DifferentiableOn ℂ (Fm m)
        (Set.univ.pi fun _ : Fin d ↦ Metric.ball (0 : ℂ) (ρ m)⁻¹) := by
      refine f.differentiableOn.comp (differentiable_pi.mpr fun i ↦
        (differentiable_const _).mul (differentiable_apply i)).differentiableOn ?_
      intro z hz
      refine mem_unitPolydisc_iff.mpr fun i ↦ ?_
      have hzi : ‖z i‖ < (ρ m)⁻¹ := by simpa [Metric.mem_ball, dist_zero_right] using hz i trivial
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_pos m).le]
      exact (mul_lt_mul_of_pos_left hzi (hρ_pos m)).trans_eq (mul_inv_cancel₀ (hρ_pos m).ne')
    have hball := lintegral_productStolzMaximalE_rpow_le_of_ball hR hFm_diff hβ hp
    refine hball.trans (mul_le_mul_right ?_ _)
    have hm_mem : ∀ _ : Fin d, ρ m ∈ Set.Ico (0 : ℝ) 1 := fun _ ↦ ⟨(hρ_pos m).le, hρ_lt1 m⟩
    have hcongr : (∫⁻ θ, ‖Fm m (polydiscRadialPoint (fun _ ↦ 1) θ)‖ₑ ^ p
        ∂polydiscTorusMeasure d) = ENNReal.ofReal (polydiscRadialMean p f (fun _ ↦ ρ m)) := by
      have hcont : Continuous (fun θ : Fin d → AddCircle (1 : ℝ) ↦
          ‖f (polydiscRadialPoint (fun _ ↦ ρ m) θ)‖ ^ p) :=
        ((f.continuousOn.comp_continuous (continuous_polydiscRadialPoint _)
          (polydiscRadialPoint_mem_unitPolydisc hm_mem)).norm).rpow_const fun _ ↦ Or.inr hp.le
      rw [polydiscRadialMean_def, ofReal_integral_eq_lintegral_ofReal
        (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (Eventually.of_forall fun _ ↦ by dsimp only; positivity)]
      refine lintegral_congr fun θ ↦ ?_
      have hpt : (fun i : Fin d ↦ (ρ m : ℂ) * polydiscRadialPoint (fun _ ↦ 1) θ i) =
          polydiscRadialPoint (fun _ ↦ ρ m) θ := by
        ext i; simp [polydiscRadialPoint_apply]
      dsimp only [Fm]
      rw [hpt, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp.le]
    rw [hcongr]
    exact ENNReal.ofReal_le_ofReal (polydiscRadialMean_le_norm_rpow f hm_mem)
  have hlim_pt : ∀ θ : Fin d → AddCircle (1 : ℝ),
      productStolzMaximalE β f θ ^ p ≤
        liminf (fun m : ℕ ↦ productStolzMaximalE β (Fm m) θ ^ p) atTop := fun θ ↦ by
    have hpow_le : ∀ w ∈ productStolzCone β θ,
        ‖f w‖ₑ ^ p ≤ liminf (fun m : ℕ ↦ productStolzMaximalE β (Fm m) θ ^ p) atTop := by
      intro w hw
      have harg : Tendsto (fun m : ℕ ↦ (fun i : Fin d ↦ (ρ m : ℂ) * w i)) atTop (𝓝 w) := by
        refine tendsto_pi_nhds.mpr fun i ↦ ?_
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hρ_tend).mul_const (w i)
      have htend : Tendsto (fun m : ℕ ↦ ‖Fm m w‖ₑ ^ p) atTop (𝓝 (‖f w‖ₑ ^ p)) := by
        have hFt := (f.continuousOn.continuousAt
          ((isOpen_unitPolydisc d).mem_nhds hw.1)).tendsto.comp harg
        exact (ENNReal.continuous_rpow_const.tendsto _).comp hFt.eNorm
      rw [← htend.liminf_eq]
      exact Filter.liminf_le_liminf (Eventually.of_forall fun m ↦
        ENNReal.rpow_le_rpow (enorm_apply_le_productStolzMaximalE (Fm m) hw) hp.le)
    have hsup_le : productStolzMaximalE β f θ ≤
        (liminf (fun m : ℕ ↦ productStolzMaximalE β (Fm m) θ ^ p) atTop) ^ p⁻¹ := by
      refine iSup₂_le fun w hw ↦ ?_
      calc
        ‖f w‖ₑ = (‖f w‖ₑ ^ p) ^ p⁻¹ := by
          rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one]
        _ ≤ (liminf (fun m : ℕ ↦ productStolzMaximalE β (Fm m) θ ^ p) atTop) ^ p⁻¹ :=
          ENNReal.rpow_le_rpow (hpow_le w hw) (inv_nonneg.mpr hp.le)
    calc
      productStolzMaximalE β f θ ^ p
          ≤ ((liminf (fun m : ℕ ↦ productStolzMaximalE β (Fm m) θ ^ p) atTop) ^ p⁻¹) ^ p :=
            ENNReal.rpow_le_rpow hsup_le hp.le
      _ = liminf (fun m : ℕ ↦ productStolzMaximalE β (Fm m) θ ^ p) atTop := by
            rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
  have hm_meas : ∀ m : ℕ, AEMeasurable (fun θ ↦ productStolzMaximalE β (Fm m) θ ^ p)
      (polydiscTorusMeasure d) := fun m ↦
    ((measurable_productStolzMaximalE β (Fm m)).pow_const p).aemeasurable
  calc
    ∫⁻ θ, productStolzMaximalE β f θ ^ p ∂polydiscTorusMeasure d
        ≤ ∫⁻ θ, liminf (fun m : ℕ ↦ productStolzMaximalE β (Fm m) θ ^ p) atTop
            ∂polydiscTorusMeasure d := lintegral_mono hlim_pt
    _ ≤ liminf (fun m : ℕ ↦ ∫⁻ θ, productStolzMaximalE β (Fm m) θ ^ p
            ∂polydiscTorusMeasure d) atTop :=
          lintegral_liminf_le' hm_meas
    _ ≤ (∏ i : Fin d, ENNReal.ofReal (131072 * (1 + 2 * β i) ^ 4)) *
          ENNReal.ofReal (‖f‖ ^ p) :=
          liminf_le_of_frequently_le' (Eventually.of_forall hstep).frequently

end ProductStolzMaximal

end PolydiscHardy

