/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergman

import PaperLib.Analysis.Complex.AnalyticBesov.Duality
import PaperLib.Analysis.IntegralOperator.WeightedSchur
import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# The Hilbert Matrix Operator on Weighted Bergman Spaces $A_\alpha^p(\mathbb{D})$

Constructs the Hilbert matrix operator $\mathcal{H}$ acting on weighted Bergman spaces
`Complex.DiskWeightedBergmanSpace p α` for $1 < \alpha + 2 < p$ (with $\alpha > -1$):
$$
  (\mathcal{H} f)(z) \coloneqq \int_0^1 \frac{f(t)}{1 - t z}\,\mathrm{d}t
  = \sum_{n=0}^{\infty} \left(\int_0^1 t^n f(t)\,\mathrm{d}t\right) z^n
  \qquad (z \in \mathbb{D}),
$$
establishes Euler's Beta reflection integral on $(0, 1)$, radial integrability for
$\alpha + 2 < p$, the Carleson-measure line estimate along $(0, 1)$, holomorphicity and power
series expansion of $\mathcal{H} f$, boundedness of $\mathcal{H}$ on $A_\alpha^p(\mathbb{D})$
via weighted off-diagonal Schur's test, and Taylor coefficient evaluation on monomials.

## Main declarations

* `Complex.DiskWeightedBergmanSpace.integrableOn_Ioo_rpow_sub_one_mul_one_sub_neg`,
  `Complex.DiskWeightedBergmanSpace.integral_Ioo_rpow_sub_one_mul_one_sub_neg`,
  `Complex.DiskWeightedBergmanSpace.integrableOn_Ioo_rpow_sub_one_div_one_sub`,
  `Complex.DiskWeightedBergmanSpace.integral_Ioo_rpow_sub_one_div_one_sub`:
  Euler reflection Beta evaluation on $(0, 1)$.
* `Complex.DiskWeightedBergmanSpace.hilbertMatrixFun`,
  `Complex.DiskWeightedBergmanSpace.hilbertMatrixCoeff`:
  kernel integral and Taylor coefficient moments of $\mathcal{H} f$.
* `Complex.DiskWeightedBergmanSpace.integrableOn_Ioo_of_add_two_lt`,
  `Complex.DiskWeightedBergmanSpace.integral_Ioo_norm_rpow_mul_one_sub_rpow_le`:
  radial integrability ($\alpha + 2 < p$) and Carleson line estimate
  ($1 \le p$, $\alpha \in \mathbb{R}$).
* `Complex.DiskWeightedBergmanSpace.hasSum_hilbertMatrixCoeff_mul_pow`,
  `Complex.DiskWeightedBergmanSpace.differentiableOn_hilbertMatrixFun`,
  `Complex.DiskWeightedBergmanSpace.memLp_hilbertMatrixFun`,
  `Complex.DiskWeightedBergmanSpace.exists_eLpNorm_hilbertMatrixFun_le`,
  `Complex.DiskWeightedBergmanSpace.hilbertMatrixCLM`,
  `Complex.DiskWeightedBergmanSpace.taylorCoeffCLM_hilbertMatrixCLM`,
  `Complex.DiskWeightedBergmanSpace.hilbertMatrixCoeff_monomial`,
  `Complex.DiskWeightedBergmanSpace.hilbertMatrixCLM_monomial`:
  Taylor series, holomorphicity, $L^p(\mathrm{d}A_\alpha)$ membership, boundedness of $\mathcal{H}$
  for $1 < \alpha + 2 < p$, and action on monomials.

## References

* Guanlong Bao, Liu Tian, Hasi Wulan, *The norm of the Hilbert matrix operator on Bergman
  spaces*, arXiv:2601.13672 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Complex

namespace DiskWeightedBergmanSpace

/-! ### 1. Euler Reflection Beta Integral -/

section EulerReflection

/-- Integrability of `t ↦ t ^ (s - 1) * (1 - t) ^ (-s)` on `(0, 1)` for `0 < s < 1`. -/
theorem integrableOn_Ioo_rpow_sub_one_mul_one_sub_neg {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * (1 - t) ^ (-s)) (Ioo (0 : ℝ) 1) volume := by
  have h := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := s) (b := 1 - s)).mpr
    ⟨hs0, sub_pos.mpr hs1⟩
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
  rw [show (1 - s) - 1 = -s by ring]

/-- Euler's Beta reflection integral:
`∫ t in (0, 1), t ^ (s - 1) * (1 - t) ^ (-s) = π / sin (π * s)` for `0 < s < 1`. -/
theorem integral_Ioo_rpow_sub_one_mul_one_sub_neg {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫ t in Ioo (0 : ℝ) 1, t ^ (s - 1) * (1 - t) ^ (-s) = Real.pi / Real.sin (Real.pi * s) := by
  have h := Real.betaIntegral_eq_gamma_div hs0 (sub_pos.mpr hs1)
  have h' : ∫ t in Ioo (0 : ℝ) 1, t ^ (s - 1) * (1 - t) ^ (-s) =
      Real.Gamma s * Real.Gamma (1 - s) / Real.Gamma (s + (1 - s)) := by
    refine (setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_).trans h
    rw [show (1 - s) - 1 = -s by ring]
  rw [h', show s + (1 - s) = 1 by ring, Real.Gamma_one, div_one,
    Real.Gamma_mul_Gamma_one_sub s]

/-- Integrability of `t ↦ t ^ (s - 1) / (1 - t) ^ s` on `(0, 1)` for `0 < s < 1`. -/
theorem integrableOn_Ioo_rpow_sub_one_div_one_sub {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) / (1 - t) ^ s) (Ioo (0 : ℝ) 1) volume := by
  refine (integrableOn_Ioo_rpow_sub_one_mul_one_sub_neg hs0 hs1).congr_fun
    (fun t ht ↦ ?_) measurableSet_Ioo
  rw [div_eq_mul_inv, ← Real.rpow_neg (sub_pos.mpr ht.2).le]

/-- Quotient form of Euler's Beta reflection integral:
`∫ t in (0, 1), t ^ (s - 1) / (1 - t) ^ s = π / sin (π * s)` for `0 < s < 1`. -/
theorem integral_Ioo_rpow_sub_one_div_one_sub {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫ t in Ioo (0 : ℝ) 1, t ^ (s - 1) / (1 - t) ^ s = Real.pi / Real.sin (Real.pi * s) := by
  refine (setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_).trans
    (integral_Ioo_rpow_sub_one_mul_one_sub_neg hs0 hs1)
  rw [div_eq_mul_inv, ← Real.rpow_neg (sub_pos.mpr ht.2).le]

end EulerReflection

/-! ### 2. Core Definitions -/

section Definitions

/-- Integral formula $(\mathcal{H} f)(z) = \int_0^1 f(t) / (1 - t z)\,\mathrm{d}t$ for the
Hilbert matrix operator on holomorphic functions on the unit disc. -/
def hilbertMatrixFun (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in Ioo (0 : ℝ) 1, f (t : ℂ) / (1 - (t : ℂ) * z)

/-- Definitional expansion of `hilbertMatrixFun`. -/
theorem hilbertMatrixFun_def (f : ℂ → ℂ) :
    hilbertMatrixFun f = fun z ↦ ∫ t in Ioo (0 : ℝ) 1, f (t : ℂ) / (1 - (t : ℂ) * z) := by
  rfl

/-- Pointwise evaluation formula for `hilbertMatrixFun`. -/
@[simp, grind =]
theorem hilbertMatrixFun_apply (f : ℂ → ℂ) (z : ℂ) :
    hilbertMatrixFun f z = ∫ t in Ioo (0 : ℝ) 1, f (t : ℂ) / (1 - (t : ℂ) * z) := by
  rfl

/-- The $n$-th moment $\int_0^1 t^n f(t)\,\mathrm{d}t$, giving the $n$-th Taylor coefficient of
$\mathcal{H} f$. -/
def hilbertMatrixCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ n * f (t : ℂ)

/-- Definitional expansion of `hilbertMatrixCoeff`. -/
theorem hilbertMatrixCoeff_def (f : ℂ → ℂ) :
    hilbertMatrixCoeff f = fun n ↦ ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ n * f (t : ℂ) := by
  rfl

/-- Pointwise evaluation formula for `hilbertMatrixCoeff`. -/
@[simp, grind =]
theorem hilbertMatrixCoeff_apply (f : ℂ → ℂ) (n : ℕ) :
    hilbertMatrixCoeff f n = ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ n * f (t : ℂ) := by
  rfl

end Definitions

/-! ### 3. Boundary Integrability and Carleson Line Estimate -/

section CarlesonLine

private lemma ofReal_mem_ball_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (t : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_of_nonneg ht.1.le]; exact ht.2

private lemma continuousOn_ofReal_comp_Ioo {p α : ℝ} (f : DiskWeightedBergmanSpace p α) :
    ContinuousOn (fun t : ℝ ↦ f (t : ℂ)) (Ioo (0 : ℝ) 1) :=
  f.continuousOn.comp Complex.continuous_ofReal.continuousOn fun _ ht ↦
    ofReal_mem_ball_of_mem_Ioo ht

private lemma measurable_coe {p α : ℝ} (f : DiskWeightedBergmanSpace p α) :
    Measurable (f : ℂ → ℂ) := by
  classical
  have hpw : (ball (0 : ℂ) 1).piecewise (f : ℂ → ℂ) 0 = (f : ℂ → ℂ) := funext fun z ↦ by
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · rw [Set.piecewise_eq_of_mem _ _ _ hz]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hz, f.eq_zero_of_notMem hz]; rfl
  rw [← hpw]
  exact f.continuousOn.measurable_piecewise continuous_zero.continuousOn isOpen_ball.measurableSet

private lemma integrableOn_Ioo_one_sub_rpow {c : ℝ} (hc : -1 < c) :
    IntegrableOn (fun t : ℝ ↦ (1 - t) ^ c) (Ioo (0 : ℝ) 1) volume :=
  ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 1) (b := c + 1)).mpr
    ⟨zero_lt_one, by linarith⟩).congr_fun (fun _ _ ↦ by simp) measurableSet_Ioo

/-- For `α + 2 < p`, every `f : DiskWeightedBergmanSpace p α` is integrable along `(0, 1)`. -/
theorem integrableOn_Ioo_of_add_two_lt {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hpα : α + 2 < p) (f : DiskWeightedBergmanSpace p α) :
    IntegrableOn (fun t : ℝ ↦ f (t : ℂ)) (Ioo (0 : ℝ) 1) volume := by
  have hα : -1 < α := Fact.out; have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  refine ((integrableOn_Ioo_one_sub_rpow (by linarith [(div_lt_one hp0).mpr hpα] :
    -1 < -((α + 2) / p))).const_mul ((α + 1) ^ (1 / p) * ‖f‖)).mono'
    ((continuousOn_ofReal_comp_Ioo f).aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hpow : (1 - t ^ 2) ^ (-((α + 2) / p)) ≤ (1 - t) ^ (-((α + 2) / p)) :=
    Real.rpow_le_rpow_of_nonpos h1t (by nlinarith [ht.1])
      (neg_nonpos.mpr (div_pos (by linarith) hp0).le)
  have hev := f.norm_eval_le (ofReal_mem_ball_of_mem_Ioo ht)
  rw [Complex.norm_of_nonneg ht.1.le] at hev
  exact hev.trans (by
    rw [mul_assoc, mul_comm _ ‖f‖, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hpow
      (mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ α + 1) (1 / p)) (norm_nonneg f)))

private lemma norm_one_sub_ofReal_mul_ge {t : ℝ} (ht0 : 0 ≤ t) (z : ℂ) :
    1 - t * ‖z‖ ≤ ‖1 - (t : ℂ) * z‖ := by
  have h := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * z)
  rwa [norm_one, norm_mul, Complex.norm_of_nonneg ht0] at h

private lemma integrableOn_ball_norm_rpow_weight {p α : ℝ} [Fact (1 ≤ p)]
    (f : DiskWeightedBergmanSpace p α) {s : Set ℂ} (hs : s ⊆ ball (0 : ℂ) 1) :
    IntegrableOn (fun w : ℂ ↦ ‖f w‖ ^ p * (1 - ‖w‖ ^ 2) ^ α) s volume :=
  (integrable_diskAreaMeasure_iff.mp
    ((integrable_weightedDiskAreaMeasure_iff.mp f.integrable_norm_rpow).congr
      (ae_mem_ball_diskAreaMeasure.mono fun _ _ ↦ by simp [smul_eq_mul, mul_comm]))).mono_set hs

private lemma norm_rpow_le_ball_integral_subdisk {p : ℝ} (hp : 1 ≤ p)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ‖f (t : ℂ)‖ ^ p ≤ (16 / (Real.pi * (1 - t) ^ 2)) *
      ∫ w in ball (t : ℂ) ((1 - t) / 4), ‖f w‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let R : ℝ := (1 - t) / 4; have hR : 0 < R := by dsimp [R]; linarith
  let ψ : ℂ → ℂ := fun u ↦ (t : ℂ) + (R : ℂ) * u
  have hmaps : MapsTo ψ (closedBall (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun u hu ↦ by
    rw [mem_closedBall_zero_iff] at hu; rw [mem_ball_zero_iff]
    have hn := (norm_add_le (t : ℂ) ((R : ℂ) * u)).trans_eq
      (by rw [Complex.norm_of_nonneg ht0.le, norm_mul, Complex.norm_of_nonneg hR.le])
    dsimp [ψ, R] at *; nlinarith [norm_nonneg u]
  have hh : DifferentiableOn ℂ (fun u ↦ f (ψ u)) (closedBall (0 : ℂ) 1) := hf.comp
    ((differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id)) hmaps
  have _ : Fact (1 ≤ p) := ⟨hp⟩; have _ : Fact (-1 < (0 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hh.continuousOn
  let H : DiskWeightedBergmanSpace p 0 := mkOfDifferentiableOn p 0 (fun u ↦ f (ψ u))
    (hh.mono ball_subset_closedBall) (MemLp.of_bound
      (aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
        (hh.continuousOn.mono ball_subset_closedBall)) M
      ((ae_mem_ball_weightedDiskAreaMeasure 0).mono fun u hu ↦ hM u (ball_subset_closedBall hu)))
  have h0 : ‖f (t : ℂ)‖ ^ p ≤ Real.pi⁻¹ * ∫ u in ball (0 : ℂ) 1, ‖f (ψ u)‖ ^ p := by
    have hle := H.norm_apply_zero_le
    rw [mkOfDifferentiableOn_apply_of_mem p 0 _ _ _ (mem_ball_self zero_lt_one),
      show ψ 0 = t by simp [ψ], zero_add, Real.one_rpow, one_mul] at hle
    exact ((Real.rpow_le_rpow (norm_nonneg _) hle hp0.le).trans_eq
      H.norm_rpow_eq_setIntegral_ball).trans_eq (congrArg (Real.pi⁻¹ * ·)
        (setIntegral_congr_fun isOpen_ball.measurableSet fun u hu ↦ by
          rw [mkOfDifferentiableOn_apply_of_mem p 0 _ _ _ hu, Real.rpow_zero, mul_one]))
  have himg : ψ '' ball (0 : ℂ) 1 = ball (t : ℂ) R := by
    ext w; simp only [mem_image, mem_ball, dist_eq_norm, sub_zero]
    refine ⟨fun ⟨u, hu, he⟩ ↦ ?_, fun hw ↦ ⟨(w - (t : ℂ)) / (R : ℂ), ?_, by
        dsimp [ψ]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR.ne'), add_sub_cancel]⟩⟩
    · subst he; dsimp [ψ]; rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hR.le]
      exact mul_lt_of_lt_one_right hR hu
    · rw [norm_div, Complex.norm_of_nonneg hR.le]; exact (div_lt_one hR).mpr hw
  have hcov : ∫ w in ball (t : ℂ) R, ‖f w‖ ^ p = R ^ 2 * ∫ u in ball (0 : ℂ) 1, ‖f (ψ u)‖ ^ p := by
    have hc := TauCeti.integral_image_eq_integral_norm_deriv_sq_smul (s := ball (0 : ℂ) 1)
      (f := ψ) (fun _ _ ↦ (differentiableAt_const _).add
        ((differentiableAt_const _).mul differentiableAt_id)) isOpen_ball.measurableSet
      (fun _ _ _ _ hu ↦ mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR.ne') (add_left_cancel hu))
      (fun w ↦ ‖f w‖ ^ p)
    rw [himg] at hc; rw [hc, ← integral_const_mul]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun u _ ↦ ?_
    have hd : HasDerivAt ψ (R : ℂ) u :=
      (((hasDerivAt_id u).const_mul (R : ℂ)).const_add (t : ℂ)).congr_deriv (mul_one _)
    rw [hd.deriv, Complex.norm_of_nonneg hR.le, smul_eq_mul]
  have h16 : (16 / (Real.pi * (1 - t) ^ 2)) * R ^ 2 = Real.pi⁻¹ := by
    dsimp [R]; field_simp [Real.pi_pos.ne', (sub_pos.mpr ht1).ne']; norm_num
  exact h0.trans_eq (by rw [← h16, mul_assoc, ← hcov])

private lemma one_sub_rpow_le_ball_weight {α t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {w : ℂ} (hw : w ∈ ball (t : ℂ) ((1 - t) / 4)) :
    (1 - t) ^ α ≤ max ((4 / 3 : ℝ) ^ α) ((5 / 2 : ℝ) ^ (-α)) * (1 - ‖w‖ ^ 2) ^ α := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1; rw [mem_ball, dist_eq_norm] at hw
  have htri₁ := norm_add_le (t : ℂ) (w - (t : ℂ)); have htri₂ := norm_add_le w ((t : ℂ) - w)
  simp only [add_sub_cancel, norm_sub_rev, Complex.norm_of_nonneg ht0.le] at htri₁ htri₂
  have h1w2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  rcases le_or_gt 0 α with hα0 | hα0
  · exact ((Real.rpow_le_rpow h1t.le (by nlinarith [norm_nonneg w]) hα0).trans_eq
      (Real.mul_rpow (by positivity) h1w2.le)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg h1w2.le _))
  · have hr := Real.rpow_le_rpow_of_nonpos h1w2
      (by nlinarith [norm_nonneg w] : 1 - ‖w‖ ^ 2 ≤ (5 / 2 : ℝ) * (1 - t)) hα0.le
    rw [Real.mul_rpow (by positivity) h1t.le] at hr
    have hm := mul_le_mul_of_nonneg_left hr
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2) (-α))
    rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 5 / 2), neg_add_cancel,
      Real.rpow_zero, one_mul] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg h1w2.le _))

/-- Carleson line estimate along `(0, 1)`: for all `1 ≤ p` and `α : ℝ`, there exists `C > 0`
such that `∫ t in Ioo 0 1, ‖f (t : ℂ)‖ ^ p * (1 - t) ^ (α + 1) ≤ C * ‖f‖ ^ p` for every
`f : DiskWeightedBergmanSpace p α`. -/
theorem integral_Ioo_norm_rpow_mul_one_sub_rpow_le {p α : ℝ} [Fact (1 ≤ p)] :
    ∃ C > 0, ∀ f : DiskWeightedBergmanSpace p α,
      IntegrableOn (fun t : ℝ ↦ ‖f (t : ℂ)‖ ^ p * (1 - t) ^ (α + 1)) (Ioo (0 : ℝ) 1) volume ∧
      ∫ t in Ioo (0 : ℝ) 1, ‖f (t : ℂ)‖ ^ p * (1 - t) ^ (α + 1) ≤ C * ‖f‖ ^ p := by
  classical
  have hp : 1 ≤ p := Fact.out; have hp0 : 0 < p := zero_lt_one.trans_le hp
  let Cα : ℝ := max ((4 / 3 : ℝ) ^ α) ((5 / 2 : ℝ) ^ (-α))
  have hCα : 0 < Cα := lt_max_of_lt_left (Real.rpow_pos_of_pos (by norm_num) α)
  let C : ℝ := 16 * Cα * (2 / 3); refine ⟨C, by positivity, fun f ↦ ?_⟩
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ ‖f (t : ℂ)‖ ^ p * (1 - t) ^ (α + 1))
      (volume.restrict (Ioo 0 1)) :=
    (((continuousOn_ofReal_comp_Ioo f).norm.rpow_const fun _ _ ↦ Or.inr hp0.le).mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ ht ↦
        Or.inl (sub_pos.mpr ht.2).ne')).aestronglyMeasurable measurableSet_Ioo
  let E : Set (ℝ × ℂ) := {q : ℝ × ℂ | q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ ball (q.1 : ℂ) ((1 - q.1) / 4)}
  have hE : MeasurableSet E := ((isOpen_Ioo.preimage continuous_fst).inter (isOpen_lt
    (continuous_snd.dist (Complex.continuous_ofReal.comp continuous_fst))
    ((continuous_const.sub continuous_fst).div_const 4))).measurableSet
  let F : ℝ → ℂ → ℝ≥0∞ := fun t w ↦ E.indicator (fun q : ℝ × ℂ ↦
    ENNReal.ofReal ((1 - q.1)⁻¹ * (‖f q.2‖ ^ p * (1 - ‖q.2‖ ^ 2) ^ α))) (t, w)
  have hf_meas : Measurable (f : ℂ → ℂ) := measurable_coe f
  have hF_meas : Measurable (Function.uncurry F) := (Measurable.ennreal_ofReal <|
    ((continuous_const.sub continuous_fst).measurable.inv).mul ((hf_meas.comp measurable_snd).norm
      |>.pow_const p |>.mul (((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const
        α).comp measurable_snd))).indicator hE
  have hpt_t : ∀ t ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (‖f (t : ℂ)‖ ^ p * (1 - t) ^ (α + 1)) ≤
      ENNReal.ofReal (16 * Cα / Real.pi) * ∫⁻ w in ball (0 : ℂ) 1, F t w := fun t ht ↦ by
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hsub_c : closedBall (t : ℂ) ((1 - t) / 4) ⊆ ball (0 : ℂ) 1 := fun w hw ↦ by
      rw [mem_closedBall, dist_eq_norm] at hw; rw [mem_ball_zero_iff]
      have htri := norm_add_le (w - (t : ℂ)) (t : ℂ)
      rw [sub_add_cancel, Complex.norm_of_nonneg ht.1.le] at htri; linarith
    have hsub_b := ball_subset_closedBall.trans hsub_c
    have hsub_int : IntegrableOn (fun w : ℂ ↦ ‖f w‖ ^ p) (ball (t : ℂ) ((1 - t) / 4)) volume :=
      (((f.continuousOn.mono hsub_c).norm.rpow_const fun _ _ ↦ Or.inr hp0.le).integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    have hdom := integrableOn_ball_norm_rpow_weight f hsub_b
    have hmono := setIntegral_mono_on (hsub_int.mul_const ((1 - t) ^ α)) (hdom.const_mul Cα)
      measurableSet_ball fun w hw ↦ by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (one_sub_rpow_le_ball_weight ht.1 ht.2 hw) (by positivity)
    rw [integral_const_mul] at hmono
    have hreal : ‖f (t : ℂ)‖ ^ p * (1 - t) ^ (α + 1) ≤ (16 * Cα / Real.pi) *
        ∫ w in ball (t : ℂ) ((1 - t) / 4), (1 - t)⁻¹ * (‖f w‖ ^ p * (1 - ‖w‖ ^ 2) ^ α) := by
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_right (norm_rpow_le_ball_integral_subdisk hp f.differentiableOn
        ht.1 ht.2) (Real.rpow_nonneg h1t.le _)).trans ?_
      calc _ = (16 / (Real.pi * (1 - t))) *
                ∫ w in ball (t : ℂ) ((1 - t) / 4), ‖f w‖ ^ p * (1 - t) ^ α := by
              rw [integral_mul_const, Real.rpow_add h1t, Real.rpow_one]
              field_simp [Real.pi_pos.ne', h1t.ne']
        _ ≤ _ := (mul_le_mul_of_nonneg_left hmono (by positivity)).trans_eq
              (by field_simp [Real.pi_pos.ne', h1t.ne'])
    refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal (hdom.const_mul _)
        ((ae_restrict_mem measurableSet_ball).mono fun w hw ↦ mul_nonneg (inv_nonneg.mpr h1t.le)
          (mul_nonneg (by positivity) (Real.rpow_nonneg
            (by nlinarith [norm_nonneg w, mem_ball_zero_iff.mp (hsub_b hw)]) _))),
      ← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
    refine mul_le_mul_of_nonneg_left (lintegral_mono fun w ↦ ?_) bot_le
    by_cases hw : w ∈ ball (t : ℂ) ((1 - t) / 4)
    · rw [indicator_of_mem hw, indicator_of_mem (hsub_b hw)]
      exact le_of_eq (by dsimp [F]; rw [indicator_of_mem (show (t, w) ∈ E from ⟨ht, hw⟩)])
    · simp [indicator_of_notMem hw]
  have hcol : ∀ w ∈ ball (0 : ℂ) 1, ∫⁻ t in Ioo (0 : ℝ) 1, F t w ≤
      ENNReal.ofReal (2 / 3) * ENNReal.ofReal (‖f w‖ ^ p * (1 - ‖w‖ ^ 2) ^ α) := fun w hw ↦ by
    have h1w : 0 < 1 - ‖w‖ := sub_pos.mpr (mem_ball_zero_iff.mp hw)
    have h1w2 : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw]
    have hwnn : 0 ≤ ‖f w‖ ^ p * (1 - ‖w‖ ^ 2) ^ α := by positivity
    let a : ℝ := 1 - (4 / 3 : ℝ) * (1 - ‖w‖); let b : ℝ := 1 - (4 / 5 : ℝ) * (1 - ‖w‖)
    have hsub_t : ∀ t ∈ Ioo (0 : ℝ) 1, F t w ≤ (Ioo a b).indicator (fun _ ↦ ENNReal.ofReal
        ((5 / 4 : ℝ) * (1 - ‖w‖)⁻¹ * (‖f w‖ ^ p * (1 - ‖w‖ ^ 2) ^ α))) t := fun t ht ↦ by
      by_cases hEm : (t, w) ∈ E
      · have hd : ‖w - (t : ℂ)‖ < (1 - t) / 4 := by simpa [E, mem_ball, dist_eq_norm] using hEm.2
        have htri₁ := norm_add_le w ((t : ℂ) - w); have htri₂ := norm_add_le (t : ℂ) (w - (t : ℂ))
        simp only [add_sub_cancel, norm_sub_rev, Complex.norm_of_nonneg ht.1.le] at htri₁ htri₂
        rw [indicator_of_mem (⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩ : t ∈ Ioo a b)]
        dsimp [F]; rw [indicator_of_mem hEm]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hwnn)
        rw [show (5 / 4 : ℝ) * (1 - ‖w‖)⁻¹ = ((4 / 5 : ℝ) * (1 - ‖w‖))⁻¹ by field_simp [h1w.ne']]
        exact inv_anti₀ (by positivity) (by linarith)
      · dsimp [F]; rw [indicator_of_notMem hEm]; exact bot_le
    refine ((setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hsub_t)).trans
      (setLIntegral_le_lintegral _ _)).trans_eq ?_
    rw [lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo, show b - a =
        (8 / 15 : ℝ) * (1 - ‖w‖) by dsimp [a, b]; ring,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [h1w.ne']; ring
  have hw_meas : Measurable (fun w : ℂ ↦ ENNReal.ofReal (‖f w‖ ^ p * (1 - ‖w‖ ^ 2) ^ α)) :=
    ((hf_meas.norm.pow_const p).mul
      ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const α)).ennreal_ofReal
  have hball_int : ∫⁻ w in ball (0 : ℂ) 1,
      ENNReal.ofReal (‖f w‖ ^ p * (1 - ‖w‖ ^ 2) ^ α) = ENNReal.ofReal (Real.pi * ‖f‖ ^ p) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_ball_norm_rpow_weight f Subset.rfl)
      ((ae_restrict_mem isOpen_ball.measurableSet).mono fun w hw ↦ mul_nonneg (by positivity)
        (Real.rpow_nonneg (by nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw]) _)),
      f.norm_rpow_eq_setIntegral_ball, ← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul]
  have hlint_le : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (‖f (t : ℂ)‖ ^ p * (1 - t) ^ (α + 1)) ≤
      ENNReal.ofReal (C * ‖f‖ ^ p) := by
    refine ((setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hpt_t)).trans_eq
      (lintegral_const_mul _ (hF_meas.lintegral_prod_right' (ν := volume.restrict _)))).trans ?_
    rw [lintegral_lintegral_swap hF_meas.aemeasurable]
    refine (mul_le_mul_of_nonneg_left ((setLIntegral_mono_ae' isOpen_ball.measurableSet
      (ae_of_all _ hcol)).trans_eq (by rw [lintegral_const_mul _ hw_meas, hball_int]))
      bot_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp [C]; field_simp [Real.pi_pos.ne']
  have hint : IntegrableOn (fun t : ℝ ↦ ‖f (t : ℂ)‖ ^ p * (1 - t) ^ (α + 1))
      (Ioo (0 : ℝ) 1) volume :=
    ⟨hmeas, ((setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ Real.eNorm_of_nonneg
      (mul_nonneg (by positivity) (Real.rpow_nonneg (sub_pos.mpr ht.2).le _))).trans_le
      hlint_le).trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Ioo).mono
    fun _ ht ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (sub_pos.mpr ht.2).le _))]

end CarlesonLine

/-! ### 4. Taylor Expansion, Holomorphicity, and Boundedness of $\mathcal{H}$ -/

section Boundedness

private lemma integrableOn_hilbertMatrix_integrand {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hpα : α + 2 < p) (f : DiskWeightedBergmanSpace p α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    IntegrableOn (fun t : ℝ ↦ f (t : ℂ) / (1 - (t : ℂ) * z)) (Ioo (0 : ℝ) 1) volume := by
  have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  have hden : ∀ t ∈ Ioo (0 : ℝ) 1, 1 - ‖z‖ ≤ ‖1 - (t : ℂ) * z‖ := fun t ht ↦ by
    nlinarith [norm_one_sub_ofReal_mul_ge ht.1.le z, norm_nonneg z, ht.2]
  have hcont : ContinuousOn (fun t : ℝ ↦ f (t : ℂ) / (1 - (t : ℂ) * z)) (Ioo 0 1) :=
    (continuousOn_ofReal_comp_Ioo f).div
      (continuousOn_const.sub (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
      fun t ht ↦ norm_pos_iff.mp (h1z.trans_le (hden t ht))
  refine ((integrableOn_Ioo_of_add_two_lt hpα f).norm.const_mul (1 - ‖z‖)⁻¹).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioo) ((ae_restrict_mem measurableSet_Ioo).mono
      fun t ht ↦ ?_)
  rw [norm_div, div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ h1z (hden t ht)) (norm_nonneg _)

/-- Power series expansion of `hilbertMatrixFun f z` on `Metric.ball (0 : ℂ) 1` when
`α + 2 < p`: `∑' n, hilbertMatrixCoeff f n * z ^ n = hilbertMatrixFun f z`. -/
theorem hasSum_hilbertMatrixCoeff_mul_pow {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hpα : α + 2 < p) (f : DiskWeightedBergmanSpace p α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ hilbertMatrixCoeff f n * z ^ n) (hilbertMatrixFun f z) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let F : ℕ → ℝ → ℂ := fun n t ↦ ((t : ℂ) ^ n * f (t : ℂ)) * z ^ n
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioo (0 : ℝ) 1)) := fun n ↦
    (integrableOn_Ioo_of_add_two_lt hpα f).norm.mono'
      ((((Complex.continuous_ofReal.continuousOn.pow n).mul (continuousOn_ofReal_comp_Ioo f)).mul
        continuousOn_const).aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
        dsimp [F]; rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_of_nonneg ht.1.le]
        exact (mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1.le ht.2.le))
          (pow_le_one₀ (norm_nonneg z) hz_lt.le) (pow_nonneg (norm_nonneg z) n)
          (norm_nonneg _)).trans_eq (mul_one _))
  have hF_sum : Summable (fun n : ℕ ↦ ∫ t in Ioo (0 : ℝ) 1, ‖F n t‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg z) hz_lt).mul_left
        (∫ t in Ioo (0 : ℝ) 1, ‖f (t : ℂ)‖))
    rw [← integral_mul_const]
    refine setIntegral_mono_on (hF_int n).norm
      ((integrableOn_Ioo_of_add_two_lt hpα f).norm.mul_const _) measurableSet_Ioo fun t ht ↦ ?_
    dsimp [F]; rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_of_nonneg ht.1.le]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1.le ht.2.le))
      (pow_nonneg (norm_nonneg z) n)
  have hswap := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum
  rw [show (fun n : ℕ ↦ ∫ t in Ioo (0 : ℝ) 1, F n t) = fun n ↦ hilbertMatrixCoeff f n * z ^ n by
      funext n; dsimp [F]; rw [integral_mul_const, hilbertMatrixCoeff_apply],
    show ∫ t in Ioo (0 : ℝ) 1, (∑' n : ℕ, F n t) = hilbertMatrixFun f z by
      rw [hilbertMatrixFun_apply]; refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have htz : ‖(t : ℂ) * z‖ < 1 := by
        rw [norm_mul, Complex.norm_of_nonneg ht.1.le]; nlinarith [ht.1, ht.2, norm_nonneg z]
      have hgeo := (hasSum_geometric_of_norm_lt_one htz).mul_left (f (t : ℂ))
      rw [← div_eq_mul_inv] at hgeo
      exact (hgeo.congr_fun fun n ↦ by dsimp [F]; rw [mul_pow]; ring).tsum_eq] at hswap
  exact hswap

/-- Holomorphicity of `hilbertMatrixFun f` on `Metric.ball (0 : ℂ) 1` when `α + 2 < p`. -/
theorem differentiableOn_hilbertMatrixFun {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hpα : α + 2 < p) (f : DiskWeightedBergmanSpace p α) :
    DifferentiableOn ℂ (hilbertMatrixFun f) (ball (0 : ℂ) 1) := by
  intro z₀ hz₀
  let R : ℝ := (1 + ‖z₀‖) / 2
  have hR_lt : R < 1 := by dsimp [R]; linarith [mem_ball_zero_iff.mp hz₀]
  have h1R : 0 < 1 - R := sub_pos.mpr hR_lt
  let δ : ℝ := R - ‖z₀‖; have hδ : 0 < δ := by dsimp [δ, R]; linarith [mem_ball_zero_iff.mp hz₀]
  let F : ℂ → ℝ → ℂ := fun z t ↦ f (t : ℂ) / (1 - (t : ℂ) * z)
  let F' : ℂ → ℝ → ℂ := fun z t ↦ (t : ℂ) * f (t : ℂ) / (1 - (t : ℂ) * z) ^ 2
  have hball_sub : ball z₀ δ ⊆ ball (0 : ℂ) R := fun z hz ↦ by
    rw [mem_ball, dist_eq_norm] at hz; rw [mem_ball_zero_iff]
    have h := norm_add_le (z - z₀) z₀; rw [sub_add_cancel] at h; dsimp [δ] at hz; linarith
  have hden_ge : ∀ z ∈ ball z₀ δ, ∀ t ∈ Ioo (0 : ℝ) 1, 1 - R ≤ ‖1 - (t : ℂ) * z‖ :=
    fun z hz t ht ↦ by
      have hzR : ‖z‖ < R := mem_ball_zero_iff.mp (hball_sub hz)
      nlinarith [norm_one_sub_ofReal_mul_ge ht.1.le z, ht.1, ht.2, norm_nonneg z]
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (ball_mem_nhds z₀ hδ) ((eventually_nhds_iff.mpr ⟨ball z₀ δ, fun z hz ↦
      (integrableOn_hilbertMatrix_integrand hpα f (ball_subset_ball hR_lt.le
        (hball_sub hz))).aestronglyMeasurable, isOpen_ball, mem_ball_self hδ⟩))
    (integrableOn_hilbertMatrix_integrand hpα f hz₀)
    ((ContinuousOn.div (Complex.continuous_ofReal.continuousOn.mul (continuousOn_ofReal_comp_Ioo f))
      ((continuousOn_const.sub
        (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)).pow 2)
      fun t ht ↦ pow_ne_zero 2 (norm_pos_iff.mp (h1R.trans_le
        (hden_ge z₀ (mem_ball_self hδ) t ht)))).aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht z hz ↦ by
      dsimp [F']; rw [norm_div, norm_mul, Complex.norm_of_nonneg ht.1.le, norm_pow]
      exact div_le_div₀ (norm_nonneg _) (mul_le_of_le_one_left (norm_nonneg _) ht.2.le)
        (sq_pos_of_pos h1R) (pow_le_pow_left₀ h1R.le (hden_ge z hz t ht) 2))
    ((integrableOn_Ioo_of_add_two_lt hpα f).norm.div_const _)
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht z hz ↦ by
      have hne : 1 - (t : ℂ) * z ≠ 0 := norm_pos_iff.mp (h1R.trans_le (hden_ge z hz t ht))
      have hd : HasDerivAt (fun w : ℂ ↦ 1 - (t : ℂ) * w) (-(t : ℂ)) z := by
        simpa using ((hasDerivAt_id z).const_mul (t : ℂ)).const_sub 1
      exact ((hasDerivAt_const z (f (t : ℂ))).div hd hne).congr_deriv (by dsimp [F']; ring))).2
  exact ((show (fun z ↦ ∫ t in Ioo (0 : ℝ) 1, F z t) = hilbertMatrixFun f from funext fun z ↦
    (hilbertMatrixFun_apply f z).symm) ▸ hres).differentiableAt.differentiableWithinAt

private lemma integral_Ioo_one_sub_rpow_eq {A u : ℝ} (hA : -1 < A) (hu : u ≤ 1) :
    ∫ x in Ioo u 1, (1 - x) ^ A = (1 - u) ^ (A + 1) / (A + 1) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_comp_sub_left 1 (f := fun y : ℝ ↦ y ^ A), sub_self,
    integral_rpow (Or.inl hA), Real.zero_rpow (by linarith : A + 1 ≠ 0), sub_zero]

private lemma split_integral_one_sub_rpow_le {A B : ℝ} (hA : -1 < A) (hAB : A - B + 1 < 0) :
    ∃ C > 0, ∀ u ∈ Ico (0 : ℝ) 1,
      IntegrableOn (fun x : ℝ ↦ (1 - x) ^ A * (1 - u * x) ^ (-B)) (Ioo (0 : ℝ) 1) volume ∧
      ∫ x in Ioo (0 : ℝ) 1, (1 - x) ^ A * (1 - u * x) ^ (-B) ≤ C * (1 - u) ^ (A - B + 1) := by
  have hA1 : 0 < A + 1 := by linarith
  have hB : 0 < B := by linarith
  have hBA : 0 < -(A - B + 1) := by linarith
  let C₁ : ℝ := (2 : ℝ) ^ B / (A + 1); let M : ℝ := max (1 : ℝ) ((2 : ℝ) ^ (-A))
  let C₂ : ℝ := 1 / (A + 1) + 2 * M / (-(A - B + 1))
  refine ⟨max C₁ C₂, lt_max_of_lt_left (div_pos (Real.rpow_pos_of_pos two_pos _) hA1),
    fun u ⟨hu0, hu1⟩ ↦ ?_⟩
  have h1u : 0 < 1 - u := sub_pos.mpr hu1; have hint_A := integrableOn_Ioo_one_sub_rpow hA
  have hint_m : IntegrableOn (fun x : ℝ ↦ (1 - x) ^ A * (1 - u * x) ^ (-B))
      (Ioo (0 : ℝ) 1) volume := by
    refine (hint_A.const_mul ((1 - u) ^ (-B))).mono' ((((continuousOn_const.sub
      continuousOn_id).rpow_const fun x (hx : x ∈ Ioo 0 1) ↦ Or.inl (sub_pos.mpr hx.2).ne').mul
      ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).rpow_const
        fun x (hx : x ∈ Ioo 0 1) ↦ Or.inl (by nlinarith [hx.1, hx.2, hu0, hu1] :
          0 < 1 - u * x).ne')).aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hx.2).le _)
      (Real.rpow_nonneg (by nlinarith [hx.2, hu0, h1u] : 0 ≤ 1 - u * x) _)), mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos h1u
      (by nlinarith [hx.2, hu0]) (neg_nonpos.mpr hB.le)) (Real.rpow_nonneg (sub_pos.mpr hx.2).le _)
  refine ⟨hint_m, ?_⟩
  by_cases hu_half : u ≤ 1 / 2
  · have hAe : ∫ x in Ioo (0 : ℝ) 1, (1 - x) ^ A = 1 / (A + 1) := by
      simpa using integral_Ioo_one_sub_rpow_eq hA zero_le_one
    have hle : ∫ x in Ioo (0 : ℝ) 1, (1 - x) ^ A * (1 - u * x) ^ (-B) ≤ C₁ := by
      refine (setIntegral_mono_on hint_m (hint_A.const_mul ((2 : ℝ) ^ B)) measurableSet_Ioo
        fun x hx ↦ ?_).trans_eq (by rw [integral_const_mul, hAe]; dsimp [C₁]; ring)
      rw [mul_comm ((2 : ℝ) ^ B)]
      exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_nonpos (by norm_num)
        (by nlinarith [hx.1, hx.2, hu0] : 1 / 2 ≤ 1 - u * x) (neg_nonpos.mpr hB.le)).trans_eq
        (by rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]))
        (Real.rpow_nonneg (sub_pos.mpr hx.2).le _)
    exact hle.trans ((le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1u (by linarith) hAB.le)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg h1u.le _)))
  · push Not at hu_half
    have hIoc := (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hint_m
    have hsplit : ∫ x in Ioo (0 : ℝ) 1, (1 - x) ^ A * (1 - u * x) ^ (-B) =
        (∫ x in Ioo (0 : ℝ) u, (1 - x) ^ A * (1 - u * x) ^ (-B)) +
        ∫ x in Ioo u 1, (1 - x) ^ A * (1 - u * x) ^ (-B) := by
      simp only [← MeasureTheory.integral_Ioc_eq_integral_Ioo]
      rw [← Ioc_union_Ioc_eq_Ioc hu0 hu1.le, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc (hIoc.mono_set (Ioc_subset_Ioc_right hu1.le))
        (hIoc.mono_set (Ioc_subset_Ioc_left hu0))]
    have hI2 : ∫ x in Ioo u 1, (1 - x) ^ A * (1 - u * x) ^ (-B) ≤
        (1 / (A + 1)) * (1 - u) ^ (A - B + 1) := by
      refine (setIntegral_mono_on (hint_m.mono_set (Ioo_subset_Ioo_left hu0))
        ((hint_A.mono_set (Ioo_subset_Ioo_left hu0)).const_mul ((1 - u) ^ (-B)))
        measurableSet_Ioo fun x hx ↦ ?_).trans_eq (by
          rw [integral_const_mul, integral_Ioo_one_sub_rpow_eq hA hu1.le, mul_div_assoc',
            ← Real.rpow_add h1u]; ring_nf)
      rw [mul_comm ((1 - u) ^ (-B))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h1u (by nlinarith [hx.2, hu0])
        (neg_nonpos.mpr hB.le)) (Real.rpow_nonneg (sub_pos.mpr hx.2).le _)
    have hM : 0 < M := lt_max_of_lt_left zero_lt_one
    have hI1 : ∫ x in Ioo (0 : ℝ) u, (1 - x) ^ A * (1 - u * x) ^ (-B) ≤
        (2 * M / (-(A - B + 1))) * (1 - u) ^ (A - B + 1) := by
      have hnot0 : (0 : ℝ) ∉ Set.uIcc (1 - u ^ 2) 1 := by
        rw [Set.uIcc_of_le (by nlinarith [hu0, hu1] : 1 - u ^ 2 ≤ 1)]
        intro h0; nlinarith [h0.1, hu0, hu1]
      have heval_0u : ∫ x in Ioo (0 : ℝ) u, (1 - u * x) ^ (A - B) ≤
          (2 / (-(A - B + 1))) * (1 - u) ^ (A - B + 1) := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu0,
          intervalIntegral.integral_comp_mul_left (f := fun t : ℝ ↦ (1 - t) ^ (A - B))
            (by linarith : u ≠ 0), mul_zero,
          intervalIntegral.integral_comp_sub_left 1 (f := fun y : ℝ ↦ y ^ (A - B)), sub_zero,
          show 1 - u * u = 1 - u ^ 2 by ring, smul_eq_mul,
          integral_rpow (Or.inr ⟨by linarith [hAB], hnot0⟩), Real.one_rpow]
        have h1u2 : (1 - u ^ 2) ^ (A - B + 1) ≤ (1 - u) ^ (A - B + 1) :=
          Real.rpow_le_rpow_of_nonpos h1u (by nlinarith [hu0, hu1]) hAB.le
        have hu_inv : u⁻¹ ≤ 2 := by rw [← one_div, div_le_iff₀ (by linarith)]; linarith
        rw [show (1 - (1 - u ^ 2) ^ (A - B + 1)) / (A - B + 1) =
          ((1 - u ^ 2) ^ (A - B + 1) - 1) / (-(A - B + 1)) by field_simp [hBA.ne']; ring]
        refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hBA.le)
          (by positivity)).trans ((mul_le_mul_of_nonneg_right hu_inv
            (div_nonneg (Real.rpow_nonneg h1u.le _) hBA.le)).trans_eq (by ring))
      have hcont : ContinuousOn (fun x : ℝ ↦ M * (1 - u * x) ^ (A - B)) (Icc 0 u) :=
        continuousOn_const.mul ((continuousOn_const.sub (continuousOn_const.mul
          continuousOn_id)).rpow_const fun x hx ↦
            Or.inl (by nlinarith [hx.1, hx.2, hu0, hu1] : 0 < 1 - u * x).ne')
      have hmono := setIntegral_mono_on (hint_m.mono_set (Ioo_subset_Ioo_right hu1.le))
        ((hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
        measurableSet_Ioo fun x hx ↦ by
          have h1x : 0 < 1 - x := sub_pos.mpr (hx.2.trans hu1)
          have h1ux : 0 < 1 - u * x := by nlinarith [hx.1, hx.2, hu0, hu1]
          have hA_le : (1 - x) ^ A ≤ M * (1 - u * x) ^ A := by
            rcases le_or_gt 0 A with hA0 | hA0
            · exact (Real.rpow_le_rpow h1x.le (by nlinarith [hx.1, hu1]) hA0).trans
                (le_mul_of_one_le_left (Real.rpow_nonneg h1ux.le _) (le_max_left _ _))
            · have hr := Real.rpow_le_rpow_of_nonpos (by positivity)
                (by nlinarith [hx.2, hu1] : (1 / 2 : ℝ) * (1 - u * x) ≤ 1 - x) hA0.le
              rw [Real.mul_rpow (by positivity) h1ux.le, one_div, Real.inv_rpow zero_le_two,
                ← Real.rpow_neg zero_le_two] at hr
              exact hr.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
                (Real.rpow_nonneg h1ux.le _))
          exact (mul_le_mul_of_nonneg_right hA_le (Real.rpow_nonneg h1ux.le _)).trans_eq
            (by rw [mul_assoc, ← Real.rpow_add h1ux, ← sub_eq_add_neg])
      rw [integral_const_mul] at hmono
      exact hmono.trans ((mul_le_mul_of_nonneg_left heval_0u hM.le).trans_eq (by ring))
    exact (hsplit ▸ add_le_add hI1 hI2).trans (by
      rw [show (2 * M / (-(A - B + 1))) * (1 - u) ^ (A - B + 1) +
        (1 / (A + 1)) * (1 - u) ^ (A - B + 1) = C₂ * (1 - u) ^ (A - B + 1) by dsimp [C₂]; ring]
      gcongr; exact le_max_right _ _)

private lemma hilbert_schur_row_le {p α p' δ₁ β₁ β₂ : ℝ} (hp'0 : 0 < p') (hδ₁ : 0 ≤ δ₁)
    (hA : -1 < β₁ * p' - (δ₁ * p') * ((α + 1) / p))
    (hAB : (β₁ * p' - (δ₁ * p') * ((α + 1) / p)) - (δ₁ * p') + 1 < 0)
    (hexp : (β₁ * p' - (δ₁ * p') * ((α + 1) / p)) - (δ₁ * p') + 1 = β₂ * p') :
    ∃ C₁ > 0, ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      ∫⁻ t in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((1 - t) ^ (-((α + 1) / p)) / ‖1 - (t : ℂ) * z‖) ^ (δ₁ * p') *
          ENNReal.ofReal ((1 - t) ^ β₁) ^ p' ≤
        ENNReal.ofReal C₁ * ENNReal.ofReal ((1 - ‖z‖) ^ β₂) ^ p' := by
  obtain ⟨C₁, hC₁, hsplit⟩ := split_integral_one_sub_rpow_le hA hAB
  refine ⟨C₁, hC₁, fun {z} hz ↦ ?_⟩
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz; have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
  have hδ₁p'_nn : 0 ≤ δ₁ * p' := mul_nonneg hδ₁ hp'0.le
  have hsplit_z := hsplit ‖z‖ ⟨norm_nonneg z, hz_lt⟩
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal ((1 - t) ^ (-((α + 1) / p)) / ‖1 - (t : ℂ) * z‖) ^ (δ₁ * p') *
        ENNReal.ofReal ((1 - t) ^ β₁) ^ p' ≤
      ENNReal.ofReal ((1 - t) ^ (β₁ * p' - (δ₁ * p') * ((α + 1) / p)) *
        (1 - ‖z‖ * t) ^ (-(δ₁ * p'))) := fun t ht ↦ by
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have h1tz : 0 < 1 - ‖z‖ * t := by nlinarith [ht.1, ht.2, norm_nonneg z]
    have hden_ge : 1 - ‖z‖ * t ≤ ‖1 - (t : ℂ) * z‖ := by
      simpa [mul_comm] using norm_one_sub_ofReal_mul_ge ht.1.le z
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hδ₁p'_nn,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg h1t.le _) hp'0.le,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.div_rpow (Real.rpow_nonneg h1t.le _) (norm_nonneg _), ← Real.rpow_mul h1t.le,
      ← Real.rpow_mul h1t.le, div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _),
      show (1 - t) ^ (-((α + 1) / p) * (δ₁ * p')) * ‖1 - (t : ℂ) * z‖ ^ (-(δ₁ * p')) *
        (1 - t) ^ (β₁ * p') = (1 - t) ^ (β₁ * p' - (δ₁ * p') * ((α + 1) / p)) *
        ‖1 - (t : ℂ) * z‖ ^ (-(δ₁ * p')) by rw [mul_right_comm, ← Real.rpow_add h1t]; congr 2; ring]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos h1tz hden_ge (neg_nonpos.mpr hδ₁p'_nn))
      (Real.rpow_nonneg h1t.le _)
  refine ((setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hpt)).trans_eq
    (ofReal_integral_eq_lintegral_ofReal hsplit_z.1 ((ae_restrict_mem measurableSet_Ioo).mono
      fun t ht ↦ mul_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
        (Real.rpow_nonneg (by nlinarith [ht.1, ht.2, norm_nonneg z] :
          0 ≤ 1 - ‖z‖ * t) _))).symm).trans ((ENNReal.ofReal_le_ofReal
    (hexp ▸ hsplit_z.2)).trans_eq (by rw [ENNReal.ofReal_mul hC₁.le, Real.rpow_mul h1z.le,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg h1z.le _) hp'0.le]))

private lemma hilbert_schur_col_le {p α δ₂ β₁ β₂ : ℝ} (hp0 : 0 < p) (hδ₂ : 0 ≤ δ₂)
    (hδ₂p : 1 < δ₂ * p) (hA : -1 < β₂ * p + α) (hAB : (β₂ * p + α) - (δ₂ * p - 1) + 1 < 0)
    (hexp : -(δ₂ * (α + 1)) + ((β₂ * p + α) - (δ₂ * p - 1) + 1) = β₁ * p) :
    ∃ C₂ > 0, ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 →
      ∫⁻ z, ENNReal.ofReal ((1 - t) ^ (-((α + 1) / p)) / ‖1 - (t : ℂ) * z‖) ^ (δ₂ * p) *
          ENNReal.ofReal ((1 - ‖z‖) ^ β₂) ^ p ∂weightedDiskAreaMeasure α ≤
        ENNReal.ofReal C₂ * ENNReal.ofReal ((1 - t) ^ β₁) ^ p := by
  obtain ⟨C_col, hC_col, hsplit⟩ := split_integral_one_sub_rpow_le hA hAB
  obtain ⟨C_FR, hC_FR, hFR⟩ := forelliRudin_circle_integral_le hδ₂p
  let C₂ : ℝ := Real.pi⁻¹ * C_FR * max 1 ((2 : ℝ) ^ α) * C_col; have hC₂ : 0 < C₂ := by positivity
  refine ⟨C₂, hC₂, fun {t} ht ↦ ?_⟩
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2; have hsplit_t := hsplit t ⟨ht.1.le, ht.2⟩
  let Φ : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ((1 - t) ^ (-(δ₂ * (α + 1))) *
    ‖1 - (t : ℂ) * z‖ ^ (-(δ₂ * p)) * (1 - ‖z‖) ^ (β₂ * p) * (1 - ‖z‖ ^ 2) ^ α)
  have hΦ_meas : Measurable Φ := Measurable.ennreal_ofReal <| (((measurable_const.mul
    ((continuous_const.sub (continuous_const.mul continuous_id)).norm.measurable.pow_const _)).mul
    ((continuous_const.sub continuous_norm).measurable.pow_const _)).mul
    ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const _))
  have hμ_eq : ∫⁻ z, ENNReal.ofReal ((1 - t) ^ (-((α + 1) / p)) / ‖1 - (t : ℂ) * z‖) ^ (δ₂ * p) *
        ENNReal.ofReal ((1 - ‖z‖) ^ β₂) ^ p ∂weightedDiskAreaMeasure α ≤
      ∫⁻ z, Φ z ∂diskAreaMeasure := by
    have hρ_m : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α)) :=
      ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const α).ennreal_ofReal
    rw [weightedDiskAreaMeasure_def, lintegral_withDensity_eq_lintegral_mul_non_measurable
      diskAreaMeasure hρ_m (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine lintegral_mono_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
    have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
    have h1z2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hden : 0 < ‖1 - (t : ℂ) * z‖ := by
      nlinarith [norm_one_sub_ofReal_mul_ge ht.1.le z, norm_nonneg z, ht.2]
    dsimp [Φ]; rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (mul_nonneg hδ₂ hp0.le),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg h1z.le _) hp0.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.rpow_nonneg h1z2.le _)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [Real.div_rpow (Real.rpow_nonneg h1t.le _) hden.le, ← Real.rpow_mul h1t.le,
      ← Real.rpow_mul h1z.le, div_eq_mul_inv, ← Real.rpow_neg hden.le,
      show -((α + 1) / p) * (δ₂ * p) = -(δ₂ * (α + 1)) by field_simp [hp0.ne']]; ring
  have hr_bound : ∀ r ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal r * ∫⁻ θ in Ioo (-Real.pi) Real.pi, Φ (circleMap 0 r θ) ≤
        ENNReal.ofReal (C_FR * max 1 ((2 : ℝ) ^ α) * (1 - t) ^ (-(δ₂ * (α + 1)))) *
          ENNReal.ofReal ((1 - r) ^ (β₂ * p + α) * (1 - t * r) ^ (-(δ₂ * p - 1))) := fun r hr ↦ by
    have h1r : 0 < 1 - r := sub_pos.mpr hr.2
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have h1tr : 0 < 1 - t * r := by nlinarith [ht.1, ht.2, hr.1, hr.2]
    let gθ : ℝ → ℝ := fun θ ↦ ‖1 - (t * r : ℝ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-(δ₂ * p))
    have hcont_θ : Continuous gθ := ((continuous_const.sub (continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).norm
      ).rpow_const fun θ ↦ Or.inl (by
        have h := norm_one_sub_ofReal_mul_ge (mul_nonneg ht.1.le hr.1.le)
          (Complex.exp ((θ : ℂ) * I))
        rw [Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm (θ : ℂ)] at h; dsimp; linarith)
    have hθ_int : ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (gθ θ) ≤
        ENNReal.ofReal (C_FR * (1 - t * r) ^ (1 - δ₂ * p)) := by
      have hper : Function.Periodic gθ (2 * Real.pi) := fun θ ↦ by
        dsimp only [gθ]
        rw [show I * ((θ + 2 * Real.pi : ℝ) : ℂ) = I * θ + 2 * Real.pi * I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      have hshift : ∫ θ in Ioo (-Real.pi) Real.pi, gθ θ = ∫ θ in (0 : ℝ)..(2 * Real.pi), gθ θ := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
        simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
          hper.intervalIntegral_add_eq (-Real.pi) 0
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((hcont_θ.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _), hshift]
      exact ENNReal.ofReal_le_ofReal (hFR (t * r) ⟨mul_nonneg ht.1.le hr.1.le, by nlinarith⟩)
    have hθ_eq : ∫⁻ θ in Ioo (-Real.pi) Real.pi, Φ (circleMap 0 r θ) =
        ENNReal.ofReal ((1 - t) ^ (-(δ₂ * (α + 1))) * (1 - r) ^ (β₂ * p) * (1 - r ^ 2) ^ α) *
          ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (gθ θ) := by
      rw [← lintegral_const_mul _ hcont_θ.measurable.ennreal_ofReal]
      refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      have hnc : ‖circleMap 0 r θ‖ = r := by
        rw [circleMap_zero, norm_mul, Complex.norm_of_nonneg hr.1.le, norm_exp_ofReal_mul_I,
          mul_one]
      have htrθ : (t : ℂ) * circleMap 0 r θ = ((t * r : ℝ) : ℂ) * cexp (I * (θ : ℂ)) := by
        rw [circleMap_zero, mul_comm (θ : ℂ) I]; push_cast; ring
      dsimp [Φ, gθ]; rw [hnc, ← ENNReal.ofReal_mul (by positivity), htrθ]; congr 1; ring
    have h1r2_le : (1 - r ^ 2) ^ α ≤ max 1 ((2 : ℝ) ^ α) * (1 - r) ^ α := by
      rcases le_or_gt 0 α with hα0 | hα0
      · exact ((Real.rpow_le_rpow h1r2.le (by nlinarith [hr.1, hr.2]) hα0).trans_eq
          (Real.mul_rpow zero_le_two h1r.le)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg h1r.le _))
      · exact (Real.rpow_le_rpow_of_nonpos h1r (by nlinarith [hr.1]) hα0.le).trans
          (le_mul_of_one_le_left (Real.rpow_nonneg h1r.le _) (le_max_left _ _))
    refine (mul_le_mul (ENNReal.ofReal_le_one.mpr hr.2.le)
      (hθ_eq ▸ mul_le_mul_of_nonneg_left hθ_int bot_le) bot_le bot_le).trans ?_
    rw [one_mul, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      show 1 - δ₂ * p = -(δ₂ * p - 1) by ring]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1r2_le (by positivity)) (by positivity)).trans_eq ?_)
    rw [Real.rpow_add h1r]; ring
  have hcol_m : Measurable (fun r : ℝ ↦
      ENNReal.ofReal ((1 - r) ^ (β₂ * p + α) * (1 - t * r) ^ (-(δ₂ * p - 1)))) :=
    (((continuous_const.sub continuous_id).measurable.pow_const _).mul
      ((continuous_const.sub (continuous_const.mul continuous_id)).measurable.pow_const
        _)).ennreal_ofReal
  have hpolar_le : ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Ioo (0 : ℝ) 1,
        ENNReal.ofReal r * ∫⁻ θ in Ioo (-Real.pi) Real.pi, Φ (circleMap 0 r θ) ≤
      ENNReal.ofReal (Real.pi⁻¹ * (C_FR * max 1 ((2 : ℝ) ^ α) * (1 - t) ^ (-(δ₂ * (α + 1))))) *
        ENNReal.ofReal (∫ r in Ioo (0 : ℝ) 1,
          (1 - r) ^ (β₂ * p + α) * (1 - t * r) ^ (-(δ₂ * p - 1))) := by
    rw [ofReal_integral_eq_lintegral_ofReal hsplit_t.1 ((ae_restrict_mem measurableSet_Ioo).mono
        fun r hr ↦ mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hr.2).le _) (Real.rpow_nonneg
          (by nlinarith [ht.1, ht.2, hr.1, hr.2] : 0 ≤ 1 - t * r) _)),
      ENNReal.ofReal_mul (inv_pos.mpr Real.pi_pos).le, mul_assoc, ← lintegral_const_mul _ hcol_m]
    exact mul_le_mul_of_nonneg_left (setLIntegral_mono_ae' measurableSet_Ioo
      (ae_of_all _ hr_bound)) bot_le
  refine ((hμ_eq.trans_eq (lintegral_diskAreaMeasure_eq_polar Φ hΦ_meas)).trans hpolar_le).trans
    ((mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hsplit_t.2) bot_le).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), show Real.pi⁻¹ * (C_FR * max 1 ((2 : ℝ) ^ α) *
      (1 - t) ^ (-(δ₂ * (α + 1)))) * (C_col * (1 - t) ^ ((β₂ * p + α) - (δ₂ * p - 1) + 1)) =
      C₂ * ((1 - t) ^ (-(δ₂ * (α + 1))) * (1 - t) ^ ((β₂ * p + α) - (δ₂ * p - 1) + 1)) by
      dsimp [C₂]; ring, ← Real.rpow_add h1t, hexp, ENNReal.ofReal_mul hC₂.le, Real.rpow_mul
    h1t.le, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg h1t.le _) hp0.le]

private lemma hilbertMatrixFun_norm_eLpNorm_le {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hα2 : 1 < α + 2) (hpα : α + 2 < p) :
    ∃ C > 0, ∀ f : DiskWeightedBergmanSpace p α,
      eLpNorm (hilbertMatrixFun f) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) ≤
        ENNReal.ofReal (C * ‖f‖) := by
  have hα : -1 < α := Fact.out; have hp : 1 < p := hα2.trans hpα
  have hp0 : 0 < p := zero_lt_one.trans hp
  let p' : ℝ := p / (p - 1); have hp_conj : p.HolderConjugate p' := .conjExponent hp
  have hp'0 : 0 < p' := zero_lt_one.trans hp_conj.symm.lt
  let δ₂ : ℝ := (1 + 1 / p) / 2; let δ₁ : ℝ := 1 - δ₂
  have hδ₁ : 0 ≤ δ₁ := by dsimp [δ₁, δ₂]; rw [sub_nonneg]; linarith [(div_lt_one hp0).mpr hp]
  have hδ₂ : 0 ≤ δ₂ := by dsimp [δ₂]; positivity
  have hδ : δ₁ + δ₂ = 1 := by dsimp [δ₁]; ring
  have hδ₂p : δ₂ * p = (p + 1) / 2 := by dsimp [δ₂]; field_simp [hp0.ne']
  let β₂ : ℝ := -((α + 1) / (2 * p))
  let β₁ : ℝ := β₂ + (α + 2) / p - δ₂ * (1 + (α + 1) / p)
  have hexp_row : (β₁ * p' - (δ₁ * p') * ((α + 1) / p)) - (δ₁ * p') + 1 = β₂ * p' := by
    dsimp [β₁, δ₁, δ₂, p']; field_simp [hp0.ne', (sub_pos.mpr hp).ne']; ring
  have hexp_col : -(δ₂ * (α + 1)) + ((β₂ * p + α) - (δ₂ * p - 1) + 1) = β₁ * p := by
    dsimp [β₁]; field_simp [hp0.ne']; ring
  have hArow : -1 < β₁ * p' - (δ₁ * p') * ((α + 1) / p) := by
    rw [show β₁ * p' - (δ₁ * p') * ((α + 1) / p) = -((α + 1) / (2 * (p - 1))) - 1 / 2 by
      dsimp [β₁, β₂, δ₁, δ₂, p']; field_simp [hp0.ne', (sub_pos.mpr hp).ne']; ring]
    linarith [(div_lt_div_iff₀ (by linarith) zero_lt_two).mpr (by linarith :
      (α + 1) * 2 < 1 * (2 * (p - 1)))]
  have hABrow : (β₁ * p' - (δ₁ * p') * ((α + 1) / p)) - (δ₁ * p') + 1 < 0 := by
    rw [hexp_row]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos (by linarith)
      (by positivity))) hp'0
  have hAcol : -1 < β₂ * p + α := by
    rw [show β₂ * p + α = (α - 1) / 2 by dsimp [β₂]; field_simp [hp0.ne']; ring]; linarith
  have hABcol : (β₂ * p + α) - (δ₂ * p - 1) + 1 < 0 := by
    rw [show (β₂ * p + α) - (δ₂ * p - 1) + 1 = (α + 2 - p) / 2 by
      rw [hδ₂p]; dsimp [β₂]; field_simp [hp0.ne']; ring]; linarith
  obtain ⟨C₁, hC₁, hrow⟩ := hilbert_schur_row_le hp'0 hδ₁ hArow hABrow hexp_row
  obtain ⟨C₂, hC₂, hcol⟩ := hilbert_schur_col_le hp0 hδ₂ (by rw [hδ₂p]; linarith) hAcol hABcol
    hexp_col
  obtain ⟨C₀, hC₀, hCarl⟩ := integral_Ioo_norm_rpow_mul_one_sub_rpow_le (p := p) (α := α)
  let C : ℝ := C₁ ^ (1 / p') * C₂ ^ (1 / p) * C₀ ^ (1 / p); refine ⟨C, by positivity, fun f ↦ ?_⟩
  let ν : Measure ℝ := volume.restrict (Ioo 0 1); have _ : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  let K : ℂ → ℝ → ℝ≥0∞ := fun z t ↦ ENNReal.ofReal ((1 - t) ^ (-((α + 1) / p)) / ‖1 - (t : ℂ) * z‖)
  let g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (‖f (t : ℂ)‖ * (1 - t) ^ ((α + 1) / p))
  have hschur := lintegral_rpow_lintegral_mul_le_weighted (K := K) ((Measurable.ennreal_ofReal <|
      ((continuous_const.sub continuous_snd).measurable.pow_const _).div
        (continuous_const.sub ((Complex.continuous_ofReal.comp continuous_snd).mul
          continuous_fst)).norm.measurable).aemeasurable) hp hp_conj le_rfl hδ₁ hδ₂ hδ
    ((((continuous_const.sub continuous_id).measurable.pow_const β₁).ennreal_ofReal).aemeasurable)
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ ht ↦
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _))
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top)
    ((((continuous_const.sub continuous_norm).measurable.pow_const β₂).ennreal_ofReal).aemeasurable)
    ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun _ hz ↦ hrow hz)
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ ht ↦ hcol ht)
    (show AEMeasurable g ν from (ENNReal.continuous_ofReal.continuousOn.comp
      ((continuousOn_ofReal_comp_Ioo f).norm.mul ((continuousOn_const.sub
        continuousOn_id).rpow_const fun t (ht : t ∈ Ioo 0 1) ↦ Or.inl (sub_pos.mpr ht.2).ne'))
      (fun _ _ ↦ mem_univ _)).aestronglyMeasurable measurableSet_Ioo |>.aemeasurable)
  have hpt_f : ∀ z ∈ ball (0 : ℂ) 1, ‖hilbertMatrixFun f z‖ₑ ≤ ∫⁻ t, K z t * g t ∂ν := fun z _ ↦ by
    rw [hilbertMatrixFun_apply]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (setLIntegral_mono_ae' measurableSet_Ioo
      (ae_of_all _ fun t ht ↦ ?_))
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    dsimp [K, g]; rw [← ofReal_norm, norm_div, ← ENNReal.ofReal_mul (by positivity)]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    rw [show ‖f (t : ℂ)‖ / ‖1 - (t : ℂ) * z‖ = ((1 - t) ^ (-((α + 1) / p)) *
        (1 - t) ^ ((α + 1) / p)) * (‖f (t : ℂ)‖ / ‖1 - (t : ℂ) * z‖) by
      rw [← Real.rpow_add h1t, neg_add_cancel, Real.rpow_zero, one_mul]]; ring
  have hg_rpow : (∫⁻ t, g t ^ p ∂ν) ^ (1 / p) ≤ ENNReal.ofReal (C₀ ^ (1 / p) * ‖f‖) := by
    have hcarl := hCarl f
    have heq_g : ∫⁻ t, g t ^ p ∂ν =
        ENNReal.ofReal (∫ t in Ioo (0 : ℝ) 1, ‖f (t : ℂ)‖ ^ p * (1 - t) ^ (α + 1)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hcarl.1 ((ae_restrict_mem measurableSet_Ioo).mono
        fun _ ht ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (sub_pos.mpr ht.2).le _))]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2; dsimp [g]
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, Real.mul_rpow (norm_nonneg _)
        (Real.rpow_nonneg h1t.le _), ← Real.rpow_mul h1t.le, div_mul_cancel₀ _ hp0.ne']
    refine (ENNReal.rpow_le_rpow (heq_g ▸ ENNReal.ofReal_le_ofReal hcarl.2)
      (by positivity)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), Real.mul_rpow hC₀.le
      (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel hp0.ne', Real.rpow_one]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top (aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
        (differentiableOn_hilbertMatrixFun hpα f).continuousOn), ENNReal.toReal_ofReal hp0.le]
  refine ((ENNReal.rpow_le_rpow (lintegral_mono_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono
    fun z hz ↦ ENNReal.rpow_le_rpow (hpt_f z hz) hp0.le)) (by positivity)).trans
    (hschur.trans (mul_le_mul_of_nonneg_left hg_rpow bot_le))).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg hC₁.le (by positivity), ENNReal.ofReal_rpow_of_nonneg hC₂.le
    (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; dsimp [C]; ring

/-- For `1 < α + 2 < p` and `f : DiskWeightedBergmanSpace p α`, the Hilbert matrix transform
`hilbertMatrixFun f` belongs to `L^p(weightedDiskAreaMeasure α)`. -/
theorem memLp_hilbertMatrixFun {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hα2 : 1 < α + 2) (hpα : α + 2 < p) (f : DiskWeightedBergmanSpace p α) :
    MemLp (hilbertMatrixFun f) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) := by
  obtain ⟨_, _, hbound⟩ := hilbertMatrixFun_norm_eLpNorm_le (p := p) (α := α) hα2 hpα
  rw [memLp_iff_eLpNorm_of_isFiniteMeasure]; exact (hbound f).trans_lt ENNReal.ofReal_lt_top

/-- Quantitative $L^p(\mathrm{d}A_\alpha)$ norm bound for `hilbertMatrixFun` when
`1 < α + 2 < p`. -/
theorem exists_eLpNorm_hilbertMatrixFun_le {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hα2 : 1 < α + 2) (hpα : α + 2 < p) :
    ∃ C > 0, ∀ f : DiskWeightedBergmanSpace p α,
      (eLpNorm (hilbertMatrixFun f) (ENNReal.ofReal p) (weightedDiskAreaMeasure α)).toReal ≤
        C * ‖f‖ := by
  obtain ⟨C, hC, hbound⟩ := hilbertMatrixFun_norm_eLpNorm_le (p := p) (α := α) hα2 hpα
  exact ⟨C, hC, fun f ↦ ENNReal.toReal_le_of_le_ofReal (by positivity) (hbound f)⟩

/-- The Hilbert matrix operator $\mathcal{H} : A_\alpha^p(\mathbb{D}) \to A_\alpha^p(\mathbb{D})$
as a bounded $\mathbb{C}$-linear operator for $1 < \alpha + 2 < p$. -/
def hilbertMatrixCLM (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hα2 : 1 < α + 2) (hpα : α + 2 < p) :
    DiskWeightedBergmanSpace p α →L[ℂ] DiskWeightedBergmanSpace p α :=
  let hEx := exists_eLpNorm_hilbertMatrixFun_le (p := p) (α := α) hα2 hpα
  LinearMap.mkContinuous
    { toFun := fun f ↦ mkOfDifferentiableOn p α (hilbertMatrixFun f)
        (differentiableOn_hilbertMatrixFun hpα f) (memLp_hilbertMatrixFun hα2 hpα f)
      map_add' := fun f g ↦ ext fun z hz ↦ by
        simp only [mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz, add_apply,
          hilbertMatrixFun_apply, ← integral_add (integrableOn_hilbertMatrix_integrand hpα f hz)
          (integrableOn_hilbertMatrix_integrand hpα g hz)]
        exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp [add_div]
      map_smul' := fun c f ↦ ext fun z hz ↦ by
        simp only [mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz, smul_apply,
          hilbertMatrixFun_apply, RingHom.id_apply, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp [mul_div_assoc] }
    (Classical.choose hEx) (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_eq_eLpNorm, eLpNorm_congr_ae (ae_mem_ball_weightedDiskAreaMeasure α |>.mono
        fun z hz ↦ mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz)]
      exact (Classical.choose_spec hEx).2 f)

/-- Definitional expansion of `hilbertMatrixCLM`. -/
theorem hilbertMatrixCLM_def {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hα2 : 1 < α + 2) (hpα : α + 2 < p) (f : DiskWeightedBergmanSpace p α) :
    hilbertMatrixCLM p α hα2 hpα f = mkOfDifferentiableOn p α (hilbertMatrixFun f)
      (differentiableOn_hilbertMatrixFun hpα f) (memLp_hilbertMatrixFun hα2 hpα f) := by rfl

/-- Evaluation of `hilbertMatrixCLM` inside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem hilbertMatrixCLM_apply_of_mem {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hα2 : 1 < α + 2) (hpα : α + 2 < p) (f : DiskWeightedBergmanSpace p α)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    hilbertMatrixCLM p α hα2 hpα f z = hilbertMatrixFun f z := by
  rw [hilbertMatrixCLM_def, mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz]

/-- Outside `Metric.ball (0 : ℂ) 1`, `hilbertMatrixCLM` vanishes. -/
@[grind =]
theorem hilbertMatrixCLM_apply_of_notMem {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hα2 : 1 < α + 2) (hpα : α + 2 < p) (f : DiskWeightedBergmanSpace p α)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    hilbertMatrixCLM p α hα2 hpα f z = 0 := by
  rw [hilbertMatrixCLM_def, mkOfDifferentiableOn_apply_of_notMem p α _ _ _ hz]

private lemma hasFPowerSeriesAt_of_hasSum {c : ℕ → ℂ} {g : ℂ → ℂ}
    (hc : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * z ^ n) (g z)) :
    HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
  let S : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have h12 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  obtain ⟨M, hM⟩ := ((hc (1 / 2) h12).summable.norm.tendsto_atTop_zero).bddAbove_range
  have hrad : ((1 / 2 : NNReal) : ℝ≥0∞) ≤ S.radius := S.le_radius_of_bound M fun n ↦ by
    rw [FormalMultilinearSeries.ofScalars_norm]; simpa [norm_mul, norm_pow] using hM ⟨n, rfl⟩
  refine (S.hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num) hrad)).hasFPowerSeriesAt.congr ?_
  filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
  rw [FormalMultilinearSeries.sum]
  exact ((hc z (ball_subset_ball (by norm_num) hz)).congr_fun fun n ↦ by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]).tsum_eq

private lemma eq_of_hasSum_pow_eq {a b : ℕ → ℂ} {g : ℂ → ℂ}
    (ha : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (g z))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ b n * z ^ n) (g z)) : a = b :=
  (FormalMultilinearSeries.ofScalars_series_eq_iff (E := ℂ) (c := a) b).mp
    ((hasFPowerSeriesAt_of_hasSum ha).eq_formalMultilinearSeries (hasFPowerSeriesAt_of_hasSum hb))

/-- The `n`-th Taylor coefficient of `hilbertMatrixCLM p α hα2 hpα f` equals
`hilbertMatrixCoeff f n`. -/
theorem taylorCoeffCLM_hilbertMatrixCLM {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hα2 : 1 < α + 2) (hpα : α + 2 < p) (f : DiskWeightedBergmanSpace p α) (n : ℕ) :
    taylorCoeffCLM p α n (hilbertMatrixCLM p α hα2 hpα f) = hilbertMatrixCoeff f n :=
  congrFun (eq_of_hasSum_pow_eq (g := hilbertMatrixFun f)
    (fun z hz ↦ by
      have hs := (hilbertMatrixCLM p α hα2 hpα f).hasSum_taylorCoeffCLM_mul_pow hz
      rwa [hilbertMatrixCLM_apply_of_mem hα2 hpα f hz] at hs)
    (fun z hz ↦ hasSum_hilbertMatrixCoeff_mul_pow hpα f hz)) n

private lemma integral_Ioo_ofReal_pow (m : ℕ) :
    ∫ t in Ioo (0 : ℝ) 1, ((t ^ m : ℝ) : ℂ) = 1 / (m + 1 : ℂ) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_ofReal,
    integral_pow, zero_pow (Nat.succ_ne_zero m), one_pow, sub_zero, Complex.ofReal_div]
  push_cast; ring_nf

/-- Moment evaluation on monomials: `hilbertMatrixCoeff (monomial p α k) n = 1 / (n + k + 1)`. -/
theorem hilbertMatrixCoeff_monomial {p α : ℝ} [Fact (-1 < α)] (k n : ℕ) :
    hilbertMatrixCoeff (monomial p α k) n = 1 / (n + k + 1 : ℂ) := by
  rw [hilbertMatrixCoeff_apply]
  have hcongr : ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ n * monomial p α k (t : ℂ) =
      ∫ t in Ioo (0 : ℝ) 1, ((t ^ (n + k) : ℝ) : ℂ) :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      rw [monomial_apply_of_mem p α k (ofReal_mem_ball_of_mem_Ioo ht), ← pow_add,
        Complex.ofReal_pow]
  rw [hcongr, integral_Ioo_ofReal_pow (n + k)]; push_cast; ring_nf

/-- Action of `hilbertMatrixCLM` on Taylor coefficients of monomials:
`taylorCoeffCLM p α n (hilbertMatrixCLM p α hα2 hpα (monomial p α k)) = 1 / (n + k + 1)`. -/
theorem hilbertMatrixCLM_monomial {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hα2 : 1 < α + 2) (hpα : α + 2 < p) (k n : ℕ) :
    taylorCoeffCLM p α n (hilbertMatrixCLM p α hα2 hpα (monomial p α k)) =
      1 / (n + k + 1 : ℂ) := by
  rw [taylorCoeffCLM_hilbertMatrixCLM, hilbertMatrixCoeff_monomial]

end Boundedness

end DiskWeightedBergmanSpace

end Complex
