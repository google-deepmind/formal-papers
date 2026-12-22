/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.HomogeneousOneDim
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# One-Dimensional Gagliardo–Nirenberg, Tame Kato–Ponce Commutators, and `L^1` Time-Derivative Bounds

Whole-line one-dimensional Gagliardo–Nirenberg `L^{2m/k}(ℝ)` interpolation for `f ∈ H^m(ℝ)` via a
`C¹` power-sign integration-by-parts recurrence and logarithm-free discrete-Laplacian log-convexity,
together with tame Moser product and Kato–Ponce commutator estimates in `L^2(ℝ)` and undamped /
exponentially damped `L^1(ℝ)` time-derivative bounds on `ℝ`.

## Main declarations

* `TauCeti.lpNormReal`, `TauCeti.lpNormReal_two_eq_l2NormReal`,
  `TauCeti.memLp_ofReal_of_bdd_memLp_two`, `TauCeti.integrable_abs_rpow_of_bdd_memLp_two`,
  `TauCeti.MemSobolevOneDim.memLp_iteratedDeriv_ofReal`, `TauCeti.hasDerivAt_abs_rpow_mul_self`,
  `TauCeti.integral_abs_deriv_rpow_le`, `TauCeti.lpNormReal_deriv_sq_le_linfty_mul_lpNormReal`,
  `TauCeti.lpNormReal_iteratedDeriv_sq_le_mul`
* `TauCeti.pow_le_prod_mul_endpoint_of_sq_le`, `TauCeti.gnConst1D`, `TauCeti.gnConst1D_two_one`,
  `TauCeti.gagliardoNirenberg_oneDim`
* `TauCeti.iteratedDerivCommutator`, `TauCeti.moserProdConst`, `TauCeti.katoPonceConst`,
  `TauCeti.l2NormReal_iteratedDeriv_mul_iteratedDeriv_le`,
  `TauCeti.l2NormReal_iteratedDeriv_mul_tame`, `TauCeti.l2NormReal_iteratedDeriv_mul_tame_of_pos`,
  `TauCeti.l2NormReal_iteratedDerivCommutator_tame_of_deriv`,
  `TauCeti.l2NormReal_iteratedDerivCommutator_tame`,
  `TauCeti.l2NormReal_iteratedDerivCommutator_tame_of_pos`
* `TauCeti.deriv_l1Norm_le_integral_abs_partialT`,
  `TauCeti.deriv_l1Norm_add_mul_le_integral_abs_damped_partialT`,
  `TauCeti.deriv_l1Norm_le_integral_abs_damped_partialT`
* Witnesses on `TauCeti.cauchyProfile`: `TauCeti.gagliardoNirenberg_oneDim_cauchyProfile`,
  `TauCeti.l2NormReal_iteratedDerivCommutator_tame_cauchyProfile`,
  `TauCeti.l2NormReal_iteratedDeriv_mul_tame_cauchyProfile`,
  `TauCeti.deriv_l1Norm_exp_cauchyProfile_eq`

## References

* Young-Pil Choi, Dong-ha Kim, Dowan Koo, Eitan Tadmor, *Critical thresholds in pressureless
  Euler--Poisson equations with background states*, arXiv:2402.12839 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Topology

/-! ### 1. Whole-line `L^p(ℝ)` real norms, `C¹` power-sign calculus, and IBP recurrence -/

/-- The classical whole-line `L^p(ℝ)` seminorm `(∫ x, |f x|^p)^{1/p}`. -/
def lpNormReal (p : ℝ) (f : ℝ → ℝ) : ℝ := (∫ x : ℝ, |f x| ^ p) ^ (1 / p)

theorem lpNormReal_def (p : ℝ) (f : ℝ → ℝ) :
    lpNormReal p f = (∫ x : ℝ, |f x| ^ p) ^ (1 / p) := rfl

@[simp] theorem lpNormReal_nonneg (p : ℝ) (f : ℝ → ℝ) : 0 ≤ lpNormReal p f :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _

@[simp, grind =] theorem lpNormReal_zero {p : ℝ} (hp : 0 < p) : lpNormReal p 0 = 0 := by
  simp [lpNormReal_def, Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

@[simp, grind =] theorem lpNormReal_neg (p : ℝ) (f : ℝ → ℝ) :
    lpNormReal p (-f) = lpNormReal p f := by simp [lpNormReal_def]

@[simp] theorem lpNormReal_abs (p : ℝ) (f : ℝ → ℝ) :
    lpNormReal p (fun x ↦ |f x|) = lpNormReal p f := by simp [lpNormReal_def]

/-- For `p > 0`, raising `TauCeti.lpNormReal p f` to the power `p` recovers `∫ x, |f x|^p`. -/
theorem lpNormReal_rpow {p : ℝ} (hp : 0 < p) (f : ℝ → ℝ) :
    lpNormReal p f ^ p = ∫ x : ℝ, |f x| ^ p := by
  rw [lpNormReal_def, ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- At `p = 2`, `TauCeti.lpNormReal 2 f` coincides with `TauCeti.l2NormReal f`. -/
theorem lpNormReal_two_eq_l2NormReal (f : ℝ → ℝ) : lpNormReal 2 f = l2NormReal f := by
  rw [lpNormReal_def, l2NormReal_def, Real.sqrt_eq_rpow]
  congr 1; congr 1 with x; rw [Real.rpow_two, sq_abs]

private lemma rpow_split_ge_two {r p : ℝ} (hr : 0 ≤ r) (hp : 2 ≤ p) :
    r ^ p = r ^ (p - 2) * r ^ (2 : ℝ) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [show (0 : ℝ) ^ p = 0 from Real.zero_rpow (by linarith),
      show (0 : ℝ) ^ (2 : ℝ) = 0 from Real.zero_rpow (by norm_num), mul_zero]
  · rw [← Real.rpow_add hr_pos, sub_add_cancel]

/-- Every bounded `L^2(ℝ)` function lies in `L^p(ℝ)` for all `p ≥ 2`. -/
theorem memLp_ofReal_of_bdd_memLp_two {p : ℝ} (hp : 2 ≤ p) {f : ℝ → ℝ}
    (hf_bdd : BddAbove (range fun x : ℝ ↦ |f x|)) (hf2 : MemLp f 2 volume) :
    MemLp f (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := by linarith
  rw [← integrable_norm_rpow_iff hf2.aestronglyMeasurable (ENNReal.ofReal_ne_zero_iff.mpr hp_pos)
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp_pos.le]
  refine (hf2.integrable_sq.const_mul (linftyNormReal f ^ (p - 2))).mono'
    (hf2.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p), Real.norm_eq_abs,
    rpow_split_ge_two (abs_nonneg _) hp, Real.rpow_two, sq_abs]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (abs_nonneg _) (abs_le_linftyNormReal hf_bdd x) (by linarith)) (sq_nonneg _)

/-- Every bounded `L^2(ℝ)` function satisfies `∫ x, |f x|^p < ∞` for all `p ≥ 2`. -/
theorem integrable_abs_rpow_of_bdd_memLp_two {p : ℝ} (hp : 2 ≤ p) {f : ℝ → ℝ}
    (hf_bdd : BddAbove (range fun x : ℝ ↦ |f x|)) (hf2 : MemLp f 2 volume) :
    Integrable (fun x : ℝ ↦ |f x| ^ p) volume := by
  have hp_pos : 0 < p := by linarith
  simpa only [ENNReal.toReal_ofReal hp_pos.le, Real.norm_eq_abs] using
    (integrable_norm_rpow_iff hf2.aestronglyMeasurable (ENNReal.ofReal_ne_zero_iff.mpr hp_pos)
      ENNReal.ofReal_ne_top).mpr (memLp_ofReal_of_bdd_memLp_two hp hf_bdd hf2)

/-- For `f ∈ H^m(ℝ)` and any strictly lower order `j < m`, `iteratedDeriv j f` belongs to
`L^p(ℝ)` for every `p ≥ 2`. -/
theorem MemSobolevOneDim.memLp_iteratedDeriv_ofReal {m j : ℕ} (hjm : j < m) {p : ℝ} (hp : 2 ≤ p)
    {f : ℝ → ℝ} (hf : MemSobolevOneDim m f) :
    MemLp (_root_.iteratedDeriv j f) (ENNReal.ofReal p) volume := by
  have h1 := (hf.mono (by omega : 1 + j ≤ m)).iteratedDeriv j
  exact memLp_ofReal_of_bdd_memLp_two hp (h1.bddAbove_range_abs le_rfl) h1.memLp

/-- For `p ≥ 2`, the odd power-sign function `y ↦ |y|^{p - 2} y` is everywhere differentiable on `ℝ`
with derivative `(p - 1) |y|^{p - 2}`. -/
theorem hasDerivAt_abs_rpow_mul_self {p : ℝ} (hp : 2 ≤ p) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ (p - 2) * t) ((p - 1) * |y| ^ (p - 2)) y := by
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · refine (((Real.hasDerivAt_rpow_const (p := p - 1) (x := -y)
        (Or.inl (neg_pos.mpr hy_neg).ne')).comp y (hasDerivAt_neg y)).neg.congr_deriv
      (by rw [abs_of_neg hy_neg, show p - 1 - 1 = p - 2 by ring]; ring)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hy_neg] with t ht
    dsimp only [Pi.neg_apply, Function.comp_apply]
    rw [abs_of_neg ht, show p - 1 = (p - 2) + 1 by ring, Real.rpow_add (neg_pos.mpr ht),
      Real.rpow_one]; ring
  · rcases hp.eq_or_lt with rfl | hp_gt
    · rw [show (fun t : ℝ ↦ |t| ^ ((2 : ℝ) - 2) * t) = fun t ↦ t by ext t; simp,
        show ((2 : ℝ) - 1) * |0| ^ ((2 : ℝ) - 2) = 1 by norm_num]
      exact hasDerivAt_id (0 : ℝ)
    · have hp2 : 0 < p - 2 := by linarith
      rw [show (p - 1) * |0| ^ (p - 2) = 0 by rw [abs_zero, Real.zero_rpow hp2.ne', mul_zero],
        hasDerivAt_iff_tendsto_slope_zero]
      have hcont : Continuous (fun t : ℝ ↦ |t| ^ (p - 2)) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr hp2.le
      refine (by simpa [abs_zero, Real.zero_rpow hp2.ne'] using
          (hcont.tendsto 0).mono_left nhdsWithin_le_nhds :
          Tendsto (fun t : ℝ ↦ |t| ^ (p - 2)) (𝓝[≠] 0) (𝓝 0)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [zero_add, abs_zero, Real.zero_rpow hp2.ne', mul_zero, sub_zero, smul_eq_mul]
      field_simp [mem_compl_singleton_iff.mp ht]
  · refine ((Real.hasDerivAt_rpow_const (p := p - 1) (x := y) (Or.inl hy_pos.ne')).congr_deriv
      (by rw [abs_of_pos hy_pos, show p - 1 - 1 = p - 2 by ring])).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hy_pos] with t ht
    rw [abs_of_pos ht, show p - 1 = (p - 2) + 1 by ring, Real.rpow_add ht, Real.rpow_one]

/-- **1D `L^p` integration-by-parts inequality** (`p ≥ 2`): for `g ∈ C²(ℝ)` with vanishing
boundary flux `g · |g'|^{p-2} g' → 0` at `±∞`,
`∫ |g'|^p ≤ (p - 1) ∫ |g'|^{p - 2} |g| |g''|`. -/
theorem integral_abs_deriv_rpow_le {p : ℝ} (hp : 2 ≤ p) {g : ℝ → ℝ}
    (hg_cd : ContDiff ℝ 2 g)
    (hbot : Tendsto (fun x ↦ g x * (|deriv g x| ^ (p - 2) * deriv g x)) atBot (𝓝 0))
    (htop : Tendsto (fun x ↦ g x * (|deriv g x| ^ (p - 2) * deriv g x)) atTop (𝓝 0))
    (hdg_int : Integrable (fun x ↦ |deriv g x| ^ p) volume)
    (hrhs_int : Integrable (fun x ↦ |deriv g x| ^ (p - 2) * g x * iteratedDeriv 2 g x) volume) :
    ∫ x : ℝ, |deriv g x| ^ p ≤
      (p - 1) * ∫ x : ℝ, |deriv g x| ^ (p - 2) * |g x| * |iteratedDeriv 2 g x| := by
  have hcd1 : ContDiff ℝ 1 (deriv g) :=
    (contDiff_succ_iff_deriv.mp (hg_cd : ContDiff ℝ ((1 : ℕ∞) + 1) g)).2.2
  have hd_flux : ∀ x, HasDerivAt (fun t ↦ g t * (|deriv g t| ^ (p - 2) * deriv g t))
      (|deriv g x| ^ p + (p - 1) * (|deriv g x| ^ (p - 2) * g x * iteratedDeriv 2 g x)) x := by
    intro x
    have hd_dg : HasDerivAt (deriv g) (iteratedDeriv 2 g x) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hcd1.differentiable one_ne_zero x).hasDerivAt
    refine (((hg_cd.of_le one_le_two).differentiable one_ne_zero x).hasDerivAt.mul
      ((hasDerivAt_abs_rpow_mul_self hp (deriv g x)).comp x hd_dg)).congr_deriv ?_
    dsimp only [Function.comp_apply]
    have hsq : deriv g x * (|deriv g x| ^ (p - 2) * deriv g x) = |deriv g x| ^ p := by
      rw [show deriv g x * (|deriv g x| ^ (p - 2) * deriv g x) =
          |deriv g x| ^ (p - 2) * |deriv g x| ^ (2 : ℝ) by rw [Real.rpow_two, sq_abs]; ring,
        ← rpow_split_ge_two (abs_nonneg _) hp]
    rw [hsq]; ring
  have hzero := integral_of_hasDerivAt_of_tendsto hd_flux
    (hdg_int.add (hrhs_int.const_mul (p - 1))) hbot htop
  rw [sub_self, integral_add hdg_int (hrhs_int.const_mul (p - 1)), integral_const_mul] at hzero
  have habs : -(∫ x : ℝ, |deriv g x| ^ (p - 2) * g x * iteratedDeriv 2 g x) ≤
      ∫ x : ℝ, |deriv g x| ^ (p - 2) * |g x| * |iteratedDeriv 2 g x| := by
    refine ((neg_le_abs _).trans abs_integral_le_integral_abs).trans_eq ?_
    congr 1 with x; rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  nlinarith [show (0 : ℝ) ≤ p - 1 by linarith]

private lemma memLp_abs_rpow_of_memLp {p q r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpqr : r * q = p) {f : ℝ → ℝ} (hf : MemLp f (ENNReal.ofReal p) volume) :
    MemLp (fun x ↦ |f x| ^ r) (ENNReal.ofReal q) volume := by
  have hmeas : AEStronglyMeasurable (fun x ↦ |f x| ^ r) volume :=
    (hf.aestronglyMeasurable.norm.aemeasurable.pow_const r).aestronglyMeasurable.congr
      (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs])
  have hint_p : Integrable (fun x ↦ |f x| ^ p) volume := by
    simpa only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using
      (integrable_norm_rpow_iff hf.aestronglyMeasurable
        (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top).mpr hf
  rw [← integrable_norm_rpow_iff hmeas (ENNReal.ofReal_ne_zero_iff.mpr hq) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq.le]
  exact hint_p.congr (Eventually.of_forall fun x ↦ by
    dsimp only; rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r),
      ← Real.rpow_mul (abs_nonneg _), hpqr])

private lemma integrable_and_integral_abs_rpow_mul_le {p q r1 r2 : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr1 : 0 < r1) (hr2 : 0 < r2) (hsum : r1 / p + r2 / q = 1)
    {f g : ℝ → ℝ} (hf : MemLp f (ENNReal.ofReal p) volume)
    (hg : MemLp g (ENNReal.ofReal q) volume) :
    Integrable (fun x ↦ |f x| ^ r1 * |g x| ^ r2) volume ∧
    ∫ x : ℝ, |f x| ^ r1 * |g x| ^ r2 ≤ lpNormReal p f ^ r1 * lpNormReal q g ^ r2 := by
  set a : ℝ := p / r1; set b : ℝ := q / r2
  have ha_pos : 0 < a := div_pos hp hr1
  have hb_pos : 0 < b := div_pos hq hr2
  have hconj : a.HolderConjugate b := Real.holderConjugate_iff.mpr
    ⟨(one_lt_div hr1).mpr ((div_lt_one hp).mp (by linarith [div_pos hr2 hq])),
      by dsimp [a, b]; rw [inv_div, inv_div, hsum]⟩
  have : ENNReal.HolderConjugate (ENNReal.ofReal a) (ENNReal.ofReal b) :=
    ⟨by rw [← ENNReal.ofReal_inv_of_pos ha_pos, ← ENNReal.ofReal_inv_of_pos hb_pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr ha_pos.le) (inv_nonneg.mpr hb_pos.le),
      hconj.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]⟩
  have hu := memLp_abs_rpow_of_memLp (r := r1) hp ha_pos (by dsimp [a]; field_simp) hf
  have hv := memLp_abs_rpow_of_memLp (r := r2) hq hb_pos (by dsimp [b]; field_simp) hg
  have hnorm_eq : ∀ {s r : ℝ} (hr : 0 < r) (h : ℝ → ℝ),
      (∫ x : ℝ, (|h x| ^ r) ^ (s / r)) ^ (1 / (s / r)) = lpNormReal s h ^ r := fun {s r} hr h ↦ by
    rw [show (fun x : ℝ ↦ (|h x| ^ r) ^ (s / r)) = fun x ↦ |h x| ^ s by
        ext x; rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hr.ne'],
      lpNormReal_def, ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_div, one_div_mul_eq_div]
  exact ⟨hu.integrable_mul hv, (integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hu hv).trans_eq
    (by rw [hnorm_eq hr1 f, hnorm_eq hr2 g])⟩

private lemma integral_abs_iteratedDeriv_rpow_le {m j : ℕ} (hj_lo : 1 ≤ j) (hj_hi : j < m)
    {p : ℝ} (hp : 2 ≤ p) {f : ℝ → ℝ} (hf : MemSobolevOneDim m f) :
    Integrable (fun x ↦ |iteratedDeriv j f x| ^ (p - 2) *
      iteratedDeriv (j - 1) f x * iteratedDeriv (j + 1) f x) volume ∧
    ∫ x : ℝ, |iteratedDeriv j f x| ^ p ≤
      (p - 1) * ∫ x : ℝ, |iteratedDeriv j f x| ^ (p - 2) *
        |iteratedDeriv (j - 1) f x| * |iteratedDeriv (j + 1) f x| := by
  have hg := (hf.mono (by omega : 1 + (j - 1) ≤ m)).iteratedDeriv (j - 1)
  have hdg := (hf.mono (by omega : 1 + j ≤ m)).iteratedDeriv j
  have hddg : MemLp (iteratedDeriv (j + 1) f) 2 volume := hf.memLp_iteratedDeriv (by omega)
  have htr_int : Integrable (fun x ↦ |iteratedDeriv j f x| ^ (p - 2) *
      iteratedDeriv (j - 1) f x * iteratedDeriv (j + 1) f x) volume := by
    refine ((hg.memLp.integrable_mul hddg).abs.const_mul
        (linftyNormReal (iteratedDeriv j f) ^ (p - 2))).mono'
      (((hdg.continuous.abs.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ p - 2)).mul
        hg.continuous).aestronglyMeasurable.mul hddg.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      mul_assoc, ← abs_mul]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _)
        (abs_le_linftyNormReal (hdg.bddAbove_range_abs le_rfl) x) (by linarith)) (abs_nonneg _)
  have hcont : Continuous (fun y : ℝ ↦ |y| ^ (p - 2) * y) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ p - 2)).mul continuous_id
  have h0 : (|0| ^ (p - 2) * (0 : ℝ)) = 0 := mul_zero _
  have hdg_eq : deriv (iteratedDeriv (j - 1) f) = iteratedDeriv j f := by
    rw [← iteratedDeriv_succ, Nat.sub_add_cancel hj_lo]
  have hddg_eq : iteratedDeriv 2 (iteratedDeriv (j - 1) f) = iteratedDeriv (j + 1) f := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, ← iteratedDeriv_succ, ← iteratedDeriv_succ,
      Nat.sub_add_cancel hj_lo]
  have hibp := integral_abs_deriv_rpow_le (p := p) hp
    (by simpa using ((hf.mono (by omega : 2 + (j - 1) ≤ m)).iteratedDeriv (j - 1)).contDiff)
    (by
      rw [hdg_eq]; simpa [h0] using (hg.tendsto_atBot_zero le_rfl).mul
        ((hcont.tendsto 0).comp (hdg.tendsto_atBot_zero le_rfl)))
    (by
      rw [hdg_eq]; simpa [h0] using (hg.tendsto_atTop_zero le_rfl).mul
        ((hcont.tendsto 0).comp (hdg.tendsto_atTop_zero le_rfl)))
    (by
      rw [hdg_eq]; exact integrable_abs_rpow_of_bdd_memLp_two hp
        (hdg.bddAbove_range_abs le_rfl) hdg.memLp)
    (by rw [hdg_eq, hddg_eq]; exact htr_int)
  rw [hdg_eq, hddg_eq] at hibp
  exact ⟨htr_int, hibp⟩

private lemma sq_le_of_rpow_le_mul_rpow_sub_two {A R p : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (hp : 2 ≤ p)
    (h : A ^ p ≤ R * A ^ (p - 2)) : A ^ 2 ≤ R := by
  rcases hA.eq_or_lt with rfl | hA_pos
  · simpa using hR
  · rw [rpow_split_ge_two hA_pos.le hp, Real.rpow_two, mul_comm] at h
    exact le_of_mul_le_mul_right h (Real.rpow_pos_of_pos hA_pos _)

/-- **First-order (`j = 1`) Hölder recurrence**: for `m ≥ 2` and `f ∈ H^m(ℝ)`,
`‖f'‖_{L^{2m}}^2 ≤ (2m - 1) ‖f‖_{L^∞} ‖f''‖_{L^m}`. -/
theorem lpNormReal_deriv_sq_le_linfty_mul_lpNormReal {m : ℕ} (hm : 2 ≤ m) {f : ℝ → ℝ}
    (hf : MemSobolevOneDim m f) :
    lpNormReal (2 * m) (deriv f) ^ 2 ≤
      (2 * (m : ℝ) - 1) * linftyNormReal f * lpNormReal m (iteratedDeriv 2 f) := by
  have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hf_bdd : BddAbove (range fun x : ℝ ↦ |f x|) := hf.bddAbove_range_abs (by omega)
  have hdg_mem : MemLp (deriv f) (ENNReal.ofReal (2 * m)) volume := by
    simpa only [iteratedDeriv_one] using
      hf.memLp_iteratedDeriv_ofReal (j := 1) (by omega) (by linarith : (2 : ℝ) ≤ 2 * m)
  have hddg_mem : MemLp (iteratedDeriv 2 f) (ENNReal.ofReal m) volume := by
    rcases hm.eq_or_lt with rfl | hm_gt
    · simpa using hf.memLp_iteratedDeriv le_rfl
    · exact hf.memLp_iteratedDeriv_ofReal (j := 2) hm_gt hm_r
  have hibp := integral_abs_iteratedDeriv_rpow_le (m := m) (j := 1) le_rfl (by omega)
    (by linarith : (2 : ℝ) ≤ 2 * m) hf
  simp only [Nat.sub_self, iteratedDeriv_zero, iteratedDeriv_one] at hibp
  have hhold := integrable_and_integral_abs_rpow_mul_le (by linarith : (0 : ℝ) < 2 * m)
    (by linarith : (0 : ℝ) < m) (by linarith : (0 : ℝ) < 2 * m - 2) zero_lt_one
    (by field_simp; ring) hdg_mem hddg_mem
  simp only [Real.rpow_one] at hhold
  have hpull : ∫ x : ℝ, |deriv f x| ^ (2 * (m : ℝ) - 2) * |f x| * |iteratedDeriv 2 f x| ≤
      linftyNormReal f * ∫ x : ℝ, |deriv f x| ^ (2 * (m : ℝ) - 2) * |iteratedDeriv 2 f x| := by
    rw [← integral_const_mul]
    refine integral_mono (hibp.1.abs.congr (Eventually.of_forall fun y ↦ by
        dsimp only; rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]))
      (hhold.1.const_mul _) fun x ↦ by
        have h1 := mul_le_mul_of_nonneg_left (abs_le_linftyNormReal hf_bdd x)
          (Real.rpow_nonneg (abs_nonneg (deriv f x)) (2 * (m : ℝ) - 2))
        linarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg (iteratedDeriv 2 f x))]
  refine sq_le_of_rpow_le_mul_rpow_sub_two (lpNormReal_nonneg _ _)
    (mul_nonneg (mul_nonneg (by linarith) (linftyNormReal_nonneg hf_bdd)) (lpNormReal_nonneg _ _))
    (by linarith : (2 : ℝ) ≤ 2 * m) ?_
  rw [lpNormReal_rpow (by linarith : (0 : ℝ) < 2 * m)]
  linarith [hibp.2.trans (mul_le_mul_of_nonneg_left (hpull.trans
    (mul_le_mul_of_nonneg_left hhold.2 (linftyNormReal_nonneg hf_bdd))) (by linarith))]

/-- **Interior (`2 ≤ j < m`) 3-factor Hölder recurrence**: for `f ∈ H^m(ℝ)` and `2 ≤ j < m`,
`‖f^{(j)}‖_{L^{2m/j}}^2 ≤ (2m/j - 1) ‖f^{(j-1)}‖_{L^{2m/(j-1)}} ‖f^{(j+1)}‖_{L^{2m/(j+1)}}`. -/
theorem lpNormReal_iteratedDeriv_sq_le_mul {m j : ℕ} (hj_lo : 2 ≤ j) (hj_hi : j < m)
    {f : ℝ → ℝ} (hf : MemSobolevOneDim m f) :
    lpNormReal (2 * (m : ℝ) / j) (iteratedDeriv j f) ^ 2 ≤
      (2 * (m : ℝ) / j - 1) *
        lpNormReal (2 * (m : ℝ) / ((j - 1 : ℕ) : ℝ)) (iteratedDeriv (j - 1) f) *
        lpNormReal (2 * (m : ℝ) / ((j + 1 : ℕ) : ℝ)) (iteratedDeriv (j + 1) f) := by
  have hm_r : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hj_r : (2 : ℝ) ≤ j := by exact_mod_cast hj_lo
  have hjm_r : (j : ℝ) < m := by exact_mod_cast hj_hi
  have hjm1_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by simpa using Nat.cast_sub (by omega : 1 ≤ j)
  have hjp1_cast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; rfl
  set p : ℝ := 2 * (m : ℝ) / j; set pL : ℝ := 2 * (m : ℝ) / ((j - 1 : ℕ) : ℝ)
  set pR : ℝ := 2 * (m : ℝ) / ((j + 1 : ℕ) : ℝ); set q : ℝ := (m : ℝ) / j
  have hp_gt2 : 2 < p := by dsimp [p]; rw [lt_div_iff₀ (by linarith)]; linarith
  have hpL_ge2 : 2 ≤ pL := by dsimp [pL]; rw [hjm1_cast, le_div_iff₀ (by linarith)]; linarith
  have hpR_ge2 : 2 ≤ pR := by
    dsimp [pR]; rw [hjp1_cast, le_div_iff₀ (by linarith)]
    linarith [show (j : ℝ) + 1 ≤ m by exact_mod_cast (by omega : j + 1 ≤ m)]
  have hq_pos : 0 < q := div_pos hm_r (by linarith)
  set g := iteratedDeriv (j - 1) f
  have hg_mem := hf.memLp_iteratedDeriv_ofReal (j := j - 1) (by omega) hpL_ge2
  have hdg_mem := hf.memLp_iteratedDeriv_ofReal (j := j) hj_hi hp_gt2.le
  have hddg_mem : MemLp (iteratedDeriv (j + 1) f) (ENNReal.ofReal pR) volume := by
    by_cases hjp1 : j + 1 < m
    · exact hf.memLp_iteratedDeriv_ofReal (j := j + 1) hjp1 hpR_ge2
    · rw [show pR = 2 by dsimp [pR]; rw [show j + 1 = m by omega]; field_simp]
      simpa using hf.memLp_iteratedDeriv (by omega : j + 1 ≤ m)
  have hibp := (integral_abs_iteratedDeriv_rpow_le (by omega) hj_hi hp_gt2.le hf).2
  have hinner := integrable_and_integral_abs_rpow_mul_le (by linarith : 0 < pL)
    (by linarith : 0 < pR) hq_pos hq_pos
    (by dsimp [q, pL, pR]; rw [hjm1_cast, hjp1_cast]; field_simp; ring) hg_mem hddg_mem
  have hprod_mem : MemLp (fun x ↦ |g x| * |iteratedDeriv (j + 1) f x|)
      (ENNReal.ofReal q) volume := by
    have hmeas : AEStronglyMeasurable (fun x ↦ |g x| * |iteratedDeriv (j + 1) f x|) volume := by
      simpa only [Real.norm_eq_abs, Pi.mul_def, g] using
        hg_mem.aestronglyMeasurable.norm.mul hddg_mem.aestronglyMeasurable.norm
    rw [← integrable_norm_rpow_iff hmeas (ENNReal.ofReal_ne_zero_iff.mpr hq_pos)
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq_pos.le]
    exact hinner.1.congr (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
        Real.mul_rpow (abs_nonneg _) (abs_nonneg _)])
  have houter := integrable_and_integral_abs_rpow_mul_le (by linarith : 0 < p) hq_pos
    (by linarith : 0 < p - 2) zero_lt_one (by dsimp [p, q]; field_simp; ring) hdg_mem hprod_mem
  have hprod_norm : lpNormReal q (fun x ↦ |g x| * |iteratedDeriv (j + 1) f x|) ≤
      lpNormReal pL g * lpNormReal pR (iteratedDeriv (j + 1) f) := by
    rw [lpNormReal_def, show (fun x : ℝ ↦ |(|g x| * |iteratedDeriv (j + 1) f x|)| ^ q) =
        fun x ↦ |g x| ^ q * |iteratedDeriv (j + 1) f x| ^ q by
      ext x; rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
        Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]]
    refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
      hinner.2 (one_div_pos.mpr hq_pos).le).trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg (lpNormReal_nonneg _ _) _)
        (Real.rpow_nonneg (lpNormReal_nonneg _ _) _),
      ← Real.rpow_mul (lpNormReal_nonneg _ _), ← Real.rpow_mul (lpNormReal_nonneg _ _),
      mul_one_div_cancel hq_pos.ne', Real.rpow_one, Real.rpow_one]
  refine sq_le_of_rpow_le_mul_rpow_sub_two (lpNormReal_nonneg _ _)
    (mul_nonneg (mul_nonneg (by linarith) (lpNormReal_nonneg _ _)) (lpNormReal_nonneg _ _))
    hp_gt2.le ?_
  rw [lpNormReal_rpow (by linarith : 0 < p)]
  have hout_eq : ∫ x : ℝ, |iteratedDeriv j f x| ^ (p - 2) * |g x| * |iteratedDeriv (j + 1) f x| ≤
      lpNormReal p (iteratedDeriv j f) ^ (p - 2) *
        lpNormReal q (fun x ↦ |g x| * |iteratedDeriv (j + 1) f x|) := by
    have h := houter.2; simp only [Real.rpow_one] at h
    refine (congrArg (fun F : ℝ → ℝ ↦ ∫ x : ℝ, F x) ?_).trans_le h
    ext x; rw [abs_of_nonneg (mul_nonneg (abs_nonneg (g x))
      (abs_nonneg (iteratedDeriv (j + 1) f x))), mul_assoc]
  linarith [hibp.trans (mul_le_mul_of_nonneg_left (hout_eq.trans
    (mul_le_mul_of_nonneg_left hprod_norm (Real.rpow_nonneg (lpNormReal_nonneg _ _) _)))
    (by linarith))]

/-! ### 2. Discrete-Laplacian log-convexity and 1D Gagliardo–Nirenberg interpolation -/

private lemma discreteGreen_laplacian {m k j : ℕ} (hk_lo : 1 ≤ k) (hk_hi : k < m)
    (hj_lo : 1 ≤ j) (hj_hi : j < m) :
    2 * min (k * (m - j)) (j * (m - k)) =
      min (k * (m - (j - 1))) ((j - 1) * (m - k)) +
      min (k * (m - (j + 1))) ((j + 1) * (m - k)) +
      if j = k then m else 0 := by
  have hle : ∀ i ≤ m, i ≤ k → min (k * (m - i)) (i * (m - k)) = i * (m - k) := fun i hi hik ↦
    min_eq_right (by zify [hi, hk_hi.le]; nlinarith)
  have hge : ∀ i ≤ m, k ≤ i → min (k * (m - i)) (i * (m - k)) = k * (m - i) := fun i hi hki ↦
    min_eq_left (by zify [hi, hk_hi.le]; nlinarith)
  rcases lt_trichotomy j k with hlt | hjk | hgt
  · rw [hle j (by omega) hlt.le, hle (j - 1) (by omega) (by omega),
      hle (j + 1) (by omega) (by omega), ite_eq_right_iff.mpr (by omega), add_zero]
    zify [hj_lo, hk_hi.le]; ring
  · subst hjk
    rw [hle j (by omega) le_rfl, hle (j - 1) (by omega) (by omega),
      hge (j + 1) (by omega) (by omega), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    zify [hk_lo, hk_hi.le, (by omega : j + 1 ≤ m)]; ring
  · rw [hge j (by omega) hgt.le, hge (j - 1) (by omega) (by omega),
      hge (j + 1) (by omega) (by omega), ite_eq_right_iff.mpr (by omega), add_zero]
    zify [hj_lo, hj_hi.le, (by omega : j + 1 ≤ m), (by omega : j - 1 ≤ m)]; ring

/-- **Logarithm-free discrete-Laplacian log-convexity**: if a nonnegative sequence `a 0, ..., a m`
satisfies `a j ^ 2 ≤ c j * a (j - 1) * a (j + 1)` for `1 ≤ j < m`, then for every `1 ≤ k < m`,
`a k ^ m ≤ (∏ j ∈ Ico 1 m, c j ^ min (k * (m - j)) (j * (m - k))) * a 0 ^ (m - k) * a m ^ k`. -/
theorem pow_le_prod_mul_endpoint_of_sq_le {m k : ℕ} (hk_lo : 1 ≤ k) (hk_hi : k < m)
    {a c : ℕ → ℝ} (ha : ∀ j ≤ m, 0 ≤ a j) (hc : ∀ j, 1 ≤ j → j < m → 0 ≤ c j)
    (hrec : ∀ j, 1 ≤ j → j < m → a j ^ 2 ≤ c j * a (j - 1) * a (j + 1)) :
    a k ^ m ≤ (∏ j ∈ Finset.Ico 1 m, c j ^ min (k * (m - j)) (j * (m - k))) *
      a 0 ^ (m - k) * a m ^ k := by
  let w : ℕ → ℕ := fun j ↦ min (k * (m - j)) (j * (m - k))
  by_cases hak : a k = 0
  · rw [hak, zero_pow (by omega : m ≠ 0)]
    exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun j hj ↦
      pow_nonneg (hc j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2) _)
      (pow_nonneg (ha 0 (Nat.zero_le m)) _)) (pow_nonneg (ha m le_rfl) _)
  have ha_pos : ∀ j ∈ Finset.Ico 1 m, 0 < a j := by
    intro j hj
    obtain ⟨hj1, hjm⟩ := Finset.mem_Ico.mp hj
    refine lt_of_le_of_ne (ha j hjm.le) (Ne.symm fun hj0 ↦ hak ?_)
    rcases lt_trichotomy j k with hlt | hjk | hgt
    · have hprop : ∀ d, j + d ≤ k → a (j + d) = 0 := fun d ↦ by
        induction d with
        | zero => intro _; simpa using hj0
        | succ d ih =>
          intro hd; have hsq := hrec (j + d + 1) (by omega) (by omega)
          rw [show j + d + 1 - 1 = j + d by omega, ih (by omega), mul_zero, zero_mul] at hsq
          exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      simpa [Nat.add_sub_of_le hlt.le] using hprop (k - j) (by omega)
    · exact hjk ▸ hj0
    · have hprop : ∀ d, d ≤ j - k → a (j - d) = 0 := fun d ↦ by
        induction d with
        | zero => intro _; simpa using hj0
        | succ d ih =>
          intro hd; have hsq := hrec (j - (d + 1)) (by omega) (by omega)
          rw [show j - (d + 1) + 1 = j - d by omega, ih (by omega), mul_zero] at hsq
          exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      simpa [Nat.sub_sub_self hgt.le] using hprop (j - k) le_rfl
  have hprod_le : ∏ j ∈ Finset.Ico 1 m, (a j ^ 2) ^ w j ≤
      ∏ j ∈ Finset.Ico 1 m, (c j * a (j - 1) * a (j + 1)) ^ w j :=
    Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (sq_nonneg _) _) fun j hj ↦
      pow_le_pow_left₀ (sq_nonneg _)
        (hrec j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2) (w j)
  let P : ℝ := ∏ j ∈ Finset.Ico 1 m, a j ^ (w (j - 1) + w (j + 1))
  have hLHS : ∏ j ∈ Finset.Ico 1 m, (a j ^ 2) ^ w j = a k ^ m * P := by
    rw [Finset.prod_congr rfl fun j hj ↦ by
      rw [← pow_mul, discreteGreen_laplacian hk_lo hk_hi (Finset.mem_Ico.mp hj).1
        (Finset.mem_Ico.mp hj).2, add_comm, pow_add], Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single k (fun _ _ hjk ↦ by simp [hjk])
      (fun h ↦ absurd (Finset.mem_Ico.mpr ⟨hk_lo, hk_hi⟩) h)]
    simp
  have hw1 : w 1 = m - k := by
    dsimp [w]; rw [one_mul]; exact min_eq_right (by zify [hk_hi.le, (by omega : 1 ≤ m)]; nlinarith)
  have hwm1 : w (m - 1) = k := by
    dsimp [w]; rw [show m - (m - 1) = 1 by omega, mul_one]
    exact min_eq_left (by zify [hk_hi.le, (by omega : 1 ≤ m)]; nlinarith)
  have hshiftL : ∏ j ∈ Finset.Ico 1 m, a (j - 1) ^ w j =
      a 0 ^ (m - k) * ∏ j ∈ Finset.Ico 1 m, a j ^ w (j + 1) := by
    rw [Finset.prod_bij (t := Finset.range (m - 1)) (g := fun j ↦ a j ^ w (j + 1))
        (fun j _ ↦ j - 1) (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega))
        (fun _ hj₁ _ hj₂ h ↦ by
          have := Finset.mem_Ico.mp hj₁; have := Finset.mem_Ico.mp hj₂; omega)
        (fun i hi ↦ ⟨i + 1, Finset.mem_Ico.mpr ⟨by omega, by
          have := Finset.mem_range.mp hi; omega⟩, by omega⟩)
        (fun j hj ↦ by rw [Nat.sub_add_cancel (Finset.mem_Ico.mp hj).1]),
      show Finset.range (m - 1) = insert 0 (Finset.Ico 1 (m - 1)) by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.prod_insert (by simp), zero_add, hw1]
    congr 1
    rw [show Finset.Ico 1 m = insert (m - 1) (Finset.Ico 1 (m - 1)) by
        ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
      Finset.prod_insert (by simp), Nat.sub_add_cancel (by omega), show w m = 0 by simp [w],
      pow_zero, one_mul]
  have hshiftR : ∏ j ∈ Finset.Ico 1 m, a (j + 1) ^ w j =
      (∏ j ∈ Finset.Ico 1 m, a j ^ w (j - 1)) * a m ^ k := by
    rw [Finset.prod_bij (t := Finset.Ico 2 (m + 1)) (g := fun j ↦ a j ^ w (j - 1))
        (fun j _ ↦ j + 1) (fun j hj ↦ Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hj; omega))
        (fun _ _ _ _ h ↦ by omega)
        (fun i hi ↦ ⟨i - 1, Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hi; omega),
          by have := Finset.mem_Ico.mp hi; omega⟩) (fun _ _ ↦ by simp),
      show Finset.Ico 2 (m + 1) = insert m (Finset.Ico 2 m) by
        ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
      Finset.prod_insert (by simp), hwm1, mul_comm]
    congr 1
    rw [show Finset.Ico 1 m = insert 1 (Finset.Ico 2 m) by
        ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
      Finset.prod_insert (by simp), Nat.sub_self, show w 0 = 0 by simp [w], pow_zero, one_mul]
  have hRHS : ∏ j ∈ Finset.Ico 1 m, (c j * a (j - 1) * a (j + 1)) ^ w j =
      (∏ j ∈ Finset.Ico 1 m, c j ^ w j) * a 0 ^ (m - k) * a m ^ k * P := by
    simp_rw [mul_pow, Finset.prod_mul_distrib]
    rw [hshiftL, hshiftR, show P = (∏ j ∈ Finset.Ico 1 m, a j ^ w (j + 1)) *
      (∏ j ∈ Finset.Ico 1 m, a j ^ w (j - 1)) by
        dsimp [P]; rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ by rw [← pow_add, add_comm]]
    ring
  rw [hLHS, hRHS] at hprod_le
  exact le_of_mul_le_mul_right hprod_le (Finset.prod_pos fun j hj ↦ pow_pos (ha_pos j hj) _)

/-- Explicit constant in the 1D whole-line Gagliardo–Nirenberg inequality:
`gnConst1D m k = (∏_{j=1}^{m-1} (2m/j - 1)^{min(k(m-j), j(m-k))})^{1/m}`. -/
def gnConst1D (m k : ℕ) : ℝ :=
  (∏ j ∈ Finset.Ico 1 m,
    (2 * (m : ℝ) / j - 1) ^ min (k * (m - j)) (j * (m - k))) ^ (1 / (m : ℝ))

theorem gnConst1D_def (m k : ℕ) :
    gnConst1D m k =
      (∏ j ∈ Finset.Ico 1 m,
        (2 * (m : ℝ) / j - 1) ^ min (k * (m - j)) (j * (m - k))) ^ (1 / (m : ℝ)) := rfl

/-- `TauCeti.gnConst1D m k ≥ 1` for all `m, k : ℕ`. -/
theorem one_le_gnConst1D (m k : ℕ) : 1 ≤ gnConst1D m k := by
  rw [gnConst1D_def]
  refine Real.one_le_rpow
    ((Finset.prod_const_one (s := Finset.Ico 1 m) (M := ℝ)).symm.trans_le
      (Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun j hj ↦ one_le_pow₀ ?_)) (by positivity)
  obtain ⟨hj1, hjm⟩ := Finset.mem_Ico.mp hj
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  linarith [(lt_div_iff₀ hj_pos).mpr (by linarith [show (j : ℝ) < m by exact_mod_cast hjm] :
    2 * (j : ℝ) < 2 * m)]

/-- `TauCeti.gnConst1D m k > 0` for all `m, k : ℕ`. -/
theorem gnConst1D_pos (m k : ℕ) : 0 < gnConst1D m k :=
  lt_of_lt_of_le zero_lt_one (one_le_gnConst1D m k)

@[simp] theorem gnConst1D_zero (m : ℕ) : gnConst1D m 0 = 1 := by simp [gnConst1D_def]

@[simp] theorem gnConst1D_self (m : ℕ) : gnConst1D m m = 1 := by simp [gnConst1D_def]

/-- Exact second-order Gagliardo–Nirenberg constant `gnConst1D 2 1 = √3`. -/
theorem gnConst1D_two_one : gnConst1D 2 1 = Real.sqrt 3 := by
  rw [gnConst1D_def, show Finset.Ico 1 2 = {1} by decide, Finset.prod_singleton, Real.sqrt_eq_rpow]
  norm_num

/-- **1D Gagliardo–Nirenberg interpolation inequality on `ℝ`**: for `1 ≤ k < m` and `f ∈ H^m(ℝ)`,
`‖f^{(k)}‖_{L^{2m/k}} ≤ gnConst1D m k · ‖f‖_{L^∞}^{(m - k) / m} · ‖f^{(m)}‖_{L^2}^{k / m}`. -/
theorem gagliardoNirenberg_oneDim {m k : ℕ} (hk_lo : 1 ≤ k) (hk_hi : k < m) {f : ℝ → ℝ}
    (hf : MemSobolevOneDim m f) :
    lpNormReal (2 * (m : ℝ) / k) (iteratedDeriv k f) ≤
      gnConst1D m k * linftyNormReal f ^ (((m : ℝ) - k) / m) *
        l2NormReal (iteratedDeriv m f) ^ ((k : ℝ) / m) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hf_bdd := hf.bddAbove_range_abs (by omega : 1 ≤ m)
  let a : ℕ → ℝ := fun j ↦
    if j = 0 then linftyNormReal f else lpNormReal (2 * (m : ℝ) / j) (iteratedDeriv j f)
  let c : ℕ → ℝ := fun j ↦ 2 * (m : ℝ) / j - 1
  have hc_nn : ∀ j, 1 ≤ j → j < m → 0 ≤ c j := fun j hj1 hjm ↦ by
    dsimp [c]; have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    linarith [(lt_div_iff₀ hj_pos).mpr (by linarith [show (j : ℝ) < m by exact_mod_cast hjm] :
      2 * (j : ℝ) < 2 * m)]
  have hpow := pow_le_prod_mul_endpoint_of_sq_le (a := a) (c := c) hk_lo hk_hi
    (fun j _ ↦ by
      dsimp [a]; split_ifs
      · exact linftyNormReal_nonneg hf_bdd
      · exact lpNormReal_nonneg _ _)
    hc_nn fun j hj1 hjm ↦ by
      by_cases hj_eq : j = 1
      · subst hj_eq; dsimp [a, c]; simp only [Nat.cast_one, div_one, iteratedDeriv_one]
        simpa [show 2 * (m : ℝ) / 2 = (m : ℝ) by ring] using
          lpNormReal_deriv_sq_le_linfty_mul_lpNormReal (by omega) hf
      · dsimp [a, c]; rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
        exact lpNormReal_iteratedDeriv_sq_le_mul (by omega) hjm hf
  rw [show a k = lpNormReal (2 * (m : ℝ) / k) (iteratedDeriv k f) by
        dsimp [a]; exact ite_eq_right_iff.mpr (by omega),
    show a 0 = linftyNormReal f by simp [a],
    show a m = l2NormReal (iteratedDeriv m f) by
      dsimp [a]; rw [ite_eq_right_iff.mpr (by omega),
        show 2 * (m : ℝ) / (m : ℝ) = 2 by field_simp, lpNormReal_two_eq_l2NormReal]] at hpow
  have hrpow := Real.rpow_le_rpow (pow_nonneg (lpNormReal_nonneg _ _) m) hpow
    (one_div_pos.mpr hm_pos).le
  have hprod_nn : 0 ≤ ∏ j ∈ Finset.Ico 1 m, c j ^ min (k * (m - j)) (j * (m - k)) :=
    Finset.prod_nonneg fun j hj ↦
      pow_nonneg (hc_nn j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2) _
  have hM_nn := linftyNormReal_nonneg hf_bdd; have hL2_nn := l2NormReal_nonneg (iteratedDeriv m f)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (lpNormReal_nonneg _ _), mul_one_div_cancel hm_pos.ne',
    Real.rpow_one, Real.mul_rpow (mul_nonneg hprod_nn (pow_nonneg hM_nn _)) (pow_nonneg hL2_nn _),
    Real.mul_rpow hprod_nn (pow_nonneg hM_nn _), ← Real.rpow_natCast (linftyNormReal f),
    ← Real.rpow_mul hM_nn, ← Real.rpow_natCast (l2NormReal (iteratedDeriv m f)),
    ← Real.rpow_mul hL2_nn, Nat.cast_sub hk_hi.le] at hrpow
  simpa only [gnConst1D_def, c, mul_one_div] using hrpow

/-! ### 3. 1D tame Moser product and Kato–Ponce commutator estimates -/

/-- Spatial derivative commutator `([∂_x^k, u] v)(x) := ∂_x^k (u v)(x) - u(x) ∂_x^k v(x)`. -/
def iteratedDerivCommutator (k : ℕ) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv k (fun y ↦ u y * v y) x - u x * iteratedDeriv k v x

theorem iteratedDerivCommutator_def (k : ℕ) (u v : ℝ → ℝ) (x : ℝ) :
    iteratedDerivCommutator k u v x =
      iteratedDeriv k (fun y ↦ u y * v y) x - u x * iteratedDeriv k v x := rfl

@[simp] theorem iteratedDerivCommutator_zero (u v : ℝ → ℝ) (x : ℝ) :
    iteratedDerivCommutator 0 u v x = 0 := by simp [iteratedDerivCommutator_def]

/-- Explicit constant in the 1D tame Moser product inequality in `L^2(ℝ)`. -/
def moserProdConst (l : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (l + 1), (l.choose k : ℝ) * gnConst1D l k * gnConst1D l (l - k)

theorem moserProdConst_def (l : ℕ) : moserProdConst l =
    ∑ k ∈ Finset.range (l + 1), (l.choose k : ℝ) * gnConst1D l k * gnConst1D l (l - k) := rfl

/-- `TauCeti.moserProdConst l ≥ 1` for every `l : ℕ`. -/
theorem one_le_moserProdConst (l : ℕ) : 1 ≤ moserProdConst l :=
  (show (1 : ℝ) ≤ (l.choose 0 : ℝ) * gnConst1D l 0 * gnConst1D l (l - 0) by simp).trans
    (Finset.single_le_sum (f := fun k ↦ (l.choose k : ℝ) * gnConst1D l k * gnConst1D l (l - k))
      (fun k _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (gnConst1D_pos l k).le)
        (gnConst1D_pos l (l - k)).le) (Finset.mem_range.mpr (Nat.zero_lt_succ l)))

/-- `TauCeti.moserProdConst l > 0` for every `l : ℕ`. -/
theorem moserProdConst_pos (l : ℕ) : 0 < moserProdConst l :=
  lt_of_lt_of_le zero_lt_one (one_le_moserProdConst l)

/-- Explicit constant in the 1D tame Kato–Ponce commutator inequality in `L^2(ℝ)`. -/
def katoPonceConst (l : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (l + 1), ((l + 1).choose (i + 1) : ℝ) * gnConst1D l i * gnConst1D l (l - i)

theorem katoPonceConst_def (l : ℕ) :
    katoPonceConst l = ∑ i ∈ Finset.range (l + 1),
      ((l + 1).choose (i + 1) : ℝ) * gnConst1D l i * gnConst1D l (l - i) := rfl

/-- `TauCeti.katoPonceConst l ≥ 1` for every `l : ℕ`. -/
theorem one_le_katoPonceConst (l : ℕ) : 1 ≤ katoPonceConst l :=
  (show (1 : ℝ) ≤ ((l + 1).choose (l + 1) : ℝ) * gnConst1D l l * gnConst1D l (l - l) by simp).trans
    (Finset.single_le_sum (f := fun i ↦ ((l + 1).choose (i + 1) : ℝ) * gnConst1D l i *
      gnConst1D l (l - i)) (fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (gnConst1D_pos l i).le) (gnConst1D_pos l (l - i)).le)
      (Finset.mem_range.mpr (Nat.lt_succ_self l)))

/-- `TauCeti.katoPonceConst l > 0` for every `l : ℕ`. -/
theorem katoPonceConst_pos (l : ℕ) : 0 < katoPonceConst l :=
  lt_of_lt_of_le zero_lt_one (one_le_katoPonceConst l)

private lemma linftyNormReal_nonneg_uncond (f : ℝ → ℝ) : 0 ≤ linftyNormReal f := by
  rw [linftyNormReal_def]
  exact Real.sSup_nonneg fun _ hy ↦ by rcases hy with ⟨x, rfl⟩; exact abs_nonneg (f x)

private lemma memLp_and_l2NormReal_fun_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, MemLp (f i) 2 volume) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 volume ∧
    l2NormReal (fun x ↦ ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, l2NormReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [show (fun _ : ℝ ↦ (0 : ℝ)) = 0 from rfl]⟩
  | insert a s ha ih =>
    have hfs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x by
      ext x; simp [Finset.sum_insert ha], Finset.sum_insert ha]
    exact ⟨(hf a (Finset.mem_insert_self a s)).add hfs.1,
      (l2NormReal_add_le (hf a (Finset.mem_insert_self a s)) hfs.1).trans
        (add_le_add_right hfs.2 _)⟩

/-- **Single-term tame Leibniz `L^2(ℝ)` bound**: for `k ≤ l` and `f, g ∈ H^l(ℝ)` (with `f` or `g`
bounded at the endpoints `k = 0` or `k = l`),
`‖f^{(k)} g^{(l-k)}‖_{L^2} ≤ C · (‖f‖_{L^∞} ‖g^{(l)}‖_{L^2} + ‖g‖_{L^∞} ‖f^{(l)}‖_{L^2})`
with `C = gnConst1D l k · gnConst1D l (l - k)`. -/
theorem l2NormReal_iteratedDeriv_mul_iteratedDeriv_le {l k : ℕ} (hkl : k ≤ l) {f g : ℝ → ℝ}
    (hf : MemSobolevOneDim l f) (hg : MemSobolevOneDim l g)
    (hf_bdd : k = 0 → BddAbove (range fun x : ℝ ↦ |f x|))
    (hg_bdd : k = l → BddAbove (range fun x : ℝ ↦ |g x|)) :
    MemLp (fun x ↦ iteratedDeriv k f x * iteratedDeriv (l - k) g x) 2 volume ∧
    l2NormReal (fun x ↦ iteratedDeriv k f x * iteratedDeriv (l - k) g x) ≤
      gnConst1D l k * gnConst1D l (l - k) *
        (linftyNormReal f * l2NormReal (iteratedDeriv l g) +
          linftyNormReal g * l2NormReal (iteratedDeriv l f)) := by
  have hM1_nn := linftyNormReal_nonneg_uncond f
  have hM2_nn := linftyNormReal_nonneg_uncond g
  by_cases hk0 : k = 0
  · subst hk0
    simp only [iteratedDeriv_zero, Nat.sub_zero, gnConst1D_zero, gnConst1D_self, mul_one, one_mul]
    exact ⟨memLp_two_mul_of_bdd_memLp_two hf.continuous.aestronglyMeasurable (hf_bdd rfl)
        (hg.memLp_iteratedDeriv le_rfl),
      (l2NormReal_mul_le_linfty_mul_l2 hf.continuous.aestronglyMeasurable (hf_bdd rfl)
        (hg.memLp_iteratedDeriv le_rfl)).trans
        (le_add_of_nonneg_right (mul_nonneg hM2_nn (l2NormReal_nonneg _)))⟩
  · by_cases hkl_eq : k = l
    · subst hkl_eq
      simp only [Nat.sub_self, iteratedDeriv_zero, gnConst1D_self, gnConst1D_zero, mul_one, one_mul]
      rw [show (fun x ↦ iteratedDeriv k f x * g x) = fun x ↦ g x * iteratedDeriv k f x by
        ext x; ring]
      exact ⟨memLp_two_mul_of_bdd_memLp_two hg.continuous.aestronglyMeasurable (hg_bdd rfl)
          (hf.memLp_iteratedDeriv le_rfl),
        (l2NormReal_mul_le_linfty_mul_l2 hg.continuous.aestronglyMeasurable (hg_bdd rfl)
          (hf.memLp_iteratedDeriv le_rfl)).trans
          (le_add_of_nonneg_left (mul_nonneg hM1_nn (l2NormReal_nonneg _)))⟩
    · have hl_pos : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hlk_cast : ((l - k : ℕ) : ℝ) = (l : ℝ) - k := Nat.cast_sub hkl
      have hlk_pos : (0 : ℝ) < (l : ℝ) - k := by
        linarith [show (k : ℝ) < l by exact_mod_cast (by omega : k < l)]
      set p : ℝ := 2 * (l : ℝ) / k; set q : ℝ := 2 * (l : ℝ) / ((l - k : ℕ) : ℝ)
      have hp_ge2 : 2 ≤ p := by dsimp [p]; rw [le_div_iff₀ hk_pos]; linarith
      have hq_ge2 : 2 ≤ q := by dsimp [q]; rw [hlk_cast, le_div_iff₀ hlk_pos]; linarith
      have hfk_mem := hf.memLp_iteratedDeriv_ofReal (by omega : k < l) hp_ge2
      have hglk_mem := hg.memLp_iteratedDeriv_ofReal (by omega : l - k < l) hq_ge2
      have hhold := integrable_and_integral_abs_rpow_mul_le (by linarith : 0 < p)
        (by linarith : 0 < q) zero_lt_two zero_lt_two
        (by dsimp [p, q]; rw [hlk_cast]; field_simp; ring) hfk_mem hglk_mem
      have hsq_eq : (fun x : ℝ ↦ (iteratedDeriv k f x * iteratedDeriv (l - k) g x) ^ 2) =
          fun x ↦ |iteratedDeriv k f x| ^ (2 : ℝ) * |iteratedDeriv (l - k) g x| ^ (2 : ℝ) := by
        ext x; simp only [Real.rpow_two, sq_abs, mul_pow]
      refine ⟨(memLp_two_iff_integrable_sq
        (hfk_mem.aestronglyMeasurable.mul hglk_mem.aestronglyMeasurable)).mpr (hsq_eq ▸ hhold.1),
        ?_⟩
      have hl2_le : l2NormReal (fun x ↦ iteratedDeriv k f x * iteratedDeriv (l - k) g x) ≤
          lpNormReal p (iteratedDeriv k f) * lpNormReal q (iteratedDeriv (l - k) g) := by
        rw [l2NormReal_def, hsq_eq]
        refine (Real.sqrt_le_sqrt hhold.2).trans_eq ?_
        rw [Real.rpow_two, Real.rpow_two, Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (lpNormReal_nonneg _ _), Real.sqrt_sq (lpNormReal_nonneg _ _)]
      set θ : ℝ := ((l : ℝ) - k) / l; set η : ℝ := (k : ℝ) / l
      set A := linftyNormReal f * l2NormReal (iteratedDeriv l g)
      set B := linftyNormReal g * l2NormReal (iteratedDeriv l f)
      have hgn_f := gagliardoNirenberg_oneDim (by omega : 1 ≤ k) (by omega : k < l) hf
      have hgn_g : lpNormReal q (iteratedDeriv (l - k) g) ≤
          gnConst1D l (l - k) * linftyNormReal g ^ η * l2NormReal (iteratedDeriv l g) ^ θ := by
        have h := gagliardoNirenberg_oneDim (by omega : 1 ≤ l - k) (by omega : l - k < l) hg
        rw [hlk_cast, show ((l : ℝ) - ((l : ℝ) - k)) / l = η by dsimp [η]; ring] at h
        simpa only [q, hlk_cast, θ] using h
      have hA_nn : 0 ≤ A := mul_nonneg hM1_nn (l2NormReal_nonneg _)
      have hB_nn : 0 ≤ B := mul_nonneg hM2_nn (l2NormReal_nonneg _)
      have hθ_nn : 0 ≤ θ := div_nonneg hlk_pos.le hl_pos.le
      have hη_nn : 0 ≤ η := div_nonneg hk_pos.le hl_pos.le
      have hθη : θ + η = 1 := by dsimp [θ, η]; field_simp; ring
      have hcomb := (hl2_le.trans (mul_le_mul hgn_f hgn_g (lpNormReal_nonneg _ _)
        (mul_nonneg (mul_nonneg (gnConst1D_pos l k).le (Real.rpow_nonneg hM1_nn _))
          (Real.rpow_nonneg (l2NormReal_nonneg _) _)))).trans_eq (show _ =
        gnConst1D l k * gnConst1D l (l - k) * (A ^ θ * B ^ η) by
          dsimp [A, B]; rw [Real.mul_rpow hM1_nn (l2NormReal_nonneg _),
            Real.mul_rpow hM2_nn (l2NormReal_nonneg _)]; ring)
      exact hcomb.trans (mul_le_mul_of_nonneg_left
        ((Real.geom_mean_le_arith_mean2_weighted hθ_nn hη_nn hA_nn hB_nn hθη).trans
          (add_le_add (mul_le_of_le_one_left hA_nn (by linarith))
            (mul_le_of_le_one_left hB_nn (by linarith))))
        (mul_nonneg (gnConst1D_pos l k).le (gnConst1D_pos l (l - k)).le))

private lemma l2NormReal_weighted_leibniz_sum_le {l : ℕ} (hl : 1 ≤ l) (w : ℕ → ℝ)
    (hw : ∀ k ∈ Finset.range (l + 1), 0 ≤ w k) {f g : ℝ → ℝ}
    (hf : MemSobolevOneDim l f) (hg : MemSobolevOneDim l g) :
    MemLp (fun x ↦ ∑ k ∈ Finset.range (l + 1),
      w k * (iteratedDeriv k f x * iteratedDeriv (l - k) g x)) 2 volume ∧
    l2NormReal (fun x ↦ ∑ k ∈ Finset.range (l + 1),
      w k * (iteratedDeriv k f x * iteratedDeriv (l - k) g x)) ≤
      (∑ k ∈ Finset.range (l + 1), w k * gnConst1D l k * gnConst1D l (l - k)) *
        (linftyNormReal f * l2NormReal (iteratedDeriv l g) +
          linftyNormReal g * l2NormReal (iteratedDeriv l f)) := by
  have hterm : ∀ k ∈ Finset.range (l + 1),
      MemLp (fun x ↦ w k * (iteratedDeriv k f x * iteratedDeriv (l - k) g x)) 2 volume ∧
      l2NormReal (fun x ↦ w k * (iteratedDeriv k f x * iteratedDeriv (l - k) g x)) ≤
        w k * gnConst1D l k * gnConst1D l (l - k) *
          (linftyNormReal f * l2NormReal (iteratedDeriv l g) +
            linftyNormReal g * l2NormReal (iteratedDeriv l f)) := by
    intro k hk
    have hsingle := l2NormReal_iteratedDeriv_mul_iteratedDeriv_le
      (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hf hg
      (fun _ ↦ hf.bddAbove_range_abs hl) (fun _ ↦ hg.bddAbove_range_abs hl)
    refine ⟨hsingle.1.const_mul _, ?_⟩
    rw [l2NormReal_const_mul, abs_of_nonneg (hw k hk)]
    exact (mul_le_mul_of_nonneg_left hsingle.2 (hw k hk)).trans_eq (by ring)
  have hsum := memLp_and_l2NormReal_fun_sum_le (Finset.range (l + 1)) _ fun k hk ↦ (hterm k hk).1
  refine ⟨hsum.1, hsum.2.trans ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun k hk ↦ (hterm k hk).2

/-- **1D tame Moser product estimate**: for `l : ℕ` and `f, g ∈ H^l(ℝ)` (with `f` bounded when
`l = 0`),
`‖∂_x^l(f g)‖_{L^2} ≤ moserProdConst l · (‖f‖_{L^∞} ‖∂_x^l g‖_{L^2} + ‖g‖_{L^∞} ‖∂_x^l f‖_{L^2})`.
-/
theorem l2NormReal_iteratedDeriv_mul_tame (l : ℕ) {f g : ℝ → ℝ}
    (hf : MemSobolevOneDim l f) (hg : MemSobolevOneDim l g)
    (hf_bdd : BddAbove (range fun x : ℝ ↦ |f x|)) :
    MemLp (iteratedDeriv l (fun x ↦ f x * g x)) 2 volume ∧
    l2NormReal (iteratedDeriv l (fun x ↦ f x * g x)) ≤
      moserProdConst l *
        (linftyNormReal f * l2NormReal (iteratedDeriv l g) +
          linftyNormReal g * l2NormReal (iteratedDeriv l f)) := by
  by_cases hl0 : l = 0
  · subst hl0
    simp only [iteratedDeriv_zero, moserProdConst_def, zero_add, Finset.range_one,
      Finset.sum_singleton, Nat.choose_self, Nat.cast_one, Nat.sub_self, gnConst1D_zero,
      mul_one, one_mul]
    exact ⟨memLp_two_mul_of_bdd_memLp_two hf.continuous.aestronglyMeasurable hf_bdd hg.memLp,
      (l2NormReal_mul_le_linfty_mul_l2 hf.continuous.aestronglyMeasurable hf_bdd hg.memLp).trans
        (le_add_of_nonneg_right
          (mul_nonneg (linftyNormReal_nonneg_uncond g) (l2NormReal_nonneg _)))⟩
  · rw [show iteratedDeriv l (fun x ↦ f x * g x) = fun x ↦ ∑ k ∈ Finset.range (l + 1),
          (l.choose k : ℝ) * (iteratedDeriv k f x * iteratedDeriv (l - k) g x) by
        ext x; simpa only [Pi.mul_def, mul_assoc] using
          iteratedDeriv_mul (n := l) (hf.contDiff.contDiffAt (x := x))
            (hg.contDiff.contDiffAt (x := x)), moserProdConst_def]
    exact l2NormReal_weighted_leibniz_sum_le (by omega) (fun k ↦ (l.choose k : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) hf hg

/-- **1D tame Moser product estimate for `l ≥ 1`**: uniform boundedness is automatic from
`H^l(ℝ) ↪ L^∞(ℝ)`. -/
theorem l2NormReal_iteratedDeriv_mul_tame_of_pos {l : ℕ} (hl : 1 ≤ l) {f g : ℝ → ℝ}
    (hf : MemSobolevOneDim l f) (hg : MemSobolevOneDim l g) :
    MemLp (iteratedDeriv l (fun x ↦ f x * g x)) 2 volume ∧
    l2NormReal (iteratedDeriv l (fun x ↦ f x * g x)) ≤
      moserProdConst l * (linftyNormReal f * l2NormReal (iteratedDeriv l g) +
        linftyNormReal g * l2NormReal (iteratedDeriv l f)) :=
  l2NormReal_iteratedDeriv_mul_tame l hf hg (hf.bddAbove_range_abs hl)

private lemma iteratedDerivCommutator_succ_eq_sum (l : ℕ) {u v : ℝ → ℝ}
    (hu : ContDiff ℝ (l + 1 : ℕ) u) (hv : ContDiff ℝ (l + 1 : ℕ) v) :
    iteratedDerivCommutator (l + 1) u v = fun x ↦ ∑ i ∈ Finset.range (l + 1),
      ((l + 1).choose (i + 1) : ℝ) * (iteratedDeriv i (deriv u) x * iteratedDeriv (l - i) v x) := by
  ext x
  have hmul : iteratedDeriv (l + 1) (fun y ↦ u y * v y) x =
      ∑ j ∈ Finset.range (l + 1 + 1), ((l + 1).choose j : ℝ) * iteratedDeriv j u x *
        iteratedDeriv (l + 1 - j) v x := by
    simpa [Pi.mul_def] using
      iteratedDeriv_mul (n := l + 1) (hu.contDiffAt (x := x)) (hv.contDiffAt (x := x))
  rw [iteratedDerivCommutator_def, hmul, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, iteratedDeriv_zero, one_mul, Nat.sub_zero,
    Nat.succ_sub_succ_eq_sub, add_sub_cancel_right, iteratedDeriv_succ', mul_assoc]

/-- **1D tame Kato–Ponce commutator estimate (gradient-Sobolev form)**: works whenever
`u ∈ C^{l+1}(ℝ)` with `∂_x u ∈ H^l(ℝ)` (even if `u ∉ L^2(ℝ)`), `v ∈ H^l(ℝ) ∩ C^{l+1}(ℝ)`,
and `v` is bounded. -/
theorem l2NormReal_iteratedDerivCommutator_tame_of_deriv (l : ℕ) {u v : ℝ → ℝ}
    (hu_cd : ContDiff ℝ (l + 1 : ℕ) u) (hdu : MemSobolevOneDim l (deriv u))
    (hv : MemSobolevOneDim l v) (hv_cd : ContDiff ℝ (l + 1 : ℕ) v)
    (hv_bdd : BddAbove (range fun x : ℝ ↦ |v x|)) :
    MemLp (iteratedDerivCommutator (l + 1) u v) 2 volume ∧
    l2NormReal (iteratedDerivCommutator (l + 1) u v) ≤
      katoPonceConst l * (linftyNormReal (deriv u) * l2NormReal (iteratedDeriv l v) +
        linftyNormReal v * l2NormReal (iteratedDeriv (l + 1) u)) := by
  rw [iteratedDerivCommutator_succ_eq_sum l hu_cd hv_cd]
  by_cases hl0 : l = 0
  · subst hl0
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
      Nat.sub_self, iteratedDeriv_zero, iteratedDeriv_one, one_mul, katoPonceConst_def,
      gnConst1D_zero, mul_one]
    rw [show (fun x ↦ deriv u x * v x) = fun x ↦ v x * deriv u x by ext x; ring]
    exact ⟨memLp_two_mul_of_bdd_memLp_two hv.continuous.aestronglyMeasurable hv_bdd hdu.memLp,
      (l2NormReal_mul_le_linfty_mul_l2 hv.continuous.aestronglyMeasurable hv_bdd hdu.memLp).trans
        (le_add_of_nonneg_left
          (mul_nonneg (linftyNormReal_nonneg_uncond (deriv u)) (l2NormReal_nonneg _)))⟩
  · have h := l2NormReal_weighted_leibniz_sum_le (by omega : 1 ≤ l)
      (fun i ↦ ((l + 1).choose (i + 1) : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) hdu hv
    rw [show iteratedDeriv l (deriv u) = iteratedDeriv (l + 1) u from
      (iteratedDeriv_succ' (n := l)).symm] at h
    simpa only [katoPonceConst_def] using h

/-- **1D tame Kato–Ponce commutator estimate**: for `l : ℕ`, `u ∈ H^{l+1}(ℝ)`, and
`v ∈ H^l(ℝ) ∩ C^{l+1}(ℝ)` with `v` bounded,
`‖[∂_x^{l+1}, u] v‖_{L^2} ≤ C · (‖∂_x u‖_{L^∞} ‖∂_x^l v‖_{L^2} + ‖v‖_{L^∞} ‖∂_x^{l+1} u‖_{L^2})`
with `C = katoPonceConst l`. -/
theorem l2NormReal_iteratedDerivCommutator_tame (l : ℕ) {u v : ℝ → ℝ}
    (hu : MemSobolevOneDim (l + 1) u) (hv : MemSobolevOneDim l v)
    (hv_cd : ContDiff ℝ (l + 1 : ℕ) v) (hv_bdd : BddAbove (range fun x : ℝ ↦ |v x|)) :
    MemLp (iteratedDerivCommutator (l + 1) u v) 2 volume ∧
    l2NormReal (iteratedDerivCommutator (l + 1) u v) ≤
      katoPonceConst l * (linftyNormReal (deriv u) * l2NormReal (iteratedDeriv l v) +
        linftyNormReal v * l2NormReal (iteratedDeriv (l + 1) u)) :=
  l2NormReal_iteratedDerivCommutator_tame_of_deriv l hu.contDiff hu.deriv hv hv_cd hv_bdd

/-- **1D tame Kato–Ponce commutator estimate for `l ≥ 1`**: uniform boundedness of `v` is
automatic from `H^l(ℝ) ↪ L^∞(ℝ)`. -/
theorem l2NormReal_iteratedDerivCommutator_tame_of_pos {l : ℕ} (hl : 1 ≤ l) {u v : ℝ → ℝ}
    (hu : MemSobolevOneDim (l + 1) u) (hv : MemSobolevOneDim l v)
    (hv_cd : ContDiff ℝ (l + 1 : ℕ) v) :
    MemLp (iteratedDerivCommutator (l + 1) u v) 2 volume ∧
    l2NormReal (iteratedDerivCommutator (l + 1) u v) ≤
      katoPonceConst l * (linftyNormReal (deriv u) * l2NormReal (iteratedDeriv l v) +
        linftyNormReal v * l2NormReal (iteratedDeriv (l + 1) u)) :=
  l2NormReal_iteratedDerivCommutator_tame l hu hv hv_cd (hv.bddAbove_range_abs hl)

/-! ### 4. Whole-line `L^1(ℝ)` time-derivative bounds -/

/-- **General `L^1(ℝ)` time-derivative bound**: if `τ ↦ ∫ |f(τ, x)| dx` is differentiable at `t`,
`f(τ, ·) ∈ L^1(ℝ)` on `[t, t + δ)`, `∂_t f(t, x) = f_t(x)` pointwise, and the right difference
quotients `|f(τ, x) - f(t, x)| / (τ - t)` are dominated by an integrable function `B`, then
`(d/dt) ∫ |f(t, x)| dx ≤ ∫ |f_t(x)| dx`. -/
theorem deriv_l1Norm_le_integral_abs_partialT {f : ℝ → ℝ → ℝ} {f_t B : ℝ → ℝ} {t δ : ℝ}
    (hδ : 0 < δ) (hdiff : DifferentiableAt ℝ (fun τ ↦ ∫ x : ℝ, |f τ x|) t)
    (hf_int_t : Integrable (f t) volume) (hf_int : ∀ τ ∈ Ioo t (t + δ), Integrable (f τ) volume)
    (hf_deriv : ∀ x : ℝ, HasDerivAt (fun τ ↦ f τ x) (f_t x) t) (hB_int : Integrable B volume)
    (hB_dom : ∀ τ ∈ Ioo t (t + δ), ∀ x : ℝ, |f τ x - f t x| / (τ - t) ≤ B x) :
    deriv (fun τ ↦ ∫ x : ℝ, |f τ x|) t ≤ ∫ x : ℝ, |f_t x| := by
  let τ : ℕ → ℝ := fun n ↦ t + δ / ((n : ℝ) + 2)
  have hτ_mem : ∀ n : ℕ, τ n ∈ Ioo t (t + δ) := fun n ↦ by
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    refine ⟨by linarith [div_pos hδ hpos], ?_⟩
    linarith [(div_lt_iff₀ hpos).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n] :
      δ < δ * ((n : ℝ) + 2))]
  have hτ_tendsto : Tendsto τ atTop (𝓝[≠] t) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa [τ] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
        Tendsto (fun n : ℕ ↦ δ / ((n : ℝ) + 2)) atTop (𝓝 0)),
      Eventually.of_forall fun n ↦ (hτ_mem n).1.ne'⟩
  have hLHS_tendsto : Tendsto (fun n : ℕ ↦
      ((∫ x : ℝ, |f (τ n) x|) - (∫ x : ℝ, |f t x|)) / (τ n - t)) atTop
      (𝓝 (deriv (fun s ↦ ∫ x : ℝ, |f s x|) t)) :=
    (hdiff.hasDerivAt.tendsto_slope.comp hτ_tendsto).congr fun n ↦ by
      simp only [Function.comp_def, slope_def_field]
  have hRHS_tendsto : Tendsto (fun n : ℕ ↦ ∫ x : ℝ, |f (τ n) x - f t x| / (τ n - t)) atTop
      (𝓝 (∫ x : ℝ, |f_t x|)) :=
    tendsto_integral_of_dominated_convergence B
      (fun n ↦ (((hf_int (τ n) (hτ_mem n)).sub hf_int_t).abs.div_const _).aestronglyMeasurable)
      hB_int (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (sub_pos.mpr (hτ_mem n).1).le)]
        exact hB_dom (τ n) (hτ_mem n) x)
      (Eventually.of_forall fun x ↦
        ((continuous_abs.tendsto (f_t x)).comp
          ((hf_deriv x).tendsto_slope.comp hτ_tendsto)).congr fun n ↦ by
          simp only [Function.comp_def, slope_def_field, abs_div,
            abs_of_pos (sub_pos.mpr (hτ_mem n).1)])
  refine le_of_tendsto_of_tendsto hLHS_tendsto hRHS_tendsto (Eventually.of_forall fun n ↦ ?_)
  have h1 := (hf_int (τ n) (hτ_mem n)).abs
  dsimp only
  rw [← integral_sub h1 hf_int_t.abs, ← integral_div]
  refine integral_mono ((h1.sub hf_int_t.abs).div_const _)
    (((hf_int (τ n) (hτ_mem n)).sub hf_int_t).abs.div_const _) fun x ↦
    div_le_div_of_nonneg_right (abs_sub_abs_le_abs_sub (f (τ n) x) (f t x))
      (sub_pos.mpr (hτ_mem n).1).le

private lemma hasDerivAt_exp_const_mul (ν s : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.exp (ν * τ)) (ν * Real.exp (ν * s)) s :=
  ((Real.hasDerivAt_exp (ν * s)).comp s ((hasDerivAt_id s).const_mul ν)).congr_deriv (by ring)

/-- **Exponentially weighted `L^1(ℝ)` time-derivative bound**: for any `ν : ℝ`, under the same
integrability and right difference-quotient domination on `f`,
`(d/dt) ∫ |f(t, x)| dx + ν ∫ |f(t, x)| dx ≤ ∫ |f_t(x) + ν f(t, x)| dx`. -/
theorem deriv_l1Norm_add_mul_le_integral_abs_damped_partialT {ν : ℝ} {f : ℝ → ℝ → ℝ}
    {f_t B : ℝ → ℝ} {t δ : ℝ} (hδ : 0 < δ)
    (hdiff : DifferentiableAt ℝ (fun τ ↦ ∫ x : ℝ, |f τ x|) t)
    (hf_int_t : Integrable (f t) volume) (hf_int : ∀ τ ∈ Ioo t (t + δ), Integrable (f τ) volume)
    (hf_deriv : ∀ x : ℝ, HasDerivAt (fun τ ↦ f τ x) (f_t x) t) (hB_int : Integrable B volume)
    (hB_dom : ∀ τ ∈ Ioo t (t + δ), ∀ x : ℝ, |f τ x - f t x| / (τ - t) ≤ B x) :
    deriv (fun τ ↦ ∫ x : ℝ, |f τ x|) t + ν * (∫ x : ℝ, |f t x|) ≤
      ∫ x : ℝ, |f_t x + ν * f t x| := by
  let g : ℝ → ℝ → ℝ := fun τ x ↦ Real.exp (ν * τ) * f τ x
  let g_t : ℝ → ℝ := fun x ↦ Real.exp (ν * t) * (f_t x + ν * f t x)
  let M : ℝ := Real.exp (|ν| * (|t| + δ))
  have hg_norm : (fun τ ↦ ∫ x : ℝ, |g τ x|) = fun τ ↦ Real.exp (ν * τ) * ∫ x : ℝ, |f τ x| := by
    ext τ; dsimp [g]; simp_rw [abs_mul, abs_of_pos (Real.exp_pos _), integral_const_mul]
  have hg_diff_at : HasDerivAt (fun τ ↦ ∫ x : ℝ, |g τ x|)
      (Real.exp (ν * t) * (deriv (fun τ ↦ ∫ x : ℝ, |f τ x|) t + ν * ∫ x : ℝ, |f t x|)) t := by
    rw [hg_norm]; exact ((hasDerivAt_exp_const_mul ν t).mul hdiff.hasDerivAt).congr_deriv (by ring)
  have hexp_le_M : ∀ s ∈ Icc t (t + δ), Real.exp (ν * s) ≤ M := fun s hs ↦
    Real.exp_le_exp.mpr ((le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr
        ⟨by linarith [hs.1, neg_abs_le t], by linarith [hs.2, le_abs_self t]⟩) (abs_nonneg ν)))
  have hB'_dom : ∀ τ ∈ Ioo t (t + δ), ∀ x : ℝ,
      |g τ x - g t x| / (τ - t) ≤ M * B x + |ν| * M * |f t x| := by
    intro τ hτ x
    have hsub_pos : 0 < τ - t := sub_pos.mpr hτ.1
    have hdiff_exp : |Real.exp (ν * τ) - Real.exp (ν * t)| / (τ - t) ≤ |ν| * M := by
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun s ↦ Real.exp (ν * s)) hτ.1
        (Continuous.continuousOn (by fun_prop)) (Differentiable.differentiableOn (by fun_prop))
      rw [← abs_of_pos hsub_pos, ← abs_div, ← hslope, (hasDerivAt_exp_const_mul ν c).deriv,
        abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hexp_le_M c ⟨hc.1.le, hc.2.le.trans hτ.2.le⟩) (abs_nonneg ν)
    calc |g τ x - g t x| / (τ - t)
        ≤ (Real.exp (ν * τ) * |f τ x - f t x| +
            |Real.exp (ν * τ) - Real.exp (ν * t)| * |f t x|) / (τ - t) := by
          refine div_le_div_of_nonneg_right ?_ hsub_pos.le
          rw [show g τ x - g t x = Real.exp (ν * τ) * (f τ x - f t x) +
            (Real.exp (ν * τ) - Real.exp (ν * t)) * f t x by dsimp [g]; ring]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      _ = Real.exp (ν * τ) * (|f τ x - f t x| / (τ - t)) +
            (|Real.exp (ν * τ) - Real.exp (ν * t)| / (τ - t)) * |f t x| := by ring
      _ ≤ M * B x + |ν| * M * |f t x| := add_le_add
          (mul_le_mul (hexp_le_M τ ⟨hτ.1.le, hτ.2.le⟩) (hB_dom τ hτ x)
            (div_nonneg (abs_nonneg _) hsub_pos.le) (Real.exp_pos _).le)
          (mul_le_mul_of_nonneg_right hdiff_exp (abs_nonneg _))
  have hmain := deriv_l1Norm_le_integral_abs_partialT (f_t := g_t) hδ hg_diff_at.differentiableAt
    (hf_int_t.const_mul _) (fun τ hτ ↦ (hf_int τ hτ).const_mul _)
    (fun x ↦ ((hasDerivAt_exp_const_mul ν t).mul (hf_deriv x)).congr_deriv (by dsimp [g_t]; ring))
    ((hB_int.const_mul M).add (hf_int_t.abs.const_mul (|ν| * M))) hB'_dom
  rw [hg_diff_at.deriv, show ∫ x : ℝ, |g_t x| = Real.exp (ν * t) * ∫ x : ℝ, |f_t x + ν * f t x| by
    dsimp [g_t]; simp_rw [abs_mul, abs_of_pos (Real.exp_pos _), integral_const_mul]] at hmain
  exact le_of_mul_le_mul_left hmain (Real.exp_pos (ν * t))

/-- **Damped `L^1(ℝ)` time-derivative bound (`ν ≥ 0`)**:
`(d/dt) ∫ |f(t, x)| dx ≤ ∫ |f_t(x) + ν f(t, x)| dx`. -/
theorem deriv_l1Norm_le_integral_abs_damped_partialT {ν : ℝ} (hν : 0 ≤ ν) {f : ℝ → ℝ → ℝ}
    {f_t B : ℝ → ℝ} {t δ : ℝ} (hδ : 0 < δ)
    (hdiff : DifferentiableAt ℝ (fun τ ↦ ∫ x : ℝ, |f τ x|) t)
    (hf_int_t : Integrable (f t) volume) (hf_int : ∀ τ ∈ Ioo t (t + δ), Integrable (f τ) volume)
    (hf_deriv : ∀ x : ℝ, HasDerivAt (fun τ ↦ f τ x) (f_t x) t) (hB_int : Integrable B volume)
    (hB_dom : ∀ τ ∈ Ioo t (t + δ), ∀ x : ℝ, |f τ x - f t x| / (τ - t) ≤ B x) :
    deriv (fun τ ↦ ∫ x : ℝ, |f τ x|) t ≤ ∫ x : ℝ, |f_t x + ν * f t x| := by
  have h := deriv_l1Norm_add_mul_le_integral_abs_damped_partialT (ν := ν) hδ hdiff
    hf_int_t hf_int hf_deriv hB_int hB_dom
  have hnn : 0 ≤ ν * ∫ x : ℝ, |f t x| :=
    mul_nonneg hν (integral_nonneg fun x : ℝ ↦ abs_nonneg (f t x))
  linarith

/-! ### 5. Non-vacuity and sharpness witnesses -/

/-- Active non-vacuity witness for `TauCeti.gagliardoNirenberg_oneDim` at `(m, k) = (2, 1)` on
`TauCeti.cauchyProfile`. -/
theorem gagliardoNirenberg_oneDim_cauchyProfile :
    0 < lpNormReal 4 (deriv cauchyProfile) ∧
    lpNormReal 4 (deriv cauchyProfile) ≤
      Real.sqrt 3 * linftyNormReal cauchyProfile ^ ((1 : ℝ) / 2) *
        l2NormReal (iteratedDeriv 2 cauchyProfile) ^ ((1 : ℝ) / 2) := by
  have hgn := gagliardoNirenberg_oneDim (m := 2) (k := 1) le_rfl (by decide)
    (memSobolevOneDim_cauchyProfile 2)
  rw [gnConst1D_two_one, iteratedDeriv_one] at hgn; norm_num at hgn
  refine ⟨?_, hgn⟩
  rw [lpNormReal_def]
  exact Real.rpow_pos_of_pos (integral_pos_of_integrable_nonneg_ne_zero
    (((contDiff_cauchyProfile.of_le (le_top : (1 : WithTop ℕ∞) ≤ ⊤)).continuous_deriv
      le_rfl).abs.rpow_const fun _ ↦ Or.inr (by norm_num))
    (integrable_abs_rpow_of_bdd_memLp_two (by norm_num)
      ((memSobolevOneDim_cauchyProfile 2).deriv.bddAbove_range_abs le_rfl)
      ((memSobolevOneDim_cauchyProfile 2).memLp_deriv (by decide)))
    (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (by rw [deriv_cauchyProfile]; positivity : |deriv cauchyProfile 1| ^ (4 : ℝ) ≠ 0)) (1 / 4 : ℝ)

/-- Non-vacuity witness for `TauCeti.l2NormReal_iteratedDerivCommutator_tame` on
`TauCeti.cauchyProfile` for every `l : ℕ`. -/
theorem l2NormReal_iteratedDerivCommutator_tame_cauchyProfile (l : ℕ) :
    MemLp (iteratedDerivCommutator (l + 1) cauchyProfile cauchyProfile) 2 volume ∧
    l2NormReal (iteratedDerivCommutator (l + 1) cauchyProfile cauchyProfile) ≤
      katoPonceConst l * (linftyNormReal (deriv cauchyProfile) *
        l2NormReal (iteratedDeriv l cauchyProfile) +
        linftyNormReal cauchyProfile * l2NormReal (iteratedDeriv (l + 1) cauchyProfile)) :=
  l2NormReal_iteratedDerivCommutator_tame l (memSobolevOneDim_cauchyProfile (l + 1))
    (memSobolevOneDim_cauchyProfile l) (contDiff_cauchyProfile.of_le le_top)
    ((memSobolevOneDim_cauchyProfile 1).bddAbove_range_abs le_rfl)

/-- Non-vacuity witness for `TauCeti.l2NormReal_iteratedDeriv_mul_tame` on
`TauCeti.cauchyProfile` for every `l : ℕ`. -/
theorem l2NormReal_iteratedDeriv_mul_tame_cauchyProfile (l : ℕ) :
    MemLp (iteratedDeriv l (fun x ↦ cauchyProfile x * cauchyProfile x)) 2 volume ∧
    l2NormReal (iteratedDeriv l (fun x ↦ cauchyProfile x * cauchyProfile x)) ≤
      moserProdConst l * (linftyNormReal cauchyProfile * l2NormReal (iteratedDeriv l cauchyProfile)
        + linftyNormReal cauchyProfile * l2NormReal (iteratedDeriv l cauchyProfile)) :=
  l2NormReal_iteratedDeriv_mul_tame l (memSobolevOneDim_cauchyProfile l)
    (memSobolevOneDim_cauchyProfile l)
    ((memSobolevOneDim_cauchyProfile 1).bddAbove_range_abs le_rfl)

/-- **Sharpness witness for the `L^1(ℝ)` time-derivative bounds**: for
`f(τ, x) = exp(-ν τ) · cauchyProfile(x)`, the damped inequality achieves exact equality `0 = 0`. -/
theorem deriv_l1Norm_exp_cauchyProfile_eq (ν t : ℝ) :
    let f : ℝ → ℝ → ℝ := fun τ x ↦ Real.exp (-ν * τ) * cauchyProfile x
    let f_t : ℝ → ℝ := fun x ↦ -ν * Real.exp (-ν * t) * cauchyProfile x
    deriv (fun τ ↦ ∫ x : ℝ, |f τ x|) t + ν * (∫ x : ℝ, |f t x|) =
      ∫ x : ℝ, |f_t x + ν * f t x| := by
  intro f f_t
  have hnorm : (fun τ ↦ ∫ x : ℝ, |f τ x|) = fun τ ↦ Real.exp (-ν * τ) * Real.pi := by
    ext τ; dsimp [f]; simp_rw [abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (cauchyProfile_pos _), integral_const_mul, integral_cauchyProfile]
  rw [hnorm, congrFun hnorm t, ((hasDerivAt_exp_const_mul (-ν) t).mul_const Real.pi).deriv,
    show (fun x : ℝ ↦ |f_t x + ν * f t x|) = fun _ ↦ 0 by
      ext x; dsimp [f, f_t]; rw [show -ν * Real.exp (-ν * t) * cauchyProfile x +
        ν * (Real.exp (-ν * t) * cauchyProfile x) = 0 by ring, abs_zero],
    integral_zero]; ring

end TauCeti
