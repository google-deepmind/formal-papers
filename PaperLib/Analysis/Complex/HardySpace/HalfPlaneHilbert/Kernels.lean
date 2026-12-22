/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.HalfPlaneHilbert.Basic
public import PaperLib.Analysis.Complex.HardySpace.Beurling
public import TauCeti.Analysis.Fourier.Hardy.ReproducingKernel

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Reproducing Kernels and $n$-th Derivative Kernels on $H^2(\mathbb{C}_+)$

This module constructs the Szegő reproducing kernel `Hardy.halfPlaneReproducingKernel`,
the $n$-th derivative reproducing kernels `Hardy.halfPlaneDerivKernel`, and the explicit
rational basis elements `Hardy.halfPlaneRationalPower` on `Hardy.HalfPlaneHardy`.

## Main declarations

- Reproducing kernels:
  `Hardy.halfPlaneReproducingKernel`, `Hardy.halfPlaneReproducingKernel_def`,
  `Hardy.inner_halfPlaneReproducingKernel`, `Hardy.inner_right_halfPlaneReproducingKernel`,
  `Hardy.halfPlaneFunction_halfPlaneReproducingKernel`,
  `Hardy.norm_halfPlaneReproducingKernel_sq`,
  `Hardy.halfPlaneReproducingKernel_ne_zero`, `Hardy.ae_halfPlaneReproducingKernel`,
  `Hardy.halfPlaneFunction_eq_integral`.
- Derivative kernels:
  `Hardy.halfPlaneDerivKernel`, `Hardy.halfPlaneFunction_halfPlaneDerivKernel`,
  `Hardy.halfPlaneDerivKernel_zero`, `Hardy.ae_halfPlaneDerivKernel`,
  `Hardy.inner_halfPlaneDerivKernel`, `Hardy.inner_right_halfPlaneDerivKernel`.
- Rational basis elements:
  `Hardy.halfPlaneRationalPower`, `Hardy.halfPlaneRationalPower_def`,
  `Hardy.halfPlaneFunction_halfPlaneRationalPower`, `Hardy.ae_halfPlaneRationalPower`,
  `Hardy.diskFunction_cayleyHardyEquiv_symm_rationalPower`,
  `Hardy.norm_halfPlaneRationalPower_zero_sq`.

## References

* Yuxia Liang, Jonathan R. Partington, *Cyclic nearly invariant subspaces for semigroups of
  isometries*, arXiv:2309.08306 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace Real

open TauCeti

namespace Hardy

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2R := Lp ℂ 2 (volume : Measure ℝ)

private abbrev LinfT := Lp ℂ ∞ μT

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma cont_toC : Continuous toC := continuous_subtypeVal.comp AddCircle.continuous_toCircle

private lemma add_conj_ne_zero {s w : ℂ} (hs : 0 ≤ s.re) (hw : 0 < w.re) :
    s + starRingEnd ℂ w ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at hre; linarith

private def radialSeqH (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma radialSeqH_pos (n : ℕ) : 0 < radialSeqH n := by
  have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  dsimp only [radialSeqH]; linarith

private lemma radialSeqH_lt_one (n : ℕ) : radialSeqH n < 1 := sub_lt_self 1 (by positivity)

private lemma tendsto_radialSeqH : Tendsto radialSeqH atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

private lemma memLp_inv_pow_add_conj (n : ℕ) {w : ℂ} (hw : 0 < w.re) :
    MemLp (fun y : ℝ ↦ (2 * (Real.pi : ℂ) * (Complex.I * (y : ℂ) + starRingEnd ℂ w) ^ (n + 1))⁻¹)
      2 (volume : Measure ℝ) := by
  have hcont : Continuous (fun y : ℝ ↦
      (2 * (Real.pi : ℂ) * (Complex.I * (y : ℂ) + starRingEnd ℂ w) ^ (n + 1))⁻¹) :=
    Continuous.inv₀ (continuous_const.mul (((continuous_const.mul Complex.continuous_ofReal).add
      continuous_const).pow (n + 1))) fun y ↦
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        (pow_ne_zero _ (add_conj_ne_zero (by simp) hw))
  have hnorm_sq (y : ℝ) :
      ‖Complex.I * (y : ℂ) + starRingEnd ℂ w‖ ^ 2 = w.re ^ 2 + (y - w.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hge (y : ℝ) : w.re ≤ ‖Complex.I * (y : ℂ) + starRingEnd ℂ w‖ := by
    have hsq : w.re ^ 2 ≤ ‖Complex.I * (y : ℂ) + starRingEnd ℂ w‖ ^ 2 := by
      rw [hnorm_sq]; linarith [sq_nonneg (y - w.im)]
    nlinarith [norm_nonneg (Complex.I * (y : ℂ) + starRingEnd ℂ w)]
  let C : ℝ := ((2 * Real.pi * w.re ^ n) ^ 2)⁻¹
  have hint_shift : Integrable (fun y : ℝ ↦ C * (w.re ^ 2 + (y - w.im) ^ 2)⁻¹) volume := by
    have hbase : Integrable (fun u : ℝ ↦ (w.re ^ 2 + u ^ 2)⁻¹) volume := by
      refine ((integrable_inv_one_add_sq.comp_div hw.ne').const_mul (w.re ^ 2)⁻¹).congr
        (Eventually.of_forall fun u ↦ ?_)
      have hre2 : w.re ^ 2 ≠ 0 := pow_ne_zero 2 hw.ne'; field_simp [hre2]
    exact (hbase.comp_sub_right w.im).const_mul C
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr
    (hint_shift.mono' (hcont.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_))
  have hnorm_pos : 0 < ‖Complex.I * (y : ℂ) + starRingEnd ℂ w‖ := lt_of_lt_of_le hw (hge y)
  have heq : ‖(2 * (Real.pi : ℂ) * (Complex.I * (y : ℂ) + starRingEnd ℂ w) ^ (n + 1))⁻¹‖ ^ 2 =
      ((2 * Real.pi * ‖Complex.I * (y : ℂ) + starRingEnd ℂ w‖ ^ n) ^ 2)⁻¹ *
        (w.re ^ 2 + (y - w.im) ^ 2)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, norm_pow, show (‖(2 : ℂ)‖ : ℝ) = 2 by norm_num,
      Complex.norm_of_nonneg Real.pi_pos.le, ← hnorm_sq y, pow_succ, inv_pow]
    field_simp [Real.pi_ne_zero, hnorm_pos.ne']; ring
  rw [Real.norm_of_nonneg (sq_nonneg _), heq]
  have hle1 : 2 * Real.pi * w.re ^ n ≤ 2 * Real.pi * ‖Complex.I * (y : ℂ) + starRingEnd ℂ w‖ ^ n :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le (hge y) n) (by positivity)
  have hle2 : ((2 * Real.pi * ‖Complex.I * (y : ℂ) + starRingEnd ℂ w‖ ^ n) ^ 2)⁻¹ ≤ C :=
    inv_anti₀ (sq_pos_of_pos (by positivity)) (pow_le_pow_left₀ (by positivity) hle1 2)
  exact mul_le_mul_of_nonneg_right hle2 (inv_nonneg.mpr (by positivity))

/-! ### Reproducing Kernels and $n$-th Derivative Kernels -/

section ReproducingAndDerivKernels

/-- The Szegő reproducing kernel $k_w \in H^2(\mathbb{C}_+)$ at $w \in \mathbb{C}_+$, whose
holomorphic extension is $s \mapsto (2\pi(s + \bar w))^{-1}$ and boundary value is
$y \mapsto (2\pi(i y + \bar w))^{-1}$. -/
def halfPlaneReproducingKernel (w : ℂ) (hw : 0 < w.re) : HalfPlaneHardy :=
  ((1 / ((Real.sqrt Real.pi : ℂ) * (1 + starRingEnd ℂ w))) : ℂ) •
    cayleyHardyEquiv (HardySpace.reproducingKernel
      ⟨cayleyHalfPlaneToDisk w, cayleyHalfPlaneToDisk_mem_ball
        (Complex.mem_openRightHalfPlane_iff.mpr hw)⟩)

/-- Explicit definitional formula for `Hardy.halfPlaneReproducingKernel`. -/
theorem halfPlaneReproducingKernel_def (w : ℂ) (hw : 0 < w.re) :
    halfPlaneReproducingKernel w hw =
      ((1 / ((Real.sqrt Real.pi : ℂ) * (1 + starRingEnd ℂ w))) : ℂ) •
        cayleyHardyEquiv (HardySpace.reproducingKernel
          ⟨cayleyHalfPlaneToDisk w, cayleyHalfPlaneToDisk_mem_ball
            (Complex.mem_openRightHalfPlane_iff.mpr hw)⟩) := by rfl

/-- **Reproducing property on $H^2(\mathbb{C}_+)$.** Pairing `halfPlaneReproducingKernel w hw`
on the left with $f \in H^2(\mathbb{C}_+)$ evaluates `f.halfPlaneFunction w`. -/
@[grind =]
theorem inner_halfPlaneReproducingKernel (w : ℂ) (hw : 0 < w.re) (f : HalfPlaneHardy) :
    ⟪halfPlaneReproducingKernel w hw, f⟫_ℂ = f.halfPlaneFunction w := by
  rw [halfPlaneReproducingKernel_def, inner_smul_left,
    ← cayleyHardyEquiv.apply_symm_apply f, cayleyHardyEquiv.inner_map_map,
    HardySpace.inner_reproducingKernel, HalfPlaneHardy.halfPlaneFunction_def,
    LinearIsometryEquiv.symm_apply_apply]
  simp only [map_div₀, map_one, map_mul, map_add, Complex.conj_ofReal,
    RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- Conjugate reproducing identity: `⟪f, halfPlaneReproducingKernel w hw⟫_ℂ = conj (f w)`. -/
theorem inner_right_halfPlaneReproducingKernel (w : ℂ) (hw : 0 < w.re) (f : HalfPlaneHardy) :
    ⟪f, halfPlaneReproducingKernel w hw⟫_ℂ = starRingEnd ℂ (f.halfPlaneFunction w) := by
  rw [← inner_conj_symm, inner_halfPlaneReproducingKernel]

/-- The holomorphic extension of `halfPlaneReproducingKernel w hw` on $\mathbb{C}_+$ is
$s \mapsto (2\pi(s + \bar w))^{-1}$. -/
@[simp]
theorem halfPlaneFunction_halfPlaneReproducingKernel (w : ℂ) (hw : 0 < w.re)
    {s : ℂ} (hs : 0 < s.re) :
    (halfPlaneReproducingKernel w hw).halfPlaneFunction s =
      (2 * (Real.pi : ℂ) * (s + starRingEnd ℂ w))⁻¹ := by
  rw [halfPlaneReproducingKernel_def, HalfPlaneHardy.halfPlaneFunction_smul,
    HalfPlaneHardy.halfPlaneFunction_cayleyHardyEquiv,
    HardySpace.diskFunction_reproducingKernel _ (norm_cayleyHalfPlaneToDisk_lt_one hs),
    ← cayleyHalfPlaneToDisk_conj, cayleyHalfPlaneToDisk_def, cayleyHalfPlaneToDisk_def]
  have hpi_sq : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs1 : 1 + s ≠ 0 := one_add_ne_zero_of_re_pos hs
  have hw1 : 1 + starRingEnd ℂ w ≠ 0 := one_add_ne_zero_of_re_pos (by simpa using hw)
  have hsw : s + starRingEnd ℂ w ≠ 0 := add_conj_ne_zero hs.le hw
  have hsub : 1 - (1 - starRingEnd ℂ w) / (1 + starRingEnd ℂ w) * ((1 - s) / (1 + s)) =
      2 * (s + starRingEnd ℂ w) / ((1 + starRingEnd ℂ w) * (1 + s)) := by
    field_simp [hs1, hw1]; ring
  rw [hsub]
  calc 1 / ((Real.sqrt Real.pi : ℂ) * (1 + starRingEnd ℂ w)) *
        (1 / ((Real.sqrt Real.pi : ℂ) * (1 + s)) *
          (2 * (s + starRingEnd ℂ w) / ((1 + starRingEnd ℂ w) * (1 + s)))⁻¹)
      = (2 * ((Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)) * (s + starRingEnd ℂ w))⁻¹ := by
          field_simp [hpi, hs1, hw1, hsw]
    _ = (2 * (Real.pi : ℂ) * (s + starRingEnd ℂ w))⁻¹ := by rw [hpi_sq]

/-- Exact squared $H^2(\mathbb{C}_+)$ norm of `halfPlaneReproducingKernel w hw`:
$\|k_w\|^2 = (4\pi\,\mathrm{Re}\,w)^{-1}$. -/
theorem norm_halfPlaneReproducingKernel_sq (w : ℂ) (hw : 0 < w.re) :
    ‖halfPlaneReproducingKernel w hw‖ ^ 2 = (4 * Real.pi * w.re)⁻¹ := by
  have hpos : 0 < 4 * Real.pi * w.re := by positivity
  have hw2 : w + starRingEnd ℂ w = ((2 * w.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp; ring
  calc ‖halfPlaneReproducingKernel w hw‖ ^ 2
      = ‖⟪halfPlaneReproducingKernel w hw, halfPlaneReproducingKernel w hw⟫_ℂ‖ := by
          rw [← inner_self_re_eq_norm, inner_self_eq_norm_sq]
    _ = ‖(2 * (Real.pi : ℂ) * (w + starRingEnd ℂ w))⁻¹‖ := by
          rw [inner_halfPlaneReproducingKernel,
            halfPlaneFunction_halfPlaneReproducingKernel w hw hw]
    _ = (4 * Real.pi * w.re)⁻¹ := by
          have h4 : 2 * (Real.pi : ℂ) * ((2 * w.re : ℝ) : ℂ) =
              ((4 * Real.pi * w.re : ℝ) : ℂ) := by
            push_cast; ring
          rw [hw2, h4, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hpos)]

/-- Every half-plane reproducing kernel is nonzero. -/
@[simp]
theorem halfPlaneReproducingKernel_ne_zero (w : ℂ) (hw : 0 < w.re) :
    halfPlaneReproducingKernel w hw ≠ 0 := by
  have h := norm_halfPlaneReproducingKernel_sq w hw
  intro h0
  rw [h0, norm_zero, sq, mul_zero] at h
  exact (inv_pos.mpr (by positivity : 0 < 4 * Real.pi * w.re)).ne h

/-- Almost-everywhere boundary value of `halfPlaneReproducingKernel w hw` on $\mathbb{R}$. -/
theorem ae_halfPlaneReproducingKernel (w : ℂ) (hw : 0 < w.re) :
    ((halfPlaneReproducingKernel w hw : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦ (2 * (Real.pi : ℂ) * (Complex.I * (y : ℂ) + starRingEnd ℂ w))⁻¹ := by
  refine (halfPlaneReproducingKernel w hw).ae_eq_of_continuousAt_halfPlaneFunction
    (F := fun s : ℂ ↦ (2 * (Real.pi : ℂ) * (s + starRingEnd ℂ w))⁻¹)
    (fun s hs ↦ halfPlaneFunction_halfPlaneReproducingKernel w hw
      (Complex.mem_openRightHalfPlane_iff.mp hs))
    (Eventually.of_forall fun _ ↦ ?_)
  exact (continuousAt_const.mul (continuousAt_id.add continuousAt_const)).inv₀
    (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (add_conj_ne_zero (by simp) hw))

/-- Integral Cauchy reproducing formula on $H^2(\mathbb{C}_+)$. -/
theorem halfPlaneFunction_eq_integral (f : HalfPlaneHardy) {w : ℂ} (hw : 0 < w.re) :
    f.halfPlaneFunction w =
      ∫ y : ℝ, (2 * (Real.pi : ℂ) * (w - Complex.I * (y : ℂ)))⁻¹ *
        (f : Lp ℂ 2 (volume : Measure ℝ)) y := by
  rw [← inner_halfPlaneReproducingKernel w hw f]
  change ⟪(halfPlaneReproducingKernel w hw : L2R), (f : L2R)⟫_ℂ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_halfPlaneReproducingKernel w hw] with y hy
  rw [hy, RCLike.inner_apply, map_inv₀, map_mul, map_mul, map_ofNat, Complex.conj_ofReal,
    map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
    RingHom.id_apply, show -Complex.I * (y : ℂ) + w = w - Complex.I * (y : ℂ) by ring, mul_comm]

private lemma cauchyKernel_dom_bound {w z : ℂ} {y : ℝ} (hw : 0 < w.re)
    (hz : z ∈ Metric.ball w (w.re / 2)) (m : ℕ) :
    ‖(2 * (Real.pi : ℂ) * (z - Complex.I * (y : ℂ)) ^ m)⁻¹‖ ≤
      (2 + (|w.im| + w.re / 2) / (w.re / 2)) ^ m *
        ‖(2 * (Real.pi : ℂ) * (Complex.I * (y : ℂ) + ((w.re / 2 : ℝ) : ℂ)) ^ m)⁻¹‖ := by
  set r0 : ℝ := w.re / 2
  have hr0 : 0 < r0 := half_pos hw
  have hdist : ‖z - w‖ < r0 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hre_z : r0 < z.re := by
    have h1 := (abs_lt.mp (lt_of_le_of_lt
      (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - w)) hdist)).1
    have hwr : r0 = w.re - r0 := by dsimp only [r0]; ring
    linarith
  have h1 : r0 ≤ ‖z - Complex.I * (y : ℂ)‖ := by
    have hre : z.re ≤ ‖z - Complex.I * (y : ℂ)‖ := by
      have := Complex.abs_re_le_norm (z - Complex.I * (y : ℂ))
      simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero] at this
      exact (le_abs_self z.re).trans this
    linarith
  have h2 : |y - z.im| ≤ ‖z - Complex.I * (y : ℂ)‖ := by
    have := Complex.abs_im_le_norm (z - Complex.I * (y : ℂ))
    simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero,
      Complex.I_im, Complex.ofReal_re, one_mul, zero_add] at this
    rwa [abs_sub_comm] at this
  have him_z : |z.im - w.im| < r0 := lt_of_le_of_lt
    (by simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - w)) hdist
  have h3 : |z.im| ≤ |w.im| + r0 := by have := abs_sub_abs_le_abs_sub z.im w.im; linarith
  have h4 : |y| ≤ ‖z - Complex.I * (y : ℂ)‖ + (|w.im| + r0) := by
    have := abs_sub_abs_le_abs_sub y z.im; linarith
  have h5 : ‖Complex.I * (y : ℂ) + (r0 : ℂ)‖ ≤ r0 + |y| := by
    calc ‖Complex.I * (y : ℂ) + (r0 : ℂ)‖
        ≤ ‖Complex.I * (y : ℂ)‖ + ‖(r0 : ℂ)‖ := norm_add_le _ _
      _ = |y| + r0 := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_of_nonneg hr0.le]
      _ = r0 + |y| := add_comm _ _
  let K : ℝ := 2 + (|w.im| + r0) / r0
  have hnorm_le : ‖Complex.I * (y : ℂ) + (r0 : ℂ)‖ ≤ K * ‖z - Complex.I * (y : ℂ)‖ := by
    have hmul1 : |w.im| + r0 ≤ ((|w.im| + r0) / r0) * ‖z - Complex.I * (y : ℂ)‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr0]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hKeq : K * ‖z - Complex.I * (y : ℂ)‖ =
        2 * ‖z - Complex.I * (y : ℂ)‖ + ((|w.im| + r0) / r0) * ‖z - Complex.I * (y : ℂ)‖ := by
      dsimp only [K]; ring
    linarith
  have hpow_le : ‖Complex.I * (y : ℂ) + (r0 : ℂ)‖ ^ m ≤ K ^ m * ‖z - Complex.I * (y : ℂ)‖ ^ m := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le m
  have hir_pos : 0 < ‖Complex.I * (y : ℂ) + (r0 : ℂ)‖ := norm_pos_iff.mpr fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre; linarith
  have hinv_le : (‖z - Complex.I * (y : ℂ)‖ ^ m)⁻¹ ≤
      K ^ m * (‖Complex.I * (y : ℂ) + (r0 : ℂ)‖ ^ m)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ (pow_pos (lt_of_lt_of_le hr0 h1) _), mul_assoc,
      inv_mul_eq_div, mul_div_assoc', le_div_iff₀ (pow_pos hir_pos _), one_mul]
    exact hpow_le
  rw [norm_inv, norm_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
    mul_inv, mul_inv, mul_inv, mul_inv]
  calc ‖(2 : ℂ)‖⁻¹ * ‖(Real.pi : ℂ)‖⁻¹ * (‖z - Complex.I * (y : ℂ)‖ ^ m)⁻¹
      ≤ ‖(2 : ℂ)‖⁻¹ * ‖(Real.pi : ℂ)‖⁻¹ *
          (K ^ m * (‖Complex.I * (y : ℂ) + (r0 : ℂ)‖ ^ m)⁻¹) := by gcongr
    _ = K ^ m * (‖(2 : ℂ)‖⁻¹ * ‖(Real.pi : ℂ)‖⁻¹ *
          (‖Complex.I * (y : ℂ) + (r0 : ℂ)‖ ^ m)⁻¹) := by ring

private lemma iteratedDeriv_halfPlaneFunction_eq_integral (f : HalfPlaneHardy) (n : ℕ) :
    ∀ {w : ℂ}, 0 < w.re →
      iteratedDeriv n f.halfPlaneFunction w =
        ((-1 : ℂ) ^ n * (Nat.factorial n : ℂ)) *
          ∫ y : ℝ, (2 * (Real.pi : ℂ) * (w - Complex.I * (y : ℂ)) ^ (n + 1))⁻¹ * (f : L2R) y := by
  induction n with
  | zero => intro w hw; simpa [one_mul] using halfPlaneFunction_eq_integral f hw
  | succ n ih =>
    intro w hw
    let r0 : ℝ := w.re / 2
    have hr0 : 0 < r0 := half_pos hw
    have hre_lb : ∀ z ∈ Metric.ball w r0, r0 < z.re := fun z hz ↦ by
      have hdist : ‖z - w‖ < r0 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have h1 := (abs_lt.mp (lt_of_le_of_lt
        (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - w)) hdist)).1
      have hwr : r0 = w.re - r0 := by dsimp only [r0]; ring
      linarith
    have hsub_ne : ∀ (z : ℂ) (y : ℝ), 0 < z.re → z - Complex.I * (y : ℂ) ≠ 0 :=
      fun z y hz h ↦ by
        have hre := congrArg Complex.re h
        simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
          Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre; linarith
    let F : ℂ → ℝ → ℂ := fun z y ↦
      (2 * (Real.pi : ℂ) * (z - Complex.I * (y : ℂ)) ^ (n + 1))⁻¹ * (f : L2R) y
    let F' : ℂ → ℝ → ℂ := fun z y ↦
      (-((n + 1 : ℕ) : ℂ)) *
        (2 * (Real.pi : ℂ) * (z - Complex.I * (y : ℂ)) ^ (n + 2))⁻¹ * (f : L2R) y
    have hF_meas : ∀ z, 0 < z.re → AEStronglyMeasurable (F z) volume := fun z hz ↦
      ((Continuous.inv₀ (continuous_const.mul ((continuous_const.sub
        (continuous_const.mul Complex.continuous_ofReal)).pow (n + 1))) fun y ↦
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          (pow_ne_zero _ (hsub_ne z y hz))).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable (f : L2R))
    have hF'_meas : AEStronglyMeasurable (F' w) volume :=
      ((continuous_const.mul (Continuous.inv₀ (continuous_const.mul ((continuous_const.sub
        (continuous_const.mul Complex.continuous_ofReal)).pow (n + 2))) fun y ↦
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          (pow_ne_zero _ (hsub_ne w y hw)))).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable (f : L2R))
    have hF_int : Integrable (F w) volume := by
      have hconj : (fun y : ℝ ↦ (2 * (Real.pi : ℂ) * (w - Complex.I * (y : ℂ)) ^ (n + 1))⁻¹) =
          star (fun y : ℝ ↦
            (2 * (Real.pi : ℂ) * (Complex.I * (y : ℂ) + starRingEnd ℂ w) ^ (n + 1))⁻¹) := by
        funext y
        simp only [Pi.star_apply, RCLike.star_def, map_inv₀, map_mul, map_pow, map_ofNat,
          Complex.conj_ofReal, map_add, Complex.conj_I, RingHomCompTriple.comp_apply,
          RingHom.id_apply]; ring_nf
      exact (hconj ▸ (memLp_inv_pow_add_conj n hw).star).integrable_mul (Lp.memLp (f : L2R))
    let K : ℝ := 2 + (|w.im| + r0) / r0
    let bfn : ℝ → ℝ := fun y ↦ (((n + 1 : ℕ) : ℝ) * K ^ (n + 2)) *
      (‖(2 * (Real.pi : ℂ) * (Complex.I * (y : ℂ) + (r0 : ℂ)) ^ (n + 2))⁻¹‖ * ‖(f : L2R) y‖)
    have hbound_int : Integrable bfn volume := by
      have hmem0 := memLp_inv_pow_add_conj (n + 1) (w := (r0 : ℂ)) (by simpa using hr0)
      have hmem_norm : MemLp (fun y : ℝ ↦
          ‖(2 * (Real.pi : ℂ) * (Complex.I * (y : ℂ) + (r0 : ℂ)) ^ (n + 2))⁻¹‖) 2 volume := by
        simpa [Complex.conj_ofReal] using hmem0.norm
      exact (hmem_norm.integrable_mul (Lp.memLp (f : L2R)).norm).const_mul _
    have h_bound : ∀ᵐ y ∂volume, ∀ z ∈ Metric.ball w r0, ‖F' z y‖ ≤ bfn y := by
      refine Eventually.of_forall fun y z hz ↦ ?_
      have hbd := cauchyKernel_dom_bound (y := y) hw hz (n + 2)
      dsimp only [F', bfn]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_natCast]
      calc ((n + 1 : ℕ) : ℝ) *
            ‖(2 * (Real.pi : ℂ) * (z - Complex.I * (y : ℂ)) ^ (n + 2))⁻¹‖ * ‖(f : L2R) y‖
          ≤ ((n + 1 : ℕ) : ℝ) *
            (K ^ (n + 2) * ‖(2 * (Real.pi : ℂ) * (Complex.I * (y : ℂ) + (r0 : ℂ)) ^ (n + 2))⁻¹‖) *
            ‖(f : L2R) y‖ := by gcongr
        _ = ((n + 1 : ℕ) : ℝ) * K ^ (n + 2) *
            (‖(2 * (Real.pi : ℂ) * (Complex.I * (y : ℂ) + (r0 : ℂ)) ^ (n + 2))⁻¹‖ *
              ‖(f : L2R) y‖) := by ring
    have h_diff : ∀ᵐ y ∂volume, ∀ z ∈ Metric.ball w r0, HasDerivAt (F · y) (F' z y) z := by
      refine Eventually.of_forall fun y z hz ↦ ?_
      have hne := hsub_ne z y (lt_trans hr0 (hre_lb z hz))
      have h2 : HasDerivAt (fun u : ℂ ↦ 2 * (Real.pi : ℂ) * (u - Complex.I * (y : ℂ)) ^ (n + 1))
          (2 * (Real.pi : ℂ) * (((n + 1 : ℕ) : ℂ) * (z - Complex.I * (y : ℂ)) ^ n)) z := by
        simpa [mul_one] using ((((hasDerivAt_id z).sub_const _).pow (n + 1)).const_mul
          (2 * (Real.pi : ℂ)))
      have h4 := (h2.inv (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (pow_ne_zero _ hne))).mul_const ((f : L2R) y)
      convert h4 using 1
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      dsimp only [F']; field_simp [hpi, hne]; ring
    have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds w hr0) (Filter.eventually_of_mem (Metric.ball_mem_nhds w hr0) fun z hz ↦
        hF_meas z (lt_trans hr0 (hre_lb z hz)))
      hF_int hF'_meas h_bound hbound_int h_diff).2
    have hcongr : iteratedDeriv n f.halfPlaneFunction =ᶠ[𝓝 w]
        fun z ↦ ((-1 : ℂ) ^ n * (Nat.factorial n : ℂ)) * ∫ y : ℝ, F z y :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds w hr0) fun z hz ↦
        ih (lt_trans hr0 (hre_lb z hz))
    rw [iteratedDeriv_succ, hcongr.deriv_eq,
      (hderiv_int.const_mul ((-1 : ℂ) ^ n * (Nat.factorial n : ℂ))).deriv]
    have hpull : ∫ y : ℝ, F' w y = (-((n + 1 : ℕ) : ℂ)) *
        ∫ y : ℝ, (2 * (Real.pi : ℂ) * (w - Complex.I * (y : ℂ)) ^ (n + 2))⁻¹ * (f : L2R) y := by
      simp_rw [F', mul_assoc]; exact integral_const_mul (-((n + 1 : ℕ) : ℂ)) _
    rw [hpull, Nat.factorial_succ, Nat.cast_mul, pow_succ]; ring

private def halfPlaneDerivKernelDiskFn (n : ℕ) (w : ℂ) (z : ℂ) : ℂ :=
  ((Real.sqrt Real.pi : ℂ) / ((Real.pi : ℂ) * (1 + starRingEnd ℂ w) ^ (n + 1))) *
    ((1 + z) ^ n * (1 - starRingEnd ℂ (cayleyHalfPlaneToDisk w) * z)⁻¹ ^ (n + 1))

private lemma halfPlaneDerivKernelDisk_bound (n : ℕ) {w : ℂ} (hw : 0 < w.re) :
    ∃ M : ℝ, ∀ z : ℂ, ‖z‖ ≤ 1 →
      1 - starRingEnd ℂ (cayleyHalfPlaneToDisk w) * z ≠ 0 ∧
        ‖halfPlaneDerivKernelDiskFn n w z‖ ≤ M := by
  set ζ : ℂ := starRingEnd ℂ (cayleyHalfPlaneToDisk w)
  have hζ : ‖ζ‖ < 1 := by rw [Complex.norm_conj]; exact norm_cayleyHalfPlaneToDisk_lt_one hw
  have hden_ge (z : ℂ) (hz : ‖z‖ ≤ 1) : 1 - ‖ζ‖ ≤ ‖1 - ζ * z‖ := by
    have h1 : ‖ζ * z‖ ≤ ‖ζ‖ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hz
    have h2 := norm_sub_norm_le (1 : ℂ) (ζ * z); rw [norm_one] at h2; linarith
  refine ⟨‖(Real.sqrt Real.pi : ℂ) / ((Real.pi : ℂ) * (1 + starRingEnd ℂ w) ^ (n + 1))‖ *
      (2 ^ n * ((1 - ‖ζ‖)⁻¹) ^ (n + 1)), fun z hz ↦ ⟨norm_pos_iff.mp
        (lt_of_lt_of_le (sub_pos.mpr hζ) (hden_ge z hz)), ?_⟩⟩
  dsimp only [halfPlaneDerivKernelDiskFn]
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_inv]
  have h1z : ‖1 + z‖ ≤ 2 := by
    calc ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; linarith
      _ = 2 := by norm_num
  have hinv : ‖1 - ζ * z‖⁻¹ ≤ (1 - ‖ζ‖)⁻¹ := inv_anti₀ (sub_pos.mpr hζ) (hden_ge z hz)
  gcongr

private lemma memLp_halfPlaneDerivKernelDiskFn (n : ℕ) {w : ℂ} (hw : 0 < w.re) :
    MemLp (fun t : UnitAddCircle ↦ halfPlaneDerivKernelDiskFn n w (toC t)) ∞ μT := by
  obtain ⟨M, hM⟩ := halfPlaneDerivKernelDisk_bound n hw
  have hcont : Continuous fun t : UnitAddCircle ↦ halfPlaneDerivKernelDiskFn n w (toC t) :=
    continuous_const.mul (((continuous_const.add cont_toC).pow n).mul
      ((Continuous.inv₀ (continuous_const.sub (continuous_const.mul cont_toC))
        fun t ↦ (hM (toC t) (by rw [Circle.norm_coe])).1).pow (n + 1)))
  exact memLp_top_of_bound hcont.aestronglyMeasurable M
    (Eventually.of_forall fun t ↦ (hM (toC t) (by rw [Circle.norm_coe])).2)

private def halfPlaneDerivKernelDisk (n : ℕ) (w : ℂ) (hw : 0 < w.re) : LinfT :=
  (memLp_halfPlaneDerivKernelDiskFn n hw).toLp _

private lemma halfPlaneDerivKernelDisk_spec (n : ℕ) {w : ℂ} (hw : 0 < w.re) :
    halfPlaneDerivKernelDisk n w hw ∈ hardyMultiplierAlgebra ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        (toeplitz (halfPlaneDerivKernelDisk n w hw) (hardyBasis 0)).diskFunction z =
          halfPlaneDerivKernelDiskFn n w z := by
  obtain ⟨M, hM⟩ := halfPlaneDerivKernelDisk_bound n hw
  have hdiff : DifferentiableOn ℂ (halfPlaneDerivKernelDiskFn n w) (Metric.ball 0 1) :=
    (differentiableOn_const _).mul
      ((((differentiableOn_const 1).add differentiableOn_id).pow n).mul
        ((((differentiableOn_const 1).sub
          ((differentiableOn_const (starRingEnd ℂ (cayleyHalfPlaneToDisk w))).mul
            differentiableOn_id)).inv
          fun z hz ↦ (hM z (mem_ball_zero_iff.mp hz).le).1).pow (n + 1)))
  have hrad : ∀ᵐ t : UnitAddCircle ∂μT,
      Tendsto (fun k ↦ halfPlaneDerivKernelDiskFn n w ((radialSeqH k : ℂ) * toC t))
        atTop (𝓝 (halfPlaneDerivKernelDisk n w hw t)) := by
    filter_upwards [(memLp_halfPlaneDerivKernelDiskFn n hw).coeFn_toLp] with t ht
    rw [halfPlaneDerivKernelDisk, ht]
    have hct : ContinuousAt (halfPlaneDerivKernelDiskFn n w) (toC t) :=
      continuousAt_const.mul (((continuousAt_const.add continuousAt_id).pow n).mul
        ((ContinuousAt.inv₀ (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
          (hM (toC t) (by rw [Circle.norm_coe])).1).pow (n + 1)))
    exact hct.tendsto.comp (by
      simpa using ((Complex.continuous_ofReal.tendsto 1).comp tendsto_radialSeqH).mul_const _)
  exact mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae hdiff
    (fun z hz ↦ (hM z (mem_ball_zero_iff.mp hz).le).2)
    radialSeqH_pos radialSeqH_lt_one tendsto_radialSeqH hrad

/-- The $n$-th derivative reproducing kernel $k_{w, n} \in H^2(\mathbb{C}_+)$ at
$w \in \mathbb{C}_+$, whose holomorphic extension is $s \mapsto (2\pi(s + \bar w)^{n+1})^{-1}$
and boundary value is $y \mapsto (2\pi(i y + \bar w)^{n+1})^{-1}$. -/
def halfPlaneDerivKernel (n : ℕ) (w : ℂ) (hw : 0 < w.re) : HalfPlaneHardy :=
  cayleyHardyEquiv (toeplitz (halfPlaneDerivKernelDisk n w hw) (hardyBasis 0))

/-- The holomorphic extension of `halfPlaneDerivKernel n w hw` on $\mathbb{C}_+$ is
$s \mapsto (2\pi(s + \bar w)^{n+1})^{-1}$. -/
@[simp]
theorem halfPlaneFunction_halfPlaneDerivKernel (n : ℕ) (w : ℂ) (hw : 0 < w.re)
    {s : ℂ} (hs : 0 < s.re) :
    (halfPlaneDerivKernel n w hw).halfPlaneFunction s =
      (2 * (Real.pi : ℂ) * (s + starRingEnd ℂ w) ^ (n + 1))⁻¹ := by
  have hdisk := (halfPlaneDerivKernelDisk_spec n hw).2 _
    (cayleyHalfPlaneToDisk_mem_ball (Complex.mem_openRightHalfPlane_iff.mpr hs))
  rw [halfPlaneDerivKernel, HalfPlaneHardy.halfPlaneFunction_cayleyHardyEquiv, hdisk]
  dsimp only [halfPlaneDerivKernelDiskFn]
  have hpi_sq : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs1 : 1 + s ≠ 0 := one_add_ne_zero_of_re_pos hs
  have hw1 : 1 + starRingEnd ℂ w ≠ 0 := one_add_ne_zero_of_re_pos (by simpa using hw)
  have hsw : s + starRingEnd ℂ w ≠ 0 := add_conj_ne_zero hs.le hw
  have hsub : 1 - starRingEnd ℂ (cayleyHalfPlaneToDisk w) * cayleyHalfPlaneToDisk s =
      2 * (s + starRingEnd ℂ w) / ((1 + starRingEnd ℂ w) * (1 + s)) := by
    rw [← cayleyHalfPlaneToDisk_conj, cayleyHalfPlaneToDisk_def, cayleyHalfPlaneToDisk_def]
    field_simp [hs1, hw1]; ring
  rw [one_add_cayleyHalfPlaneToDisk hs1, hsub]
  have hfac1 : (2 / (1 + s)) ^ n *
      (2 * (s + starRingEnd ℂ w) / ((1 + starRingEnd ℂ w) * (1 + s)))⁻¹ ^ (n + 1) =
      (2 : ℂ)⁻¹ * ((1 + starRingEnd ℂ w) ^ (n + 1) * (1 + s) *
        (s + starRingEnd ℂ w)⁻¹ ^ (n + 1)) := by
    rw [div_pow, inv_pow, ← inv_pow, inv_div, div_pow, mul_pow, mul_pow,
      pow_succ (2 : ℂ), pow_succ (1 + s)]
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    field_simp [h2, hs1, hw1, hsw]
    rw [← mul_pow, mul_one_div, div_self hsw, one_pow]
  rw [hfac1]
  calc 1 / ((Real.sqrt Real.pi : ℂ) * (1 + s)) *
        ((Real.sqrt Real.pi : ℂ) / ((Real.pi : ℂ) * (1 + starRingEnd ℂ w) ^ (n + 1)) *
          ((2 : ℂ)⁻¹ * ((1 + starRingEnd ℂ w) ^ (n + 1) * (1 + s) *
            (s + starRingEnd ℂ w)⁻¹ ^ (n + 1))))
      = (2 * (Real.pi : ℂ) * (s + starRingEnd ℂ w) ^ (n + 1))⁻¹ := by
          rw [mul_inv, mul_inv, inv_pow]; field_simp [hpi, hpi0, hs1, hw1, hsw]

/-- For $n = 0$, `halfPlaneDerivKernel 0 w hw` coincides with `halfPlaneReproducingKernel w hw`. -/
@[simp]
theorem halfPlaneDerivKernel_zero (w : ℂ) (hw : 0 < w.re) :
    halfPlaneDerivKernel 0 w hw = halfPlaneReproducingKernel w hw :=
  HalfPlaneHardy.eq_of_eqOn_halfPlaneFunction fun _ hs ↦ by
    have hs' := Complex.mem_openRightHalfPlane_iff.mp hs
    simp [halfPlaneFunction_halfPlaneDerivKernel, halfPlaneFunction_halfPlaneReproducingKernel, hs']

/-- Almost-everywhere boundary value of `halfPlaneDerivKernel n w hw` on $\mathbb{R}$. -/
theorem ae_halfPlaneDerivKernel (n : ℕ) (w : ℂ) (hw : 0 < w.re) :
    ((halfPlaneDerivKernel n w hw : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦ (2 * (Real.pi : ℂ) * (Complex.I * (y : ℂ) + starRingEnd ℂ w) ^ (n + 1))⁻¹ := by
  refine (halfPlaneDerivKernel n w hw).ae_eq_of_continuousAt_halfPlaneFunction
    (F := fun s : ℂ ↦ (2 * (Real.pi : ℂ) * (s + starRingEnd ℂ w) ^ (n + 1))⁻¹)
    (fun s hs ↦ halfPlaneFunction_halfPlaneDerivKernel n w hw
      (Complex.mem_openRightHalfPlane_iff.mp hs))
    (Eventually.of_forall fun _ ↦ ?_)
  exact (continuousAt_const.mul ((continuousAt_id.add continuousAt_const).pow (n + 1))).inv₀
    (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (pow_ne_zero _ (add_conj_ne_zero (by simp) hw)))

/-- **Derivative reproducing identity on $H^2(\mathbb{C}_+)$.** For every $n \in \mathbb{N}$,
$w \in \mathbb{C}_+$, and $f \in H^2(\mathbb{C}_+)$,
$\langle k_{w, n}, f \rangle = \frac{(-1)^n}{n!} f^{(n)}(w)$. -/
theorem inner_halfPlaneDerivKernel (n : ℕ) (w : ℂ) (hw : 0 < w.re) (f : HalfPlaneHardy) :
    ⟪halfPlaneDerivKernel n w hw, f⟫_ℂ =
      ((-1 : ℂ) ^ n / (Nat.factorial n : ℂ)) * iteratedDeriv n f.halfPlaneFunction w := by
  have hint := iteratedDeriv_halfPlaneFunction_eq_integral f n hw
  have hfac : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsign : ((-1 : ℂ) ^ n) * ((-1 : ℂ) ^ n) = 1 := by rw [← mul_pow]; norm_num
  have hinner : ⟪halfPlaneDerivKernel n w hw, f⟫_ℂ =
      ∫ y : ℝ, (2 * (Real.pi : ℂ) * (w - Complex.I * (y : ℂ)) ^ (n + 1))⁻¹ * (f : L2R) y := by
    change ⟪(halfPlaneDerivKernel n w hw : L2R), (f : L2R)⟫_ℂ = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_halfPlaneDerivKernel n w hw] with y hy
    rw [hy, RCLike.inner_apply, map_inv₀, map_mul, map_mul, map_pow, map_ofNat,
      Complex.conj_ofReal, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal,
      RingHomCompTriple.comp_apply, RingHom.id_apply,
      show -Complex.I * (y : ℂ) + w = w - Complex.I * (y : ℂ) by ring, mul_comm]
  rw [hint, hinner]
  calc ∫ y : ℝ, (2 * (Real.pi : ℂ) * (w - Complex.I * (y : ℂ)) ^ (n + 1))⁻¹ * (f : L2R) y
      = (((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * ((Nat.factorial n : ℂ) / (Nat.factorial n : ℂ))) *
          ∫ y : ℝ, (2 * (Real.pi : ℂ) * (w - Complex.I * (y : ℂ)) ^ (n + 1))⁻¹ * (f : L2R) y := by
          rw [hsign, div_self hfac, one_mul, one_mul]
    _ = ((-1 : ℂ) ^ n / (Nat.factorial n : ℂ)) * (((-1 : ℂ) ^ n * (Nat.factorial n : ℂ)) *
          ∫ y : ℝ, (2 * (Real.pi : ℂ) * (w - Complex.I * (y : ℂ)) ^ (n + 1))⁻¹ * (f : L2R) y) := by
          ring

/-- Conjugate derivative reproducing identity:
$\langle f, k_{w, n} \rangle = \frac{(-1)^n}{n!} \overline{f^{(n)}(w)}$. -/
theorem inner_right_halfPlaneDerivKernel (n : ℕ) (w : ℂ) (hw : 0 < w.re) (f : HalfPlaneHardy) :
    ⟪f, halfPlaneDerivKernel n w hw⟫_ℂ =
      ((-1 : ℂ) ^ n / (Nat.factorial n : ℂ)) *
        starRingEnd ℂ (iteratedDeriv n f.halfPlaneFunction w) := by
  rw [← inner_conj_symm, inner_halfPlaneDerivKernel]
  simp only [map_mul, map_div₀, map_pow, map_neg, map_one, map_natCast]

end ReproducingAndDerivKernels

/-! ### Explicit Rational Basis Elements $(1 + s)^{-(n+1)}$ -/

section RationalBasis

/-- The rational basis element $r_n \in H^2(\mathbb{C}_+)$ representing $s \mapsto (1 + s)^{-(n+1)}$
on $\mathbb{C}_+$ and $y \mapsto (1 + i y)^{-(n+1)}$ on $\mathbb{R}$. -/
def halfPlaneRationalPower (n : ℕ) : HalfPlaneHardy :=
  (2 * (Real.pi : ℂ)) • halfPlaneDerivKernel n 1 (by simp)

/-- Explicit definitional formula for `Hardy.halfPlaneRationalPower`. -/
theorem halfPlaneRationalPower_def (n : ℕ) :
    halfPlaneRationalPower n = (2 * (Real.pi : ℂ)) • halfPlaneDerivKernel n 1 (by simp) := by rfl

/-- On $\mathbb{C}_+$, the holomorphic extension of `halfPlaneRationalPower n` is
$s \mapsto (1 + s)^{-(n+1)}$. -/
@[simp]
theorem halfPlaneFunction_halfPlaneRationalPower (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    (halfPlaneRationalPower n).halfPlaneFunction s = 1 / (1 + s) ^ (n + 1) := by
  rw [halfPlaneRationalPower_def, HalfPlaneHardy.halfPlaneFunction_smul,
    halfPlaneFunction_halfPlaneDerivKernel n 1 (by simp) hs]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs1 : 1 + s ≠ 0 := one_add_ne_zero_of_re_pos hs
  simp only [map_one, add_comm s 1]; field_simp [hpi, hs1]

/-- Almost-everywhere boundary value of `halfPlaneRationalPower n` on $\mathbb{R}$ is
$y \mapsto (1 + i y)^{-(n+1)}$. -/
theorem ae_halfPlaneRationalPower (n : ℕ) :
    ((halfPlaneRationalPower n : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦ 1 / (1 + Complex.I * (y : ℂ)) ^ (n + 1) := by
  refine (halfPlaneRationalPower n).ae_eq_of_continuousAt_halfPlaneFunction
    (F := fun s : ℂ ↦ 1 / (1 + s) ^ (n + 1))
    (fun s hs ↦ halfPlaneFunction_halfPlaneRationalPower n
      (Complex.mem_openRightHalfPlane_iff.mp hs))
    (Eventually.of_forall fun y ↦ ?_)
  exact continuousAt_const.div ((continuousAt_const.add continuousAt_id).pow (n + 1))
    (pow_ne_zero _ (one_add_I_mul_ne_zero y))

/-- Under the inverse Cayley unitary `cayleyHardyEquiv.symm`, `halfPlaneRationalPower n` has
disc function $z \mapsto (\sqrt{\pi} / 2^n)(1 + z)^n$ on the open unit disc. -/
@[simp]
theorem diskFunction_cayleyHardyEquiv_symm_rationalPower (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    (cayleyHardyEquiv.symm (halfPlaneRationalPower n)).diskFunction z =
      ((Real.sqrt Real.pi : ℂ) / (2 : ℂ) ^ n) * (1 + z) ^ n := by
  have hz1 : 1 + z ≠ 0 := one_add_ne_zero_of_norm_lt_one hz
  have hs : 0 < (cayleyDiskToHalfPlane z).re :=
    Complex.mem_openRightHalfPlane_iff.mp
      (cayleyDiskToHalfPlane_mem_openRightHalfPlane (mem_ball_zero_iff.mpr hz))
  rw [HalfPlaneHardy.diskFunction_cayleyHardyEquiv_symm _ hz1,
    halfPlaneFunction_halfPlaneRationalPower n hs, one_add_cayleyDiskToHalfPlane hz1,
    div_pow, one_div_div, pow_succ]
  field_simp [hz1]; rw [pow_succ']

/-- Exact squared norm $\|r_0\|^2 = \pi$ of `halfPlaneRationalPower 0`. -/
theorem norm_halfPlaneRationalPower_zero_sq : ‖halfPlaneRationalPower 0‖ ^ 2 = Real.pi := by
  rw [halfPlaneRationalPower_def, halfPlaneDerivKernel_zero, norm_smul, mul_pow,
    norm_halfPlaneReproducingKernel_sq 1 (by simp)]
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [norm_mul, show (‖(2 : ℂ)‖ : ℝ) = 2 by norm_num, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hpi, Complex.one_re, mul_one]
  field_simp [hpi.ne']; norm_num

end RationalBasis

end Hardy
