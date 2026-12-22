/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.GevreyBump.FourMarginalKernel

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.Inversion

/-!
# Gevrey-2 Autoconvolution Bump, Half-Exponential Fourier Decay, and Selberg Sieve Kernel

This module constructs the normalized autoconvolution Gevrey-$2$ bump
`Gevrey.gevreyAutoconvBump` supported in $[-1, 1]$, proves that its real Fourier transform
`Gevrey.gevreyAutoconvFourier` is nonnegative and satisfies half-exponential decay
$O(e^{-c\sqrt{|t|}})$ together with Fourier inversion, introduces the exponentially tilted bump
`Gevrey.gevreyAutoconvBumpTilted`, and establishes the bivariate Selberg sieve kernel
`Gevrey.gevreySieveKernel`, the sieve constant `Gevrey.gevreySieveConst`, and the shifted bivariate
integral identity and uniform bound.

## Main declarations

- `Gevrey.gevreyAutoconvBump`, `Gevrey.gevreyAutoconvBump_def`, `Gevrey.gevreyAutoconvBump_zero`,
  `Gevrey.gevreyAutoconvBump_nonneg`, `Gevrey.gevreyAutoconvBump_le_one`,
  `Gevrey.gevreyAutoconvBump_neg`, `Gevrey.gevreyAutoconvBump_eq_zero_of_one_lt_abs`,
  `Gevrey.tsupport_gevreyAutoconvBump_subset`, `Gevrey.hasCompactSupport_gevreyAutoconvBump`,
  `Gevrey.contDiff_gevreyAutoconvBump`, `Gevrey.isGevreyClass_two_gevreyAutoconvBump`,
  `Gevrey.gevreyAutoconvBump_two_eq_zero`:
  normalized autoconvolution Gevrey-$2$ bump on $[-1, 1]$ and its properties.
- `Gevrey.gevreyAutoconvFourier`, `Gevrey.gevreyAutoconvFourier_def`,
  `Gevrey.gevreyAutoconvFourier_neg`, `Gevrey.gevreyAutoconvFourier_eq_complex`,
  `Gevrey.gevreyAutoconvFourier_nonneg`, `Gevrey.gevreyAutoconvFourier_zero_pos`,
  `Gevrey.continuous_gevreyAutoconvFourier`, `Gevrey.exists_gevreyAutoconvFourier_decay`,
  `Gevrey.integrable_gevreyAutoconvFourier`,
  `Gevrey.integrable_one_add_abs_mul_gevreyAutoconvFourier`,
  `Gevrey.gevreyAutoconvBump_eq_integral_fourier`:
  real nonnegative Fourier transform, half-exponential decay, integrability, and Fourier inversion.
- `Gevrey.gevreyAutoconvBumpTilted`, `Gevrey.gevreyAutoconvBumpTilted_def`,
  `Gevrey.gevreyAutoconvBumpTilted_zero`, `Gevrey.gevreyAutoconvBumpTilted_nonneg`,
  `Gevrey.gevreyAutoconvBumpTilted_eq_zero_of_one_lt_abs`,
  `Gevrey.contDiff_gevreyAutoconvBumpTilted`, `Gevrey.gevreyAutoconvBumpTilted_eq_integral_fourier`,
  `Gevrey.deriv_gevreyAutoconvBumpTilted_eq_integral_fourier`:
  exponentially tilted Gevrey-$2$ bump and Fourier representations of it and its derivative.
- `Gevrey.gevreySieveConst`, `Gevrey.gevreySieveConst_def`, `Gevrey.gevreySieveKernel`,
  `Gevrey.gevreySieveKernel_def`, `Gevrey.one_le_gevreySieveConst`,
  `Gevrey.re_gevreySieveKernel_nonneg`, `Gevrey.integrable_norm_gevreySieveKernel`,
  `Gevrey.integral_exp_mul_gevreySieveKernel_eq`,
  `Gevrey.norm_integral_exp_mul_gevreySieveKernel_le`, `Gevrey.integral_gevreySieveKernel_eq`:
  Selberg sieve constant, bivariate kernel, shifted integral identity, and uniform bound.

## References

* Cheuk Fung (Joshua) Lau, *On the number of prime factors of consecutive integers*,
  arXiv:2604.15042 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ContDiff FourierTransform

namespace Gevrey

/-! ### Auxiliary helpers -/

private lemma integrable_gevreyEvenBump : Integrable gevreyEvenBump :=
  contDiff_gevreyEvenBump.continuous.integrable_of_hasCompactSupport
    hasCompactSupport_gevreyEvenBump

private lemma hasCompactSupport_gevreyEvenBump_sq :
    HasCompactSupport (fun v : ℝ ↦ gevreyEvenBump v ^ 2) := by
  have heq : (fun v : ℝ ↦ gevreyEvenBump v ^ 2) = fun v ↦ gevreyEvenBump v * gevreyEvenBump v :=
    funext fun v ↦ sq _
  rw [heq]
  exact hasCompactSupport_gevreyEvenBump.mul_right

private lemma integrable_gevreyEvenBump_sq : Integrable (fun v : ℝ ↦ gevreyEvenBump v ^ 2) :=
  (contDiff_gevreyEvenBump.continuous.pow 2).integrable_of_hasCompactSupport
    hasCompactSupport_gevreyEvenBump_sq

private lemma integral_gevreyEvenBump_sq_pos : 0 < ∫ v : ℝ, gevreyEvenBump v ^ 2 :=
  (contDiff_gevreyEvenBump.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hasCompactSupport_gevreyEvenBump_sq (fun _ ↦ sq_nonneg _)
    (pow_pos gevreyEvenBump_zero_pos 2).ne'

private lemma integral_odd_eq_zero {f : ℝ → ℝ} (hodd : ∀ x, f (-x) = -f x) :
    ∫ x : ℝ, f x = 0 := by
  have h1 : ∫ x : ℝ, f x = ∫ x : ℝ, f (-x) := (MeasureTheory.integral_neg_eq_self f volume).symm
  have h2 : ∫ x : ℝ, f (-x) = -(∫ x : ℝ, f x) := by simp_rw [hodd, MeasureTheory.integral_neg]
  linarith

private lemma iteratedDeriv_eq_zero_of_notMem_tsupport_fd {f : ℝ → ℝ} {x : ℝ}
    (hx : x ∉ tsupport f) (n : ℕ) : iteratedDeriv n f x = 0 := by
  have hzero : f =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
    by_contra hne
    exact hy (subset_tsupport f hne)
  rw [hzero.iteratedDeriv_eq n, iteratedDeriv_const]
  split_ifs <;> rfl

private lemma hasDerivAt_iteratedDeriv_fd {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  have hnlt : ((k : ℕ) : WithTop ℕ∞) < ∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)
  rw [iteratedDeriv_succ]
  exact (hf.differentiable_iteratedDeriv k hnlt x).hasDerivAt

private noncomputable def autoconvRawDeriv (k : ℕ) (u : ℝ) : ℝ :=
  ∫ v : ℝ, gevreyEvenBump v * iteratedDeriv k gevreyEvenBump (u - v)

private lemma hasDerivAt_autoconvRawDeriv (k : ℕ) (u : ℝ) :
    HasDerivAt (autoconvRawDeriv k) (autoconvRawDeriv (k + 1) u) u := by
  obtain ⟨C, _, hbound⟩ := isGevreyClass_two_gevreyEvenBump.exists_bound
  let M : ℝ := C ^ (k + 2) * ((k + 1).factorial : ℝ) ^ (2 : ℝ)
  have hck : Continuous (iteratedDeriv k gevreyEvenBump) :=
    contDiff_gevreyEvenBump.continuous_iteratedDeriv k (by simp)
  have hck1 : Continuous (iteratedDeriv (k + 1) gevreyEvenBump) :=
    contDiff_gevreyEvenBump.continuous_iteratedDeriv (k + 1) (by simp)
  have hmeas_F : ∀ x : ℝ, AEStronglyMeasurable
      (fun v : ℝ ↦ gevreyEvenBump v * iteratedDeriv k gevreyEvenBump (x - v)) volume :=
    fun x ↦ (contDiff_gevreyEvenBump.continuous.mul
      (hck.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hint_F : Integrable
      (fun v : ℝ ↦ gevreyEvenBump v * iteratedDeriv k gevreyEvenBump (u - v)) volume :=
    (contDiff_gevreyEvenBump.continuous.mul
      (hck.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      hasCompactSupport_gevreyEvenBump.mul_right
  have hmeas_F' : AEStronglyMeasurable
      (fun v : ℝ ↦ gevreyEvenBump v * iteratedDeriv (k + 1) gevreyEvenBump (u - v)) volume :=
    (contDiff_gevreyEvenBump.continuous.mul
      (hck1.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hdom : ∀ᵐ v ∂volume, ∀ x ∈ (Set.univ : Set ℝ),
      ‖gevreyEvenBump v * iteratedDeriv (k + 1) gevreyEvenBump (x - v)‖ ≤
        M * gevreyEvenBump v :=
    Filter.Eventually.of_forall fun v x _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gevreyEvenBump_nonneg v), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hbound (k + 1) (x - v)) (gevreyEvenBump_nonneg v)
  have hdiff : ∀ᵐ v ∂volume, ∀ x ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun y : ℝ ↦ gevreyEvenBump v * iteratedDeriv k gevreyEvenBump (y - v))
        (gevreyEvenBump v * iteratedDeriv (k + 1) gevreyEvenBump (x - v)) x :=
    Filter.Eventually.of_forall fun v x _ ↦ by
      have hsub : HasDerivAt (fun y : ℝ ↦ y - v) 1 x := by simpa using (hasDerivAt_id x).sub_const v
      have hcomp := (hasDerivAt_iteratedDeriv_fd contDiff_gevreyEvenBump k (x - v)).comp x hsub
      simpa only [Function.comp_def, mul_one] using hcomp.const_mul (gevreyEvenBump v)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (Filter.Eventually.of_forall hmeas_F) hint_F hmeas_F' hdom
    (integrable_gevreyEvenBump.const_mul M) hdiff).2

private lemma contDiff_nat_autoconvRawDeriv (n : ℕ) :
    ∀ k : ℕ, ContDiff ℝ n (autoconvRawDeriv k) := by
  induction n with
  | zero =>
    intro k
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_autoconvRawDeriv k u).continuousAt)
  | succ n ih =>
    intro k
    have hsucc : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by norm_cast
    rw [hsucc, contDiff_succ_iff_deriv]
    refine ⟨fun u ↦ (hasDerivAt_autoconvRawDeriv k u).differentiableAt, by simp, ?_⟩
    have hderiv : deriv (autoconvRawDeriv k) = autoconvRawDeriv (k + 1) :=
      funext fun u ↦ (hasDerivAt_autoconvRawDeriv k u).deriv
    rw [hderiv]
    exact ih (k + 1)

private lemma iteratedDeriv_autoconvRaw (k : ℕ) :
    iteratedDeriv k (autoconvRawDeriv 0) = autoconvRawDeriv k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun u ↦ (hasDerivAt_autoconvRawDeriv k u).deriv

/-! ### Section 1: Normalized Autoconvolution Gevrey-$2$ Bump -/

/-- Normalized autoconvolution Gevrey-$2$ bump function supported in $[-1, 1]$, defined by
$\eta(u) = \bigl(\int_{\mathbb{R}} \psi_0(v)\,\psi_0(u - v)\,\mathrm{d}v\bigr) /
\bigl(\int_{\mathbb{R}} \psi_0(v)^2\,\mathrm{d}v\bigr)$. -/
noncomputable def gevreyAutoconvBump (u : ℝ) : ℝ :=
  (∫ v : ℝ, gevreyEvenBump v * gevreyEvenBump (u - v)) / (∫ v : ℝ, gevreyEvenBump v ^ 2)

theorem gevreyAutoconvBump_def (u : ℝ) :
    gevreyAutoconvBump u =
      (∫ v : ℝ, gevreyEvenBump v * gevreyEvenBump (u - v)) /
        (∫ v : ℝ, gevreyEvenBump v ^ 2) := by
  rw [gevreyAutoconvBump]

/-- `gevreyAutoconvBump` is normalized to $1$ at $0$. -/
@[simp]
theorem gevreyAutoconvBump_zero : gevreyAutoconvBump 0 = 1 := by
  rw [gevreyAutoconvBump_def]
  have hnum : (∫ v : ℝ, gevreyEvenBump v * gevreyEvenBump (0 - v)) =
      ∫ v : ℝ, gevreyEvenBump v ^ 2 := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only; rw [zero_sub, gevreyEvenBump_neg, sq]
  rw [hnum, div_self integral_gevreyEvenBump_sq_pos.ne']

/-- `gevreyAutoconvBump` is everywhere nonnegative. -/
theorem gevreyAutoconvBump_nonneg (u : ℝ) : 0 ≤ gevreyAutoconvBump u :=
  div_nonneg
    (MeasureTheory.integral_nonneg fun v ↦
      mul_nonneg (gevreyEvenBump_nonneg v) (gevreyEvenBump_nonneg (u - v)))
    integral_gevreyEvenBump_sq_pos.le

/-- `gevreyAutoconvBump` is bounded above by $1$. -/
theorem gevreyAutoconvBump_le_one (u : ℝ) : gevreyAutoconvBump u ≤ 1 := by
  rw [gevreyAutoconvBump_def, div_le_one integral_gevreyEvenBump_sq_pos]
  have hint_prod : Integrable (fun v : ℝ ↦ gevreyEvenBump v * gevreyEvenBump (u - v)) :=
    (contDiff_gevreyEvenBump.continuous.mul
      (contDiff_gevreyEvenBump.continuous.comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      hasCompactSupport_gevreyEvenBump.mul_right
  have hint_shift : Integrable (fun v : ℝ ↦ gevreyEvenBump (u - v) ^ 2) :=
    integrable_gevreyEvenBump_sq.comp_sub_left u
  have hle :
      ∫ v : ℝ, gevreyEvenBump v * gevreyEvenBump (u - v) ≤
        ∫ v : ℝ, (gevreyEvenBump v ^ 2 + gevreyEvenBump (u - v) ^ 2) / 2 :=
    MeasureTheory.integral_mono hint_prod
      ((integrable_gevreyEvenBump_sq.add hint_shift).div_const 2) fun v ↦ by
        nlinarith [sq_nonneg (gevreyEvenBump v - gevreyEvenBump (u - v))]
  have hshift_eq : ∫ v : ℝ, gevreyEvenBump (u - v) ^ 2 = ∫ v : ℝ, gevreyEvenBump v ^ 2 :=
    MeasureTheory.integral_sub_left_eq_self (fun v : ℝ ↦ gevreyEvenBump v ^ 2) volume u
  rw [MeasureTheory.integral_div,
    MeasureTheory.integral_add integrable_gevreyEvenBump_sq hint_shift, hshift_eq] at hle
  linarith

/-- `gevreyAutoconvBump` is even: `gevreyAutoconvBump (-u) = gevreyAutoconvBump u`. -/
theorem gevreyAutoconvBump_neg (u : ℝ) : gevreyAutoconvBump (-u) = gevreyAutoconvBump u := by
  rw [gevreyAutoconvBump_def, gevreyAutoconvBump_def]
  congr 1
  rw [← MeasureTheory.integral_neg_eq_self
    (fun v : ℝ ↦ gevreyEvenBump v * gevreyEvenBump (-u - v)) volume]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [gevreyEvenBump_neg, show -u - -v = -(u - v) by ring, gevreyEvenBump_neg]

/-- `gevreyAutoconvBump` vanishes whenever $1 < |u|$. -/
theorem gevreyAutoconvBump_eq_zero_of_one_lt_abs {u : ℝ} (hu : 1 < |u|) :
    gevreyAutoconvBump u = 0 := by
  rw [gevreyAutoconvBump_def]
  have hzero : ∀ v : ℝ, gevreyEvenBump v * gevreyEvenBump (u - v) = 0 := fun v ↦ by
    by_cases hv : v ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    · have hv_abs : |v| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hv.1], hv.2⟩
      have huv : u - v ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2) := fun hmem ↦ by
        have huv_abs : |u - v| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
        have htri : |u| ≤ |u - v| + |v| := by
          simpa only [sub_add_cancel] using abs_add_le (u - v) v
        linarith
      rw [gevreyEvenBump_eq_zero_of_notMem_Icc huv, mul_zero]
    · rw [gevreyEvenBump_eq_zero_of_notMem_Icc hv, zero_mul]
  simp [hzero]

/-- `gevreyAutoconvBump` vanishes at $2$. -/
theorem gevreyAutoconvBump_two_eq_zero : gevreyAutoconvBump 2 = 0 :=
  gevreyAutoconvBump_eq_zero_of_one_lt_abs (by norm_num)

/-- The topological support of `gevreyAutoconvBump` is contained in $[-1, 1]$. -/
theorem tsupport_gevreyAutoconvBump_subset : tsupport gevreyAutoconvBump ⊆ Set.Icc (-1) 1 :=
  closure_minimal
    (fun u hu ↦ by
      by_contra hmem
      have habs : 1 < |u| := by
        rcases not_and_or.mp hmem with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact hu (gevreyAutoconvBump_eq_zero_of_one_lt_abs habs))
    isClosed_Icc

/-- `gevreyAutoconvBump` has compact support. -/
theorem hasCompactSupport_gevreyAutoconvBump : HasCompactSupport gevreyAutoconvBump :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (subset_closure.trans tsupport_gevreyAutoconvBump_subset)

/-- `gevreyAutoconvBump` belongs to Gevrey class $2$. -/
theorem isGevreyClass_two_gevreyAutoconvBump : IsGevreyClass 2 gevreyAutoconvBump := by
  have hraw_gevrey : IsGevreyClass 2 (autoconvRawDeriv 0) := by
    refine ⟨contDiff_infty.mpr fun n ↦ contDiff_nat_autoconvRawDeriv n 0, ?_⟩
    obtain ⟨C, hC, hbound⟩ := isGevreyClass_two_gevreyEvenBump.exists_bound
    let I₁ : ℝ := ∫ v : ℝ, gevreyEvenBump v
    have hI₁_nonneg : 0 ≤ I₁ := MeasureTheory.integral_nonneg gevreyEvenBump_nonneg
    refine ⟨(I₁ + 1) * C, by positivity, fun n u ↦ ?_⟩
    rw [iteratedDeriv_autoconvRaw n]
    have hnorm : |autoconvRawDeriv n u| ≤
        ∫ v : ℝ, |gevreyEvenBump v * iteratedDeriv n gevreyEvenBump (u - v)| := by
      dsimp only [autoconvRawDeriv]
      simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
        (fun v : ℝ ↦ gevreyEvenBump v * iteratedDeriv n gevreyEvenBump (u - v))
    have hint_abs :
        Integrable (fun v : ℝ ↦ |gevreyEvenBump v * iteratedDeriv n gevreyEvenBump (u - v)|) :=
      ((contDiff_gevreyEvenBump.continuous.mul
        ((contDiff_gevreyEvenBump.continuous_iteratedDeriv n (by simp)).comp
          (continuous_const.sub continuous_id))).abs).integrable_of_hasCompactSupport
        (hasCompactSupport_gevreyEvenBump.mul_right.comp_left abs_zero)
    let B : ℝ := C ^ (n + 1) * (n.factorial : ℝ) ^ (2 : ℝ)
    have hle : ∫ v : ℝ, |gevreyEvenBump v * iteratedDeriv n gevreyEvenBump (u - v)| ≤ B * I₁ := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_mono hint_abs (integrable_gevreyEvenBump.const_mul B) fun v ↦ ?_
      rw [abs_mul, abs_of_nonneg (gevreyEvenBump_nonneg v), mul_comm B]
      exact mul_le_mul_of_nonneg_left (hbound n (u - v)) (gevreyEvenBump_nonneg v)
    have hI₁_pow : I₁ ≤ (I₁ + 1) ^ (n + 1) :=
      (le_add_of_nonneg_right zero_le_one).trans <| by
        simpa only [pow_one] using pow_le_pow_right₀ (by linarith) (Nat.succ_pos n)
    calc
      |autoconvRawDeriv n u| ≤ B * I₁ := hnorm.trans hle
      _ ≤ B * (I₁ + 1) ^ (n + 1) := mul_le_mul_of_nonneg_left hI₁_pow (by positivity)
      _ = ((I₁ + 1) * C) ^ (n + 1) * (n.factorial : ℝ) ^ (2 : ℝ) := by
          dsimp only [B]; rw [mul_pow]; ring
  have heq : gevreyAutoconvBump =
      fun u : ℝ ↦ (∫ v : ℝ, gevreyEvenBump v ^ 2)⁻¹ * autoconvRawDeriv 0 u := by
    funext u
    rw [gevreyAutoconvBump_def, autoconvRawDeriv, div_eq_inv_mul]
    simp only [iteratedDeriv_zero]
  rw [heq]
  exact hraw_gevrey.smul _

/-- `gevreyAutoconvBump` is smooth ($C^\infty$). -/
theorem contDiff_gevreyAutoconvBump : ContDiff ℝ ∞ gevreyAutoconvBump :=
  isGevreyClass_two_gevreyAutoconvBump.contDiff

private lemma gevreyAutoconvBump_one : gevreyAutoconvBump 1 = 0 := by
  have harg : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim := contDiff_gevreyAutoconvBump.continuous.continuousAt.tendsto.comp harg
  have hzero : Tendsto (fun n : ℕ ↦ gevreyAutoconvBump (1 + 1 / ((n : ℝ) + 1))) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n ↦
      (gevreyAutoconvBump_eq_zero_of_one_lt_abs (by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        rw [abs_of_pos (by linarith)]; linarith)).symm
  exact tendsto_nhds_unique hlim hzero

private lemma integrable_gevreyAutoconvBump : Integrable gevreyAutoconvBump :=
  contDiff_gevreyAutoconvBump.continuous.integrable_of_hasCompactSupport
    hasCompactSupport_gevreyAutoconvBump

/-! ### Section 2: Real Nonnegative Fourier Transform and Half-Exponential Decay -/

/-- Real Fourier transform of `gevreyAutoconvBump`, defined by
$\widehat{\eta}(t) = \frac{1}{2\pi} \int_{\mathbb{R}} \eta(u)\cos(t u)\,\mathrm{d}u$. -/
noncomputable def gevreyAutoconvFourier (t : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ u : ℝ, gevreyAutoconvBump u * Real.cos (t * u)

theorem gevreyAutoconvFourier_def (t : ℝ) :
    gevreyAutoconvFourier t =
      (1 / (2 * Real.pi)) * ∫ u : ℝ, gevreyAutoconvBump u * Real.cos (t * u) := by
  rw [gevreyAutoconvFourier]

/-- `gevreyAutoconvFourier` is even: `gevreyAutoconvFourier (-t) = gevreyAutoconvFourier t`. -/
theorem gevreyAutoconvFourier_neg (t : ℝ) :
    gevreyAutoconvFourier (-t) = gevreyAutoconvFourier t := by
  rw [gevreyAutoconvFourier_def, gevreyAutoconvFourier_def]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only; rw [neg_mul, Real.cos_neg]

/-- Complex exponential representation of `gevreyAutoconvFourier`, using evenness of
`gevreyAutoconvBump`. -/
theorem gevreyAutoconvFourier_eq_complex (t : ℝ) :
    (gevreyAutoconvFourier t : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ u : ℝ, (gevreyAutoconvBump u : ℂ) * Complex.exp (Complex.I * t * u) := by
  rw [gevreyAutoconvFourier_def]
  push_cast
  congr 1
  have hint_cos : Integrable (fun u : ℝ ↦ ((gevreyAutoconvBump u * Real.cos (t * u) : ℝ) : ℂ)) :=
    ((contDiff_gevreyAutoconvBump.continuous.mul
      (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
      hasCompactSupport_gevreyAutoconvBump.mul_right).ofReal
  have hint_sin :
      Integrable (fun u : ℝ ↦ ((gevreyAutoconvBump u * Real.sin (t * u) : ℝ) : ℂ) * Complex.I) :=
    (((contDiff_gevreyAutoconvBump.continuous.mul
      (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
      hasCompactSupport_gevreyAutoconvBump.mul_right).ofReal).mul_const Complex.I
  have hsin_zero : ∫ u : ℝ, gevreyAutoconvBump u * Real.sin (t * u) = 0 :=
    integral_odd_eq_zero fun u ↦ by rw [gevreyAutoconvBump_neg, mul_neg, Real.sin_neg, mul_neg]
  have hdecomp :
      (fun u : ℝ ↦ (gevreyAutoconvBump u : ℂ) * Complex.exp (Complex.I * t * u)) =
        fun u : ℝ ↦
          ((gevreyAutoconvBump u * Real.cos (t * u) : ℝ) : ℂ) +
            ((gevreyAutoconvBump u * Real.sin (t * u) : ℝ) : ℂ) * Complex.I := by
    funext u
    have hexp : Complex.exp (Complex.I * t * u) =
        (Real.cos (t * u) : ℂ) + (Real.sin (t * u) : ℂ) * Complex.I := by
      rw [show Complex.I * (t : ℂ) * (u : ℂ) = ((t * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [hexp]; push_cast; ring
  have hcos_coe :
      ∫ u : ℝ, ((gevreyAutoconvBump u * Real.cos (t * u) : ℝ) : ℂ) =
        ((∫ u : ℝ, gevreyAutoconvBump u * Real.cos (t * u) : ℝ) : ℂ) := integral_ofReal
  have hsin_coe :
      ∫ u : ℝ, ((gevreyAutoconvBump u * Real.sin (t * u) : ℝ) : ℂ) =
        ((∫ u : ℝ, gevreyAutoconvBump u * Real.sin (t * u) : ℝ) : ℂ) := integral_ofReal
  rw [hdecomp, MeasureTheory.integral_add hint_cos hint_sin, MeasureTheory.integral_mul_const,
    hcos_coe, hsin_coe, hsin_zero, Complex.ofReal_zero, zero_mul, add_zero]

/-- `gevreyAutoconvFourier` is everywhere nonnegative, via the autoconvolution structure of
`gevreyAutoconvBump`. -/
theorem gevreyAutoconvFourier_nonneg (t : ℝ) : 0 ≤ gevreyAutoconvFourier t := by
  rw [gevreyAutoconvFourier_def]
  refine mul_nonneg (by positivity) ?_
  have hrewrite :
      ∫ u : ℝ, gevreyAutoconvBump u * Real.cos (t * u) =
        (∫ v : ℝ, gevreyEvenBump v ^ 2)⁻¹ *
          ∫ u : ℝ, ∫ v : ℝ, gevreyEvenBump v * gevreyEvenBump (u - v) * Real.cos (t * u) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [gevreyAutoconvBump_def, div_eq_inv_mul, mul_assoc, ← MeasureTheory.integral_mul_const]
  rw [hrewrite]
  refine mul_nonneg (inv_nonneg.mpr integral_gevreyEvenBump_sq_pos.le) ?_
  have hjoint_int :
      Integrable (Function.uncurry fun u v : ℝ ↦
        gevreyEvenBump v * gevreyEvenBump (u - v) * Real.cos (t * u)) (volume.prod volume) := by
    refine (((contDiff_gevreyEvenBump.continuous.comp continuous_snd).mul
      (contDiff_gevreyEvenBump.continuous.comp (continuous_fst.sub continuous_snd))).mul
      (Real.continuous_cos.comp
        (continuous_const.mul continuous_fst))).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
        (isCompact_Icc (a := (-1 / 2 : ℝ)) (b := 1 / 2))) fun p hp ↦ ?_
    have hv : p.2 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
      by_contra fun h ↦ hp (by simp [gevreyEvenBump_eq_zero_of_notMem_Icc h])
    have huv : p.1 - p.2 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
      by_contra fun h ↦ hp (by simp [gevreyEvenBump_eq_zero_of_notMem_Icc h])
    exact ⟨⟨by linarith [hv.1, huv.1], by linarith [hv.2, huv.2]⟩, hv⟩
  rw [MeasureTheory.integral_integral_swap hjoint_int]
  have hint_cos0 : Integrable (fun w : ℝ ↦ gevreyEvenBump w * Real.cos (t * w)) :=
    (contDiff_gevreyEvenBump.continuous.mul
      (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
      hasCompactSupport_gevreyEvenBump.mul_right
  have hint_sin0 : Integrable (fun w : ℝ ↦ gevreyEvenBump w * Real.sin (t * w)) :=
    (contDiff_gevreyEvenBump.continuous.mul
      (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
      hasCompactSupport_gevreyEvenBump.mul_right
  have hsin0_zero : ∫ w : ℝ, gevreyEvenBump w * Real.sin (t * w) = 0 :=
    integral_odd_eq_zero fun w ↦ by rw [gevreyEvenBump_neg, mul_neg, Real.sin_neg, mul_neg]
  have hinner : ∀ v : ℝ,
      ∫ u : ℝ, gevreyEvenBump v * gevreyEvenBump (u - v) * Real.cos (t * u) =
        gevreyEvenBump v * Real.cos (t * v) *
          ∫ w : ℝ, gevreyEvenBump w * Real.cos (t * w) := fun v ↦ by
    have hshift :
        ∫ u : ℝ, gevreyEvenBump v * gevreyEvenBump (u - v) * Real.cos (t * u) =
          ∫ w : ℝ, gevreyEvenBump v * gevreyEvenBump w * Real.cos (t * (w + v)) := by
      simpa only [add_sub_cancel_right] using
        (MeasureTheory.integral_add_right_eq_self
          (fun u : ℝ ↦ gevreyEvenBump v * gevreyEvenBump (u - v) * Real.cos (t * u)) v).symm
    rw [hshift]
    have hsplit :
        (fun w : ℝ ↦ gevreyEvenBump v * gevreyEvenBump w * Real.cos (t * (w + v))) =
          fun w : ℝ ↦
            (gevreyEvenBump v * Real.cos (t * v)) * (gevreyEvenBump w * Real.cos (t * w)) -
              (gevreyEvenBump v * Real.sin (t * v)) * (gevreyEvenBump w * Real.sin (t * w)) := by
      funext w; rw [mul_add, Real.cos_add]; ring
    rw [hsplit, MeasureTheory.integral_sub (hint_cos0.const_mul _) (hint_sin0.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hsin0_zero,
      mul_zero, sub_zero]
  simp_rw [hinner]
  rw [MeasureTheory.integral_mul_const]
  exact mul_self_nonneg _

/-- The Fourier transform `gevreyAutoconvFourier` is strictly positive at $0$. -/
theorem gevreyAutoconvFourier_zero_pos : 0 < gevreyAutoconvFourier 0 := by
  rw [gevreyAutoconvFourier_def]
  refine mul_pos (by positivity) ?_
  have heq : (fun u : ℝ ↦ gevreyAutoconvBump u * Real.cos (0 * u)) = gevreyAutoconvBump := by
    funext u; simp
  rw [heq]
  exact contDiff_gevreyAutoconvBump.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hasCompactSupport_gevreyAutoconvBump gevreyAutoconvBump_nonneg
    (by rw [gevreyAutoconvBump_zero]; norm_num)

/-- `gevreyAutoconvFourier` is continuous on $\mathbb{R}$. -/
theorem continuous_gevreyAutoconvFourier : Continuous gevreyAutoconvFourier := by
  rw [show gevreyAutoconvFourier =
      fun t : ℝ ↦ (1 / (2 * Real.pi)) * ∫ u : ℝ, gevreyAutoconvBump u * Real.cos (t * u) from
    funext gevreyAutoconvFourier_def]
  refine continuous_const.mul (MeasureTheory.continuous_of_dominated
    (bound := gevreyAutoconvBump) ?_ ?_ integrable_gevreyAutoconvBump ?_)
  · intro t
    exact (contDiff_gevreyAutoconvBump.continuous.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · intro t
    refine Filter.Eventually.of_forall fun u ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gevreyAutoconvBump_nonneg u)]
    exact mul_le_of_le_one_right (gevreyAutoconvBump_nonneg u) (Real.abs_cos_le_one _)
  · exact Filter.Eventually.of_forall fun u ↦
      continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))

private lemma iteratedDeriv_gevreyAutoconvBump_eq_zero_of_one_lt_abs (k : ℕ) {u : ℝ}
    (hu : 1 < |u|) : iteratedDeriv k gevreyAutoconvBump u = 0 :=
  iteratedDeriv_eq_zero_of_notMem_tsupport_fd (fun hmem ↦ by
    have hIcc := tsupport_gevreyAutoconvBump_subset hmem
    have habs : |u| ≤ 1 := abs_le.mpr ⟨by linarith [hIcc.1], hIcc.2⟩
    linarith) k

private lemma intervalIntegral_gevreyAutoconvBump_exp_ibp {t : ℝ} (ht : t ≠ 0) (k : ℕ) :
    ∫ u in (-2 : ℝ)..2,
        ((iteratedDeriv k gevreyAutoconvBump u : ℝ) : ℂ) * Complex.exp (Complex.I * t * u) =
      -(1 / (Complex.I * t)) *
        ∫ u in (-2 : ℝ)..2,
          ((iteratedDeriv (k + 1) gevreyAutoconvBump u : ℝ) : ℂ) *
            Complex.exp (Complex.I * t * u) := by
  have hit_ne : (Complex.I * (t : ℂ)) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht)
  let c : ℂ := 1 / (Complex.I * t)
  let F : ℝ → ℂ := fun u ↦
    ((iteratedDeriv k gevreyAutoconvBump u : ℝ) : ℂ) * (c * Complex.exp (Complex.I * t * u))
  have hderiv : ∀ u ∈ Set.uIcc (-2 : ℝ) 2,
      HasDerivAt F
        (((iteratedDeriv (k + 1) gevreyAutoconvBump u : ℝ) : ℂ) *
            (c * Complex.exp (Complex.I * t * u)) +
          ((iteratedDeriv k gevreyAutoconvBump u : ℝ) : ℂ) *
            Complex.exp (Complex.I * t * u)) u := fun u _ ↦ by
    have h1 := (hasDerivAt_iteratedDeriv_fd contDiff_gevreyAutoconvBump k u).ofReal_comp
    have h2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * t * x))
        (Complex.exp (Complex.I * t * u) * (Complex.I * t)) u := by
      have hlin : HasDerivAt (fun x : ℝ ↦ Complex.I * (t : ℂ) * (x : ℂ)) (Complex.I * t) u := by
        simpa using ((hasDerivAt_id u).ofReal_comp).const_mul (Complex.I * (t : ℂ))
      exact hlin.cexp
    have h3 : HasDerivAt (fun x : ℝ ↦ c * Complex.exp (Complex.I * t * x))
        (Complex.exp (Complex.I * t * u)) u := by
      convert h2.const_mul c using 1
      dsimp only [c]
      field_simp [hit_ne, Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr ht]
    exact h1.mul h3
  have hexp_cont : Continuous (fun u : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hint1 : IntervalIntegrable
      (fun u : ℝ ↦ ((iteratedDeriv (k + 1) gevreyAutoconvBump u : ℝ) : ℂ) *
        (c * Complex.exp (Complex.I * t * u))) volume (-2) 2 :=
    ((Complex.continuous_ofReal.comp
      (contDiff_gevreyAutoconvBump.continuous_iteratedDeriv (k + 1) (by simp))).mul
      (continuous_const.mul hexp_cont)).intervalIntegrable (-2) 2
  have hint2 : IntervalIntegrable
      (fun u : ℝ ↦ ((iteratedDeriv k gevreyAutoconvBump u : ℝ) : ℂ) *
        Complex.exp (Complex.I * t * u)) volume (-2) 2 :=
    ((Complex.continuous_ofReal.comp
      (contDiff_gevreyAutoconvBump.continuous_iteratedDeriv k (by simp))).mul
      hexp_cont).intervalIntegrable (-2) 2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
  have hF2 : F 2 = 0 := by
    simp [F, iteratedDeriv_gevreyAutoconvBump_eq_zero_of_one_lt_abs k (by norm_num : (1 : ℝ) < |2|)]
  have hFm2 : F (-2) = 0 := by
    simp [F,
      iteratedDeriv_gevreyAutoconvBump_eq_zero_of_one_lt_abs k (by norm_num : (1 : ℝ) < |-2|)]
  rw [hF2, hFm2, sub_self, intervalIntegral.integral_add hint1 hint2] at hftc
  have hpull :
      ∫ u in (-2 : ℝ)..2,
          ((iteratedDeriv (k + 1) gevreyAutoconvBump u : ℝ) : ℂ) *
            (c * Complex.exp (Complex.I * t * u)) =
        c * ∫ u in (-2 : ℝ)..2,
          ((iteratedDeriv (k + 1) gevreyAutoconvBump u : ℝ) : ℂ) *
            Complex.exp (Complex.I * t * u) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ by ring
  rw [hpull] at hftc
  have hneg := eq_neg_of_add_eq_zero_right hftc
  rw [hneg]; ring

private lemma intervalIntegral_gevreyAutoconvBump_exp_ibp_iter {t : ℝ} (ht : t ≠ 0) (m : ℕ) :
    ∫ u in (-2 : ℝ)..2, (gevreyAutoconvBump u : ℂ) * Complex.exp (Complex.I * t * u) =
      (-(1 / (Complex.I * t))) ^ m *
        ∫ u in (-2 : ℝ)..2,
          ((iteratedDeriv m gevreyAutoconvBump u : ℝ) : ℂ) * Complex.exp (Complex.I * t * u) := by
  induction m with
  | zero => simp
  | succ m ih => rw [ih, intervalIntegral_gevreyAutoconvBump_exp_ibp ht m, pow_succ]; ring

private lemma integral_gevreyAutoconvBump_exp_eq_interval (t : ℝ) :
    ∫ u : ℝ, (gevreyAutoconvBump u : ℂ) * Complex.exp (Complex.I * t * u) =
      ∫ u in (-2 : ℝ)..2, (gevreyAutoconvBump u : ℂ) * Complex.exp (Complex.I * t * u) := by
  have hint : Integrable
      (fun u : ℝ ↦ (gevreyAutoconvBump u : ℂ) * Complex.exp (Complex.I * t * u)) :=
    ((Complex.continuous_ofReal.comp contDiff_gevreyAutoconvBump.continuous).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).integrable_of_hasCompactSupport
      ((hasCompactSupport_gevreyAutoconvBump.comp_left Complex.ofReal_zero).mul_right)
  have hcompl :
      ∫ u in (Set.Ioc (-2 : ℝ) 2)ᶜ,
        (gevreyAutoconvBump u : ℂ) * Complex.exp (Complex.I * t * u) = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
      have habs : 1 < |u| := by
        rcases not_and_or.mp hu with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [gevreyAutoconvBump_eq_zero_of_one_lt_abs habs, Complex.ofReal_zero, zero_mul]
  rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
  have hadd := MeasureTheory.integral_add_compl (measurableSet_Ioc (a := (-2 : ℝ)) (b := 2)) hint
  rw [hcompl, add_zero] at hadd
  exact hadd.symm

/-- Half-exponential Fourier decay of `gevreyAutoconvBump`: there exist $C > 0$ and
$0 < c < 1$ such that $|\widehat{\eta}(t)| \le C e^{-c\sqrt{|t|}}$ for all $t \in \mathbb{R}$. -/
theorem exists_gevreyAutoconvFourier_decay :
    ∃ C > 0, ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ t : ℝ, |gevreyAutoconvFourier t| ≤ C * Real.exp (-c * Real.sqrt |t|) := by
  obtain ⟨A, hA, hbound⟩ := isGevreyClass_two_gevreyAutoconvBump.exists_bound
  let B : ℝ := max (4 * A) 4
  have hB4 : 4 ≤ B := le_max_right (4 * A) 4
  have hB4A : 4 * A ≤ B := le_max_left (4 * A) 4
  have hBpos : 0 < B := by linarith
  let c : ℝ := 1 / Real.sqrt B
  have hsqrtB_ge : 2 ≤ Real.sqrt B := by
    have h4 : Real.sqrt 4 ≤ Real.sqrt B := Real.sqrt_le_sqrt hB4
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h4
  have hc_lt_one : c < 1 := by dsimp only [c]; rw [div_lt_one (by linarith)]; linarith
  let C : ℝ := (2 * A / Real.pi) * Real.exp 1
  refine ⟨C, by positivity, c, by positivity, hc_lt_one, fun t ↦ ?_⟩
  have hnorm_eq : |gevreyAutoconvFourier t| =
      (1 / (2 * Real.pi)) *
        ‖∫ u in (-2 : ℝ)..2, (gevreyAutoconvBump u : ℂ) * Complex.exp (Complex.I * t * u)‖ := by
    have h1 := congrArg (‖·‖) (gevreyAutoconvFourier_eq_complex t)
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_div, norm_one,
      integral_gevreyAutoconvBump_exp_eq_interval] at h1
    have h2pi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rwa [h2pi] at h1
  have hnorm_iter : ∀ (m : ℕ),
      ‖∫ u in (-2 : ℝ)..2,
          ((iteratedDeriv m gevreyAutoconvBump u : ℝ) : ℂ) * Complex.exp (Complex.I * t * u)‖ ≤
        4 * (A ^ (m + 1) * (m.factorial : ℝ) ^ 2) := fun m ↦ by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (-2 : ℝ)) (b := 2) (C := A ^ (m + 1) * (m.factorial : ℝ) ^ 2)
      (f := fun u : ℝ ↦
        ((iteratedDeriv m gevreyAutoconvBump u : ℝ) : ℂ) * Complex.exp (Complex.I * t * u))
      fun u _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show Complex.I * (t : ℂ) * (u : ℂ) = ((t * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hbound m u
    have h4 : |(2 : ℝ) - -2| = 4 := by norm_num
    rw [h4] at hle
    linarith
  let m : ℕ := Nat.floor (Real.sqrt (|t| / B))
  have hm_gt : c * Real.sqrt |t| - 1 < (m : ℝ) := by
    have hfl := Nat.sub_one_lt_floor (Real.sqrt (|t| / B))
    have hsqrt_div : Real.sqrt (|t| / B) = c * Real.sqrt |t| := by
      rw [Real.sqrt_div (abs_nonneg t), div_eq_inv_mul, ← one_div]
    linarith
  have hexp_m : Real.exp (-(m : ℝ)) ≤ Real.exp 1 * Real.exp (-c * Real.sqrt |t|) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  by_cases hm0 : m = 0
  · have h0 := hnorm_iter 0
    simp only [iteratedDeriv_zero, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, one_pow,
      mul_one] at h0
    have h1_le : (1 : ℝ) ≤ Real.exp 1 * Real.exp (-c * Real.sqrt |t|) := by simpa [hm0] using hexp_m
    have hbase : |gevreyAutoconvFourier t| ≤ 2 * A / Real.pi := by
      rw [hnorm_eq]
      calc
        1 / (2 * Real.pi) *
            ‖∫ u in (-2 : ℝ)..2, (gevreyAutoconvBump u : ℂ) * Complex.exp (Complex.I * t * u)‖
          ≤ 1 / (2 * Real.pi) * (4 * A) := mul_le_mul_of_nonneg_left h0 (by positivity)
        _ = 2 * A / Real.pi := by ring
    calc
      |gevreyAutoconvFourier t| ≤ (2 * A / Real.pi) * 1 := by linarith
      _ ≤ (2 * A / Real.pi) * (Real.exp 1 * Real.exp (-c * Real.sqrt |t|)) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = C * Real.exp (-c * Real.sqrt |t|) := by dsimp only [C]; ring
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hm_sq : (m : ℝ) ^ 2 ≤ |t| / B := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg m) (Nat.floor_le (Real.sqrt_nonneg _)) 2
      rwa [Real.sq_sqrt (div_nonneg (abs_nonneg t) hBpos.le)] at hsq
    have ht_pos : 0 < |t| := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      have : B ≤ |t| := (one_le_div hBpos).mp (by nlinarith)
      linarith
    have hibp := congrArg (‖·‖)
      (intervalIntegral_gevreyAutoconvBump_exp_ibp_iter (abs_pos.mp ht_pos) m)
    rw [norm_mul, norm_pow, norm_neg, norm_div, norm_one, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs] at hibp
    have hratio : A * (m : ℝ) ^ 2 / |t| ≤ Real.exp (-1) := by
      have h1 : A * (m : ℝ) ^ 2 / |t| ≤ 1 / 4 := by
        rw [div_le_div_iff₀ ht_pos (by norm_num)]
        have hBm := (le_div_iff₀ hBpos).mp hm_sq
        nlinarith
      have h2 : (1 : ℝ) / 4 ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      exact h1.trans h2
    have hpow_le : (A * (m : ℝ) ^ 2 / |t|) ^ m ≤ Real.exp (-(m : ℝ)) :=
      (pow_le_pow_left₀ (by positivity) hratio m).trans
        (by rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.mpr (by ring_nf; rfl))
    have hfac2 : (m.factorial : ℝ) ^ 2 ≤ ((m : ℝ) ^ 2) ^ m := by
      have hfac : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
      calc
        (m.factorial : ℝ) ^ 2 ≤ ((m : ℝ) ^ m) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hfac 2
        _ = ((m : ℝ) ^ 2) ^ m := by rw [← pow_mul, mul_comm, pow_mul]
    have hmain : (1 / |t|) ^ m * (4 * (A ^ (m + 1) * (m.factorial : ℝ) ^ 2)) ≤
        4 * A * Real.exp (-(m : ℝ)) :=
      calc
        (1 / |t|) ^ m * (4 * (A ^ (m + 1) * (m.factorial : ℝ) ^ 2))
          ≤ (1 / |t|) ^ m * (4 * (A ^ (m + 1) * ((m : ℝ) ^ 2) ^ m)) := by gcongr
        _ = 4 * A * (A * (m : ℝ) ^ 2 / |t|) ^ m := by
            simp only [pow_succ, div_pow, mul_pow, one_div, inv_pow]; ring
        _ ≤ 4 * A * Real.exp (-(m : ℝ)) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
    calc
      |gevreyAutoconvFourier t|
        = (1 / (2 * Real.pi)) * ((1 / |t|) ^ m *
            ‖∫ u in (-2 : ℝ)..2, ((iteratedDeriv m gevreyAutoconvBump u : ℝ) : ℂ) *
              Complex.exp (Complex.I * t * u)‖) := by rw [hnorm_eq, hibp]
      _ ≤ (1 / (2 * Real.pi)) * ((1 / |t|) ^ m * (4 * (A ^ (m + 1) * (m.factorial : ℝ) ^ 2))) := by
            gcongr; exact hnorm_iter m
      _ ≤ (1 / (2 * Real.pi)) * (4 * A * Real.exp (-(m : ℝ))) :=
            mul_le_mul_of_nonneg_left hmain (by positivity)
      _ = (2 * A / Real.pi) * Real.exp (-(m : ℝ)) := by ring
      _ ≤ (2 * A / Real.pi) * (Real.exp 1 * Real.exp (-c * Real.sqrt |t|)) :=
            mul_le_mul_of_nonneg_left hexp_m (by positivity)
      _ = C * Real.exp (-c * Real.sqrt |t|) := by dsimp only [C]; ring

/-- The weighted Fourier transform $t \mapsto (1 + |t|)\,\widehat{\eta}(t)$ is Lebesgue
integrable on $\mathbb{R}$. -/
theorem integrable_one_add_abs_mul_gevreyAutoconvFourier :
    Integrable (fun t : ℝ ↦ (1 + |t|) * gevreyAutoconvFourier t) := by
  obtain ⟨C, hC, c, hc_pos, _, hdecay⟩ := exists_gevreyAutoconvFourier_decay
  let M : ℝ := C * (4 * (1 + 720 / c ^ 6))
  have hcont : Continuous (fun t : ℝ ↦ (1 + |t|) * gevreyAutoconvFourier t) :=
    (continuous_const.add continuous_abs).mul continuous_gevreyAutoconvFourier
  refine (integrable_inv_one_add_sq.const_mul M).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + |t|),
    ← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + t ^ 2)]
  have hpoly : (1 + |t|) * (1 + t ^ 2) ≤ 4 * (1 + |t| ^ 3) := by
    have htsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    have h13 : |t| ≤ 1 + |t| ^ 3 ∧ |t| ^ 2 ≤ 1 + |t| ^ 3 := by
      by_cases h1 : |t| ≤ 1
      · exact ⟨by linarith [pow_nonneg (abs_nonneg t) 3],
          by nlinarith [pow_nonneg (abs_nonneg t) 3]⟩
      · push Not at h1
        have hsq : 1 < |t| ^ 2 := by nlinarith
        exact ⟨by nlinarith, by nlinarith⟩
    nlinarith
  have hexp_bound : (1 + |t| ^ 3) * Real.exp (-c * Real.sqrt |t|) ≤ 1 + 720 / c ^ 6 := by
    have h1 : Real.exp (-c * Real.sqrt |t|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg |t|])
    have h2 : |t| ^ 3 * Real.exp (-c * Real.sqrt |t|) ≤ 720 / c ^ 6 := by
      let x : ℝ := Real.sqrt |t|
      have hx6 : |t| ^ 3 = x ^ 6 := by
        have hsq : x ^ 2 = |t| := Real.sq_sqrt (abs_nonneg t)
        calc |t| ^ 3 = (x ^ 2) ^ 3 := by rw [hsq]
          _ = x ^ 6 := by ring
      have hser := Real.pow_div_factorial_le_exp (c * x) (by positivity) 6
      have hfac6 : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
      rw [hfac6, mul_pow, div_le_iff₀ (by norm_num : (0 : ℝ) < 720)] at hser
      rw [hx6, show -c * Real.sqrt |t| = -(c * x) by ring, Real.exp_neg,
        le_div_iff₀ (by positivity : (0 : ℝ) < c ^ 6)]
      calc
        x ^ 6 * (Real.exp (c * x))⁻¹ * c ^ 6
          = x ^ 6 * c ^ 6 * (Real.exp (c * x))⁻¹ := by ring
        _ ≤ Real.exp (c * x) * 720 * (Real.exp (c * x))⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (Real.exp_pos _).le)
        _ = 720 := by field_simp
    linarith
  calc
    (1 + |t|) * |gevreyAutoconvFourier t| * (1 + t ^ 2)
      ≤ (1 + |t|) * (C * Real.exp (-c * Real.sqrt |t|)) * (1 + t ^ 2) := by
          gcongr; exact hdecay t
    _ = C * ((1 + |t|) * (1 + t ^ 2) * Real.exp (-c * Real.sqrt |t|)) := by ring
    _ ≤ C * (4 * (1 + |t| ^ 3) * Real.exp (-c * Real.sqrt |t|)) := by gcongr
    _ = C * (4 * ((1 + |t| ^ 3) * Real.exp (-c * Real.sqrt |t|))) := by ring
    _ ≤ C * (4 * (1 + 720 / c ^ 6)) := by gcongr
    _ = M := rfl

/-- `gevreyAutoconvFourier` is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_gevreyAutoconvFourier : Integrable gevreyAutoconvFourier := by
  refine integrable_one_add_abs_mul_gevreyAutoconvFourier.mono'
    continuous_gevreyAutoconvFourier.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (gevreyAutoconvFourier_nonneg t)]
  nlinarith [abs_nonneg t, gevreyAutoconvFourier_nonneg t]

/-- Fourier inversion for `gevreyAutoconvBump`:
$(\eta(u) : \mathbb{C}) = \int_{\mathbb{R}} \widehat{\eta}(t)\,e^{-i t u}\,\mathrm{d}t$. -/
theorem gevreyAutoconvBump_eq_integral_fourier (u : ℝ) :
    (gevreyAutoconvBump u : ℂ) =
      ∫ t : ℝ, (gevreyAutoconvFourier t : ℂ) * Complex.exp (-Complex.I * t * u) := by
  let f : ℝ → ℂ := fun x ↦ (gevreyAutoconvBump x : ℂ)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2pi_pos.ne'
  have hF_eq : ∀ ξ : ℝ,
      𝓕 f ξ = (2 * Real.pi : ℂ) * (gevreyAutoconvFourier (2 * Real.pi * ξ) : ℂ) := fun ξ ↦ by
    rw [Real.fourier_eq']
    have h1 := gevreyAutoconvFourier_eq_complex (-2 * Real.pi * ξ)
    rw [show -2 * Real.pi * ξ = -(2 * Real.pi * ξ) by ring, gevreyAutoconvFourier_neg] at h1
    have hmul :
        (2 * Real.pi : ℂ) * (gevreyAutoconvFourier (2 * Real.pi * ξ) : ℂ) =
          ∫ v : ℝ, (gevreyAutoconvBump v : ℂ) *
            Complex.exp (Complex.I * (-(2 * Real.pi * ξ) : ℝ) * v) := by
      rw [h1, ← mul_assoc, one_div, mul_inv_cancel₀ h2pi_ne, one_mul]
    rw [hmul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only [f]
    rw [smul_eq_mul, Real.inner_apply, mul_comm]
    congr 2; push_cast; ring
  have hF_int : Integrable (𝓕 f) := by
    have heq : 𝓕 f = fun ξ : ℝ ↦
        (2 * Real.pi : ℂ) * (gevreyAutoconvFourier (2 * Real.pi * ξ) : ℂ) := funext hF_eq
    rw [heq]
    exact ((integrable_gevreyAutoconvFourier.comp_mul_left' h2pi_pos.ne').ofReal).const_mul _
  have hf_cont : Continuous f :=
    Complex.continuous_ofReal.comp contDiff_gevreyAutoconvBump.continuous
  have hf_int : Integrable f := integrable_gevreyAutoconvBump.ofReal
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hF_int) u
  symm at hinv
  rw [Real.fourierInv_eq'] at hinv
  have hrewrite :
      ∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * inner ℝ ξ u) * Complex.I) • 𝓕 f ξ =
        ∫ ξ : ℝ, (2 * Real.pi : ℂ) *
          ((gevreyAutoconvFourier (2 * Real.pi * ξ) : ℂ) *
            Complex.exp (Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) * u)) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [hF_eq ξ, smul_eq_mul, Real.inner_apply]
    have hexp :
        Complex.exp (↑(2 * Real.pi * (ξ * u)) * Complex.I) =
          Complex.exp (Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) * u) := by
      congr 1; push_cast; ring
    rw [hexp]; ring
  rw [hrewrite, MeasureTheory.integral_const_mul] at hinv
  have hscale := Measure.integral_comp_mul_left
    (g := fun t : ℝ ↦ (gevreyAutoconvFourier t : ℂ) * Complex.exp (Complex.I * t * u)) (2 * Real.pi)
  rw [abs_of_pos (inv_pos.mpr h2pi_pos), Complex.real_smul] at hscale
  rw [hscale, ← mul_assoc] at hinv
  have hcancel : (2 * Real.pi : ℂ) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_inv, show ((2 * Real.pi : ℝ) : ℂ) = (2 * Real.pi : ℂ) by push_cast; rfl]
    exact mul_inv_cancel₀ h2pi_ne
  rw [hcancel, one_mul] at hinv
  calc
    (gevreyAutoconvBump u : ℂ)
      = ∫ t : ℝ, (gevreyAutoconvFourier t : ℂ) * Complex.exp (Complex.I * t * u) := hinv
    _ = ∫ t : ℝ, (gevreyAutoconvFourier (-t) : ℂ) * Complex.exp (Complex.I * (-t : ℝ) * u) :=
        (MeasureTheory.integral_neg_eq_self
          (fun t : ℝ ↦ (gevreyAutoconvFourier t : ℂ) * Complex.exp (Complex.I * t * u)) volume).symm
    _ = ∫ t : ℝ, (gevreyAutoconvFourier t : ℂ) * Complex.exp (-Complex.I * t * u) := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp only; rw [gevreyAutoconvFourier_neg]; congr 2; push_cast; ring

/-! ### Section 3: Exponentially Tilted Gevrey-$2$ Bump -/

/-- Exponentially tilted Gevrey-$2$ bump function $\tilde{\eta}(u) = e^{-u}\,\eta(u)$. -/
noncomputable def gevreyAutoconvBumpTilted (u : ℝ) : ℝ :=
  Real.exp (-u) * gevreyAutoconvBump u

theorem gevreyAutoconvBumpTilted_def (u : ℝ) :
    gevreyAutoconvBumpTilted u = Real.exp (-u) * gevreyAutoconvBump u := by
  rw [gevreyAutoconvBumpTilted]

/-- `gevreyAutoconvBumpTilted` is normalized to $1$ at $0$. -/
@[simp]
theorem gevreyAutoconvBumpTilted_zero : gevreyAutoconvBumpTilted 0 = 1 := by
  rw [gevreyAutoconvBumpTilted_def, neg_zero, Real.exp_zero, one_mul, gevreyAutoconvBump_zero]

/-- `gevreyAutoconvBumpTilted` is everywhere nonnegative. -/
theorem gevreyAutoconvBumpTilted_nonneg (u : ℝ) : 0 ≤ gevreyAutoconvBumpTilted u :=
  mul_nonneg (Real.exp_pos (-u)).le (gevreyAutoconvBump_nonneg u)

/-- `gevreyAutoconvBumpTilted` vanishes whenever $1 < |u|$. -/
theorem gevreyAutoconvBumpTilted_eq_zero_of_one_lt_abs {u : ℝ} (hu : 1 < |u|) :
    gevreyAutoconvBumpTilted u = 0 := by
  rw [gevreyAutoconvBumpTilted_def, gevreyAutoconvBump_eq_zero_of_one_lt_abs hu, mul_zero]

/-- `gevreyAutoconvBumpTilted` is smooth ($C^\infty$). -/
theorem contDiff_gevreyAutoconvBumpTilted : ContDiff ℝ ∞ gevreyAutoconvBumpTilted :=
  (Real.contDiff_exp.comp contDiff_neg).mul contDiff_gevreyAutoconvBump

private lemma gevreyAutoconvBumpTilted_one : gevreyAutoconvBumpTilted 1 = 0 := by
  rw [gevreyAutoconvBumpTilted_def, gevreyAutoconvBump_one, mul_zero]

private lemma hasCompactSupport_deriv_gevreyAutoconvBumpTilted :
    HasCompactSupport (deriv gevreyAutoconvBumpTilted) :=
  hasCompactSupport_gevreyAutoconvBump.mul_left.deriv

/-- Fourier representation of `gevreyAutoconvBumpTilted`:
$(\tilde{\eta}(u) : \mathbb{C}) =
\int_{\mathbb{R}} \widehat{\eta}(t)\,e^{-(1 + i t) u}\,\mathrm{d}t$. -/
theorem gevreyAutoconvBumpTilted_eq_integral_fourier (u : ℝ) :
    (gevreyAutoconvBumpTilted u : ℂ) =
      ∫ t : ℝ, (gevreyAutoconvFourier t : ℂ) * Complex.exp (-((1 + Complex.I * t) * u)) := by
  rw [gevreyAutoconvBumpTilted_def, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
    gevreyAutoconvBump_eq_integral_fourier u, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring

private lemma norm_exp_neg_one_add_I_mul (t x : ℝ) :
    ‖Complex.exp (-((1 + Complex.I * t) * x))‖ = Real.exp (-x) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]

private lemma norm_one_add_I_mul_le (t : ℝ) : ‖(1 : ℂ) + Complex.I * t‖ ≤ 1 + |t| :=
  (norm_add_le _ _).trans_eq <| by
    rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Fourier representation of the derivative of `gevreyAutoconvBumpTilted`:
$(\tilde{\eta}'(u) : \mathbb{C}) =
-\int_{\mathbb{R}} (1 + i t)\,\widehat{\eta}(t)\,e^{-(1 + i t) u}\,\mathrm{d}t$. -/
theorem deriv_gevreyAutoconvBumpTilted_eq_integral_fourier (u : ℝ) :
    ((deriv gevreyAutoconvBumpTilted u : ℝ) : ℂ) =
      -∫ t : ℝ, (1 + Complex.I * t) * (gevreyAutoconvFourier t : ℂ) *
        Complex.exp (-((1 + Complex.I * t) * u)) := by
  let F : ℝ → ℝ → ℂ := fun x t ↦
    (gevreyAutoconvFourier t : ℂ) * Complex.exp (-((1 + Complex.I * t) * x))
  let F' : ℝ → ℝ → ℂ := fun x t ↦
    -((1 + Complex.I * t) * (gevreyAutoconvFourier t : ℂ) *
      Complex.exp (-((1 + Complex.I * t) * x)))
  have hF_meas : ∀ x : ℝ, AEStronglyMeasurable (F x) volume := fun x ↦
    ((Complex.continuous_ofReal.comp continuous_gevreyAutoconvFourier).mul
      (Complex.continuous_exp.comp
        (continuous_neg.comp
          ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).mul
            continuous_const)))).aestronglyMeasurable
  have hF_int : Integrable (F u) volume :=
    (integrable_gevreyAutoconvFourier.const_mul (Real.exp (-u))).mono' (hF_meas u)
      (Filter.Eventually.of_forall fun t ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (gevreyAutoconvFourier_nonneg t), norm_exp_neg_one_add_I_mul, mul_comm])
  have hF'_meas : AEStronglyMeasurable (F' u) volume :=
    ((((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp continuous_gevreyAutoconvFourier)).mul
      (Complex.continuous_exp.comp
        (continuous_neg.comp
          ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).mul
            continuous_const)))).neg).aestronglyMeasurable
  let s : Set ℝ := Set.Ioo (u - 1) (u + 1)
  have hdom : ∀ᵐ t ∂volume, ∀ x ∈ s,
      ‖F' x t‖ ≤ Real.exp (1 - u) * ((1 + |t|) * gevreyAutoconvFourier t) :=
    Filter.Eventually.of_forall fun t x hx ↦ by
      dsimp only [F']
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (gevreyAutoconvFourier_nonneg t), norm_exp_neg_one_add_I_mul]
      calc
        ‖(1 : ℂ) + Complex.I * t‖ * gevreyAutoconvFourier t * Real.exp (-x)
          ≤ (1 + |t|) * gevreyAutoconvFourier t * Real.exp (1 - u) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right (norm_one_add_I_mul_le t)
                (gevreyAutoconvFourier_nonneg t))
              (Real.exp_le_exp.mpr (by linarith [hx.1])) (Real.exp_pos _).le
              (mul_nonneg (by positivity) (gevreyAutoconvFourier_nonneg t))
        _ = Real.exp (1 - u) * ((1 + |t|) * gevreyAutoconvFourier t) := by ring
  have hdiff : ∀ᵐ t ∂volume, ∀ x ∈ s, HasDerivAt (fun y ↦ F y t) (F' x t) x :=
    Filter.Eventually.of_forall fun t x _ ↦ by
      have hlin : HasDerivAt (fun y : ℝ ↦ -((1 + Complex.I * (t : ℂ)) * (y : ℂ)))
          (-(1 + Complex.I * t)) x := by
        simpa using (((hasDerivAt_id x).ofReal_comp).const_mul (1 + Complex.I * (t : ℂ))).fun_neg
      convert (hlin.cexp).const_mul (gevreyAutoconvFourier t : ℂ) using 1
      dsimp only [F']; ring
  have hderiv_int : HasDerivAt (fun x : ℝ ↦ ∫ t : ℝ, F x t) (∫ t : ℝ, F' u t) u :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
      (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas hdom
      (integrable_one_add_abs_mul_gevreyAutoconvFourier.const_mul (Real.exp (1 - u))) hdiff).2
  have hderiv_tilted :
      HasDerivAt (fun x : ℝ ↦ (gevreyAutoconvBumpTilted x : ℂ))
        ((deriv gevreyAutoconvBumpTilted u : ℝ) : ℂ) u :=
    ((contDiff_gevreyAutoconvBumpTilted.differentiable (by simp) u).hasDerivAt).ofReal_comp
  rw [show (fun x : ℝ ↦ (gevreyAutoconvBumpTilted x : ℂ)) = (fun x : ℝ ↦ ∫ t : ℝ, F x t) from
    funext gevreyAutoconvBumpTilted_eq_integral_fourier] at hderiv_tilted
  rw [hderiv_tilted.unique hderiv_int]
  simpa only [F'] using MeasureTheory.integral_neg
    (fun t : ℝ ↦ (1 + Complex.I * t) * (gevreyAutoconvFourier t : ℂ) *
      Complex.exp (-((1 + Complex.I * t) * u)))

/-! ### Section 4: Selberg Sieve Kernel and Constant -/

/-- Selberg sieve constant associated with `gevreyAutoconvBumpTilted`, defined by
$c_{\mathrm{sieve}} = \int_0^\infty \tilde{\eta}'(u)^2\,\mathrm{d}u$. -/
noncomputable def gevreySieveConst : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), (deriv gevreyAutoconvBumpTilted u) ^ 2

theorem gevreySieveConst_def :
    gevreySieveConst = ∫ u in Set.Ioi (0 : ℝ), (deriv gevreyAutoconvBumpTilted u) ^ 2 := by
  rw [gevreySieveConst]

/-- Bivariate Selberg sieve kernel
$K(t, t') = \frac{(1 + i t)(1 + i t')}{2 + i(t + t')}\,\widehat{\eta}(t)\,\widehat{\eta}(t')$. -/
noncomputable def gevreySieveKernel (t t' : ℝ) : ℂ :=
  ((1 + Complex.I * t) * (1 + Complex.I * t')) / (2 + Complex.I * (t + t')) *
    (gevreyAutoconvFourier t : ℂ) * (gevreyAutoconvFourier t' : ℂ)

theorem gevreySieveKernel_def (t t' : ℝ) :
    gevreySieveKernel t t' =
      ((1 + Complex.I * t) * (1 + Complex.I * t')) / (2 + Complex.I * (t + t')) *
        (gevreyAutoconvFourier t : ℂ) * (gevreyAutoconvFourier t' : ℂ) := by
  rw [gevreySieveKernel]

private lemma integrable_deriv_gevreyAutoconvBumpTilted_sq :
    Integrable (fun u : ℝ ↦ (deriv gevreyAutoconvBumpTilted u) ^ 2) := by
  have hsupp : HasCompactSupport (fun u : ℝ ↦ (deriv gevreyAutoconvBumpTilted u) ^ 2) := by
    have heq : (fun u : ℝ ↦ (deriv gevreyAutoconvBumpTilted u) ^ 2) =
        fun u ↦ deriv gevreyAutoconvBumpTilted u * deriv gevreyAutoconvBumpTilted u :=
      funext fun u ↦ sq _
    rw [heq]
    exact hasCompactSupport_deriv_gevreyAutoconvBumpTilted.mul_right
  exact (((contDiff_infty_iff_deriv.mp contDiff_gevreyAutoconvBumpTilted).2.continuous).pow 2)
    |>.integrable_of_hasCompactSupport hsupp

/-- The Selberg sieve constant satisfies $1 \le c_{\mathrm{sieve}}$. -/
theorem one_le_gevreySieveConst : 1 ≤ gevreySieveConst := by
  rw [gevreySieveConst_def]
  have hcont_d : Continuous (deriv gevreyAutoconvBumpTilted) :=
    (contDiff_infty_iff_deriv.mp contDiff_gevreyAutoconvBumpTilted).2.continuous
  have hftc : ∫ u in (0 : ℝ)..1, deriv gevreyAutoconvBumpTilted u = -1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ (contDiff_gevreyAutoconvBumpTilted.differentiable (by simp) u).hasDerivAt)
      (hcont_d.intervalIntegrable 0 1),
      gevreyAutoconvBumpTilted_one, gevreyAutoconvBumpTilted_zero]
    ring
  have hineq :
      ∫ u in (0 : ℝ)..1, (-2 * deriv gevreyAutoconvBumpTilted u - 1) ≤
        ∫ u in (0 : ℝ)..1, (deriv gevreyAutoconvBumpTilted u) ^ 2 :=
    intervalIntegral.integral_mono_on (by norm_num)
      (((hcont_d.const_mul (-2)).sub continuous_const).intervalIntegrable 0 1)
      ((hcont_d.pow 2).intervalIntegrable 0 1) fun u _ ↦ by
        nlinarith [sq_nonneg (deriv gevreyAutoconvBumpTilted u + 1)]
  have hlhs : ∫ u in (0 : ℝ)..1, (-2 * deriv gevreyAutoconvBumpTilted u - 1) = 1 := by
    rw [intervalIntegral.integral_sub
        ((hcont_d.const_mul (-2)).intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, hftc, intervalIntegral.integral_const]
    norm_num
  have hIoc_le :
      ∫ u in Set.Ioc (0 : ℝ) 1, (deriv gevreyAutoconvBumpTilted u) ^ 2 ≤
        ∫ u in Set.Ioi (0 : ℝ), (deriv gevreyAutoconvBumpTilted u) ^ 2 :=
    MeasureTheory.setIntegral_mono_set
      integrable_deriv_gevreyAutoconvBumpTilted_sq.integrableOn
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)
  rw [hlhs, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hineq
  linarith

/-- The real part of `gevreySieveKernel t t'` is nonnegative for all $t, t' \in \mathbb{R}$. -/
theorem re_gevreySieveKernel_nonneg (t t' : ℝ) : 0 ≤ (gevreySieveKernel t t').re := by
  rw [gevreySieveKernel_def]
  have hmul_real : ∀ (z : ℂ) (a b : ℝ), (z * (a : ℂ) * (b : ℂ)).re = z.re * a * b :=
    fun z a b ↦ by simp [Complex.mul_re]
  rw [hmul_real]
  refine mul_nonneg (mul_nonneg ?_ (gevreyAutoconvFourier_nonneg t))
    (gevreyAutoconvFourier_nonneg t')
  rw [Complex.div_re]
  have hnsq : 0 < Complex.normSq (2 + Complex.I * (t + t')) :=
    Complex.normSq_pos.mpr fun h0 ↦ by have hre := congrArg Complex.re h0; simp at hre
  have hcombine :
      ((1 + Complex.I * t) * (1 + Complex.I * t')).re * (2 + Complex.I * (t + t')).re /
            Complex.normSq (2 + Complex.I * (t + t')) +
          ((1 + Complex.I * t) * (1 + Complex.I * t')).im * (2 + Complex.I * (t + t')).im /
            Complex.normSq (2 + Complex.I * (t + t')) =
        (2 + t ^ 2 + t' ^ 2) / Complex.normSq (2 + Complex.I * (t + t')) := by
    rw [← add_div]; congr 1; simp [Complex.mul_re, Complex.mul_im]; ring
  rw [hcombine]
  exact div_nonneg (by positivity) hnsq.le

private lemma two_le_norm_two_add_I_mul (s : ℝ) : (2 : ℝ) ≤ ‖(2 : ℂ) + Complex.I * s‖ := by
  have hre : (2 : ℝ) = ((2 : ℂ) + Complex.I * s).re := by simp
  calc
    (2 : ℝ) = |((2 : ℂ) + Complex.I * s).re| := by rw [← hre, abs_of_pos (by norm_num)]
    _ ≤ ‖(2 : ℂ) + Complex.I * s‖ := Complex.abs_re_le_norm _

/-- The norm of `gevreySieveKernel` is jointly Lebesgue integrable on
$\mathbb{R} \times \mathbb{R}$. -/
theorem integrable_norm_gevreySieveKernel :
    Integrable (Function.uncurry fun t t' : ℝ ↦ ‖gevreySieveKernel t t'‖) := by
  have hden_ne : ∀ p : ℝ × ℝ, (2 : ℂ) + Complex.I * ((p.1 : ℂ) + (p.2 : ℂ)) ≠ 0 := fun p h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre
  have hcont : Continuous (Function.uncurry fun t t' : ℝ ↦ ‖gevreySieveKernel t t'‖) := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦ (1 : ℂ) + Complex.I * (p.1 : ℂ)) :=
      continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))
    have h2 : Continuous (fun p : ℝ × ℝ ↦ (1 : ℂ) + Complex.I * (p.2 : ℂ)) :=
      continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
    have h3 : Continuous (fun p : ℝ × ℝ ↦ (2 : ℂ) + Complex.I * ((p.1 : ℂ) + (p.2 : ℂ))) :=
      continuous_const.add (continuous_const.mul
        ((Complex.continuous_ofReal.comp continuous_fst).add
          (Complex.continuous_ofReal.comp continuous_snd)))
    exact ((((h1.mul h2).div h3 hden_ne).mul
      (Complex.continuous_ofReal.comp (continuous_gevreyAutoconvFourier.comp continuous_fst))).mul
      (Complex.continuous_ofReal.comp (continuous_gevreyAutoconvFourier.comp continuous_snd))).norm
  refine (integrable_one_add_abs_mul_gevreyAutoconvFourier.mul_prod
    integrable_one_add_abs_mul_gevreyAutoconvFourier).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only [Function.uncurry]
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), gevreySieveKernel_def, norm_mul, norm_mul,
    norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (gevreyAutoconvFourier_nonneg p.1),
    abs_of_nonneg (gevreyAutoconvFourier_nonneg p.2)]
  have hden : (1 : ℝ) ≤ ‖(2 : ℂ) + Complex.I * ((p.1 : ℂ) + (p.2 : ℂ))‖ := by
    have h2 := two_le_norm_two_add_I_mul (p.1 + p.2); push_cast at h2; linarith
  have hdiv :
      ‖(1 : ℂ) + Complex.I * (p.1 : ℂ)‖ * ‖(1 : ℂ) + Complex.I * (p.2 : ℂ)‖ /
          ‖(2 : ℂ) + Complex.I * ((p.1 : ℂ) + (p.2 : ℂ))‖ ≤
        (1 + |p.1|) * (1 + |p.2|) :=
    (div_le_self (by positivity) hden).trans
      (mul_le_mul (norm_one_add_I_mul_le p.1) (norm_one_add_I_mul_le p.2)
        (norm_nonneg _) (by positivity))
  calc
    ‖(1 : ℂ) + Complex.I * (p.1 : ℂ)‖ * ‖(1 : ℂ) + Complex.I * (p.2 : ℂ)‖ /
        ‖(2 : ℂ) + Complex.I * ((p.1 : ℂ) + (p.2 : ℂ))‖ *
        gevreyAutoconvFourier p.1 * gevreyAutoconvFourier p.2
      ≤ (1 + |p.1|) * (1 + |p.2|) * gevreyAutoconvFourier p.1 * gevreyAutoconvFourier p.2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hdiv (gevreyAutoconvFourier_nonneg p.1))
          (gevreyAutoconvFourier_nonneg p.2)
    _ = ((1 + |p.1|) * gevreyAutoconvFourier p.1) * ((1 + |p.2|) * gevreyAutoconvFourier p.2) := by
        ring

private lemma integral_Ioi_cexp_neg_mul {z : ℂ} (hz : 0 < z.re) :
    ∫ u in Set.Ioi (0 : ℝ), Complex.exp (-(z * (u : ℂ))) = 1 / z := by
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  let F : ℝ → ℂ := fun u ↦ -(1 / z) * Complex.exp (-(z * (u : ℂ)))
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt F (Complex.exp (-(z * (u : ℂ)))) u := fun u _ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ -(z * (x : ℂ))) (-z) u := by
      simpa using (((hasDerivAt_id u).ofReal_comp).const_mul z).fun_neg
    convert (hlin.cexp).const_mul (-(1 / z)) using 1
    field_simp [hz_ne]
  have hint : IntegrableOn (fun u : ℝ ↦ Complex.exp (-(z * (u : ℂ)))) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -z.re) (neg_lt_zero.mpr hz) 0).mono'
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).neg)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ by rw [Complex.norm_exp]; simp [Complex.mul_re])
  have htendsto : Tendsto F atTop (𝓝 0) := by
    have hnorm : Tendsto (fun u : ℝ ↦ ‖Complex.exp (-(z * (u : ℂ)))‖) atTop (𝓝 0) := by
      have heq : (fun u : ℝ ↦ ‖Complex.exp (-(z * (u : ℂ)))‖) = fun u ↦ Real.exp (-z.re * u) := by
        funext u; rw [Complex.norm_exp]; simp [Complex.mul_re]
      rw [heq]
      exact Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hz) tendsto_id)
    simpa only [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm).const_mul (-(1 / z))
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htendsto]
  simp [F]

/-- Shifted bivariate Selberg sieve kernel identity: for all $\alpha, \beta \ge 0$,
$\iint_{\mathbb{R}^2} e^{-(1+it)\alpha} e^{-(1+it')\beta} K(t, t')\,\mathrm{d}t'\,\mathrm{d}t
= \int_0^\infty \tilde{\eta}'(u + \alpha)\,\tilde{\eta}'(u + \beta)\,\mathrm{d}u$. -/
theorem integral_exp_mul_gevreySieveKernel_eq {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∫ t : ℝ, ∫ t' : ℝ,
        Complex.exp (-(1 + Complex.I * t) * α) *
          Complex.exp (-(1 + Complex.I * t') * β) *
          gevreySieveKernel t t' =
      ((∫ u in Set.Ioi (0 : ℝ),
        deriv gevreyAutoconvBumpTilted (u + α) *
          deriv gevreyAutoconvBumpTilted (u + β) : ℝ) : ℂ) := by
  let g : ℝ → ℝ → ℂ := fun x t ↦
    (1 + Complex.I * t) * (gevreyAutoconvFourier t : ℂ) *
      Complex.exp (-((1 + Complex.I * t) * x))
  let H : (ℝ × ℝ) → ℝ → ℂ := fun p u ↦ g (u + α) p.1 * g (u + β) p.2
  have hinner_u : ∀ t t' : ℝ,
      Complex.exp (-(1 + Complex.I * t) * α) *
        Complex.exp (-(1 + Complex.I * t') * β) *
        gevreySieveKernel t t' =
      ∫ u in Set.Ioi (0 : ℝ), H (t, t') u := fun t t' ↦ by
    let z : ℂ := 2 + Complex.I * ((t : ℂ) + (t' : ℂ))
    have hz : 0 < z.re := by simp [z]
    have hpull :
        (fun u : ℝ ↦ H (t, t') u) =
          fun u : ℝ ↦
            (Complex.exp (-(1 + Complex.I * t) * α) *
              Complex.exp (-(1 + Complex.I * t') * β) *
              ((1 + Complex.I * t) * (1 + Complex.I * t')) *
              (gevreyAutoconvFourier t : ℂ) * (gevreyAutoconvFourier t' : ℂ)) *
              Complex.exp (-(z * (u : ℂ))) := by
      funext u; dsimp only [H, g, z]
      have hexp :
          Complex.exp (-((1 + Complex.I * t) * (u + α : ℝ))) *
              Complex.exp (-((1 + Complex.I * t') * (u + β : ℝ))) =
            Complex.exp (-(1 + Complex.I * t) * α) *
              Complex.exp (-(1 + Complex.I * t') * β) *
              Complex.exp (-((2 + Complex.I * ((t : ℂ) + (t' : ℂ))) * (u : ℂ))) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      calc
        (1 + Complex.I * t) * (gevreyAutoconvFourier t : ℂ) *
            Complex.exp (-((1 + Complex.I * t) * ↑(u + α))) *
            ((1 + Complex.I * t') * (gevreyAutoconvFourier t' : ℂ) *
              Complex.exp (-((1 + Complex.I * t') * ↑(u + β))))
          = ((1 + Complex.I * t) * (1 + Complex.I * t')) *
              (gevreyAutoconvFourier t : ℂ) * (gevreyAutoconvFourier t' : ℂ) *
              (Complex.exp (-((1 + Complex.I * t) * ↑(u + α))) *
                Complex.exp (-((1 + Complex.I * t') * ↑(u + β)))) := by ring
        _ = _ := by rw [hexp]; ring
    rw [hpull, MeasureTheory.integral_const_mul, integral_Ioi_cexp_neg_mul hz,
      gevreySieveKernel_def]
    dsimp only [z]; ring
  have hH_cont : Continuous (Function.uncurry H) := by
    have hg : ∀ γ : ℝ, Continuous (fun q : ℝ × ℝ ↦ g (q.2 + γ) q.1) := fun γ ↦
      (((continuous_const.add
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).mul
        (Complex.continuous_ofReal.comp (continuous_gevreyAutoconvFourier.comp continuous_fst))).mul
        (Complex.continuous_exp.comp
          (continuous_neg.comp
            ((continuous_const.add
              (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).mul
              (Complex.continuous_ofReal.comp (continuous_snd.add continuous_const))))))
    exact ((hg α).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
      ((hg β).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hH_int :
      Integrable (Function.uncurry H)
        ((volume.prod volume).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    refine ((integrable_one_add_abs_mul_gevreyAutoconvFourier.mul_prod
      integrable_one_add_abs_mul_gevreyAutoconvFourier).mul_prod
      (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0)).mono'
      hH_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only [Function.uncurry, H, g]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (gevreyAutoconvFourier_nonneg q.1.1),
      abs_of_nonneg (gevreyAutoconvFourier_nonneg q.1.2),
      norm_exp_neg_one_add_I_mul, norm_exp_neg_one_add_I_mul]
    have h1 := gevreyAutoconvFourier_nonneg q.1.1
    have h2 := gevreyAutoconvFourier_nonneg q.1.2
    have hn1 := norm_one_add_I_mul_le q.1.1
    have hn2 := norm_one_add_I_mul_le q.1.2
    have hexp_le : Real.exp (-(q.2 + α)) * Real.exp (-(q.2 + β)) ≤ Real.exp (-2 * q.2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc
      ‖(1 : ℂ) + Complex.I * q.1.1‖ * gevreyAutoconvFourier q.1.1 * Real.exp (-(q.2 + α)) *
          (‖(1 : ℂ) + Complex.I * q.1.2‖ * gevreyAutoconvFourier q.1.2 * Real.exp (-(q.2 + β)))
        = (‖(1 : ℂ) + Complex.I * q.1.1‖ * gevreyAutoconvFourier q.1.1) *
            (‖(1 : ℂ) + Complex.I * q.1.2‖ * gevreyAutoconvFourier q.1.2) *
            (Real.exp (-(q.2 + α)) * Real.exp (-(q.2 + β))) := by ring
      _ ≤ ((1 + |q.1.1|) * gevreyAutoconvFourier q.1.1) *
            ((1 + |q.1.2|) * gevreyAutoconvFourier q.1.2) * Real.exp (-2 * q.2) :=
          mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_right hn1 h1) (mul_le_mul_of_nonneg_right hn2 h2)
              (by positivity) (by positivity))
            hexp_le (by positivity) (by positivity)
  have hlhs_prod :
      (∫ t : ℝ, ∫ t' : ℝ,
          Complex.exp (-(1 + Complex.I * t) * α) *
            Complex.exp (-(1 + Complex.I * t') * β) *
            gevreySieveKernel t t') =
        ∫ p : ℝ × ℝ, (∫ u in Set.Ioi (0 : ℝ), H p u) ∂(volume.prod volume) := by
    simp_rw [hinner_u]
    exact (MeasureTheory.integral_prod _ hH_int.integral_prod_left).symm
  rw [hlhs_prod, MeasureTheory.integral_integral_swap hH_int]
  have hslice : ∀ u : ℝ,
      ∫ p : ℝ × ℝ, H p u ∂(volume.prod volume) =
        ((deriv gevreyAutoconvBumpTilted (u + α) *
          deriv gevreyAutoconvBumpTilted (u + β) : ℝ) : ℂ) := fun u ↦ by
    have hfact : ∫ p : ℝ × ℝ, H p u ∂(volume.prod volume) =
        (∫ t : ℝ, g (u + α) t) * (∫ t' : ℝ, g (u + β) t') := by
      simpa only [H] using
        MeasureTheory.integral_prod_mul (μ := volume) (ν := volume)
          (f := g (u + α)) (g := g (u + β))
    have hα_eq : ∫ t : ℝ, g (u + α) t = -((deriv gevreyAutoconvBumpTilted (u + α) : ℝ) : ℂ) := by
      dsimp only [g]; rw [deriv_gevreyAutoconvBumpTilted_eq_integral_fourier (u + α), neg_neg]
    have hβ_eq : ∫ t' : ℝ, g (u + β) t' = -((deriv gevreyAutoconvBumpTilted (u + β) : ℝ) : ℂ) := by
      dsimp only [g]; rw [deriv_gevreyAutoconvBumpTilted_eq_integral_fourier (u + β), neg_neg]
    rw [hfact, hα_eq, hβ_eq, neg_mul_neg, Complex.ofReal_mul]
  simp_rw [hslice]
  exact integral_ofReal

/-- Uniform bound for the shifted bivariate Selberg sieve kernel integral: for all
$\alpha, \beta \ge 0$, the norm of the shifted double integral is at most `gevreySieveConst`. -/
theorem norm_integral_exp_mul_gevreySieveKernel_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ‖∫ t : ℝ, ∫ t' : ℝ,
        Complex.exp (-(1 + Complex.I * t) * α) *
          Complex.exp (-(1 + Complex.I * t') * β) *
          gevreySieveKernel t t'‖ ≤ gevreySieveConst := by
  rw [integral_exp_mul_gevreySieveKernel_eq hα hβ, Complex.norm_real, Real.norm_eq_abs]
  have hint_shift : ∀ γ : ℝ,
      IntegrableOn (fun u : ℝ ↦ (deriv gevreyAutoconvBumpTilted (u + γ)) ^ 2) (Set.Ioi 0) :=
    fun γ ↦ (integrable_deriv_gevreyAutoconvBumpTilted_sq.comp_add_right γ).integrableOn
  have hamgm : ∀ a b : ℝ, |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := fun a b ↦ by
    rw [abs_mul]
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  have hint_prod :
      IntegrableOn
        (fun u : ℝ ↦
          |deriv gevreyAutoconvBumpTilted (u + α) * deriv gevreyAutoconvBumpTilted (u + β)|)
        (Set.Ioi 0) := by
    have hcont_d : Continuous (deriv gevreyAutoconvBumpTilted) :=
      (contDiff_infty_iff_deriv.mp contDiff_gevreyAutoconvBumpTilted).2.continuous
    refine (((hint_shift α).add (hint_shift β)).div_const 2).mono'
      (((hcont_d.comp (continuous_id.add continuous_const)).mul
        (hcont_d.comp (continuous_id.add continuous_const))).abs).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact hamgm _ _
  have hshift_le : ∀ {γ : ℝ}, 0 ≤ γ →
      ∫ u in Set.Ioi (0 : ℝ), (deriv gevreyAutoconvBumpTilted (u + γ)) ^ 2 ≤
        gevreySieveConst := fun {γ} hγ ↦ by
    rw [gevreySieveConst_def]
    have hchg :
        ∫ u in Set.Ioi (0 : ℝ), (deriv gevreyAutoconvBumpTilted (u + γ)) ^ 2 =
          ∫ v in Set.Ioi γ, (deriv gevreyAutoconvBumpTilted v) ^ 2 := by
      have hpre : (fun u : ℝ ↦ u + γ) ⁻¹' Set.Ioi γ = Set.Ioi 0 := by ext u; simp
      rw [← hpre]
      exact (MeasureTheory.measurePreserving_add_right volume γ).setIntegral_preimage_emb
        (measurableEmbedding_addRight γ)
        (fun v : ℝ ↦ (deriv gevreyAutoconvBumpTilted v) ^ 2) (Set.Ioi γ)
    rw [hchg]
    exact MeasureTheory.setIntegral_mono_set
      integrable_deriv_gevreyAutoconvBumpTilted_sq.integrableOn
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall (Set.Ioi_subset_Ioi hγ))
  have h1 :
      |∫ u in Set.Ioi (0 : ℝ),
          deriv gevreyAutoconvBumpTilted (u + α) * deriv gevreyAutoconvBumpTilted (u + β)| ≤
        ∫ u in Set.Ioi (0 : ℝ),
          |deriv gevreyAutoconvBumpTilted (u + α) * deriv gevreyAutoconvBumpTilted (u + β)| := by
    simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
      (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (fun u : ℝ ↦ deriv gevreyAutoconvBumpTilted (u + α) * deriv gevreyAutoconvBumpTilted (u + β))
  have h2 :
      ∫ u in Set.Ioi (0 : ℝ),
          |deriv gevreyAutoconvBumpTilted (u + α) * deriv gevreyAutoconvBumpTilted (u + β)| ≤
        ∫ u in Set.Ioi (0 : ℝ),
          ((deriv gevreyAutoconvBumpTilted (u + α)) ^ 2 +
            (deriv gevreyAutoconvBumpTilted (u + β)) ^ 2) / 2 :=
    MeasureTheory.setIntegral_mono hint_prod (((hint_shift α).add (hint_shift β)).div_const 2)
      fun u ↦ hamgm _ _
  rw [MeasureTheory.integral_div, MeasureTheory.integral_add (hint_shift α) (hint_shift β)] at h2
  linarith [hshift_le hα, hshift_le hβ]

/-- Exact bivariate integral of `gevreySieveKernel` equals `gevreySieveConst`. -/
theorem integral_gevreySieveKernel_eq :
    ∫ t : ℝ, ∫ t' : ℝ, gevreySieveKernel t t' = (gevreySieveConst : ℂ) := by
  have h := integral_exp_mul_gevreySieveKernel_eq (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, add_zero] at h
  simpa only [← sq, ← gevreySieveConst_def] using h

end Gevrey

end
