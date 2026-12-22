/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.GevreyBump.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.Decay

/-!
# Gevrey-2 Subexponentially Decaying Fourier Frequency Cut-off

This module establishes subexponential Fourier decay `O(exp(-c √|ξ|))` for compactly supported
one-dimensional Gevrey-$2$ functions via repeated integration by parts, boosts the decay exponent
by dilation and iterated self-convolution while keeping support inside `[-1/2, 1/2]`, and
constructs a concrete smooth frequency cut-off `Gevrey.gevreyFreqCutoff : ℝ → ℂ` whose Fourier
transform equals `1` on `[-1, 1]`, vanishes outside `[-2, 2]`, satisfies `‖𝓕 ψ ξ - 1‖ ≤ 1`
everywhere, and satisfies `‖ψ x‖, ‖ψ' x‖ ≤ C exp(-√|x|)` for all `x ∈ ℝ`.

## Main declarations

- `Gevrey.exists_norm_fourier_le_exp_neg_sqrt_of_isGevreyClass_two`,
  `Gevrey.exists_norm_fourierInv_le_exp_neg_sqrt_of_isGevreyClass_two`: subexponential Fourier and
  inverse-Fourier decay of compactly supported Gevrey-$2$ functions.
- `Gevrey.gevreyUnitBump`: normalized centered Gevrey-$2$ bump on `[-1/2, 1/2]`.
- `Gevrey.gevreyFreqCutoffHat`, `Gevrey.gevreyFreqCutoff`: frequency-side convolved cut-off
  symbol on `[-2, 2]` and the spatial cut-off `𝓕⁻ gevreyFreqCutoffHat`.
- `Gevrey.contDiff_gevreyFreqCutoff`, `Gevrey.fourier_gevreyFreqCutoff`,
  `Gevrey.fourier_gevreyFreqCutoff_eq_one_of_abs_le_one`,
  `Gevrey.fourier_gevreyFreqCutoff_eq_zero_of_two_lt_abs`,
  `Gevrey.norm_fourier_gevreyFreqCutoff_sub_one_le`, `Gevrey.integrable_gevreyFreqCutoff`,
  `Gevrey.integrable_deriv_gevreyFreqCutoff`, `Gevrey.exists_norm_and_deriv_gevreyFreqCutoff_le`:
  smoothness, exact band-limiting, boundedness, integrability, and `exp(-√|x|)` spatial/derivative
  decay of `gevreyFreqCutoff`.
- `Gevrey.IsFreqCutoff`, `Gevrey.isFreqCutoff_def`, `Gevrey.isFreqCutoff_iff`,
  `Gevrey.exists_isFreqCutoff_gevreyFreqCutoff`, `Gevrey.not_isFreqCutoff_zero`: reusable
  specification predicate with projection API and positive/negative witnesses.

## References

* Diana Carbajal, José Luis Romero, *Model agnostic signal encoding by leaky integrate and fire,
  performance and uncertainty*, arXiv:2412.12994 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Filter Topology Real
open scoped ContDiff Convolution FourierTransform SchwartzMap

namespace Gevrey

/-! ### Section 1: Subexponential Fourier Decay of Compactly Supported Gevrey-2 Functions -/

private lemma factorial_le_pow_self (N : ℕ) : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hpow : (N : ℝ) ^ N ≤ ((N : ℝ) + 1) ^ N :=
      pow_le_pow_left₀ (Nat.cast_nonneg N) (by linarith) N
    calc
      ((N : ℝ) + 1) * (N.factorial : ℝ) ≤ ((N : ℝ) + 1) * (N : ℝ) ^ N := by
        gcongr
      _ ≤ ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ N := by gcongr
      _ = ((N : ℝ) + 1) ^ (N + 1) := by rw [pow_succ']

private lemma half_pow_floor_sqrt_le {a t : ℝ} (ha : 0 < a) :
    (1 / 2 : ℝ) ^ (Nat.floor (Real.sqrt (a * t))) ≤
      2 * Real.exp (-(Real.log 2 * Real.sqrt a) * Real.sqrt t) := by
  set N : ℕ := Nat.floor (Real.sqrt (a * t))
  have hsqrt_le : Real.sqrt (a * t) < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hneg : -(N : ℝ) ≤ 1 - Real.sqrt (a * t) := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow_eq : (1 / 2 : ℝ) ^ N = Real.exp ((-(N : ℝ)) * Real.log 2) := by
    calc
      (1 / 2 : ℝ) ^ N = (Real.exp (-Real.log 2)) ^ N := by
        rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
      _ = Real.exp ((N : ℝ) * (-Real.log 2)) := by rw [← exp_natCast_mul]
      _ = Real.exp ((-(N : ℝ)) * Real.log 2) := by ring_nf
  have hexp : Real.exp ((-(N : ℝ)) * Real.log 2) ≤
      Real.exp ((1 - Real.sqrt (a * t)) * Real.log 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hneg hlog2.le)
  have hsplit : Real.exp ((1 - Real.sqrt (a * t)) * Real.log 2) =
      2 * Real.exp (-(Real.log 2 * Real.sqrt a) * Real.sqrt t) := by
    rw [sub_mul, one_mul, Real.exp_sub, Real.exp_log (by norm_num), Real.sqrt_mul ha.le,
      div_eq_mul_inv, ← Real.exp_neg]
    congr 1
    ring_nf
  exact hpow_eq ▸ hexp.trans_eq hsplit

private lemma norm_iteratedFDeriv_ofReal_eq_abs_iteratedDeriv {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ n (fun y : ℝ ↦ (f y : ℂ)) x‖ = |iteratedDeriv n f x| := by
  have hcont : ContDiffAt ℝ n f x := (hf.of_le (by simp)).contDiffAt
  have hfun : (fun y : ℝ ↦ (f y : ℂ)) = Complex.ofRealLI ∘ f := rfl
  rw [hfun, Complex.ofRealLI.norm_iteratedFDeriv_comp_left hcont le_rfl,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]

private lemma integrable_iteratedFDeriv_ofReal_of_tsupport_subset {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) {R : ℝ} (hR : tsupport f ⊆ Set.Icc (-R) R) (n : ℕ) :
    Integrable (iteratedFDeriv ℝ n (fun y : ℝ ↦ (f y : ℂ))) := by
  have hfC : ContDiff ℝ ∞ (fun y : ℝ ↦ (f y : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hcont : Continuous (iteratedFDeriv ℝ n (fun y : ℝ ↦ (f y : ℂ))) :=
    hfC.continuous_iteratedFDeriv (by simp)
  have hsupp_f : HasCompactSupport (fun y : ℝ ↦ (f y : ℂ)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun y hy ↦ by
      apply hR
      apply subset_tsupport
      simpa using hy
  exact hcont.integrable_of_hasCompactSupport (hsupp_f.iteratedFDeriv n)

private lemma hasDerivAt_fourierInv {f : ℝ → ℂ} (hf : Integrable f)
    (hxf : Integrable (fun x : ℝ ↦ x • f x)) (w : ℝ) :
    HasDerivAt (𝓕⁻ f) (𝓕⁻ (fun x : ℝ ↦ (2 * π * Complex.I * x) • f x) w) w := by
  have hfour : HasDerivAt (𝓕 f) (𝓕 (fun x : ℝ ↦ (-2 * π * Complex.I * x) • f x) (-w)) (-w) :=
    Real.hasDerivAt_fourier hf hxf (-w)
  have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1 : ℝ) w := (hasDerivAt_id w).neg
  have hcomp : HasDerivAt (fun t : ℝ ↦ 𝓕 f (-t))
      ((-1 : ℝ) • 𝓕 (fun x : ℝ ↦ (-2 * π * Complex.I * x) • f x) (-w)) w :=
    hfour.scomp w hneg
  have hfun : (𝓕⁻ f) = fun t : ℝ ↦ 𝓕 f (-t) := by
    ext t
    exact Real.fourierInv_eq_fourier_neg f t
  rw [hfun]
  refine hcomp.congr_deriv ?_
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_eq, Real.fourier_eq, ← integral_smul]
  congr 1 with x
  rw [smul_comm (-1 : ℝ)]
  simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one]
  congr 1
  ring

/-- Subexponential decay of the Fourier transform of any compactly supported Gevrey-$2$
function: if `IsGevreyClass 2 f` and `HasCompactSupport f`, then there exist `C₁, c₁ > 0`
such that `‖𝓕 (fun x ↦ (f x : ℂ)) ξ‖ ≤ C₁ * Real.exp (-c₁ * Real.sqrt |ξ|)` for all `ξ`. -/
theorem exists_norm_fourier_le_exp_neg_sqrt_of_isGevreyClass_two {f : ℝ → ℝ}
    (hf : IsGevreyClass 2 f) (hsupp : HasCompactSupport f) :
    ∃ C₁ c₁ : ℝ, 0 < C₁ ∧ 0 < c₁ ∧
      ∀ ξ : ℝ, ‖𝓕 (fun x : ℝ ↦ (f x : ℂ)) ξ‖ ≤ C₁ * Real.exp (-c₁ * Real.sqrt |ξ|) := by
  obtain ⟨R₀, hR₀⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have htsupp : tsupport f ⊆ Set.Icc (-R) R := fun x hx ↦ by
    have hx' : |x| ≤ R₀ := by
      simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hR₀ hx)
    have hxR : |x| ≤ R := hx'.trans (le_max_left R₀ 1)
    exact abs_le.mp hxR
  obtain ⟨C₀, hC₀_pos, hbound⟩ := hf.exists_bound
  let M : ℝ := max C₀ 1
  have hM_ge : 1 ≤ M := le_max_right C₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  let a : ℝ := π / M
  have ha_pos : 0 < a := div_pos Real.pi_pos hM_pos
  let C₁ : ℝ := 4 * R * M
  let c₁ : ℝ := Real.log 2 * Real.sqrt a
  have hC₁_pos : 0 < C₁ := by positivity
  have hc₁_pos : 0 < c₁ := mul_pos (Real.log_pos (by norm_num)) (Real.sqrt_pos.mpr ha_pos)
  refine ⟨C₁, c₁, hC₁_pos, hc₁_pos, fun ξ ↦ ?_⟩
  let g : ℝ → ℂ := fun x ↦ (f x : ℂ)
  have hg_contDiff : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp hf.contDiff
  have hint_g : ∀ n : ℕ, Integrable (iteratedFDeriv ℝ n g) :=
    integrable_iteratedFDeriv_ofReal_of_tsupport_subset hf.contDiff htsupp
  have hint_bound (N : ℕ) :
      ∫ x, ‖iteratedFDeriv ℝ N g x‖ ≤ (2 * R) * (M ^ (N + 1) * (N.factorial : ℝ) ^ 2) := by
    let B : ℝ := M ^ (N + 1) * (N.factorial : ℝ) ^ 2
    have hB_nonneg : 0 ≤ B := by positivity
    have hdom : Integrable ((Set.Icc (-R) R).indicator fun _ ↦ B) :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
    have hpt (x : ℝ) : ‖iteratedFDeriv ℝ N g x‖ ≤ (Set.Icc (-R) R).indicator (fun _ ↦ B) x := by
      rw [norm_iteratedFDeriv_ofReal_eq_abs_iteratedDeriv hf.contDiff N x]
      by_cases hx : x ∈ Set.Icc (-R) R
      · rw [Set.indicator_of_mem hx]
        have hC₀M : C₀ ^ (N + 1) ≤ M ^ (N + 1) :=
          pow_le_pow_left₀ hC₀_pos.le (le_max_left C₀ 1) _
        have hfac2 : (N.factorial : ℝ) ^ (2 : ℝ) = (N.factorial : ℝ) ^ 2 := by norm_cast
        have hfx := hbound N x
        rw [hfac2] at hfx
        exact hfx.trans (mul_le_mul_of_nonneg_right hC₀M (by positivity))
      · rw [Set.indicator_of_notMem hx]
        have hx_not_ts : x ∉ tsupport f := fun h ↦ hx (htsupp h)
        have hzero : f =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
          filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx_not_ts] with y hy
          by_contra hne
          exact hy (subset_tsupport f hne)
        rw [hzero.iteratedDeriv_eq N, iteratedDeriv_const]
        split_ifs <;> simp
    have hmono := integral_mono (hint_g N).norm hdom hpt
    refine hmono.trans_eq ?_
    rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, Real.volume_real_Icc_of_le
      (by linarith)]
    ring
  let N : ℕ := Nat.floor (Real.sqrt (a * |ξ|))
  have hpow_decay : ‖𝓕 g ξ‖ ≤ (2 * R * M) * (1 / 2 : ℝ) ^ N := by
    by_cases hN : N = 0
    · rw [hN, pow_zero, mul_one]
      have h0 : ‖𝓕 g ξ‖ ≤ ∫ x, ‖g x‖ := Real.norm_fourier_le_integral_norm g ξ
      have h0' : ∫ x, ‖g x‖ = ∫ x, ‖iteratedFDeriv ℝ 0 g x‖ := by
        simp [norm_iteratedFDeriv_zero]
      have hb0 := hint_bound 0
      simp only [zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one] at hb0
      exact h0.trans (h0' ▸ hb0)
    · have hN_pos : 0 < N := Nat.pos_of_ne_zero hN
      have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have hN_le_sqrt : (N : ℝ) ≤ Real.sqrt (a * |ξ|) := Nat.floor_le (by positivity)
      have hN_sq : (N : ℝ) ^ 2 ≤ a * |ξ| := by
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le_sqrt 2
        rwa [Real.sq_sqrt (by positivity)] at hsq
      have hM_le : M * (N : ℝ) ^ 2 ≤ π * |ξ| := by
        calc
          M * (N : ℝ) ^ 2 ≤ M * (a * |ξ|) := mul_le_mul_of_nonneg_left hN_sq hM_pos.le
          _ = π * |ξ| := by dsimp only [a]; field_simp
      have hξ_pos : 0 < |ξ| := by
        by_contra hle
        push Not at hle
        have hξ0 : |ξ| = 0 := le_antisymm hle (abs_nonneg ξ)
        rw [hξ0, mul_zero] at hM_le
        nlinarith [sq_pos_of_pos hN_real_pos]
      have hden_pos : 0 < 2 * π * |ξ| := mul_pos (mul_pos (by norm_num) Real.pi_pos) hξ_pos
      have hgN : ContDiff ℝ N g := hg_contDiff.of_le (by simp)
      have hibp := TauCeti.pow_mul_norm_fourier_le_integral_norm_iteratedFDeriv
        (fun n hn ↦ hgN.differentiable_iteratedFDeriv (by exact_mod_cast hn))
        (fun n _ ↦ hint_g n) ξ (N := N)
      rw [Real.norm_eq_abs] at hibp
      have hibp' := hibp.trans (hint_bound N)
      have hdiv : ‖𝓕 g ξ‖ ≤ (2 * R * M) * (M * (N : ℝ) ^ 2 / (2 * π * |ξ|)) ^ N := by
        have hfac : (N.factorial : ℝ) ^ 2 ≤ ((N : ℝ) ^ N) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (factorial_le_pow_self N) 2
        have hpow_div : ‖𝓕 g ξ‖ ≤
            ((2 * R) * (M ^ (N + 1) * (N.factorial : ℝ) ^ 2)) / (2 * π * |ξ|) ^ N :=
          (le_div_iff₀ (pow_pos hden_pos N)).mpr (by rw [mul_comm]; exact hibp')
        refine hpow_div.trans ?_
        have hle_num : (2 * R) * (M ^ (N + 1) * (N.factorial : ℝ) ^ 2) ≤
            (2 * R) * (M ^ (N + 1) * ((N : ℝ) ^ N) ^ 2) := by gcongr
        refine (div_le_div_of_nonneg_right hle_num (pow_nonneg hden_pos.le N)).trans_eq ?_
        have hpow_N2 : ((N : ℝ) ^ N) ^ 2 = ((N : ℝ) ^ 2) ^ N := by
          rw [← pow_mul, mul_comm N 2, pow_mul]
        rw [hpow_N2, div_pow, mul_pow, pow_succ]
        ring
      have hratio : M * (N : ℝ) ^ 2 / (2 * π * |ξ|) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hden_pos (by norm_num)]
        linarith
      refine hdiv.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact pow_le_pow_left₀ (by positivity) hratio N
  calc
    ‖𝓕 g ξ‖ ≤ (2 * R * M) * (1 / 2 : ℝ) ^ N := hpow_decay
    _ ≤ (2 * R * M) * (2 * Real.exp (-c₁ * Real.sqrt |ξ|)) := by
      gcongr
      exact half_pow_floor_sqrt_le ha_pos
    _ = C₁ * Real.exp (-c₁ * Real.sqrt |ξ|) := by ring

/-- Subexponential decay of the inverse Fourier transform of any compactly supported Gevrey-$2$
function. -/
theorem exists_norm_fourierInv_le_exp_neg_sqrt_of_isGevreyClass_two {f : ℝ → ℝ}
    (hf : IsGevreyClass 2 f) (hsupp : HasCompactSupport f) :
    ∃ C₁ c₁ : ℝ, 0 < C₁ ∧ 0 < c₁ ∧
      ∀ x : ℝ, ‖𝓕⁻ (fun ξ : ℝ ↦ (f ξ : ℂ)) x‖ ≤ C₁ * Real.exp (-c₁ * Real.sqrt |x|) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, h⟩ :=
    exists_norm_fourier_le_exp_neg_sqrt_of_isGevreyClass_two hf hsupp
  refine ⟨C₁, c₁, hC₁, hc₁, fun x ↦ ?_⟩
  rw [Real.fourierInv_eq_fourier_neg]
  simpa [abs_neg] using h (-x)

/-! ### Section 2: Normalized Bump, Dilation Scaling, and Iterated Convolution -/

/-- Centered, $L^1$-normalized Gevrey-$2$ bump supported in $[-1/2, 1/2]$, defined from
`gevreyBump` by `(∫ t, gevreyBump t)⁻¹ * gevreyBump (x + 1 / 2)`. -/
noncomputable def gevreyUnitBump (x : ℝ) : ℝ :=
  (∫ t, gevreyBump t)⁻¹ * gevreyBump (x + 1 / 2)

theorem gevreyUnitBump_def (x : ℝ) :
    gevreyUnitBump x = (∫ t, gevreyBump t)⁻¹ * gevreyBump (x + 1 / 2) := by rfl

/-- `gevreyUnitBump` belongs to Gevrey class $2$. -/
theorem isGevreyClass_two_gevreyUnitBump : IsGevreyClass 2 gevreyUnitBump :=
  (isGevreyClass_two_gevreyBump.comp_add_const (1 / 2)).smul _

/-- `gevreyUnitBump` is smooth ($C^\infty$). -/
theorem contDiff_gevreyUnitBump : ContDiff ℝ ∞ gevreyUnitBump :=
  isGevreyClass_two_gevreyUnitBump.contDiff

/-- `gevreyUnitBump` is everywhere nonnegative. -/
theorem gevreyUnitBump_nonneg (x : ℝ) : 0 ≤ gevreyUnitBump x :=
  mul_nonneg (inv_nonneg.mpr integral_gevreyBump_pos.le) (gevreyBump_nonneg _)

/-- `gevreyUnitBump` vanishes outside $[-1/2, 1/2]$. -/
theorem gevreyUnitBump_eq_zero_of_notMem_Icc {x : ℝ} (hx : x ∉ Set.Icc (-1 / 2) (1 / 2)) :
    gevreyUnitBump x = 0 := by
  rw [gevreyUnitBump_def,
    gevreyBump_eq_zero_of_notMem_Icc fun hmem ↦ hx ⟨by linarith [hmem.1], by linarith [hmem.2]⟩,
    mul_zero]

/-- The topological support of `gevreyUnitBump` is contained in $[-1/2, 1/2]$. -/
theorem tsupport_gevreyUnitBump_subset : tsupport gevreyUnitBump ⊆ Set.Icc (-1 / 2) (1 / 2) :=
  closure_minimal
    (fun _ hx ↦ by_contra fun h ↦ hx (gevreyUnitBump_eq_zero_of_notMem_Icc h)) isClosed_Icc

/-- `gevreyUnitBump` has compact support. -/
theorem hasCompactSupport_gevreyUnitBump : HasCompactSupport gevreyUnitBump :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun _ hx ↦
    by_contra fun h ↦ hx (gevreyUnitBump_eq_zero_of_notMem_Icc h)

/-- `gevreyUnitBump` is integrable on $\mathbb{R}$. -/
theorem integrable_gevreyUnitBump : Integrable gevreyUnitBump :=
  contDiff_gevreyUnitBump.continuous.integrable_of_hasCompactSupport
    hasCompactSupport_gevreyUnitBump

/-- The total integral of `gevreyUnitBump` over $\mathbb{R}$ is $1$. -/
theorem integral_gevreyUnitBump : ∫ x, gevreyUnitBump x = 1 := by
  simp_rw [gevreyUnitBump_def]
  rw [integral_const_mul, integral_add_right_eq_self gevreyBump (1 / 2),
    inv_mul_cancel₀ integral_gevreyBump_pos.ne']

private lemma fourierInv_gevreyUnitBump_decay_exists :
    ∃ C₁ c₁ : ℝ, 0 < C₁ ∧ 0 < c₁ ∧
      ∀ x : ℝ, ‖𝓕⁻ (fun ξ : ℝ ↦ (gevreyUnitBump ξ : ℂ)) x‖ ≤
        C₁ * Real.exp (-c₁ * Real.sqrt |x|) :=
  exists_norm_fourierInv_le_exp_neg_sqrt_of_isGevreyClass_two
    isGevreyClass_two_gevreyUnitBump hasCompactSupport_gevreyUnitBump

private noncomputable def gevreyDecayConst : ℝ :=
  Classical.choose fourierInv_gevreyUnitBump_decay_exists

private noncomputable def gevreyDecayRate : ℝ :=
  Classical.choose (Classical.choose_spec fourierInv_gevreyUnitBump_decay_exists)

private lemma gevreyDecayConst_pos : 0 < gevreyDecayConst :=
  (Classical.choose_spec (Classical.choose_spec fourierInv_gevreyUnitBump_decay_exists)).1

private lemma gevreyDecayRate_pos : 0 < gevreyDecayRate :=
  (Classical.choose_spec (Classical.choose_spec fourierInv_gevreyUnitBump_decay_exists)).2.1

private lemma norm_fourierInv_gevreyUnitBump_le (x : ℝ) :
    ‖𝓕⁻ (fun ξ : ℝ ↦ (gevreyUnitBump ξ : ℂ)) x‖ ≤
      gevreyDecayConst * Real.exp (-gevreyDecayRate * Real.sqrt |x|) :=
  (Classical.choose_spec (Classical.choose_spec fourierInv_gevreyUnitBump_decay_exists)).2.2 x

private noncomputable def gevreyBoostOrder : ℕ :=
  max 2 (Nat.ceil (4 / gevreyDecayRate ^ 2))

private lemma gevreyBoostOrder_def :
    gevreyBoostOrder = max 2 (Nat.ceil (4 / gevreyDecayRate ^ 2)) := rfl

private lemma two_le_gevreyBoostOrder : 2 ≤ gevreyBoostOrder :=
  le_max_left _ _

private lemma two_le_decayRate_mul_sqrt_boostOrder :
    2 ≤ gevreyDecayRate * Real.sqrt (gevreyBoostOrder : ℝ) := by
  have hc : 0 < gevreyDecayRate := gevreyDecayRate_pos
  have hceil_nat : Nat.ceil (4 / gevreyDecayRate ^ 2) ≤ gevreyBoostOrder := by
    rw [gevreyBoostOrder_def]
    exact le_max_right 2 _
  have hceil : 4 / gevreyDecayRate ^ 2 ≤ (gevreyBoostOrder : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_nat)
  have hsq : (2 : ℝ) ^ 2 ≤ (gevreyDecayRate * Real.sqrt (gevreyBoostOrder : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have h4 := mul_le_mul_of_nonneg_left hceil (sq_nonneg gevreyDecayRate)
    have heq : gevreyDecayRate ^ 2 * (4 / gevreyDecayRate ^ 2) = 4 := by
      have hc2 : gevreyDecayRate ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
      field_simp
    linarith
  nlinarith [mul_nonneg hc.le (Real.sqrt_nonneg (gevreyBoostOrder : ℝ))]

private lemma one_le_boostOrder_sub_one_mul_decayRate_div_sqrt :
    1 ≤ ((gevreyBoostOrder : ℝ) - 1) * gevreyDecayRate / Real.sqrt (gevreyBoostOrder : ℝ) := by
  have hm2 : (2 : ℝ) ≤ (gevreyBoostOrder : ℝ) := by exact_mod_cast two_le_gevreyBoostOrder
  have hm_pos : 0 < (gevreyBoostOrder : ℝ) := by linarith
  have hm_sub_nonneg : (0 : ℝ) ≤ (gevreyBoostOrder : ℝ) - 1 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (gevreyBoostOrder : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hc := two_le_decayRate_mul_sqrt_boostOrder
  have hmul : (gevreyBoostOrder : ℝ) ≤ 2 * ((gevreyBoostOrder : ℝ) - 1) := by linarith
  rw [le_div_iff₀ hsqrt_pos, one_mul]
  calc
    Real.sqrt (gevreyBoostOrder : ℝ)
      = (gevreyBoostOrder : ℝ) / Real.sqrt (gevreyBoostOrder : ℝ) := by
        rw [eq_div_iff hsqrt_pos.ne', Real.mul_self_sqrt hm_pos.le]
    _ ≤ 2 * ((gevreyBoostOrder : ℝ) - 1) / Real.sqrt (gevreyBoostOrder : ℝ) :=
        div_le_div_of_nonneg_right hmul hsqrt_pos.le
    _ ≤ (gevreyDecayRate * Real.sqrt (gevreyBoostOrder : ℝ)) * ((gevreyBoostOrder : ℝ) - 1) /
          Real.sqrt (gevreyBoostOrder : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hsqrt_pos.le
        exact mul_le_mul_of_nonneg_right hc hm_sub_nonneg
    _ = ((gevreyBoostOrder : ℝ) - 1) * gevreyDecayRate := by
        have hsqrt_ne : Real.sqrt (gevreyBoostOrder : ℝ) ≠ 0 := hsqrt_pos.ne'
        rw [mul_assoc, mul_comm (Real.sqrt (gevreyBoostOrder : ℝ)), ← mul_assoc,
          mul_div_cancel_right₀ _ hsqrt_ne, mul_comm]

private noncomputable def gevreyScaledBump (x : ℝ) : ℝ :=
  (gevreyBoostOrder : ℝ) * gevreyUnitBump ((gevreyBoostOrder : ℝ) * x)

private lemma gevreyScaledBump_def (x : ℝ) :
    gevreyScaledBump x = (gevreyBoostOrder : ℝ) * gevreyUnitBump ((gevreyBoostOrder : ℝ) * x) :=
  rfl

private lemma contDiff_gevreyScaledBump : ContDiff ℝ ∞ gevreyScaledBump :=
  contDiff_const.mul (contDiff_gevreyUnitBump.comp (contDiff_const.mul contDiff_id))

private lemma gevreyScaledBump_nonneg (x : ℝ) : 0 ≤ gevreyScaledBump x :=
  mul_nonneg (Nat.cast_nonneg _) (gevreyUnitBump_nonneg _)

private lemma tsupport_gevreyScaledBump_subset :
    tsupport gevreyScaledBump ⊆
      Set.Icc (-1 / (2 * (gevreyBoostOrder : ℝ))) (1 / (2 * (gevreyBoostOrder : ℝ))) := by
  have hm_pos : (0 : ℝ) < (gevreyBoostOrder : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) two_le_gevreyBoostOrder
  refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
  by_contra hnot
  have hmem : (gevreyBoostOrder : ℝ) * x ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    rintro ⟨h1, h2⟩
    apply hnot
    refine ⟨?_, ?_⟩
    · rw [neg_div, neg_le, le_div_iff₀ (by positivity)]
      linarith
    · rw [le_div_iff₀ (by positivity)]
      linarith
  exact hx (by rw [gevreyScaledBump_def, gevreyUnitBump_eq_zero_of_notMem_Icc hmem, mul_zero])

private lemma hasCompactSupport_gevreyScaledBump : HasCompactSupport gevreyScaledBump :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun _ hx ↦
    tsupport_gevreyScaledBump_subset (subset_tsupport _ hx)

private lemma integrable_gevreyScaledBump : Integrable gevreyScaledBump :=
  contDiff_gevreyScaledBump.continuous.integrable_of_hasCompactSupport
    hasCompactSupport_gevreyScaledBump

private lemma integral_gevreyScaledBump : ∫ x, gevreyScaledBump x = 1 := by
  have hm_pos : (0 : ℝ) < (gevreyBoostOrder : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) two_le_gevreyBoostOrder
  simp_rw [gevreyScaledBump_def]
  rw [integral_const_mul, Measure.integral_comp_mul_left gevreyUnitBump (gevreyBoostOrder : ℝ),
    integral_gevreyUnitBump, abs_inv, abs_of_pos hm_pos, smul_eq_mul, mul_one,
    mul_inv_cancel₀ hm_pos.ne']

private noncomputable def gevreyConvPow (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => 0
  | 1 => f
  | n + 2 => (gevreyConvPow f (n + 1)) ⋆ f

private lemma gevreyConvPow_succ (f : ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    gevreyConvPow f (k + 1) = (gevreyConvPow f k) ⋆ f := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

private lemma tsupport_convolution_lsmul_subset {f g : ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (hf : tsupport f ⊆ Set.Icc a₁ b₁) (hg : tsupport g ⊆ Set.Icc a₂ b₂) :
    tsupport (f ⋆ g) ⊆ Set.Icc (a₁ + a₂) (b₁ + b₂) := by
  refine closure_minimal ?_ isClosed_Icc
  refine (support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ)).trans ?_
  rintro x ⟨u, hu, v, hv, rfl⟩
  have hu' := hf (subset_tsupport f hu)
  have hv' := hg (subset_tsupport g hv)
  exact ⟨by linarith [hu'.1, hv'.1], by linarith [hu'.2, hv'.2]⟩

private lemma fourierInv_ofReal_convolution {f g : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕⁻ (fun ξ : ℝ ↦ ((f ⋆ g) ξ : ℂ)) x =
      𝓕⁻ (fun ξ : ℝ ↦ (f ξ : ℂ)) x * 𝓕⁻ (fun ξ : ℝ ↦ (g ξ : ℂ)) x := by
  have hfc : Integrable (fun ξ : ℝ ↦ (f ξ : ℂ)) := Complex.ofRealCLM.integrable_comp hf
  have hgc : Integrable (fun ξ : ℝ ↦ (g ξ : ℂ)) := Complex.ofRealCLM.integrable_comp hg
  have hconv : (fun ξ : ℝ ↦ ((f ⋆ g) ξ : ℂ)) =
      (fun ξ : ℝ ↦ (f ξ : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun ξ : ℝ ↦ (g ξ : ℂ)) := by
    ext ξ
    rw [convolution_def, convolution_mul]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hpt : (fun t : ℝ ↦ (f t : ℂ) * (g (ξ - t) : ℂ)) =
        fun t : ℝ ↦ ((f t * g (ξ - t) : ℝ) : ℂ) := by
      ext t
      push_cast
      rfl
    rw [hpt]
    exact _root_.integral_ofReal.symm
  rw [hconv]
  exact Real.fourierInv_mul_convolution_eq hfc hgc x

private lemma gevreyConvPow_scaledBump_props :
    ∀ k : ℕ, 1 ≤ k →
      ContDiff ℝ ∞ (gevreyConvPow gevreyScaledBump k) ∧
      HasCompactSupport (gevreyConvPow gevreyScaledBump k) ∧
      (∀ x : ℝ, 0 ≤ gevreyConvPow gevreyScaledBump k x) ∧
      Integrable (gevreyConvPow gevreyScaledBump k) ∧
      (∫ x : ℝ, gevreyConvPow gevreyScaledBump k x = 1) ∧
      tsupport (gevreyConvPow gevreyScaledBump k) ⊆
        Set.Icc (-(k : ℝ) / (2 * (gevreyBoostOrder : ℝ)))
          ((k : ℝ) / (2 * (gevreyBoostOrder : ℝ))) ∧
      (∀ x : ℝ, 𝓕⁻ (fun ξ : ℝ ↦ (gevreyConvPow gevreyScaledBump k ξ : ℂ)) x =
        (𝓕⁻ (fun ξ : ℝ ↦ (gevreyScaledBump ξ : ℂ)) x) ^ k) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hk with h1 | hgt
    · have hk0 : k = 0 := by omega
      subst hk0
      refine ⟨contDiff_gevreyScaledBump, hasCompactSupport_gevreyScaledBump,
        gevreyScaledBump_nonneg, integrable_gevreyScaledBump, integral_gevreyScaledBump,
        ?_, fun x ↦ by simp [gevreyConvPow]⟩
      simpa [gevreyConvPow] using tsupport_gevreyScaledBump_subset
    · have hk1 : 1 ≤ k := by omega
      obtain ⟨hs, hcs, hnn, hint, hint1, hts, hfi⟩ := ih hk1
      rw [gevreyConvPow_succ gevreyScaledBump hk1]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hcs.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hs
          integrable_gevreyScaledBump.locallyIntegrable
      · exact hcs.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hasCompactSupport_gevreyScaledBump
      · intro x
        exact integral_nonneg fun t ↦ mul_nonneg (hnn t) (gevreyScaledBump_nonneg (x - t))
      · exact hint.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
          integrable_gevreyScaledBump
      · rw [integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hint integrable_gevreyScaledBump,
          ContinuousLinearMap.lsmul_apply, smul_eq_mul, hint1, integral_gevreyScaledBump, mul_one]
      · refine (tsupport_convolution_lsmul_subset hts tsupport_gevreyScaledBump_subset).trans ?_
        rintro x ⟨hx1, hx2⟩
        have hm_pos : (0 : ℝ) < (gevreyBoostOrder : ℝ) := by
          exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) two_le_gevreyBoostOrder
        have hadd1 :
            -(k : ℝ) / (2 * (gevreyBoostOrder : ℝ)) + -1 / (2 * (gevreyBoostOrder : ℝ)) =
              -(((k + 1 : ℕ) : ℝ)) / (2 * (gevreyBoostOrder : ℝ)) := by
          push_cast
          ring
        have hadd2 :
            (k : ℝ) / (2 * (gevreyBoostOrder : ℝ)) + 1 / (2 * (gevreyBoostOrder : ℝ)) =
              ((k + 1 : ℕ) : ℝ) / (2 * (gevreyBoostOrder : ℝ)) := by
          push_cast
          ring
        exact ⟨by linarith [hadd1], by linarith [hadd2]⟩
      · intro x
        rw [fourierInv_ofReal_convolution hint integrable_gevreyScaledBump x, hfi x, pow_succ]

private lemma contDiff_gevreyConvPow_boostOrder :
    ContDiff ℝ ∞ (gevreyConvPow gevreyScaledBump gevreyBoostOrder) :=
  (gevreyConvPow_scaledBump_props gevreyBoostOrder (by linarith [two_le_gevreyBoostOrder])).1

private lemma hasCompactSupport_gevreyConvPow_boostOrder :
    HasCompactSupport (gevreyConvPow gevreyScaledBump gevreyBoostOrder) :=
  (gevreyConvPow_scaledBump_props gevreyBoostOrder (by linarith [two_le_gevreyBoostOrder])).2.1

private lemma gevreyConvPow_boostOrder_nonneg (x : ℝ) :
    0 ≤ gevreyConvPow gevreyScaledBump gevreyBoostOrder x :=
  (gevreyConvPow_scaledBump_props gevreyBoostOrder (by linarith [two_le_gevreyBoostOrder])).2.2.1 x

private lemma integrable_gevreyConvPow_boostOrder :
    Integrable (gevreyConvPow gevreyScaledBump gevreyBoostOrder) :=
  (gevreyConvPow_scaledBump_props gevreyBoostOrder (by linarith [two_le_gevreyBoostOrder])).2.2.2.1

private lemma integral_gevreyConvPow_boostOrder :
    ∫ x : ℝ, gevreyConvPow gevreyScaledBump gevreyBoostOrder x = 1 :=
  (gevreyConvPow_scaledBump_props gevreyBoostOrder
    (by linarith [two_le_gevreyBoostOrder])).2.2.2.2.1

private lemma tsupport_gevreyConvPow_boostOrder_subset :
    tsupport (gevreyConvPow gevreyScaledBump gevreyBoostOrder) ⊆ Set.Icc (-1 / 2) (1 / 2) := by
  have hm_pos : (0 : ℝ) < (gevreyBoostOrder : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) two_le_gevreyBoostOrder
  have hsub :=
    (gevreyConvPow_scaledBump_props gevreyBoostOrder
      (by linarith [two_le_gevreyBoostOrder])).2.2.2.2.2.1
  refine hsub.trans fun x hx ↦ ?_
  have h1 : -((gevreyBoostOrder : ℝ) / (2 * (gevreyBoostOrder : ℝ))) = -1 / 2 := by
    field_simp
  have h2 : (gevreyBoostOrder : ℝ) / (2 * (gevreyBoostOrder : ℝ)) = 1 / 2 := by
    field_simp
  rw [neg_div, h1, h2] at hx
  exact hx

private lemma fourierInv_gevreyConvPow_boostOrder (x : ℝ) :
    𝓕⁻ (fun ξ : ℝ ↦ (gevreyConvPow gevreyScaledBump gevreyBoostOrder ξ : ℂ)) x =
      (𝓕⁻ (fun ξ : ℝ ↦ (gevreyScaledBump ξ : ℂ)) x) ^ gevreyBoostOrder :=
  (gevreyConvPow_scaledBump_props gevreyBoostOrder
    (by linarith [two_le_gevreyBoostOrder])).2.2.2.2.2.2 x

/-! ### Section 3: The Gevrey-2 Fourier Frequency Cut-off -/

private noncomputable def freqPlateIndicator : ℝ → ℝ :=
  Set.indicator (Set.Icc (-3 / 2 : ℝ) (3 / 2)) 1

private lemma tsupport_freqPlateIndicator_subset :
    tsupport freqPlateIndicator ⊆ Set.Icc (-3 / 2 : ℝ) (3 / 2) := by
  refine closure_minimal (fun ξ hξ ↦ ?_) isClosed_Icc
  by_contra hnot
  exact hξ (by simp [freqPlateIndicator, hnot])

private lemma integrable_freqPlateIndicator : Integrable freqPlateIndicator :=
  (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (hs := measure_Icc_lt_top.ne))

/-- Frequency-side symbol of the Gevrey-$2$ frequency cut-off, constructed by convolving an
$L^1$-normalized dilated Gevrey-$2$ bump power supported in $[-1/2, 1/2]$ with the indicator
function of $[-3/2, 3/2]$. -/
noncomputable def gevreyFreqCutoffHat (ξ : ℝ) : ℂ :=
  (((gevreyConvPow gevreyScaledBump gevreyBoostOrder) ⋆ freqPlateIndicator) ξ : ℂ)

private lemma gevreyFreqCutoffHat_def (ξ : ℝ) :
    gevreyFreqCutoffHat ξ =
      (((gevreyConvPow gevreyScaledBump gevreyBoostOrder) ⋆ freqPlateIndicator) ξ : ℂ) := rfl

private lemma contDiff_gevreyFreqCutoffHat_real :
    ContDiff ℝ ∞ ((gevreyConvPow gevreyScaledBump gevreyBoostOrder) ⋆ freqPlateIndicator) :=
  hasCompactSupport_gevreyConvPow_boostOrder.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) contDiff_gevreyConvPow_boostOrder
    integrable_freqPlateIndicator.locallyIntegrable

/-- `gevreyFreqCutoffHat` is smooth ($C^\infty$). -/
theorem contDiff_gevreyFreqCutoffHat : ContDiff ℝ ∞ gevreyFreqCutoffHat := by
  have hfun : gevreyFreqCutoffHat =
      fun ξ ↦ Complex.ofRealCLM
        (((gevreyConvPow gevreyScaledBump gevreyBoostOrder) ⋆ freqPlateIndicator) ξ) := by
    ext ξ
    rw [gevreyFreqCutoffHat_def]
    rfl
  rw [hfun]
  exact Complex.ofRealCLM.contDiff.comp contDiff_gevreyFreqCutoffHat_real

private lemma tsupport_gevreyFreqCutoffHat_real_subset :
    tsupport ((gevreyConvPow gevreyScaledBump gevreyBoostOrder) ⋆ freqPlateIndicator) ⊆
      Set.Icc (-2) 2 := by
  refine (tsupport_convolution_lsmul_subset tsupport_gevreyConvPow_boostOrder_subset
    tsupport_freqPlateIndicator_subset).trans ?_
  rintro x ⟨hx1, hx2⟩
  exact ⟨by linarith, by linarith⟩

/-- The topological support of `gevreyFreqCutoffHat` is contained in $[-2, 2]$. -/
theorem tsupport_gevreyFreqCutoffHat_subset :
    tsupport gevreyFreqCutoffHat ⊆ Set.Icc (-2) 2 := by
  refine closure_minimal (fun ξ hξ ↦ ?_) isClosed_Icc
  apply tsupport_gevreyFreqCutoffHat_real_subset
  apply subset_tsupport
  simpa [gevreyFreqCutoffHat_def] using hξ

/-- `gevreyFreqCutoffHat` has compact support. -/
theorem hasCompactSupport_gevreyFreqCutoffHat : HasCompactSupport gevreyFreqCutoffHat :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun _ hξ ↦
    tsupport_gevreyFreqCutoffHat_subset (subset_tsupport _ hξ)

private noncomputable def gevreyFreqCutoffHatSchwartz : 𝓢(ℝ, ℂ) :=
  hasCompactSupport_gevreyFreqCutoffHat.toSchwartzMap contDiff_gevreyFreqCutoffHat

private lemma gevreyFreqCutoffHatSchwartz_apply (ξ : ℝ) :
    gevreyFreqCutoffHatSchwartz ξ = gevreyFreqCutoffHat ξ :=
  HasCompactSupport.toSchwartzMap_toFun _ _ ξ

/-- Concrete smooth subexponentially decaying Fourier frequency cut-off on $\mathbb{R}$,
defined as the inverse Fourier transform of `gevreyFreqCutoffHat`. -/
noncomputable def gevreyFreqCutoff (x : ℝ) : ℂ :=
  𝓕⁻ gevreyFreqCutoffHat x

theorem gevreyFreqCutoff_def (x : ℝ) :
    gevreyFreqCutoff x = 𝓕⁻ gevreyFreqCutoffHat x := by rfl

private lemma gevreyFreqCutoff_eq_schwartz (x : ℝ) :
    gevreyFreqCutoff x = (𝓕⁻ gevreyFreqCutoffHatSchwartz : 𝓢(ℝ, ℂ)) x := by
  rw [gevreyFreqCutoff_def, SchwartzMap.fourierInv_coe]
  have hfun : gevreyFreqCutoffHat = fun ξ : ℝ ↦ (gevreyFreqCutoffHatSchwartz : 𝓢(ℝ, ℂ)) ξ := by
    ext ξ
    exact (gevreyFreqCutoffHatSchwartz_apply ξ).symm
  rw [hfun]

/-- `gevreyFreqCutoff` is smooth ($C^\infty$). -/
theorem contDiff_gevreyFreqCutoff : ContDiff ℝ ∞ gevreyFreqCutoff := by
  have heq : gevreyFreqCutoff = ⇑(𝓕⁻ gevreyFreqCutoffHatSchwartz : 𝓢(ℝ, ℂ)) :=
    funext gevreyFreqCutoff_eq_schwartz
  rw [heq]
  exact (𝓕⁻ gevreyFreqCutoffHatSchwartz : 𝓢(ℝ, ℂ)).smooth ⊤

/-- `gevreyFreqCutoff` is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_gevreyFreqCutoff : Integrable gevreyFreqCutoff := by
  have heq : gevreyFreqCutoff = ⇑(𝓕⁻ gevreyFreqCutoffHatSchwartz : 𝓢(ℝ, ℂ)) :=
    funext gevreyFreqCutoff_eq_schwartz
  rw [heq]
  exact (𝓕⁻ gevreyFreqCutoffHatSchwartz : 𝓢(ℝ, ℂ)).integrable

/-- `deriv gevreyFreqCutoff` is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_deriv_gevreyFreqCutoff : Integrable (deriv gevreyFreqCutoff) := by
  have heq : gevreyFreqCutoff = ⇑(𝓕⁻ gevreyFreqCutoffHatSchwartz : 𝓢(ℝ, ℂ)) :=
    funext gevreyFreqCutoff_eq_schwartz
  rw [heq]
  have hd : deriv ⇑(𝓕⁻ gevreyFreqCutoffHatSchwartz : 𝓢(ℝ, ℂ)) =
      ⇑(SchwartzMap.derivCLM ℝ ℂ (𝓕⁻ gevreyFreqCutoffHatSchwartz : 𝓢(ℝ, ℂ))) := by
    ext x
    rfl
  rw [hd]
  exact (SchwartzMap.derivCLM ℝ ℂ (𝓕⁻ gevreyFreqCutoffHatSchwartz : 𝓢(ℝ, ℂ))).integrable

/-- Fourier inversion recovers the frequency-side symbol:
`𝓕 gevreyFreqCutoff = gevreyFreqCutoffHat`. -/
theorem fourier_gevreyFreqCutoff : 𝓕 gevreyFreqCutoff = gevreyFreqCutoffHat := by
  have heq : gevreyFreqCutoff = ⇑(𝓕⁻ gevreyFreqCutoffHatSchwartz : 𝓢(ℝ, ℂ)) :=
    funext gevreyFreqCutoff_eq_schwartz
  ext ξ
  rw [heq, ← SchwartzMap.fourier_coe, FourierInvPair.fourier_fourierInv_eq,
    gevreyFreqCutoffHatSchwartz_apply]

/-- The frequency-side cut-off symbol `gevreyFreqCutoffHat` is real-valued (`im = 0`). -/
theorem gevreyFreqCutoffHat_im (ξ : ℝ) : (gevreyFreqCutoffHat ξ).im = 0 := by
  rw [gevreyFreqCutoffHat_def, Complex.ofReal_im]

/-- Globally, `0 ≤ (gevreyFreqCutoffHat ξ).re` for every `ξ : ℝ`. -/
theorem gevreyFreqCutoffHat_re_nonneg (ξ : ℝ) : 0 ≤ (gevreyFreqCutoffHat ξ).re := by
  rw [gevreyFreqCutoffHat_def, Complex.ofReal_re]
  refine integral_nonneg fun t ↦ ?_
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  refine mul_nonneg (gevreyConvPow_boostOrder_nonneg t) ?_
  exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) (ξ - t)

/-- Globally, `(gevreyFreqCutoffHat ξ).re ≤ 1` for every `ξ : ℝ`. -/
theorem gevreyFreqCutoffHat_re_le_one (ξ : ℝ) : (gevreyFreqCutoffHat ξ).re ≤ 1 := by
  rw [gevreyFreqCutoffHat_def, Complex.ofReal_re]
  have hpt (t : ℝ) :
      ContinuousLinearMap.lsmul ℝ ℝ (gevreyConvPow gevreyScaledBump gevreyBoostOrder t)
          (freqPlateIndicator (ξ - t)) ≤
        gevreyConvPow gevreyScaledBump gevreyBoostOrder t := by
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hnn := gevreyConvPow_boostOrder_nonneg t
    by_cases h : ξ - t ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2)
    · simp [freqPlateIndicator, h]
    · simp [freqPlateIndicator, h, hnn]
  have hint_at : Integrable (fun t ↦
      ContinuousLinearMap.lsmul ℝ ℝ (gevreyConvPow gevreyScaledBump gevreyBoostOrder t)
        (freqPlateIndicator (ξ - t))) :=
    (hasCompactSupport_gevreyConvPow_boostOrder.convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) contDiff_gevreyConvPow_boostOrder.continuous
      integrable_freqPlateIndicator.locallyIntegrable) ξ
  exact (integral_mono hint_at integrable_gevreyConvPow_boostOrder hpt).trans_eq
    integral_gevreyConvPow_boostOrder

/-- Inside the core frequency band `|ξ| ≤ 1`, `gevreyFreqCutoffHat ξ = 1`. -/
theorem gevreyFreqCutoffHat_eq_one_of_abs_le_one {ξ : ℝ} (hξ : |ξ| ≤ 1) :
    gevreyFreqCutoffHat ξ = 1 := by
  rw [gevreyFreqCutoffHat_def]
  have hreal :
      ((gevreyConvPow gevreyScaledBump gevreyBoostOrder) ⋆ freqPlateIndicator) ξ = 1 := by
    rw [convolution_def]
    have hpt (t : ℝ) :
        ContinuousLinearMap.lsmul ℝ ℝ (gevreyConvPow gevreyScaledBump gevreyBoostOrder t)
            (freqPlateIndicator (ξ - t)) =
          gevreyConvPow gevreyScaledBump gevreyBoostOrder t := by
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      by_cases ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
      · have hmem : ξ - t ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2) := by
          have hξ' := abs_le.mp hξ
          exact ⟨by linarith [hξ'.1, ht.2], by linarith [hξ'.2, ht.1]⟩
        simp [freqPlateIndicator, Set.indicator_of_mem hmem]
      · have ht0 : gevreyConvPow gevreyScaledBump gevreyBoostOrder t = 0 := by
          by_contra hne
          exact ht (tsupport_gevreyConvPow_boostOrder_subset (subset_tsupport _ hne))
        rw [ht0, zero_mul]
    simp_rw [hpt]
    exact integral_gevreyConvPow_boostOrder
  rw [hreal, Complex.ofReal_one]

/-- Outside the transition band `2 < |ξ|`, `gevreyFreqCutoffHat ξ = 0`. -/
theorem gevreyFreqCutoffHat_eq_zero_of_two_lt_abs {ξ : ℝ} (hξ : 2 < |ξ|) :
    gevreyFreqCutoffHat ξ = 0 := by
  by_contra hne
  have hmem := tsupport_gevreyFreqCutoffHat_subset (subset_tsupport _ hne)
  have habs : |ξ| ≤ 2 := abs_le.mpr hmem
  linarith

/-- Globally, `‖gevreyFreqCutoffHat ξ - 1‖ ≤ 1` for every `ξ : ℝ`. -/
theorem norm_gevreyFreqCutoffHat_sub_one_le (ξ : ℝ) :
    ‖gevreyFreqCutoffHat ξ - 1‖ ≤ 1 := by
  have hsub : gevreyFreqCutoffHat ξ - 1 = (((gevreyFreqCutoffHat ξ).re - 1 : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [gevreyFreqCutoffHat_im ξ])
  rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [gevreyFreqCutoffHat_re_nonneg ξ],
    by linarith [gevreyFreqCutoffHat_re_le_one ξ]⟩

/-- Inside the core frequency band `|ξ| ≤ 1`, `𝓕 gevreyFreqCutoff ξ = 1`. -/
theorem fourier_gevreyFreqCutoff_eq_one_of_abs_le_one {ξ : ℝ} (hξ : |ξ| ≤ 1) :
    𝓕 gevreyFreqCutoff ξ = 1 := by
  rw [fourier_gevreyFreqCutoff]
  exact gevreyFreqCutoffHat_eq_one_of_abs_le_one hξ

/-- Outside the transition band `2 < |ξ|`, `𝓕 gevreyFreqCutoff ξ = 0`. -/
theorem fourier_gevreyFreqCutoff_eq_zero_of_two_lt_abs {ξ : ℝ} (hξ : 2 < |ξ|) :
    𝓕 gevreyFreqCutoff ξ = 0 := by
  rw [fourier_gevreyFreqCutoff]
  exact gevreyFreqCutoffHat_eq_zero_of_two_lt_abs hξ

/-- Globally, `‖𝓕 gevreyFreqCutoff ξ - 1‖ ≤ 1` for every `ξ : ℝ`. -/
theorem norm_fourier_gevreyFreqCutoff_sub_one_le (ξ : ℝ) :
    ‖𝓕 gevreyFreqCutoff ξ - 1‖ ≤ 1 := by
  rw [fourier_gevreyFreqCutoff]
  exact norm_gevreyFreqCutoffHat_sub_one_le ξ

/-! ### Section 4: Subexponential Spatial and Derivative Decay of `gevreyFreqCutoff` -/

private lemma gevreyFreqCutoff_factor (x : ℝ) :
    gevreyFreqCutoff x =
      (𝓕⁻ (fun ξ : ℝ ↦ (gevreyScaledBump ξ : ℂ)) x) ^ gevreyBoostOrder *
        𝓕⁻ (fun ξ : ℝ ↦ (freqPlateIndicator ξ : ℂ)) x := by
  have hfun : gevreyFreqCutoffHat = fun ξ : ℝ ↦
      (((gevreyConvPow gevreyScaledBump gevreyBoostOrder) ⋆ freqPlateIndicator) ξ : ℂ) := by
    ext ξ
    rw [gevreyFreqCutoffHat_def]
  rw [gevreyFreqCutoff_def, hfun, fourierInv_ofReal_convolution integrable_gevreyConvPow_boostOrder
    integrable_freqPlateIndicator x, fourierInv_gevreyConvPow_boostOrder x]

private lemma norm_fourierInv_scaledBump_eq (x : ℝ) :
    ‖𝓕⁻ (fun ξ : ℝ ↦ (gevreyScaledBump ξ : ℂ)) x‖ =
      ‖𝓕⁻ (fun ξ : ℝ ↦ (gevreyUnitBump ξ : ℂ)) (x / (gevreyBoostOrder : ℝ))‖ := by
  have hm_pos : (0 : ℝ) < (gevreyBoostOrder : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) two_le_gevreyBoostOrder
  have hfun : (fun ξ : ℝ ↦ (gevreyScaledBump ξ : ℂ)) =
      fun ξ : ℝ ↦ (gevreyBoostOrder : ℂ) • (gevreyUnitBump ((gevreyBoostOrder : ℝ) • ξ) : ℂ) := by
    ext ξ
    simp [gevreyScaledBump_def, smul_eq_mul]
  rw [hfun]
  have hfourier_smul :
      𝓕⁻ (fun ξ : ℝ ↦ (gevreyBoostOrder : ℂ) •
          (gevreyUnitBump ((gevreyBoostOrder : ℝ) • ξ) : ℂ)) x =
        (gevreyBoostOrder : ℂ) •
          𝓕⁻ (fun ξ : ℝ ↦ (gevreyUnitBump ((gevreyBoostOrder : ℝ) • ξ) : ℂ)) x := by
    simp_rw [Real.fourierInv_eq, smul_comm _ (gevreyBoostOrder : ℂ), integral_smul]
  rw [hfourier_smul, TauCeti.fourierInv_comp_smul
    (fun ξ : ℝ ↦ (gevreyUnitBump ξ : ℂ)) (gevreyBoostOrder : ℝ) x]
  rw [Module.finrank_self, pow_one, norm_smul, norm_smul, Complex.norm_natCast, Real.norm_eq_abs,
    abs_inv, abs_of_pos hm_pos]
  simp only [abs_of_pos hm_pos]
  rw [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul, smul_eq_mul, inv_mul_eq_div]

private lemma norm_fourierInv_scaledBump_le_exp (x : ℝ) :
    ‖𝓕⁻ (fun ξ : ℝ ↦ (gevreyScaledBump ξ : ℂ)) x‖ ≤
      gevreyDecayConst *
        Real.exp (-(gevreyDecayRate / Real.sqrt (gevreyBoostOrder : ℝ)) * Real.sqrt |x|) := by
  have hm_pos : (0 : ℝ) < (gevreyBoostOrder : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) two_le_gevreyBoostOrder
  rw [norm_fourierInv_scaledBump_eq x]
  refine (norm_fourierInv_gevreyUnitBump_le (x / (gevreyBoostOrder : ℝ))).trans_eq ?_
  rw [abs_div, abs_of_pos hm_pos, Real.sqrt_div (abs_nonneg x)]
  ring_nf

private lemma norm_fourierInv_scaledBump_pow_boostOrder_le (x : ℝ) :
    ‖(𝓕⁻ (fun ξ : ℝ ↦ (gevreyScaledBump ξ : ℂ)) x) ^ gevreyBoostOrder‖ ≤
      gevreyDecayConst ^ gevreyBoostOrder * Real.exp (-Real.sqrt |x|) := by
  have hm_ge : 2 ≤ gevreyBoostOrder := two_le_gevreyBoostOrder
  have hc_pos : 0 < gevreyDecayConst := gevreyDecayConst_pos
  have hexp_pow :
      (gevreyDecayConst *
          Real.exp (-(gevreyDecayRate / Real.sqrt (gevreyBoostOrder : ℝ)) * Real.sqrt |x|)) ^
          gevreyBoostOrder ≤
        gevreyDecayConst ^ gevreyBoostOrder * Real.exp (-Real.sqrt |x|) := by
    rw [mul_pow, ← exp_natCast_mul]
    gcongr
    have hmul :
        1 ≤ (gevreyBoostOrder : ℝ) * (gevreyDecayRate / Real.sqrt (gevreyBoostOrder : ℝ)) := by
      have hm_pos : (0 : ℝ) < (gevreyBoostOrder : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) hm_ge
      have hsqrt_pos : 0 < Real.sqrt (gevreyBoostOrder : ℝ) := Real.sqrt_pos.mpr hm_pos
      have hsq : Real.sqrt (gevreyBoostOrder : ℝ) ^ 2 = (gevreyBoostOrder : ℝ) :=
        Real.sq_sqrt hm_pos.le
      calc
        (1 : ℝ) ≤ 2 := by norm_num
        _ ≤ gevreyDecayRate * Real.sqrt (gevreyBoostOrder : ℝ) :=
            two_le_decayRate_mul_sqrt_boostOrder
        _ = gevreyDecayRate * (Real.sqrt (gevreyBoostOrder : ℝ) ^ 2 /
              Real.sqrt (gevreyBoostOrder : ℝ)) := by
            rw [sq, mul_div_cancel_right₀ _ hsqrt_pos.ne']
        _ = (gevreyBoostOrder : ℝ) * (gevreyDecayRate / Real.sqrt (gevreyBoostOrder : ℝ)) := by
            rw [hsq]
            ring
    have hneg :
        (gevreyBoostOrder : ℝ) *
            (-(gevreyDecayRate / Real.sqrt (gevreyBoostOrder : ℝ)) * Real.sqrt |x|) ≤
          -Real.sqrt |x| := by
      nlinarith [Real.sqrt_nonneg |x|]
    exact hneg
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_fourierInv_scaledBump_le_exp x) _).trans hexp_pow

private lemma norm_fourierInv_scaledBump_pow_boostOrder_sub_one_le (x : ℝ) :
    ‖(𝓕⁻ (fun ξ : ℝ ↦ (gevreyScaledBump ξ : ℂ)) x) ^ (gevreyBoostOrder - 1)‖ ≤
      gevreyDecayConst ^ (gevreyBoostOrder - 1) * Real.exp (-Real.sqrt |x|) := by
  have hm_ge : 2 ≤ gevreyBoostOrder := two_le_gevreyBoostOrder
  have hc_pos : 0 < gevreyDecayConst := gevreyDecayConst_pos
  have hm_sub_cast : ((gevreyBoostOrder - 1 : ℕ) : ℝ) = (gevreyBoostOrder : ℝ) - 1 := by
    have h1 : 1 ≤ gevreyBoostOrder := le_trans (by norm_num) hm_ge
    rw [Nat.cast_sub h1, Nat.cast_one]
  have hexp_pow :
      (gevreyDecayConst *
          Real.exp (-(gevreyDecayRate / Real.sqrt (gevreyBoostOrder : ℝ)) * Real.sqrt |x|)) ^
          (gevreyBoostOrder - 1) ≤
        gevreyDecayConst ^ (gevreyBoostOrder - 1) * Real.exp (-Real.sqrt |x|) := by
    rw [mul_pow, ← exp_natCast_mul, hm_sub_cast]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have h1 := one_le_boostOrder_sub_one_mul_decayRate_div_sqrt
    have hrewrite :
        ((gevreyBoostOrder : ℝ) - 1) *
            (-(gevreyDecayRate / Real.sqrt (gevreyBoostOrder : ℝ)) * Real.sqrt |x|) =
          -((((gevreyBoostOrder : ℝ) - 1) * gevreyDecayRate /
            Real.sqrt (gevreyBoostOrder : ℝ)) * Real.sqrt |x|) := by ring
    rw [hrewrite]
    nlinarith [Real.sqrt_nonneg |x|]
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_fourierInv_scaledBump_le_exp x) _).trans hexp_pow

private lemma hasDerivAt_fourierInv_scaledBump (x : ℝ) :
    HasDerivAt (𝓕⁻ (fun ξ : ℝ ↦ (gevreyScaledBump ξ : ℂ)))
      (𝓕⁻ (fun ξ : ℝ ↦ (2 * π * Complex.I * ξ) • (gevreyScaledBump ξ : ℂ)) x) x := by
  have hf : Integrable (fun ξ : ℝ ↦ (gevreyScaledBump ξ : ℂ)) :=
    Complex.ofRealCLM.integrable_comp integrable_gevreyScaledBump
  have hxf : Integrable (fun ξ : ℝ ↦ ξ • (gevreyScaledBump ξ : ℂ)) := by
    have hcont : Continuous (fun ξ : ℝ ↦ ξ • (gevreyScaledBump ξ : ℂ)) :=
      continuous_id.smul (Complex.continuous_ofReal.comp contDiff_gevreyScaledBump.continuous)
    have hsupp : HasCompactSupport (fun ξ : ℝ ↦ ξ • (gevreyScaledBump ξ : ℂ)) :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun ξ hξ ↦ by
        apply tsupport_gevreyScaledBump_subset
        apply subset_tsupport
        intro h0
        apply hξ
        simp [h0]
    exact hcont.integrable_of_hasCompactSupport hsupp
  exact hasDerivAt_fourierInv hf hxf x

private lemma norm_deriv_fourierInv_scaledBump_le (x : ℝ) :
    ‖deriv (𝓕⁻ (fun ξ : ℝ ↦ (gevreyScaledBump ξ : ℂ))) x‖ ≤
      π / (gevreyBoostOrder : ℝ) := by
  have hm_pos : (0 : ℝ) < (gevreyBoostOrder : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) two_le_gevreyBoostOrder
  rw [(hasDerivAt_fourierInv_scaledBump x).deriv, Real.fourierInv_eq_fourier_neg]
  refine (Real.norm_fourier_le_integral_norm _ (-x)).trans ?_
  have hpt (ξ : ℝ) :
      ‖(2 * π * Complex.I * ξ) • (gevreyScaledBump ξ : ℂ)‖ ≤
        (π / (gevreyBoostOrder : ℝ)) * gevreyScaledBump ξ := by
    by_cases hξ : ξ ∈ Set.Icc (-1 / (2 * (gevreyBoostOrder : ℝ)))
        (1 / (2 * (gevreyBoostOrder : ℝ)))
    · have habs : |ξ| ≤ 1 / (2 * (gevreyBoostOrder : ℝ)) := by
        rw [abs_le]
        exact ⟨by linarith [hξ.1, neg_div (2 * (gevreyBoostOrder : ℝ)) 1],
          by linarith [hξ.2]⟩
      rw [smul_eq_mul, norm_mul, Complex.norm_mul, Complex.norm_mul, Complex.norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (gevreyScaledBump_nonneg ξ),
        abs_of_pos Real.pi_pos]
      calc
        2 * π * |ξ| * gevreyScaledBump ξ
          ≤ 2 * π * (1 / (2 * (gevreyBoostOrder : ℝ))) * gevreyScaledBump ξ := by
            gcongr
            exact gevreyScaledBump_nonneg ξ
        _ = (π / (gevreyBoostOrder : ℝ)) * gevreyScaledBump ξ := by field_simp
    · have hzero : gevreyScaledBump ξ = 0 := by
        by_contra hne
        exact hξ (tsupport_gevreyScaledBump_subset (subset_tsupport _ hne))
      simp [hzero]
  have hint_lhs :
      Integrable (fun ξ : ℝ ↦ ‖(2 * π * Complex.I * ξ) • (gevreyScaledBump ξ : ℂ)‖) := by
    have hcont : Continuous (fun ξ : ℝ ↦ (2 * π * Complex.I * ξ) • (gevreyScaledBump ξ : ℂ)) :=
      (continuous_const.mul Complex.continuous_ofReal).smul
        (Complex.continuous_ofReal.comp contDiff_gevreyScaledBump.continuous)
    have hsupp :
        HasCompactSupport (fun ξ : ℝ ↦ (2 * π * Complex.I * ξ) • (gevreyScaledBump ξ : ℂ)) :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun ξ hξ ↦ by
        apply tsupport_gevreyScaledBump_subset
        apply subset_tsupport
        intro h0
        apply hξ
        simp [h0]
    exact (hcont.integrable_of_hasCompactSupport hsupp).norm
  refine (integral_mono hint_lhs (integrable_gevreyScaledBump.const_mul _) hpt).trans_eq ?_
  rw [integral_const_mul, integral_gevreyScaledBump, mul_one]

private lemma norm_fourierInv_freqPlateIndicator_le (x : ℝ) :
    ‖𝓕⁻ (fun ξ : ℝ ↦ (freqPlateIndicator ξ : ℂ)) x‖ ≤ 3 := by
  rw [Real.fourierInv_eq_fourier_neg]
  refine (Real.norm_fourier_le_integral_norm _ (-x)).trans ?_
  have hpt (ξ : ℝ) :
      ‖(freqPlateIndicator ξ : ℂ)‖ =
        (Set.Icc (-3 / 2 : ℝ) (3 / 2)).indicator (fun _ ↦ (1 : ℝ)) ξ := by
    by_cases h : ξ ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2)
    · simp [freqPlateIndicator, h]
    · simp [freqPlateIndicator, h]
  simp_rw [hpt]
  rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, Real.volume_real_Icc_of_le
    (by norm_num)]
  norm_num

private lemma hasDerivAt_fourierInv_freqPlateIndicator (x : ℝ) :
    HasDerivAt (𝓕⁻ (fun ξ : ℝ ↦ (freqPlateIndicator ξ : ℂ)))
      (𝓕⁻ (fun ξ : ℝ ↦ (2 * π * Complex.I * ξ) • (freqPlateIndicator ξ : ℂ)) x) x := by
  have hf : Integrable (fun ξ : ℝ ↦ (freqPlateIndicator ξ : ℂ)) :=
    Complex.ofRealCLM.integrable_comp integrable_freqPlateIndicator
  have hxf : Integrable (fun ξ : ℝ ↦ ξ • (freqPlateIndicator ξ : ℂ)) := by
    have heq : (fun ξ : ℝ ↦ ξ • (freqPlateIndicator ξ : ℂ)) =
        (Set.Icc (-3 / 2 : ℝ) (3 / 2)).indicator (fun ξ : ℝ ↦ (ξ : ℂ)) := by
      ext ξ
      by_cases h : ξ ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2) <;> simp [freqPlateIndicator, h]
    rw [heq]
    exact (integrable_indicator_iff measurableSet_Icc).mpr
      (Complex.continuous_ofReal.continuousOn.integrableOn_Icc)
  exact hasDerivAt_fourierInv hf hxf x

private lemma norm_deriv_fourierInv_freqPlateIndicator_le (x : ℝ) :
    ‖deriv (𝓕⁻ (fun ξ : ℝ ↦ (freqPlateIndicator ξ : ℂ))) x‖ ≤ 9 * π := by
  rw [(hasDerivAt_fourierInv_freqPlateIndicator x).deriv, Real.fourierInv_eq_fourier_neg]
  refine (Real.norm_fourier_le_integral_norm _ (-x)).trans ?_
  have hpt (ξ : ℝ) :
      ‖(2 * π * Complex.I * ξ) • (freqPlateIndicator ξ : ℂ)‖ ≤
        (Set.Icc (-3 / 2 : ℝ) (3 / 2)).indicator (fun _ ↦ 3 * π) ξ := by
    by_cases h : ξ ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2)
    · have habs : |ξ| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [Set.indicator_of_mem h]
      simp only [freqPlateIndicator, Set.indicator_of_mem h, Pi.one_apply, Complex.ofReal_one,
        smul_eq_mul, mul_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_pos]
    · simp [freqPlateIndicator, h]
  have hint_lhs :
      Integrable (fun ξ : ℝ ↦ ‖(2 * π * Complex.I * ξ) • (freqPlateIndicator ξ : ℂ)‖) := by
    have heq : (fun ξ : ℝ ↦ ‖(2 * π * Complex.I * ξ) • (freqPlateIndicator ξ : ℂ)‖) =
        fun ξ : ℝ ↦
          ‖(Set.Icc (-3 / 2 : ℝ) (3 / 2)).indicator (fun ξ : ℝ ↦ 2 * π * Complex.I * ξ) ξ‖ := by
      ext ξ
      by_cases h : ξ ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2) <;> simp [freqPlateIndicator, h]
    rw [heq]
    exact ((integrable_indicator_iff measurableSet_Icc).mpr
      ((continuous_const.mul Complex.continuous_ofReal).continuousOn.integrableOn_Icc)).norm
  have hdom : Integrable ((Set.Icc (-3 / 2 : ℝ) (3 / 2)).indicator (fun _ ↦ 3 * π)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
  refine (integral_mono hint_lhs hdom hpt).trans_eq ?_
  rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, Real.volume_real_Icc_of_le
    (by norm_num)]
  ring

/-- Subexponential spatial and derivative decay of `gevreyFreqCutoff`: there exists `C > 0`
such that `‖gevreyFreqCutoff x‖ ≤ C * Real.exp (-Real.sqrt |x|)` and
`‖deriv gevreyFreqCutoff x‖ ≤ C * Real.exp (-Real.sqrt |x|)` for every `x : ℝ`. -/
theorem exists_norm_and_deriv_gevreyFreqCutoff_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ,
      ‖gevreyFreqCutoff x‖ ≤ C * Real.exp (-Real.sqrt |x|) ∧
      ‖deriv gevreyFreqCutoff x‖ ≤ C * Real.exp (-Real.sqrt |x|) := by
  let C₁ : ℝ := gevreyDecayConst
  have hC₁ : 0 < C₁ := gevreyDecayConst_pos
  let m : ℕ := gevreyBoostOrder
  have hm2 : 2 ≤ m := two_le_gevreyBoostOrder
  let C : ℝ := max (3 * C₁ ^ m) (3 * π * C₁ ^ (m - 1) + 9 * π * C₁ ^ m)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun x ↦ ⟨?_, ?_⟩⟩
  · rw [gevreyFreqCutoff_factor, norm_mul]
    calc
      ‖(𝓕⁻ (fun ξ : ℝ ↦ (gevreyScaledBump ξ : ℂ)) x) ^ m‖ *
          ‖𝓕⁻ (fun ξ : ℝ ↦ (freqPlateIndicator ξ : ℂ)) x‖
        ≤ (C₁ ^ m * Real.exp (-Real.sqrt |x|)) * 3 :=
          mul_le_mul (norm_fourierInv_scaledBump_pow_boostOrder_le x)
            (norm_fourierInv_freqPlateIndicator_le x) (norm_nonneg _) (by positivity)
      _ = (3 * C₁ ^ m) * Real.exp (-Real.sqrt |x|) := by ring
      _ ≤ C * Real.exp (-Real.sqrt |x|) := by
          gcongr
          exact le_max_left _ _
  · let W_hat : ℝ → ℂ := 𝓕⁻ (fun ξ : ℝ ↦ (gevreyScaledBump ξ : ℂ))
    let K_hat : ℝ → ℂ := 𝓕⁻ (fun ξ : ℝ ↦ (freqPlateIndicator ξ : ℂ))
    have hfun : gevreyFreqCutoff = fun t : ℝ ↦ (W_hat t) ^ m * K_hat t :=
      funext gevreyFreqCutoff_factor
    have hW_has : HasDerivAt W_hat
        (𝓕⁻ (fun ξ : ℝ ↦ (2 * π * Complex.I * ξ) • (gevreyScaledBump ξ : ℂ)) x) x :=
      hasDerivAt_fourierInv_scaledBump x
    have hK_has : HasDerivAt K_hat
        (𝓕⁻ (fun ξ : ℝ ↦ (2 * π * Complex.I * ξ) • (freqPlateIndicator ξ : ℂ)) x) x :=
      hasDerivAt_fourierInv_freqPlateIndicator x
    have hW_deriv : HasDerivAt W_hat (deriv W_hat x) x := by
      simpa [hW_has.deriv] using hW_has
    have hK_deriv : HasDerivAt K_hat (deriv K_hat x) x := by
      simpa [hK_has.deriv] using hK_has
    have hpow_deriv : HasDerivAt (fun t : ℝ ↦ (W_hat t) ^ m)
        (((m : ℂ) * (W_hat x) ^ (m - 1)) * deriv W_hat x) x :=
      hW_deriv.pow m
    have hprod_deriv : HasDerivAt gevreyFreqCutoff
        ((((m : ℂ) * (W_hat x) ^ (m - 1)) * deriv W_hat x) * K_hat x +
          (W_hat x) ^ m * deriv K_hat x) x := by
      rw [hfun]
      exact hpow_deriv.mul hK_deriv
    rw [hprod_deriv.deriv]
    have hterm1 :
        ‖((m : ℂ) * (W_hat x) ^ (m - 1)) * deriv W_hat x * K_hat x‖ ≤
          3 * π * C₁ ^ (m - 1) * Real.exp (-Real.sqrt |x|) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) hm2
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast]
      calc
        (m : ℝ) * ‖(W_hat x) ^ (m - 1)‖ * ‖deriv W_hat x‖ * ‖K_hat x‖
          ≤ (m : ℝ) * (C₁ ^ (m - 1) * Real.exp (-Real.sqrt |x|)) * (π / (m : ℝ)) * 3 := by
            gcongr
            · exact norm_fourierInv_scaledBump_pow_boostOrder_sub_one_le x
            · exact norm_deriv_fourierInv_scaledBump_le x
            · exact norm_fourierInv_freqPlateIndicator_le x
        _ = 3 * π * C₁ ^ (m - 1) * Real.exp (-Real.sqrt |x|) := by field_simp
    have hterm2 :
        ‖(W_hat x) ^ m * deriv K_hat x‖ ≤ 9 * π * C₁ ^ m * Real.exp (-Real.sqrt |x|) := by
      rw [norm_mul]
      calc
        ‖(W_hat x) ^ m‖ * ‖deriv K_hat x‖
          ≤ (C₁ ^ m * Real.exp (-Real.sqrt |x|)) * (9 * π) :=
            mul_le_mul (norm_fourierInv_scaledBump_pow_boostOrder_le x)
              (norm_deriv_fourierInv_freqPlateIndicator_le x) (norm_nonneg _) (by positivity)
        _ = 9 * π * C₁ ^ m * Real.exp (-Real.sqrt |x|) := by ring
    calc
      ‖((m : ℂ) * (W_hat x) ^ (m - 1)) * deriv W_hat x * K_hat x +
          (W_hat x) ^ m * deriv K_hat x‖
        ≤ ‖((m : ℂ) * (W_hat x) ^ (m - 1)) * deriv W_hat x * K_hat x‖ +
            ‖(W_hat x) ^ m * deriv K_hat x‖ := norm_add_le _ _
      _ ≤ 3 * π * C₁ ^ (m - 1) * Real.exp (-Real.sqrt |x|) +
            9 * π * C₁ ^ m * Real.exp (-Real.sqrt |x|) := add_le_add hterm1 hterm2
      _ = (3 * π * C₁ ^ (m - 1) + 9 * π * C₁ ^ m) * Real.exp (-Real.sqrt |x|) := by ring
      _ ≤ C * Real.exp (-Real.sqrt |x|) := by
          gcongr
          exact le_max_right _ _

/-! ### Section 5: Frequency Cut-off Specification Predicate and Witnesses -/

/-- Specification predicate `IsFreqCutoff ψ C` characterizing a smooth subexponentially
decaying Fourier frequency cut-off on `ℝ`:
1. `ψ` is $C^\infty$ and `0 < C`;
2. `‖ψ x‖ ≤ C * exp (-√|x|)` and `‖deriv ψ x‖ ≤ C * exp (-√|x|)` for all `x : ℝ`;
3. `𝓕 ψ ξ = 0` for `2 < |ξ|`;
4. `𝓕 ψ ξ = 1` for `|ξ| ≤ 1`;
5. `‖𝓕 ψ ξ - 1‖ ≤ 1` for all `ξ : ℝ`. -/
def IsFreqCutoff (ψ : ℝ → ℂ) (C : ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ 0 < C ∧
    (∀ x : ℝ, ‖ψ x‖ ≤ C * Real.exp (-Real.sqrt |x|) ∧
      ‖deriv ψ x‖ ≤ C * Real.exp (-Real.sqrt |x|)) ∧
    (∀ ξ : ℝ, 2 < |ξ| → 𝓕 ψ ξ = 0) ∧
    (∀ ξ : ℝ, |ξ| ≤ 1 → 𝓕 ψ ξ = 1) ∧
    (∀ ξ : ℝ, ‖𝓕 ψ ξ - 1‖ ≤ 1)

theorem isFreqCutoff_def (ψ : ℝ → ℂ) (C : ℝ) :
    IsFreqCutoff ψ C =
      (ContDiff ℝ ∞ ψ ∧ 0 < C ∧
        (∀ x : ℝ, ‖ψ x‖ ≤ C * Real.exp (-Real.sqrt |x|) ∧
          ‖deriv ψ x‖ ≤ C * Real.exp (-Real.sqrt |x|)) ∧
        (∀ ξ : ℝ, 2 < |ξ| → 𝓕 ψ ξ = 0) ∧
        (∀ ξ : ℝ, |ξ| ≤ 1 → 𝓕 ψ ξ = 1) ∧
        (∀ ξ : ℝ, ‖𝓕 ψ ξ - 1‖ ≤ 1)) := by rfl

@[simp, grind =]
theorem isFreqCutoff_iff {ψ : ℝ → ℂ} {C : ℝ} :
    IsFreqCutoff ψ C ↔
      ContDiff ℝ ∞ ψ ∧ 0 < C ∧
        (∀ x : ℝ, ‖ψ x‖ ≤ C * Real.exp (-Real.sqrt |x|) ∧
          ‖deriv ψ x‖ ≤ C * Real.exp (-Real.sqrt |x|)) ∧
        (∀ ξ : ℝ, 2 < |ξ| → 𝓕 ψ ξ = 0) ∧
        (∀ ξ : ℝ, |ξ| ≤ 1 → 𝓕 ψ ξ = 1) ∧
        (∀ ξ : ℝ, ‖𝓕 ψ ξ - 1‖ ≤ 1) := by exact Iff.rfl

/-- Smoothness (`C^∞`) of a frequency cut-off satisfying `IsFreqCutoff`. -/
theorem IsFreqCutoff.contDiff {ψ : ℝ → ℂ} {C : ℝ} (hψ : IsFreqCutoff ψ C) :
    ContDiff ℝ ∞ ψ :=
  (isFreqCutoff_iff.mp hψ).1

/-- Positivity of the decay constant `C` in `IsFreqCutoff`. -/
theorem IsFreqCutoff.pos {ψ : ℝ → ℂ} {C : ℝ} (hψ : IsFreqCutoff ψ C) :
    0 < C :=
  (isFreqCutoff_iff.mp hψ).2.1

/-- Subexponential spatial decay `‖ψ x‖ ≤ C * exp (-√|x|)` for `IsFreqCutoff`. -/
theorem IsFreqCutoff.norm_le {ψ : ℝ → ℂ} {C : ℝ} (hψ : IsFreqCutoff ψ C) (x : ℝ) :
    ‖ψ x‖ ≤ C * Real.exp (-Real.sqrt |x|) :=
  ((isFreqCutoff_iff.mp hψ).2.2.1 x).1

/-- Subexponential derivative decay `‖deriv ψ x‖ ≤ C * exp (-√|x|)` for `IsFreqCutoff`. -/
theorem IsFreqCutoff.norm_deriv_le {ψ : ℝ → ℂ} {C : ℝ} (hψ : IsFreqCutoff ψ C) (x : ℝ) :
    ‖deriv ψ x‖ ≤ C * Real.exp (-Real.sqrt |x|) :=
  ((isFreqCutoff_iff.mp hψ).2.2.1 x).2

/-- Vanishing of `𝓕 ψ` outside `[-2, 2]` for `IsFreqCutoff`. -/
theorem IsFreqCutoff.fourier_eq_zero {ψ : ℝ → ℂ} {C : ℝ} (hψ : IsFreqCutoff ψ C)
    {ξ : ℝ} (hξ : 2 < |ξ|) : 𝓕 ψ ξ = 0 :=
  (isFreqCutoff_iff.mp hψ).2.2.2.1 ξ hξ

/-- Core frequency plateau `𝓕 ψ ξ = 1` on `[-1, 1]` for `IsFreqCutoff`. -/
theorem IsFreqCutoff.fourier_eq_one {ψ : ℝ → ℂ} {C : ℝ} (hψ : IsFreqCutoff ψ C)
    {ξ : ℝ} (hξ : |ξ| ≤ 1) : 𝓕 ψ ξ = 1 :=
  (isFreqCutoff_iff.mp hψ).2.2.2.2.1 ξ hξ

/-- Global Fourier deviation bound `‖𝓕 ψ ξ - 1‖ ≤ 1` for `IsFreqCutoff`. -/
theorem IsFreqCutoff.norm_fourier_sub_one_le {ψ : ℝ → ℂ} {C : ℝ} (hψ : IsFreqCutoff ψ C)
    (ξ : ℝ) : ‖𝓕 ψ ξ - 1‖ ≤ 1 :=
  (isFreqCutoff_iff.mp hψ).2.2.2.2.2 ξ

/-- Positive witness: `gevreyFreqCutoff` satisfies `IsFreqCutoff` for a positive constant `C`. -/
theorem exists_isFreqCutoff_gevreyFreqCutoff :
    ∃ C : ℝ, IsFreqCutoff gevreyFreqCutoff C := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_and_deriv_gevreyFreqCutoff_le
  exact ⟨C, contDiff_gevreyFreqCutoff, hC_pos, hC,
    fun _ hξ ↦ fourier_gevreyFreqCutoff_eq_zero_of_two_lt_abs hξ,
    fun _ hξ ↦ fourier_gevreyFreqCutoff_eq_one_of_abs_le_one hξ,
    norm_fourier_gevreyFreqCutoff_sub_one_le⟩

/-- Negative witness: the zero function does not satisfy `IsFreqCutoff` for any `C : ℝ`, because
`𝓕 0 0 = 0 ≠ 1`. -/
theorem not_isFreqCutoff_zero (C : ℝ) : ¬ IsFreqCutoff (fun _ : ℝ ↦ (0 : ℂ)) C := by
  intro h
  have h1 := h.fourier_eq_one (ξ := 0) (by simp)
  have h0 : 𝓕 (fun _ : ℝ ↦ (0 : ℂ)) 0 = 0 := by
    simp [Real.fourier_eq]
  rw [h0] at h1
  norm_num at h1

end Gevrey
