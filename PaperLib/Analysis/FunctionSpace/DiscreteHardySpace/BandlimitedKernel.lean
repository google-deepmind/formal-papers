/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Analysis.FunctionSpace.DiscreteHardySpace.AtomUniformBound

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import PaperLib.Analysis.FunctionSpace.DiscreteHardySpace.VandermondeKernel

/-!
# Bandlimited Schwartz Kernels and Shannon Reproducing Formula on `ℝ^n`

Constructs smooth compactly supported frequency cutoffs `θ₁, η₁ : 𝓢(ℝ, ℂ)` supported in
`[-3/8, 3/8]` and `[-7/16, 7/16]` respectively (`θ₁ ≡ 1` on `[-1/4, 1/4]`, `η₁ ≡ 1` on
`[-3/8, 3/8]`), their inverse Fourier transforms `θ̌₁, η̌₁ : 𝓢(ℝ, ℂ)`, and the `n`-dimensional
tensor-product kernels `thetaCheck n` and `etaCheck n` on `ℝ^n`.

Proves under standard Lean axioms:
1. Rapid polynomial decay of arbitrary order `M` for `thetaCheck n` and `etaCheck n`.
2. Unit integral and vanishing of all positive-order continuous moments for `thetaCheck n` and
   `etaCheck n`.
3. Unit lattice sum and vanishing of all positive-order discrete lattice moments for `thetaCheck n`.
4. The `n`-dimensional Shannon reproducing formula
   `g(x) = ∑' m : ℤ^n, g(m) * etaCheck n (x - m)` for every continuous `L¹` function `g` whose
   Fourier transform is integrable and supported in `[-3/8, 3/8]^n`, instantiated for `thetaCheck n`
   and `P_t * thetaCheck n`.
-/

open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace FourierTransform
  SchwartzMap LineDeriv Real
open MeasureTheory Metric Set Filter

namespace PaperLib

/-! ### 1. 1D Smooth Frequency Cutoffs and Their Inverse Fourier Transforms -/

section OneDimKernels

/-- 1D smooth bump function equal to `1` on `[-1/4, 1/4]` and vanishing outside `(-3/8, 3/8)`. -/
private noncomputable def thetaBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 3 / 8
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- 1D smooth bump function equal to `1` on `[-3/8, 3/8]` and vanishing outside `(-7/16, 7/16)`. -/
private noncomputable def etaBump : ContDiffBump (0 : ℝ) where
  rIn := 3 / 8
  rOut := 7 / 16
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- `θ₁ : 𝓢(ℝ, ℂ)` with `θ₁ = 1` on `[-1/4, 1/4]` and `θ₁ = 0` outside `(-3/8, 3/8)`. -/
private noncomputable def theta1S : 𝓢(ℝ, ℂ) :=
  HasCompactSupport.toSchwartzMap
    (f := fun ξ : ℝ ↦ (thetaBump ξ : ℂ))
    (thetaBump.hasCompactSupport.comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp thetaBump.contDiff)

/-- `η₁ : 𝓢(ℝ, ℂ)` with `η₁ = 1` on `[-3/8, 3/8]` and `η₁ = 0` outside `(-7/16, 7/16)`. -/
private noncomputable def eta1S : 𝓢(ℝ, ℂ) :=
  HasCompactSupport.toSchwartzMap
    (f := fun ξ : ℝ ↦ (etaBump ξ : ℂ))
    (etaBump.hasCompactSupport.comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp etaBump.contDiff)

/-- 1D inverse Fourier transform `θ̌₁ = 𝓕⁻ θ₁ : 𝓢(ℝ, ℂ)`. -/
private noncomputable def thetaCheck1S : 𝓢(ℝ, ℂ) := 𝓕⁻ theta1S

/-- 1D inverse Fourier transform `η̌₁ = 𝓕⁻ η₁ : 𝓢(ℝ, ℂ)`. -/
private noncomputable def etaCheck1S : 𝓢(ℝ, ℂ) := 𝓕⁻ eta1S

private lemma theta1S_eq_one {ξ : ℝ} (hξ : |ξ| ≤ 1 / 4) : theta1S ξ = 1 := by
  change (thetaBump ξ : ℂ) = 1
  rw [thetaBump.one_of_mem_closedBall (by simpa [mem_closedBall, Real.dist_eq, thetaBump] using hξ)]
  simp

private lemma theta1S_eq_zero {ξ : ℝ} (hξ : 3 / 8 ≤ |ξ|) : theta1S ξ = 0 := by
  change (thetaBump ξ : ℂ) = 0
  have hnot : ξ ∉ Function.support thetaBump := by
    rw [thetaBump.support_eq]
    simp only [mem_ball, Real.dist_eq, sub_zero, thetaBump, not_lt]; exact hξ
  rw [Function.notMem_support.mp hnot]; simp

private lemma eta1S_eq_one {ξ : ℝ} (hξ : |ξ| ≤ 3 / 8) : eta1S ξ = 1 := by
  change (etaBump ξ : ℂ) = 1
  rw [etaBump.one_of_mem_closedBall (by simpa [mem_closedBall, Real.dist_eq, etaBump] using hξ)]
  simp

private lemma eta1S_eq_zero {ξ : ℝ} (hξ : 7 / 16 ≤ |ξ|) : eta1S ξ = 0 := by
  change (etaBump ξ : ℂ) = 0
  have hnot : ξ ∉ Function.support etaBump := by
    rw [etaBump.support_eq]
    simp only [mem_ball, Real.dist_eq, sub_zero, etaBump, not_lt]; exact hξ
  rw [Function.notMem_support.mp hnot]; simp

/-- Iterated 1D line derivative along `1 : ℝ` on `𝓢(ℝ, ℂ)`. -/
private noncomputable def lineDeriv1 (d : ℕ) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  (fun g : 𝓢(ℝ, ℂ) ↦ ∂_{(1 : ℝ)} g)^[d] f

private lemma fourierInv_lineDeriv1 (d : ℕ) (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    (𝓕⁻ (lineDeriv1 d f)) u = (-(2 * π * Complex.I) * (u : ℂ)) ^ d * (𝓕⁻ f) u := by
  induction d generalizing f with
  | zero => simp [lineDeriv1]
  | succ d ih =>
    have hstep : lineDeriv1 (d + 1) f = ∂_{(1 : ℝ)} (lineDeriv1 d f) := by
      simp [lineDeriv1, Function.iterate_succ_apply']
    rw [hstep, SchwartzMap.fourierInv_lineDerivOp_eq]
    have htg : (inner ℝ · (1 : ℝ)).HasTemperateGrowth := by fun_prop
    rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply htg]
    simp only [RCLike.inner_apply, conj_trivial, one_mul, Complex.real_smul, smul_eq_mul, ih]
    ring

private lemma lineDeriv1_eq_zero_of_eq_const_nhds {f : 𝓢(ℝ, ℂ)} {r : ℝ} {c : ℂ}
    (hf : ∀ ξ : ℝ, |ξ| < r → f ξ = c) :
    ∀ d : ℕ, 1 ≤ d → ∀ ξ : ℝ, |ξ| < r → lineDeriv1 d f ξ = 0 := by
  intro d hd
  induction d with
  | zero => omega
  | succ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · intro ξ hξ
      change (∂_{(1 : ℝ)} f) ξ = 0
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      have hmem : ξ ∈ Metric.ball (0 : ℝ) r := by simpa [mem_ball, Real.dist_eq] using hξ
      have hev : (f : ℝ → ℂ) =ᶠ[𝓝 ξ] fun _ ↦ c := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with y hy
        exact hf y (by simpa [mem_ball, Real.dist_eq] using hy)
      rw [hev.fderiv_eq, fderiv_const_apply]; simp
    · intro ξ hξ
      have hstep : lineDeriv1 (d + 1) f = ∂_{(1 : ℝ)} (lineDeriv1 d f) := by
        simp [lineDeriv1, Function.iterate_succ_apply']
      rw [hstep, SchwartzMap.lineDerivOp_apply_eq_fderiv]
      have hmem : ξ ∈ Metric.ball (0 : ℝ) r := by simpa [mem_ball, Real.dist_eq] using hξ
      have hev : (lineDeriv1 d f : ℝ → ℂ) =ᶠ[𝓝 ξ] fun _ ↦ 0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with y hy
        exact ih hd_pos y (by simpa [mem_ball, Real.dist_eq] using hy)
      rw [hev.fderiv_eq, fderiv_const_apply]; simp

private lemma lineDeriv1_eq_zero_outside {f : 𝓢(ℝ, ℂ)} {R : ℝ}
    (hf : ∀ ξ : ℝ, R ≤ |ξ| → f ξ = 0) :
    ∀ d : ℕ, ∀ ξ : ℝ, R < |ξ| → lineDeriv1 d f ξ = 0 := by
  intro d
  induction d with
  | zero => intro ξ hξ; exact hf ξ hξ.le
  | succ d ih =>
    intro ξ hξ
    have hstep : lineDeriv1 (d + 1) f = ∂_{(1 : ℝ)} (lineDeriv1 d f) := by
      simp [lineDeriv1, Function.iterate_succ_apply']
    rw [hstep, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hopen : IsOpen {y : ℝ | R < |y|} := isOpen_lt continuous_const continuous_abs
    have hev : (lineDeriv1 d f : ℝ → ℂ) =ᶠ[𝓝 ξ] fun _ ↦ 0 := by
      filter_upwards [hopen.mem_nhds hξ] with y hy
      exact ih y hy
    rw [hev.fderiv_eq, fderiv_const_apply]; simp

/-- Continuous moment identity for `𝓕⁻ f` when `f ≡ 1` on `(-r, r)`. -/
private lemma integral_pow_mul_fourierInv {f : 𝓢(ℝ, ℂ)} {r : ℝ} (hr : 0 < r)
    (hf1 : ∀ ξ : ℝ, |ξ| < r → f ξ = 1) (d : ℕ) :
    ∫ u : ℝ, (u : ℂ) ^ d * (𝓕⁻ f) u = if d = 0 then 1 else 0 := by
  have hc_ne : (-(2 * π * Complex.I) : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have heq : (fun u : ℝ ↦ (u : ℂ) ^ d * (𝓕⁻ f) u) =
      fun u ↦ ((-(2 * π * Complex.I) : ℂ) ^ d)⁻¹ * (𝓕⁻ (lineDeriv1 d f)) u := by
    funext u
    rw [fourierInv_lineDeriv1, mul_pow, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero d hc_ne), one_mul]
  rw [heq, integral_const_mul]
  have hint0 : ∫ u : ℝ, (𝓕⁻ (lineDeriv1 d f)) u = (lineDeriv1 d f) 0 := by
    have hF := congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g 0)
      (FourierTransform.fourier_fourierInv_eq (E := 𝓢(ℝ, ℂ)) (F := 𝓢(ℝ, ℂ)) (lineDeriv1 d f))
    rw [SchwartzMap.fourier_coe, Real.fourier_eq] at hF
    simpa using hF
  rw [hint0]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [lineDeriv1, hf1 0 (by simpa using hr)]
  · simp only [hd.ne', ↓reduceIte]
    rw [lineDeriv1_eq_zero_of_eq_const_nhds hf1 d hd 0 (by simpa using hr), mul_zero]

/-- Discrete lattice moment identity for `𝓕⁻ f` when `f ≡ 1` on `(-r, r)` and `f = 0` outside
`[-R, R]` with `R < 1`. -/
private lemma tsum_pow_mul_fourierInv {f : 𝓢(ℝ, ℂ)} {r R : ℝ} (hr : 0 < r) (hR : R < 1)
    (hf1 : ∀ ξ : ℝ, |ξ| < r → f ξ = 1) (hf0 : ∀ ξ : ℝ, R ≤ |ξ| → f ξ = 0) (d : ℕ) :
    ∑' k : ℤ, (k : ℂ) ^ d * (𝓕⁻ f) (k : ℝ) = if d = 0 then 1 else 0 := by
  have hc_ne : (-(2 * π * Complex.I) : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have heq : (fun k : ℤ ↦ (k : ℂ) ^ d * (𝓕⁻ f) (k : ℝ)) =
      fun k ↦ ((-(2 * π * Complex.I) : ℂ) ^ d)⁻¹ * (𝓕⁻ (lineDeriv1 d f)) (k : ℝ) := by
    funext k
    rw [fourierInv_lineDeriv1, Complex.ofReal_intCast, mul_pow, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero d hc_ne), one_mul]
  rw [heq, tsum_mul_left]
  have hps := SchwartzMap.tsum_eq_tsum_fourier (𝓕⁻ (lineDeriv1 d f)) 0
  have hps' : ∑' n : ℤ, (𝓕⁻ (lineDeriv1 d f)) (n : ℝ) =
      ∑' n : ℤ, (lineDeriv1 d f) (n : ℝ) := by
    simpa [zero_add, FourierTransform.fourier_fourierInv_eq, AddCircle.fourier_coe_apply] using hps
  rw [hps', tsum_eq_single (0 : ℤ)]
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [lineDeriv1, hf1 0 (by simpa using hr)]
    · simp only [hd.ne', ↓reduceIte]
      rw [Int.cast_zero,
        lineDeriv1_eq_zero_of_eq_const_nhds hf1 d hd 0 (by simpa using hr), mul_zero]
  · intro m hm
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    exact lineDeriv1_eq_zero_outside hf0 d (m : ℝ) (hR.trans_le hm1)

/-- Rapid polynomial decay of any 1D Schwartz function: `‖f u‖ ≤ C * (1 + |u|)^{-M}`. -/
private lemma exists_norm_schwartz1_le (f : 𝓢(ℝ, ℂ)) (M : ℕ) :
    ∃ C > (0 : ℝ), ∀ u : ℝ, ‖f u‖ ≤ C * (1 + |u|) ^ (-(M : ℝ)) := by
  obtain ⟨C₀, hC₀⟩ := f.decay' 0 0
  obtain ⟨CM, hCM⟩ := f.decay' M 0
  set C : ℝ := (max (max C₀ CM) 0 + 1) * (2 : ℝ) ^ M
  refine ⟨C, by positivity, fun u ↦ ?_⟩
  have h0 : ‖f u‖ ≤ max (max C₀ CM) 0 + 1 := by
    have := hC₀ u
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
    change ‖f u‖ ≤ C₀ at this
    linarith [le_max_left C₀ CM, le_max_left (max C₀ CM) 0]
  have hM : |u| ^ M * ‖f u‖ ≤ max (max C₀ CM) 0 + 1 := by
    have := hCM u
    simp only [Real.norm_eq_abs, norm_iteratedFDeriv_zero] at this
    change |u| ^ M * ‖f u‖ ≤ CM at this
    linarith [le_max_right C₀ CM, le_max_left (max C₀ CM) 0]
  have hpow : (1 + |u|) ^ M ≤ (2 : ℝ) ^ M * max 1 (|u| ^ M) := by
    by_cases hu : |u| ≤ 1
    · calc
        (1 + |u|) ^ M ≤ (2 : ℝ) ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
        _ = (2 : ℝ) ^ M * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ M * max 1 (|u| ^ M) :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    · push Not at hu
      calc
        (1 + |u|) ^ M ≤ (2 * |u|) ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
        _ = (2 : ℝ) ^ M * |u| ^ M := mul_pow 2 |u| M
        _ ≤ (2 : ℝ) ^ M * max 1 (|u| ^ M) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hmul : (1 + |u|) ^ M * ‖f u‖ ≤ C := by
    calc
      (1 + |u|) ^ M * ‖f u‖ ≤ ((2 : ℝ) ^ M * max 1 (|u| ^ M)) * ‖f u‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = (2 : ℝ) ^ M * max ‖f u‖ (|u| ^ M * ‖f u‖) := by
          rw [mul_assoc, max_mul_of_nonneg _ _ (norm_nonneg _), one_mul]
      _ ≤ (2 : ℝ) ^ M * (max (max C₀ CM) 0 + 1) :=
          mul_le_mul_of_nonneg_left (max_le h0 hM) (by positivity)
      _ = C := by simp only [C]; ring
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos (by positivity) M)]
  linarith [mul_comm ((1 + |u|) ^ M) ‖f u‖]

/-- 1D Shannon exponential identity on `[-3/8, 3/8]`:
`∑' m : ℤ, η̌₁(x - m) * exp(2π i m ξ) = exp(2π i x ξ)`. -/
private lemma shannon_exp_oneDim (x : ℝ) {ξ : ℝ} (hξ : |ξ| ≤ 3 / 8) :
    ∑' m : ℤ, etaCheck1S (x - (m : ℝ)) * Complex.exp (2 * π * Complex.I * (m : ℂ) * (ξ : ℂ)) =
      Complex.exp (2 * π * Complex.I * (x : ℂ) * (ξ : ℂ)) := by
  let fx : 𝓢(ℝ, ℂ) :=
    HasCompactSupport.toSchwartzMap
      (f := fun y : ℝ ↦ Complex.exp (2 * π * Complex.I * (x : ℂ) * (y : ℂ)) * eta1S y)
      ((etaBump.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left)
      ((Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)).mul
        eta1S.smooth')
  have hfx_apply : ∀ y : ℝ, fx y =
      Complex.exp (2 * π * Complex.I * (x : ℂ) * (y : ℂ)) * eta1S y := fun _ ↦ rfl
  have hFfx : ∀ m : ℤ, (𝓕 fx) (m : ℝ) = etaCheck1S (x - (m : ℝ)) := fun m ↦ by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    change ∫ y : ℝ, Complex.exp (↑(-2 * π * ⟪y, (m : ℝ)⟫) * Complex.I) •
      (Complex.exp (2 * π * Complex.I * (x : ℂ) * (y : ℂ)) * eta1S y) =
      (𝓕⁻ eta1S) (x - (m : ℝ))
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have hps := SchwartzMap.tsum_eq_tsum_fourier fx ξ
  have hlhs : ∑' k : ℤ, fx (ξ + (k : ℝ)) = Complex.exp (2 * π * Complex.I * (x : ℂ) * (ξ : ℂ)) := by
    rw [tsum_eq_single (0 : ℤ)]
    · rw [Int.cast_zero, add_zero, hfx_apply, eta1S_eq_one hξ, mul_one]
    · intro k hk
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      have hge : 7 / 16 ≤ |ξ + (k : ℝ)| := by
        have htri : |(k : ℝ)| - |ξ| ≤ |ξ + (k : ℝ)| := by
          have := abs_sub_abs_le_abs_sub (k : ℝ) (-ξ)
          simpa [sub_neg_eq_add, add_comm] using this
        linarith
      rw [hfx_apply, eta1S_eq_zero hge, mul_zero]
  rw [hlhs] at hps
  rw [hps]
  refine tsum_congr fun m ↦ ?_
  rw [hFfx m, AddCircle.fourier_coe_apply]
  congr 2
  push_cast; ring

end OneDimKernels

/-! ### 2. `n`-Dimensional Product Kernels `thetaCheck` and `etaCheck` -/

public section

/-- `n`-dimensional bandlimited Schwartz kernel `θ̌(x) = ∏ l, θ̌₁(x_l)`. -/
noncomputable def thetaCheck (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∏ l : Fin n, thetaCheck1S (x.ofLp l)

/-- `n`-dimensional reproducing Schwartz kernel `η̌(x) = ∏ l, η̌₁(x_l)`. -/
noncomputable def etaCheck (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∏ l : Fin n, etaCheck1S (x.ofLp l)

end

private lemma thetaCheck_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    thetaCheck n x = ∏ l : Fin n, thetaCheck1S (x.ofLp l) := rfl

private lemma etaCheck_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    etaCheck n x = ∏ l : Fin n, etaCheck1S (x.ofLp l) := rfl

public section

theorem continuous_thetaCheck (n : ℕ) : Continuous (thetaCheck n) := by
  have heq : thetaCheck n = fun x ↦ ∏ l : Fin n, thetaCheck1S (x.ofLp l) :=
    funext (thetaCheck_def n)
  rw [heq]
  have h1 : Continuous thetaCheck1S := thetaCheck1S.continuous
  fun_prop

theorem continuous_etaCheck (n : ℕ) : Continuous (etaCheck n) := by
  have heq : etaCheck n = fun x ↦ ∏ l : Fin n, etaCheck1S (x.ofLp l) :=
    funext (etaCheck_def n)
  rw [heq]
  have h1 : Continuous etaCheck1S := etaCheck1S.continuous
  fun_prop

end

section MultiDimProps

private lemma exists_norm_prod_schwartz1_le (f : 𝓢(ℝ, ℂ)) (n M : ℕ) :
    ∃ C > (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin n),
      ‖∏ l : Fin n, f (x.ofLp l)‖ ≤ C * (1 + ‖x‖) ^ (-(M : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, h1⟩ := exists_norm_schwartz1_le f M
  obtain ⟨C₀, hC₀_pos, h0⟩ := exists_norm_schwartz1_le f 0
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, by norm_num, fun x ↦ ?_⟩
    have hx0 : ‖x‖ = 0 := by simp [Subsingleton.elim x 0]
    simp [hx0]
  · set D : ℝ := max C₁ C₀
    have hD_pos : 0 < D := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
    refine ⟨D ^ n * (√(n : ℝ)) ^ M, by positivity, fun x ↦ ?_⟩
    have hex : ∃ l₀ : Fin n, ‖x‖ ≤ √(n : ℝ) * |x.ofLp l₀| := by
      have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
      obtain ⟨l₀, _, hl₀⟩ := Finset.exists_max_image Finset.univ (fun l : Fin n ↦ |x.ofLp l|) hne
      refine ⟨l₀, ?_⟩
      have hsq : ‖x‖ ^ 2 ≤ (√(n : ℝ) * |x.ofLp l₀|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        calc
          ∑ l : Fin n, ‖x.ofLp l‖ ^ 2
            ≤ ∑ _l : Fin n, |x.ofLp l₀| ^ 2 :=
              Finset.sum_le_sum fun l _ ↦ by
                rw [Real.norm_eq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hl₀ l (Finset.mem_univ l)) 2
          _ = (n : ℝ) * |x.ofLp l₀| ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq (by positivity)] at hrt
    obtain ⟨l₀, hl₀⟩ := hex
    have h1_le : (1 + ‖x‖) / √(n : ℝ) ≤ 1 + |x.ofLp l₀| := by
      have hsq1 : (1 : ℝ) ≤ √(n : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hprod_le : ∀ s : Finset (Fin n), (∀ l ∈ s, ‖f (x.ofLp l)‖ ≤ D) →
        ∏ l ∈ s, ‖f (x.ofLp l)‖ ≤ D ^ s.card := fun s hs ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.card_cons, pow_succ']
        exact mul_le_mul (hs a (Finset.mem_cons_self _ _))
          (ih fun l hl ↦ hs l (Finset.mem_cons_of_mem hl))
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hD_pos.le
    have hall : ∀ l : Fin n, ‖f (x.ofLp l)‖ ≤ D := fun l ↦ by
      have := h0 (x.ofLp l); simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at this
      exact this.trans (le_max_right _ _)
    have hl₀_le : ‖f (x.ofLp l₀)‖ ≤ D * (√(n : ℝ)) ^ M * (1 + ‖x‖) ^ (-(M : ℝ)) := by
      calc
        ‖f (x.ofLp l₀)‖ ≤ C₁ * (1 + |x.ofLp l₀|) ^ (-(M : ℝ)) := h1 _
        _ ≤ D * ((1 + ‖x‖) / √(n : ℝ)) ^ (-(M : ℝ)) :=
            mul_le_mul (le_max_left _ _)
              (Real.rpow_le_rpow_of_nonpos (by positivity) h1_le (neg_nonpos.mpr (by positivity)))
              (by positivity) hD_pos.le
        _ = D * (√(n : ℝ)) ^ M * (1 + ‖x‖) ^ (-(M : ℝ)) := by
            rw [Real.div_rpow (by linarith [norm_nonneg x]) (Real.sqrt_nonneg n),
              Real.rpow_neg (Real.sqrt_nonneg n), Real.rpow_natCast, div_inv_eq_mul]; ring
    rw [norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₀)]
    have herase := hprod_le (Finset.univ.erase l₀) (fun l _ ↦ hall l)
    rw [Finset.card_erase_of_mem (Finset.mem_univ l₀), Finset.card_univ, Fintype.card_fin] at herase
    calc
      ‖f (x.ofLp l₀)‖ * ∏ l ∈ Finset.univ.erase l₀, ‖f (x.ofLp l)‖
        ≤ (D * (√(n : ℝ)) ^ M * (1 + ‖x‖) ^ (-(M : ℝ))) * D ^ (n - 1) :=
          mul_le_mul hl₀_le herase (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
      _ = (D * D ^ (n - 1)) * (√(n : ℝ)) ^ M * (1 + ‖x‖) ^ (-(M : ℝ)) := by ring
      _ = D ^ n * (√(n : ℝ)) ^ M * (1 + ‖x‖) ^ (-(M : ℝ)) := by
          congr 2; rw [← pow_succ', Nat.sub_add_cancel hn]

private lemma integral_euclid_prod {n : ℕ} (g : Fin n → ℝ → ℂ) :
    ∫ x : EuclideanSpace ℝ (Fin n), (∏ l : Fin n, g l (x.ofLp l)) =
      ∏ l : Fin n, ∫ u : ℝ, g l u := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have h1 := hmp.integral_comp' (g := fun y : Fin n → ℝ ↦ ∏ l : Fin n, g l (y l))
  change ∫ x : EuclideanSpace ℝ (Fin n), (∏ l : Fin n, g l (x.ofLp l)) =
    ∫ y : Fin n → ℝ, ∏ l : Fin n, g l (y l) at h1
  rw [h1]
  exact MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin n ↦ (volume : Measure ℝ)) g

private lemma tsum_lattice_prod {n : ℕ} (g : Fin n → ℤ → ℂ)
    (hg : ∀ l : Fin n, Summable (fun z : ℤ ↦ ‖g l z‖)) :
    ∑' k : Fin n → ℤ, (∏ l : Fin n, g l (k l)) = ∏ l : Fin n, ∑' z : ℤ, g l z := by
  induction n with
  | zero => simp
  | succ m ih =>
    let e : (ℤ × (Fin m → ℤ)) ≃ (Fin (m + 1) → ℤ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun f ↦ (f 0, Fin.tail f)
        left_inv := fun ⟨_, _⟩ ↦ by simp
        right_inv := fun f ↦ Fin.cons_self_tail f }
    rw [← e.tsum_eq]
    have hcons : (fun p : ℤ × (Fin m → ℤ) ↦ ∏ l : Fin (m + 1), g l (e p l)) =
        fun p ↦ g 0 p.1 * ∏ l : Fin m, g l.succ (p.2 l) := by
      funext p; simp [e, Fin.prod_univ_succ]
    rw [hcons]
    have htail_norm : Summable (fun q : Fin m → ℤ ↦ ‖∏ l : Fin m, g l.succ (q l)‖) := by
      have h1 : ∀ m' (h : Fin m' → ℤ → ℂ), (∀ l, Summable fun z ↦ ‖h l z‖) →
          Summable (fun q : Fin m' → ℤ ↦ ‖∏ l : Fin m', h l (q l)‖) := by
        intro m'
        induction m' with
        | zero =>
          intro _ _
          exact summable_of_ne_finset_zero (s := Finset.univ) fun x hx ↦
            absurd (Finset.mem_univ x) hx
        | succ k ihk =>
          intro h hh
          let e' : (ℤ × (Fin k → ℤ)) ≃ (Fin (k + 1) → ℤ) :=
            { toFun := fun p ↦ Fin.cons p.1 p.2
              invFun := fun f ↦ (f 0, Fin.tail f)
              left_inv := fun ⟨_, _⟩ ↦ by simp
              right_inv := fun f ↦ Fin.cons_self_tail f }
          rw [← e'.summable_iff]
          change Summable (fun p : ℤ × (Fin k → ℤ) ↦ ‖∏ l : Fin (k + 1), h l (e' p l)‖)
          have hrew : (fun p : ℤ × (Fin k → ℤ) ↦ ‖∏ l : Fin (k + 1), h l (e' p l)‖) =
              fun p ↦ ‖h 0 p.1‖ * ‖∏ l : Fin k, h l.succ (p.2 l)‖ := by
            funext p; simp [e', Fin.prod_univ_succ]
          rw [hrew]
          exact (hh 0).mul_of_nonneg (ihk (fun l ↦ h l.succ) (fun l ↦ hh l.succ))
            (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      exact h1 m (fun l ↦ g l.succ) (fun l ↦ hg l.succ)
    have hprod_summ : Summable (fun p : ℤ × (Fin m → ℤ) ↦
        g 0 p.1 * ∏ l : Fin m, g l.succ (p.2 l)) := by
      refine Summable.of_norm ?_
      simp_rw [norm_mul]
      exact (hg 0).mul_of_nonneg htail_norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    rw [hprod_summ.tsum_prod]
    simp_rw [tsum_mul_left, tsum_mul_right, ih (fun l ↦ g l.succ) (fun l ↦ hg l.succ),
      Fin.prod_univ_succ]

end MultiDimProps

public section

/-- Rapid polynomial decay of `thetaCheck n` of arbitrary order `M : ℕ`. -/
theorem exists_norm_thetaCheck_le (n M : ℕ) :
    ∃ C > (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin n),
      ‖thetaCheck n x‖ ≤ C * (1 + ‖x‖) ^ (-(M : ℝ)) := by
  simpa only [thetaCheck_def] using exists_norm_prod_schwartz1_le thetaCheck1S n M

/-- Rapid polynomial decay of `etaCheck n` of arbitrary order `M : ℕ`. -/
theorem exists_norm_etaCheck_le (n M : ℕ) :
    ∃ C > (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin n),
      ‖etaCheck n x‖ ≤ C * (1 + ‖x‖) ^ (-(M : ℝ)) := by
  simpa only [etaCheck_def] using exists_norm_prod_schwartz1_le etaCheck1S n M

theorem integrable_norm_pow_mul_thetaCheck (n d : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ d * ‖thetaCheck n x‖) := by
  obtain ⟨C, hC_pos, hdec⟩ := exists_norm_thetaCheck_le n (n + d + 1)
  refine ((integrable_one_add_norm_rpow_neg (E := EuclideanSpace ℝ (Fin n)) (μ := volume)
      (s := (n : ℝ) + 1) (by rw [finrank_euclideanSpace_fin]; linarith)).const_mul C).mono'
    ((continuous_norm.pow d).mul (continuous_thetaCheck n).norm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : ‖x‖ ^ d ≤ (1 + ‖x‖) ^ d := pow_le_pow_left₀ (norm_nonneg x) (by linarith) d
  calc
    ‖x‖ ^ d * ‖thetaCheck n x‖
      ≤ (1 + ‖x‖) ^ d * (C * (1 + ‖x‖) ^ (-((n + d + 1 : ℕ) : ℝ))) :=
        mul_le_mul h1 (hdec x) (norm_nonneg _) (by positivity)
    _ = C * ((1 + ‖x‖) ^ (d : ℝ) * (1 + ‖x‖) ^ (-((n + d + 1 : ℕ) : ℝ))) := by
        rw [Real.rpow_natCast]; ring
    _ = C * (1 + ‖x‖) ^ (-((n : ℝ) + 1)) := by
        rw [← Real.rpow_add (by linarith [norm_nonneg x])]; congr 2; push_cast; ring

theorem integrable_norm_pow_mul_etaCheck (n d : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ d * ‖etaCheck n x‖) := by
  obtain ⟨C, hC_pos, hdec⟩ := exists_norm_etaCheck_le n (n + d + 1)
  refine ((integrable_one_add_norm_rpow_neg (E := EuclideanSpace ℝ (Fin n)) (μ := volume)
      (s := (n : ℝ) + 1) (by rw [finrank_euclideanSpace_fin]; linarith)).const_mul C).mono'
    ((continuous_norm.pow d).mul (continuous_etaCheck n).norm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : ‖x‖ ^ d ≤ (1 + ‖x‖) ^ d := pow_le_pow_left₀ (norm_nonneg x) (by linarith) d
  calc
    ‖x‖ ^ d * ‖etaCheck n x‖
      ≤ (1 + ‖x‖) ^ d * (C * (1 + ‖x‖) ^ (-((n + d + 1 : ℕ) : ℝ))) :=
        mul_le_mul h1 (hdec x) (norm_nonneg _) (by positivity)
    _ = C * ((1 + ‖x‖) ^ (d : ℝ) * (1 + ‖x‖) ^ (-((n + d + 1 : ℕ) : ℝ))) := by
        rw [Real.rpow_natCast]; ring
    _ = C * (1 + ‖x‖) ^ (-((n : ℝ) + 1)) := by
        rw [← Real.rpow_add (by linarith [norm_nonneg x])]; congr 2; push_cast; ring

theorem integrable_thetaCheck (n : ℕ) : Integrable (thetaCheck n) := by
  refine (integrable_norm_pow_mul_thetaCheck n 0).mono'
    (continuous_thetaCheck n).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by simp)

theorem integrable_etaCheck (n : ℕ) : Integrable (etaCheck n) := by
  refine (integrable_norm_pow_mul_etaCheck n 0).mono'
    (continuous_etaCheck n).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by simp)

theorem integral_thetaCheck (n : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin n), thetaCheck n x = 1 := by
  simp_rw [thetaCheck_def]
  rw [integral_euclid_prod (fun _ u ↦ thetaCheck1S u)]
  refine Finset.prod_eq_one fun _ _ ↦ ?_
  have h0 := integral_pow_mul_fourierInv (f := theta1S) (r := 1 / 4) (by norm_num)
    (fun ξ hξ ↦ theta1S_eq_one hξ.le) 0
  simpa [thetaCheck1S] using h0

theorem integral_etaCheck (n : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin n), etaCheck n x = 1 := by
  simp_rw [etaCheck_def]
  rw [integral_euclid_prod (fun _ u ↦ etaCheck1S u)]
  refine Finset.prod_eq_one fun _ _ ↦ ?_
  have h0 := integral_pow_mul_fourierInv (f := eta1S) (r := 3 / 8) (by norm_num)
    (fun ξ hξ ↦ eta1S_eq_one hξ.le) 0
  simpa [etaCheck1S] using h0

/-- All positive-order monomial moments of `thetaCheck n` vanish. -/
theorem integral_monomial_mul_thetaCheck_eq_zero (n : ℕ) {d : ℕ} (hd : 1 ≤ d)
    (ι : Fin d → Fin n) :
    ∫ x : EuclideanSpace ℝ (Fin n),
      (∏ i : Fin d, (x.ofLp (ι i) : ℂ)) * thetaCheck n x = 0 := by
  set β : Fin n → ℕ := fun l ↦ (Finset.univ.filter fun i : Fin d ↦ ι i = l).card
  have hsum_β : ∑ l : Fin n, β l = d := by
    have := Finset.card_eq_sum_card_fiberwise
      (f := ι) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    simpa [β] using this.symm
  have hβ_ex : ∃ l₀ : Fin n, 1 ≤ β l₀ := by
    by_contra h
    push Not at h
    have h0 : ∑ l : Fin n, β l = 0 := Finset.sum_eq_zero fun l _ ↦ Nat.lt_one_iff.mp (h l)
    omega
  have hrew : (fun x : EuclideanSpace ℝ (Fin n) ↦
      (∏ i : Fin d, (x.ofLp (ι i) : ℂ)) * thetaCheck n x) =
      fun x ↦ ∏ l : Fin n, ((x.ofLp l : ℂ) ^ β l * thetaCheck1S (x.ofLp l)) := by
    funext x
    rw [thetaCheck_def, Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_fiberwise_of_maps_to (g := ι) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    calc
      ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ ι i = l), (x.ofLp (ι i) : ℂ)
        = ∏ _i ∈ Finset.univ.filter (fun i : Fin d ↦ ι i = l), (x.ofLp l : ℂ) :=
          Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      _ = (x.ofLp l : ℂ) ^ β l := by rw [Finset.prod_const]
  rw [hrew, integral_euclid_prod (fun l u ↦ (u : ℂ) ^ β l * thetaCheck1S u)]
  obtain ⟨l₀, hl₀⟩ := hβ_ex
  refine Finset.prod_eq_zero (Finset.mem_univ l₀) ?_
  have hm := integral_pow_mul_fourierInv (f := theta1S) (r := 1 / 4) (by norm_num)
    (fun ξ hξ ↦ theta1S_eq_one hξ.le) (β l₀)
  simp only [show β l₀ ≠ 0 by omega, ↓reduceIte] at hm
  exact hm

/-- All positive-order monomial moments of `etaCheck n` vanish. -/
theorem integral_monomial_mul_etaCheck_eq_zero (n : ℕ) {d : ℕ} (hd : 1 ≤ d)
    (ι : Fin d → Fin n) :
    ∫ x : EuclideanSpace ℝ (Fin n),
      (∏ i : Fin d, (x.ofLp (ι i) : ℂ)) * etaCheck n x = 0 := by
  set β : Fin n → ℕ := fun l ↦ (Finset.univ.filter fun i : Fin d ↦ ι i = l).card
  have hsum_β : ∑ l : Fin n, β l = d := by
    have := Finset.card_eq_sum_card_fiberwise
      (f := ι) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    simpa [β] using this.symm
  have hβ_ex : ∃ l₀ : Fin n, 1 ≤ β l₀ := by
    by_contra h
    push Not at h
    have h0 : ∑ l : Fin n, β l = 0 := Finset.sum_eq_zero fun l _ ↦ Nat.lt_one_iff.mp (h l)
    omega
  have hrew : (fun x : EuclideanSpace ℝ (Fin n) ↦
      (∏ i : Fin d, (x.ofLp (ι i) : ℂ)) * etaCheck n x) =
      fun x ↦ ∏ l : Fin n, ((x.ofLp l : ℂ) ^ β l * etaCheck1S (x.ofLp l)) := by
    funext x
    rw [etaCheck_def, Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_fiberwise_of_maps_to (g := ι) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    calc
      ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ ι i = l), (x.ofLp (ι i) : ℂ)
        = ∏ _i ∈ Finset.univ.filter (fun i : Fin d ↦ ι i = l), (x.ofLp l : ℂ) :=
          Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      _ = (x.ofLp l : ℂ) ^ β l := by rw [Finset.prod_const]
  rw [hrew, integral_euclid_prod (fun l u ↦ (u : ℂ) ^ β l * etaCheck1S u)]
  obtain ⟨l₀, hl₀⟩ := hβ_ex
  refine Finset.prod_eq_zero (Finset.mem_univ l₀) ?_
  have hm := integral_pow_mul_fourierInv (f := eta1S) (r := 3 / 8) (by norm_num)
    (fun ξ hξ ↦ eta1S_eq_one hξ.le) (β l₀)
  simp only [show β l₀ ≠ 0 by omega, ↓reduceIte] at hm
  exact hm

theorem summable_norm_thetaCheck_lattice (n : ℕ) :
    Summable (fun k : Fin n → ℤ ↦ ‖thetaCheck n (MeasureTheory.latticeToEuclid k)‖) := by
  obtain ⟨C, hC_pos, hdec⟩ := exists_norm_thetaCheck_le n (n + 1)
  have hdom : Summable (fun k : Fin n → ℤ ↦
      C * (if k = 0 then (1 : ℝ) else MeasureTheory.latticeNorm k ^ (-((n : ℝ) + 1)))) := by
    have h0 : Summable (fun k : Fin n → ℤ ↦ if k = 0 then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {(0 : Fin n → ℤ)}) fun k hk ↦ by
        simp [Finset.mem_singleton.not.mp hk]
    refine ((MeasureTheory.summable_inv_latticeNorm_rpow n zero_lt_one).add h0).congr
      (fun k ↦ ?_) |>.mul_left C
    by_cases hk : k = 0 <;> simp [hk]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hdom
  refine (hdec _).trans (mul_le_mul_of_nonneg_left ?_ hC_pos.le)
  rw [← MeasureTheory.latticeNorm_eq_norm_latticeToEuclid]
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    have hpos : 0 < MeasureTheory.latticeNorm k :=
      MeasureTheory.latticeNorm_pos_iff.mpr hk
    rw [show (-((n + 1 : ℕ) : ℝ)) = -((n : ℝ) + 1) by push_cast; ring]
    exact Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by linarith)

theorem summable_norm_etaCheck_lattice (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Summable (fun m : Fin n → ℤ ↦ ‖etaCheck n (x - MeasureTheory.latticeToEuclid m)‖) := by
  obtain ⟨C, hC_pos, hdec⟩ := exists_norm_etaCheck_le n (n + 1)
  have hdom : Summable (fun m : Fin n → ℤ ↦
      (C * (1 + ‖x‖) ^ (n + 1)) *
        (if m = 0 then (1 : ℝ) else MeasureTheory.latticeNorm m ^ (-((n : ℝ) + 1)))) := by
    have h0 : Summable (fun k : Fin n → ℤ ↦ if k = 0 then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {(0 : Fin n → ℤ)}) fun k hk ↦ by
        simp [Finset.mem_singleton.not.mp hk]
    refine ((MeasureTheory.summable_inv_latticeNorm_rpow n zero_lt_one).add h0).congr
      (fun k ↦ ?_) |>.mul_left _
    by_cases hk : k = 0 <;> simp [hk]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hdom
  have htri : 1 + ‖MeasureTheory.latticeToEuclid m‖ ≤
      (1 + ‖x‖) * (1 + ‖x - MeasureTheory.latticeToEuclid m‖) := by
    have h1 : ‖MeasureTheory.latticeToEuclid m‖ ≤ ‖x‖ + ‖x - MeasureTheory.latticeToEuclid m‖ := by
      have := norm_sub_le x (x - MeasureTheory.latticeToEuclid m)
      simpa using this
    nlinarith [norm_nonneg x, norm_nonneg (x - MeasureTheory.latticeToEuclid m)]
  have hdec1 : (1 + ‖x - MeasureTheory.latticeToEuclid m‖) ^ (-((n + 1 : ℕ) : ℝ)) ≤
      (1 + ‖x‖) ^ (n + 1) * (1 + ‖MeasureTheory.latticeToEuclid m‖) ^ (-((n + 1 : ℕ) : ℝ)) := by
    have hexp : (-((n + 1 : ℕ) : ℝ)) ≤ 0 := neg_nonpos.mpr (by positivity)
    have hmul := Real.rpow_le_rpow_of_nonpos (by positivity) htri hexp
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + ‖x‖), Real.rpow_natCast] at hmul
    calc
      (1 + ‖x - MeasureTheory.latticeToEuclid m‖) ^ (-((n + 1 : ℕ) : ℝ))
        = (1 + ‖x‖) ^ (n + 1) * (((1 + ‖x‖) ^ (n + 1))⁻¹ *
            (1 + ‖x - MeasureTheory.latticeToEuclid m‖) ^ (-((n + 1 : ℕ) : ℝ))) := by
          rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      _ ≤ (1 + ‖x‖) ^ (n + 1) *
            (1 + ‖MeasureTheory.latticeToEuclid m‖) ^ (-((n + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
  calc
    ‖etaCheck n (x - MeasureTheory.latticeToEuclid m)‖
      ≤ C * (1 + ‖x - MeasureTheory.latticeToEuclid m‖) ^ (-((n + 1 : ℕ) : ℝ)) := hdec _
    _ ≤ C * ((1 + ‖x‖) ^ (n + 1) *
          (1 + ‖MeasureTheory.latticeToEuclid m‖) ^ (-((n + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hdec1 hC_pos.le
    _ = (C * (1 + ‖x‖) ^ (n + 1)) *
          (1 + MeasureTheory.latticeNorm m) ^ (-((n + 1 : ℕ) : ℝ)) := by
        rw [MeasureTheory.latticeNorm_eq_norm_latticeToEuclid]; ring
    _ ≤ (C * (1 + ‖x‖) ^ (n + 1)) *
          (if m = 0 then (1 : ℝ) else MeasureTheory.latticeNorm m ^ (-((n : ℝ) + 1))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        by_cases hm : m = 0
        · simp [hm]
        · simp only [hm, ↓reduceIte]
          have hpos : 0 < MeasureTheory.latticeNorm m :=
            MeasureTheory.latticeNorm_pos_iff.mpr hm
          rw [show (-((n + 1 : ℕ) : ℝ)) = -((n : ℝ) + 1) by push_cast; ring]
          exact Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by linarith)

/-- Discrete lattice sum of `thetaCheck n` equals `1`. -/
theorem tsum_thetaCheck_lattice (n : ℕ) :
    ∑' k : Fin n → ℤ, thetaCheck n (MeasureTheory.latticeToEuclid k) = 1 := by
  have h1 : ∀ _l : Fin n, Summable (fun z : ℤ ↦ ‖thetaCheck1S (z : ℝ)‖) := fun _ ↦ by
    obtain ⟨C, hC, hd⟩ := exists_norm_schwartz1_le thetaCheck1S 2
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun z ↦ ?_)
      (((Real.summable_abs_int_rpow one_lt_two).add
        (summable_of_ne_finset_zero (f := fun z : ℤ ↦ if z = 0 then (1 : ℝ) else 0)
          (s := {(0 : ℤ)}) fun z hz ↦ by
          simp [Finset.mem_singleton.not.mp hz])).mul_left C)
    refine (hd (z : ℝ)).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    by_cases hz : z = 0
    · simp [hz]
    · have hz_pos : 0 < |(z : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hz)
      have h1 : (1 + |(z : ℝ)|) ^ (-(2 : ℝ)) ≤ |(z : ℝ)| ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hz_pos (by linarith) (by norm_num)
      simp only [hz, ↓reduceIte, add_zero]
      simpa using h1
  simp_rw [thetaCheck_def, MeasureTheory.latticeToEuclid_apply]
  rw [tsum_lattice_prod (fun _ z ↦ thetaCheck1S (z : ℝ)) h1]
  refine Finset.prod_eq_one fun _ _ ↦ ?_
  have h0 := tsum_pow_mul_fourierInv (f := theta1S) (r := 1 / 4) (R := 3 / 8)
    (by norm_num) (by norm_num) (fun ξ hξ ↦ theta1S_eq_one hξ.le)
    (fun ξ hξ ↦ theta1S_eq_zero hξ) 0
  simpa [thetaCheck1S] using h0

/-- All nonzero discrete lattice moments of `thetaCheck n` vanish. -/
theorem tsum_latticeMultiPow_mul_thetaCheck_eq_zero (n : ℕ) {β : Fin n → ℕ} (hβ : β ≠ 0) :
    ∑' k : Fin n → ℤ,
      MeasureTheory.latticeMultiPow k β * thetaCheck n (MeasureTheory.latticeToEuclid k) = 0 := by
  have hrew : (fun k : Fin n → ℤ ↦
      MeasureTheory.latticeMultiPow k β * thetaCheck n (MeasureTheory.latticeToEuclid k)) =
      fun k ↦ ∏ l : Fin n, ((k l : ℂ) ^ β l * thetaCheck1S (k l : ℝ)) := by
    funext k
    simp only [MeasureTheory.latticeMultiPow_def, thetaCheck_def,
      MeasureTheory.latticeToEuclid_apply, Finset.prod_mul_distrib]
  have h1 : ∀ l : Fin n, Summable (fun z : ℤ ↦ ‖(z : ℂ) ^ β l * thetaCheck1S (z : ℝ)‖) := fun l ↦ by
    obtain ⟨C, hC, hd⟩ := exists_norm_schwartz1_le thetaCheck1S (β l + 2)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun z ↦ ?_)
      (((Real.summable_abs_int_rpow one_lt_two).add
        (summable_of_ne_finset_zero (f := fun z : ℤ ↦ if z = 0 then (1 : ℝ) else 0)
          (s := {(0 : ℤ)}) fun z hz ↦ by
          simp [Finset.mem_singleton.not.mp hz])).mul_left C)
    rw [norm_mul, norm_pow, Complex.norm_intCast]
    calc
      |(z : ℝ)| ^ β l * ‖thetaCheck1S (z : ℝ)‖
        ≤ (1 + |(z : ℝ)|) ^ β l * (C * (1 + |(z : ℝ)|) ^ (-((β l + 2 : ℕ) : ℝ))) :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (by linarith) _) (hd _)
            (norm_nonneg _) (by positivity)
      _ = C * ((1 + |(z : ℝ)|) ^ (β l : ℝ) * (1 + |(z : ℝ)|) ^ (-((β l + 2 : ℕ) : ℝ))) := by
          rw [Real.rpow_natCast]; ring
      _ = C * (1 + |(z : ℝ)|) ^ (-(2 : ℝ)) := by
          rw [← Real.rpow_add (by linarith [abs_nonneg (z : ℝ)])]; congr 2; push_cast; ring
      _ ≤ C * (|(z : ℝ)| ^ (-(2 : ℝ)) + if z = 0 then (1 : ℝ) else 0) := by
          refine mul_le_mul_of_nonneg_left ?_ hC.le
          by_cases hz : z = 0
          · simp [hz]
          · simp only [hz, ↓reduceIte, add_zero]
            exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (Int.cast_ne_zero.mpr hz))
              (by linarith) (by norm_num)
  rw [hrew, tsum_lattice_prod (fun l z ↦ (z : ℂ) ^ β l * thetaCheck1S (z : ℝ)) h1]
  have hex : ∃ l₀ : Fin n, β l₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hβ (funext hall)
  obtain ⟨l₀, hl₀⟩ := hex
  refine Finset.prod_eq_zero (Finset.mem_univ l₀) ?_
  have hm := tsum_pow_mul_fourierInv (f := theta1S) (r := 1 / 4) (R := 3 / 8)
    (by norm_num) (by norm_num) (fun ξ hξ ↦ theta1S_eq_one hξ.le)
    (fun ξ hξ ↦ theta1S_eq_zero hξ) (β l₀)
  simpa [thetaCheck1S, hl₀] using hm

end

/-- **Shannon reproducing formula on `ℝ^n`**: every continuous `L¹` function `g` with integrable
Fourier transform supported in `[-3/8, 3/8]^n` satisfies
`g(x) = ∑' m : ℤ^n, g(m) * etaCheck n (x - m)`. -/
private lemma shannon_reproducing {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg_cont : Continuous g) (hg_int : Integrable g) (hFg_int : Integrable (𝓕 g))
    (hFg_supp : ∀ ξ : EuclideanSpace ℝ (Fin n),
      (∃ l : Fin n, 3 / 8 < |ξ.ofLp l|) → 𝓕 g ξ = 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    g x = ∑' m : Fin n → ℤ,
      g (MeasureTheory.latticeToEuclid m) * etaCheck n (x - MeasureTheory.latticeToEuclid m) := by
  have hinv_x : g x = (𝓕⁻ (𝓕 g)) x :=
    congrFun (hg_cont.fourierInv_fourier_eq hg_int hFg_int).symm x
  have hinv_m : ∀ m : Fin n → ℤ,
      g (MeasureTheory.latticeToEuclid m) = (𝓕⁻ (𝓕 g)) (MeasureTheory.latticeToEuclid m) :=
    fun m ↦ congrFun (hg_cont.fourierInv_fourier_eq hg_int hFg_int).symm _
  have hexp_n : ∀ ξ : EuclideanSpace ℝ (Fin n), (∀ l : Fin n, |ξ.ofLp l| ≤ 3 / 8) →
      ∑' m : Fin n → ℤ,
        etaCheck n (x - MeasureTheory.latticeToEuclid m) *
          Complex.exp (2 * π * Complex.I * (⟪ξ, MeasureTheory.latticeToEuclid m⟫ : ℂ)) =
        Complex.exp (2 * π * Complex.I * (⟪ξ, x⟫ : ℂ)) := fun ξ hξ ↦ by
    have hinner : ∀ y : EuclideanSpace ℝ (Fin n),
        Complex.exp (2 * π * Complex.I * (⟪ξ, y⟫ : ℂ)) =
          ∏ l : Fin n, Complex.exp (2 * π * Complex.I * (y.ofLp l : ℂ) * (ξ.ofLp l : ℂ)) := by
      intro y
      rw [← Complex.exp_sum, EuclideanSpace.inner_eq_star_dotProduct]
      congr 1
      simp only [dotProduct, star_trivial, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    have hrew : (fun m : Fin n → ℤ ↦
        etaCheck n (x - MeasureTheory.latticeToEuclid m) *
          Complex.exp (2 * π * Complex.I * (⟪ξ, MeasureTheory.latticeToEuclid m⟫ : ℂ))) =
        fun m ↦ ∏ l : Fin n, (etaCheck1S (x.ofLp l - (m l : ℝ)) *
          Complex.exp (2 * π * Complex.I * (m l : ℂ) * (ξ.ofLp l : ℂ))) := by
      funext m
      rw [hinner, etaCheck_def, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ ↦ by
        simp [MeasureTheory.latticeToEuclid_apply]
    have h1 : ∀ l : Fin n, Summable (fun z : ℤ ↦
        ‖etaCheck1S (x.ofLp l - (z : ℝ)) *
          Complex.exp (2 * π * Complex.I * (z : ℂ) * (ξ.ofLp l : ℂ))‖) := fun l ↦ by
      have heq : (fun z : ℤ ↦ ‖etaCheck1S (x.ofLp l - (z : ℝ)) *
          Complex.exp (2 * π * Complex.I * (z : ℂ) * (ξ.ofLp l : ℂ))‖) =
          fun z : ℤ ↦ ‖etaCheck1S (x.ofLp l - (z : ℝ))‖ := by
        funext z
        rw [norm_mul, show ‖Complex.exp (2 * π * Complex.I * (z : ℂ) * (ξ.ofLp l : ℂ))‖ = 1 by
          rw [show 2 * π * Complex.I * (z : ℂ) * (ξ.ofLp l : ℂ) =
            ((2 * π * (z : ℝ) * ξ.ofLp l : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I], mul_one]
      rw [heq]
      obtain ⟨C, hC, hd⟩ := exists_norm_schwartz1_le etaCheck1S 2
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun z ↦ ?_)
        (((Real.summable_abs_int_rpow one_lt_two).add
          (summable_of_ne_finset_zero (f := fun z : ℤ ↦ if z = 0 then (1 : ℝ) else 0)
            (s := {(0 : ℤ)}) fun z hz ↦ by
            simp [Finset.mem_singleton.not.mp hz])).mul_left (C * (1 + |x.ofLp l|) ^ 2))
      have htri : 1 + |(z : ℝ)| ≤ (1 + |x.ofLp l|) * (1 + |x.ofLp l - (z : ℝ)|) := by
        have hsub : |(z : ℝ)| ≤ |x.ofLp l| + |x.ofLp l - (z : ℝ)| := by
          have := abs_sub_le (0 : ℝ) (x.ofLp l) (z : ℝ)
          simp only [zero_sub, abs_neg] at this; linarith
        nlinarith [abs_nonneg (x.ofLp l), abs_nonneg (x.ofLp l - (z : ℝ))]
      have hmul := Real.rpow_le_rpow_of_nonpos (by positivity) htri (by norm_num : -(2 : ℝ) ≤ 0)
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + |x.ofLp l|)] at hmul
      have hdec1 : (1 + |x.ofLp l - (z : ℝ)|) ^ (-(2 : ℝ)) ≤
          (1 + |x.ofLp l|) ^ 2 * (1 + |(z : ℝ)|) ^ (-(2 : ℝ)) := by
        have hsq : ((1 + |x.ofLp l|) ^ (2 : ℝ)) = (1 + |x.ofLp l|) ^ 2 := Real.rpow_two _
        rw [hsq] at hmul
        calc
          (1 + |x.ofLp l - (z : ℝ)|) ^ (-(2 : ℝ))
            = (1 + |x.ofLp l|) ^ 2 * (((1 + |x.ofLp l|) ^ 2)⁻¹ *
                (1 + |x.ofLp l - (z : ℝ)|) ^ (-(2 : ℝ))) := by
              rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
          _ ≤ (1 + |x.ofLp l|) ^ 2 * (1 + |(z : ℝ)|) ^ (-(2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
      calc
        ‖etaCheck1S (x.ofLp l - (z : ℝ))‖
          ≤ C * (1 + |x.ofLp l - (z : ℝ)|) ^ (-(2 : ℝ)) := hd _
        _ ≤ C * ((1 + |x.ofLp l|) ^ 2 * (1 + |(z : ℝ)|) ^ (-(2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hdec1 hC.le
        _ = (C * (1 + |x.ofLp l|) ^ 2) * (1 + |(z : ℝ)|) ^ (-(2 : ℝ)) := by ring
        _ ≤ (C * (1 + |x.ofLp l|) ^ 2) *
              (|(z : ℝ)| ^ (-(2 : ℝ)) + if z = 0 then (1 : ℝ) else 0) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            by_cases hz : z = 0
            · simp [hz]
            · simp only [hz, ↓reduceIte, add_zero]
              exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (Int.cast_ne_zero.mpr hz))
                (by linarith) (by norm_num)
    rw [hrew, tsum_lattice_prod _ h1, hinner x]
    refine Finset.prod_congr rfl fun l _ ↦ shannon_exp_oneDim (x.ofLp l) (hξ l)
  rw [hinv_x, Real.fourierInv_eq']
  have hfun_eq : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp ((↑(2 * π * ⟪ξ, x⟫) : ℂ) * Complex.I) • 𝓕 g ξ) =
      fun ξ ↦ ∑' m : Fin n → ℤ,
        etaCheck n (x - MeasureTheory.latticeToEuclid m) *
          (Complex.exp ((↑(2 * π * ⟪ξ, MeasureTheory.latticeToEuclid m⟫) : ℂ) * Complex.I) •
            𝓕 g ξ) := by
    funext ξ
    by_cases hξ : ∀ l : Fin n, |ξ.ofLp l| ≤ 3 / 8
    · have hpt := hexp_n ξ hξ
      have hre : Complex.exp ((↑(2 * π * ⟪ξ, x⟫) : ℂ) * Complex.I) =
          Complex.exp (2 * π * Complex.I * (⟪ξ, x⟫ : ℂ)) := by
        congr 1; push_cast; ring
      rw [smul_eq_mul, hre, ← hpt, ← tsum_mul_right]
      refine tsum_congr fun m ↦ ?_
      rw [smul_eq_mul, mul_assoc]
      congr 2; congr 1; push_cast; ring
    · push Not at hξ
      rw [hFg_supp ξ hξ, smul_zero]
      simp
  rw [hfun_eq, integral_tsum]
  · refine tsum_congr fun m ↦ ?_
    rw [integral_const_mul, mul_comm, hinv_m m, Real.fourierInv_eq']
  · intro m
    have hc : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        Complex.exp ((↑(2 * π * ⟪ξ, MeasureTheory.latticeToEuclid m⟫) : ℂ) * Complex.I)) := by
      fun_prop
    exact (hc.aestronglyMeasurable.mul hFg_int.aestronglyMeasurable).const_mul _
  · have hnorm_term : ∀ m : Fin n → ℤ,
        ∫⁻ ξ : EuclideanSpace ℝ (Fin n),
          ‖etaCheck n (x - MeasureTheory.latticeToEuclid m) *
            (Complex.exp ((↑(2 * π * ⟪ξ, MeasureTheory.latticeToEuclid m⟫) : ℂ) * Complex.I) •
              𝓕 g ξ)‖ₑ =
          ‖etaCheck n (x - MeasureTheory.latticeToEuclid m)‖ₑ *
            ∫⁻ ξ : EuclideanSpace ℝ (Fin n), ‖𝓕 g ξ‖ₑ := fun m ↦ by
      rw [← lintegral_const_mul' _ _ eNorm_ne_top]
      refine lintegral_congr fun ξ ↦ ?_
      rw [eNorm_mul, smul_eq_mul, eNorm_mul,
        show ‖Complex.exp ((↑(2 * π * ⟪ξ, MeasureTheory.latticeToEuclid m⟫) : ℂ) * Complex.I)‖ₑ = 1
          by rw [← ofReal_norm, Complex.norm_exp_ofReal_mul_I, ENNReal.ofReal_one], one_mul]
    simp_rw [hnorm_term, ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_ hFg_int.2.ne
    have hs := summable_norm_etaCheck_lattice n x
    have hlt : (∑' m : Fin n → ℤ, ‖etaCheck n (x - MeasureTheory.latticeToEuclid m)‖ₑ) < ⊤ := by
      have heq : (∑' m : Fin n → ℤ, ‖etaCheck n (x - MeasureTheory.latticeToEuclid m)‖ₑ) =
          ENNReal.ofReal
            (∑' m : Fin n → ℤ, ‖etaCheck n (x - MeasureTheory.latticeToEuclid m)‖) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs]
        exact tsum_congr fun _ ↦ (ofReal_norm _).symm
      rw [heq]; exact ENNReal.ofReal_lt_top
    exact hlt.ne

/-- Fourier transform of `thetaCheck n` equals the product bump `ξ ↦ ∏ l, theta1S (ξ_l)`. -/
private lemma fourier_thetaCheck (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    𝓕 (thetaCheck n) ξ = ∏ l : Fin n, theta1S (ξ.ofLp l) := by
  rw [Real.fourier_eq']
  have hrew : (fun v : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp ((↑(-2 * π * ⟪v, ξ⟫) : ℂ) * Complex.I) • thetaCheck n v) =
      fun v ↦ ∏ l : Fin n,
        (Complex.exp ((↑(-2 * π * (v.ofLp l * ξ.ofLp l)) : ℂ) * Complex.I) *
          thetaCheck1S (v.ofLp l)) := by
    funext v
    rw [smul_eq_mul, thetaCheck_def, Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 2
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.mul_sum, Finset.sum_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hrew, integral_euclid_prod
    (fun l u ↦ Complex.exp ((↑(-2 * π * (u * ξ.ofLp l)) : ℂ) * Complex.I) * thetaCheck1S u)]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  have h1 := congrArg (fun f : 𝓢(ℝ, ℂ) ↦ f (ξ.ofLp l))
    (FourierTransform.fourier_fourierInv_eq (E := 𝓢(ℝ, ℂ)) (F := 𝓢(ℝ, ℂ)) theta1S)
  rw [← h1, SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, thetaCheck1S]
  congr 2; push_cast; ring

public section

/-- Shannon reproducing formula for `thetaCheck n`. -/
theorem thetaCheck_shannon (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    thetaCheck n x = ∑' m : Fin n → ℤ,
      thetaCheck n (MeasureTheory.latticeToEuclid m) *
        etaCheck n (x - MeasureTheory.latticeToEuclid m) := by
  have hF_eq : 𝓕 (thetaCheck n) = fun ξ ↦ ∏ l : Fin n, theta1S (ξ.ofLp l) :=
    funext (fourier_thetaCheck n)
  have hF_int : Integrable (𝓕 (thetaCheck n)) := by
    rw [hF_eq]
    have hcont : Continuous
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ∏ l : Fin n, theta1S (ξ.ofLp l)) := by
      have h1 : Continuous theta1S := theta1S.continuous
      fun_prop
    have hsupp : ∀ ξ : EuclideanSpace ℝ (Fin n),
        ξ ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ)) →
          ∏ l : Fin n, theta1S (ξ.ofLp l) = 0 := fun ξ hξ ↦ by
      simp only [mem_closedBall, dist_zero_right, not_le] at hξ
      have hex : ∃ l : Fin n, 3 / 8 ≤ |ξ.ofLp l| := by
        by_contra hall
        push Not at hall
        have hsq : ‖ξ‖ ^ 2 ≤ (√(n : ℝ)) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg n)]
          calc
            ∑ l : Fin n, ‖ξ.ofLp l‖ ^ 2 ≤ ∑ _l : Fin n, (1 : ℝ) :=
              Finset.sum_le_sum fun l _ ↦ by
                rw [Real.norm_eq_abs]; nlinarith [hall l, abs_nonneg (ξ.ofLp l)]
            _ = (n : ℝ) := by simp
        nlinarith [norm_nonneg ξ, Real.sqrt_nonneg (n : ℝ)]
      obtain ⟨l, hl⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ l) (theta1S_eq_zero hl)
    have hind : Set.indicator (closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ)))
        (fun ξ ↦ ∏ l : Fin n, theta1S (ξ.ofLp l)) = fun ξ ↦ ∏ l : Fin n, theta1S (ξ.ofLp l) := by
      funext ξ
      by_cases hξ : ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ))
      · simp [hξ]
      · simp [hξ, hsupp ξ hξ]
    have h1 := (hcont.continuousOn.integrableOn_compact (μ := volume)
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ)))).integrable_indicator
      measurableSet_closedBall
    rwa [hind] at h1
  refine shannon_reproducing (continuous_thetaCheck n) (integrable_thetaCheck n) hF_int ?_ x
  intro ξ ⟨l, hl⟩
  rw [fourier_thetaCheck]
  exact Finset.prod_eq_zero (Finset.mem_univ l) (theta1S_eq_zero hl.le)

/-- Shannon reproducing formula for the Poisson-convolved kernel `P_t * thetaCheck n` (`t > 0`). -/
theorem poissonConv_thetaCheck_shannon (n : ℕ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∫ y : EuclideanSpace ℝ (Fin n),
        (contPoissonKernel n t (x - y) : ℂ) * thetaCheck n y) =
      ∑' m : Fin n → ℤ,
        (∫ y : EuclideanSpace ℝ (Fin n),
          (contPoissonKernel n t (MeasureTheory.latticeToEuclid m - y) : ℂ) * thetaCheck n y) *
          etaCheck n (x - MeasureTheory.latticeToEuclid m) := by
  set g : EuclideanSpace ℝ (Fin n) → ℂ := fun z ↦
    ∫ y : EuclideanSpace ℝ (Fin n), (contPoissonKernel n t (z - y) : ℂ) * thetaCheck n y
  obtain ⟨C₀, hC₀_pos, hθ0⟩ := exists_norm_thetaCheck_le n 0
  have hθ_bdd : ∀ y, ‖thetaCheck n y‖ ≤ C₀ := fun y ↦ by simpa using hθ0 y
  have hg_cont : Continuous g := by
    have hrew : g = fun z ↦
        ∫ u : EuclideanSpace ℝ (Fin n), (contPoissonKernel n t u : ℂ) * thetaCheck n (z - u) := by
      funext z
      dsimp only [g]
      have h1 := integral_sub_left_eq_self (μ := volume)
        (fun u ↦ (contPoissonKernel n t u : ℂ) * thetaCheck n (z - u)) z
      simpa using h1
    rw [hrew]
    refine continuous_of_dominated
      (bound := fun u ↦ contPoissonKernel n t u * C₀) ?_ ?_
      ((integrable_contPoissonKernel n ht).mul_const C₀) ?_
    · intro z
      have hc : Continuous (fun u ↦ thetaCheck n (z - u)) :=
        (continuous_thetaCheck n).comp (continuous_const.sub continuous_id)
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (integrable_contPoissonKernel n ht).aestronglyMeasurable).mul hc.aestronglyMeasurable
    · intro z
      refine Filter.Eventually.of_forall fun u ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (contPoissonKernel_nonneg n ht.le u)]
      exact mul_le_mul_of_nonneg_left (hθ_bdd _) (contPoissonKernel_nonneg n ht.le u)
    · refine Filter.Eventually.of_forall fun u ↦ ?_
      exact continuous_const.mul
        ((continuous_thetaCheck n).comp (continuous_id.sub continuous_const))
  have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (contPoissonKernel n t (p.1 - p.2) : ℂ) * thetaCheck n p.2) (volume.prod volume) := by
    have hmp := measurePreserving_sub_prod
      (volume : Measure (EuclideanSpace ℝ (Fin n))) volume
    have hdom : Integrable ((fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        contPoissonKernel n t q.1 * ‖thetaCheck n q.2‖) ∘ fun p ↦ (p.1 - p.2, p.2))
        (volume.prod volume) :=
      hmp.integrable_comp_of_integrable
        ((integrable_contPoissonKernel n ht).mul_prod (integrable_thetaCheck n).norm)
    have hmeas : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          (contPoissonKernel n t (p.1 - p.2) : ℂ) * thetaCheck n p.2) (volume.prod volume) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((integrable_contPoissonKernel n ht).aestronglyMeasurable.comp_fst.comp_measurePreserving
          hmp)).mul (continuous_thetaCheck n).aestronglyMeasurable.comp_snd
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (contPoissonKernel_nonneg n ht.le _)]
  have hg_int : Integrable g := hprod_int.integral_prod_left
  have hFg_eq : ∀ ξ : EuclideanSpace ℝ (Fin n),
      𝓕 g ξ = 𝓕 (fun u : EuclideanSpace ℝ (Fin n) ↦ (contPoissonKernel n t u : ℂ)) ξ *
        𝓕 (thetaCheck n) ξ := fun ξ ↦ by
    rw [Real.fourier_eq', Real.fourier_eq', Real.fourier_eq']
    have h1 : ∫ v : EuclideanSpace ℝ (Fin n),
        Complex.exp ((↑(-2 * π * ⟪v, ξ⟫) : ℂ) * Complex.I) • g v =
        ∫ v, ∫ y, Complex.exp ((↑(-2 * π * ⟪v, ξ⟫) : ℂ) * Complex.I) *
          ((contPoissonKernel n t (v - y) : ℂ) * thetaCheck n y) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
      simp only [g, smul_eq_mul, integral_const_mul]
    rw [h1]
    have hprod_F : Integrable (Function.uncurry fun v y : EuclideanSpace ℝ (Fin n) ↦
        Complex.exp ((↑(-2 * π * ⟪v, ξ⟫) : ℂ) * Complex.I) *
          ((contPoissonKernel n t (v - y) : ℂ) * thetaCheck n y)) (volume.prod volume) := by
      have hc : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          Complex.exp ((↑(-2 * π * ⟪p.1, ξ⟫) : ℂ) * Complex.I)) := by fun_prop
      refine hprod_int.norm.mono' (hc.aestronglyMeasurable.mul hprod_int.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only [Function.uncurry]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [integral_integral_swap hprod_F]
    have hshift : ∀ y : EuclideanSpace ℝ (Fin n),
        ∫ v : EuclideanSpace ℝ (Fin n),
          Complex.exp ((↑(-2 * π * ⟪v, ξ⟫) : ℂ) * Complex.I) *
            ((contPoissonKernel n t (v - y) : ℂ) * thetaCheck n y) =
          (∫ u : EuclideanSpace ℝ (Fin n),
            Complex.exp ((↑(-2 * π * ⟪u, ξ⟫) : ℂ) * Complex.I) • (contPoissonKernel n t u : ℂ)) *
            (Complex.exp ((↑(-2 * π * ⟪y, ξ⟫) : ℂ) * Complex.I) • thetaCheck n y) := fun y ↦ by
      have htr := integral_add_right_eq_self (μ := volume)
        (fun u : EuclideanSpace ℝ (Fin n) ↦
          Complex.exp ((↑(-2 * π * ⟪u, ξ⟫) : ℂ) * Complex.I) *
            ((contPoissonKernel n t (u - y) : ℂ) * thetaCheck n y)) y
      rw [← htr]
      simp only [add_sub_cancel_right, smul_eq_mul, ← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only
      rw [inner_add_left, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]; ring
    simp_rw [hshift, integral_const_mul]
  have hFg_int : Integrable (𝓕 g) := by
    have hP_bdd : ∀ ξ : EuclideanSpace ℝ (Fin n),
        ‖𝓕 (fun u : EuclideanSpace ℝ (Fin n) ↦ (contPoissonKernel n t u : ℂ)) ξ‖ ≤ 1 := fun ξ ↦ by
      calc
        ‖𝓕 (fun u : EuclideanSpace ℝ (Fin n) ↦ (contPoissonKernel n t u : ℂ)) ξ‖
          ≤ ∫ u, ‖(contPoissonKernel n t u : ℂ)‖ := Real.norm_fourier_le_integral_norm _ ξ
        _ = ∫ u, contPoissonKernel n t u := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
            dsimp only
            rw [Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (contPoissonKernel_nonneg n ht.le u)]
        _ = 1 := integral_contPoissonKernel n ht
    have hFθ_cont : Continuous (𝓕 (thetaCheck n)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ (integrable_thetaCheck n)
    have hFθ_int : Integrable (𝓕 (thetaCheck n)) := by
      have hF_eq : 𝓕 (thetaCheck n) = fun ξ ↦ ∏ l : Fin n, theta1S (ξ.ofLp l) :=
        funext (fourier_thetaCheck n)
      have hsupp : ∀ ξ : EuclideanSpace ℝ (Fin n),
          ξ ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ)) →
            𝓕 (thetaCheck n) ξ = 0 := fun ξ hξ ↦ by
        rw [hF_eq]
        simp only [mem_closedBall, dist_zero_right, not_le] at hξ
        have hex : ∃ l : Fin n, 3 / 8 ≤ |ξ.ofLp l| := by
          by_contra hall
          push Not at hall
          have hsq : ‖ξ‖ ^ 2 ≤ (√(n : ℝ)) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg n)]
            calc
              ∑ l : Fin n, ‖ξ.ofLp l‖ ^ 2 ≤ ∑ _l : Fin n, (1 : ℝ) :=
                Finset.sum_le_sum fun l _ ↦ by
                  rw [Real.norm_eq_abs]; nlinarith [hall l, abs_nonneg (ξ.ofLp l)]
              _ = (n : ℝ) := by simp
          nlinarith [norm_nonneg ξ, Real.sqrt_nonneg (n : ℝ)]
        obtain ⟨l, hl⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ l) (theta1S_eq_zero hl)
      have hind : Set.indicator (closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ)))
          (𝓕 (thetaCheck n)) = 𝓕 (thetaCheck n) := by
        funext ξ
        by_cases hξ : ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ))
        · simp [hξ]
        · simp [hξ, hsupp ξ hξ]
      have h1 := (hFθ_cont.continuousOn.integrableOn_compact (μ := volume)
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ)))).integrable_indicator
        measurableSet_closedBall
      rwa [hind] at h1
    have hFg_cont : Continuous (𝓕 g) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hg_int
    refine hFθ_int.norm.mono' hFg_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [hFg_eq ξ, norm_mul]
    exact (mul_le_mul_of_nonneg_right (hP_bdd ξ) (norm_nonneg _)).trans (by rw [one_mul])
  refine shannon_reproducing hg_cont hg_int hFg_int ?_ x
  intro ξ ⟨l, hl⟩
  rw [hFg_eq ξ, fourier_thetaCheck, Finset.prod_eq_zero (Finset.mem_univ l) (theta1S_eq_zero hl.le),
    mul_zero]

end

end PaperLib
