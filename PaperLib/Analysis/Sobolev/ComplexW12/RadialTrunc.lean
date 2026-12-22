module

public import PaperLib.Analysis.Sobolev.ComplexW12.ChainRule
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Complex Radial Truncation on `W^{1,2}(Ω; ℂ)`

This module develops the complex radial truncation `P(z) = (1 ∧ |z|) sgn(z)` onto the closed unit
disk in `ℂ`, its smooth `U(1)`-equivariant approximations
`F_n(z) = z / (1 + ‖z‖^(2(n+1)))^(1/(2(n+1)))`, the resulting radial truncation operator
`TauCeti.W12Complex.radialTrunc` on `W^{1,2}(Ω, μ; ℂ)`, preservation of Dirichlet/mixed boundary
subspaces, the real-matrix accretive ellipticity inequality, and compatibility with the bounded
Lipschitz domain boundary trace.

## Main declarations

* `TauCeti.complexRadialTrunc`, `TauCeti.radialTruncApprox`, `TauCeti.complexRadialTruncDeriv`,
  `TauCeti.complexRadialTruncDeriv_mul_I`, `TauCeti.re_star_complexRadialTruncDeriv_mul_sub_nonneg`,
  `TauCeti.radialTruncGradRe`, `TauCeti.radialTruncGradIm`,
  `TauCeti.inner_accretive_radialTrunc_nonneg`.
* `TauCeti.W12Complex.radialTruncApproxComp`, `TauCeti.radial_grad_ae_eq_zero_on_unit_circle_w1p`,
  `TauCeti.exists_radialTrunc`, `TauCeti.W12Complex.radialTrunc`,
  `TauCeti.W12Complex.value_radialTrunc_ae`, `TauCeti.W12Complex.gradRe_radialTrunc_ae`,
  `TauCeti.W12Complex.gradIm_radialTrunc_ae`, `TauCeti.W12Complex.tendsto_radialTruncApproxComp`,
  `TauCeti.W12Complex.radialTrunc_mem_w12ZeroSubmodule`,
  `TauCeti.W12Complex.radialTrunc_mem_mixedSubmodule`,
  `TauCeti.W12Complex.inner_accretive_grad_sub_radialTrunc_nonneg_ae`.
* `TauCeti.W12Complex.frontierTrace`, `TauCeti.W12Complex.frontierTrace_contDiffComp_ae`,
  `TauCeti.W12Complex.frontierTrace_radialTrunc_ae`.

## References

* Jay Gopalakrishnan, Michael Neunteufel, *Guided modes of helical waveguides*, arXiv:2506.03276
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Complex radial truncation and smooth `U(1)`-equivariant approximations -/

section ComplexRadialTruncScalar

/-- Complex radial truncation `P(z) = (1 ∧ |z|) sgn(z)` onto the closed unit disk in `ℂ`. -/
def complexRadialTrunc (z : ℂ) : ℂ :=
  if ‖z‖ ≤ 1 then z else z / (‖z‖ : ℂ)

theorem complexRadialTrunc_def (z : ℂ) :
    complexRadialTrunc z = if ‖z‖ ≤ 1 then z else z / (‖z‖ : ℂ) := rfl

@[simp, grind =]
theorem complexRadialTrunc_zero : complexRadialTrunc 0 = 0 := by simp [complexRadialTrunc_def]

theorem complexRadialTrunc_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) :
    complexRadialTrunc z = z := by simp [complexRadialTrunc_def, hz]

theorem complexRadialTrunc_of_one_lt_norm {z : ℂ} (hz : 1 < ‖z‖) :
    complexRadialTrunc z = z / (‖z‖ : ℂ) := by simp [complexRadialTrunc_def, not_le.mpr hz]

/-- Radial truncation maps every complex number into the closed unit disk. -/
theorem norm_complexRadialTrunc_le_one (z : ℂ) : ‖complexRadialTrunc z‖ ≤ 1 := by
  by_cases hz : ‖z‖ ≤ 1
  · rwa [complexRadialTrunc_of_norm_le_one hz]
  · have hpos : 0 < ‖z‖ := by linarith [not_le.mp hz]
    rw [complexRadialTrunc_of_one_lt_norm (not_le.mp hz), norm_div, Complex.norm_real,
      Real.norm_of_nonneg hpos.le, div_self hpos.ne']

/-- Radial truncation contracts modulus: `‖P(z)‖ ≤ ‖z‖`. -/
theorem norm_complexRadialTrunc_le (z : ℂ) : ‖complexRadialTrunc z‖ ≤ ‖z‖ := by
  by_cases hz : ‖z‖ ≤ 1
  · rw [complexRadialTrunc_of_norm_le_one hz]
  · exact (norm_complexRadialTrunc_le_one z).trans (le_of_not_ge hz)

/-- Smooth `U(1)`-equivariant radial approximation
`F_n(z) = z / (1 + ‖z‖^(2(n+1)))^(1/(2(n+1)))` for `n : ℕ`. -/
def radialTruncApprox (n : ℕ) (z : ℂ) : ℂ :=
  ((1 + ‖z‖ ^ (2 * (n + 1))) ^ (-((2 * (n + 1) : ℝ)⁻¹)) : ℝ) • z

theorem radialTruncApprox_def (n : ℕ) (z : ℂ) :
    radialTruncApprox n z =
      ((1 + ‖z‖ ^ (2 * (n + 1))) ^ (-((2 * (n + 1) : ℝ)⁻¹)) : ℝ) • z := rfl

@[simp, grind =]
theorem radialTruncApprox_zero (n : ℕ) : radialTruncApprox n 0 = 0 := by
  simp [radialTruncApprox_def]

private def radialWeight (n : ℕ) (s : ℝ) : ℝ :=
  (1 + s ^ (n + 1)) ^ (-((2 * (n + 1) : ℝ)⁻¹))

private lemma radialWeight_base_pos (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 < 1 + s ^ (n + 1) := by
  linarith [pow_nonneg hs (n + 1)]

private lemma radialTruncApprox_eq_radialWeight (n : ℕ) (z : ℂ) :
    radialTruncApprox n z = radialWeight n (‖z‖ ^ 2) • z := by
  rw [radialTruncApprox_def, radialWeight, ← pow_mul]

private lemma radialWeight_pos (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 < radialWeight n s :=
  Real.rpow_pos_of_pos (radialWeight_base_pos n hs) _

private lemma radialWeight_le_one (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : radialWeight n s ≤ 1 := by
  rw [radialWeight]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [pow_nonneg hs (n + 1)])
    (neg_nonpos.mpr (by positivity))

private lemma norm_radialTruncApprox_le (n : ℕ) (z : ℂ) : ‖radialTruncApprox n z‖ ≤ ‖z‖ := by
  rw [radialTruncApprox_eq_radialWeight, norm_smul,
    Real.norm_of_nonneg (radialWeight_pos n (sq_nonneg _)).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (radialWeight_le_one n (sq_nonneg _))

private lemma tendsto_two_rpow_neg_inv :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-((2 * ((n : ℝ) + 1))⁻¹))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (2 : ℝ) * ((n : ℝ) + 1)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop zero_lt_two
  have hexp : Tendsto (fun n : ℕ ↦ -((2 * ((n : ℝ) + 1))⁻¹)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp h1).neg
  simpa [Function.comp_def] using
    (Real.continuousAt_const_rpow (a := (2 : ℝ)) two_ne_zero).tendsto.comp hexp

private lemma hasDerivAt_radialWeight (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (radialWeight n)
      (-((2 : ℝ)⁻¹) * s ^ n * (1 + s ^ (n + 1)) ^ (-((2 * (n + 1) : ℝ)⁻¹) - 1)) s := by
  have hb : 0 < 1 + s ^ (n + 1) := radialWeight_base_pos n hs
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ (n + 1)) ((n + 1 : ℝ) * s ^ n) s := by
    simpa [Nat.cast_add, Nat.cast_one] using (hasDerivAt_pow (n + 1) s).const_add 1
  refine ((Real.hasDerivAt_rpow_const (p := -((2 * (n + 1) : ℝ)⁻¹)) (Or.inl hb.ne')).comp s
    h1).congr_deriv ?_
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn1]

private lemma radialWeight_add_two_mul_deriv (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    radialWeight n s +
        2 * s * (-((2 : ℝ)⁻¹) * s ^ n * (1 + s ^ (n + 1)) ^ (-((2 * (n + 1) : ℝ)⁻¹) - 1)) =
      (1 + s ^ (n + 1)) ^ (-((2 * (n + 1) : ℝ)⁻¹) - 1) := by
  have hb : 0 < 1 + s ^ (n + 1) := radialWeight_base_pos n hs
  have hsplit : radialWeight n s =
      (1 + s ^ (n + 1)) * (1 + s ^ (n + 1)) ^ (-((2 * (n + 1) : ℝ)⁻¹) - 1) := by
    rw [radialWeight, ← Real.rpow_one_add' hb.le (by
      have : (0 : ℝ) < (2 * (n + 1) : ℝ)⁻¹ := by positivity
      linarith)]
    congr 1; ring
  rw [hsplit]
  have hpow : s * s ^ n = s ^ (n + 1) := by rw [pow_succ']
  calc _ = ((1 + s ^ (n + 1)) - s * s ^ n) *
        (1 + s ^ (n + 1)) ^ (-((2 * (n + 1) : ℝ)⁻¹) - 1) := by ring
    _ = _ := by rw [hpow]; ring

private def radialTruncApproxDeriv (n : ℕ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  let s := ‖z‖ ^ 2
  let a := radialWeight n s
  let b := -((2 : ℝ)⁻¹) * s ^ n * (1 + s ^ (n + 1)) ^ (-((2 * (n + 1) : ℝ)⁻¹) - 1)
  a • ContinuousLinearMap.id ℝ ℂ + (2 * b) • (innerSL ℝ z).smulRight z

private lemma hasFDerivAt_norm_sq_complex (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
  have h := ((contDiff_norm_sq ℝ (E := ℂ)).differentiable (by simp : (⊤ : ℕ∞ω) ≠ 0) z).hasFDerivAt
  rw [fderiv_norm_sq_apply] at h
  exact h.congr_fderiv (by ext w; simp; ring)

private lemma hasFDerivAt_radialTruncApprox (n : ℕ) (z : ℂ) :
    HasFDerivAt (radialTruncApprox n) (radialTruncApproxDeriv n z) z := by
  have hweight : HasFDerivAt (fun w : ℂ ↦ radialWeight n (‖w‖ ^ 2))
      ((-((2 : ℝ)⁻¹) * (‖z‖ ^ 2) ^ n *
          (1 + (‖z‖ ^ 2) ^ (n + 1)) ^ (-((2 * (n + 1) : ℝ)⁻¹) - 1)) •
        ((2 : ℝ) • innerSL ℝ z)) z := by
    simpa only [Function.comp_def] using
      (hasDerivAt_radialWeight n (sq_nonneg ‖z‖)).comp_hasFDerivAt z (hasFDerivAt_norm_sq_complex z)
  have hsmul : HasFDerivAt (radialTruncApprox n) _ z :=
    (hweight.smul (hasFDerivAt_id z)).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ radialTruncApprox_eq_radialWeight n w)
  refine hsmul.congr_fderiv ?_
  ext w
  simp only [radialTruncApproxDeriv, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, id_eq]
  congr 1; rw [smul_smul, smul_smul]; congr 1; ring

/-- `radialTruncApprox n` is `C^∞` on `ℂ`. -/
theorem contDiff_radialTruncApprox (n : ℕ) : ContDiff ℝ ∞ (radialTruncApprox n) := by
  have hbase : ContDiff ℝ ∞ (fun z : ℂ ↦ 1 + (‖z‖ ^ 2) ^ (n + 1)) :=
    contDiff_const.add ((contDiff_norm_sq ℝ).pow (n + 1))
  have hw : ContDiff ℝ ∞ (fun z : ℂ ↦ radialWeight n (‖z‖ ^ 2)) :=
    hbase.rpow_const_of_ne fun z ↦ (radialWeight_base_pos n (sq_nonneg ‖z‖)).ne'
  rw [show radialTruncApprox n = fun z ↦ radialWeight n (‖z‖ ^ 2) • z from
    funext (radialTruncApprox_eq_radialWeight n)]
  exact hw.smul contDiff_id

/-- Exact directional bound `‖DF_n(z)(w)‖ ≤ ‖w‖` for all `z, w : ℂ`. -/
theorem norm_fderiv_radialTruncApprox_apply_le (n : ℕ) (z w : ℂ) :
    ‖fderiv ℝ (radialTruncApprox n) z w‖ ≤ ‖w‖ := by
  rw [(hasFDerivAt_radialTruncApprox n z).fderiv]
  set s := ‖z‖ ^ 2; have hs : 0 ≤ s := sq_nonneg ‖z‖
  set a := radialWeight n s
  set b := -((2 : ℝ)⁻¹) * s ^ n * (1 + s ^ (n + 1)) ^ (-((2 * (n + 1) : ℝ)⁻¹) - 1)
  have ha_pos : 0 < a := radialWeight_pos n hs
  have ha_le : a ≤ 1 := radialWeight_le_one n hs
  have hrad_pos : 0 < a + 2 * s * b := by
    rw [radialWeight_add_two_mul_deriv n hs]
    exact Real.rpow_pos_of_pos (radialWeight_base_pos n hs) _
  have hb_nonpos : b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_nonneg hs n))
    (Real.rpow_nonneg (radialWeight_base_pos n hs).le _)
  have hrad_le_a : a + 2 * s * b ≤ a := by nlinarith
  have hsq : ‖radialTruncApproxDeriv n z w‖ ^ 2 ≤ a ^ 2 * ‖w‖ ^ 2 := by
    simp only [radialTruncApproxDeriv, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply]
    change ‖a • w + (2 * b) • (⟪z, w⟫_ℝ • z)‖ ^ 2 ≤ a ^ 2 * ‖w‖ ^ 2
    rw [smul_smul, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, sq_abs, sq_abs,
      real_inner_comm w z]
    have hterm : 2 * (a * (2 * b * ⟪z, w⟫_ℝ * ⟪z, w⟫_ℝ)) + (2 * b * ⟪z, w⟫_ℝ) ^ 2 * s ≤ 0 := by
      by_cases hs0 : s = 0
      · have hz0 : z = 0 := norm_eq_zero.mp (by nlinarith)
        subst hz0; simp
      · rw [show 2 * (a * (2 * b * ⟪z, w⟫_ℝ * ⟪z, w⟫_ℝ)) + (2 * b * ⟪z, w⟫_ℝ) ^ 2 * s =
            ((a + 2 * s * b) ^ 2 - a ^ 2) * (⟪z, w⟫_ℝ ^ 2 / s) by field_simp [hs0]; ring]
        exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (div_nonneg (sq_nonneg _) hs)
    have hcomm : ⟪w, z⟫_ℝ = ⟪z, w⟫_ℝ := real_inner_comm z w
    rw [hcomm]; change a ^ 2 * ‖w‖ ^ 2 + 2 * (a * (2 * b * ⟪z, w⟫_ℝ * ⟪z, w⟫_ℝ)) +
        (2 * b * ⟪z, w⟫_ℝ) ^ 2 * s ≤ a ^ 2 * ‖w‖ ^ 2
    linarith
  have hle : ‖radialTruncApproxDeriv n z w‖ ^ 2 ≤ ‖w‖ ^ 2 :=
    hsq.trans (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith))
  nlinarith [norm_nonneg (radialTruncApproxDeriv n z w), norm_nonneg w]

theorem norm_fderiv_radialTruncApprox_le_one (n : ℕ) (z : ℂ) :
    ‖fderiv ℝ (radialTruncApprox n) z‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
    simpa only [one_mul] using norm_fderiv_radialTruncApprox_apply_le n z w

theorem lipschitzWith_radialTruncApprox (n : ℕ) : LipschitzWith 1 (radialTruncApprox n) :=
  lipschitzWith_of_nnNorm_fderiv_le (fun z ↦ (hasFDerivAt_radialTruncApprox n z).differentiableAt)
    (fun z ↦ by rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]; exact
      norm_fderiv_radialTruncApprox_le_one n z)

/-- `U(1)`-equivariance of the differential: `DF_n(z)(i z) = i F_n(z)`. -/
theorem fderiv_radialTruncApprox_mul_I (n : ℕ) (z : ℂ) :
    fderiv ℝ (radialTruncApprox n) z (Complex.I * z) = Complex.I * radialTruncApprox n z := by
  rw [(hasFDerivAt_radialTruncApprox n z).fderiv, radialTruncApprox_eq_radialWeight]
  have horth : ⟪z, Complex.I * z⟫_ℝ = 0 := by rw [Complex.inner]; simp; ring
  simp only [radialTruncApproxDeriv, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    horth, zero_smul, smul_zero, add_zero, Complex.real_smul]
  ring

private lemma tendsto_radialWeight_of_le_one {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Tendsto (fun n : ℕ ↦ radialWeight n s) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_two_rpow_neg_inv tendsto_const_nhds
    (fun n ↦ Real.rpow_le_rpow_of_nonpos (radialWeight_base_pos n hs0)
      (by linarith [pow_le_one₀ hs0 hs1 (n := n + 1)]) (neg_nonpos.mpr (by positivity)))
    (fun n ↦ radialWeight_le_one n hs0)

private lemma tendsto_radialWeight_of_one_lt {r : ℝ} (hr : 1 < r) :
    Tendsto (fun n : ℕ ↦ radialWeight n (r ^ 2)) atTop (𝓝 r⁻¹) := by
  have hpos : 0 < r := zero_lt_one.trans hr
  have hrew : ∀ n : ℕ, radialWeight n (r ^ 2) = r⁻¹ * radialWeight n ((r ^ 2)⁻¹) := fun n ↦ by
    rw [radialWeight, radialWeight]
    have hfac : 1 + (r ^ 2) ^ (n + 1) = (r ^ 2) ^ (n + 1) * (1 + ((r ^ 2)⁻¹) ^ (n + 1)) := by
      rw [mul_add, mul_one, ← mul_pow, mul_inv_cancel₀ (pow_pos hpos 2).ne', one_pow, add_comm]
    rw [hfac, Real.mul_rpow (by positivity) (by positivity)]
    congr 1; rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    have hm : (0 : ℝ) < 2 * (n + 1 : ℝ) := by positivity
    rw [show ((2 * (n + 1) : ℕ) : ℝ) * -((2 * (n + 1) : ℝ)⁻¹) = -1 by
      push_cast; field_simp [hm.ne'], Real.rpow_neg_one]
  simp_rw [hrew]
  simpa using (tendsto_radialWeight_of_le_one (by positivity)
    (inv_le_one_of_one_le₀ (by nlinarith))).const_mul r⁻¹

/-- Pointwise convergence `F_n(z) → complexRadialTrunc z` as `n → ∞`. -/
theorem tendsto_radialTruncApprox (z : ℂ) :
    Tendsto (fun n ↦ radialTruncApprox n z) atTop (𝓝 (complexRadialTrunc z)) := by
  by_cases hz : ‖z‖ ≤ 1
  · rw [complexRadialTrunc_of_norm_le_one hz]
    simpa [radialTruncApprox_eq_radialWeight] using
      (tendsto_radialWeight_of_le_one (sq_nonneg _) (by nlinarith [norm_nonneg z])).smul_const z
  · have hlt : 1 < ‖z‖ := not_le.mp hz
    rw [complexRadialTrunc_of_one_lt_norm hlt,
      show z / (‖z‖ : ℂ) = (‖z‖⁻¹ : ℝ) • z by
        rw [Complex.real_smul, div_eq_inv_mul, Complex.ofReal_inv]]
    simpa [radialTruncApprox_eq_radialWeight] using
      (tendsto_radialWeight_of_one_lt hlt).smul_const z

/-- Limiting differential operator of `complexRadialTrunc` at `z`: identity for `‖z‖ ≤ 1`,
tangential projection `(w - ⟪z, w⟫_ℝ / ‖z‖² • z) / ‖z‖` for `‖z‖ > 1`. -/
def complexRadialTruncDeriv (z : ℂ) : ℂ →L[ℝ] ℂ :=
  if ‖z‖ ≤ 1 then ContinuousLinearMap.id ℝ ℂ
  else (‖z‖⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ ℂ - ((‖z‖ ^ 2)⁻¹ : ℝ) • (innerSL ℝ z).smulRight z)

theorem complexRadialTruncDeriv_def (z : ℂ) :
    complexRadialTruncDeriv z =
      if ‖z‖ ≤ 1 then ContinuousLinearMap.id ℝ ℂ
      else (‖z‖⁻¹ : ℝ) •
        (ContinuousLinearMap.id ℝ ℂ - ((‖z‖ ^ 2)⁻¹ : ℝ) • (innerSL ℝ z).smulRight z) := rfl

/-- `U(1)`-equivariance of `complexRadialTruncDeriv`:
`complexRadialTruncDeriv z (i * z) = i * complexRadialTrunc z`. -/
theorem complexRadialTruncDeriv_mul_I (z : ℂ) :
    complexRadialTruncDeriv z (Complex.I * z) = Complex.I * complexRadialTrunc z := by
  by_cases hz : ‖z‖ ≤ 1
  · simp [complexRadialTruncDeriv_def, complexRadialTrunc_def, hz]
  · have horth : ⟪z, Complex.I * z⟫_ℝ = 0 := by rw [Complex.inner]; simp; ring
    rw [complexRadialTruncDeriv_def, complexRadialTrunc_def, ite_eq_right hz, ite_eq_right hz]
    simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      horth, zero_smul, smul_zero, sub_zero, Complex.real_smul, Complex.ofReal_inv,
      div_eq_inv_mul]
    ring

/-- Pointwise convergence of differentials `DF_n(z)(w) → complexRadialTruncDeriv z w` whenever
`‖z‖ ≠ 1` or `⟪z, w⟫_ℝ = 0`. -/
theorem tendsto_fderiv_radialTruncApprox_apply_of_ne_or_orth {z w : ℂ}
    (hzw : ‖z‖ ≠ 1 ∨ ⟪z, w⟫_ℝ = 0) :
    Tendsto (fun n ↦ fderiv ℝ (radialTruncApprox n) z w) atTop
      (𝓝 (complexRadialTruncDeriv z w)) := by
  have heq : ∀ n, fderiv ℝ (radialTruncApprox n) z w = radialTruncApproxDeriv n z w :=
    fun n ↦ by rw [(hasFDerivAt_radialTruncApprox n z).fderiv]
  simp_rw [heq, radialTruncApproxDeriv, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]
  by_cases hz1 : ‖z‖ = 1
  · have horth : ⟪z, w⟫_ℝ = 0 := hzw.resolve_left (not_not.mpr hz1)
    rw [complexRadialTruncDeriv_def, ite_eq_left hz1.le, ContinuousLinearMap.id_apply]
    simp_rw [horth, zero_smul, smul_zero, add_zero, hz1, one_pow]
    simpa using (tendsto_radialWeight_of_le_one zero_le_one le_rfl).smul_const w
  · rcases lt_or_gt_of_ne hz1 with hlt | hgt
    · rw [complexRadialTruncDeriv_def, ite_eq_left hlt.le, ContinuousLinearMap.id_apply]
      have ha := tendsto_radialWeight_of_le_one (sq_nonneg _) (by nlinarith [norm_nonneg z])
      have hb : Tendsto (fun n : ℕ ↦ 2 * (-((2 : ℝ)⁻¹) * (‖z‖ ^ 2) ^ n *
            (1 + (‖z‖ ^ 2) ^ (n + 1)) ^ (-((2 * (n + 1) : ℝ)⁻¹) - 1))) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun n ↦ (‖z‖ ^ 2) ^ n) (fun n ↦ ?_)
          (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) (by nlinarith [norm_nonneg z]))
        have h1 : 0 ≤ (1 + (‖z‖ ^ 2) ^ (n + 1)) ^ (-((2 * (n + 1) : ℝ)⁻¹) - 1) :=
          Real.rpow_nonneg (radialWeight_base_pos n (sq_nonneg _)).le _
        have h2 : (1 + (‖z‖ ^ 2) ^ (n + 1)) ^ (-((2 * (n + 1) : ℝ)⁻¹) - 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos
            (by linarith [pow_nonneg (sq_nonneg ‖z‖) (n + 1)])
            (by linarith [show (0 : ℝ) ≤ (2 * (n + 1) : ℝ)⁻¹ by positivity])
        rw [Real.norm_eq_abs,
          show 2 * (-((2 : ℝ)⁻¹) * (‖z‖ ^ 2) ^ n *
            (1 + (‖z‖ ^ 2) ^ (n + 1)) ^ (-((2 * (n + 1) : ℝ)⁻¹) - 1)) =
          -((‖z‖ ^ 2) ^ n * (1 + (‖z‖ ^ 2) ^ (n + 1)) ^ (-((2 * (n + 1) : ℝ)⁻¹) - 1)) by ring,
          abs_neg, abs_of_nonneg (mul_nonneg (pow_nonneg (sq_nonneg _) _) h1)]
        exact mul_le_of_le_one_right (pow_nonneg (sq_nonneg _) _) h2
      simpa using (ha.smul_const w).add (hb.smul_const (⟪z, w⟫_ℝ • z))
    · have hs_pos : 0 < ‖z‖ ^ 2 := pow_pos (zero_lt_one.trans hgt) 2
      rw [complexRadialTruncDeriv_def, ite_eq_right (not_le.mpr hgt)]
      have ha := tendsto_radialWeight_of_one_lt hgt
      have hcoeff : ∀ n : ℕ, 2 * (-((2 : ℝ)⁻¹) * (‖z‖ ^ 2) ^ n *
            (1 + (‖z‖ ^ 2) ^ (n + 1)) ^ (-((2 * (n + 1) : ℝ)⁻¹) - 1)) =
          -(‖z‖ ^ 2)⁻¹ * radialWeight n (‖z‖ ^ 2) *
            ((‖z‖ ^ 2) ^ (n + 1) / (1 + (‖z‖ ^ 2) ^ (n + 1))) := fun n ↦ by
        have hb : 0 < 1 + (‖z‖ ^ 2) ^ (n + 1) := radialWeight_base_pos n hs_pos.le
        rw [show (1 + (‖z‖ ^ 2) ^ (n + 1)) ^ (-((2 * (n + 1) : ℝ)⁻¹) - 1) =
          radialWeight n (‖z‖ ^ 2) / (1 + (‖z‖ ^ 2) ^ (n + 1)) by
            rw [radialWeight, Real.rpow_sub hb, Real.rpow_one], pow_succ']
        field_simp [hs_pos.ne', hb.ne']; ring
      have hfrac : Tendsto (fun n : ℕ ↦
          (‖z‖ ^ 2) ^ (n + 1) / (1 + (‖z‖ ^ 2) ^ (n + 1))) atTop (𝓝 1) := by
        have hinv : Tendsto (fun n : ℕ ↦ ((‖z‖ ^ 2)⁻¹) ^ (n + 1)) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
            (inv_lt_one_of_one_lt₀ (by nlinarith))).comp (tendsto_add_atTop_nat 1)
        simp_rw [show ∀ n : ℕ, (‖z‖ ^ 2) ^ (n + 1) / (1 + (‖z‖ ^ 2) ^ (n + 1)) =
          (1 + ((‖z‖ ^ 2)⁻¹) ^ (n + 1))⁻¹ from fun n ↦ by
            have hp : 0 < (‖z‖ ^ 2) ^ (n + 1) := pow_pos hs_pos _
            rw [inv_pow]; field_simp [hp.ne']; ring]
        have hsum := (tendsto_const_nhds (x := (1 : ℝ))).add hinv
        rw [add_zero] at hsum; simpa using hsum.inv₀ one_ne_zero
      have hb : Tendsto (fun n : ℕ ↦ 2 * (-((2 : ℝ)⁻¹) * (‖z‖ ^ 2) ^ n *
            (1 + (‖z‖ ^ 2) ^ (n + 1)) ^ (-((2 * (n + 1) : ℝ)⁻¹) - 1))) atTop
          (𝓝 (-(‖z‖ ^ 2)⁻¹ * ‖z‖⁻¹)) := by
        simp_rw [hcoeff]; simpa using ((ha.const_mul (-(‖z‖ ^ 2)⁻¹)).mul hfrac)
      have hlim := (ha.smul_const w).add (hb.smul_const (⟪z, w⟫_ℝ • z))
      have htarget : ‖z‖⁻¹ • w + (-(‖z‖ ^ 2)⁻¹ * ‖z‖⁻¹) • (⟪z, w⟫_ℝ • z) =
          (‖z‖⁻¹ • (ContinuousLinearMap.id ℝ ℂ -
            (‖z‖ ^ 2)⁻¹ • (innerSL ℝ z).smulRight z)) w := by
        simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
        rw [smul_sub, sub_eq_add_neg, smul_smul, smul_smul, smul_smul, ← neg_smul]; congr 2; ring
      rwa [htarget] at hlim

theorem tendsto_fderiv_radialTruncApprox_apply {z : ℂ} (hz1 : ‖z‖ ≠ 1) (w : ℂ) :
    Tendsto (fun n ↦ fderiv ℝ (radialTruncApprox n) z w) atTop
      (𝓝 (complexRadialTruncDeriv z w)) :=
  tendsto_fderiv_radialTruncApprox_apply_of_ne_or_orth (Or.inl hz1)

theorem norm_complexRadialTruncDeriv_apply_le (z w : ℂ) :
    ‖complexRadialTruncDeriv z w‖ ≤ ‖w‖ := by
  by_cases hz : ‖z‖ ≤ 1
  · simp [complexRadialTruncDeriv_def, hz]
  · exact le_of_tendsto (tendsto_fderiv_radialTruncApprox_apply (ne_of_gt (not_le.mp hz)) w).norm
      (Eventually.of_forall fun n ↦ norm_fderiv_radialTruncApprox_apply_le n z w)

/-- Pointwise Hermitian inequality for `complexRadialTruncDeriv`:
`0 ≤ (star (P'(z) w) * (w - P'(z) w)).re` for all `z, w : ℂ`. -/
theorem re_star_complexRadialTruncDeriv_mul_sub_nonneg (z w : ℂ) :
    0 ≤ (star (complexRadialTruncDeriv z w) * (w - complexRadialTruncDeriv z w)).re := by
  by_cases hz : ‖z‖ ≤ 1
  · simp [complexRadialTruncDeriv_def, hz]
  · set r := ‖z‖
    have hgt : 1 < r := not_le.mp hz
    have hpos : 0 < r := zero_lt_one.trans hgt
    have hr2 : r ^ 2 = ⟪z, z⟫_ℝ := (real_inner_self_eq_norm_sq z).symm
    set t := w - ((r ^ 2)⁻¹ * ⟪z, w⟫_ℝ) • z
    have ht_orth : ⟪t, z⟫_ℝ = 0 := by
      simp only [t, inner_sub_left, real_inner_smul_left, ← hr2, real_inner_comm w z]
      field_simp [hpos.ne']
      ring
    have hP : complexRadialTruncDeriv z w = r⁻¹ • t := by
      rw [complexRadialTruncDeriv_def, ite_eq_right hz]
      simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        t, smul_smul, r]
    have hsub : w - complexRadialTruncDeriv z w =
        (1 - r⁻¹) • t + ((r ^ 2)⁻¹ * ⟪z, w⟫_ℝ) • z := by
      rw [hP, sub_smul, one_smul]
      simp only [t]; abel
    have hre : (star (complexRadialTruncDeriv z w) * (w - complexRadialTruncDeriv z w)).re =
        ⟪complexRadialTruncDeriv z w, w - complexRadialTruncDeriv z w⟫_ℝ := by
      rw [Complex.inner, Complex.star_def]
      simp [Complex.mul_re]; ring
    rw [hre, hsub, hP, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_left, ht_orth, mul_zero, mul_zero, add_zero,
      real_inner_self_eq_norm_sq]
    have h1r : 0 ≤ 1 - r⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hgt.le)
    positivity

/-- Limiting real gradient expression for `complexRadialTrunc ∘ u`. -/
def radialTruncGradRe {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (z : ℂ) (g₁ g₂ : E) : E :=
  if ‖z‖ ≤ 1 then g₁
  else ‖z‖⁻¹ • (g₁ - (‖z‖ ^ 2)⁻¹ • (z.re • (z.re • g₁ + z.im • g₂)))

/-- Limiting imaginary gradient expression for `complexRadialTrunc ∘ u`. -/
def radialTruncGradIm {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (z : ℂ) (g₁ g₂ : E) : E :=
  if ‖z‖ ≤ 1 then g₂
  else ‖z‖⁻¹ • (g₂ - (‖z‖ ^ 2)⁻¹ • (z.im • (z.re • g₁ + z.im • g₂)))

theorem radialTruncGradRe_def {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (z : ℂ) (g₁ g₂ : E) :
    radialTruncGradRe z g₁ g₂ =
      if ‖z‖ ≤ 1 then g₁
      else ‖z‖⁻¹ • (g₁ - (‖z‖ ^ 2)⁻¹ • (z.re • (z.re • g₁ + z.im • g₂))) := rfl

theorem radialTruncGradIm_def {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (z : ℂ) (g₁ g₂ : E) :
    radialTruncGradIm z g₁ g₂ =
      if ‖z‖ ≤ 1 then g₂
      else ‖z‖⁻¹ • (g₂ - (‖z‖ ^ 2)⁻¹ • (z.im • (z.re • g₁ + z.im • g₂))) := rfl

/-- Pointwise accretive operator inequality for complex radial truncation (no symmetry needed). -/
theorem inner_accretive_radialTrunc_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A : E →L[ℝ] E} (hA : ∀ v : E, 0 ≤ ⟪A v, v⟫_ℝ)
    (z : ℂ) (g₁ g₂ : E) :
    0 ≤ ⟪A (g₁ - radialTruncGradRe z g₁ g₂), radialTruncGradRe z g₁ g₂⟫_ℝ +
        ⟪A (g₂ - radialTruncGradIm z g₁ g₂), radialTruncGradIm z g₁ g₂⟫_ℝ := by
  by_cases hr : ‖z‖ ≤ 1
  · simp [radialTruncGradRe_def, radialTruncGradIm_def, hr]
  · set r := ‖z‖
    have hgt : 1 < r := not_le.mp hr; have hrpos : 0 < r := zero_lt_one.trans hgt
    have hr2 : r ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [show r ^ 2 = ‖z‖ ^ 2 from rfl, Complex.sq_norm, Complex.normSq_apply]; ring
    have hrr : r ^ 2 ≠ 0 := (pow_pos hrpos 2).ne'
    set v := z.re • g₁ + z.im • g₂; set w := -z.im • g₁ + z.re • g₂
    have hdecomp1 : g₁ = ((r ^ 2)⁻¹ * z.re) • v + (-(r ^ 2)⁻¹ * z.im) • w := by
      rw [show g₁ = ((r ^ 2)⁻¹ * (z.re ^ 2 + z.im ^ 2)) • g₁ by
        rw [← hr2, inv_mul_cancel₀ hrr, one_smul]]
      simp only [v, w, smul_add, smul_smul]; module
    have hdecomp2 : g₂ = ((r ^ 2)⁻¹ * z.im) • v + ((r ^ 2)⁻¹ * z.re) • w := by
      rw [show g₂ = ((r ^ 2)⁻¹ * (z.re ^ 2 + z.im ^ 2)) • g₂ by
        rw [← hr2, inv_mul_cancel₀ hrr, one_smul]]
      simp only [v, w, smul_add, smul_smul]; module
    have hp₁ : radialTruncGradRe z g₁ g₂ = (-(r ^ 3)⁻¹ * z.im) • w := by
      rw [radialTruncGradRe_def, ite_eq_right hr]
      have h1 : g₁ - (r ^ 2)⁻¹ • (z.re • v) = (-(r ^ 2)⁻¹ * z.im) • w := by
        nth_rw 1 [hdecomp1]; simp only [smul_smul]; abel
      change r⁻¹ • (g₁ - (r ^ 2)⁻¹ • (z.re • v)) = _
      rw [h1, smul_smul]; congr 1; field_simp [hrpos.ne']
    have hp₂ : radialTruncGradIm z g₁ g₂ = ((r ^ 3)⁻¹ * z.re) • w := by
      rw [radialTruncGradIm_def, ite_eq_right hr]
      have h2 : g₂ - (r ^ 2)⁻¹ • (z.im • v) = ((r ^ 2)⁻¹ * z.re) • w := by
        nth_rw 1 [hdecomp2]; simp only [smul_smul]; abel
      change r⁻¹ • (g₂ - (r ^ 2)⁻¹ • (z.im • v)) = _
      rw [h2, smul_smul]; congr 1; field_simp [hrpos.ne']
    have hq₁ : g₁ - radialTruncGradRe z g₁ g₂ =
        ((r ^ 2)⁻¹ * z.re) • v + (-(r ^ 2)⁻¹ * (1 - r⁻¹) * z.im) • w := by
      rw [hp₁]; nth_rw 1 [hdecomp1]; rw [add_sub_assoc, ← sub_smul]
      congr 2; field_simp [hrpos.ne']; ring
    have hq₂ : g₂ - radialTruncGradIm z g₁ g₂ =
        ((r ^ 2)⁻¹ * z.im) • v + ((r ^ 2)⁻¹ * (1 - r⁻¹) * z.re) • w := by
      rw [hp₂]; nth_rw 1 [hdecomp2]; rw [add_sub_assoc, ← sub_smul]
      congr 2; field_simp [hrpos.ne']
    rw [hq₁, hq₂, hp₁, hp₂, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right]
    have hsum : (r ^ 2)⁻¹ * z.re * (-(r ^ 3)⁻¹ * z.im * ⟪A v, w⟫_ℝ) +
          -(r ^ 2)⁻¹ * (1 - r⁻¹) * z.im * (-(r ^ 3)⁻¹ * z.im * ⟪A w, w⟫_ℝ) +
        ((r ^ 2)⁻¹ * z.im * ((r ^ 3)⁻¹ * z.re * ⟪A v, w⟫_ℝ) +
          (r ^ 2)⁻¹ * (1 - r⁻¹) * z.re * ((r ^ 3)⁻¹ * z.re * ⟪A w, w⟫_ℝ)) =
        ((r ^ 2)⁻¹ * (r ^ 3)⁻¹ * (1 - r⁻¹) * (z.re ^ 2 + z.im ^ 2)) * ⟪A w, w⟫_ℝ := by ring
    rw [hsum, ← hr2]
    have h1r : 0 ≤ 1 - r⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hgt.le)
    exact mul_nonneg (by positivity) (hA w)

end ComplexRadialTruncScalar

section RadialTrunc

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E}

/-! ### Complex radial truncation on `W^{1,2}(Ω; ℂ)` -/

/-- Smooth `n`-th radial truncation approximation `F_n ∘ u` in `W12Complex mu Omega`. -/
def W12Complex.radialTruncApproxComp (n : ℕ) (u : W12Complex mu Omega) : W12Complex mu Omega :=
  W12Complex.contDiffComp (M := 1) ((contDiff_radialTruncApprox n).of_le (by simp))
    (fun z ↦ by simpa using norm_fderiv_radialTruncApprox_le_one n z)
    (radialTruncApprox_zero n) u

theorem W12Complex.continuous_radialTruncApproxComp (n : ℕ) :
    Continuous (W12Complex.radialTruncApproxComp (mu := mu) (Omega := Omega) n) :=
  W12Complex.continuous_contDiffComp (F := radialTruncApprox n) (M := 1)
    ((contDiff_radialTruncApprox n).of_le (by simp))
    (fun z ↦ by simpa using norm_fderiv_radialTruncApprox_le_one n z)
    (radialTruncApprox_zero n)

private lemma value_radialTruncApproxComp_ae (n : ℕ) (u : W12Complex mu Omega) :
    ∀ᵐ x ∂mu.restrict Omega,
      W12Complex.value (W12Complex.radialTruncApproxComp n u) x =
        radialTruncApprox n (W12Complex.value u x) :=
  W12Complex.value_contDiffComp_ae (M := 1) _ _ _ u

private lemma gradRe_radialTruncApproxComp_ae (n : ℕ) (u : W12Complex mu Omega) :
    ∀ᵐ x ∂mu.restrict Omega,
      W12Complex.gradRe (W12Complex.radialTruncApproxComp n u) x =
        compGradRe (radialTruncApprox n) (W12Complex.value u x)
          (W12Complex.gradRe u x) (W12Complex.gradIm u x) :=
  W12Complex.gradRe_contDiffComp_ae (M := 1) _ _ _ u

private lemma gradIm_radialTruncApproxComp_ae (n : ℕ) (u : W12Complex mu Omega) :
    ∀ᵐ x ∂mu.restrict Omega,
      W12Complex.gradIm (W12Complex.radialTruncApproxComp n u) x =
        compGradIm (radialTruncApprox n) (W12Complex.value u x)
          (W12Complex.gradRe u x) (W12Complex.gradIm u x) :=
  W12Complex.gradIm_contDiffComp_ae (M := 1) _ _ _ u

/-- `W12Complex.radialTruncApproxComp n` preserves `w12ZeroSubmodule`. -/
theorem W12Complex.radialTruncApproxComp_mem_w12ZeroSubmodule (n : ℕ) {u : W12Complex mu Omega}
    (hu : u ∈ w12ZeroSubmodule mu Omega) :
    W12Complex.radialTruncApproxComp n u ∈ w12ZeroSubmodule mu Omega := by
  have hclosed : IsClosed {w : W12Complex mu Omega |
      W12Complex.radialTruncApproxComp n w ∈ w12ZeroSubmodule mu Omega} :=
    w12ZeroSubmodule_isClosed.preimage (W12Complex.continuous_radialTruncApproxComp n)
  have hmem_pair : ∀ (φ₁ φ₂ : 𝓓(Omega, ℝ)),
      W12Complex.radialTruncApproxComp n
        (W12Complex.mk (W1p.ofTestFunctionₗ mu Omega 2 φ₁) (W1p.ofTestFunctionₗ mu Omega 2 φ₂)) ∈
          w12ZeroSubmodule mu Omega := by
    intro φ₁ φ₂
    set K := tsupport (φ₁ : E → ℝ) ∪ tsupport (φ₂ : E → ℝ)
    have hKc : IsCompact K := φ₁.hasCompactSupport.union φ₂.hasCompactSupport
    have hKΩ : K ⊆ (Omega : Set E) := union_subset φ₁.tsupport_subset φ₂.tsupport_subset
    have hval0 : ∀ᵐ x ∂mu.restrict Omega, x ∉ K →
        W12Complex.value (W12Complex.radialTruncApproxComp n
          (W12Complex.mk (W1p.ofTestFunctionₗ mu Omega 2 φ₁)
            (W1p.ofTestFunctionₗ mu Omega 2 φ₂))) x = 0 := by
      filter_upwards [value_radialTruncApproxComp_ae n
          (W12Complex.mk (W1p.ofTestFunctionₗ mu Omega 2 φ₁) (W1p.ofTestFunctionₗ mu Omega 2 φ₂)),
        W12Complex.value_apply_ae
          (W12Complex.mk (W1p.ofTestFunctionₗ mu Omega 2 φ₁) (W1p.ofTestFunctionₗ mu Omega 2 φ₂)),
        W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := Omega) (p := 2) φ₁,
        W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := Omega) (p := 2) φ₂]
        with x hvc hval h1 h2 hxK
      rw [hvc, hval, W12Complex.re_mk, W12Complex.im_mk, h1, h2,
        image_eq_zero_of_notMem_tsupport (fun h ↦ hxK (Or.inl h)),
        image_eq_zero_of_notMem_tsupport (fun h ↦ hxK (Or.inr h))]
      simp
    rw [mem_w12ZeroSubmodule_iff]
    refine ⟨W1p.mem_w1p0Submodule_of_isCompact (p := 2) ENNReal.ofNat_ne_top hKc hKΩ ?_,
      W1p.mem_w1p0Submodule_of_isCompact (p := 2) ENNReal.ofNat_ne_top hKc hKΩ ?_⟩
    · filter_upwards [W12Complex.re_value_apply_ae _, hval0] with x hre hv hxK
      rw [← hre, hv hxK, Complex.zero_re]
    · filter_upwards [W12Complex.im_value_apply_ae _, hval0] with x him hv hxK
      rw [← him, hv hxK, Complex.zero_im]
  have ⟨huRe, huIm⟩ := (mem_w12ZeroSubmodule_iff u).mp hu
  obtain ⟨a₁, ha₁_mem, ha₁⟩ := mem_closure_iff_seq_limit.mp
    (by rwa [← coe_w1p0Submodule] : u.re ∈ closure (Set.range (W1p.ofTestFunctionₗ mu Omega 2)))
  obtain ⟨a₂, ha₂_mem, ha₂⟩ := mem_closure_iff_seq_limit.mp
    (by rwa [← coe_w1p0Submodule] : u.im ∈ closure (Set.range (W1p.ofTestFunctionₗ mu Omega 2)))
  choose φ₁ hφ₁ using ha₁_mem; choose φ₂ hφ₂ using ha₂_mem
  have hlim : Tendsto (fun k ↦ W12Complex.mk (a₁ k) (a₂ k)) atTop (𝓝 u) :=
    W12Complex.tendsto_iff_re_im.mpr ⟨ha₁, ha₂⟩
  exact hclosed.mem_of_tendsto hlim
    (Eventually.of_forall fun k ↦ by rw [← hφ₁ k, ← hφ₂ k]; exact hmem_pair (φ₁ k) (φ₂ k))

/-- `W12Complex.radialTruncApproxComp n` preserves `mixedSubmodule mu Omega Γ₀`. -/
theorem W12Complex.radialTruncApproxComp_mem_mixedSubmodule (n : ℕ) {Γ₀ : Set E}
    {u : W12Complex mu Omega} (hu : u ∈ mixedSubmodule mu Omega Γ₀) :
    W12Complex.radialTruncApproxComp n u ∈ mixedSubmodule mu Omega Γ₀ := by
  have hclosed : IsClosed {w : W12Complex mu Omega |
      W12Complex.radialTruncApproxComp n w ∈ mixedSubmodule mu Omega Γ₀} :=
    (mixedSubmodule_isClosed Γ₀).preimage (W12Complex.continuous_radialTruncApproxComp n)
  have hspan_mem : ∀ w ∈ Submodule.span ℂ (mixedCoreSet mu Omega Γ₀),
      ∃ (φ : E → ℂ) (hφ : ContDiff ℝ ∞ φ) (hcpt : HasCompactSupport φ),
        Disjoint (tsupport φ) Γ₀ ∧
          w = W12Complex.ofSmoothCompactSupport (mu := mu) (Omega := Omega) hφ hcpt := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact hx
    | zero =>
      refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp, W12Complex.ext_value (Lp.ext ?_)⟩
      have hv0 : W12Complex.value (0 : W12Complex mu Omega) = 0 :=
        map_zero (W12Complex.valueL (mu := mu) (Omega := Omega))
      filter_upwards [Lp.coeFn_zero ℂ 2 (mu.restrict Omega),
        W12Complex.value_ofSmoothCompactSupport_ae (mu := mu) (Omega := Omega)
          (φ := (0 : E → ℂ)) contDiff_const HasCompactSupport.zero] with x h0 h1
      rw [hv0, h0, h1]
    | add x y _ _ ihx ihy =>
      obtain ⟨φ₁, hφ₁, hc₁, hd₁, rfl⟩ := ihx; obtain ⟨φ₂, hφ₂, hc₂, hd₂, rfl⟩ := ihy
      refine ⟨φ₁ + φ₂, hφ₁.add hφ₂, hc₁.add hc₂,
        (hd₁.union_left hd₂).mono_left (tsupport_add φ₁ φ₂), W12Complex.ext_value (Lp.ext ?_)⟩
      filter_upwards [Lp.coeFn_add (W12Complex.value _) (W12Complex.value _),
        W12Complex.value_ofSmoothCompactSupport_ae (mu := mu) (Omega := Omega) hφ₁ hc₁,
        W12Complex.value_ofSmoothCompactSupport_ae (mu := mu) (Omega := Omega) hφ₂ hc₂,
        W12Complex.value_ofSmoothCompactSupport_ae (mu := mu) (Omega := Omega)
          (hφ₁.add hφ₂) (hc₁.add hc₂)] with x hadd h1 h2 h12
      rw [← W12Complex.valueL_apply, map_add, W12Complex.valueL_apply, W12Complex.valueL_apply,
        hadd, Pi.add_apply, h1, h2, h12]
    | smul c x _ ihx =>
      obtain ⟨φ, hφ, hc, hd, rfl⟩ := ihx
      refine ⟨fun y ↦ c * φ y, contDiff_const.mul hφ, hc.comp_left (mul_zero c),
        hd.mono_left (tsupport_comp_subset (mul_zero c) φ), W12Complex.ext_value (Lp.ext ?_)⟩
      filter_upwards [Lp.coeFn_smul c (W12Complex.value _),
        W12Complex.value_ofSmoothCompactSupport_ae (mu := mu) (Omega := Omega) hφ hc,
        W12Complex.value_ofSmoothCompactSupport_ae (mu := mu) (Omega := Omega)
          (contDiff_const.mul hφ) (hc.comp_left (mul_zero c))] with x hsm h1 h2
      rw [← W12Complex.valueL_apply, map_smul, W12Complex.valueL_apply, hsm, Pi.smul_apply,
        smul_eq_mul, h1, h2]
  refine closure_minimal (fun w hw ↦ ?_) hclosed hu
  obtain ⟨φ, hφ, hcpt, hdisj, rfl⟩ := hspan_mem w hw
  let ψ : E → ℂ := fun x ↦ radialTruncApprox n (φ x)
  have hψ : ContDiff ℝ ∞ ψ := (contDiff_radialTruncApprox n).comp hφ
  have hψcpt : HasCompactSupport ψ := hcpt.comp_left (radialTruncApprox_zero n)
  have heq : W12Complex.radialTruncApproxComp n
      (W12Complex.ofSmoothCompactSupport (mu := mu) (Omega := Omega) hφ hcpt) =
      W12Complex.ofSmoothCompactSupport (mu := mu) (Omega := Omega) hψ hψcpt := by
    refine W12Complex.ext_value (Lp.ext ?_)
    filter_upwards [value_radialTruncApproxComp_ae n _,
      W12Complex.value_ofSmoothCompactSupport_ae (mu := mu) (Omega := Omega) hφ hcpt,
      W12Complex.value_ofSmoothCompactSupport_ae (mu := mu) (Omega := Omega) hψ hψcpt]
      with x h1 h2 h3
    rw [h1, h2, h3]
  rw [Set.mem_ofPred_eq, heq]
  exact ofSmoothCompactSupport_mem_mixedSubmodule hψ hψcpt
    (hdisj.mono_left (tsupport_comp_subset (radialTruncApprox_zero n) φ))

/-- Key level-set lemma for a `W^{1,p}` pair (`1 ≤ p < ∞`): on `{x | ‖u₁ + i u₂‖ = 1}`,
`u₁ ∇u₁ + u₂ ∇u₂ = 0` a.e. -/
theorem radial_grad_ae_eq_zero_on_unit_circle_w1p {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞))
    (u₁ u₂ : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      ‖(W1p.value u₁ x : ℂ) + Complex.I * (W1p.value u₂ x : ℂ)‖ = 1 →
      W1p.value u₁ x • W1p.gradient u₁ x + W1p.value u₂ x • W1p.gradient u₂ x = 0 := by
  let F : ℂ → ℂ := fun z ↦ ((‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) : ℝ) : ℂ)
  have hF : ContDiff ℝ 1 F :=
    Complex.ofRealCLM.contDiff.comp (((contDiff_norm_sq ℝ).div
      (contDiff_const.add (contDiff_norm_sq ℝ)) (fun z ↦ by positivity) : ContDiff ℝ ∞ _).of_le
        (by simp))
  have hfF (z : ℂ) : HasFDerivAt F
      (Complex.ofRealCLM.comp (((2 / (1 + ‖z‖ ^ 2) ^ 2 : ℝ)) • innerSL ℝ z)) z := by
    have hrat : HasDerivAt (fun s : ℝ ↦ s / (1 + s)) (1 / (1 + ‖z‖ ^ 2) ^ 2) (‖z‖ ^ 2) := by
      refine ((hasDerivAt_id (‖z‖ ^ 2)).div ((hasDerivAt_id (‖z‖ ^ 2)).const_add 1)
        (by dsimp; positivity)).congr_deriv ?_
      dsimp; field_simp [show (1 + ‖z‖ ^ 2 : ℝ) ≠ 0 by positivity]; ring
    refine (Complex.ofRealCLM.hasFDerivAt.comp z
      (hrat.comp_hasFDerivAt z (hasFDerivAt_norm_sq_complex z))).congr_fderiv ?_
    ext w
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul]
    congr 1; ring
  have hM : ∀ z : ℂ, ‖fderiv ℝ F z‖ ≤ ((2 : ℝ≥0) : ℝ) := fun z ↦ by
    rw [(hfF z).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply, Complex.norm_real, Real.norm_eq_abs,
      NNReal.coe_ofNat, smul_eq_mul]
    have h1 : |2 / (1 + ‖z‖ ^ 2) ^ 2 * ⟪z, w⟫_ℝ| ≤ (2 * ‖z‖ / (1 + ‖z‖ ^ 2) ^ 2) * ‖w‖ := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc 2 / (1 + ‖z‖ ^ 2) ^ 2 * |⟪z, w⟫_ℝ|
          ≤ 2 / (1 + ‖z‖ ^ 2) ^ 2 * (‖z‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z w) (by positivity)
        _ = 2 * ‖z‖ / (1 + ‖z‖ ^ 2) ^ 2 * ‖w‖ := by ring
    have h2 : 2 * ‖z‖ / (1 + ‖z‖ ^ 2) ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h3 : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1)]
      nlinarith [sq_nonneg ‖z‖]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg w))
  have hF0 : F 0 = 0 := by simp [F]
  have hlip : LipschitzWith 2 F :=
    lipschitzWith_of_nnNorm_fderiv_le (hF.differentiable one_ne_zero)
      (fun z ↦ by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hM z)
  set z : E → ℂ := fun x ↦ (W1p.value u₁ x : ℂ) + Complex.I * (W1p.value u₂ x : ℂ)
  have hz_memLp : MemLp z p (mu.restrict Omega) :=
    (Complex.ofRealCLM.comp_memLp' (Lp.memLp (W1p.value u₁))).add
      ((Complex.ofRealCLM.comp_memLp' (Lp.memLp (W1p.value u₂))).const_mul Complex.I)
  have hRe_mem : MemLp (fun x ↦ (F (z x)).re) p (mu.restrict Omega) :=
    Complex.reCLM.comp_memLp' (hlip.comp_memLp hF0 hz_memLp)
  have hcont_df : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  have hc1 : Continuous (fun w : ℂ ↦ (fderiv ℝ F w 1).re) :=
    Complex.continuous_re.comp (hcont_df.clm_apply continuous_const)
  have hc2 : Continuous (fun w : ℂ ↦ (fderiv ℝ F w Complex.I).re) :=
    Complex.continuous_re.comp (hcont_df.clm_apply continuous_const)
  have hG_mem : MemLp (fun x ↦ compGradRe F (z x) (W1p.gradient u₁ x) (W1p.gradient u₂ x)) p
      (mu.restrict Omega) :=
    MemLp.of_le (((Lp.memLp (W1p.gradient u₁)).norm.add
        (Lp.memLp (W1p.gradient u₂)).norm).const_mul (2 : ℝ))
      (((hc1.comp_aestronglyMeasurable hz_memLp.aestronglyMeasurable).smul
          (Lp.aestronglyMeasurable _)).add
        ((hc2.comp_aestronglyMeasurable hz_memLp.aestronglyMeasurable).smul
          (Lp.aestronglyMeasurable _)))
      (ae_of_all _ fun x ↦ by
        change ‖compGradRe F (z x) (W1p.gradient u₁ x) (W1p.gradient u₂ x)‖ ≤
          ‖(2 : ℝ) * (‖W1p.gradient u₁ x‖ + ‖W1p.gradient u₂ x‖)‖
        rw [Real.norm_of_nonneg (mul_nonneg zero_le_two
          (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
        exact norm_compGradRe_le hM _ _ _)
  let hw : HasWeakFDerivOn mu Omega (hRe_mem.toLp _)
      (fun x ↦ innerSL ℝ (hG_mem.toLp _ x)) :=
    ((hasWeakFDerivOn_comp_w1p_pair_re hp hF hM hF0 u₁ u₂).congr_ae
      hRe_mem.coeFn_toLp.symm).congr_ae_deriv
        (hG_mem.coeFn_toLp.mono fun x hx ↦ congrArg (innerSL ℝ) hx.symm)
  let w : W1p mu Omega p := W1p.mk (hRe_mem.toLp _) (hG_mem.toLp _) hw
  filter_upwards [W1p.gradient_ae_eq_zero_on_level_set hp w (1 / 2),
    hRe_mem.coeFn_toLp, hG_mem.coeFn_toLp] with x hlev hv hg hnorm
  have hnorm' : ‖z x‖ = 1 := hnorm
  have hval_half : W1p.value w x = 1 / 2 := by
    change W1p.value (W1p.mk (hRe_mem.toLp _) (hG_mem.toLp _) hw) x = 1 / 2
    rw [W1p.value_mk, hv]
    simp only [F, Complex.ofReal_re, hnorm', one_pow]; norm_num
  have hgrad0 : compGradRe F (z x) (W1p.gradient u₁ x) (W1p.gradient u₂ x) = 0 := by
    rw [← hg]
    have hgw := hlev hval_half
    change W1p.gradient (W1p.mk (hRe_mem.toLp _) (hG_mem.toLp _) hw) x = 0 at hgw
    rwa [W1p.gradient_mk] at hgw
  rw [compGradRe_def, (hfF (z x)).fderiv] at hgrad0
  have hin1 : ⟪z x, (1 : ℂ)⟫_ℝ = W1p.value u₁ x := by rw [Complex.inner]; simp [z]
  have hinI : ⟪z x, Complex.I⟫_ℝ = W1p.value u₂ x := by rw [Complex.inner]; simp [z]
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    Complex.ofRealCLM_apply, innerSL_apply_apply, Complex.ofReal_re, hin1, hinI, hnorm',
    one_pow, smul_eq_mul] at hgrad0
  have hfac : (2 / (1 + 1 : ℝ) ^ 2) • (W1p.value u₁ x • W1p.gradient u₁ x +
      W1p.value u₂ x • W1p.gradient u₂ x) = 0 := by
    rw [smul_add, smul_smul, smul_smul]; exact hgrad0
  exact (smul_eq_zero.mp hfac).resolve_left (by norm_num)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma norm_radialTruncGrad_le (isRe : Bool) (z : ℂ) (g₁ g₂ : E) :
    ‖if isRe then radialTruncGradRe z g₁ g₂ else radialTruncGradIm z g₁ g₂‖ ≤ ‖g₁‖ + ‖g₂‖ := by
  by_cases hz : ‖z‖ ≤ 1
  · cases isRe
    · simp only [Bool.false_eq_true, ↓reduceIte, radialTruncGradIm_def, ite_eq_left hz]
      linarith [norm_nonneg g₁]
    · simp only [↓reduceIte, radialTruncGradRe_def, ite_eq_left hz]; linarith [norm_nonneg g₂]
  · have hgt : 1 < ‖z‖ := not_le.mp hz; have hpos : 0 < ‖z‖ := zero_lt_one.trans hgt
    have hr2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hprod : |z.re * z.im / ‖z‖ ^ 2| ≤ 1 := by
      rw [abs_div, abs_of_pos (pow_pos hpos 2), div_le_one (pow_pos hpos 2), abs_mul]
      calc |z.re| * |z.im| ≤ ‖z‖ * ‖z‖ :=
            mul_le_mul (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)
              (abs_nonneg _) (norm_nonneg _)
        _ = ‖z‖ ^ 2 := (sq ‖z‖).symm
    cases isRe
    · simp only [Bool.false_eq_true, ↓reduceIte, radialTruncGradIm_def, ite_eq_right hz]
      have hrew : g₂ - (‖z‖ ^ 2)⁻¹ • (z.im • (z.re • g₁ + z.im • g₂)) =
          (z.re ^ 2 / ‖z‖ ^ 2) • g₂ - (z.re * z.im / ‖z‖ ^ 2) • g₁ := by
        nth_rw 1 [show g₂ = ((z.re ^ 2 + z.im ^ 2) / ‖z‖ ^ 2) • g₂ by
          rw [← hr2, div_self (pow_pos hpos 2).ne', one_smul]]
        simp only [smul_add, smul_smul, div_eq_inv_mul]; module
      rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      have h1 : |z.re ^ 2 / ‖z‖ ^ 2| ≤ 1 := by
        rw [abs_of_nonneg (by positivity), div_le_one (pow_pos hpos 2)]; nlinarith [sq_nonneg z.im]
      calc ‖z‖⁻¹ * ‖(z.re ^ 2 / ‖z‖ ^ 2) • g₂ - (z.re * z.im / ‖z‖ ^ 2) • g₁‖
          ≤ 1 * (‖(z.re ^ 2 / ‖z‖ ^ 2) • g₂‖ + ‖(z.re * z.im / ‖z‖ ^ 2) • g₁‖) :=
            mul_le_mul (inv_le_one_of_one_le₀ hgt.le) (norm_sub_le _ _) (norm_nonneg _) zero_le_one
        _ = |z.re ^ 2 / ‖z‖ ^ 2| * ‖g₂‖ + |z.re * z.im / ‖z‖ ^ 2| * ‖g₁‖ := by
            rw [one_mul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ ‖g₁‖ + ‖g₂‖ := by
            linarith [mul_le_of_le_one_left (norm_nonneg g₂) h1,
              mul_le_of_le_one_left (norm_nonneg g₁) hprod]
    · simp only [↓reduceIte, radialTruncGradRe_def, ite_eq_right hz]
      have hrew : g₁ - (‖z‖ ^ 2)⁻¹ • (z.re • (z.re • g₁ + z.im • g₂)) =
          (z.im ^ 2 / ‖z‖ ^ 2) • g₁ - (z.re * z.im / ‖z‖ ^ 2) • g₂ := by
        nth_rw 1 [show g₁ = ((z.re ^ 2 + z.im ^ 2) / ‖z‖ ^ 2) • g₁ by
          rw [← hr2, div_self (pow_pos hpos 2).ne', one_smul]]
        simp only [smul_add, smul_smul, div_eq_inv_mul]; module
      rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      have h1 : |z.im ^ 2 / ‖z‖ ^ 2| ≤ 1 := by
        rw [abs_of_nonneg (by positivity), div_le_one (pow_pos hpos 2)]; nlinarith [sq_nonneg z.re]
      calc ‖z‖⁻¹ * ‖(z.im ^ 2 / ‖z‖ ^ 2) • g₁ - (z.re * z.im / ‖z‖ ^ 2) • g₂‖
          ≤ 1 * (‖(z.im ^ 2 / ‖z‖ ^ 2) • g₁‖ + ‖(z.re * z.im / ‖z‖ ^ 2) • g₂‖) :=
            mul_le_mul (inv_le_one_of_one_le₀ hgt.le) (norm_sub_le _ _) (norm_nonneg _) zero_le_one
        _ = |z.im ^ 2 / ‖z‖ ^ 2| * ‖g₁‖ + |z.re * z.im / ‖z‖ ^ 2| * ‖g₂‖ := by
            rw [one_mul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ ‖g₁‖ + ‖g₂‖ := add_le_add (mul_le_of_le_one_left (norm_nonneg _) h1)
            (mul_le_of_le_one_left (norm_nonneg _) hprod)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma tendsto_compGradRe_radialTruncApprox {z : ℂ} {g₁ g₂ : E}
    (hlev : ‖z‖ = 1 → z.re • g₁ + z.im • g₂ = 0) :
    Tendsto (fun n ↦ compGradRe (radialTruncApprox n) z g₁ g₂) atTop
      (𝓝 (radialTruncGradRe z g₁ g₂)) := by
  have hin1 : ⟪z, (1 : ℂ)⟫_ℝ = z.re := by rw [Complex.inner]; simp
  have hinI : ⟪z, Complex.I⟫_ℝ = z.im := by rw [Complex.inner]; simp
  by_cases hz1 : ‖z‖ = 1
  · have hrad0 : z.re • g₁ + z.im • g₂ = 0 := hlev hz1
    rw [radialTruncGradRe_def, ite_eq_left hz1.le]
    have heq : ∀ n, compGradRe (radialTruncApprox n) z g₁ g₂ = radialWeight n 1 • g₁ := fun n ↦ by
      simp only [compGradRe_def, (hasFDerivAt_radialTruncApprox n z).fderiv, radialTruncApproxDeriv,
        FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        hin1, hinI, hz1, one_pow]
      set c := 2 * (-((2 : ℝ)⁻¹) * (1 : ℝ) * (1 + (1 : ℝ)) ^ (-((2 * (n + 1) : ℝ)⁻¹) - 1))
      have hre1 : (radialWeight n 1 • (1 : ℂ) + c • (z.re • z)).re =
          radialWeight n 1 + c * z.re * z.re := by simp [Complex.real_smul]; ring
      have hreI : (radialWeight n 1 • Complex.I + c • (z.im • z)).re = c * z.im * z.re := by
        simp [Complex.real_smul]; ring
      rw [hre1, hreI, show (radialWeight n 1 + c * z.re * z.re) • g₁ + (c * z.im * z.re) • g₂ =
          radialWeight n 1 • g₁ + (c * z.re) • (z.re • g₁ + z.im • g₂) by
        simp only [add_smul, smul_add, smul_smul]; module, hrad0, smul_zero, add_zero]
    simp_rw [heq]; simpa using (tendsto_radialWeight_of_le_one zero_le_one le_rfl).smul_const g₁
  · have hlim := (((Complex.continuous_re.tendsto _).comp
        (tendsto_fderiv_radialTruncApprox_apply hz1 1)).smul_const g₁).add
      (((Complex.continuous_re.tendsto _).comp
        (tendsto_fderiv_radialTruncApprox_apply hz1 Complex.I)).smul_const g₂)
    have htarget : (complexRadialTruncDeriv z 1).re • g₁ +
        (complexRadialTruncDeriv z Complex.I).re • g₂ = radialTruncGradRe z g₁ g₂ := by
      by_cases hle : ‖z‖ ≤ 1
      · simp [complexRadialTruncDeriv_def, radialTruncGradRe_def, hle]
      · rw [complexRadialTruncDeriv_def, radialTruncGradRe_def, ite_eq_right hle, ite_eq_right hle]
        simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
          hin1, hinI, Complex.real_smul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.one_re, Complex.I_re, zero_mul, sub_zero]
        simp only [smul_sub, smul_add, smul_smul]; module
    rw [htarget] at hlim; exact hlim

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma tendsto_compGradIm_radialTruncApprox {z : ℂ} {g₁ g₂ : E}
    (hlev : ‖z‖ = 1 → z.re • g₁ + z.im • g₂ = 0) :
    Tendsto (fun n ↦ compGradIm (radialTruncApprox n) z g₁ g₂) atTop
      (𝓝 (radialTruncGradIm z g₁ g₂)) := by
  have hin1 : ⟪z, (1 : ℂ)⟫_ℝ = z.re := by rw [Complex.inner]; simp
  have hinI : ⟪z, Complex.I⟫_ℝ = z.im := by rw [Complex.inner]; simp
  by_cases hz1 : ‖z‖ = 1
  · have hrad0 : z.re • g₁ + z.im • g₂ = 0 := hlev hz1
    rw [radialTruncGradIm_def, ite_eq_left hz1.le]
    have heq : ∀ n, compGradIm (radialTruncApprox n) z g₁ g₂ = radialWeight n 1 • g₂ := fun n ↦ by
      simp only [compGradIm_def, (hasFDerivAt_radialTruncApprox n z).fderiv, radialTruncApproxDeriv,
        FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        hin1, hinI, hz1, one_pow]
      set c := 2 * (-((2 : ℝ)⁻¹) * (1 : ℝ) * (1 + (1 : ℝ)) ^ (-((2 * (n + 1) : ℝ)⁻¹) - 1))
      have him1 : (radialWeight n 1 • (1 : ℂ) + c • (z.re • z)).im = c * z.re * z.im := by
        simp [Complex.real_smul]; ring
      have himI : (radialWeight n 1 • Complex.I + c • (z.im • z)).im =
          radialWeight n 1 + c * z.im * z.im := by simp [Complex.real_smul]; ring
      rw [him1, himI, show (c * z.re * z.im) • g₁ + (radialWeight n 1 + c * z.im * z.im) • g₂ =
          radialWeight n 1 • g₂ + (c * z.im) • (z.re • g₁ + z.im • g₂) by
        simp only [add_smul, smul_add, smul_smul]; module, hrad0, smul_zero, add_zero]
    simp_rw [heq]; simpa using (tendsto_radialWeight_of_le_one zero_le_one le_rfl).smul_const g₂
  · have hlim := (((Complex.continuous_im.tendsto _).comp
        (tendsto_fderiv_radialTruncApprox_apply hz1 1)).smul_const g₁).add
      (((Complex.continuous_im.tendsto _).comp
        (tendsto_fderiv_radialTruncApprox_apply hz1 Complex.I)).smul_const g₂)
    have htarget : (complexRadialTruncDeriv z 1).im • g₁ +
        (complexRadialTruncDeriv z Complex.I).im • g₂ = radialTruncGradIm z g₁ g₂ := by
      by_cases hle : ‖z‖ ≤ 1
      · simp [complexRadialTruncDeriv_def, radialTruncGradIm_def, hle]
      · rw [complexRadialTruncDeriv_def, radialTruncGradIm_def, ite_eq_right hle, ite_eq_right hle]
        simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
          hin1, hinI, Complex.real_smul, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.one_im, Complex.I_im, zero_mul, add_zero]
        simp only [smul_sub, smul_add, smul_smul]; module
    rw [htarget] at hlim; exact hlim

/-- Existence and strong `W^{1,2}` convergence of `radialTruncApproxComp n u` to the complex radial
truncation of `u`. -/
theorem exists_radialTrunc (u : W12Complex mu Omega) :
    ∃ w : W12Complex mu Omega,
      Tendsto (fun n ↦ W12Complex.radialTruncApproxComp n u) atTop (𝓝 w) ∧
      (∀ᵐ x ∂mu.restrict Omega, W12Complex.value w x = complexRadialTrunc (W12Complex.value u x)) ∧
      (∀ᵐ x ∂mu.restrict Omega, W12Complex.gradRe w x =
        radialTruncGradRe (W12Complex.value u x) (W12Complex.gradRe u x) (W12Complex.gradIm u x)) ∧
      (∀ᵐ x ∂mu.restrict Omega, W12Complex.gradIm w x =
        radialTruncGradIm (W12Complex.value u x)
          (W12Complex.gradRe u x) (W12Complex.gradIm u x)) := by
  have hlev_u : ∀ᵐ x ∂mu.restrict Omega, ‖W12Complex.value u x‖ = 1 →
      (W12Complex.value u x).re • W12Complex.gradRe u x +
        (W12Complex.value u x).im • W12Complex.gradIm u x = 0 := by
    filter_upwards [radial_grad_ae_eq_zero_on_unit_circle_w1p ENNReal.ofNat_ne_top u.re u.im,
      W12Complex.value_apply_ae u] with x hl hv hnorm
    rw [hv] at hnorm ⊢; simpa [W12Complex.gradRe_def, W12Complex.gradIm_def] using hl hnorm
  have hval_memLp : MemLp (fun x ↦ complexRadialTrunc (W12Complex.value u x)) 2
      (mu.restrict Omega) :=
    MemLp.of_le (Lp.memLp (W12Complex.value u))
      (aestronglyMeasurable_of_tendsto_ae atTop
        (fun n ↦ (Lp.aestronglyMeasurable _).congr (value_radialTruncApproxComp_ae n u))
        (ae_of_all _ fun x ↦ tendsto_radialTruncApprox (W12Complex.value u x)))
      (ae_of_all _ fun x ↦ norm_complexRadialTrunc_le _)
  have hgre_memLp : MemLp (fun x ↦ radialTruncGradRe (W12Complex.value u x)
      (W12Complex.gradRe u x) (W12Complex.gradIm u x)) 2 (mu.restrict Omega) :=
    MemLp.of_le ((Lp.memLp (W12Complex.gradRe u)).norm.add (Lp.memLp (W12Complex.gradIm u)).norm)
      (aestronglyMeasurable_of_tendsto_ae atTop
        (fun n ↦ (Lp.aestronglyMeasurable _).congr (gradRe_radialTruncApproxComp_ae n u))
        (hlev_u.mono fun x hx ↦ tendsto_compGradRe_radialTruncApprox hx))
      (ae_of_all _ fun x ↦ by
        change ‖radialTruncGradRe (W12Complex.value u x) (W12Complex.gradRe u x)
          (W12Complex.gradIm u x)‖ ≤ ‖‖W12Complex.gradRe u x‖ + ‖W12Complex.gradIm u x‖‖
        rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact norm_radialTruncGrad_le true _ _ _)
  have hgim_memLp : MemLp (fun x ↦ radialTruncGradIm (W12Complex.value u x)
      (W12Complex.gradRe u x) (W12Complex.gradIm u x)) 2 (mu.restrict Omega) :=
    MemLp.of_le ((Lp.memLp (W12Complex.gradRe u)).norm.add (Lp.memLp (W12Complex.gradIm u)).norm)
      (aestronglyMeasurable_of_tendsto_ae atTop
        (fun n ↦ (Lp.aestronglyMeasurable _).congr (gradIm_radialTruncApproxComp_ae n u))
        (hlev_u.mono fun x hx ↦ tendsto_compGradIm_radialTruncApprox hx))
      (ae_of_all _ fun x ↦ by
        change ‖radialTruncGradIm (W12Complex.value u x) (W12Complex.gradRe u x)
          (W12Complex.gradIm u x)‖ ≤ ‖‖W12Complex.gradRe u x‖ + ‖W12Complex.gradIm u x‖‖
        rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact norm_radialTruncGrad_le false _ _ _)
  have hjetRe_mem : MemLp (fun x ↦ WithLp.toLp 2 ((complexRadialTrunc (W12Complex.value u x)).re,
      radialTruncGradRe (W12Complex.value u x) (W12Complex.gradRe u x) (W12Complex.gradIm u x)))
      2 (mu.restrict Omega) :=
    MemLp.of_fst_of_snd_prodLp ⟨Complex.reCLM.comp_memLp' hval_memLp, hgre_memLp⟩
  have hjetIm_mem : MemLp (fun x ↦ WithLp.toLp 2 ((complexRadialTrunc (W12Complex.value u x)).im,
      radialTruncGradIm (W12Complex.value u x) (W12Complex.gradRe u x) (W12Complex.gradIm u x)))
      2 (mu.restrict Omega) :=
    MemLp.of_fst_of_snd_prodLp ⟨Complex.imCLM.comp_memLp' hval_memLp, hgim_memLp⟩
  set JRe := hjetRe_mem.toLp _; set JIm := hjetIm_mem.toLp _
  have hdom_mem : MemLp (fun x ↦ ‖W12Complex.value u x‖ + ‖W12Complex.gradRe u x‖ +
      ‖W12Complex.gradIm u x‖) 2 (mu.restrict Omega) :=
    ((Lp.memLp (W12Complex.value u)).norm.add (Lp.memLp (W12Complex.gradRe u)).norm).add
      (Lp.memLp (W12Complex.gradIm u)).norm
  set domR := hdom_mem.toLp _
  have hconvRe : Tendsto (fun n ↦ ((W12Complex.radialTruncApproxComp n u).re :
      Sobolev1JetLp mu Omega 2)) atTop (𝓝 JRe) := by
    refine tendsto_L2_of_dominated_real (f := fun _ ↦ domR) tendsto_const_nhds (fun n ↦ ?_) ?_
    · filter_upwards [W1p.coe_ae_eq_toLp_value_gradient (W12Complex.radialTruncApproxComp n u).re,
        W12Complex.re_value_apply_ae (W12Complex.radialTruncApproxComp n u),
        value_radialTruncApproxComp_ae n u, gradRe_radialTruncApproxComp_ae n u,
        hdom_mem.coeFn_toLp] with x hjet hre hv hg hd
      rw [hjet, hd, Real.norm_of_nonneg
        (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))]
      refine (WithLp.prod_norm_le_norm_fst_add_norm_snd _).trans ?_
      simp only [WithLp.toLp_fst, WithLp.toLp_snd]; rw [← hre, ← W12Complex.gradRe_def, hv, hg]
      have h1 : ‖(radialTruncApprox n (W12Complex.value u x)).re‖ ≤ ‖W12Complex.value u x‖ :=
        (Complex.abs_re_le_norm _).trans (norm_radialTruncApprox_le n _)
      have h2 := norm_compGradRe_le (norm_fderiv_radialTruncApprox_le_one n)
        (W12Complex.value u x) (W12Complex.gradRe u x) (W12Complex.gradIm u x)
      linarith
    · filter_upwards [ae_all_iff.mpr fun n ↦
          W1p.coe_ae_eq_toLp_value_gradient (W12Complex.radialTruncApproxComp n u).re,
        ae_all_iff.mpr fun n ↦ W12Complex.re_value_apply_ae (W12Complex.radialTruncApproxComp n u),
        ae_all_iff.mpr fun n ↦ value_radialTruncApproxComp_ae n u,
        ae_all_iff.mpr fun n ↦ gradRe_radialTruncApproxComp_ae n u,
        hjetRe_mem.coeFn_toLp, hlev_u] with x hjet hre hv hg hJ hlev
      rw [hJ]
      have hlim := ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.tendsto _).comp
        (((Complex.continuous_re.tendsto _).comp
          (tendsto_radialTruncApprox (W12Complex.value u x))).prodMk_nhds
          (tendsto_compGradRe_radialTruncApprox hlev))
      refine hlim.congr fun n ↦ ?_
      rw [hjet n, ← hre n, ← W12Complex.gradRe_def, hv n, hg n]; rfl
  have hconvIm : Tendsto (fun n ↦ ((W12Complex.radialTruncApproxComp n u).im :
      Sobolev1JetLp mu Omega 2)) atTop (𝓝 JIm) := by
    refine tendsto_L2_of_dominated_real (f := fun _ ↦ domR) tendsto_const_nhds (fun n ↦ ?_) ?_
    · filter_upwards [W1p.coe_ae_eq_toLp_value_gradient (W12Complex.radialTruncApproxComp n u).im,
        W12Complex.im_value_apply_ae (W12Complex.radialTruncApproxComp n u),
        value_radialTruncApproxComp_ae n u, gradIm_radialTruncApproxComp_ae n u,
        hdom_mem.coeFn_toLp] with x hjet him hv hg hd
      rw [hjet, hd, Real.norm_of_nonneg
        (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))]
      refine (WithLp.prod_norm_le_norm_fst_add_norm_snd _).trans ?_
      simp only [WithLp.toLp_fst, WithLp.toLp_snd]; rw [← him, ← W12Complex.gradIm_def, hv, hg]
      have h1 : ‖(radialTruncApprox n (W12Complex.value u x)).im‖ ≤ ‖W12Complex.value u x‖ :=
        (Complex.abs_im_le_norm _).trans (norm_radialTruncApprox_le n _)
      have h2 := norm_compGradIm_le (norm_fderiv_radialTruncApprox_le_one n)
        (W12Complex.value u x) (W12Complex.gradRe u x) (W12Complex.gradIm u x)
      linarith
    · filter_upwards [ae_all_iff.mpr fun n ↦
          W1p.coe_ae_eq_toLp_value_gradient (W12Complex.radialTruncApproxComp n u).im,
        ae_all_iff.mpr fun n ↦ W12Complex.im_value_apply_ae (W12Complex.radialTruncApproxComp n u),
        ae_all_iff.mpr fun n ↦ value_radialTruncApproxComp_ae n u,
        ae_all_iff.mpr fun n ↦ gradIm_radialTruncApproxComp_ae n u,
        hjetIm_mem.coeFn_toLp, hlev_u] with x hjet him hv hg hJ hlev
      rw [hJ]
      have hlim := ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.tendsto _).comp
        (((Complex.continuous_im.tendsto _).comp
          (tendsto_radialTruncApprox (W12Complex.value u x))).prodMk_nhds
          (tendsto_compGradIm_radialTruncApprox hlev))
      refine hlim.congr fun n ↦ ?_
      rw [hjet n, ← him n, ← W12Complex.gradIm_def, hv n, hg n]; rfl
  let w : W12Complex mu Omega := W12Complex.mk
    ⟨JRe, (w1pSubmodule mu Omega 2).isClosed.mem_of_tendsto hconvRe
      (Eventually.of_forall fun n ↦ ((W12Complex.radialTruncApproxComp n u).re).property)⟩
    ⟨JIm, (w1pSubmodule mu Omega 2).isClosed.mem_of_tendsto hconvIm
      (Eventually.of_forall fun n ↦ ((W12Complex.radialTruncApproxComp n u).im).property)⟩
  refine ⟨w, W12Complex.tendsto_iff_re_im.mpr
      ⟨tendsto_subtype_rng.mpr hconvRe, tendsto_subtype_rng.mpr hconvIm⟩, ?_, ?_, ?_⟩
  · filter_upwards [W12Complex.value_apply_ae w, W1p.value_apply_ae w.re, W1p.value_apply_ae w.im,
      hjetRe_mem.coeFn_toLp, hjetIm_mem.coeFn_toLp] with x hv h1 h2 hj1 hj2
    rw [hv, h1, h2]; change ((JRe x).fst : ℂ) + Complex.I * ((JIm x).fst : ℂ) = _
    rw [hj1, hj2]; simp [mul_comm Complex.I]
  · filter_upwards [W1p.gradient_apply_ae w.re, hjetRe_mem.coeFn_toLp] with x h1 hj1
    rw [W12Complex.gradRe_def, h1]; change (JRe x).snd = _; rw [hj1]; rfl
  · filter_upwards [W1p.gradient_apply_ae w.im, hjetIm_mem.coeFn_toLp] with x h1 hj1
    rw [W12Complex.gradIm_def, h1]; change (JIm x).snd = _; rw [hj1]; rfl

/-- Complex radial truncation `P(u) = (1 ∧ |u|) sgn(u)` on `W^{1,2}(Ω, μ; ℂ)`. -/
def W12Complex.radialTrunc (u : W12Complex mu Omega) : W12Complex mu Omega :=
  (exists_radialTrunc u).choose

theorem W12Complex.tendsto_radialTruncApproxComp (u : W12Complex mu Omega) :
    Tendsto (fun n ↦ W12Complex.radialTruncApproxComp n u) atTop
      (𝓝 (W12Complex.radialTrunc u)) :=
  (exists_radialTrunc u).choose_spec.1

@[simp]
theorem W12Complex.value_radialTrunc_ae (u : W12Complex mu Omega) :
    ∀ᵐ x ∂mu.restrict Omega,
      W12Complex.value (W12Complex.radialTrunc u) x =
        complexRadialTrunc (W12Complex.value u x) :=
  (exists_radialTrunc u).choose_spec.2.1

theorem W12Complex.gradRe_radialTrunc_ae (u : W12Complex mu Omega) :
    ∀ᵐ x ∂mu.restrict Omega,
      W12Complex.gradRe (W12Complex.radialTrunc u) x =
        radialTruncGradRe (W12Complex.value u x)
          (W12Complex.gradRe u x) (W12Complex.gradIm u x) :=
  (exists_radialTrunc u).choose_spec.2.2.1

theorem W12Complex.gradIm_radialTrunc_ae (u : W12Complex mu Omega) :
    ∀ᵐ x ∂mu.restrict Omega,
      W12Complex.gradIm (W12Complex.radialTrunc u) x =
        radialTruncGradIm (W12Complex.value u x)
          (W12Complex.gradRe u x) (W12Complex.gradIm u x) :=
  (exists_radialTrunc u).choose_spec.2.2.2

/-- Radial truncation preserves `W^{1,2}_0(Ω, μ; ℂ)`. -/
theorem W12Complex.radialTrunc_mem_w12ZeroSubmodule {u : W12Complex mu Omega}
    (hu : u ∈ w12ZeroSubmodule mu Omega) :
    W12Complex.radialTrunc u ∈ w12ZeroSubmodule mu Omega :=
  w12ZeroSubmodule_isClosed.mem_of_tendsto (W12Complex.tendsto_radialTruncApproxComp u)
    (Eventually.of_forall fun n ↦ W12Complex.radialTruncApproxComp_mem_w12ZeroSubmodule n hu)

/-- Radial truncation preserves `mixedSubmodule mu Omega Γ₀`. -/
theorem W12Complex.radialTrunc_mem_mixedSubmodule {Γ₀ : Set E} {u : W12Complex mu Omega}
    (hu : u ∈ mixedSubmodule mu Omega Γ₀) :
    W12Complex.radialTrunc u ∈ mixedSubmodule mu Omega Γ₀ :=
  (mixedSubmodule_isClosed Γ₀).mem_of_tendsto (W12Complex.tendsto_radialTruncApproxComp u)
    (Eventually.of_forall fun n ↦ W12Complex.radialTruncApproxComp_mem_mixedSubmodule n hu)

/-- **Real-matrix ellipticity truncation inequality**: for any family of real accretive linear
operators `A : E → (E →L[ℝ] E)` (`∀ x v, 0 ≤ ⟪A x v, v⟫_ℝ`, no symmetry needed!),
`0 ≤ ⟪A x (∇Re(u - P u) x), ∇Re(P u) x⟫_ℝ + ⟪A x (∇Im(u - P u) x), ∇Im(P u) x⟫_ℝ` a.e. on `Ω`. -/
theorem W12Complex.inner_accretive_grad_sub_radialTrunc_nonneg_ae
    (A : E → (E →L[ℝ] E)) (hA : ∀ x (v : E), 0 ≤ ⟪A x v, v⟫_ℝ) (u : W12Complex mu Omega) :
    ∀ᵐ x ∂mu.restrict Omega,
      0 ≤ ⟪A x (W12Complex.gradRe (u - W12Complex.radialTrunc u) x),
            W12Complex.gradRe (W12Complex.radialTrunc u) x⟫_ℝ +
          ⟪A x (W12Complex.gradIm (u - W12Complex.radialTrunc u) x),
            W12Complex.gradIm (W12Complex.radialTrunc u) x⟫_ℝ := by
  have hsubRe : ⇑(W12Complex.gradRe (u - W12Complex.radialTrunc u)) =ᵐ[mu.restrict Omega]
      ⇑(W12Complex.gradRe u) - ⇑(W12Complex.gradRe (W12Complex.radialTrunc u)) := by
    simpa only [← W12Complex.gradReL_apply, map_sub] using
      Lp.coeFn_sub (W12Complex.gradRe u) (W12Complex.gradRe (W12Complex.radialTrunc u))
  have hsubIm : ⇑(W12Complex.gradIm (u - W12Complex.radialTrunc u)) =ᵐ[mu.restrict Omega]
      ⇑(W12Complex.gradIm u) - ⇑(W12Complex.gradIm (W12Complex.radialTrunc u)) := by
    simpa only [← W12Complex.gradImL_apply, map_sub] using
      Lp.coeFn_sub (W12Complex.gradIm u) (W12Complex.gradIm (W12Complex.radialTrunc u))
  filter_upwards [hsubRe, hsubIm, W12Complex.gradRe_radialTrunc_ae u,
    W12Complex.gradIm_radialTrunc_ae u] with x hsRe hsIm hgRe hgIm
  rw [hsRe, hsIm, Pi.sub_apply, Pi.sub_apply, hgRe, hgIm]
  exact inner_accretive_radialTrunc_nonneg (hA x) (W12Complex.value u x)
    (W12Complex.gradRe u x) (W12Complex.gradIm u x)

end RadialTrunc

/-! ### Compatibility of radial truncation with the Lipschitz boundary trace -/

section FrontierTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}

/-- Complex boundary trace on a bounded Lipschitz domain `Ω ⊆ ℝ × E`:
`tr(u) = tr(Re u) + i tr(Im u) ∈ L²(∂Ω, μHE[dim E]; ℂ)`. -/
def W12Complex.frontierTrace
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (u : W12Complex volume Ω) :
    Lp ℂ 2 ((μHE[Module.finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))) :=
  let σ := (μHE[Module.finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
    (frontier (Ω : Set (WithLp 2 (ℝ × E))))
  let trR := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
  Complex.ofRealCLM.compLpL 2 σ (trR u.re) +
    ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2 σ (trR u.im)

/-- Pointwise a.e. decomposition of `W12Complex.frontierTrace` into real and imaginary traces. -/
theorem W12Complex.frontierTrace_apply_ae
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (u : W12Complex volume Ω) :
    ∀ᵐ x ∂(μHE[Module.finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E)))),
      W12Complex.frontierTrace hΩ hb u x =
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u.re x : ℂ) +
          Complex.I * (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u.im x : ℂ) := by
  let σ := (μHE[Module.finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
    (frontier (Ω : Set (WithLp 2 (ℝ × E))))
  let trR := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
  filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLpL 2 σ (trR u.re))
      (((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2 σ (trR u.im)),
    Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := σ) (trR u.re),
    ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).coeFn_compLpL (p := 2) (μ := σ)
      (trR u.im)] with x hadd hre him
  change (Complex.ofRealCLM.compLpL 2 σ (trR u.re) +
    ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2 σ (trR u.im)) x = _
  rw [hadd, Pi.add_apply, hre, him]
  simp [trR, Complex.real_smul, mul_comm]

/-- Continuity of `W12Complex.frontierTrace`. -/
theorem W12Complex.continuous_frontierTrace
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    Continuous (W12Complex.frontierTrace hΩ hb) := by
  let σ := (μHE[Module.finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
    (frontier (Ω : Set (WithLp 2 (ℝ × E))))
  let trR := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
  have hre_c : Continuous (fun u : W12Complex volume Ω ↦ u.re) :=
    (W12Complex.reL (mu := volume) (Omega := Ω)).continuous.congr fun u ↦ W12Complex.reL_apply u
  have him_c : Continuous (fun u : W12Complex volume Ω ↦ u.im) :=
    (W12Complex.imL (mu := volume) (Omega := Ω)).continuous.congr fun u ↦ W12Complex.imL_apply u
  have h1 : Continuous (fun u : W12Complex volume Ω ↦
      Complex.ofRealCLM.compLpL 2 σ (trR u.re)) :=
    (Complex.ofRealCLM.compLpL 2 σ).continuous.comp (trR.continuous.comp hre_c)
  have h2 : Continuous (fun u : W12Complex volume Ω ↦
      ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2 σ (trR u.im)) :=
    (((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2 σ).continuous.comp
      (trR.continuous.comp him_c)
  exact h1.add h2

private lemma complex_re_add_I_mul_im (z : ℂ) : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
  apply Complex.ext <;> simp

/-- **Trace commutes with `contDiffComp`**: on a bounded Lipschitz domain `Ω ⊆ ℝ × E`,
`tr(F ∘ u) = F(tr u)` a.e. on `∂Ω` for any globally `C¹` Lipschitz `F : ℂ → ℂ` with `F 0 = 0`. -/
theorem W12Complex.frontierTrace_contDiffComp_ae
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {F : ℂ → ℂ} {M : ℝ≥0} (hF : ContDiff ℝ 1 F) (hM : ∀ z, ‖fderiv ℝ F z‖ ≤ (M : ℝ))
    (hF0 : F 0 = 0) (u : W12Complex volume Ω) :
    ∀ᵐ x ∂(μHE[Module.finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E)))),
      W12Complex.frontierTrace hΩ hb (W12Complex.contDiffComp hF hM hF0 u) x =
        F (W12Complex.frontierTrace hΩ hb u x) := by
  let σ := (μHE[Module.finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
    (frontier (Ω : Set (WithLp 2 (ℝ × E))))
  have hlip : LipschitzWith M F :=
    lipschitzWith_of_nnNorm_fderiv_le (hF.differentiable one_ne_zero)
      (fun z ↦ by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hM z)
  let postF : Lp ℂ 2 σ → Lp ℂ 2 σ := fun g ↦ (hlip.comp_memLp hF0 (Lp.memLp g)).toLp _
  have hpostF_cont : Continuous postF := by
    refine LipschitzWith.continuous (K := M) (LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_)
    rw [dist_eq_norm, dist_eq_norm]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub (postF g₁) (postF g₂),
      (hlip.comp_memLp hF0 (Lp.memLp g₁)).coeFn_toLp,
      (hlip.comp_memLp hF0 (Lp.memLp g₂)).coeFn_toLp, Lp.coeFn_sub g₁ g₂] with x hs1 h1 h2 hs2
    rw [hs1, Pi.sub_apply, h1, h2, hs2, Pi.sub_apply]
    simpa [dist_eq_norm] using hlip.dist_le_mul (g₁ x) (g₂ x)
  have heq : W12Complex.frontierTrace hΩ hb (W12Complex.contDiffComp hF hM hF0 u) =
      postF (W12Complex.frontierTrace hΩ hb u) := by
    have hclosed : IsClosed {w : W12Complex volume Ω |
        W12Complex.frontierTrace hΩ hb (W12Complex.contDiffComp hF hM hF0 w) =
          postF (W12Complex.frontierTrace hΩ hb w)} :=
      isClosed_eq ((W12Complex.continuous_frontierTrace hΩ hb).comp
          (W12Complex.continuous_contDiffComp hF hM hF0))
        (hpostF_cont.comp (W12Complex.continuous_frontierTrace hΩ hb))
    have hdense := W1p.denseRange_restrictL_ofTestFunctionₗ_top (p := 2) ENNReal.ofNat_ne_top hΩ hb
    obtain ⟨a₁, ha₁_mem, ha₁⟩ := mem_closure_iff_seq_limit.mp (hdense u.re)
    obtain ⟨a₂, ha₂_mem, ha₂⟩ := mem_closure_iff_seq_limit.mp (hdense u.im)
    choose φ₁ hφ₁ using ha₁_mem; choose φ₂ hφ₂ using ha₂_mem
    have hlim : Tendsto (fun k ↦ W12Complex.mk (a₁ k) (a₂ k)) atTop (𝓝 u) :=
      W12Complex.tendsto_iff_re_im.mpr ⟨ha₁, ha₂⟩
    refine hclosed.mem_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
    let w : W12Complex volume Ω := W12Complex.mk (a₁ k) (a₂ k)
    let f : WithLp 2 (ℝ × E) → ℂ := fun x ↦ (φ₁ k x : ℂ) + Complex.I * (φ₂ k x : ℂ)
    have hf_cont : Continuous f :=
      (Complex.continuous_ofReal.comp (φ₁ k).continuous).add
        ((Complex.continuous_ofReal.comp (φ₂ k).continuous).const_mul Complex.I)
    have hw_re : (W1p.value w.re : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)] (φ₁ k : _ → ℝ) := by
      rw [W12Complex.re_mk, ← hφ₁ k]; exact W1p.value_restrictL_ofTestFunctionₗ_ae le_top (φ₁ k)
    have hw_im : (W1p.value w.im : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)] (φ₂ k : _ → ℝ) := by
      rw [W12Complex.im_mk, ← hφ₂ k]; exact W1p.value_restrictL_ofTestFunctionₗ_ae le_top (φ₂ k)
    have htr_w : (W12Complex.frontierTrace hΩ hb w : _ → ℂ) =ᵐ[σ] f := by
      have htr_re := W1p.frontierTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top hΩ hb
        (φ₁ k).continuous.continuousOn hw_re
      have htr_im := W1p.frontierTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top hΩ hb
        (φ₂ k).continuous.continuousOn hw_im
      filter_upwards [W12Complex.frontierTrace_apply_ae hΩ hb w, htr_re, htr_im] with x h h1 h2
      rw [h, h1, h2]
    have hFw_val : (W12Complex.value (W12Complex.contDiffComp hF hM hF0 w) : _ → ℂ)
        =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ F (f x) := by
      filter_upwards [W12Complex.value_contDiffComp_ae hF hM hF0 w, W12Complex.value_apply_ae w,
        hw_re, hw_im] with x hfc hv h1 h2
      rw [hfc, hv, h1, h2]
    have hFw_re : (W1p.value (W12Complex.contDiffComp hF hM hF0 w).re : _ → ℝ)
        =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ (F (f x)).re := by
      filter_upwards [W12Complex.re_value_apply_ae (W12Complex.contDiffComp hF hM hF0 w),
        hFw_val] with x hre hfv
      rw [← hre, hfv]
    have hFw_im : (W1p.value (W12Complex.contDiffComp hF hM hF0 w).im : _ → ℝ)
        =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ (F (f x)).im := by
      filter_upwards [W12Complex.im_value_apply_ae (W12Complex.contDiffComp hF hM hF0 w),
        hFw_val] with x him hfv
      rw [← him, hfv]
    have htr_Fw : (W12Complex.frontierTrace hΩ hb (W12Complex.contDiffComp hF hM hF0 w) : _ → ℂ)
        =ᵐ[σ] fun x ↦ F (f x) := by
      have htrF_re := W1p.frontierTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top hΩ hb
        (Complex.continuous_re.comp (hF.continuous.comp hf_cont)).continuousOn hFw_re
      have htrF_im := W1p.frontierTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top hΩ hb
        (Complex.continuous_im.comp (hF.continuous.comp hf_cont)).continuousOn hFw_im
      filter_upwards [W12Complex.frontierTrace_apply_ae hΩ hb
        (W12Complex.contDiffComp hF hM hF0 w), htrF_re, htrF_im] with x h h1 h2
      rw [h, h1, h2]; exact complex_re_add_I_mul_im (F (f x))
    apply Lp.ext
    filter_upwards [htr_Fw,
      (hlip.comp_memLp hF0 (Lp.memLp (W12Complex.frontierTrace hΩ hb w))).coeFn_toLp,
      htr_w] with x h1 h2 h3
    rw [h1, h2, Function.comp_apply, h3]
  filter_upwards [Filter.EventuallyEq.of_eq (congrArg (fun g : Lp ℂ 2 σ ↦ (g : _ → ℂ)) heq),
    (hlip.comp_memLp hF0 (Lp.memLp (W12Complex.frontierTrace hΩ hb u))).coeFn_toLp] with x h1 h2
  exact h1.trans h2

/-- **Trace commutes with radial truncation**: on a bounded Lipschitz domain `Ω ⊆ ℝ × E`,
`tr(P u) = complexRadialTrunc (tr u)` a.e. on `∂Ω`. -/
theorem W12Complex.frontierTrace_radialTrunc_ae
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (u : W12Complex volume Ω) :
    ∀ᵐ x ∂(μHE[Module.finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E)))),
      W12Complex.frontierTrace hΩ hb (W12Complex.radialTrunc u) x =
        complexRadialTrunc (W12Complex.frontierTrace hΩ hb u x) := by
  have hconv : Tendsto (fun n ↦ W12Complex.frontierTrace hΩ hb
      (W12Complex.radialTruncApproxComp n u)) atTop
      (𝓝 (W12Complex.frontierTrace hΩ hb (W12Complex.radialTrunc u))) :=
    ((W12Complex.continuous_frontierTrace hΩ hb).tendsto _).comp
      (W12Complex.tendsto_radialTruncApproxComp u)
  obtain ⟨ns, hns, hae_sub⟩ := (tendstoInMeasure_of_tendsto_Lp hconv).exists_seq_tendsto_ae
  have htr_n : ∀ n, ∀ᵐ x ∂(μHE[Module.finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E)))),
      W12Complex.frontierTrace hΩ hb (W12Complex.radialTruncApproxComp n u) x =
        radialTruncApprox n (W12Complex.frontierTrace hΩ hb u x) := fun n ↦
    W12Complex.frontierTrace_contDiffComp_ae hΩ hb (M := 1)
      ((contDiff_radialTruncApprox n).of_le (by simp))
      (fun z ↦ by simpa using norm_fderiv_radialTruncApprox_le_one n z)
      (radialTruncApprox_zero n) u
  filter_upwards [hae_sub, ae_all_iff.mpr fun k ↦ htr_n (ns k)] with x hlim heq
  have hlim1 : Tendsto (fun k ↦ radialTruncApprox (ns k) (W12Complex.frontierTrace hΩ hb u x))
      atTop (𝓝 (W12Complex.frontierTrace hΩ hb (W12Complex.radialTrunc u) x)) :=
    hlim.congr fun k ↦ heq k
  have hlim2 : Tendsto (fun k ↦ radialTruncApprox (ns k) (W12Complex.frontierTrace hΩ hb u x))
      atTop (𝓝 (complexRadialTrunc (W12Complex.frontierTrace hΩ hb u x))) :=
    (tendsto_radialTruncApprox _).comp hns.tendsto_atTop
  exact tendsto_nhds_unique hlim1 hlim2

end FrontierTrace

end TauCeti

end
