module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Herglotz and Poisson Kernels on the Unit Circle Parameterization

Develops the unit-circle turn map `Complex.unitCircleTurn`, the Herglotz kernel
`Complex.herglotzTurn`, its complex derivative `Complex.herglotzTurnDeriv`, and the Poisson kernel
`Complex.poissonTurn` parameterized by `θ ∈ ℝ` (`e^{2πiθ}`). Establishes lower bounds on
`‖unitCircleTurn θ - z‖`, Lipschitz and derivative estimates for `herglotzTurn`, integral-kernel
bounds for `‖unitCircleTurn θ - z‖⁻³`, and the normalized Poisson integral identity and dyadic
interval approximations.

## Main declarations

* `Complex.unitCircleTurn`, `Complex.unitCircleTurn_def`, `Complex.unitCircleTurn_zero`,
  `Complex.norm_unitCircleTurn`, `Complex.unitCircleTurn_periodic`,
  `Complex.hasDerivAt_unitCircleTurn`, `Complex.r_mul_unitCircleTurn_mem_ball`,
  `Complex.unitCircleTurn_sub_ne_zero`, `Complex.one_sub_norm_le_norm_unitCircleTurn_sub`,
  `Complex.norm_unitCircleTurn_sub_le`, `Complex.norm_unitCircleTurn_sub_ofReal_ge`,
  `Complex.exists_norm_mul_unitCircleTurn`, `Complex.norm_unitCircleTurn_add_sub_ge`,
  `Complex.integral_inv_cube_unitCircleTurn_le`.
* `Complex.herglotzTurn`, `Complex.herglotzTurn_def`, `Complex.herglotzTurn_zero`,
  `Complex.continuous_herglotzTurn`, `Complex.hasDerivAt_herglotzTurn`,
  `Complex.norm_herglotzTurn_sub_le`.
* `Complex.herglotzTurnDeriv`, `Complex.herglotzTurnDeriv_def`,
  `Complex.continuous_herglotzTurnDeriv`, `Complex.norm_deriv_herglotzTurnDeriv_le`,
  `Complex.integral_herglotzTurnDeriv_zero`, `Complex.hasDerivAt_integral_herglotzTurn`.
* `Complex.poissonTurn`, `Complex.poissonTurn_def`, `Complex.poissonTurn_zero`,
  `Complex.re_herglotzTurn_eq_poissonTurn`, `Complex.poissonTurn_nonneg`,
  `Complex.poissonTurn_periodic`, `Complex.continuous_poissonTurn`,
  `Complex.integral_poissonTurn_eq_one`, `Complex.poisson_arc_conv_osc_le`,
  `Complex.tendsto_poissonTurn_dyadic_term`.
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Metric Set Topology
open scoped Real

section HerglotzPoisson

/-- The unit-circle parameterization `θ ↦ exp (2 * π * I * θ)`. -/
noncomputable def unitCircleTurn (θ : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * θ)

/-- Definitional unfolding of `Complex.unitCircleTurn`. -/
lemma unitCircleTurn_def (θ : ℝ) :
    unitCircleTurn θ = Complex.exp (2 * Real.pi * Complex.I * θ) := rfl

@[simp, grind =] lemma unitCircleTurn_zero : unitCircleTurn 0 = 1 := by
  simp [unitCircleTurn_def]

@[fun_prop] lemma continuous_unitCircleTurn : Continuous unitCircleTurn := by
  unfold unitCircleTurn; fun_prop

@[simp] lemma norm_unitCircleTurn (θ : ℝ) : ‖unitCircleTurn θ‖ = 1 := by
  rw [unitCircleTurn_def, show 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) =
    ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma unitCircleTurn_periodic (θ : ℝ) : unitCircleTurn (θ + 1) = unitCircleTurn θ := by
  rw [unitCircleTurn_def, unitCircleTurn_def,
    show 2 * (Real.pi : ℂ) * Complex.I * ((θ + 1 : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

lemma hasDerivAt_unitCircleTurn (θ : ℝ) :
    HasDerivAt unitCircleTurn (2 * Real.pi * Complex.I * unitCircleTurn θ) θ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))
      (2 * Real.pi * Complex.I) θ := by
    simpa [mul_one] using Complex.ofRealCLM.hasDerivAt.const_mul (2 * Real.pi * Complex.I : ℂ)
  refine (hlin.cexp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ ?_)).congr_deriv ?_
  · simp [unitCircleTurn_def]
  · simp [unitCircleTurn_def]; ring

lemma r_mul_unitCircleTurn_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    (r : ℂ) * unitCircleTurn θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0, norm_unitCircleTurn, mul_one]
  exact hr1

lemma unitCircleTurn_sub_ne_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (θ : ℝ) :
    unitCircleTurn θ - z ≠ 0 := by
  intro h; have h1 := congrArg (‖·‖) (sub_eq_zero.mp h)
  rw [norm_unitCircleTurn] at h1; linarith [mem_ball_zero_iff.mp hz]

lemma one_sub_norm_le_norm_unitCircleTurn_sub (z : ℂ) (θ : ℝ) :
    1 - ‖z‖ ≤ ‖unitCircleTurn θ - z‖ := by
  have h := norm_sub_norm_le (unitCircleTurn θ) z; rw [norm_unitCircleTurn] at h; linarith

lemma norm_unitCircleTurn_sub_le (θ₁ θ₂ : ℝ) :
    ‖unitCircleTurn θ₁ - unitCircleTurn θ₂‖ ≤ 2 * Real.pi * |θ₁ - θ₂| := by
  have hd : ∀ t : ℝ, HasDerivAt unitCircleTurn (2 * Real.pi * Complex.I * unitCircleTurn t) t ∧
      ‖2 * Real.pi * Complex.I * unitCircleTurn t‖ ≤ 2 * Real.pi := fun t ↦
    ⟨hasDerivAt_unitCircleTurn t, by
      rw [norm_mul, norm_mul, norm_mul, norm_unitCircleTurn, Complex.norm_I,
        Complex.norm_of_nonneg Real.pi_pos.le]; norm_num⟩
  rcases le_total θ₂ θ₁ with hle | hle
  · simpa [abs_of_nonneg (sub_nonneg.mpr hle)] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t _ ↦ (hd t).1.hasDerivWithinAt) (fun t _ ↦ (hd t).2) (convex_Icc θ₂ θ₁)
        (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
  · rw [norm_sub_rev, abs_sub_comm]
    simpa [abs_of_nonneg (sub_nonneg.mpr hle)] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t _ ↦ (hd t).1.hasDerivWithinAt) (fun t _ ↦ (hd t).2) (convex_Icc θ₁ θ₂)
        (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)

lemma norm_unitCircleTurn_sub_ofReal_ge {r t : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ht : |t| ≤ 1 / 2) : ((1 - r) + |t|) / 2 ≤ ‖unitCircleTurn t - (r : ℂ)‖ := by
  have hexp : unitCircleTurn t = ((Real.cos (2 * Real.pi * t) : ℝ) : ℂ) +
      ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I := by
    rw [unitCircleTurn_def, show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin]
  have hsq : ‖unitCircleTurn t - (r : ℂ)‖ ^ 2 =
      (1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, hexp]
    have hre : (((Real.cos (2 * Real.pi * t) : ℝ) : ℂ) +
        ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I - (r : ℂ)).re =
        Real.cos (2 * Real.pi * t) - r := by
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im]; ring
    have him : (((Real.cos (2 * Real.pi * t) : ℝ) : ℂ) +
        ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I - (r : ℂ)).im =
        Real.sin (2 * Real.pi * t) := by
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_im, Complex.I_im, Complex.I_re]; ring
    rw [Complex.normSq_apply, hre, him]
    have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    have hdc : Real.cos (2 * Real.pi * t) = 1 - 2 * Real.sin (Real.pi * t) ^ 2 := by
      rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul,
        ← Real.sin_sq_add_cos_sq (Real.pi * t)]; ring
    nlinarith [hsc, hdc]
  have hsin : 2 * |t| ≤ |Real.sin (Real.pi * t)| := by
    have hpt : |Real.pi * t| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
    have hj := Real.mul_abs_le_abs_sin hpt
    rw [abs_mul, abs_of_pos Real.pi_pos,
      show 2 / Real.pi * (Real.pi * |t|) = 2 * |t| by field_simp [Real.pi_ne_zero]] at hj
    exact hj
  have hsinsq : 4 * |t| ^ 2 ≤ Real.sin (Real.pi * t) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hsin 2
    rw [sq_abs] at h1; nlinarith
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), hsq]
  rcases le_or_gt (1 / 4 : ℝ) r with hr4 | hr4
  · have h4r : 4 * |t| ^ 2 ≤ 4 * r * Real.sin (Real.pi * t) ^ 2 := by
      nlinarith [hsinsq, sq_nonneg (Real.sin (Real.pi * t))]
    nlinarith [sq_nonneg (1 - r - |t|), abs_nonneg t]
  · nlinarith [abs_nonneg t, sq_nonneg r, mul_nonneg hr0 (sq_nonneg (Real.sin (Real.pi * t)))]

lemma exists_norm_mul_unitCircleTurn (z : ℂ) :
    ∃ φ₀ ∈ Set.Ico (0 : ℝ) 1, z = (‖z‖ : ℂ) * unitCircleTurn φ₀ := by
  by_cases hz : z = 0
  · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, by simp [hz]⟩
  · refine ⟨Int.fract (Complex.arg z / (2 * Real.pi)),
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
    have hturn : unitCircleTurn (Int.fract (Complex.arg z / (2 * Real.pi))) =
        Complex.exp (Complex.arg z * Complex.I) := by
      rw [Int.fract, unitCircleTurn_def, show 2 * (Real.pi : ℂ) * Complex.I *
          (((Complex.arg z / (2 * Real.pi) -
            (⌊Complex.arg z / (2 * Real.pi)⌋ : ℝ) : ℝ)) : ℂ) =
          (Complex.arg z : ℂ) * Complex.I -
            (⌊Complex.arg z / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi * Complex.I) by
          push_cast; field_simp [Real.pi_ne_zero],
        Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
    rw [hturn]; exact (Complex.norm_mul_exp_arg_mul_I z).symm

lemma norm_unitCircleTurn_add_sub_ge {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {φ₀ t : ℝ}
    (hz_eq : z = (‖z‖ : ℂ) * unitCircleTurn φ₀) (ht : |t| ≤ 1 / 2) :
    ((1 - ‖z‖) + |t|) / 2 ≤ ‖unitCircleTurn (φ₀ + t) - z‖ := by
  have hfact : unitCircleTurn (φ₀ + t) - z =
      unitCircleTurn φ₀ * (unitCircleTurn t - (‖z‖ : ℂ)) := by
    nth_rw 1 [hz_eq]
    rw [unitCircleTurn_def, unitCircleTurn_def, unitCircleTurn_def,
      show 2 * (Real.pi : ℂ) * Complex.I * ((φ₀ + t : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * φ₀ + 2 * Real.pi * Complex.I * t by push_cast; ring,
      Complex.exp_add]
    ring
  rw [hfact, norm_mul, norm_unitCircleTurn, one_mul]
  exact norm_unitCircleTurn_sub_ofReal_ge (norm_nonneg z) (mem_ball_zero_iff.mp hz) ht

/-- Herglotz–Riesz kernel `(e^{2πiθ} + z) / (e^{2πiθ} - z)` on the unit circle parameterization. -/
noncomputable def herglotzTurn (z : ℂ) (θ : ℝ) : ℂ :=
  (unitCircleTurn θ + z) / (unitCircleTurn θ - z)

/-- Definitional unfolding of `Complex.herglotzTurn`. -/
lemma herglotzTurn_def (z : ℂ) (θ : ℝ) :
    herglotzTurn z θ = (unitCircleTurn θ + z) / (unitCircleTurn θ - z) := rfl

@[simp] lemma herglotzTurn_zero (θ : ℝ) : herglotzTurn 0 θ = 1 := by
  rw [herglotzTurn_def, add_zero, sub_zero,
    div_self (norm_ne_zero_iff.mp (by rw [norm_unitCircleTurn]; norm_num))]

lemma continuous_herglotzTurn {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Continuous (herglotzTurn z) := by
  unfold herglotzTurn
  exact Continuous.div (by fun_prop) (by fun_prop) (unitCircleTurn_sub_ne_zero hz)

/-- Complex `z`-derivative `2 e^{2πiθ} / (e^{2πiθ} - z)^2` of `Complex.herglotzTurn`. -/
noncomputable def herglotzTurnDeriv (z : ℂ) (θ : ℝ) : ℂ :=
  2 * unitCircleTurn θ / (unitCircleTurn θ - z) ^ 2

/-- Definitional unfolding of `Complex.herglotzTurnDeriv`. -/
lemma herglotzTurnDeriv_def (z : ℂ) (θ : ℝ) :
    herglotzTurnDeriv z θ = 2 * unitCircleTurn θ / (unitCircleTurn θ - z) ^ 2 := rfl

lemma continuous_herglotzTurnDeriv {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Continuous (herglotzTurnDeriv z) := by
  unfold herglotzTurnDeriv
  exact Continuous.div (by fun_prop) (by fun_prop) fun θ ↦
    pow_ne_zero 2 (unitCircleTurn_sub_ne_zero hz θ)

lemma hasDerivAt_herglotzTurn {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (θ : ℝ) :
    HasDerivAt (fun ζ : ℂ ↦ herglotzTurn ζ θ) (herglotzTurnDeriv z θ) z := by
  have hne := unitCircleTurn_sub_ne_zero hz θ
  have h1 : HasDerivAt (fun ζ : ℂ ↦ unitCircleTurn θ + ζ) 1 z :=
    (hasDerivAt_id z).const_add (unitCircleTurn θ)
  have h2 : HasDerivAt (fun ζ : ℂ ↦ unitCircleTurn θ - ζ) (-1) z :=
    ((hasDerivAt_id z).neg.const_add (unitCircleTurn θ)).congr_of_eventuallyEq
      (Eventually.of_forall fun ζ ↦ (sub_eq_add_neg _ ζ).symm)
  exact (h1.div h2 hne).congr_deriv (by rw [herglotzTurnDeriv_def]; ring)

lemma norm_herglotzTurn_sub_le {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (θ₁ θ₂ : ℝ) :
    ‖herglotzTurn z θ₁ - herglotzTurn z θ₂‖ ≤ 4 * Real.pi * |θ₁ - θ₂| / (1 - ‖z‖) ^ 2 := by
  have hne1 := unitCircleTurn_sub_ne_zero hz θ₁
  have hne2 := unitCircleTurn_sub_ne_zero hz θ₂
  have hid : herglotzTurn z θ₁ - herglotzTurn z θ₂ =
      (-2 * z * (unitCircleTurn θ₁ - unitCircleTurn θ₂)) /
        ((unitCircleTurn θ₁ - z) * (unitCircleTurn θ₂ - z)) := by
    rw [herglotzTurn_def, herglotzTurn_def]; field_simp [hne1, hne2]; ring
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden : (1 - ‖z‖) ^ 2 ≤ ‖(unitCircleTurn θ₁ - z) * (unitCircleTurn θ₂ - z)‖ := by
    rw [norm_mul, sq]
    exact mul_le_mul (one_sub_norm_le_norm_unitCircleTurn_sub z θ₁)
      (one_sub_norm_le_norm_unitCircleTurn_sub z θ₂) (by linarith) (norm_nonneg _)
  have hnum : ‖-2 * z * (unitCircleTurn θ₁ - unitCircleTurn θ₂)‖ ≤ 4 * Real.pi * |θ₁ - θ₂| := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat]
    have h1 := norm_unitCircleTurn_sub_le θ₁ θ₂
    have h2 : 2 * ‖z‖ ≤ 2 := by linarith
    nlinarith [norm_nonneg (unitCircleTurn θ₁ - unitCircleTurn θ₂), Real.pi_pos,
      abs_nonneg (θ₁ - θ₂)]
  rw [hid, norm_div]
  exact (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden).trans
    (div_le_div_of_nonneg_right hnum (by positivity))

lemma norm_deriv_herglotzTurnDeriv_le {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (θ : ℝ) :
    HasDerivAt (herglotzTurnDeriv z)
      (2 * (2 * Real.pi * Complex.I * unitCircleTurn θ) *
        (-z - unitCircleTurn θ) / (unitCircleTurn θ - z) ^ 3) θ ∧
    ‖2 * (2 * Real.pi * Complex.I * unitCircleTurn θ) *
      (-z - unitCircleTurn θ) / (unitCircleTurn θ - z) ^ 3‖ ≤
      8 * Real.pi / ‖unitCircleTurn θ - z‖ ^ 3 := by
  have hne := unitCircleTurn_sub_ne_zero hz θ
  have hu := hasDerivAt_unitCircleTurn θ
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * unitCircleTurn t)
      (2 * (2 * Real.pi * Complex.I * unitCircleTurn θ)) θ := hu.const_mul 2
  have hsub : HasDerivAt (fun t : ℝ ↦ unitCircleTurn t - z)
      (2 * Real.pi * Complex.I * unitCircleTurn θ) θ := hu.sub_const z
  have hden : HasDerivAt (fun t : ℝ ↦ (unitCircleTurn t - z) ^ 2)
      ((2 : ℕ) * (unitCircleTurn θ - z) ^ (2 - 1) *
        (2 * Real.pi * Complex.I * unitCircleTurn θ)) θ := hsub.pow 2
  refine ⟨(hnum.div hden (pow_ne_zero 2 hne)).congr_deriv ?_, ?_⟩
  · push_cast; field_simp [hne]; ring
  · rw [norm_div, norm_pow, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_I, norm_unitCircleTurn, Complex.norm_of_nonneg Real.pi_pos.le]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hsum : ‖-z - unitCircleTurn θ‖ ≤ 2 := by
      have h := norm_sub_le (-z) (unitCircleTurn θ)
      rw [norm_neg, norm_unitCircleTurn] at h
      linarith [mem_ball_zero_iff.mp hz]
    nlinarith [Real.pi_pos]

lemma integral_herglotzTurnDeriv_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∫ θ in (0 : ℝ)..1, herglotzTurnDeriv z θ = 0 := by
  have hc_ne : (-Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  let F : ℝ → ℂ := fun θ ↦ ((unitCircleTurn θ - z) * (-Real.pi * Complex.I))⁻¹
  have hd : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt F (herglotzTurnDeriv z θ) θ := fun θ _ ↦ by
    have hne := unitCircleTurn_sub_ne_zero hz θ
    have hinner : HasDerivAt (fun t : ℝ ↦ (unitCircleTurn t - z) * (-Real.pi * Complex.I))
        ((2 * Real.pi * Complex.I * unitCircleTurn θ) * (-Real.pi * Complex.I)) θ :=
      ((hasDerivAt_unitCircleTurn θ).sub_const z).mul_const _
    refine (hinner.inv (mul_ne_zero hne hc_ne)).congr_deriv ?_
    rw [herglotzTurnDeriv_def]; field_simp [hne, Real.pi_ne_zero, Complex.I_ne_zero]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_herglotzTurnDeriv hz).intervalIntegrable (μ := volume) 0 1)]
  dsimp [F]
  rw [show (1 : ℝ) = 0 + 1 by ring, unitCircleTurn_periodic 0, sub_self]

lemma hasDerivAt_integral_herglotzTurn (u v : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (fun ζ : ℂ ↦ ∫ θ in u..v, herglotzTurn ζ θ)
      (∫ θ in u..v, herglotzTurnDeriv z θ) z := by
  set R₀ : ℝ := (1 + ‖z‖) / 2
  have hR₀_lt : R₀ < 1 := by dsimp [R₀]; linarith [mem_ball_zero_iff.mp hz]
  have hz_R₀ : z ∈ ball (0 : ℂ) R₀ := by
    rw [mem_ball_zero_iff]; dsimp [R₀]; linarith [mem_ball_zero_iff.mp hz]
  have hnhds : ball (0 : ℂ) R₀ ∈ 𝓝 z := isOpen_ball.mem_nhds hz_R₀
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := herglotzTurn) (F' := herglotzTurnDeriv)
    (bound := fun _ ↦ 2 / (1 - R₀) ^ 2) hnhds ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hnhds] with ζ hζ
    exact (continuous_herglotzTurn (ball_subset_ball hR₀_lt.le hζ)).aestronglyMeasurable
  · exact (continuous_herglotzTurn hz).intervalIntegrable u v
  · exact (continuous_herglotzTurnDeriv hz).aestronglyMeasurable
  · refine Eventually.of_forall fun θ _ ζ hζ ↦ ?_
    rw [herglotzTurnDeriv_def, norm_div, norm_mul, Complex.norm_ofNat, norm_unitCircleTurn, mul_one,
      norm_pow]
    refine div_le_div_of_nonneg_left zero_le_two (by positivity)
      (pow_le_pow_left₀ (by linarith) ?_ 2)
    linarith [one_sub_norm_le_norm_unitCircleTurn_sub ζ θ, mem_ball_zero_iff.mp hζ]
  · exact Eventually.of_forall fun θ _ ζ hζ ↦
      hasDerivAt_herglotzTurn (ball_subset_ball hR₀_lt.le hζ) θ

lemma integral_inv_cube_unitCircleTurn_le {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∫ θ in (0 : ℝ)..1, (‖unitCircleTurn θ - z‖ ^ 3)⁻¹ ≤ 16 / (1 - ‖z‖) ^ 2 := by
  obtain ⟨φ₀, -, hz_eq⟩ := exists_norm_mul_unitCircleTurn z
  let g : ℝ → ℝ := fun θ ↦ (‖unitCircleTurn θ - z‖ ^ 3)⁻¹
  have hg_per : Function.Periodic g 1 := fun θ ↦ by simp only [g, unitCircleTurn_periodic]
  have hg_cont : Continuous g := Continuous.inv₀ (by fun_prop) fun θ ↦
    pow_ne_zero 3 (norm_ne_zero_iff.mpr (unitCircleTurn_sub_ne_zero hz θ))
  have hper_eq : ∫ θ in (0 : ℝ)..1, g θ = ∫ θ in (φ₀ - 1 / 2)..(φ₀ - 1 / 2 + 1), g θ := by
    simpa [zero_add] using (hg_per.intervalIntegral_add_eq 0 (φ₀ - 1 / 2))
  have hshift : ∫ θ in (φ₀ - 1 / 2)..(φ₀ - 1 / 2 + 1), g θ =
      ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g (φ₀ + t) := by
    have h := (intervalIntegral.integral_comp_add_left g φ₀
      (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))).symm
    rwa [show φ₀ + (-1 / 2 : ℝ) = φ₀ - 1 / 2 by ring,
      show φ₀ + (1 / 2 : ℝ) = φ₀ - 1 / 2 + 1 by ring] at h
  rw [hper_eq, hshift]
  set δ : ℝ := 1 - ‖z‖
  have hδ : 0 < δ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  have hpt : ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2), g (φ₀ + t) ≤ 8 * ((δ + |t|) ^ 3)⁻¹ := by
    intro t ht
    have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have hch := norm_unitCircleTurn_add_sub_ge hz hz_eq ht_abs
    have hcube := pow_le_pow_left₀ (by positivity) hch 3
    rw [div_pow, show (2 : ℝ) ^ 3 = 8 by norm_num] at hcube
    have hinv : (‖unitCircleTurn (φ₀ + t) - z‖ ^ 3)⁻¹ ≤ (((δ + |t|) ^ 3 / 8))⁻¹ :=
      inv_anti₀ (by positivity) hcube
    rwa [inv_div, div_eq_mul_inv] at hinv
  have hmaj_cont : Continuous fun t : ℝ ↦ 8 * ((δ + |t|) ^ 3)⁻¹ :=
    continuous_const.mul (Continuous.inv₀ (by fun_prop) fun t ↦ pow_ne_zero 3 (by positivity))
  have hmono : (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g (φ₀ + t)) ≤
      ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), 8 * ((δ + |t|) ^ 3)⁻¹ :=
    intervalIntegral.integral_mono_on (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
      ((hg_cont.comp (continuous_const.add continuous_id)).intervalIntegrable (μ := volume) _ _)
      (hmaj_cont.intervalIntegrable (μ := volume) _ _) hpt
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hmaj_cont.intervalIntegrable (μ := volume) (-1 / 2 : ℝ) 0)
    (hmaj_cont.intervalIntegrable (μ := volume) 0 (1 / 2 : ℝ))
  have hneg : ∫ t in (-1 / 2 : ℝ)..0, 8 * ((δ + |t|) ^ 3)⁻¹ =
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ), 8 * ((δ + |t|) ^ 3)⁻¹ := by
    have hn := intervalIntegral.integral_comp_neg
      (fun t : ℝ ↦ 8 * ((δ + |t|) ^ 3)⁻¹) (a := (-1 / 2 : ℝ)) (b := 0)
    have hcongr : (∫ t in (-1 / 2 : ℝ)..0, 8 * ((δ + |-t|) ^ 3)⁻¹) =
        ∫ t in (-1 / 2 : ℝ)..0, 8 * ((δ + |t|) ^ 3)⁻¹ :=
      intervalIntegral.integral_congr fun t _ ↦ by rw [abs_neg]
    rw [neg_zero, show -(-1 / 2 : ℝ) = (1 / 2 : ℝ) by ring, hcongr] at hn
    exact hn
  have hhalf : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), 8 * ((δ + |t|) ^ 3)⁻¹ ≤ 4 / δ ^ 2 := by
    have heq : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), 8 * ((δ + |t|) ^ 3)⁻¹ =
        ∫ t in (0 : ℝ)..(1 / 2 : ℝ), 8 * ((δ + t) ^ 3)⁻¹ :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le (by norm_num)] at ht; rw [abs_of_nonneg ht.1]
    let G : ℝ → ℝ := fun t ↦ -4 * ((δ + t) ^ 2)⁻¹
    have hGd : ∀ t ∈ uIcc (0 : ℝ) (1 / 2), HasDerivAt G (8 * ((δ + t) ^ 3)⁻¹) t := fun t ht ↦ by
      rw [uIcc_of_le (by norm_num)] at ht
      have hpos : 0 < δ + t := add_pos_of_pos_of_nonneg hδ ht.1
      have hd_lin : HasDerivAt (fun s : ℝ ↦ δ + s) 1 t := (hasDerivAt_id t).const_add δ
      have hd1 : HasDerivAt (fun s : ℝ ↦ (δ + s) ^ 2)
          ((2 : ℕ) * (δ + t) ^ (2 - 1) * 1) t := hd_lin.pow 2
      refine ((hd1.inv (pow_ne_zero 2 hpos.ne')).const_mul (-4 : ℝ)).congr_deriv ?_
      field_simp [hpos.ne']; ring
    have hcont2 : ContinuousOn (fun t : ℝ ↦ 8 * ((δ + t) ^ 3)⁻¹) (uIcc (0 : ℝ) (1 / 2)) := by
      rw [uIcc_of_le (by norm_num)]
      exact continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t ht ↦
        pow_ne_zero 3 (add_pos_of_pos_of_nonneg hδ ht.1).ne')
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hGd
      (hcont2.intervalIntegrable (μ := volume))]
    dsimp [G]; rw [add_zero]
    have hnn : 0 ≤ ((δ + 1 / 2) ^ 2)⁻¹ := by positivity
    linarith [show -4 * (δ ^ 2)⁻¹ = -(4 / δ ^ 2) by ring]
  have h8 : ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), 8 * ((δ + |t|) ^ 3)⁻¹ ≤ 8 / δ ^ 2 := by
    calc ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), 8 * ((δ + |t|) ^ 3)⁻¹
        = (∫ t in (-1 / 2 : ℝ)..0, 8 * ((δ + |t|) ^ 3)⁻¹) +
            ∫ t in (0 : ℝ)..(1 / 2 : ℝ), 8 * ((δ + |t|) ^ 3)⁻¹ := hsplit.symm
      _ = 2 * ∫ t in (0 : ℝ)..(1 / 2 : ℝ), 8 * ((δ + |t|) ^ 3)⁻¹ := by rw [hneg, two_mul]
      _ ≤ 2 * (4 / δ ^ 2) := mul_le_mul_of_nonneg_left hhalf zero_le_two
      _ = 8 / δ ^ 2 := by ring
  exact hmono.trans (h8.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)))

/-- Poisson kernel `(1 - r ^ 2) / ‖e^{2πiψ} - r‖ ^ 2` on the unit circle parameterization. -/
noncomputable def poissonTurn (r ψ : ℝ) : ℝ :=
  (1 - r ^ 2) / ‖unitCircleTurn ψ - (r : ℂ)‖ ^ 2

/-- Definitional unfolding of `Complex.poissonTurn`. -/
lemma poissonTurn_def (r ψ : ℝ) :
    poissonTurn r ψ = (1 - r ^ 2) / ‖unitCircleTurn ψ - (r : ℂ)‖ ^ 2 := rfl

@[simp] lemma poissonTurn_zero (ψ : ℝ) : poissonTurn 0 ψ = 1 := by
  rw [poissonTurn_def, Complex.ofReal_zero, sub_zero, norm_unitCircleTurn]; norm_num

lemma re_herglotzTurn_eq_poissonTurn (r φ θ : ℝ) :
    (herglotzTurn ((r : ℂ) * unitCircleTurn φ) θ).re = poissonTurn r (θ - φ) := by
  have hre : ∀ a b : ℂ, ((a + b) / (a - b)).re = (‖a‖ ^ 2 - ‖b‖ ^ 2) / ‖a - b‖ ^ 2 := fun a b ↦ by
    have h := congr_fun (poissonKernel_eq_re_herglotzRieszKernel (c := 0) (w := b)) a
    simpa [poissonKernel_def, herglotzRieszKernel_def] using h.symm
  rw [herglotzTurn_def, hre, norm_unitCircleTurn, one_pow, norm_mul, norm_unitCircleTurn, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, poissonTurn_def]
  have hturn : unitCircleTurn θ - (r : ℂ) * unitCircleTurn φ =
      unitCircleTurn φ * (unitCircleTurn (θ - φ) - (r : ℂ)) := by
    rw [unitCircleTurn_def, unitCircleTurn_def, unitCircleTurn_def,
      show 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) =
        2 * Real.pi * Complex.I * φ + 2 * Real.pi * Complex.I * ((θ - φ : ℝ) : ℂ) by
        push_cast; ring, Complex.exp_add]; ring
  rw [hturn, norm_mul, norm_unitCircleTurn, one_mul]

lemma poissonTurn_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ψ : ℝ) :
    0 ≤ poissonTurn r ψ :=
  div_nonneg (by nlinarith) (sq_nonneg _)

lemma poissonTurn_periodic (r : ℝ) : Function.Periodic (poissonTurn r) 1 := fun ψ ↦ by
  simp only [poissonTurn_def, unitCircleTurn_periodic]

lemma continuous_poissonTurn {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (poissonTurn r) := by
  unfold poissonTurn
  refine Continuous.div continuous_const (by fun_prop) fun ψ ↦
    pow_ne_zero 2 (norm_ne_zero_iff.mpr ?_)
  exact unitCircleTurn_sub_ne_zero
    (by rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0]; exact hr1) ψ

lemma integral_poissonTurn_eq_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ ψ in (0 : ℝ)..1, poissonTurn r ψ = 1 := by
  let g : ℂ → ℂ := fun ζ ↦ (1 + (r : ℂ) * ζ) / (1 - (r : ℂ) * ζ)
  have hr_inv : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
  have hr_rad : (1 : ℝ) < (1 + r⁻¹) / 2 := by linarith
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) ((1 + r⁻¹) / 2)) := by
    refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun ζ hζ h0 ↦ ?_
    have h1 : (r : ℂ) * ζ = 1 := (sub_eq_zero.mp h0).symm
    have hn := congrArg (‖·‖) h1
    rw [norm_mul, Complex.norm_of_nonneg hr0.le, norm_one] at hn
    have hζ_eq : ‖ζ‖ = r⁻¹ := eq_inv_of_mul_eq_one_right hn
    linarith [mem_ball_zero_iff.mp hζ]
  have hg_dc : DiffContOnCl ℂ g (ball (0 : ℂ) |(1 : ℝ)|) := by
    rw [abs_one]
    exact (hg_diff.mono (closedBall_subset_ball hr_rad)).diffContOnCl_ball subset_rfl
  have hmv := hg_dc.circleAverage
  have hg0 : g 0 = 1 := by simp [g]
  rw [hg0, Real.circleAverage_def, Complex.real_smul] at hmv
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun φ : ℝ ↦ g (circleMap 0 1 φ)) (a := (0 : ℝ)) (b := 1)
    (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  simp only [mul_zero, mul_one, Complex.real_smul] at hsub
  have h1 : ∫ ψ in (0 : ℝ)..1, g (circleMap 0 1 (2 * Real.pi * ψ)) = 1 := by
    rw [hsub, hmv]
  have hre_eq : ∀ ψ : ℝ, (g (circleMap 0 1 (2 * Real.pi * ψ))).re = poissonTurn r ψ := fun ψ ↦ by
    have hcm : circleMap 0 1 (2 * Real.pi * ψ) = unitCircleTurn ψ := by
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, unitCircleTurn_def]
      congr 1; push_cast; ring
    have hg_eq : g (unitCircleTurn ψ) = herglotzTurn ((r : ℂ) * unitCircleTurn 0) (-ψ) := by
      have h0 : unitCircleTurn 0 = 1 := unitCircleTurn_zero
      have hneg : unitCircleTurn (-ψ) = (unitCircleTurn ψ)⁻¹ := by
        rw [unitCircleTurn_def, unitCircleTurn_def,
          show 2 * (Real.pi : ℂ) * Complex.I * ((-ψ : ℝ) : ℂ) =
            -(2 * Real.pi * Complex.I * (ψ : ℂ)) by push_cast; ring, Complex.exp_neg]
      have hu_ne : unitCircleTurn ψ ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [norm_unitCircleTurn]; norm_num)
      have hden1 : 1 - (r : ℂ) * unitCircleTurn ψ ≠ 0 := by
        intro heq; have hn := congrArg (‖·‖) (sub_eq_zero.mp heq).symm
        rw [norm_mul, norm_unitCircleTurn, mul_one, Complex.norm_of_nonneg hr0.le, norm_one] at hn
        linarith
      have hden2 : (unitCircleTurn ψ)⁻¹ - (r : ℂ) ≠ 0 := by
        intro heq; apply hden1
        have hm : ((unitCircleTurn ψ)⁻¹ - (r : ℂ)) * unitCircleTurn ψ = 0 := by rw [heq, zero_mul]
        rw [sub_mul, inv_mul_cancel₀ hu_ne] at hm
        exact hm
      rw [h0, mul_one, herglotzTurn_def, hneg]; dsimp [g]
      field_simp [hu_ne, hden1, hden2]
    have hpsym : poissonTurn r (-ψ) = poissonTurn r ψ := by
      rw [poissonTurn_def, poissonTurn_def]; congr 2
      have hconj : starRingEnd ℂ (unitCircleTurn ψ - (r : ℂ)) = unitCircleTurn (-ψ) - (r : ℂ) := by
        rw [map_sub, Complex.conj_ofReal, unitCircleTurn_def, unitCircleTurn_def,
          show 2 * (Real.pi : ℂ) * Complex.I * (ψ : ℂ) =
            ((2 * Real.pi * ψ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
          show 2 * (Real.pi : ℂ) * Complex.I * ((-ψ : ℝ) : ℂ) =
            ((2 * Real.pi * ψ : ℝ) : ℂ) * -Complex.I by push_cast; ring]
      rw [← hconj, Complex.norm_conj]
    rw [hcm, hg_eq, re_herglotzTurn_eq_poissonTurn, sub_zero, hpsym]
  have hint_g :
      IntervalIntegrable (fun ψ : ℝ ↦ g (circleMap 0 1 (2 * Real.pi * ψ))) volume 0 1 := by
    refine (hg_diff.continuousOn.comp_continuous (by fun_prop) fun ψ ↦ ?_).intervalIntegrable 0 1
    rw [mem_ball_zero_iff, circleMap, zero_add, Complex.ofReal_one, one_mul,
      Complex.norm_exp_ofReal_mul_I]; exact hr_rad
  have hre_int := Complex.reCLM.intervalIntegral_comp_comm hint_g
  simp only [Complex.reCLM_apply] at hre_int
  have hcongr : (∫ ψ in (0 : ℝ)..1, poissonTurn r ψ) =
      ∫ ψ in (0 : ℝ)..1, (g (circleMap 0 1 (2 * Real.pi * ψ))).re :=
    intervalIntegral.integral_congr fun ψ _ ↦ (hre_eq ψ).symm
  rw [hcongr, hre_int, h1, Complex.one_re]

lemma poisson_arc_conv_osc_le (a b : ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (h : ℝ)
    (hh : 0 ≤ h) (θ : ℝ) :
    |(∫ φ in a..b, poissonTurn r (θ - φ)) - ∫ φ in a..b, poissonTurn r (θ + h - φ)| ≤
      ∫ s in (0 : ℝ)..h, (poissonTurn r (θ + s - a) + poissonTurn r (θ + s - b)) := by
  have hp_cont := continuous_poissonTurn hr0.le hr1
  have hp_nn := poissonTurn_nonneg hr0.le hr1
  let ψ : ℝ → ℝ := fun t ↦ ∫ φ in a..b, poissonTurn r (t - φ)
  have hψ_eq : ∀ t : ℝ, ψ t = ∫ u in (t - b)..(t - a), poissonTurn r u := fun t ↦
    intervalIntegral.integral_comp_sub_left (poissonTurn r) t (a := a) (b := b)
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (poissonTurn r (t - a) - poissonTurn r (t - b)) t :=
    fun t ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ ∫ u in (0 : ℝ)..(s - a), poissonTurn r u)
          (poissonTurn r (t - a)) t := by
        refine (((intervalIntegral.integral_hasStrictDerivAt_right
          (hp_cont.intervalIntegrable (μ := volume) 0 (t - a))
          (hp_cont.stronglyMeasurableAtFilter volume (𝓝 (t - a)))
          hp_cont.continuousAt).hasDerivAt.comp t
            ((hasDerivAt_id t).sub_const a)).congr_deriv ?_).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
        ring
      have hd2 : HasDerivAt (fun s : ℝ ↦ ∫ u in (0 : ℝ)..(s - b), poissonTurn r u)
          (poissonTurn r (t - b)) t := by
        refine (((intervalIntegral.integral_hasStrictDerivAt_right
          (hp_cont.intervalIntegrable (μ := volume) 0 (t - b))
          (hp_cont.stronglyMeasurableAtFilter volume (𝓝 (t - b)))
          hp_cont.continuousAt).hasDerivAt.comp t
            ((hasDerivAt_id t).sub_const b)).congr_deriv ?_).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
        ring
      refine (hd1.sub hd2).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
      dsimp only [Pi.sub_apply]
      rw [hψ_eq s, ← intervalIntegral.integral_add_adjacent_intervals
        (hp_cont.intervalIntegrable (μ := volume) 0 (s - b))
        (hp_cont.intervalIntegrable (μ := volume) (s - b) (s - a))]
      ring
  let W : ℝ → ℝ := fun t ↦ poissonTurn r (t - a) + poissonTurn r (t - b)
  have hW_cont : Continuous W :=
    (hp_cont.comp (continuous_id.sub continuous_const)).add
      (hp_cont.comp (continuous_id.sub continuous_const))
  have hd_cont : Continuous fun t : ℝ ↦ poissonTurn r (t - a) - poissonTurn r (t - b) :=
    (hp_cont.comp (continuous_id.sub continuous_const)).sub
      (hp_cont.comp (continuous_id.sub continuous_const))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hψ_deriv t) (hd_cont.intervalIntegrable (μ := volume) θ (θ + h))
  have hle : (∫ t in θ..(θ + h), ‖poissonTurn r (t - a) - poissonTurn r (t - b)‖) ≤
      ∫ t in θ..(θ + h), W t :=
    intervalIntegral.integral_mono_on (by linarith)
      (hd_cont.norm.intervalIntegrable (μ := volume) θ (θ + h))
      (hW_cont.intervalIntegrable (μ := volume) θ (θ + h)) fun t _ ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hp_nn _), abs_of_nonneg (hp_nn _)])
  have hcomp := (intervalIntegral.integral_comp_add_left W θ (a := 0) (b := h)).symm
  rw [add_zero] at hcomp
  calc |ψ θ - ψ (θ + h)|
      = ‖∫ t in θ..(θ + h), (poissonTurn r (t - a) - poissonTurn r (t - b))‖ := by
          rw [abs_sub_comm, ← hftc, Real.norm_eq_abs]
    _ ≤ ∫ t in θ..(θ + h), ‖poissonTurn r (t - a) - poissonTurn r (t - b)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ ≤ ∫ t in θ..(θ + h), W t := hle
    _ = ∫ s in (0 : ℝ)..h, W (θ + s) := hcomp

private lemma poissonTurn_complement_le {u v φ δ : ℝ} (hv1_le_u : v - 1 ≤ u)
    (hδ : 0 < δ) (hδu : δ ≤ φ - u) (hδv : δ ≤ v - φ) (hδ14 : δ ≤ 1 / 4)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ θ in (v - 1)..u, poissonTurn r (θ - φ) ≤ (1 - r ^ 2) / (δ / 2) ^ 2 := by
  have hp_cont := continuous_poissonTurn hr0.le hr1
  have h1r_nn : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hpt : ∀ θ ∈ Icc (v - 1) u, poissonTurn r (θ - φ) ≤ (1 - r ^ 2) / (δ / 2) ^ 2 := by
    intro θ ⟨hθ1, hθ2⟩
    set Δ := θ - φ
    set nsh : ℤ := if Δ < -1 / 2 then 1 else 0
    set t := Δ + (nsh : ℝ)
    have hΔ_hi : Δ ≤ -δ := by dsimp [Δ]; linarith
    have hΔ_lo : -(1 - δ) ≤ Δ := by dsimp [Δ]; linarith
    have ht_bd : |t| ≤ 1 / 2 := by
      dsimp [t, nsh]; split_ifs with h1
      · rw [Int.cast_one, abs_le]; constructor <;> linarith
      · rw [Int.cast_zero, add_zero, abs_le]; constructor <;> linarith
    have ht_lb : δ ≤ |t| := by
      dsimp [t, nsh]; split_ifs with h1
      · rw [Int.cast_one, abs_of_nonneg (by linarith)]; linarith
      · rw [Int.cast_zero, add_zero, abs_of_nonpos (by linarith)]; linarith
    have hut : unitCircleTurn t = unitCircleTurn Δ := by
      have hper : Function.Periodic unitCircleTurn 1 := unitCircleTurn_periodic
      have hsh : t = Δ + (nsh : ℝ) * 1 := by dsimp [t]; ring
      rw [hsh]; exact hper.int_mul nsh Δ
    have hch := norm_unitCircleTurn_sub_ofReal_ge hr0.le hr1 ht_bd
    rw [hut] at hch
    have hlb : δ / 2 ≤ ‖unitCircleTurn Δ - (r : ℂ)‖ := by linarith
    rw [poissonTurn_def]
    exact div_le_div_of_nonneg_left h1r_nn (by positivity)
      (pow_le_pow_left₀ (by positivity) hlb 2)
  have hm := intervalIntegral.integral_mono_on hv1_le_u
    ((hp_cont.comp (continuous_id.sub continuous_const)).intervalIntegrable
      (μ := volume) (v - 1) u) intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  exact hm.trans (mul_le_of_le_one_left (div_nonneg h1r_nn (by positivity))
    (by linarith))

lemma tendsto_poissonTurn_dyadic_term {N j i : ℕ} (hj : j < 2 ^ N) (hi : i < 2 ^ N)
    {φ : ℝ} (hφu : (j : ℝ) / (2 : ℝ) ^ N < φ) (hφv : φ < ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) :
    Tendsto (fun r : ℝ ↦
      ∫ θ in ((i : ℝ) / (2 : ℝ) ^ N)..(((i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N),
        poissonTurn r (θ - φ))
      (𝓝[<] (1 : ℝ)) (𝓝 (if i = j then (1 : ℝ) else 0)) := by
  set u : ℝ := (j : ℝ) / (2 : ℝ) ^ N
  set v : ℝ := ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N
  have huv_len : v - u = (2 : ℝ)⁻¹ ^ N := by dsimp [u, v]; push_cast; rw [inv_pow]; ring
  have hv1_le_u : v - 1 ≤ u := by
    have : (2 : ℝ)⁻¹ ^ N ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    linarith [huv_len]
  set δ : ℝ := min (min (φ - u) (v - φ)) (1 / 4)
  have hδ : 0 < δ := lt_min (lt_min (sub_pos.mpr hφu) (sub_pos.mpr hφv)) (by norm_num)
  have hδu : δ ≤ φ - u := (min_le_left _ _).trans (min_le_left _ _)
  have hδv : δ ≤ v - φ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ14 : δ ≤ 1 / 4 := min_le_right _ _
  have htail_lim : Tendsto (fun r : ℝ ↦ (1 - r ^ 2) / (δ / 2) ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hc : Continuous fun r : ℝ ↦ (1 - r ^ 2) / (δ / 2) ^ 2 := by fun_prop
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
    Metric.tendsto_nhds.mp htail_lim ε hε] with r ⟨hr0, hr1⟩ hr_eps
  rw [Real.dist_eq, sub_zero] at hr_eps
  have hp_cont := continuous_poissonTurn hr0.le hr1
  have hp_nn := poissonTurn_nonneg hr0.le hr1
  have hp_per := poissonTurn_periodic r
  have hcs : Continuous fun θ : ℝ ↦ poissonTurn r (θ - φ) :=
    hp_cont.comp (continuous_id.sub continuous_const)
  have hcomp_ub := poissonTurn_complement_le hv1_le_u hδ hδu hδv hδ14 hr0 hr1
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, Real.dist_eq]
    have hfull2 : ∫ θ in (v - 1)..v, poissonTurn r (θ - φ) = 1 := by
      rw [intervalIntegral.integral_comp_sub_right (poissonTurn r) φ,
        show v - φ = (v - 1 - φ) + 1 by ring,
        hp_per.intervalIntegral_add_eq (v - 1 - φ) 0, zero_add,
        integral_poissonTurn_eq_one hr0 hr1]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hcs.intervalIntegrable (μ := volume) (v - 1) u)
      (hcs.intervalIntegrable (μ := volume) u v)
    have hcomp_eq : 1 - ∫ θ in u..v, poissonTurn r (θ - φ) =
        ∫ θ in (v - 1)..u, poissonTurn r (θ - φ) := by linarith [hfull2, hadj]
    have hcomp_nn : 0 ≤ ∫ θ in (v - 1)..u, poissonTurn r (θ - φ) :=
      intervalIntegral.integral_nonneg hv1_le_u fun θ _ ↦ hp_nn _
    rw [abs_sub_comm, hcomp_eq, abs_of_nonneg hcomp_nn]
    exact hcomp_ub.trans_lt (lt_of_le_of_lt (le_abs_self _) hr_eps)
  · simp only [hij, ↓reduceIte, Real.dist_eq, sub_zero]
    set ui : ℝ := (i : ℝ) / (2 : ℝ) ^ N
    set vi : ℝ := ((i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N
    have huivi : ui ≤ vi := by dsimp [ui, vi]; gcongr; omega
    have hnn : 0 ≤ ∫ θ in ui..vi, poissonTurn r (θ - φ) :=
      intervalIntegral.integral_nonneg huivi fun θ _ ↦ hp_nn _
    rw [abs_of_nonneg hnn]
    have hsub_ext : ∫ θ in ui..vi, poissonTurn r (θ - φ) ≤
        ∫ θ in (v - 1)..u, poissonTurn r (θ - φ) := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hv1_le_ui : v - 1 ≤ ui := by
          have h0 : 0 ≤ ui := by positivity
          have hv_le1 : v ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hj)
          linarith
        have hvi_le_u : vi ≤ u := by dsimp [vi, u]; gcongr; exact_mod_cast hlt
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hcs.intervalIntegrable (μ := volume) (v - 1) ui)
          (hcs.intervalIntegrable (μ := volume) ui vi)
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hcs.intervalIntegrable (μ := volume) (v - 1) vi)
          (hcs.intervalIntegrable (μ := volume) vi u)
        have hn1 : 0 ≤ ∫ θ in (v - 1)..ui, poissonTurn r (θ - φ) :=
          intervalIntegral.integral_nonneg hv1_le_ui fun θ _ ↦ hp_nn _
        have hn2 : 0 ≤ ∫ θ in vi..u, poissonTurn r (θ - φ) :=
          intervalIntegral.integral_nonneg hvi_le_u fun θ _ ↦ hp_nn _
        linarith
      · have hsh : ∫ θ in ui..vi, poissonTurn r (θ - φ) =
            ∫ θ in (ui - 1)..(vi - 1), poissonTurn r (θ - φ) := by
          have hc1 := intervalIntegral.integral_comp_sub_right
            (fun θ ↦ poissonTurn r (θ - φ)) 1 (a := ui) (b := vi)
          rw [← hc1]
          exact intervalIntegral.integral_congr fun θ _ ↦ by
            have hp := hp_per (θ - 1 - φ)
            rwa [show θ - 1 - φ + 1 = θ - φ by ring] at hp
        rw [hsh]
        have hv1_le : v - 1 ≤ ui - 1 := by
          have : v ≤ ui := by dsimp [v, ui]; gcongr; exact_mod_cast hgt
          linarith
        have hvi1_le_u : vi - 1 ≤ u := by
          have hvi_le1 : vi ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hi)
          have hu0 : 0 ≤ u := by positivity
          linarith
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hcs.intervalIntegrable (μ := volume) (v - 1) (ui - 1))
          (hcs.intervalIntegrable (μ := volume) (ui - 1) (vi - 1))
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hcs.intervalIntegrable (μ := volume) (v - 1) (vi - 1))
          (hcs.intervalIntegrable (μ := volume) (vi - 1) u)
        have hn1 : 0 ≤ ∫ θ in (v - 1)..(ui - 1), poissonTurn r (θ - φ) :=
          intervalIntegral.integral_nonneg hv1_le fun θ _ ↦ hp_nn _
        have hn2 : 0 ≤ ∫ θ in (vi - 1)..u, poissonTurn r (θ - φ) :=
          intervalIntegral.integral_nonneg hvi1_le_u fun θ _ ↦ hp_nn _
        linarith
    exact (hsub_ext.trans hcomp_ub).trans_lt (lt_of_le_of_lt (le_abs_self _) hr_eps)

end HerglotzPoisson

end Complex
