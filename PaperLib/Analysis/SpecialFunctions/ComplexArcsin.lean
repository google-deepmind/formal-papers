module

public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complex Inverse Sine on the Open Unit Disk

This module defines the principal complex inverse sine `Complex.arcsin` on `ℂ` via
$$\arcsin w = -i \log\bigl(i w + \sqrt{1 - w^2}\bigr),$$
develops its open-unit-disk slit-plane geometry, establishes right-inversion of `Complex.sin`,
oddness, Schwarz reflection, and real/imaginary axis specializations (`Real.arcsin` and
`Real.arsinh`), and proves complex differentiability with derivative $(1 - w^2)^{-1/2}$,
segment integral representation, and explicit modulus bounds on the open unit disk.

## Main declarations

* `Complex.arcsin`, `Complex.arcsin_def`, `Complex.arcsin_zero`, `Complex.arcsin_one`,
  `Complex.arcsin_neg_one`: principal branch definition and special values at `0`, `1`, and `-1`.
* `Complex.re_one_sub_sq_pos_of_norm_lt_one`, `Complex.one_sub_sq_mem_slitPlane_of_norm_lt_one`,
  `Complex.sqrt_one_sub_sq_ne_zero_of_norm_lt_one`,
  `Complex.re_sqrt_one_sub_sq_pos_of_norm_lt_one`,
  `Complex.re_I_mul_add_sqrt_one_sub_sq_pos`, `Complex.I_mul_add_sqrt_one_sub_sq_mem_slitPlane`,
  `Complex.I_mul_add_sqrt_one_sub_sq_ne_zero`: open-unit-disk positivity, nonvanishing, and
  slit-plane membership for `1 - w ^ 2`, `sqrt (1 - w ^ 2)`, and `I * w + sqrt (1 - w ^ 2)`.
* `Complex.sin_arcsin_of_norm_lt_one`, `Complex.sin_eq_sin_iff_int_mul_pi_add`,
  `Complex.arcsin_neg_of_norm_lt_one`, `Complex.arcsin_conj_of_norm_lt_one`,
  `Complex.ofReal_arcsin_of_abs_lt_one`, `Complex.arcsin_neg_mul_I`, `Complex.arcsin_mul_I`:
  trigonometric inversion, periodicity-reflection characterization of `sin z = sin α`, oddness,
  Schwarz reflection, and specializations to `Real.arcsin` and `Real.arsinh`.
* `Complex.hasDerivAt_arcsin_of_norm_lt_one`, `Complex.differentiableAt_arcsin_of_norm_lt_one`,
  `Complex.differentiableOn_arcsin_ball`, `Complex.continuousAt_arcsin_of_norm_lt_one`,
  `Complex.continuousOn_arcsin_ball`: holomorphy and derivative on the open unit disk.
* `Complex.sqrt_one_sub_norm_sq_le_norm_sqrt_one_sub_sq`, `Complex.norm_arcsin_le_of_norm_lt_one`,
  `Complex.norm_arcsin_le_three_fourths`: quantitative modulus bounds on the open unit disk.

## References

* Muhammet Karagöz, Nihal Özgür, *Zeros and Their Distribution for Leonardo Polynomials*,
  arXiv:2610.14080 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Real Topology

namespace Complex

section DefinitionAndValues

/-- Principal complex inverse sine on `ℂ`, defined by
`arcsin w = -I * log (I * w + sqrt (1 - w ^ 2))`. -/
noncomputable def arcsin (w : ℂ) : ℂ :=
  -I * log (I * w + sqrt (1 - w ^ 2))

/-- Definitional unfolding of `Complex.arcsin`. -/
theorem arcsin_def (w : ℂ) : arcsin w = -I * log (I * w + sqrt (1 - w ^ 2)) := rfl

/-- Value of `Complex.arcsin` at the origin: `arcsin 0 = 0`. -/
@[simp, grind =]
theorem arcsin_zero : arcsin 0 = 0 := by
  simp [arcsin_def]

/-- Value of `Complex.arcsin` at `1`: `arcsin 1 = π / 2`. -/
@[simp]
theorem arcsin_one : arcsin 1 = π / 2 := by
  rw [arcsin_def]
  simp only [mul_one, one_pow, sub_self, sqrt_zero, add_zero, log_I]
  linear_combination -(π / 2 : ℂ) * I_sq

/-- Value of `Complex.arcsin` at `-1`: `arcsin (-1) = -(π / 2)`. -/
@[simp]
theorem arcsin_neg_one : arcsin (-1) = -(π / 2) := by
  rw [arcsin_def]
  simp only [mul_neg, mul_one, neg_sq, one_pow, sub_self, sqrt_zero, add_zero, log_neg_I]
  linear_combination (π / 2 : ℂ) * I_sq

end DefinitionAndValues

section DomainGeometry

private lemma one_sub_norm_sq_le_re_one_sub_sq (w : ℂ) :
    1 - ‖w‖ ^ 2 ≤ (1 - w ^ 2).re := by
  rw [← normSq_eq_norm_sq, normSq_apply, sub_re, one_re, sq, mul_re]
  linarith [sq_nonneg w.im]

/-- On the open unit disk `‖w‖ < 1`, the real part of `1 - w ^ 2` is strictly positive. -/
theorem re_one_sub_sq_pos_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 0 < (1 - w ^ 2).re := by
  have h1 : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
  linarith [one_sub_norm_sq_le_re_one_sub_sq w]

/-- On the open unit disk `‖w‖ < 1`, `1 - w ^ 2` lies in `Complex.slitPlane`. -/
theorem one_sub_sq_mem_slitPlane_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    1 - w ^ 2 ∈ slitPlane :=
  Or.inl (re_one_sub_sq_pos_of_norm_lt_one hw)

/-- On the open unit disk `‖w‖ < 1`, the principal square root `sqrt (1 - w ^ 2)` has
strictly positive real part. -/
theorem re_sqrt_one_sub_sq_pos_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    0 < (sqrt (1 - w ^ 2)).re := by
  rw [sqrt, cpow_inv_two_re]
  exact Real.sqrt_pos.mpr (by
    linarith [norm_nonneg (1 - w ^ 2), re_one_sub_sq_pos_of_norm_lt_one hw])

/-- On the open unit disk `‖w‖ < 1`, `sqrt (1 - w ^ 2)` is nonzero. -/
theorem sqrt_one_sub_sq_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    sqrt (1 - w ^ 2) ≠ 0 := by
  intro h
  have hre := re_sqrt_one_sub_sq_pos_of_norm_lt_one hw
  rw [h, zero_re] at hre
  exact lt_irrefl 0 hre

/-- On the open unit disk `‖w‖ < 1`, the logarithmic argument `I * w + sqrt (1 - w ^ 2)` has
strictly positive real part. -/
theorem re_I_mul_add_sqrt_one_sub_sq_pos {w : ℂ} (hw : ‖w‖ < 1) :
    0 < (I * w + sqrt (1 - w ^ 2)).re := by
  set s : ℂ := sqrt (1 - w ^ 2)
  have hs_re : 0 < s.re := re_sqrt_one_sub_sq_pos_of_norm_lt_one hw
  have hs_sq : s ^ 2 = 1 - w ^ 2 := cpow_nat_inv_pow (1 - w ^ 2) two_ne_zero
  have hre_sq : s.re * s.re - s.im * s.im = 1 - (w.re * w.re - w.im * w.im) := by
    have h := congr_arg Complex.re hs_sq
    simpa [sq, mul_re, sub_re] using h
  have hnorm_sq : w.re * w.re + w.im * w.im < 1 := by
    have h : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
    rwa [← normSq_eq_norm_sq, normSq_apply] at h
  have hlt_sq : w.im * w.im < s.re * s.re := by
    linarith [hre_sq, hnorm_sq, sq_nonneg s.im, sq_nonneg w.im]
  have him_lt : w.im < s.re := by
    by_contra h
    push Not at h
    nlinarith
  have hre_eq : (I * w + s).re = s.re - w.im := by
    simp [add_re, mul_re, sub_eq_add_neg, add_comm]
  linarith

/-- On the open unit disk `‖w‖ < 1`, `I * w + sqrt (1 - w ^ 2)` lies in `Complex.slitPlane`. -/
theorem I_mul_add_sqrt_one_sub_sq_mem_slitPlane {w : ℂ} (hw : ‖w‖ < 1) :
    I * w + sqrt (1 - w ^ 2) ∈ slitPlane :=
  Or.inl (re_I_mul_add_sqrt_one_sub_sq_pos hw)

/-- On the open unit disk `‖w‖ < 1`, `I * w + sqrt (1 - w ^ 2)` is nonzero. -/
theorem I_mul_add_sqrt_one_sub_sq_ne_zero {w : ℂ} (hw : ‖w‖ < 1) :
    I * w + sqrt (1 - w ^ 2) ≠ 0 :=
  slitPlane_ne_zero (I_mul_add_sqrt_one_sub_sq_mem_slitPlane hw)

end DomainGeometry

section InversionAndSymmetries

/-- On the open unit disk `‖w‖ < 1`, `Complex.arcsin` is a right inverse to `Complex.sin`:
`sin (arcsin w) = w`. -/
theorem sin_arcsin_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : sin (arcsin w) = w := by
  set s : ℂ := sqrt (1 - w ^ 2)
  set u : ℂ := I * w + s
  have hu_ne : u ≠ 0 := I_mul_add_sqrt_one_sub_sq_ne_zero hw
  have hs_sq : s ^ 2 = 1 - w ^ 2 := cpow_nat_inv_pow (1 - w ^ 2) two_ne_zero
  have hmul : u * (s - I * w) = 1 := by
    linear_combination hs_sq - w ^ 2 * I_sq
  have hexp1 : exp (arcsin w * I) = u := by
    rw [arcsin_def]
    have harg : -I * log u * I = log u := by
      linear_combination -(log u) * I_sq
    rw [harg, exp_log hu_ne]
  have hexp2 : exp (-arcsin w * I) = s - I * w := by
    rw [neg_mul, exp_neg, hexp1]
    exact inv_eq_of_mul_eq_one_right hmul
  rw [sin, hexp1, hexp2]
  linear_combination -w * I_sq

/-- Periodicity and reflection characterization of complex sine equality:
`sin z = sin α` if and only if `z = k * π + (-1) ^ k * α` for some `k : ℤ`. -/
theorem sin_eq_sin_iff_int_mul_pi_add {z α : ℂ} :
    sin z = sin α ↔ ∃ k : ℤ, z = k * π + (-1) ^ k * α := by
  rw [sin_eq_sin_iff]
  constructor
  · rintro ⟨m, h | h⟩
    · refine ⟨-2 * m, ?_⟩
      have hpow : (-1 : ℂ) ^ (-2 * m) = 1 := by
        rw [show (-2 * m : ℤ) = 2 * (-m) by ring, zpow_mul,
          show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
      rw [hpow, one_mul, h]
      push_cast
      ring
    · refine ⟨2 * m + 1, ?_⟩
      have hpow : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
        rw [zpow_add₀ (by norm_num), zpow_mul,
          show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul, zpow_one]
      rw [hpow, h]
      push_cast
      ring
  · rintro ⟨k, rfl⟩
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine ⟨-m, Or.inl ?_⟩
      have hpow : (-1 : ℂ) ^ (m + m) = 1 := by
        rw [show (m + m : ℤ) = 2 * m by ring, zpow_mul,
          show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
      rw [hpow, one_mul]
      push_cast
      ring
    · refine ⟨m, Or.inr ?_⟩
      have hpow : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
        rw [zpow_add₀ (by norm_num), zpow_mul,
          show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul, zpow_one]
      rw [hpow]
      push_cast
      ring

/-- On the open unit disk `‖w‖ < 1`, `Complex.arcsin` is odd: `arcsin (-w) = -arcsin w`. -/
theorem arcsin_neg_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : arcsin (-w) = -arcsin w := by
  set s : ℂ := sqrt (1 - w ^ 2)
  set u : ℂ := I * w + s
  have hu_slit : u ∈ slitPlane := I_mul_add_sqrt_one_sub_sq_mem_slitPlane hw
  have hs_sq : s ^ 2 = 1 - w ^ 2 := cpow_nat_inv_pow (1 - w ^ 2) two_ne_zero
  have hmul : u * (s - I * w) = 1 := by
    linear_combination hs_sq - w ^ 2 * I_sq
  have hinv : I * (-w) + sqrt (1 - (-w) ^ 2) = u⁻¹ := by
    rw [neg_sq, show I * -w + sqrt (1 - w ^ 2) = s - I * w by ring,
      ← inv_eq_of_mul_eq_one_right hmul]
  rw [arcsin_def, arcsin_def, hinv, log_inv u (slitPlane_arg_ne_pi hu_slit), mul_neg]

/-- On the open unit disk `‖w‖ < 1`, `Complex.arcsin` commutes with complex conjugation
(Schwarz reflection): `arcsin (starRingEnd ℂ w) = starRingEnd ℂ (arcsin w)`. -/
theorem arcsin_conj_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    arcsin (starRingEnd ℂ w) = starRingEnd ℂ (arcsin w) := by
  set s : ℂ := sqrt (1 - w ^ 2)
  set u : ℂ := I * w + s
  set u_neg : ℂ := I * (-w) + sqrt (1 - (-w) ^ 2)
  have hw_neg : ‖-w‖ < 1 := by simpa using hw
  have hu_arg : u.arg ≠ π := slitPlane_arg_ne_pi (I_mul_add_sqrt_one_sub_sq_mem_slitPlane hw)
  have hu_neg_arg : u_neg.arg ≠ π :=
    slitPlane_arg_ne_pi (I_mul_add_sqrt_one_sub_sq_mem_slitPlane hw_neg)
  have h1w_arg : (1 - w ^ 2).arg ≠ π :=
    slitPlane_arg_ne_pi (one_sub_sq_mem_slitPlane_of_norm_lt_one hw)
  have hsqrt_conj : sqrt (1 - (starRingEnd ℂ w) ^ 2) = starRingEnd ℂ s := by
    have h := conj_cpow (1 - w ^ 2) (2⁻¹ : ℂ) h1w_arg
    rw [map_inv₀, map_ofNat, map_sub, map_one, map_pow] at h
    exact h
  have hs_sq : s ^ 2 = 1 - w ^ 2 := cpow_nat_inv_pow (1 - w ^ 2) two_ne_zero
  have hs_neg : sqrt (1 - (-w) ^ 2) = s := by rw [neg_sq]
  have hmul : u * u_neg = 1 := by
    dsimp [u, u_neg]
    rw [hs_neg]
    linear_combination hs_sq - w ^ 2 * I_sq
  have hu_neg_eq : u_neg = u⁻¹ := (inv_eq_of_mul_eq_one_right hmul).symm
  have harg_conj : I * starRingEnd ℂ w + sqrt (1 - (starRingEnd ℂ w) ^ 2) =
      starRingEnd ℂ u_neg := by
    rw [hsqrt_conj]
    dsimp [u_neg]
    rw [hs_neg]
    simp only [map_add, map_mul, map_neg, conj_I]
    ring
  rw [arcsin_def, arcsin_def, harg_conj, log_conj u_neg hu_neg_arg, hu_neg_eq, log_inv u hu_arg]
  simp only [map_neg, map_mul, conj_I]
  ring

/-- On the open real interval `(-1, 1)`, `Complex.arcsin` agrees with `Real.arcsin`:
`(Real.arcsin x : ℂ) = arcsin x`. -/
theorem ofReal_arcsin_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    (Real.arcsin x : ℂ) = arcsin (x : ℂ) := by
  have hx_sq : x ^ 2 < 1 := by nlinarith [abs_lt.mp hx]
  have h1x_pos : 0 < 1 - x ^ 2 := sub_pos.mpr hx_sq
  have hsqrt : sqrt (1 - (x : ℂ) ^ 2) = (√(1 - x ^ 2) : ℂ) := by
    rw [show (1 - (x : ℂ) ^ 2) = ((1 - x ^ 2 : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.sqrt_of_nonneg (by exact_mod_cast h1x_pos.le)
  set z : ℂ := I * (x : ℂ) + sqrt (1 - (x : ℂ) ^ 2)
  have hz_eq : z = (√(1 - x ^ 2) : ℂ) + (x : ℂ) * I := by
    dsimp [z]; rw [hsqrt]; ring
  have hz_re : 0 ≤ z.re := by
    rw [hz_eq]; simp [Real.sqrt_nonneg]
  have hz_im : z.im = x := by
    rw [hz_eq]; simp
  have hz_norm_sq : ‖z‖ ^ 2 = 1 := by
    rw [hz_eq, Complex.norm_add_mul_I, Real.sq_sqrt (by positivity), Real.sq_sqrt h1x_pos.le,
      sub_add_cancel]
  have hz_norm : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have hlog : log z = (Real.arcsin x : ℂ) * I := by
    rw [log, hz_norm, Real.log_one, ofReal_zero, zero_add,
      arg_of_re_nonneg hz_re, hz_im, hz_norm, div_one]
  change (Real.arcsin x : ℂ) = -I * log z
  rw [hlog]
  linear_combination (Real.arcsin x : ℂ) * I_sq

/-- Along the negative imaginary axis, `Complex.arcsin` reduces to `Real.arsinh`:
`arcsin (-I * t) = -I * Real.arsinh t` for all `t : ℝ`. -/
theorem arcsin_neg_mul_I : ∀ t : ℝ, arcsin (-I * (t : ℂ)) = -I * (Real.arsinh t : ℂ) := by
  intro t
  have hpos : 0 < t + √(1 + t ^ 2) := by
    rw [← neg_lt_iff_pos_add']
    exact Real.lt_sqrt_of_sq_lt (by linarith [sq_nonneg t])
  have h1t : 1 - (-I * (t : ℂ)) ^ 2 = ((1 + t ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination -(t : ℂ) ^ 2 * I_sq
  have hsqrt : sqrt (1 - (-I * (t : ℂ)) ^ 2) = (√(1 + t ^ 2) : ℂ) := by
    rw [h1t]
    exact Complex.sqrt_of_nonneg (by exact_mod_cast (by positivity : 0 ≤ 1 + t ^ 2))
  have harg : I * (-I * (t : ℂ)) + sqrt (1 - (-I * (t : ℂ)) ^ 2) =
      ((t + √(1 + t ^ 2) : ℝ) : ℂ) := by
    rw [hsqrt]
    push_cast
    linear_combination -(t : ℂ) * I_sq
  rw [arcsin_def, harg, ← ofReal_log hpos.le, Real.arsinh]

/-- Along the positive imaginary axis, `Complex.arcsin` reduces to `Real.arsinh`:
`arcsin (t * I) = Real.arsinh t * I` for all `t : ℝ`. -/
theorem arcsin_mul_I : ∀ t : ℝ, arcsin ((t : ℂ) * I) = (Real.arsinh t : ℂ) * I := by
  intro t
  have h1 : (t : ℂ) * I = -I * ((-t : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h1, arcsin_neg_mul_I (-t), Real.arsinh_neg]
  push_cast
  ring

end InversionAndSymmetries

section AnalyticityAndBounds

/-- On the open unit disk `‖w‖ < 1`, `Complex.arcsin` is complex differentiable with
derivative `1 / sqrt (1 - w ^ 2)`. -/
theorem hasDerivAt_arcsin_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    HasDerivAt arcsin (1 / sqrt (1 - w ^ 2)) w := by
  set s : ℂ := sqrt (1 - w ^ 2)
  set u : ℂ := I * w + s
  have hslit_1w : 1 - w ^ 2 ∈ slitPlane := one_sub_sq_mem_slitPlane_of_norm_lt_one hw
  have hslit_u : u ∈ slitPlane := I_mul_add_sqrt_one_sub_sq_mem_slitPlane hw
  have hs_ne : s ≠ 0 := sqrt_one_sub_sq_ne_zero_of_norm_lt_one hw
  have hu_ne : u ≠ 0 := I_mul_add_sqrt_one_sub_sq_ne_zero hw
  have hd_1w : HasDerivAt (fun z : ℂ ↦ 1 - z ^ 2) (-2 * w) w := by
    have hmul := ((hasDerivAt_id w).fun_mul (hasDerivAt_id w)).const_sub (1 : ℂ)
    simp only [id_eq, ← sq] at hmul
    exact hmul.congr_deriv (by ring)
  have hd_sqrt : HasDerivAt (fun z : ℂ ↦ sqrt (1 - z ^ 2)) (-w / s) w := by
    have hd := (hasDerivAt_sqrt hslit_1w).comp w hd_1w
    refine hd.congr_deriv ?_
    have hcpow : (1 - w ^ 2) ^ (-1 / 2 : ℂ) = s⁻¹ := by
      rw [show (-1 / 2 : ℂ) = -(2⁻¹ : ℂ) by norm_num, cpow_neg]
      rfl
    rw [hcpow]
    field_simp [hs_ne]
  have hd_u : HasDerivAt (fun z : ℂ ↦ I * z + sqrt (1 - z ^ 2)) (I + -w / s) w := by
    simpa using ((hasDerivAt_id w).const_mul I).fun_add hd_sqrt
  have hd_log : HasDerivAt (fun z : ℂ ↦ log (I * z + sqrt (1 - z ^ 2)))
      ((I + -w / s) / u) w :=
    hd_u.clog hslit_u
  have hd_arcsin : HasDerivAt arcsin (-I * ((I + -w / s) / u)) w := by
    rw [funext arcsin_def]
    exact hd_log.const_mul (-I)
  refine hd_arcsin.congr_deriv ?_
  have hnum : I * s - w = I * u := by
    dsimp [u]
    linear_combination -w * I_sq
  have hdiv : (I + -w / s) / u = (I * s - w) / (s * u) := by
    field_simp [hs_ne, hu_ne]
    ring
  rw [hdiv, hnum, mul_div_mul_right I s hu_ne, mul_div_assoc', neg_mul, I_mul_I, neg_neg, one_div]

/-- On the open unit disk `‖w‖ < 1`, `Complex.arcsin` is complex differentiable at `w`. -/
theorem differentiableAt_arcsin_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    DifferentiableAt ℂ arcsin w :=
  (hasDerivAt_arcsin_of_norm_lt_one hw).differentiableAt

/-- `Complex.arcsin` is holomorphic on the open unit disk `Metric.ball 0 1`. -/
theorem differentiableOn_arcsin_ball : DifferentiableOn ℂ arcsin (Metric.ball 0 1) :=
  fun _ hw ↦ (differentiableAt_arcsin_of_norm_lt_one (by simpa using hw)).differentiableWithinAt

/-- On the open unit disk `‖w‖ < 1`, `Complex.arcsin` is continuous at `w`. -/
theorem continuousAt_arcsin_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    ContinuousAt arcsin w :=
  (differentiableAt_arcsin_of_norm_lt_one hw).continuousAt

/-- `Complex.arcsin` is continuous on the open unit disk `Metric.ball 0 1`. -/
theorem continuousOn_arcsin_ball : ContinuousOn arcsin (Metric.ball 0 1) :=
  differentiableOn_arcsin_ball.continuousOn

/-- On the closed unit disk `‖w‖ ≤ 1`, `√(1 - ‖w‖ ^ 2) ≤ ‖sqrt (1 - w ^ 2)‖`. -/
theorem sqrt_one_sub_norm_sq_le_norm_sqrt_one_sub_sq {w : ℂ} (hw : ‖w‖ ≤ 1) :
    √(1 - ‖w‖ ^ 2) ≤ ‖sqrt (1 - w ^ 2)‖ := by
  have h1w_nonneg : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hnorm_sq : ‖sqrt (1 - w ^ 2)‖ ^ 2 = ‖1 - w ^ 2‖ := by
    rw [← norm_pow]
    exact congr_arg norm (cpow_nat_inv_pow (1 - w ^ 2) two_ne_zero)
  have hsq : √(1 - ‖w‖ ^ 2) ^ 2 ≤ ‖sqrt (1 - w ^ 2)‖ ^ 2 := by
    rw [Real.sq_sqrt h1w_nonneg, hnorm_sq]
    have htri := norm_sub_norm_le (1 : ℂ) (w ^ 2)
    rw [norm_one, norm_pow] at htri
    exact htri
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

private lemma arcsin_eq_integral_segment {w : ℂ} (hw : ‖w‖ < 1) :
    arcsin w = ∫ t in (0 : ℝ)..1, w / sqrt (1 - (t : ℂ) ^ 2 * w ^ 2) := by
  have hball : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ‖(t : ℂ) * w‖ < 1 := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]
    calc t * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)
      _ = ‖w‖ := one_mul _
      _ < 1 := hw
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ arcsin ((s : ℂ) * w))
        (w / sqrt (1 - (t : ℂ) ^ 2 * w ^ 2)) t := fun t ht ↦ by
    have hinner : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * w) w t := by
      simpa using (ofRealCLM.hasDerivAt (x := t)).mul_const w
    have hcomp := (hasDerivAt_arcsin_of_norm_lt_one (hball t ht)).scomp t hinner
    refine hcomp.congr_deriv ?_
    have hsq : 1 - ((t : ℂ) * w) ^ 2 = 1 - (t : ℂ) ^ 2 * w ^ 2 := by ring
    rw [smul_eq_mul, hsq]
    ring
  have hcont : ContinuousOn (fun t : ℝ ↦ w / sqrt (1 - (t : ℂ) ^ 2 * w ^ 2))
      (Set.uIcc 0 1) := by
    refine ContinuousOn.div continuousOn_const ?_ fun t ht ↦ ?_
    · refine continuousOn_sqrt.comp (Continuous.continuousOn (by fun_prop)) fun t ht ↦ ?_
      have hsq : 1 - (t : ℂ) ^ 2 * w ^ 2 = 1 - ((t : ℂ) * w) ^ 2 := by ring
      rw [hsq]
      exact one_sub_sq_mem_slitPlane_of_norm_lt_one (hball t ht)
    · have hsq : 1 - (t : ℂ) ^ 2 * w ^ 2 = 1 - ((t : ℂ) * w) ^ 2 := by ring
      rw [hsq]
      exact sqrt_one_sub_sq_ne_zero_of_norm_lt_one (hball t ht)
  have hint : IntervalIntegrable (fun t : ℝ ↦ w / sqrt (1 - (t : ℂ) ^ 2 * w ^ 2))
      MeasureTheory.volume 0 1 := hcont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa using hftc.symm

/-- Explicit modulus bound for `Complex.arcsin` on the open unit disk `‖w‖ < 1`:
`‖arcsin w‖ ≤ ‖w‖ / √(1 - ‖w‖ ^ 2)`. -/
theorem norm_arcsin_le_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    ‖arcsin w‖ ≤ ‖w‖ / √(1 - ‖w‖ ^ 2) := by
  rw [arcsin_eq_integral_segment hw]
  have hpos : 0 < √(1 - ‖w‖ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg w])
  have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖w / sqrt (1 - (t : ℂ) ^ 2 * w ^ 2)‖ ≤ ‖w‖ / √(1 - ‖w‖ ^ 2) := fun t ht ↦ by
    rw [Set.uIoc_of_le zero_le_one] at ht
    set z : ℂ := (t : ℂ) * w
    have hz_norm : ‖z‖ ≤ ‖w‖ := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1.le]
      exact mul_le_of_le_one_left (norm_nonneg w) ht.2
    have hz_le_one : ‖z‖ ≤ 1 := hz_norm.trans hw.le
    have hsqrt_le : √(1 - ‖w‖ ^ 2) ≤ ‖sqrt (1 - (t : ℂ) ^ 2 * w ^ 2)‖ := by
      have h1 : √(1 - ‖w‖ ^ 2) ≤ √(1 - ‖z‖ ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [norm_nonneg z, norm_nonneg w])
      have h2 := sqrt_one_sub_norm_sq_le_norm_sqrt_one_sub_sq hz_le_one
      rw [show 1 - z ^ 2 = 1 - (t : ℂ) ^ 2 * w ^ 2 by dsimp [z]; ring] at h2
      exact h1.trans h2
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg w) hpos hsqrt_le
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := ‖w‖ / √(1 - ‖w‖ ^ 2)) hpt

/-- Concrete disk modulus bound: if `‖w‖ ≤ 3 / 5`, then `‖arcsin w‖ ≤ 3 / 4`. -/
theorem norm_arcsin_le_three_fourths {w : ℂ} (hw : ‖w‖ ≤ 3 / 5) :
    ‖arcsin w‖ ≤ 3 / 4 := by
  have hw1 : ‖w‖ < 1 := by linarith
  have hsqrt : (4 / 5 : ℝ) ≤ √(1 - ‖w‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg w])
  calc ‖arcsin w‖
    _ ≤ ‖w‖ / √(1 - ‖w‖ ^ 2) := norm_arcsin_le_of_norm_lt_one hw1
    _ ≤ (3 / 5) / (4 / 5) := div_le_div₀ (by norm_num) hw (by norm_num) hsqrt
    _ = 3 / 4 := by norm_num

end AnalyticityAndBounds

end Complex
