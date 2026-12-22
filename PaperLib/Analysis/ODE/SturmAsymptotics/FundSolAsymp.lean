module

public import PaperLib.Analysis.ODE.SturmAsymptotics.FundSol

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# High-Frequency Asymptotics and Sharpness Witnesses for Sturm–Liouville Fundamental Solutions

This module establishes the high-frequency asymptotic expansions (`λ = k ^ 2`, `1 ≤ ‖k‖`) for the
canonical Sturm–Liouville fundamental solutions `ODE.sturmCos`, `ODE.sturmSin`,
`ODE.sturmCosDeriv`, and `ODE.sturmSinDeriv` on `[0, 1]`, together with sharpness and concrete
benchmark witnesses:

1. **Integration-by-parts helper lemmas on `[0, x] ⊆ [0, 1]`**: exact identities and uniform
   exponential-frequency bounds `O(Real.exp (|k.im| * x) / ‖k‖)` and
   `O(Real.exp (|k.im| * x) / ‖k‖ ^ 2)` for oscillatory integrals against
   `Complex.sin (k * (x - 2 * t))` and `Complex.cos (k * (x - 2 * t))`.
2. **High-frequency $C^0$, $C^1$, and $C^2$ asymptotics**:
   uniform bounds on `[0, 1]` for `1 ≤ ‖k‖` up to `O(Real.exp (|k.im| * x) / ‖k‖ ^ 3)` with the
   explicit `derivWithin q (Icc 0 1)` integral remainder for `q ∈ C^1([0, 1])` and without the
   remainder for `q ∈ C^2([0, 1])`.
3. **Lacunary $C^1$ sharpness counterexample**: the $C^1([0, 1])$ lacunary cosine potential
   `ODE.lacunaryC1Pot`, orthogonality evaluation of its derivative along `k = 2 ^ n * π`, and
   refutation of the `C^2` `O(‖k‖ ^ (-3))` bound for `ODE.lacunaryC1Pot`.
4. **Concrete smooth zero-mean witness**: exact evaluation of `ODE.sturmHalfInt` for
   `q t = Real.cos (Real.pi * t)`.

## Main declarations

* `ODE.integral_sin_sub_two_mul_eq`, `ODE.integral_cos_sub_two_mul_eq`,
  `ODE.norm_integral_sin_sub_two_mul_le`, `ODE.norm_integral_cos_sub_two_mul_le`,
  `ODE.norm_inv_mul_integral_sin_sub_two_mul_le`,
  `ODE.norm_inv_mul_integral_cos_sub_two_mul_le`: integration-by-parts formulas and bounds for
  `Complex.sin (k * (x - 2 * t))` and `Complex.cos (k * (x - 2 * t))` on `[0, x] ⊆ [0, 1]`.
* `ODE.norm_sturmCos_sub_cos_le`, `ODE.norm_sturmSin_sub_sin_div_le`: leading-order `C^0([0, 1])`
  asymptotics for `ODE.sturmCos` and `ODE.sturmSin`.
* `ODE.norm_sturmCos_sub_rem_le_of_hasDerivWithinAt`,
  `ODE.norm_sturmCos_sub_le_of_hasDerivWithinAt`,
  `ODE.norm_sturmSin_sub_le_of_hasDerivWithinAt`,
  `ODE.norm_sturmCosDeriv_sub_le_of_hasDerivWithinAt`,
  `ODE.norm_sturmSinDeriv_sub_le_of_hasDerivWithinAt`: `HasDerivWithinAt` forms of the `C^1`
  asymptotic bounds.
* `ODE.norm_sturmCos_sub_rem_le`, `ODE.norm_sturmCos_sub_le`, `ODE.norm_sturmSin_sub_le`,
  `ODE.norm_sturmCosDeriv_sub_le`, `ODE.norm_sturmSinDeriv_sub_le`,
  `ODE.norm_sturmSinDeriv_sub_cos_le`: `ContDiffOn ℝ 1 q (Icc 0 1)` high-frequency asymptotic
  bounds.
* `ODE.norm_sturmCos_sub_c2_le`: `ContDiffOn ℝ 2 q (Icc 0 1)` remainder-free `O(‖k‖ ^ (-3))`
  asymptotic bound for `ODE.sturmCos`.
* `ODE.lacunaryC1PotDeriv`, `ODE.lacunaryC1PotDeriv_def`, `ODE.lacunaryC1Pot`,
  `ODE.lacunaryC1Pot_def`, `ODE.lacunaryC1Pot_zero`, `ODE.continuous_lacunaryC1PotDeriv`,
  `ODE.hasDerivAt_lacunaryC1Pot`, `ODE.contDiffOn_lacunaryC1Pot`,
  `ODE.integral_cos_mul_lacunaryC1PotDeriv`, `ODE.not_norm_sturmCos_sub_c2_le_lacunaryC1Pot`,
  `ODE.not_contDiffOn_two_lacunaryC1Pot`: lacunary $C^1([0, 1])$ sharpness counterexample.
* `ODE.sturmHalfInt_cos_pi`, `ODE.sturmHalfInt_cos_pi_one`: smooth zero-mean witness
  `q t = Real.cos (Real.pi * t)`.

## References

* A. Sinan Ozkan, İbrahim Adalar, *Inverse nodal problems for Sturm-Liouville equation with
  nonlocal boundary conditions*, arXiv:2202.03336 (2022) (source licensed under CC0 1.0).
-/

public section

open Filter Set intervalIntegral
open scoped Topology

namespace ODE

/-! ### Trigonometric, Integral, and Integration-by-Parts Helpers -/

section IBP

private lemma uIcc_zero_subset_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : uIcc 0 x ⊆ Icc 0 1 :=
  uIcc_of_le hx.1 ▸ Icc_subset_Icc_right hx.2

private lemma continuousOn_ofReal_comp {f : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun t : ℝ ↦ (f t : ℂ)) s :=
  Complex.continuous_ofReal.comp_continuousOn hf

private lemma norm_cos_le_exp_abs_im (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, Complex.mul_I_re]; exact Real.exp_le_exp.2 (neg_le_abs z.im)
  have h2 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_I_re, neg_neg]
    exact Real.exp_le_exp.2 (le_abs_self z.im)
  linarith [(norm_add_le _ _).trans (add_le_add h1 h2)]

private lemma norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin, norm_div, Complex.norm_ofNat, norm_mul, Complex.norm_I, mul_one]
  have h1 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_I_re, neg_neg]
    exact Real.exp_le_exp.2 (le_abs_self z.im)
  have h2 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, Complex.mul_I_re]; exact Real.exp_le_exp.2 (neg_le_abs z.im)
  linarith [(norm_sub_le _ _).trans (add_le_add h1 h2)]

private lemma norm_cos_mul_real_le (k : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ‖Complex.cos (k * r)‖ ≤ Real.exp (|k.im| * r) :=
  (norm_cos_le_exp_abs_im (k * r)).trans_eq (by simp [abs_mul, abs_of_nonneg hr])

private lemma norm_sin_mul_real_le (k : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ‖Complex.sin (k * r)‖ ≤ Real.exp (|k.im| * r) :=
  (norm_sin_le_exp_abs_im (k * r)).trans_eq (by simp [abs_mul, abs_of_nonneg hr])

private lemma abs_im_mul_sub_two_le (k : ℂ) {x t : ℝ} (ht0 : 0 ≤ t) (htx : t ≤ x) :
    |(k * ((x : ℂ) - 2 * t)).im| ≤ |k.im| * x := by
  have habs : |x - 2 * t| ≤ x := abs_le.2 ⟨by linarith, by linarith⟩
  have heq : (x : ℂ) - 2 * (t : ℂ) = ((x - 2 * t : ℝ) : ℂ) := by push_cast; ring
  rw [heq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, abs_mul]
  exact mul_le_mul_of_nonneg_left habs (abs_nonneg k.im)

private lemma hasDerivAt_cos_k_sub_two (k : ℂ) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.cos (k * ((x : ℂ) - 2 * s)))
      (2 * k * Complex.sin (k * ((x : ℂ) - 2 * t))) t := by
  have hlin : HasDerivAt (fun z : ℂ ↦ k * ((x : ℂ) - 2 * z)) (-2 * k) (t : ℂ) := by
    have hid := ((hasDerivAt_id (t : ℂ)).const_mul (2 : ℂ)).const_sub (x : ℂ)
    simpa [mul_comm, mul_assoc] using hid.const_mul k
  exact (hlin.ccos.comp_ofReal).congr_deriv (by ring)

private lemma hasDerivAt_sin_k_sub_two (k : ℂ) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.sin (k * ((x : ℂ) - 2 * s)))
      (-2 * k * Complex.cos (k * ((x : ℂ) - 2 * t))) t := by
  have hlin : HasDerivAt (fun z : ℂ ↦ k * ((x : ℂ) - 2 * z)) (-2 * k) (t : ℂ) := by
    have hid := ((hasDerivAt_id (t : ℂ)).const_mul (2 : ℂ)).const_sub (x : ℂ)
    simpa [mul_comm, mul_assoc] using hid.const_mul k
  exact (hlin.csin.comp_ofReal).congr_deriv (by ring)

/-- Integration by parts for `Complex.sin (k * (x - 2 * t)) * f t` on `[0, x] ⊆ [0, 1]`. -/
theorem integral_sin_sub_two_mul_eq {f f' : ℝ → ℂ} (hf' : ContinuousOn f' (Icc 0 1))
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    {k : ℂ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - 2 * t)) * f t =
      (f x - f 0) / (2 * k) * Complex.cos (k * x) -
        (1 / (2 * k)) * ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - 2 * t)) * f' t := by
  have hsub := uIcc_zero_subset_Icc hx
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (fun t ht ↦ (hderiv t (hsub ht)).mono hsub)
    (fun t _ ↦ (hasDerivAt_cos_k_sub_two k x t).hasDerivWithinAt)
    (hf'.mono hsub).intervalIntegrable ((by fun_prop : Continuous fun t : ℝ ↦
      2 * k * Complex.sin (k * ((x : ℂ) - 2 * t))).intervalIntegrable 0 x)
  have hleft : (∫ t in (0 : ℝ)..x, f t * (2 * k * Complex.sin (k * ((x : ℂ) - 2 * t)))) =
      (2 * k) * ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - 2 * t)) * f t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hright : (∫ t in (0 : ℝ)..x, f' t * Complex.cos (k * ((x : ℂ) - 2 * t))) =
      ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - 2 * t)) * f' t :=
    intervalIntegral.integral_congr fun t _ ↦ by ring
  have hcos_neg : Complex.cos (k * ((x : ℂ) - 2 * (x : ℂ))) = Complex.cos (k * x) := by
    rw [show k * ((x : ℂ) - 2 * (x : ℂ)) = -(k * (x : ℂ)) by ring, Complex.cos_neg]
  rw [hleft, hright, hcos_neg] at hibp
  simp only [Complex.ofReal_zero, mul_zero, sub_zero] at hibp
  have hk2 : 2 * k ≠ 0 := mul_ne_zero two_ne_zero hk
  calc ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - 2 * t)) * f t
      = ((2 * k) * ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - 2 * t)) * f t) / (2 * k) := by
          field_simp [hk2]
    _ = ((f x - f 0) * Complex.cos (k * x) -
          ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - 2 * t)) * f' t) / (2 * k) := by
          rw [hibp]; ring
    _ = (f x - f 0) / (2 * k) * Complex.cos (k * x) -
          (1 / (2 * k)) * ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - 2 * t)) * f' t := by ring

/-- Integration by parts for `Complex.cos (k * (x - 2 * t)) * f t` on `[0, x] ⊆ [0, 1]`. -/
theorem integral_cos_sub_two_mul_eq {f f' : ℝ → ℂ} (hf' : ContinuousOn f' (Icc 0 1))
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    {k : ℂ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - 2 * t)) * f t =
      (f x + f 0) / (2 * k) * Complex.sin (k * x) +
        (1 / (2 * k)) * ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - 2 * t)) * f' t := by
  have hsub := uIcc_zero_subset_Icc hx
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (fun t ht ↦ (hderiv t (hsub ht)).mono hsub)
    (fun t _ ↦ (hasDerivAt_sin_k_sub_two k x t).hasDerivWithinAt)
    (hf'.mono hsub).intervalIntegrable ((by fun_prop : Continuous fun t : ℝ ↦
      -2 * k * Complex.cos (k * ((x : ℂ) - 2 * t))).intervalIntegrable 0 x)
  have hleft : (∫ t in (0 : ℝ)..x, f t * (-2 * k * Complex.cos (k * ((x : ℂ) - 2 * t)))) =
      (-2 * k) * ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - 2 * t)) * f t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hright : (∫ t in (0 : ℝ)..x, f' t * Complex.sin (k * ((x : ℂ) - 2 * t))) =
      ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - 2 * t)) * f' t :=
    intervalIntegral.integral_congr fun t _ ↦ by ring
  have hsin_neg : Complex.sin (k * ((x : ℂ) - 2 * (x : ℂ))) = -Complex.sin (k * x) := by
    rw [show k * ((x : ℂ) - 2 * (x : ℂ)) = -(k * (x : ℂ)) by ring, Complex.sin_neg]
  rw [hleft, hright, hsin_neg] at hibp
  simp only [Complex.ofReal_zero, mul_zero, sub_zero] at hibp
  have hk2 : -2 * k ≠ 0 := mul_ne_zero (by norm_num) hk
  calc ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - 2 * t)) * f t
      = ((-2 * k) * ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - 2 * t)) * f t) / (-2 * k) := by
          field_simp [hk2]
    _ = (-(f x + f 0) * Complex.sin (k * x) -
          ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - 2 * t)) * f' t) / (-2 * k) := by
          rw [hibp]; ring
    _ = (f x + f 0) / (2 * k) * Complex.sin (k * x) +
          (1 / (2 * k)) * ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - 2 * t)) * f' t := by ring

private lemma norm_integral_mul_exp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {C : ℝ} (hC : 0 ≤ C) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hg : ∀ t ∈ Icc (0 : ℝ) x, ‖g t‖ ≤ C) :
    ‖∫ t in (0 : ℝ)..x, g t‖ ≤ C := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x) (C := C)
    fun t ht ↦ hg t (Ioc_subset_Icc_self (uIoc_of_le hx.1 ▸ ht))
  have habs : |x - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg hx.1]; exact hx.2
  exact h1.trans ((mul_le_mul_of_nonneg_left habs hC).trans_eq (mul_one C))

private lemma norm_ibp_comb_le {k a w J : ℂ} {M₀ M₁ x : ℝ}
    (hM₀ : 0 ≤ M₀) (ha : ‖a‖ ≤ 2 * M₀) (hw : ‖w‖ ≤ Real.exp (|k.im| * x))
    (hJ : ‖J‖ ≤ M₁ * Real.exp (|k.im| * x)) :
    ‖a / (2 * k) * w‖ + ‖(1 / (2 * k)) * J‖ ≤
      (2 * M₀ + M₁) / (2 * ‖k‖) * Real.exp (|k.im| * x) := by
  have hb1 : ‖a / (2 * k) * w‖ ≤ (2 * M₀) / (2 * ‖k‖) * Real.exp (|k.im| * x) := by
    rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat]
    exact mul_le_mul (div_le_div_of_nonneg_right ha (by positivity)) hw (norm_nonneg _)
      (by positivity)
  have hb2 : ‖(1 / (2 * k)) * J‖ ≤ M₁ / (2 * ‖k‖) * Real.exp (|k.im| * x) := by
    rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat]
    calc 1 / (2 * ‖k‖) * ‖J‖ ≤ 1 / (2 * ‖k‖) * (M₁ * Real.exp (|k.im| * x)) := by gcongr
      _ = M₁ / (2 * ‖k‖) * Real.exp (|k.im| * x) := by ring
  exact (add_le_add hb1 hb2).trans_eq (by ring)

/-- Uniform `O(exp (|k.im| * x) / ‖k‖)` integration-by-parts bound for
`∫ t in 0..x, Complex.sin (k * (x - 2 * t)) * f t` on `[0, x] ⊆ [0, 1]`. -/
theorem norm_integral_sin_sub_two_mul_le {f f' : ℝ → ℂ} {M₀ M₁ : ℝ}
    (hf' : ContinuousOn f' (Icc 0 1))
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hM₀ : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ M₀) (hM₁ : ∀ t ∈ Icc (0 : ℝ) 1, ‖f' t‖ ≤ M₁)
    {k : ℂ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖∫ t in (0 : ℝ)..x, Complex.sin (k * (x - 2 * t)) * f t‖ ≤
      (2 * M₀ + M₁) / (2 * ‖k‖) * Real.exp (|k.im| * x) := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 h0)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 h0)
  rw [integral_sin_sub_two_mul_eq hf' hderiv hk hx]
  refine (norm_sub_le _ _).trans (norm_ibp_comb_le hM₀_nn
    ((norm_sub_le _ _).trans ((add_le_add (hM₀ x hx) (hM₀ 0 h0)).trans_eq (by ring)))
    (norm_cos_mul_real_le k hx.1)
    (norm_integral_mul_exp_le (mul_nonneg hM₁_nn (Real.exp_pos _).le) hx fun t ht ↦ ?_))
  rw [norm_mul, mul_comm M₁]
  exact mul_le_mul ((norm_cos_le_exp_abs_im _).trans
    (Real.exp_le_exp.2 (abs_im_mul_sub_two_le k ht.1 ht.2)))
    (hM₁ t ⟨ht.1, ht.2.trans hx.2⟩) (norm_nonneg _) (Real.exp_pos _).le

/-- Uniform `O(exp (|k.im| * x) / ‖k‖)` integration-by-parts bound for
`∫ t in 0..x, Complex.cos (k * (x - 2 * t)) * f t` on `[0, x] ⊆ [0, 1]`. -/
theorem norm_integral_cos_sub_two_mul_le {f f' : ℝ → ℂ} {M₀ M₁ : ℝ}
    (hf' : ContinuousOn f' (Icc 0 1))
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hM₀ : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ M₀) (hM₁ : ∀ t ∈ Icc (0 : ℝ) 1, ‖f' t‖ ≤ M₁)
    {k : ℂ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖∫ t in (0 : ℝ)..x, Complex.cos (k * (x - 2 * t)) * f t‖ ≤
      (2 * M₀ + M₁) / (2 * ‖k‖) * Real.exp (|k.im| * x) := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 h0)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 h0)
  rw [integral_cos_sub_two_mul_eq hf' hderiv hk hx]
  refine (norm_add_le _ _).trans (norm_ibp_comb_le hM₀_nn
    ((norm_add_le _ _).trans ((add_le_add (hM₀ x hx) (hM₀ 0 h0)).trans_eq (by ring)))
    (norm_sin_mul_real_le k hx.1)
    (norm_integral_mul_exp_le (mul_nonneg hM₁_nn (Real.exp_pos _).le) hx fun t ht ↦ ?_))
  rw [norm_mul, mul_comm M₁]
  exact mul_le_mul ((norm_sin_le_exp_abs_im _).trans
    (Real.exp_le_exp.2 (abs_im_mul_sub_two_le k ht.1 ht.2)))
    (hM₁ t ⟨ht.1, ht.2.trans hx.2⟩) (norm_nonneg _) (Real.exp_pos _).le

/-- Uniform `O(exp (|k.im| * x) / ‖k‖ ^ 2)` bound for
`k⁻¹ * ∫ t in 0..x, Complex.sin (k * (x - 2 * t)) * f t` on `[0, x] ⊆ [0, 1]`. -/
theorem norm_inv_mul_integral_sin_sub_two_mul_le {f f' : ℝ → ℂ} {M₀ M₁ : ℝ}
    (hf' : ContinuousOn f' (Icc 0 1))
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hM₀ : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ M₀) (hM₁ : ∀ t ∈ Icc (0 : ℝ) 1, ‖f' t‖ ≤ M₁)
    {k : ℂ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖k⁻¹ * ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - 2 * t)) * f t‖ ≤
      (2 * M₀ + M₁) / (2 * ‖k‖ ^ 2) * Real.exp (|k.im| * x) := by
  have h := norm_integral_sin_sub_two_mul_le hf' hderiv hM₀ hM₁ hk hx
  rw [norm_mul, norm_inv]
  calc ‖k‖⁻¹ * ‖∫ t in (0 : ℝ)..x, Complex.sin (k * (x - 2 * t)) * f t‖
      ≤ ‖k‖⁻¹ * ((2 * M₀ + M₁) / (2 * ‖k‖) * Real.exp (|k.im| * x)) := by gcongr
    _ = (2 * M₀ + M₁) / (2 * ‖k‖ ^ 2) * Real.exp (|k.im| * x) := by ring

/-- Uniform `O(exp (|k.im| * x) / ‖k‖ ^ 2)` bound for
`k⁻¹ * ∫ t in 0..x, Complex.cos (k * (x - 2 * t)) * f t` on `[0, x] ⊆ [0, 1]`. -/
theorem norm_inv_mul_integral_cos_sub_two_mul_le {f f' : ℝ → ℂ} {M₀ M₁ : ℝ}
    (hf' : ContinuousOn f' (Icc 0 1))
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hM₀ : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ M₀) (hM₁ : ∀ t ∈ Icc (0 : ℝ) 1, ‖f' t‖ ≤ M₁)
    {k : ℂ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖k⁻¹ * ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - 2 * t)) * f t‖ ≤
      (2 * M₀ + M₁) / (2 * ‖k‖ ^ 2) * Real.exp (|k.im| * x) := by
  have h := norm_integral_cos_sub_two_mul_le hf' hderiv hM₀ hM₁ hk hx
  rw [norm_mul, norm_inv]
  calc ‖k‖⁻¹ * ‖∫ t in (0 : ℝ)..x, Complex.cos (k * (x - 2 * t)) * f t‖
      ≤ ‖k‖⁻¹ * ((2 * M₀ + M₁) / (2 * ‖k‖) * Real.exp (|k.im| * x)) := by gcongr
    _ = (2 * M₀ + M₁) / (2 * ‖k‖ ^ 2) * Real.exp (|k.im| * x) := by ring

end IBP

/-! ### High-Frequency Asymptotics for Fundamental Solutions -/

section Asymptotics

private lemma two_mul_sin_sub_mul_cos (k : ℂ) (x t : ℝ) :
    2 * Complex.sin (k * (x - t)) * Complex.cos (k * t) =
      Complex.sin (k * x) + Complex.sin (k * (x - 2 * t)) := by
  rw [show k * (x : ℂ) = k * ((x : ℂ) - t) + k * t by ring,
    show k * ((x : ℂ) - 2 * t) = k * ((x : ℂ) - t) - k * t by ring,
    Complex.sin_add, Complex.sin_sub]
  ring

private lemma two_mul_sin_sub_mul_sin (k : ℂ) (x t : ℝ) :
    2 * Complex.sin (k * (x - t)) * Complex.sin (k * t) =
      Complex.cos (k * (x - 2 * t)) - Complex.cos (k * x) := by
  rw [show k * (x : ℂ) = k * ((x : ℂ) - t) + k * t by ring,
    show k * ((x : ℂ) - 2 * t) = k * ((x : ℂ) - t) - k * t by ring,
    Complex.cos_add, Complex.cos_sub]
  ring

private lemma two_mul_cos_sub_mul_cos (k : ℂ) (x t : ℝ) :
    2 * Complex.cos (k * (x - t)) * Complex.cos (k * t) =
      Complex.cos (k * x) + Complex.cos (k * (x - 2 * t)) := by
  rw [show k * (x : ℂ) = k * ((x : ℂ) - t) + k * t by ring,
    show k * ((x : ℂ) - 2 * t) = k * ((x : ℂ) - t) - k * t by ring,
    Complex.cos_add, Complex.cos_sub]
  ring

private lemma two_mul_cos_sub_mul_sin (k : ℂ) (x t : ℝ) :
    2 * Complex.cos (k * (x - t)) * Complex.sin (k * t) =
      Complex.sin (k * x) - Complex.sin (k * (x - 2 * t)) := by
  rw [show k * (x : ℂ) = k * ((x : ℂ) - t) + k * t by ring,
    show k * ((x : ℂ) - 2 * t) = k * ((x : ℂ) - t) - k * t by ring,
    Complex.sin_add, Complex.sin_sub]
  ring

private lemma norm_integral_kernel_mul_pot_le {q : ℝ → ℝ} {M₀ B C x : ℝ} {K : ℝ → ℂ}
    (hM₀ : ∀ t ∈ Icc (0 : ℝ) 1, |q t| ≤ M₀) (hB : 0 ≤ B) (hC : 0 ≤ C) {k : ℂ}
    (hK : ∀ t ∈ Icc (0 : ℝ) x, ‖K t‖ ≤ C * Real.exp (|k.im| * (x - t)))
    {r : ℝ → ℂ} (hr : ∀ t ∈ Icc (0 : ℝ) 1, ‖r t‖ ≤ B * Real.exp (|k.im| * t))
    (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖∫ t in (0 : ℝ)..x, K t * (q t : ℂ) * r t‖ ≤ C * M₀ * B * Real.exp (|k.im| * x) := by
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg (q 0)).trans (hM₀ 0 ⟨le_rfl, zero_le_one⟩)
  refine norm_integral_mul_exp_le (mul_nonneg (mul_nonneg (mul_nonneg hC hM₀_nn) hB)
    (Real.exp_pos _).le) hx fun t ht ↦ ?_
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hx.2⟩
  have hqt : ‖(q t : ℂ)‖ ≤ M₀ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hM₀ t ht1
  have hKt := hK t ht
  have hrt := hr t ht1
  calc ‖K t * (q t : ℂ) * r t‖ = ‖K t‖ * ‖(q t : ℂ)‖ * ‖r t‖ := by simp only [norm_mul]
    _ ≤ C * Real.exp (|k.im| * (x - t)) * M₀ * (B * Real.exp (|k.im| * t)) := by gcongr
    _ = C * M₀ * B * Real.exp (|k.im| * x) := by
          rw [mul_sub, Real.exp_sub]
          field_simp [(Real.exp_pos (|k.im| * t)).ne']

private lemma norm_integral_sin_div_mul_pot_le {q : ℝ → ℝ} {M₀ B : ℝ}
    (hM₀ : ∀ t ∈ Icc (0 : ℝ) 1, |q t| ≤ M₀) (hB : 0 ≤ B) {k : ℂ} (hk : k ≠ 0) {r : ℝ → ℂ}
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, ‖r t‖ ≤ B * Real.exp (|k.im| * t))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖∫ t in (0 : ℝ)..x, Complex.sin (k * (x - t)) / k * (q t : ℂ) * r t‖ ≤
      M₀ * B / ‖k‖ * Real.exp (|k.im| * x) := by
  have h := norm_integral_kernel_mul_pot_le (K := fun t ↦ Complex.sin (k * (x - t)) / k)
    hM₀ hB (inv_nonneg.2 (norm_nonneg k)) (fun t ht ↦ by
      rw [norm_div, div_eq_inv_mul]
      gcongr
      rw [← Complex.ofReal_sub]
      exact norm_sin_mul_real_le k (sub_nonneg.2 ht.2)) hr hx
  exact h.trans_eq (by ring)

private lemma norm_integral_cos_mul_pot_le {q : ℝ → ℝ} {M₀ B : ℝ}
    (hM₀ : ∀ t ∈ Icc (0 : ℝ) 1, |q t| ≤ M₀) (hB : 0 ≤ B) (k : ℂ) {r : ℝ → ℂ}
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, ‖r t‖ ≤ B * Real.exp (|k.im| * t))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖∫ t in (0 : ℝ)..x, Complex.cos (k * (x - t)) * (q t : ℂ) * r t‖ ≤
      M₀ * B * Real.exp (|k.im| * x) :=
  (norm_integral_kernel_mul_pot_le (K := fun t ↦ Complex.cos (k * (x - t)))
    hM₀ hB zero_le_one (fun t ht ↦ by
      rw [one_mul, ← Complex.ofReal_sub]
      exact norm_cos_mul_real_le k (sub_nonneg.2 ht.2)) hr hx).trans_eq (by ring)

private lemma exists_bound_on_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨M, (norm_nonneg (f 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩),
    fun t ht ↦ by simpa only [Real.norm_eq_abs] using hM t ht⟩

private lemma exists_c1_bounds_on_Icc {q q' : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (hq' : ContinuousOn q' (Icc 0 1)) :
    ∃ M₀ M₁ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, |q t| ≤ M₀) ∧ (∀ t ∈ Icc (0 : ℝ) 1, |q' t| ≤ M₁) := by
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_bound_on_Icc hq
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := exists_bound_on_Icc hq'
  exact ⟨M₀, M₁, hM₀_nn, hM₁_nn, hM₀, hM₁⟩

private lemma norm_sturmCos_sub_cos_le_of_bound {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    {M₀ : ℝ} (hM : ∀ t ∈ Icc (0 : ℝ) 1, |q t| ≤ M₀)
    {k : ℂ} (hk : 1 ≤ ‖k‖) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖sturmCos q x (k ^ 2) - Complex.cos (k * x)‖ ≤
      M₀ * Real.exp M₀ / ‖k‖ * Real.exp (|k.im| * x) := by
  have hk0 : k ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le zero_lt_one hk)
  rw [sturmCos_eq_volterra hq hk0 hx, add_sub_cancel_left]
  exact norm_integral_sin_div_mul_pot_le hM (Real.exp_pos M₀).le hk0
    (fun t ht ↦ (norm_sturmCos_le hq hM hk ht).trans_eq (by rw [Real.exp_add, mul_comm])) hx

private lemma norm_sturmSin_sub_sin_div_le_of_bound {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    {M₀ : ℝ} (hM : ∀ t ∈ Icc (0 : ℝ) 1, |q t| ≤ M₀)
    {k : ℂ} (hk : 1 ≤ ‖k‖) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖sturmSin q x (k ^ 2) - Complex.sin (k * x) / k‖ ≤
      M₀ * Real.exp M₀ / ‖k‖ ^ 2 * Real.exp (|k.im| * x) := by
  have hk_pos : 0 < ‖k‖ := lt_of_lt_of_le zero_lt_one hk
  have hk0 : k ≠ 0 := norm_pos_iff.1 hk_pos
  rw [sturmSin_eq_volterra hq hk0 hx, add_sub_cancel_left]
  exact (norm_integral_sin_div_mul_pot_le hM (div_nonneg (Real.exp_pos M₀).le hk_pos.le) hk0
    (fun t ht ↦ (norm_sturmSin_le hq hM hk ht).trans_eq (by rw [Real.exp_add]; ring)) hx).trans_eq
    (by ring)

/-- Leading-order `C^0([0, 1])` asymptotic bound
`‖C(x, k ^ 2) - cos (k * x)‖ ≤ K / ‖k‖ * exp (|k.im| * x)`. -/
theorem norm_sturmCos_sub_cos_le {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) :
    ∃ K ≥ 0, ∀ k : ℂ, 1 ≤ ‖k‖ → ∀ x ∈ Icc (0 : ℝ) 1,
      ‖sturmCos q x (k ^ 2) - Complex.cos (k * x)‖ ≤ K / ‖k‖ * Real.exp (|k.im| * x) := by
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_bound_on_Icc hq
  exact ⟨M₀ * Real.exp M₀, mul_nonneg hM₀_nn (Real.exp_pos _).le,
    fun k hk x hx ↦ norm_sturmCos_sub_cos_le_of_bound hq hM₀ hk hx⟩

/-- Leading-order `C^0([0, 1])` asymptotic bound
`‖S(x, k ^ 2) - sin (k * x) / k‖ ≤ K / ‖k‖ ^ 2 * exp (|k.im| * x)`. -/
theorem norm_sturmSin_sub_sin_div_le {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) :
    ∃ K ≥ 0, ∀ k : ℂ, 1 ≤ ‖k‖ → ∀ x ∈ Icc (0 : ℝ) 1,
      ‖sturmSin q x (k ^ 2) - Complex.sin (k * x) / k‖ ≤ K / ‖k‖ ^ 2 * Real.exp (|k.im| * x) := by
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_bound_on_Icc hq
  exact ⟨M₀ * Real.exp M₀, mul_nonneg hM₀_nn (Real.exp_pos _).le,
    fun k hk x hx ↦ norm_sturmSin_sub_sin_div_le_of_bound hq hM₀ hk hx⟩

private lemma sturmHalfInt_clamp_eq {q : ℝ → ℝ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..s, sturmClampPot q u = sturmHalfInt q s := by
  rw [sturmHalfInt_def]
  congr 1
  exact intervalIntegral.integral_congr fun u hu ↦
    sturmClampPot_of_mem q ⟨(uIcc_of_le hs.1 ▸ hu).1, (uIcc_of_le hs.1 ▸ hu).2.trans hs.2⟩

private lemma hasDerivWithinAt_sturmHalfInt {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (sturmHalfInt q) ((1 / 2 : ℝ) * q t) (Icc 0 1) t := by
  let g : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..s, sturmClampPot q u
  have hc := continuous_sturmClampPot hq
  have hg : HasDerivAt g ((1 / 2 : ℝ) * sturmClampPot q t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul (1 / 2 : ℝ)
  have hg' : HasDerivWithinAt g ((1 / 2 : ℝ) * q t) (Icc 0 1) t :=
    sturmClampPot_of_mem q ht ▸ hg.hasDerivWithinAt
  exact hg'.congr (fun s hs ↦ (sturmHalfInt_clamp_eq hs).symm) (sturmHalfInt_clamp_eq ht).symm

private lemma continuousOn_sturmHalfInt {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) :
    ContinuousOn (sturmHalfInt q) (Icc 0 1) :=
  fun _ ht ↦ (hasDerivWithinAt_sturmHalfInt hq ht).continuousWithinAt

private lemma abs_sturmHalfInt_le {q : ℝ → ℝ} {M₀ : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, |q t| ≤ M₀) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |sturmHalfInt q t| ≤ M₀ / 2 := by
  have hM₀ : 0 ≤ M₀ := (abs_nonneg (q 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hint : ‖∫ u in (0 : ℝ)..t, q u‖ ≤ M₀ :=
    norm_integral_mul_exp_le (g := q) hM₀ ht fun u hu ↦ by
      simpa only [Real.norm_eq_abs] using hM u ⟨hu.1, hu.2.trans ht.2⟩
  rw [sturmHalfInt_def, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  calc (1 / 2 : ℝ) * |∫ u in (0 : ℝ)..t, q u|
      = (1 / 2 : ℝ) * ‖∫ u in (0 : ℝ)..t, q u‖ := by simp only [Real.norm_eq_abs]
    _ ≤ (1 / 2 : ℝ) * M₀ := by gcongr
    _ = M₀ / 2 := by ring

private lemma integral_mul_sturmHalfInt {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..x, q t * sturmHalfInt q t = (sturmHalfInt q x) ^ 2 := by
  let g : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..s, sturmClampPot q u
  have hc := continuous_sturmClampPot hq
  have hg : ∀ t : ℝ, HasDerivAt g ((1 / 2 : ℝ) * sturmClampPot q t) t := fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul (1 / 2 : ℝ)
  have hgsq : ∀ t ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun s ↦ (g s) ^ 2) (sturmClampPot q t * g t) t := fun t _ ↦
    ((hg t).pow 2).congr_deriv (by ring)
  have hcont : Continuous (fun t ↦ sturmClampPot q t * g t) :=
    hc.mul (continuous_iff_continuousAt.2 fun t ↦ (hg t).continuousAt)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hgsq (hcont.intervalIntegrable 0 x)
  have hg_eq : ∀ s ∈ Icc (0 : ℝ) 1, g s = sturmHalfInt q s :=
    fun s hs ↦ sturmHalfInt_clamp_eq hs
  have hcongr : ∫ t in (0 : ℝ)..x, sturmClampPot q t * g t =
      ∫ t in (0 : ℝ)..x, q t * sturmHalfInt q t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨(uIcc_of_le hx.1 ▸ ht).1, (uIcc_of_le hx.1 ▸ ht).2.trans hx.2⟩
    rw [sturmClampPot_of_mem q ht1, hg_eq t ht1]
  have hg0 : g 0 = 0 := by simp [g]
  rw [hcongr, hg_eq x hx, hg0] at hftc
  linarith

private lemma integral_sin_div_mul_pot_add {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    {k : ℂ} {f r : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) (hr : ContinuousOn r (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - t)) / k * (q t : ℂ) * (f t + r t) =
      (∫ t in (0 : ℝ)..x, Complex.sin (k * (x - t)) / k * (q t : ℂ) * f t) +
        ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - t)) / k * (q t : ℂ) * r t := by
  have hsub := uIcc_zero_subset_Icc hx
  have hsin : ContinuousOn (fun t : ℝ ↦ Complex.sin (k * ((x : ℂ) - t)) / k) (Icc 0 1) := by
    fun_prop
  have hi1 : IntervalIntegrable
      (fun t : ℝ ↦ Complex.sin (k * (x - t)) / k * (q t : ℂ) * f t) MeasureTheory.volume 0 x :=
    (((hsin.mul (continuousOn_ofReal_comp hq)).mul hf).mono hsub).intervalIntegrable
  have hi2 : IntervalIntegrable
      (fun t : ℝ ↦ Complex.sin (k * (x - t)) / k * (q t : ℂ) * r t) MeasureTheory.volume 0 x :=
    (((hsin.mul (continuousOn_ofReal_comp hq)).mul hr).mono hsub).intervalIntegrable
  rw [← intervalIntegral.integral_add hi1 hi2]
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

private lemma integral_cos_mul_pot_add {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    {k : ℂ} {f r : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) (hr : ContinuousOn r (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - t)) * (q t : ℂ) * (f t + r t) =
      (∫ t in (0 : ℝ)..x, Complex.cos (k * (x - t)) * (q t : ℂ) * f t) +
        ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - t)) * (q t : ℂ) * r t := by
  have hsub := uIcc_zero_subset_Icc hx
  have hcos : ContinuousOn (fun t : ℝ ↦ Complex.cos (k * ((x : ℂ) - t))) (Icc 0 1) := by fun_prop
  have hi1 : IntervalIntegrable
      (fun t : ℝ ↦ Complex.cos (k * (x - t)) * (q t : ℂ) * f t) MeasureTheory.volume 0 x :=
    (((hcos.mul (continuousOn_ofReal_comp hq)).mul hf).mono hsub).intervalIntegrable
  have hi2 : IntervalIntegrable
      (fun t : ℝ ↦ Complex.cos (k * (x - t)) * (q t : ℂ) * r t) MeasureTheory.volume 0 x :=
    (((hcos.mul (continuousOn_ofReal_comp hq)).mul hr).mono hsub).intervalIntegrable
  rw [← intervalIntegral.integral_add hi1 hi2]
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

private lemma integral_sin_div_mul_cos_eq {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    {k : ℂ} (hk0 : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - t)) / k * (q t : ℂ) * Complex.cos (k * t) =
      (Complex.sin (k * x) / k) * (sturmHalfInt q x : ℂ) +
        (2 * k)⁻¹ * ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - 2 * t)) * (q t : ℂ) := by
  have hsub := uIcc_zero_subset_Icc hx
  have hqC := continuousOn_ofReal_comp hq
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ (Complex.sin (k * x) / (2 * k)) * (q t : ℂ))
      MeasureTheory.volume 0 x := ((continuousOn_const.mul hqC).mono hsub).intervalIntegrable
  have hi2 : IntervalIntegrable
      (fun t : ℝ ↦ (2 * k)⁻¹ * (Complex.sin (k * (x - 2 * t)) * (q t : ℂ)))
      MeasureTheory.volume 0 x :=
    ((continuousOn_const.mul (((by fun_prop : Continuous fun t : ℝ ↦
      Complex.sin (k * ((x : ℂ) - 2 * t))).continuousOn).mul hqC)).mono hsub).intervalIntegrable
  have hfun : (fun t : ℝ ↦ Complex.sin (k * (x - t)) / k * (q t : ℂ) * Complex.cos (k * t)) =
      fun t : ℝ ↦ (Complex.sin (k * x) / (2 * k)) * (q t : ℂ) +
        (2 * k)⁻¹ * (Complex.sin (k * (x - 2 * t)) * (q t : ℂ)) := funext fun t ↦ by
    calc Complex.sin (k * (x - t)) / k * (q t : ℂ) * Complex.cos (k * t)
        = (2 * k)⁻¹ * (2 * Complex.sin (k * (x - t)) * Complex.cos (k * t)) * (q t : ℂ) := by
            field_simp [hk0]
      _ = (2 * k)⁻¹ * (Complex.sin (k * x) + Complex.sin (k * (x - 2 * t))) * (q t : ℂ) := by
            rw [two_mul_sin_sub_mul_cos]
      _ = _ := by ring
  rw [hfun, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, sturmHalfInt_def]
  push_cast; ring

private lemma integral_sin_div_mul_sin_div_eq {q f : ℝ → ℝ}
    (hq : ContinuousOn q (Icc 0 1)) (hf : ContinuousOn f (Icc 0 1))
    {k : ℂ} (hk0 : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..x,
        Complex.sin (k * (x - t)) / k * (q t : ℂ) * (Complex.sin (k * t) / k * (f t : ℂ)) =
      -(Complex.cos (k * x) / (2 * k ^ 2)) * ((∫ t in (0 : ℝ)..x, q t * f t : ℝ) : ℂ) +
        (2 * k ^ 2)⁻¹ * ∫ t in (0 : ℝ)..x,
          Complex.cos (k * (x - 2 * t)) * ((q t : ℂ) * (f t : ℂ)) := by
  have hsub := uIcc_zero_subset_Icc hx
  have hqfC : ContinuousOn (fun t : ℝ ↦ (q t : ℂ) * (f t : ℂ)) (Icc 0 1) :=
    (continuousOn_ofReal_comp hq).mul (continuousOn_ofReal_comp hf)
  have hi1 : IntervalIntegrable
      (fun t : ℝ ↦ -(Complex.cos (k * x) / (2 * k ^ 2)) * ((q t : ℂ) * (f t : ℂ)))
      MeasureTheory.volume 0 x := ((continuousOn_const.mul hqfC).mono hsub).intervalIntegrable
  have hi2 : IntervalIntegrable
      (fun t : ℝ ↦ (2 * k ^ 2)⁻¹ * (Complex.cos (k * (x - 2 * t)) * ((q t : ℂ) * (f t : ℂ))))
      MeasureTheory.volume 0 x :=
    ((continuousOn_const.mul (((by fun_prop : Continuous fun t : ℝ ↦
      Complex.cos (k * ((x : ℂ) - 2 * t))).continuousOn).mul hqfC)).mono hsub).intervalIntegrable
  have hfun : (fun t : ℝ ↦
        Complex.sin (k * (x - t)) / k * (q t : ℂ) * (Complex.sin (k * t) / k * (f t : ℂ))) =
      fun t : ℝ ↦ -(Complex.cos (k * x) / (2 * k ^ 2)) * ((q t : ℂ) * (f t : ℂ)) +
        (2 * k ^ 2)⁻¹ * (Complex.cos (k * (x - 2 * t)) * ((q t : ℂ) * (f t : ℂ))) :=
    funext fun t ↦ by
    calc Complex.sin (k * (x - t)) / k * (q t : ℂ) * (Complex.sin (k * t) / k * (f t : ℂ))
        = (2 * k ^ 2)⁻¹ * (2 * Complex.sin (k * (x - t)) * Complex.sin (k * t)) *
            ((q t : ℂ) * (f t : ℂ)) := by field_simp [hk0]
      _ = (2 * k ^ 2)⁻¹ * (Complex.cos (k * (x - 2 * t)) - Complex.cos (k * x)) *
            ((q t : ℂ) * (f t : ℂ)) := by rw [two_mul_sin_sub_mul_sin]
      _ = _ := by ring
  have hreal : ∫ t in (0 : ℝ)..x, (q t : ℂ) * (f t : ℂ) =
      ((∫ t in (0 : ℝ)..x, q t * f t : ℝ) : ℂ) := by
    rw [show (fun t : ℝ ↦ (q t : ℂ) * (f t : ℂ)) = fun t : ℝ ↦ ((q t * f t : ℝ) : ℂ) from
        funext fun t ↦ by push_cast; ring, intervalIntegral.integral_ofReal]
  rw [hfun, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hreal]

private lemma integral_cos_mul_cos_eq {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (k : ℂ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - t)) * (q t : ℂ) * Complex.cos (k * t) =
      Complex.cos (k * x) * (sturmHalfInt q x : ℂ) +
        (2 : ℂ)⁻¹ * ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - 2 * t)) * (q t : ℂ) := by
  have hsub := uIcc_zero_subset_Icc hx
  have hqC := continuousOn_ofReal_comp hq
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ (Complex.cos (k * x) / 2) * (q t : ℂ))
      MeasureTheory.volume 0 x := ((continuousOn_const.mul hqC).mono hsub).intervalIntegrable
  have hi2 : IntervalIntegrable
      (fun t : ℝ ↦ (2 : ℂ)⁻¹ * (Complex.cos (k * (x - 2 * t)) * (q t : ℂ)))
      MeasureTheory.volume 0 x :=
    ((continuousOn_const.mul (((by fun_prop : Continuous fun t : ℝ ↦
      Complex.cos (k * ((x : ℂ) - 2 * t))).continuousOn).mul hqC)).mono hsub).intervalIntegrable
  have hfun : (fun t : ℝ ↦ Complex.cos (k * (x - t)) * (q t : ℂ) * Complex.cos (k * t)) =
      fun t : ℝ ↦ (Complex.cos (k * x) / 2) * (q t : ℂ) +
        (2 : ℂ)⁻¹ * (Complex.cos (k * (x - 2 * t)) * (q t : ℂ)) := funext fun t ↦ by
    calc Complex.cos (k * (x - t)) * (q t : ℂ) * Complex.cos (k * t)
        = (2 : ℂ)⁻¹ * (2 * Complex.cos (k * (x - t)) * Complex.cos (k * t)) * (q t : ℂ) := by ring
      _ = (2 : ℂ)⁻¹ * (Complex.cos (k * x) + Complex.cos (k * (x - 2 * t))) * (q t : ℂ) := by
            rw [two_mul_cos_sub_mul_cos]
      _ = _ := by ring
  rw [hfun, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, sturmHalfInt_def]
  push_cast; ring

private lemma integral_cos_mul_sin_div_eq {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    {k : ℂ} (hk0 : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - t)) * (q t : ℂ) * (Complex.sin (k * t) / k) =
      (Complex.sin (k * x) / k) * (sturmHalfInt q x : ℂ) -
        (2 * k)⁻¹ * ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - 2 * t)) * (q t : ℂ) := by
  have hsub := uIcc_zero_subset_Icc hx
  have hqC := continuousOn_ofReal_comp hq
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ (Complex.sin (k * x) / (2 * k)) * (q t : ℂ))
      MeasureTheory.volume 0 x := ((continuousOn_const.mul hqC).mono hsub).intervalIntegrable
  have hi2 : IntervalIntegrable
      (fun t : ℝ ↦ (2 * k)⁻¹ * (Complex.sin (k * (x - 2 * t)) * (q t : ℂ)))
      MeasureTheory.volume 0 x :=
    ((continuousOn_const.mul (((by fun_prop : Continuous fun t : ℝ ↦
      Complex.sin (k * ((x : ℂ) - 2 * t))).continuousOn).mul hqC)).mono hsub).intervalIntegrable
  have hfun : (fun t : ℝ ↦ Complex.cos (k * (x - t)) * (q t : ℂ) * (Complex.sin (k * t) / k)) =
      fun t : ℝ ↦ (Complex.sin (k * x) / (2 * k)) * (q t : ℂ) -
        (2 * k)⁻¹ * (Complex.sin (k * (x - 2 * t)) * (q t : ℂ)) := funext fun t ↦ by
    calc Complex.cos (k * (x - t)) * (q t : ℂ) * (Complex.sin (k * t) / k)
        = (2 * k)⁻¹ * (2 * Complex.cos (k * (x - t)) * Complex.sin (k * t)) * (q t : ℂ) := by
            field_simp [hk0]
      _ = (2 * k)⁻¹ * (Complex.sin (k * x) - Complex.sin (k * (x - 2 * t))) * (q t : ℂ) := by
            rw [two_mul_cos_sub_mul_sin]
      _ = _ := by ring
  rw [hfun, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, sturmHalfInt_def]
  push_cast; ring

private lemma norm_half_inv_mul_sin_two_le {q q' : ℝ → ℝ} (hq' : ContinuousOn q' (Icc 0 1))
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt q (q' t) (Icc 0 1) t)
    {M₀ M₁ : ℝ} (hM₀ : ∀ t ∈ Icc (0 : ℝ) 1, |q t| ≤ M₀)
    (hM₁ : ∀ t ∈ Icc (0 : ℝ) 1, |q' t| ≤ M₁)
    {k : ℂ} (hk0 : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖(2 * k)⁻¹ * ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - 2 * t)) * (q t : ℂ)‖ ≤
      (2 * M₀ + M₁) / 4 / ‖k‖ ^ 2 * Real.exp (|k.im| * x) := by
  have h1 := norm_inv_mul_integral_sin_sub_two_mul_le (continuousOn_ofReal_comp hq')
    (fun t ht ↦ (hderiv t ht).ofReal_comp)
    (fun t ht ↦ by simpa only [Complex.norm_real, Real.norm_eq_abs] using hM₀ t ht)
    (fun t ht ↦ by simpa only [Complex.norm_real, Real.norm_eq_abs] using hM₁ t ht) hk0 hx
  rw [show (2 * k)⁻¹ * ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - 2 * t)) * (q t : ℂ) =
      (2 : ℂ)⁻¹ * (k⁻¹ * ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - 2 * t)) * (q t : ℂ)) by ring,
    norm_mul, norm_inv, Complex.norm_ofNat]
  calc (2 : ℝ)⁻¹ * ‖k⁻¹ * ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - 2 * t)) * (q t : ℂ)‖
      ≤ (2 : ℝ)⁻¹ * ((2 * M₀ + M₁) / (2 * ‖k‖ ^ 2) * Real.exp (|k.im| * x)) := by gcongr
    _ = (2 * M₀ + M₁) / 4 / ‖k‖ ^ 2 * Real.exp (|k.im| * x) := by ring

private lemma norm_half_inv_sq_mul_cos_two_le {f f' : ℝ → ℂ} {M₀ M₁ : ℝ}
    (hf' : ContinuousOn f' (Icc 0 1))
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hM₀ : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ M₀) (hM₁ : ∀ t ∈ Icc (0 : ℝ) 1, ‖f' t‖ ≤ M₁)
    {k : ℂ} (hk0 : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖(2 * k ^ 2)⁻¹ * ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - 2 * t)) * f t‖ ≤
      (2 * M₀ + M₁) / 4 / ‖k‖ ^ 3 * Real.exp (|k.im| * x) := by
  have h1 := norm_inv_mul_integral_cos_sub_two_mul_le hf' hderiv hM₀ hM₁ hk0 hx
  rw [show (2 * k ^ 2)⁻¹ * ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - 2 * t)) * f t =
      (2 * k)⁻¹ * (k⁻¹ * ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - 2 * t)) * f t) by ring,
    norm_mul, norm_inv, norm_mul, Complex.norm_ofNat]
  calc (2 * ‖k‖)⁻¹ * ‖k⁻¹ * ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - 2 * t)) * f t‖
      ≤ (2 * ‖k‖)⁻¹ * ((2 * M₀ + M₁) / (2 * ‖k‖ ^ 2) * Real.exp (|k.im| * x)) := by gcongr
    _ = (2 * M₀ + M₁) / 4 / ‖k‖ ^ 3 * Real.exp (|k.im| * x) := by ring

/-- First-order `C^1` asymptotic expansion for `ODE.sturmCos` (`HasDerivWithinAt` form). -/
theorem norm_sturmCos_sub_le_of_hasDerivWithinAt {q q' : ℝ → ℝ}
    (hq : ContinuousOn q (Icc 0 1)) (hq' : ContinuousOn q' (Icc 0 1))
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt q (q' t) (Icc 0 1) t) :
    ∃ K ≥ 0, ∀ k : ℂ, 1 ≤ ‖k‖ → ∀ x ∈ Icc (0 : ℝ) 1,
      ‖sturmCos q x (k ^ 2) - Complex.cos (k * x) -
          (Complex.sin (k * x) / k) * (sturmHalfInt q x : ℂ)‖ ≤
        K / ‖k‖ ^ 2 * Real.exp (|k.im| * x) := by
  obtain ⟨M₀, M₁, hM₀_nn, hM₁_nn, hM₀, hM₁⟩ := exists_c1_bounds_on_Icc hq hq'
  refine ⟨(2 * M₀ + M₁) / 4 + M₀ ^ 2 * Real.exp M₀, by positivity, fun k hk x hx ↦ ?_⟩
  have hk_pos : 0 < ‖k‖ := lt_of_lt_of_le zero_lt_one hk
  have hk0 : k ≠ 0 := norm_pos_iff.1 hk_pos
  let r₀ : ℝ → ℂ := fun t ↦ sturmCos q t (k ^ 2) - Complex.cos (k * t)
  have hcos : ContinuousOn (fun t : ℝ ↦ Complex.cos (k * (t : ℂ))) (Icc 0 1) := by fun_prop
  have hr₀ : ContinuousOn r₀ (Icc 0 1) := (continuous_sturmCos hq (k ^ 2)).continuousOn.sub hcos
  have hvol : sturmCos q x (k ^ 2) = Complex.cos (k * x) +
      ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - t)) / k * (q t : ℂ) *
        (Complex.cos (k * t) + r₀ t) := by
    rw [sturmCos_eq_volterra hq hk0 hx]
    congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by simp [r₀]
  rw [hvol, integral_sin_div_mul_pot_add hq hcos hr₀ hx, integral_sin_div_mul_cos_eq hq hk0 hx,
    show Complex.cos (k * x) + ((Complex.sin (k * x) / k * (sturmHalfInt q x : ℂ) +
        (2 * k)⁻¹ * ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - 2 * t)) * (q t : ℂ)) +
        ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - t)) / k * (q t : ℂ) * r₀ t) -
      Complex.cos (k * x) - Complex.sin (k * x) / k * (sturmHalfInt q x : ℂ) =
      ((2 * k)⁻¹ * ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - 2 * t)) * (q t : ℂ)) +
        ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - t)) / k * (q t : ℂ) * r₀ t by ring]
  have hb1 := norm_half_inv_mul_sin_two_le hq' hderiv hM₀ hM₁ hk0 hx
  have hb2 : ‖∫ t in (0 : ℝ)..x, Complex.sin (k * (x - t)) / k * (q t : ℂ) * r₀ t‖ ≤
      M₀ ^ 2 * Real.exp M₀ / ‖k‖ ^ 2 * Real.exp (|k.im| * x) :=
    (norm_integral_sin_div_mul_pot_le hM₀
      (div_nonneg (mul_nonneg hM₀_nn (Real.exp_pos M₀).le) hk_pos.le) hk0
      (fun t ht ↦ (norm_sturmCos_sub_cos_le_of_bound hq hM₀ hk ht).trans_eq (by ring))
      hx).trans_eq (by ring)
  exact (norm_add_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by ring))

/-- Exact `C^1` remainder asymptotic expansion for `ODE.sturmCos` (`HasDerivWithinAt` form). -/
theorem norm_sturmCos_sub_rem_le_of_hasDerivWithinAt {q q' : ℝ → ℝ}
    (hq : ContinuousOn q (Icc 0 1)) (hq' : ContinuousOn q' (Icc 0 1))
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt q (q' t) (Icc 0 1) t) :
    ∃ K ≥ 0, ∀ k : ℂ, 1 ≤ ‖k‖ → ∀ x ∈ Icc (0 : ℝ) 1,
      ‖sturmCos q x (k ^ 2) - Complex.cos (k * x) -
          (Complex.sin (k * x) / k) * (sturmHalfInt q x : ℂ) -
          (Complex.cos (k * x) / k ^ 2) * (sturmSecondCoeff q x : ℂ) +
          (1 / (4 * k ^ 2)) *
            ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - 2 * t)) * (q' t : ℂ)‖ ≤
        K / ‖k‖ ^ 3 * Real.exp (|k.im| * x) := by
  obtain ⟨M₀, M₁, hM₀_nn, hM₁_nn, hM₀, hM₁⟩ := exists_c1_bounds_on_Icc hq hq'
  obtain ⟨K₁, hK₁_nn, hr₁_bd⟩ := norm_sturmCos_sub_le_of_hasDerivWithinAt hq hq' hderiv
  refine ⟨(M₀ ^ 2 + (M₁ * M₀ + M₀ ^ 2) / 2) / 4 + M₀ * K₁, by positivity, fun k hk x hx ↦ ?_⟩
  have hk0 : k ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le zero_lt_one hk)
  let r₁ : ℝ → ℂ := fun t ↦ sturmCos q t (k ^ 2) - Complex.cos (k * t) -
    (Complex.sin (k * t) / k) * (sturmHalfInt q t : ℂ)
  have hcos : ContinuousOn (fun t : ℝ ↦ Complex.cos (k * (t : ℂ))) (Icc 0 1) := by fun_prop
  have hqC := continuousOn_ofReal_comp hq
  have hQC := continuousOn_ofReal_comp (continuousOn_sturmHalfInt hq)
  have hsinQ : ContinuousOn (fun t : ℝ ↦ Complex.sin (k * (t : ℂ)) / k * (sturmHalfInt q t : ℂ))
      (Icc 0 1) :=
    ((Complex.continuous_sin.comp (continuous_const.mul Complex.continuous_ofReal)).div_const
      k).continuousOn.mul hQC
  have hr₁ : ContinuousOn r₁ (Icc 0 1) :=
    ((continuous_sturmCos hq (k ^ 2)).continuousOn.sub hcos).sub hsinQ
  have hsinQr₁ : ContinuousOn
      (fun t : ℝ ↦ Complex.sin (k * (t : ℂ)) / k * (sturmHalfInt q t : ℂ) + r₁ t) (Icc 0 1) :=
    hsinQ.add hr₁
  have hvol : sturmCos q x (k ^ 2) = Complex.cos (k * x) +
      ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - t)) / k * (q t : ℂ) *
        (Complex.cos (k * t) + (Complex.sin (k * t) / k * (sturmHalfInt q t : ℂ) + r₁ t)) := by
    rw [sturmCos_eq_volterra hq hk0 hx]
    congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by simp [r₁]
  rw [hvol, integral_sin_div_mul_pot_add hq hcos hsinQr₁ hx,
    integral_sin_div_mul_pot_add hq hsinQ hr₁ hx, integral_sin_div_mul_cos_eq hq hk0 hx,
    integral_sin_sub_two_mul_eq (continuousOn_ofReal_comp hq')
      (fun t ht ↦ (hderiv t ht).ofReal_comp) hk0 hx,
    integral_sin_div_mul_sin_div_eq hq (continuousOn_sturmHalfInt hq) hk0 hx,
    integral_mul_sturmHalfInt hq hx, sturmSecondCoeff_def]
  have hdiff : Complex.cos (k * x) +
        ((Complex.sin (k * x) / k * (sturmHalfInt q x : ℂ) +
          (2 * k)⁻¹ * (((q x : ℂ) - (q 0 : ℂ)) / (2 * k) * Complex.cos (k * x) -
            1 / (2 * k) * ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - 2 * t)) * (q' t : ℂ))) +
          ((-(Complex.cos (k * x) / (2 * k ^ 2)) * ((sturmHalfInt q x ^ 2 : ℝ) : ℂ) +
            (2 * k ^ 2)⁻¹ * ∫ t in (0 : ℝ)..x,
              Complex.cos (k * (x - 2 * t)) * ((q t : ℂ) * (sturmHalfInt q t : ℂ))) +
            ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - t)) / k * (q t : ℂ) * r₁ t)) -
        Complex.cos (k * x) - Complex.sin (k * x) / k * (sturmHalfInt q x : ℂ) -
        Complex.cos (k * x) / k ^ 2 *
          (((q x - q 0) / 4 - 1 / 2 * sturmHalfInt q x ^ 2 : ℝ) : ℂ) +
        1 / (4 * k ^ 2) * ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - 2 * t)) * (q' t : ℂ) =
      ((2 * k ^ 2)⁻¹ * ∫ t in (0 : ℝ)..x,
        Complex.cos (k * (x - 2 * t)) * ((q t : ℂ) * (sturmHalfInt q t : ℂ))) +
        ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - t)) / k * (q t : ℂ) * r₁ t := by
    push_cast; ring
  rw [hdiff]
  have hqQ_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ ↦ (q s : ℂ) * (sturmHalfInt q s : ℂ))
        ((q' t : ℂ) * (sturmHalfInt q t : ℂ) + (q t : ℂ) * ((1 / 2 : ℂ) * (q t : ℂ)))
        (Icc 0 1) t := fun t ht ↦
    ((hderiv t ht).ofReal_comp).mul
      (by simpa using (hasDerivWithinAt_sturmHalfInt hq ht).ofReal_comp)
  have hqQ'_c : ContinuousOn
      (fun t : ℝ ↦ (q' t : ℂ) * (sturmHalfInt q t : ℂ) + (q t : ℂ) * ((1 / 2 : ℂ) * (q t : ℂ)))
      (Icc 0 1) :=
    ((continuousOn_ofReal_comp hq').mul hQC).add (hqC.mul (continuousOn_const.mul hqC))
  have hb_cos2 := norm_half_inv_sq_mul_cos_two_le (M₀ := M₀ ^ 2 / 2)
    (M₁ := (M₁ * M₀ + M₀ ^ 2) / 2) hqQ'_c hqQ_d
    (fun t ht ↦ by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (mul_le_mul (hM₀ t ht) (abs_sturmHalfInt_le hM₀ ht) (abs_nonneg _) hM₀_nn).trans_eq
        (by ring))
    (fun t ht ↦ by
      have hqt := hM₀ t ht; have hq't := hM₁ t ht; have hQt := abs_sturmHalfInt_le hM₀ ht
      calc ‖(q' t : ℂ) * (sturmHalfInt q t : ℂ) + (q t : ℂ) * ((1 / 2 : ℂ) * (q t : ℂ))‖
          ≤ ‖(q' t : ℂ) * (sturmHalfInt q t : ℂ)‖ + ‖(q t : ℂ) * ((1 / 2 : ℂ) * (q t : ℂ))‖ :=
            norm_add_le _ _
        _ = |q' t| * |sturmHalfInt q t| + |q t| * ((1 / 2 : ℝ) * |q t|) := by
            simp [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ M₁ * (M₀ / 2) + M₀ * ((1 / 2 : ℝ) * M₀) := by gcongr
        _ = (M₁ * M₀ + M₀ ^ 2) / 2 := by ring) hk0 hx
  have hb_r₁ : ‖∫ t in (0 : ℝ)..x, Complex.sin (k * (x - t)) / k * (q t : ℂ) * r₁ t‖ ≤
      M₀ * K₁ / ‖k‖ ^ 3 * Real.exp (|k.im| * x) :=
    (norm_integral_sin_div_mul_pot_le hM₀ (div_nonneg hK₁_nn (sq_nonneg ‖k‖)) hk0
      (fun t ht ↦ hr₁_bd k hk t ht) hx).trans_eq (by ring)
  calc ‖((2 * k ^ 2)⁻¹ * ∫ t in (0 : ℝ)..x,
          Complex.cos (k * (x - 2 * t)) * ((q t : ℂ) * (sturmHalfInt q t : ℂ))) +
          ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - t)) / k * (q t : ℂ) * r₁ t‖
      ≤ ‖(2 * k ^ 2)⁻¹ * ∫ t in (0 : ℝ)..x,
            Complex.cos (k * (x - 2 * t)) * ((q t : ℂ) * (sturmHalfInt q t : ℂ))‖ +
          ‖∫ t in (0 : ℝ)..x, Complex.sin (k * (x - t)) / k * (q t : ℂ) * r₁ t‖ :=
        norm_add_le _ _
    _ ≤ (2 * (M₀ ^ 2 / 2) + (M₁ * M₀ + M₀ ^ 2) / 2) / 4 / ‖k‖ ^ 3 * Real.exp (|k.im| * x) +
          M₀ * K₁ / ‖k‖ ^ 3 * Real.exp (|k.im| * x) := add_le_add hb_cos2 hb_r₁
    _ = ((M₀ ^ 2 + (M₁ * M₀ + M₀ ^ 2) / 2) / 4 + M₀ * K₁) / ‖k‖ ^ 3 * Real.exp (|k.im| * x) := by
        ring

/-- Second-order `C^1` asymptotic expansion for `ODE.sturmSin` (`HasDerivWithinAt` form). -/
theorem norm_sturmSin_sub_le_of_hasDerivWithinAt {q q' : ℝ → ℝ}
    (hq : ContinuousOn q (Icc 0 1)) (hq' : ContinuousOn q' (Icc 0 1))
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt q (q' t) (Icc 0 1) t) :
    ∃ K ≥ 0, ∀ k : ℂ, 1 ≤ ‖k‖ → ∀ x ∈ Icc (0 : ℝ) 1,
      ‖sturmSin q x (k ^ 2) - Complex.sin (k * x) / k +
          (Complex.cos (k * x) / k ^ 2) * (sturmHalfInt q x : ℂ)‖ ≤
        K / ‖k‖ ^ 3 * Real.exp (|k.im| * x) := by
  obtain ⟨M₀, M₁, hM₀_nn, hM₁_nn, hM₀, hM₁⟩ := exists_c1_bounds_on_Icc hq hq'
  refine ⟨(2 * M₀ + M₁) / 4 + M₀ ^ 2 * Real.exp M₀, by positivity, fun k hk x hx ↦ ?_⟩
  have hk0 : k ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le zero_lt_one hk)
  let r_S : ℝ → ℂ := fun t ↦ sturmSin q t (k ^ 2) - Complex.sin (k * t) / k
  have hsin1 : ContinuousOn (fun t : ℝ ↦ Complex.sin (k * (t : ℂ)) / k * ((1 : ℝ) : ℂ))
      (Icc 0 1) := by fun_prop
  have hr_S : ContinuousOn r_S (Icc 0 1) :=
    (continuous_sturmSin hq (k ^ 2)).continuousOn.sub (by fun_prop)
  have hvol : sturmSin q x (k ^ 2) = Complex.sin (k * x) / k +
      ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - t)) / k * (q t : ℂ) *
        (Complex.sin (k * t) / k * ((1 : ℝ) : ℂ) + r_S t) := by
    rw [sturmSin_eq_volterra hq hk0 hx]
    congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by simp [r_S]
  rw [hvol, integral_sin_div_mul_pot_add hq hsin1 hr_S hx,
    integral_sin_div_mul_sin_div_eq (f := fun _ ↦ (1 : ℝ)) hq continuousOn_const hk0 hx]
  have hdiff : Complex.sin (k * x) / k +
        ((-(Complex.cos (k * x) / (2 * k ^ 2)) * ((∫ t in (0 : ℝ)..x, q t * 1 : ℝ) : ℂ) +
          (2 * k ^ 2)⁻¹ * ∫ t in (0 : ℝ)..x,
            Complex.cos (k * (x - 2 * t)) * ((q t : ℂ) * ((1 : ℝ) : ℂ))) +
          ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - t)) / k * (q t : ℂ) * r_S t) -
        Complex.sin (k * x) / k + Complex.cos (k * x) / k ^ 2 * (sturmHalfInt q x : ℂ) =
      ((2 * k ^ 2)⁻¹ * ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - 2 * t)) * (q t : ℂ)) +
        ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - t)) / k * (q t : ℂ) * r_S t := by
    rw [sturmHalfInt_def]; simp only [mul_one, Complex.ofReal_one]; push_cast; ring
  rw [hdiff]
  have hb1 := norm_half_inv_sq_mul_cos_two_le (continuousOn_ofReal_comp hq')
    (fun t ht ↦ (hderiv t ht).ofReal_comp)
    (fun t ht ↦ by simpa only [Complex.norm_real, Real.norm_eq_abs] using hM₀ t ht)
    (fun t ht ↦ by simpa only [Complex.norm_real, Real.norm_eq_abs] using hM₁ t ht) hk0 hx
  have hb2 : ‖∫ t in (0 : ℝ)..x, Complex.sin (k * (x - t)) / k * (q t : ℂ) * r_S t‖ ≤
      M₀ ^ 2 * Real.exp M₀ / ‖k‖ ^ 3 * Real.exp (|k.im| * x) :=
    (norm_integral_sin_div_mul_pot_le hM₀
      (div_nonneg (mul_nonneg hM₀_nn (Real.exp_pos M₀).le) (sq_nonneg ‖k‖)) hk0
      (fun t ht ↦ (norm_sturmSin_sub_sin_div_le_of_bound hq hM₀ hk ht).trans_eq (by ring))
      hx).trans_eq (by ring)
  exact (norm_add_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by ring))

/-- First-order `C^1` asymptotic expansion for `ODE.sturmCosDeriv` (`HasDerivWithinAt` form). -/
theorem norm_sturmCosDeriv_sub_le_of_hasDerivWithinAt {q q' : ℝ → ℝ}
    (hq : ContinuousOn q (Icc 0 1)) (hq' : ContinuousOn q' (Icc 0 1))
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt q (q' t) (Icc 0 1) t) :
    ∃ K ≥ 0, ∀ k : ℂ, 1 ≤ ‖k‖ → ∀ x ∈ Icc (0 : ℝ) 1,
      ‖sturmCosDeriv q x (k ^ 2) + k * Complex.sin (k * x) -
          Complex.cos (k * x) * (sturmHalfInt q x : ℂ)‖ ≤
        K / ‖k‖ * Real.exp (|k.im| * x) := by
  obtain ⟨M₀, M₁, hM₀_nn, hM₁_nn, hM₀, hM₁⟩ := exists_c1_bounds_on_Icc hq hq'
  refine ⟨(2 * M₀ + M₁) / 4 + M₀ ^ 2 * Real.exp M₀, by positivity, fun k hk x hx ↦ ?_⟩
  have hk_pos : 0 < ‖k‖ := lt_of_lt_of_le zero_lt_one hk
  have hk0 : k ≠ 0 := norm_pos_iff.1 hk_pos
  let r₀ : ℝ → ℂ := fun t ↦ sturmCos q t (k ^ 2) - Complex.cos (k * t)
  have hcos : ContinuousOn (fun t : ℝ ↦ Complex.cos (k * (t : ℂ))) (Icc 0 1) := by fun_prop
  have hr₀ : ContinuousOn r₀ (Icc 0 1) := (continuous_sturmCos hq (k ^ 2)).continuousOn.sub hcos
  have hvol : sturmCosDeriv q x (k ^ 2) = -k * Complex.sin (k * x) +
      ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - t)) * (q t : ℂ) * (Complex.cos (k * t) + r₀ t) := by
    rw [sturmCosDeriv_eq_volterra hq k hx]
    congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by simp [r₀]
  rw [hvol, integral_cos_mul_pot_add hq hcos hr₀ hx, integral_cos_mul_cos_eq hq k hx,
    show -k * Complex.sin (k * x) + ((Complex.cos (k * x) * (sturmHalfInt q x : ℂ) +
        (2 : ℂ)⁻¹ * ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - 2 * t)) * (q t : ℂ)) +
        ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - t)) * (q t : ℂ) * r₀ t) +
      k * Complex.sin (k * x) - Complex.cos (k * x) * (sturmHalfInt q x : ℂ) =
      ((2 : ℂ)⁻¹ * ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - 2 * t)) * (q t : ℂ)) +
        ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - t)) * (q t : ℂ) * r₀ t by ring]
  have hb1 : ‖(2 : ℂ)⁻¹ * ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - 2 * t)) * (q t : ℂ)‖ ≤
      (2 * M₀ + M₁) / 4 / ‖k‖ * Real.exp (|k.im| * x) := by
    have h1 := norm_integral_cos_sub_two_mul_le (continuousOn_ofReal_comp hq')
      (fun t ht ↦ (hderiv t ht).ofReal_comp)
      (fun t ht ↦ by simpa only [Complex.norm_real, Real.norm_eq_abs] using hM₀ t ht)
      (fun t ht ↦ by simpa only [Complex.norm_real, Real.norm_eq_abs] using hM₁ t ht) hk0 hx
    rw [norm_mul, norm_inv, Complex.norm_ofNat]
    calc (2 : ℝ)⁻¹ * ‖∫ t in (0 : ℝ)..x, Complex.cos (k * (x - 2 * t)) * (q t : ℂ)‖
        ≤ (2 : ℝ)⁻¹ * ((2 * M₀ + M₁) / (2 * ‖k‖) * Real.exp (|k.im| * x)) := by gcongr
      _ = (2 * M₀ + M₁) / 4 / ‖k‖ * Real.exp (|k.im| * x) := by ring
  have hb2 : ‖∫ t in (0 : ℝ)..x, Complex.cos (k * (x - t)) * (q t : ℂ) * r₀ t‖ ≤
      M₀ ^ 2 * Real.exp M₀ / ‖k‖ * Real.exp (|k.im| * x) :=
    (norm_integral_cos_mul_pot_le hM₀
      (div_nonneg (mul_nonneg hM₀_nn (Real.exp_pos M₀).le) hk_pos.le) k
      (fun t ht ↦ (norm_sturmCos_sub_cos_le_of_bound hq hM₀ hk ht).trans_eq (by ring)) hx).trans_eq
      (by ring)
  exact (norm_add_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by ring))

/-- First-order `C^1` asymptotic expansion for `ODE.sturmSinDeriv` (`HasDerivWithinAt` form). -/
theorem norm_sturmSinDeriv_sub_le_of_hasDerivWithinAt {q q' : ℝ → ℝ}
    (hq : ContinuousOn q (Icc 0 1)) (hq' : ContinuousOn q' (Icc 0 1))
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt q (q' t) (Icc 0 1) t) :
    ∃ K ≥ 0, ∀ k : ℂ, 1 ≤ ‖k‖ → ∀ x ∈ Icc (0 : ℝ) 1,
      ‖sturmSinDeriv q x (k ^ 2) - Complex.cos (k * x) -
          (Complex.sin (k * x) / k) * (sturmHalfInt q x : ℂ)‖ ≤
        K / ‖k‖ ^ 2 * Real.exp (|k.im| * x) := by
  obtain ⟨M₀, M₁, hM₀_nn, hM₁_nn, hM₀, hM₁⟩ := exists_c1_bounds_on_Icc hq hq'
  refine ⟨(2 * M₀ + M₁) / 4 + M₀ ^ 2 * Real.exp M₀, by positivity, fun k hk x hx ↦ ?_⟩
  have hk0 : k ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le zero_lt_one hk)
  let r_S : ℝ → ℂ := fun t ↦ sturmSin q t (k ^ 2) - Complex.sin (k * t) / k
  have hsin_t : ContinuousOn (fun t : ℝ ↦ Complex.sin (k * (t : ℂ)) / k) (Icc 0 1) := by fun_prop
  have hr_S : ContinuousOn r_S (Icc 0 1) := (continuous_sturmSin hq (k ^ 2)).continuousOn.sub hsin_t
  have hvol : sturmSinDeriv q x (k ^ 2) = Complex.cos (k * x) +
      ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - t)) * (q t : ℂ) *
        (Complex.sin (k * t) / k + r_S t) := by
    rw [sturmSinDeriv_eq_volterra hq k hx]
    congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by simp [r_S]
  rw [hvol, integral_cos_mul_pot_add hq hsin_t hr_S hx, integral_cos_mul_sin_div_eq hq hk0 hx,
    show Complex.cos (k * x) + ((Complex.sin (k * x) / k * (sturmHalfInt q x : ℂ) -
        (2 * k)⁻¹ * ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - 2 * t)) * (q t : ℂ)) +
        ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - t)) * (q t : ℂ) * r_S t) -
      Complex.cos (k * x) - Complex.sin (k * x) / k * (sturmHalfInt q x : ℂ) =
      -((2 * k)⁻¹ * ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - 2 * t)) * (q t : ℂ)) +
        ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - t)) * (q t : ℂ) * r_S t by ring]
  have hb1 := norm_half_inv_mul_sin_two_le hq' hderiv hM₀ hM₁ hk0 hx
  have hb2 : ‖∫ t in (0 : ℝ)..x, Complex.cos (k * (x - t)) * (q t : ℂ) * r_S t‖ ≤
      M₀ ^ 2 * Real.exp M₀ / ‖k‖ ^ 2 * Real.exp (|k.im| * x) :=
    (norm_integral_cos_mul_pot_le hM₀
      (div_nonneg (mul_nonneg hM₀_nn (Real.exp_pos M₀).le) (sq_nonneg ‖k‖)) k
      (fun t ht ↦ (norm_sturmSin_sub_sin_div_le_of_bound hq hM₀ hk ht).trans_eq (by ring))
      hx).trans_eq (by ring)
  calc ‖-((2 * k)⁻¹ * ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - 2 * t)) * (q t : ℂ)) +
          ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - t)) * (q t : ℂ) * r_S t‖
      ≤ ‖-((2 * k)⁻¹ * ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - 2 * t)) * (q t : ℂ))‖ +
          ‖∫ t in (0 : ℝ)..x, Complex.cos (k * (x - t)) * (q t : ℂ) * r_S t‖ :=
        norm_add_le _ _
    _ = ‖(2 * k)⁻¹ * ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - 2 * t)) * (q t : ℂ)‖ +
          ‖∫ t in (0 : ℝ)..x, Complex.cos (k * (x - t)) * (q t : ℂ) * r_S t‖ := by rw [norm_neg]
    _ ≤ (2 * M₀ + M₁) / 4 / ‖k‖ ^ 2 * Real.exp (|k.im| * x) +
          M₀ ^ 2 * Real.exp M₀ / ‖k‖ ^ 2 * Real.exp (|k.im| * x) := add_le_add hb1 hb2
    _ = ((2 * M₀ + M₁) / 4 + M₀ ^ 2 * Real.exp M₀) / ‖k‖ ^ 2 * Real.exp (|k.im| * x) := by ring

private lemma contDiffOn_one_data {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1)) :
    ContinuousOn q (Icc 0 1) ∧ ContinuousOn (derivWithin q (Icc 0 1)) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt q (derivWithin q (Icc 0 1) t) (Icc 0 1) t := by
  have h1 := (contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).1 hq
  exact ⟨hq.continuousOn, h1.2, fun t ht ↦ (h1.1 t ht).hasDerivWithinAt⟩

/-- Exact `C^1([0, 1])` remainder asymptotic expansion for `ODE.sturmCos` up to
`O(exp (|k.im| * x) / ‖k‖ ^ 3)` with explicit `derivWithin q (Icc 0 1)` integral term. -/
theorem norm_sturmCos_sub_rem_le {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1)) :
    ∃ K ≥ 0, ∀ k : ℂ, 1 ≤ ‖k‖ → ∀ x ∈ Icc (0 : ℝ) 1,
      ‖sturmCos q x (k ^ 2) - Complex.cos (k * x) -
          (Complex.sin (k * x) / k) * (sturmHalfInt q x : ℂ) -
          (Complex.cos (k * x) / k ^ 2) * (sturmSecondCoeff q x : ℂ) +
          (1 / (4 * k ^ 2)) *
            ∫ t in (0 : ℝ)..x,
              Complex.cos (k * (x - 2 * t)) * ((derivWithin q (Icc 0 1) t : ℝ) : ℂ)‖ ≤
        K / ‖k‖ ^ 3 * Real.exp (|k.im| * x) := by
  obtain ⟨hc, hc', hd⟩ := contDiffOn_one_data hq
  exact norm_sturmCos_sub_rem_le_of_hasDerivWithinAt hc hc' hd

/-- First-order `C^1([0, 1])` asymptotic expansion for `ODE.sturmCos` up to
`O(exp (|k.im| * x) / ‖k‖ ^ 2)`. -/
theorem norm_sturmCos_sub_le {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1)) :
    ∃ K ≥ 0, ∀ k : ℂ, 1 ≤ ‖k‖ → ∀ x ∈ Icc (0 : ℝ) 1,
      ‖sturmCos q x (k ^ 2) - Complex.cos (k * x) -
          (Complex.sin (k * x) / k) * (sturmHalfInt q x : ℂ)‖ ≤
        K / ‖k‖ ^ 2 * Real.exp (|k.im| * x) := by
  obtain ⟨hc, hc', hd⟩ := contDiffOn_one_data hq
  exact norm_sturmCos_sub_le_of_hasDerivWithinAt hc hc' hd

/-- Second-order `C^1([0, 1])` asymptotic expansion for `ODE.sturmSin` up to
`O(exp (|k.im| * x) / ‖k‖ ^ 3)`. -/
theorem norm_sturmSin_sub_le {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1)) :
    ∃ K ≥ 0, ∀ k : ℂ, 1 ≤ ‖k‖ → ∀ x ∈ Icc (0 : ℝ) 1,
      ‖sturmSin q x (k ^ 2) - Complex.sin (k * x) / k +
          (Complex.cos (k * x) / k ^ 2) * (sturmHalfInt q x : ℂ)‖ ≤
        K / ‖k‖ ^ 3 * Real.exp (|k.im| * x) := by
  obtain ⟨hc, hc', hd⟩ := contDiffOn_one_data hq
  exact norm_sturmSin_sub_le_of_hasDerivWithinAt hc hc' hd

/-- First-order `C^1([0, 1])` asymptotic expansion for `ODE.sturmCosDeriv` up to
`O(exp (|k.im| * x) / ‖k‖)`. -/
theorem norm_sturmCosDeriv_sub_le {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1)) :
    ∃ K ≥ 0, ∀ k : ℂ, 1 ≤ ‖k‖ → ∀ x ∈ Icc (0 : ℝ) 1,
      ‖sturmCosDeriv q x (k ^ 2) + k * Complex.sin (k * x) -
          Complex.cos (k * x) * (sturmHalfInt q x : ℂ)‖ ≤
        K / ‖k‖ * Real.exp (|k.im| * x) := by
  obtain ⟨hc, hc', hd⟩ := contDiffOn_one_data hq
  exact norm_sturmCosDeriv_sub_le_of_hasDerivWithinAt hc hc' hd

/-- First-order `C^1([0, 1])` asymptotic expansion for `ODE.sturmSinDeriv` up to
`O(exp (|k.im| * x) / ‖k‖ ^ 2)`. -/
theorem norm_sturmSinDeriv_sub_le {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1)) :
    ∃ K ≥ 0, ∀ k : ℂ, 1 ≤ ‖k‖ → ∀ x ∈ Icc (0 : ℝ) 1,
      ‖sturmSinDeriv q x (k ^ 2) - Complex.cos (k * x) -
          (Complex.sin (k * x) / k) * (sturmHalfInt q x : ℂ)‖ ≤
        K / ‖k‖ ^ 2 * Real.exp (|k.im| * x) := by
  obtain ⟨hc, hc', hd⟩ := contDiffOn_one_data hq
  exact norm_sturmSinDeriv_sub_le_of_hasDerivWithinAt hc hc' hd

/-- Leading-order `O(exp (|k.im| * x) / ‖k‖)` asymptotic bound for `ODE.sturmSinDeriv`
under `C^1([0, 1])` regularity. -/
theorem norm_sturmSinDeriv_sub_cos_le {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1)) :
    ∃ K ≥ 0, ∀ k : ℂ, 1 ≤ ‖k‖ → ∀ x ∈ Icc (0 : ℝ) 1,
      ‖sturmSinDeriv q x (k ^ 2) - Complex.cos (k * x)‖ ≤ K / ‖k‖ * Real.exp (|k.im| * x) := by
  obtain ⟨K₁, hK₁, hbd⟩ := norm_sturmSinDeriv_sub_le hq
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_bound_on_Icc hq.continuousOn
  refine ⟨K₁ + M₀ / 2, by positivity, fun k hk x hx ↦ ?_⟩
  have hk_pos : 0 < ‖k‖ := lt_of_lt_of_le zero_lt_one hk
  have h2 : ‖(Complex.sin (k * x) / k) * (sturmHalfInt q x : ℂ)‖ ≤
      (M₀ / 2) / ‖k‖ * Real.exp (|k.im| * x) := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
    calc ‖Complex.sin (k * x)‖ / ‖k‖ * |sturmHalfInt q x|
        ≤ Real.exp (|k.im| * x) / ‖k‖ * (M₀ / 2) :=
          mul_le_mul (div_le_div_of_nonneg_right (norm_sin_mul_real_le k hx.1) hk_pos.le)
            (abs_sturmHalfInt_le hM₀ hx) (abs_nonneg _) (by positivity)
      _ = (M₀ / 2) / ‖k‖ * Real.exp (|k.im| * x) := by ring
  have hK₁_le : K₁ / ‖k‖ ^ 2 ≤ K₁ / ‖k‖ :=
    div_le_div_of_nonneg_left hK₁ hk_pos (le_self_pow₀ hk (by norm_num))
  calc ‖sturmSinDeriv q x (k ^ 2) - Complex.cos (k * x)‖
      = ‖(sturmSinDeriv q x (k ^ 2) - Complex.cos (k * x) -
            (Complex.sin (k * x) / k) * (sturmHalfInt q x : ℂ)) +
            (Complex.sin (k * x) / k) * (sturmHalfInt q x : ℂ)‖ := by ring_nf
    _ ≤ K₁ / ‖k‖ ^ 2 * Real.exp (|k.im| * x) + (M₀ / 2) / ‖k‖ * Real.exp (|k.im| * x) :=
        (norm_add_le _ _).trans (add_le_add (hbd k hk x hx) h2)
    _ ≤ K₁ / ‖k‖ * Real.exp (|k.im| * x) + (M₀ / 2) / ‖k‖ * Real.exp (|k.im| * x) := by gcongr
    _ = (K₁ + M₀ / 2) / ‖k‖ * Real.exp (|k.im| * x) := by ring

/-- High-frequency `C^2([0, 1])` asymptotic expansion for `ODE.sturmCos` up to
`O(exp (|k.im| * x) / ‖k‖ ^ 3)` without integral remainder. -/
theorem norm_sturmCos_sub_c2_le {q : ℝ → ℝ} (hq : ContDiffOn ℝ 2 q (Icc 0 1)) :
    ∃ K ≥ 0, ∀ k : ℂ, 1 ≤ ‖k‖ → ∀ x ∈ Icc (0 : ℝ) 1,
      ‖sturmCos q x (k ^ 2) - Complex.cos (k * x) -
          (Complex.sin (k * x) / k) * (sturmHalfInt q x : ℂ) -
          (Complex.cos (k * x) / k ^ 2) * (sturmSecondCoeff q x : ℂ)‖ ≤
        K / ‖k‖ ^ 3 * Real.exp (|k.im| * x) := by
  obtain ⟨K₁, hK₁, hrem⟩ := norm_sturmCos_sub_rem_le (hq.of_le (by norm_num))
  obtain ⟨hc1, hc2, hd2⟩ :=
    contDiffOn_one_data (hq.derivWithin uniqueDiffOn_Icc_zero_one (by norm_num))
  obtain ⟨M₁, M₂, hM₁_nn, hM₂_nn, hM₁, hM₂⟩ := exists_c1_bounds_on_Icc hc1 hc2
  refine ⟨K₁ + (2 * M₁ + M₂) / 8, by positivity, fun k hk x hx ↦ ?_⟩
  have hk0 : k ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le zero_lt_one hk)
  have hibp := norm_half_inv_sq_mul_cos_two_le (continuousOn_ofReal_comp hc2)
    (fun t ht ↦ (hd2 t ht).ofReal_comp)
    (fun t ht ↦ by simpa only [Complex.norm_real, Real.norm_eq_abs] using hM₁ t ht)
    (fun t ht ↦ by simpa only [Complex.norm_real, Real.norm_eq_abs] using hM₂ t ht) hk0 hx
  have hibp' : ‖(1 / (4 * k ^ 2)) * ∫ t in (0 : ℝ)..x,
        Complex.cos (k * (x - 2 * t)) * ((derivWithin q (Icc 0 1) t : ℝ) : ℂ)‖ ≤
      (2 * M₁ + M₂) / 8 / ‖k‖ ^ 3 * Real.exp (|k.im| * x) := by
    rw [show (1 / (4 * k ^ 2)) * ∫ t in (0 : ℝ)..x,
          Complex.cos (k * (x - 2 * t)) * ((derivWithin q (Icc 0 1) t : ℝ) : ℂ) =
        (2 : ℂ)⁻¹ * ((2 * k ^ 2)⁻¹ * ∫ t in (0 : ℝ)..x,
          Complex.cos (k * (x - 2 * t)) * ((derivWithin q (Icc 0 1) t : ℝ) : ℂ)) by ring,
      norm_mul, norm_inv, Complex.norm_ofNat]
    calc (2 : ℝ)⁻¹ * ‖(2 * k ^ 2)⁻¹ * ∫ t in (0 : ℝ)..x,
            Complex.cos (k * (x - 2 * t)) * ((derivWithin q (Icc 0 1) t : ℝ) : ℂ)‖
        ≤ (2 : ℝ)⁻¹ * ((2 * M₁ + M₂) / 4 / ‖k‖ ^ 3 * Real.exp (|k.im| * x)) := by gcongr
      _ = (2 * M₁ + M₂) / 8 / ‖k‖ ^ 3 * Real.exp (|k.im| * x) := by ring
  calc ‖sturmCos q x (k ^ 2) - Complex.cos (k * x) -
          (Complex.sin (k * x) / k) * (sturmHalfInt q x : ℂ) -
          (Complex.cos (k * x) / k ^ 2) * (sturmSecondCoeff q x : ℂ)‖
      = ‖(sturmCos q x (k ^ 2) - Complex.cos (k * x) -
            (Complex.sin (k * x) / k) * (sturmHalfInt q x : ℂ) -
            (Complex.cos (k * x) / k ^ 2) * (sturmSecondCoeff q x : ℂ) +
            (1 / (4 * k ^ 2)) * ∫ t in (0 : ℝ)..x,
              Complex.cos (k * (x - 2 * t)) * ((derivWithin q (Icc 0 1) t : ℝ) : ℂ)) -
            (1 / (4 * k ^ 2)) * ∫ t in (0 : ℝ)..x,
              Complex.cos (k * (x - 2 * t)) * ((derivWithin q (Icc 0 1) t : ℝ) : ℂ)‖ := by ring_nf
    _ ≤ K₁ / ‖k‖ ^ 3 * Real.exp (|k.im| * x) +
          (2 * M₁ + M₂) / 8 / ‖k‖ ^ 3 * Real.exp (|k.im| * x) :=
        (norm_sub_le _ _).trans (add_le_add (hrem k hk x hx) hibp')
    _ = (K₁ + (2 * M₁ + M₂) / 8) / ‖k‖ ^ 3 * Real.exp (|k.im| * x) := by ring

end Asymptotics

/-! ### Lacunary $C^1$ Sharpness Counterexample and Concrete Smooth Witness -/

section Witnesses

/-- Derivative series of the lacunary $C^1([0, 1])$ sharpness potential:
`∑' m : ℕ, ((m + 1 : ℝ) ^ 2)⁻¹ * Real.cos (2 ^ (m + 1) * Real.pi * s)`. -/
noncomputable def lacunaryC1PotDeriv (s : ℝ) : ℝ :=
  ∑' m : ℕ, ((m + 1 : ℝ) ^ 2)⁻¹ * Real.cos (2 ^ (m + 1) * Real.pi * s)

/-- Unfolded series definition of `ODE.lacunaryC1PotDeriv`. -/
theorem lacunaryC1PotDeriv_def (s : ℝ) :
    lacunaryC1PotDeriv s =
      ∑' m : ℕ, ((m + 1 : ℝ) ^ 2)⁻¹ * Real.cos (2 ^ (m + 1) * Real.pi * s) := by rfl

/-- Lacunary $C^1([0, 1])$ sharpness potential `t ↦ ∫ s in 0..t, lacunaryC1PotDeriv s`. -/
noncomputable def lacunaryC1Pot (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, lacunaryC1PotDeriv s

/-- Unfolded integral definition of `ODE.lacunaryC1Pot`. -/
theorem lacunaryC1Pot_def (t : ℝ) :
    lacunaryC1Pot t = ∫ s in (0 : ℝ)..t, lacunaryC1PotDeriv s := by rfl

/-- At `t = 0`, `ODE.lacunaryC1Pot` equals `0`. -/
@[simp]
theorem lacunaryC1Pot_zero : lacunaryC1Pot 0 = 0 := by
  simp [lacunaryC1Pot_def]

private lemma summable_inv_nat_add_one_sq : Summable fun m : ℕ ↦ ((m + 1 : ℝ) ^ 2)⁻¹ := by
  exact_mod_cast (summable_nat_add_iff 1).2 ((Real.summable_nat_pow_inv (p := 2)).2 (by norm_num))

private lemma norm_lacunaryTerm_le (m : ℕ) (s : ℝ) :
    ‖((m + 1 : ℝ) ^ 2)⁻¹ * Real.cos (2 ^ (m + 1) * Real.pi * s)‖ ≤ ((m + 1 : ℝ) ^ 2)⁻¹ := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.2 (sq_nonneg _))]
  exact mul_le_of_le_one_right (inv_nonneg.2 (sq_nonneg _)) (Real.abs_cos_le_one _)

/-- Global continuity of `ODE.lacunaryC1PotDeriv` via the Weierstrass M-test. -/
theorem continuous_lacunaryC1PotDeriv : Continuous lacunaryC1PotDeriv := by
  rw [show lacunaryC1PotDeriv = fun s : ℝ ↦
      ∑' m : ℕ, ((m + 1 : ℝ) ^ 2)⁻¹ * Real.cos (2 ^ (m + 1) * Real.pi * s) from
    funext lacunaryC1PotDeriv_def]
  exact continuous_tsum (fun m ↦ by fun_prop) summable_inv_nat_add_one_sq norm_lacunaryTerm_le

/-- Global derivative of `ODE.lacunaryC1Pot` equals `ODE.lacunaryC1PotDeriv`. -/
theorem hasDerivAt_lacunaryC1Pot (t : ℝ) :
    HasDerivAt lacunaryC1Pot (lacunaryC1PotDeriv t) t := by
  have hc := continuous_lacunaryC1PotDeriv
  rw [show lacunaryC1Pot = fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, lacunaryC1PotDeriv s from
    funext lacunaryC1Pot_def]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- `ODE.lacunaryC1Pot` belongs to `C^1([0, 1])`. -/
theorem contDiffOn_lacunaryC1Pot : ContDiffOn ℝ 1 lacunaryC1Pot (Icc 0 1) := by
  have h1 : ContDiff ℝ 1 lacunaryC1Pot := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_lacunaryC1Pot t).differentiableAt, ?_⟩
    rw [show deriv lacunaryC1Pot = lacunaryC1PotDeriv from
      funext fun t ↦ (hasDerivAt_lacunaryC1Pot t).deriv]
    exact continuous_lacunaryC1PotDeriv
  exact h1.contDiffOn

private lemma integral_cos_mul_cos_dyadic {n m : ℕ} :
    ∫ t in (0 : ℝ)..1, Real.cos (2 ^ (n + 1) * Real.pi * t) *
        Real.cos (2 ^ (m + 1) * Real.pi * t) =
      if m = n then (1 / 2 : ℝ) else 0 := by
  have hsplit : (fun t : ℝ ↦ Real.cos (2 ^ (n + 1) * Real.pi * t) *
        Real.cos (2 ^ (m + 1) * Real.pi * t)) =
      fun t ↦ (1 / 2 : ℝ) * Real.cos (((2 ^ (n + 1) : ℝ) + 2 ^ (m + 1)) * Real.pi * t) +
        (1 / 2 : ℝ) * Real.cos (((2 ^ (n + 1) : ℝ) - 2 ^ (m + 1)) * Real.pi * t) :=
    funext fun t ↦ by
    have h1 := Real.cos_add (2 ^ (n + 1) * Real.pi * t) (2 ^ (m + 1) * Real.pi * t)
    have h2 := Real.cos_sub (2 ^ (n + 1) * Real.pi * t) (2 ^ (m + 1) * Real.pi * t)
    rw [show 2 ^ (n + 1) * Real.pi * t + 2 ^ (m + 1) * Real.pi * t =
        ((2 ^ (n + 1) : ℝ) + 2 ^ (m + 1)) * Real.pi * t by ring] at h1
    rw [show 2 ^ (n + 1) * Real.pi * t - 2 ^ (m + 1) * Real.pi * t =
        ((2 ^ (n + 1) : ℝ) - 2 ^ (m + 1)) * Real.pi * t by ring] at h2
    linarith
  have hcos_int : ∀ (k : ℤ), k ≠ 0 →
      ∫ t in (0 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * t) = 0 := fun k hk ↦ by
    have hne : (k : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hk) Real.pi_ne_zero
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Real.sin ((k : ℝ) * Real.pi * s) / ((k : ℝ) * Real.pi))
          (Real.cos ((k : ℝ) * Real.pi * t)) t := fun t _ ↦
      (((hasDerivAt_id t).const_mul ((k : ℝ) * Real.pi)).sin.div_const
        ((k : ℝ) * Real.pi)).congr_deriv (by simp [hne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp [Real.sin_int_mul_pi]
  have hterm1 : ∫ t in (0 : ℝ)..1,
      (1 / 2 : ℝ) * Real.cos (((2 ^ (n + 1) : ℝ) + 2 ^ (m + 1)) * Real.pi * t) = 0 := by
    rw [intervalIntegral.integral_const_mul,
      show (fun t : ℝ ↦ Real.cos (((2 ^ (n + 1) : ℝ) + 2 ^ (m + 1)) * Real.pi * t)) =
        fun t ↦ Real.cos ((((2 ^ (n + 1) + 2 ^ (m + 1) : ℕ) : ℤ) : ℝ) * Real.pi * t) from
        funext fun t ↦ by push_cast; ring, hcos_int _ (by positivity), mul_zero]
  rw [hsplit, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1), hterm1, zero_add]
  by_cases hmn : m = n
  · subst hmn; simp [sub_self]
  · have hne : (2 ^ (n + 1) : ℤ) - (2 ^ (m + 1) : ℤ) ≠ 0 := fun hsub ↦
      hmn (Nat.succ.inj (Nat.pow_right_injective (by norm_num : 1 < 2)
        (by exact_mod_cast (sub_eq_zero.1 hsub).symm)))
    rw [intervalIntegral.integral_const_mul,
      show (fun t : ℝ ↦ Real.cos (((2 ^ (n + 1) : ℝ) - 2 ^ (m + 1)) * Real.pi * t)) =
        fun t ↦ Real.cos ((((2 ^ (n + 1) : ℤ) - (2 ^ (m + 1) : ℤ) : ℤ) : ℝ) * Real.pi * t) from
        funext fun t ↦ by push_cast; ring,
      hcos_int _ hne, mul_zero, ite_eq_right_iff.2 fun h ↦ absurd h hmn]

/-- Exact orthogonality evaluation of `ODE.lacunaryC1PotDeriv` against
`Real.cos (2 ^ n * Real.pi * (1 - 2 * t))` for `1 ≤ n`. -/
theorem integral_cos_mul_lacunaryC1PotDeriv {n : ℕ} (hn : 1 ≤ n) :
    ∫ t in (0 : ℝ)..1, Real.cos ((2 ^ n : ℝ) * Real.pi * (1 - 2 * t)) * lacunaryC1PotDeriv t =
      1 / (2 * (n + 1 : ℝ) ^ 2) := by
  have hcos_shift : ∀ t : ℝ,
      Real.cos ((2 ^ n : ℝ) * Real.pi * (1 - 2 * t)) = Real.cos (2 ^ (n + 1) * Real.pi * t) := by
    intro t
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hn
    rw [show (2 ^ n : ℝ) * Real.pi * (1 - 2 * t) =
        -(2 ^ (n + 1) * Real.pi * t) + ((2 ^ d : ℕ) : ℝ) * (2 * Real.pi) by
          rw [hd]; push_cast; rw [pow_succ, pow_succ]; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_neg]
  have hcongr : (fun t : ℝ ↦
      Real.cos ((2 ^ n : ℝ) * Real.pi * (1 - 2 * t)) * lacunaryC1PotDeriv t) =
      fun t ↦ ∑' m : ℕ, Real.cos (2 ^ (n + 1) * Real.pi * t) *
        (((m + 1 : ℝ) ^ 2)⁻¹ * Real.cos (2 ^ (m + 1) * Real.pi * t)) := funext fun t ↦ by
    rw [hcos_shift t, lacunaryC1PotDeriv_def, ← tsum_mul_left]
  rw [hcongr, intervalIntegral.integral_of_le zero_le_one]
  let μ := MeasureTheory.volume.restrict (Ioc (0 : ℝ) 1)
  let G : ℕ → ℝ → ℝ := fun m t ↦ Real.cos (2 ^ (n + 1) * Real.pi * t) *
    (((m + 1 : ℝ) ^ 2)⁻¹ * Real.cos (2 ^ (m + 1) * Real.pi * t))
  have hG_int : ∀ m : ℕ, MeasureTheory.Integrable (G m) μ := fun m ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      ((by fun_prop : Continuous (G m)).intervalIntegrable 0 1)
  have hG_bd : ∀ m : ℕ, ∫ t, ‖G m t‖ ∂μ ≤ ((m + 1 : ℝ) ^ 2)⁻¹ := fun m ↦ by
    have hpt : ∀ t : ℝ, ‖G m t‖ ≤ ((m + 1 : ℝ) ^ 2)⁻¹ := fun t ↦ by
      rw [norm_mul, Real.norm_eq_abs]
      simpa using mul_le_mul (Real.abs_cos_le_one _) (norm_lacunaryTerm_le m t)
        (norm_nonneg _) zero_le_one
    have hc_int : MeasureTheory.Integrable (fun _ : ℝ ↦ ((m + 1 : ℝ) ^ 2)⁻¹) μ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (continuous_const.intervalIntegrable 0 1)
    exact (MeasureTheory.integral_mono (hG_int m).norm hc_int hpt).trans_eq (by
      simp [μ, MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.Measure.real])
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hG_int
    (Summable.of_nonneg_of_le (fun _ ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
      hG_bd summable_inv_nat_add_one_sq)
  change ∫ t, (∑' m : ℕ, G m t) ∂μ = 1 / (2 * (n + 1 : ℝ) ^ 2)
  rw [← hswap]
  have hterm : ∀ m : ℕ, ∫ t, G m t ∂μ = if m = n then 1 / (2 * (n + 1 : ℝ) ^ 2) else 0 := fun m ↦ by
    rw [(intervalIntegral.integral_of_le zero_le_one).symm,
      show G m = fun t ↦ ((m + 1 : ℝ) ^ 2)⁻¹ *
          (Real.cos (2 ^ (n + 1) * Real.pi * t) * Real.cos (2 ^ (m + 1) * Real.pi * t)) from
        funext fun t ↦ by simp only [G]; ring,
      intervalIntegral.integral_const_mul, integral_cos_mul_cos_dyadic]
    split_ifs with hmn
    · subst hmn; rw [one_div, one_div, mul_inv]; ring
    · rw [mul_zero]
  simp_rw [hterm]
  exact tsum_ite_eq n (fun _ ↦ 1 / (2 * (n + 1 : ℝ) ^ 2))

private lemma pow_three_le_eight_mul_two_pow (m : ℕ) : (m : ℝ) ^ 3 ≤ 8 * (2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    by_cases hm : m < 4
    · interval_cases m <;> norm_num
    · have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast not_lt.1 hm
      have h4m : 4 * (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      have h4m2 : 4 * (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by nlinarith
      have h1 : ((m + 1 : ℕ) : ℝ) ^ 3 ≤ 2 * (m : ℝ) ^ 3 := by push_cast; linarith
      calc ((m + 1 : ℕ) : ℝ) ^ 3 ≤ 2 * (m : ℝ) ^ 3 := h1
        _ ≤ 2 * (8 * (2 : ℝ) ^ m) := by gcongr
        _ = 8 * (2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring

private lemma two_pow_mul_pi_ge_one {n : ℕ} (hn : 1 ≤ n) : 1 ≤ (2 ^ n : ℝ) * Real.pi := by
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have h2n : (2 : ℝ) ≤ 2 ^ n :=
    (by norm_num : (2 : ℝ) = 2 ^ 1).trans_le (pow_le_pow_right₀ (by norm_num) hn)
  exact hpi.trans (mul_le_mul_of_nonneg_right h2n Real.pi_pos.le)

/-- Refutation of the `C^2` `O(‖k‖ ^ (-3))` asymptotic bound for `ODE.lacunaryC1Pot` along
`k = 2 ^ n * Real.pi` (`1 ≤ n`), proving sharpness of the `C^1` remainder in
`ODE.norm_sturmCos_sub_rem_le`. -/
theorem not_norm_sturmCos_sub_c2_le_lacunaryC1Pot :
    ¬ ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n →
      ‖sturmCos lacunaryC1Pot 1 (((2 ^ n : ℝ) * Real.pi : ℂ) ^ 2) -
          Complex.cos (((2 ^ n : ℝ) * Real.pi : ℂ) * (1 : ℝ)) -
          (Complex.sin (((2 ^ n : ℝ) * Real.pi : ℂ) * (1 : ℝ)) /
            ((2 ^ n : ℝ) * Real.pi : ℂ)) * (sturmHalfInt lacunaryC1Pot 1 : ℂ) -
          (Complex.cos (((2 ^ n : ℝ) * Real.pi : ℂ) * (1 : ℝ)) /
            ((2 ^ n : ℝ) * Real.pi : ℂ) ^ 2) * (sturmSecondCoeff lacunaryC1Pot 1 : ℂ)‖ ≤
        K / ‖((2 ^ n : ℝ) * Real.pi : ℂ)‖ ^ 3 * Real.exp 0 := by
  rintro ⟨K, hK⟩
  obtain ⟨K₁, hK₁, hrem⟩ := norm_sturmCos_sub_rem_le contDiffOn_lacunaryC1Pot
  have hbd : ∀ n : ℕ, 1 ≤ n → ((n + 1 : ℝ) * Real.pi) ≤ 128 * (K₁ + K) := fun n hn ↦ by
    let r : ℝ := (2 ^ n : ℝ) * Real.pi
    let k : ℂ := (r : ℂ)
    have hr_ge : 1 ≤ r := two_pow_mul_pi_ge_one hn
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge
    have hk_norm : ‖k‖ = r := by
      simp [k, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
    have hk_cast : ((2 ^ n : ℝ) * Real.pi : ℂ) = k := by
      simp only [k, r, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    have hrem_n := hrem k (hk_norm ▸ hr_ge) 1 ⟨zero_le_one, le_rfl⟩
    have hK_n := hK n hn
    simp only [Complex.ofReal_im, abs_zero, Real.exp_zero, mul_one, Complex.ofReal_one, k] at hrem_n
    rw [hk_cast, Complex.ofReal_one, hk_norm, Real.exp_zero, mul_one] at hK_n
    have hint_eval :
        (∫ t in (0 : ℝ)..1, Complex.cos (k * (1 - 2 * t)) *
          ((derivWithin lacunaryC1Pot (Icc 0 1) t : ℝ) : ℂ)) =
          ((1 / (2 * (n + 1 : ℝ) ^ 2) : ℝ) : ℂ) := by
      have hcongr : ∫ t in (0 : ℝ)..1, Complex.cos (k * (1 - 2 * t)) *
            ((derivWithin lacunaryC1Pot (Icc 0 1) t : ℝ) : ℂ) =
          ∫ t in (0 : ℝ)..1, ((Real.cos (r * (1 - 2 * t)) * lacunaryC1PotDeriv t : ℝ) : ℂ) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le zero_le_one] at ht
        rw [(hasDerivAt_lacunaryC1Pot t).hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc_zero_one t ht),
          show Complex.cos (k * (1 - 2 * (t : ℂ))) = (Real.cos (r * (1 - 2 * t)) : ℂ) from by
            rw [show k * (1 - 2 * (t : ℂ)) = ((r * (1 - 2 * t) : ℝ) : ℂ) from by
              simp only [k]; push_cast; ring, Complex.ofReal_cos]]
        push_cast; ring
      rw [hcongr, intervalIntegral.integral_ofReal, integral_cos_mul_lacunaryC1PotDeriv hn]
    let A : ℂ := sturmCos lacunaryC1Pot 1 (k ^ 2) - Complex.cos k -
      (Complex.sin k / k) * (sturmHalfInt lacunaryC1Pot 1 : ℂ) -
      (Complex.cos k / k ^ 2) * (sturmSecondCoeff lacunaryC1Pot 1 : ℂ)
    let B : ℂ := (1 / (4 * k ^ 2)) * ∫ t in (0 : ℝ)..1, Complex.cos (k * (1 - 2 * t)) *
      ((derivWithin lacunaryC1Pot (Icc 0 1) t : ℝ) : ℂ)
    have hA_le : ‖A‖ ≤ K / r ^ 3 := by simpa only [A, k, mul_one] using hK_n
    have hAB_le : ‖A + B‖ ≤ K₁ / r ^ 3 := by
      simpa only [A, B, k, hk_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
        using hrem_n
    have hB_norm : ‖B‖ = 1 / (8 * r ^ 2 * (n + 1 : ℝ) ^ 2) := by
      have hB_eq : B = ((1 / (8 * r ^ 2 * (n + 1 : ℝ) ^ 2) : ℝ) : ℂ) := by
        simp only [B, hint_eval, k]; push_cast; field_simp [hr_pos.ne']; norm_num
      rw [hB_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hB_le : 1 / (8 * r ^ 2 * (n + 1 : ℝ) ^ 2) ≤ (K₁ + K) / r ^ 3 := by
      rw [← hB_norm]
      calc ‖B‖ = ‖(A + B) - A‖ := by congr 1; ring
        _ ≤ ‖A + B‖ + ‖A‖ := norm_sub_le _ _
        _ ≤ K₁ / r ^ 3 + K / r ^ 3 := add_le_add hAB_le hA_le
        _ = (K₁ + K) / r ^ 3 := by ring
    have h1 : r ≤ 8 * (K₁ + K) * (n + 1 : ℝ) ^ 2 := by
      have hr3_pos : 0 < r ^ 3 := pow_pos hr_pos 3
      have hden_pos : 0 < 8 * (n + 1 : ℝ) ^ 2 := by positivity
      calc r = (1 / (8 * r ^ 2 * (n + 1 : ℝ) ^ 2) * r ^ 3) * (8 * (n + 1 : ℝ) ^ 2) := by
            field_simp [hr_pos.ne', hden_pos.ne']
        _ ≤ (((K₁ + K) / r ^ 3) * r ^ 3) * (8 * (n + 1 : ℝ) ^ 2) := by gcongr
        _ = 8 * (K₁ + K) * (n + 1 : ℝ) ^ 2 := by field_simp [hr_pos.ne']
    have hpow' : ((n + 1 : ℝ) ^ 3) / 16 ≤ (2 : ℝ) ^ n := by
      have hcast := pow_three_le_eight_mul_two_pow (n + 1)
      push_cast at hcast; rw [pow_succ 2 n] at hcast; linarith
    have hr_low : ((n + 1 : ℝ) ^ 3 / 16) * Real.pi ≤ r :=
      mul_le_mul_of_nonneg_right hpow' Real.pi_pos.le
    have hsq_pos : 0 < (n + 1 : ℝ) ^ 2 := by positivity
    calc (n + 1 : ℝ) * Real.pi
        = 16 * (((n + 1 : ℝ) ^ 3 / 16) * Real.pi) / (n + 1 : ℝ) ^ 2 := by
            field_simp [hsq_pos.ne']
      _ ≤ 16 * r / (n + 1 : ℝ) ^ 2 := by gcongr
      _ ≤ 16 * (8 * (K₁ + K) * (n + 1 : ℝ) ^ 2) / (n + 1 : ℝ) ^ 2 := by gcongr
      _ = 128 * (K₁ + K) := by field_simp [hsq_pos.ne']; ring
  obtain ⟨N, hN⟩ := exists_nat_gt (128 * (K₁ + K) / Real.pi)
  have hlarge := hbd (max N 1) (le_max_right N 1)
  have hN1 : (N : ℝ) < (max N 1 : ℕ) + 1 := by
    have : (N : ℝ) ≤ (max N 1 : ℕ) := by exact_mod_cast le_max_left N 1
    linarith
  have hgt : 128 * (K₁ + K) < ((max N 1 : ℕ) + 1 : ℝ) * Real.pi :=
    (by field_simp [Real.pi_ne_zero] : 128 * (K₁ + K) =
      (128 * (K₁ + K) / Real.pi) * Real.pi).trans_lt
      (mul_lt_mul_of_pos_right (hN.trans hN1) Real.pi_pos)
  linarith

/-- Consequently, `ODE.lacunaryC1Pot` is not `C^2` on `[0, 1]`. -/
theorem not_contDiffOn_two_lacunaryC1Pot : ¬ ContDiffOn ℝ 2 lacunaryC1Pot (Icc 0 1) := by
  intro h2
  obtain ⟨K, _, hbd⟩ := norm_sturmCos_sub_c2_le h2
  apply not_norm_sturmCos_sub_c2_le_lacunaryC1Pot
  refine ⟨K, fun n hn ↦ ?_⟩
  let r : ℝ := (2 ^ n : ℝ) * Real.pi
  let k : ℂ := (r : ℂ)
  have hr_ge : 1 ≤ r := two_pow_mul_pi_ge_one hn
  have hk_norm : ‖k‖ = r := by
    simp [k, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le zero_lt_one hr_ge)]
  have h1 := hbd k (hk_norm ▸ hr_ge) 1 ⟨zero_le_one, le_rfl⟩
  have him : Real.exp (|k.im| * 1) = Real.exp 0 := by simp [k]
  have hk_cast : ((2 ^ n : ℝ) * Real.pi : ℂ) = k := by
    simp only [k, r, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [him, ← hk_cast] at h1
  exact h1

/-- Exact evaluation of `ODE.sturmHalfInt` for the smooth zero-mean witness
`q t = Real.cos (Real.pi * t)`. -/
theorem sturmHalfInt_cos_pi (x : ℝ) :
    sturmHalfInt (fun t ↦ Real.cos (Real.pi * t)) x = Real.sin (Real.pi * x) / (2 * Real.pi) := by
  rw [sturmHalfInt_def]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi * s) / Real.pi) (Real.cos (Real.pi * t)) t :=
    fun t _ ↦ (((hasDerivAt_id t).const_mul Real.pi).sin.div_const Real.pi).congr_deriv
      (by simp [Real.pi_ne_zero])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 x)]
  simp only [mul_zero, Real.sin_zero, zero_div, sub_zero]
  ring

/-- At `x = 1`, the smooth potential `t ↦ Real.cos (Real.pi * t)` has zero half-integral
`ODE.sturmHalfInt`. -/
theorem sturmHalfInt_cos_pi_one :
    sturmHalfInt (fun t ↦ Real.cos (Real.pi * t)) 1 = 0 := by
  rw [sturmHalfInt_cos_pi, mul_one, Real.sin_pi, zero_div]

end Witnesses

end ODE
