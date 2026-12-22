module

public import Mathlib.Analysis.MellinInversion
public import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Compactly Supported Hann Smoothing Kernel and Mellin Inversion

This module defines the Hann smoothing density $\phi_h(u) = (1 - \cos(2\pi u / h)) / h$ on
$[0, h]$, its Laplace/Mellin kernel $M_h(s) = \int_0^h \phi_h(u) e^{-su}\,du$, and its primitive
weight $W_h(y)$, together with:

- rapid decay bounds `norm_hannKernel_le_one` and `norm_hannKernel_div_le_of_im_gt`;
- the vertical-line representation `smoothed_vonMangoldt_eq_integral` of
  $\sum_{n \le x} \Lambda(n) W_h(n / x)$ on $\mathrm{Re}\,s = 2$;
- elementary Fubini + Mellin inversion identities `mellinInv_kernel_one` and
  `mellinInv_kernel_pole` for simple poles $\alpha$ with $\mathrm{Re}\,\alpha < 2$;
- the positive-tail lower bound `re_tsum_digamma_tail_ge` for the digamma series terms.
-/

open Real Complex Set MeasureTheory Filter Finset
open scoped Topology
open ArithmeticFunction hiding log id

namespace Nat.ExplicitPrimeAbundancy

/-! ### Hann Smoothing Density, Weight, and Kernel -/

@[expose] public section

/-- Compactly supported Hann probability density on $[0, h]$:
$\phi_h(u) = \frac{1}{h}(1 - \cos(2\pi u / h))$. -/
noncomputable def hannDensity (h u : ℝ) : ℝ :=
  (1 - Real.cos (2 * Real.pi * u / h)) / h

/-- Laplace/Mellin kernel of the Hann density:
$M_h(s) = \int_0^h \phi_h(u) e^{-su}\,du$. -/
noncomputable def hannKernel (h : ℝ) (s : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..h, (hannDensity h u : ℂ) * Complex.exp (-s * (u : ℂ))

end

/-- Primitive Hann weight $W_h(y)$ on $(0, \infty)$: $1$ on $(0, e^{-h}]$, smooth transition on
$(e^{-h}, 1)$, and $0$ on $[1, \infty)$. -/
public noncomputable def hannWeight (h y : ℝ) : ℝ :=
  if y ≤ 0 then 0
  else if y ≤ Real.exp (-h) then 1
  else if y < 1 then (-Real.log y) / h - Real.sin (-2 * Real.pi * Real.log y / h) / (2 * Real.pi)
  else 0

/-- The Hann probability density vanishes at the left endpoint $u = 0$. -/
@[simp] public theorem hannDensity_zero (h : ℝ) : hannDensity h 0 = 0 := by
  unfold hannDensity; simp

/-- The primitive Hann weight vanishes on nonpositive arguments. -/
@[simp] public theorem hannWeight_of_nonpos {h y : ℝ} (hy : y ≤ 0) : hannWeight h y = 0 := by
  unfold hannWeight; simp [hy]

private lemma hannDensity_nonneg {h : ℝ} (hh : 0 < h) (u : ℝ) : 0 ≤ hannDensity h u := by
  unfold hannDensity
  exact div_nonneg (by linarith [Real.cos_le_one (2 * Real.pi * u / h)]) hh.le

private lemma continuous_hannDensity (h : ℝ) : Continuous (hannDensity h) := by
  unfold hannDensity; fun_prop

private lemma integral_hannDensity {h : ℝ} (hh : 0 < h) :
    ∫ u in (0 : ℝ)..h, hannDensity h u = 1 := by
  have hF : ∀ u ∈ Set.uIcc (0 : ℝ) h,
      HasDerivAt (fun t : ℝ ↦ t / h - Real.sin (2 * Real.pi * t / h) / (2 * Real.pi))
        (hannDensity h u) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ ↦ t / h) (1 / h) u := (hasDerivAt_id u).div_const h
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t / h) (2 * Real.pi / h) u := by
      simpa using ((hasDerivAt_id u).const_mul (2 * Real.pi)).div_const h
    have h3 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * t / h) / (2 * Real.pi))
        (Real.cos (2 * Real.pi * u / h) * (2 * Real.pi / h) / (2 * Real.pi)) u :=
      (h2.sin).div_const (2 * Real.pi)
    convert h1.sub h3 using 1
    unfold hannDensity
    field_simp [hh.ne', Real.pi_ne_zero]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((continuous_hannDensity h).intervalIntegrable 0 h)]
  have h2pi : 2 * Real.pi * h / h = 2 * Real.pi := by field_simp [hh.ne']
  simp [h2pi, Real.sin_two_pi, hh.ne']

private lemma integral_mul_hannDensity {h : ℝ} (hh : 0 < h) :
    ∫ u in (0 : ℝ)..h, u * hannDensity h u = h / 2 := by
  have hsymm : ∀ u : ℝ, hannDensity h (h - u) = hannDensity h u := by
    intro u
    unfold hannDensity
    have harg : 2 * Real.pi * (h - u) / h = 2 * Real.pi - 2 * Real.pi * u / h := by
      field_simp [hh.ne']
    rw [harg, Real.cos_two_pi_sub]
  have hcomp := intervalIntegral.integral_comp_sub_left (f := fun u ↦ u * hannDensity h u) h
    (a := (0 : ℝ)) (b := h)
  simp only [sub_self, sub_zero] at hcomp
  have hadd : (∫ u in (0 : ℝ)..h, u * hannDensity h u) +
      (∫ u in (0 : ℝ)..h, (h - u) * hannDensity h (h - u)) =
      ∫ u in (0 : ℝ)..h, h * hannDensity h u := by
    rw [← intervalIntegral.integral_add
      (f := fun u ↦ u * hannDensity h u)
      (g := fun u ↦ (h - u) * hannDensity h (h - u))
      ((continuous_id.mul (continuous_hannDensity h)).intervalIntegrable 0 h)
      (((continuous_const.sub continuous_id).mul
        ((continuous_hannDensity h).comp (continuous_const.sub continuous_id))).intervalIntegrable
        0 h)]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [hsymm u]; ring
  rw [hcomp, intervalIntegral.integral_const_mul, integral_hannDensity hh, mul_one] at hadd
  linarith

public theorem re_hannKernel_one_ge {h : ℝ} (hh : 0 < h) :
    1 - h / 2 ≤ (hannKernel h 1).re := by
  unfold hannKernel
  have hcast : (∫ u in (0 : ℝ)..h,
      (hannDensity h u : ℂ) * Complex.exp (-(1 : ℂ) * (u : ℂ))) =
      Complex.ofReal (∫ u in (0 : ℝ)..h, hannDensity h u * Real.exp (-u)) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp [Complex.ofReal_exp]
  rw [hcast, Complex.ofReal_re]
  have hle : ∫ u in (0 : ℝ)..h, hannDensity h u * (1 - u) ≤
      ∫ u in (0 : ℝ)..h, hannDensity h u * Real.exp (-u) := by
    refine intervalIntegral.integral_mono_on hh.le
      (((continuous_hannDensity h).mul (continuous_const.sub continuous_id)).intervalIntegrable 0 h)
      (((continuous_hannDensity h).mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable
        0 h)
      fun u _ ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (-u)]) (hannDensity_nonneg hh u)
  have heval : ∫ u in (0 : ℝ)..h, hannDensity h u * (1 - u) = 1 - h / 2 := by
    have hsplit : (fun u ↦ hannDensity h u * (1 - u)) =
        fun u ↦ hannDensity h u - u * hannDensity h u := by ext u; ring
    rw [hsplit, intervalIntegral.integral_sub
      (f := fun u ↦ hannDensity h u)
      (g := fun u ↦ u * hannDensity h u)
      ((continuous_hannDensity h).intervalIntegrable 0 h)
      ((continuous_id.mul (continuous_hannDensity h)).intervalIntegrable 0 h),
      integral_hannDensity hh, integral_mul_hannDensity hh]
  linarith

public section

/-- For $\mathrm{Re}\,s \ge 0$, $\|M_h(s)\| \le 1$. -/
theorem norm_hannKernel_le_one {h : ℝ} (hh : 0 < h) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖hannKernel h s‖ ≤ 1 := by
  unfold hannKernel
  calc ‖∫ u in (0 : ℝ)..h, (hannDensity h u : ℂ) * Complex.exp (-s * (u : ℂ))‖
      ≤ ∫ u in (0 : ℝ)..h, ‖(hannDensity h u : ℂ) * Complex.exp (-s * (u : ℂ))‖ :=
        intervalIntegral.norm_integral_le_integral_norm hh.le
    _ ≤ ∫ u in (0 : ℝ)..h, hannDensity h u := by
        refine intervalIntegral.integral_mono_on hh.le
          (((Complex.continuous_ofReal.comp (continuous_hannDensity h)).mul
            (by fun_prop)).norm.intervalIntegrable 0 h)
          ((continuous_hannDensity h).intervalIntegrable 0 h) fun u hu ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hannDensity_nonneg hh u),
          Complex.norm_exp]
        have hre : (-s * (u : ℂ)).re ≤ 0 := by
          simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
          nlinarith [hu.1]
        exact mul_le_of_le_one_right (hannDensity_nonneg hh u) (Real.exp_le_one_iff.mpr hre)
    _ = 1 := integral_hannDensity hh

end

private lemma hannKernel_eq_closed {h : ℝ} (hh : 0 < h) {s : ℂ} (hs0 : s ≠ 0)
    (hsw : s ^ 2 + ((2 * Real.pi / h : ℝ) : ℂ) ^ 2 ≠ 0) :
    hannKernel h s =
      ((1 - Complex.exp (-s * (h : ℂ))) / ((h : ℂ) * s)) *
        (((2 * Real.pi / h : ℝ) : ℂ) ^ 2 / (s ^ 2 + ((2 * Real.pi / h : ℝ) : ℂ) ^ 2)) := by
  set w : ℝ := 2 * Real.pi / h
  set wc : ℂ := (w : ℂ)
  have hhw : w * h = 2 * Real.pi := by dsimp [w]; field_simp [hh.ne']
  have hcos_h : Complex.cos (wc * (h : ℂ)) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, hhw, Real.cos_two_pi, Complex.ofReal_one]
  have hsin_h : Complex.sin (wc * (h : ℂ)) = 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, hhw, Real.sin_two_pi, Complex.ofReal_zero]
  have hint1 : ∫ u in (0 : ℝ)..h, Complex.exp (-s * (u : ℂ)) =
      (1 - Complex.exp (-s * (h : ℂ))) / s := by
    have hF : ∀ u ∈ Set.uIcc (0 : ℝ) h,
        HasDerivAt (fun t : ℝ ↦ -Complex.exp (-s * (t : ℂ)) / s)
          (Complex.exp (-s * (u : ℂ))) u := by
      intro u _
      have hd : HasDerivAt (fun t : ℝ ↦ -s * (t : ℂ)) (-s) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-s)
      convert ((hd.cexp).neg).div_const s using 1
      field_simp [hs0]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-s * (t : ℂ))).intervalIntegrable 0 h)]
    simp; ring
  have hint2 : ∫ u in (0 : ℝ)..h, Complex.cos (wc * (u : ℂ)) * Complex.exp (-s * (u : ℂ)) =
      s * (1 - Complex.exp (-s * (h : ℂ))) / (s ^ 2 + wc ^ 2) := by
    have hF : ∀ u ∈ Set.uIcc (0 : ℝ) h,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
          (-s * Complex.cos (wc * (t : ℂ)) + wc * Complex.sin (wc * (t : ℂ))) /
            (s ^ 2 + wc ^ 2))
          (Complex.cos (wc * (u : ℂ)) * Complex.exp (-s * (u : ℂ))) u := by
      intro u _
      have hd1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)))
          (Complex.exp (-s * (u : ℂ)) * (-s)) u := by
        have := (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-s)
        simpa [mul_comm] using this.cexp
      have hcos_d : HasDerivAt (fun t : ℝ ↦ Complex.cos (wc * (t : ℂ)))
          (-Complex.sin (wc * (u : ℂ)) * wc) u := by
        have hr : HasDerivAt (fun t : ℝ ↦ Real.cos (w * t)) (-Real.sin (w * u) * w) u :=
          (by simpa using (hasDerivAt_id u).const_mul w :
            HasDerivAt (fun t : ℝ ↦ w * t) w u).cos
        simpa only [wc, Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_neg,
          Complex.ofReal_sin] using hr.ofReal_comp
      have hsin_d : HasDerivAt (fun t : ℝ ↦ Complex.sin (wc * (t : ℂ)))
          (Complex.cos (wc * (u : ℂ)) * wc) u := by
        have hr : HasDerivAt (fun t : ℝ ↦ Real.sin (w * t)) (Real.cos (w * u) * w) u :=
          (by simpa using (hasDerivAt_id u).const_mul w :
            HasDerivAt (fun t : ℝ ↦ w * t) w u).sin
        simpa only [wc, Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_sin] using
          hr.ofReal_comp
      have hd2 : HasDerivAt
          (fun t : ℝ ↦ -s * Complex.cos (wc * (t : ℂ)) + wc * Complex.sin (wc * (t : ℂ)))
          (-s * (-Complex.sin (wc * (u : ℂ)) * wc) +
            wc * (Complex.cos (wc * (u : ℂ)) * wc)) u :=
        (hcos_d.const_mul (-s)).add (hsin_d.const_mul wc)
      convert (hd1.mul hd2).div_const (s ^ 2 + wc ^ 2) using 1
      field_simp [hsw]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous fun t : ℝ ↦
        Complex.cos (wc * (t : ℂ)) * Complex.exp (-s * (t : ℂ))).intervalIntegrable 0 h)]
    simp [hcos_h, hsin_h]
    ring
  unfold hannKernel hannDensity
  have hrew : (fun u : ℝ ↦ (((1 - Real.cos (2 * Real.pi * u / h)) / h : ℝ) : ℂ) *
        Complex.exp (-s * (u : ℂ))) =
      fun u : ℝ ↦ ((h : ℂ)⁻¹) *
        (Complex.exp (-s * (u : ℂ)) -
          Complex.cos (wc * (u : ℂ)) * Complex.exp (-s * (u : ℂ))) := by
    ext u
    have harg : (2 * Real.pi * u / h : ℝ) = w * u := by dsimp [w]; ring
    rw [harg]
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cos,
      Complex.ofReal_mul, wc]
    ring
  rw [hrew, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-s * (t : ℂ))).intervalIntegrable 0 h)
      ((by fun_prop : Continuous fun t : ℝ ↦
        Complex.cos (wc * (t : ℂ)) * Complex.exp (-s * (t : ℂ))).intervalIntegrable 0 h),
    hint1, hint2]
  have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  field_simp [hh_ne, hs0, hsw]
  ring

public section

/-- Rapid decay bound for $\|M_h(s)\| / \|s\|$ in the strip $0 \le \mathrm{Re}\,s \le 1$ when
$|\mathrm{Im}\,s|^2 > (2\pi / h)^2 + 1$. -/
theorem norm_hannKernel_div_le_of_im_gt {h : ℝ} (hh : 0 < h) {s : ℂ}
    (hs0 : 0 ≤ s.re) (hs1 : s.re ≤ 1)
    (him : (2 * Real.pi / h) ^ 2 + 1 < s.im ^ 2) :
    ‖hannKernel h s‖ / ‖s‖ ≤
      ((2 * Real.pi / h) ^ 3 / Real.pi) /
        (s.im ^ 2 * (s.im ^ 2 - (2 * Real.pi / h) ^ 2 - 1)) := by
  set w : ℝ := 2 * Real.pi / h
  have hw_pos : 0 < w := by dsimp [w]; positivity
  have him_pos : 0 < s.im ^ 2 := by nlinarith [sq_nonneg w]
  have hden_pos : 0 < s.im ^ 2 - w ^ 2 - 1 := by linarith
  have hs_ne : s ≠ 0 := by
    intro h0; rw [h0] at him_pos; simp at him_pos
  have hre_sq : (s ^ 2 + (w : ℂ) ^ 2).re = s.re ^ 2 - s.im ^ 2 + w ^ 2 := by
    simp [sq, mul_re]
  have hre_neg : (s ^ 2 + (w : ℂ) ^ 2).re ≤ -(s.im ^ 2 - w ^ 2 - 1) := by
    rw [hre_sq]; nlinarith
  have hsw_norm : s.im ^ 2 - w ^ 2 - 1 ≤ ‖s ^ 2 + (w : ℂ) ^ 2‖ := by
    calc s.im ^ 2 - w ^ 2 - 1 ≤ |(s ^ 2 + (w : ℂ) ^ 2).re| := by
          rw [abs_of_neg (by linarith)]; linarith
      _ ≤ ‖s ^ 2 + (w : ℂ) ^ 2‖ := Complex.abs_re_le_norm _
  have hsw_ne : s ^ 2 + (w : ℂ) ^ 2 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hsw_norm; linarith
  rw [hannKernel_eq_closed hh hs_ne hsw_ne]
  have h1m : ‖1 - Complex.exp (-s * (h : ℂ))‖ ≤ 2 := by
    calc ‖1 - Complex.exp (-s * (h : ℂ))‖
        ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-s * (h : ℂ))‖ :=
          norm_sub_le _ _
      _ ≤ 1 + 1 := by
          rw [norm_one, Complex.norm_exp]
          have hre : (-s * (h : ℂ)).re ≤ 0 := by
            simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
            nlinarith
          linarith [Real.exp_le_one_iff.mpr hre]
      _ = 2 := by norm_num
  have hsn : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have hsn_sq : s.im ^ 2 ≤ ‖s‖ ^ 2 := by
    nlinarith [sq_abs s.im, abs_nonneg s.im]
  have hsn_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
  rw [norm_mul, norm_div, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
  have hnum_eq : 2 / h * w ^ 2 = w ^ 3 / Real.pi := by
    dsimp [w]; field_simp [hh.ne', Real.pi_ne_zero]
  calc (‖1 - Complex.exp (-s * (h : ℂ))‖ / (h * ‖s‖)) *
        (w ^ 2 / ‖s ^ 2 + (w : ℂ) ^ 2‖) / ‖s‖
      = ‖1 - Complex.exp (-s * (h : ℂ))‖ * w ^ 2 /
          (h * ‖s‖ ^ 2 * ‖s ^ 2 + (w : ℂ) ^ 2‖) := by
        field_simp [hh.ne', hsn_pos.ne', (norm_pos_iff.mpr hsw_ne).ne']
    _ ≤ (2 * w ^ 2) / (h * s.im ^ 2 * (s.im ^ 2 - w ^ 2 - 1)) := by
        refine div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_right h1m (sq_nonneg w))
          (by positivity) ?_
        have h1 : h * s.im ^ 2 ≤ h * ‖s‖ ^ 2 := mul_le_mul_of_nonneg_left hsn_sq hh.le
        exact mul_le_mul h1 hsw_norm hden_pos.le (by positivity)
    _ = (w ^ 3 / Real.pi) / (s.im ^ 2 * (s.im ^ 2 - w ^ 2 - 1)) := by
        rw [← hnum_eq]; field_simp [hh.ne', him_pos.ne', hden_pos.ne']

end

public theorem exists_bound_hannKernel_div_two {h : ℝ} (hh : 0 < h) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖hannKernel h ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I)‖ ≤
        C / (1 + t ^ 2) ^ 2 := by
  set w : ℝ := 2 * Real.pi / h
  set R : ℝ := 2 * (w + 3)
  set C1 : ℝ := (1 + R ^ 2) ^ 2
  set C2 : ℝ := 16 * w ^ 2 / h + 1
  refine ⟨max C1 C2, by positivity, fun t ↦ ?_⟩
  set s : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hs_re : s.re = 2 := by simp [s]
  have hs_norm_ge2 : 2 ≤ ‖s‖ := by
    have := Complex.abs_re_le_norm s; rw [hs_re] at this; norm_num at this; exact this
  have hs_ne : s ≠ 0 := by intro h0; rw [h0, norm_zero] at hs_norm_ge2; linarith
  by_cases ht : |t| ≤ R
  · have hnorm1 : ‖hannKernel h s / s‖ ≤ 1 := by
      rw [norm_div]
      exact (div_le_one (by linarith)).mpr ((norm_hannKernel_le_one hh (by linarith)).trans
        (by linarith))
    have ht_sq : 1 + t ^ 2 ≤ 1 + R ^ 2 := by
      have : t ^ 2 ≤ R ^ 2 := by
        nlinarith [sq_abs t, abs_nonneg t]
      linarith
    have hC1 : (1 + t ^ 2) ^ 2 ≤ C1 := by
      dsimp [C1]; exact pow_le_pow_left₀ (by positivity) ht_sq 2
    calc ‖hannKernel h s / s‖ ≤ 1 := hnorm1
      _ ≤ C1 / (1 + t ^ 2) ^ 2 := (one_le_div (by positivity)).mpr hC1
      _ ≤ max C1 C2 / (1 + t ^ 2) ^ 2 :=
        div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at ht
    have hw_pos : 0 < w := by dsimp [w]; positivity
    have ht_sq_gt : 4 * (w + 3) ^ 2 < t ^ 2 := by
      have hR_pos : 0 < R := by dsimp [R]; positivity
      have h1 : R ^ 2 < |t| ^ 2 := by nlinarith
      rw [sq_abs] at h1
      dsimp [R] at h1
      nlinarith
    have hsw_lb : t ^ 2 / 2 ≤ ‖s ^ 2 + (w : ℂ) ^ 2‖ := by
      have hre : (s ^ 2 + (w : ℂ) ^ 2).re = 4 - t ^ 2 + w ^ 2 := by
        simp [s, sq, mul_re]; ring
      have hre_neg : (s ^ 2 + (w : ℂ) ^ 2).re ≤ -(t ^ 2 / 2) := by
        rw [hre]; nlinarith
      calc t ^ 2 / 2 ≤ |(s ^ 2 + (w : ℂ) ^ 2).re| := by
            rw [abs_of_neg (by nlinarith)]; linarith
        _ ≤ ‖s ^ 2 + (w : ℂ) ^ 2‖ := Complex.abs_re_le_norm _
    have hsw_ne : s ^ 2 + (w : ℂ) ^ 2 ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hsw_lb; nlinarith
    have h1m : ‖1 - Complex.exp (-s * (h : ℂ))‖ ≤ 2 := by
      calc ‖1 - Complex.exp (-s * (h : ℂ))‖
          ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-s * (h : ℂ))‖ :=
            norm_sub_le _ _
        _ ≤ 2 := by
            rw [norm_one, Complex.norm_exp]
            have hre : (-s * (h : ℂ)).re ≤ 0 := by
              simp [s, mul_re]; linarith
            linarith [Real.exp_le_one_iff.mpr hre]
    have hsn_sq : 1 + t ^ 2 ≤ ‖s‖ ^ 2 := by
      have hnsq : ‖s‖ ^ 2 = 4 + t ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq]; simp [s, Complex.normSq_apply]; ring
      linarith
    have ht2_ge : (1 + t ^ 2) / 2 ≤ t ^ 2 := by nlinarith
    rw [hannKernel_eq_closed hh hs_ne hsw_ne, norm_div, norm_mul, norm_div, norm_div, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hh.le, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hw_pos.le]
    have hsn_pos : 0 < ‖s‖ := by linarith
    have hden_ge : h * (1 + t ^ 2) * ((1 + t ^ 2) / 4) ≤
        h * ‖s‖ ^ 2 * ‖s ^ 2 + (w : ℂ) ^ 2‖ := by
      have h1 : h * (1 + t ^ 2) ≤ h * ‖s‖ ^ 2 := mul_le_mul_of_nonneg_left hsn_sq hh.le
      have h2 : (1 + t ^ 2) / 4 ≤ ‖s ^ 2 + (w : ℂ) ^ 2‖ := by linarith
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    calc (‖1 - Complex.exp (-s * (h : ℂ))‖ / (h * ‖s‖)) *
          (w ^ 2 / ‖s ^ 2 + (w : ℂ) ^ 2‖) / ‖s‖
        = ‖1 - Complex.exp (-s * (h : ℂ))‖ * w ^ 2 /
            (h * ‖s‖ ^ 2 * ‖s ^ 2 + (w : ℂ) ^ 2‖) := by
          field_simp [hh.ne', hsn_pos.ne', (norm_pos_iff.mpr hsw_ne).ne']
      _ ≤ (2 * w ^ 2) / (h * (1 + t ^ 2) * ((1 + t ^ 2) / 4)) := by
          refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h1m (sq_nonneg w))
            (by positivity) hden_ge
      _ = (8 * w ^ 2 / h) / (1 + t ^ 2) ^ 2 := by
          field_simp [hh.ne', (by positivity : (0 : ℝ) < 1 + t ^ 2).ne']; ring
      _ ≤ C2 / (1 + t ^ 2) ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          dsimp [C2]
          have hw2 : 0 ≤ w ^ 2 / h := by positivity
          linarith [show 8 * w ^ 2 / h = 8 * (w ^ 2 / h) by ring,
            show 16 * w ^ 2 / h = 16 * (w ^ 2 / h) by ring]
      _ ≤ max C1 C2 / (1 + t ^ 2) ^ 2 :=
          div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ### Mellin Transform and Inversion of `hannWeight` -/

private lemma hannWeight_nonneg {h : ℝ} (hh : 0 < h) (y : ℝ) : 0 ≤ hannWeight h y := by
  unfold hannWeight
  split_ifs with h1 h2 h3
  · exact le_refl 0
  · exact zero_le_one
  · have hy0 : 0 < y := not_le.mp h1
    have ht_pos : 0 < -Real.log y := by
      have : Real.log y < 0 := Real.log_neg hy0 h3
      linarith
    have hsin : Real.sin (2 * Real.pi * (-Real.log y) / h) ≤ 2 * Real.pi * (-Real.log y) / h :=
      Real.sin_le (by positivity)
    have harg : -2 * Real.pi * Real.log y / h = 2 * Real.pi * (-Real.log y) / h := by ring
    rw [harg]
    have hdiv : Real.sin (2 * Real.pi * (-Real.log y) / h) / (2 * Real.pi) ≤
        (-Real.log y) / h := by
      rw [div_le_iff₀ (by positivity)]
      calc Real.sin (2 * Real.pi * (-Real.log y) / h) ≤ 2 * Real.pi * (-Real.log y) / h := hsin
        _ = (-Real.log y) / h * (2 * Real.pi) := by ring
    linarith
  · exact le_refl 0

public theorem hannWeight_le_one {h : ℝ} (hh : 0 < h) (y : ℝ) : hannWeight h y ≤ 1 := by
  unfold hannWeight
  split_ifs with h1 h2 h3
  · exact zero_le_one
  · exact le_refl 1
  · have hle : -Real.log y < h := by
      have hgt : Real.exp (-h) < y := not_le.mp h2
      have := Real.log_lt_log (Real.exp_pos _) hgt
      rw [Real.log_exp] at this; linarith
    set u : ℝ := h - (-Real.log y)
    have hu_pos : 0 < u := by dsimp [u]; linarith
    have harg : -2 * Real.pi * Real.log y / h = 2 * Real.pi - 2 * Real.pi * u / h := by
      dsimp [u]; field_simp [hh.ne']; ring
    rw [harg, Real.sin_two_pi_sub]
    have hsin : Real.sin (2 * Real.pi * u / h) ≤ 2 * Real.pi * u / h :=
      Real.sin_le (by positivity)
    have hdiv : Real.sin (2 * Real.pi * u / h) / (2 * Real.pi) ≤ u / h := by
      rw [div_le_iff₀ (by positivity)]
      calc Real.sin (2 * Real.pi * u / h) ≤ 2 * Real.pi * u / h := hsin
        _ = u / h * (2 * Real.pi) := by ring
    have hsum : (-Real.log y) / h + u / h = 1 := by
      dsimp [u]; field_simp [hh.ne']; ring
    have hrew : -Real.log y / h - -Real.sin (2 * Real.pi * u / h) / (2 * Real.pi) =
        (-Real.log y) / h + Real.sin (2 * Real.pi * u / h) / (2 * Real.pi) := by ring
    linarith
  · exact zero_le_one

private lemma hannWeight_eq_zero_of_one_le {h y : ℝ} (hh : 0 < h) (hy : 1 ≤ y) :
    hannWeight h y = 0 := by
  unfold hannWeight
  have h1 : ¬ y ≤ 0 := by linarith
  have h2 : ¬ y ≤ Real.exp (-h) := by
    have : Real.exp (-h) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have h3 : ¬ y < 1 := not_lt.mpr hy
  simp [h1, h2, h3]

private lemma hannWeight_eq_one_of_le_exp {h y : ℝ} (hy0 : 0 < y) (hy : y ≤ Real.exp (-h)) :
    hannWeight h y = 1 := by
  unfold hannWeight
  simp [not_le.mpr hy0, hy]

private lemma hannWeight_exp_neg {h : ℝ} (_hh : 0 < h) (u : ℝ) :
    hannWeight h (Real.exp (-u)) =
      if h ≤ u then 1
      else if 0 < u then u / h - Real.sin (2 * Real.pi * u / h) / (2 * Real.pi)
      else 0 := by
  unfold hannWeight
  have hpos : ¬ Real.exp (-u) ≤ 0 := not_le.mpr (Real.exp_pos _)
  simp only [hpos, ↓reduceIte, Real.exp_le_exp, neg_le_neg_iff, Real.exp_lt_one_iff,
    Left.neg_neg_iff, Real.log_exp]
  split_ifs with h1 h2
  · rfl
  · rw [show (-2 * Real.pi * -u / h : ℝ) = 2 * Real.pi * u / h by ring, neg_neg]
  · rfl

private lemma continuousAt_hannWeight {h : ℝ} (hh : 0 < h) {y : ℝ} (hy : 0 < y) :
    ContinuousAt (hannWeight h) y := by
  set g : ℝ → ℝ := fun u ↦ hannWeight h (Real.exp (-u))
  have hg_cont : Continuous g := by
    have hg_eq : g = fun u ↦
        if u ≤ 0 then 0
        else if u ≤ h then u / h - Real.sin (2 * Real.pi * u / h) / (2 * Real.pi)
        else 1 := by
      ext u
      dsimp [g]
      rw [hannWeight_exp_neg hh u]
      by_cases hu0 : u ≤ 0
      · have hnot1 : ¬ h ≤ u := by linarith
        have hnot2 : ¬ 0 < u := not_lt.mpr hu0
        simp [hu0, hnot1, hnot2]
      · have hu_pos : 0 < u := not_le.mp hu0
        by_cases huh : u < h
        · have hnot1 : ¬ h ≤ u := not_le.mpr huh
          simp [hu0, hu_pos, hnot1, huh.le]
        · have hge : h ≤ u := not_lt.mp huh
          by_cases heq : u = h
          · subst heq
            have h2pi : 2 * Real.pi * u / u = 2 * Real.pi := by field_simp [hh.ne']
            simp [hu0, h2pi, Real.sin_two_pi, hh.ne']
          · have hgt : ¬ u ≤ h := fun hle ↦ heq (le_antisymm hle hge)
            simp [hu0, hge, hgt]
    rw [hg_eq]
    have h1 : Continuous (fun u : ℝ ↦
        if u ≤ h then u / h - Real.sin (2 * Real.pi * u / h) / (2 * Real.pi) else 1) := by
      refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const ?_
      intro u hu; rw [hu]
      have h2pi : 2 * Real.pi * h / h = 2 * Real.pi := by field_simp [hh.ne']
      simp [h2pi, Real.sin_two_pi, hh.ne']
    refine Continuous.if_le continuous_const h1 continuous_id continuous_const ?_
    intro u hu; rw [hu]
    simp [hh.le]
  have hcomp : ContinuousAt (fun z : ℝ ↦ g (-Real.log z)) y :=
    (hg_cont.continuousAt).comp ((Real.continuousAt_log hy.ne').neg)
  refine hcomp.congr ?_
  filter_upwards [eventually_gt_nhds hy] with z hz
  simp [g, Real.exp_log hz]

private lemma mellin_eq_integral_cexp (f : ℝ → ℂ) (s : ℂ) :
    mellin f s = ∫ u : ℝ, Complex.exp (-s * (u : ℂ)) * f (Real.exp (-u)) := by
  rw [mellin_eq_fourier, Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_exp, ← mul_assoc]
  congr 1
  rw [← Complex.exp_add]
  congr 1
  simp only [RCLike.inner_apply, conj_trivial]
  have h1 : -2 * Real.pi * (s.im / (2 * Real.pi) * u) = -(s.im * u) := by
    field_simp [Real.pi_ne_zero]
  rw [h1]
  apply Complex.ext <;> simp [mul_re, mul_im]

private lemma mellin_hannWeight {h : ℝ} (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    mellin (fun y ↦ (hannWeight h y : ℂ)) s = hannKernel h s / s := by
  rw [mellin_eq_integral_cexp]
  have hs_ne : s ≠ 0 := by intro h0; rw [h0] at hs; simp at hs
  set F : ℝ → ℂ := fun u ↦
    Complex.exp (-s * (u : ℂ)) * (hannWeight h (Real.exp (-u)) : ℂ)
  have hF_zero : ∀ u ≤ 0, F u = 0 := by
    intro u hu
    dsimp [F]
    rw [hannWeight_exp_neg hh u]
    have h1 : ¬ h ≤ u := by linarith
    have h2 : ¬ 0 < u := not_lt.mpr hu
    simp [h1, h2]
  have hF_Ioi : ∫ u : ℝ, F u = ∫ u in Ioi (0 : ℝ), F u := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    by_cases hu : 0 < u
    · exact (Set.indicator_of_mem (show u ∈ Set.Ioi (0 : ℝ) from hu) F).symm
    · rw [Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) from hu), hF_zero u (not_lt.mp hu)]
  have hF_int_Ioc : IntegrableOn F (Ioc 0 h) := by
    have hcont : ContinuousOn F (Icc 0 h) := by
      refine ContinuousOn.mul (by fun_prop) ?_
      intro u _
      have hcomp : ContinuousAt (fun t : ℝ ↦ hannWeight h (Real.exp (-t))) u :=
        (continuousAt_hannWeight hh (Real.exp_pos (-u))).comp
          (f := fun t : ℝ ↦ Real.exp (-t))
          ((Real.continuous_exp.comp continuous_neg).continuousAt)
      exact (Complex.continuous_ofReal.continuousAt.comp hcomp).continuousWithinAt
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hF_eq_Ioi_h : Set.EqOn F (fun u ↦ Complex.exp (-s * (u : ℂ))) (Ioi h) := by
    intro u hu
    dsimp [F]
    have hhu : h ≤ u := (Set.mem_Ioi.mp hu).le
    simp [hannWeight_exp_neg hh u, hhu]
  have hF_int_Ioi_h : IntegrableOn F (Ioi h) :=
    (integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa using hs) h).congr_fun hF_eq_Ioi_h.symm
      measurableSet_Ioi
  have hsplit : Ioi (0 : ℝ) = Ioc 0 h ∪ Ioi h := (Set.Ioc_union_Ioi_eq_Ioi hh.le).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) h) (Ioi h) := Set.Ioc_disjoint_Ioi_same
  rw [hF_Ioi, hsplit, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hF_int_Ioc
    hF_int_Ioi_h]
  have hint_tail : ∫ u in Ioi h, F u = Complex.exp (-s * (h : ℂ)) / s := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hF_eq_Ioi_h,
      integral_exp_mul_complex_Ioi (a := -s) (by simpa using hs) h]
    ring
  have hint_head : ∫ u in Ioc 0 h, F u =
      hannKernel h s / s - Complex.exp (-s * (h : ℂ)) / s := by
    rw [← intervalIntegral.integral_of_le hh.le]
    set g : ℝ → ℂ := fun u ↦
      ((u / h - Real.sin (2 * Real.pi * u / h) / (2 * Real.pi) : ℝ) : ℂ)
    have hcongr : ∫ u in (0 : ℝ)..h, F u =
        ∫ u in (0 : ℝ)..h, g u * Complex.exp (-s * (u : ℂ)) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
      have hu' : 0 < u ∧ u ≤ h := by
        simpa [Set.uIoc_of_le hh.le] using hu
      dsimp [F, g]
      rw [hannWeight_exp_neg hh u]
      by_cases huh : u = h
      · subst huh
        have h2pi : 2 * Real.pi * u / u = 2 * Real.pi := by field_simp [hh.ne']
        simp [h2pi, Real.sin_two_pi, hh.ne']
      · have hnot : ¬ h ≤ u := fun hle ↦ huh (le_antisymm hu'.2 hle)
        simp [hnot, hu'.1, mul_comm]
    rw [hcongr]
    set v : ℝ → ℂ := fun u ↦ -Complex.exp (-s * (u : ℂ)) / s
    have hdg : ∀ u ∈ Set.Ioo (min (0 : ℝ) h) (max (0 : ℝ) h),
        HasDerivAt g (hannDensity h u : ℂ) u := by
      intro u _
      have h1 : HasDerivAt (fun t : ℝ ↦ t / h - Real.sin (2 * Real.pi * t / h) / (2 * Real.pi))
          (hannDensity h u) u := by
        have ha : HasDerivAt (fun t : ℝ ↦ t / h) (1 / h) u := (hasDerivAt_id u).div_const h
        have hb : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t / h) (2 * Real.pi / h) u := by
          simpa using ((hasDerivAt_id u).const_mul (2 * Real.pi)).div_const h
        have hc : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * t / h) / (2 * Real.pi))
            (Real.cos (2 * Real.pi * u / h) * (2 * Real.pi / h) / (2 * Real.pi)) u :=
          (hb.sin).div_const (2 * Real.pi)
        convert ha.sub hc using 1
        unfold hannDensity; field_simp [hh.ne', Real.pi_ne_zero]
      exact h1.ofReal_comp
    have hdv : ∀ u ∈ Set.Ioo (min (0 : ℝ) h) (max (0 : ℝ) h),
        HasDerivAt v (Complex.exp (-s * (u : ℂ))) u := by
      intro u _
      have hd : HasDerivAt (fun t : ℝ ↦ -s * (t : ℂ)) (-s) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-s)
      convert ((hd.cexp).neg).div_const s using 1
      field_simp [hs_ne]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (by fun_prop : Continuous g).continuousOn (by fun_prop : Continuous v).continuousOn
      hdg hdv
      ((Complex.continuous_ofReal.comp (continuous_hannDensity h)).intervalIntegrable 0 h)
      ((by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-s * (t : ℂ))).intervalIntegrable 0 h)
    rw [hibp]
    have h2pi : 2 * Real.pi * h / h = 2 * Real.pi := by field_simp [hh.ne']
    have hg0 : g 0 = 0 := by simp [g]
    have hgh : g h = 1 := by simp [g, hh.ne']
    rw [hg0, hgh, zero_mul, one_mul, sub_zero]
    have hsub : (∫ u in (0 : ℝ)..h, (hannDensity h u : ℂ) * v u) = -(hannKernel h s / s) := by
      unfold hannKernel
      have hrew : (fun u : ℝ ↦ (hannDensity h u : ℂ) * v u) =
          fun u : ℝ ↦ -(s⁻¹) * ((hannDensity h u : ℂ) * Complex.exp (-s * (u : ℂ))) := by
        ext u; dsimp [v]; ring
      rw [hrew, intervalIntegral.integral_const_mul]
      ring
    rw [hsub]
    dsimp [v]
    ring
  rw [hint_head, hint_tail]
  ring

private lemma mellinConvergent_hannWeight {h : ℝ} (hh : 0 < h) :
    MellinConvergent (fun y ↦ (hannWeight h y : ℂ)) (2 : ℂ) := by
  rw [MellinConvergent]
  have hzero : ∀ y ∈ Ioi (1 : ℝ),
      (y : ℂ) ^ ((2 : ℂ) - 1) • (hannWeight h y : ℂ) = 0 := by
    intro y hy
    rw [hannWeight_eq_zero_of_one_le hh (le_of_lt (Set.mem_Ioi.mp hy))]
    simp
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit, MeasureTheory.integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hbound : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc 0 1) :=
      integrableOn_const (by simp)
    refine hbound.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun y hy ↦ ?_) measurableSet_Ioc
      have h1 : ContinuousAt (fun z : ℝ ↦ (z : ℂ) ^ ((2 : ℂ) - 1)) y :=
        Complex.continuousAt_ofReal_cpow_const y ((2 : ℂ) - 1) (Or.inr hy.1.ne')
      have h2 : ContinuousAt (fun z : ℝ ↦ (hannWeight h z : ℂ)) y :=
        Complex.continuous_ofReal.continuousAt.comp (continuousAt_hannWeight hh hy.1)
      exact (h1.smul h2).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      rw [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy.1, Complex.norm_real,
        Real.norm_of_nonneg (hannWeight_nonneg hh y)]
      have hre : ((2 : ℂ) - 1).re = 1 := by norm_num
      rw [hre, Real.rpow_one]
      nlinarith [hy.1, hy.2, hannWeight_nonneg hh y, hannWeight_le_one hh y]
  · exact integrableOn_zero.congr_fun (fun y hy ↦ (hzero y hy).symm) measurableSet_Ioi

public theorem continuous_hannKernel_two (h : ℝ) :
    Continuous (fun t : ℝ ↦ hannKernel h ((2 : ℂ) + (t : ℂ) * I)) := by
  unfold hannKernel
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 h
  have hcont : Continuous (fun p : ℝ × ℝ ↦
      (hannDensity h p.2 : ℂ) * Complex.exp (-((2 : ℂ) + (p.1 : ℂ) * I) * (p.2 : ℂ))) := by
    have hd : Continuous (fun p : ℝ × ℝ ↦ hannDensity h p.2) :=
      (continuous_hannDensity h).comp continuous_snd
    exact (Complex.continuous_ofReal.comp hd).mul (by fun_prop)
  exact hcont

private lemma verticalIntegrable_hannKernel_div {h : ℝ} (hh : 0 < h) :
    VerticalIntegrable (fun s ↦ hannKernel h s / s) 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_hannKernel_div_two hh
  have hbase : Integrable (fun t : ℝ ↦ C / (1 + t ^ 2) ^ 2) := by
    have h1 : Integrable (fun t : ℝ ↦ C / (1 + t ^ 2)) := by
      simpa [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul C
    refine h1.mono'
      ((continuous_const.div (by fun_prop) fun t ↦ by positivity).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hsq : 1 + t ^ 2 ≤ (1 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg t]
    exact div_le_div_of_nonneg_left hC0.le (by positivity) hsq
  refine hbase.mono' ?_ (Eventually.of_forall fun t ↦ ?_)
  · refine (Continuous.div (continuous_hannKernel_two h)
      (by fun_prop) fun t ↦ ?_).aestronglyMeasurable
    intro h0; have := congrArg Complex.re h0; simp at this
  · simpa using hC t

private lemma mellinInv_hannWeight_eq {h y : ℝ} (hh : 0 < h) (hy : 0 < y) :
    mellinInv 2 (fun s ↦ hannKernel h s / s) y = (hannWeight h y : ℂ) := by
  have heq : mellinInv 2 (fun s ↦ hannKernel h s / s) y =
      mellinInv 2 (mellin (fun r ↦ (hannWeight h r : ℂ))) y := by
    unfold mellinInv
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [Complex.ofReal_ofNat,
      mellin_hannWeight hh (by simp : (0 : ℝ) < ((2 : ℂ) + (t : ℂ) * I).re)]
  rw [heq]
  have hVI : VerticalIntegrable (mellin (fun r ↦ (hannWeight h r : ℂ))) 2 := by
    refine (verticalIntegrable_hannKernel_div hh).congr (Eventually.of_forall fun t ↦ ?_)
    exact (mellin_hannWeight hh (by simp : (0 : ℝ) < ((2 : ℂ) + (t : ℂ) * I).re)).symm
  exact mellinInv_mellin_eq 2 (fun r ↦ (hannWeight h r : ℂ)) hy
    (mellinConvergent_hannWeight hh) hVI
    (Complex.continuous_ofReal.continuousAt.comp (continuousAt_hannWeight hh hy))

/-! ### Smoothed von Mangoldt Sum as Vertical Integral at $\mathrm{Re}\,s = 2$ -/

private lemma cpow_div_ofReal_neg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℂ) :
    ((a / b : ℝ) : ℂ) ^ (-s) = (b : ℂ) ^ s / (a : ℂ) ^ s := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hb0 : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hab0 : ((a / b : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (_root_.div_pos ha hb : (0 : ℝ) < a / b).ne'
  rw [Complex.cpow_def_of_ne_zero hab0, Complex.cpow_def_of_ne_zero hb0,
    Complex.cpow_def_of_ne_zero ha0, ← Complex.exp_sub,
    ← Complex.ofReal_log (_root_.div_pos ha hb).le, ← Complex.ofReal_log hb.le,
    ← Complex.ofReal_log ha.le, Real.log_div ha.ne' hb.ne']
  push_cast
  congr 1; ring

private lemma cpow_inv_ofReal_neg {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ((x⁻¹ : ℝ) : ℂ) ^ (-s) = (x : ℂ) ^ s := by
  have h := cpow_div_ofReal_neg one_pos hx s
  simpa [one_div] using h

public theorem smoothed_vonMangoldt_eq_integral {x h : ℝ} (hh : 0 < h) (hx : 0 < x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * hannWeight h ((n : ℝ) / x) : ℝ) =
      (((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ t : ℝ, (-logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) *
          (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
          (hannKernel h ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I))).re := by
  set K : ℂ → ℂ := fun s ↦ hannKernel h s / s
  have hVI : VerticalIntegrable K 2 := verticalIntegrable_hannKernel_div hh
  set g : ℕ → ℝ → ℂ := fun n t ↦
    if n = 0 then 0
    else (Λ n : ℂ) * ((((n : ℝ) / x : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) *
      K ((2 : ℂ) + (t : ℂ) * I))
  have hint : ∀ n : ℕ, Integrable (g n) := by
    intro n
    by_cases hn : n = 0
    · simp [g, hn]
    · have hpos : (0 : ℝ) < (n : ℝ) / x :=
        _root_.div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hx
      have h1 : Integrable (fun t : ℝ ↦
          (((n : ℝ) / x : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) *
            K ((2 : ℂ) + (t : ℂ) * I)) := by
        have hdom : Integrable (fun t : ℝ ↦
            ((n : ℝ) / x) ^ (-2 : ℝ) * ‖K ((2 : ℂ) + (t : ℂ) * I)‖) :=
          hVI.norm.const_mul (((n : ℝ) / x) ^ (-2 : ℝ))
        refine hdom.mono' ?_ (Eventually.of_forall fun t ↦ ?_)
        · exact ((Continuous.const_cpow (by fun_prop)
            (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne'))).mul
            (Continuous.div (continuous_hannKernel_two h) (by fun_prop) fun t h0 ↦ by
              have := congrArg Complex.re h0; simp at this)).aestronglyMeasurable
        · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos]; simp
      have h2 := h1.const_mul (Λ n : ℂ)
      refine h2.congr (Eventually.of_forall fun t ↦ ?_)
      simp [g, hn]
  have hnorm : ∀ n : ℕ, ∫ t : ℝ, ‖g n t‖ =
      x ^ (2 : ℝ) * (‖(Λ n : ℂ)‖ / (n : ℝ) ^ (2 : ℝ)) *
        ∫ t : ℝ, ‖K ((2 : ℂ) + (t : ℂ) * I)‖ := by
    intro n
    by_cases hn : n = 0
    · simp [g, hn]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      rw [← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      simp only [g, hn, ↓reduceIte, norm_mul]
      have hcp : ‖(((n : ℝ) / x : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I))‖ =
          x ^ (2 : ℝ) / (n : ℝ) ^ (2 : ℝ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos
          (_root_.div_pos hn_pos hx : (0 : ℝ) < (n : ℝ) / x)]
        have hre : (-((2 : ℂ) + (t : ℂ) * I)).re = -2 := by simp
        rw [hre, Real.div_rpow hn_pos.le hx.le, Real.rpow_neg hn_pos.le, Real.rpow_neg hx.le]
        field_simp
      rw [hcp]; ring
  have hsum_L : Summable (fun n : ℕ ↦ ‖(Λ n : ℂ)‖ / (n : ℝ) ^ (2 : ℝ)) := by
    have hLS := LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by norm_num)
    refine hLS.norm.congr fun n ↦ ?_
    rw [LSeries.norm_term_eq]
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn]
  have hsum_int : Summable (fun n : ℕ ↦ ∫ t : ℝ, ‖g n t‖) := by
    simpa only [hnorm] using (hsum_L.mul_left _).mul_right _
  have hkey := MeasureTheory.hasSum_integral_of_summable_integral_norm hint hsum_int
  have hterm : ∀ n : ℕ, ∫ t : ℝ, g n t =
      ((2 * Real.pi : ℝ) : ℂ) * ((Λ n : ℂ) * (hannWeight h ((n : ℝ) / x) : ℂ)) := by
    intro n
    by_cases hn : n = 0
    · simp [g, hn]
    · have hpos : (0 : ℝ) < (n : ℝ) / x :=
        _root_.div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hx
      have hinv := mellinInv_hannWeight_eq hh hpos
      unfold mellinInv at hinv
      rw [Complex.real_smul] at hinv
      have hint_eq : ∫ t : ℝ, (((n : ℝ) / x : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) *
            K ((2 : ℂ) + (t : ℂ) * I) =
          ((2 * Real.pi : ℝ) : ℂ) * (hannWeight h ((n : ℝ) / x) : ℂ) := by
        have hinv' : ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
            ∫ t : ℝ, (((n : ℝ) / x : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) *
              K ((2 : ℂ) + (t : ℂ) * I) = (hannWeight h ((n : ℝ) / x) : ℂ) := by
          simpa [K, smul_eq_mul] using hinv
        have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by positivity)
        calc _ = ((2 * Real.pi : ℝ) : ℂ) * (((2 * Real.pi : ℝ)⁻¹ : ℂ) * _) := by
              rw [← mul_assoc, mul_inv_cancel₀ h2pi, one_mul]
          _ = ((2 * Real.pi : ℝ) : ℂ) * (hannWeight h ((n : ℝ) / x) : ℂ) := by rw [hinv']
      have hg_eq : ∫ t : ℝ, g n t = (Λ n : ℂ) *
          ∫ t : ℝ, (((n : ℝ) / x : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) *
            K ((2 : ℂ) + (t : ℂ) * I) := by
        rw [← MeasureTheory.integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        simp [g, hn]
      rw [hg_eq, hint_eq]; ring
  have htsum_eq : ∀ t : ℝ, ∑' n : ℕ, g n t =
      (-logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) *
        (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) * K ((2 : ℂ) + (t : ℂ) * I) := by
    intro t
    set s : ℂ := (2 : ℂ) + (t : ℂ) * I
    have hs_re : 1 < s.re := by simp [s]
    have hL := LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs_re
    rw [neg_div, ← logDeriv_apply] at hL
    have hL_def : LSeries (fun n ↦ (Λ n : ℂ)) s =
        ∑' n : ℕ, LSeries.term (fun n ↦ (Λ n : ℂ)) s n :=
      rfl
    have hg_term : ∀ n : ℕ, g n t =
        LSeries.term (fun n ↦ (Λ n : ℂ)) s n * ((x : ℂ) ^ s * K s) := by
      intro n
      by_cases hn : n = 0
      · simp [g, hn, LSeries.term]
      · simp only [g, hn, ↓reduceIte, LSeries.term]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        change (Λ n : ℂ) * ((((n : ℝ) / x : ℝ) : ℂ) ^ (-s) * K s) =
          (Λ n : ℂ) / (n : ℂ) ^ s * ((x : ℂ) ^ s * K s)
        rw [cpow_div_ofReal_neg hn_pos hx s, Complex.ofReal_natCast]
        ring
    simp_rw [hg_term, tsum_mul_right, ← hL_def, hL]
    ring
  have hhas : HasSum (fun n : ℕ ↦ (Λ n : ℂ) * (hannWeight h ((n : ℝ) / x) : ℂ))
      (((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ t : ℝ, (-logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) *
          (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) * K ((2 : ℂ) + (t : ℂ) * I)) := by
    have h1 := hkey.mul_left ((2 * Real.pi : ℝ)⁻¹ : ℂ)
    simp_rw [hterm, htsum_eq] at h1
    refine h1.congr_fun fun n ↦ ?_
    have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    rw [← mul_assoc, inv_mul_cancel₀ h2pi, one_mul]
  have hfin : ∑' n : ℕ, (Λ n : ℂ) * (hannWeight h ((n : ℝ) / x) : ℂ) =
      ∑ n ∈ Ioc 0 ⌊x⌋₊, (Λ n : ℂ) * (hannWeight h ((n : ℝ) / x) : ℂ) := by
    refine tsum_eq_sum fun n hn ↦ ?_
    simp only [Finset.mem_Ioc, not_and_or, not_le] at hn
    rcases hn with h0 | hgt
    · have : n = 0 := by omega
      simp [this]
    · have hge1 : 1 ≤ (n : ℝ) / x := by
        rw [one_le_div hx]
        have hlt : x < (n : ℝ) := (Nat.floor_lt hx.le).mp hgt
        exact hlt.le
      rw [hannWeight_eq_zero_of_one_le hh hge1]; simp
  have htsum_val := hhas.tsum_eq
  rw [hfin] at htsum_val
  have hre := congrArg Complex.re htsum_val
  rw [Complex.re_sum] at hre
  simpa [K] using hre

/-! ### Elementary Mellin Pole Evaluation by Fubini + Mellin Inversion -/

private noncomputable def poleWeight (α : ℂ) (r : ℝ) : ℂ :=
  if 0 < r ∧ r ≤ 1 then ((r : ℂ) ^ (-α) - 1) / α else 0

private lemma mellin_poleWeight {α s : ℂ} (hα : α ≠ 0) (hs : 0 < s.re) (hsa : α.re < s.re) :
    mellin (poleWeight α) s = 1 / (s * (s - α)) := by
  rw [mellin_eq_integral_cexp]
  have hzero : ∀ u : ℝ, u < 0 →
      Complex.exp (-s * (u : ℂ)) * poleWeight α (Real.exp (-u)) = 0 := by
    intro u hu
    have hgt : 1 < Real.exp (-u) := Real.one_lt_exp_iff.mpr (by linarith)
    simp [poleWeight, not_le.mpr hgt]
  have hIoi : (∫ u : ℝ, Complex.exp (-s * (u : ℂ)) * poleWeight α (Real.exp (-u))) =
      ∫ u in Set.Ioi (0 : ℝ), Complex.exp (-s * (u : ℂ)) * poleWeight α (Real.exp (-u)) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    have hne0 : ∀ᵐ u : ℝ, u ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [hne0] with u hu
    by_cases hpos : 0 < u
    · rw [Set.indicator_of_mem (show u ∈ Set.Ioi (0 : ℝ) from hpos)]
    · have hlt : u < 0 := lt_of_le_of_ne (not_lt.mp hpos) hu
      rw [Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) from hpos), hzero u hlt]
  rw [hIoi]
  have heq : Set.EqOn (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)) * poleWeight α (Real.exp (-u)))
      (fun u : ℝ ↦
        α⁻¹ * (Complex.exp (-(s - α) * (u : ℂ)) - Complex.exp (-s * (u : ℂ))))
      (Ioi 0) := by
    intro u hu
    have hle1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ioi.mp hu])
    have hpos : 0 < Real.exp (-u) := Real.exp_pos _
    simp only [poleWeight, hpos, hle1, and_self, ↓reduceIte]
    have hcp : ((Real.exp (-u) : ℝ) : ℂ) ^ (-α) = Complex.exp (α * (u : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
        ← Complex.ofReal_log hpos.le, Real.log_exp]
      push_cast; congr 1; ring
    rw [hcp, div_eq_inv_mul, mul_left_comm, mul_sub, mul_one, ← Complex.exp_add]
    congr 2; congr 1; ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq,
    MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub
      (integrableOn_exp_mul_complex_Ioi (a := -(s - α)) (by simp; linarith) 0)
      (integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0),
    integral_exp_mul_complex_Ioi (a := -(s - α)) (by simp; linarith) 0,
    integral_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0]
  have hs0 : s ≠ 0 := by intro h0; rw [h0] at hs; simp at hs
  have hsa0 : s - α ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp [hα, hs0, hsa0]
  ring

private lemma mellinConvergent_poleWeight {α : ℂ} (hα : α.re < 2) :
    MellinConvergent (poleWeight α) (2 : ℂ) := by
  rw [MellinConvergent]
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit, MeasureTheory.integrableOn_union]
  refine ⟨?_, ?_⟩
  · by_cases hα0 : α = 0
    · simp only [poleWeight, hα0, div_zero, ite_self, smul_zero]
      exact integrableOn_zero
    · have hint_rpow : IntegrableOn
          (fun r : ℝ ↦ (r ^ (1 - α.re) + r) / ‖α‖) (Set.Ioc 0 1) := by
        have h1 : IntegrableOn (fun r : ℝ ↦ r ^ (1 - α.re)) (Ioc 0 1) :=
          (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1
        have h2 : IntegrableOn (fun r : ℝ ↦ r) (Ioc 0 1) :=
          continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
        exact (h1.add h2).div_const ‖α‖
      refine hint_rpow.mono' ?_ ?_
      · have hcont : ContinuousOn (fun r : ℝ ↦ (r : ℂ) ^ ((2 : ℂ) - 1) • poleWeight α r)
            (Ioo 0 1) := by
          have hsub : Set.EqOn (fun y : ℝ ↦ (y : ℂ) ^ ((2 : ℂ) - 1) • poleWeight α y)
              (fun y : ℝ ↦
                (y : ℂ) ^ ((2 : ℂ) - 1) * (((y : ℂ) ^ (-α) - 1) / α)) (Ioo 0 1) := by
            intro y hy; simp [poleWeight, hy.1, hy.2.le]
          refine ContinuousOn.congr ?_ hsub
          intro y hy
          have hcp1 : ContinuousAt (fun y : ℝ ↦ (y : ℂ) ^ ((2 : ℂ) - 1)) y :=
            Complex.continuousAt_ofReal_cpow_const y ((2 : ℂ) - 1) (Or.inr hy.1.ne')
          have hcp2 : ContinuousAt (fun y : ℝ ↦ (y : ℂ) ^ (-α)) y :=
            Complex.continuousAt_ofReal_cpow_const y (-α) (Or.inr hy.1.ne')
          exact (hcp1.mul ((hcp2.sub continuousAt_const).div_const α)).continuousWithinAt
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact hcont.aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        simp only [poleWeight, hr.1, hr.2, and_self, ↓reduceIte, smul_eq_mul, norm_mul, norm_div]
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hr.1]
        have hre1 : ((2 : ℂ) - 1).re = 1 := by norm_num
        rw [hre1, Real.rpow_one]
        have hsub : ‖(r : ℂ) ^ (-α) - 1‖ ≤ r ^ (-α.re) + 1 := by
          calc ‖(r : ℂ) ^ (-α) - 1‖
              ≤ ‖(r : ℂ) ^ (-α)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = r ^ (-α.re) + 1 := by
                rw [Complex.norm_cpow_eq_rpow_re_of_pos hr.1, norm_one]; simp
        have hmul_eq : r * (r ^ (-α.re) + 1) = r ^ (1 - α.re) + r := by
          rw [mul_add, mul_one, show (1 - α.re : ℝ) = 1 + (-α.re) by ring,
            Real.rpow_add hr.1, Real.rpow_one]
        calc r * (‖(r : ℂ) ^ (-α) - 1‖ / ‖α‖)
            = r * ‖(r : ℂ) ^ (-α) - 1‖ / ‖α‖ := by ring
          _ ≤ r * (r ^ (-α.re) + 1) / ‖α‖ :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsub hr.1.le) (norm_nonneg α)
          _ = (r ^ (1 - α.re) + r) / ‖α‖ := by rw [hmul_eq]
  · refine integrableOn_zero.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    simp [poleWeight, not_le.mpr (Set.mem_Ioi.mp hr)]

private lemma inv_quad_bound_two (α : ℂ) (hα : α.re < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖(((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I - α))⁻¹‖ ≤
        C / (1 + t ^ 2) := by
  set d : ℝ := 2 - α.re
  have hd : 0 < d := by dsimp [d]; linarith
  set c : ℝ := min (1 / 2) (d ^ 2 / (1 + 2 * α.im ^ 2))
  have hc_pos : 0 < c := by dsimp [c]; positivity
  refine ⟨1 / Real.sqrt c, by positivity, fun t ↦ ?_⟩
  set s : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hs1 : 1 + t ^ 2 ≤ ‖s‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]; simp [s, Complex.normSq_apply]; nlinarith
  have hs2 : c * (1 + t ^ 2) ≤ ‖s - α‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    have hnsq : Complex.normSq (s - α) = d ^ 2 + (t - α.im) ^ 2 := by
      simp [s, d, Complex.normSq_apply]; ring
    rw [hnsq]
    have htri : t ^ 2 ≤ 2 * (t - α.im) ^ 2 + 2 * α.im ^ 2 := by
      nlinarith [sq_nonneg (t - 2 * α.im)]
    have hc1 : 2 * c ≤ 1 := by have : c ≤ 1 / 2 := min_le_left _ _; linarith
    have hc2 : c * (1 + 2 * α.im ^ 2) ≤ d ^ 2 := by
      have : c ≤ d ^ 2 / (1 + 2 * α.im ^ 2) := min_le_right _ _
      exact (le_div_iff₀ (by positivity)).mp this
    nlinarith [sq_nonneg (t - α.im)]
  have hprod : (Real.sqrt c * (1 + t ^ 2)) ^ 2 ≤ ‖s * (s - α)‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc_pos.le, norm_mul, mul_pow]
    calc c * (1 + t ^ 2) ^ 2 = (1 + t ^ 2) * (c * (1 + t ^ 2)) := by ring
      _ ≤ ‖s‖ ^ 2 * ‖s - α‖ ^ 2 := mul_le_mul hs1 hs2 (by positivity) (by positivity)
  have hnorm_lb : Real.sqrt c * (1 + t ^ 2) ≤ ‖s * (s - α)‖ := by
    nlinarith [norm_nonneg (s * (s - α)), Real.sqrt_pos.mpr hc_pos, sq_nonneg t]
  rw [norm_inv]
  have hden_pos : 0 < Real.sqrt c * (1 + t ^ 2) := by positivity
  calc ‖s * (s - α)‖⁻¹ ≤ (Real.sqrt c * (1 + t ^ 2))⁻¹ :=
        inv_anti₀ hden_pos hnorm_lb
    _ = (1 / Real.sqrt c) / (1 + t ^ 2) := by field_simp [(Real.sqrt_pos.mpr hc_pos).ne']

private lemma mellinInv_poleWeight_eq {α : ℂ} (hα : α.re < 2) (hα0 : α ≠ 0)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    mellinInv 2 (fun s ↦ 1 / (s * (s - α))) r = ((r : ℂ) ^ (-α) - 1) / α := by
  have heq : mellinInv 2 (fun s ↦ 1 / (s * (s - α))) r =
      mellinInv 2 (mellin (poleWeight α)) r := by
    unfold mellinInv
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [mellin_poleWeight hα0 (by simp) (by simpa using hα)]
  rw [heq]
  have hVI : VerticalIntegrable (mellin (poleWeight α)) 2 := by
    obtain ⟨C, hC0, hC⟩ := inv_quad_bound_two α hα
    have hbase : Integrable (fun t : ℝ ↦ C / (1 + t ^ 2)) := by
      simpa [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul C
    refine hbase.mono' ?_ (Eventually.of_forall fun t ↦ ?_)
    · have hcont : Continuous (fun t : ℝ ↦
          1 / (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I - α))) := by
        refine continuous_const.div (Continuous.mul (by fun_prop) (by fun_prop)) fun t ↦ ?_
        refine mul_ne_zero (fun h0 ↦ by have := congrArg Complex.re h0; simp at this) ?_
        intro h0; have := congrArg Complex.re h0; simp at this; linarith
      refine hcont.aestronglyMeasurable.congr (Eventually.of_forall fun t ↦ ?_)
      exact (mellin_poleWeight hα0 (by simp) (by simpa using hα)).symm
    · rw [mellin_poleWeight hα0 (by simp) (by simpa using hα), one_div]
      exact hC t
  have hcont_at : ContinuousAt (poleWeight α) r := by
    have hopen : Ioo (0 : ℝ) 1 ∈ 𝓝 r := isOpen_Ioo.mem_nhds ⟨hr0, hr1⟩
    have hcp : ContinuousAt (fun y : ℝ ↦ (y : ℂ) ^ (-α)) r :=
      Complex.continuousAt_ofReal_cpow_const r (-α) (Or.inr hr0.ne')
    have hc : ContinuousAt (fun y : ℝ ↦ ((y : ℂ) ^ (-α) - 1) / α) r :=
      (hcp.sub continuousAt_const).div_const α
    refine hc.congr ?_
    filter_upwards [hopen] with y hy
    simp [poleWeight, hy.1, hy.2.le]
  have hinv := mellinInv_mellin_eq 2 (poleWeight α) hr0
    (mellinConvergent_poleWeight hα) hVI hcont_at
  simpa [poleWeight, hr0, hr1.le] using hinv

public theorem mellinInv_kernel_one {x h : ℝ} (hh : 0 < h) (hx : Real.exp h < x) :
    ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
      ∫ t : ℝ, (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
        (hannKernel h ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I)) = 1 := by
  have hx0 : 0 < x := lt_trans (Real.exp_pos h) hx
  have hinv_le : x⁻¹ ≤ Real.exp (-h) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos h) hx.le
  have hinv := mellinInv_hannWeight_eq hh (inv_pos.mpr hx0)
  rw [hannWeight_eq_one_of_le_exp (inv_pos.mpr hx0) hinv_le, Complex.ofReal_one] at hinv
  unfold mellinInv at hinv
  rw [Complex.real_smul, one_div] at hinv
  have hcongr : (∫ t : ℝ, ((x⁻¹ : ℝ) : ℂ) ^ (-(((2 : ℝ) : ℂ) + (t : ℂ) * I)) •
        ((fun s ↦ hannKernel h s / s) (((2 : ℝ) : ℂ) + (t : ℂ) * I))) =
      ∫ t : ℝ, (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
        (hannKernel h ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I)) := by
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [smul_eq_mul, Complex.ofReal_ofNat, cpow_inv_ofReal_neg hx0]
  rw [hcongr, Complex.ofReal_inv] at hinv
  exact hinv

public theorem mellinInv_kernel_pole {x h : ℝ} (hh : 0 < h) (hx : Real.exp h < x)
    {α : ℂ} (hα : α.re < 2) (hα0 : α ≠ 0) :
    ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
      ∫ t : ℝ, (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
        (hannKernel h ((2 : ℂ) + (t : ℂ) * I) /
          (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I - α))) =
      ((x : ℂ) ^ α * hannKernel h α - 1) / α := by
  have hx0 : 0 < x := lt_trans (Real.exp_pos h) hx
  obtain ⟨C, hC0, hC⟩ := inv_quad_bound_two α hα
  set μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) h)
  set F : ℝ → ℝ → ℂ := fun u t ↦
    (hannDensity h u : ℂ) * Complex.exp (-((2 : ℂ) + (t : ℂ) * I) * (u : ℂ)) *
      ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) /
        (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I - α)))
  have hF_int : Integrable (Function.uncurry F) (μ.prod volume) := by
    have hu_int : Integrable (fun u : ℝ ↦ hannDensity h u) μ :=
      ((continuous_hannDensity h).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have ht_int : Integrable (fun t : ℝ ↦ x ^ (2 : ℝ) * (C / (1 + t ^ 2))) volume := by
      have h1 : Integrable (fun t : ℝ ↦ C / (1 + t ^ 2)) volume := by
        simpa [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul C
      exact h1.const_mul (x ^ (2 : ℝ))
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦
        hannDensity h p.1 * (x ^ (2 : ℝ) * (C / (1 + p.2 ^ 2)))) (μ.prod volume) :=
      hu_int.mul_prod ht_int
    refine hprod_int.mono' ?_ ?_
    · have hcont : Continuous (Function.uncurry F) := by
        unfold Function.uncurry F
        refine Continuous.mul (Continuous.mul ?_ (by fun_prop)) ?_
        · exact Complex.continuous_ofReal.comp ((continuous_hannDensity h).comp continuous_fst)
        · refine Continuous.div ?_ (Continuous.mul (by fun_prop) (by fun_prop)) ?_
          · exact Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne'))
          · intro p
            refine mul_ne_zero (fun h0 ↦ by have := congrArg Complex.re h0; simp at this) ?_
            intro h0; have := congrArg Complex.re h0; simp at this; linarith
      exact hcont.aestronglyMeasurable
    · have hae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod volume), p.1 ∈ Set.Ioc (0 : ℝ) h :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hae] with p hp
      dsimp [Function.uncurry, F]
      rw [norm_mul, norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (hannDensity_nonneg hh p.1), Complex.norm_exp,
        Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      have hre1 : (-((2 : ℂ) + (p.2 : ℂ) * I) * (p.1 : ℂ)).re ≤ 0 := by
        simp [mul_re]; linarith [hp.1]
      have hre2 : ((2 : ℂ) + (p.2 : ℂ) * I).re = 2 := by simp
      rw [hre2]
      have hexp1 : Real.exp (-((2 : ℂ) + (p.2 : ℂ) * I) * (p.1 : ℂ)).re ≤ 1 :=
        Real.exp_le_one_iff.mpr hre1
      have hquad : ‖(((2 : ℂ) + (p.2 : ℂ) * I) *
          ((2 : ℂ) + (p.2 : ℂ) * I - α))‖⁻¹ ≤
          C / (1 + p.2 ^ 2) := by
        simpa [norm_inv] using hC p.2
      rw [div_eq_mul_inv]
      calc hannDensity h p.1 * Real.exp (-((2 : ℂ) + (p.2 : ℂ) * I) * (p.1 : ℂ)).re *
              (x ^ (2 : ℝ) * ‖((2 : ℂ) + (p.2 : ℂ) * I) *
                ((2 : ℂ) + (p.2 : ℂ) * I - α)‖⁻¹)
          ≤ hannDensity h p.1 * 1 * (x ^ (2 : ℝ) * (C / (1 + p.2 ^ 2))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hexp1 (hannDensity_nonneg hh p.1))
              (mul_le_mul_of_nonneg_left hquad (by positivity)) (by positivity)
              (mul_nonneg (hannDensity_nonneg hh p.1) zero_le_one)
        _ = hannDensity h p.1 * (x ^ (2 : ℝ) * (C / (1 + p.2 ^ 2))) := by ring
  have hlhs : (∫ t : ℝ, (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
        (hannKernel h ((2 : ℂ) + (t : ℂ) * I) /
          (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I - α)))) =
      ∫ t : ℝ, ∫ u : ℝ, F u t ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    have hk : hannKernel h ((2 : ℂ) + (t : ℂ) * I) =
        ∫ u : ℝ, (hannDensity h u : ℂ) *
          Complex.exp (-((2 : ℂ) + (t : ℂ) * I) * (u : ℂ)) ∂μ := by
      unfold hannKernel; rw [intervalIntegral.integral_of_le hh.le]
    rw [show (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
          (hannKernel h ((2 : ℂ) + (t : ℂ) * I) /
            (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I - α))) =
        hannKernel h ((2 : ℂ) + (t : ℂ) * I) *
          ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) /
            (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I - α))) by ring,
      hk, ← MeasureTheory.integral_mul_const]
  rw [hlhs, ← MeasureTheory.integral_integral_swap hF_int]
  have hinner : ∀ u ∈ Ioc (0 : ℝ) h,
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ t : ℝ, F u t =
        (hannDensity h u : ℂ) * (((x : ℂ) ^ α * Complex.exp (-α * (u : ℂ)) - 1) / α) := by
    intro u hu
    have hr0 : (0 : ℝ) < Real.exp u / x := _root_.div_pos (Real.exp_pos u) hx0
    have hr1 : Real.exp u / x < 1 := by
      rw [div_lt_one hx0]
      exact (Real.exp_le_exp.mpr hu.2).trans_lt hx
    have hinv := mellinInv_poleWeight_eq hα hα0 hr0 hr1
    unfold mellinInv at hinv
    rw [Complex.real_smul, one_div, Complex.ofReal_inv] at hinv
    have hcp : ∀ s : ℂ, ((Real.exp u / x : ℝ) : ℂ) ^ (-s) =
        (x : ℂ) ^ s * Complex.exp (-s * (u : ℂ)) := by
      intro s
      rw [cpow_div_ofReal_neg (Real.exp_pos u) hx0 s,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
        ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, div_eq_mul_inv,
        ← Complex.exp_neg]
      congr 2; ring
    have hF_rew : ∫ t : ℝ, F u t = (hannDensity h u : ℂ) *
        ∫ t : ℝ, ((Real.exp u / x : ℝ) : ℂ) ^ (-(((2 : ℝ) : ℂ) + (t : ℂ) * I)) •
          ((fun s ↦ 1 / (s * (s - α))) (((2 : ℝ) : ℂ) + (t : ℂ) * I)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only [F]
      rw [smul_eq_mul, Complex.ofReal_ofNat, hcp]
      ring
    rw [hF_rew, mul_left_comm, hinv, hcp α]
  rw [← MeasureTheory.integral_const_mul]
  have hcongr_u : ∫ u : ℝ, ((2 * Real.pi : ℝ)⁻¹ : ℂ) * (∫ t : ℝ, F u t) ∂μ =
      ∫ u : ℝ, (hannDensity h u : ℂ) *
        (((x : ℂ) ^ α * Complex.exp (-α * (u : ℂ)) - 1) / α) ∂μ := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ hinner u hu
  rw [hcongr_u, ← intervalIntegral.integral_of_le hh.le]
  have hsplit_u : (fun u : ℝ ↦ (hannDensity h u : ℂ) *
        (((x : ℂ) ^ α * Complex.exp (-α * (u : ℂ)) - 1) / α)) =
      fun u : ℝ ↦ α⁻¹ * ((x : ℂ) ^ α *
        ((hannDensity h u : ℂ) * Complex.exp (-α * (u : ℂ))) -
        (hannDensity h u : ℂ)) := by
    ext u; ring
  rw [hsplit_u, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      (f := fun u ↦ (x : ℂ) ^ α * ((hannDensity h u : ℂ) * Complex.exp (-α * (u : ℂ))))
      (g := fun u ↦ (hannDensity h u : ℂ))
      (((Complex.continuous_ofReal.comp (continuous_hannDensity h)).mul
        (by fun_prop)).intervalIntegrable 0 h |>.const_mul ((x : ℂ) ^ α))
      ((Complex.continuous_ofReal.comp (continuous_hannDensity h)).intervalIntegrable 0 h),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_hannDensity hh, Complex.ofReal_one]
  unfold hannKernel
  ring

/-! ### Digamma Tail and Zero Sum Bounds on $\mathrm{Re}\,s = 2$ -/

public theorem re_tsum_digamma_tail_ge {x h : ℝ} (hh : 0 < h) (hx : Real.exp h < x) :
    -(1 / 2 : ℝ) ≤
      (∑' k : ℕ, ((((2 * (k + 2) : ℕ) : ℂ)⁻¹) -
        ((x : ℂ) ^ (-((2 * (k + 1) : ℕ) : ℂ)) *
          hannKernel h (-((2 * (k + 1) : ℕ) : ℂ)) - 1) /
          (-((2 * (k + 1) : ℕ) : ℂ)))).re := by
  have hx0 : 0 < x := lt_trans (Real.exp_pos h) hx
  set a : ℕ → ℝ := fun k ↦ (1 : ℝ) / (2 * (k + 2 : ℝ)) - (1 : ℝ) / (2 * (k + 1 : ℝ))
  set b : ℕ → ℝ := fun k ↦
    (∫ u in (0 : ℝ)..h,
      hannDensity h u * (x * Real.exp (-u)) ^ (-((2 * (k + 1) : ℕ) : ℤ))) /
      (2 * (k + 1 : ℝ))
  have hterm : ∀ k : ℕ,
      ((((2 * (k + 2) : ℕ) : ℂ)⁻¹) -
        ((x : ℂ) ^ (-((2 * (k + 1) : ℕ) : ℂ)) *
          hannKernel h (-((2 * (k + 1) : ℕ) : ℂ)) - 1) /
          (-((2 * (k + 1) : ℕ) : ℂ))) = ((a k + b k : ℝ) : ℂ) := by
    intro k
    have hk_ne : (2 * (k + 1 : ℝ) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < 2 * (k + 1 : ℝ) := by positivity
      exact_mod_cast this.ne'
    have hhk : ((x : ℂ) ^ (-((2 * (k + 1) : ℕ) : ℂ)) *
        hannKernel h (-((2 * (k + 1) : ℕ) : ℂ))) =
        Complex.ofReal (∫ u in (0 : ℝ)..h,
          hannDensity h u * (x * Real.exp (-u)) ^ (-((2 * (k + 1) : ℕ) : ℤ))) := by
      unfold hannKernel
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have hcp : (x : ℂ) ^ (-((2 * (k + 1) : ℕ) : ℂ)) *
            Complex.exp (-(-((2 * (k + 1) : ℕ) : ℂ)) * (u : ℂ)) =
          Complex.ofReal ((x * Real.exp (-u)) ^ (-((2 * (k + 1) : ℕ) : ℤ))) := by
        rw [neg_neg]
        have he1 : (x : ℂ) ^ (-((2 * (k + 1) : ℕ) : ℂ)) =
            Complex.ofReal (x ^ (-((2 * (k + 1) : ℕ) : ℤ))) := by
          have hexp : -((2 * (k + 1) : ℕ) : ℂ) =
              (((-((2 * (k + 1) : ℕ) : ℤ) : ℤ) : ℂ)) := by
            push_cast; ring
          rw [hexp, Complex.cpow_intCast, Complex.ofReal_zpow]
        have he2 : Complex.exp (((2 * (k + 1) : ℕ) : ℂ) * (u : ℂ)) =
            Complex.ofReal ((Real.exp (-u)) ^ (-((2 * (k + 1) : ℕ) : ℤ))) := by
          rw [zpow_neg, zpow_natCast, ← Real.exp_natCast_mul, ← Real.exp_neg, Complex.ofReal_exp]
          congr 1; push_cast; ring
        rw [he1, he2, ← Complex.ofReal_mul, ← mul_zpow]
      rw [mul_left_comm, hcp, ← Complex.ofReal_mul]
    rw [hhk]
    dsimp [a, b]
    push_cast
    field_simp [hk_ne]
    ring
  have ha_has : HasSum a (-(1 / 2 : ℝ)) := by
    have htend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, a k)
        atTop (𝓝 (-(1 / 2 : ℝ))) := by
      have hsum_eq : ∀ N : ℕ, ∑ k ∈ Finset.range N, a k =
          (1 : ℝ) / (2 * (N + 1 : ℝ)) - 1 / 2 := by
        intro N
        induction N with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          dsimp [a]
          push_cast
          ring
      simp_rw [hsum_eq]
      have hzero : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (2 * (N + 1 : ℝ))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ ↦ (2 * ((N : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
              (by norm_num : (0 : ℝ) < 2))
        simpa [one_div] using h1
      simpa using hzero.sub_const (1 / 2 : ℝ)
    have hneg_has : HasSum (fun k ↦ -a k) (1 / 2 : ℝ) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by
        dsimp [a]
        have h1 : (0 : ℝ) < 2 * (k + 1 : ℝ) := by positivity
        have h2 : 2 * (k + 1 : ℝ) ≤ 2 * (k + 2 : ℝ) := by linarith
        have := one_div_le_one_div_of_le h1 h2
        linarith)]
      have hneg_t := htend.neg
      simp only [neg_neg, ← Finset.sum_neg_distrib] at hneg_t
      exact hneg_t
    simpa using hneg_has.neg
  have hb_nonneg : ∀ k : ℕ, 0 ≤ b k := by
    intro k
    dsimp [b]
    refine div_nonneg ?_ (by positivity)
    refine intervalIntegral.integral_nonneg hh.le fun u _ ↦ ?_
    exact mul_nonneg (hannDensity_nonneg hh u)
      (zpow_nonneg (mul_nonneg hx0.le (Real.exp_pos (-u)).le) _)
  have hb_sum : Summable b := by
    set r : ℝ := Real.exp h / x
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := (div_lt_one hx0).mpr hx
    have hgeom : Summable (fun k : ℕ ↦ (r ^ 2) ^ k) :=
      summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)
    refine Summable.of_nonneg_of_le hb_nonneg (fun k ↦ ?_) hgeom
    dsimp [b]
    have hden : (1 : ℝ) ≤ 2 * (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hint_le : ∫ u in (0 : ℝ)..h,
        hannDensity h u * (x * Real.exp (-u)) ^ (-((2 * (k + 1) : ℕ) : ℤ)) ≤
        (r ^ 2) ^ k := by
      calc ∫ u in (0 : ℝ)..h,
          hannDensity h u * (x * Real.exp (-u)) ^ (-((2 * (k + 1) : ℕ) : ℤ))
          ≤ ∫ u in (0 : ℝ)..h, hannDensity h u * (r ^ 2) ^ k := by
            refine intervalIntegral.integral_mono_on hh.le
              (((continuous_hannDensity h).mul (by
                refine Continuous.zpow₀ (by fun_prop) _ fun u ↦ Or.inl ?_
                exact mul_ne_zero hx0.ne' (Real.exp_pos _).ne')).intervalIntegrable 0 h)
              (((continuous_hannDensity h).mul continuous_const).intervalIntegrable 0 h)
              fun u hu ↦ mul_le_mul_of_nonneg_left ?_ (hannDensity_nonneg hh u)
            have hbase : (x * Real.exp (-u))⁻¹ ≤ r := by
              dsimp [r]
              rw [mul_inv, Real.exp_neg, inv_inv, div_eq_mul_inv, mul_comm]
              exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu.2) (inv_nonneg.mpr hx0.le)
            have hpow : (x * Real.exp (-u)) ^ (-((2 * (k + 1) : ℕ) : ℤ)) =
                ((x * Real.exp (-u))⁻¹) ^ (2 * (k + 1)) := by
              rw [zpow_neg, zpow_natCast, inv_pow]
            rw [hpow]
            calc ((x * Real.exp (-u))⁻¹) ^ (2 * (k + 1))
                ≤ r ^ (2 * (k + 1)) :=
                  pow_le_pow_left₀ (inv_nonneg.mpr (by positivity)) hbase _
              _ = (r ^ 2) ^ (k + 1) := by rw [pow_mul]
              _ ≤ (r ^ 2) ^ k := by
                  rw [pow_succ]
                  exact mul_le_of_le_one_right (by positivity) (by nlinarith)
        _ = (r ^ 2) ^ k := by
            rw [intervalIntegral.integral_mul_const, integral_hannDensity hh, one_mul]
    calc (∫ u in (0 : ℝ)..h,
          hannDensity h u * (x * Real.exp (-u)) ^ (-((2 * (k + 1) : ℕ) : ℤ))) /
            (2 * (k + 1 : ℝ))
        ≤ (∫ u in (0 : ℝ)..h,
            hannDensity h u * (x * Real.exp (-u)) ^ (-((2 * (k + 1) : ℕ) : ℤ))) / 1 :=
          div_le_div_of_nonneg_left
            (intervalIntegral.integral_nonneg hh.le fun u _ ↦
              mul_nonneg (hannDensity_nonneg hh u) (zpow_nonneg (by positivity) _))
            one_pos hden
      _ ≤ (r ^ 2) ^ k := by simpa using hint_le
  have hhas_sum : HasSum (fun k : ℕ ↦ ((a k + b k : ℝ) : ℂ))
      (((-(1 / 2 : ℝ) + ∑' k : ℕ, b k : ℝ) : ℂ)) := by
    have hreal : HasSum (fun k ↦ a k + b k) (-(1 / 2 : ℝ) + ∑' k : ℕ, b k) :=
      ha_has.add hb_sum.hasSum
    exact Complex.ofRealCLM.hasSum hreal
  simp_rw [hterm]
  rw [hhas_sum.tsum_eq, Complex.ofReal_re]
  have hnn : 0 ≤ ∑' k : ℕ, b k := tsum_nonneg hb_nonneg
  linarith


/-- Integrability of $t \mapsto x^{2+it} M_h(2+it)/(2+it)$ on $\mathbb{R}$. -/
public theorem integrable_cpow_hannKernel_div {x h : ℝ} (hh : 0 < h) (hx : 0 < x) :
    Integrable (fun t : ℝ ↦ (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
      (hannKernel h ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I))) := by
  have hdom : Integrable (fun t : ℝ ↦
      x ^ (2 : ℝ) * ‖hannKernel h ((2 : ℂ) + (t : ℂ) * I) /
        ((2 : ℂ) + (t : ℂ) * I)‖) :=
    (verticalIntegrable_hannKernel_div hh).norm.const_mul (x ^ (2 : ℝ))
  refine hdom.mono' ?_ (Eventually.of_forall fun t ↦ ?_)
  · exact ((Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).mul
      (Continuous.div (continuous_hannKernel_two h) (by fun_prop) fun t h0 ↦ by
        have := congrArg Complex.re h0; simp at this)).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp

end Nat.ExplicitPrimeAbundancy
