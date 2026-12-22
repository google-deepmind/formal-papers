module

public import TauCeti.Analysis.SpecialFunctions.Bessel.I

import PaperLib.Analysis.Calculus.PlanarPartial
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.IntervalFourier
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Light-Cone Telegraph Bessel Kernel, Fourier Transform, and Hyperbolic PDE

The forward-light-cone fundamental kernel `Real.telegraphKernel` of Kac's one-dimensional
telegraph equation: its symmetries and strict positivity inside `|u| < v t`, the Lorentz-cone
time derivative of `I_0(K √((v τ)^2 - u^2))`, total interior mass `1 - exp(-(μ t))`,
finite-interval Fourier transform on `[-(v t), v t]`, `C^∞` smoothness, and satisfaction of the
hyperbolic telegraph PDE `∂_tt f + 2 μ ∂_t f - v^2 ∂_uu f = 0`.

## Main declarations

* `Real.telegraphKernel`, `Real.telegraphKernel_def`, `Real.telegraphKernel_neg_right`,
  `Real.telegraphKernel_zero_left`, `Real.telegraphKernel_nonneg`, `Real.telegraphKernel_pos`:
  interior telegraph Bessel kernel and its symmetries and positivity on `|u| < v t`.
* `Real.hasDerivAt_besselI_zero`, `Real.deriv_besselI_zero`,
  `Real.hasDerivAt_besselI_zero_sqrt_cone`: global derivative `I_0' = I_1` and time derivative of
  `τ ↦ I_0(K √((v τ)^2 - u^2))` inside the open cone `|u| < |v| t`.
* `Real.intervalIntegrable_telegraphKernel`, `Real.intervalIntegrable_cexp_mul_telegraphKernel`,
  `Real.integral_telegraphKernel`, `Real.hasSum_integral_cexp_mul_telegraphKernel`,
  `Real.integral_cexp_mul_telegraphKernel_eq_tsum`, `Real.integral_cexp_mul_telegraphKernel`:
  total interior mass `1 - exp(-(μ t))` and Fourier transform of `Real.telegraphKernel` on
  `[-v t, v t]`.
* `Real.contDiffOn_telegraphKernel`, `Real.telegraphKernel_pde`,
  `Real.telegraphKernel_solves_pde`: `C^∞` regularity and satisfaction of the 1D telegraph PDE
  `∂_tt f + 2 μ ∂_t f - v^2 ∂_uu f = 0` on the open forward light cone.
* `Real.telegraphKernel_one_one_one_zero_pos`, `Real.integral_telegraphKernel_one_one_one`:
  concrete positive kernel and interior mass witnesses.

## References

* Manfred Marvin Marchione, Enzo Orsingher, *On a planar random motion with asymptotically
  correlated components*, arXiv:2408.01825 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Nat Topology

namespace Real

/-! ### 1. Light-cone telegraph Bessel kernel and cone derivatives -/

/-- The interior fundamental transition kernel of Kac's one-dimensional telegraph equation with
switching rate `μ` and propagation speed `v` at spacetime point `(t, u)`. -/
@[pp_nodot]
def telegraphKernel (μ v t u : ℝ) : ℝ :=
  exp (-(μ * t)) / (2 * v) *
    (μ * besselI 0 (μ / v * √((v * t) ^ 2 - u ^ 2)) +
      (μ * v * t / √((v * t) ^ 2 - u ^ 2)) *
        besselI 1 (μ / v * √((v * t) ^ 2 - u ^ 2)))

/-- Definitional unfolding of `Real.telegraphKernel`. -/
theorem telegraphKernel_def (μ v t u : ℝ) :
    telegraphKernel μ v t u =
      exp (-(μ * t)) / (2 * v) *
        (μ * besselI 0 (μ / v * √((v * t) ^ 2 - u ^ 2)) +
          (μ * v * t / √((v * t) ^ 2 - u ^ 2)) *
            besselI 1 (μ / v * √((v * t) ^ 2 - u ^ 2))) := rfl

@[simp, grind =]
theorem telegraphKernel_neg_right (μ v t u : ℝ) :
    telegraphKernel μ v t (-u) = telegraphKernel μ v t u := by simp [telegraphKernel_def]

@[simp, grind =]
theorem telegraphKernel_zero_left (v t u : ℝ) :
    telegraphKernel 0 v t u = 0 := by simp [telegraphKernel_def]

/-- Strict positivity of `Real.telegraphKernel` inside the forward light cone `|u| < v * t`
when `0 < μ`, `0 < v`, and `0 < t`. -/
theorem telegraphKernel_pos {μ v t u : ℝ} (hμ : 0 < μ) (hv : 0 < v) (ht : 0 < t)
    (hu : |u| < v * t) :
    0 < telegraphKernel μ v t u := by
  have hvt : 0 < v * t := mul_pos hv ht
  have hsq : 0 < (v * t) ^ 2 - u ^ 2 := by nlinarith [sq_abs u, abs_nonneg u, hu, hvt]
  have hs : 0 < √((v * t) ^ 2 - u ^ 2) := sqrt_pos.mpr hsq
  have hI0 : 0 < besselI 0 (μ / v * √((v * t) ^ 2 - u ^ 2)) := besselI_zero_left_pos _
  have hI1 : 0 < besselI 1 (μ / v * √((v * t) ^ 2 - u ^ 2)) :=
    besselI_pos (by norm_num) (by positivity)
  rw [telegraphKernel_def]; positivity

/-- Nonnegativity of `Real.telegraphKernel` inside the forward light cone `|u| < v * t`
when `0 ≤ μ`, `0 < v`, and `0 < t`. -/
theorem telegraphKernel_nonneg {μ v t u : ℝ} (hμ : 0 ≤ μ) (hv : 0 < v) (ht : 0 < t)
    (hu : |u| < v * t) :
    0 ≤ telegraphKernel μ v t u := by
  rcases hμ.eq_or_lt with rfl | hμ_pos
  · simp
  · exact (telegraphKernel_pos hμ_pos hv ht hu).le

/-- Global derivative `I_0'(x) = I_1(x)` at every real argument `x : ℝ`. -/
theorem hasDerivAt_besselI_zero (x : ℝ) : HasDerivAt (besselI 0) (besselI 1 x) x := by
  have hd := hasDerivAt_besselI_int 0 x
  rw [Int.cast_zero] at hd
  refine hd.congr_deriv ?_
  have hm1 : besselI (-1 : ℝ) x = besselI 1 x := by simpa using besselI_neg_int 1 x
  rw [zero_sub, zero_add, hm1]; ring

@[simp, grind =]
theorem deriv_besselI_zero (x : ℝ) : deriv (besselI 0) x = besselI 1 x :=
  (hasDerivAt_besselI_zero x).deriv

/-- Time derivative of the Lorentz-invariant order-zero modified Bessel profile
`τ ↦ I_0(K √((v τ)^2 - u^2))` inside the open cone `v ≠ 0`, `0 < t`, `|u| < |v| * t`. -/
theorem hasDerivAt_besselI_zero_sqrt_cone (K : ℝ) {v t u : ℝ} (hv : v ≠ 0) (ht : 0 < t)
    (hu : |u| < |v| * t) :
    HasDerivAt (fun τ ↦ besselI 0 (K * √((v * τ) ^ 2 - u ^ 2)))
      ((K * v ^ 2 * t / √((v * t) ^ 2 - u ^ 2)) *
        besselI 1 (K * √((v * t) ^ 2 - u ^ 2))) t := by
  have hvt_pos : 0 < |v| * t := mul_pos (abs_pos.mpr hv) ht
  have hsq_pos : 0 < (v * t) ^ 2 - u ^ 2 := by
    have hlt : |u| ^ 2 < (|v| * t) ^ 2 := sq_lt_sq.mpr (by rwa [abs_abs, abs_of_pos hvt_pos])
    rw [sq_abs, mul_pow, sq_abs, ← mul_pow] at hlt
    linarith
  have hquad : HasDerivAt (fun τ : ℝ ↦ (v * τ) ^ 2 - u ^ 2) (2 * v ^ 2 * t) t := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ v * τ) v t := by simpa using (hasDerivAt_id t).const_mul v
    exact (hlin.pow 2 |>.sub_const (u ^ 2)).congr_deriv (by ring)
  have harg : HasDerivAt (fun τ : ℝ ↦ K * √((v * τ) ^ 2 - u ^ 2))
      (K * v ^ 2 * t / √((v * t) ^ 2 - u ^ 2)) t := by
    refine ((hquad.sqrt hsq_pos.ne').const_mul K).congr_deriv ?_
    field_simp [(sqrt_pos.mpr hsq_pos).ne']
  exact ((hasDerivAt_besselI_zero _).comp t harg).congr_deriv (by ring)

/-! ### 2. Total interior mass and Fourier transform on `[-(v * t), v * t]` -/

private lemma intervalIntegrable_ofReal {a b : ℝ} {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun u : ℝ ↦ (g u : ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp hg.1, Complex.ofRealCLM.integrable_comp hg.2⟩

private lemma integral_cexp_mul_ofReal_of_even {a : ℝ} {g : ℝ → ℝ} (θ : ℝ)
    (hg_int : IntervalIntegrable g volume (-a) a) (hg_even : ∀ u : ℝ, g (-u) = g u) :
    ∫ u in (-a)..a, Complex.exp (θ * u * Complex.I) * (g u : ℂ) =
      ((∫ u in (-a)..a, cos (θ * u) * g u : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun u ↦ Complex.exp (θ * u * Complex.I) * (g u : ℂ)
  let f_neg : ℝ → ℂ := fun u ↦ Complex.exp (-(θ * u * Complex.I)) * (g u : ℂ)
  have hgC := intervalIntegrable_ofReal hg_int
  have hf_int : IntervalIntegrable f volume (-a) a := hgC.continuousOn_mul (by fun_prop)
  have hf_neg_int : IntervalIntegrable f_neg volume (-a) a := hgC.continuousOn_mul (by fun_prop)
  have hsym : ∫ u in (-a)..a, f_neg u = ∫ u in (-a)..a, f u := by
    have h := intervalIntegral.integral_comp_neg (a := -a) (b := a) f
    rw [neg_neg] at h; rw [← h]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [f, f_neg]
    rw [hg_even u, Complex.ofReal_neg,
      show (θ : ℂ) * -↑u * Complex.I = -((θ : ℂ) * ↑u * Complex.I) by ring]
  have hadd : 2 * ∫ u in (-a)..a, f u = ∫ u in (-a)..a, (f u + f_neg u) := by
    rw [intervalIntegral.integral_add hf_int hf_neg_int, hsym, two_mul]
  have hcast : ((∫ u in (-a)..a, cos (θ * u) * g u : ℝ) : ℂ) =
      ∫ u in (-a)..a, ((cos (θ * u) * g u : ℝ) : ℂ) := by
    simpa using (intervalIntegral.integral_ofReal (f := fun u : ℝ ↦ cos (θ * u) * g u)).symm
  have hpoint : ∫ u in (-a)..a, (f u + f_neg u) =
      2 * ∫ u in (-a)..a, ((cos (θ * u) * g u : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [f, f_neg]
    rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_mul, Complex.cos,
      show -((θ : ℂ) * ↑u) * Complex.I = -((θ : ℂ) * ↑u * Complex.I) by ring]
    ring
  rw [hcast]; linear_combination (hadd.trans hpoint) / 2

/-- Interval integrability of `u ↦ telegraphKernel μ v t u` across `[-(v * t), v * t]`. -/
theorem intervalIntegrable_telegraphKernel (μ v t : ℝ) :
    IntervalIntegrable (telegraphKernel μ v t) volume (-(v * t)) (v * t) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hb0 : Continuous (besselI 0) := by simpa using continuous_besselI_natCast 0
  have h0 : IntervalIntegrable
      (fun u : ℝ ↦ μ * besselI 0 (μ / v * √((v * t) ^ 2 - u ^ 2))) volume (-(v * t)) (v * t) :=
    (continuous_const.mul (hb0.comp (by fun_prop))).intervalIntegrable _ _
  have h1 : IntervalIntegrable
      (fun u : ℝ ↦ (μ * v * t / √((v * t) ^ 2 - u ^ 2)) *
        besselI 1 (μ / v * √((v * t) ^ 2 - u ^ 2))) volume (-(v * t)) (v * t) := by
    refine ((intervalIntegrable_besselI_one_div_sqrt (v * t) (μ / v)).const_mul v).congr
      fun u _ ↦ ?_
    rw [← mul_assoc]; congr 1; field_simp [hv]
  exact (h0.add h1).const_mul (exp (-(μ * t)) / (2 * v))

/-- Interval integrability of `u ↦ exp(θ u I) * telegraphKernel μ v t u` on `[-(v * t), v * t]`. -/
theorem intervalIntegrable_cexp_mul_telegraphKernel (μ v t θ : ℝ) :
    IntervalIntegrable
      (fun u : ℝ ↦ Complex.exp (θ * u * Complex.I) * (telegraphKernel μ v t u : ℂ))
      volume (-(v * t)) (v * t) :=
  (intervalIntegrable_ofReal (intervalIntegrable_telegraphKernel μ v t)).continuousOn_mul
    (by fun_prop)

private lemma integral_cexp_mul_telegraphKernel_eq_add (μ : ℝ) {v : ℝ} (hv : v ≠ 0) (t θ : ℝ) :
    let K : ℝ := μ / v
    let a : ℝ := v * t
    ∫ u in (-a)..a, Complex.exp (θ * u * Complex.I) * (telegraphKernel μ v t u : ℂ) =
      (Complex.exp (-((μ : ℂ) * t)) / (2 * v) * μ) *
        (∫ u in (-a)..a, Complex.exp (θ * u * Complex.I) *
          (besselI 0 (K * √(a ^ 2 - u ^ 2)) : ℂ)) +
      (Complex.exp (-((μ : ℂ) * t)) / 2) *
        (∫ u in (-a)..a, Complex.exp (θ * u * Complex.I) *
          ((K * a / √(a ^ 2 - u ^ 2)) * besselI 1 (K * √(a ^ 2 - u ^ 2)) : ℂ)) := by
  intro K a
  have hint0 := (intervalIntegrable_cexp_mul_besselI_zero_sqrt a K θ).const_mul
    (Complex.exp (-((μ : ℂ) * t)) / (2 * v) * μ)
  have hint1 := (intervalIntegrable_cexp_mul_besselI_one_div_sqrt a K θ).const_mul
    (Complex.exp (-((μ : ℂ) * t)) / 2)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hint0 hint1]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hlin : telegraphKernel μ v t u =
      exp (-(μ * t)) / (2 * v) * μ * besselI 0 (K * √(a ^ 2 - u ^ 2)) +
        exp (-(μ * t)) / 2 * ((K * a / √(a ^ 2 - u ^ 2)) * besselI 1 (K * √(a ^ 2 - u ^ 2))) := by
    dsimp only [K, a]; rw [telegraphKernel_def]; field_simp [hv]
  rw [hlin]; push_cast; ring

/-- Entire series representation (`HasSum` form) of the Fourier transform of `Real.telegraphKernel`
on `[-(v * t), v * t]` (`0 < v`, `0 < t`), valid for all `μ θ : ℝ`. -/
theorem hasSum_integral_cexp_mul_telegraphKernel (μ : ℝ) {v t : ℝ} (hv : 0 < v) (ht : 0 < t)
    (θ : ℝ) :
    HasSum (fun m : ℕ ↦ Complex.exp (-((μ : ℂ) * t)) *
        (((((μ : ℂ) ^ 2 - ((θ : ℂ) * v) ^ 2) ^ m - (-(((θ : ℂ) * v) ^ 2)) ^ m) *
            (t : ℂ) ^ (2 * m) / ((2 * m).factorial : ℂ)) +
          (μ : ℂ) * ((μ : ℂ) ^ 2 - ((θ : ℂ) * v) ^ 2) ^ m *
            (t : ℂ) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ)))
      (∫ u in (-(v * t))..(v * t),
        Complex.exp (θ * u * Complex.I) * (telegraphKernel μ v t u : ℂ)) := by
  let K : ℝ := μ / v
  let a : ℝ := v * t
  have ha : 0 < a := mul_pos hv ht
  have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  rw [integral_cexp_mul_telegraphKernel_eq_add μ hv.ne' t θ]
  have hs0 := (hasSum_integral_cexp_mul_besselI_zero_sqrt ha K θ).mul_left
    (Complex.exp (-((μ : ℂ) * t)) / (2 * v) * μ)
  have hs1_shift : HasSum (fun m : ℕ ↦
        ((((μ : ℂ) ^ 2 - ((θ : ℂ) * v) ^ 2) ^ m - (-(((θ : ℂ) * v) ^ 2)) ^ m) *
          (t : ℂ) ^ (2 * m) / ((2 * m).factorial : ℂ)))
      ((1 / 2 : ℂ) * ∫ u in (-a)..a, Complex.exp (θ * u * Complex.I) *
        ((K * a / √(a ^ 2 - u ^ 2)) * besselI 1 (K * √(a ^ 2 - u ^ 2)) : ℂ)) := by
    have hcongr_int : ∫ u in (-a)..a, Complex.exp (θ * u * Complex.I) *
          ((K * a / √(a ^ 2 - u ^ 2)) * besselI 1 (K * √(a ^ 2 - u ^ 2)) : ℂ) =
        ((∫ u in (-a)..a, cos (θ * u) *
          ((K * a / √(a ^ 2 - u ^ 2)) * besselI 1 (K * √(a ^ 2 - u ^ 2))) : ℝ) : ℂ) := by
      rw [← integral_cexp_mul_ofReal_of_even θ
        (intervalIntegrable_besselI_one_div_sqrt a K) (fun u ↦ by simp)]
      exact intervalIntegral.integral_congr fun _ _ ↦ by push_cast; rfl
    rw [hcongr_int, ← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, pow_zero, sub_self, zero_mul, zero_div, sub_zero]
    refine ((Complex.hasSum_ofReal.mpr
      (hasSum_integral_cos_mul_besselI_one_div_sqrt ha K θ)).mul_left (1 / 2 : ℂ)).congr_fun
      fun n ↦ ?_
    dsimp only [K, a]; push_cast
    have h1 : (((μ : ℂ) / v) ^ 2 - (θ : ℂ) ^ 2) ^ (n + 1) * ((v : ℂ) * t) ^ (2 * (n + 1)) =
        ((μ : ℂ) ^ 2 - ((θ : ℂ) * v) ^ 2) ^ (n + 1) * (t : ℂ) ^ (2 * (n + 1)) := by
      rw [mul_pow (v : ℂ) t (2 * (n + 1)), pow_mul (v : ℂ) 2 (n + 1), ← mul_assoc, ← mul_pow]
      congr 2; field_simp [hvC]
    have h2 : (-(θ : ℂ) ^ 2) ^ (n + 1) * ((v : ℂ) * t) ^ (2 * (n + 1)) =
        (-(((θ : ℂ) * v) ^ 2)) ^ (n + 1) * (t : ℂ) ^ (2 * (n + 1)) := by
      rw [mul_pow (v : ℂ) t (2 * (n + 1)), pow_mul (v : ℂ) 2 (n + 1), ← mul_assoc, ← mul_pow]
      ring
    rw [sub_mul, ← h1, ← h2]
    ring
  have hsum_add := (hs1_shift.mul_left (Complex.exp (-((μ : ℂ) * t)))).add hs0
  rw [show Complex.exp (-((μ : ℂ) * t)) * ((1 / 2 : ℂ) * ∫ u in (-a)..a,
        Complex.exp (θ * u * Complex.I) *
          ((K * a / √(a ^ 2 - u ^ 2)) * besselI 1 (K * √(a ^ 2 - u ^ 2)) : ℂ)) +
      (Complex.exp (-((μ : ℂ) * t)) / (2 * v) * μ) *
        (∫ u in (-a)..a, Complex.exp (θ * u * Complex.I) *
          (besselI 0 (K * √(a ^ 2 - u ^ 2)) : ℂ)) =
      (Complex.exp (-((μ : ℂ) * t)) / (2 * v) * μ) *
        (∫ u in (-a)..a, Complex.exp (θ * u * Complex.I) *
          (besselI 0 (K * √(a ^ 2 - u ^ 2)) : ℂ)) +
      (Complex.exp (-((μ : ℂ) * t)) / 2) *
        (∫ u in (-a)..a, Complex.exp (θ * u * Complex.I) *
          ((K * a / √(a ^ 2 - u ^ 2)) * besselI 1 (K * √(a ^ 2 - u ^ 2)) : ℂ)) by ring] at hsum_add
  refine hsum_add.congr_fun fun m ↦ ?_
  have h0_alg : (((μ : ℂ) / v) ^ 2 - (θ : ℂ) ^ 2) ^ m * ((v : ℂ) * t) ^ (2 * m + 1) =
      (v : ℂ) * ((μ : ℂ) ^ 2 - ((θ : ℂ) * v) ^ 2) ^ m * (t : ℂ) ^ (2 * m + 1) := by
    rw [mul_pow (v : ℂ) t (2 * m + 1), pow_succ (v : ℂ) (2 * m), pow_mul (v : ℂ) 2 m]
    have hsub : (((μ : ℂ) / v) ^ 2 - (θ : ℂ) ^ 2) ^ m * ((v : ℂ) ^ 2) ^ m =
        ((μ : ℂ) ^ 2 - ((θ : ℂ) * v) ^ 2) ^ m := by rw [← mul_pow]; congr 1; field_simp [hvC]
    linear_combination (v : ℂ) * (t : ℂ) ^ (2 * m + 1) * hsub
  dsimp only [K, a]
  rw [show (((μ / v : ℝ) : ℂ) ^ 2 - (θ : ℂ) ^ 2) = ((μ : ℂ) / v) ^ 2 - (θ : ℂ) ^ 2 by
      push_cast; rfl,
    show ((v * t : ℝ) : ℂ) = (v : ℂ) * t by push_cast; rfl, h0_alg]
  field_simp [hvC]

/-- Smooth entire series form of `∫ u in -(v * t)..(v * t), exp(θ u I) * telegraphKernel μ v t u`
for `0 < v`, `0 < t`, and all `μ θ : ℝ`. -/
theorem integral_cexp_mul_telegraphKernel_eq_tsum (μ : ℝ) {v t : ℝ} (hv : 0 < v) (ht : 0 < t)
    (θ : ℝ) :
    ∫ u in (-(v * t))..(v * t),
        Complex.exp (θ * u * Complex.I) * (telegraphKernel μ v t u : ℂ) =
      Complex.exp (-((μ : ℂ) * t)) * ∑' m : ℕ,
        (((((μ : ℂ) ^ 2 - ((θ : ℂ) * v) ^ 2) ^ m - (-(((θ : ℂ) * v) ^ 2)) ^ m) *
            (t : ℂ) ^ (2 * m) / ((2 * m).factorial : ℂ)) +
          (μ : ℂ) * ((μ : ℂ) ^ 2 - ((θ : ℂ) * v) ^ 2) ^ m *
            (t : ℂ) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ)) := by
  rw [← (hasSum_integral_cexp_mul_telegraphKernel μ hv ht θ).tsum_eq, tsum_mul_left]

/-- Closed-form Fourier transform of `Real.telegraphKernel` on `[-(v * t), v * t]`
(`0 < v`, `0 < t`): whenever `R ^ 2 = μ ^ 2 - (θ * v) ^ 2` with `R ≠ 0`,
`∫ u in -(v*t)..(v*t), exp(θ u I) * telegraphKernel μ v t u =`
`exp(-(μ t)) * (cosh(t R) + μ / R * sinh(t R) - cos(θ v t))`. -/
theorem integral_cexp_mul_telegraphKernel (μ : ℝ) {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (θ : ℝ)
    {R : ℂ} (hR : R ^ 2 = (μ : ℂ) ^ 2 - ((θ : ℂ) * v) ^ 2) (hR0 : R ≠ 0) :
    ∫ u in (-(v * t))..(v * t),
        Complex.exp (θ * u * Complex.I) * (telegraphKernel μ v t u : ℂ) =
      Complex.exp (-((μ : ℂ) * t)) *
        (Complex.cosh (t * R) + (μ : ℂ) / R * Complex.sinh (t * R) -
          Complex.cos (θ * v * t)) := by
  have ha : 0 < v * t := mul_pos hv ht
  have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  have hR1_ne : R / v ≠ 0 := div_ne_zero hR0 hvC
  have hR1_sq : (R / v) ^ 2 = ((μ / v : ℝ) : ℂ) ^ 2 - (θ : ℂ) ^ 2 := by
    push_cast; rw [div_pow, hR]; field_simp [hvC]
  rw [integral_cexp_mul_telegraphKernel_eq_add μ hv.ne' t θ,
    integral_cexp_mul_besselI_zero_sqrt ha (μ / v) θ hR1_sq hR1_ne,
    integral_cexp_mul_besselI_one_div_sqrt ha (μ / v) θ hR1_sq,
    show ((v * t : ℝ) : ℂ) * (R / v) = (t : ℂ) * R by push_cast; field_simp [hvC],
    show (θ : ℂ) * ((v * t : ℝ) : ℂ) = (θ : ℂ) * v * t by push_cast; ring, Complex.sinh]
  field_simp [hvC, hR0]; ring

/-- Total interior mass of `Real.telegraphKernel` on `[-(v * t), v * t]` (`0 < v`, `0 < t`):
`∫ u in -(v * t)..(v * t), telegraphKernel μ v t u = 1 - exp(-(μ * t))`. -/
theorem integral_telegraphKernel (μ : ℝ) {v t : ℝ} (hv : 0 < v) (ht : 0 < t) :
    ∫ u in (-(v * t))..(v * t), telegraphKernel μ v t u = 1 - exp (-(μ * t)) := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  have hC := congrArg Complex.re
    (integral_cexp_mul_telegraphKernel μ hv ht 0 (R := (μ : ℂ)) (by simp)
      (Complex.ofReal_ne_zero.mpr hμ))
  have hlhs : (∫ u in (-(v * t))..(v * t),
        Complex.exp ((0 : ℝ) * u * Complex.I) * (telegraphKernel μ v t u : ℂ)).re =
      ∫ u in (-(v * t))..(v * t), telegraphKernel μ v t u := by
    have h1 : (fun u : ℝ ↦ Complex.exp ((0 : ℝ) * u * Complex.I) * (telegraphKernel μ v t u : ℂ)) =
        fun u : ℝ ↦ ((telegraphKernel μ v t u : ℝ) : ℂ) := by ext u; simp
    rw [h1, intervalIntegral.integral_ofReal, Complex.ofReal_re]
  rw [hlhs] at hC
  refine hC.trans ?_
  have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  rw [div_self hμC, one_mul, Complex.ofReal_zero, zero_mul, zero_mul, Complex.cos_zero,
    show -((μ : ℂ) * t) = ((-(μ * t) : ℝ) : ℂ) by push_cast; ring,
    show (t : ℂ) * μ = ((μ * t : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  have hre : (((exp (-(μ * t)) : ℝ) : ℂ) *
      (((cosh (μ * t) : ℝ) : ℂ) + ((sinh (μ * t) : ℝ) : ℂ) - 1)).re =
      exp (-(μ * t)) * (cosh (μ * t) + sinh (μ * t) - 1) := by norm_cast
  rw [hre, cosh_add_sinh, mul_sub, ← exp_add, neg_add_cancel, exp_zero, mul_one]

/-! ### 3. Smoothness and 1D telegraph PDE on the open forward light cone -/

private lemma isOpen_lightCone (v : ℝ) :
    IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ |p.2| < v * p.1} :=
  (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt (continuous_abs.comp continuous_snd) (continuous_const.mul continuous_fst))

private lemma sq_sub_sq_pos_of_mem_lightCone {v : ℝ} (hv : 0 < v) {p : ℝ × ℝ}
    (hp : p ∈ {q : ℝ × ℝ | 0 < q.1 ∧ |q.2| < v * q.1}) :
    0 < (v * p.1) ^ 2 - p.2 ^ 2 := by
  have hvt : 0 < v * p.1 := mul_pos hv hp.1
  nlinarith [sq_abs p.2, abs_nonneg p.2, hp.2, hvt]

private lemma contDiff_top_besselI_int (n : ℤ) : ContDiff ℝ ⊤ (besselI n) := by
  have heq : besselI n = fun x : ℝ ↦
      Complex.reCLM (Complex.besselI (n : ℂ) (Complex.ofRealCLM x)) :=
    funext fun x ↦ by simp
  rw [heq]
  exact Complex.reCLM.contDiff.comp
    (((Complex.analyticOnNhd_besselI_int n).contDiff.restrict_scalars ℝ).comp
      Complex.ofRealCLM.contDiff)

/-- On the open forward light cone `{p : ℝ × ℝ | 0 < p.1 ∧ |p.2| < v * p.1}` (`0 < v`),
`Function.uncurry (Real.telegraphKernel μ v)` is `C^∞`-smooth (`ContDiffOn ℝ ⊤`). -/
theorem contDiffOn_telegraphKernel (μ : ℝ) {v : ℝ} (hv : 0 < v) :
    ContDiffOn ℝ ⊤ (Function.uncurry (telegraphKernel μ v))
      {p : ℝ × ℝ | 0 < p.1 ∧ |p.2| < v * p.1} := by
  let Ω : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ |p.2| < v * p.1}
  have hS : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ (v * p.1) ^ 2 - p.2 ^ 2) Ω :=
    (by fun_prop : ContDiff ℝ ⊤ fun p : ℝ × ℝ ↦ (v * p.1) ^ 2 - p.2 ^ 2).contDiffOn
  have hr : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ √((v * p.1) ^ 2 - p.2 ^ 2)) Ω :=
    hS.sqrt fun p hp ↦ (sq_sub_sq_pos_of_mem_lightCone hv hp).ne'
  have hr_ne : ∀ p ∈ Ω, √((v * p.1) ^ 2 - p.2 ^ 2) ≠ 0 :=
    fun p hp ↦ (sqrt_pos.mpr (sq_sub_sq_pos_of_mem_lightCone hv hp)).ne'
  have hb0 : ContDiff ℝ ⊤ (besselI 0) := by simpa using contDiff_top_besselI_int 0
  have hb1 : ContDiff ℝ ⊤ (besselI 1) := by simpa using contDiff_top_besselI_int 1
  have hI0 : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ besselI 0 (μ / v * √((v * p.1) ^ 2 - p.2 ^ 2))) Ω :=
    hb0.comp_contDiffOn (contDiffOn_const.mul hr)
  have hI1 : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ besselI 1 (μ / v * √((v * p.1) ^ 2 - p.2 ^ 2))) Ω :=
    hb1.comp_contDiffOn (contDiffOn_const.mul hr)
  have hexp : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ exp (-(μ * p.1)) / (2 * v)) Ω :=
    (by fun_prop : ContDiff ℝ ⊤ fun p : ℝ × ℝ ↦ exp (-(μ * p.1)) / (2 * v)).contDiffOn
  have hlin : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ μ * v * p.1) Ω :=
    (by fun_prop : ContDiff ℝ ⊤ fun p : ℝ × ℝ ↦ μ * v * p.1).contDiffOn
  exact hexp.mul ((contDiffOn_const.mul hI0).add ((hlin.div hr hr_ne).mul hI1))

private lemma hasDerivAt_besselI_one_div (K : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun ρ : ℝ ↦ besselI 1 (K * ρ) / ρ)
      ((K * r * besselI 0 (K * r) - 2 * besselI 1 (K * r)) / r ^ 2) r := by
  have hd1 := (hasDerivAt_besselI_int 1 (K * r)).comp r
    (((hasDerivAt_id r).const_mul K).congr_deriv (mul_one K))
  have hrec := two_mul_self_mul_besselI 1 (K * r)
  simp only [show ((1 : ℤ) : ℝ) = 1 by norm_num, sub_self,
    show (1 : ℝ) + 1 = 2 by norm_num] at hd1 hrec
  refine (hd1.div (hasDerivAt_id r) hr).congr_deriv ?_
  simp only [id_eq, Function.comp_apply]
  field_simp [hr]; linarith [hrec]

private def coneBesselI0 (K v : ℝ) (q : ℝ × ℝ) : ℝ :=
  besselI 0 (K * √((v * q.1) ^ 2 - q.2 ^ 2))

private lemma klein_gordon_coneBesselI0 (K : ℝ) {v : ℝ} (hv : 0 < v) {p : ℝ × ℝ}
    (hp : p ∈ {q : ℝ × ℝ | 0 < q.1 ∧ |q.2| < v * q.1}) :
    partialFst (partialFst (coneBesselI0 K v)) p -
        v ^ 2 * partialSnd (partialSnd (coneBesselI0 K v)) p =
      (K * v) ^ 2 * coneBesselI0 K v p := by
  rcases p with ⟨t, u⟩
  let Ω : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1 ∧ |q.2| < v * q.1}
  have hΩ : IsOpen Ω := isOpen_lightCone v
  have hS_pos : 0 < (v * t) ^ 2 - u ^ 2 := sq_sub_sq_pos_of_mem_lightCone hv hp
  set R₀ : ℝ := √((v * t) ^ 2 - u ^ 2)
  have hr_pos : 0 < R₀ := sqrt_pos.mpr hS_pos
  have hr_sq : R₀ ^ 2 = (v * t) ^ 2 - u ^ 2 := sq_sqrt hS_pos.le
  have hev_t : {τ : ℝ | (τ, u) ∈ Ω} ∈ 𝓝 t :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
  have hd1_t_ev : (fun τ ↦ partialFst (coneBesselI0 K v) (τ, u)) =ᶠ[𝓝 t]
      fun τ ↦ K * v ^ 2 * τ *
        (besselI 1 (K * √((v * τ) ^ 2 - u ^ 2)) / √((v * τ) ^ 2 - u ^ 2)) := by
    filter_upwards [hev_t] with τ hτ
    have hτ1 : 0 < τ := hτ.1
    have hτ2 : |u| < |v| * τ := by rw [abs_of_pos hv]; exact hτ.2
    dsimp only [partialFst, coneBesselI0]
    rw [(hasDerivAt_besselI_zero_sqrt_cone K hv.ne' hτ1 hτ2).deriv]
    ring
  have hr_deriv_t : HasDerivAt (fun τ ↦ √((v * τ) ^ 2 - u ^ 2)) (v ^ 2 * t / R₀) t := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ v * τ) v t := by simpa using (hasDerivAt_id t).const_mul v
    have hq : HasDerivAt (fun τ : ℝ ↦ (v * τ) ^ 2 - u ^ 2) (2 * v ^ 2 * t) t :=
      (hlin.pow 2 |>.sub_const (u ^ 2)).congr_deriv (by ring)
    exact (hq.sqrt hS_pos.ne').congr_deriv (by
      have hr0 : √((v * t) ^ 2 - u ^ 2) ≠ 0 := hr_pos.ne'
      change _ = v ^ 2 * t / √((v * t) ^ 2 - u ^ 2)
      field_simp [hr0])
  have hψ_t := (hasDerivAt_besselI_one_div K hr_pos.ne').comp t hr_deriv_t
  have hd2_t := ((hasDerivAt_id t).const_mul (K * v ^ 2) |>.congr_deriv (mul_one _)).mul hψ_t
  have hW_tt : partialFst (partialFst (coneBesselI0 K v)) (t, u) =
      K * v ^ 2 * (besselI 1 (K * R₀) / R₀) +
        K * v ^ 4 * t ^ 2 * (K * R₀ * besselI 0 (K * R₀) - 2 * besselI 1 (K * R₀)) / R₀ ^ 3 := by
    rw [partialFst_def, (hd2_t.congr_of_eventuallyEq hd1_t_ev).deriv]
    dsimp only [Function.comp_apply, id_eq]; ring
  have hev_u : {x : ℝ | (t, x) ∈ Ω} ∈ 𝓝 u :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
  have hr_deriv_u_at : ∀ {x : ℝ}, (t, x) ∈ Ω →
      HasDerivAt (fun y ↦ √((v * t) ^ 2 - y ^ 2)) (-x / √((v * t) ^ 2 - x ^ 2)) x :=
    fun {x} hx ↦ by
      have hSx : 0 < (v * t) ^ 2 - x ^ 2 := sq_sub_sq_pos_of_mem_lightCone hv hx
      have hrx : √((v * t) ^ 2 - x ^ 2) ≠ 0 := (sqrt_pos.mpr hSx).ne'
      have hq : HasDerivAt (fun y : ℝ ↦ (v * t) ^ 2 - y ^ 2) (-(2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_sub ((v * t) ^ 2)
      exact (hq.sqrt hSx.ne').congr_deriv (by field_simp [hrx])
  have hd1_u_ev : (fun x ↦ partialSnd (coneBesselI0 K v) (t, x)) =ᶠ[𝓝 u]
      fun x ↦ -K * x *
        (besselI 1 (K * √((v * t) ^ 2 - x ^ 2)) / √((v * t) ^ 2 - x ^ 2)) := by
    filter_upwards [hev_u] with x hx
    dsimp only [partialSnd, coneBesselI0]
    exact (((hasDerivAt_besselI_zero _).comp x ((hr_deriv_u_at hx).const_mul K)).deriv).trans
      (by ring)
  have hψ_u := (hasDerivAt_besselI_one_div K hr_pos.ne').comp u (hr_deriv_u_at hp)
  have hd2_u := ((hasDerivAt_id u).const_mul (-K) |>.congr_deriv (mul_one _)).mul hψ_u
  have hW_uu : partialSnd (partialSnd (coneBesselI0 K v)) (t, u) =
      -K * (besselI 1 (K * R₀) / R₀) +
        K * u ^ 2 * (K * R₀ * besselI 0 (K * R₀) - 2 * besselI 1 (K * R₀)) / R₀ ^ 3 := by
    rw [partialSnd_def, (hd2_u.congr_of_eventuallyEq hd1_u_ev).deriv]
    dsimp only [Function.comp_apply, id_eq]; ring
  rw [hW_tt, hW_uu]
  change _ = (K * v) ^ 2 * besselI 0 (K * R₀)
  have hr0 : R₀ ≠ 0 := hr_pos.ne'
  field_simp [hr0]
  rw [show R₀ ^ 3 = R₀ ^ 2 * R₀ by ring, hr_sq]
  ring

private lemma partialFst_const_mul (c : ℝ) (G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialFst (fun q ↦ c * G q) p = c * partialFst G p := partialFst_const_smul c G p

private lemma partialSnd_const_mul (c : ℝ) (G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialSnd (fun q ↦ c * G q) p = c * partialSnd G p := partialSnd_const_smul c G p

private lemma contDiffOn_top_partialFst {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ ⊤ F Ω) : ContDiffOn ℝ ⊤ (partialFst F) Ω :=
  ((show (⊤ : WithTop ℕ∞) + 1 = ⊤ from rfl) ▸ hF).partialFst hΩ

private lemma contDiffOn_top_partialSnd {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ ⊤ F Ω) : ContDiffOn ℝ ⊤ (partialSnd F) Ω :=
  ((show (⊤ : WithTop ℕ∞) + 1 = ⊤ from rfl) ▸ hF).partialSnd hΩ

private def telegraphOp (μ v : ℝ) (G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialFst (partialFst G) p + 2 * μ * partialFst G p - v ^ 2 * partialSnd (partialSnd G) p

private lemma telegraphOp_linear {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (μ v a b : ℝ)
    {A B : ℝ × ℝ → ℝ} (hA : ContDiffOn ℝ ⊤ A Ω) (hB : ContDiffOn ℝ ⊤ B Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    telegraphOp μ v (fun q ↦ a * A q + b * B q) p =
      a * telegraphOp μ v A p + b * telegraphOp μ v B p := by
  have hA1 := contDiffOn_top_partialFst hΩ hA
  have hB1 := contDiffOn_top_partialFst hΩ hB
  have hAs1 := contDiffOn_top_partialSnd hΩ hA
  have hBs1 := contDiffOn_top_partialSnd hΩ hB
  have hf1 : EqOn (partialFst fun q ↦ a * A q + b * B q)
      (fun q ↦ a * partialFst A q + b * partialFst B q) Ω := fun q hq ↦ by
    rw [ContDiffOn.partialFst_add ((contDiffOn_const.mul hA).of_le le_top)
      ((contDiffOn_const.mul hB).of_le le_top) hΩ hq, partialFst_const_mul, partialFst_const_mul]
  have hf2 : partialFst (partialFst fun q ↦ a * A q + b * B q) p =
      a * partialFst (partialFst A) p + b * partialFst (partialFst B) p := by
    rw [partialFst_congrOn hΩ hp hf1,
      ContDiffOn.partialFst_add ((contDiffOn_const.mul hA1).of_le le_top)
        ((contDiffOn_const.mul hB1).of_le le_top) hΩ hp,
      partialFst_const_mul, partialFst_const_mul]
  have hs1 : EqOn (partialSnd fun q ↦ a * A q + b * B q)
      (fun q ↦ a * partialSnd A q + b * partialSnd B q) Ω := fun q hq ↦ by
    rw [ContDiffOn.partialSnd_add ((contDiffOn_const.mul hA).of_le le_top)
      ((contDiffOn_const.mul hB).of_le le_top) hΩ hq, partialSnd_const_mul, partialSnd_const_mul]
  have hs2 : partialSnd (partialSnd fun q ↦ a * A q + b * B q) p =
      a * partialSnd (partialSnd A) p + b * partialSnd (partialSnd B) p := by
    rw [partialSnd_congrOn hΩ hp hs1,
      ContDiffOn.partialSnd_add ((contDiffOn_const.mul hAs1).of_le le_top)
        ((contDiffOn_const.mul hBs1).of_le le_top) hΩ hp,
      partialSnd_const_mul, partialSnd_const_mul]
  dsimp only [telegraphOp]
  rw [hf2, hf1 hp, hs2]; ring

/-- Inside the open forward light cone `0 < t`, `|u| < v * t` (`0 < v`), `Real.telegraphKernel μ v`
satisfies the one-dimensional telegraph equation `∂_tt f + 2 μ ∂_t f - v^2 ∂_uu f = 0`. -/
theorem telegraphKernel_pde (μ : ℝ) {v t u : ℝ} (hv : 0 < v) (ht : 0 < t) (hu : |u| < v * t) :
    deriv (deriv (fun τ ↦ telegraphKernel μ v τ u)) t +
      2 * μ * deriv (fun τ ↦ telegraphKernel μ v τ u) t -
      v ^ 2 * deriv (deriv (telegraphKernel μ v t)) u = 0 := by
  let Ω : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ |p.2| < v * p.1}
  have hΩ : IsOpen Ω := isOpen_lightCone v
  have hp : (t, u) ∈ Ω := ⟨ht, hu⟩
  let W : ℝ × ℝ → ℝ := coneBesselI0 (μ / v) v
  let E : ℝ × ℝ → ℝ := fun q ↦ exp (-(μ * q.1))
  let F : ℝ × ℝ → ℝ := fun q ↦ E q * W q
  have hS : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ (v * q.1) ^ 2 - q.2 ^ 2) Ω :=
    (by fun_prop : ContDiff ℝ ⊤ fun q : ℝ × ℝ ↦ (v * q.1) ^ 2 - q.2 ^ 2).contDiffOn
  have hr : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ √((v * q.1) ^ 2 - q.2 ^ 2)) Ω :=
    hS.sqrt fun q hq ↦ (sq_sub_sq_pos_of_mem_lightCone hv hq).ne'
  have hb0 : ContDiff ℝ ⊤ (besselI 0) := by simpa using contDiff_top_besselI_int 0
  have hW_sm : ContDiffOn ℝ ⊤ W Ω := hb0.comp_contDiffOn (contDiffOn_const.mul hr)
  have hE_sm : ContDiffOn ℝ ⊤ E Ω := (by fun_prop : ContDiff ℝ ⊤ E).contDiffOn
  have hF_sm : ContDiffOn ℝ ⊤ F Ω := hE_sm.mul hW_sm
  have hE_fst (q : ℝ × ℝ) : partialFst E q = -μ * E q := by
    dsimp only [partialFst, E]
    have hlin : HasDerivAt (fun τ : ℝ ↦ -(μ * τ)) (-μ) q.1 :=
      (((hasDerivAt_id q.1).const_mul (-μ)).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ by simp only [id_eq]; ring)).congr_deriv (mul_one _)
    exact (hlin.exp.congr_deriv (mul_comm _ _)).deriv
  have hF_fst_eq : EqOn (partialFst F) (fun q ↦ E q * (partialFst W q - μ * W q)) Ω :=
    fun q hq ↦ by
      rw [ContDiffOn.partialFst_mul (hE_sm.of_le le_top) (hW_sm.of_le le_top) hΩ hq, hE_fst q]; ring
  have hW_fst_sm := contDiffOn_top_partialFst hΩ hW_sm
  have hF_tt_eq : ∀ q ∈ Ω, partialFst (partialFst F) q =
      E q * (partialFst (partialFst W) q - 2 * μ * partialFst W q + μ ^ 2 * W q) :=
    fun q hq ↦ by
      rw [partialFst_congrOn hΩ hq hF_fst_eq,
        ContDiffOn.partialFst_mul (hE_sm.of_le le_top)
          ((hW_fst_sm.sub (contDiffOn_const.mul hW_sm)).of_le le_top) hΩ hq,
        hE_fst q,
        ContDiffOn.partialFst_sub (hW_fst_sm.of_le le_top)
          ((contDiffOn_const.mul hW_sm).of_le le_top) hΩ hq,
        partialFst_const_mul]
      ring
  have hF_snd_eq : EqOn (partialSnd F) (fun q ↦ E q * partialSnd W q) Ω := fun q _ ↦
    partialSnd_const_mul (exp (-(μ * q.1))) W q
  have hLF : ∀ q ∈ Ω, telegraphOp μ v F q = 0 := fun q hq ↦ by
    have hkg := klein_gordon_coneBesselI0 (μ / v) hv hq
    rw [div_mul_cancel₀ μ hv.ne'] at hkg
    dsimp only [telegraphOp]
    have h_uu : partialSnd (partialSnd F) q = E q * partialSnd (partialSnd W) q := by
      rw [partialSnd_congrOn hΩ hq hF_snd_eq]
      exact partialSnd_comp_fst_smul (fun τ ↦ exp (-(μ * τ))) (partialSnd W) q
    rw [hF_tt_eq q hq, hF_fst_eq hq, h_uu]
    change E q * (partialFst (partialFst W) q - 2 * μ * partialFst W q + μ ^ 2 * W q) +
      2 * μ * (E q * (partialFst W q - μ * W q)) -
      v ^ 2 * (E q * partialSnd (partialSnd W) q) = 0
    linear_combination E q * hkg
  have hK_eq : EqOn (Function.uncurry (telegraphKernel μ v))
      (fun q ↦ (1 / (2 * v)) * partialFst F q + (μ / v) * F q) Ω := fun ⟨τ, x⟩ ⟨hτ, hx⟩ ↦ by
    have hx' : |x| < |v| * τ := by rw [abs_of_pos hv]; exact hx
    have hdW := (hasDerivAt_besselI_zero_sqrt_cone (μ / v) hv.ne' hτ hx').deriv
    have hWf : partialFst W (τ, x) =
        (μ * v * τ / √((v * τ) ^ 2 - x ^ 2)) *
          besselI 1 ((μ / v) * √((v * τ) ^ 2 - x ^ 2)) := by
      dsimp only [partialFst, W, coneBesselI0]; rw [hdW]; congr 1; field_simp [hv.ne']
    have hFx := hF_fst_eq (show (τ, x) ∈ Ω from ⟨hτ, hx⟩)
    dsimp only [Function.uncurry] at hFx ⊢
    rw [hFx, hWf]; dsimp only [F, E, W, coneBesselI0]; rw [telegraphKernel_def]
    field_simp [hv.ne']; ring
  have hF1 := contDiffOn_top_partialFst hΩ hF_sm
  have hF2 := contDiffOn_top_partialFst hΩ hF1
  have hFs1 := contDiffOn_top_partialSnd hΩ hF_sm
  have hFs2 := contDiffOn_top_partialSnd hΩ hFs1
  have hschwarz : partialFst (partialSnd (partialSnd F)) (t, u) =
      partialSnd (partialSnd (partialFst F)) (t, u) := by
    rw [partialFst_partialSnd_eq_partialSnd_partialFst hΩ (hFs1.of_le le_top) hp,
      partialSnd_congrOn hΩ hp fun q hq ↦
        partialFst_partialSnd_eq_partialSnd_partialFst hΩ (hF_sm.of_le le_top) hq]
  have hLF_fst : telegraphOp μ v (partialFst F) (t, u) = 0 := by
    have h0 : partialFst (telegraphOp μ v F) (t, u) = 0 := by
      rw [partialFst_congrOn hΩ hp fun q hq ↦ hLF q hq]; simp
    have hexp_L : partialFst (telegraphOp μ v F) (t, u) =
        telegraphOp μ v (partialFst F) (t, u) := by
      change partialFst (fun q ↦ partialFst (partialFst F) q + 2 * μ * partialFst F q -
          v ^ 2 * partialSnd (partialSnd F) q) (t, u) =
        partialFst (partialFst (partialFst F)) (t, u) + 2 * μ * partialFst (partialFst F) (t, u) -
          v ^ 2 * partialSnd (partialSnd (partialFst F)) (t, u)
      rw [ContDiffOn.partialFst_sub
          ((hF2.add (contDiffOn_const.mul hF1)).of_le le_top)
          ((contDiffOn_const.mul hFs2).of_le le_top) hΩ hp,
        ContDiffOn.partialFst_add (hF2.of_le le_top)
          ((contDiffOn_const.mul hF1).of_le le_top) hΩ hp,
        partialFst_const_mul, partialFst_const_mul, hschwarz]
    linarith
  let G : ℝ × ℝ → ℝ := fun q ↦ (1 / (2 * v)) * partialFst F q + (μ / v) * F q
  have hG_eq : telegraphOp μ v (Function.uncurry (telegraphKernel μ v)) (t, u) =
      telegraphOp μ v G (t, u) := by
    have h1 : EqOn (partialFst (Function.uncurry (telegraphKernel μ v))) (partialFst G) Ω :=
      fun q hq ↦ partialFst_congrOn hΩ hq hK_eq
    have hs1 : EqOn (partialSnd (Function.uncurry (telegraphKernel μ v))) (partialSnd G) Ω :=
      fun q hq ↦ partialSnd_congrOn hΩ hq hK_eq
    dsimp only [telegraphOp]
    rw [partialFst_congrOn hΩ hp h1, h1 hp, partialSnd_congrOn hΩ hp hs1]
  change telegraphOp μ v (Function.uncurry (telegraphKernel μ v)) (t, u) = 0
  rw [hG_eq, telegraphOp_linear hΩ μ v (1 / (2 * v)) (μ / v) hF1 hF_sm hp, hLF_fst, hLF (t, u) hp]
  ring

/-- Combined smoothness and PDE theorem: on the open forward light cone
`{p : ℝ × ℝ | 0 < p.1 ∧ |p.2| < v * p.1}` (`0 < v`), `Real.telegraphKernel μ v` is `C^∞` and
satisfies `∂_tt f + 2 μ ∂_t f - v^2 ∂_uu f = 0`. -/
theorem telegraphKernel_solves_pde (μ : ℝ) {v : ℝ} (hv : 0 < v) :
    ContDiffOn ℝ ⊤ (Function.uncurry (telegraphKernel μ v))
        {p : ℝ × ℝ | 0 < p.1 ∧ |p.2| < v * p.1} ∧
      ∀ t u : ℝ, 0 < t → |u| < v * t →
        deriv (deriv (fun τ ↦ telegraphKernel μ v τ u)) t +
          2 * μ * deriv (fun τ ↦ telegraphKernel μ v τ u) t -
          v ^ 2 * deriv (deriv (telegraphKernel μ v t)) u = 0 :=
  ⟨contDiffOn_telegraphKernel μ hv, fun _ _ ht hu ↦ telegraphKernel_pde μ hv ht hu⟩

/-! ### 4. Concrete witnesses -/

/-- Concrete positive witness for `Real.telegraphKernel` at `μ = 1, v = 1, t = 1, u = 0`. -/
theorem telegraphKernel_one_one_one_zero_pos : 0 < telegraphKernel 1 1 1 0 :=
  telegraphKernel_pos zero_lt_one zero_lt_one zero_lt_one (by norm_num)

/-- Concrete positive interior mass witness at `μ = 1, v = 1, t = 1` versus vanishing mass at
`μ = 0`. -/
theorem integral_telegraphKernel_one_one_one :
    ∫ u in (-1 : ℝ)..1, telegraphKernel 1 1 1 u = 1 - exp (-1) ∧
      ∫ u in (-1 : ℝ)..1, telegraphKernel 0 1 1 u = 0 := by
  exact ⟨by simpa using integral_telegraphKernel 1 zero_lt_one zero_lt_one, by simp⟩

end Real

end
