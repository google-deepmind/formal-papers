module

public import PaperLib.Analysis.Fourier.KontorovichLebedev.WeightedBessel
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ImaginaryOrder
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind

import PaperLib.Analysis.CylinderFunction.OrderAsymptotics
import PaperLib.Analysis.Fourier.KontorovichLebedev.HankelRemainder
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Complex-Order Macdonald Function, Sectorial Contour Decay, and Olenko's Bound

Analytic theory of Macdonald's modified Bessel function of the second kind
`PaperLib.Complex.besselKComplex ν z` for arbitrary complex order `ν ∈ ℂ` and right half-plane
argument `0 < z.re`, together with the sectorial contour-shift decay bound for `Real.besselKImag`
and Olenko's weighted Bessel supremum bound:

1. **Schläfli's integral, domination, specializations, and symmetries**:
   `PaperLib.Complex.besselKComplex`, `PaperLib.Complex.integrableOn_cexp_neg_mul_cosh_mul_cosh`,
   `PaperLib.Complex.norm_besselKComplex_le_besselK_re`, `PaperLib.Complex.besselKComplex_ofReal`,
   `PaperLib.Complex.besselKComplex_I_mul_ofReal`, `PaperLib.Complex.besselKComplex_neg_left`, and
   `PaperLib.Complex.besselKComplex_star`.
2. **Contiguous recurrence and imaginary-part relation**:
   `PaperLib.Complex.besselKComplex_add_one_sub_besselKComplex_sub_one` proved by integration by
   parts on `(0, ∞)` and `PaperLib.Complex.mul_besselKImag_eq_mul_im_besselKComplex_one_add`.
3. **Entireness in order and holomorphy in argument**:
   `PaperLib.Complex.differentiable_besselKComplex_order` and
   `PaperLib.Complex.differentiableOn_besselKComplex_right`.
4. **Macdonald's connection formula by analytic continuation**:
   `PaperLib.Complex.two_mul_sin_pi_mul_besselKComplex` and
   `PaperLib.Complex.besselKImag_eq_sub_besselI`.
5. **Sectorial contour-shift decay and Olenko's weighted Bessel bound**:
   `PaperLib.Real.abs_besselKImag_le_exp_neg_mul_besselK_zero` via Cauchy's integral theorem on
   rectangles, and unconditional cases of Olenko's weighted Bessel bound on `(0, 1 / 2]` and at
   `ν = 1`.

## Main declarations

* `PaperLib.Complex.besselKComplex`, `PaperLib.Complex.besselKComplex_def`,
  `PaperLib.Complex.integrableOn_cexp_neg_mul_cosh_mul_cosh`,
  `PaperLib.Complex.norm_besselKComplex_le_besselK_re`, `PaperLib.Complex.besselKComplex_ofReal`,
  `PaperLib.Complex.besselKComplex_I_mul_ofReal`, `PaperLib.Complex.besselKComplex_neg_left`,
  `PaperLib.Complex.besselKComplex_star`.
* `PaperLib.Complex.besselKComplex_add_one_sub_besselKComplex_sub_one`,
  `PaperLib.Complex.mul_besselKImag_eq_mul_im_besselKComplex_one_add`.
* `PaperLib.Complex.differentiable_besselKComplex_order`,
  `PaperLib.Complex.differentiableOn_besselKComplex_right`.
* `PaperLib.Complex.two_mul_sin_pi_mul_besselKComplex`,
  `PaperLib.Complex.besselKImag_eq_sub_besselI`.
* `PaperLib.Real.abs_besselKImag_le_exp_neg_mul_besselK_zero`,
  `PaperLib.Real.olenkoWeightedBesselBound_of_mem_Ioc_half`,
  `PaperLib.Real.olenkoWeightedBesselBound_one`.

## References

* S. Yakubovich, *Upper bounds and asymptotic expansion for Macdonald's function and the
  summability of the Kontorovich-Lebedev integrals*, arXiv:2211.03435 (2022) (source licensed
  under CC0 1.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real

namespace PaperLib.Complex

open _root_.Complex

/-! ### 1. Definition, integrability, norm domination, specializations, and symmetries -/

/-- Macdonald's modified Bessel function of the second kind of complex order `ν` and right
half-plane argument `z`, defined by Schläfli's hyperbolic integral
`K_ν(z) = ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * Real.cosh t) * Complex.cosh (ν * t)`. -/
@[pp_nodot]
def besselKComplex (ν z : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * Real.cosh t) * Complex.cosh (ν * t)

/-- Unfolds `PaperLib.Complex.besselKComplex` to Schläfli's integral on `(0, ∞)`. -/
theorem besselKComplex_def (ν z : ℂ) :
    besselKComplex ν z =
      ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * Real.cosh t) * Complex.cosh (ν * t) := by rfl

private lemma norm_cexp_neg_mul_cosh (z : ℂ) (t : ℝ) :
    ‖Complex.exp (-z * Real.cosh t)‖ = Real.exp (-z.re * Real.cosh t) := by
  rw [norm_exp]
  congr 1
  simp [neg_mul]

private lemma norm_ccosh_mul_ofReal_le (ν : ℂ) (t : ℝ) :
    ‖Complex.cosh (ν * t)‖ ≤ Real.cosh (|ν.re| * t) := by
  have hre_pos : (ν * (t : ℂ)).re = ν.re * t := by simp
  have hre_neg : (-(ν * (t : ℂ))).re = -ν.re * t := by simp
  have hexp_eq : Real.exp (ν.re * t) + Real.exp (-ν.re * t) =
      Real.exp (|ν.re| * t) + Real.exp (-(|ν.re| * t)) := by
    rcases le_or_gt 0 ν.re with h | h
    · rw [abs_of_nonneg h]; simp only [neg_mul]
    · rw [abs_of_neg h, neg_mul, neg_neg, add_comm]
  rw [Complex.cosh, norm_div, RCLike.norm_ofNat, Real.cosh_eq, ← hexp_eq]
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  calc ‖Complex.exp (ν * t) + Complex.exp (-(ν * t))‖
      ≤ ‖Complex.exp (ν * t)‖ + ‖Complex.exp (-(ν * t))‖ := norm_add_le _ _
    _ = Real.exp (ν.re * t) + Real.exp (-ν.re * t) := by rw [norm_exp, norm_exp, hre_pos, hre_neg]

private lemma norm_csinh_mul_ofReal_le (ν : ℂ) (t : ℝ) :
    ‖Complex.sinh (ν * t)‖ ≤ Real.cosh (|ν.re| * t) := by
  have hre_pos : (ν * (t : ℂ)).re = ν.re * t := by simp
  have hre_neg : (-(ν * (t : ℂ))).re = -ν.re * t := by simp
  have hexp_eq : Real.exp (ν.re * t) + Real.exp (-ν.re * t) =
      Real.exp (|ν.re| * t) + Real.exp (-(|ν.re| * t)) := by
    rcases le_or_gt 0 ν.re with h | h
    · rw [abs_of_nonneg h]; simp only [neg_mul]
    · rw [abs_of_neg h, neg_mul, neg_neg, add_comm]
  rw [Complex.sinh, norm_div, RCLike.norm_ofNat, Real.cosh_eq, ← hexp_eq]
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  calc ‖Complex.exp (ν * t) - Complex.exp (-(ν * t))‖
      ≤ ‖Complex.exp (ν * t)‖ + ‖Complex.exp (-(ν * t))‖ := norm_sub_le _ _
    _ = Real.exp (ν.re * t) + Real.exp (-ν.re * t) := by rw [norm_exp, norm_exp, hre_pos, hre_neg]

private lemma norm_integrand_besselKComplex_le (ν z : ℂ) (t : ℝ) :
    ‖Complex.exp (-z * Real.cosh t) * Complex.cosh (ν * t)‖ ≤
      Real.exp (-z.re * Real.cosh t) * Real.cosh (|ν.re| * t) := by
  rw [norm_mul, norm_cexp_neg_mul_cosh]
  exact mul_le_mul_of_nonneg_left (norm_ccosh_mul_ofReal_le ν t) (Real.exp_pos _).le

/-- For `0 < z.re`, Schläfli's complex integrand
`t ↦ Complex.exp (-z * Real.cosh t) * Complex.cosh (ν * t)` is integrable on `(0, ∞)`. -/
theorem integrableOn_cexp_neg_mul_cosh_mul_cosh {ν z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * Real.cosh t) * Complex.cosh (ν * t)) (Ioi 0) := by
  refine (Real.integrableOn_exp_neg_mul_cosh_mul_cosh |ν.re| hz).mono' (by fun_prop) ?_
  exact Eventually.of_forall fun t ↦ norm_integrand_besselKComplex_le ν z t

/-- Uniform norm domination by the real-order Macdonald function: for `0 < z.re`,
`‖PaperLib.Complex.besselKComplex ν z‖ ≤ Real.besselK |ν.re| z.re`. -/
theorem norm_besselKComplex_le_besselK_re {ν z : ℂ} (hz : 0 < z.re) :
    ‖besselKComplex ν z‖ ≤ Real.besselK |ν.re| z.re := by
  rw [besselKComplex_def, Real.besselK_def]
  calc ‖∫ t in Ioi (0 : ℝ), Complex.exp (-z * Real.cosh t) * Complex.cosh (ν * t)‖
      ≤ ∫ t in Ioi (0 : ℝ), ‖Complex.exp (-z * Real.cosh t) * Complex.cosh (ν * t)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-z.re * Real.cosh t) * Real.cosh (|ν.re| * t) :=
        setIntegral_mono_on (integrableOn_cexp_neg_mul_cosh_mul_cosh hz).norm
          (Real.integrableOn_exp_neg_mul_cosh_mul_cosh |ν.re| hz) measurableSet_Ioi
          fun t _ ↦ norm_integrand_besselKComplex_le ν z t

/-- Real-order and positive-argument specialization: for `ν : ℝ` and `0 < x`,
`PaperLib.Complex.besselKComplex ν x = (Real.besselK ν x : ℂ)`. -/
theorem besselKComplex_ofReal (ν : ℝ) {x : ℝ} (_hx : 0 < x) :
    besselKComplex ν x = (Real.besselK ν x : ℂ) := by
  rw [besselKComplex_def, Real.besselK_def]
  change ∫ t in Ioi (0 : ℝ), _ = RCLike.ofReal (∫ t in Ioi (0 : ℝ), _)
  rw [← integral_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp

/-- Purely imaginary order specialization: for `τ : ℝ` and `0 < x`,
`PaperLib.Complex.besselKComplex (Complex.I * τ) x = (Real.besselKImag τ x : ℂ)`. -/
theorem besselKComplex_I_mul_ofReal (τ : ℝ) {x : ℝ} (_hx : 0 < x) :
    besselKComplex (I * τ) x = (Real.besselKImag τ x : ℂ) := by
  rw [besselKComplex_def, Real.besselKImag_def]
  change ∫ t in Ioi (0 : ℝ), _ = RCLike.ofReal (∫ t in Ioi (0 : ℝ), _)
  rw [← integral_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hcosh : Complex.cosh (I * (τ : ℂ) * (t : ℂ)) = (Real.cos (τ * t) : ℂ) := by
    have hmul : I * (τ : ℂ) * (t : ℂ) = ((τ * t : ℝ) : ℂ) * I := by push_cast; ring
    rw [hmul, Complex.cosh_mul_I, Complex.ofReal_cos]
  rw [hcosh]
  simp

/-- Order parity `PaperLib.Complex.besselKComplex (-ν) z = PaperLib.Complex.besselKComplex ν z`
for all `ν, z : ℂ`. -/
@[simp, grind =]
theorem besselKComplex_neg_left (ν z : ℂ) : besselKComplex (-ν) z = besselKComplex ν z := by
  simp only [besselKComplex_def, neg_mul, Complex.cosh_neg]

/-- Schwarz reflection symmetry
`PaperLib.Complex.besselKComplex (star ν) (star z) = star (PaperLib.Complex.besselKComplex ν z)`
for all `ν, z : ℂ`. -/
theorem besselKComplex_star (ν z : ℂ) :
    besselKComplex (star ν) (star z) = star (besselKComplex ν z) := by
  rw [besselKComplex_def, besselKComplex_def]
  simp only [← starRingEnd_apply, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  change Complex.exp (-starRingEnd ℂ z * Real.cosh t) * Complex.cosh (starRingEnd ℂ ν * t) =
    starRingEnd ℂ (Complex.exp (-z * Real.cosh t) * Complex.cosh (ν * t))
  rw [map_mul, ← Complex.exp_conj, ← Complex.cosh_conj, map_mul, map_neg, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal]

/-! ### 2. Contiguous recurrence and imaginary-part relation -/

private lemma exp_neg_mul_cosh_mul_cosh_tendsto_zero {ν z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun t : ℝ ↦ Real.exp (-z.re * Real.cosh t) * Real.cosh (|ν.re| * t))
      atTop (𝓝 0) := by
  set a : ℝ := |ν.re| + 1
  have ha : 0 < a := by positivity
  set M : ℝ := Real.log (2 * a / z.re)
  have hexpM : (z.re / 2) * Real.exp M = a := by
    rw [Real.exp_log (by positivity)]; field_simp [hz.ne']
  set C : ℝ := Real.exp (a * (M - 1))
  have hlim : Tendsto (fun t : ℝ ↦ C * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Filter.Tendsto.const_mul C Real.tendsto_exp_neg_atTop_nhds_zero
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t (ht : 0 ≤ t)
  have hcosh1 : Real.cosh (|ν.re| * t) ≤ Real.exp (|ν.re| * t) := by
    rw [Real.cosh_eq]
    have hle : Real.exp (-(|ν.re| * t)) ≤ Real.exp (|ν.re| * t) :=
      Real.exp_le_exp.mpr (by linarith [mul_nonneg (abs_nonneg ν.re) ht])
    linarith
  have hcosh2 : Real.exp t ≤ 2 * Real.cosh t := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)]
  have hlin : a * (1 + t - M) ≤ z.re * Real.cosh t := by
    have h1 : 1 + (t - M) ≤ Real.exp (t - M) := by linarith [Real.add_one_le_exp (t - M)]
    have h2 : a * (1 + t - M) ≤ a * (Real.exp t / Real.exp M) := by
      rw [Real.exp_sub] at h1
      exact mul_le_mul_of_nonneg_left (by linarith) ha.le
    have h3 : a * (Real.exp t / Real.exp M) = (z.re / 2) * Real.exp t := by
      rw [← hexpM]; field_simp [(Real.exp_pos M).ne']
    have h4 : (z.re / 2) * Real.exp t ≤ z.re * Real.cosh t := by nlinarith
    linarith
  calc Real.exp (-z.re * Real.cosh t) * Real.cosh (|ν.re| * t)
      ≤ Real.exp (-z.re * Real.cosh t) * Real.exp (|ν.re| * t) :=
        mul_le_mul_of_nonneg_left hcosh1 (Real.exp_pos _).le
    _ = Real.exp (-z.re * Real.cosh t + |ν.re| * t) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (a * (M - 1) + -t) :=
        Real.exp_le_exp.mpr (by dsimp [a] at hlin ⊢; linarith)
    _ = C * Real.exp (-t) := Real.exp_add _ _

/-- **Contiguous recurrence for `PaperLib.Complex.besselKComplex`**: for `ν, z : ℂ` with
`0 < z.re`, `K_{ν + 1}(z) - K_{ν - 1}(z) = (2 * ν / z) * K_ν(z)`, proved by integration by parts
on `(0, ∞)`. -/
theorem besselKComplex_add_one_sub_besselKComplex_sub_one {ν z : ℂ} (hz : 0 < z.re) :
    besselKComplex (ν + 1) z - besselKComplex (ν - 1) z = 2 * ν / z * besselKComplex ν z := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  let g : ℝ → ℂ := fun t ↦ Complex.exp (-z * Real.cosh t) * Complex.sinh (ν * t)
  let g' : ℝ → ℂ := fun t ↦
    ν * (Complex.exp (-z * Real.cosh t) * Complex.cosh (ν * t)) -
      (z / 2) * (Complex.exp (-z * Real.cosh t) * Complex.cosh ((ν + 1) * t) -
        Complex.exp (-z * Real.cosh t) * Complex.cosh ((ν - 1) * t))
  have h2sinh (t : ℝ) :
      2 * Complex.sinh t * Complex.sinh (ν * t) =
        Complex.cosh ((ν + 1) * t) - Complex.cosh ((ν - 1) * t) := by
    rw [show (ν + 1) * t = ν * t + t by ring, show (ν - 1) * t = ν * t - t by ring,
      Complex.cosh_add, Complex.cosh_sub]
    ring
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (g' t) t := by
    intro t _
    have hcosh_c : HasDerivAt (fun u : ℝ ↦ (Real.cosh u : ℂ)) (Real.sinh t : ℂ) t :=
      (Real.hasDerivAt_cosh t).ofReal_comp
    have h1 : HasDerivAt (fun u : ℝ ↦ Complex.exp (-z * Real.cosh u))
        ((-z * Real.sinh t) * Complex.exp (-z * Real.cosh t)) t := by
      have hc : HasDerivAt (fun u : ℝ ↦ -z * Real.cosh u) (-z * Real.sinh t) t :=
        (hcosh_c.const_mul (-z)).congr_deriv (by ring)
      exact hc.cexp.congr_deriv (by ring)
    have h2 : HasDerivAt (fun u : ℝ ↦ Complex.sinh (ν * u)) (ν * Complex.cosh (ν * t)) t := by
      have hu : HasDerivAt (fun u : ℝ ↦ ν * (u : ℂ)) ν t := by
        simpa using ((hasDerivAt_id t).ofReal_comp.const_mul ν)
      exact ((Complex.hasDerivAt_sinh (ν * t)).comp t hu).congr_deriv (mul_comm _ _)
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [g']
    rw [Complex.ofReal_sinh]
    linear_combination -(z / 2) * Complex.exp (-z * Real.cosh t) * h2sinh t
  have hg'_int : IntegrableOn g' (Ioi 0) :=
    ((integrableOn_cexp_neg_mul_cosh_mul_cosh hz).const_mul ν).sub
      (((integrableOn_cexp_neg_mul_cosh_mul_cosh hz).sub
        (integrableOn_cexp_neg_mul_cosh_mul_cosh hz)).const_mul (z / 2))
  have htop : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun t ↦ ?_) (exp_neg_mul_cosh_mul_cosh_tendsto_zero (ν := ν) hz)
    dsimp only [g]
    rw [norm_mul, norm_cexp_neg_mul_cosh]
    exact mul_le_mul_of_nonneg_left (norm_csinh_mul_ofReal_le ν t) (Real.exp_pos _).le
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hg'_int htop
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero] at hftc
  have heval : ∫ t in Ioi (0 : ℝ), g' t =
      ν * besselKComplex ν z - (z / 2) * (besselKComplex (ν + 1) z - besselKComplex (ν - 1) z) := by
    have hi1 : IntegrableOn (fun t ↦ ν * (Complex.exp (-z * Real.cosh t) * Complex.cosh (ν * t)))
        (Ioi 0) :=
      (integrableOn_cexp_neg_mul_cosh_mul_cosh hz).const_mul ν
    have hi2 : IntegrableOn (fun t ↦ (z / 2) *
        (Complex.exp (-z * Real.cosh t) * Complex.cosh ((ν + 1) * t) -
          Complex.exp (-z * Real.cosh t) * Complex.cosh ((ν - 1) * t))) (Ioi 0) :=
      ((integrableOn_cexp_neg_mul_cosh_mul_cosh hz).sub
        (integrableOn_cexp_neg_mul_cosh_mul_cosh hz)).const_mul (z / 2)
    dsimp only [g']
    rw [integral_sub hi1 hi2, integral_const_mul, integral_const_mul,
      integral_sub (integrableOn_cexp_neg_mul_cosh_mul_cosh hz)
        (integrableOn_cexp_neg_mul_cosh_mul_cosh hz),
      ← besselKComplex_def, ← besselKComplex_def, ← besselKComplex_def]
  rw [heval] at hftc
  field_simp [hz0]
  linear_combination -2 * hftc

/-- Imaginary-part recurrence relating `K_{i τ}(x)` and `K_{1 + i τ}(x)`: for `0 < x` and `τ : ℝ`,
`τ * Real.besselKImag τ x = x * (PaperLib.Complex.besselKComplex (1 + Complex.I * τ) x).im`. -/
theorem mul_besselKImag_eq_mul_im_besselKComplex_one_add {x τ : ℝ} (hx : 0 < x) :
    τ * Real.besselKImag τ x = x * (besselKComplex (1 + I * τ) x).im := by
  have hx0 : x ≠ 0 := hx.ne'
  have hrec := besselKComplex_add_one_sub_besselKComplex_sub_one
    (ν := I * τ) (z := (x : ℂ)) (by simpa using hx)
  have hplus : I * (τ : ℂ) + 1 = 1 + I * (τ : ℂ) := by ring
  have hminus : besselKComplex (I * (τ : ℂ) - 1) (x : ℂ) =
      star (besselKComplex (1 + I * (τ : ℂ)) (x : ℂ)) := by
    have hneg : I * (τ : ℂ) - 1 = -(star (1 + I * (τ : ℂ))) := by simp [sub_eq_add_neg]
    have hxstar : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
    rw [hneg, besselKComplex_neg_left]
    conv_lhs => rw [← hxstar]
    exact besselKComplex_star (1 + I * (τ : ℂ)) (x : ℂ)
  rw [hplus, hminus, besselKComplex_I_mul_ofReal τ hx] at hrec
  have hsub : besselKComplex (1 + I * (τ : ℂ)) x - star (besselKComplex (1 + I * (τ : ℂ)) x) =
      ((2 * (besselKComplex (1 + I * (τ : ℂ)) x).im : ℝ) : ℂ) * I :=
    Complex.sub_conj (besselKComplex (1 + I * (τ : ℂ)) x)
  rw [hsub] at hrec
  have him := congrArg Complex.im hrec
  have hmul_im : (2 * (I * (τ : ℂ)) / (x : ℂ) * (Real.besselKImag τ x : ℂ)).im =
      (2 * τ / x) * Real.besselKImag τ x := by
    have hrew : 2 * (I * (τ : ℂ)) / (x : ℂ) * (Real.besselKImag τ x : ℂ) =
        (((2 * τ / x) * Real.besselKImag τ x : ℝ) : ℂ) * I := by push_cast; ring
    rw [hrew, Complex.mul_I_im, Complex.ofReal_re]
  rw [hmul_im] at him
  simp only [mul_im, I_im, mul_one, I_re, mul_zero, add_zero, ofReal_im, ofReal_re] at him
  field_simp [hx0] at him
  linarith

/-! ### 3. Entireness in order and holomorphy in right half-plane argument -/

private lemma t_mul_ccosh_norm_le {ν ν₀ : ℂ} (hν : ν ∈ Metric.ball ν₀ 1) {t : ℝ} (ht : 0 < t) :
    t * ‖Complex.cosh (ν * t)‖ ≤ 2 * Real.cosh ((‖ν₀‖ + 2) * t) := by
  have hν_norm : ‖ν‖ ≤ ‖ν₀‖ + 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at hν
    calc ‖ν‖ = ‖ν₀ + (ν - ν₀)‖ := by ring_nf
      _ ≤ ‖ν₀‖ + ‖ν - ν₀‖ := norm_add_le _ _
      _ ≤ ‖ν₀‖ + 1 := by linarith
  have hre : |ν.re| ≤ ‖ν₀‖ + 1 := (Complex.abs_re_le_norm ν).trans hν_norm
  have ht_exp : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hcosh_exp : Real.cosh (|ν.re| * t) ≤ Real.exp ((‖ν₀‖ + 1) * t) := by
    rw [Real.cosh_eq]
    have h1 : |ν.re| * t ≤ (‖ν₀‖ + 1) * t := mul_le_mul_of_nonneg_right hre ht.le
    have h2 : -(|ν.re| * t) ≤ (‖ν₀‖ + 1) * t := by nlinarith [abs_nonneg ν.re]
    linarith [Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]
  have hexp_cosh : Real.exp ((‖ν₀‖ + 2) * t) ≤ 2 * Real.cosh ((‖ν₀‖ + 2) * t) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-((‖ν₀‖ + 2) * t))]
  calc t * ‖Complex.cosh (ν * t)‖
      ≤ Real.exp t * Real.cosh (|ν.re| * t) :=
        mul_le_mul ht_exp (norm_ccosh_mul_ofReal_le ν t) (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ Real.exp t * Real.exp ((‖ν₀‖ + 1) * t) :=
        mul_le_mul_of_nonneg_left hcosh_exp (Real.exp_pos _).le
    _ = Real.exp ((‖ν₀‖ + 2) * t) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ 2 * Real.cosh ((‖ν₀‖ + 2) * t) := hexp_cosh

/-- For every fixed `z : ℂ` with `0 < z.re`, the order map
`ν ↦ PaperLib.Complex.besselKComplex ν z` is complex-differentiable (entire) on `ℂ`. -/
@[fun_prop]
theorem differentiable_besselKComplex_order {z : ℂ} (hz : 0 < z.re) :
    Differentiable ℂ (fun ν : ℂ ↦ besselKComplex ν z) := by
  intro ν₀
  let F : ℂ → ℝ → ℂ := fun ν t ↦ Complex.exp (-z * Real.cosh t) * Complex.cosh (ν * t)
  let F' : ℂ → ℝ → ℂ := fun ν t ↦ Complex.exp (-z * Real.cosh t) * (t * Complex.cosh (ν * t))
  let F'' : ℂ → ℝ → ℂ := fun ν t ↦ Complex.exp (-z * Real.cosh t) * (t * Complex.sinh (ν * t))
  let bound : ℝ → ℝ := fun t ↦ 2 * (Real.exp (-z.re * Real.cosh t) * Real.cosh ((‖ν₀‖ + 2) * t))
  have hb_int : IntegrableOn bound (Ioi 0) :=
    (Real.integrableOn_exp_neg_mul_cosh_mul_cosh (‖ν₀‖ + 2) hz).const_mul 2
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := Metric.ball ν₀ 1) (F := F) (F' := F'')
    (bound := bound)
    (Metric.ball_mem_nhds ν₀ zero_lt_one)
    (Eventually.of_forall fun ν ↦ (by fun_prop : Continuous (F ν)).aestronglyMeasurable)
    (integrableOn_cexp_neg_mul_cosh_mul_cosh hz)
    (by fun_prop : Continuous (F'' ν₀)).aestronglyMeasurable
    (?_)
    hb_int
    (Eventually.of_forall fun t ν _ ↦ ?_)).2
  · exact hd.differentiableAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) ν hν
    dsimp only [F'', bound]
    rw [norm_mul, norm_mul, norm_cexp_neg_mul_cosh, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht]
    have hre : |ν.re| ≤ ‖ν₀‖ + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hν
      calc |ν.re| ≤ ‖ν‖ := Complex.abs_re_le_norm ν
        _ = ‖ν₀ + (ν - ν₀)‖ := by ring_nf
        _ ≤ ‖ν₀‖ + ‖ν - ν₀‖ := norm_add_le _ _
        _ ≤ ‖ν₀‖ + 1 := by linarith
    have ht_exp : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hcosh_exp : Real.cosh (|ν.re| * t) ≤ Real.exp ((‖ν₀‖ + 1) * t) := by
      rw [Real.cosh_eq]
      have h1 : |ν.re| * t ≤ (‖ν₀‖ + 1) * t := mul_le_mul_of_nonneg_right hre ht.le
      have h2 : -(|ν.re| * t) ≤ (‖ν₀‖ + 1) * t := by nlinarith [abs_nonneg ν.re]
      linarith [Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]
    have hexp_cosh : Real.exp ((‖ν₀‖ + 2) * t) ≤ 2 * Real.cosh ((‖ν₀‖ + 2) * t) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-((‖ν₀‖ + 2) * t))]
    have hts : t * ‖Complex.sinh (ν * t)‖ ≤ 2 * Real.cosh ((‖ν₀‖ + 2) * t) := by
      calc t * ‖Complex.sinh (ν * t)‖
          ≤ Real.exp t * Real.cosh (|ν.re| * t) :=
            mul_le_mul ht_exp (norm_csinh_mul_ofReal_le ν t) (norm_nonneg _) (Real.exp_pos _).le
        _ ≤ Real.exp t * Real.exp ((‖ν₀‖ + 1) * t) :=
            mul_le_mul_of_nonneg_left hcosh_exp (Real.exp_pos _).le
        _ = Real.exp ((‖ν₀‖ + 2) * t) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ 2 * Real.cosh ((‖ν₀‖ + 2) * t) := hexp_cosh
    calc Real.exp (-z.re * Real.cosh t) * (t * ‖Complex.sinh (ν * t)‖)
        ≤ Real.exp (-z.re * Real.cosh t) * (2 * Real.cosh ((‖ν₀‖ + 2) * t)) :=
          mul_le_mul_of_nonneg_left hts (Real.exp_pos _).le
      _ = 2 * (Real.exp (-z.re * Real.cosh t) * Real.cosh ((‖ν₀‖ + 2) * t)) := by ring
  · dsimp only [F, F'']
    have hu : HasDerivAt (fun w : ℂ ↦ w * (t : ℂ)) (t : ℂ) ν := by
      simpa using (hasDerivAt_id' ν).mul_const (t : ℂ)
    exact (((Complex.hasDerivAt_cosh (ν * t)).comp ν hu).const_mul
      (Complex.exp (-z * Real.cosh t))).congr_deriv (by ring)

/-- For every fixed complex order `ν : ℂ`, the argument map
`z ↦ PaperLib.Complex.besselKComplex ν z` is complex-differentiable (holomorphic) on the open
right half-plane `{z : ℂ | 0 < z.re}`. -/
@[fun_prop]
theorem differentiableOn_besselKComplex_right (ν : ℂ) :
    DifferentiableOn ℂ (besselKComplex ν) {z : ℂ | 0 < z.re} := by
  intro z₀ (hz₀ : 0 < z₀.re)
  have hz2 : 0 < z₀.re / 2 := half_pos hz₀
  let F : ℂ → ℝ → ℂ := fun z t ↦ Complex.exp (-z * Real.cosh t) * Complex.cosh (ν * t)
  let F' : ℂ → ℝ → ℂ := fun z t ↦
    -(Real.cosh t * Complex.exp (-z * Real.cosh t) * Complex.cosh (ν * t))
  let bound : ℝ → ℝ := fun t ↦
    2 * (Real.exp (-(z₀.re / 2) * Real.cosh t) * Real.cosh ((|ν.re| + 1) * t))
  have hb_int : IntegrableOn bound (Ioi 0) :=
    (Real.integrableOn_exp_neg_mul_cosh_mul_cosh (|ν.re| + 1) hz2).const_mul 2
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := Metric.ball z₀ (z₀.re / 2)) (F := F) (F' := F')
    (bound := bound)
    (Metric.ball_mem_nhds z₀ hz2)
    (Eventually.of_forall fun z ↦ (by fun_prop : Continuous (F z)).aestronglyMeasurable)
    (integrableOn_cexp_neg_mul_cosh_mul_cosh hz₀)
    (by fun_prop : Continuous (F' z₀)).aestronglyMeasurable
    (?_)
    hb_int
    (Eventually.of_forall fun t z _ ↦ ?_)).2
  · exact hd.differentiableAt.differentiableWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) z hz
    have hz_re : z₀.re / 2 < z.re := by
      rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hz
      have hdiff : z₀.re - z.re ≤ ‖z₀ - z‖ := by
        simpa using Complex.re_le_norm (z₀ - z)
      linarith
    have hexp_le : Real.exp (-z.re * Real.cosh t) ≤ Real.exp (-(z₀.re / 2) * Real.cosh t) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.cosh_pos t])
    have hcosh_t : Real.cosh t ≤ Real.exp t := by
      rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -t ≤ t)]
    have hcosh_ν : Real.cosh (|ν.re| * t) ≤ Real.exp (|ν.re| * t) := by
      rw [Real.cosh_eq]
      linarith [Real.exp_le_exp.mpr (by nlinarith [abs_nonneg ν.re] : -(|ν.re| * t) ≤ |ν.re| * t)]
    have hexp_cosh : Real.exp ((|ν.re| + 1) * t) ≤ 2 * Real.cosh ((|ν.re| + 1) * t) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-((|ν.re| + 1) * t))]
    dsimp only [F', bound]
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.cosh_pos t), norm_cexp_neg_mul_cosh]
    have hcomm : Real.exp t * Real.exp (-(z₀.re / 2) * Real.cosh t) * Real.exp (|ν.re| * t) =
        Real.exp (-(z₀.re / 2) * Real.cosh t) * (Real.exp t * Real.exp (|ν.re| * t)) := by ring
    calc Real.cosh t * Real.exp (-z.re * Real.cosh t) * ‖Complex.cosh (ν * t)‖
        ≤ Real.exp t * Real.exp (-(z₀.re / 2) * Real.cosh t) * Real.cosh (|ν.re| * t) := by
          gcongr
          exact norm_ccosh_mul_ofReal_le ν t
      _ ≤ Real.exp t * Real.exp (-(z₀.re / 2) * Real.cosh t) * Real.exp (|ν.re| * t) := by
          gcongr
      _ = Real.exp (-(z₀.re / 2) * Real.cosh t) * Real.exp ((|ν.re| + 1) * t) := by
          rw [hcomm, ← Real.exp_add, show t + |ν.re| * t = (|ν.re| + 1) * t by ring]
      _ ≤ Real.exp (-(z₀.re / 2) * Real.cosh t) * (2 * Real.cosh ((|ν.re| + 1) * t)) :=
          mul_le_mul_of_nonneg_left hexp_cosh (Real.exp_pos _).le
      _ = 2 * (Real.exp (-(z₀.re / 2) * Real.cosh t) * Real.cosh ((|ν.re| + 1) * t)) := by ring
  · dsimp only [F, F']
    have hc : HasDerivAt (fun w : ℂ ↦ -w * Real.cosh t) (-(Real.cosh t : ℂ)) z := by
      simpa using ((hasDerivAt_id' z).neg.mul_const (Real.cosh t : ℂ))
    exact ((hc.cexp).mul_const (Complex.cosh (ν * t))).congr_deriv (by ring)

/-! ### 4. Macdonald's connection formula by analytic continuation -/

private lemma besselI_ofReal_eq_cpow_mul_besselJ (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    besselI ν (x : ℂ) = I ^ (-ν) * besselJ ν (I * (x : ℂ)) := by
  have hx2 : 0 < x / 2 := half_pos hx
  have hIx : I * (x : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')
  have hIx2 : I * (x : ℂ) / 2 ≠ 0 := div_ne_zero hIx two_ne_zero
  have hx2_ne : (x : ℂ) / 2 ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') two_ne_zero
  have hmul_cpow : (I * (x : ℂ) / 2) ^ ν = I ^ ν * ((x : ℂ) / 2) ^ ν := by
    have hrew : I * (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) * I := by push_cast; ring
    rw [hrew, Complex.cpow_def_of_ne_zero (by rw [← hrew]; exact hIx2),
      Complex.log_ofReal_mul hx2 I_ne_zero, add_mul, Complex.exp_add,
      Complex.ofReal_log hx2.le,
      ← Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx2.ne'),
      ← Complex.cpow_def_of_ne_zero I_ne_zero]
    push_cast
    ring
  refine (hasSum_besselI ν (x : ℂ)).unique
    (((hasSum_besselJ ν (I * (x : ℂ))).mul_left (I ^ (-ν))).congr_fun fun j ↦ ?_)
  have hpow : (I * (x : ℂ) / 2) ^ (2 * (j : ℂ) + ν) =
      (-1 : ℂ) ^ j * ((x : ℂ) / 2) ^ (2 * (j : ℂ) + ν) * I ^ ν := by
    have h1 : 2 * (j : ℂ) + ν = ((2 * j : ℕ) : ℂ) + ν := by push_cast; ring
    have h2 : (I * (x : ℂ) / 2) ^ ((2 * j : ℕ) : ℂ) =
        (-1 : ℂ) ^ j * ((x : ℂ) / 2) ^ ((2 * j : ℕ) : ℂ) := by
      rw [cpow_natCast, cpow_natCast, pow_mul, pow_mul,
        show (I * (x : ℂ) / 2) ^ 2 = -(((x : ℂ) / 2) ^ 2) by
          rw [div_pow, mul_pow, I_sq]; ring,
        neg_pow]
    rw [h1, cpow_add _ _ hIx2, cpow_add _ _ hx2_ne, h2, hmul_cpow]
    ring
  rw [hpow]
  have hneg1 : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hIinv : I ^ (-ν) * I ^ ν = 1 := by
    rw [← cpow_add _ _ I_ne_zero, neg_add_cancel, cpow_zero]
  calc ((x : ℂ) / 2) ^ (2 * (j : ℂ) + ν) / (j.factorial * Gamma (j + ν + 1))
      = (I ^ (-ν) * I ^ ν) * ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) *
          (((x : ℂ) / 2) ^ (2 * (j : ℂ) + ν) / (j.factorial * Gamma (j + ν + 1))) := by
        rw [hIinv, hneg1, one_mul, one_mul]
    _ = I ^ (-ν) * ((-1 : ℂ) ^ j * ((-1 : ℂ) ^ j * ((x : ℂ) / 2) ^ (2 * (j : ℂ) + ν) * I ^ ν) /
          (j.factorial * Gamma (j + ν + 1))) := by ring

private lemma differentiable_besselI_order_ofReal {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (fun ν : ℂ ↦ besselI ν (x : ℂ)) := by
  have heq : (fun ν : ℂ ↦ besselI ν (x : ℂ)) =
      fun ν : ℂ ↦ I ^ (-ν) * besselJ ν (I * (x : ℂ)) :=
    funext fun ν ↦ besselI_ofReal_eq_cpow_mul_besselJ ν hx
  rw [heq]
  have hI : Differentiable ℂ (fun ν : ℂ ↦ I ^ (-ν)) :=
    differentiable_id.neg.const_cpow (Or.inl I_ne_zero)
  have hJ : Differentiable ℂ (fun ν : ℂ ↦ besselJ ν (I * (x : ℂ))) :=
    differentiable_besselJ_order (mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'))
  exact hI.mul hJ

private lemma two_mul_sin_pi_mul_besselKComplex_ofReal (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    2 * sin (Real.pi * ν) * besselKComplex ν x = Real.pi * (besselI (-ν) x - besselI ν x) := by
  let f₁ : ℂ → ℂ := fun w ↦ 2 * sin (Real.pi * w) * besselKComplex w x
  let f₂ : ℂ → ℂ := fun w ↦ Real.pi * (besselI (-w) x - besselI w x)
  have hf₁ : AnalyticOnNhd ℂ f₁ univ := analyticOnNhd_univ_iff_differentiable.mpr <|
    ((Complex.differentiable_sin.comp (differentiable_id.const_mul _)).const_mul 2).mul
      (differentiable_besselKComplex_order (by simpa using hx))
  have hf₂ : AnalyticOnNhd ℂ f₂ univ := analyticOnNhd_univ_iff_differentiable.mpr <|
    ((differentiable_besselI_order_ofReal hx).comp differentiable_id.neg |>.sub
      (differentiable_besselI_order_ofReal hx)).const_mul _
  have hreal : ∀ r : ℝ, f₁ (r : ℂ) = f₂ (r : ℂ) := by
    intro r
    dsimp only [f₁, f₂]
    rw [besselKComplex_ofReal r hx, show -(r : ℂ) = ((-r : ℝ) : ℂ) by push_cast; ring,
      ← Real.ofReal_besselI_of_pos (-r) hx, ← Real.ofReal_besselI_of_pos r hx,
      show (Real.pi : ℂ) * (r : ℂ) = ((Real.pi * r : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin]
    exact_mod_cast Real.two_mul_sin_pi_mul_besselK r hx
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), f₁ w = f₂ w := by
    let seq : ℕ → ℂ := fun k ↦ (((k : ℝ) + 1)⁻¹ : ℝ)
    have htend : Tendsto seq atTop (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun k ↦ ?_⟩
      · simpa [seq, one_div, Function.comp_def] using
          Complex.continuous_ofReal.continuousAt.tendsto.comp
            tendsto_one_div_add_atTop_nhds_zero_nat
      · simp [seq, Nat.cast_add_one_ne_zero]
    have hnat : ∀ᶠ k : ℕ in atTop, f₁ (seq k) = f₂ (seq k) :=
      Eventually.of_forall fun k ↦ hreal (((k : ℝ) + 1)⁻¹)
    exact (Filter.frequently_map.mpr hnat.frequently).filter_mono htend
  exact congrFun (hf₁.eq_of_frequently_eq hf₂ hfreq) ν

/-- **Macdonald connection formula (unconditional complex form)**: for all `ν, z : ℂ` with
`0 < z.re`, `2 * Complex.sin (Real.pi * ν) * PaperLib.Complex.besselKComplex ν z =
Real.pi * (Complex.besselI (-ν) z - Complex.besselI ν z)`. -/
theorem two_mul_sin_pi_mul_besselKComplex {ν z : ℂ} (hz : 0 < z.re) :
    2 * sin (Real.pi * ν) * besselKComplex ν z = Real.pi * (besselI (-ν) z - besselI ν z) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hU_slit : U ⊆ slitPlane := fun w hw ↦ mem_slitPlane_iff.mpr (Or.inl hw)
  let g₁ : ℂ → ℂ := fun w ↦ 2 * sin (Real.pi * ν) * besselKComplex ν w
  let g₂ : ℂ → ℂ := fun w ↦ Real.pi * (besselI (-ν) w - besselI ν w)
  have hg₁ : AnalyticOnNhd ℂ g₁ U :=
    ((differentiableOn_besselKComplex_right ν).const_mul _).analyticOnNhd hU_open
  have hg₂ : AnalyticOnNhd ℂ g₂ U :=
    (AnalyticOnNhd.mul analyticOnNhd_const
      ((analyticOnNhd_besselI (-ν)).sub (analyticOnNhd_besselI ν))).mono hU_slit
  have h1_mem : (1 : ℂ) ∈ U := by simp [U]
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), g₁ w = g₂ w := by
    let seq : ℕ → ℂ := fun k ↦ (((1 + ((k : ℝ) + 1)⁻¹ : ℝ)) : ℂ)
    have htend : Tendsto seq atTop (𝓝[≠] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun k ↦ ?_⟩
      · have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + ((k : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
          simpa [one_div] using
            (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
        simpa [seq, Function.comp_def] using
          Complex.continuous_ofReal.continuousAt.tendsto.comp h0
      · simp [seq, Nat.cast_add_one_ne_zero]
    have hnat : ∀ᶠ k : ℕ in atTop, g₁ (seq k) = g₂ (seq k) :=
      Eventually.of_forall fun k ↦ two_mul_sin_pi_mul_besselKComplex_ofReal ν (by positivity)
    exact (Filter.frequently_map.mpr hnat.frequently).filter_mono htend
  exact hg₁.eqOn_of_preconnected_of_frequently_eq hg₂ hU_conn h1_mem hfreq hz

/-- **Macdonald connection formula at purely imaginary order**: for `0 < x` and `τ ≠ 0`,
`(Real.besselKImag τ x : ℂ) = (Real.pi : ℂ) / (2 * Complex.I * Real.sinh (Real.pi * τ)) *
(Complex.besselI (-Complex.I * τ) x - Complex.besselI (Complex.I * τ) x)`. -/
theorem besselKImag_eq_sub_besselI {x τ : ℝ} (hx : 0 < x) (hτ : τ ≠ 0) :
    (Real.besselKImag τ x : ℂ) =
      (Real.pi : ℂ) / (2 * I * Real.sinh (Real.pi * τ)) *
        (besselI (-I * τ) x - besselI (I * τ) x) := by
  have h := two_mul_sin_pi_mul_besselKComplex (ν := I * τ) (z := (x : ℂ)) (by simpa using hx)
  rw [besselKComplex_I_mul_ofReal τ hx, show -(I * (τ : ℂ)) = -I * (τ : ℂ) by ring] at h
  have hsin : sin ((Real.pi : ℂ) * (I * (τ : ℂ))) = I * (Real.sinh (Real.pi * τ) : ℂ) := by
    have hmul : (Real.pi : ℂ) * (I * (τ : ℂ)) = ((Real.pi * τ : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [hmul, Complex.sin_mul_I, Complex.ofReal_sinh]
    ring
  rw [hsin] at h
  have hsinh_ne : (Real.sinh (Real.pi * τ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hτ))
  have hden : 2 * I * (Real.sinh (Real.pi * τ) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hsinh_ne
  apply mul_left_cancel₀ hden
  calc (2 * I * (Real.sinh (Real.pi * τ) : ℂ)) * (Real.besselKImag τ x : ℂ)
      = 2 * (I * (Real.sinh (Real.pi * τ) : ℂ)) * (Real.besselKImag τ x : ℂ) := by ring
    _ = (Real.pi : ℂ) * (besselI (-I * (τ : ℂ)) x - besselI (I * (τ : ℂ)) x) := h
    _ = (2 * I * (Real.sinh (Real.pi * τ) : ℂ)) *
          ((Real.pi : ℂ) / (2 * I * (Real.sinh (Real.pi * τ) : ℂ)) *
            (besselI (-I * (τ : ℂ)) x - besselI (I * (τ : ℂ)) x)) := by
          field_simp [hden]

end PaperLib.Complex

/-! ### 5. Sectorial contour-shift decay bound and Olenko's weighted Bessel bound -/

namespace PaperLib.Real

open _root_.Real

private lemma norm_cexp_neg_mul_ccosh_add_I_mul (x τ u y : ℝ) :
    ‖Complex.exp (-(x : ℂ) * Complex.cosh ((u : ℂ) + (y : ℂ) * Complex.I) +
        Complex.I * (τ : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I))‖ =
      Real.exp (-τ * y) * Real.exp (-(x * Real.cos y) * Real.cosh u) := by
  have hcosh_re : (Complex.cosh ((u : ℂ) + (y : ℂ) * Complex.I)).re =
      Real.cosh u * Real.cos y := by
    simp [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cos_ofReal_re]
  have hre : (-(x : ℂ) * Complex.cosh ((u : ℂ) + (y : ℂ) * Complex.I) +
      Complex.I * (τ : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I)).re =
      -τ * y + -(x * Real.cos y) * Real.cosh u := by
    simp [hcosh_re]
    ring
  rw [Complex.norm_exp, hre, Real.exp_add]

private lemma integrable_exp_neg_mul_cosh_real {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ Real.exp (-a * Real.cosh t)) := by
  have hIoi : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * Real.cosh t)) (Ioi 0) := by
    simpa using Real.integrableOn_exp_neg_mul_cosh_mul_cosh 0 ha
  have hIic : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * Real.cosh t)) (Iic 0) := by
    have hIci : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * Real.cosh t)) (Ici 0) :=
      hIoi.congr_set_ae Ioi_ae_eq_Ici.symm
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), ← Homeomorph.coe_neg,
      (Homeomorph.neg ℝ).measurableEmbedding.integrableOn_map_iff]
    simpa [Function.comp_def, Real.cosh_neg] using hIci
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private lemma integral_exp_neg_mul_cosh_real {a : ℝ} (_ha : 0 < a) :
    ∫ t : ℝ, Real.exp (-a * Real.cosh t) = 2 * Real.besselK 0 a := by
  have habs := integral_comp_abs (f := fun t : ℝ ↦ Real.exp (-a * Real.cosh t))
  have hcongr : (fun t : ℝ ↦ Real.exp (-a * Real.cosh |t|)) =
      fun t : ℝ ↦ Real.exp (-a * Real.cosh t) := by
    ext t
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht, Real.cosh_neg]
  rw [hcongr] at habs
  simpa [Real.besselK_def] using habs

/-- **Sectorial contour-shift decay bound for `Real.besselKImag`**: for every `x > 0`, `τ : ℝ`,
and `δ ∈ [0, π / 2)`,
`|Real.besselKImag τ x| ≤ Real.exp (-δ * τ) * Real.besselK 0 (x * Real.cos δ)`,
proved by shifting the horizontal contour onto `ℝ + i δ` via Cauchy's integral theorem on
rectangles `[-R, R] × [0, δ]`. -/
theorem abs_besselKImag_le_exp_neg_mul_besselK_zero {x τ δ : ℝ}
    (hx : 0 < x) (hδ0 : 0 ≤ δ) (hδ1 : δ < Real.pi / 2) :
    |Real.besselKImag τ x| ≤ Real.exp (-δ * τ) * Real.besselK 0 (x * Real.cos δ) := by
  rcases hδ0.eq_or_lt with rfl | hδ_pos
  · simp [Real.abs_besselKImag_le_besselK_zero τ hx]
  have hcos_pos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ1⟩
  have hxc_pos : 0 < x * Real.cos δ := mul_pos hx hcos_pos
  let f : ℂ → ℂ := fun w ↦ Complex.exp (-(x : ℂ) * Complex.cosh w + Complex.I * (τ : ℂ) * w)
  have hf_diff : Differentiable ℂ f := by fun_prop
  have hbase_int : Integrable (fun t : ℝ ↦ f (t : ℂ)) := by
    refine (integrable_exp_neg_mul_cosh_real hx).mono' (by fun_prop) ?_
    refine Eventually.of_forall fun t ↦ ?_
    simpa [f] using (norm_cexp_neg_mul_ccosh_add_I_mul x τ t 0).le
  have hshift_int : Integrable (fun t : ℝ ↦ f ((t : ℂ) + (δ : ℂ) * Complex.I)) := by
    refine ((integrable_exp_neg_mul_cosh_real hxc_pos).const_mul (Real.exp (-δ * τ))).mono'
      (by fun_prop) ?_
    refine Eventually.of_forall fun t ↦ ?_
    have hnorm := norm_cexp_neg_mul_ccosh_add_I_mul x τ t δ
    rw [show -τ * δ = -δ * τ by ring] at hnorm
    exact hnorm.le
  have hbase_eval : ∫ t : ℝ, f (t : ℂ) = ((2 * Real.besselKImag τ x : ℝ) : ℂ) := by
    have hIoi : IntegrableOn (fun t : ℝ ↦ f (t : ℂ)) (Ioi 0) := hbase_int.integrableOn
    have hIic : ∫ t in Iic (0 : ℝ), f (t : ℂ) = ∫ t in Ioi (0 : ℝ), f ((-t : ℝ) : ℂ) := by
      have hIci : ∫ t in Ici (0 : ℝ), f ((-t : ℝ) : ℂ) = ∫ t in Ioi (0 : ℝ), f ((-t : ℝ) : ℂ) :=
        setIntegral_congr_set Ioi_ae_eq_Ici.symm
      rw [← hIci, ← Measure.map_neg_eq_self (volume : Measure ℝ), ← Homeomorph.coe_neg,
        (Homeomorph.neg ℝ).measurableEmbedding.setIntegral_map]
      simp
    have hsplit : ∫ t : ℝ, f (t : ℂ) =
        (∫ t in Ioi (0 : ℝ), f (t : ℂ)) + ∫ t in Ioi (0 : ℝ), f ((-t : ℝ) : ℂ) := by
      rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
        setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          hbase_int.integrableOn hIoi, hIic, add_comm]
    rw [hsplit, ← integral_add hIoi hbase_int.comp_neg.integrableOn, Real.besselKImag_def,
      ← integral_const_mul]
    change ∫ t in Ioi (0 : ℝ), _ = RCLike.ofReal (∫ t in Ioi (0 : ℝ), _)
    rw [← integral_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hadd : f (t : ℂ) + f ((-t : ℝ) : ℂ) =
        ((2 * (Real.exp (-x * Real.cosh t) * Real.cos (τ * t)) : ℝ) : ℂ) := by
      dsimp only [f]
      have h1 : -(x : ℂ) * Complex.cosh (t : ℂ) + Complex.I * (τ : ℂ) * (t : ℂ) =
          (-(x * Real.cosh t) : ℝ) + ((τ * t : ℝ) : ℂ) * Complex.I := by
        rw [← Complex.ofReal_cosh]; push_cast; ring
      have h2 : -(x : ℂ) * Complex.cosh ((-t : ℝ) : ℂ) + Complex.I * (τ : ℂ) * ((-t : ℝ) : ℂ) =
          (-(x * Real.cosh t) : ℝ) + (-(τ * t) : ℝ) * Complex.I := by
        rw [← Complex.ofReal_cosh, Real.cosh_neg]; push_cast; ring
      rw [h1, h2, Complex.exp_add, Complex.exp_add, Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, neg_mul]
      simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    exact hadd
  have hlim_base : Tendsto (fun R : ℝ ↦ ∫ t in (-R)..R, f (t : ℂ)) atTop
      (𝓝 ((2 * Real.besselKImag τ x : ℝ) : ℂ)) := by
    rw [← hbase_eval]
    exact intervalIntegral_tendsto_integral hbase_int tendsto_neg_atTop_atBot tendsto_id
  have hlim_shift : Tendsto (fun R : ℝ ↦ ∫ t in (-R)..R, f ((t : ℂ) + (δ : ℂ) * Complex.I)) atTop
      (𝓝 (∫ t : ℝ, f ((t : ℂ) + (δ : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hshift_int tendsto_neg_atTop_atBot tendsto_id
  have hlim_vert : ∀ u : ℝ → ℝ, (∀ᶠ R in atTop, R ≤ |u R|) →
      Tendsto (fun R : ℝ ↦ ∫ y in (0 : ℝ)..δ, f ((u R : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
    intro u hu
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set C : ℝ := Real.exp (|τ| * δ) * δ
    have hcos_top : Tendsto (fun R : ℝ ↦ C * Real.exp (-(x * Real.cos δ) * Real.cosh R))
        atTop (𝓝 0) := by
      have hlin : Tendsto (fun R : ℝ ↦ (x * Real.cos δ) * (R / 2)) atTop atTop :=
        (tendsto_id.atTop_div_const zero_lt_two).const_mul_atTop hxc_pos
      have hexp0 : Tendsto (fun R : ℝ ↦ C * Real.exp (-((x * Real.cos δ) * (R / 2))))
          atTop (𝓝 0) := by
        simpa [Function.comp_def] using (tendsto_exp_neg_atTop_nhds_zero.comp hlin).const_mul C
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hexp0
      refine Eventually.of_forall fun R ↦ ?_
      have hR_cosh : R / 2 ≤ Real.cosh R := by
        rw [Real.cosh_eq]; linarith [Real.add_one_le_exp R, Real.exp_pos (-R)]
      have hC_nn : 0 ≤ C := by positivity
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith)) hC_nn
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hcos_top
    filter_upwards [hu, eventually_ge_atTop (0 : ℝ)] with R hRu hR0
    have hvert_bd : ∀ y ∈ uIoc (0 : ℝ) δ,
        ‖f ((u R : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          Real.exp (|τ| * δ) * Real.exp (-(x * Real.cos δ) * Real.cosh R) := by
      intro y hy
      rw [uIoc_of_le hδ0] at hy
      have hy0 : 0 ≤ y := hy.1.le
      have hyδ : y ≤ δ := hy.2
      have hnorm := norm_cexp_neg_mul_ccosh_add_I_mul x τ (u R) y
      have h1 : Real.exp (-τ * y) ≤ Real.exp (|τ| * δ) := by
        refine Real.exp_le_exp.mpr ?_
        calc -τ * y ≤ |-τ * y| := le_abs_self _
          _ = |τ| * |y| := by rw [abs_mul, abs_neg]
          _ = |τ| * y := by rw [abs_of_nonneg hy0]
          _ ≤ |τ| * δ := mul_le_mul_of_nonneg_left hyδ (abs_nonneg τ)
      have hcos_le : Real.cos δ ≤ Real.cos y :=
        Real.cos_le_cos_of_nonneg_of_le_pi hy0 (by linarith) hyδ
      have hcosh_le : Real.cosh R ≤ Real.cosh (u R) := by
        have hcosh_abs : Real.cosh (u R) = Real.cosh |u R| := by
          rcases le_or_gt 0 (u R) with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_neg h, Real.cosh_neg]
        rw [hcosh_abs, Real.cosh_eq, Real.cosh_eq]
        have he1 : Real.exp R ≤ Real.exp |u R| := Real.exp_le_exp.mpr hRu
        have he2 : Real.exp (-|u R|) ≤ Real.exp (-R) := Real.exp_le_exp.mpr (by linarith)
        have hprod : (Real.exp |u R| - Real.exp R) * (1 - Real.exp (-(R + |u R|))) ≥ 0 :=
          mul_nonneg (sub_nonneg.mpr he1) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
        have hexp_id : Real.exp (-R) - Real.exp (-|u R|) =
            Real.exp (-(R + |u R|)) * (Real.exp |u R| - Real.exp R) := by
          rw [mul_sub, ← Real.exp_add, ← Real.exp_add]; congr 1 <;> congr 1 <;> ring
        linarith
      have h2 : Real.exp (-(x * Real.cos y) * Real.cosh (u R)) ≤
          Real.exp (-(x * Real.cos δ) * Real.cosh R) := by
        refine Real.exp_le_exp.mpr ?_
        have hxc_le : x * Real.cos δ ≤ x * Real.cos y :=
          mul_le_mul_of_nonneg_left hcos_le hx.le
        nlinarith [Real.cosh_pos R]
      rw [hnorm]
      exact mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
    calc ‖∫ y in (0 : ℝ)..δ, f ((u R : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ (Real.exp (|τ| * δ) * Real.exp (-(x * Real.cos δ) * Real.cosh R)) * |δ - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hvert_bd
      _ = C * Real.exp (-(x * Real.cos δ) * Real.cosh R) := by
          rw [sub_zero, abs_of_pos hδ_pos]; dsimp [C]; ring
  have hlim_rhs : Tendsto (fun R : ℝ ↦
      (∫ t in (-R)..R, f ((t : ℂ) + (δ : ℂ) * Complex.I)) -
        Complex.I • (∫ y in (0 : ℝ)..δ, f ((R : ℂ) + (y : ℂ) * Complex.I)) +
        Complex.I • (∫ y in (0 : ℝ)..δ, f ((-R : ℂ) + (y : ℂ) * Complex.I)))
      atTop (𝓝 (∫ t : ℝ, f ((t : ℂ) + (δ : ℂ) * Complex.I))) := by
    have hR_pos : ∀ᶠ (R : ℝ) in atTop, R ≤ |R| :=
      Eventually.of_forall fun R ↦ le_abs_self R
    have hR_neg : ∀ᶠ (R : ℝ) in atTop, R ≤ |-R| :=
      Eventually.of_forall fun R ↦ by rw [abs_neg]; exact le_abs_self R
    simpa using (hlim_shift.sub ((hlim_vert (fun R ↦ R) hR_pos).const_smul Complex.I)).add
      ((hlim_vert (fun R ↦ -R) hR_neg).const_smul Complex.I)
  have hcauchy_eq : ∀ R : ℝ,
      (∫ t in (-R)..R, f (t : ℂ)) =
        (∫ t in (-R)..R, f ((t : ℂ) + (δ : ℂ) * Complex.I)) -
          Complex.I • (∫ y in (0 : ℝ)..δ, f ((R : ℂ) + (y : ℂ) * Complex.I)) +
          Complex.I • (∫ y in (0 : ℝ)..δ, f ((-R : ℂ) + (y : ℂ) * Complex.I)) := by
    intro R
    have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ((-R : ℝ) : ℂ) ((R : ℂ) + (δ : ℂ) * Complex.I) hf_diff.differentiableOn
    simp only [Complex.ofReal_neg, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, neg_zero, Complex.add_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add,
      Complex.ofReal_zero, zero_mul] at hc
    linear_combination hc
  have heq_int : ((2 * Real.besselKImag τ x : ℝ) : ℂ) =
      ∫ t : ℝ, f ((t : ℂ) + (δ : ℂ) * Complex.I) :=
    tendsto_nhds_unique (hlim_base.congr hcauchy_eq) hlim_rhs
  have hnorm_bound : 2 * |Real.besselKImag τ x| ≤
      2 * (Real.exp (-δ * τ) * Real.besselK 0 (x * Real.cos δ)) := by
    calc 2 * |Real.besselKImag τ x|
        = ‖((2 * Real.besselKImag τ x : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ = ‖∫ t : ℝ, f ((t : ℂ) + (δ : ℂ) * Complex.I)‖ := by rw [heq_int]
      _ ≤ ∫ t : ℝ, ‖f ((t : ℂ) + (δ : ℂ) * Complex.I)‖ := norm_integral_le_integral_norm _
      _ = ∫ t : ℝ, Real.exp (-δ * τ) * Real.exp (-(x * Real.cos δ) * Real.cosh t) := by
          refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
          have hnorm := norm_cexp_neg_mul_ccosh_add_I_mul x τ t δ
          rw [show -τ * δ = -δ * τ by ring] at hnorm
          exact hnorm
      _ = Real.exp (-δ * τ) * ∫ t : ℝ, Real.exp (-(x * Real.cos δ) * Real.cosh t) :=
          integral_const_mul _ _
      _ = 2 * (Real.exp (-δ * τ) * Real.besselK 0 (x * Real.cos δ)) := by
          rw [integral_exp_neg_mul_cosh_real hxc_pos]; ring
  linarith

/-- Olenko's weighted Bessel bound holds unconditionally on `(0, 1 / 2]` via Szegő's theorem
`c_ν = √(2 / π) < 1 < olenkoBound ν`. -/
theorem olenkoWeightedBesselBound_of_mem_Ioc_half {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 2) :
    besselJWeightedSup ν ≤ olenkoBound ν := by
  have habs : |ν| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hν1⟩
  rw [besselJWeightedSup_eq_sqrt_two_div_pi habs]
  have hsqrt : Real.sqrt (2 / Real.pi) ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three]))
  exact hsqrt.trans (one_lt_olenkoBound hν0).le

/-- Olenko's weighted Bessel bound holds unconditionally at order `ν = 1`. -/
theorem olenkoWeightedBesselBound_one :
    besselJWeightedSup 1 ≤ olenkoBound 1 :=
  besselJWeightedSup_one_le_olenkoBound_one

end PaperLib.Real

end
