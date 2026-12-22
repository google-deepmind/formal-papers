module

public import PaperLib.NumericalAnalysis.Quadrature.MidpointEulerMaclaurin
public import PaperLib.NumericalAnalysis.Quadrature.Simpson
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.ZetaValues

/-!
# Trigonometric Euler–Maclaurin Expansions and Cardinal Sine Quadrature

Quadrature and Fourier-analytic theory under standard Lean axioms for the normalized cardinal sine
$\mathrm{sinc}(x) = \frac{\sin(\pi x)}{\pi x}$ (`Quadrature.normSinc`), dyadic Shannon scaling
functions (`Quadrature.shannonScaling`), trigonometric midpoint and trapezoidal rules on $[0, \pi]$,
Belov's Euler–Maclaurin series representations and geometric error bounds, and the composite
Simpson–midpoint–trapezoidal combination:

1. **Normalized cardinal sine and Shannon scaling functions**: `Quadrature.normSinc` and
   `Quadrature.shannonScaling`, cosine integral representations on $[0, \pi]$ and $[0, 1/2]$, and
   the $L^1$ Fourier–Parseval projection identity for $\int_{\mathbb{R}} f(x)\,\phi_{m,k}(x)\,dx$.
2. **Trigonometric midpoint and trapezoidal sums**: `Quadrature.trigMidpointNode`,
   `Quadrature.trigMidpointSum`, and `Quadrature.trigTrapezoidalSum`, with exact bridges to
   `PaperLib.Quadrature.compositeMidpointSum` and `intervalIntegral.compositeTrapezoidal`.
3. **Belov's Euler–Maclaurin coefficients**: `Quadrature.belovMidpointCoeff` ($b_1 = 1/24$) and
   `Quadrature.belovTrapCoeff` ($a_1 = 1/12 = 2 b_1$), zeta-series representations, strict
   positivity, the $0.08$ decay ratio $b_k < 0.08\, b_{k-1}$ and $a_k < 0.08\, a_{k-1}$ for all
   $k \ge 2$, and explicit geometric majorants.
4. **All-orders, second-order, and infinite Euler–Maclaurin expansions of $\mathrm{sinc}(x)$**:
   exact finite-order identities with integral remainders, $O(|x|^3 / J^4)$ corrected error bounds,
   infinite series convergence (`HasSum`) for $|x| < 2 J$, Belov's closed-form geometric error
   bounds for $J > \pi \sqrt{0.08}\,|x|$, and sufficiency of $\pi \sqrt{0.08} < 0.89$ and
   $J \ge \max(\lceil |x| \rceil, 1)$.
5. **Composite Simpson combination and sharpness witnesses**: exact decomposition
   $S_J(f; a, b) = \frac{2}{3} M_J(f; a, b) + \frac{1}{3} T_J(f; a, b)$, cancellation of the
   first-derivative Euler–Maclaurin boundary coefficient, and sharpness at $x = 2 J$ showing
   $|x| < 2 J$ is the exact convergence threshold for the Belov series.

## Main declarations

- `Quadrature.normSinc`, `Quadrature.normSinc_eq_integral_cos`,
  `Quadrature.normSinc_eq_two_mul_integral_cos`, `Quadrature.shannonScaling`,
  `Quadrature.re_fourier_mul_cexp_eq_integral_shannonScaling`.
- `Quadrature.trigMidpointNode`, `Quadrature.trigMidpointSum`, `Quadrature.trigTrapezoidalSum`,
  `Quadrature.trigMidpointSum_eq_compositeMidpointSum`,
  `Quadrature.trigTrapezoidalSum_eq_compositeTrapezoidal`.
- `Quadrature.belovMidpointCoeff`, `Quadrature.belovTrapCoeff`, `Quadrature.belovMidpointCoeff_pos`,
  `Quadrature.belovTrapCoeff_pos`, `Quadrature.belovMidpointCoeff_ratio_lt`,
  `Quadrature.belovTrapCoeff_ratio_lt`, `Quadrature.belovMidpointCoeff_le_pow`,
  `Quadrature.belovTrapCoeff_le_pow`.
- `Quadrature.normSinc_eq_trigMidpointSum_add_eulerMaclaurin`,
  `Quadrature.normSinc_eq_trigTrapezoidalSum_add_eulerMaclaurin`,
  `Quadrature.abs_normSinc_sub_trigMidpointSum_second_order_le`,
  `Quadrature.abs_normSinc_sub_trigTrapezoidalSum_first_order_le`,
  `Quadrature.hasSum_normSinc_sub_trigMidpointSum`,
  `Quadrature.hasSum_normSinc_sub_trigTrapezoidalSum`,
  `Quadrature.abs_normSinc_sub_trigMidpointSum_le`,
  `Quadrature.abs_normSinc_sub_trigTrapezoidalSum_le`,
  `Quadrature.pi_mul_sqrt_eight_hundredths_lt`.
- `Quadrature.compositeSimpsonSum`,
  `Quadrature.compositeSimpsonSum_eq_two_thirds_midpoint_add_one_third_trapezoidal`,
  `Quadrature.simpson_eulerMaclaurin_first_coeff_zero`,
  `Quadrature.trigMidpointSum_two_mul_eq_neg_one`.

## References

* Fabien Le Floc'h, *Notes on the SWIFT method based on Shannon Wavelets for Option Pricing --
  Revisited*, arXiv:2401.01758 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace Quadrature

open scoped BigOperators Nat Topology
open Asymptotics Filter intervalIntegral MeasureTheory Set
open PaperLib.Quadrature (compositeMidpointSum compositeMidpointSum_def)

/-! ### 1. Normalized Cardinal Sine and Shannon Scaling Functions -/

/-- The normalized cardinal sine function $\mathrm{sinc}(x) = \frac{\sin(\pi x)}{\pi x}$
for $x \ne 0$, with removable singularity value $\mathrm{sinc}(0) = 1$. -/
def normSinc (x : ℝ) : ℝ := Real.sinc (Real.pi * x)

/-- Definitional unfolding of `Quadrature.normSinc`. -/
theorem normSinc_def (x : ℝ) : normSinc x = Real.sinc (Real.pi * x) := rfl

@[simp, grind =]
theorem normSinc_zero : normSinc 0 = 1 := by simp [normSinc]

@[simp, grind =]
theorem normSinc_neg (x : ℝ) : normSinc (-x) = normSinc x := by simp [normSinc, mul_neg]

/-- Evaluation of `Quadrature.normSinc` away from zero: $\mathrm{sinc}(x) = \sin(\pi x)/(\pi x)$. -/
theorem normSinc_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    normSinc x = Real.sin (Real.pi * x) / (Real.pi * x) :=
  Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hx)

/-- Global uniform bound $|\mathrm{sinc}(x)| \le 1$ for all $x \in \mathbb{R}$. -/
theorem abs_normSinc_le_one (x : ℝ) : |normSinc x| ≤ 1 :=
  Real.abs_sinc_le_one (Real.pi * x)

/-- Continuity of `Quadrature.normSinc` on all of $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_normSinc : Continuous normSinc :=
  Real.continuous_sinc.comp (continuous_const.mul continuous_id)

/-- At every nonzero integer $n \in \mathbb{Z} \setminus \{0\}$, $\mathrm{sinc}(n) = 0$. -/
theorem normSinc_intCast {n : ℤ} (hn : n ≠ 0) : normSinc n = 0 := by
  rw [normSinc_of_ne_zero (Int.cast_ne_zero.mpr hn), mul_comm Real.pi (n : ℝ),
    Real.sin_int_mul_pi, zero_div]

/-- Cosine integral representation on $[0, \pi]$:
$\mathrm{sinc}(x) = \frac{1}{\pi} \int_0^\pi \cos(t x)\,dt$ for all $x \in \mathbb{R}$. -/
theorem normSinc_eq_integral_cos (x : ℝ) :
    normSinc x = (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, Real.cos (t * x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.pi_ne_zero]
  · have hderiv : ∀ t ∈ uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun s : ℝ ↦ Real.sin (s * x) / x) (Real.cos (t * x)) t := fun t _ ↦ by
      have hs : HasDerivAt (fun s : ℝ ↦ s * x) x t := by
        simpa using (hasDerivAt_id' t).mul_const x
      convert (hs.sin).div_const x using 1
      field_simp [hx]
    have hint : IntervalIntegrable (fun t : ℝ ↦ Real.cos (t * x)) volume 0 Real.pi :=
      (by fun_prop : Continuous fun t : ℝ ↦ Real.cos (t * x)).intervalIntegrable 0 Real.pi
    rw [normSinc_of_ne_zero hx, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [zero_mul, Real.sin_zero, mul_comm Real.pi x]
    ring

/-- Rescaled cosine integral representation on $[0, 1/2]$:
$\mathrm{sinc}(x) = 2 \int_0^{1/2} \cos(2\pi t x)\,dt$ for all $x \in \mathbb{R}$. -/
theorem normSinc_eq_two_mul_integral_cos (x : ℝ) :
    normSinc x = 2 * ∫ t in (0 : ℝ)..(1 / 2), Real.cos (2 * Real.pi * t * x) := by
  rw [normSinc_eq_integral_cos]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hcomp := intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ Real.cos (u * x)) h2pi
    (a := (0 : ℝ)) (b := 1 / 2)
  have hpi : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  rw [mul_zero, hpi, smul_eq_mul] at hcomp
  rw [hcomp, one_div, ← mul_assoc]
  congr 1
  field_simp [Real.pi_ne_zero]

/-- The dyadic Shannon scaling function $\phi_{m,k}(x) = 2^{m/2} \mathrm{sinc}(2^m x - k)$
at scale $m \in \mathbb{N}$ and translation $k \in \mathbb{Z}$. -/
def shannonScaling (m : ℕ) (k : ℤ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ ((m : ℝ) / 2) * normSinc ((2 : ℝ) ^ m * x - k)

/-- Definitional unfolding of `Quadrature.shannonScaling`. -/
theorem shannonScaling_def (m : ℕ) (k : ℤ) (x : ℝ) :
    shannonScaling m k x = (2 : ℝ) ^ ((m : ℝ) / 2) * normSinc ((2 : ℝ) ^ m * x - k) := rfl

/-- Continuity of `Quadrature.shannonScaling m k` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_shannonScaling (m : ℕ) (k : ℤ) : Continuous (shannonScaling m k) :=
  continuous_const.mul (continuous_normSinc.comp ((continuous_const.mul continuous_id).sub
    continuous_const))

/-- At scale $m = 0$, $\phi_{0,k}(x) = \mathrm{sinc}(x - k)$. -/
@[simp]
theorem shannonScaling_zero (k : ℤ) (x : ℝ) : shannonScaling 0 k x = normSinc (x - k) := by
  simp [shannonScaling]

/-- **$L^1$ Fourier–Parseval representation of Shannon wavelet coefficients**: for any integrable
real function $f \in L^1(\mathbb{R})$, scale $m \in \mathbb{N}$, and shift $k \in \mathbb{Z}$,
$2^{m/2 + 1} \int_0^{1/2} \mathrm{Re}\bigl(\hat{f}(2^{m+1}\pi t) e^{2 i \pi k t}\bigr)\,dt
= \int_{\mathbb{R}} f(x)\,\phi_{m,k}(x)\,dx$, where
$\hat{f}(\omega) = \int_{\mathbb{R}} f(x) e^{-i \omega x}\,dx$. -/
theorem re_fourier_mul_cexp_eq_integral_shannonScaling {f : ℝ → ℝ} (hf : Integrable f)
    (m : ℕ) (k : ℤ) :
    (2 : ℝ) ^ (((m : ℝ) / 2) + 1) *
        (∫ t in (0 : ℝ)..(1 / 2),
          ((∫ x : ℝ, (f x : ℂ) *
            Complex.exp (-Complex.I * ((2 : ℝ) ^ (m + 1) * Real.pi * t : ℝ) * x)) *
            Complex.exp (2 * Real.pi * Complex.I * k * t)).re) =
      ∫ x : ℝ, f x * shannonScaling m k x := by
  have h012 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h_re_integrand : ∀ t x : ℝ,
      ((f x : ℂ) * Complex.exp (-Complex.I * ((2 : ℝ) ^ (m + 1) * Real.pi * t : ℝ) * x) *
          Complex.exp (2 * Real.pi * Complex.I * k * t)).re =
        f x * Real.cos (2 * Real.pi * t * ((2 : ℝ) ^ m * x - k)) := by
    intro t x
    have hexp :
        Complex.exp (-Complex.I * ((2 : ℝ) ^ (m + 1) * Real.pi * t : ℝ) * x) *
          Complex.exp (2 * Real.pi * Complex.I * k * t) =
        Complex.exp ((-(2 * Real.pi * t * ((2 : ℝ) ^ m * x - k)) : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      rw [pow_succ]
      ring
    rw [mul_assoc, hexp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have h_inner_int : ∀ t : ℝ, Integrable (fun x : ℝ ↦
      (f x : ℂ) * Complex.exp (-Complex.I * ((2 : ℝ) ^ (m + 1) * Real.pi * t : ℝ) * x) *
        Complex.exp (2 * Real.pi * Complex.I * k * t)) := by
    intro t
    refine hf.norm.mono' ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
        (by fun_prop) |>.mul (by fun_prop)
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : ‖Complex.exp (-Complex.I * ((2 : ℝ) ^ (m + 1) * Real.pi * t : ℝ) * x)‖ = 1 := by
        rw [show -Complex.I * ((2 : ℝ) ^ (m + 1) * Real.pi * t : ℝ) * x =
          ((-( (2 : ℝ) ^ (m + 1) * Real.pi * t * x ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have h2 : ‖Complex.exp (2 * Real.pi * Complex.I * k * t)‖ = 1 := by
        rw [show 2 * Real.pi * Complex.I * k * t =
          (((2 * Real.pi * k * t : ℝ) : ℂ)) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [h1, h2, mul_one, mul_one]
  have h_lhs_eq : (∫ t in (0 : ℝ)..(1 / 2),
      ((∫ x : ℝ, (f x : ℂ) *
        Complex.exp (-Complex.I * ((2 : ℝ) ^ (m + 1) * Real.pi * t : ℝ) * x)) *
        Complex.exp (2 * Real.pi * Complex.I * k * t)).re) =
      ∫ t in (0 : ℝ)..(1 / 2), ∫ x : ℝ,
        f x * Real.cos (2 * Real.pi * t * ((2 : ℝ) ^ m * x - k)) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hmul : (∫ x : ℝ, (f x : ℂ) *
          Complex.exp (-Complex.I * ((2 : ℝ) ^ (m + 1) * Real.pi * t : ℝ) * x)) *
          Complex.exp (2 * Real.pi * Complex.I * k * t) =
        ∫ x : ℝ, (f x : ℂ) *
          Complex.exp (-Complex.I * ((2 : ℝ) ^ (m + 1) * Real.pi * t : ℝ) * x) *
          Complex.exp (2 * Real.pi * Complex.I * k * t) :=
      (MeasureTheory.integral_mul_const _ _).symm
    have hre := Complex.reCLM.integral_comp_comm (h_inner_int t)
    rw [hmul, ← Complex.reCLM_apply, ← hre]
    exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ h_re_integrand t x)
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (1 / 2))
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  let G : ℝ → ℝ → ℝ := fun t x ↦ f x * Real.cos (2 * Real.pi * t * ((2 : ℝ) ^ m * x - k))
  have hG_meas : AEStronglyMeasurable (Function.uncurry G) (μ.prod volume) :=
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      MeasureTheory.Measure.quasiMeasurePreserving_snd).mul
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Real.cos (2 * Real.pi * p.1 * ((2 : ℝ) ^ m * p.2 - k))).aestronglyMeasurable
  have hG_int : Integrable (Function.uncurry G) (μ.prod volume) := by
    have h_dom : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * |f p.2|) (μ.prod volume) :=
      (integrable_const (1 : ℝ)).mul_prod hf.abs
    refine h_dom.mono' hG_meas (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, Function.uncurry_apply_pair, abs_mul, one_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have h_swap := MeasureTheory.integral_integral_swap hG_int
  simp_rw [intervalIntegral.integral_of_le h012] at h_lhs_eq ⊢
  rw [h_lhs_eq]
  change (2 : ℝ) ^ (((m : ℝ) / 2) + 1) * (∫ t : ℝ, ∫ x : ℝ, G t x ∂volume ∂μ) = _
  rw [h_swap, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have h_inner_x : (∫ t : ℝ, G t x ∂μ) =
      f x * ∫ t in (0 : ℝ)..(1 / 2), Real.cos (2 * Real.pi * t * ((2 : ℝ) ^ m * x - k)) := by
    simp only [G, μ, MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le h012]
  rw [h_inner_x, shannonScaling_def]
  have h2pow : (2 : ℝ) ^ (((m : ℝ) / 2) + 1) = (2 : ℝ) ^ ((m : ℝ) / 2) * 2 := by
    rw [Real.rpow_add two_pos, Real.rpow_one]
  have hsinc := normSinc_eq_two_mul_integral_cos ((2 : ℝ) ^ m * x - k)
  calc
    (2 : ℝ) ^ (((m : ℝ) / 2) + 1) *
        (f x * ∫ t in (0 : ℝ)..(1 / 2), Real.cos (2 * Real.pi * t * ((2 : ℝ) ^ m * x - k)))
      = f x * ((2 : ℝ) ^ ((m : ℝ) / 2) *
          (2 * ∫ t in (0 : ℝ)..(1 / 2), Real.cos (2 * Real.pi * t * ((2 : ℝ) ^ m * x - k)))) := by
        rw [h2pow]; ring
    _ = f x * ((2 : ℝ) ^ ((m : ℝ) / 2) * normSinc ((2 : ℝ) ^ m * x - k)) := by rw [← hsinc]

/-! ### 2. Trigonometric Midpoint and Trapezoidal Rules on $[0, \pi]$ -/

/-- Midpoint quadrature node $\omega_j = \frac{\pi}{J}(j + 1/2)$ on $[0, \pi]$ for $0 \le j < J$. -/
def trigMidpointNode (J j : ℕ) : ℝ := (Real.pi / J) * ((j : ℝ) + 1 / 2)

/-- Composite midpoint approximation $\frac{1}{J} \sum_{j=0}^{J-1} \cos(\omega_j x)$
of $\mathrm{sinc}(x) = \frac{1}{\pi} \int_0^\pi \cos(t x)\,dt$. -/
def trigMidpointSum (x : ℝ) (J : ℕ) : ℝ :=
  (1 / (J : ℝ)) * ∑ j ∈ Finset.range J, Real.cos (trigMidpointNode J j * x)

/-- Composite trapezoidal approximation
$\frac{1}{J}\bigl(\frac{1}{2} + \frac{1}{2}\cos(\pi x) +
\sum_{j=1}^{J-1} \cos(\frac{\pi j}{J} x)\bigr)$ of $\mathrm{sinc}(x)$ ($0$ at $J = 0$). -/
def trigTrapezoidalSum (x : ℝ) (J : ℕ) : ℝ :=
  if J = 0 then 0 else
    (1 / (J : ℝ)) *
      (1 / 2 + (1 / 2) * Real.cos (Real.pi * x) +
        ∑ j ∈ Finset.Ico 1 J, Real.cos ((Real.pi * (j : ℝ) / J) * x))

theorem trigMidpointNode_def (J j : ℕ) :
    trigMidpointNode J j = (Real.pi / J) * ((j : ℝ) + 1 / 2) := rfl

theorem trigMidpointSum_def (x : ℝ) (J : ℕ) :
    trigMidpointSum x J =
      (1 / (J : ℝ)) * ∑ j ∈ Finset.range J, Real.cos (trigMidpointNode J j * x) := rfl

theorem trigTrapezoidalSum_def (x : ℝ) (J : ℕ) :
    trigTrapezoidalSum x J =
      if J = 0 then 0 else
        (1 / (J : ℝ)) *
          (1 / 2 + (1 / 2) * Real.cos (Real.pi * x) +
            ∑ j ∈ Finset.Ico 1 J, Real.cos ((Real.pi * (j : ℝ) / J) * x)) := rfl

@[simp, grind =]
theorem trigMidpointSum_zero_steps (x : ℝ) : trigMidpointSum x 0 = 0 := by
  simp [trigMidpointSum]

@[simp, grind =]
theorem trigTrapezoidalSum_zero_steps (x : ℝ) : trigTrapezoidalSum x 0 = 0 := by
  simp [trigTrapezoidalSum]

@[simp]
theorem trigMidpointSum_zero (J : ℕ) (hJ : 0 < J) : trigMidpointSum 0 J = 1 := by
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  simp [trigMidpointSum, hJ0]

@[simp]
theorem trigTrapezoidalSum_zero (J : ℕ) (hJ : 0 < J) : trigTrapezoidalSum 0 J = 1 := by
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  have h_sum : ((J : ℝ))⁻¹ * (1 / 2 + 1 / 2 + ((J - 1 : ℕ) : ℝ)) = 1 := by
    rw [Nat.cast_sub hJ, Nat.cast_one]
    field_simp [hJ0]
    ring
  simpa [trigTrapezoidalSum, hJ.ne'] using h_sum

/-- 1-based index form of `Quadrature.trigMidpointSum`:
$\frac{1}{J} \sum_{j=1}^J \cos\bigl(\frac{\pi}{J}(j - 1/2) x\bigr)$. -/
theorem trigMidpointSum_eq_sum_Icc (x : ℝ) (J : ℕ) :
    trigMidpointSum x J =
      (1 / (J : ℝ)) *
        ∑ j ∈ Finset.Icc 1 J, Real.cos (((Real.pi / J) * ((j : ℝ) - 1 / 2)) * x) := by
  rw [trigMidpointSum_def]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j₁ _ j₂ _ h
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _
    rw [trigMidpointNode_def, Nat.cast_add, Nat.cast_one]
    ring_nf

/-- Bridge between `Quadrature.trigMidpointSum` and
`PaperLib.Quadrature.compositeMidpointSum` on $[0, \pi]$. -/
theorem trigMidpointSum_eq_compositeMidpointSum (x : ℝ) (J : ℕ) :
    trigMidpointSum x J =
      (1 / Real.pi) * compositeMidpointSum (fun t ↦ Real.cos (t * x)) 0 Real.pi J := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  · rw [trigMidpointSum_def, compositeMidpointSum_def, sub_zero]
    have hmul : (1 / Real.pi) * (Real.pi / (J : ℝ)) = 1 / (J : ℝ) := by
      field_simp [Real.pi_ne_zero]
    rw [← mul_assoc, hmul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [trigMidpointNode_def]
    ring_nf

/-- Bridge between `Quadrature.trigTrapezoidalSum` and `intervalIntegral.compositeTrapezoidal` on
$[0, \pi]$. -/
theorem trigTrapezoidalSum_eq_compositeTrapezoidal (x : ℝ) (J : ℕ) :
    trigTrapezoidalSum x J =
      (1 / Real.pi) *
        intervalIntegral.compositeTrapezoidal (fun t ↦ Real.cos (t * x)) 0 Real.pi J := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  · rw [trigTrapezoidalSum_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hJ.ne'),
      intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico _ 0 Real.pi hJ.ne',
      intervalIntegral.trapezoidalStep_def, sub_zero]
    have hmul : (1 / Real.pi) * (Real.pi / (J : ℝ)) = 1 / (J : ℝ) := by
      field_simp [Real.pi_ne_zero]
    rw [← mul_assoc, hmul]
    congr 1
    simp only [zero_mul, Real.cos_zero, intervalIntegral.trapezoidalNode_def,
      intervalIntegral.trapezoidalStep_def, sub_zero, zero_add]
    have hsum : ∑ j ∈ Finset.Ico 1 J, Real.cos ((Real.pi * (j : ℝ) / J) * x) =
        ∑ k ∈ Finset.Ico 1 J, Real.cos (((k : ℝ) * (Real.pi / J)) * x) :=
      Finset.sum_congr rfl fun k _ ↦ by ring_nf
    rw [hsum]
    ring

/-! ### 3. Belov's Euler–Maclaurin Coefficients and $0.08$ Decay Ratio -/

/-- The $k$-th positive Belov midpoint Euler–Maclaurin coefficient
$b_k := (-1)^k\,\mathrm{midpointBernoulliCoeff}(k) = (1 - 2^{1 - 2k}) \frac{|B_{2k}|}{(2k)!}$. -/
def belovMidpointCoeff (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * midpointBernoulliCoeff k

/-- The $k$-th positive Belov trapezoidal Euler–Maclaurin coefficient
$a_k := (-1)^{k - 1} \frac{B_{2k}}{(2k)!} = \frac{|B_{2k}|}{(2k)!}$. -/
def belovTrapCoeff (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (k - 1) * ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ))

theorem belovMidpointCoeff_def (k : ℕ) :
    belovMidpointCoeff k = (-1 : ℝ) ^ k * midpointBernoulliCoeff k := rfl

theorem belovTrapCoeff_def (k : ℕ) :
    belovTrapCoeff k =
      (-1 : ℝ) ^ (k - 1) * ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) := rfl

@[simp, grind =]
theorem belovMidpointCoeff_one : belovMidpointCoeff 1 = 1 / 24 := by
  rw [belovMidpointCoeff_def, midpointBernoulliCoeff_one]
  norm_num

@[simp, grind =]
theorem belovTrapCoeff_one : belovTrapCoeff 1 = 1 / 12 := by
  rw [belovTrapCoeff_def]
  simp only [Nat.sub_self, pow_zero, one_mul, mul_one, bernoulli_two, Rat.cast_inv, Rat.cast_ofNat]
  norm_num [Nat.factorial]

/-- Relation $a_1 = 2 b_1$ between the leading trapezoidal and midpoint Euler–Maclaurin
coefficients. -/
theorem belovTrapCoeff_one_eq_two_mul : belovTrapCoeff 1 = 2 * belovMidpointCoeff 1 := by
  rw [belovTrapCoeff_one, belovMidpointCoeff_one]
  norm_num

private lemma belovMidpointCoeff_eq_mul_belovTrapCoeff {k : ℕ} (hk : 1 ≤ k) :
    belovMidpointCoeff k = (1 - 2 / (2 : ℝ) ^ (2 * k)) * belovTrapCoeff k := by
  rw [belovMidpointCoeff_def, midpointBernoulliCoeff_def, belovTrapCoeff_def]
  have hpow : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_add]
    ring
  rw [hpow]
  ring

/-- Zeta-series representation of `Quadrature.belovTrapCoeff k` for $k \ge 1$:
$a_k = \frac{2}{(2\pi)^{2k}} \sum_{n=1}^\infty \frac{1}{n^{2k}}$. -/
theorem belovTrapCoeff_eq_zeta {k : ℕ} (hk : 1 ≤ k) :
    belovTrapCoeff k =
      2 / (2 * Real.pi) ^ (2 * k) * ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k) := by
  have hk0 : k ≠ 0 := by omega
  have hfourier := hasSum_one_div_nat_pow_mul_cos hk0 (left_mem_Icc.mpr zero_le_one)
  simp only [mul_zero, Real.cos_zero, mul_one] at hfourier
  change HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 * k))
    ((-1 : ℝ) ^ (k + 1) * (2 * Real.pi) ^ (2 * k) / 2 / ((2 * k)! : ℝ) *
      bernoulliFun (2 * k) 0) at hfourier
  rw [bernoulliFun_eval_zero] at hfourier
  have htsum : ∑' n : ℕ, (1 / (n : ℝ) ^ (2 * k)) =
      (-1 : ℝ) ^ (k + 1) * (2 * Real.pi) ^ (2 * k) / 2 / ((2 * k)! : ℝ) *
        (_root_.bernoulli (2 * k) : ℝ) := hfourier.tsum_eq
  rw [htsum, belovTrapCoeff_def]
  have hsign : (-1 : ℝ) ^ (k + 1) = (-1 : ℝ) ^ (k - 1) := by
    rw [show k + 1 = (k - 1) + 2 by omega, pow_add]
    norm_num
  have h2pi_ne : (2 * Real.pi) ^ (2 * k) ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  rw [hsign]
  field_simp [h2pi_ne]

/-- Zeta-series representation of `Quadrature.belovMidpointCoeff k` for $k \ge 1$:
$b_k = \frac{2(1 - 2^{1 - 2k})}{(2\pi)^{2k}} \sum_{n=1}^\infty \frac{1}{n^{2k}}$. -/
theorem belovMidpointCoeff_eq_zeta {k : ℕ} (hk : 1 ≤ k) :
    belovMidpointCoeff k =
      2 * (1 - 2 / (2 : ℝ) ^ (2 * k)) / (2 * Real.pi) ^ (2 * k) *
        ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k) := by
  rw [belovMidpointCoeff_eq_mul_belovTrapCoeff hk, belovTrapCoeff_eq_zeta hk]
  ring

private lemma summable_one_div_nat_pow_two_mul {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 * k)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hasSum_zeta_two.summable
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [zero_pow (by omega : 2 * k ≠ 0)]
  · exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by exact_mod_cast hn) (by omega))

private lemma one_le_tsum_one_div_nat_pow_two_mul {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k) := by
  calc
    (1 : ℝ) = 1 / ((1 : ℕ) : ℝ) ^ (2 * k) := by simp
    _ ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k) :=
        (summable_one_div_nat_pow_two_mul hk).le_tsum 1 fun _ _ ↦ by positivity

private lemma tsum_one_div_nat_pow_two_mul_le_zeta_two {k : ℕ} (hk : 1 ≤ k) :
    ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k) ≤ Real.pi ^ 2 / 6 := by
  refine ((summable_one_div_nat_pow_two_mul hk).tsum_le_tsum (fun n ↦ ?_)
    hasSum_zeta_two.summable).trans_eq hasSum_zeta_two.tsum_eq
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [zero_pow (by omega : 2 * k ≠ 0)]
  · exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by exact_mod_cast hn) (by omega))

/-- Strict positivity of `Quadrature.belovTrapCoeff k` for every $k \ge 1$. -/
theorem belovTrapCoeff_pos {k : ℕ} (hk : 1 ≤ k) : 0 < belovTrapCoeff k := by
  rw [belovTrapCoeff_eq_zeta hk]
  have htsum : 0 < ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k) :=
    lt_of_lt_of_le zero_lt_one (one_le_tsum_one_div_nat_pow_two_mul hk)
  positivity

/-- Strict positivity of `Quadrature.belovMidpointCoeff k` for every $k \ge 1$. -/
theorem belovMidpointCoeff_pos {k : ℕ} (hk : 1 ≤ k) : 0 < belovMidpointCoeff k := by
  rw [belovMidpointCoeff_eq_mul_belovTrapCoeff hk]
  have hpow : (2 : ℝ) < (2 : ℝ) ^ (2 * k) := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ < (2 : ℝ) ^ (2 * k) := pow_lt_pow_right₀ one_lt_two (by omega)
  have hfac : 0 < 1 - 2 / (2 : ℝ) ^ (2 * k) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hpow)
  exact mul_pos hfac (belovTrapCoeff_pos hk)

/-- Belov's ratio inequality for trapezoidal Euler–Maclaurin coefficients:
for all $k \ge 2$, $a_k < 0.08\, a_{k-1}$. -/
theorem belovTrapCoeff_ratio_lt {k : ℕ} (hk : 2 ≤ k) :
    belovTrapCoeff k < (8 / 100 : ℝ) * belovTrapCoeff (k - 1) := by
  have hk1 : 1 ≤ k - 1 := by omega
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpow_eq : (2 * Real.pi) ^ (2 * k) = 4 * Real.pi ^ 2 * (2 * Real.pi) ^ (2 * (k - 1)) := by
    rw [show 2 * k = 2 + 2 * (k - 1) by omega, pow_add]
    ring
  have h_up : belovTrapCoeff k ≤
      2 / (2 * Real.pi) ^ (2 * k) * (Real.pi ^ 2 / 6) := by
    rw [belovTrapCoeff_eq_zeta (by omega)]
    exact mul_le_mul_of_nonneg_left (tsum_one_div_nat_pow_two_mul_le_zeta_two (by omega))
      (by positivity)
  have h_dn : 2 / (2 * Real.pi) ^ (2 * (k - 1)) ≤ belovTrapCoeff (k - 1) := by
    rw [belovTrapCoeff_eq_zeta hk1]
    exact le_mul_of_one_le_right (by positivity) (one_le_tsum_one_div_nat_pow_two_mul hk1)
  have h_24 : 2 / (2 * Real.pi) ^ (2 * k) * (Real.pi ^ 2 / 6) =
      (1 / 24 : ℝ) * (2 / (2 * Real.pi) ^ (2 * (k - 1))) := by
    rw [hpow_eq]
    field_simp [hpi.ne']
    ring
  have h_pos : 0 < 2 / (2 * Real.pi) ^ (2 * (k - 1)) := by positivity
  calc
    belovTrapCoeff k
      ≤ 2 / (2 * Real.pi) ^ (2 * k) * (Real.pi ^ 2 / 6) := h_up
    _ = (1 / 24 : ℝ) * (2 / (2 * Real.pi) ^ (2 * (k - 1))) := h_24
    _ < (8 / 100 : ℝ) * (2 / (2 * Real.pi) ^ (2 * (k - 1))) :=
        mul_lt_mul_of_pos_right (by norm_num) h_pos
    _ ≤ (8 / 100 : ℝ) * belovTrapCoeff (k - 1) :=
        mul_le_mul_of_nonneg_left h_dn (by norm_num)

private lemma bernoulli_four_eq : _root_.bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  norm_num

/-- Belov's ratio inequality for midpoint Euler–Maclaurin coefficients:
for all $k \ge 2$, $b_k < 0.08\, b_{k-1}$. -/
theorem belovMidpointCoeff_ratio_lt {k : ℕ} (hk : 2 ≤ k) :
    belovMidpointCoeff k < (8 / 100 : ℝ) * belovMidpointCoeff (k - 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have hb2 : belovMidpointCoeff 2 = 7 / 5760 := by
      rw [belovMidpointCoeff_def, midpointBernoulliCoeff_def, bernoulli_four_eq]
      norm_num [Nat.factorial]
    rw [hb2, show (2 : ℕ) - 1 = 1 from rfl, belovMidpointCoeff_one]
    norm_num
  · have hk1 : 1 ≤ k - 1 := by omega
    have hpow : (16 : ℝ) ≤ (2 : ℝ) ^ (2 * (k - 1)) := by
      have h16 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      rw [h16]
      exact pow_le_pow_right₀ one_le_two (by omega)
    have h_dn_fac : (7 / 8 : ℝ) ≤ 1 - 2 / (2 : ℝ) ^ (2 * (k - 1)) := by
      have : 2 / (2 : ℝ) ^ (2 * (k - 1)) ≤ 1 / 8 := by
        have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
          (by norm_num : (0 : ℝ) < 16) hpow
        linarith
      linarith
    have h_up_fac : 1 - 2 / (2 : ℝ) ^ (2 * k) ≤ 1 :=
      sub_le_self _ (by positivity)
    have hpi : 0 < Real.pi := Real.pi_pos
    have hpow_eq : (2 * Real.pi) ^ (2 * k) = 4 * Real.pi ^ 2 * (2 * Real.pi) ^ (2 * (k - 1)) := by
      rw [show 2 * k = 2 + 2 * (k - 1) by omega, pow_add]
      ring
    have h_up : belovMidpointCoeff k ≤
        2 / (2 * Real.pi) ^ (2 * k) * (Real.pi ^ 2 / 6) := by
      rw [belovMidpointCoeff_eq_zeta (by omega)]
      have h1 : 2 * (1 - 2 / (2 : ℝ) ^ (2 * k)) / (2 * Real.pi) ^ (2 * k) ≤
          2 / (2 * Real.pi) ^ (2 * k) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith
      exact mul_le_mul h1 (tsum_one_div_nat_pow_two_mul_le_zeta_two (by omega))
        (tsum_nonneg fun _ ↦ by positivity) (by positivity)
    have h_dn : (7 / 8 : ℝ) * (2 / (2 * Real.pi) ^ (2 * (k - 1))) ≤
        belovMidpointCoeff (k - 1) := by
      rw [belovMidpointCoeff_eq_zeta hk1]
      have hpos : (0 : ℝ) < (2 * Real.pi) ^ (2 * (k - 1)) := by positivity
      have h1 : (7 / 8 : ℝ) * (2 / (2 * Real.pi) ^ (2 * (k - 1))) ≤
          2 * (1 - 2 / (2 : ℝ) ^ (2 * (k - 1))) / (2 * Real.pi) ^ (2 * (k - 1)) := by
        rw [mul_div_assoc', div_le_div_iff₀ hpos hpos]
        nlinarith
      exact h1.trans (le_mul_of_one_le_right (by positivity)
        (one_le_tsum_one_div_nat_pow_two_mul hk1))
    have h_24 : 2 / (2 * Real.pi) ^ (2 * k) * (Real.pi ^ 2 / 6) =
        (1 / 24 : ℝ) * (2 / (2 * Real.pi) ^ (2 * (k - 1))) := by
      rw [hpow_eq]
      field_simp [hpi.ne']
      ring
    have h_pos : 0 < 2 / (2 * Real.pi) ^ (2 * (k - 1)) := by positivity
    calc
      belovMidpointCoeff k
        ≤ 2 / (2 * Real.pi) ^ (2 * k) * (Real.pi ^ 2 / 6) := h_up
      _ = (1 / 24 : ℝ) * (2 / (2 * Real.pi) ^ (2 * (k - 1))) := h_24
      _ < (8 / 100 : ℝ) * ((7 / 8 : ℝ) * (2 / (2 * Real.pi) ^ (2 * (k - 1)))) := by
          nlinarith
      _ ≤ (8 / 100 : ℝ) * belovMidpointCoeff (k - 1) :=
          mul_le_mul_of_nonneg_left h_dn (by norm_num)

private lemma coeff_le_geometric_of_ratio_lt {c : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hstep : ∀ k ≥ 2, c k ≤ r * c (k - 1)) :
    ∀ {k : ℕ}, 1 ≤ k → c k ≤ c 1 * r ^ (k - 1) := by
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction d with
  | zero => simp
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    have hm2 : 2 ≤ m + 2 := by omega
    have h_rec : c (m + 2) ≤ r * c (m + 1) := by
      simpa [show m + 2 - 1 = m + 1 by omega] using hstep (m + 2) hm2
    calc
      c (m + 1 + 1) = c (m + 2) := rfl
      _ ≤ r * c (m + 1) := h_rec
      _ ≤ r * (c 1 * r ^ (m + 1 - 1)) := mul_le_mul_of_nonneg_left (ih hm1) hr
      _ = c 1 * r ^ (m + 1 + 1 - 1) := by
          rw [show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega, pow_succ]
          ring

/-- Geometric majorant for `Quadrature.belovMidpointCoeff k`:
$b_k \le \frac{1}{24} \cdot 0.08^{k - 1}$ for all $k \ge 1$. -/
theorem belovMidpointCoeff_le_pow {k : ℕ} (hk : 1 ≤ k) :
    belovMidpointCoeff k ≤ (1 / 24 : ℝ) * (8 / 100 : ℝ) ^ (k - 1) := by
  have h := coeff_le_geometric_of_ratio_lt (c := belovMidpointCoeff) (r := 8 / 100)
    (by norm_num) (fun j hj ↦ (belovMidpointCoeff_ratio_lt hj).le) hk
  rwa [belovMidpointCoeff_one] at h

/-- Geometric majorant for `Quadrature.belovTrapCoeff k`:
$a_k \le \frac{1}{12} \cdot 0.08^{k - 1}$ for all $k \ge 1$. -/
theorem belovTrapCoeff_le_pow {k : ℕ} (hk : 1 ≤ k) :
    belovTrapCoeff k ≤ (1 / 12 : ℝ) * (8 / 100 : ℝ) ^ (k - 1) := by
  have h := coeff_le_geometric_of_ratio_lt (c := belovTrapCoeff) (r := 8 / 100)
    (by norm_num) (fun j hj ↦ (belovTrapCoeff_ratio_lt hj).le) hk
  rwa [belovTrapCoeff_one] at h

/-! ### 4. All-Orders, Second-Order, and Infinite Euler–Maclaurin Expansions of $\mathrm{sinc}$ -/

private lemma iteratedDeriv_cos_mul_even (k : ℕ) (x : ℝ) :
    ∀ t : ℝ, iteratedDeriv (2 * k) (fun s : ℝ ↦ Real.cos (s * x)) t =
      (-1 : ℝ) ^ k * x ^ (2 * k) * Real.cos (t * x) := by
  induction k with
  | zero =>
    intro t
    simp
  | succ m ih =>
    intro t
    have h_odd : ∀ u : ℝ, iteratedDeriv (2 * m + 1) (fun s : ℝ ↦ Real.cos (s * x)) u =
        (-1 : ℝ) ^ (m + 1) * x ^ (2 * m + 1) * Real.sin (u * x) := by
      intro u
      rw [iteratedDeriv_succ]
      have heq : iteratedDeriv (2 * m) (fun s : ℝ ↦ Real.cos (s * x)) =
          fun s : ℝ ↦ (-1 : ℝ) ^ m * x ^ (2 * m) * Real.cos (s * x) := funext ih
      rw [heq]
      have hd : HasDerivAt (fun s : ℝ ↦ (-1 : ℝ) ^ m * x ^ (2 * m) * Real.cos (s * x))
          ((-1 : ℝ) ^ m * x ^ (2 * m) * (-Real.sin (u * x) * x)) u := by
        have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (s * x)) (-Real.sin (u * x) * x) u := by
          simpa using ((hasDerivAt_id' u).mul_const x).cos
        exact hcos.const_mul _
      rw [hd.deriv, pow_succ (-1 : ℝ) m, pow_succ x (2 * m)]
      ring
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, iteratedDeriv_succ]
    have heq : iteratedDeriv (2 * m + 1) (fun s : ℝ ↦ Real.cos (s * x)) =
        fun s : ℝ ↦ (-1 : ℝ) ^ (m + 1) * x ^ (2 * m + 1) * Real.sin (s * x) := funext h_odd
    rw [heq]
    have hd : HasDerivAt (fun s : ℝ ↦ (-1 : ℝ) ^ (m + 1) * x ^ (2 * m + 1) * Real.sin (s * x))
        ((-1 : ℝ) ^ (m + 1) * x ^ (2 * m + 1) * (Real.cos (t * x) * x)) t := by
      have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (s * x)) (Real.cos (t * x) * x) t := by
        simpa using ((hasDerivAt_id' t).mul_const x).sin
      exact hsin.const_mul _
    rw [hd.deriv, pow_succ x (2 * m + 1)]
    ring

private lemma iteratedDeriv_cos_mul_odd (k : ℕ) (x t : ℝ) :
    iteratedDeriv (2 * k + 1) (fun s : ℝ ↦ Real.cos (s * x)) t =
      (-1 : ℝ) ^ (k + 1) * x ^ (2 * k + 1) * Real.sin (t * x) := by
  rw [iteratedDeriv_succ]
  have heq : iteratedDeriv (2 * k) (fun s : ℝ ↦ Real.cos (s * x)) =
      fun s : ℝ ↦ (-1 : ℝ) ^ k * x ^ (2 * k) * Real.cos (s * x) :=
    funext (iteratedDeriv_cos_mul_even k x)
  rw [heq]
  have hd : HasDerivAt (fun s : ℝ ↦ (-1 : ℝ) ^ k * x ^ (2 * k) * Real.cos (s * x))
      ((-1 : ℝ) ^ k * x ^ (2 * k) * (-Real.sin (t * x) * x)) t := by
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (s * x)) (-Real.sin (t * x) * x) t := by
      simpa using ((hasDerivAt_id' t).mul_const x).cos
    exact hcos.const_mul _
  rw [hd.deriv, pow_succ (-1 : ℝ) k, pow_succ x (2 * k)]
  ring

private lemma iteratedDeriv_cos_mul_boundary {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    iteratedDeriv (2 * k - 1) (fun s : ℝ ↦ Real.cos (s * x)) Real.pi -
        iteratedDeriv (2 * k - 1) (fun s : ℝ ↦ Real.cos (s * x)) 0 =
      (-1 : ℝ) ^ k * x ^ (2 * k - 1) * Real.sin (Real.pi * x) := by
  have hk_eq : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
  have hk1_eq : (k - 1) + 1 = k := by omega
  rw [hk_eq, iteratedDeriv_cos_mul_odd, iteratedDeriv_cos_mul_odd, hk1_eq, ← hk_eq]
  simp

/-- **Finite all-orders midpoint Euler–Maclaurin expansion of $\mathrm{sinc}(x)$**: for every
$x \in \mathbb{R}$, $J \ge 1$, and $R \ge 1$,
$\mathrm{sinc}(x) - \frac{1}{J}\sum_{j=1}^J \cos(\omega_j x) =
\frac{1}{\pi} \sum_{k=1}^R (-1)^{k+1} b_k \left(\frac{\pi}{J}\right)^{2k} x^{2k-1}
(-1)^k \sin(\pi x) - \frac{1}{\pi} E_{\mathrm{mid}, R}(x, J)$,
where $|E_{\mathrm{mid}, R}(x, J)| \le
(1 + 2 / 2^{2R}) \frac{\pi^3}{3} \left(\frac{|x|}{2 J}\right)^{2R}$. -/
theorem normSinc_eq_trigMidpointSum_add_eulerMaclaurin (x : ℝ) {J R : ℕ}
    (hJ : 0 < J) (hR : 1 ≤ R) :
    ∃ rem : ℝ,
      normSinc x - trigMidpointSum x J =
        ((1 / Real.pi) * ∑ k ∈ Finset.Icc 1 R,
          (-1 : ℝ) ^ (k + 1) * belovMidpointCoeff k * (Real.pi / J) ^ (2 * k) *
            x ^ (2 * k - 1) * (-1 : ℝ) ^ k * Real.sin (Real.pi * x)) + rem ∧
      |rem| ≤ (1 + 2 / (2 : ℝ) ^ (2 * R)) * (Real.pi ^ 2 / 3) * (|x| / (2 * J)) ^ (2 * R) := by
  let g : ℝ → ℝ := fun t ↦ Real.cos (t * x)
  have hg : ContDiff ℝ (2 * R) g := by fun_prop
  have hem := compositeMidpointSum_eulerMaclaurin_even (f := g) (a := 0) (b := Real.pi) hJ hR hg
  have hB : ∀ t ∈ Icc (0 : ℝ) Real.pi, |iteratedDeriv (2 * R) g t| ≤ |x| ^ (2 * R) := by
    intro t _
    change |iteratedDeriv (2 * R) (fun s : ℝ ↦ Real.cos (s * x)) t| ≤ |x| ^ (2 * R)
    rw [iteratedDeriv_cos_mul_even, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      ← abs_pow]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hrem_bd := abs_compositeMidpointSum_eulerMaclaurin_sub_le (f := g) (a := 0) (b := Real.pi)
    (B := |x| ^ (2 * R)) Real.pi_pos.le hJ hR hg hB
  simp only [sub_zero] at hem hrem_bd
  let S : ℝ := ∑ k ∈ Finset.Icc 1 R,
    midpointBernoulliCoeff k * (Real.pi / J) ^ (2 * k) *
      (iteratedDeriv (2 * k - 1) g Real.pi - iteratedDeriv (2 * k - 1) g 0)
  have hS_eq : -(1 / Real.pi) * S = (1 / Real.pi) * ∑ k ∈ Finset.Icc 1 R,
      (-1 : ℝ) ^ (k + 1) * belovMidpointCoeff k * (Real.pi / J) ^ (2 * k) *
        x ^ (2 * k - 1) * (-1 : ℝ) ^ k * Real.sin (Real.pi * x) := by
    dsimp only [S]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hbd := iteratedDeriv_cos_mul_boundary hk1 x
    have hmb : midpointBernoulliCoeff k = (-1 : ℝ) ^ k * belovMidpointCoeff k := by
      rw [belovMidpointCoeff_def, ← mul_assoc, ← pow_add, ← two_mul, (even_two_mul k).neg_one_pow,
        one_mul]
    have hsign : -((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) = (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k := by
      rw [pow_succ (-1 : ℝ) k]
      ring
    change -(1 / Real.pi) * (midpointBernoulliCoeff k * (Real.pi / J) ^ (2 * k) *
      (iteratedDeriv (2 * k - 1) (fun s : ℝ ↦ Real.cos (s * x)) Real.pi -
        iteratedDeriv (2 * k - 1) (fun s : ℝ ↦ Real.cos (s * x)) 0)) = _
    rw [hbd, hmb]
    calc
      -(1 / Real.pi) * (((-1 : ℝ) ^ k * belovMidpointCoeff k) * (Real.pi / J) ^ (2 * k) *
          ((-1 : ℝ) ^ k * x ^ (2 * k - 1) * Real.sin (Real.pi * x)))
        = (1 / Real.pi) * ((-((-1 : ℝ) ^ k * (-1 : ℝ) ^ k)) * belovMidpointCoeff k *
            (Real.pi / J) ^ (2 * k) * x ^ (2 * k - 1) * Real.sin (Real.pi * x)) := by ring
      _ = (1 / Real.pi) * (((-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k) * belovMidpointCoeff k *
            (Real.pi / J) ^ (2 * k) * x ^ (2 * k - 1) * Real.sin (Real.pi * x)) := by
          rw [hsign]
      _ = (1 / Real.pi) * ((-1 : ℝ) ^ (k + 1) * belovMidpointCoeff k * (Real.pi / J) ^ (2 * k) *
            x ^ (2 * k - 1) * (-1 : ℝ) ^ k * Real.sin (Real.pi * x)) := by ring
  refine ⟨-(1 / Real.pi) *
    (compositeMidpointSum g 0 Real.pi J - (∫ t in (0 : ℝ)..Real.pi, g t) - S), ?_, ?_⟩
  · rw [normSinc_eq_integral_cos, trigMidpointSum_eq_compositeMidpointSum, ← hS_eq]
    change (1 / Real.pi) * (∫ t in (0 : ℝ)..Real.pi, g t) -
      (1 / Real.pi) * compositeMidpointSum g 0 Real.pi J = _
    ring
  · rw [abs_mul, abs_neg, abs_one_div, abs_of_pos Real.pi_pos]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hJ_ne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
    refine (mul_le_mul_of_nonneg_left hrem_bd (by positivity)).trans_eq ?_
    have hpow2 : (2 * Real.pi) ^ (2 * R - 2) = (2 * Real.pi) ^ (2 * R) / (4 * Real.pi ^ 2) := by
      have hsplit : 2 * R = (2 * R - 2) + 2 := by omega
      conv_rhs => rw [hsplit, pow_add]
      field_simp [hpi_ne]
      ring
    rw [hpow2, div_pow]
    field_simp [hpi_ne, hJ_ne]
    ring

/-- **Finite all-orders trapezoidal Euler–Maclaurin expansion of $\mathrm{sinc}(x)$**: for every
$x \in \mathbb{R}$, $J \ge 1$, and $R \ge 1$,
$\mathrm{sinc}(x) - \mathrm{trigTrapezoidalSum}(x, J) =
\frac{1}{\pi} \sum_{k=1}^R a_k \left(\frac{\pi}{J}\right)^{2k} x^{2k-1} \sin(\pi x)
- \frac{1}{\pi} E_{\mathrm{trap}, R}(x, J)$,
where $|E_{\mathrm{trap}, R}(x, J)| \le \frac{\pi^3}{3} \left(\frac{|x|}{2 J}\right)^{2R}$. -/
theorem normSinc_eq_trigTrapezoidalSum_add_eulerMaclaurin (x : ℝ) {J R : ℕ}
    (hJ : 0 < J) (hR : 1 ≤ R) :
    ∃ rem : ℝ,
      normSinc x - trigTrapezoidalSum x J =
        ((1 / Real.pi) * ∑ k ∈ Finset.Icc 1 R,
          belovTrapCoeff k * (Real.pi / J) ^ (2 * k) *
            x ^ (2 * k - 1) * Real.sin (Real.pi * x)) + rem ∧
      |rem| ≤ (Real.pi ^ 2 / 3) * (|x| / (2 * J)) ^ (2 * R) := by
  let g : ℝ → ℝ := fun t ↦ Real.cos (t * x)
  have hg : ContDiff ℝ (2 * R) g := by fun_prop
  have hB : ∀ t ∈ Icc (0 : ℝ) Real.pi, |iteratedDeriv (2 * R) g t| ≤ |x| ^ (2 * R) := by
    intro t _
    change |iteratedDeriv (2 * R) (fun s : ℝ ↦ Real.cos (s * x)) t| ≤ |x| ^ (2 * R)
    rw [iteratedDeriv_cos_mul_even, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      ← abs_pow]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hrem_bd := abs_compositeTrapezoidal_eulerMaclaurin_sub_le (f := g) (a := 0) (b := Real.pi)
    (B := |x| ^ (2 * R)) Real.pi_pos.le hJ hR hg hB
  simp only [sub_zero] at hrem_bd
  let S : ℝ := ∑ k ∈ Finset.Icc 1 R,
    ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) * (Real.pi / J) ^ (2 * k) *
      (iteratedDeriv (2 * k - 1) g Real.pi - iteratedDeriv (2 * k - 1) g 0)
  have hS_eq : -(1 / Real.pi) * S = (1 / Real.pi) * ∑ k ∈ Finset.Icc 1 R,
      belovTrapCoeff k * (Real.pi / J) ^ (2 * k) * x ^ (2 * k - 1) * Real.sin (Real.pi * x) := by
    dsimp only [S]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hbd := iteratedDeriv_cos_mul_boundary hk1 x
    have htb : (_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) =
        (-1 : ℝ) ^ (k - 1) * belovTrapCoeff k := by
      rw [belovTrapCoeff_def, ← mul_assoc, ← pow_add, ← two_mul,
        (even_two_mul (k - 1)).neg_one_pow, one_mul]
    have hsign : -((-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ k) = 1 := by
      conv_rhs => rw [← (even_two_mul k).neg_one_pow]
      rw [show 2 * k = (k - 1) + k + 1 by omega, pow_add, pow_add]
      ring
    change -(1 / Real.pi) * (((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) *
      (Real.pi / J) ^ (2 * k) *
      (iteratedDeriv (2 * k - 1) (fun s : ℝ ↦ Real.cos (s * x)) Real.pi -
        iteratedDeriv (2 * k - 1) (fun s : ℝ ↦ Real.cos (s * x)) 0)) = _
    rw [hbd, htb]
    calc
      -(1 / Real.pi) * (((-1 : ℝ) ^ (k - 1) * belovTrapCoeff k) * (Real.pi / J) ^ (2 * k) *
          ((-1 : ℝ) ^ k * x ^ (2 * k - 1) * Real.sin (Real.pi * x)))
        = (1 / Real.pi) * ((-((-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ k)) * belovTrapCoeff k *
            (Real.pi / J) ^ (2 * k) * x ^ (2 * k - 1) * Real.sin (Real.pi * x)) := by ring
      _ = (1 / Real.pi) * (belovTrapCoeff k * (Real.pi / J) ^ (2 * k) *
            x ^ (2 * k - 1) * Real.sin (Real.pi * x)) := by rw [hsign, one_mul]
  refine ⟨-(1 / Real.pi) *
    (intervalIntegral.compositeTrapezoidal g 0 Real.pi J - (∫ t in (0 : ℝ)..Real.pi, g t) - S),
    ?_, ?_⟩
  · rw [normSinc_eq_integral_cos, trigTrapezoidalSum_eq_compositeTrapezoidal, ← hS_eq]
    change (1 / Real.pi) * (∫ t in (0 : ℝ)..Real.pi, g t) -
      (1 / Real.pi) * intervalIntegral.compositeTrapezoidal g 0 Real.pi J = _
    ring
  · rw [abs_mul, abs_neg, abs_one_div, abs_of_pos Real.pi_pos]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hJ_ne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
    refine (mul_le_mul_of_nonneg_left hrem_bd (by positivity)).trans_eq ?_
    have hpow2 : (2 * Real.pi) ^ (2 * R - 2) = (2 * Real.pi) ^ (2 * R) / (4 * Real.pi ^ 2) := by
      have hsplit : 2 * R = (2 * R - 2) + 2 := by omega
      conv_rhs => rw [hsplit, pow_add]
      field_simp [hpi_ne]
      ring
    rw [hpow2, div_pow]
    field_simp [hpi_ne, hJ_ne]
    ring

/-- **$O(|x|^3 / J^4)$ error bound for the second Euler–Maclaurin approximation of
$\mathrm{sinc}$**:
$\left|\mathrm{sinc}(x) - \left(\frac{1}{J}\sum_{j=1}^J \cos(\omega_j x) -
\frac{\pi x}{24 J^2}\sin(\pi x)\right)\right| \le
\frac{7 \pi^3 |x|^3}{5760 J^4} + \frac{9 \pi^3 |x|^4}{384 \cdot 16 J^4}$ for all $x \in \mathbb{R}$
and $J \ge 1$. -/
theorem abs_normSinc_sub_trigMidpointSum_second_order_le (x : ℝ) {J : ℕ} (hJ : 0 < J) :
    |normSinc x - (trigMidpointSum x J - (Real.pi * x / (24 * (J : ℝ) ^ 2)) *
        Real.sin (Real.pi * x))| ≤
      (7 / 5760 : ℝ) * Real.pi ^ 3 * |x| ^ 3 / (J : ℝ) ^ 4 +
        (9 / 8 : ℝ) * (Real.pi ^ 2 / 3) * (|x| / (2 * J)) ^ 4 := by
  obtain ⟨rem, h_eq, h_rem⟩ :=
    normSinc_eq_trigMidpointSum_add_eulerMaclaurin x hJ (R := 2) (by decide)
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_singleton] at h_eq
  have hb2 : belovMidpointCoeff 2 = 7 / 5760 := by
    rw [belovMidpointCoeff_def, midpointBernoulliCoeff_def, bernoulli_four_eq]
    norm_num [Nat.factorial]
  rw [belovMidpointCoeff_one, hb2] at h_eq
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hJ_ne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  have h_diff : normSinc x - (trigMidpointSum x J - (Real.pi * x / (24 * (J : ℝ) ^ 2)) *
      Real.sin (Real.pi * x)) =
      -(7 / 5760 : ℝ) * Real.pi ^ 3 * x ^ 3 / (J : ℝ) ^ 4 * Real.sin (Real.pi * x) + rem := by
    calc
      normSinc x - (trigMidpointSum x J - (Real.pi * x / (24 * (J : ℝ) ^ 2)) *
          Real.sin (Real.pi * x))
        = (normSinc x - trigMidpointSum x J) +
            (Real.pi * x / (24 * (J : ℝ) ^ 2)) * Real.sin (Real.pi * x) := by ring
      _ = _ := by
          rw [h_eq]
          norm_num
          field_simp [hpi_ne, hJ_ne]
          ring
  rw [h_diff]
  have hJ_nn : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
  have hterm2 : |-(7 / 5760 : ℝ) * Real.pi ^ 3 * x ^ 3 / (J : ℝ) ^ 4 * Real.sin (Real.pi * x)| ≤
      (7 / 5760 : ℝ) * Real.pi ^ 3 * |x| ^ 3 / (J : ℝ) ^ 4 := by
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans_eq ?_
    rw [abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 5760),
      abs_pow, abs_of_pos Real.pi_pos, abs_pow, abs_pow, abs_of_nonneg hJ_nn]
  have hrem4 : |rem| ≤ (9 / 8 : ℝ) * (Real.pi ^ 2 / 3) * (|x| / (2 * J)) ^ 4 := by
    simpa [show (1 + 2 / (2 : ℝ) ^ (2 * 2) : ℝ) = 9 / 8 by norm_num] using h_rem
  exact (abs_add_le _ _).trans (add_le_add hterm2 hrem4)

/-- **$O(|x|^3 / J^4)$ error bound for the first Euler–Maclaurin trapezoidal approximation of
$\mathrm{sinc}$**:
$\left|\mathrm{sinc}(x) - \left(\mathrm{trigTrapezoidalSum}(x, J) +
\frac{\pi x}{12 J^2}\sin(\pi x)\right)\right| \le
\frac{\pi^3 |x|^3}{720 J^4} + \frac{\pi^2}{3} \left(\frac{|x|}{2 J}\right)^4$ for all
$x \in \mathbb{R}$ and $J \ge 1$. -/
theorem abs_normSinc_sub_trigTrapezoidalSum_first_order_le (x : ℝ) {J : ℕ} (hJ : 0 < J) :
    |normSinc x - (trigTrapezoidalSum x J + (Real.pi * x / (12 * (J : ℝ) ^ 2)) *
        Real.sin (Real.pi * x))| ≤
      (1 / 720 : ℝ) * Real.pi ^ 3 * |x| ^ 3 / (J : ℝ) ^ 4 +
        (Real.pi ^ 2 / 3) * (|x| / (2 * J)) ^ 4 := by
  obtain ⟨rem, h_eq, h_rem⟩ :=
    normSinc_eq_trigTrapezoidalSum_add_eulerMaclaurin x hJ (R := 2) (by decide)
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_singleton] at h_eq
  have ha2 : belovTrapCoeff 2 = 1 / 720 := by
    rw [belovTrapCoeff_def, bernoulli_four_eq]
    norm_num [Nat.factorial]
  rw [belovTrapCoeff_one, ha2] at h_eq
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hJ_ne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  have h_diff : normSinc x - (trigTrapezoidalSum x J + (Real.pi * x / (12 * (J : ℝ) ^ 2)) *
      Real.sin (Real.pi * x)) =
      (1 / 720 : ℝ) * Real.pi ^ 3 * x ^ 3 / (J : ℝ) ^ 4 * Real.sin (Real.pi * x) + rem := by
    calc
      normSinc x - (trigTrapezoidalSum x J + (Real.pi * x / (12 * (J : ℝ) ^ 2)) *
          Real.sin (Real.pi * x))
        = (normSinc x - trigTrapezoidalSum x J) -
            (Real.pi * x / (12 * (J : ℝ) ^ 2)) * Real.sin (Real.pi * x) := by ring
      _ = _ := by
          rw [h_eq]
          norm_num
          field_simp [hpi_ne, hJ_ne]
          ring
  rw [h_diff]
  have hJ_nn : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
  have hterm2 : |(1 / 720 : ℝ) * Real.pi ^ 3 * x ^ 3 / (J : ℝ) ^ 4 * Real.sin (Real.pi * x)| ≤
      (1 / 720 : ℝ) * Real.pi ^ 3 * |x| ^ 3 / (J : ℝ) ^ 4 := by
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans_eq ?_
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 720),
      abs_pow, abs_of_pos Real.pi_pos, abs_pow, abs_pow, abs_of_nonneg hJ_nn]
  exact (abs_add_le _ _).trans (add_le_add hterm2 h_rem)

private lemma belov_series_summable_of_abs_lt {c : ℕ → ℝ}
    (hc_pos : ∀ k ≥ 1, 0 ≤ c k)
    (hc_le : ∀ k ≥ 1, c k ≤ 1 / (12 * (2 * Real.pi) ^ (2 * k - 2)))
    {x : ℝ} {J : ℕ} (hJ : 0 < J) (hxJ : |x| < 2 * (J : ℝ)) :
    Summable (fun k : ℕ ↦ (1 / Real.pi) * c (k + 1) * (Real.pi / J) ^ (2 * (k + 1)) *
      x ^ (2 * (k + 1) - 1) * Real.sin (Real.pi * x)) := by
  let r : ℝ := (|x| / (2 * J)) ^ 2
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 1 := by
    have h1 : |x| / (2 * J) < 1 := (div_lt_one (by positivity)).mpr hxJ
    have h0 : 0 ≤ |x| / (2 * J) := by positivity
    dsimp [r]
    nlinarith
  have hgeom : Summable (fun k : ℕ ↦ (Real.pi * |x| / (12 * (J : ℝ) ^ 2)) * r ^ k) :=
    (summable_geometric_of_lt_one hr_nn hr_lt).mul_left _
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_one_div, abs_of_pos hpi,
    abs_of_nonneg (hc_pos (k + 1) (by omega)), abs_pow, abs_of_pos (div_pos hpi hJpos), abs_pow]
  have hck := hc_le (k + 1) (by omega)
  have he2 : 2 * (k + 1) = 2 * k + 2 := by omega
  have he1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have he0 : 2 * (k + 1) - 2 = 2 * k := by omega
  rw [he0] at hck
  rw [he1, he2]
  calc
    (1 / Real.pi) * c (k + 1) * (Real.pi / J) ^ (2 * k + 2) * |x| ^ (2 * k + 1)
      ≤ (1 / Real.pi) * (1 / (12 * (2 * Real.pi) ^ (2 * k))) * (Real.pi / J) ^ (2 * k + 2) *
          |x| ^ (2 * k + 1) := by rw [one_div]; gcongr
    _ = (Real.pi * |x| / (12 * (J : ℝ) ^ 2)) * r ^ k := by
        dsimp [r]
        rw [← pow_mul ((|x| / (2 * (J : ℝ)))) 2 k, mul_pow (2 : ℝ) Real.pi (2 * k),
          div_pow Real.pi (J : ℝ) (2 * k + 2), pow_add Real.pi (2 * k) 2,
          pow_add (J : ℝ) (2 * k) 2, pow_add |x| (2 * k) 1, pow_one,
          div_pow |x| (2 * (J : ℝ)) (2 * k), mul_pow (2 : ℝ) (J : ℝ) (2 * k)]
        field_simp [hpi.ne', hJpos.ne']

private lemma hasSum_of_partial_sum_eulerMaclaurin {f : ℕ → ℝ} {L : ℝ} (C_rem : ℝ) {r : ℝ}
    (hf_sum : Summable f)
    (h_rem : ∀ R : ℕ, 1 ≤ R →
      ∃ rem : ℝ, L - (∑ k ∈ Finset.range R, f k) = rem ∧ |rem| ≤ C_rem * r ^ R)
    (hr_nn : 0 ≤ r) (hr_lt : r < 1) :
    HasSum f L := by
  have h_tend_sum : Tendsto (fun R : ℕ ↦ ∑ k ∈ Finset.range R, f k) atTop (𝓝 (∑' k : ℕ, f k)) :=
    hf_sum.tendsto_sum_tsum_nat
  have h_tend_err : Tendsto (fun R : ℕ ↦ L - ∑ k ∈ Finset.range R, f k) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R : ℕ ↦ C_rem * r ^ R) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with R hR
      obtain ⟨rem, h_eq, h_bd⟩ := h_rem R hR
      rwa [Real.norm_eq_abs, h_eq]
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).const_mul C_rem
  have h_tend_L : Tendsto (fun R : ℕ ↦ ∑ k ∈ Finset.range R, f k) atTop (𝓝 L) := by
    have h1 : Tendsto (fun R : ℕ ↦ L - (L - ∑ k ∈ Finset.range R, f k)) atTop (𝓝 (L - 0)) :=
      tendsto_const_nhds.sub h_tend_err
    simpa using h1
  have heq : ∑' k : ℕ, f k = L := tendsto_nhds_unique h_tend_sum h_tend_L
  exact heq ▸ hf_sum.hasSum

/-- **Belov's infinite second Euler–Maclaurin series expansion of $\mathrm{sinc}(x)$**: for all
$J \ge 1$ and $x \in \mathbb{R}$ with $|x| < 2 J$,
$\mathrm{sinc}(x) - \frac{1}{J}\sum_{j=1}^J \cos(\omega_j x) =
\frac{1}{\pi} \sum_{k=0}^\infty (-1)^{k+2} b_{k+1} \left(\frac{\pi}{J}\right)^{2k+2}
x^{2k+1} (-1)^{k+1} \sin(\pi x)$. -/
theorem hasSum_normSinc_sub_trigMidpointSum {x : ℝ} {J : ℕ}
    (hJ : 0 < J) (hxJ : |x| < 2 * (J : ℝ)) :
    HasSum (fun k : ℕ ↦ (1 / Real.pi) * (-1 : ℝ) ^ (k + 2) * belovMidpointCoeff (k + 1) *
      (Real.pi / J) ^ (2 * (k + 1)) * x ^ (2 * (k + 1) - 1) * (-1 : ℝ) ^ (k + 1) *
        Real.sin (Real.pi * x))
      (normSinc x - trigMidpointSum x J) := by
  let term : ℕ → ℝ := fun k ↦ (1 / Real.pi) * (-1 : ℝ) ^ (k + 2) * belovMidpointCoeff (k + 1) *
    (Real.pi / J) ^ (2 * (k + 1)) * x ^ (2 * (k + 1) - 1) * (-1 : ℝ) ^ (k + 1) *
      Real.sin (Real.pi * x)
  have hterm_eq : term = fun k : ℕ ↦ (1 / Real.pi) * (-belovMidpointCoeff (k + 1)) *
      (Real.pi / J) ^ (2 * (k + 1)) * x ^ (2 * (k + 1) - 1) * Real.sin (Real.pi * x) := by
    ext k
    dsimp [term]
    have hsign : (-1 : ℝ) ^ (k + 2) * (-1 : ℝ) ^ (k + 1) = -1 := by
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
      have hev : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (k + 1) = 1 := by
        rw [← pow_add, ← two_mul, (even_two_mul (k + 1)).neg_one_pow]
      linarith
    calc
      (1 / Real.pi) * (-1 : ℝ) ^ (k + 2) * belovMidpointCoeff (k + 1) *
          (Real.pi / J) ^ (2 * (k + 1)) * x ^ (2 * (k + 1) - 1) * (-1 : ℝ) ^ (k + 1) *
          Real.sin (Real.pi * x)
        = (1 / Real.pi) * (((-1 : ℝ) ^ (k + 2) * (-1 : ℝ) ^ (k + 1)) *
            belovMidpointCoeff (k + 1)) * (Real.pi / J) ^ (2 * (k + 1)) *
            x ^ (2 * (k + 1) - 1) * Real.sin (Real.pi * x) := by ring
      _ = (1 / Real.pi) * (-belovMidpointCoeff (k + 1)) * (Real.pi / J) ^ (2 * (k + 1)) *
            x ^ (2 * (k + 1) - 1) * Real.sin (Real.pi * x) := by rw [hsign, neg_one_mul]
  have h_sum_base := belov_series_summable_of_abs_lt
    (fun k hk ↦ (belovMidpointCoeff_pos hk).le)
    (fun k hk ↦ by
      have hpos := (belovMidpointCoeff_pos hk).le
      have habs := abs_midpointBernoulliCoeff_le hk
      rw [belovMidpointCoeff_def] at hpos ⊢
      have heq : |(-1 : ℝ) ^ k * midpointBernoulliCoeff k| = |midpointBernoulliCoeff k| := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rwa [← abs_of_nonneg hpos, heq])
    hJ hxJ
  have h_sum_term : Summable term := by
    rw [hterm_eq]
    refine h_sum_base.neg.congr fun k ↦ ?_
    ring
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hr_nn : 0 ≤ (|x| / (2 * J)) ^ 2 := by positivity
  have hr_lt : (|x| / (2 * J)) ^ 2 < 1 := by
    have h1 : |x| / (2 * J) < 1 := (div_lt_one (by positivity)).mpr hxJ
    have h0 : 0 ≤ |x| / (2 * J) := by positivity
    nlinarith
  refine hasSum_of_partial_sum_eulerMaclaurin (2 * (Real.pi ^ 2 / 3)) h_sum_term
    (fun R hR ↦ ?_) hr_nn hr_lt
  obtain ⟨rem, h_eq, h_bd⟩ := normSinc_eq_trigMidpointSum_add_eulerMaclaurin x hJ hR
  have h_bij : ∑ k ∈ Finset.Icc 1 R, (-1 : ℝ) ^ (k + 1) * belovMidpointCoeff k *
        (Real.pi / J) ^ (2 * k) * x ^ (2 * k - 1) * (-1 : ℝ) ^ k * Real.sin (Real.pi * x) =
      ∑ k ∈ Finset.range R, (-1 : ℝ) ^ (k + 2) * belovMidpointCoeff (k + 1) *
        (Real.pi / J) ^ (2 * (k + 1)) * x ^ (2 * (k + 1) - 1) * (-1 : ℝ) ^ (k + 1) *
        Real.sin (Real.pi * x) := by
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact Finset.mem_range.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ h
      rw [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega]
  have h_part : ∑ k ∈ Finset.range R, term k =
      (1 / Real.pi) * ∑ k ∈ Finset.Icc 1 R,
        (-1 : ℝ) ^ (k + 1) * belovMidpointCoeff k * (Real.pi / J) ^ (2 * k) *
          x ^ (2 * k - 1) * (-1 : ℝ) ^ k * Real.sin (Real.pi * x) := by
    rw [h_bij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [term]
    ring
  refine ⟨rem, by linarith, ?_⟩
  have h12 : (1 + 2 / (2 : ℝ) ^ (2 * R)) ≤ 2 := by
    have : 2 / (2 : ℝ) ^ (2 * R) ≤ 1 := by
      refine (div_le_one (by positivity)).mpr ?_
      calc
        (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (2 * R) := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    linarith
  calc
    |rem| ≤ (1 + 2 / (2 : ℝ) ^ (2 * R)) * (Real.pi ^ 2 / 3) * (|x| / (2 * J)) ^ (2 * R) := h_bd
    _ ≤ 2 * (Real.pi ^ 2 / 3) * (|x| / (2 * J)) ^ (2 * R) := by gcongr
    _ = (2 * (Real.pi ^ 2 / 3)) * ((|x| / (2 * J)) ^ 2) ^ R := by
        rw [← pow_mul, mul_comm 2 R]

/-- **Infinite first Euler–Maclaurin (trapezoidal) series expansion of $\mathrm{sinc}(x)$**: for all
$J \ge 1$ and $x \in \mathbb{R}$ with $|x| < 2 J$,
$\mathrm{sinc}(x) - \mathrm{trigTrapezoidalSum}(x, J) =
\frac{1}{\pi} \sum_{k=0}^\infty a_{k+1} \left(\frac{\pi}{J}\right)^{2k+2} x^{2k+1}
\sin(\pi x)$. -/
theorem hasSum_normSinc_sub_trigTrapezoidalSum {x : ℝ} {J : ℕ}
    (hJ : 0 < J) (hxJ : |x| < 2 * (J : ℝ)) :
    HasSum (fun k : ℕ ↦ (1 / Real.pi) * belovTrapCoeff (k + 1) *
      (Real.pi / J) ^ (2 * (k + 1)) * x ^ (2 * (k + 1) - 1) * Real.sin (Real.pi * x))
      (normSinc x - trigTrapezoidalSum x J) := by
  let term : ℕ → ℝ := fun k ↦ (1 / Real.pi) * belovTrapCoeff (k + 1) *
    (Real.pi / J) ^ (2 * (k + 1)) * x ^ (2 * (k + 1) - 1) * Real.sin (Real.pi * x)
  have h_sum_term := belov_series_summable_of_abs_lt
    (fun k hk ↦ (belovTrapCoeff_pos hk).le)
    (fun k hk ↦ by
      have hpos := (belovTrapCoeff_pos hk).le
      have habs := abs_bernoulli_even_div_factorial_le_pi hk
      rw [belovTrapCoeff_def] at hpos ⊢
      have heq : |(-1 : ℝ) ^ (k - 1) * ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ))| =
          |(_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)| := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rwa [← abs_of_nonneg hpos, heq])
    hJ hxJ
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hr_nn : 0 ≤ (|x| / (2 * J)) ^ 2 := by positivity
  have hr_lt : (|x| / (2 * J)) ^ 2 < 1 := by
    have h1 : |x| / (2 * J) < 1 := (div_lt_one (by positivity)).mpr hxJ
    have h0 : 0 ≤ |x| / (2 * J) := by positivity
    nlinarith
  refine hasSum_of_partial_sum_eulerMaclaurin (Real.pi ^ 2 / 3) h_sum_term
    (fun R hR ↦ ?_) hr_nn hr_lt
  obtain ⟨rem, h_eq, h_bd⟩ := normSinc_eq_trigTrapezoidalSum_add_eulerMaclaurin x hJ hR
  have h_bij : ∑ k ∈ Finset.Icc 1 R, belovTrapCoeff k * (Real.pi / J) ^ (2 * k) *
        x ^ (2 * k - 1) * Real.sin (Real.pi * x) =
      ∑ k ∈ Finset.range R, belovTrapCoeff (k + 1) * (Real.pi / J) ^ (2 * (k + 1)) *
        x ^ (2 * (k + 1) - 1) * Real.sin (Real.pi * x) := by
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact Finset.mem_range.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ h
      rw [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [show k - 1 + 1 = k by omega]
  have h_part : ∑ k ∈ Finset.range R, term k =
      (1 / Real.pi) * ∑ k ∈ Finset.Icc 1 R,
        belovTrapCoeff k * (Real.pi / J) ^ (2 * k) * x ^ (2 * k - 1) * Real.sin (Real.pi * x) := by
    rw [h_bij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [term]
    ring
  refine ⟨rem, by linarith, ?_⟩
  simpa [← pow_mul, mul_comm 2 R] using h_bd

/-- Explicit numerical bound $\pi \sqrt{0.08} < 0.89$. -/
theorem pi_mul_sqrt_eight_hundredths_lt : Real.pi * Real.sqrt (8 / 100) < 89 / 100 := by
  have hpi : Real.pi < 31416 / 10000 := by
    refine lt_of_lt_of_eq Real.pi_lt_d4 ?_
    norm_num
  have hsqrt : Real.sqrt (8 / 100) < 283 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt_nn : 0 ≤ Real.sqrt (8 / 100) := Real.sqrt_nonneg _
  have h1 : Real.pi * Real.sqrt (8 / 100) < (31416 / 10000 : ℝ) * (283 / 1000) :=
    mul_lt_mul' hpi.le hsqrt hsqrt_nn (by norm_num)
  linarith

private lemma abs_lt_two_mul_of_pi_sqrt_lt {x : ℝ} {J : ℕ}
    (h_cond : Real.pi * Real.sqrt (8 / 100) * |x| < J) : |x| < 2 * (J : ℝ) := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsq : (1 / 4 : ℝ) < Real.sqrt (8 / 100) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h34 : (1 / 2 : ℝ) < Real.pi * Real.sqrt (8 / 100) := by nlinarith
  have h12 : (1 / 2 : ℝ) * |x| ≤ Real.pi * Real.sqrt (8 / 100) * |x| :=
    mul_le_mul_of_nonneg_right h34.le (abs_nonneg x)
  linarith

private lemma belov_geometric_bound {c : ℕ → ℝ} {C₀ : ℝ}
    (hc_le : ∀ k ≥ 1, c k ≤ C₀ * (8 / 100 : ℝ) ^ (k - 1))
    {x : ℝ} {J : ℕ} (hJ : 0 < J) (h_cond : Real.pi * Real.sqrt (8 / 100) * |x| < J)
    {term : ℕ → ℝ}
    (hterm : ∀ k : ℕ, |term k| ≤ (1 / Real.pi) * c (k + 1) * (Real.pi / J) ^ (2 * (k + 1)) *
      |x| ^ (2 * (k + 1) - 1))
    {L : ℝ} (hsum : HasSum term L) :
    |L| ≤ (C₀ * Real.pi * |x| / (J : ℝ) ^ 2) *
      (1 / (1 - (8 / 100 : ℝ) * Real.pi ^ 2 * |x| ^ 2 / (J : ℝ) ^ 2)) := by
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hpi : 0 < Real.pi := Real.pi_pos
  let r : ℝ := (8 / 100 : ℝ) * Real.pi ^ 2 * |x| ^ 2 / (J : ℝ) ^ 2
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 1 := by
    have h0 : 0 ≤ Real.pi * Real.sqrt (8 / 100) * |x| := by positivity
    have hsq : (Real.pi * Real.sqrt (8 / 100) * |x|) ^ 2 < (J : ℝ) ^ 2 := by nlinarith
    have hsq_eq : (Real.pi * Real.sqrt (8 / 100) * |x|) ^ 2 =
        (8 / 100 : ℝ) * Real.pi ^ 2 * |x| ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    rw [hsq_eq] at hsq
    exact (div_lt_one (by positivity)).mpr hsq
  let maj : ℕ → ℝ := fun k ↦ (C₀ * Real.pi * |x| / (J : ℝ) ^ 2) * r ^ k
  have h_maj_sum : HasSum maj ((C₀ * Real.pi * |x| / (J : ℝ) ^ 2) * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr_nn hr_lt).mul_left _
  have h_pt : ∀ k : ℕ, |term k| ≤ maj k := fun k ↦ by
    have hck := hc_le (k + 1) (by omega)
    rw [Nat.add_sub_cancel] at hck
    refine (hterm k).trans ?_
    have he2 : 2 * (k + 1) = 2 * k + 2 := by omega
    have he1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [he1, he2]
    calc
      (1 / Real.pi) * c (k + 1) * (Real.pi / J) ^ (2 * k + 2) * |x| ^ (2 * k + 1)
        ≤ (1 / Real.pi) * (C₀ * (8 / 100 : ℝ) ^ k) * (Real.pi / J) ^ (2 * k + 2) *
            |x| ^ (2 * k + 1) := by rw [one_div]; gcongr
      _ = maj k := by
          dsimp [maj, r]
          rw [div_pow Real.pi (J : ℝ) (2 * k + 2), pow_add Real.pi (2 * k) 2,
            pow_add (J : ℝ) (2 * k) 2, pow_add |x| (2 * k) 1, pow_one,
            div_pow _ ((J : ℝ) ^ 2) k, mul_pow, mul_pow,
            ← pow_mul Real.pi 2 k, ← pow_mul |x| 2 k, ← pow_mul (J : ℝ) 2 k]
          field_simp [hpi.ne', hJpos.ne']
  have h_abs_sum : Summable (fun k : ℕ ↦ |term k|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) h_pt h_maj_sum.summable
  have h_norm_sum : Summable (fun k : ℕ ↦ ‖term k‖) := by
    simpa only [Real.norm_eq_abs] using h_abs_sum
  have h_le1 : |L| ≤ ∑' k : ℕ, |term k| := by
    rw [← hsum.tsum_eq]
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm h_norm_sum
  have h_le2 : ∑' k : ℕ, |term k| ≤ ∑' k : ℕ, maj k :=
    h_abs_sum.tsum_le_tsum h_pt h_maj_sum.summable
  rw [h_maj_sum.tsum_eq, ← one_div] at h_le2
  exact h_le1.trans h_le2

/-- **Belov's midpoint $\mathrm{sinc}$ quadrature error bound**: for all $x \in \mathbb{R}$ and
$J \ge 1$ satisfying $J > \pi \sqrt{0.08}\,|x|$,
$\left|\mathrm{sinc}(x) - \frac{1}{J}\sum_{j=1}^J \cos(\omega_j x)\right| \le
\frac{b_1 \pi |x|}{J^2} \cdot \frac{1}{1 - \frac{0.08\,\pi^2 |x|^2}{J^2}}$, where $b_1 = 1/24$. -/
theorem abs_normSinc_sub_trigMidpointSum_le {x : ℝ} {J : ℕ}
    (hJ : 0 < J) (h_cond : Real.pi * Real.sqrt (8 / 100) * |x| < J) :
    |normSinc x - trigMidpointSum x J| ≤
      (belovMidpointCoeff 1 * Real.pi * |x| / (J : ℝ) ^ 2) *
        (1 / (1 - (8 / 100 : ℝ) * Real.pi ^ 2 * |x| ^ 2 / (J : ℝ) ^ 2)) := by
  have hxJ := abs_lt_two_mul_of_pi_sqrt_lt h_cond
  have hsum := hasSum_normSinc_sub_trigMidpointSum hJ hxJ
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [belovMidpointCoeff_one]
  refine belov_geometric_bound (fun k hk ↦ belovMidpointCoeff_le_pow hk) hJ h_cond
    (fun k ↦ ?_) hsum
  rw [abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans_eq ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_one_div, abs_of_pos hpi,
    abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_of_nonneg (belovMidpointCoeff_pos (by omega)).le,
    abs_pow, abs_of_pos (div_pos hpi hJpos), abs_pow, abs_pow, abs_neg, abs_one, one_pow, mul_one]

/-- **Belov's trapezoidal $\mathrm{sinc}$ quadrature error bound**: for all $x \in \mathbb{R}$ and
$J \ge 1$ satisfying $J > \pi \sqrt{0.08}\,|x|$,
$\left|\mathrm{sinc}(x) - \mathrm{trigTrapezoidalSum}(x, J)\right| \le
\frac{a_1 \pi |x|}{J^2} \cdot \frac{1}{1 - \frac{0.08\,\pi^2 |x|^2}{J^2}}$, where
$a_1 = 2 b_1 = 1/12$. -/
theorem abs_normSinc_sub_trigTrapezoidalSum_le {x : ℝ} {J : ℕ}
    (hJ : 0 < J) (h_cond : Real.pi * Real.sqrt (8 / 100) * |x| < J) :
    |normSinc x - trigTrapezoidalSum x J| ≤
      (belovTrapCoeff 1 * Real.pi * |x| / (J : ℝ) ^ 2) *
        (1 / (1 - (8 / 100 : ℝ) * Real.pi ^ 2 * |x| ^ 2 / (J : ℝ) ^ 2)) := by
  have hxJ := abs_lt_two_mul_of_pi_sqrt_lt h_cond
  have hsum := hasSum_normSinc_sub_trigTrapezoidalSum hJ hxJ
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [belovTrapCoeff_one]
  refine belov_geometric_bound (fun k hk ↦ belovTrapCoeff_le_pow hk) hJ h_cond
    (fun k ↦ ?_) hsum
  rw [abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans_eq ?_
  rw [abs_mul, abs_mul, abs_mul, abs_one_div, abs_of_pos hpi,
    abs_of_nonneg (belovTrapCoeff_pos (by omega)).le,
    abs_pow, abs_of_pos (div_pos hpi hJpos), abs_pow]

/-- Sufficiency of $J \ge |x|$ ($J \ge 1$) for the Belov convergence condition
$J > \pi \sqrt{0.08}\,|x|$. -/
theorem pi_mul_sqrt_eight_hundredths_mul_abs_lt {x : ℝ} {J : ℕ}
    (hJ : 0 < J) (hxJ : |x| ≤ J) :
    Real.pi * Real.sqrt (8 / 100) * |x| < J := by
  have hpi := pi_mul_sqrt_eight_hundredths_lt
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  calc
    Real.pi * Real.sqrt (8 / 100) * |x| ≤ (89 / 100 : ℝ) * |x| :=
      mul_le_mul_of_nonneg_right hpi.le (abs_nonneg x)
    _ ≤ (89 / 100 : ℝ) * J := mul_le_mul_of_nonneg_left hxJ (by norm_num)
    _ < J := by linarith

/-! ### 5. Composite Simpson–Midpoint–Trapezoidal Combination and Sharpness Witnesses -/

/-- The $J$-panel composite Simpson quadrature sum on $[a, b]$ using $2J + 1$ nodes:
$\sum_{j=0}^{J-1} (x_{j+1} - x_j)\,\mathrm{simpsonAvg}(f, x_j, x_{j+1})$. -/
def compositeSimpsonSum (f : ℝ → ℝ) (a b : ℝ) (J : ℕ) : ℝ :=
  ∑ j ∈ Finset.range J,
    (intervalIntegral.trapezoidalNode a b J (j + 1) -
      intervalIntegral.trapezoidalNode a b J j) *
      simpsonAvg f (intervalIntegral.trapezoidalNode a b J j)
        (intervalIntegral.trapezoidalNode a b J (j + 1))

theorem compositeSimpsonSum_def (f : ℝ → ℝ) (a b : ℝ) (J : ℕ) :
    compositeSimpsonSum f a b J =
      ∑ j ∈ Finset.range J,
        (intervalIntegral.trapezoidalNode a b J (j + 1) -
          intervalIntegral.trapezoidalNode a b J j) *
          simpsonAvg f (intervalIntegral.trapezoidalNode a b J j)
            (intervalIntegral.trapezoidalNode a b J (j + 1)) := rfl

@[simp, grind =]
theorem compositeSimpsonSum_zero_steps (f : ℝ → ℝ) (a b : ℝ) :
    compositeSimpsonSum f a b 0 = 0 := by
  simp [compositeSimpsonSum]

/-- **Composite Simpson–midpoint–trapezoidal combination identity**: for every
$f : \mathbb{R} \to \mathbb{R}$, $a, b \in \mathbb{R}$, and $J \in \mathbb{N}$,
$S_J(f; a, b) = \frac{2}{3} M_J(f; a, b) + \frac{1}{3} T_J(f; a, b)$. -/
theorem compositeSimpsonSum_eq_two_thirds_midpoint_add_one_third_trapezoidal
    (f : ℝ → ℝ) (a b : ℝ) (J : ℕ) :
    compositeSimpsonSum f a b J =
      (2 / 3 : ℝ) * compositeMidpointSum f a b J +
        (1 / 3 : ℝ) * intervalIntegral.compositeTrapezoidal f a b J := by
  rw [compositeSimpsonSum_def, compositeMidpointSum_def,
    intervalIntegral.compositeTrapezoidal_def, ← mul_assoc, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.trapezoidalNode_succ_sub,
    intervalIntegral.trapezoidalRule_def, intervalIntegral.trapezoidalNode_succ_sub,
    simpsonAvg_def, intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalNode_def,
    intervalIntegral.trapezoidalStep_def]
  have hmid : (a + (j : ℝ) * ((b - a) / J) + (a + ((j + 1 : ℕ) : ℝ) * ((b - a) / J))) / 2 =
      a + ((j : ℝ) + 1 / 2) * ((b - a) / J) := by
    push_cast
    ring
  rw [hmid]
  ring

/-- **Cancellation of the first-derivative Euler–Maclaurin correction in Simpson's rule**:
$\frac{2}{3} c_{\mathrm{mid}, 1} + \frac{1}{3} \frac{B_2}{2!} = 0$. -/
theorem simpson_eulerMaclaurin_first_coeff_zero :
    (2 / 3 : ℝ) * midpointBernoulliCoeff 1 +
      (1 / 3 : ℝ) * ((_root_.bernoulli 2 : ℝ) / ((2 : ℕ)! : ℝ)) = 0 := by
  rw [midpointBernoulliCoeff_one, bernoulli_two]
  norm_num [Nat.factorial]

/-- **Sharpness witness for the Belov convergence threshold $|x| < 2 J$**: at $x = 2 J$ ($J \ge 1$),
$\mathrm{sinc}(2 J) = 0$ whereas $\mathrm{trigMidpointSum}(2 J, J) = -1$ and every term of the
Belov series vanishes, so $|\mathrm{sinc}(2 J) - \mathrm{trigMidpointSum}(2 J, J)| = 1 \ne 0$. -/
theorem trigMidpointSum_two_mul_eq_neg_one {J : ℕ} (hJ : 0 < J) :
    normSinc (2 * (J : ℝ)) = 0 ∧ trigMidpointSum (2 * (J : ℝ)) J = -1 := by
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  refine ⟨?_, ?_⟩
  · have h2J : (2 * (J : ℝ)) = ((2 * (J : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [h2J]
    exact normSinc_intCast (by omega)
  · rw [trigMidpointSum_def]
    have hcos : ∀ j ∈ Finset.range J, Real.cos (trigMidpointNode J j * (2 * (J : ℝ))) = -1 := by
      intro j _
      rw [trigMidpointNode_def]
      have harg : (Real.pi / J) * ((j : ℝ) + 1 / 2) * (2 * (J : ℝ)) =
          Real.pi + (j : ℝ) * (2 * Real.pi) := by
        field_simp [hJ0]
        ring
      rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_pi]
    rw [Finset.sum_congr rfl hcos, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hJ0]

end Quadrature
