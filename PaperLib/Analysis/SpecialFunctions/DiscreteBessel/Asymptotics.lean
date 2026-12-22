module

public import PaperLib.Analysis.SpecialFunctions.DiscreteBessel.Integral
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete Bessel Functions: Stationary-Phase Asymptotics and Four-Step Cancellation

This module establishes the stationary-phase angle interface, local complex Gaussian and quartic
phase-approximation estimates, the uniform large-time stationary-phase asymptotic expansion of the
Cuchta–Bohner–Slavík discrete Bessel function `Real.discreteBesselJ` ($J_m^c(t)$) for $c > 0$, and
the subleading $t^{-3/2}(1 + c^2)^{t/2}$ asymptotic profile of the four-step difference
$J_{2n}^c(t) - J_{2n+4}^c(t)$ in which the leading $t^{-1/2}(1 + c^2)^{t/2}$ terms cancel
identically.

## Main declarations

* `Real.discreteBesselPhaseAngle`, `Real.discreteBesselPhaseAngle_def`,
  `Real.one_add_sq_rpow_neg_one_div_two`, `Real.discreteBesselPhaseAngle_mem_Ioo`,
  `Real.cos_discreteBesselPhaseAngle`, `Real.sin_discreteBesselPhaseAngle`,
  `Real.sin_discreteBesselPhaseAngle_pos`, `Real.tan_discreteBesselPhaseAngle`,
  `Real.one_add_I_mul_eq_sqrt_mul_cexp`: stationary-phase angle $\theta = \arccos((1 + c^2)^{-1/2})$
  and trigonometric/polar evaluations.
* `Complex.integrable_cexp_even_phase`, `Complex.integral_cexp_even_phase`,
  `Complex.exists_norm_one_add_mul_cos_pow_sub_cexp_le`: improper complex Gaussian integral and
  local quartic even-phase approximation.
* `Real.exists_abs_discreteBesselJ_sub_cos_le`, `Real.isBigO_discreteBesselJ_sub_cos`: uniform
  large-time stationary-phase expansion of `Real.discreteBesselJ`.
* `Real.exists_abs_discreteBesselJ_two_mul_sub_add_four_le`,
  `Real.isBigO_discreteBesselJ_two_mul_sub_add_four`,
  `Real.tendsto_sqrt_mul_discreteBesselJ_two_mul_sub_add_four`: sharp subleading asymptotic
  expansion and normalized decay of $J_{2n}^c(t) - J_{2n+4}^c(t)$.

## References

* Amar Bašić, Lejla Smajlović, Zenan Šabanac, *Discrete Space-Time Wave Kernels on Regular
  Trees*, arXiv:2606.27083 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped ComplexConjugate Topology

/-! ### Part 1: Stationary-Phase Angle API -/

namespace Real

/-- Stationary-phase angle $\theta(c) = \arccos((1 + c^2)^{-1/2})$ governing the large-time
oscillatory phase of `Real.discreteBesselJ c m t` for $c > 0$. -/
def discreteBesselPhaseAngle (c : ℝ) : ℝ :=
  Real.arccos ((1 + c ^ 2) ^ (-1 / 2 : ℝ))

/-- Definitional unfolding of `Real.discreteBesselPhaseAngle`. -/
theorem discreteBesselPhaseAngle_def (c : ℝ) :
    c.discreteBesselPhaseAngle = Real.arccos ((1 + c ^ 2) ^ (-1 / 2 : ℝ)) :=
  rfl

/-- Algebraic identity `(1 + c ^ 2) ^ (-1 / 2 : ℝ) = (Real.sqrt (1 + c ^ 2))⁻¹` for all `c : ℝ`. -/
theorem one_add_sq_rpow_neg_one_div_two (c : ℝ) :
    (1 + c ^ 2) ^ (-1 / 2 : ℝ) = (Real.sqrt (1 + c ^ 2))⁻¹ := by
  have hpos : 0 < 1 + c ^ 2 := by positivity
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]

/-- Evaluation `Real.cos c.discreteBesselPhaseAngle = (Real.sqrt (1 + c ^ 2))⁻¹` for all `c : ℝ`. -/
@[simp, grind =]
theorem cos_discreteBesselPhaseAngle (c : ℝ) :
    Real.cos c.discreteBesselPhaseAngle = (Real.sqrt (1 + c ^ 2))⁻¹ := by
  have h1 : 1 ≤ Real.sqrt (1 + c ^ 2) :=
    (Real.le_sqrt zero_le_one (by positivity)).mpr (by nlinarith [sq_nonneg c])
  have hnn : 0 ≤ (Real.sqrt (1 + c ^ 2))⁻¹ := by positivity
  rw [discreteBesselPhaseAngle_def, one_add_sq_rpow_neg_one_div_two]
  exact Real.cos_arccos (by linarith) (inv_le_one_of_one_le₀ h1)

section PosParam

variable {c : ℝ}

/-- For `0 < c`, `c.discreteBesselPhaseAngle` lies strictly in `(0, π / 2)`. -/
theorem discreteBesselPhaseAngle_mem_Ioo (hc : 0 < c) :
    c.discreteBesselPhaseAngle ∈ Set.Ioo 0 (Real.pi / 2) := by
  rw [discreteBesselPhaseAngle_def, one_add_sq_rpow_neg_one_div_two, Set.mem_Ioo,
    Real.arccos_pos, Real.arccos_lt_pi_div_two]
  have hgt1 : 1 < Real.sqrt (1 + c ^ 2) :=
    (Real.lt_sqrt zero_le_one).mpr (by nlinarith [sq_pos_of_pos hc])
  exact ⟨inv_lt_one_of_one_lt₀ hgt1, by positivity⟩

/-- For `0 < c`, `Real.sin c.discreteBesselPhaseAngle = c / Real.sqrt (1 + c ^ 2)`. -/
theorem sin_discreteBesselPhaseAngle (hc : 0 < c) :
    Real.sin c.discreteBesselPhaseAngle = c / Real.sqrt (1 + c ^ 2) := by
  have hpos : 0 < 1 + c ^ 2 := by positivity
  have hsub : 1 - (1 + c ^ 2)⁻¹ = c ^ 2 / (1 + c ^ 2) := by field_simp [hpos.ne']; ring
  rw [discreteBesselPhaseAngle_def, one_add_sq_rpow_neg_one_div_two, Real.sin_arccos, inv_pow,
    Real.sq_sqrt hpos.le, hsub, Real.sqrt_div (sq_nonneg c), Real.sqrt_sq hc.le]

/-- For `0 < c`, `0 < Real.sin c.discreteBesselPhaseAngle`. -/
theorem sin_discreteBesselPhaseAngle_pos (hc : 0 < c) :
    0 < Real.sin c.discreteBesselPhaseAngle := by
  rw [sin_discreteBesselPhaseAngle hc]; positivity

/-- For `0 < c`, `Real.tan c.discreteBesselPhaseAngle = c`. -/
@[simp, grind =]
theorem tan_discreteBesselPhaseAngle (hc : 0 < c) :
    Real.tan c.discreteBesselPhaseAngle = c := by
  have hsqrt : Real.sqrt (1 + c ^ 2) ≠ 0 := by positivity
  rw [Real.tan_eq_sin_div_cos, sin_discreteBesselPhaseAngle hc, cos_discreteBesselPhaseAngle]
  field_simp [hsqrt]

/-- Polar factorization `(1 : ℂ) + Complex.I * c = √(1 + c ^ 2) * exp (I * θ)` for `0 < c`. -/
theorem one_add_I_mul_eq_sqrt_mul_cexp (hc : 0 < c) :
    (1 : ℂ) + Complex.I * (c : ℂ) =
      (Real.sqrt (1 + c ^ 2) : ℂ) * Complex.exp (Complex.I * (c.discreteBesselPhaseAngle : ℂ)) := by
  have hsqrt : (Real.sqrt (1 + c ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [show Complex.I * (c.discreteBesselPhaseAngle : ℂ) =
      (c.discreteBesselPhaseAngle : ℂ) * Complex.I by ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    cos_discreteBesselPhaseAngle, sin_discreteBesselPhaseAngle hc]
  push_cast
  field_simp [hsqrt]

end PosParam

end Real

/-! ### Part 2: Complex Gaussian Integral and Local Even-Phase Approximation -/

namespace Complex

private lemma even_phase_re (θ τ v : ℝ) :
    (-(τ : ℂ) * ((Real.sin θ ^ 2 : ℂ) + Complex.I * (Real.sin θ * Real.cos θ)) *
      (v : ℂ) ^ 2 / 2).re = -τ * (Real.sin θ ^ 2 / 2) * v ^ 2 := by
  simp only [div_ofNat_re, mul_re, mul_im, neg_re, neg_im, add_re, add_im, I_re, I_im,
    ← ofReal_pow, ofReal_re, ofReal_im]; ring

private lemma even_phase_unit_re (θ v : ℝ) :
    (-(((Real.sin θ ^ 2 : ℂ) + Complex.I * (Real.sin θ * Real.cos θ)) * (v : ℂ) ^ 2 / 2)).re =
      -(Real.sin θ ^ 2 * v ^ 2 / 2) := by
  simp only [div_ofNat_re, mul_re, mul_im, neg_re, add_re, add_im, I_re, I_im,
    ← ofReal_pow, ofReal_re, ofReal_im]; ring

private lemma even_phase_polar (θ : ℝ) :
    (Real.sin θ ^ 2 : ℂ) + Complex.I * (Real.sin θ * Real.cos θ) =
      (Real.sin θ : ℂ) * Complex.exp (Complex.I * ((Real.pi : ℂ) / 2 - θ)) := by
  have hexp : Complex.exp (Complex.I * ((Real.pi : ℂ) / 2 - θ)) =
      (Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ) := by
    rw [show Complex.I * ((Real.pi : ℂ) / 2 - θ) = (((Real.pi / 2 - θ : ℝ) : ℂ) * Complex.I) by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]; ring
  rw [hexp]; push_cast; ring

/-- Absolute integrability of the complex even-phase Gaussian
`v ↦ exp (-τ * (sin θ ^ 2 + I * (sin θ * cos θ)) * v ^ 2 / 2)` for `θ ∈ (0, π / 2)` and `0 < τ`. -/
theorem integrable_cexp_even_phase {θ τ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (hτ : 0 < τ) :
    Integrable fun v : ℝ ↦
      Complex.exp
        (-(τ : ℂ) * ((Real.sin θ ^ 2 : ℂ) + Complex.I * (Real.sin θ * Real.cos θ)) *
          (v : ℂ) ^ 2 / 2) := by
  let b : ℂ := (τ : ℂ) * ((Real.sin θ ^ 2 : ℂ) + Complex.I * (Real.sin θ * Real.cos θ)) / 2
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hb_re : 0 < b.re := by
    have hre : b.re = τ * Real.sin θ ^ 2 / 2 := by
      dsimp only [b]; simp only [div_ofNat_re, mul_re, mul_im, add_re, add_im, I_re, I_im,
        ← ofReal_pow, ofReal_re, ofReal_im]; ring
    rw [hre]; positivity
  convert integrable_cexp_neg_mul_sq hb_re using 2 with v
  dsimp only [b]; congr 1; ring

/-- Exact evaluation of the improper complex Gaussian integral for curvature
`a = sin θ ^ 2 + I * (sin θ * cos θ)` with `θ ∈ (0, π / 2)` and `0 < τ`. -/
theorem integral_cexp_even_phase {θ τ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (hτ : 0 < τ) :
    (∫ v : ℝ,
        Complex.exp
          (-(τ : ℂ) * ((Real.sin θ ^ 2 : ℂ) + Complex.I * (Real.sin θ * Real.cos θ)) *
            (v : ℂ) ^ 2 / 2)) =
      (Real.sqrt (2 * Real.pi / (τ * Real.sin θ)) : ℂ) *
        Complex.exp (Complex.I * ((θ : ℂ) / 2 - (Real.pi : ℂ) / 4)) := by
  let a : ℂ := (Real.sin θ ^ 2 : ℂ) + Complex.I * (Real.sin θ * Real.cos θ)
  let b : ℂ := (τ : ℂ) * a / 2
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hb_re : 0 < b.re := by
    have hre : b.re = τ * Real.sin θ ^ 2 / 2 := by
      dsimp only [b, a]; simp only [div_ofNat_re, mul_re, mul_im, add_re, add_im, I_re, I_im,
        ← ofReal_pow, ofReal_re, ofReal_im]; ring
    rw [hre]; positivity
  have heq : (fun v : ℝ ↦ Complex.exp (-(τ : ℂ) * a * (v : ℂ) ^ 2 / 2)) =
      fun v : ℝ ↦ Complex.exp (-b * (v : ℂ) ^ 2) := by ext v; dsimp only [b]; congr 1; ring
  change (∫ v : ℝ, Complex.exp (-(τ : ℂ) * a * (v : ℂ) ^ 2 / 2)) = _
  rw [heq, integral_gaussian_complex hb_re]
  let R : ℝ := 2 * Real.pi / (τ * Real.sin θ)
  have hR_pos : 0 < R := by positivity
  have hpi_div_b :
      (Real.pi : ℂ) / b = (R : ℂ) * Complex.exp (Complex.I * ((θ : ℂ) - (Real.pi : ℂ) / 2)) := by
    have hτ_ne : (τ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ.ne'
    have hsin_ne : (Real.sin θ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsin_pos.ne'
    have hexp_prod :
        Complex.exp (Complex.I * ((θ : ℂ) - (Real.pi : ℂ) / 2)) *
            Complex.exp (Complex.I * ((Real.pi : ℂ) / 2 - θ)) = 1 := by
      rw [← Complex.exp_add, show Complex.I * ((θ : ℂ) - (Real.pi : ℂ) / 2) +
          Complex.I * ((Real.pi : ℂ) / 2 - θ) = 0 by ring, Complex.exp_zero]
    have hb_ne : b ≠ 0 := fun hb0 ↦ by rw [hb0, zero_re] at hb_re; exact lt_irrefl 0 hb_re
    rw [div_eq_iff hb_ne]; dsimp only [b, R, a]
    rw [even_phase_polar, ofReal_div, ofReal_mul, ofReal_mul, ofReal_ofNat]
    calc
      (Real.pi : ℂ)
        = (2 * (Real.pi : ℂ) / ((τ : ℂ) * (Real.sin θ : ℂ))) *
            ((τ : ℂ) * (Real.sin θ : ℂ) / 2) *
            (Complex.exp (Complex.I * ((θ : ℂ) - (Real.pi : ℂ) / 2)) *
              Complex.exp (Complex.I * ((Real.pi : ℂ) / 2 - θ))) := by
          rw [hexp_prod]; field_simp [hτ_ne, hsin_ne]
      _ = 2 * (Real.pi : ℂ) / ((τ : ℂ) * (Real.sin θ : ℂ)) *
            Complex.exp (Complex.I * ((θ : ℂ) - (Real.pi : ℂ) / 2)) *
            ((τ : ℂ) * ((Real.sin θ : ℂ) *
              Complex.exp (Complex.I * ((Real.pi : ℂ) / 2 - θ))) / 2) := by ring
  have hpi_b_ne : (Real.pi : ℂ) / b ≠ 0 := by
    rw [hpi_div_b]; exact mul_ne_zero (ofReal_ne_zero.mpr hR_pos.ne') (Complex.exp_ne_zero _)
  have him_eq : (Complex.I * ((θ : ℂ) - (Real.pi : ℂ) / 2)).im = θ - Real.pi / 2 := by
    rw [show Complex.I * ((θ : ℂ) - (Real.pi : ℂ) / 2) =
        (((θ - Real.pi / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring, mul_I_im, ofReal_re]
  rw [Complex.cpow_def_of_ne_zero hpi_b_ne, hpi_div_b,
    Complex.log_ofReal_mul hR_pos (Complex.exp_ne_zero _),
    Complex.log_exp (by rw [him_eq]; linarith [hθ.1, Real.pi_pos])
      (by rw [him_eq]; linarith [hθ.2, Real.pi_pos]),
    add_mul, Complex.exp_add]
  have hsqrt_R : Complex.exp ((Real.log R : ℂ) * (1 / 2 : ℂ)) = (Real.sqrt R : ℂ) := by
    rw [show (Real.log R : ℂ) * (1 / 2 : ℂ) = ((Real.log R / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hR_pos]; congr 2; ring
  rw [hsqrt_R]; congr 1; congr 1; ring

private lemma norm_pow_sub_pow_le_mul_max (z w : ℂ) :
    ∀ t : ℕ, ‖z ^ t - w ^ t‖ ≤ (t : ℝ) * ‖z - w‖ * max ‖z‖ ‖w‖ ^ (t - 1)
  | 0 => by simp
  | 1 => by simp
  | t + 2 => by
    have hM : 0 ≤ max ‖z‖ ‖w‖ := le_max_of_le_left (norm_nonneg z)
    have hsplit : z ^ (t + 2) - w ^ (t + 2) =
        z * (z ^ (t + 1) - w ^ (t + 1)) + (z - w) * w ^ (t + 1) := by ring
    have ih := norm_pow_sub_pow_le_mul_max z w (t + 1)
    simp only [Nat.add_sub_cancel] at ih ⊢
    calc
      ‖z ^ (t + 2) - w ^ (t + 2)‖
        ≤ ‖z‖ * ‖z ^ (t + 1) - w ^ (t + 1)‖ + ‖z - w‖ * ‖w‖ ^ (t + 1) := by
          rw [hsplit, ← norm_pow, ← norm_mul, ← norm_mul]; exact norm_add_le _ _
      _ ≤ max ‖z‖ ‖w‖ * ((↑(t + 1) : ℝ) * ‖z - w‖ * max ‖z‖ ‖w‖ ^ t) +
            ‖z - w‖ * max ‖z‖ ‖w‖ ^ (t + 1) :=
          add_le_add (mul_le_mul (le_max_left _ _) ih (norm_nonneg _) hM)
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _) (norm_nonneg _))
      _ = (↑(t + 2) : ℝ) * ‖z - w‖ * max ‖z‖ ‖w‖ ^ (t + 1) := by push_cast; rw [pow_succ]; ring

private lemma norm_cexp_sub_one_le_of_re_nonpos {u : ℂ} (hu : u.re ≤ 0) :
    ‖Complex.exp u - 1‖ ≤ ‖u‖ := by
  let f : ℝ → ℂ := fun s ↦ Complex.exp ((s : ℂ) * u)
  let f' : ℝ → ℂ := fun s ↦ Complex.exp ((s : ℂ) * u) * u
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (f' s) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * u) u s := by
      simpa using (ofRealCLM.hasDerivAt (x := s)).mul_const u
    exact hlin.cexp
  have hint : IntervalIntegrable f' volume 0 1 :=
    (by fun_prop : Continuous f').intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [show f 1 - f 0 = Complex.exp u - 1 by simp [f]] at hftc; rw [← hftc]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := ‖u‖)
    fun s hs ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hs; dsimp only [f']
      rw [norm_mul, Complex.norm_exp, re_ofReal_mul]
      exact (mul_le_mul_of_nonneg_right
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs.1.le hu))
        (norm_nonneg u)).trans_eq (one_mul _)

private lemma norm_cexp_sub_one_sub_le_of_re_nonpos {u : ℂ} (hu : u.re ≤ 0) :
    ‖Complex.exp u - 1 - u‖ ≤ ‖u‖ ^ 2 / 2 := by
  let g : ℝ → ℂ := fun s ↦ Complex.exp ((s : ℂ) * u) - 1 - (s : ℂ) * u
  let g' : ℝ → ℂ := fun s ↦ (Complex.exp ((s : ℂ) * u) - 1) * u
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' s) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * u) u s := by
      simpa using (ofRealCLM.hasDerivAt (x := s)).mul_const u
    exact ((hlin.cexp.sub_const 1).sub hlin).congr_deriv (by dsimp only [g']; ring)
  have hint : IntervalIntegrable g' volume 0 1 :=
    (by fun_prop : Continuous g').intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [show g 1 - g 0 = Complex.exp u - 1 - u by simp [g]] at hftc; rw [← hftc]
  have hdom_int : IntervalIntegrable (fun s : ℝ ↦ s * ‖u‖ ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun s : ℝ ↦ s * ‖u‖ ^ 2).intervalIntegrable _ _
  have hle : ‖∫ s in (0 : ℝ)..1, g' s‖ ≤ ∫ s in (0 : ℝ)..1, s * ‖u‖ ^ 2 := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ hdom_int
    refine Filter.Eventually.of_forall fun s hs ↦ ?_
    have hs_re : ((s : ℂ) * u).re ≤ 0 := by
      rw [re_ofReal_mul]; exact mul_nonpos_of_nonneg_of_nonpos hs.1.le hu
    dsimp only [g']; rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (norm_cexp_sub_one_le_of_re_nonpos hs_re)
      (norm_nonneg u)).trans_eq (by rw [norm_mul, norm_real, Real.norm_of_nonneg hs.1.le]; ring)
  have hp : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ x ^ 2 * ‖u‖ ^ 2 / 2) (s * ‖u‖ ^ 2) s := fun s _ ↦
    (((hasDerivAt_pow 2 s).mul_const (‖u‖ ^ 2)).div_const 2).congr_deriv (by ring)
  exact hle.trans_eq ((intervalIntegral.integral_eq_sub_of_hasDerivAt hp hdom_int).trans (by ring))

private lemma abs_one_sub_cos_sub_sq_div_two_le (v : ℝ) :
    |1 - Real.cos v - v ^ 2 / 2| ≤ v ^ 4 / 24 := by
  wlog hv : 0 ≤ v
  · simpa [Real.cos_neg, even_iff_two_dvd] using this (-v) (by linarith)
  have hlow : 0 ≤ v ^ 2 / 2 - (1 - Real.cos v) := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := v)]
  let f : ℝ → ℝ := fun x ↦ x ^ 4 / 24 - (x ^ 2 / 2 - (1 - Real.cos x))
  let f' : ℝ → ℝ := fun x ↦ x ^ 3 / 6 - (x - Real.sin x)
  have hderiv : ∀ x ∈ Set.uIcc 0 v, HasDerivAt f (f' x) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 4 / 24) (4 * x ^ 3 / 24) x := by
      simpa using (hasDerivAt_pow 4 x).div_const 24
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) (2 * x / 2) x := by
      simpa using (hasDerivAt_pow 2 x).div_const 2
    have h3 : HasDerivAt (fun y : ℝ ↦ 1 - Real.cos y) (Real.sin x) x := by
      simpa using (Real.hasDerivAt_cos x).const_sub 1
    exact (h1.sub (h2.sub h3)).congr_deriv (by dsimp only [f']; ring)
  have hint : IntervalIntegrable f' volume 0 v :=
    (by fun_prop : Continuous f').intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hf'_nn : 0 ≤ ∫ x in (0 : ℝ)..v, f' x :=
    intervalIntegral.integral_nonneg hv fun x hx ↦ by
      dsimp only [f']; linarith [Real.sin_ge_sub_cube hx.1]
  rw [hftc, show f 0 = 0 by simp [f], sub_zero] at hf'_nn; dsimp only [f] at hf'_nn
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma sq_div_two_le_sin_sq_of_abs_le_half {v : ℝ} (hv : |v| ≤ 1 / 2) :
    v ^ 2 / 2 ≤ Real.sin v ^ 2 := by
  have hv_nn : 0 ≤ |v| := abs_nonneg v
  have hcube : |v| - |v| ^ 3 / 6 ≤ Real.sin |v| := Real.sin_ge_sub_cube hv_nn
  have hv3 : |v| ^ 3 ≤ (1 / 4 : ℝ) * |v| := by
    calc |v| ^ 3 = |v| ^ 2 * |v| := by ring
      _ ≤ (1 / 4 : ℝ) * |v| := mul_le_mul_of_nonneg_right (by nlinarith) hv_nn
  have hsin_abs : Real.sin |v| = |Real.sin v| := by
    rcases le_total 0 v with hv0 | hv0
    · rw [abs_of_nonneg hv0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hv0
        (by linarith [abs_le.mp hv, Real.two_le_pi]))]
    · rw [abs_of_nonpos hv0, ← abs_neg (Real.sin v), ← Real.sin_neg, abs_of_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by linarith [abs_le.mp hv, Real.two_le_pi]))]
  have hsq := pow_le_pow_left₀ (by positivity)
    (show (23 / 24 : ℝ) * |v| ≤ |Real.sin v| by linarith) 2
  rw [mul_pow, sq_abs, sq_abs] at hsq; nlinarith [sq_nonneg v]

/-- Local quartic even-phase approximation and outer exponential damping bound for
`(1 + I * c * cos v) ^ t` when `0 < c`, with stationary-phase angle
`θ = arccos ((1 + c ^ 2) ^ (-1 / 2))` and complex curvature
`a = sin θ ^ 2 + I * (sin θ * cos θ)`. -/
theorem exists_norm_one_add_mul_cos_pow_sub_cexp_le {c : ℝ} (hc : 0 < c) :
    let θ : ℝ := Real.arccos ((1 + c ^ 2) ^ (-1 / 2 : ℝ))
    let a : ℂ := (Real.sin θ ^ 2 : ℂ) + Complex.I * (Real.sin θ * Real.cos θ)
    ∃ δ ∈ Set.Ioo 0 (Real.pi / 2), ∃ K > 0,
      (∀ v ∈ Set.Icc (-δ) δ, ∀ t : ℕ, 1 ≤ t →
        ‖(1 + Complex.I * (c : ℂ) * Real.cos v) ^ t -
            (1 + Complex.I * (c : ℂ)) ^ t * Complex.exp (-(t : ℂ) * a * (v : ℂ) ^ 2 / 2)‖ ≤
          K * (1 + c ^ 2) ^ ((t : ℝ) / 2) * (t : ℝ) * v ^ 4 *
            Real.exp (-(t : ℝ) * Real.sin θ ^ 2 * v ^ 2 / 4)) ∧
      (∀ v ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2), δ ≤ |v| →
        ‖(1 + Complex.I * (c : ℂ) * Real.cos v : ℂ)‖ ≤
          Real.sqrt (1 + c ^ 2) * Real.sqrt (1 - Real.sin θ ^ 2 * Real.sin δ ^ 2)) := by
  dsimp only; rw [← Real.discreteBesselPhaseAngle_def c]
  set θ : ℝ := c.discreteBesselPhaseAngle
  set a : ℂ := (Real.sin θ ^ 2 : ℂ) + Complex.I * (Real.sin θ * Real.cos θ)
  have hsin_θ : Real.sin θ = c / Real.sqrt (1 + c ^ 2) := Real.sin_discreteBesselPhaseAngle hc
  have hcos_θ : Real.cos θ = (Real.sqrt (1 + c ^ 2))⁻¹ := Real.cos_discreteBesselPhaseAngle c
  have hsin_pos : 0 < Real.sin θ := Real.sin_discreteBesselPhaseAngle_pos hc
  have hc1_pos : 0 < 1 + c ^ 2 := by positivity
  have hsin_sq_eq : Real.sin θ ^ 2 = c ^ 2 / (1 + c ^ 2) := by
    rw [hsin_θ, div_pow, Real.sq_sqrt hc1_pos.le]
  have h1ic_ne : (1 : ℂ) + Complex.I * (c : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre
  have ha_eq : a = Complex.I * (c : ℂ) / (1 + Complex.I * (c : ℂ)) := by
    rw [eq_div_iff h1ic_ne]; dsimp only [a]
    have hsc : Real.sin θ * Real.cos θ = c / (1 + c ^ 2) := by
      rw [hsin_θ, hcos_θ, ← div_eq_mul_inv, div_div, ← sq, Real.sq_sqrt hc1_pos.le]
    rw [← ofReal_pow, ← ofReal_mul, hsin_sq_eq, hsc]
    have hc1_ne : (1 : ℂ) + (c : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hc1_pos.ne'
    push_cast; field_simp [hc1_ne]; ring_nf; rw [Complex.I_sq]; ring
  have ha_norm_le : ‖a‖ ≤ 1 := by
    have ha_norm : ‖a‖ = Real.sin θ := by
      dsimp only [a]
      rw [even_phase_polar, norm_mul, norm_real, Real.norm_of_nonneg hsin_pos.le,
        show Complex.I * ((Real.pi : ℂ) / 2 - θ) = (((Real.pi / 2 - θ : ℝ) : ℂ) * Complex.I) by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [ha_norm]; exact Real.sin_le_one θ
  have h1ic_norm : ‖(1 : ℂ) + Complex.I * (c : ℂ)‖ = Real.sqrt (1 + c ^ 2) := by
    rw [Real.one_add_I_mul_eq_sqrt_mul_cexp hc, norm_mul, norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),
      show Complex.I * (c.discreteBesselPhaseAngle : ℂ) =
        ((c.discreteBesselPhaseAngle : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hnorm_cos : ∀ v : ℝ,
      ‖(1 : ℂ) + Complex.I * (c : ℂ) * Real.cos v‖ =
        Real.sqrt (1 + c ^ 2) * Real.sqrt (1 - Real.sin θ ^ 2 * Real.sin v ^ 2) := fun v ↦ by
    have hre : ((1 : ℂ) + Complex.I * (c : ℂ) * (Real.cos v : ℂ)).re = 1 := by
      simp only [add_re, one_re, mul_re, I_re, I_im, ofReal_re, ofReal_im]; ring
    have him : ((1 : ℂ) + Complex.I * (c : ℂ) * (Real.cos v : ℂ)).im = c * Real.cos v := by
      simp only [add_im, one_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]; ring
    rw [Complex.norm_def, Complex.normSq_apply, hre, him, ← Real.sqrt_mul hc1_pos.le]
    congr 1; rw [hsin_sq_eq]; field_simp [hc1_pos.ne']
    linear_combination c ^ 2 * Real.cos_sq' v
  refine ⟨1 / 2, ⟨by norm_num, by linarith [Real.two_le_pi]⟩, 1, zero_lt_one, ?_, ?_⟩
  · intro v hv t ht
    have hv_abs : |v| ≤ 1 / 2 := abs_le.mpr hv
    let z : ℂ := 1 - a * (1 - Real.cos v)
    let w : ℂ := Complex.exp (-a * (v : ℂ) ^ 2 / 2)
    have hfac : (1 : ℂ) + Complex.I * (c : ℂ) * Real.cos v =
        ((1 : ℂ) + Complex.I * (c : ℂ)) * z := by
      dsimp only [z]; rw [ha_eq]; field_simp [h1ic_ne]; ring
    have hw_pow : w ^ t = Complex.exp (-(t : ℂ) * a * (v : ℂ) ^ 2 / 2) := by
      dsimp only [w]; rw [← Complex.exp_natCast_mul]; congr 1; ring
    have hpow_c : Real.sqrt (1 + c ^ 2) ^ t = (1 + c ^ 2) ^ ((t : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hc1_pos.le]; congr 1; ring
    rw [hfac, mul_pow, ← hw_pow, ← mul_sub, norm_mul, norm_pow, h1ic_norm, hpow_c]
    have hzw_diff : ‖z - w‖ ≤ (1 / 6 : ℝ) * v ^ 4 := by
      let u : ℂ := -a * (v : ℂ) ^ 2 / 2
      have hu_re : u.re ≤ 0 := by
        have hre : u.re = -(Real.sin θ ^ 2 * v ^ 2 / 2) := by
          dsimp only [u, a]; rw [neg_mul, neg_div]; exact even_phase_unit_re θ v
        rw [hre]; linarith [sq_nonneg (Real.sin θ * v)]
      have h1 : ‖-a * ((1 - (Real.cos v : ℂ)) - (v : ℂ) ^ 2 / 2)‖ ≤ v ^ 4 / 24 := by
        rw [show (1 - (Real.cos v : ℂ)) - (v : ℂ) ^ 2 / 2 =
            ((1 - Real.cos v - v ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
          norm_mul, norm_neg, norm_real, Real.norm_eq_abs]
        exact (mul_le_mul ha_norm_le (abs_one_sub_cos_sub_sq_div_two_le v)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h2 : ‖Complex.exp u - 1 - u‖ ≤ v ^ 4 / 8 := by
        have hu_norm : ‖u‖ ≤ v ^ 2 / 2 := by
          dsimp only [u]
          rw [norm_div, norm_mul, norm_neg, norm_pow, norm_real, Real.norm_eq_abs, sq_abs,
            Complex.norm_ofNat]
          exact (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right ha_norm_le (sq_nonneg v)) zero_le_two).trans_eq (by ring)
        exact (norm_cexp_sub_one_sub_le_of_re_nonpos hu_re).trans
          ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg u) hu_norm 2)
            zero_le_two).trans_eq (by ring))
      rw [show z - w = -a * ((1 - (Real.cos v : ℂ)) - (v : ℂ) ^ 2 / 2) -
          (Complex.exp u - 1 - u) by dsimp only [z, w, u]; ring]
      exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    have hz_le : ‖z‖ ≤ Real.exp (-Real.sin θ ^ 2 * v ^ 2 / 4) := by
      have hz_norm : ‖z‖ = Real.sqrt (1 - Real.sin θ ^ 2 * Real.sin v ^ 2) := by
        have hm := congrArg Norm.norm hfac
        rw [hnorm_cos v, norm_mul, h1ic_norm] at hm
        exact mul_left_cancel₀ (by positivity : Real.sqrt (1 + c ^ 2) ≠ 0) hm.symm
      have hsub_le : 1 - Real.sin θ ^ 2 * Real.sin v ^ 2 ≤
          Real.exp (-Real.sin θ ^ 2 * v ^ 2 / 2) := by
        have hlin_exp := Real.add_one_le_exp (-Real.sin θ ^ 2 * v ^ 2 / 2)
        have hmul_sin := mul_le_mul_of_nonneg_left
          (sq_div_two_le_sin_sq_of_abs_le_half hv_abs) (sq_nonneg (Real.sin θ))
        linarith
      rw [hz_norm]
      exact (Real.sqrt_le_sqrt hsub_le).trans_eq
        (by rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring)
    have hw_le : ‖w‖ ≤ Real.exp (-Real.sin θ ^ 2 * v ^ 2 / 4) := by
      have hw_norm : ‖w‖ = Real.exp (-Real.sin θ ^ 2 * v ^ 2 / 2) := by
        dsimp only [w, a]; rw [Complex.norm_exp]; congr 1
        rw [neg_mul, neg_div, even_phase_unit_re θ v]; ring
      rw [hw_norm]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (Real.sin θ * v)])
    have hpow_max :
        max ‖z‖ ‖w‖ ^ (t - 1) ≤ 2 * Real.exp (-(t : ℝ) * Real.sin θ ^ 2 * v ^ 2 / 4) := by
      have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-Real.sin θ ^ 2 * v ^ 2 / 4) := by
        have hprod : Real.sin θ ^ 2 * v ^ 2 ≤ 1 / 4 :=
          (mul_le_mul (Real.sin_sq_le_one θ) (by nlinarith [abs_le.mp hv_abs] : v ^ 2 ≤ 1 / 4)
            (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
        linarith [Real.add_one_le_exp (-Real.sin θ ^ 2 * v ^ 2 / 4)]
      have hpow1 := pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg z)) (max_le hz_le hw_le)
        (t - 1)
      have hexp_split :
          Real.exp (-Real.sin θ ^ 2 * v ^ 2 / 4) ^ (t - 1) *
              Real.exp (-Real.sin θ ^ 2 * v ^ 2 / 4) =
            Real.exp (-(t : ℝ) * Real.sin θ ^ 2 * v ^ 2 / 4) := by
        rw [← pow_succ, Nat.sub_add_cancel ht, ← Real.exp_natCast_mul]; congr 1; ring
      have hp_nn : 0 ≤ Real.exp (-Real.sin θ ^ 2 * v ^ 2 / 4) ^ (t - 1) := by positivity
      exact hpow1.trans ((show Real.exp (-Real.sin θ ^ 2 * v ^ 2 / 4) ^ (t - 1) ≤
        2 * (Real.exp (-Real.sin θ ^ 2 * v ^ 2 / 4) ^ (t - 1) *
          Real.exp (-Real.sin θ ^ 2 * v ^ 2 / 4)) by nlinarith).trans_eq (by rw [hexp_split]))
    have hzt_wt :
        ‖z ^ t - w ^ t‖ ≤
          (t : ℝ) * v ^ 4 * Real.exp (-(t : ℝ) * Real.sin θ ^ 2 * v ^ 2 / 4) := by
      calc
        ‖z ^ t - w ^ t‖
          ≤ (t : ℝ) * ((1 / 6 : ℝ) * v ^ 4) *
              (2 * Real.exp (-(t : ℝ) * Real.sin θ ^ 2 * v ^ 2 / 4)) :=
            (norm_pow_sub_pow_le_mul_max z w t).trans
              (mul_le_mul (mul_le_mul_of_nonneg_left hzw_diff (Nat.cast_nonneg t)) hpow_max
                (pow_nonneg (le_max_of_le_left (norm_nonneg z)) _) (by positivity))
        _ ≤ (t : ℝ) * v ^ 4 * Real.exp (-(t : ℝ) * Real.sin θ ^ 2 * v ^ 2 / 4) := by
            have hnn : 0 ≤ (t : ℝ) * v ^ 4 * Real.exp (-(t : ℝ) * Real.sin θ ^ 2 * v ^ 2 / 4) := by
              positivity
            linarith
    exact (mul_le_mul_of_nonneg_left hzt_wt (by positivity)).trans_eq (by ring)
  · intro v hv hδv
    rw [hnorm_cos v]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    have hsin_mono : Real.sin (1 / 2 : ℝ) ≤ Real.sin |v| :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hv.1], hv.2⟩) hδv
    have hsin_abs_sq : Real.sin |v| ^ 2 = Real.sin v ^ 2 := by
      rcases le_total 0 v with hv0 | hv0
      · rw [abs_of_nonneg hv0]
      · rw [abs_of_nonpos hv0, Real.sin_neg, neg_sq]
    have hsin_sq_ge : Real.sin (1 / 2 : ℝ) ^ 2 ≤ Real.sin v ^ 2 := by
      rw [← hsin_abs_sq]
      exact pow_le_pow_left₀
        (Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.two_le_pi]))
        hsin_mono 2
    nlinarith [sq_nonneg (Real.sin θ)]

end Complex

/-! ### Part 3: Uniform Stationary-Phase Asymptotic Expansion of $J_m^c(t)$ -/

namespace Real

private lemma neg_I_pow_eq_cexp (m : ℕ) :
    (-Complex.I) ^ m = Complex.exp (-Complex.I * (m : ℂ) * (Real.pi : ℂ) / 2) := by
  have hnegI : -Complex.I = Complex.exp (((-Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have harg : (m : ℂ) * (((-Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
      -Complex.I * (m : ℂ) * (Real.pi : ℂ) / 2 := by push_cast; ring
  conv_lhs => rw [hnegI, ← Complex.exp_natCast_mul]
  rw [harg]

private lemma discreteBesselJ_eq_re_centered_integral (c : ℝ) (m t : ℕ) :
    Real.discreteBesselJ c m t =
      Real.pi⁻¹ *
        ((-Complex.I) ^ m *
          ∫ v in (-Real.pi / 2)..(Real.pi / 2),
            (1 + Complex.I * (c : ℂ) * Real.cos v) ^ t *
              Complex.exp (Complex.I * (m : ℂ) * v)).re := by
  rw [Real.discreteBesselJ_eq_re_integral]
  let F : ℝ → ℂ := fun u ↦
    (1 - Complex.I * (c : ℂ) * Real.sin u) ^ t * Complex.exp (Complex.I * (m : ℂ) * u)
  have hF_int : ∀ a b : ℝ, IntervalIntegrable F volume a b :=
    fun a b ↦ (by fun_prop : Continuous F).intervalIntegrable a b
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hF_int (-Real.pi) 0)
    (hF_int 0 Real.pi)
  have hconj_pt : ∀ u : ℝ, F (-u) = conj (F u) := fun u ↦ by
    dsimp only [F]
    have hexp_conj :
        conj (Complex.exp (Complex.I * (m : ℂ) * u)) =
          Complex.exp (Complex.I * (m : ℂ) * ((-u : ℝ) : ℂ)) := by
      rw [← Complex.exp_conj]; congr 1
      simp only [map_mul, Complex.conj_I, map_natCast, Complex.conj_ofReal, Complex.ofReal_neg]
      ring
    rw [map_mul, map_pow, hexp_conj]
    congr 2
    simp only [Real.sin_neg, Complex.ofReal_neg, map_sub, map_one, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    ring
  have hre_right : (∫ u in (0 : ℝ)..Real.pi, F u).re = (∫ u in (-Real.pi)..0, F u).re := by
    have hneg := intervalIntegral.integral_comp_neg F (a := 0) (b := Real.pi)
    rw [neg_zero] at hneg
    have hF_neg_int : IntervalIntegrable (fun u : ℝ ↦ F (-u)) volume 0 Real.pi :=
      (by fun_prop : Continuous fun u : ℝ ↦ F (-u)).intervalIntegrable 0 Real.pi
    have hr1 := (Complex.reCLM.intervalIntegral_comp_comm (hF_int 0 Real.pi)).symm
    have hr2 := (Complex.reCLM.intervalIntegral_comp_comm hF_neg_int).symm
    rw [← hneg]
    exact hr1.trans ((intervalIntegral.integral_congr fun u _ ↦ by
      dsimp only [Function.comp_def, Complex.reCLM_apply]
      rw [hconj_pt u, Complex.conj_re]).symm.trans hr2.symm)
  have hshift :
      (∫ u in (-Real.pi)..0, F u) =
        (-Complex.I) ^ m *
          ∫ v in (-Real.pi / 2)..(Real.pi / 2),
            (1 + Complex.I * (c : ℂ) * Real.cos v) ^ t *
              Complex.exp (Complex.I * (m : ℂ) * v) := by
    have htr := intervalIntegral.integral_comp_add_right F (-Real.pi / 2)
      (a := -Real.pi / 2) (b := Real.pi / 2)
    rw [show -Real.pi / 2 + (-Real.pi / 2) = -Real.pi by ring,
      show Real.pi / 2 + (-Real.pi / 2) = (0 : ℝ) by ring] at htr
    rw [← htr, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    dsimp only [F]
    have hsin_shift : Real.sin (v + (-Real.pi / 2)) = -Real.cos v := by
      rw [show v + (-Real.pi / 2) = -(Real.pi / 2 - v) by ring, Real.sin_neg,
        Real.sin_pi_div_two_sub]
    have hexp_shift :
        Complex.exp (Complex.I * (m : ℂ) * ((v + (-Real.pi / 2) : ℝ) : ℂ)) =
          (-Complex.I) ^ m * Complex.exp (Complex.I * (m : ℂ) * v) := by
      rw [neg_I_pow_eq_cexp, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hsin_shift, hexp_shift, Complex.ofReal_neg]; ring
  change (2 * Real.pi)⁻¹ * (∫ u in (-Real.pi)..Real.pi, F u).re = _
  rw [← hsplit, Complex.add_re, hre_right, ← two_mul, hshift]
  field_simp [Real.pi_ne_zero]

private lemma exp_neg_mul_le_rpow_neg_three_halves {β : ℝ} (hβ : 0 < β) {t : ℝ} (ht : 1 ≤ t) :
    Real.exp (-β * t) ≤ (2 / β ^ 2) * t ^ (-3 / 2 : ℝ) := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hexp_pos : 0 < Real.exp (β * t) := Real.exp_pos _
  have hfact := Real.pow_div_factorial_le_exp (x := β * t) (by positivity) 2
  rw [Nat.factorial_two, Nat.cast_ofNat] at hfact
  have hexp_inv : Real.exp (-β * t) ≤ 2 / (β * t) ^ 2 := by
    rw [neg_mul, Real.exp_neg, le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hfact hexp_pos.le
    have h1 : (Real.exp (β * t))⁻¹ * Real.exp (β * t) = 1 := inv_mul_cancel₀ hexp_pos.ne'
    nlinarith [h1]
  have ht2 : (t ^ 2)⁻¹ = t ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg ht_pos.le, Real.rpow_two]
  exact (hexp_inv.trans_eq (by rw [← ht2]; ring)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (by norm_num)) (by positivity))

private lemma pow_le_const_mul_rpow_neg_three_halves {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ B > 0, ∀ t : ℕ, 1 ≤ t → ρ ^ t ≤ B * (t : ℝ) ^ (-3 / 2 : ℝ) := by
  let β : ℝ := -Real.log ρ
  have hβ : 0 < β := neg_pos.mpr (Real.log_neg hρ0 hρ1)
  refine ⟨2 / β ^ 2, by positivity, fun t ht ↦ ?_⟩
  rw [show ρ ^ t = Real.exp (-β * (t : ℝ)) by
    dsimp only [β]; rw [← Real.rpow_natCast, Real.rpow_def_of_pos hρ0]; congr 1; ring]
  exact exp_neg_mul_le_rpow_neg_three_halves hβ (by exact_mod_cast ht)

private lemma integrable_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable fun v : ℝ ↦ v ^ k * Real.exp (-b * v ^ 2) := by
  have heq : (fun v : ℝ ↦ v ^ k * Real.exp (-b * v ^ 2)) =
      fun v : ℝ ↦ v ^ (k : ℝ) * Real.exp (-b * v ^ 2) := by ext v; rw [Real.rpow_natCast]
  rw [heq]
  exact integrable_rpow_mul_exp_neg_mul_sq hb (s := (k : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma integral_pow_mul_exp_comp_sqrt (k : ℕ) (b : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    (∫ v : ℝ, v ^ k * Real.exp (-(t : ℝ) * b * v ^ 2)) =
      (t : ℝ) ^ (-((k : ℝ) + 1) / 2) * ∫ w : ℝ, w ^ k * Real.exp (-b * w ^ 2) := by
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ht)
  let g : ℝ → ℝ := fun w ↦ (t : ℝ) ^ (-(k : ℝ) / 2) * (w ^ k * Real.exp (-b * w ^ 2))
  have hpt : ∀ v : ℝ,
      v ^ k * Real.exp (-(t : ℝ) * b * v ^ 2) = g (Real.sqrt (t : ℝ) * v) := fun v ↦ by
    dsimp only [g]
    have hwk : (Real.sqrt (t : ℝ) * v) ^ k = (t : ℝ) ^ ((k : ℝ) / 2) * v ^ k := by
      rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((t : ℝ) ^ (1 / 2 : ℝ)) k,
        ← Real.rpow_mul ht_pos.le]
      congr 2; ring
    have hcancel : (t : ℝ) ^ (-(k : ℝ) / 2) * (t : ℝ) ^ ((k : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add ht_pos, show -(k : ℝ) / 2 + (k : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    rw [hwk, show -b * (Real.sqrt (t : ℝ) * v) ^ 2 = -(t : ℝ) * b * v ^ 2 by
        rw [mul_pow, Real.sq_sqrt ht_pos.le]; ring]
    calc
      v ^ k * Real.exp (-(t : ℝ) * b * v ^ 2)
        = ((t : ℝ) ^ (-(k : ℝ) / 2) * (t : ℝ) ^ ((k : ℝ) / 2)) *
            (v ^ k * Real.exp (-(t : ℝ) * b * v ^ 2)) := by rw [hcancel, one_mul]
      _ = (t : ℝ) ^ (-(k : ℝ) / 2) *
            ((t : ℝ) ^ ((k : ℝ) / 2) * v ^ k * Real.exp (-(t : ℝ) * b * v ^ 2)) := by ring
  simp_rw [hpt]
  rw [Measure.integral_comp_mul_left g (Real.sqrt (t : ℝ)), smul_eq_mul,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr ht_pos))]
  dsimp only [g]
  rw [integral_const_mul, ← mul_assoc]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]
  congr 1; ring

private lemma norm_cexp_I_mul_sub_one_sub_le (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - 1 - Complex.I * (x : ℂ)‖ ≤ x ^ 2 / 2 := by
  have hre : (Complex.I * (x : ℂ)).re ≤ 0 := by simp
  have h := Complex.norm_cexp_sub_one_sub_le_of_re_nonpos hre
  rwa [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h

/-- Uniform large-time stationary-phase asymptotic expansion of `Real.discreteBesselJ`: for every
`0 < c`, with stationary-phase angle `θ = arccos ((1 + c ^ 2) ^ (-1 / 2))`, there exists `C > 0`
depending only on `c` such that for all `m, t : ℕ` with `1 ≤ t`,
`|J_m^c(t) - √(2 / (π t sin θ)) (1 + c ^ 2) ^ (t / 2) cos ((t + 1 / 2) θ - m π / 2 - π / 4)| ≤
C (1 + m ^ 2) t ^ (-3 / 2) (1 + c ^ 2) ^ (t / 2)`. -/
theorem exists_abs_discreteBesselJ_sub_cos_le {c : ℝ} (hc : 0 < c) :
    let θ : ℝ := Real.arccos ((1 + c ^ 2) ^ (-1 / 2 : ℝ))
    ∃ C > 0, ∀ (m t : ℕ), 1 ≤ t →
      |Real.discreteBesselJ c m t -
          Real.sqrt (2 / (Real.pi * (t : ℝ) * Real.sin θ)) * (1 + c ^ 2) ^ ((t : ℝ) / 2) *
            Real.cos (((t : ℝ) + 1 / 2) * θ - (m : ℝ) * Real.pi / 2 - Real.pi / 4)| ≤
        C * (1 + (m : ℝ) ^ 2) * (t : ℝ) ^ (-3 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) := by
  dsimp only; rw [← discreteBesselPhaseAngle_def c]
  set θ : ℝ := c.discreteBesselPhaseAngle
  let a : ℂ := (Real.sin θ ^ 2 : ℂ) + Complex.I * (Real.sin θ * Real.cos θ)
  have hθ : θ ∈ Set.Ioo 0 (Real.pi / 2) := discreteBesselPhaseAngle_mem_Ioo hc
  have hsin_pos : 0 < Real.sin θ := sin_discreteBesselPhaseAngle_pos hc
  have hc1_pos : 0 < 1 + c ^ 2 := by positivity
  obtain ⟨δ, hδ_Ioo, K, hK_pos, hinner, houter⟩ :=
    Complex.exists_norm_one_add_mul_cos_pow_sub_cexp_le hc
  rw [← discreteBesselPhaseAngle_def c] at hinner houter
  have hδ_pos : 0 < δ := hδ_Ioo.1
  have hδ_lt : δ < Real.pi / 2 := hδ_Ioo.2
  have hsin_δ_pos : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_pos])
  let ρ : ℝ := Real.sqrt (1 - Real.sin θ ^ 2 * Real.sin δ ^ 2)
  have hρ_pos : 0 < ρ := by
    refine Real.sqrt_pos.mpr ?_
    have hlt : Real.sin θ < 1 := by
      rw [← Real.sin_pi_div_two]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hθ.1, Real.pi_pos]) le_rfl hθ.2
    have h1 : Real.sin θ ^ 2 < 1 := by nlinarith [Real.sin_le_one θ]
    nlinarith [Real.sin_sq_le_one δ, sq_pos_of_pos hsin_δ_pos]
  have hρ_lt_one : ρ < 1 := (Real.sqrt_lt' zero_lt_one).mpr
    (by nlinarith [sq_pos_of_pos hsin_pos, sq_pos_of_pos hsin_δ_pos])
  obtain ⟨B₁, hB₁_pos, hρ_bound⟩ := pow_le_const_mul_rpow_neg_three_halves hρ_pos hρ_lt_one
  let b₄ : ℝ := Real.sin θ ^ 2 / 4
  let b₂ : ℝ := Real.sin θ ^ 2 / 2
  have hb₄_pos : 0 < b₄ := by positivity
  have hb₂_pos : 0 < b₂ := by positivity
  let I₄ : ℝ := ∫ w : ℝ, w ^ 4 * Real.exp (-b₄ * w ^ 2)
  let I₂ : ℝ := ∫ w : ℝ, w ^ 2 * Real.exp (-b₂ * w ^ 2)
  let I₀ : ℝ := ∫ w : ℝ, Real.exp (-b₄ * w ^ 2)
  have hI₄_nn : 0 ≤ I₄ := integral_nonneg fun w ↦ by positivity
  have hI₂_nn : 0 ≤ I₂ := integral_nonneg fun w ↦ by positivity
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun w ↦ by positivity
  let β_tail : ℝ := Real.sin θ ^ 2 * δ ^ 2 / 4
  have hβ_tail_pos : 0 < β_tail := by positivity
  let C₁ : ℝ := Real.pi * B₁
  let C₂ : ℝ := K * I₄
  let C₃ : ℝ := I₂ / 2
  let C₄ : ℝ := (2 / β_tail ^ 2) * I₀
  let C : ℝ := Real.pi⁻¹ * (C₁ + C₂ + C₄ + C₃ + 1)
  refine ⟨C, by positivity, fun m t ht ↦ ?_⟩
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ht)
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hpow_c : Real.sqrt (1 + c ^ 2) ^ t = (1 + c ^ 2) ^ ((t : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hc1_pos.le]; congr 1; ring
  have h1ic_pow :
      ((1 : ℂ) + Complex.I * (c : ℂ)) ^ t =
        ((1 + c ^ 2) ^ ((t : ℝ) / 2) : ℝ) * Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) := by
    rw [one_add_I_mul_eq_sqrt_mul_cexp hc, mul_pow, ← Complex.ofReal_pow, hpow_c,
      ← Complex.exp_natCast_mul]
    congr 1; congr 1; ring
  have h1ic_pow_norm : ‖((1 : ℂ) + Complex.I * (c : ℂ)) ^ t‖ = (1 + c ^ 2) ^ ((t : ℝ) / 2) := by
    rw [h1ic_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      show Complex.I * (t : ℂ) * (θ : ℂ) = (((t : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  let f : ℝ → ℂ := fun v ↦
    (1 + Complex.I * (c : ℂ) * Real.cos v) ^ t * Complex.exp (Complex.I * (m : ℂ) * v)
  let g_gauss : ℝ → ℂ := fun v ↦ Complex.exp (-(t : ℂ) * a * (v : ℂ) ^ 2 / 2)
  have hg_int_R : Integrable g_gauss := Complex.integrable_cexp_even_phase hθ ht_pos
  have hg_norm : ∀ v : ℝ, ‖g_gauss v‖ = Real.exp (-(t : ℝ) * b₂ * v ^ 2) := fun v ↦ by
    dsimp only [g_gauss, a, b₂]
    rw [Complex.norm_exp]
    have hre := Complex.even_phase_re θ (t : ℝ) v
    rw [Complex.ofReal_natCast] at hre
    exact congrArg Real.exp hre
  have hf_int : ∀ x y : ℝ, IntervalIntegrable f volume x y :=
    fun x y ↦ (by fun_prop : Continuous f).intervalIntegrable x y
  have hsplit_f :
      (∫ v in (-Real.pi / 2)..(Real.pi / 2), f v) =
        (∫ v in (-Real.pi / 2)..(-δ), f v) + (∫ v in (-δ)..δ, f v) +
          (∫ v in δ..(Real.pi / 2), f v) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hf_int (-Real.pi / 2) (-δ))
        (hf_int (-δ) δ),
      intervalIntegral.integral_add_adjacent_intervals (hf_int (-Real.pi / 2) δ)
        (hf_int δ (Real.pi / 2))]
  -- Step (1): Outer region `δ ≤ |v| ≤ π / 2`
  have hf_outer_pt : ∀ v ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2), δ ≤ |v| →
      ‖f v‖ ≤ (1 + c ^ 2) ^ ((t : ℝ) / 2) * ρ ^ t := fun v hv hδv ↦ by
    dsimp only [f]
    rw [norm_mul,
      show Complex.I * (m : ℂ) * v = (((m : ℝ) * v : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, norm_pow, ← hpow_c, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (houter v hv hδv) t
  have hstep1 :
      ‖(∫ v in (-Real.pi / 2)..(-δ), f v) + (∫ v in δ..(Real.pi / 2), f v)‖ ≤
        C₁ * (t : ℝ) ^ (-3 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) := by
    have hbnd_l := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi / 2) (b := -δ)
      (C := (1 + c ^ 2) ^ ((t : ℝ) / 2) * ρ ^ t) fun v hv ↦ by
        rw [Set.uIoc_of_le (by linarith)] at hv
        exact hf_outer_pt v ⟨hv.1.le, by linarith [hv.2, hδ_pos, Real.pi_pos]⟩
          (by rw [abs_of_nonpos (by linarith [hv.2])]; linarith [hv.2])
    have hbnd_r := intervalIntegral.norm_integral_le_of_norm_le_const (a := δ) (b := Real.pi / 2)
      (C := (1 + c ^ 2) ^ ((t : ℝ) / 2) * ρ ^ t) fun v hv ↦ by
        rw [Set.uIoc_of_le hδ_lt.le] at hv
        exact hf_outer_pt v ⟨by linarith [hv.1, hδ_pos, Real.pi_pos], hv.2⟩
          (by rw [abs_of_pos (lt_trans hδ_pos hv.1)]; exact hv.1.le)
    have hlen_l : |-δ - (-Real.pi / 2)| ≤ Real.pi / 2 := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have hlen_r : |Real.pi / 2 - δ| ≤ Real.pi / 2 := by
      rw [abs_of_nonneg (by linarith)]; linarith
    calc
      ‖(∫ v in (-Real.pi / 2)..(-δ), f v) + (∫ v in δ..(Real.pi / 2), f v)‖
        ≤ ((1 + c ^ 2) ^ ((t : ℝ) / 2) * ρ ^ t) * (Real.pi / 2) +
            ((1 + c ^ 2) ^ ((t : ℝ) / 2) * ρ ^ t) * (Real.pi / 2) :=
          (norm_add_le _ _).trans (add_le_add
            (hbnd_l.trans (mul_le_mul_of_nonneg_left hlen_l (by positivity)))
            (hbnd_r.trans (mul_le_mul_of_nonneg_left hlen_r (by positivity))))
      _ = Real.pi * (1 + c ^ 2) ^ ((t : ℝ) / 2) * ρ ^ t := by ring
      _ ≤ Real.pi * (1 + c ^ 2) ^ ((t : ℝ) / 2) * (B₁ * (t : ℝ) ^ (-3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hρ_bound t ht) (by positivity)
      _ = C₁ * (t : ℝ) ^ (-3 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) := by dsimp only [C₁]; ring
  have hint_mom : ∀ {k : ℕ} {b : ℝ}, Even k → 0 < b →
      (∫ v in (-δ)..δ, v ^ k * Real.exp (-(t : ℝ) * b * v ^ 2)) ≤
        (t : ℝ) ^ (-(((k : ℕ) : ℝ) + 1) / 2) * ∫ w : ℝ, w ^ k * Real.exp (-b * w ^ 2) :=
    fun {k b} hk hb ↦ by
      have htb : 0 < (t : ℝ) * b := by positivity
      have hR : Integrable fun v : ℝ ↦ v ^ k * Real.exp (-(t : ℝ) * b * v ^ 2) := by
        simpa only [neg_mul] using integrable_pow_mul_exp_neg_mul_sq htb k
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_pow_mul_exp_comp_sqrt k b ht]
      exact setIntegral_le_integral hR (Filter.Eventually.of_forall fun v ↦
        mul_nonneg (hk.pow_nonneg v) (Real.exp_nonneg _))
  -- Step (2): Quartic phase replacement on `[-δ, δ]`
  let f_mid : ℝ → ℂ := fun v ↦
    ((1 + Complex.I * (c : ℂ)) ^ t * g_gauss v) * Complex.exp (Complex.I * (m : ℂ) * v)
  have hstep2 :
      ‖(∫ v in (-δ)..δ, f v) - (∫ v in (-δ)..δ, f_mid v)‖ ≤
        C₂ * (t : ℝ) ^ (-3 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) := by
    have hf_mid_int : IntervalIntegrable f_mid volume (-δ) δ :=
      (by fun_prop : Continuous f_mid).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub (hf_int (-δ) δ) hf_mid_int]
    let dom₂ : ℝ → ℝ := fun v ↦
      K * (1 + c ^ 2) ^ ((t : ℝ) / 2) * (t : ℝ) * (v ^ 4 * Real.exp (-(t : ℝ) * b₄ * v ^ 2))
    have hle_int : ‖∫ v in (-δ)..δ, f v - f_mid v‖ ≤ ∫ v in (-δ)..δ, dom₂ v := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
        ((by fun_prop : Continuous dom₂).intervalIntegrable _ _)
      refine Filter.Eventually.of_forall fun v hv ↦ ?_
      dsimp only [f, f_mid, dom₂, g_gauss, b₄]
      rw [← sub_mul, norm_mul,
        show Complex.I * (m : ℂ) * v = (((m : ℝ) * v : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one,
        show K * (1 + c ^ 2) ^ ((t : ℝ) / 2) * (t : ℝ) *
            (v ^ 4 * Real.exp (-(t : ℝ) * (Real.sin θ ^ 2 / 4) * v ^ 2)) =
          K * (1 + c ^ 2) ^ ((t : ℝ) / 2) * (t : ℝ) * v ^ 4 *
            Real.exp (-(t : ℝ) * Real.sin θ ^ 2 * v ^ 2 / 4) by
          rw [show -(t : ℝ) * (Real.sin θ ^ 2 / 4) * v ^ 2 =
            -(t : ℝ) * Real.sin θ ^ 2 * v ^ 2 / 4 by ring]; ring]
      exact hinner v ⟨hv.1.le, hv.2⟩ t ht
    have ht_mul_rpow : (t : ℝ) * (t : ℝ) ^ (-(((4 : ℕ) : ℝ) + 1) / 2) =
        (t : ℝ) ^ (-3 / 2 : ℝ) := by
      nth_rw 1 [← Real.rpow_one (t : ℝ)]
      rw [← Real.rpow_add ht_pos]; congr 1; norm_num
    calc
      ‖∫ v in (-δ)..δ, f v - f_mid v‖
        ≤ K * (1 + c ^ 2) ^ ((t : ℝ) / 2) * (t : ℝ) *
            ((t : ℝ) ^ (-(((4 : ℕ) : ℝ) + 1) / 2) * I₄) :=
          (hle_int.trans_eq (intervalIntegral.integral_const_mul _ _)).trans
            (mul_le_mul_of_nonneg_left (hint_mom ⟨2, rfl⟩ hb₄_pos) (by positivity))
      _ = K * I₄ * ((t : ℝ) * (t : ℝ) ^ (-(((4 : ℕ) : ℝ) + 1) / 2)) *
            (1 + c ^ 2) ^ ((t : ℝ) / 2) := by ring
      _ = C₂ * (t : ℝ) ^ (-3 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) := by rw [ht_mul_rpow]
  -- Step (3): Taylor expansion of `exp (I * m * v)` and odd cancellation on `[-δ, δ]`
  have hstep3 :
      ‖(∫ v in (-δ)..δ, f_mid v) -
          (1 + Complex.I * (c : ℂ)) ^ t * ∫ v in (-δ)..δ, g_gauss v‖ ≤
        C₃ * (m : ℝ) ^ 2 * (t : ℝ) ^ (-3 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) := by
    have hfactor :
        (∫ v in (-δ)..δ, f_mid v) -
            (1 + Complex.I * (c : ℂ)) ^ t * ∫ v in (-δ)..δ, g_gauss v =
          (1 + Complex.I * (c : ℂ)) ^ t *
            ((∫ v in (-δ)..δ, g_gauss v * Complex.exp (Complex.I * (m : ℂ) * v)) -
              ∫ v in (-δ)..δ, g_gauss v) := by
      dsimp only [f_mid]; simp_rw [mul_assoc ((1 + Complex.I * (c : ℂ)) ^ t)]
      rw [intervalIntegral.integral_const_mul, mul_sub]
    rw [hfactor, norm_mul, h1ic_pow_norm]
    let g_odd : ℝ → ℂ := fun v ↦ g_gauss v * (Complex.I * (m : ℂ) * v)
    have hodd_zero : ∫ v in (-δ)..δ, g_odd v = 0 := by
      have hcomp := intervalIntegral.integral_comp_neg g_odd (a := -δ) (b := δ)
      rw [neg_neg] at hcomp
      have hneg_pt : ∀ v : ℝ, g_odd (-v) = -g_odd v := fun v ↦ by
        dsimp only [g_odd, g_gauss]; push_cast; rw [neg_sq]; ring
      have hsum : (∫ v in (-δ)..δ, g_odd v) + ∫ v in (-δ)..δ, g_odd v = 0 := by
        nth_rw 1 [← hcomp]; simp_rw [hneg_pt]; rw [intervalIntegral.integral_neg]; ring
      exact (mul_eq_zero.mp (by linear_combination hsum : (2 : ℂ) * ∫ v in (-δ)..δ, g_odd v = 0)
        ).resolve_left two_ne_zero
    have hg_exp_int : IntervalIntegrable
        (fun v : ℝ ↦ g_gauss v * Complex.exp (Complex.I * (m : ℂ) * v)) volume (-δ) δ :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hg_int_δ : IntervalIntegrable g_gauss volume (-δ) δ :=
      (by fun_prop : Continuous g_gauss).intervalIntegrable _ _
    have hg_odd_int : IntervalIntegrable g_odd volume (-δ) δ :=
      (by fun_prop : Continuous g_odd).intervalIntegrable _ _
    rw [show (∫ v in (-δ)..δ, g_gauss v * Complex.exp (Complex.I * (m : ℂ) * v)) -
          (∫ v in (-δ)..δ, g_gauss v) =
        ∫ v in (-δ)..δ,
          g_gauss v * (Complex.exp (Complex.I * (m : ℂ) * v) - 1 - Complex.I * (m : ℂ) * v) by
      conv_lhs => rw [← sub_zero (_ - _), ← hodd_zero]
      rw [← intervalIntegral.integral_sub hg_exp_int hg_int_δ,
        ← intervalIntegral.integral_sub (hg_exp_int.sub hg_int_δ) hg_odd_int]
      exact intervalIntegral.integral_congr fun v _ ↦ by dsimp only [g_odd]; ring]
    let dom₃ : ℝ → ℝ := fun v ↦ ((m : ℝ) ^ 2 / 2) * (v ^ 2 * Real.exp (-(t : ℝ) * b₂ * v ^ 2))
    have hle_int₃ :
        ‖∫ v in (-δ)..δ,
            g_gauss v *
              (Complex.exp (Complex.I * (m : ℂ) * v) - 1 - Complex.I * (m : ℂ) * v)‖ ≤
          ∫ v in (-δ)..δ, dom₃ v := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
        ((by fun_prop : Continuous dom₃).intervalIntegrable _ _)
      refine Filter.Eventually.of_forall fun v _ ↦ ?_
      rw [norm_mul, hg_norm v,
        show Complex.exp (Complex.I * (m : ℂ) * v) - 1 - Complex.I * (m : ℂ) * v =
          Complex.exp (Complex.I * (((m : ℝ) * v : ℝ) : ℂ)) - 1 -
            Complex.I * (((m : ℝ) * v : ℝ) : ℂ) by push_cast; ring_nf]
      exact (mul_le_mul_of_nonneg_left (norm_cexp_I_mul_sub_one_sub_le ((m : ℝ) * v))
        (by positivity)).trans_eq (by dsimp only [dom₃]; ring)
    have hinner₃ :
        ‖∫ v in (-δ)..δ,
            g_gauss v *
              (Complex.exp (Complex.I * (m : ℂ) * v) - 1 - Complex.I * (m : ℂ) * v)‖ ≤
          C₃ * (m : ℝ) ^ 2 * (t : ℝ) ^ (-3 / 2 : ℝ) :=
      ((hle_int₃.trans_eq (intervalIntegral.integral_const_mul _ _)).trans
        (mul_le_mul_of_nonneg_left (hint_mom ⟨1, rfl⟩ hb₂_pos) (by positivity))).trans_eq
        (by rw [show -(((2 : ℕ) : ℝ) + 1) / 2 = (-3 / 2 : ℝ) by norm_num]; dsimp only [C₃]; ring)
    exact (mul_le_mul_of_nonneg_left hinner₃ (by positivity)).trans_eq (by ring)
  -- Step (4): Completion of the complex Gaussian tail `|v| > δ`
  have hstep4 :
      ‖(1 + Complex.I * (c : ℂ)) ^ t * (∫ v in (-δ)..δ, g_gauss v) -
          (1 + Complex.I * (c : ℂ)) ^ t * (∫ v : ℝ, g_gauss v)‖ ≤
        C₄ * (t : ℝ) ^ (-3 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) := by
    rw [← mul_sub, norm_mul, h1ic_pow_norm]
    have hcompl :
        (∫ v in (-δ)..δ, g_gauss v) - (∫ v : ℝ, g_gauss v) =
          -(∫ v in (Set.Ioc (-δ) δ)ᶜ, g_gauss v) := by
      rw [intervalIntegral.integral_of_le (by linarith),
        ← integral_add_compl (s := Set.Ioc (-δ) δ) measurableSet_Ioc hg_int_R]
      ring
    rw [hcompl, norm_neg]
    let dom₄ : ℝ → ℝ := fun v ↦ Real.exp (-β_tail * (t : ℝ)) * Real.exp (-b₄ * v ^ 2)
    have hdom₄_int : Integrable dom₄ :=
      (integrable_exp_neg_mul_sq hb₄_pos).const_mul (Real.exp (-β_tail * (t : ℝ)))
    have htail_le :
        ‖∫ v in (Set.Ioc (-δ) δ)ᶜ, g_gauss v‖ ≤ Real.exp (-β_tail * (t : ℝ)) * I₀ := by
      have hae : ∀ᵐ v ∂volume.restrict (Set.Ioc (-δ) δ)ᶜ, ‖g_gauss v‖ ≤ dom₄ v := by
        rw [ae_restrict_iff' measurableSet_Ioc.compl]
        refine Filter.Eventually.of_forall fun v hv ↦ ?_
        rw [hg_norm v]
        dsimp only [dom₄, β_tail, b₄, b₂]
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hv_sq : δ ^ 2 ≤ v ^ 2 := by
          by_contra hlt; push Not at hlt
          have habs : |v| < δ := by
            rw [← Real.sqrt_sq_eq_abs]
            exact (Real.sqrt_lt_sqrt (sq_nonneg v) hlt).trans_eq (Real.sqrt_sq hδ_pos.le)
          exact hv ⟨(abs_lt.mp habs).1, (abs_lt.mp habs).2.le⟩
        have hv1 := mul_le_mul_of_nonneg_right ht1 (sq_nonneg v)
        have hv2 := mul_le_mul_of_nonneg_left hv_sq ht_pos.le
        nlinarith [sq_nonneg (Real.sin θ)]
      have h1 := norm_integral_le_of_norm_le hdom₄_int.integrableOn hae
      have h2 := setIntegral_le_integral (s := (Set.Ioc (-δ) δ)ᶜ) hdom₄_int
        (Filter.Eventually.of_forall fun v ↦ by dsimp only [dom₄]; positivity)
      exact (h1.trans h2).trans_eq (integral_const_mul _ _)
    have htail_rpow :
        ‖∫ v in (Set.Ioc (-δ) δ)ᶜ, g_gauss v‖ ≤ C₄ * (t : ℝ) ^ (-3 / 2 : ℝ) :=
      (htail_le.trans (mul_le_mul_of_nonneg_right
        (exp_neg_mul_le_rpow_neg_three_halves hβ_tail_pos ht1) hI₀_nn)).trans_eq
        (by dsimp only [C₄]; ring)
    exact (mul_le_mul_of_nonneg_left htail_rpow (by positivity)).trans_eq (by ring)
  -- Combine Steps (1)–(4) with the exact complex Gaussian evaluation at `τ = t`
  have hmain_re :
      Real.pi⁻¹ *
          ((-Complex.I) ^ m *
            ((1 + Complex.I * (c : ℂ)) ^ t * ∫ v : ℝ, g_gauss v)).re =
        Real.sqrt (2 / (Real.pi * (t : ℝ) * Real.sin θ)) * (1 + c ^ 2) ^ ((t : ℝ) / 2) *
          Real.cos (((t : ℝ) + 1 / 2) * θ - (m : ℝ) * Real.pi / 2 - Real.pi / 4) := by
    have hgauss : (∫ v : ℝ, g_gauss v) =
        (Real.sqrt (2 * Real.pi / ((t : ℝ) * Real.sin θ)) : ℂ) *
          Complex.exp (Complex.I * ((θ : ℂ) / 2 - (Real.pi : ℂ) / 4)) := by
      simpa [g_gauss, a] using Complex.integral_cexp_even_phase hθ ht_pos
    rw [hgauss, h1ic_pow, neg_I_pow_eq_cexp]
    let φ : ℝ := ((t : ℝ) + 1 / 2) * θ - (m : ℝ) * Real.pi / 2 - Real.pi / 4
    let A : ℝ := (1 + c ^ 2) ^ ((t : ℝ) / 2) * Real.sqrt (2 * Real.pi / ((t : ℝ) * Real.sin θ))
    have hprod_re :
        (Complex.exp (-Complex.I * (m : ℂ) * (Real.pi : ℂ) / 2) *
          (((1 + c ^ 2) ^ ((t : ℝ) / 2) : ℝ) * Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) *
            ((Real.sqrt (2 * Real.pi / ((t : ℝ) * Real.sin θ)) : ℂ) *
              Complex.exp (Complex.I * ((θ : ℂ) / 2 - (Real.pi : ℂ) / 4))))).re =
          A * Real.cos φ := by
      have hcast_A : (A : ℂ) =
          (((1 + c ^ 2) ^ ((t : ℝ) / 2) : ℝ) : ℂ) *
            (Real.sqrt (2 * Real.pi / ((t : ℝ) * Real.sin θ)) : ℂ) := Complex.ofReal_mul _ _
      have hcast_φ : (φ : ℂ) * Complex.I =
          Complex.I * (t : ℂ) * (θ : ℂ) +
            (-Complex.I * (m : ℂ) * (Real.pi : ℂ) / 2 +
              Complex.I * ((θ : ℂ) / 2 - (Real.pi : ℂ) / 4)) := by
        dsimp only [φ]; push_cast; ring
      have hrew :
          Complex.exp (-Complex.I * (m : ℂ) * (Real.pi : ℂ) / 2) *
              (((1 + c ^ 2) ^ ((t : ℝ) / 2) : ℝ) * Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) *
                ((Real.sqrt (2 * Real.pi / ((t : ℝ) * Real.sin θ)) : ℂ) *
                  Complex.exp (Complex.I * ((θ : ℂ) / 2 - (Real.pi : ℂ) / 4)))) =
            (A : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
        rw [hcast_A, hcast_φ, Complex.exp_add, Complex.exp_add]; ring
      rw [hrew, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    rw [hprod_re]; dsimp only [A, φ]
    have hpi_sqrt :
        Real.pi⁻¹ * Real.sqrt (2 * Real.pi / ((t : ℝ) * Real.sin θ)) =
          Real.sqrt (2 / (Real.pi * (t : ℝ) * Real.sin θ)) := by
      rw [← Real.sqrt_sq (inv_nonneg.mpr Real.pi_pos.le), ← Real.sqrt_mul (sq_nonneg _)]
      congr 1; field_simp [Real.pi_ne_zero]
    rw [show Real.pi⁻¹ * ((1 + c ^ 2) ^ ((t : ℝ) / 2) *
          Real.sqrt (2 * Real.pi / ((t : ℝ) * Real.sin θ)) *
          Real.cos (((t : ℝ) + 1 / 2) * θ - (m : ℝ) * Real.pi / 2 - Real.pi / 4)) =
        (Real.pi⁻¹ * Real.sqrt (2 * Real.pi / ((t : ℝ) * Real.sin θ))) *
          (1 + c ^ 2) ^ ((t : ℝ) / 2) *
          Real.cos (((t : ℝ) + 1 / 2) * θ - (m : ℝ) * Real.pi / 2 - Real.pi / 4) by ring,
      hpi_sqrt]
  rw [discreteBesselJ_eq_re_centered_integral, ← hmain_re]
  change |Real.pi⁻¹ * ((-Complex.I) ^ m * ∫ v in (-Real.pi / 2)..(Real.pi / 2), f v).re -
      Real.pi⁻¹ * ((-Complex.I) ^ m * ((1 + Complex.I * (c : ℂ)) ^ t * ∫ v : ℝ, g_gauss v)).re| ≤ _
  rw [← mul_sub, ← Complex.sub_re, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
  have hre_le_norm :
      |((-Complex.I) ^ m *
          ((∫ v in (-Real.pi / 2)..(Real.pi / 2), f v) -
            (1 + Complex.I * (c : ℂ)) ^ t * ∫ v : ℝ, g_gauss v)).re| ≤
        ‖(∫ v in (-Real.pi / 2)..(Real.pi / 2), f v) -
            (1 + Complex.I * (c : ℂ)) ^ t * ∫ v : ℝ, g_gauss v‖ :=
    (Complex.abs_re_le_norm _).trans_eq
      (by rw [norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul])
  have htotal_norm :
      ‖(∫ v in (-Real.pi / 2)..(Real.pi / 2), f v) -
          (1 + Complex.I * (c : ℂ)) ^ t * ∫ v : ℝ, g_gauss v‖ ≤
        (C₁ + C₂ + C₄ + C₃ * (m : ℝ) ^ 2) * (t : ℝ) ^ (-3 / 2 : ℝ) *
          (1 + c ^ 2) ^ ((t : ℝ) / 2) := by
    let E₁ := (∫ v in (-Real.pi / 2)..(-δ), f v) + (∫ v in δ..(Real.pi / 2), f v)
    let E₂ := (∫ v in (-δ)..δ, f v) - (∫ v in (-δ)..δ, f_mid v)
    let E₃ := (∫ v in (-δ)..δ, f_mid v) -
      (1 + Complex.I * (c : ℂ)) ^ t * (∫ v in (-δ)..δ, g_gauss v)
    let E₄ := (1 + Complex.I * (c : ℂ)) ^ t * (∫ v in (-δ)..δ, g_gauss v) -
      (1 + Complex.I * (c : ℂ)) ^ t * (∫ v : ℝ, g_gauss v)
    rw [show (∫ v in (-Real.pi / 2)..(Real.pi / 2), f v) -
          (1 + Complex.I * (c : ℂ)) ^ t * (∫ v : ℝ, g_gauss v) = E₁ + E₂ + E₃ + E₄ by
        dsimp only [E₁, E₂, E₃, E₄]; rw [hsplit_f]; ring]
    have htri : ‖E₁ + E₂ + E₃ + E₄‖ ≤ ‖E₁‖ + ‖E₂‖ + ‖E₃‖ + ‖E₄‖ := by
      linarith [norm_add_le (E₁ + E₂ + E₃) E₄, norm_add_le (E₁ + E₂) E₃, norm_add_le E₁ E₂]
    calc
      ‖E₁ + E₂ + E₃ + E₄‖
        ≤ C₁ * (t : ℝ) ^ (-3 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) +
            C₂ * (t : ℝ) ^ (-3 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) +
            C₃ * (m : ℝ) ^ 2 * (t : ℝ) ^ (-3 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) +
            C₄ * (t : ℝ) ^ (-3 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) := by
          linarith [htri, hstep1, hstep2, hstep3, hstep4]
      _ = (C₁ + C₂ + C₄ + C₃ * (m : ℝ) ^ 2) * (t : ℝ) ^ (-3 / 2 : ℝ) *
            (1 + c ^ 2) ^ ((t : ℝ) / 2) := by ring
  have hcoeff_le :
      Real.pi⁻¹ * (C₁ + C₂ + C₄ + C₃ * (m : ℝ) ^ 2) ≤ C * (1 + (m : ℝ) ^ 2) := by
    have hsum_le : C₁ + C₂ + C₄ + C₃ * (m : ℝ) ^ 2 ≤
        (C₁ + C₂ + C₄ + C₃ + 1) * (1 + (m : ℝ) ^ 2) := by
      nlinarith [sq_nonneg (m : ℝ), show 0 ≤ C₁ by positivity, show 0 ≤ C₂ by positivity,
        show 0 ≤ C₃ by positivity, show 0 ≤ C₄ by positivity]
    dsimp only [C]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr Real.pi_pos.le)
  have h1 := mul_le_mul_of_nonneg_left (hre_le_norm.trans htotal_norm)
    (inv_nonneg.mpr Real.pi_pos.le)
  have h2 := mul_le_mul_of_nonneg_right hcoeff_le
    (by positivity : 0 ≤ (t : ℝ) ^ (-3 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2))
  linarith [show Real.pi⁻¹ * ((C₁ + C₂ + C₄ + C₃ * (m : ℝ) ^ 2) * (t : ℝ) ^ (-3 / 2 : ℝ) *
      (1 + c ^ 2) ^ ((t : ℝ) / 2)) =
    (Real.pi⁻¹ * (C₁ + C₂ + C₄ + C₃ * (m : ℝ) ^ 2)) *
      ((t : ℝ) ^ (-3 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2)) by ring,
    show (C * (1 + (m : ℝ) ^ 2)) * ((t : ℝ) ^ (-3 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2)) =
      C * (1 + (m : ℝ) ^ 2) * (t : ℝ) ^ (-3 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) by ring]

/-- Big-`O` large-time stationary-phase asymptotic expansion of `Real.discreteBesselJ c m t` at
`Filter.atTop` for fixed `0 < c` and `m : ℕ`. -/
theorem isBigO_discreteBesselJ_sub_cos {c : ℝ} (hc : 0 < c) (m : ℕ) :
    let θ : ℝ := Real.arccos ((1 + c ^ 2) ^ (-1 / 2 : ℝ))
    (fun t : ℕ ↦
        Real.discreteBesselJ c m t -
          Real.sqrt (2 / (Real.pi * (t : ℝ) * Real.sin θ)) * (1 + c ^ 2) ^ ((t : ℝ) / 2) *
            Real.cos (((t : ℝ) + 1 / 2) * θ - (m : ℝ) * Real.pi / 2 - Real.pi / 4)) =O[atTop]
      fun t : ℕ ↦ (t : ℝ) ^ (-3 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) := by
  dsimp only
  obtain ⟨C, _, hbound⟩ := exists_abs_discreteBesselJ_sub_cos_le hc
  refine Asymptotics.isBigO_iff.mpr ⟨C * (1 + (m : ℝ) ^ 2), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), ← mul_assoc]
  exact hbound m t ht

/-! ### Part 4: Sharp Four-Step Difference Asymptotic Expansion -/

private lemma rpow_neg_three_halves_sub_succ_le {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ x ^ (-3 / 2 : ℝ) - (x + 1) ^ (-3 / 2 : ℝ) ∧
      x ^ (-3 / 2 : ℝ) - (x + 1) ^ (-3 / 2 : ℝ) ≤ (3 / 2 : ℝ) * x ^ (-5 / 2 : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hnonneg : 0 ≤ x ^ (-3 / 2 : ℝ) - (x + 1) ^ (-3 / 2 : ℝ) := by
    rw [sub_nonneg, show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_neg hx_pos.le]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hx_pos.le (by linarith) (by norm_num))
  refine ⟨hnonneg, ?_⟩
  let g : ℝ → ℝ := fun s ↦ (3 / 2 : ℝ) * s ^ (-5 / 2 : ℝ)
  have hg_int : IntervalIntegrable g volume x (x + 1) := by
    refine (ContinuousOn.const_mul (ContinuousOn.rpow_const continuousOn_id fun s hs ↦ ?_) _
      ).intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)] at hs
    exact Or.inl (lt_of_lt_of_le hx_pos hs.1).ne'
  have hderiv : ∀ s ∈ Set.uIcc x (x + 1),
      HasDerivAt (fun u : ℝ ↦ -u ^ (-3 / 2 : ℝ)) (g s) s := fun s hs ↦ by
    rw [Set.uIcc_of_le (by linarith)] at hs
    have hs_pos : 0 < s := lt_of_lt_of_le hx_pos hs.1
    refine ((Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne')).neg).congr_deriv ?_
    dsimp only [g]; rw [show (-3 / 2 : ℝ) - 1 = (-5 / 2 : ℝ) by norm_num]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg_int
  rw [show -(x + 1) ^ (-3 / 2 : ℝ) - (-x ^ (-3 / 2 : ℝ)) =
      x ^ (-3 / 2 : ℝ) - (x + 1) ^ (-3 / 2 : ℝ) by ring] at hftc
  rw [← hftc]
  have hmono : (∫ s in x..(x + 1), g s) ≤ ∫ _ in x..(x + 1), g x := by
    refine intervalIntegral.integral_mono_on (by linarith) hg_int intervalIntegrable_const
      fun s hs ↦ ?_
    dsimp only [g]
    have hs_pos : 0 < s := lt_of_lt_of_le hx_pos hs.1
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [show (-5 / 2 : ℝ) = -(5 / 2 : ℝ) by norm_num, Real.rpow_neg hs_pos.le,
      Real.rpow_neg hx_pos.le]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hx_pos.le hs.1 (by norm_num))
  simpa [g] using hmono

private lemma cos_sub_odd_pi_div_two (α : ℝ) (n : ℕ) :
    Real.cos (α - ((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2 - Real.pi / 4) =
      (-1 : ℝ) ^ n * Real.cos (α - 3 * Real.pi / 4) ∧
    Real.cos (α - ((2 * n + 3 : ℕ) : ℝ) * Real.pi / 2 - Real.pi / 4) =
      -((-1 : ℝ) ^ n * Real.cos (α - 3 * Real.pi / 4)) := by
  have hcos_npi : Real.cos ((n : ℝ) * Real.pi) = (-1 : ℝ) ^ n := Real.cos_nat_mul_pi n
  have hsin_npi : Real.sin ((n : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi n
  constructor
  · rw [show α - ((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2 - Real.pi / 4 =
        (α - 3 * Real.pi / 4) - (n : ℝ) * Real.pi by push_cast; ring,
      Real.cos_sub, hcos_npi, hsin_npi]; ring
  · rw [show α - ((2 * n + 3 : ℕ) : ℝ) * Real.pi / 2 - Real.pi / 4 =
        ((α - 3 * Real.pi / 4) - (n : ℝ) * Real.pi) - Real.pi by push_cast; ring,
      Real.cos_sub_pi, Real.cos_sub, hcos_npi, hsin_npi]; ring

private lemma nat_cast_le_cube {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ≤ (n : ℝ) ^ 3 ∧ (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hcube : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
    calc (n : ℝ) ^ 2 = 1 * (n : ℝ) ^ 2 := (one_mul _).symm
      _ ≤ (n : ℝ) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hn1 (sq_nonneg _)
      _ = (n : ℝ) ^ 3 := by ring
  exact ⟨hsq.trans hcube, hcube⟩

private lemma poly_odd_orders_le_cube (n : ℕ) :
    2 * ((2 * n + 1 : ℕ) : ℝ) * (1 + ((2 * n + 1 : ℕ) : ℝ) ^ 2) +
        2 * ((2 * n + 3 : ℕ) : ℝ) * (1 + ((2 * n + 3 : ℕ) : ℝ) ^ 2) ≤
      480 * (1 + (n : ℝ) ^ 3) := by
  push_cast
  rw [show 2 * (2 * (n : ℝ) + 1) * (1 + (2 * (n : ℝ) + 1) ^ 2) +
      2 * (2 * (n : ℝ) + 3) * (1 + (2 * (n : ℝ) + 3) ^ 2) =
    32 * (n : ℝ) ^ 3 + 96 * (n : ℝ) ^ 2 + 128 * (n : ℝ) + 64 by ring]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · norm_num
  · obtain ⟨h1, h2⟩ := nat_cast_le_cube hn_pos; linarith

private lemma abs_div_mul_rem_le {c θ C : ℝ} {t : ℕ} (hc : 0 < c) (hC : 0 ≤ C)
    (hsin_pos : 0 < Real.sin θ)
    (hc_div : (1 + c ^ 2) ^ (((t + 1 : ℕ) : ℝ) / 2) / c =
      (Real.sin θ)⁻¹ * (1 + c ^ 2) ^ ((t : ℝ) / 2))
    (ht1_rpow : ((t : ℝ) + 1)⁻¹ * ((t + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) ≤ (t : ℝ) ^ (-5 / 2 : ℝ))
    (m : ℕ) {r : ℝ}
    (hr : |r| ≤ C * (1 + (m : ℝ) ^ 2) * ((t + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) *
      (1 + c ^ 2) ^ (((t + 1 : ℕ) : ℝ) / 2)) :
    |(2 * (m : ℝ) / (c * ((t : ℝ) + 1))) * r| ≤
      2 * (m : ℝ) * (1 + (m : ℝ) ^ 2) *
        (C * (Real.sin θ)⁻¹ * (t : ℝ) ^ (-5 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2)) := by
  have ht1_pos : 0 < (t : ℝ) + 1 := by positivity
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc
    (2 * (m : ℝ) / (c * ((t : ℝ) + 1))) * |r|
      ≤ 2 * (m : ℝ) * (1 + (m : ℝ) ^ 2) * C *
          ((Real.sin θ)⁻¹ * (1 + c ^ 2) ^ ((t : ℝ) / 2)) *
          (((t : ℝ) + 1)⁻¹ * ((t + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ)) := by
        refine (mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq ?_
        rw [show (2 * (m : ℝ) / (c * ((t : ℝ) + 1))) *
            (C * (1 + (m : ℝ) ^ 2) * ((t + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) *
              (1 + c ^ 2) ^ (((t + 1 : ℕ) : ℝ) / 2)) =
          2 * (m : ℝ) * (1 + (m : ℝ) ^ 2) * C *
            ((1 + c ^ 2) ^ (((t + 1 : ℕ) : ℝ) / 2) / c) *
            (((t : ℝ) + 1)⁻¹ * ((t + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ)) by
          field_simp [hc.ne', ht1_pos.ne'], hc_div]
    _ ≤ 2 * (m : ℝ) * (1 + (m : ℝ) ^ 2) *
          (C * (Real.sin θ)⁻¹ * (t : ℝ) ^ (-5 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2)) :=
        (mul_le_mul_of_nonneg_left ht1_rpow (by positivity)).trans_eq (by ring)

/-- Sharp large-time asymptotic expansion of the four-step difference
`Real.discreteBesselJ c (2 * n) t - Real.discreteBesselJ c (2 * n + 4) t`: for every `0 < c`, with
stationary-phase angle `θ = arccos ((1 + c ^ 2) ^ (-1 / 2))`, the leading `t ^ (-1 / 2)` terms
cancel identically and there exists `C' > 0` depending only on `c` such that for all `n, t : ℕ`
with `1 ≤ t`, the difference from the subleading `t ^ (-3 / 2) (1 + c ^ 2) ^ (t / 2)` profile is
bounded by `C' * (1 + n ^ 3) * t ^ (-5 / 2) * (1 + c ^ 2) ^ (t / 2)`. -/
theorem exists_abs_discreteBesselJ_two_mul_sub_add_four_le {c : ℝ} (hc : 0 < c) :
    let θ : ℝ := Real.arccos ((1 + c ^ 2) ^ (-1 / 2 : ℝ))
    ∃ C' > 0, ∀ (n t : ℕ), 1 ≤ t →
      |Real.discreteBesselJ c (2 * n) t - Real.discreteBesselJ c (2 * n + 4) t -
          (-1 : ℝ) ^ n *
            (8 * ((n : ℝ) + 1) * Real.sqrt (2 / Real.pi) * Real.sin θ ^ (-3 / 2 : ℝ) *
              (t : ℝ) ^ (-3 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) *
              Real.cos (((t : ℝ) + 3 / 2) * θ - 3 * Real.pi / 4))| ≤
        C' * (1 + (n : ℝ) ^ 3) * (t : ℝ) ^ (-5 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) := by
  dsimp only; rw [← discreteBesselPhaseAngle_def c]
  set θ : ℝ := c.discreteBesselPhaseAngle
  have hsin_θ : Real.sin θ = c / Real.sqrt (1 + c ^ 2) := sin_discreteBesselPhaseAngle hc
  have hsin_pos : 0 < Real.sin θ := sin_discreteBesselPhaseAngle_pos hc
  have hc1_pos : 0 < 1 + c ^ 2 := by positivity
  obtain ⟨C, hC_pos, hJ⟩ := exists_abs_discreteBesselJ_sub_cos_le hc
  rw [← discreteBesselPhaseAngle_def c] at hJ
  let C' : ℝ := 24 * Real.sqrt (2 / Real.pi) * Real.sin θ ^ (-3 / 2 : ℝ) +
    480 * C * (Real.sin θ)⁻¹
  refine ⟨C', by positivity, fun n t ht ↦ ?_⟩
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ht)
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht1_pos : 0 < (t : ℝ) + 1 := by linarith
  have hrec := discreteBesselJ_two_mul_sub_discreteBesselJ_two_mul_add_four hc.ne' n t
  let M : ℕ → ℝ := fun m ↦
    Real.sqrt (2 / (Real.pi * ((t + 1 : ℕ) : ℝ) * Real.sin θ)) *
      (1 + c ^ 2) ^ (((t + 1 : ℕ) : ℝ) / 2) *
      Real.cos ((((t + 1 : ℕ) : ℝ) + 1 / 2) * θ - (m : ℝ) * Real.pi / 2 - Real.pi / 4)
  let R : ℕ → ℝ := fun m ↦ Real.discreteBesselJ c m (t + 1) - M m
  have hc_pow_div :
      (1 + c ^ 2) ^ (((t + 1 : ℕ) : ℝ) / 2) / c =
        (Real.sin θ)⁻¹ * (1 + c ^ 2) ^ ((t : ℝ) / 2) := by
    have hexp_add :
        (1 + c ^ 2) ^ (((t + 1 : ℕ) : ℝ) / 2) =
          (1 + c ^ 2) ^ ((t : ℝ) / 2) * Real.sqrt (1 + c ^ 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hc1_pos]; congr 1; push_cast; ring
    rw [hexp_add, hsin_θ, inv_div]; field_simp [hc.ne']
  have hsqrt_split :
      Real.sqrt (2 / (Real.pi * ((t + 1 : ℕ) : ℝ) * Real.sin θ)) =
        Real.sqrt (2 / Real.pi) * ((t : ℝ) + 1) ^ (-1 / 2 : ℝ) *
          Real.sin θ ^ (-1 / 2 : ℝ) := by
    rw [show 2 / (Real.pi * ((t + 1 : ℕ) : ℝ) * Real.sin θ) =
        (2 / Real.pi) * (((t : ℝ) + 1)⁻¹ * (Real.sin θ)⁻¹) by
        push_cast; field_simp [Real.pi_ne_zero, ht1_pos.ne', hsin_pos.ne'],
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_inv,
      Real.sqrt_eq_rpow ((t : ℝ) + 1), Real.sqrt_eq_rpow (Real.sin θ), ← Real.rpow_neg ht1_pos.le,
      ← Real.rpow_neg hsin_pos.le]
    ring_nf
  have hM_comb :
      (2 * (2 * (n : ℝ) + 1) / (c * ((t : ℝ) + 1))) * M (2 * n + 1) -
          (2 * (2 * (n : ℝ) + 3) / (c * ((t : ℝ) + 1))) * M (2 * n + 3) =
        (-1 : ℝ) ^ n *
          (8 * ((n : ℝ) + 1) * Real.sqrt (2 / Real.pi) * Real.sin θ ^ (-3 / 2 : ℝ) *
            ((t : ℝ) + 1) ^ (-3 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) *
            Real.cos (((t : ℝ) + 3 / 2) * θ - 3 * Real.pi / 4)) := by
    obtain ⟨hcos1, hcos3⟩ := cos_sub_odd_pi_div_two (((t : ℝ) + 3 / 2) * θ) n
    have hc_rew : (1 + c ^ 2) ^ (((t + 1 : ℕ) : ℝ) / 2) =
        c * ((Real.sin θ)⁻¹ * (1 + c ^ 2) ^ ((t : ℝ) / 2)) := by
      rw [← hc_pow_div]; field_simp [hc.ne']
    dsimp only [M]
    rw [show (((t + 1 : ℕ) : ℝ) + 1 / 2) * θ = ((t : ℝ) + 3 / 2) * θ by push_cast; ring,
      hcos1, hcos3, hsqrt_split, hc_rew]
    have hsin_rpow : (Real.sin θ)⁻¹ * Real.sin θ ^ (-1 / 2 : ℝ) = Real.sin θ ^ (-3 / 2 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hsin_pos]; congr 1; norm_num
    have ht_rpow : ((t : ℝ) + 1)⁻¹ * ((t : ℝ) + 1) ^ (-1 / 2 : ℝ) =
        ((t : ℝ) + 1) ^ (-3 / 2 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht1_pos]; congr 1; norm_num
    calc
      2 * (2 * (n : ℝ) + 1) / (c * ((t : ℝ) + 1)) *
          (Real.sqrt (2 / Real.pi) * ((t : ℝ) + 1) ^ (-1 / 2 : ℝ) * Real.sin θ ^ (-1 / 2 : ℝ) *
            (c * ((Real.sin θ)⁻¹ * (1 + c ^ 2) ^ ((t : ℝ) / 2))) *
            ((-1 : ℝ) ^ n * Real.cos (((t : ℝ) + 3 / 2) * θ - 3 * Real.pi / 4))) -
        2 * (2 * (n : ℝ) + 3) / (c * ((t : ℝ) + 1)) *
          (Real.sqrt (2 / Real.pi) * ((t : ℝ) + 1) ^ (-1 / 2 : ℝ) * Real.sin θ ^ (-1 / 2 : ℝ) *
            (c * ((Real.sin θ)⁻¹ * (1 + c ^ 2) ^ ((t : ℝ) / 2))) *
            -((-1 : ℝ) ^ n * Real.cos (((t : ℝ) + 3 / 2) * θ - 3 * Real.pi / 4)))
        = (-1 : ℝ) ^ n *
            (8 * ((n : ℝ) + 1) * Real.sqrt (2 / Real.pi) *
              ((Real.sin θ)⁻¹ * Real.sin θ ^ (-1 / 2 : ℝ)) *
              (((t : ℝ) + 1)⁻¹ * ((t : ℝ) + 1) ^ (-1 / 2 : ℝ)) *
              (1 + c ^ 2) ^ ((t : ℝ) / 2) *
              Real.cos (((t : ℝ) + 3 / 2) * θ - 3 * Real.pi / 4)) := by
          field_simp [hc.ne', ht1_pos.ne']; ring
      _ = (-1 : ℝ) ^ n *
            (8 * ((n : ℝ) + 1) * Real.sqrt (2 / Real.pi) * Real.sin θ ^ (-3 / 2 : ℝ) *
              ((t : ℝ) + 1) ^ (-3 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) *
              Real.cos (((t : ℝ) + 3 / 2) * θ - 3 * Real.pi / 4)) := by rw [hsin_rpow, ht_rpow]
  let Target : ℝ :=
    (-1 : ℝ) ^ n *
      (8 * ((n : ℝ) + 1) * Real.sqrt (2 / Real.pi) * Real.sin θ ^ (-3 / 2 : ℝ) *
        (t : ℝ) ^ (-3 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) *
        Real.cos (((t : ℝ) + 3 / 2) * θ - 3 * Real.pi / 4))
  let Target_shift : ℝ :=
    (-1 : ℝ) ^ n *
      (8 * ((n : ℝ) + 1) * Real.sqrt (2 / Real.pi) * Real.sin θ ^ (-3 / 2 : ℝ) *
        ((t : ℝ) + 1) ^ (-3 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) *
        Real.cos (((t : ℝ) + 3 / 2) * θ - 3 * Real.pi / 4))
  have hdecomp :
      Real.discreteBesselJ c (2 * n) t - Real.discreteBesselJ c (2 * n + 4) t - Target =
        (Target_shift - Target) +
          ((2 * (2 * (n : ℝ) + 1) / (c * ((t : ℝ) + 1))) * R (2 * n + 1) -
            (2 * (2 * (n : ℝ) + 3) / (c * ((t : ℝ) + 1))) * R (2 * n + 3)) := by
    rw [hrec, show Real.discreteBesselJ c (2 * n + 1) (t + 1) = M (2 * n + 1) + R (2 * n + 1) by
        dsimp only [R]; ring,
      show Real.discreteBesselJ c (2 * n + 3) (t + 1) = M (2 * n + 3) + R (2 * n + 3) by
        dsimp only [R]; ring]
    dsimp only [Target_shift]
    linear_combination hM_comb
  have hshift_err :
      |Target_shift - Target| ≤
        24 * Real.sqrt (2 / Real.pi) * Real.sin θ ^ (-3 / 2 : ℝ) * (1 + (n : ℝ) ^ 3) *
          (t : ℝ) ^ (-5 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) := by
    obtain ⟨hdiff_nn, hdiff_le⟩ := rpow_neg_three_halves_sub_succ_le ht1
    let pos_fac : ℝ :=
      8 * ((n : ℝ) + 1) * Real.sqrt (2 / Real.pi) * Real.sin θ ^ (-3 / 2 : ℝ) *
        ((t : ℝ) ^ (-3 / 2 : ℝ) - ((t : ℝ) + 1) ^ (-3 / 2 : ℝ)) * (1 + c ^ 2) ^ ((t : ℝ) / 2)
    have hpos_nn : 0 ≤ pos_fac := by dsimp only [pos_fac]; positivity
    have habs_sub : |Target_shift - Target| =
        |Real.cos (((t : ℝ) + 3 / 2) * θ - 3 * Real.pi / 4)| * pos_fac := by
      rw [show Target_shift - Target =
          -((-1 : ℝ) ^ n * Real.cos (((t : ℝ) + 3 / 2) * θ - 3 * Real.pi / 4)) * pos_fac by
          dsimp only [Target_shift, Target, pos_fac]; ring,
        abs_mul, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg hpos_nn]
    have hn_le : (n : ℝ) + 1 ≤ 2 * (1 + (n : ℝ) ^ 3) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · norm_num
      · linarith [(nat_cast_le_cube hn_pos).1]
    have hpf_le : pos_fac ≤ 24 * Real.sqrt (2 / Real.pi) * Real.sin θ ^ (-3 / 2 : ℝ) *
        (1 + (n : ℝ) ^ 3) * (t : ℝ) ^ (-5 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) := by
      dsimp only [pos_fac]
      have ha_le : 8 * ((n : ℝ) + 1) * Real.sqrt (2 / Real.pi) * Real.sin θ ^ (-3 / 2 : ℝ) ≤
          8 * (2 * (1 + (n : ℝ) ^ 3)) * Real.sqrt (2 / Real.pi) * Real.sin θ ^ (-3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul ha_le hdiff_le hdiff_nn (by positivity))
        (by positivity)).trans_eq (by ring)
    rw [habs_sub]
    exact (mul_le_mul (Real.abs_cos_le_one _) hpf_le hpos_nn zero_le_one).trans_eq (one_mul _)
  have hrem_err :
      |(2 * (2 * (n : ℝ) + 1) / (c * ((t : ℝ) + 1))) * R (2 * n + 1) -
          (2 * (2 * (n : ℝ) + 3) / (c * ((t : ℝ) + 1))) * R (2 * n + 3)| ≤
        480 * C * (Real.sin θ)⁻¹ * (1 + (n : ℝ) ^ 3) *
          (t : ℝ) ^ (-5 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) := by
    have ht1_rpow :
        ((t : ℝ) + 1)⁻¹ * ((t + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) ≤ (t : ℝ) ^ (-5 / 2 : ℝ) := by
      rw [show ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 by push_cast; rfl,
        ← Real.rpow_neg_one ((t : ℝ) + 1), ← Real.rpow_add ht1_pos,
        show (-1 : ℝ) + (-3 / 2 : ℝ) = -(5 / 2 : ℝ) by norm_num,
        show (-5 / 2 : ℝ) = -(5 / 2 : ℝ) by norm_num,
        Real.rpow_neg ht1_pos.le, Real.rpow_neg ht_pos.le]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow ht_pos.le (by linarith) (by norm_num))
    have hterm1 : |(2 * ((2 * n + 1 : ℕ) : ℝ) / (c * ((t : ℝ) + 1))) * R (2 * n + 1)| ≤
        2 * ((2 * n + 1 : ℕ) : ℝ) * (1 + ((2 * n + 1 : ℕ) : ℝ) ^ 2) *
          (C * (Real.sin θ)⁻¹ * (t : ℝ) ^ (-5 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2)) :=
      abs_div_mul_rem_le hc hC_pos.le hsin_pos hc_pow_div ht1_rpow (2 * n + 1)
        (hJ (2 * n + 1) (t + 1) (by omega))
    have hterm3 : |(2 * ((2 * n + 3 : ℕ) : ℝ) / (c * ((t : ℝ) + 1))) * R (2 * n + 3)| ≤
        2 * ((2 * n + 3 : ℕ) : ℝ) * (1 + ((2 * n + 3 : ℕ) : ℝ) ^ 2) *
          (C * (Real.sin θ)⁻¹ * (t : ℝ) ^ (-5 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2)) :=
      abs_div_mul_rem_le hc hC_pos.le hsin_pos hc_pow_div ht1_rpow (2 * n + 3)
        (hJ (2 * n + 3) (t + 1) (by omega))
    rw [show (2 * (2 * (n : ℝ) + 1) / (c * ((t : ℝ) + 1))) =
        2 * ((2 * n + 1 : ℕ) : ℝ) / (c * ((t : ℝ) + 1)) by push_cast; rfl,
      show (2 * (2 * (n : ℝ) + 3) / (c * ((t : ℝ) + 1))) =
        2 * ((2 * n + 3 : ℕ) : ℝ) / (c * ((t : ℝ) + 1)) by push_cast; rfl]
    have hadd13 := add_le_add hterm1 hterm3
    rw [← add_mul] at hadd13
    have hW_nn : 0 ≤ C * (Real.sin θ)⁻¹ * (t : ℝ) ^ (-5 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) := by
      positivity
    exact (((abs_sub _ _).trans hadd13).trans
      (mul_le_mul_of_nonneg_right (poly_odd_orders_le_cube n) hW_nn)).trans_eq (by ring)
  change |Real.discreteBesselJ c (2 * n) t - Real.discreteBesselJ c (2 * n + 4) t - Target| ≤ _
  rw [hdecomp]
  exact ((abs_add_le _ _).trans (add_le_add hshift_err hrem_err)).trans_eq
    (by dsimp only [C']; ring)

/-- Big-`O` large-time asymptotic expansion of the four-step difference
`Real.discreteBesselJ c (2 * n) t - Real.discreteBesselJ c (2 * n + 4) t` at `Filter.atTop` for
fixed `0 < c` and `n : ℕ`. -/
theorem isBigO_discreteBesselJ_two_mul_sub_add_four {c : ℝ} (hc : 0 < c) (n : ℕ) :
    let θ : ℝ := Real.arccos ((1 + c ^ 2) ^ (-1 / 2 : ℝ))
    (fun t : ℕ ↦
        Real.discreteBesselJ c (2 * n) t - Real.discreteBesselJ c (2 * n + 4) t -
          (-1 : ℝ) ^ n *
            (8 * ((n : ℝ) + 1) * Real.sqrt (2 / Real.pi) * Real.sin θ ^ (-3 / 2 : ℝ) *
              (t : ℝ) ^ (-3 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) *
              Real.cos (((t : ℝ) + 3 / 2) * θ - 3 * Real.pi / 4))) =O[atTop]
      fun t : ℕ ↦ (t : ℝ) ^ (-5 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) := by
  dsimp only
  obtain ⟨C', _, hbound⟩ := exists_abs_discreteBesselJ_two_mul_sub_add_four_le hc
  refine Asymptotics.isBigO_iff.mpr ⟨C' * (1 + (n : ℝ) ^ 3), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact (hbound n t ht).trans_eq (mul_assoc _ _ _)

/-- Under the leading `√t * (1 + c ^ 2) ^ (-t / 2)` stationary-phase normalization, the four-step
difference `Real.discreteBesselJ c (2 * n) t - Real.discreteBesselJ c (2 * n + 4) t` tends to `0`
as `t → ∞` for every `0 < c` and `n : ℕ`. -/
theorem tendsto_sqrt_mul_discreteBesselJ_two_mul_sub_add_four {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Tendsto
      (fun t : ℕ ↦
        Real.sqrt t * (1 + c ^ 2) ^ (-(t : ℝ) / 2) *
          (Real.discreteBesselJ c (2 * n) t - Real.discreteBesselJ c (2 * n + 4) t))
      atTop (𝓝 0) := by
  obtain ⟨C', _, hbound⟩ := exists_abs_discreteBesselJ_two_mul_sub_add_four_le hc
  rw [← discreteBesselPhaseAngle_def c] at hbound
  let θ : ℝ := c.discreteBesselPhaseAngle
  have hsin_pos : 0 < Real.sin θ := sin_discreteBesselPhaseAngle_pos hc
  have hc1_pos : 0 < 1 + c ^ 2 := by positivity
  let M_const : ℝ := 8 * ((n : ℝ) + 1) * Real.sqrt (2 / Real.pi) * Real.sin θ ^ (-3 / 2 : ℝ) +
    C' * (1 + (n : ℝ) ^ 3)
  have hlim_zero : Tendsto (fun t : ℕ ↦ M_const * (t : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul M_const
  refine squeeze_zero_norm' ?_ hlim_zero
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ht)
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hmain_abs :
      |Real.discreteBesselJ c (2 * n) t - Real.discreteBesselJ c (2 * n + 4) t| ≤
        M_const * (t : ℝ) ^ (-3 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) := by
    let main_t : ℝ := (-1 : ℝ) ^ n *
      (8 * ((n : ℝ) + 1) * Real.sqrt (2 / Real.pi) * Real.sin θ ^ (-3 / 2 : ℝ) *
        (t : ℝ) ^ (-3 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) *
        Real.cos (((t : ℝ) + 3 / 2) * θ - 3 * Real.pi / 4))
    have hmain_le : |main_t| ≤ 8 * ((n : ℝ) + 1) * Real.sqrt (2 / Real.pi) *
        Real.sin θ ^ (-3 / 2 : ℝ) * (t : ℝ) ^ (-3 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) := by
      dsimp only [main_t]
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul,
        abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans_eq (mul_one _)
    have herr_le :
        |Real.discreteBesselJ c (2 * n) t - Real.discreteBesselJ c (2 * n + 4) t - main_t| ≤
          C' * (1 + (n : ℝ) ^ 3) * (t : ℝ) ^ (-3 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) :=
      (hbound n t ht).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num))
          (by positivity)) (by positivity))
    have htri := abs_add_le
      (Real.discreteBesselJ c (2 * n) t - Real.discreteBesselJ c (2 * n + 4) t - main_t) main_t
    rw [sub_add_cancel] at htri
    dsimp only [M_const]; linarith [htri, herr_le, hmain_le]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  have hcancel_c : (1 + c ^ 2) ^ (-(t : ℝ) / 2) * (1 + c ^ 2) ^ ((t : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hc1_pos, show -(t : ℝ) / 2 + (t : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  have hcancel_t : Real.sqrt (t : ℝ) * (t : ℝ) ^ (-3 / 2 : ℝ) = (t : ℝ)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht_pos,
      show (1 / 2 : ℝ) + (-3 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  exact (mul_le_mul_of_nonneg_left hmain_abs (by positivity)).trans_eq
    (by linear_combination M_const * (t : ℝ)⁻¹ * hcancel_c +
      M_const * ((1 + c ^ 2) ^ (-(t : ℝ) / 2) * (1 + c ^ 2) ^ ((t : ℝ) / 2)) * hcancel_t)

end Real
