module

public import PaperLib.Analysis.OrthogonalPolynomials.ContinuousDualHahnMeasure.Defs

import PaperLib.Analysis.Complex.HardySpace.HalfPlane
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Archimedean
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.ExponentialMellin
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Integrability
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.MellinShift
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.RealFactor
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Values

/-!
# Barnes Kernel and Vertical Contour Shift for the Continuous Dual Hahn Measure

This module introduces the reflection-odd Barnes kernel
$$
  K_{a,b,c}(z)
  = -\frac{\Gamma(a+z)\Gamma(b+z)\Gamma(c+z)\Gamma(a+1-z)\Gamma(b+1-z)\Gamma(c+1-z)
      \sin(2\pi z)}{\pi}
$$
and establishes its reflection antisymmetry `K(1 - z) = -K(z)`, its imaginary-axis sum identity
`K(iy) + K(-iy) = ((c² + y²) - (a + c)(b + c)) w_{a,b,c}(y)`, quadratic vertical-strip decay, and
the vertical contour shift from `Re z = 0` to `Re z = 1/2` across at most one interior simple pole.

## Main declarations

* `ContinuousDualHahn.barnesKernel`: the reflection-odd Barnes kernel.
* `ContinuousDualHahn.vertical_shift_zero_to_half`: generic vertical contour shift across
  `0 ≤ Re z ≤ 1/2` for a kernel with at most one simple pole in `(0, 1/2)` and vanishing integral
  on `Re z = 1/2`.
* `ContinuousDualHahn.contIntegral_one_add_one_of_pos`: holomorphic contour shift yielding
  `contIntegral a b (c + 1) 1 = (a + c)(b + c) contIntegral a b c 1` for `c > 0`.
* `ContinuousDualHahn.contIntegral_one_div_gamma_add_nat`: invariance of
  `contIntegral a b (c + n) 1 / (Γ(a + c + n) Γ(b + c + n))` under `n : ℕ` for `c > 0`.
-/

@[expose] public section

open Complex MeasureTheory Filter Set Topology
open scoped Nat Real

namespace ContinuousDualHahn

/-- Reflection-odd Barnes kernel whose imaginary-axis integral yields the `c ↦ c + 1` shift
difference of `contIntegral a b c 1`. -/
noncomputable def barnesKernel (a b c : ℝ) (z : ℂ) : ℂ :=
  -Complex.Gamma ((a : ℂ) + z) * Complex.Gamma ((b : ℂ) + z) * Complex.Gamma ((c : ℂ) + z) *
    Complex.Gamma ((a : ℂ) + 1 - z) * Complex.Gamma ((b : ℂ) + 1 - z) *
    Complex.Gamma ((c : ℂ) + 1 - z) * Complex.sin (2 * (Real.pi : ℂ) * z) / (Real.pi : ℂ)

/-- Definitional expansion of `ContinuousDualHahn.barnesKernel`. -/
theorem barnesKernel_def (a b c : ℝ) (z : ℂ) :
    barnesKernel a b c z =
      -Complex.Gamma ((a : ℂ) + z) * Complex.Gamma ((b : ℂ) + z) * Complex.Gamma ((c : ℂ) + z) *
        Complex.Gamma ((a : ℂ) + 1 - z) * Complex.Gamma ((b : ℂ) + 1 - z) *
        Complex.Gamma ((c : ℂ) + 1 - z) * Complex.sin (2 * (Real.pi : ℂ) * z) / (Real.pi : ℂ) :=
  rfl

/-- Reflection antisymmetry `barnesKernel a b c (1 - z) = -barnesKernel a b c z`. -/
theorem barnesKernel_one_sub (a b c : ℝ) (z : ℂ) :
    barnesKernel a b c (1 - z) = -barnesKernel a b c z := by
  unfold barnesKernel
  have hsin : Complex.sin (2 * (Real.pi : ℂ) * (1 - z)) = -Complex.sin (2 * (Real.pi : ℂ) * z) := by
    have h1 : 2 * (Real.pi : ℂ) * (1 - z) = -(2 * (Real.pi : ℂ) * z) + 2 * (Real.pi : ℂ) := by
      ring
    rw [h1, Complex.sin_add_two_pi, Complex.sin_neg]
  have ha1 : (a : ℂ) + (1 - z) = (a : ℂ) + 1 - z := by ring
  have hb1 : (b : ℂ) + (1 - z) = (b : ℂ) + 1 - z := by ring
  have hc1 : (c : ℂ) + (1 - z) = (c : ℂ) + 1 - z := by ring
  have ha2 : (a : ℂ) + 1 - (1 - z) = (a : ℂ) + z := by ring
  have hb2 : (b : ℂ) + 1 - (1 - z) = (b : ℂ) + z := by ring
  have hc2 : (c : ℂ) + 1 - (1 - z) = (c : ℂ) + z := by ring
  rw [hsin, ha1, hb1, hc1, ha2, hb2, hc2]
  ring

private lemma weight_eq_gamma_prod_complex (a b c : ℝ) {y : ℝ} (hy : y ≠ 0) :
    (weight a b c y : ℂ) =
      Complex.Gamma ((a : ℂ) + Complex.I * y) * Complex.Gamma ((a : ℂ) - Complex.I * y) *
        Complex.Gamma ((b : ℂ) + Complex.I * y) * Complex.Gamma ((b : ℂ) - Complex.I * y) *
        Complex.Gamma ((c : ℂ) + Complex.I * y) * Complex.Gamma ((c : ℂ) - Complex.I * y) /
        (Complex.Gamma (2 * Complex.I * y) * Complex.Gamma (-2 * Complex.I * y)) := by
  rw [weight_def]
  set q : ℂ := Complex.Gamma ((a : ℂ) + Complex.I * y) * Complex.Gamma ((b : ℂ) + Complex.I * y) *
      Complex.Gamma ((c : ℂ) + Complex.I * y) / Complex.Gamma (2 * Complex.I * y)
  have hnorm : ((‖q‖ ^ 2 : ℝ) : ℂ) = q * starRingEnd ℂ q := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnorm]
  have hconj (x : ℝ) : starRingEnd ℂ (Complex.Gamma ((x : ℂ) + Complex.I * y)) =
      Complex.Gamma ((x : ℂ) - Complex.I * y) := by
    rw [← Complex.Gamma_conj]; congr 1; simp [sub_eq_add_neg]
  have hconj2 : starRingEnd ℂ (Complex.Gamma (2 * Complex.I * y)) =
      Complex.Gamma (-2 * Complex.I * y) := by
    rw [← Complex.Gamma_conj]; congr 1; apply Complex.ext <;> simp
  have hqconj : starRingEnd ℂ q =
      Complex.Gamma ((a : ℂ) - Complex.I * y) * Complex.Gamma ((b : ℂ) - Complex.I * y) *
        Complex.Gamma ((c : ℂ) - Complex.I * y) / Complex.Gamma (-2 * Complex.I * y) := by
    dsimp only [q]
    rw [map_div₀, map_mul, map_mul, hconj a, hconj b, hconj c, hconj2]
  have hne1 : Complex.Gamma (2 * Complex.I * y) ≠ 0 := by
    have : 2 * Complex.I * (y : ℂ) = ((0 : ℝ) : ℂ) + ((2 * y : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this]; exact Complex.Gamma_add_mul_I_ne_zero (mul_ne_zero two_ne_zero hy)
  have hne2 : Complex.Gamma (-2 * Complex.I * y) ≠ 0 := by
    have : -2 * Complex.I * (y : ℂ) = ((0 : ℝ) : ℂ) + ((-(2 * y) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this]; exact Complex.Gamma_add_mul_I_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hy))
  rw [hqconj]; dsimp only [q]; field_simp [hne1, hne2]

private lemma barnesKernel_imag_add_neg (a b c : ℝ) {y : ℝ} (hy : y ≠ 0) :
    barnesKernel a b c (Complex.I * y) + barnesKernel a b c (-(Complex.I * y)) =
      (((c : ℂ) ^ 2 + (y : ℂ) ^ 2) - ((a : ℂ) + c) * ((b : ℂ) + c)) * (weight a b c y : ℂ) := by
  have hne_im (x : ℝ) (s : ℝ) (hs : s ≠ 0) : (x : ℂ) + Complex.I * s ≠ 0 := fun h ↦
    hs (by simpa using congrArg Complex.im h)
  have hsub (x : ℝ) (s : ℝ) (hs : s ≠ 0) :
      Complex.Gamma ((x : ℂ) + 1 - Complex.I * s) =
        ((x : ℂ) - Complex.I * s) * Complex.Gamma ((x : ℂ) - Complex.I * s) := by
    have h1 : (x : ℂ) + 1 - Complex.I * s = ((x : ℂ) - Complex.I * s) + 1 := by ring
    have hne : (x : ℂ) - Complex.I * s ≠ 0 := fun h ↦ hs (by simpa using congrArg Complex.im h)
    rw [h1, Complex.Gamma_add_one _ hne]
  have hadd (x : ℝ) (s : ℝ) (hs : s ≠ 0) :
      Complex.Gamma ((x : ℂ) + 1 - (-(Complex.I * s))) =
        ((x : ℂ) + Complex.I * s) * Complex.Gamma ((x : ℂ) + Complex.I * s) := by
    have h1 : (x : ℂ) + 1 - (-(Complex.I * s)) = ((x : ℂ) + Complex.I * s) + 1 := by ring
    rw [h1, Complex.Gamma_add_one _ (hne_im x s hs)]
  have h2y_ne : 2 * Complex.I * (y : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hy)
  have hrefl : Complex.sin (2 * (Real.pi : ℂ) * (Complex.I * y)) / (Real.pi : ℂ) =
      1 / (-(2 * Complex.I * y) * Complex.Gamma (2 * Complex.I * y) *
        Complex.Gamma (-2 * Complex.I * y)) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hG := Complex.Gamma_mul_Gamma_one_sub (2 * Complex.I * (y : ℂ))
    have hG1 : Complex.Gamma (1 - 2 * Complex.I * y) =
        -(2 * Complex.I * y) * Complex.Gamma (-2 * Complex.I * y) := by
      have h1 : (1 : ℂ) - 2 * Complex.I * y = (-2 * Complex.I * y) + 1 := by ring
      rw [h1, Complex.Gamma_add_one _ (by simpa [neg_mul] using neg_ne_zero.mpr h2y_ne)]
      ring
    have hsin_ne : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * y)) ≠ 0 := by
      rw [show (Real.pi : ℂ) * (2 * Complex.I * y) = ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.sin_mul_I]
      refine mul_ne_zero ?_ Complex.I_ne_zero
      rw [← Complex.ofReal_sinh, Complex.ofReal_ne_zero]
      intro h0
      have h2piy : 2 * Real.pi * y ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_pos.ne') hy
      rw [Real.sinh_eq, div_eq_zero_iff, sub_eq_zero] at h0
      rcases h0 with h0 | h0
      · have harg := Real.exp_injective h0
        exact h2piy (by linarith)
      · norm_num at h0
    have hG2_ne : Complex.Gamma (2 * Complex.I * y) ≠ 0 := by
      rw [show 2 * Complex.I * (y : ℂ) = ((0 : ℝ) : ℂ) + ((2 * y : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.Gamma_add_mul_I_ne_zero (mul_ne_zero two_ne_zero hy)
    have hG2n_ne : Complex.Gamma (-2 * Complex.I * y) ≠ 0 := by
      rw [show -2 * Complex.I * (y : ℂ) = ((0 : ℝ) : ℂ) + ((-(2 * y) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.Gamma_add_mul_I_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hy))
    rw [show 2 * (Real.pi : ℂ) * (Complex.I * y) = (Real.pi : ℂ) * (2 * Complex.I * y) by ring]
    rw [hG1] at hG
    have hprod : Complex.Gamma (2 * Complex.I * y) * (-(2 * Complex.I * y) *
        Complex.Gamma (-2 * Complex.I * y)) * Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * y)) =
        (Real.pi : ℂ) := by
      rw [hG]; exact div_mul_cancel₀ _ hsin_ne
    have hden_ne : -(2 * Complex.I * y) * Complex.Gamma (2 * Complex.I * y) *
        Complex.Gamma (-2 * Complex.I * y) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2y_ne) hG2_ne) hG2n_ne
    rw [div_eq_div_iff hpi hden_ne]
    linear_combination hprod
  have hrefl_neg : Complex.sin (2 * (Real.pi : ℂ) * (-(Complex.I * y))) / (Real.pi : ℂ) =
      -(Complex.sin (2 * (Real.pi : ℂ) * (Complex.I * y)) / (Real.pi : ℂ)) := by
    rw [mul_neg, Complex.sin_neg, neg_div]
  rw [weight_eq_gamma_prod_complex a b c hy]
  unfold barnesKernel
  rw [mul_div_assoc, mul_div_assoc, hrefl_neg, hrefl]
  have hsub_a := hsub a y hy; have hsub_b := hsub b y hy; have hsub_c := hsub c y hy
  have hadd_a := hadd a y hy; have hadd_b := hadd b y hy; have hadd_c := hadd c y hy
  have hma : (a : ℂ) + -(Complex.I * y) = (a : ℂ) - Complex.I * y := by ring
  have hmb : (b : ℂ) + -(Complex.I * y) = (b : ℂ) - Complex.I * y := by ring
  have hmc : (c : ℂ) + -(Complex.I * y) = (c : ℂ) - Complex.I * y := by ring
  rw [hsub_a, hsub_b, hsub_c, hadd_a, hadd_b, hadd_c, hma, hmb, hmc]
  have hG2_ne : Complex.Gamma (2 * Complex.I * y) ≠ 0 := by
    rw [show 2 * Complex.I * (y : ℂ) = ((0 : ℝ) : ℂ) + ((2 * y : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.Gamma_add_mul_I_ne_zero (mul_ne_zero two_ne_zero hy)
  have hG2n_ne : Complex.Gamma (-2 * Complex.I * y) ≠ 0 := by
    rw [show -2 * Complex.I * (y : ℂ) = ((0 : ℝ) : ℂ) + ((-(2 * y) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.Gamma_add_mul_I_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hy))
  have hG2_prod_ne : Complex.Gamma (2 * Complex.I * y) * Complex.Gamma (-2 * Complex.I * y) ≠ 0 :=
    mul_ne_zero hG2_ne hG2n_ne
  have hden1 : -(2 * Complex.I * y) * Complex.Gamma (2 * Complex.I * y) *
      Complex.Gamma (-2 * Complex.I * y) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2y_ne) hG2_ne) hG2n_ne
  set P : ℂ := Complex.Gamma ((a : ℂ) + Complex.I * y) * Complex.Gamma ((a : ℂ) - Complex.I * y) *
    Complex.Gamma ((b : ℂ) + Complex.I * y) * Complex.Gamma ((b : ℂ) - Complex.I * y) *
    Complex.Gamma ((c : ℂ) + Complex.I * y) * Complex.Gamma ((c : ℂ) - Complex.I * y)
  have hpoly : -((a : ℂ) - Complex.I * y) * ((b : ℂ) - Complex.I * y) * ((c : ℂ) - Complex.I * y) +
      ((a : ℂ) + Complex.I * y) * ((b : ℂ) + Complex.I * y) * ((c : ℂ) + Complex.I * y) =
      -(2 * Complex.I * y) * (((c : ℂ) ^ 2 + (y : ℂ) ^ 2) - ((a : ℂ) + c) * ((b : ℂ) + c)) := by
    linear_combination (2 * Complex.I * (y : ℂ) ^ 3) * Complex.I_sq
  have hlhs :
      -Complex.Gamma ((a : ℂ) + Complex.I * y) * Complex.Gamma ((b : ℂ) + Complex.I * y) *
          Complex.Gamma ((c : ℂ) + Complex.I * y) *
          (((a : ℂ) - Complex.I * y) * Complex.Gamma ((a : ℂ) - Complex.I * y)) *
          (((b : ℂ) - Complex.I * y) * Complex.Gamma ((b : ℂ) - Complex.I * y)) *
          (((c : ℂ) - Complex.I * y) * Complex.Gamma ((c : ℂ) - Complex.I * y)) *
          (1 / (-(2 * Complex.I * y) * Complex.Gamma (2 * Complex.I * y) *
            Complex.Gamma (-2 * Complex.I * y))) +
        -Complex.Gamma ((a : ℂ) - Complex.I * y) * Complex.Gamma ((b : ℂ) - Complex.I * y) *
          Complex.Gamma ((c : ℂ) - Complex.I * y) *
          (((a : ℂ) + Complex.I * y) * Complex.Gamma ((a : ℂ) + Complex.I * y)) *
          (((b : ℂ) + Complex.I * y) * Complex.Gamma ((b : ℂ) + Complex.I * y)) *
          (((c : ℂ) + Complex.I * y) * Complex.Gamma ((c : ℂ) + Complex.I * y)) *
          -(1 / (-(2 * Complex.I * y) * Complex.Gamma (2 * Complex.I * y) *
            Complex.Gamma (-2 * Complex.I * y))) =
      P * (-((a : ℂ) - Complex.I * y) * ((b : ℂ) - Complex.I * y) * ((c : ℂ) - Complex.I * y) +
          ((a : ℂ) + Complex.I * y) * ((b : ℂ) + Complex.I * y) * ((c : ℂ) + Complex.I * y)) /
        (-(2 * Complex.I * y) * Complex.Gamma (2 * Complex.I * y) *
          Complex.Gamma (-2 * Complex.I * y)) := by
    dsimp only [P]; ring
  rw [hlhs, hpoly]
  have hrhs :
      (((c : ℂ) ^ 2 + (y : ℂ) ^ 2) - ((a : ℂ) + c) * ((b : ℂ) + c)) *
        (P / (Complex.Gamma (2 * Complex.I * y) * Complex.Gamma (-2 * Complex.I * y))) =
      (((c : ℂ) ^ 2 + (y : ℂ) ^ 2) - ((a : ℂ) + c) * ((b : ℂ) + c)) * P /
        (Complex.Gamma (2 * Complex.I * y) * Complex.Gamma (-2 * Complex.I * y)) := by ring
  rw [hrhs, div_eq_div_iff hden1 hG2_prod_ne]
  ring

/-- Uniform quadratic vertical-strip decay of `barnesKernel` on `0 ≤ Re z ≤ 1/2`. -/
theorem barnesKernel_strip_decay (a b c : ℝ) :
    ∃ B T₀ : ℝ, 0 < B ∧ 1 ≤ T₀ ∧ ∀ σ t : ℝ, σ ∈ Set.Icc (0 : ℝ) (1 / 2) → T₀ ≤ |t| →
      ‖barnesKernel a b c ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B / (1 + t ^ 2) := by
  obtain ⟨_, C₁, _, hC₁, hG₁⟩ := Complex.exists_vertical_strip_Gamma_bounds a (a + 1 / 2)
  obtain ⟨_, C₂, _, hC₂, hG₂⟩ := Complex.exists_vertical_strip_Gamma_bounds b (b + 1 / 2)
  obtain ⟨_, C₃, _, hC₃, hG₃⟩ := Complex.exists_vertical_strip_Gamma_bounds c (c + 1 / 2)
  obtain ⟨_, C₄, _, hC₄, hG₄⟩ := Complex.exists_vertical_strip_Gamma_bounds (a + 1 / 2) (a + 1)
  obtain ⟨_, C₅, _, hC₅, hG₅⟩ := Complex.exists_vertical_strip_Gamma_bounds (b + 1 / 2) (b + 1)
  obtain ⟨_, C₆, _, hC₆, hG₆⟩ := Complex.exists_vertical_strip_Gamma_bounds (c + 1 / 2) (c + 1)
  let p : ℝ := 2 * a + 2 * b + 2 * c + 2
  obtain ⟨D, hD, hD_bound⟩ := exists_rpow_mul_exp_neg_le (p := p) (α := Real.pi) (by positivity)
  let B : ℝ := 2 * (C₁ * C₂ * C₃ * C₄ * C₅ * C₆ / Real.pi) * D
  refine ⟨B, 1, by positivity, le_refl 1, fun σ t hσ ht ↦ ?_⟩
  have ht_pos : 0 < |t| := by linarith
  have h1 := (hG₁ (a + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ t ht).2
  have h2 := (hG₂ (b + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ t ht).2
  have h3 := (hG₃ (c + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ t ht).2
  have h4 := (hG₄ (a + 1 - σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩ (-t) (by simpa using ht)).2
  have h5 := (hG₅ (b + 1 - σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩ (-t) (by simpa using ht)).2
  have h6 := (hG₆ (c + 1 - σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩ (-t) (by simpa using ht)).2
  simp only [abs_neg] at h4 h5 h6
  have harg_add (x : ℝ) : (x : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) =
      (((x + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by push_cast; ring
  have harg_sub (x : ℝ) : (x : ℂ) + 1 - ((σ : ℂ) + (t : ℂ) * Complex.I) =
      (((x + 1 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  have hsin_le : ‖Complex.sin (2 * (Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      Real.exp (2 * Real.pi * |t|) := by
    rw [Complex.sin]
    have hnorm_e (w : ℂ) : ‖Complex.exp w‖ = Real.exp w.re := Complex.norm_exp w
    have h1' : ‖Complex.exp (-(2 * (Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)) * Complex.I)‖
        = Real.exp (2 * Real.pi * t) := by
      rw [hnorm_e]; congr 1; simp
    have h2' : ‖Complex.exp (2 * (Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) * Complex.I)‖
        = Real.exp (-(2 * Real.pi * t)) := by
      rw [hnorm_e]; congr 1; simp
    calc ‖(Complex.exp (-(2 * (Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)) * Complex.I) -
            Complex.exp (2 * (Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) * Complex.I)) *
            Complex.I / 2‖
        ≤ (Real.exp (2 * Real.pi * t) + Real.exp (-(2 * Real.pi * t))) / 2 := by
          rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
          gcongr; exact (norm_sub_le _ _).trans (by rw [h1', h2'])
      _ ≤ (Real.exp (2 * Real.pi * |t|) + Real.exp (2 * Real.pi * |t|)) / 2 := by
          have ha1 : 2 * Real.pi * t ≤ 2 * Real.pi * |t| := by
            have := le_abs_self t; nlinarith [Real.pi_pos]
          have ha2 : -(2 * Real.pi * t) ≤ 2 * Real.pi * |t| := by
            have := neg_le_abs t; nlinarith [Real.pi_pos]
          gcongr
      _ = Real.exp (2 * Real.pi * |t|) := by ring
  unfold barnesKernel
  rw [harg_add a, harg_add b, harg_add c, harg_sub a, harg_sub b, harg_sub c]
  rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hprod_le :
      ‖Complex.Gamma (↑(a + σ) + ↑t * Complex.I)‖ * ‖Complex.Gamma (↑(b + σ) + ↑t * Complex.I)‖ *
        ‖Complex.Gamma (↑(c + σ) + ↑t * Complex.I)‖ *
        ‖Complex.Gamma (↑(a + 1 - σ) + ↑(-t) * Complex.I)‖ *
        ‖Complex.Gamma (↑(b + 1 - σ) + ↑(-t) * Complex.I)‖ *
        ‖Complex.Gamma (↑(c + 1 - σ) + ↑(-t) * Complex.I)‖ *
        ‖Complex.sin (2 * ↑Real.pi * (↑σ + ↑t * Complex.I))‖ / Real.pi ≤
      (C₁ * C₂ * C₃ * C₄ * C₅ * C₆ / Real.pi) *
        (|t| ^ (a + σ - 1 / 2) * |t| ^ (b + σ - 1 / 2) * |t| ^ (c + σ - 1 / 2) *
          |t| ^ (a + 1 - σ - 1 / 2) * |t| ^ (b + 1 - σ - 1 / 2) * |t| ^ (c + 1 - σ - 1 / 2)) *
        (Real.exp (-Real.pi * |t| / 2) * Real.exp (-Real.pi * |t| / 2) *
          Real.exp (-Real.pi * |t| / 2) * Real.exp (-Real.pi * |t| / 2) *
          Real.exp (-Real.pi * |t| / 2) * Real.exp (-Real.pi * |t| / 2) *
          Real.exp (2 * Real.pi * |t|)) := by
    have hmul : ‖Complex.Gamma (↑(a + σ) + ↑t * Complex.I)‖ *
          ‖Complex.Gamma (↑(b + σ) + ↑t * Complex.I)‖ *
          ‖Complex.Gamma (↑(c + σ) + ↑t * Complex.I)‖ *
          ‖Complex.Gamma (↑(a + 1 - σ) + ↑(-t) * Complex.I)‖ *
          ‖Complex.Gamma (↑(b + 1 - σ) + ↑(-t) * Complex.I)‖ *
          ‖Complex.Gamma (↑(c + 1 - σ) + ↑(-t) * Complex.I)‖ *
          ‖Complex.sin (2 * ↑Real.pi * (↑σ + ↑t * Complex.I))‖ / Real.pi ≤
        (C₁ * |t| ^ (a + σ - 1 / 2) * Real.exp (-Real.pi * |t| / 2)) *
          (C₂ * |t| ^ (b + σ - 1 / 2) * Real.exp (-Real.pi * |t| / 2)) *
          (C₃ * |t| ^ (c + σ - 1 / 2) * Real.exp (-Real.pi * |t| / 2)) *
          (C₄ * |t| ^ (a + 1 - σ - 1 / 2) * Real.exp (-Real.pi * |t| / 2)) *
          (C₅ * |t| ^ (b + 1 - σ - 1 / 2) * Real.exp (-Real.pi * |t| / 2)) *
          (C₆ * |t| ^ (c + 1 - σ - 1 / 2) * Real.exp (-Real.pi * |t| / 2)) *
          Real.exp (2 * Real.pi * |t|) / Real.pi := by gcongr
    exact hmul.trans_eq (by ring)
  have hexp_eq :
      Real.exp (-Real.pi * |t| / 2) * Real.exp (-Real.pi * |t| / 2) *
        Real.exp (-Real.pi * |t| / 2) * Real.exp (-Real.pi * |t| / 2) *
        Real.exp (-Real.pi * |t| / 2) * Real.exp (-Real.pi * |t| / 2) *
        Real.exp (2 * Real.pi * |t|) = Real.exp (-Real.pi * |t|) := by
    simp_rw [← Real.exp_add]; congr 1; ring
  have hrpow_eq :
      |t| ^ (a + σ - 1 / 2) * |t| ^ (b + σ - 1 / 2) * |t| ^ (c + σ - 1 / 2) *
        |t| ^ (a + 1 - σ - 1 / 2) * |t| ^ (b + 1 - σ - 1 / 2) * |t| ^ (c + 1 - σ - 1 / 2) =
        |t| ^ (p - 2) := by
    simp_rw [← Real.rpow_add ht_pos]; congr 1; dsimp only [p]; ring
  have h1t2 : (1 + t ^ 2) * |t| ^ (p - 2) ≤ 2 * |t| ^ p := by
    have hsq : t ^ 2 = |t| ^ (2 : ℝ) := by rw [Real.rpow_two, sq_abs]
    have h1le : 1 ≤ |t| ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
    calc (1 + t ^ 2) * |t| ^ (p - 2)
        ≤ (|t| ^ (2 : ℝ) + |t| ^ (2 : ℝ)) * |t| ^ (p - 2) := by rw [hsq]; gcongr
      _ = 2 * (|t| ^ (2 : ℝ) * |t| ^ (p - 2)) := by ring
      _ = 2 * |t| ^ p := by rw [← Real.rpow_add ht_pos]; congr 2; ring
  have hden_pos : 0 < 1 + t ^ 2 := by positivity
  rw [le_div_iff₀ hden_pos]
  calc _ * (1 + t ^ 2)
      ≤ (C₁ * C₂ * C₃ * C₄ * C₅ * C₆ / Real.pi) * |t| ^ (p - 2) *
          Real.exp (-Real.pi * |t|) * (1 + t ^ 2) := by
        rw [← hexp_eq, ← hrpow_eq]; gcongr
    _ = (C₁ * C₂ * C₃ * C₄ * C₅ * C₆ / Real.pi) * ((1 + t ^ 2) * |t| ^ (p - 2)) *
          Real.exp (-Real.pi * |t|) := by ring
    _ ≤ (C₁ * C₂ * C₃ * C₄ * C₅ * C₆ / Real.pi) * (2 * |t| ^ p) *
          Real.exp (-Real.pi * |t|) := by gcongr
    _ = 2 * (C₁ * C₂ * C₃ * C₄ * C₅ * C₆ / Real.pi) *
          (|t| ^ p * Real.exp (-Real.pi * |t|)) := by ring
    _ ≤ 2 * (C₁ * C₂ * C₃ * C₄ * C₅ * C₆ / Real.pi) * D := by gcongr; exact hD_bound |t| ht

/-- On the imaginary axis, `(1 / (2π)) ∫_{-∞}^∞ K(iy) dy` equals
`contIntegral a b (c + 1) 1 - (a + c)(b + c) contIntegral a b c 1`. -/
theorem integral_barnesKernel_imag_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ)
    (hint : Integrable (fun y : ℝ ↦ barnesKernel a b c ((0 : ℝ) + (y : ℂ) * Complex.I))) :
    (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, barnesKernel a b c ((0 : ℝ) + (y : ℂ) * Complex.I) =
      contIntegral a b (c + 1) (fun _ ↦ 1) -
        ((a : ℂ) + c) * ((b : ℂ) + c) * contIntegral a b c (fun _ ↦ 1) := by
  have harg (y : ℝ) : ((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I = Complex.I * y := by
    simp [mul_comm]
  have hint' : Integrable (fun y : ℝ ↦ barnesKernel a b c (Complex.I * y)) := by
    simpa only [harg] using hint
  have hsplit : ∫ y : ℝ, barnesKernel a b c (Complex.I * y) =
      ∫ y in Set.Ioi (0 : ℝ),
        (barnesKernel a b c (Complex.I * y) + barnesKernel a b c (-(Complex.I * y))) := by
    have hneg_int : IntegrableOn (fun y : ℝ ↦ barnesKernel a b c (Complex.I * y)) (Set.Iic 0) :=
      hint'.integrableOn
    have hpos_int : IntegrableOn (fun y : ℝ ↦ barnesKernel a b c (Complex.I * y)) (Set.Ioi 0) :=
      hint'.integrableOn
    have hunion : ∫ y : ℝ, barnesKernel a b c (Complex.I * y) =
        (∫ y in Set.Iic (0 : ℝ), barnesKernel a b c (Complex.I * y)) +
          ∫ y in Set.Ioi (0 : ℝ), barnesKernel a b c (Complex.I * y) := by
      rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hneg_int hpos_int, Set.Iic_union_Ioi, MeasureTheory.setIntegral_univ]
    rw [hunion]
    have hIic : ∫ y in Set.Iic (0 : ℝ), barnesKernel a b c (Complex.I * y) =
        ∫ y in Set.Ioi (0 : ℝ), barnesKernel a b c (-(Complex.I * y)) := by
      have hpre : (fun y : ℝ ↦ -y) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by
        ext y; simp
      have h1 := MeasureTheory.MeasurePreserving.setIntegral_preimage_emb
        (Measure.measurePreserving_neg (volume : Measure ℝ))
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun y : ℝ ↦ barnesKernel a b c (Complex.I * y)) (Set.Iio (0 : ℝ))
      rw [hpre] at h1
      rw [MeasureTheory.integral_Iic_eq_integral_Iio, ← h1]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      simp [mul_neg]
    rw [hIic, add_comm]
    have hneg_pos : IntegrableOn (fun y : ℝ ↦ barnesKernel a b c (-(Complex.I * y))) (Set.Ioi 0) :=
      (hint'.comp_neg.integrableOn).congr_fun (fun y _ ↦ by simp [mul_neg]) measurableSet_Ioi
    exact (MeasureTheory.integral_add hpos_int hneg_pos).symm
  have hcongr : ∫ y in Set.Ioi (0 : ℝ),
      (barnesKernel a b c (Complex.I * y) + barnesKernel a b c (-(Complex.I * y))) =
      ∫ y in Set.Ioi (0 : ℝ),
        ((weight a b (c + 1) y : ℂ) - ((a : ℂ) + c) * ((b : ℂ) + c) * (weight a b c y : ℂ)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    rw [barnesKernel_imag_add_neg a b c hy.ne', weight_add_one_c a b c y]
    push_cast; ring
  have hw1 := integrableOn_weight_complex ha hb (c + 1)
  have hw0 := integrableOn_weight_complex ha hb c
  simp_rw [harg]
  rw [hsplit, hcongr, MeasureTheory.integral_sub hw1 (hw0.const_mul _),
    MeasureTheory.integral_const_mul]
  simp only [contIntegral_def, one_mul]
  ring

/-- On the symmetry line `Re z = 1/2`, the reflection-odd Barnes kernel has zero integral. -/
theorem integral_barnesKernel_half_eq_zero (a b c : ℝ) :
    ∫ t : ℝ, barnesKernel a b c (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = 0 := by
  have hodd (t : ℝ) :
      barnesKernel a b c (((1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) =
        -barnesKernel a b c (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    have h1 : (((1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) =
        1 - (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by push_cast; ring
    rw [h1, barnesKernel_one_sub]
  have hneg : ∫ t : ℝ, barnesKernel a b c (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      -(∫ t : ℝ, barnesKernel a b c (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
    calc ∫ t : ℝ, barnesKernel a b c (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
        = ∫ t : ℝ, barnesKernel a b c (((1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) :=
          (MeasureTheory.integral_neg_eq_self
            (fun t : ℝ ↦ barnesKernel a b c (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) _).symm
      _ = ∫ t : ℝ, -barnesKernel a b c (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
          MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hodd)
      _ = -(∫ t : ℝ, barnesKernel a b c (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
          MeasureTheory.integral_neg _
  have h2 : (2 : ℂ) *
      ∫ t : ℝ, barnesKernel a b c (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = 0 := by
    linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Generic vertical contour shift across `[0, 1/2]` for a function `K` with at most one simple
pole at `s₀ ∈ (0, 1/2)` (represented via `K z = (z - s₀)⁻¹ * F z` for a holomorphic `F` on
`0 ≤ Re z ≤ 1/2`) and quadratic vertical decay. If `∫ K(1/2 + it) dt = 0`, then
`(1 / (2π)) ∫ K(it) dt = -F s₀`. -/
theorem vertical_shift_zero_to_half {K F : ℂ → ℂ} {s₀ : ℂ}
    (hs₀_lo : 0 < s₀.re) (hs₀_hi : s₀.re < 1 / 2)
    (hF_diff : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 / 2 → DifferentiableAt ℂ F z)
    (hK_eq : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 / 2 → z ≠ s₀ → K z = (z - s₀)⁻¹ * F z)
    (hdecay : ∃ B T₀ : ℝ, 0 < B ∧ 1 ≤ T₀ ∧ ∀ σ t : ℝ, σ ∈ Set.Icc (0 : ℝ) (1 / 2) → T₀ ≤ |t| →
      ‖K ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B / (1 + t ^ 2))
    (hhalf : ∫ t : ℝ, K (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = 0) :
    Integrable (fun t : ℝ ↦ K (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ∧
      (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, K (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = -F s₀ := by
  obtain ⟨B, T₀, hB, hT₀, hbd⟩ := hdecay
  have hint_vert : ∀ σ ∈ Set.Icc (0 : ℝ) (1 / 2), σ ≠ s₀.re →
      Integrable (fun t : ℝ ↦ K ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    intro σ hσ hne
    have hcont : Continuous (fun t : ℝ ↦ K ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
      have heq : (fun t : ℝ ↦ K ((σ : ℂ) + (t : ℂ) * Complex.I)) =
          fun t : ℝ ↦ (((σ : ℂ) + (t : ℂ) * Complex.I) - s₀)⁻¹ *
            F ((σ : ℂ) + (t : ℂ) * Complex.I) := by
        ext t
        exact hK_eq _ (by simpa using hσ.1) (by simpa using hσ.2) fun h ↦
          hne (by simpa using congrArg Complex.re h)
      rw [heq]
      refine Continuous.mul ?_ ?_
      · exact ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
          continuous_const).inv₀ fun t h ↦ hne (by simpa [sub_eq_zero] using congrArg Complex.re h)
      · exact continuous_iff_continuousAt.mpr fun t ↦
          (hF_diff _ (by simpa using hσ.1) (by simpa using hσ.2)).continuousAt.comp
            (by fun_prop)
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := -T₀) (b := T₀)).exists_bound_of_continuousOn
      hcont.continuousOn
    have hdom : Integrable (fun t : ℝ ↦ max B (M₀ * (1 + T₀ ^ 2)) / (1 + t ^ 2)) :=
      (integrable_inv_one_add_sq.const_mul (max B (M₀ * (1 + T₀ ^ 2)))).congr
        (Filter.Eventually.of_forall fun t ↦ (div_eq_mul_inv _ _).symm)
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    have hden : 0 < 1 + t ^ 2 := by positivity
    by_cases ht : T₀ ≤ |t|
    · exact (hbd σ t hσ ht).trans (by gcongr; exact le_max_left _ _)
    · push Not at ht
      have hm := hM₀ t (abs_le.mp ht.le)
      have h1t : 1 + t ^ 2 ≤ 1 + T₀ ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
      rw [le_div_iff₀ hden]
      calc ‖K ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (1 + t ^ 2)
          ≤ M₀ * (1 + T₀ ^ 2) := by
            have hM0_nn : 0 ≤ M₀ := (norm_nonneg _).trans hm
            gcongr
        _ ≤ max B (M₀ * (1 + T₀ ^ 2)) := le_max_right _ _
  have hint0 := hint_vert 0 ⟨le_refl 0, by norm_num⟩ hs₀_lo.ne
  have hint_half := hint_vert (1 / 2) ⟨by norm_num, le_refl _⟩ hs₀_hi.ne'
  refine ⟨hint0, ?_⟩
  have hrect : ∀ R : ℝ, |s₀.im| + 1 ≤ R →
      (∫ σ in (0 : ℝ)..(1 / 2), K ((σ : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
        (∫ σ in (0 : ℝ)..(1 / 2), K ((σ : ℂ) + (R : ℂ) * Complex.I)) +
        Complex.I * (∫ t in (-R)..R, K (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t in (-R)..R, K (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I * F s₀ := by
    intro R hR
    have hc_lt : -R < s₀.im := by linarith [neg_abs_le s₀.im]
    have hd_gt : s₀.im < R := by linarith [le_abs_self s₀.im]
    have hC := Complex.integral_boundary_rect_sub_inv_smul (E := ℂ) (F := F)
      (a := 0) (b := 1 / 2) (c := -R) (d := R) hs₀_lo hs₀_hi hc_lt hd_gt
      fun z hz ↦ hF_diff z hz.1.1 hz.1.2
    simp only [smul_eq_mul] at hC
    have hcongr_h (y₀ : ℝ) (hy₀ : y₀ ≠ s₀.im) :
        ∫ σ in (0 : ℝ)..(1 / 2), ((σ : ℂ) + (y₀ : ℂ) * Complex.I - s₀)⁻¹ *
          F ((σ : ℂ) + (y₀ : ℂ) * Complex.I) =
        ∫ σ in (0 : ℝ)..(1 / 2), K ((σ : ℂ) + (y₀ : ℂ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hσ
      exact (hK_eq _ (by simpa using hσ.1) (by simpa using hσ.2) fun h ↦
        hy₀ (by simpa using congrArg Complex.im h)).symm
    have hcongr_v (σ₀ : ℝ) (hσ₀ : σ₀ ∈ Set.Icc (0 : ℝ) (1 / 2)) (hne : σ₀ ≠ s₀.re) :
        ∫ t in (-R)..R, ((σ₀ : ℂ) + (t : ℂ) * Complex.I - s₀)⁻¹ *
          F ((σ₀ : ℂ) + (t : ℂ) * Complex.I) =
        ∫ t in (-R)..R, K ((σ₀ : ℂ) + (t : ℂ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      exact (hK_eq _ (by simpa using hσ₀.1) (by simpa using hσ₀.2) fun h ↦
        hne (by simpa using congrArg Complex.re h)).symm
    rw [hcongr_h (-R) hc_lt.ne, hcongr_h R hd_gt.ne',
      hcongr_v (1 / 2) ⟨by norm_num, le_refl _⟩ hs₀_hi.ne',
      hcongr_v 0 ⟨le_refl 0, by norm_num⟩ hs₀_lo.ne] at hC
    exact hC
  have hhoriz (sgn : ℝ) (hsgn : |sgn| = 1) :
      Tendsto (fun R : ℝ ↦ ∫ σ in (0 : ℝ)..(1 / 2),
        K ((σ : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun R : ℝ ↦ B / (1 + R ^ 2) * (1 / 2))
        atTop (𝓝 0) by
      have h1 : Tendsto (fun R : ℝ ↦ 1 + R ^ 2) atTop atTop :=
        Filter.tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero)
      simpa using (tendsto_const_nhds.div_atTop h1).mul_const (1 / 2 : ℝ))
    filter_upwards [Filter.eventually_ge_atTop T₀] with R hR
    have hR0 : 0 ≤ R := by linarith
    have habs : |sgn * R| = R := by rw [abs_mul, hsgn, one_mul, abs_of_nonneg hR0]
    have hsqR : (sgn * R) ^ 2 = R ^ 2 := by
      calc (sgn * R) ^ 2 = |sgn * R| ^ 2 := (sq_abs _).symm
        _ = R ^ 2 := by rw [habs]
    have hbd_R : ∀ σ ∈ Set.uIoc (0 : ℝ) (1 / 2),
        ‖K ((σ : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)‖ ≤ B / (1 + R ^ 2) := by
      intro σ hσ
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hσ
      have h1 := hbd σ (sgn * R) ⟨hσ.1.le, hσ.2⟩ (by rw [habs]; exact hR)
      rwa [hsqR] at h1
    simpa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1 / 2) hbd_R
  have hbot : Tendsto (fun R : ℝ ↦ ∫ σ in (0 : ℝ)..(1 / 2),
      K ((σ : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
    simpa using hhoriz (-1) (by norm_num)
  have htop : Tendsto (fun R : ℝ ↦ ∫ σ in (0 : ℝ)..(1 / 2),
      K ((σ : ℂ) + (R : ℂ) * Complex.I)) atTop (𝓝 0) := by
    simpa using hhoriz 1 (by norm_num)
  have hV0 := MeasureTheory.intervalIntegral_tendsto_integral hint0
    tendsto_neg_atTop_atBot tendsto_id
  have hV1 := MeasureTheory.intervalIntegral_tendsto_integral hint_half
    tendsto_neg_atTop_atBot tendsto_id
  have hlim1 : Tendsto (fun R : ℝ ↦
      (∫ σ in (0 : ℝ)..(1 / 2), K ((σ : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
        (∫ σ in (0 : ℝ)..(1 / 2), K ((σ : ℂ) + (R : ℂ) * Complex.I)) +
        Complex.I * (∫ t in (-R)..R, K (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t in (-R)..R, K (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))
      atTop (𝓝 (0 - 0 + Complex.I * (∫ t : ℝ, K (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t : ℝ, K (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))) :=
    ((hbot.sub htop).add (hV1.const_mul Complex.I)).sub (hV0.const_mul Complex.I)
  have hlim2 : Tendsto (fun R : ℝ ↦
      (∫ σ in (0 : ℝ)..(1 / 2), K ((σ : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
        (∫ σ in (0 : ℝ)..(1 / 2), K ((σ : ℂ) + (R : ℂ) * Complex.I)) +
        Complex.I * (∫ t in (-R)..R, K (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t in (-R)..R, K (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))
      atTop (𝓝 (2 * (Real.pi : ℂ) * Complex.I * F s₀)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [Filter.eventually_ge_atTop (|s₀.im| + 1)] with R hR
      exact (hrect R hR).symm)
  have heq := tendsto_nhds_unique hlim1 hlim2
  rw [hhalf] at heq
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have heq' : Complex.I * (∫ t : ℝ, K (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      Complex.I * (-(2 * (Real.pi : ℂ) * F s₀)) := by
    have h1 : -(Complex.I * ∫ t : ℝ, K (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
        2 * (Real.pi : ℂ) * Complex.I * F s₀ := by simpa using heq
    linear_combination -h1
  have hint_eq : ∫ t : ℝ, K (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = -(2 * (Real.pi : ℂ) * F s₀) :=
    mul_left_cancel₀ hI heq'
  rw [hint_eq]
  field_simp [hpi]

/-- Holomorphic contour shift for `c > 0`:
`contIntegral a b (c + 1) 1 = (a + c)(b + c) contIntegral a b c 1`. -/
theorem contIntegral_one_add_one_of_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    contIntegral a b (c + 1) (fun _ ↦ 1) =
      ((a : ℂ) + c) * ((b : ℂ) + c) * contIntegral a b c (fun _ ↦ 1) := by
  let F : ℂ → ℂ := fun z ↦ (z - (1 / 4 : ℂ)) * barnesKernel a b c z
  have hGdiff (x : ℝ) (hx : 0 < x) {z : ℂ} (hz : 0 ≤ z.re) :
      DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma ((x : ℂ) + w)) z := by
    refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).comp z (by fun_prop)
    have hre := congrArg Complex.re hm
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hGdiff' (x : ℝ) (hx : 0 < x) {z : ℂ} (hz : z.re ≤ 1 / 2) :
      DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma ((x : ℂ) + 1 - w)) z := by
    refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).comp z (by fun_prop)
    have hre := congrArg Complex.re hm
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hKdiff : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 / 2 → DifferentiableAt ℂ (barnesKernel a b c) z := by
    intro z hz0 hz1
    unfold barnesKernel
    refine (((((((hGdiff a ha hz0).neg.mul (hGdiff b hb hz0)).mul (hGdiff c hc hz0)).mul
      (hGdiff' a ha hz1)).mul (hGdiff' b hb hz1)).mul (hGdiff' c hc hz1)).mul ?_).div_const _
    exact (Complex.differentiable_sin.comp (differentiable_const _ |>.mul differentiable_id)) z
  have hshift := vertical_shift_zero_to_half (K := barnesKernel a b c) (F := F) (s₀ := (1 / 4 : ℂ))
    (by norm_num) (by norm_num)
    (fun z hz0 hz1 ↦ (differentiableAt_id.sub_const _).mul (hKdiff z hz0 hz1))
    (fun z _ _ hne ↦ by
      dsimp only [F]
      rw [← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_mul])
    (barnesKernel_strip_decay a b c)
    (integral_barnesKernel_half_eq_zero a b c)
  have hF0 : F (1 / 4 : ℂ) = 0 := by simp [F]
  have himag := integral_barnesKernel_imag_eq ha hb c hshift.1
  rw [hshift.2, hF0, neg_zero] at himag
  exact sub_eq_zero.mp himag.symm

/-- Iterated recurrence for `c > 0` and `n : ℕ`:
`contIntegral a b (c + n) 1 / (Γ(a + c + n) Γ(b + c + n))` is independent of `n`. -/
theorem contIntegral_one_div_gamma_add_nat {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (n : ℕ) :
    contIntegral a b (c + n) (fun _ ↦ 1) /
        (Complex.Gamma (a + (c + n)) * Complex.Gamma (b + (c + n))) =
      contIntegral a b c (fun _ ↦ 1) / (Complex.Gamma (a + c) * Complex.Gamma (b + c)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hck : 0 < c + (k : ℝ) := by positivity
    have hstep := contIntegral_one_add_one_of_pos ha hb hck
    have hac : ((a : ℂ) + ((c + k : ℝ) : ℂ)) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hbc : ((b : ℂ) + ((c + k : ℝ) : ℂ)) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hGa : Complex.Gamma ((a : ℂ) + ((c + (k + 1 : ℕ) : ℝ) : ℂ)) =
        ((a : ℂ) + ((c + k : ℝ) : ℂ)) * Complex.Gamma ((a : ℂ) + ((c + k : ℝ) : ℂ)) := by
      rw [show (a : ℂ) + ((c + (k + 1 : ℕ) : ℝ) : ℂ) = ((a : ℂ) + ((c + k : ℝ) : ℂ)) + 1 by
        push_cast; ring, Complex.Gamma_add_one _ hac]
    have hGb : Complex.Gamma ((b : ℂ) + ((c + (k + 1 : ℕ) : ℝ) : ℂ)) =
        ((b : ℂ) + ((c + k : ℝ) : ℂ)) * Complex.Gamma ((b : ℂ) + ((c + k : ℝ) : ℂ)) := by
      rw [show (b : ℂ) + ((c + (k + 1 : ℕ) : ℝ) : ℂ) = ((b : ℂ) + ((c + k : ℝ) : ℂ)) + 1 by
        push_cast; ring, Complex.Gamma_add_one _ hbc]
    have hGa_ne : Complex.Gamma ((a : ℂ) + ((c + k : ℝ) : ℂ)) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hGb_ne : Complex.Gamma ((b : ℂ) + ((c + k : ℝ) : ℂ)) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hcn : c + ((k + 1 : ℕ) : ℝ) = (c + (k : ℝ)) + 1 := by push_cast; ring
    rw [show (a : ℂ) + ((c : ℂ) + ((k + 1 : ℕ) : ℂ)) = (a : ℂ) + ((c + (k + 1 : ℕ) : ℝ) : ℂ) by
        push_cast; ring,
      show (b : ℂ) + ((c : ℂ) + ((k + 1 : ℕ) : ℂ)) = (b : ℂ) + ((c + (k + 1 : ℕ) : ℝ) : ℂ) by
        push_cast; ring,
      hGa, hGb, hcn, hstep]
    rw [show ((a : ℂ) + ↑(c + ↑k)) * Complex.Gamma ((a : ℂ) + ↑(c + ↑k)) *
          (((b : ℂ) + ↑(c + ↑k)) * Complex.Gamma ((b : ℂ) + ↑(c + ↑k))) =
        ((a : ℂ) + ↑(c + ↑k)) * ((b : ℂ) + ↑(c + ↑k)) *
          (Complex.Gamma ((a : ℂ) + ↑(c + ↑k)) * Complex.Gamma ((b : ℂ) + ↑(c + ↑k))) by ring,
      mul_div_mul_left _ _ (mul_ne_zero hac hbc)]
    simpa [Complex.ofReal_add, Complex.ofReal_natCast] using ih

end ContinuousDualHahn
