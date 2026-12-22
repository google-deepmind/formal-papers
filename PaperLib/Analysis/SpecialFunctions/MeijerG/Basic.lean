/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaMellinKernel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Archimedean
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.ExponentialMellin
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Integrability
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.MellinShift
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.RealFactor
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Values

/-!
# Meijer G-Function and Mellin-Barnes Gamma-Logarithm Integrals

This module defines the Meijer $G$-function `SpecialFunctions.meijerG` via its Mellin--Barnes
vertical contour integral and establishes the Mellin--Barnes representation of the
Gamma--logarithm integral $\int_0^\infty x^{\kappa - 1} e^{-x} \ln(1 + c x)\,dx$ in terms of
$\mathrm{G}_{2,3}^{3,1}(c^{-1} \mid \begin{smallmatrix} 0, 1 \\ 0, 0, \kappa \end{smallmatrix})$.

## Main declarations

* `SpecialFunctions.meijerGIntegrand`, `SpecialFunctions.meijerG`: Mellin--Barnes integrand and
  vertical contour integral definition of $\mathrm{G}_{p,q}^{m,n}$.
* `SpecialFunctions.meijerG_zero_eq_exp_neg`: evaluation
  $\mathrm{G}_{0,1}^{1,0}(x \mid \begin{smallmatrix} - \\ 0 \end{smallmatrix}) = e^{-x}$ for
  $x > 0$ and $\sigma > 0$.
* `SpecialFunctions.integrable_meijerGIntegrand_3123`, `SpecialFunctions.meijerG_3123_im_eq_zero`:
  vertical-line Lebesgue integrability and real-valuedness for
  $\mathrm{G}_{2,3}^{3,1}(z \mid \begin{smallmatrix} 0, 1 \\ 0, 0, \kappa \end{smallmatrix})$ on
  $-1 < \sigma < 0$.
* `SpecialFunctions.integral_rpow_mul_exp_neg_mul_log_one_add_eq_meijerG`,
  `SpecialFunctions.ofReal_integral_rpow_mul_exp_neg_mul_log_one_add_eq_meijerG`: identity
  $\int_0^\infty x^{\kappa - 1} e^{-x} \ln(1 + c x)\,dx =
  \mathrm{G}_{2,3}^{3,1}(c^{-1} \mid \begin{smallmatrix} 0, 1 \\ 0, 0, \kappa \end{smallmatrix})$
  for $\kappa > 0$, $c > 0$, and $-1 < \sigma < 0$.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate

namespace SpecialFunctions

/-! ### Definition and elementary reductions -/

/-- The Mellin--Barnes integrand of the Meijer $G$-function
$\mathrm{G}_{p,q}^{m,n}(z \mid \begin{smallmatrix} a_1,\dots,a_p \\
b_1,\dots,b_q \end{smallmatrix})$
evaluated at $s \in \mathbb{C}$. -/
noncomputable def meijerGIntegrand (m n p q : ℕ) (a : Fin p → ℂ) (b : Fin q → ℂ)
    (z s : ℂ) : ℂ :=
  ((∏ j : Fin q, if j.val < m then Complex.Gamma (b j - s) else 1) *
    (∏ j : Fin p, if j.val < n then Complex.Gamma (1 - a j + s) else 1)) /
  ((∏ j : Fin q, if m ≤ j.val then Complex.Gamma (1 - b j + s) else 1) *
    (∏ j : Fin p, if n ≤ j.val then Complex.Gamma (a j - s) else 1)) * (z ^ s)

/-- Unfolding lemma for `SpecialFunctions.meijerGIntegrand`. -/
theorem meijerGIntegrand_def (m n p q : ℕ) (a : Fin p → ℂ) (b : Fin q → ℂ) (z s : ℂ) :
    meijerGIntegrand m n p q a b z s =
      ((∏ j : Fin q, if j.val < m then Complex.Gamma (b j - s) else 1) *
        (∏ j : Fin p, if j.val < n then Complex.Gamma (1 - a j + s) else 1)) /
      ((∏ j : Fin q, if m ≤ j.val then Complex.Gamma (1 - b j + s) else 1) *
        (∏ j : Fin p, if n ≤ j.val then Complex.Gamma (a j - s) else 1)) * (z ^ s) := by
  rfl

/-- The Meijer $G$-function
$\mathrm{G}_{p,q}^{m,n}(z \mid \begin{smallmatrix} a_1,\dots,a_p \\
b_1,\dots,b_q \end{smallmatrix})$
defined by the vertical Mellin--Barnes contour integral along $\mathrm{Re}(s) = \sigma$:
`((2 * π)⁻¹) * ∫ τ : ℝ, meijerGIntegrand m n p q a b z (σ + τ * I)`. -/
noncomputable def meijerG (m n p q : ℕ) (a : Fin p → ℂ) (b : Fin q → ℂ)
    (σ : ℝ) (z : ℂ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ τ : ℝ, meijerGIntegrand m n p q a b z ((σ : ℂ) + (τ : ℂ) * Complex.I)

/-- Unfolding lemma for `SpecialFunctions.meijerG`. -/
theorem meijerG_def (m n p q : ℕ) (a : Fin p → ℂ) (b : Fin q → ℂ) (σ : ℝ) (z : ℂ) :
    meijerG m n p q a b σ z =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ τ : ℝ, meijerGIntegrand m n p q a b z ((σ : ℂ) + (τ : ℂ) * Complex.I) := by
  rfl

/-- Explicit Gamma-ratio formula for the integrand of
$\mathrm{G}_{2,3}^{3,1}(z \mid \begin{smallmatrix} 0, 1 \\
0, 0, \kappa \end{smallmatrix})$. -/
theorem meijerGIntegrand_3123 (κ z s : ℂ) :
    meijerGIntegrand 3 1 2 3 ![0, 1] ![0, 0, κ] z s =
      Complex.Gamma (-s) * Complex.Gamma (-s) * Complex.Gamma (κ - s) *
        Complex.Gamma (1 + s) / Complex.Gamma (1 - s) * z ^ s := by
  simp [meijerGIntegrand_def, Fin.prod_univ_three, Fin.prod_univ_two]

/-- Base-case Mellin--Barnes evaluation:
$\mathrm{G}_{0,1}^{1,0}(x \mid \begin{smallmatrix} - \\ 0 \end{smallmatrix}) = e^{-x}$ for
all $x > 0$ along any contour $\mathrm{Re}(s) = -\sigma < 0$ ($\sigma > 0$). -/
theorem meijerG_zero_eq_exp_neg {σ x : ℝ} (hσ : 0 < σ) (hx : 0 < x) :
    meijerG 1 0 0 1 ![] ![0] (-σ) (x : ℂ) = Complex.exp (-(x : ℂ)) := by
  have hm := Complex.mellinInv_Gamma hσ hx
  have hm' :
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ τ : ℝ, Complex.Gamma ((σ : ℂ) + (τ : ℂ) * Complex.I) *
          ((x : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))) =
        Complex.exp (-(x : ℂ)) := by
    have h1 :
        mellinInv σ Complex.Gamma x =
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ τ : ℝ, Complex.Gamma ((σ : ℂ) + (τ : ℂ) * Complex.I) *
              ((x : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))) := by
      simp only [mellinInv, one_div, Complex.real_smul, Complex.ofReal_inv,
        Complex.ofReal_mul, Complex.ofReal_ofNat, smul_eq_mul]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun τ : ℝ ↦ ?_)
      ring
    rw [hm, Complex.ofReal_exp, Complex.ofReal_neg] at h1
    exact h1.symm
  rw [meijerG_def]
  have hflip := (MeasureTheory.integral_neg_eq_self (μ := volume)
    (fun τ : ℝ ↦
      meijerGIntegrand 1 0 0 1 ![] ![0] (x : ℂ) (((-σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I))).symm
  have heq :
      ∫ τ : ℝ, meijerGIntegrand 1 0 0 1 ![] ![0] (x : ℂ) (((-σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I) =
        ∫ τ : ℝ, Complex.Gamma ((σ : ℂ) + (τ : ℂ) * Complex.I) *
          ((x : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))) := by
    refine Eq.trans hflip (integral_congr_ae (ae_of_all _ fun τ ↦ ?_))
    simp only [meijerGIntegrand_def, Fin.prod_univ_one, Fin.prod_univ_zero,
      Fin.val_zero, zero_lt_one, ↓reduceIte, not_le_of_gt zero_lt_one,
      mul_one, div_one, Matrix.cons_val_zero, zero_sub]
    have h1 : -(((-σ : ℝ) : ℂ) + ((-τ : ℝ) : ℂ) * Complex.I) =
        (σ : ℂ) + (τ : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : (((-σ : ℝ) : ℂ) + ((-τ : ℝ) : ℂ) * Complex.I) =
        -((σ : ℂ) + (τ : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h1, h2]
  rw [heq, hm']

/-! ### Decay estimates and Mellin--Barnes Gamma-logarithm identity -/

private lemma meijerG_kernel_simp {s : ℂ} (hs : s.re < 0) :
    Complex.Gamma (-s) * Complex.Gamma (-s) * Complex.Gamma (1 + s) / Complex.Gamma (1 - s) =
      Complex.Gamma (-s) * Complex.Gamma (1 + s) / (-s) := by
  have hs0 : s ≠ 0 := by
    intro h0; simp [h0] at hs
  have h1 : Complex.Gamma (1 - s) = -s * Complex.Gamma (-s) := by
    have h := Complex.Gamma_add_one (-s) (neg_ne_zero.mpr hs0)
    simpa [sub_eq_add_neg, add_comm] using h
  have hne : Complex.Gamma (-s) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp [hs])
  rw [h1]
  field_simp [hne, hs0]

private lemma meijerG_kernel_mul_neg_self {s : ℂ} (hs : s.re < 0) :
    (Complex.Gamma (-s) * Complex.Gamma (-s) * Complex.Gamma (1 + s) / Complex.Gamma (1 - s)) *
      (-s) = Complex.Gamma (-s) * Complex.Gamma (1 + s) := by
  have hs0 : s ≠ 0 := by
    intro h0; simp [h0] at hs
  rw [meijerG_kernel_simp hs]
  exact div_mul_cancel₀ _ (neg_ne_zero.mpr hs0)

private lemma continuous_Gamma_of_re_pos {f : ℝ → ℂ} (hf : Continuous f)
    (hre : ∀ τ : ℝ, 0 < (f τ).re) :
    Continuous fun τ : ℝ ↦ Complex.Gamma (f τ) := by
  rw [continuous_iff_continuousAt]
  intro τ
  refine (Complex.differentiableAt_Gamma _ ?_).continuousAt.comp hf.continuousAt
  intro m hm
  have hpos := hre τ
  rw [hm] at hpos
  simp at hpos
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma norm_meijerGIntegrand_3123_le {κ σ z : ℝ}
    (hκ : 0 < κ) (hσ_gt : -1 < σ) (hσ_lt : σ < 0) (hz : 0 < z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ,
      ‖meijerGIntegrand 3 1 2 3 ![0, 1] ![0, 0, (κ : ℂ)] (z : ℂ)
        ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + τ ^ 2)⁻¹ := by
  have hpos : ∀ n : ℕ, κ - σ ≠ -(n : ℝ) := by
    intro n h; linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨C₁, hC₁⟩ := Complex.exists_norm_Gamma_le_mul_inv_one_add_sq_pow hpos 1
  set C := (Real.Gamma (-σ) * Real.Gamma (1 + σ) * max C₁ 0 / (-σ)) * (z ^ σ)
  have hG1_pos : 0 < Real.Gamma (-σ) := Real.Gamma_pos_of_pos (by linarith)
  have hG2_pos : 0 < Real.Gamma (1 + σ) := Real.Gamma_pos_of_pos (by linarith)
  have hsig_pos : 0 < -σ := by linarith
  have hC_nonneg : 0 ≤ C := by
    have hz_nn := Real.rpow_nonneg hz.le σ
    have hm_nn : 0 ≤ max C₁ 0 := le_max_right _ _
    exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hG1_pos.le hG2_pos.le) hm_nn) hsig_pos.le)
      hz_nn
  refine ⟨C, hC_nonneg, fun τ ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + (τ : ℂ) * Complex.I
  have hs_re : s.re < 0 := by simp [s, hσ_lt]
  have hkern :
      Complex.Gamma (-s) * Complex.Gamma (-s) * Complex.Gamma (κ - s) *
          Complex.Gamma (1 + s) / Complex.Gamma (1 - s) =
        (Complex.Gamma (-s) * Complex.Gamma (1 + s) / (-s)) * Complex.Gamma (κ - s) := by
    have h := meijerG_kernel_simp hs_re
    calc
      Complex.Gamma (-s) * Complex.Gamma (-s) * Complex.Gamma (κ - s) *
          Complex.Gamma (1 + s) / Complex.Gamma (1 - s)
        = (Complex.Gamma (-s) * Complex.Gamma (-s) * Complex.Gamma (1 + s) /
            Complex.Gamma (1 - s)) * Complex.Gamma (κ - s) := by ring
      _ = (Complex.Gamma (-s) * Complex.Gamma (1 + s) / (-s)) * Complex.Gamma (κ - s) := by rw [h]
  rw [meijerGIntegrand_3123, hkern]
  have hG1 : ‖Complex.Gamma (-s)‖ ≤ Real.Gamma (-σ) := by
    have h := Complex.norm_Gamma_le_Gamma_re (s := -s) (by simp [s, hσ_lt])
    simpa [s] using h
  have hG2 : ‖Complex.Gamma (1 + s)‖ ≤ Real.Gamma (1 + σ) := by
    have h := Complex.norm_Gamma_le_Gamma_re (s := 1 + s) (by simp [s]; linarith)
    simpa [s] using h
  have hG3 : ‖Complex.Gamma ((κ : ℂ) - s)‖ ≤ max C₁ 0 * (1 + τ ^ 2)⁻¹ := by
    have heq : (κ : ℂ) - s = ((κ - σ : ℝ) : ℂ) + ((-τ : ℝ) : ℂ) * Complex.I := by
      simp only [s]; push_cast; ring
    rw [heq]
    have h := hC₁ (-τ)
    simp only [pow_one, neg_sq] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hs_norm : -σ ≤ ‖-s‖ := by
    have h := Complex.abs_re_le_norm (-s)
    have hre : (-s).re = -σ := by simp [s]
    rw [hre, abs_of_pos hsig_pos] at h
    exact h
  have hcpow : ‖(z : ℂ) ^ s‖ = z ^ σ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hz]
    simp [s]
  have h1 :
      ‖Complex.Gamma (-s) * Complex.Gamma (1 + s) / (-s) *
          Complex.Gamma ((κ : ℂ) - s) * (z : ℂ) ^ s‖ =
        (‖Complex.Gamma (-s)‖ * ‖Complex.Gamma (1 + s)‖ / ‖-s‖) *
          ‖Complex.Gamma ((κ : ℂ) - s)‖ * ‖(z : ℂ) ^ s‖ := by
    simp only [norm_mul, norm_div]
  rw [h1, hcpow]
  have hnum :
      ‖Complex.Gamma (-s)‖ * ‖Complex.Gamma (1 + s)‖ / ‖-s‖ ≤
        Real.Gamma (-σ) * Real.Gamma (1 + σ) / (-σ) :=
    div_le_div₀ (by positivity)
      (mul_le_mul hG1 hG2 (norm_nonneg _) hG1_pos.le)
      hsig_pos hs_norm
  have hnum_nn : 0 ≤ Real.Gamma (-σ) * Real.Gamma (1 + σ) / (-σ) :=
    div_nonneg (mul_nonneg hG1_pos.le hG2_pos.le) hsig_pos.le
  calc
    (‖Complex.Gamma (-s)‖ * ‖Complex.Gamma (1 + s)‖ / ‖-s‖) *
        ‖Complex.Gamma ((κ : ℂ) - s)‖ * z ^ σ
      ≤ (Real.Gamma (-σ) * Real.Gamma (1 + σ) / (-σ)) *
          (max C₁ 0 * (1 + τ ^ 2)⁻¹) * z ^ σ := by
        gcongr
    _ = C * (1 + τ ^ 2)⁻¹ := by
        simp only [C]; ring

/-- Vertical-line Lebesgue integrability of the Meijer $G$-function integrand for
$\mathrm{G}_{2,3}^{3,1}(z \mid \begin{smallmatrix} 0, 1 \\ 0, 0, \kappa \end{smallmatrix})$ on
any vertical line $-1 < \sigma < 0$. -/
theorem integrable_meijerGIntegrand_3123 {κ σ z : ℝ}
    (hκ : 0 < κ) (hσ_gt : -1 < σ) (hσ_lt : σ < 0) (hz : 0 < z) :
    Integrable (fun τ : ℝ ↦
      meijerGIntegrand 3 1 2 3 ![0, 1] ![0, 0, (κ : ℂ)] (z : ℂ)
        ((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
  obtain ⟨C, _, hC⟩ := norm_meijerGIntegrand_3123_le hκ hσ_gt hσ_lt hz
  have hcont : Continuous (fun τ : ℝ ↦
      meijerGIntegrand 3 1 2 3 ![0, 1] ![0, 0, (κ : ℂ)] (z : ℂ)
        ((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
    have h_eq : (fun τ : ℝ ↦
        meijerGIntegrand 3 1 2 3 ![0, 1] ![0, 0, (κ : ℂ)] (z : ℂ)
          ((σ : ℂ) + (τ : ℂ) * Complex.I)) =
        fun τ : ℝ ↦
          Complex.Gamma (-((σ : ℂ) + (τ : ℂ) * Complex.I)) *
            Complex.Gamma (1 + ((σ : ℂ) + (τ : ℂ) * Complex.I)) /
            (-((σ : ℂ) + (τ : ℂ) * Complex.I)) *
            Complex.Gamma ((κ : ℂ) - ((σ : ℂ) + (τ : ℂ) * Complex.I)) *
            (z : ℂ) ^ ((σ : ℂ) + (τ : ℂ) * Complex.I) := by
      ext τ
      rw [meijerGIntegrand_3123]
      have h := meijerG_kernel_simp (s := (σ : ℂ) + (τ : ℂ) * Complex.I) (by simp [hσ_lt])
      calc
        Complex.Gamma (-((σ : ℂ) + (τ : ℂ) * Complex.I)) *
            Complex.Gamma (-((σ : ℂ) + (τ : ℂ) * Complex.I)) *
            Complex.Gamma ((κ : ℂ) - ((σ : ℂ) + (τ : ℂ) * Complex.I)) *
            Complex.Gamma (1 + ((σ : ℂ) + (τ : ℂ) * Complex.I)) /
            Complex.Gamma (1 - ((σ : ℂ) + (τ : ℂ) * Complex.I)) *
            (z : ℂ) ^ ((σ : ℂ) + (τ : ℂ) * Complex.I)
          = (Complex.Gamma (-((σ : ℂ) + (τ : ℂ) * Complex.I)) *
              Complex.Gamma (-((σ : ℂ) + (τ : ℂ) * Complex.I)) *
              Complex.Gamma (1 + ((σ : ℂ) + (τ : ℂ) * Complex.I)) /
              Complex.Gamma (1 - ((σ : ℂ) + (τ : ℂ) * Complex.I))) *
              Complex.Gamma ((κ : ℂ) - ((σ : ℂ) + (τ : ℂ) * Complex.I)) *
              (z : ℂ) ^ ((σ : ℂ) + (τ : ℂ) * Complex.I) := by ring
        _ = _ := by rw [h]
    rw [h_eq]
    have hG1 := continuous_Gamma_of_re_pos (f := fun τ ↦ -((σ : ℂ) + (τ : ℂ) * Complex.I))
      (by fun_prop) (fun τ ↦ by simp [hσ_lt])
    have hG2 := continuous_Gamma_of_re_pos (f := fun τ ↦ 1 + ((σ : ℂ) + (τ : ℂ) * Complex.I))
      (by fun_prop) (fun τ ↦ by simp; linarith)
    have hG3 := continuous_Gamma_of_re_pos
      (f := fun τ ↦ (κ : ℂ) - ((σ : ℂ) + (τ : ℂ) * Complex.I))
      (by fun_prop) (fun τ ↦ by simp; linarith)
    have hne : ∀ τ : ℝ, -((σ : ℂ) + (τ : ℂ) * Complex.I) ≠ 0 := by
      intro τ h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
    have hpow : Continuous fun τ : ℝ ↦ (z : ℂ) ^ ((σ : ℂ) + (τ : ℂ) * Complex.I) := by
      have hp : (fun τ : ℝ ↦ (z : ℂ) ^ ((σ : ℂ) + (τ : ℂ) * Complex.I)) =
          fun τ : ℝ ↦ Complex.exp (((σ : ℂ) + (τ : ℂ) * Complex.I) * (Real.log z : ℂ)) := by
        ext τ
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hz.ne'),
          Complex.ofReal_log hz.le, mul_comm]
      rw [hp]; fun_prop
    exact (((hG1.mul hG2).div (by fun_prop) hne).mul hG3).mul hpow
  exact (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
    (ae_of_all _ hC)

/-- Conjugation symmetry shows that
$\mathrm{G}_{2,3}^{3,1}(z \mid \begin{smallmatrix} 0, 1 \\ 0, 0, \kappa \end{smallmatrix})$
has zero imaginary part for real $z > 0$ and $\kappa \in \mathbb{R}$. -/
theorem meijerG_3123_im_eq_zero (κ σ : ℝ) {z : ℝ} (hz : 0 < z) :
    (meijerG 3 1 2 3 ![0, 1] ![0, 0, (κ : ℂ)] σ (z : ℂ)).im = 0 := by
  rw [← Complex.conj_eq_iff_im, meijerG_def, map_mul, map_inv₀, Complex.conj_ofReal,
    ← integral_conj]
  congr 1
  have hflip := MeasureTheory.integral_neg_eq_self (μ := volume)
    (fun τ : ℝ ↦
      meijerGIntegrand 3 1 2 3 ![0, 1] ![0, 0, (κ : ℂ)] (z : ℂ)
        ((σ : ℂ) + (τ : ℂ) * Complex.I))
  have hconj :
      ∫ τ : ℝ, starRingEnd ℂ (meijerGIntegrand 3 1 2 3 ![0, 1] ![0, 0, (κ : ℂ)] (z : ℂ)
        ((σ : ℂ) + (τ : ℂ) * Complex.I)) =
      ∫ τ : ℝ, meijerGIntegrand 3 1 2 3 ![0, 1] ![0, 0, (κ : ℂ)] (z : ℂ)
        ((σ : ℂ) + ((-τ : ℝ) : ℂ) * Complex.I) := by
    refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
    set s : ℂ := (σ : ℂ) + (τ : ℂ) * Complex.I
    have hs_conj : starRingEnd ℂ s = (σ : ℂ) + ((-τ : ℝ) : ℂ) * Complex.I := by
      simp only [s, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
      ring
    change starRingEnd ℂ (meijerGIntegrand 3 1 2 3 ![0, 1] ![0, 0, (κ : ℂ)] (z : ℂ) s) =
      meijerGIntegrand 3 1 2 3 ![0, 1] ![0, 0, (κ : ℂ)] (z : ℂ)
        ((σ : ℂ) + ((-τ : ℝ) : ℂ) * Complex.I)
    rw [meijerGIntegrand_3123, meijerGIntegrand_3123]
    simp only [map_mul, map_div₀]
    have hG1 : starRingEnd ℂ (Complex.Gamma (-s)) =
        Complex.Gamma (-((σ : ℂ) + ((-τ : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.Gamma_conj, map_neg, hs_conj]
    have hG2 : starRingEnd ℂ (Complex.Gamma ((κ : ℂ) - s)) =
        Complex.Gamma ((κ : ℂ) - ((σ : ℂ) + ((-τ : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.Gamma_conj, map_sub, Complex.conj_ofReal, hs_conj]
    have hG3 : starRingEnd ℂ (Complex.Gamma (1 + s)) =
        Complex.Gamma (1 + ((σ : ℂ) + ((-τ : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.Gamma_conj, map_add, map_one, hs_conj]
    have hG4 : starRingEnd ℂ (Complex.Gamma (1 - s)) =
        Complex.Gamma (1 - ((σ : ℂ) + ((-τ : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.Gamma_conj, map_sub, map_one, hs_conj]
    have hcpow : starRingEnd ℂ ((z : ℂ) ^ s) =
        (z : ℂ) ^ ((σ : ℂ) + ((-τ : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hz.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hz.ne'),
        ← Complex.exp_conj, map_mul, hs_conj]
      have hlog : starRingEnd ℂ (Complex.log (z : ℂ)) = Complex.log (z : ℂ) := by
        rw [← Complex.ofReal_log hz.le, Complex.conj_ofReal]
      rw [hlog]
    rw [hG1, hG2, hG3, hG4, hcpow]
  exact hconj.trans hflip

private lemma hasDerivAt_ofReal_cpow {w : ℝ} (hw : 0 < w) (z : ℂ) :
    HasDerivAt (fun v : ℝ ↦ (v : ℂ) ^ z) (z * (w : ℂ) ^ (z - 1)) w := by
  have hc : HasDerivAt (fun u : ℂ ↦ u ^ z) (z * (w : ℂ) ^ (z - 1) * 1) (w : ℂ) :=
    HasDerivAt.cpow_const (hasDerivAt_id (w : ℂ)) (Or.inl (by simp [hw]))
  rw [mul_one] at hc
  simpa using hc.comp_ofReal

private lemma rpow_le_max_endpoints {a b w p : ℝ} (ha : 0 < a) (hw1 : a ≤ w) (hw2 : w ≤ b) :
    w ^ p ≤ max (a ^ p) (b ^ p) := by
  have hw0 : 0 ≤ w := ha.le.trans hw1
  rcases le_total 0 p with hp | hp
  · exact le_trans (Real.rpow_le_rpow hw0 hw2 hp) (le_max_right _ _)
  · exact le_trans (Real.rpow_le_rpow_of_nonpos ha hw1 hp) (le_max_left _ _)

private lemma integral_gamma_pair_cpow {σ u : ℝ} (hσ_gt : -1 < σ) (hσ_lt : σ < 0) (hu : 0 < u) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ τ : ℝ, Complex.Gamma (-((σ : ℂ) + (τ : ℂ) * Complex.I)) *
        Complex.Gamma (1 + ((σ : ℂ) + (τ : ℂ) * Complex.I)) *
        ((u : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I) - 1)) =
      ((1 / (1 + u) : ℝ) : ℂ) := by
  have hrat := ExplicitPrimeAbundancy.integral_ratKernel_exp
    (A := 1) (σ₀ := -σ) zero_lt_one (by linarith) (by linarith) (Real.log u)
  have hweight : ExplicitPrimeAbundancy.ratWeight0 1 (Real.log u) = u / (1 + u) := by
    rw [ExplicitPrimeAbundancy.ratWeight0_eq]
    have hlog : Real.exp (-(1 : ℝ) * Real.log u) = u⁻¹ := by
      rw [neg_mul, one_mul, Real.exp_neg, Real.exp_log hu]
    rw [hlog]
    field_simp [hu.ne']
    ring
  rw [hweight] at hrat
  have hmul := congrArg (fun z : ℂ ↦ ((u⁻¹ : ℝ) : ℂ) * z) hrat
  have hrhs : ((u⁻¹ : ℝ) : ℂ) * ((u / (1 + u) : ℝ) : ℂ) = ((1 / (1 + u) : ℝ) : ℂ) := by
    push_cast; field_simp [hu.ne']
  rw [hrhs] at hmul
  refine Eq.trans ?_ hmul
  have hlhs :
      ((u⁻¹ : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ v : ℝ, Complex.exp ((Real.log u : ℂ) * (((-σ : ℝ) : ℂ) + (v : ℂ) * Complex.I)) *
            ExplicitPrimeAbundancy.ratKernel 1 (((-σ : ℝ) : ℂ) + (v : ℂ) * Complex.I)) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ v : ℝ, ((u⁻¹ : ℝ) : ℂ) *
            Complex.exp ((Real.log u : ℂ) * (((-σ : ℝ) : ℂ) + (v : ℂ) * Complex.I)) *
            ExplicitPrimeAbundancy.ratKernel 1 (((-σ : ℝ) : ℂ) + (v : ℂ) * Complex.I) := by
    rw [mul_left_comm]
    congr 1
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    ring
  rw [hlhs]
  congr 1
  have hflip := (MeasureTheory.integral_neg_eq_self (μ := volume)
    (fun τ : ℝ ↦
      Complex.Gamma (-((σ : ℂ) + (τ : ℂ) * Complex.I)) *
        Complex.Gamma (1 + ((σ : ℂ) + (τ : ℂ) * Complex.I)) *
        ((u : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I) - 1)))).symm
  refine Eq.trans hflip (integral_congr_ae (ae_of_all _ fun τ ↦ ?_))
  dsimp only
  set w : ℂ := ((-σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I
  have hs : -((σ : ℂ) + ((-τ : ℝ) : ℂ) * Complex.I) = w := by
    simp only [w]; push_cast; ring
  have hs1 : 1 + ((σ : ℂ) + ((-τ : ℝ) : ℂ) * Complex.I) = 1 - w := by
    rw [← hs]; ring
  rw [hs, hs1, Complex.Gamma_mul_Gamma_one_sub w, ExplicitPrimeAbundancy.ratKernel_eq]
  have hexp :
      (u : ℂ) ^ (w - 1) = ((u⁻¹ : ℝ) : ℂ) * Complex.exp ((Real.log u : ℂ) * w) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu.ne'),
      Complex.cpow_neg_one, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
      ← Complex.ofReal_log hu.le, Complex.ofReal_inv]
    ring
  rw [hexp]
  simp only [div_one]
  ring

private lemma integral_meijerG_log_kernel {σ u : ℝ} (hσ_gt : -1 < σ) (hσ_lt : σ < 0) (hu : 0 < u) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ τ : ℝ,
        (Complex.Gamma (-((σ : ℂ) + (τ : ℂ) * Complex.I)) *
          Complex.Gamma (-((σ : ℂ) + (τ : ℂ) * Complex.I)) *
          Complex.Gamma (1 + ((σ : ℂ) + (τ : ℂ) * Complex.I)) /
          Complex.Gamma (1 - ((σ : ℂ) + (τ : ℂ) * Complex.I))) *
        ((u : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))) =
      ((Real.log (1 + u) : ℝ) : ℂ) := by
  let K : ℝ → ℂ := fun τ ↦
    Complex.Gamma (-((σ : ℂ) + (τ : ℂ) * Complex.I)) *
      Complex.Gamma (-((σ : ℂ) + (τ : ℂ) * Complex.I)) *
      Complex.Gamma (1 + ((σ : ℂ) + (τ : ℂ) * Complex.I)) /
      Complex.Gamma (1 - ((σ : ℂ) + (τ : ℂ) * Complex.I))
  let F : ℝ → ℂ := fun v ↦
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ τ : ℝ, K τ * ((v : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I)))
  have hK_eq : ∀ τ : ℝ,
      K τ = Complex.Gamma (-((σ : ℂ) + (τ : ℂ) * Complex.I)) *
        Complex.Gamma (1 + ((σ : ℂ) + (τ : ℂ) * Complex.I)) /
        (-((σ : ℂ) + (τ : ℂ) * Complex.I)) := fun τ ↦
    meijerG_kernel_simp (by simp [hσ_lt])
  have hsin_pos : 0 < Real.sin (Real.pi * (-σ)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith))
      (by nlinarith [Real.pi_pos])
  set C₁ : ℝ := Real.pi * (Real.exp 1 / Real.sin (Real.pi * (-σ)) + 3)
  have hC₁_nonneg : 0 ≤ C₁ :=
    mul_nonneg Real.pi_pos.le
      (add_nonneg (div_nonneg (Real.exp_pos 1).le hsin_pos.le)
        (by norm_num))
  have hrat_bound : ∀ τ : ℝ,
      ‖Complex.Gamma (-((σ : ℂ) + (τ : ℂ) * Complex.I)) *
        Complex.Gamma (1 + ((σ : ℂ) + (τ : ℂ) * Complex.I))‖ ≤
        C₁ * Real.exp (-Real.pi * |τ|) := by
    intro τ
    set w : ℂ := ((-σ : ℝ) : ℂ) + ((-τ : ℝ) : ℂ) * Complex.I
    have hs : -((σ : ℂ) + (τ : ℂ) * Complex.I) = w := by simp only [w]; push_cast; ring
    have hs1 : 1 + ((σ : ℂ) + (τ : ℂ) * Complex.I) = 1 - w := by rw [← hs]; ring
    rw [hs, hs1, Complex.Gamma_mul_Gamma_one_sub w]
    have h := ExplicitPrimeAbundancy.norm_ratKernel_le_decay
      (A := 1) (σ := -σ) zero_lt_one (by linarith) (by linarith) (-τ)
    rw [ExplicitPrimeAbundancy.ratKernel_eq] at h
    have heq1 : (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w) =
        ((Real.pi / 1 : ℝ) : ℂ) / Complex.sin (((Real.pi / 1 : ℝ) : ℂ) * w) := by
      simp
    have heq2 : C₁ * Real.exp (-Real.pi * |τ|) =
        (Real.pi / 1) * (Real.exp 1 / Real.sin (Real.pi * (-σ) / 1) + 3) *
          Real.exp (-(Real.pi / 1) * |-τ|) := by
      simp [C₁, abs_neg]
    rw [heq1, heq2]
    exact h
  have hK_bound : ∀ τ : ℝ, ‖K τ‖ ≤ (C₁ / (-σ)) * Real.exp (-Real.pi * |τ|) := by
    intro τ
    rw [hK_eq, norm_div]
    have hs_norm : -σ ≤ ‖-((σ : ℂ) + (τ : ℂ) * Complex.I)‖ := by
      have h := Complex.abs_re_le_norm (-((σ : ℂ) + (τ : ℂ) * Complex.I))
      have hre : (-((σ : ℂ) + (τ : ℂ) * Complex.I)).re = -σ := by simp
      simpa [hre, abs_of_pos (by linarith : 0 < -σ)] using h
    calc
      ‖Complex.Gamma _ * Complex.Gamma _‖ / ‖-_‖
        ≤ (C₁ * Real.exp (-Real.pi * |τ|)) / (-σ) :=
          div_le_div₀ (by positivity) (hrat_bound τ) (by linarith) hs_norm
      _ = (C₁ / (-σ)) * Real.exp (-Real.pi * |τ|) := by ring
  have hK_cont : Continuous K := by
    have heq : K = fun τ : ℝ ↦
        Complex.Gamma (-((σ : ℂ) + (τ : ℂ) * Complex.I)) *
          Complex.Gamma (1 + ((σ : ℂ) + (τ : ℂ) * Complex.I)) /
          (-((σ : ℂ) + (τ : ℂ) * Complex.I)) := funext hK_eq
    rw [heq]
    have hG1 := continuous_Gamma_of_re_pos (f := fun τ ↦ -((σ : ℂ) + (τ : ℂ) * Complex.I))
      (by fun_prop) (fun τ ↦ by simp [hσ_lt])
    have hG2 := continuous_Gamma_of_re_pos (f := fun τ ↦ 1 + ((σ : ℂ) + (τ : ℂ) * Complex.I))
      (by fun_prop) (fun τ ↦ by simp; linarith)
    have hne : ∀ τ : ℝ, -((σ : ℂ) + (τ : ℂ) * Complex.I) ≠ 0 := by
      intro τ h; have hre := congrArg Complex.re h; simp at hre; linarith
    exact (hG1.mul hG2).div (by fun_prop) hne
  have hG_int : ∀ w : ℝ, 0 < w →
      Integrable (fun τ : ℝ ↦ K τ * ((w : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I)))) := by
    intro w hw
    have hcont : Continuous (fun τ : ℝ ↦ K τ * ((w : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I)))) := by
      refine hK_cont.mul ?_
      have hp : (fun τ : ℝ ↦ (w : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))) =
          fun τ : ℝ ↦ Complex.exp ((-((σ : ℂ) + (τ : ℂ) * Complex.I)) * (Real.log w : ℂ)) := by
        ext τ
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hw.ne'),
          Complex.ofReal_log hw.le, mul_comm]
      rw [hp]; fun_prop
    refine (ExplicitPrimeAbundancy.integrable_exp_neg_mul_abs Real.pi_pos |>.const_mul
      ((C₁ / (-σ)) * (w ^ (-σ)))).mono' hcont.aestronglyMeasurable (ae_of_all _ fun τ ↦ ?_)
    simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hw]
    have hre : (-((σ : ℂ) + (τ : ℂ) * Complex.I)).re = -σ := by simp
    rw [hre]
    calc
      ‖K τ‖ * w ^ (-σ) ≤ ((C₁ / (-σ)) * Real.exp (-Real.pi * |τ|)) * w ^ (-σ) :=
        mul_le_mul_of_nonneg_right (hK_bound τ) (Real.rpow_nonneg hw.le _)
      _ = ((C₁ / (-σ)) * w ^ (-σ)) * Real.exp (-Real.pi * |τ|) := by ring
  have hF_deriv : ∀ v ∈ Set.Ioi (0 : ℝ), HasDerivAt F ((1 / (1 + v) : ℝ) : ℂ) v := by
    intro v hv
    simp only [Set.mem_Ioi] at hv
    let G : ℝ → ℝ → ℂ := fun w τ ↦ K τ * ((w : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I)))
    let G' : ℝ → ℝ → ℂ := fun w τ ↦
      Complex.Gamma (-((σ : ℂ) + (τ : ℂ) * Complex.I)) *
        Complex.Gamma (1 + ((σ : ℂ) + (τ : ℂ) * Complex.I)) *
        ((w : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I) - 1))
    set M := max ((v / 2) ^ (-σ - 1)) ((2 * v) ^ (-σ - 1))
    let B : ℝ → ℝ := fun τ ↦ (C₁ * M) * Real.exp (-Real.pi * |τ|)
    have hB_int : Integrable B :=
      (ExplicitPrimeAbundancy.integrable_exp_neg_mul_abs Real.pi_pos).const_mul (C₁ * M)
    have hG'_meas : AEStronglyMeasurable (G' v) volume := by
      have hG'_eq : G' v = fun τ : ℝ ↦
          G v τ * (-((σ : ℂ) + (τ : ℂ) * Complex.I) * (v : ℂ)⁻¹) := by
        ext τ
        simp only [G', G]
        have hkm :
            K τ * (-((σ : ℂ) + (τ : ℂ) * Complex.I)) =
              Complex.Gamma (-((σ : ℂ) + (τ : ℂ) * Complex.I)) *
                Complex.Gamma (1 + ((σ : ℂ) + (τ : ℂ) * Complex.I)) :=
          meijerG_kernel_mul_neg_self (by simp [hσ_lt])
        have hpow :
            (v : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I) - 1) =
              (v : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I)) * (v : ℂ)⁻¹ := by
          rw [sub_eq_add_neg, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hv.ne'),
            Complex.cpow_neg_one]
        rw [hpow, ← hkm]
        ring
      rw [hG'_eq]
      exact (hG_int v hv).aestronglyMeasurable.mul (by fun_prop)
    have hIoo : Set.Ioo (v / 2) (2 * v) ∈ 𝓝 v := Ioo_mem_nhds (by linarith) (by linarith)
    have hderiv_int :
        HasDerivAt (fun w : ℝ ↦ ∫ τ : ℝ, G w τ) (∫ τ : ℝ, G' v τ) v := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.Ioo (v / 2) (2 * v))
        (F := G) (F' := G') (bound := B)
        hIoo
        (eventually_of_mem hIoo fun w hw ↦ (hG_int w (by linarith [hw.1])).aestronglyMeasurable)
        (hG_int v hv)
        hG'_meas
        (ae_of_all _ fun τ w hw ↦ ?_)
        hB_int
        (ae_of_all _ fun τ w hw ↦ ?_)).2
      · have hw_pos : 0 < w := by linarith [hw.1]
        simp only [G', norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hw_pos]
        have hre : (-((σ : ℂ) + (τ : ℂ) * Complex.I) - 1).re = -σ - 1 := by simp
        rw [hre]
        have hwM : w ^ (-σ - 1) ≤ M :=
          rpow_le_max_endpoints (by linarith) hw.1.le hw.2.le
        have hmul_bd :
            ‖Complex.Gamma (-((σ : ℂ) + (τ : ℂ) * Complex.I)) *
                Complex.Gamma (1 + ((σ : ℂ) + (τ : ℂ) * Complex.I))‖ * w ^ (-σ - 1) ≤
              (C₁ * Real.exp (-Real.pi * |τ|)) * M :=
          mul_le_mul (hrat_bound τ) hwM (Real.rpow_nonneg hw_pos.le _)
            (mul_nonneg hC₁_nonneg (Real.exp_pos _).le)
        calc
          ‖Complex.Gamma (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖ *
              ‖Complex.Gamma (1 + ((σ : ℂ) + (τ : ℂ) * Complex.I))‖ * w ^ (-σ - 1)
            = ‖Complex.Gamma (-((σ : ℂ) + (τ : ℂ) * Complex.I)) *
                Complex.Gamma (1 + ((σ : ℂ) + (τ : ℂ) * Complex.I))‖ * w ^ (-σ - 1) := by
              rw [norm_mul]
          _ ≤ (C₁ * Real.exp (-Real.pi * |τ|)) * M := hmul_bd
          _ = B τ := by simp only [B]; ring
      · have hw_pos : 0 < w := by linarith [hw.1]
        have hd :=
          (hasDerivAt_ofReal_cpow hw_pos
            (-((σ : ℂ) + (τ : ℂ) * Complex.I))).const_mul (K τ)
        have heq :
            K τ * (-((σ : ℂ) + (τ : ℂ) * Complex.I) *
              (w : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I) - 1)) = G' w τ := by
          simp only [G', K]
          rw [← mul_assoc, meijerG_kernel_mul_neg_self (by simp [hσ_lt])]
        rwa [heq] at hd
    have hmul := hderiv_int.const_mul (((2 * Real.pi : ℝ) : ℂ)⁻¹)
    rwa [integral_gamma_pair_cpow hσ_gt hσ_lt hv] at hmul
  let H : ℝ → ℂ := fun v ↦ F v - ((Real.log (1 + v) : ℝ) : ℂ)
  have hH_deriv : ∀ v ∈ Set.Ioi (0 : ℝ), HasDerivAt H 0 v := by
    intro v hv
    simp only [Set.mem_Ioi] at hv
    have hlog_real : HasDerivAt (fun w : ℝ ↦ Real.log (1 + w)) (1 / (1 + v)) v := by
      have h1 := ((hasDerivAt_id v).const_add (1 : ℝ)).log (by simp; linarith)
      simpa [one_div] using h1
    have hlog_c : HasDerivAt (fun w : ℝ ↦ ((Real.log (1 + w) : ℝ) : ℂ))
        ((1 / (1 + v) : ℝ) : ℂ) v :=
      hlog_real.ofReal_comp
    have hsub := (hF_deriv v hv).sub hlog_c
    convert hsub using 1
    simp
  have hH_diff : DifferentiableOn ℝ H (Set.Ioi (0 : ℝ)) := fun v hv ↦
    (hH_deriv v hv).differentiableAt.differentiableWithinAt
  have hH_deriv0 : (Set.Ioi (0 : ℝ)).EqOn (deriv H) 0 := fun v hv ↦
    (hH_deriv v hv).deriv
  have hH_const : ∀ v ∈ Set.Ioi (0 : ℝ), H v = H 1 := fun v hv ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hH_diff hH_deriv0 hv (by norm_num)
  have hH_zero : Tendsto H (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hlog_tend : Tendsto (fun v : ℝ ↦ ((Real.log (1 + v) : ℝ) : ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have h1 : Tendsto (fun v : ℝ ↦ Real.log (1 + v)) (𝓝 0) (𝓝 0) := by
        have hc : ContinuousAt (fun v : ℝ ↦ Real.log (1 + v)) 0 :=
          (continuousAt_const.add continuousAt_id).log (by norm_num)
        simpa using hc.tendsto
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp
        (h1.mono_left nhdsWithin_le_nhds)
    have hF_tend : Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have hnorm : Tendsto (fun v : ℝ ↦ ‖F v‖) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        have hI : Integrable (fun τ : ℝ ↦ (C₁ / (-σ)) * Real.exp (-Real.pi * |τ|)) :=
          (ExplicitPrimeAbundancy.integrable_exp_neg_mul_abs Real.pi_pos).const_mul (C₁ / (-σ))
        have hbound : ∀ v ∈ Set.Ioi (0 : ℝ),
            ‖‖F v‖‖ ≤ (2 * Real.pi)⁻¹ *
              (∫ τ : ℝ, (C₁ / (-σ)) * Real.exp (-Real.pi * |τ|)) * v ^ (-σ) := by
          intro v hv
          simp only [Set.mem_Ioi] at hv
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          simp only [F, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
          have hint_le :
              ‖∫ τ : ℝ, K τ * ((v : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I)))‖ ≤
                ∫ τ : ℝ, ((C₁ / (-σ)) * Real.exp (-Real.pi * |τ|)) * v ^ (-σ) := by
            refine norm_integral_le_of_norm_le (hI.mul_const _) (ae_of_all _ fun τ ↦ ?_)
            simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv]
            have hre : (-((σ : ℂ) + (τ : ℂ) * Complex.I)).re = -σ := by simp
            rw [hre]
            exact mul_le_mul_of_nonneg_right (hK_bound τ) (Real.rpow_nonneg hv.le _)
          rw [MeasureTheory.integral_mul_const] at hint_le
          calc
            (2 * Real.pi)⁻¹ * ‖∫ τ : ℝ, K τ * ((v : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I)))‖
              ≤ (2 * Real.pi)⁻¹ *
                  ((∫ τ : ℝ, (C₁ / (-σ)) * Real.exp (-Real.pi * |τ|)) * v ^ (-σ)) :=
                mul_le_mul_of_nonneg_left hint_le (by positivity)
            _ = (2 * Real.pi)⁻¹ *
                  (∫ τ : ℝ, (C₁ / (-σ)) * Real.exp (-Real.pi * |τ|)) * v ^ (-σ) := by ring
        have hrpow_tend : Tendsto (fun v : ℝ ↦ v ^ (-σ)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
          have hzero : (0 : ℝ) ^ (-σ) = 0 := Real.zero_rpow (by linarith : -σ ≠ 0)
          have hcont : ContinuousAt (fun v : ℝ ↦ v ^ (-σ)) 0 :=
            (Real.continuous_rpow_const (by linarith : 0 ≤ -σ)).continuousAt
          simpa [hzero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
        refine squeeze_zero_norm' (eventually_of_mem self_mem_nhdsWithin hbound) ?_
        simpa using hrpow_tend.const_mul
          ((2 * Real.pi)⁻¹ * ∫ τ : ℝ, (C₁ / (-σ)) * Real.exp (-Real.pi * |τ|))
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    simpa [H] using hF_tend.sub hlog_tend
  have hH1_zero : H 1 = 0 := by
    have hconst_tend : Tendsto (fun _ : ℝ ↦ H 1) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
      hH_zero.congr' (eventually_of_mem self_mem_nhdsWithin fun v hv ↦ hH_const v hv)
    exact tendsto_nhds_unique tendsto_const_nhds hconst_tend
  have hHu : H u = 0 := (hH_const u hu).trans hH1_zero
  exact sub_eq_zero.mp hHu

/-- Complex Mellin--Barnes identity for the Gamma--logarithm integral:
for $\kappa > 0$, $c > 0$, and $-1 < \sigma < 0$,
$\int_0^\infty x^{\kappa - 1} e^{-x} \ln(1 + c x)\,dx =
\mathrm{G}_{2,3}^{3,1}(c^{-1} \mid \begin{smallmatrix} 0, 1 \\
0, 0, \kappa \end{smallmatrix})$. -/
theorem ofReal_integral_rpow_mul_exp_neg_mul_log_one_add_eq_meijerG
    {κ c σ : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hσ_gt : -1 < σ) (hσ_lt : σ < 0) :
    ((∫ x in Set.Ioi (0 : ℝ), x ^ (κ - 1) * Real.exp (-x) * Real.log (1 + c * x) : ℝ) : ℂ) =
      meijerG 3 1 2 3 ![0, 1] ![0, 0, (κ : ℂ)] σ ((c⁻¹ : ℝ) : ℂ) := by
  let K : ℝ → ℂ := fun τ ↦
    Complex.Gamma (-((σ : ℂ) + (τ : ℂ) * Complex.I)) *
      Complex.Gamma (-((σ : ℂ) + (τ : ℂ) * Complex.I)) *
      Complex.Gamma (1 + ((σ : ℂ) + (τ : ℂ) * Complex.I)) /
      Complex.Gamma (1 - ((σ : ℂ) + (τ : ℂ) * Complex.I))
  let Φ : ℝ → ℝ → ℂ := fun x τ ↦
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (K τ * ((c : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I)))) *
      (((x : ℂ) ^ ((κ : ℂ) - ((σ : ℂ) + (τ : ℂ) * Complex.I) - 1)) *
        Complex.exp (-(x : ℂ)))
  have hsin_pos : 0 < Real.sin (Real.pi * (-σ)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith))
      (by nlinarith [Real.pi_pos])
  set C₁ : ℝ := Real.pi * (Real.exp 1 / Real.sin (Real.pi * (-σ)) + 3)
  have hC₁_nonneg : 0 ≤ C₁ :=
    mul_nonneg Real.pi_pos.le
      (add_nonneg (div_nonneg (Real.exp_pos 1).le hsin_pos.le) (by norm_num))
  have hK_decay : ∀ τ : ℝ, ‖K τ‖ ≤ (C₁ / (-σ)) * Real.exp (-Real.pi * |τ|) := by
    intro τ
    simp only [K]
    rw [meijerG_kernel_simp (by simp [hσ_lt]), norm_div]
    set w : ℂ := ((-σ : ℝ) : ℂ) + ((-τ : ℝ) : ℂ) * Complex.I
    have hs : -((σ : ℂ) + (τ : ℂ) * Complex.I) = w := by simp only [w]; push_cast; ring
    have hs1 : 1 + ((σ : ℂ) + (τ : ℂ) * Complex.I) = 1 - w := by rw [← hs]; ring
    rw [hs, hs1, Complex.Gamma_mul_Gamma_one_sub w]
    have h := ExplicitPrimeAbundancy.norm_ratKernel_le_decay
      (A := 1) (σ := -σ) zero_lt_one (by linarith) (by linarith) (-τ)
    rw [ExplicitPrimeAbundancy.ratKernel_eq] at h
    have heq1 : (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w) =
        ((Real.pi / 1 : ℝ) : ℂ) / Complex.sin (((Real.pi / 1 : ℝ) : ℂ) * w) := by
      simp
    have heq2 : C₁ * Real.exp (-Real.pi * |τ|) =
        (Real.pi / 1) * (Real.exp 1 / Real.sin (Real.pi * (-σ) / 1) + 3) *
          Real.exp (-(Real.pi / 1) * |-τ|) := by
      simp [C₁, abs_neg]
    have hrat : ‖(Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w)‖ ≤
        C₁ * Real.exp (-Real.pi * |τ|) := by
      rw [heq1, heq2]; exact h
    have hs_norm : -σ ≤ ‖w‖ := by
      have h' := Complex.abs_re_le_norm w
      have hre : w.re = -σ := by simp [w]
      simpa [hre, abs_of_pos (by linarith : 0 < -σ)] using h'
    calc
      ‖(Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w)‖ / ‖w‖
        ≤ (C₁ * Real.exp (-Real.pi * |τ|)) / (-σ) :=
          div_le_div₀ (by positivity) hrat (by linarith) hs_norm
      _ = (C₁ / (-σ)) * Real.exp (-Real.pi * |τ|) := by ring
  have hK_cont : Continuous K := by
    have heq : K = fun τ : ℝ ↦
        Complex.Gamma (-((σ : ℂ) + (τ : ℂ) * Complex.I)) *
          Complex.Gamma (1 + ((σ : ℂ) + (τ : ℂ) * Complex.I)) /
          (-((σ : ℂ) + (τ : ℂ) * Complex.I)) := funext fun τ ↦
      meijerG_kernel_simp (by simp [hσ_lt])
    rw [heq]
    have hG1 := continuous_Gamma_of_re_pos (f := fun τ ↦ -((σ : ℂ) + (τ : ℂ) * Complex.I))
      (by fun_prop) (fun τ ↦ by simp [hσ_lt])
    have hG2 := continuous_Gamma_of_re_pos (f := fun τ ↦ 1 + ((σ : ℂ) + (τ : ℂ) * Complex.I))
      (by fun_prop) (fun τ ↦ by simp; linarith)
    have hne : ∀ τ : ℝ, -((σ : ℂ) + (τ : ℂ) * Complex.I) ≠ 0 := by
      intro τ h; have hre := congrArg Complex.re h; simp at hre; linarith
    exact (hG1.mul hG2).div (by fun_prop) hne
  have hΦ_cont : ContinuousOn (Function.uncurry Φ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
    intro p hp
    have hx_pos : 0 < p.1 := hp.1
    have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ K q.2) p := hK_cont.continuousAt.comp continuousAt_snd
    have h2 : ContinuousAt
        (fun q : ℝ × ℝ ↦ (c : ℂ) ^ (-((σ : ℂ) + (q.2 : ℂ) * Complex.I))) p := by
      have hp2 :
          (fun q : ℝ × ℝ ↦ (c : ℂ) ^ (-((σ : ℂ) + (q.2 : ℂ) * Complex.I))) =
            fun q : ℝ × ℝ ↦
              Complex.exp ((-((σ : ℂ) + (q.2 : ℂ) * Complex.I)) * (Real.log c : ℂ)) := by
        ext q
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne'),
          Complex.ofReal_log hc.le, mul_comm]
      rw [hp2]; fun_prop
    have h3 : ContinuousAt
        (fun q : ℝ × ℝ ↦ (q.1 : ℂ) ^ ((κ : ℂ) - ((σ : ℂ) + (q.2 : ℂ) * Complex.I) - 1)) p := by
      have hpair : ContinuousAt (fun q : ℝ × ℝ ↦
          ((q.1 : ℂ), (κ : ℂ) - ((σ : ℂ) + (q.2 : ℂ) * Complex.I) - 1)) p :=
        (Complex.continuous_ofReal.comp continuous_fst).continuousAt.prodMk (by fun_prop)
      have hslit : (p.1 : ℂ) ∈ Complex.slitPlane :=
        Complex.ofReal_mem_slitPlane.mpr hx_pos
      exact (_root_.continuousAt_cpow hslit).comp hpair
    have h4 : ContinuousAt (fun q : ℝ × ℝ ↦ Complex.exp (-(q.1 : ℂ))) p := by fun_prop
    exact (continuousAt_const.mul (h1.mul h2)).mul (h3.mul h4) |>.continuousWithinAt
  have hΦ_int :
      Integrable (Function.uncurry Φ) ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
    have hmeas :
        AEStronglyMeasurable (Function.uncurry Φ)
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
      rw [MeasureTheory.Measure.restrict_prod_eq_prod_univ]
      exact hΦ_cont.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
    let fx : ℝ → ℝ := fun x ↦ Real.exp (-x) * x ^ (κ - σ - 1)
    let fτ : ℝ → ℝ := fun τ ↦
      ((2 * Real.pi)⁻¹ * (C₁ / (-σ)) * (c ^ (-σ))) * Real.exp (-Real.pi * |τ|)
    have hfx_int : Integrable fx (volume.restrict (Set.Ioi (0 : ℝ))) :=
      (Real.GammaIntegral_convergent (s := κ - σ) (by linarith)).congr
        (ae_of_all _ fun x ↦ by simp [fx, sub_eq_add_neg, add_assoc])
    have hfτ_int : Integrable fτ volume := by
      simpa [fτ] using (ExplicitPrimeAbundancy.integrable_exp_neg_mul_abs Real.pi_pos).const_mul
        ((2 * Real.pi)⁻¹ * (C₁ / (-σ)) * (c ^ (-σ)))
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ fx p.1 * fτ p.2)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
      hfx_int.mul_prod hfτ_int
    refine hprod_int.mono' hmeas ?_
    have hae :
        ∀ᵐ (p : ℝ × ℝ) ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)),
          p.1 ∈ Set.Ioi (0 : ℝ) := by
      rw [MeasureTheory.Measure.restrict_prod_eq_prod_univ,
        ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)]
      exact ae_of_all _ fun (p : ℝ × ℝ) hp ↦ hp.1
    filter_upwards [hae] with p hp1
    have hx_pos : 0 < p.1 := hp1
    simp only [Function.uncurry, Φ, fx, fτ, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),
      Complex.norm_cpow_eq_rpow_re_of_pos hc, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos,
      Complex.norm_exp]
    have hre1 : (-((σ : ℂ) + (p.2 : ℂ) * Complex.I)).re = -σ := by simp
    have hre2 : ((κ : ℂ) - ((σ : ℂ) + (p.2 : ℂ) * Complex.I) - 1).re = κ - σ - 1 := by simp
    have hre3 : (-(p.1 : ℂ)).re = -p.1 := by simp
    rw [hre1, hre2, hre3]
    calc
      (2 * Real.pi)⁻¹ * (‖K p.2‖ * c ^ (-σ)) * (p.1 ^ (κ - σ - 1) * Real.exp (-p.1))
        ≤ (2 * Real.pi)⁻¹ * (((C₁ / (-σ)) * Real.exp (-Real.pi * |p.2|)) * c ^ (-σ)) *
            (p.1 ^ (κ - σ - 1) * Real.exp (-p.1)) := by
          gcongr; exact hK_decay p.2
      _ = (Real.exp (-p.1) * p.1 ^ (κ - σ - 1)) *
            (((2 * Real.pi)⁻¹ * (C₁ / (-σ)) * (c ^ (-σ))) * Real.exp (-Real.pi * |p.2|)) := by
          ring
  have hswap := MeasureTheory.integral_integral_swap hΦ_int
  have hlhs :
      ∫ x in Set.Ioi (0 : ℝ), ∫ τ : ℝ, Φ x τ =
        ((∫ x in Set.Ioi (0 : ℝ), x ^ (κ - 1) * Real.exp (-x) * Real.log (1 + c * x) : ℝ) : ℂ) := by
    have hofReal :
        ((∫ x in Set.Ioi (0 : ℝ), x ^ (κ - 1) * Real.exp (-x) * Real.log (1 + c * x) : ℝ) : ℂ) =
          ∫ x in Set.Ioi (0 : ℝ),
            ((x ^ (κ - 1) * Real.exp (-x) * Real.log (1 + c * x) : ℝ) : ℂ) :=
      (_root_.integral_ofReal
        (f := fun x : ℝ ↦ x ^ (κ - 1) * Real.exp (-x) * Real.log (1 + c * x))
        (μ := volume.restrict (Set.Ioi (0 : ℝ)))).symm
    rw [hofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := hx
    have hfact : (fun τ : ℝ ↦ Φ x τ) = fun τ : ℝ ↦
        (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
          (((x : ℂ) ^ ((κ : ℂ) - 1) * Complex.exp (-(x : ℂ))) *
            (K τ * (((c * x : ℝ) : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))))) := by
      ext τ
      simp only [Φ]
      have hcp1 :
          (x : ℂ) ^ ((κ : ℂ) - ((σ : ℂ) + (τ : ℂ) * Complex.I) - 1) =
            (x : ℂ) ^ ((κ : ℂ) - 1) * (x : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
        rw [show (κ : ℂ) - ((σ : ℂ) + (τ : ℂ) * Complex.I) - 1 =
            ((κ : ℂ) - 1) + (-((σ : ℂ) + (τ : ℂ) * Complex.I)) by ring]
        exact Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx_pos.ne')
      have hcp2 :
          ((c * x : ℝ) : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I)) =
            (c : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I)) *
              (x : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
        push_cast
        exact Complex.ofReal_mul_cpow hc.le _ _
      rw [hcp1, hcp2]
      ring
    rw [hfact, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    have hlog := integral_meijerG_log_kernel hσ_gt hσ_lt (mul_pos hc hx_pos)
    have hlog' :
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ((x : ℂ) ^ ((κ : ℂ) - 1) * Complex.exp (-(x : ℂ)) *
              ∫ τ : ℝ, K τ * (((c * x : ℝ) : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))))) =
          ((x : ℂ) ^ ((κ : ℂ) - 1) * Complex.exp (-(x : ℂ))) *
            ((Real.log (1 + c * x) : ℝ) : ℂ) := by
      calc
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ((x : ℂ) ^ ((κ : ℂ) - 1) * Complex.exp (-(x : ℂ)) *
              ∫ τ : ℝ, K τ * (((c * x : ℝ) : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))))
          = ((x : ℂ) ^ ((κ : ℂ) - 1) * Complex.exp (-(x : ℂ))) *
              (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
                ∫ τ : ℝ, K τ * (((c * x : ℝ) : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I)))) := by
            ring
        _ = ((x : ℂ) ^ ((κ : ℂ) - 1) * Complex.exp (-(x : ℂ))) *
              ((Real.log (1 + c * x) : ℝ) : ℂ) := by rw [hlog]
    have hκ1 : (κ : ℂ) - 1 = ((κ - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hlog', hκ1, ← Complex.ofReal_cpow hx_pos.le, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast; ring
  have hrhs :
      ∫ τ : ℝ, ∫ x in Set.Ioi (0 : ℝ), Φ x τ =
        meijerG 3 1 2 3 ![0, 1] ![0, 0, (κ : ℂ)] σ ((c⁻¹ : ℝ) : ℂ) := by
    rw [meijerG_def, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
    dsimp only
    have hfact : (fun x : ℝ ↦ Φ x τ) = fun x : ℝ ↦
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ * K τ *
          ((c : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I)))) *
          ((x : ℂ) ^ ((κ : ℂ) - ((σ : ℂ) + (τ : ℂ) * Complex.I) - 1) *
            Complex.exp (-(x : ℂ))) := by
      ext x; simp only [Φ]; ring
    rw [hfact, MeasureTheory.integral_const_mul]
    have hgam :
        ∫ x in Set.Ioi (0 : ℝ),
            (x : ℂ) ^ ((κ : ℂ) - ((σ : ℂ) + (τ : ℂ) * Complex.I) - 1) *
              Complex.exp (-(x : ℂ)) =
          Complex.Gamma ((κ : ℂ) - ((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
      have hg := Complex.Gamma_eq_integral (s := (κ : ℂ) - ((σ : ℂ) + (τ : ℂ) * Complex.I))
        (by simp; linarith)
      rw [hg, Complex.GammaIntegral]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
      ring
    rw [hgam, meijerGIntegrand_3123]
    have hcinv : ((c⁻¹ : ℝ) : ℂ) ^ ((σ : ℂ) + (τ : ℂ) * Complex.I) =
        (c : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hc.ne')),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne'),
        ← Complex.ofReal_log (inv_pos.mpr hc).le, Real.log_inv, Complex.ofReal_neg,
        ← Complex.ofReal_log hc.le]
      congr 1; ring
    rw [hcinv]
    simp only [K]; ring
  exact hlhs.symm.trans (hswap.trans hrhs)

/-- Real-valued Mellin--Barnes identity for the Gamma--logarithm integral:
for $\kappa > 0$, $c > 0$, and $-1 < \sigma < 0$,
$\int_0^\infty x^{\kappa - 1} e^{-x} \ln(1 + c x)\,dx =
\mathrm{Re}(\mathrm{G}_{2,3}^{3,1}(c^{-1} \mid
\begin{smallmatrix} 0, 1 \\ 0, 0, \kappa \end{smallmatrix}))$. -/
theorem integral_rpow_mul_exp_neg_mul_log_one_add_eq_meijerG
    {κ c σ : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hσ_gt : -1 < σ) (hσ_lt : σ < 0) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ (κ - 1) * Real.exp (-x) * Real.log (1 + c * x) =
      (meijerG 3 1 2 3 ![0, 1] ![0, 0, (κ : ℂ)] σ ((c⁻¹ : ℝ) : ℂ)).re := by
  have h := congrArg Complex.re
    (ofReal_integral_rpow_mul_exp_neg_mul_log_one_add_eq_meijerG hκ hc hσ_gt hσ_lt)
  simpa using h

end SpecialFunctions
