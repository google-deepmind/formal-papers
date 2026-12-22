module

public import PaperLib.NumericalAnalysis.Approximation.StripTrapezoidal
public import Mathlib.Algebra.Polynomial.Degree.Defs

import PaperLib.Analysis.SpecialFunctions.RieszMellin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Stenger Rational Approximation of Fractional Powers

This module formalizes Stenger's sinc-quadrature rational approximation to $x^\beta$ on $[0, 1]$
($0 < \beta < 1$) $\lvert \sin((x - x_0)/2)

## Main declarations

* `Approximation.stengerStep`, `Approximation.stengerM1`, `Approximation.stengerM2`,
  `Approximation.stengerWeight`, `Approximation.stengerConst`, `Approximation.stengerRational`:
  step size $\tau$, left/right truncation indices $M_1, M_2$, quadrature weights, constant
  $C_{\beta, d}$, and rational approximant $r(x)$.
* `Approximation.rpow_eq_integral_exp_div`: exponential-Mellin integral representation
  $x^\beta = \frac{\sin(\pi \beta)}{\pi} \int_{\mathbb{R}} \frac{e^{\beta y} x}{e^y + x}\,dy$.
* `Approximation.norm_exp_add_ofReal_ge`: sharp strip denominator lower bound
  $\lvert e^{t + ib} + x \rvert \ge \cos(d/2)(e^t + x)$ for $\lvert b \rvert \le d < \pi$,
  $x \ge 0$.
* `Approximation.abs_rpow_sub_stengerRational_le`, `Approximation.stengerRational_type_bound`:
  root-exponential uniform convergence $O(e^{-\sqrt{2\pi d \beta(1-\beta)n}})$ on $[0, 1]$ and
  rational type $(m, m)$ with $m = M_1 + M_2 + 1 \le n + 3$ and poles at $-e^{j\tau}$.
  periodic cusp approximation and depth estimate
-/

@[expose] public section

open Complex MeasureTheory Filter Set
open scoped Topology

namespace Approximation

/-! ### 1. Stenger Parameters and Rational Approximant -/

section Definitions

/-- Step size $\tau = \sqrt{2\pi d / (\beta(1-\beta)n)}$ for Stenger rational approximation. -/
noncomputable def stengerStep (β d : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (2 * Real.pi * d / (β * (1 - β) * (n : ℝ)))

theorem stengerStep_def (β d : ℝ) (n : ℕ) :
    stengerStep β d n = Real.sqrt (2 * Real.pi * d / (β * (1 - β) * (n : ℝ))) := rfl

/-- Left truncation index $M_1 = \lceil 2\pi d / (\beta \tau^2)\rceil$. -/
noncomputable def stengerM1 (β d : ℝ) (n : ℕ) : ℕ :=
  Nat.ceil (2 * Real.pi * d / (β * stengerStep β d n ^ 2))

theorem stengerM1_def (β d : ℝ) (n : ℕ) :
    stengerM1 β d n = Nat.ceil (2 * Real.pi * d / (β * stengerStep β d n ^ 2)) := rfl

/-- Right truncation index $M_2 = \lceil 2\pi d / ((1-\beta) \tau^2)\rceil$. -/
noncomputable def stengerM2 (β d : ℝ) (n : ℕ) : ℕ :=
  Nat.ceil (2 * Real.pi * d / ((1 - β) * stengerStep β d n ^ 2))

theorem stengerM2_def (β d : ℝ) (n : ℕ) :
    stengerM2 β d n = Nat.ceil (2 * Real.pi * d / ((1 - β) * stengerStep β d n ^ 2)) := rfl

/-- Quadrature weight $w_j = \frac{\sin(\pi\beta)}{\pi} \tau e^{\beta j \tau}$. -/
noncomputable def stengerWeight (β τ : ℝ) (j : ℤ) : ℝ :=
  (Real.sin (Real.pi * β) / Real.pi) * τ * Real.exp (β * (j : ℝ) * τ)

theorem stengerWeight_def (β τ : ℝ) (j : ℤ) :
    stengerWeight β τ j =
      (Real.sin (Real.pi * β) / Real.pi) * τ * Real.exp (β * (j : ℝ) * τ) := rfl

/-- Explicit prefactor $C_{\beta,d} = \frac{4}{\cos(d/2)} +
\frac{\sin(\pi\beta)}{\pi}\left(\frac{1}{\beta} + \frac{1}{1-\beta}\right)$. -/
noncomputable def stengerConst (β d : ℝ) : ℝ :=
  4 / Real.cos (d / 2) + (Real.sin (Real.pi * β) / Real.pi) * (1 / β + 1 / (1 - β))

theorem stengerConst_def (β d : ℝ) :
    stengerConst β d =
      4 / Real.cos (d / 2) + (Real.sin (Real.pi * β) / Real.pi) * (1 / β + 1 / (1 - β)) := rfl

/-- Stenger's rational approximant to $x^\beta$:
$$r(x) = \frac{\sin(\pi\beta)}{\pi}\,\tau
\sum_{j=-M_1}^{M_2} e^{\beta j\tau} \frac{x}{e^{j\tau}+x}.$$ -/
noncomputable def stengerRational (β d : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (Real.sin (Real.pi * β) / Real.pi) * stengerStep β d n *
    ∑ j ∈ Finset.Icc (-(stengerM1 β d n : ℤ)) (stengerM2 β d n : ℤ),
      Real.exp (β * (j : ℝ) * stengerStep β d n) *
        (x / (Real.exp ((j : ℝ) * stengerStep β d n) + x))

theorem stengerRational_def (β d : ℝ) (n : ℕ) (x : ℝ) :
    stengerRational β d n x =
      (Real.sin (Real.pi * β) / Real.pi) * stengerStep β d n *
        ∑ j ∈ Finset.Icc (-(stengerM1 β d n : ℤ)) (stengerM2 β d n : ℤ),
          Real.exp (β * (j : ℝ) * stengerStep β d n) *
            (x / (Real.exp ((j : ℝ) * stengerStep β d n) + x)) := rfl

@[simp]
theorem stengerRational_zero (β d : ℝ) (n : ℕ) : stengerRational β d n 0 = 0 := by
  simp [stengerRational]

theorem stengerStep_pos {β d : ℝ} {n : ℕ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hn : 0 < n) : 0 < stengerStep β d n := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact Real.sqrt_pos.mpr (by positivity)

theorem stengerStep_sq {β d : ℝ} {n : ℕ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d) :
    stengerStep β d n ^ 2 = 2 * Real.pi * d / (β * (1 - β) * (n : ℝ)) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  exact Real.sq_sqrt (by positivity)

theorem stengerM1_eq_ceil {β d : ℝ} {n : ℕ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hn : 0 < n) : stengerM1 β d n = Nat.ceil ((1 - β) * (n : ℝ)) := by
  rw [stengerM1, stengerStep_sq hβ0 hβ1 hd]
  congr 1
  have h1β : 1 - β ≠ 0 := (sub_pos.mpr hβ1).ne'
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  field_simp

theorem stengerM2_eq_ceil {β d : ℝ} {n : ℕ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hn : 0 < n) : stengerM2 β d n = Nat.ceil (β * (n : ℝ)) := by
  rw [stengerM2, stengerStep_sq hβ0 hβ1 hd]
  congr 1
  have h1β : 1 - β ≠ 0 := (sub_pos.mpr hβ1).ne'
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  field_simp

theorem stengerM1_add_stengerM2_add_one_le {β d : ℝ} {n : ℕ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hd : 0 < d) (hn : 0 < n) : stengerM1 β d n + stengerM2 β d n + 1 ≤ n + 3 := by
  rw [stengerM1_eq_ceil hβ0 hβ1 hd hn, stengerM2_eq_ceil hβ0 hβ1 hd hn]
  have h1β : 0 ≤ (1 - β) * (n : ℝ) := by nlinarith [sub_pos.mpr hβ1]
  have hβn : 0 ≤ β * (n : ℝ) := by positivity
  have hlt1 := Nat.ceil_lt_add_one h1β
  have hlt2 := Nat.ceil_lt_add_one hβn
  have hsum : ((Nat.ceil ((1 - β) * (n : ℝ)) + Nat.ceil (β * (n : ℝ)) : ℕ) : ℝ) <
      ((n + 2 : ℕ) : ℝ) := by
    push_cast; linarith
  have hnat : Nat.ceil ((1 - β) * (n : ℝ)) + Nat.ceil (β * (n : ℝ)) < n + 2 := by
    exact_mod_cast hsum
  omega

theorem stengerM1_mul_step_ge {β d : ℝ} {n : ℕ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hn : 0 < n) :
    2 * Real.pi * d / stengerStep β d n ≤ β * (stengerM1 β d n : ℝ) * stengerStep β d n := by
  have hτ : 0 < stengerStep β d n := stengerStep_pos hβ0 hβ1 hd hn
  have hceil : 2 * Real.pi * d / (β * stengerStep β d n ^ 2) ≤ (stengerM1 β d n : ℝ) :=
    Nat.le_ceil _
  have h1 : 2 * Real.pi * d / stengerStep β d n ^ 2 ≤ β * (stengerM1 β d n : ℝ) :=
    ((div_le_iff₀ hβ0).mp (by rwa [← div_mul_eq_div_div_swap])).trans_eq (mul_comm _ _)
  calc 2 * Real.pi * d / stengerStep β d n
      = (2 * Real.pi * d / stengerStep β d n ^ 2) * stengerStep β d n := by
        rw [sq, div_mul_eq_div_div_swap, div_mul_cancel₀ _ hτ.ne']
    _ ≤ (β * (stengerM1 β d n : ℝ)) * stengerStep β d n :=
        mul_le_mul_of_nonneg_right h1 hτ.le

theorem stengerM2_mul_step_ge {β d : ℝ} {n : ℕ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hn : 0 < n) :
    2 * Real.pi * d / stengerStep β d n ≤
      (1 - β) * (stengerM2 β d n : ℝ) * stengerStep β d n := by
  have hτ : 0 < stengerStep β d n := stengerStep_pos hβ0 hβ1 hd hn
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hceil : 2 * Real.pi * d / ((1 - β) * stengerStep β d n ^ 2) ≤ (stengerM2 β d n : ℝ) :=
    Nat.le_ceil _
  have h1 : 2 * Real.pi * d / stengerStep β d n ^ 2 ≤ (1 - β) * (stengerM2 β d n : ℝ) :=
    ((div_le_iff₀ h1β).mp (by rwa [← div_mul_eq_div_div_swap])).trans_eq (mul_comm _ _)
  calc 2 * Real.pi * d / stengerStep β d n
      = (2 * Real.pi * d / stengerStep β d n ^ 2) * stengerStep β d n := by
        rw [sq, div_mul_eq_div_div_swap, div_mul_cancel₀ _ hτ.ne']
    _ ≤ ((1 - β) * (stengerM2 β d n : ℝ)) * stengerStep β d n :=
        mul_le_mul_of_nonneg_right h1 hτ.le

theorem two_pi_div_stengerStep {β d : ℝ} {n : ℕ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hn : 0 < n) :
    2 * Real.pi * d / stengerStep β d n =
      Real.sqrt (2 * Real.pi * d * β * (1 - β) * (n : ℝ)) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hτ : 0 < stengerStep β d n := stengerStep_pos hβ0 hβ1 hd hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  symm
  refine (Real.sqrt_eq_iff_eq_sq (by positivity) (div_nonneg (by positivity) hτ.le)).mpr ?_
  rw [div_pow, stengerStep_sq hβ0 hβ1 hd]
  field_simp

theorem stengerConst_pos {β d : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd0 : 0 < d)
    (hdπ : d < Real.pi) : 0 < stengerConst β d := by
  have hcos : 0 < Real.cos (d / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin : 0 < Real.sin (Real.pi * β) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  unfold stengerConst
  positivity

end Definitions

/-! ### 2. Mellin Integral Identity and Strip Estimates -/

section StripEstimates

/-- Exponential Mellin representation of $x^\beta$ for $0 < \beta < 1$ and $x > 0$:
$$x^\beta = \frac{\sin(\pi\beta)}{\pi} \int_{\mathbb{R}} \frac{e^{\beta y} x}{e^y + x}\,dy.$$ -/
theorem rpow_eq_integral_exp_div {β x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hx : 0 < x) :
    Integrable (fun y : ℝ ↦ Real.exp (β * y) * x / (Real.exp y + x)) ∧
      x ^ β = (Real.sin (Real.pi * β) / Real.pi) *
        ∫ y : ℝ, Real.exp (β * y) * x / (Real.exp y + x) := by
  let g : ℝ → ℝ := fun v ↦ v ^ (β - 1) / (1 + v)
  have hg_intOn := Real.integrableOn_rpow_div_one_add_Ioi hβ0 hβ1
  have hg_eval := Real.integral_rpow_div_one_add_Ioi hβ0 hβ1
  have hexp_eq : ∀ u : ℝ, Real.exp u * g (Real.exp u) = Real.exp (β * u) / (1 + Real.exp u) := by
    intro u; dsimp [g]
    rw [Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp, mul_div_assoc', ← Real.exp_add]
    congr 2; ring
  have hInt_u : Integrable (fun u : ℝ ↦ Real.exp (β * u) / (1 + Real.exp u)) := by
    simpa only [smul_eq_mul, hexp_eq] using (integrable_comp_exp g).mpr hg_intOn
  have hshift_eq : ∀ y : ℝ, Real.exp (β * y) * x / (Real.exp y + x) =
      x ^ β * (Real.exp (β * (y - Real.log x)) / (1 + Real.exp (y - Real.log x))) := by
    intro y
    have hsub : Real.exp (y - Real.log x) = Real.exp y / x := by
      rw [Real.exp_sub, Real.exp_log hx]
    have hβ_sub : Real.exp (β * (y - Real.log x)) = Real.exp (β * y) * x ^ (-β) := by
      rw [mul_sub, Real.exp_sub, mul_comm β (Real.log x), ← Real.rpow_def_of_pos hx,
        div_eq_mul_inv, ← Real.rpow_neg hx.le]
    rw [hsub, hβ_sub]
    have hxβ_ne : x ^ β ≠ 0 := (Real.rpow_pos_of_pos hx β).ne'
    have hden_ne : Real.exp y + x ≠ 0 := (add_pos (Real.exp_pos y) hx).ne'
    rw [Real.rpow_neg hx.le]
    field_simp [hx.ne', hxβ_ne, hden_ne]
    ring
  have hInt_mul : Integrable (fun y : ℝ ↦ Real.exp (β * y) * x / (Real.exp y + x)) :=
    ((hInt_u.comp_sub_right (Real.log x)).const_mul (x ^ β)).congr
      (ae_of_all _ fun y ↦ (hshift_eq y).symm)
  refine ⟨hInt_mul, ?_⟩
  have hcomp : ∫ u : ℝ, Real.exp (β * u) / (1 + Real.exp u) =
      Real.pi / Real.sin (Real.pi * β) := by
    have heq := integral_comp_exp g
    simp only [smul_eq_mul, hexp_eq] at heq
    exact heq.trans hg_eval
  have hint_shift : ∫ y : ℝ, Real.exp (β * y) * x / (Real.exp y + x) =
      x ^ β * (Real.pi / Real.sin (Real.pi * β)) := by
    simp_rw [hshift_eq]
    rw [integral_const_mul, integral_sub_right_eq_self
      (fun u : ℝ ↦ Real.exp (β * u) / (1 + Real.exp u)) (Real.log x), hcomp]
  rw [hint_shift]
  have hsin_ne : Real.sin (Real.pi * β) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
  field_simp [Real.pi_pos.ne', hsin_ne]

/-- Sharp lower bound on $\lvert e^{t+ib} + x \rvert$ in the strip $\lvert b \rvert \le d < \pi$
for $x \ge 0$:
$$\cos(d/2)(e^t + x) \le \lvert e^{t+ib} + x \rvert.$$ -/
theorem norm_exp_add_ofReal_ge {d b t x : ℝ} (hdπ : d < Real.pi) (hb : |b| ≤ d) (hx : 0 ≤ x) :
    Real.cos (d / 2) * (Real.exp t + x) ≤
      ‖Complex.exp ((t : ℂ) + (b : ℂ) * I) + (x : ℂ)‖ := by
  have hd0 : 0 ≤ d := (abs_nonneg b).trans hb
  have hcos_le : Real.cos (d / 2) ≤ Real.cos (b / 2) := by
    have h1 : |b / 2| ≤ d / 2 := by rw [abs_div, abs_two]; linarith
    rw [← Real.cos_abs (b / 2)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) h1
  have hcos_pos : 0 ≤ Real.cos (d / 2) :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩).le
  have hcos_b_pos : 0 ≤ Real.cos (b / 2) := hcos_pos.trans hcos_le
  have hexp_sq : ‖Complex.exp ((t : ℂ) + (b : ℂ) * I) + (x : ℂ)‖ ^ 2 -
      (Real.cos (b / 2) * (Real.exp t + x)) ^ 2 =
      Real.sin (b / 2) ^ 2 * (Real.exp t - x) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (Complex.exp ((t : ℂ) + (b : ℂ) * I) + (x : ℂ)).re =
        Real.exp t * Real.cos b + x := by
      rw [add_re, ofReal_re, Complex.exp_add, Complex.exp_ofReal_mul_I]
      simp [Complex.exp_ofReal_re, Complex.cos_ofReal_re]
    have him : (Complex.exp ((t : ℂ) + (b : ℂ) * I) + (x : ℂ)).im =
        Real.exp t * Real.sin b := by
      rw [add_im, ofReal_im, add_zero, Complex.exp_add, Complex.exp_ofReal_mul_I]
      simp [Complex.exp_ofReal_re, Complex.sin_ofReal_re]
    rw [hre, him]
    have hcos_half : Real.cos b = Real.cos (b / 2) ^ 2 - Real.sin (b / 2) ^ 2 := by
      conv_lhs => rw [show b = 2 * (b / 2) by ring, Real.cos_two_mul]
      linarith [Real.cos_sq_add_sin_sq (b / 2)]
    have h1 : (1 : ℝ) = Real.cos (b / 2) ^ 2 + Real.sin (b / 2) ^ 2 :=
      (Real.cos_sq_add_sin_sq (b / 2)).symm
    calc (Real.exp t * Real.cos b + x) * (Real.exp t * Real.cos b + x) +
          (Real.exp t * Real.sin b) * (Real.exp t * Real.sin b) -
          (Real.cos (b / 2) * (Real.exp t + x)) ^ 2
        = Real.exp t ^ 2 * (Real.cos b ^ 2 + Real.sin b ^ 2) +
            2 * Real.exp t * x * Real.cos b + x ^ 2 -
            Real.cos (b / 2) ^ 2 * (Real.exp t + x) ^ 2 := by ring
      _ = (Real.cos (b / 2) ^ 2 + Real.sin (b / 2) ^ 2) * (Real.exp t ^ 2 + x ^ 2) +
            2 * Real.exp t * x * (Real.cos (b / 2) ^ 2 - Real.sin (b / 2) ^ 2) -
            Real.cos (b / 2) ^ 2 * (Real.exp t + x) ^ 2 := by
          rw [Real.cos_sq_add_sin_sq b, mul_one, ← h1, hcos_half]; ring
      _ = Real.sin (b / 2) ^ 2 * (Real.exp t - x) ^ 2 := by ring
  have hsq_le : (Real.cos (b / 2) * (Real.exp t + x)) ^ 2 ≤
      ‖Complex.exp ((t : ℂ) + (b : ℂ) * I) + (x : ℂ)‖ ^ 2 := by
    have hnn : 0 ≤ Real.sin (b / 2) ^ 2 * (Real.exp t - x) ^ 2 := by positivity
    linarith
  have hle_b : Real.cos (b / 2) * (Real.exp t + x) ≤
      ‖Complex.exp ((t : ℂ) + (b : ℂ) * I) + (x : ℂ)‖ := by
    have h1 := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (mul_nonneg hcos_b_pos (by positivity)), Real.sqrt_sq (norm_nonneg _)] at h1
    exact h1
  exact (mul_le_mul_of_nonneg_right hcos_le (by positivity)).trans hle_b

private lemma stenger_strip_trapezoidal_error {β d τ x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hd0 : 0 < d) (hdπ : d < Real.pi) (hτ : 0 < τ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Summable (fun j : ℤ ↦ Real.exp (β * (j : ℝ) * τ) * x / (Real.exp ((j : ℝ) * τ) + x)) ∧
      |(Real.sin (Real.pi * β) / Real.pi) *
          (τ * ∑' j : ℤ, Real.exp (β * (j : ℝ) * τ) * x / (Real.exp ((j : ℝ) * τ) + x)) -
          x ^ β| ≤
        2 / (Real.cos (d / 2) * (Real.exp (2 * Real.pi * d / τ) - 1)) := by
  let f : ℂ → ℂ := fun z ↦
    Complex.exp ((β : ℂ) * z) * (x : ℂ) / (Complex.exp z + (x : ℂ))
  let g : ℝ → ℝ := fun t ↦ Real.exp (β * t) * x / (Real.exp t + x)
  have hcos_pos : 0 < Real.cos (d / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin_pos : 0 < Real.sin (Real.pi * β) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hden_ne : ∀ z ∈ {z : ℂ | |z.im| < d}, Complex.exp z + (x : ℂ) ≠ 0 := by
    intro z hz
    have hzb : |z.im| ≤ d := le_of_lt hz
    have hnorm := norm_exp_add_ofReal_ge hdπ (t := z.re) (b := z.im) hzb hx0.le
    have hre_pos : 0 < Real.cos (d / 2) * (Real.exp z.re + x) :=
      mul_pos hcos_pos (add_pos (Real.exp_pos _) hx0)
    have hz_eq : ((z.re : ℂ) + (z.im : ℂ) * I) = z := Complex.re_add_im z
    rw [hz_eq] at hnorm
    exact norm_pos_iff.mp (hre_pos.trans_le hnorm)
  have hf_diff : DifferentiableOn ℂ f {z : ℂ | |z.im| < d} :=
    DifferentiableOn.div
      ((Complex.differentiable_exp.comp (differentiable_id.const_mul (β : ℂ))).mul_const
        (x : ℂ)).differentiableOn
      (Complex.differentiable_exp.add_const (x : ℂ)).differentiableOn hden_ne
  have hnorm_pt : ∀ (t b : ℝ), |b| ≤ d →
      ‖f ((t : ℂ) + (b : ℂ) * I)‖ ≤ (Real.cos (d / 2))⁻¹ * g t := by
    intro t b hb
    have hden := norm_exp_add_ofReal_ge hdπ (t := t) hb hx0.le
    have hden_pos : 0 < Real.cos (d / 2) * (Real.exp t + x) :=
      mul_pos hcos_pos (add_pos (Real.exp_pos _) hx0)
    have hnum : ‖Complex.exp ((β : ℂ) * ((t : ℂ) + (b : ℂ) * I)) * (x : ℂ)‖ =
        Real.exp (β * t) * x := by
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
      have hre : ((β : ℂ) * ((t : ℂ) + (b : ℂ) * I)).re = β * t := by
        simp [mul_add, mul_re, ofReal_re, ofReal_im]
      rw [hre]
    dsimp [f, g]; rw [norm_div, hnum]
    calc Real.exp (β * t) * x / ‖Complex.exp ((t : ℂ) + (b : ℂ) * I) + (x : ℂ)‖
        ≤ Real.exp (β * t) * x / (Real.cos (d / 2) * (Real.exp t + x)) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden
      _ = (Real.cos (d / 2))⁻¹ * (Real.exp (β * t) * x / (Real.exp t + x)) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  obtain ⟨hg_int, hrpow_eq⟩ := rpow_eq_integral_exp_div hβ0 hβ1 hx0
  have hf_int : ∀ b ∈ Set.Ioo (-d) d, Integrable (fun t : ℝ ↦ f ((t : ℂ) + (b : ℂ) * I)) := by
    intro b hb
    refine (hg_int.const_mul (Real.cos (d / 2))⁻¹).mono' ?_ (ae_of_all _ fun t ↦ ?_)
    · exact (hf_diff.continuousOn.comp_continuous (by fun_prop) fun t ↦ by
        simpa using abs_lt.mpr hb).aestronglyMeasurable
    · exact hnorm_pt t b (abs_lt.mpr hb).le
  let M : ℝ := Real.pi / (Real.cos (d / 2) * Real.sin (Real.pi * β))
  have hf_L1 : ∀ b ∈ Set.Ioo (-d) d, ∫ t : ℝ, ‖f ((t : ℂ) + (b : ℂ) * I)‖ ≤ M := by
    intro b hb
    have hle1 : ∫ t : ℝ, ‖f ((t : ℂ) + (b : ℂ) * I)‖ ≤
        ∫ t : ℝ, (Real.cos (d / 2))⁻¹ * g t :=
      integral_mono (hf_int b hb).norm (hg_int.const_mul _) fun t ↦ hnorm_pt t b (abs_lt.mpr hb).le
    have hg_eval : ∫ t : ℝ, g t = x ^ β * (Real.pi / Real.sin (Real.pi * β)) := by
      have h1 := congrArg ((Real.sin (Real.pi * β) / Real.pi)⁻¹ * ·) hrpow_eq
      rw [← mul_assoc, inv_mul_cancel₀ (div_pos hsin_pos Real.pi_pos).ne', one_mul,
        inv_div, mul_comm] at h1
      exact h1.symm
    have hxβ : x ^ β ≤ 1 := Real.rpow_le_one hx0.le hx1 hβ0.le
    calc ∫ t : ℝ, ‖f ((t : ℂ) + (b : ℂ) * I)‖
        ≤ (Real.cos (d / 2))⁻¹ * ∫ t : ℝ, g t := by rwa [integral_const_mul] at hle1
      _ = (Real.cos (d / 2))⁻¹ * (x ^ β * (Real.pi / Real.sin (Real.pi * β))) := by rw [hg_eval]
      _ ≤ (Real.cos (d / 2))⁻¹ * (1 * (Real.pi / Real.sin (Real.pi * β))) := by gcongr
      _ = M := by dsimp [M]; ring
  have hf_decay : ∀ b₀ ∈ Set.Ioo 0 d, ∀ ε > 0, ∃ R : ℝ,
      ∀ t : ℝ, R ≤ |t| → ∀ b ∈ Set.Icc (-b₀) b₀, ‖f ((t : ℂ) + (b : ℂ) * I)‖ ≤ ε := by
    intro b₀ hb₀ ε hε
    let α : ℝ := min β (1 - β)
    have hα_pos : 0 < α := lt_min hβ0 (sub_pos.mpr hβ1)
    refine ⟨max 0 ((-Real.log (Real.cos (d / 2) * ε)) / α), fun t ht b hb ↦ ?_⟩
    have hg_le : g t ≤ Real.exp (-α * |t|) := by
      dsimp [g]
      rcases le_total t 0 with ht0 | ht0
      · rw [abs_of_nonpos ht0]
        calc Real.exp (β * t) * x / (Real.exp t + x)
            ≤ Real.exp (β * t) * x / x :=
              div_le_div_of_nonneg_left (by positivity) hx0
                (le_add_of_nonneg_left (Real.exp_pos t).le)
          _ = Real.exp (β * t) := mul_div_cancel_right₀ _ hx0.ne'
          _ ≤ Real.exp (-α * -t) :=
              Real.exp_le_exp.mpr (by nlinarith [min_le_left β (1 - β)])
      · rw [abs_of_nonneg ht0]
        calc Real.exp (β * t) * x / (Real.exp t + x)
            ≤ Real.exp (β * t) * 1 / Real.exp t := by
              gcongr; exact le_add_of_nonneg_right hx0.le
          _ = Real.exp (-(1 - β) * t) := by rw [mul_one, ← Real.exp_sub]; congr 1; ring
          _ ≤ Real.exp (-α * t) :=
              Real.exp_le_exp.mpr (by nlinarith [min_le_right β (1 - β)])
    have hlog : -α * |t| ≤ Real.log (Real.cos (d / 2) * ε) := by
      have h2 := (div_le_iff₀ hα_pos).mp ((le_max_right _ _).trans ht)
      linarith
    have hexp_le : Real.exp (-α * |t|) ≤ Real.cos (d / 2) * ε :=
      (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (mul_pos hcos_pos hε))
    calc ‖f ((t : ℂ) + (b : ℂ) * I)‖
        ≤ (Real.cos (d / 2))⁻¹ * g t := hnorm_pt t b ((abs_le.mpr hb).trans hb₀.2.le)
      _ ≤ (Real.cos (d / 2))⁻¹ * Real.exp (-α * |t|) :=
          mul_le_mul_of_nonneg_left hg_le (inv_nonneg.mpr hcos_pos.le)
      _ ≤ (Real.cos (d / 2))⁻¹ * (Real.cos (d / 2) * ε) :=
          mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr hcos_pos.le)
      _ = ε := inv_mul_cancel_left₀ hcos_pos.ne' _
  have hfg : ∀ t : ℝ, f (t : ℂ) = (g t : ℂ) := by
    intro t; dsimp [f, g]; push_cast; rfl
  obtain ⟨hsum, herr⟩ := abs_tsum_sub_integral_le_of_strip hd0 hτ hfg hf_diff hf_int hf_L1 hf_decay
  have hsum' : Summable fun j : ℤ ↦
      Real.exp (β * (j : ℝ) * τ) * x / (Real.exp ((j : ℝ) * τ) + x) :=
    hsum.congr fun j ↦ by dsimp [g]; ring_nf
  refine ⟨hsum', ?_⟩
  have hsin_pi_pos : 0 < Real.sin (Real.pi * β) / Real.pi := div_pos hsin_pos Real.pi_pos
  have hmul := mul_le_mul_of_nonneg_left herr hsin_pi_pos.le
  conv_lhs at hmul => rw [← abs_of_pos hsin_pi_pos, ← abs_mul, mul_sub, hrpow_eq.symm]
  have htsum_congr : (∑' j : ℤ, g ((j : ℝ) * τ)) =
      ∑' j : ℤ, Real.exp (β * (j : ℝ) * τ) * x / (Real.exp ((j : ℝ) * τ) + x) :=
    tsum_congr fun j ↦ by dsimp [g]; ring_nf
  rw [← htsum_congr]
  refine hmul.trans_eq ?_
  dsimp [M]
  field_simp [hsin_pos.ne', Real.pi_pos.ne']

end StripEstimates

/-! ### 3. Truncation Tail Bounds and Theorem `thm:clustered` -/

section ClusteredTheorem

private lemma tau_div_exp_sub_one_le {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) :
    τ / (Real.exp (a * τ) - 1) ≤ 1 / a := by
  have hexp : 1 + a * τ ≤ Real.exp (a * τ) := by linarith [Real.add_one_le_exp (a * τ)]
  have hden_pos : 0 < Real.exp (a * τ) - 1 := by linarith [mul_pos ha hτ]
  rw [div_le_div_iff₀ hden_pos ha]
  linarith

private lemma summable_exp_neg_tail {a τ : ℝ} (M : ℕ) (ha : 0 < a) (hτ : 0 < τ) :
    Summable fun k : ℕ ↦ Real.exp (-(a * ((M : ℝ) + 1 + (k : ℝ)) * τ)) := by
  let q : ℝ := Real.exp (-(a * τ))
  have heq : (fun k : ℕ ↦ Real.exp (-(a * ((M : ℝ) + 1 + (k : ℝ)) * τ))) =
      fun k : ℕ ↦ Real.exp (-(a * ((M : ℝ) + 1) * τ)) * q ^ k := by
    ext k; dsimp [q]; rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
  rw [heq]
  exact (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by nlinarith))).mul_left _

private lemma geometric_tail_tsum_eq {a τ : ℝ} (M : ℕ) (ha : 0 < a) (hτ : 0 < τ) :
    (∑' k : ℕ, Real.exp (-(a * ((M : ℝ) + 1 + (k : ℝ)) * τ))) =
      Real.exp (-(a * (M : ℝ) * τ)) / (Real.exp (a * τ) - 1) := by
  let q : ℝ := Real.exp (-(a * τ))
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have heq : (fun k : ℕ ↦ Real.exp (-(a * ((M : ℝ) + 1 + (k : ℝ)) * τ))) =
      fun k : ℕ ↦ Real.exp (-(a * ((M : ℝ) + 1) * τ)) * q ^ k := by
    ext k; dsimp [q]; rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt]
  have hq_inv : q = (Real.exp (a * τ))⁻¹ := Real.exp_neg _
  have hexp_pos : 0 < Real.exp (a * τ) := Real.exp_pos _
  have hsub_ne : Real.exp (a * τ) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))).ne'
  have h1q_ne : 1 - q ≠ 0 := sub_ne_zero.mpr hq_lt.ne'
  rw [show Real.exp (-(a * ((M : ℝ) + 1) * τ)) =
      Real.exp (-(a * (M : ℝ) * τ)) * (Real.exp (a * τ))⁻¹ by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring]
  rw [hq_inv] at h1q_ne ⊢
  field_simp [hexp_pos.ne', hsub_ne, h1q_ne]

private lemma tsum_int_split_Icc {g : ℤ → ℝ} (hg : Summable g) (M₁ M₂ : ℕ) :
    ∑' j : ℤ, g j =
      (∑ j ∈ Finset.Icc (-(M₁ : ℤ)) (M₂ : ℤ), g j) +
        (∑' k : ℕ, g (-(M₁ : ℤ) - 1 - (k : ℤ))) +
        (∑' k : ℕ, g ((M₂ : ℤ) + 1 + (k : ℤ))) := by
  let S : Finset ℤ := Finset.Icc (-(M₁ : ℤ)) (M₂ : ℤ)
  have hcompl := hg.sum_add_tsum_compl (s := S)
  let e : ℕ ⊕ ℕ ≃ {j : ℤ // j ∉ S} :=
    { toFun := fun s ↦ match s with
        | Sum.inl k => ⟨-(M₁ : ℤ) - 1 - (k : ℤ), by
            simp only [S, Finset.mem_Icc, not_and, not_le]; intro; omega⟩
        | Sum.inr k => ⟨(M₂ : ℤ) + 1 + (k : ℤ), by
            simp only [S, Finset.mem_Icc, not_and, not_le]; intro; omega⟩
      invFun := fun ⟨j, _⟩ ↦
        if j < -(M₁ : ℤ) then Sum.inl (-(M₁ : ℤ) - 1 - j).toNat
        else Sum.inr (j - (M₂ : ℤ) - 1).toNat
      left_inv := fun s ↦ by
        cases s with
        | inl k =>
          dsimp; split_ifs with h
          · exact congrArg Sum.inl (by omega)
          · exfalso; omega
        | inr k =>
          dsimp; split_ifs with h
          · exfalso; omega
          · exact congrArg Sum.inr (by omega)
      right_inv := fun ⟨j, hj⟩ ↦ by
        simp only [S, Finset.mem_Icc, not_and, not_le] at hj
        dsimp; split_ifs with h
        · ext; dsimp; omega
        · have hgt : (M₂ : ℤ) < j := hj (not_lt.mp h)
          ext; dsimp; omega }
  let F : ℕ ⊕ ℕ → ℝ := fun s ↦ g (e s).val
  have hg_compl : Summable fun x : {j : ℤ // j ∉ S} ↦ g x.val :=
    hg.comp_injective Subtype.coe_injective
  have hg_sum : Summable F := (e.summable_iff).mpr hg_compl
  have htsum_compl : (∑' x : {j : ℤ // j ∉ S}, g x.val) =
      (∑' k : ℕ, g (-(M₁ : ℤ) - 1 - (k : ℤ))) +
        (∑' k : ℕ, g ((M₂ : ℤ) + 1 + (k : ℤ))) := by
    rw [← e.tsum_eq (fun x : {j : ℤ // j ∉ S} ↦ g x.val)]
    exact Summable.tsum_sum (hg_sum.comp_injective Sum.inl_injective)
      (hg_sum.comp_injective Sum.inr_injective)
  change (∑ x ∈ S, g x) + (∑' x : {j : ℤ // j ∉ S}, g x.val) = ∑' x : ℤ, g x at hcompl
  rw [← hcompl, htsum_compl]
  ring

/-- **Uniform exponential error bound for Stenger rational approximation** (
 ): for $0 < \beta < 1$, $0 < d < \pi$, $n \ge 1$ satisfying
$\sqrt{2\pi d\beta(1-\beta)n} \ge \ln 2$, and every $x \in [0, 1]$,
$$\lvert x^\beta - r(x) \rvert \le C_{\beta,d}\,e^{-\sqrt{2\pi d\beta(1-\beta)n}}.$$ -/
theorem abs_rpow_sub_stengerRational_le {β d : ℝ} {n : ℕ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hd0 : 0 < d) (hdπ : d < Real.pi) (hn : 0 < n)
    (hn_log : Real.log 2 ≤ Real.sqrt (2 * Real.pi * d * β * (1 - β) * (n : ℝ)))
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |x ^ β - stengerRational β d n x| ≤
      stengerConst β d * Real.exp (-Real.sqrt (2 * Real.pi * d * β * (1 - β) * (n : ℝ))) := by
  have hcos_pos : 0 < Real.cos (d / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin_pos : 0 < Real.sin (Real.pi * β) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hC_pos : 0 < stengerConst β d := stengerConst_pos hβ0 hβ1 hd0 hdπ
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · rw [Real.zero_rpow hβ0.ne', stengerRational_zero, sub_zero, abs_zero]
    exact mul_nonneg hC_pos.le (Real.exp_pos _).le
  let τ : ℝ := stengerStep β d n
  let M₁ : ℕ := stengerM1 β d n
  let M₂ : ℕ := stengerM2 β d n
  have hτ : 0 < τ := stengerStep_pos hβ0 hβ1 hd0 hn
  let g : ℤ → ℝ := fun j ↦ Real.exp (β * (j : ℝ) * τ) * x / (Real.exp ((j : ℝ) * τ) + x)
  obtain ⟨hg_sum, herr_quad⟩ := stenger_strip_trapezoidal_error hβ0 hβ1 hd0 hdπ hτ hx_pos hx1
  have hsplit := tsum_int_split_Icc hg_sum M₁ M₂
  have hrat_eq : stengerRational β d n x =
      (Real.sin (Real.pi * β) / Real.pi) * τ *
        ∑ j ∈ Finset.Icc (-(M₁ : ℤ)) (M₂ : ℤ), g j := by
    rw [stengerRational]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [g, τ]; ring
  have h2πd_eq : 2 * Real.pi * d / τ = Real.sqrt (2 * Real.pi * d * β * (1 - β) * (n : ℝ)) :=
    two_pi_div_stengerStep hβ0 hβ1 hd0 hn
  have hexp_ge2 : 2 ≤ Real.exp (2 * Real.pi * d / τ) := by
    rw [h2πd_eq]; exact (Real.exp_log two_pos).symm.trans_le (Real.exp_le_exp.mpr hn_log)
  have hquad_le : 2 / (Real.cos (d / 2) * (Real.exp (2 * Real.pi * d / τ) - 1)) ≤
      (4 / Real.cos (d / 2)) * Real.exp (-Real.sqrt (2 * Real.pi * d * β * (1 - β) * (n : ℝ))) := by
    rw [← h2πd_eq, Real.exp_neg]
    have hden_pos : 0 < Real.cos (d / 2) * (Real.exp (2 * Real.pi * d / τ) - 1) :=
      mul_pos hcos_pos (by linarith)
    have hexp_pos : 0 < Real.exp (2 * Real.pi * d / τ) := Real.exp_pos _
    rw [show (4 / Real.cos (d / 2)) * (Real.exp (2 * Real.pi * d / τ))⁻¹ =
        4 / (Real.cos (d / 2) * Real.exp (2 * Real.pi * d / τ)) by ring,
      div_le_div_iff₀ hden_pos (mul_pos hcos_pos hexp_pos)]
    nlinarith [hcos_pos]
  let w : ℝ := (Real.sin (Real.pi * β) / Real.pi) * τ
  have hw_pos : 0 < w := by positivity
  have hsin_pi_pos : 0 < Real.sin (Real.pi * β) / Real.pi := div_pos hsin_pos Real.pi_pos
  have hleft_tail : w * (∑' k : ℕ, g (-(M₁ : ℤ) - 1 - (k : ℤ))) ≤
      (Real.sin (Real.pi * β) / Real.pi) * (1 / β) *
        Real.exp (-Real.sqrt (2 * Real.pi * d * β * (1 - β) * (n : ℝ))) := by
    have hpt1 : ∀ k : ℕ, g (-(M₁ : ℤ) - 1 - (k : ℤ)) ≤
        Real.exp (-(β * ((M₁ : ℝ) + 1 + (k : ℝ)) * τ)) := by
      intro k
      dsimp [g]
      have hden_le : x ≤ Real.exp (((-(M₁ : ℤ) - 1 - (k : ℤ) : ℤ) : ℝ) * τ) + x :=
        le_add_of_nonneg_left (Real.exp_pos _).le
      calc Real.exp (β * (((-(M₁ : ℤ) - 1 - (k : ℤ) : ℤ) : ℝ)) * τ) * x /
            (Real.exp (((-(M₁ : ℤ) - 1 - (k : ℤ) : ℤ) : ℝ) * τ) + x)
          ≤ Real.exp (β * (((-(M₁ : ℤ) - 1 - (k : ℤ) : ℤ) : ℝ)) * τ) * x / x :=
            div_le_div_of_nonneg_left (by positivity) hx_pos hden_le
        _ = Real.exp (-(β * ((M₁ : ℝ) + 1 + (k : ℝ)) * τ)) := by
            rw [mul_div_cancel_right₀ _ hx_pos.ne']; congr 1; push_cast; ring
    have hsum1 := summable_exp_neg_tail (a := β) (τ := τ) M₁ hβ0 hτ
    have hg_inl : Summable (fun k : ℕ ↦ g (-(M₁ : ℤ) - 1 - (k : ℤ))) :=
      Summable.of_nonneg_of_le (fun k ↦ by dsimp [g]; positivity) hpt1 hsum1
    have htsum1 : (∑' k : ℕ, g (-(M₁ : ℤ) - 1 - (k : ℤ))) ≤
        Real.exp (-(β * (M₁ : ℝ) * τ)) / (Real.exp (β * τ) - 1) :=
      (hg_inl.tsum_le_tsum hpt1 hsum1).trans_eq (geometric_tail_tsum_eq M₁ hβ0 hτ)
    have hM1_exp : Real.exp (-(β * (M₁ : ℝ) * τ)) ≤
        Real.exp (-Real.sqrt (2 * Real.pi * d * β * (1 - β) * (n : ℝ))) := by
      rw [← h2πd_eq]; exact Real.exp_le_exp.mpr (neg_le_neg (stengerM1_mul_step_ge hβ0 hβ1 hd0 hn))
    have hfac1 : (Real.sin (Real.pi * β) / Real.pi) * (τ / (Real.exp (β * τ) - 1)) ≤
        (Real.sin (Real.pi * β) / Real.pi) * (1 / β) :=
      mul_le_mul_of_nonneg_left (tau_div_exp_sub_one_le hβ0 hτ) hsin_pi_pos.le
    calc w * (∑' k : ℕ, g (-(M₁ : ℤ) - 1 - (k : ℤ)))
        ≤ w * (Real.exp (-(β * (M₁ : ℝ) * τ)) / (Real.exp (β * τ) - 1)) :=
          mul_le_mul_of_nonneg_left htsum1 hw_pos.le
      _ = (Real.sin (Real.pi * β) / Real.pi) * (τ / (Real.exp (β * τ) - 1)) *
            Real.exp (-(β * (M₁ : ℝ) * τ)) := by dsimp [w]; ring
      _ ≤ (Real.sin (Real.pi * β) / Real.pi) * (1 / β) *
            Real.exp (-Real.sqrt (2 * Real.pi * d * β * (1 - β) * (n : ℝ))) :=
          mul_le_mul hfac1 hM1_exp (Real.exp_pos _).le (by positivity)
  have hright_tail : w * (∑' k : ℕ, g ((M₂ : ℤ) + 1 + (k : ℤ))) ≤
      (Real.sin (Real.pi * β) / Real.pi) * (1 / (1 - β)) *
        Real.exp (-Real.sqrt (2 * Real.pi * d * β * (1 - β) * (n : ℝ))) := by
    have hpt2 : ∀ k : ℕ, g ((M₂ : ℤ) + 1 + (k : ℤ)) ≤
        Real.exp (-((1 - β) * ((M₂ : ℝ) + 1 + (k : ℝ)) * τ)) := by
      intro k
      dsimp [g]
      have hden_le : Real.exp ((((M₂ : ℤ) + 1 + (k : ℤ) : ℤ) : ℝ) * τ) ≤
          Real.exp ((((M₂ : ℤ) + 1 + (k : ℤ) : ℤ) : ℝ) * τ) + x :=
        le_add_of_nonneg_right hx_pos.le
      have hexp_pos : 0 < Real.exp ((((M₂ : ℤ) + 1 + (k : ℤ) : ℤ) : ℝ) * τ) := Real.exp_pos _
      calc Real.exp (β * (((M₂ : ℤ) + 1 + (k : ℤ) : ℤ) : ℝ) * τ) * x /
            (Real.exp ((((M₂ : ℤ) + 1 + (k : ℤ) : ℤ) : ℝ) * τ) + x)
          ≤ Real.exp (β * (((M₂ : ℤ) + 1 + (k : ℤ) : ℤ) : ℝ) * τ) * 1 /
              Real.exp ((((M₂ : ℤ) + 1 + (k : ℤ) : ℤ) : ℝ) * τ) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hx1 (Real.exp_pos _).le)
              hexp_pos hden_le
        _ = Real.exp (-((1 - β) * ((M₂ : ℝ) + 1 + (k : ℝ)) * τ)) := by
            rw [mul_one, ← Real.exp_sub]; congr 1; push_cast; ring
    have hsum2 := summable_exp_neg_tail (a := 1 - β) (τ := τ) M₂ h1β hτ
    have hg_inr : Summable (fun k : ℕ ↦ g ((M₂ : ℤ) + 1 + (k : ℤ))) :=
      Summable.of_nonneg_of_le (fun k ↦ by dsimp [g]; positivity) hpt2 hsum2
    have htsum2 : (∑' k : ℕ, g ((M₂ : ℤ) + 1 + (k : ℤ))) ≤
        Real.exp (-((1 - β) * (M₂ : ℝ) * τ)) / (Real.exp ((1 - β) * τ) - 1) :=
      (hg_inr.tsum_le_tsum hpt2 hsum2).trans_eq (geometric_tail_tsum_eq M₂ h1β hτ)
    have hM2_exp : Real.exp (-((1 - β) * (M₂ : ℝ) * τ)) ≤
        Real.exp (-Real.sqrt (2 * Real.pi * d * β * (1 - β) * (n : ℝ))) := by
      rw [← h2πd_eq]; exact Real.exp_le_exp.mpr (neg_le_neg (stengerM2_mul_step_ge hβ0 hβ1 hd0 hn))
    have hfac2 : (Real.sin (Real.pi * β) / Real.pi) * (τ / (Real.exp ((1 - β) * τ) - 1)) ≤
        (Real.sin (Real.pi * β) / Real.pi) * (1 / (1 - β)) :=
      mul_le_mul_of_nonneg_left (tau_div_exp_sub_one_le h1β hτ) hsin_pi_pos.le
    calc w * (∑' k : ℕ, g ((M₂ : ℤ) + 1 + (k : ℤ)))
        ≤ w * (Real.exp (-((1 - β) * (M₂ : ℝ) * τ)) / (Real.exp ((1 - β) * τ) - 1)) :=
          mul_le_mul_of_nonneg_left htsum2 hw_pos.le
      _ = (Real.sin (Real.pi * β) / Real.pi) * (τ / (Real.exp ((1 - β) * τ) - 1)) *
            Real.exp (-((1 - β) * (M₂ : ℝ) * τ)) := by dsimp [w]; ring
      _ ≤ (Real.sin (Real.pi * β) / Real.pi) * (1 / (1 - β)) *
            Real.exp (-Real.sqrt (2 * Real.pi * d * β * (1 - β) * (n : ℝ))) :=
          mul_le_mul hfac2 hM2_exp (Real.exp_pos _).le (by positivity)
  have htails_nn : 0 ≤ w * (∑' k : ℕ, g (-(M₁ : ℤ) - 1 - (k : ℤ))) +
      w * (∑' k : ℕ, g ((M₂ : ℤ) + 1 + (k : ℤ))) :=
    add_nonneg (mul_nonneg hw_pos.le (tsum_nonneg fun k ↦ by dsimp [g]; positivity))
      (mul_nonneg hw_pos.le (tsum_nonneg fun k ↦ by dsimp [g]; positivity))
  have hdiff_eq : x ^ β - stengerRational β d n x =
      (x ^ β - (Real.sin (Real.pi * β) / Real.pi) * (τ * ∑' j : ℤ, g j)) +
        (w * (∑' k : ℕ, g (-(M₁ : ℤ) - 1 - (k : ℤ))) +
          w * (∑' k : ℕ, g ((M₂ : ℤ) + 1 + (k : ℤ)))) := by
    rw [hrat_eq, hsplit]; dsimp [w]; ring
  calc |x ^ β - stengerRational β d n x|
      ≤ |x ^ β - (Real.sin (Real.pi * β) / Real.pi) * (τ * ∑' j : ℤ, g j)| +
          |w * (∑' k : ℕ, g (-(M₁ : ℤ) - 1 - (k : ℤ))) +
            w * (∑' k : ℕ, g ((M₂ : ℤ) + 1 + (k : ℤ)))| := by
          rw [hdiff_eq]; exact abs_add_le _ _
    _ = |(Real.sin (Real.pi * β) / Real.pi) * (τ * ∑' j : ℤ, g j) - x ^ β| +
          (w * (∑' k : ℕ, g (-(M₁ : ℤ) - 1 - (k : ℤ))) +
            w * (∑' k : ℕ, g ((M₂ : ℤ) + 1 + (k : ℤ)))) := by
          rw [abs_sub_comm, abs_of_nonneg htails_nn]
    _ ≤ (4 / Real.cos (d / 2)) * Real.exp (-Real.sqrt (2 * Real.pi * d * β * (1 - β) * (n : ℝ))) +
          ((Real.sin (Real.pi * β) / Real.pi) * (1 / β) *
            Real.exp (-Real.sqrt (2 * Real.pi * d * β * (1 - β) * (n : ℝ))) +
            (Real.sin (Real.pi * β) / Real.pi) * (1 / (1 - β)) *
              Real.exp (-Real.sqrt (2 * Real.pi * d * β * (1 - β) * (n : ℝ)))) := by
          gcongr; exact herr_quad.trans hquad_le
    _ = stengerConst β d * Real.exp (-Real.sqrt (2 * Real.pi * d * β * (1 - β) * (n : ℝ))) := by
          rw [stengerConst]; ring

/-- **Rational type and pole characterization**: for $0 < \beta < 1$,
$0 < d < \pi$, and $n \ge 1$, `stengerRational β d n` equals $P(x) / Q(x)$ on $[0, \infty)$ for
real polynomials $P, Q$ of degree at most $m = M_1 + M_2 + 1 \le n + 3$, with $Q(x) > 0$ on
$[0, \infty)$ and roots $-e^{j\tau}$ for $-M_1 \le j \le M_2$. -/
theorem stengerRational_type_bound {β d : ℝ} {n : ℕ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hd0 : 0 < d) (hn : 0 < n) :
    ∃ (P Q : Polynomial ℝ),
      P.natDegree ≤ stengerM1 β d n + stengerM2 β d n + 1 ∧
      Q.natDegree ≤ stengerM1 β d n + stengerM2 β d n + 1 ∧
      stengerM1 β d n + stengerM2 β d n + 1 ≤ n + 3 ∧
      Q ≠ 0 ∧
      (∀ x : ℝ, 0 ≤ x → 0 < Q.eval x) ∧
      (∀ x : ℝ, 0 ≤ x → stengerRational β d n x = P.eval x / Q.eval x) ∧
      (∀ j ∈ Finset.Icc (-(stengerM1 β d n : ℤ)) (stengerM2 β d n : ℤ),
        Q.eval (-Real.exp ((j : ℝ) * stengerStep β d n)) = 0) := by
  classical
  let τ : ℝ := stengerStep β d n
  let M₁ : ℕ := stengerM1 β d n
  let M₂ : ℕ := stengerM2 β d n
  let idx : Finset ℤ := Finset.Icc (-(M₁ : ℤ)) (M₂ : ℤ)
  have hcard : idx.card = M₁ + M₂ + 1 := by rw [Int.card_Icc]; omega
  let Q : Polynomial ℝ := ∏ j ∈ idx, (Polynomial.X + Polynomial.C (Real.exp ((j : ℝ) * τ)))
  let P : Polynomial ℝ :=
    Polynomial.C ((Real.sin (Real.pi * β) / Real.pi) * τ) *
      ∑ j ∈ idx, Polynomial.C (Real.exp (β * (j : ℝ) * τ)) * Polynomial.X *
        ∏ k ∈ idx.erase j, (Polynomial.X + Polynomial.C (Real.exp ((k : ℝ) * τ)))
  have hlin : ∀ k : ℤ, (Polynomial.X + Polynomial.C (Real.exp ((k : ℝ) * τ))).natDegree ≤ 1 :=
    fun k ↦ (Polynomial.natDegree_add_le _ _).trans (by
      rw [Polynomial.natDegree_X, Polynomial.natDegree_C]
      exact max_le le_rfl (Nat.zero_le 1))
  refine ⟨P, Q, ?_, ?_, stengerM1_add_stengerM2_add_one_le hβ0 hβ1 hd0 hn, ?_, ?_, ?_, ?_⟩
  · have hsum_deg : (∑ j ∈ idx, Polynomial.C (Real.exp (β * (j : ℝ) * τ)) * Polynomial.X *
        ∏ k ∈ idx.erase j, (Polynomial.X + Polynomial.C (Real.exp ((k : ℝ) * τ)))).natDegree ≤
        M₁ + M₂ + 1 := by
      refine (Polynomial.natDegree_sum_le idx _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun j hj ↦ ?_⟩
      have hterm := Polynomial.natDegree_mul_le
        (p := Polynomial.C (Real.exp (β * (j : ℝ) * τ)) * Polynomial.X)
        (q := ∏ k ∈ idx.erase j, (Polynomial.X + Polynomial.C (Real.exp ((k : ℝ) * τ))))
      have hCX : (Polynomial.C (Real.exp (β * (j : ℝ) * τ)) * Polynomial.X).natDegree ≤ 1 :=
        Polynomial.natDegree_mul_le.trans (by
          rw [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add])
      have hprod_deg : (∏ k ∈ idx.erase j,
          (Polynomial.X + Polynomial.C (Real.exp ((k : ℝ) * τ)))).natDegree ≤ M₁ + M₂ := by
        refine (Polynomial.natDegree_prod_le (idx.erase j) _).trans ?_
        have hcard_erase : (idx.erase j).card = M₁ + M₂ := by
          rw [Finset.card_erase_of_mem hj, hcard]; omega
        exact (Finset.sum_le_sum fun k _ ↦ hlin k).trans_eq (by simp [hcard_erase])
      dsimp only [Function.comp_def]
      omega
    exact Polynomial.natDegree_mul_le.trans (by
      rw [Polynomial.natDegree_C, zero_add]; exact hsum_deg)
  · refine (Polynomial.natDegree_prod_le idx _).trans ?_
    exact (Finset.sum_le_sum fun j _ ↦ hlin j).trans_eq (by simp [hcard, M₁, M₂])
  · rw [Finset.prod_ne_zero_iff]
    intro j _ h0
    have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) h0
    simp at hcoeff
  · intro x _
    dsimp [Q]; rw [Polynomial.eval_prod]
    exact Finset.prod_pos fun j _ ↦ by
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      linarith [Real.exp_pos ((j : ℝ) * τ)]
  · intro x hx
    dsimp [P, Q, stengerRational]
    rw [Polynomial.eval_mul, Polynomial.eval_C,
      show Polynomial.eval x (∑ j ∈ idx, Polynomial.C (Real.exp (β * (j : ℝ) * τ)) * Polynomial.X *
          ∏ k ∈ idx.erase j, (Polynomial.X + Polynomial.C (Real.exp ((k : ℝ) * τ)))) =
        ∑ j ∈ idx, Polynomial.eval x (Polynomial.C (Real.exp (β * (j : ℝ) * τ)) * Polynomial.X *
          ∏ k ∈ idx.erase j, (Polynomial.X + Polynomial.C (Real.exp ((k : ℝ) * τ)))) from
        map_sum (Polynomial.evalRingHom x) _ _,
      mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_prod, Polynomial.eval_prod]
    have hprod_split : (∏ k ∈ idx, (Polynomial.X + Polynomial.C (Real.exp ((k : ℝ) * τ))).eval x) =
        (x + Real.exp ((j : ℝ) * τ)) *
          ∏ k ∈ idx.erase j, (Polynomial.X + Polynomial.C (Real.exp ((k : ℝ) * τ))).eval x := by
      rw [← Finset.mul_prod_erase idx _ hj]; simp
    have hprod_erase_ne :
        (∏ k ∈ idx.erase j,
          (Polynomial.X + Polynomial.C (Real.exp ((k : ℝ) * τ))).eval x) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      linarith [Real.exp_pos ((k : ℝ) * τ)]
    rw [hprod_split, add_comm (Real.exp ((j : ℝ) * τ)) x,
      mul_div_mul_right _ _ hprod_erase_ne, mul_div_assoc]
  · intro j hj
    dsimp [Q]; rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hj (by simp [τ])

end ClusteredTheorem

/-! ### 5. Concrete Parameter Witnesses -/

section Witness

private lemma log_two_le_pi_div_two : Real.log 2 ≤ Real.pi / 2 := by
  have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hlog1 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp two_pos).mpr h2e
  linarith [Real.two_le_pi]

private lemma sqrt_half_pi_div_two :
    Real.sqrt (2 * Real.pi * (Real.pi / 2) * (1 / 2) * (1 - 1 / 2 : ℝ) * ((1 : ℕ) : ℝ)) =
      Real.pi / 2 := by
  have heq : 2 * Real.pi * (Real.pi / 2) * (1 / 2) * (1 - 1 / 2 : ℝ) * ((1 : ℕ) : ℝ) =
      (Real.pi / 2) ^ 2 := by ring
  rw [heq, Real.sqrt_sq (by positivity)]

/-- Concrete nontrivial witness for `Approximation.abs_rpow_sub_stengerRational_le` at
$\beta = 1/2$, $d = \pi/2$, $n = 1$: the rational approximant of type at most $(4, 4)$ achieves
uniform error at most $C_{1/2, \pi/2}\, e^{-\pi/2}$ on $[0, 1]$, while vanishing at $0$ and
taking a strictly positive value at $1$. -/
theorem stengerRational_witness :
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      |x ^ (1 / 2 : ℝ) - stengerRational (1 / 2) (Real.pi / 2) 1 x| ≤
        stengerConst (1 / 2) (Real.pi / 2) * Real.exp (-(Real.pi / 2))) ∧
      stengerRational (1 / 2) (Real.pi / 2) 1 0 = 0 ∧
      0 < stengerRational (1 / 2) (Real.pi / 2) 1 1 := by
  refine ⟨fun x hx ↦ ?_, stengerRational_zero _ _ _, ?_⟩
  · have hb := abs_rpow_sub_stengerRational_le (β := 1 / 2) (d := Real.pi / 2) (n := 1)
      (by norm_num) (by norm_num) (by positivity) (by linarith [Real.pi_pos]) Nat.one_pos
      (sqrt_half_pi_div_two.symm ▸ log_two_le_pi_div_two) hx.1 hx.2
    rw [sqrt_half_pi_div_two] at hb
    exact hb
  · rw [stengerRational]
    have hsin : 0 < Real.sin (Real.pi * (1 / 2)) := by
      rw [mul_one_div, Real.sin_pi_div_two]; norm_num
    have hτ : 0 < stengerStep (1 / 2) (Real.pi / 2) 1 :=
      stengerStep_pos (by norm_num) (by norm_num) (by positivity) Nat.one_pos
    have hne : (Finset.Icc (-(stengerM1 (1 / 2) (Real.pi / 2) 1 : ℤ))
        (stengerM2 (1 / 2) (Real.pi / 2) 1 : ℤ)).Nonempty :=
      ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hsum_pos : 0 < ∑ j ∈ Finset.Icc (-(stengerM1 (1 / 2) (Real.pi / 2) 1 : ℤ))
        (stengerM2 (1 / 2) (Real.pi / 2) 1 : ℤ),
        Real.exp ((1 / 2 : ℝ) * (j : ℝ) * stengerStep (1 / 2) (Real.pi / 2) 1) *
          (1 / (Real.exp ((j : ℝ) * stengerStep (1 / 2) (Real.pi / 2) 1) + 1)) := by
      refine Finset.sum_pos (fun j _ ↦ ?_) hne
      positivity
    positivity

end Witness

end Approximation
