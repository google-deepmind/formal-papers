/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Quadrature.SincQuadrature

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.NumericalAnalysis.Approximation.TrapezoidalQuadrature

/-!
# Exponential Convergence of the Periodic Analytic Trapezoidal Rule

This module develops the periodic trapezoidal quadrature rule on $[0, 2\pi]$ for $2\pi$-periodic
complex functions analytic on an open horizontal strip $\mathcal{D}_a = \{z \in \mathbb{C} :
|\mathrm{Im}\, z| < a\}$ ($a > 0$) and bounded by $M \ge 0$ on $\mathcal{D}_a$, establishing the
classical exponential error bound (Trefethen & Weideman, *SIAM Review* 56(3) (2014), 385–458,
Theorem 3.2):
$$\left\|I_N(F) - \int_0^{2\pi} F(x)\,\mathrm{d}x\right\| \le \frac{4\pi M}{e^{a N} - 1},
  \qquad I_N(F) = \frac{2\pi}{N}\sum_{k=1}^{N} F\!\left(\frac{2\pi k}{N}\right).$$
All definitions and theorems in this module are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Quadrature.periodicTrapezoidalSum`, `Quadrature.periodicTrapezoidalSumReal`: $N$-point periodic
  trapezoidal quadrature sums on $[0, 2\pi]$ for complex- and real-valued functions.

## Main results

- `Quadrature.periodicTrapezoidalSum_eq_sum_fin` and algebraic / real-part / congruence API lemmas.
- `Quadrature.norm_periodicTrapezoidalSum_sub_integral_le`: complex periodic analytic trapezoidal
  quadrature error bound $4\pi M / (e^{a N} - 1)$ for $N \ge 1$.
- `Quadrature.abs_periodicTrapezoidalSum_sub_integral_re_le`,
  `Quadrature.abs_periodicTrapezoidalSum_sub_integral_re_neg_pi_pi_le`: real-part specializations
  over $[0, 2\pi]$ and $[-\pi, \pi]$.
- Positive witnesses: `Quadrature.periodicTrapezoidalSum_cos_eq_zero`,
  `Quadrature.norm_periodicTrapezoidalSum_cos_sub_integral_le`,
  `Quadrature.periodic_inv_two_add_cos`, `Quadrature.differentiableOn_inv_two_add_cos`,
  `Quadrature.norm_inv_two_add_cos_le`,
  `Quadrature.abs_periodicTrapezoidalSumReal_inv_two_add_cos_sub_integral_le`.
- Negative counterexample witnesses: `Quadrature.periodic_abs_sin_half_re`,
  `Quadrature.norm_abs_sin_half_re_le_one`, `Quadrature.not_differentiableOn_abs_sin_half_re`,
  `Quadrature.periodicTrapezoidalSum_abs_sin_half_re_counterexample`,
  `Quadrature.not_periodic_sin_half`, and
  `Quadrature.periodicTrapezoidalSum_sin_half_counterexample`.
- Optimality of the constant $4\pi$: `Quadrature.periodicTrapezoidalSum_constant_optimal`.

## References

- L. N. Trefethen and J. A. C. Weideman, *The Exponentially Convergent Trapezoidal Rule*,
  SIAM Review **56** (2014), no. 3, 385–458, Theorem 3.2. `doi:10.1137/130932132`.
- L. N. Trefethen, *Approximation Theory and Approximation Practice, Extended Edition*,
  SIAM, 2019. `doi:10.1137/1.9781611975949`, `ISBN 9781611975932`.
- P. J. Davis and P. Rabinowitz, *Methods of Numerical Integration*,
  Academic Press, 1984. `doi:10.1016/c2013-0-10566-1`, `ISBN 9780122063602`.
-/

public section

noncomputable section

namespace Quadrature

open Complex Filter MeasureTheory Set intervalIntegral
open scoped Interval Topology Real

/-! ### Periodic trapezoidal quadrature sums and basic API -/

/-- Complex $N$-point periodic trapezoidal quadrature sum on $[0, 2\pi]$:
$I_N(F) = \frac{2\pi}{N} \sum_{k=1}^{N} F(2\pi k / N)$. -/
@[expose] def periodicTrapezoidalSum (F : ℂ → ℂ) (N : ℕ) : ℂ :=
  ((2 * Real.pi / N : ℝ) : ℂ) * ∑ k ∈ Finset.Icc 1 N, F ((2 * Real.pi * k / N : ℝ) : ℂ)

/-- Real $N$-point periodic trapezoidal quadrature sum on $[0, 2\pi]$:
$I_N(f) = \frac{2\pi}{N} \sum_{k=1}^{N} f(2\pi k / N)$. -/
@[expose] def periodicTrapezoidalSumReal (f : ℝ → ℝ) (N : ℕ) : ℝ :=
  (2 * Real.pi / N : ℝ) * ∑ k ∈ Finset.Icc 1 N, f (2 * Real.pi * k / N)

/-- Defining formula for `Quadrature.periodicTrapezoidalSum`. -/
theorem periodicTrapezoidalSum_def (F : ℂ → ℂ) (N : ℕ) :
    periodicTrapezoidalSum F N =
      ((2 * Real.pi / N : ℝ) : ℂ) * ∑ k ∈ Finset.Icc 1 N, F ((2 * Real.pi * k / N : ℝ) : ℂ) :=
  rfl

/-- Defining formula for `Quadrature.periodicTrapezoidalSumReal`. -/
theorem periodicTrapezoidalSumReal_def (f : ℝ → ℝ) (N : ℕ) :
    periodicTrapezoidalSumReal f N =
      (2 * Real.pi / N : ℝ) * ∑ k ∈ Finset.Icc 1 N, f (2 * Real.pi * k / N) := rfl

@[simp, grind =] theorem periodicTrapezoidalSum_zero_right (F : ℂ → ℂ) :
    periodicTrapezoidalSum F 0 = 0 := by
  simp [periodicTrapezoidalSum_def]

@[simp, grind =] theorem periodicTrapezoidalSum_zero_left (N : ℕ) :
    periodicTrapezoidalSum (fun _ ↦ 0) N = 0 := by
  simp [periodicTrapezoidalSum_def]

@[simp, grind =] theorem periodicTrapezoidalSumReal_zero_right (f : ℝ → ℝ) :
    periodicTrapezoidalSumReal f 0 = 0 := by
  simp [periodicTrapezoidalSumReal_def]

@[simp, grind =] theorem periodicTrapezoidalSumReal_zero_left (N : ℕ) :
    periodicTrapezoidalSumReal (fun _ ↦ 0) N = 0 := by
  simp [periodicTrapezoidalSumReal_def]

@[simp, grind =] theorem re_periodicTrapezoidalSum (F : ℂ → ℂ) (N : ℕ) :
    (periodicTrapezoidalSum F N).re = periodicTrapezoidalSumReal (fun x ↦ (F x).re) N := by
  rw [periodicTrapezoidalSum_def, periodicTrapezoidalSumReal_def, Complex.re_ofReal_mul,
    Complex.re_sum]

@[simp] theorem periodicTrapezoidalSum_add (F₁ F₂ : ℂ → ℂ) (N : ℕ) :
    periodicTrapezoidalSum (fun z ↦ F₁ z + F₂ z) N =
      periodicTrapezoidalSum F₁ N + periodicTrapezoidalSum F₂ N := by
  simp [periodicTrapezoidalSum_def, Finset.sum_add_distrib, mul_add]

@[simp] theorem periodicTrapezoidalSum_smul (c : ℂ) (F : ℂ → ℂ) (N : ℕ) :
    periodicTrapezoidalSum (fun z ↦ c * F z) N = c * periodicTrapezoidalSum F N := by
  simp only [periodicTrapezoidalSum_def, ← Finset.mul_sum]; ring

@[simp] theorem periodicTrapezoidalSumReal_add (f₁ f₂ : ℝ → ℝ) (N : ℕ) :
    periodicTrapezoidalSumReal (fun x ↦ f₁ x + f₂ x) N =
      periodicTrapezoidalSumReal f₁ N + periodicTrapezoidalSumReal f₂ N := by
  simp [periodicTrapezoidalSumReal_def, Finset.sum_add_distrib, mul_add]

@[simp] theorem periodicTrapezoidalSumReal_smul (c : ℝ) (f : ℝ → ℝ) (N : ℕ) :
    periodicTrapezoidalSumReal (fun x ↦ c * f x) N = c * periodicTrapezoidalSumReal f N := by
  simp only [periodicTrapezoidalSumReal_def, ← Finset.mul_sum]; ring

/-- Congruence for `Quadrature.periodicTrapezoidalSum` on the nodes `2 * π * k / N`
(`1 ≤ k ≤ N`). -/
theorem periodicTrapezoidalSum_congr {F₁ F₂ : ℂ → ℂ} {N : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 N, F₁ ((2 * Real.pi * k / N : ℝ) : ℂ) =
      F₂ ((2 * Real.pi * k / N : ℝ) : ℂ)) :
    periodicTrapezoidalSum F₁ N = periodicTrapezoidalSum F₂ N := by
  rw [periodicTrapezoidalSum_def, periodicTrapezoidalSum_def, Finset.sum_congr rfl h]

/-- Congruence for `Quadrature.periodicTrapezoidalSumReal` on the nodes `2 * π * k / N`
(`1 ≤ k ≤ N`). -/
theorem periodicTrapezoidalSumReal_congr {f₁ f₂ : ℝ → ℝ} {N : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 N, f₁ (2 * Real.pi * k / N) = f₂ (2 * Real.pi * k / N)) :
    periodicTrapezoidalSumReal f₁ N = periodicTrapezoidalSumReal f₂ N := by
  rw [periodicTrapezoidalSumReal_def, periodicTrapezoidalSumReal_def, Finset.sum_congr rfl h]

/-- For any $2\pi$-periodic function `F : ℂ → ℂ` and `0 < N`, reindexing the terminal node $k = N$
to $j = 0$ expresses `periodicTrapezoidalSum F N` as a sum over `Fin N`. -/
theorem periodicTrapezoidalSum_eq_sum_fin {F : ℂ → ℂ} {N : ℕ}
    (hper : Function.Periodic F (2 * Real.pi : ℂ)) (hN : 0 < N) :
    periodicTrapezoidalSum F N =
      ((2 * Real.pi / N : ℝ) : ℂ) * ∑ j : Fin N, F ((2 * Real.pi * j / N : ℝ) : ℂ) := by
  rw [periodicTrapezoidalSum_def]
  congr 1
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hIcc : Finset.Icc 1 N = insert N (Finset.Ico 1 N) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hnot : N ∉ Finset.Ico 1 N := by simp
  have h_top : F ((2 * Real.pi * (N : ℝ) / (N : ℝ) : ℝ) : ℂ) =
      F ((2 * Real.pi * (0 : ℕ) / (N : ℝ) : ℝ) : ℂ) := by
    rw [mul_div_cancel_right₀ _ hN_ne, Nat.cast_zero, mul_zero, zero_div, ofReal_zero]
    simpa [zero_add] using hper 0
  rw [hIcc, Finset.sum_insert hnot, h_top,
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ F ((2 * Real.pi * k / N : ℝ) : ℂ)) N]
  have hrange : Finset.range N = insert 0 (Finset.Ico 1 N) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0not : 0 ∉ Finset.Ico 1 N := by simp
  rw [hrange, Finset.sum_insert h0not]

/-! ### Exponential decay of Fourier coefficients on horizontal analytic strips -/

section StripFourier

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma abs_le_of_mem_uIcc_zero {c s : ℝ} (hs : s ∈ uIcc 0 c) : |s| ≤ |c| := by
  rcases le_total 0 c with hc0 | hc0
  · rw [uIcc_of_le hc0] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg hc0]; exact hs.2
  · rw [uIcc_of_ge hc0] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos hc0]; linarith [hs.1]

private lemma periodic_ofReal_comp {F : ℂ → ℂ} (hper : Function.Periodic F (2 * Real.pi : ℂ)) :
    Function.Periodic (fun x : ℝ ↦ F (x : ℂ)) (2 * Real.pi) := fun x ↦ by
  simpa [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] using hper (x : ℂ)

private lemma continuous_ofReal_comp {F : ℂ → ℂ} {a : ℝ} (ha : 0 < a)
    (hdiff : DifferentiableOn ℂ F (openStrip a)) :
    Continuous (fun x : ℝ ↦ F (x : ℂ)) :=
  hdiff.continuousOn.comp_continuous Complex.continuous_ofReal fun x ↦ by
    simp [mem_openStrip_iff, ha]

private def liftPeriodicStrip (F : ℂ → ℂ) {a : ℝ} (ha : 0 < a)
    (hper : Function.Periodic F (2 * Real.pi : ℂ))
    (hdiff : DifferentiableOn ℂ F (openStrip a)) : C(AddCircle (2 * Real.pi), ℂ) :=
  ⟨(periodic_ofReal_comp hper).lift,
    continuous_coinduced_dom.mpr (continuous_ofReal_comp ha hdiff)⟩

private lemma fourierCoeff_liftPeriodicStrip_eq (F : ℂ → ℂ) {a : ℝ} (ha : 0 < a)
    (hper : Function.Periodic F (2 * Real.pi : ℂ))
    (hdiff : DifferentiableOn ℂ F (openStrip a)) (n : ℤ) :
    AddCircle.fourierCoeff (liftPeriodicStrip F ha hper hdiff) n =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ x in (0 : ℝ)..2 * Real.pi, F (x : ℂ) * Complex.exp (-Complex.I * n * (x : ℂ)) := by
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ n 0, zero_add, Complex.real_smul, one_div,
    ofReal_inv, ofReal_mul, ofReal_ofNat]
  congr 1
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x _ ↦ ?_)
  rw [smul_eq_mul, AddCircle.fourier_coe_apply]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
        -Complex.I * (n : ℂ) * (x : ℂ) := by
    push_cast; field_simp [hpi]
  have h_lift : (liftPeriodicStrip F ha hper hdiff) (x : AddCircle (2 * Real.pi)) = F (x : ℂ) :=
    rfl
  rw [hexp, h_lift, mul_comm]

private lemma norm_fourierCoeff_liftPeriodicStrip_le_substrip {F : ℂ → ℂ} {a M b : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (hb0 : 0 < b) (hba : b < a)
    (hper : Function.Periodic F (2 * Real.pi : ℂ))
    (hdiff : DifferentiableOn ℂ F (openStrip a))
    (hbound : ∀ z ∈ openStrip a, ‖F z‖ ≤ M) (n : ℤ) :
    ‖AddCircle.fourierCoeff (liftPeriodicStrip F ha hper hdiff) n‖ ≤
      M * Real.exp (-b * |(n : ℝ)|) := by
  -- Step 1: Shift contour horizontally to `Im z = y` inside `openStrip a` via Cauchy's theorem.
  let y : ℝ := if 0 ≤ n then -b else b
  have hy_abs : |y| = b := by
    by_cases hn : 0 ≤ n <;> simp [y, hn, abs_of_pos hb0]
  let H : ℂ → ℂ := fun z ↦ F z * Complex.exp (-Complex.I * (n : ℂ) * z)
  have hrect_sub : ([[(0 : ℝ), 2 * Real.pi]] ×ℂ [[(0 : ℝ), y]]) ⊆ openStrip a := by
    intro w hw
    rw [mem_openStrip_iff]
    exact (abs_le_of_mem_uIcc_zero hw.2).trans_lt (hy_abs.symm ▸ hba)
  have hH_diff : DifferentiableOn ℂ H ([[(0 : ℝ), 2 * Real.pi]] ×ℂ [[(0 : ℝ), y]]) :=
    (hdiff.mono hrect_sub).mul (by fun_prop)
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H
    (0 : ℂ) (((2 * Real.pi : ℝ) : ℂ) + (y : ℂ) * Complex.I) (by simpa using hH_diff)
  -- Step 2: Cancel the two vertical sides using `2π`-periodicity of `H`.
  have h_vert : ∀ s : ℝ, H (((2 * Real.pi : ℝ) : ℂ) + s * Complex.I) = H (s * Complex.I) :=
    fun s ↦ by
      dsimp [H]
      have hF_shift : F (((2 * Real.pi : ℝ) : ℂ) + s * Complex.I) = F (s * Complex.I) := by
        simpa [add_comm, Complex.ofReal_mul, Complex.ofReal_ofNat] using hper (s * Complex.I)
      have hexp_shift :
          Complex.exp (-Complex.I * (n : ℂ) * (((2 * Real.pi : ℝ) : ℂ) + s * Complex.I)) =
            Complex.exp (-Complex.I * (n : ℂ) * (s * Complex.I)) := by
        rw [show -Complex.I * (n : ℂ) * (((2 * Real.pi : ℝ) : ℂ) + s * Complex.I) =
            (-Complex.I * (n : ℂ) * (s * Complex.I)) + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
          by push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hF_shift, hexp_shift]
  have h_vert_int :
      (∫ s : ℝ in (0 : ℝ)..y, H (((2 * Real.pi : ℝ) : ℂ) + s * Complex.I)) =
        ∫ s : ℝ in (0 : ℝ)..y, H (s * Complex.I) :=
    intervalIntegral.integral_congr fun s _ ↦ h_vert s
  simp only [zero_re, zero_im, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
    I_re, I_im, mul_zero, mul_one, sub_self, add_zero, zero_add, ofReal_zero, zero_mul,
    smul_eq_mul] at hcauchy
  have h_horiz :
      (∫ x : ℝ in (0 : ℝ)..2 * Real.pi, H (x : ℂ)) =
        ∫ x : ℝ in (0 : ℝ)..2 * Real.pi, H ((x : ℂ) + (y : ℂ) * Complex.I) := by
    linear_combination hcauchy - Complex.I * h_vert_int
  -- Step 3: Bound the shifted horizontal integral by `2π M exp (-b |n|)`.
  have h_int_bound :
      ‖∫ x : ℝ in (0 : ℝ)..2 * Real.pi, H ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        (M * Real.exp (-b * |(n : ℝ)|)) * |2 * Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ ?_
    have hz_mem : (x : ℂ) + (y : ℂ) * Complex.I ∈ openStrip a := by
      rw [mem_openStrip_iff]
      simpa [hy_abs] using hba
    have hF_le : ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M := hbound _ hz_mem
    have hre_ny : (-Complex.I * (n : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)).re = -b * |(n : ℝ)| := by
      simp only [mul_re, neg_re, I_re, zero_mul, neg_zero, intCast_re, neg_im, I_im, intCast_im,
        sub_zero, add_re, ofReal_re, mul_im, ofReal_im, mul_one, add_zero, add_im, zero_add]
      by_cases hn : 0 ≤ n
      · have hn' : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        simp only [y, hn, ↓reduceIte, abs_of_nonneg hn']; ring
      · have hn' : (n : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hn
        simp only [y, hn, ↓reduceIte, abs_of_neg hn']; ring
    have hexp_norm :
        ‖Complex.exp (-Complex.I * (n : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))‖ =
          Real.exp (-b * |(n : ℝ)|) := by
      rw [Complex.norm_exp, hre_ny]
    dsimp [H]
    rw [norm_mul]
    exact mul_le_mul hF_le hexp_norm.le (norm_nonneg _) hM
  rw [fourierCoeff_liftPeriodicStrip_eq F ha hper hdiff n]
  change ‖(2 * Real.pi : ℂ)⁻¹ * ∫ x in (0 : ℝ)..2 * Real.pi, H (x : ℂ)‖ ≤ _
  rw [h_horiz, norm_mul, norm_inv,
    show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le]
  have h_abs_2pi : |2 * Real.pi - 0| = 2 * Real.pi := by
    rw [sub_zero, abs_of_pos Real.two_pi_pos]
  rw [h_abs_2pi] at h_int_bound
  calc
    (2 * Real.pi)⁻¹ * ‖∫ x in (0 : ℝ)..2 * Real.pi, H ((x : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ (2 * Real.pi)⁻¹ * (M * Real.exp (-b * |(n : ℝ)|) * (2 * Real.pi)) :=
      mul_le_mul_of_nonneg_left h_int_bound (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = M * Real.exp (-b * |(n : ℝ)|) := by
      field_simp [Real.two_pi_pos.ne']

private lemma norm_fourierCoeff_liftPeriodicStrip_le {F : ℂ → ℂ} {a M : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (hper : Function.Periodic F (2 * Real.pi : ℂ))
    (hdiff : DifferentiableOn ℂ F (openStrip a))
    (hbound : ∀ z ∈ openStrip a, ‖F z‖ ≤ M) (n : ℤ) :
    ‖AddCircle.fourierCoeff (liftPeriodicStrip F ha hper hdiff) n‖ ≤
      M * Real.exp (-a * |(n : ℝ)|) := by
  have hlim : Tendsto (fun b : ℝ ↦ M * Real.exp (-b * |(n : ℝ)|)) (𝓝[<] a)
      (𝓝 (M * Real.exp (-a * |(n : ℝ)|))) :=
    ((by fun_prop : Continuous fun b : ℝ ↦ M * Real.exp (-b * |(n : ℝ)|)).tendsto a).mono_left
      nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT ha] with b hb
  exact norm_fourierCoeff_liftPeriodicStrip_le_substrip ha hM hb.1 hb.2 hper hdiff hbound n

private lemma summable_fourierCoeff_liftPeriodicStrip {F : ℂ → ℂ} {a M : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (hper : Function.Periodic F (2 * Real.pi : ℂ))
    (hdiff : DifferentiableOn ℂ F (openStrip a))
    (hbound : ∀ z ∈ openStrip a, ‖F z‖ ≤ M) :
    Summable (AddCircle.fourierCoeff (liftPeriodicStrip F ha hper hdiff)) := by
  let q : ℝ := Real.exp (-a)
  have hq_nonneg : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have hgeom : Summable (fun j : ℕ ↦ M * q ^ j) :=
    (summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left M
  refine Summable.of_norm (Summable.of_nat_of_neg_add_one ?_ ?_)
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
    refine (norm_fourierCoeff_liftPeriodicStrip_le ha hM hper hdiff hbound n).trans_eq ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n), ← Real.exp_natCast_mul]
    congr 2; ring
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hgeom.mul_right q)
    refine (norm_fourierCoeff_liftPeriodicStrip_le ha hM hper hdiff hbound
      (-((n : ℤ) + 1))).trans_eq ?_
    have hn_pos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    rw [Int.cast_neg, abs_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
      abs_of_nonneg hn_pos, mul_assoc, ← pow_succ, ← Real.exp_natCast_mul]
    congr 2; push_cast; ring

end StripFourier

/-! ### Exponential error bound for periodic analytic trapezoidal quadrature -/

section MainTheorems

local instance instFactTwoPiPos' : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma norm_tsum_signed_tail_le {c : ℤ → ℂ} {a M : ℝ} {N : ℕ}
    (ha : 0 < a) (hN : 0 < N)
    (h_norm_c : ∀ k : ℤ, ‖c k‖ ≤ 2 * Real.pi * M * Real.exp (-a * |(k : ℝ)| * (N : ℝ)))
    (hc_sum : Summable (fun m : ℤ ↦ c m)) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ‖∑' j : ℕ, c (s * ((j : ℤ) + 1))‖ ≤ 2 * Real.pi * M / (Real.exp (a * N) - 1) := by
  let q : ℝ := Real.exp (-a * (N : ℝ))
  have haN_pos : 0 < a * (N : ℝ) := mul_pos ha (Nat.cast_pos.mpr hN)
  have hq_nonneg : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h_geom_tail : HasSum (fun j : ℕ ↦ q ^ (j + 1)) (Real.exp (a * N) - 1)⁻¹ := by
    have hs_geom := (hasSum_geometric_of_lt_one hq_nonneg hq_lt).mul_left q
    have hrhs : q * (1 - q)⁻¹ = (Real.exp (a * N) - 1)⁻¹ := by
      have hexp_gt : 1 < Real.exp (a * (N : ℝ)) := Real.one_lt_exp_iff.mpr haN_pos
      have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq_lt.ne'
      have hexp_sub : Real.exp (a * (N : ℝ)) - 1 ≠ 0 := sub_ne_zero.mpr hexp_gt.ne'
      have hq_inv : q = (Real.exp (a * (N : ℝ)))⁻¹ := by
        dsimp [q]; rw [← Real.exp_neg, neg_mul]
      rw [hq_inv]
      field_simp [h1q, hexp_sub, (Real.exp_pos _).ne']
    rw [hrhs] at hs_geom
    exact hs_geom.congr_fun fun j ↦ by rw [pow_succ']
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> decide
  have hinj : Function.Injective (fun j : ℕ ↦ s * ((j : ℤ) + 1)) :=
    (mul_right_injective₀ hs_ne).comp ((add_left_injective 1).comp Nat.cast_injective)
  have h_branch_sum : Summable (fun j : ℕ ↦ c (s * ((j : ℤ) + 1))) :=
    hc_sum.comp_injective hinj
  have h_abs_s : |(s : ℝ)| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h_le : ∀ j : ℕ, ‖c (s * ((j : ℤ) + 1))‖ ≤ (2 * Real.pi * M) * q ^ (j + 1) := fun j ↦ by
    refine (h_norm_c (s * ((j : ℤ) + 1))).trans_eq ?_
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
    rw [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one, abs_mul, h_abs_s, one_mul,
      abs_of_nonneg hj_nn]
    dsimp [q]
    rw [← Real.exp_natCast_mul]
    congr 2; push_cast; ring
  exact (norm_tsum_le_tsum_norm h_branch_sum.norm).trans
    (((Summable.tsum_le_tsum h_le h_branch_sum.norm (h_geom_tail.summable.mul_left _)).trans_eq
      (by rw [tsum_mul_left, h_geom_tail.tsum_eq, div_eq_mul_inv])))

/-- **Exponential convergence of the periodic analytic trapezoidal rule** on $[0, 2\pi]$:
if $F : \mathbb{C} \to \mathbb{C}$ is $2\pi$-periodic, holomorphic on the open horizontal strip
$\mathcal{D}_a$ ($a > 0$), and satisfies $\|F(z)\| \le M$ on $\mathcal{D}_a$, then for every
$N \ge 1$,
$$\left\|I_N(F) - \int_0^{2\pi} F(x)\,\mathrm{d}x\right\| \le \frac{4\pi M}{e^{a N} - 1}.$$ -/
theorem norm_periodicTrapezoidalSum_sub_integral_le {a M : ℝ} {N : ℕ} {F : ℂ → ℂ}
    (ha : 0 < a) (hM : 0 ≤ M) (hN : 1 ≤ N)
    (hper : Function.Periodic F (2 * Real.pi : ℂ))
    (hdiff : DifferentiableOn ℂ F (openStrip a))
    (hbound : ∀ z ∈ openStrip a, ‖F z‖ ≤ M) :
    ‖periodicTrapezoidalSum F N - ∫ x in (0 : ℝ)..2 * Real.pi, F x‖ ≤
      4 * Real.pi * M / (Real.exp (a * N) - 1) := by
  -- Step 1: Expand `F` at each quadrature node via its absolutely convergent Fourier series.
  have hN_pos : 0 < N := hN
  have hN_neC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  let g := liftPeriodicStrip F ha hper hdiff
  have hsum_coeff := summable_fourierCoeff_liftPeriodicStrip ha hM hper hdiff hbound
  have h_pt : ∀ j : Fin N,
      HasSum (fun n : ℤ ↦ AddCircle.fourierCoeff g n *
        AddCircle.fourier n ((2 * Real.pi * j / N : ℝ) : AddCircle (2 * Real.pi)))
        (F ((2 * Real.pi * j / N : ℝ) : ℂ)) := fun j ↦ by
    simpa [g, liftPeriodicStrip, smul_eq_mul] using
      AddCircle.hasSum_fourier_series_apply_of_summable hsum_coeff
        ((2 * Real.pi * j / N : ℝ) : AddCircle (2 * Real.pi))
  -- Step 2: Sum over `Fin N` and apply discrete root-of-unity orthogonality (`N ∣ n`).
  have h_fin_sum :
      HasSum (fun n : ℤ ↦ AddCircle.fourierCoeff g n *
        ∑ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (j : ℂ) / (N : ℂ)))
        (∑ j : Fin N, F ((2 * Real.pi * j / N : ℝ) : ℂ)) := by
    have hs := hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) ↦ h_pt j
    refine hs.congr_fun fun n ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [AddCircle.fourier_coe_apply]
    have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
    congr 1
    push_cast
    field_simp [h2pi_ne]
  have h_quad_hasSum :
      HasSum (fun n : ℤ ↦ if (N : ℤ) ∣ n then (2 * Real.pi : ℂ) * AddCircle.fourierCoeff g n else 0)
        (periodicTrapezoidalSum F N) := by
    have hs := h_fin_sum.mul_left ((2 * Real.pi / N : ℝ) : ℂ)
    rw [← periodicTrapezoidalSum_eq_sum_fin hper hN_pos] at hs
    refine hs.congr_fun fun n ↦ ?_
    rw [Complex.sum_exp_two_pi_I_mul_div_eq hN_pos n]
    split_ifs with hdvd
    · push_cast; field_simp [hN_neC]
    · simp
  -- Step 3: Reindex to multiples `m * N` and isolate the `m = 0` integral term.
  let φ : ℤ → ℤ := fun m ↦ m * (N : ℤ)
  have hφ_inj : Function.Injective φ := fun m₁ m₂ hm ↦
    mul_right_cancel₀ (Int.natCast_ne_zero.mpr hN_pos.ne') hm
  have hφ_zero : ∀ n : ℤ, n ∉ Set.range φ →
      (if (N : ℤ) ∣ n then (2 * Real.pi : ℂ) * AddCircle.fourierCoeff g n else 0) = 0 := fun n hn ↦
    ite_eq_right fun ⟨m, hm⟩ ↦ hn ⟨m, by dsimp [φ]; linarith⟩
  let c : ℤ → ℂ := fun m ↦ (2 * Real.pi : ℂ) * AddCircle.fourierCoeff g (m * (N : ℤ))
  have hc_hasSum : HasSum c (periodicTrapezoidalSum F N) := by
    refine ((hφ_inj.hasSum_iff hφ_zero).mpr h_quad_hasSum).congr_fun fun m ↦ ?_
    simp [c, φ]
  have hc0 : c 0 = ∫ x in (0 : ℝ)..2 * Real.pi, F x := by
    dsimp [c]
    rw [zero_mul, fourierCoeff_liftPeriodicStrip_eq]
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
    rw [← mul_assoc, mul_inv_cancel₀ h2pi_ne, one_mul]
  have hc_pos : Summable (fun j : ℕ ↦ c ((j : ℤ) + 1)) :=
    hc_hasSum.summable.comp_injective ((add_left_injective 1).comp Nat.cast_injective)
  have hc_neg : Summable (fun j : ℕ ↦ c (-((j : ℤ) + 1))) :=
    hc_hasSum.summable.comp_injective
      ((neg_injective.comp (add_left_injective 1)).comp Nat.cast_injective)
  have herr_eq : periodicTrapezoidalSum F N - ∫ x in (0 : ℝ)..2 * Real.pi, F x =
      (∑' j : ℕ, c (1 * ((j : ℤ) + 1))) + ∑' j : ℕ, c ((-1) * ((j : ℤ) + 1)) := by
    simp only [one_mul, neg_mul]
    rw [← hc_hasSum.tsum_eq, ← hc0, tsum_of_add_one_of_neg_add_one hc_pos hc_neg]
    ring
  -- Step 4: Bound both geometric tails using strip Fourier decay via `norm_tsum_signed_tail_le`.
  have h_norm_c : ∀ k : ℤ, ‖c k‖ ≤ 2 * Real.pi * M * Real.exp (-a * |(k : ℝ)| * (N : ℝ)) :=
    fun k ↦ by
      dsimp [c]
      rw [norm_mul, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le]
      refine (mul_le_mul_of_nonneg_left
        (norm_fourierCoeff_liftPeriodicStrip_le ha hM hper hdiff hbound (k * (N : ℤ)))
        Real.two_pi_pos.le).trans_eq ?_
      rw [Int.cast_mul, Int.cast_natCast, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ)), ← mul_assoc,
        show -a * (|(k : ℝ)| * (N : ℝ)) = -a * |(k : ℝ)| * (N : ℝ) by ring]
  have hsum_pos_norm :=
    norm_tsum_signed_tail_le ha hN_pos h_norm_c hc_hasSum.summable 1 (Or.inl rfl)
  have hsum_neg_norm :=
    norm_tsum_signed_tail_le ha hN_pos h_norm_c hc_hasSum.summable (-1) (Or.inr rfl)
  -- Step 5: Combine both tails via the triangle inequality.
  rw [herr_eq]
  have h_tot :
      ‖(∑' j : ℕ, c (1 * ((j : ℤ) + 1))) + ∑' j : ℕ, c ((-1) * ((j : ℤ) + 1))‖ ≤
        (2 * Real.pi * M / (Real.exp (a * N) - 1)) +
          (2 * Real.pi * M / (Real.exp (a * N) - 1)) :=
    (norm_add_le _ _).trans (add_le_add hsum_pos_norm hsum_neg_norm)
  exact h_tot.trans_eq (by ring)

/-- **Real-slice exponential convergence of the periodic analytic trapezoidal rule** over
$[0, 2\pi]$. -/
theorem abs_periodicTrapezoidalSum_sub_integral_re_le {a M : ℝ} {N : ℕ} {F : ℂ → ℂ}
    (ha : 0 < a) (hM : 0 ≤ M) (hN : 1 ≤ N)
    (hper : Function.Periodic F (2 * Real.pi : ℂ))
    (hdiff : DifferentiableOn ℂ F (openStrip a))
    (hbound : ∀ z ∈ openStrip a, ‖F z‖ ≤ M) :
    |periodicTrapezoidalSumReal (fun x ↦ (F x).re) N -
        ∫ x in (0 : ℝ)..2 * Real.pi, (F x).re| ≤
      4 * Real.pi * M / (Real.exp (a * N) - 1) := by
  have hint : IntervalIntegrable (fun x : ℝ ↦ F x) volume 0 (2 * Real.pi) :=
    (continuous_ofReal_comp ha hdiff).intervalIntegrable 0 (2 * Real.pi)
  have hre_int : ∫ x in (0 : ℝ)..2 * Real.pi, (F x).re =
      (∫ x in (0 : ℝ)..2 * Real.pi, F x).re := by
    simpa using intervalIntegral.intervalIntegral_re hint
  rw [hre_int, ← re_periodicTrapezoidalSum, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans
    (norm_periodicTrapezoidalSum_sub_integral_le ha hM hN hper hdiff hbound)

/-- **Real-slice exponential convergence of the periodic analytic trapezoidal rule** over
$[-\pi, \pi]$. -/
theorem abs_periodicTrapezoidalSum_sub_integral_re_neg_pi_pi_le {a M : ℝ} {N : ℕ} {F : ℂ → ℂ}
    (ha : 0 < a) (hM : 0 ≤ M) (hN : 1 ≤ N)
    (hper : Function.Periodic F (2 * Real.pi : ℂ))
    (hdiff : DifferentiableOn ℂ F (openStrip a))
    (hbound : ∀ z ∈ openStrip a, ‖F z‖ ≤ M) :
    |periodicTrapezoidalSumReal (fun x ↦ (F x).re) N -
        ∫ x in (-Real.pi)..Real.pi, (F x).re| ≤
      4 * Real.pi * M / (Real.exp (a * N) - 1) := by
  have hper_re : Function.Periodic (fun x : ℝ ↦ (F x).re) (2 * Real.pi) := fun x ↦ by
    simpa [periodic_ofReal_comp hper x] using congr_arg Complex.re (periodic_ofReal_comp hper x)
  have hint_shift : ∫ x in (-Real.pi)..Real.pi, (F x).re =
      ∫ x in (0 : ℝ)..2 * Real.pi, (F x).re := by
    have h_eq := hper_re.intervalIntegral_add_eq (-Real.pi) 0
    rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at h_eq
  rw [hint_shift]
  exact abs_periodicTrapezoidalSum_sub_integral_re_le ha hM hN hper hdiff hbound

end MainTheorems

/-! ### Positive and negative witnesses -/

section Witnesses

/-- Exactness witness: for $N \ge 2$, `periodicTrapezoidalSum Complex.cos N = 0`. -/
theorem periodicTrapezoidalSum_cos_eq_zero {N : ℕ} (hN : 2 ≤ N) :
    periodicTrapezoidalSum Complex.cos N = 0 := by
  have hN_pos : 0 < N := by omega
  rw [periodicTrapezoidalSum_eq_sum_fin Complex.cos_periodic hN_pos]
  have hcos : ∀ j : Fin N, Complex.cos ((2 * Real.pi * j / N : ℝ) : ℂ) =
      (Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) * (j : ℂ) / (N : ℂ)) +
        Complex.exp (2 * Real.pi * Complex.I * (-1 : ℤ) * (j : ℂ) / (N : ℂ))) / 2 := fun j ↦ by
    rw [Complex.cos]
    congr 1
    congr 1 <;> congr 1 <;> push_cast <;> ring
  simp_rw [hcos, ← Finset.sum_div, Finset.sum_add_distrib,
    Complex.sum_exp_two_pi_I_mul_div_eq hN_pos 1,
    Complex.sum_exp_two_pi_I_mul_div_eq hN_pos (-1)]
  have hndvd1 : ¬ ((N : ℤ) ∣ (1 : ℤ)) := fun h ↦ by
    have := Int.le_of_dvd zero_lt_one h
    omega
  have hndvd_neg1 : ¬ ((N : ℤ) ∣ (-1 : ℤ)) := fun h ↦ by
    have := Int.le_of_dvd zero_lt_one (dvd_neg.mp h)
    omega
  simp [hndvd1, hndvd_neg1]

private lemma norm_cos_le_exp_abs_im (z : ℂ) :
    ‖Complex.cos z‖ ≤ (Real.exp |z.im| + Real.exp (-|z.im|)) / 2 := by
  have hsum_exp : Real.exp (-z.im) + Real.exp z.im = Real.exp |z.im| + Real.exp (-|z.im|) := by
    rcases le_total 0 z.im with h | h
    · rw [abs_of_nonneg h, add_comm]
    · simp [abs_of_nonpos h]
  rw [Complex.cos]
  calc
    ‖(Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)) / 2‖
        = ‖Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)‖ / 2 := by
      rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (z * Complex.I)‖ + ‖Complex.exp (-z * Complex.I)‖) / 2 := by
      gcongr; exact norm_add_le _ _
    _ = (Real.exp (-z.im) + Real.exp z.im) / 2 := by
      rw [Complex.norm_exp, Complex.norm_exp]; simp
    _ = (Real.exp |z.im| + Real.exp (-|z.im|)) / 2 := by rw [hsum_exp]

/-- Positive trigonometric witness: for any `0 < a` and `1 ≤ N`, `Complex.cos` satisfies the
exponential periodic trapezoidal error bound on `openStrip a` with `M = Real.exp a`. -/
theorem norm_periodicTrapezoidalSum_cos_sub_integral_le {a : ℝ} (ha : 0 < a) {N : ℕ}
    (hN : 1 ≤ N) :
    ‖periodicTrapezoidalSum Complex.cos N - ∫ x in (0 : ℝ)..2 * Real.pi, Complex.cos x‖ ≤
      4 * Real.pi * Real.exp a / (Real.exp (a * N) - 1) := by
  have hbound : ∀ z ∈ openStrip a, ‖Complex.cos z‖ ≤ Real.exp a := fun z hz ↦ by
    have him : |z.im| ≤ a := (mem_openStrip_iff.mp hz).le
    have h1 : Real.exp |z.im| ≤ Real.exp a := Real.exp_le_exp.mpr him
    have h2 : Real.exp (-|z.im|) ≤ Real.exp a :=
      Real.exp_le_exp.mpr (by linarith [abs_nonneg z.im])
    exact (norm_cos_le_exp_abs_im z).trans (by linarith)
  exact norm_periodicTrapezoidalSum_sub_integral_le ha (Real.exp_pos a).le hN
    Complex.cos_periodic Complex.differentiable_cos.differentiableOn hbound

/-- The function $z \mapsto (2 + \cos z)^{-1}$ is $2\pi$-periodic on $\mathbb{C}$. -/
theorem periodic_inv_two_add_cos :
    Function.Periodic (fun z : ℂ ↦ (2 + Complex.cos z)⁻¹) (2 * Real.pi : ℂ) := fun z ↦ by
  simp [Complex.cos_periodic z]

private lemma norm_cos_lt_three_halves_of_mem_openStrip {z : ℂ} (hz : z ∈ openStrip (1 / 2)) :
    ‖Complex.cos z‖ < 3 / 2 := by
  have him : |z.im| < 1 / 2 := mem_openStrip_iff.mp hz
  have hexp_half : Real.exp (1 / 2) < 2 := by
    have hsq : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_natCast_mul]
      norm_num
      exact Real.exp_one_lt_three.trans (by norm_num)
    nlinarith [Real.exp_pos (1 / 2)]
  have hexp_abs : Real.exp |z.im| < 2 := (Real.exp_strictMono him).trans hexp_half
  have hexp_neg_abs : Real.exp (-|z.im|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [abs_nonneg z.im])
  exact (norm_cos_le_exp_abs_im z).trans_lt (by linarith)

private lemma half_le_norm_two_add_cos {z : ℂ} (hz : z ∈ openStrip (1 / 2)) :
    1 / 2 ≤ ‖2 + Complex.cos z‖ := by
  have hcos := norm_cos_lt_three_halves_of_mem_openStrip hz
  have htri : (2 : ℝ) ≤ ‖2 + Complex.cos z‖ + ‖Complex.cos z‖ := by
    simpa [Complex.norm_ofNat] using norm_add_le (2 + Complex.cos z) (-Complex.cos z)
  linarith

/-- The non-polynomial periodic function $z \mapsto (2 + \cos z)^{-1}$ is complex-differentiable
on `openStrip (1 / 2)`. -/
theorem differentiableOn_inv_two_add_cos :
    DifferentiableOn ℂ (fun z : ℂ ↦ (2 + Complex.cos z)⁻¹) (openStrip (1 / 2)) :=
  ((differentiable_const (2 : ℂ)).add Complex.differentiable_cos).differentiableOn.inv
    fun z hz h0 ↦ by
      dsimp at h0
      have hle := half_le_norm_two_add_cos hz
      rw [h0, norm_zero] at hle
      linarith

/-- On `openStrip (1 / 2)`, $z \mapsto (2 + \cos z)^{-1}$ is bounded in norm by $2$. -/
theorem norm_inv_two_add_cos_le {z : ℂ} (hz : z ∈ openStrip (1 / 2)) :
    ‖(2 + Complex.cos z)⁻¹‖ ≤ 2 := by
  rw [norm_inv]
  exact (inv_anti₀ (by norm_num) (half_le_norm_two_add_cos hz)).trans (by norm_num)

/-- Non-polynomial positive witness: for every $N \ge 1$, the periodic trapezoidal error of
$x \mapsto (2 + \cos x)^{-1}$ on $[0, 2\pi]$ satisfies the exponential bound with $a = 1 / 2$
and $M = 2$. -/
theorem abs_periodicTrapezoidalSumReal_inv_two_add_cos_sub_integral_le {N : ℕ} (hN : 1 ≤ N) :
    |periodicTrapezoidalSumReal (fun x ↦ (2 + Real.cos x)⁻¹) N -
        ∫ x in (0 : ℝ)..2 * Real.pi, (2 + Real.cos x)⁻¹| ≤
      8 * Real.pi / (Real.exp ((1 / 2 : ℝ) * N) - 1) := by
  have hre : ∀ x : ℝ, ((2 + Complex.cos (x : ℂ))⁻¹).re = (2 + Real.cos x)⁻¹ := fun x ↦ by
    have hcast : (2 + Complex.cos (x : ℂ))⁻¹ = (((2 + Real.cos x)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cos]; push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  have hbound := abs_periodicTrapezoidalSum_sub_integral_re_le (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 2) hN periodic_inv_two_add_cos differentiableOn_inv_two_add_cos
    fun _ hz ↦ norm_inv_two_add_cos_le hz
  simp_rw [hre] at hbound
  exact hbound.trans_eq (by ring)

/-- The continuous function $z \mapsto |\sin(\mathrm{Re}(z) / 2)|$ is $2\pi$-periodic on
$\mathbb{C}$. -/
theorem periodic_abs_sin_half_re :
    Function.Periodic (fun z : ℂ ↦ ((|Real.sin (z.re / 2)| : ℝ) : ℂ)) (2 * Real.pi : ℂ) :=
  fun z ↦ by
    have hre : (z.re + (2 * Real.pi : ℂ).re) / 2 = z.re / 2 + Real.pi := by
      simp only [mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero]
      ring
    change ((|Real.sin ((z.re + (2 * Real.pi : ℂ).re) / 2)| : ℝ) : ℂ) =
      ((|Real.sin (z.re / 2)| : ℝ) : ℂ)
    rw [hre, Real.sin_add_pi, abs_neg]

/-- The function $z \mapsto |\sin(\mathrm{Re}(z) / 2)|$ is bounded in norm by $1$ everywhere on
$\mathbb{C}$. -/
theorem norm_abs_sin_half_re_le_one (z : ℂ) :
    ‖((|Real.sin (z.re / 2)| : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (abs_nonneg _)]
  exact Real.abs_sin_le_one _

/-- For every $a > 0$, $z \mapsto |\sin(\mathrm{Re}(z) / 2)|$ fails to be complex-differentiable
on `openStrip a`. -/
theorem not_differentiableOn_abs_sin_half_re {a : ℝ} (ha : 0 < a) :
    ¬ DifferentiableOn ℂ (fun z : ℂ ↦ ((|Real.sin (z.re / 2)| : ℝ) : ℂ)) (openStrip a) :=
  fun hdiff ↦ by
    let F : ℂ → ℂ := fun z ↦ ((|Real.sin (z.re / 2)| : ℝ) : ℂ)
    have hz₀_mem : ((Real.pi / 2 : ℝ) : ℂ) ∈ openStrip a := by
      rw [mem_openStrip_iff, Complex.ofReal_im, abs_zero]; exact ha
    have hF_diff : DifferentiableAt ℂ F ((Real.pi / 2 : ℝ) : ℂ) :=
      hdiff.differentiableAt ((isOpen_openStrip a).mem_nhds hz₀_mem)
    let L : ℂ := deriv F ((Real.pi / 2 : ℝ) : ℂ)
    have hL : HasDerivAt F L ((Real.pi / 2 : ℝ) : ℂ) := hF_diff.hasDerivAt
    have h_vert_const : (fun t : ℝ ↦ F (((Real.pi / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
        fun _ ↦ F ((Real.pi / 2 : ℝ) : ℂ) := funext fun t ↦ by
      dsimp [F]; simp
    have h_vert_deriv : HasDerivAt (fun t : ℝ ↦ F (((Real.pi / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
        0 0 := by
      rw [h_vert_const]; exact hasDerivAt_const 0 _
    have h_vert_chain : HasDerivAt (fun t : ℝ ↦ F (((Real.pi / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
        (L * Complex.I) 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ ((Real.pi / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
          Complex.I 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt.smul_const Complex.I).const_add
          ((Real.pi / 2 : ℝ) : ℂ)
      have hL' : HasDerivAt F L (((Real.pi / 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) := by
        rw [ofReal_zero, zero_mul, add_zero]
        exact hL
      exact hL'.comp 0 hline
    have hLI : L * Complex.I = 0 := h_vert_chain.unique h_vert_deriv
    have hL0 : L = 0 := (mul_eq_zero.mp hLI).resolve_right Complex.I_ne_zero
    have h_horiz_zero : HasDerivAt (fun x : ℝ ↦ F (x : ℂ)) 0 (Real.pi / 2) := by
      have hc := hL.comp_ofReal
      change HasDerivAt (fun x : ℝ ↦ F (x : ℂ)) L (Real.pi / 2) at hc
      rwa [hL0] at hc
    have h_ev : (fun x : ℝ ↦ F (x : ℂ)) =ᶠ[𝓝 (Real.pi / 2)]
        fun x : ℝ ↦ (Real.sin (x / 2) : ℂ) := by
      have hmem : Ioo (0 : ℝ) Real.pi ∈ 𝓝 (Real.pi / 2) :=
        isOpen_Ioo.mem_nhds ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      filter_upwards [hmem] with x hx
      dsimp [F]
      rw [abs_of_pos (Real.sin_pos_of_pos_of_lt_pi
        (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos]))]
    have h_horiz_sin : HasDerivAt (fun x : ℝ ↦ F (x : ℂ))
        (((Real.cos (Real.pi / 4) * (1 / 2) : ℝ) : ℂ)) (Real.pi / 2) := by
      refine HasDerivAt.congr_of_eventuallyEq ?_ h_ev
      have hs := ((Real.hasDerivAt_sin (Real.pi / 2 / 2)).comp (Real.pi / 2)
        ((hasDerivAt_id (Real.pi / 2)).div_const 2))
      rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, one_div] at hs
      simpa [Function.comp_def] using hs.ofReal_comp
    have h_eq := Complex.ofReal_injective (h_horiz_sin.unique h_horiz_zero)
    have hcos_pos : 0 < Real.cos (Real.pi / 4) := by
      rw [Real.cos_pi_div_four]; positivity
    linarith

private lemma integral_sin_half_eq_four :
    ∫ x in (0 : ℝ)..2 * Real.pi, Real.sin (x / 2) = 4 := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ ↦ -2 * Real.cos (t / 2)) (Real.sin (x / 2)) x := fun x _ ↦ by
    have hs := (Real.hasDerivAt_cos (x / 2)).comp x ((hasDerivAt_id x).div_const 2)
    simpa [mul_comm] using (hs.const_mul (-2)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ ↦ Real.sin (x / 2)).intervalIntegrable _ _)]
  norm_num [Real.cos_pi]

/-- Negative non-analytic witness: there exist a $2\pi$-periodic continuous function $F$ bounded
by $M = 1$ on $\mathcal{D}_{10}$ (`openStrip 10`) and $N = 1$ that violates the exponential
periodic trapezoidal bound, showing complex analyticity (`DifferentiableOn`) cannot be omitted. -/
theorem periodicTrapezoidalSum_abs_sin_half_re_counterexample :
    ∃ F : ℂ → ℂ, ∃ a M : ℝ, ∃ N : ℕ,
      0 < a ∧ 0 ≤ M ∧ 1 ≤ N ∧
        Function.Periodic F (2 * Real.pi : ℂ) ∧ Continuous F ∧
        (∀ z ∈ openStrip a, ‖F z‖ ≤ M) ∧
        4 * Real.pi * M / (Real.exp (a * N) - 1) <
          ‖periodicTrapezoidalSum F N - ∫ x in (0 : ℝ)..2 * Real.pi, F x‖ := by
  let F : ℂ → ℂ := fun z ↦ ((|Real.sin (z.re / 2)| : ℝ) : ℂ)
  refine ⟨F, 10, 1, 1, by norm_num, by norm_num, le_rfl, periodic_abs_sin_half_re, by fun_prop,
    fun z _ ↦ norm_abs_sin_half_re_le_one z, ?_⟩
  have hsum : periodicTrapezoidalSum F 1 = 0 := by
    rw [periodicTrapezoidalSum_def]
    simp [F]
  have hint_eq : (∫ x in (0 : ℝ)..2 * Real.pi, F x) = (4 : ℂ) := by
    have hcongr : ∫ x in (0 : ℝ)..2 * Real.pi, F x =
        ∫ x in (0 : ℝ)..2 * Real.pi, (Real.sin (x / 2) : ℂ) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le Real.two_pi_pos.le] at hx
      dsimp [F]
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith [hx.1]) (by linarith [hx.2]))]
    rw [hcongr, intervalIntegral.integral_ofReal, integral_sin_half_eq_four]
    push_cast; rfl
  rw [hsum, hint_eq, zero_sub, norm_neg, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_cast,
    Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hexp10 : (1024 : ℝ) < Real.exp (10 * ((1 : ℕ) : ℝ)) := by
    rw [Nat.cast_one, mul_one, show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
    exact (by norm_num : (1024 : ℝ) = 2 ^ 10) ▸
      pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num)
  have hnum : 4 * Real.pi * 1 < 16 := by linarith [Real.pi_lt_four]
  have hden : (1023 : ℝ) < Real.exp (10 * ((1 : ℕ) : ℝ)) - 1 := by linarith
  calc
    4 * Real.pi * 1 / (Real.exp (10 * ((1 : ℕ) : ℝ)) - 1) < 16 / 1023 :=
      div_lt_div₀ hnum hden.le (by positivity) (by norm_num)
    _ < 4 := by norm_num

/-- The entire function $z \mapsto \sin(z / 2)$ is not $2\pi$-periodic. -/
theorem not_periodic_sin_half :
    ¬ Function.Periodic (fun z : ℂ ↦ Complex.sin (z / 2)) (2 * Real.pi : ℂ) := fun hper ↦ by
  have h := hper (Real.pi : ℂ)
  dsimp at h
  have h1 : Complex.sin (((Real.pi : ℂ) + 2 * Real.pi) / 2) = -1 := by
    rw [show ((Real.pi : ℂ) + 2 * Real.pi) / 2 = Real.pi / 2 + Real.pi by ring,
      Complex.sin_add_pi, Complex.sin_pi_div_two]
  have h2 : Complex.sin ((Real.pi : ℂ) / 2) = 1 := Complex.sin_pi_div_two
  rw [h1, h2] at h
  norm_num at h

/-- Negative non-periodic witness: there exist an entire function $F$ bounded by $M = e^5$ on
$\mathcal{D}_{10}$ (`openStrip 10`) and $N = 1$ that violates the exponential periodic trapezoidal
bound, showing $2\pi$-periodicity cannot be omitted. -/
theorem periodicTrapezoidalSum_sin_half_counterexample :
    ∃ F : ℂ → ℂ, ∃ a M : ℝ, ∃ N : ℕ,
      0 < a ∧ 0 ≤ M ∧ 1 ≤ N ∧
        DifferentiableOn ℂ F (openStrip a) ∧
        (∀ z ∈ openStrip a, ‖F z‖ ≤ M) ∧
        4 * Real.pi * M / (Real.exp (a * N) - 1) <
          ‖periodicTrapezoidalSum F N - ∫ x in (0 : ℝ)..2 * Real.pi, F x‖ := by
  let F : ℂ → ℂ := fun z ↦ Complex.sin (z / 2)
  have hdiff : DifferentiableOn ℂ F (openStrip 10) :=
    (Complex.differentiable_sin.comp (differentiable_id.div_const 2)).differentiableOn
  have hbound : ∀ z ∈ openStrip 10, ‖F z‖ ≤ Real.exp 5 := fun z hz ↦ by
    have him : |z.im| < 10 := mem_openStrip_iff.mp hz
    have h2 : |(2 : ℝ)| = 2 := abs_of_pos zero_lt_two
    have him_half : |z.im / 2| < 5 := by rw [abs_div, h2]; linarith
    have him' : -(5 : ℝ) ≤ z.im / 2 ∧ z.im / 2 ≤ 5 := abs_le.mp him_half.le
    dsimp [F]
    rw [Complex.sin]
    calc
      ‖(Complex.exp (-(z / 2) * Complex.I) - Complex.exp (z / 2 * Complex.I)) * Complex.I / 2‖
          = ‖Complex.exp (-(z / 2) * Complex.I) - Complex.exp (z / 2 * Complex.I)‖ / 2 := by
        rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
      _ ≤ (‖Complex.exp (-(z / 2) * Complex.I)‖ + ‖Complex.exp (z / 2 * Complex.I)‖) / 2 := by
        gcongr; exact norm_sub_le _ _
      _ = (Real.exp (z.im / 2) + Real.exp (-(z.im / 2))) / 2 := by
        rw [Complex.norm_exp, Complex.norm_exp]
        simp
      _ ≤ (Real.exp 5 + Real.exp 5) / 2 := by
        gcongr <;> linarith
      _ = Real.exp 5 := by ring
  refine ⟨F, 10, Real.exp 5, 1, by norm_num, (Real.exp_pos 5).le, le_rfl, hdiff, hbound, ?_⟩
  have hsum : periodicTrapezoidalSum F 1 = 0 := by
    rw [periodicTrapezoidalSum_def]
    simp [F]
  have hint_eq : (∫ x in (0 : ℝ)..2 * Real.pi, F x) = (4 : ℂ) := by
    have hcongr : ∫ x in (0 : ℝ)..2 * Real.pi, F x =
        ∫ x in (0 : ℝ)..2 * Real.pi, (Real.sin (x / 2) : ℂ) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp [F]
      rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_sin]
    rw [hcongr, intervalIntegral.integral_ofReal, integral_sin_half_eq_four]
    push_cast; rfl
  rw [hsum, hint_eq, zero_sub, norm_neg, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_cast,
    Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hexp5 : (32 : ℝ) < Real.exp 5 := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
    exact (by norm_num : (32 : ℝ) = 2 ^ 5) ▸
      pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num)
  have hexp10 : Real.exp (10 * ((1 : ℕ) : ℝ)) = Real.exp 5 ^ 2 := by
    rw [Nat.cast_one, mul_one, ← Real.exp_natCast_mul]; congr 1; norm_num
  rw [hexp10, div_lt_iff₀ (by nlinarith)]
  have hpi : 4 * Real.pi * Real.exp 5 < 16 * Real.exp 5 := by
    nlinarith [Real.pi_lt_four, Real.exp_pos 5]
  nlinarith

/-- **Optimality of the constant $4\pi$**: no smaller constant $C < 4\pi$ satisfies the periodic
analytic trapezoidal error bound across all $a > 0$, $M \ge 0$, $N \ge 1$, and $2\pi$-periodic
functions $F$ holomorphic and bounded by $M$ on `openStrip a`. Specifically, $F(z) = \cos z$ at
$N = 1$ with $M = (e^a + e^{-a}) / 2$ violates any bound $C M / (e^{a N} - 1)$ for sufficiently
large $a > 0$. -/
theorem periodicTrapezoidalSum_constant_optimal {C : ℝ} (hC : C < 4 * Real.pi) :
    ∃ (F : ℂ → ℂ) (a M : ℝ) (N : ℕ),
      0 < a ∧ 0 ≤ M ∧ 1 ≤ N ∧
        Function.Periodic F (2 * Real.pi : ℂ) ∧
        DifferentiableOn ℂ F (openStrip a) ∧
        (∀ z ∈ openStrip a, ‖F z‖ ≤ M) ∧
        C * M / (Real.exp (a * N) - 1) <
          ‖periodicTrapezoidalSum F N - ∫ x in (0 : ℝ)..2 * Real.pi, F x‖ ∧
        C * M / (Real.exp (a * N) - 1) <
          |periodicTrapezoidalSumReal (fun x ↦ (F x).re) N -
            ∫ x in (0 : ℝ)..2 * Real.pi, (F x).re| ∧
        C * M / (Real.exp (a * N) - 1) <
          |periodicTrapezoidalSumReal (fun x ↦ (F x).re) N -
            ∫ x in (-Real.pi)..Real.pi, (F x).re| := by
  have hgap : 0 < 4 * Real.pi - C := sub_pos.mpr hC
  let B : ℝ := max 2 ((4 * Real.pi + |C| + 1) / (4 * Real.pi - C))
  have hB_ge_two : 2 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := by linarith
  let a : ℝ := Real.log B
  have ha : 0 < a := Real.log_pos (by linarith)
  have hexp_a : Real.exp a = B := Real.exp_log hB_pos
  have hexp_neg_a : Real.exp (-a) = B⁻¹ := by rw [Real.exp_neg, hexp_a]
  let M : ℝ := (Real.exp a + Real.exp (-a)) / 2
  have hM : 0 ≤ M := by positivity
  have hbound : ∀ z ∈ openStrip a, ‖Complex.cos z‖ ≤ M := fun z hz ↦ by
    have him : |z.im| < a := mem_openStrip_iff.mp hz
    have hmono : Real.exp |z.im| + Real.exp (-|z.im|) ≤ Real.exp a + Real.exp (-a) := by
      have h1 : Real.exp |z.im| ≤ Real.exp a := Real.exp_le_exp.mpr him.le
      have h2 : Real.exp (-a) ≤ Real.exp (-|z.im|) := Real.exp_le_exp.mpr (neg_le_neg him.le)
      have hprod_le : Real.exp (-|z.im|) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [abs_nonneg z.im])
      have hprod_eq : Real.exp a * Real.exp (-a) = Real.exp |z.im| * Real.exp (-|z.im|) := by
        rw [← Real.exp_add, ← Real.exp_add]; simp
      nlinarith [Real.exp_pos a, Real.exp_pos (-a), Real.exp_pos |z.im|, Real.exp_pos (-|z.im|)]
    exact (norm_cos_le_exp_abs_im z).trans (div_le_div_of_nonneg_right hmono zero_le_two)
  have hsum1 : periodicTrapezoidalSum Complex.cos 1 = (2 * Real.pi : ℂ) := by
    rw [periodicTrapezoidalSum_def]
    simp [Complex.cos_two_pi]
  have hint_c : (∫ x in (0 : ℝ)..2 * Real.pi, Complex.cos x) = 0 := by
    have hcongr : ∫ x in (0 : ℝ)..2 * Real.pi, Complex.cos x =
        ∫ x in (0 : ℝ)..2 * Real.pi, (Real.cos x : ℂ) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [Complex.ofReal_cos]
    have hcos_zero : ∫ x in (0 : ℝ)..2 * Real.pi, Real.cos x = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_sin x)
        (Real.continuous_cos.intervalIntegrable 0 (2 * Real.pi)),
        Real.sin_two_pi, Real.sin_zero, sub_self]
    rw [hcongr, intervalIntegral.integral_ofReal, hcos_zero, Complex.ofReal_zero]
  have herr_norm :
      ‖periodicTrapezoidalSum Complex.cos 1 - ∫ x in (0 : ℝ)..2 * Real.pi, Complex.cos x‖ =
        2 * Real.pi := by
    rw [hsum1, hint_c, sub_zero, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le]
  have herr_re0 :
      |periodicTrapezoidalSumReal (fun x ↦ (Complex.cos x).re) 1 -
          ∫ x in (0 : ℝ)..2 * Real.pi, (Complex.cos x).re| = 2 * Real.pi := by
    have hint_re : ∫ x in (0 : ℝ)..2 * Real.pi, (Complex.cos x).re =
        (∫ x in (0 : ℝ)..2 * Real.pi, Complex.cos x).re := by
      simpa using intervalIntegral.intervalIntegral_re
        ((continuous_ofReal_comp ha Complex.differentiable_cos.differentiableOn).intervalIntegrable
          0 (2 * Real.pi))
    rw [hint_re, ← re_periodicTrapezoidalSum, hsum1, hint_c]
    simp
  have herr_re_pi :
      |periodicTrapezoidalSumReal (fun x ↦ (Complex.cos x).re) 1 -
          ∫ x in (-Real.pi)..Real.pi, (Complex.cos x).re| = 2 * Real.pi := by
    have hper_re : Function.Periodic (fun x : ℝ ↦ (Complex.cos x).re) (2 * Real.pi) := fun x ↦ by
      simpa using congr_arg Complex.re (Complex.cos_periodic (x : ℂ))
    have hint_shift : ∫ x in (-Real.pi)..Real.pi, (Complex.cos x).re =
        ∫ x in (0 : ℝ)..2 * Real.pi, (Complex.cos x).re := by
      have h_eq := hper_re.intervalIntegral_add_eq (-Real.pi) 0
      rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at h_eq
    rw [hint_shift, herr_re0]
  have hlt : C * M / (Real.exp (a * ((1 : ℕ) : ℝ)) - 1) < 2 * Real.pi := by
    rw [Nat.cast_one, mul_one, div_lt_iff₀ (by linarith)]
    have hB_bound : (4 * Real.pi + |C| + 1) / (4 * Real.pi - C) ≤ B := le_max_right _ _
    have hmul := (div_le_iff₀ hgap).mp hB_bound
    have hCB_inv : C * B⁻¹ ≤ |C| := by
      calc C * B⁻¹ ≤ |C| * B⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (by linarith))
            (abs_nonneg C)
        _ = |C| := mul_one _
    dsimp [M]
    rw [hexp_a, hexp_neg_a]
    nlinarith
  refine ⟨Complex.cos, a, M, 1, ha, hM, le_rfl, Complex.cos_periodic,
    Complex.differentiable_cos.differentiableOn, hbound, ?_, ?_, ?_⟩
  · rwa [herr_norm]
  · rwa [herr_re0]
  · rwa [herr_re_pi]

end Witnesses

end Quadrature

end
