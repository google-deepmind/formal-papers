/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Finite-Height Perron-Squared Formula and Vertical-Line Bounds

This module proves a finite-height inverse Mellin estimate for the squared Perron kernel
`v ^ w / w ^ 2`, along with logarithmic Poisson integral bounds, logarithmic-derivative
fundamental-theorem-of-calculus identities, conditional `Re s = 3 / 4` bounds for
`logDeriv riemannZeta` under `RiemannHypothesis`, and unconditional zero-sum estimates over
`RiemannZeta.zetaZerosInBox`, all under standard Lean axioms.

## Main declarations

* `PaperLib.ZetaDerivativeMoments.norm_perron_sq_integral_sub_le`: finite-height Perron-squared
  estimate for `∫ u in (-A)..B, v ^ (c + u * I) / (c + u * I) ^ 2`.
* `PaperLib.ZetaDerivativeMoments.integral_log_div_sq_add_sq_le`: logarithmic Poisson kernel
  integral bound `∫ u in (-H)..H, log (|u| + 2) / (a ^ 2 + (u - t) ^ 2)`.
* `PaperLib.ZetaDerivativeMoments.integral_neg_re_logDeriv_eq_log_norm_sub`: FTC identity
  relating `∫ σ in a..b, (-logDeriv riemannZeta (σ + γ * I)).re` to
  `log ‖riemannZeta (a + γ * I)‖ - log ‖riemannZeta (b + γ * I)‖`.
* `PaperLib.ZetaDerivativeMoments.re_eq_half_of_riemannZeta_eq_zero`,
  `PaperLib.ZetaDerivativeMoments.riemannZeta_ne_zero_of_half_lt_re`,
  `PaperLib.ZetaDerivativeMoments.exists_norm_logDeriv_riemannZeta_three_quarters_le`:
  consequences of `RiemannHypothesis` on zero locations and on `Re s = 3 / 4`.
* `PaperLib.ZetaDerivativeMoments.exists_sum_zetaZerosInBox_div_one_add_sq_le`: unconditional
  Lorentzian zero-sum bound `∑_{ρ ∈ zetaZerosInBox 0 H} m_ρ / (1 + (γ - ρ.im) ^ 2) ≪ log (γ + 2)`.

*:

 (`norm_perron_sq_integral_sub_le`),
 (`integral_log_div_sq_add_sq_le`,
  `integral_neg_re_logDeriv_eq_log_norm_sub`, `re_eq_half_of_riemannZeta_eq_zero`,
  `riemannZeta_ne_zero_of_half_lt_re`, `exists_norm_logDeriv_riemannZeta_three_quarters_le`,
  `exists_sum_zetaZerosInBox_div_one_add_sq_le`).
* K. Soundararajan (2009), *Ann. of Math.* (2) **170**, 981–993;
  S. Kirila (2020), *Mathematika* **66**, 475–497, Section 4.

## References

* Peng Gao, *Sharp lower bounds for moments of $\zeta'(\rho)$*, arXiv:2106.03057 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology

namespace PaperLib.ZetaDerivativeMoments

/-! ## Section 1: Elementary Integral Bounds -/

private lemma hasDerivAt_inv_mul_arctan_div {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ a⁻¹ * Real.arctan (x / a)) (ξ ^ 2 + a ^ 2)⁻¹ ξ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x / a) a⁻¹ ξ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id ξ).mul_const a⁻¹
  have h2 := h1.arctan
  have h3 := h2.const_mul a⁻¹
  convert h3 using 1
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
  have hden : ξ ^ 2 + a ^ 2 ≠ 0 := by positivity
  have hden' : 1 + (ξ / a) ^ 2 ≠ 0 := by positivity
  field_simp [ha.ne', ha2, hden, hden']
  ring

private lemma continuous_inv_sq_add_sq {a : ℝ} (ha : 0 < a) :
    Continuous (fun ξ : ℝ ↦ (ξ ^ 2 + a ^ 2)⁻¹) :=
  ((continuous_pow 2).add continuous_const).inv₀ fun ξ ↦
    (by positivity : (0 : ℝ) < ξ ^ 2 + a ^ 2).ne'

private lemma integral_inv_sq_add_sq_le {a p q : ℝ} (ha : 0 < a) :
    ∫ ξ in p..q, (ξ ^ 2 + a ^ 2)⁻¹ ≤ π / a := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun ξ _ ↦ hasDerivAt_inv_mul_arctan_div ha ξ)
    ((continuous_inv_sq_add_sq ha).intervalIntegrable p q)]
  have hlt1 : Real.arctan (q / a) < π / 2 := Real.arctan_lt_pi_div_two (q / a)
  have hlt2 : -(π / 2) < Real.arctan (p / a) := Real.neg_pi_div_two_lt_arctan (p / a)
  have hdiff : Real.arctan (q / a) - Real.arctan (p / a) ≤ π := by linarith
  calc a⁻¹ * Real.arctan (q / a) - a⁻¹ * Real.arctan (p / a)
      = a⁻¹ * (Real.arctan (q / a) - Real.arctan (p / a)) := by ring
    _ ≤ a⁻¹ * π := by gcongr
    _ = π / a := by ring

private lemma integral_inv_sq_add_sq_nonneg_le {a p q : ℝ} (ha : 0 < a) (hp : 0 ≤ p) :
    ∫ ξ in p..q, (ξ ^ 2 + a ^ 2)⁻¹ ≤ π / (2 * a) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun ξ _ ↦ hasDerivAt_inv_mul_arctan_div ha ξ)
    ((continuous_inv_sq_add_sq ha).intervalIntegrable p q)]
  have hlt1 : Real.arctan (q / a) < π / 2 := Real.arctan_lt_pi_div_two (q / a)
  have hnn : 0 ≤ Real.arctan (p / a) := by
    simpa [Real.arctan_zero] using Real.arctan_mono (div_nonneg hp ha.le)
  have hdiff : Real.arctan (q / a) - Real.arctan (p / a) ≤ π / 2 := by linarith
  calc a⁻¹ * Real.arctan (q / a) - a⁻¹ * Real.arctan (p / a)
      = a⁻¹ * (Real.arctan (q / a) - Real.arctan (p / a)) := by ring
    _ ≤ a⁻¹ * (π / 2) := by gcongr
    _ = π / (2 * a) := by ring

private lemma norm_sq_add_mul_I (x y : ℝ) :
    ‖((x : ℂ) + (y : ℂ) * I) ^ 2‖ = x ^ 2 + y ^ 2 := by
  rw [norm_pow, Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply]
  simp [sq]

/-! ## Section 2: Finite-Height Perron-Squared Formula -/

private lemma residue_cpow_sub_one_div_sq {v : ℝ} (hv : 0 < v) :
    TauCeti.Contour.residue (fun w : ℂ ↦ ((v : ℂ) ^ w - 1) / w ^ 2) 0 = (Real.log v : ℂ) := by
  have hpow_an : AnalyticAt ℂ (fun w : ℂ ↦ (v : ℂ) ^ w) 0 :=
    (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
      (Or.inl (ofReal_ne_zero.mpr hv.ne'))).analyticAt 0
  have hmero : MeromorphicAt (fun w : ℂ ↦ ((v : ℂ) ^ w - 1) / w ^ 2) 0 :=
    ((hpow_an.sub analyticAt_const).meromorphicAt).div ((analyticAt_id.pow 2).meromorphicAt)
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero ?_
  have hderiv : HasDerivAt (fun w : ℂ ↦ (v : ℂ) ^ w) (Real.log v : ℂ) 0 := by
    have h := (hasDerivAt_id (0 : ℂ)).const_cpow (Or.inl (ofReal_ne_zero.mpr hv.ne'))
    simpa [Complex.cpow_zero, Complex.ofReal_log hv.le] using h
  have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
  simp only [slope_def_field, sub_zero, Complex.cpow_zero]
  field_simp [hw]

private lemma integral_rectBoundary_inv_sq_eq_zero {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : x₁ < 0) (hx₂ : 0 < x₂) (hy₁ : y₁ < 0) (hy₂ : 0 < y₂) :
    (∫ x in x₁..x₂, ((x : ℂ) + (y₁ : ℂ) * I) ^ (-2 : ℤ)) -
    (∫ x in x₁..x₂, ((x : ℂ) + (y₂ : ℂ) * I) ^ (-2 : ℤ)) +
    I * (∫ y in y₁..y₂, ((x₂ : ℂ) + (y : ℂ) * I) ^ (-2 : ℤ)) -
    I * (∫ y in y₁..y₂, ((x₁ : ℂ) + (y : ℂ) * I) ^ (-2 : ℤ)) = 0 := by
  have hhoriz : ∀ (y : ℝ), y ≠ 0 →
      ∫ x in x₁..x₂, ((x : ℂ) + (y : ℂ) * I) ^ (-2 : ℤ) =
        -((x₂ : ℂ) + (y : ℂ) * I)⁻¹ + ((x₁ : ℂ) + (y : ℂ) * I)⁻¹ := by
    intro y hy
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun x h ↦
      hy (by simpa using congrArg Complex.im h)
    have hderiv : ∀ x ∈ Set.uIcc x₁ x₂,
        HasDerivAt (fun t : ℝ ↦ -((t : ℂ) + (y : ℂ) * I)⁻¹)
          (((x : ℂ) + (y : ℂ) * I) ^ (-2 : ℤ)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * I) 1 x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
      have h2 := (h1.inv (hne x)).neg
      convert h2 using 1
      rw [zpow_neg, zpow_two, ← sq]
      field_simp [hne x]
    have hcont : Continuous (fun x : ℝ ↦ ((x : ℂ) + (y : ℂ) * I) ^ (-2 : ℤ)) := by
      have : (fun x : ℝ ↦ ((x : ℂ) + (y : ℂ) * I) ^ (-2 : ℤ)) =
          fun x : ℝ ↦ (((x : ℂ) + (y : ℂ) * I) ^ 2)⁻¹ := by
        ext x; rw [zpow_neg, zpow_two, sq]
      rw [this]
      exact (((Complex.continuous_ofReal.add continuous_const).pow 2).inv₀
        (fun x ↦ pow_ne_zero 2 (hne x)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable x₁ x₂)]
    ring
  have hvert : ∀ (x : ℝ), x ≠ 0 →
      I * ∫ y in y₁..y₂, ((x : ℂ) + (y : ℂ) * I) ^ (-2 : ℤ) =
        -((x : ℂ) + (y₂ : ℂ) * I)⁻¹ + ((x : ℂ) + (y₁ : ℂ) * I)⁻¹ := by
    intro x hx
    have hne : ∀ y : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun y h ↦
      hx (by simpa using congrArg Complex.re h)
    have hderiv : ∀ y ∈ Set.uIcc y₁ y₂,
        HasDerivAt (fun t : ℝ ↦ -((x : ℂ) + (t : ℂ) * I)⁻¹)
          (I * ((x : ℂ) + (y : ℂ) * I) ^ (-2 : ℤ)) y := by
      intro y _
      have h1 : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * I) I y := by
        have hof := (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I
        simpa using hof.const_add (x : ℂ)
      have h2 := (h1.inv (hne y)).neg
      convert h2 using 1
      rw [zpow_neg, zpow_two, ← sq]
      field_simp [hne y]
    have hcont : Continuous (fun y : ℝ ↦ I * ((x : ℂ) + (y : ℂ) * I) ^ (-2 : ℤ)) := by
      have : (fun y : ℝ ↦ I * ((x : ℂ) + (y : ℂ) * I) ^ (-2 : ℤ)) =
          fun y : ℝ ↦ I * (((x : ℂ) + (y : ℂ) * I) ^ 2)⁻¹ := by
        ext y; rw [zpow_neg, zpow_two, sq]
      rw [this]
      exact continuous_const.mul
        (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 2).inv₀
          (fun y ↦ pow_ne_zero 2 (hne y)))
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable y₁ y₂)]
    ring
  rw [hhoriz y₁ hy₁.ne, hhoriz y₂ hy₂.ne', hvert x₂ hx₂.ne', hvert x₁ hx₁.ne]
  ring

private lemma exists_large_R_tail_le {A B v c ε : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hvc : 0 < v ^ c) (hε : 0 < ε) (R₀ : ℝ) :
    ∃ R : ℝ, R₀ ≤ R ∧ 0 < R ∧ (2 * π)⁻¹ * ((A + B) * (v ^ c / R ^ 2)) ≤ ε := by
  set M : ℝ := max (max R₀ 1) (Real.sqrt ((A + B) * v ^ c / (2 * π * ε)) + 1)
  have hM_R₀ : R₀ ≤ M := (le_max_left R₀ 1).trans (le_max_left _ _)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one ((le_max_right R₀ 1).trans (le_max_left _ _))
  have hM_gt : Real.sqrt ((A + B) * v ^ c / (2 * π * ε)) < M :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hsq : (A + B) * v ^ c / (2 * π * ε) ≤ M ^ 2 := by
    have h1 := Real.sq_sqrt (by positivity : 0 ≤ (A + B) * v ^ c / (2 * π * ε))
    nlinarith [Real.sqrt_nonneg ((A + B) * v ^ c / (2 * π * ε))]
  rw [div_le_iff₀ (by positivity : 0 < 2 * π * ε)] at hsq
  refine ⟨M, hM_R₀, hM_pos, ?_⟩
  calc (2 * π)⁻¹ * ((A + B) * (v ^ c / M ^ 2))
      = (A + B) * v ^ c / (2 * π * M ^ 2) := by ring
    _ ≤ (M ^ 2 * (2 * π * ε)) / (2 * π * M ^ 2) :=
        div_le_div_of_nonneg_right hsq (by positivity)
    _ = ε := by field_simp [Real.pi_ne_zero, hM_pos.ne']

private lemma norm_perron_sq_integral_le_of_le_one {v c A B : ℝ} (hv : 0 < v) (hv1 : v ≤ 1)
    (hc : 0 < c) (hA : 0 < A) (hB : 0 < B) :
    ‖((2 * π : ℝ) : ℂ)⁻¹ *
      (∫ u in (-A)..B, (v : ℂ) ^ ((c : ℂ) + (u : ℂ) * I) / ((c : ℂ) + (u : ℂ) * I) ^ 2)‖ ≤
      (v ^ c / 2) * (1 / A + 1 / B) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set g : ℂ → ℂ := fun w ↦ (v : ℂ) ^ w / w ^ 2
  have hvc_pos : 0 < v ^ c := Real.rpow_pos_of_pos hv c
  obtain ⟨R, hRc, hR_pos, hRε⟩ := exists_large_R_tail_le hA hB hvc_pos hε (c + 1)
  set z_bl : ℂ := (c : ℂ) + ((-A : ℝ) : ℂ) * I
  set w_tr : ℂ := (R : ℂ) + (B : ℂ) * I
  have hz_re : z_bl.re = c := by simp [z_bl]
  have hz_im : z_bl.im = -A := by simp [z_bl]
  have hw_re : w_tr.re = R := by simp [w_tr]
  have hw_im : w_tr.im = B := by simp [w_tr]
  set U : Set ℂ := Set.Ioo (c / 2) (R + 1) ×ℂ Set.Ioo (-(A + 1)) (B + 1)
  have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hRect_sub : Complex.Rectangle z_bl w_tr ⊆ U := by
    intro s hs
    rw [Complex.Rectangle, Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im,
      Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hs
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo]
    exact ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩,
      ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩⟩
  have hg_diff : DifferentiableOn ℂ g (U \ ((∅ : Finset ℂ) : Set ℂ)) := by
    intro w hw
    have hwU : w ∈ U := hw.1
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hwU
    have hw0 : w ≠ 0 := fun h ↦ by rw [h, zero_re] at hwU; linarith [hwU.1.1]
    have hpow : DifferentiableAt ℂ (fun z : ℂ ↦ (v : ℂ) ^ z) w :=
      (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
        (Or.inl (ofReal_ne_zero.mpr hv.ne'))) w
    exact (hpow.div (differentiableAt_id.pow 2) (pow_ne_zero 2 hw0)).differentiableWithinAt
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU_open hg_diff
    (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr).absolutelyContinuousOnInterval
    (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t))
    (by simp)
    (fun t _ ↦ by simp)
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
  have hg_cont : ContinuousOn g (frontier (Complex.Rectangle z_bl w_tr)) :=
    hg_diff.continuousOn.mono fun s hs ↦
      ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hs), by simp⟩
  have hrect := Complex.integral_rectBoundary hg_cont
  rw [hz_re, hw_re, hz_im, hw_im] at hrect
  rw [hrect, Finset.sum_empty, smul_zero] at hres
  set I_bot : ℂ := ∫ ξ in c..R, g ((ξ : ℂ) + ((-A : ℝ) : ℂ) * I)
  set I_top : ℂ := ∫ ξ in c..R, g ((ξ : ℂ) + (B : ℂ) * I)
  set I_left : ℂ := ∫ u in (-A)..B, g ((c : ℂ) + (u : ℂ) * I)
  set I_right : ℂ := ∫ u in (-A)..B, g ((R : ℂ) + (u : ℂ) * I)
  have hI_left_eq : I * I_left = I_bot - I_top + I * I_right := by
    have hres' : I_bot - I_top + I * I_right - I * I_left = 0 := by
      simpa only [I_bot, I_top, I_left, I_right, smul_eq_mul, ofReal_neg] using hres
    linear_combination -hres'
  have hdiv : ((2 * π : ℝ) : ℂ)⁻¹ * I_left =
      (2 * (π : ℂ) * I)⁻¹ * (I_bot - I_top + I * I_right) := by
    have h := congrArg (fun u ↦ (2 * (π : ℂ) * I)⁻¹ * u) hI_left_eq
    have hlhs : (2 * (π : ℂ) * I)⁻¹ * (I * I_left) = ((2 * π : ℝ) : ℂ)⁻¹ * I_left := by
      push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rwa [hlhs] at h
  have hbot : ‖I_bot‖ ≤ v ^ c * (π / (2 * A)) := by
    calc ‖I_bot‖ ≤ ∫ ξ in c..R, v ^ c * (ξ ^ 2 + A ^ 2)⁻¹ := by
          refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ ?_
          · filter_upwards with ξ hξ
            rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hv, norm_sq_add_mul_I]
            have hre : ((ξ : ℂ) + ((-A : ℝ) : ℂ) * I).re = ξ := by simp
            rw [hre, neg_sq, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_ge hv hv1 hξ.1.le) (by positivity)
          · exact (continuous_const.mul (continuous_inv_sq_add_sq hA)).intervalIntegrable c R
      _ = v ^ c * ∫ ξ in c..R, (ξ ^ 2 + A ^ 2)⁻¹ := intervalIntegral.integral_const_mul _ _
      _ ≤ v ^ c * (π / (2 * A)) := by
          gcongr
          exact integral_inv_sq_add_sq_nonneg_le hA hc.le
  have htop : ‖I_top‖ ≤ v ^ c * (π / (2 * B)) := by
    calc ‖I_top‖ ≤ ∫ ξ in c..R, v ^ c * (ξ ^ 2 + B ^ 2)⁻¹ := by
          refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ ?_
          · filter_upwards with ξ hξ
            rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hv, norm_sq_add_mul_I]
            have hre : ((ξ : ℂ) + (B : ℂ) * I).re = ξ := by simp
            rw [hre, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_ge hv hv1 hξ.1.le) (by positivity)
          · exact (continuous_const.mul (continuous_inv_sq_add_sq hB)).intervalIntegrable c R
      _ = v ^ c * ∫ ξ in c..R, (ξ ^ 2 + B ^ 2)⁻¹ := intervalIntegral.integral_const_mul _ _
      _ ≤ v ^ c * (π / (2 * B)) := by
          gcongr
          exact integral_inv_sq_add_sq_nonneg_le hB hc.le
  have hright : ‖I_right‖ ≤ (A + B) * (v ^ c / R ^ 2) := by
    have hpt : ∀ u ∈ Set.uIoc (-A) B, ‖g ((R : ℂ) + (u : ℂ) * I)‖ ≤ v ^ c / R ^ 2 := by
      intro u _
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hv, norm_sq_add_mul_I]
      have hre : ((R : ℂ) + (u : ℂ) * I).re = R := by simp
      rw [hre]
      have hnum : v ^ R ≤ v ^ c := Real.rpow_le_rpow_of_exponent_ge hv hv1 (by linarith)
      have hden : R ^ 2 ≤ R ^ 2 + u ^ 2 := by nlinarith
      exact div_le_div₀ hvc_pos.le hnum (sq_pos_of_pos hR_pos) hden
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |B - (-A)| = A + B := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
    rw [hlen] at hbd
    linarith
  have hnorm_2piI : ‖(2 * (π : ℂ) * I)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  change ‖((2 * π : ℝ) : ℂ)⁻¹ * I_left‖ ≤ _
  rw [hdiv, norm_mul, hnorm_2piI]
  have htri : ‖I_bot - I_top + I * I_right‖ ≤ ‖I_bot‖ + ‖I_top‖ + ‖I_right‖ := by
    calc ‖I_bot - I_top + I * I_right‖
        ≤ ‖I_bot - I_top‖ + ‖I * I_right‖ := norm_add_le _ _
      _ ≤ (‖I_bot‖ + ‖I_top‖) + ‖I_right‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]
          linarith [norm_sub_le I_bot I_top]
  calc (2 * π)⁻¹ * ‖I_bot - I_top + I * I_right‖
      ≤ (2 * π)⁻¹ * (‖I_bot‖ + ‖I_top‖ + ‖I_right‖) := by gcongr
    _ ≤ (2 * π)⁻¹ * (v ^ c * (π / (2 * A)) + v ^ c * (π / (2 * B)) +
          (A + B) * (v ^ c / R ^ 2)) := by gcongr
    _ = (v ^ c / 4) * (1 / A + 1 / B) + (2 * π)⁻¹ * ((A + B) * (v ^ c / R ^ 2)) := by
        field_simp [Real.pi_ne_zero]; ring
    _ ≤ (v ^ c / 2) * (1 / A + 1 / B) + ε := by
        have hpos_ab : 0 ≤ 1 / A + 1 / B := by positivity
        nlinarith

private lemma norm_perron_sq_integral_sub_log_le_of_one_le {v c A B : ℝ} (hv1 : 1 ≤ v)
    (hc : 0 < c) (hA : 0 < A) (hB : 0 < B) :
    ‖((2 * π : ℝ) : ℂ)⁻¹ *
      (∫ u in (-A)..B, (v : ℂ) ^ ((c : ℂ) + (u : ℂ) * I) / ((c : ℂ) + (u : ℂ) * I) ^ 2) -
      (Real.log v : ℂ)‖ ≤ (v ^ c / 2) * (1 / A + 1 / B) := by
  have hv : 0 < v := by linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set g : ℂ → ℂ := fun w ↦ (v : ℂ) ^ w / w ^ 2
  set g₁ : ℂ → ℂ := fun w ↦ ((v : ℂ) ^ w - 1) / w ^ 2
  have hvc_pos : 0 < v ^ c := Real.rpow_pos_of_pos hv c
  obtain ⟨R, hR1, hR_pos, hRε⟩ := exists_large_R_tail_le hA hB hvc_pos hε 1
  set z_bl : ℂ := ((-R : ℝ) : ℂ) + ((-A : ℝ) : ℂ) * I
  set w_tr : ℂ := (c : ℂ) + (B : ℂ) * I
  have hz_re : z_bl.re = -R := by simp [z_bl]
  have hz_im : z_bl.im = -A := by simp [z_bl]
  have hw_re : w_tr.re = c := by simp [w_tr]
  have hw_im : w_tr.im = B := by simp [w_tr]
  set U : Set ℂ := Set.Ioo (-(R + 1)) (c + 1) ×ℂ Set.Ioo (-(A + 1)) (B + 1)
  have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hRect_sub : Complex.Rectangle z_bl w_tr ⊆ U := by
    intro s hs
    rw [Complex.Rectangle, Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im,
      Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hs
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo]
    exact ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩,
      ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩⟩
  have hg₁_diff : DifferentiableOn ℂ g₁ (U \ (({0} : Finset ℂ) : Set ℂ)) := by
    intro w hw
    have hw0 : w ≠ 0 := by simpa using hw.2
    have hpow : DifferentiableAt ℂ (fun z : ℂ ↦ (v : ℂ) ^ z) w :=
      (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
        (Or.inl (ofReal_ne_zero.mpr hv.ne'))) w
    exact ((hpow.sub (differentiableAt_const 1)).div (differentiableAt_id.pow 2)
      (pow_ne_zero 2 hw0)).differentiableWithinAt
  have hfront_off : ∀ s ∈ frontier (Complex.Rectangle z_bl w_tr),
      s ∉ (({0} : Finset ℂ) : Set ℂ) := by
    intro s hs h0
    have hs0 : s = 0 := by simpa using h0
    subst hs0
    have hfr := Complex.frontier_rectangle z_bl w_tr
    rw [hfr, hz_re, hw_re, hz_im, hw_im,
      Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hs
    simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_Icc, zero_re, zero_im] at hs
    rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU_open hg₁_diff
    (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr).absolutelyContinuousOnInterval
    (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t))
    (by simp)
    (fun t _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier t))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
  have hw0 : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 0 = 1 :=
    TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
      rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
      simp only [zero_re, zero_im, Set.mem_Ioo]
      exact ⟨⟨by linarith, hc⟩, ⟨by linarith, hB⟩⟩)
  have hg₁_cont : ContinuousOn g₁ (frontier (Complex.Rectangle z_bl w_tr)) :=
    hg₁_diff.continuousOn.mono fun s hs ↦
      ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hs), hfront_off s hs⟩
  have hrect := Complex.integral_rectBoundary hg₁_cont
  rw [hz_re, hw_re, hz_im, hw_im] at hrect
  rw [hrect, Finset.sum_singleton, hw0, one_smul, residue_cpow_sub_one_div_sq hv] at hres
  have hinv_zero := integral_rectBoundary_inv_sq_eq_zero (neg_lt_zero.mpr hR_pos) hc
    (neg_lt_zero.mpr hA) hB
  have hg_split : ∀ w : ℂ, g w = g₁ w + w ^ (-2 : ℤ) := fun w ↦ by
    simp only [g, g₁, zpow_neg, zpow_two, ← sq, sub_div, one_div, sub_add_cancel]
  have hint_add_h : ∀ (y : ℝ), y ≠ 0 →
      (∫ x in (-R)..c, g ((x : ℂ) + (y : ℂ) * I)) =
      (∫ x in (-R)..c, g₁ ((x : ℂ) + (y : ℂ) * I)) +
      (∫ x in (-R)..c, ((x : ℂ) + (y : ℂ) * I) ^ (-2 : ℤ)) := by
    intro y hy
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun x h ↦
      hy (by simpa using congrArg Complex.im h)
    have hc1 : Continuous (fun x : ℝ ↦ g₁ ((x : ℂ) + (y : ℂ) * I)) :=
      (((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
          (Or.inl (ofReal_ne_zero.mpr hv.ne'))).continuous.comp
          (Complex.continuous_ofReal.add continuous_const)).sub continuous_const).div
        ((Complex.continuous_ofReal.add continuous_const).pow 2) (fun x ↦ pow_ne_zero 2 (hne x))
    have hc2 : Continuous (fun x : ℝ ↦ ((x : ℂ) + (y : ℂ) * I) ^ (-2 : ℤ)) := by
      have : (fun x : ℝ ↦ ((x : ℂ) + (y : ℂ) * I) ^ (-2 : ℤ)) =
          fun x : ℝ ↦ (((x : ℂ) + (y : ℂ) * I) ^ 2)⁻¹ := by
        ext x; rw [zpow_neg, zpow_two, sq]
      rw [this]
      exact ((Complex.continuous_ofReal.add continuous_const).pow 2).inv₀
        (fun x ↦ pow_ne_zero 2 (hne x))
    rw [← intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun x _ ↦ hg_split _
  have hint_add_v : ∀ (x : ℝ), x ≠ 0 →
      (∫ y in (-A)..B, g ((x : ℂ) + (y : ℂ) * I)) =
      (∫ y in (-A)..B, g₁ ((x : ℂ) + (y : ℂ) * I)) +
      (∫ y in (-A)..B, ((x : ℂ) + (y : ℂ) * I) ^ (-2 : ℤ)) := by
    intro x hx
    have hne : ∀ y : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun y h ↦
      hx (by simpa using congrArg Complex.re h)
    have hc1 : Continuous (fun y : ℝ ↦ g₁ ((x : ℂ) + (y : ℂ) * I)) :=
      (((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
          (Or.inl (ofReal_ne_zero.mpr hv.ne'))).continuous.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).sub
          continuous_const).div
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 2)
        (fun y ↦ pow_ne_zero 2 (hne y))
    have hc2 : Continuous (fun y : ℝ ↦ ((x : ℂ) + (y : ℂ) * I) ^ (-2 : ℤ)) := by
      have : (fun y : ℝ ↦ ((x : ℂ) + (y : ℂ) * I) ^ (-2 : ℤ)) =
          fun y : ℝ ↦ (((x : ℂ) + (y : ℂ) * I) ^ 2)⁻¹ := by
        ext y; rw [zpow_neg, zpow_two, sq]
      rw [this]
      exact ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 2).inv₀
        (fun y ↦ pow_ne_zero 2 (hne y))
    rw [← intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun y _ ↦ hg_split _
  set I_bot : ℂ := ∫ ξ in (-R)..c, g ((ξ : ℂ) + ((-A : ℝ) : ℂ) * I)
  set I_top : ℂ := ∫ ξ in (-R)..c, g ((ξ : ℂ) + (B : ℂ) * I)
  set I_left : ℂ := ∫ u in (-A)..B, g (((-R : ℝ) : ℂ) + (u : ℂ) * I)
  set I_right : ℂ := ∫ u in (-A)..B, g ((c : ℂ) + (u : ℂ) * I)
  have hrect_g : I_bot - I_top + I * I_right - I * I_left =
      2 * (π : ℂ) * I * (Real.log v : ℂ) := by
    have h1 : I_bot - I_top + I * I_right - I * I_left =
        ((∫ ξ in (-R)..c, g₁ ((ξ : ℂ) + ((-A : ℝ) : ℂ) * I)) -
          (∫ ξ in (-R)..c, g₁ ((ξ : ℂ) + (B : ℂ) * I)) +
          I * (∫ u in (-A)..B, g₁ ((c : ℂ) + (u : ℂ) * I)) -
          I * (∫ u in (-A)..B, g₁ (((-R : ℝ) : ℂ) + (u : ℂ) * I))) +
        ((∫ ξ in (-R)..c, ((ξ : ℂ) + ((-A : ℝ) : ℂ) * I) ^ (-2 : ℤ)) -
          (∫ ξ in (-R)..c, ((ξ : ℂ) + (B : ℂ) * I) ^ (-2 : ℤ)) +
          I * (∫ u in (-A)..B, ((c : ℂ) + (u : ℂ) * I) ^ (-2 : ℤ)) -
          I * (∫ u in (-A)..B, (((-R : ℝ) : ℂ) + (u : ℂ) * I) ^ (-2 : ℤ))) := by
      dsimp only [I_bot, I_top, I_right, I_left]
      rw [hint_add_h (-A) (neg_ne_zero.mpr hA.ne'), hint_add_h B hB.ne',
        hint_add_v c hc.ne', hint_add_v (-R) (neg_ne_zero.mpr hR_pos.ne')]
      ring
    rw [h1, hinv_zero, add_zero]
    simpa only [smul_eq_mul, ofReal_neg] using hres
  have h2piI_ne : (2 * (π : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hdiff : ((2 * π : ℝ) : ℂ)⁻¹ * I_right - (Real.log v : ℂ) =
      (2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot + I * I_left) := by
    have hI : I * I_right - 2 * (π : ℂ) * I * (Real.log v : ℂ) =
        I_top - I_bot + I * I_left := by linear_combination hrect_g
    have hmul := congrArg (fun u ↦ (2 * (π : ℂ) * I)⁻¹ * u) hI
    have hlhs : (2 * (π : ℂ) * I)⁻¹ * (I * I_right - 2 * (π : ℂ) * I * (Real.log v : ℂ)) =
        ((2 * π : ℝ) : ℂ)⁻¹ * I_right - (Real.log v : ℂ) := by
      rw [mul_sub, ← mul_assoc (2 * (π : ℂ) * I)⁻¹ (2 * (π : ℂ) * I),
        inv_mul_cancel₀ h2piI_ne, one_mul]
      congr 1
      push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rwa [hlhs] at hmul
  have hbot : ‖I_bot‖ ≤ v ^ c * (π / A) := by
    calc ‖I_bot‖ ≤ ∫ ξ in (-R)..c, v ^ c * (ξ ^ 2 + A ^ 2)⁻¹ := by
          refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ ?_
          · filter_upwards with ξ hξ
            rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hv, norm_sq_add_mul_I]
            have hre : ((ξ : ℂ) + ((-A : ℝ) : ℂ) * I).re = ξ := by simp
            rw [hre, neg_sq, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le hv1 hξ.2) (by positivity)
          · exact (continuous_const.mul (continuous_inv_sq_add_sq hA)).intervalIntegrable (-R) c
      _ = v ^ c * ∫ ξ in (-R)..c, (ξ ^ 2 + A ^ 2)⁻¹ := intervalIntegral.integral_const_mul _ _
      _ ≤ v ^ c * (π / A) := by
          gcongr
          exact integral_inv_sq_add_sq_le hA
  have htop : ‖I_top‖ ≤ v ^ c * (π / B) := by
    calc ‖I_top‖ ≤ ∫ ξ in (-R)..c, v ^ c * (ξ ^ 2 + B ^ 2)⁻¹ := by
          refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ ?_
          · filter_upwards with ξ hξ
            rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hv, norm_sq_add_mul_I]
            have hre : ((ξ : ℂ) + (B : ℂ) * I).re = ξ := by simp
            rw [hre, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le hv1 hξ.2) (by positivity)
          · exact (continuous_const.mul (continuous_inv_sq_add_sq hB)).intervalIntegrable (-R) c
      _ = v ^ c * ∫ ξ in (-R)..c, (ξ ^ 2 + B ^ 2)⁻¹ := intervalIntegral.integral_const_mul _ _
      _ ≤ v ^ c * (π / B) := by
          gcongr
          exact integral_inv_sq_add_sq_le hB
  have hleft : ‖I_left‖ ≤ (A + B) * (v ^ c / R ^ 2) := by
    have hpt : ∀ u ∈ Set.uIoc (-A) B,
        ‖g (((-R : ℝ) : ℂ) + (u : ℂ) * I)‖ ≤ v ^ c / R ^ 2 := by
      intro u _
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hv, norm_sq_add_mul_I]
      have hre : (((-R : ℝ) : ℂ) + (u : ℂ) * I).re = -R := by simp
      rw [hre, neg_sq]
      have hnum : v ^ (-R) ≤ v ^ c := Real.rpow_le_rpow_of_exponent_le hv1 (by linarith)
      have hden : R ^ 2 ≤ R ^ 2 + u ^ 2 := by nlinarith
      exact div_le_div₀ hvc_pos.le hnum (sq_pos_of_pos hR_pos) hden
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |B - (-A)| = A + B := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
    rw [hlen] at hbd
    linarith
  have hnorm_2piI : ‖(2 * (π : ℂ) * I)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  change ‖((2 * π : ℝ) : ℂ)⁻¹ * I_right - (Real.log v : ℂ)‖ ≤ _
  rw [hdiff, norm_mul, hnorm_2piI]
  have htri : ‖I_top - I_bot + I * I_left‖ ≤ ‖I_top‖ + ‖I_bot‖ + ‖I_left‖ := by
    calc ‖I_top - I_bot + I * I_left‖
        ≤ ‖I_top - I_bot‖ + ‖I * I_left‖ := norm_add_le _ _
      _ ≤ (‖I_top‖ + ‖I_bot‖) + ‖I_left‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]
          linarith [norm_sub_le I_top I_bot]
  calc (2 * π)⁻¹ * ‖I_top - I_bot + I * I_left‖
      ≤ (2 * π)⁻¹ * (‖I_top‖ + ‖I_bot‖ + ‖I_left‖) := by gcongr
    _ ≤ (2 * π)⁻¹ * (v ^ c * (π / B) + v ^ c * (π / A) + (A + B) * (v ^ c / R ^ 2)) := by
        gcongr
    _ = (v ^ c / 2) * (1 / A + 1 / B) + (2 * π)⁻¹ * ((A + B) * (v ^ c / R ^ 2)) := by
        field_simp [Real.pi_ne_zero]; ring
    _ ≤ (v ^ c / 2) * (1 / A + 1 / B) + ε := by linarith

/-- **Finite-height Perron-squared formula**: for all `v, c, A, B > 0`, the truncated vertical-line
integral `(2π)⁻¹ ∫_{-A}^{B} v ^ (c + u * I) / (c + u * I) ^ 2 du` approximates `max(0, log v)`
with explicit error `(v ^ c / 2) * (1 / A + 1 / B)`. -/
theorem norm_perron_sq_integral_sub_le {v c A B : ℝ}
    (hv : 0 < v) (hc : 0 < c) (hA : 0 < A) (hB : 0 < B) :
    ‖((2 * π : ℝ) : ℂ)⁻¹ *
      (∫ u in (-A)..B, (v : ℂ) ^ ((c : ℂ) + (u : ℂ) * I) / ((c : ℂ) + (u : ℂ) * I) ^ 2) -
      (if 1 ≤ v then (Real.log v : ℂ) else 0)‖ ≤
      (v ^ c / 2) * (1 / A + 1 / B) := by
  split_ifs with hv1
  · exact norm_perron_sq_integral_sub_log_le_of_one_le hv1 hc hA hB
  · push Not at hv1
    simpa only [sub_zero] using norm_perron_sq_integral_le_of_le_one hv hv1.le hc hA hB

/-! ## Section 3: Logarithmic Poisson Integral and FTC for `logDeriv riemannZeta` -/

private lemma integral_rpow_neg_three_halves_le {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    ∫ v in p..q, (v + 1) ^ (-3 / 2 : ℝ) ≤ 2 := by
  have hderiv : ∀ v ∈ Set.uIcc p q,
      HasDerivAt (fun x : ℝ ↦ -2 * (x + 1) ^ (-1 / 2 : ℝ)) ((v + 1) ^ (-3 / 2 : ℝ)) v := by
    intro v hv
    rw [Set.uIcc_of_le hpq] at hv
    have hpos : 0 < v + 1 := by linarith [hv.1]
    have h1 : HasDerivAt (fun x : ℝ ↦ x + 1) 1 v := (hasDerivAt_id v).add_const 1
    have h2 := h1.rpow_const (p := (-1 / 2 : ℝ)) (Or.inl hpos.ne')
    have h3 := h2.const_mul (-2 : ℝ)
    convert h3 using 1
    have hexp : (-1 / 2 : ℝ) - 1 = -3 / 2 := by norm_num
    rw [hexp]; ring
  have hcont : ContinuousOn (fun v : ℝ ↦ (v + 1) ^ (-3 / 2 : ℝ)) (Set.uIcc p q) := by
    refine ContinuousOn.rpow_const (continuousOn_id.add continuousOn_const) fun v hv ↦ Or.inl ?_
    rw [Set.uIcc_of_le hpq] at hv
    linarith [hv.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have h1 : 0 ≤ (q + 1) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  have h2 : (p + 1) ^ (-1 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  linarith

private lemma log_add_two_div_le {a v : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hv : 0 ≤ v) :
    Real.log (v + 2) / (a ^ 2 + v ^ 2) ≤ (6 / a ^ 2) * (v + 1) ^ (-3 / 2 : ℝ) := by
  have hv1 : 1 ≤ v + 1 := by linarith
  have hpos : 0 < v + 1 := by linarith
  have hlog : Real.log (v + 2) ≤ 3 * (v + 1) ^ (1 / 2 : ℝ) := by
    have h2 : v + 2 ≤ 2 * (v + 1) := by linarith
    have hlog_le : Real.log (v + 2) ≤ Real.log 2 + Real.log (v + 1) := by
      calc Real.log (v + 2) ≤ Real.log (2 * (v + 1)) := Real.log_le_log (by linarith) h2
        _ = Real.log 2 + Real.log (v + 1) := Real.log_mul two_ne_zero hpos.ne'
    have hlog2 : Real.log 2 ≤ 1 := by
      calc Real.log 2 ≤ Real.log (Real.exp 1) :=
            Real.log_le_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
        _ = 1 := Real.log_exp 1
    have hlogv1 : Real.log (v + 1) ≤ 2 * (v + 1) ^ (1 / 2 : ℝ) := by
      have hsq : Real.log (v + 1) = 2 * Real.log ((v + 1) ^ (1 / 2 : ℝ)) := by
        rw [Real.log_rpow hpos]; ring
      rw [hsq]
      have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos (1 / 2 : ℝ))
      linarith
    have h1_le_sqrt : (1 : ℝ) ≤ (v + 1) ^ (1 / 2 : ℝ) := Real.one_le_rpow hv1 (by norm_num)
    linarith
  have hden : (a ^ 2 / 2) * (v + 1) ^ 2 ≤ a ^ 2 + v ^ 2 := by
    have ha2 : a ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (v - 1), sq_nonneg v]
  have hrpow : (v + 1) ^ (1 / 2 : ℝ) / (v + 1) ^ 2 = (v + 1) ^ (-3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast (v + 1) 2, ← Real.rpow_sub hpos]
    norm_num
  calc Real.log (v + 2) / (a ^ 2 + v ^ 2)
      ≤ (3 * (v + 1) ^ (1 / 2 : ℝ)) / ((a ^ 2 / 2) * (v + 1) ^ 2) :=
        div_le_div₀ (by positivity) hlog (by positivity) hden
    _ = (6 / a ^ 2) * ((v + 1) ^ (1 / 2 : ℝ) / (v + 1) ^ 2) := by
        have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
        have hv2 : (v + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
        field_simp [ha2, hv2]; ring
    _ = (6 / a ^ 2) * (v + 1) ^ (-3 / 2 : ℝ) := by rw [hrpow]

/-- **Logarithmic Poisson kernel integral bound**: for `0 < a ≤ 1`, `H ≥ 0`, and any `t : ℝ`,
`∫ u in (-H)..H, log (|u| + 2) / (a ^ 2 + (u - t) ^ 2) ≤ (π / a) * log (|t| + 2) + 24 / a ^ 2`. -/
theorem integral_log_div_sq_add_sq_le {a H : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hH : 0 ≤ H) (t : ℝ) :
    ∫ u in (-H)..H, Real.log (|u| + 2) / (a ^ 2 + (u - t) ^ 2) ≤
      (π / a) * Real.log (|t| + 2) + 24 / a ^ 2 := by
  have hc_lhs : Continuous (fun u : ℝ ↦ Real.log (|u| + 2) / (a ^ 2 + (u - t) ^ 2)) :=
    ((continuous_abs.add continuous_const).log
      (fun u ↦ (by positivity : (0 : ℝ) < |u| + 2).ne')).div
      (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
      (fun u ↦ (by positivity : (0 : ℝ) < a ^ 2 + (u - t) ^ 2).ne')
  have hc_1 : Continuous (fun u : ℝ ↦ Real.log (|t| + 2) / (a ^ 2 + (u - t) ^ 2)) :=
    continuous_const.div
      (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
      (fun u ↦ (by positivity : (0 : ℝ) < a ^ 2 + (u - t) ^ 2).ne')
  have hc_2 : Continuous (fun u : ℝ ↦ Real.log (|u - t| + 2) / (a ^ 2 + (u - t) ^ 2)) :=
    (((continuous_id.sub continuous_const).abs.add continuous_const).log
      (fun u ↦ (by positivity : (0 : ℝ) < |u - t| + 2).ne')).div
      (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
      (fun u ↦ (by positivity : (0 : ℝ) < a ^ 2 + (u - t) ^ 2).ne')
  have hpt : ∀ u ∈ Set.Icc (-H) H,
      Real.log (|u| + 2) / (a ^ 2 + (u - t) ^ 2) ≤
      Real.log (|t| + 2) / (a ^ 2 + (u - t) ^ 2) +
      Real.log (|u - t| + 2) / (a ^ 2 + (u - t) ^ 2) := by
    intro u _
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hmul : |u| + 2 ≤ (|t| + 2) * (|u - t| + 2) := by
      have htri : |u| ≤ |t| + |u - t| := by
        have := abs_add_le t (u - t); rwa [add_sub_cancel] at this
      nlinarith [abs_nonneg t, abs_nonneg (u - t)]
    calc Real.log (|u| + 2)
        ≤ Real.log ((|t| + 2) * (|u - t| + 2)) := Real.log_le_log (by positivity) hmul
      _ = Real.log (|t| + 2) + Real.log (|u - t| + 2) :=
          Real.log_mul (by positivity) (by positivity)
  have hsplit : ∫ u in (-H)..H, Real.log (|u| + 2) / (a ^ 2 + (u - t) ^ 2) ≤
      (∫ u in (-H)..H, Real.log (|t| + 2) / (a ^ 2 + (u - t) ^ 2)) +
      (∫ u in (-H)..H, Real.log (|u - t| + 2) / (a ^ 2 + (u - t) ^ 2)) := by
    rw [← intervalIntegral.integral_add (hc_1.intervalIntegrable _ _) (hc_2.intervalIntegrable _ _)]
    exact intervalIntegral.integral_mono_on (by linarith)
      (hc_lhs.intervalIntegrable _ _) ((hc_1.add hc_2).intervalIntegrable _ _) hpt
  have hI1 : ∫ u in (-H)..H, Real.log (|t| + 2) / (a ^ 2 + (u - t) ^ 2) ≤
      (π / a) * Real.log (|t| + 2) := by
    have hrew : (∫ u in (-H)..H, Real.log (|t| + 2) / (a ^ 2 + (u - t) ^ 2)) =
        Real.log (|t| + 2) * ∫ v in (-H - t)..(H - t), (v ^ 2 + a ^ 2)⁻¹ := by
      rw [← intervalIntegral.integral_comp_sub_right (f := fun v ↦ (v ^ 2 + a ^ 2)⁻¹) t,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [div_eq_mul_inv, add_comm (a ^ 2)]
    rw [hrew, mul_comm (π / a)]
    refine mul_le_mul_of_nonneg_left (integral_inv_sq_add_sq_le ha) ?_
    exact Real.log_nonneg (by linarith [abs_nonneg t])
  have hI2 : ∫ u in (-H)..H, Real.log (|u - t| + 2) / (a ^ 2 + (u - t) ^ 2) ≤ 24 / a ^ 2 := by
    set R : ℝ := H + |t|
    have hR : 0 ≤ R := by positivity
    have hsub : ∫ u in (-H)..H, Real.log (|u - t| + 2) / (a ^ 2 + (u - t) ^ 2) =
        ∫ v in (-H - t)..(H - t), Real.log (|v| + 2) / (a ^ 2 + v ^ 2) :=
      intervalIntegral.integral_comp_sub_right
        (f := fun v : ℝ ↦ Real.log (|v| + 2) / (a ^ 2 + v ^ 2)) t
    rw [hsub]
    have hf_cont : Continuous (fun v : ℝ ↦ Real.log (|v| + 2) / (a ^ 2 + v ^ 2)) :=
      ((continuous_abs.add continuous_const).log
        (fun v ↦ (by positivity : (0 : ℝ) < |v| + 2).ne')).div
        (continuous_const.add (continuous_pow 2))
        (fun v ↦ (by positivity : (0 : ℝ) < a ^ 2 + v ^ 2).ne')
    have hf_nn : ∀ v : ℝ, 0 ≤ Real.log (|v| + 2) / (a ^ 2 + v ^ 2) := fun v ↦
      div_nonneg (Real.log_nonneg (by linarith [abs_nonneg v])) (by positivity)
    have hlo : -R ≤ -H - t := by dsimp only [R]; linarith [le_abs_self t]
    have hhi : H - t ≤ R := by dsimp only [R]; linarith [neg_abs_le t]
    have hle_R : ∫ v in (-H - t)..(H - t), Real.log (|v| + 2) / (a ^ 2 + v ^ 2) ≤
        ∫ v in (-R)..R, Real.log (|v| + 2) / (a ^ 2 + v ^ 2) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (μ := volume) (-R) (-H - t))
        (hf_cont.intervalIntegrable (μ := volume) (-H - t) (H - t))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (μ := volume) (-R) (H - t))
        (hf_cont.intervalIntegrable (μ := volume) (H - t) R)
      have hp1 : 0 ≤ ∫ v in (-R)..(-H - t), Real.log (|v| + 2) / (a ^ 2 + v ^ 2) :=
        intervalIntegral.integral_nonneg (μ := volume) hlo fun v _ ↦ hf_nn v
      have hp2 : 0 ≤ ∫ v in (H - t)..R, Real.log (|v| + 2) / (a ^ 2 + v ^ 2) :=
        intervalIntegral.integral_nonneg (μ := volume) hhi fun v _ ↦ hf_nn v
      linarith
    have hsym : ∫ v in (-R)..R, Real.log (|v| + 2) / (a ^ 2 + v ^ 2) =
        2 * ∫ v in (0 : ℝ)..R, Real.log (v + 2) / (a ^ 2 + v ^ 2) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (-R) 0) (hf_cont.intervalIntegrable 0 R)]
      have hneg : ∫ v in (-R)..(0 : ℝ), Real.log (|v| + 2) / (a ^ 2 + v ^ 2) =
          ∫ v in (0 : ℝ)..R, Real.log (|v| + 2) / (a ^ 2 + v ^ 2) := by
        have h := (intervalIntegral.integral_comp_neg (a := 0) (b := R)
          (f := fun v : ℝ ↦ Real.log (|v| + 2) / (a ^ 2 + v ^ 2))).symm
        simpa only [neg_zero, abs_neg, even_two.neg_pow] using h
      rw [hneg, ← two_mul]
      congr 1
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [Set.uIcc_of_le hR] at hv
      rw [abs_of_nonneg hv.1]
    have hpos_le : ∫ v in (0 : ℝ)..R, Real.log (v + 2) / (a ^ 2 + v ^ 2) ≤ 12 / a ^ 2 := by
      have hc_l : ContinuousOn (fun v : ℝ ↦ Real.log (v + 2) / (a ^ 2 + v ^ 2)) (Set.uIcc 0 R) :=
        ((continuousOn_id.add continuousOn_const).log (fun v hv ↦ by
          rw [Set.uIcc_of_le hR] at hv; change v + 2 ≠ 0; linarith [hv.1])).div
          (continuousOn_const.add (continuousOn_id.pow 2))
          (fun v _ ↦ (by positivity : (0 : ℝ) < a ^ 2 + v ^ 2).ne')
      have hc_r : ContinuousOn (fun v : ℝ ↦ (6 / a ^ 2) * (v + 1) ^ (-3 / 2 : ℝ))
          (Set.uIcc 0 R) :=
        continuousOn_const.mul ((continuousOn_id.add continuousOn_const).rpow_const
          fun v hv ↦ Or.inl (by rw [Set.uIcc_of_le hR] at hv; change v + 1 ≠ 0; linarith [hv.1]))
      calc ∫ v in (0 : ℝ)..R, Real.log (v + 2) / (a ^ 2 + v ^ 2)
          ≤ ∫ v in (0 : ℝ)..R, (6 / a ^ 2) * (v + 1) ^ (-3 / 2 : ℝ) :=
            intervalIntegral.integral_mono_on hR hc_l.intervalIntegrable hc_r.intervalIntegrable
              fun v hv ↦ log_add_two_div_le ha ha1 hv.1
        _ = (6 / a ^ 2) * ∫ v in (0 : ℝ)..R, (v + 1) ^ (-3 / 2 : ℝ) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (6 / a ^ 2) * 2 := by
            gcongr; exact integral_rpow_neg_three_halves_le le_rfl hR
        _ = 12 / a ^ 2 := by ring
    calc ∫ v in (-H - t)..(H - t), Real.log (|v| + 2) / (a ^ 2 + v ^ 2)
        ≤ ∫ v in (-R)..R, Real.log (|v| + 2) / (a ^ 2 + v ^ 2) := hle_R
      _ = 2 * ∫ v in (0 : ℝ)..R, Real.log (v + 2) / (a ^ 2 + v ^ 2) := hsym
      _ ≤ 2 * (12 / a ^ 2) := by gcongr
      _ = 24 / a ^ 2 := by ring
  linarith

/-- Derivative of `σ ↦ Real.log ‖g σ‖` equals `(g' / g σ).re` when `g` is differentiable with
derivative `g'` and `g σ ≠ 0`. -/
private lemma hasDerivAt_log_norm_complex {g : ℝ → ℂ} {g' : ℂ} {σ : ℝ}
    (hg : HasDerivAt g g' σ) (hne : g σ ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.log ‖g x‖) (g' / g σ).re σ := by
  have hre : HasDerivAt (fun x : ℝ ↦ (g x).re) g'.re σ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt σ hg
  have him : HasDerivAt (fun x : ℝ ↦ (g x).im) g'.im σ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt σ hg
  have hnsq : HasDerivAt (fun x : ℝ ↦ (g x).re ^ 2 + (g x).im ^ 2)
      (2 * (g σ).re * g'.re + 2 * (g σ).im * g'.im) σ := by
    have h1 := hre.pow 2
    have h2 := him.pow 2
    convert h1.add h2 using 1
    ring
  have hnsq_pos : 0 < (g σ).re ^ 2 + (g σ).im ^ 2 := by
    have := Complex.normSq_pos.mpr hne
    rwa [Complex.normSq_apply, ← sq, ← sq] at this
  have hlog := (hnsq.log hnsq_pos.ne').const_mul (1 / 2 : ℝ)
  have heq : (fun x : ℝ ↦ Real.log ‖g x‖) =
      fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log ((g x).re ^ 2 + (g x).im ^ 2) := by
    ext x
    rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq,
      Real.log_sqrt (by positivity), div_eq_inv_mul]
    norm_num
  rw [heq]
  convert hlog using 1
  rw [Complex.div_re, Complex.normSq_apply, ← sq, ← sq]
  have hne' : (g σ).re ^ 2 + (g σ).im ^ 2 ≠ 0 := hnsq_pos.ne'
  field_simp [hne']

/-- **Fundamental theorem of calculus for `Re(-ζ'/ζ)` along a horizontal segment**: whenever
`σ + γ * I ≠ 1` and `riemannZeta (σ + γ * I) ≠ 0` on `[a, b]`,
`∫ σ in a..b, (-logDeriv riemannZeta (σ + γ * I)).re = log ‖ζ(a + γ * I)‖ - log ‖ζ(b + γ * I)‖`. -/
theorem integral_neg_re_logDeriv_eq_log_norm_sub {a b γ : ℝ}
    (hne1 : ∀ σ ∈ Set.uIcc a b, (σ : ℂ) + (γ : ℂ) * I ≠ 1)
    (hζ : ∀ σ ∈ Set.uIcc a b, riemannZeta ((σ : ℂ) + (γ : ℂ) * I) ≠ 0) :
    ∫ σ in a..b, (-logDeriv riemannZeta ((σ : ℂ) + (γ : ℂ) * I)).re =
      Real.log ‖riemannZeta ((a : ℂ) + (γ : ℂ) * I)‖ -
        Real.log ‖riemannZeta ((b : ℂ) + (γ : ℂ) * I)‖ := by
  have hderiv : ∀ σ ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ -Real.log ‖riemannZeta ((x : ℂ) + (γ : ℂ) * I)‖)
        (-logDeriv riemannZeta ((σ : ℂ) + (γ : ℂ) * I)).re σ := by
    intro σ hσ
    have hline : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + (γ : ℂ) * I) 1 σ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := σ)).add_const ((γ : ℂ) * I)
    have hζd : HasDerivAt riemannZeta (deriv riemannZeta ((σ : ℂ) + (γ : ℂ) * I))
        ((σ : ℂ) + (γ : ℂ) * I) :=
      (differentiableAt_riemannZeta (hne1 σ hσ)).hasDerivAt
    have hcomp := (hζd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt σ hline
    have hlog : HasDerivAt (fun x : ℝ ↦ -Real.log ‖riemannZeta ((x : ℂ) + (γ : ℂ) * I)‖)
        (-(deriv riemannZeta ((σ : ℂ) + (γ : ℂ) * I) /
          riemannZeta ((σ : ℂ) + (γ : ℂ) * I)).re) σ :=
      (hasDerivAt_log_norm_complex (by simpa [Function.comp_def] using hcomp) (hζ σ hσ)).neg
    simpa only [logDeriv_apply, Complex.neg_re] using hlog
  have hcont : ContinuousOn (fun σ : ℝ ↦ (-logDeriv riemannZeta ((σ : ℂ) + (γ : ℂ) * I)).re)
      (Set.uIcc a b) := by
    intro σ hσ
    have han_ζ : AnalyticAt ℂ riemannZeta ((σ : ℂ) + (γ : ℂ) * I) :=
      analyticOn_riemannZeta _ (hne1 σ hσ)
    have hcont_ld : ContinuousAt (logDeriv riemannZeta) ((σ : ℂ) + (γ : ℂ) * I) := by
      have heq : logDeriv riemannZeta = fun z ↦ deriv riemannZeta z / riemannZeta z := by
        ext z; exact logDeriv_apply riemannZeta z
      rw [heq]
      exact han_ζ.deriv.continuousAt.div han_ζ.continuousAt (hζ σ hσ)
    have hline_c : ContinuousAt (fun x : ℝ ↦ (x : ℂ) + (γ : ℂ) * I) σ :=
      (Complex.continuous_ofReal.add continuous_const).continuousAt
    have hcomp_c : ContinuousAt (fun x : ℝ ↦ -logDeriv riemannZeta ((x : ℂ) + (γ : ℂ) * I)) σ :=
      hcont_ld.neg.comp_of_eq hline_c rfl
    exact (Complex.continuous_re.continuousAt.comp hcomp_c).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  ring

/-! ## Section 4: RH Zero Location, `Re s = 3 / 4` Bound, and Zero-Sum Estimate -/

/-- Under `RiemannHypothesis`, every zero `ρ` of `riemannZeta` with `0 < ρ.re` has `ρ.re = 1/2`. -/
theorem re_eq_half_of_riemannZeta_eq_zero (hRH : RiemannHypothesis) {ρ : ℂ}
    (hζ : riemannZeta ρ = 0) (hre : 0 < ρ.re) : ρ.re = 1 / 2 := by
  have hntriv : ¬∃ n : ℕ, ρ = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    have : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hne1 : ρ ≠ 1 := fun h ↦ by
    rw [h] at hζ
    exact riemannZeta_ne_zero_of_one_le_re (by norm_num) hζ
  exact hRH ρ hζ hntriv hne1

/-- Under `RiemannHypothesis`, `riemannZeta s ≠ 0` whenever `1 / 2 < s.re`. -/
theorem riemannZeta_ne_zero_of_half_lt_re (hRH : RiemannHypothesis) {s : ℂ}
    (hs : (1 / 2 : ℝ) < s.re) : riemannZeta s ≠ 0 := fun hζ ↦ by
  have h := re_eq_half_of_riemannZeta_eq_zero hRH hζ (by linarith)
  linarith

/-- Under `RiemannHypothesis`, `‖logDeriv riemannZeta (3 / 4 + t * I)‖ ≤ C * log (|t| + 2)`
uniformly for all `t : ℝ`. -/
theorem exists_norm_logDeriv_riemannZeta_three_quarters_le (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖logDeriv riemannZeta ((3 / 4 : ℂ) + (t : ℂ) * I)‖ ≤ C * Real.log (|t| + 2) := by
  obtain ⟨C₁, hC₁, hpf⟩ := RiemannZeta.exists_norm_logDeriv_riemannZeta_sub_sum_le
  obtain ⟨C₂, hC₂, hcnt⟩ := RiemannZeta.exists_sum_zetaZeroOrder_closedBall_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C₁ + 4 * C₂ + 4 / Real.log 2, by positivity, fun t ↦ ?_⟩
  set s : ℂ := (3 / 4 : ℂ) + (t : ℂ) * I
  set c : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hs_re : s.re = 3 / 4 := by simp [s]
  have hs_ball : s ∈ closedBall c 3 := by
    rw [mem_closedBall, dist_eq_norm]
    have hsc : s - c = (-5 / 4 : ℂ) := by simp only [s, c]; ring
    rw [hsc]; norm_num
  have hs1 : s ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; rw [hs_re, one_re] at this; norm_num at this
  have hζs : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_half_lt_re hRH (by linarith)
  have h1 := hpf t s hs_ball hs1 hζs
  have h2 : ‖(s - 1)⁻¹‖ ≤ 4 := by
    rw [norm_inv]
    have hre : (1 / 4 : ℝ) ≤ ‖s - 1‖ := by
      have := Complex.abs_re_le_norm (s - 1)
      rw [sub_re, hs_re, one_re] at this
      norm_num at this
      exact this
    calc ‖s - 1‖⁻¹ ≤ (1 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hre
      _ = 4 := by norm_num
  have h3 : ‖∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c 4,
      (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)‖ ≤ 4 * C₂ * Real.log (|t| + 2) := by
    calc ‖∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c 4,
            (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)‖
        ≤ ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c 4,
            ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c 4,
            4 * (RiemannZeta.zetaZeroOrder ρ : ℝ) := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          have hζ₁ : riemannZeta₁ ρ = 0 := (RiemannZeta.mem_zetaZerosInClosedBall.mp hρ).2
          have hdist : (1 / 4 : ℝ) ≤ ‖s - ρ‖ := by
            have hre_le : |(s - ρ).re| ≤ ‖s - ρ‖ := Complex.abs_re_le_norm _
            rw [sub_re, hs_re] at hre_le
            rcases RiemannZeta.re_le_neg_two_or_mem_Ioo_of_riemannZeta₁_eq_zero hζ₁
              with hle | ⟨hgt, hlt⟩
            · have : (11 / 4 : ℝ) ≤ |3 / 4 - ρ.re| := by
                rw [abs_of_nonneg (by linarith)]; linarith
              linarith
            · have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at hlt; linarith
              have hρ_half := re_eq_half_of_riemannZeta_eq_zero hRH
                ((RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mp hζ₁) hgt
              rw [hρ_half] at hre_le
              norm_num at hre_le
              exact hre_le
          rw [norm_div, Complex.norm_natCast]
          calc (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖s - ρ‖
              ≤ (RiemannZeta.zetaZeroOrder ρ : ℝ) / (1 / 4) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hdist
            _ = 4 * (RiemannZeta.zetaZeroOrder ρ : ℝ) := by ring
      _ = 4 * ((∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c 4,
            RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) := by
          rw [← Finset.mul_sum]; push_cast; rfl
      _ ≤ 4 * (C₂ * Real.log (|t| + 2)) := by gcongr; exact hcnt t
      _ = 4 * C₂ * Real.log (|t| + 2) := by ring
  have h4_le : (4 : ℝ) ≤ (4 / Real.log 2) * Real.log (|t| + 2) := by
    have hlog_ge : Real.log 2 ≤ Real.log (|t| + 2) :=
      Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
    have h1_le : (1 : ℝ) ≤ Real.log (|t| + 2) / Real.log 2 := (one_le_div hlog2).mpr hlog_ge
    nlinarith [show (4 / Real.log 2) * Real.log (|t| + 2) = 4 * (Real.log (|t| + 2) / Real.log 2)
      by ring]
  have htri : logDeriv riemannZeta s =
      (logDeriv riemannZeta s + (s - 1)⁻¹ -
        ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c 4,
          (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)) -
      (s - 1)⁻¹ +
      ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c 4,
        (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ) := by ring
  rw [htri]
  have hna := norm_add_le
    ((logDeriv riemannZeta s + (s - 1)⁻¹ -
      ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c 4,
        (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)) - (s - 1)⁻¹)
    (∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c 4,
      (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ))
  have hns := norm_sub_le
    (logDeriv riemannZeta s + (s - 1)⁻¹ -
      ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c 4,
        (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ))
    (s - 1)⁻¹
  linarith

private lemma sum_range_inv_one_add_sq_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / (1 + (k : ℝ) ^ 2) ≤ 3 := by
  cases N with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp
    | succ m =>
      have hsplit : ∑ k ∈ Finset.range (m + 2), (1 : ℝ) / (1 + (k : ℝ) ^ 2) =
          1 + 1 / 2 + ∑ k ∈ Finset.Ico 2 (m + 2), (1 : ℝ) / (1 + (k : ℝ) ^ 2) := by
        rw [show Finset.range (m + 2) = insert 0 (insert 1 (Finset.Ico 2 (m + 2))) by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega]
        rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        norm_num; ring
      rw [hsplit]
      have htail : ∑ k ∈ Finset.Ico 2 (m + 2), (1 : ℝ) / (1 + (k : ℝ) ^ 2) ≤ 1 := by
        calc ∑ k ∈ Finset.Ico 2 (m + 2), (1 : ℝ) / (1 + (k : ℝ) ^ 2)
            ≤ ∑ k ∈ Finset.Ico 2 (m + 2), ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
              have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
              have hkp : (0 : ℝ) < (k : ℝ) := by linarith
              rw [show (1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ) =
                  1 / (((k : ℝ) - 1) * (k : ℝ)) by field_simp [hk1.ne', hkp.ne']; ring]
              exact one_div_le_one_div_of_le (mul_pos hk1 hkp) (by nlinarith)
          _ = ∑ i ∈ Finset.range m, ((1 : ℝ) / ((i : ℝ) + 1) - 1 / (((i + 1 : ℕ) : ℝ) + 1)) := by
              refine Finset.sum_nbij (fun k ↦ k - 2) (fun k hk ↦ ?_) (fun a ha b hb hab ↦ ?_)
                (fun i hi ↦ ⟨i + 2, ?_, by dsimp; omega⟩) (fun k hk ↦ ?_)
              · simp only [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr (by omega)
              · simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb; dsimp at hab; omega
              · simp only [Finset.mem_coe, Finset.mem_range] at hi
                exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
              · simp only [Finset.mem_Ico] at hk
                have hk2 : 2 ≤ k := hk.1
                have h1 : ((k - 2 : ℕ) : ℝ) + 1 = (k : ℝ) - 1 := by
                  rw [Nat.cast_sub hk2]; push_cast; ring
                have h2 : (((k - 2) + 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
                  rw [Nat.cast_add, Nat.cast_sub hk2]; push_cast; ring
                rw [h1, h2]
          _ = (1 : ℝ) / ((0 : ℕ) + 1) - 1 / ((m : ℝ) + 1) := by
              have h := Finset.sum_range_sub' (fun i : ℕ ↦ (1 : ℝ) / ((i : ℝ) + 1)) m
              simpa only [Nat.cast_add, Nat.cast_one] using h
          _ ≤ 1 := by
              have : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
              norm_num; linarith
      linarith

private lemma sum_range_log_div_one_add_sq_le (N : ℕ) :
    ∑ k ∈ Finset.range N, Real.log ((k : ℝ) + 2) / (1 + (k : ℝ) ^ 2) ≤ 18 := by
  have hterm : ∀ k : ℕ, Real.log ((k : ℝ) + 2) / (1 + (k : ℝ) ^ 2) ≤
      6 * ((k : ℝ) + 1) ^ (-3 / 2 : ℝ) := fun k ↦ by
    have h := log_add_two_div_le (a := 1) zero_lt_one le_rfl (Nat.cast_nonneg k)
    simpa only [one_pow, div_one] using h
  calc ∑ k ∈ Finset.range N, Real.log ((k : ℝ) + 2) / (1 + (k : ℝ) ^ 2)
      ≤ ∑ k ∈ Finset.range N, 6 * ((k : ℝ) + 1) ^ (-3 / 2 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = 6 * ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ (-3 / 2 : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ 6 * (1 + ∑ k ∈ Finset.range N,
          ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (x + 1) ^ (-3 / 2 : ℝ)) := by
        gcongr
        cases N with
        | zero => simp
        | succ m =>
          rw [Finset.sum_range_succ']
          have h0 : ((0 : ℕ) : ℝ) + 1 = 1 := by norm_num
          rw [h0, Real.one_rpow, add_comm]
          gcongr
          calc ∑ k ∈ Finset.range m, (((k + 1 : ℕ) : ℝ) + 1) ^ (-3 / 2 : ℝ)
              ≤ ∑ k ∈ Finset.range m,
                  ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (x + 1) ^ (-3 / 2 : ℝ) := by
                refine Finset.sum_le_sum fun k _ ↦ ?_
                have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
                have hpt : ∀ x ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ),
                    (((k + 1 : ℕ) : ℝ) + 1) ^ (-3 / 2 : ℝ) ≤ (x + 1) ^ (-3 / 2 : ℝ) := by
                  intro x hx
                  exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k])
                    (by linarith [hx.2]) (by norm_num)
                have hcont : ContinuousOn (fun x : ℝ ↦ (x + 1) ^ (-3 / 2 : ℝ))
                    (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
                  (continuousOn_id.add continuousOn_const).rpow_const fun x hx ↦ Or.inl (by
                    rw [Set.uIcc_of_le hle] at hx; change x + 1 ≠ 0
                    linarith [hx.1, Nat.cast_nonneg (α := ℝ) k])
                have hmono := intervalIntegral.integral_mono_on hle
                  (intervalIntegrable_const (μ := volume)) hcont.intervalIntegrable hpt
                simpa [intervalIntegral.integral_const, Nat.cast_add, Nat.cast_one] using hmono
            _ ≤ ∑ k ∈ Finset.range (m + 1),
                  ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (x + 1) ^ (-3 / 2 : ℝ) := by
                rw [Finset.sum_range_succ]
                refine le_add_of_nonneg_right ?_
                exact intervalIntegral.integral_nonneg (μ := volume) (by push_cast; linarith)
                  fun x hx ↦ Real.rpow_nonneg (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) m]) _
    _ ≤ 6 * (1 + 2) := by
        gcongr
        have hsum_int : ∑ k ∈ Finset.range N,
            ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (x + 1) ^ (-3 / 2 : ℝ) =
            ∫ x in (0 : ℝ)..(N : ℝ), (x + 1) ^ (-3 / 2 : ℝ) := by
          have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
            (a := fun k : ℕ ↦ (k : ℝ))
            (f := fun x : ℝ ↦ (x + 1) ^ (-3 / 2 : ℝ)) (n := N) (fun k _ ↦ by
              refine ((continuousOn_id.add continuousOn_const).rpow_const fun x hx ↦
                Or.inl ?_).intervalIntegrable
              rw [Set.uIcc_of_le (by push_cast; linarith)] at hx
              change x + 1 ≠ 0
              linarith [hx.1, Nat.cast_nonneg (α := ℝ) k])
          simpa only [Nat.cast_zero] using h
        rw [hsum_int]
        exact integral_rpow_neg_three_halves_le le_rfl (Nat.cast_nonneg N)
    _ = 18 := by norm_num

/-- **Unconditional Lorentzian zero-sum bound**: there exists an absolute constant `C > 0` such
that for all `H ≥ 0` and `γ ≥ 0`,
`∑ ρ ∈ zetaZerosInBox 0 H, zetaZeroOrder ρ / (1 + (γ - ρ.im) ^ 2) ≤ C * log (γ + 2)`. -/
theorem exists_sum_zetaZerosInBox_div_one_add_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {H γ : ℝ}, 0 ≤ H → 0 ≤ γ →
      ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 H,
        (RiemannZeta.zetaZeroOrder ρ : ℝ) / (1 + (γ - ρ.im) ^ 2) ≤
      C * Real.log (γ + 2) := by
  obtain ⟨C₂, hC₂, hcnt⟩ := RiemannZeta.exists_sum_zetaZeroOrder_closedBall_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨2 * C₂ * (3 + 18 / Real.log 2), by positivity, fun {H γ} hH hγ ↦ ?_⟩
  set N : ℕ := ⌈H + γ⌉₊ + 1
  have hmem_range : ∀ ρ ∈ RiemannZeta.zetaZerosInBox 0 H, ⌊|ρ.im - γ|⌋₊ ∈ Finset.range N := by
    intro ρ hρ
    have him : |ρ.im| ≤ H := (RiemannZeta.mem_zetaZerosInBox.mp hρ).2.2.2
    have hdiff : |ρ.im - γ| ≤ H + γ := by
      calc |ρ.im - γ| ≤ |ρ.im| + |γ| := abs_sub _ _
        _ ≤ H + γ := by rw [abs_of_nonneg hγ]; linarith
    rw [Finset.mem_range]
    have hfl : ⌊|ρ.im - γ|⌋₊ ≤ ⌈H + γ⌉₊ :=
      (Nat.floor_le_ceil _).trans (Nat.ceil_mono hdiff)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmem_range]
  have hfiber : ∀ k ∈ Finset.range N,
      (∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 H).filter (fun ρ ↦ ⌊|ρ.im - γ|⌋₊ = k),
        (RiemannZeta.zetaZeroOrder ρ : ℝ) / (1 + (γ - ρ.im) ^ 2)) ≤
      2 * C₂ * (Real.log (γ + 2) + Real.log ((k : ℝ) + 2)) / (1 + (k : ℝ) ^ 2) := by
    intro k _
    set S_pos := RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + ((γ + k : ℝ) : ℂ) * I) 4
    set S_neg := RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + ((γ - k : ℝ) : ℂ) * I) 4
    have hsub : (RiemannZeta.zetaZerosInBox 0 H).filter (fun ρ ↦ ⌊|ρ.im - γ|⌋₊ = k) ⊆
        S_pos ∪ S_neg := by
      intro ρ hρ
      obtain ⟨hρbox, hk⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hgt0, hlt1⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρbox
      have hζ := (RiemannZeta.mem_zetaZerosInBox.mp hρbox).1
      have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at hlt1; linarith
      have hζ₁ : riemannZeta₁ ρ = 0 := (RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mpr hζ
      have hk_lo : (k : ℝ) ≤ |ρ.im - γ| := by rw [← hk]; exact Nat.floor_le (abs_nonneg _)
      have hk_hi : |ρ.im - γ| < (k : ℝ) + 1 := by rw [← hk]; exact Nat.lt_floor_add_one _
      rw [Finset.mem_union, RiemannZeta.mem_zetaZerosInClosedBall,
        RiemannZeta.mem_zetaZerosInClosedBall]
      rcases le_or_gt γ ρ.im with hge | hlt
      · left
        refine ⟨?_, hζ₁⟩
        rw [abs_of_nonneg (by linarith)] at hk_lo hk_hi
        rw [mem_closedBall, dist_eq_norm]
        have hre : |(ρ - ((2 : ℂ) + ((γ + k : ℝ) : ℂ) * I)).re| ≤ 2 := by
          simp only [sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
            mul_one, sub_self, add_zero]
          rw [abs_le]; constructor <;> linarith
        have him : |(ρ - ((2 : ℂ) + ((γ + k : ℝ) : ℂ) * I)).im| ≤ 1 := by
          simp only [sub_im, add_im, im_ofNat, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
            mul_one, zero_add, add_zero]
          rw [abs_le]; constructor <;> linarith
        exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
      · right
        refine ⟨?_, hζ₁⟩
        rw [abs_of_neg (by linarith)] at hk_lo hk_hi
        rw [mem_closedBall, dist_eq_norm]
        have hre : |(ρ - ((2 : ℂ) + ((γ - k : ℝ) : ℂ) * I)).re| ≤ 2 := by
          simp only [sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
            mul_one, sub_self, add_zero]
          rw [abs_le]; constructor <;> linarith
        have him : |(ρ - ((2 : ℂ) + ((γ - k : ℝ) : ℂ) * I)).im| ≤ 1 := by
          simp only [sub_im, add_im, im_ofNat, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
            mul_one, zero_add, add_zero]
          rw [abs_le]; constructor <;> linarith
        exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
    have hunion : ∑ ρ ∈ S_pos ∪ S_neg, (RiemannZeta.zetaZeroOrder ρ : ℝ) ≤
        (∑ ρ ∈ S_pos, (RiemannZeta.zetaZeroOrder ρ : ℝ)) +
        (∑ ρ ∈ S_neg, (RiemannZeta.zetaZeroOrder ρ : ℝ)) := by
      have h := Finset.sum_union_inter (s₁ := S_pos) (s₂ := S_neg)
        (f := fun ρ ↦ (RiemannZeta.zetaZeroOrder ρ : ℝ))
      have hnn : 0 ≤ ∑ ρ ∈ S_pos ∩ S_neg, (RiemannZeta.zetaZeroOrder ρ : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      linarith
    calc (∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 H).filter (fun ρ ↦ ⌊|ρ.im - γ|⌋₊ = k),
            (RiemannZeta.zetaZeroOrder ρ : ℝ) / (1 + (γ - ρ.im) ^ 2))
        ≤ ∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 H).filter (fun ρ ↦ ⌊|ρ.im - γ|⌋₊ = k),
            (RiemannZeta.zetaZeroOrder ρ : ℝ) / (1 + (k : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          have hk := (Finset.mem_filter.mp hρ).2
          have hk_lo : (k : ℝ) ≤ |ρ.im - γ| := by rw [← hk]; exact Nat.floor_le (abs_nonneg _)
          have hsq : (k : ℝ) ^ 2 ≤ (γ - ρ.im) ^ 2 := by
            have := sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) k]) hk_lo
            simpa only [sq_abs, show (ρ.im - γ) ^ 2 = (γ - ρ.im) ^ 2 by ring] using this
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
      _ = (∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 H).filter (fun ρ ↦ ⌊|ρ.im - γ|⌋₊ = k),
            (RiemannZeta.zetaZeroOrder ρ : ℝ)) / (1 + (k : ℝ) ^ 2) := (Finset.sum_div _ _ _).symm
      _ ≤ (∑ ρ ∈ S_pos ∪ S_neg, (RiemannZeta.zetaZeroOrder ρ : ℝ)) / (1 + (k : ℝ) ^ 2) := by
          gcongr
      _ ≤ ((∑ ρ ∈ S_pos, (RiemannZeta.zetaZeroOrder ρ : ℝ)) +
            (∑ ρ ∈ S_neg, (RiemannZeta.zetaZeroOrder ρ : ℝ))) / (1 + (k : ℝ) ^ 2) := by
          exact div_le_div_of_nonneg_right hunion (by positivity)
      _ ≤ (C₂ * Real.log (|γ + k| + 2) + C₂ * Real.log (|γ - k| + 2)) / (1 + (k : ℝ) ^ 2) := by
          gcongr
          · exact_mod_cast hcnt (γ + k)
          · exact_mod_cast hcnt (γ - k)
      _ ≤ (2 * C₂ * (Real.log (γ + 2) + Real.log ((k : ℝ) + 2))) / (1 + (k : ℝ) ^ 2) := by
          have hlog_pos : Real.log (|γ + k| + 2) ≤ Real.log (γ + 2) + Real.log ((k : ℝ) + 2) := by
            have h1 : |γ + k| + 2 ≤ (γ + 2) * ((k : ℝ) + 2) := by
              rw [abs_of_nonneg (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
            calc Real.log (|γ + k| + 2) ≤ Real.log ((γ + 2) * ((k : ℝ) + 2)) :=
                  Real.log_le_log (by positivity) h1
              _ = Real.log (γ + 2) + Real.log ((k : ℝ) + 2) :=
                  Real.log_mul (by linarith) (by positivity)
          have hlog_neg : Real.log (|γ - k| + 2) ≤ Real.log (γ + 2) + Real.log ((k : ℝ) + 2) := by
            have h1 : |γ - k| + 2 ≤ (γ + 2) * ((k : ℝ) + 2) := by
              have htri : |γ - (k : ℝ)| ≤ γ + (k : ℝ) := by
                have := abs_sub γ (k : ℝ)
                rw [abs_of_nonneg hγ, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] at this
                exact this
              nlinarith [Nat.cast_nonneg (α := ℝ) k]
            calc Real.log (|γ - k| + 2) ≤ Real.log ((γ + 2) * ((k : ℝ) + 2)) :=
                  Real.log_le_log (by positivity) h1
              _ = Real.log (γ + 2) + Real.log ((k : ℝ) + 2) :=
                  Real.log_mul (by linarith) (by positivity)
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          nlinarith
  calc ∑ k ∈ Finset.range N,
        ∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 H).filter (fun ρ ↦ ⌊|ρ.im - γ|⌋₊ = k),
          (RiemannZeta.zetaZeroOrder ρ : ℝ) / (1 + (γ - ρ.im) ^ 2)
      ≤ ∑ k ∈ Finset.range N,
          2 * C₂ * (Real.log (γ + 2) + Real.log ((k : ℝ) + 2)) / (1 + (k : ℝ) ^ 2) :=
        Finset.sum_le_sum hfiber
    _ = 2 * C₂ * Real.log (γ + 2) * (∑ k ∈ Finset.range N, (1 : ℝ) / (1 + (k : ℝ) ^ 2)) +
        2 * C₂ * (∑ k ∈ Finset.range N, Real.log ((k : ℝ) + 2) / (1 + (k : ℝ) ^ 2)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ 2 * C₂ * Real.log (γ + 2) * 3 + 2 * C₂ * 18 := by
        have h1 := sum_range_inv_one_add_sq_le N
        have h2 := sum_range_log_div_one_add_sq_le N
        have hlog_nn : 0 ≤ Real.log (γ + 2) := Real.log_nonneg (by linarith)
        gcongr
    _ ≤ 2 * C₂ * (3 + 18 / Real.log 2) * Real.log (γ + 2) := by
        have h1_le : (1 : ℝ) ≤ Real.log (γ + 2) / Real.log 2 :=
          (one_le_div hlog2).mpr (Real.log_le_log (by norm_num) (by linarith))
        have h18 : (18 : ℝ) ≤ (18 / Real.log 2) * Real.log (γ + 2) := by
          nlinarith [show (18 / Real.log 2) * Real.log (γ + 2) =
            18 * (Real.log (γ + 2) / Real.log 2) by ring]
        nlinarith

end PaperLib.ZetaDerivativeMoments
