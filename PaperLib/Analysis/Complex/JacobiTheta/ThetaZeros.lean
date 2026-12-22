/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Contour.Argument.Rectangle.Basic

/-!
# Zero Locus and Simple Zeros of the Two-Variable Jacobi Theta Function

This module characterizes the zero locus and vanishing multiplicities of the two-variable Jacobi
theta function `jacobiTheta₂ (·) (τ : ℂ)` and its translated variant
`PaperLib.Complex.translatedJacobiTheta x · τ` for `τ` in the upper half-plane:

1. **Unit-interval Fourier average and non-vanishing**: termwise integration over `[0, 1]` yields
   `∫ x in (0 : ℝ)..1, jacobiTheta₂ (x : ℂ) (τ : ℂ) = 1`, showing `jacobiTheta₂ (·) (τ : ℂ)` is
   not identically zero.
2. **Half-period and lattice zeros**: evenness and quasi-periodicity give
   `jacobiTheta₂ ((1 + (τ : ℂ)) / 2) (τ : ℂ) = 0` and vanishing on the shifted lattice
   `(1 + (τ : ℂ)) / 2 + ℤ + τ ℤ`.
3. **Complete zero classification and simplicity**: applying the rectangle argument principle
   (`TauCeti.Contour.argumentPrinciple_rectBoundary_of_analyticOnNhd`) on a zero-avoiding
   fundamental-domain rectangle proves that the total zero multiplicity in the rectangle equals `1`,
   determining the exact zero set and establishing that every zero is simple, together with exact
   `meromorphicOrderAt` formulas for `jacobiTheta₂` and `PaperLib.Complex.translatedJacobiTheta`.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Complex.translatedJacobiTheta`: the translated Jacobi theta function
  `z ↦ jacobiTheta₂ (z - (1 + (τ : ℂ)) / 2 - x) (τ : ℂ)` vanishing on `x + ℤ + τ ℤ`.

## Main results

* `PaperLib.Complex.integral_jacobiTheta₂_unit_interval`,
  `PaperLib.Complex.jacobiTheta₂_not_identically_zero`: Fourier normalization and non-vanishing.
* `PaperLib.Complex.jacobiTheta₂_half_one_add_tau_eq_zero`,
  `PaperLib.Complex.jacobiTheta₂_lattice_zero`,
  `PaperLib.Complex.jacobiTheta₂_eq_zero_iff`: complete classification of the zeros of
  `jacobiTheta₂`.
* `PaperLib.Complex.analyticOrderNatAt_jacobiTheta₂_half_one_add_tau`,
  `PaperLib.Complex.meromorphicOrderAt_jacobiTheta₂`: simplicity of the zeros of `jacobiTheta₂`
  and pointwise meromorphic order formula.
* `PaperLib.Complex.translatedJacobiTheta_apply`,
  `PaperLib.Complex.differentiable_translatedJacobiTheta`,
  `PaperLib.Complex.translatedJacobiTheta_add_one`,
  `PaperLib.Complex.translatedJacobiTheta_add_tau`,
  `PaperLib.Complex.translatedJacobiTheta_quasiPeriodic`,
  `PaperLib.Complex.translatedJacobiTheta_zero_at_lattice`,
  `PaperLib.Complex.translatedJacobiTheta_not_identically_zero`,
  `PaperLib.Complex.meromorphicOrderAt_translatedJacobiTheta`: analyticity, quasi-periodicity,
  lattice zeros, non-vanishing, and pointwise meromorphic order of
  `PaperLib.Complex.translatedJacobiTheta`.

## References

* [E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*][WW21] (2021), Cambridge
  University Press, Ch. XXI, §§21.11--21.12, doi:10.1017/9781009004091, ISBN 978-1-316-51893-9, Zbl
  1468.30001.
* Bruno Mera, Tomoki Ozawa, *Engineering geometrically flat Chern bands with Fubini-Study Kähler
  structure*, arXiv:2107.09039 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace Complex

noncomputable section

open scoped UpperHalfPlane

/-! ### 1. Quasi-Periodicity, Unit-Interval Average, and Lattice Zeros of `jacobiTheta₂` -/

private lemma jacobiTheta₂_sub_one (z : ℂ) (τ : UpperHalfPlane) :
    jacobiTheta₂ (z - 1) (τ : ℂ) = jacobiTheta₂ z (τ : ℂ) := by
  have h := jacobiTheta₂_add_left (z - 1) (τ : ℂ)
  simpa [sub_add_cancel] using h.symm

private lemma jacobiTheta₂_sub_tau (z : ℂ) (τ : UpperHalfPlane) :
    jacobiTheta₂ (z - (τ : ℂ)) (τ : ℂ) =
      _root_.Complex.exp (-Real.pi * _root_.Complex.I * ((τ : ℂ) - 2 * z)) *
        jacobiTheta₂ z (τ : ℂ) := by
  have h := jacobiTheta₂_add_left' (z - (τ : ℂ)) (τ : ℂ)
  rw [sub_add_cancel] at h
  rw [h, ← mul_assoc, ← _root_.Complex.exp_add]
  have hexp :
      -Real.pi * _root_.Complex.I * ((τ : ℂ) - 2 * z) +
        -Real.pi * _root_.Complex.I * ((τ : ℂ) + 2 * (z - (τ : ℂ))) = 0 := by ring
  rw [hexp, _root_.Complex.exp_zero, one_mul]

private lemma jacobiTheta₂_add_int (z : ℂ) (τ : UpperHalfPlane) (m : ℤ) :
    jacobiTheta₂ (z + (m : ℂ)) (τ : ℂ) = jacobiTheta₂ z (τ : ℂ) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih => push_cast at ih ⊢; rw [← add_assoc, jacobiTheta₂_add_left, ih]
  | pred k ih => push_cast at ih ⊢; rw [← add_sub_assoc, jacobiTheta₂_sub_one, ih]

private lemma jacobiTheta₂_add_int_mul_tau (z : ℂ) (τ : UpperHalfPlane) (n : ℤ) :
    jacobiTheta₂ (z + (n : ℂ) * (τ : ℂ)) (τ : ℂ) =
      _root_.Complex.exp (-Real.pi * _root_.Complex.I * (τ : ℂ) * (n : ℂ) ^ 2 -
        2 * Real.pi * _root_.Complex.I * (n : ℂ) * z) * jacobiTheta₂ z (τ : ℂ) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    have hstep : z + ((k : ℂ) + 1) * (τ : ℂ) = (z + (k : ℂ) * (τ : ℂ)) + (τ : ℂ) := by ring
    rw [hstep, jacobiTheta₂_add_left', ih, ← mul_assoc, ← _root_.Complex.exp_add]; congr 2; ring
  | pred k ih =>
    push_cast at ih ⊢
    have hstep : z + (-(k : ℂ) - 1) * (τ : ℂ) = (z + -(k : ℂ) * (τ : ℂ)) - (τ : ℂ) := by ring
    rw [hstep, jacobiTheta₂_sub_tau, ih, ← mul_assoc, ← _root_.Complex.exp_add]; congr 2; ring

private lemma jacobiTheta₂_quasiPeriodic (z : ℂ) (τ : UpperHalfPlane) (m n : ℤ) :
    jacobiTheta₂ (z + (m : ℂ) + (n : ℂ) * (τ : ℂ)) (τ : ℂ) =
      _root_.Complex.exp (-Real.pi * _root_.Complex.I * (τ : ℂ) * (n : ℂ) ^ 2 -
        2 * Real.pi * _root_.Complex.I * (n : ℂ) * z) * jacobiTheta₂ z (τ : ℂ) := by
  have hshift : z + (m : ℂ) + (n : ℂ) * (τ : ℂ) = (z + (m : ℂ)) + (n : ℂ) * (τ : ℂ) := by ring
  rw [hshift, jacobiTheta₂_add_int_mul_tau, jacobiTheta₂_add_int]
  congr 1
  have h2pi :
      -Real.pi * _root_.Complex.I * (τ : ℂ) * (n : ℂ) ^ 2 -
        2 * Real.pi * _root_.Complex.I * (n : ℂ) * (z + (m : ℂ)) =
      (-Real.pi * _root_.Complex.I * (τ : ℂ) * (n : ℂ) ^ 2 -
        2 * Real.pi * _root_.Complex.I * (n : ℂ) * z) +
        ((-n * m : ℤ) : ℂ) * (2 * Real.pi * _root_.Complex.I) := by push_cast; ring
  rw [h2pi, _root_.Complex.exp_add, _root_.Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The unit-interval Fourier average `∫ x in 0..1, jacobiTheta₂ x τ = 1` for every `τ` in the
upper half-plane. -/
theorem integral_jacobiTheta₂_unit_interval (τ : UpperHalfPlane) :
    ∫ x in (0 : ℝ)..1, jacobiTheta₂ (x : ℂ) (τ : ℂ) = 1 := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  simp_rw [jacobiTheta₂]
  have hbound : Summable (fun n : ℤ ↦ Real.exp (-Real.pi * (n : ℝ) ^ 2 * τ.im)) := by
    refine (summable_pow_mul_jacobiTheta₂_term_bound 0 τ.im_pos 0).congr fun n ↦ ?_
    simp only [pow_zero, one_mul]; congr 1; ring
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hint_term : ∀ n : ℤ,
      MeasureTheory.Integrable (fun x : ℝ ↦ jacobiTheta₂_term n (x : ℂ) (τ : ℂ)) μ := by
    intro n; refine Continuous.integrableOn_Ioc ?_; unfold jacobiTheta₂_term; fun_prop
  have hle : ∀ n : ℤ, ∀ᵐ x : ℝ ∂μ,
      ‖jacobiTheta₂_term n (x : ℂ) (τ : ℂ)‖ ≤ Real.exp (-Real.pi * (n : ℝ) ^ 2 * τ.im) := by
    intro n; refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [norm_jacobiTheta₂_term, _root_.Complex.ofReal_im]; simp
  have htsum_ne : ∑' n : ℤ, ∫⁻ x : ℝ, ‖jacobiTheta₂_term n (x : ℂ) (τ : ℂ)‖ₑ ∂μ ≠ ⊤ := by
    have hterm_le : ∀ n : ℤ,
        ∫⁻ x : ℝ, ‖jacobiTheta₂_term n (x : ℂ) (τ : ℂ)‖ₑ ∂μ ≤
          ENNReal.ofReal (Real.exp (-Real.pi * (n : ℝ) ^ 2 * τ.im)) := by
      intro n
      calc
        ∫⁻ x : ℝ, ‖jacobiTheta₂_term n (x : ℂ) (τ : ℂ)‖ₑ ∂μ ≤
            ∫⁻ _ : ℝ, ENNReal.ofReal (Real.exp (-Real.pi * (n : ℝ) ^ 2 * τ.im)) ∂μ := by
          refine MeasureTheory.lintegral_mono_ae ?_
          filter_upwards [hle n] with x hx
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hx
        _ = ENNReal.ofReal (Real.exp (-Real.pi * (n : ℝ) ^ 2 * τ.im)) := by
          simp [μ, Real.volume_Ioc]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hterm_le)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.exp_nonneg _) hbound]
    exact ENNReal.ofReal_ne_top
  rw [MeasureTheory.integral_tsum (fun n ↦ (hint_term n).aestronglyMeasurable) htsum_ne]
  have hsingle : ∀ n : ℤ,
      ∫ x in Set.Ioc (0 : ℝ) 1, jacobiTheta₂_term n (x : ℂ) (τ : ℂ) = if n = 0 then 1 else 0 := by
    intro n
    rw [← intervalIntegral.integral_of_le zero_le_one]
    split_ifs with hn
    · subst hn; simp [jacobiTheta₂_term]
    · have hn' : (2 * Real.pi * _root_.Complex.I * (n : ℂ)) ≠ 0 := by
        simp [Real.pi_ne_zero, _root_.Complex.I_ne_zero, hn]
      let F : ℝ → ℂ := fun x ↦
        jacobiTheta₂_term n (x : ℂ) (τ : ℂ) / (2 * Real.pi * _root_.Complex.I * (n : ℂ))
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt F (jacobiTheta₂_term n (x : ℂ) (τ : ℂ)) x := by
        intro x _
        have hlin : HasDerivAt (fun t : ℝ ↦
            2 * Real.pi * _root_.Complex.I * (n : ℂ) * (t : ℂ) +
              Real.pi * _root_.Complex.I * (n : ℂ) ^ 2 * (τ : ℂ))
            (2 * Real.pi * _root_.Complex.I * (n : ℂ)) x := by
          simpa using ((_root_.Complex.ofRealCLM.hasDerivAt).const_mul
            (2 * Real.pi * _root_.Complex.I * (n : ℂ))).add_const
            (Real.pi * _root_.Complex.I * (n : ℂ) ^ 2 * (τ : ℂ))
        simpa [F, jacobiTheta₂_term, hn'] using
          (hlin.cexp.div_const (2 * Real.pi * _root_.Complex.I * (n : ℂ)))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by unfold jacobiTheta₂_term; fun_prop) 0 1)]
      dsimp only [F, jacobiTheta₂_term]
      have h10 :
          _root_.Complex.exp (2 * Real.pi * _root_.Complex.I * (n : ℂ) +
              Real.pi * _root_.Complex.I * (n : ℂ) ^ 2 * (τ : ℂ)) =
            _root_.Complex.exp (Real.pi * _root_.Complex.I * (n : ℂ) ^ 2 * (τ : ℂ)) := by
        have hex :
            2 * Real.pi * _root_.Complex.I * (n : ℂ) +
                Real.pi * _root_.Complex.I * (n : ℂ) ^ 2 * (τ : ℂ) =
              Real.pi * _root_.Complex.I * (n : ℂ) ^ 2 * (τ : ℂ) +
                (n : ℂ) * (2 * Real.pi * _root_.Complex.I) := by ring
        rw [hex, _root_.Complex.exp_add, _root_.Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [_root_.Complex.ofReal_one, _root_.Complex.ofReal_zero, mul_one, mul_zero, zero_add, h10,
        sub_self]
  have hsingle' : ∀ n : ℤ,
      ∫ x : ℝ, jacobiTheta₂_term n (x : ℂ) (τ : ℂ) ∂μ = if n = 0 then 1 else 0 := hsingle
  simp only [hsingle']
  exact tsum_ite_eq 0 (fun _ ↦ (1 : ℂ))

/-- For every `τ` in the upper half-plane, `z ↦ jacobiTheta₂ z τ` is not identically zero. -/
theorem jacobiTheta₂_not_identically_zero (τ : UpperHalfPlane) :
    ∃ z : ℂ, jacobiTheta₂ z (τ : ℂ) ≠ 0 := by
  by_contra! hall
  have hint := integral_jacobiTheta₂_unit_interval τ
  have hall' : ∀ x : ℝ, jacobiTheta₂ (x : ℂ) (τ : ℂ) = 0 := fun x ↦ hall (x : ℂ)
  simp only [hall', intervalIntegral.integral_zero] at hint
  exact zero_ne_one hint

/-- Half-period vanishing `jacobiTheta₂ ((1 + τ) / 2) τ = 0`. -/
theorem jacobiTheta₂_half_one_add_tau_eq_zero (τ : UpperHalfPlane) :
    jacobiTheta₂ ((1 + (τ : ℂ)) / 2) (τ : ℂ) = 0 := by
  have h1 :
      jacobiTheta₂ (-((1 + (τ : ℂ)) / 2) + 1 + (τ : ℂ)) (τ : ℂ) =
        jacobiTheta₂ ((1 + (τ : ℂ)) / 2) (τ : ℂ) := by
    congr 1; ring
  have h2 :
      jacobiTheta₂ (-((1 + (τ : ℂ)) / 2) + 1 + (τ : ℂ)) (τ : ℂ) =
        _root_.Complex.exp (-(Real.pi * _root_.Complex.I)) *
          jacobiTheta₂ ((1 + (τ : ℂ)) / 2) (τ : ℂ) := by
    rw [jacobiTheta₂_add_left', jacobiTheta₂_add_left, jacobiTheta₂_neg_left]; congr 2; ring
  rw [h1, _root_.Complex.exp_neg, _root_.Complex.exp_pi_mul_I, inv_neg, inv_one, neg_one_mul] at h2
  exact CharZero.eq_neg_self_iff.mp h2

/-- Lattice zeros `jacobiTheta₂ ((1 + τ) / 2 + m + n τ) τ = 0` for all `m, n : ℤ`. -/
theorem jacobiTheta₂_lattice_zero (τ : UpperHalfPlane) (m n : ℤ) :
    jacobiTheta₂ ((1 + (τ : ℂ)) / 2 + (m : ℂ) + (n : ℂ) * (τ : ℂ)) (τ : ℂ) = 0 := by
  rw [jacobiTheta₂_quasiPeriodic, jacobiTheta₂_half_one_add_tau_eq_zero, mul_zero]

/-! ### 2. Rectangle Argument Principle, Zero Locus, and Simple Zeros of `jacobiTheta₂` -/

private lemma analyticOnNhd_jacobiTheta₂ (τ : UpperHalfPlane) :
    AnalyticOnNhd ℂ (fun z ↦ jacobiTheta₂ z (τ : ℂ)) Set.univ :=
  (_root_.Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
    fun z _ ↦ (differentiableAt_jacobiTheta₂_fst z τ.im_pos).differentiableWithinAt

private lemma logDeriv_jacobiTheta₂_add_one (τ : UpperHalfPlane) (u : ℂ) :
    logDeriv (fun z ↦ jacobiTheta₂ z (τ : ℂ)) (u + 1) =
      logDeriv (fun z ↦ jacobiTheta₂ z (τ : ℂ)) u := by
  have h1 := logDeriv_comp (f := fun z ↦ jacobiTheta₂ z (τ : ℂ)) (g := fun z : ℂ ↦ z + 1) (x := u)
    (differentiableAt_jacobiTheta₂_fst _ τ.im_pos) (differentiableAt_id.add_const 1)
  have hder : deriv (fun z : ℂ ↦ z + 1) u = 1 := by simp
  rw [show ((fun z ↦ jacobiTheta₂ z (τ : ℂ)) ∘ fun z : ℂ ↦ z + 1) =
      fun z ↦ jacobiTheta₂ z (τ : ℂ) from funext fun z ↦ jacobiTheta₂_add_left z (τ : ℂ),
    hder, mul_one] at h1
  exact h1.symm

private lemma logDeriv_jacobiTheta₂_add_tau (τ : UpperHalfPlane) {u : ℂ}
    (hu : jacobiTheta₂ u (τ : ℂ) ≠ 0) :
    logDeriv (fun z ↦ jacobiTheta₂ z (τ : ℂ)) (u + (τ : ℂ)) =
      -2 * Real.pi * _root_.Complex.I + logDeriv (fun z ↦ jacobiTheta₂ z (τ : ℂ)) u := by
  let f : ℂ → ℂ := fun z ↦ jacobiTheta₂ z (τ : ℂ)
  let g : ℂ → ℂ := fun z ↦ _root_.Complex.exp (-Real.pi * _root_.Complex.I * ((τ : ℂ) + 2 * z))
  have h1 := logDeriv_comp (f := f) (g := fun z : ℂ ↦ z + (τ : ℂ)) (x := u)
    (differentiableAt_jacobiTheta₂_fst _ τ.im_pos) (differentiableAt_id.add_const _)
  have hder : deriv (fun z : ℂ ↦ z + (τ : ℂ)) u = 1 := by simp
  rw [show (f ∘ fun z : ℂ ↦ z + (τ : ℂ)) = g * f from
      funext fun z ↦ jacobiTheta₂_add_left' z (τ : ℂ), hder, mul_one] at h1
  have hg_der : HasDerivAt g (g u * (-2 * Real.pi * _root_.Complex.I)) u := by
    have h0 : HasDerivAt (fun z : ℂ ↦
        _root_.Complex.exp ((-Real.pi * _root_.Complex.I) * ((τ : ℂ) + (2 : ℂ) * z)))
        (_root_.Complex.exp ((-Real.pi * _root_.Complex.I) * ((τ : ℂ) + (2 : ℂ) * u)) *
          ((-Real.pi * _root_.Complex.I) * ((2 : ℂ) * 1))) u :=
      ((((hasDerivAt_id u).const_mul (2 : ℂ)).const_add (τ : ℂ)).const_mul
        (-Real.pi * _root_.Complex.I)).cexp
    convert h0 using 1; ring
  have hg_ld : logDeriv g u = -2 * Real.pi * _root_.Complex.I := by
    rw [logDeriv_apply, hg_der.deriv, mul_div_cancel_left₀ _ (_root_.Complex.exp_ne_zero _)]
  rw [← h1, logDeriv_mul (f := g) (g :=
    f) u (_root_.Complex.exp_ne_zero _) hu hg_der.differentiableAt
    (differentiableAt_jacobiTheta₂_fst u τ.im_pos), hg_ld]

private lemma finite_zeros_jacobiTheta₂_on_compact (τ : UpperHalfPlane) {K : Set ℂ}
    (hK : IsCompact K) :
    {z ∈ K | jacobiTheta₂ z (τ : ℂ) = 0}.Finite := by
  by_contra hinf
  obtain ⟨z₀, -, hz₀⟩ :=
    (Set.not_finite.mp hinf).exists_accPt_of_subset_isCompact hK (fun _ h ↦ h.1)
  have hall := (analyticOnNhd_jacobiTheta₂ τ).eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (Set.mem_univ z₀)
    (frequently_nhdsWithin_iff.mpr ((accPt_iff_frequently.mp hz₀).mono fun _ ⟨hne, _, hz⟩ ↦
      ⟨hz, hne⟩))
  obtain ⟨w, hw⟩ := jacobiTheta₂_not_identically_zero τ; exact hw (hall (Set.mem_univ w))

private lemma rect_mem_iff (a₀ b₀ h : ℝ) (hh : 0 ≤ h) (x : ℂ) :
    x ∈ _root_.Complex.Rectangle ((a₀ : ℂ) + (b₀ : ℂ) * _root_.Complex.I)
        (((a₀ + 1 : ℝ) : ℂ) + ((b₀ + h : ℝ) : ℂ) * _root_.Complex.I) ↔
      (a₀ ≤ x.re ∧ x.re ≤ a₀ + 1) ∧ (b₀ ≤ x.im ∧ x.im ≤ b₀ + h) := by
  simp [_root_.Complex.Rectangle, _root_.Complex.mem_reProdIm,
    Set.uIcc_of_le (by linarith : b₀ ≤ b₀ + h)]

private lemma jacobiTheta₂_rectBoundary_logDeriv_integral (τ : UpperHalfPlane) (a₀ b₀ : ℝ)
    (hfr : ∀ x ∈ frontier (_root_.Complex.Rectangle ((a₀ : ℂ) + (b₀ : ℂ) * _root_.Complex.I)
      (((a₀ + 1 : ℝ) : ℂ) + ((b₀ + τ.im : ℝ) : ℂ) * _root_.Complex.I)),
      jacobiTheta₂ x (τ : ℂ) ≠ 0) :
    let z₀ : ℂ := (a₀ : ℂ) + (b₀ : ℂ) * _root_.Complex.I
    let w_rect : ℂ := ((a₀ + 1 : ℝ) : ℂ) + ((b₀ + τ.im : ℝ) : ℂ) * _root_.Complex.I
    ∫ t in (0 : ℝ)..4, deriv (_root_.Complex.rectBoundary z₀ w_rect) t •
        logDeriv (fun z ↦ jacobiTheta₂ z (τ : ℂ)) (_root_.Complex.rectBoundary z₀ w_rect t) =
      2 * Real.pi * _root_.Complex.I := by
  intro z₀ w_rect
  let f : ℂ → ℂ := fun z ↦ jacobiTheta₂ z (τ : ℂ)
  have hf_an := analyticOnNhd_jacobiTheta₂ τ
  have hcont : ContinuousOn (logDeriv f) (frontier (_root_.Complex.Rectangle z₀ w_rect)) := by
    have hcf : ContinuousOn (fun z ↦ deriv f z / f z)
        (frontier (_root_.Complex.Rectangle z₀ w_rect)) := fun x hx ↦
      ((hf_an.deriv x (Set.mem_univ x)).continuousAt.div
        (hf_an x (Set.mem_univ x)).continuousAt (hfr x hx)).continuousWithinAt
    convert hcf using 1; exact funext (logDeriv_apply f)
  rw [_root_.Complex.integral_rectBoundary hcont]
  have hz_re : z₀.re = a₀ := by dsimp only [z₀]; simp
  have hz_im : z₀.im = b₀ := by dsimp only [z₀]; simp
  have hw_re : w_rect.re = a₀ + 1 := by dsimp only [w_rect]; simp
  have hw_im : w_rect.im = b₀ + τ.im := by dsimp only [w_rect]; simp
  rw [hz_re, hz_im, hw_re, hw_im]
  have hvert :
      (∫ y : ℝ in b₀..(b₀ + τ.im), logDeriv f ((a₀ + 1 : ℝ) + y * _root_.Complex.I)) =
        ∫ y : ℝ in b₀..(b₀ + τ.im), logDeriv f ((a₀ : ℂ) + y * _root_.Complex.I) :=
    intervalIntegral.integral_congr fun y _ ↦ by
      rw [show ((a₀ + 1 : ℝ) : ℂ) + (y : ℂ) * _root_.Complex.I =
        ((a₀ : ℂ) + (y : ℂ) * _root_.Complex.I) + 1 by push_cast; ring,
        logDeriv_jacobiTheta₂_add_one]
  have htop :
      (∫ x : ℝ in a₀..(a₀ + 1),
          logDeriv f ((x : ℂ) + ((b₀ + τ.im : ℝ) : ℂ) * _root_.Complex.I)) =
        -2 * Real.pi * _root_.Complex.I +
          ∫ x : ℝ in a₀..(a₀ + 1), logDeriv f ((x : ℂ) + (b₀ : ℂ) * _root_.Complex.I) := by
    have htop_pt : ∀ x ∈ Set.uIcc a₀ (a₀ + 1),
        logDeriv f ((x : ℂ) + ((b₀ + τ.im : ℝ) : ℂ) * _root_.Complex.I) =
          -2 * Real.pi * _root_.Complex.I +
            logDeriv f (((x - τ.re : ℝ) : ℂ) + (b₀ : ℂ) * _root_.Complex.I) := by
      intro x hx
      have hmem : (x : ℂ) + ((b₀ + τ.im : ℝ) : ℂ) * _root_.Complex.I ∈
          frontier (_root_.Complex.Rectangle z₀ w_rect) := by
        rw [_root_.Complex.frontier_rectangle]; left
        rw [_root_.Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
        exact ⟨by simpa using hx, Or.inr (by simp)⟩
      have hshift : (x : ℂ) + ((b₀ + τ.im : ℝ) : ℂ) * _root_.Complex.I =
          (((x - τ.re : ℝ) : ℂ) + (b₀ : ℂ) * _root_.Complex.I) + (τ : ℂ) := by
        apply _root_.Complex.ext <;> simp [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
      have hne_u : f (((x - τ.re : ℝ) : ℂ) + (b₀ : ℂ) * _root_.Complex.I) ≠ 0 := fun hz0 ↦ by
        have hzero := hfr _ hmem; dsimp only [f] at hz0
        rw [hshift, jacobiTheta₂_add_left', hz0, mul_zero] at hzero; exact hzero rfl
      rw [hshift, logDeriv_jacobiTheta₂_add_tau τ hne_u]
    rw [intervalIntegral.integral_congr htop_pt]
    let g : ℝ → ℂ := fun x ↦ logDeriv f ((x : ℂ) + (b₀ : ℂ) * _root_.Complex.I)
    have hg_cont : Continuous g := by
      rw [continuous_iff_continuousAt]; intro x
      by_cases hx0 : f ((x : ℂ) + (b₀ : ℂ) * _root_.Complex.I) = 0
      · exfalso
        have hper : Function.Periodic (fun t : ℝ ↦ f ((t : ℂ) + (b₀ : ℂ) * _root_.Complex.I)) 1 :=
          fun t ↦ by
            dsimp only [f]; rw [show ((t + 1 : ℝ) : ℂ) + (b₀ : ℂ) * _root_.Complex.I =
              ((t : ℂ) + (b₀ : ℂ) * _root_.Complex.I) + 1 by push_cast; ring,
              jacobiTheta₂_add_left]
        obtain ⟨y, hy, hmod⟩ := hper.exists_mem_Ico (a := a₀) zero_lt_one x
        have hy_mem : (y : ℂ) + (b₀ : ℂ) * _root_.Complex.I ∈
            frontier (_root_.Complex.Rectangle z₀ w_rect) := by
          rw [_root_.Complex.frontier_rectangle]; left
          rw [_root_.Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im,
            Set.uIcc_of_le (by linarith : a₀ ≤ a₀ + 1)]
          exact ⟨⟨by simp [hy.1], by simp [hy.2.le]⟩, Or.inl (by simp)⟩
        exact hfr _ hy_mem (hmod.symm.trans hx0)
      · change ContinuousAt (fun t : ℝ ↦ logDeriv f ((t : ℂ) + (b₀ : ℂ) * _root_.Complex.I)) x
        simp_rw [logDeriv_apply]
        exact ((hf_an.deriv _ (Set.mem_univ _)).continuousAt.comp
          (_root_.Complex.continuous_ofReal.add continuous_const).continuousAt).div
          ((hf_an _ (Set.mem_univ _)).continuousAt.comp
            (_root_.Complex.continuous_ofReal.add continuous_const).continuousAt) hx0
    have hg_per : Function.Periodic g 1 := fun x ↦ by
      dsimp only [g]; rw [show ((x + 1 : ℝ) : ℂ) + (b₀ : ℂ) * _root_.Complex.I =
        ((x : ℂ) + (b₀ : ℂ) * _root_.Complex.I) + 1 by push_cast; ring,
        logDeriv_jacobiTheta₂_add_one]
    have hshift_int :
        (∫ x : ℝ in a₀..(a₀ + 1), g (x - τ.re)) = ∫ x : ℝ in a₀..(a₀ + 1), g x := by
      rw [intervalIntegral.integral_comp_sub_right g τ.re,
        show a₀ + 1 - τ.re = a₀ - τ.re + 1 by ring]
      exact hg_per.intervalIntegral_add_eq (a₀ - τ.re) a₀
    have hint_g : IntervalIntegrable (fun t : ℝ ↦ g (t - τ.re)) MeasureTheory.volume a₀ (a₀ + 1) :=
      (hg_cont.comp (continuous_id.sub continuous_const)).intervalIntegrable a₀ (a₀ + 1)
    rw [intervalIntegral.integral_add intervalIntegrable_const hint_g,
      intervalIntegral.integral_const, _root_.Complex.real_smul, add_sub_cancel_left,
      _root_.Complex.ofReal_one, one_mul, hshift_int]
  rw [hvert, htop]; ring

private lemma one_le_analyticOrderNatAt_of_zero (τ : UpperHalfPlane) {s : ℂ}
    (hs : jacobiTheta₂ s (τ : ℂ) = 0) :
    1 ≤ analyticOrderNatAt (fun z ↦ jacobiTheta₂ z (τ : ℂ)) s := by
  let f : ℂ → ℂ := fun z ↦ jacobiTheta₂ z (τ : ℂ)
  have han := analyticOnNhd_jacobiTheta₂ τ
  have hord_top : analyticOrderAt f s ≠ ⊤ := by
    rw [ne_eq, analyticOrderAt_eq_top]; intro hev
    have hall := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ s) (hev.filter_mono nhdsWithin_le_nhds).frequently
    obtain ⟨w, hw⟩ := jacobiTheta₂_not_identically_zero τ; exact hw (hall (Set.mem_univ w))
  by_contra hlt
  obtain ⟨g, _, hg0, hev⟩ :=
    ((han s (Set.mem_univ s)).analyticOrderNatAt_eq_iff (n := 0) hord_top).mp (by omega)
  have heval := hev.self_of_nhds; simp only [pow_zero, one_smul] at heval
  exact hg0 (heval.symm.trans hs)

private lemma exists_rect_sum_analyticOrderNatAt_eq_one (τ : UpperHalfPlane) (w₂ : ℂ)
    (hw₂_re_lo : ((1 + (τ : ℂ)) / 2).re - 1 / 2 ≤ w₂.re)
    (hw₂_re_lt : w₂.re < ((1 + (τ : ℂ)) / 2).re + 1 / 2)
    (hw₂_im_nonneg : 0 ≤ w₂.im) (hw₂_im_lt : w₂.im < τ.im) :
    ∃ (S : Finset ℂ) (z₀ w_rect : ℂ),
      (1 + (τ : ℂ)) / 2 ∈ _root_.Complex.Rectangle z₀ w_rect ∧
      w₂ ∈ _root_.Complex.Rectangle z₀ w_rect ∧
      (∀ x ∈ _root_.Complex.Rectangle z₀ w_rect, jacobiTheta₂ x (τ : ℂ) = 0 → x ∈ S) ∧
      (∑ s ∈ @Finset.filter _ (· ∈ _root_.Complex.Rectangle z₀ w_rect) (Classical.decPred _) S,
        analyticOrderNatAt (fun z ↦ jacobiTheta₂ z (τ : ℂ)) s) = 1 := by
  classical
  have him_pos : 0 < τ.im := τ.im_pos
  let sStar : ℂ := (1 + (τ : ℂ)) / 2
  have hsStar_re : sStar.re = (1 + τ.re) / 2 := by simp [sStar, UpperHalfPlane.coe_re]
  have hsStar_im : sStar.im = τ.im / 2 := by simp [sStar, UpperHalfPlane.coe_im]
  let K_box : Set ℂ :=
    Set.Icc (sStar.re - 3 - |τ.re|) (sStar.re + 3 + |τ.re|) ×ℂ
      Set.Icc (-τ.im - 1) (2 * τ.im + 1)
  have hK_fin : {z ∈ K_box | jacobiTheta₂ z (τ : ℂ) = 0}.Finite :=
    finite_zeros_jacobiTheta₂_on_compact τ (isCompact_Icc.reProdIm isCompact_Icc)
  have hb_int : max (w₂.im - τ.im) (-τ.im / 2) < 0 := by
    rw [max_lt_iff]; exact ⟨by linarith, by linarith⟩
  obtain ⟨b₀, hb₀_mem, hb₀_av⟩ :=
    ((Set.Ioo_infinite hb_int).sdiff (hK_fin.image _root_.Complex.im)).nonempty
  have ha_int : max w₂.re sStar.re - 1 < min w₂.re sStar.re := by
    rw [sub_lt_iff_lt_add]; cases le_total w₂.re sStar.re with
    | inl h => rw [max_eq_right h, min_eq_left h]; linarith
    | inr h => rw [max_eq_left h, min_eq_right h]; linarith
  obtain ⟨a₀, ha₀_mem, ha₀_av⟩ :=
    ((Set.Ioo_infinite ha_int).sdiff (hK_fin.image _root_.Complex.re)).nonempty
  have ha_bounds : sStar.re - 1 < a₀ ∧ a₀ < sStar.re :=
    ⟨lt_of_le_of_lt (by linarith [le_max_right w₂.re sStar.re]) ha₀_mem.1,
      lt_of_lt_of_le ha₀_mem.2 (min_le_right _ _)⟩
  have hb_bounds : -τ.im / 2 < b₀ ∧ b₀ < 0 :=
    ⟨lt_of_le_of_lt (le_max_right _ _) hb₀_mem.1, hb₀_mem.2⟩
  let z₀ : ℂ := (a₀ : ℂ) + (b₀ : ℂ) * _root_.Complex.I
  let w_rect : ℂ := ((a₀ + 1 : ℝ) : ℂ) + ((b₀ + τ.im : ℝ) : ℂ) * _root_.Complex.I
  have hz_re : z₀.re = a₀ := by dsimp only [z₀]; simp
  have hz_im : z₀.im = b₀ := by dsimp only [z₀]; simp
  have hw_re : w_rect.re = a₀ + 1 := by dsimp only [w_rect]; simp
  have hw_im : w_rect.im = b₀ + τ.im := by dsimp only [w_rect]; simp
  have hfr : ∀ x ∈ frontier (_root_.Complex.Rectangle z₀ w_rect), jacobiTheta₂ x (τ : ℂ) ≠ 0 := by
    intro x hx hx0
    have hx_rect := (rect_mem_iff a₀ b₀ τ.im him_pos.le x).mp
      ((_root_.Complex.isClosed_rectangle z₀ w_rect).frontier_subset hx)
    have hxK : x ∈ K_box := by
      rw [_root_.Complex.mem_reProdIm]
      exact ⟨⟨by linarith [hx_rect.1.1, abs_nonneg τ.re],
        by linarith [hx_rect.1.2, abs_nonneg τ.re]⟩, ⟨by linarith [hx_rect.2.1],
        by linarith [hx_rect.2.2]⟩⟩
    rw [_root_.Complex.frontier_rectangle] at hx
    rcases hx with hx | hx
    · rw [_root_.Complex.mem_reProdIm, hz_im, hw_im] at hx
      rcases hx.2 with h | h
      · exact hb₀_av ⟨x, ⟨hxK, hx0⟩, h⟩
      · have him_top : x.im = b₀ + τ.im := Set.mem_singleton_iff.mp h
        let x' : ℂ := x - (τ : ℂ)
        have hx'0 : jacobiTheta₂ x' (τ : ℂ) = 0 := by
          have hq := jacobiTheta₂_add_left' x' (τ : ℂ); rw [sub_add_cancel, hx0] at hq
          exact (mul_eq_zero.mp hq.symm).resolve_left (_root_.Complex.exp_ne_zero _)
        have hx'K : x' ∈ K_box := by
          rw [_root_.Complex.mem_reProdIm]
          have hre_eq : x'.re = x.re - τ.re := by simp [x', UpperHalfPlane.coe_re]
          have him_eq : x'.im = b₀ := by simp [x', him_top, UpperHalfPlane.coe_im]
          exact ⟨⟨by linarith [hx_rect.1.1, le_abs_self τ.re],
              by linarith [hx_rect.1.2, neg_abs_le τ.re]⟩, ⟨by linarith, by linarith⟩⟩
        exact hb₀_av ⟨x', ⟨hx'K, hx'0⟩, by simp [x', him_top, UpperHalfPlane.coe_im]⟩
    · rw [_root_.Complex.mem_reProdIm, hz_re, hw_re] at hx
      rcases hx.1 with h | h
      · exact ha₀_av ⟨x, ⟨hxK, hx0⟩, h⟩
      · have hre_right : x.re = a₀ + 1 := Set.mem_singleton_iff.mp h
        let x' : ℂ := x - 1
        have hx'0 : jacobiTheta₂ x' (τ : ℂ) = 0 := by
          have hq := jacobiTheta₂_add_left x' (τ : ℂ); rw [sub_add_cancel] at hq
          exact hq.symm.trans hx0
        have hx'K : x' ∈ K_box := by
          rw [_root_.Complex.mem_reProdIm]
          have hre_eq : x'.re = a₀ := by simp [x', hre_right]
          have him_eq : x'.im = x.im := by simp [x']
          exact ⟨⟨by linarith [abs_nonneg τ.re], by linarith [abs_nonneg τ.re]⟩,
            ⟨by linarith [hx_rect.2.1], by linarith [hx_rect.2.2]⟩⟩
        exact ha₀_av ⟨x', ⟨hx'K, hx'0⟩, by simp [x', hre_right]⟩
  let U : Set ℂ := Set.Ioo (z₀.re - 1) (w_rect.re + 1) ×ℂ Set.Ioo (z₀.im - 1) (w_rect.im + 1)
  have hU_sub : U ⊆ K_box := fun x hx ↦ by
    rw [_root_.Complex.mem_reProdIm, hz_re, hz_im, hw_re, hw_im] at hx
    rw [_root_.Complex.mem_reProdIm]
    exact ⟨⟨by linarith [hx.1.1, abs_nonneg τ.re], by linarith [hx.1.2, abs_nonneg τ.re]⟩,
      ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
  let S : Finset ℂ := hK_fin.toFinset
  have hRU : _root_.Complex.Rectangle z₀ w_rect ⊆ U := fun x hx ↦ by
    have hx' := (rect_mem_iff a₀ b₀ τ.im him_pos.le x).mp hx
    rw [_root_.Complex.mem_reProdIm, hz_re, hz_im, hw_re, hw_im]
    exact ⟨⟨by linarith [hx'.1.1], by linarith [hx'.1.2]⟩,
      ⟨by linarith [hx'.2.1], by linarith [hx'.2.2]⟩⟩
  have harg := TauCeti.Contour.argumentPrinciple_rectBoundary_of_analyticOnNhd
    (f := fun z ↦ jacobiTheta₂ z (τ : ℂ)) (S := S) (U := U) (z := z₀) (w := w_rect)
    (by linarith : z₀.re ≤ w_rect.re) (by linarith : z₀.im ≤ w_rect.im)
    (isOpen_Ioo.reProdIm isOpen_Ioo) hRU ((analyticOnNhd_jacobiTheta₂ τ).mono (Set.subset_univ U))
    (fun x hxU hx0 ↦ hK_fin.mem_toFinset.mpr ⟨hU_sub hxU, hx0⟩) hfr
  have hint := jacobiTheta₂_rectBoundary_logDeriv_integral τ a₀ b₀ hfr
  dsimp only at hint; rw [hint] at harg
  have h2piI : (2 * Real.pi * _root_.Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, _root_.Complex.I_ne_zero]
  have hsumN : (∑ s ∈ S with s ∈ _root_.Complex.Rectangle z₀ w_rect,
      analyticOrderNatAt (fun z ↦ jacobiTheta₂ z (τ : ℂ)) s) = 1 := by
    exact_mod_cast (mul_left_cancel₀ h2piI (by rw [mul_one]; exact harg.symm) :
      (∑ s ∈ S with s ∈ _root_.Complex.Rectangle z₀ w_rect,
        (analyticOrderNatAt (fun z ↦ jacobiTheta₂ z (τ : ℂ)) s : ℂ)) = 1)
  have hsStar_rect : sStar ∈ _root_.Complex.Rectangle z₀ w_rect :=
    (rect_mem_iff a₀ b₀ τ.im him_pos.le sStar).mpr
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hw₂_rect : w₂ ∈ _root_.Complex.Rectangle z₀ w_rect :=
    (rect_mem_iff a₀ b₀ τ.im him_pos.le w₂).mpr
      ⟨⟨(lt_of_lt_of_le ha₀_mem.2 (min_le_left _ _)).le,
          by linarith [le_max_left w₂.re sStar.re, ha₀_mem.1]⟩,
        ⟨by linarith [hb₀_mem.2, hw₂_im_nonneg],
          by linarith [lt_of_le_of_lt (le_max_left _ _) hb₀_mem.1]⟩⟩
  refine ⟨S, z₀, w_rect, hsStar_rect, hw₂_rect, ?_, hsumN⟩
  intro x hx hx0
  exact hK_fin.mem_toFinset.mpr ⟨hU_sub (hRU hx), hx0⟩

/-- Complete characterization of the zeros of `jacobiTheta₂ w τ`:
`jacobiTheta₂ w τ = 0 ↔ w ∈ (1 + τ) / 2 + ℤ + τ ℤ`. -/
theorem jacobiTheta₂_eq_zero_iff (w : ℂ) (τ : UpperHalfPlane) :
    jacobiTheta₂ w (τ : ℂ) = 0 ↔
      ∃ m n : ℤ, w = (1 + (τ : ℂ)) / 2 + (m : ℂ) + (n : ℂ) * (τ : ℂ) := by
  classical
  refine ⟨fun hw0 ↦ ?_, fun ⟨m, n, h⟩ ↦ h ▸ jacobiTheta₂_lattice_zero τ m n⟩
  have him_pos : 0 < τ.im := τ.im_pos
  let t₂ : ℝ := w.im / τ.im; let n₀ : ℤ := ⌊t₂⌋; let w₁ : ℂ := w - (n₀ : ℂ) * (τ : ℂ)
  have hw₁_zero : jacobiTheta₂ w₁ (τ : ℂ) = 0 := by
    have hq := jacobiTheta₂_quasiPeriodic w τ 0 (-n₀)
    have harg : w + ((0 : ℤ) : ℂ) + ((-n₀ : ℤ) : ℂ) * (τ : ℂ) = w₁ := by
      dsimp only [w₁]; push_cast; ring
    rw [harg, hw0, mul_zero] at hq; exact hq
  have hw₁_im_eq : w₁.im = (t₂ - (n₀ : ℝ)) * τ.im := by
    dsimp only [w₁, t₂]; simp [UpperHalfPlane.coe_im]; field_simp [him_pos.ne']
  have hw₁_im_nonneg : 0 ≤ w₁.im :=
    hw₁_im_eq ▸ mul_nonneg (sub_nonneg.mpr (Int.floor_le t₂)) him_pos.le
  have hw₁_im_lt : w₁.im < τ.im := by rw [hw₁_im_eq]; nlinarith [Int.lt_floor_add_one t₂]
  let k₁ : ℤ := ⌊w₁.re - (1 + τ.re) / 2 + 1 / 2⌋; let w₂ : ℂ := w₁ - (k₁ : ℂ)
  have hw₂_zero : jacobiTheta₂ w₂ (τ : ℂ) = 0 := by
    have hq := jacobiTheta₂_add_int w₁ τ (-k₁)
    have harg : w₁ + ((-k₁ : ℤ) : ℂ) = w₂ := by dsimp only [w₂]; push_cast; ring
    rw [← harg, hq, hw₁_zero]
  have hw₂_im : w₂.im = w₁.im := by simp [w₂]
  let sStar : ℂ := (1 + (τ : ℂ)) / 2
  have hsStar_re : sStar.re = (1 + τ.re) / 2 := by simp [sStar, UpperHalfPlane.coe_re]
  have hw₂_re_lo : sStar.re - 1 / 2 ≤ w₂.re := by
    have h : w₂.re = w₁.re - (k₁ : ℝ) := by simp [w₂]
    rw [h, hsStar_re]; linarith [Int.floor_le (w₁.re - (1 + τ.re) / 2 + 1 / 2)]
  have hw₂_re_lt : w₂.re < sStar.re + 1 / 2 := by
    have h : w₂.re = w₁.re - (k₁ : ℝ) := by simp [w₂]
    rw [h, hsStar_re]; linarith [Int.lt_floor_add_one (w₁.re - (1 + τ.re) / 2 + 1 / 2)]
  obtain ⟨S, z₀, w_rect, hsStar_rect, hw₂_rect, hS_mem, hsumN⟩ :=
    exists_rect_sum_analyticOrderNatAt_eq_one τ w₂ hw₂_re_lo hw₂_re_lt
      (hw₂_im.symm ▸ hw₁_im_nonneg) (hw₂_im.symm ▸ hw₁_im_lt)
  have hsStar_zero : jacobiTheta₂ sStar (τ : ℂ) = 0 := jacobiTheta₂_half_one_add_tau_eq_zero τ
  have hw₂_eq : w₂ = sStar := by
    by_contra hne
    have hsub :
        ({sStar, w₂} : Finset ℂ) ⊆ S.filter (· ∈ _root_.Complex.Rectangle z₀ w_rect) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hS_mem sStar hsStar_rect hsStar_zero, hsStar_rect⟩
      · exact Finset.mem_filter.mpr ⟨hS_mem w₂ hw₂_rect hw₂_zero, hw₂_rect⟩
    have hle :
        ∑ s ∈ ({sStar, w₂} : Finset ℂ), analyticOrderNatAt (fun z ↦ jacobiTheta₂ z (τ : ℂ)) s ≤
          ∑ s ∈ S.filter (· ∈ _root_.Complex.Rectangle z₀ w_rect),
            analyticOrderNatAt (fun z ↦ jacobiTheta₂ z (τ : ℂ)) s :=
              Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_pair (Ne.symm hne), hsumN] at hle
    have := one_le_analyticOrderNatAt_of_zero τ hsStar_zero
    have := one_le_analyticOrderNatAt_of_zero τ hw₂_zero; omega
  refine ⟨k₁, n₀, ?_⟩
  rw [show w = w₂ + (k₁ : ℂ) + (n₀ : ℂ) * (τ : ℂ) by dsimp only [w₂, w₁]; ring, hw₂_eq]

/-- Simplicity of the half-period zero `(1 + τ) / 2` of `jacobiTheta₂`: its analytic vanishing
order equals `1`. -/
theorem analyticOrderNatAt_jacobiTheta₂_half_one_add_tau (τ : UpperHalfPlane) :
    analyticOrderNatAt (fun z ↦ jacobiTheta₂ z (τ : ℂ)) ((1 + (τ : ℂ)) / 2) = 1 := by
  classical
  let sStar : ℂ := (1 + (τ : ℂ)) / 2
  have hsStar_im : sStar.im = τ.im / 2 := by simp [sStar, UpperHalfPlane.coe_im]
  have him_pos : 0 < τ.im := τ.im_pos
  obtain ⟨S, z₀, w_rect, hsStar_rect, _, hS_mem, hsumN⟩ :=
    exists_rect_sum_analyticOrderNatAt_eq_one τ sStar (by linarith) (by linarith)
      (by linarith) (by linarith)
  have hsStar_zero : jacobiTheta₂ sStar (τ : ℂ) = 0 := jacobiTheta₂_half_one_add_tau_eq_zero τ
  have hsStar_mem : sStar ∈ S.filter (· ∈ _root_.Complex.Rectangle z₀ w_rect) :=
    Finset.mem_filter.mpr ⟨hS_mem sStar hsStar_rect hsStar_zero, hsStar_rect⟩
  have hle : analyticOrderNatAt (fun z ↦ jacobiTheta₂ z (τ : ℂ)) sStar ≤ 1 := by
    rw [← hsumN]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hsStar_mem
  have hge := one_le_analyticOrderNatAt_of_zero τ hsStar_zero
  exact Nat.le_antisymm hle hge

/-- Exact pointwise meromorphic order of `jacobiTheta₂ · τ`: `1` on the zero lattice
`(1 + τ) / 2 + ℤ + τ ℤ` and `0` elsewhere. -/
theorem meromorphicOrderAt_jacobiTheta₂ (w : ℂ) (τ : UpperHalfPlane) :
    meromorphicOrderAt (fun z ↦ jacobiTheta₂ z (τ : ℂ)) w =
      @ite _ (∃ m n : ℤ, w = (1 + (τ : ℂ)) / 2 + (m : ℂ) + (n : ℂ) * (τ : ℂ))
        (Classical.propDecidable _) (1 : WithTop ℤ) (0 : WithTop ℤ) := by
  classical
  let f : ℂ → ℂ := fun z ↦ jacobiTheta₂ z (τ : ℂ)
  have hf_an : ∀ z : ℂ, AnalyticAt ℂ f z := fun z ↦ analyticOnNhd_jacobiTheta₂ τ z (Set.mem_univ z)
  by_cases hw : ∃ m n : ℤ, w = (1 + (τ : ℂ)) / 2 + (m : ℂ) + (n : ℂ) * (τ : ℂ)
  · simp only [hw, ↓reduceIte]
    obtain ⟨m, n, rfl⟩ := hw
    let sStar : ℂ := (1 + (τ : ℂ)) / 2
    have hord_ne_top : analyticOrderAt f sStar ≠ ⊤ := by
      rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero sStar hf_an]
      intro hf0
      obtain ⟨z, hz⟩ := jacobiTheta₂_not_identically_zero τ
      exact hz (congrFun hf0 z)
    have hord_sStar : meromorphicOrderAt f sStar = (1 : WithTop ℤ) := by
      rw [(hf_an sStar).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hord_ne_top,
        analyticOrderNatAt_jacobiTheta₂_half_one_add_tau τ]
      simp
    let c : ℂ := (m : ℂ) + (n : ℂ) * (τ : ℂ)
    let g : ℂ → ℂ := fun z ↦
      _root_.Complex.exp (-Real.pi * _root_.Complex.I * (τ : ℂ) * (n : ℂ) ^ 2 -
        2 * Real.pi * _root_.Complex.I * (n : ℂ) * z)
    have hcomp : f ∘ (· + c) = g * f := by
      ext z
      change jacobiTheta₂ (z + c) (τ : ℂ) = g z * jacobiTheta₂ z (τ : ℂ)
      rw [show z + c = z + (m : ℂ) + (n : ℂ) * (τ : ℂ) by dsimp only [c]; ring,
        jacobiTheta₂_quasiPeriodic]
    have hg_an : AnalyticAt ℂ g sStar :=
      (_root_.Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
        (by fun_prop : Differentiable ℂ g).differentiableOn sStar (Set.mem_univ sStar)
    rw [show sStar + (m : ℂ) + (n : ℂ) * (τ : ℂ) = sStar + c by dsimp only [c]; ring,
      ← meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt (f := f) (c := c),
      hcomp, meromorphicOrderAt_mul_of_ne_zero hg_an (_root_.Complex.exp_ne_zero _),
      hord_sStar]
  · simp only [hw, ↓reduceIte]
    have hne : f w ≠ 0 := by rwa [ne_eq, jacobiTheta₂_eq_zero_iff]
    rw [(hf_an w).meromorphicOrderAt_eq, (hf_an w).analyticOrderAt_eq_zero.mpr hne]
    simp

/-! ### 3. Translated Jacobi Theta Function and Its Meromorphic Order -/

/-- Translated Jacobi theta function `z ↦ jacobiTheta₂ (z - (1 + τ) / 2 - x) τ`, whose zeros lie
at the translated lattice `x + ℤ + τ ℤ`. -/
def translatedJacobiTheta (x z : ℂ) (τ : UpperHalfPlane) : ℂ :=
  jacobiTheta₂ (z - (1 + (τ : ℂ)) / 2 - x) (τ : ℂ)

theorem translatedJacobiTheta_apply (x z : ℂ) (τ : UpperHalfPlane) :
    translatedJacobiTheta x z τ = jacobiTheta₂ (z - (1 + (τ : ℂ)) / 2 - x) (τ : ℂ) := by
  unfold translatedJacobiTheta; rfl

/-- For fixed `x : ℂ` and `τ : UpperHalfPlane`, `z ↦ translatedJacobiTheta x z τ` is entire. -/
@[fun_prop]
theorem differentiable_translatedJacobiTheta (x : ℂ) (τ : UpperHalfPlane) :
    Differentiable ℂ (fun z ↦ translatedJacobiTheta x z τ) :=
  fun z ↦ (differentiableAt_jacobiTheta₂_fst _ τ.im_pos).comp z
    ((differentiableAt_id.sub (differentiableAt_const _)).sub (differentiableAt_const _))

/-- Unit real periodicity of `translatedJacobiTheta x` under `z ↦ z + 1`. -/
theorem translatedJacobiTheta_add_one (x z : ℂ) (τ : UpperHalfPlane) :
    translatedJacobiTheta x (z + 1) τ = translatedJacobiTheta x z τ := by
  simp only [translatedJacobiTheta_apply]
  have harg : z + 1 - (1 + (τ : ℂ)) / 2 - x = (z - (1 + (τ : ℂ)) / 2 - x) + 1 := by ring
  rw [harg, jacobiTheta₂_add_left]

/-- Quasi-periodicity of `translatedJacobiTheta x` under `z ↦ z + τ`. -/
theorem translatedJacobiTheta_add_tau (x z : ℂ) (τ : UpperHalfPlane) :
    translatedJacobiTheta x (z + (τ : ℂ)) τ =
      _root_.Complex.exp
          (-Real.pi * _root_.Complex.I * (τ : ℂ) -
            2 * Real.pi * _root_.Complex.I * (z - (1 + (τ : ℂ)) / 2 - x)) *
        translatedJacobiTheta x z τ := by
  simp only [translatedJacobiTheta_apply]
  have harg : z + (τ : ℂ) - (1 + (τ : ℂ)) / 2 - x = (z - (1 + (τ : ℂ)) / 2 - x) + (τ : ℂ) := by
    ring
  rw [harg, jacobiTheta₂_add_left']; congr 2; ring

/-- Lattice quasi-periodicity of `translatedJacobiTheta x` under `z ↦ z + m + n τ` for
`m, n : ℤ`. -/
theorem translatedJacobiTheta_quasiPeriodic (x z : ℂ) (τ : UpperHalfPlane) (m n : ℤ) :
    translatedJacobiTheta x (z + (m : ℂ) + (n : ℂ) * (τ : ℂ)) τ =
      _root_.Complex.exp
          (-Real.pi * _root_.Complex.I * (τ : ℂ) * (n : ℂ) ^ 2 -
            2 * Real.pi * _root_.Complex.I * (n : ℂ) * (z - (1 + (τ : ℂ)) / 2 - x)) *
        translatedJacobiTheta x z τ := by
  simp only [translatedJacobiTheta_apply]
  have harg :
      z + (m : ℂ) + (n : ℂ) * (τ : ℂ) - (1 + (τ : ℂ)) / 2 - x =
        (z - (1 + (τ : ℂ)) / 2 - x) + (m : ℂ) + (n : ℂ) * (τ : ℂ) := by ring
  rw [harg, jacobiTheta₂_quasiPeriodic]

/-- `translatedJacobiTheta x` vanishes at every point `x + m + n τ` of the translated lattice. -/
theorem translatedJacobiTheta_zero_at_lattice (x : ℂ) (τ : UpperHalfPlane) (m n : ℤ) :
    translatedJacobiTheta x (x + (m : ℂ) + (n : ℂ) * (τ : ℂ)) τ = 0 := by
  simp only [translatedJacobiTheta_apply]
  have harg :
      x + (m : ℂ) + (n : ℂ) * (τ : ℂ) - (1 + (τ : ℂ)) / 2 - x =
        (1 + (τ : ℂ)) / 2 + (m - 1 : ℤ) + (n - 1 : ℤ) * (τ : ℂ) := by push_cast; ring
  rw [harg, jacobiTheta₂_lattice_zero]

/-- For every `x : ℂ` and `τ : UpperHalfPlane`, `translatedJacobiTheta x · τ` is not identically
zero. -/
theorem translatedJacobiTheta_not_identically_zero (x : ℂ) (τ : UpperHalfPlane) :
    ∃ z : ℂ, translatedJacobiTheta x z τ ≠ 0 := by
  obtain ⟨w, hw⟩ := jacobiTheta₂_not_identically_zero τ
  refine ⟨w + (1 + (τ : ℂ)) / 2 + x, ?_⟩
  simp only [translatedJacobiTheta_apply]
  have harg : w + (1 + (τ : ℂ)) / 2 + x - (1 + (τ : ℂ)) / 2 - x = w := by ring
  rwa [harg]

/-- Exact pointwise meromorphic order of `translatedJacobiTheta x · τ`: `1` on the translated
lattice `x + ℤ + τ ℤ` and `0` elsewhere. -/
theorem meromorphicOrderAt_translatedJacobiTheta (x z : ℂ) (τ : UpperHalfPlane) :
    meromorphicOrderAt (fun w ↦ translatedJacobiTheta x w τ) z =
      @ite _ (∃ m n : ℤ, z = x + (m : ℂ) + (n : ℂ) * (τ : ℂ))
        (Classical.propDecidable _) (1 : WithTop ℤ) (0 : WithTop ℤ) := by
  classical
  let c : ℂ := (1 + (τ : ℂ)) / 2 + x
  have hfun : (fun w ↦ translatedJacobiTheta x w τ) =
      (fun u ↦ jacobiTheta₂ u (τ : ℂ)) ∘ (· - c) := by
    ext w; simp [translatedJacobiTheta_apply, c, sub_sub]
  rw [hfun, meromorphicOrderAt_comp_sub_const_eq_meromorphicOrderAt,
    meromorphicOrderAt_jacobiTheta₂]
  have heq :
      (∃ m n : ℤ, z - c = (1 + (τ : ℂ)) / 2 + (m : ℂ) + (n : ℂ) * (τ : ℂ)) ↔
        (∃ m n : ℤ, z = x + (m : ℂ) + (n : ℂ) * (τ : ℂ)) := by
    constructor
    · rintro ⟨m, n, h⟩
      refine ⟨m + 1, n + 1, ?_⟩
      have hz : z = (z - c) + c := by ring
      rw [hz, h]; dsimp only [c]; push_cast; ring
    · rintro ⟨m, n, rfl⟩
      refine ⟨m - 1, n - 1, ?_⟩
      dsimp only [c]; push_cast; ring
  simp only [heq]

end

end Complex

end PaperLib
