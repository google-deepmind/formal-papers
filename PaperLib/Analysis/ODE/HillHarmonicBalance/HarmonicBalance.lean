/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.HillHarmonicBalance.Companion
public import PaperLib.Analysis.ODE.HillHarmonicBalance.FloquetModes
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Hill Harmonic Balance, Finite Truncation Residuals, Brillouin Filtering, and Witnesses

This module develops the infinite-dimensional Hill harmonic-balance operator `ODE.hillApply`, its
exact equivalence with `C¹` weighted-summable `ODE.floquetSeries` ODE solutions, finite matrix
truncations `ODE.hillTruncMatrix` with spillover frequency support and edge-mode residual bounds,
Brillouin shift covariance and window orbit-copy bounds, and concrete harmonic-oscillator and
irrational-frequency witnesses.

## Main declarations

* `ODE.hillFourierEval`, `ODE.floquetSeries`, `ODE.hillApply`,
  `ODE.hasDerivAt_floquetSeries_iff_hillApply`: infinite Hill harmonic-balance equivalence.
* `ODE.hillTruncIndex`, `ODE.hillTruncPad`, `ODE.hillTruncMatrix`, `ODE.card_hillTrunc_prod`,
  `ODE.hillTruncMatrix_mulVec_apply`, `ODE.hasDerivAt_truncFloquetPoly_sub_residual`,
  `ODE.truncFloquetResidual_support`, `ODE.norm_truncFloquetPoly_residual_le`: finite Hill
  truncation, spillover band support, and edge-mode residual norm bound.
* `ODE.summable_weighted_shift`, `ODE.floquetSeries_shift`, `ODE.hillApply_shift`,
  `ODE.hillApply_shift_eig`, `ODE.IsInFirstBrillouinWindow`,
  `ODE.isInFirstBrillouinWindow_of_mem_Ico`, `ODE.eq_of_isInFirstBrillouinWindow_zero`,
  `ODE.exists_alt_of_isInFirstBrillouinWindow`: Brillouin shift covariance and window copy bounds.
* `ODE.exists_hillHarmonicBalance_oscillator_witness`,
  `ODE.exists_hillHarmonicBalance_irrational_nonperiodic_witness`: concrete `2 × 2` oscillator
  and irrational two-harmonic witnesses.

## References

* Helen E. Read, Giada Risso, Adel Djellouli, Katia Bertoldi, Arnaud Lazarus, *Wave-number
  lock-in in buckled elastic structures: an analogue to parametric instabilities*,
  arXiv:2509.01805 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.Operator Real Topology

namespace ODE

section HillHarmonicBalance

/-- Finite trigonometric matrix evaluation
`hillFourierEval S J Ω ξ = ∑ k ∈ S, exp (I * k * Ω * ξ) • J k`. -/
noncomputable def hillFourierEval {n : Type*} (S : Finset ℤ) (J : ℤ → Matrix n n ℂ) (Ω : ℝ)
    (ξ : ℝ) : Matrix n n ℂ :=
  ∑ k ∈ S, Complex.exp (Complex.I * (k : ℂ) * (Ω : ℂ) * (ξ : ℂ)) • J k

/-- Unfolded finite-sum formula for `ODE.hillFourierEval`. -/
theorem hillFourierEval_def {n : Type*} (S : Finset ℤ) (J : ℤ → Matrix n n ℂ) (Ω : ℝ)
    (ξ : ℝ) : hillFourierEval S J Ω ξ =
      ∑ k ∈ S, Complex.exp (Complex.I * (k : ℂ) * (Ω : ℂ) * (ξ : ℂ)) • J k := rfl

/-- Entrywise evaluation of `ODE.hillFourierEval`. -/
@[simp, grind =] theorem hillFourierEval_apply {n : Type*} (S : Finset ℤ)
    (J : ℤ → Matrix n n ℂ) (Ω : ℝ) (ξ : ℝ) (i j : n) :
    hillFourierEval S J Ω ξ i j =
      ∑ k ∈ S, Complex.exp (Complex.I * (k : ℂ) * (Ω : ℂ) * (ξ : ℂ)) * J k i j := by
  simp [hillFourierEval_def, Matrix.sum_apply, Matrix.smul_apply]

/-- Infinite Floquet Fourier series
`floquetSeries r Ω s ξ = ∑' h : ℤ, exp ((I * h * Ω + s) * ξ) • r h`. -/
noncomputable def floquetSeries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r : ℤ → E) (Ω : ℝ) (s : ℂ) (ξ : ℝ) : E :=
  ∑' h : ℤ, Complex.exp ((Complex.I * (h : ℂ) * (Ω : ℂ) + s) * (ξ : ℂ)) • r h

/-- Unfolded function-level formula for `ODE.floquetSeries`. -/
theorem floquetSeries_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r : ℤ → E) (Ω : ℝ) (s : ℂ) : floquetSeries r Ω s =
      fun ξ : ℝ ↦ ∑' h : ℤ, Complex.exp ((Complex.I * (h : ℂ) * (Ω : ℂ) + s) * (ξ : ℂ)) • r h :=
  rfl

/-- Pointwise evaluation formula for `ODE.floquetSeries`. -/
@[simp, grind =] theorem floquetSeries_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (r : ℤ → E) (Ω : ℝ) (s : ℂ) (ξ : ℝ) : floquetSeries r Ω s ξ =
      ∑' h : ℤ, Complex.exp ((Complex.I * (h : ℂ) * (Ω : ℂ) + s) * (ξ : ℂ)) • r h := rfl

/-- The **Hill harmonic-balance operator** acting on a sequence `r : ℤ → n → ℂ`:
`(hillApply S J Ω r) h = (∑ k ∈ S, J k *ᵥ r (h - k)) - (I * h * Ω) • r h`. -/
def hillApply {n : Type*} [Fintype n] (S : Finset ℤ) (J : ℤ → Matrix n n ℂ) (Ω : ℝ)
    (r : ℤ → n → ℂ) (h : ℤ) : n → ℂ :=
  (∑ k ∈ S, J k *ᵥ r (h - k)) - (Complex.I * (h : ℂ) * (Ω : ℂ)) • r h

/-- Unfolded formula for `ODE.hillApply`. -/
theorem hillApply_def {n : Type*} [Fintype n] (S : Finset ℤ) (J : ℤ → Matrix n n ℂ) (Ω : ℝ)
    (r : ℤ → n → ℂ) (h : ℤ) : hillApply S J Ω r h =
      (∑ k ∈ S, J k *ᵥ r (h - k)) - (Complex.I * (h : ℂ) * (Ω : ℂ)) • r h := rfl

/-- Coordinate evaluation of `ODE.hillApply`. -/
@[simp, grind =] theorem hillApply_apply {n : Type*} [Fintype n] (S : Finset ℤ)
    (J : ℤ → Matrix n n ℂ) (Ω : ℝ) (r : ℤ → n → ℂ) (h : ℤ) (a : n) :
    hillApply S J Ω r h a =
      (∑ k ∈ S, (J k *ᵥ r (h - k)) a) - Complex.I * (h : ℂ) * (Ω : ℂ) * r h a := by
  simp [hillApply_def, Finset.sum_apply]

private theorem hasDerivAt_cexp_const_mul (s : ℂ) (ξ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (s * (t : ℂ))) (s * Complex.exp (s * (ξ : ℂ))) ξ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ s * (t : ℂ)) s ξ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := ξ)).const_mul s
  simpa [mul_comm] using hlin.cexp

private theorem summable_norm_of_weighted_summable {E : Type*} [NormedAddCommGroup E]
    {r : ℤ → E} (hr : Summable (fun h : ℤ ↦ (|(h : ℝ)| + 1) * ‖r h‖)) :
    Summable (fun h : ℤ ↦ ‖r h‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun h ↦ by
    have h1 : (1 : ℝ) ≤ |(h : ℝ)| + 1 := le_add_of_nonneg_left (abs_nonneg _)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (norm_nonneg (r h))) hr

private theorem summable_floquetSeries_term {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {r : ℤ → E} (hr_norm : Summable (fun h : ℤ ↦ ‖r h‖))
    (Ω : ℝ) (s : ℂ) (ξ : ℝ) :
    Summable (fun h : ℤ ↦ Complex.exp ((Complex.I * (h : ℂ) * (Ω : ℂ) + s) * (ξ : ℂ)) • r h) := by
  refine Summable.of_norm ?_
  have heq : (fun h : ℤ ↦
      ‖Complex.exp ((Complex.I * (h : ℂ) * (Ω : ℂ) + s) * (ξ : ℂ)) • r h‖) =
      fun h : ℤ ↦ Real.exp (s.re * ξ) * ‖r h‖ := by
    ext h; rw [norm_smul, Complex.norm_exp]; simp
  rw [heq]; exact hr_norm.mul_left _

private theorem hasDerivAt_floquetSeries_term {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (r : ℤ → E) (Ω : ℝ) (s : ℂ) (h : ℤ) (ξ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ Complex.exp ((Complex.I * (h : ℂ) * (Ω : ℂ) + s) * (t : ℂ)) • r h)
      (((Complex.I * (h : ℂ) * (Ω : ℂ) + s) *
          Complex.exp ((Complex.I * (h : ℂ) * (Ω : ℂ) + s) * (ξ : ℂ))) • r h) ξ := by
  simpa using (hasDerivAt_cexp_const_mul (Complex.I * (h : ℂ) * (Ω : ℂ) + s) ξ).smul_const (r h)

private theorem norm_freq_add_le {Ω : ℝ} (hΩ : 0 < Ω) (s : ℂ) (h : ℤ) :
    ‖Complex.I * (h : ℂ) * (Ω : ℂ) + s‖ ≤ max Ω ‖s‖ * (|(h : ℝ)| + 1) := by
  calc ‖Complex.I * (h : ℂ) * (Ω : ℂ) + s‖
      ≤ ‖Complex.I * (h : ℂ) * (Ω : ℂ)‖ + ‖s‖ := norm_add_le _ _
    _ = Ω * |(h : ℝ)| + ‖s‖ := by
        simp [Complex.norm_real, Complex.norm_intCast, abs_of_pos hΩ, mul_comm]
    _ ≤ max Ω ‖s‖ * |(h : ℝ)| + max Ω ‖s‖ * 1 := by
        gcongr
        · exact le_max_left Ω ‖s‖
        · rw [mul_one]; exact le_max_right Ω ‖s‖
    _ = max Ω ‖s‖ * (|(h : ℝ)| + 1) := by ring

private theorem hasDerivAt_floquetSeries_raw {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {Ω : ℝ} (hΩ : 0 < Ω) (s : ℂ) {r : ℤ → E}
    (hr : Summable (fun h : ℤ ↦ (|(h : ℝ)| + 1) * ‖r h‖)) (ξ₀ : ℝ) :
    HasDerivAt (floquetSeries r Ω s)
      (∑' h : ℤ, Complex.exp ((Complex.I * (h : ℂ) * (Ω : ℂ) + s) * (ξ₀ : ℂ)) •
        ((Complex.I * (h : ℂ) * (Ω : ℂ) + s) • r h)) ξ₀ := by
  let t : Set ℝ := Set.Ioo (ξ₀ - 1) (ξ₀ + 1)
  let M : ℝ := Real.exp (|s.re| * (|ξ₀| + 1))
  let C : ℝ := M * max Ω ‖s‖
  have hr_norm : Summable (fun h : ℤ ↦ ‖r h‖) := summable_norm_of_weighted_summable hr
  have hg_bound : ∀ (h : ℤ) (ξ : ℝ), ξ ∈ t →
      ‖((Complex.I * (h : ℂ) * (Ω : ℂ) + s) *
          Complex.exp ((Complex.I * (h : ℂ) * (Ω : ℂ) + s) * (ξ : ℂ))) • r h‖ ≤
        C * ((|(h : ℝ)| + 1) * ‖r h‖) := fun h ξ hξ ↦ by
    have hξ_abs : |ξ| ≤ |ξ₀| + 1 := abs_le.2
      ⟨by linarith [neg_le_abs ξ₀, hξ.1], by linarith [le_abs_self ξ₀, hξ.2]⟩
    have hre_le : s.re * ξ ≤ |s.re| * (|ξ₀| + 1) :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hξ_abs (abs_nonneg _))
    have hexp_le : ‖Complex.exp ((Complex.I * (h : ℂ) * (Ω : ℂ) + s) * (ξ : ℂ))‖ ≤ M := by
      rw [Complex.norm_exp, show ((Complex.I * (h : ℂ) * (Ω : ℂ) + s) * (ξ : ℂ)).re = s.re * ξ by
        simp]; exact Real.exp_le_exp.2 hre_le
    have hfreq_le := norm_freq_add_le hΩ s h
    rw [norm_smul, norm_mul]
    calc ‖Complex.I * (h : ℂ) * (Ω : ℂ) + s‖ *
          ‖Complex.exp ((Complex.I * (h : ℂ) * (Ω : ℂ) + s) * (ξ : ℂ))‖ * ‖r h‖
        ≤ (max Ω ‖s‖ * (|(h : ℝ)| + 1)) * M * ‖r h‖ := by gcongr
      _ = C * ((|(h : ℝ)| + 1) * ‖r h‖) := by dsimp [C]; ring
  have hmem : ξ₀ ∈ t := ⟨by linarith, by linarith⟩
  refine (hasDerivAt_tsum_of_isPreconnected (t := t) (hr.mul_left C) isOpen_Ioo
    isPreconnected_Ioo (fun h ξ _ ↦ hasDerivAt_floquetSeries_term r Ω s h ξ) hg_bound
    hmem (summable_floquetSeries_term hr_norm Ω s ξ₀) hmem).congr_deriv ?_
  exact tsum_congr fun h ↦ by rw [smul_smul, mul_comm (Complex.exp _)]

private noncomputable def mulVecCLM {n : Type*} [Fintype n] (M : Matrix n n ℂ) :
    (n → ℂ) →L[ℂ] (n → ℂ) :=
  { toLinearMap := Matrix.mulVecLin M
    cont := continuous_pi fun i ↦ by
      have hterm : ∀ j : n, Continuous (fun v : n → ℂ ↦ M i j * v j) :=
        fun j ↦ continuous_const.mul (continuous_apply j)
      change Continuous (fun v : n → ℂ ↦ ∑ j : n, M i j * v j); fun_prop }

private theorem mulVecCLM_apply {n : Type*} [Fintype n] (M : Matrix n n ℂ) (v : n → ℂ) :
    mulVecCLM M v = M *ᵥ v := rfl

private theorem hillFourierEval_mulVec_floquetSeries {n : Type*} [Fintype n]
    (S : Finset ℤ) (J : ℤ → Matrix n n ℂ) (Ω : ℝ) (s : ℂ) {r : ℤ → n → ℂ}
    (hr_norm : Summable (fun h : ℤ ↦ ‖r h‖)) (ξ : ℝ) :
    hillFourierEval S J Ω ξ *ᵥ floquetSeries r Ω s ξ =
      ∑' h : ℤ, Complex.exp ((Complex.I * (h : ℂ) * (Ω : ℂ) + s) * (ξ : ℂ)) •
        (∑ k ∈ S, J k *ᵥ r (h - k)) := by
  have hsum_r := summable_floquetSeries_term hr_norm Ω s ξ
  have hshift (k m : ℤ) :
      Complex.exp (Complex.I * (k : ℂ) * (Ω : ℂ) * (ξ : ℂ)) •
          (J k *ᵥ (Complex.exp ((Complex.I * (m : ℂ) * (Ω : ℂ) + s) * (ξ : ℂ)) • r m)) =
        Complex.exp ((Complex.I * ((m + k : ℤ) : ℂ) * (Ω : ℂ) + s) * (ξ : ℂ)) •
          (J k *ᵥ r ((m + k) - k)) := by
    rw [Matrix.mulVec_smul, smul_smul, ← Complex.exp_add, add_sub_cancel_right]
    congr 2; push_cast; ring
  have hterm_sum (k : ℤ) : Summable (fun h : ℤ ↦
      Complex.exp ((Complex.I * (h : ℂ) * (Ω : ℂ) + s) * (ξ : ℂ)) • (J k *ᵥ r (h - k))) := by
    have h1 := (((mulVecCLM (J k)).summable hsum_r).const_smul
      (Complex.exp (Complex.I * (k : ℂ) * (Ω : ℂ) * (ξ : ℂ))))
    rw [← (Equiv.addRight k).summable_iff]
    exact h1.congr fun m ↦ hshift k m
  rw [hillFourierEval_def, Matrix.sum_mulVec]
  calc ∑ k ∈ S, (Complex.exp (Complex.I * (k : ℂ) * (Ω : ℂ) * (ξ : ℂ)) • J k) *ᵥ
        floquetSeries r Ω s ξ
      = ∑ k ∈ S, ∑' h : ℤ,
          Complex.exp ((Complex.I * (h : ℂ) * (Ω : ℂ) + s) * (ξ : ℂ)) • (J k *ᵥ r (h - k)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Matrix.smul_mulVec, floquetSeries_apply, ← mulVecCLM_apply,
            (mulVecCLM (J k)).map_tsum hsum_r, ← tsum_const_smul'']
          conv_rhs => rw [← (Equiv.addRight k).tsum_eq]
          exact tsum_congr fun m ↦ hshift k m
    _ = ∑' h : ℤ, ∑ k ∈ S,
          Complex.exp ((Complex.I * (h : ℂ) * (Ω : ℂ) + s) * (ξ : ℂ)) • (J k *ᵥ r (h - k)) :=
          (Summable.tsum_finsetSum (fun k _ ↦ hterm_sum k)).symm
    _ = ∑' h : ℤ, Complex.exp ((Complex.I * (h : ℂ) * (Ω : ℂ) + s) * (ξ : ℂ)) •
          (∑ k ∈ S, J k *ᵥ r (h - k)) := tsum_congr fun h ↦ Finset.smul_sum.symm

private theorem eq_of_tsum_cexp_eq {n : Type*} [Fintype n] {Ω : ℝ} (hΩ : 0 < Ω) (s : ℂ)
    {c₁ c₂ : ℤ → n → ℂ} (h1 : Summable (fun h ↦ ‖c₁ h‖)) (h2 : Summable (fun h ↦ ‖c₂ h‖))
    (heq : ∀ ξ : ℝ,
      (∑' h : ℤ, Complex.exp ((Complex.I * (h : ℂ) * (Ω : ℂ) + s) * (ξ : ℂ)) • c₁ h) =
      (∑' h : ℤ, Complex.exp ((Complex.I * (h : ℂ) * (Ω : ℂ) + s) * (ξ : ℂ)) • c₂ h)) :
    c₁ = c₂ := by
  let T : ℝ := 2 * Real.pi / Ω
  have : Fact (0 < T) := ⟨div_pos Real.two_pi_pos hΩ⟩
  have hfun_eq : (fun x : AddCircle T ↦ ∑' h : ℤ, AddCircle.fourier h x • c₁ h) =
      (fun x : AddCircle T ↦ ∑' h : ℤ, AddCircle.fourier h x • c₂ h) := by
    ext x a; obtain ⟨ξ, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hfactor (c : ℤ → n → ℂ) :
        (∑' h : ℤ, Complex.exp ((Complex.I * (h : ℂ) * (Ω : ℂ) + s) * (ξ : ℂ)) • c h) =
          Complex.exp (s * (ξ : ℂ)) •
            ∑' h : ℤ, AddCircle.fourier h (ξ : AddCircle T) • c h := by
      rw [← tsum_const_smul'']; refine tsum_congr fun h ↦ ?_
      rw [smul_smul, AddCircle.fourier_coe_apply, ← Complex.exp_add]
      congr 2; dsimp only [T]; push_cast; field_simp [Real.pi_ne_zero, hΩ.ne']; ring
    have h12' :
        Complex.exp (s * (ξ : ℂ)) • (∑' h : ℤ, AddCircle.fourier h (ξ : AddCircle T) • c₁ h) =
        Complex.exp (s * (ξ : ℂ)) • (∑' h : ℤ, AddCircle.fourier h (ξ : AddCircle T) • c₂ h) := by
      simpa only [hfactor] using heq ξ
    have hcancel := congrArg (Complex.exp (-(s * (ξ : ℂ))) • ·) h12'
    simp only [smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul] at hcancel
    exact congrFun hcancel a
  have hfc1 := AddCircle.fourierCoeff_tsum_fourier_smul (T := T) h1
  rw [hfun_eq] at hfc1
  exact hfc1.symm.trans (AddCircle.fourierCoeff_tsum_fourier_smul (T := T) h2)

/-- **Hill harmonic-balance equivalence for `C¹` Floquet Fourier series.** For `0 < Ω` and
weighted-summable coefficients `∑' h, (|h| + 1) ‖r h‖ < ∞`, `floquetSeries r Ω s` solves the
periodic linear ODE `Y'(ξ) = hillFourierEval S J Ω ξ *ᵥ Y(ξ)` on `ℝ` if and only if
`hillApply S J Ω r h = s • r h` for every `h : ℤ`. -/
theorem hasDerivAt_floquetSeries_iff_hillApply {n : Type*} [Fintype n]
    {S : Finset ℤ} {J : ℤ → Matrix n n ℂ} {Ω : ℝ} (hΩ : 0 < Ω) {s : ℂ} {r : ℤ → n → ℂ}
    (hr : Summable (fun h : ℤ ↦ (|(h : ℝ)| + 1) * ‖r h‖)) :
    (∀ ξ : ℝ, HasDerivAt (floquetSeries r Ω s)
        (hillFourierEval S J Ω ξ *ᵥ floquetSeries r Ω s ξ) ξ) ↔
      ∀ h : ℤ, hillApply S J Ω r h = s • r h := by
  have hr_norm := summable_norm_of_weighted_summable hr
  have hc_iff : (∀ h : ℤ, hillApply S J Ω r h = s • r h) ↔
      (fun h : ℤ ↦ (Complex.I * (h : ℂ) * (Ω : ℂ) + s) • r h) =
        (fun h : ℤ ↦ ∑ k ∈ S, J k *ᵥ r (h - k)) := by
    constructor
    · intro hh; ext h a; have hh' := congrFun (hh h) a
      simp only [hillApply_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh'
      simp only [Pi.smul_apply, smul_eq_mul, add_mul]; linear_combination -hh'
    · intro hceq h; rw [hillApply_def, ← congrFun hceq h, add_smul, add_sub_cancel_left]
  rw [hc_iff]
  constructor
  · intro hode
    have hnorm1 : Summable (fun h : ℤ ↦ ‖(Complex.I * (h : ℂ) * (Ω : ℂ) + s) • r h‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun h ↦ by
        rw [norm_smul]
        calc ‖Complex.I * (h : ℂ) * (Ω : ℂ) + s‖ * ‖r h‖
            ≤ (max Ω ‖s‖ * (|(h : ℝ)| + 1)) * ‖r h‖ := by gcongr; exact norm_freq_add_le hΩ s h
          _ = max Ω ‖s‖ * ((|(h : ℝ)| + 1) * ‖r h‖) := by ring) (hr.mul_left (max Ω ‖s‖))
    have hnorm2 : Summable (fun h : ℤ ↦ ‖∑ k ∈ S, J k *ᵥ r (h - k)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun h ↦ norm_sum_le S _)
        (summable_sum fun k _ ↦ Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun h ↦ (mulVecCLM (J k)).le_opNorm (r (h - k)))
          (((Equiv.subRight k).summable_iff.2 hr_norm).mul_left ‖mulVecCLM (J k)‖))
    refine eq_of_tsum_cexp_eq hΩ s hnorm1 hnorm2 fun ξ ↦ ?_
    rw [← hillFourierEval_mulVec_floquetSeries S J Ω s hr_norm ξ]
    exact (hasDerivAt_floquetSeries_raw hΩ s hr ξ).unique (hode ξ)
  · intro hceq ξ
    refine (hasDerivAt_floquetSeries_raw hΩ s hr ξ).congr_deriv ?_
    rw [hillFourierEval_mulVec_floquetSeries S J Ω s hr_norm ξ]
    exact tsum_congr fun h ↦ by rw [congrFun hceq h]

/-- Centered harmonic index `(i : ℤ) - M` mapping `Fin (2 * M + 1)` bijectively onto
`[-M, M] ∩ ℤ`. -/
def hillTruncIndex (M : ℕ) (i : Fin (2 * M + 1)) : ℤ := (i : ℤ) - (M : ℤ)

/-- Unfolded formula for `ODE.hillTruncIndex`. -/
theorem hillTruncIndex_def (M : ℕ) (i : Fin (2 * M + 1)) :
    hillTruncIndex M i = (i : ℤ) - (M : ℤ) := rfl

/-- Boundedness of `ODE.hillTruncIndex`: `|hillTruncIndex M i| ≤ M` for all
`i : Fin (2 * M + 1)`. -/
theorem abs_hillTruncIndex_le (M : ℕ) (i : Fin (2 * M + 1)) :
    |hillTruncIndex M i| ≤ (M : ℤ) := by rw [hillTruncIndex_def, abs_le]; omega

private theorem hillTruncIndex_injective (M : ℕ) : Function.Injective (hillTruncIndex M) :=
  fun _ _ hij ↦ Fin.ext (by simp only [hillTruncIndex_def] at hij; omega)

private theorem exists_hillTruncIndex_eq {M : ℕ} {h : ℤ} (hh : |h| ≤ (M : ℤ)) :
    ∃ i : Fin (2 * M + 1), hillTruncIndex M i = h := by
  have hbounds := abs_le.1 hh
  exact ⟨⟨(h + (M : ℤ)).toNat, by omega⟩, by simp only [hillTruncIndex_def]; omega⟩

private theorem sum_hillTruncIndex_ite {α : Type*} [AddCommMonoid α] (M : ℕ) (h : ℤ)
    (g : Fin (2 * M + 1) → α) :
    (∑ j : Fin (2 * M + 1), if hillTruncIndex M j = h then g j else 0) =
      if hh : |h| ≤ (M : ℤ) then g (exists_hillTruncIndex_eq hh).choose else 0 := by
  classical
  split_ifs with hh
  · let j₀ := (exists_hillTruncIndex_eq hh).choose
    have hj₀ : hillTruncIndex M j₀ = h := (exists_hillTruncIndex_eq hh).choose_spec
    have heq : ∀ j : Fin (2 * M + 1),
        (if hillTruncIndex M j = h then g j else 0) = if j = j₀ then g j₀ else 0 := fun j ↦ by
      by_cases hij : j = j₀
      · subst hij; simp [hj₀]
      · simp [hij, show hillTruncIndex M j ≠ h from
          fun heq ↦ hij (hillTruncIndex_injective M (heq.trans hj₀.symm))]
    simp_rw [heq]; simp [j₀]
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [show hillTruncIndex M j ≠ h from fun heq ↦ hh (heq ▸ abs_hillTruncIndex_le M j)]

/-- Zero-padding a finite-truncation vector `v : Fin (2 * M + 1) × n → ℂ` to a bi-infinite
harmonic sequence `ℤ → n → ℂ`. -/
def hillTruncPad {n : Type*} (M : ℕ) (v : Fin (2 * M + 1) × n → ℂ) (h : ℤ) : n → ℂ :=
  ∑ j : Fin (2 * M + 1), if hillTruncIndex M j = h then (fun a ↦ v (j, a)) else 0

/-- Unfolded formula for `ODE.hillTruncPad`. -/
theorem hillTruncPad_def {n : Type*} (M : ℕ) (v : Fin (2 * M + 1) × n → ℂ) (h : ℤ) :
    hillTruncPad M v h =
      ∑ j : Fin (2 * M + 1), if hillTruncIndex M j = h then (fun a ↦ v (j, a)) else 0 := rfl

/-- Evaluating `ODE.hillTruncPad` at an in-range harmonic index `hillTruncIndex M i` recovers
`fun a ↦ v (i, a)`. -/
@[simp, grind =] theorem hillTruncPad_hillTruncIndex {n : Type*} (M : ℕ)
    (v : Fin (2 * M + 1) × n → ℂ) (i : Fin (2 * M + 1)) :
    hillTruncPad M v (hillTruncIndex M i) = fun a ↦ v (i, a) := by
  rw [hillTruncPad_def]
  have heq : ∀ j : Fin (2 * M + 1),
      (if hillTruncIndex M j = hillTruncIndex M i then (fun a ↦ v (j, a)) else 0) =
        if j = i then (fun a ↦ v (i, a)) else 0 := fun j ↦ by
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, show hillTruncIndex M j ≠ hillTruncIndex M i from
        fun h ↦ hij (hillTruncIndex_injective M h)]
  simp_rw [heq]; simp

/-- `ODE.hillTruncPad M v` vanishes identically outside `[-M, M]`. -/
theorem hillTruncPad_eq_zero_of_lt {n : Type*} (M : ℕ) (v : Fin (2 * M + 1) × n → ℂ)
    {h : ℤ} (hh : (M : ℤ) < |h|) : hillTruncPad M v h = 0 := by
  rw [hillTruncPad_def]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  simp [show hillTruncIndex M j ≠ h from
    fun heq ↦ (lt_irrefl _) ((heq ▸ abs_hillTruncIndex_le M j).trans_lt hh)]

/-- The finite-dimensional `((2 * M + 1) * |n|) × ((2 * M + 1) * |n|)` Hill truncation matrix
on harmonics `-M, ..., M`. -/
def hillTruncMatrix {n : Type*} [DecidableEq n] (M : ℕ) (S : Finset ℤ)
    (J : ℤ → Matrix n n ℂ) (Ω : ℝ) :
    Matrix (Fin (2 * M + 1) × n) (Fin (2 * M + 1) × n) ℂ :=
  Matrix.of fun ia jb ↦
    (if hillTruncIndex M ia.1 - hillTruncIndex M jb.1 ∈ S
      then J (hillTruncIndex M ia.1 - hillTruncIndex M jb.1) ia.2 jb.2 else 0) -
    (if ia = jb then Complex.I * (hillTruncIndex M ia.1 : ℂ) * (Ω : ℂ) else 0)

/-- Unfolded `Matrix.of` formula for `ODE.hillTruncMatrix`. -/
theorem hillTruncMatrix_def {n : Type*} [DecidableEq n] (M : ℕ) (S : Finset ℤ)
    (J : ℤ → Matrix n n ℂ) (Ω : ℝ) : hillTruncMatrix M S J Ω = Matrix.of fun ia jb ↦
    (if hillTruncIndex M ia.1 - hillTruncIndex M jb.1 ∈ S
      then J (hillTruncIndex M ia.1 - hillTruncIndex M jb.1) ia.2 jb.2 else 0) -
    (if ia = jb then Complex.I * (hillTruncIndex M ia.1 : ℂ) * (Ω : ℂ) else 0) := rfl

/-- Entrywise evaluation of `ODE.hillTruncMatrix`. -/
@[simp, grind =] theorem hillTruncMatrix_apply {n : Type*} [DecidableEq n] (M : ℕ)
    (S : Finset ℤ) (J : ℤ → Matrix n n ℂ) (Ω : ℝ) (ia jb : Fin (2 * M + 1) × n) :
    hillTruncMatrix M S J Ω ia jb =
      (if hillTruncIndex M ia.1 - hillTruncIndex M jb.1 ∈ S
        then J (hillTruncIndex M ia.1 - hillTruncIndex M jb.1) ia.2 jb.2 else 0) -
      (if ia = jb then Complex.I * (hillTruncIndex M ia.1 : ℂ) * (Ω : ℂ) else 0) := rfl

/-- Dimension count of the truncated Hill state space `Fin (2 * M + 1) × n`. -/
theorem card_hillTrunc_prod (M : ℕ) {n : Type*} [Fintype n] :
    Fintype.card (Fin (2 * M + 1) × n) = (2 * M + 1) * Fintype.card n := by simp

private theorem sum_hillTrunc_sub_mem {α : Type*} [AddCommMonoid α] (M : ℕ) (S : Finset ℤ)
    (h₀ : ℤ) (g : ℤ → Fin (2 * M + 1) → α) :
    (∑ j : Fin (2 * M + 1), if h₀ - hillTruncIndex M j ∈ S
      then g (h₀ - hillTruncIndex M j) j else 0) =
      ∑ k ∈ S, if hk : |h₀ - k| ≤ (M : ℤ)
        then g k (exists_hillTruncIndex_eq hk).choose else 0 := by
  classical
  have h1 (j : Fin (2 * M + 1)) : (if h₀ - hillTruncIndex M j ∈ S
      then g (h₀ - hillTruncIndex M j) j else 0) =
      ∑ k ∈ S, if h₀ - hillTruncIndex M j = k then g k j else 0 := by
    by_cases hmem : h₀ - hillTruncIndex M j ∈ S
    · simp [hmem]
    · simp only [hmem, ↓reduceIte]; symm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      split_ifs with heq
      · exact absurd (heq ▸ hk) hmem
      · rfl
  have h2 (k : ℤ) (_ : k ∈ S) :
      (∑ j : Fin (2 * M + 1), if h₀ - hillTruncIndex M j = k then g k j else 0) =
        if hk : |h₀ - k| ≤ (M : ℤ) then g k (exists_hillTruncIndex_eq hk).choose else 0 := by
    have heq (j : Fin (2 * M + 1)) :
        (if h₀ - hillTruncIndex M j = k then g k j else 0) =
          if hillTruncIndex M j = h₀ - k then g k j else 0 := by
      split_ifs <;> first | rfl | exfalso; omega
    simp_rw [heq, sum_hillTruncIndex_ite]
  rw [Finset.sum_congr rfl fun j _ ↦ h1 j, Finset.sum_comm]
  exact Finset.sum_congr rfl h2

/-- Action of `ODE.hillTruncMatrix M S J Ω` agrees with `ODE.hillApply S J Ω` on any harmonic
sequence agreeing with `v` on `[-M, M]` and vanishing outside `[-M, M]`. -/
theorem hillTruncMatrix_mulVec_apply_eq_hillApply {n : Type*} [Fintype n] [DecidableEq n]
    (M : ℕ) (S : Finset ℤ) (J : ℤ → Matrix n n ℂ) (Ω : ℝ) (v : Fin (2 * M + 1) × n → ℂ)
    (r : ℤ → n → ℂ) (hr_in : ∀ j : Fin (2 * M + 1), r (hillTruncIndex M j) = fun a ↦ v (j, a))
    (hr_out : ∀ h : ℤ, (M : ℤ) < |h| → r h = 0) (i : Fin (2 * M + 1)) (a : n) :
    (hillTruncMatrix M S J Ω *ᵥ v) (i, a) = hillApply S J Ω r (hillTruncIndex M i) a := by
  have hdiag : (∑ jb : Fin (2 * M + 1) × n,
      (if (i, a) = jb then Complex.I * (hillTruncIndex M i : ℂ) * (Ω : ℂ) else 0) * v jb) =
      Complex.I * (hillTruncIndex M i : ℂ) * (Ω : ℂ) * v (i, a) := by
    have heq (jb : Fin (2 * M + 1) × n) :
        (if (i, a) = jb then Complex.I * (hillTruncIndex M i : ℂ) * (Ω : ℂ) else 0) * v jb =
          if jb = (i, a) then Complex.I * (hillTruncIndex M i : ℂ) * (Ω : ℂ) * v (i, a) else 0 :=
      by by_cases h : jb = (i, a) <;> simp [h, eq_comm]
    simp_rw [heq]; simp
  have hprod : (hillTruncMatrix M S J Ω *ᵥ v) (i, a) =
      (∑ j : Fin (2 * M + 1), if hillTruncIndex M i - hillTruncIndex M j ∈ S
        then (J (hillTruncIndex M i - hillTruncIndex M j) *ᵥ (fun b ↦ v (j, b))) a else 0) -
        Complex.I * (hillTruncIndex M i : ℂ) * (Ω : ℂ) * v (i, a) := by
    simp only [Matrix.mulVec, dotProduct, hillTruncMatrix_apply, sub_mul, Finset.sum_sub_distrib]
    rw [hdiag, Fintype.sum_prod_type]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hmem : hillTruncIndex M i - hillTruncIndex M j ∈ S <;> simp [hmem]
  rw [hprod, hillApply_apply, hr_in i]; congr 1
  rw [sum_hillTrunc_sub_mem M S (hillTruncIndex M i) (fun k j ↦ (J k *ᵥ fun b ↦ v (j, b)) a)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hle
  · conv_rhs => rw [← (exists_hillTruncIndex_eq hle).choose_spec, hr_in]
  · rw [hr_out _ (lt_of_not_ge hle), Matrix.mulVec_zero, Pi.zero_apply]

/-- Action of `ODE.hillTruncMatrix M S J Ω` on `v` equals
`ODE.hillApply S J Ω (hillTruncPad M v)`. -/
theorem hillTruncMatrix_mulVec_apply {n : Type*} [Fintype n] [DecidableEq n] (M : ℕ)
    (S : Finset ℤ) (J : ℤ → Matrix n n ℂ) (Ω : ℝ) (v : Fin (2 * M + 1) × n → ℂ)
    (i : Fin (2 * M + 1)) (a : n) :
    (hillTruncMatrix M S J Ω *ᵥ v) (i, a) =
      hillApply S J Ω (hillTruncPad M v) (hillTruncIndex M i) a :=
  hillTruncMatrix_mulVec_apply_eq_hillApply M S J Ω v (hillTruncPad M v)
    (hillTruncPad_hillTruncIndex M v) (fun _ ↦ hillTruncPad_eq_zero_of_lt M v) i a

private theorem sum_hillTrunc_add_eq_sub {α : Type*} [AddCommMonoid α] (M : ℕ) (k : ℤ)
    (f : Fin (2 * M + 1) → ℤ → α) :
    (∑ i : Fin (2 * M + 1), if _hi : |hillTruncIndex M i + k| ≤ (M : ℤ)
      then f i (hillTruncIndex M i + k) else 0) =
      ∑ l : Fin (2 * M + 1), if hl : |hillTruncIndex M l - k| ≤ (M : ℤ)
        then f (exists_hillTruncIndex_eq hl).choose (hillTruncIndex M l) else 0 := by
  have h1 (i : Fin (2 * M + 1)) :
      (if _hi : |hillTruncIndex M i + k| ≤ (M : ℤ) then f i (hillTruncIndex M i + k) else 0) =
        ∑ l : Fin (2 * M + 1),
          if hillTruncIndex M l = hillTruncIndex M i + k then f i (hillTruncIndex M l) else 0 := by
    rw [sum_hillTruncIndex_ite M (hillTruncIndex M i + k) (fun l ↦ f i (hillTruncIndex M l))]
    split_ifs with hi <;> first | rw [(exists_hillTruncIndex_eq hi).choose_spec] | rfl
  have h2 (l : Fin (2 * M + 1)) :
      (∑ i : Fin (2 * M + 1),
          if hillTruncIndex M l = hillTruncIndex M i + k then f i (hillTruncIndex M l) else 0) =
        if hl : |hillTruncIndex M l - k| ≤ (M : ℤ)
          then f (exists_hillTruncIndex_eq hl).choose (hillTruncIndex M l) else 0 := by
    have heq (i : Fin (2 * M + 1)) :
        (if hillTruncIndex M l = hillTruncIndex M i + k then f i (hillTruncIndex M l) else 0) =
          if hillTruncIndex M i = hillTruncIndex M l - k then f i (hillTruncIndex M l) else 0 := by
      split_ifs <;> first | rfl | exfalso; omega
    simp_rw [heq, sum_hillTruncIndex_ite]
  rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ h2 l

/-- **Finite-truncation Floquet polynomial ODE with exact overflow residual.** If `v` is an
eigenvector of `hillTruncMatrix M S J Ω` with eigenvalue `s`, then the truncated Floquet
polynomial `truncPoly ξ = ∑ i, exp ((I * hillTruncIndex M i * Ω + s) * ξ) • (fun a ↦ v (i, a))`
satisfies `HasDerivAt truncPoly (hillFourierEval S J Ω ξ *ᵥ truncPoly ξ - residual ξ) ξ`, where
`residual ξ` sums the frequency-overflow pairs `(i, k) ∈ Fin (2 * M + 1) × S` with
`M < |hillTruncIndex M i + k|`. -/
theorem hasDerivAt_truncFloquetPoly_sub_residual {n : Type*} [Fintype n] [DecidableEq n] (M : ℕ)
    (S : Finset ℤ) (J : ℤ → Matrix n n ℂ) (Ω : ℝ) (s : ℂ)
    (v : Fin (2 * M + 1) × n → ℂ) (heig : hillTruncMatrix M S J Ω *ᵥ v = s • v) (ξ : ℝ) :
    let truncPoly : ℝ → n → ℂ := fun t : ℝ ↦ ∑ i : Fin (2 * M + 1),
      Complex.exp ((Complex.I * (hillTruncIndex M i : ℂ) * (Ω : ℂ) + s) * (t : ℂ)) •
        fun a ↦ v (i, a)
    let residual : ℝ → n → ℂ := fun t : ℝ ↦ ∑ i : Fin (2 * M + 1), ∑ k ∈ S,
      if (M : ℤ) < |hillTruncIndex M i + k| then
        Complex.exp ((Complex.I * ((hillTruncIndex M i + k : ℤ) : ℂ) * (Ω : ℂ) + s) * (t : ℂ)) •
          (J k *ᵥ fun a ↦ v (i, a)) else 0
    HasDerivAt truncPoly (hillFourierEval S J Ω ξ *ᵥ truncPoly ξ - residual ξ) ξ := by
  intro truncPoly residual
  have hderiv_poly : HasDerivAt truncPoly (∑ i : Fin (2 * M + 1),
      Complex.exp ((Complex.I * (hillTruncIndex M i : ℂ) * (Ω : ℂ) + s) * (ξ : ℂ)) •
        ((Complex.I * (hillTruncIndex M i : ℂ) * (Ω : ℂ) + s) • fun a ↦ v (i, a))) ξ :=
    (HasDerivAt.fun_sum (u := Finset.univ) (x := ξ) fun i _ ↦
      (hasDerivAt_cexp_const_mul (Complex.I * (hillTruncIndex M i : ℂ) * (Ω : ℂ) + s)
        ξ).smul_const (fun a ↦ v (i, a))).congr_deriv
      (Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_comm (Complex.exp _)])
  have hmode_eq (l : Fin (2 * M + 1)) :
      (Complex.I * (hillTruncIndex M l : ℂ) * (Ω : ℂ) + s) • (fun a ↦ v (l, a)) =
        ∑ k ∈ S, J k *ᵥ hillTruncPad M v (hillTruncIndex M l - k) := by
    ext a; have hl := congrFun heig (l, a)
    rw [hillTruncMatrix_mulVec_apply, hillApply_apply, hillTruncPad_hillTruncIndex] at hl
    simp only [Pi.smul_apply, smul_eq_mul] at hl
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, add_mul]; linear_combination -hl
  have hpoly_lhs : hillFourierEval S J Ω ξ *ᵥ truncPoly ξ =
      ∑ i : Fin (2 * M + 1), ∑ k ∈ S,
        Complex.exp ((Complex.I * ((hillTruncIndex M i + k : ℤ) : ℂ) * (Ω : ℂ) + s) * (ξ : ℂ)) •
          (J k *ᵥ fun a ↦ v (i, a)) := by
    dsimp only [truncPoly]; rw [hillFourierEval_def, Matrix.sum_mulVec]
    simp_rw [Matrix.smul_mulVec, ← mulVecCLM_apply, map_sum, Finset.smul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [mulVecCLM_apply, map_smul, smul_smul, ← Complex.exp_add]; congr 2; push_cast; ring
  have hsplit : hillFourierEval S J Ω ξ *ᵥ truncPoly ξ =
      (∑ i : Fin (2 * M + 1), ∑ k ∈ S, if _ : |hillTruncIndex M i + k| ≤ (M : ℤ) then
        Complex.exp ((Complex.I * ((hillTruncIndex M i + k : ℤ) : ℂ) * (Ω : ℂ) + s) * (ξ : ℂ)) •
          (J k *ᵥ fun a ↦ v (i, a)) else 0) + residual ξ := by
    rw [hpoly_lhs]; dsimp only [residual]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> first | simp; done | omega
  have hmain_eq : (∑ l : Fin (2 * M + 1),
      Complex.exp ((Complex.I * (hillTruncIndex M l : ℂ) * (Ω : ℂ) + s) * (ξ : ℂ)) •
        ((Complex.I * (hillTruncIndex M l : ℂ) * (Ω : ℂ) + s) • fun a ↦ v (l, a))) =
      ∑ i : Fin (2 * M + 1), ∑ k ∈ S, if _ : |hillTruncIndex M i + k| ≤ (M : ℤ) then
        Complex.exp ((Complex.I * ((hillTruncIndex M i + k : ℤ) : ℂ) * (Ω : ℂ) + s) * (ξ : ℂ)) •
          (J k *ᵥ fun a ↦ v (i, a)) else 0 := by
    simp_rw [hmode_eq, Finset.smul_sum]; rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; symm
    rw [sum_hillTrunc_add_eq_sub M k (fun i m ↦ Complex.exp
      ((Complex.I * (m : ℂ) * (Ω : ℂ) + s) * (ξ : ℂ)) • (J k *ᵥ fun a ↦ v (i, a)))]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs with hl
    · conv_rhs => rw [← (exists_hillTruncIndex_eq hl).choose_spec, hillTruncPad_hillTruncIndex]
    · rw [hillTruncPad_eq_zero_of_lt M v (lt_of_not_ge hl), Matrix.mulVec_zero, smul_zero]
  exact hderiv_poly.congr_deriv (by rw [hsplit, hmain_eq, add_sub_cancel_right])

/-- **Spillover frequency and edge-mode support of finite Hill truncation residuals.** Any
nonzero overflow term `(i, k)` (`k ∈ S`, `M < |hillTruncIndex M i + k|`) lies in the spillover
band `M < |h| ≤ M + K` (`K := S.sup Int.natAbs`) and originates from edge harmonics
`M - K < |m| ≤ M`. -/
theorem truncFloquetResidual_support (M : ℕ) (S : Finset ℤ) {i : Fin (2 * M + 1)} {k : ℤ}
    (hk : k ∈ S) (hspill : (M : ℤ) < |hillTruncIndex M i + k|) :
    |hillTruncIndex M i + k| ≤ (M : ℤ) + ((S.sup Int.natAbs : ℕ) : ℤ) ∧
      (M : ℤ) - ((S.sup Int.natAbs : ℕ) : ℤ) < |hillTruncIndex M i| ∧
      |hillTruncIndex M i| ≤ (M : ℤ) := by
  have hk_le : |k| ≤ ((S.sup Int.natAbs : ℕ) : ℤ) := by
    calc |k| = (k.natAbs : ℤ) := (Int.natCast_natAbs k).symm
      _ ≤ ((S.sup Int.natAbs : ℕ) : ℤ) := Int.ofNat_le.mpr (Finset.le_sup (f := Int.natAbs) hk)
  have hi_le := abs_hillTruncIndex_le M i
  have htri := abs_add_le (hillTruncIndex M i) k
  exact ⟨by linarith, by linarith, hi_le⟩

/-- **Edge-mode residual norm bound for truncated Hill eigenvectors.** For any eigenvector `v` of
`hillTruncMatrix M S J Ω` with eigenvalue `s`, the truncated Floquet polynomial ODE residual
`‖hillFourierEval S J Ω ξ *ᵥ truncPoly ξ - deriv truncPoly ξ‖` is bounded by
`exp (s.re * ξ) * (∑ k ∈ S, ‖J k‖) * ∑ i ∈ edgeFilter, ‖fun a ↦ v (i, a)‖`, where
`edgeFilter` retains only `i : Fin (2 * M + 1)` with `M - K < |hillTruncIndex M i|`
(`K := S.sup Int.natAbs`). -/
theorem norm_truncFloquetPoly_residual_le {n : Type*} [Fintype n] [DecidableEq n] (M : ℕ)
    (S : Finset ℤ) (J : ℤ → Matrix n n ℂ) (Ω : ℝ) (s : ℂ)
    (v : Fin (2 * M + 1) × n → ℂ) (heig : hillTruncMatrix M S J Ω *ᵥ v = s • v) (ξ : ℝ) :
    let truncPoly : ℝ → n → ℂ := fun t : ℝ ↦ ∑ i : Fin (2 * M + 1),
      Complex.exp ((Complex.I * (hillTruncIndex M i : ℂ) * (Ω : ℂ) + s) * (t : ℂ)) •
        fun a ↦ v (i, a)
    let K : ℕ := S.sup Int.natAbs
    ‖hillFourierEval S J Ω ξ *ᵥ truncPoly ξ - deriv truncPoly ξ‖ ≤
      Real.exp (s.re * ξ) * (∑ k ∈ S, ‖J k‖) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * M + 1) ↦
          (M : ℤ) - (K : ℤ) < |hillTruncIndex M i|), ‖fun a ↦ v (i, a)‖ := by
  intro truncPoly K
  let residual : ℝ → n → ℂ := fun t : ℝ ↦ ∑ i : Fin (2 * M + 1), ∑ k ∈ S,
    if (M : ℤ) < |hillTruncIndex M i + k| then
      Complex.exp ((Complex.I * ((hillTruncIndex M i + k : ℤ) : ℂ) * (Ω : ℂ) + s) * (t : ℂ)) •
        (J k *ᵥ fun a ↦ v (i, a)) else 0
  have hderiv := (hasDerivAt_truncFloquetPoly_sub_residual M S J Ω s v heig ξ).deriv
  have hres_eq : hillFourierEval S J Ω ξ *ᵥ truncPoly ξ - deriv truncPoly ξ = residual ξ := by
    rw [hderiv]; abel
  rw [hres_eq]
  let edgeFilter := Finset.univ.filter (fun i : Fin (2 * M + 1) ↦
    (M : ℤ) - (K : ℤ) < |hillTruncIndex M i|)
  have hterm_le (i : Fin (2 * M + 1)) (k : ℤ) :
      ‖if (M : ℤ) < |hillTruncIndex M i + k| then
          Complex.exp ((Complex.I * ((hillTruncIndex M i + k : ℤ) : ℂ) * (Ω : ℂ) + s) *
            (ξ : ℂ)) • (J k *ᵥ fun a ↦ v (i, a)) else 0‖ ≤
        Real.exp (s.re * ξ) * ‖J k‖ * ‖fun a ↦ v (i, a)‖ := by
    split_ifs
    · rw [norm_smul, Complex.norm_exp,
        show ((Complex.I * ((hillTruncIndex M i + k : ℤ) : ℂ) * (Ω : ℂ) + s) * (ξ : ℂ)).re =
          s.re * ξ by simp]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec _ _) (Real.exp_pos _).le
    · rw [norm_zero]; positivity
  have hzero_out : ∀ i : Fin (2 * M + 1), i ∉ edgeFilter →
      ‖∑ k ∈ S, if (M : ℤ) < |hillTruncIndex M i + k| then
        Complex.exp ((Complex.I * ((hillTruncIndex M i + k : ℤ) : ℂ) * (Ω : ℂ) + s) *
          (ξ : ℂ)) • (J k *ᵥ fun a ↦ v (i, a)) else 0‖ = 0 := by
    intro i hi
    have hnot_lt : ¬ (M : ℤ) - (K : ℤ) < |hillTruncIndex M i| := by simpa [edgeFilter] using hi
    have hsum0 : (∑ k ∈ S, if (M : ℤ) < |hillTruncIndex M i + k| then
        Complex.exp ((Complex.I * ((hillTruncIndex M i + k : ℤ) : ℂ) * (Ω : ℂ) + s) *
          (ξ : ℂ)) • (J k *ᵥ fun a ↦ v (i, a)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      split_ifs with hspill
      · exact absurd (truncFloquetResidual_support M S hk hspill).2.1 hnot_lt
      · rfl
    rw [hsum0, norm_zero]
  have hrow_le (i : Fin (2 * M + 1)) :
      ‖∑ k ∈ S, if (M : ℤ) < |hillTruncIndex M i + k| then
          Complex.exp ((Complex.I * ((hillTruncIndex M i + k : ℤ) : ℂ) * (Ω : ℂ) + s) *
            (ξ : ℂ)) • (J k *ᵥ fun a ↦ v (i, a)) else 0‖ ≤
        ∑ k ∈ S, Real.exp (s.re * ξ) * ‖J k‖ * ‖fun a ↦ v (i, a)‖ :=
    (norm_sum_le S _).trans (Finset.sum_le_sum fun k _ ↦ hterm_le i k)
  calc ‖residual ξ‖
      ≤ ∑ i : Fin (2 * M + 1), ‖∑ k ∈ S,
          if (M : ℤ) < |hillTruncIndex M i + k| then
            Complex.exp ((Complex.I * ((hillTruncIndex M i + k : ℤ) : ℂ) * (Ω : ℂ) + s) *
              (ξ : ℂ)) • (J k *ᵥ fun a ↦ v (i, a)) else 0‖ := norm_sum_le _ _
    _ = ∑ i ∈ edgeFilter, ‖∑ k ∈ S,
          if (M : ℤ) < |hillTruncIndex M i + k| then
            Complex.exp ((Complex.I * ((hillTruncIndex M i + k : ℤ) : ℂ) * (Ω : ℂ) + s) *
              (ξ : ℂ)) • (J k *ᵥ fun a ↦ v (i, a)) else 0‖ :=
          (Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun i _ hi ↦
            hzero_out i hi).symm
    _ ≤ ∑ i ∈ edgeFilter, ∑ k ∈ S, Real.exp (s.re * ξ) * ‖J k‖ * ‖fun a ↦ v (i, a)‖ :=
          Finset.sum_le_sum fun i _ ↦ hrow_le i
    _ = Real.exp (s.re * ξ) * (∑ k ∈ S, ‖J k‖) *
          ∑ i ∈ edgeFilter, ‖fun a ↦ v (i, a)‖ := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Shifting a harmonic sequence by `k : ℤ` preserves weighted `ℓ¹` summability. -/
theorem summable_weighted_shift {E : Type*} [NormedAddCommGroup E] {r : ℤ → E}
    (hr : Summable (fun h : ℤ ↦ (|(h : ℝ)| + 1) * ‖r h‖)) (k : ℤ) :
    Summable (fun h : ℤ ↦ (|(h : ℝ)| + 1) * ‖r (h + k)‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun h ↦ ?_)
    (((Equiv.addRight k).summable_iff.2 hr).mul_left (|(k : ℝ)| + 1))
  have htri : |(h : ℝ)| + 1 ≤ (|(k : ℝ)| + 1) * (|((h + k : ℤ) : ℝ)| + 1) := by
    have heq : (h : ℝ) = ((h + k : ℤ) : ℝ) - (k : ℝ) := by push_cast; ring
    have hsub := abs_sub ((h + k : ℤ) : ℝ) (k : ℝ)
    rw [← heq] at hsub
    nlinarith [abs_nonneg (k : ℝ), abs_nonneg ((h + k : ℤ) : ℝ)]
  dsimp only [Function.comp_def, Equiv.coe_addRight]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right htri (norm_nonneg _)

/-- Shifting a sequence `r ↦ (fun h ↦ r (h + k))` and shifting `s ↦ s + I * k * Ω` leaves
`ODE.floquetSeries` invariant. -/
theorem floquetSeries_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r : ℤ → E) (Ω : ℝ) (s : ℂ) (k : ℤ) (ξ : ℝ) :
    floquetSeries (fun h ↦ r (h + k)) Ω (s + Complex.I * (k : ℂ) * (Ω : ℂ)) ξ =
      floquetSeries r Ω s ξ := by
  rw [floquetSeries_apply, floquetSeries_apply]
  conv_rhs => rw [← (Equiv.addRight k).tsum_eq]
  refine tsum_congr fun h ↦ ?_; simp only [Equiv.coe_addRight]
  congr 2; push_cast; ring

/-- **Shift covariance of `ODE.hillApply`.** Shifting `r` by `k` satisfies
`hillApply S J Ω (fun m ↦ r (m + k)) h = hillApply S J Ω r (h + k) + (I * k * Ω) • r (h + k)`. -/
theorem hillApply_shift {n : Type*} [Fintype n] (S : Finset ℤ) (J : ℤ → Matrix n n ℂ)
    (Ω : ℝ) (r : ℤ → n → ℂ) (k h : ℤ) :
    hillApply S J Ω (fun m ↦ r (m + k)) h =
      hillApply S J Ω r (h + k) + (Complex.I * (k : ℂ) * (Ω : ℂ)) • r (h + k) := by
  ext a
  simp only [hillApply_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    show ∀ m : ℤ, h - m + k = h + k - m from fun m ↦ by omega]
  push_cast; ring

/-- Shift covariance on `ODE.hillApply` eigenvectors: `hillApply S J Ω r h = s • r h` maps to
`(s + I * k * Ω) • r (h + k)`. -/
theorem hillApply_shift_eig {n : Type*} [Fintype n] {S : Finset ℤ} {J : ℤ → Matrix n n ℂ}
    {Ω : ℝ} {s : ℂ} {r : ℤ → n → ℂ} (heig : ∀ h : ℤ, hillApply S J Ω r h = s • r h)
    (k h : ℤ) :
    hillApply S J Ω (fun m ↦ r (m + k)) h = (s + Complex.I * (k : ℂ) * (Ω : ℂ)) • r (h + k) := by
  rw [hillApply_shift, heig (h + k), add_smul]

/-- Membership of a Floquet exponent `s` in the first time-Brillouin zone window
`|s.im| < Ω / 2 + tol`. -/
def IsInFirstBrillouinWindow (Ω tol : ℝ) (s : ℂ) : Prop := |s.im| < Ω / 2 + tol

/-- Unfolded inequality defining `ODE.IsInFirstBrillouinWindow`. -/
theorem isInFirstBrillouinWindow_def (Ω tol : ℝ) (s : ℂ) :
    IsInFirstBrillouinWindow Ω tol s = (|s.im| < Ω / 2 + tol) := rfl

/-- Characterization of `ODE.IsInFirstBrillouinWindow`. -/
@[grind =] theorem isInFirstBrillouinWindow_iff (Ω tol : ℝ) (s : ℂ) :
    IsInFirstBrillouinWindow Ω tol s ↔ |s.im| < Ω / 2 + tol := Iff.rfl

/-- Every folded frequency in `[-Ω / 2, Ω / 2)` lies in `IsInFirstBrillouinWindow Ω tol` for any
strictly positive tolerance `0 < tol`. -/
theorem isInFirstBrillouinWindow_of_mem_Ico {Ω tol : ℝ} (htol : 0 < tol) {s : ℂ}
    (hs : s.im ∈ Set.Ico (-Ω / 2) (Ω / 2)) : IsInFirstBrillouinWindow Ω tol s := by
  rw [isInFirstBrillouinWindow_iff, abs_lt]; constructor <;> linarith [hs.1, hs.2]

/-- At zero tolerance (`tol = 0`), `IsInFirstBrillouinWindow Ω 0` retains at most one copy from
any orbit `s₀ + I * k * Ω` (`0 < Ω`). -/
theorem eq_of_isInFirstBrillouinWindow_zero {Ω : ℝ} (hΩ : 0 < Ω) {s₀ : ℂ} {k₁ k₂ : ℤ}
    (h1 : IsInFirstBrillouinWindow Ω 0 (s₀ + Complex.I * (k₁ : ℂ) * (Ω : ℂ)))
    (h2 : IsInFirstBrillouinWindow Ω 0 (s₀ + Complex.I * (k₂ : ℂ) * (Ω : ℂ))) : k₁ = k₂ := by
  rw [isInFirstBrillouinWindow_iff, add_zero, abs_lt] at h1 h2
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, one_mul, mul_zero] at h1 h2
  have hk1 : ((k₁ - k₂ : ℤ) : ℝ) * Ω < ((1 : ℤ) : ℝ) * Ω := by
    push_cast; linarith [h1.2, h2.1]
  have hk2 : ((-1 : ℤ) : ℝ) * Ω < ((k₁ - k₂ : ℤ) : ℝ) * Ω := by
    push_cast; linarith [h1.1, h2.2]
  have hlt1 : k₁ - k₂ < 1 := Int.cast_lt.mp (lt_of_mul_lt_mul_right hk1 hΩ.le)
  have hlt2 : -1 < k₁ - k₂ := Int.cast_lt.mp (lt_of_mul_lt_mul_right hk2 hΩ.le)
  omega

/-- For `0 < tol < Ω / 2` and `s₀.im ∈ [-Ω / 2, Ω / 2)`, `IsInFirstBrillouinWindow Ω tol`
retains at most two copies along any orbit `s₀ + I * k * Ω`: `k = 0` and at most one boundary
neighbor `kAlt ∈ {1, -1}` occurring only when `s₀.im` lies within `tol` of `∓Ω / 2`. -/
theorem exists_alt_of_isInFirstBrillouinWindow {Ω tol : ℝ} (htol : 0 < tol) (htol_lt : tol < Ω / 2)
    {s₀ : ℂ} (hs₀ : s₀.im ∈ Set.Ico (-Ω / 2) (Ω / 2)) :
    ∃ kAlt : ℤ, (kAlt = 1 ∨ kAlt = -1) ∧
      ∀ k : ℤ, IsInFirstBrillouinWindow Ω tol (s₀ + Complex.I * (k : ℂ) * (Ω : ℂ)) →
        k = 0 ∨ (k = kAlt ∧ min (s₀.im + Ω / 2) (Ω / 2 - s₀.im) < tol) := by
  refine ⟨if s₀.im < 0 then 1 else -1, by split_ifs <;> simp, fun k hk ↦ ?_⟩
  rw [isInFirstBrillouinWindow_iff, abs_lt] at hk
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, one_mul, mul_zero] at hk
  have hΩ : 0 < Ω := by linarith
  have hk_lt : k < 2 := Int.cast_lt.mp (lt_of_mul_lt_mul_right
    (show (k : ℝ) * Ω < ((2 : ℤ) : ℝ) * Ω by push_cast; linarith [hs₀.1, hk.2, htol_lt]) hΩ.le)
  have hk_gt : -2 < k := Int.cast_lt.mp (lt_of_mul_lt_mul_right
    (show ((-2 : ℤ) : ℝ) * Ω < (k : ℝ) * Ω by push_cast; linarith [hs₀.2, hk.1, htol_lt]) hΩ.le)
  split_ifs with hneg
  · have hk_ne : k ≠ -1 := fun heq ↦ by subst heq; simp at hk; linarith
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, min_lt_of_left_lt (by simp at hk; linarith)⟩
  · have hk_ne : k ≠ 1 := fun heq ↦ by subst heq; simp at hk; linarith
    rcases (show k = 0 ∨ k = -1 by omega) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, min_lt_of_right_lt (by simp at hk; linarith)⟩

end HillHarmonicBalance

section Witnesses

/-- **Concrete `2 × 2` unmodulated harmonic-oscillator witness.** For `u'' + (1 / 9) u = 0`
(`Ω = 1, T = 2π`), the companion system has trace `0` and unit monodromy determinant, `s = i / 3`
and `r = Pi.single 0 ![1, i / 3]` form an exact eigenpair of `ODE.hillApply` (and of every finite
truncation `hillTruncMatrix M`) in `IsInFirstBrillouinWindow 1 0`, yielding a `6π`-periodic (and
non-`2π`-periodic) `C¹` Floquet series solution whose real part solves `ODE.IsScalarLinearODE 2 a`.
-/
theorem exists_hillHarmonicBalance_oscillator_witness :
    ∃ (a : Fin 2 → ℝ → ℝ) (S : Finset ℤ) (J : ℤ → Matrix (Fin 2) (Fin 2) ℂ)
      (s : ℂ) (r : ℤ → Fin 2 → ℂ),
      a = ![fun _ ↦ 1 / 9, fun _ ↦ 0] ∧ S = {0} ∧
      (∀ ξ : ℝ, (realCompanionMatrix 2 a ξ).trace = 0) ∧
      (∀ t₀ : ℝ, (TauCeti.monodromyOp (realCompanionMatrix 2 a) (2 * Real.pi) t₀).det = 1) ∧
      (∀ ξ : ℝ, hillFourierEval S J 1 ξ = (realCompanionMatrix 2 a ξ).map Complex.ofReal) ∧
      s = Complex.I / 3 ∧ r = Pi.single 0 ![1, Complex.I / 3] ∧ IsInFirstBrillouinWindow 1 0 s ∧
      (∀ h : ℤ, hillApply S J 1 r h = s • r h) ∧
      (∀ M : ℕ, hillTruncMatrix M S J 1 *ᵥ
        (fun ia : Fin (2 * M + 1) × Fin 2 ↦ if hillTruncIndex M ia.1 = 0 then r 0 ia.2 else 0) =
        s • fun ia : Fin (2 * M + 1) × Fin 2 ↦
          if hillTruncIndex M ia.1 = 0 then r 0 ia.2 else 0) ∧
      (∀ ξ : ℝ, HasDerivAt (floquetSeries r 1 s)
        (hillFourierEval S J 1 ξ *ᵥ floquetSeries r 1 s ξ) ξ) ∧
      Function.Periodic (floquetSeries r 1 s) (3 * (2 * Real.pi)) ∧
      ¬ Function.Periodic (fun ξ ↦ (floquetSeries r 1 s ξ 0).re) (2 * Real.pi) ∧
      IsScalarLinearODE 2 a (fun ξ ↦ (floquetSeries r 1 s ξ 0).re) := by
  let a : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1 / 9, fun _ ↦ 0]
  let S : Finset ℤ := {0}
  let J : ℤ → Matrix (Fin 2) (Fin 2) ℂ :=
    Pi.single 0 ((realCompanionMatrix 2 a 0).map Complex.ofReal)
  let s : ℂ := Complex.I / 3
  let r : ℤ → Fin 2 → ℂ := Pi.single 0 ![1, Complex.I / 3]
  have ha_cont : ∀ j, Continuous (a j) := fun j ↦ by
    fin_cases j <;> simpa [a] using continuous_const
  have ha_per : ∀ j, Function.Periodic (a j) (2 * Real.pi) := fun j _ ↦ by fin_cases j <;> rfl
  have htrace (ξ : ℝ) : (realCompanionMatrix 2 a ξ).trace = 0 := by
    rw [trace_realCompanionMatrix (by decide : 1 ≤ 2)]; simp [a]
  have hdet (t₀ : ℝ) :
      (TauCeti.monodromyOp (realCompanionMatrix 2 a) (2 * Real.pi) t₀).det = 1 := by
    rw [det_monodromy_realCompanionMatrix (by decide : 1 ≤ 2) ha_cont ha_per t₀]
    simp [a]
  have hcomp_const (ξ : ℝ) : realCompanionMatrix 2 a ξ = realCompanionMatrix 2 a 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a]
  have heval (ξ : ℝ) :
      hillFourierEval S J 1 ξ = (realCompanionMatrix 2 a ξ).map Complex.ofReal := by
    simp [S, J, hillFourierEval_def, hcomp_const ξ]
  have hwin : IsInFirstBrillouinWindow 1 0 s := by
    rw [isInFirstBrillouinWindow_iff]; simp only [s, Complex.div_ofNat_im, Complex.I_im]; norm_num
  have hhill (h : ℤ) : hillApply S J 1 r h = s • r h := by
    by_cases hh : h = 0
    · subst hh; ext i; fin_cases i
      · simp [S, J, s, r, a, hillApply_apply, Matrix.mulVec, dotProduct]
      · simp [S, J, s, r, a, hillApply_apply, Matrix.mulVec, dotProduct]
        ring_nf; simp [Complex.I_sq]; norm_num
    · ext i; fin_cases i <;> simp [S, r, hillApply_apply, hh]
  have htrunc (M : ℕ) : hillTruncMatrix M S J 1 *ᵥ
      (fun ia : Fin (2 * M + 1) × Fin 2 ↦ if hillTruncIndex M ia.1 = 0 then r 0 ia.2 else 0) =
      s • fun ia : Fin (2 * M + 1) × Fin 2 ↦
        if hillTruncIndex M ia.1 = 0 then r 0 ia.2 else 0 := by
    ext ⟨i, c⟩
    rw [hillTruncMatrix_mulVec_apply_eq_hillApply M S J 1 _ r
      (fun j ↦ by ext d; by_cases hj : hillTruncIndex M j = 0 <;> simp [r, hj])
      (fun h hh ↦ by
        have hne : h ≠ 0 := fun h0 ↦ by subst h0; simp only [abs_zero] at hh; omega
        ext d; simp [r, hne]) i c, hhill, Pi.smul_apply]
    by_cases hi : hillTruncIndex M i = 0 <;> simp [r, hi]
  have hr_sum : Summable (fun h : ℤ ↦ (|(h : ℝ)| + 1) * ‖r h‖) :=
    summable_of_ne_finset_zero (s := {0}) fun h hh ↦ by simp [r, Finset.mem_singleton.not.mp hh]
  have hode := (hasDerivAt_floquetSeries_iff_hillApply (S := S) (J := J) one_pos hr_sum).2 hhill
  have hmode_eq : floquetSeries r 1 s = floquetMode s (fun _ ↦ ![1, Complex.I / 3]) := by
    ext ξ i; rw [floquetSeries_apply, floquetMode_apply]
    have htsum : (∑' h : ℤ, Complex.exp ((Complex.I * (h : ℂ) * (1 : ℂ) + s) * (ξ : ℂ)) • r h) =
        Complex.exp (s * (ξ : ℂ)) • ![1, Complex.I / 3] := by
      rw [tsum_eq_single (0 : ℤ) (fun h hh ↦ by simp [r, hh])]; simp [r]
    simpa using congrFun htsum i
  have hper : Function.Periodic (floquetSeries r 1 s) (3 * (2 * Real.pi)) := by
    rw [hmode_eq]
    have hΩ1 : (1 : ℝ) = 2 * Real.pi / (2 * Real.pi) := (div_self Real.two_pi_pos.ne').symm
    simpa using periodic_floquetMode_of_im_div_rat Real.two_pi_pos.ne' hΩ1 (q := 3) (by decide) 1
      (s := s) (r := fun _ ↦ ![1, Complex.I / 3]) (by simp [s]) (by simp [s]) (fun _ ↦ rfl)
  have hnot_per : ¬ Function.Periodic (fun ξ ↦ (floquetSeries r 1 s ξ 0).re) (2 * Real.pi) := by
    intro h2pi
    have h0 := h2pi 0
    dsimp only at h0
    have hval (ξ : ℝ) : (floquetSeries r 1 s ξ 0).re = Real.cos (ξ / 3) := by
      rw [hmode_eq, floquetMode_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one]
      have hexp : Complex.exp (s * (ξ : ℂ)) =
          ((Real.cos (ξ / 3) : ℝ) : ℂ) + ((Real.sin (ξ / 3) : ℝ) : ℂ) * Complex.I := by
        rw [show s * (ξ : ℂ) = ((ξ / 3 : ℝ) : ℂ) * Complex.I by dsimp [s]; push_cast; ring,
          Complex.exp_mul_I]
        norm_cast
      rw [hexp, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      ring
    rw [zero_add, hval (2 * Real.pi), hval 0, zero_div, Real.cos_zero,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three] at h0
    norm_num at h0
  have hscalar : IsScalarLinearODE 2 a (fun ξ ↦ (floquetSeries r 1 s ξ 0).re) := by
    rw [isScalarLinearODE_iff_hasDerivAt_jet (by decide : 1 ≤ 2) ha_cont]
    exact ⟨fun ξ j ↦ (floquetSeries r 1 s ξ j).re, fun _ ↦ rfl, fun ξ ↦
      hasDerivAt_re_realMatrix (by simpa [heval ξ] using hode ξ)⟩
  exact ⟨a, S, J, s, r, rfl, rfl, htrace, hdet, heval, rfl, rfl, hwin, hhill, htrunc, hode, hper,
    hnot_per, hscalar⟩

/-- **Concrete irrational-frequency quasiperiodic non-periodicity witness.** For the `2π`-periodic
two-harmonic factor `r(ξ) = 1 + exp (i ξ)` (`Ω = 1`) and incommensurable frequency `ω = √2`,
`ω` folds into `[-1/2, 1/2)` as `√2 - 1`, and the Floquet mode real part
`ξ ↦ (exp (i √2 ξ) * r ξ).re` has Bohr–Fourier coefficients `1 / 2` at `√2` and `√2 + 1`,
forbidding any positive period. -/
theorem exists_hillHarmonicBalance_irrational_nonperiodic_witness :
    ∃ (r : ℝ → ℂ) (ω : ℝ), r = (fun ξ : ℝ ↦ 1 + Complex.exp (Complex.I * (ξ : ℂ))) ∧
      ω = Real.sqrt 2 ∧ Continuous r ∧ Function.Periodic r (2 * Real.pi) ∧ Irrational ω ∧
      TauCeti.foldedFreq 1 ω = ω - 1 ∧
      TauCeti.foldedFreq 1 ω ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) ∧
      Real.HasBohrFourierCoeff
        (fun ξ : ℝ ↦ (Complex.exp (Complex.I * (ω : ℂ) * (ξ : ℂ)) * r ξ).re) ω (1 / 2) ∧
      Real.HasBohrFourierCoeff
        (fun ξ : ℝ ↦ (Complex.exp (Complex.I * (ω : ℂ) * (ξ : ℂ)) * r ξ).re) (ω + 1) (1 / 2) ∧
      ¬ Function.IsPosPeriodic
        (fun ξ : ℝ ↦ (Complex.exp (Complex.I * (ω : ℂ) * (ξ : ℂ)) * r ξ).re) := by
  let r : ℝ → ℂ := fun ξ : ℝ ↦ 1 + Complex.exp (Complex.I * (ξ : ℂ))
  let ω : ℝ := Real.sqrt 2
  have hr : Continuous r :=
    continuous_const.add (Continuous.cexp (continuous_const.mul Complex.continuous_ofReal))
  have hper : Function.Periodic r (2 * Real.pi) := fun ξ ↦ by
    dsimp only [r]
    have h2pi : Complex.exp (Complex.I * (2 * (Real.pi : ℂ))) = 1 := by
      rw [mul_comm, Complex.exp_two_pi_mul_I]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_add,
      Complex.exp_add, h2pi, mul_one]
  have hirr : Irrational ω := irrational_sqrt_two
  have hsqrt1 : 1 < ω := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt2 : ω < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hfold := TauCeti.foldingNumber_eq_of_mem_Ico (Ω := 1) one_pos (ω₀ := ω - 1) (m := 1)
    ⟨by linarith, by linarith⟩
  simp only [Int.cast_one, one_mul, sub_add_cancel] at hfold
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hΩ1 : (1 : ℝ) = 2 * Real.pi / (2 * Real.pi) := (div_self Real.two_pi_pos.ne').symm
  have hfc_val (k : ℤ) :
      AddCircle.fourierCoeff (fun z : AddCircle (2 * Real.pi) ↦ hper.lift z) k =
      (Pi.single 0 (1 : ℂ) : ℤ → ℂ) k + (Pi.single 1 (1 : ℂ) : ℤ → ℂ) k := by
    rw [TauCeti.fourierCoeff_eq_fourierCoeffOn 0 _ k]
    have hcongr : AddCircle.fourierCoeffOn (lt_add_of_pos_right 0 Real.two_pi_pos)
        (fun x : ℝ ↦ hper.lift (x : AddCircle (2 * Real.pi))) k =
        AddCircle.fourierCoeffOn (lt_add_of_pos_right 0 Real.two_pi_pos)
          (fun x : ℝ ↦ (1 : ℂ) +
            (1 : ℂ) * AddCircle.fourier 1 (x : AddCircle ((0 + 2 * Real.pi) - 0)))
          k := by
      congr 1; ext x
      rw [hper.lift_coe x, zero_add, sub_zero, one_mul, AddCircle.fourier_coe_apply]
      dsimp only [r]; congr 2; push_cast; field_simp [Real.pi_ne_zero]
    rw [hcongr]
    simpa [zero_add, sub_zero] using
      TauCeti.fourierCoeffOn_const_add_mul_fourier (lt_add_of_pos_right 0 Real.two_pi_pos) 1 1 1 k
  have hc0 := (hfc_val 0).trans (show _ = (1 : ℂ) by simp)
  have hc1 := (hfc_val 1).trans (show _ = (1 : ℂ) by simp)
  have hbohr0 := hasBohrFourierCoeff_re_exp_I_mul_periodic (T := 2 * Real.pi) (Ω := 1) (ω := ω)
    hΩ1 hr hper (by simpa [ω] using hirr) 0
  have hbohr1 := hasBohrFourierCoeff_re_exp_I_mul_periodic (T := 2 * Real.pi) (Ω := 1) (ω := ω)
    hΩ1 hr hper (by simpa [ω] using hirr) 1
  simp only [Int.cast_zero, add_zero, hc0, mul_one] at hbohr0
  simp only [Int.cast_one, hc1, mul_one] at hbohr1
  exact ⟨r, ω, rfl, rfl, hr, hper, hirr, hfold.2, ⟨by linarith, by linarith⟩, hbohr0, hbohr1,
    not_isPosPeriodic_re_exp_I_mul_of_irrational (T := 2 * Real.pi) (Ω := 1) (ω := ω)
      hΩ1 hr hper (by simpa [ω] using hirr)
      ⟨0, 1, by decide, by rw [hc0]; norm_num, by rw [hc1]; norm_num⟩⟩

end Witnesses

end ODE
