/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.Quasiperiodic
public import PaperLib.Analysis.ODE.ComplexFloquet
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Complex Floquet Modes, Brillouin Folding, Stability, and Quasiperiodic Non-Periodicity

This module formalizes complex Floquet modes `ODE.floquetMode s r`, time-Brillouin zone folding
into `[-Ω / 2, Ω / 2)`, monodromy-eigenvalue characterization, conjugate pairing on real systems,
the Floquet stability trichotomy, rational subharmonic periodicity, and Bohr–Fourier ergodic
non-periodicity for incommensurable frequencies.

## Main declarations

* `ODE.floquetMode`, `ODE.floquetMode_def`, `ODE.floquetMode_apply`, `ODE.hasDerivAt_floquetMode`,
  `ODE.floquetMode_add_period`, `ODE.hasDerivAt_floquetMode_iff`,
  `ODE.exists_floquetMode_iff_eigenvalue_dysonSeriesLeft`: Floquet normal form and monodromy
  multiplier characterization.
* `ODE.floquetMode_brillouin_shift`, `ODE.periodic_floquetFactor_shift`,
  `ODE.exists_floquetMode_firstBrillouin`: gauge shift symmetry and first-Brillouin-zone folding.
* `ODE.hasDerivAt_star_realMatrix`, `ODE.hasDerivAt_re_realMatrix`, `ODE.floquetMode_conj`:
  conjugation symmetry and real-part extraction for real-matrix systems.
* `ODE.exists_norm_le_of_floquetMode_re_eq_zero`,
  `ODE.exists_exp_decay_of_floquetMode_re_neg`, `ODE.unbounded_of_floquetMode_re_pos`:
  neutral stability, exponential decay, and exponential growth.
* `ODE.periodic_floquetMode_of_im_eq_int_mul`,
  `ODE.antiperiodic_floquetMode_of_im_eq_half_add_int_mul`,
  `ODE.periodic_floquetMode_of_im_div_rat`, `ODE.hasBohrFourierCoeff_re_exp_I_mul_periodic`,
  `ODE.not_isPosPeriodic_re_exp_I_mul_of_irrational`: rational subharmonics and irrational
  quasiperiodic non-periodicity.

## References

* Helen E. Read, Giada Risso, Adel Djellouli, Katia Bertoldi, Arnaud Lazarus, *Wave-number
  lock-in in buckled elastic structures: an analogue to parametric instabilities*,
  arXiv:2509.01805 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ComplexConjugate Matrix Matrix.Norms.Operator Real Topology

namespace ODE

section FloquetMode

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A **Floquet mode** with complex exponent `s : ℂ` and periodic factor `r : ℝ → E`, defined by
`floquetMode s r ξ = Complex.exp (s * ξ) • r ξ`. -/
noncomputable def floquetMode (s : ℂ) (r : ℝ → E) (ξ : ℝ) : E :=
  Complex.exp (s * (ξ : ℂ)) • r ξ

/-- Unfolded formula for `ODE.floquetMode`. -/
theorem floquetMode_def (s : ℂ) (r : ℝ → E) :
    floquetMode s r = fun ξ : ℝ ↦ Complex.exp (s * (ξ : ℂ)) • r ξ := rfl

/-- Pointwise evaluation formula for `ODE.floquetMode`. -/
@[simp, grind =] theorem floquetMode_apply (s : ℂ) (r : ℝ → E) (ξ : ℝ) :
    floquetMode s r ξ = Complex.exp (s * (ξ : ℂ)) • r ξ := rfl

private theorem hasDerivAt_cexp_const_mul (s : ℂ) (ξ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (s * (t : ℂ))) (s * Complex.exp (s * (ξ : ℂ))) ξ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ s * (t : ℂ)) s ξ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := ξ)).const_mul s
  simpa [mul_comm] using hlin.cexp

/-- Product rule differentiation for `ODE.floquetMode`: if `r` has derivative `r'` at `ξ`, then
`floquetMode s r` has derivative `Complex.exp (s * ξ) • (s • r ξ + r')` at `ξ`. -/
theorem hasDerivAt_floquetMode (s : ℂ) {r : ℝ → E} {r' : E} {ξ : ℝ} (hr : HasDerivAt r r' ξ) :
    HasDerivAt (floquetMode s r) (Complex.exp (s * (ξ : ℂ)) • (s • r ξ + r')) ξ := by
  refine ((hasDerivAt_cexp_const_mul s ξ).smul hr).congr_deriv ?_
  rw [smul_add, smul_smul, mul_comm s (Complex.exp (s * (ξ : ℂ)))]; abel

/-- Period-shift identity for `ODE.floquetMode` when `r` is `T`-periodic. -/
theorem floquetMode_add_period (s : ℂ) {r : ℝ → E} {T : ℝ} (hper : Function.Periodic r T)
    (ξ : ℝ) : floquetMode s r (ξ + T) = Complex.exp (s * (T : ℂ)) • floquetMode s r ξ := by
  simp only [floquetMode_apply, hper ξ, Complex.ofReal_add, mul_add, Complex.exp_add, smul_smul]
  rw [mul_comm (Complex.exp (s * (ξ : ℂ)))]

/-- **Floquet mode ODE reduction.** For `A : ℝ → Matrix n n ℂ`, `floquetMode s r` solves
`Y' = A *ᵥ Y` everywhere on `ℝ` if and only if `r` solves `r' = (A - s • 1) *ᵥ r` on `ℝ`. -/
theorem hasDerivAt_floquetMode_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℂ} (s : ℂ) (r : ℝ → n → ℂ) :
    (∀ ξ, HasDerivAt (floquetMode s r) (A ξ *ᵥ floquetMode s r ξ) ξ) ↔
      ∀ ξ, HasDerivAt r ((A ξ - s • (1 : Matrix n n ℂ)) *ᵥ r ξ) ξ := by
  constructor
  · intro h ξ
    have hr_eq : r = fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • floquetMode s r t := by
      ext t i; simp only [floquetMode_apply, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, one_mul]
    have hderiv : HasDerivAt (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • floquetMode s r t)
        ((A ξ - s • (1 : Matrix n n ℂ)) *ᵥ r ξ) ξ := by
      refine ((hasDerivAt_cexp_const_mul (-s) ξ).smul (h ξ)).congr_deriv ?_
      have hexp : Complex.exp ((ξ : ℂ) * -s) * Complex.exp (s * (ξ : ℂ)) = 1 := by
        rw [← Complex.exp_add, mul_comm (ξ : ℂ), neg_mul, neg_add_cancel, Complex.exp_zero]
      simp only [floquetMode_apply, Matrix.mulVec_smul, smul_smul,
        Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [mul_comm (-s) _, mul_assoc, hexp, mul_one]; simp [neg_smul, sub_eq_add_neg]
    rwa [← hr_eq] at hderiv
  · intro h ξ
    refine (hasDerivAt_floquetMode s (h ξ)).congr_deriv ?_
    simp only [floquetMode_apply, Matrix.mulVec_smul, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec]; congr 1; abel

/-- **Floquet-exponent characterization via monodromy eigenvalues.** For continuous `T`-periodic
`A : ℝ → Matrix n n ℂ`, `Y' = A *ᵥ Y` admits a nonzero Floquet mode `floquetMode s r` with
`T`-periodic `r` iff `exp (s * T)` is an eigenvalue of `TauCeti.dysonSeriesLeft A T`. -/
theorem exists_floquetMode_iff_eigenvalue_dysonSeriesLeft {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℂ} (hA : Continuous A) {T : ℝ} (hperA : Function.Periodic A T) (s : ℂ) :
    (∃ r : ℝ → n → ℂ, r ≠ 0 ∧ Function.Periodic r T ∧
        ∀ ξ, HasDerivAt (floquetMode s r) (A ξ *ᵥ floquetMode s r ξ) ξ) ↔
      ∃ v : n → ℂ, v ≠ 0 ∧ TauCeti.dysonSeriesLeft A T *ᵥ v = Complex.exp (s * (T : ℂ)) • v := by
  rw [← TauCeti.exists_ne_zero_hasDerivAt_mulVec_and_add_eq_smul_iff_complex hA hperA
    (Complex.exp (s * (T : ℂ)))]
  constructor
  · rintro ⟨r, hr0, hper, hode⟩
    refine ⟨floquetMode s r, fun h0 ↦ hr0 (funext fun ξ ↦ ?_), hode,
      floquetMode_add_period s hper⟩
    simpa [floquetMode_apply, smul_eq_zero, Complex.exp_ne_zero] using congrFun h0 ξ
  · rintro ⟨φ, hφ0, hode, htw⟩
    let r : ℝ → n → ℂ := fun ξ ↦ Complex.exp (-s * (ξ : ℂ)) • φ ξ
    have hfl : floquetMode s r = φ := funext fun t ↦ by
      simp [r, floquetMode_apply, smul_smul, ← Complex.exp_add]
    refine ⟨r, fun h0 ↦ hφ0 (funext fun ξ ↦ ?_), fun ξ ↦ ?_, fun ξ ↦ ?_⟩
    · simpa [r, smul_eq_zero, Complex.exp_ne_zero] using congrFun h0 ξ
    · simp only [r, htw ξ, smul_smul, Complex.ofReal_add, ← Complex.exp_add]; congr 2; ring
    · rw [hfl]; exact hode ξ

/-- **Brillouin gauge invariance of `ODE.floquetMode`.** Shifting the Floquet exponent by
`I * k * Ω` while multiplying the periodic factor by `exp (-I * k * Ω * ξ)` leaves
`ODE.floquetMode` invariant. -/
theorem floquetMode_brillouin_shift (s : ℂ) (r : ℝ → E) (Ω : ℝ) (k : ℤ) (ξ : ℝ) :
    floquetMode (s + Complex.I * (k : ℂ) * (Ω : ℂ))
        (fun t : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (Ω : ℂ) * (t : ℂ)) • r t) ξ =
      floquetMode s r ξ := by
  simp only [floquetMode_apply, smul_smul, ← Complex.exp_add]; congr 2; ring

/-- Multiplying a `T`-periodic function `r` by `exp (-I * k * Ω * ξ)` where `Ω = 2π / T` (`0 < T`)
preserves `T`-periodicity. -/
theorem periodic_floquetFactor_shift {T Ω : ℝ} (hT : 0 < T) (hΩ : Ω = 2 * Real.pi / T)
    (k : ℤ) {r : ℝ → E} (hper : Function.Periodic r T) :
    Function.Periodic
      (fun t : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (Ω : ℂ) * (t : ℂ)) • r t) T := fun t ↦ by
  have h2pi : Complex.exp (-Complex.I * (k : ℂ) * (Ω : ℂ) * (T : ℂ)) = 1 := by
    rw [hΩ]; refine Complex.exp_eq_one_iff.mpr ⟨-k, ?_⟩
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hT.ne']
  simp only [hper t, Complex.ofReal_add, mul_add, Complex.exp_add, h2pi, mul_one]

/-- **Time-Brillouin zone folding for continuous periodic Floquet modes.** Every continuous
`T`-periodic Floquet mode `floquetMode s r` with `0 < T` and `Ω = 2π / T` admits an equivalent
representation `floquetMode s₀ r₀` with `s₀.re = s.re`, `s₀.im ∈ [-Ω / 2, Ω / 2)`, `r₀`
continuous, and `r₀` `T`-periodic. -/
theorem exists_floquetMode_firstBrillouin {T Ω : ℝ} (hT : 0 < T) (hΩ : Ω = 2 * Real.pi / T)
    (s : ℂ) {r : ℝ → E} (hr : Continuous r) (hper : Function.Periodic r T) :
    ∃ (s₀ : ℂ) (r₀ : ℝ → E), s₀.re = s.re ∧ s₀.im ∈ Set.Ico (-Ω / 2) (Ω / 2) ∧
      Continuous r₀ ∧ Function.Periodic r₀ T ∧ floquetMode s₀ r₀ = floquetMode s r := by
  have hΩ_pos : 0 < Ω := hΩ ▸ div_pos Real.two_pi_pos hT
  let m : ℤ := TauCeti.foldingNumber Ω s.im
  have hspec := TauCeti.foldingNumber_spec hΩ_pos s.im
  let s₀ : ℂ := ⟨s.re, TauCeti.foldedFreq Ω s.im⟩
  let r₀ : ℝ → E :=
    fun t : ℝ ↦ Complex.exp (-Complex.I * ((-m : ℤ) : ℂ) * (Ω : ℂ) * (t : ℂ)) • r t
  have hs₀_eq : s₀ = s + Complex.I * ((-m : ℤ) : ℂ) * (Ω : ℂ) := by
    apply Complex.ext
    · simp [s₀]
    · simp only [s₀, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, mul_zero,
        Int.cast_neg, Complex.neg_re, Complex.neg_im]
      rw [show ((m : ℤ) : ℂ).re = (m : ℝ) by simp]; linarith [hspec.1]
  have hr₀_cont : Continuous r₀ :=
    (Continuous.cexp (continuous_const.mul Complex.continuous_ofReal)).smul hr
  refine ⟨s₀, r₀, rfl, hspec.2, hr₀_cont, periodic_floquetFactor_shift hT hΩ (-m) hper, ?_⟩
  ext ξ; rw [hs₀_eq]; exact floquetMode_brillouin_shift s r Ω (-m) ξ

end FloquetMode

section RealMatrixConj

variable {n : Type*} [Fintype n]

/-- Complex conjugation preserves solutions of real-matrix linear differential equations
`Y'(ξ) = A(ξ) *ᵥ Y(ξ)`. -/
theorem hasDerivAt_star_realMatrix {A : ℝ → Matrix n n ℝ} {Y : ℝ → n → ℂ} {ξ : ℝ}
    (hY : HasDerivAt Y ((A ξ).map Complex.ofReal *ᵥ Y ξ) ξ) :
    HasDerivAt (fun t ↦ star (Y t)) ((A ξ).map Complex.ofReal *ᵥ star (Y ξ)) ξ := by
  rw [hasDerivAt_pi] at hY ⊢; intro i
  refine (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt ξ (hY i)).congr_deriv ?_
  change (starRingEnd ℂ) (((A ξ).map Complex.ofReal *ᵥ Y ξ) i) =
    ((A ξ).map Complex.ofReal *ᵥ star (Y ξ)) i
  simp [Matrix.mulVec, dotProduct]

/-- Taking entrywise real parts of a complex solution of `Y'(ξ) = A(ξ) *ᵥ Y(ξ)` for a real matrix
`A(ξ)` yields a real solution of `x'(ξ) = A(ξ) *ᵥ x(ξ)`. -/
theorem hasDerivAt_re_realMatrix {A : ℝ → Matrix n n ℝ} {Y : ℝ → n → ℂ} {ξ : ℝ}
    (hY : HasDerivAt Y ((A ξ).map Complex.ofReal *ᵥ Y ξ) ξ) :
    HasDerivAt (fun t i ↦ (Y t i).re) (A ξ *ᵥ fun i ↦ (Y ξ i).re) ξ := by
  rw [hasDerivAt_pi] at hY ⊢; intro i
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt ξ (hY i)).congr_deriv ?_
  change (((A ξ).map Complex.ofReal *ᵥ Y ξ) i).re = (A ξ *ᵥ fun j ↦ (Y ξ j).re) i
  simp [Matrix.mulVec, dotProduct]

/-- Complex conjugation commutes with `ODE.floquetMode` on any complex star-module (in particular
on `ℂ` and `n → ℂ`). -/
theorem floquetMode_conj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [StarAddMonoid E] [StarModule ℂ E] (s : ℂ) (r : ℝ → E) (ξ : ℝ) :
    star (floquetMode s r ξ) = floquetMode (star s) (fun t ↦ star (r t)) ξ := by
  simp only [floquetMode_apply, star_smul]; congr 1
  change (starRingEnd ℂ) (Complex.exp (s * (ξ : ℂ))) = Complex.exp ((starRingEnd ℂ) s * (ξ : ℂ))
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal]

end RealMatrixConj

section StabilityAndPeriodicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NormedSpace ℂ E] in
private theorem exists_bound_of_continuous_periodic {T : ℝ} (hT : 0 < T) {r : ℝ → E}
    (hr : Continuous r) (hper : Function.Periodic r T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ : ℝ, ‖r ξ‖ ≤ B := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hr.continuousOn (s := Set.Icc 0 T))
  refine ⟨max M 0, le_max_right M 0, fun ξ ↦ ?_⟩
  let u : ℝ := ξ - (⌊ξ / T⌋ : ℝ) * T
  have hshift : u + (⌊ξ / T⌋ : ℝ) * T = ξ := by dsimp [u]; ring
  rw [← hshift, hper.int_mul ⌊ξ / T⌋ u]
  exact (hM u ⟨by linarith [(le_div_iff₀ hT).mp (Int.floor_le (ξ / T))],
    by linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (ξ / T))]⟩).trans (le_max_left M 0)

private theorem norm_floquetMode_eq (s : ℂ) (r : ℝ → E) (ξ : ℝ) :
    ‖floquetMode s r ξ‖ = Real.exp (s.re * ξ) * ‖r ξ‖ := by
  rw [floquetMode_apply, norm_smul, Complex.norm_exp]; simp

/-- **Neutral Floquet stability (`Re(s) = 0`).** Any Floquet mode with purely imaginary exponent and
continuous `T`-periodic factor (`0 < T`) is globally bounded on `ℝ`. -/
theorem exists_norm_le_of_floquetMode_re_eq_zero {T : ℝ} (hT : 0 < T) {s : ℂ} (hs : s.re = 0)
    {r : ℝ → E} (hr : Continuous r) (hper : Function.Periodic r T) :
    ∃ B ≥ 0, ∀ ξ : ℝ, ‖floquetMode s r ξ‖ ≤ B := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_of_continuous_periodic hT hr hper
  exact ⟨B, hB0, fun ξ ↦ by rw [norm_floquetMode_eq, hs]; simpa using hB ξ⟩

/-- **Exponential Floquet decay (`Re(s) < 0`).** Any Floquet mode with `s.re < 0` and continuous
`T`-periodic factor (`0 < T`) decays exponentially on `[0, ∞)` and tends to `0` at `+∞`. -/
theorem exists_exp_decay_of_floquetMode_re_neg {T : ℝ} (hT : 0 < T) {s : ℂ} (hs : s.re < 0)
    {r : ℝ → E} (hr : Continuous r) (hper : Function.Periodic r T) :
    ∃ C ≥ 0, (∀ ξ ≥ 0, ‖floquetMode s r ξ‖ ≤ C * Real.exp (s.re * ξ)) ∧
      Filter.Tendsto (floquetMode s r) Filter.atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_continuous_periodic hT hr hper
  have hle : ∀ ξ : ℝ, ‖floquetMode s r ξ‖ ≤ C * Real.exp (s.re * ξ) := fun ξ ↦ by
    rw [norm_floquetMode_eq, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC ξ) (Real.exp_pos _).le
  refine ⟨C, hC0, fun ξ _ ↦ hle ξ, squeeze_zero_norm hle ?_⟩
  simpa [Function.comp] using
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hs)).const_mul C

/-- **Exponential Floquet growth (`Re(s) > 0`).** Any Floquet mode with `0 < s.re` and nonzero
`T`-periodic factor (`0 < T`) is unbounded on `[0, ∞)`. -/
theorem unbounded_of_floquetMode_re_pos {T : ℝ} (hT : 0 < T) {s : ℂ} (hs : 0 < s.re)
    {r : ℝ → E} (hper : Function.Periodic r T) (hne : r ≠ 0) :
    ∀ B : ℝ, ∃ ξ ≥ 0, B < ‖floquetMode s r ξ‖ := by
  have hnex : ∃ ξ₀ : ℝ, r ξ₀ ≠ 0 := by
    by_contra h0; push Not at h0; exact hne (funext h0)
  obtain ⟨ξ₀, hξ₀⟩ := hnex
  intro B
  have hlim : Filter.Tendsto
      (fun k : ℕ ↦ Real.exp (s.re * (ξ₀ + (k : ℝ) * T)) * ‖r ξ₀‖) Filter.atTop Filter.atTop :=
    (Real.tendsto_exp_atTop.comp ((tendsto_const_nhds.add_atTop
      (tendsto_natCast_atTop_atTop.atTop_mul_const hT)).const_mul_atTop hs)).atTop_mul_const
      (norm_pos_iff.mpr hξ₀)
  have hev_nonneg : ∀ᶠ k : ℕ in Filter.atTop, 0 ≤ ξ₀ + (k : ℝ) * T := by
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (max (-ξ₀ / T) 0))] with k hk
    have hk1 : -ξ₀ / T ≤ (k : ℝ) :=
      (le_max_left _ 0).trans ((Nat.le_ceil _).trans (by exact_mod_cast hk))
    have hk2 := mul_le_mul_of_nonneg_right hk1 hT.le
    rw [div_mul_cancel₀ (-ξ₀) hT.ne'] at hk2; linarith
  obtain ⟨k, hk0, hkB⟩ := (hev_nonneg.and (hlim.eventually_gt_atTop B)).exists
  exact ⟨ξ₀ + (k : ℝ) * T, hk0, by rwa [norm_floquetMode_eq, hper.nat_mul k ξ₀]⟩

private theorem complex_eq_of_re_im {s : ℂ} (hre : s.re = 0) {y : ℝ} (him : s.im = y) :
    s = Complex.I * (y : ℂ) := by apply Complex.ext <;> simp [hre, him]

/-- **Harmonic `T`-periodicity (`s.im ∈ Ω ℤ`).** -/
theorem periodic_floquetMode_of_im_eq_int_mul {T Ω : ℝ} (hT : T ≠ 0) (hΩ : Ω = 2 * Real.pi / T)
    {s : ℂ} (hre : s.re = 0) {k : ℤ} (him : s.im = (k : ℝ) * Ω)
    {r : ℝ → E} (hper : Function.Periodic r T) :
    Function.Periodic (floquetMode s r) T := fun ξ ↦ by
  rw [floquetMode_add_period s hper ξ]
  have hexp : Complex.exp (s * (T : ℂ)) = 1 := by
    rw [complex_eq_of_re_im hre him, hΩ]; refine Complex.exp_eq_one_iff.mpr ⟨k, ?_⟩
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hT]
  rw [hexp, one_smul]

/-- **Subharmonic `T`-antiperiodicity and `2T`-periodicity (`s.im ∈ (k + 1/2) Ω`).** -/
theorem antiperiodic_floquetMode_of_im_eq_half_add_int_mul {T Ω : ℝ} (hT : T ≠ 0)
    (hΩ : Ω = 2 * Real.pi / T) {s : ℂ} (hre : s.re = 0) {k : ℤ}
    (him : s.im = ((k : ℝ) + 1 / 2) * Ω) {r : ℝ → E} (hper : Function.Periodic r T) :
    (∀ ξ, floquetMode s r (ξ + T) = -floquetMode s r ξ) ∧
      Function.Periodic (floquetMode s r) (2 * T) := by
  have hanti : ∀ ξ, floquetMode s r (ξ + T) = -floquetMode s r ξ := fun ξ ↦ by
    rw [floquetMode_add_period s hper ξ]
    have hexp : Complex.exp (s * (T : ℂ)) = -1 := by
      rw [complex_eq_of_re_im hre him, hΩ]
      have harg : Complex.I * ((((k : ℝ) + 1 / 2) * (2 * Real.pi / T) : ℝ) : ℂ) * (T : ℂ) =
          (Real.pi : ℂ) * Complex.I + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hT]; ring
      rw [harg, Complex.exp_add, Complex.exp_pi_mul_I,
        Complex.exp_eq_one_iff.mpr ⟨k, rfl⟩, mul_one]
    rw [hexp, neg_one_smul]
  exact ⟨hanti, fun ξ ↦ by rw [show ξ + 2 * T = (ξ + T) + T by ring, hanti, hanti, neg_neg]⟩

/-- **Rational subharmonic `qT`-periodicity (`s.im = (p / q) Ω`).** -/
theorem periodic_floquetMode_of_im_div_rat {T Ω : ℝ} (hT : T ≠ 0) (hΩ : Ω = 2 * Real.pi / T)
    {q : ℕ} (hq : 0 < q) (p : ℤ) {s : ℂ} (hre : s.re = 0)
    (him : s.im = ((p : ℝ) / (q : ℝ)) * Ω) {r : ℝ → E} (hper : Function.Periodic r T) :
    Function.Periodic (floquetMode s r) ((q : ℝ) * T) := by
  have hper_q : Function.Periodic r ((q : ℝ) * T) := by
    simpa [nsmul_eq_mul] using hper.nat_mul q
  intro ξ; rw [floquetMode_add_period s hper_q ξ]
  have hexp : Complex.exp (s * (((q : ℝ) * T : ℝ) : ℂ)) = 1 := by
    rw [complex_eq_of_re_im hre him, hΩ]; refine Complex.exp_eq_one_iff.mpr ⟨p, ?_⟩
    push_cast; field_simp [Nat.cast_ne_zero.mpr hq.ne', Complex.ofReal_ne_zero.mpr hT]
  rw [hexp, one_smul]

end StabilityAndPeriodicity

section QuasiperiodicFloquet

private theorem bohrMean_complex_split {u : ℝ → ℂ} (hu : Continuous u) (μ S : ℝ) :
    ((S : ℂ)⁻¹ * ∫ t in (0 : ℝ)..S,
        ((u t).re : ℂ) * Complex.exp (-(Complex.I * (μ : ℂ) * (t : ℂ)))) +
      Complex.I * ((S : ℂ)⁻¹ * ∫ t in (0 : ℝ)..S,
        ((u t).im : ℂ) * Complex.exp (-(Complex.I * (μ : ℂ) * (t : ℂ)))) =
      (S : ℂ)⁻¹ * ∫ t in (0 : ℝ)..S,
        u t * Complex.exp (-(Complex.I * (μ : ℂ) * (t : ℂ))) := by
  have hi1 : IntervalIntegrable (fun t : ℝ ↦
      ((u t).re : ℂ) * Complex.exp (-(Complex.I * (μ : ℂ) * (t : ℂ)))) volume 0 S :=
    ((Complex.continuous_ofReal.comp (Complex.continuous_re.comp hu)).mul
      (by fun_prop)).intervalIntegrable 0 S
  have hi2 : IntervalIntegrable (fun t : ℝ ↦
      Complex.I * (((u t).im : ℂ) * Complex.exp (-(Complex.I * (μ : ℂ) * (t : ℂ)))))
      volume 0 S :=
    (continuous_const.mul ((Complex.continuous_ofReal.comp (Complex.continuous_im.comp hu)).mul
      (by fun_prop))).intervalIntegrable 0 S
  rw [show Complex.I * ((S : ℂ)⁻¹ * ∫ t in (0 : ℝ)..S,
      ((u t).im : ℂ) * Complex.exp (-(Complex.I * (μ : ℂ) * (t : ℂ)))) =
      (S : ℂ)⁻¹ * ∫ t in (0 : ℝ)..S,
        Complex.I * (((u t).im : ℂ) * Complex.exp (-(Complex.I * (μ : ℂ) * (t : ℂ)))) by
    rw [intervalIntegral.integral_const_mul]; ring,
    ← mul_add, ← intervalIntegral.integral_add hi1 hi2]
  congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hreim : ((u t).re : ℂ) + Complex.I * ((u t).im : ℂ) = u t := by
    simp [mul_comm Complex.I]
  conv_rhs => rw [← hreim]
  ring

private theorem tendsto_bohrMean_complex_of_periodic {T : ℝ} (hT : 0 < T) {u : ℝ → ℂ}
    (hu : Continuous u) (hper : Function.Periodic u T) (μ : ℝ)
    (hμ : ∀ k : ℤ, μ * T ≠ 2 * Real.pi * k) :
    Filter.Tendsto (fun X : ℝ ↦ (X : ℂ)⁻¹ *
      ∫ t in (0 : ℝ)..X, u t * Complex.exp (-(Complex.I * (μ : ℂ) * (t : ℂ))))
      Filter.atTop (𝓝 0) := by
  have hRe := Real.hasBohrFourierCoeff_zero_of_periodic (Complex.continuous_re.comp hu) hT
    (fun t ↦ congrArg Complex.re (hper t)) hμ
  have hIm := Real.hasBohrFourierCoeff_zero_of_periodic (Complex.continuous_im.comp hu) hT
    (fun t ↦ congrArg Complex.im (hper t)) hμ
  rw [Real.hasBohrFourierCoeff_def] at hRe hIm
  have hcomb := hRe.add (hIm.const_mul Complex.I)
  rw [mul_zero, add_zero] at hcomb
  exact hcomb.congr (fun X ↦ bohrMean_complex_split hu μ X)

private theorem tendsto_bohrMean_complex_of_periodic_res {T : ℝ} (hT : 0 < T) {u : ℝ → ℂ}
    (hu : Continuous u) (hper : Function.Periodic u T) {μ : ℝ}
    (hμ : ∃ k : ℤ, μ * T = 2 * Real.pi * k) :
    Filter.Tendsto (fun X : ℝ ↦ (X : ℂ)⁻¹ *
      ∫ t in (0 : ℝ)..X, u t * Complex.exp (-(Complex.I * (μ : ℂ) * (t : ℂ))))
      Filter.atTop (𝓝 ((T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T,
        u t * Complex.exp (-(Complex.I * (μ : ℂ) * (t : ℂ))))) := by
  have hRe := Real.hasBohrFourierCoeff_of_periodic_of_eq_two_pi_mul_int
    (Complex.continuous_re.comp hu) hT (fun t ↦ congrArg Complex.re (hper t)) hμ
  have hIm := Real.hasBohrFourierCoeff_of_periodic_of_eq_two_pi_mul_int
    (Complex.continuous_im.comp hu) hT (fun t ↦ congrArg Complex.im (hper t)) hμ
  rw [Real.hasBohrFourierCoeff_def] at hRe hIm
  dsimp only [Function.comp_def] at hRe hIm
  have hcomb := hRe.add (hIm.const_mul Complex.I)
  rw [bohrMean_complex_split hu μ T] at hcomb
  exact hcomb.congr (fun X ↦ bohrMean_complex_split hu μ X)

/-- **Exact Bohr–Fourier coefficient of the real part of an irrational-frequency Floquet mode.**
For `T > 0` (`[Fact (0 < T)]`), `Ω = 2π / T`, continuous `T`-periodic `r : ℝ → ℂ`, and
`Irrational (ω / Ω)`, the Bohr–Fourier coefficient of `ξ ↦ (exp (I * ω * ξ) * r ξ).re` at
frequency `ω + h * Ω` (`h : ℤ`) equals
`(1 / 2) * AddCircle.fourierCoeff (fun z : AddCircle T ↦ hper.lift z) h`. -/
theorem hasBohrFourierCoeff_re_exp_I_mul_periodic {T : ℝ} [hT : Fact (0 < T)] {Ω ω : ℝ}
    (hΩ : Ω = 2 * Real.pi / T) {r : ℝ → ℂ} (hr : Continuous r)
    (hper : Function.Periodic r T) (hirr : Irrational (ω / Ω)) (h : ℤ) :
    Real.HasBohrFourierCoeff
      (fun ξ ↦ (Complex.exp (Complex.I * (ω : ℂ) * (ξ : ℂ)) * r ξ).re)
      (ω + (h : ℝ) * Ω)
      ((1 / 2 : ℂ) * AddCircle.fourierCoeff (fun z : AddCircle T ↦ hper.lift z) h) := by
  have hT_pos : 0 < T := hT.out
  have hΩ_pos : 0 < Ω := hΩ ▸ div_pos Real.two_pi_pos hT_pos
  have hmean1 := tendsto_bohrMean_complex_of_periodic_res hT_pos hr hper (μ := (h : ℝ) * Ω)
    ⟨h, by rw [hΩ]; field_simp [hT_pos.ne']⟩
  have hnonres : ∀ k : ℤ, (2 * ω + (h : ℝ) * Ω) * T ≠ 2 * Real.pi * k := fun k hk ↦ by
    have hk' : (2 * ω + (h : ℝ) * Ω) * T = (k : ℝ) * Ω * T := by
      rw [hΩ] at hk ⊢; field_simp [hT_pos.ne'] at hk ⊢; linarith
    have hdiv := mul_right_cancel₀ hT_pos.ne' hk'
    exact hirr.ne_rational (k - h) 2 (by push_cast; field_simp [hΩ_pos.ne']; linarith)
  let rConj : ℝ → ℂ := fun t ↦ star (r t)
  have hmean2 := tendsto_bohrMean_complex_of_periodic hT_pos (continuous_star.comp hr)
    (fun t ↦ congrArg star (hper t)) (2 * ω + (h : ℝ) * Ω) hnonres
  dsimp only [Function.comp_def] at hmean2
  have hfc_eq : (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T,
      r t * Complex.exp (-(Complex.I * (((h : ℝ) * Ω : ℝ) : ℂ) * (t : ℂ))) =
      AddCircle.fourierCoeff (fun z : AddCircle T ↦ hper.lift z) h := by
    rw [AddCircle.fourierCoeff_eq_intervalIntegral _ h 0, zero_add, Complex.real_smul, one_div]
    push_cast; congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [hper.lift_coe t, smul_eq_mul, AddCircle.fourier_coe_apply, hΩ]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((-h : ℤ) : ℂ) * (t : ℂ) / (T : ℂ) =
        -(Complex.I * (((h : ℝ) * (2 * Real.pi / T) : ℝ) : ℂ) * (t : ℂ)) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hT_pos.ne']
    rw [harg, mul_comm]; push_cast; rfl
  rw [hfc_eq] at hmean1
  have hcomb := (hmean1.add hmean2).const_mul (1 / 2 : ℂ)
  rw [add_zero] at hcomb; rw [Real.hasBohrFourierCoeff_def]
  refine hcomb.congr fun X ↦ ?_
  have hi1 : IntervalIntegrable (fun t : ℝ ↦
      r t * Complex.exp (-(Complex.I * (((h : ℝ) * Ω : ℝ) : ℂ) * (t : ℂ)))) volume 0 X :=
    (hr.mul (by fun_prop)).intervalIntegrable 0 X
  have hi2 : IntervalIntegrable (fun t : ℝ ↦
      rConj t * Complex.exp (-(Complex.I * ((2 * ω + (h : ℝ) * Ω : ℝ) : ℂ) * (t : ℂ))))
      volume 0 X := ((continuous_star.comp hr).mul (by fun_prop)).intervalIntegrable 0 X
  rw [mul_add, ← mul_assoc (1 / 2 : ℂ) (X : ℂ)⁻¹, ← mul_assoc (1 / 2 : ℂ) (X : ℂ)⁻¹,
    mul_comm (1 / 2 : ℂ) (X : ℂ)⁻¹, mul_assoc (X : ℂ)⁻¹ (1 / 2 : ℂ),
    mul_assoc (X : ℂ)⁻¹ (1 / 2 : ℂ), ← mul_add, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (hi1.const_mul (1 / 2 : ℂ)) (hi2.const_mul (1 / 2 : ℂ))]
  congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hre : (((Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * r t).re : ℝ) : ℂ) =
      (1 / 2 : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * r t +
        star (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * r t)) := by
    have hadd := Complex.add_conj (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * r t)
    change _ = (1 / 2 : ℂ) * (_ + (starRingEnd ℂ) _); rw [hadd]; push_cast; ring
  have hstar_exp : star (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * r t) =
      Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) * rConj t := by
    change (starRingEnd ℂ) (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * r t) = _
    rw [map_mul, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I,
      Complex.conj_ofReal, Complex.conj_ofReal]; rfl
  have hexp1 : Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        Complex.exp (-(Complex.I * ((ω + (h : ℝ) * Ω : ℝ) : ℂ) * (t : ℂ))) =
      Complex.exp (-(Complex.I * (((h : ℝ) * Ω : ℝ) : ℂ) * (t : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp2 : Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
        Complex.exp (-(Complex.I * ((ω + (h : ℝ) * Ω : ℝ) : ℂ) * (t : ℂ))) =
      Complex.exp (-(Complex.I * ((2 * ω + (h : ℝ) * Ω : ℝ) : ℂ) * (t : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hre, hstar_exp, ← hexp1, ← hexp2]; ring

/-- **Non-periodicity of irrational Floquet modes with at least two nonzero harmonics.** -/
theorem not_isPosPeriodic_re_exp_I_mul_of_irrational {T : ℝ} [hT : Fact (0 < T)] {Ω ω : ℝ}
    (hΩ : Ω = 2 * Real.pi / T) {r : ℝ → ℂ} (hr : Continuous r)
    (hper : Function.Periodic r T) (hirr : Irrational (ω / Ω))
    (htwo : ∃ h₁ h₂ : ℤ, h₁ ≠ h₂ ∧
      AddCircle.fourierCoeff (fun z : AddCircle T ↦ hper.lift z) h₁ ≠ 0 ∧
      AddCircle.fourierCoeff (fun z : AddCircle T ↦ hper.lift z) h₂ ≠ 0) :
    ¬ Function.IsPosPeriodic
        (fun ξ : ℝ ↦ (Complex.exp (Complex.I * (ω : ℂ) * (ξ : ℂ)) * r ξ).re) := by
  obtain ⟨h₁, h₂, hne, hc₁, hc₂⟩ := htwo
  have hΩ_pos : 0 < Ω := hΩ ▸ div_pos Real.two_pi_pos hT.out
  have hf_cont : Continuous (fun ξ : ℝ ↦ (Complex.exp (Complex.I * (ω : ℂ) * (ξ : ℂ)) * r ξ).re) :=
    Complex.continuous_re.comp
      ((Continuous.cexp (continuous_const.mul Complex.continuous_ofReal)).mul hr)
  have hirr_ratio : Irrational ((ω + (h₁ : ℝ) * Ω) / (ω + (h₂ : ℝ) * Ω)) := by
    rw [irrational_iff_ne_rational]; intro p q hq heq
    have hω2_ne : ω + (h₂ : ℝ) * Ω ≠ 0 := fun _ ↦
      hirr.ne_int (-h₂) (by push_cast; field_simp [hΩ_pos.ne']; linarith)
    have hqR : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
    have hcross : (q : ℝ) * (ω + (h₁ : ℝ) * Ω) = (p : ℝ) * (ω + (h₂ : ℝ) * Ω) := by
      rw [div_eq_div_iff hω2_ne hqR] at heq; linarith
    have hqp : q - p ≠ 0 := fun h0 ↦ by
      have hpq : p = q := by omega
      subst hpq
      rcases mul_eq_zero.mp (show (p : ℝ) * (((h₁ : ℝ) - (h₂ : ℝ)) * Ω) = 0 by linarith) with
        hp0 | hdiff0
      · exact hqR hp0
      · rcases mul_eq_zero.mp hdiff0 with hh0 | hΩ0
        · exact hne (Int.cast_injective (sub_eq_zero.mp hh0))
        · exact hΩ_pos.ne' hΩ0
    exact hirr.ne_rational (p * h₂ - q * h₁) (q - p) (by
      push_cast; have hqpR : (q : ℝ) - (p : ℝ) ≠ 0 := by exact_mod_cast hqp
      field_simp [hΩ_pos.ne', hqpR]; linarith)
  exact Real.not_isPosPeriodic_of_incommensurable_bohrCoeffs hf_cont hirr_ratio
    (hasBohrFourierCoeff_re_exp_I_mul_periodic hΩ hr hper hirr h₁)
    (hasBohrFourierCoeff_re_exp_I_mul_periodic hΩ hr hper hirr h₂)
    (mul_ne_zero (by norm_num) hc₁) (mul_ne_zero (by norm_num) hc₂)

end QuasiperiodicFloquet

end ODE
