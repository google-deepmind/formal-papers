/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import PaperLib.Optimization.Nonconvex.MajorizationMinimization.Basic

/-!
# Complex MMSE and Rate-WMMSE Variational Duality

Foundational scalar specialization to `ℂ` for the linear minimum mean-squared error (MMSE)
equalizer and the variational weighted MMSE (WMMSE) reformulation of logarithmic achievable rates,
factored onto the `RCLike`-polymorphic `PaperLib.Optimization.mmseAffine`,
`PaperLib.Optimization.mmseOptEqualizer`, `PaperLib.Optimization.mmseMin`,
`PaperLib.Optimization.wmseNat`, and `PaperLib.Optimization.wmseLogb` carriers in
`PaperLib.Optimization.Nonconvex.MajorizationMinimization.Basic`:

1. **Complex scalar MSE and completion of squares**: `PaperLib.Optimization.complexMSE` and its
   exact quadratic completion `PaperLib.Optimization.complexMSE_eq_completion` around the
   conjugated equalizer `star h / (S + I)`.
2. **MMSE equalizer optimality and conjugation necessity**: `PaperLib.Optimization.mmseEqualizer`,
   exact minimum value `PaperLib.Optimization.complexMSE_mmseEqualizer`, global optimality
   (`PaperLib.Optimization.complexMSE_mmseEqualizer_le` for positive total power `0 < S + I`,
   `PaperLib.Optimization.complexMSE_mmseEqualizer_le_of_nonneg` for `0 ≤ I`, and boundary
   counterexample `PaperLib.Optimization.not_complexMSE_mmseEqualizer_le_at_zero_total` at
   `S + I = 0`), unique minimizer characterization
   `PaperLib.Optimization.complexMSE_mmseEqualizer_eq_iff`, and strict suboptimality of the
   unconjugated equalizer `h / (S + I)` on non-real channels
   (`PaperLib.Optimization.complexMSE_unconjugated_strict_gt`).
3. **Probabilistic MMSE expectation**: `PaperLib.Optimization.expected_complexMSE_eq` identifying
   the expected squared estimation error `∫ ω, Complex.normSq (g * (h * s ω + w ω) - s ω) ∂μ` with
   `complexMSE (Complex.normSq h + I) h g` for unit-power signals uncorrelated with noise.
4. **Rate-WMMSE variational duality**: variational functionals `PaperLib.Optimization.natWMSE`
   (in nats) and `PaperLib.Optimization.bitWMSE` (in bits), sharp lower bounds and equality
   characterizations (`PaperLib.Optimization.natWMSE_ge_one_add_log`,
   `PaperLib.Optimization.natWMSE_inv_eq`, `PaperLib.Optimization.natWMSE_eq_iff`,
   `PaperLib.Optimization.bitWMSE_ge_one_add_logb`, `PaperLib.Optimization.bitWMSE_inv_eq`,
   `PaperLib.Optimization.bitWMSE_eq_iff`), joint rate–WMMSE duality
   (`PaperLib.Optimization.bitWMSE_rate_duality`, `PaperLib.Optimization.bitWMSE_rate_duality_eq`,
   `PaperLib.Optimization.bitWMSE_rate_duality_eq_iff`).

## Main declarations

* `PaperLib.Optimization.complexMSE`, `PaperLib.Optimization.complexMSE_def`,
  `PaperLib.Optimization.complexMSE_zero_right`, `PaperLib.Optimization.complexMSE_zero_eq`,
  `PaperLib.Optimization.complexMSE_eq_completion`.
* `PaperLib.Optimization.mmseEqualizer`, `PaperLib.Optimization.mmseEqualizer_def`,
  `PaperLib.Optimization.mmseEqualizer_zero`, `PaperLib.Optimization.complexMSE_mmseEqualizer`,
  `PaperLib.Optimization.complexMSE_mmseEqualizer_le`,
  `PaperLib.Optimization.complexMSE_mmseEqualizer_le_of_nonneg`,
  `PaperLib.Optimization.not_complexMSE_mmseEqualizer_le_at_zero_total`,
  `PaperLib.Optimization.complexMSE_mmseEqualizer_eq_iff`,
  `PaperLib.Optimization.complexMSE_unconjugated_strict_gt`.
* `PaperLib.Optimization.expected_complexMSE_eq`.
* `PaperLib.Optimization.natWMSE`, `PaperLib.Optimization.natWMSE_def`,
  `PaperLib.Optimization.natWMSE_ge_one_add_log`, `PaperLib.Optimization.natWMSE_inv_eq`,
  `PaperLib.Optimization.natWMSE_eq_iff`.
* `PaperLib.Optimization.bitWMSE`, `PaperLib.Optimization.bitWMSE_def`,
  `PaperLib.Optimization.bitWMSE_ge_one_add_logb`, `PaperLib.Optimization.bitWMSE_inv_eq`,
  `PaperLib.Optimization.bitWMSE_eq_iff`.
* `PaperLib.Optimization.bitWMSE_rate_duality`, `PaperLib.Optimization.bitWMSE_rate_duality_eq`,
  `PaperLib.Optimization.bitWMSE_rate_duality_eq_iff`.

## References

* Bojiang Li, Wen Chen, Zhendong Li, Qingqing Wu, Nan Cheng, et al., *Robust Weighted Sum-Rate
  Maximization for Transmissive RIS Transmitter Enabled RSMA Networks*, arXiv:2307.12307 (2023)
  (source licensed under CC0 1.0).
-/

public section

open MeasureTheory

namespace PaperLib.Optimization

/-! ### Section 1: Complex MSE and Completion of Squares -/

section ComplexMSE

/-- Complex scalar mean-squared error `|g|² T - 2 Re(g h) + 1` for total received power `T : ℝ`,
channel coefficient `h : ℂ`, and linear equalizer `g : ℂ`. -/
noncomputable def complexMSE (T : ℝ) (h g : ℂ) : ℝ :=
  mmseAffine T h g

/-- Definitional unfolding of `PaperLib.Optimization.complexMSE`. -/
theorem complexMSE_def (T : ℝ) (h g : ℂ) :
    complexMSE T h g = Complex.normSq g * T - 2 * (g * h).re + 1 := by
  rw [complexMSE, mmseAffine_def, Complex.normSq_eq_norm_sq, RCLike.re_eq_complex_re]

/-- When the channel coefficient `h` vanishes, `complexMSE T 0 g` reduces to
`Complex.normSq g * T + 1`. -/
@[simp]
theorem complexMSE_zero_right (T : ℝ) (g : ℂ) :
    complexMSE T 0 g = Complex.normSq g * T + 1 := by
  rw [complexMSE, mmseAffine_zero_channel, Complex.normSq_eq_norm_sq]

/-- When the equalizer `g` vanishes, `complexMSE T h 0` equals `1`. -/
@[simp]
theorem complexMSE_zero_eq (T : ℝ) (h : ℂ) :
    complexMSE T h 0 = 1 :=
  mmseAffine_zero_right T h

/-- Completion of squares for `PaperLib.Optimization.complexMSE`: when `Complex.normSq h = S` and
`S + I ≠ 0`, `complexMSE (S + I) h g` splits into `(S + I) * |g - h* / (S + I)|² + I / (S + I)`. -/
theorem complexMSE_eq_completion {S I : ℝ} {h g : ℂ}
    (hS : Complex.normSq h = S) (hSI : S + I ≠ 0) :
    complexMSE (S + I) h g =
      (S + I) * Complex.normSq (g - star h / (S + I)) + I / (S + I) := by
  rw [complexMSE, mmseAffine_eq_mmseMin_add hSI h g, mmseMin_def, mmseOptEqualizer_def,
    ← Complex.normSq_eq_norm_sq, hS, add_sub_cancel_left, ← Complex.normSq_eq_norm_sq, add_comm]
  simp

end ComplexMSE

/-! ### Section 2: Complex Linear MMSE Equalizer and Optimality -/

section MMSEEqualizer

/-- Scalar complex linear MMSE equalizer `h* / T` for channel coefficient `h : ℂ` and total
received power `T : ℝ`. -/
noncomputable def mmseEqualizer (T : ℝ) (h : ℂ) : ℂ :=
  mmseOptEqualizer T h

/-- Definitional unfolding of `PaperLib.Optimization.mmseEqualizer`. -/
theorem mmseEqualizer_def (T : ℝ) (h : ℂ) :
    mmseEqualizer T h = star h / T :=
  mmseOptEqualizer_def T h

/-- The MMSE equalizer vanishes when the channel coefficient `h` is zero. -/
@[simp]
theorem mmseEqualizer_zero (T : ℝ) :
    mmseEqualizer T 0 = 0 :=
  mmseOptEqualizer_zero_right T

/-- Value of `PaperLib.Optimization.complexMSE` at the MMSE equalizer: when
`Complex.normSq h = S` and `S + I ≠ 0`,
`complexMSE (S + I) h (mmseEqualizer (S + I) h) = I / (S + I)`. -/
theorem complexMSE_mmseEqualizer {S I : ℝ} {h : ℂ}
    (hS : Complex.normSq h = S) (hSI : S + I ≠ 0) :
    complexMSE (S + I) h (mmseEqualizer (S + I) h) = I / (S + I) := by
  rw [complexMSE, mmseEqualizer, mmseAffine_mmseOptEqualizer hSI h, mmseMin_def,
    ← Complex.normSq_eq_norm_sq, hS, add_sub_cancel_left]

/-- Global optimality of `PaperLib.Optimization.mmseEqualizer` under positive total power
`0 < S + I`. -/
theorem complexMSE_mmseEqualizer_le {S I : ℝ} {h g : ℂ}
    (hS : Complex.normSq h = S) (hSI : 0 < S + I) :
    complexMSE (S + I) h (mmseEqualizer (S + I) h) ≤ complexMSE (S + I) h g := by
  let _ := hS
  rw [complexMSE, complexMSE, mmseEqualizer, mmseAffine_mmseOptEqualizer hSI.ne' h]
  exact mmseMin_le_mmseAffine hSI h g

/-- Global optimality of `PaperLib.Optimization.mmseEqualizer` under nonnegative
interference-plus-noise power `0 ≤ I` (including the zero-power boundary `S = 0, I = 0`). -/
theorem complexMSE_mmseEqualizer_le_of_nonneg {S I : ℝ} {h g : ℂ}
    (hS : Complex.normSq h = S) (hI : 0 ≤ I) :
    complexMSE (S + I) h (mmseEqualizer (S + I) h) ≤ complexMSE (S + I) h g := by
  have hS0 : 0 ≤ S := hS ▸ Complex.normSq_nonneg h
  rcases eq_or_lt_of_le (add_nonneg hS0 hI) with h0 | hpos
  · have hh : h = 0 := Complex.normSq_eq_zero.mp (hS.trans (by linarith))
    subst hh
    simp [← h0]
  · exact complexMSE_mmseEqualizer_le hS hpos

/-- Boundary counterexample showing that `0 ≤ S + I` alone does not suffice for
`complexMSE_mmseEqualizer_le` when `I < 0` and `S + I = 0`. -/
theorem not_complexMSE_mmseEqualizer_le_at_zero_total :
    ∃ (S I : ℝ) (h g : ℂ), Complex.normSq h = S ∧ 0 ≤ S + I ∧
      complexMSE (S + I) h g < complexMSE (S + I) h (mmseEqualizer (S + I) h) := by
  refine ⟨1, -1, 1, 2, by norm_num, by norm_num, ?_⟩
  norm_num [complexMSE_def, mmseEqualizer_def, Complex.normSq_apply]

/-- Uniqueness of the MMSE equalizer when `Complex.normSq h = S` and `0 < S + I`: equality holds
in `complexMSE_mmseEqualizer_le` if and only if `g = mmseEqualizer (S + I) h`. -/
theorem complexMSE_mmseEqualizer_eq_iff {S I : ℝ} {h g : ℂ}
    (hS : Complex.normSq h = S) (hSI : 0 < S + I) :
    complexMSE (S + I) h g = complexMSE (S + I) h (mmseEqualizer (S + I) h) ↔
      g = mmseEqualizer (S + I) h := by
  let _ := hS
  rw [complexMSE, complexMSE, mmseEqualizer, mmseAffine_mmseOptEqualizer hSI.ne' h]
  exact mmseAffine_eq_mmseMin_iff hSI h g

/-- Strict suboptimality of the unconjugated equalizer `h / (S + I)` whenever `h.im ≠ 0`,
`Complex.normSq h = S`, `0 ≤ S`, and `0 < I`. -/
theorem complexMSE_unconjugated_strict_gt {S I : ℝ} {h : ℂ}
    (him : h.im ≠ 0) (hS : Complex.normSq h = S) (hS0 : 0 ≤ S) (hI0 : 0 < I) :
    complexMSE (S + I) h (mmseEqualizer (S + I) h) < complexMSE (S + I) h (h / (S + I)) := by
  have hSI : 0 < S + I := add_pos_of_nonneg_of_pos hS0 hI0
  rw [complexMSE_mmseEqualizer hS hSI.ne', complexMSE_eq_completion hS hSI.ne',
    lt_add_iff_pos_left]
  refine mul_pos hSI (Complex.normSq_pos.mpr ?_)
  intro hsub
  rw [← Complex.ofReal_add] at hsub
  have him_eq : (h / ↑(S + I) - star h / ↑(S + I)).im = 0 := by
    rw [hsub, Complex.zero_im]
  rw [Complex.star_def] at him_eq
  simp only [Complex.sub_im, Complex.div_ofReal_im, Complex.conj_im] at him_eq
  have hzero : 2 * h.im / (S + I) = 0 := by rw [← him_eq]; ring
  have h2im : 2 * h.im = 0 := (div_eq_zero_iff.mp hzero).resolve_right hSI.ne'
  exact him (by linarith)

end MMSEEqualizer

/-! ### Section 3: Probabilistic MMSE Expectation Identity -/

section ProbabilisticMSE

/-- On a measure space `(Ω, μ)`, if `s` has unit second moment, `w` has second moment `I`,
and `∫ ω, s ω * star (w ω) ∂μ = 0`, then the expected squared error of estimating `s` from
`h * s + w` via `g` equals `complexMSE (Complex.normSq h + I) h g`. -/
theorem expected_complexMSE_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {I : ℝ} {h g : ℂ} {s w : Ω → ℂ}
    (hs_int : Integrable (fun ω ↦ Complex.normSq (s ω)) μ)
    (hw_int : Integrable (fun ω ↦ Complex.normSq (w ω)) μ)
    (hsw_int : Integrable (fun ω ↦ s ω * star (w ω)) μ)
    (hs_eq : ∫ ω, Complex.normSq (s ω) ∂μ = 1)
    (hw_eq : ∫ ω, Complex.normSq (w ω) ∂μ = I)
    (hsw_eq : ∫ ω, s ω * star (w ω) ∂μ = 0) :
    ∫ ω, Complex.normSq (g * (h * s ω + w ω) - s ω) ∂μ =
      complexMSE (Complex.normSq h + I) h g := by
  let c : ℂ := (g * h - 1) * star g
  have hpt : ∀ ω : Ω, Complex.normSq (g * (h * s ω + w ω) - s ω) =
      Complex.normSq (g * h - 1) * Complex.normSq (s ω) +
        Complex.normSq g * Complex.normSq (w ω) +
        2 * (c * (s ω * star (w ω))).re := by
    intro ω
    simp only [c, Complex.star_def, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
      Complex.one_im, Complex.conj_re, Complex.conj_im]
    ring
  have h1 : Integrable (fun ω ↦ Complex.normSq (g * h - 1) * Complex.normSq (s ω)) μ :=
    hs_int.const_mul _
  have h2 : Integrable (fun ω ↦ Complex.normSq g * Complex.normSq (w ω)) μ :=
    hw_int.const_mul _
  have h12 : Integrable (fun ω ↦ Complex.normSq (g * h - 1) * Complex.normSq (s ω) +
      Complex.normSq g * Complex.normSq (w ω)) μ := h1.add h2
  have hc_int : Integrable (fun ω ↦ c * (s ω * star (w ω))) μ :=
    hsw_int.const_mul c
  have h3 : Integrable (fun ω ↦ 2 * (c * (s ω * star (w ω))).re) μ :=
    (Complex.reCLM.integrable_comp hc_int).const_mul 2
  have hcross : ∫ ω, (c * (s ω * star (w ω))).re ∂μ = 0 := by
    change ∫ ω, Complex.reCLM (c * (s ω * star (w ω))) ∂μ = 0
    rw [Complex.reCLM.integral_comp_comm hc_int, integral_const_mul, hsw_eq, mul_zero,
      map_zero]
  simp_rw [hpt]
  rw [integral_add h12 h3, integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    hs_eq, hw_eq, hcross]
  simp only [complexMSE_def, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im]
  ring

end ProbabilisticMSE

/-! ### Section 4: Variational Rate-WMMSE Duality -/

section RateWMMSE

/-- Natural-logarithm (nat-unit) weighted MSE variational functional `ω * ε - Real.log ω`. -/
noncomputable def natWMSE (ω ε : ℝ) : ℝ :=
  wmseNat ω ε

/-- Definitional unfolding of `PaperLib.Optimization.natWMSE`. -/
theorem natWMSE_def (ω ε : ℝ) :
    natWMSE ω ε = ω * ε - Real.log ω :=
  wmseNat_def ω ε

/-- Sharp variational lower bound for `PaperLib.Optimization.natWMSE`: for `0 < ω` and `0 < ε`,
`1 + Real.log ε ≤ natWMSE ω ε`. -/
theorem natWMSE_ge_one_add_log {ω ε : ℝ} (hω : 0 < ω) (hε : 0 < ε) :
    1 + Real.log ε ≤ natWMSE ω ε :=
  one_add_log_le_wmseNat hω hε

/-- Attainment of the variational bound for `PaperLib.Optimization.natWMSE` at `ω = ε⁻¹`
(`ε ≠ 0`). -/
theorem natWMSE_inv_eq {ε : ℝ} (hε : ε ≠ 0) :
    natWMSE ε⁻¹ ε = 1 + Real.log ε := by
  rw [natWMSE, wmseNat_def, inv_mul_cancel₀ hε, Real.log_inv]
  ring

/-- Equality characterization for `PaperLib.Optimization.natWMSE` (`0 < ω`, `0 < ε`):
`natWMSE ω ε = 1 + Real.log ε` if and only if `ω = ε⁻¹`. -/
theorem natWMSE_eq_iff {ω ε : ℝ} (hω : 0 < ω) (hε : 0 < ε) :
    natWMSE ω ε = 1 + Real.log ε ↔ ω = ε⁻¹ :=
  wmseNat_eq_one_add_log_iff hω hε

/-- Base-2 (bit-unit) weighted MSE variational functional
`(ω * ε - 1) / Real.log 2 - Real.logb 2 ω + 1`. -/
noncomputable def bitWMSE (ω ε : ℝ) : ℝ :=
  wmseLogb 2 ω (ε / Real.log 2) + (1 - (Real.log 2)⁻¹)

/-- Definitional unfolding of `PaperLib.Optimization.bitWMSE`. -/
theorem bitWMSE_def (ω ε : ℝ) :
    bitWMSE ω ε = (ω * ε - 1) / Real.log 2 - Real.logb 2 ω + 1 := by
  rw [bitWMSE, wmseLogb_def]
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [h2]
  ring

/-- Sharp variational lower bound for `PaperLib.Optimization.bitWMSE`: for `0 < ω` and `0 < ε`,
`1 + Real.logb 2 ε ≤ bitWMSE ω ε`. -/
theorem bitWMSE_ge_one_add_logb {ω ε : ℝ} (hω : 0 < ω) (hε : 0 < ε) :
    1 + Real.logb 2 ε ≤ bitWMSE ω ε := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := inv_log_add_logb_le_wmseLogb one_lt_two hω (div_pos hε h2)
  rw [Real.logb_div hε.ne' h2.ne'] at h
  rw [bitWMSE]
  linarith

/-- Attainment of the variational bound for `PaperLib.Optimization.bitWMSE` at `ω = ε⁻¹`
(`ε ≠ 0`). -/
theorem bitWMSE_inv_eq {ε : ℝ} (hε : ε ≠ 0) :
    bitWMSE ε⁻¹ ε = 1 + Real.logb 2 ε := by
  rw [bitWMSE, wmseLogb_def, Real.logb_inv]
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hε, h2]
  ring

/-- Equality characterization for `PaperLib.Optimization.bitWMSE` (`0 < ω`, `0 < ε`):
`bitWMSE ω ε = 1 + Real.logb 2 ε` if and only if `ω = ε⁻¹`. -/
theorem bitWMSE_eq_iff {ω ε : ℝ} (hω : 0 < ω) (hε : 0 < ε) :
    bitWMSE ω ε = 1 + Real.logb 2 ε ↔ ω = ε⁻¹ := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hiff := wmseLogb_eq_min_iff one_lt_two hω (div_pos hε h2)
  rw [Real.logb_div hε.ne' h2.ne', div_mul_cancel₀ _ h2.ne'] at hiff
  rw [bitWMSE, ← hiff]
  constructor <;> intro h <;> linarith

/-- Joint rate-WMMSE variational duality: for `0 ≤ S`, `0 < I`, `Complex.normSq h = S`,
`0 < ω`, and any `g : ℂ`, `1 - Real.logb 2 (1 + S / I) ≤ bitWMSE ω (complexMSE (S + I) h g)`. -/
theorem bitWMSE_rate_duality {S I ω : ℝ} {h : ℂ} (hS0 : 0 ≤ S) (hI0 : 0 < I)
    (hS : Complex.normSq h = S) (hω : 0 < ω) (g : ℂ) :
    1 - Real.logb 2 (1 + S / I) ≤ bitWMSE ω (complexMSE (S + I) h g) := by
  have hSI : 0 < S + I := add_pos_of_nonneg_of_pos hS0 hI0
  have hnorm : ‖h‖ ^ 2 = S := by simpa [Complex.normSq_eq_norm_sq] using hS
  have hmmse_pos : 0 < mmseMin (S + I) h :=
    mmseMin_pos_of_normSq_lt (by linarith : ‖h‖ ^ 2 < S + I)
  have hmse_le : mmseMin (S + I) h ≤ complexMSE (S + I) h g :=
    mmseMin_le_mmseAffine hSI h g
  have hmse_pos : 0 < complexMSE (S + I) h g := lt_of_lt_of_le hmmse_pos hmse_le
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog : Real.logb 2 (mmseMin (S + I) h) ≤ Real.logb 2 (complexMSE (S + I) h g) := by
    rw [Real.logb, Real.logb]
    exact div_le_div_of_nonneg_right (Real.log_le_log hmmse_pos hmse_le) h2.le
  have hrate : Real.logb 2 (mmseMin (S + I) h) = -Real.logb 2 (1 + S / I) := by
    have hr := logb_one_add_sinr_eq_neg_logb_mmseMin one_lt_two h hI0
    rw [hnorm] at hr
    linarith
  have hbit := bitWMSE_ge_one_add_logb hω hmse_pos
  linarith

/-- Equality attainment in `PaperLib.Optimization.bitWMSE_rate_duality` at the optimal weight
`ω = (S + I) / I` and MMSE equalizer `g = mmseEqualizer (S + I) h`. -/
theorem bitWMSE_rate_duality_eq {S I : ℝ} {h : ℂ} (hS0 : 0 ≤ S) (hI0 : 0 < I)
    (hS : Complex.normSq h = S) :
    bitWMSE ((S + I) / I) (complexMSE (S + I) h (mmseEqualizer (S + I) h)) =
      1 - Real.logb 2 (1 + S / I) := by
  have hSI : 0 < S + I := add_pos_of_nonneg_of_pos hS0 hI0
  have hnorm : ‖h‖ ^ 2 = S := by simpa [Complex.normSq_eq_norm_sq] using hS
  have hmmse_eq : mmseMin (S + I) h = I / (S + I) := by
    rw [← hnorm, mmseMin_add_normSq_eq]
  have hmmse_ne : mmseMin (S + I) h ≠ 0 := by
    rw [hmmse_eq]
    exact (div_pos hI0 hSI).ne'
  have hinv : (S + I) / I = (mmseMin (S + I) h)⁻¹ := by
    rw [hmmse_eq, inv_div]
  have hrate : Real.logb 2 (mmseMin (S + I) h) = -Real.logb 2 (1 + S / I) := by
    have hr := logb_one_add_sinr_eq_neg_logb_mmseMin one_lt_two h hI0
    rw [hnorm] at hr
    linarith
  rw [complexMSE, mmseEqualizer, mmseAffine_mmseOptEqualizer hSI.ne' h, hinv,
    bitWMSE_inv_eq hmmse_ne, hrate]
  ring

/-- Joint uniqueness of the saddle point in `PaperLib.Optimization.bitWMSE_rate_duality`:
`bitWMSE ω (complexMSE (S + I) h g) = 1 - Real.logb 2 (1 + S / I)` if and only if
`ω = (S + I) / I` and `g = mmseEqualizer (S + I) h`. -/
theorem bitWMSE_rate_duality_eq_iff {S I ω : ℝ} {h : ℂ} (hS0 : 0 ≤ S) (hI0 : 0 < I)
    (hS : Complex.normSq h = S) (hω : 0 < ω) (g : ℂ) :
    bitWMSE ω (complexMSE (S + I) h g) = 1 - Real.logb 2 (1 + S / I) ↔
      ω = (S + I) / I ∧ g = mmseEqualizer (S + I) h := by
  refine ⟨fun heq ↦ ?_, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ bitWMSE_rate_duality_eq hS0 hI0 hS⟩
  have hSI : 0 < S + I := add_pos_of_nonneg_of_pos hS0 hI0
  have hnorm : ‖h‖ ^ 2 = S := by simpa [Complex.normSq_eq_norm_sq] using hS
  have hmmse_eq : mmseMin (S + I) h = I / (S + I) := by
    rw [← hnorm, mmseMin_add_normSq_eq]
  have hmmse_pos : 0 < mmseMin (S + I) h :=
    mmseMin_pos_of_normSq_lt (by linarith : ‖h‖ ^ 2 < S + I)
  have hmse_le : mmseMin (S + I) h ≤ complexMSE (S + I) h g :=
    mmseMin_le_mmseAffine hSI h g
  have hmse_pos : 0 < complexMSE (S + I) h g := lt_of_lt_of_le hmmse_pos hmse_le
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_le : Real.logb 2 (mmseMin (S + I) h) ≤ Real.logb 2 (complexMSE (S + I) h g) := by
    rw [Real.logb, Real.logb]
    exact div_le_div_of_nonneg_right (Real.log_le_log hmmse_pos hmse_le) h2.le
  have hrate : Real.logb 2 (mmseMin (S + I) h) = -Real.logb 2 (1 + S / I) := by
    have hr := logb_one_add_sinr_eq_neg_logb_mmseMin one_lt_two h hI0
    rw [hnorm] at hr
    linarith
  have hbit := bitWMSE_ge_one_add_logb hω hmse_pos
  have hmse_eq : complexMSE (S + I) h g = mmseMin (S + I) h := by
    have hlogb_eq : Real.logb 2 (mmseMin (S + I) h) = Real.logb 2 (complexMSE (S + I) h g) := by
      linarith
    rw [Real.logb, Real.logb] at hlogb_eq
    have hlog_eq := (div_left_inj₀ h2.ne').mp hlogb_eq
    exact (Real.log_injOn_pos hmmse_pos hmse_pos hlog_eq).symm
  have hg : g = mmseEqualizer (S + I) h :=
    (mmseAffine_eq_mmseMin_iff hSI h g).mp hmse_eq
  have hω_eq : ω = (S + I) / I := by
    have hbit_eq : bitWMSE ω (complexMSE (S + I) h g) =
        1 + Real.logb 2 (complexMSE (S + I) h g) := by
      linarith
    rw [(bitWMSE_eq_iff hω hmse_pos).mp hbit_eq, hmse_eq, hmmse_eq, inv_div]
  exact ⟨hω_eq, hg⟩

end RateWMMSE

end PaperLib.Optimization
