module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import PaperLib.Analysis.SpecialFunctions.SineIntegral

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gil-Pelaez's Fourier–Stieltjes Cumulative Distribution Inversion Theorem

Gil-Pelaez's inversion formula (J. Gil-Pelaez, *Note on the inversion theorem*, Biometrika 38
(1951), 481–482) recovers the cumulative distribution function of a Borel probability measure `μ`
on `ℝ` directly from its characteristic function `charFun μ`, assigning weight `1 / 2` to any atom
at the evaluation point `x`.

This module develops, under standard Lean axioms:

1. **Gil-Pelaez integrand and truncated/improper inversion integrals**:
   `MeasureTheory.gilPelaezIntegrand`
   (`-((Complex.exp (-(ω * x * Complex.I)) * charFun μ ω).im) / ω`), its reflected characteristic
   function form and spatial sine-integral integrand form, together with the truncated integral
   `MeasureTheory.gilPelaezTruncated` (`1 / 2 + π⁻¹ * ∫ ω in ε..T, gilPelaezIntegrand μ x ω`) and
   improper Bochner integral `MeasureTheory.gilPelaezIntegral`
   (`1 / 2 + π⁻¹ * ∫ ω in Set.Ioi 0, gilPelaezIntegrand μ x ω`).
2. **Fubini / sine-integral representation**:
   for any finite Borel measure `μ` on `ℝ` and `0 < ε ≤ T`,
   `∫ ω in ε..T, gilPelaezIntegrand μ x ω = ∫ u, (Si (T * (x - u)) - Si (ε * (x - u))) ∂μ`,
   its `ε → 0⁺` limit for probability measures via dominated convergence, and the direct `ε = 0`
   Fubini identity under finite first moment `Integrable id μ`.
3. **Gil-Pelaez inversion theorem (`T → ∞`)**:
   for any probability measure `μ` on `ℝ` and any `x : ℝ`,
   `1 / 2 + π⁻¹ * ∫ u, Real.sineIntegral (T * (x - u)) ∂μ` converges as `T → ∞` to
   `μ.real (Set.Iio x) + 2⁻¹ * μ.real {x}`, yielding the truncated `ε = 0` inversion theorem under
   `Integrable id μ` and its continuity-point / atomless specializations.
4. **Improper-to-Bochner upgrade without moment assumptions**:
   whenever `gilPelaezIntegrand μ x` is Bochner integrable on `Set.Ioi 0`, `gilPelaezIntegral μ x`
   equals `μ.real (Set.Iio x) + 2⁻¹ * μ.real {x}` (and `μ.real (Set.Iio x)` when `μ {x} = 0` or
   `[NullSingletonClass μ]`), requiring no moment assumption on `μ`.
5. **Dirac atom sharpness witnesses**:
   for `μ = Measure.dirac x`, `gilPelaezTruncated (Measure.dirac x) x ε T = 1 / 2` identically,
   while for `a < x` (respectively `x < a`), `gilPelaezTruncated (Measure.dirac a) x 0 T` converges
   to `1` (respectively `0`) as `T → ∞`.

## Main declarations

* `MeasureTheory.gilPelaezIntegrand`, `MeasureTheory.gilPelaezIntegrand_def`,
  `MeasureTheory.gilPelaezIntegrand_zero_right`, `MeasureTheory.gilPelaezIntegrand_zero_measure`,
  `MeasureTheory.gilPelaezIntegrand_eq_charFun_neg`,
  `MeasureTheory.gilPelaezIntegrand_eq_integral_sin_div`.
* `MeasureTheory.gilPelaezTruncated`, `MeasureTheory.gilPelaezTruncated_def`,
  `MeasureTheory.gilPelaezTruncated_same`, `MeasureTheory.gilPelaezTruncated_zero_measure`,
  `MeasureTheory.gilPelaezIntegral`, `MeasureTheory.gilPelaezIntegral_def`,
  `MeasureTheory.gilPelaezIntegral_zero_measure`.
* `MeasureTheory.integral_gilPelaezIntegrand_eq_integral_sineIntegral`,
  `MeasureTheory.tendsto_gilPelaezTruncated_eps_zero`,
  `MeasureTheory.gilPelaezTruncated_zero_eq_integral_sineIntegral_of_integrable_id`.
* `MeasureTheory.tendsto_gilPelaez_sineIntegral_atTop`,
  `MeasureTheory.tendsto_gilPelaezTruncated_zero_atTop`,
  `MeasureTheory.tendsto_gilPelaezTruncated_zero_atTop_of_null`,
  `MeasureTheory.tendsto_gilPelaezTruncated_zero_atTop_of_nullSingletonClass`.
* `MeasureTheory.gilPelaezIntegral_eq_measureReal_Iio_add_half`,
  `MeasureTheory.gilPelaezIntegral_eq_measureReal_Iio_of_null`,
  `MeasureTheory.gilPelaezIntegral_eq_measureReal_Iio_of_nullSingletonClass`.
* `MeasureTheory.gilPelaezTruncated_dirac_self`,
  `MeasureTheory.tendsto_gilPelaezTruncated_dirac_of_lt`,
  `MeasureTheory.tendsto_gilPelaezTruncated_dirac_of_gt`.

## References

* Sadeq Bani Melhem, Hina Tabassum, *User Pairing and Outage Analysis in Multi-Carrier NOMA-THz
  Networks*, arXiv:2201.09357 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### Gil-Pelaez integrand and truncated / improper inversion integrals -/

/-- The **Gil-Pelaez inversion integrand** for a Borel measure `μ` on `ℝ` at spatial point `x` and
frequency `ω`: `-((exp (-(ω * x * I)) * charFun μ ω).im) / ω`. -/
noncomputable def gilPelaezIntegrand (μ : Measure ℝ) (x ω : ℝ) : ℝ :=
  -((Complex.exp (-(ω * x * Complex.I)) * charFun μ ω).im) / ω

/-- Explicit formula for `gilPelaezIntegrand`. -/
theorem gilPelaezIntegrand_def (μ : Measure ℝ) (x ω : ℝ) :
    gilPelaezIntegrand μ x ω =
      -((Complex.exp (-(ω * x * Complex.I)) * charFun μ ω).im) / ω := by
  rfl

/-- At zero frequency, `gilPelaezIntegrand` vanishes by totalized real division. -/
@[simp, grind =]
theorem gilPelaezIntegrand_zero_right (μ : Measure ℝ) (x : ℝ) :
    gilPelaezIntegrand μ x 0 = 0 := by
  rw [gilPelaezIntegrand_def, div_zero]

/-- For the zero measure, `gilPelaezIntegrand` vanishes identically. -/
@[simp, grind =]
theorem gilPelaezIntegrand_zero_measure (x ω : ℝ) :
    gilPelaezIntegrand (0 : Measure ℝ) x ω = 0 := by
  rw [gilPelaezIntegrand_def]
  simp

/-- Equivalent reflected-frequency expression for `gilPelaezIntegrand`:
`((charFun μ (-ω) * exp (I * ω * x)).im) / ω`. -/
theorem gilPelaezIntegrand_eq_charFun_neg (μ : Measure ℝ) (x ω : ℝ) :
    gilPelaezIntegrand μ x ω =
      ((charFun μ (-ω) * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))).im) / ω := by
  rw [gilPelaezIntegrand_def]
  congr 1
  have hconj :
      starRingEnd ℂ (Complex.exp (-(ω * x * Complex.I)) * charFun μ ω) =
        charFun μ (-ω) * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) := by
    rw [map_mul, ← Complex.exp_conj, charFun_neg]
    simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
  rw [← hconj, Complex.conj_im]

/-- Spatial sine-integral integrand representation of `gilPelaezIntegrand` for any finite Borel
measure `μ` on `ℝ`: `gilPelaezIntegrand μ x ω = (∫ u, Real.sin (ω * (x - u)) ∂μ) / ω`. -/
theorem gilPelaezIntegrand_eq_integral_sin_div (μ : Measure ℝ) [IsFiniteMeasure μ] (x ω : ℝ) :
    gilPelaezIntegrand μ x ω = (∫ u, Real.sin (ω * (x - u)) ∂μ) / ω := by
  rw [gilPelaezIntegrand_def]
  congr 1
  rw [charFun_apply_real, ← integral_const_mul]
  have hint :
      Integrable (fun u : ℝ ↦
        Complex.exp (-(ω * x * Complex.I)) * Complex.exp ((ω : ℂ) * (u : ℂ) * Complex.I)) μ := by
    refine Integrable.mono' (g := fun _ : ℝ ↦ (1 : ℝ)) (integrable_const 1)
      (by fun_prop) (ae_of_all _ fun u ↦ ?_)
    rw [norm_mul, ← neg_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
      Complex.norm_exp_ofReal_mul_I, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have him :
      (∫ u : ℝ, Complex.exp (-(ω * x * Complex.I)) *
        Complex.exp ((ω : ℂ) * (u : ℂ) * Complex.I) ∂μ).im =
      ∫ u : ℝ, (Complex.exp (-(ω * x * Complex.I)) *
        Complex.exp ((ω : ℂ) * (u : ℂ) * Complex.I)).im ∂μ :=
    (Complex.imCLM.integral_comp_comm hint).symm
  rw [him, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [← Complex.exp_add]
  have hexp :
      -(ω * x * Complex.I) + (ω : ℂ) * (u : ℂ) * Complex.I =
        ((ω * (u - x) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_ofReal_mul_I_im]
  have harg : ω * (u - x) = -(ω * (x - u)) := by ring
  rw [harg, Real.sin_neg, neg_neg]

/-- The **truncated Gil-Pelaez inversion integral** on the frequency window `[ε, T]`:
`1 / 2 + π⁻¹ * ∫ ω in ε..T, gilPelaezIntegrand μ x ω`. -/
noncomputable def gilPelaezTruncated (μ : Measure ℝ) (x ε T : ℝ) : ℝ :=
  1 / 2 + Real.pi⁻¹ * ∫ ω in ε..T, gilPelaezIntegrand μ x ω

/-- Explicit formula for `gilPelaezTruncated`. -/
theorem gilPelaezTruncated_def (μ : Measure ℝ) (x ε T : ℝ) :
    gilPelaezTruncated μ x ε T =
      1 / 2 + Real.pi⁻¹ * ∫ ω in ε..T, gilPelaezIntegrand μ x ω := by
  rfl

/-- At coinciding frequency endpoints `a = a`, `gilPelaezTruncated` equals `1 / 2`. -/
@[simp, grind =]
theorem gilPelaezTruncated_same (μ : Measure ℝ) (x a : ℝ) :
    gilPelaezTruncated μ x a a = 1 / 2 := by
  rw [gilPelaezTruncated_def]
  simp

/-- For the zero measure, `gilPelaezTruncated` equals `1 / 2`. -/
@[simp, grind =]
theorem gilPelaezTruncated_zero_measure (x ε T : ℝ) :
    gilPelaezTruncated (0 : Measure ℝ) x ε T = 1 / 2 := by
  rw [gilPelaezTruncated_def]
  simp

/-- The **improper Bochner Gil-Pelaez inversion integral** over `(0, ∞)`:
`1 / 2 + π⁻¹ * ∫ ω in Set.Ioi 0, gilPelaezIntegrand μ x ω`. -/
noncomputable def gilPelaezIntegral (μ : Measure ℝ) (x : ℝ) : ℝ :=
  1 / 2 + Real.pi⁻¹ * ∫ ω in Set.Ioi (0 : ℝ), gilPelaezIntegrand μ x ω

/-- Explicit formula for `gilPelaezIntegral`. -/
theorem gilPelaezIntegral_def (μ : Measure ℝ) (x : ℝ) :
    gilPelaezIntegral μ x =
      1 / 2 + Real.pi⁻¹ * ∫ ω in Set.Ioi (0 : ℝ), gilPelaezIntegrand μ x ω := by
  rfl

/-- For the zero measure, `gilPelaezIntegral` equals `1 / 2`. -/
@[simp, grind =]
theorem gilPelaezIntegral_zero_measure (x : ℝ) :
    gilPelaezIntegral (0 : Measure ℝ) x = 1 / 2 := by
  rw [gilPelaezIntegral_def]
  simp

/-! ### Fubini and sine-integral representations -/

private lemma intervalIntegrable_sin_div (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.sin t / t) volume a b := by
  refine (Real.continuous_sinc.intervalIntegrable a b).congr_ae ?_
  have hne : ∀ᵐ t ∂(volume.restrict (Set.uIoc a b)), t ≠ (0 : ℝ) :=
    ae_restrict_of_ae (ae_iff.mpr (by simp))
  filter_upwards [hne] with t ht
  exact Real.sinc_of_ne_zero ht

private lemma integral_sin_mul_div_eq_sub_sineIntegral (a b c : ℝ) :
    ∫ ω in a..b, Real.sin (ω * c) / ω =
      Real.sineIntegral (b * c) - Real.sineIntegral (a * c) := by
  by_cases hc : c = 0
  · subst hc
    simp [Real.sineIntegral_zero]
  · have hrew : (fun ω : ℝ ↦ Real.sin (ω * c) / ω) =
        fun ω : ℝ ↦ c * (Real.sin (c * ω) / (c * ω)) := by
      funext ω
      by_cases hω : ω = 0
      · subst hω
        simp
      · field_simp [hc, hω]
    rw [hrew, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun t : ℝ ↦ Real.sin t / t) hc,
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sin_div (c * a) 0) (intervalIntegrable_sin_div 0 (c * b)),
      intervalIntegral.integral_symm 0 (c * a),
      ← Real.sineIntegral_eq_integral_sin_div (c * b),
      ← Real.sineIntegral_eq_integral_sin_div (c * a)]
    ring_nf

/-- **Fubini sine-integral representation on `[ε, T]`**: for any finite Borel measure `μ` on `ℝ`,
spatial point `x : ℝ`, and `0 < ε ≤ T`, the frequency integral of `gilPelaezIntegrand μ x` over
`[ε, T]` equals `∫ u, (Real.sineIntegral (T * (x - u)) - Real.sineIntegral (ε * (x - u))) ∂μ`. -/
theorem integral_gilPelaezIntegrand_eq_integral_sineIntegral (μ : Measure ℝ) [IsFiniteMeasure μ]
    (x : ℝ) {ε T : ℝ} (hε : 0 < ε) (hεT : ε ≤ T) :
    ∫ ω in ε..T, gilPelaezIntegrand μ x ω =
      ∫ u, (Real.sineIntegral (T * (x - u)) - Real.sineIntegral (ε * (x - u))) ∂μ := by
  have hstep : ∀ ω : ℝ, gilPelaezIntegrand μ x ω = ∫ u, Real.sin (ω * (x - u)) / ω ∂μ := by
    intro ω
    rw [gilPelaezIntegrand_eq_integral_sin_div, integral_div]
  simp_rw [hstep]
  have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc ε T)) := by
    rw [Set.uIoc_of_le hεT]
    infer_instance
  have hint :
      Integrable (Function.uncurry fun ω u : ℝ ↦ Real.sin (ω * (x - u)) / ω)
        ((volume.restrict (Set.uIoc ε T)).prod μ) := by
    have hmeas : Measurable (Function.uncurry fun ω u : ℝ ↦ Real.sin (ω * (x - u)) / ω) :=
      (Real.continuous_sin.measurable.comp
        (measurable_fst.mul (measurable_const.sub measurable_snd))).div measurable_fst
    refine Integrable.mono' (g := fun _ : ℝ × ℝ ↦ (1 : ℝ) / ε) (integrable_const (1 / ε))
      hmeas.aestronglyMeasurable ?_
    have hmem : ∀ᵐ p ∂((volume.restrict (Set.uIoc ε T)).prod μ), p.1 ∈ Set.uIoc ε T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_uIoc)
    filter_upwards [hmem] with p hp
    dsimp only [Function.uncurry]
    rw [Set.uIoc_of_le hεT] at hp
    have hω_pos : 0 < p.1 := hε.trans hp.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hω_pos]
    exact div_le_div₀ zero_le_one (Real.abs_sin_le_one _) hε hp.1.le
  rw [intervalIntegral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  exact integral_sin_mul_div_eq_sub_sineIntegral ε T (x - u)

/-- **Small-frequency limit (`ε → 0⁺`)**: for any probability measure `μ` on `ℝ`, `x : ℝ`, and
`0 < T`, the truncated Gil-Pelaez integral `gilPelaezTruncated μ x ε T` converges as `ε → 0⁺` to
`1 / 2 + π⁻¹ * ∫ u, Real.sineIntegral (T * (x - u)) ∂μ`. -/
theorem tendsto_gilPelaezTruncated_eps_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ)
    {T : ℝ} (hT : 0 < T) :
    Tendsto (fun ε ↦ gilPelaezTruncated μ x ε T) (𝓝[>] 0)
      (𝓝 (1 / 2 + Real.pi⁻¹ * ∫ u, Real.sineIntegral (T * (x - u)) ∂μ)) := by
  have hdom :
      Tendsto (fun ε : ℝ ↦
        ∫ u, (Real.sineIntegral (T * (x - u)) - Real.sineIntegral (ε * (x - u))) ∂μ)
        (𝓝[>] 0) (𝓝 (∫ u, Real.sineIntegral (T * (x - u)) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ ↦ 2 * (Real.pi / 2 + 2))
      (Eventually.of_forall fun ε ↦ by
        exact ((Real.continuous_sineIntegral.comp (by fun_prop)).sub
          (Real.continuous_sineIntegral.comp (by fun_prop))).aestronglyMeasurable)
      (Eventually.of_forall fun ε ↦ ae_of_all _ fun u ↦ ?_)
      (integrable_const _)
      (ae_of_all _ fun u ↦ ?_)
    · rw [Real.norm_eq_abs]
      calc
        |Real.sineIntegral (T * (x - u)) - Real.sineIntegral (ε * (x - u))|
            ≤ |Real.sineIntegral (T * (x - u))| + |Real.sineIntegral (ε * (x - u))| :=
          abs_sub _ _
        _ ≤ (Real.pi / 2 + 2) + (Real.pi / 2 + 2) :=
          add_le_add (Real.abs_sineIntegral_le _) (Real.abs_sineIntegral_le _)
        _ = 2 * (Real.pi / 2 + 2) := by ring
    · have h0 : Tendsto (fun ε : ℝ ↦ Real.sineIntegral (ε * (x - u))) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun ε : ℝ ↦ Real.sineIntegral (ε * (x - u))) :=
          Real.continuous_sineIntegral.comp (by fun_prop)
        have hlim := hc.tendsto (0 : ℝ)
        rw [zero_mul, Real.sineIntegral_zero] at hlim
        exact hlim.mono_left nhdsWithin_le_nhds
      simpa using tendsto_const_nhds.sub h0
  have hlin := (hdom.const_mul Real.pi⁻¹).const_add (1 / 2 : ℝ)
  refine hlin.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hT] with ε hε
  rw [gilPelaezTruncated_def,
    integral_gilPelaezIntegrand_eq_integral_sineIntegral μ x hε.1 hε.2.le]

/-- **Direct `ε = 0` Fubini sine-integral representation under finite first moment**: for any
probability measure `μ` on `ℝ` with `Integrable id μ`, `x : ℝ`, and `0 < T`,
`gilPelaezTruncated μ x 0 T = 1 / 2 + π⁻¹ * ∫ u, Real.sineIntegral (T * (x - u)) ∂μ`. -/
theorem gilPelaezTruncated_zero_eq_integral_sineIntegral_of_integrable_id (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) (x : ℝ) {T : ℝ} (hT : 0 < T) :
    gilPelaezTruncated μ x 0 T =
      1 / 2 + Real.pi⁻¹ * ∫ u, Real.sineIntegral (T * (x - u)) ∂μ := by
  rw [gilPelaezTruncated_def]
  congr 2
  have hstep : ∀ ω : ℝ, gilPelaezIntegrand μ x ω = ∫ u, Real.sin (ω * (x - u)) / ω ∂μ := by
    intro ω
    rw [gilPelaezIntegrand_eq_integral_sin_div, integral_div]
  simp_rw [hstep]
  have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc 0 T)) := by
    rw [Set.uIoc_of_le hT.le]
    infer_instance
  have hbound_int :
      Integrable (fun p : ℝ × ℝ ↦ |x - p.2|) ((volume.restrict (Set.uIoc 0 T)).prod μ) := by
    have hu : Integrable (fun u : ℝ ↦ |x - u|) μ := by
      simpa [Real.norm_eq_abs] using ((integrable_const x).sub hμ).norm
    have hprod := (integrable_const (1 : ℝ) (μ := volume.restrict (Set.uIoc 0 T))).mul_prod hu
    simpa [one_mul] using hprod
  have hint :
      Integrable (Function.uncurry fun ω u : ℝ ↦ Real.sin (ω * (x - u)) / ω)
        ((volume.restrict (Set.uIoc 0 T)).prod μ) := by
    have hmeas : Measurable (Function.uncurry fun ω u : ℝ ↦ Real.sin (ω * (x - u)) / ω) :=
      (Real.continuous_sin.measurable.comp
        (measurable_fst.mul (measurable_const.sub measurable_snd))).div measurable_fst
    refine Integrable.mono' hbound_int hmeas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs]
    by_cases hω : p.1 = 0
    · simp [hω]
    · rw [abs_div]
      calc
        |Real.sin (p.1 * (x - p.2))| / |p.1|
            ≤ |p.1 * (x - p.2)| / |p.1| :=
          div_le_div_of_nonneg_right Real.abs_sin_le_abs (abs_nonneg _)
        _ = |x - p.2| := by
          rw [abs_mul, mul_div_cancel_left₀ _ (abs_ne_zero.mpr hω)]
  rw [intervalIntegral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [integral_sin_mul_div_eq_sub_sineIntegral 0 T (x - u), zero_mul, Real.sineIntegral_zero,
    sub_zero]

/-! ### Gil-Pelaez inversion theorem (`T → ∞`) -/

private lemma measureReal_Iio_add_singleton_add_Ioi (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (x : ℝ) :
    μ.real (Set.Iio x) + μ.real {x} + μ.real (Set.Ioi x) = 1 := by
  have hd1 : Disjoint (Set.Iio x) {x} := by
    rw [Set.disjoint_singleton_right]
    exact lt_irrefl x
  have hu1 : Set.Iio x ∪ {x} = Set.Iic x := Set.Iio_union_right
  have hd2 : Disjoint (Set.Iic x) (Set.Ioi x) := Set.Iic_disjoint_Ioi le_rfl
  have hu2 : Set.Iic x ∪ Set.Ioi x = Set.univ := Set.Iic_union_Ioi
  rw [← measureReal_union hd1 (measurableSet_singleton x), hu1,
    ← measureReal_union hd2 measurableSet_Ioi, hu2, probReal_univ]

private lemma tendsto_sineIntegral_mul_sub_atTop (x u : ℝ) :
    Tendsto (fun T : ℝ ↦ Real.sineIntegral (T * (x - u))) atTop
      (𝓝 ((Real.pi / 2) * (Set.Iio x).indicator (1 : ℝ → ℝ) u -
        (Real.pi / 2) * (Set.Ioi x).indicator (1 : ℝ → ℝ) u)) := by
  rcases lt_trichotomy u x with hux | rfl | hxu
  · have hmem : u ∈ Set.Iio x := hux
    have hnot : u ∉ Set.Ioi x := fun h ↦ (lt_irrefl u) (hux.trans h)
    rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot, Pi.one_apply, mul_one, mul_zero,
      sub_zero]
    exact Real.tendsto_sineIntegral_atTop.comp
      (tendsto_id.atTop_mul_const (sub_pos.mpr hux))
  · have hnot1 : u ∉ Set.Iio u := lt_irrefl u
    have hnot2 : u ∉ Set.Ioi u := lt_irrefl u
    rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2, mul_zero, sub_self]
    simp only [sub_self, mul_zero, Real.sineIntegral_zero]
    exact tendsto_const_nhds
  · have hnot : u ∉ Set.Iio x := fun h ↦ (lt_irrefl u) (h.trans hxu)
    have hmem : u ∈ Set.Ioi x := hxu
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem, Pi.one_apply, mul_zero, mul_one,
      zero_sub]
    exact Real.tendsto_sineIntegral_atBot.comp
      (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr hxu))

/-- **Gil-Pelaez inversion theorem (sine-integral form)**: for any probability measure `μ` on `ℝ`
and any `x : ℝ`, `1 / 2 + π⁻¹ * ∫ u, Real.sineIntegral (T * (x - u)) ∂μ` converges as `T → ∞` to
`μ.real (Set.Iio x) + 2⁻¹ * μ.real {x}`. -/
theorem tendsto_gilPelaez_sineIntegral_atTop (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    Tendsto (fun T ↦ 1 / 2 + Real.pi⁻¹ * ∫ u, Real.sineIntegral (T * (x - u)) ∂μ) atTop
      (𝓝 (μ.real (Set.Iio x) + 2⁻¹ * μ.real {x})) := by
  let g : ℝ → ℝ := fun u ↦
    (Real.pi / 2) * (Set.Iio x).indicator (1 : ℝ → ℝ) u -
      (Real.pi / 2) * (Set.Ioi x).indicator (1 : ℝ → ℝ) u
  have hg_int : ∫ u : ℝ, g u ∂μ =
      (Real.pi / 2) * μ.real (Set.Iio x) - (Real.pi / 2) * μ.real (Set.Ioi x) := by
    have hi1 : Integrable (fun u : ℝ ↦ (Real.pi / 2) * (Set.Iio x).indicator (1 : ℝ → ℝ) u) μ :=
      ((integrable_const (1 : ℝ)).indicator measurableSet_Iio).const_mul (Real.pi / 2)
    have hi2 : Integrable (fun u : ℝ ↦ (Real.pi / 2) * (Set.Ioi x).indicator (1 : ℝ → ℝ) u) μ :=
      ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi).const_mul (Real.pi / 2)
    dsimp only [g]
    rw [integral_sub hi1 hi2, integral_const_mul, integral_const_mul,
      integral_indicator_one measurableSet_Iio, integral_indicator_one measurableSet_Ioi]
  have hdom : Tendsto (fun T : ℝ ↦ ∫ u, Real.sineIntegral (T * (x - u)) ∂μ) atTop
      (𝓝 (∫ u : ℝ, g u ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ Real.pi / 2 + 2)
      (Eventually.of_forall fun T ↦
        (Real.continuous_sineIntegral.comp (by fun_prop)).aestronglyMeasurable)
      (Eventually.of_forall fun T ↦ ae_of_all _ fun u ↦ ?_)
      (integrable_const _)
      (ae_of_all _ fun u ↦ tendsto_sineIntegral_mul_sub_atTop x u)
    rw [Real.norm_eq_abs]
    exact Real.abs_sineIntegral_le _
  rw [hg_int] at hdom
  have hlin := (hdom.const_mul Real.pi⁻¹).const_add (1 / 2 : ℝ)
  have hval :
      1 / 2 + Real.pi⁻¹ *
        ((Real.pi / 2) * μ.real (Set.Iio x) - (Real.pi / 2) * μ.real (Set.Ioi x)) =
      μ.real (Set.Iio x) + 2⁻¹ * μ.real {x} := by
    have hsum := measureReal_Iio_add_singleton_add_Ioi μ x
    field_simp [Real.pi_ne_zero]
    linarith
  rwa [hval] at hlin

/-- **Gil-Pelaez inversion theorem (`ε = 0` truncated form under finite first moment)**: for any
probability measure `μ` on `ℝ` with `Integrable id μ` and any `x : ℝ`,
`gilPelaezTruncated μ x 0 T` converges as `T → ∞` to `μ.real (Set.Iio x) + 2⁻¹ * μ.real {x}`. -/
theorem tendsto_gilPelaezTruncated_zero_atTop (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (x : ℝ) :
    Tendsto (fun T ↦ gilPelaezTruncated μ x 0 T) atTop
      (𝓝 (μ.real (Set.Iio x) + 2⁻¹ * μ.real {x})) := by
  refine (tendsto_gilPelaez_sineIntegral_atTop μ x).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact (gilPelaezTruncated_zero_eq_integral_sineIntegral_of_integrable_id μ hμ x hT).symm

/-- Continuity-point specialization of `tendsto_gilPelaezTruncated_zero_atTop`: when `μ {x} = 0`,
`gilPelaezTruncated μ x 0 T` converges as `T → ∞` to `μ.real (Set.Iio x)`. -/
theorem tendsto_gilPelaezTruncated_zero_atTop_of_null (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {x : ℝ} (hx : μ {x} = 0) :
    Tendsto (fun T ↦ gilPelaezTruncated μ x 0 T) atTop (𝓝 (μ.real (Set.Iio x))) := by
  simpa [Measure.real, hx] using tendsto_gilPelaezTruncated_zero_atTop μ hμ x

/-- Atomless specialization of `tendsto_gilPelaezTruncated_zero_atTop`: under
`[NullSingletonClass μ]`, `gilPelaezTruncated μ x 0 T` converges as `T → ∞` to
`μ.real (Set.Iio x)` for every `x : ℝ`. -/
theorem tendsto_gilPelaezTruncated_zero_atTop_of_nullSingletonClass (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hμ : Integrable id μ) (x : ℝ) :
    Tendsto (fun T ↦ gilPelaezTruncated μ x 0 T) atTop (𝓝 (μ.real (Set.Iio x))) :=
  tendsto_gilPelaezTruncated_zero_atTop_of_null μ hμ (measure_singleton x)

/-! ### Improper-to-Bochner upgrade without moment assumptions -/

/-- **Gil-Pelaez Bochner inversion theorem (no moment assumption)**: if `μ` is a probability
measure on `ℝ` and `gilPelaezIntegrand μ x` is Bochner integrable on `Set.Ioi 0`, then
`gilPelaezIntegral μ x = μ.real (Set.Iio x) + 2⁻¹ * μ.real {x}`. -/
theorem gilPelaezIntegral_eq_measureReal_Iio_add_half (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (x : ℝ) (hInt : IntegrableOn (gilPelaezIntegrand μ x) (Set.Ioi 0) volume) :
    gilPelaezIntegral μ x = μ.real (Set.Iio x) + 2⁻¹ * μ.real {x} := by
  have htrunc : ∀ T : ℝ, 0 < T →
      gilPelaezTruncated μ x 0 T =
        1 / 2 + Real.pi⁻¹ * ∫ u, Real.sineIntegral (T * (x - u)) ∂μ := by
    intro T hT
    have hInt_Ioc : IntegrableOn (gilPelaezIntegrand μ x) (Set.Ioc 0 T) volume :=
      hInt.mono_set Set.Ioc_subset_Ioi_self
    have hInt_uIcc : IntegrableOn (gilPelaezIntegrand μ x) (Set.uIcc 0 T) volume := by
      rw [Set.uIcc_of_le hT.le]
      exact hInt_Ioc.congr_set_ae Ioc_ae_eq_Icc.symm
    have hII : IntervalIntegrable (gilPelaezIntegrand μ x) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hInt_Ioc
    have hcont : ContinuousOn (fun ε : ℝ ↦ ∫ ω in (0 : ℝ)..ε, gilPelaezIntegrand μ x ω)
        (Set.Icc 0 T) := by
      simpa [Set.uIcc_of_le hT.le] using intervalIntegral.continuousOn_primitive_interval hInt_uIcc
    have hzero_lim : Tendsto (fun ε : ℝ ↦ ∫ ω in (0 : ℝ)..ε, gilPelaezIntegrand μ x ω)
        (𝓝[>] 0) (𝓝 0) := by
      have hc0 := hcont.continuousWithinAt (Set.left_mem_Icc.mpr hT.le)
      rw [ContinuousWithinAt, intervalIntegral.integral_same] at hc0
      refine hc0.mono_left ?_
      rw [nhdsWithin_le_iff]
      exact Filter.mem_of_superset (Ioo_mem_nhdsGT hT) fun ε hε ↦ ⟨hε.1.le, hε.2.le⟩
    have heps_lim : Tendsto (fun ε : ℝ ↦ gilPelaezTruncated μ x ε T)
        (𝓝[>] 0) (𝓝 (gilPelaezTruncated μ x 0 T)) := by
      have hsub := (tendsto_const_nhds (x := ∫ ω in (0 : ℝ)..T, gilPelaezIntegrand μ x ω)).sub
        hzero_lim
      rw [sub_zero] at hsub
      have hlin := (hsub.const_mul Real.pi⁻¹).const_add (1 / 2 : ℝ)
      refine hlin.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hT] with ε hε
      rw [gilPelaezTruncated_def]
      have h1 : IntervalIntegrable (gilPelaezIntegrand μ x) volume 0 ε :=
        hII.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hε.1.le hε.2.le))
      have h2 : IntervalIntegrable (gilPelaezIntegrand μ x) volume ε T :=
        hII.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hε.1.le hε.2.le))
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      have hdiff :
          (∫ ω in (0 : ℝ)..T, gilPelaezIntegrand μ x ω) -
            (∫ ω in (0 : ℝ)..ε, gilPelaezIntegrand μ x ω) =
          ∫ ω in ε..T, gilPelaezIntegrand μ x ω := by
        linarith
      rw [hdiff]
    exact tendsto_nhds_unique heps_lim (tendsto_gilPelaezTruncated_eps_zero μ x hT)
  have hlim_bochner :
      Tendsto (fun T : ℝ ↦ gilPelaezTruncated μ x 0 T) atTop (𝓝 (gilPelaezIntegral μ x)) := by
    have hIoi := intervalIntegral_tendsto_integral_Ioi 0 hInt tendsto_id
    simpa [gilPelaezTruncated_def, gilPelaezIntegral_def] using
      (hIoi.const_mul Real.pi⁻¹).const_add (1 / 2 : ℝ)
  have hlim_cdf :
      Tendsto (fun T : ℝ ↦ gilPelaezTruncated μ x 0 T) atTop
        (𝓝 (μ.real (Set.Iio x) + 2⁻¹ * μ.real {x})) := by
    refine (tendsto_gilPelaez_sineIntegral_atTop μ x).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact (htrunc T hT).symm
  exact tendsto_nhds_unique hlim_bochner hlim_cdf

/-- Continuity-point specialization of `gilPelaezIntegral_eq_measureReal_Iio_add_half`: when
`μ {x} = 0`, `gilPelaezIntegral μ x = μ.real (Set.Iio x)`. -/
theorem gilPelaezIntegral_eq_measureReal_Iio_of_null (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {x : ℝ} (hx : μ {x} = 0)
    (hInt : IntegrableOn (gilPelaezIntegrand μ x) (Set.Ioi 0) volume) :
    gilPelaezIntegral μ x = μ.real (Set.Iio x) := by
  simpa [Measure.real, hx] using gilPelaezIntegral_eq_measureReal_Iio_add_half μ x hInt

/-- Atomless specialization of `gilPelaezIntegral_eq_measureReal_Iio_add_half`: under
`[NullSingletonClass μ]`, `gilPelaezIntegral μ x = μ.real (Set.Iio x)` for every `x : ℝ`. -/
theorem gilPelaezIntegral_eq_measureReal_Iio_of_nullSingletonClass (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (x : ℝ)
    (hInt : IntegrableOn (gilPelaezIntegrand μ x) (Set.Ioi 0) volume) :
    gilPelaezIntegral μ x = μ.real (Set.Iio x) :=
  gilPelaezIntegral_eq_measureReal_Iio_of_null μ (measure_singleton x) hInt

/-! ### Dirac atom sharpness witnesses -/

/-- Sharpness witness at an atom: for `μ = Measure.dirac x` and any `ε, T : ℝ`,
`gilPelaezTruncated (Measure.dirac x) x ε T = 1 / 2`. -/
theorem gilPelaezTruncated_dirac_self (x ε T : ℝ) :
    gilPelaezTruncated (Measure.dirac x) x ε T = 1 / 2 := by
  rw [gilPelaezTruncated_def]
  have hzero : ∀ ω : ℝ, gilPelaezIntegrand (Measure.dirac x) x ω = 0 := by
    intro ω
    rw [gilPelaezIntegrand_eq_integral_sin_div, integral_dirac, sub_self, mul_zero,
      Real.sin_zero, zero_div]
  simp [hzero]

/-- Base-case witness strictly to the right of a Dirac atom: for `a < x`,
`gilPelaezTruncated (Measure.dirac a) x 0 T → 1` as `T → ∞`. -/
theorem tendsto_gilPelaezTruncated_dirac_of_lt {a x : ℝ} (h : a < x) :
    Tendsto (fun T ↦ gilPelaezTruncated (Measure.dirac a) x 0 T) atTop (𝓝 1) := by
  have hlim := tendsto_gilPelaezTruncated_zero_atTop (Measure.dirac a)
    (integrable_dirac (by simp)) x
  have hIio : (Measure.dirac a).real (Set.Iio x) = 1 := by
    rw [Measure.real, Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_of_mem h]
    simp
  have hsing : (Measure.dirac a).real {x} = 0 := by
    rw [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton x),
      Set.indicator_of_notMem (by simp [h.ne])]
    simp
  simpa [hIio, hsing] using hlim

/-- Base-case witness strictly to the left of a Dirac atom: for `x < a`,
`gilPelaezTruncated (Measure.dirac a) x 0 T → 0` as `T → ∞`. -/
theorem tendsto_gilPelaezTruncated_dirac_of_gt {a x : ℝ} (h : x < a) :
    Tendsto (fun T ↦ gilPelaezTruncated (Measure.dirac a) x 0 T) atTop (𝓝 0) := by
  have hlim := tendsto_gilPelaezTruncated_zero_atTop (Measure.dirac a)
    (integrable_dirac (by simp)) x
  have hIio : (Measure.dirac a).real (Set.Iio x) = 0 := by
    rw [Measure.real, Measure.dirac_apply' _ measurableSet_Iio,
      Set.indicator_of_notMem (not_lt.mpr h.le)]
    simp
  have hsing : (Measure.dirac a).real {x} = 0 := by
    rw [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton x),
      Set.indicator_of_notMem (by simp [h.ne'])]
    simp
  simpa [hIio, hsing] using hlim

end MeasureTheory
