module

public import Mathlib.MeasureTheory.Measure.IntegralCharFun
public import TauCeti.Analysis.Bochner.CharFun.Inversion

import Mathlib.MeasureTheory.Function.SpecialFunctions.Sinc
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral

/-!
# Paul Lévy's General Fourier–Stieltjes Inversion Theorem

Whereas modulated Cesàro frequency averaging recovers singleton masses, integrating a characteristic
function against the Fourier transform of an interval `[a, b]` recovers cumulative interval masses,
assigning weight `1 / 2` to any atoms sitting at the endpoints `a` and `b`.

This module develops:

1. **Lévy frequency multiplier and truncated inversion integral**:
   `MeasureTheory.levyFreqMultiplier` (`ψ_{a, b}(t) = ∫ u in a..b, exp (-(t * u * I))`) and
   `MeasureTheory.levyInversionIntegral`
   (`(2 * π)⁻¹ * ∫ t in -T..T, levyFreqMultiplier a b t * charFun μ t`).
2. **Closed form, uniform Dirichlet window bound, Fubini identity, and five-regime limit**:
   continuity, closed form `(exp (-(t * a * I)) - exp (-(t * b * I))) / (I * t)` for `t ≠ 0`,
   uniform bound `‖levyFreqMultiplier a b t‖ ≤ |b - a|`, uniform sinc-window bound
   `|∫ v in A..B, Real.sinc v| ≤ 8` together with the improper Dirichlet limits at `±∞`, exact
   spatial sinc-window representation of `levyInversionIntegral` for `0 < T`, and the five-regime
   pointwise limit of the normalized Dirichlet window kernel `MeasureTheory.levySincWindow`.
3. **Paul Lévy's Fourier–Stieltjes inversion theorem**: for any finite Borel measure `μ` on `ℝ` and
   `a < b`, `levyInversionIntegral μ a b T` converges as `T → ∞` to
   `μ.real (Set.Ioo a b) + 2⁻¹ * μ.real {a} + 2⁻¹ * μ.real {b}`, equivalently
   `2⁻¹ * (μ.real (Set.Ioc a b) + μ.real (Set.Ico a b))`.
4. **Continuity-point inversion, atomless measures, and `L¹` characteristic functions**: collapse of
   the endpoint weights when `μ {a} = 0` and `μ {b} = 0` (in particular under `NullSingletonClass`),
   and global improper-to-Bochner upgrade plus `Measure.charFunDensity` interval-integral recovery
   when `Integrable (charFun μ)`.
5. **Endpoint jump sharpness witness**: for `a < b` and `μ = Measure.dirac a`,
   `levyInversionIntegral (Measure.dirac a) a b T → 2⁻¹`, strictly separating the limit from both
   `(Measure.dirac a).real (Set.Ioc a b) = 0` and `(Measure.dirac a).real (Set.Icc a b) = 1`.

## Main declarations

* `MeasureTheory.levyFreqMultiplier`, `MeasureTheory.levyFreqMultiplier_def`,
  `MeasureTheory.levyFreqMultiplier_same`, `MeasureTheory.levyFreqMultiplier_symm`,
  `MeasureTheory.levyFreqMultiplier_zero_right`, `MeasureTheory.continuous_levyFreqMultiplier`,
  `MeasureTheory.levyFreqMultiplier_of_ne_zero`, `MeasureTheory.norm_levyFreqMultiplier_le`,
  `MeasureTheory.norm_levyFreqMultiplier_le_of_le`.
* `MeasureTheory.levyInversionIntegral`, `MeasureTheory.levyInversionIntegral_def`,
  `MeasureTheory.levyInversionIntegral_zero_cutoff`, `MeasureTheory.levyInversionIntegral_same`,
  `MeasureTheory.levyInversionIntegral_zero_measure`,
  `MeasureTheory.levyInversionIntegral_neg_cutoff`, `MeasureTheory.levyInversionIntegral_symm`.
* `MeasureTheory.tendsto_integral_sinc_atBot`,
  `MeasureTheory.tendsto_integral_sinc_neg_self_atTop`,
  `MeasureTheory.abs_integral_sinc_zero_le_four`, `MeasureTheory.abs_integral_sinc_le`,
  `MeasureTheory.exists_pos_abs_integral_sinc_le`.
* `MeasureTheory.levySincWindow`, `MeasureTheory.levySincWindow_def`,
  `MeasureTheory.abs_levySincWindow_le`,
  `MeasureTheory.levyInversionIntegral_eq_integral_sinc_window`,
  `MeasureTheory.levyInversionIntegral_re`, `MeasureTheory.levyInversionIntegral_im`,
  `MeasureTheory.tendsto_levySincWindow_of_lt_left`,
  `MeasureTheory.tendsto_levySincWindow_left_endpoint`,
  `MeasureTheory.tendsto_levySincWindow_of_mem_Ioo`,
  `MeasureTheory.tendsto_levySincWindow_right_endpoint`,
  `MeasureTheory.tendsto_levySincWindow_of_gt_right`,
  `MeasureTheory.tendsto_levySincWindow_atTop`.
* `MeasureTheory.tendsto_levyInversionIntegral_atTop`,
  `MeasureTheory.tendsto_levyInversionIntegral_re_atTop`,
  `MeasureTheory.measureReal_Ioo_add_half_endpoints`,
  `MeasureTheory.tendsto_levyInversionIntegral_half_Ioc_add_Ico`.
* `MeasureTheory.measureReal_Ioo_eq_Ioc_of_null_endpoints`,
  `MeasureTheory.measureReal_Ioc_eq_Icc_of_null_endpoints`,
  `MeasureTheory.tendsto_levyInversionIntegral_of_null_endpoints`,
  `MeasureTheory.tendsto_levyInversionIntegral_of_nullSingletonClass`,
  `MeasureTheory.nullSingletonClass_of_integrable_charFun`,
  `MeasureTheory.integrable_levyFreqMultiplier_mul_charFun`,
  `MeasureTheory.measureReal_Ioc_eq_integral_levyFreqMultiplier_mul_charFun`,
  `MeasureTheory.measureReal_Ioc_eq_re_integral_levyFreqMultiplier_mul_charFun`,
  `MeasureTheory.measureReal_Ioc_eq_intervalIntegral_charFunDensity`.
* `MeasureTheory.tendsto_levyInversionIntegral_dirac_left`,
  `MeasureTheory.dirac_left_measureReal_Ioc_eq_zero`,
  `MeasureTheory.dirac_left_measureReal_Icc_eq_one`,
  `MeasureTheory.exists_probabilityMeasure_levyInversionIntegral_tendsto_half`.

## References

* Jonas Berx, *Hierarchical deposition and scale-free networks: a visibility algorithm
  approach*, arXiv:2202.05125 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### Lévy frequency multiplier and truncated inversion integral -/

/-- The **Lévy interval frequency multiplier** `ψ_{a, b}(t) = ∫ u in a..b, exp (-(t * u * I))`
associated with endpoints `a, b : ℝ` at frequency `t : ℝ`. -/
noncomputable def levyFreqMultiplier (a b t : ℝ) : ℂ :=
  ∫ u in a..b, Complex.exp (-(t * u * Complex.I))

/-- Explicit oriented interval-integral formula for `levyFreqMultiplier`. -/
theorem levyFreqMultiplier_def (a b t : ℝ) :
    levyFreqMultiplier a b t = ∫ u in a..b, Complex.exp (-(t * u * Complex.I)) := by
  rfl

/-- At coinciding endpoints `a = b`, `levyFreqMultiplier` vanishes identically. -/
@[simp, grind =]
theorem levyFreqMultiplier_same (a t : ℝ) :
    levyFreqMultiplier a a t = 0 := by
  simp [levyFreqMultiplier_def]

/-- Swapping the endpoints `a` and `b` negates `levyFreqMultiplier`. -/
theorem levyFreqMultiplier_symm (a b t : ℝ) :
    levyFreqMultiplier b a t = -levyFreqMultiplier a b t := by
  rw [levyFreqMultiplier_def, levyFreqMultiplier_def, intervalIntegral.integral_symm]

/-- At frequency `t = 0`, `levyFreqMultiplier a b 0` equals `(b - a : ℂ)`. -/
@[simp, grind =]
theorem levyFreqMultiplier_zero_right (a b : ℝ) :
    levyFreqMultiplier a b 0 = ((b - a : ℝ) : ℂ) := by
  simp [levyFreqMultiplier_def]

/-- The **truncated Lévy Fourier–Stieltjes inversion integral**
`(2 * π)⁻¹ * ∫ t in -T..T, levyFreqMultiplier a b t * charFun μ t` of a Borel measure `μ` on `ℝ`
over `[a, b]` with frequency cutoff `T`. -/
noncomputable def levyInversionIntegral (μ : Measure ℝ) (a b T : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in -T..T, levyFreqMultiplier a b t * charFun μ t

/-- Explicit integral formula for `levyInversionIntegral`. -/
theorem levyInversionIntegral_def (μ : Measure ℝ) (a b T : ℝ) :
    levyInversionIntegral μ a b T =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in -T..T, levyFreqMultiplier a b t * charFun μ t := by
  rfl

/-- At cutoff `T = 0`, `levyInversionIntegral` vanishes. -/
@[simp, grind =]
theorem levyInversionIntegral_zero_cutoff (μ : Measure ℝ) (a b : ℝ) :
    levyInversionIntegral μ a b 0 = 0 := by
  simp [levyInversionIntegral_def]

/-- At coinciding spatial endpoints `a = b`, `levyInversionIntegral` vanishes. -/
@[simp, grind =]
theorem levyInversionIntegral_same (μ : Measure ℝ) (a T : ℝ) :
    levyInversionIntegral μ a a T = 0 := by
  simp [levyInversionIntegral_def]

/-- For the zero measure, `levyInversionIntegral` vanishes identically. -/
@[simp, grind =]
theorem levyInversionIntegral_zero_measure (a b T : ℝ) :
    levyInversionIntegral (0 : Measure ℝ) a b T = 0 := by
  simp [levyInversionIntegral_def]

/-- Negating the frequency cutoff `T` negates `levyInversionIntegral`. -/
theorem levyInversionIntegral_neg_cutoff (μ : Measure ℝ) (a b T : ℝ) :
    levyInversionIntegral μ a b (-T) = -levyInversionIntegral μ a b T := by
  rw [levyInversionIntegral_def, levyInversionIntegral_def, neg_neg, intervalIntegral.integral_symm,
    mul_neg]

/-- Swapping the spatial endpoints `a` and `b` negates `levyInversionIntegral`. -/
theorem levyInversionIntegral_symm (μ : Measure ℝ) (a b T : ℝ) :
    levyInversionIntegral μ b a T = -levyInversionIntegral μ a b T := by
  rw [levyInversionIntegral_def, levyInversionIntegral_def]
  have hneg : (fun t : ℝ ↦ levyFreqMultiplier b a t * charFun μ t) =
      fun t : ℝ ↦ -(levyFreqMultiplier a b t * charFun μ t) :=
    funext fun t ↦ by
      have hs := levyFreqMultiplier_symm a b t
      rw [hs, neg_mul]
  rw [hneg, intervalIntegral.integral_neg, mul_neg]

/-! ### Closed form, uniform Dirichlet window bound, Fubini identity, and five-regime limit -/

/-- `levyFreqMultiplier a b` is continuous on `ℝ` for any `a, b : ℝ`. -/
@[fun_prop]
theorem continuous_levyFreqMultiplier (a b : ℝ) : Continuous (levyFreqMultiplier a b) := by
  have hcont : Continuous
      (Function.uncurry fun t u : ℝ ↦ Complex.exp (-(t * u * Complex.I))) := by
    fun_prop
  have heq : levyFreqMultiplier a b =
      fun t : ℝ ↦ ∫ u in a..b, Complex.exp (-(t * u * Complex.I)) :=
    funext (levyFreqMultiplier_def a b)
  rw [heq]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont a b

/-- Closed-form evaluation of `levyFreqMultiplier a b t` for nonzero frequency `t ≠ 0`. -/
theorem levyFreqMultiplier_of_ne_zero (a b : ℝ) {t : ℝ} (ht : t ≠ 0) :
    levyFreqMultiplier a b t =
      (Complex.exp (-(t * a * Complex.I)) - Complex.exp (-(t * b * Complex.I))) /
        (Complex.I * t) := by
  rw [levyFreqMultiplier_def]
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hIt : Complex.I * (t : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero htc
  let F : ℝ → ℂ := fun u ↦ (Complex.I / (t : ℂ)) * Complex.exp (-(t * u * Complex.I))
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt F (Complex.exp (-(t * u * Complex.I))) u := by
    intro u _
    have hlin : HasDerivAt (fun x : ℝ ↦ -((t : ℂ) * (x : ℂ) * Complex.I))
        (-((t : ℂ) * Complex.I)) u := by
      have hx : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
      have hm := ((hx.const_mul (t : ℂ)).mul_const Complex.I).neg
      exact hm.congr_deriv (by ring)
    have hexp := (hlin.cexp).const_mul (Complex.I / (t : ℂ))
    refine hexp.congr_deriv ?_
    have hcoeff : Complex.I / (t : ℂ) * -((t : ℂ) * Complex.I) = 1 := by
      field_simp [htc]
      simp [Complex.I_sq]
    calc Complex.I / (t : ℂ) * (Complex.exp (-((t : ℂ) * (u : ℂ) * Complex.I)) *
          -((t : ℂ) * Complex.I))
      _ = (Complex.I / (t : ℂ) * -((t : ℂ) * Complex.I)) *
            Complex.exp (-((t : ℂ) * (u : ℂ) * Complex.I)) := by ring
      _ = Complex.exp (-((t : ℂ) * (u : ℂ) * Complex.I)) := by rw [hcoeff, one_mul]
  have hint : IntervalIntegrable (fun u : ℝ ↦ Complex.exp (-(t * u * Complex.I))) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  have hdiv : Complex.I / (t : ℂ) = -(Complex.I * (t : ℂ))⁻¹ := by
    field_simp [htc, hIt]
    simp [Complex.I_sq]
  rw [hdiv]
  ring

/-- Uniform modulus bound `‖levyFreqMultiplier a b t‖ ≤ |b - a|` for all `a, b, t : ℝ`. -/
theorem norm_levyFreqMultiplier_le (a b t : ℝ) :
    ‖levyFreqMultiplier a b t‖ ≤ |b - a| := by
  have hle : ∀ {p q : ℝ}, p ≤ q → ‖levyFreqMultiplier p q t‖ ≤ q - p := by
    intro p q hpq
    rw [levyFreqMultiplier_def]
    have hnorm : ‖∫ u in p..q, Complex.exp (-(t * u * Complex.I))‖ ≤ ∫ u in p..q, (1 : ℝ) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hpq
        (Eventually.of_forall fun u _ ↦ ?_) intervalIntegrable_const
      rw [← neg_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
    simpa using hnorm
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hle hab
  · rw [← abs_neg (b - a), neg_sub, abs_of_nonneg (sub_nonneg.mpr hba),
      levyFreqMultiplier_symm b a t, norm_neg]
    exact hle hba

/-- Modulus bound `‖levyFreqMultiplier a b t‖ ≤ b - a` when `a ≤ b`. -/
theorem norm_levyFreqMultiplier_le_of_le {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    ‖levyFreqMultiplier a b t‖ ≤ b - a := by
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using norm_levyFreqMultiplier_le a b t

private lemma integral_sinc_zero_neg (R : ℝ) :
    ∫ v in (0 : ℝ)..(-R), Real.sinc v = -∫ v in (0 : ℝ)..R, Real.sinc v := by
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R) Real.sinc
  simp only [neg_zero, Real.sinc_neg] at h
  rw [intervalIntegral.integral_symm 0 (-R)] at h
  linarith

/-- Improper Dirichlet integral at `-∞`: `∫ v in 0..R, Real.sinc v → -(π / 2)` as `R → -∞`. -/
theorem tendsto_integral_sinc_atBot :
    Tendsto (fun R : ℝ ↦ ∫ v in (0 : ℝ)..R, Real.sinc v) atBot (𝓝 (-(Real.pi / 2))) := by
  have h := (TauCeti.Contour.tendsto_integral_sinc_atTop.comp tendsto_neg_atBot_atTop).neg
  refine h.congr fun R ↦ ?_
  dsimp only [Function.comp_def]
  rw [← integral_sinc_zero_neg (-R), neg_neg]

/-- Symmetric improper Dirichlet integral: `∫ v in -R..R, Real.sinc v → π` as `R → ∞`. -/
theorem tendsto_integral_sinc_neg_self_atTop :
    Tendsto (fun R : ℝ ↦ ∫ v in -R..R, Real.sinc v) atTop (𝓝 Real.pi) := by
  have hsum : ∀ R : ℝ, ∫ v in -R..R, Real.sinc v = 2 * ∫ v in (0 : ℝ)..R, Real.sinc v := by
    intro R
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (Real.continuous_sinc.intervalIntegrable (-R) 0)
      (Real.continuous_sinc.intervalIntegrable 0 R),
      intervalIntegral.integral_symm 0 (-R), integral_sinc_zero_neg R]
    ring
  simp_rw [hsum]
  have h := TauCeti.Contour.tendsto_integral_sinc_atTop.const_mul 2
  have hpi : 2 * (Real.pi / 2) = Real.pi := by ring
  rwa [hpi] at h

private lemma abs_integral_sinc_zero_le_four_of_nonneg {R : ℝ} (hR : 0 ≤ R) :
    |∫ v in (0 : ℝ)..R, Real.sinc v| ≤ 4 := by
  have hint_sinc (p q : ℝ) : IntervalIntegrable Real.sinc volume p q :=
    Real.continuous_sinc.intervalIntegrable p q
  rcases le_or_gt R 1 with hR1 | hR1
  · have h1 : ‖∫ v in (0 : ℝ)..R, Real.sinc v‖ ≤ ∫ v in (0 : ℝ)..R, (1 : ℝ) :=
      intervalIntegral.norm_integral_le_of_norm_le hR
        (Eventually.of_forall fun x _ ↦ by
          rw [Real.norm_eq_abs]
          exact Real.abs_sinc_le_one x)
        intervalIntegrable_const
    rw [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h1
    linarith
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hint_sinc 0 1) (hint_sinc 1 R)]
    have h01 : |∫ v in (0 : ℝ)..1, Real.sinc v| ≤ 1 := by
      have h1 : ‖∫ v in (0 : ℝ)..1, Real.sinc v‖ ≤ ∫ v in (0 : ℝ)..1, (1 : ℝ) :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (Eventually.of_forall fun x _ ↦ by
            rw [Real.norm_eq_abs]
            exact Real.abs_sinc_le_one x)
          intervalIntegrable_const
      simpa [Real.norm_eq_abs] using h1
    have h1R_eq : ∫ v in (1 : ℝ)..R, Real.sinc v =
        ∫ v in (1 : ℝ)..R, v⁻¹ * Real.sin v := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [Set.uIcc_of_le hR1.le] at hv
      rw [Real.sinc_of_ne_zero (by linarith [hv.1]), div_eq_inv_mul]
    have hint_sin : IntervalIntegrable (fun v : ℝ ↦ v⁻¹ * Real.sin v) volume 1 R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hR1.le]
      exact (ContinuousOn.inv₀ continuousOn_id fun x hx ↦ by
        simp only [id_eq]; linarith [hx.1]).mul Real.continuous_sin.continuousOn
    have hint_sq : IntervalIntegrable (fun v : ℝ ↦ (v ^ 2)⁻¹) volume 1 R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hR1.le]
      exact ContinuousOn.inv₀ (continuousOn_pow 2) fun x hx ↦ pow_ne_zero 2 (by linarith [hx.1])
    have hint_cos : IntervalIntegrable (fun v : ℝ ↦ (v ^ 2)⁻¹ * Real.cos v) volume 1 R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hR1.le]
      exact (ContinuousOn.inv₀ (continuousOn_pow 2) fun x hx ↦
        pow_ne_zero 2 (by linarith [hx.1])).mul Real.continuous_cos.continuousOn
    have hibp : ∫ v in (1 : ℝ)..R, v⁻¹ * Real.sin v =
        Real.cos 1 - R⁻¹ * Real.cos R - ∫ v in (1 : ℝ)..R, (v ^ 2)⁻¹ * Real.cos v := by
      have hftc : ∫ v in (1 : ℝ)..R, ((v ^ 2)⁻¹ * Real.cos v + v⁻¹ * Real.sin v) =
          (-R⁻¹ * Real.cos R) - (-1⁻¹ * Real.cos 1) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun v : ℝ ↦ -v⁻¹ * Real.cos v) ?_ (hint_cos.add hint_sin)
        intro x hx
        rw [Set.uIcc_of_le hR1.le] at hx
        have hx0 : x ≠ 0 := by linarith [hx.1]
        have hd1 : HasDerivAt (fun v : ℝ ↦ -v⁻¹) ((x ^ 2)⁻¹) x :=
          ((hasDerivAt_inv hx0).neg).congr_deriv (neg_neg _)
        have hd := hd1.mul (Real.hasDerivAt_cos x)
        exact hd.congr_deriv (by ring)
      rw [intervalIntegral.integral_add hint_cos hint_sin] at hftc
      linarith
    have hrem : |∫ v in (1 : ℝ)..R, (v ^ 2)⁻¹ * Real.cos v| ≤ 1 := by
      have hle : ‖∫ v in (1 : ℝ)..R, (v ^ 2)⁻¹ * Real.cos v‖ ≤
          ∫ v in (1 : ℝ)..R, (v ^ 2)⁻¹ := by
        refine intervalIntegral.norm_integral_le_of_norm_le hR1.le
          (Eventually.of_forall fun v _ ↦ ?_) hint_sq
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg v))]
        exact mul_le_of_le_one_right (inv_nonneg.mpr (sq_nonneg v)) (Real.abs_cos_le_one v)
      have hftc_sq : ∫ v in (1 : ℝ)..R, (v ^ 2)⁻¹ = (-R⁻¹) - (-(1 : ℝ)⁻¹) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun v : ℝ ↦ -v⁻¹) ?_ hint_sq
        intro x hx
        rw [Set.uIcc_of_le hR1.le] at hx
        have hx0 : x ≠ 0 := by linarith [hx.1]
        exact ((hasDerivAt_inv hx0).neg).congr_deriv (neg_neg _)
      rw [Real.norm_eq_abs, hftc_sq] at hle
      have hRinv : 0 ≤ R⁻¹ := inv_nonneg.mpr hR
      linarith
    have hbd1 : |R⁻¹ * Real.cos R| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hR)]
      have hRinv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1.le
      nlinarith [Real.abs_cos_le_one R, abs_nonneg (Real.cos R)]
    have h1R : |∫ v in (1 : ℝ)..R, Real.sinc v| ≤ 3 := by
      rw [h1R_eq, hibp]
      calc |Real.cos 1 - R⁻¹ * Real.cos R - ∫ v in (1 : ℝ)..R, (v ^ 2)⁻¹ * Real.cos v|
        _ ≤ |Real.cos 1 - R⁻¹ * Real.cos R| +
              |∫ v in (1 : ℝ)..R, (v ^ 2)⁻¹ * Real.cos v| := abs_sub _ _
        _ ≤ |Real.cos 1| + |R⁻¹ * Real.cos R| +
              |∫ v in (1 : ℝ)..R, (v ^ 2)⁻¹ * Real.cos v| := by
            linarith [abs_sub (Real.cos 1) (R⁻¹ * Real.cos R)]
        _ ≤ 3 := by linarith [Real.abs_cos_le_one 1]
    calc |(∫ v in (0 : ℝ)..1, Real.sinc v) + ∫ v in (1 : ℝ)..R, Real.sinc v|
      _ ≤ |∫ v in (0 : ℝ)..1, Real.sinc v| + |∫ v in (1 : ℝ)..R, Real.sinc v| := abs_add_le _ _
      _ ≤ 4 := by linarith

/-- Uniform bound `|∫ v in 0..R, Real.sinc v| ≤ 4` for all `R : ℝ`. -/
theorem abs_integral_sinc_zero_le_four (R : ℝ) :
    |∫ v in (0 : ℝ)..R, Real.sinc v| ≤ 4 := by
  rcases le_total 0 R with hR | hR
  · exact abs_integral_sinc_zero_le_four_of_nonneg hR
  · rw [← neg_neg R, integral_sinc_zero_neg (-R), abs_neg]
    exact abs_integral_sinc_zero_le_four_of_nonneg (neg_nonneg.mpr hR)

/-- Uniform Dirichlet window bound: `|∫ v in A..B, Real.sinc v| ≤ 8` for all `A, B : ℝ`. -/
theorem abs_integral_sinc_le (A B : ℝ) :
    |∫ v in A..B, Real.sinc v| ≤ 8 := by
  have hsplit : ∫ v in A..B, Real.sinc v =
      (∫ v in (0 : ℝ)..B, Real.sinc v) - ∫ v in (0 : ℝ)..A, Real.sinc v := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (Real.continuous_sinc.intervalIntegrable A 0)
      (Real.continuous_sinc.intervalIntegrable 0 B),
      intervalIntegral.integral_symm 0 A]
    ring
  rw [hsplit]
  calc |(∫ v in (0 : ℝ)..B, Real.sinc v) - ∫ v in (0 : ℝ)..A, Real.sinc v|
    _ ≤ |∫ v in (0 : ℝ)..B, Real.sinc v| + |∫ v in (0 : ℝ)..A, Real.sinc v| := abs_sub _ _
    _ ≤ 4 + 4 := add_le_add (abs_integral_sinc_zero_le_four B) (abs_integral_sinc_zero_le_four A)
    _ = 8 := by norm_num

/-- Existential uniform Dirichlet window bound: there exists an absolute constant `M > 0` bounding
`|∫ v in A..B, Real.sinc v|` for all `A, B : ℝ`. -/
theorem exists_pos_abs_integral_sinc_le :
    ∃ M : ℝ, 0 < M ∧ ∀ A B : ℝ, |∫ v in A..B, Real.sinc v| ≤ M :=
  ⟨8, by norm_num, abs_integral_sinc_le⟩

/-- The normalized **Lévy Dirichlet–sinc window kernel**
`K_T(x) = π⁻¹ * ∫ v in (T * (x - b))..(T * (x - a)), Real.sinc v`. -/
noncomputable def levySincWindow (a b T x : ℝ) : ℝ :=
  Real.pi⁻¹ * ∫ v in (T * (x - b))..(T * (x - a)), Real.sinc v

/-- Explicit formula for `levySincWindow`. -/
theorem levySincWindow_def (a b T x : ℝ) :
    levySincWindow a b T x =
      Real.pi⁻¹ * ∫ v in (T * (x - b))..(T * (x - a)), Real.sinc v := by
  rfl

/-- Uniform bound `|levySincWindow a b T x| ≤ 8 / π` for all `a, b, T, x : ℝ`. -/
theorem abs_levySincWindow_le (a b T x : ℝ) :
    |levySincWindow a b T x| ≤ 8 / Real.pi := by
  rw [levySincWindow_def, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (abs_integral_sinc_le _ _) (inv_nonneg.mpr Real.pi_pos.le)

private lemma isFiniteMeasure_restrict_uIoc (p q : ℝ) :
    IsFiniteMeasure (volume.restrict (Set.uIoc p q)) := by
  rcases le_total p q with hpq | hqp
  · rw [Set.uIoc_of_le hpq]
    infer_instance
  · rw [Set.uIoc_of_ge hqp]
    infer_instance

/-- **Fubini sinc-window identity**: for any finite Borel measure `μ` on `ℝ`, endpoints `a, b : ℝ`,
and cutoff `0 < T`, `levyInversionIntegral μ a b T` equals the spatial integral of
`levySincWindow a b T`. -/
theorem levyInversionIntegral_eq_integral_sinc_window (μ : Measure ℝ) [IsFiniteMeasure μ]
    (a b : ℝ) {T : ℝ} (hT : 0 < T) :
    levyInversionIntegral μ a b T =
      ((∫ x : ℝ, Real.pi⁻¹ *
        (∫ v in (T * (x - b))..(T * (x - a)), Real.sinc v) ∂μ : ℝ) : ℂ) := by
  rw [levyInversionIntegral_def]
  have hmul : ∀ t : ℝ, levyFreqMultiplier a b t * charFun μ t =
      ∫ u in a..b, Complex.exp (-(t * u * Complex.I)) * charFun μ t :=
    fun t ↦ (intervalIntegral.integral_mul_const _ _).symm
  simp_rw [hmul]
  have hint_tu : IntegrableOn
      (Function.uncurry fun t u : ℝ ↦ Complex.exp (-(t * u * Complex.I)) * charFun μ t)
      (Set.uIoc (-T) T ×ˢ Set.uIoc a b) := by
    have : IsFiniteMeasure (volume.restrict (Set.uIoc (-T) T)) :=
      isFiniteMeasure_restrict_uIoc (-T) T
    have : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
      isFiniteMeasure_restrict_uIoc a b
    have hvol : (volume : Measure (ℝ × ℝ)).restrict (Set.uIoc (-T) T ×ˢ Set.uIoc a b) =
        (volume.restrict (Set.uIoc (-T) T)).prod (volume.restrict (Set.uIoc a b)) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rw [IntegrableOn, hvol]
    refine Integrable.mono' (g := fun _ ↦ μ.real Set.univ) (integrable_const _) ?_
      (ae_of_all _ fun p ↦ ?_)
    · refine AEStronglyMeasurable.mul (by fun_prop) ?_
      exact (stronglyMeasurable_charFun.comp_measurable measurable_fst).aestronglyMeasurable
    · dsimp only [Function.uncurry]
      rw [norm_mul, ← neg_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact norm_charFun_le p.1
  rw [intervalIntegral_intervalIntegral_swap hint_tu]
  have hinner : ∀ u : ℝ,
      ∫ t in -T..T, Complex.exp (-(t * u * Complex.I)) * charFun μ t =
      ((2 * T * ∫ x : ℝ, Real.sinc (T * (x - u)) ∂μ : ℝ) : ℂ) := by
    intro u
    have hsub : ∀ t : ℝ, Complex.exp (-(t * u * Complex.I)) * charFun μ t =
        charFun (μ.map (· - u)) t := by
      intro t
      have hfun : (fun x : ℝ ↦ x - u) = (· + (-u)) := funext fun x ↦ sub_eq_add_neg x u
      rw [hfun, charFun_map_add_const, mul_comm]
      congr 2
      simp [mul_comm]
    simp_rw [hsub]
    rw [integral_charFun_Icc hT]
    have hmap : ∫ y : ℝ, Real.sinc (T * y) ∂(μ.map (· - u)) =
        ∫ x : ℝ, Real.sinc (T * (x - u)) ∂μ :=
      integral_map (by fun_prop) (by fun_prop)
    rw [hmap]
    push_cast
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_ofReal]
  have hswap2 : ∫ u in a..b, (2 * T * ∫ x : ℝ, Real.sinc (T * (x - u)) ∂μ) =
      2 * T * ∫ x : ℝ, (∫ u in a..b, Real.sinc (T * (x - u))) ∂μ := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
      isFiniteMeasure_restrict_uIoc a b
    have hint_ux : Integrable (Function.uncurry fun u x : ℝ ↦ Real.sinc (T * (x - u)))
        ((volume.restrict (Set.uIoc a b)).prod μ) := by
      refine Integrable.mono' (g := fun _ ↦ (1 : ℝ)) (integrable_const 1)
        (by fun_prop) (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs]
      exact Real.abs_sinc_le_one _
    exact intervalIntegral_integral_swap hint_ux
  rw [hswap2]
  have hsub_v : ∀ x : ℝ,
      ∫ u in a..b, Real.sinc (T * (x - u)) =
      T⁻¹ * ∫ v in (T * (x - b))..(T * (x - a)), Real.sinc v := by
    intro x
    have h1 := intervalIntegral.integral_comp_sub_left (a := a) (b := b)
      (fun w : ℝ ↦ Real.sinc (T * w)) x
    rw [h1, intervalIntegral.integral_comp_mul_left Real.sinc hT.ne', smul_eq_mul]
  simp_rw [hsub_v]
  have hreal_eq : (2 * Real.pi)⁻¹ *
      (2 * T * ∫ x : ℝ, T⁻¹ * (∫ v in (T * (x - b))..(T * (x - a)), Real.sinc v) ∂μ) =
      ∫ x : ℝ, Real.pi⁻¹ * (∫ v in (T * (x - b))..(T * (x - a)), Real.sinc v) ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    field_simp [hT.ne', Real.pi_ne_zero]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, hreal_eq]

/-- Real part of `levyInversionIntegral μ a b T` for `0 < T`. -/
theorem levyInversionIntegral_re (μ : Measure ℝ) [IsFiniteMeasure μ] (a b : ℝ) {T : ℝ}
    (hT : 0 < T) :
    (levyInversionIntegral μ a b T).re =
      ∫ x : ℝ, Real.pi⁻¹ * (∫ v in (T * (x - b))..(T * (x - a)), Real.sinc v) ∂μ := by
  rw [levyInversionIntegral_eq_integral_sinc_window μ a b hT, Complex.ofReal_re]

/-- Imaginary part of `levyInversionIntegral μ a b T` vanishes for every finite measure `μ` on `ℝ`
and all `a, b, T : ℝ`. -/
@[simp, grind =]
theorem levyInversionIntegral_im (μ : Measure ℝ) [IsFiniteMeasure μ] (a b T : ℝ) :
    (levyInversionIntegral μ a b T).im = 0 := by
  rcases lt_trichotomy T 0 with hT | rfl | hT
  · rw [← neg_neg T, levyInversionIntegral_neg_cutoff μ a b (-T), Complex.neg_im,
      levyInversionIntegral_eq_integral_sinc_window μ a b (neg_pos.mpr hT), Complex.ofReal_im,
      neg_zero]
  · simp
  · rw [levyInversionIntegral_eq_integral_sinc_window μ a b hT, Complex.ofReal_im]

private lemma levySincWindow_eq_sub (a b T x : ℝ) :
    levySincWindow a b T x =
      Real.pi⁻¹ * ((∫ v in (0 : ℝ)..(T * (x - a)), Real.sinc v) -
        ∫ v in (0 : ℝ)..(T * (x - b)), Real.sinc v) := by
  rw [levySincWindow_def, ← intervalIntegral.integral_add_adjacent_intervals
    (Real.continuous_sinc.intervalIntegrable (T * (x - b)) 0)
    (Real.continuous_sinc.intervalIntegrable 0 (T * (x - a))),
    intervalIntegral.integral_symm 0 (T * (x - b))]
  ring

/-- Five-regime limit (regime 1, `x < a < b`): `levySincWindow a b T x → 0` as `T → ∞`. -/
theorem tendsto_levySincWindow_of_lt_left {a b x : ℝ} (hab : a < b) (hxa : x < a) :
    Tendsto (fun T : ℝ ↦ levySincWindow a b T x) atTop (𝓝 0) := by
  have hxb : x < b := hxa.trans hab
  have h1 : Tendsto (fun T : ℝ ↦ ∫ v in (0 : ℝ)..(T * (x - a)), Real.sinc v)
      atTop (𝓝 (-(Real.pi / 2))) :=
    tendsto_integral_sinc_atBot.comp
      (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr hxa))
  have h2 : Tendsto (fun T : ℝ ↦ ∫ v in (0 : ℝ)..(T * (x - b)), Real.sinc v)
      atTop (𝓝 (-(Real.pi / 2))) :=
    tendsto_integral_sinc_atBot.comp
      (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr hxb))
  have h := (h1.sub h2).const_mul Real.pi⁻¹
  simp only [sub_self, mul_zero] at h
  exact h.congr fun T ↦ (levySincWindow_eq_sub a b T x).symm

/-- Five-regime limit (regime 2, `x = a < b`): `levySincWindow a b T a → 2⁻¹` as `T → ∞`. -/
theorem tendsto_levySincWindow_left_endpoint {a b : ℝ} (hab : a < b) :
    Tendsto (fun T : ℝ ↦ levySincWindow a b T a) atTop (𝓝 (2⁻¹ : ℝ)) := by
  have h2 : Tendsto (fun T : ℝ ↦ ∫ v in (0 : ℝ)..(T * (a - b)), Real.sinc v)
      atTop (𝓝 (-(Real.pi / 2))) :=
    tendsto_integral_sinc_atBot.comp
      (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr hab))
  have h := ((tendsto_const_nhds (x := (0 : ℝ))).sub h2).const_mul Real.pi⁻¹
  have hval : Real.pi⁻¹ * (0 - -(Real.pi / 2)) = (2⁻¹ : ℝ) := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [hval] at h
  refine h.congr fun T ↦ ?_
  rw [levySincWindow_eq_sub, sub_self, mul_zero, intervalIntegral.integral_same]

/-- Five-regime limit (regime 3, `a < x < b`): `levySincWindow a b T x → 1` as `T → ∞`. -/
theorem tendsto_levySincWindow_of_mem_Ioo {a b x : ℝ} (hx : x ∈ Set.Ioo a b) :
    Tendsto (fun T : ℝ ↦ levySincWindow a b T x) atTop (𝓝 1) := by
  have h1 : Tendsto (fun T : ℝ ↦ ∫ v in (0 : ℝ)..(T * (x - a)), Real.sinc v)
      atTop (𝓝 (Real.pi / 2)) :=
    TauCeti.Contour.tendsto_integral_sinc_atTop.comp
      (tendsto_id.atTop_mul_const (sub_pos.mpr hx.1))
  have h2 : Tendsto (fun T : ℝ ↦ ∫ v in (0 : ℝ)..(T * (x - b)), Real.sinc v)
      atTop (𝓝 (-(Real.pi / 2))) :=
    tendsto_integral_sinc_atBot.comp
      (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr hx.2))
  have h := (h1.sub h2).const_mul Real.pi⁻¹
  have hval : Real.pi⁻¹ * (Real.pi / 2 - -(Real.pi / 2)) = 1 := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [hval] at h
  exact h.congr fun T ↦ (levySincWindow_eq_sub a b T x).symm

/-- Five-regime limit (regime 4, `x = b > a`): `levySincWindow a b T b → 2⁻¹` as `T → ∞`. -/
theorem tendsto_levySincWindow_right_endpoint {a b : ℝ} (hab : a < b) :
    Tendsto (fun T : ℝ ↦ levySincWindow a b T b) atTop (𝓝 (2⁻¹ : ℝ)) := by
  have h1 : Tendsto (fun T : ℝ ↦ ∫ v in (0 : ℝ)..(T * (b - a)), Real.sinc v)
      atTop (𝓝 (Real.pi / 2)) :=
    TauCeti.Contour.tendsto_integral_sinc_atTop.comp
      (tendsto_id.atTop_mul_const (sub_pos.mpr hab))
  have h := (h1.sub (tendsto_const_nhds (x := (0 : ℝ)))).const_mul Real.pi⁻¹
  have hval : Real.pi⁻¹ * (Real.pi / 2 - 0) = (2⁻¹ : ℝ) := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [hval] at h
  refine h.congr fun T ↦ ?_
  rw [levySincWindow_eq_sub, sub_self, mul_zero, intervalIntegral.integral_same]

/-- Five-regime limit (regime 5, `a < b < x`): `levySincWindow a b T x → 0` as `T → ∞`. -/
theorem tendsto_levySincWindow_of_gt_right {a b x : ℝ} (hab : a < b) (hbx : b < x) :
    Tendsto (fun T : ℝ ↦ levySincWindow a b T x) atTop (𝓝 0) := by
  have hax : a < x := hab.trans hbx
  have h1 : Tendsto (fun T : ℝ ↦ ∫ v in (0 : ℝ)..(T * (x - a)), Real.sinc v)
      atTop (𝓝 (Real.pi / 2)) :=
    TauCeti.Contour.tendsto_integral_sinc_atTop.comp
      (tendsto_id.atTop_mul_const (sub_pos.mpr hax))
  have h2 : Tendsto (fun T : ℝ ↦ ∫ v in (0 : ℝ)..(T * (x - b)), Real.sinc v)
      atTop (𝓝 (Real.pi / 2)) :=
    TauCeti.Contour.tendsto_integral_sinc_atTop.comp
      (tendsto_id.atTop_mul_const (sub_pos.mpr hbx))
  have h := (h1.sub h2).const_mul Real.pi⁻¹
  simp only [sub_self, mul_zero] at h
  exact h.congr fun T ↦ (levySincWindow_eq_sub a b T x).symm

/-- Unified five-regime pointwise limit of `levySincWindow a b T x` as `T → ∞` for `a < b`:
converges to `1_{Ioo a b}(x) + 2⁻¹ * 1_{{a}}(x) + 2⁻¹ * 1_{{b}}(x)`. -/
theorem tendsto_levySincWindow_atTop {a b : ℝ} (hab : a < b) (x : ℝ) :
    Tendsto (fun T : ℝ ↦ levySincWindow a b T x) atTop
      (𝓝 ((Set.Ioo a b).indicator (1 : ℝ → ℝ) x +
        2⁻¹ * ({a} : Set ℝ).indicator (1 : ℝ → ℝ) x +
        2⁻¹ * ({b} : Set ℝ).indicator (1 : ℝ → ℝ) x)) := by
  rcases lt_trichotomy x a with hxa | rfl | hax
  · have hnotIoo : x ∉ Set.Ioo a b := fun h ↦ (lt_irrefl x) (hxa.trans h.1)
    have hxa_ne : x ≠ a := hxa.ne
    have hxb_ne : x ≠ b := (hxa.trans hab).ne
    simp only [hnotIoo, indicator_of_notMem, mem_singleton_iff, hxa_ne, hxb_ne, not_false_eq_true,
      mul_zero, add_zero]
    exact tendsto_levySincWindow_of_lt_left hab hxa
  · have hnotIoo : x ∉ Set.Ioo x b := fun h ↦ lt_irrefl x h.1
    have hne : x ≠ b := hab.ne
    simp only [hnotIoo, indicator_of_notMem, mem_singleton_iff, indicator_of_mem, Pi.one_apply,
      mul_one, hne, not_false_eq_true, mul_zero, zero_add, add_zero]
    exact tendsto_levySincWindow_left_endpoint hab
  · rcases lt_trichotomy x b with hxb | rfl | hbx
    · have hxIoo : x ∈ Set.Ioo a b := ⟨hax, hxb⟩
      have hxa_ne : x ≠ a := hax.ne'
      have hxb_ne : x ≠ b := hxb.ne
      simp only [hxIoo, indicator_of_mem, Pi.one_apply, mem_singleton_iff, hxa_ne, hxb_ne,
        not_false_eq_true, indicator_of_notMem, mul_zero, add_zero]
      exact tendsto_levySincWindow_of_mem_Ioo hxIoo
    · have hnotIoo : x ∉ Set.Ioo a x := fun h ↦ lt_irrefl x h.2
      have hne : x ≠ a := hab.ne'
      simp only [hnotIoo, indicator_of_notMem, mem_singleton_iff, hne, not_false_eq_true, mul_zero,
        indicator_of_mem, Pi.one_apply, mul_one, add_zero, zero_add]
      exact tendsto_levySincWindow_right_endpoint hab
    · have hnotIoo : x ∉ Set.Ioo a b := fun h ↦ (lt_irrefl x) (h.2.trans hbx)
      have hxa_ne : x ≠ a := (hab.trans hbx).ne'
      have hxb_ne : x ≠ b := hbx.ne'
      simp only [hnotIoo, indicator_of_notMem, mem_singleton_iff, hxa_ne, hxb_ne, not_false_eq_true,
        mul_zero, add_zero]
      exact tendsto_levySincWindow_of_gt_right hab hbx

/-! ### Paul Lévy's Fourier–Stieltjes inversion theorem -/

private lemma continuous_levySincWindow (a b T : ℝ) : Continuous (levySincWindow a b T) := by
  have h1 : Continuous fun x : ℝ ↦ ∫ v in (0 : ℝ)..(T * (x - a)), Real.sinc v :=
    (intervalIntegral.continuous_primitive
      (fun p q ↦ Real.continuous_sinc.intervalIntegrable p q) 0).comp (by fun_prop)
  have h2 : Continuous fun x : ℝ ↦ ∫ v in (0 : ℝ)..(T * (x - b)), Real.sinc v :=
    (intervalIntegral.continuous_primitive
      (fun p q ↦ Real.continuous_sinc.intervalIntegrable p q) 0).comp (by fun_prop)
  have heq : levySincWindow a b T =
      fun x : ℝ ↦ Real.pi⁻¹ * ((∫ v in (0 : ℝ)..(T * (x - a)), Real.sinc v) -
        ∫ v in (0 : ℝ)..(T * (x - b)), Real.sinc v) :=
    funext (levySincWindow_eq_sub a b T)
  rw [heq]
  exact continuous_const.mul (h1.sub h2)

/-- Real-part form of **Paul Lévy's Fourier–Stieltjes inversion theorem**: for any finite Borel
measure `μ` on `ℝ` and `a < b`, `(levyInversionIntegral μ a b T).re` converges as `T → ∞` to
`μ.real (Set.Ioo a b) + 2⁻¹ * μ.real {a} + 2⁻¹ * μ.real {b}`. -/
theorem tendsto_levyInversionIntegral_re_atTop (μ : Measure ℝ) [IsFiniteMeasure μ] {a b : ℝ}
    (hab : a < b) :
    Tendsto (fun T : ℝ ↦ (levyInversionIntegral μ a b T).re) atTop
      (𝓝 (μ.real (Set.Ioo a b) + 2⁻¹ * μ.real {a} + 2⁻¹ * μ.real {b})) := by
  let g : ℝ → ℝ := fun x ↦ (Set.Ioo a b).indicator (1 : ℝ → ℝ) x +
    2⁻¹ * ({a} : Set ℝ).indicator (1 : ℝ → ℝ) x +
    2⁻¹ * ({b} : Set ℝ).indicator (1 : ℝ → ℝ) x
  have hg_int : ∫ x : ℝ, g x ∂μ =
      μ.real (Set.Ioo a b) + 2⁻¹ * μ.real {a} + 2⁻¹ * μ.real {b} := by
    let g₁ : ℝ → ℝ := (Set.Ioo a b).indicator (1 : ℝ → ℝ)
    let g₂ : ℝ → ℝ := fun x ↦ 2⁻¹ * ({a} : Set ℝ).indicator (1 : ℝ → ℝ) x
    let g₃ : ℝ → ℝ := fun x ↦ 2⁻¹ * ({b} : Set ℝ).indicator (1 : ℝ → ℝ) x
    have hi1 : Integrable g₁ μ := (integrable_const (1 : ℝ)).indicator measurableSet_Ioo
    have hi2 : Integrable g₂ μ :=
      ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton a)).const_mul 2⁻¹
    have hi3 : Integrable g₃ μ :=
      ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton b)).const_mul 2⁻¹
    change ∫ x : ℝ, ((g₁ + g₂) x + g₃ x) ∂μ = _
    rw [integral_add (hi1.add hi2) hi3]
    change (∫ x : ℝ, (g₁ x + g₂ x) ∂μ) + ∫ x : ℝ, g₃ x ∂μ = _
    rw [integral_add hi1 hi2]
    dsimp only [g₁, g₂, g₃]
    rw [integral_const_mul, integral_const_mul, integral_indicator_one measurableSet_Ioo,
      integral_indicator_one (measurableSet_singleton a),
      integral_indicator_one (measurableSet_singleton b)]
  have hdom : Tendsto (fun T : ℝ ↦ ∫ x : ℝ, levySincWindow a b T x ∂μ) atTop
      (𝓝 (∫ x : ℝ, g x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ 8 / Real.pi)
      (Eventually.of_forall fun T ↦ (continuous_levySincWindow a b T).aestronglyMeasurable)
      (Eventually.of_forall fun T ↦ ae_of_all _ fun x ↦ ?_)
      (integrable_const (8 / Real.pi))
      (ae_of_all _ fun x ↦ tendsto_levySincWindow_atTop hab x)
    rw [Real.norm_eq_abs]
    exact abs_levySincWindow_le a b T x
  rw [hg_int] at hdom
  refine hdom.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact (levyInversionIntegral_re μ a b hT).symm

/-- **Paul Lévy's Fourier–Stieltjes inversion theorem**: for any finite Borel measure `μ` on `ℝ` and
`a < b`, `levyInversionIntegral μ a b T` converges as `T → ∞` to
`((μ.real (Set.Ioo a b) + 2⁻¹ * μ.real {a} + 2⁻¹ * μ.real {b} : ℝ) : ℂ)`. -/
theorem tendsto_levyInversionIntegral_atTop (μ : Measure ℝ) [IsFiniteMeasure μ] {a b : ℝ}
    (hab : a < b) :
    Tendsto (fun T : ℝ ↦ levyInversionIntegral μ a b T) atTop
      (𝓝 ((μ.real (Set.Ioo a b) + 2⁻¹ * μ.real {a} + 2⁻¹ * μ.real {b} : ℝ) : ℂ)) := by
  have h := (Complex.continuous_ofReal.tendsto _).comp
    (tendsto_levyInversionIntegral_re_atTop μ hab)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  dsimp only [Function.comp_def]
  rw [levyInversionIntegral_re μ a b hT, ← levyInversionIntegral_eq_integral_sinc_window μ a b hT]

/-- Half-open average identity for `a < b`: `μ.real (Ioo a b) + 2⁻¹ * μ.real {a} + 2⁻¹ * μ.real {b}`
equals `2⁻¹ * (μ.real (Ioc a b) + μ.real (Ico a b))`. -/
theorem measureReal_Ioo_add_half_endpoints (μ : Measure ℝ) [IsFiniteMeasure μ] {a b : ℝ}
    (hab : a < b) :
    μ.real (Set.Ioo a b) + 2⁻¹ * μ.real {a} + 2⁻¹ * μ.real {b} =
      2⁻¹ * (μ.real (Set.Ioc a b) + μ.real (Set.Ico a b)) := by
  have hIoc_eq : Set.Ioc a b = Set.Ioo a b ∪ {b} := by
    ext x
    simp only [mem_Ioc, mem_union, mem_Ioo, mem_singleton_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases h2.lt_or_eq with hlt | rfl
      · exact Or.inl ⟨h1, hlt⟩
      · exact Or.inr rfl
    · rcases h with ⟨h1, h2⟩ | rfl
      · exact ⟨h1, h2.le⟩
      · exact ⟨hab, le_rfl⟩
  have hIco_eq : Set.Ico a b = Set.Ioo a b ∪ {a} := by
    ext x
    simp only [mem_Ico, mem_union, mem_Ioo, mem_singleton_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases h1.lt_or_eq with hlt | rfl
      · exact Or.inl ⟨hlt, h2⟩
      · exact Or.inr rfl
    · rcases h with ⟨h1, h2⟩ | rfl
      · exact ⟨h1.le, h2⟩
      · exact ⟨le_rfl, hab⟩
  have hd1 : Disjoint (Set.Ioo a b) ({b} : Set ℝ) :=
    disjoint_singleton_right.mpr fun h ↦ lt_irrefl b h.2
  have hd2 : Disjoint (Set.Ioo a b) ({a} : Set ℝ) :=
    disjoint_singleton_right.mpr fun h ↦ lt_irrefl a h.1
  rw [hIoc_eq, measureReal_union hd1 (measurableSet_singleton b),
    hIco_eq, measureReal_union hd2 (measurableSet_singleton a)]
  ring

/-- Half-open interval average form of Paul Lévy's Fourier–Stieltjes inversion theorem. -/
theorem tendsto_levyInversionIntegral_half_Ioc_add_Ico (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a < b) :
    Tendsto (fun T : ℝ ↦ levyInversionIntegral μ a b T) atTop
      (𝓝 ((2⁻¹ * (μ.real (Set.Ioc a b) + μ.real (Set.Ico a b)) : ℝ) : ℂ)) := by
  rw [← measureReal_Ioo_add_half_endpoints μ hab]
  exact tendsto_levyInversionIntegral_atTop μ hab

/-! ### Continuity-point inversion, atomless measures, and `L¹` characteristic functions -/

/-- When `μ {b} = 0` and `a ≤ b`, `μ.real (Set.Ioo a b) = μ.real (Set.Ioc a b)`. -/
theorem measureReal_Ioo_eq_Ioc_of_null_endpoints (μ : Measure ℝ) {a b : ℝ} (hab : a ≤ b)
    (hb : μ {b} = 0) :
    μ.real (Set.Ioo a b) = μ.real (Set.Ioc a b) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hIoc : Set.Ioc a b = Set.Ioo a b ∪ {b} := (Set.Ioo_union_right hlt).symm
    have hd : Disjoint (Set.Ioo a b) ({b} : Set ℝ) :=
      disjoint_singleton_right.mpr fun h ↦ lt_irrefl b h.2
    simp only [measureReal_def]
    rw [hIoc, measure_union hd (measurableSet_singleton b), hb, add_zero]

/-- When `μ {a} = 0` and `a ≤ b`, `μ.real (Set.Ioc a b) = μ.real (Set.Icc a b)`. -/
theorem measureReal_Ioc_eq_Icc_of_null_endpoints (μ : Measure ℝ) {a b : ℝ} (hab : a ≤ b)
    (ha : μ {a} = 0) :
    μ.real (Set.Ioc a b) = μ.real (Set.Icc a b) := by
  have hIcc : Set.Icc a b = {a} ∪ Set.Ioc a b := by
    ext x
    simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases h1.eq_or_lt with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, h2⟩
    · rcases h with rfl | ⟨h1, h2⟩
      · exact ⟨le_rfl, hab⟩
      · exact ⟨h1.le, h2⟩
  have hd : Disjoint ({a} : Set ℝ) (Set.Ioc a b) :=
    disjoint_singleton_left.mpr fun h ↦ lt_irrefl a h.1
  simp only [measureReal_def]
  rw [hIcc, measure_union hd measurableSet_Ioc, ha, zero_add]

/-- **Continuity-point Lévy inversion**: if `μ {a} = 0` and `μ {b} = 0` with `a < b`, then
`levyInversionIntegral μ a b T` converges to `(μ.real (Set.Ioc a b) : ℂ)` as `T → ∞`. -/
theorem tendsto_levyInversionIntegral_of_null_endpoints (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a < b) (ha : μ {a} = 0) (hb : μ {b} = 0) :
    Tendsto (fun T : ℝ ↦ levyInversionIntegral μ a b T) atTop
      (𝓝 ((μ.real (Set.Ioc a b) : ℝ) : ℂ)) := by
  have hlim := tendsto_levyInversionIntegral_atTop μ hab
  have ha_real : μ.real {a} = 0 := by simp [measureReal_def, ha]
  have hb_real : μ.real {b} = 0 := by simp [measureReal_def, hb]
  rwa [ha_real, hb_real, mul_zero, add_zero, add_zero,
    measureReal_Ioo_eq_Ioc_of_null_endpoints μ hab.le hb] at hlim

/-- Specialization of Lévy inversion to atomless measures (`NullSingletonClass μ`) for `a < b`. -/
theorem tendsto_levyInversionIntegral_of_nullSingletonClass (μ : Measure ℝ) [IsFiniteMeasure μ]
    [NullSingletonClass μ] {a b : ℝ} (hab : a < b) :
    Tendsto (fun T : ℝ ↦ levyInversionIntegral μ a b T) atTop
      (𝓝 ((μ.real (Set.Ioc a b) : ℝ) : ℂ)) :=
  tendsto_levyInversionIntegral_of_null_endpoints μ hab (measure_singleton a) (measure_singleton b)

/-- A finite Borel measure `μ` on `ℝ` with integrable characteristic function (`Integrable`)
is atomless (`NullSingletonClass μ`), since it is absolutely continuous with respect to Lebesgue
measure via `Measure.eq_withDensity_charFunDensity`. -/
theorem nullSingletonClass_of_integrable_charFun (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h : Integrable (charFun μ)) :
    NullSingletonClass μ := by
  refine ⟨fun x ↦ ?_⟩
  rw [μ.eq_withDensity_charFunDensity h]
  exact withDensity_absolutelyContinuous volume _ (measure_singleton x)

/-- If `Integrable (charFun μ)`, then `t ↦ levyFreqMultiplier a b t * charFun μ t` is Bochner
integrable on `ℝ` for every `a, b : ℝ`. -/
theorem integrable_levyFreqMultiplier_mul_charFun (μ : Measure ℝ) (a b : ℝ)
    (h : Integrable (charFun μ)) :
    Integrable (fun t : ℝ ↦ levyFreqMultiplier a b t * charFun μ t) := by
  refine (h.norm.const_mul |b - a|).mono' ?_ (ae_of_all _ fun t ↦ ?_)
  · exact (continuous_levyFreqMultiplier a b).aestronglyMeasurable.mul h.aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_levyFreqMultiplier_le a b t) (norm_nonneg _)

/-- **Global `L¹` Lévy Fourier–Stieltjes inversion**: if `μ` is a finite Borel measure on `ℝ` with
`Integrable (charFun μ)` and `a ≤ b`, then
`(μ.real (Set.Ioc a b) : ℂ) = (2 * π)⁻¹ * ∫ t, levyFreqMultiplier a b t * charFun μ t`. -/
theorem measureReal_Ioc_eq_integral_levyFreqMultiplier_mul_charFun (μ : Measure ℝ)
    [IsFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b) (h : Integrable (charFun μ)) :
    ((μ.real (Set.Ioc a b) : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, levyFreqMultiplier a b t * charFun μ t := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have : NullSingletonClass μ := nullSingletonClass_of_integrable_charFun μ h
    have hlim1 := tendsto_levyInversionIntegral_of_nullSingletonClass μ hlt
    have hint := integrable_levyFreqMultiplier_mul_charFun μ a b h
    have hfull : Tendsto
        (fun T : ℝ ↦ ∫ t in -T..T, levyFreqMultiplier a b t * charFun μ t)
        atTop (𝓝 (∫ t : ℝ, levyFreqMultiplier a b t * charFun μ t)) :=
      intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
    have hlim2 : Tendsto (fun T : ℝ ↦ levyInversionIntegral μ a b T) atTop
        (𝓝 (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, levyFreqMultiplier a b t * charFun μ t)) := by
      have hm := hfull.const_mul (((2 * Real.pi : ℝ) : ℂ)⁻¹)
      exact hm.congr fun T ↦ (levyInversionIntegral_def μ a b T).symm
    exact tendsto_nhds_unique hlim1 hlim2

/-- Real-part form of global `L¹` Lévy Fourier–Stieltjes inversion for `a ≤ b`. -/
theorem measureReal_Ioc_eq_re_integral_levyFreqMultiplier_mul_charFun (μ : Measure ℝ)
    [IsFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b) (h : Integrable (charFun μ)) :
    μ.real (Set.Ioc a b) =
      (2 * Real.pi)⁻¹ * (∫ t : ℝ, levyFreqMultiplier a b t * charFun μ t).re := by
  have hc := congrArg Complex.re
    (measureReal_Ioc_eq_integral_levyFreqMultiplier_mul_charFun μ hab h)
  rw [Complex.ofReal_re, ← Complex.ofReal_inv, Complex.re_ofReal_mul] at hc
  exact hc

/-- Interval-density recovery for `L¹` characteristic functions: when `Integrable (charFun μ)` and
`a ≤ b`, `μ.real (Set.Ioc a b) = ∫ x in a..b, μ.charFunDensity x`. -/
theorem measureReal_Ioc_eq_intervalIntegral_charFunDensity (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a ≤ b) (h : Integrable (charFun μ)) :
    μ.real (Set.Ioc a b) = ∫ x in a..b, μ.charFunDensity x := by
  have hd_nonneg : ∀ x : ℝ, 0 ≤ μ.charFunDensity x := μ.charFunDensity_nonneg
  have hd_cont : Continuous μ.charFunDensity := μ.continuous_charFunDensity
  have hwd : μ (Set.Ioc a b) =
      ∫⁻ x in Set.Ioc a b, ENNReal.ofReal (μ.charFunDensity x) := by
    conv_lhs => rw [μ.eq_withDensity_charFunDensity h]
    exact withDensity_apply _ measurableSet_Ioc
  have hint_on : IntegrableOn μ.charFunDensity (Set.Ioc a b) volume :=
    (hd_cont.intervalIntegrable (μ := volume) a b).1
  rw [measureReal_def, hwd, ← ofReal_integral_eq_lintegral_ofReal hint_on
    (ae_of_all _ hd_nonneg), ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Ioc fun x _ ↦ hd_nonneg x),
    intervalIntegral.integral_of_le hab]

/-! ### Endpoint jump sharpness witness: Dirac point mass at the left endpoint -/

/-- For `a < b`, the truncated Lévy inversion integral of the left-endpoint Dirac point mass
`Measure.dirac a` over `[a, b]` converges to `(2⁻¹ : ℂ)` as `T → ∞`. -/
theorem tendsto_levyInversionIntegral_dirac_left {a b : ℝ} (hab : a < b) :
    Tendsto (fun T : ℝ ↦ levyInversionIntegral (Measure.dirac a) a b T)
      atTop (𝓝 ((2⁻¹ : ℝ) : ℂ)) := by
  have hlim := tendsto_levyInversionIntegral_atTop (Measure.dirac a) hab
  have hIoo : (Measure.dirac a).real (Set.Ioo a b) = 0 := by
    have hnot : a ∉ Set.Ioo a b := fun h ↦ lt_irrefl a h.1
    simp [measureReal_def, Measure.dirac_apply' a measurableSet_Ioo, hnot]
  have ha : (Measure.dirac a).real {a} = 1 := by
    simp [measureReal_def, Measure.dirac_apply' a (measurableSet_singleton a)]
  have hb : (Measure.dirac a).real {b} = 0 := by
    have hne : a ≠ b := hab.ne
    simp [measureReal_def, Measure.dirac_apply' a (measurableSet_singleton b), hne]
  have hval : (0 : ℝ) + 2⁻¹ * 1 + 2⁻¹ * 0 = 2⁻¹ := by ring
  rwa [hIoo, ha, hb, hval] at hlim

/-- For any `a, b : ℝ`, `(Measure.dirac a).real (Set.Ioc a b) = 0`. -/
theorem dirac_left_measureReal_Ioc_eq_zero (a b : ℝ) :
    (Measure.dirac a).real (Set.Ioc a b) = 0 := by
  have hnot : a ∉ Set.Ioc a b := fun h ↦ lt_irrefl a h.1
  simp [measureReal_def, Measure.dirac_apply' a measurableSet_Ioc, hnot]

/-- For `a ≤ b`, `(Measure.dirac a).real (Set.Icc a b) = 1`. -/
theorem dirac_left_measureReal_Icc_eq_one {a b : ℝ} (hab : a ≤ b) :
    (Measure.dirac a).real (Set.Icc a b) = 1 := by
  have hmem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  simp [measureReal_def, Measure.dirac_apply' a measurableSet_Icc, hmem]

/-- Sharpness witness for the `1 / 2` endpoint weights in Paul Lévy's inversion theorem on `[0, 1]`:
there exists a Borel probability measure `μ` on `ℝ` (`μ = Measure.dirac 0`) whose Lévy inversion
integral converges to `2⁻¹`, strictly between `μ.real (Set.Ioc 0 1) = 0` and
`μ.real (Set.Icc 0 1) = 1`. -/
theorem exists_probabilityMeasure_levyInversionIntegral_tendsto_half :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      μ.real (Set.Ioc 0 1) = 0 ∧
      μ.real (Set.Icc 0 1) = 1 ∧
      Tendsto (fun T : ℝ ↦ levyInversionIntegral μ 0 1 T) atTop (𝓝 ((2⁻¹ : ℝ) : ℂ)) :=
  ⟨Measure.dirac 0, inferInstance, dirac_left_measureReal_Ioc_eq_zero 0 1,
    dirac_left_measureReal_Icc_eq_one zero_le_one,
    tendsto_levyInversionIntegral_dirac_left zero_lt_one⟩

end MeasureTheory
