module

public import PaperLib.Statistics.Semiparametric.TangentSpace.Basic
public import PaperLib.Statistics.Semiparametric.TangentSpace.Nonparametric
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Stein Location Score, Nonparametric Fisher Information, and Gaussian Rigidity

For a probability measure `μ` on `ℝ`, sensitivity under additive shifts `x ↦ x + θ` is governed by
Stein's identity `∫ φ' dμ = ∫ φ ρ dμ` against `C_b¹(ℝ)` test functions. This module develops
`HasLocationScore`, `locationFisherInfo` (`J(μ) ∈ (0, ∞]`), uniqueness, positivity, affine scaling,
smooth Lebesgue densities, Gaussian/Dirac evaluations, Cramér–Rao, and Stein's Gaussian rigidity.

## Main declarations

- `InformationTheory.HasLocationScore`, `InformationTheory.locationFisherInfo`: Stein location
  score in `Lp ℝ 2 μ` and nonparametric location Fisher information `J(μ) ∈ ℝ≥0∞`.
- `InformationTheory.HasLocationScore.unique`, `InformationTheory.locationFisherInfo_pos`:
  uniqueness in `L²(μ)` and unconditional positivity `0 < J(μ)`.
- `InformationTheory.affineLocationScore`, `InformationTheory.HasLocationScore.map_affine`,
  `InformationTheory.locationFisherInfo_map_affine`: affine scaling `J(μ_{a,b}) = a⁻² J(μ)`.
- `InformationTheory.densityLocationScore`,
  `InformationTheory.hasLocationScore_withDensity_of_differentiable`,
  `InformationTheory.locationFisherInfo_withDensity_of_differentiable`: smooth density formula.
- `InformationTheory.gaussianLocationScore`, `InformationTheory.hasLocationScore_gaussianReal`,
  `InformationTheory.locationFisherInfo_gaussianReal`, `InformationTheory.locationFisherInfo_dirac`.
- `InformationTheory.HasLocationScore.integral_sub_mean_mul_eq_one`,
  `InformationTheory.HasLocationScore.integral_sub_linear_sq_eq`,
  `InformationTheory.HasLocationScore.one_le_locationFisherInfo_mul_variance`,
  `InformationTheory.HasLocationScore.locationFisherInfo_mul_variance_eq_one_iff`: Cramér–Rao bound
  and Stein's Gaussian characterization, with separation witnesses (`bimodalGaussianMixture`).

## References

* Andrew Feutrill, Matthew Roughan, *NPD Entropy: A Non-Parametric Differential Entropy Rate
  Estimator*, arXiv:2105.11580 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace InformationTheory

section Defs

/-- A Borel measure `μ` on `ℝ` admits *Stein location score* `ρ ∈ L²(μ)` if `μ` is a probability
measure and `∫ x, deriv φ x ∂μ = ∫ x, φ x * ρ x ∂μ` holds for every `C¹` test function `φ : ℝ → ℝ`
with bounded values and bounded derivative. -/
def HasLocationScore (μ : Measure ℝ) (ρ : Lp ℝ 2 μ) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → (∃ A, ∀ x, |φ x| ≤ A) →
    (∃ B, ∀ x, |deriv φ x| ≤ B) → ∫ x, deriv φ x ∂μ = ∫ x, φ x * ρ x ∂μ

/-- Definitional equality for `HasLocationScore`. -/
lemma hasLocationScore_def (μ : Measure ℝ) (ρ : Lp ℝ 2 μ) :
    HasLocationScore μ ρ = (IsProbabilityMeasure μ ∧ ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
      (∃ A, ∀ x, |φ x| ≤ A) → (∃ B, ∀ x, |deriv φ x| ≤ B) →
        ∫ x, deriv φ x ∂μ = ∫ x, φ x * ρ x ∂μ) := by rfl

/-- Characterization of `HasLocationScore μ ρ` by the probability-measure condition and Stein
integration by parts against bounded `C¹` test functions with bounded derivative. -/
@[simp, grind =]
theorem hasLocationScore_iff {μ : Measure ℝ} {ρ : Lp ℝ 2 μ} :
    HasLocationScore μ ρ ↔ IsProbabilityMeasure μ ∧ ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
      (∃ A, ∀ x, |φ x| ≤ A) → (∃ B, ∀ x, |deriv φ x| ≤ B) →
        ∫ x, deriv φ x ∂μ = ∫ x, φ x * ρ x ∂μ := by rfl

/-- Any measure on `ℝ` admitting a Stein location score is a probability measure. -/
theorem HasLocationScore.isProbabilityMeasure {μ : Measure ℝ} {ρ : Lp ℝ 2 μ}
    (h : HasLocationScore μ ρ) : IsProbabilityMeasure μ := h.1

/-- Stein integration-by-parts identity for a `C¹` bounded-derivative bounded test function `φ`. -/
theorem HasLocationScore.integral_deriv_eq {μ : Measure ℝ} {ρ : Lp ℝ 2 μ}
    (h : HasLocationScore μ ρ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hA : ∃ A, ∀ x, |φ x| ≤ A) (hB : ∃ B, ∀ x, |deriv φ x| ≤ B) :
    ∫ x, deriv φ x ∂μ = ∫ x, φ x * ρ x ∂μ := h.2 φ hφ hA hB

/-- The *nonparametric location Fisher information* `J(μ) ∈ [0, ∞]` of a Borel measure `μ` on `ℝ`,
defined as `‖ρ‖_{L²(μ)}²` when `μ` admits a Stein location score `ρ ∈ L²(μ)`, and `∞` otherwise. -/
noncomputable def locationFisherInfo (μ : Measure ℝ) : ℝ≥0∞ := by
  classical
  exact if h : ∃ ρ : Lp ℝ 2 μ, HasLocationScore μ ρ then ENNReal.ofReal (‖h.choose‖ ^ 2) else ∞

/-- Definitional `dite` unfolding of `locationFisherInfo`. -/
lemma locationFisherInfo_def (μ : Measure ℝ) :
    locationFisherInfo μ = @dite ℝ≥0∞ (∃ ρ : Lp ℝ 2 μ, HasLocationScore μ ρ)
      (Classical.propDecidable _) (fun h ↦ ENNReal.ofReal (‖h.choose‖ ^ 2)) (fun _ ↦ ∞) := by rfl

end Defs

section UniquenessAndPositivity

private lemma hasDerivAt_cos_mul_sub (t m x : ℝ) :
    HasDerivAt (fun y ↦ Real.cos (t * (y - m))) (-t * Real.sin (t * (x - m))) x := by
  have hc := (Real.hasDerivAt_cos (t * (x - m))).comp x
    ((((hasDerivAt_id x).sub_const m).const_mul t).congr_deriv (mul_one t))
  exact (hc : HasDerivAt (fun y ↦ Real.cos (t * (y - m))) _ x).congr_deriv (by ring)

private lemma hasDerivAt_sin_mul_sub (t m x : ℝ) :
    HasDerivAt (fun y ↦ Real.sin (t * (y - m))) (t * Real.cos (t * (x - m))) x := by
  have hs := (Real.hasDerivAt_sin (t * (x - m))).comp x
    ((((hasDerivAt_id x).sub_const m).const_mul t).congr_deriv (mul_one t))
  exact (hs : HasDerivAt (fun y ↦ Real.sin (t * (y - m))) _ x).congr_deriv (by ring)

private lemma integrable_bdd_mul_lp {μ : Measure ℝ} [IsFiniteMeasure μ] {g : ℝ → ℝ}
    (hg : Continuous g) (hg1 : ∀ x, |g x| ≤ 1) (q : Lp ℝ 2 μ) :
    Integrable (fun x ↦ g x * q x) μ :=
  ((Lp.memLp q).integrable one_le_two).norm.mono'
    (hg.measurable.mul (Lp.stronglyMeasurable q).measurable).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hg1 x))

private lemma integral_cos_mul_sub_score {μ : Measure ℝ} {ρ : Lp ℝ 2 μ}
    (h : HasLocationScore μ ρ) (t m : ℝ) :
    ∫ x, Real.cos (t * (x - m)) * ρ x ∂μ = -t * ∫ x, Real.sin (t * (x - m)) ∂μ := by
  let φ : ℝ → ℝ := fun x ↦ Real.cos (t * (x - m))
  have hder : deriv φ = fun x ↦ -t * Real.sin (t * (x - m)) :=
    funext fun x ↦ (hasDerivAt_cos_mul_sub t m x).deriv
  have hstein := (h.integral_deriv_eq (φ := φ)
    (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
    ⟨1, fun _ ↦ Real.abs_cos_le_one _⟩ ⟨|t|, fun x ↦ by
      rw [hder, abs_mul, abs_neg]
      exact mul_le_of_le_one_right (abs_nonneg t) (Real.abs_sin_le_one _)⟩).symm
  rwa [hder, integral_const_mul] at hstein

private lemma integral_sin_mul_sub_score {μ : Measure ℝ} {ρ : Lp ℝ 2 μ}
    (h : HasLocationScore μ ρ) (t m : ℝ) :
    ∫ x, Real.sin (t * (x - m)) * ρ x ∂μ = t * ∫ x, Real.cos (t * (x - m)) ∂μ := by
  let φ : ℝ → ℝ := fun x ↦ Real.sin (t * (x - m))
  have hder : deriv φ = fun x ↦ t * Real.cos (t * (x - m)) :=
    funext fun x ↦ (hasDerivAt_sin_mul_sub t m x).deriv
  have hstein := (h.integral_deriv_eq (φ := φ)
    (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
    ⟨1, fun _ ↦ Real.abs_sin_le_one _⟩ ⟨|t|, fun x ↦ by
      rw [hder, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg t) (Real.abs_cos_le_one _)⟩).symm
  rwa [hder, integral_const_mul] at hstein

private lemma integral_score_mul_cexp_sub {μ : Measure ℝ} {ρ : Lp ℝ 2 μ}
    (hρ : HasLocationScore μ ρ) (t m : ℝ) :
    ∫ x, (ρ x : ℂ) * Complex.exp (Complex.I * (t : ℂ) * ((x - m : ℝ) : ℂ)) ∂μ =
      Complex.I * (t : ℂ) * ∫ x, Complex.exp (Complex.I * (t : ℂ) * ((x - m : ℝ) : ℂ)) ∂μ := by
  let _ := hρ.isProbabilityMeasure
  have harg (x : ℝ) : Complex.I * (t : ℂ) * ((x - m : ℝ) : ℂ) =
      (((t * (x - m) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  simp_rw [show ∀ x : ℝ, (ρ x : ℂ) * Complex.exp (Complex.I * (t : ℂ) * ((x - m : ℝ) : ℂ)) =
      ((Real.cos (t * (x - m)) * ρ x : ℝ) : ℂ) +
        ((Real.sin (t * (x - m)) * ρ x : ℝ) : ℂ) * Complex.I from fun x ↦ by
    rw [harg x, Complex.exp_ofReal_mul_I]; push_cast; ring]
  have hs_lp := integrable_bdd_mul_lp (g := fun x ↦ Real.sin (t * (x - m)))
    (by fun_prop) (fun _ ↦ Real.abs_sin_le_one _) ρ
  rw [integral_add ((integrable_bdd_mul_lp (by fun_prop) (fun _ ↦ Real.abs_cos_le_one _) ρ).ofReal)
      (hs_lp.ofReal.mul_const _), integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, integral_cos_mul_sub_score hρ t m, integral_sin_mul_sub_score hρ t m]
  simp_rw [show ∀ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * ((x - m : ℝ) : ℂ)) =
      (Real.cos (t * (x - m)) : ℂ) + (Real.sin (t * (x - m)) : ℂ) * Complex.I from fun x ↦ by
    rw [harg x, Complex.exp_ofReal_mul_I]]
  have hc_int : Integrable (fun x ↦ (Real.cos (t * (x - m)) : ℂ)) μ :=
    (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ Real.abs_cos_le_one _)).ofReal
  have hs_int : Integrable (fun x ↦ (Real.sin (t * (x - m)) : ℂ) * Complex.I) μ :=
    ((Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun _ ↦ Real.abs_sin_le_one _)).ofReal).mul_const Complex.I
  rw [integral_add hc_int hs_int, integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal]
  set S : ℝ := ∫ x, Real.sin (t * (x - m)) ∂μ
  push_cast; linear_combination -(t : ℂ) * (S : ℂ) * Complex.I_mul_I

/-- Every Stein location score `ρ ∈ L²(μ)` has expectation zero under `μ`. -/
theorem HasLocationScore.integral_eq_zero {μ : Measure ℝ} {ρ : Lp ℝ 2 μ}
    (h : HasLocationScore μ ρ) : ∫ x, ρ x ∂μ = 0 := by
  simpa using (h.integral_deriv_eq (φ := fun _ ↦ (1 : ℝ)) contDiff_const
    ⟨1, fun _ ↦ by norm_num⟩ ⟨0, fun _ ↦ by simp⟩).symm

/-- Every Stein location score `ρ ∈ L²(μ)` belongs to `MeasureTheory.zeroMeanL2 μ`. -/
theorem HasLocationScore.mem_zeroMeanL2 {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ρ : Lp ℝ 2 μ} (h : HasLocationScore μ ρ) : ρ ∈ MeasureTheory.zeroMeanL2 μ :=
  MeasureTheory.mem_zeroMeanL2_iff.mpr h.integral_eq_zero

/-- Uniqueness of the Stein location score in `L²(μ)`: if `ρ₁` and `ρ₂` are both Stein location
scores of `μ`, then `ρ₁ = ρ₂`. -/
theorem HasLocationScore.unique {μ : Measure ℝ} {ρ₁ ρ₂ : Lp ℝ 2 μ}
    (h₁ : HasLocationScore μ ρ₁) (h₂ : HasLocationScore μ ρ₂) : ρ₁ = ρ₂ := by
  let _ := h₁.isProbabilityMeasure
  let d : Lp ℝ 2 μ := ρ₁ - ρ₂
  have hd_int : Integrable d μ := (Lp.memLp d).integrable one_le_two
  let w₁ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (d x)
  let w₂ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (-d x)
  have hw₁_m : Measurable w₁ := (Lp.stronglyMeasurable d).measurable.ennreal_ofReal
  have hw₂_m : Measurable w₂ := (Lp.stronglyMeasurable d).measurable.neg.ennreal_ofReal
  have _ : IsFiniteMeasure (μ.withDensity w₁) :=
    isFiniteMeasure_withDensity hd_int.lintegral_lt_top.ne
  have _ : IsFiniteMeasure (μ.withDensity w₂) :=
    isFiniteMeasure_withDensity hd_int.neg.lintegral_lt_top.ne
  have hchar : charFun (μ.withDensity w₁) = charFun (μ.withDensity w₂) := funext fun t ↦ by
    rw [charFun_apply_real, charFun_apply_real,
      integral_withDensity_eq_integral_toReal_smul hw₁_m
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hw₂_m
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hint_w (w : ℝ → ℝ≥0∞) (hwm : Measurable w) (hb : ∀ x, (w x).toReal ≤ |d x|) :
        Integrable (fun x ↦ (w x).toReal • Complex.exp ((t : ℂ) * x * Complex.I)) μ :=
      hd_int.norm.mono' (hwm.ennreal_toReal.aestronglyMeasurable.smul (by fun_prop))
        (ae_of_all _ fun x ↦ by
          rw [norm_smul, ← Complex.ofReal_mul t x, Complex.norm_exp_ofReal_mul_I, mul_one,
            Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_eq_abs]; exact hb x)
    have hint_q (q : Lp ℝ 2 μ) : Integrable (fun x ↦ (q x : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * ((x - 0 : ℝ) : ℂ))) μ :=
      ((Lp.memLp q).integrable one_le_two).norm.mono'
        ((Complex.continuous_ofReal.measurable.comp (Lp.stronglyMeasurable q).measurable).mul
          (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun x ↦ by
          rw [norm_mul, Complex.norm_real, sub_zero,
            show Complex.I * (t : ℂ) * (x : ℂ) = (((t * x : ℝ) : ℂ) * Complex.I) by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one])
    rw [← sub_eq_zero,
      ← integral_sub
        (hint_w w₁ hw₁_m fun x ↦
          ENNReal.toReal_ofReal'.trans_le (max_le (le_abs_self _) (abs_nonneg _)))
        (hint_w w₂ hw₂_m fun x ↦
          ENNReal.toReal_ofReal'.trans_le (max_le (neg_le_abs _) (abs_nonneg _))),
      integral_congr_ae ((Lp.coeFn_sub ρ₁ ρ₂).mono fun x hx ↦
        show (w₁ x).toReal • Complex.exp ((t : ℂ) * x * Complex.I) -
            (w₂ x).toReal • Complex.exp ((t : ℂ) * x * Complex.I) =
          (ρ₁ x : ℂ) * Complex.exp (Complex.I * (t : ℂ) * ((x - 0 : ℝ) : ℂ)) -
            (ρ₂ x : ℂ) * Complex.exp (Complex.I * (t : ℂ) * ((x - 0 : ℝ) : ℂ)) by
          rw [← sub_smul, show (w₁ x).toReal - (w₂ x).toReal = d x by
            simpa only [w₁, w₂, ENNReal.toReal_ofReal', posPart_def, negPart_def] using
              posPart_sub_negPart (d x),
            Complex.real_smul]; dsimp only [d]
          rw [hx, Pi.sub_apply, sub_zero, show (t : ℂ) * (x : ℂ) * Complex.I =
            Complex.I * (t : ℂ) * (x : ℂ) by ring]; push_cast; ring),
      integral_sub (hint_q ρ₁) (hint_q ρ₂),
      integral_score_mul_cexp_sub h₁ t 0, integral_score_mul_cexp_sub h₂ t 0, sub_self]
  refine sub_eq_zero.mp (Lp.ext_iff.mpr ?_)
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite hw₁_m.aemeasurable hw₂_m.aemeasurable).mp
    (Measure.ext_of_charFun hchar), Lp.coeFn_zero ℝ 2 μ] with x hx hz
  rw [hz, Pi.zero_apply, ← posPart_sub_negPart (d x)]
  simpa only [w₁, w₂, ENNReal.toReal_ofReal', posPart_def, negPart_def] using
    sub_eq_zero.mpr (congrArg ENNReal.toReal hx)

/-- No probability measure on `ℝ` admits the zero Stein location score: `ρ ≠ 0` in `L²(μ)`. -/
theorem HasLocationScore.ne_zero {μ : Measure ℝ} {ρ : Lp ℝ 2 μ} (h : HasLocationScore μ ρ) :
    ρ ≠ 0 := by
  intro h0
  let _ := h.isProbabilityMeasure
  have hcos_zero (n : ℕ) : ∫ x, Real.cos (((n : ℝ) + 1)⁻¹ * x) ∂μ = 0 := by
    have hs := integral_sin_mul_sub_score h (((n : ℝ) + 1)⁻¹) 0; simp only [sub_zero] at hs
    rw [integral_congr_ae ((h0 ▸ Lp.coeFn_zero ℝ 2 μ).mono fun x hx ↦
      show Real.sin (((n : ℝ) + 1)⁻¹ * x) * ρ x = (0 : ℝ) by simp [hx]), integral_zero] at hs
    exact (mul_eq_zero.mp hs.symm).resolve_left (inv_ne_zero (by positivity))
  have htend_inv : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend_int : Tendsto (fun n : ℕ ↦ ∫ x, Real.cos (((n : ℝ) + 1)⁻¹ * x) ∂μ) atTop (𝓝 1) := by
    have hlim := tendsto_integral_of_dominated_convergence
      (F := fun n x ↦ Real.cos (((n : ℝ) + 1)⁻¹ * x)) (μ := μ) (fun _ : ℝ ↦ (1 : ℝ))
      (fun _ ↦ (by fun_prop : Continuous _).aestronglyMeasurable) (integrable_const 1)
      (fun _ ↦ ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
      (ae_of_all _ fun x ↦ by
        have hcomp := (Real.continuous_cos.tendsto 0).comp
          (by simpa only [zero_mul] using htend_inv.mul_const x)
        rwa [Real.cos_zero] at hcomp)
    simpa [probReal_univ] using hlim
  exact zero_ne_one
    (tendsto_nhds_unique (by simpa only [hcos_zero] using tendsto_const_nhds) htend_int)

/-- Every Stein location score `ρ ∈ L²(μ)` has strictly positive `L²(μ)` norm. -/
theorem HasLocationScore.norm_pos {μ : Measure ℝ} {ρ : Lp ℝ 2 μ} (h : HasLocationScore μ ρ) :
    0 < ‖ρ‖ := norm_pos_iff.mpr h.ne_zero

/-- When `μ` admits Stein location score `ρ`, `locationFisherInfo μ = ENNReal.ofReal (‖ρ‖ ^ 2)`. -/
theorem HasLocationScore.locationFisherInfo_eq {μ : Measure ℝ} {ρ : Lp ℝ 2 μ}
    (h : HasLocationScore μ ρ) : locationFisherInfo μ = ENNReal.ofReal (‖ρ‖ ^ 2) := by
  rw [locationFisherInfo_def]; split_ifs with hex
  · exact congrArg (fun r : Lp ℝ 2 μ ↦ ENNReal.ofReal (‖r‖ ^ 2)) ((hex.choose_spec).unique h)
  · exact False.elim (hex ⟨ρ, h⟩)

/-- Admitting a Stein location score implies finite location Fisher information. -/
theorem HasLocationScore.locationFisherInfo_ne_top {μ : Measure ℝ} {ρ : Lp ℝ 2 μ}
    (h : HasLocationScore μ ρ) : locationFisherInfo μ ≠ ∞ :=
  h.locationFisherInfo_eq ▸ ENNReal.ofReal_ne_top

/-- Real evaluation `(locationFisherInfo μ).toReal = ‖ρ‖ ^ 2` when `HasLocationScore μ ρ`. -/
theorem HasLocationScore.toReal_locationFisherInfo {μ : Measure ℝ} {ρ : Lp ℝ 2 μ}
    (h : HasLocationScore μ ρ) : (locationFisherInfo μ).toReal = ‖ρ‖ ^ 2 := by
  rw [h.locationFisherInfo_eq, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- Integral representation `(locationFisherInfo μ).toReal = ∫ x, ρ x ^ 2 ∂μ` under Stein score. -/
theorem HasLocationScore.toReal_locationFisherInfo_eq_integral_sq {μ : Measure ℝ}
    {ρ : Lp ℝ 2 μ} (h : HasLocationScore μ ρ) :
    (locationFisherInfo μ).toReal = ∫ x, ρ x ^ 2 ∂μ := by
  rw [h.toReal_locationFisherInfo, ← Lp.integral_norm_sq_eq_norm_sq]
  simp_rw [Real.norm_eq_abs, sq_abs]

/-- When `μ` admits a Stein location score, `(locationFisherInfo μ).toReal` is strictly positive. -/
theorem HasLocationScore.toReal_locationFisherInfo_pos {μ : Measure ℝ} {ρ : Lp ℝ 2 μ}
    (h : HasLocationScore μ ρ) : 0 < (locationFisherInfo μ).toReal :=
  h.toReal_locationFisherInfo ▸ pow_pos h.norm_pos 2

/-- When `μ` admits no Stein location score in `L²(μ)`, `locationFisherInfo μ = ∞`. -/
theorem locationFisherInfo_of_not_exists_hasLocationScore {μ : Measure ℝ}
    (h : ¬ ∃ ρ : Lp ℝ 2 μ, HasLocationScore μ ρ) : locationFisherInfo μ = ∞ := by
  rw [locationFisherInfo_def]; split_ifs; rfl

/-- `locationFisherInfo μ` is finite if and only if `μ` admits a Stein location score in `L²(μ)`. -/
theorem locationFisherInfo_ne_top_iff {μ : Measure ℝ} :
    locationFisherInfo μ ≠ ∞ ↔ ∃ ρ : Lp ℝ 2 μ, HasLocationScore μ ρ :=
  ⟨fun hne ↦ Classical.byContradiction fun hnot ↦
    hne (locationFisherInfo_of_not_exists_hasLocationScore hnot),
    fun ⟨_, hρ⟩ ↦ hρ.locationFisherInfo_ne_top⟩

/-- `locationFisherInfo μ = ∞` if and only if `μ` admits no Stein location score in `L²(μ)`. -/
theorem locationFisherInfo_eq_top_iff {μ : Measure ℝ} :
    locationFisherInfo μ = ∞ ↔ ¬ ∃ ρ : Lp ℝ 2 μ, HasLocationScore μ ρ := by
  rw [← not_iff_not, ← ne_eq, locationFisherInfo_ne_top_iff, Classical.not_not]

/-- Unconditional strict positivity: `0 < locationFisherInfo μ` for every Borel measure `μ`. -/
theorem locationFisherInfo_pos (μ : Measure ℝ) : 0 < locationFisherInfo μ := by
  by_cases h : ∃ ρ : Lp ℝ 2 μ, HasLocationScore μ ρ
  · obtain ⟨ρ, hρ⟩ := h
    exact hρ.locationFisherInfo_eq ▸ ENNReal.ofReal_pos.mpr (pow_pos hρ.norm_pos 2)
  · exact locationFisherInfo_of_not_exists_hasLocationScore h ▸ ENNReal.zero_lt_top

/-- Location Fisher information never vanishes on `ℝ`. -/
theorem locationFisherInfo_ne_zero (μ : Measure ℝ) : locationFisherInfo μ ≠ 0 :=
  (locationFisherInfo_pos μ).ne'

end UniquenessAndPositivity

section Affine

/-- Square-integrability of `y ↦ a⁻¹ * ρ ((y - b) / a)` under `μ.map (fun x ↦ a * x + b)`. -/
theorem memLp_affineLocationScore {μ : Measure ℝ} (ρ : Lp ℝ 2 μ) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    MemLp (fun y ↦ a⁻¹ * ρ ((y - b) / a)) 2 (μ.map (fun x ↦ a * x + b)) := by
  have hmeas : Measurable (fun y ↦ a⁻¹ * ρ ((y - b) / a)) := measurable_const.mul
    ((Lp.stronglyMeasurable ρ).measurable.comp ((measurable_id.sub measurable_const).div_const a))
  rw [memLp_map_measure_iff hmeas.aestronglyMeasurable (by fun_prop)]
  exact (show (fun y ↦ a⁻¹ * ρ ((y - b) / a)) ∘ (fun x ↦ a * x + b) = fun x ↦ a⁻¹ * ρ x from
    funext fun x ↦ by simp [Function.comp_apply, add_sub_cancel_right, mul_div_cancel_left₀ _ ha]) ▸
      (Lp.memLp ρ).const_mul a⁻¹

/-- The `L²` Stein location score on `μ.map (fun x ↦ a * x + b)` for `a ≠ 0`. -/
noncomputable def affineLocationScore {μ : Measure ℝ} (ρ : Lp ℝ 2 μ) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    Lp ℝ 2 (μ.map (fun x ↦ a * x + b)) :=
  (memLp_affineLocationScore ρ ha b).toLp (fun y ↦ a⁻¹ * ρ ((y - b) / a))

/-- Definitional unfolding of `affineLocationScore`. -/
lemma affineLocationScore_def {μ : Measure ℝ} (ρ : Lp ℝ 2 μ) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    affineLocationScore ρ ha b =
      (memLp_affineLocationScore ρ ha b).toLp (fun y ↦ a⁻¹ * ρ ((y - b) / a)) := by rfl

/-- Almost-everywhere pointwise formula for `affineLocationScore ρ ha b`. -/
theorem affineLocationScore_ae_eq {μ : Measure ℝ} (ρ : Lp ℝ 2 μ) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (affineLocationScore ρ ha b : ℝ → ℝ) =ᵐ[μ.map (fun x ↦ a * x + b)]
      fun y ↦ a⁻¹ * ρ ((y - b) / a) := (memLp_affineLocationScore ρ ha b).coeFn_toLp

private lemma norm_affineLocationScore_sq {μ : Measure ℝ} (ρ : Lp ℝ 2 μ) {a : ℝ} (ha : a ≠ 0)
    (b : ℝ) : ‖affineLocationScore ρ ha b‖ ^ 2 = a⁻¹ ^ 2 * ‖ρ‖ ^ 2 := by
  have hmeas : Measurable (fun y ↦ ‖a⁻¹ * ρ ((y - b) / a)‖ ^ 2) :=
    ((measurable_const.mul ((Lp.stronglyMeasurable ρ).measurable.comp
      ((measurable_id.sub measurable_const).div_const a))).norm).pow_const 2
  rw [affineLocationScore_def, MemLp.norm_toLp_sq, integral_map (by fun_prop)
    hmeas.aestronglyMeasurable]
  simp_rw [show ∀ x : ℝ, ‖a⁻¹ * ρ ((a * x + b - b) / a)‖ ^ 2 = a⁻¹ ^ 2 * ‖ρ x‖ ^ 2 from fun x ↦ by
    rw [add_sub_cancel_right, mul_div_cancel_left₀ x ha, norm_mul, mul_pow, Real.norm_eq_abs,
      sq_abs]]
  rw [integral_const_mul, Lp.integral_norm_sq_eq_norm_sq]

/-- Affine pushforward equivariance of Stein location scores for `a ≠ 0`. -/
theorem HasLocationScore.map_affine {μ : Measure ℝ} {ρ : Lp ℝ 2 μ} (h : HasLocationScore μ ρ)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    HasLocationScore (μ.map (fun x ↦ a * x + b)) (affineLocationScore ρ ha b) := by
  let _ := h.isProbabilityMeasure
  refine ⟨⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩, fun φ hφ ⟨A, hA⟩ ⟨B, hB⟩ ↦ ?_⟩
  let ψ : ℝ → ℝ := fun x ↦ φ (a * x + b)
  have hψ_der : deriv ψ = fun x ↦ deriv φ (a * x + b) * a := funext fun x ↦
    ((hφ.differentiable one_ne_zero (a * x + b)).hasDerivAt.comp x
      (by simpa using ((hasDerivAt_id x).const_mul a).add_const b)).deriv
  have hstein := h.integral_deriv_eq (φ := ψ)
    (hφ.comp ((contDiff_const.mul contDiff_id).add contDiff_const))
    ⟨A, fun x ↦ hA (a * x + b)⟩ ⟨B * |a|, fun x ↦ by
      rw [hψ_der, abs_mul]; exact mul_le_mul_of_nonneg_right (hB (a * x + b)) (abs_nonneg a)⟩
  have hrhs_meas : Measurable (fun y ↦ φ y * (a⁻¹ * ρ ((y - b) / a))) :=
    hφ.continuous.measurable.mul (measurable_const.mul ((Lp.stronglyMeasurable ρ).measurable.comp
      ((measurable_id.sub measurable_const).div_const a)))
  rw [integral_map (by fun_prop) (hφ.continuous_deriv le_rfl).aestronglyMeasurable,
    show ∫ x, deriv φ (a * x + b) ∂μ = a⁻¹ * ∫ x, deriv ψ x ∂μ by
      rw [hψ_der, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; field_simp [ha]),
    integral_congr_ae ((affineLocationScore_ae_eq ρ ha b).mono fun y hy ↦
      show φ y * affineLocationScore ρ ha b y = φ y * (a⁻¹ * ρ ((y - b) / a)) by rw [hy]),
    integral_map (by fun_prop) hrhs_meas.aestronglyMeasurable,
    show ∫ x, φ (a * x + b) * (a⁻¹ * ρ ((a * x + b - b) / a)) ∂μ = a⁻¹ * ∫ x, ψ x * ρ x ∂μ by
      rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [ψ]; rw [add_sub_cancel_right, mul_div_cancel_left₀ x ha]; ring, hstein]

/-- Unconditional affine scaling law `J((x ↦ a * x + b)_# μ) = a⁻² J(μ)` for `a ≠ 0`. -/
theorem locationFisherInfo_map_affine (μ : Measure ℝ) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    locationFisherInfo (μ.map (fun x ↦ a * x + b)) =
      ENNReal.ofReal (a⁻¹ ^ 2) * locationFisherInfo μ := by
  by_cases h : ∃ ρ : Lp ℝ 2 μ, HasLocationScore μ ρ
  · obtain ⟨ρ, hρ⟩ := h
    rw [hρ.locationFisherInfo_eq, (hρ.map_affine ha b).locationFisherInfo_eq,
      norm_affineLocationScore_sq ρ ha b, ENNReal.ofReal_mul (sq_nonneg a⁻¹)]
  · have hnot : ¬ ∃ ρ' : Lp ℝ 2 (μ.map (fun x ↦ a * x + b)),
        HasLocationScore (μ.map (fun x ↦ a * x + b)) ρ' := fun ⟨ρ', hρ'⟩ ↦ by
      have hmap_eq : (μ.map (fun x ↦ a * x + b)).map (fun y ↦ a⁻¹ * y + -a⁻¹ * b) = μ := by
        rw [Measure.map_map (by fun_prop) (by fun_prop),
          show (fun y ↦ a⁻¹ * y + -a⁻¹ * b) ∘ (fun x ↦ a * x + b) = id from funext fun x ↦ by
            simp only [Function.comp_apply, id_eq]; field_simp [ha]; ring, Measure.map_id]
      exact h (hmap_eq ▸ ⟨_, hρ'.map_affine (inv_ne_zero ha) (-a⁻¹ * b)⟩)
    rw [locationFisherInfo_of_not_exists_hasLocationScore h,
      locationFisherInfo_of_not_exists_hasLocationScore hnot, ENNReal.mul_top]
    exact (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero (inv_ne_zero ha))).ne'

/-- Translation invariance of nonparametric location Fisher information. -/
@[simp]
theorem locationFisherInfo_map_add_const (μ : Measure ℝ) (b : ℝ) :
    locationFisherInfo (μ.map (fun x ↦ x + b)) = locationFisherInfo μ := by
  rw [show (fun x : ℝ ↦ x + b) = fun x : ℝ ↦ 1 * x + b from funext fun x ↦ by simp,
    locationFisherInfo_map_affine μ one_ne_zero b]; simp

/-- Reflection invariance of nonparametric location Fisher information. -/
@[simp]
theorem locationFisherInfo_map_neg (μ : Measure ℝ) :
    locationFisherInfo (μ.map (fun x ↦ -x)) = locationFisherInfo μ := by
  rw [show (fun x : ℝ ↦ -x) = fun x : ℝ ↦ (-1 : ℝ) * x + 0 from funext fun x ↦ by ring,
    locationFisherInfo_map_affine μ (by norm_num : (-1 : ℝ) ≠ 0) 0]; simp

end Affine

section SmoothDensity

private lemma mul_neg_deriv_div_self {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (x : ℝ) :
    f x * (-deriv f x / f x) = -deriv f x := by
  by_cases hx : f x = 0
  · rw [hx, (IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y ↦ hx ▸ hf_nn y))]; simp
  · exact mul_div_cancel₀ (-deriv f x) hx

private lemma mul_sq_neg_deriv_div_self (f : ℝ → ℝ) (x : ℝ) :
    f x * (-deriv f x / f x) ^ 2 = (deriv f x) ^ 2 / f x := by
  by_cases hx : f x = 0 <;> [simp [hx]; field_simp [hx]]

private lemma integrable_mul_of_abs_le {u v : ℝ → ℝ} (hu : Integrable u volume)
    (hum : Measurable u) (hvm : Measurable v) {C : ℝ} (hC : ∀ x, |v x| ≤ C) :
    Integrable (u * v) volume :=
  (hu.norm.const_mul C).mono' (hum.mul hvm).aestronglyMeasurable (ae_of_all _ fun x ↦ by
    rw [Pi.mul_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _))

/-- Square-integrability of `-deriv f / f` under `volume.withDensity (ENNReal.ofReal ∘ f)`. -/
theorem memLp_densityLocationScore {f : ℝ → ℝ} (hf_diff : Differentiable ℝ f)
    (hf_nn : ∀ x, 0 ≤ f x) (hJ_int : Integrable (fun x ↦ (deriv f x) ^ 2 / f x) volume) :
    MemLp (fun x ↦ -deriv f x / f x) 2 (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  have hf_meas : Measurable f := hf_diff.continuous.measurable
  have hg_meas : Measurable (fun x ↦ -deriv f x / f x) := (measurable_deriv f).neg.div hf_meas
  rw [memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable,
    integrable_withDensity_iff_integrable_smul' hf_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact hJ_int.congr (ae_of_all _ fun x ↦ by
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hf_nn x), mul_sq_neg_deriv_div_self f x])

/-- The `L²` Stein location score `x ↦ -deriv f x / f x` for a differentiable density `f ≥ 0`. -/
noncomputable def densityLocationScore (f : ℝ → ℝ) (hf_diff : Differentiable ℝ f)
    (hf_nn : ∀ x, 0 ≤ f x) (hJ_int : Integrable (fun x ↦ (deriv f x) ^ 2 / f x) volume) :
    Lp ℝ 2 (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
  (memLp_densityLocationScore hf_diff hf_nn hJ_int).toLp (fun x ↦ -deriv f x / f x)

/-- Definitional unfolding of `densityLocationScore`. -/
lemma densityLocationScore_def (f : ℝ → ℝ) (hf_diff : Differentiable ℝ f)
    (hf_nn : ∀ x, 0 ≤ f x) (hJ_int : Integrable (fun x ↦ (deriv f x) ^ 2 / f x) volume) :
    densityLocationScore f hf_diff hf_nn hJ_int =
      (memLp_densityLocationScore hf_diff hf_nn hJ_int).toLp (fun x ↦ -deriv f x / f x) := by rfl

/-- Almost-everywhere pointwise formula for `densityLocationScore`. -/
theorem densityLocationScore_ae_eq {f : ℝ → ℝ} (hf_diff : Differentiable ℝ f)
    (hf_nn : ∀ x, 0 ≤ f x) (hJ_int : Integrable (fun x ↦ (deriv f x) ^ 2 / f x) volume) :
    (densityLocationScore f hf_diff hf_nn hJ_int : ℝ → ℝ) =ᵐ[
        volume.withDensity fun x ↦ ENNReal.ofReal (f x)]
      fun x ↦ -deriv f x / f x := (memLp_densityLocationScore hf_diff hf_nn hJ_int).coeFn_toLp

/-- Smooth Lebesgue density Stein score: if `f : ℝ → ℝ` is differentiable, nonnegative, has unit
integral, integrable `deriv f`, and integrable `(deriv f)² / f`, then `f dx` has score `-f' / f`. -/
theorem hasLocationScore_withDensity_of_differentiable {f : ℝ → ℝ}
    (hf_diff : Differentiable ℝ f) (hf_nn : ∀ x, 0 ≤ f x) (hf_mass : ∫ x, f x = 1)
    (hf'_int : Integrable (deriv f) volume)
    (hJ_int : Integrable (fun x ↦ (deriv f x) ^ 2 / f x) volume) :
    HasLocationScore (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
      (densityLocationScore f hf_diff hf_nn hJ_int) := by
  have hf_int : Integrable f volume := by
    by_contra hni; rw [integral_undef hni] at hf_mass; exact zero_ne_one hf_mass
  have hf_meas : Measurable f := hf_diff.continuous.measurable
  refine ⟨⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn), hf_mass,
      ENNReal.ofReal_one]⟩, fun φ hφ ⟨A, hA⟩ ⟨B, hB⟩ ↦ ?_⟩
  have hφ_m : Measurable φ := hφ.continuous.measurable
  rw [integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    show (∫ x, (ENNReal.ofReal (f x)).toReal • deriv φ x) = ∫ x, f x * deriv φ x from
      integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hf_nn x)]),
    integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ ↦ (hf_diff x).hasDerivAt) (fun x _ ↦ (hφ.differentiable one_ne_zero x).hasDerivAt)
      (integrable_mul_of_abs_le hf_int hf_meas (hφ.continuous_deriv le_rfl).measurable hB)
      (integrable_mul_of_abs_le hf'_int (measurable_deriv f) hφ_m hA)
      (integrable_mul_of_abs_le hf_int hf_meas hφ_m hA),
    integral_congr_ae ((densityLocationScore_ae_eq hf_diff hf_nn hJ_int).mono fun x hx ↦
      show φ x * densityLocationScore f hf_diff hf_nn hJ_int x = φ x * (-deriv f x / f x) by
        rw [hx]),
    integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hf_nn x),
      show f x * (φ x * (-deriv f x / f x)) = φ x * (f x * (-deriv f x / f x)) by ring,
      mul_neg_deriv_div_self hf_nn x]; ring)

/-- Classical integral formula `J(f dx) = ∫ (f')² / f` for a differentiable Lebesgue density `f`. -/
theorem locationFisherInfo_withDensity_of_differentiable {f : ℝ → ℝ}
    (hf_diff : Differentiable ℝ f) (hf_nn : ∀ x, 0 ≤ f x) (hf_mass : ∫ x, f x = 1)
    (hf'_int : Integrable (deriv f) volume)
    (hJ_int : Integrable (fun x ↦ (deriv f x) ^ 2 / f x) volume) :
    locationFisherInfo (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) =
      ENNReal.ofReal (∫ x, (deriv f x) ^ 2 / f x) := by
  rw [(hasLocationScore_withDensity_of_differentiable hf_diff hf_nn hf_mass
      hf'_int hJ_int).locationFisherInfo_eq, densityLocationScore_def, MemLp.norm_toLp_sq,
    integral_withDensity_eq_integral_toReal_smul hf_diff.continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hf_nn x), Real.norm_eq_abs, sq_abs,
    mul_sq_neg_deriv_div_self f x]

end SmoothDensity

section GaussianAndDirac

/-- Square-integrability of the linear score `x ↦ (x - m) / v` under `gaussianReal m v`. -/
theorem memLp_gaussianLocationScore (m : ℝ) (v : ℝ≥0) :
    MemLp (fun x ↦ (x - m) / (v : ℝ)) 2 (gaussianReal m v) := by
  have hsub : MemLp (fun x : ℝ ↦ x - m) 2 (gaussianReal m v) :=
    (memLp_id_gaussianReal' (μ := m) (v := v) 2 (by norm_num)).sub (memLp_const m)
  exact (hsub.const_mul (v : ℝ)⁻¹).congr_norm (by fun_prop)
    (ae_of_all _ fun x ↦ by rw [div_eq_inv_mul])

/-- The `L²(gaussianReal m v)` element representing the linear score `x ↦ (x - m) / v`. -/
noncomputable def gaussianLocationScore (m : ℝ) (v : ℝ≥0) : Lp ℝ 2 (gaussianReal m v) :=
  (memLp_gaussianLocationScore m v).toLp (fun x ↦ (x - m) / (v : ℝ))

/-- Definitional unfolding of `gaussianLocationScore`. -/
lemma gaussianLocationScore_def (m : ℝ) (v : ℝ≥0) : gaussianLocationScore m v =
    (memLp_gaussianLocationScore m v).toLp (fun x ↦ (x - m) / (v : ℝ)) := by rfl

/-- Almost-everywhere pointwise formula for `gaussianLocationScore m v`. -/
theorem gaussianLocationScore_ae_eq (m : ℝ) (v : ℝ≥0) :
    (gaussianLocationScore m v : ℝ → ℝ) =ᵐ[gaussianReal m v] fun x ↦ (x - m) / (v : ℝ) :=
  (memLp_gaussianLocationScore m v).coeFn_toLp

/-- For `v ≠ 0`, `gaussianReal m v` admits Stein location score `gaussianLocationScore m v`. -/
theorem hasLocationScore_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    HasLocationScore (gaussianReal m v) (gaussianLocationScore m v) := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  refine ⟨inferInstance, fun φ hφ ⟨A, hA⟩ ⟨B, hB⟩ ↦ ?_⟩
  have hφ_cont : Continuous φ := hφ.continuous
  have hA_nn : 0 ≤ A := (abs_nonneg (φ 0)).trans (hA 0)
  have hxf : Integrable (fun x ↦ (x - m) * φ x) (gaussianReal m v) :=
    (((TauCeti.Probability.integrable_abs_gaussianReal m v).const_mul A).add
      (integrable_const (A * |m|))).mono' (by fun_prop) (ae_of_all _ fun x ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (abs_sub x m) (hA x) (abs_nonneg _) (by positivity)).trans_eq (by ring))
  have hibp := TauCeti.Probability.integral_sub_mul_eq_mul_integral_deriv_gaussianReal
    m v φ (hφ.differentiable one_ne_zero) hxf
    (Integrable.of_bound (hφ.continuous_deriv le_rfl).aestronglyMeasurable B
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hB x))
  rw [integral_congr_ae ((gaussianLocationScore_ae_eq m v).mono fun x hx ↦
    show φ x * gaussianLocationScore m v x = (v : ℝ)⁻¹ * ((x - m) * φ x) by rw [hx]; ring),
    integral_const_mul, hibp]; field_simp [hv']

/-- Characterization of Stein location scores of `gaussianReal m v` for `v ≠ 0`. -/
theorem hasLocationScore_gaussianReal_iff {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    {ρ : Lp ℝ 2 (gaussianReal m v)} :
    HasLocationScore (gaussianReal m v) ρ ↔
      (ρ : ℝ → ℝ) =ᵐ[gaussianReal m v] fun x ↦ (x - m) / (v : ℝ) :=
  ⟨fun hρ ↦ hρ.unique (hasLocationScore_gaussianReal m hv) ▸ gaussianLocationScore_ae_eq m v,
    fun hae ↦ Lp.ext_iff.mpr (hae.trans (gaussianLocationScore_ae_eq m v).symm) ▸
      hasLocationScore_gaussianReal m hv⟩

/-- The Dirac point mass `Measure.dirac m` admits no Stein location score in `L²(δ_m)`. -/
theorem not_hasLocationScore_dirac (m : ℝ) (ρ : Lp ℝ 2 (Measure.dirac m)) :
    ¬ HasLocationScore (Measure.dirac m) ρ := by
  intro h
  let φ : ℝ → ℝ := fun x ↦ Real.sin (x - m)
  have hder : deriv φ = fun x ↦ Real.cos (x - m) := funext fun x ↦ by
    have hd := (hasDerivAt_sin_mul_sub 1 m x).deriv; simp only [one_mul] at hd; exact hd
  have hstein := h.integral_deriv_eq (φ := φ)
    (Real.contDiff_sin.comp (contDiff_id.sub contDiff_const))
    ⟨1, fun _ ↦ Real.abs_sin_le_one _⟩ ⟨1, fun x ↦ by rw [hder]; exact Real.abs_cos_le_one _⟩
  rw [hder, integral_dirac, integral_dirac] at hstein; simp [φ] at hstein

/-- The location Fisher information of any Dirac point mass on `ℝ` is `∞`. -/
@[simp]
theorem locationFisherInfo_dirac (m : ℝ) : locationFisherInfo (Measure.dirac m) = ∞ :=
  locationFisherInfo_of_not_exists_hasLocationScore fun ⟨ρ, hρ⟩ ↦ not_hasLocationScore_dirac m ρ hρ

/-- Unconditional Gaussian location Fisher information: `J(N(m, v)) = v⁻¹` for all `v : ℝ≥0`. -/
@[simp]
theorem locationFisherInfo_gaussianReal (m : ℝ) (v : ℝ≥0) :
    locationFisherInfo (gaussianReal m v) = (v : ℝ≥0∞)⁻¹ := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [gaussianReal_zero_var, locationFisherInfo_dirac, ENNReal.coe_zero, ENNReal.inv_zero]
  · have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    rw [(hasLocationScore_gaussianReal m hv).locationFisherInfo_eq, gaussianLocationScore_def,
      (memLp_gaussianLocationScore m v).norm_toLp_sq]
    simp_rw [show ∀ x : ℝ, ‖(x - m) / (v : ℝ)‖ ^ 2 = (v : ℝ)⁻¹ ^ 2 * (x - m) ^ 2 from fun x ↦ by
      rw [Real.norm_eq_abs, sq_abs]; ring]
    have hmom := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal m v 1
    simp only [mul_one, pow_one, Nat.reduceSub, Nat.doubleFactorial, Nat.cast_one] at hmom
    rw [integral_const_mul, hmom,
      show (v : ℝ)⁻¹ ^ 2 * (v : ℝ) = (v : ℝ)⁻¹ by field_simp [hv_pos.ne'],
      ENNReal.ofReal_inv_of_pos hv_pos, ENNReal.ofReal_coe_nnreal]

end GaussianAndDirac

section CramerRaoAndRigidity

private lemma abs_arctan_le_abs (u : ℝ) : |Real.arctan u| ≤ |u| := by
  simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.arctan) (f' := fun x ↦ (1 + x ^ 2)⁻¹) (C := 1)
    (fun x _ ↦ (Real.hasDerivAt_arctan' x).hasDerivWithinAt)
    (fun x _ ↦ by rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity))]
                  exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg x]))
    (Set.mem_univ 0) (Set.mem_univ u)

/-- Centered Stein covariance identity: under `HasLocationScore μ ρ` and `MemLp id 2 μ`,
`∫ x, (x - ∫ y, y ∂μ) * ρ x ∂μ = 1`. -/
theorem HasLocationScore.integral_sub_mean_mul_eq_one {μ : Measure ℝ} {ρ : Lp ℝ 2 μ}
    (hρ : HasLocationScore μ ρ) (h2 : MemLp id 2 μ) :
    ∫ x, (x - ∫ y, y ∂μ) * ρ x ∂μ = 1 := by
  let _ := hρ.isProbabilityMeasure
  set m : ℝ := ∫ y, y ∂μ
  let R : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hR_pos (n : ℕ) : 0 < R n := by dsimp only [R]; positivity
  let ψ : ℕ → ℝ → ℝ := fun n x ↦ R n * Real.arctan ((x - m) / R n)
  have hψ_der (n : ℕ) : deriv (ψ n) = fun x ↦ (1 + ((x - m) / R n) ^ 2)⁻¹ := funext fun x ↦ by
    have hc := (Real.hasDerivAt_arctan' ((x - m) / R n)).comp x
      ((((hasDerivAt_id x).sub_const m).div_const (R n)).congr_deriv (one_div _))
    have hcomp : HasDerivAt (fun y ↦ Real.arctan ((y - m) / R n))
        ((1 + ((x - m) / R n) ^ 2)⁻¹ * (R n)⁻¹) x := hc
    exact ((hcomp.const_mul (R n)).congr_deriv (by field_simp [(hR_pos n).ne'])).deriv
  have hstein (n : ℕ) : ∫ x, (1 + ((x - m) / R n) ^ 2)⁻¹ ∂μ = ∫ x, ψ n x * ρ x ∂μ :=
    hψ_der n ▸ hρ.integral_deriv_eq (φ := ψ n) (contDiff_const.mul
        (Real.contDiff_arctan.comp ((contDiff_id.sub contDiff_const).div_const _)))
      ⟨R n * (Real.pi / 2), fun x ↦ by
        dsimp only [ψ]; rw [abs_mul, abs_of_pos (hR_pos n)]
        exact mul_le_mul_of_nonneg_left (Real.abs_arctan_lt_pi_div_two _).le (hR_pos n).le⟩
      ⟨1, fun x ↦ by rw [hψ_der n, abs_of_pos (inv_pos.mpr (by positivity))]
                     exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg ((x - m) / R n)])⟩
  have hR_inv : Tendsto (fun n ↦ (R n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlhs_lim : Tendsto (fun n ↦ ∫ x, (1 + ((x - m) / R n) ^ 2)⁻¹ ∂μ) atTop (𝓝 1) := by
    have hlim := tendsto_integral_of_dominated_convergence
      (F := fun n x ↦ (1 + ((x - m) / R n) ^ 2)⁻¹) (μ := μ) (fun _ : ℝ ↦ (1 : ℝ))
      (fun n ↦ (Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity).aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity))]
        exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg ((x - m) / R n)]))
      (ae_of_all _ fun x ↦ by
        have hdiv : Tendsto (fun n ↦ (x - m) / R n) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using hR_inv.const_mul (x - m)
        have hden : Tendsto (fun n ↦ 1 + ((x - m) / R n) ^ 2) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add (hdiv.pow 2)
        simpa using hden.inv₀ one_ne_zero)
    simpa [probReal_univ] using hlim
  have hrhs_lim : Tendsto (fun n ↦ ∫ x, ψ n x * ρ x ∂μ) atTop (𝓝 (∫ x, (x - m) * ρ x ∂μ)) := by
    have hsub_lp : MemLp (fun x ↦ x - m) 2 μ := h2.sub (memLp_const m)
    refine tendsto_integral_of_dominated_convergence (μ := μ) (fun x ↦ |x - m| * |ρ x|)
      (fun n ↦ ((by dsimp only [ψ]; fun_prop : Continuous (ψ n)).measurable.mul
        (Lp.stronglyMeasurable ρ).measurable).aestronglyMeasurable)
      ((hsub_lp.norm.integrable_mul (Lp.memLp ρ).norm).congr
        (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs]))
      (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      dsimp only [ψ]; rw [abs_mul, abs_of_pos (hR_pos n)]
      exact (mul_le_mul_of_nonneg_left (abs_arctan_le_abs _) (hR_pos n).le).trans_eq
        (by rw [abs_div, abs_of_pos (hR_pos n), mul_div_cancel₀ _ (hR_pos n).ne'])
    · have hc := (Real.hasDerivAt_arctan' (0 * (x - m))).comp 0
        (((hasDerivAt_id (0 : ℝ)).mul_const (x - m)).congr_deriv (one_mul _))
      have hg_deriv : HasDerivAt (fun t : ℝ ↦ Real.arctan (t * (x - m))) (x - m) 0 :=
        (hc : HasDerivAt (fun t ↦ Real.arctan (t * (x - m))) _ 0).congr_deriv (by simp)
      refine (((hasDerivAt_iff_tendsto_slope_zero.mp hg_deriv).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hR_inv
          (Eventually.of_forall fun n ↦ inv_ne_zero (hR_pos n).ne'))).congr fun n ↦ ?_).mul_const _
      simp only [Function.comp_apply, zero_add, zero_mul, Real.arctan_zero, sub_zero, smul_eq_mul,
        inv_inv]; dsimp only [ψ]; rw [div_eq_mul_inv, mul_comm (x - m) (R n)⁻¹]
  exact tendsto_nhds_unique hrhs_lim (hlhs_lim.congr fun n ↦ hstein n)

/-- Strictly positive variance `0 < Var[id; μ]` under `HasLocationScore μ ρ` and `MemLp id 2 μ`. -/
theorem HasLocationScore.variance_id_pos {μ : Measure ℝ} {ρ : Lp ℝ 2 μ}
    (hρ : HasLocationScore μ ρ) (h2 : MemLp id 2 μ) :
    0 < ProbabilityTheory.variance id μ := by
  let _ := hρ.isProbabilityMeasure
  rcases (variance_nonneg id μ).eq_or_lt with hv0 | hv_pos
  · exfalso
    set m : ℝ := ∫ y, y ∂μ
    have hvar : ∫ x, (x - m) ^ 2 ∂μ = 0 := by
      have hveq : ProbabilityTheory.variance id μ = ∫ x, (x - m) ^ 2 ∂μ := by
        simpa [m] using variance_eq_integral h2.aemeasurable
      linarith
    have hae_sq : (fun x ↦ (x - m) ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        (h2.sub (memLp_const m)).integrable_sq).mp hvar
    have hcov0 : ∫ x, (x - m) * ρ x ∂μ = 0 := by
      rw [integral_congr_ae (hae_sq.mono fun x hx ↦
        show (x - m) * ρ x = (0 : ℝ) by rw [sq_eq_zero_iff.mp hx, zero_mul]), integral_zero]
    exact zero_ne_one (hcov0.symm.trans (hρ.integral_sub_mean_mul_eq_one h2))
  · exact hv_pos

/-- Exact `L²(μ)` Fisher–Gaussian defect identity: under `HasLocationScore μ ρ` and `MemLp id 2 μ`,
`∫ x, (ρ x - (x - m) / Var[id; μ])² ∂μ = (locationFisherInfo μ).toReal - (Var[id; μ])⁻¹`. -/
theorem HasLocationScore.integral_sub_linear_sq_eq {μ : Measure ℝ} {ρ : Lp ℝ 2 μ}
    (hρ : HasLocationScore μ ρ) (h2 : MemLp id 2 μ) :
    ∫ x, (ρ x - (x - ∫ y, y ∂μ) / ProbabilityTheory.variance id μ) ^ 2 ∂μ =
      (locationFisherInfo μ).toReal - (ProbabilityTheory.variance id μ)⁻¹ := by
  let _ := hρ.isProbabilityMeasure
  set m : ℝ := ∫ y, y ∂μ
  set v : ℝ := ProbabilityTheory.variance id μ
  have hv_ne : v ≠ 0 := (hρ.variance_id_pos h2).ne'
  have hsub_lp : MemLp (fun x ↦ x - m) 2 μ := h2.sub (memLp_const m)
  have hint_ρ2 : Integrable (fun x ↦ ρ x ^ 2) μ := (Lp.memLp ρ).integrable_sq
  have hint_cov : Integrable (fun x ↦ (x - m) * ρ x) μ := hsub_lp.integrable_mul (Lp.memLp ρ)
  have hint_xm2 : Integrable (fun x ↦ (x - m) ^ 2) μ := hsub_lp.integrable_sq
  have hint_12 : Integrable (fun x ↦ ρ x ^ 2 - 2 * v⁻¹ * ((x - m) * ρ x)) μ :=
    hint_ρ2.sub (hint_cov.const_mul (2 * v⁻¹))
  simp_rw [show ∀ x : ℝ, (ρ x - (x - m) / v) ^ 2 =
      (ρ x ^ 2 - 2 * v⁻¹ * ((x - m) * ρ x)) + v⁻¹ ^ 2 * (x - m) ^ 2 from fun x ↦ by
    field_simp [hv_ne]; ring]
  rw [integral_add hint_12 (hint_xm2.const_mul (v⁻¹ ^ 2)),
    integral_sub hint_ρ2 (hint_cov.const_mul (2 * v⁻¹)), integral_const_mul, integral_const_mul,
    ← hρ.toReal_locationFisherInfo_eq_integral_sq, hρ.integral_sub_mean_mul_eq_one h2,
    show ∫ x, (x - m) ^ 2 ∂μ = v by simpa [m, v] using (variance_eq_integral h2.aemeasurable).symm]
  field_simp [hv_ne]; ring

/-- Nonparametric location Cramér–Rao inequality: under `HasLocationScore μ ρ` and `MemLp id 2 μ`,
`1 ≤ (locationFisherInfo μ).toReal * Var[id; μ]`. -/
theorem HasLocationScore.one_le_locationFisherInfo_mul_variance {μ : Measure ℝ} {ρ : Lp ℝ 2 μ}
    (hρ : HasLocationScore μ ρ) (h2 : MemLp id 2 μ) :
    1 ≤ (locationFisherInfo μ).toReal * ProbabilityTheory.variance id μ := by
  have hv_pos := hρ.variance_id_pos h2
  have hnn : 0 ≤ (locationFisherInfo μ).toReal - (ProbabilityTheory.variance id μ)⁻¹ :=
    hρ.integral_sub_linear_sq_eq h2 ▸ integral_nonneg fun _ ↦ sq_nonneg _
  simpa [inv_mul_cancel₀ hv_pos.ne'] using mul_le_mul_of_nonneg_right (sub_nonneg.mp hnn) hv_pos.le

private lemma eq_gaussianReal_of_ae_sub_eq_mul_score {μ : Measure ℝ} {ρ : Lp ℝ 2 μ}
    (hρ : HasLocationScore μ ρ) {m v : ℝ} (hv_pos : 0 < v)
    (hsub_int : Integrable (fun x ↦ |x - m|) μ) (hae_xm : ∀ᵐ x ∂μ, x - m = v * ρ x) :
    μ = ProbabilityTheory.gaussianReal m v.toNNReal := by
  let _ := hρ.isProbabilityMeasure
  let F : ℝ → ℝ → ℂ := fun t x ↦ Complex.exp (Complex.I * (t : ℂ) * ((x - m : ℝ) : ℂ))
  let F' : ℝ → ℝ → ℂ := fun t x ↦ Complex.I * ((x - m : ℝ) : ℂ) * F t x
  let Φ : ℝ → ℂ := fun t ↦ ∫ x, F t x ∂μ
  have hF_norm (t x : ℝ) : ‖F t x‖ = 1 := by
    dsimp only [F]; rw [show Complex.I * (t : ℂ) * ((x - m : ℝ) : ℂ) =
      (((t * (x - m) : ℝ) : ℂ) * Complex.I) by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hΦ_deriv (t₀ : ℝ) : HasDerivAt Φ (-(v : ℂ) * (t₀ : ℂ) * Φ t₀) t₀ := by
    have hF_cont (t : ℝ) : Continuous (F t) := by dsimp only [F]; fun_prop
    have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (x₀ := t₀) (s := Set.univ) (bound := fun x ↦ |x - m|) (μ := μ)
      Filter.univ_mem (Eventually.of_forall fun t ↦ (hF_cont t).aestronglyMeasurable)
      (Integrable.of_bound (hF_cont t₀).aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ (hF_norm t₀ x).le))
      (by dsimp only [F', F]; fun_prop : Continuous (F' t₀)).aestronglyMeasurable
      (ae_of_all _ fun x t _ ↦ by
        dsimp only [F']; rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, hF_norm t x, mul_one]) hsub_int
      (ae_of_all _ fun x t _ ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ) * ((x - m : ℝ) : ℂ))
            (Complex.I * ((x - m : ℝ) : ℂ)) t :=
          (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).mul_const
            ((x - m : ℝ) : ℂ)).congr_deriv (by simp)
        simpa only [F, F', mul_comm (F t x)] using hlin.cexp)
    have hint_eq : ∫ x, F' t₀ x ∂μ = -(v : ℂ) * (t₀ : ℂ) * Φ t₀ := by
      rw [integral_congr_ae (hae_xm.mono fun x hx ↦
        show F' t₀ x = (Complex.I * (v : ℂ)) * ((ρ x : ℂ) * F t₀ x) by
          dsimp only [F']; rw [hx]; push_cast; ring), integral_const_mul]
      dsimp only [F, Φ]; rw [integral_score_mul_cexp_sub hρ t₀ m]
      linear_combination (v : ℂ) * (t₀ : ℂ) *
        (∫ x, Complex.exp (Complex.I * (t₀ : ℂ) * ((x - m : ℝ) : ℂ)) ∂μ) * Complex.I_mul_I
    exact hint_eq ▸ hparam.2
  let Ψ : ℝ → ℂ := fun t ↦ ((Real.exp (v * t ^ 2 / 2) : ℝ) : ℂ) * Φ t
  have hΨ_deriv (t : ℝ) : HasDerivAt Ψ 0 t := by
    have hquad : HasDerivAt (fun s : ℝ ↦ v * s ^ 2 / 2) (v * t) t :=
      ((((hasDerivAt_id t).pow 2).const_mul v).div_const 2).congr_deriv (by simp; ring)
    have hexp_c : HasDerivAt (fun s : ℝ ↦ ((Real.exp (v * s ^ 2 / 2) : ℝ) : ℂ))
        (((v * t * Real.exp (v * t ^ 2 / 2) : ℝ) : ℂ)) t :=
      ((Complex.ofRealCLM.hasDerivAt (x := Real.exp (v * t ^ 2 / 2))).scomp t
        hquad.exp : HasDerivAt (fun s : ℝ ↦ ((Real.exp (v * s ^ 2 / 2) : ℝ) : ℂ)) _ t).congr_deriv
        (by simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, Complex.real_smul, mul_one]
            push_cast; ring)
    exact (hexp_c.mul (hΦ_deriv t)).congr_deriv (by push_cast; ring)
  have hΨ_const (t : ℝ) : Ψ t = 1 :=
    (is_const_of_deriv_eq_zero (fun s ↦ (hΨ_deriv s).differentiableAt)
      (fun s ↦ (hΨ_deriv s).deriv) t 0).trans (by dsimp only [Ψ, Φ, F]; simp [probReal_univ])
  have hΦ_eq (t : ℝ) : Φ t = Complex.exp (-(v : ℂ) * (t : ℂ) ^ 2 / 2) := by
    have h1 := congrArg (fun z : ℂ ↦ ((Real.exp (-(v * t ^ 2 / 2)) : ℝ) : ℂ) * z) (hΨ_const t)
    dsimp only [Ψ] at h1
    rw [mul_one, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, Complex.ofReal_one, one_mul] at h1
    rw [h1, Complex.ofReal_exp]; congr 1; push_cast; ring
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply_real, charFun_gaussianReal, show (fun x : ℝ ↦
      Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) = fun x : ℝ ↦
      Complex.exp ((t : ℂ) * (m : ℂ) * Complex.I) * F t x from funext fun x ↦ by
    dsimp only [F]; rw [← Complex.exp_add]; congr 1; push_cast; ring,
    integral_const_mul, show (∫ x, F t x ∂μ) = Φ t from rfl, hΦ_eq t, ← Complex.exp_add]
  congr 1; rw [Real.coe_toNNReal v hv_pos.le]; ring

/-- **Stein's Gaussian rigidity theorem** (equality in the location Cramér–Rao inequality): under
`HasLocationScore μ ρ` and `MemLp id 2 μ`, `(locationFisherInfo μ).toReal * Var[id; μ] = 1` holds
if and only if `μ = gaussianReal (∫ x, x ∂μ) v` for some `v ≠ 0`. -/
theorem HasLocationScore.locationFisherInfo_mul_variance_eq_one_iff {μ : Measure ℝ}
    {ρ : Lp ℝ 2 μ} (hρ : HasLocationScore μ ρ) (h2 : MemLp id 2 μ) :
    (locationFisherInfo μ).toReal * ProbabilityTheory.variance id μ = 1 ↔
      ∃ v : ℝ≥0, v ≠ 0 ∧ μ = ProbabilityTheory.gaussianReal (∫ x, x ∂μ) v := by
  constructor
  · intro heq
    let _ := hρ.isProbabilityMeasure
    set m : ℝ := ∫ x, x ∂μ
    set v : ℝ := ProbabilityTheory.variance id μ
    have hv_pos : 0 < v := hρ.variance_id_pos h2
    have hv_ne : v ≠ 0 := hv_pos.ne'
    have hsub_lp : MemLp (fun x ↦ x - m) 2 μ := h2.sub (memLp_const m)
    have hdef_zero : ∫ x, (ρ x - (x - m) / v) ^ 2 ∂μ = 0 := by
      rw [hρ.integral_sub_linear_sq_eq h2]
      have hJ_eq : (locationFisherInfo μ).toReal = v⁻¹ := by field_simp [hv_ne] at heq ⊢; linarith
      linarith
    have hlin_lp : MemLp (fun x ↦ (x - m) / v) 2 μ :=
      (hsub_lp.const_mul v⁻¹).congr_norm (by fun_prop)
        (ae_of_all _ fun x ↦ by rw [div_eq_inv_mul])
    refine ⟨v.toNNReal, Real.toNNReal_pos.mpr hv_pos |>.ne',
      eq_gaussianReal_of_ae_sub_eq_mul_score hρ hv_pos
        ((hsub_lp.integrable one_le_two).norm.congr (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)) ?_⟩
    exact ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      ((Lp.memLp ρ).sub hlin_lp).integrable_sq).mp hdef_zero).mono fun x hx ↦ by
        rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hx), mul_div_cancel₀ _ hv_ne]
  · rintro ⟨v, hv, hμ⟩
    rw [congrArg locationFisherInfo hμ, congrArg (ProbabilityTheory.variance id) hμ,
      locationFisherInfo_gaussianReal, variance_id_gaussianReal, ENNReal.toReal_inv]
    simp [NNReal.coe_ne_zero.mpr hv]

end CramerRaoAndRigidity

section Witnesses

/-- Symmetric bimodal Gaussian mixture `(1/2) • N(-1, 1) + (1/2) • N(1, 1)` on `ℝ`, serving as an
explicit smooth probability measure with finite Fisher information and strict Cramér–Rao bound. -/
noncomputable def bimodalGaussianMixture : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • gaussianReal (-1) 1 + (1 / 2 : ℝ≥0∞) • gaussianReal 1 1

/-- Definitional unfolding of `bimodalGaussianMixture`. -/
lemma bimodalGaussianMixture_def : bimodalGaussianMixture =
    (1 / 2 : ℝ≥0∞) • gaussianReal (-1) 1 + (1 / 2 : ℝ≥0∞) • gaussianReal 1 1 := by rfl

private lemma bimodalGaussianMixture_eq_withDensity :
    bimodalGaussianMixture = volume.withDensity (fun x ↦
      ENNReal.ofReal (2⁻¹ * gaussianPDFReal (-1) 1 x + 2⁻¹ * gaussianPDFReal 1 1 x)) := by
  rw [bimodalGaussianMixture_def, gaussianReal_of_var_ne_zero (-1) one_ne_zero,
    gaussianReal_of_var_ne_zero 1 one_ne_zero, ← withDensity_smul' (1 / 2 : ℝ≥0∞) _ (by simp),
    ← withDensity_smul' (1 / 2 : ℝ≥0∞) _ (by simp)]
  refine (withDensity_add_left (measurable_const.mul (measurable_gaussianPDF (-1) 1)) _).symm.trans
    (withDensity_congr_ae (ae_of_all _ fun x ↦ ?_))
  simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, gaussianPDF]
  rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) by
        rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _))
      (mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _))]

/-- `bimodalGaussianMixture` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_bimodalGaussianMixture :
    IsProbabilityMeasure bimodalGaussianMixture := ⟨by
  rw [bimodalGaussianMixture_def]
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]; exact ENNReal.add_halves 1⟩

/-- `bimodalGaussianMixture` has finite second moment (`MemLp id 2`). -/
theorem memLp_id_two_bimodalGaussianMixture : MemLp id 2 bimodalGaussianMixture := by
  rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id, bimodalGaussianMixture_def]
  exact ((TauCeti.integrable_pow_gaussianReal (-1) 1 2).smul_measure (by simp)).add_measure
    ((TauCeti.integrable_pow_gaussianReal 1 1 2).smul_measure (by simp))

private lemma integrable_gaussianPDFReal_smul (m : ℝ) {g : ℝ → ℝ}
    (hg : Integrable g (gaussianReal m 1)) :
    Integrable (fun x ↦ gaussianPDFReal m 1 x • g x) volume :=
  (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := m) (v := 1) one_ne_zero).mp hg

/-- `bimodalGaussianMixture` admits a Stein location score in `L²(bimodalGaussianMixture)`. -/
theorem exists_hasLocationScore_bimodalGaussianMixture :
    ∃ ρ : Lp ℝ 2 bimodalGaussianMixture, HasLocationScore bimodalGaussianMixture ρ := by
  let f : ℝ → ℝ := fun x ↦ 2⁻¹ * gaussianPDFReal (-1) 1 x + 2⁻¹ * gaussianPDFReal 1 1 x
  let f' : ℝ → ℝ := fun x ↦ 2⁻¹ * (-(x - (-1)) / (1 : ℝ≥0) * gaussianPDFReal (-1) 1 x) +
    2⁻¹ * (-(x - 1) / (1 : ℝ≥0) * gaussianPDFReal 1 1 x)
  have hf_hd (x : ℝ) : HasDerivAt f (f' x) x :=
    ((TauCeti.Probability.hasDerivAt_gaussianPDFReal (-1) 1 x).const_mul (2⁻¹ : ℝ)).add
      ((TauCeti.Probability.hasDerivAt_gaussianPDFReal 1 1 x).const_mul (2⁻¹ : ℝ))
  have hf_diff : Differentiable ℝ f := fun x ↦ (hf_hd x).differentiableAt
  have hf_der : deriv f = f' := funext fun x ↦ (hf_hd x).deriv
  have hf_nn (x : ℝ) : 0 ≤ f x := add_nonneg (mul_nonneg (by positivity)
    (gaussianPDFReal_nonneg _ _ _)) (mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _))
  have hint_g (m : ℝ) : Integrable (gaussianPDFReal m 1) volume := by
    simpa using integrable_gaussianPDFReal_smul m (integrable_const (1 : ℝ))
  have hf_mass : ∫ x, f x = 1 := by
    dsimp only [f]; rw [integral_add ((hint_g (-1)).const_mul _) ((hint_g 1).const_mul _),
      integral_const_mul, integral_const_mul, integral_gaussianPDFReal_eq_one (-1) one_ne_zero,
      integral_gaussianPDFReal_eq_one 1 one_ne_zero]; norm_num
  have hlin_int (m : ℝ) := integrable_gaussianPDFReal_smul m
    ((((TauCeti.integrable_pow_gaussianReal m 1 1).congr
      (ae_of_all _ fun x ↦ pow_one x)).sub (integrable_const m)).neg.div_const 1)
  have hf'_int : Integrable (deriv f) volume := hf_der ▸
    (((hlin_int (-1)).const_mul 2⁻¹).add ((hlin_int 1).const_mul 2⁻¹)).congr (ae_of_all _ fun x ↦ by
      dsimp only [f', Pi.add_apply]; simp only [Pi.sub_apply, Pi.neg_apply, NNReal.coe_one,
        smul_eq_mul]; ring)
  have hsq_int (m : ℝ) : Integrable (fun x ↦ gaussianPDFReal m 1 x • (x - m) ^ 2) volume :=
    integrable_gaussianPDFReal_smul m
      ((((TauCeti.integrable_pow_gaussianReal m 1 2).sub
        ((TauCeti.integrable_pow_gaussianReal m 1 1).const_mul (2 * m))).add
          (integrable_const (m ^ 2))).congr
          (ae_of_all _ fun x ↦ by dsimp only [Pi.add_apply, Pi.sub_apply]; ring))
  have hJ_int : Integrable (fun x ↦ (deriv f x) ^ 2 / f x) volume :=
    ((((hsq_int (-1)).const_mul 2⁻¹).add ((hsq_int 1).const_mul 2⁻¹)).mono'
      (((measurable_deriv f).pow_const 2).div hf_diff.continuous.measurable).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        have hp₁ : 0 < 2⁻¹ * gaussianPDFReal (-1) 1 x :=
          mul_pos (by positivity) (gaussianPDFReal_pos (-1) 1 x one_ne_zero)
        have hp₂ : 0 < 2⁻¹ * gaussianPDFReal 1 1 x :=
          mul_pos (by positivity) (gaussianPDFReal_pos 1 1 x one_ne_zero)
        have hfx_pos : 0 < f x := add_pos hp₁ hp₂
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hfx_pos.le), hf_der, div_le_iff₀ hfx_pos]
        set p₁ := 2⁻¹ * gaussianPDFReal (-1) 1 x; set p₂ := 2⁻¹ * gaussianPDFReal 1 1 x
        rw [show f' x = -(x + 1) * p₁ + -(x - 1) * p₂ by dsimp only [f', p₁, p₂]; simp; ring,
          show f x = p₁ + p₂ from rfl]; dsimp only [Pi.add_apply, smul_eq_mul]
        rw [show 2⁻¹ * (gaussianPDFReal (-1) 1 x * (x - -1) ^ 2) +
            2⁻¹ * (gaussianPDFReal 1 1 x * (x - 1) ^ 2) =
            (x + 1) ^ 2 * p₁ + (x - 1) ^ 2 * p₂ by dsimp only [p₁, p₂]; ring]
        have hdiff : ((x + 1) ^ 2 * p₁ + (x - 1) ^ 2 * p₂) * (p₁ + p₂) -
            (-(x + 1) * p₁ + -(x - 1) * p₂) ^ 2 = p₁ * p₂ * ((x + 1) - (x - 1)) ^ 2 := by ring
        linarith [mul_nonneg (mul_nonneg hp₁.le hp₂.le) (sq_nonneg ((x + 1) - (x - 1)))]))
  exact bimodalGaussianMixture_eq_withDensity.symm ▸
    ⟨_, hasLocationScore_withDensity_of_differentiable hf_diff hf_nn hf_mass hf'_int hJ_int⟩

/-- `bimodalGaussianMixture` has finite location Fisher information. -/
theorem locationFisherInfo_bimodalGaussianMixture_ne_top :
    locationFisherInfo bimodalGaussianMixture ≠ ∞ :=
  locationFisherInfo_ne_top_iff.mpr exists_hasLocationScore_bimodalGaussianMixture

/-- Strict location Cramér–Rao inequality for `bimodalGaussianMixture`:
`1 < (locationFisherInfo bimodalGaussianMixture).toReal * Var[id; bimodalGaussianMixture]`. -/
theorem one_lt_locationFisherInfo_mul_variance_bimodalGaussianMixture :
    1 < (locationFisherInfo bimodalGaussianMixture).toReal *
      ProbabilityTheory.variance id bimodalGaussianMixture := by
  obtain ⟨ρ, hρ⟩ := exists_hasLocationScore_bimodalGaussianMixture
  have h2 := memLp_id_two_bimodalGaussianMixture
  refine lt_of_le_of_ne (hρ.one_le_locationFisherInfo_mul_variance h2) fun heq ↦ ?_
  obtain ⟨v, _, hgauss⟩ := (hρ.locationFisherInfo_mul_variance_eq_one_iff h2).mp heq.symm
  have hcf := congrFun (congrArg charFun hgauss) (Real.pi / 2)
  have hcf_rhs : charFun (gaussianReal (∫ x, x ∂bimodalGaussianMixture) v) (Real.pi / 2) ≠ 0 := by
    rw [charFun_gaussianReal]; exact Complex.exp_ne_zero _
  have hcf_lhs : charFun bimodalGaussianMixture (Real.pi / 2) = 0 := by
    let g : ℝ → ℂ := fun x ↦ Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * x * Complex.I)
    have hg_bdd (m : ℝ) : Integrable g ((1 / 2 : ℝ≥0∞) • gaussianReal m 1) :=
      (Integrable.of_bound (by dsimp only [g]; fun_prop) 1 (ae_of_all _ fun x ↦ by
        dsimp only [g]; rw [← Complex.ofReal_mul (Real.pi / 2) x,
          Complex.norm_exp_ofReal_mul_I])).smul_measure (by simp)
    rw [charFun_apply_real, bimodalGaussianMixture_def]
    change ∫ x, g x ∂((1 / 2 : ℝ≥0∞) • gaussianReal (-1) 1 + (1 / 2 : ℝ≥0∞) • gaussianReal 1 1) = 0
    rw [integral_add_measure (hg_bdd (-1)) (hg_bdd 1), integral_smul_measure, integral_smul_measure,
      show ∫ x, g x ∂gaussianReal (-1) 1 = charFun (gaussianReal (-1) 1) (Real.pi / 2) from
        (charFun_apply_real _).symm,
      show ∫ x, g x ∂gaussianReal 1 1 = charFun (gaussianReal 1 1) (Real.pi / 2) from
        (charFun_apply_real _).symm, charFun_gaussianReal, charFun_gaussianReal]
    simp only [Complex.real_smul, show ((1 / 2 : ℝ≥0∞).toReal : ℂ) = 2⁻¹ by
      norm_num [ENNReal.toReal_inv]]
    have hexp (s : ℝ) : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * (s : ℂ) * Complex.I -
        (1 : ℝ≥0) * ((Real.pi / 2 : ℝ) : ℂ) ^ 2 / 2) =
      Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) ^ 2 / 2) *
        Complex.exp (((s * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hsum : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * (-1 : ℝ) * Complex.I -
          (1 : ℝ≥0) * ((Real.pi / 2 : ℝ) : ℂ) ^ 2 / 2) +
        Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * (1 : ℝ) * Complex.I -
          (1 : ℝ≥0) * ((Real.pi / 2 : ℝ) : ℂ) ^ 2 / 2) = 0 := by
      rw [hexp (-1), hexp 1, ← mul_add, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
        neg_one_mul, one_mul, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two]
      push_cast; ring
    linear_combination (2⁻¹ : ℂ) * hsum
  exact hcf_rhs (hcf.symm.trans hcf_lhs)

/-- Nontrivial separation witness achieving equality `= 1` in the location Cramér–Rao bound. -/
theorem exists_hasLocationScore_locationFisherInfo_mul_variance_eq_one :
    ∃ (μ : Measure ℝ) (ρ : Lp ℝ 2 μ), HasLocationScore μ ρ ∧ MemLp id 2 μ ∧
      (locationFisherInfo μ).toReal * ProbabilityTheory.variance id μ = 1 :=
  ⟨gaussianReal 0 1, gaussianLocationScore 0 1, hasLocationScore_gaussianReal 0 one_ne_zero,
    memLp_id_gaussianReal' 2 (by norm_num), by simp [variance_id_gaussianReal]⟩

/-- Nontrivial separation witness with finite second moment and `locationFisherInfo μ = ∞`. -/
theorem exists_isProbabilityMeasure_memLp_two_locationFisherInfo_eq_top :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ locationFisherInfo μ = ∞ :=
  ⟨Measure.dirac 0, inferInstance,
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr (integrable_dirac (by simp)),
    locationFisherInfo_dirac 0⟩

/-- Nontrivial separation witness achieving `1 < (locationFisherInfo μ).toReal * Var[id; μ]`. -/
theorem exists_hasLocationScore_one_lt_locationFisherInfo_mul_variance :
    ∃ (μ : Measure ℝ) (ρ : Lp ℝ 2 μ), HasLocationScore μ ρ ∧ MemLp id 2 μ ∧
      locationFisherInfo μ ≠ ∞ ∧
      1 < (locationFisherInfo μ).toReal * ProbabilityTheory.variance id μ := by
  obtain ⟨ρ, hρ⟩ := exists_hasLocationScore_bimodalGaussianMixture
  exact ⟨bimodalGaussianMixture, ρ, hρ, memLp_id_two_bimodalGaussianMixture,
    locationFisherInfo_bimodalGaussianMixture_ne_top,
    one_lt_locationFisherInfo_mul_variance_bimodalGaussianMixture⟩

end Witnesses

end InformationTheory
