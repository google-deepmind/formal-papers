module

public import PaperLib.Analysis.HarmonicAnalysis.CarlesonHunt.Averaging
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import PaperLib.Analysis.HarmonicAnalysis.CarlesonHunt.Interpolation
import TauCeti.Analysis.Fourier.LpSpace

/-!
# The Real-Line Carleson $L^2$ Maximal Theorem and Fourier Inversion Convergence

This module establishes Carleson's $L^2(\mathbb{R})$ maximal inequality and almost-everywhere
convergence of symmetric truncated inverse Fourier integrals on $\mathbb{R}$ under standard Lean
axioms, building
directly on the continuous Carleson operator `CarlesonHunt.carlesonOp` and its strong-type maximal
bound `CarlesonHunt.lintegral_iSup_carlesonOp_le`.

## Main declarations

* `MeasureTheory.symmTruncatedFourierInv`, `MeasureTheory.angularTruncatedFourierInv`:
  symmetric $2\pi$-normalized and angular-frequency truncated Fourier inversion operators on
  $[-R, R]$, together with linearity, interval-integral equivalence
  (`symmTruncatedFourierInv_eq_intervalIntegral`), continuity in both the truncation radius `R`
  (`continuous_symmTruncatedFourierInv_left`, `MemLp.continuous_symmTruncatedFourierInv_left`) and
  spatial variable `x` (`continuous_symmTruncatedFourierInv`), difference representation via
  `CarlesonHunt.carlesonOp` (`symmTruncatedFourierInv_fourier_eq_carlesonOp_sub`), and angular
  scaling bridges (`angularTruncatedFourierInv_eq_symmTruncatedFourierInv`,
  `fourier_neg_div_two_pi_eq_integral`, `angularTruncatedFourierInv_fourier_eq`,
  `charFun_withDensity_ofReal_eq`).
* `MeasureTheory.symmCarlesonMaximal`: the real-line symmetric Carleson maximal operator
  `⨆ R : {r : ℝ // 0 < r}, ‖symmTruncatedFourierInv R.1 g x‖ₑ`, its countable positive-rational
  reduction `symmCarlesonMaximal_eq_iSup_rat`, the $L^p(\mathbb{R})$ Fourier maximal inequality
  `exists_eLpNorm_symmCarlesonMaximal_fourier_le` ($1 < p < \infty$), Carleson's $L^2(\mathbb{R})$
  maximal inequality `exists_eLpNorm_symmCarlesonMaximal_two_le`, weak-type $(2, 2)$ control
  `exists_weakType_symmCarlesonMaximal_two`, and almost-everywhere finiteness
  `ae_symmCarlesonMaximal_lt_top_of_memLp_two`.
* Almost-everywhere Fourier inversion convergence on $L^2(\mathbb{R})$ and
  $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$:
  `ae_tendsto_symmTruncatedFourierInv_of_memLp_two`,
  `ae_tendsto_symmTruncatedFourierInv_fourierInv_of_memLp_two`,
  `ae_tendsto_symmTruncatedFourierInv_lp`,
  `ae_tendsto_symmTruncatedFourierInv`, `ae_tendsto_symmTruncatedFourierInv_nat`,
  `ae_tendsto_angularTruncatedFourierInv_of_memLp_two`,
  `ae_tendsto_angularTruncatedFourierInv_nat_of_memLp_two`,
  `ae_tendsto_angularTruncatedFourierInv`, `ae_tendsto_angularTruncatedFourierInv_nat`,
  real-valued specializations (`ae_tendsto_angularTruncatedFourierInv_ofReal`,
  `ae_tendsto_angularTruncatedFourierInv_nat_ofReal`,
  `ae_tendsto_angularTruncatedFourierInv_re_ofReal`,
  `ae_tendsto_angularTruncatedFourierInv_re_nat_ofReal`), and characteristic-function density
  inversion (`ae_tendsto_angularTruncatedFourierInv_charFun_withDensity`,
  `ae_tendsto_angularTruncatedFourierInv_nat_charFun_withDensity`,
  `ae_tendsto_angularTruncatedFourierInv_re_charFun_withDensity`,
  `ae_tendsto_angularTruncatedFourierInv_re_nat_charFun_withDensity`).
* Non-vacuity and sharpness witnesses:
  `integrable_indicator_Icc_neg_one_one`, `memLp_two_indicator_Icc_neg_one_one`,
  `not_integrable_fourier_indicator_Icc_neg_one_one`,
  `not_integrable_angularFourier_indicator_Icc_neg_one_one`,
  `ae_tendsto_symmTruncatedFourierInv_indicator_Icc_neg_one_one`,
  `ae_tendsto_angularTruncatedFourierInv_indicator_Icc_neg_one_one`,
  `not_memLp_two_const_one_real`, `symmCarlesonMaximal_const_one_zero_eq_top`.

## References

* Balázs Bárány, Michał Rams, *Smoothness of random self-similar measures on the line and the
  existence of interior points*, arXiv:2412.06008 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal FourierTransform NNReal Real SchwartzMap Topology

namespace MeasureTheory

/-! ### 1. Symmetric $2\pi$-Normalized and Angular-Frequency Truncated Fourier Inversion -/

section TruncatedOperators

/-- The symmetric $2\pi$-normalized truncated inverse Fourier integral on $[-R, R]$:
`symmTruncatedFourierInv R g x = ∫ ξ in Set.Icc (-R) R, exp(2π i ξ x) g(ξ)`. -/
def symmTruncatedFourierInv (R : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ ξ in Set.Icc (-R) R, Complex.exp (↑(2 * Real.pi * ξ * x) * Complex.I) * g ξ

/-- Definitional unfolding of `MeasureTheory.symmTruncatedFourierInv`. -/
theorem symmTruncatedFourierInv_def (R : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    symmTruncatedFourierInv R g x =
      ∫ ξ in Set.Icc (-R) R, Complex.exp (↑(2 * Real.pi * ξ * x) * Complex.I) * g ξ := by
  unfold symmTruncatedFourierInv; rfl

@[simp, grind =]
theorem symmTruncatedFourierInv_zero_right (R : ℝ) (x : ℝ) :
    symmTruncatedFourierInv R 0 x = 0 := by
  simp [symmTruncatedFourierInv_def]

@[simp, grind =]
theorem symmTruncatedFourierInv_zero_left (g : ℝ → ℂ) (x : ℝ) :
    symmTruncatedFourierInv 0 g x = 0 := by
  rw [symmTruncatedFourierInv_def, neg_zero, Set.Icc_self,
    Measure.restrict_singleton, Real.volume_singleton, zero_smul, integral_zero_measure]

/-- For `R ≤ 0`, the symmetric truncation interval `[-R, R]` has Lebesgue measure zero, so
`symmTruncatedFourierInv R g x = 0`. -/
theorem symmTruncatedFourierInv_of_nonpos {R : ℝ} (hR : R ≤ 0) (g : ℝ → ℂ) (x : ℝ) :
    symmTruncatedFourierInv R g x = 0 := by
  rcases hR.lt_or_eq with hlt | rfl
  · rw [symmTruncatedFourierInv_def, Set.Icc_eq_empty (by linarith : ¬ -R ≤ R),
      Measure.restrict_empty, integral_zero_measure]
  · exact symmTruncatedFourierInv_zero_left g x

@[simp, grind =]
theorem symmTruncatedFourierInv_const_smul (R : ℝ) (c : ℂ) (g : ℝ → ℂ) (x : ℝ) :
    symmTruncatedFourierInv R (c • g) x = c * symmTruncatedFourierInv R g x := by
  simp only [symmTruncatedFourierInv_def, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)

/-- Complex scalar homogeneity of `symmTruncatedFourierInv` under pointwise multiplication. -/
theorem symmTruncatedFourierInv_const_mul (R : ℝ) (c : ℂ) (g : ℝ → ℂ) (x : ℝ) :
    symmTruncatedFourierInv R (fun ξ ↦ c * g ξ) x = c * symmTruncatedFourierInv R g x :=
  symmTruncatedFourierInv_const_smul R c g x

@[simp, grind =]
theorem symmTruncatedFourierInv_neg_right (R : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    symmTruncatedFourierInv R (-g) x = -symmTruncatedFourierInv R g x := by
  simpa using symmTruncatedFourierInv_const_smul R (-1 : ℂ) g x

/-- Almost-everywhere congruence of `symmTruncatedFourierInv`. -/
theorem symmTruncatedFourierInv_congr_ae (R : ℝ) {g₁ g₂ : ℝ → ℂ}
    (h : g₁ =ᵐ[volume] g₂) (x : ℝ) :
    symmTruncatedFourierInv R g₁ x = symmTruncatedFourierInv R g₂ x := by
  rw [symmTruncatedFourierInv_def, symmTruncatedFourierInv_def]
  refine setIntegral_congr_ae measurableSet_Icc ?_
  filter_upwards [h] with ξ hξ _
  rw [hξ]

private lemma integrable_exp_two_pi_mul {μ : Measure ℝ} (x : ℝ) {g : ℝ → ℂ}
    (hg : Integrable g μ) :
    Integrable (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * ξ * x) * Complex.I) * g ξ) μ := by
  refine hg.norm.mono' ?_ (.of_forall fun ξ ↦ ?_)
  · exact ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (by fun_prop)).mul
        continuous_const)).aestronglyMeasurable).mul hg.aestronglyMeasurable
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Additivity of `symmTruncatedFourierInv` for locally integrable functions on `ℝ`. -/
theorem symmTruncatedFourierInv_add (R : ℝ) {g₁ g₂ : ℝ → ℂ}
    (hg₁ : LocallyIntegrable g₁ volume) (hg₂ : LocallyIntegrable g₂ volume) (x : ℝ) :
    symmTruncatedFourierInv R (g₁ + g₂) x =
      symmTruncatedFourierInv R g₁ x + symmTruncatedFourierInv R g₂ x := by
  rw [symmTruncatedFourierInv_def, symmTruncatedFourierInv_def, symmTruncatedFourierInv_def,
    ← integral_add (integrable_exp_two_pi_mul x (hg₁.integrableOn_isCompact isCompact_Icc))
      (integrable_exp_two_pi_mul x (hg₂.integrableOn_isCompact isCompact_Icc))]
  exact integral_congr_ae (.of_forall fun ξ ↦ by dsimp only [Pi.add_apply]; ring)

/-- Subtractivity of `symmTruncatedFourierInv` for locally integrable functions on `ℝ`. -/
theorem symmTruncatedFourierInv_sub (R : ℝ) {g₁ g₂ : ℝ → ℂ}
    (hg₁ : LocallyIntegrable g₁ volume) (hg₂ : LocallyIntegrable g₂ volume) (x : ℝ) :
    symmTruncatedFourierInv R (g₁ - g₂) x =
      symmTruncatedFourierInv R g₁ x - symmTruncatedFourierInv R g₂ x := by
  rw [sub_eq_add_neg, symmTruncatedFourierInv_add R hg₁ hg₂.neg,
    symmTruncatedFourierInv_neg_right, ← sub_eq_add_neg]

/-- For `0 ≤ R`, `symmTruncatedFourierInv R g x` coincides with the oriented interval integral over
`-R..R`. -/
theorem symmTruncatedFourierInv_eq_intervalIntegral {R : ℝ} (hR : 0 ≤ R) (g : ℝ → ℂ) (x : ℝ) :
    symmTruncatedFourierInv R g x =
      ∫ ξ in -R..R, Complex.exp (↑(2 * Real.pi * ξ * x) * Complex.I) * g ξ := by
  rw [symmTruncatedFourierInv_def, intervalIntegral.integral_of_le (by linarith),
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- Continuity of `R ↦ symmTruncatedFourierInv R g x` on `ℝ` whenever `g` is locally integrable. -/
theorem continuous_symmTruncatedFourierInv_left {g : ℝ → ℂ}
    (hg : LocallyIntegrable g volume) (x : ℝ) :
    Continuous (fun R : ℝ ↦ symmTruncatedFourierInv R g x) := by
  let h : ℝ → ℂ := fun ξ ↦ Complex.exp (↑(2 * Real.pi * ξ * x) * Complex.I) * g ξ
  have hh_int : ∀ a b : ℝ, IntervalIntegrable h volume a b := fun a b ↦ by
    rw [intervalIntegrable_iff]
    exact integrable_exp_two_pi_mul x
      ((hg.integrableOn_isCompact isCompact_uIcc).mono_set Set.uIoc_subset_uIcc)
  have hprim : Continuous (fun b : ℝ ↦ ∫ ξ in (0 : ℝ)..b, h ξ) :=
    intervalIntegral.continuous_primitive hh_int 0
  have heq : (fun R : ℝ ↦ symmTruncatedFourierInv R g x) =
      fun R : ℝ ↦ (∫ ξ in (0 : ℝ)..max R 0, h ξ) - (∫ ξ in (0 : ℝ)..(-(max R 0)), h ξ) := by
    ext R
    by_cases hR : 0 ≤ R
    · rw [max_eq_left hR, symmTruncatedFourierInv_eq_intervalIntegral hR]
      change ∫ ξ in -R..R, h ξ = (∫ ξ in (0 : ℝ)..R, h ξ) - ∫ ξ in (0 : ℝ)..-R, h ξ
      rw [← intervalIntegral.integral_add_adjacent_intervals (hh_int (-R) 0) (hh_int 0 R),
        intervalIntegral.integral_symm 0 (-R)]
      abel
    · have hle : R ≤ 0 := le_of_not_ge hR
      rw [max_eq_right hle, symmTruncatedFourierInv_of_nonpos hle, neg_zero, sub_self]
  rw [heq]
  exact (hprim.comp (continuous_id.max continuous_const)).sub
    (hprim.comp (continuous_id.max continuous_const).neg)

/-- Continuity of `R ↦ symmTruncatedFourierInv R g x` for any `g ∈ L^p(ℝ)` (`1 ≤ p`), and in
particular for any `g ∈ L^2(ℝ)`. -/
theorem MemLp.continuous_symmTruncatedFourierInv_left {p : ℝ≥0∞} {g : ℝ → ℂ}
    (hg : MemLp g p volume) (hp : 1 ≤ p) (x : ℝ) :
    Continuous (fun R : ℝ ↦ symmTruncatedFourierInv R g x) :=
  MeasureTheory.continuous_symmTruncatedFourierInv_left (hg.locallyIntegrable hp) x

/-- Spatial continuity of `x ↦ symmTruncatedFourierInv R g x` on `ℝ` for every `R : ℝ` and every
`g : ℝ → ℂ`. -/
@[fun_prop]
theorem continuous_symmTruncatedFourierInv (R : ℝ) (g : ℝ → ℂ) :
    Continuous (symmTruncatedFourierInv R g) := by
  by_cases hg : IntegrableOn g (Set.Icc (-R) R) volume
  · have heq : symmTruncatedFourierInv R g = fun x : ℝ ↦
        ∫ ξ : ℝ, (Set.Icc (-R) R).indicator
          (fun ξ ↦ Complex.exp (↑(2 * Real.pi * ξ * x) * Complex.I) * g ξ) ξ := by
      ext x
      rw [symmTruncatedFourierInv_def, ← integral_indicator measurableSet_Icc]
    rw [heq]
    refine continuous_of_dominated (bound := (Set.Icc (-R) R).indicator (fun ξ ↦ ‖g ξ‖))
      ?_ ?_ ((integrable_indicator_iff measurableSet_Icc).mpr hg.norm) ?_
    · intro x
      exact ((integrable_indicator_iff measurableSet_Icc).mpr
        (integrable_exp_two_pi_mul x hg)).aestronglyMeasurable
    · intro x
      refine .of_forall fun ξ ↦ ?_
      by_cases hξ : ξ ∈ Set.Icc (-R) R
      · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ,
          norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, norm_zero]
    · refine .of_forall fun ξ ↦ ?_
      by_cases hξ : ξ ∈ Set.Icc (-R) R
      · simp_rw [Set.indicator_of_mem hξ]
        exact (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)).mul
          continuous_const
      · simp_rw [Set.indicator_of_notMem hξ]
        exact continuous_const
  · have hzero : symmTruncatedFourierInv R g = 0 := by
      ext x
      rw [Pi.zero_apply, symmTruncatedFourierInv_def]
      refine integral_undef fun hint ↦ hg ?_
      have hback : IntegrableOn
          (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * ξ * (-x)) * Complex.I) *
            (Complex.exp (↑(2 * Real.pi * ξ * x) * Complex.I) * g ξ))
          (Set.Icc (-R) R) volume :=
        integrable_exp_two_pi_mul (-x) hint
      refine hback.congr_fun (fun ξ _ ↦ ?_) measurableSet_Icc
      dsimp only
      rw [← mul_assoc, ← Complex.exp_add]
      have h0 : ↑(2 * Real.pi * ξ * (-x)) * Complex.I +
          ↑(2 * Real.pi * ξ * x) * Complex.I = 0 := by
        push_cast; ring
      rw [h0, Complex.exp_zero, one_mul]
    rw [hzero]
    exact continuous_const

/-- Representation of `symmTruncatedFourierInv R (𝓕 f)` as the difference of two half-line Carleson
operators `CarlesonHunt.carlesonOp` whenever `0 ≤ R` and `𝓕 f ∈ L¹(ℝ)`. -/
theorem symmTruncatedFourierInv_fourier_eq_carlesonOp_sub {R : ℝ} (hR : 0 ≤ R) {f : ℝ → ℂ}
    (hf : Integrable (𝓕 f) volume) (x : ℝ) :
    symmTruncatedFourierInv R (𝓕 f) x =
      CarlesonHunt.carlesonOp R f x - CarlesonHunt.carlesonOp (-R) f x := by
  let h : ℝ → ℂ := fun ξ ↦ Complex.exp (↑(2 * Real.pi * ξ * x) * Complex.I) * 𝓕 f ξ
  have hh : Integrable h volume := integrable_exp_two_pi_mul x hf
  have hunion : Set.Iic (-R) ∪ Set.Ioc (-R) R = Set.Iic R :=
    Set.Iic_union_Ioc_eq_Iic (by linarith)
  have hdisj : Disjoint (Set.Iic (-R)) (Set.Ioc (-R) R) :=
    Set.disjoint_iff.mpr fun ξ ⟨h1, h2⟩ ↦ not_lt_of_ge h1 h2.1
  have hsplit : ∫ ξ in Set.Iic R, h ξ =
      (∫ ξ in Set.Iic (-R), h ξ) + ∫ ξ in Set.Ioc (-R) R, h ξ := by
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hh.integrableOn hh.integrableOn]
  rw [CarlesonHunt.carlesonOp_def, CarlesonHunt.carlesonOp_def, symmTruncatedFourierInv_def,
    ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  change ∫ ξ in Set.Ioc (-R) R, h ξ = (∫ ξ in Set.Iic R, h ξ) - ∫ ξ in Set.Iic (-R), h ξ
  rw [hsplit, add_sub_cancel_left]

/-- Dominated convergence of `symmTruncatedFourierInv R g x` to `𝓕⁻ g x` as `R → ∞` for every
`g ∈ L¹(ℝ)` and every `x : ℝ`. -/
theorem tendsto_symmTruncatedFourierInv_of_integrable {g : ℝ → ℂ} (hg : Integrable g volume)
    (x : ℝ) :
    Tendsto (fun R : ℝ ↦ symmTruncatedFourierInv R g x) atTop (𝓝 (𝓕⁻ g x)) := by
  let h : ℝ → ℂ := fun ξ ↦ Complex.exp (↑(2 * Real.pi * ξ * x) * Complex.I) * g ξ
  have hh : Integrable h volume := integrable_exp_two_pi_mul x hg
  have hfinv : 𝓕⁻ g x = ∫ ξ : ℝ, h ξ := by
    rw [Real.fourierInv_eq']
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp only [h, RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm x ξ, mul_assoc]
  have hind : (fun R : ℝ ↦ symmTruncatedFourierInv R g x) =
      fun R : ℝ ↦ ∫ ξ : ℝ, (Set.Icc (-R) R).indicator h ξ := by
    ext R
    rw [symmTruncatedFourierInv_def, ← integral_indicator measurableSet_Icc]
  rw [hfinv, hind]
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ ‖h ξ‖) ?_ ?_ hh.norm ?_
  · exact .of_forall fun R ↦ hh.aestronglyMeasurable.indicator measurableSet_Icc
  · exact .of_forall fun R ↦ .of_forall fun ξ ↦ norm_indicator_le_norm_self h ξ
  · refine .of_forall fun ξ ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [Ici_mem_atTop |ξ|] with R hR
    exact (Set.indicator_of_mem (abs_le.mp hR) h).symm

/-- Pointwise convergence everywhere on `ℝ` of `symmTruncatedFourierInv R (𝓕 φ) x` to `φ x` for
every Schwartz function `φ : 𝓢(ℝ, ℂ)`. -/
theorem tendsto_symmTruncatedFourierInv_schwartz (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    Tendsto (fun R : ℝ ↦ symmTruncatedFourierInv R (𝓕 (φ : ℝ → ℂ)) x) atTop (𝓝 (φ x)) := by
  have hhat_int : Integrable (𝓕 (φ : ℝ → ℂ)) volume := (𝓕 φ).integrable
  have hinv := congr_fun (φ.continuous.fourierInv_fourier_eq φ.integrable hhat_int) x
  simpa only [hinv] using tendsto_symmTruncatedFourierInv_of_integrable hhat_int x

/-- The symmetric angular-frequency truncated inverse Fourier integral on `[-R, R]`:
`angularTruncatedFourierInv R φ x = (2π)⁻¹ * ∫ ξ in -R..R, exp(-(x ξ i)) φ(ξ)`. -/
def angularTruncatedFourierInv (R : ℝ) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  (2 * Real.pi)⁻¹ * ∫ ξ in -R..R, Complex.exp (-(↑x * ↑ξ * Complex.I)) * φ ξ

/-- Definitional unfolding of `MeasureTheory.angularTruncatedFourierInv`. -/
theorem angularTruncatedFourierInv_def (R : ℝ) (φ : ℝ → ℂ) (x : ℝ) :
    angularTruncatedFourierInv R φ x =
      (2 * Real.pi)⁻¹ * ∫ ξ in -R..R, Complex.exp (-(↑x * ↑ξ * Complex.I)) * φ ξ := by
  unfold angularTruncatedFourierInv; rfl

@[simp, grind =]
theorem angularTruncatedFourierInv_zero_right (R : ℝ) (x : ℝ) :
    angularTruncatedFourierInv R 0 x = 0 := by
  simp [angularTruncatedFourierInv_def]

@[simp, grind =]
theorem angularTruncatedFourierInv_zero_left (φ : ℝ → ℂ) (x : ℝ) :
    angularTruncatedFourierInv 0 φ x = 0 := by
  simp [angularTruncatedFourierInv_def]

@[simp, grind =]
theorem angularTruncatedFourierInv_neg_left (R : ℝ) (φ : ℝ → ℂ) (x : ℝ) :
    angularTruncatedFourierInv (-R) φ x = -angularTruncatedFourierInv R φ x := by
  rw [angularTruncatedFourierInv_def, angularTruncatedFourierInv_def, neg_neg,
    intervalIntegral.integral_symm (-R) R, mul_neg]

@[simp, grind =]
theorem angularTruncatedFourierInv_const_smul (R : ℝ) (c : ℂ) (φ : ℝ → ℂ) (x : ℝ) :
    angularTruncatedFourierInv R (c • φ) x = c * angularTruncatedFourierInv R φ x := by
  simp only [angularTruncatedFourierInv_def, Pi.smul_apply, smul_eq_mul]
  have heq : (fun ξ : ℝ ↦ Complex.exp (-(↑x * ↑ξ * Complex.I)) * (c * φ ξ)) =
      fun ξ : ℝ ↦ c * (Complex.exp (-(↑x * ↑ξ * Complex.I)) * φ ξ) := by
    ext ξ; ring
  rw [heq, intervalIntegral.integral_const_mul]; ring

/-- Complex scalar homogeneity of `angularTruncatedFourierInv` with pointwise multiplication. -/
theorem angularTruncatedFourierInv_const_mul (R : ℝ) (c : ℂ) (φ : ℝ → ℂ) (x : ℝ) :
    angularTruncatedFourierInv R (fun ξ ↦ c * φ ξ) x = c * angularTruncatedFourierInv R φ x :=
  angularTruncatedFourierInv_const_smul R c φ x

@[simp, grind =]
theorem angularTruncatedFourierInv_neg_right (R : ℝ) (φ : ℝ → ℂ) (x : ℝ) :
    angularTruncatedFourierInv R (-φ) x = -angularTruncatedFourierInv R φ x := by
  simpa using angularTruncatedFourierInv_const_smul R (-1 : ℂ) φ x

/-- Almost-everywhere congruence of `angularTruncatedFourierInv`. -/
theorem angularTruncatedFourierInv_congr_ae (R : ℝ) {φ₁ φ₂ : ℝ → ℂ}
    (h : φ₁ =ᵐ[volume] φ₂) (x : ℝ) :
    angularTruncatedFourierInv R φ₁ x = angularTruncatedFourierInv R φ₂ x := by
  rw [angularTruncatedFourierInv_def, angularTruncatedFourierInv_def]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [h] with ξ hξ _
  rw [hξ]

private lemma intervalIntegrable_angular_exp_mul (a b x : ℝ) {φ : ℝ → ℂ}
    (hφ : LocallyIntegrable φ volume) :
    IntervalIntegrable (fun ξ : ℝ ↦ Complex.exp (-(↑x * ↑ξ * Complex.I)) * φ ξ) volume a b := by
  rw [intervalIntegrable_iff]
  have hint : IntegrableOn φ (Set.uIoc a b) volume :=
    (hφ.integrableOn_isCompact isCompact_uIcc).mono_set Set.uIoc_subset_uIcc
  refine hint.norm.mono' ?_ (.of_forall fun ξ ↦ ?_)
  · exact ((Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul
        continuous_const).neg).aestronglyMeasurable).mul hint.aestronglyMeasurable
  · have hexp : -(↑x * ↑ξ * Complex.I) = ↑(-(x * ξ)) * Complex.I := by push_cast; ring
    rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Additivity of `angularTruncatedFourierInv` for locally integrable functions on `ℝ`. -/
theorem angularTruncatedFourierInv_add (R : ℝ) {φ₁ φ₂ : ℝ → ℂ}
    (hφ₁ : LocallyIntegrable φ₁ volume) (hφ₂ : LocallyIntegrable φ₂ volume) (x : ℝ) :
    angularTruncatedFourierInv R (φ₁ + φ₂) x =
      angularTruncatedFourierInv R φ₁ x + angularTruncatedFourierInv R φ₂ x := by
  rw [angularTruncatedFourierInv_def, angularTruncatedFourierInv_def,
    angularTruncatedFourierInv_def, ← mul_add,
    ← intervalIntegral.integral_add (intervalIntegrable_angular_exp_mul (-R) R x hφ₁)
      (intervalIntegrable_angular_exp_mul (-R) R x hφ₂)]
  congr 1
  exact intervalIntegral.integral_congr fun ξ _ ↦ by dsimp only [Pi.add_apply]; ring

/-- Subtractivity of `angularTruncatedFourierInv` for locally integrable functions on `ℝ`. -/
theorem angularTruncatedFourierInv_sub (R : ℝ) {φ₁ φ₂ : ℝ → ℂ}
    (hφ₁ : LocallyIntegrable φ₁ volume) (hφ₂ : LocallyIntegrable φ₂ volume) (x : ℝ) :
    angularTruncatedFourierInv R (φ₁ - φ₂) x =
      angularTruncatedFourierInv R φ₁ x - angularTruncatedFourierInv R φ₂ x := by
  rw [sub_eq_add_neg, angularTruncatedFourierInv_add R hφ₁ hφ₂.neg,
    angularTruncatedFourierInv_neg_right, ← sub_eq_add_neg]

/-- Angular-to-unit-frequency scaling bridge: for `0 ≤ R`, substituting `ξ = -2π η` identifies
`angularTruncatedFourierInv R φ x` with `symmTruncatedFourierInv (R / (2π)) g x` whenever
`φ ξ = g (-ξ / (2π))` for all `ξ`. -/
theorem angularTruncatedFourierInv_eq_symmTruncatedFourierInv {R : ℝ} (hR : 0 ≤ R)
    {φ g : ℝ → ℂ} (hφ : ∀ ξ : ℝ, φ ξ = g (-ξ / (2 * Real.pi))) (x : ℝ) :
    angularTruncatedFourierInv R φ x = symmTruncatedFourierInv (R / (2 * Real.pi)) g x := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hc_ne : -(2 * Real.pi) ≠ 0 := neg_ne_zero.mpr h2pi_pos.ne'
  have h2pi_c : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast h2pi_pos.ne'
  let F : ℝ → ℂ := fun η ↦ Complex.exp (↑(2 * Real.pi * η * x) * Complex.I) * g η
  have hrew : (fun ξ : ℝ ↦ Complex.exp (-(↑x * ↑ξ * Complex.I)) * φ ξ) =
      fun ξ : ℝ ↦ F (ξ / -(2 * Real.pi)) := by
    ext ξ
    rw [hφ ξ]
    dsimp only [F]
    have hdiv : ξ / -(2 * Real.pi) = -ξ / (2 * Real.pi) := by ring
    rw [hdiv]
    congr 2
    push_cast
    field_simp [h2pi_c]
  rw [angularTruncatedFourierInv_def, hrew, intervalIntegral.integral_comp_div F hc_ne]
  have hend1 : (-R) / -(2 * Real.pi) = R / (2 * Real.pi) := by ring
  have hend2 : R / -(2 * Real.pi) = -(R / (2 * Real.pi)) := by ring
  rw [hend1, hend2, intervalIntegral.integral_symm (-(R / (2 * Real.pi))) (R / (2 * Real.pi)),
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_ofNat, neg_mul_neg, ← mul_assoc, inv_mul_cancel₀ h2pi_c, one_mul,
    symmTruncatedFourierInv_eq_intervalIntegral (div_nonneg hR h2pi_pos.le)]

/-- Exact bridge between Mathlib's unit-frequency Fourier transform evaluated at `-ξ / (2π)` and
the forward-phase angular Fourier integral `∫ x, exp(i x ξ) f(x) dx`. -/
theorem fourier_neg_div_two_pi_eq_integral (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 f (-ξ / (2 * Real.pi)) = ∫ x : ℝ, Complex.exp (↑x * ↑ξ * Complex.I) * f x := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul]
  congr 2
  push_cast
  field_simp [h2pi]

/-- For `0 ≤ R`, `angularTruncatedFourierInv R` applied to the forward-phase angular Fourier
integral `ξ ↦ ∫ y, exp(i y ξ) f(y) dy` equals `symmTruncatedFourierInv (R / (2π)) (𝓕 f) x`. -/
theorem angularTruncatedFourierInv_fourier_eq {R : ℝ} (hR : 0 ≤ R) (f : ℝ → ℂ) (x : ℝ) :
    angularTruncatedFourierInv R (fun ξ : ℝ ↦ ∫ y : ℝ, Complex.exp (↑y * ↑ξ * Complex.I) * f y) x =
      symmTruncatedFourierInv (R / (2 * Real.pi)) (𝓕 f) x :=
  angularTruncatedFourierInv_eq_symmTruncatedFourierInv hR
    (fun ξ ↦ (fourier_neg_div_two_pi_eq_integral f ξ).symm) x

/-- For a nonnegative integrable density `f : ℝ → ℝ`, the characteristic function of
`volume.withDensity (fun x ↦ ENNReal.ofReal (f x))` equals the forward-phase angular Fourier
integral of `f`. -/
theorem charFun_withDensity_ofReal_eq {f : ℝ → ℝ} (hf_nn : 0 ≤ᵐ[volume] f)
    (hf_int : Integrable f volume) (ξ : ℝ) :
    charFun (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) ξ =
      ∫ x : ℝ, Complex.exp (↑x * ↑ξ * Complex.I) * (f x : ℂ) := by
  rw [charFun_apply_real, integral_withDensity_eq_integral_toReal_smul₀
    hf_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hf_nn] with x hx
  rw [ENNReal.toReal_ofReal hx, Complex.real_smul, mul_comm (f x : ℂ), mul_comm (ξ : ℂ) (x : ℂ)]

end TruncatedOperators

/-! ### 2. Real-Line Symmetric Carleson Maximal Operator and $L^2(\mathbb{R})$ Inequality -/

section MaximalInequality

/-- The real-line symmetric Carleson maximal operator:
`symmCarlesonMaximal g x = ⨆ R : {r : ℝ // 0 < r}, ‖symmTruncatedFourierInv R.1 g x‖ₑ`. -/
def symmCarlesonMaximal (g : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ R : {r : ℝ // 0 < r}, ‖symmTruncatedFourierInv R.val g x‖ₑ

/-- Function-level definitional formula for `MeasureTheory.symmCarlesonMaximal`. -/
theorem symmCarlesonMaximal_def (g : ℝ → ℂ) :
    symmCarlesonMaximal g =
        fun x ↦ ⨆ R : {r : ℝ // 0 < r}, ‖symmTruncatedFourierInv R.val g x‖ₑ := by
  unfold symmCarlesonMaximal; rfl

/-- Pointwise evaluation formula for `MeasureTheory.symmCarlesonMaximal`. -/
@[grind =]
theorem symmCarlesonMaximal_apply (g : ℝ → ℂ) (x : ℝ) :
    symmCarlesonMaximal g x = ⨆ R : {r : ℝ // 0 < r}, ‖symmTruncatedFourierInv R.val g x‖ₑ := by
  unfold symmCarlesonMaximal; rfl

/-- Pointwise domination of `‖symmTruncatedFourierInv R g x‖ₑ` by `symmCarlesonMaximal g x` for
`0 < R`. -/
theorem le_symmCarlesonMaximal {R : ℝ} (hR : 0 < R) (g : ℝ → ℂ) (x : ℝ) :
    ‖symmTruncatedFourierInv R g x‖ₑ ≤ symmCarlesonMaximal g x :=
  le_iSup (fun r : {r : ℝ // 0 < r} ↦ ‖symmTruncatedFourierInv r.val g x‖ₑ) ⟨R, hR⟩

/-- Pointwise domination of `‖symmTruncatedFourierInv R g x‖ₑ` by `symmCarlesonMaximal g x` for
arbitrary `R : ℝ`. -/
theorem enorm_symmTruncatedFourierInv_le_symmCarlesonMaximal (R : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    ‖symmTruncatedFourierInv R g x‖ₑ ≤ symmCarlesonMaximal g x := by
  by_cases hR : 0 < R
  · exact le_symmCarlesonMaximal hR g x
  · rw [symmTruncatedFourierInv_of_nonpos (not_lt.mp hR), eNorm_zero]
    exact bot_le

/-- Characterization of upper bounds on `symmCarlesonMaximal g x`. -/
theorem symmCarlesonMaximal_le_iff (g : ℝ → ℂ) (x : ℝ) (a : ℝ≥0∞) :
    symmCarlesonMaximal g x ≤ a ↔ ∀ R : ℝ, 0 < R → ‖symmTruncatedFourierInv R g x‖ₑ ≤ a :=
  ⟨fun h R hR ↦ (le_symmCarlesonMaximal (R := R) hR g x).trans h,
    fun h ↦ iSup_le fun R ↦ h R.val R.property⟩

@[simp, grind =]
theorem symmCarlesonMaximal_zero (x : ℝ) :
    symmCarlesonMaximal 0 x = 0 := by
  simp [symmCarlesonMaximal_apply]

@[simp]
theorem symmCarlesonMaximal_const_smul (c : ℂ) (g : ℝ → ℂ) (x : ℝ) :
    symmCarlesonMaximal (c • g) x = ‖c‖ₑ * symmCarlesonMaximal g x := by
  simp only [symmCarlesonMaximal_apply, symmTruncatedFourierInv_const_smul, eNorm_mul,
    ENNReal.mul_iSup]

@[simp]
theorem symmCarlesonMaximal_neg (g : ℝ → ℂ) (x : ℝ) :
    symmCarlesonMaximal (-g) x = symmCarlesonMaximal g x := by
  simpa using symmCarlesonMaximal_const_smul (-1 : ℂ) g x

/-- Almost-everywhere equal functions have identical `symmCarlesonMaximal` everywhere on `ℝ`. -/
theorem symmCarlesonMaximal_congr_ae {g₁ g₂ : ℝ → ℂ} (h : g₁ =ᵐ[volume] g₂) (x : ℝ) :
    symmCarlesonMaximal g₁ x = symmCarlesonMaximal g₂ x := by
  simp only [symmCarlesonMaximal_apply]
  exact iSup_congr fun R ↦ congrArg eNorm (symmTruncatedFourierInv_congr_ae R.val h x)

/-- Subadditivity of `symmCarlesonMaximal` for locally integrable functions on `ℝ`. -/
theorem symmCarlesonMaximal_add_le {g₁ g₂ : ℝ → ℂ}
    (hg₁ : LocallyIntegrable g₁ volume) (hg₂ : LocallyIntegrable g₂ volume) (x : ℝ) :
    symmCarlesonMaximal (g₁ + g₂) x ≤ symmCarlesonMaximal g₁ x + symmCarlesonMaximal g₂ x := by
  rw [symmCarlesonMaximal_le_iff]
  intro R hR
  rw [symmTruncatedFourierInv_add R hg₁ hg₂]
  exact (eNorm_add_le _ _).trans
    (add_le_add (le_symmCarlesonMaximal hR g₁ x) (le_symmCarlesonMaximal hR g₂ x))

/-- Lower semicontinuity of `symmCarlesonMaximal g` on `ℝ` for every `g : ℝ → ℂ`. -/
theorem lowerSemicontinuous_symmCarlesonMaximal (g : ℝ → ℂ) :
    LowerSemicontinuous (symmCarlesonMaximal g) := by
  rw [symmCarlesonMaximal_def]
  exact lowerSemicontinuous_iSup fun R ↦
    (continuous_symmTruncatedFourierInv R.val g).eNorm.lowerSemicontinuous

/-- Borel measurability of `symmCarlesonMaximal g` on `ℝ` for every `g : ℝ → ℂ`. -/
@[fun_prop]
theorem measurable_symmCarlesonMaximal (g : ℝ → ℂ) :
    Measurable (symmCarlesonMaximal g) :=
  (lowerSemicontinuous_symmCarlesonMaximal g).measurable

/-- Countable rational reduction: when `g` is locally integrable on `ℝ`, continuity of
`R ↦ symmTruncatedFourierInv R g x` identifies `symmCarlesonMaximal g x` with the countable
supremum over `{q : ℚ // 0 < q}`. -/
theorem symmCarlesonMaximal_eq_iSup_rat {g : ℝ → ℂ} (hg : LocallyIntegrable g volume) (x : ℝ) :
    symmCarlesonMaximal g x =
      ⨆ q : {q : ℚ // 0 < q}, ‖symmTruncatedFourierInv (q.val : ℝ) g x‖ₑ := by
  refine le_antisymm ?_ (iSup_le fun q ↦ le_symmCarlesonMaximal (Rat.cast_pos.mpr q.property) g x)
  rw [symmCarlesonMaximal_le_iff]
  intro R hR
  have hchoose : ∀ n : ℕ, ∃ q : {q : ℚ // 0 < q},
      max (R / 2) (R - 1 / ((n : ℝ) + 1)) < (q.val : ℝ) ∧ (q.val : ℝ) < R := fun n ↦ by
    have hlt : max (R / 2) (R - 1 / ((n : ℝ) + 1)) < R :=
      max_lt (by linarith) (sub_lt_self R (by positivity))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hq_pos : 0 < q := Rat.cast_pos.mp ((lt_of_lt_of_le (by linarith) (le_max_left _ _)).trans
      hq1)
    exact ⟨⟨q, hq_pos⟩, hq1, hq2⟩
  choose q hq_gt hq_lt using hchoose
  have hq_tendsto : Tendsto (fun n : ℕ ↦ ((q n).val : ℝ)) atTop (𝓝 R) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n : ℕ ↦ R - 1 / ((n : ℝ) + 1)) (h := fun _ ↦ R) ?_ tendsto_const_nhds
      (fun n ↦ (le_max_right _ _).trans (hq_gt n).le) (fun n ↦ (hq_lt n).le)
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hen_tendsto : Tendsto (fun n : ℕ ↦ ‖symmTruncatedFourierInv ((q n).val : ℝ) g x‖ₑ) atTop
      (𝓝 ‖symmTruncatedFourierInv R g x‖ₑ) :=
    ((continuous_symmTruncatedFourierInv_left hg x).eNorm.tendsto R).comp hq_tendsto
  exact le_of_tendsto hen_tendsto (.of_forall fun n ↦
    le_iSup (fun r : {r : ℚ // 0 < r} ↦ ‖symmTruncatedFourierInv (r.val : ℝ) g x‖ₑ) (q n))

private lemma iSup_rpow_pos {ι : Sort*} (a : ι → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (⨆ i, a i) ^ p = ⨆ i, (a i) ^ p := by
  refine le_antisymm ?_ (iSup_le fun i ↦ ENNReal.rpow_le_rpow (le_iSup a i) hp.le)
  have h1 : ⨆ i, a i ≤ (⨆ i, (a i) ^ p) ^ p⁻¹ := iSup_le fun i ↦ by
    calc a i = ((a i) ^ p) ^ p⁻¹ := by
          rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one]
      _ ≤ (⨆ j, (a j) ^ p) ^ p⁻¹ :=
          ENNReal.rpow_le_rpow (le_iSup (fun j ↦ (a j) ^ p) i) (by positivity)
  calc (⨆ i, a i) ^ p ≤ ((⨆ i, (a i) ^ p) ^ p⁻¹) ^ p := ENNReal.rpow_le_rpow h1 hp.le
    _ = ⨆ i, (a i) ^ p := by rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]

/-- Strong-type $L^p(\mathbb{R})$ maximal bound ($1 < p < \infty$) for
`symmCarlesonMaximal (𝓕 f)` whenever `f, 𝓕 f ∈ L¹(ℝ)` and `f ∈ L^p(ℝ)`. -/
theorem exists_eLpNorm_symmCarlesonMaximal_fourier_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ f : ℝ → ℂ, Integrable f volume → Integrable (𝓕 f) volume → MemLp f p volume →
      eLpNorm (symmCarlesonMaximal (𝓕 f)) p volume ≤ C * eLpNorm f p volume := by
  obtain ⟨C₀, hC₀⟩ := CarlesonHunt.lintegral_iSup_carlesonOp_le hp hp_top
  have hp_ne : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne hp_top
  refine ⟨2 * C₀, fun f hf_int hf_hat hf_lp ↦ ?_⟩
  have hpt : ∀ x : ℝ, symmCarlesonMaximal (𝓕 f) x ≤
      2 * ⨆ r : ℚ, ‖CarlesonHunt.carlesonOp (r : ℝ) f x‖ₑ := fun x ↦ by
    rw [symmCarlesonMaximal_eq_iSup_rat hf_hat.locallyIntegrable]
    refine iSup_le fun q ↦ ?_
    rw [symmTruncatedFourierInv_fourier_eq_carlesonOp_sub (Rat.cast_pos.mpr q.property).le hf_hat x]
    have hneg : (-(q.val : ℝ)) = ((-q.val : ℚ) : ℝ) := by push_cast; rfl
    rw [hneg, two_mul]
    exact eNorm_sub_le.trans
      (add_le_add (le_iSup (fun r : ℚ ↦ ‖CarlesonHunt.carlesonOp (r : ℝ) f x‖ₑ) q.val)
        (le_iSup (fun r : ℚ ↦ ‖CarlesonHunt.carlesonOp (r : ℝ) f x‖ₑ) (-q.val)))
  have hlint : ∫⁻ x : ℝ, (symmCarlesonMaximal (𝓕 f) x) ^ p.toReal ≤
      ((2 * C₀ : ℝ≥0) : ℝ≥0∞) ^ p.toReal * ∫⁻ x : ℝ, ‖f x‖ₑ ^ p.toReal := by
    calc ∫⁻ x : ℝ, (symmCarlesonMaximal (𝓕 f) x) ^ p.toReal
        ≤ ∫⁻ x : ℝ, (2 * ⨆ r : ℚ, ‖CarlesonHunt.carlesonOp (r : ℝ) f x‖ₑ) ^ p.toReal :=
          lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hpt x) hp_pos.le
      _ = (2 : ℝ≥0∞) ^ p.toReal *
            ∫⁻ x : ℝ, (⨆ r : ℚ, ‖CarlesonHunt.carlesonOp (r : ℝ) f x‖ₑ) ^ p.toReal := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
          exact lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofNat_ne_top)
      _ ≤ (2 : ℝ≥0∞) ^ p.toReal * ((C₀ : ℝ≥0∞) ^ p.toReal * ∫⁻ x : ℝ, ‖f x‖ₑ ^ p.toReal) := by
          gcongr
          exact hC₀ f hf_int hf_hat hf_lp
      _ = ((2 * C₀ : ℝ≥0) : ℝ≥0∞) ^ p.toReal * ∫⁻ x : ℝ, ‖f x‖ₑ ^ p.toReal := by
          rw [ENNReal.coe_mul, ENNReal.coe_ofNat,
            ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, mul_assoc]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne hp_top
      (measurable_symmCarlesonMaximal (𝓕 f)).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne hp_top hf_lp.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  calc (∫⁻ x : ℝ, (symmCarlesonMaximal (𝓕 f) x) ^ p.toReal) ^ (1 / p.toReal)
      ≤ (((2 * C₀ : ℝ≥0) : ℝ≥0∞) ^ p.toReal * ∫⁻ x : ℝ, ‖f x‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow hlint (by positivity)
    _ = ((2 * C₀ : ℝ≥0) : ℝ≥0∞) * (∫⁻ x : ℝ, ‖f x‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

private lemma norm_symmTruncatedFourierInv_le_eLpNorm_two {R : ℝ} (hR : 0 ≤ R) {h : ℝ → ℂ}
    (hh : MemLp h 2 volume) (x : ℝ) :
    ‖symmTruncatedFourierInv R h x‖ ≤ (2 * R).sqrt * (eLpNorm h 2 volume).toReal := by
  let μR : Measure ℝ := volume.restrict (Set.Icc (-R) R)
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μR Real.HolderConjugate.two_two
    (aemeasurable_const (b := (1 : ℝ≥0∞))) hh.aestronglyMeasurable.restrict.eNorm
  have h1 : (∫⁻ _ : ℝ, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂μR) ^ (1 / (2 : ℝ)) =
      ENNReal.ofReal (2 * R).sqrt := by
    simp only [ENNReal.one_rpow, lintegral_one, μR, Measure.restrict_apply_univ,
      Real.volume_Icc, sub_neg_eq_add, ← two_mul, one_div, Real.sqrt_eq_rpow]
    exact ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ 2 * R)
      (by positivity : 0 ≤ (2 : ℝ)⁻¹)
  have h2 : (∫⁻ ξ : ℝ, ‖h ξ‖ₑ ^ (2 : ℝ) ∂μR) ^ (1 / (2 : ℝ)) ≤ eLpNorm h 2 volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hh.aestronglyMeasurable, ENNReal.toReal_ofNat]
    exact ENNReal.rpow_le_rpow (lintegral_mono' Measure.restrict_le_self le_rfl) (by positivity)
  have hlint : ∫⁻ ξ : ℝ, ‖h ξ‖ₑ ∂μR ≤ ENNReal.ofReal (2 * R).sqrt * eLpNorm h 2 volume := by
    calc ∫⁻ ξ : ℝ, ‖h ξ‖ₑ ∂μR
        = ∫⁻ ξ : ℝ, 1 * ‖h ξ‖ₑ ∂μR := by simp only [one_mul]
      _ ≤ (∫⁻ _ : ℝ, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂μR) ^ (1 / (2 : ℝ)) *
            (∫⁻ ξ : ℝ, ‖h ξ‖ₑ ^ (2 : ℝ) ∂μR) ^ (1 / (2 : ℝ)) := hcs
      _ ≤ ENNReal.ofReal (2 * R).sqrt * eLpNorm h 2 volume := by
          rw [h1]; exact mul_le_mul_right h2 _
  have hint_on : Integrable h μR := (hh.locallyIntegrable (by norm_num)).integrableOn_isCompact
    isCompact_Icc
  calc ‖symmTruncatedFourierInv R h x‖
      ≤ ∫ ξ : ℝ, ‖Complex.exp (↑(2 * Real.pi * ξ * x) * Complex.I) * h ξ‖ ∂μR := by
        rw [symmTruncatedFourierInv_def]
        exact norm_integral_le_integral_norm _
    _ = ∫ ξ : ℝ, ‖h ξ‖ ∂μR :=
        integral_congr_ae (.of_forall fun ξ ↦ by
          dsimp only; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
    _ = (∫⁻ ξ : ℝ, ‖h ξ‖ₑ ∂μR).toReal :=
        integral_norm_eq_lintegral_eNorm hint_on.aestronglyMeasurable
    _ ≤ (ENNReal.ofReal (2 * R).sqrt * eLpNorm h 2 volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hh.eLpNorm_ne_top) hlint
    _ = (2 * R).sqrt * (eLpNorm h 2 volume).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

private lemma exists_schwartz_approx_two {g : ℝ → ℂ} (hg : MemLp g 2 (volume : Measure ℝ)) :
    ∃ ψ : ℕ → 𝓢(ℝ, ℂ),
      Tendsto (fun k : ℕ ↦ eLpNorm (g - (ψ k : ℝ → ℂ)) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (eLpNorm ((ψ k : ℝ → ℂ) - g) 2 volume).toReal) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ eLpNorm (ψ k : ℝ → ℂ) 2 volume) atTop (𝓝 (eLpNorm g 2 volume)) := by
  let G : Lp ℂ 2 (volume : Measure ℝ) := hg.toLp g
  have hdense : DenseRange (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hex : ∀ k : ℕ, ∃ ψ : 𝓢(ℝ, ℂ), dist (ψ.toLp 2 volume) G < 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨b, ⟨ψ, rfl⟩, hb⟩ :=
      Metric.mem_closure_iff.mp (hdense G) (1 / ((k : ℝ) + 1)) (by positivity)
    rw [SchwartzMap.toLpCLM_apply, dist_comm] at hb
    exact ⟨ψ, hb⟩
  choose ψ hψ_dist using hex
  have hψ_tendsto : Tendsto (fun k : ℕ ↦ (ψ k).toLp 2 volume) atTop (𝓝 G) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ (hψ_dist k).le) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hnorm_sub : Tendsto (fun k : ℕ ↦ ‖(ψ k).toLp 2 volume - G‖) atTop (𝓝 0) := by
    simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hψ_tendsto
  refine ⟨ψ, ?_, ?_, ?_⟩
  · have hof : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ‖G - (ψ k).toLp 2 volume‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, norm_sub_rev, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hnorm_sub
    refine hof.congr fun k ↦ ?_
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae ((Lp.coeFn_sub G ((ψ k).toLp 2 volume)).trans
      (hg.coeFn_toLp.sub ((ψ k).coeFn_toLp (p := 2) two_ne_zero volume)))
  · refine hnorm_sub.congr fun k ↦ ?_
    rw [Lp.norm_def]
    congr 1
    exact eLpNorm_congr_ae ((Lp.coeFn_sub ((ψ k).toLp 2 volume) G).trans
      (((ψ k).coeFn_toLp (p := 2) two_ne_zero volume).sub hg.coeFn_toLp))
  · have h1 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ‖(ψ k).toLp 2 volume‖) atTop
        (𝓝 (ENNReal.ofReal ‖G‖)) :=
      (ENNReal.continuous_ofReal.tendsto _).comp hψ_tendsto.norm
    refine (h1.congr fun k ↦ ?_).trans_eq ?_
    · rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
        eLpNorm_congr_ae ((ψ k).coeFn_toLp (p := 2) two_ne_zero volume)]
    · rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
        eLpNorm_congr_ae hg.coeFn_toLp]

/-- **Real-Line Carleson $L^2$ Maximal Inequality** (Carleson 1966): there exists a universal
constant `C : ℝ≥0` such that for every `g : ℝ → ℂ` with `MemLp g 2 volume`,
`eLpNorm (symmCarlesonMaximal g) 2 volume ≤ C * eLpNorm g 2 volume`. -/
theorem exists_eLpNorm_symmCarlesonMaximal_two_le :
    ∃ C : ℝ≥0, ∀ g : ℝ → ℂ, MemLp g 2 (volume : Measure ℝ) →
      eLpNorm (symmCarlesonMaximal g) 2 volume ≤ C * eLpNorm g 2 volume := by
  obtain ⟨C, hC_f⟩ := exists_eLpNorm_symmCarlesonMaximal_fourier_le
    (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top
  -- Step 1: Bound on Schwartz functions `ψ : 𝓢(ℝ, ℂ)` via `f = 𝓕⁻ ψ` and Plancherel
  have hschwartz : ∀ ψ : 𝓢(ℝ, ℂ),
      eLpNorm (symmCarlesonMaximal (ψ : ℝ → ℂ)) 2 volume ≤
        C * eLpNorm (ψ : ℝ → ℂ) 2 volume := fun ψ ↦ by
    let f : 𝓢(ℝ, ℂ) := 𝓕⁻ ψ
    have hf_fourier : 𝓕 (f : ℝ → ℂ) = (ψ : ℝ → ℂ) := by
      rw [← SchwartzMap.fourier_coe f, FourierTransform.fourier_fourierInv_eq]
    have h1 := hC_f (f : ℝ → ℂ) f.integrable (hf_fourier ▸ ψ.integrable)
      (f.memLp 2 two_ne_zero volume)
    have hplan : eLpNorm (f : ℝ → ℂ) 2 volume = eLpNorm (ψ : ℝ → ℂ) 2 volume := by
      rw [← f.integrable.eLpNorm_fourier_two_eq (f.memLp 2 two_ne_zero volume), hf_fourier]
    rwa [hf_fourier, hplan] at h1
  -- Step 2: Density of `𝓢(ℝ, ℂ)` in `L²(ℝ)` + Fatou's lemma on countable rational suprema
  refine ⟨C, fun g hg ↦ ?_⟩
  obtain ⟨ψ, _, hdiff_zero, hnorm_tendsto⟩ := exists_schwartz_approx_two hg
  have hpt : ∀ x : ℝ, (symmCarlesonMaximal g x) ^ (2 : ℝ) ≤
      liminf (fun k : ℕ ↦ (symmCarlesonMaximal (ψ k : ℝ → ℂ) x) ^ (2 : ℝ)) atTop := fun x ↦ by
    have : Nonempty {q : ℚ // 0 < q} := ⟨⟨1, zero_lt_one⟩⟩
    rw [symmCarlesonMaximal_eq_iSup_rat (hg.locallyIntegrable (by norm_num)) x,
      iSup_rpow_pos _ two_pos]
    refine iSup_le fun q ↦ ?_
    have hq_pos : 0 < (q.val : ℝ) := Rat.cast_pos.mpr q.property
    have hlim_q : Tendsto (fun k : ℕ ↦ symmTruncatedFourierInv (q.val : ℝ) (ψ k : ℝ → ℂ) x)
        atTop (𝓝 (symmTruncatedFourierInv (q.val : ℝ) g x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa only [mul_zero] using hdiff_zero.const_mul (2 * (q.val : ℝ)).sqrt)
      rw [← symmTruncatedFourierInv_sub (q.val : ℝ) (ψ k).continuous.locallyIntegrable
        (hg.locallyIntegrable (by norm_num)) x]
      exact norm_symmTruncatedFourierInv_le_eLpNorm_two hq_pos.le
        (((ψ k).memLp 2 two_ne_zero volume).sub hg) x
    have hrpow_q : Tendsto
        (fun k : ℕ ↦ ‖symmTruncatedFourierInv (q.val : ℝ) (ψ k : ℝ → ℂ) x‖ₑ ^ (2 : ℝ)) atTop
        (𝓝 (‖symmTruncatedFourierInv (q.val : ℝ) g x‖ₑ ^ (2 : ℝ))) :=
      ((ENNReal.continuous_rpow_const (y := 2)).tendsto _).comp
        ((continuous_eNorm.tendsto _).comp hlim_q)
    rw [← hrpow_q.liminf_eq]
    exact liminf_le_liminf (.of_forall fun k ↦
      ENNReal.rpow_le_rpow (le_symmCarlesonMaximal hq_pos (ψ k : ℝ → ℂ) x) zero_le_two)
  have hmeas_k : ∀ k : ℕ,
      Measurable (fun x : ℝ ↦ (symmCarlesonMaximal (ψ k : ℝ → ℂ) x) ^ (2 : ℝ)) := fun k ↦
    (measurable_symmCarlesonMaximal (ψ k : ℝ → ℂ)).pow_const (2 : ℝ)
  have hlint_k : ∀ k : ℕ, ∫⁻ x : ℝ, (symmCarlesonMaximal (ψ k : ℝ → ℂ) x) ^ (2 : ℝ) ≤
      ((C : ℝ≥0∞) * eLpNorm (ψ k : ℝ → ℂ) 2 volume) ^ (2 : ℝ) := fun k ↦ by
    have hk := ENNReal.rpow_le_rpow (hschwartz (ψ k)) (show (0 : ℝ) ≤ 2 by norm_num)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (measurable_symmCarlesonMaximal (ψ k : ℝ → ℂ)).aestronglyMeasurable,
      ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero,
      ENNReal.rpow_one] at hk
    simpa only [eNorm_eq_self] using hk
  have hrhs_tendsto : Tendsto
      (fun k : ℕ ↦ ((C : ℝ≥0∞) * eLpNorm (ψ k : ℝ → ℂ) 2 volume) ^ (2 : ℝ)) atTop
      (𝓝 (((C : ℝ≥0∞) * eLpNorm g 2 volume) ^ (2 : ℝ))) :=
    ((ENNReal.continuous_rpow_const (y := 2)).tendsto _).comp
      (ENNReal.Tendsto.const_mul hnorm_tendsto (Or.inr ENNReal.coe_ne_top))
  have hfatou : ∫⁻ x : ℝ, (symmCarlesonMaximal g x) ^ (2 : ℝ) ≤
      ((C : ℝ≥0∞) * eLpNorm g 2 volume) ^ (2 : ℝ) :=
    calc ∫⁻ x : ℝ, (symmCarlesonMaximal g x) ^ (2 : ℝ)
        ≤ ∫⁻ x : ℝ,
            liminf (fun k : ℕ ↦ (symmCarlesonMaximal (ψ k : ℝ → ℂ) x) ^ (2 : ℝ)) atTop :=
          lintegral_mono hpt
      _ ≤ liminf (fun k : ℕ ↦ ∫⁻ x : ℝ, (symmCarlesonMaximal (ψ k : ℝ → ℂ) x) ^ (2 : ℝ)) atTop :=
          lintegral_liminf_le hmeas_k
      _ ≤ liminf (fun k : ℕ ↦ ((C : ℝ≥0∞) * eLpNorm (ψ k : ℝ → ℂ) 2 volume) ^ (2 : ℝ)) atTop :=
          liminf_le_liminf (.of_forall hlint_k)
      _ = ((C : ℝ≥0∞) * eLpNorm g 2 volume) ^ (2 : ℝ) := hrhs_tendsto.liminf_eq
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (measurable_symmCarlesonMaximal g).aestronglyMeasurable, ENNReal.toReal_ofNat]
  simp only [eNorm_eq_self]
  calc (∫⁻ x : ℝ, (symmCarlesonMaximal g x) ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
      ≤ (((C : ℝ≥0∞) * eLpNorm g 2 volume) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow hfatou (by positivity)
    _ = C * eLpNorm g 2 volume := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]

/-- Weak-type $(2, 2)$ level-set bound for `symmCarlesonMaximal` on $L^2(\mathbb{R})$. -/
theorem exists_weakType_symmCarlesonMaximal_two :
    ∃ C : ℝ≥0, ∀ g : ℝ → ℂ, MemLp g 2 (volume : Measure ℝ) → ∀ t : ℝ≥0∞,
      t ^ (2 : ℝ) * volume {x : ℝ | t < symmCarlesonMaximal g x} ≤
        (C * eLpNorm g 2 volume) ^ (2 : ℝ) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_symmCarlesonMaximal_two_le
  refine ⟨C, fun g hg t ↦ ?_⟩
  have hsub : {x : ℝ | t < symmCarlesonMaximal g x} ⊆ {x : ℝ | t ≤ ‖symmCarlesonMaximal g x‖ₑ} :=
    fun _ hx ↦ by simpa only [Set.mem_ofPred_eq, eNorm_eq_self] using hx.le
  have hmarkov := mul_meas_ge_le_pow_eLpNorm' (f := symmCarlesonMaximal g) (p := 2)
    volume two_ne_zero ENNReal.ofNat_ne_top t
  rw [ENNReal.toReal_ofNat] at hmarkov
  exact (mul_le_mul_right (measure_mono hsub) _).trans
    (hmarkov.trans (ENNReal.rpow_le_rpow (hC g hg) zero_le_two))

/-- Almost-everywhere finiteness of `symmCarlesonMaximal g` on `ℝ` for every `g ∈ L²(ℝ)`. -/
theorem ae_symmCarlesonMaximal_lt_top_of_memLp_two {g : ℝ → ℂ}
    (hg : MemLp g 2 (volume : Measure ℝ)) :
    ∀ᵐ x : ℝ ∂volume, symmCarlesonMaximal g x < ⊤ := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_symmCarlesonMaximal_two_le
  have hlt : eLpNorm (symmCarlesonMaximal g) 2 volume < ⊤ :=
    (hC g hg).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hg.eLpNorm_lt_top)
  have hlint : ∫⁻ x : ℝ, ‖symmCarlesonMaximal g x‖ₑ ^ (2 : ℝ≥0∞).toReal < ⊤ :=
    lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hlt
  filter_upwards [ae_lt_top ((measurable_symmCarlesonMaximal g).eNorm.pow_const _) hlint.ne]
    with x hx
  rw [eNorm_eq_self, ENNReal.toReal_ofNat] at hx
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_rpow_of_pos two_pos] at hx
  exact lt_irrefl ⊤ hx

end MaximalInequality

/-! ### 3. Real-Line Carleson's Theorem: Pointwise Almost-Everywhere Convergence -/

section PointwiseConvergence

/-- **Real-Line Carleson's Theorem on $L^2(\mathbb{R})$**: for every `f : ℝ → ℂ` with
`hf : MemLp f 2 volume`, the symmetric truncated inverse Fourier integrals of its $L^2$
Plancherel transform `𝓕 (hf.toLp f)` converge almost everywhere to `f`. -/
theorem ae_tendsto_symmTruncatedFourierInv_of_memLp_two {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume : Measure ℝ)) :
    ∀ᵐ x : ℝ ∂volume,
      Tendsto
        (fun R : ℝ ↦ symmTruncatedFourierInv R ⇑(𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) x)
        atTop (𝓝 (f x)) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_symmCarlesonMaximal_two_le
  let F : Lp ℂ 2 (volume : Measure ℝ) := hf.toLp f
  let G : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 F
  let E : ℝ → ℝ≥0∞ := fun x ↦
    limsup (fun R : ℝ ↦ ‖symmTruncatedFourierInv R G x - F x‖ₑ) atTop
  obtain ⟨φ, hφ_eLp, _, _⟩ := exists_schwartz_approx_two (Lp.memLp F)
  have hE_null : ∀ t : ℝ≥0∞, 0 < t → t ≠ ⊤ → volume {x : ℝ | t < E x} = 0 :=
    fun t ht0 ht_top ↦ by
    have hbound : ∀ M : ℕ, (t / 2) ^ (2 : ℝ) * volume {x : ℝ | t < E x} ≤
        ((C : ℝ≥0∞) ^ (2 : ℝ) + 1) * eLpNorm ((F : ℝ → ℂ) - (φ M : ℝ → ℂ)) 2 volume ^ (2 : ℝ) :=
      fun M ↦ by
      let φ_hat : 𝓢(ℝ, ℂ) := 𝓕 (φ M)
      let hf_rem : ℝ → ℂ := (F : ℝ → ℂ) - (φ M : ℝ → ℂ)
      let hg_rem : ℝ → ℂ := (G : ℝ → ℂ) - (φ_hat : ℝ → ℂ)
      have hhf_lp : MemLp hf_rem 2 volume := (Lp.memLp F).sub ((φ M).memLp 2 two_ne_zero volume)
      have hhg_lp : MemLp hg_rem 2 volume := (Lp.memLp G).sub (φ_hat.memLp 2 two_ne_zero volume)
      have hplan : eLpNorm hg_rem 2 volume = eLpNorm hf_rem 2 volume := by
        have hae_g : hg_rem =ᵐ[volume]
            ⇑(𝓕 (F - (φ M).toLp 2 volume) : Lp ℂ 2 (volume : Measure ℝ)) := by
          have h1 : (𝓕 (F - (φ M).toLp 2 volume) : Lp ℂ 2 (volume : Measure ℝ)) =
              G - φ_hat.toLp 2 volume := by
            change Lp.fourierTransformₗᵢ ℝ ℂ (F - (φ M).toLp 2 volume) = _
            rw [map_sub]
            exact congrArg (G - ·) (SchwartzMap.toLp_fourier_eq (φ M))
          exact ((EventuallyEq.rfl : (G : ℝ → ℂ) =ᵐ[volume] (G : ℝ → ℂ)).sub
            (φ_hat.coeFn_toLp (p := 2) two_ne_zero volume).symm).trans
            (h1 ▸ (Lp.coeFn_sub G (φ_hat.toLp 2 volume)).symm)
        have hae_f : hf_rem =ᵐ[volume] ⇑(F - (φ M).toLp 2 volume) :=
          ((EventuallyEq.rfl : (F : ℝ → ℂ) =ᵐ[volume] (F : ℝ → ℂ)).sub
            ((φ M).coeFn_toLp (p := 2) two_ne_zero volume).symm).trans
            (Lp.coeFn_sub F ((φ M).toLp 2 volume)).symm
        rw [eLpNorm_congr_ae hae_g, eLpNorm_congr_ae hae_f,
          ← ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _),
          ← Lp.norm_def, ← Lp.norm_def, Lp.norm_fourier_eq]
      have hE_le : ∀ x : ℝ, E x ≤ symmCarlesonMaximal hg_rem x + ‖hf_rem x‖ₑ := fun x ↦ by
        by_cases htop_c : symmCarlesonMaximal hg_rem x + ‖hf_rem x‖ₑ = ⊤
        · rw [htop_c]; exact le_top
        · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
          have hsch : Tendsto
              (fun R : ℝ ↦ ‖symmTruncatedFourierInv R (φ_hat : ℝ → ℂ) x - φ M x‖ₑ)
              atTop (𝓝 0) := by
            have hcoe : (φ_hat : ℝ → ℂ) = 𝓕 (φ M : ℝ → ℂ) := SchwartzMap.fourier_coe (φ M)
            rw [hcoe]
            simpa only [Function.comp_def, eNorm_zero] using
              (continuous_eNorm.tendsto 0).comp
                (tendsto_sub_nhds_zero_iff.mpr (tendsto_symmTruncatedFourierInv_schwartz (φ M) x))
          have hev_ε : ∀ᶠ R : ℝ in atTop,
              ‖symmTruncatedFourierInv R (φ_hat : ℝ → ℂ) x - φ M x‖ₑ < ε :=
            hsch.eventually (gt_mem_nhds (ENNReal.coe_pos.mpr hε))
          refine limsup_le_of_le ⟨0, fun _ _ ↦ bot_le⟩ ?_
          filter_upwards [Ioi_mem_atTop (0 : ℝ), hev_ε] with R hR hRε
          have hsplit : symmTruncatedFourierInv R G x - F x =
              symmTruncatedFourierInv R hg_rem x - hf_rem x +
                (symmTruncatedFourierInv R (φ_hat : ℝ → ℂ) x - φ M x) := by
            have hsub_inv := symmTruncatedFourierInv_sub R
              ((Lp.memLp G).locallyIntegrable (by norm_num))
              (φ_hat.continuous.locallyIntegrable) x
            change symmTruncatedFourierInv R G x - F x =
              symmTruncatedFourierInv R ((G : ℝ → ℂ) - (φ_hat : ℝ → ℂ)) x -
                (F x - φ M x) + _
            rw [hsub_inv]
            ring
          rw [hsplit]
          exact (eNorm_add_le _ _).trans (add_le_add
            (eNorm_sub_le.trans (add_le_add (le_symmCarlesonMaximal hR hg_rem x) le_rfl))
            hRε.le)
      have hsub : {x : ℝ | t < E x} ⊆
          {x : ℝ | t / 2 ≤ ‖symmCarlesonMaximal hg_rem x‖ₑ} ∪
            {x : ℝ | t / 2 ≤ ‖hf_rem x‖ₑ} := fun x hx ↦ by
        by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, eNorm_eq_self] at hnot
        exact (lt_of_lt_of_le hx (hE_le x)).not_ge
          ((ENNReal.add_lt_add hnot.1 hnot.2).trans_eq (ENNReal.add_halves t)).le
      have h1 : (t / 2) ^ (2 : ℝ) * volume {x : ℝ | t / 2 ≤ ‖symmCarlesonMaximal hg_rem x‖ₑ} ≤
          (C * eLpNorm hg_rem 2 volume) ^ (2 : ℝ) := by
        have hm := mul_meas_ge_le_pow_eLpNorm' (f := symmCarlesonMaximal hg_rem) (p := 2)
          volume two_ne_zero ENNReal.ofNat_ne_top (t / 2)
        rw [ENNReal.toReal_ofNat] at hm
        exact hm.trans (ENNReal.rpow_le_rpow (hC hg_rem hhg_lp) zero_le_two)
      have h2 : (t / 2) ^ (2 : ℝ) * volume {x : ℝ | t / 2 ≤ ‖hf_rem x‖ₑ} ≤
          eLpNorm hf_rem 2 volume ^ (2 : ℝ) := by
        have hm := mul_meas_ge_le_pow_eLpNorm' (f := hf_rem) (p := 2)
          volume two_ne_zero ENNReal.ofNat_ne_top (t / 2)
        rwa [ENNReal.toReal_ofNat] at hm
      refine (mul_le_mul_right ((measure_mono hsub).trans (measure_union_le _ _)) _).trans ?_
      rw [mul_add]
      refine (add_le_add h1 h2).trans_eq ?_
      rw [hplan, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, add_mul, one_mul]
    have hrem_tendsto : Tendsto
        (fun M : ℕ ↦ eLpNorm ((F : ℝ → ℂ) - (φ M : ℝ → ℂ)) 2 volume ^ (2 : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos two_pos] using
        ((ENNReal.continuous_rpow_const (y := 2)).tendsto 0).comp hφ_eLp
    have hlim : Tendsto (fun M : ℕ ↦ ((C : ℝ≥0∞) ^ (2 : ℝ) + 1) *
        eLpNorm ((F : ℝ → ℂ) - (φ M : ℝ → ℂ)) 2 volume ^ (2 : ℝ)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hrem_tendsto (Or.inr (ENNReal.add_ne_top.mpr
        ⟨ENNReal.rpow_ne_top_of_nonneg zero_le_two ENNReal.coe_ne_top, ENNReal.one_ne_top⟩))
    exact (mul_eq_zero.mp (le_antisymm (ge_of_tendsto hlim (.of_forall hbound))
      bot_le)).resolve_left
        (ENNReal.rpow_pos (ENNReal.div_pos ht0.ne' ENNReal.ofNat_ne_top)
          (ENNReal.div_ne_top ht_top two_ne_zero)).ne'
  have hE_zero : ∀ᵐ x : ℝ ∂volume, E x = 0 := by
    filter_upwards [ae_all_iff.mpr fun k : ℕ ↦ show ∀ᵐ x : ℝ ∂volume,
        E x ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ by
      rw [ae_iff]
      simpa only [not_le] using hE_null ((k + 1 : ℕ) : ℝ≥0∞)⁻¹
        (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _))
        (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)))] with x hx
    exact le_antisymm
      (ge_of_tendsto (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
        (.of_forall hx)) bot_le
  filter_upwards [hE_zero, hf.coeFn_toLp] with x hx hFx
  rw [← hFx, tendsto_iff_norm_sub_tendsto_zero]
  simpa only [ENNReal.toReal_zero] using
    ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (tendsto_of_le_liminf_of_limsup_le bot_le (by simpa [E] using hx.le))).congr fun R ↦ by
      simp [Function.comp_apply, F, G]

/-- Dual Plancherel form of Carleson's theorem on $L^2(\mathbb{R})$: for every `g : ℝ → ℂ` with
`hg : MemLp g 2 volume`, `symmTruncatedFourierInv R g x` converges almost everywhere as `R → ∞`
to the $L^2$ inverse Fourier transform `(𝓕⁻ (hg.toLp g)) x`. -/
theorem ae_tendsto_symmTruncatedFourierInv_fourierInv_of_memLp_two {g : ℝ → ℂ}
    (hg : MemLp g 2 (volume : Measure ℝ)) :
    ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun R : ℝ ↦ symmTruncatedFourierInv R g x) atTop
        (𝓝 (⇑(𝓕⁻ (hg.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) x)) := by
  let F : Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ (hg.toLp g)
  have hF_lp : MemLp (F : ℝ → ℂ) 2 volume := Lp.memLp F
  have htoLp : hF_lp.toLp (F : ℝ → ℂ) = F := Lp.toLp_coeFn F hF_lp
  have hFG : (𝓕 (hF_lp.toLp (F : ℝ → ℂ)) : Lp ℂ 2 (volume : Measure ℝ)) = hg.toLp g := by
    rw [htoLp]; exact FourierTransform.fourier_fourierInv_eq (hg.toLp g)
  filter_upwards [ae_tendsto_symmTruncatedFourierInv_of_memLp_two hF_lp] with x hx
  rw [hFG] at hx
  exact hx.congr fun R ↦ symmTruncatedFourierInv_congr_ae R hg.coeFn_toLp x

/-- Bundled `Lp` form of Carleson's almost-everywhere Fourier inversion on $L^2(\mathbb{R})$. -/
theorem ae_tendsto_symmTruncatedFourierInv_lp (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun R : ℝ ↦ symmTruncatedFourierInv R ⇑(𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) x)
        atTop (𝓝 (f x)) := by
  have h := ae_tendsto_symmTruncatedFourierInv_of_memLp_two (Lp.memLp f)
  rwa [Lp.toLp_coeFn f (Lp.memLp f)] at h

/-- Almost-everywhere convergence of `symmTruncatedFourierInv R (𝓕 f) x` to `f x` as `R → ∞`
for every `f : ℝ → ℂ` in $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$. -/
theorem ae_tendsto_symmTruncatedFourierInv {f : ℝ → ℂ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun R : ℝ ↦ symmTruncatedFourierInv R (𝓕 f) x) atTop (𝓝 (f x)) := by
  have hae := hf₁.coeFn_fourier_toLp hf₂
  filter_upwards [ae_tendsto_symmTruncatedFourierInv_of_memLp_two hf₂] with x hx
  exact hx.congr fun R ↦ symmTruncatedFourierInv_congr_ae R hae x

/-- Sequential (`n : ℕ`) almost-everywhere convergence of `symmTruncatedFourierInv (n : ℝ) (𝓕 f) x`
to `f x` for `f ∈ L¹(ℝ) ∩ L²(ℝ)`. -/
theorem ae_tendsto_symmTruncatedFourierInv_nat {f : ℝ → ℂ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun n : ℕ ↦ symmTruncatedFourierInv (n : ℝ) (𝓕 f) x) atTop (𝓝 (f x)) := by
  filter_upwards [ae_tendsto_symmTruncatedFourierInv hf₁ hf₂] with x hx
  exact hx.comp tendsto_natCast_atTop_atTop

/-- General $L^2(\mathbb{R})$ angular-frequency Carleson theorem (`R : ℝ` along `atTop`): for
`hf : MemLp f 2 volume`, `angularTruncatedFourierInv R` applied to the angular Plancherel
transform `ξ ↦ (𝓕 (hf.toLp f)) (-ξ / (2π))` converges almost everywhere to `f x`. -/
theorem ae_tendsto_angularTruncatedFourierInv_of_memLp_two {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume : Measure ℝ)) :
    ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun R : ℝ ↦ angularTruncatedFourierInv R
        (fun ξ : ℝ ↦ ⇑(𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) (-ξ / (2 * Real.pi))) x)
        atTop (𝓝 (f x)) := by
  have hdiv : Tendsto (fun R : ℝ ↦ R / (2 * Real.pi)) atTop atTop :=
    tendsto_id.atTop_div_const Real.two_pi_pos
  filter_upwards [ae_tendsto_symmTruncatedFourierInv_of_memLp_two hf] with x hx
  refine (hx.comp hdiv).congr' ?_
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with R hR
  exact (angularTruncatedFourierInv_eq_symmTruncatedFourierInv hR (fun _ ↦ rfl) x).symm

/-- Sequential (`n : ℕ`) general $L^2(\mathbb{R})$ angular-frequency Carleson theorem. -/
theorem ae_tendsto_angularTruncatedFourierInv_nat_of_memLp_two {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume : Measure ℝ)) :
    ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun n : ℕ ↦ angularTruncatedFourierInv (n : ℝ)
        (fun ξ : ℝ ↦ ⇑(𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) (-ξ / (2 * Real.pi))) x)
        atTop (𝓝 (f x)) := by
  filter_upwards [ae_tendsto_angularTruncatedFourierInv_of_memLp_two hf] with x hx
  exact hx.comp tendsto_natCast_atTop_atTop

/-- Almost-everywhere angular-frequency Fourier inversion (`R : ℝ` along `atTop`) for
`f : ℝ → ℂ` in $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$. -/
theorem ae_tendsto_angularTruncatedFourierInv {f : ℝ → ℂ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun R : ℝ ↦ angularTruncatedFourierInv R
        (fun ξ : ℝ ↦ ∫ y : ℝ, Complex.exp (↑y * ↑ξ * Complex.I) * f y) x)
        atTop (𝓝 (f x)) := by
  have hdiv : Tendsto (fun R : ℝ ↦ R / (2 * Real.pi)) atTop atTop :=
    tendsto_id.atTop_div_const Real.two_pi_pos
  filter_upwards [ae_tendsto_symmTruncatedFourierInv hf₁ hf₂] with x hx
  refine (hx.comp hdiv).congr' ?_
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with R hR
  exact (angularTruncatedFourierInv_fourier_eq hR f x).symm

/-- Sequential (`n : ℕ`) almost-everywhere angular-frequency Fourier inversion for
`f : ℝ → ℂ` in $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$. -/
theorem ae_tendsto_angularTruncatedFourierInv_nat {f : ℝ → ℂ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun n : ℕ ↦ angularTruncatedFourierInv (n : ℝ)
        (fun ξ : ℝ ↦ ∫ y : ℝ, Complex.exp (↑y * ↑ξ * Complex.I) * f y) x)
        atTop (𝓝 (f x)) := by
  filter_upwards [ae_tendsto_angularTruncatedFourierInv hf₁ hf₂] with x hx
  exact hx.comp tendsto_natCast_atTop_atTop

/-- Almost-everywhere angular-frequency Fourier inversion (`R : ℝ` along `atTop`) for a
real-valued function `f : ℝ → ℝ` in $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$. -/
theorem ae_tendsto_angularTruncatedFourierInv_ofReal {f : ℝ → ℝ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun R : ℝ ↦ angularTruncatedFourierInv R
        (fun ξ : ℝ ↦ ∫ y : ℝ, Complex.exp (↑y * ↑ξ * Complex.I) * (f y : ℂ)) x)
        atTop (𝓝 (f x : ℂ)) :=
  ae_tendsto_angularTruncatedFourierInv hf₁.ofReal hf₂.ofReal

/-- Sequential (`n : ℕ`) almost-everywhere angular-frequency Fourier inversion for a real-valued
function `f : ℝ → ℝ` in $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$. -/
theorem ae_tendsto_angularTruncatedFourierInv_nat_ofReal {f : ℝ → ℝ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun n : ℕ ↦ angularTruncatedFourierInv (n : ℝ)
        (fun ξ : ℝ ↦ ∫ y : ℝ, Complex.exp (↑y * ↑ξ * Complex.I) * (f y : ℂ)) x)
        atTop (𝓝 (f x : ℂ)) :=
  ae_tendsto_angularTruncatedFourierInv_nat hf₁.ofReal hf₂.ofReal

/-- Real-part almost-everywhere angular-frequency Fourier inversion (`R : ℝ` along `atTop`) in `ℝ`
for a real-valued function `f : ℝ → ℝ` in $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$. -/
theorem ae_tendsto_angularTruncatedFourierInv_re_ofReal {f : ℝ → ℝ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun R : ℝ ↦ (angularTruncatedFourierInv R
        (fun ξ : ℝ ↦ ∫ y : ℝ, Complex.exp (↑y * ↑ξ * Complex.I) * (f y : ℂ)) x).re)
        atTop (𝓝 (f x)) := by
  filter_upwards [ae_tendsto_angularTruncatedFourierInv_ofReal hf₁ hf₂] with x hx
  simpa only [Function.comp_def, Complex.ofReal_re] using
    (Complex.continuous_re.tendsto (f x : ℂ)).comp hx

/-- Sequential (`n : ℕ`) real-part almost-everywhere angular-frequency Fourier inversion in `ℝ`
for a real-valued function `f : ℝ → ℝ` in $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$. -/
theorem ae_tendsto_angularTruncatedFourierInv_re_nat_ofReal {f : ℝ → ℝ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun n : ℕ ↦ (angularTruncatedFourierInv (n : ℝ)
        (fun ξ : ℝ ↦ ∫ y : ℝ, Complex.exp (↑y * ↑ξ * Complex.I) * (f y : ℂ)) x).re)
        atTop (𝓝 (f x)) := by
  filter_upwards [ae_tendsto_angularTruncatedFourierInv_re_ofReal hf₁ hf₂] with x hx
  exact hx.comp tendsto_natCast_atTop_atTop

/-- Almost-everywhere truncated Fourier inversion (`R : ℝ` along `atTop`) of the characteristic
function `charFun (volume.withDensity fun x ↦ ENNReal.ofReal (f x))` for any nonnegative density
`f : ℝ → ℝ` in $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$. -/
theorem ae_tendsto_angularTruncatedFourierInv_charFun_withDensity {f : ℝ → ℝ}
    (hf_nn : 0 ≤ᵐ[volume] f) (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun R : ℝ ↦ angularTruncatedFourierInv R
        (charFun (volume.withDensity fun y ↦ ENNReal.ofReal (f y))) x)
        atTop (𝓝 (f x : ℂ)) := by
  have hcf : charFun (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) =
      fun ξ : ℝ ↦ ∫ y : ℝ, Complex.exp (↑y * ↑ξ * Complex.I) * (f y : ℂ) :=
    funext (charFun_withDensity_ofReal_eq hf_nn hf₁)
  rw [hcf]
  exact ae_tendsto_angularTruncatedFourierInv_ofReal hf₁ hf₂

/-- Sequential (`n : ℕ`) almost-everywhere truncated Fourier inversion of the characteristic
function `charFun (volume.withDensity fun x ↦ ENNReal.ofReal (f x))` for any nonnegative density
`f : ℝ → ℝ` in $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$. -/
theorem ae_tendsto_angularTruncatedFourierInv_nat_charFun_withDensity {f : ℝ → ℝ}
    (hf_nn : 0 ≤ᵐ[volume] f) (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun n : ℕ ↦ angularTruncatedFourierInv (n : ℝ)
        (charFun (volume.withDensity fun y ↦ ENNReal.ofReal (f y))) x)
        atTop (𝓝 (f x : ℂ)) := by
  filter_upwards [ae_tendsto_angularTruncatedFourierInv_charFun_withDensity hf_nn hf₁ hf₂] with x hx
  exact hx.comp tendsto_natCast_atTop_atTop

/-- Real-part almost-everywhere truncated Fourier inversion (`R : ℝ` along `atTop`) of
`charFun (volume.withDensity fun x ↦ ENNReal.ofReal (f x))` for any nonnegative density
`f : ℝ → ℝ` in $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$. -/
theorem ae_tendsto_angularTruncatedFourierInv_re_charFun_withDensity {f : ℝ → ℝ}
    (hf_nn : 0 ≤ᵐ[volume] f) (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun R : ℝ ↦ (angularTruncatedFourierInv R
        (charFun (volume.withDensity fun y ↦ ENNReal.ofReal (f y))) x).re)
        atTop (𝓝 (f x)) := by
  filter_upwards [ae_tendsto_angularTruncatedFourierInv_charFun_withDensity hf_nn hf₁ hf₂] with x hx
  simpa only [Function.comp_def, Complex.ofReal_re] using
    (Complex.continuous_re.tendsto (f x : ℂ)).comp hx

/-- Sequential (`n : ℕ`) real-part almost-everywhere truncated Fourier inversion of
`charFun (volume.withDensity fun x ↦ ENNReal.ofReal (f x))` for any nonnegative density
`f : ℝ → ℝ` in $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$. -/
theorem ae_tendsto_angularTruncatedFourierInv_re_nat_charFun_withDensity {f : ℝ → ℝ}
    (hf_nn : 0 ≤ᵐ[volume] f) (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun n : ℕ ↦ (angularTruncatedFourierInv (n : ℝ)
        (charFun (volume.withDensity fun y ↦ ENNReal.ofReal (f y))) x).re)
        atTop (𝓝 (f x)) := by
  filter_upwards [ae_tendsto_angularTruncatedFourierInv_re_charFun_withDensity hf_nn hf₁ hf₂]
    with x hx
  exact hx.comp tendsto_natCast_atTop_atTop

end PointwiseConvergence

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The indicator function `Set.indicator (Set.Icc (-1 : ℝ) 1) 1` belongs to $L^1(\mathbb{R})$. -/
theorem integrable_indicator_Icc_neg_one_one :
    Integrable ((Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℂ)) volume := by
  have hfin : volume (Set.Icc (-1 : ℝ) 1) < ⊤ := by simp [Real.volume_Icc]
  exact (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := hfin.ne))

/-- The indicator function `Set.indicator (Set.Icc (-1 : ℝ) 1) 1` belongs to $L^2(\mathbb{R})$. -/
theorem memLp_two_indicator_Icc_neg_one_one :
    MemLp ((Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℂ)) 2 volume := by
  have hfin : volume (Set.Icc (-1 : ℝ) 1) < ⊤ := by simp [Real.volume_Icc]
  have h1 : Integrable ((Set.Icc (-1 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := hfin.ne))
  refine (memLp_two_iff_integrable_sq_norm
    integrable_indicator_Icc_neg_one_one.aestronglyMeasurable).mpr ?_
  exact h1.congr (.of_forall fun x ↦ by by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hx])

/-- The Fourier transform `𝓕 (Set.indicator (Set.Icc (-1 : ℝ) 1) 1)` fails $L^1(\mathbb{R})$
integrability, showing that classical $L^1$ Fourier inversion does not apply while Carleson's
theorem does. -/
theorem not_integrable_fourier_indicator_Icc_neg_one_one :
    ¬ Integrable (𝓕 ((Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℂ))) volume := by
  intro hhat
  let f : ℝ → ℂ := (Set.Icc (-1 : ℝ) 1).indicator 1
  have hf_int : Integrable f volume := integrable_indicator_Icc_neg_one_one
  have hcont_inv : Continuous (𝓕⁻ (𝓕 f)) := by
    rw [show 𝓕⁻ (𝓕 f) = fun x : ℝ ↦ 𝓕 (𝓕 f) (-x) from funext (Real.fourierInv_eq_fourier_neg _)]
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hhat).comp continuous_neg
  have hleft : ∀ n : ℕ, 𝓕⁻ (𝓕 f) (1 - 1 / ((n : ℝ) + 2)) = 1 := fun n ↦ by
    set x : ℝ := 1 - 1 / ((n : ℝ) + 2)
    have hx_mem : x ∈ Set.Ioo (-1 : ℝ) 1 := by
      refine ⟨?_, sub_lt_self 1 (by positivity)⟩
      have hle : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith [show x = 1 - 1 / ((n : ℝ) + 2) from rfl]
    have hcont_x : ContinuousAt f x := by
      refine (continuousAt_const (y := (1 : ℂ))).congr ?_
      filter_upwards [Ioo_mem_nhds hx_mem.1 hx_mem.2] with y hy
      exact (Set.indicator_of_mem (Set.Ioo_subset_Icc_self hy) (1 : ℝ → ℂ)).symm
    rw [hf_int.fourierInv_fourier_eq hhat hcont_x]
    exact Set.indicator_of_mem (Set.Ioo_subset_Icc_self hx_mem) (1 : ℝ → ℂ)
  have hright : ∀ n : ℕ, 𝓕⁻ (𝓕 f) (1 + 1 / ((n : ℝ) + 1)) = 0 := fun n ↦ by
    set y : ℝ := 1 + 1 / ((n : ℝ) + 1)
    have hy_gt : 1 < y := lt_add_of_pos_right 1 (by positivity)
    have hcont_y : ContinuousAt f y := by
      refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [Ioi_mem_nhds hy_gt] with z hz
      exact (Set.indicator_of_notMem
        (fun hmem : z ∈ Set.Icc (-1 : ℝ) 1 ↦ not_lt_of_ge hmem.2 hz) (1 : ℝ → ℂ)).symm
    rw [hf_int.fourierInv_fourier_eq hhat hcont_y]
    exact Set.indicator_of_notMem
      (fun hmem : y ∈ Set.Icc (-1 : ℝ) 1 ↦ not_lt_of_ge hmem.2 hy_gt) (1 : ℝ → ℂ)
  have ht_left : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two, sub_zero] using
      tendsto_const_nhds.sub h1
  have ht_right : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hl1 : Tendsto (fun n : ℕ ↦ 𝓕⁻ (𝓕 f) (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 1) := by
    simp_rw [hleft]; exact tendsto_const_nhds
  have hl0 : Tendsto (fun n : ℕ ↦ 𝓕⁻ (𝓕 f) (1 + 1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simp_rw [hright]; exact tendsto_const_nhds
  have heq1 : 𝓕⁻ (𝓕 f) 1 = 1 :=
    tendsto_nhds_unique ((hcont_inv.tendsto 1).comp ht_left) hl1
  have heq0 : 𝓕⁻ (𝓕 f) 1 = 0 :=
    tendsto_nhds_unique ((hcont_inv.tendsto 1).comp ht_right) hl0
  exact one_ne_zero (heq1.symm.trans heq0)

/-- The forward-phase angular Fourier transform of `Set.indicator (Set.Icc (-1 : ℝ) 1) 1` also
fails $L^1(\mathbb{R})$ integrability. -/
theorem not_integrable_angularFourier_indicator_Icc_neg_one_one :
    ¬ Integrable
      (fun ξ : ℝ ↦ ∫ x : ℝ,
        Complex.exp (↑x * ↑ξ * Complex.I) * (Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℂ) x)
      volume := by
  intro hint
  apply not_integrable_fourier_indicator_Icc_neg_one_one
  have heq : (fun ξ : ℝ ↦ ∫ x : ℝ,
      Complex.exp (↑x * ↑ξ * Complex.I) * (Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℂ) x) =
      fun ξ : ℝ ↦ 𝓕 ((Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℂ)) (-ξ / (2 * Real.pi)) :=
    funext fun ξ ↦ (fourier_neg_div_two_pi_eq_integral _ ξ).symm
  rw [heq] at hint
  have hcomp := (integrable_comp_mul_left_iff
    (fun ξ : ℝ ↦ 𝓕 ((Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℂ)) (-ξ / (2 * Real.pi)))
    (neg_ne_zero.mpr Real.two_pi_pos.ne')).mpr hint
  refine hcomp.congr (.of_forall fun η ↦ ?_)
  dsimp only [Function.comp_apply]
  exact congrArg (𝓕 ((Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℂ)))
    (by field_simp [Real.two_pi_pos.ne'])

/-- Active witness: `symmTruncatedFourierInv R` recovers `Set.indicator (Set.Icc (-1 : ℝ) 1) 1`
almost everywhere as `R → ∞`, despite its Fourier transform failing $L^1(\mathbb{R})$
integrability. -/
theorem ae_tendsto_symmTruncatedFourierInv_indicator_Icc_neg_one_one :
    ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun R : ℝ ↦
        symmTruncatedFourierInv R (𝓕 ((Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℂ))) x)
        atTop (𝓝 ((Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℂ) x)) :=
  ae_tendsto_symmTruncatedFourierInv integrable_indicator_Icc_neg_one_one
    memLp_two_indicator_Icc_neg_one_one

/-- Active witness: `angularTruncatedFourierInv R` recovers `Set.indicator (Set.Icc (-1 : ℝ) 1) 1`
almost everywhere as `R → ∞`. -/
theorem ae_tendsto_angularTruncatedFourierInv_indicator_Icc_neg_one_one :
    ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun R : ℝ ↦ angularTruncatedFourierInv R
        (fun ξ : ℝ ↦ ∫ y : ℝ, Complex.exp (↑y * ↑ξ * Complex.I) *
          (Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℂ) y) x)
        atTop (𝓝 ((Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℂ) x)) :=
  ae_tendsto_angularTruncatedFourierInv integrable_indicator_Icc_neg_one_one
    memLp_two_indicator_Icc_neg_one_one

/-- Negative $L^2(\mathbb{R})$ witness: the nonzero constant function `fun _ : ℝ ↦ (1 : ℂ)` does
not belong to $L^2(\mathbb{R})$. -/
theorem not_memLp_two_const_one_real :
    ¬ MemLp (fun _ : ℝ ↦ (1 : ℂ)) 2 (volume : Measure ℝ) := by
  rw [memLp_const_iff ENNReal.ofNat_ne_top]
  simp

/-- Pointwise blowup witness: at `x = 0`, `symmCarlesonMaximal (fun _ : ℝ ↦ (1 : ℂ)) 0 = ⊤`,
demonstrating that `symmCarlesonMaximal` is unbounded on $L^\infty(\mathbb{R})$ without $L^2$
decay. -/
theorem symmCarlesonMaximal_const_one_zero_eq_top :
    symmCarlesonMaximal (fun _ : ℝ ↦ (1 : ℂ)) 0 = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun a ha ↦ ?_
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt ha.ne
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have heval : symmTruncatedFourierInv ((n : ℝ) + 1) (fun _ : ℝ ↦ (1 : ℂ)) 0 =
      ((2 * ((n : ℝ) + 1) : ℝ) : ℂ) := by
    rw [symmTruncatedFourierInv_def]
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      setIntegral_const, Measure.real, Real.volume_Icc, sub_neg_eq_add, ← two_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * ((n : ℝ) + 1)), Complex.real_smul, mul_one]
  have hge := le_symmCarlesonMaximal hpos (fun _ : ℝ ↦ (1 : ℂ)) 0
  rw [heval, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hge
  refine hn.trans_le (le_trans ?_ hge)
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Witnesses

end MeasureTheory

end
