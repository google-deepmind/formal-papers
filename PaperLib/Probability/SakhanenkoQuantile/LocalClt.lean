/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SakhanenkoQuantile.Quantile

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Cramér Local Central Limit Theorem and Chernoff Density Bounds for Smooth Sakhanenko Sums

This module establishes the exact pointwise exponential-tilting identity for the Fourier-inversion
density `Measure.charFunDensity` of a smooth Sakhanenko sum `ProbabilityTheory.finsetSumLaw μ`,
characteristic-function Taylor and Feller modulus bounds for centered tilted Sakhanenko summands on
`|h| ≤ 1 / 120` and `|t| ≤ 1 / 120`, a global Chernoff upper bound on
`(finsetSumLaw μ).charFunDensity x`, and a uniform Cramér local central limit theorem at the tilted
mean `μh = deriv (cgf id (finsetSumLaw μ)) h`.

## Main declarations

* `ProbabilityTheory.IsSmoothSakhanenkoSum.integrable_charFunDensity_tilted`,
  `ProbabilityTheory.IsSmoothSakhanenkoSum.integrable_charFunDensity_finsetSumLaw`:
  Lebesgue integrability of the Fourier-inversion densities of `finsetSumLaw μ` and its exponential
  tilts.
* `ProbabilityTheory.IsSmoothSakhanenkoSum.tilted_charFunDensity_eq_of_abs_lt`,
  `ProbabilityTheory.tilted_charFunDensity_eq`,
  `ProbabilityTheory.charFunDensity_eq_exp_neg_mul_tilted`:
  exact pointwise identity
  `((finsetSumLaw μ).tilted (h * ·)).charFunDensity x =
    exp (h * x - cgf id (finsetSumLaw μ) h) * (finsetSumLaw μ).charFunDensity x`
  for every `x : ℝ`.
* `ProbabilityTheory.cexp_mul_charFun_tilted_finsetSumLaw_eq_prod`,
  `ProbabilityTheory.norm_charFun_tilted_finsetSumLaw_le_exp`,
  `ProbabilityTheory.norm_cexp_mul_charFun_tilted_finsetSumLaw_sub_exp_le`:
  factorization and quantitative Gaussian characteristic-function bounds for centered tilted
  Sakhanenko summands on `|h| ≤ 1 / 120` and `|t| ≤ 1 / 120`.
* `ProbabilityTheory.sakhanenko_charFunDensity_chernoff_le_explicit`,
  `ProbabilityTheory.sakhanenko_charFunDensity_chernoff_le`:
  global Chernoff upper bound on `(finsetSumLaw μ).charFunDensity x`.
* `ProbabilityTheory.sakhanenko_charFunDensity_local_clt_explicit`,
  `ProbabilityTheory.sakhanenko_charFunDensity_local_clt`,
  `ProbabilityTheory.sakhanenko_charFunDensity_pos_of_local_clt`:
  uniform Cramér local central limit theorem at `deriv (cgf id (finsetSumLaw μ)) h` and strict
  positivity / saddlepoint lower bound for `(finsetSumLaw μ).charFunDensity`.

## References

* Ion Grama, Michael Nussbaum, *A functional Hungarian construction for sums of independent
  random variables*, arXiv:2412.15043 (2002) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Exact Pointwise Tilted Fourier Inversion Formula -/

section TiltedDensity

/-- For `|h| < lam`, the continuous Fourier-inversion density of `(finsetSumLaw μ).tilted (h * ·)`
is Lebesgue integrable on `ℝ`. -/
theorem IsSmoothSakhanenkoSum.integrable_charFunDensity_tilted
    {n : ℕ} {μ : Fin n → Measure ℝ} {lam mu h : ℝ}
    (hs : IsSmoothSakhanenkoSum μ lam mu) (hh : |h| < lam) :
    Integrable (((finsetSumLaw μ).tilted (h * ·)).charFunDensity) volume := by
  have _ : IsProbabilityMeasure (finsetSumLaw μ) := hs.1.isProbabilityMeasure_sum
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (h * x)) (finsetSumLaw μ) :=
    hs.1.integrable_exp_mul_finsetSumLaw hh.le
  have _ : IsProbabilityMeasure ((finsetSumLaw μ).tilted (h * ·)) :=
    isProbabilityMeasure_tilted hint_exp
  exact TauCeti.MeasureTheory.integrable_of_eq_withDensity
    (Measure.eq_withDensity_charFunDensity (hs.integrable_charFun_tilted hh))
    Measure.continuous_charFunDensity.aemeasurable
    (ae_of_all _ Measure.charFunDensity_nonneg)

/-- The continuous Fourier-inversion density of a smooth Sakhanenko sum law `finsetSumLaw μ` is
Lebesgue integrable on `ℝ`. -/
theorem IsSmoothSakhanenkoSum.integrable_charFunDensity_finsetSumLaw
    {n : ℕ} {μ : Fin n → Measure ℝ} {lam mu : ℝ}
    (hs : IsSmoothSakhanenkoSum μ lam mu) :
    Integrable ((finsetSumLaw μ).charFunDensity) volume := by
  have _ : IsProbabilityMeasure (finsetSumLaw μ) := hs.1.isProbabilityMeasure_sum
  exact TauCeti.MeasureTheory.integrable_of_eq_withDensity
    hs.eq_withDensity_charFunDensity_finsetSumLaw
    Measure.continuous_charFunDensity.aemeasurable
    (ae_of_all _ Measure.charFunDensity_nonneg)

/-- Exact pointwise exponential-tilting formula for `Measure.charFunDensity` of a smooth Sakhanenko
sum across the entire open exponential-moment strip `|h| < lam`. -/
theorem IsSmoothSakhanenkoSum.tilted_charFunDensity_eq_of_abs_lt
    {n : ℕ} {μ : Fin n → Measure ℝ} {lam mu h : ℝ}
    (hs : IsSmoothSakhanenkoSum μ lam mu) (hh : |h| < lam) (x : ℝ) :
    ((finsetSumLaw μ).tilted (h * ·)).charFunDensity x =
      Real.exp (h * x - cgf id (finsetSumLaw μ) h) * (finsetSumLaw μ).charFunDensity x := by
  let ν : Measure ℝ := finsetSumLaw μ
  let νh : Measure ℝ := ν.tilted (h * ·)
  have _ : IsProbabilityMeasure ν := hs.1.isProbabilityMeasure_sum
  have hint_exp : Integrable (fun y : ℝ ↦ Real.exp (h * y)) ν :=
    hs.1.integrable_exp_mul_finsetSumLaw hh.le
  have _ : IsProbabilityMeasure νh := isProbabilityMeasure_tilted hint_exp
  have hν_wd : ν = volume.withDensity fun y ↦ ENNReal.ofReal (ν.charFunDensity y) :=
    hs.eq_withDensity_charFunDensity_finsetSumLaw
  have hνh_wd : νh = volume.withDensity fun y ↦ ENNReal.ofReal (νh.charFunDensity y) :=
    Measure.eq_withDensity_charFunDensity (hs.integrable_charFun_tilted hh)
  let f₁ : ℝ → ℝ := νh.charFunDensity
  let f₂ : ℝ → ℝ := fun y ↦ Real.exp (h * y - cgf id ν h) * ν.charFunDensity y
  have hf₁_cont : Continuous f₁ := Measure.continuous_charFunDensity
  have hf₂_cont : Continuous f₂ :=
    (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (h * y - cgf id ν h)).mul
      Measure.continuous_charFunDensity
  have hlint_eq : ∀ s : Set ℝ, MeasurableSet s → volume s < ∞ →
      ∫⁻ y in s, ENNReal.ofReal (f₁ y) ∂volume =
        ∫⁻ y in s, ENNReal.ofReal (f₂ y) ∂volume := fun s hs_m _ ↦ by
    have hlhs : ∫⁻ y in s, ENNReal.ofReal (f₁ y) ∂volume = νh s := by
      rw [← withDensity_apply _ hs_m, ← hνh_wd]
    rw [hlhs]
    have hcgf := tilted_mul_apply_cgf' (μ := ν) (X := id) (t := h) hs_m hint_exp
    simp only [id_eq] at hcgf
    let g0 : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (h * y - cgf id ν h))
    have hg0_meas : Measurable g0 := by dsimp only [g0]; fun_prop
    rw [hcgf]
    change ∫⁻ a in s, g0 a ∂ν = ∫⁻ y in s, ENNReal.ofReal (f₂ y) ∂volume
    rw [hν_wd, setLIntegral_withDensity_eq_setLIntegral_mul volume
      Measure.continuous_charFunDensity.measurable.ennreal_ofReal hg0_meas hs_m]
    refine lintegral_congr fun y ↦ ?_
    simp only [Pi.mul_apply, g0, f₂]
    rw [mul_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hae_enn : (fun y ↦ ENNReal.ofReal (f₁ y)) =ᵐ[volume] fun y ↦ ENNReal.ofReal (f₂ y) :=
    ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      hf₁_cont.measurable.ennreal_ofReal hf₂_cont.measurable.ennreal_ofReal hlint_eq
  have hae : f₁ =ᵐ[volume] f₂ := by
    filter_upwards [hae_enn] with y hy
    have h1 : 0 ≤ f₁ y := Measure.charFunDensity_nonneg y
    have h2 : 0 ≤ f₂ y := mul_nonneg (Real.exp_pos _).le (Measure.charFunDensity_nonneg y)
    have hto := congrArg ENNReal.toReal hy
    rwa [ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2] at hto
  exact congrFun ((hf₁_cont.ae_eq_iff_eq volume hf₂_cont).mp hae) x

/-- Pointwise exponential-tilting identity for `Measure.charFunDensity` of a normalized smooth
Sakhanenko sum (`lam = 1`) on `|h| ≤ 1 / 50`: for every `x : ℝ`,
`((finsetSumLaw μ).tilted (h * ·)).charFunDensity x =
  exp (h * x - cgf id (finsetSumLaw μ) h) * (finsetSumLaw μ).charFunDensity x`. -/
theorem tilted_charFunDensity_eq {n : ℕ} {μ : Fin n → Measure ℝ} {mu h : ℝ}
    (hs : IsSmoothSakhanenkoSum μ 1 mu) (hh : |h| ≤ 1 / 50) (x : ℝ) :
    ((finsetSumLaw μ).tilted (h * ·)).charFunDensity x =
      Real.exp (h * x - cgf id (finsetSumLaw μ) h) * (finsetSumLaw μ).charFunDensity x :=
  hs.tilted_charFunDensity_eq_of_abs_lt (lt_of_le_of_lt hh (by norm_num)) x

/-- Inverted pointwise exponential-tilting identity expressing `(finsetSumLaw μ).charFunDensity x`
in terms of the tilted Fourier-inversion density on `|h| ≤ 1 / 50`. -/
theorem charFunDensity_eq_exp_neg_mul_tilted {n : ℕ} {μ : Fin n → Measure ℝ} {mu h : ℝ}
    (hs : IsSmoothSakhanenkoSum μ 1 mu) (hh : |h| ≤ 1 / 50) (x : ℝ) :
    (finsetSumLaw μ).charFunDensity x =
      Real.exp (-(h * x - cgf id (finsetSumLaw μ) h)) *
        ((finsetSumLaw μ).tilted (h * ·)).charFunDensity x := by
  rw [tilted_charFunDensity_eq hs hh x, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_mul]

end TiltedDensity

/-! ### Centered Tilted Summand Characteristic Function Bounds (`|h| ≤ 1 / 120`) -/

section CenteredTiltedCharFun

private lemma charFun_finsetSumLaw_eq_prod {n : ℕ} (ρ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ρ i)] (t : ℝ) :
    charFun (finsetSumLaw ρ) t = ∏ i : Fin n, charFun (ρ i) t := by
  have hsum : Measurable (fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  rw [finsetSumLaw_def, charFun_apply_real, integral_map hsum.aemeasurable (by fun_prop)]
  have hprod : (fun x : Fin n → ℝ ↦
      Complex.exp ((t : ℂ) * ((∑ i : Fin n, x i : ℝ) : ℂ) * Complex.I)) =
      fun x ↦ ∏ i : Fin n, Complex.exp ((t : ℂ) * (x i : ℂ) * Complex.I) := by
    ext x
    rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
  have hpi := integral_fintype_prod_eq_prod (μ := ρ)
    (f := fun (_ : Fin n) (y : ℝ) ↦ Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I))
  rw [hprod, hpi]
  exact Finset.prod_congr rfl fun i _ ↦ (charFun_apply_real t).symm

private lemma charFun_map_sub_const_eq (ν : Measure ℝ) (m t : ℝ) :
    charFun (ν.map (fun z : ℝ ↦ z - m)) t =
      Complex.exp (-((t : ℂ) * (m : ℂ) * Complex.I)) * charFun ν t := by
  rw [charFun_apply_real, charFun_apply_real,
    integral_map (measurable_sub_const m).aemeasurable (by fun_prop), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

/-- Factorization of the phase-shifted tilted sum characteristic function at `μh` into the product
of the centered tilted marginal characteristic functions across `|h| < 1`. -/
theorem cexp_mul_charFun_tilted_finsetSumLaw_eq_prod {n : ℕ} {μ : Fin n → Measure ℝ} {h : ℝ}
    (hs : IsSakhanenkoSum μ 1) (hh : |h| < 1) (t : ℝ) :
    Complex.exp (-((t : ℂ) * ((deriv (cgf id (finsetSumLaw μ)) h : ℝ) : ℂ) * Complex.I)) *
        charFun ((finsetSumLaw μ).tilted (h * ·)) t =
      ∏ i : Fin n,
        charFun (((μ i).tilted (h * ·)).map (fun z ↦ z - deriv (cgf id (μ i)) h)) t := by
  have _ : ∀ i, IsProbabilityMeasure (μ i) := hs.isProbabilityMeasure_coord
  have _ (i : Fin n) : IsProbabilityMeasure ((μ i).tilted (h * ·)) :=
    isProbabilityMeasure_tilted ((hs.cond i).integrable_exp_mul hh.le)
  simp_rw [charFun_map_sub_const_eq]
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← charFun_finsetSumLaw_eq_prod,
    ← tilted_finsetSumLaw hs hh.le, deriv_cgf_finsetSumLaw hs hh]
  congr 2
  rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_neg_distrib]

private lemma centered_tilted_summand_moments {ν : Measure ℝ} (hc : HasSakhanenkoCond ν 1)
    {h : ℝ} (hh : |h| ≤ 1 / 120) :
    let μh := deriv (cgf id ν) h
    let vh := iteratedDeriv 2 (cgf id ν) h
    let νc := (ν.tilted (h * ·)).map (fun z ↦ z - μh)
    IsProbabilityMeasure νc ∧
      Integrable (fun u : ℝ ↦ |u| ^ 3) νc ∧
      (∫ u, u ∂νc = 0) ∧
      (∫ u, u ^ 2 ∂νc = vh) ∧
      (∫ u, |u| ^ 3 ∂νc ≤ 20 * ∫ x, x ^ 2 ∂ν) ∧
      ((1 / 2 : ℝ) * ∫ x, x ^ 2 ∂ν ≤ vh ∧ vh ≤ (3 / 2 : ℝ) * ∫ x, x ^ 2 ∂ν) := by
  intro μh vh νc
  have _ : IsProbabilityMeasure ν := hc.isProbabilityMeasure
  have hh_lt : |h| < 1 := lt_of_le_of_lt hh (by norm_num)
  have hh_50 : |h| ≤ 1 / 50 := hh.trans (by norm_num)
  have hh_half : |h| ≤ 1 / 2 := hh.trans (by norm_num)
  have hmem : h ∈ interior (integrableExpSet id ν) :=
    hc.mem_interior_integrableExpSet_of_abs_lt hh_lt
  have _ : IsProbabilityMeasure (ν.tilted (h * ·)) :=
    isProbabilityMeasure_tilted (interior_subset hmem)
  have hm_sub : Measurable (fun z : ℝ ↦ z - μh) := measurable_sub_const μh
  have hprob_c : IsProbabilityMeasure νc :=
    (Measure.isProbabilityMeasure_map_iff hm_sub.aemeasurable).mpr inferInstance
  have hint3 : Integrable (fun u : ℝ ↦ |u| ^ 3) νc := by
    refine (integrable_map_measure (by fun_prop) hm_sub.aemeasurable).mpr ?_
    have hmem3 : MemLp (fun z : ℝ ↦ z - μh) 3 (ν.tilted (h * ·)) :=
      (memLp_tilted_mul hmem 3).sub (memLp_const μh)
    have hnorm := hmem3.integrable_norm_rpow (by norm_num) (by norm_num)
    exact hnorm.congr (ae_of_all _ fun z ↦ by
      simp only [Function.comp_def, Real.norm_eq_abs, ENNReal.toReal_ofNat]
      exact Real.rpow_natCast |z - μh| 3)
  have hmean : ∫ u, u ∂νc = 0 := by
    rw [integral_map hm_sub.aemeasurable
      (measurable_id' : Measurable fun u : ℝ ↦ u).aestronglyMeasurable]
    have hid_int : Integrable (fun z : ℝ ↦ z) (ν.tilted (h * ·)) :=
      (memLp_tilted_mul hmem 1).integrable le_rfl
    rw [integral_sub hid_int (integrable_const _), integral_const, probReal_univ, one_smul]
    have hm1 := integral_tilted_mul_self hmem
    simp only [id_eq] at hm1
    dsimp only [μh]; linarith
  have hsq : ∫ u, u ^ 2 ∂νc = vh := by
    rw [integral_map hm_sub.aemeasurable (by fun_prop)]
    have hvar_eq := variance_tilted_mul hmem
    rw [variance_eq_integral (by fun_prop)] at hvar_eq
    have hm1 := integral_tilted_mul_self hmem
    simp only [id_eq] at hm1 hvar_eq
    simpa only [μh, vh, hm1] using hvar_eq
  have hcube : ∫ u, |u| ^ 3 ∂νc ≤ 20 * ∫ x, x ^ 2 ∂ν := by
    rw [integral_map hm_sub.aemeasurable (by fun_prop)]
    exact hc.integral_abs_sub_deriv_cgf_cube_tilted_le hh_half
  exact ⟨hprob_c, hint3, hmean, hsq, hcube, hc.iteratedDeriv_two_cgf_bounds hh_50⟩

private lemma single_centered_tilted_charFun_bounds {ν : Measure ℝ} (hc : HasSakhanenkoCond ν 1)
    {h t : ℝ} (hh : |h| ≤ 1 / 120) (ht : |t| ≤ 1 / 120) :
    let μh := deriv (cgf id ν) h
    let vh := iteratedDeriv 2 (cgf id ν) h
    let νc := (ν.tilted (h * ·)).map (fun z ↦ z - μh)
    ‖charFun νc t‖ ≤ Real.exp (-(vh * t ^ 2 / 4)) ∧
      ‖charFun νc t - ((Real.exp (-(vh * t ^ 2 / 2)) : ℝ) : ℂ)‖ ≤
        4 * (∫ x, x ^ 2 ∂ν) * |t| ^ 3 := by
  intro μh vh νc
  obtain ⟨hprob_c, hint3, hmean, hsq, hcube, hvh_lo, hvh_hi⟩ :=
    centered_tilted_summand_moments hc hh
  have _ : IsProbabilityMeasure νc := hprob_c
  have hint3' : Integrable (fun u : ℝ ↦ |u| ^ 3) νc := hint3
  have hmean' : ∫ u, u ∂νc = 0 := hmean
  have hsq' : ∫ u, u ^ 2 ∂νc = vh := hsq
  set σ2 : ℝ := ∫ x, x ^ 2 ∂ν
  have hσ2_pos : 0 < σ2 := hc.integral_sq_pos
  have hσ2_le_one : σ2 ≤ 1 := hc.integral_sq_le_one
  set γ : ℝ := ∫ u, |u| ^ 3 ∂νc
  have hγ_nn : 0 ≤ γ := integral_nonneg fun u ↦ pow_nonneg (abs_nonneg u) 3
  constructor
  · have hfell := norm_charFun_le_exp_of_integral_eq_zero hint3' hmean' t
    rw [hsq'] at hfell
    refine hfell.trans (Real.exp_le_exp.mpr ?_)
    have hcube_t : |t| ^ 3 = t ^ 2 * |t| := by rw [pow_succ, sq_abs]
    have htγ : (2 / 3 : ℝ) * |t| * γ ≤ vh / 4 := by
      have hcube' : γ ≤ 20 * σ2 := hcube
      have hlo' : (1 / 2 : ℝ) * σ2 ≤ vh := hvh_lo
      calc (2 / 3 : ℝ) * |t| * γ ≤ (2 / 3 : ℝ) * (1 / 120 : ℝ) * (20 * σ2) := by gcongr
        _ = (1 / 9 : ℝ) * σ2 := by ring
        _ ≤ vh / 4 := by linarith
    rw [hcube_t]; nlinarith [sq_nonneg t]
  · have hpoly_eq : charFunTaylorPoly νc 2 t = ((1 - vh * t ^ 2 / 2 : ℝ) : ℂ) := by
      rw [charFunTaylorPoly_succ, charFunTaylorPoly_succ, charFunTaylorPoly_zero_left]
      simp only [zero_add, pow_one, hmean', probReal_univ, Complex.ofReal_one,
        Complex.ofReal_zero, mul_zero, add_zero, show 1 + 1 = 2 from rfl, hsq',
        Nat.factorial_two, Nat.cast_ofNat]
      rw [mul_pow, Complex.I_sq]; push_cast; ring
    have hrem1 : ‖charFun νc t - ((1 - vh * t ^ 2 / 2 : ℝ) : ℂ)‖ ≤
        (20 / 6 : ℝ) * σ2 * |t| ^ 3 := by
      have hcube' : γ ≤ 20 * σ2 := hcube
      rw [← hpoly_eq]
      calc ‖charFun νc t - charFunTaylorPoly νc 2 t‖
          ≤ |t| ^ 3 / ((3 : ℕ).factorial : ℝ) * γ :=
            norm_charFun_sub_charFunTaylorPoly_le (n := 2) hint3' t
        _ = |t| ^ 3 / 6 * γ := by rw [show (3 : ℕ).factorial = 6 by decide]; push_cast; rfl
        _ ≤ |t| ^ 3 / 6 * (20 * σ2) := by gcongr
        _ = (20 / 6 : ℝ) * σ2 * |t| ^ 3 := by ring
    have hlo' : (1 / 2 : ℝ) * σ2 ≤ vh := hvh_lo
    have hhi' : vh ≤ (3 / 2 : ℝ) * σ2 := hvh_hi
    have hvh_nn : 0 ≤ vh := by linarith
    have hvh_sq : vh ^ 2 ≤ 4 * σ2 := by
      have hvh_le_two : vh ≤ 2 := by linarith
      calc vh ^ 2 = vh * vh := sq vh
        _ ≤ (2 * σ2) * 2 := mul_le_mul (by linarith) hvh_le_two hvh_nn (by positivity)
        _ = 4 * σ2 := by ring
    have ht4_le : t ^ 4 ≤ (1 / 120 : ℝ) * |t| ^ 3 := by
      have h4 : t ^ 4 = |t| * |t| ^ 3 :=
        calc t ^ 4 = (t ^ 2) ^ 2 := by ring
          _ = (|t| ^ 2) ^ 2 := by rw [sq_abs]
          _ = |t| * |t| ^ 3 := by ring
      rw [h4]
      exact mul_le_mul_of_nonneg_right ht (pow_nonneg (abs_nonneg t) 3)
    have hrem2 : ‖((1 - vh * t ^ 2 / 2 : ℝ) : ℂ) - ((Real.exp (-(vh * t ^ 2 / 2)) : ℝ) : ℂ)‖ ≤
        (1 / 240 : ℝ) * σ2 * |t| ^ 3 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      calc |1 - vh * t ^ 2 / 2 - Real.exp (-(vh * t ^ 2 / 2))|
          ≤ (vh * t ^ 2 / 2) ^ 2 / 2 := abs_one_sub_sub_exp_neg_le (by positivity)
        _ = vh ^ 2 * t ^ 4 / 8 := by ring
        _ ≤ (4 * σ2) * ((1 / 120 : ℝ) * |t| ^ 3) / 8 := by gcongr
        _ = (1 / 240 : ℝ) * σ2 * |t| ^ 3 := by ring
    rw [show charFun νc t - ((Real.exp (-(vh * t ^ 2 / 2)) : ℝ) : ℂ) =
      (charFun νc t - ((1 - vh * t ^ 2 / 2 : ℝ) : ℂ)) +
      (((1 - vh * t ^ 2 / 2 : ℝ) : ℂ) - ((Real.exp (-(vh * t ^ 2 / 2)) : ℝ) : ℂ)) by ring]
    refine (norm_add_le _ _).trans ?_
    linarith [mul_nonneg hσ2_pos.le (pow_nonneg (abs_nonneg t) 3)]

/-- Sub-Gaussian modulus bound `‖charFun ((finsetSumLaw μ).tilted (h * ·)) t‖ ≤ exp(-vh * t² / 4)`
uniformly across `|h| ≤ 1 / 120` and `|t| ≤ 1 / 120`. -/
theorem norm_charFun_tilted_finsetSumLaw_le_exp {n : ℕ} {μ : Fin n → Measure ℝ} {h t : ℝ}
    (hs : IsSakhanenkoSum μ 1) (hh : |h| ≤ 1 / 120) (ht : |t| ≤ 1 / 120) :
    ‖charFun ((finsetSumLaw μ).tilted (h * ·)) t‖ ≤
      Real.exp (-(iteratedDeriv 2 (cgf id (finsetSumLaw μ)) h * t ^ 2 / 4)) := by
  have hh_lt : |h| < 1 := lt_of_le_of_lt hh (by norm_num)
  let μh : ℝ := deriv (cgf id (finsetSumLaw μ)) h
  rw [← Measure.norm_cexp_mul_charFun (μ := (finsetSumLaw μ).tilted (h * ·)) μh t,
    cexp_mul_charFun_tilted_finsetSumLaw_eq_prod hs hh_lt t, norm_prod]
  calc ∏ i : Fin n,
        ‖charFun (((μ i).tilted (h * ·)).map (fun z ↦ z - deriv (cgf id (μ i)) h)) t‖
      ≤ ∏ i : Fin n, Real.exp (-(iteratedDeriv 2 (cgf id (μ i)) h * t ^ 2 / 4)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
          (single_centered_tilted_charFun_bounds (hs.cond i) hh ht).1
    _ = Real.exp (∑ i : Fin n, -(iteratedDeriv 2 (cgf id (μ i)) h * t ^ 2 / 4)) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp (-(iteratedDeriv 2 (cgf id (finsetSumLaw μ)) h * t ^ 2 / 4)) := by
        rw [iteratedDeriv_cgf_finsetSumLaw hs hh_lt 2]
        congr 1
        rw [show -((∑ i : Fin n, iteratedDeriv 2 (cgf id (μ i)) h) * t ^ 2 / 4) =
            (∑ i : Fin n, iteratedDeriv 2 (cgf id (μ i)) h) * (-(t ^ 2 / 4)) by ring,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Second-order Gaussian approximation for the phase-shifted tilted characteristic function of
`finsetSumLaw μ` on `|h| ≤ 1 / 120` and `|t| ≤ 1 / 120`, with error bounded by
`8 * Bsq * |t| ^ 3 * exp(-vh * t² / 4)` and no lower bound on `B` or `n`. -/
theorem norm_cexp_mul_charFun_tilted_finsetSumLaw_sub_exp_le
    {n : ℕ} {μ : Fin n → Measure ℝ} {h t : ℝ}
    (hs : IsSakhanenkoSum μ 1) (hh : |h| ≤ 1 / 120) (ht : |t| ≤ 1 / 120) :
    let μh : ℝ := deriv (cgf id (finsetSumLaw μ)) h
    let vh : ℝ := iteratedDeriv 2 (cgf id (finsetSumLaw μ)) h
    let Bsq : ℝ := ∫ x, x ^ 2 ∂finsetSumLaw μ
    ‖Complex.exp (-((t : ℂ) * (μh : ℂ) * Complex.I)) *
        charFun ((finsetSumLaw μ).tilted (h * ·)) t -
      ((Real.exp (-(vh * t ^ 2 / 2)) : ℝ) : ℂ)‖ ≤
      8 * Bsq * |t| ^ 3 * Real.exp (-(vh * t ^ 2 / 4)) := by
  intro μh vh Bsq
  have hh_lt : |h| < 1 := lt_of_le_of_lt hh (by norm_num)
  have hh_50 : |h| ≤ 1 / 50 := hh.trans (by norm_num)
  let a (i : Fin n) : ℂ :=
    charFun (((μ i).tilted (h * ·)).map (fun z ↦ z - deriv (cgf id (μ i)) h)) t
  let vh_i (i : Fin n) : ℝ := iteratedDeriv 2 (cgf id (μ i)) h
  let b (i : Fin n) : ℂ := ((Real.exp (-(vh_i i * t ^ 2 / 2)) : ℝ) : ℂ)
  let M (i : Fin n) : ℝ := Real.exp (-(vh_i i * t ^ 2 / 4))
  have hvh_eq : vh = ∑ i : Fin n, vh_i i := iteratedDeriv_cgf_finsetSumLaw hs hh_lt 2
  have ha_le : ∀ i ∈ (Finset.univ : Finset (Fin n)), ‖a i‖ ≤ M i := fun i _ ↦
    (single_centered_tilted_charFun_bounds (hs.cond i) hh ht).1
  have hb_le : ∀ i ∈ (Finset.univ : Finset (Fin n)), ‖b i‖ ≤ M i := fun i _ ↦ by
    dsimp only [b, M]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hvi_lo := ((hs.cond i).iteratedDeriv_two_cgf_bounds hh_50).1
    have hvi_nn : 0 ≤ vh_i i := by linarith [(hs.cond i).integral_sq_pos]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
  have hexp_q : Real.exp (1 / 4 : ℝ) ≤ 2 := by
    have hneg : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    rw [Real.exp_neg] at hneg
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) hneg
    rw [inv_inv] at hinv; linarith
  have hM_erase : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      ∏ j ∈ Finset.univ.erase k, M j ≤ 2 * Real.exp (-(vh * t ^ 2 / 4)) := fun k hk ↦ by
    dsimp only [M]
    rw [← Real.exp_sum]
    have hsum_er : (∑ j ∈ Finset.univ.erase k, -(vh_i j * t ^ 2 / 4)) =
        vh_i k * t ^ 2 / 4 + -(vh * t ^ 2 / 4) := by
      have Hadd := Finset.sum_erase_add Finset.univ (fun j ↦ -(vh_i j * t ^ 2 / 4)) hk
      have htot : (∑ j : Fin n, -(vh_i j * t ^ 2 / 4)) = -(vh * t ^ 2 / 4) := by
        rw [hvh_eq, show -((∑ i : Fin n, vh_i i) * t ^ 2 / 4) =
            (∑ i : Fin n, vh_i i) * (-(t ^ 2 / 4)) by ring, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    rw [hsum_er, Real.exp_add]
    have hvk_hi := ((hs.cond k).iteratedDeriv_two_cgf_bounds hh_50).2
    have hvk_le_two : vh_i k ≤ 2 := by
      linarith [(hs.cond k).integral_sq_le_one, (hs.cond k).integral_sq_pos]
    have hvk_nn : 0 ≤ vh_i k := by
      linarith [((hs.cond k).iteratedDeriv_two_cgf_bounds hh_50).1, (hs.cond k).integral_sq_pos]
    have ht_sq : t ^ 2 ≤ (1 / 120 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2
    have harg_le : vh_i k * t ^ 2 / 4 ≤ 1 / 4 := by
      calc vh_i k * t ^ 2 / 4 ≤ 2 * (1 / 120 : ℝ) ^ 2 / 4 := by
            nlinarith [sq_nonneg t]
        _ ≤ 1 / 4 := by norm_num
    exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr harg_le).trans hexp_q)
      (Real.exp_nonneg _)
  have hb_prod : ((Real.exp (-(vh * t ^ 2 / 2)) : ℝ) : ℂ) = ∏ i : Fin n, b i := by
    dsimp only [b]
    rw [← Complex.ofReal_prod, ← Real.exp_sum]
    congr 2
    rw [hvh_eq, show -((∑ i : Fin n, vh_i i) * t ^ 2 / 2) =
        (∑ i : Fin n, vh_i i) * (-(t ^ 2 / 2)) by ring, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [cexp_mul_charFun_tilted_finsetSumLaw_eq_prod hs hh_lt t, hb_prod]
  calc ‖∏ i : Fin n, a i - ∏ i : Fin n, b i‖
      ≤ ∑ k : Fin n, (∏ j ∈ Finset.univ.erase k, M j) * ‖a k - b k‖ :=
        norm_prod_sub_prod_le_sum_erase Finset.univ ha_le hb_le
    _ ≤ ∑ k : Fin n, (2 * Real.exp (-(vh * t ^ 2 / 4))) *
          (4 * (∫ x, x ^ 2 ∂(μ k)) * |t| ^ 3) :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul (hM_erase k hk)
          (single_centered_tilted_charFun_bounds (hs.cond k) hh ht).2
          (norm_nonneg _) (by positivity)
    _ = 8 * (∑ k : Fin n, ∫ x, x ^ 2 ∂(μ k)) * |t| ^ 3 * Real.exp (-(vh * t ^ 2 / 4)) := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = 8 * Bsq * |t| ^ 3 * Real.exp (-(vh * t ^ 2 / 4)) := by
        dsimp only [Bsq]; rw [hs.integral_sq_finsetSumLaw]

end CenteredTiltedCharFun

/-! ### Global Chernoff Density Upper Bound and Uniform Cramér Local CLT -/

section MainTheorems

private lemma compl_Icc_neg_eq (δ : ℝ) : (Icc (-δ) δ)ᶜ = {t : ℝ | δ < |t|} := by
  ext t
  simp only [mem_compl_iff, mem_Icc, mem_ofPred_eq, ← abs_le, not_le]

private lemma setIntegral_norm_charFun_tilted_gt_le {n : ℕ} {μ : Fin n → Measure ℝ} {mu h : ℝ}
    (hs : IsSmoothSakhanenkoSum μ 1 mu) (hh : |h| ≤ 1 / 120) :
    ∫ t in {t : ℝ | (1 / 120 : ℝ) < |t|}, ‖charFun ((finsetSumLaw μ).tilted (h * ·)) t‖ ≤
      120 * mu / ∫ x, x ^ 2 ∂finsetSumLaw μ := by
  obtain ⟨hs1, hmu, hcf⟩ := (isSmoothSakhanenkoSum_def _ _ _).mp hs
  set Bsq : ℝ := ∫ x, x ^ 2 ∂finsetSumLaw μ
  have hBsq_pos : 0 < Bsq := hs1.integral_sq_finsetSumLaw_pos
  set s : Set ℝ := {t : ℝ | (1 / 120 : ℝ) < |t|}
  let φ : ℝ → ℂ := charFun ((finsetSumLaw μ).tilted (h * ·))
  have hint : Integrable (fun t : ℝ ↦ ‖φ t‖) (volume.restrict s) :=
    (hs.integrable_charFun_tilted (lt_of_le_of_lt hh (by norm_num))).norm.integrableOn
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t ↦ norm_nonneg (φ t))
    hint.aestronglyMeasurable]
  have henorm : (fun t : ℝ ↦ ENNReal.ofReal ‖φ t‖) = fun t ↦ ‖φ t‖ₑ :=
    funext fun t ↦ ofReal_norm (φ t)
  rw [henorm]
  have htail := hcf (1 / 120) ⟨by norm_num, by norm_num⟩ h hh
  have hle := (ENNReal.toReal_mono ENNReal.ofReal_ne_top htail).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
  refine hle.trans_eq ?_
  field_simp [hBsq_pos.ne']

private lemma integral_exp_neg_div_eight_le (Bsq : ℝ) :
    ∫ t : ℝ, Real.exp (-(Bsq / 8) * t ^ 2) ≤ 6 / Real.sqrt Bsq := by
  rw [integral_gaussian (Bsq / 8), show Real.pi / (Bsq / 8) = 8 * Real.pi / Bsq by ring,
    Real.sqrt_div (by positivity)]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg Bsq)
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩

private lemma setIntegral_Icc_abs_cube_mul_exp_le {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) :
    ∫ t in Icc (-δ) δ, |t| ^ 3 * Real.exp (-a * t ^ 2) ≤ 1 / a ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ |t| ^ 3 * Real.exp (-a * t ^ 2)
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hsplit : ∫ t in Icc (-δ) δ, f t = 2 * ∫ t in (0 : ℝ)..δ, t ^ 3 * Real.exp (-a * t ^ 2) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (-δ) 0) (hf_cont.intervalIntegrable 0 δ)]
    have hneg : ∫ t in (-δ)..(0 : ℝ), f t = ∫ t in (0 : ℝ)..δ, f t := by
      have hc := intervalIntegral.integral_comp_neg f (a := 0) (b := δ)
      simp only [neg_zero] at hc
      rw [← hc]
      exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [f]; rw [abs_neg, neg_sq]
    have hpos : ∫ t in (0 : ℝ)..δ, f t = ∫ t in (0 : ℝ)..δ, t ^ 3 * Real.exp (-a * t ^ 2) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hδ] at ht
      dsimp only [f]; rw [abs_of_nonneg ht.1]
    rw [hneg, hpos]; ring
  rw [hsplit]
  have hexp_d (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.exp (-a * s ^ 2))
      (Real.exp (-a * t ^ 2) * (-2 * a * t)) t := by
    convert (((hasDerivAt_pow 2 t).const_mul (-a))).exp using 2
    ring
  let F : ℝ → ℝ := fun s ↦ -(s ^ 2 / (2 * a) + 1 / (2 * a ^ 2)) * Real.exp (-a * s ^ 2)
  have hd (t : ℝ) (_ : t ∈ uIcc (0 : ℝ) δ) :
      HasDerivAt F (t ^ 3 * Real.exp (-a * t ^ 2)) t := by
    have hpoly : HasDerivAt (fun s : ℝ ↦ -(s ^ 2 / (2 * a) + 1 / (2 * a ^ 2)))
        (-(t / a)) t := by
      convert (((hasDerivAt_pow 2 t).div_const (2 * a)).add
        (hasDerivAt_const t (1 / (2 * a ^ 2)))).neg using 1
      field_simp [ha.ne']; ring
    refine (hpoly.mul (hexp_d t)).congr_deriv ?_
    field_simp [ha.ne']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 3 * Real.exp (-a * t ^ 2)).intervalIntegrable 0 δ)]
  dsimp only [F]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_add,
    mul_zero, Real.exp_zero, mul_one, sub_neg_eq_add]
  have hnn : 0 ≤ (δ ^ 2 / (2 * a) + 1 / (2 * a ^ 2)) * Real.exp (-a * δ ^ 2) := by positivity
  have hval : 2 * (1 / (2 * a ^ 2)) = 1 / a ^ 2 := by ring
  linarith

/-- Explicit global Chernoff upper bound for the Fourier-inversion density of a normalized smooth
Sakhanenko sum (`lam = 1`): whenever `1 ≤ B` (`B = √(∫ y² ∂finsetSumLaw μ)`) and `|h| ≤ 1 / 120`,
every `x : ℝ` satisfies
`(finsetSumLaw μ).charFunDensity x ≤ 20 * ((1 + mu) / B) * exp (-(h * x - cgf id ν h))`. -/
theorem sakhanenko_charFunDensity_chernoff_le_explicit
    {n : ℕ} {μ : Fin n → Measure ℝ} {mu h : ℝ}
    (hs : IsSmoothSakhanenkoSum μ 1 mu)
    (hB : 1 ≤ Real.sqrt (∫ y, y ^ 2 ∂finsetSumLaw μ))
    (hh : |h| ≤ 1 / 120) (x : ℝ) :
    let Bsq : ℝ := ∫ y, y ^ 2 ∂finsetSumLaw μ
    let B : ℝ := Real.sqrt Bsq
    (finsetSumLaw μ).charFunDensity x ≤
      20 * ((1 + mu) / B) * Real.exp (-(h * x - cgf id (finsetSumLaw μ) h)) := by
  intro Bsq B
  have hmu : 0 < mu := ((isSmoothSakhanenkoSum_def _ _ _).mp hs).2.1
  have hBsq_pos : 0 < Bsq := hs.1.integral_sq_finsetSumLaw_pos
  have hB_pos : 0 < B := Real.sqrt_pos.mpr hBsq_pos
  have hB_sq : B ^ 2 = Bsq := Real.sq_sqrt hBsq_pos.le
  have hB_le_Bsq : B ≤ Bsq := by nlinarith [hB]
  let νh : Measure ℝ := (finsetSumLaw μ).tilted (h * ·)
  rw [charFunDensity_eq_exp_neg_mul_tilted hs (hh.trans (by norm_num)) x,
    mul_comm (Real.exp _)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hcf_int : Integrable (fun t : ℝ ↦ ‖charFun νh t‖) volume :=
    (hs.integrable_charFun_tilted (lt_of_le_of_lt hh (by norm_num))).norm
  let δ₀ : ℝ := 1 / 120
  have hsplit : ∫ t : ℝ, ‖charFun νh t‖ =
      (∫ t in Icc (-δ₀) δ₀, ‖charFun νh t‖) +
        ∫ t in {t : ℝ | δ₀ < |t|}, ‖charFun νh t‖ := by
    rw [← compl_Icc_neg_eq δ₀, integral_add_compl measurableSet_Icc hcf_int]
  have hvh_lo : (1 / 2 : ℝ) * Bsq ≤ iteratedDeriv 2 (cgf id (finsetSumLaw μ)) h :=
    (iteratedDeriv_two_cgf_finsetSumLaw_bounds hs.1 (hh.trans (by norm_num))).1
  have hg_int : Integrable (fun t : ℝ ↦ Real.exp (-(Bsq / 8) * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by positivity)
  have hinner : ∫ t in Icc (-δ₀) δ₀, ‖charFun νh t‖ ≤ 6 / B := by
    calc ∫ t in Icc (-δ₀) δ₀, ‖charFun νh t‖
        ≤ ∫ t in Icc (-δ₀) δ₀, Real.exp (-(Bsq / 8) * t ^ 2) := by
          refine setIntegral_mono_on hcf_int.integrableOn hg_int.integrableOn measurableSet_Icc
            fun t ht ↦ ?_
          exact (norm_charFun_tilted_finsetSumLaw_le_exp hs.1 hh (abs_le.mpr ht)).trans
            (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t]))
      _ ≤ ∫ t : ℝ, Real.exp (-(Bsq / 8) * t ^ 2) :=
          setIntegral_le_integral hg_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      _ ≤ 6 / B := integral_exp_neg_div_eight_le Bsq
  have houter : ∫ t in {t : ℝ | δ₀ < |t|}, ‖charFun νh t‖ ≤ 120 * mu / B :=
    (setIntegral_norm_charFun_tilted_gt_le hs hh).trans
      (div_le_div_of_nonneg_left (by positivity) hB_pos hB_le_Bsq)
  have h2pi_inv : (2 * Real.pi)⁻¹ ≤ 1 / 6 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith [Real.pi_gt_three])
  calc νh.charFunDensity x
      ≤ (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖charFun νh t‖ := Measure.charFunDensity_le νh x
    _ ≤ (1 / 6 : ℝ) * (6 / B + 120 * mu / B) := by
        rw [hsplit]
        exact mul_le_mul h2pi_inv (add_le_add hinner houter)
          (add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
            (integral_nonneg fun _ ↦ norm_nonneg _)) (by norm_num)
    _ = (1 + 20 * mu) / B := by ring
    _ ≤ 20 * ((1 + mu) / B) := by
        rw [show 20 * ((1 + mu) / B) = (20 + 20 * mu) / B by ring]
        exact div_le_div_of_nonneg_right (by linarith) hB_pos.le

/-- **Global Chernoff Density Upper Bound**: there exists a universal constant `Cup > 0` such that
for any normalized smooth Sakhanenko sum `IsSmoothSakhanenkoSum μ 1 mu` with `1 ≤ B`, any tilt
parameter `h` with `|h| ≤ 1 / 120`, and any `x : ℝ`,
`(finsetSumLaw μ).charFunDensity x ≤ Cup * ((1 + mu) / B) * exp (-(h * x - cgf id ν h))`. -/
theorem sakhanenko_charFunDensity_chernoff_le :
    ∃ Cup : ℝ, 0 < Cup ∧
      ∀ {n : ℕ} {μ : Fin n → Measure ℝ} {mu : ℝ},
        IsSmoothSakhanenkoSum μ 1 mu →
        let Bsq : ℝ := ∫ y, y ^ 2 ∂finsetSumLaw μ
        let B : ℝ := Real.sqrt Bsq
        1 ≤ B →
        ∀ {h : ℝ}, |h| ≤ 1 / 120 →
        ∀ (x : ℝ),
          (finsetSumLaw μ).charFunDensity x ≤
            Cup * ((1 + mu) / B) * Real.exp (-(h * x - cgf id (finsetSumLaw μ) h)) :=
  ⟨20, by norm_num, fun hs hB _ hh x ↦ sakhanenko_charFunDensity_chernoff_le_explicit hs hB hh x⟩

private lemma inv_two_pi_mul_integral_cexp_neg_sq_re {vh : ℝ} (hvh : 0 < vh) :
    (2 * Real.pi)⁻¹ * (∫ t : ℝ, ((Real.exp (-(vh * t ^ 2 / 2)) : ℝ) : ℂ)).re =
      (Real.sqrt (2 * Real.pi * vh))⁻¹ := by
  rw [integral_complex_ofReal, Complex.ofReal_re,
    show (fun t : ℝ ↦ Real.exp (-(vh * t ^ 2 / 2))) = fun t ↦ Real.exp (-(vh / 2) * t ^ 2) from
      funext fun _ ↦ by congr 1; ring,
    integral_gaussian (vh / 2)]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  rw [show Real.pi / (vh / 2) = (2 * Real.pi) ^ 2 / (2 * Real.pi * vh) by
    field_simp [h2pi_pos.ne', hvh.ne'],
    Real.sqrt_div (by positivity), Real.sqrt_sq h2pi_pos.le]
  field_simp [h2pi_pos.ne']

private lemma setIntegral_norm_cexp_neg_sq_gt_le {Bsq vh : ℝ} (hBsq : 0 < Bsq)
    (hB : 1 ≤ Real.sqrt Bsq) (hvh_lo : (1 / 2 : ℝ) * Bsq ≤ vh) :
    ∫ t in {t : ℝ | (1 / 120 : ℝ) < |t|},
      ‖((Real.exp (-(vh * t ^ 2 / 2)) : ℝ) : ℂ)‖ ≤ 691200 / Bsq := by
  let δ₀ : ℝ := 1 / 120
  let s : Set ℝ := {t : ℝ | δ₀ < |t|}
  have hs_meas : MeasurableSet s := measurableSet_lt measurable_const continuous_abs.measurable
  have hB_pos : 0 < Real.sqrt Bsq := Real.sqrt_pos.mpr hBsq
  have hm_int : Integrable (fun t : ℝ ↦ ‖((Real.exp (-(vh * t ^ 2 / 2)) : ℝ) : ℂ)‖) volume := by
    have hr : Integrable (fun t : ℝ ↦ Real.exp (-(vh * t ^ 2 / 2))) volume := by
      simpa only [show ∀ t : ℝ, -(vh / 2) * t ^ 2 = -(vh * t ^ 2 / 2) from fun _ ↦ by ring] using
        integrable_exp_neg_mul_sq (b := vh / 2) (by linarith)
    exact hr.ofReal.norm
  have hexp_tail : Real.exp (-(Bsq * δ₀ ^ 2 / 8)) ≤ 115200 / Bsq := by
    have hw_pos : 0 < Bsq * δ₀ ^ 2 / 8 := by dsimp only [δ₀]; positivity
    have hexp_ge : Bsq * δ₀ ^ 2 / 8 ≤ Real.exp (Bsq * δ₀ ^ 2 / 8) := by
      linarith [Real.add_one_le_exp (Bsq * δ₀ ^ 2 / 8)]
    rw [Real.exp_neg]
    exact (inv_anti₀ hw_pos hexp_ge).trans_eq
      (by dsimp only [δ₀]; field_simp [hBsq.ne']; ring)
  have hdom_int : Integrable (fun t : ℝ ↦
      Real.exp (-(Bsq * δ₀ ^ 2 / 8)) * Real.exp (-(Bsq / 8) * t ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have h6B : 6 / Real.sqrt Bsq ≤ 6 := (div_le_iff₀ hB_pos).mpr (by linarith)
  calc ∫ t in s, ‖((Real.exp (-(vh * t ^ 2 / 2)) : ℝ) : ℂ)‖
      ≤ ∫ t in s, Real.exp (-(Bsq * δ₀ ^ 2 / 8)) * Real.exp (-(Bsq / 8) * t ^ 2) := by
        refine setIntegral_mono_on hm_int.integrableOn hdom_int.integrableOn hs_meas fun t ht ↦ ?_
        have ht' : δ₀ < |t| := ht
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
        have ht_sq : δ₀ ^ 2 ≤ t ^ 2 := by
          rw [← sq_abs t]; exact pow_le_pow_left₀ (by norm_num) (le_of_lt ht') 2
        refine Real.exp_le_exp.mpr ?_
        calc -(vh * t ^ 2 / 2) ≤ -((1 / 2 : ℝ) * Bsq * t ^ 2 / 2) :=
              neg_le_neg (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hvh_lo (sq_nonneg t)) (by norm_num))
          _ = -(Bsq * t ^ 2 / 8) + -(Bsq * t ^ 2 / 8) := by ring
          _ ≤ -(Bsq * δ₀ ^ 2 / 8) + -(Bsq * t ^ 2 / 8) :=
              add_le_add (neg_le_neg (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left ht_sq hBsq.le) (by norm_num : (0 : ℝ) ≤ 8))) le_rfl
          _ = -(Bsq * δ₀ ^ 2 / 8) + -(Bsq / 8) * t ^ 2 := by ring
    _ ≤ ∫ t : ℝ, Real.exp (-(Bsq * δ₀ ^ 2 / 8)) * Real.exp (-(Bsq / 8) * t ^ 2) :=
        setIntegral_le_integral hdom_int (ae_of_all _ fun _ ↦ by positivity)
    _ = Real.exp (-(Bsq * δ₀ ^ 2 / 8)) * ∫ t : ℝ, Real.exp (-(Bsq / 8) * t ^ 2) :=
        integral_const_mul _ _
    _ ≤ (115200 / Bsq) * 6 :=
        mul_le_mul hexp_tail ((integral_exp_neg_div_eight_le Bsq).trans h6B)
          (integral_nonneg fun _ ↦ (Real.exp_pos _).le) (by positivity)
    _ = 691200 / Bsq := by ring

/-- Explicit uniform Cramér local central limit theorem at the tilted mean
`μh = deriv (cgf id (finsetSumLaw μ)) h` for a normalized smooth Sakhanenko sum (`lam = 1`) across
`|h| ≤ 1 / 120` whenever `1 ≤ B`. -/
theorem sakhanenko_charFunDensity_local_clt_explicit
    {n : ℕ} {μ : Fin n → Measure ℝ} {mu h : ℝ}
    (hs : IsSmoothSakhanenkoSum μ 1 mu)
    (hB : 1 ≤ Real.sqrt (∫ y, y ^ 2 ∂finsetSumLaw μ))
    (hh : |h| ≤ 1 / 120) :
    let Bsq : ℝ := ∫ y, y ^ 2 ∂finsetSumLaw μ
    let B : ℝ := Real.sqrt Bsq
    let μh : ℝ := deriv (cgf id (finsetSumLaw μ)) h
    let vh : ℝ := iteratedDeriv 2 (cgf id (finsetSumLaw μ)) h
    |(finsetSumLaw μ).charFunDensity μh /
        ((Real.sqrt (2 * Real.pi * vh))⁻¹ *
          Real.exp (-(h * μh - cgf id (finsetSumLaw μ) h))) - 1| ≤
      700000 * (1 + mu) / B := by
  intro Bsq B μh vh
  have hmu : 0 < mu := ((isSmoothSakhanenkoSum_def _ _ _).mp hs).2.1
  have hBsq_pos : 0 < Bsq := hs.1.integral_sq_finsetSumLaw_pos
  have hB_pos : 0 < B := Real.sqrt_pos.mpr hBsq_pos
  have hB_sq : B ^ 2 = Bsq := Real.sq_sqrt hBsq_pos.le
  have _ : IsProbabilityMeasure (finsetSumLaw μ) := hs.1.isProbabilityMeasure_sum
  have hh_lt : |h| < 1 := lt_of_le_of_lt hh (by norm_num)
  have hh_50 : |h| ≤ 1 / 50 := hh.trans (by norm_num)
  let νh : Measure ℝ := (finsetSumLaw μ).tilted (h * ·)
  have _ : IsProbabilityMeasure νh :=
    isProbabilityMeasure_tilted (hs.1.integrable_exp_mul_finsetSumLaw hh_lt.le)
  obtain ⟨hvh_lo, hvh_hi⟩ := iteratedDeriv_two_cgf_finsetSumLaw_bounds hs.1 hh_50
  change (1 / 2 : ℝ) * Bsq ≤ vh at hvh_lo
  change vh ≤ 2 * Bsq at hvh_hi
  have hvh_pos : 0 < vh := by linarith
  let D : ℝ := (Real.sqrt (2 * Real.pi * vh))⁻¹
  let E : ℝ := Real.exp (h * μh - cgf id (finsetSumLaw μ) h)
  have hE_pos : 0 < E := Real.exp_pos _
  have hratio : (finsetSumLaw μ).charFunDensity μh /
        (D * Real.exp (-(h * μh - cgf id (finsetSumLaw μ) h))) - 1 =
      (νh.charFunDensity μh - D) * Real.sqrt (2 * Real.pi * vh) := by
    have hEinv : Real.exp (-(h * μh - cgf id (finsetSumLaw μ) h)) = E⁻¹ := Real.exp_neg _
    rw [hEinv, charFunDensity_eq_exp_neg_mul_tilted hs hh_50 μh, hEinv]
    dsimp only [D, νh]
    field_simp [hE_pos.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * vh)).ne']
  rw [hratio, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
  let g : ℝ → ℂ := fun t ↦ Complex.exp (-((t : ℂ) * (μh : ℂ) * Complex.I)) * charFun νh t
  let m : ℝ → ℂ := fun t ↦ ((Real.exp (-(vh * t ^ 2 / 2)) : ℝ) : ℂ)
  have hg_int : Integrable g volume :=
    (Measure.integrable_cexp_mul_charFun_iff μh).mpr (hs.integrable_charFun_tilted hh_lt)
  have hm_int : Integrable m volume :=
    (by simpa only [show ∀ t : ℝ, -(vh / 2) * t ^ 2 = -(vh * t ^ 2 / 2) from fun _ ↦ by ring] using
      integrable_exp_neg_mul_sq (b := vh / 2) (by positivity) :
      Integrable (fun t : ℝ ↦ Real.exp (-(vh * t ^ 2 / 2))) volume).ofReal
  have hdiff_le : |νh.charFunDensity μh - D| ≤ (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖g t - m t‖ := by
    rw [Measure.charFunDensity_def, show D = (2 * Real.pi)⁻¹ * (∫ t : ℝ, m t).re from
      (inv_two_pi_mul_integral_cexp_neg_sq_re hvh_pos).symm, ← mul_sub, ← Complex.sub_re,
      ← integral_sub hg_int hm_int, abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
    exact mul_le_mul_of_nonneg_left
      ((Complex.abs_re_le_norm _).trans (norm_integral_le_integral_norm _)) (by positivity)
  let δ₀ : ℝ := 1 / 120
  have hgm_int : Integrable (fun t : ℝ ↦ ‖g t - m t‖) volume := (hg_int.sub hm_int).norm
  have hsplit : ∫ t : ℝ, ‖g t - m t‖ =
      (∫ t in Icc (-δ₀) δ₀, ‖g t - m t‖) + ∫ t in {t : ℝ | δ₀ < |t|}, ‖g t - m t‖ := by
    rw [← compl_Icc_neg_eq δ₀, ← integral_add_compl measurableSet_Icc hgm_int]
  have hinner : ∫ t in Icc (-δ₀) δ₀, ‖g t - m t‖ ≤ 512 / Bsq := by
    let dom : ℝ → ℝ := fun t ↦ 8 * Bsq * (|t| ^ 3 * Real.exp (-(Bsq / 8) * t ^ 2))
    have hdom_cont : Continuous dom := by dsimp only [dom]; fun_prop
    calc ∫ t in Icc (-δ₀) δ₀, ‖g t - m t‖
        ≤ ∫ t in Icc (-δ₀) δ₀, dom t := by
          refine setIntegral_mono_on hgm_int.integrableOn
            hdom_cont.integrableOn_Icc measurableSet_Icc fun t ht ↦ ?_
          refine (norm_cexp_mul_charFun_tilted_finsetSumLaw_sub_exp_le
            hs.1 hh (abs_le.mpr ht)).trans ?_
          dsimp only [dom]; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t]))
            (pow_nonneg (abs_nonneg t) 3)) (by positivity)
      _ = 8 * Bsq * ∫ t in Icc (-δ₀) δ₀, |t| ^ 3 * Real.exp (-(Bsq / 8) * t ^ 2) := by
          dsimp only [dom]; exact integral_const_mul _ _
      _ ≤ 8 * Bsq * (1 / (Bsq / 8) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_Icc_abs_cube_mul_exp_le (by positivity) (by norm_num)) (by positivity)
      _ = 512 / Bsq := by field_simp [hBsq_pos.ne']; ring
  have houter : ∫ t in {t : ℝ | δ₀ < |t|}, ‖g t - m t‖ ≤ (120 * mu + 691200) / Bsq := by
    let s : Set ℝ := {t : ℝ | δ₀ < |t|}
    have hs_meas : MeasurableSet s := measurableSet_lt measurable_const continuous_abs.measurable
    have htri : ∫ t in s, ‖g t - m t‖ ≤ (∫ t in s, ‖g t‖) + ∫ t in s, ‖m t‖ := by
      rw [← integral_add hg_int.norm.integrableOn hm_int.norm.integrableOn]
      exact setIntegral_mono_on hgm_int.integrableOn
        (hg_int.norm.integrableOn.add hm_int.norm.integrableOn) hs_meas fun t _ ↦ norm_sub_le _ _
    rw [show (fun t : ℝ ↦ ‖g t‖) = fun t ↦ ‖charFun νh t‖ from
      funext fun t ↦ Measure.norm_cexp_mul_charFun μh t] at htri
    calc ∫ t in s, ‖g t - m t‖
        ≤ 120 * mu / Bsq + 691200 / Bsq := htri.trans (add_le_add
            (setIntegral_norm_charFun_tilted_gt_le hs hh)
            (setIntegral_norm_cexp_neg_sq_gt_le hBsq_pos hB hvh_lo))
      _ = (120 * mu + 691200) / Bsq := by ring
  have htot_int : ∫ t : ℝ, ‖g t - m t‖ ≤ 700000 * (1 + mu) / Bsq := by
    rw [hsplit]
    calc (∫ t in Icc (-δ₀) δ₀, ‖g t - m t‖) + ∫ t in {t : ℝ | δ₀ < |t|}, ‖g t - m t‖
        ≤ 512 / Bsq + (120 * mu + 691200) / Bsq := add_le_add hinner houter
      _ = (691712 + 120 * mu) / Bsq := by ring
      _ ≤ (700000 * (1 + mu)) / Bsq :=
          div_le_div_of_nonneg_right (by linarith) hBsq_pos.le
  have hfac_le : (2 * Real.pi)⁻¹ * Real.sqrt (2 * Real.pi * vh) ≤ B := by
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    rw [inv_mul_le_iff₀ h2pi_pos]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h1 : vh ≤ (2 * Real.pi) * Bsq :=
      hvh_hi.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) hBsq_pos.le)
    calc 2 * Real.pi * vh ≤ (2 * Real.pi) * ((2 * Real.pi) * Bsq) :=
          mul_le_mul_of_nonneg_left h1 h2pi_pos.le
      _ = (2 * Real.pi * B) ^ 2 := by rw [mul_pow, hB_sq]; ring
  calc |νh.charFunDensity μh - D| * Real.sqrt (2 * Real.pi * vh)
      ≤ ((2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖g t - m t‖) * Real.sqrt (2 * Real.pi * vh) :=
        mul_le_mul_of_nonneg_right hdiff_le (Real.sqrt_nonneg _)
    _ = (∫ t : ℝ, ‖g t - m t‖) * ((2 * Real.pi)⁻¹ * Real.sqrt (2 * Real.pi * vh)) := by ring
    _ ≤ (700000 * (1 + mu) / Bsq) * B :=
        mul_le_mul htot_int hfac_le
          (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (by positivity)
    _ = 700000 * (1 + mu) / B := by
        rw [← hB_sq]; field_simp [hB_pos.ne']

/-- **Uniform Cramér Local Central Limit Theorem at Tilted Mean**: there exists a universal constant
`Cclt > 0` such that for any normalized smooth Sakhanenko sum `IsSmoothSakhanenkoSum μ 1 mu` with
`1 ≤ B` and any tilt `h` with `|h| ≤ 1 / 120`, letting `μh := deriv (cgf id (finsetSumLaw μ)) h` and
`vh := iteratedDeriv 2 (cgf id (finsetSumLaw μ)) h`,
`|(finsetSumLaw μ).charFunDensity μh /
  ((√(2π * vh))⁻¹ * exp (-(h * μh - cgf id (finsetSumLaw μ) h))) - 1| ≤ Cclt * (1 + mu) / B`. -/
theorem sakhanenko_charFunDensity_local_clt :
    ∃ Cclt : ℝ, 0 < Cclt ∧
      ∀ {n : ℕ} {μ : Fin n → Measure ℝ} {mu : ℝ},
        IsSmoothSakhanenkoSum μ 1 mu →
        let Bsq : ℝ := ∫ y, y ^ 2 ∂finsetSumLaw μ
        let B : ℝ := Real.sqrt Bsq
        1 ≤ B →
        ∀ {h : ℝ}, |h| ≤ 1 / 120 →
          let μh : ℝ := deriv (cgf id (finsetSumLaw μ)) h
          let vh : ℝ := iteratedDeriv 2 (cgf id (finsetSumLaw μ)) h
          |(finsetSumLaw μ).charFunDensity μh /
              ((Real.sqrt (2 * Real.pi * vh))⁻¹ *
                Real.exp (-(h * μh - cgf id (finsetSumLaw μ) h))) - 1| ≤
            Cclt * (1 + mu) / B :=
  ⟨700000, by norm_num, fun hs hB _ hh ↦ sakhanenko_charFunDensity_local_clt_explicit hs hB hh⟩

/-- Strict positivity and saddlepoint lower bound for `(finsetSumLaw μ).charFunDensity` at the
tilted mean `μh = deriv (cgf id (finsetSumLaw μ)) h`: there exists a universal constant `C₀ ≥ 1`
such that whenever `C₀ * (1 + mu) ≤ B` and `|h| ≤ 1 / 120`, `(finsetSumLaw μ).charFunDensity μh` is
strictly positive and at least half of the Cramér–Gaussian saddlepoint approximation. -/
theorem sakhanenko_charFunDensity_pos_of_local_clt :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      ∀ {n : ℕ} {μ : Fin n → Measure ℝ} {mu : ℝ},
        IsSmoothSakhanenkoSum μ 1 mu →
        let Bsq : ℝ := ∫ y, y ^ 2 ∂finsetSumLaw μ
        let B : ℝ := Real.sqrt Bsq
        C₀ * (1 + mu) ≤ B →
        ∀ {h : ℝ}, |h| ≤ 1 / 120 →
          let μh : ℝ := deriv (cgf id (finsetSumLaw μ)) h
          let vh : ℝ := iteratedDeriv 2 (cgf id (finsetSumLaw μ)) h
          0 < (finsetSumLaw μ).charFunDensity μh ∧
            (1 / 2 : ℝ) * ((Real.sqrt (2 * Real.pi * vh))⁻¹ *
                Real.exp (-(h * μh - cgf id (finsetSumLaw μ) h))) ≤
              (finsetSumLaw μ).charFunDensity μh := by
  obtain ⟨Cclt, hCclt_pos, hclt⟩ := sakhanenko_charFunDensity_local_clt
  let C₀ : ℝ := max 1 (2 * Cclt)
  have hC₀_ge : 1 ≤ C₀ := le_max_left _ _
  refine ⟨C₀, hC₀_ge, ?_⟩
  intro n μ mu hs Bsq B hB_ge h hh μh vh
  have hmu : 0 < mu := ((isSmoothSakhanenkoSum_def _ _ _).mp hs).2.1
  have h1_le_B : 1 ≤ B := by nlinarith
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one h1_le_B
  have hvh_lo : (1 / 2 : ℝ) * Bsq ≤ vh :=
    (iteratedDeriv_two_cgf_finsetSumLaw_bounds hs.1 (hh.trans (by norm_num))).1
  have hvh_pos : 0 < vh := by linarith [hs.1.integral_sq_finsetSumLaw_pos]
  let G : ℝ := (Real.sqrt (2 * Real.pi * vh))⁻¹ *
    Real.exp (-(h * μh - cgf id (finsetSumLaw μ) h))
  have hG_pos : 0 < G :=
    mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)
  have herr_le : Cclt * (1 + mu) / B ≤ 1 / 2 := by
    rw [div_le_iff₀ hB_pos]
    have h2C : 2 * Cclt ≤ C₀ := le_max_right _ _
    nlinarith
  have hrel := (hclt hs h1_le_B hh).trans herr_le
  have hlo := (abs_le.mp hrel).1
  change -(1 / 2 : ℝ) ≤ (finsetSumLaw μ).charFunDensity μh / G - 1 at hlo
  have hdiv_ge : 1 / 2 ≤ (finsetSumLaw μ).charFunDensity μh / G := by linarith
  have hf_ge : (1 / 2 : ℝ) * G ≤ (finsetSumLaw μ).charFunDensity μh :=
    (le_div_iff₀ hG_pos).mp hdiv_ge
  exact ⟨lt_of_lt_of_le (by positivity) hf_ge, hf_ge⟩

end MainTheorems

end ProbabilityTheory
