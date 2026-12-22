/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.Concentration.NestedIndicators
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Uncentered Moment and Sub-Gaussian Tail Bounds for Kolmogorov–Smirnov Distance

This module establishes distribution-free, non-asymptotic second-moment, expectation, and
uncentered one-sided sub-Gaussian tail inequalities for the empirical Kolmogorov–Smirnov uniform
distance `ProbabilityTheory.kolmogorovSmirnovDist` on `ℝ` under standard Lean axioms.

Combining the monotone exponential embedding `ℝ → ℝ≥0∞` into the weighted nested-indicator
$L^2$ maximal inequality (`ProbabilityTheory.integral_sq_iSup_nestedIndicator_le`) with
McDiarmid bounded-differences concentration around the mean
(`ProbabilityTheory.hasSubgaussianMGF_kolmogorovSmirnovDist_empiricalMeasure`) yields explicit
finite-sample bounds on product spaces `Measure.pi (fun _ : κ ↦ Q)` as well as for arbitrary
families of mutually independent identically distributed real random variables `X : κ → Ω → ℝ`.

## Main declarations

- `ProbabilityTheory.integral_sq_kolmogorovSmirnovDist_empiricalMeasureOfFintype_le`,
  `ProbabilityTheory.integral_sq_kolmogorovSmirnovDist_rv_le`: distribution-free second-moment
  bound `𝔼[D_KS(P̂_X, Q)²] ≤ 16 / |κ|`.
- `ProbabilityTheory.integral_kolmogorovSmirnovDist_empiricalMeasureOfFintype_le`,
  `ProbabilityTheory.integral_kolmogorovSmirnovDist_rv_le`: distribution-free expectation bound
  `𝔼[D_KS(P̂_X, Q)] ≤ 4 / √|κ|`.
- `ProbabilityTheory.measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_ge_add_le`,
  `ProbabilityTheory.measureReal_kolmogorovSmirnovDist_rv_ge_add_le`: uncentered one-sided
  sub-Gaussian tail bound `ℙ(D_KS(P̂_X, Q) ≥ 4 / √|κ| + ε) ≤ exp(-2 |κ| ε²)`.
- `ProbabilityTheory.measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_ge_add_sqrt_le`,
  `ProbabilityTheory.measureReal_kolmogorovSmirnovDist_rv_ge_add_sqrt_le`,
  `ProbabilityTheory.measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_ge_sqrt_log_le`,
  `ProbabilityTheory.measureReal_kolmogorovSmirnovDist_rv_ge_sqrt_log_le`: finite-sample
  high-probability confidence bounds in two-term and single-radical forms for `δ ∈ (0, 1]`.
- `ProbabilityTheory.kolmogorovSmirnovDist_empiricalMeasureOfFintype_rademacher_fin_one`,
  `ProbabilityTheory.integral_kolmogorovSmirnovDist_rademacher_fin_one`: exact `Fin 1` Rademacher
  evaluation `𝔼[D_KS(P̂_X, rademacherMeasure)] = 1 / 2`.

## References

- A. Dvoretzky, J. Kiefer, and J. Wolfowitz, *Asymptotic minimax character of the sample
  distribution function and of the classical multinomial estimator*, Ann. Math. Statist. **27**
  (1956), 642–669, `doi:10.1214/aoms/1177728174`.
- P. Massart, *The tight constant in the Dvoretzky–Kiefer–Wolfowitz inequality*, Ann. Probab. **18**
  (1990), 1269–1283, `doi:10.1214/aop/1176990746`.
- S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013, `doi:10.1093/acprof:oso/9780199535255.001.0001`.
- G. R. Shorack and J. A. Wellner, *Empirical Processes with Applications to Statistics*, SIAM,
  2009, `doi:10.1137/1.9780898719017`, `ISBN 978-0-89871-684-9`.
* Siyi Wang, Zifan Wang, Karl Henrik Johansson, Sandra Hirche, *Risk-averse learning with
  delayed feedback*, arXiv:2409.16866 (2024) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Exponential Order Embedding into `[0, ∞]` and Nested-Indicator Identification -/

section Helpers

/-- Strict order embedding of `ℝ` into `(0, ⊤) ⊆ ℝ≥0∞` via `t ↦ ENNReal.ofReal (Real.exp t)`. -/
private def expEmbed (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp t)

private lemma measurable_expEmbed : Measurable expEmbed :=
  ENNReal.measurable_ofReal.comp Real.measurable_exp

private lemma expEmbed_pos (t : ℝ) : 0 < expEmbed t :=
  ENNReal.ofReal_pos.mpr (Real.exp_pos t)

private lemma expEmbed_le_expEmbed_iff {x y : ℝ} : expEmbed x ≤ expEmbed y ↔ x ≤ y := by
  dsimp only [expEmbed]
  rw [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos y).le, Real.exp_le_exp]

private lemma expEmbed_log_toReal {s : ℝ≥0∞} (hs0 : s ≠ 0) (hstop : s ≠ ⊤) :
    expEmbed (Real.log s.toReal) = s := by
  dsimp only [expEmbed]
  rw [Real.exp_log (ENNReal.toReal_pos hs0 hstop), ENNReal.ofReal_toReal hstop]

private lemma kolmogorovSmirnovDist_eq_iSup_nestedIndicatorSum
    {κ : Type*} [Fintype κ] [Nonempty κ] (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (x : κ → ℝ) :
    kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q =
      ⨆ s ∈ Set.Icc (0 : ℝ≥0∞) ⊤,
        |nestedIndicatorSum (Measure.pi fun _ : κ ↦ Q)
          (fun (i : Fin (Fintype.card κ)) (y : κ → ℝ) ↦
            expEmbed (y ((Fintype.equivFin κ).symm i)))
          (fun _ : Fin (Fintype.card κ) ↦ (Fintype.card κ : ℝ)⁻¹) s x| := by
  let m : ℕ := Fintype.card κ
  let e : Fin m ≃ κ := (Fintype.equivFin κ).symm
  let P : Measure (κ → ℝ) := Measure.pi fun _ : κ ↦ Q
  let V : Fin m → (κ → ℝ) → ℝ≥0∞ := fun i y ↦ expEmbed (y (e i))
  let v : Fin m → ℝ := fun _ ↦ (m : ℝ)⁻¹
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hprob (i : Fin m) (t : ℝ) : P.real {y : κ → ℝ | V i y ≤ expEmbed t} = cdf Q t := by
    have hpre : {y : κ → ℝ | V i y ≤ expEmbed t} = Function.eval (e i) ⁻¹' Set.Iic t := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, V, expEmbed_le_expEmbed_iff,
        Function.eval]
    have hmp := (measurePreserving_eval (fun _ : κ ↦ Q) (e i)).map_eq
    rw [hpre, ← map_measureReal_apply (measurable_pi_apply (e i)) measurableSet_Iic, hmp,
      cdf_eq_real]
  have hnested_eq (t : ℝ) :
      nestedIndicatorSum P V v (expEmbed t) x =
        cdf (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) t - cdf Q t := by
    rw [← empiricalCdfOfFintype_def, empiricalCdfOfFintype_apply, nestedIndicatorSum_def]
    have hcdf : cdf Q t = ∑ _i : Fin m, (m : ℝ)⁻¹ * cdf Q t := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul]
    have hsum : ((m : ℕ) : ℝ)⁻¹ * ∑ j : κ, (Set.Iic t).indicator (1 : ℝ → ℝ) (x j) =
        ∑ i : Fin m, (m : ℝ)⁻¹ * (if x (e i) ≤ t then (1 : ℝ) else 0) := by
      rw [← e.sum_comp (fun j ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (x j)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : x (e i) ≤ t <;> simp [hi]
    change (∑ i : Fin m, v i * ((if V i x ≤ expEmbed t then (1 : ℝ) else 0) -
        P.real {y | V i y ≤ expEmbed t})) =
      ((m : ℕ) : ℝ)⁻¹ * ∑ j : κ, (Set.Iic t).indicator (1 : ℝ → ℝ) (x j) - cdf Q t
    rw [hsum, hcdf, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hprob i t, ← mul_sub]
    simp only [v, V, expEmbed_le_expEmbed_iff]
  have hbdd : BddAbove (Set.range fun s : ℝ≥0∞ ↦
      ⨆ (_ : s ∈ Set.Icc (0 : ℝ≥0∞) ⊤), |nestedIndicatorSum P V v s x|) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨s, rfl⟩
    have hs : s ∈ Set.Icc (0 : ℝ≥0∞) ⊤ := ⟨zero_le, le_top⟩
    dsimp only
    rw [ciSup_pos hs, nestedIndicatorSum_def]
    calc
      |∑ i : Fin m, v i * ((if V i x ≤ s then (1 : ℝ) else 0) - P.real {y | V i y ≤ s})|
        ≤ ∑ i : Fin m, |v i * ((if V i x ≤ s then (1 : ℝ) else 0) - P.real {y | V i y ≤ s})| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, (m : ℝ)⁻¹ * 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ v i)]
          have hp0 : 0 ≤ P.real {y | V i y ≤ s} := measureReal_nonneg
          have hp1 : P.real {y | V i y ≤ s} ≤ 1 := by simp
          have hdiff : |(if V i x ≤ s then (1 : ℝ) else 0) - P.real {y | V i y ≤ s}| ≤ 2 := by
            rw [abs_le]
            split_ifs <;> constructor <;> linarith
          exact mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul]
  apply le_antisymm
  · rw [kolmogorovSmirnovDist_le_iff]
    intro t
    refine le_ciSup_of_le hbdd (expEmbed t) ?_
    have hmem : expEmbed t ∈ Set.Icc (0 : ℝ≥0∞) ⊤ := ⟨zero_le, le_top⟩
    rw [ciSup_pos hmem, hnested_eq t]
  · refine ciSup_le fun s ↦ ?_
    have hs : s ∈ Set.Icc (0 : ℝ≥0∞) ⊤ := ⟨zero_le, le_top⟩
    rw [ciSup_pos hs]
    by_cases hs0 : s = 0
    · subst hs0
      have hzero : nestedIndicatorSum P V v 0 x = 0 := by
        rw [nestedIndicatorSum_def]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hfalse : ∀ y : κ → ℝ, ¬ V i y ≤ 0 :=
          fun y hy ↦ (not_lt_of_ge hy) (expEmbed_pos (y (e i)))
        have hempty : {y : κ → ℝ | V i y ≤ 0} = ∅ := Set.eq_empty_of_forall_notMem hfalse
        rw [hempty]
        simp [hfalse x]
      rw [hzero, abs_zero]
      exact kolmogorovSmirnovDist_nonneg _ _
    · by_cases hstop : s = ⊤
      · subst hstop
        have htop : nestedIndicatorSum P V v ⊤ x = 0 := by
          rw [nestedIndicatorSum_def]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have huniv : {y : κ → ℝ | V i y ≤ ⊤} = Set.univ := by ext; simp
          rw [huniv]
          simp [probReal_univ]
        rw [htop, abs_zero]
        exact kolmogorovSmirnovDist_nonneg _ _
      · rw [← expEmbed_log_toReal hs0 hstop, hnested_eq (Real.log s.toReal)]
        exact abs_cdf_sub_le_kolmogorovSmirnovDist _ _ _

private lemma integrable_sq_kolmogorovSmirnovDist_empiricalMeasureOfFintype
    {κ : Type*} [Fintype κ] [Nonempty κ] (Q : Measure ℝ)
    {μ : Measure (κ → ℝ)} [IsFiniteMeasure μ] :
    Integrable (fun x : κ → ℝ ↦
      kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q ^ 2)
      μ := by
  have hm := (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype (κ := κ) Q).pow_const 2
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hnn := kolmogorovSmirnovDist_nonneg
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q
  have hle := kolmogorovSmirnovDist_le_one
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith

private lemma isProbabilityMeasure_and_map_pi_of_iIndepFun
    {κ : Type*} [Fintype κ] [Nonempty κ]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure ℝ} {X : κ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P) (hmap : ∀ i, P.map (X i) = Q) :
    IsProbabilityMeasure Q ∧ P.map (fun ω i ↦ X i ω) = Measure.pi (fun _ : κ ↦ Q) := by
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  have hQ : IsProbabilityMeasure Q := by
    rw [← hmap i₀]
    exact ⟨by rw [Measure.map_apply (hX i₀) MeasurableSet.univ]; exact measure_univ⟩
  have hpi : P.map (fun ω i ↦ X i ω) = Measure.pi (fun _ : κ ↦ Q) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hX i).aemeasurable).mp hindep]
    congr 1
    exact funext hmap
  exact ⟨hQ, hpi⟩

private lemma measureReal_kolmogorovSmirnovDist_rv_ge_eq
    {κ : Type*} [Fintype κ] [Nonempty κ]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure ℝ} {X : κ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P) (hmap : ∀ i, P.map (X i) = Q)
    (c : ℝ) :
    P.real
      {ω : Ω | c ≤
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} =
    (Measure.pi fun _ : κ ↦ Q).real
      {x : κ → ℝ | c ≤
        kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q} := by
  obtain ⟨_, hpi⟩ := isProbabilityMeasure_and_map_pi_of_iIndepFun hX hindep hmap
  have hmeas : Measurable (fun ω i ↦ X i ω) := measurable_pi_iff.mpr hX
  let S : Set (κ → ℝ) := {x : κ → ℝ | c ≤
    kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_const
      (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype Q)
  have hpre : {ω : Ω | c ≤
      kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} =
      (fun ω i ↦ X i ω) ⁻¹' S := by
    ext ω
    simp [S]
  rw [hpre, ← map_measureReal_apply hmeas hS, hpi]

private lemma one_half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp_sq : Real.exp (1 / 2) ^ 2 < (2 : ℝ) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  have hexp_lt : Real.exp (1 / 2) < 2 := by
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  simpa using Real.log_lt_log (Real.exp_pos (1 / 2 : ℝ)) hexp_lt

private lemma four_div_sqrt_add_sqrt_log_le_nine_mul
    {m : ℝ} (hm : 0 < m) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    4 / Real.sqrt m + Real.sqrt (Real.log (1 / δ) / (2 * m)) ≤
      9 * Real.sqrt (Real.log (2 / δ) / (2 * m)) := by
  have hδ0 : 0 < δ := hδ.1
  have hδ1 : δ ≤ 1 := hδ.2
  have h2_le : 2 ≤ 2 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
  have hlog2_le : Real.log 2 ≤ Real.log (2 / δ) := Real.log_le_log zero_lt_two h2_le
  have hquarter : (1 / 2 : ℝ) ^ 2 ≤ Real.log (2 / δ) / 2 := by
    linarith [one_half_lt_log_two]
  have hhalf_le : (1 / 2 : ℝ) ≤ Real.sqrt (Real.log (2 / δ) / 2) :=
    Real.le_sqrt_of_sq_le hquarter
  have hlog_nn : 0 ≤ Real.log (2 / δ) / 2 := by linarith [one_half_lt_log_two]
  have h4_le : 4 / Real.sqrt m ≤ 8 * Real.sqrt (Real.log (2 / δ) / (2 * m)) := by
    have hdiv : 4 / Real.sqrt m ≤ 8 * (Real.sqrt (Real.log (2 / δ) / 2) / Real.sqrt m) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg m)
    refine hdiv.trans_eq ?_
    rw [← Real.sqrt_div hlog_nn m, div_div]
  have hsqrt_le : Real.sqrt (Real.log (1 / δ) / (2 * m)) ≤
      Real.sqrt (Real.log (2 / δ) / (2 * m)) := by
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (by positivity))
    exact Real.log_le_log (one_div_pos.mpr hδ0) (div_le_div_of_nonneg_right (by norm_num) hδ0.le)
  linarith

end Helpers

/-! ### Uncentered Second-Moment and Expectation Bounds -/

section MomentBounds

variable {κ : Type*} [Fintype κ] [Nonempty κ]

/-- Distribution-free second-moment bound for the empirical Kolmogorov–Smirnov statistic on the
product space $Q^{\otimes \kappa}$: for every Borel probability measure $Q$ on $\mathbb{R}$,
$\mathbb{E}[D_{\mathrm{KS}}(\hat{P}_x, Q)^2] \le 16 / |\kappa|$. -/
theorem integral_sq_kolmogorovSmirnovDist_empiricalMeasureOfFintype_le
    (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    ∫ x : κ → ℝ,
        kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q ^ 2
        ∂Measure.pi (fun _ : κ ↦ Q) ≤
      16 / (Fintype.card κ : ℝ) := by
  let m : ℕ := Fintype.card κ
  let e : Fin m ≃ κ := (Fintype.equivFin κ).symm
  let P : Measure (κ → ℝ) := Measure.pi fun _ : κ ↦ Q
  let V : Fin m → (κ → ℝ) → ℝ≥0∞ := fun i x ↦ expEmbed (x (e i))
  let v : Fin m → ℝ := fun _ ↦ (m : ℝ)⁻¹
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hV : ∀ i : Fin m, Measurable (V i) :=
    fun i ↦ measurable_expEmbed.comp (measurable_pi_apply (e i))
  have hind : iIndepFun V P :=
    (iIndepFun_pi (μ := fun _ : κ ↦ Q) (X := fun _ : κ ↦ expEmbed)
      (fun _ ↦ measurable_expEmbed.aemeasurable)).precomp e.injective
  simp_rw [kolmogorovSmirnovDist_eq_iSup_nestedIndicatorSum Q]
  calc
    ∫ x : κ → ℝ, (⨆ s ∈ Set.Icc (0 : ℝ≥0∞) ⊤, |nestedIndicatorSum P V v s x|) ^ 2 ∂P
      ≤ 16 * ∑ i : Fin m, v i ^ 2 * P.real {x : κ → ℝ | V i x ≤ ⊤} :=
        integral_sq_iSup_nestedIndicator_le hV hind v ⊤
    _ = 16 / (m : ℝ) := by
        have huniv (i : Fin m) : P.real {x : κ → ℝ | V i x ≤ ⊤} = 1 := by
          have heq : {x : κ → ℝ | V i x ≤ ⊤} = Set.univ := by ext; simp
          rw [heq, probReal_univ]
        simp_rw [huniv, mul_one, v]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- Distribution-free second-moment bound for the empirical Kolmogorov–Smirnov statistic of
mutually independent identically distributed real random variables $(X_i)_{i \in \kappa}$ with
common law $Q$: $\mathbb{E}[D_{\mathrm{KS}}(\hat{P}_{X}, Q)^2] \le 16 / |\kappa|$. -/
theorem integral_sq_kolmogorovSmirnovDist_rv_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure ℝ} {X : κ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P) (hmap : ∀ i, P.map (X i) = Q) :
    ∫ ω : Ω,
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q ^ 2 ∂P ≤
      16 / (Fintype.card κ : ℝ) := by
  obtain ⟨hQ, hpi⟩ := isProbabilityMeasure_and_map_pi_of_iIndepFun hX hindep hmap
  have hmeas : Measurable (fun ω i ↦ X i ω) := measurable_pi_iff.mpr hX
  have hm := (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype (κ := κ) Q).pow_const 2
  have hf_meas : AEStronglyMeasurable
      (fun x : κ → ℝ ↦
        kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q ^ 2)
      (P.map (fun ω i ↦ X i ω)) := hm.aestronglyMeasurable
  rw [← integral_map hmeas.aemeasurable hf_meas, hpi]
  exact integral_sq_kolmogorovSmirnovDist_empiricalMeasureOfFintype_le Q

/-- Distribution-free uncentered expectation bound for the empirical Kolmogorov–Smirnov statistic
on the product space $Q^{\otimes \kappa}$: for every Borel probability measure $Q$ on $\mathbb{R}$,
$\mathbb{E}[D_{\mathrm{KS}}(\hat{P}_x, Q)] \le 4 / \sqrt{|\kappa|}$. -/
theorem integral_kolmogorovSmirnovDist_empiricalMeasureOfFintype_le
    (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    ∫ x : κ → ℝ,
        kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q
        ∂Measure.pi (fun _ : κ ↦ Q) ≤
      4 / Real.sqrt (Fintype.card κ : ℝ) := by
  let P : Measure (κ → ℝ) := Measure.pi fun _ : κ ↦ Q
  let D : (κ → ℝ) → ℝ := fun x ↦
    kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q
  let μD : ℝ := ∫ x, D x ∂P
  have hD_int : Integrable D P := integrable_kolmogorovSmirnovDist_empiricalMeasureOfFintype Q
  have hD2_int : Integrable (fun x ↦ D x ^ 2) P :=
    integrable_sq_kolmogorovSmirnovDist_empiricalMeasureOfFintype Q
  have hvar_nn : 0 ≤ (∫ x, D x ^ 2 ∂P) - μD ^ 2 := by
    have h0 : 0 ≤ ∫ x, (D x - μD) ^ 2 ∂P := integral_nonneg fun x ↦ sq_nonneg _
    have hexpand : (fun x ↦ (D x - μD) ^ 2) =
        fun x ↦ (D x ^ 2 - 2 * μD * D x) + μD ^ 2 := by
      ext x
      ring
    have hcalc : ∫ x, (D x - μD) ^ 2 ∂P = (∫ x, D x ^ 2 ∂P) - μD ^ 2 := by
      have h1 : Integrable (fun x ↦ D x ^ 2 - 2 * μD * D x) P :=
        hD2_int.sub (hD_int.const_mul (2 * μD))
      rw [hexpand, integral_add (f := fun x ↦ D x ^ 2 - 2 * μD * D x) (g := fun _ ↦ μD ^ 2) h1
        (integrable_const _),
        integral_sub (f := fun x ↦ D x ^ 2) (g := fun x ↦ 2 * μD * D x) hD2_int
          (hD_int.const_mul (2 * μD)),
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
      change (∫ x, D x ^ 2 ∂P) - 2 * μD * μD + μD ^ 2 = (∫ x, D x ^ 2 ∂P) - μD ^ 2
      ring
    linarith
  have hsq_le : μD ^ 2 ≤ (4 / Real.sqrt (Fintype.card κ : ℝ)) ^ 2 := by
    have h16 : (4 / Real.sqrt (Fintype.card κ : ℝ)) ^ 2 = 16 / (Fintype.card κ : ℝ) := by
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      norm_num
    rw [h16]
    exact (sub_nonneg.mp hvar_nn).trans
      (integral_sq_kolmogorovSmirnovDist_empiricalMeasureOfFintype_le Q)
  have hrhs_pos : 0 < 4 / Real.sqrt (Fintype.card κ : ℝ) := by positivity
  have hμ_nn : 0 ≤ μD := integral_nonneg fun x ↦ kolmogorovSmirnovDist_nonneg _ _
  nlinarith

/-- Distribution-free uncentered expectation bound for the empirical Kolmogorov–Smirnov statistic
of mutually independent identically distributed real random variables $(X_i)_{i \in \kappa}$ with
common law $Q$: $\mathbb{E}[D_{\mathrm{KS}}(\hat{P}_X, Q)] \le 4 / \sqrt{|\kappa|}$. -/
theorem integral_kolmogorovSmirnovDist_rv_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure ℝ} {X : κ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P) (hmap : ∀ i, P.map (X i) = Q) :
    ∫ ω : Ω,
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q ∂P ≤
      4 / Real.sqrt (Fintype.card κ : ℝ) := by
  obtain ⟨hQ, hpi⟩ := isProbabilityMeasure_and_map_pi_of_iIndepFun hX hindep hmap
  have hmeas : Measurable (fun ω i ↦ X i ω) := measurable_pi_iff.mpr hX
  have hf_meas : AEStronglyMeasurable
      (fun x : κ → ℝ ↦
        kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q)
      (P.map (fun ω i ↦ X i ω)) :=
    (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype Q).aestronglyMeasurable
  rw [← integral_map hmeas.aemeasurable hf_meas, hpi]
  exact integral_kolmogorovSmirnovDist_empiricalMeasureOfFintype_le Q

end MomentBounds

/-! ### Uncentered One-Sided Sub-Gaussian Tail and Confidence Bounds -/

section TailBounds

variable {κ : Type*} [Fintype κ] [Nonempty κ]

/-- Distribution-free uncentered one-sided sub-Gaussian tail inequality for the empirical
Kolmogorov–Smirnov statistic on $Q^{\otimes \kappa}$: for every $\varepsilon \ge 0$,
$Q^{\otimes \kappa}(D_{\mathrm{KS}}(\hat{P}_x, Q) \ge 4 / \sqrt{|\kappa|} + \varepsilon) \le
\exp(-2 |\kappa| \varepsilon^2)$. -/
theorem measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_ge_add_le
    (Q : Measure ℝ) [IsProbabilityMeasure Q] {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : κ ↦ Q).real
      {x : κ → ℝ | 4 / Real.sqrt (Fintype.card κ : ℝ) + ε ≤
        kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  let P : Measure (κ → ℝ) := Measure.pi fun _ : κ ↦ Q
  let Z : (κ → ℝ) → ℝ := fun x ↦
    kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q -
      ∫ y, kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ) Q ∂P
  have hsub : HasSubgaussianMGF Z ((4 * (Fintype.card κ : ℝ≥0))⁻¹) P :=
    hasSubgaussianMGF_kolmogorovSmirnovDist_empiricalMeasure Q
  have hcard_ne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hexp : -ε ^ 2 / (2 * (((4 * (Fintype.card κ : ℝ≥0))⁻¹ : ℝ≥0) : ℝ)) =
      -2 * (Fintype.card κ : ℝ) * ε ^ 2 := by
    push_cast
    field_simp
    ring
  have hmean := integral_kolmogorovSmirnovDist_empiricalMeasureOfFintype_le (κ := κ) Q
  have hset :
      {x : κ → ℝ | 4 / Real.sqrt (Fintype.card κ : ℝ) + ε ≤
        kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q} ⊆
      {x : κ → ℝ | ε ≤ Z x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Z, P] at hx ⊢
    linarith
  exact (measureReal_mono hset).trans (hexp ▸ hsub.measure_ge_le hε)

/-- Distribution-free uncentered one-sided sub-Gaussian tail inequality for mutually independent
identically distributed real random variables $(X_i)_{i \in \kappa}$ with common law $Q$: for
every $\varepsilon \ge 0$, $\mathbb{P}(D_{\mathrm{KS}}(\hat{P}_X, Q) \ge 4 / \sqrt{|\kappa|} +
\varepsilon) \le \exp(-2 |\kappa| \varepsilon^2)$. -/
theorem measureReal_kolmogorovSmirnovDist_rv_ge_add_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure ℝ} {X : κ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P) (hmap : ∀ i, P.map (X i) = Q)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real
      {ω : Ω | 4 / Real.sqrt (Fintype.card κ : ℝ) + ε ≤
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  obtain ⟨hQ, _⟩ := isProbabilityMeasure_and_map_pi_of_iIndepFun hX hindep hmap
  rw [measureReal_kolmogorovSmirnovDist_rv_ge_eq hX hindep hmap]
  exact measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_ge_add_le Q hε

/-- Two-term finite-sample confidence bound for the empirical Kolmogorov–Smirnov distance on
$Q^{\otimes \kappa}$: for every $\delta \in (0, 1]$, the upper tail above
$4 / \sqrt{|\kappa|} + \sqrt{\log(1 / \delta) / (2 |\kappa|)}$ has probability at most $\delta$. -/
theorem measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_ge_add_sqrt_le
    (Q : Measure ℝ) [IsProbabilityMeasure Q] {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    (Measure.pi fun _ : κ ↦ Q).real
      {x : κ → ℝ |
        4 / Real.sqrt (Fintype.card κ : ℝ) +
          Real.sqrt (Real.log (1 / δ) / (2 * (Fintype.card κ : ℝ))) ≤
          kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q} ≤ δ := by
  let ε : ℝ := Real.sqrt (Real.log (1 / δ) / (2 * (Fintype.card κ : ℝ)))
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδ.1 hδ.2)
  have hε_sq : ε ^ 2 = Real.log (1 / δ) / (2 * (Fintype.card κ : ℝ)) :=
    Real.sq_sqrt (div_nonneg hlog_nn (by positivity))
  have hexp : Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) = δ := by
    have hmul : -2 * (Fintype.card κ : ℝ) * ε ^ 2 = Real.log δ := by
      rw [hε_sq, one_div, Real.log_inv]
      field_simp
    rw [hmul, Real.exp_log hδ.1]
  exact (measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_ge_add_le Q
    (Real.sqrt_nonneg _)).trans_eq hexp

/-- Two-term finite-sample confidence bound for mutually independent identically distributed real
random variables $(X_i)_{i \in \kappa}$ with common law $Q$: for every $\delta \in (0, 1]$,
$\mathbb{P}(D_{\mathrm{KS}}(\hat{P}_X, Q) \ge 4 / \sqrt{|\kappa|} + \sqrt{\log(1 / \delta) / (2
|\kappa|)}) \le \delta$. -/
theorem measureReal_kolmogorovSmirnovDist_rv_ge_add_sqrt_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure ℝ} {X : κ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P) (hmap : ∀ i, P.map (X i) = Q)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    P.real
      {ω : Ω |
        4 / Real.sqrt (Fintype.card κ : ℝ) +
          Real.sqrt (Real.log (1 / δ) / (2 * (Fintype.card κ : ℝ))) ≤
          kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} ≤ δ := by
  obtain ⟨hQ, _⟩ := isProbabilityMeasure_and_map_pi_of_iIndepFun hX hindep hmap
  rw [measureReal_kolmogorovSmirnovDist_rv_ge_eq hX hindep hmap]
  exact measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_ge_add_sqrt_le Q hδ

/-- Single-radical finite-sample confidence bound for the empirical Kolmogorov–Smirnov distance on
$Q^{\otimes \kappa}$: for every $\delta \in (0, 1]$,
$Q^{\otimes \kappa}(D_{\mathrm{KS}}(\hat{P}_x, Q) \ge 9 \sqrt{\log(2 / \delta) / (2 |\kappa|)})
\le \delta$. -/
theorem measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_ge_sqrt_log_le
    (Q : Measure ℝ) [IsProbabilityMeasure Q] {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    (Measure.pi fun _ : κ ↦ Q).real
      {x : κ → ℝ |
        9 * Real.sqrt (Real.log (2 / δ) / (2 * (Fintype.card κ : ℝ))) ≤
          kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q} ≤ δ := by
  have hm_pos : (0 : ℝ) < Fintype.card κ := mod_cast Fintype.card_pos
  have hrad := four_div_sqrt_add_sqrt_log_le_nine_mul hm_pos hδ
  refine (measureReal_mono fun x hx ↦ ?_).trans
    (measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_ge_add_sqrt_le Q hδ)
  simp only [Set.mem_ofPred_eq] at hx ⊢
  exact hrad.trans hx

/-- Single-radical finite-sample confidence bound for mutually independent identically distributed
real random variables $(X_i)_{i \in \kappa}$ with common law $Q$: for every $\delta \in (0, 1]$,
$\mathbb{P}(D_{\mathrm{KS}}(\hat{P}_X, Q) \ge 9 \sqrt{\log(2 / \delta) / (2 |\kappa|)}) \le
\delta$. -/
theorem measureReal_kolmogorovSmirnovDist_rv_ge_sqrt_log_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure ℝ} {X : κ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P) (hmap : ∀ i, P.map (X i) = Q)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    P.real
      {ω : Ω |
        9 * Real.sqrt (Real.log (2 / δ) / (2 * (Fintype.card κ : ℝ))) ≤
          kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} ≤ δ := by
  obtain ⟨hQ, _⟩ := isProbabilityMeasure_and_map_pi_of_iIndepFun hX hindep hmap
  rw [measureReal_kolmogorovSmirnovDist_rv_ge_eq hX hindep hmap]
  exact measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_ge_sqrt_log_le Q hδ

end TailBounds

/-! ### Exact One-Sample Rademacher Evaluation -/

section RademacherExample

/-- For every one-point sample $x : \mathrm{Fin}\,1 \to \mathbb{R}$ taking values in the Rademacher
support $\{-1, 1\}$, the Kolmogorov–Smirnov distance between $\hat{P}_x$ and the Rademacher law
equals $1 / 2$. -/
theorem kolmogorovSmirnovDist_empiricalMeasureOfFintype_rademacher_fin_one
    {x : Fin 1 → ℝ} (hx : x 0 = 1 ∨ x 0 = -1) :
    kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)
      TauCeti.Probability.rademacherMeasure = 1 / 2 := by
  have hcdf_emp (t : ℝ) :
      cdf (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) t =
        if x 0 ≤ t then 1 else 0 := by
    rw [← empiricalCdfOfFintype_def, empiricalCdfOfFintype_apply, Fintype.card_fin,
      Fin.sum_univ_one]
    by_cases h : x 0 ≤ t <;> simp [h]
  apply le_antisymm
  · rw [kolmogorovSmirnovDist_le_iff]
    intro t
    rw [hcdf_emp t, TauCeti.Probability.cdf_rademacherMeasure]
    rcases hx with h1 | hneg1
    · rw [h1]
      by_cases ht1 : t < -1
      · have hnot : ¬ (1 : ℝ) ≤ t := by linarith
        simp [ht1, hnot]
      · by_cases ht2 : t < 1
        · have hnot : ¬ (1 : ℝ) ≤ t := by linarith
          simp [ht1, ht2, hnot]
        · have hle : (1 : ℝ) ≤ t := le_of_not_gt ht2
          simp [ht1, ht2, hle]
    · rw [hneg1]
      by_cases ht1 : t < -1
      · have hnot : ¬ (-1 : ℝ) ≤ t := by linarith
        simp [ht1, hnot]
      · have hle : (-1 : ℝ) ≤ t := le_of_not_gt ht1
        by_cases ht2 : t < 1
        · simp [ht1, ht2, hle]
          norm_num
        · simp [ht1, ht2, hle]
  · have h0 := abs_cdf_sub_le_kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)
      TauCeti.Probability.rademacherMeasure 0
    rw [hcdf_emp 0, TauCeti.Probability.cdf_rademacherMeasure] at h0
    have hval :
        |(if x 0 ≤ 0 then (1 : ℝ) else 0) -
          (if (0 : ℝ) < -1 then 0 else if (0 : ℝ) < 1 then 1 / 2 else 1)| = 1 / 2 := by
      rcases hx with h | h <;> rw [h] <;> norm_num
    rwa [hval] at h0

/-- Exact expected Kolmogorov–Smirnov distance of a single Rademacher draw from the Rademacher
law: $\mathbb{E}[D_{\mathrm{KS}}(\hat{P}_x, \mathrm{Rad})] = 1 / 2$. -/
theorem integral_kolmogorovSmirnovDist_rademacher_fin_one :
    ∫ x : Fin 1 → ℝ,
        kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)
          TauCeti.Probability.rademacherMeasure
        ∂Measure.pi (fun _ : Fin 1 ↦ TauCeti.Probability.rademacherMeasure) =
      1 / 2 := by
  let P₁ : Measure (Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 ↦ TauCeti.Probability.rademacherMeasure
  have hmap : P₁.map (Function.eval 0) = TauCeti.Probability.rademacherMeasure :=
    (measurePreserving_eval (fun _ : Fin 1 ↦ TauCeti.Probability.rademacherMeasure) 0).map_eq
  have hae : ∀ᵐ x : Fin 1 → ℝ ∂P₁, x 0 = 1 ∨ x 0 = -1 :=
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hmap
  have hcongr :
      (fun x : Fin 1 → ℝ ↦
        kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)
          TauCeti.Probability.rademacherMeasure) =ᵐ[P₁]
      fun _ : Fin 1 → ℝ ↦ (1 / 2 : ℝ) := by
    filter_upwards [hae] with x hx
    exact kolmogorovSmirnovDist_empiricalMeasureOfFintype_rademacher_fin_one hx
  rw [integral_congr_ae hcongr, integral_const, probReal_univ, smul_eq_mul, one_mul]

end RademacherExample

end ProbabilityTheory
