module

public import TauCeti.MeasureTheory.Measure.Weighted
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic

import PaperLib.Probability.Distributions.PanjerRecursion
import TauCeti.Probability.Distributions.Poisson.SizeBias

/-!
# Parametric Count Size-Biasing, Mecke Compound Factorization, and Monotone Covariance

Weighting a discrete measure `μ` on `ℕ` proportionally to the count `k` produces its count
size-biased transform `ProbabilityTheory.natSizeBias μ`, defined directly via
`MeasureTheory.Measure.weighted` on canonical `Mathlib` and `TauCeti` distribution carriers and
totalized to the zero measure when the first moment is zero or infinite.

Following Arratia, Goldstein, and Kochman (2019) and Barbour, Holst, and Janson (1992), this module
establishes:
- the unit successor-shift characterization of positive-rate Poisson distributions among all
  probability measures on `ℕ` (`ProbabilityTheory.natSizeBias_eq_map_succ_iff`);
- exact count size-biasing identities for binomial (`ProbabilityTheory.natSizeBias_binomial_succ`),
  negative-binomial (`ProbabilityTheory.natSizeBias_negativeBinomialMeasure`), and Poisson–binomial
  (`ProbabilityTheory.natSizeBias_poissonBinomialMeasure`) distributions, including all boundary
  parameters;
- the Mecke additive convolution factorization
  `natSizeBias (compoundPoissonMeasure r ξ) = compoundPoissonMeasure r ξ ∗ natSizeBias ξ`
  for compound Poisson count laws (`ProbabilityTheory.natSizeBias_compoundPoissonMeasure`);
- monotone expectation comparison (`ProbabilityTheory.integral_le_integral_natSizeBias_of_monotone`)
  and the variance-over-mean shift identity
  (`ProbabilityTheory.integral_natCast_natSizeBias_sub_eq`).

## Main declarations

- `ProbabilityTheory.natSizeBias`: count size-biased measure `μ.weighted (fun k : ℕ ↦ (k : ℝ≥0))`
  on `ℕ`, with `natSizeBias_def`, `natSizeBias_zero`, `natSizeBias_dirac_zero`,
  `natSizeBias_poissonMeasure`, `isProbabilityMeasure_natSizeBias`, `natSizeBias_singleton_zero`,
  `integral_natSizeBias`, and `integral_natSizeBias_of_integrable`.
- `ProbabilityTheory.natSizeBias_eq_map_succ_iff`: `natSizeBias μ = μ.map Nat.succ` characterizes
  `poissonMeasure r` (`r ≠ 0`) among probability measures on `ℕ`.
- `ProbabilityTheory.natSizeBias_binomial_zero`,
  `ProbabilityTheory.natSizeBias_binomial_prob_zero`,
  `ProbabilityTheory.natSizeBias_binomial_succ`,
  `ProbabilityTheory.natSizeBias_negativeBinomialMeasure`,
  `ProbabilityTheory.natSizeBias_negativeBinomialMeasure_one_right`: binomial and negative-binomial
  count size-biasing laws.
- `ProbabilityTheory.integral_mul_poissonBinomialMeasure`,
  `ProbabilityTheory.natSizeBias_poissonBinomialMeasure`: leave-one-out expectation and mixture
  representation for `TauCeti.Probability.poissonBinomialMeasure`.
- `ProbabilityTheory.lintegral_natCast_compoundPoissonMeasure`,
  `ProbabilityTheory.natSizeBias_compoundPoissonMeasure`: extended first moment and Mecke
  convolution factorization for `TauCeti.Probability.compoundPoissonMeasure`.
- `ProbabilityTheory.integral_le_integral_natSizeBias_of_monotone`,
  `ProbabilityTheory.integrable_natCast_natSizeBias`,
  `ProbabilityTheory.integral_natCast_natSizeBias_sub_eq`,
  `ProbabilityTheory.integral_natCast_natSizeBias_sub_nonneg`: monotone expectation comparison and
  variance-over-mean shift under count size-biasing.
-/

@[expose] public section

open MeasureTheory Real Set
open PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal NNReal Nat MeasureTheory unitInterval

namespace ProbabilityTheory

/-! ### Count size-biasing and basic integration API -/

/-- Count size-biased measure of a discrete measure `μ` on `ℕ`, defined as the normalized
count-weighted measure `μ.weighted (fun k : ℕ ↦ (k : ℝ≥0))` and totalized to `0` when the extended
first moment `∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ` is `0` or `∞`. -/
noncomputable def natSizeBias (μ : Measure ℕ) : Measure ℕ :=
  μ.weighted (fun k : ℕ ↦ (k : ℝ≥0))

/-- Unfolding formula for `ProbabilityTheory.natSizeBias` in terms of `Measure.weighted`. -/
lemma natSizeBias_def (μ : Measure ℕ) :
    natSizeBias μ = μ.weighted (fun k : ℕ ↦ (k : ℝ≥0)) :=
  rfl

/-- Count size-biasing the zero measure gives `0`. -/
@[simp, grind =]
lemma natSizeBias_zero : natSizeBias (0 : Measure ℕ) = 0 :=
  Measure.weighted_eq_zero_of_lintegral_eq_zero (by simp)

/-- Count size-biasing `Measure.dirac 0` gives `0` because its first moment vanishes. -/
@[simp, grind =]
lemma natSizeBias_dirac_zero : natSizeBias (Measure.dirac 0) = 0 :=
  Measure.weighted_eq_zero_of_lintegral_eq_zero (by simp)

/-- Count size-biasing `poissonMeasure r` yields `0` at `r = 0` and `(poissonMeasure r).map`
`Nat.succ` for `r ≠ 0`, bridging `TauCeti.Probability.weighted_poissonMeasure`. -/
@[simp, grind =]
theorem natSizeBias_poissonMeasure (r : ℝ≥0) :
    natSizeBias (poissonMeasure r) = if r = 0 then 0 else (poissonMeasure r).map Nat.succ :=
  TauCeti.Probability.weighted_poissonMeasure r

/-- At positive rate `r ≠ 0`, the count size-biased law of `poissonMeasure r` is its unit successor
pushforward `(poissonMeasure r).map Nat.succ`. -/
theorem natSizeBias_poissonMeasure_of_ne_zero {r : ℝ≥0} (hr : r ≠ 0) :
    natSizeBias (poissonMeasure r) = (poissonMeasure r).map Nat.succ := by
  rw [natSizeBias_poissonMeasure, ite_eq_right hr]

/-- When `μ` has positive finite extended first moment `0 < ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ < ∞`, its count
size-biased transform `natSizeBias μ` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_natSizeBias {μ : Measure ℕ}
    (hpos : 0 < ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ) (hfin : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ) ≠ ∞) :
    IsProbabilityMeasure (natSizeBias μ) :=
  Measure.isProbabilityMeasure_weighted_iff.mpr ⟨hpos, hfin⟩

/-- Every count size-biased measure assigns zero mass to `{0}`. -/
@[simp, grind =]
theorem natSizeBias_singleton_zero (μ : Measure ℕ) : natSizeBias μ {0} = 0 := by
  rw [natSizeBias_def, Measure.weighted_apply _ _ (measurableSet_singleton 0), lintegral_singleton]
  simp

private lemma lintegral_natCast_eq_ofReal_integral {μ : Measure ℕ}
    (h : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) :
    (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ) = ENNReal.ofReal (∫ k : ℕ, (k : ℝ) ∂μ) := by
  have hfun : (fun k : ℕ ↦ (k : ℝ≥0∞)) = fun k : ℕ ↦ ENNReal.ofReal (k : ℝ) := by
    funext k; simp
  rw [hfun, ← ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun k ↦ Nat.cast_nonneg k)]

private lemma toReal_lintegral_natCast {μ : Measure ℕ}
    (h : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) :
    (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ).toReal = ∫ k : ℕ, (k : ℝ) ∂μ := by
  rw [lintegral_natCast_eq_ofReal_integral h,
    ENNReal.toReal_ofReal (integral_nonneg fun k ↦ Nat.cast_nonneg k)]

/-- Expectation against `natSizeBias μ` for any real-valued observable `g : ℕ → ℝ`, expressed in
terms of the extended first moment `(∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ).toReal`. -/
theorem integral_natSizeBias (μ : Measure ℕ) (g : ℕ → ℝ) :
    ∫ k, g k ∂natSizeBias μ =
      (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ).toReal⁻¹ * ∫ k, (k : ℝ) * g k ∂μ := by
  rw [natSizeBias_def, Measure.integral_weighted Measurable.of_discrete.aemeasurable]
  simp only [ENNReal.coe_natCast, NNReal.smul_def, NNReal.coe_natCast, smul_eq_mul]

/-- When `k ↦ (k : ℝ)` is `μ`-integrable, expectation against `natSizeBias μ` divides the
count-weighted expectation `∫ k, (k : ℝ) * g k ∂μ` by the real first moment `∫ k, (k : ℝ) ∂μ`. -/
theorem integral_natSizeBias_of_integrable {μ : Measure ℕ}
    (h1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) (g : ℕ → ℝ) :
    ∫ k, g k ∂natSizeBias μ = (∫ k : ℕ, (k : ℝ) ∂μ)⁻¹ * ∫ k, (k : ℝ) * g k ∂μ := by
  rw [integral_natSizeBias, toReal_lintegral_natCast h1]

/-! ### Private helpers for discrete count laws and compound convolutions -/

private lemma withDensity_natCast_convolutionPower (ξ : Measure ℕ) [SFinite ξ] :
    ∀ n : ℕ, (ξ.convolutionPower (n + 1)).withDensity (fun k : ℕ ↦ (k : ℝ≥0∞)) =
      ((n + 1 : ℕ) : ℝ≥0∞) • (ξ.convolutionPower n ∗ ξ.withDensity (fun k : ℕ ↦ (k : ℝ≥0∞))) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hmeas : Measurable (fun k : ℕ ↦ (k : ℝ≥0∞)) := Measurable.of_discrete
    refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
    rw [lintegral_withDensity_eq_lintegral_mul _ hmeas hf,
      Measure.lintegral_convolutionPower_succ _ _ _ Measurable.of_discrete]
    simp only [Pi.mul_apply]
    have hsplit (x y : ℕ) : ((x + y : ℕ) : ℝ≥0∞) * f (x + y) =
        (x : ℝ≥0∞) * f (x + y) + (y : ℝ≥0∞) * f (x + y) := by
      push_cast; rw [right_distrib]
    simp_rw [hsplit]
    have hadd : ∫⁻ x, ∫⁻ y, ((x : ℝ≥0∞) * f (x + y) + (y : ℝ≥0∞) * f (x + y)) ∂ξ
        ∂ξ.convolutionPower (n + 1) =
        (∫⁻ x, ∫⁻ y, (x : ℝ≥0∞) * f (x + y) ∂ξ ∂ξ.convolutionPower (n + 1)) +
          ∫⁻ x, ∫⁻ y, (y : ℝ≥0∞) * f (x + y) ∂ξ ∂ξ.convolutionPower (n + 1) := by
      rw [← lintegral_add_left Measurable.of_discrete]
      exact lintegral_congr fun _ ↦ lintegral_add_left Measurable.of_discrete _
    rw [hadd]
    have hfirst : ∫⁻ x, ∫⁻ y, (x : ℝ≥0∞) * f (x + y) ∂ξ ∂ξ.convolutionPower (n + 1) =
        ((n + 1 : ℕ) : ℝ≥0∞) *
          ∫⁻ x, ∫⁻ y, (y : ℝ≥0∞) * f (x + y) ∂ξ ∂ξ.convolutionPower (n + 1) := by
      have hpull : (fun x : ℕ ↦ ∫⁻ y, (x : ℝ≥0∞) * f (x + y) ∂ξ) =
          ((fun k : ℕ ↦ (k : ℝ≥0∞)) * fun x : ℕ ↦ ∫⁻ y, f (x + y) ∂ξ) := by
        funext x; simp only [Pi.mul_apply]; exact lintegral_const_mul _ Measurable.of_discrete
      rw [lintegral_congr (congrFun hpull),
        ← lintegral_withDensity_eq_lintegral_mul _ hmeas Measurable.of_discrete, ih,
        lintegral_smul_measure, smul_eq_mul]
      congr 1
      rw [Measure.lintegral_conv Measurable.of_discrete,
        Measure.lintegral_convolutionPower_succ _ _ _ Measurable.of_discrete]
      refine lintegral_congr fun u ↦ ?_
      rw [lintegral_withDensity_eq_lintegral_mul _ hmeas Measurable.of_discrete]
      simp only [Pi.mul_apply]
      calc
        ∫⁻ v, (v : ℝ≥0∞) * ∫⁻ y, f (u + v + y) ∂ξ ∂ξ
          = ∫⁻ v, ∫⁻ y, (v : ℝ≥0∞) * f (u + v + y) ∂ξ ∂ξ :=
            lintegral_congr fun _ ↦ (lintegral_const_mul _ Measurable.of_discrete).symm
        _ = ∫⁻ y, ∫⁻ v, (v : ℝ≥0∞) * f (u + v + y) ∂ξ ∂ξ :=
            lintegral_lintegral_swap Measurable.of_discrete.aemeasurable
        _ = ∫⁻ y, ∫⁻ v, (v : ℝ≥0∞) * f (u + y + v) ∂ξ ∂ξ :=
            lintegral_congr fun _ ↦ lintegral_congr fun _ ↦ by rw [Nat.add_right_comm]
    rw [hfirst, lintegral_smul_measure, smul_eq_mul, Measure.lintegral_conv Measurable.of_discrete]
    have hrhs : ∫⁻ x, ∫⁻ y, f (x + y) ∂ξ.withDensity (fun k : ℕ ↦ (k : ℝ≥0∞))
        ∂ξ.convolutionPower (n + 1) =
        ∫⁻ x, ∫⁻ y, (y : ℝ≥0∞) * f (x + y) ∂ξ ∂ξ.convolutionPower (n + 1) :=
      lintegral_congr fun _ ↦ by
        simpa only [Pi.mul_apply] using
          lintegral_withDensity_eq_lintegral_mul _ hmeas Measurable.of_discrete
    rw [hrhs]
    push_cast
    simp only [right_distrib, one_mul]

private lemma withDensity_natCast_compoundPoissonMeasure (r : ℝ≥0) (ξ : Measure ℕ)
    [SFinite ξ] :
    (TauCeti.Probability.compoundPoissonMeasure r ξ).withDensity (fun k : ℕ ↦ (k : ℝ≥0∞)) =
      (r : ℝ≥0∞) • (TauCeti.Probability.compoundPoissonMeasure r ξ ∗
        ξ.withDensity (fun k : ℕ ↦ (k : ℝ≥0∞))) := by
  have hmeas : Measurable (fun k : ℕ ↦ (k : ℝ≥0∞)) := Measurable.of_discrete
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  let g : ℕ → ℝ≥0∞ := fun n ↦ match n with
    | 0 => 0
    | m + 1 => ∫⁻ z, f z ∂(ξ.convolutionPower m ∗ ξ.withDensity (fun k : ℕ ↦ (k : ℝ≥0∞)))
  have hterm (n : ℕ) : ∫⁻ x, (x : ℝ≥0∞) * f x ∂ξ.convolutionPower n = (n : ℝ≥0∞) * g n := by
    cases n with
    | zero => simp [g]
    | succ m =>
      have hwd := lintegral_withDensity_eq_lintegral_mul (ξ.convolutionPower (m + 1)) hmeas hf
      simp only [Pi.mul_apply] at hwd
      rw [← hwd, withDensity_natCast_convolutionPower ξ m, lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_withDensity_eq_lintegral_mul _ hmeas hf]
  simp only [Pi.mul_apply]
  rw [TauCeti.Probability.lintegral_compoundPoissonMeasure]
  simp_rw [hterm]
  have hpois := lintegral_withDensity_eq_lintegral_mul (poissonMeasure r) hmeas
    (Measurable.of_discrete : Measurable g)
  simp only [Pi.mul_apply] at hpois
  rw [← hpois, TauCeti.Probability.withDensity_natCast_poissonMeasure, lintegral_smul_measure,
    smul_eq_mul, lintegral_map Measurable.of_discrete Measurable.of_discrete]
  simp only [g, Nat.succ_eq_add_one, lintegral_smul_measure, smul_eq_mul]
  congr 1
  rw [Measure.lintegral_conv hf, TauCeti.Probability.lintegral_compoundPoissonMeasure]
  exact lintegral_congr fun _ ↦ Measure.lintegral_conv hf

private lemma poissonBinomialWeight_insert_update_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → unitInterval) {i : ι} {t : Finset ι} (hit : i ∉ t) :
    (TauCeti.Probability.poissonBinomialWeight p (insert i t) : ℝ) =
      (p i : ℝ) *
        (TauCeti.Probability.poissonBinomialWeight (Function.update p i 0) t : ℝ) := by
  have hp1 : (∏ j ∈ t, (Function.update p i 0 j : ℝ)) = ∏ j ∈ t, (p j : ℝ) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hit)]
  have hp2 : (∏ j ∈ tᶜ.erase i, (σ (Function.update p i 0 j) : ℝ)) =
      ∏ j ∈ tᶜ.erase i, (σ (p j) : ℝ) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hmc : i ∈ tᶜ := Finset.mem_compl.mpr hit
  have her : (insert i t)ᶜ = tᶜ.erase i := by ext; simp
  rw [TauCeti.Probability.poissonBinomialWeight_def,
    TauCeti.Probability.poissonBinomialWeight_def]
  simp only [NNReal.coe_mul, NNReal.coe_prod, unitInterval.coe_toNNReal]
  rw [Finset.prod_insert hit, her, ← Finset.mul_prod_erase tᶜ _ hmc, hp1, hp2,
    Function.update_self]
  simp only [unitInterval.symm_zero, Set.Icc.coe_one, one_mul]
  ring

private lemma poissonBinomialWeight_update_zero_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → unitInterval) {i : ι} {t : Finset ι} (hit : i ∈ t) :
    TauCeti.Probability.poissonBinomialWeight (Function.update p i 0) t = 0 := by
  by_contra hne
  exact (((TauCeti.Probability.poissonBinomialWeight_ne_zero_iff _ _).mp hne).1 i hit)
    (Function.update_self i 0 p)

/-! ### Parametric count size-biasing laws, Mecke factorization, and monotone covariance -/

/-- Successor-shift characterization of positive-rate Poisson distributions: a probability measure
`μ` on `ℕ` satisfies `natSizeBias μ = μ.map Nat.succ` if and only if `μ = poissonMeasure r` for
some `r : ℝ≥0` with `r ≠ 0`. -/
theorem natSizeBias_eq_map_succ_iff {μ : Measure ℕ} [IsProbabilityMeasure μ] :
    natSizeBias μ = μ.map Nat.succ ↔ ∃ r : ℝ≥0, r ≠ 0 ∧ μ = poissonMeasure r := by
  refine ⟨fun h ↦ ?_, fun ⟨r, hr, hμ⟩ ↦ hμ ▸ natSizeBias_poissonMeasure_of_ne_zero hr⟩
  have hne : natSizeBias μ ≠ 0 := h ▸ IsProbabilityMeasure.ne_zero (μ.map Nat.succ)
  have hpos : 0 < ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ := by
    by_contra hle
    exact hne (Measure.weighted_eq_zero_of_lintegral_eq_zero
      (nonpos_iff_eq_zero.mp (not_lt.mp hle)))
  have hfin : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ) ≠ ∞ :=
    fun htop ↦ hne (Measure.weighted_eq_zero_of_lintegral_eq_top htop)
  let r : ℝ≥0 := (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ).toNNReal
  have hr_ne : r ≠ 0 := (ENNReal.toNNReal_pos hpos.ne' hfin).ne'
  have hr_coe : (r : ℝ≥0∞) = ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ := ENNReal.coe_toNNReal hfin
  have hpanj : IsPanjerABZero μ 0 (r : ℝ) := fun k ↦ by
    have hsing := congrArg (fun ν : Measure ℕ ↦ ν {k + 1}) h
    rw [natSizeBias_def, Measure.weighted_apply _ _ (measurableSet_singleton (k + 1)),
      lintegral_singleton, Measure.map_apply Measurable.of_discrete
        (measurableSet_singleton (k + 1)), show Nat.succ ⁻¹' {k + 1} = {k} by ext; simp] at hsing
    simp only [ENNReal.coe_natCast, ← hr_coe] at hsing
    have hmul : ((k + 1 : ℕ) : ℝ≥0∞) * μ {k + 1} = (r : ℝ≥0∞) * μ {k} := by
      rw [← hsing, ← mul_assoc,
        ENNReal.mul_inv_cancel (by exact_mod_cast hr_ne) ENNReal.coe_ne_top, one_mul]
    simpa only [zero_mul, zero_add, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.coe_toReal, measureReal_def] using congrArg ENNReal.toReal hmul
  exact ⟨r, hr_ne,
    by simpa only [Real.toNNReal_coe] using (isPanjerABZero_zero_left_iff.mp hpanj).2⟩

/-- Count size-biasing `binomial 0 p` gives the zero measure. -/
@[simp, grind =]
theorem natSizeBias_binomial_zero (p : unitInterval) : natSizeBias (binomial 0 p) = 0 := by
  rw [binomial_zero, natSizeBias_dirac_zero]

/-- Count size-biasing `binomial n 0` gives the zero measure. -/
@[simp, grind =]
theorem natSizeBias_binomial_prob_zero (n : ℕ) : natSizeBias (binomial n 0) = 0 := by
  have hzero : binomial n 0 = Measure.dirac 0 := by
    refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
    cases k <;> simp [binomial_real_singleton]
  rw [hzero, natSizeBias_dirac_zero]

/-- Count size-biasing `binomial (n + 1) p` at positive success probability `p ≠ 0` gives the unit
successor pushforward `(binomial n p).map Nat.succ`. -/
theorem natSizeBias_binomial_succ (n : ℕ) {p : unitInterval} (hp : p ≠ 0) :
    natSizeBias (binomial (n + 1) p) = (binomial n p).map Nat.succ := by
  have hp_pos : (0 : ℝ) < p := lt_of_le_of_ne p.property.1 (fun h ↦ hp (Subtype.ext h.symm))
  have hc_pos : 0 < ((n + 1 : ℕ) : ℝ) * (p : ℝ) := by positivity
  rw [natSizeBias_def]
  refine Measure.weighted_eq_of_withDensity_eq_smul
    (c := ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (p : ℝ)))
    (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top (Measure.ext_of_singleton fun m ↦ ?_)
  rw [withDensity_apply _ (measurableSet_singleton m), lintegral_singleton, _root_.smul_apply,
    smul_eq_mul, Measure.map_apply Measurable.of_discrete (measurableSet_singleton m)]
  cases m with
  | zero => simp [show Nat.succ ⁻¹' {0} = ∅ by ext; simp]
  | succ k =>
    rw [show Nat.succ ⁻¹' {k + 1} = {k} by ext; simp, binomial_singleton, binomial_singleton]
    simp only [ENNReal.coe_natCast]
    by_cases hkn : k ≤ n
    · have hchoose : ((k + 1 : ℕ) : ℝ) * (((n + 1).choose (k + 1) : ℕ) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * ((n.choose k : ℕ) : ℝ) := by
        exact_mod_cast (by linarith [Nat.add_one_mul_choose_eq n k] :
          (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k)
      have hmass : ((k + 1 : ℕ) : ℝ) * (((n + 1).choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) *
            (1 - (p : ℝ)) ^ (n + 1 - (k + 1))) =
          (((n + 1 : ℕ) : ℝ) * (p : ℝ)) *
            ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) := by
        rw [Nat.succ_sub_succ_eq_sub, pow_succ]
        linear_combination ((p : ℝ) ^ k * (p : ℝ) * (1 - (p : ℝ)) ^ (n - k)) * hchoose
      rw [← ENNReal.ofReal_natCast (k + 1),
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (k + 1 : ℕ)),
        ← ENNReal.ofReal_mul hc_pos.le, hmass]
    · simp [Nat.choose_eq_zero_of_lt (by omega : n + 1 < k + 1),
        Nat.choose_eq_zero_of_lt (by omega : n < k)]

/-- Non-vacuity separation witness for `natSizeBias_eq_map_succ_iff`: the fair Bernoulli law
`binomial 1 (1 / 2)` has positive first moment so its size-biased measure is `Measure.dirac 1`,
which differs from `(binomial 1 (1 / 2)).map Nat.succ`. -/
theorem exists_natSizeBias_ne_map_succ :
    ∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧ natSizeBias μ ≠ μ.map Nat.succ := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  refine ⟨binomial 1 p, inferInstance, fun h ↦ ?_⟩
  obtain ⟨r, hr, heq⟩ := natSizeBias_eq_map_succ_iff.mp h
  have h2 := congrArg (fun ν : Measure ℕ ↦ ν.real {2}) heq
  simp only [binomial_real_singleton, poissonMeasure_real_singleton] at h2
  have hpos : 0 < Real.exp (-(r : ℝ)) * (r : ℝ) ^ 2 / ((2 : ℕ).factorial : ℝ) := by
    have hr0 : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
    positivity
  norm_num [Nat.choose] at h2
  linarith

/-- Count size-biasing `TauCeti.Probability.negativeBinomialMeasure r p` for `0 < r` and
`0 < p < 1` gives `(TauCeti.Probability.negativeBinomialMeasure (r + 1) p).map Nat.succ`. -/
theorem natSizeBias_negativeBinomialMeasure {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) :
    natSizeBias (TauCeti.Probability.negativeBinomialMeasure r p) =
      (TauCeti.Probability.negativeBinomialMeasure (r + 1) p).map Nat.succ := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure r p) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr.le hp0 hp1.le
  let _ : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure (r + 1) p) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure (by linarith) hp0 hp1.le
  have hc_pos : 0 < r * (1 - p) / p := by
    have : 0 < 1 - p := sub_pos.mpr hp1
    positivity
  rw [natSizeBias_def]
  refine Measure.weighted_eq_of_withDensity_eq_smul (c := ENNReal.ofReal (r * (1 - p) / p))
    (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top (Measure.ext_of_singleton fun m ↦ ?_)
  rw [withDensity_apply _ (measurableSet_singleton m), lintegral_singleton, _root_.smul_apply,
    smul_eq_mul, Measure.map_apply Measurable.of_discrete (measurableSet_singleton m)]
  cases m with
  | zero => simp [show Nat.succ ⁻¹' {0} = ∅ by ext; simp]
  | succ k =>
    have hrpow : Real.rpow p (r + 1) = Real.rpow p r * p := by
      change p ^ (r + 1) = p ^ r * p; rw [Real.rpow_add hp0, Real.rpow_one]
    have hmass : ((k + 1 : ℕ) : ℝ) *
          (TauCeti.Probability.negativeBinomialMeasure r p).real {k + 1} =
        (r * (1 - p) / p) *
          (TauCeti.Probability.negativeBinomialMeasure (r + 1) p).real {k} := by
      rw [TauCeti.Probability.negativeBinomialMeasure_real_singleton hr.le hp0 hp1.le,
        TauCeti.Probability.negativeBinomialMeasure_real_singleton (by linarith) hp0 hp1.le,
        TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hr.ne',
        TauCeti.Probability.negativeBinomialWeightReal_eq_gamma (by linarith : r + 1 ≠ 0),
        show ((k + 1 : ℕ) : ℝ) + r = (k : ℝ) + (r + 1) by push_cast; ring,
        Real.Gamma_add_one hr.ne', hrpow, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
      have hgr : Real.Gamma r ≠ 0 := (Real.Gamma_pos_of_pos hr).ne'
      field_simp [hp0.ne', hr.ne', hk1, hkf, hgr]
    rw [show Nat.succ ⁻¹' {k + 1} = {k} by ext; simp]
    simpa only [ENNReal.coe_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_mul hc_pos.le, ENNReal.ofReal_natCast, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)] using congrArg ENNReal.ofReal hmass

/-- Count size-biasing `TauCeti.Probability.negativeBinomialMeasure r 1` gives `0` for all `r`. -/
@[simp, grind =]
theorem natSizeBias_negativeBinomialMeasure_one_right (r : ℝ) :
    natSizeBias (TauCeti.Probability.negativeBinomialMeasure r 1) = 0 := by
  by_cases hr : 0 ≤ r
  · rw [TauCeti.Probability.negativeBinomialMeasure_eq_dirac_of_successProbability_eq_one hr,
      natSizeBias_dirac_zero]
  · rw [TauCeti.Probability.negativeBinomialMeasure_eq_zero_of_invalid (fun h ↦ hr h.1),
      natSizeBias_zero]

/-- Unnormalized leave-one-out count-weighted expectation identity for Poisson–binomial laws:
`∫ k, (k : ℝ) * f k ∂poissonBinomialMeasure p =
  ∑ i, (p i : ℝ) * ∫ k, f (k + 1) ∂poissonBinomialMeasure (Function.update p i 0)`
for every `p : ι → unitInterval` (including total mean zero) and every `f : ℕ → ℝ`. -/
theorem integral_mul_poissonBinomialMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → unitInterval) (f : ℕ → ℝ) :
    ∫ k, (k : ℝ) * f k ∂TauCeti.Probability.poissonBinomialMeasure p =
      ∑ i : ι, (p i : ℝ) *
        ∫ k, f (k + 1) ∂TauCeti.Probability.poissonBinomialMeasure (Function.update p i 0) := by
  rw [TauCeti.Probability.integral_poissonBinomialMeasure]
  simp only [smul_eq_mul, ← mul_assoc]
  have hcard (s : Finset ι) :
      (TauCeti.Probability.poissonBinomialWeight p s : ℝ) * (s.card : ℝ) * f s.card =
        ∑ i : ι, if i ∈ s then (TauCeti.Probability.poissonBinomialWeight p s : ℝ) * f s.card
          else 0 := by
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring
  simp_rw [hcard]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.Probability.integral_poissonBinomialMeasure]
  simp only [smul_eq_mul]
  rw [← Finset.sum_filter, Finset.mul_sum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (i ∉ ·)]
  have hz : ∑ t ∈ Finset.univ.filter (fun t : Finset ι ↦ ¬ i ∉ t),
      (p i : ℝ) * ((TauCeti.Probability.poissonBinomialWeight (Function.update p i 0) t : ℝ) *
        f (t.card + 1)) = 0 :=
    Finset.sum_eq_zero fun t ht ↦ by
      simp [poissonBinomialWeight_update_zero_of_mem p (not_not.mp (Finset.mem_filter.mp ht).2)]
  rw [hz, add_zero]
  exact Finset.sum_bij (fun s _ ↦ s.erase i) (fun _ _ ↦ by simp [Finset.mem_erase])
    (fun _ hs₁ _ hs₂ heq ↦ by
      rw [← Finset.insert_erase (Finset.mem_filter.mp hs₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp hs₂).2, heq])
    (fun t ht ↦ ⟨insert i t, by simp, Finset.erase_insert (Finset.mem_filter.mp ht).2⟩)
    (fun s hs ↦ by
      have hs' := (Finset.mem_filter.mp hs).2
      have hit : i ∉ s.erase i := Finset.notMem_erase i s
      rw [← mul_assoc, ← poissonBinomialWeight_insert_update_zero p hit,
        ← Finset.card_erase_add_one hs', Finset.insert_erase hs'])

/-- Leave-one-out mixture representation for the count size-biased law of a Poisson–binomial
distribution `TauCeti.Probability.poissonBinomialMeasure p` with `0 < ∑ i, (p i : ℝ)`. -/
theorem natSizeBias_poissonBinomialMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → unitInterval} (hp : 0 < ∑ i : ι, (p i : ℝ)) :
    natSizeBias (TauCeti.Probability.poissonBinomialMeasure p) =
      ∑ i : ι, ENNReal.ofReal ((p i : ℝ) / ∑ j : ι, (p j : ℝ)) •
        (TauCeti.Probability.poissonBinomialMeasure (Function.update p i 0)).map Nat.succ := by
  set r : ℝ := ∑ j : ι, (p j : ℝ)
  have hwd : (TauCeti.Probability.poissonBinomialMeasure p).withDensity (fun k : ℕ ↦ (k : ℝ≥0∞)) =
      ∑ i : ι, ENNReal.ofReal (p i : ℝ) •
        (TauCeti.Probability.poissonBinomialMeasure (Function.update p i 0)).map Nat.succ := by
    refine Measure.ext_of_singleton fun m ↦ ?_
    rw [withDensity_apply _ (measurableSet_singleton m), lintegral_singleton, _root_.sum_apply]
    simp only [_root_.smul_apply, smul_eq_mul,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton m)]
    cases m with
    | zero => simp [show Nat.succ ⁻¹' {0} = ∅ by ext; simp]
    | succ k =>
      rw [show Nat.succ ⁻¹' {k + 1} = {k} by ext; simp]
      let f : ℕ → ℝ := Set.indicator {k + 1} 1
      have hident := integral_mul_poissonBinomialMeasure p f
      have hlhs : ∫ j, (j : ℝ) * f j ∂TauCeti.Probability.poissonBinomialMeasure p =
          ((k + 1 : ℕ) : ℝ) * (TauCeti.Probability.poissonBinomialMeasure p).real {k + 1} := by
        rw [show (fun j : ℕ ↦ (j : ℝ) * f j) =
            Set.indicator {k + 1} (fun _ ↦ ((k + 1 : ℕ) : ℝ)) by
          funext j; by_cases hj : j = k + 1 <;> simp [f, hj],
          integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul, mul_comm]
      have hrhs_i (i : ι) :
          ∫ j, f (j + 1) ∂TauCeti.Probability.poissonBinomialMeasure (Function.update p i 0) =
            (TauCeti.Probability.poissonBinomialMeasure (Function.update p i 0)).real {k} := by
        rw [show (fun j : ℕ ↦ f (j + 1)) = Set.indicator {k} (fun _ ↦ (1 : ℝ)) by
          funext j; by_cases hj : j = k <;> simp [f, hj],
          integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul, mul_one]
      rw [hlhs] at hident
      simp_rw [hrhs_i] at hident
      have hofReal := congrArg ENNReal.ofReal hident
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _),
        ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
          mul_nonneg (p i).property.1 measureReal_nonneg)] at hofReal
      rw [hofReal]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [ENNReal.ofReal_mul (p i).property.1, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have htotal : ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂TauCeti.Probability.poissonBinomialMeasure p =
      ENNReal.ofReal r := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hwd, _root_.sum_apply]
    simp only [_root_.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (p i).property.1)]
  rw [natSizeBias_def, Measure.weighted_def]
  simp only [ENNReal.coe_natCast]
  rw [htotal, hwd, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [smul_smul, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hp.le),
      ENNReal.ofReal_inv_of_pos hp]

/-- Extended first moment of a compound Poisson measure on `ℕ`:
`∫⁻ k : ℕ, (k : ℝ≥0∞) ∂compoundPoissonMeasure r ξ = r * ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ξ`. -/
theorem lintegral_natCast_compoundPoissonMeasure (r : ℝ≥0) (ξ : Measure ℕ)
    [IsProbabilityMeasure ξ] :
    (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂TauCeti.Probability.compoundPoissonMeasure r ξ) =
      (r : ℝ≥0∞) * ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ξ := by
  have h := congrArg (fun ν : Measure ℕ ↦ ν Set.univ)
    (withDensity_natCast_compoundPoissonMeasure r ξ)
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, _root_.smul_apply,
    smul_eq_mul] at h
  rw [h, show (TauCeti.Probability.compoundPoissonMeasure r ξ ∗
      ξ.withDensity (fun k : ℕ ↦ (k : ℝ≥0∞))) Set.univ = ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ξ from by
    rw [← lintegral_one, Measure.lintegral_conv measurable_const]
    simp only [lintegral_one]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_const,
      measure_univ, mul_one]]

/-- Mecke compound-Poisson count size-biasing factorization: for `r ≠ 0` and probability measure
`ξ` with positive finite first moment, `natSizeBias (compoundPoissonMeasure r ξ) =
compoundPoissonMeasure r ξ ∗ natSizeBias ξ`. -/
theorem natSizeBias_compoundPoissonMeasure {r : ℝ≥0} (hr : r ≠ 0) {ξ : Measure ℕ}
    [IsProbabilityMeasure ξ] (hpos : 0 < ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ξ)
    (hfin : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ξ) ≠ ∞) :
    natSizeBias (TauCeti.Probability.compoundPoissonMeasure r ξ) =
      TauCeti.Probability.compoundPoissonMeasure r ξ ∗ natSizeBias ξ := by
  let _ : IsProbabilityMeasure (natSizeBias ξ) := isProbabilityMeasure_natSizeBias hpos hfin
  set m := ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ξ
  have hxi_wd : ξ.withDensity (fun k : ℕ ↦ (k : ℝ≥0∞)) = m • natSizeBias ξ := by
    rw [natSizeBias_def, Measure.weighted_def]
    simp only [ENNReal.coe_natCast, smul_smul]
    change _ = (m * m⁻¹) • ξ.withDensity (fun k : ℕ ↦ (k : ℝ≥0∞))
    rw [ENNReal.mul_inv_cancel hpos.ne' hfin, one_smul]
  rw [natSizeBias_def]
  refine Measure.weighted_eq_of_withDensity_eq_smul
    (mul_ne_zero (by exact_mod_cast hr) hpos.ne') (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) ?_
  simp only [ENNReal.coe_natCast]
  rw [withDensity_natCast_compoundPoissonMeasure r ξ, hxi_wd, Measure.conv_smul_right, smul_smul]

/-- Monotone expectation comparison under count size-biasing: for `[IsProbabilityMeasure μ]` with
positive finite first moment and bounded `Monotone f`, `∫ k, f k ∂μ ≤ ∫ k, f k ∂natSizeBias μ`. -/
theorem integral_le_integral_natSizeBias_of_monotone {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (h1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) (hpos : 0 < ∫ k : ℕ, (k : ℝ) ∂μ)
    {f : ℕ → ℝ} (hmono : Monotone f) (hbdd : ∃ C : ℝ, ∀ k : ℕ, |f k| ≤ C) :
    ∫ k, f k ∂μ ≤ ∫ k, f k ∂natSizeBias μ := by
  obtain ⟨C, hfC⟩ := hbdd
  have hint_f : Integrable f μ := (integrable_const C).mono'
    Measurable.of_discrete.aestronglyMeasurable
    (ae_of_all _ fun k ↦ by simpa only [Real.norm_eq_abs] using hfC k)
  have hint_kf : Integrable (fun k : ℕ ↦ (k : ℝ) * f k) μ :=
    (h1.mul_const C).mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
      exact mul_le_mul_of_nonneg_left (hfC k) (Nat.cast_nonneg k))
  have hinner (k : ℕ) : 0 ≤ ((∫ j : ℕ, (j : ℝ) * f j ∂μ) - (∫ j : ℕ, (j : ℝ) ∂μ) * f k -
      (k : ℝ) * (∫ j : ℕ, f j ∂μ)) + (k : ℝ) * f k := by
    have h0 : 0 ≤ ∫ j : ℕ, ((j : ℝ) - (k : ℝ)) * (f j - f k) ∂μ := integral_nonneg fun j ↦ by
      rcases le_total j k with hjk | hkj
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hjk))
          (sub_nonpos.mpr (hmono hjk))
      · exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hkj)) (sub_nonneg.mpr (hmono hkj))
    have hi1 : Integrable (fun j : ℕ ↦ (j : ℝ) * f j - (j : ℝ) * f k) μ :=
      hint_kf.sub (h1.mul_const (f k))
    have hi2 : Integrable (fun j : ℕ ↦ (j : ℝ) * f j - (j : ℝ) * f k - (k : ℝ) * f j) μ :=
      hi1.sub (hint_f.const_mul (k : ℝ))
    rw [show (fun j : ℕ ↦ ((j : ℝ) - (k : ℝ)) * (f j - f k)) =
        fun j : ℕ ↦ ((j : ℝ) * f j - (j : ℝ) * f k - (k : ℝ) * f j) + (k : ℝ) * f k by
          funext j; ring,
      integral_add hi2 (integrable_const _), integral_sub hi1 (hint_f.const_mul (k : ℝ)),
      integral_sub hint_kf (h1.mul_const (f k)), integral_mul_const, integral_const_mul,
      integral_const] at h0
    simpa only [probReal_univ, one_smul] using h0
  have houter : 0 ≤ ∫ k : ℕ, (((∫ j : ℕ, (j : ℝ) * f j ∂μ) - (∫ j : ℕ, (j : ℝ) ∂μ) * f k -
      (k : ℝ) * (∫ j : ℕ, f j ∂μ)) + (k : ℝ) * f k) ∂μ := integral_nonneg hinner
  have ho1 : Integrable (fun k : ℕ ↦
      (∫ j : ℕ, (j : ℝ) * f j ∂μ) - (∫ j : ℕ, (j : ℝ) ∂μ) * f k) μ :=
    (integrable_const _).sub (hint_f.const_mul _)
  have ho2 : Integrable (fun k : ℕ ↦
      (∫ j : ℕ, (j : ℝ) * f j ∂μ) - (∫ j : ℕ, (j : ℝ) ∂μ) * f k -
        (k : ℝ) * (∫ j : ℕ, f j ∂μ)) μ := ho1.sub (h1.mul_const _)
  rw [integral_add ho2 hint_kf, integral_sub ho1 (h1.mul_const _),
    integral_sub (integrable_const _) (hint_f.const_mul _), integral_const, integral_const_mul,
    integral_mul_const] at houter
  simp only [probReal_univ, one_smul] at houter
  rw [integral_natSizeBias_of_integrable h1, ← div_eq_inv_mul, le_div_iff₀ hpos]
  linarith

private lemma integrable_natCast_of_sq {μ : Measure ℕ}
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) : Integrable (fun k : ℕ ↦ (k : ℝ)) μ :=
  h2.mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun k ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      nlinarith)

/-- If a measure `μ` on `ℕ` has positive first moment and finite second moment, then
`k ↦ (k : ℝ)` is integrable against `natSizeBias μ`. -/
theorem integrable_natCast_natSizeBias {μ : Measure ℕ}
    (_hpos : 0 < ∫ k : ℕ, (k : ℝ) ∂μ) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (natSizeBias μ) := by
  have h1 := integrable_natCast_of_sq h2
  have hl : (∫⁻ k : ℕ, ((k : ℝ≥0) : ℝ≥0∞) ∂μ) = ENNReal.ofReal (∫ k : ℕ, (k : ℝ) ∂μ) := by
    simpa only [ENNReal.coe_natCast] using lintegral_natCast_eq_ofReal_integral h1
  rw [natSizeBias_def, Measure.integrable_weighted_iff Measurable.of_discrete.aemeasurable
    (hl ▸ ENNReal.ofReal_ne_top)]
  simpa only [NNReal.smul_def, NNReal.coe_natCast, smul_eq_mul, sq] using h2

/-- Variance-over-mean shift identity: for `[IsProbabilityMeasure μ]` with `m = ∫ k, (k : ℝ) ∂μ > 0`
and finite second moment, `∫ k, (k : ℝ) ∂natSizeBias μ - m = (∫ k, ((k : ℝ) - m) ^ 2 ∂μ) / m`. -/
theorem integral_natCast_natSizeBias_sub_eq {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hpos : 0 < ∫ k : ℕ, (k : ℝ) ∂μ) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    (∫ k : ℕ, (k : ℝ) ∂natSizeBias μ) - ∫ k : ℕ, (k : ℝ) ∂μ =
      (∫ k : ℕ, ((k : ℝ) - ∫ j : ℕ, (j : ℝ) ∂μ) ^ 2 ∂μ) / ∫ k : ℕ, (k : ℝ) ∂μ := by
  set m : ℝ := ∫ j : ℕ, (j : ℝ) ∂μ
  have hm : 0 < m := hpos
  have h1 := integrable_natCast_of_sq h2
  rw [integral_natSizeBias_of_integrable h1]
  change m⁻¹ * (∫ k : ℕ, (k : ℝ) * (k : ℝ) ∂μ) - m = (∫ k : ℕ, ((k : ℝ) - m) ^ 2 ∂μ) / m
  have hsub_int : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2 - 2 * m * (k : ℝ)) μ :=
    h2.sub (h1.const_mul (2 * m))
  have hvar : (∫ k : ℕ, ((k : ℝ) - m) ^ 2 ∂μ) = (∫ k : ℕ, (k : ℝ) ^ 2 ∂μ) - m ^ 2 := by
    rw [show (fun k : ℕ ↦ ((k : ℝ) - m) ^ 2) =
        fun k : ℕ ↦ ((k : ℝ) ^ 2 - 2 * m * (k : ℝ)) + m ^ 2 by funext k; ring,
      integral_add hsub_int (integrable_const _), integral_sub h2 (h1.const_mul (2 * m)),
      integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    change (∫ k : ℕ, (k : ℝ) ^ 2 ∂μ) - 2 * m * m + m ^ 2 = (∫ k : ℕ, (k : ℝ) ^ 2 ∂μ) - m ^ 2
    ring
  rw [show (fun k : ℕ ↦ (k : ℝ) * (k : ℝ)) = fun k : ℕ ↦ (k : ℝ) ^ 2 by funext k; ring, hvar]
  field_simp [hm.ne']

/-- Nonnegativity of the size-biased mean shift
`0 ≤ ∫ k, (k : ℝ) ∂natSizeBias μ - ∫ k, (k : ℝ) ∂μ`. -/
theorem integral_natCast_natSizeBias_sub_nonneg {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hpos : 0 < ∫ k : ℕ, (k : ℝ) ∂μ) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    0 ≤ (∫ k : ℕ, (k : ℝ) ∂natSizeBias μ) - ∫ k : ℕ, (k : ℝ) ∂μ := by
  rw [integral_natCast_natSizeBias_sub_eq hpos h2]
  exact div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) hpos.le

end ProbabilityTheory
