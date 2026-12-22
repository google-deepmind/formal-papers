/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Sequential.EProcess

import Mathlib.Probability.Distributions.Bernoulli

/-!
# Conformal Prediction Sets, Classification Non-Conformity Scores, and E-Variable Calibration

Reusable foundations for conformal prediction sets, finite-label probability non-conformity scores,
and oracle e-variable calibration, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Score-threshold conformal prediction sets** (`Statistics.scorePredictionSet`,
   `Statistics.strictScorePredictionSet`): closed and strict sublevel prediction sets
   `{y | L x y ≤ τ}` and `{y | L x y < τ}`, membership simp/grind APIs, nestedness, threshold
   monotonicity, score antitonicity, empty and universal boundary characterizations, and Borel
   measurability.
2. **Marginal conformal coverage** (`Statistics.HasMarginalCoverage`): finite-sample coverage
   predicate `1 - ε ≤ P.real {ω | Y_test ω ∈ C (fun i ↦ (X_cal i ω, Y_cal i ω)) (X_test ω)}`
   with unfolding, error-level monotonicity, and prediction-set monotonicity.
3. **Classification probability non-conformity scores** (`Statistics.probScoreNonconformity`):
   inverse-probability non-conformity score `1 - pHat x y`, unit-interval bounds, measurability,
   reciprocal cardinality bound `#S * (1 - τ) ≤ 1` and floor bound `#S ≤ ⌊1 / (1 - τ)⌋₊` on the
   probability simplex, and pigeonhole non-emptiness for `1 - (#𝒴)⁻¹ ≤ τ`.
4. **E-variable calibration bridge and oracle e-conformal coverage**
   (`Statistics.eVariableOfNonneg`, `Statistics.isEVariable_eVariableOfNonneg`,
   `Statistics.measureReal_ge_one_div_mul_le`, `Statistics.measureReal_ge_integral_div_le`,
   `Statistics.measureReal_gt_integral_div_le`, `Statistics.oracleEConformal_coverage`,
   `Statistics.oracleEConformal_strict_coverage`): expectation-normalized e-variables, rescaled
   Markov tail inequalities (including the `∫ Z = 0` boundary case), and finite-sample marginal
   coverage for oracle e-conformal prediction sets.
5. **Nontrivial witnesses**: finite-label probability simplex witness and Bernoulli oracle
   e-conformal coverage witness.

## Main definitions

- `Statistics.scorePredictionSet`, `Statistics.strictScorePredictionSet`: closed and strict
  sublevel conformal prediction sets `{y | L x y ≤ τ}` and `{y | L x y < τ}`.
- `Statistics.HasMarginalCoverage`: finite-sample marginal `1 - ε` conformal coverage predicate.
- `Statistics.probScoreNonconformity`: inverse-probability classification non-conformity score
  `1 - pHat x y`.
- `Statistics.eVariableOfNonneg`: expectation-normalized e-variable `ω ↦ Z ω / ∫ ω', Z ω' ∂P`.

## Main results

- **Score-threshold prediction sets**: `Statistics.scorePredictionSet_def`,
  `Statistics.strictScorePredictionSet_def`, `Statistics.mem_scorePredictionSet_iff`,
  `Statistics.mem_strictScorePredictionSet_iff`,
  `Statistics.strictScorePredictionSet_subset_scorePredictionSet`,
  `Statistics.scorePredictionSet_mono`, `Statistics.strictScorePredictionSet_mono`,
  `Statistics.scorePredictionSet_antitone_score`,
  `Statistics.strictScorePredictionSet_antitone_score`,
  `Statistics.scorePredictionSet_eq_empty_of_lt`, `Statistics.scorePredictionSet_eq_univ_of_le`,
  `Statistics.measurableSet_scorePredictionSet`,
  `Statistics.measurableSet_strictScorePredictionSet`.
- **Marginal coverage**: `Statistics.hasMarginalCoverage_def`, `Statistics.hasMarginalCoverage_iff`,
  `Statistics.HasMarginalCoverage.mono_error`, `Statistics.HasMarginalCoverage.mono_set`.
- **Classification non-conformity**: `Statistics.probScoreNonconformity_def`,
  `Statistics.probScoreNonconformity_nonneg`, `Statistics.probScoreNonconformity_le_one`,
  `Statistics.probScoreNonconformity_mem_Icc`, `Statistics.measurable_probScoreNonconformity`,
  `Statistics.card_filter_probScoreNonconformity_mul_le`,
  `Statistics.card_filter_probScoreNonconformity_le_floor`,
  `Statistics.nonempty_filter_probScoreNonconformity`.
- **E-variable calibration and oracle coverage**: `Statistics.eVariableOfNonneg_def`,
  `Statistics.eVariableOfNonneg_apply`, `Statistics.isEVariable_eVariableOfNonneg`,
  `Statistics.measureReal_ge_one_div_mul_le`, `Statistics.measureReal_ge_integral_div_le`,
  `Statistics.measureReal_gt_integral_div_le`, `Statistics.oracleEConformal_coverage`,
  `Statistics.oracleEConformal_strict_coverage`,
  `Statistics.hasMarginalCoverage_scorePredictionSet_of_oracle`.
- **Witnesses**: `Statistics.exists_nontrivial_probScoreNonconformity_witness`,
  `Statistics.exists_nontrivial_oracleEConformal_witness`.

## References

- V. Vovk and R. Wang, *E-values: Calibration, combination and applications*, The Annals of
  Statistics **49** (2021), no. 3, 1736–1754, `doi:10.1214/20-aos2020`, `arXiv:1912.06116`.
- V. Vovk, A. Gammerman, and G. R. Shafer, *Algorithmic Learning in a Random World*, 2nd ed.,
  Springer, 2022, `doi:10.1007/978-3-031-06649-8`.
- A. N. Angelopoulos and S. Bates, *Conformal Prediction: A Gentle Introduction*, Foundations and
  Trends in Machine Learning **16** (2023), no. 4, 494–591, `doi:10.1561/2200000101`.
* A. A. Balinsky, A. D. Balinsky, *When Can We Reuse a Calibration Set for Multiple Conformal
  Predictions?*, arXiv:2506.19689 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Finset

namespace Statistics

/-! ### Score-threshold conformal prediction sets -/

section PredictionSets

/-- The closed score-threshold conformal prediction set `{y | L x y ≤ τ}` for non-conformity
score `L`, threshold `τ`, and covariate `x`. -/
@[expose] def scorePredictionSet {𝒳 𝒴 : Type*} (L : 𝒳 → 𝒴 → ℝ) (τ : ℝ) (x : 𝒳) : Set 𝒴 :=
  {y | L x y ≤ τ}

/-- The strict score-threshold conformal prediction set `{y | L x y < τ}` for non-conformity
score `L`, threshold `τ`, and covariate `x`. -/
@[expose] def strictScorePredictionSet {𝒳 𝒴 : Type*} (L : 𝒳 → 𝒴 → ℝ) (τ : ℝ) (x : 𝒳) : Set 𝒴 :=
  {y | L x y < τ}

/-- Definitional unfolding of `scorePredictionSet`. -/
lemma scorePredictionSet_def {𝒳 𝒴 : Type*} (L : 𝒳 → 𝒴 → ℝ) (τ : ℝ) (x : 𝒳) :
    scorePredictionSet L τ x = {y | L x y ≤ τ} :=
  rfl

/-- Definitional unfolding of `strictScorePredictionSet`. -/
lemma strictScorePredictionSet_def {𝒳 𝒴 : Type*} (L : 𝒳 → 𝒴 → ℝ) (τ : ℝ) (x : 𝒳) :
    strictScorePredictionSet L τ x = {y | L x y < τ} :=
  rfl

/-- Membership characterization for `scorePredictionSet`. -/
@[simp, grind =]
lemma mem_scorePredictionSet_iff {𝒳 𝒴 : Type*} {L : 𝒳 → 𝒴 → ℝ} {τ : ℝ} {x : 𝒳} {y : 𝒴} :
    y ∈ scorePredictionSet L τ x ↔ L x y ≤ τ :=
  Iff.rfl

/-- Membership characterization for `strictScorePredictionSet`. -/
@[simp, grind =]
lemma mem_strictScorePredictionSet_iff {𝒳 𝒴 : Type*} {L : 𝒳 → 𝒴 → ℝ} {τ : ℝ} {x : 𝒳} {y : 𝒴} :
    y ∈ strictScorePredictionSet L τ x ↔ L x y < τ :=
  Iff.rfl

/-- Every strict score-threshold prediction set is contained in the corresponding closed
score-threshold prediction set. -/
lemma strictScorePredictionSet_subset_scorePredictionSet {𝒳 𝒴 : Type*} (L : 𝒳 → 𝒴 → ℝ) (τ : ℝ)
    (x : 𝒳) :
    strictScorePredictionSet L τ x ⊆ scorePredictionSet L τ x :=
  fun _ hy ↦ (mem_strictScorePredictionSet_iff.mp hy).le

/-- `scorePredictionSet` is monotone in the threshold `τ`. -/
lemma scorePredictionSet_mono {𝒳 𝒴 : Type*} (L : 𝒳 → 𝒴 → ℝ) (x : 𝒳) :
    Monotone (fun τ ↦ scorePredictionSet L τ x) :=
  fun _ _ hτ _ hy ↦ le_trans (mem_scorePredictionSet_iff.mp hy) hτ

/-- `strictScorePredictionSet` is monotone in the threshold `τ`. -/
lemma strictScorePredictionSet_mono {𝒳 𝒴 : Type*} (L : 𝒳 → 𝒴 → ℝ) (x : 𝒳) :
    Monotone (fun τ ↦ strictScorePredictionSet L τ x) :=
  fun _ _ hτ _ hy ↦ lt_of_lt_of_le (mem_strictScorePredictionSet_iff.mp hy) hτ

/-- `scorePredictionSet` is antitone in the non-conformity score `L`. -/
lemma scorePredictionSet_antitone_score {𝒳 𝒴 : Type*} (τ : ℝ) (x : 𝒳) :
    Antitone (fun L : 𝒳 → 𝒴 → ℝ ↦ scorePredictionSet L τ x) :=
  fun _ _ hL _ hy ↦ le_trans (hL x _) (mem_scorePredictionSet_iff.mp hy)

/-- `strictScorePredictionSet` is antitone in the non-conformity score `L`. -/
lemma strictScorePredictionSet_antitone_score {𝒳 𝒴 : Type*} (τ : ℝ) (x : 𝒳) :
    Antitone (fun L : 𝒳 → 𝒴 → ℝ ↦ strictScorePredictionSet L τ x) :=
  fun _ _ hL _ hy ↦ lt_of_le_of_lt (hL x _) (mem_strictScorePredictionSet_iff.mp hy)

/-- When every label has non-conformity score strictly above `τ`, `scorePredictionSet` is empty. -/
lemma scorePredictionSet_eq_empty_of_lt {𝒳 𝒴 : Type*} {L : 𝒳 → 𝒴 → ℝ} {τ : ℝ} {x : 𝒳}
    (h : ∀ y, τ < L x y) :
    scorePredictionSet L τ x = ∅ := by
  ext y
  simp [not_le.mpr (h y)]

/-- When every label has non-conformity score at most `τ`, `scorePredictionSet` is `Set.univ`. -/
lemma scorePredictionSet_eq_univ_of_le {𝒳 𝒴 : Type*} {L : 𝒳 → 𝒴 → ℝ} {τ : ℝ} {x : 𝒳}
    (h : ∀ y, L x y ≤ τ) :
    scorePredictionSet L τ x = Set.univ := by
  ext y
  simp [h y]

/-- Borel measurability of `scorePredictionSet` for a measurable score function `L x`. -/
@[measurability]
lemma measurableSet_scorePredictionSet {𝒳 𝒴 : Type*} [MeasurableSpace 𝒴] {L : 𝒳 → 𝒴 → ℝ}
    {x : 𝒳} (hL : Measurable (L x)) (τ : ℝ) :
    MeasurableSet (scorePredictionSet L τ x) :=
  hL measurableSet_Iic

/-- Borel measurability of `strictScorePredictionSet` for a measurable score function `L x`. -/
@[measurability]
lemma measurableSet_strictScorePredictionSet {𝒳 𝒴 : Type*} [MeasurableSpace 𝒴] {L : 𝒳 → 𝒴 → ℝ}
    {x : 𝒳} (hL : Measurable (L x)) (τ : ℝ) :
    MeasurableSet (strictScorePredictionSet L τ x) :=
  hL measurableSet_Iio

end PredictionSets

/-! ### Marginal conformal coverage -/

section MarginalCoverage

/-- Marginal `1 - ε` conformal coverage of a set-valued predictor `C` calibrated on `n` pairs
`(X_cal, Y_cal)` and evaluated at `(X_test, Y_test)` under measure `P`. -/
@[expose] def HasMarginalCoverage {n : ℕ} {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X_cal : Fin n → Ω → 𝒳) (Y_cal : Fin n → Ω → 𝒴) (X_test : Ω → 𝒳) (Y_test : Ω → 𝒴)
    (C : (Fin n → 𝒳 × 𝒴) → 𝒳 → Set 𝒴) (ε : ℝ) : Prop :=
  1 - ε ≤ P.real {ω | Y_test ω ∈ C (fun i ↦ (X_cal i ω, Y_cal i ω)) (X_test ω)}

/-- Definitional equality for `HasMarginalCoverage`. -/
lemma hasMarginalCoverage_def {n : ℕ} {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X_cal : Fin n → Ω → 𝒳) (Y_cal : Fin n → Ω → 𝒴) (X_test : Ω → 𝒳) (Y_test : Ω → 𝒴)
    (C : (Fin n → 𝒳 × 𝒴) → 𝒳 → Set 𝒴) (ε : ℝ) :
    HasMarginalCoverage P X_cal Y_cal X_test Y_test C ε =
      (1 - ε ≤ P.real {ω | Y_test ω ∈ C (fun i ↦ (X_cal i ω, Y_cal i ω)) (X_test ω)}) :=
  rfl

/-- Characterization of `HasMarginalCoverage` by the real measure of the coverage event. -/
lemma hasMarginalCoverage_iff {n : ℕ} {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X_cal : Fin n → Ω → 𝒳} {Y_cal : Fin n → Ω → 𝒴} {X_test : Ω → 𝒳} {Y_test : Ω → 𝒴}
    {C : (Fin n → 𝒳 × 𝒴) → 𝒳 → Set 𝒴} {ε : ℝ} :
    HasMarginalCoverage P X_cal Y_cal X_test Y_test C ε ↔
      1 - ε ≤ P.real {ω | Y_test ω ∈ C (fun i ↦ (X_cal i ω, Y_cal i ω)) (X_test ω)} :=
  Iff.rfl

/-- Marginal coverage is monotone in the miscoverage level `ε`: smaller `1 - ε` requires weaker
coverage. -/
protected lemma HasMarginalCoverage.mono_error {n : ℕ} {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X_cal : Fin n → Ω → 𝒳} {Y_cal : Fin n → Ω → 𝒴} {X_test : Ω → 𝒳}
    {Y_test : Ω → 𝒴} {C : (Fin n → 𝒳 × 𝒴) → 𝒳 → Set 𝒴} {ε₁ ε₂ : ℝ}
    (h : HasMarginalCoverage P X_cal Y_cal X_test Y_test C ε₁) (hε : ε₁ ≤ ε₂) :
    HasMarginalCoverage P X_cal Y_cal X_test Y_test C ε₂ :=
  (sub_le_sub_left hε 1).trans (hasMarginalCoverage_iff.mp h)

/-- Pointwise larger conformal prediction sets inherit marginal `1 - ε` coverage under any finite
measure `P`. -/
protected lemma HasMarginalCoverage.mono_set {n : ℕ} {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X_cal : Fin n → Ω → 𝒳} {Y_cal : Fin n → Ω → 𝒴}
    {X_test : Ω → 𝒳} {Y_test : Ω → 𝒴} {C₁ C₂ : (Fin n → 𝒳 × 𝒴) → 𝒳 → Set 𝒴} {ε : ℝ}
    (h : HasMarginalCoverage P X_cal Y_cal X_test Y_test C₁ ε)
    (hC : ∀ cal x, C₁ cal x ⊆ C₂ cal x) :
    HasMarginalCoverage P X_cal Y_cal X_test Y_test C₂ ε :=
  (hasMarginalCoverage_iff.mp h).trans (measureReal_mono fun _ hω ↦ hC _ _ hω)

end MarginalCoverage

/-! ### Classification probability non-conformity measure -/

section ProbScoreNonconformity

/-- Inverse-probability classification non-conformity score `1 - pHat x y` associated with a
conditional class-probability model `pHat : 𝒳 → 𝒴 → ℝ`. -/
@[expose] def probScoreNonconformity {𝒳 𝒴 : Type*} (pHat : 𝒳 → 𝒴 → ℝ) (x : 𝒳) (y : 𝒴) : ℝ :=
  1 - pHat x y

/-- Definitional unfolding of `probScoreNonconformity`. -/
lemma probScoreNonconformity_def {𝒳 𝒴 : Type*} (pHat : 𝒳 → 𝒴 → ℝ) (x : 𝒳) (y : 𝒴) :
    probScoreNonconformity pHat x y = 1 - pHat x y :=
  rfl

/-- `probScoreNonconformity` is nonnegative whenever `pHat x y ≤ 1`. -/
lemma probScoreNonconformity_nonneg {𝒳 𝒴 : Type*} {pHat : 𝒳 → 𝒴 → ℝ} {x : 𝒳} {y : 𝒴}
    (hp : pHat x y ≤ 1) :
    0 ≤ probScoreNonconformity pHat x y := by
  rw [probScoreNonconformity_def]
  exact sub_nonneg.mpr hp

/-- `probScoreNonconformity` is at most `1` whenever `0 ≤ pHat x y`. -/
lemma probScoreNonconformity_le_one {𝒳 𝒴 : Type*} {pHat : 𝒳 → 𝒴 → ℝ} {x : 𝒳} {y : 𝒴}
    (hp : 0 ≤ pHat x y) :
    probScoreNonconformity pHat x y ≤ 1 := by
  rw [probScoreNonconformity_def]
  exact sub_le_self 1 hp

/-- `probScoreNonconformity` maps `[0, 1]`-valued probability estimates into `[0, 1]`. -/
lemma probScoreNonconformity_mem_Icc {𝒳 𝒴 : Type*} {pHat : 𝒳 → 𝒴 → ℝ} {x : 𝒳} {y : 𝒴}
    (hp : pHat x y ∈ Set.Icc 0 1) :
    probScoreNonconformity pHat x y ∈ Set.Icc 0 1 :=
  ⟨probScoreNonconformity_nonneg hp.2, probScoreNonconformity_le_one hp.1⟩

/-- Borel measurability of `probScoreNonconformity pHat x` from measurability of `pHat x`. -/
@[fun_prop]
lemma measurable_probScoreNonconformity {𝒳 𝒴 : Type*} [MeasurableSpace 𝒴]
    {pHat : 𝒳 → 𝒴 → ℝ} {x : 𝒳} (hp : Measurable (pHat x)) :
    Measurable (probScoreNonconformity pHat x) :=
  measurable_const.sub hp

/-- Reciprocal cardinality product bound for finite-label probability conformal prediction sets:
if `pHat x` lies in the probability simplex over `𝒴` and `τ ≤ 1`, then the number of retained
labels satisfies `card * (1 - τ) ≤ 1`. -/
theorem card_filter_probScoreNonconformity_mul_le {𝒳 𝒴 : Type*} [Fintype 𝒴]
    {pHat : 𝒳 → 𝒴 → ℝ} {x : 𝒳} {τ : ℝ}
    (hp_nonneg : ∀ y, 0 ≤ pHat x y) (hp_sum : ∑ y : 𝒴, pHat x y = 1) (hτ : τ ≤ 1) :
    ((Finset.univ.filter (fun y ↦ probScoreNonconformity pHat x y ≤ τ)).card : ℝ) * (1 - τ) ≤
      1 := by
  rcases eq_or_lt_of_le hτ with rfl | hlt
  · simp
  · have hpos : 0 < 1 - τ := sub_pos.mpr hlt
    let S := Finset.univ.filter (fun y ↦ probScoreNonconformity pHat x y ≤ τ)
    have hcard_le : (S.card : ℝ) ≤ (∑ y ∈ S, pHat x y) / (1 - τ) := by
      rw [le_div_iff₀ hpos, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun y hy ↦ ?_
      have hmem : probScoreNonconformity pHat x y ≤ τ := (Finset.mem_filter.mp hy).2
      rw [probScoreNonconformity_def] at hmem
      linarith
    calc (S.card : ℝ) * (1 - τ)
        ≤ ((∑ y ∈ S, pHat x y) / (1 - τ)) * (1 - τ) := by gcongr
      _ = ∑ y ∈ S, pHat x y := div_mul_cancel₀ _ hpos.ne'
      _ ≤ ∑ y : 𝒴, pHat x y := Finset.sum_le_univ_sum_of_nonneg hp_nonneg
      _ = 1 := hp_sum

/-- Floor cardinality upper bound for finite-label probability conformal prediction sets: for
`τ < 1`, at most `⌊1 / (1 - τ)⌋₊` labels have `probScoreNonconformity pHat x y ≤ τ`. -/
theorem card_filter_probScoreNonconformity_le_floor {𝒳 𝒴 : Type*} [Fintype 𝒴]
    {pHat : 𝒳 → 𝒴 → ℝ} {x : 𝒳} {τ : ℝ}
    (hp_nonneg : ∀ y, 0 ≤ pHat x y) (hp_sum : ∑ y : 𝒴, pHat x y = 1) (hτ : τ < 1) :
    (Finset.univ.filter (fun y ↦ probScoreNonconformity pHat x y ≤ τ)).card ≤
      Nat.floor (1 / (1 - τ)) := by
  refine Nat.le_floor ((le_div_iff₀ (sub_pos.mpr hτ)).mpr ?_)
  exact card_filter_probScoreNonconformity_mul_le hp_nonneg hp_sum hτ.le

/-- Pigeonhole non-emptiness for finite-label probability conformal prediction sets: if `pHat x`
sums to `1` over a nonempty finite label space `𝒴` and `1 - (#𝒴)⁻¹ ≤ τ`, then at least one label
belongs to the prediction set. -/
theorem nonempty_filter_probScoreNonconformity {𝒳 𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    {pHat : 𝒳 → 𝒴 → ℝ} {x : 𝒳} {τ : ℝ}
    (hp_sum : ∑ y : 𝒴, pHat x y = 1) (hτ : 1 - (Fintype.card 𝒴 : ℝ)⁻¹ ≤ τ) :
    (Finset.univ.filter (fun y ↦ probScoreNonconformity pHat x y ≤ τ)).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
  have hlt : ∀ y ∈ (Finset.univ : Finset 𝒴), pHat x y < 1 - τ := by
    intro y hy
    have hnot : ¬ (probScoreNonconformity pHat x y ≤ τ) := hne hy
    rw [probScoreNonconformity_def, not_le] at hnot
    linarith
  have hsum_lt : ∑ y : 𝒴, pHat x y < ∑ _y : 𝒴, (1 - τ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hlt
  have hconst : ∑ _y : 𝒴, (1 - τ) = (Fintype.card 𝒴 : ℝ) * (1 - τ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_pos : (0 : ℝ) < Fintype.card 𝒴 := Nat.cast_pos.mpr Fintype.card_pos
  have hmul_le : (Fintype.card 𝒴 : ℝ) * (1 - τ) ≤ 1 := by
    calc (Fintype.card 𝒴 : ℝ) * (1 - τ)
        ≤ (Fintype.card 𝒴 : ℝ) * (Fintype.card 𝒴 : ℝ)⁻¹ := by
          gcongr
          linarith
      _ = 1 := mul_inv_cancel₀ hcard_pos.ne'
  linarith

end ProbScoreNonconformity

/-! ### E-variable bridge and rescaled Markov calibration -/

section EVariableBridge

/-- Expectation-normalized e-variable `ω ↦ Z ω / ∫ ω', Z ω' ∂P` associated with a nonnegative
`P`-integrable random variable `Z`. -/
@[expose] noncomputable def eVariableOfNonneg {Ω : Type*} [MeasurableSpace Ω] (Z : Ω → ℝ)
    (P : Measure Ω) (ω : Ω) : ℝ :=
  Z ω / ∫ ω', Z ω' ∂P

/-- Definitional unfolding of `eVariableOfNonneg`. -/
lemma eVariableOfNonneg_def {Ω : Type*} [MeasurableSpace Ω] (Z : Ω → ℝ) (P : Measure Ω) :
    eVariableOfNonneg Z P = fun ω ↦ Z ω / ∫ ω', Z ω' ∂P :=
  rfl

/-- Pointwise evaluation formula for `eVariableOfNonneg`. -/
@[simp, grind =]
lemma eVariableOfNonneg_apply {Ω : Type*} [MeasurableSpace Ω] (Z : Ω → ℝ) (P : Measure Ω)
    (ω : Ω) :
    eVariableOfNonneg Z P ω = Z ω / ∫ ω', Z ω' ∂P :=
  rfl

/-- Any `P`-almost everywhere nonnegative, `P`-integrable random variable `Z` with strictly
positive expectation normalizes to a `P`-e-variable `eVariableOfNonneg Z P`. -/
theorem isEVariable_eVariableOfNonneg {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → ℝ} {P : Measure Ω}
    (hnn : 0 ≤ᵐ[P] Z) (hint : Integrable Z P) (hpos : 0 < ∫ ω, Z ω ∂P) :
    ProbabilityTheory.IsEVariable (eVariableOfNonneg Z P) P := by
  refine ⟨hint.div_const _, ?_, ?_⟩
  · filter_upwards [hnn] with ω hω using div_nonneg hω hpos.le
  · simp only [eVariableOfNonneg_apply]
    rw [integral_div, div_self hpos.ne']

/-- Rescaled Markov inequality via e-variable calibration: for any `P`-a.e. nonnegative
`P`-integrable random variable `Z` and `0 < α`, `P.real {ω | 1 / α ≤ Z ω} ≤ (∫ ω, Z ω ∂P) * α`. -/
theorem measureReal_ge_one_div_mul_le {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → ℝ} {P : Measure Ω}
    (hnn : 0 ≤ᵐ[P] Z) (hint : Integrable Z P) {α : ℝ} (hα : 0 < α) :
    P.real {ω | 1 / α ≤ Z ω} ≤ (∫ ω, Z ω ∂P) * α := by
  rcases eq_or_lt_of_le (integral_nonneg_of_ae hnn) with hzero | hpos
  · have hZ0 : Z =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hzero.symm
    have hnull : P {ω | 1 / α ≤ Z ω} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hZ0)
      have hpos_val : 0 < Z ω := (one_div_pos.mpr hα).trans_le hω
      exact hpos_val.ne'
    rw [← hzero, zero_mul, measureReal_def, hnull, ENNReal.toReal_zero]
  · have hE : ProbabilityTheory.IsEVariable (eVariableOfNonneg Z P) P :=
      isEVariable_eVariableOfNonneg hnn hint hpos
    have hset : {ω | 1 / α ≤ Z ω} =
        {ω | 1 / ((∫ ω', Z ω' ∂P) * α) ≤ eVariableOfNonneg Z P ω} := by
      ext ω
      simp only [mem_ofPred_eq, eVariableOfNonneg_apply]
      rw [one_div, one_div, inv_le_iff_one_le_mul₀ hα, inv_le_iff_one_le_mul₀ (mul_pos hpos hα)]
      have heq : (Z ω / ∫ ω', Z ω' ∂P) * ((∫ ω', Z ω' ∂P) * α) = Z ω * α := by
        field_simp [hpos.ne']
      rw [heq]
    rw [hset]
    exact hE.measureReal_one_div_le (mul_pos hpos hα)

/-- Rescaled Markov tail bound at threshold `(∫ Z ∂P) / αtilde`: for `0 < ∫ Z ∂P` and `0 < αtilde`,
`P.real {ω | (∫ ω', Z ω' ∂P) / αtilde ≤ Z ω} ≤ αtilde`. -/
theorem measureReal_ge_integral_div_le {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → ℝ} {P : Measure Ω}
    (hnn : 0 ≤ᵐ[P] Z) (hint : Integrable Z P) (hpos : 0 < ∫ ω, Z ω ∂P)
    {αtilde : ℝ} (hα : 0 < αtilde) :
    P.real {ω | (∫ ω', Z ω' ∂P) / αtilde ≤ Z ω} ≤ αtilde := by
  have hle := measureReal_ge_one_div_mul_le hnn hint (div_pos hα hpos)
  have hset : {ω | (∫ ω', Z ω' ∂P) / αtilde ≤ Z ω} =
      {ω | 1 / (αtilde / ∫ ω', Z ω' ∂P) ≤ Z ω} := by
    ext ω
    simp only [mem_ofPred_eq, one_div_div]
  rw [hset]
  exact hle.trans_eq (mul_div_cancel₀ αtilde hpos.ne')

/-- Strict rescaled Markov tail bound at threshold `(∫ Z ∂P) / αtilde`: for any `P`-a.e.
nonnegative `P`-integrable `Z` and `0 < αtilde` (including when `∫ Z ∂P = 0`),
`P.real {ω | (∫ ω', Z ω' ∂P) / αtilde < Z ω} ≤ αtilde`. -/
theorem measureReal_gt_integral_div_le {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → ℝ} {P : Measure Ω}
    (hnn : 0 ≤ᵐ[P] Z) (hint : Integrable Z P) {αtilde : ℝ} (hα : 0 < αtilde) :
    P.real {ω | (∫ ω', Z ω' ∂P) / αtilde < Z ω} ≤ αtilde := by
  rcases eq_or_lt_of_le (integral_nonneg_of_ae hnn) with hzero | hpos
  · have hZ0 : Z =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hzero.symm
    have hnull : P {ω | (∫ ω', Z ω' ∂P) / αtilde < Z ω} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hZ0)
      rw [← hzero, zero_div] at hω
      exact hω.ne'
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    exact hα.le
  · have hE : ProbabilityTheory.IsEVariable (eVariableOfNonneg Z P) P :=
      isEVariable_eVariableOfNonneg hnn hint hpos
    have hset : {ω | (∫ ω', Z ω' ∂P) / αtilde ≤ Z ω} =
        {ω | 1 / αtilde ≤ eVariableOfNonneg Z P ω} := by
      ext ω
      simp only [mem_ofPred_eq, eVariableOfNonneg_apply]
      rw [div_le_iff₀ hα, le_div_iff₀ hpos, one_div, inv_mul_le_iff₀ hα, mul_comm αtilde (Z ω)]
    have hne_top : P {ω | (∫ ω', Z ω' ∂P) / αtilde ≤ Z ω} ≠ ⊤ := by
      rw [hset]
      exact ((hE.measure_one_div_le hα).trans_lt ENNReal.ofReal_lt_top).ne
    have hsub : {ω | (∫ ω', Z ω' ∂P) / αtilde < Z ω} ⊆
        {ω | (∫ ω', Z ω' ∂P) / αtilde ≤ Z ω} :=
      fun _ hlt ↦ mem_ofPred_eq.mpr (le_of_lt (mem_ofPred_eq.mp hlt))
    exact (measureReal_mono hsub hne_top).trans
      (measureReal_ge_integral_div_le hnn hint hpos hα)

/-- **Oracle e-conformal coverage theorem**: for a `P`-a.e. nonnegative, `P`-integrable
non-conformity score `ω ↦ L (X ω) (Y ω)` under a probability measure `P` and any `0 < αtilde`,
setting `τ := (∫ ω, L (X ω) (Y ω) ∂P) / αtilde` guarantees marginal coverage at least `1 - αtilde`
for `scorePredictionSet L τ`. -/
theorem oracleEConformal_coverage {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : 𝒳 → 𝒴 → ℝ} {X : Ω → 𝒳} {Y : Ω → 𝒴}
    (hnn : 0 ≤ᵐ[P] fun ω ↦ L (X ω) (Y ω))
    (hint : Integrable (fun ω ↦ L (X ω) (Y ω)) P)
    {αtilde : ℝ} (hα : 0 < αtilde) :
    1 - αtilde ≤
      P.real {ω | Y ω ∈ scorePredictionSet L ((∫ ω', L (X ω') (Y ω') ∂P) / αtilde) (X ω)} := by
  set τ := (∫ ω', L (X ω') (Y ω') ∂P) / αtilde
  have hnull : NullMeasurableSet {ω | L (X ω) (Y ω) ≤ τ} P :=
    nullMeasurableSet_le hint.aemeasurable aemeasurable_const
  have hcompl : {ω | L (X ω) (Y ω) ≤ τ}ᶜ = {ω | τ < L (X ω) (Y ω)} := by
    ext ω
    simp [not_le]
  have htail := measureReal_gt_integral_div_le hnn hint hα
  rw [← hcompl, probReal_compl_eq_one_sub₀ hnull] at htail
  have hcov : {ω | Y ω ∈ scorePredictionSet L τ (X ω)} = {ω | L (X ω) (Y ω) ≤ τ} := by
    ext ω
    simp [mem_scorePredictionSet_iff]
  rw [hcov]
  linarith

/-- **Strict oracle e-conformal coverage theorem**: when `0 < ∫ ω, L (X ω) (Y ω) ∂P`, setting
`τ := (∫ ω, L (X ω) (Y ω) ∂P) / αtilde` also guarantees marginal coverage at least `1 - αtilde`
for the strict prediction set `strictScorePredictionSet L τ`. -/
theorem oracleEConformal_strict_coverage {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : 𝒳 → 𝒴 → ℝ} {X : Ω → 𝒳} {Y : Ω → 𝒴}
    (hnn : 0 ≤ᵐ[P] fun ω ↦ L (X ω) (Y ω))
    (hint : Integrable (fun ω ↦ L (X ω) (Y ω)) P)
    (hpos : 0 < ∫ ω, L (X ω) (Y ω) ∂P)
    {αtilde : ℝ} (hα : 0 < αtilde) :
    1 - αtilde ≤
      P.real
        {ω | Y ω ∈ strictScorePredictionSet L ((∫ ω', L (X ω') (Y ω') ∂P) / αtilde) (X ω)} := by
  set τ := (∫ ω', L (X ω') (Y ω') ∂P) / αtilde
  have hnull : NullMeasurableSet {ω | L (X ω) (Y ω) < τ} P :=
    nullMeasurableSet_lt hint.aemeasurable aemeasurable_const
  have hcompl : {ω | L (X ω) (Y ω) < τ}ᶜ = {ω | τ ≤ L (X ω) (Y ω)} := by
    ext ω
    simp [not_lt]
  have htail := measureReal_ge_integral_div_le hnn hint hpos hα
  rw [← hcompl, probReal_compl_eq_one_sub₀ hnull] at htail
  have hcov : {ω | Y ω ∈ strictScorePredictionSet L τ (X ω)} = {ω | L (X ω) (Y ω) < τ} := by
    ext ω
    simp [mem_strictScorePredictionSet_iff]
  rw [hcov]
  linarith

/-- Bridge from `oracleEConformal_coverage` to `HasMarginalCoverage` for any calibration sample
`(X_cal, Y_cal)`. -/
theorem hasMarginalCoverage_scorePredictionSet_of_oracle {n : ℕ} {Ω 𝒳 𝒴 : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X_cal : Fin n → Ω → 𝒳) (Y_cal : Fin n → Ω → 𝒴)
    {L : 𝒳 → 𝒴 → ℝ} {X : Ω → 𝒳} {Y : Ω → 𝒴}
    (hnn : 0 ≤ᵐ[P] fun ω ↦ L (X ω) (Y ω))
    (hint : Integrable (fun ω ↦ L (X ω) (Y ω)) P)
    {αtilde : ℝ} (hα : 0 < αtilde) :
    HasMarginalCoverage P X_cal Y_cal X Y
      (fun _ ↦ scorePredictionSet L ((∫ ω', L (X ω') (Y ω') ∂P) / αtilde)) αtilde :=
  hasMarginalCoverage_iff.mpr (oracleEConformal_coverage hnn hint hα)

end EVariableBridge

/-! ### Domain-authentic non-vacuity witnesses -/

section Witnesses

private noncomputable abbrev bernoulliQuarterMeasure : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 4, by constructor <;> norm_num⟩

private lemma integral_bernoulliQuarterMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂bernoulliQuarterMeasure = (1 / 4 : ℝ) * f true + (3 / 4 : ℝ) * f false := by
  simp only [bernoulliQuarterMeasure, integral_bernoulliMeasure, smul_eq_mul]
  ring

/-- Non-vacuity witness for finite-label probability non-conformity cardinality and pigeonhole
bounds on `Fin 3` with class probabilities `(2 / 3, 1 / 6, 1 / 6)` and threshold `τ = 2 / 3`. -/
theorem exists_nontrivial_probScoreNonconformity_witness :
    ∃ (pHat : Unit → Fin 3 → ℝ) (τ : ℝ),
      (∀ y, 0 ≤ pHat () y) ∧ (∑ y : Fin 3, pHat () y = 1) ∧ τ < 1 ∧
      1 - (Fintype.card (Fin 3) : ℝ)⁻¹ ≤ τ ∧
      (Finset.univ.filter (fun y ↦ probScoreNonconformity pHat () y ≤ τ)).card = 1 ∧
      (Finset.univ.filter (fun y ↦ probScoreNonconformity pHat () y ≤ τ)).Nonempty := by
  let pHat : Unit → Fin 3 → ℝ := fun _ y ↦ ![2 / 3, 1 / 6, 1 / 6] y
  refine ⟨pHat, 2 / 3, fun y ↦ ?_, ?_, by norm_num, by norm_num, ?_, ?_⟩
  · fin_cases y <;> norm_num [pHat]
  · simp [Fin.sum_univ_three, pHat]
    norm_num
  · have hfilt : Finset.univ.filter (fun y ↦ probScoreNonconformity pHat () y ≤ 2 / 3) = {0} := by
      ext y
      fin_cases y <;> simp [pHat, probScoreNonconformity_def] <;> norm_num
    rw [hfilt, Finset.card_singleton]
  · exact nonempty_filter_probScoreNonconformity (pHat := pHat) (x := ()) (τ := 2 / 3)
      (by simp [Fin.sum_univ_three, pHat]; norm_num) (by norm_num)

/-- Non-vacuity witness for `isEVariable_eVariableOfNonneg`, `oracleEConformal_coverage`, and
`oracleEConformal_strict_coverage` on `Bool` under `Bernoulli(1 / 4)` with non-conformity score
`L () b = if b then 2 else 1 / 3` and level `αtilde = 1 / 2`. -/
theorem exists_nontrivial_oracleEConformal_witness :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (L : Unit → Bool → ℝ)
      (X : Bool → Unit) (Y : Bool → Bool) (αtilde : ℝ),
      0 < αtilde ∧ αtilde < 1 ∧
      0 ≤ᵐ[P] (fun ω ↦ L (X ω) (Y ω)) ∧
      Integrable (fun ω ↦ L (X ω) (Y ω)) P ∧
      0 < ∫ ω, L (X ω) (Y ω) ∂P ∧
      ProbabilityTheory.IsEVariable (eVariableOfNonneg (fun ω ↦ L (X ω) (Y ω)) P) P ∧
      1 - αtilde ≤
        P.real {ω | Y ω ∈ scorePredictionSet L ((∫ ω', L (X ω') (Y ω') ∂P) / αtilde) (X ω)} ∧
      1 - αtilde ≤
        P.real
          {ω | Y ω ∈ strictScorePredictionSet L ((∫ ω', L (X ω') (Y ω') ∂P) / αtilde) (X ω)} := by
  let L : Unit → Bool → ℝ := fun _ b ↦ if b then 2 else 1 / 3
  let X : Bool → Unit := fun _ ↦ ()
  let Y : Bool → Bool := id
  have hnn : 0 ≤ᵐ[bernoulliQuarterMeasure] fun ω ↦ L (X ω) (Y ω) :=
    Filter.Eventually.of_forall fun b ↦ by cases b <;> norm_num [L, X, Y]
  have hint : Integrable (fun ω ↦ L (X ω) (Y ω)) bernoulliQuarterMeasure :=
    Integrable.of_finite
  have hpos : 0 < ∫ ω, L (X ω) (Y ω) ∂bernoulliQuarterMeasure := by
    rw [integral_bernoulliQuarterMeasure]
    norm_num [L, X, Y]
  refine ⟨bernoulliQuarterMeasure, inferInstance, L, X, Y, 1 / 2, by norm_num, by norm_num,
    hnn, hint, hpos, isEVariable_eVariableOfNonneg hnn hint hpos,
    oracleEConformal_coverage hnn hint (by norm_num),
    oracleEConformal_strict_coverage hnn hint hpos (by norm_num)⟩

end Witnesses

end Statistics
