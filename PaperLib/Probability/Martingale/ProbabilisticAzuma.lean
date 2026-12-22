module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Martingale.Basic

import PaperLib.Probability.Martingale.MaximalAzuma
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Probability.Moments.Azuma

/-!
# Shamir–Spencer Probabilistic Azuma–Hoeffding Inequality

This module formalizes the Shamir–Spencer (1987) probabilistic Azuma–Hoeffding concentration
inequality for discrete-time real-valued martingales whose increments are almost surely bounded by
`b i` and exceed smaller thresholds `c i` with small probability `r`:

Given a martingale `X` with respect to `(ℱ, μ)` on a probability space `(Ω, mΩ, μ)`, horizon `n`,
nonnegative step bounds `b c : ℕ → ℝ`, and `0 ≤ r` satisfying `b i * √r ≤ c i`,
`|X (i + 1) - X i| ≤ b i` a.s., and `μ.real {ω | c i < |X (i + 1) ω - X i ω|} ≤ r` for all
`i < n`:

1. **Sharp `8`-constant form**
   (`MeasureTheory.Martingale.measureReal_abs_sub_gt_le_of_prob_bounded_increments`):
   for every `δ ∈ (0, 1)`,
   `μ.real {ω | √(8 * (∑ i ∈ Finset.range n, c i ^ 2) * log (2 / δ)) +
     (∑ i ∈ Finset.range n, b i) * √r < |X n ω - X 0 ω|} ≤ δ + 2 * n * √r`.
2. **Strict `<` `32`-constant form**
   (`MeasureTheory.Martingale.measureReal_abs_sub_gt_lt_of_prob_bounded_increments`):
   for every `δ ∈ (0, 1)`,
   `μ.real {ω | √(32 * (∑ i ∈ Finset.range n, c i ^ 2) * log (2 / δ)) +
     (∑ i ∈ Finset.range n, b i) * √r < |X n ω - X 0 ω|} < δ + 2 * n * √r`.
3. **Simultaneous time-horizon, running-maximum, and martingale-family union-bound corollaries**:
   - `MeasureTheory.Martingale.measureReal_exists_abs_sub_gt_le_of_prob_bounded_increments` and
     `_lt`: simultaneous union-bound over a finite set `s : Finset ℕ` of horizons `t ≤ n`.
   - `MeasureTheory.Martingale.measureReal_exists_le_abs_sub_gt_le_of_prob_bounded_increments`
     and `_lt`: running-maximum concentration `∃ t ≤ n` without logarithmic horizon penalty.
   - `MeasureTheory.measureReal_exists_family_abs_sub_gt_le_of_prob_bounded_increments` and `_lt`:
     simultaneous union-bound across a finite family of martingales.
4. **Non-vacuity and index-shift sharpness witnesses on `Bool`**:
   - `MeasureTheory.exists_nontrivial_probAzuma_witness`: `[Nontrivial]` probability space
     witnessing `Martingale.measureReal_abs_sub_gt_lt_of_prob_bounded_increments` with
     `0 < r < 1`, `c i < b i`, and strictly positive exceedance probability.
   - `MeasureTheory.exists_counterexample_oneBased_probAzuma`: explicit Rademacher witness
     (`n = 1`, `c 0 = 1`, `c 1 = 0`, `b 0 = 1`, `r = 0`, `δ = 1 / 2`) showing that replacing the
     `0`-based variance sum `∑ i ∈ Finset.range n, c i ^ 2` by the `1`-based sum
     `∑ i ∈ Finset.Icc 1 n, c i ^ 2` violates the inequality.

## Main declarations

* `MeasureTheory.Martingale.measureReal_abs_sub_gt_le_of_prob_bounded_increments`
* `MeasureTheory.Martingale.measureReal_abs_sub_gt_lt_of_prob_bounded_increments`
* `MeasureTheory.Martingale.measureReal_exists_abs_sub_gt_le_of_prob_bounded_increments`
* `MeasureTheory.Martingale.measureReal_exists_abs_sub_gt_lt_of_prob_bounded_increments`
* `MeasureTheory.Martingale.measureReal_exists_le_abs_sub_gt_le_of_prob_bounded_increments`
* `MeasureTheory.Martingale.measureReal_exists_le_abs_sub_gt_lt_of_prob_bounded_increments`
* `MeasureTheory.measureReal_exists_family_abs_sub_gt_le_of_prob_bounded_increments`
* `MeasureTheory.measureReal_exists_family_abs_sub_gt_lt_of_prob_bounded_increments`
* `MeasureTheory.exists_nontrivial_probAzuma_witness`
* `MeasureTheory.exists_counterexample_oneBased_probAzuma`

## References

* Sreejeet Maity, Aritra Mitra, *Corruption-Tolerant Asynchronous Q-Learning with Near-Optimal
  Rates*, arXiv:2509.08933 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace MeasureTheory

/-! ### 1. Clamped and truncated martingale increments -/

section TruncationHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private def exceedEvent (X : ℕ → Ω → ℝ) (c : ℕ → ℝ) (i : ℕ) : Set Ω :=
  {ω | c i < |X (i + 1) ω - X i ω|}

private lemma measurableSet_exceedEvent {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX : StronglyAdapted ℱ X) (c : ℕ → ℝ) (i : ℕ) :
    MeasurableSet[ℱ (i + 1)] (exceedEvent X c i) := by
  have hdiff : StronglyMeasurable[ℱ (i + 1)] (fun ω ↦ X (i + 1) ω - X i ω) :=
    (hX (i + 1)).sub ((hX i).mono (ℱ.mono (Nat.le_succ i)))
  exact measurableSet_lt measurable_const hdiff.norm.measurable

private def clampedDiff (X : ℕ → Ω → ℝ) (b : ℕ → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  max (-b i) (min (b i) (X (i + 1) ω - X i ω))

private lemma abs_clampedDiff_le_abs_bound (X : ℕ → Ω → ℝ) (b : ℕ → ℝ) (i : ℕ) (ω : Ω) :
    |clampedDiff X b i ω| ≤ |b i| := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · exact (neg_le_neg (le_abs_self (b i))).trans (le_max_left _ _)
  · exact max_le (neg_le_abs (b i)) ((min_le_left _ _).trans (le_abs_self (b i)))

private lemma abs_clampedDiff_le (X : ℕ → Ω → ℝ) (b : ℕ → ℝ) (i : ℕ)
    (hbi : 0 ≤ b i) (ω : Ω) :
    |clampedDiff X b i ω| ≤ b i := by
  simpa only [abs_of_nonneg hbi] using abs_clampedDiff_le_abs_bound X b i ω

private lemma abs_clampedDiff_le_abs (X : ℕ → Ω → ℝ) (b : ℕ → ℝ) (i : ℕ)
    (hbi : 0 ≤ b i) (ω : Ω) :
    |clampedDiff X b i ω| ≤ |X (i + 1) ω - X i ω| := by
  set d : ℝ := X (i + 1) ω - X i ω
  refine abs_le.mpr ⟨?_, ?_⟩
  · exact le_max_of_le_right (le_min (by linarith [abs_nonneg d]) (neg_abs_le d))
  · exact max_le (by linarith [abs_nonneg d]) ((min_le_right _ _).trans (le_abs_self d))

private lemma clampedDiff_eq_of_abs_le {X : ℕ → Ω → ℝ} {b : ℕ → ℝ} {i : ℕ} {ω : Ω}
    (hω : |X (i + 1) ω - X i ω| ≤ b i) :
    clampedDiff X b i ω = X (i + 1) ω - X i ω := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hω
  dsimp only [clampedDiff]
  rw [min_eq_right hhi, max_eq_right hlo]

private lemma clampedDiff_ae_eq (X : ℕ → Ω → ℝ) (b : ℕ → ℝ) (i : ℕ)
    (hdet : ∀ᵐ ω ∂μ, |X (i + 1) ω - X i ω| ≤ b i) :
    clampedDiff X b i =ᵐ[μ] fun ω ↦ X (i + 1) ω - X i ω :=
  hdet.mono fun _ hω ↦ clampedDiff_eq_of_abs_le hω

private lemma stronglyMeasurable_clampedDiff {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX : StronglyAdapted ℱ X) (b : ℕ → ℝ) (i : ℕ) :
    StronglyMeasurable[ℱ (i + 1)] (clampedDiff X b i) := by
  have hdiff : StronglyMeasurable[ℱ (i + 1)] (fun ω ↦ X (i + 1) ω - X i ω) :=
    (hX (i + 1)).sub ((hX i).mono (ℱ.mono (Nat.le_succ i)))
  have hcont : Continuous (fun x : ℝ ↦ max (-b i) (min (b i) x)) :=
    continuous_const.max (continuous_const.min continuous_id)
  exact hcont.comp_stronglyMeasurable hdiff

private lemma integrable_clampedDiff [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX : StronglyAdapted ℱ X) (b : ℕ → ℝ) (i : ℕ) :
    Integrable (clampedDiff X b i) μ :=
  Integrable.of_bound
    ((stronglyMeasurable_clampedDiff hX b i).mono (ℱ.le (i + 1))).aestronglyMeasurable
    |b i| (ae_of_all _ (abs_clampedDiff_le_abs_bound X b i))

private def truncDiff (X : ℕ → Ω → ℝ) (b c : ℕ → ℝ) (i : ℕ) : Ω → ℝ :=
  (exceedEvent X c i)ᶜ.indicator (clampedDiff X b i)

private lemma abs_truncDiff_le_abs_bound (X : ℕ → Ω → ℝ) (b c : ℕ → ℝ) (i : ℕ) (ω : Ω) :
    |truncDiff X b c i ω| ≤ |b i| := by
  dsimp only [truncDiff]
  by_cases h : ω ∈ exceedEvent X c i
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h), abs_zero]
    exact abs_nonneg (b i)
  · rw [Set.indicator_of_mem (Set.mem_compl h)]
    exact abs_clampedDiff_le_abs_bound X b i ω

private lemma abs_truncDiff_le (X : ℕ → Ω → ℝ) (b c : ℕ → ℝ) (i : ℕ)
    (hbi : 0 ≤ b i) (hci : 0 ≤ c i) (ω : Ω) :
    |truncDiff X b c i ω| ≤ c i := by
  dsimp only [truncDiff]
  by_cases h : ω ∈ exceedEvent X c i
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h), abs_zero]
    exact hci
  · rw [Set.indicator_of_mem (Set.mem_compl h)]
    simp only [exceedEvent, Set.mem_ofPred_eq, not_lt] at h
    exact (abs_clampedDiff_le_abs X b i hbi ω).trans h

private lemma stronglyMeasurable_truncDiff {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX : StronglyAdapted ℱ X) (b c : ℕ → ℝ) (i : ℕ) :
    StronglyMeasurable[ℱ (i + 1)] (truncDiff X b c i) :=
  (stronglyMeasurable_clampedDiff hX b i).indicator (measurableSet_exceedEvent hX c i).compl

private lemma integrable_truncDiff [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX : StronglyAdapted ℱ X) (b c : ℕ → ℝ) (i : ℕ) :
    Integrable (truncDiff X b c i) μ :=
  Integrable.of_bound
    ((stronglyMeasurable_truncDiff hX b c i).mono (ℱ.le (i + 1))).aestronglyMeasurable
    |b i| (ae_of_all _ (abs_truncDiff_le_abs_bound X b c i))

private def condExceedProb (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ) (c : ℕ → ℝ) (i : ℕ) : Ω → ℝ :=
  μ[(exceedEvent X c i).indicator (fun _ ↦ (1 : ℝ)) | ℱ i]

private lemma condExceedProb_nonneg (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ) (c : ℕ → ℝ) (i : ℕ) :
    0 ≤ᵐ[μ] condExceedProb μ ℱ X c i :=
  condExp_nonneg (ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)

private lemma integral_condExceedProb_le [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) (c : ℕ → ℝ) (i : ℕ) {r : ℝ}
    (hprob : μ.real (exceedEvent X c i) ≤ r) :
    ∫ ω, condExceedProb μ ℱ X c i ω ∂μ ≤ r := by
  have hE_meas : MeasurableSet[mΩ] (exceedEvent X c i) :=
    ℱ.le (i + 1) _ (measurableSet_exceedEvent hX c i)
  rw [condExceedProb, integral_condExp (ℱ.le i), integral_indicator_const (1 : ℝ) hE_meas,
    smul_eq_mul, mul_one]
  exact hprob

private def badCondEvent (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ) (c : ℕ → ℝ) (r : ℝ) (i : ℕ) : Set Ω :=
  if r = 0 then {ω | 0 < condExceedProb μ ℱ X c i ω}
  else {ω | Real.sqrt r ≤ condExceedProb μ ℱ X c i ω}

private lemma measurableSet_badCondEvent (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ) (c : ℕ → ℝ) (r : ℝ) (i : ℕ) :
    MeasurableSet[ℱ i] (badCondEvent μ ℱ X c r i) := by
  have hp : Measurable[ℱ i] (condExceedProb μ ℱ X c i) :=
    stronglyMeasurable_condExp.measurable
  dsimp only [badCondEvent]
  split_ifs
  · exact measurableSet_lt measurable_const hp
  · exact measurableSet_le measurable_const hp

private lemma condExceedProb_le_sqrt_of_notMem {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {c : ℕ → ℝ} {r : ℝ} {i : ℕ} {ω : Ω}
    (hω : ω ∉ badCondEvent μ ℱ X c r i) :
    condExceedProb μ ℱ X c i ω ≤ Real.sqrt r := by
  dsimp only [badCondEvent] at hω
  split_ifs at hω with hr0
  · simp only [hr0, Real.sqrt_zero, Set.mem_ofPred_eq, not_lt] at hω ⊢
    exact hω
  · simp only [Set.mem_ofPred_eq, not_le] at hω
    exact hω.le

private lemma measureReal_badCondEvent_le [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) (c : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (i : ℕ) (hprob : μ.real (exceedEvent X c i) ≤ r) :
    μ.real (badCondEvent μ ℱ X c r i) ≤ Real.sqrt r := by
  have hp_nn : 0 ≤ᵐ[μ] condExceedProb μ ℱ X c i := condExceedProb_nonneg μ ℱ X c i
  have hint_le : ∫ ω, condExceedProb μ ℱ X c i ω ∂μ ≤ r :=
    integral_condExceedProb_le hX c i hprob
  by_cases hr0 : r = 0
  · simp only [badCondEvent, hr0, ↓reduceIte, Real.sqrt_zero]
    have hint0 : ∫ ω, condExceedProb μ ℱ X c i ω ∂μ = 0 :=
      le_antisymm (by simpa [hr0] using hint_le) (integral_nonneg_of_ae hp_nn)
    have hp0 : condExceedProb μ ℱ X c i =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hp_nn integrable_condExp).mp hint0
    have hnull : μ {ω | 0 < condExceedProb μ ℱ X c i ω} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hp0)
      simp only [Set.mem_ofPred_eq, Pi.zero_apply] at hω ⊢
      exact hω.ne'
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  · simp only [badCondEvent, hr0, ↓reduceIte]
    have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
    have hmarkov : Real.sqrt r * μ.real {ω | Real.sqrt r ≤ condExceedProb μ ℱ X c i ω} ≤
        ∫ ω, condExceedProb μ ℱ X c i ω ∂μ :=
      mul_meas_ge_le_integral_of_nonneg hp_nn integrable_condExp (Real.sqrt r)
    have hmul : Real.sqrt r * μ.real {ω | Real.sqrt r ≤ condExceedProb μ ℱ X c i ω} ≤
        Real.sqrt r * Real.sqrt r := by
      calc
        Real.sqrt r * μ.real {ω | Real.sqrt r ≤ condExceedProb μ ℱ X c i ω}
            ≤ ∫ ω, condExceedProb μ ℱ X c i ω ∂μ := hmarkov
        _ ≤ r := hint_le
        _ = Real.sqrt r * Real.sqrt r := (Real.mul_self_sqrt hr).symm
    exact le_of_mul_le_mul_left hmul hsqrt_pos

private lemma martingale_condExp_sub_eq_zero [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ) (i : ℕ) :
    μ[fun ω ↦ X (i + 1) ω - X i ω | ℱ i] =ᵐ[μ] 0 := by
  have hsub := condExp_sub (hX.integrable (i + 1)) (hX.integrable i) (ℱ i)
  have hXi : μ[X i | ℱ i] = X i :=
    condExp_of_stronglyMeasurable (ℱ.le i) (hX.stronglyMeasurable i) (hX.integrable i)
  filter_upwards [hsub, hX.condExp_ae_eq (Nat.le_succ i)] with ω hs hmg
  change μ[X (i + 1) - X i | ℱ i] ω = 0
  rw [hs, Pi.sub_apply, hmg, hXi, sub_self]

private lemma abs_condExp_truncDiff_le [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ) (b c : ℕ → ℝ) (i : ℕ)
    (hbi : 0 ≤ b i) (hdet : ∀ᵐ ω ∂μ, |X (i + 1) ω - X i ω| ≤ b i) :
    ∀ᵐ ω ∂μ, |μ[truncDiff X b c i | ℱ i] ω| ≤ b i * condExceedProb μ ℱ X c i ω := by
  have hD_int : Integrable (clampedDiff X b i) μ :=
    integrable_clampedDiff hX.stronglyAdapted b i
  have hDt_int : Integrable (truncDiff X b c i) μ :=
    integrable_truncDiff hX.stronglyAdapted b c i
  have hE_meas : MeasurableSet[mΩ] (exceedEvent X c i) :=
    ℱ.le (i + 1) _ (measurableSet_exceedEvent hX.stronglyAdapted c i)
  have h1_int : Integrable ((exceedEvent X c i).indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hE_meas
  have hD_ce : μ[clampedDiff X b i | ℱ i] =ᵐ[μ] 0 := by
    calc
      μ[clampedDiff X b i | ℱ i]
          =ᵐ[μ] μ[fun ω ↦ X (i + 1) ω - X i ω | ℱ i] :=
            condExp_congr_ae (clampedDiff_ae_eq X b i hdet)
      _ =ᵐ[μ] 0 := martingale_condExp_sub_eq_zero hX i
  have hsub_ce : μ[clampedDiff X b i - truncDiff X b c i | ℱ i] =ᵐ[μ]
      -μ[truncDiff X b c i | ℱ i] := by
    filter_upwards [condExp_sub hD_int hDt_int (ℱ i), hD_ce] with ω h1 h2
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at h1 h2 ⊢
    linarith
  let rhs : Ω → ℝ := b i • (exceedEvent X c i).indicator (fun _ ↦ (1 : ℝ))
  have hrhs_int : Integrable rhs μ := h1_int.smul (b i)
  have hrhs_ce : μ[rhs | ℱ i] =ᵐ[μ] fun ω ↦ b i * condExceedProb μ ℱ X c i ω := by
    filter_upwards [condExp_smul (b i) ((exceedEvent X c i).indicator (fun _ ↦ (1 : ℝ)))
      (ℱ i)] with ω hω
    simpa [rhs, condExceedProb, smul_eq_mul] using hω
  have hpos_pt : clampedDiff X b i - truncDiff X b c i ≤ᵐ[μ] rhs := by
    refine ae_of_all _ fun ω ↦ ?_
    simp only [Pi.sub_apply, rhs, Pi.smul_apply, smul_eq_mul, truncDiff]
    by_cases h : ω ∈ exceedEvent X c i
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h), sub_zero,
        Set.indicator_of_mem h, mul_one]
      exact (le_abs_self _).trans (abs_clampedDiff_le X b i hbi ω)
    · rw [Set.indicator_of_mem (Set.mem_compl h), sub_self, Set.indicator_of_notMem h, mul_zero]
  have hneg_pt : -(clampedDiff X b i - truncDiff X b c i) ≤ᵐ[μ] rhs := by
    refine ae_of_all _ fun ω ↦ ?_
    simp only [Pi.neg_apply, Pi.sub_apply, rhs, Pi.smul_apply, smul_eq_mul, truncDiff]
    by_cases h : ω ∈ exceedEvent X c i
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h), sub_zero,
        Set.indicator_of_mem h, mul_one]
      exact (neg_le_abs _).trans (abs_clampedDiff_le X b i hbi ω)
    · rw [Set.indicator_of_mem (Set.mem_compl h), sub_self, neg_zero,
        Set.indicator_of_notMem h, mul_zero]
  have hmono1 := condExp_mono (m := ℱ i) (hD_int.sub hDt_int) hrhs_int hpos_pt
  have hmono2 := condExp_mono (m := ℱ i) (hD_int.sub hDt_int).neg hrhs_int hneg_pt
  have hneg_ce := condExp_neg (m := ℱ i) (μ := μ) (clampedDiff X b i - truncDiff X b c i)
  filter_upwards [hsub_ce, hrhs_ce, hmono1, hmono2, hneg_ce] with ω hs hr1 hm1 hm2 hn
  simp only [Pi.neg_apply] at hs hn hm2
  have hle1 : -μ[truncDiff X b c i | ℱ i] ω ≤ b i * condExceedProb μ ℱ X c i ω := by linarith
  have hle2 : μ[truncDiff X b c i | ℱ i] ω ≤ b i * condExceedProb μ ℱ X c i ω := by linarith
  exact abs_le.mpr ⟨by linarith, hle2⟩

end TruncationHelpers

/-! ### 2. Stopped truncated martingale and Azuma variance reduction -/

section StoppedTruncatedMartingale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private def goodPrefix (B : ℕ → Set Ω) (n i : ℕ) : Set Ω :=
  {ω | ∀ j ≤ i, j < n → ω ∉ B j}

private lemma measurableSet_goodPrefix {ℱ : Filtration ℕ mΩ} {B : ℕ → Set Ω}
    (hB : ∀ j, MeasurableSet[ℱ j] (B j)) (n i : ℕ) :
    MeasurableSet[ℱ i] (goodPrefix B n i) := by
  have heq : goodPrefix B n i =
      ⋂ j ∈ (Finset.range (i + 1)).filter (· < n), (B j)ᶜ := by
    ext ω
    simp only [goodPrefix, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_filter,
      Finset.mem_range, Nat.lt_succ_iff, Set.mem_compl_iff, and_imp]
  rw [heq]
  refine Finset.measurableSet_biInter _ fun j hj ↦ ?_
  have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  exact (ℱ.mono hji _ (hB j)).compl

private def stepY (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ) (b c : ℕ → ℝ) (r : ℝ) (n i : ℕ) : Ω → ℝ :=
  (goodPrefix (badCondEvent μ ℱ X c r) n i).indicator
    (fun ω ↦ truncDiff X b c i ω - μ[truncDiff X b c i | ℱ i] ω)

private lemma stronglyMeasurable_stepY {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX : StronglyAdapted ℱ X) (b c : ℕ → ℝ) (r : ℝ) (n i : ℕ) :
    StronglyMeasurable[ℱ (i + 1)] (stepY μ ℱ X b c r n i) := by
  have hA : MeasurableSet[ℱ (i + 1)] (goodPrefix (badCondEvent μ ℱ X c r) n i) :=
    ℱ.mono (Nat.le_succ i) _
      (measurableSet_goodPrefix (measurableSet_badCondEvent μ ℱ X c r) n i)
  have hce : StronglyMeasurable[ℱ (i + 1)] (μ[truncDiff X b c i | ℱ i]) :=
    stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ i))
  exact ((stronglyMeasurable_truncDiff hX b c i).sub hce).indicator hA

private lemma integrable_stepY [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX : StronglyAdapted ℱ X) (b c : ℕ → ℝ) (r : ℝ) (n i : ℕ) :
    Integrable (stepY μ ℱ X b c r n i) μ := by
  have hA : MeasurableSet[mΩ] (goodPrefix (badCondEvent μ ℱ X c r) n i) :=
    ℱ.le i _ (measurableSet_goodPrefix (measurableSet_badCondEvent μ ℱ X c r) n i)
  exact ((integrable_truncDiff hX b c i).sub integrable_condExp).indicator hA

private lemma condExp_stepY_eq_zero [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX : StronglyAdapted ℱ X) (b c : ℕ → ℝ) (r : ℝ) (n i : ℕ) :
    μ[stepY μ ℱ X b c r n i | ℱ i] =ᵐ[μ] 0 := by
  have hA : MeasurableSet[ℱ i] (goodPrefix (badCondEvent μ ℱ X c r) n i) :=
    measurableSet_goodPrefix (measurableSet_badCondEvent μ ℱ X c r) n i
  have hDt_int : Integrable (truncDiff X b c i) μ := integrable_truncDiff hX b c i
  have hce_int : Integrable (μ[truncDiff X b c i | ℱ i]) μ := integrable_condExp
  have hind : μ[stepY μ ℱ X b c r n i | ℱ i] =ᵐ[μ]
      (goodPrefix (badCondEvent μ ℱ X c r) n i).indicator
        (μ[fun ω ↦ truncDiff X b c i ω - μ[truncDiff X b c i | ℱ i] ω | ℱ i]) :=
    condExp_indicator (hDt_int.sub hce_int) hA
  have hsub : μ[fun ω ↦ truncDiff X b c i ω - μ[truncDiff X b c i | ℱ i] ω | ℱ i] =ᵐ[μ] 0 := by
    have hce_sub := condExp_sub hDt_int hce_int (ℱ i)
    have hce_idem : μ[μ[truncDiff X b c i | ℱ i] | ℱ i] = μ[truncDiff X b c i | ℱ i] :=
      condExp_of_stronglyMeasurable (ℱ.le i) stronglyMeasurable_condExp hce_int
    filter_upwards [hce_sub] with ω hω
    change μ[truncDiff X b c i - μ[truncDiff X b c i | ℱ i] | ℱ i] ω = 0
    rw [hω, Pi.sub_apply, hce_idem, sub_self]
  filter_upwards [hind, hsub] with ω h1 h2
  simp only [Pi.zero_apply] at h2 ⊢
  rw [h1]
  by_cases hω : ω ∈ goodPrefix (badCondEvent μ ℱ X c r) n i
  · simp [hω, h2]
  · simp [hω]

private def stoppedTruncMartingale (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ) (b c : ℕ → ℝ) (r : ℝ) (n : ℕ) : ℕ → Ω → ℝ
  | 0 => X 0
  | i + 1 => fun ω ↦ stoppedTruncMartingale μ ℱ X b c r n i ω + stepY μ ℱ X b c r n i ω

private lemma stoppedTruncMartingale_zero (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ) (b c : ℕ → ℝ) (r : ℝ) (n : ℕ) (ω : Ω) :
    stoppedTruncMartingale μ ℱ X b c r n 0 ω = X 0 ω :=
  rfl

private lemma stoppedTruncMartingale_sub_succ (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ) (b c : ℕ → ℝ) (r : ℝ) (n i : ℕ) (ω : Ω) :
    stoppedTruncMartingale μ ℱ X b c r n (i + 1) ω -
        stoppedTruncMartingale μ ℱ X b c r n i ω =
      stepY μ ℱ X b c r n i ω :=
  add_sub_cancel_left _ _

private lemma stoppedTruncMartingale_sub_zero (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ) (b c : ℕ → ℝ) (r : ℝ) (n k : ℕ) (ω : Ω) :
    stoppedTruncMartingale μ ℱ X b c r n k ω -
        stoppedTruncMartingale μ ℱ X b c r n 0 ω =
      ∑ i ∈ Finset.range k, stepY μ ℱ X b c r n i ω := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hstep := stoppedTruncMartingale_sub_succ μ ℱ X b c r n k ω
    linarith

private lemma stoppedTruncMartingale_sub_orig (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ) (b c : ℕ → ℝ) (r : ℝ) (n k : ℕ) (ω : Ω) :
    stoppedTruncMartingale μ ℱ X b c r n k ω - X k ω =
      ∑ i ∈ Finset.range k, (stepY μ ℱ X b c r n i ω - (X (i + 1) ω - X i ω)) := by
  induction k with
  | zero => simp [stoppedTruncMartingale_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hstep := stoppedTruncMartingale_sub_succ μ ℱ X b c r n k ω
    linarith

private lemma martingale_stoppedTruncMartingale [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ) (b c : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    Martingale (stoppedTruncMartingale μ ℱ X b c r n) ℱ μ := by
  let Y := stoppedTruncMartingale μ ℱ X b c r n
  have hadp : StronglyAdapted ℱ Y := fun k ↦ by
    induction k with
    | zero => exact hX.stronglyAdapted 0
    | succ k ih =>
      exact (ih.mono (ℱ.mono (Nat.le_succ k))).add
        (stronglyMeasurable_stepY hX.stronglyAdapted b c r n k)
  have hint : ∀ k, Integrable (Y k) μ := fun k ↦ by
    induction k with
    | zero => exact hX.integrable 0
    | succ k ih => exact ih.add (integrable_stepY hX.stronglyAdapted b c r n k)
  have hsub : Submartingale Y ℱ μ := by
    refine submartingale_of_condExp_sub_nonneg_nat hadp hint fun k ↦ ?_
    have heq : Y (k + 1) - Y k = stepY μ ℱ X b c r n k := by
      ext ω; exact stoppedTruncMartingale_sub_succ μ ℱ X b c r n k ω
    rw [heq]
    filter_upwards [condExp_stepY_eq_zero hX.stronglyAdapted b c r n k] with ω hω
    simp only [Pi.zero_apply] at hω ⊢
    exact hω.ge
  have hsup : Supermartingale Y ℱ μ := by
    refine supermartingale_of_condExp_sub_nonneg_nat hadp hint fun k ↦ ?_
    have heq : Y k - Y (k + 1) = -stepY μ ℱ X b c r n k := by
      ext ω
      simp only [Pi.sub_apply, Pi.neg_apply]
      linarith [stoppedTruncMartingale_sub_succ μ ℱ X b c r n k ω]
    rw [heq]
    filter_upwards [condExp_neg (stepY μ ℱ X b c r n k) (ℱ k),
      condExp_stepY_eq_zero hX.stronglyAdapted b c r n k] with ω h1 h2
    simp only [Pi.neg_apply, Pi.zero_apply] at h1 h2 ⊢
    linarith
  exact martingale_iff.mpr ⟨hsup, hsub⟩

private lemma abs_stepY_le [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ) (n : ℕ) (b c : ℕ → ℝ) (r : ℝ)
    (hb : ∀ i < n, 0 ≤ b i) (hbc : ∀ i < n, b i * Real.sqrt r ≤ c i)
    (hdet : ∀ i < n, ∀ᵐ ω ∂μ, |X (i + 1) ω - X i ω| ≤ b i) :
    ∀ i < n, ∀ᵐ ω ∂μ, |stepY μ ℱ X b c r n i ω| ≤ 2 * c i := by
  intro i hi
  have hci : 0 ≤ c i := (mul_nonneg (hb i hi) (Real.sqrt_nonneg r)).trans (hbc i hi)
  filter_upwards [abs_condExp_truncDiff_le hX b c i (hb i hi) (hdet i hi)] with ω hce
  dsimp only [stepY]
  by_cases hω : ω ∈ goodPrefix (badCondEvent μ ℱ X c r) n i
  · rw [Set.indicator_of_mem hω]
    have hnotB : ω ∉ badCondEvent μ ℱ X c r i := hω i le_rfl hi
    have hp_le : condExceedProb μ ℱ X c i ω ≤ Real.sqrt r :=
      condExceedProb_le_sqrt_of_notMem hnotB
    have hce_le : |μ[truncDiff X b c i | ℱ i] ω| ≤ c i :=
      hce.trans ((mul_le_mul_of_nonneg_left hp_le (hb i hi)).trans (hbc i hi))
    have hdt_le : |truncDiff X b c i ω| ≤ c i :=
      abs_truncDiff_le X b c i (hb i hi) hci ω
    calc
      |truncDiff X b c i ω - μ[truncDiff X b c i | ℱ i] ω|
          ≤ |truncDiff X b c i ω| + |μ[truncDiff X b c i | ℱ i] ω| := abs_sub _ _
      _ ≤ c i + c i := add_le_add hdt_le hce_le
      _ = 2 * c i := by ring
  · rw [Set.indicator_of_notMem hω, abs_zero]
    positivity

private lemma measureReal_stoppedTruncMartingale_tail [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ)
    (n : ℕ) (b c : ℕ → ℝ) (r : ℝ)
    (hb : ∀ i < n, 0 ≤ b i) (hbc : ∀ i < n, b i * Real.sqrt r ≤ c i)
    (hdet : ∀ i < n, ∀ᵐ ω ∂μ, |X (i + 1) ω - X i ω| ≤ b i)
    {t : ℕ} (htn : t ≤ n) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    μ.real {ω |
      Real.sqrt (8 * (∑ i ∈ Finset.range t, c i ^ 2) * Real.log (2 / η)) <
        |stoppedTruncMartingale μ ℱ X b c r n t ω -
          stoppedTruncMartingale μ ℱ X b c r n 0 ω|} ≤ η := by
  let Y := stoppedTruncMartingale μ ℱ X b c r n
  have hstep_bdd := abs_stepY_le hX n b c r hb hbc hdet
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range t, c i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg (c i)
  rcases hsum_nn.eq_or_lt with hsum0 | hsum_pos
  · have hc0 : ∀ i < t, c i = 0 := fun i hi ↦ by
      have hsq : c i ^ 2 ≤ ∑ j ∈ Finset.range t, c j ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (c j)) (Finset.mem_range.mpr hi)
      exact sq_eq_zero_iff.mp (le_antisymm (hsq.trans hsum0.symm.le) (sq_nonneg _))
    have hall_step : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.range t, stepY μ ℱ X b c r n i ω = 0 := by
      refine (ae_ball_iff (Finset.countable_toSet _)).mpr fun i hi ↦ ?_
      have hit : i < t := Finset.mem_range.mp hi
      filter_upwards [hstep_bdd i (hit.trans_le htn)] with ω hω
      rw [hc0 i hit, mul_zero] at hω
      exact abs_eq_zero.mp (le_antisymm hω (abs_nonneg _))
    have hnull : μ {ω | (0 : ℝ) < |Y t ω - Y 0 ω|} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hall_step)
      simp only [Set.mem_ofPred_eq] at hω
      rw [stoppedTruncMartingale_sub_zero] at hω
      intro hzero
      rw [Finset.sum_eq_zero hzero, abs_zero] at hω
      exact lt_irrefl 0 hω
    have hreal0 : μ.real {ω | (0 : ℝ) < |Y t ω - Y 0 ω|} = 0 := by
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
    have hzero_set :
        {ω | Real.sqrt (8 * (∑ i ∈ Finset.range t, c i ^ 2) * Real.log (2 / η)) <
            |Y t ω - Y 0 ω|} =
          {ω | (0 : ℝ) < |Y t ω - Y 0 ω|} := by
      simp [← hsum0]
    rw [hzero_set, hreal0]
    exact hη0.le
  · have hlog_pos : 0 < Real.log (2 / η) :=
      Real.log_pos ((one_lt_div hη0).mpr (by linarith))
    let 𝒢 : Filtration ℕ mΩ :=
      { seq := fun i ↦ ℱ (i + 1)
        mono' := fun i j hij ↦ ℱ.mono (Nat.add_le_add_right hij 1)
        le' := fun i ↦ ℱ.le (i + 1) }
    let b_nn : ℕ → ℝ≥0 := fun i ↦
      if hi : i < n then ⟨2 * c i, mul_nonneg two_pos.le
        ((mul_nonneg (hb i hi) (Real.sqrt_nonneg r)).trans (hbc i hi))⟩
      else 0
    have hadp_d : StronglyAdapted 𝒢 (stepY μ ℱ X b c r n) :=
      fun i ↦ stronglyMeasurable_stepY hX.stronglyAdapted b c r n i
    have hbdd_d : ∀ i < t, ∀ᵐ ω ∂μ, |stepY μ ℱ X b c r n i ω| ≤ (b_nn i : ℝ) := by
      intro i hi
      have hin : i < n := hi.trans_le htn
      simp only [b_nn, hin, ↓reduceDIte]
      exact hstep_bdd i hin
    have hmean0_d : ∫ ω, stepY μ ℱ X b c r n 0 ω ∂μ = 0 := by
      rw [← integral_condExp (ℱ.le 0),
        integral_congr_ae (condExp_stepY_eq_zero hX.stronglyAdapted b c r n 0)]
      simp
    have hmean_d : ∀ i < t - 1, μ[stepY μ ℱ X b c r n (i + 1) | 𝒢 i] =ᵐ[μ] 0 :=
      fun i _ ↦ condExp_stepY_eq_zero hX.stronglyAdapted b c r n (i + 1)
    have hb_sum : 2 * ∑ i ∈ Finset.range t, (b_nn i : ℝ) ^ 2 =
        8 * ∑ i ∈ Finset.range t, c i ^ 2 := by
      have hterm : ∀ i ∈ Finset.range t, (b_nn i : ℝ) ^ 2 = 4 * c i ^ 2 := by
        intro i hi
        have hin : i < n := (Finset.mem_range.mp hi).trans_le htn
        simp only [b_nn, hin, ↓reduceDIte]
        change (2 * c i) ^ 2 = 4 * c i ^ 2
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      ring
    let ε : ℝ := Real.sqrt (8 * (∑ i ∈ Finset.range t, c i ^ 2) * Real.log (2 / η))
    have haz :=
      TauCeti.Probability.measureReal_abs_sum_range_ge_le_of_bounded_martingale_differences
        hadp_d t hbdd_d hmean0_d hmean_d (ε := ε) (Real.sqrt_nonneg _)
    rw [hb_sum] at haz
    have hmono : μ.real {ω | ε < |Y t ω - Y 0 ω|} ≤
        μ.real {ω | ε ≤ |∑ i ∈ Finset.range t, stepY μ ℱ X b c r n i ω|} := by
      refine measureReal_mono fun ω hω ↦ ?_
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [← stoppedTruncMartingale_sub_zero μ ℱ X b c r n t ω]
      exact hω.le
    refine (hmono.trans haz).trans_eq ?_
    have hS_ne : 8 * ∑ i ∈ Finset.range t, c i ^ 2 ≠ 0 := by positivity
    have hε_sq : ε ^ 2 = 8 * (∑ i ∈ Finset.range t, c i ^ 2) * Real.log (2 / η) :=
      Real.sq_sqrt (by positivity)
    have hexp : -ε ^ 2 / (8 * ∑ i ∈ Finset.range t, c i ^ 2) = -Real.log (2 / η) := by
      rw [hε_sq]
      field_simp [hS_ne]
    rw [hexp, Real.exp_neg, Real.exp_log (div_pos two_pos hη0)]
    field_simp [hη0.ne']

end StoppedTruncatedMartingale

/-! ### 3. Good event, approximation bound, and main Shamir–Spencer theorems -/

section MainTheorems

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private def badStepUnion (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ) (c : ℕ → ℝ) (r : ℝ) (n : ℕ) : Set Ω :=
  (⋃ i ∈ Finset.range n, exceedEvent X c i) ∪
    (⋃ i ∈ Finset.range n, badCondEvent μ ℱ X c r i)

private def nullStepUnion (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ) (b c : ℕ → ℝ) (n : ℕ) : Set Ω :=
  (⋃ i ∈ Finset.range n, {ω | ¬ (|X (i + 1) ω - X i ω| ≤ b i)}) ∪
    (⋃ i ∈ Finset.range n,
      {ω | ¬ (|μ[truncDiff X b c i | ℱ i] ω| ≤ b i * condExceedProb μ ℱ X c i ω)})

private lemma measureReal_badStepUnion_le [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) (c : ℕ → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (n : ℕ)
    (hprob : ∀ i < n, μ.real (exceedEvent X c i) ≤ r) :
    μ.real (badStepUnion μ ℱ X c r n) ≤ 2 * (n : ℝ) * Real.sqrt r := by
  have hr_sqrt : r ≤ Real.sqrt r := Real.le_sqrt_of_sq_le (by nlinarith)
  have h1 : μ.real (⋃ i ∈ Finset.range n, exceedEvent X c i) ≤ (n : ℝ) * Real.sqrt r := by
    refine (measureReal_biUnion_finset_le (Finset.range n) (exceedEvent X c)).trans ?_
    calc
      ∑ i ∈ Finset.range n, μ.real (exceedEvent X c i)
          ≤ ∑ _i ∈ Finset.range n, Real.sqrt r :=
            Finset.sum_le_sum fun i hi ↦ (hprob i (Finset.mem_range.mp hi)).trans hr_sqrt
      _ = (n : ℝ) * Real.sqrt r := by simp
  have h2 : μ.real (⋃ i ∈ Finset.range n, badCondEvent μ ℱ X c r i) ≤
      (n : ℝ) * Real.sqrt r := by
    refine (measureReal_biUnion_finset_le (Finset.range n)
      (badCondEvent μ ℱ X c r)).trans ?_
    calc
      ∑ i ∈ Finset.range n, μ.real (badCondEvent μ ℱ X c r i)
          ≤ ∑ _i ∈ Finset.range n, Real.sqrt r :=
            Finset.sum_le_sum fun i hi ↦
              measureReal_badCondEvent_le hX c hr i (hprob i (Finset.mem_range.mp hi))
      _ = (n : ℝ) * Real.sqrt r := by simp
  refine (measureReal_union_le _ _).trans ?_
  linarith

private lemma measureReal_nullStepUnion_eq_zero [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ) (b c : ℕ → ℝ) (n : ℕ)
    (hb : ∀ i < n, 0 ≤ b i)
    (hdet : ∀ i < n, ∀ᵐ ω ∂μ, |X (i + 1) ω - X i ω| ≤ b i) :
    μ.real (nullStepUnion μ ℱ X b c n) = 0 := by
  have hn1 : μ (⋃ i ∈ Finset.range n, {ω | ¬ (|X (i + 1) ω - X i ω| ≤ b i)}) = 0 := by
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun i hi ↦ ?_
    exact ae_iff.mp (hdet i (Finset.mem_range.mp hi))
  have hn2 : μ (⋃ i ∈ Finset.range n,
      {ω | ¬ (|μ[truncDiff X b c i | ℱ i] ω| ≤ b i * condExceedProb μ ℱ X c i ω)}) = 0 := by
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun i hi ↦ ?_
    have hin : i < n := Finset.mem_range.mp hi
    exact ae_iff.mp (abs_condExp_truncDiff_le hX b c i (hb i hin) (hdet i hin))
  rw [measureReal_def, nullStepUnion, measure_union_null hn1 hn2, ENNReal.toReal_zero]

private lemma measureReal_union_bad_null_le [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ) (b c : ℕ → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (n : ℕ)
    (hb : ∀ i < n, 0 ≤ b i)
    (hdet : ∀ i < n, ∀ᵐ ω ∂μ, |X (i + 1) ω - X i ω| ≤ b i)
    (hprob : ∀ i < n, μ.real (exceedEvent X c i) ≤ r) (E : Set Ω) :
    μ.real (E ∪ badStepUnion μ ℱ X c r n ∪ nullStepUnion μ ℱ X b c n) ≤
      μ.real E + 2 * (n : ℝ) * Real.sqrt r := by
  have hbad := measureReal_badStepUnion_le hX.stronglyAdapted c hr hr1 n hprob
  have hnull := measureReal_nullStepUnion_eq_zero hX b c n hb hdet
  have hu1 : μ.real (E ∪ badStepUnion μ ℱ X c r n ∪ nullStepUnion μ ℱ X b c n) ≤
      μ.real (E ∪ badStepUnion μ ℱ X c r n) + μ.real (nullStepUnion μ ℱ X b c n) :=
    measureReal_union_le _ _
  have hu2 : μ.real (E ∪ badStepUnion μ ℱ X c r n) ≤
      μ.real E + μ.real (badStepUnion μ ℱ X c r n) :=
    measureReal_union_le _ _
  linarith

private lemma abs_stoppedTruncMartingale_sub_orig_le {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {b c : ℕ → ℝ} {r : ℝ} {n t : ℕ} (htn : t ≤ n)
    (hb : ∀ i < n, 0 ≤ b i) {ω : Ω}
    (hbad : ω ∉ badStepUnion μ ℱ X c r n) (hnull : ω ∉ nullStepUnion μ ℱ X b c n) :
    |stoppedTruncMartingale μ ℱ X b c r n t ω - X t ω| ≤
      (∑ i ∈ Finset.range t, b i) * Real.sqrt r := by
  simp only [badStepUnion, nullStepUnion, Set.mem_union, Set.mem_iUnion, Finset.mem_range,
    Set.mem_ofPred_eq, not_or, not_exists, not_not] at hbad hnull
  rw [stoppedTruncMartingale_sub_orig]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hit : i < t := Finset.mem_range.mp hi
  have hin : i < n := hit.trans_le htn
  have hgood : ω ∈ goodPrefix (badCondEvent μ ℱ X c r) n i :=
    fun j _ hjn ↦ hbad.2 j hjn
  have hnotE : ω ∉ exceedEvent X c i := hbad.1 i hin
  have hdet_i : |X (i + 1) ω - X i ω| ≤ b i := hnull.1 i hin
  have hce_i : |μ[truncDiff X b c i | ℱ i] ω| ≤ b i * condExceedProb μ ℱ X c i ω :=
    hnull.2 i hin
  have hp_le : condExceedProb μ ℱ X c i ω ≤ Real.sqrt r :=
    condExceedProb_le_sqrt_of_notMem (hbad.2 i hin)
  have hstep_eq : stepY μ ℱ X b c r n i ω =
      (X (i + 1) ω - X i ω) - μ[truncDiff X b c i | ℱ i] ω := by
    dsimp only [stepY, truncDiff]
    rw [Set.indicator_of_mem hgood, Set.indicator_of_mem (Set.mem_compl hnotE),
      clampedDiff_eq_of_abs_le hdet_i]
  rw [hstep_eq, show (X (i + 1) ω - X i ω) - μ[truncDiff X b c i | ℱ i] ω -
    (X (i + 1) ω - X i ω) = -μ[truncDiff X b c i | ℱ i] ω by ring, abs_neg]
  exact hce_i.trans (mul_le_mul_of_nonneg_left hp_le (hb i hin))

private lemma event_subset_stopped_union {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {b c : ℕ → ℝ} {r : ℝ} {n t : ℕ} (htn : t ≤ n)
    (hb : ∀ i < n, 0 ≤ b i) (ε : ℝ) :
    {ω | ε + (∑ i ∈ Finset.range t, b i) * Real.sqrt r < |X t ω - X 0 ω|} ⊆
      {ω | ε < |stoppedTruncMartingale μ ℱ X b c r n t ω -
          stoppedTruncMartingale μ ℱ X b c r n 0 ω|} ∪
        badStepUnion μ ℱ X c r n ∪ nullStepUnion μ ℱ X b c n := by
  intro ω hω
  by_cases hnull : ω ∈ nullStepUnion μ ℱ X b c n
  · exact Or.inr hnull
  · by_cases hbad : ω ∈ badStepUnion μ ℱ X c r n
    · exact Or.inl (Or.inr hbad)
    · left; left
      simp only [Set.mem_ofPred_eq, stoppedTruncMartingale_zero] at hω ⊢
      have herr := abs_stoppedTruncMartingale_sub_orig_le htn hb hbad hnull
      have htri : |X t ω - X 0 ω| ≤
          |stoppedTruncMartingale μ ℱ X b c r n t ω - X 0 ω| +
            |stoppedTruncMartingale μ ℱ X b c r n t ω - X t ω| := by
        calc
          |X t ω - X 0 ω|
              = |(stoppedTruncMartingale μ ℱ X b c r n t ω - X 0 ω) -
                  (stoppedTruncMartingale μ ℱ X b c r n t ω - X t ω)| := by ring_nf
          _ ≤ _ := abs_sub _ _
      linarith

/-- **Shamir–Spencer probabilistic Azuma–Hoeffding inequality (`8`-constant form)**:
if `X` is a martingale with respect to `(ℱ, μ)` on a probability space, `0 ≤ r`, `0 ≤ b i`,
`b i * √r ≤ c i`, `|X (i + 1) - X i| ≤ b i` a.s., and
`μ.real {ω | c i < |X (i + 1) ω - X i ω|} ≤ r` for all `i < n`, then for every `δ ∈ (0, 1)`,
`μ.real {ω | √(8 * (∑ i ∈ Finset.range n, c i ^ 2) * log (2 / δ)) +
  (∑ i ∈ Finset.range n, b i) * √r < |X n ω - X 0 ω|} ≤ δ + 2 * (n : ℝ) * √r`. -/
theorem Martingale.measureReal_abs_sub_gt_le_of_prob_bounded_increments
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ)
    (n : ℕ) (b c : ℕ → ℝ) (r δ : ℝ)
    (hr : 0 ≤ r) (hb : ∀ i < n, 0 ≤ b i) (hbc : ∀ i < n, b i * Real.sqrt r ≤ c i)
    (hdet : ∀ i < n, ∀ᵐ ω ∂μ, |X (i + 1) ω - X i ω| ≤ b i)
    (hprob : ∀ i < n, μ.real {ω | c i < |X (i + 1) ω - X i ω|} ≤ r)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    μ.real {ω | Real.sqrt (8 * (∑ i ∈ Finset.range n, c i ^ 2) * Real.log (2 / δ)) +
        (∑ i ∈ Finset.range n, b i) * Real.sqrt r < |X n ω - X 0 ω|} ≤
      δ + 2 * (n : ℝ) * Real.sqrt r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hempty :
        {ω | Real.sqrt (8 * (∑ i ∈ Finset.range 0, c i ^ 2) * Real.log (2 / δ)) +
            (∑ i ∈ Finset.range 0, b i) * Real.sqrt r < |X 0 ω - X 0 ω|} = ∅ := by
      ext ω
      simp
    rw [hempty, measureReal_empty]
    positivity
  · rcases le_or_gt 1 r with hr1 | hr1
    · have hsqrt1 : (1 : ℝ) ≤ Real.sqrt r := by simpa using Real.sqrt_le_sqrt hr1
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
      have hrhs : 1 ≤ 2 * (n : ℝ) * Real.sqrt r := by nlinarith
      exact measureReal_le_one.trans (by linarith)
    · let ε : ℝ := Real.sqrt (8 * (∑ i ∈ Finset.range n, c i ^ 2) * Real.log (2 / δ))
      have hsub := event_subset_stopped_union (μ := μ) (ℱ := ℱ) (X := X) (b := b)
        (c := c) (r := r) le_rfl hb ε
      have hY := measureReal_stoppedTruncMartingale_tail hX n b c r hb hbc hdet
        le_rfl hδ0 hδ1
      have hu := measureReal_union_bad_null_le hX b c hr hr1 n hb hdet hprob
        {ω | ε < |stoppedTruncMartingale μ ℱ X b c r n n ω -
          stoppedTruncMartingale μ ℱ X b c r n 0 ω|}
      exact (measureReal_mono hsub).trans (hu.trans (by linarith))

/-- **Shamir–Spencer probabilistic Azuma–Hoeffding inequality (strict `<` `32`-constant form)**:
under the hypotheses of `Martingale.measureReal_abs_sub_gt_le_of_prob_bounded_increments`,
replacing `8` by `32` inside the square root yields a strict `<` tail bound
`< δ + 2 * (n : ℝ) * √r`. -/
theorem Martingale.measureReal_abs_sub_gt_lt_of_prob_bounded_increments
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ)
    (n : ℕ) (b c : ℕ → ℝ) (r δ : ℝ)
    (hr : 0 ≤ r) (hb : ∀ i < n, 0 ≤ b i) (hbc : ∀ i < n, b i * Real.sqrt r ≤ c i)
    (hdet : ∀ i < n, ∀ᵐ ω ∂μ, |X (i + 1) ω - X i ω| ≤ b i)
    (hprob : ∀ i < n, μ.real {ω | c i < |X (i + 1) ω - X i ω|} ≤ r)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    μ.real {ω | Real.sqrt (32 * (∑ i ∈ Finset.range n, c i ^ 2) * Real.log (2 / δ)) +
        (∑ i ∈ Finset.range n, b i) * Real.sqrt r < |X n ω - X 0 ω|} <
      δ + 2 * (n : ℝ) * Real.sqrt r := by
  let δ' : ℝ := δ ^ 4 / 8
  have hδ'0 : 0 < δ' := by positivity
  have hδ'_lt : δ' < δ := by
    have hpow : δ ^ 4 ≤ δ := pow_le_of_le_one hδ0.le hδ1.le (by norm_num)
    dsimp only [δ']
    linarith
  have hlog_eq : Real.log (2 / δ') = 4 * Real.log (2 / δ) := by
    have hdiv_eq : (2 : ℝ) / δ' = (2 / δ) ^ 4 := by
      dsimp only [δ']
      field_simp [hδ0.ne']
      ring
    rw [hdiv_eq, Real.log_pow]
    norm_num
  have hmain := hX.measureReal_abs_sub_gt_le_of_prob_bounded_increments
    n b c r δ' hr hb hbc hdet hprob hδ'0 (hδ'_lt.trans hδ1)
  have hmul_eq : 8 * (∑ i ∈ Finset.range n, c i ^ 2) * Real.log (2 / δ') =
      32 * (∑ i ∈ Finset.range n, c i ^ 2) * Real.log (2 / δ) := by
    rw [hlog_eq]
    ring
  rw [hmul_eq] at hmain
  linarith

end MainTheorems

/-! ### 4. Simultaneous horizon, maximal running deviation, and family corollaries -/

section Corollaries

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Simultaneous union-bound time-horizon Shamir–Spencer inequality (`8`-constant form)**:
for any finite set of horizons `s : Finset ℕ` bounded by `n`,
`μ.real {ω | ∃ t ∈ s, √(8 * (∑ i ∈ Finset.range t, c i ^ 2) * log (2 * s.card / δ)) +
  (∑ i ∈ Finset.range t, b i) * √r < |X t ω - X 0 ω|} ≤ δ + 2 * (n : ℝ) * √r`. -/
theorem Martingale.measureReal_exists_abs_sub_gt_le_of_prob_bounded_increments
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ)
    (s : Finset ℕ) (n : ℕ) (hs : ∀ t ∈ s, t ≤ n)
    (b c : ℕ → ℝ) (r δ : ℝ)
    (hr : 0 ≤ r) (hb : ∀ i < n, 0 ≤ b i) (hbc : ∀ i < n, b i * Real.sqrt r ≤ c i)
    (hdet : ∀ i < n, ∀ᵐ ω ∂μ, |X (i + 1) ω - X i ω| ≤ b i)
    (hprob : ∀ i < n, μ.real {ω | c i < |X (i + 1) ω - X i ω|} ≤ r)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    μ.real {ω | ∃ t ∈ s,
        Real.sqrt (8 * (∑ i ∈ Finset.range t, c i ^ 2) *
          Real.log (2 * (s.card : ℝ) / δ)) +
        (∑ i ∈ Finset.range t, b i) * Real.sqrt r < |X t ω - X 0 ω|} ≤
      δ + 2 * (n : ℝ) * Real.sqrt r := by
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · simp only [Finset.notMem_empty, false_and, exists_false, Set.ofPred_false, measureReal_empty]
    positivity
  · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hempty :
          {ω | ∃ t ∈ s,
            Real.sqrt (8 * (∑ i ∈ Finset.range t, c i ^ 2) *
              Real.log (2 * (s.card : ℝ) / δ)) +
            (∑ i ∈ Finset.range t, b i) * Real.sqrt r < |X t ω - X 0 ω|} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro t ht
        obtain rfl : t = 0 := Nat.le_zero.mp (hs t ht)
        simp
      rw [hempty, measureReal_empty]
      positivity
    · rcases le_or_gt 1 r with hr1 | hr1
      · have hsqrt1 : (1 : ℝ) ≤ Real.sqrt r := by simpa using Real.sqrt_le_sqrt hr1
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
        have hrhs : 1 ≤ 2 * (n : ℝ) * Real.sqrt r := by nlinarith
        exact measureReal_le_one.trans (by linarith)
      · have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
        have hcard_ge1 : (1 : ℝ) ≤ (s.card : ℝ) := Nat.one_le_cast.mpr hs_ne.card_pos
        let η : ℝ := δ / (s.card : ℝ)
        have hη0 : 0 < η := div_pos hδ0 hcard_pos
        have hη1 : η < 1 := (div_lt_one hcard_pos).mpr (hδ1.trans_le hcard_ge1)
        have hdiv_eq : 2 / η = 2 * (s.card : ℝ) / δ := by
          dsimp only [η]
          field_simp [hδ0.ne', hcard_pos.ne']
        let ε : ℕ → ℝ := fun t ↦
          Real.sqrt (8 * (∑ i ∈ Finset.range t, c i ^ 2) * Real.log (2 * (s.card : ℝ) / δ))
        have hsub :
            {ω | ∃ t ∈ s, ε t + (∑ i ∈ Finset.range t, b i) * Real.sqrt r < |X t ω - X 0 ω|} ⊆
              (⋃ t ∈ s, {ω | ε t < |stoppedTruncMartingale μ ℱ X b c r n t ω -
                  stoppedTruncMartingale μ ℱ X b c r n 0 ω|}) ∪
                badStepUnion μ ℱ X c r n ∪ nullStepUnion μ ℱ X b c n := by
          rintro ω ⟨t, ht, hω⟩
          rcases event_subset_stopped_union (μ := μ) (ℱ := ℱ) (X := X) (b := b)
            (c := c) (r := r) (hs t ht) hb (ε t) hω with (hY | hbad) | hnull
          · exact Or.inl (Or.inl (Set.mem_biUnion ht hY))
          · exact Or.inl (Or.inr hbad)
          · exact Or.inr hnull
        have hunion_Y :
            μ.real (⋃ t ∈ s, {ω | ε t < |stoppedTruncMartingale μ ℱ X b c r n t ω -
                stoppedTruncMartingale μ ℱ X b c r n 0 ω|}) ≤ δ := by
          refine (measureReal_biUnion_finset_le s _).trans ?_
          have hterm : ∀ t ∈ s,
              μ.real {ω | ε t < |stoppedTruncMartingale μ ℱ X b c r n t ω -
                stoppedTruncMartingale μ ℱ X b c r n 0 ω|} ≤ η := fun t ht ↦ by
            simpa only [ε, hdiv_eq] using
              measureReal_stoppedTruncMartingale_tail hX n b c r hb hbc hdet
                (hs t ht) hη0 hη1
          calc
            ∑ t ∈ s, μ.real {ω | ε t < |stoppedTruncMartingale μ ℱ X b c r n t ω -
                stoppedTruncMartingale μ ℱ X b c r n 0 ω|}
                ≤ ∑ _t ∈ s, η := Finset.sum_le_sum hterm
            _ = (s.card : ℝ) * η := by simp
            _ = δ := by dsimp only [η]; field_simp [hcard_pos.ne']
        have hu := measureReal_union_bad_null_le hX b c hr hr1 n hb hdet hprob
          (⋃ t ∈ s, {ω | ε t < |stoppedTruncMartingale μ ℱ X b c r n t ω -
            stoppedTruncMartingale μ ℱ X b c r n 0 ω|})
        exact (measureReal_mono hsub).trans (hu.trans (by linarith))

/-- **Simultaneous union-bound time-horizon Shamir–Spencer inequality (strict `<` `32`-constant
form)**: under the hypotheses of
`Martingale.measureReal_exists_abs_sub_gt_le_of_prob_bounded_increments`, replacing `8` by `32`
gives a strict `<` simultaneous bound over `t ∈ s`. -/
theorem Martingale.measureReal_exists_abs_sub_gt_lt_of_prob_bounded_increments
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ)
    (s : Finset ℕ) (n : ℕ) (hs : ∀ t ∈ s, t ≤ n)
    (b c : ℕ → ℝ) (r δ : ℝ)
    (hr : 0 ≤ r) (hb : ∀ i < n, 0 ≤ b i) (hbc : ∀ i < n, b i * Real.sqrt r ≤ c i)
    (hdet : ∀ i < n, ∀ᵐ ω ∂μ, |X (i + 1) ω - X i ω| ≤ b i)
    (hprob : ∀ i < n, μ.real {ω | c i < |X (i + 1) ω - X i ω|} ≤ r)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    μ.real {ω | ∃ t ∈ s,
        Real.sqrt (32 * (∑ i ∈ Finset.range t, c i ^ 2) *
          Real.log (2 * (s.card : ℝ) / δ)) +
        (∑ i ∈ Finset.range t, b i) * Real.sqrt r < |X t ω - X 0 ω|} <
      δ + 2 * (n : ℝ) * Real.sqrt r := by
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · simp only [Finset.notMem_empty, false_and, exists_false, Set.ofPred_false, measureReal_empty]
    positivity
  · have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
    have hcard_ge1 : (1 : ℝ) ≤ (s.card : ℝ) := Nat.one_le_cast.mpr hs_ne.card_pos
    let δ' : ℝ := δ ^ 4 / (8 * (s.card : ℝ) ^ 3)
    have hδ'0 : 0 < δ' := by positivity
    have hδ'_lt : δ' < δ := by
      have hpow : δ ^ 4 ≤ δ := pow_le_of_le_one hδ0.le hδ1.le (by norm_num)
      have hcard_pow : (1 : ℝ) ≤ (s.card : ℝ) ^ 3 := one_le_pow₀ hcard_ge1
      have hden : (8 : ℝ) ≤ 8 * (s.card : ℝ) ^ 3 := by linarith
      have hdiv_le : δ ^ 4 / (8 * (s.card : ℝ) ^ 3) ≤ δ ^ 4 / 8 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      dsimp only [δ']
      linarith
    have hlog_eq : Real.log (2 * (s.card : ℝ) / δ') =
        4 * Real.log (2 * (s.card : ℝ) / δ) := by
      have hdiv_eq : 2 * (s.card : ℝ) / δ' = (2 * (s.card : ℝ) / δ) ^ 4 := by
        dsimp only [δ']
        field_simp [hδ0.ne', hcard_pos.ne']
        ring
      rw [hdiv_eq, Real.log_pow]
      norm_num
    have hmain := hX.measureReal_exists_abs_sub_gt_le_of_prob_bounded_increments
      s n hs b c r δ' hr hb hbc hdet hprob hδ'0 (hδ'_lt.trans hδ1)
    have hmul_eq : ∀ t : ℕ,
        8 * (∑ i ∈ Finset.range t, c i ^ 2) * Real.log (2 * (s.card : ℝ) / δ') =
          32 * (∑ i ∈ Finset.range t, c i ^ 2) * Real.log (2 * (s.card : ℝ) / δ) := fun t ↦ by
      rw [hlog_eq]
      ring
    simp_rw [hmul_eq] at hmain
    linarith

/-- **Maximal running-deviation Shamir–Spencer inequality (`8`-constant form)**:
controls the running maximum `∃ t ≤ n` over the entire horizon `[0, n]` without a logarithmic
horizon union-bound penalty. -/
theorem Martingale.measureReal_exists_le_abs_sub_gt_le_of_prob_bounded_increments
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ)
    (n : ℕ) (b c : ℕ → ℝ) (r δ : ℝ)
    (hr : 0 ≤ r) (hb : ∀ i < n, 0 ≤ b i) (hbc : ∀ i < n, b i * Real.sqrt r ≤ c i)
    (hdet : ∀ i < n, ∀ᵐ ω ∂μ, |X (i + 1) ω - X i ω| ≤ b i)
    (hprob : ∀ i < n, μ.real {ω | c i < |X (i + 1) ω - X i ω|} ≤ r)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    μ.real {ω | ∃ t ≤ n,
        Real.sqrt (8 * (∑ i ∈ Finset.range n, c i ^ 2) * Real.log (2 / δ)) +
          (∑ i ∈ Finset.range n, b i) * Real.sqrt r < |X t ω - X 0 ω|} ≤
      δ + 2 * (n : ℝ) * Real.sqrt r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hempty :
        {ω | ∃ t ≤ 0,
          Real.sqrt (8 * (∑ i ∈ Finset.range 0, c i ^ 2) * Real.log (2 / δ)) +
            (∑ i ∈ Finset.range 0, b i) * Real.sqrt r < |X t ω - X 0 ω|} = ∅ := by
      ext ω
      simp
    rw [hempty, measureReal_empty]
    positivity
  · rcases le_or_gt 1 r with hr1 | hr1
    · have hsqrt1 : (1 : ℝ) ≤ Real.sqrt r := by simpa using Real.sqrt_le_sqrt hr1
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
      have hrhs : 1 ≤ 2 * (n : ℝ) * Real.sqrt r := by nlinarith
      exact measureReal_le_one.trans (by linarith)
    · let Y := stoppedTruncMartingale μ ℱ X b c r n
      have hY_mg : Martingale Y ℱ μ := martingale_stoppedTruncMartingale hX b c r n
      have hstep := abs_stepY_le hX n b c r hb hbc hdet
      have hbound : ∀ k < n, ∀ᵐ ω ∂μ, Y (k + 1) ω - Y k ω ∈ Set.Icc (-2 * c k) (2 * c k) := by
        intro k hk
        filter_upwards [hstep k hk] with ω hω
        rw [stoppedTruncMartingale_sub_succ]
        obtain ⟨hlo, hhi⟩ := abs_le.mp hω
        exact ⟨by linarith, by linarith⟩
      have hwidth : ∀ k < n, ∀ᵐ ω ∂μ, (2 * c k) - (-2 * c k) ≤ 2 * (2 * c k) :=
        fun _ _ ↦ ae_of_all _ fun _ ↦ le_of_eq (by ring)
      have hmax := hY_mg.measureReal_exists_le_abs_sub_gt_lambda_le_of_predictable_Icc
        n (fun k ↦ 2 * c k) hδ0 hδ1 (fun _ _ ↦ stronglyMeasurable_const)
        (fun _ _ ↦ stronglyMeasurable_const) hbound hwidth
      let ε : ℝ := Real.sqrt (8 * (∑ i ∈ Finset.range n, c i ^ 2) * Real.log (2 / δ))
      have hlog_pos : 0 < Real.log (2 / δ) :=
        Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
      have hε_eq : Real.sqrt (2 * Real.log (2 / δ)) *
          Real.sqrt (∑ k ∈ Finset.range n, (2 * c k) ^ 2) = ε := by
        have hsum_eq : ∑ k ∈ Finset.range n, (2 * c k) ^ 2 =
            4 * ∑ k ∈ Finset.range n, c k ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hsum_eq, ← Real.sqrt_mul (by positivity)]
        congr 1
        ring
      rw [hε_eq] at hmax
      have hsub :
          {ω | ∃ t ≤ n, ε + (∑ i ∈ Finset.range n, b i) * Real.sqrt r < |X t ω - X 0 ω|} ⊆
            {ω | ∃ t ≤ n, ε < |Y t ω - Y 0 ω|} ∪
              badStepUnion μ ℱ X c r n ∪ nullStepUnion μ ℱ X b c n := by
        rintro ω ⟨t, htn, hω⟩
        have hsum_b : (∑ i ∈ Finset.range t, b i) * Real.sqrt r ≤
            (∑ i ∈ Finset.range n, b i) * Real.sqrt r := by
          gcongr
          intro i hi _
          exact hb i (Finset.mem_range.mp hi)
        have hω' : ε + (∑ i ∈ Finset.range t, b i) * Real.sqrt r < |X t ω - X 0 ω| :=
          lt_of_le_of_lt (by linarith) hω
        rcases event_subset_stopped_union (μ := μ) (ℱ := ℱ) (X := X) (b := b)
          (c := c) (r := r) htn hb ε hω' with (hY | hbad) | hnull
        · exact Or.inl (Or.inl ⟨t, htn, hY⟩)
        · exact Or.inl (Or.inr hbad)
        · exact Or.inr hnull
      have hu := measureReal_union_bad_null_le hX b c hr hr1 n hb hdet hprob
        {ω | ∃ t ≤ n, ε < |Y t ω - Y 0 ω|}
      exact (measureReal_mono hsub).trans (hu.trans (by linarith))

/-- **Maximal running-deviation Shamir–Spencer inequality (strict `<` `32`-constant form)**:
strict `<` version of
`Martingale.measureReal_exists_le_abs_sub_gt_le_of_prob_bounded_increments`. -/
theorem Martingale.measureReal_exists_le_abs_sub_gt_lt_of_prob_bounded_increments
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ)
    (n : ℕ) (b c : ℕ → ℝ) (r δ : ℝ)
    (hr : 0 ≤ r) (hb : ∀ i < n, 0 ≤ b i) (hbc : ∀ i < n, b i * Real.sqrt r ≤ c i)
    (hdet : ∀ i < n, ∀ᵐ ω ∂μ, |X (i + 1) ω - X i ω| ≤ b i)
    (hprob : ∀ i < n, μ.real {ω | c i < |X (i + 1) ω - X i ω|} ≤ r)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    μ.real {ω | ∃ t ≤ n,
        Real.sqrt (32 * (∑ i ∈ Finset.range n, c i ^ 2) * Real.log (2 / δ)) +
          (∑ i ∈ Finset.range n, b i) * Real.sqrt r < |X t ω - X 0 ω|} <
      δ + 2 * (n : ℝ) * Real.sqrt r := by
  let δ' : ℝ := δ ^ 4 / 8
  have hδ'0 : 0 < δ' := by positivity
  have hδ'_lt : δ' < δ := by
    have hpow : δ ^ 4 ≤ δ := pow_le_of_le_one hδ0.le hδ1.le (by norm_num)
    dsimp only [δ']
    linarith
  have hlog_eq : Real.log (2 / δ') = 4 * Real.log (2 / δ) := by
    have hdiv_eq : (2 : ℝ) / δ' = (2 / δ) ^ 4 := by
      dsimp only [δ']
      field_simp [hδ0.ne']
      ring
    rw [hdiv_eq, Real.log_pow]
    norm_num
  have hmain := hX.measureReal_exists_le_abs_sub_gt_le_of_prob_bounded_increments
    n b c r δ' hr hb hbc hdet hprob hδ'0 (hδ'_lt.trans hδ1)
  have hmul_eq : 8 * (∑ i ∈ Finset.range n, c i ^ 2) * Real.log (2 / δ') =
      32 * (∑ i ∈ Finset.range n, c i ^ 2) * Real.log (2 / δ) := by
    rw [hlog_eq]
    ring
  rw [hmul_eq] at hmain
  linarith

/-- **Simultaneous union-bound inequality for a finite family of martingales (`8`-constant
form)**: applies Shamir–Spencer simultaneously over `k ∈ s` for a family of martingales
`X : ι → ℕ → Ω → ℝ` with horizons `n k`. -/
theorem measureReal_exists_family_abs_sub_gt_le_of_prob_bounded_increments
    {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} (s : Finset ι) (X : ι → ℕ → Ω → ℝ)
    (hX : ∀ k ∈ s, Martingale (X k) ℱ μ)
    (n : ι → ℕ) (b c : ι → ℕ → ℝ) (r : ι → ℝ) (δ : ℝ)
    (hr : ∀ k ∈ s, 0 ≤ r k) (hb : ∀ k ∈ s, ∀ i < n k, 0 ≤ b k i)
    (hbc : ∀ k ∈ s, ∀ i < n k, b k i * Real.sqrt (r k) ≤ c k i)
    (hdet : ∀ k ∈ s, ∀ i < n k, ∀ᵐ ω ∂μ, |X k (i + 1) ω - X k i ω| ≤ b k i)
    (hprob : ∀ k ∈ s, ∀ i < n k, μ.real {ω | c k i < |X k (i + 1) ω - X k i ω|} ≤ r k)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    μ.real {ω | ∃ k ∈ s,
        Real.sqrt (8 * (∑ i ∈ Finset.range (n k), c k i ^ 2) *
          Real.log (2 * (s.card : ℝ) / δ)) +
        (∑ i ∈ Finset.range (n k), b k i) * Real.sqrt (r k) <
          |X k (n k) ω - X k 0 ω|} ≤
      δ + 2 * ∑ k ∈ s, (n k : ℝ) * Real.sqrt (r k) := by
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · simp only [Finset.notMem_empty, false_and, exists_false, Set.ofPred_false, measureReal_empty,
      Finset.sum_empty, mul_zero, add_zero]
    exact hδ0.le
  · have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
    have hcard_ge1 : (1 : ℝ) ≤ (s.card : ℝ) := Nat.one_le_cast.mpr hs_ne.card_pos
    let η : ℝ := δ / (s.card : ℝ)
    have hη0 : 0 < η := div_pos hδ0 hcard_pos
    have hη1 : η < 1 := (div_lt_one hcard_pos).mpr (hδ1.trans_le hcard_ge1)
    have hdiv_eq : 2 / η = 2 * (s.card : ℝ) / δ := by
      dsimp only [η]
      field_simp [hδ0.ne', hcard_pos.ne']
    have heq :
        {ω | ∃ k ∈ s,
          Real.sqrt (8 * (∑ i ∈ Finset.range (n k), c k i ^ 2) *
            Real.log (2 * (s.card : ℝ) / δ)) +
          (∑ i ∈ Finset.range (n k), b k i) * Real.sqrt (r k) <
            |X k (n k) ω - X k 0 ω|} =
        ⋃ k ∈ s, {ω |
          Real.sqrt (8 * (∑ i ∈ Finset.range (n k), c k i ^ 2) * Real.log (2 / η)) +
          (∑ i ∈ Finset.range (n k), b k i) * Real.sqrt (r k) <
            |X k (n k) ω - X k 0 ω|} := by
      ext ω
      simp [hdiv_eq]
    rw [heq]
    refine (measureReal_biUnion_finset_le s _).trans ?_
    calc
      ∑ k ∈ s, μ.real {ω |
          Real.sqrt (8 * (∑ i ∈ Finset.range (n k), c k i ^ 2) * Real.log (2 / η)) +
          (∑ i ∈ Finset.range (n k), b k i) * Real.sqrt (r k) <
            |X k (n k) ω - X k 0 ω|}
          ≤ ∑ k ∈ s, (η + 2 * (n k : ℝ) * Real.sqrt (r k)) :=
            Finset.sum_le_sum fun k hk ↦
              (hX k hk).measureReal_abs_sub_gt_le_of_prob_bounded_increments
                (n k) (b k) (c k) (r k) η (hr k hk) (hb k hk) (hbc k hk)
                (hdet k hk) (hprob k hk) hη0 hη1
      _ = (∑ _k ∈ s, η) + ∑ k ∈ s, 2 * ((n k : ℝ) * Real.sqrt (r k)) := by
            rw [Finset.sum_add_distrib]
            refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ ↦ by ring)
      _ = δ + 2 * ∑ k ∈ s, (n k : ℝ) * Real.sqrt (r k) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
            dsimp only [η]
            field_simp [hcard_pos.ne']

/-- **Simultaneous union-bound inequality for a finite family of martingales (strict `<`
`32`-constant form)**: strict `<` version of
`measureReal_exists_family_abs_sub_gt_le_of_prob_bounded_increments`. -/
theorem measureReal_exists_family_abs_sub_gt_lt_of_prob_bounded_increments
    {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} (s : Finset ι) (X : ι → ℕ → Ω → ℝ)
    (hX : ∀ k ∈ s, Martingale (X k) ℱ μ)
    (n : ι → ℕ) (b c : ι → ℕ → ℝ) (r : ι → ℝ) (δ : ℝ)
    (hr : ∀ k ∈ s, 0 ≤ r k) (hb : ∀ k ∈ s, ∀ i < n k, 0 ≤ b k i)
    (hbc : ∀ k ∈ s, ∀ i < n k, b k i * Real.sqrt (r k) ≤ c k i)
    (hdet : ∀ k ∈ s, ∀ i < n k, ∀ᵐ ω ∂μ, |X k (i + 1) ω - X k i ω| ≤ b k i)
    (hprob : ∀ k ∈ s, ∀ i < n k, μ.real {ω | c k i < |X k (i + 1) ω - X k i ω|} ≤ r k)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    μ.real {ω | ∃ k ∈ s,
        Real.sqrt (32 * (∑ i ∈ Finset.range (n k), c k i ^ 2) *
          Real.log (2 * (s.card : ℝ) / δ)) +
        (∑ i ∈ Finset.range (n k), b k i) * Real.sqrt (r k) <
          |X k (n k) ω - X k 0 ω|} <
      δ + 2 * ∑ k ∈ s, (n k : ℝ) * Real.sqrt (r k) := by
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · simp only [Finset.notMem_empty, false_and, exists_false, Set.ofPred_false, measureReal_empty,
      Finset.sum_empty, mul_zero, add_zero]
    exact hδ0
  · have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
    have hcard_ge1 : (1 : ℝ) ≤ (s.card : ℝ) := Nat.one_le_cast.mpr hs_ne.card_pos
    let δ' : ℝ := δ ^ 4 / (8 * (s.card : ℝ) ^ 3)
    have hδ'0 : 0 < δ' := by positivity
    have hδ'_lt : δ' < δ := by
      have hpow : δ ^ 4 ≤ δ := pow_le_of_le_one hδ0.le hδ1.le (by norm_num)
      have hcard_pow : (1 : ℝ) ≤ (s.card : ℝ) ^ 3 := one_le_pow₀ hcard_ge1
      have hden : (8 : ℝ) ≤ 8 * (s.card : ℝ) ^ 3 := by linarith
      have hdiv_le : δ ^ 4 / (8 * (s.card : ℝ) ^ 3) ≤ δ ^ 4 / 8 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      dsimp only [δ']
      linarith
    have hlog_eq : Real.log (2 * (s.card : ℝ) / δ') =
        4 * Real.log (2 * (s.card : ℝ) / δ) := by
      have hdiv_eq : 2 * (s.card : ℝ) / δ' = (2 * (s.card : ℝ) / δ) ^ 4 := by
        dsimp only [δ']
        field_simp [hδ0.ne', hcard_pos.ne']
        ring
      rw [hdiv_eq, Real.log_pow]
      norm_num
    have hmain := measureReal_exists_family_abs_sub_gt_le_of_prob_bounded_increments
      s X hX n b c r δ' hr hb hbc hdet hprob hδ'0 (hδ'_lt.trans hδ1)
    have hmul_eq : ∀ k : ι,
        8 * (∑ i ∈ Finset.range (n k), c k i ^ 2) * Real.log (2 * (s.card : ℝ) / δ') =
          32 * (∑ i ∈ Finset.range (n k), c k i ^ 2) * Real.log (2 * (s.card : ℝ) / δ) :=
      fun k ↦ by rw [hlog_eq]; ring
    simp_rw [hmul_eq] at hmain
    linarith

end Corollaries

/-! ### 5. Non-vacuity and index-shift sharpness witnesses on `Bool` -/

section Witnesses

private def boolCoinFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq n := if n = 0 then ⊥ else inferInstance
  mono' i j hij := by
    by_cases hi : i = 0
    · subst hi; simp
    · have hj : j ≠ 0 := by omega
      simp [hi, hj]
  le' n := by
    by_cases hn : n = 0 <;> simp [hn]

private lemma stronglyMeasurable_bool_succ (f : Bool → ℝ) (k : ℕ) :
    StronglyMeasurable[boolCoinFiltration (k + 1)] f := by
  change StronglyMeasurable f
  exact (measurable_of_finite f).stronglyMeasurable

private lemma adapted_boolCoinFiltration {X : ℕ → Bool → ℝ}
    (h0 : ∃ a, X 0 = fun _ ↦ a) : StronglyAdapted boolCoinFiltration X := fun n ↦ by
  cases n with
  | zero =>
    rcases h0 with ⟨a, ha⟩
    change StronglyMeasurable[⊥] (X 0)
    rw [ha]
    exact stronglyMeasurable_const
  | succ k => exact stronglyMeasurable_bool_succ (X (k + 1)) k

private lemma martingale_boolCoinStep (p : unitInterval) (u v : ℝ)
    (hmean : (p : ℝ) * u + (1 - (p : ℝ)) * v = 0) :
    Martingale (fun n (ω : Bool) ↦ if n = 0 then 0 else if ω then u else v)
      boolCoinFiltration (ProbabilityTheory.bernoulliMeasure true false p) := by
  let μ := ProbabilityTheory.bernoulliMeasure true false p
  let X : ℕ → Bool → ℝ := fun n ω ↦ if n = 0 then 0 else if ω then u else v
  have hadp : StronglyAdapted boolCoinFiltration X :=
    adapted_boolCoinFiltration ⟨0, rfl⟩
  have hint : ∀ n, Integrable (X n) μ := fun _ ↦
    ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _
  have hsub : Submartingale X boolCoinFiltration μ := by
    refine submartingale_of_condExp_sub_nonneg_nat hadp hint fun k ↦ ?_
    cases k with
    | zero =>
      change ∀ᵐ ω ∂μ, (0 : ℝ) ≤ μ[fun ω ↦ X 1 ω - X 0 ω | ⊥] ω
      have hconst : μ[fun ω ↦ X 1 ω - X 0 ω | ⊥] =
          fun _ ↦ ∫ ω, (X 1 ω - X 0 ω) ∂μ := by
        simp [condExp_bot]
      rw [hconst]
      refine ae_of_all _ fun _ ↦ ?_
      have hval : ∫ ω, (X 1 ω - X 0 ω) ∂μ = 0 := by
        simp only [X, one_ne_zero, ↓reduceIte, sub_zero]
        dsimp only [μ]
        rw [ProbabilityTheory.integral_bernoulliMeasure]
        simpa [smul_eq_mul] using hmean
      rw [hval]
    | succ k =>
      have h0 : X (k + 1 + 1) - X (k + 1) = 0 := by ext ω; simp [X]
      change (0 : Bool → ℝ) ≤ᵐ[μ]
        μ[X (k + 1 + 1) - X (k + 1) | boolCoinFiltration (k + 1)]
      rw [h0, condExp_zero]
  have hsup : Supermartingale X boolCoinFiltration μ := by
    refine supermartingale_of_condExp_sub_nonneg_nat hadp hint fun k ↦ ?_
    cases k with
    | zero =>
      change ∀ᵐ ω ∂μ, (0 : ℝ) ≤ μ[fun ω ↦ X 0 ω - X 1 ω | ⊥] ω
      have hconst : μ[fun ω ↦ X 0 ω - X 1 ω | ⊥] =
          fun _ ↦ ∫ ω, (X 0 ω - X 1 ω) ∂μ := by
        simp [condExp_bot]
      rw [hconst]
      refine ae_of_all _ fun _ ↦ ?_
      have hval : ∫ ω, (X 0 ω - X 1 ω) ∂μ = 0 := by
        simp only [X, ↓reduceIte, one_ne_zero, zero_sub]
        dsimp only [μ]
        rw [ProbabilityTheory.integral_bernoulliMeasure]
        simp only [smul_eq_mul, ↓reduceIte, Bool.false_eq_true]
        linarith
      rw [hval]
    | succ k =>
      have h0 : X (k + 1) - X (k + 1 + 1) = 0 := by ext ω; simp [X]
      change (0 : Bool → ℝ) ≤ᵐ[μ]
        μ[X (k + 1) - X (k + 1 + 1) | boolCoinFiltration (k + 1)]
      rw [h0, condExp_zero]
  exact martingale_iff.mpr ⟨hsup, hsub⟩

/-- **Positive `[Nontrivial]` witness on `Bool`**: witnesses
`Martingale.measureReal_abs_sub_gt_lt_of_prob_bounded_increments` on the `[Nontrivial]` space
`Bool` with `0 < r < 1` (`r = 1 / 100`), `c i < b i` (`c 0 = 10 < 99 = b 0`), and strictly
positive exceedance probability `0 < μ.real {ω | ...} < δ + 2 * n * √r`. -/
theorem exists_nontrivial_probAzuma_witness :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → ℝ) (n : ℕ) (b c : ℕ → ℝ) (r δ : ℝ),
      IsProbabilityMeasure μ ∧
      Martingale X ℱ μ ∧
      X 1 true ≠ X 1 false ∧
      0 < r ∧ r < 1 ∧
      (∀ i < n, 0 ≤ b i) ∧
      (∀ i < n, c i < b i) ∧
      (∀ i < n, b i * Real.sqrt r ≤ c i) ∧
      (∀ i < n, ∀ᵐ ω ∂μ, |X (i + 1) ω - X i ω| ≤ b i) ∧
      (∀ i < n, μ.real {ω | c i < |X (i + 1) ω - X i ω|} ≤ r) ∧
      0 < δ ∧ δ < 1 ∧
      0 < μ.real {ω |
        Real.sqrt (32 * (∑ i ∈ Finset.range n, c i ^ 2) * Real.log (2 / δ)) +
          (∑ i ∈ Finset.range n, b i) * Real.sqrt r < |X n ω - X 0 ω|} ∧
      μ.real {ω |
        Real.sqrt (32 * (∑ i ∈ Finset.range n, c i ^ 2) * Real.log (2 / δ)) +
          (∑ i ∈ Finset.range n, b i) * Real.sqrt r < |X n ω - X 0 ω|} <
        δ + 2 * (n : ℝ) * Real.sqrt r := by
  let p : unitInterval := ⟨1 / 100, by constructor <;> norm_num⟩
  let μ : Measure Bool := ProbabilityTheory.bernoulliMeasure true false p
  let X : ℕ → Bool → ℝ := fun n ω ↦ if n = 0 then 0 else if ω then 99 else -1
  let b : ℕ → ℝ := fun _ ↦ 99
  let c : ℕ → ℝ := fun _ ↦ 10
  let r : ℝ := 1 / 100
  let δ : ℝ := 1 / 2
  have hmg : Martingale X boolCoinFiltration μ :=
    martingale_boolCoinStep p 99 (-1) (by simp [p]; norm_num)
  have hsqrt_r : Real.sqrt r = 1 / 10 := by
    dsimp only [r]
    rw [show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbc : ∀ i < 1, b i * Real.sqrt r ≤ c i := fun i hi ↦ by
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    rw [hsqrt_r]
    norm_num [b, c]
  have hdet : ∀ i < 1, ∀ᵐ ω ∂μ, |X (i + 1) ω - X i ω| ≤ b i := fun i hi ↦ by
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    refine ae_of_all _ fun ω ↦ ?_
    cases ω <;> norm_num [X, b]
  have hprob_set : {ω : Bool | c 0 < |X (0 + 1) ω - X 0 ω|} = {true} := by
    ext ω
    cases ω
    · simp [X, c]
    · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]
      norm_num [X, c]
  have hprob : ∀ i < 1, μ.real {ω | c i < |X (i + 1) ω - X i ω|} ≤ r := fun i hi ↦ by
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    rw [hprob_set]
    dsimp only [μ]
    rw [ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem _
      (measurableSet_singleton _) (by simp) (by simp)]
  have hlog4 : Real.log 4 < 2 := by
    have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have h4 : (4 : ℝ) < Real.exp 2 := by
      calc
        (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ < (Real.exp 1) ^ 2 := by gcongr
        _ = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num) h4
  have hsqrt_lt : Real.sqrt (32 * c 0 ^ 2 * Real.log (2 / δ)) < 80 := by
    have hsq_lt : 32 * c 0 ^ 2 * Real.log (2 / δ) < 80 ^ 2 := by
      have hdiv : (2 : ℝ) / δ = 4 := by norm_num [δ]
      rw [hdiv]
      norm_num [c]
      linarith
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 80)]
    exact Real.sqrt_lt_sqrt (by positivity) hsq_lt
  have hb0_mul : b 0 * (1 / 10 : ℝ) = 99 / 10 := by norm_num [b]
  have hthresh_lt :
      Real.sqrt (32 * (∑ i ∈ Finset.range 1, c i ^ 2) * Real.log (2 / δ)) +
        (∑ i ∈ Finset.range 1, b i) * Real.sqrt r < 99 := by
    simp only [Finset.range_one, Finset.sum_singleton, hsqrt_r]
    linarith
  have hthresh_gt :
      1 < Real.sqrt (32 * (∑ i ∈ Finset.range 1, c i ^ 2) * Real.log (2 / δ)) +
        (∑ i ∈ Finset.range 1, b i) * Real.sqrt r := by
    simp only [Finset.range_one, Finset.sum_singleton, hsqrt_r]
    have h1 : 0 ≤ Real.sqrt (32 * c 0 ^ 2 * Real.log (2 / δ)) := Real.sqrt_nonneg _
    linarith
  have hexc_set :
      {ω : Bool |
        Real.sqrt (32 * (∑ i ∈ Finset.range 1, c i ^ 2) * Real.log (2 / δ)) +
          (∑ i ∈ Finset.range 1, b i) * Real.sqrt r < |X 1 ω - X 0 ω|} = {true} := by
    ext ω
    cases ω
    · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Bool.false_eq_true, iff_false,
        not_lt]
      have habs : |X 1 false - X 0 false| = 1 := by norm_num [X]
      rw [habs]
      exact hthresh_gt.le
    · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]
      have habs : |X 1 true - X 0 true| = 99 := by norm_num [X]
      rw [habs]
      exact hthresh_lt
  have hpos_prob :
      0 < μ.real {ω |
        Real.sqrt (32 * (∑ i ∈ Finset.range 1, c i ^ 2) * Real.log (2 / δ)) +
          (∑ i ∈ Finset.range 1, b i) * Real.sqrt r < |X 1 ω - X 0 ω|} := by
    rw [hexc_set]
    dsimp only [μ]
    rw [ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem _
      (measurableSet_singleton _) (by simp) (by simp)]
    simp [p]
  refine ⟨μ, boolCoinFiltration, X, 1, b, c, r, δ, inferInstance, hmg,
    by norm_num [X], by norm_num [r], by norm_num [r], fun _ _ ↦ by norm_num [b],
    fun _ _ ↦ by norm_num [b, c], hbc, hdet, hprob, by norm_num [δ], by norm_num [δ],
    hpos_prob, ?_⟩
  exact hmg.measureReal_abs_sub_gt_lt_of_prob_bounded_increments 1 b c r δ
    (by norm_num [r]) (fun _ _ ↦ by norm_num [b]) hbc hdet hprob
    (by norm_num [δ]) (by norm_num [δ])

/-- **Index-shift sharpness witness on `Bool` (`0`-based vs. `1`-based sum)**:
for a symmetric Rademacher martingale (`n = 1`, `c 0 = 1`, `c 1 = 0`, `b 0 = 1`, `r = 0`,
`δ = 1 / 2`), all hypotheses of Shamir–Spencer hold, yet replacing the `0`-based sum
`∑ i ∈ Finset.range n, c i ^ 2` by the `1`-based sum `∑ i ∈ Finset.Icc 1 n, c i ^ 2` yields
exceedance probability `1 > 1 / 2 = δ + 2 * n * √r`. -/
theorem exists_counterexample_oneBased_probAzuma :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → ℝ) (n : ℕ) (b c : ℕ → ℝ) (r δ : ℝ),
      IsProbabilityMeasure μ ∧
      Martingale X ℱ μ ∧
      (∃ x₀, ∀ ω, X 0 ω = x₀) ∧
      X 1 true ≠ X 1 false ∧
      n = 1 ∧ c 0 = 1 ∧ c 1 = 0 ∧ b 0 = 1 ∧ r = 0 ∧ δ = 1 / 2 ∧
      0 ≤ r ∧
      (∀ i < n, 0 ≤ b i) ∧
      (∀ i < n, b i * Real.sqrt r ≤ c i) ∧
      (∀ i < n, ∀ ω, |X (i + 1) ω - X i ω| ≤ b i) ∧
      (∀ i < n, ∀ᵐ ω ∂μ, |X (i + 1) ω - X i ω| ≤ b i) ∧
      (∀ i < n, μ.real {ω | c i < |X (i + 1) ω - X i ω|} ≤ r) ∧
      0 < δ ∧ δ < 1 ∧
      δ + 2 * (n : ℝ) * Real.sqrt r <
        μ.real {ω |
          Real.sqrt (8 * (∑ i ∈ Finset.Icc 1 n, c i ^ 2) * Real.log (2 / δ)) +
            (∑ i ∈ Finset.range n, b i) * Real.sqrt r < |X n ω - X 0 ω|} := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let μ : Measure Bool := ProbabilityTheory.bernoulliMeasure true false p
  let X : ℕ → Bool → ℝ := fun n ω ↦ if n = 0 then 0 else if ω then 1 else -1
  let b : ℕ → ℝ := fun _ ↦ 1
  let c : ℕ → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hmg : Martingale X boolCoinFiltration μ :=
    martingale_boolCoinStep p 1 (-1) (by simp [p]; norm_num)
  have hdet_pt : ∀ i < 1, ∀ ω, |X (i + 1) ω - X i ω| ≤ b i := fun i hi ω ↦ by
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    cases ω <;> norm_num [X, b]
  have hdet : ∀ i < 1, ∀ᵐ ω ∂μ, |X (i + 1) ω - X i ω| ≤ b i :=
    fun i hi ↦ ae_of_all _ (hdet_pt i hi)
  have hprob : ∀ i < 1, μ.real {ω | c i < |X (i + 1) ω - X i ω|} ≤ 0 := fun i hi ↦ by
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    have hempty : {ω : Bool | c 0 < |X 1 ω - X 0 ω|} = ∅ := by
      ext ω
      cases ω <;> simp [X, c]
    rw [hempty, measureReal_empty]
  have huniv :
      {ω : Bool |
        Real.sqrt (8 * (∑ i ∈ Finset.Icc 1 1, c i ^ 2) * Real.log (2 / (1 / 2))) +
          (∑ i ∈ Finset.range 1, b i) * Real.sqrt 0 < |X 1 ω - X 0 ω|} = Set.univ := by
    ext ω
    simp only [Finset.Icc_self, Finset.sum_singleton, Real.sqrt_zero, mul_zero,
      Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hc1 : c 1 = 0 := by simp [c]
    rw [hc1]
    norm_num
    cases ω <;> norm_num [X]
  refine ⟨μ, boolCoinFiltration, X, 1, b, c, 0, 1 / 2, inferInstance, hmg,
    ⟨0, fun _ ↦ rfl⟩, by norm_num [X], rfl, by simp [c], by simp [c], rfl, rfl, rfl, le_rfl,
    fun _ _ ↦ zero_le_one, fun i hi ↦ by obtain rfl := Nat.lt_one_iff.mp hi; simp [b, c],
    hdet_pt, hdet, hprob, by norm_num, by norm_num, ?_⟩
  rw [huniv, probReal_univ]
  norm_num

end Witnesses

end MeasureTheory

end
