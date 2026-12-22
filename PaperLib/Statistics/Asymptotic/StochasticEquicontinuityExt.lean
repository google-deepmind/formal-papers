module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Stochastic Equicontinuity and Uniform Convergence for Extremum Estimators

This module develops stochastic boundedness (`O_P(1)`), uniform convergence in probability on
compact parameter spaces under stochastic Hölder equicontinuity, and consistency of exact and
`o_P(1)`-approximate extremum estimators (maximizers and minimizers) following Whitney K. Newey and
Daniel McFadden (1994, *Handbook of Econometrics*, Vol. IV, Ch. 36):

1. **Stochastic boundedness (`ProbabilityTheory.IsTightInProb`)**: `O_P(1)` closure under constants,
   dominated absolute values, sums, differences, products, convergence in probability or measure,
   distributional convergence, and `O_P(1) * o_P(1) = o_P(1)`.
2. **Uniform convergence from stochastic Hölder equicontinuity**: pointwise convergence in
   probability plus stochastic `α`-Hölder equicontinuity (`0 < α`) on a compact pseudometric set `Θ`
   with continuous limit `Q₀` implies uniform convergence in probability over `Θ` in both
   existential and `sSup` forms.
3. **Extremum-estimator consistency on compact parameter sets**: consistency in probability (and
   `TendstoInMeasure` on a fixed finite measure space) for exact and `o_P(1)`-approximate maximizers
   and minimizers when `Q₀` is continuous on compact `Θ` with a unique extremizer `θ₀ ∈ Θ`.

## Main declarations

* `ProbabilityTheory.IsTightInProb`, `ProbabilityTheory.isTightInProb_def`,
  `ProbabilityTheory.isTightInProb_iff`, `ProbabilityTheory.IsTightInProb.const`,
  `ProbabilityTheory.IsTightInProb.mono_abs`, `ProbabilityTheory.IsTightInProb.neg`,
  `ProbabilityTheory.IsTightInProb.add`, `ProbabilityTheory.IsTightInProb.sub`,
  `ProbabilityTheory.IsTightInProb.mul`, `ProbabilityTheory.IsTightInProb.of_tendsto_prob`,
  `ProbabilityTheory.IsTightInProb.of_tendstoInMeasure`,
  `ProbabilityTheory.IsTightInProb.norm_of_tendstoInDistribution`,
  `ProbabilityTheory.IsTightInProb.of_tendstoInDistribution`,
  `ProbabilityTheory.IsTightInProb.tendsto_mul_zero_of_tendsto_prob`.
* `ProbabilityTheory.bddAbove_abs_sub_image_of_holder`,
  `ProbabilityTheory.tendsto_prob_exists_of_stochastic_holder`,
  `ProbabilityTheory.tendsto_prob_sSup_of_stochastic_holder`,
  `ProbabilityTheory.tendsto_prob_sSup_of_nonneg_stochastic_holder`.
* `ProbabilityTheory.tendsto_prob_dist_of_approx_max_of_uniform`,
  `ProbabilityTheory.tendsto_prob_dist_of_exists_uniform_of_unique_max`,
  `ProbabilityTheory.tendsto_prob_dist_of_approx_max_of_sSup`,
  `ProbabilityTheory.tendsto_prob_dist_of_uniform_of_unique_max`,
  `ProbabilityTheory.tendsto_prob_dist_of_continuousOn_sSup_of_unique_max`,
  `ProbabilityTheory.tendsto_prob_dist_of_approx_min_of_uniform`,
  `ProbabilityTheory.tendsto_prob_dist_of_exists_uniform_of_unique_min`,
  `ProbabilityTheory.tendsto_prob_dist_of_approx_min_of_sSup`,
  `ProbabilityTheory.tendsto_prob_dist_of_uniform_of_unique_min`,
  `ProbabilityTheory.tendsto_prob_dist_of_continuousOn_sSup_of_unique_min`,
  `ProbabilityTheory.tendstoInMeasure_of_approx_max_of_uniform`,
  `ProbabilityTheory.tendstoInMeasure_of_unique_max_of_uniform`,
  `ProbabilityTheory.tendstoInMeasure_of_unique_min_of_uniform`.

## References

* Polina Arsenteva, Mohamed Amine Benadjaoud, Hervé Cardot, *Bootstrap inference for linear
  regression between variables that are never jointly observed: application in in vivo
  experiments*, arXiv:2403.00140 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Stochastic Boundedness (`O_P(1)`) -/

section TightInProb

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : (i : ι) → Measure (Ω i)}

/-- A real-valued random family `B : (i : ι) → Ω i → ℝ` is stochastically bounded (`O_P(1)`, or
tight in probability) along `l` under `P` if for every `η > 0` there exists `M > 0` such that
`(P i).real {ω | M < |B i ω|} < η` eventually along `l`. -/
def IsTightInProb (l : Filter ι) (P : (i : ι) → Measure (Ω i))
    (B : (i : ι) → Ω i → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ M : ℝ, 0 < M ∧ ∀ᶠ i in l, (P i).real {ω | M < |B i ω|} < η

/-- Unfolding lemma for `ProbabilityTheory.IsTightInProb`. -/
theorem isTightInProb_def (l : Filter ι) (P : (i : ι) → Measure (Ω i))
    (B : (i : ι) → Ω i → ℝ) :
    IsTightInProb l P B =
      (∀ η : ℝ, 0 < η → ∃ M : ℝ, 0 < M ∧ ∀ᶠ i in l, (P i).real {ω | M < |B i ω|} < η) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsTightInProb`. -/
@[simp, grind =]
theorem isTightInProb_iff {B : (i : ι) → Ω i → ℝ} :
    IsTightInProb l P B ↔
      ∀ η : ℝ, 0 < η → ∃ M : ℝ, 0 < M ∧ ∀ᶠ i in l, (P i).real {ω | M < |B i ω|} < η := by
  rfl

/-- Deterministic constants are stochastically bounded (`O_P(1)`). -/
theorem IsTightInProb.const (l : Filter ι) (P : (i : ι) → Measure (Ω i)) (c : ℝ) :
    IsTightInProb l P (fun _ _ ↦ c) := by
  rw [isTightInProb_iff]
  intro η hη
  refine ⟨|c| + 1, by positivity, Eventually.of_forall fun i ↦ ?_⟩
  have hemp : {ω : Ω i | |c| + 1 < |c|} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ (hlt : |c| + 1 < |c|) ↦ by linarith
  rw [hemp, measureReal_empty]
  exact hη

section FiniteMeasureClosure

variable [∀ i, IsFiniteMeasure (P i)]

/-- Stochastic boundedness is preserved under eventual pointwise domination in absolute value. -/
theorem IsTightInProb.mono_abs {B B' : (i : ι) → Ω i → ℝ} (hB : IsTightInProb l P B)
    (hle : ∀ᶠ i in l, ∀ ω, |B' i ω| ≤ |B i ω|) :
    IsTightInProb l P B' := by
  rw [isTightInProb_iff] at hB ⊢
  intro η hη
  obtain ⟨M, hM, hev⟩ := hB η hη
  refine ⟨M, hM, ?_⟩
  filter_upwards [hev, hle] with i hi hle_i
  refine (measureReal_mono ?_).trans_lt hi
  intro ω (hω : M < |B' i ω|)
  exact hω.trans_le (hle_i ω)

/-- Negation preserves stochastic boundedness. -/
theorem IsTightInProb.neg {B : (i : ι) → Ω i → ℝ} (hB : IsTightInProb l P B) :
    IsTightInProb l P (fun i ω ↦ -B i ω) := by
  exact hB.mono_abs (Eventually.of_forall fun _ _ ↦ by simp)

/-- Pointwise sums of stochastically bounded families are stochastically bounded. -/
theorem IsTightInProb.add {B₁ B₂ : (i : ι) → Ω i → ℝ}
    (h₁ : IsTightInProb l P B₁) (h₂ : IsTightInProb l P B₂) :
    IsTightInProb l P (fun i ω ↦ B₁ i ω + B₂ i ω) := by
  rw [isTightInProb_iff] at h₁ h₂ ⊢
  intro η hη
  obtain ⟨M₁, hM₁, hev₁⟩ := h₁ (η / 2) (half_pos hη)
  obtain ⟨M₂, hM₂, hev₂⟩ := h₂ (η / 2) (half_pos hη)
  refine ⟨M₁ + M₂, add_pos hM₁ hM₂, ?_⟩
  filter_upwards [hev₁, hev₂] with i hi₁ hi₂
  have hsub : {ω : Ω i | M₁ + M₂ < |B₁ i ω + B₂ i ω|} ⊆
      {ω | M₁ < |B₁ i ω|} ∪ {ω | M₂ < |B₂ i ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hle
    linarith [abs_add_le (B₁ i ω) (B₂ i ω), hle.1, hle.2]
  calc (P i).real {ω | M₁ + M₂ < |B₁ i ω + B₂ i ω|}
      ≤ (P i).real ({ω | M₁ < |B₁ i ω|} ∪ {ω | M₂ < |B₂ i ω|}) := measureReal_mono hsub
    _ ≤ (P i).real {ω | M₁ < |B₁ i ω|} + (P i).real {ω | M₂ < |B₂ i ω|} :=
        measureReal_union_le _ _
    _ < η / 2 + η / 2 := add_lt_add hi₁ hi₂
    _ = η := add_halves η

/-- Pointwise differences of stochastically bounded families are stochastically bounded. -/
theorem IsTightInProb.sub {B₁ B₂ : (i : ι) → Ω i → ℝ}
    (h₁ : IsTightInProb l P B₁) (h₂ : IsTightInProb l P B₂) :
    IsTightInProb l P (fun i ω ↦ B₁ i ω - B₂ i ω) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Pointwise products of stochastically bounded families are stochastically bounded. -/
theorem IsTightInProb.mul {B₁ B₂ : (i : ι) → Ω i → ℝ}
    (h₁ : IsTightInProb l P B₁) (h₂ : IsTightInProb l P B₂) :
    IsTightInProb l P (fun i ω ↦ B₁ i ω * B₂ i ω) := by
  rw [isTightInProb_iff] at h₁ h₂ ⊢
  intro η hη
  obtain ⟨M₁, hM₁, hev₁⟩ := h₁ (η / 2) (half_pos hη)
  obtain ⟨M₂, hM₂, hev₂⟩ := h₂ (η / 2) (half_pos hη)
  refine ⟨M₁ * M₂, mul_pos hM₁ hM₂, ?_⟩
  filter_upwards [hev₁, hev₂] with i hi₁ hi₂
  have hsub : {ω : Ω i | M₁ * M₂ < |B₁ i ω * B₂ i ω|} ⊆
      {ω | M₁ < |B₁ i ω|} ∪ {ω | M₂ < |B₂ i ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hle
    have hmul : |B₁ i ω * B₂ i ω| ≤ M₁ * M₂ := by
      rw [abs_mul]
      exact mul_le_mul hle.1 hle.2 (abs_nonneg _) hM₁.le
    linarith
  calc (P i).real {ω | M₁ * M₂ < |B₁ i ω * B₂ i ω|}
      ≤ (P i).real ({ω | M₁ < |B₁ i ω|} ∪ {ω | M₂ < |B₂ i ω|}) := measureReal_mono hsub
    _ ≤ (P i).real {ω | M₁ < |B₁ i ω|} + (P i).real {ω | M₂ < |B₂ i ω|} :=
        measureReal_union_le _ _
    _ < η / 2 + η / 2 := add_lt_add hi₁ hi₂
    _ = η := add_halves η

/-- A family converging in probability to a constant `c : ℝ` is stochastically bounded. -/
theorem IsTightInProb.of_tendsto_prob {B : (i : ι) → Ω i → ℝ} {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |B i ω - c|}) l (𝓝 0)) :
    IsTightInProb l P B := by
  rw [isTightInProb_iff]
  intro η hη
  refine ⟨|c| + 1, by positivity, ?_⟩
  filter_upwards [(h 1 zero_lt_one).eventually (gt_mem_nhds hη)] with i hi
  have hsub : {ω : Ω i | |c| + 1 < |B i ω|} ⊆ {ω | 1 ≤ |B i ω - c|} := by
    intro ω (hω : |c| + 1 < |B i ω|)
    change 1 ≤ |B i ω - c|
    linarith [abs_sub_abs_le_abs_sub (B i ω) c]
  exact (measureReal_mono hsub).trans_lt hi

/-- Product rule `O_P(1) * o_P(1) = o_P(1)` in `(P i).real`-probability. -/
theorem IsTightInProb.tendsto_mul_zero_of_tendsto_prob {B R : (i : ι) → Ω i → ℝ}
    (hB : IsTightInProb l P B)
    (hR : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |R i ω|}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ |B i ω * R i ω|}) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨M, hM, hevB⟩ := isTightInProb_iff.mp hB (η / 2) (half_pos hη)
  have hεM : 0 < ε / M := div_pos hε hM
  filter_upwards [hevB, (hR (ε / M) hεM).eventually (gt_mem_nhds (half_pos hη))] with i hiB hiR
  have hsub : {ω : Ω i | ε ≤ |B i ω * R i ω|} ⊆
      {ω | M < |B i ω|} ∪ {ω | ε / M ≤ |R i ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hgood
    have hprod : |B i ω * R i ω| < ε := by
      rw [abs_mul]
      calc |B i ω| * |R i ω|
          ≤ M * |R i ω| := mul_le_mul_of_nonneg_right hgood.1 (abs_nonneg _)
        _ < M * (ε / M) := mul_lt_mul_of_pos_left hgood.2 hM
        _ = ε := mul_div_cancel₀ ε hM.ne'
    exact not_lt_of_ge hω hprod
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  calc (P i).real {ω | ε ≤ |B i ω * R i ω|}
      ≤ (P i).real ({ω | M < |B i ω|} ∪ {ω | ε / M ≤ |R i ω|}) := measureReal_mono hsub
    _ ≤ (P i).real {ω | M < |B i ω|} + (P i).real {ω | ε / M ≤ |R i ω|} :=
        measureReal_union_le _ _
    _ < η / 2 + η / 2 := add_lt_add hiB hiR
    _ = η := add_halves η

end FiniteMeasureClosure

/-- On a fixed finite measure space `(Ω₀, P₀)`, convergence in measure to an `AEMeasurable` limit
`B₀` implies stochastic boundedness. -/
theorem IsTightInProb.of_tendstoInMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsFiniteMeasure P₀] {B : ι → Ω₀ → ℝ} {B₀ : Ω₀ → ℝ}
    (h : TendstoInMeasure P₀ B l B₀) (hB₀ : AEMeasurable B₀ P₀) :
    IsTightInProb l (fun _ ↦ P₀) B := by
  rw [isTightInProb_iff]
  intro η hη
  let C : ℕ → Set Ω₀ := fun k ↦ {ω | (k : ℝ) + 1 ≤ |B₀ ω|}
  have hC_anti : Antitone C := fun a b hab ω (hω : (b : ℝ) + 1 ≤ |B₀ ω|) ↦ by
    change (a : ℝ) + 1 ≤ |B₀ ω|
    linarith [show (a : ℝ) ≤ (b : ℝ) from Nat.cast_le.mpr hab]
  have hC_inter : (⋂ k : ℕ, C k) = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, C,
      Set.mem_ofPred_eq, not_le]
    obtain ⟨k, hk⟩ := exists_nat_gt |B₀ ω|
    exact ⟨k, by linarith⟩
  have hC_meas (k : ℕ) : NullMeasurableSet (C k) P₀ :=
    hB₀.norm.nullMeasurable isClosed_Ici.measurableSet
  have htend : Tendsto (fun k : ℕ ↦ P₀ (C k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hC_inter, measure_empty] using
      tendsto_measure_iInter_atTop hC_meas hC_anti ⟨0, measure_ne_top P₀ _⟩
  obtain ⟨k, hk⟩ :=
    (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hη)))).exists
  have hk_real : P₀.real (C k) < η / 2 := ENNReal.toReal_lt_of_lt_ofReal hk
  have hconv := (tendstoInMeasure_iff_measureReal_norm.mp h) 1 zero_lt_one
  refine ⟨(k : ℝ) + 2, by positivity, ?_⟩
  filter_upwards [hconv.eventually (gt_mem_nhds (half_pos hη))] with i hi
  have hsub : {ω : Ω₀ | (k : ℝ) + 2 < |B i ω|} ⊆ C k ∪ {ω | 1 ≤ ‖B i ω - B₀ ω‖} := by
    intro ω (hω : (k : ℝ) + 2 < |B i ω|)
    simp only [C, Set.mem_union, Set.mem_ofPred_eq, Real.norm_eq_abs]
    by_contra! hgood
    linarith [abs_sub_abs_le_abs_sub (B i ω) (B₀ ω), hgood.1, hgood.2]
  calc P₀.real {ω | (k : ℝ) + 2 < |B i ω|}
      ≤ P₀.real (C k ∪ {ω | 1 ≤ ‖B i ω - B₀ ω‖}) := measureReal_mono hsub
    _ ≤ P₀.real (C k) + P₀.real {ω | 1 ≤ ‖B i ω - B₀ ω‖} := measureReal_union_le _ _
    _ < η / 2 + η / 2 := add_lt_add hk_real hi
    _ = η := add_halves η

/-- Norms of a family converging in distribution in a seminormed group with opens measurable are
stochastically bounded (`O_P(1)`). -/
theorem IsTightInProb.norm_of_tendstoInDistribution {F Ω' : Type*}
    [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [SeminormedAddCommGroup F] [MeasurableSpace F]
    [OpensMeasurableSpace F] {X : (i : ι) → Ω i → F} {Z : Ω' → F}
    (hXZ : TendstoInDistribution X l Z P P') :
    IsTightInProb l P (fun i ω ↦ ‖X i ω‖) := by
  rw [isTightInProb_iff]
  intro η hη
  obtain ⟨R, hev⟩ := hXZ.exists_measure_nnnorm_ge_le (ENNReal.ofReal_pos.mpr (half_pos hη))
  refine ⟨(R : ℝ) + 1, by positivity, hev.mono fun i hi ↦ ?_⟩
  have hsub : {ω : Ω i | (R : ℝ) + 1 < |‖X i ω‖|} ⊆ {ω | R ≤ ‖X i ω‖₊} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, abs_norm, ← NNReal.coe_le_coe, coe_nnNorm] at hω ⊢
    linarith
  rw [measureReal_def]
  exact (ENNReal.toReal_le_of_le_ofReal (half_pos hη).le ((measure_mono hsub).trans hi)).trans_lt
    (half_lt_self hη)

/-- Real-valued random families converging in distribution are stochastically bounded. -/
theorem IsTightInProb.of_tendstoInDistribution {Ω' : Type*}
    [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {B : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ}
    (hBZ : TendstoInDistribution B l Z P P') :
    IsTightInProb l P B := by
  exact (IsTightInProb.norm_of_tendstoInDistribution hBZ).mono_abs
    (Eventually.of_forall fun _ _ ↦ by simp)

end TightInProb

/-! ### 2. Stochastic Hölder Equicontinuity and Uniform Convergence in Probability -/

section StochasticEquicontinuity

variable {ι Θ_space : Type*} [PseudoMetricSpace Θ_space] {l : Filter ι}
  {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
  [∀ i, IsFiniteMeasure (P i)]

/-- On a compact set `Θ`, if `Q₀` is continuous on `Θ` and `q` satisfies an `α`-Hölder bound on
`Θ` (`0 < α`), then `(fun θ ↦ |q θ - Q₀ θ|) '' Θ` is bounded above. -/
theorem bddAbove_abs_sub_image_of_holder {Θ : Set Θ_space} {q Q₀ : Θ_space → ℝ} {C α : ℝ}
    (hΘ : IsCompact Θ) (hQ₀ : ContinuousOn Q₀ Θ) (hα : 0 < α)
    (hq : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, |q θ₁ - q θ₂| ≤ C * dist θ₁ θ₂ ^ α) :
    BddAbove ((fun θ ↦ |q θ - Q₀ θ|) '' Θ) := by
  rcases Θ.eq_empty_or_nonempty with rfl | ⟨θ_base, hbase⟩
  · simp
  · obtain ⟨M₀, hM₀⟩ := (hΘ.image_of_continuousOn hQ₀.norm).bddAbove
    obtain ⟨D, hD⟩ := hΘ.isBounded.subset_closedBall θ_base
    let D' : ℝ := max D 0
    refine ⟨|q θ_base| + max C 0 * D' ^ α + M₀, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    have hdist : dist θ θ_base ≤ D' := (Metric.mem_closedBall.mp (hD hθ)).trans (le_max_left _ _)
    have hrpow : dist θ θ_base ^ α ≤ D' ^ α :=
      Real.rpow_le_rpow dist_nonneg hdist hα.le
    have hq_diff : |q θ - q θ_base| ≤ max C 0 * D' ^ α :=
      (hq θ hθ θ_base hbase).trans
        (mul_le_mul (le_max_left C 0) hrpow (Real.rpow_nonneg dist_nonneg α) (le_max_right C 0))
    have hQ₀_le : |Q₀ θ| ≤ M₀ := hM₀ ⟨θ, hθ, rfl⟩
    have htri : |q θ - Q₀ θ| ≤ |q θ - q θ_base| + |q θ_base| + |Q₀ θ| := by
      calc |q θ - Q₀ θ|
          = |(q θ - q θ_base) + (q θ_base - Q₀ θ)| := by ring_nf
        _ ≤ |q θ - q θ_base| + |q θ_base - Q₀ θ| := abs_add_le _ _
        _ ≤ |q θ - q θ_base| + (|q θ_base| + |Q₀ θ|) :=
            add_le_add_right (abs_sub _ _) _
        _ = |q θ - q θ_base| + |q θ_base| + |Q₀ θ| := by ring
    linarith

omit [∀ (i : ι), IsFiniteMeasure (P i)] in
/-- Shared finite-net uniform bound for stochastic Hölder equicontinuity on nonempty compact `Θ`. -/
private lemma eventually_measureReal_uniform_lt_of_stochastic_holder
    {Θ : Set Θ_space} {Q : (i : ι) → Ω i → Θ_space → ℝ} {Q₀ : Θ_space → ℝ}
    {B : (i : ι) → Ω i → ℝ} {α : ℝ}
    (hΘ : IsCompact Θ) (hΘ_ne : Θ.Nonempty) (hQ₀ : ContinuousOn Q₀ Θ)
    (hpw : ∀ θ ∈ Θ, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ |Q i ω θ - Q₀ θ|}) l (𝓝 0))
    (hα : 0 < α) (hB : IsTightInProb l P B)
    (hHolder : ∀ i ω, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, |Q i ω θ₁ - Q i ω θ₂| ≤ |B i ω| * dist θ₁ θ₂ ^ α)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ i in l, ∃ E : Set (Ω i),
      (∀ ω ∉ E, ∀ θ ∈ Θ, |Q i ω θ - Q₀ θ| ≤ 5 * ε / 6) ∧ (P i).real E < η := by
  obtain ⟨M, hM, hevB⟩ := isTightInProb_iff.mp hB (η / 2) (half_pos hη)
  have hunif : UniformContinuousOn Q₀ Θ := hΘ.uniformContinuousOn_of_continuous hQ₀
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 4) (by positivity)
  let δ₂ : ℝ := (ε / (4 * M)) ^ α⁻¹
  have hδ₂_pos : 0 < δ₂ := Real.rpow_pos_of_pos (by positivity) α⁻¹
  have hM_δ₂ : M * δ₂ ^ α = ε / 4 := by
    dsimp [δ₂]
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα.ne', Real.rpow_one]
    field_simp [hM.ne']
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  obtain ⟨t, ht⟩ := hΘ.elim_finite_subcover (fun x : Θ ↦ Metric.ball (x : Θ_space) δ)
    (fun _ ↦ Metric.isOpen_ball) fun θ hθ ↦
      Set.mem_iUnion.mpr ⟨⟨θ, hθ⟩, Metric.mem_ball_self hδ_pos⟩
  have ht_ne : t.Nonempty := by
    obtain ⟨θ₀, hθ₀⟩ := hΘ_ne
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (ht hθ₀)
    obtain ⟨hx_mem, _⟩ := Set.mem_iUnion.mp hx
    exact ⟨x, hx_mem⟩
  have ht_card_pos : 0 < (t.card : ℝ) := Nat.cast_pos.mpr ht_ne.card_pos
  have hη_pt : 0 < η / (2 * (t.card : ℝ)) := by positivity
  have hev_pts : ∀ᶠ i in l, ∀ x ∈ t,
      (P i).real {ω | ε / 3 ≤ |Q i ω (x : Θ_space) - Q₀ (x : Θ_space)|} <
        η / (2 * (t.card : ℝ)) :=
    (Finset.eventually_all t).mpr fun x _ ↦
      (hpw x.val x.property (ε / 3) (by positivity)).eventually (gt_mem_nhds hη_pt)
  filter_upwards [hevB, hev_pts] with i hiB hi_pts
  refine ⟨{ω | M < |B i ω|} ∪
    ⋃ x ∈ t, {ω | ε / 3 ≤ |Q i ω (x : Θ_space) - Q₀ (x : Θ_space)|}, ?_, ?_⟩
  · intro ω hω θ hθ
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
      not_lt, not_le] at hω
    obtain ⟨hBM, hpts⟩ := hω
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (ht hθ)
    obtain ⟨hx_mem, hdist⟩ := Set.mem_iUnion.mp hx
    rw [Metric.mem_ball] at hdist
    have hQ₀_close : |Q₀ (x : Θ_space) - Q₀ θ| < ε / 4 := by
      simpa only [Real.dist_eq] using
        hδ₁ (x : Θ_space) x.property θ hθ
          (by rw [dist_comm]; exact hdist.trans_le (min_le_left _ _))
    have hQi_close : |Q i ω θ - Q i ω (x : Θ_space)| ≤ ε / 4 := by
      have hrpow : dist θ (x : Θ_space) ^ α ≤ δ₂ ^ α :=
        Real.rpow_le_rpow dist_nonneg (hdist.le.trans (min_le_right _ _)) hα.le
      calc |Q i ω θ - Q i ω (x : Θ_space)|
          ≤ |B i ω| * dist θ (x : Θ_space) ^ α := hHolder i ω θ hθ x.val x.property
        _ ≤ M * δ₂ ^ α :=
            mul_le_mul hBM hrpow (Real.rpow_nonneg dist_nonneg α) hM.le
        _ = ε / 4 := hM_δ₂
    have hpt_lt : |Q i ω (x : Θ_space) - Q₀ (x : Θ_space)| < ε / 3 := hpts x hx_mem
    have htri : |Q i ω θ - Q₀ θ| ≤
        |Q i ω θ - Q i ω (x : Θ_space)| +
          |Q i ω (x : Θ_space) - Q₀ (x : Θ_space)| + |Q₀ (x : Θ_space) - Q₀ θ| := by
      calc |Q i ω θ - Q₀ θ|
          = |(Q i ω θ - Q i ω (x : Θ_space)) +
              ((Q i ω (x : Θ_space) - Q₀ (x : Θ_space)) +
                (Q₀ (x : Θ_space) - Q₀ θ))| := by ring_nf
        _ ≤ |Q i ω θ - Q i ω (x : Θ_space)| +
              |(Q i ω (x : Θ_space) - Q₀ (x : Θ_space)) +
                (Q₀ (x : Θ_space) - Q₀ θ)| := abs_add_le _ _
        _ ≤ |Q i ω θ - Q i ω (x : Θ_space)| +
              (|Q i ω (x : Θ_space) - Q₀ (x : Θ_space)| +
                |Q₀ (x : Θ_space) - Q₀ θ|) := add_le_add_right (abs_add_le _ _) _
        _ = _ := by ring
    linarith
  · calc (P i).real ({ω | M < |B i ω|} ∪
          ⋃ x ∈ t, {ω | ε / 3 ≤ |Q i ω (x : Θ_space) - Q₀ (x : Θ_space)|})
        ≤ (P i).real {ω | M < |B i ω|} +
            (P i).real (⋃ x ∈ t, {ω | ε / 3 ≤ |Q i ω (x : Θ_space) - Q₀ (x : Θ_space)|}) :=
          measureReal_union_le _ _
      _ ≤ (P i).real {ω | M < |B i ω|} +
            ∑ x ∈ t, (P i).real {ω | ε / 3 ≤ |Q i ω (x : Θ_space) - Q₀ (x : Θ_space)|} :=
          add_le_add_right (MeasureTheory.measureReal_biUnion_finset_le t _) _
      _ < η / 2 + ∑ _x ∈ t, η / (2 * (t.card : ℝ)) :=
          add_lt_add hiB (Finset.sum_lt_sum_of_nonempty ht_ne hi_pts)
      _ = η / 2 + (t.card : ℝ) * (η / (2 * (t.card : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = η := by field_simp [ht_card_pos.ne']; ring

/-- **Newey–McFadden uniform convergence in probability under stochastic Hölder equicontinuity
(existential form)**: if `Θ` is compact, `Q₀` is continuous on `Θ`, `Q i · θ` converges in
probability to `Q₀ θ` pointwise on `Θ`, and `Q` satisfies a stochastic `α`-Hölder condition
(`0 < α`) on `Θ` with `O_P(1)` modulus `B`, then `P_i(∃ θ ∈ Θ, ε ≤ |Q_i(θ) - Q₀(θ)|) → 0`. -/
theorem tendsto_prob_exists_of_stochastic_holder
    {Θ : Set Θ_space} {Q : (i : ι) → Ω i → Θ_space → ℝ} {Q₀ : Θ_space → ℝ}
    {B : (i : ι) → Ω i → ℝ} {α : ℝ}
    (hΘ : IsCompact Θ) (hQ₀ : ContinuousOn Q₀ Θ)
    (hpw : ∀ θ ∈ Θ, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ |Q i ω θ - Q₀ θ|}) l (𝓝 0))
    (hα : 0 < α) (hB : IsTightInProb l P B)
    (hHolder : ∀ i ω, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, |Q i ω θ₁ - Q i ω θ₂| ≤ |B i ω| * dist θ₁ θ₂ ^ α)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ∃ θ ∈ Θ, ε ≤ |Q i ω θ - Q₀ θ|}) l (𝓝 0) := by
  rcases Θ.eq_empty_or_nonempty with rfl | hΘ_ne
  · simp only [Set.mem_empty_iff_false, false_and, exists_false, Set.ofPred_false,
      measureReal_empty]
    exact tendsto_const_nhds
  · rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [eventually_measureReal_uniform_lt_of_stochastic_holder
      hΘ hΘ_ne hQ₀ hpw hα hB hHolder hε hη] with i ⟨E, hE_bound, hE_lt⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    refine (measureReal_mono ?_).trans_lt hE_lt
    rintro ω ⟨θ, hθ, hge⟩
    by_contra hnotE
    linarith [hE_bound ω hnotE θ hθ]

/-- **Newey–McFadden uniform convergence in probability under stochastic Hölder equicontinuity
(`sSup` form)**: under pointwise convergence in probability and stochastic `α`-Hölder
equicontinuity on compact `Θ`, `sSup ((fun θ ↦ |Q i ω θ - Q₀ θ|) '' Θ)` converges in probability
to `0`. -/
theorem tendsto_prob_sSup_of_stochastic_holder
    {Θ : Set Θ_space} {Q : (i : ι) → Ω i → Θ_space → ℝ} {Q₀ : Θ_space → ℝ}
    {B : (i : ι) → Ω i → ℝ} {α : ℝ}
    (hΘ : IsCompact Θ) (hQ₀ : ContinuousOn Q₀ Θ)
    (hpw : ∀ θ ∈ Θ, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ |Q i ω θ - Q₀ θ|}) l (𝓝 0))
    (hα : 0 < α) (hB : IsTightInProb l P B)
    (hHolder : ∀ i ω, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, |Q i ω θ₁ - Q i ω θ₂| ≤ |B i ω| * dist θ₁ θ₂ ^ α)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ sSup ((fun θ ↦ |Q i ω θ - Q₀ θ|) '' Θ)}) l (𝓝 0) := by
  rcases Θ.eq_empty_or_nonempty with rfl | hΘ_ne
  · have hemp (i : ι) : {ω : Ω i | ε ≤ sSup ((fun θ ↦ |Q i ω θ - Q₀ θ|) '' ∅)} = ∅ := by
      ext ω
      simp [Real.sSup_empty, not_le.mpr hε]
    simp_rw [hemp, measureReal_empty]
    exact tendsto_const_nhds
  · rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [eventually_measureReal_uniform_lt_of_stochastic_holder
      hΘ hΘ_ne hQ₀ hpw hα hB hHolder hε hη] with i ⟨E, hE_bound, hE_lt⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    refine (measureReal_mono ?_).trans_lt hE_lt
    intro ω (hge : ε ≤ sSup ((fun θ ↦ |Q i ω θ - Q₀ θ|) '' Θ))
    by_contra hnotE
    have hsup_le : sSup ((fun θ ↦ |Q i ω θ - Q₀ θ|) '' Θ) ≤ 5 * ε / 6 := by
      refine csSup_le (hΘ_ne.image _) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      exact hE_bound ω hnotE θ hθ
    linarith

/-- Nonnegative-modulus specialization of `ProbabilityTheory.tendsto_prob_sSup_of_stochastic_holder`
when `0 ≤ B i ω` and `|Q i ω θ₁ - Q i ω θ₂| ≤ B i ω * dist θ₁ θ₂ ^ α`. -/
theorem tendsto_prob_sSup_of_nonneg_stochastic_holder
    {Θ : Set Θ_space} {Q : (i : ι) → Ω i → Θ_space → ℝ} {Q₀ : Θ_space → ℝ}
    {B : (i : ι) → Ω i → ℝ} {α : ℝ}
    (hΘ : IsCompact Θ) (hQ₀ : ContinuousOn Q₀ Θ)
    (hpw : ∀ θ ∈ Θ, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ |Q i ω θ - Q₀ θ|}) l (𝓝 0))
    (hα : 0 < α) (hB : IsTightInProb l P B) (hB_nonneg : ∀ i ω, 0 ≤ B i ω)
    (hHolder : ∀ i ω, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, |Q i ω θ₁ - Q i ω θ₂| ≤ B i ω * dist θ₁ θ₂ ^ α)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ sSup ((fun θ ↦ |Q i ω θ - Q₀ θ|) '' Θ)}) l (𝓝 0) := by
  refine tendsto_prob_sSup_of_stochastic_holder hΘ hQ₀ hpw hα hB (fun i ω θ₁ hθ₁ θ₂ hθ₂ ↦ ?_) hε
  rw [abs_of_nonneg (hB_nonneg i ω)]
  exact hHolder i ω θ₁ hθ₁ θ₂ hθ₂

end StochasticEquicontinuity

/-! ### 3. Extremum-Estimator Consistency on Compact Parameter Sets -/

section ExtremumConsistency

variable {ι Θ_space : Type*} [PseudoMetricSpace Θ_space] {l : Filter ι}
  {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
  [∀ i, IsFiniteMeasure (P i)]

/-- **Newey–McFadden approximate-maximizer consistency on compact sets (existential uniform form)**:
if `Θ` is compact, `Q₀` is continuous on `Θ` with strict unique maximizer `θ₀ ∈ Θ`, `Q` converges
uniformly in probability to `Q₀` over `Θ`, and `θHat` is an eventual `o_P(1)`-approximate maximizer
of `Q` on `Θ`, then `dist (θHat i ω) θ₀ → 0` in `(P i).real`-probability. -/
theorem tendsto_prob_dist_of_approx_max_of_uniform
    {Θ : Set Θ_space} {Q : (i : ι) → Ω i → Θ_space → ℝ} {Q₀ : Θ_space → ℝ}
    {θ₀ : Θ_space} {θHat : (i : ι) → Ω i → Θ_space} {η_slack : (i : ι) → Ω i → ℝ}
    (hΘ : IsCompact Θ) (hθ₀ : θ₀ ∈ Θ) (hQ₀ : ContinuousOn Q₀ Θ)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ → Q₀ θ < Q₀ θ₀)
    (hunif : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ∃ θ ∈ Θ, ε ≤ |Q i ω θ - Q₀ θ|}) l (𝓝 0))
    (hmem : ∀ᶠ i in l, ∀ ω, θHat i ω ∈ Θ)
    (hslack : ∀ c : ℝ, 0 < c → Tendsto (fun i ↦ (P i).real {ω | c ≤ η_slack i ω}) l (𝓝 0))
    (hmax : ∀ᶠ i in l, ∀ ω, Q i ω θ₀ - η_slack i ω ≤ Q i ω (θHat i ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (θHat i ω) θ₀}) l (𝓝 0) := by
  let K : Set Θ_space := Θ ∩ {θ | ε ≤ dist θ θ₀}
  have hK : IsCompact K :=
    hΘ.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
  rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hmem] with i hi
    have hemp : {ω : Ω i | ε ≤ dist (θHat i ω) θ₀} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hdist ↦ by
        have hmemK : θHat i ω ∈ K := ⟨hi ω, hdist⟩
        rw [hK_emp] at hmemK
        exact hmemK
    simp [hemp]
  · obtain ⟨θ_star, hstar_mem, hstar_max⟩ := hK.exists_isMaxOn hK_ne (hQ₀.mono inter_subset_left)
    have hstar_ne : θ_star ≠ θ₀ := by
      intro heq
      have hge : ε ≤ dist θ_star θ₀ := hstar_mem.2
      rw [heq, dist_self] at hge
      linarith
    let δ : ℝ := Q₀ θ₀ - Q₀ θ_star
    have hδ_pos : 0 < δ := sub_pos.mpr (huniq θ_star hstar_mem.1 hstar_ne)
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [hmem, hmax,
      (hunif (δ / 4) (by positivity)).eventually (gt_mem_nhds (half_pos hη)),
      (hslack (δ / 4) (by positivity)).eventually (gt_mem_nhds (half_pos hη))]
      with i hi_mem hi_max hi_unif hi_slack
    have hsub : {ω : Ω i | ε ≤ dist (θHat i ω) θ₀} ⊆
        {ω | ∃ θ ∈ Θ, δ / 4 ≤ |Q i ω θ - Q₀ θ|} ∪ {ω | δ / 4 ≤ η_slack i ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra! hgood
      obtain ⟨hunif_lt, hslack_lt⟩ := hgood
      have hgap : δ ≤ Q₀ θ₀ - Q₀ (θHat i ω) := by
        have hle : Q₀ (θHat i ω) ≤ Q₀ θ_star := isMaxOn_iff.mp hstar_max (θHat i ω) ⟨hi_mem ω, hω⟩
        dsimp [δ]
        linarith
      have h1 : |Q i ω θ₀ - Q₀ θ₀| < δ / 4 := hunif_lt θ₀ hθ₀
      have h2 : |Q i ω (θHat i ω) - Q₀ (θHat i ω)| < δ / 4 := hunif_lt (θHat i ω) (hi_mem ω)
      have h3 : Q i ω θ₀ - η_slack i ω ≤ Q i ω (θHat i ω) := hi_max ω
      linarith [abs_lt.mp h1, abs_lt.mp h2]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    calc (P i).real {ω | ε ≤ dist (θHat i ω) θ₀}
        ≤ (P i).real ({ω | ∃ θ ∈ Θ, δ / 4 ≤ |Q i ω θ - Q₀ θ|} ∪ {ω | δ / 4 ≤ η_slack i ω}) :=
          measureReal_mono hsub
      _ ≤ (P i).real {ω | ∃ θ ∈ Θ, δ / 4 ≤ |Q i ω θ - Q₀ θ|} +
            (P i).real {ω | δ / 4 ≤ η_slack i ω} := measureReal_union_le _ _
      _ < η / 2 + η / 2 := add_lt_add hi_unif hi_slack
      _ = η := add_halves η

/-- Exact-maximizer specialization of `ProbabilityTheory.tendsto_prob_dist_of_approx_max_of_uniform`
under existential uniform convergence in probability. -/
theorem tendsto_prob_dist_of_exists_uniform_of_unique_max
    {Θ : Set Θ_space} {Q : (i : ι) → Ω i → Θ_space → ℝ} {Q₀ : Θ_space → ℝ}
    {θ₀ : Θ_space} {θHat : (i : ι) → Ω i → Θ_space}
    (hΘ : IsCompact Θ) (hθ₀ : θ₀ ∈ Θ) (hQ₀ : ContinuousOn Q₀ Θ)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ → Q₀ θ < Q₀ θ₀)
    (hunif : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ∃ θ ∈ Θ, ε ≤ |Q i ω θ - Q₀ θ|}) l (𝓝 0))
    (hmax : ∀ᶠ i in l, ∀ ω, θHat i ω ∈ Θ ∧ ∀ θ ∈ Θ, Q i ω θ ≤ Q i ω (θHat i ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (θHat i ω) θ₀}) l (𝓝 0) := by
  refine tendsto_prob_dist_of_approx_max_of_uniform (η_slack := fun _ _ ↦ 0)
    hΘ hθ₀ hQ₀ huniq hunif (hmax.mono fun _ hi ω ↦ (hi ω).1) (fun c hc ↦ ?_)
    (hmax.mono fun _ hi ω ↦ by simpa using (hi ω).2 θ₀ hθ₀) hε
  have hemp (i : ι) : {ω : Ω i | c ≤ (0 : ℝ)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hle ↦ not_lt_of_ge hle hc
  simp_rw [hemp, measureReal_empty]
  exact tendsto_const_nhds

/-- **Newey–McFadden approximate-maximizer consistency (`sSup` form)**: when the discrepancy image
`(fun θ ↦ |Q i ω θ - Q₀ θ|) '' Θ` is eventually bounded above, uniform `sSup` convergence in
probability over compact `Θ` implies consistency of `o_P(1)`-approximate maximizers. -/
theorem tendsto_prob_dist_of_approx_max_of_sSup
    {Θ : Set Θ_space} {Q : (i : ι) → Ω i → Θ_space → ℝ} {Q₀ : Θ_space → ℝ}
    {θ₀ : Θ_space} {θHat : (i : ι) → Ω i → Θ_space} {η_slack : (i : ι) → Ω i → ℝ}
    (hΘ : IsCompact Θ) (hθ₀ : θ₀ ∈ Θ) (hQ₀ : ContinuousOn Q₀ Θ)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ → Q₀ θ < Q₀ θ₀)
    (hbdd : ∀ᶠ i in l, ∀ ω, BddAbove ((fun θ ↦ |Q i ω θ - Q₀ θ|) '' Θ))
    (hunif : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ sSup ((fun θ ↦ |Q i ω θ - Q₀ θ|) '' Θ)}) l (𝓝 0))
    (hmem : ∀ᶠ i in l, ∀ ω, θHat i ω ∈ Θ)
    (hslack : ∀ c : ℝ, 0 < c → Tendsto (fun i ↦ (P i).real {ω | c ≤ η_slack i ω}) l (𝓝 0))
    (hmax : ∀ᶠ i in l, ∀ ω, Q i ω θ₀ - η_slack i ω ≤ Q i ω (θHat i ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (θHat i ω) θ₀}) l (𝓝 0) := by
  refine tendsto_prob_dist_of_approx_max_of_uniform hΘ hθ₀ hQ₀ huniq (fun c hc ↦ ?_)
    hmem hslack hmax hε
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [hbdd, (hunif c hc).eventually (gt_mem_nhds hη)] with i hbdd_i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  refine (measureReal_mono ?_).trans_lt hi
  rintro ω ⟨θ, hθ, hge⟩
  exact hge.trans (le_csSup (hbdd_i ω) ⟨θ, hθ, rfl⟩)

/-- **Newey–McFadden exact-maximizer consistency (`sSup` form)**: under compactness of `Θ`,
continuity and strict uniqueness of `Q₀` at `θ₀ ∈ Θ`, eventual boundedness of the discrepancy on
`Θ`, and `sSup` uniform convergence in probability, exact maximizers converge in probability to
`θ₀`. -/
theorem tendsto_prob_dist_of_uniform_of_unique_max
    {Θ : Set Θ_space} {Q : (i : ι) → Ω i → Θ_space → ℝ} {Q₀ : Θ_space → ℝ}
    {θ₀ : Θ_space} {θHat : (i : ι) → Ω i → Θ_space}
    (hΘ : IsCompact Θ) (hθ₀ : θ₀ ∈ Θ) (hQ₀ : ContinuousOn Q₀ Θ)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ → Q₀ θ < Q₀ θ₀)
    (hbdd : ∀ᶠ i in l, ∀ ω, BddAbove ((fun θ ↦ |Q i ω θ - Q₀ θ|) '' Θ))
    (hunif : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ sSup ((fun θ ↦ |Q i ω θ - Q₀ θ|) '' Θ)}) l (𝓝 0))
    (hmax : ∀ᶠ i in l, ∀ ω, θHat i ω ∈ Θ ∧ ∀ θ ∈ Θ, Q i ω θ ≤ Q i ω (θHat i ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (θHat i ω) θ₀}) l (𝓝 0) := by
  refine tendsto_prob_dist_of_approx_max_of_sSup (η_slack := fun _ _ ↦ 0)
    hΘ hθ₀ hQ₀ huniq hbdd hunif (hmax.mono fun _ hi ω ↦ (hi ω).1) (fun c hc ↦ ?_)
    (hmax.mono fun _ hi ω ↦ by simpa using (hi ω).2 θ₀ hθ₀) hε
  have hemp (i : ι) : {ω : Ω i | c ≤ (0 : ℝ)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hle ↦ not_lt_of_ge hle hc
  simp_rw [hemp, measureReal_empty]
  exact tendsto_const_nhds

/-- Sample-continuous specialization of
`ProbabilityTheory.tendsto_prob_dist_of_uniform_of_unique_max` when `Q i ω` is eventually
continuous on compact `Θ` (discharging `BddAbove` automatically). -/
theorem tendsto_prob_dist_of_continuousOn_sSup_of_unique_max
    {Θ : Set Θ_space} {Q : (i : ι) → Ω i → Θ_space → ℝ} {Q₀ : Θ_space → ℝ}
    {θ₀ : Θ_space} {θHat : (i : ι) → Ω i → Θ_space}
    (hΘ : IsCompact Θ) (hθ₀ : θ₀ ∈ Θ) (hQ₀ : ContinuousOn Q₀ Θ)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ → Q₀ θ < Q₀ θ₀)
    (hQ_cont : ∀ᶠ i in l, ∀ ω, ContinuousOn (Q i ω) Θ)
    (hunif : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ sSup ((fun θ ↦ |Q i ω θ - Q₀ θ|) '' Θ)}) l (𝓝 0))
    (hmax : ∀ᶠ i in l, ∀ ω, θHat i ω ∈ Θ ∧ ∀ θ ∈ Θ, Q i ω θ ≤ Q i ω (θHat i ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (θHat i ω) θ₀}) l (𝓝 0) := by
  refine tendsto_prob_dist_of_uniform_of_unique_max hΘ hθ₀ hQ₀ huniq
    (hQ_cont.mono fun _ hi ω ↦ (hΘ.image_of_continuousOn ((hi ω).sub hQ₀).norm).bddAbove)
    hunif hmax hε

/-- **Newey–McFadden approximate-minimizer consistency on compact sets (existential uniform form)**:
corollary of `ProbabilityTheory.tendsto_prob_dist_of_approx_max_of_uniform` applied to `-Q` and
`-Q₀`. -/
theorem tendsto_prob_dist_of_approx_min_of_uniform
    {Θ : Set Θ_space} {Q : (i : ι) → Ω i → Θ_space → ℝ} {Q₀ : Θ_space → ℝ}
    {θ₀ : Θ_space} {θHat : (i : ι) → Ω i → Θ_space} {η_slack : (i : ι) → Ω i → ℝ}
    (hΘ : IsCompact Θ) (hθ₀ : θ₀ ∈ Θ) (hQ₀ : ContinuousOn Q₀ Θ)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ → Q₀ θ₀ < Q₀ θ)
    (hunif : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ∃ θ ∈ Θ, ε ≤ |Q i ω θ - Q₀ θ|}) l (𝓝 0))
    (hmem : ∀ᶠ i in l, ∀ ω, θHat i ω ∈ Θ)
    (hslack : ∀ c : ℝ, 0 < c → Tendsto (fun i ↦ (P i).real {ω | c ≤ η_slack i ω}) l (𝓝 0))
    (hmin : ∀ᶠ i in l, ∀ ω, Q i ω (θHat i ω) ≤ Q i ω θ₀ + η_slack i ω)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (θHat i ω) θ₀}) l (𝓝 0) := by
  refine tendsto_prob_dist_of_approx_max_of_uniform
    (Q := fun i ω θ ↦ -Q i ω θ) (Q₀ := fun θ ↦ -Q₀ θ)
    hΘ hθ₀ hQ₀.neg (fun θ hθ hne ↦ neg_lt_neg (huniq θ hθ hne))
    (fun c hc ↦ ?_) hmem hslack (hmin.mono fun _ hi ω ↦ by linarith [hi ω]) hε
  have heq (i : ι) (ω : Ω i) (θ : Θ_space) : |-Q i ω θ - -Q₀ θ| = |Q i ω θ - Q₀ θ| := by
    rw [← abs_neg]
    ring_nf
  simp_rw [heq]
  exact hunif c hc

/-- Exact-minimizer consistency on compact sets under existential uniform convergence in
probability. -/
theorem tendsto_prob_dist_of_exists_uniform_of_unique_min
    {Θ : Set Θ_space} {Q : (i : ι) → Ω i → Θ_space → ℝ} {Q₀ : Θ_space → ℝ}
    {θ₀ : Θ_space} {θHat : (i : ι) → Ω i → Θ_space}
    (hΘ : IsCompact Θ) (hθ₀ : θ₀ ∈ Θ) (hQ₀ : ContinuousOn Q₀ Θ)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ → Q₀ θ₀ < Q₀ θ)
    (hunif : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ∃ θ ∈ Θ, ε ≤ |Q i ω θ - Q₀ θ|}) l (𝓝 0))
    (hmin : ∀ᶠ i in l, ∀ ω, θHat i ω ∈ Θ ∧ ∀ θ ∈ Θ, Q i ω (θHat i ω) ≤ Q i ω θ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (θHat i ω) θ₀}) l (𝓝 0) := by
  refine tendsto_prob_dist_of_approx_min_of_uniform (η_slack := fun _ _ ↦ 0)
    hΘ hθ₀ hQ₀ huniq hunif (hmin.mono fun _ hi ω ↦ (hi ω).1) (fun c hc ↦ ?_)
    (hmin.mono fun _ hi ω ↦ by simpa using (hi ω).2 θ₀ hθ₀) hε
  have hemp (i : ι) : {ω : Ω i | c ≤ (0 : ℝ)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hle ↦ not_lt_of_ge hle hc
  simp_rw [hemp, measureReal_empty]
  exact tendsto_const_nhds

/-- **Newey–McFadden approximate-minimizer consistency (`sSup` form)**: corollary of
`ProbabilityTheory.tendsto_prob_dist_of_approx_max_of_sSup` via `-Q` and `-Q₀`. -/
theorem tendsto_prob_dist_of_approx_min_of_sSup
    {Θ : Set Θ_space} {Q : (i : ι) → Ω i → Θ_space → ℝ} {Q₀ : Θ_space → ℝ}
    {θ₀ : Θ_space} {θHat : (i : ι) → Ω i → Θ_space} {η_slack : (i : ι) → Ω i → ℝ}
    (hΘ : IsCompact Θ) (hθ₀ : θ₀ ∈ Θ) (hQ₀ : ContinuousOn Q₀ Θ)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ → Q₀ θ₀ < Q₀ θ)
    (hbdd : ∀ᶠ i in l, ∀ ω, BddAbove ((fun θ ↦ |Q i ω θ - Q₀ θ|) '' Θ))
    (hunif : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ sSup ((fun θ ↦ |Q i ω θ - Q₀ θ|) '' Θ)}) l (𝓝 0))
    (hmem : ∀ᶠ i in l, ∀ ω, θHat i ω ∈ Θ)
    (hslack : ∀ c : ℝ, 0 < c → Tendsto (fun i ↦ (P i).real {ω | c ≤ η_slack i ω}) l (𝓝 0))
    (hmin : ∀ᶠ i in l, ∀ ω, Q i ω (θHat i ω) ≤ Q i ω θ₀ + η_slack i ω)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (θHat i ω) θ₀}) l (𝓝 0) := by
  have heq (i : ι) (ω : Ω i) :
      (fun θ ↦ |-Q i ω θ - -Q₀ θ|) = fun θ ↦ |Q i ω θ - Q₀ θ| := by
    ext θ
    rw [← abs_neg]
    ring_nf
  refine tendsto_prob_dist_of_approx_max_of_sSup
    (Q := fun i ω θ ↦ -Q i ω θ) (Q₀ := fun θ ↦ -Q₀ θ)
    hΘ hθ₀ hQ₀.neg (fun θ hθ hne ↦ neg_lt_neg (huniq θ hθ hne))
    (hbdd.mono fun i hi ω ↦ by rw [heq]; exact hi ω)
    (fun c hc ↦ by simpa only [heq] using hunif c hc)
    hmem hslack (hmin.mono fun _ hi ω ↦ by linarith [hi ω]) hε

/-- **Newey–McFadden exact-minimizer consistency (`sSup` form)**: exact minimizers on compact `Θ`
converge in probability to the strict unique minimizer `θ₀` of `Q₀`. -/
theorem tendsto_prob_dist_of_uniform_of_unique_min
    {Θ : Set Θ_space} {Q : (i : ι) → Ω i → Θ_space → ℝ} {Q₀ : Θ_space → ℝ}
    {θ₀ : Θ_space} {θHat : (i : ι) → Ω i → Θ_space}
    (hΘ : IsCompact Θ) (hθ₀ : θ₀ ∈ Θ) (hQ₀ : ContinuousOn Q₀ Θ)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ → Q₀ θ₀ < Q₀ θ)
    (hbdd : ∀ᶠ i in l, ∀ ω, BddAbove ((fun θ ↦ |Q i ω θ - Q₀ θ|) '' Θ))
    (hunif : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ sSup ((fun θ ↦ |Q i ω θ - Q₀ θ|) '' Θ)}) l (𝓝 0))
    (hmin : ∀ᶠ i in l, ∀ ω, θHat i ω ∈ Θ ∧ ∀ θ ∈ Θ, Q i ω (θHat i ω) ≤ Q i ω θ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (θHat i ω) θ₀}) l (𝓝 0) := by
  refine tendsto_prob_dist_of_approx_min_of_sSup (η_slack := fun _ _ ↦ 0)
    hΘ hθ₀ hQ₀ huniq hbdd hunif (hmin.mono fun _ hi ω ↦ (hi ω).1) (fun c hc ↦ ?_)
    (hmin.mono fun _ hi ω ↦ by simpa using (hi ω).2 θ₀ hθ₀) hε
  have hemp (i : ι) : {ω : Ω i | c ≤ (0 : ℝ)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hle ↦ not_lt_of_ge hle hc
  simp_rw [hemp, measureReal_empty]
  exact tendsto_const_nhds

/-- Sample-continuous specialization of
`ProbabilityTheory.tendsto_prob_dist_of_uniform_of_unique_min` when `Q i ω` is eventually
continuous on compact `Θ`. -/
theorem tendsto_prob_dist_of_continuousOn_sSup_of_unique_min
    {Θ : Set Θ_space} {Q : (i : ι) → Ω i → Θ_space → ℝ} {Q₀ : Θ_space → ℝ}
    {θ₀ : Θ_space} {θHat : (i : ι) → Ω i → Θ_space}
    (hΘ : IsCompact Θ) (hθ₀ : θ₀ ∈ Θ) (hQ₀ : ContinuousOn Q₀ Θ)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ → Q₀ θ₀ < Q₀ θ)
    (hQ_cont : ∀ᶠ i in l, ∀ ω, ContinuousOn (Q i ω) Θ)
    (hunif : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ sSup ((fun θ ↦ |Q i ω θ - Q₀ θ|) '' Θ)}) l (𝓝 0))
    (hmin : ∀ᶠ i in l, ∀ ω, θHat i ω ∈ Θ ∧ ∀ θ ∈ Θ, Q i ω (θHat i ω) ≤ Q i ω θ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (θHat i ω) θ₀}) l (𝓝 0) := by
  refine tendsto_prob_dist_of_uniform_of_unique_min hΘ hθ₀ hQ₀ huniq
    (hQ_cont.mono fun _ hi ω ↦ (hΘ.image_of_continuousOn ((hi ω).sub hQ₀).norm).bddAbove)
    hunif hmin hε

/-- Fixed-measure `TendstoInMeasure` specialization of approximate-maximizer consistency on a
compact set `Θ`. -/
theorem tendstoInMeasure_of_approx_max_of_uniform {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsFiniteMeasure P₀] {Θ : Set Θ_space}
    {Q : ι → Ω₀ → Θ_space → ℝ} {Q₀ : Θ_space → ℝ}
    {θ₀ : Θ_space} {θHat : ι → Ω₀ → Θ_space} {η_slack : ι → Ω₀ → ℝ}
    (hΘ : IsCompact Θ) (hθ₀ : θ₀ ∈ Θ) (hQ₀ : ContinuousOn Q₀ Θ)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ → Q₀ θ < Q₀ θ₀)
    (hunif : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ P₀.real {ω | ∃ θ ∈ Θ, ε ≤ |Q i ω θ - Q₀ θ|}) l (𝓝 0))
    (hmem : ∀ᶠ i in l, ∀ ω, θHat i ω ∈ Θ)
    (hslack : ∀ c : ℝ, 0 < c → Tendsto (fun i ↦ P₀.real {ω | c ≤ η_slack i ω}) l (𝓝 0))
    (hmax : ∀ᶠ i in l, ∀ ω, Q i ω θ₀ - η_slack i ω ≤ Q i ω (θHat i ω)) :
    TendstoInMeasure P₀ θHat l (fun _ ↦ θ₀) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  exact tendsto_prob_dist_of_approx_max_of_uniform (P := fun _ ↦ P₀)
    hΘ hθ₀ hQ₀ huniq hunif hmem hslack hmax hε

/-- Fixed-measure `TendstoInMeasure` specialization of exact-maximizer consistency on compact
`Θ`. -/
theorem tendstoInMeasure_of_unique_max_of_uniform {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsFiniteMeasure P₀] {Θ : Set Θ_space}
    {Q : ι → Ω₀ → Θ_space → ℝ} {Q₀ : Θ_space → ℝ}
    {θ₀ : Θ_space} {θHat : ι → Ω₀ → Θ_space}
    (hΘ : IsCompact Θ) (hθ₀ : θ₀ ∈ Θ) (hQ₀ : ContinuousOn Q₀ Θ)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ → Q₀ θ < Q₀ θ₀)
    (hunif : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ P₀.real {ω | ∃ θ ∈ Θ, ε ≤ |Q i ω θ - Q₀ θ|}) l (𝓝 0))
    (hmax : ∀ᶠ i in l, ∀ ω, θHat i ω ∈ Θ ∧ ∀ θ ∈ Θ, Q i ω θ ≤ Q i ω (θHat i ω)) :
    TendstoInMeasure P₀ θHat l (fun _ ↦ θ₀) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  exact tendsto_prob_dist_of_exists_uniform_of_unique_max (P := fun _ ↦ P₀)
    hΘ hθ₀ hQ₀ huniq hunif hmax hε

/-- Fixed-measure `TendstoInMeasure` specialization of exact-minimizer consistency on compact
`Θ`. -/
theorem tendstoInMeasure_of_unique_min_of_uniform {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsFiniteMeasure P₀] {Θ : Set Θ_space}
    {Q : ι → Ω₀ → Θ_space → ℝ} {Q₀ : Θ_space → ℝ}
    {θ₀ : Θ_space} {θHat : ι → Ω₀ → Θ_space}
    (hΘ : IsCompact Θ) (hθ₀ : θ₀ ∈ Θ) (hQ₀ : ContinuousOn Q₀ Θ)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ → Q₀ θ₀ < Q₀ θ)
    (hunif : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ P₀.real {ω | ∃ θ ∈ Θ, ε ≤ |Q i ω θ - Q₀ θ|}) l (𝓝 0))
    (hmin : ∀ᶠ i in l, ∀ ω, θHat i ω ∈ Θ ∧ ∀ θ ∈ Θ, Q i ω (θHat i ω) ≤ Q i ω θ) :
    TendstoInMeasure P₀ θHat l (fun _ ↦ θ₀) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  exact tendsto_prob_dist_of_exists_uniform_of_unique_min (P := fun _ ↦ P₀)
    hΘ hθ₀ hQ₀ huniq hunif hmin hε

end ExtremumConsistency


end ProbabilityTheory
