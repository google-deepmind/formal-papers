module

public import PaperLib.Statistics.Clustering.KMeans
public import PaperLib.Statistics.GoodnessOfFit.VarianceAccountedFor

import Mathlib.Tactic.Positivity

/-!
# Brier Score, Proper Scoring Calibration, Threshold Accuracy, and Paired Order Agreement

Finite-sample Brier score over `s : Finset ι`, strict properness and the Murphy
calibration--uncertainty decomposition for expected binary Brier scores, binary threshold
classification bridged to `ProbabilityTheory.classificationAccuracy` (including equal-accuracy
Brier separation and the $1/4$ error-rate bound), and paired-comparison order agreement with
deterministic and stochastic $50\%$ Option-1 baselines.

## Main declarations

- `Statistics.brierScore`, `Statistics.brierScore_le_one`, `Statistics.brierScore_eq_zero_iff`,
  `Statistics.brierScore_pos_iff`, `Statistics.brierScore_eq_residualSumSquares_div`: finite-sample
  Brier score, unit-interval bound, zero/positivity criteria, symmetry, bijection invariance, and
  bridge to `Statistics.residualSumSquares`.
- `Statistics.expectedBinaryBrier`, `Statistics.expectedBinaryBrier_eq_add_sq`,
  `Statistics.expectedBinaryBrier_self_le`, `Statistics.expectedBinaryBrier_eq_self_iff`,
  `Statistics.expectedBinaryBrier_strict_proper`, `Statistics.weightedExpectedBrier`,
  `Statistics.weightedExpectedBrier_eq_uncertainty_add_calibration`,
  `Statistics.weightedExpectedBrier_eq_self_iff`, `Statistics.weightedExpectedBrier_strict_proper`,
  `Statistics.brierScore_eq_weightedExpectedBrier_of_binary`: expected binary quadratic score,
  Murphy uncertainty--calibration decomposition, strict properness, and binary finite-sample link.
- `Statistics.thresholdPred`, `Statistics.classificationAccuracy_thresholdPred_eq`,
  `Statistics.classificationAccuracy_thresholdPred_congr`,
  `Statistics.classificationErrorRate_thresholdPred_half_le_four_mul_brierScore`,
  `Statistics.one_sub_four_mul_brierScore_le_classificationAccuracy_thresholdPred`: threshold
  classifier $\mathbf{1}\{p_i \ge \tau\}$, bridge to `ProbabilityTheory.classificationAccuracy`
  and `ProbabilityTheory.classificationErrorRate`, threshold invariance, and error-rate bound.
- `Statistics.orderAgreement`, `Statistics.orderAgreement_eq_classificationAccuracy`,
  `Statistics.orderAgreement_eq_one_iff`, `Statistics.orderAgreement_eq_zero_iff_disjoint`,
  `Statistics.pairedOptionOneRate`, `Statistics.pairedOptionOneRate_eq_average`,
  `Statistics.pairedOptionOneRate_eq_half_of_orderInvariant`, `Statistics.expectedOptionOneRate`,
  `Statistics.expectedOptionOneRate_eq_half_of_orderInvariant`,
  `Statistics.expectedOptionOneRate_eq_half_add_bias`: paired order agreement, bridge to
  `ProbabilityTheory.classificationAccuracy`, deterministic and stochastic $50\%$ Option-1
  baselines, and constant-bias shift identity.
- `Statistics.exists_nontrivial_brierScore_bounds`,
  `Statistics.exists_nontrivial_expectedBinaryBrier_strict_min`,
  `Statistics.exists_nontrivial_equal_accuracy_brier_separation`,
  `Statistics.exists_nontrivial_orderAgreement_zero_and_one`: `[Nontrivial]` witnesses on `Fin 2`
  and `ℝ`.

## References

* Jiewei Feng, Ken R. Duffy, Muriel Médard, *Leveraging Code Structure to Improve Soft Output
  for GRAND, GCD, OSD, and SCL*, arXiv:2503.16677 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Statistics

/-! ### Finite-Sample Brier Score -/

section FiniteBrierScore
variable {ι : Type*}

/-- Finite-sample Brier score $|s|^{-1} \sum_{i \in s} (y_i - p_i)^2$ of a forecast $p$ against
outcomes $y$ over a finite sample set $s$, returning $0$ when $s = \emptyset$ by totalized
division. -/
noncomputable def brierScore (s : Finset ι) (y p : ι → ℝ) : ℝ :=
  (∑ i ∈ s, (y i - p i) ^ 2) / (s.card : ℝ)

lemma brierScore_def (s : Finset ι) (y p : ι → ℝ) :
    brierScore s y p = (∑ i ∈ s, (y i - p i) ^ 2) / (s.card : ℝ) := rfl

@[simp, grind =]
lemma brierScore_empty (y p : ι → ℝ) : brierScore (∅ : Finset ι) y p = 0 := by simp [brierScore_def]

@[simp, grind =]
lemma brierScore_self (s : Finset ι) (y : ι → ℝ) : brierScore s y y = 0 := by simp [brierScore_def]

/-- Nonnegativity of `Statistics.brierScore`. -/
lemma brierScore_nonneg (s : Finset ι) (y p : ι → ℝ) : 0 ≤ brierScore s y p :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Symmetry of `Statistics.brierScore` in its outcome and forecast arguments. -/
lemma brierScore_symm (s : Finset ι) (y p : ι → ℝ) : brierScore s y p = brierScore s p y :=
  congrArg (· / (s.card : ℝ)) (Finset.sum_congr rfl fun _ _ ↦ by ring)

lemma brierScore_congr {s : Finset ι} {y₁ y₂ p₁ p₂ : ι → ℝ}
    (hy : ∀ i ∈ s, y₁ i = y₂ i) (hp : ∀ i ∈ s, p₁ i = p₂ i) :
    brierScore s y₁ p₁ = brierScore s y₂ p₂ :=
  congrArg (· / (s.card : ℝ)) (Finset.sum_congr rfl fun i hi ↦ by rw [hy i hi, hp i hi])

/-- Whenever all outcomes and forecasts lie in $[0, 1]$ on `s`,
`Statistics.brierScore s y p ≤ 1`. -/
theorem brierScore_le_one {s : Finset ι} {y p : ι → ℝ}
    (hy : ∀ i ∈ s, y i ∈ Set.Icc (0 : ℝ) 1) (hp : ∀ i ∈ s, p i ∈ Set.Icc (0 : ℝ) 1) :
    brierScore s y p ≤ 1 := by
  by_cases hs : s.card = 0
  · rw [Finset.card_eq_zero.mp hs, brierScore_empty]; norm_num
  · rw [brierScore_def, div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs))]
    calc ∑ i ∈ s, (y i - p i) ^ 2 ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum fun i hi ↦ by
          obtain ⟨hy0, hy1⟩ := hy i hi; obtain ⟨hp0, hp1⟩ := hp i hi; nlinarith
      _ = (s.card : ℝ) := by simp

/-- On any nonempty finite sample `s`, `Statistics.brierScore s y p = 0` holds if and only if
`y` and `p` agree pointwise on `s`. -/
theorem brierScore_eq_zero_iff {s : Finset ι} (hs : s.Nonempty) (y p : ι → ℝ) :
    brierScore s y p = 0 ↔ ∀ i ∈ s, y i = p i := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  rw [brierScore_def, div_eq_zero_iff, or_iff_left hcard,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  exact ⟨fun h i hi ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h i hi)),
    fun h i hi ↦ by rw [h i hi, sub_self, zero_pow two_ne_zero]⟩

/-- On any nonempty finite sample `s`, `0 < Statistics.brierScore s y p` holds if and only if
`y` and `p` disagree at some point of `s`. -/
theorem brierScore_pos_iff {s : Finset ι} (hs : s.Nonempty) (y p : ι → ℝ) :
    0 < brierScore s y p ↔ ∃ i ∈ s, y i ≠ p i := by
  constructor
  · intro hpos; by_contra h; push Not at h
    exact ne_of_gt hpos ((brierScore_eq_zero_iff hs y p).mpr h)
  · rintro ⟨i, hi, hne⟩
    exact lt_of_le_of_ne (brierScore_nonneg s y p) fun h0 ↦
      hne ((brierScore_eq_zero_iff hs y p).mp h0.symm i hi)

/-- Reindexing a sample set along an equivalence preserves `Statistics.brierScore`. -/
lemma brierScore_map_equiv {ι' : Type*} (e : ι' ≃ ι) (s : Finset ι') (y p : ι → ℝ) :
    brierScore (s.map e.toEmbedding) y p = brierScore s (y ∘ e) (p ∘ e) := by simp [brierScore_def]

/-- Reindexing along a bijection between finite index types preserves `Statistics.brierScore` on
`Finset.univ`. -/
lemma brierScore_comp_equiv {ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι) (y p : ι → ℝ) :
    brierScore Finset.univ (y ∘ e) (p ∘ e) = brierScore Finset.univ y p := by
  simp only [brierScore_def, Function.comp_apply, Finset.card_univ, Fintype.card_congr e]
  rw [e.sum_comp fun i ↦ (y i - p i) ^ 2]

/-- On a `[Fintype ι]`, `Statistics.brierScore Finset.univ y p` equals
`Statistics.residualSumSquares y p` divided by `Fintype.card ι`. -/
lemma brierScore_eq_residualSumSquares_div [Fintype ι] (y p : ι → ℝ) :
    brierScore Finset.univ y p = residualSumSquares y p / (Fintype.card ι : ℝ) := by
  rw [brierScore_def, residualSumSquares_def, Finset.card_univ]

end FiniteBrierScore

/-! ### Expected Binary Brier Score and Strict Properness -/

section ProperScoringRule

/-- Expected binary Brier score $q(1 - p)^2 + (1 - q)p^2$ of a predicted probability $p$ against
a Bernoulli outcome with true success probability $q$. -/
noncomputable def expectedBinaryBrier (q p : ℝ) : ℝ :=
  q * (1 - p) ^ 2 + (1 - q) * p ^ 2

lemma expectedBinaryBrier_def (q p : ℝ) :
    expectedBinaryBrier q p = q * (1 - p) ^ 2 + (1 - q) * p ^ 2 := rfl

@[simp, grind =]
lemma expectedBinaryBrier_self (q : ℝ) : expectedBinaryBrier q q = q * (1 - q) := by
  rw [expectedBinaryBrier_def]; ring

/-- Murphy calibration identity for the binary Brier score:
$q(1 - p)^2 + (1 - q)p^2 = q(1 - q) + (p - q)^2$. -/
theorem expectedBinaryBrier_eq_add_sq (q p : ℝ) :
    expectedBinaryBrier q p = q * (1 - q) + (p - q) ^ 2 := by
  rw [expectedBinaryBrier_def]; ring

/-- Nonnegativity of `Statistics.expectedBinaryBrier` for $q \in [0, 1]$. -/
lemma expectedBinaryBrier_nonneg {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (p : ℝ) :
    0 ≤ expectedBinaryBrier q p := by
  rw [expectedBinaryBrier_def]; have : 0 ≤ 1 - q := by linarith [hq.2]
  have := hq.1; positivity

/-- Unit upper bound `Statistics.expectedBinaryBrier q p ≤ 1` for $q, p \in [0, 1]$. -/
lemma expectedBinaryBrier_le_one {q p : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : expectedBinaryBrier q p ≤ 1 := by
  rw [expectedBinaryBrier_def]; obtain ⟨hq0, hq1⟩ := hq; obtain ⟨hp0, hp1⟩ := hp
  nlinarith [sq_nonneg p, sq_nonneg (1 - p)]

/-- The Bernoulli variance $q(1 - q) = \mathrm{expectedBinaryBrier}(q, q)$ is bounded by $1/4$. -/
lemma expectedBinaryBrier_self_le_quarter (q : ℝ) : expectedBinaryBrier q q ≤ 1 / 4 := by
  rw [expectedBinaryBrier_self]; nlinarith [sq_nonneg (q - 1 / 2)]

/-- Properness of the binary Brier score: for all $q, p \in \mathbb{R}$, truth-telling $p = q$
minimizes the expected binary Brier score. -/
theorem expectedBinaryBrier_self_le (q p : ℝ) :
    expectedBinaryBrier q q ≤ expectedBinaryBrier q p := by
  rw [expectedBinaryBrier_eq_add_sq q p, expectedBinaryBrier_self]
  linarith [sq_nonneg (p - q)]

/-- Strict properness characterization: `Statistics.expectedBinaryBrier q p` attains its minimum
`Statistics.expectedBinaryBrier q q` if and only if $p = q$. -/
theorem expectedBinaryBrier_eq_self_iff (q p : ℝ) :
    expectedBinaryBrier q p = expectedBinaryBrier q q ↔ p = q := by
  rw [expectedBinaryBrier_eq_add_sq q p, expectedBinaryBrier_self, add_eq_left, sq_eq_zero_iff,
    sub_eq_zero]

/-- Strict properness of the binary Brier score: any miscalibrated forecast $p \ne q$ incurs a
strictly larger expected binary Brier score than truth-telling $q$. -/
theorem expectedBinaryBrier_strict_proper {q p : ℝ} (hne : p ≠ q) :
    expectedBinaryBrier q q < expectedBinaryBrier q p :=
  lt_of_le_of_ne (expectedBinaryBrier_self_le q p)
    (Ne.symm (mt (expectedBinaryBrier_eq_self_iff q p).mp hne))

variable {ι : Type*}

/-- Weighted expected Brier score $\sum_{i \in s} \mu_i \bigl(q_i(1 - p_i)^2 + (1 - q_i)p_i^2\bigr)$
of a probability forecast $p$ under weights $\mu$ and true event probabilities $q$. -/
noncomputable def weightedExpectedBrier (s : Finset ι) (μ q p : ι → ℝ) : ℝ :=
  ∑ i ∈ s, μ i * expectedBinaryBrier (q i) (p i)

lemma weightedExpectedBrier_def (s : Finset ι) (μ q p : ι → ℝ) :
    weightedExpectedBrier s μ q p = ∑ i ∈ s, μ i * expectedBinaryBrier (q i) (p i) := rfl

@[simp, grind =]
lemma weightedExpectedBrier_empty (μ q p : ι → ℝ) :
    weightedExpectedBrier (∅ : Finset ι) μ q p = 0 := by simp [weightedExpectedBrier_def]

/-- Murphy uncertainty--calibration decomposition of `Statistics.weightedExpectedBrier`: the
expected score splits into irreducible Bernoulli uncertainty $\sum_{i \in s} \mu_i q_i (1 - q_i)$
plus the weighted calibration penalty $\sum_{i \in s} \mu_i (p_i - q_i)^2$. -/
theorem weightedExpectedBrier_eq_uncertainty_add_calibration (s : Finset ι) (μ q p : ι → ℝ) :
    weightedExpectedBrier s μ q p =
      weightedExpectedBrier s μ q q + ∑ i ∈ s, μ i * (p i - q i) ^ 2 := by
  simp only [weightedExpectedBrier_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [expectedBinaryBrier_eq_add_sq, expectedBinaryBrier_self, mul_add]

/-- Nonnegativity of `Statistics.weightedExpectedBrier` under nonnegative weights and true
probabilities in $[0, 1]$. -/
lemma weightedExpectedBrier_nonneg {s : Finset ι} {μ q : ι → ℝ} (p : ι → ℝ)
    (hμ : ∀ i ∈ s, 0 ≤ μ i) (hq : ∀ i ∈ s, q i ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ weightedExpectedBrier s μ q p :=
  Finset.sum_nonneg fun i hi ↦ mul_nonneg (hμ i hi) (expectedBinaryBrier_nonneg (hq i hi) _)

/-- Under a finite probability distribution $\mu$ on `s` and probabilities $q, p \in [0, 1]$,
`Statistics.weightedExpectedBrier s μ q p ≤ 1`. -/
theorem weightedExpectedBrier_le_one {s : Finset ι} {μ q p : ι → ℝ}
    (hμ : ∀ i ∈ s, 0 ≤ μ i) (hμ_sum : ∑ i ∈ s, μ i = 1)
    (hq : ∀ i ∈ s, q i ∈ Set.Icc (0 : ℝ) 1) (hp : ∀ i ∈ s, p i ∈ Set.Icc (0 : ℝ) 1) :
    weightedExpectedBrier s μ q p ≤ 1 := by
  rw [weightedExpectedBrier_def]
  calc ∑ i ∈ s, μ i * expectedBinaryBrier (q i) (p i) ≤ ∑ i ∈ s, μ i * 1 :=
        Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (expectedBinaryBrier_le_one (hq i hi) (hp i hi)) (hμ i hi)
    _ = 1 := by simp [hμ_sum]

/-- Under a finite probability distribution $\mu$ on `s`, the truth-telling expected Brier score
is bounded above by $1 / 4$. -/
theorem weightedExpectedBrier_self_le_quarter {s : Finset ι} {μ : ι → ℝ} (q : ι → ℝ)
    (hμ : ∀ i ∈ s, 0 ≤ μ i) (hμ_sum : ∑ i ∈ s, μ i = 1) :
    weightedExpectedBrier s μ q q ≤ 1 / 4 := by
  rw [weightedExpectedBrier_def]
  calc ∑ i ∈ s, μ i * expectedBinaryBrier (q i) (q i) ≤ ∑ i ∈ s, μ i * (1 / 4) :=
        Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (expectedBinaryBrier_self_le_quarter (q i)) (hμ i hi)
    _ = 1 / 4 := by rw [← Finset.sum_mul, hμ_sum, one_mul]

/-- Properness of `Statistics.weightedExpectedBrier` under any nonnegative weight function $\mu$. -/
theorem weightedExpectedBrier_self_le {s : Finset ι} {μ : ι → ℝ} (q p : ι → ℝ)
    (hμ : ∀ i ∈ s, 0 ≤ μ i) :
    weightedExpectedBrier s μ q q ≤ weightedExpectedBrier s μ q p := by
  rw [weightedExpectedBrier_eq_uncertainty_add_calibration s μ q p]
  linarith [Finset.sum_nonneg fun i hi ↦ mul_nonneg (hμ i hi) (sq_nonneg (p i - q i))]

/-- Strict properness characterization for `Statistics.weightedExpectedBrier`: under nonnegative
weights $\mu$, a forecast $p$ attains the minimum expected Brier score if and only if $p_i = q_i$
at every point $i \in s$ carrying positive weight $\mu_i > 0$. -/
theorem weightedExpectedBrier_eq_self_iff {s : Finset ι} {μ : ι → ℝ} (q p : ι → ℝ)
    (hμ : ∀ i ∈ s, 0 ≤ μ i) :
    weightedExpectedBrier s μ q p = weightedExpectedBrier s μ q q ↔
      ∀ i ∈ s, 0 < μ i → p i = q i := by
  rw [weightedExpectedBrier_eq_uncertainty_add_calibration s μ q p, add_eq_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun i hi ↦ mul_nonneg (hμ i hi) (sq_nonneg _))]
  constructor
  · intro h i hi hpos
    rcases mul_eq_zero.mp (h i hi) with h0 | hsq
    · exact absurd h0 (ne_of_gt hpos)
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h i hi
    rcases eq_or_lt_of_le (hμ i hi) with h0 | hpos
    · rw [← h0, zero_mul]
    · rw [h i hi hpos, sub_self, zero_pow two_ne_zero, mul_zero]

/-- Strict properness of `Statistics.weightedExpectedBrier`: if some positively weighted point
$i \in s$ has $p_i \ne q_i$, then $p$ incurs a strictly larger expected Brier score than $q$. -/
theorem weightedExpectedBrier_strict_proper {s : Finset ι} {μ : ι → ℝ} {q p : ι → ℝ}
    (hμ : ∀ i ∈ s, 0 ≤ μ i) (hne : ∃ i ∈ s, 0 < μ i ∧ p i ≠ q i) :
    weightedExpectedBrier s μ q q < weightedExpectedBrier s μ q p := by
  refine lt_of_le_of_ne (weightedExpectedBrier_self_le q p hμ) fun heq ↦ ?_
  obtain ⟨i, hi, hpos, hne'⟩ := hne
  exact hne' ((weightedExpectedBrier_eq_self_iff q p hμ).mp heq.symm i hi hpos)

/-- Exact bridge from finite-sample `Statistics.brierScore` to `Statistics.weightedExpectedBrier`
for binary outcomes $y_i \in \{0, 1\}$. -/
theorem brierScore_eq_weightedExpectedBrier_of_binary {s : Finset ι} {y : ι → ℝ} (p : ι → ℝ)
    (hy : ∀ i ∈ s, y i = 0 ∨ y i = 1) :
    brierScore s y p = weightedExpectedBrier s (fun _ ↦ (s.card : ℝ)⁻¹) y p := by
  rw [brierScore_def, weightedExpectedBrier_def, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ congrArg ((s.card : ℝ)⁻¹ * ·) ?_
  rw [expectedBinaryBrier_def]
  rcases hy i hi with h | h <;> rw [h] <;> ring

end ProperScoringRule

/-! ### Threshold Classifier and Classification Accuracy Bridge -/

section ThresholdClassifier
variable {ι : Type*}

/-- Binary threshold classifier $\mathbf{1}\{p_i \ge \tau\} \in \{0, 1\} \subset \mathbb{R}$
mapping probabilities $p_i \ge \tau$ to $1$ and $p_i < \tau$ to $0$. -/
noncomputable def thresholdPred (τ : ℝ) (p : ι → ℝ) (i : ι) : ℝ :=
  if τ ≤ p i then 1 else 0

lemma thresholdPred_def (τ : ℝ) (p : ι → ℝ) :
    thresholdPred τ p = fun i ↦ if τ ≤ p i then 1 else 0 := rfl

lemma thresholdPred_apply (τ : ℝ) (p : ι → ℝ) (i : ι) :
    thresholdPred τ p i = if τ ≤ p i then 1 else 0 := rfl

@[simp, grind =]
lemma thresholdPred_of_le {τ : ℝ} {p : ι → ℝ} {i : ι} (h : τ ≤ p i) :
    thresholdPred τ p i = 1 := by simp [thresholdPred_apply, h]

@[simp, grind =]
lemma thresholdPred_of_lt {τ : ℝ} {p : ι → ℝ} {i : ι} (h : p i < τ) :
    thresholdPred τ p i = 0 := by simp [thresholdPred_apply, not_le_of_gt h]

@[simp, grind =]
lemma thresholdPred_eq_one_iff (τ : ℝ) (p : ι → ℝ) (i : ι) :
    thresholdPred τ p i = 1 ↔ τ ≤ p i := by
  rw [thresholdPred_apply]; split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

@[simp, grind =]
lemma thresholdPred_eq_zero_iff (τ : ℝ) (p : ι → ℝ) (i : ι) :
    thresholdPred τ p i = 0 ↔ p i < τ := by
  rw [thresholdPred_apply]; split_ifs with h
  · exact iff_of_false one_ne_zero (not_lt_of_ge h)
  · exact iff_of_true rfl (lt_of_not_ge h)

lemma thresholdPred_mem_zero_one (τ : ℝ) (p : ι → ℝ) (i : ι) :
    thresholdPred τ p i = 0 ∨ thresholdPred τ p i = 1 :=
  (le_or_gt τ (p i)).elim (fun h ↦ Or.inr (thresholdPred_of_le h))
    (fun h ↦ Or.inl (thresholdPred_of_lt h))

lemma thresholdPred_mem_Icc (τ : ℝ) (p : ι → ℝ) (i : ι) :
    thresholdPred τ p i ∈ Set.Icc (0 : ℝ) 1 := by
  rcases thresholdPred_mem_zero_one τ p i with h | h <;> rw [h] <;> norm_num

lemma thresholdPred_eq_iff (τ : ℝ) (p₁ p₂ : ι → ℝ) (i : ι) :
    thresholdPred τ p₁ i = thresholdPred τ p₂ i ↔ (τ ≤ p₁ i ↔ τ ≤ p₂ i) := by
  rcases le_or_gt τ (p₁ i) with h₁ | h₁ <;> rcases le_or_gt τ (p₂ i) with h₂ | h₂
  · simp [h₁, h₂]
  · simp [h₁, h₂, not_le_of_gt h₂]
  · simp [h₁, h₂, not_le_of_gt h₁]
  · simp [h₁, h₂, not_le_of_gt h₁, not_le_of_gt h₂]

lemma thresholdPred_eq_iff_or (τ : ℝ) (p : ι → ℝ) (i : ι) (y : ℝ) :
    thresholdPred τ p i = y ↔ (τ ≤ p i ∧ y = 1) ∨ (p i < τ ∧ y = 0) := by
  rcases le_or_gt τ (p i) with h | h
  · simp [h, not_lt_of_ge h, eq_comm]
  · simp [h, not_le_of_gt h, eq_comm]

/-- Bridge from `Statistics.thresholdPred` to `ProbabilityTheory.classificationAccuracy`: the
empirical classification accuracy of the $\tau$-thresholded forecast equals the fraction of
samples satisfying $(p_i \ge \tau \land y_i = 1) \lor (p_i < \tau \land y_i = 0)$. -/
theorem classificationAccuracy_thresholdPred_eq (s : Finset ι) (τ : ℝ) (p y : ι → ℝ) :
    ProbabilityTheory.classificationAccuracy s (thresholdPred τ p) y =
      ((s.filter fun i ↦ (τ ≤ p i ∧ y i = 1) ∨ (p i < τ ∧ y i = 0)).card : ℝ) / (s.card : ℝ) := by
  rw [ProbabilityTheory.classificationAccuracy_apply]
  exact congrArg (fun t : Finset ι ↦ (t.card : ℝ) / (s.card : ℝ))
    (Finset.filter_congr fun i _ ↦ thresholdPred_eq_iff_or τ p i (y i))

/-- Invariance of threshold classification accuracy under any modification of predicted
probabilities that preserves the threshold decision $\tau \le p_i$ on `s`. -/
theorem classificationAccuracy_thresholdPred_congr {s : Finset ι} {τ : ℝ} {p₁ p₂ : ι → ℝ}
    (h : ∀ i ∈ s, τ ≤ p₁ i ↔ τ ≤ p₂ i) (y : ι → ℝ) :
    ProbabilityTheory.classificationAccuracy s (thresholdPred τ p₁) y =
      ProbabilityTheory.classificationAccuracy s (thresholdPred τ p₂) y := by
  rw [ProbabilityTheory.classificationAccuracy_apply,
    ProbabilityTheory.classificationAccuracy_apply]
  exact congrArg (fun t : Finset ι ↦ (t.card : ℝ) / (s.card : ℝ))
    (Finset.filter_congr fun i hi ↦ by rw [(thresholdPred_eq_iff τ p₁ p₂ i).mpr (h i hi)])

/-- Quadratic error-rate bound at threshold $1 / 2$: for binary outcomes $y_i \in \{0, 1\}$, every
misclassified observation contributes at least $(1/2)^2 = 1/4$ to the squared residual, so the
classification error rate is at most $4$ times the Brier score. -/
theorem classificationErrorRate_thresholdPred_half_le_four_mul_brierScore
    {s : Finset ι} {y : ι → ℝ} (p : ι → ℝ) (hy : ∀ i ∈ s, y i = 0 ∨ y i = 1) :
    ProbabilityTheory.classificationErrorRate s (thresholdPred (1 / 2) p) y ≤
      4 * brierScore s y p := by
  rw [ProbabilityTheory.classificationErrorRate_apply, brierScore_def, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub :
      ((s.filter fun i ↦ thresholdPred (1 / 2) p i ≠ y i).card : ℝ) ≤
        ∑ i ∈ s.filter (fun i ↦ thresholdPred (1 / 2) p i ≠ y i), 4 * (y i - p i) ^ 2 := by
    have hcard_eq :
        ((s.filter fun i ↦ thresholdPred (1 / 2) p i ≠ y i).card : ℝ) =
          ∑ _i ∈ s.filter (fun i ↦ thresholdPred (1 / 2) p i ≠ y i), (1 : ℝ) := by simp
    rw [hcard_eq]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    obtain ⟨his, hne⟩ := Finset.mem_filter.mp hi
    rcases hy i his with hy0 | hy1
    · have hge : 1 / 2 ≤ p i := by
        by_contra hlt; push Not at hlt; exact hne (by rw [thresholdPred_of_lt hlt, hy0])
      rw [hy0]; nlinarith
    · have hlt : p i < 1 / 2 := by
        by_contra hge; push Not at hge; exact hne (by rw [thresholdPred_of_le hge, hy1])
      rw [hy1]; nlinarith
  calc ((s.filter fun i ↦ thresholdPred (1 / 2) p i ≠ y i).card : ℝ) ≤
        ∑ i ∈ s.filter (fun i ↦ thresholdPred (1 / 2) p i ≠ y i), 4 * (y i - p i) ^ 2 := hsub
    _ ≤ ∑ i ∈ s, 4 * (y i - p i) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
    _ = 4 * ∑ i ∈ s, (y i - p i) ^ 2 := by rw [Finset.mul_sum]

/-- Lower bound on threshold-$1/2$ classification accuracy in terms of the Brier score for binary
outcomes on a nonempty finite sample: $1 - 4\,\mathrm{BS}(y, p) \le \mathrm{Acc}$. -/
theorem one_sub_four_mul_brierScore_le_classificationAccuracy_thresholdPred
    {s : Finset ι} (hs : s.Nonempty) {y : ι → ℝ} (p : ι → ℝ)
    (hy : ∀ i ∈ s, y i = 0 ∨ y i = 1) :
    1 - 4 * brierScore s y p ≤
      ProbabilityTheory.classificationAccuracy s (thresholdPred (1 / 2) p) y := by
  linarith [ProbabilityTheory.classificationAccuracy_add_classificationErrorRate
    hs (thresholdPred (1 / 2) p) y,
    classificationErrorRate_thresholdPred_half_le_four_mul_brierScore p hy]

end ThresholdClassifier

/-! ### Paired Comparison Order Agreement and 50% Option-1 Baseline -/

section PairedOrderAgreement
variable {ι α : Type*}

/-- Empirical order agreement rate $|\{i \in s : c_{\mathrm{fwd}}(i) = c_{\mathrm{rev}}(i)\}| /
|s|$ between choices made under forward and reversed item presentation orders, returning $0$ when
$s = \emptyset$ by totalized division. -/
noncomputable def orderAgreement (s : Finset ι) (cFwd cRev : ι → α) [DecidableEq α] : ℝ :=
  ((s.filter fun i ↦ cFwd i = cRev i).card : ℝ) / (s.card : ℝ)

lemma orderAgreement_def (s : Finset ι) (cFwd cRev : ι → α) [DecidableEq α] :
    orderAgreement s cFwd cRev =
      ((s.filter fun i ↦ cFwd i = cRev i).card : ℝ) / (s.card : ℝ) := rfl

/-- Bridge from `Statistics.orderAgreement` to `ProbabilityTheory.classificationAccuracy`. -/
lemma orderAgreement_eq_classificationAccuracy [DecidableEq α] (s : Finset ι) (cFwd cRev : ι → α) :
    orderAgreement s cFwd cRev = ProbabilityTheory.classificationAccuracy s cFwd cRev := by
  rw [orderAgreement_def, ProbabilityTheory.classificationAccuracy_apply]

@[simp, grind =]
lemma orderAgreement_empty [DecidableEq α] (cFwd cRev : ι → α) :
    orderAgreement (∅ : Finset ι) cFwd cRev = 0 := by simp [orderAgreement_def]

lemma orderAgreement_symm [DecidableEq α] (s : Finset ι) (cFwd cRev : ι → α) :
    orderAgreement s cFwd cRev = orderAgreement s cRev cFwd :=
  congrArg (fun t : Finset ι ↦ (t.card : ℝ) / (s.card : ℝ))
    (Finset.filter_congr fun _ _ ↦ eq_comm)

/-- Nonnegativity of `Statistics.orderAgreement`. -/
lemma orderAgreement_nonneg [DecidableEq α] (s : Finset ι) (cFwd cRev : ι → α) :
    0 ≤ orderAgreement s cFwd cRev :=
  orderAgreement_eq_classificationAccuracy s cFwd cRev ▸
    ProbabilityTheory.classificationAccuracy_nonneg s cFwd cRev

/-- Upper bound `Statistics.orderAgreement s cFwd cRev ≤ 1`. -/
lemma orderAgreement_le_one [DecidableEq α] (s : Finset ι) (cFwd cRev : ι → α) :
    orderAgreement s cFwd cRev ≤ 1 :=
  orderAgreement_eq_classificationAccuracy s cFwd cRev ▸
    ProbabilityTheory.classificationAccuracy_le_one s cFwd cRev

/-- On any nonempty finite sample `s`, `Statistics.orderAgreement` equals $1$ if and only if
forward and reversed choices agree on every pair in `s`. -/
theorem orderAgreement_eq_one_iff [DecidableEq α] {s : Finset ι} (hs : s.Nonempty)
    (cFwd cRev : ι → α) :
    orderAgreement s cFwd cRev = 1 ↔ ∀ i ∈ s, cFwd i = cRev i :=
  orderAgreement_eq_classificationAccuracy s cFwd cRev ▸
    ProbabilityTheory.classificationAccuracy_eq_one_iff hs cFwd cRev

/-- On any nonempty sample `s`, an order-invariant judge attains `orderAgreement = 1`. -/
@[simp]
lemma orderAgreement_self [DecidableEq α] {s : Finset ι} (hs : s.Nonempty) (c : ι → α) :
    orderAgreement s c c = 1 := (orderAgreement_eq_one_iff hs c c).mpr fun _ _ ↦ rfl

/-- `Statistics.orderAgreement` equals $0$ if and only if forward and reversed choices disagree on
every pair in `s` (for instance, under purely positional always-first or always-second selection
between distinct options). -/
theorem orderAgreement_eq_zero_iff_disjoint [DecidableEq α] (s : Finset ι) (cFwd cRev : ι → α) :
    orderAgreement s cFwd cRev = 0 ↔ ∀ i ∈ s, cFwd i ≠ cRev i := by
  by_cases hs : s.card = 0
  · obtain rfl : s = ∅ := Finset.card_eq_zero.mp hs; simp
  · have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs
    rw [orderAgreement_def, div_eq_zero_iff, or_iff_left hcard, Nat.cast_eq_zero,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- Empirical rate at which the first-presented option ("Option 1") is selected across all
$2 |s|$ ordered presentations `s ×ˢ Finset.univ` (`true` presenting `(left i, right i)` and
`false` presenting `(right i, left i)`), returning $0$ when $s = \emptyset$ by totalized
division. -/
noncomputable def pairedOptionOneRate [DecidableEq α] (s : Finset ι)
    (left right cFwd cRev : ι → α) : ℝ :=
  (((s ×ˢ (Finset.univ : Finset Bool)).filter fun p ↦
    if p.2 then cFwd p.1 = left p.1 else cRev p.1 = right p.1).card : ℝ) /
      ((s ×ˢ (Finset.univ : Finset Bool)).card : ℝ)

lemma pairedOptionOneRate_def [DecidableEq α] (s : Finset ι) (left right cFwd cRev : ι → α) :
    pairedOptionOneRate s left right cFwd cRev =
      (((s ×ˢ (Finset.univ : Finset Bool)).filter fun p ↦
        if p.2 then cFwd p.1 = left p.1 else cRev p.1 = right p.1).card : ℝ) /
          ((s ×ˢ (Finset.univ : Finset Bool)).card : ℝ) := rfl

@[simp, grind =]
lemma pairedOptionOneRate_empty [DecidableEq α] (left right cFwd cRev : ι → α) :
    pairedOptionOneRate (∅ : Finset ι) left right cFwd cRev = 0 := by simp [pairedOptionOneRate_def]

private lemma card_filter_product_bool (s : Finset ι) (P Q : ι → Prop)
    [DecidablePred P] [DecidablePred Q] :
    ((s ×ˢ (Finset.univ : Finset Bool)).filter fun p ↦ if p.2 then P p.1 else Q p.1).card =
      (s.filter P).card + (s.filter Q).card := by
  rw [Finset.card_filter, Finset.sum_product_right, Fintype.sum_bool]; simp [Finset.sum_boole]

/-- Exact decomposition of `Statistics.pairedOptionOneRate` as the arithmetic mean of the forward
and reversed Option-1 selection rates expressed via `ProbabilityTheory.classificationAccuracy`. -/
theorem pairedOptionOneRate_eq_average [DecidableEq α] (s : Finset ι)
    (left right cFwd cRev : ι → α) :
    pairedOptionOneRate s left right cFwd cRev =
      (ProbabilityTheory.classificationAccuracy s cFwd left +
        ProbabilityTheory.classificationAccuracy s cRev right) / 2 := by
  rw [pairedOptionOneRate_def,
    card_filter_product_bool s (fun i ↦ cFwd i = left i) (fun i ↦ cRev i = right i),
    ProbabilityTheory.classificationAccuracy_apply,
    ProbabilityTheory.classificationAccuracy_apply, Finset.card_product,
    Finset.card_univ, Fintype.card_bool, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

lemma pairedOptionOneRate_nonneg [DecidableEq α] (s : Finset ι) (left right cFwd cRev : ι → α) :
    0 ≤ pairedOptionOneRate s left right cFwd cRev := by
  rw [pairedOptionOneRate_eq_average]
  linarith [ProbabilityTheory.classificationAccuracy_nonneg s cFwd left,
    ProbabilityTheory.classificationAccuracy_nonneg s cRev right]

lemma pairedOptionOneRate_le_one [DecidableEq α] (s : Finset ι) (left right cFwd cRev : ι → α) :
    pairedOptionOneRate s left right cFwd cRev ≤ 1 := by
  rw [pairedOptionOneRate_eq_average]
  linarith [ProbabilityTheory.classificationAccuracy_le_one s cFwd left,
    ProbabilityTheory.classificationAccuracy_le_one s cRev right]

/-- Always selecting the first-presented option attains `Statistics.pairedOptionOneRate = 1` on any
nonempty finite sample. -/
theorem pairedOptionOneRate_eq_one_of_alwaysFirst {s : Finset ι} (hs : s.Nonempty)
    {left right cFwd cRev : ι → α} [DecidableEq α]
    (hfwd : ∀ i ∈ s, cFwd i = left i) (hrev : ∀ i ∈ s, cRev i = right i) :
    pairedOptionOneRate s left right cFwd cRev = 1 := by
  rw [pairedOptionOneRate_eq_average,
    (ProbabilityTheory.classificationAccuracy_eq_one_iff hs cFwd left).mpr hfwd,
    (ProbabilityTheory.classificationAccuracy_eq_one_iff hs cRev right).mpr hrev]
  norm_num

/-- Always selecting the second-presented option between distinct options attains
`Statistics.pairedOptionOneRate = 0`. -/
theorem pairedOptionOneRate_eq_zero_of_alwaysSecond {s : Finset ι}
    {left right cFwd cRev : ι → α} [DecidableEq α]
    (hdiff : ∀ i ∈ s, left i ≠ right i)
    (hfwd : ∀ i ∈ s, cFwd i = right i) (hrev : ∀ i ∈ s, cRev i = left i) :
    pairedOptionOneRate s left right cFwd cRev = 0 := by
  rw [pairedOptionOneRate_eq_average, ← orderAgreement_eq_classificationAccuracy,
    ← orderAgreement_eq_classificationAccuracy,
    (orderAgreement_eq_zero_iff_disjoint s cFwd left).mpr fun i hi ↦ by
      rw [hfwd i hi]; exact (hdiff i hi).symm,
    (orderAgreement_eq_zero_iff_disjoint s cRev right).mpr fun i hi ↦ by
      rw [hrev i hi]; exact hdiff i hi]
  norm_num

/-- Deterministic $50\%$ Option-1 baseline theorem: on any nonempty set of pairs with distinct
options `left i ≠ right i`, any order-invariant binary choice (`cFwd i = cRev i ∈ {left i,
right i}`) selects Option 1 on exactly half of the $2 |s|$ ordered presentations. -/
theorem pairedOptionOneRate_eq_half_of_orderInvariant {s : Finset ι} (hs : s.Nonempty)
    {left right cFwd cRev : ι → α} [DecidableEq α]
    (hdiff : ∀ i ∈ s, left i ≠ right i)
    (hmem : ∀ i ∈ s, cFwd i = left i ∨ cFwd i = right i)
    (hinv : ∀ i ∈ s, cFwd i = cRev i) :
    pairedOptionOneRate s left right cFwd cRev = 1 / 2 := by
  rw [pairedOptionOneRate_eq_average, ProbabilityTheory.classificationAccuracy_apply,
    ProbabilityTheory.classificationAccuracy_apply]
  have hrev :
      (s.filter fun i ↦ cRev i = right i) = s.filter fun i ↦ ¬ (cFwd i = left i) := by
    refine Finset.filter_congr fun i hi ↦ ?_
    rw [← hinv i hi]
    rcases hmem i hi with hL | hR
    · simp [hL, hdiff i hi]
    · simp [hR, (hdiff i hi).symm]
  have hsum :
      (s.filter fun i ↦ cFwd i = left i).card + (s.filter fun i ↦ cRev i = right i).card =
        s.card := by
    rw [hrev]; exact Finset.card_filter_add_card_filter_not (fun i ↦ cFwd i = left i)
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  rw [← add_div, ← Nat.cast_add, hsum, div_self hcard]

/-- Boolean specialization of the deterministic $50\%$ Option-1 baseline: for any order-invariant
indicator `choice : ι → Bool` on a nonempty sample `s`, Option 1 is selected at exact rate
$1 / 2$ across forward `(true, false)` and reversed `(false, true)` presentations. -/
theorem pairedOptionOneRate_bool_eq_half {s : Finset ι} (hs : s.Nonempty) (choice : ι → Bool) :
    pairedOptionOneRate s (fun _ ↦ true) (fun _ ↦ false) choice choice = 1 / 2 :=
  pairedOptionOneRate_eq_half_of_orderInvariant hs (fun _ _ ↦ by decide)
    (fun i _ ↦ by cases h : choice i <;> simp) (fun _ _ ↦ rfl)

/-- Expected Option-1 selection rate $(2 |s|)^{-1} \sum_{i \in s} (p_{\mathrm{fwd}}(i) +
p_{\mathrm{rev}}(i))$ across forward and reversed presentations of pairs in `s`, returning $0$
when $s = \emptyset$ by totalized division. -/
noncomputable def expectedOptionOneRate (s : Finset ι) (pFwd pRev : ι → ℝ) : ℝ :=
  (∑ i ∈ s, (pFwd i + pRev i)) / (2 * (s.card : ℝ))

lemma expectedOptionOneRate_def (s : Finset ι) (pFwd pRev : ι → ℝ) :
    expectedOptionOneRate s pFwd pRev =
      (∑ i ∈ s, (pFwd i + pRev i)) / (2 * (s.card : ℝ)) := rfl

@[simp, grind =]
lemma expectedOptionOneRate_empty (pFwd pRev : ι → ℝ) :
    expectedOptionOneRate (∅ : Finset ι) pFwd pRev = 0 := by simp [expectedOptionOneRate_def]

lemma expectedOptionOneRate_nonneg {s : Finset ι} {pFwd pRev : ι → ℝ}
    (hfwd : ∀ i ∈ s, 0 ≤ pFwd i) (hrev : ∀ i ∈ s, 0 ≤ pRev i) :
    0 ≤ expectedOptionOneRate s pFwd pRev :=
  div_nonneg (Finset.sum_nonneg fun i hi ↦ add_nonneg (hfwd i hi) (hrev i hi)) (by positivity)

lemma expectedOptionOneRate_le_one {s : Finset ι} {pFwd pRev : ι → ℝ}
    (hfwd : ∀ i ∈ s, pFwd i ≤ 1) (hrev : ∀ i ∈ s, pRev i ≤ 1) :
    expectedOptionOneRate s pFwd pRev ≤ 1 := by
  by_cases hs : s.card = 0
  · rw [Finset.card_eq_zero.mp hs, expectedOptionOneRate_empty]; norm_num
  · have hpos : (0 : ℝ) < 2 * (s.card : ℝ) := by
      have : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs); linarith
    rw [expectedOptionOneRate_def, div_le_one hpos]
    calc ∑ i ∈ s, (pFwd i + pRev i) ≤ ∑ _i ∈ s, (2 : ℝ) :=
          Finset.sum_le_sum fun i hi ↦ by linarith [hfwd i hi, hrev i hi]
      _ = 2 * (s.card : ℝ) := by simp [mul_comm]

/-- Exact bridge from deterministic `Statistics.pairedOptionOneRate` to
`Statistics.expectedOptionOneRate` with indicator probabilities. -/
theorem pairedOptionOneRate_eq_expectedOptionOneRate (s : Finset ι)
    (left right cFwd cRev : ι → α) [DecidableEq α] :
    pairedOptionOneRate s left right cFwd cRev =
      expectedOptionOneRate s
        (fun i ↦ if cFwd i = left i then 1 else 0)
        (fun i ↦ if cRev i = right i then 1 else 0) := by
  rw [pairedOptionOneRate_eq_average, ProbabilityTheory.classificationAccuracy_apply,
    ProbabilityTheory.classificationAccuracy_apply, expectedOptionOneRate_def,
    Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
  ring

/-- Order-independent stochastic $50\%$ Option-1 baseline: whenever the forward and reversed
Option-1 probabilities sum to $1$ on every pair in a nonempty finite sample `s`, the expected
Option-1 rate across all $2 |s|$ ordered presentations equals $1 / 2$. -/
theorem expectedOptionOneRate_eq_half_of_orderInvariant {s : Finset ι} (hs : s.Nonempty)
    {pFwd pRev : ι → ℝ} (hinv : ∀ i ∈ s, pFwd i + pRev i = 1) :
    expectedOptionOneRate s pFwd pRev = 1 / 2 := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  rw [expectedOptionOneRate_def, Finset.sum_congr rfl hinv, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  field_simp [hcard]

/-- Order-independent stochastic $50\%$ Option-1 baseline in explicit complementary form
$p_{\mathrm{fwd}}(i) = q_i$, $p_{\mathrm{rev}}(i) = 1 - q_i$. -/
theorem expectedOptionOneRate_sub_one {s : Finset ι} (hs : s.Nonempty) (q : ι → ℝ) :
    expectedOptionOneRate s q (fun i ↦ 1 - q i) = 1 / 2 :=
  expectedOptionOneRate_eq_half_of_orderInvariant hs fun _ _ ↦ by ring

/-- Constant positional bias shift: if forward and reversed Option-1 probabilities satisfy
$p_{\mathrm{fwd}}(i) + p_{\mathrm{rev}}(i) = 1 + 2\delta$ on every pair in a nonempty finite
sample `s`, then the expected Option-1 rate equals $1 / 2 + \delta$. -/
theorem expectedOptionOneRate_eq_half_add_bias {s : Finset ι} (hs : s.Nonempty)
    {pFwd pRev : ι → ℝ} {δ : ℝ} (hbias : ∀ i ∈ s, pFwd i + pRev i = 1 + 2 * δ) :
    expectedOptionOneRate s pFwd pRev = 1 / 2 + δ := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  rw [expectedOptionOneRate_def, Finset.sum_congr rfl hbias, Finset.sum_const, nsmul_eq_mul]
  field_simp [hcard]

end PairedOrderAgreement

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Nontrivial witness on `Fin 2` demonstrating sharpness of `0 ≤ brierScore ≤ 1` with binary
outcomes and forecasts attaining $0$, an interior value $1 / 4 \in (0, 1)$, and $1$. -/
theorem exists_nontrivial_brierScore_bounds :
    ∃ y p₀ p₁ p₂ : Fin 2 → ℝ,
      (∀ i, y i = 0 ∨ y i = 1) ∧
      (∀ i, p₀ i ∈ Set.Icc (0 : ℝ) 1 ∧ p₁ i ∈ Set.Icc (0 : ℝ) 1 ∧ p₂ i ∈ Set.Icc (0 : ℝ) 1) ∧
      brierScore Finset.univ y p₀ = 0 ∧
      0 < brierScore Finset.univ y p₁ ∧ brierScore Finset.univ y p₁ < 1 ∧
      brierScore Finset.univ y p₂ = 1 := by
  refine ⟨![0, 1], ![0, 1], ![1 / 2, 1 / 2], ![1, 0], fun i ↦ by fin_cases i <;> simp,
    fun i ↦ by fin_cases i <;> norm_num, brierScore_self _ _, ?_, ?_, ?_⟩ <;>
    (rw [brierScore_def, Fin.sum_univ_two]; norm_num)

/-- Nontrivial interior witness for strict properness of `Statistics.expectedBinaryBrier`. -/
theorem exists_nontrivial_expectedBinaryBrier_strict_min :
    ∃ q p : ℝ, q ∈ Set.Ioo (0 : ℝ) 1 ∧ p ∈ Set.Ioo (0 : ℝ) 1 ∧ p ≠ q ∧
      expectedBinaryBrier q q < expectedBinaryBrier q p :=
  ⟨1 / 4, 3 / 4, by norm_num, by norm_num, by norm_num,
    expectedBinaryBrier_strict_proper (by norm_num)⟩

/-- Equal-accuracy Brier separation witness on `Fin 2`: two probability forecasts `p₁`, `p₂` in
$[0, 1]$ induce the exact same $1 / 2$-threshold classification predictions and identical
`ProbabilityTheory.classificationAccuracy`, yet have strictly different `Statistics.brierScore`. -/
theorem exists_nontrivial_equal_accuracy_brier_separation :
    ∃ y p₁ p₂ : Fin 2 → ℝ,
      (∀ i, y i = 0 ∨ y i = 1) ∧
      (∀ i, p₁ i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, p₂ i ∈ Set.Icc (0 : ℝ) 1) ∧
      thresholdPred (1 / 2) p₁ = thresholdPred (1 / 2) p₂ ∧
      ProbabilityTheory.classificationAccuracy Finset.univ (thresholdPred (1 / 2) p₁) y =
        ProbabilityTheory.classificationAccuracy Finset.univ (thresholdPred (1 / 2) p₂) y ∧
      brierScore Finset.univ y p₁ < brierScore Finset.univ y p₂ := by
  let y : Fin 2 → ℝ := ![0, 1]
  let p₁ : Fin 2 → ℝ := ![1 / 10, 9 / 10]
  let p₂ : Fin 2 → ℝ := ![2 / 5, 3 / 5]
  have hthr : thresholdPred (1 / 2) p₁ = thresholdPred (1 / 2) p₂ := by
    ext i; fin_cases i
    · rw [thresholdPred_of_lt (by norm_num [p₁]), thresholdPred_of_lt (by norm_num [p₂])]
    · rw [thresholdPred_of_le (by norm_num [p₁]), thresholdPred_of_le (by norm_num [p₂])]
  refine ⟨y, p₁, p₂, fun i ↦ by fin_cases i <;> simp [y],
    fun i ↦ by fin_cases i <;> norm_num [p₁], fun i ↦ by fin_cases i <;> norm_num [p₂],
    hthr, by rw [hthr], ?_⟩
  rw [brierScore_def, brierScore_def, Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num [y, p₁, p₂]

/-- Nontrivial witness on `Fin 2` exhibiting both extreme `Statistics.orderAgreement` values
($1$ for an order-invariant judge attaining the $1 / 2$ Option-1 baseline, and $0$ for an
always-first positional judge attaining Option-1 rate $1$). -/
theorem exists_nontrivial_orderAgreement_zero_and_one :
    ∃ (left right cInv : Fin 2 → Bool),
      (∀ i, left i ≠ right i) ∧
      orderAgreement Finset.univ cInv cInv = 1 ∧
      pairedOptionOneRate Finset.univ left right cInv cInv = 1 / 2 ∧
      orderAgreement Finset.univ left right = 0 ∧
      pairedOptionOneRate Finset.univ left right left right = 1 := by
  let left : Fin 2 → Bool := fun _ ↦ true
  let right : Fin 2 → Bool := fun _ ↦ false
  let cInv : Fin 2 → Bool := ![true, false]
  refine ⟨left, right, cInv, fun _ ↦ by decide, orderAgreement_self Finset.univ_nonempty _,
    pairedOptionOneRate_bool_eq_half Finset.univ_nonempty cInv, ?_, ?_⟩
  · exact (orderAgreement_eq_zero_iff_disjoint Finset.univ left right).mpr fun _ _ ↦ by decide
  · exact pairedOptionOneRate_eq_one_of_alwaysFirst Finset.univ_nonempty
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

end Witnesses

end Statistics
