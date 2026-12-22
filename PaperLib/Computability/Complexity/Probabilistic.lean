module

public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Probabilistic Complexity Classes, Las Vegas Derandomization, and Amplification

This module formalizes the core complexity-theoretic amplification and derandomization theorems
for probabilistic decision algorithms over arbitrary probability spaces `(Ω, μ)` and their
countable i.i.d. product spaces `(ℕ → Ω, Measure.infinitePi (fun _ ↦ μ))`:

1. **Probabilistic algorithm interface**: `ProbAlg X Ω Y`, strict and expected polynomial running
   time (`RunsInStrictPolyTime`, `RunsInExpectedPolyTime`), error-bound predicates
   (`HasErrorBound`, `IsZeroErrorFor`, `IsAEZeroErrorFor`, `IsAtlanticCityFor`,
   `IsMonteCarloFor`), and nontrivial contrast witnesses.
2. **Strict Las Vegas derandomization**: any strict polynomial-time zero-error algorithm yields a
   deterministic polynomial-time decider by fixing a single random tape (both pointwise on any
   nonempty tape space and almost-everywhere on any countable input space).
3. **Black-box Markov truncation and Binomial Chernoff majority voting**: any expected-polynomial-
   time algorithm with inverse-polynomial bias `1 / 2 - 1 / q(|x|)` converts via `truncateProbAlg`
   and `majorityVoteAlg` into a strict polynomial-time Atlantic City algorithm with error
   probability at most `2 ^ (-(|x| + 2))`.
4. **Weak probabilistic amplification**: any expected-polynomial-time algorithm separating `x ∉ L`
   (acceptance `≤ α x`) from `x ∈ L` (acceptance `≥ α x + 1 / q(|x|)`) converts via
   `truncateProbAlg` and `thresholdMeanAlg` (Chebyshev empirical thresholding) into a strict
   polynomial-time Atlantic City algorithm; when `α = 0`, `orAmplifyAlg` yields a strict
   polynomial-time Monte Carlo algorithm with error probability at most `2 ^ (-(|x| + 1))`.

## Main declarations

- `Computability.ProbAlg`, `Computability.ProbAlg.errorSet`,
  `Computability.ProbAlg.mem_errorSet_iff`, `Computability.ProbAlg.errorSet_of_mem`,
  `Computability.ProbAlg.errorSet_of_notMem`, `Computability.ProbAlg.measurableSet_errorSet`,
  `Computability.RunsInStrictPolyTime`, `Computability.RunsInExpectedPolyTime`,
  `Computability.RunsInStrictPolyTime.runsInExpectedPolyTime`, `Computability.HasErrorBound`,
  `Computability.IsZeroErrorFor`, `Computability.IsAEZeroErrorFor`,
  `Computability.IsZeroErrorFor.isAEZeroErrorFor`, `Computability.IsAtlanticCityFor`,
  `Computability.IsMonteCarloFor`, `Computability.exists_probAlg_class_witness`.
- `Computability.deterministic_poly_time_of_strict_zeroError`,
  `Computability.deterministic_poly_time_of_ae_zeroError`.
- `Computability.truncateProbAlg`, `Computability.truncateProbAlg_time_le`,
  `Computability.measurable_truncateProbAlg_out`, `Computability.truncateProbAlg_errorSet_subset`,
  `Computability.measure_truncateProbAlg_timeout_le`.
- `Computability.majorityVoteAlg`, `Computability.majorityVoteAlg_errorSet_subset`,
  `Computability.measure_infinitePi_binomial_ge_le`,
  `Computability.atlantic_city_expected_poly_time_to_strict_poly_time`.
- `Computability.thresholdMeanAlg`, `Computability.measure_infinitePi_bernoulli_dev_le`,
  `Computability.atlantic_city_of_weak_probabilistic`.
- `Computability.orAmplifyAlg`, `Computability.measure_infinitePi_or_fail_le`,
  `Computability.monte_carlo_of_weak_one_sided_probabilistic`.

## References

* Ke Shi, Chao Xu, *Almost optimum $\ell$-covering of $\mathbb{Z}_n$*, arXiv:2207.05017 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Computability

/-! ### Section 1: Probabilistic algorithms, complexity predicates, and Las Vegas derandomization -/

section ProbabilisticAlgorithms

variable {X Ω Y : Type*}

/-- A probabilistic algorithm with input type `X`, random tape space `Ω`, and output type `Y`,
packaged as its output function and step-count (running-time) function. -/
@[ext]
structure ProbAlg (X Ω Y : Type*) where
  /-- Output produced on input `x` and random tape `ω`. -/
  out : X → Ω → Y
  /-- Running time (step count) on input `x` and random tape `ω`. -/
  time : X → Ω → ℕ

/-- The error event of a Boolean probabilistic algorithm `A` on input `x` relative to a language
`L ⊆ X`: the set of random tapes `ω` where `A.out x ω = true` disagrees with `x ∈ L`. -/
def ProbAlg.errorSet (A : ProbAlg X Ω Bool) (L : Set X) (x : X) : Set Ω :=
  {ω | ¬ (A.out x ω = true ↔ x ∈ L)}

/-- Membership characterization for `ProbAlg.errorSet`. -/
@[simp]
theorem ProbAlg.mem_errorSet_iff (A : ProbAlg X Ω Bool) (L : Set X) (x : X) (ω : Ω) :
    ω ∈ A.errorSet L x ↔ ¬ (A.out x ω = true ↔ x ∈ L) := Iff.rfl

/-- For `x ∈ L`, `A.errorSet L x` is the event that `A` outputs `false`. -/
theorem ProbAlg.errorSet_of_mem (A : ProbAlg X Ω Bool) {L : Set X} {x : X} (hx : x ∈ L) :
    A.errorSet L x = {ω | A.out x ω = false} := by
  ext ω
  simp [ProbAlg.errorSet, hx]

/-- For `x ∉ L`, `A.errorSet L x` is the event that `A` outputs `true`. -/
theorem ProbAlg.errorSet_of_notMem (A : ProbAlg X Ω Bool) {L : Set X} {x : X} (hx : x ∉ L) :
    A.errorSet L x = {ω | A.out x ω = true} := by
  ext ω
  simp [ProbAlg.errorSet, hx]

/-- The error event `A.errorSet L x` is measurable whenever `A.out x` is measurable. -/
theorem ProbAlg.measurableSet_errorSet [MeasurableSpace Ω] (A : ProbAlg X Ω Bool) (L : Set X)
    (x : X) (hmeas : Measurable (A.out x)) : MeasurableSet (A.errorSet L x) := by
  by_cases hx : x ∈ L
  · rw [A.errorSet_of_mem hx]
    exact hmeas (measurableSet_singleton false)
  · rw [A.errorSet_of_notMem hx]
    exact hmeas (measurableSet_singleton true)

/-- A probabilistic algorithm runs in strict (worst-case) polynomial time with respect to input
size `size : X → ℕ` if a single polynomial bounds `A.time x ω` uniformly over all `x` and `ω`. -/
def RunsInStrictPolyTime (size : X → ℕ) (A : ProbAlg X Ω Y) : Prop :=
  ∃ p : Polynomial ℕ, ∀ x ω, A.time x ω ≤ p.eval (size x)

/-- Definitional unfolding of `RunsInStrictPolyTime`. -/
theorem runsInStrictPolyTime_def (size : X → ℕ) (A : ProbAlg X Ω Y) :
    RunsInStrictPolyTime size A ↔ ∃ p : Polynomial ℕ, ∀ x ω, A.time x ω ≤ p.eval (size x) :=
  Iff.rfl

/-- A probabilistic algorithm runs in expected polynomial time under `μ` if a polynomial bounds
the Lebesgue integral of `A.time x` on every input `x`. -/
def RunsInExpectedPolyTime [MeasurableSpace Ω] (μ : Measure Ω) (size : X → ℕ)
    (A : ProbAlg X Ω Y) : Prop :=
  ∃ p : Polynomial ℕ, ∀ x, ∫⁻ ω, (A.time x ω : ℝ≥0∞) ∂μ ≤ ((p.eval (size x) : ℕ) : ℝ≥0∞)

/-- Definitional unfolding of `RunsInExpectedPolyTime`. -/
theorem runsInExpectedPolyTime_def [MeasurableSpace Ω] (μ : Measure Ω) (size : X → ℕ)
    (A : ProbAlg X Ω Y) :
    RunsInExpectedPolyTime μ size A ↔
      ∃ p : Polynomial ℕ, ∀ x, ∫⁻ ω, (A.time x ω : ℝ≥0∞) ∂μ ≤ ((p.eval (size x) : ℕ) : ℝ≥0∞) :=
  Iff.rfl

/-- Strict polynomial running time implies expected polynomial running time under any probability
measure. -/
theorem RunsInStrictPolyTime.runsInExpectedPolyTime [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {size : X → ℕ} {A : ProbAlg X Ω Y}
    (h : RunsInStrictPolyTime size A) : RunsInExpectedPolyTime μ size A := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, fun x ↦ ?_⟩
  calc ∫⁻ ω, (A.time x ω : ℝ≥0∞) ∂μ
      ≤ ∫⁻ _, ((p.eval (size x) : ℕ) : ℝ≥0∞) ∂μ := lintegral_mono fun ω ↦ by exact_mod_cast hp x ω
    _ = ((p.eval (size x) : ℕ) : ℝ≥0∞) := by simp

/-- Error-probability bound: on every input `x`, `A` disagrees with `L` with probability at most
`ε x`. -/
def HasErrorBound [MeasurableSpace Ω] (μ : Measure Ω) (L : Set X) (ε : X → ℝ)
    (A : ProbAlg X Ω Bool) : Prop :=
  ∀ x, μ (A.errorSet L x) ≤ ENNReal.ofReal (ε x)

/-- Definitional unfolding of `HasErrorBound`. -/
theorem hasErrorBound_def [MeasurableSpace Ω] (μ : Measure Ω) (L : Set X) (ε : X → ℝ)
    (A : ProbAlg X Ω Bool) :
    HasErrorBound μ L ε A ↔ ∀ x, μ (A.errorSet L x) ≤ ENNReal.ofReal (ε x) := Iff.rfl

/-- Pointwise zero-error correctness (strict Las Vegas): `A` decides `L` on every random tape. -/
def IsZeroErrorFor (L : Set X) (A : ProbAlg X Ω Bool) : Prop :=
  ∀ x ω, A.out x ω = true ↔ x ∈ L

/-- Definitional unfolding of `IsZeroErrorFor`. -/
theorem isZeroErrorFor_def (L : Set X) (A : ProbAlg X Ω Bool) :
    IsZeroErrorFor L A ↔ ∀ x ω, A.out x ω = true ↔ x ∈ L := Iff.rfl

/-- Almost-everywhere zero-error correctness: on every input `x`, `A` errs with probability `0`. -/
def IsAEZeroErrorFor [MeasurableSpace Ω] (μ : Measure Ω) (L : Set X)
    (A : ProbAlg X Ω Bool) : Prop :=
  ∀ x, μ (A.errorSet L x) = 0

/-- Definitional unfolding of `IsAEZeroErrorFor`. -/
theorem isAEZeroErrorFor_def [MeasurableSpace Ω] (μ : Measure Ω) (L : Set X)
    (A : ProbAlg X Ω Bool) :
    IsAEZeroErrorFor μ L A ↔ ∀ x, μ (A.errorSet L x) = 0 := Iff.rfl

/-- Pointwise zero-error correctness implies almost-everywhere zero-error correctness. -/
theorem IsZeroErrorFor.isAEZeroErrorFor [MeasurableSpace Ω] (μ : Measure Ω) {L : Set X}
    {A : ProbAlg X Ω Bool} (h : IsZeroErrorFor L A) : IsAEZeroErrorFor μ L A := by
  intro x
  have hemp : A.errorSet L x = ∅ := by
    ext ω
    simp [ProbAlg.errorSet, h x ω]
  simp [hemp]

/-- Atlantic City (bounded two-sided error) decision algorithm for `L`: error probability at most
`1 / 4` (equivalently, success probability at least `3 / 4`) on every input. -/
def IsAtlanticCityFor [MeasurableSpace Ω] (μ : Measure Ω) (L : Set X)
    (A : ProbAlg X Ω Bool) : Prop :=
  HasErrorBound μ L (fun _ ↦ (1 : ℝ) / 4) A

/-- Definitional unfolding of `IsAtlanticCityFor`. -/
theorem isAtlanticCityFor_def [MeasurableSpace Ω] (μ : Measure Ω) (L : Set X)
    (A : ProbAlg X Ω Bool) :
    IsAtlanticCityFor μ L A ↔ ∀ x, μ (A.errorSet L x) ≤ ENNReal.ofReal ((1 : ℝ) / 4) := Iff.rfl

/-- Monte Carlo (one-sided error) decision algorithm for `L`: zero false-positive probability on
`x ∉ L`, and false-negative probability at most `1 / 2` on `x ∈ L`. -/
def IsMonteCarloFor [MeasurableSpace Ω] (μ : Measure Ω) (L : Set X)
    (A : ProbAlg X Ω Bool) : Prop :=
  (∀ x, x ∉ L → μ {ω | A.out x ω = true} = 0) ∧
  ∀ x, x ∈ L → μ {ω | A.out x ω = false} ≤ ENNReal.ofReal ((1 : ℝ) / 2)

/-- Definitional unfolding of `IsMonteCarloFor`. -/
theorem isMonteCarloFor_def [MeasurableSpace Ω] (μ : Measure Ω) (L : Set X)
    (A : ProbAlg X Ω Bool) :
    IsMonteCarloFor μ L A ↔
      (∀ x, x ∉ L → μ {ω | A.out x ω = true} = 0) ∧
      ∀ x, x ∈ L → μ {ω | A.out x ω = false} ≤ ENNReal.ofReal ((1 : ℝ) / 2) := Iff.rfl

/-- Strict Las Vegas derandomization (pointwise): for any strict polynomial-time zero-error
algorithm `A`, fixing any single random tape `ω₀ : Ω` yields a deterministic decider
`fun x ↦ A.out x ω₀` for `L` with worst-case polynomial running time
`A.time x ω₀ ≤ p.eval (size x)`. -/
theorem deterministic_poly_time_of_strict_zeroError {size : X → ℕ} {L : Set X}
    {A : ProbAlg X Ω Bool} (hzero : IsZeroErrorFor L A) (htime : RunsInStrictPolyTime size A)
    (ω₀ : Ω) :
    ∃ p : Polynomial ℕ,
      (∀ x, A.out x ω₀ = true ↔ x ∈ L) ∧ (∀ x, A.time x ω₀ ≤ p.eval (size x)) := by
  obtain ⟨p, hp⟩ := htime
  exact ⟨p, fun x ↦ hzero x ω₀, fun x ↦ hp x ω₀⟩

/-- Strict Las Vegas derandomization (almost-everywhere on countable inputs): if `X` is countable
and `A` errs with probability `0` on every input while running in strict polynomial time, then a
single fixed random tape `ω₀` decides `L` deterministically in polynomial time for all `x : X`. -/
theorem deterministic_poly_time_of_ae_zeroError [MeasurableSpace Ω] [Countable X]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {size : X → ℕ} {L : Set X} {A : ProbAlg X Ω Bool}
    (hae : IsAEZeroErrorFor μ L A) (htime : RunsInStrictPolyTime size A) :
    ∃ (ω₀ : Ω) (p : Polynomial ℕ),
      (∀ x, A.out x ω₀ = true ↔ x ∈ L) ∧ (∀ x, A.time x ω₀ ≤ p.eval (size x)) := by
  obtain ⟨p, hp⟩ := htime
  have hnull : μ (⋃ x : X, A.errorSet L x) = 0 := measure_iUnion_null hae
  have hne : (⋃ x : X, A.errorSet L x)ᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    have h1 : (1 : ℝ≥0∞) = 0 := by
      calc (1 : ℝ≥0∞) = μ Set.univ := (measure_univ (μ := μ)).symm
        _ = μ (⋃ x : X, A.errorSet L x) := by rw [hemp]
        _ = 0 := hnull
    exact one_ne_zero h1
  obtain ⟨ω₀, hω₀⟩ := hne
  refine ⟨ω₀, p, fun x ↦ ?_, fun x ↦ hp x ω₀⟩
  have hx : ω₀ ∉ A.errorSet L x := fun hmem ↦ hω₀ (Set.mem_iUnion.mpr ⟨x, hmem⟩)
  simpa [ProbAlg.errorSet] using hx

/-- Nontrivial contrast witnesses for `IsZeroErrorFor`, `IsAtlanticCityFor`, and
`IsMonteCarloFor`: on any probability space, the constant `false` algorithm decides `∅` with zero
error, while for a nonempty language it fails `IsAtlanticCityFor` and `IsMonteCarloFor`. -/
theorem exists_probAlg_class_witness [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [Nonempty X] :
    (∃ (L : Set X) (A : ProbAlg X Ω Bool),
      IsZeroErrorFor L A ∧ IsAtlanticCityFor μ L A ∧ IsMonteCarloFor μ L A) ∧
    (∃ (L : Set X) (A : ProbAlg X Ω Bool),
      ¬ IsAtlanticCityFor μ L A ∧ ¬ IsMonteCarloFor μ L A) := by
  let A₀ : ProbAlg X Ω Bool := ⟨fun _ _ ↦ false, fun _ _ ↦ 0⟩
  constructor
  · refine ⟨∅, A₀, fun _ _ ↦ by simp [A₀], fun x ↦ ?_, fun x _ ↦ ?_, fun _ h ↦ h.elim⟩
    · have hemp : A₀.errorSet ∅ x = ∅ := by ext ω; simp [A₀]
      simp [hemp]
    · simp [A₀]
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    refine ⟨Set.univ, A₀, ?_, ?_⟩
    · intro hac
      have h1 := hac x₀
      have huniv : A₀.errorSet Set.univ x₀ = Set.univ := by ext ω; simp [A₀]
      rw [huniv, measure_univ] at h1
      have hlt : ENNReal.ofReal ((1 : ℝ) / 4) < 1 := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
      exact not_lt_of_ge h1 hlt
    · intro hmc
      have h1 := hmc.2 x₀ (Set.mem_univ x₀)
      have huniv : {ω : Ω | A₀.out x₀ ω = false} = Set.univ := by ext ω; simp [A₀]
      rw [huniv, measure_univ] at h1
      have hlt : ENNReal.ofReal ((1 : ℝ) / 2) < 1 := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
      exact not_lt_of_ge h1 hlt

end ProbabilisticAlgorithms

/-! ### Section 2: Black-box Markov truncation and Binomial Chernoff majority amplification -/

section TruncationAndChernoff

variable {X Ω : Type*}

/-- Black-box Markov truncation: executes `A` on `(x, ω)` with a hard step cutoff `T x`, returning
the default bit `d` whenever `A.time x ω > T x`. -/
def truncateProbAlg (A : ProbAlg X Ω Bool) (T : X → ℕ) (d : Bool) : ProbAlg X Ω Bool where
  out x ω := if A.time x ω ≤ T x then A.out x ω else d
  time x ω := min (A.time x ω) (T x)

/-- Definitional output equation for `truncateProbAlg`. -/
@[simp]
theorem truncateProbAlg_out (A : ProbAlg X Ω Bool) (T : X → ℕ) (d : Bool) (x : X) (ω : Ω) :
    (truncateProbAlg A T d).out x ω = if A.time x ω ≤ T x then A.out x ω else d := rfl

/-- Definitional time equation for `truncateProbAlg`. -/
@[simp]
theorem truncateProbAlg_time (A : ProbAlg X Ω Bool) (T : X → ℕ) (d : Bool) (x : X) (ω : Ω) :
    (truncateProbAlg A T d).time x ω = min (A.time x ω) (T x) := rfl

/-- `truncateProbAlg` strictly respects the step cutoff `T x`. -/
theorem truncateProbAlg_time_le (A : ProbAlg X Ω Bool) (T : X → ℕ) (d : Bool) (x : X) (ω : Ω) :
    (truncateProbAlg A T d).time x ω ≤ T x := Nat.min_le_right _ _

/-- Measurability of the output of `truncateProbAlg`. -/
theorem measurable_truncateProbAlg_out [MeasurableSpace Ω] (A : ProbAlg X Ω Bool) (T : X → ℕ)
    (d : Bool) (x : X) (hout : Measurable (A.out x)) (htime : Measurable (A.time x)) :
    Measurable ((truncateProbAlg A T d).out x) :=
  Measurable.ite (htime (measurableSet_Iic (a := T x))) hout measurable_const

/-- The error set of `truncateProbAlg` is contained in the union of `A`'s error set and the
timeout event `{ω | T x < A.time x ω}`. -/
theorem truncateProbAlg_errorSet_subset (A : ProbAlg X Ω Bool) (T : X → ℕ) (d : Bool)
    (L : Set X) (x : X) :
    (truncateProbAlg A T d).errorSet L x ⊆ A.errorSet L x ∪ {ω | T x < A.time x ω} := by
  intro ω hω
  by_cases hle : A.time x ω ≤ T x
  · left
    simpa [ProbAlg.errorSet, hle] using hω
  · exact Or.inr (Nat.lt_of_not_ge hle)

/-- Markov bound on the timeout probability of `truncateProbAlg`. -/
theorem measure_truncateProbAlg_timeout_le [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ProbAlg X Ω Bool) (T : X → ℕ) (x : X) (htime : Measurable (A.time x)) :
    μ {ω | T x < A.time x ω} ≤
      (∫⁻ ω, (A.time x ω : ℝ≥0∞) ∂μ) / ((T x + 1 : ℕ) : ℝ≥0∞) := by
  have hsub : {ω | T x < A.time x ω} ⊆ {ω | ((T x + 1 : ℕ) : ℝ≥0∞) ≤ (A.time x ω : ℝ≥0∞)} := by
    intro ω hω
    exact_mod_cast Nat.succ_le_of_lt hω
  have hmarkov := mul_meas_ge_le_lintegral
    (μ := μ) (f := fun ω ↦ (A.time x ω : ℝ≥0∞))
    (measurable_from_top.comp htime) ((T x + 1 : ℕ) : ℝ≥0∞)
  have hpos : ((T x + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have htop : ((T x + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc μ {ω | T x < A.time x ω}
      ≤ μ {ω | ((T x + 1 : ℕ) : ℝ≥0∞) ≤ (A.time x ω : ℝ≥0∞)} := measure_mono hsub
    _ ≤ (∫⁻ ω, (A.time x ω : ℝ≥0∞) ∂μ) / ((T x + 1 : ℕ) : ℝ≥0∞) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl htop), mul_comm]
        exact hmarkov

private lemma measure_timeout_le_inv_mul [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ProbAlg X Ω Bool) (x : X) {d b c : ℕ} (hd : 1 ≤ d) (hc : 1 ≤ c)
    (htime : Measurable (A.time x)) (hexp : ∫⁻ ω, (A.time x ω : ℝ≥0∞) ∂μ ≤ (b : ℝ≥0∞)) :
    μ {ω | d * b * c < A.time x ω} ≤ ENNReal.ofReal (1 / ((d : ℝ) * (c : ℝ))) := by
  have hmk := measure_truncateProbAlg_timeout_le μ A (fun _ ↦ d * b * c) x htime
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hdiv_le : (b : ℝ≥0∞) / ((d * b * c + 1 : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal (1 / ((d : ℝ) * (c : ℝ))) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul hd_pos.le, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    have hpos1 : ((d * b * c + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have htop1 : ((d * b * c + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hpos2 : (d : ℝ≥0∞) * (c : ℝ≥0∞) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
    have htop2 : (d : ℝ≥0∞) * (c : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
    rw [ENNReal.div_le_iff_le_mul (Or.inl hpos1) (Or.inl htop1), one_div, mul_comm,
      ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hpos2) (Or.inl htop2)]
    have hnat : b * (d * c) ≤ d * b * c + 1 := by
      have : b * (d * c) = d * b * c := by ring
      omega
    exact_mod_cast hnat
  exact le_trans hmk (le_trans (ENNReal.div_le_div_right hexp _) hdiv_le)

/-- Black-box majority vote over `2 * m x` independent runs of `B` using the first `2 * m x`
coordinates of an infinite random tape `ω : ℕ → Ω`. -/
def majorityVoteAlg (B : ProbAlg X Ω Bool) (m : X → ℕ) : ProbAlg X (ℕ → Ω) Bool where
  out x ω :=
    decide (m x < ((Finset.range (2 * m x)).filter (fun i ↦ B.out x (ω i) = true)).card)
  time x ω := ∑ i ∈ Finset.range (2 * m x), B.time x (ω i)

/-- Definitional output equation for `majorityVoteAlg`. -/
@[simp]
theorem majorityVoteAlg_out (B : ProbAlg X Ω Bool) (m : X → ℕ) (x : X) (ω : ℕ → Ω) :
    (majorityVoteAlg B m).out x ω =
      decide (m x < ((Finset.range (2 * m x)).filter (fun i ↦ B.out x (ω i) = true)).card) := rfl

/-- Definitional time equation for `majorityVoteAlg`. -/
@[simp]
theorem majorityVoteAlg_time (B : ProbAlg X Ω Bool) (m : X → ℕ) (x : X) (ω : ℕ → Ω) :
    (majorityVoteAlg B m).time x ω = ∑ i ∈ Finset.range (2 * m x), B.time x (ω i) := rfl

/-- Whenever `majorityVoteAlg B m` errs on input `x`, at least `m x` of the `2 * m x` independent
runs err. -/
theorem majorityVoteAlg_errorSet_subset (B : ProbAlg X Ω Bool) (m : X → ℕ) (L : Set X) (x : X)
    [DecidablePred fun ω ↦ ω ∈ B.errorSet L x] :
    (majorityVoteAlg B m).errorSet L x ⊆
      {ω : ℕ → Ω |
        m x ≤ ((Finset.range (2 * m x)).filter (fun i ↦ ω i ∈ B.errorSet L x)).card} := by
  intro ω hω
  by_cases hx : x ∈ L
  · have hfalse : ¬ (m x <
        ((Finset.range (2 * m x)).filter (fun i ↦ B.out x (ω i) = true)).card) := by
      simpa [ProbAlg.errorSet, hx] using hω
    have hcomp := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * m x))
      (p := fun i ↦ B.out x (ω i) = true)
    have hEq : (Finset.range (2 * m x)).filter (fun i ↦ ω i ∈ B.errorSet L x) =
        (Finset.range (2 * m x)).filter (fun i ↦ ¬ B.out x (ω i) = true) := by
      ext i
      simp [hx]
    rw [Set.mem_ofPred_eq, hEq]
    simp only [Finset.card_range] at hcomp
    omega
  · have htrue : m x <
        ((Finset.range (2 * m x)).filter (fun i ↦ B.out x (ω i) = true)).card := by
      simpa [ProbAlg.errorSet, hx] using hω
    have hEq : (Finset.range (2 * m x)).filter (fun i ↦ ω i ∈ B.errorSet L x) =
        (Finset.range (2 * m x)).filter (fun i ↦ B.out x (ω i) = true) := by
      ext i
      simp [hx]
    rw [Set.mem_ofPred_eq, hEq]
    omega

private lemma pi_binomial_ge_le [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {S : Set Ω} [DecidablePred (· ∈ S)] (hS : MeasurableSet S) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδhalf : δ < 1 / 2) (hμS : μ S ≤ ENNReal.ofReal δ) {m : ℕ} (hm : 1 ≤ m) :
    let I := Finset.range (2 * m)
    Measure.pi (fun _ : I ↦ μ)
      {v : I → Ω | m ≤ (Finset.univ.filter (fun i : I ↦ v i ∈ S)).card} ≤
      ENNReal.ofReal (Real.exp (-(1 - 2 * δ) ^ 2 * (m : ℝ))) := by
  intro I
  set ν : Measure (I → Ω) := Measure.pi (fun _ : I ↦ μ)
  set E : Set (I → Ω) := {v : I → Ω | m ≤ (Finset.univ.filter (fun i : I ↦ v i ∈ S)).card}
  set p : ℝ := (μ S).toReal
  have hp_nonneg : 0 ≤ p := ENNReal.toReal_nonneg
  have hp_le_δ : p ≤ δ := ENNReal.toReal_le_of_le_ofReal hδ0 hμS
  by_cases hp0 : p = 0
  · have hμS0 : μ S = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hp0 |>.resolve_right (measure_ne_top μ S)
    have hsub : E ⊆ ⋃ i : I, {v : I → Ω | v i ∈ S} := by
      intro v hv
      have hpos_card : 0 < (Finset.univ.filter (fun i : I ↦ v i ∈ S)).card :=
        lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hv
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos_card
      exact Set.mem_iUnion.mpr ⟨i, (Finset.mem_filter.mp hi).2⟩
    have hzero : ν E = 0 := by
      refine le_antisymm ?_ zero_le
      calc ν E ≤ ν (⋃ i : I, {v : I → Ω | v i ∈ S}) := measure_mono hsub
        _ ≤ ∑' i : I, ν {v : I → Ω | v i ∈ S} := measure_iUnion_le _
        _ = 0 := by
            rw [tsum_eq_zero_iff]
            intro i
            have hcyl : {v : I → Ω | v i ∈ S} =
                Set.univ.pi (fun j : I ↦ if j = i then S else Set.univ) := by
              ext v
              simp
            rw [hcyl, Measure.pi_pi]
            refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
            simp [hμS0]
    rw [hzero]
    exact zero_le
  · have hp_pos : 0 < p := lt_of_le_of_ne hp_nonneg (Ne.symm hp0)
    have hp_half : p < 1 / 2 := lt_of_le_of_lt hp_le_δ hδhalf
    set r : ℝ := (1 - p) / p
    have hr_gt_one : 1 < r := by
      rw [one_lt_div hp_pos]
      linarith
    have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt_one
    let f : Ω → ℝ := fun x ↦ if x ∈ S then r else 1
    let F : (I → Ω) → ℝ := fun v ↦ ∏ i : I, f (v i)
    have hf_meas : Measurable f := Measurable.ite hS measurable_const measurable_const
    have hF_meas : Measurable F :=
      Finset.measurable_prod _ fun i _ ↦ hf_meas.comp (measurable_pi_apply i)
    have hF_nonneg : ∀ v, 0 ≤ F v := fun v ↦
      Finset.prod_nonneg fun i _ ↦ by
        dsimp only [f]
        split_ifs <;> linarith
    have hF_bound : ∀ v, ‖F v‖ ≤ r ^ (2 * m) := by
      intro v
      rw [Real.norm_of_nonneg (hF_nonneg v)]
      calc ∏ i : I, f (v i)
          ≤ ∏ _i : I, r := by
            gcongr with i _
            dsimp only [f]; split_ifs <;> linarith
        _ = r ^ (2 * m) := by simp [I]
    have hF_int : Integrable F ν :=
      Integrable.of_bound hF_meas.aestronglyMeasurable (r ^ (2 * m))
        (Filter.Eventually.of_forall hF_bound)
    have hf_int_eq : ∫ x, f x ∂μ = 2 * (1 - p) := by
      have hdecomp : ∀ x, f x = S.indicator (fun _ ↦ r) x + Sᶜ.indicator (fun _ ↦ (1 : ℝ)) x := by
        intro x
        by_cases hx : x ∈ S <;> simp [f, hx]
      simp_rw [hdecomp]
      rw [integral_add ((integrable_const r).indicator hS)
          ((integrable_const (1 : ℝ)).indicator hS.compl),
        integral_indicator_const r hS, integral_indicator_const (1 : ℝ) hS.compl,
        smul_eq_mul, smul_eq_mul, mul_one]
      have hcompl : μ.real Sᶜ = 1 - p := by
        rw [measureReal_def, measure_compl hS (measure_ne_top μ S), measure_univ,
          ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
      rw [measureReal_def, hcompl]
      change p * ((1 - p) / p) + (1 - p) = 2 * (1 - p)
      field_simp [hp_pos.ne']
      ring
    have hF_int_eq : ∫ v, F v ∂ν = (2 * (1 - p)) ^ (2 * m) := by
      have hprod := MeasureTheory.integral_fintype_prod_eq_pow (ι := I) (μ := μ) f
      simpa [ν, F, hf_int_eq, I] using hprod
    have hsub : E ⊆ {v : I → Ω | r ^ m ≤ F v} := by
      intro v hv
      have hF_eq : F v = r ^ (Finset.univ.filter (fun i : I ↦ v i ∈ S)).card := by
        dsimp only [F, f]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : I ↦ v i ∈ S)]
        have h1 : ∏ i ∈ Finset.univ.filter (fun i : I ↦ v i ∈ S),
            (if v i ∈ S then r else 1) =
            r ^ (Finset.univ.filter (fun i : I ↦ v i ∈ S)).card := by
          rw [Finset.prod_congr rfl (fun i hi ↦ ite_eq_left_iff.mpr fun h ↦
              (h (Finset.mem_filter.mp hi).2).elim), Finset.prod_const]
        have h2 : ∏ i ∈ Finset.univ.filter (fun i : I ↦ ¬ v i ∈ S),
            (if v i ∈ S then r else 1) = 1 := by
          rw [Finset.prod_congr rfl (fun i hi ↦ ite_eq_right_iff.mpr fun h ↦
              ((Finset.mem_filter.mp hi).2 h).elim), Finset.prod_const_one]
        rw [h1, h2, mul_one]
      rw [Set.mem_ofPred_eq, hF_eq]
      exact pow_le_pow_right₀ hr_gt_one.le hv
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hF_nonneg)
      hF_int (r ^ m)
    rw [hF_int_eq] at hmarkov
    have hνE_real : (ν E).toReal ≤ (4 * p * (1 - p)) ^ m := by
      have hmono : ν.real E ≤ ν.real {v : I → Ω | r ^ m ≤ F v} := measureReal_mono hsub
      have hstep : r ^ m * ν.real E ≤ (2 * (1 - p)) ^ (2 * m) :=
        le_trans (mul_le_mul_of_nonneg_left hmono (pow_nonneg hr_pos.le m)) hmarkov
      have hdiv : ν.real E ≤ (2 * (1 - p)) ^ (2 * m) / r ^ m :=
        (le_div_iff₀' (pow_pos hr_pos m)).mpr hstep
      rw [measureReal_def] at hdiv
      refine le_trans hdiv (le_of_eq ?_)
      rw [pow_mul, ← div_pow]
      congr 1
      dsimp only [r]
      field_simp [hp_pos.ne', (show 1 - p ≠ 0 by linarith)]
      ring
    have hquad_mono : 4 * p * (1 - p) ≤ 4 * δ * (1 - δ) := by nlinarith
    have hquad_eq : 4 * δ * (1 - δ) = 1 - (1 - 2 * δ) ^ 2 := by ring
    have hquad_nonneg : 0 ≤ 4 * p * (1 - p) := by nlinarith
    have hexp_step : (4 * p * (1 - p)) ^ m ≤ Real.exp (-(1 - 2 * δ) ^ 2 * (m : ℝ)) := by
      calc (4 * p * (1 - p)) ^ m
          ≤ (1 - (1 - 2 * δ) ^ 2) ^ m := by
            rw [← hquad_eq]
            exact pow_le_pow_left₀ hquad_nonneg hquad_mono m
        _ ≤ (Real.exp (-(1 - 2 * δ) ^ 2)) ^ m := by
            refine pow_le_pow_left₀ (by nlinarith) ?_ m
            linarith [Real.add_one_le_exp (-(1 - 2 * δ) ^ 2)]
        _ = Real.exp (-(1 - 2 * δ) ^ 2 * (m : ℝ)) := by
            rw [← Real.exp_natCast_mul, mul_comm]
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν E)]
    exact ENNReal.ofReal_le_ofReal (le_trans hνE_real hexp_step)

/-- Binomial Chernoff tail bound on the countable i.i.d. product space
`Measure.infinitePi (fun _ : ℕ ↦ μ)`: if a measurable event `S` has probability at most `δ < 1/2`,
then the probability that at least `m` of the first `2 * m` i.i.d. trials hit `S` is at most
`exp (-(1 - 2 * δ)^2 * m)`. -/
theorem measure_infinitePi_binomial_ge_le [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {S : Set Ω} [DecidablePred (· ∈ S)] (hS : MeasurableSet S)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2) (hμS : μ S ≤ ENNReal.ofReal δ)
    {m : ℕ} (hm : 1 ≤ m) :
    Measure.infinitePi (fun _ : ℕ ↦ μ)
      {ω : ℕ → Ω | m ≤ ((Finset.range (2 * m)).filter (fun i ↦ ω i ∈ S)).card} ≤
      ENNReal.ofReal (Real.exp (-(1 - 2 * δ) ^ 2 * (m : ℝ))) := by
  set I := Finset.range (2 * m)
  set E : Set (I → Ω) := {v : I → Ω | m ≤ (Finset.univ.filter (fun i : I ↦ v i ∈ S)).card}
  have hE_meas : MeasurableSet E := by
    have hcard_meas : Measurable (fun v : I → Ω ↦
        (Finset.univ.filter (fun i : I ↦ v i ∈ S)).card) := by
      have heq : (fun v : I → Ω ↦ (Finset.univ.filter (fun i : I ↦ v i ∈ S)).card) =
          fun v ↦ ∑ i : I, if v i ∈ S then (1 : ℕ) else 0 := by
        ext v
        simp [Finset.sum_boole]
      rw [heq]
      exact Finset.measurable_sum _ fun i _ ↦
        Measurable.ite ((measurable_pi_apply i) hS) measurable_const measurable_const
    exact hcard_meas (measurableSet_Ici (a := m))
  have hpre : {ω : ℕ → Ω | m ≤ (I.filter (fun i ↦ ω i ∈ S)).card} = I.restrict ⁻¹' E := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, Finset.restrict]
    have hcard : (I.filter (fun i ↦ ω i ∈ S)).card =
        (Finset.univ.filter (fun i : I ↦ ω i.val ∈ S)).card := by
      refine Finset.card_bij (fun a ha ↦ ⟨a, (Finset.mem_filter.mp ha).1⟩) ?_ ?_ ?_
      · intro a ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
      · intro a₁ _ a₂ _ h
        exact congrArg Subtype.val h
      · intro b hb
        exact ⟨b.val, Finset.mem_filter.mpr ⟨b.property, (Finset.mem_filter.mp hb).2⟩, rfl⟩
    rw [hcard]
    rfl
  rw [hpre, ← Measure.map_apply (Finset.measurable_restrict I) hE_meas,
    Measure.infinitePi_map_restrict]
  exact pi_binomial_ge_le μ hS hδ0 hδhalf hμS hm

private lemma exp_neg_le_two_zpow_neg (k : ℕ) :
    Real.exp (-(k : ℝ)) ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) h2e k
  rw [← Real.exp_natCast_mul, mul_one] at hpow
  rw [Real.exp_neg, zpow_neg, zpow_natCast]
  exact inv_anti₀ (by positivity) hpow

/-- Expected-time Atlantic City to strict polynomial-time Atlantic City with exponential error
amplification: given an expected-polynomial-time algorithm `A` whose error probability is at most
`1 / 2 - 1 / q(|x|)` for a positive polynomial `q`, black-box Markov truncation (`truncateProbAlg`)
followed by majority voting (`majorityVoteAlg`) constructs a strict polynomial-time algorithm `B` on
`(ℕ → Ω, Measure.infinitePi _)` with error probability at most `2 ^ (-(|x| + 2))` (hence Atlantic
City with error `≤ 1 / 4`). -/
theorem atlantic_city_expected_poly_time_to_strict_poly_time [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {size : X → ℕ} {L : Set X}
    {A : ProbAlg X Ω Bool} (hout : ∀ x, Measurable (A.out x))
    (htime_meas : ∀ x, Measurable (A.time x)) (htime : RunsInExpectedPolyTime μ size A)
    {q : Polynomial ℕ} (hq : ∀ n, 1 ≤ q.eval n)
    (hbias : HasErrorBound μ L (fun x ↦ (1 : ℝ) / 2 - 1 / ((q.eval (size x) : ℕ) : ℝ)) A) :
    ∃ p : Polynomial ℕ,
      let T : X → ℕ := fun x ↦ 4 * p.eval (size x) * q.eval (size x)
      let m : X → ℕ := fun x ↦ 4 * (size x + 2) * (q.eval (size x)) ^ 2
      let B : ProbAlg X (ℕ → Ω) Bool := majorityVoteAlg (truncateProbAlg A T false) m
      RunsInStrictPolyTime size B ∧
      IsAtlanticCityFor (Measure.infinitePi (fun _ : ℕ ↦ μ)) L B ∧
      HasErrorBound (Measure.infinitePi (fun _ : ℕ ↦ μ)) L
        (fun x ↦ (2 : ℝ) ^ (-((size x + 2 : ℕ) : ℤ))) B := by
  classical
  obtain ⟨p, hp⟩ := htime
  let T : X → ℕ := fun x ↦ 4 * p.eval (size x) * q.eval (size x)
  let A₁ : ProbAlg X Ω Bool := truncateProbAlg A T false
  let m : X → ℕ := fun x ↦ 4 * (size x + 2) * (q.eval (size x)) ^ 2
  let B : ProbAlg X (ℕ → Ω) Bool := majorityVoteAlg A₁ m
  have herr_strong : ∀ x,
      Measure.infinitePi (fun _ : ℕ ↦ μ) (B.errorSet L x) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-((size x + 2 : ℕ) : ℤ))) := by
    intro x
    set qx : ℕ := q.eval (size x)
    have hqx : 1 ≤ qx := hq (size x)
    have hq_pos : (0 : ℝ) < (qx : ℝ) := by exact_mod_cast hqx
    have htimeout : μ {ω | T x < A.time x ω} ≤ ENNReal.ofReal (1 / (4 * (qx : ℝ))) := by
      simpa only [Nat.cast_ofNat] using
        measure_timeout_le_inv_mul μ A x (by norm_num : 1 ≤ 4) hqx (htime_meas x) (hp x)
    have hA1_err : μ (A₁.errorSet L x) ≤ ENNReal.ofReal ((1 : ℝ) / 2 - 1 / (4 * (qx : ℝ))) := by
      have hsub := truncateProbAlg_errorSet_subset A T false L x
      calc μ (A₁.errorSet L x)
          ≤ μ (A.errorSet L x ∪ {ω | T x < A.time x ω}) := measure_mono hsub
        _ ≤ μ (A.errorSet L x) + μ {ω | T x < A.time x ω} := measure_union_le _ _
        _ ≤ ENNReal.ofReal ((1 : ℝ) / 2 - 1 / (qx : ℝ)) +
            ENNReal.ofReal (1 / (4 * (qx : ℝ))) := add_le_add (hbias x) htimeout
        _ ≤ ENNReal.ofReal ((1 : ℝ) / 2 - 1 / (4 * (qx : ℝ))) := by
            have hnonneg2 : 0 ≤ 1 / (4 * (qx : ℝ)) := by positivity
            by_cases hnonneg1 : 0 ≤ (1 : ℝ) / 2 - 1 / (qx : ℝ)
            · rw [← ENNReal.ofReal_add hnonneg1 hnonneg2]
              refine ENNReal.ofReal_le_ofReal ?_
              have hle : 1 / (4 * (qx : ℝ)) + 1 / (4 * (qx : ℝ)) ≤ 1 / (qx : ℝ) := by
                rw [← add_div, div_le_div_iff₀ (by positivity) hq_pos]
                linarith
              linarith
            · have hle0 : (1 : ℝ) / 2 - 1 / (qx : ℝ) ≤ 0 := le_of_not_ge hnonneg1
              rw [ENNReal.ofReal_of_nonpos hle0, zero_add]
              refine ENNReal.ofReal_le_ofReal ?_
              have hge1 : (1 : ℝ) ≤ (qx : ℝ) := by exact_mod_cast hqx
              have hhalf : 1 / (4 * (qx : ℝ)) ≤ 1 / 4 := by
                rw [div_le_div_iff₀ (by positivity) (by norm_num)]
                linarith
              linarith
    have hA1_meas : MeasurableSet (A₁.errorSet L x) :=
      A₁.measurableSet_errorSet L x
        (measurable_truncateProbAlg_out A T false x (hout x) (htime_meas x))
    have hδ0 : 0 ≤ (1 : ℝ) / 2 - 1 / (4 * (qx : ℝ)) := by
      have hge1 : (1 : ℝ) ≤ (qx : ℝ) := by exact_mod_cast hqx
      rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hδhalf : (1 : ℝ) / 2 - 1 / (4 * (qx : ℝ)) < 1 / 2 := by
      have : (0 : ℝ) < 1 / (4 * (qx : ℝ)) := by positivity
      linarith
    have hm1 : 1 ≤ m x := by
      dsimp only [m]
      nlinarith
    have hch := measure_infinitePi_binomial_ge_le μ hA1_meas hδ0 hδhalf hA1_err hm1
    have hcalc : -(1 - 2 * ((1 : ℝ) / 2 - 1 / (4 * (qx : ℝ)))) ^ 2 * (m x : ℝ) =
        -((size x + 2 : ℕ) : ℝ) := by
      change -(1 - 2 * ((1 : ℝ) / 2 - 1 / (4 * (qx : ℝ)))) ^ 2 *
          ((4 * (size x + 2) * qx ^ 2 : ℕ) : ℝ) = -((size x + 2 : ℕ) : ℝ)
      push_cast
      field_simp [hq_pos.ne']
      ring
    rw [hcalc] at hch
    exact le_trans (measure_mono (majorityVoteAlg_errorSet_subset A₁ m L x))
      (le_trans hch (ENNReal.ofReal_le_ofReal (exp_neg_le_two_zpow_neg (size x + 2))))
  refine ⟨p, ?_, fun x ↦ ?_, herr_strong⟩
  · refine ⟨Polynomial.C 32 * (Polynomial.X + Polynomial.C 2) * p * q ^ 3, fun x ω ↦ ?_⟩
    have hsum : ∑ i ∈ Finset.range (2 * m x), A₁.time x (ω i) ≤
        ∑ _i ∈ Finset.range (2 * m x), T x :=
      Finset.sum_le_sum fun i _ ↦ truncateProbAlg_time_le A T false x (ω i)
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    refine le_trans hsum (le_of_eq ?_)
    simp only [m, T, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    ring
  · refine le_trans (herr_strong x) (ENNReal.ofReal_le_ofReal ?_)
    calc (2 : ℝ) ^ (-((size x + 2 : ℕ) : ℤ))
        ≤ (2 : ℝ) ^ (-(2 : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = (1 : ℝ) / 4 := by norm_num

end TruncationAndChernoff

/-! ### Section 3: Weak probabilistic amplification via Chebyshev thresholding and OR-repetition -/

section WeakAmplification

variable {X Ω : Type*}

/-- Black-box empirical-mean thresholding over `k x` independent runs of `B`: outputs `true` if
and only if at least `τ x * k x` of the first `k x` runs output `true`. -/
noncomputable def thresholdMeanAlg (B : ProbAlg X Ω Bool) (k : X → ℕ) (τ : X → ℝ) :
    ProbAlg X (ℕ → Ω) Bool where
  out x ω :=
    let hits := ((Finset.range (k x)).filter (fun i ↦ B.out x (ω i) = true)).card
    decide (τ x * (k x : ℝ) ≤ (hits : ℝ))
  time x ω := ∑ i ∈ Finset.range (k x), B.time x (ω i)

/-- Definitional output equation for `thresholdMeanAlg`. -/
@[simp]
theorem thresholdMeanAlg_out (B : ProbAlg X Ω Bool) (k : X → ℕ) (τ : X → ℝ) (x : X)
    (ω : ℕ → Ω) :
    (thresholdMeanAlg B k τ).out x ω =
      decide (τ x * (k x : ℝ) ≤
        (((Finset.range (k x)).filter (fun i ↦ B.out x (ω i) = true)).card : ℝ)) := rfl

/-- Definitional time equation for `thresholdMeanAlg`. -/
@[simp]
theorem thresholdMeanAlg_time (B : ProbAlg X Ω Bool) (k : X → ℕ) (τ : X → ℝ) (x : X)
    (ω : ℕ → Ω) :
    (thresholdMeanAlg B k τ).time x ω = ∑ i ∈ Finset.range (k x), B.time x (ω i) := rfl

private lemma integral_sq_sum_pi [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {I : Type*} [Fintype I] {f : Ω → ℝ} (hf_meas : Measurable f)
    (hf_bound : ∀ x, |f x| ≤ 1) (hf_mean : ∫ x, f x ∂μ = 0) :
    ∫ v : I → Ω, (∑ i : I, f (v i)) ^ 2 ∂(Measure.pi (fun _ : I ↦ μ)) =
      (Fintype.card I : ℝ) * ∫ x, (f x) ^ 2 ∂μ := by
  classical
  set ν : Measure (I → Ω) := Measure.pi (fun _ : I ↦ μ)
  have hpair_int : ∀ i j : I, Integrable (fun v : I → Ω ↦ f (v i) * f (v j)) ν := by
    intro i j
    refine Integrable.of_bound
      ((hf_meas.comp (measurable_pi_apply i)).mul
        (hf_meas.comp (measurable_pi_apply j))).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [hf_bound (v i), hf_bound (v j), abs_nonneg (f (v i)), abs_nonneg (f (v j))]
  have hcross : ∀ i j : I, i ≠ j → ∫ v, f (v i) * f (v j) ∂ν = 0 := by
    intro i j hij
    let g : I → Ω → ℝ := fun l x ↦ if l = i then f x else if l = j then f x else 1
    have hprod_eq : (fun v : I → Ω ↦ f (v i) * f (v j)) = fun v ↦ ∏ l : I, g l (v l) := by
      ext v
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj]
      have hrest : ∏ l ∈ (Finset.univ.erase i).erase j, g l (v l) = 1 := by
        refine Finset.prod_eq_one fun l hl ↦ ?_
        have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
        have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        simp [g, hli, hlj]
      rw [hrest, mul_one]
      simp [g, hij.symm]
    rw [hprod_eq, MeasureTheory.integral_fintype_prod_eq_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simpa [g] using hf_mean
  have hdiag : ∀ i : I, ∫ v, f (v i) * f (v i) ∂ν = ∫ x, (f x) ^ 2 ∂μ := by
    intro i
    let g : I → Ω → ℝ := fun l x ↦ if l = i then (f x) ^ 2 else 1
    have hprod_eq : (fun v : I → Ω ↦ f (v i) * f (v i)) = fun v ↦ ∏ l : I, g l (v l) := by
      ext v
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hrest : ∏ l ∈ Finset.univ.erase i, g l (v l) = 1 := by
        refine Finset.prod_eq_one fun l hl ↦ ?_
        simp [g, (Finset.mem_erase.mp hl).1]
      rw [hrest, mul_one]
      simp [g, sq]
    rw [hprod_eq, MeasureTheory.integral_fintype_prod_eq_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : ∏ l ∈ Finset.univ.erase i, ∫ x, g l x ∂μ = 1 := by
      refine Finset.prod_eq_one fun l hl ↦ ?_
      simp [g, (Finset.mem_erase.mp hl).1]
    rw [hrest, mul_one]
    simp [g]
  have hexpand : (fun v : I → Ω ↦ (∑ i : I, f (v i)) ^ 2) =
      fun v ↦ ∑ i : I, ∑ j : I, f (v i) * f (v j) := by
    ext v
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hexpand, integral_finsetSum Finset.univ (fun i _ ↦
    integrable_finsetSum Finset.univ (fun j _ ↦ hpair_int i j))]
  have hinner : ∀ i : I, ∫ v, ∑ j : I, f (v i) * f (v j) ∂ν = ∫ x, (f x) ^ 2 ∂μ := by
    intro i
    rw [integral_finsetSum Finset.univ (fun j _ ↦ hpair_int i j),
      Finset.sum_eq_single i (fun j _ hji ↦ hcross i j hji.symm)
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
    exact hdiag i
  rw [Finset.sum_congr rfl (fun i _ ↦ hinner i), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma pi_bernoulli_dev_le [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {S : Set Ω} [DecidablePred (· ∈ S)] (hS : MeasurableSet S) {k : ℕ} (hk : 0 < k)
    {η : ℝ} (hη : 0 < η) :
    let I := Finset.range k
    Measure.pi (fun _ : I ↦ μ)
      {v : I → Ω | η * (k : ℝ) ≤
        |((Finset.univ.filter (fun i : I ↦ v i ∈ S)).card : ℝ) - (μ S).toReal * (k : ℝ)|} ≤
      ENNReal.ofReal (1 / (4 * (k : ℝ) * η ^ 2)) := by
  intro I
  set ν : Measure (I → Ω) := Measure.pi (fun _ : I ↦ μ)
  set p : ℝ := (μ S).toReal
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hp1 : p ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ) (s := S))
  let f : Ω → ℝ := fun x ↦ (if x ∈ S then (1 : ℝ) else 0) - p
  have hf_meas : Measurable f :=
    (Measurable.ite hS measurable_const measurable_const).sub measurable_const
  have hf_bound : ∀ x, |f x| ≤ 1 := by
    intro x
    dsimp only [f]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hf_mean : ∫ x, f x ∂μ = 0 := by
    have hf_eq : ∀ x, f x = S.indicator (fun _ ↦ (1 : ℝ)) x - p := by
      intro x
      by_cases hx : x ∈ S <;> simp [f, hx]
    simp_rw [hf_eq]
    rw [integral_sub ((integrable_const (1 : ℝ)).indicator hS) (integrable_const p),
      integral_indicator_const (1 : ℝ) hS, integral_const, smul_eq_mul, smul_eq_mul, mul_one,
      measureReal_def, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul, sub_self]
  have hf_var : ∫ x, (f x) ^ 2 ∂μ = p * (1 - p) := by
    have hsq : ∀ x, (f x) ^ 2 =
        S.indicator (fun _ ↦ (1 - p) ^ 2) x + Sᶜ.indicator (fun _ ↦ p ^ 2) x := by
      intro x
      by_cases hx : x ∈ S <;> simp [f, hx]
    simp_rw [hsq]
    rw [integral_add ((integrable_const _).indicator hS)
        ((integrable_const _).indicator hS.compl),
      integral_indicator_const _ hS, integral_indicator_const _ hS.compl,
      smul_eq_mul, smul_eq_mul]
    have hcompl : μ.real Sᶜ = 1 - p := by
      rw [measureReal_def, measure_compl hS (measure_ne_top μ S), measure_univ,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    rw [measureReal_def, hcompl]
    ring
  let Z : (I → Ω) → ℝ := fun v ↦ ∑ i : I, f (v i)
  have hZ_eq : ∀ v : I → Ω,
      Z v = ((Finset.univ.filter (fun i : I ↦ v i ∈ S)).card : ℝ) - p * (k : ℝ) := by
    intro v
    dsimp only [Z, f]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      Finset.card_range, nsmul_eq_mul, Finset.sum_boole]
    ring
  have hZsq_meas : Measurable (fun v : I → Ω ↦ (Z v) ^ 2) :=
    (Finset.measurable_sum _ fun i _ ↦ hf_meas.comp (measurable_pi_apply i)).pow_const 2
  have hZsq_bound : ∀ v : I → Ω, ‖(Z v) ^ 2‖ ≤ (k : ℝ) ^ 2 := by
    intro v
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have habs : |Z v| ≤ (k : ℝ) := by
      calc |∑ i : I, f (v i)|
          ≤ ∑ i : I, |f (v i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : I, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hf_bound (v i)
        _ = (k : ℝ) := by simp [I]
    nlinarith [sq_abs (Z v), abs_nonneg (Z v)]
  have hZsq_int : Integrable (fun v : I → Ω ↦ (Z v) ^ 2) ν :=
    Integrable.of_bound hZsq_meas.aestronglyMeasurable ((k : ℝ) ^ 2)
      (Filter.Eventually.of_forall hZsq_bound)
  have hZsq_eval : ∫ v, (Z v) ^ 2 ∂ν = (k : ℝ) * (p * (1 - p)) := by
    simpa [Z, ν, I, Fintype.card_coe, Finset.card_range, hf_var] using
      integral_sq_sum_pi μ (I := I) hf_meas hf_bound hf_mean
  have hsub : {v : I → Ω | η * (k : ℝ) ≤
      |((Finset.univ.filter (fun i : I ↦ v i ∈ S)).card : ℝ) - p * (k : ℝ)|} ⊆
      {v : I → Ω | (η * (k : ℝ)) ^ 2 ≤ (Z v) ^ 2} := by
    intro v hv
    rw [Set.mem_ofPred_eq, ← hZ_eq v] at hv
    rw [Set.mem_ofPred_eq, ← sq_abs (Z v)]
    exact pow_le_pow_left₀ (by positivity) hv 2
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun v ↦ sq_nonneg (Z v)) hZsq_int ((η * (k : ℝ)) ^ 2)
  rw [hZsq_eval] at hmarkov
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hden_pos : 0 < (η * (k : ℝ)) ^ 2 := by positivity
  have hvar_le : (k : ℝ) * (p * (1 - p)) ≤ (k : ℝ) / 4 := by
    have : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    nlinarith
  have hreal : (ν {v : I → Ω | η * (k : ℝ) ≤
      |((Finset.univ.filter (fun i : I ↦ v i ∈ S)).card : ℝ) - p * (k : ℝ)|}).toReal ≤
      1 / (4 * (k : ℝ) * η ^ 2) := by
    have hmono := measureReal_mono (μ := ν) hsub
    have hstep : (η * (k : ℝ)) ^ 2 *
        ν.real {v : I → Ω | η * (k : ℝ) ≤
          |((Finset.univ.filter (fun i : I ↦ v i ∈ S)).card : ℝ) - p * (k : ℝ)|} ≤
        (k : ℝ) / 4 :=
      le_trans (mul_le_mul_of_nonneg_left hmono hden_pos.le) (le_trans hmarkov hvar_le)
    rw [measureReal_def] at hstep
    have hdiv := (le_div_iff₀' hden_pos).mpr hstep
    refine le_trans hdiv (le_of_eq ?_)
    field_simp [hk_pos.ne', hη.ne']
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Chebyshev tail bound for i.i.d. Bernoulli indicators on `Measure.infinitePi (fun _ : ℕ ↦ μ)`:
the empirical count of hits in `k` independent trials deviates from `k * μ(S)` by at least `η * k`
with probability at most `1 / (4 * k * η ^ 2)`. -/
theorem measure_infinitePi_bernoulli_dev_le [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {S : Set Ω} [DecidablePred (· ∈ S)] (hS : MeasurableSet S)
    {k : ℕ} (hk : 0 < k) {η : ℝ} (hη : 0 < η) :
    Measure.infinitePi (fun _ : ℕ ↦ μ)
      {ω : ℕ → Ω | η * (k : ℝ) ≤
        |(((Finset.range k).filter (fun i ↦ ω i ∈ S)).card : ℝ) - (μ S).toReal * (k : ℝ)|} ≤
      ENNReal.ofReal (1 / (4 * (k : ℝ) * η ^ 2)) := by
  set I := Finset.range k
  set E : Set (I → Ω) :=
    {v : I → Ω | η * (k : ℝ) ≤
      |((Finset.univ.filter (fun i : I ↦ v i ∈ S)).card : ℝ) - (μ S).toReal * (k : ℝ)|}
  have hE_meas : MeasurableSet E := by
    have hcard_meas : Measurable (fun v : I → Ω ↦
        ((Finset.univ.filter (fun i : I ↦ v i ∈ S)).card : ℝ)) := by
      have heq : (fun v : I → Ω ↦ ((Finset.univ.filter (fun i : I ↦ v i ∈ S)).card : ℝ)) =
          fun v ↦ ∑ i : I, if v i ∈ S then (1 : ℝ) else 0 := by
        ext v
        simp [Finset.sum_boole]
      rw [heq]
      exact Finset.measurable_sum _ fun i _ ↦
        Measurable.ite ((measurable_pi_apply i) hS) measurable_const measurable_const
    exact (continuous_abs.measurable.comp (hcard_meas.sub measurable_const))
      (measurableSet_Ici (a := η * (k : ℝ)))
  have hpre : {ω : ℕ → Ω | η * (k : ℝ) ≤
      |((I.filter (fun i ↦ ω i ∈ S)).card : ℝ) - (μ S).toReal * (k : ℝ)|} = I.restrict ⁻¹' E := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, Finset.restrict]
    have hcard : (I.filter (fun i ↦ ω i ∈ S)).card =
        (Finset.univ.filter (fun i : I ↦ ω i.val ∈ S)).card := by
      refine Finset.card_bij (fun a ha ↦ ⟨a, (Finset.mem_filter.mp ha).1⟩) ?_ ?_ ?_
      · intro a ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
      · intro a₁ _ a₂ _ h
        exact congrArg Subtype.val h
      · intro b hb
        exact ⟨b.val, Finset.mem_filter.mpr ⟨b.property, (Finset.mem_filter.mp hb).2⟩, rfl⟩
    rw [hcard]
    rfl
  rw [hpre, ← Measure.map_apply (Finset.measurable_restrict I) hE_meas,
    Measure.infinitePi_map_restrict]
  exact pi_bernoulli_dev_le μ hS hk hη

/-- Amplification of a weak probabilistic decision algorithm to strict polynomial-time Atlantic
City: if `A` runs in expected polynomial time and has an inverse-polynomial acceptance gap
`α x` vs. `α x + 1 / q(|x|)` between `x ∉ L` and `x ∈ L`, then black-box Markov truncation
(`truncateProbAlg`) followed by Chebyshev empirical-mean thresholding (`thresholdMeanAlg`) yields a
strict polynomial-time Atlantic City algorithm. -/
theorem atlantic_city_of_weak_probabilistic [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {size : X → ℕ} {L : Set X} {A : ProbAlg X Ω Bool}
    (hout : ∀ x, Measurable (A.out x)) (htime_meas : ∀ x, Measurable (A.time x))
    (htime : RunsInExpectedPolyTime μ size A) {q : Polynomial ℕ} (hq : ∀ n, 1 ≤ q.eval n)
    {α : X → ℝ} (hα0 : ∀ x, 0 ≤ α x)
    (hneg : ∀ x, x ∉ L → μ {ω | A.out x ω = true} ≤ ENNReal.ofReal (α x))
    (hpos : ∀ x, x ∈ L →
      ENNReal.ofReal (α x + 1 / ((q.eval (size x) : ℕ) : ℝ)) ≤ μ {ω | A.out x ω = true}) :
    ∃ p : Polynomial ℕ,
      let T : X → ℕ := fun x ↦ 2 * p.eval (size x) * q.eval (size x)
      let k : X → ℕ := fun x ↦ 16 * (q.eval (size x)) ^ 2
      let τ : X → ℝ := fun x ↦ α x + 1 / (4 * ((q.eval (size x) : ℕ) : ℝ))
      let B : ProbAlg X (ℕ → Ω) Bool := thresholdMeanAlg (truncateProbAlg A T false) k τ
      RunsInStrictPolyTime size B ∧
      IsAtlanticCityFor (Measure.infinitePi (fun _ : ℕ ↦ μ)) L B := by
  classical
  obtain ⟨p, hp⟩ := htime
  let T : X → ℕ := fun x ↦ 2 * p.eval (size x) * q.eval (size x)
  let A₁ : ProbAlg X Ω Bool := truncateProbAlg A T false
  let k : X → ℕ := fun x ↦ 16 * (q.eval (size x)) ^ 2
  let τ : X → ℝ := fun x ↦ α x + 1 / (4 * ((q.eval (size x) : ℕ) : ℝ))
  let B : ProbAlg X (ℕ → Ω) Bool := thresholdMeanAlg A₁ k τ
  refine ⟨p, ?_, ?_⟩
  · refine ⟨Polynomial.C 32 * p * q ^ 3, fun x ω ↦ ?_⟩
    have hsum : ∑ i ∈ Finset.range (k x), A₁.time x (ω i) ≤
        ∑ _i ∈ Finset.range (k x), T x :=
      Finset.sum_le_sum fun i _ ↦ truncateProbAlg_time_le A T false x (ω i)
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    refine le_trans hsum (le_of_eq ?_)
    simp only [k, T, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
    ring
  · intro x
    set qx : ℕ := q.eval (size x)
    have hqx : 1 ≤ qx := hq (size x)
    set S : Set Ω := {ω | A₁.out x ω = true}
    have hS_meas : MeasurableSet S :=
      (measurable_truncateProbAlg_out A T false x (hout x) (htime_meas x))
        (measurableSet_singleton true)
    have hq_pos : (0 : ℝ) < (qx : ℝ) := by exact_mod_cast hqx
    have hk_pos : 0 < k x := by
      dsimp only [k]
      nlinarith
    set η : ℝ := 1 / (4 * (qx : ℝ))
    have hη_pos : 0 < η := by positivity
    have hcheb := measure_infinitePi_bernoulli_dev_le μ hS_meas hk_pos hη_pos
    have hbound_eq : 1 / (4 * (k x : ℝ) * η ^ 2) = (1 : ℝ) / 4 := by
      change 1 / (4 * ((16 * qx ^ 2 : ℕ) : ℝ) * (1 / (4 * (qx : ℝ))) ^ 2) = (1 : ℝ) / 4
      push_cast
      field_simp [hq_pos.ne']
      ring
    rw [hbound_eq] at hcheb
    refine le_trans (measure_mono ?_) hcheb
    intro ω hω
    change ω ∈ B.errorSet L x at hω
    set hits : ℝ := (((Finset.range (k x)).filter (fun i ↦ ω i ∈ S)).card : ℝ)
    rw [Set.mem_ofPred_eq]
    change η * (k x : ℝ) ≤ |hits - (μ S).toReal * (k x : ℝ)|
    by_cases hx : x ∈ L
    · have htimeout : μ {ω' | T x < A.time x ω'} ≤ ENNReal.ofReal (1 / (2 * (qx : ℝ))) := by
        simpa only [Nat.cast_ofNat] using
          measure_timeout_le_inv_mul μ A x (by norm_num : 1 ≤ 2) hqx (htime_meas x) (hp x)
      have hsubA : {ω' | A.out x ω' = true} ⊆ S ∪ {ω' | T x < A.time x ω'} := by
        intro ω' hω'
        by_cases hle : A.time x ω' ≤ T x
        · exact Or.inl (by simpa [S, A₁, hle] using hω')
        · exact Or.inr (Nat.lt_of_not_ge hle)
      have hA_le : μ {ω' | A.out x ω' = true} ≤ μ S + μ {ω' | T x < A.time x ω'} :=
        le_trans (measure_mono hsubA) (measure_union_le _ _)
      have hA_real : α x + 1 / (qx : ℝ) ≤ (μ {ω' | A.out x ω' = true}).toReal := by
        have h1 := ENNReal.toReal_mono (measure_ne_top μ _) (hpos x hx)
        rwa [ENNReal.toReal_ofReal (by linarith [hα0 x, show (0 : ℝ) < 1 / (qx : ℝ) by positivity])]
          at h1
      have hsum_real : (μ {ω' | A.out x ω' = true}).toReal ≤
          (μ S).toReal + (μ {ω' | T x < A.time x ω'}).toReal := by
        have h1 := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) hA_le
        rwa [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at h1
      have hto_real : (μ {ω' | T x < A.time x ω'}).toReal ≤ 1 / (2 * (qx : ℝ)) :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) htimeout
      have hp1_ge : τ x + η ≤ (μ S).toReal := by
        have hgap : τ x + η = α x + 1 / (2 * (qx : ℝ)) := by
          change (α x + 1 / (4 * (qx : ℝ))) + 1 / (4 * (qx : ℝ)) = α x + 1 / (2 * (qx : ℝ))
          field_simp [hq_pos.ne']
          ring
        have hsub_gap : 1 / (qx : ℝ) - 1 / (2 * (qx : ℝ)) = 1 / (2 * (qx : ℝ)) := by
          field_simp [hq_pos.ne']
          ring
        linarith
      have hlt : hits < τ x * (k x : ℝ) := by
        have hnot : ¬ (τ x * (k x : ℝ) ≤ hits) := by
          simpa [ProbAlg.errorSet, B, S, hits, hx] using hω
        exact lt_of_not_ge hnot
      have hdiff : η * (k x : ℝ) ≤ (μ S).toReal * (k x : ℝ) - hits := by
        have hk_nonneg : (0 : ℝ) ≤ (k x : ℝ) := Nat.cast_nonneg _
        nlinarith
      exact le_trans hdiff (by rw [abs_sub_comm]; exact le_abs_self _)
    · have hsubS : S ⊆ {ω' | A.out x ω' = true} := by
        intro ω' hω'
        dsimp only [S, A₁] at hω'
        rw [Set.mem_ofPred_eq, truncateProbAlg_out] at hω'
        split_ifs at hω' with hle
        exact hω'
      have hp1_le : (μ S).toReal ≤ α x :=
        ENNReal.toReal_le_of_le_ofReal (hα0 x) (le_trans (measure_mono hsubS) (hneg x hx))
      have hge : τ x * (k x : ℝ) ≤ hits := by
        simpa [ProbAlg.errorSet, B, S, hits, hx] using hω
      have hdiff : η * (k x : ℝ) ≤ hits - (μ S).toReal * (k x : ℝ) := by
        have hk_nonneg : (0 : ℝ) ≤ (k x : ℝ) := Nat.cast_nonneg _
        have hτ : τ x = α x + η := rfl
        nlinarith
      exact le_trans hdiff (le_abs_self _)

/-- Black-box OR-repetition over `k x` independent runs of `B`: outputs `true` if at least one of
the first `k x` runs outputs `true`. -/
def orAmplifyAlg (B : ProbAlg X Ω Bool) (k : X → ℕ) : ProbAlg X (ℕ → Ω) Bool where
  out x ω := decide (∃ i ∈ Finset.range (k x), B.out x (ω i) = true)
  time x ω := ∑ i ∈ Finset.range (k x), B.time x (ω i)

/-- Definitional output equation for `orAmplifyAlg`. -/
@[simp]
theorem orAmplifyAlg_out (B : ProbAlg X Ω Bool) (k : X → ℕ) (x : X) (ω : ℕ → Ω) :
    (orAmplifyAlg B k).out x ω =
      decide (∃ i ∈ Finset.range (k x), B.out x (ω i) = true) := rfl

/-- Definitional time equation for `orAmplifyAlg`. -/
@[simp]
theorem orAmplifyAlg_time (B : ProbAlg X Ω Bool) (k : X → ℕ) (x : X) (ω : ℕ → Ω) :
    (orAmplifyAlg B k).time x ω = ∑ i ∈ Finset.range (k x), B.time x (ω i) := rfl

/-- Exact failure probability bound for `k` independent OR-repetitions on
`Measure.infinitePi (fun _ : ℕ ↦ μ)`: if each single run succeeds with probability at least `δ`,
then all `k` runs fail with probability at most `exp (-δ * k)`. -/
theorem measure_infinitePi_or_fail_le [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {S : Set Ω} (hS : MeasurableSet S) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hμS : ENNReal.ofReal δ ≤ μ S) (k : ℕ) :
    Measure.infinitePi (fun _ : ℕ ↦ μ)
      {ω : ℕ → Ω | ∀ i ∈ Finset.range k, ω i ∉ S} ≤
      ENNReal.ofReal (Real.exp (-δ * (k : ℝ))) := by
  have hδ1 : δ ≤ 1 := by
    have h1 := ENNReal.toReal_mono (measure_ne_top μ S) hμS
    rw [ENNReal.toReal_ofReal hδ0] at h1
    exact le_trans h1
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ) (s := S)))
  have hpi : {ω : ℕ → Ω | ∀ i ∈ Finset.range k, ω i ∉ S} =
      Set.pi (Finset.range k : Finset ℕ) (fun _ ↦ Sᶜ) := by
    ext ω
    simp
  rw [hpi, Measure.infinitePi_pi (fun _ : ℕ ↦ μ) (fun _ _ ↦ hS.compl), Finset.prod_const,
    Finset.card_range]
  have hcompl : μ Sᶜ ≤ ENNReal.ofReal (1 - δ) := by
    rw [measure_compl hS (measure_ne_top μ S), measure_univ, ENNReal.ofReal_sub 1 hδ0,
      ENNReal.ofReal_one]
    exact tsub_le_tsub_left hμS 1
  have hpow : (μ Sᶜ) ^ k ≤ ENNReal.ofReal ((1 - δ) ^ k) := by
    rw [ENNReal.ofReal_pow (by linarith)]
    exact pow_le_pow_left hcompl k
  refine le_trans hpow (ENNReal.ofReal_le_ofReal ?_)
  calc (1 - δ) ^ k
      ≤ (Real.exp (-δ)) ^ k :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-δ)]) k
    _ = Real.exp (-δ * (k : ℝ)) := by rw [← Real.exp_natCast_mul, mul_comm]

/-- Amplification of a weak one-sided (`α = 0`) probabilistic algorithm to strict polynomial-time
Monte Carlo: black-box Markov truncation (`truncateProbAlg`) followed by OR-repetition
(`orAmplifyAlg`) yields zero false-positive probability and exponentially small false-negative
error at most `2 ^ (-(|x| + 1))`. -/
theorem monte_carlo_of_weak_one_sided_probabilistic [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {size : X → ℕ} {L : Set X} {A : ProbAlg X Ω Bool}
    (hout : ∀ x, Measurable (A.out x)) (htime_meas : ∀ x, Measurable (A.time x))
    (htime : RunsInExpectedPolyTime μ size A) {q : Polynomial ℕ} (hq : ∀ n, 1 ≤ q.eval n)
    (hneg : ∀ x, x ∉ L → μ {ω | A.out x ω = true} = 0)
    (hpos : ∀ x, x ∈ L →
      ENNReal.ofReal (1 / ((q.eval (size x) : ℕ) : ℝ)) ≤ μ {ω | A.out x ω = true}) :
    ∃ p : Polynomial ℕ,
      let T : X → ℕ := fun x ↦ 2 * p.eval (size x) * q.eval (size x)
      let k : X → ℕ := fun x ↦ 2 * (size x + 1) * q.eval (size x)
      let B : ProbAlg X (ℕ → Ω) Bool := orAmplifyAlg (truncateProbAlg A T false) k
      RunsInStrictPolyTime size B ∧
      IsMonteCarloFor (Measure.infinitePi (fun _ : ℕ ↦ μ)) L B ∧
      HasErrorBound (Measure.infinitePi (fun _ : ℕ ↦ μ)) L
        (fun x ↦ (2 : ℝ) ^ (-((size x + 1 : ℕ) : ℤ))) B := by
  obtain ⟨p, hp⟩ := htime
  let T : X → ℕ := fun x ↦ 2 * p.eval (size x) * q.eval (size x)
  let A₁ : ProbAlg X Ω Bool := truncateProbAlg A T false
  let k : X → ℕ := fun x ↦ 2 * (size x + 1) * q.eval (size x)
  let B : ProbAlg X (ℕ → Ω) Bool := orAmplifyAlg A₁ k
  set μPi := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have hzero_neg : ∀ x, x ∉ L → μPi {ω | B.out x ω = true} = 0 := by
    intro x hx
    have hsub : {ω : ℕ → Ω | B.out x ω = true} ⊆
        ⋃ i ∈ Finset.range (k x), {ω : ℕ → Ω | A₁.out x (ω i) = true} := by
      intro ω hω
      obtain ⟨i, hi, htrue⟩ := by simpa [B] using hω
      exact Set.mem_biUnion (Finset.mem_range.mpr hi) htrue
    refine le_antisymm ?_ zero_le
    calc μPi {ω | B.out x ω = true}
        ≤ μPi (⋃ i ∈ Finset.range (k x), {ω : ℕ → Ω | A₁.out x (ω i) = true}) := measure_mono hsub
      _ ≤ ∑ i ∈ Finset.range (k x), μPi {ω : ℕ → Ω | A₁.out x (ω i) = true} :=
          measure_biUnion_finset_le _ _
      _ = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hS_meas : MeasurableSet {ω' : Ω | A₁.out x ω' = true} :=
            (measurable_truncateProbAlg_out A T false x (hout x) (htime_meas x))
              (measurableSet_singleton true)
          have hcyl : {ω : ℕ → Ω | A₁.out x (ω i) = true} =
              Set.pi ({i} : Finset ℕ) (fun _ ↦ {ω' : Ω | A₁.out x ω' = true}) := by
            ext ω
            simp
          dsimp only [μPi]
          rw [hcyl, Measure.infinitePi_pi (fun _ : ℕ ↦ μ) (fun _ _ ↦ hS_meas),
            Finset.prod_singleton]
          have hA1_sub : {ω' : Ω | A₁.out x ω' = true} ⊆ {ω' : Ω | A.out x ω' = true} := by
            intro ω' hω'
            dsimp only [A₁] at hω'
            rw [Set.mem_ofPred_eq, truncateProbAlg_out] at hω'
            split_ifs at hω' with hle
            exact hω'
          exact le_antisymm (le_trans (measure_mono hA1_sub) (le_of_eq (hneg x hx))) zero_le
  have hfn_bound : ∀ x, x ∈ L →
      μPi {ω | B.out x ω = false} ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((size x + 1 : ℕ) : ℤ))) := by
    intro x hx
    set qx : ℕ := q.eval (size x)
    have hqx : 1 ≤ qx := hq (size x)
    set S : Set Ω := {ω' | A₁.out x ω' = true}
    have hS_meas : MeasurableSet S :=
      (measurable_truncateProbAlg_out A T false x (hout x) (htime_meas x))
        (measurableSet_singleton true)
    have hq_pos : (0 : ℝ) < (qx : ℝ) := by exact_mod_cast hqx
    have htimeout : μ {ω' | T x < A.time x ω'} ≤ ENNReal.ofReal (1 / (2 * (qx : ℝ))) := by
      simpa only [Nat.cast_ofNat] using
        measure_timeout_le_inv_mul μ A x (by norm_num : 1 ≤ 2) hqx (htime_meas x) (hp x)
    have hsubA : {ω' | A.out x ω' = true} ⊆ S ∪ {ω' | T x < A.time x ω'} := by
      intro ω' hω'
      by_cases hle : A.time x ω' ≤ T x
      · exact Or.inl (by simpa [S, A₁, hle] using hω')
      · exact Or.inr (Nat.lt_of_not_ge hle)
    have hA_le : μ {ω' | A.out x ω' = true} ≤ μ S + μ {ω' | T x < A.time x ω'} :=
      le_trans (measure_mono hsubA) (measure_union_le _ _)
    have hS_ge : ENNReal.ofReal (1 / (2 * (qx : ℝ))) ≤ μ S := by
      have hreal_A : 1 / (qx : ℝ) ≤ (μ {ω' | A.out x ω' = true}).toReal := by
        have h1 := ENNReal.toReal_mono (measure_ne_top μ _) (hpos x hx)
        rwa [ENNReal.toReal_ofReal (by positivity)] at h1
      have hreal_sum : (μ {ω' | A.out x ω' = true}).toReal ≤
          (μ S).toReal + (μ {ω' | T x < A.time x ω'}).toReal := by
        have h1 := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) hA_le
        rwa [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at h1
      have hreal_to : (μ {ω' | T x < A.time x ω'}).toReal ≤ 1 / (2 * (qx : ℝ)) :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) htimeout
      have hreal_S : 1 / (2 * (qx : ℝ)) ≤ (μ S).toReal := by
        have : 1 / (qx : ℝ) - 1 / (2 * (qx : ℝ)) = 1 / (2 * (qx : ℝ)) := by
          field_simp [hq_pos.ne']
          ring
        linarith
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ S)]
      exact ENNReal.ofReal_le_ofReal hreal_S
    have hfalse_eq : {ω : ℕ → Ω | B.out x ω = false} =
        {ω : ℕ → Ω | ∀ i ∈ Finset.range (k x), ω i ∉ S} := by
      ext ω
      simp [B, S]
    rw [hfalse_eq]
    have hor := measure_infinitePi_or_fail_le μ hS_meas (by positivity) hS_ge (k x)
    have hcalc : -(1 / (2 * (qx : ℝ))) * (k x : ℝ) = -((size x + 1 : ℕ) : ℝ) := by
      change -(1 / (2 * (qx : ℝ))) * ((2 * (size x + 1) * qx : ℕ) : ℝ) = -((size x + 1 : ℕ) : ℝ)
      push_cast
      field_simp [hq_pos.ne']
    rw [hcalc] at hor
    exact le_trans hor (ENNReal.ofReal_le_ofReal (exp_neg_le_two_zpow_neg (size x + 1)))
  refine ⟨p, ?_, ⟨hzero_neg, fun x hx ↦ ?_⟩, fun x ↦ ?_⟩
  · refine ⟨Polynomial.C 4 * (Polynomial.X + Polynomial.C 1) * p * q ^ 2, fun x ω ↦ ?_⟩
    have hsum : ∑ i ∈ Finset.range (k x), A₁.time x (ω i) ≤
        ∑ _i ∈ Finset.range (k x), T x :=
      Finset.sum_le_sum fun i _ ↦ truncateProbAlg_time_le A T false x (ω i)
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    refine le_trans hsum (le_of_eq ?_)
    simp only [k, T, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    ring
  · refine le_trans (hfn_bound x hx) (ENNReal.ofReal_le_ofReal ?_)
    calc (2 : ℝ) ^ (-((size x + 1 : ℕ) : ℤ))
        ≤ (2 : ℝ) ^ (-(1 : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = (1 : ℝ) / 2 := by norm_num
  · by_cases hx : x ∈ L
    · rw [B.errorSet_of_mem hx]
      exact hfn_bound x hx
    · rw [B.errorSet_of_notMem hx, hzero_neg x hx]
      exact zero_le

end WeakAmplification

end Computability
