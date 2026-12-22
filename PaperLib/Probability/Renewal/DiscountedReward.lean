module

public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Probability.Independence.Integration

/-!
# Discrete-Time Discounted Renewal Reward Theory

This module develops discrete-time discounted renewal reward theory for integer-valued cycle
lengths `L : ℕ → Ω → ℕ`, real-valued cycle rewards `R : ℕ → Ω → ℝ`, and discount factor
`γ ∈ [0, 1)`:

1. **Renewal epochs and discounted reward functionals**: partial sums of cycle lengths
   `ProbabilityTheory.discountedRenewalEpoch`, finite-horizon discounted reward sums
   `ProbabilityTheory.discountedRenewalPartialSum`, infinite-horizon discounted sums
   `ProbabilityTheory.discountedRenewalSum`, and expected discounted values
   `ProbabilityTheory.discountedRenewalValue`, with evaluation, shift-additivity, monotonicity,
   and measurability APIs.
2. **Summability and integrability**: deterministic geometric domination
   `ProbabilityTheory.summable_discountedRenewalTerm`, bounded-reward integrability
   `ProbabilityTheory.integrable_discountedRenewalSum`, and almost-sure summability and
   integrability under identically distributed integrable cycle rewards
   (`ProbabilityTheory.ae_summable_discountedRenewalTerm_of_identDistrib`,
   `ProbabilityTheory.integrable_discountedRenewalSum_of_identDistrib`).
3. **Discounted renewal fixed-point identity and closed form**: contraction of the expected
   cycle discount factor (`ProbabilityTheory.integral_pow_le_of_one_le`,
   `ProbabilityTheory.integral_pow_lt_one_of_one_le`), the regenerative renewal fixed-point
   identity `ProbabilityTheory.discountedRenewalValue_eq_add_mul`, and the closed-form quotient
   `ProbabilityTheory.discountedRenewalValue_eq_div` (together with `HasLaw` variants).
4. **Finite-horizon truncation error bounds**: geometric tail bounds
   `ProbabilityTheory.abs_tsum_pow_mul_sub_sum_le`,
   `ProbabilityTheory.abs_discountedRenewalSum_sub_partialSum_le`, and
   `ProbabilityTheory.abs_discountedRenewalValue_sub_integral_partialSum_le`, plus the
   logarithmic horizon threshold `ProbabilityTheory.pow_div_one_sub_lt_of_log_lt`.
5. **Vanishing-discount average-cost limit**: Tauberian-style dominated convergence
   `ProbabilityTheory.tendsto_one_sub_mul_div_one_sub_integral_pow` and
   `ProbabilityTheory.tendsto_one_sub_mul_discountedRenewalValue` as `γ → 1⁻`.
6. **Non-vacuity and sharpness witnesses**: deterministic unit-cycle and shifted geometric
   product-space evaluations (`ProbabilityTheory.discountedRenewalValue_const_one`,
   `ProbabilityTheory.integral_pow_succ_geometricMeasure`,
   `ProbabilityTheory.discountedRenewalValue_infinitePi_geometricMeasure`) and denominator/series
   sharpness witnesses at `γ = 1` and `L₀ = 0`
   (`ProbabilityTheory.one_sub_integral_one_pow_eq_zero`,
   `ProbabilityTheory.one_sub_integral_pow_zero_eq_zero`,
   `ProbabilityTheory.not_summable_discountedRenewalTerm_at_one`,
   `ProbabilityTheory.not_summable_discountedRenewalTerm_zero_length`).

## Main declarations

- `ProbabilityTheory.discountedRenewalEpoch`, `ProbabilityTheory.discountedRenewalEpoch_def`,
  `ProbabilityTheory.discountedRenewalEpoch_zero`, `ProbabilityTheory.discountedRenewalEpoch_succ`,
  `ProbabilityTheory.discountedRenewalEpoch_add`,
  `ProbabilityTheory.monotone_discountedRenewalEpoch`,
  `ProbabilityTheory.measurable_discountedRenewalEpoch`
- `ProbabilityTheory.discountedRenewalPartialSum`,
  `ProbabilityTheory.discountedRenewalPartialSum_def`,
  `ProbabilityTheory.discountedRenewalPartialSum_zero`,
  `ProbabilityTheory.discountedRenewalPartialSum_succ`,
  `ProbabilityTheory.discountedRenewalPartialSum_succ'`,
  `ProbabilityTheory.measurable_discountedRenewalPartialSum`
- `ProbabilityTheory.discountedRenewalSum`, `ProbabilityTheory.discountedRenewalSum_def`,
  `ProbabilityTheory.measurable_discountedRenewalSum`,
  `ProbabilityTheory.discountedRenewalSum_eq_add_mul`
- `ProbabilityTheory.discountedRenewalValue`, `ProbabilityTheory.discountedRenewalValue_def`
- `ProbabilityTheory.summable_discountedRenewalTerm`,
  `ProbabilityTheory.abs_discountedRenewalSum_le`,
  `ProbabilityTheory.integrable_discountedRenewalSum`,
  `ProbabilityTheory.ae_summable_discountedRenewalTerm_of_identDistrib`,
  `ProbabilityTheory.integrable_discountedRenewalSum_of_identDistrib`
- `ProbabilityTheory.integral_pow_le_of_one_le`,
  `ProbabilityTheory.integral_pow_lt_one_of_one_le`,
  `ProbabilityTheory.one_sub_integral_pow_pos_of_one_le`,
  `ProbabilityTheory.discountedRenewalValue_eq_add_mul`,
  `ProbabilityTheory.discountedRenewalValue_eq_div`,
  `ProbabilityTheory.discountedRenewalValue_eq_add_mul_of_hasLaw`,
  `ProbabilityTheory.discountedRenewalValue_eq_div_of_hasLaw`
- `ProbabilityTheory.abs_tsum_pow_mul_sub_sum_le`,
  `ProbabilityTheory.abs_discountedRenewalSum_sub_partialSum_le`,
  `ProbabilityTheory.abs_discountedRenewalValue_sub_integral_partialSum_le`,
  `ProbabilityTheory.pow_div_one_sub_lt_of_log_lt`
- `ProbabilityTheory.tendsto_one_sub_mul_div_one_sub_integral_pow`,
  `ProbabilityTheory.tendsto_one_sub_mul_discountedRenewalValue`
- `ProbabilityTheory.discountedRenewalSum_const_one`,
  `ProbabilityTheory.discountedRenewalValue_const_one`,
  `ProbabilityTheory.integral_pow_succ_geometricMeasure`,
  `ProbabilityTheory.discountedRenewalValue_infinitePi_geometricMeasure`,
  `ProbabilityTheory.discountedRenewalValue_infinitePi_geometricMeasure_half`,
  `ProbabilityTheory.one_sub_integral_one_pow_eq_zero`,
  `ProbabilityTheory.one_sub_integral_pow_zero_eq_zero`,
  `ProbabilityTheory.not_summable_discountedRenewalTerm_at_one`,
  `ProbabilityTheory.not_summable_discountedRenewalTerm_zero_length`

## References

* Paulo da Costa, Peter Verleijsdonk, Simon Voorberg, Alp Akcay, Stella Kapodistria, et al.,
  *Policies for the Dynamic Traveling Maintainer Problem with Alerts*, arXiv:2105.15119 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Renewal epochs, discounted sums, and expected discounted value -/

section Definitions

variable {Ω : Type*}

/-- The `k`-th discrete renewal epoch `L 0 ω + ⋯ + L (k - 1) ω` for cycle lengths
`L : ℕ → Ω → ℕ`, with `discountedRenewalEpoch L 0 ω = 0`. -/
def discountedRenewalEpoch (L : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) : ℕ :=
  ∑ i ∈ Finset.range k, L i ω

lemma discountedRenewalEpoch_def (L : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    discountedRenewalEpoch L k ω = ∑ i ∈ Finset.range k, L i ω := rfl

@[simp, grind =]
lemma discountedRenewalEpoch_zero (L : ℕ → Ω → ℕ) (ω : Ω) :
    discountedRenewalEpoch L 0 ω = 0 := by
  simp [discountedRenewalEpoch_def]

@[simp, grind =]
lemma discountedRenewalEpoch_succ (L : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    discountedRenewalEpoch L (k + 1) ω = discountedRenewalEpoch L k ω + L k ω := by
  simp [discountedRenewalEpoch_def, Finset.sum_range_succ]

/-- Additivity of discrete renewal epochs under restarting after `m` cycles. -/
lemma discountedRenewalEpoch_add (L : ℕ → Ω → ℕ) (m k : ℕ) (ω : Ω) :
    discountedRenewalEpoch L (m + k) ω =
      discountedRenewalEpoch L m ω + discountedRenewalEpoch (fun i ↦ L (m + i)) k ω := by
  simp [discountedRenewalEpoch_def, Finset.sum_range_add]

/-- Splitting the first cycle off `discountedRenewalEpoch L (k + 1) ω`. -/
lemma discountedRenewalEpoch_succ' (L : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    discountedRenewalEpoch L (k + 1) ω =
      L 0 ω + discountedRenewalEpoch (fun i ↦ L (i + 1)) k ω := by
  rw [discountedRenewalEpoch_def, Finset.sum_range_succ', add_comm, discountedRenewalEpoch_def]

/-- Discrete renewal epochs are nondecreasing in the cycle index. -/
lemma monotone_discountedRenewalEpoch (L : ℕ → Ω → ℕ) (ω : Ω) :
    Monotone fun k ↦ discountedRenewalEpoch L k ω :=
  monotone_nat_of_le_succ fun k ↦ by simp

/-- If the first `k` cycle lengths are at least `1`, then `k ≤ discountedRenewalEpoch L k ω`. -/
lemma le_discountedRenewalEpoch_of_one_le {L : ℕ → Ω → ℕ} {k : ℕ} {ω : Ω}
    (hL : ∀ i < k, 1 ≤ L i ω) : k ≤ discountedRenewalEpoch L k ω := by
  simpa [discountedRenewalEpoch_def] using
    Finset.sum_le_sum fun i hi ↦ hL i (Finset.mem_range.1 hi)

/-- For constant unit cycle lengths, the `k`-th renewal epoch is `k`. -/
@[simp]
lemma discountedRenewalEpoch_const_one (k : ℕ) (ω : Ω) :
    discountedRenewalEpoch (fun _ _ ↦ (1 : ℕ)) k ω = k := by
  simp [discountedRenewalEpoch_def]

/-- The `k`-th renewal epoch is measurable if the first `k` cycle lengths are measurable. -/
lemma measurable_discountedRenewalEpoch_of_lt [MeasurableSpace Ω] {L : ℕ → Ω → ℕ} {k : ℕ}
    (hL : ∀ i < k, Measurable (L i)) : Measurable (discountedRenewalEpoch L k) := by
  simp only [funext (discountedRenewalEpoch_def L k)]
  exact Finset.measurable_fun_sum _ fun i hi ↦ hL i (Finset.mem_range.1 hi)

/-- Measurability of `discountedRenewalEpoch L k` when every cycle length `L i` is measurable. -/
@[fun_prop]
lemma measurable_discountedRenewalEpoch [MeasurableSpace Ω] {L : ℕ → Ω → ℕ}
    (hL : ∀ i, Measurable (L i)) (k : ℕ) : Measurable (discountedRenewalEpoch L k) :=
  measurable_discountedRenewalEpoch_of_lt fun i _ ↦ hL i

/-- Almost-everywhere measurability of `discountedRenewalEpoch L k`. -/
@[fun_prop]
lemma aemeasurable_discountedRenewalEpoch [MeasurableSpace Ω] {P : Measure Ω} {L : ℕ → Ω → ℕ}
    (hL : ∀ i, AEMeasurable (L i) P) (k : ℕ) : AEMeasurable (discountedRenewalEpoch L k) P := by
  simp only [funext (discountedRenewalEpoch_def L k)]
  exact Finset.aemeasurable_fun_sum _ fun i _ ↦ hL i

/-- Finite-horizon discounted renewal reward sum over the first `K` cycles. -/
def discountedRenewalPartialSum (γ : ℝ) (L : ℕ → Ω → ℕ) (R : ℕ → Ω → ℝ) (K : ℕ)
    (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range K, γ ^ discountedRenewalEpoch L k ω * R k ω

lemma discountedRenewalPartialSum_def (γ : ℝ) (L : ℕ → Ω → ℕ) (R : ℕ → Ω → ℝ) (K : ℕ)
    (ω : Ω) :
    discountedRenewalPartialSum γ L R K ω =
      ∑ k ∈ Finset.range K, γ ^ discountedRenewalEpoch L k ω * R k ω := rfl

@[simp, grind =]
lemma discountedRenewalPartialSum_zero (γ : ℝ) (L : ℕ → Ω → ℕ) (R : ℕ → Ω → ℝ) (ω : Ω) :
    discountedRenewalPartialSum γ L R 0 ω = 0 := by
  simp [discountedRenewalPartialSum_def]

@[simp, grind =]
lemma discountedRenewalPartialSum_succ (γ : ℝ) (L : ℕ → Ω → ℕ) (R : ℕ → Ω → ℝ) (K : ℕ)
    (ω : Ω) :
    discountedRenewalPartialSum γ L R (K + 1) ω =
      discountedRenewalPartialSum γ L R K ω + γ ^ discountedRenewalEpoch L K ω * R K ω := by
  simp [discountedRenewalPartialSum_def, Finset.sum_range_succ]

/-- Recursive one-cycle decomposition of the finite-horizon discounted renewal sum. -/
lemma discountedRenewalPartialSum_succ' (γ : ℝ) (L : ℕ → Ω → ℕ) (R : ℕ → Ω → ℝ) (K : ℕ)
    (ω : Ω) :
    discountedRenewalPartialSum γ L R (K + 1) ω =
      R 0 ω + γ ^ L 0 ω *
        discountedRenewalPartialSum γ (fun k ↦ L (k + 1)) (fun k ↦ R (k + 1)) K ω := by
  rw [discountedRenewalPartialSum_def, Finset.sum_range_succ', discountedRenewalEpoch_zero,
    pow_zero, one_mul, discountedRenewalPartialSum_def, Finset.mul_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [discountedRenewalEpoch_succ', pow_add, mul_assoc]

/-- Measurability of the finite-horizon discounted renewal sum. -/
@[fun_prop]
lemma measurable_discountedRenewalPartialSum [MeasurableSpace Ω] (γ : ℝ) {L : ℕ → Ω → ℕ}
    {R : ℕ → Ω → ℝ} (hL : ∀ k, Measurable (L k)) (hR : ∀ k, Measurable (R k)) (K : ℕ) :
    Measurable (discountedRenewalPartialSum γ L R K) := by
  simp only [funext (discountedRenewalPartialSum_def γ L R K)]
  refine Finset.measurable_fun_sum _ fun k _ ↦ ?_
  exact (measurable_const.pow (measurable_discountedRenewalEpoch hL k)).mul (hR k)

/-- Infinite-horizon pathwise discounted renewal reward sum. -/
def discountedRenewalSum (γ : ℝ) (L : ℕ → Ω → ℕ) (R : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑' k : ℕ, γ ^ discountedRenewalEpoch L k ω * R k ω

lemma discountedRenewalSum_def (γ : ℝ) (L : ℕ → Ω → ℕ) (R : ℕ → Ω → ℝ) (ω : Ω) :
    discountedRenewalSum γ L R ω = ∑' k : ℕ, γ ^ discountedRenewalEpoch L k ω * R k ω := rfl

/-- Measurability of the infinite-horizon discounted renewal reward sum. -/
@[fun_prop]
lemma measurable_discountedRenewalSum [MeasurableSpace Ω] (γ : ℝ) {L : ℕ → Ω → ℕ}
    {R : ℕ → Ω → ℝ} (hL : ∀ k, Measurable (L k)) (hR : ∀ k, Measurable (R k)) :
    Measurable (discountedRenewalSum γ L R) := by
  simp only [funext (discountedRenewalSum_def γ L R)]
  refine Measurable.tsum fun k ↦ ?_
  exact (measurable_const.pow (measurable_discountedRenewalEpoch hL k)).mul (hR k)

/-- Almost-everywhere measurability of the infinite-horizon discounted renewal reward sum. -/
@[fun_prop]
lemma aemeasurable_discountedRenewalSum [MeasurableSpace Ω] {P : Measure Ω} (γ : ℝ)
    {L : ℕ → Ω → ℕ} {R : ℕ → Ω → ℝ} (hL : ∀ k, AEMeasurable (L k) P)
    (hR : ∀ k, AEMeasurable (R k) P) :
    AEMeasurable (discountedRenewalSum γ L R) P := by
  simp only [funext (discountedRenewalSum_def γ L R)]
  refine AEMeasurable.tsum fun k ↦ ?_
  exact (aemeasurable_const.pow (aemeasurable_discountedRenewalEpoch hL k)).mul (hR k)

/-- Pathwise one-cycle Bellman decomposition of `discountedRenewalSum` when the series is
summable. -/
lemma discountedRenewalSum_eq_add_mul {γ : ℝ} {L : ℕ → Ω → ℕ} {R : ℕ → Ω → ℝ} {ω : Ω}
    (hsum : Summable fun k ↦ γ ^ discountedRenewalEpoch L k ω * R k ω) :
    discountedRenewalSum γ L R ω =
      R 0 ω +
        γ ^ L 0 ω * discountedRenewalSum γ (fun k ↦ L (k + 1)) (fun k ↦ R (k + 1)) ω := by
  rw [discountedRenewalSum_def, hsum.tsum_eq_zero_add, discountedRenewalEpoch_zero, pow_zero,
    one_mul]
  congr 1
  rw [discountedRenewalSum_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [discountedRenewalEpoch_succ', pow_add, mul_assoc]

/-- Expected infinite-horizon discounted renewal reward value under measure `P`. -/
def discountedRenewalValue [MeasurableSpace Ω] (P : Measure Ω) (γ : ℝ) (L : ℕ → Ω → ℕ)
    (R : ℕ → Ω → ℝ) : ℝ :=
  ∫ ω, discountedRenewalSum γ L R ω ∂P

lemma discountedRenewalValue_def [MeasurableSpace Ω] (P : Measure Ω) (γ : ℝ) (L : ℕ → Ω → ℕ)
    (R : ℕ → Ω → ℝ) :
    discountedRenewalValue P γ L R = ∫ ω, discountedRenewalSum γ L R ω ∂P := rfl

/-- Almost-everywhere congruence of `discountedRenewalSum` under a.e. agreement of cycle lengths
and rewards. -/
lemma discountedRenewalSum_congr_ae [MeasurableSpace Ω] {P : Measure Ω} (γ : ℝ)
    {L L' : ℕ → Ω → ℕ} {R R' : ℕ → Ω → ℝ} (hL : ∀ k, L k =ᵐ[P] L' k)
    (hR : ∀ k, R k =ᵐ[P] R' k) :
    discountedRenewalSum γ L R =ᵐ[P] discountedRenewalSum γ L' R' := by
  filter_upwards [ae_all_iff.2 hL, ae_all_iff.2 hR] with ω hLω hRω
  simp only [discountedRenewalSum_def]
  refine tsum_congr fun k ↦ ?_
  have hEpoch : discountedRenewalEpoch L k ω = discountedRenewalEpoch L' k ω := by
    simp only [discountedRenewalEpoch_def]
    exact Finset.sum_congr rfl fun i _ ↦ hLω i
  rw [hEpoch, hRω k]

/-- Almost-everywhere invariance of `discountedRenewalValue`. -/
lemma discountedRenewalValue_congr_ae [MeasurableSpace Ω] {P : Measure Ω} (γ : ℝ)
    {L L' : ℕ → Ω → ℕ} {R R' : ℕ → Ω → ℝ} (hL : ∀ k, L k =ᵐ[P] L' k)
    (hR : ∀ k, R k =ᵐ[P] R' k) :
    discountedRenewalValue P γ L R = discountedRenewalValue P γ L' R' :=
  integral_congr_ae (discountedRenewalSum_congr_ae γ hL hR)

end Definitions

/-! ### 2. Summability and integrability -/

section SummabilityAndIntegrability

variable {Ω : Type*}

private lemma norm_discountedRenewalTerm_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {L : ℕ → Ω → ℕ} {R : ℕ → Ω → ℝ} {ω : Ω} {k : ℕ} (hL : ∀ i < k, 1 ≤ L i ω) :
    ‖γ ^ discountedRenewalEpoch L k ω * R k ω‖ ≤ γ ^ k * |R k ω| := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hγ0]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hγ0 hγ1 (le_discountedRenewalEpoch_of_one_le hL)) (abs_nonneg _)

/-- Pathwise summability of the discounted renewal terms for `0 ≤ γ < 1`, cycle lengths `≥ 1`,
and uniformly bounded cycle rewards. -/
theorem summable_discountedRenewalTerm {γ B : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {L : ℕ → Ω → ℕ} {R : ℕ → Ω → ℝ} {ω : Ω} (hL : ∀ k, 1 ≤ L k ω) (hR : ∀ k, |R k ω| ≤ B) :
    Summable fun k ↦ γ ^ discountedRenewalEpoch L k ω * R k ω := by
  refine Summable.of_norm_bounded (g := fun k ↦ B * γ ^ k)
    ((summable_geometric_of_lt_one hγ0 hγ1).mul_left B) fun k ↦ ?_
  calc ‖γ ^ discountedRenewalEpoch L k ω * R k ω‖
      ≤ γ ^ k * |R k ω| := norm_discountedRenewalTerm_le hγ0 hγ1.le fun i _ ↦ hL i
    _ ≤ γ ^ k * B := mul_le_mul_of_nonneg_left (hR k) (pow_nonneg hγ0 k)
    _ = B * γ ^ k := mul_comm _ _

/-- Pathwise upper bound `|discountedRenewalSum γ L R ω| ≤ B / (1 - γ)` for bounded rewards and
positive cycle lengths. -/
theorem abs_discountedRenewalSum_le {γ B : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {L : ℕ → Ω → ℕ} {R : ℕ → Ω → ℝ} {ω : Ω} (hL : ∀ k, 1 ≤ L k ω) (hR : ∀ k, |R k ω| ≤ B) :
    |discountedRenewalSum γ L R ω| ≤ B / (1 - γ) := by
  have hsum_geom : Summable fun k ↦ B * γ ^ k :=
    (summable_geometric_of_lt_one hγ0 hγ1).mul_left B
  have hsum_norm : Summable fun k ↦ ‖γ ^ discountedRenewalEpoch L k ω * R k ω‖ :=
    (summable_discountedRenewalTerm hγ0 hγ1 hL hR).norm
  have hle : ∀ k, ‖γ ^ discountedRenewalEpoch L k ω * R k ω‖ ≤ B * γ ^ k := fun k ↦ by
    calc ‖γ ^ discountedRenewalEpoch L k ω * R k ω‖
        ≤ γ ^ k * |R k ω| := norm_discountedRenewalTerm_le hγ0 hγ1.le fun i _ ↦ hL i
      _ ≤ γ ^ k * B := mul_le_mul_of_nonneg_left (hR k) (pow_nonneg hγ0 k)
      _ = B * γ ^ k := mul_comm _ _
  calc |discountedRenewalSum γ L R ω|
      = ‖∑' k : ℕ, γ ^ discountedRenewalEpoch L k ω * R k ω‖ := by
        rw [discountedRenewalSum_def, Real.norm_eq_abs]
    _ ≤ ∑' k : ℕ, ‖γ ^ discountedRenewalEpoch L k ω * R k ω‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, B * γ ^ k := hsum_norm.tsum_le_tsum hle hsum_geom
    _ = B / (1 - γ) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hγ0 hγ1, div_eq_mul_inv]

/-- Integrability of `discountedRenewalSum γ L R` on any finite measure space under almost-sure
positive cycle lengths and uniformly bounded measurable rewards. -/
theorem integrable_discountedRenewalSum [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {γ B : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {L : ℕ → Ω → ℕ} {R : ℕ → Ω → ℝ}
    (hLm : ∀ k, Measurable (L k)) (hRm : ∀ k, Measurable (R k))
    (hL : ∀ᵐ ω ∂P, ∀ k, 1 ≤ L k ω) (hR : ∀ k ω, |R k ω| ≤ B) :
    Integrable (discountedRenewalSum γ L R) P := by
  refine Integrable.mono' (integrable_const (B / (1 - γ)))
    (measurable_discountedRenewalSum γ hLm hRm).aestronglyMeasurable ?_
  filter_upwards [hL] with ω hLω
  rw [Real.norm_eq_abs]
  exact abs_discountedRenewalSum_le hγ0 hγ1 hLω (fun k ↦ hR k ω)

private lemma tsum_lintegral_enorm_discountedRenewalTerm_lt_top [MeasurableSpace Ω] {P : Measure Ω}
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {L : ℕ → Ω → ℕ}
    {R : ℕ → Ω → ℝ} (hLm : ∀ k, Measurable (L k)) (hRm : ∀ k, Measurable (R k))
    (hL : ∀ᵐ ω ∂P, ∀ k, 1 ≤ L k ω) (hR_int : Integrable (R 0) P)
    (hR_id : ∀ k, IdentDistrib (R k) (R 0) P P) :
    (∑' k : ℕ, ∫⁻ ω, ‖γ ^ discountedRenewalEpoch L k ω * R k ω‖ₑ ∂P) < ⊤ := by
  have hterm_meas (k : ℕ) : Measurable fun ω ↦ γ ^ discountedRenewalEpoch L k ω * R k ω :=
    (measurable_const.pow (measurable_discountedRenewalEpoch hLm k)).mul (hRm k)
  have hterm_le (k : ℕ) :
      ∫⁻ ω, ‖γ ^ discountedRenewalEpoch L k ω * R k ω‖ₑ ∂P ≤
        ENNReal.ofReal (γ ^ k) * ∫⁻ ω, ‖R 0 ω‖ₑ ∂P := by
    have hcongr_R : ∫⁻ ω, ‖R k ω‖ₑ ∂P = ∫⁻ ω, ‖R 0 ω‖ₑ ∂P :=
      ((hR_id k).comp measurable_eNorm).lintegral_eq
    calc ∫⁻ ω, ‖γ ^ discountedRenewalEpoch L k ω * R k ω‖ₑ ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (γ ^ k) * ‖R k ω‖ₑ ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hL] with ω hLω
          have hpow_le : γ ^ discountedRenewalEpoch L k ω ≤ γ ^ k :=
            pow_le_pow_of_le_one hγ0 hγ1.le (le_discountedRenewalEpoch_of_one_le fun i _ ↦ hLω i)
          rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (pow_nonneg hγ0 _)]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hpow_le) _
      _ = ENNReal.ofReal (γ ^ k) * ∫⁻ ω, ‖R k ω‖ₑ ∂P :=
          lintegral_const_mul _ (hRm k).eNorm
      _ = ENNReal.ofReal (γ ^ k) * ∫⁻ ω, ‖R 0 ω‖ₑ ∂P := by rw [hcongr_R]
  have hsum_geom : (∑' k : ℕ, ENNReal.ofReal (γ ^ k) * ∫⁻ ω, ‖R 0 ω‖ₑ ∂P) < ⊤ := by
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_lt_top ?_ hR_int.2
    simp_rw [ENNReal.ofReal_pow hγ0]
    exact tsum_geometric_lt_top.2 (ENNReal.ofReal_lt_one.2 hγ1)
  exact (tsum_le_tsum hterm_le).trans_lt hsum_geom

/-- Almost-sure pathwise summability of discounted renewal terms when `0 ≤ γ < 1`, cycle lengths
are a.s. at least `1`, and rewards are identically distributed and integrable. -/
theorem ae_summable_discountedRenewalTerm_of_identDistrib [MeasurableSpace Ω] {P : Measure Ω}
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {L : ℕ → Ω → ℕ}
    {R : ℕ → Ω → ℝ} (hLm : ∀ k, Measurable (L k)) (hRm : ∀ k, Measurable (R k))
    (hL : ∀ᵐ ω ∂P, ∀ k, 1 ≤ L k ω) (hR_int : Integrable (R 0) P)
    (hR_id : ∀ k, IdentDistrib (R k) (R 0) P P) :
    ∀ᵐ ω ∂P, Summable fun k ↦ γ ^ discountedRenewalEpoch L k ω * R k ω := by
  have hterm_meas (k : ℕ) : Measurable fun ω ↦ γ ^ discountedRenewalEpoch L k ω * R k ω :=
    (measurable_const.pow (measurable_discountedRenewalEpoch hLm k)).mul (hRm k)
  have hlt := tsum_lintegral_enorm_discountedRenewalTerm_lt_top hγ0 hγ1 hLm hRm hL hR_int hR_id
  have hlint : (∫⁻ ω, ∑' k : ℕ, ‖γ ^ discountedRenewalEpoch L k ω * R k ω‖ₑ ∂P) < ⊤ := by
    rwa [lintegral_tsum fun k ↦ (hterm_meas k).eNorm.aemeasurable]
  have hae : ∀ᵐ ω ∂P, (∑' k : ℕ, ‖γ ^ discountedRenewalEpoch L k ω * R k ω‖ₑ) < ⊤ :=
    ae_lt_top (Measurable.tsum fun k ↦ (hterm_meas k).eNorm) hlint.ne
  filter_upwards [hae] with ω hω
  exact (tsum_eNorm_ne_top_iff_summable_norm.1 hω.ne).of_norm

/-- Integrability of `discountedRenewalSum γ L R` for `0 ≤ γ < 1`, a.s. positive cycle lengths,
and identically distributed integrable cycle rewards. -/
theorem integrable_discountedRenewalSum_of_identDistrib [MeasurableSpace Ω] {P : Measure Ω}
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {L : ℕ → Ω → ℕ}
    {R : ℕ → Ω → ℝ} (hLm : ∀ k, Measurable (L k)) (hRm : ∀ k, Measurable (R k))
    (hL : ∀ᵐ ω ∂P, ∀ k, 1 ≤ L k ω) (hR_int : Integrable (R 0) P)
    (hR_id : ∀ k, IdentDistrib (R k) (R 0) P P) :
    Integrable (discountedRenewalSum γ L R) P := by
  have hterm_meas (k : ℕ) : Measurable fun ω ↦ γ ^ discountedRenewalEpoch L k ω * R k ω :=
    (measurable_const.pow (measurable_discountedRenewalEpoch hLm k)).mul (hRm k)
  have hlt := tsum_lintegral_enorm_discountedRenewalTerm_lt_top hγ0 hγ1 hLm hRm hL hR_int hR_id
  refine ⟨(measurable_discountedRenewalSum γ hLm hRm).aestronglyMeasurable, ?_⟩
  calc ∫⁻ ω, ‖discountedRenewalSum γ L R ω‖ₑ ∂P
      ≤ ∫⁻ ω, ∑' k : ℕ, ‖γ ^ discountedRenewalEpoch L k ω * R k ω‖ₑ ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        rw [discountedRenewalSum_def]
        exact eNorm_tsum_le_tsum_eNorm
    _ = ∑' k : ℕ, ∫⁻ ω, ‖γ ^ discountedRenewalEpoch L k ω * R k ω‖ₑ ∂P :=
        lintegral_tsum fun k ↦ (hterm_meas k).eNorm.aemeasurable
    _ < ⊤ := hlt

end SummabilityAndIntegrability

/-! ### 3. Discounted renewal fixed-point identity and closed-form formula -/

section FixedPoint

variable {Ω : Type*}

/-- Nonnegativity of `∫ ω, γ ^ L₀ ω ∂P` for `0 ≤ γ`. -/
lemma integral_pow_nonneg [MeasurableSpace Ω] {P : Measure Ω} {γ : ℝ} (hγ0 : 0 ≤ γ)
    (L₀ : Ω → ℕ) : 0 ≤ ∫ ω, γ ^ L₀ ω ∂P :=
  integral_nonneg fun ω ↦ pow_nonneg hγ0 (L₀ ω)

/-- Upper bound `∫ ω, γ ^ L₀ ω ∂P ≤ γ` when `0 ≤ γ ≤ 1` and `1 ≤ L₀` almost surely under a
probability measure. -/
theorem integral_pow_le_of_one_le [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {L₀ : Ω → ℕ} (hLm : Measurable L₀)
    (hL : ∀ᵐ ω ∂P, 1 ≤ L₀ ω) :
    ∫ ω, γ ^ L₀ ω ∂P ≤ γ := by
  have hint : Integrable (fun ω ↦ γ ^ L₀ ω) P := by
    refine Integrable.of_bound (measurable_const.pow hLm).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hγ0 _)]
    exact pow_le_one₀ hγ0 hγ1
  calc ∫ ω, γ ^ L₀ ω ∂P
      ≤ ∫ _ : Ω, γ ∂P := by
        refine integral_mono_ae hint (integrable_const γ) ?_
        filter_upwards [hL] with ω hω
        simpa using pow_le_pow_of_le_one hγ0 hγ1 hω
    _ = γ := by simp

/-- Strict contraction `∫ ω, γ ^ L₀ ω ∂P < 1` when `0 ≤ γ < 1` and `1 ≤ L₀` almost surely. -/
theorem integral_pow_lt_one_of_one_le [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {L₀ : Ω → ℕ} (hLm : Measurable L₀)
    (hL : ∀ᵐ ω ∂P, 1 ≤ L₀ ω) :
    ∫ ω, γ ^ L₀ ω ∂P < 1 :=
  (integral_pow_le_of_one_le hγ0 hγ1.le hLm hL).trans_lt hγ1

/-- Positivity `0 < 1 - ∫ ω, γ ^ L₀ ω ∂P` when `0 ≤ γ < 1` and `1 ≤ L₀` almost surely. -/
theorem one_sub_integral_pow_pos_of_one_le [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {L₀ : Ω → ℕ}
    (hLm : Measurable L₀) (hL : ∀ᵐ ω ∂P, 1 ≤ L₀ ω) :
    0 < 1 - ∫ ω, γ ^ L₀ ω ∂P :=
  sub_pos.2 (integral_pow_lt_one_of_one_le hγ0 hγ1 hLm hL)

private lemma ae_forall_one_le_of_identDistrib [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℕ → Ω → ℕ} {R : ℕ → Ω → ℝ}
    (hL : ∀ᵐ ω ∂P, 1 ≤ L 0 ω)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (L k ω, R k ω)) (fun ω ↦ (L 0 ω, R 0 ω)) P P) :
    ∀ᵐ ω ∂P, ∀ k, 1 ≤ L k ω := by
  refine ae_all_iff.2 fun k ↦ ?_
  have hidL : IdentDistrib (L 0) (L k) P P :=
    (hid k).symm.comp measurable_fst
  exact hidL.ae_snd (MeasurableSet.of_discrete) hL

private lemma identDistrib_discountedRenewalSum_shift [MeasurableSpace Ω] {P : Measure Ω}
    (γ : ℝ) {L : ℕ → Ω → ℕ} {R : ℕ → Ω → ℝ}
    (hLm : ∀ k, Measurable (L k)) (hRm : ∀ k, Measurable (R k))
    (hindep : iIndepFun (fun k ω ↦ (L k ω, R k ω)) P)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (L k ω, R k ω)) (fun ω ↦ (L 0 ω, R 0 ω)) P P) :
    IdentDistrib (discountedRenewalSum γ (fun k ↦ L (k + 1)) (fun k ↦ R (k + 1)))
      (discountedRenewalSum γ L R) P P := by
  let Z : ℕ → Ω → ℕ × ℝ := fun k ω ↦ (L k ω, R k ω)
  have hZm : ∀ k, Measurable (Z k) := fun k ↦ (hLm k).prodMk (hRm k)
  have hZ_shift : iIndepFun (fun k ω ↦ Z (k + 1) ω) P :=
    hindep.precomp (g := (· + 1)) (add_left_injective 1)
  have hlaw_orig : (P.map fun ω k ↦ Z k ω) =
      Measure.infinitePi (fun _ : ℕ ↦ P.map (Z 0)) := by
    rw [hindep.map_fun_eq_infinitePi_map hZm]
    simp_rw [Z, fun k ↦ (hid k).map_eq]
  have hlaw_shift : (P.map fun ω k ↦ Z (k + 1) ω) =
      Measure.infinitePi (fun _ : ℕ ↦ P.map (Z 0)) := by
    rw [hZ_shift.map_fun_eq_infinitePi_map (fun k ↦ hZm (k + 1))]
    simp_rw [Z, fun k ↦ (hid (k + 1)).map_eq]
  have hid_seq : IdentDistrib (fun ω k ↦ Z (k + 1) ω) (fun ω k ↦ Z k ω) P P :=
    ⟨(measurable_pi_iff.2 fun k ↦ hZm (k + 1)).aemeasurable,
     (measurable_pi_iff.2 hZm).aemeasurable,
     hlaw_shift.trans hlaw_orig.symm⟩
  let F : (ℕ → ℕ × ℝ) → ℝ :=
    fun z ↦ discountedRenewalSum γ (fun k _ ↦ (z k).1) (fun k _ ↦ (z k).2) ()
  have hFm : Measurable F :=
    measurable_discountedRenewalSum γ
      (fun k ↦ measurable_fst.comp (measurable_pi_apply k))
      (fun k ↦ measurable_snd.comp (measurable_pi_apply k))
  have hcomp1 : F ∘ (fun ω k ↦ Z (k + 1) ω) =
      discountedRenewalSum γ (fun k ↦ L (k + 1)) (fun k ↦ R (k + 1)) := by
    ext ω
    simp [F, Z, discountedRenewalSum_def, discountedRenewalEpoch_def]
  have hcomp0 : F ∘ (fun ω k ↦ Z k ω) = discountedRenewalSum γ L R := by
    ext ω
    simp [F, Z, discountedRenewalSum_def, discountedRenewalEpoch_def]
  rw [← hcomp1, ← hcomp0]
  exact hid_seq.comp hFm

private lemma indepFun_pow_zero_discountedRenewalSum_shift [MeasurableSpace Ω] {P : Measure Ω}
    (γ : ℝ) {L : ℕ → Ω → ℕ} {R : ℕ → Ω → ℝ}
    (hLm : ∀ k, Measurable (L k)) (hRm : ∀ k, Measurable (R k))
    (hindep : iIndepFun (fun k ω ↦ (L k ω, R k ω)) P) :
    IndepFun (fun ω ↦ γ ^ L 0 ω)
      (discountedRenewalSum γ (fun k ↦ L (k + 1)) (fun k ↦ R (k + 1))) P := by
  let Z : ℕ → Ω → ℕ × ℝ := fun k ω ↦ (L k ω, R k ω)
  have hZm : ∀ k, Measurable (Z k) := fun k ↦ (hLm k).prodMk (hRm k)
  have hdisj : Disjoint ({0} : Set ℕ) (Set.Ici 1) := by
    rw [Set.disjoint_iff]
    intro k ⟨hk0, hk1⟩
    simp only [Set.mem_singleton_iff] at hk0
    simp only [Set.mem_Ici] at hk1
    omega
  have hindepST := hindep.indepFun_set ({0} : Set ℕ) (Set.Ici 1) hdisj hZm
  let idx0 : ({0} : Set ℕ) := ⟨0, Set.mem_singleton 0⟩
  let idx1 : ℕ → (Set.Ici (1 : ℕ)) := fun k ↦ ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k)⟩
  let f₀ : (({0} : Set ℕ) → ℕ × ℝ) → ℝ := fun x ↦ γ ^ (x idx0).1
  let f₁ : ((Set.Ici (1 : ℕ) : Set ℕ) → ℕ × ℝ) → ℝ :=
    fun y ↦ discountedRenewalSum γ (fun k _ ↦ (y (idx1 k)).1) (fun k _ ↦ (y (idx1 k)).2) ()
  have hf₀m : Measurable f₀ :=
    measurable_const.pow (measurable_fst.comp (measurable_pi_apply idx0))
  have hf₁m : Measurable f₁ :=
    measurable_discountedRenewalSum γ
      (fun k ↦ measurable_fst.comp (measurable_pi_apply (idx1 k)))
      (fun k ↦ measurable_snd.comp (measurable_pi_apply (idx1 k)))
  have hcomp0 : (fun ω ↦ γ ^ L 0 ω) = f₀ ∘ fun ω (i : ({0} : Set ℕ)) ↦ Z i ω := by
    ext ω
    simp [f₀, idx0, Z]
  have hcomp1 : discountedRenewalSum γ (fun k ↦ L (k + 1)) (fun k ↦ R (k + 1)) =
      f₁ ∘ fun ω (i : Set.Ici (1 : ℕ)) ↦ Z i ω := by
    ext ω
    simp [f₁, idx1, Z, discountedRenewalSum_def, discountedRenewalEpoch_def]
  rw [hcomp0, hcomp1]
  exact hindepST.comp hf₀m hf₁m

/-- **Discounted Renewal Fixed-Point Identity**: for i.i.d. renewal cycle pairs `(L k, R k)`
with a.s. positive cycle lengths, integrable cycle reward `R 0`, and `0 ≤ γ < 1`, the expected
discounted reward satisfies `V = E[R 0] + E[γ ^ L 0] * V`. -/
theorem discountedRenewalValue_eq_add_mul [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {L : ℕ → Ω → ℕ}
    {R : ℕ → Ω → ℝ} (hLm : ∀ k, Measurable (L k)) (hRm : ∀ k, Measurable (R k))
    (hL : ∀ᵐ ω ∂P, 1 ≤ L 0 ω) (hR_int : Integrable (R 0) P)
    (hindep : iIndepFun (fun k ω ↦ (L k ω, R k ω)) P)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (L k ω, R k ω)) (fun ω ↦ (L 0 ω, R 0 ω)) P P) :
    discountedRenewalValue P γ L R =
      (∫ ω, R 0 ω ∂P) + (∫ ω, γ ^ L 0 ω ∂P) * discountedRenewalValue P γ L R := by
  have hL_all : ∀ᵐ ω ∂P, ∀ k, 1 ≤ L k ω := ae_forall_one_le_of_identDistrib hL hid
  have hid_R : ∀ k, IdentDistrib (R k) (R 0) P P := fun k ↦ (hid k).comp measurable_snd
  have hae_sum : ∀ᵐ ω ∂P, Summable fun k ↦ γ ^ discountedRenewalEpoch L k ω * R k ω :=
    ae_summable_discountedRenewalTerm_of_identDistrib hγ0 hγ1 hLm hRm hL_all hR_int hid_R
  have hshift_int : Integrable
      (discountedRenewalSum γ (fun k ↦ L (k + 1)) (fun k ↦ R (k + 1))) P := by
    refine integrable_discountedRenewalSum_of_identDistrib hγ0 hγ1 (fun k ↦ hLm (k + 1))
      (fun k ↦ hRm (k + 1)) ?_ ((hid_R 1).symm.integrable_snd hR_int) fun k ↦
      (hid_R (k + 1)).trans (hid_R 1).symm
    filter_upwards [hL_all] with ω hω k
    exact hω (k + 1)
  have hpow_int : Integrable (fun ω ↦ γ ^ L 0 ω) P := by
    refine Integrable.of_bound (measurable_const.pow (hLm 0)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hγ0 _)]
    exact pow_le_one₀ hγ0 hγ1.le
  have hindep_prod := indepFun_pow_zero_discountedRenewalSum_shift γ hLm hRm hindep
  have hmul_int : Integrable (fun ω ↦ γ ^ L 0 ω *
      discountedRenewalSum γ (fun k ↦ L (k + 1)) (fun k ↦ R (k + 1)) ω) P :=
    hindep_prod.integrable_mul hpow_int hshift_int
  have hae_eq : discountedRenewalSum γ L R =ᵐ[P] fun ω ↦
      R 0 ω + γ ^ L 0 ω *
        discountedRenewalSum γ (fun k ↦ L (k + 1)) (fun k ↦ R (k + 1)) ω := by
    filter_upwards [hae_sum] with ω hω
    exact discountedRenewalSum_eq_add_mul hω
  have h_eq_shift :
      ∫ ω, discountedRenewalSum γ (fun k ↦ L (k + 1)) (fun k ↦ R (k + 1)) ω ∂P =
        discountedRenewalValue P γ L R :=
    (identDistrib_discountedRenewalSum_shift γ hLm hRm hindep hid).integral_eq
  calc discountedRenewalValue P γ L R
      = ∫ ω, discountedRenewalSum γ L R ω ∂P := rfl
    _ = ∫ ω, (R 0 ω + γ ^ L 0 ω *
          discountedRenewalSum γ (fun k ↦ L (k + 1)) (fun k ↦ R (k + 1)) ω) ∂P :=
        integral_congr_ae hae_eq
    _ = (∫ ω, R 0 ω ∂P) +
          ∫ ω, γ ^ L 0 ω *
            discountedRenewalSum γ (fun k ↦ L (k + 1)) (fun k ↦ R (k + 1)) ω ∂P :=
        integral_add hR_int hmul_int
    _ = (∫ ω, R 0 ω ∂P) +
          (∫ ω, γ ^ L 0 ω ∂P) *
            ∫ ω, discountedRenewalSum γ (fun k ↦ L (k + 1)) (fun k ↦ R (k + 1)) ω ∂P := by
        congr 1
        exact hindep_prod.integral_fun_mul_eq_mul_integral
          hpow_int.aestronglyMeasurable hshift_int.aestronglyMeasurable
    _ = (∫ ω, R 0 ω ∂P) + (∫ ω, γ ^ L 0 ω ∂P) * discountedRenewalValue P γ L R := by
        rw [h_eq_shift]

/-- **Discounted Renewal Closed-Form Formula**: under i.i.d. renewal cycle pairs `(L k, R k)`
with a.s. positive cycle lengths, integrable reward `R 0`, and `0 ≤ γ < 1`,
`discountedRenewalValue P γ L R = (∫ ω, R 0 ω ∂P) / (1 - ∫ ω, γ ^ L 0 ω ∂P)`. -/
theorem discountedRenewalValue_eq_div [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {L : ℕ → Ω → ℕ}
    {R : ℕ → Ω → ℝ} (hLm : ∀ k, Measurable (L k)) (hRm : ∀ k, Measurable (R k))
    (hL : ∀ᵐ ω ∂P, 1 ≤ L 0 ω) (hR_int : Integrable (R 0) P)
    (hindep : iIndepFun (fun k ω ↦ (L k ω, R k ω)) P)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (L k ω, R k ω)) (fun ω ↦ (L 0 ω, R 0 ω)) P P) :
    discountedRenewalValue P γ L R = (∫ ω, R 0 ω ∂P) / (1 - ∫ ω, γ ^ L 0 ω ∂P) := by
  have hfp := discountedRenewalValue_eq_add_mul hγ0 hγ1 hLm hRm hL hR_int hindep hid
  have hpos := one_sub_integral_pow_pos_of_one_le hγ0 hγ1 (hLm 0) hL
  refine eq_div_of_mul_eq hpos.ne' ?_
  linarith

/-- `HasLaw` variant of `discountedRenewalValue_eq_add_mul`. -/
theorem discountedRenewalValue_eq_add_mul_of_hasLaw [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {L : ℕ → Ω → ℕ}
    {R : ℕ → Ω → ℝ} {μ : Measure (ℕ × ℝ)} (hLm : ∀ k, Measurable (L k))
    (hRm : ∀ k, Measurable (R k)) (hL : ∀ᵐ ω ∂P, 1 ≤ L 0 ω) (hR_int : Integrable (R 0) P)
    (hindep : iIndepFun (fun k ω ↦ (L k ω, R k ω)) P)
    (hlaw : ∀ k, HasLaw (fun ω ↦ (L k ω, R k ω)) μ P) :
    discountedRenewalValue P γ L R =
      (∫ ω, R 0 ω ∂P) + (∫ ω, γ ^ L 0 ω ∂P) * discountedRenewalValue P γ L R :=
  discountedRenewalValue_eq_add_mul hγ0 hγ1 hLm hRm hL hR_int hindep
    fun k ↦ (hlaw k).identDistrib (hlaw 0)

/-- `HasLaw` variant of `discountedRenewalValue_eq_div`. -/
theorem discountedRenewalValue_eq_div_of_hasLaw [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {L : ℕ → Ω → ℕ}
    {R : ℕ → Ω → ℝ} {μ : Measure (ℕ × ℝ)} (hLm : ∀ k, Measurable (L k))
    (hRm : ∀ k, Measurable (R k)) (hL : ∀ᵐ ω ∂P, 1 ≤ L 0 ω) (hR_int : Integrable (R 0) P)
    (hindep : iIndepFun (fun k ω ↦ (L k ω, R k ω)) P)
    (hlaw : ∀ k, HasLaw (fun ω ↦ (L k ω, R k ω)) μ P) :
    discountedRenewalValue P γ L R = (∫ ω, R 0 ω ∂P) / (1 - ∫ ω, γ ^ L 0 ω ∂P) :=
  discountedRenewalValue_eq_div hγ0 hγ1 hLm hRm hL hR_int hindep
    fun k ↦ (hlaw k).identDistrib (hlaw 0)

end FixedPoint

/-! ### 4. Finite-horizon discounted truncation error bounds -/

section Truncation

variable {Ω : Type*}

/-- Finite-horizon truncation error bound for any bounded discounted sequence:
`|(∑' t, γ ^ t * c t) - ∑ t ∈ Finset.range (T + 1), γ ^ t * c t| ≤ B * γ ^ (T + 1) / (1 - γ)`. -/
theorem abs_tsum_pow_mul_sub_sum_le {γ B : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {c : ℕ → ℝ} (hc : ∀ t, |c t| ≤ B) (T : ℕ) :
    |(∑' t : ℕ, γ ^ t * c t) - ∑ t ∈ Finset.range (T + 1), γ ^ t * c t| ≤
      B * γ ^ (T + 1) / (1 - γ) := by
  have hsum : Summable fun t : ℕ ↦ γ ^ t * c t := by
    refine Summable.of_norm_bounded (g := fun t ↦ B * γ ^ t)
      ((summable_geometric_of_lt_one hγ0 hγ1).mul_left B) fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hγ0, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hc t) (pow_nonneg hγ0 t)
  have hsplit := hsum.sum_add_tsum_nat_add (T + 1)
  have hdiff :
      (∑' t : ℕ, γ ^ t * c t) - ∑ t ∈ Finset.range (T + 1), γ ^ t * c t =
        ∑' k : ℕ, γ ^ (k + (T + 1)) * c (k + (T + 1)) := by
    linarith
  have htail_sum : Summable fun k : ℕ ↦ ‖γ ^ (k + (T + 1)) * c (k + (T + 1))‖ :=
    ((summable_nat_add_iff (T + 1)).2 hsum).norm
  have hgeom_tail : Summable fun k : ℕ ↦ B * γ ^ (T + 1) * γ ^ k :=
    (summable_geometric_of_lt_one hγ0 hγ1).mul_left (B * γ ^ (T + 1))
  have hle : ∀ k : ℕ, ‖γ ^ (k + (T + 1)) * c (k + (T + 1))‖ ≤ B * γ ^ (T + 1) * γ ^ k := by
    intro k
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hγ0, pow_add, mul_comm (γ ^ k),
      mul_assoc]
    have hpow : 0 ≤ γ ^ (T + 1) * γ ^ k := mul_nonneg (pow_nonneg hγ0 _) (pow_nonneg hγ0 _)
    calc γ ^ (T + 1) * (γ ^ k * |c (k + (T + 1))|)
        = (γ ^ (T + 1) * γ ^ k) * |c (k + (T + 1))| := by ring
      _ ≤ (γ ^ (T + 1) * γ ^ k) * B := mul_le_mul_of_nonneg_left (hc _) hpow
      _ = B * γ ^ (T + 1) * γ ^ k := by ring
  rw [hdiff, ← Real.norm_eq_abs]
  calc ‖∑' k : ℕ, γ ^ (k + (T + 1)) * c (k + (T + 1))‖
      ≤ ∑' k : ℕ, ‖γ ^ (k + (T + 1)) * c (k + (T + 1))‖ := norm_tsum_le_tsum_norm htail_sum
    _ ≤ ∑' k : ℕ, B * γ ^ (T + 1) * γ ^ k := htail_sum.tsum_le_tsum hle hgeom_tail
    _ = B * γ ^ (T + 1) / (1 - γ) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hγ0 hγ1, div_eq_mul_inv]

/-- Pathwise finite-horizon truncation error bound for `discountedRenewalSum`. -/
theorem abs_discountedRenewalSum_sub_partialSum_le {γ B : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {L : ℕ → Ω → ℕ} {R : ℕ → Ω → ℝ} {ω : Ω} (hL : ∀ k, 1 ≤ L k ω)
    (hR : ∀ k, |R k ω| ≤ B) (T : ℕ) :
    |discountedRenewalSum γ L R ω - discountedRenewalPartialSum γ L R (T + 1) ω| ≤
      B * γ ^ (T + 1) / (1 - γ) := by
  have hsum := summable_discountedRenewalTerm hγ0 hγ1 hL hR
  have hsplit := hsum.sum_add_tsum_nat_add (T + 1)
  have hdiff :
      discountedRenewalSum γ L R ω - discountedRenewalPartialSum γ L R (T + 1) ω =
        ∑' k : ℕ, γ ^ discountedRenewalEpoch L (k + (T + 1)) ω * R (k + (T + 1)) ω := by
    rw [discountedRenewalSum_def, discountedRenewalPartialSum_def]
    linarith
  have htail_sum :
      Summable fun k : ℕ ↦ ‖γ ^ discountedRenewalEpoch L (k + (T + 1)) ω * R (k + (T + 1)) ω‖ :=
    ((summable_nat_add_iff (T + 1)).2 hsum).norm
  have hgeom_tail : Summable fun k : ℕ ↦ B * γ ^ (T + 1) * γ ^ k :=
    (summable_geometric_of_lt_one hγ0 hγ1).mul_left (B * γ ^ (T + 1))
  have hle : ∀ k : ℕ,
      ‖γ ^ discountedRenewalEpoch L (k + (T + 1)) ω * R (k + (T + 1)) ω‖ ≤
        B * γ ^ (T + 1) * γ ^ k := by
    intro k
    calc ‖γ ^ discountedRenewalEpoch L (k + (T + 1)) ω * R (k + (T + 1)) ω‖
        ≤ γ ^ (k + (T + 1)) * |R (k + (T + 1)) ω| :=
          norm_discountedRenewalTerm_le hγ0 hγ1.le fun i _ ↦ hL i
      _ ≤ γ ^ (k + (T + 1)) * B := mul_le_mul_of_nonneg_left (hR _) (pow_nonneg hγ0 _)
      _ = B * γ ^ (T + 1) * γ ^ k := by rw [pow_add]; ring
  rw [hdiff, ← Real.norm_eq_abs]
  calc ‖∑' k : ℕ, γ ^ discountedRenewalEpoch L (k + (T + 1)) ω * R (k + (T + 1)) ω‖
      ≤ ∑' k : ℕ, ‖γ ^ discountedRenewalEpoch L (k + (T + 1)) ω * R (k + (T + 1)) ω‖ :=
        norm_tsum_le_tsum_norm htail_sum
    _ ≤ ∑' k : ℕ, B * γ ^ (T + 1) * γ ^ k := htail_sum.tsum_le_tsum hle hgeom_tail
    _ = B * γ ^ (T + 1) / (1 - γ) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hγ0 hγ1, div_eq_mul_inv]

/-- Expected finite-horizon truncation error bound for `discountedRenewalValue`. -/
theorem abs_discountedRenewalValue_sub_integral_partialSum_le [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ B : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {L : ℕ → Ω → ℕ} {R : ℕ → Ω → ℝ} (hLm : ∀ k, Measurable (L k))
    (hRm : ∀ k, Measurable (R k)) (hL : ∀ᵐ ω ∂P, ∀ k, 1 ≤ L k ω)
    (hR : ∀ k ω, |R k ω| ≤ B) (T : ℕ) :
    |discountedRenewalValue P γ L R -
        ∫ ω, discountedRenewalPartialSum γ L R (T + 1) ω ∂P| ≤
      B * γ ^ (T + 1) / (1 - γ) := by
  have hint_sum : Integrable (discountedRenewalSum γ L R) P :=
    integrable_discountedRenewalSum hγ0 hγ1 hLm hRm hL hR
  have hint_part : Integrable (discountedRenewalPartialSum γ L R (T + 1)) P := by
    refine Integrable.of_bound
      (measurable_discountedRenewalPartialSum γ hLm hRm (T + 1)).aestronglyMeasurable
      ((T + 1 : ℕ) * B) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, discountedRenewalPartialSum_def]
    calc |∑ k ∈ Finset.range (T + 1), γ ^ discountedRenewalEpoch L k ω * R k ω|
        ≤ ∑ k ∈ Finset.range (T + 1), |γ ^ discountedRenewalEpoch L k ω * R k ω| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range (T + 1), B := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul, abs_pow, abs_of_nonneg hγ0]
          exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hγ0 hγ1.le)).trans (hR k ω)
      _ = ((T + 1 : ℕ) : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [discountedRenewalValue_def, ← integral_sub hint_sum hint_part, ← Real.norm_eq_abs]
  calc ‖∫ ω, (discountedRenewalSum γ L R ω - discountedRenewalPartialSum γ L R (T + 1) ω) ∂P‖
      ≤ ∫ ω, ‖discountedRenewalSum γ L R ω - discountedRenewalPartialSum γ L R (T + 1) ω‖ ∂P :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Ω, (B * γ ^ (T + 1) / (1 - γ)) ∂P := by
        refine integral_mono_ae (hint_sum.sub hint_part).norm (integrable_const _) ?_
        filter_upwards [hL] with ω hLω
        rw [Real.norm_eq_abs]
        exact abs_discountedRenewalSum_sub_partialSum_le hγ0 hγ1 hLω (fun k ↦ hR k ω) T
    _ = B * γ ^ (T + 1) / (1 - γ) := by simp

/-- Logarithmic horizon threshold ensuring `B * γ ^ (T + 1) / (1 - γ) < ξ`. -/
theorem pow_div_one_sub_lt_of_log_lt {γ B ξ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hB : 0 < B)
    (hξ : 0 < ξ) {T : ℕ}
    (hT : Real.log (ξ * (1 - γ) / B) / Real.log γ - 1 < (T : ℝ)) :
    B * γ ^ (T + 1) / (1 - γ) < ξ := by
  have hlogγ_neg : Real.log γ < 0 := (Real.log_neg_iff hγ0).2 hγ1
  have h1γ_pos : 0 < 1 - γ := sub_pos.2 hγ1
  have harg_pos : 0 < ξ * (1 - γ) / B := div_pos (mul_pos hξ h1γ_pos) hB
  have hstep1 : Real.log (ξ * (1 - γ) / B) / Real.log γ < ((T + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hstep2 : ((T + 1 : ℕ) : ℝ) * Real.log γ < Real.log (ξ * (1 - γ) / B) := by
    have hmul := mul_lt_mul_of_neg_right hstep1 hlogγ_neg
    rwa [div_mul_cancel₀ _ hlogγ_neg.ne] at hmul
  rw [← Real.log_pow] at hstep2
  have hexp : γ ^ (T + 1) < ξ * (1 - γ) / B := by
    have h := Real.exp_lt_exp.2 hstep2
    rwa [Real.exp_log (pow_pos hγ0 (T + 1)), Real.exp_log harg_pos] at h
  calc B * γ ^ (T + 1) / (1 - γ)
      < B * (ξ * (1 - γ) / B) / (1 - γ) := by gcongr
    _ = ξ := by
        rw [mul_div_cancel₀ _ hB.ne', mul_div_cancel_right₀ _ h1γ_pos.ne']

end Truncation

/-! ### 5. Vanishing-discount average-cost limit -/

section VanishingDiscount

variable {Ω : Type*}

/-- **Vanishing-Discount Limit**: for an integrable cycle-length random variable `L₀ ≥ 1` a.s.
under a probability measure `P` and any scalar `r : ℝ`,
`(1 - γ) * r / (1 - ∫ ω, γ ^ L₀ ω ∂P) → r / ∫ ω, (L₀ ω : ℝ) ∂P` as `γ → 1⁻`. -/
theorem tendsto_one_sub_mul_div_one_sub_integral_pow [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L₀ : Ω → ℕ} (hLm : Measurable L₀) (hL : ∀ᵐ ω ∂P, 1 ≤ L₀ ω)
    (hLint : Integrable (fun ω ↦ (L₀ ω : ℝ)) P) (r : ℝ) :
    Tendsto (fun γ : ℝ ↦ (1 - γ) * r / (1 - ∫ ω, γ ^ L₀ ω ∂P))
      (𝓝[<] 1) (𝓝 (r / ∫ ω, (L₀ ω : ℝ) ∂P)) := by
  let g : ℝ → Ω → ℝ := fun γ ω ↦ ∑ j ∈ Finset.range (L₀ ω), γ ^ j
  have hg_meas (γ : ℝ) : Measurable (g γ) := by
    let φ : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range n, γ ^ j
    exact (measurable_of_countable φ).comp hLm
  have hbound : ∀ᶠ γ in 𝓝[<] (1 : ℝ), ∀ᵐ ω ∂P, ‖g γ ω‖ ≤ (L₀ ω : ℝ) := by
    refine Eventually.mono (Ioo_mem_nhdsLT one_pos) fun γ hγ ↦ Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_eq_abs]
    calc |∑ j ∈ Finset.range (L₀ ω), γ ^ j|
        ≤ ∑ j ∈ Finset.range (L₀ ω), |γ ^ j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range (L₀ ω), (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_pow, abs_of_nonneg hγ.1.le]
          exact pow_le_one₀ hγ.1.le hγ.2.le
      _ = (L₀ ω : ℝ) := by simp
  have hlim_pt : ∀ᵐ ω ∂P, Tendsto (fun γ ↦ g γ ω) (𝓝[<] (1 : ℝ)) (𝓝 (L₀ ω : ℝ)) := by
    refine Eventually.of_forall fun ω ↦ ?_
    have hlim1 : Tendsto (fun γ : ℝ ↦ ∑ j ∈ Finset.range (L₀ ω), γ ^ j)
        (𝓝 1) (𝓝 (∑ _j ∈ Finset.range (L₀ ω), (1 : ℝ) ^ _j)) :=
      tendsto_finsetSum _ fun j _ ↦ (continuous_pow j).continuousAt.tendsto
    have hval : (∑ _j ∈ Finset.range (L₀ ω), (1 : ℝ) ^ _j) = (L₀ ω : ℝ) := by simp
    rw [hval] at hlim1
    exact hlim1.mono_left nhdsWithin_le_nhds
  have h_int_lim : Tendsto (fun γ ↦ ∫ ω, g γ ω ∂P) (𝓝[<] (1 : ℝ))
      (𝓝 (∫ ω, (L₀ ω : ℝ) ∂P)) :=
    tendsto_integral_filter_of_dominated_convergence (fun ω ↦ (L₀ ω : ℝ))
      (Eventually.of_forall fun γ ↦ (hg_meas γ).aestronglyMeasurable) hbound hLint hlim_pt
  have hL_ge_one : 1 ≤ ∫ ω, (L₀ ω : ℝ) ∂P := by
    calc (1 : ℝ) = ∫ _ : Ω, (1 : ℝ) ∂P := by simp
      _ ≤ ∫ ω, (L₀ ω : ℝ) ∂P := by
          refine integral_mono_ae (integrable_const 1) hLint ?_
          filter_upwards [hL] with ω hω
          exact_mod_cast hω
  have hL_ne : ∫ ω, (L₀ ω : ℝ) ∂P ≠ 0 := (zero_lt_one.trans_le hL_ge_one).ne'
  have hdiv_lim : Tendsto (fun γ ↦ r / ∫ ω, g γ ω ∂P) (𝓝[<] (1 : ℝ))
      (𝓝 (r / ∫ ω, (L₀ ω : ℝ) ∂P)) :=
    tendsto_const_nhds.div h_int_lim hL_ne
  refine hdiv_lim.congr' ?_
  refine Eventually.mono (Ioo_mem_nhdsLT one_pos) fun γ hγ ↦ ?_
  dsimp only
  have hpow_int : Integrable (fun ω ↦ γ ^ L₀ ω) P := by
    refine Integrable.of_bound (measurable_const.pow hLm).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hγ.1.le _)]
    exact pow_le_one₀ hγ.1.le hγ.2.le
  have hg_int : Integrable (g γ) P := by
    refine hLint.mono' (hg_meas γ).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |∑ j ∈ Finset.range (L₀ ω), γ ^ j|
        ≤ ∑ j ∈ Finset.range (L₀ ω), |γ ^ j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range (L₀ ω), (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_pow, abs_of_nonneg hγ.1.le]
          exact pow_le_one₀ hγ.1.le hγ.2.le
      _ = (L₀ ω : ℝ) := by simp
  have hden_eq : 1 - ∫ ω, γ ^ L₀ ω ∂P = (1 - γ) * ∫ ω, g γ ω ∂P := by
    calc 1 - ∫ ω, γ ^ L₀ ω ∂P
        = (∫ _ : Ω, (1 : ℝ) ∂P) - ∫ ω, γ ^ L₀ ω ∂P := by simp
      _ = ∫ ω, (1 - γ ^ L₀ ω) ∂P := (integral_sub (integrable_const 1) hpow_int).symm
      _ = ∫ ω, (1 - γ) * g γ ω ∂P := by
          congr 1 with ω
          exact (mul_neg_geom_sum γ (L₀ ω)).symm
      _ = (1 - γ) * ∫ ω, g γ ω ∂P := integral_const_mul (1 - γ) (g γ)
  have h1γ_ne : 1 - γ ≠ 0 := (sub_pos.2 hγ.2).ne'
  rw [hden_eq, mul_div_mul_left _ _ h1γ_ne]

/-- **Vanishing-Discount Renewal-Reward Limit**: for i.i.d. renewal cycle pairs `(L k, R k)`
with integrable `L 0 ≥ 1` a.s. and integrable `R 0`,
`(1 - γ) * discountedRenewalValue P γ L R → (∫ ω, R 0 ω ∂P) / (∫ ω, (L 0 ω : ℝ) ∂P)`
as `γ → 1⁻`. -/
theorem tendsto_one_sub_mul_discountedRenewalValue [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : ℕ → Ω → ℕ} {R : ℕ → Ω → ℝ}
    (hLm : ∀ k, Measurable (L k)) (hRm : ∀ k, Measurable (R k)) (hL : ∀ᵐ ω ∂P, 1 ≤ L 0 ω)
    (hLint : Integrable (fun ω ↦ (L 0 ω : ℝ)) P) (hR_int : Integrable (R 0) P)
    (hindep : iIndepFun (fun k ω ↦ (L k ω, R k ω)) P)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (L k ω, R k ω)) (fun ω ↦ (L 0 ω, R 0 ω)) P P) :
    Tendsto (fun γ : ℝ ↦ (1 - γ) * discountedRenewalValue P γ L R)
      (𝓝[<] 1) (𝓝 ((∫ ω, R 0 ω ∂P) / ∫ ω, (L 0 ω : ℝ) ∂P)) := by
  refine (tendsto_one_sub_mul_div_one_sub_integral_pow (hLm 0) hL hLint
    (∫ ω, R 0 ω ∂P)).congr' ?_
  refine Eventually.mono (Ioo_mem_nhdsLT one_pos) fun γ hγ ↦ ?_
  dsimp only
  rw [discountedRenewalValue_eq_div hγ.1.le hγ.2 hLm hRm hL hR_int hindep hid, mul_div_assoc']

end VanishingDiscount

/-! ### 6. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

variable {Ω : Type*}

/-- Deterministic unit-cycle witness: pathwise discounted sum equals `c / (1 - γ)`. -/
theorem discountedRenewalSum_const_one {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (c : ℝ)
    (ω : Ω) :
    discountedRenewalSum γ (fun _ _ ↦ (1 : ℕ)) (fun _ _ ↦ c) ω = c / (1 - γ) := by
  simp only [discountedRenewalSum_def, discountedRenewalEpoch_const_one]
  rw [tsum_mul_right, tsum_geometric_of_lt_one hγ0 hγ1, mul_comm, div_eq_mul_inv]

/-- Deterministic unit-cycle witness: expected discounted value equals `c / (1 - γ)` on any
probability space. -/
theorem discountedRenewalValue_const_one [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (c : ℝ) :
    discountedRenewalValue P γ (fun _ _ ↦ (1 : ℕ)) (fun _ _ ↦ c) = c / (1 - γ) := by
  simp [discountedRenewalValue_def, discountedRenewalSum_const_one hγ0 hγ1 c]

/-- Moment generating function evaluation `∫ n, γ ^ (n + 1) ∂(geometricMeasure p)` for a
shifted geometric cycle length `n + 1` with `0 < p`. -/
theorem integral_pow_succ_geometricMeasure {p : unitInterval} (hp0 : 0 < (p : ℝ)) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∫ n : ℕ, γ ^ (n + 1) ∂(geometricMeasure p) = (p : ℝ) * γ / (1 - (1 - (p : ℝ)) * γ) := by
  have hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hp0
  have hp_le : (p : ℝ) ≤ 1 := p.property.2
  have h1p0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.2 hp_le
  have h1p1 : 1 - (p : ℝ) < 1 := sub_lt_self 1 hp0
  have hr0 : 0 ≤ (1 - (p : ℝ)) * γ := mul_nonneg h1p0 hγ0
  have hr1 : (1 - (p : ℝ)) * γ < 1 := by
    calc (1 - (p : ℝ)) * γ ≤ 1 * γ := mul_le_mul_of_nonneg_right h1p1.le hγ0
      _ = γ := one_mul γ
      _ < 1 := hγ1
  rw [integral_geometricMeasure hp_ne]
  have hterm : (fun n : ℕ ↦ ((1 - (p : ℝ)) ^ n * (p : ℝ)) • γ ^ (n + 1)) =
      fun n : ℕ ↦ ((p : ℝ) * γ) * ((1 - (p : ℝ)) * γ) ^ n := by
    ext n
    rw [smul_eq_mul, pow_succ', mul_pow]
    ring
  rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

/-- Shifted geometric renewal witness on the canonical product space
`Measure.infinitePi (fun _ ↦ geometricMeasure p)` with cycle lengths `L k ω = ω k + 1` and
constant reward `r`:
`discountedRenewalValue P γ L (fun _ _ ↦ r) = r * (1 - (1 - p) * γ) / (1 - γ)`. -/
theorem discountedRenewalValue_infinitePi_geometricMeasure {p : unitInterval} (hp0 : 0 < (p : ℝ))
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (r : ℝ) :
    discountedRenewalValue (Measure.infinitePi fun _ : ℕ ↦ geometricMeasure p) γ
      (fun k (ω : ℕ → ℕ) ↦ ω k + 1) (fun _ _ ↦ r) =
      r * (1 - (1 - (p : ℝ)) * γ) / (1 - γ) := by
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ geometricMeasure p
  let L : ℕ → (ℕ → ℕ) → ℕ := fun k ω ↦ ω k + 1
  let R : ℕ → (ℕ → ℕ) → ℝ := fun _ _ ↦ r
  have hLm : ∀ k, Measurable (L k) := fun k ↦ (measurable_pi_apply k).add_const 1
  have hRm : ∀ k, Measurable (R k) := fun _ ↦ measurable_const
  have hL : ∀ᵐ ω ∂P, 1 ≤ L 0 ω := Eventually.of_forall fun ω ↦ Nat.succ_pos (ω 0)
  have hR_int : Integrable (R 0) P := integrable_const r
  have hindep : iIndepFun (fun k ω ↦ (L k ω, R k ω)) P :=
    iIndepFun_infinitePi (X := fun _ n ↦ (n + 1, r)) fun _ ↦
      (measurable_id.add_const 1).prodMk measurable_const
  have hlaw_eval (k : ℕ) : HasLaw (fun ω : ℕ → ℕ ↦ ω k) (geometricMeasure p) P :=
    ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  have hid : ∀ k, IdentDistrib (fun ω ↦ (L k ω, R k ω)) (fun ω ↦ (L 0 ω, R 0 ω)) P P := by
    intro k
    have hid_eval : IdentDistrib (fun ω : ℕ → ℕ ↦ ω k) (fun ω : ℕ → ℕ ↦ ω 0) P P :=
      (hlaw_eval k).identDistrib (hlaw_eval 0)
    exact hid_eval.comp ((measurable_id.add_const 1).prodMk measurable_const)
  have hmain := discountedRenewalValue_eq_div hγ0 hγ1 hLm hRm hL hR_int hindep hid
  have hR0 : ∫ ω, R 0 ω ∂P = r := by simp [R]
  have hL0 : ∫ ω, γ ^ L 0 ω ∂P = (p : ℝ) * γ / (1 - (1 - (p : ℝ)) * γ) := by
    have hcomp : (fun ω : ℕ → ℕ ↦ γ ^ L 0 ω) = (fun n : ℕ ↦ γ ^ (n + 1)) ∘ (fun ω ↦ ω 0) := rfl
    have hmeas_pow : AEStronglyMeasurable (fun n : ℕ ↦ γ ^ (n + 1)) (geometricMeasure p) :=
      (measurable_const.pow (measurable_id.add_const 1)).aestronglyMeasurable
    rw [hcomp, (hlaw_eval 0).integral_comp hmeas_pow]
    exact integral_pow_succ_geometricMeasure hp0 hγ0 hγ1
  have hden_ne : 1 - (1 - (p : ℝ)) * γ ≠ 0 := by
    have h1p1 : 1 - (p : ℝ) < 1 := sub_lt_self 1 hp0
    have hprod : (1 - (p : ℝ)) * γ < 1 :=
      (mul_le_mul_of_nonneg_right h1p1.le hγ0).trans_lt (by simpa using hγ1)
    exact (sub_pos.2 hprod).ne'
  have h1_sub_L0 :
      1 - (p : ℝ) * γ / (1 - (1 - (p : ℝ)) * γ) =
        (1 - γ) / (1 - (1 - (p : ℝ)) * γ) := by
    rw [one_sub_div hden_ne]
    congr 1
    ring
  rw [hmain, hR0, hL0, h1_sub_L0, div_div_eq_mul_div]

/-- Concrete non-vacuity witness at `p = 1 / 2` (`0 < p < 1`). -/
theorem discountedRenewalValue_infinitePi_geometricMeasure_half {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (r : ℝ) :
    discountedRenewalValue
      (Measure.infinitePi fun _ : ℕ ↦ geometricMeasure (⟨1 / 2, by norm_num⟩ : unitInterval))
      γ (fun k (ω : ℕ → ℕ) ↦ ω k + 1) (fun _ _ ↦ r) =
      r * (1 - γ / 2) / (1 - γ) := by
  have h := discountedRenewalValue_infinitePi_geometricMeasure
    (p := (⟨1 / 2, by norm_num⟩ : unitInterval)) (by norm_num) hγ0 hγ1 r
  rw [h]
  norm_num
  ring

/-- Sharpness witness at `γ = 1`: the closed-form denominator vanishes identically. -/
theorem one_sub_integral_one_pow_eq_zero [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (L₀ : Ω → ℕ) :
    1 - ∫ ω, (1 : ℝ) ^ L₀ ω ∂P = 0 := by
  simp

/-- Sharpness witness at `L₀ = 0`: the closed-form denominator vanishes for every `γ`. -/
theorem one_sub_integral_pow_zero_eq_zero [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (γ : ℝ) :
    1 - ∫ _ : Ω, γ ^ (0 : ℕ) ∂P = 0 := by
  simp

/-- Series divergence sharpness witness at `γ = 1` for nonzero constant reward. -/
theorem not_summable_discountedRenewalTerm_at_one (L : ℕ → Ω → ℕ) (ω : Ω) {c : ℝ}
    (hc : c ≠ 0) :
    ¬ Summable fun k ↦ (1 : ℝ) ^ discountedRenewalEpoch L k ω * c := by
  simp only [one_pow, one_mul]
  intro hs
  exact hc (tendsto_nhds_unique hs.tendsto_atTop_zero tendsto_const_nhds).symm

/-- Series divergence sharpness witness at zero cycle lengths `L = 0` for nonzero constant
reward. -/
theorem not_summable_discountedRenewalTerm_zero_length (γ : ℝ) (ω : Ω) {c : ℝ}
    (hc : c ≠ 0) :
    ¬ Summable fun k ↦ γ ^ discountedRenewalEpoch (fun _ _ ↦ (0 : ℕ)) k ω * c := by
  simp only [discountedRenewalEpoch_def, Finset.sum_const_zero, pow_zero, one_mul]
  intro hs
  exact hc (tendsto_nhds_unique hs.tendsto_atTop_zero tendsto_const_nhds).symm

end Witnesses

end ProbabilityTheory
