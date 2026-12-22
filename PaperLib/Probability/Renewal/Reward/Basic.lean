module

public import TauCeti.Probability.Renewal.ElementaryTheorem

import TauCeti.MeasureTheory.MeasurableSpace.Eval
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Renewal-Reward Processes, Wald's Completed-Cycle Identity, and Asymptotic Average Rates

Given nonnegative interarrival waiting times `T : ℕ → Ω → ℝ≥0` with arrival epochs
`arrival T n ω = ∑ i ∈ Finset.range n, T i ω` and natural-valued renewal count `renewalCountNat T t`
together with real-valued cycle rewards `R : ℕ → Ω → ℝ`, this module develops the pathwise,
finite-horizon expectation, and long-run average theory of **renewal-reward processes**:

1. **Completed and inclusive cumulative reward sums** (`completedRenewalReward` and
   `inclusiveRenewalReward`): algebraic splitting, boundary values at `t = 0` when `0 < T 0 ω`,
   nonnegativity, monotonicity, right-continuity, measurability (`@[fun_prop]`), and indicator
   series representations along nonexplosive trajectories.
2. **Almost-sure renewal-reward strong law**: under pairwise independence within `T` and within `R`
   (with no independence assumed between `T` and `R` even within the same cycle), both
   `completedRenewalReward T R t ω / t` and `inclusiveRenewalReward T R t ω / t` — and hence any
   cumulative process `W` sandwiched between them — converge almost surely to
   `(∫ ω, R 0 ω ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P)` when `T 0` is integrable, and to `0` when `T 0` has
   infinite extended mean.
3. **Wald's completed-cycle identity and expected renewal-reward theorem**: when the cycle pairs
   `(T k, R k)` are mutually independent across `k : ℕ` (allowing arbitrary dependence between
   `T k` and `R k` within cycle `k`) and `R` is nonnegative, `arrival T k` is independent of `R k`,
   yielding Wald's finite-horizon completed-cycle identity
   `∫ inclusiveRenewalReward T R t ∂P = (∫ R 0 ∂P) * (1 + ∫ (renewalCountNat T t : ℝ) ∂P)`.
   Combining the elementary renewal theorem with bounded cycle-reward truncations `min (R k ω) M`
   and Lebesgue dominated convergence proves that `(∫ ω, W t ω ∂P) / t` converges to
   `(∫ ω, R 0 ω ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P)` for `completedRenewalReward`,
   `inclusiveRenewalReward`, and every measurable cumulative process sandwiched between them.

## Main declarations

- `TauCeti.Probability.completedRenewalReward`, `TauCeti.Probability.inclusiveRenewalReward`:
  completed and inclusive cumulative renewal-reward processes.
- `TauCeti.Probability.inclusiveRenewalReward_eq_tsum`,
  `TauCeti.Probability.completedRenewalReward_eq_tsum`: indicator-series representations on
  nonexplosive trajectories.
- `TauCeti.Probability.ae_tendsto_completedRenewalReward_div`,
  `TauCeti.Probability.ae_tendsto_inclusiveRenewalReward_div`,
  `TauCeti.Probability.ae_tendsto_sandwiched_renewalReward_div`: almost-sure renewal-reward strong
  laws.
- `TauCeti.Probability.indepFun_arrival_reward`,
  `TauCeti.Probability.lintegral_inclusiveRenewalReward`,
  `TauCeti.Probability.integrable_inclusiveRenewalReward`,
  `TauCeti.Probability.integral_inclusiveRenewalReward`: prefix independence and Wald's
  completed-cycle identity.
- `TauCeti.Probability.tendsto_integral_inclusiveRenewalReward_div`,
  `TauCeti.Probability.tendsto_integral_completedRenewalReward_div`,
  `TauCeti.Probability.tendsto_integral_sandwiched_renewalReward_div`: expected renewal-reward
  theorems.

## References

* Bahman Abolhassani, Atilla Eryilmaz, Tom Hou, *SwiftCache: Model-Based Learning for Dynamic
  Content Caching in CDNs*, arXiv:2402.17111 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-! ### Completed and inclusive renewal-reward sums -/

section DefsAndPathwise

variable {Ω : Type*}

/-- The **completed renewal-reward process** up to time `t : ℝ≥0`: the sum
`∑ k ∈ Finset.range (renewalCountNat T t ω), R k ω` of cycle rewards over the
`renewalCountNat T t ω` renewal cycles completed by epoch `t`. -/
def completedRenewalReward (T : ℕ → Ω → ℝ≥0) (R : ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (renewalCountNat T t ω), R k ω

/-- Definitional equation for `completedRenewalReward`. -/
theorem completedRenewalReward_def (T : ℕ → Ω → ℝ≥0) (R : ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    completedRenewalReward T R t ω = ∑ k ∈ Finset.range (renewalCountNat T t ω), R k ω :=
  (rfl)

/-- The **inclusive renewal-reward process** up to time `t : ℝ≥0`: the sum
`∑ k ∈ Finset.range (renewalCountNat T t ω + 1), R k ω` including both all completed cycles and the
straddling cycle `renewalCountNat T t ω` in progress at epoch `t`. -/
def inclusiveRenewalReward (T : ℕ → Ω → ℝ≥0) (R : ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (renewalCountNat T t ω + 1), R k ω

/-- Definitional equation for `inclusiveRenewalReward`. -/
theorem inclusiveRenewalReward_def (T : ℕ → Ω → ℝ≥0) (R : ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    inclusiveRenewalReward T R t ω = ∑ k ∈ Finset.range (renewalCountNat T t ω + 1), R k ω :=
  (rfl)

/-- Splitting off the straddling cycle expresses `inclusiveRenewalReward` as
`completedRenewalReward` plus `R (renewalCountNat T t ω) ω`. -/
@[grind =]
theorem inclusiveRenewalReward_eq_add (T : ℕ → Ω → ℝ≥0) (R : ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    inclusiveRenewalReward T R t ω =
      completedRenewalReward T R t ω + R (renewalCountNat T t ω) ω := by
  rw [inclusiveRenewalReward_def, completedRenewalReward_def, Finset.sum_range_succ]

/-- The difference between `inclusiveRenewalReward` and `completedRenewalReward` at time `t` is the
reward `R (renewalCountNat T t ω) ω` of the cycle straddling `t`. -/
@[simp, grind =]
theorem inclusiveRenewalReward_sub_completedRenewalReward
    (T : ℕ → Ω → ℝ≥0) (R : ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    inclusiveRenewalReward T R t ω - completedRenewalReward T R t ω =
      R (renewalCountNat T t ω) ω := by
  rw [inclusiveRenewalReward_eq_add, add_sub_cancel_left]

@[simp, grind =]
theorem completedRenewalReward_zero_right (T : ℕ → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    completedRenewalReward T 0 t ω = 0 := by
  simp [completedRenewalReward_def]

@[simp, grind =]
theorem inclusiveRenewalReward_zero_right (T : ℕ → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    inclusiveRenewalReward T 0 t ω = 0 := by
  simp [inclusiveRenewalReward_def]

@[simp]
theorem completedRenewalReward_const (T : ℕ → Ω → ℝ≥0) (c : ℝ) (t : ℝ≥0) (ω : Ω) :
    completedRenewalReward T (fun _ _ ↦ c) t ω = (renewalCountNat T t ω : ℝ) * c := by
  simp [completedRenewalReward_def]

@[simp]
theorem inclusiveRenewalReward_const (T : ℕ → Ω → ℝ≥0) (c : ℝ) (t : ℝ≥0) (ω : Ω) :
    inclusiveRenewalReward T (fun _ _ ↦ c) t ω = ((renewalCountNat T t ω : ℝ) + 1) * c := by
  simp [inclusiveRenewalReward_def]

@[simp]
theorem completedRenewalReward_comp {Ω' : Type*} (T : ℕ → Ω → ℝ≥0) (R : ℕ → Ω → ℝ)
    (f : Ω' → Ω) (t : ℝ≥0) (ω : Ω') :
    completedRenewalReward (fun n ω' ↦ T n (f ω')) (fun n ω' ↦ R n (f ω')) t ω =
      completedRenewalReward T R t (f ω) := by
  simp [completedRenewalReward_def]

@[simp]
theorem inclusiveRenewalReward_comp {Ω' : Type*} (T : ℕ → Ω → ℝ≥0) (R : ℕ → Ω → ℝ)
    (f : Ω' → Ω) (t : ℝ≥0) (ω : Ω') :
    inclusiveRenewalReward (fun n ω' ↦ T n (f ω')) (fun n ω' ↦ R n (f ω')) t ω =
      inclusiveRenewalReward T R t (f ω) := by
  simp [inclusiveRenewalReward_def]

@[simp, grind =]
theorem completedRenewalReward_eq_zero_of_not_tendsto {T : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hω : ¬ Tendsto (fun n ↦ arrival T n ω) atTop atTop) (R : ℕ → Ω → ℝ) (t : ℝ≥0) :
    completedRenewalReward T R t ω = 0 := by
  simp [completedRenewalReward_def, hω]

@[simp, grind =]
theorem inclusiveRenewalReward_eq_apply_zero_of_not_tendsto {T : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hω : ¬ Tendsto (fun n ↦ arrival T n ω) atTop atTop) (R : ℕ → Ω → ℝ) (t : ℝ≥0) :
    inclusiveRenewalReward T R t ω = R 0 ω := by
  simp [inclusiveRenewalReward_def, hω]

/-- Whenever the initial waiting time `T 0 ω` is strictly positive, the natural-valued renewal
count at `t = 0` vanishes (both on nonexplosive and on explosive paths). -/
@[simp, grind =]
theorem renewalCountNat_zero_of_pos {T : ℕ → Ω → ℝ≥0} {ω : Ω} (hT0 : 0 < T 0 ω) :
    renewalCountNat T 0 ω = 0 := by
  by_cases hω : Tendsto (fun n ↦ arrival T n ω) atTop atTop
  · exact (renewalCountNat_eq_iff hω).2 ⟨by simp, by simpa [arrival_succ] using hT0⟩
  · exact renewalCountNat_eq_zero_of_not_tendsto T hω 0

/-- When `0 < T 0 ω`, no cycle has completed at `t = 0`, so `completedRenewalReward T R 0 ω = 0`. -/
@[simp, grind =]
theorem completedRenewalReward_zero_of_pos {T : ℕ → Ω → ℝ≥0} {ω : Ω} (hT0 : 0 < T 0 ω)
    (R : ℕ → Ω → ℝ) : completedRenewalReward T R 0 ω = 0 := by
  simp [completedRenewalReward_def, renewalCountNat_zero_of_pos hT0]

/-- When `0 < T 0 ω`, the inclusive renewal reward at `t = 0` equals the initial cycle reward
`R 0 ω`. -/
@[simp, grind =]
theorem inclusiveRenewalReward_zero_of_pos {T : ℕ → Ω → ℝ≥0} {ω : Ω} (hT0 : 0 < T 0 ω)
    (R : ℕ → Ω → ℝ) : inclusiveRenewalReward T R 0 ω = R 0 ω := by
  simp [inclusiveRenewalReward_def, renewalCountNat_zero_of_pos hT0]

/-- Pointwise monotonicity of `completedRenewalReward` in the reward sequence `R`. -/
theorem completedRenewalReward_mono_reward {T : ℕ → Ω → ℝ≥0} {R₁ R₂ : ℕ → Ω → ℝ} {ω : Ω}
    (hR : ∀ k, R₁ k ω ≤ R₂ k ω) (t : ℝ≥0) :
    completedRenewalReward T R₁ t ω ≤ completedRenewalReward T R₂ t ω :=
  Finset.sum_le_sum fun k _ ↦ hR k

/-- Pointwise monotonicity of `inclusiveRenewalReward` in the reward sequence `R`. -/
theorem inclusiveRenewalReward_mono_reward {T : ℕ → Ω → ℝ≥0} {R₁ R₂ : ℕ → Ω → ℝ} {ω : Ω}
    (hR : ∀ k, R₁ k ω ≤ R₂ k ω) (t : ℝ≥0) :
    inclusiveRenewalReward T R₁ t ω ≤ inclusiveRenewalReward T R₂ t ω :=
  Finset.sum_le_sum fun k _ ↦ hR k

/-- Nonnegativity of `completedRenewalReward` for nonnegative cycle rewards. -/
theorem completedRenewalReward_nonneg {T : ℕ → Ω → ℝ≥0} {R : ℕ → Ω → ℝ} {ω : Ω}
    (hR : ∀ k, 0 ≤ R k ω) (t : ℝ≥0) : 0 ≤ completedRenewalReward T R t ω :=
  Finset.sum_nonneg fun k _ ↦ hR k

/-- Nonnegativity of `inclusiveRenewalReward` for nonnegative cycle rewards. -/
theorem inclusiveRenewalReward_nonneg {T : ℕ → Ω → ℝ≥0} {R : ℕ → Ω → ℝ} {ω : Ω}
    (hR : ∀ k, 0 ≤ R k ω) (t : ℝ≥0) : 0 ≤ inclusiveRenewalReward T R t ω :=
  Finset.sum_nonneg fun k _ ↦ hR k

/-- Whenever the straddling cycle reward `R (renewalCountNat T t ω) ω` is nonnegative,
`completedRenewalReward T R t ω ≤ inclusiveRenewalReward T R t ω`. -/
theorem completedRenewalReward_le_inclusiveRenewalReward_of_nonneg_at
    {T : ℕ → Ω → ℝ≥0} {R : ℕ → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (hR : 0 ≤ R (renewalCountNat T t ω) ω) :
    completedRenewalReward T R t ω ≤ inclusiveRenewalReward T R t ω := by
  rw [inclusiveRenewalReward_eq_add]
  linarith

/-- For nonnegative cycle rewards, `completedRenewalReward T R t ω ≤ inclusiveRenewalReward T R t ω`
at every time `t : ℝ≥0`. -/
theorem completedRenewalReward_le_inclusiveRenewalReward
    {T : ℕ → Ω → ℝ≥0} {R : ℕ → Ω → ℝ} {ω : Ω}
    (hR : ∀ k, 0 ≤ R k ω) (t : ℝ≥0) :
    completedRenewalReward T R t ω ≤ inclusiveRenewalReward T R t ω :=
  completedRenewalReward_le_inclusiveRenewalReward_of_nonneg_at (hR _)

/-- For nonnegative cycle rewards along `ω`, `t ↦ completedRenewalReward T R t ω` is monotone
nondecreasing on `ℝ≥0`. -/
theorem monotone_completedRenewalReward {T : ℕ → Ω → ℝ≥0} {R : ℕ → Ω → ℝ} {ω : Ω}
    (hR : ∀ k, 0 ≤ R k ω) : Monotone fun t ↦ completedRenewalReward T R t ω := by
  intro s t hst
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (monotone_renewalCountNat T ω hst)) fun k _ _ ↦ hR k

/-- For nonnegative cycle rewards along `ω`, `t ↦ inclusiveRenewalReward T R t ω` is monotone
nondecreasing on `ℝ≥0`. -/
theorem monotone_inclusiveRenewalReward {T : ℕ → Ω → ℝ≥0} {R : ℕ → Ω → ℝ} {ω : Ω}
    (hR : ∀ k, 0 ≤ R k ω) : Monotone fun t ↦ inclusiveRenewalReward T R t ω := by
  intro s t hst
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.add_le_add_right (monotone_renewalCountNat T ω hst) 1))
    fun k _ _ ↦ hR k

/-- Every sample path `t ↦ completedRenewalReward T R t ω` is right-continuous on `ℝ≥0`. -/
theorem continuousWithinAt_completedRenewalReward_Ici (T : ℕ → Ω → ℝ≥0) (R : ℕ → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    ContinuousWithinAt (fun s ↦ completedRenewalReward T R s ω) (Ici t) t :=
  tendsto_const_nhds.congr' <|
    (eventually_renewalCountNat_eq_nhdsGE T t ω).mono fun _ hs ↦ by
      simp [completedRenewalReward_def, hs]

/-- Every sample path `t ↦ inclusiveRenewalReward T R t ω` is right-continuous on `ℝ≥0`. -/
theorem continuousWithinAt_inclusiveRenewalReward_Ici (T : ℕ → Ω → ℝ≥0) (R : ℕ → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    ContinuousWithinAt (fun s ↦ inclusiveRenewalReward T R s ω) (Ici t) t :=
  tendsto_const_nhds.congr' <|
    (eventually_renewalCountNat_eq_nhdsGE T t ω).mono fun _ hs ↦ by
      simp [inclusiveRenewalReward_def, hs]

/-- On a nonexplosive trajectory, the indicator sequence
`k ↦ if arrival T k ω ≤ t then R k ω else 0` has finite support and is therefore summable. -/
theorem summable_ite_arrival_le {T : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival T n ω) atTop atTop) (R : ℕ → Ω → ℝ) (t : ℝ≥0) :
    Summable fun k : ℕ ↦ if arrival T k ω ≤ t then R k ω else 0 := by
  refine summable_of_ne_finset_zero (s := Finset.range (renewalCountNat T t ω + 1)) fun k hk ↦ ?_
  have hnot : ¬ arrival T k ω ≤ t := fun hle ↦
    hk (Finset.mem_range.2 (Nat.lt_succ_iff.2 ((le_renewalCountNat_iff hω).2 hle)))
  exact ite_eq_right hnot

/-- **Series representation of `inclusiveRenewalReward`** on a nonexplosive trajectory:
`inclusiveRenewalReward T R t ω = ∑' k : ℕ, if arrival T k ω ≤ t then R k ω else 0`. -/
theorem inclusiveRenewalReward_eq_tsum {T : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival T n ω) atTop atTop) (R : ℕ → Ω → ℝ) (t : ℝ≥0) :
    inclusiveRenewalReward T R t ω = ∑' k : ℕ, if arrival T k ω ≤ t then R k ω else 0 := by
  rw [inclusiveRenewalReward_def]
  symm
  rw [tsum_eq_sum (s := Finset.range (renewalCountNat T t ω + 1))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact ite_eq_left ((le_renewalCountNat_iff hω).1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
  · intro k hk
    have hnot : ¬ arrival T k ω ≤ t := fun hle ↦
      hk (Finset.mem_range.2 (Nat.lt_succ_iff.2 ((le_renewalCountNat_iff hω).2 hle)))
    exact ite_eq_right hnot

/-- On a nonexplosive trajectory, `k ↦ if arrival T (k + 1) ω ≤ t then R k ω else 0` has finite
support and is therefore summable. -/
theorem summable_ite_arrival_succ_le {T : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival T n ω) atTop atTop) (R : ℕ → Ω → ℝ) (t : ℝ≥0) :
    Summable fun k : ℕ ↦ if arrival T (k + 1) ω ≤ t then R k ω else 0 := by
  refine summable_of_ne_finset_zero (s := Finset.range (renewalCountNat T t ω)) fun k hk ↦ ?_
  have hnot : ¬ arrival T (k + 1) ω ≤ t := fun hle ↦
    hk (Finset.mem_range.2 ((le_renewalCountNat_iff hω).2 hle))
  exact ite_eq_right hnot

/-- **Series representation of `completedRenewalReward`** on a nonexplosive trajectory:
`completedRenewalReward T R t ω = ∑' k : ℕ, if arrival T (k + 1) ω ≤ t then R k ω else 0`. -/
theorem completedRenewalReward_eq_tsum {T : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival T n ω) atTop atTop) (R : ℕ → Ω → ℝ) (t : ℝ≥0) :
    completedRenewalReward T R t ω = ∑' k : ℕ, if arrival T (k + 1) ω ≤ t then R k ω else 0 := by
  rw [completedRenewalReward_def]
  symm
  rw [tsum_eq_sum (s := Finset.range (renewalCountNat T t ω))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact ite_eq_left ((le_renewalCountNat_iff hω).1 (Finset.mem_range.1 hk))
  · intro k hk
    have hnot : ¬ arrival T (k + 1) ω ≤ t := fun hle ↦
      hk (Finset.mem_range.2 ((le_renewalCountNat_iff hω).2 hle))
    exact ite_eq_right hnot

/-- Extended nonnegative series representation of `inclusiveRenewalReward` along a nonexplosive
trajectory for nonnegative rewards. -/
theorem ofReal_inclusiveRenewalReward_eq_tsum {T : ℕ → Ω → ℝ≥0} {R : ℕ → Ω → ℝ} {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival T n ω) atTop atTop) (hR : ∀ k, 0 ≤ R k ω) (t : ℝ≥0) :
    ENNReal.ofReal (inclusiveRenewalReward T R t ω) =
      ∑' k : ℕ, ENNReal.ofReal (if arrival T k ω ≤ t then R k ω else 0) := by
  rw [inclusiveRenewalReward_def, ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hR k]
  symm
  rw [tsum_eq_sum (s := Finset.range (renewalCountNat T t ω + 1))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [ite_eq_left ((le_renewalCountNat_iff hω).1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))]
  · intro k hk
    have hnot : ¬ arrival T k ω ≤ t := fun hle ↦
      hk (Finset.mem_range.2 (Nat.lt_succ_iff.2 ((le_renewalCountNat_iff hω).2 hle)))
    rw [ite_eq_right hnot, ENNReal.ofReal_zero]

end DefsAndPathwise

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} {R : ℕ → Ω → ℝ}

/-- If every waiting time `T n` and every cycle reward `R n` is measurable, then
`completedRenewalReward T R t` is measurable at each time `t : ℝ≥0`. -/
@[fun_prop]
theorem measurable_completedRenewalReward (hT : ∀ n, Measurable (T n))
    (hR : ∀ n, Measurable (R n)) (t : ℝ≥0) :
    Measurable (completedRenewalReward T R t) := by
  have hsum : Measurable fun ω n ↦ ∑ k ∈ Finset.range n, R k ω :=
    measurable_pi_iff.2 fun n ↦ Finset.measurable_sum _ fun k _ ↦ hR k
  exact hsum.eval_index (measurable_renewalCountNat hT t)

/-- If every waiting time `T n` and every cycle reward `R n` is measurable, then
`inclusiveRenewalReward T R t` is measurable at each time `t : ℝ≥0`. -/
@[fun_prop]
theorem measurable_inclusiveRenewalReward (hT : ∀ n, Measurable (T n))
    (hR : ∀ n, Measurable (R n)) (t : ℝ≥0) :
    Measurable (inclusiveRenewalReward T R t) := by
  have hsum : Measurable fun ω n ↦ ∑ k ∈ Finset.range n, R k ω :=
    measurable_pi_iff.2 fun n ↦ Finset.measurable_sum _ fun k _ ↦ hR k
  exact hsum.eval_index ((measurable_renewalCountNat hT t).add_const 1)

private lemma aemeasurable_sum_range_renewalCountNat_add (hT : ∀ n, AEMeasurable (T n) P)
    (hR : ∀ n, AEMeasurable (R n) P) (t : ℝ≥0) (c : ℕ) :
    AEMeasurable (fun ω ↦ ∑ k ∈ Finset.range (renewalCountNat T t ω + c), R k ω) P := by
  let T' : ℕ → Ω → ℝ≥0 := fun n ↦ (hT n).mk (T n)
  let R' : ℕ → Ω → ℝ := fun n ↦ (hR n).mk (R n)
  have hT' (n : ℕ) : Measurable (T' n) := (hT n).measurable_mk
  have hR' (n : ℕ) : Measurable (R' n) := (hR n).measurable_mk
  have hT'_ae (n : ℕ) : T' n =ᵐ[P] T n := (hT n).ae_eq_mk.symm
  have hR'_ae : ∀ᵐ ω ∂P, ∀ n, R' n ω = R n ω := ae_all_iff.2 fun n ↦ (hR n).ae_eq_mk.symm
  have hm : Measurable (fun ω ↦ ∑ k ∈ Finset.range (renewalCountNat T' t ω + c), R' k ω) :=
    (measurable_pi_iff.2 fun n ↦ Finset.measurable_sum _ fun k _ ↦ hR' k).eval_index
      ((measurable_renewalCountNat hT' t).add_const c)
  refine hm.aemeasurable.congr ?_
  filter_upwards [arrival_congr_ae hT'_ae, hR'_ae] with ω harr hRew
  have hrc : renewalCount T' t ω = renewalCount T t ω := by simp only [renewalCount_def, harr]
  have hN : renewalCountNat T' t ω = renewalCountNat T t ω := by
    rw [renewalCountNat_def, renewalCountNat_def, funext harr, hrc]
  rw [hN]
  exact Finset.sum_congr rfl fun k _ ↦ hRew k

/-- Almost-everywhere measurability of `completedRenewalReward T R t`. -/
@[fun_prop]
theorem aemeasurable_completedRenewalReward (hT : ∀ n, AEMeasurable (T n) P)
    (hR : ∀ n, AEMeasurable (R n) P) (t : ℝ≥0) :
    AEMeasurable (completedRenewalReward T R t) P := by
  rw [funext (completedRenewalReward_def T R t)]
  simpa only [Nat.add_zero] using aemeasurable_sum_range_renewalCountNat_add hT hR t 0

/-- Almost-everywhere measurability of `inclusiveRenewalReward T R t`. -/
@[fun_prop]
theorem aemeasurable_inclusiveRenewalReward (hT : ∀ n, AEMeasurable (T n) P)
    (hR : ∀ n, AEMeasurable (R n) P) (t : ℝ≥0) :
    AEMeasurable (inclusiveRenewalReward T R t) P :=
  aemeasurable_sum_range_renewalCountNat_add hT hR t 1

end Measurability

/-! ### Almost-sure renewal-reward strong law -/

section StrongLaw

private lemma tendsto_inv_coe_nnreal_atTop :
    Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)

/-- Deterministic pathwise renewal-reward limit for `completedRenewalReward`: along any
nonexplosive trajectory with asymptotic arrival rate `r` and per-cycle average reward `m`,
`completedRenewalReward T R t ω / t → m * r` as `t → ∞`. -/
theorem tendsto_completedRenewalReward_div_of_tendsto {Ω : Type*} {T : ℕ → Ω → ℝ≥0}
    {R : ℕ → Ω → ℝ} {ω : Ω} {m r : ℝ}
    (hω : Tendsto (fun n ↦ arrival T n ω) atTop atTop)
    (hrate : Tendsto (fun t : ℝ≥0 ↦ (renewalCountNat T t ω : ℝ) / (t : ℝ)) atTop (𝓝 r))
    (hrew : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, R k ω) / (n : ℝ)) atTop (𝓝 m)) :
    Tendsto (fun t : ℝ≥0 ↦ completedRenewalReward T R t ω / (t : ℝ)) atTop (𝓝 (m * r)) := by
  have hN := tendsto_renewalCountNat_atTop hω
  refine ((hrew.comp hN).mul hrate).congr' ?_
  filter_upwards [hN.eventually_gt_atTop 0] with t ht
  have hN0 : (renewalCountNat T t ω : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ht.ne'
  dsimp only [Function.comp_apply]
  rw [completedRenewalReward_def]
  field_simp [hN0]

/-- Deterministic pathwise renewal-reward limit for `inclusiveRenewalReward`: along any
nonexplosive trajectory with asymptotic arrival rate `r` and per-cycle average reward `m`,
`inclusiveRenewalReward T R t ω / t → m * r` as `t → ∞` (with no sign assumption on `R`). -/
theorem tendsto_inclusiveRenewalReward_div_of_tendsto {Ω : Type*} {T : ℕ → Ω → ℝ≥0}
    {R : ℕ → Ω → ℝ} {ω : Ω} {m r : ℝ}
    (hω : Tendsto (fun n ↦ arrival T n ω) atTop atTop)
    (hrate : Tendsto (fun t : ℝ≥0 ↦ (renewalCountNat T t ω : ℝ) / (t : ℝ)) atTop (𝓝 r))
    (hrew : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, R k ω) / (n : ℝ)) atTop (𝓝 m)) :
    Tendsto (fun t : ℝ≥0 ↦ inclusiveRenewalReward T R t ω / (t : ℝ)) atTop (𝓝 (m * r)) := by
  have hN := tendsto_renewalCountNat_atTop hω
  have hN' : Tendsto (fun t : ℝ≥0 ↦ renewalCountNat T t ω + 1) atTop atTop :=
    tendsto_atTop_mono (fun t ↦ Nat.le_succ _) hN
  have h1t : Tendsto (fun t : ℝ≥0 ↦ (1 : ℝ) / (t : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_coe_nnreal_atTop
  have hrate' : Tendsto (fun t : ℝ≥0 ↦ ((renewalCountNat T t ω + 1 : ℕ) : ℝ) / (t : ℝ))
      atTop (𝓝 r) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_div, add_zero] using hrate.add h1t
  refine ((hrew.comp hN').mul hrate').congr fun t ↦ ?_
  have hden : ((renewalCountNat T t ω + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  dsimp only [Function.comp_apply]
  rw [inclusiveRenewalReward_def]
  field_simp [hden]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℕ → Ω → ℝ≥0} {R : ℕ → Ω → ℝ}

/-- Nonexplosion under **pairwise** independence: if nonnegative increments `T` are pairwise
independent, identically distributed, and not almost surely zero, then almost surely the arrival
times tend to infinity. -/
theorem ae_tendsto_arrival_atTop_of_pairwise
    (hindepT : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hidT : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ arrival T n ω) atTop atTop := by
  let Y (n : ℕ) (ω : Ω) : ℝ := min (T n ω : ℝ) 1
  have hm : Measurable (fun t : ℝ≥0 ↦ min (t : ℝ) 1) :=
    measurable_coe_nnreal_real.min measurable_const
  have hpos : 0 ≤ Y 0 := fun ω ↦ le_min (T 0 ω).coe_nonneg zero_le_one
  have hint : Integrable (Y 0) P := by
    refine (integrable_const (1 : ℝ)).mono'
      (hm.comp_aemeasurable (hidT 0).aemeasurable_fst).aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hpos ω)] using min_le_right (T 0 ω : ℝ) 1
  have hμpos : 0 < ∫ ω, Y 0 ω ∂P := by
    refine lt_of_le_of_ne (integral_nonneg hpos) fun heq ↦ ?_
    have hz := (integral_eq_zero_iff_of_nonneg hpos hint).1 heq.symm
    have hz' : ∀ᵐ ω ∂P, T 0 ω = 0 := by
      filter_upwards [hz] with ω hω
      have h01 : T 0 ω = 0 ∧ T 0 ω ≤ 1 := by
        simpa [Y, min_eq_iff, (T 0 ω).coe_nonneg] using hω
      exact h01.1
    have hfull : {ω | T 0 ω = 0} =ᵐ[P] univ := hz'.mono fun ω hω ↦ by simp [hω]
    exact (ne_of_lt hzero) ((measure_congr hfull).trans measure_univ)
  have hsl := strong_law_ae_real Y hint
    (fun i j hij ↦ (hindepT hij).comp hm hm) (fun n ↦ (hidT n).comp hm)
  filter_upwards [hsl] with ω hω
  apply NNReal.tendsto_coe_atTop.1
  refine tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop.atTop_mul_pos hμpos hω)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne')]
  simpa [arrival_def] using
    Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) ↦ min_le_left (T i ω : ℝ) 1

/-- On a probability space, an integrable `ℝ≥0`-valued random variable `X` satisfying
`P {ω | X ω = 0} < 1` has strictly positive real expectation `0 < ∫ ω, (X ω : ℝ) ∂P`. -/
theorem integral_coe_pos_of_measure_eq_zero_lt_one {X : Ω → ℝ≥0}
    (hzero : P {ω | X ω = 0} < 1) (hint : Integrable (fun ω ↦ (X ω : ℝ)) P) :
    0 < ∫ ω, (X ω : ℝ) ∂P := by
  have hpos : ∀ ω, 0 ≤ (X ω : ℝ) := fun ω ↦ (X ω).coe_nonneg
  refine lt_of_le_of_ne (integral_nonneg hpos) fun heq ↦ ?_
  have hz := (integral_eq_zero_iff_of_nonneg hpos hint).1 heq.symm
  have hz' : ∀ᵐ ω ∂P, X ω = 0 := by
    filter_upwards [hz] with ω hω
    exact NNReal.coe_eq_zero.1 hω
  have hfull : {ω | X ω = 0} =ᵐ[P] univ := hz'.mono fun ω hω ↦ by simp [hω]
  exact hzero.ne ((measure_congr hfull).trans measure_univ)

omit [IsProbabilityMeasure P] in
private lemma toReal_inv_lintegral_coe_eq_inv_integral {X : Ω → ℝ≥0}
    (hint : Integrable (fun ω ↦ (X ω : ℝ)) P) :
    (∫⁻ ω, (X ω : ℝ≥0∞) ∂P)⁻¹.toReal = (∫ ω, (X ω : ℝ) ∂P)⁻¹ := by
  have hμ : ∫ ω, (X ω : ℝ) ∂P = (∫⁻ ω, (X ω : ℝ≥0∞) ∂P).toReal := by
    simpa only [ENNReal.ofReal_coe_nnreal] using
      integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun ω ↦ (X ω).coe_nonneg) hint.aestronglyMeasurable
  rw [ENNReal.toReal_inv, hμ]

/-- **Almost-Sure Renewal-Reward Strong Law (Extended-Mean Form, Completed Sum).**
For pairwise independent identically distributed increments `T` with `P {T 0 = 0} < 1` (allowing
finite or infinite mean) and pairwise independent identically distributed integrable rewards `R`
(with no independence assumed between `T` and `R`), almost surely
`completedRenewalReward T R t ω / t → (∫ ω, R 0 ω ∂P) * (∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P)⁻¹.toReal`. -/
theorem ae_tendsto_completedRenewalReward_div_ennreal
    (hindepT : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hidT : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hindepR : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hidR : ∀ n, IdentDistrib (R n) (R 0) P P)
    (hintR : Integrable (R 0) P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ completedRenewalReward T R t ω / (t : ℝ)) atTop
      (𝓝 ((∫ ω, R 0 ω ∂P) * (∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P)⁻¹.toReal)) := by
  filter_upwards [ae_tendsto_arrival_atTop_of_pairwise hindepT hidT hzero,
    ae_tendsto_renewalCountNat_div hindepT hidT,
    strong_law_ae_real R hintR hindepR hidR] with ω hω hrate hrew
  exact tendsto_completedRenewalReward_div_of_tendsto hω hrate hrew

/-- **Almost-Sure Renewal-Reward Strong Law (Extended-Mean Form, Inclusive Sum).**
Under the hypotheses of `ae_tendsto_completedRenewalReward_div_ennreal`, almost surely
`inclusiveRenewalReward T R t ω / t → (∫ ω, R 0 ω ∂P) * (∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P)⁻¹.toReal`. -/
theorem ae_tendsto_inclusiveRenewalReward_div_ennreal
    (hindepT : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hidT : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hindepR : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hidR : ∀ n, IdentDistrib (R n) (R 0) P P)
    (hintR : Integrable (R 0) P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ inclusiveRenewalReward T R t ω / (t : ℝ)) atTop
      (𝓝 ((∫ ω, R 0 ω ∂P) * (∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P)⁻¹.toReal)) := by
  filter_upwards [ae_tendsto_arrival_atTop_of_pairwise hindepT hidT hzero,
    ae_tendsto_renewalCountNat_div hindepT hidT,
    strong_law_ae_real R hintR hindepR hidR] with ω hω hrate hrew
  exact tendsto_inclusiveRenewalReward_div_of_tendsto hω hrate hrew

/-- **Almost-Sure Renewal-Reward Strong Law (`completedRenewalReward`).**
For pairwise independent identically distributed integrable waiting times `T` with
`P {ω | T 0 ω = 0} < 1` and pairwise independent identically distributed integrable cycle rewards
`R` (with no independence required between `T` and `R`), almost surely
`completedRenewalReward T R t ω / t → (∫ ω, R 0 ω ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P)` as `t → ∞`. -/
theorem ae_tendsto_completedRenewalReward_div
    (hindepT : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hidT : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hindepR : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hidR : ∀ n, IdentDistrib (R n) (R 0) P P)
    (hintR : Integrable (R 0) P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ completedRenewalReward T R t ω / (t : ℝ)) atTop
      (𝓝 ((∫ ω, R 0 ω ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P))) := by
  simpa only [toReal_inv_lintegral_coe_eq_inv_integral hintT, div_eq_mul_inv] using
    ae_tendsto_completedRenewalReward_div_ennreal hindepT hidT hzero hindepR hidR hintR

/-- **Almost-Sure Renewal-Reward Strong Law (`inclusiveRenewalReward`).**
Under the hypotheses of `ae_tendsto_completedRenewalReward_div`, almost surely
`inclusiveRenewalReward T R t ω / t → (∫ ω, R 0 ω ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P)` as `t → ∞`. -/
theorem ae_tendsto_inclusiveRenewalReward_div
    (hindepT : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hidT : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hindepR : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hidR : ∀ n, IdentDistrib (R n) (R 0) P P)
    (hintR : Integrable (R 0) P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ inclusiveRenewalReward T R t ω / (t : ℝ)) atTop
      (𝓝 ((∫ ω, R 0 ω ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P))) := by
  simpa only [toReal_inv_lintegral_coe_eq_inv_integral hintT, div_eq_mul_inv] using
    ae_tendsto_inclusiveRenewalReward_div_ennreal hindepT hidT hzero hindepR hidR hintR

/-- **Almost-Sure Renewal-Reward Strong Law for Sandwiched Cumulative Processes.**
If `W : ℝ≥0 → Ω → ℝ` satisfies almost surely
`∀ t : ℝ≥0, completedRenewalReward T R t ω ≤ W t ω ∧ W t ω ≤ inclusiveRenewalReward T R t ω`, then
almost surely `W t ω / t → (∫ ω, R 0 ω ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P)` as `t → ∞`. -/
theorem ae_tendsto_sandwiched_renewalReward_div
    (hindepT : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hidT : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hindepR : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hidR : ∀ n, IdentDistrib (R n) (R 0) P P)
    (hintR : Integrable (R 0) P)
    {W : ℝ≥0 → Ω → ℝ}
    (hW : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      completedRenewalReward T R t ω ≤ W t ω ∧ W t ω ≤ inclusiveRenewalReward T R t ω) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ W t ω / (t : ℝ)) atTop
      (𝓝 ((∫ ω, R 0 ω ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P))) := by
  filter_upwards [ae_tendsto_completedRenewalReward_div hindepT hidT hzero hintT hindepR hidR hintR,
    ae_tendsto_inclusiveRenewalReward_div hindepT hidT hzero hintT hindepR hidR hintR,
    hW] with ω hlow hhigh hsand
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh
    (fun t ↦ div_le_div_of_nonneg_right (hsand t).1 t.coe_nonneg)
    (fun t ↦ div_le_div_of_nonneg_right (hsand t).2 t.coe_nonneg)

end StrongLaw

/-! ### Wald's completed-cycle identity and expected renewal-reward theorem -/

section WaldAndExpectedRate

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {T : ℕ → Ω → ℝ≥0} {R : ℕ → Ω → ℝ}

/-- When the cycle pairs `(T k, R k)` are mutually independent across `k : ℕ`, the `k`-th arrival
epoch `arrival T k` (measurable with respect to `(T 0, …, T (k - 1))`) is independent of the `k`-th
cycle reward `R k` (even if `T k` and `R k` are arbitrarily dependent within cycle `k`). -/
theorem indepFun_arrival_reward (hT : ∀ n, Measurable (T n)) (hR : ∀ n, Measurable (R n))
    (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P) (k : ℕ) :
    IndepFun (arrival T k) (R k) P := by
  have hpref := hindep.indepFun_prefix (fun i ↦ (hT i).prodMk (hR i)) k
  let φ : (Fin k → ℝ≥0 × ℝ) → ℝ≥0 := fun w ↦ ∑ i : Fin k, (w i).1
  have hφ : Measurable φ :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_fst.comp (measurable_pi_apply i)
  have hcomp : (φ ∘ fun ω (i : Fin k) ↦ (T i ω, R i ω)) = arrival T k := by
    funext ω
    rw [Function.comp_apply, arrival_def]
    exact Fin.sum_univ_eq_sum_range (fun j ↦ T j ω) k
  have hsnd : (Prod.snd ∘ fun ω ↦ (T k ω, R k ω)) = R k := rfl
  exact hcomp ▸ hsnd ▸ hpref.comp hφ measurable_snd

private lemma iIndepFun_fst_of_pair (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P) :
    iIndepFun T P :=
  hindep.comp (fun _ ↦ Prod.fst) fun _ ↦ measurable_fst

/-- **Extended Wald Completed-Cycle Identity (`ℝ≥0∞` Form).**
For measurable nonnegative cycle rewards `R` and mutually independent cycles `(T k, R k)` with
marginally identically distributed waiting times `T` and rewards `R` satisfying
`P {ω | T 0 ω = 0} < 1`, the extended expectation of `inclusiveRenewalReward T R t` equals
`(∫⁻ ω, ENNReal.ofReal (R 0 ω) ∂P) * (1 + ∫⁻ ω, renewalCount T t ω ∂P)` (with no integrability
assumption on `R 0` or `T 0`). -/
theorem lintegral_inclusiveRenewalReward (hT : ∀ n, Measurable (T n))
    (hR : ∀ n, Measurable (R n)) (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P)
    (hidT : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hidR : ∀ n, IdentDistrib (R n) (R 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) (hnonnegR : ∀ k ω, 0 ≤ R k ω) (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (inclusiveRenewalReward T R t ω) ∂P =
      (∫⁻ ω, ENNReal.ofReal (R 0 ω) ∂P) * (1 + ∫⁻ ω, renewalCount T t ω ∂P) := by
  have := hindep.isProbabilityMeasure
  have hindepT := iIndepFun_fst_of_pair hindep
  let F : Measure ℝ≥0 := P.map (T 0)
  let g : ℕ → Ω → ℝ≥0∞ := fun k ω ↦
    ENNReal.ofReal (if arrival T k ω ≤ t then R k ω else 0)
  have hg_meas (k : ℕ) : Measurable (g k) :=
    (Measurable.ite (measurableSet_le (measurable_arrival hT k) measurable_const)
      (hR k) measurable_const).ennreal_ofReal
  have hae : ∀ᵐ ω ∂P,
      ENNReal.ofReal (inclusiveRenewalReward T R t ω) = ∑' k : ℕ, g k ω := by
    filter_upwards [ae_tendsto_arrival_atTop hindepT hidT hzero] with ω hω
    exact ofReal_inclusiveRenewalReward_eq_tsum hω (fun k ↦ hnonnegR k ω) t
  have hterm (k : ℕ) :
      ∫⁻ ω, g k ω ∂P =
        (F.convolutionPower k) (Set.Iic t) * ∫⁻ ω, ENNReal.ofReal (R 0 ω) ∂P := by
    have hind := indepFun_arrival_reward hT hR hindep k
    have hpair : Measurable fun ω ↦ (arrival T k ω, R k ω) :=
      (measurable_arrival hT k).prodMk (hR k)
    have hmap : P.map (fun ω ↦ (arrival T k ω, R k ω)) =
        (F.convolutionPower k).prod (P.map (R 0)) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map
          (measurable_arrival hT k).aemeasurable (hR k).aemeasurable).1 hind,
        (hasLaw_arrival hindepT hidT k).map_eq, (hidR k).map_eq]
    let φ₁ : ℝ≥0 → ℝ≥0∞ := (Set.Iic t).indicator 1
    let φ₂ : ℝ → ℝ≥0∞ := ENNReal.ofReal
    have hφ₁ : Measurable φ₁ := measurable_const.indicator measurableSet_Iic
    have hφ₂ : Measurable φ₂ := ENNReal.measurable_ofReal
    have hg_eq (ω : Ω) : g k ω = φ₁ (arrival T k ω) * φ₂ (R k ω) := by
      by_cases hle : arrival T k ω ≤ t <;> simp [g, φ₁, φ₂, hle]
    have : IsProbabilityMeasure (F.convolutionPower k) :=
      (hasLaw_arrival hindepT hidT k).map_eq ▸ inferInstance
    simp_rw [hg_eq]
    calc ∫⁻ ω, φ₁ (arrival T k ω) * φ₂ (R k ω) ∂P
        = ∫⁻ p : ℝ≥0 × ℝ, φ₁ p.1 * φ₂ p.2
            ∂P.map (fun ω ↦ (arrival T k ω, R k ω)) :=
          (lintegral_map ((hφ₁.comp measurable_fst).mul (hφ₂.comp measurable_snd)) hpair).symm
      _ = ∫⁻ p : ℝ≥0 × ℝ, φ₁ p.1 * φ₂ p.2 ∂((F.convolutionPower k).prod (P.map (R 0))) := by
          rw [hmap]
      _ = (∫⁻ s, φ₁ s ∂F.convolutionPower k) * (∫⁻ r, φ₂ r ∂P.map (R 0)) :=
          lintegral_prod_mul hφ₁.aemeasurable hφ₂.aemeasurable
      _ = (F.convolutionPower k) (Set.Iic t) * ∫⁻ ω, ENNReal.ofReal (R 0 ω) ∂P := by
          rw [lintegral_indicator_one measurableSet_Iic, lintegral_map hφ₂ (hR 0)]
  rw [lintegral_congr_ae hae, lintegral_tsum fun k ↦ (hg_meas k).aemeasurable]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, ← F.renewalMeasure_apply, F.renewalMeasure_Iic,
    ← lintegral_renewalCount hindepT hidT t, mul_comm]

/-- Under mutually independent cycles `(T k, R k)` with `P {ω | T 0 ω = 0} < 1` and nonnegative
integrable rewards, `inclusiveRenewalReward T R t` is `P`-integrable at every time `t : ℝ≥0`. -/
theorem integrable_inclusiveRenewalReward (hT : ∀ n, Measurable (T n))
    (hR : ∀ n, Measurable (R n)) (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P)
    (hidT : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hidR : ∀ n, IdentDistrib (R n) (R 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) (hintR : Integrable (R 0) P)
    (hnonnegR : ∀ k ω, 0 ≤ R k ω) (t : ℝ≥0) :
    Integrable (inclusiveRenewalReward T R t) P := by
  have := hindep.isProbabilityMeasure
  have hindepT := iIndepFun_fst_of_pair hindep
  let F : Measure ℝ≥0 := P.map (T 0)
  have hF0 : F {0} < 1 := by rwa [Measure.map_apply (hT 0) (measurableSet_singleton 0)]
  rw [← lintegral_ofReal_ne_top_iff_integrable
    (measurable_inclusiveRenewalReward hT hR t).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ inclusiveRenewalReward_nonneg (fun k ↦ hnonnegR k ω) t),
    lintegral_inclusiveRenewalReward hT hR hindep hidT hidR hzero hnonnegR t,
    ← ofReal_integral_eq_lintegral_ofReal hintR (Eventually.of_forall (hnonnegR 0)),
    lintegral_renewalCount hindepT hidT t]
  exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, F.renewalFunction_lt_top hF0 t⟩)).ne

/-- Under mutually independent cycles `(T k, R k)` with `P {ω | T 0 ω = 0} < 1` and nonnegative
integrable rewards, `completedRenewalReward T R t` is `P`-integrable at every time `t : ℝ≥0`. -/
theorem integrable_completedRenewalReward (hT : ∀ n, Measurable (T n))
    (hR : ∀ n, Measurable (R n)) (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P)
    (hidT : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hidR : ∀ n, IdentDistrib (R n) (R 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) (hintR : Integrable (R 0) P)
    (hnonnegR : ∀ k ω, 0 ≤ R k ω) (t : ℝ≥0) :
    Integrable (completedRenewalReward T R t) P := by
  refine (integrable_inclusiveRenewalReward hT hR hindep hidT hidR hzero hintR hnonnegR t).mono'
    (measurable_completedRenewalReward hT hR t).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (completedRenewalReward_nonneg (fun k ↦ hnonnegR k ω) t)]
  exact completedRenewalReward_le_inclusiveRenewalReward (fun k ↦ hnonnegR k ω) t

/-- Any almost-everywhere strongly measurable process `W t` sandwiched almost surely between
`completedRenewalReward T R t` and `inclusiveRenewalReward T R t` is `P`-integrable. -/
theorem integrable_of_sandwiched_renewalReward (hT : ∀ n, Measurable (T n))
    (hR : ∀ n, Measurable (R n)) (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P)
    (hidT : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hidR : ∀ n, IdentDistrib (R n) (R 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) (hintR : Integrable (R 0) P)
    (hnonnegR : ∀ k ω, 0 ≤ R k ω) {W : ℝ≥0 → Ω → ℝ} (t : ℝ≥0)
    (hWm : AEStronglyMeasurable (W t) P)
    (hW : ∀ᵐ ω ∂P, completedRenewalReward T R t ω ≤ W t ω ∧
      W t ω ≤ inclusiveRenewalReward T R t ω) :
    Integrable (W t) P := by
  refine (integrable_inclusiveRenewalReward hT hR hindep hidT hidR hzero hintR hnonnegR t).mono'
    hWm ?_
  filter_upwards [hW] with ω hω
  have h0 : 0 ≤ W t ω :=
    (completedRenewalReward_nonneg (fun k ↦ hnonnegR k ω) t).trans hω.1
  rw [Real.norm_of_nonneg h0]
  exact hω.2

/-- **Wald's Completed-Cycle Identity (Bochner Expectation Form).**
For mutually independent cycles `(T k, R k)` with `P {ω | T 0 ω = 0} < 1` and nonnegative
integrable cycle rewards `R`, for every horizon `t : ℝ≥0`, the expectation of
`inclusiveRenewalReward T R t` equals `(∫ ω, R 0 ω ∂P) * (1 + ∫ ω, (renewalCountNat T t ω : ℝ) ∂P)`.
-/
theorem integral_inclusiveRenewalReward (hT : ∀ n, Measurable (T n))
    (hR : ∀ n, Measurable (R n)) (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P)
    (hidT : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hidR : ∀ n, IdentDistrib (R n) (R 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) (hintR : Integrable (R 0) P)
    (hnonnegR : ∀ k ω, 0 ≤ R k ω) (t : ℝ≥0) :
    ∫ ω, inclusiveRenewalReward T R t ω ∂P =
      (∫ ω, R 0 ω ∂P) * (1 + ∫ ω, (renewalCountNat T t ω : ℝ) ∂P) := by
  have := hindep.isProbabilityMeasure
  have hindepT := iIndepFun_fst_of_pair hindep
  let F : Measure ℝ≥0 := P.map (T 0)
  have hF0 : F {0} < 1 := by rwa [Measure.map_apply (hT 0) (measurableSet_singleton 0)]
  rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ inclusiveRenewalReward_nonneg (fun k ↦ hnonnegR k ω) t)
      (measurable_inclusiveRenewalReward hT hR t).aestronglyMeasurable,
    lintegral_inclusiveRenewalReward hT hR hindep hidT hidR hzero hnonnegR t,
    ← ofReal_integral_eq_lintegral_ofReal hintR (Eventually.of_forall (hnonnegR 0)),
    lintegral_renewalCount hindepT hidT t, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (integral_nonneg (hnonnegR 0)),
    ENNReal.toReal_add ENNReal.one_ne_top (F.renewalFunction_lt_top hF0 t).ne,
    ENNReal.toReal_one, integral_renewalCountNat hT hindepT hidT hzero t]

/-- **Expected Renewal-Reward Theorem for `inclusiveRenewalReward` (Extended-Mean Form).**
Under the hypotheses of Wald's completed-cycle identity (with finite or infinite mean of `T 0`),
`(∫ inclusiveRenewalReward T R t ∂P) / t → (∫ R 0 ∂P) * (∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P)⁻¹.toReal`. -/
theorem tendsto_integral_inclusiveRenewalReward_div_ennreal (hT : ∀ n, Measurable (T n))
    (hR : ∀ n, Measurable (R n)) (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P)
    (hidT : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hidR : ∀ n, IdentDistrib (R n) (R 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) (hintR : Integrable (R 0) P)
    (hnonnegR : ∀ k ω, 0 ≤ R k ω) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, inclusiveRenewalReward T R t ω ∂P) / (t : ℝ)) atTop
      (𝓝 ((∫ ω, R 0 ω ∂P) * (∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P)⁻¹.toReal)) := by
  have hindepT := iIndepFun_fst_of_pair hindep
  have h1t : Tendsto (fun t : ℝ≥0 ↦ (1 : ℝ) / (t : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_coe_nnreal_atTop
  have hlim := (h1t.add (tendsto_integral_renewalCountNat_div hT hindepT hidT hzero)).const_mul
    (∫ ω, R 0 ω ∂P)
  rw [zero_add] at hlim
  refine hlim.congr fun t ↦ ?_
  rw [integral_inclusiveRenewalReward hT hR hindep hidT hidR hzero hintR hnonnegR t,
    mul_div_assoc, add_div]

/-- **Expected Renewal-Reward Theorem for `inclusiveRenewalReward`.**
When `T 0` is also integrable, `(∫ ω, inclusiveRenewalReward T R t ω ∂P) / t` converges to
`(∫ ω, R 0 ω ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P)` as `t → ∞`. -/
theorem tendsto_integral_inclusiveRenewalReward_div (hT : ∀ n, Measurable (T n))
    (hR : ∀ n, Measurable (R n)) (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P)
    (hidT : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hidR : ∀ n, IdentDistrib (R n) (R 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hintR : Integrable (R 0) P) (hnonnegR : ∀ k ω, 0 ≤ R k ω) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, inclusiveRenewalReward T R t ω ∂P) / (t : ℝ)) atTop
      (𝓝 ((∫ ω, R 0 ω ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P))) := by
  have := hindep.isProbabilityMeasure
  simpa only [toReal_inv_lintegral_coe_eq_inv_integral hintT, div_eq_mul_inv] using
    tendsto_integral_inclusiveRenewalReward_div_ennreal hT hR hindep hidT hidR hzero hintR hnonnegR

/-- **Expected Renewal-Reward Theorem for `completedRenewalReward` (Extended-Mean Form).**
Proved by squeezing between `inclusiveRenewalReward` above and bounded cycle-reward truncations
`min (R k ω) M` below via Lebesgue dominated convergence. -/
theorem tendsto_integral_completedRenewalReward_div_ennreal (hT : ∀ n, Measurable (T n))
    (hR : ∀ n, Measurable (R n)) (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P)
    (hidT : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hidR : ∀ n, IdentDistrib (R n) (R 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) (hintR : Integrable (R 0) P)
    (hnonnegR : ∀ k ω, 0 ≤ R k ω) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, completedRenewalReward T R t ω ∂P) / (t : ℝ)) atTop
      (𝓝 ((∫ ω, R 0 ω ∂P) * (∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P)⁻¹.toReal)) := by
  have := hindep.isProbabilityMeasure
  set r : ℝ := (∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P)⁻¹.toReal
  set L : ℝ := (∫ ω, R 0 ω ∂P) * r
  have hinc := tendsto_integral_inclusiveRenewalReward_div_ennreal hT hR hindep hidT hidR hzero
    hintR hnonnegR
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · -- Truncate rewards at `M : ℕ` so the straddling cycle reward is bounded by `M`.
    let Rtr : ℕ → ℕ → Ω → ℝ := fun M k ω ↦ min (R k ω) (M : ℝ)
    have htr_conv : Tendsto (fun M : ℕ ↦ (∫ ω, Rtr M 0 ω ∂P) * r) atTop (𝓝 L) := by
      refine (tendsto_integral_of_dominated_convergence (fun ω ↦ R 0 ω) ?_ hintR ?_ ?_).mul_const r
      · exact fun M ↦ ((hR 0).min measurable_const).aestronglyMeasurable
      · refine fun M ↦ Eventually.of_forall fun ω ↦ ?_
        rw [Real.norm_of_nonneg (le_min (hnonnegR 0 ω) (Nat.cast_nonneg M))]
        exact min_le_left _ _
      · refine Eventually.of_forall fun ω ↦ tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_ge (R 0 ω)
        filter_upwards [eventually_ge_atTop N] with M hM
        exact (min_eq_left (hN.trans (Nat.cast_le.2 hM))).symm
    obtain ⟨M, hM_gt⟩ := (htr_conv.eventually (lt_mem_nhds ha)).exists
    have hRtr_meas (k : ℕ) : Measurable (Rtr M k) := (hR k).min measurable_const
    have hindep_tr : iIndepFun (fun k ω ↦ (T k ω, Rtr M k ω)) P :=
      hindep.comp (fun _ p ↦ (p.1, min p.2 (M : ℝ)))
        fun _ ↦ measurable_fst.prodMk (measurable_snd.min measurable_const)
    have hidR_tr (k : ℕ) : IdentDistrib (Rtr M k) (Rtr M 0) P P :=
      (hidR k).comp (measurable_id.min measurable_const)
    have hnonneg_tr (k : ℕ) (ω : Ω) : 0 ≤ Rtr M k ω :=
      le_min (hnonnegR k ω) (Nat.cast_nonneg M)
    have hintR_tr : Integrable (Rtr M 0) P :=
      hintR.mono' (hRtr_meas 0).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hnonneg_tr 0 ω)]; exact min_le_left _ _)
    have hinc_tr := tendsto_integral_inclusiveRenewalReward_div_ennreal hT hRtr_meas hindep_tr
      hidT hidR_tr hzero hintR_tr hnonneg_tr
    have hMt : Tendsto (fun t : ℝ≥0 ↦ (M : ℝ) / (t : ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_coe_nnreal_atTop.const_mul (M : ℝ)
    have hlow_lim : Tendsto (fun t : ℝ≥0 ↦
        (∫ ω, inclusiveRenewalReward T (Rtr M) t ω ∂P) / (t : ℝ) - (M : ℝ) / (t : ℝ))
        atTop (𝓝 ((∫ ω, Rtr M 0 ω ∂P) * r)) := by
      simpa only [sub_zero] using hinc_tr.sub hMt
    filter_upwards [hlow_lim.eventually (lt_mem_nhds hM_gt)] with t hlt
    refine hlt.trans_le ?_
    have hpt (ω : Ω) :
        inclusiveRenewalReward T (Rtr M) t ω - (M : ℝ) ≤ completedRenewalReward T R t ω := by
      have h1 : completedRenewalReward T (Rtr M) t ω ≤ completedRenewalReward T R t ω :=
        completedRenewalReward_mono_reward (T := T) (R₁ := Rtr M) (R₂ := R)
          (fun k ↦ min_le_left (R k ω) (M : ℝ)) t
      have h2 : Rtr M (renewalCountNat T t ω) ω ≤ (M : ℝ) := min_le_right _ _
      rw [inclusiveRenewalReward_eq_add]
      linarith
    have hint_sub : Integrable (fun ω ↦ inclusiveRenewalReward T (Rtr M) t ω - (M : ℝ)) P :=
      (integrable_inclusiveRenewalReward hT hRtr_meas hindep_tr hidT hidR_tr hzero
        hintR_tr hnonneg_tr t).sub (integrable_const _)
    have hint_comp := integrable_completedRenewalReward hT hR hindep hidT hidR hzero
      hintR hnonnegR t
    have hint_le : (∫ ω, inclusiveRenewalReward T (Rtr M) t ω ∂P) - (M : ℝ) ≤
        ∫ ω, completedRenewalReward T R t ω ∂P := by
      have h := integral_mono hint_sub hint_comp hpt
      rwa [integral_sub (integrable_inclusiveRenewalReward hT hRtr_meas hindep_tr hidT hidR_tr
        hzero hintR_tr hnonneg_tr t) (integrable_const _),
        integral_const, probReal_univ, one_smul] at h
    simpa only [sub_div] using div_le_div_of_nonneg_right hint_le t.coe_nonneg
  · filter_upwards [hinc.eventually (gt_mem_nhds hb)] with t ht
    have hint_le : ∫ ω, completedRenewalReward T R t ω ∂P ≤
        ∫ ω, inclusiveRenewalReward T R t ω ∂P :=
      integral_mono
        (integrable_completedRenewalReward hT hR hindep hidT hidR hzero hintR hnonnegR t)
        (integrable_inclusiveRenewalReward hT hR hindep hidT hidR hzero hintR hnonnegR t)
        fun ω ↦ completedRenewalReward_le_inclusiveRenewalReward (fun k ↦ hnonnegR k ω) t
    exact (div_le_div_of_nonneg_right hint_le t.coe_nonneg).trans_lt ht

/-- **Expected Renewal-Reward Theorem for `completedRenewalReward`.**
Under mutually independent cycles `(T k, R k)` with `P {ω | T 0 ω = 0} < 1`, integrable `T 0`, and
nonnegative integrable `R`, `(∫ ω, completedRenewalReward T R t ω ∂P) / t` converges to
`(∫ ω, R 0 ω ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P)` as `t → ∞`. -/
theorem tendsto_integral_completedRenewalReward_div (hT : ∀ n, Measurable (T n))
    (hR : ∀ n, Measurable (R n)) (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P)
    (hidT : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hidR : ∀ n, IdentDistrib (R n) (R 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hintR : Integrable (R 0) P) (hnonnegR : ∀ k ω, 0 ≤ R k ω) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, completedRenewalReward T R t ω ∂P) / (t : ℝ)) atTop
      (𝓝 ((∫ ω, R 0 ω ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P))) := by
  have := hindep.isProbabilityMeasure
  simpa only [toReal_inv_lintegral_coe_eq_inv_integral hintT, div_eq_mul_inv] using
    tendsto_integral_completedRenewalReward_div_ennreal hT hR hindep hidT hidR hzero hintR hnonnegR

/-- **Expected Renewal-Reward Theorem for Sandwiched Cumulative Processes (Extended-Mean Form).**
If `W : ℝ≥0 → Ω → ℝ` is almost-everywhere strongly measurable at each time `t` and almost surely
sandwiched between `completedRenewalReward` and `inclusiveRenewalReward`, then
`(∫ ω, W t ω ∂P) / t → (∫ ω, R 0 ω ∂P) * (∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P)⁻¹.toReal` as `t → ∞`. -/
theorem tendsto_integral_sandwiched_renewalReward_div_ennreal (hT : ∀ n, Measurable (T n))
    (hR : ∀ n, Measurable (R n)) (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P)
    (hidT : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hidR : ∀ n, IdentDistrib (R n) (R 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) (hintR : Integrable (R 0) P)
    (hnonnegR : ∀ k ω, 0 ≤ R k ω)
    {W : ℝ≥0 → Ω → ℝ} (hWm : ∀ t, AEStronglyMeasurable (W t) P)
    (hW : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      completedRenewalReward T R t ω ≤ W t ω ∧ W t ω ≤ inclusiveRenewalReward T R t ω) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, W t ω ∂P) / (t : ℝ)) atTop
      (𝓝 ((∫ ω, R 0 ω ∂P) * (∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P)⁻¹.toReal)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_integral_completedRenewalReward_div_ennreal hT hR hindep hidT hidR hzero hintR
      hnonnegR)
    (tendsto_integral_inclusiveRenewalReward_div_ennreal hT hR hindep hidT hidR hzero hintR
      hnonnegR)
    (fun t ↦ ?_) (fun t ↦ ?_)
  · have hWt := hW.mono fun ω hω ↦ hω t
    have hintW := integrable_of_sandwiched_renewalReward hT hR hindep hidT hidR hzero hintR
      hnonnegR t (hWm t) hWt
    exact div_le_div_of_nonneg_right
      (integral_mono_ae
        (integrable_completedRenewalReward hT hR hindep hidT hidR hzero hintR hnonnegR t)
        hintW (hWt.mono fun _ h ↦ h.1))
      t.coe_nonneg
  · have hWt := hW.mono fun ω hω ↦ hω t
    have hintW := integrable_of_sandwiched_renewalReward hT hR hindep hidT hidR hzero hintR
      hnonnegR t (hWm t) hWt
    exact div_le_div_of_nonneg_right
      (integral_mono_ae hintW
        (integrable_inclusiveRenewalReward hT hR hindep hidT hidR hzero hintR hnonnegR t)
        (hWt.mono fun _ h ↦ h.2))
      t.coe_nonneg

/-- **Expected Renewal-Reward Theorem for Sandwiched Cumulative Processes.**
Under mutually independent cycles `(T k, R k)` with `P {ω | T 0 ω = 0} < 1`, integrable `T 0`, and
nonnegative integrable `R`, any process `W` with `∀ t, AEStronglyMeasurable (W t) P` and
`∀ᵐ ω ∂P, ∀ t, completedRenewalReward T R t ω ≤ W t ω ∧ W t ω ≤ inclusiveRenewalReward T R t ω`
satisfies `(∫ ω, W t ω ∂P) / t → (∫ ω, R 0 ω ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P)` as `t → ∞`. -/
theorem tendsto_integral_sandwiched_renewalReward_div (hT : ∀ n, Measurable (T n))
    (hR : ∀ n, Measurable (R n)) (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P)
    (hidT : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hidR : ∀ n, IdentDistrib (R n) (R 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hintR : Integrable (R 0) P) (hnonnegR : ∀ k ω, 0 ≤ R k ω)
    {W : ℝ≥0 → Ω → ℝ} (hWm : ∀ t, AEStronglyMeasurable (W t) P)
    (hW : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      completedRenewalReward T R t ω ≤ W t ω ∧ W t ω ≤ inclusiveRenewalReward T R t ω) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, W t ω ∂P) / (t : ℝ)) atTop
      (𝓝 ((∫ ω, R 0 ω ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P))) := by
  have := hindep.isProbabilityMeasure
  simpa only [toReal_inv_lintegral_coe_eq_inv_integral hintT, div_eq_mul_inv] using
    tendsto_integral_sandwiched_renewalReward_div_ennreal hT hR hindep hidT hidR hzero hintR
      hnonnegR hWm hW

end WaldAndExpectedRate

end TauCeti.Probability
