module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.ProbabilityMassFunction.Marginal

/-!
# Countable-State Markov Decision Processes and Ionescu--Tulcea Trajectory Value Functions

Foundational structures and trajectory-measure evaluation theory for infinite-horizon discounted
Markov decision processes (MDPs) on countable state spaces with state-dependent finite nonempty
admissible action sets, bounded reward sets, and joint state--reward transition probability mass
functions (`PMF`).

## Main declarations

- `ProbabilityTheory.CountableMDP`: countable-state MDP structure `(S, A, admissible, rewardSet,
  dyn)` with finite nonempty admissible action fibers `admissible s : Finset A`, bounded rewards
  `rewardSet : Set ℝ`, and joint state--reward transition distributions `PMF (S × ℝ)`.
- `ProbabilityTheory.CountableMDP.rewardBound`, `ProbabilityTheory.CountableMDP.stateTrans`,
  `ProbabilityTheory.CountableMDP.expectedReward`: uniform reward bound $C \ge 0$, marginal state
  transition probabilities $p(s' \mid s, a)$, and expected immediate rewards
  $R^{\mathcal{M}}(s, a)$.
- `ProbabilityTheory.CountableMDP.IsAdmissiblePolicy`,
  `ProbabilityTheory.CountableMDP.deterministicPolicy`: stationary stochastic policies supported on
  `admissible s` and deterministic selector policies.
- `ProbabilityTheory.CountableMDP.trajMeasure`, `ProbabilityTheory.CountableMDP.discountedReturn`,
  `ProbabilityTheory.CountableMDP.valueFn`, `ProbabilityTheory.CountableMDP.optValueFn`,
  `ProbabilityTheory.CountableMDP.IsOptimalPolicy`: canonical Ionescu--Tulcea trajectory measure
  $\mathbb{P}^s_{\pi, p}$ on `(ℕ → S × ℝ)` (via `TauCeti.Probability.markovChainLaw`), discounted
  return $\sum_{k=0}^\infty \gamma^k R_{k+1}$, policy value $V_\pi^{\mathcal{M}}$, optimal value
  $V_*^{\mathcal{M}}$, and optimal policy predicate $\Pi_*(\mathcal{M})$.
- `ProbabilityTheory.CountableMDP.valueFn_eq_tsum_integral`,
  `ProbabilityTheory.CountableMDP.valueFn_bellman_step`,
  `ProbabilityTheory.CountableMDP.valueFn_zero_discount`: series interchange, one-step Markov
  Bellman evaluation identity, and zero-discount expected-reward evaluation.

## References

* Tobias Joosten, Karl-Heinz Küfer, *Hidden Symmetries and Model Reduction in Markov Decision
  Processes: Explained and Applied to the Multi-period Newsvendor Problem*, arXiv:2209.10295
  (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

universe u v

namespace ProbabilityTheory

/-- A countable-state Markov decision process `(S, A, admissible, rewardSet, dyn)` with
state-dependent finite nonempty admissible action sets `admissible s : Finset A`, a bounded real
reward set `rewardSet : Set ℝ`, and a joint state--reward transition probability mass function
`dyn s a ha : PMF (S × ℝ)` supported in `S × rewardSet`. -/
structure CountableMDP (S : Type u) (A : Type v) where
  /-- Finite set of admissible actions available at each state `s : S`. -/
  admissible : S → Finset A
  /-- Every state admits at least one admissible action. -/
  admissible_nonempty : ∀ s, (admissible s).Nonempty
  /-- Set of possible scalar rewards. -/
  rewardSet : Set ℝ
  /-- Uniform boundedness of the reward set. -/
  rewardSet_bdd : Bornology.IsBounded rewardSet
  /-- Joint next-state and reward transition probability mass function for each admissible pair. -/
  dyn : (s : S) → (a : A) → a ∈ admissible s → PMF (S × ℝ)
  /-- Every reward receiving positive transition mass belongs to `rewardSet`. -/
  dyn_reward_mem :
    ∀ (s : S) (a : A) (ha : a ∈ admissible s) (s' : S) (r : ℝ),
      dyn s a ha (s', r) ≠ 0 → r ∈ rewardSet

namespace CountableMDP

section CoreAPI

variable {S : Type u} {A : Type v} (M : CountableMDP S A)

private lemma exists_rewardBound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ M.rewardSet, |r| ≤ C := by
  obtain ⟨R, hR⟩ := M.rewardSet_bdd.subset_closedBall (0 : ℝ)
  refine ⟨max R 0, le_max_right R 0, fun r hr ↦ ?_⟩
  have hr' : dist r 0 ≤ R := Metric.mem_closedBall.mp (hR hr)
  rw [Real.dist_eq, sub_zero] at hr'
  exact hr'.trans (le_max_left R 0)

/-- Nonnegative uniform bound `C ≥ 0` on `|r|` for all `r ∈ M.rewardSet`. -/
def rewardBound : ℝ :=
  Classical.choose M.exists_rewardBound

/-- Definitional characterization of `CountableMDP.rewardBound`. -/
lemma rewardBound_spec :
    0 ≤ M.rewardBound ∧ ∀ r ∈ M.rewardSet, |r| ≤ M.rewardBound :=
  Classical.choose_spec M.exists_rewardBound

/-- `CountableMDP.rewardBound` is nonnegative. -/
lemma rewardBound_nonneg : 0 ≤ M.rewardBound :=
  M.rewardBound_spec.1

/-- Every reward in `M.rewardSet` has absolute value at most `M.rewardBound`. -/
lemma abs_le_rewardBound {r : ℝ} (hr : r ∈ M.rewardSet) : |r| ≤ M.rewardBound :=
  M.rewardBound_spec.2 r hr

/-- Every reward receiving positive mass under `M.dyn s a ha` has absolute value at most
`M.rewardBound`. -/
lemma abs_le_rewardBound_of_dyn_ne_zero {s : S} {a : A} (ha : a ∈ M.admissible s) {s' : S}
    {r : ℝ} (hne : M.dyn s a ha (s', r) ≠ 0) : |r| ≤ M.rewardBound :=
  M.abs_le_rewardBound (M.dyn_reward_mem s a ha s' r hne)

/-- Marginal state transition probability $p(s' \mid s, a) = \sum_{r \in \mathbb{R}}
p(s', r \mid s, a)$. -/
def stateTrans (s : S) (a : A) (ha : a ∈ M.admissible s) (s' : S) : ℝ :=
  ((M.dyn s a ha).map Prod.fst s').toReal

/-- Definitional unfolding of `CountableMDP.stateTrans`. -/
lemma stateTrans_def (s : S) (a : A) (ha : a ∈ M.admissible s) (s' : S) :
    M.stateTrans s a ha s' = ((M.dyn s a ha).map Prod.fst s').toReal := by rfl

/-- Series formula $p(s' \mid s, a) = \sum_{r \in \mathbb{R}} p(s', r \mid s, a)$ for
`CountableMDP.stateTrans`. -/
lemma stateTrans_eq_tsum (s : S) (a : A) (ha : a ∈ M.admissible s) (s' : S) :
    M.stateTrans s a ha s' = ∑' r : ℝ, (M.dyn s a ha (s', r)).toReal := by
  rw [stateTrans_def, PMF.map_fst_apply]
  have hne : ∀ r : ℝ, M.dyn s a ha (s', r) ≠ ⊤ := fun r ↦ (M.dyn s a ha).apply_ne_top (s', r)
  exact ENNReal.tsum_toReal_eq hne

/-- State transition probabilities are nonnegative. -/
lemma stateTrans_nonneg (s : S) (a : A) (ha : a ∈ M.admissible s) (s' : S) :
    0 ≤ M.stateTrans s a ha s' :=
  ENNReal.toReal_nonneg

/-- State transition probabilities are at most `1`. -/
lemma stateTrans_le_one (s : S) (a : A) (ha : a ∈ M.admissible s) (s' : S) :
    M.stateTrans s a ha s' ≤ 1 := by
  rw [stateTrans_def]
  exact ENNReal.toReal_mono ENNReal.one_ne_top
    (by simpa using PMF.coe_le_one ((M.dyn s a ha).map Prod.fst) s')

/-- Summability of `s' ↦ M.stateTrans s a ha s'`. -/
lemma summable_stateTrans (s : S) (a : A) (ha : a ∈ M.admissible s) :
    Summable fun s' ↦ M.stateTrans s a ha s' := by
  refine ENNReal.summable_toReal ?_
  rw [PMF.tsum_coe]
  exact ENNReal.one_ne_top

/-- The marginal state transition probabilities out of `(s, a)` sum to `1`. -/
lemma tsum_stateTrans_eq_one (s : S) (a : A) (ha : a ∈ M.admissible s) :
    ∑' s' : S, M.stateTrans s a ha s' = 1 := by
  simp only [stateTrans_def]
  have hne : ∀ s' : S, ((M.dyn s a ha).map Prod.fst) s' ≠ ⊤ :=
    fun s' ↦ ((M.dyn s a ha).map Prod.fst).apply_ne_top s'
  rw [← ENNReal.tsum_toReal_eq hne, PMF.tsum_coe, ENNReal.toReal_one]

/-- Expected immediate reward $R^{\mathcal{M}}(s, a) = \sum_{(s', r)} r \, p(s', r \mid s, a)$. -/
def expectedReward (s : S) (a : A) (ha : a ∈ M.admissible s) : ℝ :=
  ∑' p : S × ℝ, p.2 * (M.dyn s a ha p).toReal

/-- Definitional unfolding of `CountableMDP.expectedReward`. -/
lemma expectedReward_def (s : S) (a : A) (ha : a ∈ M.admissible s) :
    M.expectedReward s a ha = ∑' p : S × ℝ, p.2 * (M.dyn s a ha p).toReal := by rfl

/-- Summability of the real weights `p ↦ (M.dyn s a ha p).toReal`. -/
lemma summable_dyn_toReal (s : S) (a : A) (ha : a ∈ M.admissible s) :
    Summable fun p : S × ℝ ↦ (M.dyn s a ha p).toReal := by
  refine ENNReal.summable_toReal ?_
  rw [PMF.tsum_coe]
  exact ENNReal.one_ne_top

/-- The real transition weights `p ↦ (M.dyn s a ha p).toReal` sum to `1`. -/
lemma tsum_dyn_toReal (s : S) (a : A) (ha : a ∈ M.admissible s) :
    ∑' p : S × ℝ, (M.dyn s a ha p).toReal = 1 := by
  have hne : ∀ p : S × ℝ, M.dyn s a ha p ≠ ⊤ := fun p ↦ (M.dyn s a ha).apply_ne_top p
  rw [← ENNReal.tsum_toReal_eq hne, PMF.tsum_coe, ENNReal.toReal_one]

/-- Summability of `p ↦ p.2 * (M.dyn s a ha p).toReal`. -/
lemma summable_reward_mul_dyn (s : S) (a : A) (ha : a ∈ M.admissible s) :
    Summable fun p : S × ℝ ↦ p.2 * (M.dyn s a ha p).toReal := by
  refine Summable.of_norm_bounded (g := fun p : S × ℝ ↦ M.rewardBound * (M.dyn s a ha p).toReal)
    ((M.summable_dyn_toReal s a ha).mul_left M.rewardBound) fun p ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  by_cases hp : M.dyn s a ha p = 0
  · simp [hp]
  · exact mul_le_mul_of_nonneg_right (M.abs_le_rewardBound_of_dyn_ne_zero ha hp)
      ENNReal.toReal_nonneg

/-- The expected immediate reward satisfies $|R^{\mathcal{M}}(s, a)| \le C$. -/
lemma abs_expectedReward_le_rewardBound (s : S) (a : A) (ha : a ∈ M.admissible s) :
    |M.expectedReward s a ha| ≤ M.rewardBound := by
  rw [expectedReward_def]
  have hle : ‖∑' p : S × ℝ, p.2 * (M.dyn s a ha p).toReal‖ ≤
      ∑' p : S × ℝ, ‖p.2 * (M.dyn s a ha p).toReal‖ :=
    norm_tsum_le_tsum_norm (M.summable_reward_mul_dyn s a ha).norm
  rw [Real.norm_eq_abs] at hle
  refine hle.trans ?_
  have hterm : ∀ p : S × ℝ, ‖p.2 * (M.dyn s a ha p).toReal‖ ≤
      M.rewardBound * (M.dyn s a ha p).toReal := fun p ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    by_cases hp : M.dyn s a ha p = 0
    · simp [hp]
    · exact mul_le_mul_of_nonneg_right (M.abs_le_rewardBound_of_dyn_ne_zero ha hp)
        ENNReal.toReal_nonneg
  calc
    ∑' p : S × ℝ, ‖p.2 * (M.dyn s a ha p).toReal‖
      ≤ ∑' p : S × ℝ, M.rewardBound * (M.dyn s a ha p).toReal :=
        Summable.tsum_le_tsum hterm (M.summable_reward_mul_dyn s a ha).norm
          ((M.summable_dyn_toReal s a ha).mul_left M.rewardBound)
    _ = M.rewardBound * ∑' p : S × ℝ, (M.dyn s a ha p).toReal := tsum_mul_left
    _ = M.rewardBound := by rw [M.tsum_dyn_toReal s a ha, mul_one]

/-- A stationary stochastic policy `π : S → PMF A` is admissible for `M` if at every state `s`,
`π s` puts positive mass only on `M.admissible s`. -/
def IsAdmissiblePolicy (π : S → PMF A) : Prop :=
  ∀ s a, π s a ≠ 0 → a ∈ M.admissible s

/-- Definitional unfolding of `CountableMDP.IsAdmissiblePolicy`. -/
lemma isAdmissiblePolicy_def (π : S → PMF A) :
    M.IsAdmissiblePolicy π = (∀ s a, π s a ≠ 0 → a ∈ M.admissible s) := by rfl

/-- Characterization of `CountableMDP.IsAdmissiblePolicy`. -/
@[simp, grind =]
lemma isAdmissiblePolicy_iff {π : S → PMF A} :
    M.IsAdmissiblePolicy π ↔ ∀ s a, π s a ≠ 0 → a ∈ M.admissible s := Iff.rfl

/-- Outside `M.admissible s`, an admissible policy assigns probability `0`. -/
lemma IsAdmissiblePolicy.apply_eq_zero {M : CountableMDP S A} {π : S → PMF A}
    (hπ : M.IsAdmissiblePolicy π) {s : S} {a : A} (ha : a ∉ M.admissible s) : π s a = 0 := by
  by_contra hne
  exact ha (hπ s a hne)

/-- Under an admissible policy `π`, the action probabilities `(π s a).toReal` sum to `1` over
`a ∈ M.admissible s`. -/
lemma IsAdmissiblePolicy.sum_toReal_eq_one {M : CountableMDP S A} {π : S → PMF A}
    (hπ : M.IsAdmissiblePolicy π) (s : S) : ∑ a ∈ M.admissible s, (π s a).toReal = 1 := by
  have hsum : ∑ a ∈ M.admissible s, π s a = 1 := by
    rw [← (π s).tsum_coe]
    refine (tsum_eq_sum (s := M.admissible s) fun a ha ↦ hπ.apply_eq_zero ha).symm
  rw [← ENNReal.toReal_sum fun a _ ↦ (π s).apply_ne_top a, hsum, ENNReal.toReal_one]

/-- Stationary deterministic policy associated with a state-to-action selector `d : S → A`. -/
def deterministicPolicy (d : S → A) : S → PMF A :=
  fun s ↦ PMF.pure (d s)

/-- Definitional unfolding of `CountableMDP.deterministicPolicy`. -/
lemma deterministicPolicy_def (d : S → A) :
    deterministicPolicy d = fun s ↦ PMF.pure (d s) := by rfl

/-- Evaluation formula for `CountableMDP.deterministicPolicy`. -/
@[simp, grind =]
lemma deterministicPolicy_apply (d : S → A) (s : S) :
    deterministicPolicy d s = PMF.pure (d s) := by rfl

/-- A deterministic policy `deterministicPolicy d` is admissible iff `d s ∈ M.admissible s` for
all `s : S`. -/
lemma isAdmissiblePolicy_deterministicPolicy_iff {d : S → A} :
    M.IsAdmissiblePolicy (deterministicPolicy d) ↔ ∀ s, d s ∈ M.admissible s := by
  classical
  simp only [isAdmissiblePolicy_iff, deterministicPolicy_apply, PMF.pure_apply, ne_eq,
    ite_eq_right_iff, one_ne_zero, imp_false, not_not]
  exact ⟨fun h s ↦ h s (d s) rfl, fun h s a ha ↦ ha ▸ h s⟩

/-- Existence of at least one admissible stationary policy in `M`. -/
lemma exists_isAdmissiblePolicy : ∃ π : S → PMF A, M.IsAdmissiblePolicy π :=
  ⟨deterministicPolicy fun s ↦ (M.admissible_nonempty s).choose,
    isAdmissiblePolicy_deterministicPolicy_iff (M := M) |>.mpr
      fun s ↦ (M.admissible_nonempty s).choose_spec⟩

end CoreAPI

section TrajectoryAndValue

variable {S : Type u} {A : Type v} (M : CountableMDP S A)

/-- Discrete measurable space structure on a countable state space `S` (not registered globally). -/
@[expose, instance_reducible]
def discreteSpace (S : Type u) : MeasurableSpace S := ⊤

/-- Product measurable space on `S × ℝ` using the discrete σ-algebra on `S` and Borel σ-algebra
on `ℝ`. -/
@[expose, instance_reducible]
def stateRewardMeasurableSpace (S : Type u) : MeasurableSpace (S × ℝ) :=
  @Prod.instMeasurableSpace S ℝ (discreteSpace S) inferInstance

/-- Canonical trajectory measurable space on `ℕ → S × ℝ`. -/
@[expose, instance_reducible]
def trajMeasurableSpace (S : Type u) : MeasurableSpace (ℕ → S × ℝ) :=
  @MeasurableSpace.pi ℕ (fun _ ↦ S × ℝ) (fun _ ↦ stateRewardMeasurableSpace S)

private instance instDiscreteMeasurableSpace_discreteSpace :
    @DiscreteMeasurableSpace S (discreteSpace S) :=
  @DiscreteMeasurableSpace.mk S (discreteSpace S) fun _ ↦ trivial

private instance instMeasurableSingletonClass_stateReward :
    @MeasurableSingletonClass (S × ℝ) (stateRewardMeasurableSpace S) :=
  @MeasurableSingletonClass.mk (S × ℝ) (stateRewardMeasurableSpace S) fun ⟨s, r⟩ ↦ by
    let : MeasurableSpace S := discreteSpace S
    let : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
    rw [← Set.singleton_prod_singleton]
    exact MeasurableSet.prod trivial (measurableSet_singleton r)

/-- One-step joint state--reward PMF out of state `s` under policy `π`, returning `PMF.pure (s, 0)`
on zero-mass non-admissible branches. -/
def policyStepPMF (π : S → PMF A) (s : S) : PMF (S × ℝ) :=
  (π s).bind fun a ↦
    @dite (PMF (S × ℝ)) (a ∈ M.admissible s) (Classical.propDecidable _)
      (fun ha ↦ M.dyn s a ha) (fun _ ↦ PMF.pure (s, 0))

/-- Definitional unfolding of `CountableMDP.policyStepPMF`. -/
lemma policyStepPMF_def (π : S → PMF A) (s : S) :
    M.policyStepPMF π s =
      (π s).bind fun a ↦
        @dite (PMF (S × ℝ)) (a ∈ M.admissible s) (Classical.propDecidable _)
          (fun ha ↦ M.dyn s a ha) (fun _ ↦ PMF.pure (s, 0)) := by rfl

/-- Evaluation formula for `CountableMDP.policyStepPMF` under an admissible policy. -/
lemma policyStepPMF_apply_of_isAdmissible {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π)
    (s s' : S) (r : ℝ) :
    M.policyStepPMF π s (s', r) =
      ∑ a ∈ (M.admissible s).attach, π s a.val * M.dyn s a.val a.property (s', r) := by
  classical
  rw [policyStepPMF_def, PMF.bind_apply]
  have htsum : (∑' a : A, π s a *
      (@dite (PMF (S × ℝ)) (a ∈ M.admissible s) (Classical.propDecidable _)
        (fun ha ↦ M.dyn s a ha) (fun _ ↦ PMF.pure (s, 0))) (s', r)) =
      ∑ a ∈ M.admissible s, π s a *
        (if ha : a ∈ M.admissible s then M.dyn s a ha (s', r) else 0) := by
    rw [tsum_eq_sum (s := M.admissible s) (fun a ha ↦ by simp [hπ.apply_eq_zero ha])]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    simp [ha]
  rw [htsum, ← Finset.sum_attach (M.admissible s) fun a ↦
    π s a * (if ha : a ∈ M.admissible s then M.dyn s a ha (s', r) else 0)]
  refine Finset.sum_congr rfl fun ⟨a, ha⟩ _ ↦ ?_
  simp [ha]

/-- Support of `M.policyStepPMF π s` is contained in `S × M.rewardSet` whenever `π` is
admissible. -/
lemma policyStepPMF_mem_rewardSet {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π) {s s' : S}
    {r : ℝ} (hne : M.policyStepPMF π s (s', r) ≠ 0) : r ∈ M.rewardSet := by
  rw [policyStepPMF_apply_of_isAdmissible M hπ] at hne
  by_contra hr
  apply hne
  refine Finset.sum_eq_zero fun ⟨a, ha⟩ _ ↦ ?_
  have hd : M.dyn s a ha (s', r) = 0 := by
    by_contra hdz
    exact hr (M.dyn_reward_mem s a ha s' r hdz)
  simp [hd]

/-- One-step Markov kernel on `S × ℝ` induced by policy `π`, depending only on the state
coordinate. -/
def stepKernel (π : S → PMF A) :
    @Kernel (S × ℝ) (S × ℝ) (stateRewardMeasurableSpace S) (stateRewardMeasurableSpace S) :=
  @Kernel.mk (S × ℝ) (S × ℝ) (stateRewardMeasurableSpace S) (stateRewardMeasurableSpace S)
    (fun sr ↦ @PMF.toMeasure (S × ℝ) (stateRewardMeasurableSpace S) (M.policyStepPMF π sr.1))
    (by
      let : MeasurableSpace S := discreteSpace S
      let : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
      have hm : @Measurable S (Measure (S × ℝ)) (discreteSpace S) _
          (fun s ↦ @PMF.toMeasure (S × ℝ) (stateRewardMeasurableSpace S) (M.policyStepPMF π s)) :=
        measurable_from_top
      exact hm.comp measurable_fst)

/-- Definitional unfolding of `CountableMDP.stepKernel`. -/
lemma stepKernel_apply (π : S → PMF A) (sr : S × ℝ) :
    M.stepKernel π sr =
      @PMF.toMeasure (S × ℝ) (stateRewardMeasurableSpace S) (M.policyStepPMF π sr.1) := by rfl

/-- `CountableMDP.stepKernel` is a Markov kernel. -/
lemma isMarkovKernel_stepKernel (π : S → PMF A) :
    @IsMarkovKernel (S × ℝ) (S × ℝ) (stateRewardMeasurableSpace S) (stateRewardMeasurableSpace S)
      (M.stepKernel π) := by
  let : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
  refine ⟨fun sr ↦ ?_⟩
  rw [stepKernel_apply]
  infer_instance

/-- Canonical Ionescu--Tulcea trajectory probability measure $\mathbb{P}^s_{\pi, p}$ on
`ℕ → S × ℝ` starting at `(s, 0)`. -/
def trajMeasure (π : S → PMF A) (s : S) :
    @Measure (ℕ → S × ℝ) (trajMeasurableSpace S) :=
  let : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
  let : IsMarkovKernel (M.stepKernel π) := M.isMarkovKernel_stepKernel π
  TauCeti.Probability.markovChainLaw (Measure.dirac (s, (0 : ℝ))) (M.stepKernel π)

/-- Definitional unfolding of `CountableMDP.trajMeasure`. -/
lemma trajMeasure_def (π : S → PMF A) (s : S) :
    M.trajMeasure π s =
      let : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
      let : IsMarkovKernel (M.stepKernel π) := M.isMarkovKernel_stepKernel π
      TauCeti.Probability.markovChainLaw (Measure.dirac (s, (0 : ℝ))) (M.stepKernel π) := by
  rfl

/-- `CountableMDP.trajMeasure M π s` is a probability measure. -/
lemma isProbabilityMeasure_trajMeasure (π : S → PMF A) (s : S) :
    @IsProbabilityMeasure (ℕ → S × ℝ) (trajMeasurableSpace S) (M.trajMeasure π s) := by
  let : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
  let : IsMarkovKernel (M.stepKernel π) := M.isMarkovKernel_stepKernel π
  change IsProbabilityMeasure
    (TauCeti.Probability.markovChainLaw (Measure.dirac (s, (0 : ℝ))) (M.stepKernel π))
  infer_instance

/-- Total discounted reward $\sum_{k=0}^\infty \gamma^k R_{k+1}(\omega)$ along a trajectory
$\omega : \mathbb{N} \to S \times \mathbb{R}$. -/
def discountedReturn (γ : ℝ) (ω : ℕ → S × ℝ) : ℝ :=
  ∑' k : ℕ, γ ^ k * (ω (k + 1)).2

/-- Definitional unfolding of `CountableMDP.discountedReturn`. -/
lemma discountedReturn_def (γ : ℝ) (ω : ℕ → S × ℝ) :
    discountedReturn γ ω = ∑' k : ℕ, γ ^ k * (ω (k + 1)).2 := by rfl

/-- At zero discount factor `γ = 0`, `discountedReturn` equals the first reward `(ω 1).2`. -/
@[simp, grind =]
lemma discountedReturn_zero (ω : ℕ → S × ℝ) : discountedReturn 0 ω = (ω 1).2 := by
  rw [discountedReturn_def, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [hk]

/-- Discounted policy value function $V_\pi^{\mathcal{M}}(s) =
\mathbb{E}^s_{\pi, p}\bigl[\sum_{k=0}^\infty \gamma^k R_{k+1}\bigr]$. -/
def valueFn (γ : ℝ) (π : S → PMF A) (s : S) : ℝ :=
  @MeasureTheory.integral (ℕ → S × ℝ) ℝ _ _ (trajMeasurableSpace S) (M.trajMeasure π s)
    (discountedReturn γ)

/-- Definitional unfolding of `CountableMDP.valueFn`. -/
lemma valueFn_def (γ : ℝ) (π : S → PMF A) (s : S) :
    M.valueFn γ π s =
      @MeasureTheory.integral (ℕ → S × ℝ) ℝ _ _ (trajMeasurableSpace S) (M.trajMeasure π s)
        (discountedReturn γ) := by rfl

/-- Optimal discounted value function $V_*^{\mathcal{M}}(s) = \sup_{\pi \in \Pi(\mathcal{M})}
V_\pi^{\mathcal{M}}(s)$. -/
def optValueFn (γ : ℝ) (s : S) : ℝ :=
  sSup (Set.range fun π : {π : S → PMF A // M.IsAdmissiblePolicy π} ↦ M.valueFn γ π.val s)

/-- Definitional unfolding of `CountableMDP.optValueFn`. -/
lemma optValueFn_def (γ : ℝ) (s : S) :
    M.optValueFn γ s =
      sSup (Set.range fun π : {π : S → PMF A // M.IsAdmissiblePolicy π} ↦ M.valueFn γ π.val s) := by
  rfl

/-- An admissible policy `π` is optimal for `M` at discount `γ` if `V_π^M(s) = V_*^M(s)` for all
states `s : S`. -/
def IsOptimalPolicy (γ : ℝ) (π : S → PMF A) : Prop :=
  M.IsAdmissiblePolicy π ∧ ∀ s, M.valueFn γ π s = M.optValueFn γ s

/-- Definitional unfolding of `CountableMDP.IsOptimalPolicy`. -/
lemma isOptimalPolicy_def (γ : ℝ) (π : S → PMF A) :
    M.IsOptimalPolicy γ π =
      (M.IsAdmissiblePolicy π ∧ ∀ s, M.valueFn γ π s = M.optValueFn γ s) := by rfl

/-- Characterization of `CountableMDP.IsOptimalPolicy`. -/
@[simp, grind =]
lemma isOptimalPolicy_iff {γ : ℝ} {π : S → PMF A} :
    M.IsOptimalPolicy γ π ↔ M.IsAdmissiblePolicy π ∧ ∀ s, M.valueFn γ π s = M.optValueFn γ s :=
  Iff.rfl

private lemma stepKernel_apply_boundedSet {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π)
    (sr : S × ℝ) :
    let : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
    M.stepKernel π sr (Set.univ ×ˢ Metric.closedBall (0 : ℝ) M.rewardBound) = 1 := by
  let : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
  have hmeas : MeasurableSet (Set.univ ×ˢ Metric.closedBall (0 : ℝ) M.rewardBound : Set (S × ℝ)) :=
    MeasurableSet.univ.prod Metric.isClosed_closedBall.measurableSet
  rw [stepKernel_apply, PMF.toMeasure_apply_eq_one_iff _ hmeas]
  rintro ⟨s', r⟩ hmem
  refine ⟨trivial, ?_⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact M.abs_le_rewardBound (M.policyStepPMF_mem_rewardSet hπ ((PMF.mem_support_iff _ _).mp hmem))

private lemma stepKernel_pow_apply_boundedSet {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π) :
    let : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
    ∀ (n : ℕ) (sr : S × ℝ),
      ((M.stepKernel π) ^ (n + 1)) sr
        (Set.univ ×ˢ Metric.closedBall (0 : ℝ) M.rewardBound) = 1
  | 0, sr => by
    let : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
    rw [zero_add, pow_one]
    exact M.stepKernel_apply_boundedSet hπ sr
  | n + 1, sr => by
    let : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
    have hmeas :
        MeasurableSet (Set.univ ×ˢ Metric.closedBall (0 : ℝ) M.rewardBound : Set (S × ℝ)) :=
      MeasurableSet.univ.prod Metric.isClosed_closedBall.measurableSet
    rw [show n + 1 + 1 = 1 + (n + 1) by omega,
      Kernel.pow_add_apply_eq_lintegral _ 1 (n + 1) _ hmeas]
    have hconst : ∀ y : S × ℝ,
        ((M.stepKernel π) ^ (n + 1)) y
          (Set.univ ×ˢ Metric.closedBall (0 : ℝ) M.rewardBound) = 1 :=
      fun y ↦ stepKernel_pow_apply_boundedSet hπ n y
    simp only [hconst, lintegral_const, pow_one]
    have : IsMarkovKernel (M.stepKernel π) := M.isMarkovKernel_stepKernel π
    rw [measure_univ, one_mul]

/-- Under `M.trajMeasure π s` for an admissible policy `π`, every future reward `R_{k+1}` has
absolute value at most `M.rewardBound` almost surely. -/
lemma rewardAt_ae_abs_le {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π) (s : S) :
    let : MeasurableSpace (ℕ → S × ℝ) := trajMeasurableSpace S
    ∀ᵐ ω ∂(M.trajMeasure π s), ∀ k : ℕ, |(ω (k + 1)).2| ≤ M.rewardBound := by
  let : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
  let : MeasurableSpace (ℕ → S × ℝ) := trajMeasurableSpace S
  let : IsMarkovKernel (M.stepKernel π) := M.isMarkovKernel_stepKernel π
  rw [ae_all_iff]
  intro k
  let B : Set (S × ℝ) := Set.univ ×ˢ Metric.closedBall (0 : ℝ) M.rewardBound
  have hB : MeasurableSet B := MeasurableSet.univ.prod Metric.isClosed_closedBall.measurableSet
  have hev : (fun ω : ℕ → S × ℝ ↦ ω (k + 1)) ⁻¹' B = {ω | |(ω (k + 1)).2| ≤ M.rewardBound} := by
    ext ω
    simp [B, Metric.mem_closedBall]
  have hprob : M.trajMeasure π s ((fun ω : ℕ → S × ℝ ↦ ω (k + 1)) ⁻¹' B) = 1 := by
    rw [← Measure.map_apply (measurable_pi_apply (k + 1)) hB, trajMeasure_def,
      Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _)]
    exact M.stepKernel_pow_apply_boundedSet hπ k (s, 0)
  rw [hev] at hprob
  have hm : MeasurableSet {ω : ℕ → S × ℝ | |(ω (k + 1)).2| ≤ M.rewardBound} := by
    rw [← hev]
    exact hB.preimage (measurable_pi_apply (k + 1))
  have : IsProbabilityMeasure (M.trajMeasure π s) := M.isProbabilityMeasure_trajMeasure π s
  rw [ae_iff, show {ω : ℕ → S × ℝ | ¬|(ω (k + 1)).2| ≤ M.rewardBound} =
      ({ω : ℕ → S × ℝ | |(ω (k + 1)).2| ≤ M.rewardBound})ᶜ from rfl,
    measure_compl hm (measure_ne_top _ _), hprob, measure_univ, tsub_self]

private lemma integrable_term {γ : ℝ} (hγ₀ : 0 ≤ γ) {π : S → PMF A}
    (hπ : M.IsAdmissiblePolicy π) (s : S) (k : ℕ) :
    let : MeasurableSpace (ℕ → S × ℝ) := trajMeasurableSpace S
    Integrable (fun ω : ℕ → S × ℝ ↦ γ ^ k * (ω (k + 1)).2) (M.trajMeasure π s) := by
  let : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
  let : MeasurableSpace (ℕ → S × ℝ) := trajMeasurableSpace S
  have : IsProbabilityMeasure (M.trajMeasure π s) := M.isProbabilityMeasure_trajMeasure π s
  have hm : Measurable fun ω : ℕ → S × ℝ ↦ γ ^ k * (ω (k + 1)).2 :=
    measurable_const.mul (measurable_snd.comp (measurable_pi_apply (k + 1)))
  refine (integrable_const (γ ^ k * M.rewardBound)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [M.rewardAt_ae_abs_le hπ s] with ω hω
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ k)]
  exact mul_le_mul_of_nonneg_left (hω k) (pow_nonneg hγ₀ k)

/-- For `0 ≤ γ < 1` and an admissible policy `π`, the discounted trajectory return is integrable
under `M.trajMeasure π s`. -/
lemma integrable_discountedReturn {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → PMF A}
    (hπ : M.IsAdmissiblePolicy π) (s : S) :
    let : MeasurableSpace (ℕ → S × ℝ) := trajMeasurableSpace S
    Integrable (discountedReturn γ) (M.trajMeasure π s) := by
  let : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
  let : MeasurableSpace (ℕ → S × ℝ) := trajMeasurableSpace S
  have : IsProbabilityMeasure (M.trajMeasure π s) := M.isProbabilityMeasure_trajMeasure π s
  have hm : Measurable (discountedReturn γ : (ℕ → S × ℝ) → ℝ) :=
    Measurable.tsum fun k ↦ measurable_const.mul (measurable_snd.comp (measurable_pi_apply (k + 1)))
  refine (integrable_const (M.rewardBound / (1 - γ))).mono' hm.aestronglyMeasurable ?_
  filter_upwards [M.rewardAt_ae_abs_le hπ s] with ω hω
  have hsum : Summable fun k : ℕ ↦ γ ^ k * M.rewardBound :=
    (summable_geometric_of_lt_one hγ₀ hγ₁).mul_right M.rewardBound
  have hterm : Summable fun k : ℕ ↦ γ ^ k * (ω (k + 1)).2 := by
    refine Summable.of_norm_bounded hsum fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ k)]
    exact mul_le_mul_of_nonneg_left (hω k) (pow_nonneg hγ₀ k)
  rw [Real.norm_eq_abs, discountedReturn_def]
  calc
    |∑' k : ℕ, γ ^ k * (ω (k + 1)).2|
      ≤ ∑' k : ℕ, |γ ^ k * (ω (k + 1)).2| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hterm.norm
    _ ≤ ∑' k : ℕ, γ ^ k * M.rewardBound := by
        refine Summable.tsum_le_tsum (fun k ↦ ?_) hterm.norm hsum
        rw [abs_mul, abs_of_nonneg (pow_nonneg hγ₀ k)]
        exact mul_le_mul_of_nonneg_left (hω k) (pow_nonneg hγ₀ k)
    _ = M.rewardBound / (1 - γ) := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one hγ₀ hγ₁, inv_mul_eq_div]

/-- Uniform discounted value bound $|V_\pi^{\mathcal{M}}(s)| \le C / (1 - \gamma)$. -/
lemma abs_valueFn_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → PMF A}
    (hπ : M.IsAdmissiblePolicy π) (s : S) :
    |M.valueFn γ π s| ≤ M.rewardBound / (1 - γ) := by
  let : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
  let : MeasurableSpace (ℕ → S × ℝ) := trajMeasurableSpace S
  have : IsProbabilityMeasure (M.trajMeasure π s) := M.isProbabilityMeasure_trajMeasure π s
  rw [valueFn_def, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle : (fun ω : ℕ → S × ℝ ↦ ‖discountedReturn γ ω‖) ≤ᵐ[M.trajMeasure π s]
      fun _ ↦ M.rewardBound / (1 - γ) := by
    filter_upwards [M.rewardAt_ae_abs_le hπ s] with ω hω
    have hsum : Summable fun k : ℕ ↦ γ ^ k * M.rewardBound :=
      (summable_geometric_of_lt_one hγ₀ hγ₁).mul_right M.rewardBound
    have hterm : Summable fun k : ℕ ↦ γ ^ k * (ω (k + 1)).2 := by
      refine Summable.of_norm_bounded hsum fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ k)]
      exact mul_le_mul_of_nonneg_left (hω k) (pow_nonneg hγ₀ k)
    rw [Real.norm_eq_abs, discountedReturn_def]
    calc
      |∑' k : ℕ, γ ^ k * (ω (k + 1)).2|
        ≤ ∑' k : ℕ, |γ ^ k * (ω (k + 1)).2| := by
          simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hterm.norm
      _ ≤ ∑' k : ℕ, γ ^ k * M.rewardBound := by
          refine Summable.tsum_le_tsum (fun k ↦ ?_) hterm.norm hsum
          rw [abs_mul, abs_of_nonneg (pow_nonneg hγ₀ k)]
          exact mul_le_mul_of_nonneg_left (hω k) (pow_nonneg hγ₀ k)
      _ = M.rewardBound / (1 - γ) := by
          rw [tsum_mul_right, tsum_geometric_of_lt_one hγ₀ hγ₁, inv_mul_eq_div]
  refine (integral_mono_ae (M.integrable_discountedReturn hγ₀ hγ₁ hπ s).norm
    (integrable_const _) hle).trans_eq ?_
  simp

/-- Term-by-term expectation series $V_\pi^{\mathcal{M}}(s) =
\sum_{k=0}^\infty \gamma^k \, \mathbb{E}^s_{\pi, p}[R_{k+1}]$. -/
theorem valueFn_eq_tsum_integral {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → PMF A}
    (hπ : M.IsAdmissiblePolicy π) (s : S) :
    let : MeasurableSpace (ℕ → S × ℝ) := trajMeasurableSpace S
    M.valueFn γ π s =
      ∑' k : ℕ, γ ^ k * ∫ ω : ℕ → S × ℝ, (ω (k + 1)).2 ∂(M.trajMeasure π s) := by
  let : MeasurableSpace (ℕ → S × ℝ) := trajMeasurableSpace S
  have : IsProbabilityMeasure (M.trajMeasure π s) := M.isProbabilityMeasure_trajMeasure π s
  have hF_int : ∀ k : ℕ,
      Integrable (fun ω : ℕ → S × ℝ ↦ γ ^ k * (ω (k + 1)).2) (M.trajMeasure π s) :=
    M.integrable_term hγ₀ hπ s
  have hF_sum :
      Summable fun k : ℕ ↦ ∫ ω : ℕ → S × ℝ, ‖γ ^ k * (ω (k + 1)).2‖ ∂(M.trajMeasure π s) := by
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right M.rewardBound)
    have hle : (fun ω : ℕ → S × ℝ ↦ ‖γ ^ k * (ω (k + 1)).2‖) ≤ᵐ[M.trajMeasure π s]
        fun _ ↦ γ ^ k * M.rewardBound := by
      filter_upwards [M.rewardAt_ae_abs_le hπ s] with ω hω
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ k)]
      exact mul_le_mul_of_nonneg_left (hω k) (pow_nonneg hγ₀ k)
    refine (integral_mono_ae (hF_int k).norm (integrable_const _) hle).trans_eq ?_
    rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  rw [valueFn_def,
    show discountedReturn γ = fun ω : ℕ → S × ℝ ↦ ∑' k : ℕ, γ ^ k * (ω (k + 1)).2 from
      funext (discountedReturn_def γ)]
  change ∫ ω, ∑' k : ℕ, γ ^ k * (ω (k + 1)).2 ∂(M.trajMeasure π s) = _
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  refine tsum_congr fun k ↦ ?_
  exact integral_const_mul (γ ^ k) _

private lemma integral_pmf_toMeasure_eq_tsum (p : PMF (S × ℝ)) (f : S × ℝ → ℝ)
    {B : ℝ} (hf : @Measurable (S × ℝ) ℝ (stateRewardMeasurableSpace S) _ f)
    (hB : ∀ s' r, p (s', r) ≠ 0 → |f (s', r)| ≤ B) :
    let : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
    ∫ x : S × ℝ, f x ∂(@PMF.toMeasure (S × ℝ) (stateRewardMeasurableSpace S) p) =
      ∑' x : S × ℝ, f x * (p x).toReal := by
  let : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
  let : MeasurableSingletonClass (S × ℝ) := instMeasurableSingletonClass_stateReward
  have : IsProbabilityMeasure (@PMF.toMeasure (S × ℝ) _ p) := PMF.toMeasure.isProbabilityMeasure p
  have hsup : p.toMeasure p.support = 1 :=
    (PMF.toMeasure_apply_eq_one_iff p p.support_countable.measurableSet).mpr fun _ h ↦ h
  have hae : ∀ᵐ x : S × ℝ ∂p.toMeasure, ‖f x‖ ≤ B := by
    rw [ae_iff]
    refine measure_mono_null (fun ⟨s', r⟩ hnot ↦ ?_)
      (by rw [measure_compl p.support_countable.measurableSet (measure_ne_top _ _),
        hsup, measure_univ, tsub_self])
    intro hmem
    exact hnot (hB s' r ((PMF.mem_support_iff _ _).mp hmem))
  have hint : Integrable f p.toMeasure :=
    (integrable_const B).mono' hf.aestronglyMeasurable hae
  rw [PMF.integral_eq_tsum p f hint]
  refine tsum_congr fun x ↦ ?_
  rw [smul_eq_mul, mul_comm]

private lemma stepKernel_pow_fst_independent {π : S → PMF A} :
    let : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
    ∀ (n : ℕ) (s : S) (r : ℝ),
      ((M.stepKernel π) ^ (n + 1)) (s, r) = ((M.stepKernel π) ^ (n + 1)) (s, 0)
  | 0, s, r => by
    let : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
    rw [zero_add, pow_one, stepKernel_apply, stepKernel_apply]
  | n + 1, s, r => by
    let : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
    ext U hU
    rw [show n + 1 + 1 = 1 + (n + 1) by omega,
      Kernel.pow_add_apply_eq_lintegral _ 1 (n + 1) _ hU,
      Kernel.pow_add_apply_eq_lintegral _ 1 (n + 1) _ hU,
      pow_one, stepKernel_apply, stepKernel_apply]

private lemma isMarkovKernel_stepKernel_pow {π : S → PMF A} :
    let : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
    ∀ m : ℕ, IsMarkovKernel ((M.stepKernel π) ^ m)
  | 0 => by
    let : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
    rw [pow_zero]
    change IsMarkovKernel Kernel.id
    infer_instance
  | n + 1 => by
    let : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
    let : IsMarkovKernel (M.stepKernel π) := M.isMarkovKernel_stepKernel π
    have : IsMarkovKernel ((M.stepKernel π) ^ n) := isMarkovKernel_stepKernel_pow n
    rw [pow_succ]
    change IsMarkovKernel ((M.stepKernel π ^ n) ∘ₖ M.stepKernel π)
    infer_instance

private lemma integrable_snd_stepKernel_pow {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π)
    (k : ℕ) (s : S) :
    let : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
    Integrable (fun sr : S × ℝ ↦ sr.2) (((M.stepKernel π) ^ (k + 1)) (s, 0)) := by
  let : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
  have : IsMarkovKernel ((M.stepKernel π) ^ (k + 1)) := M.isMarkovKernel_stepKernel_pow (k + 1)
  have hB : MeasurableSet (Set.univ ×ˢ Metric.closedBall (0 : ℝ) M.rewardBound : Set (S × ℝ)) :=
    MeasurableSet.univ.prod Metric.isClosed_closedBall.measurableSet
  have hprob :
      ((M.stepKernel π) ^ (k + 1)) (s, 0)
        (Set.univ ×ˢ Metric.closedBall (0 : ℝ) M.rewardBound) = 1 :=
    M.stepKernel_pow_apply_boundedSet hπ k (s, 0)
  have hcompl :
      ((M.stepKernel π) ^ (k + 1)) (s, 0)
        (Set.univ ×ˢ Metric.closedBall (0 : ℝ) M.rewardBound)ᶜ = 0 := by
    rw [measure_compl hB (measure_ne_top _ _), hprob, measure_univ, tsub_self]
  refine (integrable_const M.rewardBound).mono' measurable_snd.aestronglyMeasurable ?_
  rw [ae_iff]
  refine measure_mono_null (fun ⟨s', r⟩ hr ↦ ?_) hcompl
  simpa [Metric.mem_closedBall, Real.dist_eq] using hr

private lemma integral_rewardAt_eq_stepKernel_pow {π : S → PMF A}
    (hπ : M.IsAdmissiblePolicy π) (k : ℕ) (s : S) :
    let : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
    let : MeasurableSpace (ℕ → S × ℝ) := trajMeasurableSpace S
    ∫ ω : ℕ → S × ℝ, (ω (k + 1)).2 ∂(M.trajMeasure π s) =
      ∫ sr : S × ℝ, sr.2 ∂(((M.stepKernel π) ^ (k + 1)) (s, 0)) := by
  let : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
  let : MeasurableSpace (ℕ → S × ℝ) := trajMeasurableSpace S
  let : IsMarkovKernel (M.stepKernel π) := M.isMarkovKernel_stepKernel π
  have hmap : (M.trajMeasure π s).map (fun ω : ℕ → S × ℝ ↦ ω (k + 1)) =
      ((M.stepKernel π) ^ (k + 1)) (s, 0) := by
    rw [trajMeasure_def, Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _)]
  have hint := M.integrable_snd_stepKernel_pow hπ k s
  rw [← hmap] at hint
  rw [← hmap, MeasureTheory.integral_map (measurable_pi_apply (k + 1)).aemeasurable hint.1]

private lemma abs_integral_rewardAt_le {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π)
    (k : ℕ) (s : S) :
    let : MeasurableSpace (ℕ → S × ℝ) := trajMeasurableSpace S
    |∫ ω : ℕ → S × ℝ, (ω (k + 1)).2 ∂(M.trajMeasure π s)| ≤ M.rewardBound := by
  let : MeasurableSpace (ℕ → S × ℝ) := trajMeasurableSpace S
  have : IsProbabilityMeasure (M.trajMeasure π s) := M.isProbabilityMeasure_trajMeasure π s
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle : (fun ω : ℕ → S × ℝ ↦ ‖(ω (k + 1)).2‖) ≤ᵐ[M.trajMeasure π s] fun _ ↦ M.rewardBound := by
    filter_upwards [M.rewardAt_ae_abs_le hπ s] with ω hω
    simpa [Real.norm_eq_abs] using hω k
  have hint : Integrable (fun ω : ℕ → S × ℝ ↦ (ω (k + 1)).2) (M.trajMeasure π s) := by
    simpa using M.integrable_term zero_le_one hπ s k
  refine (integral_mono_ae hint.norm (integrable_const _) hle).trans_eq ?_
  simp

private lemma integral_rewardAt_one {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π) (s : S) :
    let : MeasurableSpace (ℕ → S × ℝ) := trajMeasurableSpace S
    ∫ ω : ℕ → S × ℝ, (ω 1).2 ∂(M.trajMeasure π s) =
      ∑ a ∈ (M.admissible s).attach, (π s a.val).toReal * M.expectedReward s a.val a.property := by
  let : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
  let : MeasurableSpace (ℕ → S × ℝ) := trajMeasurableSpace S
  rw [M.integral_rewardAt_eq_stepKernel_pow hπ 0 s, zero_add, pow_one, stepKernel_apply]
  rw [integral_pmf_toMeasure_eq_tsum (S := S) (M.policyStepPMF π s) Prod.snd measurable_snd
    fun s' r hne ↦ M.abs_le_rewardBound (M.policyStepPMF_mem_rewardSet hπ hne)]
  have hterm : ∀ p : S × ℝ,
      p.2 * (M.policyStepPMF π s p).toReal =
        ∑ a ∈ (M.admissible s).attach,
          (π s a.val).toReal * (p.2 * (M.dyn s a.val a.property p).toReal) := by
    rintro ⟨s', r⟩
    rw [M.policyStepPMF_apply_of_isAdmissible hπ s s' r,
      ENNReal.toReal_sum (fun ⟨a, ha⟩ _ ↦
        ENNReal.mul_ne_top ((π s).apply_ne_top a) ((M.dyn s a ha).apply_ne_top (s', r)))]
    simp only [ENNReal.toReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨a, ha⟩ _ ↦ ?_
    ring
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (fun ⟨a, ha⟩ _ ↦
    (M.summable_reward_mul_dyn s a ha).mul_left (π s a).toReal)]
  refine Finset.sum_congr rfl fun ⟨a, ha⟩ _ ↦ ?_
  rw [tsum_mul_left, M.expectedReward_def]

private lemma integral_rewardAt_succ {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π)
    (k : ℕ) (s : S) :
    let : MeasurableSpace (ℕ → S × ℝ) := trajMeasurableSpace S
    ∫ ω : ℕ → S × ℝ, (ω (k + 2)).2 ∂(M.trajMeasure π s) =
      ∑ a ∈ (M.admissible s).attach,
        (π s a.val).toReal *
          ∑' s' : S,
            M.stateTrans s a.val a.property s' *
              ∫ ω : ℕ → S × ℝ, (ω (k + 1)).2 ∂(M.trajMeasure π s') := by
  let : MeasurableSpace S := discreteSpace S
  let : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
  let : MeasurableSpace (ℕ → S × ℝ) := trajMeasurableSpace S
  let : IsMarkovKernel (M.stepKernel π) := M.isMarkovKernel_stepKernel π
  rw [M.integral_rewardAt_eq_stepKernel_pow hπ (k + 1) s]
  have hpow : ((M.stepKernel π) ^ (k + 1 + 1)) (s, 0) =
      (@PMF.toMeasure (S × ℝ) _ (M.policyStepPMF π s)).bind
        (fun sr ↦ ((M.stepKernel π) ^ (k + 1)) sr) := by
    rw [Kernel.pow_add, Kernel.comp_apply, pow_one, stepKernel_apply]
  rw [hpow, MeasureTheory.Measure.integral_bind]
  rotate_left
  · exact (((M.stepKernel π) ^ (k + 1)).measurable).aemeasurable
  · rw [← hpow]
    exact M.integrable_snd_stepKernel_pow hπ (k + 1) s
  let g : S → ℝ := fun s₁ ↦ ∫ ω : ℕ → S × ℝ, (ω (k + 1)).2 ∂(M.trajMeasure π s₁)
  have hg_eq : ∀ sr : S × ℝ,
      (∫ sr' : S × ℝ, sr'.2 ∂(((M.stepKernel π) ^ (k + 1)) sr)) = g sr.1 := fun ⟨s₁, r₁⟩ ↦ by
    rw [M.stepKernel_pow_fst_independent k s₁ r₁, ← M.integral_rewardAt_eq_stepKernel_pow hπ k s₁]
  simp_rw [hg_eq]
  rw [integral_pmf_toMeasure_eq_tsum (S := S) (M.policyStepPMF π s) (fun sr ↦ g sr.1)
    ((measurable_from_top (α := S) (f := g)).comp measurable_fst)
    (fun s' _ _ ↦ M.abs_integral_rewardAt_le hπ k s')]
  have hterm : ∀ p : S × ℝ,
      g p.1 * (M.policyStepPMF π s p).toReal =
        ∑ a ∈ (M.admissible s).attach,
          (π s a.val).toReal * (g p.1 * (M.dyn s a.val a.property p).toReal) := by
    rintro ⟨s', r⟩
    rw [M.policyStepPMF_apply_of_isAdmissible hπ s s' r,
      ENNReal.toReal_sum (fun ⟨a, ha⟩ _ ↦
        ENNReal.mul_ne_top ((π s).apply_ne_top a) ((M.dyn s a ha).apply_ne_top (s', r)))]
    simp only [ENNReal.toReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨a, ha⟩ _ ↦ ?_
    ring
  simp_rw [hterm]
  have hs_sum : ∀ (a : A) (ha : a ∈ M.admissible s),
      Summable fun p : S × ℝ ↦ g p.1 * (M.dyn s a ha p).toReal := fun a ha ↦ by
    refine Summable.of_norm_bounded
      (g := fun p : S × ℝ ↦ M.rewardBound * (M.dyn s a ha p).toReal)
      ((M.summable_dyn_toReal s a ha).mul_left M.rewardBound) fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_right (M.abs_integral_rewardAt_le hπ k p.1) ENNReal.toReal_nonneg
  rw [Summable.tsum_finsetSum (fun ⟨a, ha⟩ _ ↦ (hs_sum a ha).mul_left (π s a).toReal)]
  refine Finset.sum_congr rfl fun ⟨a, ha⟩ _ ↦ ?_
  rw [tsum_mul_left]
  congr 1
  rw [(hs_sum a ha).tsum_prod' fun s' ↦ (hs_sum a ha).prod_factor s']
  refine tsum_congr fun s' ↦ ?_
  dsimp only
  rw [tsum_mul_left, M.stateTrans_eq_tsum s a ha s', mul_comm]

/-- One-step Bellman evaluation equation for the trajectory value function $V_\pi^{\mathcal{M}}$:
for $0 \le \gamma < 1$,
$$V_\pi^{\mathcal{M}}(s) = \sum_{a \in \mathcal{A}(s)} \pi(a \mid s) \Bigl(R^{\mathcal{M}}(s, a)
+ \gamma \sum_{s' \in S} p(s' \mid s, a)\, V_\pi^{\mathcal{M}}(s')\Bigr).$$ -/
theorem valueFn_bellman_step {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → PMF A}
    (hπ : M.IsAdmissiblePolicy π) (s : S) :
    M.valueFn γ π s =
      ∑ a ∈ (M.admissible s).attach,
        (π s a.val).toReal *
          (M.expectedReward s a.val a.property +
            γ * ∑' s' : S, M.stateTrans s a.val a.property s' * M.valueFn γ π s') := by
  let : MeasurableSpace (ℕ → S × ℝ) := trajMeasurableSpace S
  rw [M.valueFn_eq_tsum_integral hγ₀ hγ₁ hπ s]
  have hsum_k :
      Summable fun k : ℕ ↦ γ ^ k * ∫ ω : ℕ → S × ℝ, (ω (k + 1)).2 ∂(M.trajMeasure π s) := by
    refine Summable.of_norm_bounded
      (g := fun k : ℕ ↦ γ ^ k * M.rewardBound)
      ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right M.rewardBound) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ k)]
    exact mul_le_mul_of_nonneg_left (M.abs_integral_rewardAt_le hπ k s) (pow_nonneg hγ₀ k)
  rw [hsum_k.tsum_eq_zero_add, pow_zero, one_mul, M.integral_rewardAt_one hπ s]
  have hshift :
      (∑' k : ℕ, γ ^ (k + 1) * ∫ ω : ℕ → S × ℝ, (ω (k + 2)).2 ∂(M.trajMeasure π s)) =
        ∑ a ∈ (M.admissible s).attach,
          (π s a.val).toReal *
            (γ * ∑' s' : S, M.stateTrans s a.val a.property s' * M.valueFn γ π s') := by
    have hterm_k : ∀ k : ℕ,
        γ ^ (k + 1) * ∫ ω : ℕ → S × ℝ, (ω (k + 2)).2 ∂(M.trajMeasure π s) =
          ∑ a ∈ (M.admissible s).attach,
            (π s a.val).toReal *
              (γ * (γ ^ k * ∑' s' : S,
                M.stateTrans s a.val a.property s' *
                  ∫ ω : ℕ → S × ℝ, (ω (k + 1)).2 ∂(M.trajMeasure π s'))) := fun k ↦ by
      rw [M.integral_rewardAt_succ hπ k s, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ⟨a, ha⟩ _ ↦ ?_
      rw [pow_succ']
      ring
    simp_rw [hterm_k]
    have hsum_a : ∀ (a : A) (ha : a ∈ M.admissible s),
        Summable fun k : ℕ ↦
          (π s a).toReal *
            (γ * (γ ^ k * ∑' s' : S,
              M.stateTrans s a ha s' *
                ∫ ω : ℕ → S × ℝ, (ω (k + 1)).2 ∂(M.trajMeasure π s'))) := fun a ha ↦ by
      refine Summable.of_norm_bounded
        (g := fun k : ℕ ↦ (π s a).toReal * (γ * (γ ^ k * M.rewardBound)))
        (((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right M.rewardBound).mul_left
          ((π s a).toReal * γ) |>.congr fun k ↦ by ring) fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_mul,
        abs_of_nonneg hγ₀, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ k)]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ₀ k)) hγ₀) ENNReal.toReal_nonneg
      have hss : Summable fun s' : S ↦
          M.stateTrans s a ha s' * ∫ ω : ℕ → S × ℝ, (ω (k + 1)).2 ∂(M.trajMeasure π s') :=
        Summable.of_norm_bounded
          (g := fun s' : S ↦ M.stateTrans s a ha s' * M.rewardBound)
          ((M.summable_stateTrans s a ha).mul_right M.rewardBound) fun s' ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (M.stateTrans_nonneg s a ha s')]
            exact mul_le_mul_of_nonneg_left (M.abs_integral_rewardAt_le hπ k s')
              (M.stateTrans_nonneg s a ha s')
      calc
        |∑' s' : S, M.stateTrans s a ha s' *
            ∫ ω : ℕ → S × ℝ, (ω (k + 1)).2 ∂(M.trajMeasure π s')|
          ≤ ∑' s' : S, |M.stateTrans s a ha s' *
              ∫ ω : ℕ → S × ℝ, (ω (k + 1)).2 ∂(M.trajMeasure π s')| := by
            simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hss.norm
        _ ≤ ∑' s' : S, M.stateTrans s a ha s' * M.rewardBound := by
            refine Summable.tsum_le_tsum (fun s' ↦ ?_) hss.norm
              ((M.summable_stateTrans s a ha).mul_right M.rewardBound)
            rw [abs_mul, abs_of_nonneg (M.stateTrans_nonneg s a ha s')]
            exact mul_le_mul_of_nonneg_left (M.abs_integral_rewardAt_le hπ k s')
              (M.stateTrans_nonneg s a ha s')
        _ = M.rewardBound := by rw [tsum_mul_right, M.tsum_stateTrans_eq_one s a ha, one_mul]
    rw [Summable.tsum_finsetSum (fun ⟨a, ha⟩ _ ↦ hsum_a a ha)]
    refine Finset.sum_congr rfl fun ⟨a, ha⟩ _ ↦ ?_
    rw [tsum_mul_left, tsum_mul_left]
    congr 2
    have hprod_sum :
        Summable (Function.uncurry fun (k : ℕ) (s' : S) ↦
          γ ^ k * (M.stateTrans s a ha s' *
            ∫ ω : ℕ → S × ℝ, (ω (k + 1)).2 ∂(M.trajMeasure π s'))) := by
      have hnonneg :
          Summable fun p : ℕ × S ↦
            (γ ^ p.1 * M.rewardBound) * M.stateTrans s a ha p.2 :=
        ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right M.rewardBound).mul_of_nonneg
          (M.summable_stateTrans s a ha)
          (fun k ↦ mul_nonneg (pow_nonneg hγ₀ k) M.rewardBound_nonneg)
          (fun s' ↦ M.stateTrans_nonneg s a ha s')
      refine Summable.of_norm_bounded hnonneg fun ⟨k, s'⟩ ↦ ?_
      rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (pow_nonneg hγ₀ k), abs_mul, abs_of_nonneg (M.stateTrans_nonneg s a ha s')]
      calc
        γ ^ k * (M.stateTrans s a ha s' * |∫ ω, (ω (k + 1)).2 ∂(M.trajMeasure π s')|)
          ≤ γ ^ k * (M.stateTrans s a ha s' * M.rewardBound) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (M.abs_integral_rewardAt_le hπ k s')
                (M.stateTrans_nonneg s a ha s')) (pow_nonneg hγ₀ k)
        _ = (γ ^ k * M.rewardBound) * M.stateTrans s a ha s' := by ring
    have hcomm :
        (∑' k : ℕ, ∑' s' : S,
          γ ^ k * (M.stateTrans s a ha s' *
            ∫ ω : ℕ → S × ℝ, (ω (k + 1)).2 ∂(M.trajMeasure π s'))) =
          ∑' s' : S, ∑' k : ℕ,
            γ ^ k * (M.stateTrans s a ha s' *
              ∫ ω : ℕ → S × ℝ, (ω (k + 1)).2 ∂(M.trajMeasure π s')) :=
      (Summable.tsum_comm (f := fun (k : ℕ) (s' : S) ↦
        γ ^ k * (M.stateTrans s a ha s' *
          ∫ ω : ℕ → S × ℝ, (ω (k + 1)).2 ∂(M.trajMeasure π s'))) hprod_sum).symm
    calc
      (∑' k : ℕ, γ ^ k * ∑' s' : S,
          M.stateTrans s a ha s' * ∫ ω : ℕ → S × ℝ, (ω (k + 1)).2 ∂(M.trajMeasure π s'))
        = ∑' k : ℕ, ∑' s' : S,
            γ ^ k * (M.stateTrans s a ha s' *
              ∫ ω : ℕ → S × ℝ, (ω (k + 1)).2 ∂(M.trajMeasure π s')) := by
          refine tsum_congr fun k ↦ tsum_mul_left.symm
      _ = ∑' s' : S, ∑' k : ℕ,
            γ ^ k * (M.stateTrans s a ha s' *
              ∫ ω : ℕ → S × ℝ, (ω (k + 1)).2 ∂(M.trajMeasure π s')) := hcomm
      _ = ∑' s' : S, M.stateTrans s a ha s' * M.valueFn γ π s' := by
          refine tsum_congr fun s' ↦ ?_
          rw [M.valueFn_eq_tsum_integral hγ₀ hγ₁ hπ s']
          calc
            (∑' k : ℕ, γ ^ k * (M.stateTrans s a ha s' *
                ∫ ω : ℕ → S × ℝ, (ω (k + 1)).2 ∂(M.trajMeasure π s')))
              = ∑' k : ℕ, M.stateTrans s a ha s' *
                  (γ ^ k * ∫ ω : ℕ → S × ℝ, (ω (k + 1)).2 ∂(M.trajMeasure π s')) :=
                tsum_congr fun k ↦ by ring
            _ = M.stateTrans s a ha s' *
                  ∑' k : ℕ, γ ^ k * ∫ ω : ℕ → S × ℝ, (ω (k + 1)).2 ∂(M.trajMeasure π s') :=
                tsum_mul_left
  rw [hshift, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨a, ha⟩ _ ↦ ?_
  ring

/-- Zero-discount formula: at $\gamma = 0$, $V_\pi^{\mathcal{M}}(s) =
\sum_{a \in \mathcal{A}(s)} \pi(a \mid s)\, R^{\mathcal{M}}(s, a)$. -/
theorem valueFn_zero_discount {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π) (s : S) :
    M.valueFn 0 π s =
      ∑ a ∈ (M.admissible s).attach, (π s a.val).toReal * M.expectedReward s a.val a.property := by
  simpa using M.valueFn_bellman_step le_rfl zero_lt_one hπ s

end TrajectoryAndValue

end CountableMDP

end ProbabilityTheory

end
