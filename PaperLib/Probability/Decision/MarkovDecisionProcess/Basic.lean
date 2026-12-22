module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.MetricSpace.Contracting

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discounted Markov Decision Processes: Bellman Operators, Contractions, and Policy Improvement

Operator-theoretic foundations for infinite-horizon discounted Markov decision processes on finite
state spaces directly on canonical `Mathlib` and `TauCeti` probability mass functions (`PMF`),
supremum-norm value spaces (`S → ℝ`), and Banach contractions (`ContractingWith`): deterministic,
randomized, and optimal Bellman operators, occupancy-flow predicate API, `Fin 2` witnesses,
supremum-norm contractions, verification principles, Howard's policy improvement, and existence and
sufficiency of deterministic stationary greedy optimal policies.

## Main declarations

- `ProbabilityTheory.bellmanActionVal`, `ProbabilityTheory.policyBellmanOp`,
  `ProbabilityTheory.randPolicyBellmanOp`, `ProbabilityTheory.optBellmanOp`: state-action Bellman
  evaluation and deterministic, randomized, and optimal Bellman operators on `S → ℝ`.
- `ProbabilityTheory.IsGreedyPolicy`, `ProbabilityTheory.greedyPolicy`,
  `ProbabilityTheory.IsBellmanOccupancyFlow`: greedy deterministic stationary policies and
  discounted Bellman occupancy-flow predicates, with positive and negative witnesses on `Fin 2`.
- `ProbabilityTheory.policyValue`, `ProbabilityTheory.randPolicyValue`,
  `ProbabilityTheory.optValue`: unique Banach fixed-point value vectors of the deterministic,
  randomized, and optimal Bellman operators for `0 ≤ γ < 1`, together with superharmonic and
  subharmonic verification principles and geometric value-iteration error bounds.
- `ProbabilityTheory.policyValue_le_of_le_policyBellmanOp`,
  `ProbabilityTheory.policyValue_lt_of_le_of_lt_policyBellmanOp`,
  `ProbabilityTheory.policyValue_eq_optValue_of_isGreedyPolicy`,
  `ProbabilityTheory.exists_policyValue_eq_optValue`,
  `ProbabilityTheory.randPolicyValue_le_optValue`, `ProbabilityTheory.policyValue_le_optValue`:
  Howard's policy improvement and deterministic stationary optimality.

## References

* Jalal Arabneydi, Aditya Mahajan, *Team Optimal Control of Coupled Subsystems with Mean-Field
  Sharing*, arXiv:2012.01418 (2020) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Bellman Operators and Occupancy-Flow Predicates -/

section DeterministicBellmanDefs
variable {S A : Type*} [Fintype S] (P : S → A → PMF S) (r : S → A → ℝ)

/-- State-action Bellman evaluation $r(s, a) + \gamma \sum_{s' \in S} P(s' \mid s, a)\,v(s')$. -/
def bellmanActionVal (γ : ℝ) (v : S → ℝ) (s : S) (a : A) : ℝ :=
  r s a + γ * ∑ s' : S, (P s a s').toReal * v s'

/-- Definitional unfolding of `ProbabilityTheory.bellmanActionVal`. -/
lemma bellmanActionVal_def (γ : ℝ) (v : S → ℝ) (s : S) (a : A) :
    bellmanActionVal P r γ v s a = r s a + γ * ∑ s' : S, (P s a s').toReal * v s' := (rfl)

/-- At zero discount factor $\gamma = 0$, `bellmanActionVal` reduces to the immediate reward. -/
@[simp, grind =] lemma bellmanActionVal_zero_discount (v : S → ℝ) (s : S) (a : A) :
    bellmanActionVal P r 0 v s a = r s a := by simp [bellmanActionVal]

/-- At the zero continuation value vector, `bellmanActionVal` reduces to the immediate reward. -/
@[simp, grind =] lemma bellmanActionVal_zero_val (γ : ℝ) (s : S) (a : A) :
    bellmanActionVal P r γ 0 s a = r s a := by simp [bellmanActionVal]

/-- Shifting $v$ by a constant $c$ shifts every state-action Bellman value by $\gamma c$. -/
lemma bellmanActionVal_add_const (γ : ℝ) (v : S → ℝ) (c : ℝ) (s : S) (a : A) :
    bellmanActionVal P r γ (v + Function.const S c) s a =
      bellmanActionVal P r γ v s a + γ * c := by
  simp only [bellmanActionVal, Pi.add_apply, Function.const_apply, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  ring

/-- For $\gamma \ge 0$, `bellmanActionVal` is monotone in the value vector. -/
lemma bellmanActionVal_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) {v w : S → ℝ} (hvw : v ≤ w) (s : S) (a : A) :
    bellmanActionVal P r γ v s a ≤ bellmanActionVal P r γ w s a := by
  rw [bellmanActionVal_def, bellmanActionVal_def]; gcongr with s'; exact hvw s'

/-- Deterministic policy Bellman operator evaluating `bellmanActionVal` along $d : S \to A$. -/
def policyBellmanOp (γ : ℝ) (d : S → A) (v : S → ℝ) : S → ℝ :=
  fun s ↦ bellmanActionVal P r γ v s (d s)

/-- Definitional unfolding of `ProbabilityTheory.policyBellmanOp`. -/
lemma policyBellmanOp_def (γ : ℝ) (d : S → A) (v : S → ℝ) :
    policyBellmanOp P r γ d v = fun s ↦ bellmanActionVal P r γ v s (d s) := (rfl)

/-- Evaluation formula for `ProbabilityTheory.policyBellmanOp` at a state `s`. -/
@[simp, grind =] lemma policyBellmanOp_apply (γ : ℝ) (d : S → A) (v : S → ℝ) (s : S) :
    policyBellmanOp P r γ d v s = bellmanActionVal P r γ v s (d s) := (rfl)
end DeterministicBellmanDefs

section FiniteActionBellmanDefs
variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Randomized stationary policy Bellman operator averaging `bellmanActionVal` against $\pi(s)$. -/
def randPolicyBellmanOp (γ : ℝ) (π : S → PMF A) (v : S → ℝ) : S → ℝ :=
  fun s ↦ ∑ a : A, (π s a).toReal * bellmanActionVal P r γ v s a

/-- Definitional unfolding of `ProbabilityTheory.randPolicyBellmanOp`. -/
lemma randPolicyBellmanOp_def (γ : ℝ) (π : S → PMF A) (v : S → ℝ) : randPolicyBellmanOp P r γ π v =
      fun s ↦ ∑ a : A, (π s a).toReal * bellmanActionVal P r γ v s a := (rfl)

/-- Evaluation formula for `ProbabilityTheory.randPolicyBellmanOp` at a state `s`. -/
@[simp, grind =] lemma randPolicyBellmanOp_apply (γ : ℝ) (π : S → PMF A) (v : S → ℝ) (s : S) :
    randPolicyBellmanOp P r γ π v s =
      ∑ a : A, (π s a).toReal * bellmanActionVal P r γ v s a := (rfl)

/-- Evaluating `randPolicyBellmanOp` at `s ↦ PMF.pure (d s)` recovers `policyBellmanOp`. -/
@[simp] lemma randPolicyBellmanOp_pure (γ : ℝ) (d : S → A) (v : S → ℝ) :
    randPolicyBellmanOp P r γ (fun s ↦ PMF.pure (d s)) v = policyBellmanOp P r γ d v := by
  classical
  ext s
  simp [randPolicyBellmanOp, policyBellmanOp, PMF.pure_apply, apply_ite ENNReal.toReal]

/-- Discounted Bellman state-action occupancy flow predicate: $\nu \ge 0$ and
$\sum_{a \in A} \nu(s', a) - \gamma \sum_{s, a} \nu(s, a)\,P(s' \mid s, a) = \mu(s')$ for all
$s' \in S$. -/
def IsBellmanOccupancyFlow (γ : ℝ) (μ : S → ℝ) (ν : S × A → ℝ) : Prop :=
  (∀ sa, 0 ≤ ν sa) ∧
    ∀ s', ∑ a : A, ν (s', a) - γ * ∑ s : S, ∑ a : A, ν (s, a) * (P s a s').toReal = μ s'

/-- Definitional unfolding of `ProbabilityTheory.IsBellmanOccupancyFlow`. -/
lemma isBellmanOccupancyFlow_def (γ : ℝ) (μ : S → ℝ) (ν : S × A → ℝ) :
    IsBellmanOccupancyFlow P γ μ ν =
      ((∀ sa, 0 ≤ ν sa) ∧
        ∀ s', ∑ a : A, ν (s', a) - γ * ∑ s : S, ∑ a : A, ν (s, a) * (P s a s').toReal = μ s') :=
  (rfl)
end FiniteActionBellmanDefs

section NonemptyActionBellmanDefs
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Optimal Bellman operator taking the maximum of `bellmanActionVal` over $a \in A$. -/
def optBellmanOp (γ : ℝ) (v : S → ℝ) : S → ℝ :=
  fun s ↦ Finset.univ.sup' Finset.univ_nonempty (fun a ↦ bellmanActionVal P r γ v s a)

/-- Definitional unfolding of `ProbabilityTheory.optBellmanOp`. -/
lemma optBellmanOp_def (γ : ℝ) (v : S → ℝ) : optBellmanOp P r γ v =
      fun s ↦ Finset.univ.sup' Finset.univ_nonempty (fun a ↦ bellmanActionVal P r γ v s a) := (rfl)

/-- Evaluation formula for `ProbabilityTheory.optBellmanOp` at a state `s`. -/
@[simp, grind =] lemma optBellmanOp_apply (γ : ℝ) (v : S → ℝ) (s : S) : optBellmanOp P r γ v s =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ bellmanActionVal P r γ v s a) := (rfl)

/-- Every state-action Bellman value is bounded above by `optBellmanOp`. -/
lemma bellmanActionVal_le_optBellmanOp (γ : ℝ) (v : S → ℝ) (s : S) (a : A) :
    bellmanActionVal P r γ v s a ≤ optBellmanOp P r γ v s :=
  Finset.le_sup' (fun b ↦ bellmanActionVal P r γ v s b) (Finset.mem_univ a)

/-- Pointwise upper-bound characterization of `optBellmanOp`. -/
lemma optBellmanOp_le_iff (γ : ℝ) (v w : S → ℝ) :
    optBellmanOp P r γ v ≤ w ↔ ∀ s a, bellmanActionVal P r γ v s a ≤ w s :=
  ⟨fun h s a ↦ (bellmanActionVal_le_optBellmanOp P r γ v s a).trans (h s),
    fun h s ↦ Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ h s a⟩

/-- Every deterministic policy Bellman operator is bounded above by `optBellmanOp`. -/
lemma policyBellmanOp_le_optBellmanOp (γ : ℝ) (d : S → A) (v : S → ℝ) :
    policyBellmanOp P r γ d v ≤ optBellmanOp P r γ v :=
  fun s ↦ bellmanActionVal_le_optBellmanOp P r γ v s (d s)

/-- Every randomized policy Bellman operator is bounded above by `optBellmanOp`. -/
lemma randPolicyBellmanOp_le_optBellmanOp (γ : ℝ) (π : S → PMF A) (v : S → ℝ) :
    randPolicyBellmanOp P r γ π v ≤ optBellmanOp P r γ v := fun s ↦
  calc
    ∑ a : A, (π s a).toReal * bellmanActionVal P r γ v s a
      ≤ ∑ a : A, (π s a).toReal * optBellmanOp P r γ v s :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
          (bellmanActionVal_le_optBellmanOp P r γ v s a) ENNReal.toReal_nonneg
    _ = optBellmanOp P r γ v s := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- A deterministic policy $d : S \to A$ is greedy with respect to $v : S \to \mathbb{R}$ if
$T^d v = T^* v$. -/
def IsGreedyPolicy (γ : ℝ) (v : S → ℝ) (d : S → A) : Prop :=
  policyBellmanOp P r γ d v = optBellmanOp P r γ v

/-- Definitional unfolding of `ProbabilityTheory.IsGreedyPolicy`. -/
lemma isGreedyPolicy_def (γ : ℝ) (v : S → ℝ) (d : S → A) :
    IsGreedyPolicy P r γ v d = (policyBellmanOp P r γ d v = optBellmanOp P r γ v) := (rfl)
end NonemptyActionBellmanDefs

section BellmanPredicatesAPI
variable {S A : Type*} [Fintype S] [Fintype A]

/-- Characterization of `ProbabilityTheory.IsGreedyPolicy` as `policyBellmanOp P r γ d v =
optBellmanOp P r γ v`. -/
@[simp, grind =]
lemma isGreedyPolicy_iff [Nonempty A] {P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ} {v : S → ℝ}
    {d : S → A} : IsGreedyPolicy P r γ v d ↔ policyBellmanOp P r γ d v = optBellmanOp P r γ v :=
  Iff.rfl

/-- Pointwise maximization characterization of `ProbabilityTheory.IsGreedyPolicy`. -/
lemma isGreedyPolicy_iff_forall [Nonempty A] {P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ}
    {v : S → ℝ} {d : S → A} :
    IsGreedyPolicy P r γ v d ↔
      ∀ s a, bellmanActionVal P r γ v s a ≤ bellmanActionVal P r γ v s (d s) := by
  rw [isGreedyPolicy_iff, funext_iff]
  refine ⟨fun h s a ↦ ?_, fun h s ↦ le_antisymm (policyBellmanOp_le_optBellmanOp P r γ d v s) ?_⟩
  · rw [← policyBellmanOp_apply P r γ d v s, h s]
    exact bellmanActionVal_le_optBellmanOp P r γ v s a
  · exact Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ h s a

/-- Characterization of `ProbabilityTheory.IsBellmanOccupancyFlow` via nonnegativity and the
state conservation balance equations. -/
@[simp, grind =]
lemma isBellmanOccupancyFlow_iff {P : S → A → PMF S} {γ : ℝ} {μ : S → ℝ} {ν : S × A → ℝ} :
    IsBellmanOccupancyFlow P γ μ ν ↔
      (∀ sa, 0 ≤ ν sa) ∧
        ∀ s', ∑ a : A, ν (s', a) - γ * ∑ s : S, ∑ a : A, ν (s, a) * (P s a s').toReal = μ s' :=
  Iff.rfl

/-- Every coordinate of a Bellman occupancy flow is nonnegative. -/
lemma IsBellmanOccupancyFlow.nonneg {P : S → A → PMF S} {γ : ℝ} {μ : S → ℝ} {ν : S × A → ℝ}
    (hν : IsBellmanOccupancyFlow P γ μ ν) (sa : S × A) : 0 ≤ ν sa := hν.1 sa

/-- State conservation balance equation of a Bellman occupancy flow. -/
lemma IsBellmanOccupancyFlow.flow_eq {P : S → A → PMF S} {γ : ℝ} {μ : S → ℝ} {ν : S × A → ℝ}
    (hν : IsBellmanOccupancyFlow P γ μ ν) (s' : S) :
    ∑ a : A, ν (s', a) - γ * ∑ s : S, ∑ a : A, ν (s, a) * (P s a s').toReal = μ s' := hν.2 s'

/-- Total mass identity $(1 - \gamma) \sum_{s, a} \nu(s, a) = \sum_s \mu(s)$ for any Bellman
occupancy flow. -/
lemma IsBellmanOccupancyFlow.one_sub_mul_sum_eq {P : S → A → PMF S} {γ : ℝ} {μ : S → ℝ}
    {ν : S × A → ℝ} (hν : IsBellmanOccupancyFlow P γ μ ν) :
    (1 - γ) * ∑ s : S, ∑ a : A, ν (s, a) = ∑ s : S, μ s := by
  have hsum : ∑ s' : S, (∑ a : A, ν (s', a) -
      γ * ∑ s : S, ∑ a : A, ν (s, a) * (P s a s').toReal) = ∑ s' : S, μ s' :=
    Finset.sum_congr rfl fun s' _ ↦ hν.flow_eq s'
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have htrans : ∑ s' : S, ∑ s : S, ∑ a : A, ν (s, a) * (P s a s').toReal =
      ∑ s : S, ∑ a : A, ν (s, a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  rw [htrans] at hsum; linarith
end BellmanPredicatesAPI

section FinTwoWitnesses

/-- Nontrivial positive witness on `Fin 2`: there exist a two-state, two-action transition kernel,
reward, value vector, and deterministic policy that is greedy at discount $1 / 2$. -/
theorem exists_isGreedyPolicy_fin_two :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (r : Fin 2 → Fin 2 → ℝ) (v : Fin 2 → ℝ)
      (d : Fin 2 → Fin 2), IsGreedyPolicy P r (1 / 2) v d := by
  refine ⟨fun _ a ↦ PMF.pure a, fun _ a ↦ if a = 1 then 1 else 0,
    fun s ↦ if s = 1 then 2 else 0, fun _ ↦ 1, isGreedyPolicy_iff_forall.mpr fun s a ↦ ?_⟩
  fin_cases a <;> simp [bellmanActionVal, PMF.pure_apply]

/-- Nontrivial negative witness on `Fin 2`: there exist a two-state, two-action transition kernel,
reward, value vector, and deterministic policy that is not greedy at discount $1 / 2$. -/
theorem exists_not_isGreedyPolicy_fin_two :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (r : Fin 2 → Fin 2 → ℝ) (v : Fin 2 → ℝ)
      (d : Fin 2 → Fin 2), ¬ IsGreedyPolicy P r (1 / 2) v d := by
  refine ⟨fun _ a ↦ PMF.pure a, fun _ a ↦ if a = 1 then 1 else 0,
    fun s ↦ if s = 1 then 2 else 0, fun _ ↦ 0, ?_⟩
  rw [isGreedyPolicy_iff_forall]; push Not
  exact ⟨0, 1, by simp [bellmanActionVal, PMF.pure_apply]⟩

/-- Nontrivial positive witness on `Fin 2` satisfying `IsBellmanOccupancyFlow` at $\gamma = 1/2$. -/
theorem exists_isBellmanOccupancyFlow_fin_two :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (μ : Fin 2 → ℝ) (ν : Fin 2 × Fin 2 → ℝ),
      IsBellmanOccupancyFlow P (1 / 2) μ ν := by
  refine ⟨fun _ a ↦ PMF.pure a, fun _ ↦ 1 / 2, fun _ ↦ 1 / 2, ⟨fun _ ↦ by norm_num, fun s' ↦ ?_⟩⟩
  fin_cases s' <;> simp [PMF.pure_apply] <;> norm_num

/-- Nontrivial negative witness on `Fin 2` violating `IsBellmanOccupancyFlow` at $\gamma = 1/2$. -/
theorem exists_not_isBellmanOccupancyFlow_fin_two :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (μ : Fin 2 → ℝ) (ν : Fin 2 × Fin 2 → ℝ),
      ¬ IsBellmanOccupancyFlow P (1 / 2) μ ν := by
  refine ⟨fun _ a ↦ PMF.pure a, fun _ ↦ 1 / 2, 0, ?_⟩
  rw [isBellmanOccupancyFlow_iff]; push Not
  exact fun _ ↦ ⟨0, by simp⟩
end FinTwoWitnesses

/-! ### Monotonicity, Supremum-Norm Contraction, and Verification Principles -/

section MonotoneShiftHelpers
variable {S : Type*} [Fintype S]

private lemma norm_op_sub_le_of_mono_add_const {T : (S → ℝ) → (S → ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hmono : Monotone T)
    (hshift : ∀ (v : S → ℝ) (c : ℝ), T (v + Function.const S c) = T v + Function.const S (γ * c))
    (v w : S → ℝ) : ‖T v - T w‖ ≤ γ * ‖v - w‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (v - w)))).mpr fun s ↦ ?_
  have hvw : v ≤ w + Function.const S ‖v - w‖ := fun s' ↦ by
    have hn : ‖(v - w) s'‖ ≤ ‖v - w‖ := norm_le_pi_norm (v - w) s'
    rw [Pi.sub_apply, Real.norm_eq_abs] at hn
    rw [Pi.add_apply, Function.const_apply]; linarith [le_abs_self (v s' - w s')]
  have hwv : w ≤ v + Function.const S ‖v - w‖ := fun s' ↦ by
    have hn : ‖(v - w) s'‖ ≤ ‖v - w‖ := norm_le_pi_norm (v - w) s'
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at hn
    rw [Pi.add_apply, Function.const_apply]; linarith [le_abs_self (w s' - v s')]
  have hup := hmono hvw s
  have hlo := hmono hwv s
  rw [hshift, Pi.add_apply, Function.const_apply] at hup hlo
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma contractingWith_of_norm_sub_le {T : (S → ℝ) → (S → ℝ)} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hnorm : ∀ v w : S → ℝ, ‖T v - T w‖ ≤ γ * ‖v - w‖) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) T := by
  refine ⟨NNReal.coe_lt_coe.mp hγ₁, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  change dist (T v) (T w) ≤ γ * dist v w
  simpa only [dist_eq_norm] using hnorm v w

private lemma norm_iterate_sub_fixedPoint_le {T : (S → ℝ) → (S → ℝ)} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hf : ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) T) (v₀ : S → ℝ) (n : ℕ) :
    ‖T^[n] v₀ - hf.fixedPoint T‖ ≤ γ ^ n / (1 - γ) * ‖T v₀ - v₀‖ := by
  have h : dist (T^[n] v₀) (hf.fixedPoint T) ≤ dist v₀ (T v₀) * γ ^ n / (1 - γ) :=
    hf.apriori_dist_iterate_fixedPoint_le v₀ n
  rw [dist_eq_norm, dist_comm v₀ (T v₀), dist_eq_norm] at h
  exact h.trans_eq (by ring)

private lemma fixedPoint_le_of_op_le {T : (S → ℝ) → (S → ℝ)} {K : ℝ≥0}
    (hmono : Monotone T) (hf : ContractingWith K T) {v : S → ℝ} (hv : T v ≤ v) :
    hf.fixedPoint T ≤ v := by
  have hiter : ∀ n : ℕ, T^[n] v ≤ v := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact Function.iterate_succ_apply' T n v ▸ (hmono ih).trans hv
  exact fun s ↦ le_of_tendsto'
    ((continuous_apply s).tendsto _ |>.comp (hf.tendsto_iterate_fixedPoint v)) fun n ↦ hiter n s

private lemma le_fixedPoint_of_le_op {T : (S → ℝ) → (S → ℝ)} {K : ℝ≥0}
    (hmono : Monotone T) (hf : ContractingWith K T) {v : S → ℝ} (hv : v ≤ T v) :
    v ≤ hf.fixedPoint T := by
  have hiter : ∀ n : ℕ, v ≤ T^[n] v := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact Function.iterate_succ_apply' T n v ▸ hv.trans (hmono ih)
  exact fun s ↦ ge_of_tendsto'
    ((continuous_apply s).tendsto _ |>.comp (hf.tendsto_iterate_fixedPoint v)) fun n ↦ hiter n s
end MonotoneShiftHelpers

section PolicyBellmanContraction
variable {S A : Type*} [Fintype S] (P : S → A → PMF S) (r : S → A → ℝ)

/-- For $\gamma \ge 0$, the deterministic policy Bellman operator $T^d$ is monotone. -/
theorem policyBellmanOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) (d : S → A) :
    Monotone (policyBellmanOp P r γ d) := fun _ _ hvw s ↦ bellmanActionVal_mono P r hγ₀ hvw s (d s)

/-- Constant-shift equivariance $T^d(v + c\,\mathbf{1}_S) = T^d v + \gamma c\,\mathbf{1}_S$. -/
theorem policyBellmanOp_add_const (γ : ℝ) (d : S → A) (v : S → ℝ) (c : ℝ) :
    policyBellmanOp P r γ d (v + Function.const S c) =
      policyBellmanOp P r γ d v + Function.const S (γ * c) :=
  funext fun s ↦ bellmanActionVal_add_const P r γ v c s (d s)

/-- Supremum-norm Lipschitz bound $\|T^d v - T^d w\|_\infty \le \gamma \|v - w\|_\infty$. -/
theorem norm_policyBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (d : S → A) (v w : S → ℝ) :
    ‖policyBellmanOp P r γ d v - policyBellmanOp P r γ d w‖ ≤ γ * ‖v - w‖ :=
  norm_op_sub_le_of_mono_add_const hγ₀ (policyBellmanOp_mono P r hγ₀ d)
    (policyBellmanOp_add_const P r γ d) v w

/-- For $\gamma \in [0, 1)$, `policyBellmanOp P r γ d` is a $\gamma$-contraction on `S → ℝ`. -/
theorem contractingWith_policyBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (d : S → A) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (policyBellmanOp P r γ d) :=
  contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_policyBellmanOp_sub_le P r hγ₀ d)

/-- Unique fixed-point value vector $v^d \in \mathbb{R}^S$ of deterministic policy $d$. -/
def policyValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (d : S → A) : S → ℝ :=
  (contractingWith_policyBellmanOp P r hγ₀ hγ₁ d).fixedPoint (policyBellmanOp P r γ d)

/-- Definitional unfolding of `ProbabilityTheory.policyValue`. -/
lemma policyValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (d : S → A) : policyValue P r hγ₀ hγ₁ d =
      (contractingWith_policyBellmanOp P r hγ₀ hγ₁ d).fixedPoint (policyBellmanOp P r γ d) := (rfl)

/-- Fixed-point equation $T^d v^d = v^d$ for `policyValue`. -/
@[simp, grind =]
theorem policyBellmanOp_policyValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (d : S → A) :
    policyBellmanOp P r γ d (policyValue P r hγ₀ hγ₁ d) = policyValue P r hγ₀ hγ₁ d :=
  (contractingWith_policyBellmanOp P r hγ₀ hγ₁ d).fixedPoint_isFixedPt

/-- Uniqueness of `policyValue`: any fixed point of `policyBellmanOp` equals `policyValue`. -/
theorem policyValue_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (d : S → A) {v : S → ℝ}
    (hv : policyBellmanOp P r γ d v = v) : v = policyValue P r hγ₀ hγ₁ d :=
  (contractingWith_policyBellmanOp P r hγ₀ hγ₁ d).fixedPoint_unique hv

/-- Superharmonic verification principle for $T^d$: if $T^d v \le v$, then $v^d \le v$. -/
theorem policyValue_le_of_policyBellmanOp_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (d : S → A)
    {v : S → ℝ} (hv : policyBellmanOp P r γ d v ≤ v) : policyValue P r hγ₀ hγ₁ d ≤ v :=
  fixedPoint_le_of_op_le (policyBellmanOp_mono P r hγ₀ d)
    (contractingWith_policyBellmanOp P r hγ₀ hγ₁ d) hv

/-- Subharmonic verification principle for $T^d$: if $v \le T^d v$, then $v \le v^d$. -/
theorem le_policyValue_of_le_policyBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (d : S → A)
    {v : S → ℝ} (hv : v ≤ policyBellmanOp P r γ d v) : v ≤ policyValue P r hγ₀ hγ₁ d :=
  le_fixedPoint_of_le_op (policyBellmanOp_mono P r hγ₀ d)
    (contractingWith_policyBellmanOp P r hγ₀ hγ₁ d) hv
end PolicyBellmanContraction

section RandPolicyBellmanContraction
variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- For $\gamma \ge 0$, the randomized policy Bellman operator $T^\pi$ is monotone. -/
theorem randPolicyBellmanOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : S → PMF A) :
    Monotone (randPolicyBellmanOp P r γ π) :=
  fun _ _ hvw s ↦ Finset.sum_le_sum fun a _ ↦
    mul_le_mul_of_nonneg_left (bellmanActionVal_mono P r hγ₀ hvw s a) ENNReal.toReal_nonneg

/-- Constant-shift equivariance $T^\pi(v + c\,\mathbf{1}_S) = T^\pi v + \gamma c\,\mathbf{1}_S$. -/
theorem randPolicyBellmanOp_add_const (γ : ℝ) (π : S → PMF A) (v : S → ℝ) (c : ℝ) :
    randPolicyBellmanOp P r γ π (v + Function.const S c) =
      randPolicyBellmanOp P r γ π v + Function.const S (γ * c) := by
  ext s
  simp only [randPolicyBellmanOp_apply, bellmanActionVal_add_const, mul_add,
    Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul, Pi.add_apply,
    Function.const_apply]

/-- Supremum-norm Lipschitz bound $\|T^\pi v - T^\pi w\|_\infty \le \gamma \|v - w\|_\infty$. -/
theorem norm_randPolicyBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : S → PMF A) (v w : S → ℝ) :
    ‖randPolicyBellmanOp P r γ π v - randPolicyBellmanOp P r γ π w‖ ≤ γ * ‖v - w‖ :=
  norm_op_sub_le_of_mono_add_const hγ₀ (randPolicyBellmanOp_mono P r hγ₀ π)
    (randPolicyBellmanOp_add_const P r γ π) v w

/-- For $\gamma \in [0, 1)$, `randPolicyBellmanOp P r γ π` is a $\gamma$-contraction on `S → ℝ`. -/
theorem contractingWith_randPolicyBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) : ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (randPolicyBellmanOp P r γ π) :=
  contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_randPolicyBellmanOp_sub_le P r hγ₀ π)

/-- Unique fixed-point value vector $v^\pi \in \mathbb{R}^S$ of a randomized policy $\pi$. -/
def randPolicyValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) : S → ℝ :=
  (contractingWith_randPolicyBellmanOp P r hγ₀ hγ₁ π).fixedPoint (randPolicyBellmanOp P r γ π)

/-- Definitional unfolding of `ProbabilityTheory.randPolicyValue`. -/
lemma randPolicyValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    randPolicyValue P r hγ₀ hγ₁ π =
      (contractingWith_randPolicyBellmanOp P r hγ₀ hγ₁ π).fixedPoint
        (randPolicyBellmanOp P r γ π) := (rfl)

/-- Fixed-point equation $T^\pi v^\pi = v^\pi$ for `randPolicyValue`. -/
@[simp, grind =]
theorem randPolicyBellmanOp_randPolicyValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    randPolicyBellmanOp P r γ π (randPolicyValue P r hγ₀ hγ₁ π) =
      randPolicyValue P r hγ₀ hγ₁ π :=
  (contractingWith_randPolicyBellmanOp P r hγ₀ hγ₁ π).fixedPoint_isFixedPt

/-- Uniqueness of `randPolicyValue` among fixed points of `randPolicyBellmanOp`. -/
theorem randPolicyValue_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    {v : S → ℝ} (hv : randPolicyBellmanOp P r γ π v = v) :
    v = randPolicyValue P r hγ₀ hγ₁ π :=
  (contractingWith_randPolicyBellmanOp P r hγ₀ hγ₁ π).fixedPoint_unique hv

/-- The randomized policy value of `s ↦ PMF.pure (d s)` equals `policyValue P r hγ₀ hγ₁ d`. -/
@[simp] theorem randPolicyValue_pure {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (d : S → A) :
    randPolicyValue P r hγ₀ hγ₁ (fun s ↦ PMF.pure (d s)) = policyValue P r hγ₀ hγ₁ d := by
  symm; apply randPolicyValue_unique; rw [randPolicyBellmanOp_pure, policyBellmanOp_policyValue]

/-- Superharmonic verification principle for $T^\pi$: if $T^\pi v \le v$, then $v^\pi \le v$. -/
theorem randPolicyValue_le_of_randPolicyBellmanOp_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) {v : S → ℝ} (hv : randPolicyBellmanOp P r γ π v ≤ v) :
    randPolicyValue P r hγ₀ hγ₁ π ≤ v :=
  fixedPoint_le_of_op_le (randPolicyBellmanOp_mono P r hγ₀ π)
    (contractingWith_randPolicyBellmanOp P r hγ₀ hγ₁ π) hv

/-- Subharmonic verification principle for $T^\pi$: if $v \le T^\pi v$, then $v \le v^\pi$. -/
theorem le_randPolicyValue_of_le_randPolicyBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) {v : S → ℝ} (hv : v ≤ randPolicyBellmanOp P r γ π v) :
    v ≤ randPolicyValue P r hγ₀ hγ₁ π :=
  le_fixedPoint_of_le_op (randPolicyBellmanOp_mono P r hγ₀ π)
    (contractingWith_randPolicyBellmanOp P r hγ₀ hγ₁ π) hv
end RandPolicyBellmanContraction

section OptBellmanContraction
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- For $\gamma \ge 0$, the optimal Bellman operator $T^*$ is monotone. -/
theorem optBellmanOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) : Monotone (optBellmanOp P r γ) :=
  fun _ _ hvw s ↦ Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦
    (bellmanActionVal_mono P r hγ₀ hvw s a).trans (bellmanActionVal_le_optBellmanOp P r γ _ s a)

/-- Constant-shift equivariance $T^*(v + c\,\mathbf{1}_S) = T^* v + \gamma c\,\mathbf{1}_S$. -/
theorem optBellmanOp_add_const (γ : ℝ) (v : S → ℝ) (c : ℝ) :
    optBellmanOp P r γ (v + Function.const S c) =
      optBellmanOp P r γ v + Function.const S (γ * c) := by
  ext s
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
    rw [bellmanActionVal_add_const, Pi.add_apply, Function.const_apply]
    linarith [bellmanActionVal_le_optBellmanOp P r γ v s a]
  · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a ↦ bellmanActionVal P r γ v s a)
    rw [Pi.add_apply, Function.const_apply, optBellmanOp_apply, ha, ← bellmanActionVal_add_const]
    exact bellmanActionVal_le_optBellmanOp P r γ (v + Function.const S c) s a

/-- Supremum-norm Lipschitz bound $\|T^* v - T^* w\|_\infty \le \gamma \|v - w\|_\infty$. -/
theorem norm_optBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (v w : S → ℝ) :
    ‖optBellmanOp P r γ v - optBellmanOp P r γ w‖ ≤ γ * ‖v - w‖ :=
  norm_op_sub_le_of_mono_add_const hγ₀ (optBellmanOp_mono P r hγ₀)
    (optBellmanOp_add_const P r γ) v w

/-- For $\gamma \in [0, 1)$, `optBellmanOp P r γ` is a $\gamma$-contraction on `S → ℝ`. -/
theorem contractingWith_optBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (optBellmanOp P r γ) :=
  contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_optBellmanOp_sub_le P r hγ₀)

/-- Unique optimal Bellman value vector $v^* \in \mathbb{R}^S$ for $\gamma \in [0, 1)$. -/
def optValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : S → ℝ :=
  (contractingWith_optBellmanOp P r hγ₀ hγ₁).fixedPoint (optBellmanOp P r γ)

/-- Definitional unfolding of `ProbabilityTheory.optValue`. -/
lemma optValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : optValue P r hγ₀ hγ₁ =
      (contractingWith_optBellmanOp P r hγ₀ hγ₁).fixedPoint (optBellmanOp P r γ) := (rfl)

/-- Bellman optimality equation $T^* v^* = v^*$ for `optValue`. -/
@[simp, grind =] theorem optBellmanOp_optValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    optBellmanOp P r γ (optValue P r hγ₀ hγ₁) = optValue P r hγ₀ hγ₁ :=
  (contractingWith_optBellmanOp P r hγ₀ hγ₁).fixedPoint_isFixedPt

/-- Uniqueness of `optValue`: any fixed point of `optBellmanOp` equals `optValue`. -/
theorem optValue_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {v : S → ℝ}
    (hv : optBellmanOp P r γ v = v) : v = optValue P r hγ₀ hγ₁ :=
  (contractingWith_optBellmanOp P r hγ₀ hγ₁).fixedPoint_unique hv

/-- Geometric value-iteration error bound
$\|(T^*)^{(n)} v_0 - v^*\|_\infty \le \frac{\gamma^n}{1 - \gamma} \|T^* v_0 - v_0\|_\infty$. -/
theorem norm_iterate_optBellmanOp_sub_optValue_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (v₀ : S → ℝ) (n : ℕ) :
    ‖(optBellmanOp P r γ)^[n] v₀ - optValue P r hγ₀ hγ₁‖ ≤
      γ ^ n / (1 - γ) * ‖optBellmanOp P r γ v₀ - v₀‖ :=
  norm_iterate_sub_fixedPoint_le hγ₀ (contractingWith_optBellmanOp P r hγ₀ hγ₁) v₀ n

/-- Superharmonic verification principle for $T^*$: if $T^* v \le v$, then $v^* \le v$. -/
theorem optValue_le_of_optBellmanOp_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {v : S → ℝ}
    (hv : optBellmanOp P r γ v ≤ v) : optValue P r hγ₀ hγ₁ ≤ v :=
  fixedPoint_le_of_op_le (optBellmanOp_mono P r hγ₀)
    (contractingWith_optBellmanOp P r hγ₀ hγ₁) hv

/-- Subharmonic verification principle for $T^*$: if $v \le T^* v$, then $v \le v^*$. -/
theorem le_optValue_of_le_optBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {v : S → ℝ}
    (hv : v ≤ optBellmanOp P r γ v) : v ≤ optValue P r hγ₀ hγ₁ :=
  le_fixedPoint_of_le_op (optBellmanOp_mono P r hγ₀)
    (contractingWith_optBellmanOp P r hγ₀ hγ₁) hv
end OptBellmanContraction

/-! ### Howard's Policy Improvement and Deterministic Stationary Optimality -/

section HowardImprovement
variable {S A : Type*} [Fintype S] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Howard's policy improvement theorem: if $v^d \le T^{d'} v^d$, then $v^d \le v^{d'}$. -/
theorem policyValue_le_of_le_policyBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {d d' : S → A}
    (himp : policyValue P r hγ₀ hγ₁ d ≤ policyBellmanOp P r γ d' (policyValue P r hγ₀ hγ₁ d)) :
    policyValue P r hγ₀ hγ₁ d ≤ policyValue P r hγ₀ hγ₁ d' :=
  le_policyValue_of_le_policyBellmanOp P r hγ₀ hγ₁ d' himp

/-- Strict pointwise policy improvement: if $v^d \le T^{d'} v^d$ everywhere and
$v^d(s_0) < (T^{d'} v^d)(s_0)$ at state $s_0$, then $v^d(s_0) < v^{d'}(s_0)$. -/
theorem policyValue_lt_of_le_of_lt_policyBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {d d' : S → A}
    (himp : policyValue P r hγ₀ hγ₁ d ≤ policyBellmanOp P r γ d' (policyValue P r hγ₀ hγ₁ d))
    {s₀ : S}
    (hs₀ : policyValue P r hγ₀ hγ₁ d s₀ <
      policyBellmanOp P r γ d' (policyValue P r hγ₀ hγ₁ d) s₀) :
    policyValue P r hγ₀ hγ₁ d s₀ < policyValue P r hγ₀ hγ₁ d' s₀ :=
  hs₀.trans_le ((policyBellmanOp_mono P r hγ₀ d'
    (policyValue_le_of_le_policyBellmanOp P r hγ₀ hγ₁ himp) s₀).trans_eq
      (congr_fun (policyBellmanOp_policyValue P r hγ₀ hγ₁ d') s₀))
end HowardImprovement

section GreedyOptimality
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Canonical deterministic greedy policy maximizing `bellmanActionVal P r γ v s` at each $s$. -/
def greedyPolicy (γ : ℝ) (v : S → ℝ) : S → A :=
  fun s ↦ (Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a ↦ bellmanActionVal P r γ v s a)).choose

/-- Definitional unfolding of `ProbabilityTheory.greedyPolicy`. -/
lemma greedyPolicy_def (γ : ℝ) (v : S → ℝ) :
    greedyPolicy P r γ v = fun s ↦ (Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a ↦ bellmanActionVal P r γ v s a)).choose := (rfl)

/-- Evaluating `bellmanActionVal` at `greedyPolicy P r γ v s` attains the action supremum at `s`. -/
@[simp, grind =] lemma bellmanActionVal_greedyPolicy (γ : ℝ) (v : S → ℝ) (s : S) :
    bellmanActionVal P r γ v s (greedyPolicy P r γ v s) =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ bellmanActionVal P r γ v s a) :=
  (Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a ↦ bellmanActionVal P r γ v s a)).choose_spec.2.symm

/-- `greedyPolicy P r γ v` is greedy with respect to $v$. -/
theorem isGreedyPolicy_greedyPolicy (γ : ℝ) (v : S → ℝ) :
    IsGreedyPolicy P r γ v (greedyPolicy P r γ v) := by
  rw [isGreedyPolicy_iff]
  ext s
  simp

/-- Existence of a deterministic greedy policy on any finite nonempty action space. -/
theorem exists_isGreedyPolicy (γ : ℝ) (v : S → ℝ) : ∃ d : S → A, IsGreedyPolicy P r γ v d :=
  ⟨greedyPolicy P r γ v, isGreedyPolicy_greedyPolicy P r γ v⟩

/-- Any policy greedy with respect to $v^*$ attains $v^*$ ($v^{d^*} = v^*$). -/
theorem policyValue_eq_optValue_of_isGreedyPolicy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {d : S → A}
    (hd : IsGreedyPolicy P r γ (optValue P r hγ₀ hγ₁) d) :
    policyValue P r hγ₀ hγ₁ d = optValue P r hγ₀ hγ₁ := by
  symm; apply policyValue_unique; rw [isGreedyPolicy_iff] at hd; rw [hd, optBellmanOp_optValue]

/-- Existence of an optimal deterministic stationary policy attaining $v^*$. -/
theorem exists_policyValue_eq_optValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ d : S → A, policyValue P r hγ₀ hγ₁ d = optValue P r hγ₀ hγ₁ :=
  ⟨greedyPolicy P r γ (optValue P r hγ₀ hγ₁),
    policyValue_eq_optValue_of_isGreedyPolicy P r hγ₀ hγ₁
      (isGreedyPolicy_greedyPolicy P r γ (optValue P r hγ₀ hγ₁))⟩

/-- Sufficiency of deterministic policies over randomized stationary policies: $v^\pi \le v^*$. -/
theorem randPolicyValue_le_optValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    randPolicyValue P r hγ₀ hγ₁ π ≤ optValue P r hγ₀ hγ₁ :=
  randPolicyValue_le_of_randPolicyBellmanOp_le P r hγ₀ hγ₁ π
    ((randPolicyBellmanOp_le_optBellmanOp P r γ π _).trans_eq (optBellmanOp_optValue P r hγ₀ hγ₁))

/-- Every deterministic stationary policy $d : S \to A$ satisfies $v^d \le v^*$. -/
theorem policyValue_le_optValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (d : S → A) :
    policyValue P r hγ₀ hγ₁ d ≤ optValue P r hγ₀ hγ₁ := by
  rw [← randPolicyValue_pure P r hγ₀ hγ₁ d]
  exact randPolicyValue_le_optValue P r hγ₀ hγ₁ (fun s ↦ PMF.pure (d s))
end GreedyOptimality

end ProbabilityTheory

end
end
