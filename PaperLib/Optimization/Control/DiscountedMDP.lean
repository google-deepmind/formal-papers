module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Discounted Markov Decision Processes and Bellman Optimality

General discrete-time discounted Markov decision processes over finite state and action spaces,
covering stationary deterministic policies, recursive $t$-step state distributions, expected
cumulative discounted reward value functions, Banach contraction and monotonicity of the Bellman
evaluation and optimality operators, and Puterman's Bellman optimality theorem.

## Main declarations

- `Optimization.DiscountedMDP`: Finite discounted Markov decision process $(S, A, P, r, \lambda)$
  with state-dependent nonempty finite action sets and discount factor $\lambda \in [0, 1)$.
- `Optimization.DiscountedMDP.IsPolicy`, `Optimization.DiscountedMDP.isPolicy_def`,
  `Optimization.DiscountedMDP.isPolicy_iff`, `Optimization.DiscountedMDP.Policy`: Stationary
  deterministic policies $d : S \to A$ satisfying $d(s) \in A(s)$.
- `Optimization.DiscountedMDP.stepDist`, `Optimization.DiscountedMDP.stepDist_zero`,
  `Optimization.DiscountedMDP.stepDist_succ`, `Optimization.DiscountedMDP.stepDist_nonneg`,
  `Optimization.DiscountedMDP.sum_stepDist`: Recursive $t$-step transition probabilities.
- `Optimization.DiscountedMDP.valueFunction`, `Optimization.DiscountedMDP.valueFunction_def`,
  `Optimization.DiscountedMDP.bellmanEvalOp`, `Optimization.DiscountedMDP.bellmanEvalOp_def`,
  `Optimization.DiscountedMDP.bellmanEvalOp_apply`,
  `Optimization.DiscountedMDP.contractingWith_bellmanEvalOp`,
  `Optimization.DiscountedMDP.bellmanEvalOp_monotone`,
  `Optimization.DiscountedMDP.bellmanEvalOp_valueFunction`,
  `Optimization.DiscountedMDP.eq_valueFunction_of_bellmanEvalOp`: Expected cumulative discounted
  reward and its characterization as the unique fixed point of the Bellman evaluation operator.
- `Optimization.DiscountedMDP.qValue`, `Optimization.DiscountedMDP.qValue_def`,
  `Optimization.DiscountedMDP.qValue_apply`, `Optimization.DiscountedMDP.bellmanOptOp`,
  `Optimization.DiscountedMDP.bellmanOptOp_def`, `Optimization.DiscountedMDP.bellmanOptOp_apply`,
  `Optimization.DiscountedMDP.contractingWith_bellmanOptOp`,
  `Optimization.DiscountedMDP.bellmanOptOp_monotone`,
  `Optimization.DiscountedMDP.optimalActions`, `Optimization.DiscountedMDP.optimalActions_def`,
  `Optimization.DiscountedMDP.mem_optimalActions_iff`,
  `Optimization.DiscountedMDP.optimalActions_nonempty`,
  `Optimization.DiscountedMDP.bellmanEvalOp_eq_bellmanOptOp_iff`: Bellman optimality operator and
  maximizing action correspondence.
- `Optimization.DiscountedMDP.IsOptimal`, `Optimization.DiscountedMDP.isOptimal_def`,
  `Optimization.DiscountedMDP.isOptimal_iff`,
  `Optimization.DiscountedMDP.isOptimal_iff_bellmanOptOp`,
  `Optimization.DiscountedMDP.isOptimal_iff_forall_mem_optimalActions`,
  `Optimization.DiscountedMDP.isOptimal_iff_of_bellmanOptOp_eq`: Puterman's Bellman optimality
  theorem and optimal policy support characterization.
- `Optimization.DiscountedMDP.twoState_bellman_optimal_example`,
  `Optimization.DiscountedMDP.undiscounted_bellman_nonunique_example`: Non-vacuity and undiscounted
  sharpness witnesses.

## References

* Simone Baldassarri, Maike C. de Jongh, *Optimal strategies for controlled growth in metastable
  Kawasaki dynamics*, arXiv:2603.18903 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Optimization

universe u v

/-- A finite discounted Markov decision process `(S, A, P, r, λ)` with state-dependent nonempty
finite action sets `avail s`, transition probability kernel `trans s a s'`, immediate reward
`reward s a`, and discount factor `discount ∈ [0, 1)`. -/
@[ext]
structure DiscountedMDP (S : Type u) (A : Type v) [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] where
  /-- Available actions at each state. -/
  avail : S → Finset A
  /-- Every state admits at least one available action. -/
  avail_nonempty : ∀ s, (avail s).Nonempty
  /-- One-step transition probability `P(s' | s, a)`. -/
  trans : S → A → S → ℝ
  /-- Transition probabilities are nonnegative. -/
  trans_nonneg : ∀ s a s', 0 ≤ trans s a s'
  /-- Transition probabilities out of any available action sum to `1`. -/
  trans_sum_one : ∀ s a, a ∈ avail s → ∑ s', trans s a s' = 1
  /-- Immediate reward `r(s, a)`. -/
  reward : S → A → ℝ
  /-- Discount factor `λ ∈ [0, 1)`. -/
  discount : ℝ
  /-- The discount factor is nonnegative. -/
  discount_nonneg : 0 ≤ discount
  /-- The discount factor is strictly less than `1`. -/
  discount_lt_one : discount < 1

namespace DiscountedMDP

section Core

variable {S : Type u} {A : Type v} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

/-- A stationary deterministic decision rule `d : S → A` is an admissible policy when `d s` lies
in the available action set `M.avail s` for every state `s`. -/
def IsPolicy (M : DiscountedMDP S A) (d : S → A) : Prop :=
  ∀ s, d s ∈ M.avail s

theorem isPolicy_def (M : DiscountedMDP S A) :
    M.IsPolicy = fun d ↦ ∀ s, d s ∈ M.avail s := by
  ext d
  unfold IsPolicy
  rfl

@[simp]
theorem isPolicy_iff (M : DiscountedMDP S A) (d : S → A) :
    M.IsPolicy d ↔ ∀ s, d s ∈ M.avail s := by
  unfold IsPolicy
  rfl

/-- The subtype of stationary deterministic policies of `M`. -/
abbrev Policy (M : DiscountedMDP S A) : Type (max u v) :=
  { d : S → A // M.IsPolicy d }

/-- The `t`-step state transition probability `ℙ^d_s(X_t = s')` under stationary policy `d`,
starting from initial state `s`. -/
noncomputable def stepDist (M : DiscountedMDP S A) (d : S → A) (s : S) : ℕ → S → ℝ
  | 0 => fun s' ↦ if s' = s then 1 else 0
  | t + 1 => fun s' ↦ ∑ u, stepDist M d s t u * M.trans u (d u) s'

@[simp]
theorem stepDist_zero (M : DiscountedMDP S A) (d : S → A) (s s' : S) :
    M.stepDist d s 0 s' = if s' = s then 1 else 0 := by
  unfold stepDist
  rfl

@[simp]
theorem stepDist_succ (M : DiscountedMDP S A) (d : S → A) (s : S) (t : ℕ) (s' : S) :
    M.stepDist d s (t + 1) s' = ∑ u, M.stepDist d s t u * M.trans u (d u) s' := by
  rw [stepDist]

/-- Every `t`-step transition probability is nonnegative. -/
theorem stepDist_nonneg (M : DiscountedMDP S A) (d : S → A) (s : S) (t : ℕ) (s' : S) :
    0 ≤ M.stepDist d s t s' := by
  induction t generalizing s' with
  | zero =>
    simp only [stepDist_zero]
    split_ifs <;> norm_num
  | succ t ih =>
    simp only [stepDist_succ]
    exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (ih u) (M.trans_nonneg u (d u) s')

/-- Under any admissible stationary policy, the `t`-step state distribution sums to `1`. -/
theorem sum_stepDist (M : DiscountedMDP S A) {d : S → A} (hd : M.IsPolicy d) (s : S) (t : ℕ) :
    ∑ s', M.stepDist d s t s' = 1 := by
  induction t with
  | zero =>
    simp [stepDist_zero]
  | succ t ih =>
    simp only [stepDist_succ]
    rw [Finset.sum_comm]
    have hterm : ∀ u ∈ (Finset.univ : Finset S),
        ∑ s', M.stepDist d s t u * M.trans u (d u) s' = M.stepDist d s t u := by
      intro u _
      rw [← Finset.mul_sum, M.trans_sum_one u (d u) (hd u), mul_one]
    rw [Finset.sum_congr rfl hterm, ih]

private noncomputable def rewardBound (M : DiscountedMDP S A) : ℝ :=
  ∑ u, ∑ a, |M.reward u a|

private theorem abs_reward_le_rewardBound (M : DiscountedMDP S A) (u : S) (a : A) :
    |M.reward u a| ≤ M.rewardBound := by
  have h1 : |M.reward u a| ≤ ∑ a', |M.reward u a'| :=
    Finset.single_le_sum (f := fun a' ↦ |M.reward u a'|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ a)
  have h2 : ∑ a', |M.reward u a'| ≤ M.rewardBound :=
    Finset.single_le_sum (f := fun u' ↦ ∑ a', |M.reward u' a'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ u)
  exact h1.trans h2

private theorem abs_expected_step_reward_le (M : DiscountedMDP S A) {d : S → A}
    (hd : M.IsPolicy d) (s : S) (t : ℕ) :
    |∑ s', M.stepDist d s t s' * M.reward s' (d s')| ≤ M.rewardBound := by
  calc
    |∑ s', M.stepDist d s t s' * M.reward s' (d s')|
      ≤ ∑ s', |M.stepDist d s t s' * M.reward s' (d s')| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s', M.stepDist d s t s' * |M.reward s' (d s')| := by
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (M.stepDist_nonneg d s t s')]
    _ ≤ ∑ s', M.stepDist d s t s' * M.rewardBound := by
        refine Finset.sum_le_sum fun s' _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (M.abs_reward_le_rewardBound s' (d s'))
          (M.stepDist_nonneg d s t s')
    _ = M.rewardBound := by
        rw [← Finset.sum_mul, M.sum_stepDist hd s t, one_mul]

private theorem summable_discounted_reward (M : DiscountedMDP S A) {d : S → A}
    (hd : M.IsPolicy d) (s : S) :
    Summable fun t : ℕ ↦ M.discount ^ t * ∑ s', M.stepDist d s t s' * M.reward s' (d s') := by
  have hgeom : Summable fun t : ℕ ↦ M.rewardBound * M.discount ^ t :=
    (summable_geometric_of_lt_one M.discount_nonneg M.discount_lt_one).mul_left M.rewardBound
  refine Summable.of_norm_bounded hgeom fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg t), mul_comm]
  exact mul_le_mul_of_nonneg_right (M.abs_expected_step_reward_le hd s t)
    (pow_nonneg M.discount_nonneg t)

/-- The expected total discounted reward `v^d_λ(s)` of a stationary deterministic policy `d`
starting from state `s`. -/
noncomputable def valueFunction (M : DiscountedMDP S A) (d : S → A) (s : S) : ℝ :=
  ∑' t : ℕ, M.discount ^ t * ∑ s', M.stepDist d s t s' * M.reward s' (d s')

theorem valueFunction_def (M : DiscountedMDP S A) :
    M.valueFunction = fun d s ↦
      ∑' t : ℕ, M.discount ^ t * ∑ s', M.stepDist d s t s' * M.reward s' (d s') := by
  ext d s
  unfold valueFunction
  rfl

/-- State-action Bellman backup `Q_v(s, a) = r(s, a) + λ ∑_{s'} P(s' | s, a) v(s')`. -/
def qValue (M : DiscountedMDP S A) (v : S → ℝ) (s : S) (a : A) : ℝ :=
  M.reward s a + M.discount * ∑ s', M.trans s a s' * v s'

theorem qValue_def (M : DiscountedMDP S A) :
    M.qValue = fun v s a ↦ M.reward s a + M.discount * ∑ s', M.trans s a s' * v s' := by
  ext v s a
  unfold qValue
  rfl

@[simp]
theorem qValue_apply (M : DiscountedMDP S A) (v : S → ℝ) (s : S) (a : A) :
    M.qValue v s a = M.reward s a + M.discount * ∑ s', M.trans s a s' * v s' := by
  unfold qValue
  rfl

/-- Policy Bellman evaluation operator `(T_d v)(s) = r(s, d(s)) + λ ∑_{s'} P(s' | s, d(s)) v(s')`.
-/
def bellmanEvalOp (M : DiscountedMDP S A) (d : S → A) (v : S → ℝ) (s : S) : ℝ :=
  M.qValue v s (d s)

theorem bellmanEvalOp_def (M : DiscountedMDP S A) :
    M.bellmanEvalOp = fun d v s ↦ M.qValue v s (d s) := by
  ext d v s
  unfold bellmanEvalOp
  rfl

@[simp]
theorem bellmanEvalOp_apply (M : DiscountedMDP S A) (d : S → A) (v : S → ℝ) (s : S) :
    M.bellmanEvalOp d v s =
      M.reward s (d s) + M.discount * ∑ s', M.trans s (d s) s' * v s' := by
  unfold bellmanEvalOp
  rw [qValue_apply]

private theorem abs_qValue_sub_le (M : DiscountedMDP S A) {s : S} {a : A}
    (ha : a ∈ M.avail s) (u v : S → ℝ) :
    |M.qValue u s a - M.qValue v s a| ≤ M.discount * dist u v := by
  have hdiff : M.qValue u s a - M.qValue v s a =
      M.discount * ∑ s', M.trans s a s' * (u s' - v s') := by
    simp only [qValue_apply, add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
  rw [hdiff, abs_mul, abs_of_nonneg M.discount_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ M.discount_nonneg
  calc
    |∑ s', M.trans s a s' * (u s' - v s')|
      ≤ ∑ s', |M.trans s a s' * (u s' - v s')| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s', M.trans s a s' * dist (u s') (v s') := by
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (M.trans_nonneg s a s'), Real.dist_eq]
    _ ≤ ∑ s', M.trans s a s' * dist u v := by
        refine Finset.sum_le_sum fun s' _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (dist_le_pi_dist u v s') (M.trans_nonneg s a s')
    _ = dist u v := by
        rw [← Finset.sum_mul, M.trans_sum_one s a ha, one_mul]

/-- The Bellman evaluation operator `T_d` is a `λ`-contraction in the supremum metric. -/
theorem contractingWith_bellmanEvalOp (M : DiscountedMDP S A) {d : S → A} (hd : M.IsPolicy d) :
    ContractingWith (⟨M.discount, M.discount_nonneg⟩ : NNReal) (M.bellmanEvalOp d) := by
  refine ⟨M.discount_lt_one, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  refine (dist_pi_le_iff (mul_nonneg M.discount_nonneg dist_nonneg)).mpr fun s ↦ ?_
  rw [Real.dist_eq]
  exact M.abs_qValue_sub_le (hd s) u v

/-- The Bellman evaluation operator `T_d` is monotone. -/
theorem bellmanEvalOp_monotone (M : DiscountedMDP S A) (d : S → A) :
    Monotone (M.bellmanEvalOp d) := by
  intro u v huv s
  simp only [bellmanEvalOp_apply]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ M.discount_nonneg) _
  exact Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (huv s') (M.trans_nonneg _ _ _)

private theorem stepDist_add_one_eq (M : DiscountedMDP S A) (d : S → A) (s : S) (t : ℕ) (s' : S) :
    M.stepDist d s (t + 1) s' = ∑ u, M.trans s (d s) u * M.stepDist d u t s' := by
  induction t generalizing s s' with
  | zero =>
    simp [stepDist_succ, stepDist_zero]
  | succ t ih =>
    simp only [stepDist_succ]
    have h1 : ∑ u, (∑ w, M.trans s (d s) w * M.stepDist d w t u) * M.trans u (d u) s' =
        ∑ w, M.trans s (d s) w * ∑ u, M.stepDist d w t u * M.trans u (d u) s' := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    calc
      ∑ u, M.stepDist d s (t + 1) u * M.trans u (d u) s'
        = ∑ u, (∑ w, M.trans s (d s) w * M.stepDist d w t u) * M.trans u (d u) s' := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [ih s u]
      _ = ∑ w, M.trans s (d s) w * ∑ u, M.stepDist d w t u * M.trans u (d u) s' := h1

/-- The discounted value function `v^d_λ` satisfies the Bellman evaluation equation
`T_d v^d_λ = v^d_λ`. -/
theorem bellmanEvalOp_valueFunction (M : DiscountedMDP S A) {d : S → A} (hd : M.IsPolicy d) :
    M.bellmanEvalOp d (M.valueFunction d) = M.valueFunction d := by
  ext s
  have hsum := M.summable_discounted_reward hd s
  have hval : M.valueFunction d s =
      ∑' t : ℕ, M.discount ^ t * ∑ s', M.stepDist d s t s' * M.reward s' (d s') :=
    congrFun (congrFun M.valueFunction_def d) s
  rw [hval, hsum.tsum_eq_zero_add]
  have h0 : M.discount ^ 0 * ∑ s', M.stepDist d s 0 s' * M.reward s' (d s') =
      M.reward s (d s) := by
    simp [stepDist_zero]
  rw [h0, bellmanEvalOp_apply]
  congr 1
  have htail : ∀ t : ℕ,
      M.discount ^ (t + 1) * ∑ s', M.stepDist d s (t + 1) s' * M.reward s' (d s') =
      ∑ u, M.discount * M.trans s (d s) u *
        (M.discount ^ t * ∑ s', M.stepDist d u t s' * M.reward s' (d s')) := by
    intro t
    have hrearr :
        ∑ s', (∑ u, M.trans s (d s) u * M.stepDist d u t s') * M.reward s' (d s') =
        ∑ u, M.trans s (d s) u * ∑ s', M.stepDist d u t s' * M.reward s' (d s') := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    calc
      M.discount ^ (t + 1) * ∑ s', M.stepDist d s (t + 1) s' * M.reward s' (d s')
        = (M.discount * M.discount ^ t) *
            ∑ s', (∑ u, M.trans s (d s) u * M.stepDist d u t s') * M.reward s' (d s') := by
          rw [pow_succ', Finset.sum_congr rfl fun s' _ ↦ by rw [M.stepDist_add_one_eq d s t s']]
      _ = (M.discount * M.discount ^ t) *
            ∑ u, M.trans s (d s) u * ∑ s', M.stepDist d u t s' * M.reward s' (d s') := by
          rw [hrearr]
      _ = ∑ u, M.discount * M.trans s (d s) u *
            (M.discount ^ t * ∑ s', M.stepDist d u t s' * M.reward s' (d s')) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ by ring
  simp_rw [htail]
  rw [Summable.tsum_finsetSum (fun u _ ↦ (M.summable_discounted_reward hd u).mul_left _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [tsum_mul_left, mul_assoc]
  congr 2

/-- Any solution to the Bellman evaluation equation `T_d v = v` coincides with `v^d_λ`. -/
theorem eq_valueFunction_of_bellmanEvalOp (M : DiscountedMDP S A) {d : S → A} (hd : M.IsPolicy d)
    {v : S → ℝ} (hv : M.bellmanEvalOp d v = v) :
    v = M.valueFunction d :=
  (M.contractingWith_bellmanEvalOp hd).fixedPoint_unique' hv (M.bellmanEvalOp_valueFunction hd)

/-- The Bellman optimality operator `(T^* v)(s) = max_{a ∈ A(s)} Q_v(s, a)`. -/
noncomputable def bellmanOptOp (M : DiscountedMDP S A) (v : S → ℝ) (s : S) : ℝ :=
  (M.avail s).sup' (M.avail_nonempty s) (fun a ↦ M.qValue v s a)

theorem bellmanOptOp_def (M : DiscountedMDP S A) :
    M.bellmanOptOp = fun v s ↦ (M.avail s).sup' (M.avail_nonempty s) (fun a ↦ M.qValue v s a) := by
  ext v s
  unfold bellmanOptOp
  rfl

@[simp]
theorem bellmanOptOp_apply (M : DiscountedMDP S A) (v : S → ℝ) (s : S) :
    M.bellmanOptOp v s = (M.avail s).sup' (M.avail_nonempty s) (fun a ↦ M.qValue v s a) := by
  unfold bellmanOptOp
  rfl

/-- Every available action `a ∈ A(s)` has `Q_v(s, a) ≤ (T^* v)(s)`. -/
theorem qValue_le_bellmanOptOp (M : DiscountedMDP S A) (v : S → ℝ) {s : S} {a : A}
    (ha : a ∈ M.avail s) :
    M.qValue v s a ≤ M.bellmanOptOp v s :=
  Finset.le_sup' (fun b ↦ M.qValue v s b) ha

/-- Pointwise dominance `T_d v ≤ T^* v` for every admissible policy `d`. -/
theorem bellmanEvalOp_le_bellmanOptOp (M : DiscountedMDP S A) {d : S → A} (hd : M.IsPolicy d)
    (v : S → ℝ) :
    M.bellmanEvalOp d v ≤ M.bellmanOptOp v :=
  fun s ↦ M.qValue_le_bellmanOptOp v (hd s)

/-- The Bellman optimality operator `T^*` is a `λ`-contraction in the supremum metric. -/
theorem contractingWith_bellmanOptOp (M : DiscountedMDP S A) :
    ContractingWith (⟨M.discount, M.discount_nonneg⟩ : NNReal) M.bellmanOptOp := by
  refine ⟨M.discount_lt_one, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  refine (dist_pi_le_iff (mul_nonneg M.discount_nonneg dist_nonneg)).mpr fun s ↦ ?_
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor
  · rw [bellmanOptOp_apply, tsub_le_iff_right, Finset.sup'_le_iff]
    intro a ha
    have hq := (abs_sub_le_iff.mp (M.abs_qValue_sub_le ha u v)).1
    linarith [M.qValue_le_bellmanOptOp v ha]
  · rw [bellmanOptOp_apply, tsub_le_iff_right, Finset.sup'_le_iff]
    intro a ha
    have hq := (abs_sub_le_iff.mp (M.abs_qValue_sub_le ha u v)).2
    linarith [M.qValue_le_bellmanOptOp u ha]

/-- The Bellman optimality operator `T^*` is monotone. -/
theorem bellmanOptOp_monotone (M : DiscountedMDP S A) :
    Monotone M.bellmanOptOp := by
  intro u v huv s
  simp only [bellmanOptOp_apply, Finset.sup'_le_iff]
  intro a ha
  have hq : M.qValue u s a ≤ M.qValue v s a := by
    simp only [qValue_apply]
    refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ M.discount_nonneg) _
    exact Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (huv s') (M.trans_nonneg _ _ _)
  exact hq.trans (M.qValue_le_bellmanOptOp v ha)

/-- The set of greedy actions `A^*_v(s) = {a ∈ A(s) | Q_v(s, a) = (T^* v)(s)}`. -/
noncomputable def optimalActions (M : DiscountedMDP S A) (v : S → ℝ) (s : S) : Finset A :=
  (M.avail s).filter fun a ↦ M.qValue v s a = M.bellmanOptOp v s

theorem optimalActions_def (M : DiscountedMDP S A) :
    M.optimalActions = fun v s ↦
      (M.avail s).filter fun a ↦ M.qValue v s a = M.bellmanOptOp v s := by
  ext v s
  unfold optimalActions
  rfl

@[simp]
theorem mem_optimalActions_iff (M : DiscountedMDP S A) (v : S → ℝ) (s : S) (a : A) :
    a ∈ M.optimalActions v s ↔ a ∈ M.avail s ∧ M.qValue v s a = M.bellmanOptOp v s := by
  unfold optimalActions
  exact Finset.mem_filter

/-- The greedy action set `A^*_v(s)` is nonempty at every state `s`. -/
theorem optimalActions_nonempty (M : DiscountedMDP S A) (v : S → ℝ) (s : S) :
    (M.optimalActions v s).Nonempty := by
  obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup' (M.avail_nonempty s) (fun b ↦ M.qValue v s b)
  exact ⟨a, (M.mem_optimalActions_iff v s a).mpr ⟨ha, hmax.symm⟩⟩

/-- For an admissible policy `d`, `T_d v = T^* v` holds if and only if `d(s) ∈ A^*_v(s)` for all
`s`. -/
theorem bellmanEvalOp_eq_bellmanOptOp_iff (M : DiscountedMDP S A) {d : S → A} (hd : M.IsPolicy d)
    (v : S → ℝ) :
    M.bellmanEvalOp d v = M.bellmanOptOp v ↔ ∀ s, d s ∈ M.optimalActions v s := by
  constructor
  · intro h s
    exact (M.mem_optimalActions_iff v s (d s)).mpr ⟨hd s, congrFun h s⟩
  · intro h
    ext s
    exact ((M.mem_optimalActions_iff v s (d s)).mp (h s)).2

/-- A stationary deterministic policy `d*` is optimal if its discounted value function dominates
that of every admissible stationary deterministic policy at every state. -/
def IsOptimal (M : DiscountedMDP S A) (dStar : S → A) : Prop :=
  M.IsPolicy dStar ∧ ∀ d, M.IsPolicy d → ∀ s, M.valueFunction d s ≤ M.valueFunction dStar s

theorem isOptimal_def (M : DiscountedMDP S A) :
    M.IsOptimal = fun dStar ↦
      M.IsPolicy dStar ∧
        ∀ d, M.IsPolicy d → ∀ s, M.valueFunction d s ≤ M.valueFunction dStar s := by
  ext dStar
  unfold IsOptimal
  rfl

@[simp]
theorem isOptimal_iff (M : DiscountedMDP S A) (dStar : S → A) :
    M.IsOptimal dStar ↔
      M.IsPolicy dStar ∧
        ∀ d, M.IsPolicy d → ∀ s, M.valueFunction d s ≤ M.valueFunction dStar s := by
  unfold IsOptimal
  rfl

omit [Fintype S] [DecidableEq S] in
private theorem iterate_le_of_le {f : (S → ℝ) → (S → ℝ)}
    (hmono : Monotone f) {u v : S → ℝ} (huv : f u ≤ v) (hv : f v ≤ v) (n : ℕ) :
    (f^[n + 1]) u ≤ v := by
  induction n with
  | zero => simpa using huv
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (hmono ih).trans hv

omit [Fintype S] [DecidableEq S] in
private theorem le_iterate_of_le {f : (S → ℝ) → (S → ℝ)}
    (hmono : Monotone f) {u : S → ℝ} (hu : u ≤ f u) (n : ℕ) :
    u ≤ (f^[n]) u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hu.trans (hmono ih)

private theorem valueFunction_le_of_bellmanEvalOp_le (M : DiscountedMDP S A) {d : S → A}
    (hd : M.IsPolicy d) {v : S → ℝ} (hv : M.bellmanEvalOp d v ≤ v) :
    M.valueFunction d ≤ v := by
  intro s
  have hc := M.contractingWith_bellmanEvalOp hd
  have htend := hc.tendsto_iterate_fixedPoint v
  have hfix : ContractingWith.fixedPoint (M.bellmanEvalOp d) hc = M.valueFunction d :=
    (hc.fixedPoint_unique (M.bellmanEvalOp_valueFunction hd)).symm
  rw [hfix] at htend
  have heval : Filter.Tendsto (fun n ↦ ((M.bellmanEvalOp d)^[n + 1]) v s) Filter.atTop
      (nhds (M.valueFunction d s)) :=
    (tendsto_pi_nhds.mp htend s).comp (Filter.tendsto_add_atTop_nat 1)
  exact le_of_tendsto heval (Filter.Eventually.of_forall fun n ↦
    iterate_le_of_le (M.bellmanEvalOp_monotone d) hv hv n s)

private theorem valueFunction_le_fixedPoint_bellmanOptOp (M : DiscountedMDP S A) {d : S → A}
    (hd : M.IsPolicy d) :
    M.valueFunction d ≤
      ContractingWith.fixedPoint M.bellmanOptOp M.contractingWith_bellmanOptOp := by
  intro s
  have hc := M.contractingWith_bellmanOptOp
  have htend := hc.tendsto_iterate_fixedPoint (M.valueFunction d)
  have hstep : M.valueFunction d ≤ M.bellmanOptOp (M.valueFunction d) := by
    have heq := M.bellmanEvalOp_valueFunction hd
    have hle := M.bellmanEvalOp_le_bellmanOptOp hd (M.valueFunction d)
    simpa [heq] using hle
  exact ge_of_tendsto (tendsto_pi_nhds.mp htend s)
    (Filter.Eventually.of_forall fun n ↦ le_iterate_of_le M.bellmanOptOp_monotone hstep n s)

/-- Puterman's Bellman optimality theorem: an admissible stationary deterministic policy `d*` is
optimal if and only if its discounted value function `v^{d*}_λ` solves the Bellman optimality
equation `T^* v^{d*}_λ = v^{d*}_λ`. -/
theorem isOptimal_iff_bellmanOptOp (M : DiscountedMDP S A) {dStar : S → A}
    (hdStar : M.IsPolicy dStar) :
    M.IsOptimal dStar ↔ M.bellmanOptOp (M.valueFunction dStar) = M.valueFunction dStar := by
  constructor
  · intro ⟨_, hopt⟩
    have hc := M.contractingWith_bellmanOptOp
    let vStar := ContractingWith.fixedPoint M.bellmanOptOp hc
    have hvStar : M.bellmanOptOp vStar = vStar := hc.fixedPoint_isFixedPt
    have hex : ∀ s, ∃ a, a ∈ M.optimalActions vStar s :=
      fun s ↦ M.optimalActions_nonempty vStar s
    classical
    choose d0 hd0 using hex
    have hd0_pol : M.IsPolicy d0 := fun s ↦ ((M.mem_optimalActions_iff vStar s (d0 s)).mp (hd0 s)).1
    have hd0_fix : M.bellmanEvalOp d0 vStar = vStar :=
      ((M.bellmanEvalOp_eq_bellmanOptOp_iff hd0_pol vStar).mpr hd0).trans hvStar
    have hv0 : vStar = M.valueFunction d0 := M.eq_valueFunction_of_bellmanEvalOp hd0_pol hd0_fix
    have hle1 : M.valueFunction dStar ≤ vStar := M.valueFunction_le_fixedPoint_bellmanOptOp hdStar
    have hle2 : vStar ≤ M.valueFunction dStar := fun s ↦ hv0 ▸ hopt d0 hd0_pol s
    have heq : M.valueFunction dStar = vStar := le_antisymm hle1 hle2
    rw [heq]
    exact hvStar
  · intro hbell
    refine ⟨hdStar, fun d hd s ↦ ?_⟩
    have hle : M.bellmanEvalOp d (M.valueFunction dStar) ≤ M.valueFunction dStar := by
      have h1 := M.bellmanEvalOp_le_bellmanOptOp hd (M.valueFunction dStar)
      simpa [hbell] using h1
    exact M.valueFunction_le_of_bellmanEvalOp_le hd hle s

/-- An admissible stationary deterministic policy `d*` is optimal if and only if `d*(s)` belongs
to the Bellman-maximizing action set `A^*_{v^{d*}_λ}(s)` at every state `s`. -/
theorem isOptimal_iff_forall_mem_optimalActions (M : DiscountedMDP S A) {dStar : S → A}
    (hdStar : M.IsPolicy dStar) :
    M.IsOptimal dStar ↔ ∀ s, dStar s ∈ M.optimalActions (M.valueFunction dStar) s := by
  rw [M.isOptimal_iff_bellmanOptOp hdStar, ← M.bellmanEvalOp_eq_bellmanOptOp_iff hdStar,
    M.bellmanEvalOp_valueFunction hdStar, eq_comm]

/-- Verification principle: if `v : S → ℝ` solves the Bellman optimality equation `T^* v = v`,
then an admissible policy `d` is optimal if and only if `d(s) ∈ A^*_v(s)` for every state `s`
(in which case `v^d_λ = v`). -/
theorem isOptimal_iff_of_bellmanOptOp_eq (M : DiscountedMDP S A) {v : S → ℝ}
    (hv : M.bellmanOptOp v = v) {d : S → A} (hd : M.IsPolicy d) :
    M.IsOptimal d ↔ ∀ s, d s ∈ M.optimalActions v s := by
  constructor
  · intro hopt
    have hbell := (M.isOptimal_iff_bellmanOptOp hd).mp hopt
    have hc := M.contractingWith_bellmanOptOp
    have hv_eq : M.valueFunction d = v := hc.fixedPoint_unique' hbell hv
    rw [← hv_eq]
    exact (M.isOptimal_iff_forall_mem_optimalActions hd).mp hopt
  · intro hmem
    have heval : M.bellmanEvalOp d v = v :=
      ((M.bellmanEvalOp_eq_bellmanOptOp_iff hd v).mpr hmem).trans hv
    have hv_eq : v = M.valueFunction d := M.eq_valueFunction_of_bellmanEvalOp hd heval
    rw [M.isOptimal_iff_forall_mem_optimalActions hd, ← hv_eq]
    exact hmem

end Core

section Witnesses

private theorem univ_fin_two : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
  decide

/-- Non-vacuity witness: on a two-state MDP with discount `1 / 2`, the greedy policy `d*(s) = 0`
achieves value `(3, 4)` and is verified optimal via the Bellman optimality equation. -/
theorem twoState_bellman_optimal_example :
    ∃ (M : DiscountedMDP (Fin 2) (Fin 2)) (dStar : Fin 2 → Fin 2) (vStar : Fin 2 → ℝ),
      M.discount = 1 / 2 ∧
      vStar 0 = 3 ∧
      vStar 1 = 4 ∧
      M.IsOptimal dStar ∧
      M.valueFunction dStar = vStar := by
  let M : DiscountedMDP (Fin 2) (Fin 2) := {
    avail := fun _ ↦ Finset.univ
    avail_nonempty := fun _ ↦ Finset.univ_nonempty
    trans := fun s a s' ↦
      if s = 0 then
        if a = 0 then (if s' = 1 then 1 else 0) else (if s' = 0 then 1 else 0)
      else
        if s' = 1 then 1 else 0
    trans_nonneg := fun s a s' ↦ by
      split_ifs <;> norm_num
    trans_sum_one := fun s a _ ↦ by
      fin_cases s <;> fin_cases a <;> simp
    reward := fun s a ↦ if s = 0 then (if a = 0 then 1 else 0) else 2
    discount := 1 / 2
    discount_nonneg := by norm_num
    discount_lt_one := by norm_num
  }
  let dStar : Fin 2 → Fin 2 := fun _ ↦ 0
  let vStar : Fin 2 → ℝ := fun s ↦ if s = 0 then 3 else 4
  have hpol : M.IsPolicy dStar := fun _ ↦ Finset.mem_univ _
  have hbell : M.bellmanOptOp vStar = vStar := by
    ext s
    fin_cases s <;>
      simp [bellmanOptOp_apply, M, vStar, univ_fin_two] <;>
      norm_num
  have hmem : ∀ s, dStar s ∈ M.optimalActions vStar s := by
    intro s
    fin_cases s <;>
      simp [mem_optimalActions_iff, M, dStar, vStar, bellmanOptOp_apply, univ_fin_two]
    norm_num
  have hopt := (M.isOptimal_iff_of_bellmanOptOp_eq hbell hpol).mpr hmem
  have heval : M.bellmanEvalOp dStar vStar = vStar :=
    ((M.bellmanEvalOp_eq_bellmanOptOp_iff hpol vStar).mpr hmem).trans hbell
  refine ⟨M, dStar, vStar, rfl, rfl, rfl, hopt, ?_⟩
  exact (M.eq_valueFunction_of_bellmanEvalOp hpol heval).symm

/-- Sharpness witness for `discount < 1`: when `discount = 1`, the single-state, single-action
Bellman operator `T v(()) = 0 + 1 * v(())` admits distinct fixed points `0` and `1`. -/
theorem undiscounted_bellman_nonunique_example :
    ∃ (T : (Unit → ℝ) → (Unit → ℝ)) (v₁ v₂ : Unit → ℝ),
      (∀ v s, T v s = (0 : ℝ) + 1 * v s) ∧ T v₁ = v₁ ∧ T v₂ = v₂ ∧ v₁ ≠ v₂ := by
  refine ⟨fun v s ↦ 0 + 1 * v s, fun _ ↦ 0, fun _ ↦ 1, fun _ _ ↦ rfl, ?_, ?_, ?_⟩
  · ext; norm_num
  · ext; norm_num
  · intro h
    have h0 : (0 : ℝ) = 1 := congrFun h ()
    norm_num at h0

end Witnesses

end DiscountedMDP

end Optimization
