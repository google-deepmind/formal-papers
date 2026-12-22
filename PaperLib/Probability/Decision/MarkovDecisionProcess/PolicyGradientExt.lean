module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.ActionValue
public import PaperLib.Probability.Decision.MarkovDecisionProcess.LinearProgramming
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discounted Markov Decision Processes: Policy Gradient, Trajectories, and Occupancy Perturbations

Bellman fixed-point equations, reward linearity, and supremum bounds for `randPolicyValue` and
`randPolicyQValue`, finite-horizon trajectory laws and step marginals (`stepStateActionPMF`,
`trajectoryFromStatePMF`, `trajectoryPMF`), geometric truncation bounds to stationary discounted
occupancy flows, cumulative-score REINFORCE identities and baseline invariance, $\ell_1$
perturbation bounds for discounted state and state-action occupancies, the Kakade–Langford
performance difference lemma, and the Fréchet-derivative policy gradient theorem on Banach parameter
spaces, together with explicit non-degenerate witnesses on `Fin 2`.

## Main declarations

- `ProbabilityTheory.sum_mul_randPolicyQValue`, `ProbabilityTheory.randPolicyQValue_bellman_eq`,
  `ProbabilityTheory.randPolicyValue_zero`, `ProbabilityTheory.randPolicyValue_add`,
  `ProbabilityTheory.randPolicyValue_smul`, `ProbabilityTheory.randPolicyValue_neg`,
  `ProbabilityTheory.randPolicyValue_sub`, `ProbabilityTheory.randPolicyQValue_zero`,
  `ProbabilityTheory.randPolicyQValue_add`, `ProbabilityTheory.randPolicyQValue_smul`,
  `ProbabilityTheory.randPolicyQValue_neg`, `ProbabilityTheory.randPolicyQValue_sub`,
  `ProbabilityTheory.abs_randPolicyValue_le`, `ProbabilityTheory.abs_randPolicyQValue_le`:
  action-expectation and Bellman fixed-point equations, reward linearity, and uniform supremum
  bounds.
- `ProbabilityTheory.stepStateActionPMF`, `ProbabilityTheory.trajectoryFromStatePMF`,
  `ProbabilityTheory.trajectoryPMF`, `ProbabilityTheory.map_eval_trajectoryPMF`,
  `ProbabilityTheory.sum_trajectoryPMF_discounted_smul`,
  `ProbabilityTheory.hasSum_pow_mul_stepStateActionPMF`,
  `ProbabilityTheory.sum_abs_range_stepStateActionPMF_sub_policyOccupancyFlow_eq`,
  `ProbabilityTheory.sum_abs_range_stepStateActionPMF_sub_policyOccupancyFlow_le`,
  `ProbabilityTheory.norm_sum_trajectoryPMF_sub_sum_policyOccupancyFlow_le`,
  `ProbabilityTheory.hasSum_pow_smul_trajectoryPMF_reward_sum_score`,
  `ProbabilityTheory.sum_policyOccupancyFlow_mul_sub_baseline_smul_score_eq`,
  `ProbabilityTheory.hasSum_pow_smul_trajectoryPMF_reward_sum_score_sub_baseline`: trajectory
  laws, step marginals, discounted series convergence and truncation bounds, and REINFORCE
  identities.
- `ProbabilityTheory.sum_stateOccupancy`, `ProbabilityTheory.sum_policyOccupancyFlow`,
  `ProbabilityTheory.sum_abs_stateOccupancy_sub_le`,
  `ProbabilityTheory.sum_abs_policyOccupancyFlow_sub_le`,
  `ProbabilityTheory.sum_mul_randPolicyValue_sub_eq`,
  `ProbabilityTheory.sum_mul_randPolicyValue_sub_eq_advantage`: total occupancy mass, $\ell_1$
  perturbation bounds, and the performance difference lemma.
- `ProbabilityTheory.hasFDerivAt_sum_mul_randPolicyValue`,
  `ProbabilityTheory.hasFDerivAt_sum_policyOccupancyFlow_mul_reward`,
  `ProbabilityTheory.fderiv_sum_mul_randPolicyValue`,
  `ProbabilityTheory.fderiv_sum_policyOccupancyFlow_mul_reward`: Banach-space Fréchet policy
  gradient theorem.
- `ProbabilityTheory.exists_fderiv_policyOccupancyFlow_fin_two_pos`,
  `ProbabilityTheory.exists_performance_difference_fin_two_pos`: concrete non-degenerate witnesses
  on `Fin 2`.

## References

* Donghao Ying, Yunkai Zhang, Yuhao Ding, Alec Koppel, Javad Lavaei, *Scalable Primal-Dual
  Actor-Critic Method for Safe Multi-Agent RL with General Utilities*, arXiv:2305.17568 (2023)
  (source licensed under CC0 1.0).
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### State-Action Value Function, Reward Linearity, and Uniform Bounds -/

section StateActionQValue
variable {S A : Type*} [Fintype S] [Fintype A]

/-- Action-expectation identity $\sum_{a \in A} \pi(a \mid s)\,Q^\pi(s, a) = v^\pi(s)$. -/
theorem sum_mul_randPolicyQValue (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) (s : S) :
    ∑ a : A, (π s a).toReal * randPolicyQValue P r hγ₀ hγ₁ π (s, a) =
      randPolicyValue P r hγ₀ hγ₁ π s :=
  sum_randPolicyQValue_eq_randPolicyValue P r hγ₀ hγ₁ π s

/-- State-action Bellman fixed-point equation
$Q^\pi(s, a) = r(s, a) + \gamma \sum_{s', a'} P(s' \mid s, a)\,\pi(a' \mid s')\,Q^\pi(s', a')$. -/
theorem randPolicyQValue_bellman_eq (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) (s : S) (a : A) :
    randPolicyQValue P r hγ₀ hγ₁ π (s, a) =
      r s a + γ * ∑ s' : S, ∑ a' : A,
        (P s a s').toReal * (π s' a').toReal * randPolicyQValue P r hγ₀ hγ₁ π (s', a') := by
  rw [randPolicyQValue_eq_bellmanActionVal, bellmanActionVal_def]; congr 2
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [← sum_mul_randPolicyQValue P r hγ₀ hγ₁ π s', Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- At zero reward, `randPolicyValue` vanishes identically. -/
@[simp]
theorem randPolicyValue_zero (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) : randPolicyValue P 0 hγ₀ hγ₁ π = 0 :=
  (randPolicyValue_unique P 0 hγ₀ hγ₁ π (by ext s; simp [bellmanActionVal_def])).symm

/-- Additivity of `randPolicyValue` in the reward function. -/
theorem randPolicyValue_add (P : S → A → PMF S) (r₁ r₂ : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) :
    randPolicyValue P (r₁ + r₂) hγ₀ hγ₁ π =
      randPolicyValue P r₁ hγ₀ hγ₁ π + randPolicyValue P r₂ hγ₀ hγ₁ π := by
  symm; apply randPolicyValue_unique; ext s
  have hs₁ := congr_fun (randPolicyBellmanOp_randPolicyValue P r₁ hγ₀ hγ₁ π) s
  have hs₂ := congr_fun (randPolicyBellmanOp_randPolicyValue P r₂ hγ₀ hγ₁ π) s
  simp only [randPolicyBellmanOp_apply, bellmanActionVal_def, Pi.add_apply, mul_add,
    Finset.sum_add_distrib] at hs₁ hs₂ ⊢
  linarith

/-- Homogeneous scaling of `randPolicyValue` in the reward function. -/
theorem randPolicyValue_smul (P : S → A → PMF S) (c : ℝ) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) :
    randPolicyValue P (c • r) hγ₀ hγ₁ π = c • randPolicyValue P r hγ₀ hγ₁ π := by
  symm; apply randPolicyValue_unique; ext s
  have hs := congr_fun (randPolicyBellmanOp_randPolicyValue P r hγ₀ hγ₁ π) s
  simp only [randPolicyBellmanOp_apply, bellmanActionVal_def, Pi.smul_apply, smul_eq_mul] at hs ⊢
  rw [← hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hsum : ∑ s' : S, (P s a s').toReal * (c * randPolicyValue P r hγ₀ hγ₁ π s') =
      c * ∑ s' : S, (P s a s').toReal * randPolicyValue P r hγ₀ hγ₁ π s' := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

/-- Negation equivariance of `randPolicyValue` in the reward function. -/
theorem randPolicyValue_neg (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) :
    randPolicyValue P (-r) hγ₀ hγ₁ π = -randPolicyValue P r hγ₀ hγ₁ π := by
  simpa only [neg_one_smul] using randPolicyValue_smul P (-1 : ℝ) r hγ₀ hγ₁ π

/-- Subtraction linearity of `randPolicyValue` in the reward function. -/
theorem randPolicyValue_sub (P : S → A → PMF S) (r₁ r₂ : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) :
    randPolicyValue P (r₁ - r₂) hγ₀ hγ₁ π =
      randPolicyValue P r₁ hγ₀ hγ₁ π - randPolicyValue P r₂ hγ₀ hγ₁ π := by
  rw [sub_eq_add_neg, randPolicyValue_add, randPolicyValue_neg, ← sub_eq_add_neg]

/-- At zero reward, `randPolicyQValue` vanishes identically. -/
theorem randPolicyQValue_zero (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (s : S) (a : A) : randPolicyQValue P 0 hγ₀ hγ₁ π (s, a) = 0 := by
  rw [randPolicyQValue_eq_bellmanActionVal]; simp [bellmanActionVal_def]

/-- Additivity of `randPolicyQValue` in the reward function. -/
theorem randPolicyQValue_add (P : S → A → PMF S) (r₁ r₂ : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) (s : S) (a : A) :
    randPolicyQValue P (r₁ + r₂) hγ₀ hγ₁ π (s, a) =
      randPolicyQValue P r₁ hγ₀ hγ₁ π (s, a) + randPolicyQValue P r₂ hγ₀ hγ₁ π (s, a) := by
  simp only [randPolicyQValue_eq_bellmanActionVal, randPolicyValue_add, bellmanActionVal_def,
    Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- Homogeneous scaling of `randPolicyQValue` in the reward function. -/
theorem randPolicyQValue_smul (P : S → A → PMF S) (c : ℝ) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) (s : S) (a : A) :
    randPolicyQValue P (c • r) hγ₀ hγ₁ π (s, a) = c * randPolicyQValue P r hγ₀ hγ₁ π (s, a) := by
  simp only [randPolicyQValue_eq_bellmanActionVal, randPolicyValue_smul, bellmanActionVal_def,
    Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ s' : S, (P s a s').toReal * (c * randPolicyValue P r hγ₀ hγ₁ π s') =
      c * ∑ s' : S, (P s a s').toReal * randPolicyValue P r hγ₀ hγ₁ π s' := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

/-- Negation equivariance of `randPolicyQValue` in the reward function. -/
theorem randPolicyQValue_neg (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) (s : S) (a : A) :
    randPolicyQValue P (-r) hγ₀ hγ₁ π (s, a) = -randPolicyQValue P r hγ₀ hγ₁ π (s, a) := by
  simpa only [neg_one_smul, neg_one_mul] using randPolicyQValue_smul P (-1 : ℝ) r hγ₀ hγ₁ π s a

/-- Subtraction linearity of `randPolicyQValue` in the reward function. -/
theorem randPolicyQValue_sub (P : S → A → PMF S) (r₁ r₂ : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) (s : S) (a : A) :
    randPolicyQValue P (r₁ - r₂) hγ₀ hγ₁ π (s, a) =
      randPolicyQValue P r₁ hγ₀ hγ₁ π (s, a) - randPolicyQValue P r₂ hγ₀ hγ₁ π (s, a) := by
  rw [sub_eq_add_neg, randPolicyQValue_add, randPolicyQValue_neg, ← sub_eq_add_neg]

/-- Uniform bound $|v^\pi(s)| \le M / (1 - \gamma)$ when $|r(s', a')| \le M$ everywhere. -/
theorem abs_randPolicyValue_le (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) {M : ℝ} (hr : ∀ s' a', |r s' a'| ≤ M) (s : S) :
    |randPolicyValue P r hγ₀ hγ₁ π s| ≤ M / (1 - γ) := by
  have h1γ : (1 - γ) ≠ 0 := (sub_pos.mpr hγ₁).ne'
  have hup : randPolicyValue P r hγ₀ hγ₁ π ≤ Function.const S (M / (1 - γ)) := by
    refine randPolicyValue_le_of_randPolicyBellmanOp_le P r hγ₀ hγ₁ π fun s' ↦ ?_
    rw [randPolicyBellmanOp_apply, Function.const_apply]
    refine (Finset.sum_le_sum fun a' _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg).trans
      (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul])
    rw [bellmanActionVal_def]
    simp only [Function.const_apply, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    have hdiv : M + γ * (M / (1 - γ)) = M / (1 - γ) := by field_simp [h1γ]; ring
    linarith [(le_abs_self _).trans (hr s' a')]
  have hlo : Function.const S (-(M / (1 - γ))) ≤ randPolicyValue P r hγ₀ hγ₁ π := by
    refine le_randPolicyValue_of_le_randPolicyBellmanOp P r hγ₀ hγ₁ π fun s' ↦ ?_
    rw [randPolicyBellmanOp_apply, Function.const_apply]
    refine (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul] :
        -(M / (1 - γ)) = ∑ a' : A, (π s' a').toReal * (-(M / (1 - γ)))).trans_le
      (Finset.sum_le_sum fun a' _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
    rw [bellmanActionVal_def]
    simp only [Function.const_apply, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    have hdiv : -M + γ * -(M / (1 - γ)) = -(M / (1 - γ)) := by field_simp [h1γ]; ring
    linarith [neg_le_of_abs_le (hr s' a')]
  exact abs_le.mpr ⟨hlo s, hup s⟩

/-- Uniform bound $|Q^\pi(s, a)| \le M / (1 - \gamma)$ when $|r(s', a')| \le M$ everywhere. -/
theorem abs_randPolicyQValue_le (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) {M : ℝ} (hr : ∀ s' a', |r s' a'| ≤ M) (s : S) (a : A) :
    |randPolicyQValue P r hγ₀ hγ₁ π (s, a)| ≤ M / (1 - γ) := by
  have h1γ : (1 - γ) ≠ 0 := (sub_pos.mpr hγ₁).ne'
  rw [randPolicyQValue_eq_bellmanActionVal, bellmanActionVal_def]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hγ₀]
  have hcont : |∑ s' : S, (P s a s').toReal * randPolicyValue P r hγ₀ hγ₁ π s'| ≤
      M / (1 - γ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun s' _ ↦ ?_).trans_eq
      (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one (P s a), one_mul]))
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (abs_randPolicyValue_le P r hγ₀ hγ₁ π hr s')
      ENNReal.toReal_nonneg
  have hdiv : M + γ * (M / (1 - γ)) = M / (1 - γ) := by field_simp [h1γ]; ring
  linarith [hr s a, mul_le_mul_of_nonneg_left hcont hγ₀]

end StateActionQValue

/-! ### Step Marginals, Finite-Horizon Trajectory PMF, and Discounted Series -/

section TrajectoryDefs
variable {S A : Type*}

/-- Marginal distribution of the $k$-th state-action pair $(S_k, A_k)$ from $S_0 \sim \rho$
under transition kernel $P$ and stationary randomized policy $\pi$. -/
def stepStateActionPMF (P : S → A → PMF S) (ρ : PMF S) (π : S → PMF A) : ℕ → PMF (S × A)
  | 0 => ρ.bind fun s ↦ (π s).map (s, ·)
  | k + 1 =>
      (stepStateActionPMF P ρ π k).bind fun sa ↦ (P sa.1 sa.2).bind fun s' ↦ (π s').map (s', ·)

/-- Initial step-marginal identity `stepStateActionPMF P ρ π 0 = ρ.bind ...`. -/
lemma stepStateActionPMF_zero (P : S → A → PMF S) (ρ : PMF S) (π : S → PMF A) :
    stepStateActionPMF P ρ π 0 = ρ.bind fun s ↦ (π s).map (s, ·) := (rfl)

/-- One-step recursion for `ProbabilityTheory.stepStateActionPMF`. -/
lemma stepStateActionPMF_succ (P : S → A → PMF S) (ρ : PMF S) (π : S → PMF A) (k : ℕ) :
    stepStateActionPMF P ρ π (k + 1) =
      (stepStateActionPMF P ρ π k).bind fun sa ↦
        (P sa.1 sa.2).bind fun s' ↦ (π s').map (s', ·) := (rfl)

private lemma bind_map_prod_apply (ρ : PMF S) (π : S → PMF A) (sa : S × A) :
    (ρ.bind fun s ↦ (π s).map (s, ·)) sa = ρ sa.1 * π sa.1 sa.2 := by
  classical
  rcases sa with ⟨s₀, a₀⟩
  rw [PMF.bind_apply]
  have hmap : ∀ s : S, ((π s).map (s, ·)) (s₀, a₀) = if s₀ = s then π s₀ a₀ else 0 := fun s ↦ by
    rw [PMF.map_apply]
    by_cases hs : s₀ = s
    · subst hs; simp only [Prod.mk.injEq, true_and, ↓reduceIte]
      simpa only [eq_comm (a := a₀)] using tsum_ite_eq a₀ (π s₀)
    · simp only [Prod.mk.injEq, hs, false_and, ↓reduceIte, tsum_zero]
  simp_rw [hmap, mul_ite, mul_zero]
  simpa only [eq_comm (a := s₀)] using tsum_ite_eq s₀ (fun s ↦ ρ s * π s₀ a₀)

/-- Real-valued probability mass of `stepStateActionPMF` at step `0`. -/
@[simp, grind =]
lemma toReal_stepStateActionPMF_zero (P : S → A → PMF S) (ρ : PMF S) (π : S → PMF A)
    (sa : S × A) :
    (stepStateActionPMF P ρ π 0 sa).toReal = (ρ sa.1).toReal * (π sa.1 sa.2).toReal := by
  rw [stepStateActionPMF_zero, bind_map_prod_apply, ENNReal.toReal_mul]

/-- Real-valued probability mass of `stepStateActionPMF` at step `k + 1`. -/
@[simp, grind =]
lemma toReal_stepStateActionPMF_succ [Fintype S] [Fintype A] (P : S → A → PMF S) (ρ : PMF S)
    (π : S → PMF A) (k : ℕ) (sa' : S × A) :
    (stepStateActionPMF P ρ π (k + 1) sa').toReal =
      ∑ sa : S × A, (stepStateActionPMF P ρ π k sa).toReal *
        (P sa.1 sa.2 sa'.1).toReal * (π sa'.1 sa'.2).toReal := by
  rw [stepStateActionPMF_succ, PMF.bind_apply]
  simp_rw [bind_map_prod_apply]
  rw [tsum_fintype, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun _ _ ↦ by rw [ENNReal.toReal_mul, ENNReal.toReal_mul, mul_assoc]
  · exact fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))

private lemma summable_pow_mul_stepStateActionPMF (P : S → A → PMF S) (ρ : PMF S) (π : S → PMF A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (sa : S × A) :
    Summable (fun k : ℕ ↦ γ ^ k * (stepStateActionPMF P ρ π k sa).toReal) := by
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (pow_nonneg hγ₀ k) ENNReal.toReal_nonneg)
    (fun k ↦ mul_le_of_le_one_right (pow_nonneg hγ₀ k) ?_) (summable_geometric_of_lt_one hγ₀ hγ₁)
  exact (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans_eq ENNReal.toReal_one

/-- Finite-horizon state-action trajectory law from a deterministic initial state $s_0$. -/
def trajectoryFromStatePMF (P : S → A → PMF S) (π : S → PMF A) :
    ∀ H : ℕ, S → PMF (Fin H → S × A)
  | 0, _ => PMF.pure Fin.elim0
  | H + 1, s₀ =>
      (π s₀).bind fun a₀ ↦ (P s₀ a₀).bind fun s₁ ↦
        (trajectoryFromStatePMF P π H s₁).map (Fin.cons (s₀, a₀))

/-- Horizon-`0` unfolding of `ProbabilityTheory.trajectoryFromStatePMF`. -/
@[simp]
lemma trajectoryFromStatePMF_zero (P : S → A → PMF S) (π : S → PMF A) (s₀ : S) :
    trajectoryFromStatePMF P π 0 s₀ = PMF.pure Fin.elim0 := (rfl)

/-- Horizon-`H + 1` unfolding of `ProbabilityTheory.trajectoryFromStatePMF`. -/
lemma trajectoryFromStatePMF_succ (P : S → A → PMF S) (π : S → PMF A) (H : ℕ) (s₀ : S) :
    trajectoryFromStatePMF P π (H + 1) s₀ =
      (π s₀).bind fun a₀ ↦ (P s₀ a₀).bind fun s₁ ↦
        (trajectoryFromStatePMF P π H s₁).map (Fin.cons (s₀, a₀)) := (rfl)

/-- Finite-horizon state-action trajectory law starting from $S_0 \sim \rho$. -/
def trajectoryPMF (P : S → A → PMF S) (ρ : PMF S) (π : S → PMF A) (H : ℕ) :
    PMF (Fin H → S × A) :=
  ρ.bind (trajectoryFromStatePMF P π H)

/-- Definitional unfolding of `ProbabilityTheory.trajectoryPMF`. -/
lemma trajectoryPMF_def (P : S → A → PMF S) (ρ : PMF S) (π : S → PMF A) (H : ℕ) :
    trajectoryPMF P ρ π H = ρ.bind (trajectoryFromStatePMF P π H) := (rfl)

private lemma pmf_map_const {α β : Type*} (p : PMF α) (b : β) :
    p.map (fun _ ↦ b) = PMF.pure b := PMF.map_const p b

private lemma pmf_bind_const {α β : Type*} (p : PMF α) (q : PMF β) :
    p.bind (fun _ ↦ q) = q := by
  ext y; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- At horizon `0`, `trajectoryPMF` is the Dirac mass on the empty trajectory `Fin.elim0`. -/
@[simp]
lemma trajectoryPMF_zero (P : S → A → PMF S) (ρ : PMF S) (π : S → PMF A) :
    trajectoryPMF P ρ π 0 = PMF.pure Fin.elim0 :=
  pmf_bind_const ρ (PMF.pure Fin.elim0)

private lemma stepStateActionPMF_bind_next (P : S → A → PMF S) (ρ : PMF S) (π : S → PMF A)
    (m : ℕ) :
    stepStateActionPMF P (ρ.bind fun s₀ ↦ (π s₀).bind fun a₀ ↦ P s₀ a₀) π m =
      stepStateActionPMF P ρ π (m + 1) := by
  induction m with
  | zero =>
    rw [stepStateActionPMF_succ, stepStateActionPMF_zero, stepStateActionPMF_zero]
    simp_rw [PMF.bind_bind, PMF.bind_map]
    rfl
  | succ m ih => rw [stepStateActionPMF_succ, ih, ← stepStateActionPMF_succ]

/-- Coordinate marginal identity: the $k$-th coordinate of `trajectoryPMF P ρ π H` has law
`stepStateActionPMF P ρ π k.1`. -/
theorem map_eval_trajectoryPMF (P : S → A → PMF S) (ρ : PMF S) (π : S → PMF A) (H : ℕ)
    (k : Fin H) :
    (trajectoryPMF P ρ π H).map (fun τ ↦ τ k) = stepStateActionPMF P ρ π k.val := by
  induction H generalizing ρ with
  | zero => exact Fin.elim0 k
  | succ H ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · simp only [Fin.val_zero, trajectoryPMF_def, trajectoryFromStatePMF_succ, PMF.map_bind,
        PMF.map_comp]
      have hcons : ∀ (s₀ : S) (a₀ : A),
          ((fun τ : Fin (H + 1) → S × A ↦ τ 0) ∘ Fin.cons (s₀, a₀)) =
            fun _ : Fin H → S × A ↦ (s₀, a₀) := fun _ _ ↦ rfl
      simp_rw [hcons, pmf_map_const, pmf_bind_const]
      rfl
    · simp only [Fin.val_succ, trajectoryPMF_def, trajectoryFromStatePMF_succ, PMF.map_bind,
        PMF.map_comp]
      have hcons : ∀ (s₀ : S) (a₀ : A),
          ((fun τ : Fin (H + 1) → S × A ↦ τ j.succ) ∘ Fin.cons (s₀, a₀)) =
            fun τ' : Fin H → S × A ↦ τ' j := fun _ _ ↦ rfl
      simp_rw [hcons]
      let ρ₁ : PMF S := ρ.bind fun s₀ ↦ (π s₀).bind fun a₀ ↦ P s₀ a₀
      have hbind : (ρ.bind fun s₀ ↦ (π s₀).bind fun a₀ ↦ (P s₀ a₀).bind fun s₁ ↦
            (trajectoryFromStatePMF P π H s₁).map (fun τ' ↦ τ' j)) =
          (trajectoryPMF P ρ₁ π H).map (fun τ' ↦ τ' j) := by
        simp only [ρ₁, trajectoryPMF_def, PMF.map_bind, PMF.bind_bind]
      rw [hbind, ih ρ₁ j, stepStateActionPMF_bind_next]

end TrajectoryDefs

section TrajectoryExpectationAndSeries
variable {S A E : Type*} [Fintype S] [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma sum_toReal_pure_smul {α : Type*} [Fintype α] (a₀ : α) (g : α → E) :
    ∑ a : α, ((PMF.pure a₀) a).toReal • g a = g a₀ := by
  classical simp [PMF.pure_apply, apply_ite ENNReal.toReal]

private lemma sum_toReal_map_smul {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (f : α → β)
    (g : β → E) :
    ∑ y : β, ((p.map f) y).toReal • g y = ∑ x : α, (p x).toReal • g (f x) := by
  classical
  have hterm : ∀ y : β, ((p.map f) y).toReal = ∑ x : α, if y = f x then (p x).toReal else 0 :=
    fun y ↦ by
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
      · exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
      · intro x _; split_ifs
        · exact PMF.apply_ne_top p x
        · exact ENNReal.zero_ne_top
  simp_rw [hterm, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [ite_smul]

private lemma sum_toReal_bind_smul {α β : Type*} [Fintype α] [Fintype β] (p : PMF α)
    (q : α → PMF β) (g : β → E) :
    ∑ y : β, ((p.bind q) y).toReal • g y =
      ∑ x : α, (p x).toReal • ∑ y : β, (q x y).toReal • g y := by
  have hterm : ∀ y : β, ((p.bind q) y).toReal = ∑ x : α, (p x).toReal * (q x y).toReal :=
    fun y ↦ by
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
      · exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
      · exact fun x _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top p x) (PMF.apply_ne_top (q x) y)
  simp_rw [hterm, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.smul_sum.symm

private lemma sum_trajectoryFromStatePMF_succ_smul (P : S → A → PMF S) (π : S → PMF A)
    (H : ℕ) (s₀ : S) (g : (Fin (H + 1) → S × A) → E) :
    ∑ τ : Fin (H + 1) → S × A, (trajectoryFromStatePMF P π (H + 1) s₀ τ).toReal • g τ =
      ∑ a₀ : A, (π s₀ a₀).toReal • ∑ s₁ : S, (P s₀ a₀ s₁).toReal •
        ∑ τ' : Fin H → S × A, (trajectoryFromStatePMF P π H s₁ τ').toReal •
          g (@Fin.cons H (fun _ ↦ S × A) (s₀, a₀) τ') := by
  rw [trajectoryFromStatePMF_succ, sum_toReal_bind_smul (E := E) (π s₀) _ g]
  refine Finset.sum_congr rfl fun a₀ _ ↦ congr_arg ((π s₀ a₀).toReal • ·) ?_
  rw [sum_toReal_bind_smul (E := E) (P s₀ a₀) _ g]
  refine Finset.sum_congr rfl fun s₁ _ ↦ congr_arg ((P s₀ a₀ s₁).toReal • ·) ?_
  exact sum_toReal_map_smul (E := E) (trajectoryFromStatePMF P π H s₁)
    (@Fin.cons H (fun _ ↦ S × A) (s₀, a₀)) g

private lemma fin_cons_last {α : Type*} (m : ℕ) (x : α) (τ' : Fin (m + 1) → α) :
    @Fin.cons (m + 1) (fun _ ↦ α) x τ' (Fin.last (m + 1)) = τ' (Fin.last m) := by
  have h : Fin.last (m + 1) = (Fin.last m).succ := by ext; rfl
  rw [h, Fin.cons_succ]

/-- Expectation of a discounted trajectory observable $\sum_{k=0}^{H-1} \gamma^k \varphi(\tau_k)$
under `trajectoryPMF` equals the sum of discounted step-marginal expectations. -/
theorem sum_trajectoryPMF_discounted_smul (P : S → A → PMF S) (ρ : PMF S) (π : S → PMF A)
    (γ : ℝ) (H : ℕ) (φ : S × A → E) :
    ∑ τ : Fin H → S × A, (trajectoryPMF P ρ π H τ).toReal •
        ∑ k : Fin H, (γ ^ (k : ℕ)) • φ (τ k) =
      ∑ k ∈ Finset.range H, (γ ^ k) •
        ∑ sa : S × A, (stepStateActionPMF P ρ π k sa).toReal • φ sa := by
  have hlhs : (∑ τ : Fin H → S × A, (trajectoryPMF P ρ π H τ).toReal •
        ∑ k : Fin H, (γ ^ (k : ℕ)) • φ (τ k)) =
      ∑ k : Fin H, ∑ τ : Fin H → S × A,
        (trajectoryPMF P ρ π H τ).toReal • ((γ ^ (k : ℕ)) • φ (τ k)) := by
    simp_rw [Finset.smul_sum]; exact Finset.sum_comm
  rw [hlhs]
  have hstep : ∀ k : Fin H,
      (∑ τ : Fin H → S × A, (trajectoryPMF P ρ π H τ).toReal • ((γ ^ (k : ℕ)) • φ (τ k))) =
        (γ ^ (k : ℕ)) • ∑ sa : S × A, (stepStateActionPMF P ρ π k.val sa).toReal • φ sa :=
    fun k ↦ by
      simp_rw [smul_comm _ (γ ^ (k : ℕ)), ← Finset.smul_sum]
      rw [← sum_toReal_map_smul (trajectoryPMF P ρ π H) (fun τ ↦ τ k) φ, map_eval_trajectoryPMF]
  simp_rw [hstep]
  exact Fin.sum_univ_eq_sum_range
    (fun k ↦ (γ ^ k) • ∑ sa : S × A, (stepStateActionPMF P ρ π k sa).toReal • φ sa) H

private lemma stepStateActionPMF_factor {S' : Type*} [Finite S'] (P : S' → A → PMF S')
    (ρ : PMF S') (π : S' → PMF A) (k : ℕ) (s : S') (a : A) :
    (stepStateActionPMF P ρ π k (s, a)).toReal =
      (∑ b : A, (stepStateActionPMF P ρ π k (s, b)).toReal) * (π s a).toReal := by
  cases nonempty_fintype S'
  cases k with
  | zero =>
    simp only [toReal_stepStateActionPMF_zero, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  | succ k =>
    simp only [toReal_stepStateActionPMF_succ]
    have hsum : ∑ b : A, ∑ sa : S' × A, (stepStateActionPMF P ρ π k sa).toReal *
          (P sa.1 sa.2 s).toReal * (π s b).toReal =
        ∑ sa : S' × A, (stepStateActionPMF P ρ π k sa).toReal * (P sa.1 sa.2 s).toReal := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
    rw [hsum, Finset.sum_mul]

/-- Infinite-series representation of `policyOccupancyFlow`:
$\sum_{k=0}^\infty \gamma^k \mathbb{P}_\pi(S_k = s, A_k = a) = \nu_\pi(s, a)$. -/
theorem hasSum_pow_mul_stepStateActionPMF (P : S → A → PMF S) (ρ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) (sa : S × A) :
    HasSum (fun k : ℕ ↦ γ ^ k * (stepStateActionPMF P ρ π k sa).toReal)
      (policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π sa) := by
  have hsum := fun sa' : S × A ↦ summable_pow_mul_stepStateActionPMF P ρ π hγ₀ hγ₁ sa'
  let νInf : S × A → ℝ := fun sa' ↦ ∑' k : ℕ, γ ^ k * (stepStateActionPMF P ρ π k sa').toReal
  let ρInf : S → ℝ := fun s ↦ ∑ b : A, νInf (s, b)
  have hνfactor : ∀ s a, νInf (s, a) = ρInf s * (π s a).toReal := fun s a ↦ by
    have h1 : νInf (s, a) = ∑' k : ℕ,
        (∑ b : A, γ ^ k * (stepStateActionPMF P ρ π k (s, b)).toReal) * (π s a).toReal :=
      tsum_congr fun k ↦ by rw [← Finset.mul_sum, mul_assoc, ← stepStateActionPMF_factor P ρ π k]
    rw [h1, tsum_mul_right]
    congr 1
    exact Summable.tsum_finsetSum (s := Finset.univ) (fun b _ ↦ hsum (s, b))
  have hfixed : occupancyAdjointOp P γ (fun s ↦ (ρ s).toReal) π ρInf = ρInf := by
    ext s'
    have hsplit : ∀ b : A, νInf (s', b) = (stepStateActionPMF P ρ π 0 (s', b)).toReal +
        ∑' k : ℕ, γ ^ (k + 1) * (stepStateActionPMF P ρ π (k + 1) (s', b)).toReal :=
      fun b ↦ by simpa only [pow_zero, one_mul] using (hsum (s', b)).tsum_eq_zero_add
    have hsum_b : ρInf s' = (ρ s').toReal +
        ∑ b : A, ∑' k : ℕ, γ ^ (k + 1) * (stepStateActionPMF P ρ π (k + 1) (s', b)).toReal := by
      simp only [ρInf]
      rw [Finset.sum_congr rfl fun b _ ↦ hsplit b, Finset.sum_add_distrib]
      simp only [toReal_stepStateActionPMF_zero, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
    have htail : ∑ b : A, ∑' k : ℕ,
          γ ^ (k + 1) * (stepStateActionPMF P ρ π (k + 1) (s', b)).toReal =
        γ * ∑ s : S, ∑ a : A, ρInf s * (π s a).toReal * (P s a s').toReal := by
      have hterm : ∀ b : A, (∑' k : ℕ,
            γ ^ (k + 1) * (stepStateActionPMF P ρ π (k + 1) (s', b)).toReal) =
          (γ * (π s' b).toReal) * ∑ sa' : S × A, νInf sa' * (P sa'.1 sa'.2 s').toReal :=
        fun b ↦ by
        have hcongr : (fun k : ℕ ↦
              γ ^ (k + 1) * (stepStateActionPMF P ρ π (k + 1) (s', b)).toReal) =
            fun k : ℕ ↦ (γ * (π s' b).toReal) *
              ∑ sa' : S × A, (γ ^ k * (stepStateActionPMF P ρ π k sa').toReal) *
                (P sa'.1 sa'.2 s').toReal := by
          ext k; rw [toReal_stepStateActionPMF_succ, pow_succ, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hcongr, tsum_mul_left]; congr 1
        rw [Summable.tsum_finsetSum (s := Finset.univ) (fun sa' _ ↦ (hsum sa').mul_right _)]
        exact Finset.sum_congr rfl fun _ _ ↦ tsum_mul_right
      simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one,
        Fintype.sum_prod_type]
      exact congr_arg _ (Finset.sum_congr rfl fun s _ ↦
        Finset.sum_congr rfl fun a _ ↦ by rw [hνfactor s a])
    rw [occupancyAdjointOp_apply, hsum_b, htail]
  have hρeq : ρInf = stateOccupancy P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π :=
    stateOccupancy_unique P hγ₀ hγ₁ _ π hfixed
  have hνeq : νInf sa = policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π sa := by
    rw [policyOccupancyFlow_apply, ← hρeq, ← hνfactor sa.1 sa.2]
  exact hνeq ▸ (hsum sa).hasSum

/-- Exact $\ell_1$ finite-horizon truncation identity
$\sum_{s, a} |\sum_{k=0}^{H-1} \gamma^k \mathbb{P}_k(s, a) - \nu_\pi(s, a)| =
\gamma^H / (1 - \gamma)$. -/
theorem sum_abs_range_stepStateActionPMF_sub_policyOccupancyFlow_eq (P : S → A → PMF S)
    (ρ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (H : ℕ) :
    ∑ sa : S × A,
      |(∑ k ∈ Finset.range H, γ ^ k * (stepStateActionPMF P ρ π k sa).toReal) -
        policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π sa| =
      γ ^ H / (1 - γ) := by
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ₁).ne'
  have hle : ∀ sa : S × A,
      ∑ k ∈ Finset.range H, γ ^ k * (stepStateActionPMF P ρ π k sa).toReal ≤
        policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π sa := fun sa ↦ by
    have hs := hasSum_pow_mul_stepStateActionPMF P ρ hγ₀ hγ₁ π sa
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum (Finset.range H) fun k _ ↦
      mul_nonneg (pow_nonneg hγ₀ k) ENNReal.toReal_nonneg
  have habs : ∀ sa : S × A,
      |(∑ k ∈ Finset.range H, γ ^ k * (stepStateActionPMF P ρ π k sa).toReal) -
          policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π sa| =
        policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π sa -
          ∑ k ∈ Finset.range H, γ ^ k * (stepStateActionPMF P ρ π k sa).toReal :=
    fun sa ↦ by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hle sa))]
  simp_rw [habs]; rw [Finset.sum_sub_distrib]
  have hflow_inst : IsBellmanOccupancyFlow P γ (fun s : S ↦ (ρ s).toReal)
      (policyOccupancyFlow P hγ₀ hγ₁ (fun s : S ↦ (ρ s).toReal) π) :=
    isBellmanOccupancyFlow_policyOccupancyFlow P hγ₀ hγ₁ (fun _ ↦ ENNReal.toReal_nonneg) π
  have htot_ν : ∑ sa : S × A, policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π sa =
      1 / (1 - γ) := by
    have hflow := hflow_inst.one_sub_mul_sum_eq
    rw [PMF.sum_toReal_eq_one, ← Fintype.sum_prod_type] at hflow
    exact eq_div_of_mul_eq h1γ (by linarith)
  have htot_H : ∑ sa : S × A,
      ∑ k ∈ Finset.range H, γ ^ k * (stepStateActionPMF P ρ π k sa).toReal =
        (1 - γ ^ H) / (1 - γ) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
    rw [geom_sum_eq hγ₁.ne]
    have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ₁.ne
    field_simp [h1γ, hγ1]; ring
  rw [htot_ν, htot_H]; ring

/-- Finite-horizon $\ell_1$ truncation bound
$\sum_{s, a} |\sum_{k=0}^{H-1} \gamma^k \mathbb{P}_k(s, a) - \nu_\pi(s, a)| \le
\gamma^H / (1 - \gamma)$. -/
theorem sum_abs_range_stepStateActionPMF_sub_policyOccupancyFlow_le (P : S → A → PMF S)
    (ρ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (H : ℕ) :
    ∑ sa : S × A,
      |(∑ k ∈ Finset.range H, γ ^ k * (stepStateActionPMF P ρ π k sa).toReal) -
        policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π sa| ≤
      γ ^ H / (1 - γ) :=
  (sum_abs_range_stepStateActionPMF_sub_policyOccupancyFlow_eq P ρ hγ₀ hγ₁ π H).le

/-- Norm truncation bound between finite-horizon discounted trajectory expectations and the
stationary discounted occupancy integral of a bounded Banach-valued observable $\varphi$. -/
theorem norm_sum_trajectoryPMF_sub_sum_policyOccupancyFlow_le (P : S → A → PMF S) (ρ : PMF S)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (H : ℕ) {φ : S × A → E} {M : ℝ}
    (hφ : ∀ sa, ‖φ sa‖ ≤ M) :
    ‖(∑ τ : Fin H → S × A, (trajectoryPMF P ρ π H τ).toReal •
        ∑ k : Fin H, (γ ^ (k : ℕ)) • φ (τ k)) -
      ∑ sa : S × A, policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π sa • φ sa‖ ≤
      M * γ ^ H / (1 - γ) := by
  rw [sum_trajectoryPMF_discounted_smul]
  have hrearr : (∑ k ∈ Finset.range H, (γ ^ k) •
        ∑ sa : S × A, (stepStateActionPMF P ρ π k sa).toReal • φ sa) =
      ∑ sa : S × A,
        (∑ k ∈ Finset.range H, γ ^ k * (stepStateActionPMF P ρ π k sa).toReal) • φ sa := by
    simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_smul.symm
  rw [hrearr, ← Finset.sum_sub_distrib]; simp_rw [← sub_smul]
  calc
    ‖∑ sa : S × A,
        ((∑ k ∈ Finset.range H, γ ^ k * (stepStateActionPMF P ρ π k sa).toReal) -
          policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π sa) • φ sa‖
      ≤ ∑ sa : S × A,
          |(∑ k ∈ Finset.range H, γ ^ k * (stepStateActionPMF P ρ π k sa).toReal) -
            policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π sa| * M := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun sa _ ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hφ sa) (abs_nonneg _)
    _ = M * γ ^ H / (1 - γ) := by
        rw [← Finset.sum_mul,
          sum_abs_range_stepStateActionPMF_sub_policyOccupancyFlow_eq P ρ hγ₀ hγ₁ π H]
        ring

private def stepActionReward (P : S → A → PMF S) (r : S → A → ℝ) (π : S → PMF A) :
    ℕ → S → A → ℝ
  | 0, s, a => r s a
  | m + 1, s, a =>
      ∑ s' : S, (P s a s').toReal * ∑ a' : A, (π s' a').toReal * stepActionReward P r π m s' a'

private lemma stepReward_fromState_eq (P : S → A → PMF S) (r : S → A → ℝ) (π : S → PMF A) :
    ∀ (m : ℕ) (s₀ : S),
      ∑ τ : Fin (m + 1) → S × A, (trajectoryFromStatePMF P π (m + 1) s₀ τ).toReal *
        r (τ (Fin.last m)).1 (τ (Fin.last m)).2 =
      ∑ a₀ : A, (π s₀ a₀).toReal * stepActionReward P r π m s₀ a₀
  | 0, s₀ => by
    have h := sum_trajectoryFromStatePMF_succ_smul (E := ℝ) P π 0 s₀
      (fun τ ↦ r (τ (Fin.last 0)).1 (τ (Fin.last 0)).2)
    simp only [smul_eq_mul, trajectoryFromStatePMF_zero] at h
    rw [h]
    refine Finset.sum_congr rfl fun a₀ _ ↦ congr_arg ((π s₀ a₀).toReal * ·) ?_
    have hp : ∑ τ' : Fin 0 → S × A,
        ((PMF.pure (Fin.elim0 : Fin 0 → S × A)) τ').toReal *
          r (@Fin.cons 0 (fun _ ↦ S × A) (s₀, a₀) τ' (Fin.last 0)).1
            (@Fin.cons 0 (fun _ ↦ S × A) (s₀, a₀) τ' (Fin.last 0)).2 = r s₀ a₀ := by
      have hm := sum_toReal_pure_smul (E := ℝ) (Fin.elim0 : Fin 0 → S × A)
        (fun τ' ↦ r (@Fin.cons 0 (fun _ ↦ S × A) (s₀, a₀) τ' (Fin.last 0)).1
          (@Fin.cons 0 (fun _ ↦ S × A) (s₀, a₀) τ' (Fin.last 0)).2)
      simp only [smul_eq_mul] at hm
      exact hm.trans rfl
    simp_rw [hp]
    rw [← Finset.sum_mul, PMF.sum_toReal_eq_one (P s₀ a₀), one_mul, stepActionReward]
  | m + 1, s₀ => by
    have h := sum_trajectoryFromStatePMF_succ_smul (E := ℝ) P π (m + 1) s₀
      (fun τ ↦ r (τ (Fin.last (m + 1))).1 (τ (Fin.last (m + 1))).2)
    simp only [smul_eq_mul, fin_cons_last] at h
    rw [h]
    refine Finset.sum_congr rfl fun a₀ _ ↦ congr_arg ((π s₀ a₀).toReal * ·) ?_
    rw [stepActionReward]
    exact Finset.sum_congr rfl fun s₁ _ ↦
      congr_arg ((P s₀ a₀ s₁).toReal * ·) (stepReward_fromState_eq P r π m s₁)

private lemma sum_trajectoryPMF_reward_smul_score_at (P : S → A → PMF S) (r : S → A → ℝ)
    (π : S → PMF A) (score : S → A → E) :
    ∀ (k : ℕ) (ρ : PMF S) (j : Fin (k + 1)),
      ∑ τ : Fin (k + 1) → S × A, (trajectoryPMF P ρ π (k + 1) τ).toReal •
        (r (τ (Fin.last k)).1 (τ (Fin.last k)).2 • score (τ j).1 (τ j).2) =
      ∑ sa : S × A,
        ((stepStateActionPMF P ρ π j.val sa).toReal * stepActionReward P r π (k -
          j.val) sa.1 sa.2) •
          score sa.1 sa.2
  | 0, ρ, j => by
    rcases Fin.eq_zero j with rfl
    simp only [Fin.val_zero, Nat.sub_zero, toReal_stepStateActionPMF_zero, Fintype.sum_prod_type]
    rw [trajectoryPMF_def, sum_toReal_bind_smul (E := E) ρ _ _]
    refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
    rw [sum_trajectoryFromStatePMF_succ_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
    have hp : ∀ s₁ : S, ∑ τ' : Fin 0 → S × A,
        (trajectoryFromStatePMF P π 0 s₁ τ').toReal •
          (r (@Fin.cons 0 (fun _ ↦ S × A) (s₀, a₀) τ' (Fin.last 0)).1
            (@Fin.cons 0 (fun _ ↦ S × A) (s₀, a₀) τ' (Fin.last 0)).2 •
            score (@Fin.cons 0 (fun _ ↦ S × A) (s₀, a₀) τ' 0).1
              (@Fin.cons 0 (fun _ ↦ S × A) (s₀, a₀) τ' 0).2) =
        r s₀ a₀ • score s₀ a₀ := fun s₁ ↦ by
      rw [trajectoryFromStatePMF_zero, sum_toReal_pure_smul]; rfl
    simp_rw [hp, ← Finset.sum_smul, PMF.sum_toReal_eq_one (P s₀ a₀), one_smul, stepActionReward,
      smul_smul, mul_assoc]
  | k + 1, ρ, j => by
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp only [Fin.val_zero, Nat.sub_zero, toReal_stepStateActionPMF_zero,
        Fintype.sum_prod_type]
      rw [trajectoryPMF_def, sum_toReal_bind_smul (E := E) ρ _ _]
      refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
      rw [sum_trajectoryFromStatePMF_succ_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
      have hinner : ∀ s₁ : S,
          ∑ τ' : Fin (k + 1) → S × A, (trajectoryFromStatePMF P π (k + 1) s₁ τ').toReal •
            (r (@Fin.cons (k + 1) (fun _ ↦ S × A) (s₀, a₀) τ' (Fin.last (k + 1))).1
              (@Fin.cons (k + 1) (fun _ ↦ S × A) (s₀, a₀) τ' (Fin.last (k + 1))).2 •
              score (@Fin.cons (k + 1) (fun _ ↦ S × A) (s₀, a₀) τ' 0).1
                (@Fin.cons (k + 1) (fun _ ↦ S × A) (s₀, a₀) τ' 0).2) =
          (∑ a₁ : A, (π s₁ a₁).toReal * stepActionReward P r π k s₁ a₁) • score s₀ a₀ :=
        fun s₁ ↦ by
          simp only [fin_cons_last, Fin.cons_zero, smul_smul, ← Finset.sum_smul]
          rw [stepReward_fromState_eq P r π k s₁]
      simp_rw [hinner, smul_smul, ← Finset.sum_smul, stepActionReward]
      rw [smul_smul]
    · let ρ₁ : PMF S := ρ.bind fun s₀ ↦ (π s₀).bind fun a₀ ↦ P s₀ a₀
      have hshift : ∑ τ : Fin (k + 2) → S × A, (trajectoryPMF P ρ π (k + 2) τ).toReal •
            (r (τ (Fin.last (k + 1))).1 (τ (Fin.last (k + 1))).2 •
              score (τ j'.succ).1 (τ j'.succ).2) =
          ∑ τ' : Fin (k + 1) → S × A, (trajectoryPMF P ρ₁ π (k + 1) τ').toReal •
            (r (τ' (Fin.last k)).1 (τ' (Fin.last k)).2 • score (τ' j').1 (τ' j').2) := by
        rw [trajectoryPMF_def, trajectoryPMF_def]
        simp only [ρ₁, PMF.bind_bind]
        rw [sum_toReal_bind_smul (E := E) ρ _ _, sum_toReal_bind_smul (E := E) ρ _ _]
        refine Finset.sum_congr rfl fun s₀ _ ↦ congr_arg ((ρ s₀).toReal • ·) ?_
        rw [sum_trajectoryFromStatePMF_succ_smul, sum_toReal_bind_smul (E := E) (π s₀) _ _]
        refine Finset.sum_congr rfl fun a₀ _ ↦ congr_arg ((π s₀ a₀).toReal • ·) ?_
        rw [sum_toReal_bind_smul (E := E) (P s₀ a₀) _ _]
        refine Finset.sum_congr rfl fun s₁ _ ↦ congr_arg ((P s₀ a₀ s₁).toReal • ·) ?_
        exact Finset.sum_congr rfl fun _ _ ↦ by simp only [fin_cons_last, Fin.cons_succ]
      rw [hshift, sum_trajectoryPMF_reward_smul_score_at P r π score k ρ₁ j']
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [stepStateActionPMF_bind_next, Fin.val_succ, Nat.succ_sub_succ_eq_sub]

private lemma abs_stepActionReward_le (P : S → A → PMF S) (r : S → A → ℝ) (π : S → PMF A)
    {M : ℝ} (hr : ∀ s a, |r s a| ≤ M) :
    ∀ (m : ℕ) (s : S) (a : A), |stepActionReward P r π m s a| ≤ M
  | 0, s, a => hr s a
  | m + 1, s, a => by
    rw [stepActionReward]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun s' _ ↦ ?_).trans_eq
      (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one (P s a), one_mul]))
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun a' _ ↦ ?_).trans_eq
        (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one (π s'), one_mul]))) ENNReal.toReal_nonneg
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left
      (abs_stepActionReward_le P r π hr m s' a') ENNReal.toReal_nonneg

private lemma summable_norm_pow_mul_stepActionReward (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (s : S) (a : A) :
    Summable (fun m : ℕ ↦ ‖γ ^ m * stepActionReward P r π m s a‖) := by
  let M : ℝ := ∑ s' : S, ∑ a' : A, |r s' a'|
  have hr : ∀ s' a', |r s' a'| ≤ M := fun s' a' ↦
    (Finset.single_le_sum (fun b _ ↦ abs_nonneg (r s' b)) (Finset.mem_univ a')).trans
      (Finset.single_le_sum (fun x _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg (r x b))
        (Finset.mem_univ s'))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right M)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ m)]
  exact mul_le_mul_of_nonneg_left (abs_stepActionReward_le P r π hr m s a) (pow_nonneg hγ₀ m)

private lemma hasSum_pow_mul_stepActionReward (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (s : S) (a : A) :
    HasSum (fun m : ℕ ↦ γ ^ m * stepActionReward P r π m s a)
      (randPolicyQValue P r hγ₀ hγ₁ π (s, a)) := by
  have hsum : ∀ s' a', Summable (fun m : ℕ ↦ γ ^ m * stepActionReward P r π m s' a') :=
    fun s' a' ↦ (summable_norm_pow_mul_stepActionReward P r hγ₀ hγ₁ π s' a').of_norm
  let qInf : S → A → ℝ := fun s' a' ↦ ∑' m : ℕ, γ ^ m * stepActionReward P r π m s' a'
  let vInf : S → ℝ := fun s' ↦ ∑ a' : A, (π s' a').toReal * qInf s' a'
  have hbell_q : ∀ s' a', qInf s' a' = bellmanActionVal P r γ vInf s' a' := fun s' a' ↦ by
    have hsplit : qInf s' a' = r s' a' +
        ∑' m : ℕ, γ ^ (m + 1) * stepActionReward P r π (m + 1) s' a' := by
      simpa only [pow_zero, one_mul, stepActionReward] using (hsum s' a').tsum_eq_zero_add
    rw [hsplit, bellmanActionVal_def]; congr 1
    have hcongr : (fun m : ℕ ↦ γ ^ (m + 1) * stepActionReward P r π (m + 1) s' a') =
        fun m : ℕ ↦ γ * ∑ x : S, (P s' a' x).toReal *
          ∑ b : A, (π x b).toReal * (γ ^ m * stepActionReward P r π m x b) := by
      ext m; rw [stepActionReward, pow_succ, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hcongr, tsum_mul_left]; congr 1
    have hs_inner : ∀ x : S, Summable (fun m : ℕ ↦
        (P s' a' x).toReal * ∑ b : A, (π x b).toReal * (γ ^ m * stepActionReward P r π m x b)) :=
      fun x ↦ (summable_sum fun b _ ↦ (hsum x b).mul_left _).mul_left _
    rw [Summable.tsum_finsetSum (s := Finset.univ) fun x _ ↦ hs_inner x]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [tsum_mul_left]; congr 1
    rw [Summable.tsum_finsetSum (s := Finset.univ) fun b _ ↦ (hsum x b).mul_left _]
    exact Finset.sum_congr rfl fun _ _ ↦ tsum_mul_left
  have hvfixed : randPolicyBellmanOp P r γ π vInf = vInf := by
    ext s'; simp only [randPolicyBellmanOp_apply, ← hbell_q, vInf]
  have hveq : vInf = randPolicyValue P r hγ₀ hγ₁ π :=
    randPolicyValue_unique P r hγ₀ hγ₁ π hvfixed
  have hqeq : qInf s a = randPolicyQValue P r hγ₀ hγ₁ π (s, a) := by
    rw [hbell_q, hveq, randPolicyQValue_eq_bellmanActionVal]
  exact hqeq ▸ (hsum s a).hasSum

/-- Causal cumulative-score REINFORCE series identity: for any score function
`score : S → A → E`, the discounted sum of prefix-score reward expectations converges to
$\sum_{s, a} (\nu_\pi(s, a)\,Q^\pi(s, a)) \bullet \mathrm{score}(s, a)$. -/
theorem hasSum_pow_smul_trajectoryPMF_reward_sum_score (P : S → A → PMF S) (r : S → A → ℝ)
    (ρ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (score : S → A → E) :
    HasSum
      (fun k : ℕ ↦ γ ^ k • ∑ τ : Fin (k + 1) → S × A,
        (trajectoryPMF P ρ π (k + 1) τ).toReal •
          (r (τ (Fin.last k)).1 (τ (Fin.last k)).2 • ∑ j : Fin (k + 1), score (τ j).1 (τ j).2))
      (∑ sa : S × A,
        (policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π sa *
          randPolicyQValue P r hγ₀ hγ₁ π sa) • score sa.1 sa.2) := by
  have hterm : ∀ k : ℕ,
      (γ ^ k • ∑ τ : Fin (k + 1) → S × A,
        (trajectoryPMF P ρ π (k + 1) τ).toReal •
          (r (τ (Fin.last k)).1 (τ (Fin.last k)).2 • ∑ j : Fin (k + 1), score (τ j).1 (τ j).2)) =
      ∑ sa : S × A,
        (∑ j ∈ Finset.range (k + 1),
          (γ ^ j * (stepStateActionPMF P ρ π j sa).toReal) *
            (γ ^ (k - j) * stepActionReward P r π (k - j) sa.1 sa.2)) • score sa.1 sa.2 :=
    fun k ↦ by
      have hswap : (∑ τ : Fin (k + 1) → S × A,
            (trajectoryPMF P ρ π (k + 1) τ).toReal •
              (r (τ (Fin.last k)).1 (τ (Fin.last k)).2 •
                ∑ j : Fin (k + 1), score (τ j).1 (τ j).2)) =
          ∑ j : Fin (k + 1), ∑ τ : Fin (k + 1) → S × A,
            (trajectoryPMF P ρ π (k + 1) τ).toReal •
              (r (τ (Fin.last k)).1 (τ (Fin.last k)).2 • score (τ j).1 (τ j).2) := by
        simp_rw [Finset.smul_sum]; exact Finset.sum_comm
      rw [hswap]; simp_rw [sum_trajectoryPMF_reward_smul_score_at P r π score k ρ]
      rw [Fin.sum_univ_eq_sum_range
        (fun j ↦ ∑ sa : S × A,
          ((stepStateActionPMF P ρ π j sa).toReal * stepActionReward P r π (k - j) sa.1 sa.2) •
            score sa.1 sa.2) (k + 1), Finset.smul_sum]
      simp_rw [Finset.smul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun sa _ ↦ ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [smul_smul]; congr 1
      have hjk : j + (k - j) = k :=
        Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      have hpow : γ ^ k = γ ^ j * γ ^ (k - j) := by rw [← pow_add, hjk]
      rw [hpow]; ring
  simp_rw [hterm]
  refine hasSum_sum fun sa _ ↦ ?_
  have hf_norm : Summable (fun j : ℕ ↦ ‖γ ^ j * (stepStateActionPMF P ρ π j sa).toReal‖) :=
    (summable_pow_mul_stepStateActionPMF P ρ π hγ₀ hγ₁ sa).congr fun j ↦
      (Real.norm_of_nonneg (mul_nonneg (pow_nonneg hγ₀ j) ENNReal.toReal_nonneg)).symm
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hf_norm
    (summable_norm_pow_mul_stepActionReward P r hγ₀ hγ₁ π sa.1 sa.2)
  rw [(hasSum_pow_mul_stepStateActionPMF P ρ hγ₀ hγ₁ π sa).tsum_eq,
    (hasSum_pow_mul_stepActionReward P r hγ₀ hγ₁ π sa.1 sa.2).tsum_eq] at hcauchy
  exact hcauchy.smul_const (score sa.1 sa.2)

/-- Baseline invariance of the policy-gradient inner product: subtracting any state-dependent
baseline $b \colon S \to \mathbb{R}$ from $Q^\pi(s, a)$ leaves the centered-score expectation
unchanged when $\sum_{a \in A} \pi(a \mid s) \bullet \mathrm{score}(s, a) = 0$. -/
theorem sum_policyOccupancyFlow_mul_sub_baseline_smul_score_eq (P : S → A → PMF S)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : S → ℝ) (π : S → PMF A)
    (b : S → ℝ) {score : S → A → E} (hscore : ∀ s, ∑ a : A, (π s a).toReal • score s a = 0) :
    ∑ s : S, ∑ a : A,
        (policyOccupancyFlow P hγ₀ hγ₁ μ π (s, a) *
          (randPolicyQValue P r hγ₀ hγ₁ π (s, a) - b s)) • score s a =
      ∑ s : S, ∑ a : A,
        (policyOccupancyFlow P hγ₀ hγ₁ μ π (s, a) * randPolicyQValue P r hγ₀ hγ₁ π (s, a)) •
          score s a := by
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hsub : ∀ a : A,
      (policyOccupancyFlow P hγ₀ hγ₁ μ π (s, a) *
        (randPolicyQValue P r hγ₀ hγ₁ π (s, a) - b s)) • score s a =
      (policyOccupancyFlow P hγ₀ hγ₁ μ π (s, a) *
        randPolicyQValue P r hγ₀ hγ₁ π (s, a)) • score s a -
        (stateOccupancy P hγ₀ hγ₁ μ π s * b s) • ((π s a).toReal • score s a) := fun a ↦ by
    rw [policyOccupancyFlow_apply, mul_sub, sub_smul, smul_smul]; congr 2; ring
  simp_rw [hsub]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hscore s, smul_zero, sub_zero]

/-- Baseline-subtracted cumulative-score REINFORCE series identity under centered scores
$\sum_{a \in A} \pi(a \mid s) \bullet \mathrm{score}(s, a) = 0$. -/
theorem hasSum_pow_smul_trajectoryPMF_reward_sum_score_sub_baseline (P : S → A → PMF S)
    (r : S → A → ℝ) (ρ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    (b : S → ℝ) {score : S → A → E} (hscore : ∀ s, ∑ a : A, (π s a).toReal • score s a = 0) :
    HasSum
      (fun k : ℕ ↦ γ ^ k • ∑ τ : Fin (k + 1) → S × A,
        (trajectoryPMF P ρ π (k + 1) τ).toReal •
          (r (τ (Fin.last k)).1 (τ (Fin.last k)).2 • ∑ j : Fin (k + 1), score (τ j).1 (τ j).2))
      (∑ sa : S × A,
        (policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π sa *
          (randPolicyQValue P r hγ₀ hγ₁ π sa - b sa.1)) • score sa.1 sa.2) := by
  rw [Fintype.sum_prod_type,
    sum_policyOccupancyFlow_mul_sub_baseline_smul_score_eq P r hγ₀ hγ₁ _ π b hscore]
  simpa only [Fintype.sum_prod_type] using
    hasSum_pow_smul_trajectoryPMF_reward_sum_score P r ρ hγ₀ hγ₁ π score

end TrajectoryExpectationAndSeries

/-! ### Occupancy $\ell_1$ Perturbation Bounds and Performance Difference Lemma -/

section OccupancyPerturbationAndPerformanceDiff
variable {S A : Type*} [Fintype S] [Fintype A]

/-- Total mass identity $\sum_{s \in S} \rho_\pi(s) = (\sum_{s \in S} \mu(s)) / (1 - \gamma)$ for
`stateOccupancy`. -/
theorem sum_stateOccupancy (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : S → ℝ) (π : S → PMF A) :
    ∑ s : S, stateOccupancy P hγ₀ hγ₁ μ π s = (∑ s : S, μ s) / (1 - γ) := by
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ₁).ne'
  have hsum : ∑ s' : S,
      (stateOccupancy P hγ₀ hγ₁ μ π s' -
        γ * ∑ s : S, ∑ a : A,
          stateOccupancy P hγ₀ hγ₁ μ π s * (π s a).toReal * (P s a s').toReal) =
      ∑ s' : S, μ s' :=
    Finset.sum_congr rfl fun s' _ ↦ stateOccupancy_flow_eq P hγ₀ hγ₁ μ π s'
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have htrans : ∑ s' : S, ∑ s : S, ∑ a : A,
        stateOccupancy P hγ₀ hγ₁ μ π s * (π s a).toReal * (P s a s').toReal =
      ∑ s : S, stateOccupancy P hγ₀ hγ₁ μ π s := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  rw [htrans] at hsum
  exact eq_div_of_mul_eq h1γ (by linarith)

/-- Total mass identity $\sum_{s, a} \nu_\pi(s, a) = (\sum_{s \in S} \mu(s)) / (1 - \gamma)$ for
`policyOccupancyFlow`. -/
theorem sum_policyOccupancyFlow (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : S → ℝ) (π : S → PMF A) :
    ∑ sa : S × A, policyOccupancyFlow P hγ₀ hγ₁ μ π sa = (∑ s : S, μ s) / (1 - γ) := by
  rw [Fintype.sum_prod_type]
  simp only [policyOccupancyFlow_apply, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  exact sum_stateOccupancy P hγ₀ hγ₁ μ π

private lemma sum_abs_occupancyAdjointOp_policy_sub_le (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (μ : S → ℝ) {π₁ π₂ : S → PMF A} {C : ℝ}
    (hπ : ∀ s, ∑ a : A, |(π₁ s a).toReal - (π₂ s a).toReal| ≤ C) {ρ : S → ℝ}
    (hρ : ∀ s, 0 ≤ ρ s) :
    ∑ s' : S, |occupancyAdjointOp P γ μ π₁ ρ s' - occupancyAdjointOp P γ μ π₂ ρ s'| ≤
      γ * C * ∑ s : S, ρ s := by
  have hpt : ∀ s' : S,
      |occupancyAdjointOp P γ μ π₁ ρ s' - occupancyAdjointOp P γ μ π₂ ρ s'| ≤
        γ * ∑ s : S, ∑ a : A,
          ρ s * |(π₁ s a).toReal - (π₂ s a).toReal| * (P s a s').toReal := fun s' ↦ by
    have hdiff : occupancyAdjointOp P γ μ π₁ ρ s' - occupancyAdjointOp P γ μ π₂ ρ s' =
        γ * ∑ s : S, ∑ a : A, ρ s * ((π₁ s a).toReal - (π₂ s a).toReal) * (P s a s').toReal := by
      simp only [occupancyAdjointOp_apply, add_sub_add_left_eq_sub, ← mul_sub,
        ← Finset.sum_sub_distrib]
      exact congr_arg _ (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [hdiff, abs_mul, abs_of_nonneg hγ₀]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _).trans_eq ?_)) hγ₀
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (hρ s), abs_of_nonneg ENNReal.toReal_nonneg]
  calc
    ∑ s' : S, |occupancyAdjointOp P γ μ π₁ ρ s' - occupancyAdjointOp P γ μ π₂ ρ s'|
      ≤ ∑ s' : S, γ * ∑ s : S, ∑ a : A,
          ρ s * |(π₁ s a).toReal - (π₂ s a).toReal| * (P s a s').toReal :=
        Finset.sum_le_sum fun s' _ ↦ hpt s'
    _ = γ * ∑ s : S, ρ s * ∑ a : A, |(π₁ s a).toReal - (π₂ s a).toReal| := by
        rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
    _ ≤ γ * ∑ s : S, ρ s * C :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hπ s) (hρ s)) hγ₀
    _ = γ * C * ∑ s : S, ρ s := by rw [← Finset.sum_mul]; ring

/-- $\ell_1$ perturbation bound for `stateOccupancy`: if $\mu \ge 0$ and
$\sum_{a \in A} |\pi_1(a \mid s) - \pi_2(a \mid s)| \le C$ for every $s \in S$, then
$\sum_{s \in S} |\rho_{\pi_1}(s) - \rho_{\pi_2}(s)| \le (\sum_s \mu(s))\,\gamma\,C /
(1 - \gamma)^2$. -/
theorem sum_abs_stateOccupancy_sub_le (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) {π₁ π₂ : S → PMF A} {C : ℝ}
    (hπ : ∀ s, ∑ a : A, |(π₁ s a).toReal - (π₂ s a).toReal| ≤ C) :
    ∑ s : S, |stateOccupancy P hγ₀ hγ₁ μ π₁ s - stateOccupancy P hγ₀ hγ₁ μ π₂ s| ≤
      (∑ s : S, μ s) * γ * C / (1 - γ) ^ 2 := by
  let ρ₁ := stateOccupancy P hγ₀ hγ₁ μ π₁
  let ρ₂ := stateOccupancy P hγ₀ hγ₁ μ π₂
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hsplit : ∑ s : S, |ρ₁ s - ρ₂ s| ≤
      (∑ s : S, |occupancyAdjointOp P γ μ π₁ ρ₁ s - occupancyAdjointOp P γ μ π₁ ρ₂ s|) +
        ∑ s : S, |occupancyAdjointOp P γ μ π₁ ρ₂ s - occupancyAdjointOp P γ μ π₂ ρ₂ s| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have h₁ : occupancyAdjointOp P γ μ π₁ ρ₁ s = ρ₁ s :=
      congr_fun (occupancyAdjointOp_stateOccupancy P hγ₀ hγ₁ μ π₁) s
    have h₂ : occupancyAdjointOp P γ μ π₂ ρ₂ s = ρ₂ s :=
      congr_fun (occupancyAdjointOp_stateOccupancy P hγ₀ hγ₁ μ π₂) s
    calc
      |ρ₁ s - ρ₂ s| = |occupancyAdjointOp P γ μ π₁ ρ₁ s - occupancyAdjointOp P γ μ π₂ ρ₂ s| := by
        rw [h₁, h₂]
      _ ≤ |occupancyAdjointOp P γ μ π₁ ρ₁ s - occupancyAdjointOp P γ μ π₁ ρ₂ s| +
            |occupancyAdjointOp P γ μ π₁ ρ₂ s - occupancyAdjointOp P γ μ π₂ ρ₂ s| :=
        abs_sub_le _ _ _
  have hstep1 := sum_abs_occupancyAdjointOp_sub_le P hγ₀ μ π₁ ρ₁ ρ₂
  have hstep2 := sum_abs_occupancyAdjointOp_policy_sub_le P hγ₀ μ hπ
    (stateOccupancy_nonneg P hγ₀ hγ₁ hμ π₂)
  have hmass : ∑ s : S, ρ₂ s = (∑ s : S, μ s) / (1 - γ) := sum_stateOccupancy P hγ₀ hγ₁ μ π₂
  rw [hmass] at hstep2
  have hlin : (1 - γ) * ∑ s : S, |ρ₁ s - ρ₂ s| ≤ γ * C * ((∑ s : S, μ s) / (1 - γ)) := by
    linarith
  rw [le_div_iff₀ (sq_pos_of_pos h1γ)]
  have hrhs : (∑ s : S, μ s) * γ * C =
      (1 - γ) * (γ * C * ((∑ s : S, μ s) / (1 - γ))) := by field_simp [h1γ.ne']
  nlinarith

/-- $\ell_1$ perturbation bound for `policyOccupancyFlow`: if $\mu \ge 0$ and
$\sum_{a \in A} |\pi_1(a \mid s) - \pi_2(a \mid s)| \le C$ for every $s \in S$, then
$\sum_{s, a} |\nu_{\pi_1}(s, a) - \nu_{\pi_2}(s, a)| \le (\sum_s \mu(s))\,C / (1 - \gamma)^2$. -/
theorem sum_abs_policyOccupancyFlow_sub_le (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) {π₁ π₂ : S → PMF A} {C : ℝ}
    (hπ : ∀ s, ∑ a : A, |(π₁ s a).toReal - (π₂ s a).toReal| ≤ C) :
    ∑ sa : S × A, |policyOccupancyFlow P hγ₀ hγ₁ μ π₁ sa -
        policyOccupancyFlow P hγ₀ hγ₁ μ π₂ sa| ≤
      (∑ s : S, μ s) * C / (1 - γ) ^ 2 := by
  let ρ₁ := stateOccupancy P hγ₀ hγ₁ μ π₁
  let ρ₂ := stateOccupancy P hγ₀ hγ₁ μ π₂
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hρ₂_nn := stateOccupancy_nonneg P hγ₀ hγ₁ hμ π₂
  rw [Fintype.sum_prod_type]
  calc
    ∑ s : S, ∑ a : A, |policyOccupancyFlow P hγ₀ hγ₁ μ π₁ (s, a) -
        policyOccupancyFlow P hγ₀ hγ₁ μ π₂ (s, a)|
      ≤ ∑ s : S, (|ρ₁ s - ρ₂ s| * ∑ a : A, (π₁ s a).toReal +
          ρ₂ s * ∑ a : A, |(π₁ s a).toReal - (π₂ s a).toReal|) := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have hdecomp : policyOccupancyFlow P hγ₀ hγ₁ μ π₁ (s, a) -
            policyOccupancyFlow P hγ₀ hγ₁ μ π₂ (s, a) =
            (ρ₁ s - ρ₂ s) * (π₁ s a).toReal + ρ₂ s * ((π₁ s a).toReal - (π₂ s a).toReal) := by
          simp only [policyOccupancyFlow_apply, ρ₁, ρ₂]; ring
        rw [hdecomp]; refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_mul, abs_of_nonneg (hρ₂_nn s)]
    _ ≤ (∑ s : S, |ρ₁ s - ρ₂ s|) + (∑ s : S, ρ₂ s) * C := by
        simp only [PMF.sum_toReal_eq_one, mul_one]
        rw [Finset.sum_add_distrib, Finset.sum_mul]
        exact add_le_add le_rfl
          (Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hπ s) (hρ₂_nn s))
    _ ≤ (∑ s : S, μ s) * γ * C / (1 - γ) ^ 2 + ((∑ s : S, μ s) / (1 - γ)) * C := by
        have h1 := sum_abs_stateOccupancy_sub_le P hγ₀ hγ₁ hμ hπ
        have h2 : ∑ s : S, ρ₂ s = (∑ s : S, μ s) / (1 - γ) := sum_stateOccupancy P hγ₀ hγ₁ μ π₂
        rw [h2]; linarith
    _ = (∑ s : S, μ s) * C / (1 - γ) ^ 2 := by field_simp [h1γ.ne']; ring

/-- Performance difference lemma: for any initial weight $\mu \colon S \to \mathbb{R}$ and
policies $\pi_1, \pi_2 \colon S \to \mathrm{PMF}\,A$,
$\sum_s \mu(s)\,(v^{\pi_1}(s) - v^{\pi_2}(s)) =
\sum_{s, a} \rho_{\pi_1}(s)\,(\pi_1(a \mid s) - \pi_2(a \mid s))\,Q^{\pi_2}(s, a)$. -/
theorem sum_mul_randPolicyValue_sub_eq (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : S → ℝ) (π₁ π₂ : S → PMF A) :
    ∑ s : S, μ s * (randPolicyValue P r hγ₀ hγ₁ π₁ s - randPolicyValue P r hγ₀ hγ₁ π₂ s) =
      ∑ s : S, ∑ a : A, stateOccupancy P hγ₀ hγ₁ μ π₁ s *
        ((π₁ s a).toReal - (π₂ s a).toReal) * randPolicyQValue P r hγ₀ hγ₁ π₂ (s, a) := by
  let ρ₁ := stateOccupancy P hγ₀ hγ₁ μ π₁
  let v₂ := randPolicyValue P r hγ₀ hγ₁ π₂
  have hv₁ : ∑ s : S, μ s * randPolicyValue P r hγ₀ hγ₁ π₁ s =
      ∑ s : S, ∑ a : A, ρ₁ s * (π₁ s a).toReal * r s a := by
    rw [← sum_policyOccupancyFlow_mul_reward P r hγ₀ hγ₁ μ π₁]
    simp only [policyOccupancyFlow_apply, ρ₁]
  have hv₂ : ∑ s' : S, μ s' * v₂ s' =
      ∑ s' : S, ρ₁ s' * v₂ s' -
        ∑ s : S, ∑ a : A, ρ₁ s * (π₁ s a).toReal *
          (γ * ∑ s' : S, (P s a s').toReal * v₂ s') := by
    have hμ_eq : ∀ s' : S,
        μ s' * v₂ s' = ρ₁ s' * v₂ s' -
          (γ * ∑ s : S, ∑ a : A, ρ₁ s * (π₁ s a).toReal * (P s a s').toReal) * v₂ s' :=
      fun s' ↦ by rw [← stateOccupancy_flow_eq P hγ₀ hγ₁ μ π₁ s', sub_mul]
    simp_rw [hμ_eq, Finset.sum_sub_distrib]; congr 1
    have hswap : ∑ s' : S,
          (γ * ∑ s : S, ∑ a : A, ρ₁ s * (π₁ s a).toReal * (P s a s').toReal) * v₂ s' =
        ∑ s : S, ∑ a : A, ∑ s' : S,
          γ * (ρ₁ s * (π₁ s a).toReal * (P s a s').toReal) * v₂ s' := by
      have h1 : ∀ s' : S,
          (γ * ∑ s : S, ∑ a : A, ρ₁ s * (π₁ s a).toReal * (P s a s').toReal) * v₂ s' =
          ∑ s : S, ∑ a : A, γ * (ρ₁ s * (π₁ s a).toReal * (P s a s').toReal) * v₂ s' :=
        fun s' ↦ by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
      simp_rw [h1]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, hv₁, hv₂, sub_sub_eq_add_sub, ← Finset.sum_add_distrib]
  have hcomb : ∑ s : S, (∑ a : A, ρ₁ s * (π₁ s a).toReal * r s a +
        ∑ a : A, ρ₁ s * (π₁ s a).toReal * (γ * ∑ s' : S, (P s a s').toReal * v₂ s')) =
      ∑ s : S, ∑ a : A, ρ₁ s * (π₁ s a).toReal * randPolicyQValue P r hγ₀ hγ₁ π₂ (s, a) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      dsimp only [v₂]; rw [← mul_add, ← bellmanActionVal_def, randPolicyQValue_eq_bellmanActionVal]
  have hv₂_q : ∑ s : S, ρ₁ s * v₂ s =
      ∑ s : S, ∑ a : A, ρ₁ s * (π₂ s a).toReal * randPolicyQValue P r hγ₀ hγ₁ π₂ (s, a) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only [v₂]
    rw [← sum_mul_randPolicyQValue P r hγ₀ hγ₁ π₂ s, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcomb, hv₂_q, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Advantage form of the performance difference lemma:
$\sum_s \mu(s)\,(v^{\pi_1}(s) - v^{\pi_2}(s)) =
\sum_{s, a} \nu_{\pi_1}(s, a)\,(Q^{\pi_2}(s, a) - v^{\pi_2}(s))$. -/
theorem sum_mul_randPolicyValue_sub_eq_advantage (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : S → ℝ) (π₁ π₂ : S → PMF A) :
    ∑ s : S, μ s * (randPolicyValue P r hγ₀ hγ₁ π₁ s - randPolicyValue P r hγ₀ hγ₁ π₂ s) =
      ∑ s : S, ∑ a : A, policyOccupancyFlow P hγ₀ hγ₁ μ π₁ (s, a) *
        (randPolicyQValue P r hγ₀ hγ₁ π₂ (s, a) - randPolicyValue P r hγ₀ hγ₁ π₂ s) := by
  rw [sum_mul_randPolicyValue_sub_eq]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [policyOccupancyFlow_apply, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ a : A, stateOccupancy P hγ₀ hγ₁ μ π₁ s * (π₁ s a).toReal *
        randPolicyValue P r hγ₀ hγ₁ π₂ s =
      ∑ a : A, stateOccupancy P hγ₀ hγ₁ μ π₁ s * (π₂ s a).toReal *
        randPolicyQValue P r hγ₀ hγ₁ π₂ (s, a) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one,
      ← sum_mul_randPolicyQValue P r hγ₀ hγ₁ π₂ s, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end OccupancyPerturbationAndPerformanceDiff

/-! ### Banach-Space Fréchet Policy Gradient Theorem -/

section PolicyGradientTheorem
variable {S A E : Type*} [Fintype S] [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Policy gradient theorem (value-function form): if each policy probability
$\theta' \mapsto (\pi_{\theta'}\, s\, a).\mathrm{toReal}$ has Fréchet derivative $d\pi(s, a)$ at
$\theta \in E$ and $\mu \ge 0$, then $\theta' \mapsto \sum_s \mu(s)\,v^{\pi_{\theta'}}(s)$ has
Fréchet derivative $\sum_{s, a} (\rho_{\pi_\theta}(s)\,Q^{\pi_\theta}(s, a)) \bullet d\pi(s, a)$
at $\theta$. -/
theorem hasFDerivAt_sum_mul_randPolicyValue (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) (π : E → S → PMF A)
    (dπ : S → A → E →L[ℝ] ℝ) (θ : E)
    (hdπ : ∀ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal) (dπ s a) θ) :
    HasFDerivAt (fun θ' ↦ ∑ s : S, μ s * randPolicyValue P r hγ₀ hγ₁ (π θ') s)
      (∑ s : S, ∑ a : A,
        (stateOccupancy P hγ₀ hγ₁ μ (π θ) s *
          randPolicyQValue P r hγ₀ hγ₁ (π θ) (s, a)) • dπ s a)
      θ := by
  let ρθ := stateOccupancy P hγ₀ hγ₁ μ (π θ)
  let Qθ : S → A → ℝ := fun s a ↦ randPolicyQValue P r hγ₀ hγ₁ (π θ) (s, a)
  let J : E → ℝ := fun θ' ↦ ∑ s : S, μ s * randPolicyValue P r hγ₀ hγ₁ (π θ') s
  let L : E → ℝ := fun θ' ↦ J θ +
    ∑ s : S, ∑ a : A, (ρθ s * Qθ s a) • ((π θ' s a).toReal - (π θ s a).toReal)
  let R : E → ℝ := fun θ' ↦
    ∑ s : S, ∑ a : A,
      (stateOccupancy P hγ₀ hγ₁ μ (π θ') s - ρθ s) *
        ((π θ' s a).toReal - (π θ s a).toReal) * Qθ s a
  have hJ_eq : J = L + R := by
    ext θ'
    have hpdl := sum_mul_randPolicyValue_sub_eq P r hγ₀ hγ₁ μ (π θ') (π θ)
    rw [Finset.sum_congr rfl fun s _ ↦ mul_sub _ _ _, Finset.sum_sub_distrib] at hpdl
    have hsplit : ∑ s : S, ∑ a : A,
          stateOccupancy P hγ₀ hγ₁ μ (π θ') s * ((π θ' s a).toReal - (π θ s a).toReal) * Qθ s a =
        (∑ s : S, ∑ a : A, (ρθ s * Qθ s a) • ((π θ' s a).toReal - (π θ s a).toReal)) + R θ' := by
      simp only [R, smul_eq_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    change J θ' - J θ = _ at hpdl
    rw [hsplit] at hpdl
    change J θ' = L θ' + R θ'
    dsimp only [L]
    linarith
  have hL : HasFDerivAt L (∑ s : S, ∑ a : A, (ρθ s * Qθ s a) • dπ s a) θ :=
    (HasFDerivAt.fun_sum fun s _ ↦ HasFDerivAt.fun_sum fun a _ ↦
      ((hdπ s a).sub_const (π θ s a).toReal).const_smul (ρθ s * Qθ s a)).const_add (J θ)
  have hR : HasFDerivAt R (0 : E →L[ℝ] ℝ) θ := by
    let Δ : E → ℝ := fun θ' ↦ ∑ s : S, ∑ a : A, |(π θ' s a).toReal - (π θ s a).toReal|
    let Qmax : ℝ := ∑ s : S, ∑ a : A, |Qθ s a|
    let K : ℝ := (∑ s : S, μ s) * γ / (1 - γ) ^ 2 * Qmax
    have hQ_le : ∀ s a, |Qθ s a| ≤ Qmax := fun s a ↦
      (Finset.single_le_sum (f := fun b ↦ |Qθ s b|) (fun b _ ↦ abs_nonneg (Qθ s b))
        (Finset.mem_univ a)).trans
        (Finset.single_le_sum (f := fun x ↦ ∑ b : A, |Qθ x b|)
          (fun x _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg (Qθ x b)) (Finset.mem_univ s))
    have hΔ_row : ∀ θ' s, ∑ a : A, |(π θ' s a).toReal - (π θ s a).toReal| ≤ Δ θ' := fun θ' s ↦
      Finset.single_le_sum (f := fun x ↦ ∑ b : A, |(π θ' x b).toReal - (π θ x b).toReal|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s)
    have hΔ_nn : ∀ θ', 0 ≤ Δ θ' := fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hQ_nn : 0 ≤ Qmax :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hR_bound : ∀ θ' : E, ‖R θ'‖ ≤ K * ‖Δ θ' ^ 2‖ := fun θ' ↦ by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hrow : ∀ s : S,
          |∑ a : A, (stateOccupancy P hγ₀ hγ₁ μ (π θ') s - ρθ s) *
              ((π θ' s a).toReal - (π θ s a).toReal) * Qθ s a| ≤
            |stateOccupancy P hγ₀ hγ₁ μ (π θ') s - ρθ s| * (Δ θ' * Qmax) := fun s ↦ by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          ∑ a : A, |(stateOccupancy P hγ₀ hγ₁ μ (π θ') s - ρθ s) *
              ((π θ' s a).toReal - (π θ s a).toReal) * Qθ s a|
            ≤ ∑ a : A, |stateOccupancy P hγ₀ hγ₁ μ (π θ') s - ρθ s| *
                (|(π θ' s a).toReal - (π θ s a).toReal| * Qmax) := by
              refine Finset.sum_le_sum fun a _ ↦ ?_
              rw [abs_mul, abs_mul, mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hQ_le s a) (abs_nonneg _)) (abs_nonneg _)
          _ ≤ |stateOccupancy P hγ₀ hγ₁ μ (π θ') s - ρθ s| * (Δ θ' * Qmax) := by
              rw [← Finset.mul_sum, ← Finset.sum_mul]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hΔ_row θ' s) hQ_nn) (abs_nonneg _)
      refine (Finset.sum_le_sum fun s _ ↦ hrow s).trans ?_
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right
        (sum_abs_stateOccupancy_sub_le P hγ₀ hγ₁ hμ (hΔ_row θ'))
        (mul_nonneg (hΔ_nn θ') hQ_nn)).trans_eq (by dsimp only [K]; ring)
    have hΔ_eq : Δ = ∑ s : S, ∑ a : A, fun θ' ↦ |(π θ' s a).toReal - (π θ s a).toReal| := by
      ext θ'; simp [Δ]
    have hΔ_bigO : Δ =O[nhds θ] fun θ' ↦ ‖θ' - θ‖ := by
      rw [hΔ_eq]
      refine Asymptotics.IsBigO.sum fun s _ ↦ Asymptotics.IsBigO.sum fun a _ ↦ ?_
      simpa only [Real.norm_eq_abs] using (hdπ s a).isBigO_sub.norm_left.norm_right
    have hR_bigO : R =O[nhds θ] fun θ' ↦ ‖θ' - θ‖ ^ 2 :=
      (Asymptotics.IsBigO.of_bound K (Filter.Eventually.of_forall hR_bound)).trans (hΔ_bigO.pow 2)
    exact hR_bigO.hasFDerivAt one_lt_two
  change HasFDerivAt J _ θ
  rw [hJ_eq]
  have hLR := hL.add hR
  rw [add_zero] at hLR
  exact hLR

/-- Policy gradient theorem (occupancy-flow form): if each policy probability
$\theta' \mapsto (\pi_{\theta'}\, s\, a).\mathrm{toReal}$ has Fréchet derivative $d\pi(s, a)$ at
$\theta \in E$ and $\mu \ge 0$, then $\theta' \mapsto \sum_{sa} \nu_{\pi_{\theta'}}(sa)\,r(sa)$
has Fréchet derivative $\sum_{s, a} (\rho_{\pi_\theta}(s)\,Q^{\pi_\theta}(s, a)) \bullet
d\pi(s, a)$ at $\theta$. -/
theorem hasFDerivAt_sum_policyOccupancyFlow_mul_reward (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) (π : E → S → PMF A)
    (dπ : S → A → E →L[ℝ] ℝ) (θ : E)
    (hdπ : ∀ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal) (dπ s a) θ) :
    HasFDerivAt (fun θ' ↦ ∑ sa : S × A, policyOccupancyFlow P hγ₀ hγ₁ μ (π θ') sa * r sa.1 sa.2)
      (∑ s : S, ∑ a : A,
        (stateOccupancy P hγ₀ hγ₁ μ (π θ) s *
          randPolicyQValue P r hγ₀ hγ₁ (π θ) (s, a)) • dπ s a)
      θ := by
  have heq : (fun θ' ↦ ∑ sa : S × A, policyOccupancyFlow P hγ₀ hγ₁ μ (π θ') sa * r sa.1 sa.2) =
      fun θ' ↦ ∑ s : S, μ s * randPolicyValue P r hγ₀ hγ₁ (π θ') s := by
    ext θ'; rw [Fintype.sum_prod_type, sum_policyOccupancyFlow_mul_reward]
  rw [heq]
  exact hasFDerivAt_sum_mul_randPolicyValue P r hγ₀ hγ₁ hμ π dπ θ hdπ

/-- `fderiv` form of the policy gradient theorem for $\theta' \mapsto \sum_s \mu(s)\,
v^{\pi_{\theta'}}(s)$. -/
theorem fderiv_sum_mul_randPolicyValue (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) (π : E → S → PMF A)
    (dπ : S → A → E →L[ℝ] ℝ) (θ : E)
    (hdπ : ∀ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal) (dπ s a) θ) :
    fderiv ℝ (fun θ' ↦ ∑ s : S, μ s * randPolicyValue P r hγ₀ hγ₁ (π θ') s) θ =
      ∑ s : S, ∑ a : A,
        (stateOccupancy P hγ₀ hγ₁ μ (π θ) s *
          randPolicyQValue P r hγ₀ hγ₁ (π θ) (s, a)) • dπ s a :=
  (hasFDerivAt_sum_mul_randPolicyValue P r hγ₀ hγ₁ hμ π dπ θ hdπ).fderiv

/-- `fderiv` form of the policy gradient theorem for $\theta' \mapsto \sum_{sa}
\nu_{\pi_{\theta'}}(sa)\,r(sa)$. -/
theorem fderiv_sum_policyOccupancyFlow_mul_reward (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) (π : E → S → PMF A)
    (dπ : S → A → E →L[ℝ] ℝ) (θ : E)
    (hdπ : ∀ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal) (dπ s a) θ) :
    fderiv ℝ (fun θ' ↦ ∑ sa : S × A, policyOccupancyFlow P hγ₀ hγ₁ μ (π θ') sa * r sa.1 sa.2) θ =
      ∑ s : S, ∑ a : A,
        (stateOccupancy P hγ₀ hγ₁ μ (π θ) s *
          randPolicyQValue P r hγ₀ hγ₁ (π θ) (s, a)) • dπ s a :=
  (hasFDerivAt_sum_policyOccupancyFlow_mul_reward P r hγ₀ hγ₁ hμ π dπ θ hdπ).fderiv

end PolicyGradientTheorem

/-! ### Non-Degenerate Two-State Witnesses -/

section FinTwoWitnesses

private def trigPolicyFinTwo (θ : ℝ) (_ : Fin 2) : PMF (Fin 2) :=
  PMF.ofFintype
    (fun a : Fin 2 ↦ if a = 0 then ENNReal.ofReal (Real.cos θ ^ 2)
      else ENNReal.ofReal (Real.sin θ ^ 2))
    (by
      rw [Fin.sum_univ_two]
      simp [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), Real.cos_sq_add_sin_sq])

private lemma toReal_trigPolicyFinTwo_zero (θ : ℝ) (s : Fin 2) :
    (trigPolicyFinTwo θ s 0).toReal = Real.cos θ ^ 2 := by
  change (if (0 : Fin 2) = 0 then ENNReal.ofReal (Real.cos θ ^ 2)
    else ENNReal.ofReal (Real.sin θ ^ 2)).toReal = _
  simp [sq_nonneg]

private lemma toReal_trigPolicyFinTwo_one (θ : ℝ) (s : Fin 2) :
    (trigPolicyFinTwo θ s 1).toReal = Real.sin θ ^ 2 := by
  change (if (1 : Fin 2) = 0 then ENNReal.ofReal (Real.cos θ ^ 2)
    else ENNReal.ofReal (Real.sin θ ^ 2)).toReal = _
  simp [sq_nonneg]

private lemma cos_pi_div_four_sq : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
  rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma sin_pi_div_four_sq : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
  rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma randPolicyValue_trig_pi_div_four :
    randPolicyValue (fun (_ a : Fin 2) ↦ PMF.pure a)
      (fun (s a : Fin 2) ↦ (s.val : ℝ) + (a.val : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (trigPolicyFinTwo (Real.pi / 4)) =
    fun s : Fin 2 ↦ if s = 0 then 3 / 2 else 5 / 2 := by
  symm; apply randPolicyValue_unique; ext s
  rw [randPolicyBellmanOp_apply, Fin.sum_univ_two, toReal_trigPolicyFinTwo_zero,
    toReal_trigPolicyFinTwo_one, cos_pi_div_four_sq, sin_pi_div_four_sq]
  fin_cases s <;> simp [bellmanActionVal_def, Fin.sum_univ_two, PMF.pure_apply] <;> norm_num

private lemma stateOccupancy_trig_pi_div_four :
    stateOccupancy (fun (_ a : Fin 2) ↦ PMF.pure a)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (fun _ : Fin 2 ↦ 1 / 2) (trigPolicyFinTwo (Real.pi / 4)) =
    fun _ : Fin 2 ↦ 1 := by
  symm; apply stateOccupancy_unique; ext s'
  rw [occupancyAdjointOp_apply]
  fin_cases s' <;>
    simp only [Fin.sum_univ_two, toReal_trigPolicyFinTwo_zero, toReal_trigPolicyFinTwo_one,
      cos_pi_div_four_sq, sin_pi_div_four_sq, PMF.pure_apply] <;>
    simp <;> norm_num

/-- Non-degenerate witness on `Fin 2`: there exist a two-state, two-action MDP, uniform positive
initial weights $\mu = (1/2, 1/2)$, and a smooth policy family $\pi \colon \mathbb{R} \to
\mathrm{Fin}\,2 \to \mathrm{PMF}(\mathrm{Fin}\,2)$ whose states have distinct values at
$\theta = \pi / 4$ and whose exact Fréchet policy gradient evaluates to $3 > 0$ along $1$. -/
theorem exists_fderiv_policyOccupancyFlow_fin_two_pos :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (r : Fin 2 → Fin 2 → ℝ) (μ : Fin 2 → ℝ)
      (π : ℝ → Fin 2 → PMF (Fin 2)),
      (∀ s, 0 ≤ μ s) ∧
      randPolicyValue P r (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
        (π (Real.pi / 4)) 0 ≠
      randPolicyValue P r (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
        (π (Real.pi / 4)) 1 ∧
      fderiv ℝ (fun θ ↦ ∑ sa : Fin 2 × Fin 2,
          policyOccupancyFlow P (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
            μ (π θ) sa * r sa.1 sa.2) (Real.pi / 4) 1 = 3 := by
  let P : Fin 2 → Fin 2 → PMF (Fin 2) := fun _ a ↦ PMF.pure a
  let r : Fin 2 → Fin 2 → ℝ := fun s a ↦ (s.val : ℝ) + (a.val : ℝ)
  let μ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let dπ : Fin 2 → Fin 2 → ℝ →L[ℝ] ℝ :=
    fun _ a ↦ ContinuousLinearMap.toSpanSingleton ℝ (if a = 0 then (-1 : ℝ) else 1)
  refine ⟨P, r, μ, trigPolicyFinTwo, fun _ ↦ by norm_num, ?_, ?_⟩
  · rw [randPolicyValue_trig_pi_div_four]; norm_num
  · have hdπ : ∀ (s a : Fin 2),
        HasFDerivAt (fun θ' ↦ (trigPolicyFinTwo θ' s a).toReal) (dπ s a) (Real.pi / 4) := by
      intro s a
      have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
      rcases ha with rfl | rfl
      · simp only [dπ, ↓reduceIte]
        have hfun : (fun θ' ↦ (trigPolicyFinTwo θ' s 0).toReal) =
            fun θ' ↦ Real.cos θ' * Real.cos θ' := by
          ext θ'; rw [toReal_trigPolicyFinTwo_zero, sq]
        rw [hfun]
        have hd := (Real.hasDerivAt_cos (Real.pi / 4)).mul (Real.hasDerivAt_cos (Real.pi / 4))
        have hval : -Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) +
            Real.cos (Real.pi / 4) * -Real.sin (Real.pi / 4) = -1 := by
          rw [Real.cos_pi_div_four, Real.sin_pi_div_four]; ring_nf
          rw [Real.sq_sqrt (by norm_num)]; ring
        rw [hval] at hd; exact hd.hasFDerivAt
      · simp only [dπ, one_ne_zero, ↓reduceIte]
        have hfun : (fun θ' ↦ (trigPolicyFinTwo θ' s 1).toReal) =
            fun θ' ↦ Real.sin θ' * Real.sin θ' := by
          ext θ'; rw [toReal_trigPolicyFinTwo_one, sq]
        rw [hfun]
        have hd := (Real.hasDerivAt_sin (Real.pi / 4)).mul (Real.hasDerivAt_sin (Real.pi / 4))
        have hval : Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) +
            Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) = 1 := by
          rw [Real.cos_pi_div_four, Real.sin_pi_div_four]; ring_nf
          rw [Real.sq_sqrt (by norm_num)]; ring
        rw [hval] at hd; exact hd.hasFDerivAt
    rw [fderiv_sum_policyOccupancyFlow_mul_reward P r (by norm_num) (by norm_num)
      (fun _ ↦ by norm_num) trigPolicyFinTwo dπ (Real.pi / 4) hdπ]
    dsimp only [P, r, μ, dπ]
    rw [stateOccupancy_trig_pi_div_four]
    simp only [randPolicyQValue_eq_bellmanActionVal, randPolicyValue_trig_pi_div_four,
      bellmanActionVal_def, Fin.sum_univ_two, PMF.pure_apply, add_apply, smul_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    norm_num

/-- Non-degenerate witness on `Fin 2`: comparing two distinct policies on a two-state, two-action
MDP yields exact state-occupancy $\ell_1$ separation $1 > 0$ and exact performance difference
$3 / 2 > 0$. -/
theorem exists_performance_difference_fin_two_pos :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (r : Fin 2 → Fin 2 → ℝ) (μ : Fin 2 → ℝ)
      (π₁ π₂ : Fin 2 → PMF (Fin 2)),
      (∀ s, 0 ≤ μ s) ∧
      ∑ s : Fin 2,
        |stateOccupancy P (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
          μ π₁ s -
        stateOccupancy P (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
          μ π₂ s| = 1 ∧
      ∑ s : Fin 2, μ s *
        (randPolicyValue P r (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
          π₁ s -
        randPolicyValue P r (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
          π₂ s) = 3 / 2 := by
  let P : Fin 2 → Fin 2 → PMF (Fin 2) := fun _ a ↦ PMF.pure a
  let r : Fin 2 → Fin 2 → ℝ := fun s a ↦ (s.val : ℝ) + (a.val : ℝ)
  let μ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let π₁ : Fin 2 → PMF (Fin 2) := trigPolicyFinTwo (Real.pi / 4)
  let π₂ : Fin 2 → PMF (Fin 2) := fun _ ↦ PMF.pure 0
  have hv₂ : randPolicyValue P r (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) π₂ = fun s : Fin 2 ↦ if s = 0 then 0 else 1 := by
    symm; apply randPolicyValue_unique; ext s
    fin_cases s <;>
      simp [P, r, π₂, randPolicyBellmanOp_apply, bellmanActionVal_def, Fin.sum_univ_two,
        PMF.pure_apply]
  have hρ₂ : stateOccupancy P (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) μ π₂ = fun s : Fin 2 ↦ if s = 0 then 3 / 2 else 1 / 2 := by
    symm; apply stateOccupancy_unique; ext s'
    fin_cases s'
    · simp only [P, μ, π₂, occupancyAdjointOp_apply, Fin.sum_univ_two, PMF.pure_apply]
      simp; norm_num
    · simp only [P, μ, π₂, occupancyAdjointOp_apply, Fin.sum_univ_two, PMF.pure_apply]
      simp
  refine ⟨P, r, μ, π₁, π₂, fun _ ↦ by norm_num, ?_, ?_⟩
  · dsimp only [μ, π₁]
    rw [stateOccupancy_trig_pi_div_four, hρ₂, Fin.sum_univ_two]; norm_num
  · dsimp only [μ, π₁]
    rw [randPolicyValue_trig_pi_div_four, hv₂, Fin.sum_univ_two]; norm_num

end FinTwoWitnesses

end ProbabilityTheory

end
end
