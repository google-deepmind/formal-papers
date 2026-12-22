module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discounted Markov Decision Processes: State-Action Bellman Operators and Q-Value Duality

Operator-theoretic foundations for infinite-horizon discounted state-action ($Q$-value) dynamic
programming on finite state and action spaces directly on canonical `Mathlib` and `TauCeti`
probability mass functions (`PMF`), supremum-norm function spaces (`S × A → ℝ`), linear transition
operators (`→ₗ[ℝ]`), and Banach contractions (`ContractingWith`).

## Main declarations

- `ProbabilityTheory.saTransitionOp`: one-step state-action Markov transition linear operator
  $P_\pi: (S \times A \to \mathbb{R}) \to_{\mathbb{R}} (S \times A \to \mathbb{R})$, with
  monotonicity, constant preservation, supremum-norm nonexpansiveness, iterate bounds, and
  geometric series summability.
- `ProbabilityTheory.policyQBellmanOp`, `ProbabilityTheory.randPolicyQBellmanOp`,
  `ProbabilityTheory.optQBellmanOp`: deterministic, randomized, and optimal state-action Bellman
  operators on `S × A → ℝ`, affine representation `r + γ • P_π Q`, and pure-policy reduction.
- `ProbabilityTheory.detPolicyQValue`, `ProbabilityTheory.randPolicyQValue`,
  `ProbabilityTheory.optQValue`: unique Banach fixed-point action-value functions for
  $0 \le \gamma < 1$, iterate convergence, subharmonic and superharmonic verification principles,
  Bellman residual error bounds, infinite-horizon Neumann series representation, and exact $V$–$Q$
  duality with `policyValue`, `randPolicyValue`, and `optValue`.
- `ProbabilityTheory.IsGreedyDetQPolicy`, `ProbabilityTheory.IsGreedyQPolicy`,
  `ProbabilityTheory.greedyDetQPolicy`: deterministic and randomized greedy action-value policies,
  support characterization, greedy Bellman coincidence, optimality of greedy policies for
  `optQValue`, and positive and negative witnesses on `Fin 2`.

## Source correspondence

Corresponds to:
- `ProbabilityTheory.saTransitionOp`,
  `ProbabilityTheory.policyQBellmanOp`, `ProbabilityTheory.randPolicyQBellmanOp`,
  `ProbabilityTheory.optQBellmanOp`.
- `ProbabilityTheory.saTransitionOp_mono`,
  `ProbabilityTheory.saTransitionOp_const`, `ProbabilityTheory.norm_saTransitionOp_le`,
  `ProbabilityTheory.norm_iterate_saTransitionOp_le`,
  `ProbabilityTheory.summable_pow_mul_iterate_saTransitionOp`,
  `ProbabilityTheory.randPolicyQBellmanOp_eq_add_mul_sum`,
  `ProbabilityTheory.randPolicyQBellmanOp_eq_uncurry_add_smul_saTransitionOp`,
  `ProbabilityTheory.randPolicyQBellmanOp_pure`,
  `ProbabilityTheory.policyQBellmanOp_le_optQBellmanOp`,
  `ProbabilityTheory.randPolicyQBellmanOp_le_optQBellmanOp`,
  `ProbabilityTheory.contractingWith_policyQBellmanOp`, `ProbabilityTheory.detPolicyQValue`,
  `ProbabilityTheory.contractingWith_randPolicyQBellmanOp`, `ProbabilityTheory.randPolicyQValue`,
  `ProbabilityTheory.contractingWith_optQBellmanOp`, `ProbabilityTheory.optQValue`,
  `ProbabilityTheory.norm_sub_randPolicyQValue_le`, `ProbabilityTheory.norm_sub_optQValue_le`,
  `ProbabilityTheory.randPolicyQValue_eq_tsum`,
  `ProbabilityTheory.randPolicyQValue_eq_bellmanActionVal`,
  `ProbabilityTheory.sum_randPolicyQValue_eq_randPolicyValue`,
  `ProbabilityTheory.optQValue_eq_bellmanActionVal`,
  `ProbabilityTheory.sup'_optQValue_eq_optValue`,
  `ProbabilityTheory.randPolicyQValue_le_optQValue`,
  `ProbabilityTheory.detPolicyQValue_le_optQValue`.
- `ProbabilityTheory.IsGreedyDetQPolicy`,
  `ProbabilityTheory.IsGreedyQPolicy`, `ProbabilityTheory.greedyDetQPolicy`.
- `ProbabilityTheory.isGreedyQPolicy_iff_support`,
  `ProbabilityTheory.isGreedyQPolicy_pure_iff`, `ProbabilityTheory.apply_greedyDetQPolicy`,
  `ProbabilityTheory.isGreedyDetQPolicy_greedyDetQPolicy`,
  `ProbabilityTheory.exists_isGreedyDetQPolicy`,
  `ProbabilityTheory.policyQBellmanOp_eq_optQBellmanOp_of_isGreedyDetQPolicy`,
  `ProbabilityTheory.randPolicyQBellmanOp_eq_optQBellmanOp_of_isGreedyQPolicy`,
  `ProbabilityTheory.randPolicyQValue_eq_optQValue_of_isGreedyQPolicy`,
  `ProbabilityTheory.detPolicyQValue_eq_optQValue_of_isGreedyDetQPolicy`,
  `ProbabilityTheory.isGreedyDetQPolicy_optQValue_iff_isGreedyPolicy`,
  `ProbabilityTheory.exists_detPolicyQValue_eq_optQValue`,
  `ProbabilityTheory.exists_isGreedyDetQPolicy_fin_two`,
  `ProbabilityTheory.exists_not_isGreedyDetQPolicy_fin_two`,
  `ProbabilityTheory.exists_isGreedyQPolicy_fin_two`,
  `ProbabilityTheory.exists_not_isGreedyQPolicy_fin_two`.

## References

* S. R. Eshwar, Gugan Thoppe, Ananyabrata Barua, Aditya Gopalan, Gal Dalal, *Monotone and
  Conservative Policy Iteration Beyond the Tabular Case*, arXiv:2506.07134 (2025) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### One-Step State-Action Markov Transition Operator -/

section SATransitionOp
variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S)

/-- One-step state-action Markov transition operator
$(P_\pi Q)(s, a) = \sum_{s' \in S} \sum_{a' \in A} P(s' \mid s, a)\,\pi(a' \mid s')\,Q(s', a')$
as a real linear map on `S × A → ℝ`. -/
def saTransitionOp (π : S → PMF A) : (S × A → ℝ) →ₗ[ℝ] (S × A → ℝ) where
  toFun Q sa := ∑ s' : S, ∑ a' : A, (P sa.1 sa.2 s').toReal * (π s' a').toReal * Q (s', a')
  map_add' _ _ := by ext; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Definitional unfolding of `ProbabilityTheory.saTransitionOp` applied to `Q`. -/
lemma saTransitionOp_def (π : S → PMF A) (Q : S × A → ℝ) : saTransitionOp P π Q = fun sa ↦
    ∑ s' : S, ∑ a' : A, (P sa.1 sa.2 s').toReal * (π s' a').toReal * Q (s', a') := (rfl)

/-- Pointwise evaluation formula for `ProbabilityTheory.saTransitionOp`. -/
@[simp, grind =] lemma saTransitionOp_apply (π : S → PMF A) (Q : S × A → ℝ) (sa : S × A) :
    saTransitionOp P π Q sa =
      ∑ s' : S, ∑ a' : A, (P sa.1 sa.2 s').toReal * (π s' a').toReal * Q (s', a') := (rfl)

/-- Pointwise monotonicity of the state-action Markov transition operator `saTransitionOp`. -/
theorem saTransitionOp_mono (π : S → PMF A) : Monotone (saTransitionOp P π) :=
  fun _ _ hQ _ ↦ Finset.sum_le_sum fun s' _ ↦ Finset.sum_le_sum fun a' _ ↦
    mul_le_mul_of_nonneg_left (hQ (s', a'))
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- Constant preservation $P_\pi(c\,\mathbf{1}_{S \times A}) = c\,\mathbf{1}_{S \times A}$. -/
theorem saTransitionOp_const (π : S → PMF A) (c : ℝ) :
    saTransitionOp P π (Function.const (S × A) c) = Function.const (S × A) c := by
  ext sa; simp only [saTransitionOp_apply, Function.const_apply]
  calc
    ∑ s' : S, ∑ a' : A, (P sa.1 sa.2 s').toReal * (π s' a').toReal * c
      = ∑ s' : S, (P sa.1 sa.2 s').toReal * (∑ a' : A, (π s' a').toReal) * c :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
    _ = c := by simp only [PMF.sum_toReal_eq_one, mul_one, ← Finset.sum_mul, one_mul]

/-- Supremum-norm nonexpansiveness $\|P_\pi Q\|_\infty \le \|Q\|_\infty$ of `saTransitionOp`. -/
theorem norm_saTransitionOp_le (π : S → PMF A) (Q : S × A → ℝ) :
    ‖saTransitionOp P π Q‖ ≤ ‖Q‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg Q)).mpr fun sa ↦ ?_
  have hup : Q ≤ Function.const (S × A) ‖Q‖ := fun x ↦
    (le_abs_self (Q x)).trans (Real.norm_eq_abs (Q x) ▸ norm_le_pi_norm Q x)
  have hlo : -Q ≤ Function.const (S × A) ‖Q‖ := fun x ↦
    (neg_le_abs (Q x)).trans (Real.norm_eq_abs (Q x) ▸ norm_le_pi_norm Q x)
  have h₁ := saTransitionOp_mono P π hup sa
  have h₂ := saTransitionOp_mono P π hlo sa
  rw [saTransitionOp_const, Function.const_apply] at h₁ h₂
  rw [map_neg, Pi.neg_apply] at h₂
  exact Real.norm_eq_abs _ ▸ abs_le.mpr ⟨by linarith, h₁⟩

/-- Supremum-norm bound $\|P_\pi^n Q\|_\infty \le \|Q\|_\infty$ for iterates of
`saTransitionOp`. -/
theorem norm_iterate_saTransitionOp_le (π : S → PMF A) (n : ℕ) (Q : S × A → ℝ) :
    ‖(saTransitionOp P π)^[n] Q‖ ≤ ‖Q‖ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact Function.iterate_succ_apply' _ n Q ▸ (norm_saTransitionOp_le P π _).trans ih

/-- For $\gamma \in [0, 1)$, the discounted iterate series
$\sum_{t = 0}^\infty \gamma^t (P_\pi^t Q)(s, a)$ is summable at every state-action pair. -/
theorem summable_pow_mul_iterate_saTransitionOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (Q : S × A → ℝ) (sa : S × A) :
    Summable (fun t : ℕ ↦ γ ^ t * ((saTransitionOp P π)^[t] Q) sa) := by
  refine ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right ‖Q‖).of_norm_bounded fun t ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hγ₀ t)]
  exact mul_le_mul_of_nonneg_left
    ((norm_le_pi_norm ((saTransitionOp P π)^[t] Q) sa).trans
      (norm_iterate_saTransitionOp_le P π t Q)) (pow_nonneg hγ₀ t)
end SATransitionOp

/-! ### State-Action ($Q$-Value) Bellman Operators -/

section PolicyQBellmanDefs
variable {S A : Type*} [Fintype S] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Deterministic policy state-action Bellman operator evaluating continuation value along
$s' \mapsto Q(s', d(s'))$. -/
def policyQBellmanOp (γ : ℝ) (d : S → A) (Q : S × A → ℝ) : S × A → ℝ :=
  fun sa ↦ bellmanActionVal P r γ (fun s' ↦ Q (s', d s')) sa.1 sa.2

/-- Definitional unfolding of `ProbabilityTheory.policyQBellmanOp`. -/
lemma policyQBellmanOp_def (γ : ℝ) (d : S → A) (Q : S × A → ℝ) : policyQBellmanOp P r γ d Q =
    fun sa ↦ bellmanActionVal P r γ (fun s' ↦ Q (s', d s')) sa.1 sa.2 := (rfl)

/-- Pointwise evaluation formula for `ProbabilityTheory.policyQBellmanOp`. -/
@[simp, grind =] lemma policyQBellmanOp_apply (γ : ℝ) (d : S → A) (Q : S × A → ℝ) (sa : S × A) :
    policyQBellmanOp P r γ d Q sa =
      bellmanActionVal P r γ (fun s' ↦ Q (s', d s')) sa.1 sa.2 := (rfl)

/-- For $\gamma \ge 0$, `policyQBellmanOp` is monotone. -/
theorem policyQBellmanOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) (d : S → A) :
    Monotone (policyQBellmanOp P r γ d) :=
  fun _ _ hQ sa ↦ bellmanActionVal_mono P r hγ₀ (fun s' ↦ hQ (s', d s')) sa.1 sa.2

/-- Constant-shift equivariance for `policyQBellmanOp`. -/
theorem policyQBellmanOp_add_const (γ : ℝ) (d : S → A) (Q : S × A → ℝ) (c : ℝ) :
    policyQBellmanOp P r γ d (Q + Function.const (S × A) c) =
      policyQBellmanOp P r γ d Q + Function.const (S × A) (γ * c) :=
  funext fun sa ↦ bellmanActionVal_add_const P r γ (fun s' ↦ Q (s', d s')) c sa.1 sa.2

/-- Continuity of `policyQBellmanOp P r γ d` with respect to the product topology. -/
theorem continuous_policyQBellmanOp (γ : ℝ) (d : S → A) :
    Continuous (policyQBellmanOp P r γ d) := by
  refine continuous_pi fun sa ↦ ?_
  simp only [policyQBellmanOp_apply, bellmanActionVal_def]; fun_prop
end PolicyQBellmanDefs

section RandPolicyQBellmanDefs
variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Randomized stationary policy state-action Bellman operator averaging continuation value over
$a' \sim \pi(s')$. -/
def randPolicyQBellmanOp (γ : ℝ) (π : S → PMF A) (Q : S × A → ℝ) : S × A → ℝ :=
  fun sa ↦ bellmanActionVal P r γ (fun s' ↦ ∑ a' : A, (π s' a').toReal * Q (s', a')) sa.1 sa.2

/-- Definitional unfolding of `ProbabilityTheory.randPolicyQBellmanOp`. -/
lemma randPolicyQBellmanOp_def (γ : ℝ) (π : S → PMF A) (Q : S × A → ℝ) :
    randPolicyQBellmanOp P r γ π Q = fun sa ↦
      bellmanActionVal P r γ (fun s' ↦ ∑ a' : A, (π s' a').toReal * Q (s', a')) sa.1 sa.2 := (rfl)

/-- Pointwise evaluation formula for `ProbabilityTheory.randPolicyQBellmanOp`. -/
@[simp, grind =] lemma randPolicyQBellmanOp_apply (γ : ℝ) (π : S → PMF A) (Q : S × A → ℝ)
    (sa : S × A) : randPolicyQBellmanOp P r γ π Q sa =
      bellmanActionVal P r γ (fun s' ↦ ∑ a' : A, (π s' a').toReal * Q (s', a')) sa.1 sa.2 := (rfl)

/-- Explicit double-sum expansion of `randPolicyQBellmanOp` over $(s', a') \in S \times A$. -/
theorem randPolicyQBellmanOp_eq_add_mul_sum (γ : ℝ) (π : S → PMF A) (Q : S × A → ℝ) (sa : S × A) :
    randPolicyQBellmanOp P r γ π Q sa = r sa.1 sa.2 +
      γ * ∑ s' : S, ∑ a' : A, (P sa.1 sa.2 s').toReal * (π s' a').toReal * Q (s', a') := by
  rw [randPolicyQBellmanOp_apply, bellmanActionVal_def]; congr 2
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm

/-- Affine linear-operator decomposition $\mathcal{T}^\pi Q = r + \gamma P_\pi Q$. -/
theorem randPolicyQBellmanOp_eq_uncurry_add_smul_saTransitionOp (γ : ℝ) (π : S → PMF A)
    (Q : S × A → ℝ) :
    randPolicyQBellmanOp P r γ π Q = Function.uncurry r + γ • saTransitionOp P π Q := by
  ext sa
  rw [randPolicyQBellmanOp_eq_add_mul_sum, Pi.add_apply, Pi.smul_apply, Function.uncurry_def,
    smul_eq_mul, saTransitionOp_apply]

/-- Evaluating `randPolicyQBellmanOp` at `s ↦ PMF.pure (d s)` recovers `policyQBellmanOp`. -/
@[simp] theorem randPolicyQBellmanOp_pure (γ : ℝ) (d : S → A) (Q : S × A → ℝ) :
    randPolicyQBellmanOp P r γ (fun s ↦ PMF.pure (d s)) Q = policyQBellmanOp P r γ d Q := by
  classical ext sa; simp [PMF.pure_apply, apply_ite ENNReal.toReal]
end RandPolicyQBellmanDefs

section OptQBellmanDefs
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Optimal state-action Bellman operator taking the continuation maximum over $a' \in A$. -/
def optQBellmanOp (γ : ℝ) (Q : S × A → ℝ) : S × A → ℝ := fun sa ↦
  bellmanActionVal P r γ (fun s' ↦ Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (s', a')))
    sa.1 sa.2

/-- Definitional unfolding of `ProbabilityTheory.optQBellmanOp`. -/
lemma optQBellmanOp_def (γ : ℝ) (Q : S × A → ℝ) : optQBellmanOp P r γ Q = fun sa ↦
    bellmanActionVal P r γ (fun s' ↦ Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (s', a')))
      sa.1 sa.2 := (rfl)

/-- Pointwise evaluation formula for `ProbabilityTheory.optQBellmanOp`. -/
@[simp, grind =] lemma optQBellmanOp_apply (γ : ℝ) (Q : S × A → ℝ) (sa : S × A) :
    optQBellmanOp P r γ Q sa = bellmanActionVal P r γ
      (fun s' ↦ Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (s', a'))) sa.1 sa.2 := (rfl)

/-- For $\gamma \ge 0$, every deterministic action-value Bellman operator is bounded above by
`optQBellmanOp`. -/
theorem policyQBellmanOp_le_optQBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (d : S → A) (Q : S × A → ℝ) :
    policyQBellmanOp P r γ d Q ≤ optQBellmanOp P r γ Q :=
  fun sa ↦ bellmanActionVal_mono P r hγ₀
    (fun s' ↦ Finset.le_sup' (fun a' ↦ Q (s', a')) (Finset.mem_univ (d s'))) sa.1 sa.2

/-- For $\gamma \ge 0$, every randomized action-value Bellman operator is bounded above by
`optQBellmanOp`. -/
theorem randPolicyQBellmanOp_le_optQBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : S → PMF A)
    (Q : S × A → ℝ) : randPolicyQBellmanOp P r γ π Q ≤ optQBellmanOp P r γ Q := fun sa ↦ by
  refine bellmanActionVal_mono P r hγ₀ (fun s' ↦ ?_) sa.1 sa.2
  calc
    ∑ a' : A, (π s' a').toReal * Q (s', a')
      ≤ ∑ a' : A, (π s' a').toReal *
          Finset.univ.sup' Finset.univ_nonempty (fun b ↦ Q (s', b)) :=
        Finset.sum_le_sum fun a' _ ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun b ↦ Q (s', b)) (Finset.mem_univ a')) ENNReal.toReal_nonneg
    _ = Finset.univ.sup' Finset.univ_nonempty (fun b ↦ Q (s', b)) := by
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
end OptQBellmanDefs

/-! ### Monotonicity, $\gamma$-Contractions, Fixed Points, Series, and $V$–$Q$ Duality -/

section ContractionHelpers
variable {X : Type*} [Fintype X]

private lemma norm_op_sub_le_of_mono_add_const {T : (X → ℝ) → (X → ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hmono : Monotone T)
    (hshift : ∀ (Q : X → ℝ) (c : ℝ),
      T (Q + Function.const X c) = T Q + Function.const X (γ * c))
    (Q₁ Q₂ : X → ℝ) : ‖T Q₁ - T Q₂‖ ≤ γ * ‖Q₁ - Q₂‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (Q₁ - Q₂)))).mpr fun x ↦ ?_
  have h₁₂ : Q₁ ≤ Q₂ + Function.const X ‖Q₁ - Q₂‖ := fun y ↦ by
    have hn : ‖(Q₁ - Q₂) y‖ ≤ ‖Q₁ - Q₂‖ := norm_le_pi_norm (Q₁ - Q₂) y
    rw [Pi.sub_apply, Real.norm_eq_abs] at hn
    rw [Pi.add_apply, Function.const_apply]; linarith [le_abs_self (Q₁ y - Q₂ y)]
  have h₂₁ : Q₂ ≤ Q₁ + Function.const X ‖Q₁ - Q₂‖ := fun y ↦ by
    have hn : ‖(Q₁ - Q₂) y‖ ≤ ‖Q₁ - Q₂‖ := norm_le_pi_norm (Q₁ - Q₂) y
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at hn
    rw [Pi.add_apply, Function.const_apply]; linarith [le_abs_self (Q₂ y - Q₁ y)]
  have hup := hmono h₁₂ x; have hlo := hmono h₂₁ x
  rw [hshift, Pi.add_apply, Function.const_apply] at hup hlo
  rw [Pi.sub_apply, Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma lipschitzWith_of_norm_sub_le {T : (X → ℝ) → (X → ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hnorm : ∀ Q₁ Q₂ : X → ℝ, ‖T Q₁ - T Q₂‖ ≤ γ * ‖Q₁ - Q₂‖) :
    LipschitzWith (⟨γ, hγ₀⟩ : ℝ≥0) T :=
  LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ by
    change dist (T Q₁) (T Q₂) ≤ γ * dist Q₁ Q₂; simpa only [dist_eq_norm] using hnorm Q₁ Q₂

private lemma contractingWith_of_norm_sub_le {T : (X → ℝ) → (X → ℝ)} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hnorm : ∀ Q₁ Q₂ : X → ℝ, ‖T Q₁ - T Q₂‖ ≤ γ * ‖Q₁ - Q₂‖) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) T :=
  ⟨NNReal.coe_lt_one.mp hγ₁, lipschitzWith_of_norm_sub_le hγ₀ hnorm⟩

private lemma norm_sub_fixedPoint_le {T : (X → ℝ) → (X → ℝ)} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hf : ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) T) (Q : X → ℝ) :
    ‖Q - hf.fixedPoint T‖ ≤ ‖T Q - Q‖ / (1 - γ) := by
  have h : dist (T^[0] Q) (hf.fixedPoint T) ≤ dist Q (T Q) * γ ^ 0 / (1 - γ) :=
    hf.apriori_dist_iterate_fixedPoint_le Q 0
  rwa [Function.iterate_zero_apply, pow_zero, mul_one, dist_eq_norm, dist_comm Q (T Q),
    dist_eq_norm] at h

private lemma fixedPoint_le_of_op_le {T : (X → ℝ) → (X → ℝ)} {K : ℝ≥0}
    (hmono : Monotone T) (hf : ContractingWith K T) {Q : X → ℝ} (hQ : T Q ≤ Q) :
    hf.fixedPoint T ≤ Q := by
  have hiter : ∀ n : ℕ, T^[n] Q ≤ Q := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact Function.iterate_succ_apply' T n Q ▸ (hmono ih).trans hQ
  exact fun x ↦ le_of_tendsto'
    ((continuous_apply x).tendsto _ |>.comp (hf.tendsto_iterate_fixedPoint Q)) fun n ↦ hiter n x

private lemma le_fixedPoint_of_le_op {T : (X → ℝ) → (X → ℝ)} {K : ℝ≥0}
    (hmono : Monotone T) (hf : ContractingWith K T) {Q : X → ℝ} (hQ : Q ≤ T Q) :
    Q ≤ hf.fixedPoint T := by
  have hiter : ∀ n : ℕ, Q ≤ T^[n] Q := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact Function.iterate_succ_apply' T n Q ▸ hQ.trans (hmono ih)
  exact fun x ↦ ge_of_tendsto'
    ((continuous_apply x).tendsto _ |>.comp (hf.tendsto_iterate_fixedPoint Q)) fun n ↦ hiter n x
end ContractionHelpers

section PolicyQBellmanContraction
variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Supremum-norm Lipschitz bound for `policyQBellmanOp`. -/
theorem norm_policyQBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (d : S → A) (Q₁ Q₂ : S × A → ℝ) :
    ‖policyQBellmanOp P r γ d Q₁ - policyQBellmanOp P r γ d Q₂‖ ≤ γ * ‖Q₁ - Q₂‖ :=
  norm_op_sub_le_of_mono_add_const hγ₀ (policyQBellmanOp_mono P r hγ₀ d)
    (policyQBellmanOp_add_const P r γ d) Q₁ Q₂

/-- For $\gamma \in [0, 1)$, `policyQBellmanOp P r γ d` is a $\gamma$-contraction. -/
theorem contractingWith_policyQBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (d : S → A) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (policyQBellmanOp P r γ d) :=
  contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_policyQBellmanOp_sub_le P r hγ₀ d)

/-- Unique fixed-point action-value function $Q^d$ of deterministic policy $d$. -/
def detPolicyQValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (d : S → A) : S × A → ℝ :=
  (contractingWith_policyQBellmanOp P r hγ₀ hγ₁ d).fixedPoint (policyQBellmanOp P r γ d)

/-- Definitional unfolding of `ProbabilityTheory.detPolicyQValue`. -/
lemma detPolicyQValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (d : S → A) :
    detPolicyQValue P r hγ₀ hγ₁ d = (contractingWith_policyQBellmanOp P r hγ₀ hγ₁ d).fixedPoint
      (policyQBellmanOp P r γ d) := (rfl)

/-- Fixed-point equation $\mathcal{T}^d Q^d = Q^d$ for `detPolicyQValue`. -/
@[simp, grind =] theorem policyQBellmanOp_detPolicyQValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (d : S → A) :
    policyQBellmanOp P r γ d (detPolicyQValue P r hγ₀ hγ₁ d) = detPolicyQValue P r hγ₀ hγ₁ d :=
  (contractingWith_policyQBellmanOp P r hγ₀ hγ₁ d).fixedPoint_isFixedPt

/-- Uniqueness of `detPolicyQValue` among fixed points of `policyQBellmanOp`. -/
theorem detPolicyQValue_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (d : S → A) {Q : S × A → ℝ}
    (hQ : policyQBellmanOp P r γ d Q = Q) : Q = detPolicyQValue P r hγ₀ hγ₁ d :=
  (contractingWith_policyQBellmanOp P r hγ₀ hγ₁ d).fixedPoint_unique hQ

/-- Iterates of `policyQBellmanOp` converge to `detPolicyQValue` from any initial $Q_0$. -/
theorem tendsto_iterate_policyQBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (d : S → A)
    (Q₀ : S × A → ℝ) : Filter.Tendsto (fun n ↦ (policyQBellmanOp P r γ d)^[n] Q₀) Filter.atTop
      (nhds (detPolicyQValue P r hγ₀ hγ₁ d)) :=
  (contractingWith_policyQBellmanOp P r hγ₀ hγ₁ d).tendsto_iterate_fixedPoint Q₀

/-- Superharmonic verification principle: $\mathcal{T}^d Q \le Q \implies Q^d \le Q$. -/
theorem detPolicyQValue_le_of_policyQBellmanOp_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (d : S → A)
    {Q : S × A → ℝ} (hQ : policyQBellmanOp P r γ d Q ≤ Q) : detPolicyQValue P r hγ₀ hγ₁ d ≤ Q :=
  fixedPoint_le_of_op_le (policyQBellmanOp_mono P r hγ₀ d)
    (contractingWith_policyQBellmanOp P r hγ₀ hγ₁ d) hQ

/-- Subharmonic verification principle: $Q \le \mathcal{T}^d Q \implies Q \le Q^d$. -/
theorem le_detPolicyQValue_of_le_policyQBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (d : S → A)
    {Q : S × A → ℝ} (hQ : Q ≤ policyQBellmanOp P r γ d Q) : Q ≤ detPolicyQValue P r hγ₀ hγ₁ d :=
  le_fixedPoint_of_le_op (policyQBellmanOp_mono P r hγ₀ d)
    (contractingWith_policyQBellmanOp P r hγ₀ hγ₁ d) hQ

/-- Bellman residual error bound for `detPolicyQValue`. -/
theorem norm_sub_detPolicyQValue_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (d : S → A)
    (Q : S × A → ℝ) :
    ‖Q - detPolicyQValue P r hγ₀ hγ₁ d‖ ≤ ‖policyQBellmanOp P r γ d Q - Q‖ / (1 - γ) :=
  norm_sub_fixedPoint_le hγ₀ (contractingWith_policyQBellmanOp P r hγ₀ hγ₁ d) Q
end PolicyQBellmanContraction

section RandPolicyQBellmanContraction
variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- For $\gamma \ge 0$, `randPolicyQBellmanOp` is monotone. -/
theorem randPolicyQBellmanOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : S → PMF A) :
    Monotone (randPolicyQBellmanOp P r γ π) :=
  fun _ _ hQ sa ↦ bellmanActionVal_mono P r hγ₀
    (fun s' ↦ Finset.sum_le_sum fun a' _ ↦
      mul_le_mul_of_nonneg_left (hQ (s', a')) ENNReal.toReal_nonneg) sa.1 sa.2

/-- Constant-shift equivariance for `randPolicyQBellmanOp`. -/
theorem randPolicyQBellmanOp_add_const (γ : ℝ) (π : S → PMF A) (Q : S × A → ℝ) (c : ℝ) :
    randPolicyQBellmanOp P r γ π (Q + Function.const (S × A) c) =
      randPolicyQBellmanOp P r γ π Q + Function.const (S × A) (γ * c) := by
  ext sa
  rw [randPolicyQBellmanOp_eq_uncurry_add_smul_saTransitionOp,
    randPolicyQBellmanOp_eq_uncurry_add_smul_saTransitionOp, map_add, saTransitionOp_const,
    smul_add]
  simp only [Pi.add_apply, Pi.smul_apply, Function.const_apply, smul_eq_mul, add_assoc]

/-- Supremum-norm Lipschitz bound for `randPolicyQBellmanOp`. -/
theorem norm_randPolicyQBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : S → PMF A)
    (Q₁ Q₂ : S × A → ℝ) :
    ‖randPolicyQBellmanOp P r γ π Q₁ - randPolicyQBellmanOp P r γ π Q₂‖ ≤ γ * ‖Q₁ - Q₂‖ :=
  norm_op_sub_le_of_mono_add_const hγ₀ (randPolicyQBellmanOp_mono P r hγ₀ π)
    (randPolicyQBellmanOp_add_const P r γ π) Q₁ Q₂

/-- Continuity of `randPolicyQBellmanOp P r γ π` for $\gamma \ge 0$. -/
theorem continuous_randPolicyQBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : S → PMF A) :
    Continuous (randPolicyQBellmanOp P r γ π) :=
  (lipschitzWith_of_norm_sub_le hγ₀ (norm_randPolicyQBellmanOp_sub_le P r hγ₀ π)).continuous

/-- For $\gamma \in [0, 1)$, `randPolicyQBellmanOp P r γ π` is a $\gamma$-contraction. -/
theorem contractingWith_randPolicyQBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (randPolicyQBellmanOp P r γ π) :=
  contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_randPolicyQBellmanOp_sub_le P r hγ₀ π)

/-- Unique fixed-point action-value function $Q^\pi$ of randomized stationary policy $\pi$. -/
def randPolicyQValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) : S × A → ℝ :=
  (contractingWith_randPolicyQBellmanOp P r hγ₀ hγ₁ π).fixedPoint (randPolicyQBellmanOp P r γ π)

/-- Definitional unfolding of `ProbabilityTheory.randPolicyQValue`. -/
lemma randPolicyQValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    randPolicyQValue P r hγ₀ hγ₁ π =
      (contractingWith_randPolicyQBellmanOp P r hγ₀ hγ₁ π).fixedPoint
        (randPolicyQBellmanOp P r γ π) := (rfl)

/-- Fixed-point equation $\mathcal{T}^\pi Q^\pi = Q^\pi$ for `randPolicyQValue`. -/
@[simp, grind =] theorem randPolicyQBellmanOp_randPolicyQValue {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) :
    randPolicyQBellmanOp P r γ π (randPolicyQValue P r hγ₀ hγ₁ π) =
      randPolicyQValue P r hγ₀ hγ₁ π :=
  (contractingWith_randPolicyQBellmanOp P r hγ₀ hγ₁ π).fixedPoint_isFixedPt

/-- Uniqueness of `randPolicyQValue` among fixed points of `randPolicyQBellmanOp`. -/
theorem randPolicyQValue_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    {Q : S × A → ℝ} (hQ : randPolicyQBellmanOp P r γ π Q = Q) :
    Q = randPolicyQValue P r hγ₀ hγ₁ π :=
  (contractingWith_randPolicyQBellmanOp P r hγ₀ hγ₁ π).fixedPoint_unique hQ

/-- Evaluating `randPolicyQValue` at `s ↦ PMF.pure (d s)` recovers `detPolicyQValue`. -/
@[simp] theorem randPolicyQValue_pure {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (d : S → A) :
    randPolicyQValue P r hγ₀ hγ₁ (fun s ↦ PMF.pure (d s)) = detPolicyQValue P r hγ₀ hγ₁ d := by
  symm; apply randPolicyQValue_unique
  rw [randPolicyQBellmanOp_pure, policyQBellmanOp_detPolicyQValue]

/-- Iterates of `randPolicyQBellmanOp` converge to `randPolicyQValue` from any initial $Q_0$. -/
theorem tendsto_iterate_randPolicyQBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    (Q₀ : S × A → ℝ) : Filter.Tendsto (fun n ↦ (randPolicyQBellmanOp P r γ π)^[n] Q₀) Filter.atTop
      (nhds (randPolicyQValue P r hγ₀ hγ₁ π)) :=
  (contractingWith_randPolicyQBellmanOp P r hγ₀ hγ₁ π).tendsto_iterate_fixedPoint Q₀

/-- Superharmonic verification principle: $\mathcal{T}^\pi Q \le Q \implies Q^\pi \le Q$. -/
theorem randPolicyQValue_le_of_randPolicyQBellmanOp_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) {Q : S × A → ℝ} (hQ : randPolicyQBellmanOp P r γ π Q ≤ Q) :
    randPolicyQValue P r hγ₀ hγ₁ π ≤ Q :=
  fixedPoint_le_of_op_le (randPolicyQBellmanOp_mono P r hγ₀ π)
    (contractingWith_randPolicyQBellmanOp P r hγ₀ hγ₁ π) hQ

/-- Subharmonic verification principle: $Q \le \mathcal{T}^\pi Q \implies Q \le Q^\pi$. -/
theorem le_randPolicyQValue_of_le_randPolicyQBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) {Q : S × A → ℝ} (hQ : Q ≤ randPolicyQBellmanOp P r γ π Q) :
    Q ≤ randPolicyQValue P r hγ₀ hγ₁ π :=
  le_fixedPoint_of_le_op (randPolicyQBellmanOp_mono P r hγ₀ π)
    (contractingWith_randPolicyQBellmanOp P r hγ₀ hγ₁ π) hQ

/-- Bellman residual error bound for `randPolicyQValue`. -/
theorem norm_sub_randPolicyQValue_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    (Q : S × A → ℝ) :
    ‖Q - randPolicyQValue P r hγ₀ hγ₁ π‖ ≤ ‖randPolicyQBellmanOp P r γ π Q - Q‖ / (1 - γ) :=
  norm_sub_fixedPoint_le hγ₀ (contractingWith_randPolicyQBellmanOp P r hγ₀ hγ₁ π) Q
end RandPolicyQBellmanContraction

section OptQBellmanContraction
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- For $\gamma \ge 0$, `optQBellmanOp` is monotone. -/
theorem optQBellmanOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) : Monotone (optQBellmanOp P r γ) :=
  fun _ Q₂ hQ sa ↦ bellmanActionVal_mono P r hγ₀
    (fun s' ↦ Finset.sup'_le Finset.univ_nonempty _ fun a' _ ↦
      (hQ (s', a')).trans (Finset.le_sup' (fun b ↦ Q₂ (s', b)) (Finset.mem_univ a'))) sa.1 sa.2

/-- Constant-shift equivariance for `optQBellmanOp`. -/
theorem optQBellmanOp_add_const (γ : ℝ) (Q : S × A → ℝ) (c : ℝ) :
    optQBellmanOp P r γ (Q + Function.const (S × A) c) =
      optQBellmanOp P r γ Q + Function.const (S × A) (γ * c) := by
  have hsup : (fun s' : S ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun a' : A ↦ (Q + Function.const (S × A) c) (s', a'))) =
      (fun s' : S ↦ Finset.univ.sup' Finset.univ_nonempty (fun a' : A ↦ Q (s', a'))) +
        Function.const S c := by
    ext s'; apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun a' _ ↦ ?_
      simp only [Pi.add_apply, Function.const_apply]
      linarith [Finset.le_sup' (fun b : A ↦ Q (s', b)) (Finset.mem_univ a')]
    · obtain ⟨a', -, ha'⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a' : A ↦ Q (s', a'))
      rw [Pi.add_apply, Function.const_apply, ha']
      exact Finset.le_sup' (fun b : A ↦ (Q + Function.const (S × A) c) (s', b))
        (Finset.mem_univ a')
  ext sa
  rw [optQBellmanOp_apply, hsup, bellmanActionVal_add_const, Pi.add_apply, Function.const_apply,
    optQBellmanOp_apply]

/-- Supremum-norm Lipschitz bound for `optQBellmanOp`. -/
theorem norm_optQBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (Q₁ Q₂ : S × A → ℝ) :
    ‖optQBellmanOp P r γ Q₁ - optQBellmanOp P r γ Q₂‖ ≤ γ * ‖Q₁ - Q₂‖ :=
  norm_op_sub_le_of_mono_add_const hγ₀ (optQBellmanOp_mono P r hγ₀)
    (optQBellmanOp_add_const P r γ) Q₁ Q₂

/-- Continuity of `optQBellmanOp P r γ` for $\gamma \ge 0$. -/
theorem continuous_optQBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) : Continuous (optQBellmanOp P r γ) :=
  (lipschitzWith_of_norm_sub_le hγ₀ (norm_optQBellmanOp_sub_le P r hγ₀)).continuous

/-- For $\gamma \in [0, 1)$, `optQBellmanOp P r γ` is a $\gamma$-contraction on `S × A → ℝ`. -/
theorem contractingWith_optQBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (optQBellmanOp P r γ) :=
  contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_optQBellmanOp_sub_le P r hγ₀)

/-- Unique optimal action-value function $Q^* \in \mathbb{R}^{S \times A}$ for
$\gamma \in [0, 1)$. -/
def optQValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : S × A → ℝ :=
  (contractingWith_optQBellmanOp P r hγ₀ hγ₁).fixedPoint (optQBellmanOp P r γ)

/-- Definitional unfolding of `ProbabilityTheory.optQValue`. -/
lemma optQValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : optQValue P r hγ₀ hγ₁ =
    (contractingWith_optQBellmanOp P r hγ₀ hγ₁).fixedPoint (optQBellmanOp P r γ) := (rfl)

/-- Action-value Bellman optimality equation $\mathcal{T}^* Q^* = Q^*$ for `optQValue`. -/
@[simp, grind =] theorem optQBellmanOp_optQValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    optQBellmanOp P r γ (optQValue P r hγ₀ hγ₁) = optQValue P r hγ₀ hγ₁ :=
  (contractingWith_optQBellmanOp P r hγ₀ hγ₁).fixedPoint_isFixedPt

/-- Uniqueness of `optQValue` among fixed points of `optQBellmanOp`. -/
theorem optQValue_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Q : S × A → ℝ}
    (hQ : optQBellmanOp P r γ Q = Q) : Q = optQValue P r hγ₀ hγ₁ :=
  (contractingWith_optQBellmanOp P r hγ₀ hγ₁).fixedPoint_unique hQ

/-- Iterates of `optQBellmanOp` converge to `optQValue` from any initial $Q_0$. -/
theorem tendsto_iterate_optQBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (Q₀ : S × A → ℝ) :
    Filter.Tendsto (fun n ↦ (optQBellmanOp P r γ)^[n] Q₀) Filter.atTop
      (nhds (optQValue P r hγ₀ hγ₁)) :=
  (contractingWith_optQBellmanOp P r hγ₀ hγ₁).tendsto_iterate_fixedPoint Q₀

/-- Superharmonic verification principle: $\mathcal{T}^* Q \le Q \implies Q^* \le Q$. -/
theorem optQValue_le_of_optQBellmanOp_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Q : S × A → ℝ}
    (hQ : optQBellmanOp P r γ Q ≤ Q) : optQValue P r hγ₀ hγ₁ ≤ Q :=
  fixedPoint_le_of_op_le (optQBellmanOp_mono P r hγ₀)
    (contractingWith_optQBellmanOp P r hγ₀ hγ₁) hQ

/-- Subharmonic verification principle: $Q \le \mathcal{T}^* Q \implies Q \le Q^*$. -/
theorem le_optQValue_of_le_optQBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Q : S × A → ℝ}
    (hQ : Q ≤ optQBellmanOp P r γ Q) : Q ≤ optQValue P r hγ₀ hγ₁ :=
  le_fixedPoint_of_le_op (optQBellmanOp_mono P r hγ₀)
    (contractingWith_optQBellmanOp P r hγ₀ hγ₁) hQ

/-- Bellman residual error bound for `optQValue`. -/
theorem norm_sub_optQValue_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (Q : S × A → ℝ) :
    ‖Q - optQValue P r hγ₀ hγ₁‖ ≤ ‖optQBellmanOp P r γ Q - Q‖ / (1 - γ) :=
  norm_sub_fixedPoint_le hγ₀ (contractingWith_optQBellmanOp P r hγ₀ hγ₁) Q
end OptQBellmanContraction

section SeriesAndDuality
variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Infinite-horizon Neumann series representation
$Q^\pi(s, a) = \sum_{t = 0}^\infty \gamma^t (P_\pi^t r)(s, a)$ of `randPolicyQValue`. -/
theorem randPolicyQValue_eq_tsum {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    (sa : S × A) : randPolicyQValue P r hγ₀ hγ₁ π sa =
      ∑' t : ℕ, γ ^ t * ((saTransitionOp P π)^[t] (Function.uncurry r)) sa := by
  let Qser : S × A → ℝ := fun x ↦
    ∑' t : ℕ, γ ^ t * ((saTransitionOp P π)^[t] (Function.uncurry r)) x
  suffices hfix : randPolicyQBellmanOp P r γ π Qser = Qser from
    congr_fun (randPolicyQValue_unique P r hγ₀ hγ₁ π hfix).symm sa
  ext x
  have hsum : ∀ y : S × A,
      Summable (fun t : ℕ ↦ γ ^ t * ((saTransitionOp P π)^[t] (Function.uncurry r)) y) :=
    summable_pow_mul_iterate_saTransitionOp P hγ₀ hγ₁ π (Function.uncurry r)
  have hstep : saTransitionOp P π Qser x =
      ∑' t : ℕ, γ ^ t * ((saTransitionOp P π)^[t + 1] (Function.uncurry r)) x := by
    rw [saTransitionOp_apply]; simp_rw [Qser, ← tsum_mul_left]
    have hinter : ∀ s' : S,
        (∑ a' : A, ∑' t : ℕ, (P x.1 x.2 s').toReal * (π s' a').toReal *
          (γ ^ t * ((saTransitionOp P π)^[t] (Function.uncurry r)) (s', a'))) =
        ∑' t : ℕ, ∑ a' : A, (P x.1 x.2 s').toReal * (π s' a').toReal *
          (γ ^ t * ((saTransitionOp P π)^[t] (Function.uncurry r)) (s', a')) :=
      fun s' ↦ (Summable.tsum_finsetSum fun a' _ ↦ (hsum (s', a')).mul_left _).symm
    simp_rw [hinter]
    rw [← Summable.tsum_finsetSum fun s' _ ↦
      summable_sum fun a' _ ↦ (hsum (s', a')).mul_left _]
    refine tsum_congr fun t ↦ ?_
    calc
      ∑ s' : S, (∑ a' : A, (P x.1 x.2 s').toReal * (π s' a').toReal *
          (γ ^ t * ((saTransitionOp P π)^[t] (Function.uncurry r)) (s', a')))
        = γ ^ t * ∑ s' : S, ∑ a' : A, (P x.1 x.2 s').toReal * (π s' a').toReal *
            ((saTransitionOp P π)^[t] (Function.uncurry r)) (s', a') := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = γ ^ t * ((saTransitionOp P π)^[t + 1] (Function.uncurry r)) x := by
          rw [Function.iterate_succ_apply', saTransitionOp_apply]
  rw [randPolicyQBellmanOp_eq_uncurry_add_smul_saTransitionOp, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, hstep, ← tsum_mul_left]
  symm; dsimp only [Qser]; rw [(hsum x).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, Function.iterate_zero_apply]
  exact congrArg (Function.uncurry r x + ·) (tsum_congr fun t ↦ by rw [pow_succ']; ring)

/-- Exact $V$–$Q$ identity $Q^\pi(s, a) = B_\gamma(v^\pi)(s, a)$ linking `randPolicyQValue` to
`randPolicyValue`. -/
theorem randPolicyQValue_eq_bellmanActionVal {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    (sa : S × A) : randPolicyQValue P r hγ₀ hγ₁ π sa =
      bellmanActionVal P r γ (randPolicyValue P r hγ₀ hγ₁ π) sa.1 sa.2 := by
  have hfix : randPolicyQBellmanOp P r γ π
      (fun x ↦ bellmanActionVal P r γ (randPolicyValue P r hγ₀ hγ₁ π) x.1 x.2) =
      fun x ↦ bellmanActionVal P r γ (randPolicyValue P r hγ₀ hγ₁ π) x.1 x.2 := by
    ext x; rw [randPolicyQBellmanOp_apply, ← randPolicyBellmanOp_def]
    rw [randPolicyBellmanOp_randPolicyValue]
  exact congr_fun (randPolicyQValue_unique P r hγ₀ hγ₁ π hfix).symm sa

/-- Action expectation identity $\sum_{a \in A} \pi(a \mid s)\,Q^\pi(s, a) = v^\pi(s)$. -/
theorem sum_randPolicyQValue_eq_randPolicyValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (s : S) : ∑ a : A, (π s a).toReal * randPolicyQValue P r hγ₀ hγ₁ π (s, a) =
      randPolicyValue P r hγ₀ hγ₁ π s := by
  simp_rw [randPolicyQValue_eq_bellmanActionVal P r hγ₀ hγ₁ π (s, _)]
  rw [← randPolicyBellmanOp_apply, randPolicyBellmanOp_randPolicyValue]

/-- Exact $V$–$Q$ identity $Q^d(s, a) = B_\gamma(v^d)(s, a)$ linking `detPolicyQValue` to
`policyValue`. -/
theorem detPolicyQValue_eq_bellmanActionVal {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (d : S → A)
    (sa : S × A) : detPolicyQValue P r hγ₀ hγ₁ d sa =
      bellmanActionVal P r γ (policyValue P r hγ₀ hγ₁ d) sa.1 sa.2 := by
  rw [← randPolicyQValue_pure, randPolicyQValue_eq_bellmanActionVal, randPolicyValue_pure]

/-- Evaluating `detPolicyQValue` along `(s, d s)` recovers `policyValue` at `s`. -/
theorem detPolicyQValue_apply_self {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (d : S → A) (s : S) :
    detPolicyQValue P r hγ₀ hγ₁ d (s, d s) = policyValue P r hγ₀ hγ₁ d s := by
  rw [detPolicyQValue_eq_bellmanActionVal, ← policyBellmanOp_apply, policyBellmanOp_policyValue]

/-- Exact optimal $V$–$Q$ identity $Q^*(s, a) = B_\gamma(v^*)(s, a)$ linking `optQValue` to
`optValue`. -/
theorem optQValue_eq_bellmanActionVal [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (sa : S × A) : optQValue P r hγ₀ hγ₁ sa =
      bellmanActionVal P r γ (optValue P r hγ₀ hγ₁) sa.1 sa.2 := by
  have hfix : optQBellmanOp P r γ
      (fun x ↦ bellmanActionVal P r γ (optValue P r hγ₀ hγ₁) x.1 x.2) =
      fun x ↦ bellmanActionVal P r γ (optValue P r hγ₀ hγ₁) x.1 x.2 := by
    ext x; rw [optQBellmanOp_apply, ← optBellmanOp_def, optBellmanOp_optValue]
  exact congr_fun (optQValue_unique P r hγ₀ hγ₁ hfix).symm sa

/-- Action-supremum identity $\max_{a \in A} Q^*(s, a) = v^*(s)$. -/
theorem sup'_optQValue_eq_optValue [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    Finset.univ.sup' Finset.univ_nonempty (fun a ↦ optQValue P r hγ₀ hγ₁ (s, a)) =
      optValue P r hγ₀ hγ₁ s := by
  simp_rw [optQValue_eq_bellmanActionVal P r hγ₀ hγ₁ (s, _)]
  rw [← optBellmanOp_apply, optBellmanOp_optValue]

/-- Every randomized stationary policy satisfies $Q^\pi \le Q^*$ pointwise. -/
theorem randPolicyQValue_le_optQValue [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) : randPolicyQValue P r hγ₀ hγ₁ π ≤ optQValue P r hγ₀ hγ₁ := fun sa ↦ by
  rw [randPolicyQValue_eq_bellmanActionVal, optQValue_eq_bellmanActionVal]
  exact bellmanActionVal_mono P r hγ₀ (randPolicyValue_le_optValue P r hγ₀ hγ₁ π) sa.1 sa.2

/-- Every deterministic stationary policy satisfies $Q^d \le Q^*$ pointwise. -/
theorem detPolicyQValue_le_optQValue [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (d : S → A) : detPolicyQValue P r hγ₀ hγ₁ d ≤ optQValue P r hγ₀ hγ₁ := by
  rw [← randPolicyQValue_pure]
  exact randPolicyQValue_le_optQValue P r hγ₀ hγ₁ (fun s ↦ PMF.pure (d s))
end SeriesAndDuality

/-! ### Greedy Action-Value Policies and Witnesses -/

section GreedyQPolicyDefs

/-- A deterministic policy $d : S \to A$ is greedy with respect to $Q : S \times A \to \mathbb{R}$
if $Q(s, a) \le Q(s, d(s))$ for every $s \in S$ and $a \in A$. -/
def IsGreedyDetQPolicy {S A : Type*} (Q : S × A → ℝ) (d : S → A) : Prop :=
  ∀ s a, Q (s, a) ≤ Q (s, d s)

/-- Definitional unfolding of `ProbabilityTheory.IsGreedyDetQPolicy`. -/
lemma isGreedyDetQPolicy_def {S A : Type*} (Q : S × A → ℝ) (d : S → A) :
    IsGreedyDetQPolicy Q d = ∀ s a, Q (s, a) ≤ Q (s, d s) := (rfl)

/-- Pointwise maximization characterization of `ProbabilityTheory.IsGreedyDetQPolicy`. -/
@[simp, grind =] lemma isGreedyDetQPolicy_iff {S A : Type*} {Q : S × A → ℝ} {d : S → A} :
    IsGreedyDetQPolicy Q d ↔ ∀ s a, Q (s, a) ≤ Q (s, d s) := Iff.rfl

/-- Evaluating $Q$ along a deterministically greedy policy attains the finite action maximum. -/
lemma IsGreedyDetQPolicy.apply_eq_sup' {S A : Type*} [Fintype A] [Nonempty A]
    {Q : S × A → ℝ} {d : S → A} (hd : IsGreedyDetQPolicy Q d) (s : S) :
    Q (s, d s) = Finset.univ.sup' Finset.univ_nonempty (fun a ↦ Q (s, a)) :=
  le_antisymm (Finset.le_sup' (fun a ↦ Q (s, a)) (Finset.mem_univ (d s)))
    (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ hd s a)

/-- A randomized stationary policy $\pi : S \to \mathrm{PMF}(A)$ is greedy with respect to $Q$ if
its expected action value at each state equals $\max_{a \in A} Q(s, a)$. -/
def IsGreedyQPolicy {S A : Type*} [Fintype A] [Nonempty A] (Q : S × A → ℝ) (π : S → PMF A) :
    Prop := ∀ s, ∑ a : A, (π s a).toReal * Q (s, a) =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ Q (s, a))

/-- Definitional unfolding of `ProbabilityTheory.IsGreedyQPolicy`. -/
lemma isGreedyQPolicy_def {S A : Type*} [Fintype A] [Nonempty A] (Q : S × A → ℝ) (π : S → PMF A) :
    IsGreedyQPolicy Q π = ∀ s, ∑ a : A, (π s a).toReal * Q (s, a) =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ Q (s, a)) := (rfl)

/-- Expectation-supremum characterization of `ProbabilityTheory.IsGreedyQPolicy`. -/
@[simp, grind =] lemma isGreedyQPolicy_iff {S A : Type*} [Fintype A] [Nonempty A]
    {Q : S × A → ℝ} {π : S → PMF A} :
    IsGreedyQPolicy Q π ↔ ∀ s, ∑ a : A, (π s a).toReal * Q (s, a) =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ Q (s, a)) := Iff.rfl

/-- Support characterization: $\pi$ is greedy with respect to $Q$ if and only if every action in
the support of $\pi(s)$ maximizes $a \mapsto Q(s, a)$. -/
theorem isGreedyQPolicy_iff_support {S A : Type*} [Fintype A] [Nonempty A] {Q : S × A → ℝ}
    {π : S → PMF A} :
    IsGreedyQPolicy Q π ↔ ∀ s a, a ∈ (π s).support → ∀ b, Q (s, b) ≤ Q (s, a) := by
  rw [isGreedyQPolicy_iff]; refine forall_congr' fun s ↦ ?_
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun b ↦ Q (s, b))
  have hgap : M - ∑ a : A, (π s a).toReal * Q (s, a) =
      ∑ a : A, (π s a).toReal * (M - Q (s, a)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hnn : ∀ a ∈ (Finset.univ : Finset A), 0 ≤ (π s a).toReal * (M - Q (s, a)) :=
    fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (sub_nonneg.mpr (Finset.le_sup' (fun b ↦ Q (s, b)) (Finset.mem_univ a)))
  calc
    (∑ a : A, (π s a).toReal * Q (s, a) = M)
      ↔ M - ∑ a : A, (π s a).toReal * Q (s, a) = 0 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    _ ↔ ∀ a ∈ (Finset.univ : Finset A), (π s a).toReal * (M - Q (s, a)) = 0 := by
        rw [hgap, Finset.sum_eq_zero_iff_of_nonneg hnn]
    _ ↔ ∀ a, a ∈ (π s).support → ∀ b, Q (s, b) ≤ Q (s, a) := by
        refine ⟨fun h a ha b ↦ ?_, fun h a _ ↦ ?_⟩
        · have hne : (π s a).toReal ≠ 0 :=
            ENNReal.toReal_ne_zero.mpr ⟨(PMF.mem_support_iff (π s) a).mp ha, (π s).apply_ne_top a⟩
          have hsub : M - Q (s, a) = 0 :=
            (mul_eq_zero.mp (h a (Finset.mem_univ a))).resolve_left hne
          exact (Finset.le_sup' (fun c ↦ Q (s, c)) (Finset.mem_univ b)).trans_eq (by linarith)
        · by_cases ha : a ∈ (π s).support
          · have hM : M ≤ Q (s, a) := Finset.sup'_le Finset.univ_nonempty _ fun b _ ↦ h a ha b
            have hle : Q (s, a) ≤ M := Finset.le_sup' (fun b ↦ Q (s, b)) (Finset.mem_univ a)
            exact mul_eq_zero.mpr (Or.inr (by linarith))
          · simp [not_not.mp ((PMF.mem_support_iff (π s) a).not.mp ha)]

/-- Point-mass policy greediness reduces to `IsGreedyDetQPolicy`. -/
theorem isGreedyQPolicy_pure_iff {S A : Type*} [Fintype A] [Nonempty A] (Q : S × A → ℝ)
    (d : S → A) : IsGreedyQPolicy Q (fun s ↦ PMF.pure (d s)) ↔ IsGreedyDetQPolicy Q d := by
  rw [isGreedyQPolicy_iff_support, isGreedyDetQPolicy_iff]; simp

/-- Canonical deterministic greedy policy selecting a maximizer of $a \mapsto Q(s, a)$ at each
state $s \in S$. -/
def greedyDetQPolicy {S A : Type*} [Fintype A] [Nonempty A] (Q : S × A → ℝ) : S → A :=
  fun s ↦ (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a ↦ Q (s, a))).choose

/-- Definitional unfolding of `ProbabilityTheory.greedyDetQPolicy`. -/
lemma greedyDetQPolicy_def {S A : Type*} [Fintype A] [Nonempty A] (Q : S × A → ℝ) :
    greedyDetQPolicy Q =
      fun s ↦ (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a ↦ Q (s, a))).choose := (rfl)

/-- Evaluating $Q$ at `greedyDetQPolicy Q s` attains the action supremum at `s`. -/
lemma apply_greedyDetQPolicy {S A : Type*} [Fintype A] [Nonempty A] (Q : S × A → ℝ) (s : S) :
    Q (s, greedyDetQPolicy Q s) = Finset.univ.sup' Finset.univ_nonempty (fun a ↦ Q (s, a)) :=
  (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a ↦ Q (s, a))).choose_spec.2.symm

/-- `greedyDetQPolicy Q` is deterministically greedy with respect to $Q$. -/
theorem isGreedyDetQPolicy_greedyDetQPolicy {S A : Type*} [Fintype A] [Nonempty A]
    (Q : S × A → ℝ) : IsGreedyDetQPolicy Q (greedyDetQPolicy Q) := fun s a ↦ by
  rw [apply_greedyDetQPolicy Q s]; exact Finset.le_sup' (fun b ↦ Q (s, b)) (Finset.mem_univ a)

/-- Existence of a deterministic greedy policy on any finite nonempty action space. -/
theorem exists_isGreedyDetQPolicy {S A : Type*} [Finite A] [Nonempty A] (Q : S × A → ℝ) :
    ∃ d : S → A, IsGreedyDetQPolicy Q d := by
  cases nonempty_fintype A; exact ⟨greedyDetQPolicy Q, isGreedyDetQPolicy_greedyDetQPolicy Q⟩
end GreedyQPolicyDefs

section GreedyQOptimality
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- If $d$ is deterministically greedy with respect to $Q$, then
$\mathcal{T}^d Q = \mathcal{T}^* Q$. -/
theorem policyQBellmanOp_eq_optQBellmanOp_of_isGreedyDetQPolicy (γ : ℝ) {Q : S × A → ℝ}
    {d : S → A} (hd : IsGreedyDetQPolicy Q d) :
    policyQBellmanOp P r γ d Q = optQBellmanOp P r γ Q := by
  ext sa; simp only [policyQBellmanOp_apply, optQBellmanOp_apply, hd.apply_eq_sup']

/-- If $\pi$ is greedy with respect to $Q$, then $\mathcal{T}^\pi Q = \mathcal{T}^* Q$. -/
theorem randPolicyQBellmanOp_eq_optQBellmanOp_of_isGreedyQPolicy (γ : ℝ) {Q : S × A → ℝ}
    {π : S → PMF A} (hπ : IsGreedyQPolicy Q π) :
    randPolicyQBellmanOp P r γ π Q = optQBellmanOp P r γ Q := by
  ext sa; simp only [randPolicyQBellmanOp_apply, optQBellmanOp_apply, isGreedyQPolicy_iff.mp hπ]

/-- Any randomized policy greedy with respect to `optQValue` attains `optQValue`. -/
theorem randPolicyQValue_eq_optQValue_of_isGreedyQPolicy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → PMF A} (hπ : IsGreedyQPolicy (optQValue P r hγ₀ hγ₁) π) :
    randPolicyQValue P r hγ₀ hγ₁ π = optQValue P r hγ₀ hγ₁ := by
  symm; apply randPolicyQValue_unique
  rw [randPolicyQBellmanOp_eq_optQBellmanOp_of_isGreedyQPolicy P r γ hπ, optQBellmanOp_optQValue]

/-- Any deterministic policy greedy with respect to `optQValue` attains `optQValue`. -/
theorem detPolicyQValue_eq_optQValue_of_isGreedyDetQPolicy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {d : S → A} (hd : IsGreedyDetQPolicy (optQValue P r hγ₀ hγ₁) d) :
    detPolicyQValue P r hγ₀ hγ₁ d = optQValue P r hγ₀ hγ₁ := by
  symm; apply detPolicyQValue_unique
  rw [policyQBellmanOp_eq_optQBellmanOp_of_isGreedyDetQPolicy P r γ hd, optQBellmanOp_optQValue]

/-- Equivalence between deterministic greediness for $Q^*$ and state-value greediness for
$v^*$. -/
theorem isGreedyDetQPolicy_optQValue_iff_isGreedyPolicy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (d : S → A) : IsGreedyDetQPolicy (optQValue P r hγ₀ hγ₁) d ↔
      IsGreedyPolicy P r γ (optValue P r hγ₀ hγ₁) d := by
  rw [isGreedyDetQPolicy_iff, isGreedyPolicy_iff_forall]
  simp_rw [optQValue_eq_bellmanActionVal P r hγ₀ hγ₁]

/-- Existence of a deterministic stationary policy attaining `optQValue`. -/
theorem exists_detPolicyQValue_eq_optQValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ d : S → A, detPolicyQValue P r hγ₀ hγ₁ d = optQValue P r hγ₀ hγ₁ :=
  ⟨greedyDetQPolicy (optQValue P r hγ₀ hγ₁),
    detPolicyQValue_eq_optQValue_of_isGreedyDetQPolicy P r hγ₀ hγ₁
      (isGreedyDetQPolicy_greedyDetQPolicy (optQValue P r hγ₀ hγ₁))⟩
end GreedyQOptimality

section FinTwoQWitnesses

/-- Nontrivial positive witness on `Fin 2` satisfying `IsGreedyDetQPolicy`. -/
theorem exists_isGreedyDetQPolicy_fin_two :
    ∃ (Q : Fin 2 × Fin 2 → ℝ) (d : Fin 2 → Fin 2), IsGreedyDetQPolicy Q d := by
  refine ⟨fun sa ↦ if sa.2 = 1 then 1 else 0, fun _ ↦ 1, fun s a ↦ ?_⟩
  fin_cases a <;> simp

/-- Nontrivial negative witness on `Fin 2` violating `IsGreedyDetQPolicy`. -/
theorem exists_not_isGreedyDetQPolicy_fin_two :
    ∃ (Q : Fin 2 × Fin 2 → ℝ) (d : Fin 2 → Fin 2), ¬ IsGreedyDetQPolicy Q d := by
  refine ⟨fun sa ↦ if sa.2 = 1 then 1 else 0, fun _ ↦ 0, ?_⟩
  rw [isGreedyDetQPolicy_iff]; push Not; exact ⟨0, 1, by simp⟩

/-- Nontrivial positive witness on `Fin 2` satisfying `IsGreedyQPolicy`. -/
theorem exists_isGreedyQPolicy_fin_two :
    ∃ (Q : Fin 2 × Fin 2 → ℝ) (π : Fin 2 → PMF (Fin 2)), IsGreedyQPolicy Q π := by
  obtain ⟨Q, d, hd⟩ := exists_isGreedyDetQPolicy_fin_two
  exact ⟨Q, fun s ↦ PMF.pure (d s), (isGreedyQPolicy_pure_iff Q d).mpr hd⟩

/-- Nontrivial negative witness on `Fin 2` violating `IsGreedyQPolicy`. -/
theorem exists_not_isGreedyQPolicy_fin_two :
    ∃ (Q : Fin 2 × Fin 2 → ℝ) (π : Fin 2 → PMF (Fin 2)), ¬ IsGreedyQPolicy Q π := by
  obtain ⟨Q, d, hd⟩ := exists_not_isGreedyDetQPolicy_fin_two
  exact ⟨Q, fun s ↦ PMF.pure (d s), mt (isGreedyQPolicy_pure_iff Q d).mp hd⟩
end FinTwoQWitnesses

end ProbabilityTheory

end
end
