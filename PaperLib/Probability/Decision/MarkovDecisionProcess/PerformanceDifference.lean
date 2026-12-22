module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.ActionValue
public import PaperLib.Probability.Decision.MarkovDecisionProcess.LinearProgramming
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.Analysis.InnerProductSpace.Basic
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discounted Markov Decision Processes: Performance Difference and Policy-Perturbation Bounds

Operator-theoretic and information-theoretic perturbation bounds for infinite-horizon discounted
Markov decision processes on finite state and action spaces:

1. **Advantage and normalized discounted state distribution**:
   `ProbabilityTheory.randPolicyAdvantage` ($A_r^\pi(s, a) = Q_r^\pi(s, a) - V_r^\pi(s)$) and
   `ProbabilityTheory.discountedStateDist` ($d_\mu^\pi(s) = (1 - \gamma) \rho_\pi(s)$), with
   zero-mean advantage under $\pi$, normalization $\sum_s d_\mu^\pi(s) = \sum_s \mu(s)$, and the
   discounted occupancy balance identity.
2. **Performance Difference Lemma (Kakade–Langford 2002)**:
   `ProbabilityTheory.sum_mul_randPolicyValue_sub_eq_sum_discountedStateDist_advantage` expressing
   $\sum_s \mu(s)(V_r^{\pi'}(s) - V_r^\pi(s))$ as
   $(1 - \gamma)^{-1} \mathbb{E}_{s \sim d_\mu^{\pi'}, a \sim \pi'}[A_r^\pi(s, a)]$.
3. **Occupancy-measure $\ell_1$ and KL perturbation bounds (Achiam et al. 2017)**:
   `ProbabilityTheory.sum_abs_discountedStateDist_sub_le` and
   `ProbabilityTheory.sum_abs_discountedStateDist_sub_le_sqrt_klDiv` via Pinsker's inequality and
   Cauchy–Schwarz, together with `ProbabilityTheory.abs_policyReturn_sub_surrogate_le` and
   `ProbabilityTheory.abs_policyReturn_sub_importance_surrogate_le` bounding the surrogate error by
   $\gamma \varepsilon \sqrt{2\delta} / (1 - \gamma)^2$.

## Main declarations

- `ProbabilityTheory.randPolicyAdvantage`, `ProbabilityTheory.randPolicyAdvantage_def`,
  `ProbabilityTheory.randPolicyAdvantage_apply`,
  `ProbabilityTheory.sum_randPolicyAdvantage_eq_zero`,
  `ProbabilityTheory.randPolicyAdvantage_eq_bellmanActionVal_sub`.
- `ProbabilityTheory.discountedStateDist`, `ProbabilityTheory.discountedStateDist_def`,
  `ProbabilityTheory.discountedStateDist_apply`, `ProbabilityTheory.discountedStateDist_nonneg`,
  `ProbabilityTheory.sum_discountedStateDist_eq`, `ProbabilityTheory.discountedStateDist_flow_eq`,
  `ProbabilityTheory.sum_discountedStateDist_mul_reward`.
- `ProbabilityTheory.sum_mul_randPolicyValue_sub_eq_sum_discountedStateDist_advantage`.
- `ProbabilityTheory.sum_abs_discountedStateDist_sub_le`,
  `ProbabilityTheory.sum_abs_discountedStateDist_sub_le_sqrt_klDiv`,
  `ProbabilityTheory.abs_policyReturn_sub_surrogate_le`,
  `ProbabilityTheory.abs_policyReturn_sub_importance_surrogate_le`.

## References

* Linrui Zhang, Li Shen, Long Yang, Shixiang Chen, Bo Yuan, et al., *Penalized Proximal Policy
  Optimization for Safe Reinforcement Learning*, arXiv:2205.11814 (2022) (source licensed under
  CC BY 4.0).
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Advantage Function and Normalized Discounted State Distribution -/

section AdvantageAndStateDist
variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- State-action advantage function $A_r^\pi(s, a) = Q_r^\pi(s, a) - V_r^\pi(s)$ of a randomized
stationary policy $\pi : S \to \mathrm{PMF}(A)$ for $\gamma \in [0, 1)$. -/
def randPolicyAdvantage {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (s : S) (a : A) :
    ℝ :=
  randPolicyQValue P r hγ₀ hγ₁ π (s, a) - randPolicyValue P r hγ₀ hγ₁ π s

/-- Definitional unfolding of `ProbabilityTheory.randPolicyAdvantage`. -/
lemma randPolicyAdvantage_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    randPolicyAdvantage P r hγ₀ hγ₁ π =
      fun s a ↦ randPolicyQValue P r hγ₀ hγ₁ π (s, a) - randPolicyValue P r hγ₀ hγ₁ π s := (rfl)

/-- Pointwise evaluation formula for `ProbabilityTheory.randPolicyAdvantage`. -/
@[simp, grind =] lemma randPolicyAdvantage_apply {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (s : S) (a : A) :
    randPolicyAdvantage P r hγ₀ hγ₁ π s a =
      randPolicyQValue P r hγ₀ hγ₁ π (s, a) - randPolicyValue P r hγ₀ hγ₁ π s := (rfl)

/-- Bellman one-step representation $A_r^\pi(s, a) = B_\gamma(V_r^\pi)(s, a) - V_r^\pi(s)$. -/
theorem randPolicyAdvantage_eq_bellmanActionVal_sub {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (s : S) (a : A) :
    randPolicyAdvantage P r hγ₀ hγ₁ π s a =
      bellmanActionVal P r γ (randPolicyValue P r hγ₀ hγ₁ π) s a -
        randPolicyValue P r hγ₀ hγ₁ π s := by
  rw [randPolicyAdvantage_apply, randPolicyQValue_eq_bellmanActionVal]

/-- Under policy $\pi$, the expected advantage at every state vanishes:
$\sum_{a \in A} \pi(a \mid s)\,A_r^\pi(s, a) = 0$. -/
theorem sum_randPolicyAdvantage_eq_zero {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (s : S) :
    ∑ a : A, (π s a).toReal * randPolicyAdvantage P r hγ₀ hγ₁ π s a = 0 := by
  simp only [randPolicyAdvantage_apply, mul_sub, Finset.sum_sub_distrib,
    sum_randPolicyQValue_eq_randPolicyValue, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul,
    sub_self]

/-- Normalized discounted future state distribution
$d_\mu^\pi(s) = (1 - \gamma) \rho_\pi(s)$ for $\gamma \in [0, 1)$. -/
def discountedStateDist {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : S → ℝ) (π : S → PMF A)
    (s : S) : ℝ :=
  (1 - γ) * stateOccupancy P hγ₀ hγ₁ μ π s

/-- Definitional unfolding of `ProbabilityTheory.discountedStateDist`. -/
lemma discountedStateDist_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : S → ℝ) (π : S → PMF A) :
    discountedStateDist P hγ₀ hγ₁ μ π =
      fun s ↦ (1 - γ) * stateOccupancy P hγ₀ hγ₁ μ π s := (rfl)

/-- Pointwise evaluation formula for `ProbabilityTheory.discountedStateDist`. -/
@[simp, grind =] lemma discountedStateDist_apply {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : S → ℝ)
    (π : S → PMF A) (s : S) :
    discountedStateDist P hγ₀ hγ₁ μ π s = (1 - γ) * stateOccupancy P hγ₀ hγ₁ μ π s := (rfl)

/-- For $\mu \ge 0$ and $\gamma \in [0, 1)$, `discountedStateDist` is pointwise nonnegative. -/
theorem discountedStateDist_nonneg {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {μ : S → ℝ}
    (hμ : ∀ s, 0 ≤ μ s) (π : S → PMF A) (s : S) :
    0 ≤ discountedStateDist P hγ₀ hγ₁ μ π s :=
  mul_nonneg (sub_nonneg.mpr hγ₁.le) (stateOccupancy_nonneg P hγ₀ hγ₁ hμ π s)

/-- Discounted flow balance identity:
$d_\mu^\pi(s') = (1 - \gamma)\mu(s')
  + \gamma \sum_{s, a} d_\mu^\pi(s)\,\pi(a \mid s)\,P(s' \mid s, a)$. -/
theorem discountedStateDist_flow_eq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : S → ℝ)
    (π : S → PMF A) (s' : S) :
    discountedStateDist P hγ₀ hγ₁ μ π s' =
      (1 - γ) * μ s' + γ * ∑ s : S, ∑ a : A,
        discountedStateDist P hγ₀ hγ₁ μ π s * (π s a).toReal * (P s a s').toReal := by
  have hflow := stateOccupancy_flow_eq P hγ₀ hγ₁ μ π s'
  have hmul : (1 - γ) * (stateOccupancy P hγ₀ hγ₁ μ π s' -
      γ * ∑ s : S, ∑ a : A,
        stateOccupancy P hγ₀ hγ₁ μ π s * (π s a).toReal * (P s a s').toReal) =
      (1 - γ) * μ s' := congr_arg ((1 - γ) * ·) hflow
  have hsum : γ * ∑ s : S, ∑ a : A,
      (1 - γ) * stateOccupancy P hγ₀ hγ₁ μ π s * (π s a).toReal * (P s a s').toReal =
      (1 - γ) * (γ * ∑ s : S, ∑ a : A,
        stateOccupancy P hγ₀ hγ₁ μ π s * (π s a).toReal * (P s a s').toReal) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [discountedStateDist_apply]
  linarith

/-- Total mass conservation $\sum_{s \in S} d_\mu^\pi(s) = \sum_{s \in S} \mu(s)$. -/
theorem sum_discountedStateDist_eq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : S → ℝ)
    (π : S → PMF A) :
    ∑ s : S, discountedStateDist P hγ₀ hγ₁ μ π s = ∑ s : S, μ s := by
  have hne : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  have hsum : (1 - γ) * ∑ s' : S, discountedStateDist P hγ₀ hγ₁ μ π s' =
      (1 - γ) * ∑ s' : S, μ s' := by
    calc
      (1 - γ) * ∑ s' : S, discountedStateDist P hγ₀ hγ₁ μ π s'
        = ∑ s' : S, discountedStateDist P hγ₀ hγ₁ μ π s' -
            γ * ∑ s' : S, discountedStateDist P hγ₀ hγ₁ μ π s' := by ring
      _ = ∑ s' : S, ((1 - γ) * μ s' + γ * ∑ s : S, ∑ a : A,
            discountedStateDist P hγ₀ hγ₁ μ π s * (π s a).toReal * (P s a s').toReal) -
          γ * ∑ s' : S, discountedStateDist P hγ₀ hγ₁ μ π s' := by
          congr 1
          exact Finset.sum_congr rfl fun s' _ ↦ discountedStateDist_flow_eq P hγ₀ hγ₁ μ π s'
      _ = (1 - γ) * ∑ s' : S, μ s' +
          γ * (∑ s' : S, ∑ s : S, ∑ a : A,
            discountedStateDist P hγ₀ hγ₁ μ π s * (π s a).toReal * (P s a s').toReal -
            ∑ s : S, discountedStateDist P hγ₀ hγ₁ μ π s) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ = (1 - γ) * ∑ s' : S, μ s' := by
          have hinner : ∑ s' : S, ∑ s : S, ∑ a : A,
              discountedStateDist P hγ₀ hγ₁ μ π s * (π s a).toReal * (P s a s').toReal =
              ∑ s : S, discountedStateDist P hγ₀ hγ₁ μ π s := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.sum_comm]
            simp only [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
          rw [hinner, sub_self, mul_zero, add_zero]
  exact mul_left_cancel₀ hne hsum

/-- Normalized occupancy return identity:
$\sum_{s, a} d_\mu^\pi(s)\,\pi(a \mid s)\,r(s, a) = (1 - \gamma) \sum_s \mu(s)\,V_r^\pi(s)$. -/
theorem sum_discountedStateDist_mul_reward {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : S → ℝ)
    (π : S → PMF A) :
    ∑ s : S, ∑ a : A, discountedStateDist P hγ₀ hγ₁ μ π s * (π s a).toReal * r s a =
      (1 - γ) * ∑ s : S, μ s * randPolicyValue P r hγ₀ hγ₁ π s := by
  have h := sum_policyOccupancyFlow_mul_reward P r hγ₀ hγ₁ μ π
  have hmul := congr_arg ((1 - γ) * ·) h
  simp only [discountedStateDist_apply, policyOccupancyFlow_apply, Finset.mul_sum] at hmul ⊢
  convert hmul using 2 with s _
  refine Finset.sum_congr rfl fun a _ ↦ by ring

end AdvantageAndStateDist

/-! ### Performance Difference Lemma -/

section PerformanceDifference
variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- **Performance Difference Lemma (Kakade–Langford 2002)**: for any two randomized stationary
policies $\pi, \pi' : S \to \mathrm{PMF}(A)$ and $\gamma \in [0, 1)$,
$$\sum_{s \in S} \mu(s)\bigl(V_r^{\pi'}(s) - V_r^\pi(s)\bigr)
  = \frac{1}{1 - \gamma} \sum_{s \in S} d_\mu^{\pi'}(s)
    \sum_{a \in A} \pi'(a \mid s)\,A_r^\pi(s, a).$$ -/
theorem sum_mul_randPolicyValue_sub_eq_sum_discountedStateDist_advantage
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : S → ℝ) (π π' : S → PMF A) :
    ∑ s : S, μ s * (randPolicyValue P r hγ₀ hγ₁ π' s - randPolicyValue P r hγ₀ hγ₁ π s) =
      (1 - γ)⁻¹ * ∑ s : S, discountedStateDist P hγ₀ hγ₁ μ π' s *
        ∑ a : A, (π' s a).toReal * randPolicyAdvantage P r hγ₀ hγ₁ π s a := by
  have hne : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  set V := randPolicyValue P r hγ₀ hγ₁ π
  set V' := randPolicyValue P r hγ₀ hγ₁ π'
  set d' := discountedStateDist P hγ₀ hγ₁ μ π'
  have hV' : ∀ s : S, V' s = ∑ a : A, (π' s a).toReal *
      (r s a + γ * ∑ s' : S, (P s a s').toReal * V' s') := fun s ↦ by
    have hfix := congr_fun (randPolicyBellmanOp_randPolicyValue P r hγ₀ hγ₁ π') s
    simpa only [V', randPolicyBellmanOp_apply, bellmanActionVal_def] using hfix.symm
  have hQ : ∀ s a, randPolicyQValue P r hγ₀ hγ₁ π (s, a) =
      r s a + γ * ∑ s' : S, (P s a s').toReal * V s' := fun s a ↦ by
    rw [randPolicyQValue_eq_bellmanActionVal, bellmanActionVal_def]
  have hscale : (1 - γ) * ∑ s' : S, μ s' * (V' s' - V s') =
      ∑ s : S, d' s * ∑ a : A, (π' s a).toReal * randPolicyAdvantage P r hγ₀ hγ₁ π s a := by
    have hflow : ∀ s' : S, (1 - γ) * μ s' = d' s' - γ * ∑ s : S, ∑ a : A,
        d' s * (π' s a).toReal * (P s a s').toReal := fun s' ↦ by
      linarith [discountedStateDist_flow_eq P hγ₀ hγ₁ μ π' s']
    calc
      (1 - γ) * ∑ s' : S, μ s' * (V' s' - V s')
        = ∑ s' : S, ((1 - γ) * μ s') * (V' s' - V s') := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ s' : S, (d' s' - γ * ∑ s : S, ∑ a : A,
            d' s * (π' s a).toReal * (P s a s').toReal) * (V' s' - V s') :=
            Finset.sum_congr rfl fun s' _ ↦ by rw [hflow s']
      _ = ∑ s' : S, d' s' * (V' s' - V s') -
            γ * ∑ s' : S, ∑ s : S, ∑ a : A,
              d' s * (π' s a).toReal * (P s a s').toReal * (V' s' - V s') := by
            simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
            congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ s : S, d' s * V' s - ∑ s : S, d' s * V s -
            γ * ∑ s : S, ∑ a : A, d' s * (π' s a).toReal *
              ∑ s' : S, (P s a s').toReal * (V' s' - V s') := by
            rw [Finset.sum_comm]
            have hswap : ∑ s : S, ∑ s' : S, ∑ a : A,
                d' s * (π' s a).toReal * (P s a s').toReal * (V' s' - V s') =
                ∑ s : S, ∑ a : A, d' s * (π' s a).toReal *
                  ∑ s' : S, (P s a s').toReal * (V' s' - V s') := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hswap]
            simp only [mul_sub, Finset.sum_sub_distrib]
      _ = ∑ s : S, d' s * ∑ a : A, (π' s a).toReal *
            (randPolicyQValue P r hγ₀ hγ₁ π (s, a) - V s) := by
            have hterm : ∀ s : S,
                d' s * V' s - d' s * V s -
                  γ * ∑ a : A, d' s * (π' s a).toReal *
                    ∑ s' : S, (P s a s').toReal * (V' s' - V s') =
                d' s * ∑ a : A, (π' s a).toReal *
                  (randPolicyQValue P r hγ₀ hγ₁ π (s, a) - V s) := fun s ↦ by
              have hVs : V s = ∑ a : A, (π' s a).toReal * V s := by
                rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
              rw [hV' s]
              nth_rw 1 [hVs]
              simp only [Finset.mul_sum]
              rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [hQ s a]
              simp only [Finset.mul_sum, mul_add, mul_sub]
              rw [sub_right_comm]
              congr 1
              rw [add_sub_assoc]
              congr 1
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun s' _ ↦ by ring
            calc
              ∑ s : S, d' s * V' s - ∑ s : S, d' s * V s -
                  γ * ∑ s : S, ∑ a : A, d' s * (π' s a).toReal *
                    ∑ s' : S, (P s a s').toReal * (V' s' - V s')
                = ∑ s : S, (d' s * V' s - d' s * V s) -
                    ∑ s : S, γ * ∑ a : A, d' s * (π' s a).toReal *
                      ∑ s' : S, (P s a s').toReal * (V' s' - V s') := by
                    rw [Finset.sum_sub_distrib, Finset.mul_sum]
              _ = ∑ s : S, (d' s * V' s - d' s * V s -
                    γ * ∑ a : A, d' s * (π' s a).toReal *
                      ∑ s' : S, (P s a s').toReal * (V' s' - V s')) :=
                    (Finset.sum_sub_distrib _ _).symm
              _ = ∑ s : S, d' s * ∑ a : A, (π' s a).toReal *
                    (randPolicyQValue P r hγ₀ hγ₁ π (s, a) - V s) :=
                    Finset.sum_congr rfl fun s _ ↦ hterm s
  rw [← hscale, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

end PerformanceDifference

/-! ### Occupancy-Measure Perturbation and Surrogate Approximation Bounds -/

section PolicyPerturbation
variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S)

/-- **Occupancy-measure $\ell_1$ perturbation bound (Achiam et al. 2017, Lemma 1)**: for $\mu \ge 0$
and $\gamma \in [0, 1)$,
$$\sum_{s \in S} \bigl|d_\mu^{\pi'}(s) - d_\mu^\pi(s)\bigr|
  \le \frac{\gamma}{1 - \gamma} \sum_{s \in S} d_\mu^\pi(s)
    \sum_{a \in A} \bigl|\pi'(a \mid s) - \pi(a \mid s)\bigr|.$$ -/
theorem sum_abs_discountedStateDist_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) (π π' : S → PMF A) :
    ∑ s : S, |discountedStateDist P hγ₀ hγ₁ μ π' s - discountedStateDist P hγ₀ hγ₁ μ π s| ≤
      γ / (1 - γ) * ∑ s : S, discountedStateDist P hγ₀ hγ₁ μ π s *
        ∑ a : A, |(π' s a).toReal - (π s a).toReal| := by
  have hpos : 0 < 1 - γ := sub_pos.mpr hγ₁
  set d := discountedStateDist P hγ₀ hγ₁ μ π
  set d' := discountedStateDist P hγ₀ hγ₁ μ π'
  have hd_nn : ∀ s, 0 ≤ d s := discountedStateDist_nonneg P hγ₀ hγ₁ hμ π
  have hstep : ∑ s' : S, |d' s' - d s'| ≤
      γ * ∑ s : S, |d' s - d s| +
        γ * ∑ s : S, d s * ∑ a : A, |(π' s a).toReal - (π s a).toReal| := by
    have hpt : ∀ s' : S, |d' s' - d s'| ≤
        γ * ∑ s : S, ∑ a : A, |d' s - d s| * (π' s a).toReal * (P s a s').toReal +
        γ * ∑ s : S, ∑ a : A, d s * |(π' s a).toReal - (π s a).toReal| * (P s a s').toReal :=
      fun s' ↦ by
        have hdiff : d' s' - d s' =
            γ * ∑ s : S, ∑ a : A, (d' s - d s) * ((π' s a).toReal * (P s a s').toReal) +
            γ * ∑ s : S, ∑ a : A, d s * ((π' s a).toReal - (π s a).toReal) * (P s a s').toReal := by
          have hf1 := discountedStateDist_flow_eq P hγ₀ hγ₁ μ π' s'
          have hf2 := discountedStateDist_flow_eq P hγ₀ hγ₁ μ π s'
          change discountedStateDist P hγ₀ hγ₁ μ π' s' -
            discountedStateDist P hγ₀ hγ₁ μ π s' =
            γ * ∑ s : S, ∑ a : A,
              (discountedStateDist P hγ₀ hγ₁ μ π' s - discountedStateDist P hγ₀ hγ₁ μ π s) *
                ((π' s a).toReal * (P s a s').toReal) +
            γ * ∑ s : S, ∑ a : A,
              discountedStateDist P hγ₀ hγ₁ μ π s *
                ((π' s a).toReal - (π s a).toReal) * (P s a s').toReal
          rw [hf1, hf2]
          simp only [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← mul_add,
            ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hdiff]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg hγ₀]
          refine mul_le_mul_of_nonneg_left ?_ hγ₀
          refine (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _).trans_eq ?_)
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
            mul_assoc]
        · rw [abs_mul, abs_of_nonneg hγ₀]
          refine mul_le_mul_of_nonneg_left ?_ hγ₀
          refine (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _).trans_eq ?_)
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hd_nn s), abs_of_nonneg ENNReal.toReal_nonneg]
    calc
      ∑ s' : S, |d' s' - d s'|
        ≤ ∑ s' : S, (γ * ∑ s : S, ∑ a : A, |d' s - d s| * (π' s a).toReal * (P s a s').toReal +
            γ * ∑ s : S, ∑ a : A, d s * |(π' s a).toReal - (π s a).toReal| * (P s a s').toReal) :=
            Finset.sum_le_sum fun s' _ ↦ hpt s'
      _ = γ * ∑ s' : S, ∑ s : S, ∑ a : A, |d' s - d s| * (π' s a).toReal * (P s a s').toReal +
          γ * ∑ s' : S, ∑ s : S, ∑ a : A,
            d s * |(π' s a).toReal - (π s a).toReal| * (P s a s').toReal := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = γ * ∑ s : S, |d' s - d s| +
          γ * ∑ s : S, d s * ∑ a : A, |(π' s a).toReal - (π s a).toReal| := by
            congr 1
            · congr 1; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [Finset.sum_comm]
              simp only [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
            · congr 1; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  linarith

private lemma sum_abs_pmf_sub_sq_le_two_mul_klDiv [MeasurableSpace A] [MeasurableSingletonClass A]
    (p q : PMF A) (hpq : ∀ a, q a = 0 → p a = 0) :
    (∑ a : A, |(p a).toReal - (q a).toReal|) ^ 2 ≤
      2 * (InformationTheory.klDiv p.toMeasure q.toMeasure).toReal := by
  have hpq_ac : MeasureTheory.Measure.AbsolutelyContinuous p.toMeasure q.toMeasure := by
    refine MeasureTheory.Measure.AbsolutelyContinuous.mk fun s _ hqs ↦ ?_
    rw [PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_apply, tsum_fintype] at hqs ⊢
    have hq0 : ∀ x ∈ s, q x = 0 := fun x hx ↦ by
      have hle : s.indicator (fun y ↦ q y) x ≤ ∑ y : A, s.indicator (fun y ↦ q y) y :=
        Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ x)
      rw [hqs, Set.indicator_of_mem hx] at hle
      exact le_antisymm hle bot_le
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : x ∈ s
    · simp [hx, hpq x (hq0 x hx)]
    · simp [hx]
  have htop : InformationTheory.klDiv p.toMeasure q.toMeasure ≠ ⊤ :=
    InformationTheory.klDiv_ne_top hpq_ac MeasureTheory.Integrable.of_finite
  classical
  let Spos : Set A := {a | (q a).toReal ≤ (p a).toReal}
  have hSpos : MeasurableSet Spos := Set.toFinite Spos |>.measurableSet
  have hsplit : ∑ a : A, |(p a).toReal - (q a).toReal| =
      2 * (p.toMeasure.real Spos - q.toMeasure.real Spos) := by
    have hreal (r : PMF A) (U : Set A) (hU : MeasurableSet U) :
        r.toMeasure.real U = ∑ a : A, if a ∈ U then (r a).toReal else 0 := by
      rw [MeasureTheory.Measure.real, r.toMeasure_apply hU, tsum_fintype,
        ENNReal.toReal_sum fun a _ ↦ by
          by_cases ha : a ∈ U <;> simp [ha, r.apply_ne_top]]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a ∈ U <;> simp [ha]
    have hcompl : (∑ a : A, if a ∈ Spos then (p a).toReal else 0) +
        (∑ a : A, if a ∉ Spos then (p a).toReal else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      simp [ite_add_ite]
    have hcomplq : (∑ a : A, if a ∈ Spos then (q a).toReal else 0) +
        (∑ a : A, if a ∉ Spos then (q a).toReal else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      simp [ite_add_ite]
    rw [hreal p Spos hSpos, hreal q Spos hSpos]
    have hsum_abs : ∑ a : A, |(p a).toReal - (q a).toReal| =
        ((∑ a : A, if a ∈ Spos then (p a).toReal else 0) -
          (∑ a : A, if a ∈ Spos then (q a).toReal else 0)) +
        ((∑ a : A, if a ∉ Spos then (q a).toReal else 0) -
          (∑ a : A, if a ∉ Spos then (p a).toReal else 0)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a ∈ Spos
      · have hle : (q a).toReal ≤ (p a).toReal := ha
        simp [ha, abs_of_nonneg (sub_nonneg.mpr hle)]
      · have hlt : (p a).toReal < (q a).toReal := not_le.mp ha
        simp [ha, abs_of_neg (sub_neg.mpr hlt)]
    linarith
  have hpinsker := TauCeti.two_mul_sq_measureReal_sub_le_klDiv
    (μ := p.toMeasure) (ν := q.toMeasure) hSpos
  have hreal_pinsker :
      2 * (p.toMeasure.real Spos - q.toMeasure.real Spos) ^ 2 ≤
        (InformationTheory.klDiv p.toMeasure q.toMeasure).toReal := by
    have h := ENNReal.toReal_mono htop hpinsker
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  rw [hsplit]
  nlinarith

/-- **Occupancy-measure KL perturbation bound (Achiam et al. 2017, Lemma 3)**: for a probability
distribution $\mu$ ($\mu \ge 0$, $\sum_s \mu(s) = 1$), $\gamma \in [0, 1)$, and policies
$\pi, \pi' : S \to \mathrm{PMF}(A)$ with $\pi(s)\ a = 0 \implies \pi'(s)\ a = 0$ whenever
$0 < d_\mu^\pi(s)$,
$$\sum_{s \in S} \bigl|d_\mu^{\pi'}(s) - d_\mu^\pi(s)\bigr|
  \le \frac{\gamma}{1 - \gamma}
    \sqrt{2 \sum_{s \in S} d_\mu^\pi(s)\,D_{\mathrm{KL}}\bigl(\pi'(\cdot \mid s) \parallel
      \pi(\cdot \mid s)\bigr)}.$$ -/
theorem sum_abs_discountedStateDist_sub_le_sqrt_klDiv [MeasurableSpace A]
    [MeasurableSingletonClass A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {μ : S → ℝ}
    (hμ : ∀ s, 0 ≤ μ s) (hμ_sum : ∑ s : S, μ s = 1) {π π' : S → PMF A}
    (hac : ∀ s a, 0 < discountedStateDist P hγ₀ hγ₁ μ π s → π s a = 0 → π' s a = 0) :
    ∑ s : S, |discountedStateDist P hγ₀ hγ₁ μ π' s - discountedStateDist P hγ₀ hγ₁ μ π s| ≤
      γ / (1 - γ) * Real.sqrt (2 * ∑ s : S, discountedStateDist P hγ₀ hγ₁ μ π s *
        (InformationTheory.klDiv (π' s).toMeasure (π s).toMeasure).toReal) := by
  set d := discountedStateDist P hγ₀ hγ₁ μ π
  have hd_nn : ∀ s, 0 ≤ d s := discountedStateDist_nonneg P hγ₀ hγ₁ hμ π
  have hd_sum : ∑ s : S, d s = 1 :=
    (sum_discountedStateDist_eq P hγ₀ hγ₁ μ π).trans hμ_sum
  have hcs : (∑ s : S, d s * ∑ a : A, |(π' s a).toReal - (π s a).toReal|) ^ 2 ≤
      (∑ s : S, d s) *
        (∑ s : S, d s * (∑ a : A, |(π' s a).toReal - (π s a).toReal|) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset S)
      (fun s ↦ Real.sqrt (d s))
      (fun s ↦ Real.sqrt (d s) * ∑ a : A, |(π' s a).toReal - (π s a).toReal|)
    have h1 : ∑ s : S, Real.sqrt (d s) * (Real.sqrt (d s) *
        ∑ a : A, |(π' s a).toReal - (π s a).toReal|) =
        ∑ s : S, d s * ∑ a : A, |(π' s a).toReal - (π s a).toReal| := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      calc
        Real.sqrt (d s) * (Real.sqrt (d s) * ∑ a : A, |(π' s a).toReal - (π s a).toReal|)
          = (Real.sqrt (d s) * Real.sqrt (d s)) *
              ∑ a : A, |(π' s a).toReal - (π s a).toReal| := by ring
        _ = d s * ∑ a : A, |(π' s a).toReal - (π s a).toReal| := by
              rw [Real.mul_self_sqrt (hd_nn s)]
    have h2 : ∑ s : S, Real.sqrt (d s) ^ 2 = ∑ s : S, d s :=
      Finset.sum_congr rfl fun s _ ↦ Real.sq_sqrt (hd_nn s)
    have h3 : ∑ s : S, (Real.sqrt (d s) * ∑ a : A, |(π' s a).toReal - (π s a).toReal|) ^ 2 =
        ∑ s : S, d s * (∑ a : A, |(π' s a).toReal - (π s a).toReal|) ^ 2 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hd_nn s)]
    rw [h1, h2, h3] at h
    exact h
  have hkl_sum : ∑ s : S, d s * (∑ a : A, |(π' s a).toReal - (π s a).toReal|) ^ 2 ≤
      2 * ∑ s : S, d s *
        (InformationTheory.klDiv (π' s).toMeasure (π s).toMeasure).toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    by_cases hds : d s = 0
    · simp [hds]
    · have hds_pos : 0 < d s := lt_of_le_of_ne (hd_nn s) (Ne.symm hds)
      have hp := sum_abs_pmf_sub_sq_le_two_mul_klDiv (π' s) (π s) (fun a hpa ↦ hac s a hds_pos hpa)
      calc
        d s * (∑ a : A, |(π' s a).toReal - (π s a).toReal|) ^ 2
          ≤ d s * (2 * (InformationTheory.klDiv (π' s).toMeasure (π s).toMeasure).toReal) :=
              mul_le_mul_of_nonneg_left hp (hd_nn s)
        _ = 2 * (d s * (InformationTheory.klDiv (π' s).toMeasure (π s).toMeasure).toReal) := by
              ring
  have hsqrt : ∑ s : S, d s * ∑ a : A, |(π' s a).toReal - (π s a).toReal| ≤
      Real.sqrt (2 * ∑ s : S, d s *
        (InformationTheory.klDiv (π' s).toMeasure (π s).toMeasure).toReal) := by
    rw [hd_sum, one_mul] at hcs
    exact Real.le_sqrt_of_sq_le (hcs.trans hkl_sum)
  exact (sum_abs_discountedStateDist_sub_le P hγ₀ hγ₁ hμ π π').trans
    (mul_le_mul_of_nonneg_left hsqrt (div_nonneg hγ₀ (sub_nonneg.mpr hγ₁.le)))

/-- **CPO / TRPO Surrogate Policy-Difference Bound (Achiam et al. 2017, Corollary 1)**:
for a probability distribution $\mu$ ($\mu \ge 0$, $\sum_s \mu(s) = 1$), $\gamma \in [0, 1)$,
policies $\pi, \pi' : S \to \mathrm{PMF}(A)$ with absolute continuity
$\pi(s)\ a = 0 \implies \pi'(s)\ a = 0$ whenever $0 < d_\mu^\pi(s)$, and uniform advantage bound
$\bigl|\sum_a \pi'(a \mid s)\,A_r^\pi(s, a)\bigr| \le \varepsilon$ ($0 \le \varepsilon$),
$$\left|\sum_{s \in S} \mu(s)\bigl(V_r^{\pi'}(s) - V_r^\pi(s)\bigr)
  - \frac{1}{1 - \gamma} \sum_{s \in S} d_\mu^\pi(s) \sum_{a \in A}
      \pi(a \mid s)\,\frac{\pi'(a \mid s)}{\pi(a \mid s)}\,A_r^\pi(s, a)\right|
  \le \frac{\gamma \varepsilon \sqrt{2\delta}}{(1 - \gamma)^2},$$
where $\delta = \sum_{s \in S} d_\mu^\pi(s)\,D_{\mathrm{KL}}(\pi'(\cdot \mid s) \parallel
\pi(\cdot \mid s))$. -/
theorem abs_policyReturn_sub_importance_surrogate_le [MeasurableSpace A]
    [MeasurableSingletonClass A] (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) (hμ_sum : ∑ s : S, μ s = 1) {π π' : S → PMF A}
    (hac : ∀ s a, 0 < discountedStateDist P hγ₀ hγ₁ μ π s → π s a = 0 → π' s a = 0)
    {ε : ℝ} (hε₀ : 0 ≤ ε)
    (hε : ∀ s : S, |∑ a : A, (π' s a).toReal * randPolicyAdvantage P r hγ₀ hγ₁ π s a| ≤ ε) :
    let δ := ∑ s : S, discountedStateDist P hγ₀ hγ₁ μ π s *
      (InformationTheory.klDiv (π' s).toMeasure (π s).toMeasure).toReal
    |∑ s : S, μ s * (randPolicyValue P r hγ₀ hγ₁ π' s - randPolicyValue P r hγ₀ hγ₁ π s) -
        (1 - γ)⁻¹ * ∑ s : S, discountedStateDist P hγ₀ hγ₁ μ π s *
          ∑ a : A, (π s a).toReal *
            ((π' s a).toReal / (π s a).toReal) * randPolicyAdvantage P r hγ₀ hγ₁ π s a| ≤
      γ * ε * Real.sqrt (2 * δ) / (1 - γ) ^ 2 := by
  intro δ
  have hpos : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hne : 1 - γ ≠ 0 := hpos.ne'
  set d := discountedStateDist P hγ₀ hγ₁ μ π
  set d' := discountedStateDist P hγ₀ hγ₁ μ π'
  set Abar : S → ℝ := fun s ↦ ∑ a : A, (π' s a).toReal * randPolicyAdvantage P r hγ₀ hγ₁ π s a
  have his : ∑ s : S, d s * ∑ a : A, (π s a).toReal *
      ((π' s a).toReal / (π s a).toReal) * randPolicyAdvantage P r hγ₀ hγ₁ π s a =
      ∑ s : S, d s * Abar s := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hds : d s = 0
    · simp [hds]
    · have hds_pos : 0 < d s := lt_of_le_of_ne (discountedStateDist_nonneg P hγ₀ hγ₁ hμ π s)
        (Ne.symm hds)
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hpa : π s a = 0
      · have hp'a : π' s a = 0 := hac s a hds_pos hpa
        simp [hpa, hp'a]
      · have hpa_real : (π s a).toReal ≠ 0 :=
          ENNReal.toReal_ne_zero.mpr ⟨hpa, (π s).apply_ne_top a⟩
        rw [mul_div_cancel₀ _ hpa_real]
  rw [sum_mul_randPolicyValue_sub_eq_sum_discountedStateDist_advantage P r hγ₀ hγ₁ μ π π', his,
    ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le), ← Finset.sum_sub_distrib]
  have hdiff : |∑ s : S, (d' s * Abar s - d s * Abar s)| ≤
      ε * ∑ s : S, |d' s - d s| := by
    calc
      |∑ s : S, (d' s * Abar s - d s * Abar s)|
        ≤ ∑ s : S, |d' s * Abar s - d s * Abar s| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s : S, |d' s - d s| * |Abar s| := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← sub_mul, abs_mul]
      _ ≤ ∑ s : S, |d' s - d s| * ε :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hε s) (abs_nonneg _)
      _ = ε * ∑ s : S, |d' s - d s| := by rw [← Finset.sum_mul, mul_comm]
  have hkl := sum_abs_discountedStateDist_sub_le_sqrt_klDiv P hγ₀ hγ₁ hμ hμ_sum hac
  have hcalc : (1 - γ)⁻¹ * |∑ s : S, (d' s * Abar s - d s * Abar s)| ≤
      (1 - γ)⁻¹ * (ε * (γ / (1 - γ) * Real.sqrt (2 * δ))) :=
    (mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hpos.le)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkl hε₀) (inv_nonneg.mpr hpos.le))
  refine hcalc.trans_eq ?_
  field_simp [hne]

end PolicyPerturbation

end ProbabilityTheory

end
end
