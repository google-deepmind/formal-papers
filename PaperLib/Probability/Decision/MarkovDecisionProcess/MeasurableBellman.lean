module

public import PaperLib.MeasureTheory.Function.BoundedBorelMap
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Probability.Kernel.Basic

/-!
# Measurable-State Discounted Bellman Operators on Bounded Borel Maps

Operator-theoretic dynamic programming for infinite-horizon discounted Markov decision processes on
general measurable state spaces `S` and finite action sets `A`, formulated on the Banach space
`MeasureTheory.BoundedBorelMap S ℝ` under the uniform supremum norm (Bellman, 1957; Bertsekas and
Shreve, 1978, *Stochastic Optimal Control: The Discrete-Time Case*; Puterman, 1994, *Markov
Decision Processes*, Chapter 6).

For Markov kernels `Q : A → Kernel S S` and bounded Borel rewards `r : A → BoundedBorelMap S ℝ`,
kernel integration preserves measurability and contracts the supremum norm, yielding the
state-action evaluation `kernelBellmanActionVal`, stationary policy operator
`kernelPolicyBellmanOp`, and optimal Bellman operator `kernelOptBellmanOp` on
`BoundedBorelMap S ℝ`. For `0 ≤ γ < 1`, both operators are `γ`-contractions (`ContractingWith`)
with unique fixed points `kernelPolicyValue` and `kernelOptValue`, comparison principles, and
geometric convergence bounds. On a linearly ordered finite discrete action space, lexicographically
least maximization defines a measurable greedy policy `kernelGreedyPolicy` attaining
`kernelOptValue`.

## Main declarations

- `ProbabilityTheory.measurable_integral_boundedBorelMap`,
  `ProbabilityTheory.norm_integral_boundedBorelMap_le`, `ProbabilityTheory.kernelBellmanActionVal`:
  Markov-kernel expectation bounds and state-action Bellman operator on `BoundedBorelMap S ℝ`.
- `ProbabilityTheory.kernelPolicyBellmanOp`,
  `ProbabilityTheory.contractingWith_kernelPolicyBellmanOp`, `ProbabilityTheory.kernelPolicyValue`:
  measurable stationary policy Bellman operator, contraction, unique fixed point, and comparison.
- `ProbabilityTheory.kernelOptBellmanOp`, `ProbabilityTheory.contractingWith_kernelOptBellmanOp`,
  `ProbabilityTheory.kernelOptValue`, `ProbabilityTheory.kernelOptValue_unique_fn`: optimal Bellman
  operator, Banach fixed point, raw-function uniqueness, and geometric value-iteration bound.
- `ProbabilityTheory.IsKernelGreedyPolicy`, `ProbabilityTheory.kernelGreedyPolicy`,
  `ProbabilityTheory.measurable_kernelGreedyPolicy`,
  `ProbabilityTheory.kernelPolicyValue_le_kernelOptValue`,
  `ProbabilityTheory.kernelPolicyValue_eq_kernelOptValue_of_isKernelGreedyPolicy`,
  `ProbabilityTheory.exists_measurable_kernelPolicyValue_eq_kernelOptValue`: measurable least-action
  greedy selector and stationary policy optimality.

## References

* Matthew Francis Dixon, *Adaptive AI Delegation under Uncertainty: A Bayesian Governance Policy
  for Sequential Decision Authority*, arXiv:2606.29406 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Kernel Expectations and State-Action Bellman Operator -/

section KernelIntegralBounds
variable {S : Type*} [MeasurableSpace S]

/-- Integrating `V : BoundedBorelMap S ℝ` against a kernel `κ : Kernel S S` is measurable. -/
theorem measurable_integral_boundedBorelMap (κ : Kernel S S) (V : BoundedBorelMap S ℝ) :
    Measurable fun s ↦ ∫ s', V s' ∂(κ s) :=
  (V.measurable.stronglyMeasurable.integral_kernel (κ := κ)).measurable

/-- Integrating `V : BoundedBorelMap S ℝ` against a Markov kernel is bounded in norm by `‖V‖`. -/
theorem norm_integral_boundedBorelMap_le (κ : Kernel S S) [IsMarkovKernel κ]
    (V : BoundedBorelMap S ℝ) (s : S) : ‖∫ s', V s' ∂(κ s)‖ ≤ ‖V‖ :=
  calc
    ‖∫ s', V s' ∂(κ s)‖ ≤ ∫ s', ‖V s'‖ ∂(κ s) := norm_integral_le_integral_norm _
    _ ≤ ∫ _s', ‖V‖ ∂(κ s) :=
      integral_mono (V.integrable (κ s)).norm (integrable_const ‖V‖) V.norm_coe_le_norm
    _ = ‖V‖ := by simp
end KernelIntegralBounds

section ActionValueOperator
variable {S A : Type*} [MeasurableSpace S]
variable (Q : A → Kernel S S) [∀ a, IsMarkovKernel (Q a)] (r : A → BoundedBorelMap S ℝ)

/-- State-action Bellman operator `s ↦ r a s + γ * ∫ s', V s' ∂(Q a s)` on `BoundedBorelMap S ℝ`. -/
def kernelBellmanActionVal (γ : ℝ) (V : BoundedBorelMap S ℝ) (a : A) : BoundedBorelMap S ℝ :=
  r a + γ • BoundedBorelMap.ofFunction (fun s ↦ ∫ s', V s' ∂(Q a s))
    (measurable_integral_boundedBorelMap (Q a) V)
    ⟨‖V‖, norm_nonneg V, norm_integral_boundedBorelMap_le (Q a) V⟩

/-- Definitional unfolding of `ProbabilityTheory.kernelBellmanActionVal`. -/
lemma kernelBellmanActionVal_def (γ : ℝ) (V : BoundedBorelMap S ℝ) (a : A) :
    ⇑(kernelBellmanActionVal Q r γ V a) = fun s ↦ r a s + γ * ∫ s', V s' ∂(Q a s) := by
  ext s; simp [kernelBellmanActionVal]

/-- Pointwise evaluation formula for `ProbabilityTheory.kernelBellmanActionVal`. -/
@[simp, grind =] lemma kernelBellmanActionVal_apply (γ : ℝ) (V : BoundedBorelMap S ℝ) (a : A)
    (s : S) : kernelBellmanActionVal Q r γ V a s = r a s + γ * ∫ s', V s' ∂(Q a s) := by
  simp [kernelBellmanActionVal]

/-- At zero discount factor `γ = 0`, `kernelBellmanActionVal` equals the immediate reward. -/
lemma kernelBellmanActionVal_zero_discount (V : BoundedBorelMap S ℝ) (a : A) :
    kernelBellmanActionVal Q r 0 V a = r a := by ext s; simp

/-- At the zero continuation value, `kernelBellmanActionVal` equals the immediate reward. -/
lemma kernelBellmanActionVal_zero_val (γ : ℝ) (a : A) :
    kernelBellmanActionVal Q r γ 0 a = r a := by ext s; simp

/-- Shifting `V` by `BoundedBorelMap.const c` shifts `kernelBellmanActionVal` by `γ * c`. -/
lemma kernelBellmanActionVal_add_const (γ : ℝ) (V : BoundedBorelMap S ℝ) (c : ℝ) (a : A) (s : S) :
    kernelBellmanActionVal Q r γ (V + BoundedBorelMap.const c) a s =
      kernelBellmanActionVal Q r γ V a s + γ * c := by
  simp only [kernelBellmanActionVal_apply, BoundedBorelMap.add_apply, BoundedBorelMap.const_apply]
  rw [integral_add (V.integrable (Q a s)) (integrable_const c)]
  simp [mul_add, add_assoc]

/-- For `0 ≤ γ`, `kernelBellmanActionVal` is pointwise monotone in the value map. -/
theorem kernelBellmanActionVal_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) {V W : BoundedBorelMap S ℝ}
    (hVW : ∀ s, V s ≤ W s) (a : A) (s : S) :
    kernelBellmanActionVal Q r γ V a s ≤ kernelBellmanActionVal Q r γ W a s := by
  rw [kernelBellmanActionVal_apply, kernelBellmanActionVal_apply]
  linarith [mul_le_mul_of_nonneg_left
    (integral_mono (V.integrable (Q a s)) (W.integrable (Q a s)) hVW) hγ₀]

/-- Pointwise Lipschitz difference bound for `kernelBellmanActionVal`. -/
theorem abs_kernelBellmanActionVal_sub_le (γ : ℝ) (V W : BoundedBorelMap S ℝ) (a : A) (s : S) :
    |kernelBellmanActionVal Q r γ V a s - kernelBellmanActionVal Q r γ W a s| ≤ |γ| * ‖V - W‖ := by
  have hsub : kernelBellmanActionVal Q r γ V a s - kernelBellmanActionVal Q r γ W a s =
      γ * ∫ s', (V - W) s' ∂(Q a s) := by
    simp only [kernelBellmanActionVal_apply, BoundedBorelMap.sub_apply]
    rw [integral_sub (V.integrable (Q a s)) (W.integrable (Q a s))]; ring
  rw [hsub, abs_mul, ← Real.norm_eq_abs (∫ s', _ ∂_)]
  gcongr; exact norm_integral_boundedBorelMap_le (Q a) (V - W) s

/-- Pointwise Lipschitz difference bound for `kernelBellmanActionVal` when `0 ≤ γ`. -/
theorem abs_kernelBellmanActionVal_sub_le_of_nonneg {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (V W : BoundedBorelMap S ℝ) (a : A) (s : S) :
    |kernelBellmanActionVal Q r γ V a s - kernelBellmanActionVal Q r γ W a s| ≤ γ * ‖V - W‖ := by
  simpa [abs_of_nonneg hγ₀] using abs_kernelBellmanActionVal_sub_le Q r γ V W a s

/-- Supremum-norm Lipschitz bound for `kernelBellmanActionVal` at action `a`. -/
theorem norm_kernelBellmanActionVal_sub_le (γ : ℝ) (V W : BoundedBorelMap S ℝ) (a : A) :
    ‖kernelBellmanActionVal Q r γ V a - kernelBellmanActionVal Q r γ W a‖ ≤ |γ| * ‖V - W‖ := by
  refine (BoundedBorelMap.norm_le (by positivity)).2 fun s ↦ ?_
  simpa [BoundedBorelMap.sub_apply, Real.norm_eq_abs] using
    abs_kernelBellmanActionVal_sub_le Q r γ V W a s
end ActionValueOperator

/-! ### 2. Stationary Policy Bellman Operator and Banach Contraction -/

section ContractionHelpers
variable {S : Type*} [MeasurableSpace S]

private lemma contractingWith_of_norm_sub_le {T : BoundedBorelMap S ℝ → BoundedBorelMap S ℝ}
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hnorm : ∀ V W : BoundedBorelMap S ℝ, ‖T V - T W‖ ≤ γ * ‖V - W‖) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) T := by
  refine ⟨Nonneg.mk_lt_mk.mpr hγ₁, LipschitzWith.of_dist_le_mul fun V W ↦ ?_⟩
  change dist (T V) (T W) ≤ γ * dist V W
  simpa only [dist_eq_norm] using hnorm V W

private lemma norm_iterate_sub_fixedPoint_le {T : BoundedBorelMap S ℝ → BoundedBorelMap S ℝ}
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hf : ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) T)
    (V₀ : BoundedBorelMap S ℝ) (n : ℕ) :
    ‖T^[n] V₀ - hf.fixedPoint T‖ ≤ γ ^ n / (1 - γ) * ‖T V₀ - V₀‖ := by
  have h : dist (T^[n] V₀) (hf.fixedPoint T) ≤ dist V₀ (T V₀) * γ ^ n / (1 - γ) :=
    hf.apriori_dist_iterate_fixedPoint_le V₀ n
  rw [dist_eq_norm, dist_comm V₀ (T V₀), dist_eq_norm] at h
  exact h.trans_eq (by ring)

private lemma fixedPoint_le_of_op_le {T : BoundedBorelMap S ℝ → BoundedBorelMap S ℝ} {K : ℝ≥0}
    (hmono : ∀ ⦃V W : BoundedBorelMap S ℝ⦄, (∀ s, V s ≤ W s) → ∀ s, T V s ≤ T W s)
    (hf : ContractingWith K T) {V : BoundedBorelMap S ℝ} (hV : ∀ s, T V s ≤ V s) (s : S) :
    hf.fixedPoint T s ≤ V s := by
  have hiter : ∀ n : ℕ, ∀ s', (T^[n] V) s' ≤ V s' := fun n ↦ by
    induction n with
    | zero => exact fun _ ↦ le_rfl
    | succ n ih => exact fun s' ↦ Function.iterate_succ_apply' T n V ▸ (hmono ih s').trans (hV s')
  have htend : Tendsto (fun n ↦ (T^[n] V) s) atTop (𝓝 (hf.fixedPoint T s)) := by
    simpa only [Function.comp_def, BoundedBorelMap.evalCLM_apply] using
      ((BoundedBorelMap.evalCLM s).continuous.tendsto (hf.fixedPoint T)).comp
        (hf.tendsto_iterate_fixedPoint V)
  exact le_of_tendsto' htend fun n ↦ hiter n s

private lemma le_fixedPoint_of_le_op {T : BoundedBorelMap S ℝ → BoundedBorelMap S ℝ} {K : ℝ≥0}
    (hmono : ∀ ⦃V W : BoundedBorelMap S ℝ⦄, (∀ s, V s ≤ W s) → ∀ s, T V s ≤ T W s)
    (hf : ContractingWith K T) {V : BoundedBorelMap S ℝ} (hV : ∀ s, V s ≤ T V s) (s : S) :
    V s ≤ hf.fixedPoint T s := by
  have hiter : ∀ n : ℕ, ∀ s', V s' ≤ (T^[n] V) s' := fun n ↦ by
    induction n with
    | zero => exact fun _ ↦ le_rfl
    | succ n ih => exact fun s' ↦ Function.iterate_succ_apply' T n V ▸ (hV s').trans (hmono ih s')
  have htend : Tendsto (fun n ↦ (T^[n] V) s) atTop (𝓝 (hf.fixedPoint T s)) := by
    simpa only [Function.comp_def, BoundedBorelMap.evalCLM_apply] using
      ((BoundedBorelMap.evalCLM s).continuous.tendsto (hf.fixedPoint T)).comp
        (hf.tendsto_iterate_fixedPoint V)
  exact ge_of_tendsto' htend fun n ↦ hiter n s
end ContractionHelpers

section PolicySelectHelpers
variable {S A : Type*} [MeasurableSpace S]

private lemma measurable_select_boundedBorelMap [Countable A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] (F : A → BoundedBorelMap S ℝ) {π : S → A} (hπ : Measurable π) :
    Measurable fun s ↦ F (π s) s := by
  intro B hB
  have hpre : (fun s ↦ F (π s) s) ⁻¹' B = ⋃ a : A, π ⁻¹' {a} ∩ F a ⁻¹' B := by ext s; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun a ↦ (hπ .of_discrete).inter ((F a).measurable hB)

private lemma exists_bound_select_boundedBorelMap [Finite A] (F : A → BoundedBorelMap S ℝ)
    (π : S → A) : ∃ M : ℝ, 0 ≤ M ∧ ∀ s, ‖F (π s) s‖ ≤ M := by
  cases nonempty_fintype A
  exact ⟨∑ a : A, ‖F a‖, Finset.sum_nonneg fun a _ ↦ norm_nonneg (F a), fun s ↦
    ((F (π s)).norm_coe_le_norm s).trans
      (Finset.single_le_sum (fun a _ ↦ norm_nonneg (F a)) (Finset.mem_univ (π s)))⟩
end PolicySelectHelpers

section PolicyBellmanOperator
variable {S A : Type*} [MeasurableSpace S] [Fintype A] [MeasurableSpace A]
  [DiscreteMeasurableSpace A]
variable (Q : A → Kernel S S) [∀ a, IsMarkovKernel (Q a)] (r : A → BoundedBorelMap S ℝ)

/-- Stationary policy Bellman operator along a measurable policy `π : S → A`. -/
def kernelPolicyBellmanOp (γ : ℝ) (π : S → A) (hπ : Measurable π)
    (V : BoundedBorelMap S ℝ) : BoundedBorelMap S ℝ :=
  BoundedBorelMap.ofFunction (fun s ↦ kernelBellmanActionVal Q r γ V (π s) s)
    (measurable_select_boundedBorelMap (kernelBellmanActionVal Q r γ V) hπ)
    (exists_bound_select_boundedBorelMap (kernelBellmanActionVal Q r γ V) π)

/-- Definitional unfolding of `ProbabilityTheory.kernelPolicyBellmanOp`. -/
lemma kernelPolicyBellmanOp_def (γ : ℝ) (π : S → A) (hπ : Measurable π)
    (V : BoundedBorelMap S ℝ) :
    ⇑(kernelPolicyBellmanOp Q r γ π hπ V) = fun s ↦ kernelBellmanActionVal Q r γ V (π s) s := by
  ext s; simp [kernelPolicyBellmanOp]

/-- Pointwise evaluation formula for `ProbabilityTheory.kernelPolicyBellmanOp`. -/
@[simp, grind =] lemma kernelPolicyBellmanOp_apply (γ : ℝ) (π : S → A) (hπ : Measurable π)
    (V : BoundedBorelMap S ℝ) (s : S) :
    kernelPolicyBellmanOp Q r γ π hπ V s = kernelBellmanActionVal Q r γ V (π s) s := by
  simp [kernelPolicyBellmanOp]

/-- For `0 ≤ γ`, `kernelPolicyBellmanOp` is pointwise monotone on `BoundedBorelMap S ℝ`. -/
theorem kernelPolicyBellmanOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : S → A) (hπ : Measurable π)
    {V W : BoundedBorelMap S ℝ} (hVW : ∀ s, V s ≤ W s) (s : S) :
    kernelPolicyBellmanOp Q r γ π hπ V s ≤ kernelPolicyBellmanOp Q r γ π hπ W s := by
  rw [kernelPolicyBellmanOp_apply, kernelPolicyBellmanOp_apply]
  exact kernelBellmanActionVal_mono Q r hγ₀ hVW (π s) s

/-- Constant-shift equivariance of `kernelPolicyBellmanOp` by `γ * c`. -/
theorem kernelPolicyBellmanOp_add_const (γ : ℝ) (π : S → A) (hπ : Measurable π)
    (V : BoundedBorelMap S ℝ) (c : ℝ) :
    kernelPolicyBellmanOp Q r γ π hπ (V + BoundedBorelMap.const c) =
      kernelPolicyBellmanOp Q r γ π hπ V + BoundedBorelMap.const (γ * c) := by
  ext s
  rw [BoundedBorelMap.add_apply, BoundedBorelMap.const_apply, kernelPolicyBellmanOp_apply,
    kernelPolicyBellmanOp_apply, kernelBellmanActionVal_add_const]

/-- Supremum-norm Lipschitz bound `‖T_π V - T_π W‖ ≤ γ * ‖V - W‖` for `0 ≤ γ`. -/
theorem norm_kernelPolicyBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : S → A) (hπ : Measurable π)
    (V W : BoundedBorelMap S ℝ) :
    ‖kernelPolicyBellmanOp Q r γ π hπ V - kernelPolicyBellmanOp Q r γ π hπ W‖ ≤ γ * ‖V - W‖ := by
  refine (BoundedBorelMap.norm_le (mul_nonneg hγ₀ (norm_nonneg (V - W)))).2 fun s ↦ ?_
  simpa [BoundedBorelMap.sub_apply, Real.norm_eq_abs] using
    abs_kernelBellmanActionVal_sub_le_of_nonneg Q r hγ₀ V W (π s) s

/-- For `0 ≤ γ < 1`, `kernelPolicyBellmanOp` is a `γ`-contraction on `BoundedBorelMap S ℝ`. -/
theorem contractingWith_kernelPolicyBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → A) (hπ : Measurable π) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (kernelPolicyBellmanOp Q r γ π hπ) :=
  contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_kernelPolicyBellmanOp_sub_le Q r hγ₀ π hπ)

/-- Unique fixed-point value function in `BoundedBorelMap S ℝ` of a measurable policy `π`. -/
def kernelPolicyValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → A) (hπ : Measurable π) :
    BoundedBorelMap S ℝ :=
  (contractingWith_kernelPolicyBellmanOp Q r hγ₀ hγ₁ π hπ).fixedPoint
    (kernelPolicyBellmanOp Q r γ π hπ)

/-- Definitional unfolding of `ProbabilityTheory.kernelPolicyValue`. -/
lemma kernelPolicyValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → A) (hπ : Measurable π) :
    kernelPolicyValue Q r hγ₀ hγ₁ π hπ =
      (contractingWith_kernelPolicyBellmanOp Q r hγ₀ hγ₁ π hπ).fixedPoint
        (kernelPolicyBellmanOp Q r γ π hπ) := by rfl

/-- Fixed-point equation `T_π V_π = V_π` for `kernelPolicyValue`. -/
theorem kernelPolicyBellmanOp_kernelPolicyValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → A) (hπ : Measurable π) :
    kernelPolicyBellmanOp Q r γ π hπ (kernelPolicyValue Q r hγ₀ hγ₁ π hπ) =
      kernelPolicyValue Q r hγ₀ hγ₁ π hπ :=
  (contractingWith_kernelPolicyBellmanOp Q r hγ₀ hγ₁ π hπ).fixedPoint_isFixedPt

/-- Uniqueness of `kernelPolicyValue` among fixed points of `kernelPolicyBellmanOp`. -/
theorem kernelPolicyValue_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → A)
    (hπ : Measurable π) {V : BoundedBorelMap S ℝ}
    (hV : kernelPolicyBellmanOp Q r γ π hπ V = V) : V = kernelPolicyValue Q r hγ₀ hγ₁ π hπ :=
  (contractingWith_kernelPolicyBellmanOp Q r hγ₀ hγ₁ π hπ).fixedPoint_unique hV

/-- Geometric convergence bound for iterative policy evaluation in supremum norm. -/
theorem norm_iterate_kernelPolicyBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → A) (hπ : Measurable π) (V₀ : BoundedBorelMap S ℝ) (n : ℕ) :
    ‖(kernelPolicyBellmanOp Q r γ π hπ)^[n] V₀ - kernelPolicyValue Q r hγ₀ hγ₁ π hπ‖ ≤
      γ ^ n / (1 - γ) * ‖kernelPolicyBellmanOp Q r γ π hπ V₀ - V₀‖ :=
  norm_iterate_sub_fixedPoint_le hγ₀
    (contractingWith_kernelPolicyBellmanOp Q r hγ₀ hγ₁ π hπ) V₀ n

/-- Superharmonic comparison principle: `T_π V ≤ V` pointwise implies `kernelPolicyValue ≤ V`. -/
theorem kernelPolicyValue_le_of_kernelPolicyBellmanOp_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → A) (hπ : Measurable π) {V : BoundedBorelMap S ℝ}
    (hV : ∀ s, kernelPolicyBellmanOp Q r γ π hπ V s ≤ V s) (s : S) :
    kernelPolicyValue Q r hγ₀ hγ₁ π hπ s ≤ V s :=
  fixedPoint_le_of_op_le (fun _ _ h ↦ kernelPolicyBellmanOp_mono Q r hγ₀ π hπ h)
    (contractingWith_kernelPolicyBellmanOp Q r hγ₀ hγ₁ π hπ) hV s

/-- Subharmonic comparison principle: `V ≤ T_π V` pointwise implies `V ≤ kernelPolicyValue`. -/
theorem le_kernelPolicyValue_of_le_kernelPolicyBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → A) (hπ : Measurable π) {V : BoundedBorelMap S ℝ}
    (hV : ∀ s, V s ≤ kernelPolicyBellmanOp Q r γ π hπ V s) (s : S) :
    V s ≤ kernelPolicyValue Q r hγ₀ hγ₁ π hπ s :=
  le_fixedPoint_of_le_op (fun _ _ h ↦ kernelPolicyBellmanOp_mono Q r hγ₀ π hπ h)
    (contractingWith_kernelPolicyBellmanOp Q r hγ₀ hγ₁ π hπ) hV s
end PolicyBellmanOperator

/-! ### 3. Optimal Bellman Operator and Banach Fixed-Point Theorem -/

section OptSupHelpers
variable {S A : Type*} [MeasurableSpace S]

private lemma measurable_finset_sup'_boundedBorelMap (F : A → BoundedBorelMap S ℝ)
    (u : Finset A) (hu : u.Nonempty) : Measurable fun s ↦ u.sup' hu (fun a ↦ F a s) := by
  induction hu using Finset.Nonempty.cons_induction with
  | singleton a => simpa [Finset.sup'_singleton] using (F a).measurable
  | cons a t hat ht ih =>
    simp only [Finset.sup'_cons ht]
    exact (continuous_fst.sup continuous_snd).measurable.comp ((F a).measurable.prodMk ih)

private lemma exists_bound_sup'_boundedBorelMap [Fintype A] [Nonempty A]
    (F : A → BoundedBorelMap S ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s, ‖Finset.univ.sup' Finset.univ_nonempty (fun a ↦ F a s)‖ ≤ M := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ‖F a‖)
  have hM₀ : 0 ≤ M :=
    (norm_nonneg (F a₀)).trans (Finset.le_sup' (fun a ↦ ‖F a‖) (Finset.mem_univ a₀))
  refine ⟨M, hM₀, fun s ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_⟩
  · have h1 : -M ≤ -‖F a₀‖ := neg_le_neg (Finset.le_sup' (fun a ↦ ‖F a‖) (Finset.mem_univ a₀))
    have hn : |F a₀ s| ≤ ‖F a₀‖ := by simpa [Real.norm_eq_abs] using (F a₀).norm_coe_le_norm s
    exact (h1.trans (by linarith [neg_abs_le (F a₀ s)])).trans
      (Finset.le_sup' (fun a ↦ F a s) (Finset.mem_univ a₀))
  · have hn : |F a s| ≤ ‖F a‖ := by simpa [Real.norm_eq_abs] using (F a).norm_coe_le_norm s
    exact (le_abs_self (F a s)).trans
      (hn.trans (Finset.le_sup' (fun b ↦ ‖F b‖) (Finset.mem_univ a)))
end OptSupHelpers

section OptBellmanOperator
variable {S A : Type*} [MeasurableSpace S] [Fintype A] [Nonempty A]
variable (Q : A → Kernel S S) [∀ a, IsMarkovKernel (Q a)] (r : A → BoundedBorelMap S ℝ)

/-- Optimal Bellman operator taking the pointwise maximum of `kernelBellmanActionVal` over `A`. -/
def kernelOptBellmanOp (γ : ℝ) (V : BoundedBorelMap S ℝ) : BoundedBorelMap S ℝ :=
  BoundedBorelMap.ofFunction
    (fun s ↦ Finset.univ.sup' Finset.univ_nonempty (fun a ↦ kernelBellmanActionVal Q r γ V a s))
    (measurable_finset_sup'_boundedBorelMap (kernelBellmanActionVal Q r γ V)
      Finset.univ Finset.univ_nonempty)
    (exists_bound_sup'_boundedBorelMap (kernelBellmanActionVal Q r γ V))

/-- Definitional unfolding of `ProbabilityTheory.kernelOptBellmanOp`. -/
lemma kernelOptBellmanOp_def (γ : ℝ) (V : BoundedBorelMap S ℝ) :
    ⇑(kernelOptBellmanOp Q r γ V) =
      fun s ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ kernelBellmanActionVal Q r γ V a s) := by
  ext s; simp [kernelOptBellmanOp]

/-- Pointwise evaluation formula for `ProbabilityTheory.kernelOptBellmanOp`. -/
@[simp, grind =] lemma kernelOptBellmanOp_apply (γ : ℝ) (V : BoundedBorelMap S ℝ) (s : S) :
    kernelOptBellmanOp Q r γ V s =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ kernelBellmanActionVal Q r γ V a s) := by
  simp [kernelOptBellmanOp]

/-- Every state-action Bellman value is bounded above by `kernelOptBellmanOp`. -/
theorem kernelBellmanActionVal_le_kernelOptBellmanOp (γ : ℝ) (V : BoundedBorelMap S ℝ)
    (a : A) (s : S) : kernelBellmanActionVal Q r γ V a s ≤ kernelOptBellmanOp Q r γ V s := by
  rw [kernelOptBellmanOp_apply]
  exact Finset.le_sup' (fun b ↦ kernelBellmanActionVal Q r γ V b s) (Finset.mem_univ a)

/-- Pointwise upper-bound characterization of `kernelOptBellmanOp`. -/
theorem kernelOptBellmanOp_le_iff (γ : ℝ) (V W : BoundedBorelMap S ℝ) :
    (∀ s, kernelOptBellmanOp Q r γ V s ≤ W s) ↔
      ∀ s a, kernelBellmanActionVal Q r γ V a s ≤ W s :=
  ⟨fun h s a ↦ (kernelBellmanActionVal_le_kernelOptBellmanOp Q r γ V a s).trans (h s),
    fun h s ↦ by
      rw [kernelOptBellmanOp_apply]
      exact Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ h s a⟩

/-- Every measurable stationary policy Bellman operator is bounded above by `kernelOptBellmanOp`. -/
theorem kernelPolicyBellmanOp_le_kernelOptBellmanOp [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (γ : ℝ) (π : S → A) (hπ : Measurable π) (V : BoundedBorelMap S ℝ) (s : S) :
    kernelPolicyBellmanOp Q r γ π hπ V s ≤ kernelOptBellmanOp Q r γ V s := by
  rw [kernelPolicyBellmanOp_apply]
  exact kernelBellmanActionVal_le_kernelOptBellmanOp Q r γ V (π s) s

/-- For `0 ≤ γ`, `kernelOptBellmanOp` is pointwise monotone on `BoundedBorelMap S ℝ`. -/
theorem kernelOptBellmanOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) {V W : BoundedBorelMap S ℝ}
    (hVW : ∀ s, V s ≤ W s) (s : S) :
    kernelOptBellmanOp Q r γ V s ≤ kernelOptBellmanOp Q r γ W s := by
  rw [kernelOptBellmanOp_apply]
  exact Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦
    (kernelBellmanActionVal_mono Q r hγ₀ hVW a s).trans
      (kernelBellmanActionVal_le_kernelOptBellmanOp Q r γ W a s)

/-- Constant-shift equivariance of `kernelOptBellmanOp` by `γ * c`. -/
theorem kernelOptBellmanOp_add_const (γ : ℝ) (V : BoundedBorelMap S ℝ) (c : ℝ) :
    kernelOptBellmanOp Q r γ (V + BoundedBorelMap.const c) =
      kernelOptBellmanOp Q r γ V + BoundedBorelMap.const (γ * c) := by
  ext s
  rw [BoundedBorelMap.add_apply, BoundedBorelMap.const_apply]
  apply le_antisymm
  · rw [kernelOptBellmanOp_apply]
    refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
    rw [kernelBellmanActionVal_add_const]
    linarith [kernelBellmanActionVal_le_kernelOptBellmanOp Q r γ V a s]
  · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a ↦ kernelBellmanActionVal Q r γ V a s)
    rw [kernelOptBellmanOp_apply Q r γ V s, ha, ← kernelBellmanActionVal_add_const]
    exact kernelBellmanActionVal_le_kernelOptBellmanOp Q r γ (V + BoundedBorelMap.const c) a s

/-- Supremum-norm Lipschitz bound `‖T* V - T* W‖ ≤ γ * ‖V - W‖` for `0 ≤ γ`. -/
theorem norm_kernelOptBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (V W : BoundedBorelMap S ℝ) :
    ‖kernelOptBellmanOp Q r γ V - kernelOptBellmanOp Q r γ W‖ ≤ γ * ‖V - W‖ := by
  refine (BoundedBorelMap.norm_le (mul_nonneg hγ₀ (norm_nonneg (V - W)))).2 fun s ↦ ?_
  rw [BoundedBorelMap.sub_apply, Real.norm_eq_abs, abs_le]
  refine ⟨?_, ?_⟩
  · have hle : kernelOptBellmanOp Q r γ W s ≤ kernelOptBellmanOp Q r γ V s + γ * ‖V - W‖ := by
      rw [kernelOptBellmanOp_apply Q r γ W s]
      refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
      have hd := (abs_le.mp (abs_kernelBellmanActionVal_sub_le_of_nonneg Q r hγ₀ V W a s)).1
      linarith [kernelBellmanActionVal_le_kernelOptBellmanOp Q r γ V a s]
    linarith
  · refine sub_le_iff_le_add'.mpr ?_
    rw [kernelOptBellmanOp_apply Q r γ V s]
    refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
    have hd := (abs_le.mp (abs_kernelBellmanActionVal_sub_le_of_nonneg Q r hγ₀ V W a s)).2
    linarith [kernelBellmanActionVal_le_kernelOptBellmanOp Q r γ W a s]

/-- For `0 ≤ γ < 1`, `kernelOptBellmanOp` is a `γ`-contraction on `BoundedBorelMap S ℝ`. -/
theorem contractingWith_kernelOptBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (kernelOptBellmanOp Q r γ) :=
  contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_kernelOptBellmanOp_sub_le Q r hγ₀)

/-- Unique optimal Bellman value function in `BoundedBorelMap S ℝ` for `0 ≤ γ < 1`. -/
def kernelOptValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : BoundedBorelMap S ℝ :=
  (contractingWith_kernelOptBellmanOp Q r hγ₀ hγ₁).fixedPoint (kernelOptBellmanOp Q r γ)

/-- Definitional unfolding of `ProbabilityTheory.kernelOptValue`. -/
lemma kernelOptValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    kernelOptValue Q r hγ₀ hγ₁ =
      (contractingWith_kernelOptBellmanOp Q r hγ₀ hγ₁).fixedPoint (kernelOptBellmanOp Q r γ) := by
  rfl

/-- Bellman optimality equation `T* V* = V*` for `kernelOptValue`. -/
theorem kernelOptBellmanOp_kernelOptValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    kernelOptBellmanOp Q r γ (kernelOptValue Q r hγ₀ hγ₁) = kernelOptValue Q r hγ₀ hγ₁ :=
  (contractingWith_kernelOptBellmanOp Q r hγ₀ hγ₁).fixedPoint_isFixedPt

/-- Uniqueness of `kernelOptValue` among fixed points of `kernelOptBellmanOp`. -/
theorem kernelOptValue_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {V : BoundedBorelMap S ℝ}
    (hV : kernelOptBellmanOp Q r γ V = V) : V = kernelOptValue Q r hγ₀ hγ₁ :=
  (contractingWith_kernelOptBellmanOp Q r hγ₀ hγ₁).fixedPoint_unique hV

/-- Raw-function uniqueness: any bounded measurable `v : S → ℝ` solving the pointwise Bellman
optimality equation agrees everywhere with `kernelOptValue`. -/
theorem kernelOptValue_unique_fn {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {v : S → ℝ}
    (hv : Measurable v) (hbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ s, ‖v s‖ ≤ M)
    (hfp : ∀ s,
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ r a s + γ * ∫ s', v s' ∂(Q a s)) = v s)
    (s : S) : v s = kernelOptValue Q r hγ₀ hγ₁ s := by
  let V : BoundedBorelMap S ℝ := BoundedBorelMap.ofFunction v hv hbound
  have hV : kernelOptBellmanOp Q r γ V = V := by ext s'; simpa [V] using hfp s'
  have hVs : V s = v s := BoundedBorelMap.ofFunction_apply v hv hbound s
  exact hVs.symm.trans (DFunLike.congr_fun (kernelOptValue_unique Q r hγ₀ hγ₁ hV) s)

/-- Geometric convergence bound for optimal value iteration in supremum norm. -/
theorem norm_iterate_kernelOptBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (V₀ : BoundedBorelMap S ℝ) (n : ℕ) :
    ‖(kernelOptBellmanOp Q r γ)^[n] V₀ - kernelOptValue Q r hγ₀ hγ₁‖ ≤
      γ ^ n / (1 - γ) * ‖kernelOptBellmanOp Q r γ V₀ - V₀‖ :=
  norm_iterate_sub_fixedPoint_le hγ₀ (contractingWith_kernelOptBellmanOp Q r hγ₀ hγ₁) V₀ n

/-- Superharmonic comparison principle: `T* V ≤ V` pointwise implies `kernelOptValue ≤ V`. -/
theorem kernelOptValue_le_of_kernelOptBellmanOp_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {V : BoundedBorelMap S ℝ} (hV : ∀ s, kernelOptBellmanOp Q r γ V s ≤ V s) (s : S) :
    kernelOptValue Q r hγ₀ hγ₁ s ≤ V s :=
  fixedPoint_le_of_op_le (fun _ _ h ↦ kernelOptBellmanOp_mono Q r hγ₀ h)
    (contractingWith_kernelOptBellmanOp Q r hγ₀ hγ₁) hV s

/-- Subharmonic comparison principle: `V ≤ T* V` pointwise implies `V ≤ kernelOptValue`. -/
theorem le_kernelOptValue_of_le_kernelOptBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {V : BoundedBorelMap S ℝ} (hV : ∀ s, V s ≤ kernelOptBellmanOp Q r γ V s) (s : S) :
    V s ≤ kernelOptValue Q r hγ₀ hγ₁ s :=
  le_fixedPoint_of_le_op (fun _ _ h ↦ kernelOptBellmanOp_mono Q r hγ₀ h)
    (contractingWith_kernelOptBellmanOp Q r hγ₀ hγ₁) hV s
end OptBellmanOperator

/-! ### 4. Measurable Greedy Stationary Policy and Optimality -/

section GreedyPredicate
variable {S A : Type*} [MeasurableSpace S]

/-- A policy `π : S → A` is greedy with respect to `V` if `π s` maximizes `kernelBellmanActionVal`
at every state `s`. -/
def IsKernelGreedyPolicy (Q : A → Kernel S S) [∀ a, IsMarkovKernel (Q a)]
    (r : A → BoundedBorelMap S ℝ) (γ : ℝ) (V : BoundedBorelMap S ℝ) (π : S → A) : Prop :=
  ∀ s a, kernelBellmanActionVal Q r γ V a s ≤ kernelBellmanActionVal Q r γ V (π s) s

/-- Definitional unfolding of `ProbabilityTheory.IsKernelGreedyPolicy`. -/
lemma isKernelGreedyPolicy_def (Q : A → Kernel S S) [∀ a, IsMarkovKernel (Q a)]
    (r : A → BoundedBorelMap S ℝ) (γ : ℝ) (V : BoundedBorelMap S ℝ) (π : S → A) :
    IsKernelGreedyPolicy Q r γ V π =
      (∀ s a, kernelBellmanActionVal Q r γ V a s ≤ kernelBellmanActionVal Q r γ V (π s) s) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsKernelGreedyPolicy`. -/
lemma isKernelGreedyPolicy_iff {Q : A → Kernel S S} [∀ a, IsMarkovKernel (Q a)]
    {r : A → BoundedBorelMap S ℝ} {γ : ℝ} {V : BoundedBorelMap S ℝ} {π : S → A} :
    IsKernelGreedyPolicy Q r γ V π ↔
      ∀ s a, kernelBellmanActionVal Q r γ V a s ≤ kernelBellmanActionVal Q r γ V (π s) s := by
  rfl
end GreedyPredicate

section GreedyPolicyComparison
variable {S A : Type*} [MeasurableSpace S] [Fintype A] [Nonempty A] [MeasurableSpace A]
  [DiscreteMeasurableSpace A]
variable (Q : A → Kernel S S) [∀ a, IsMarkovKernel (Q a)] (r : A → BoundedBorelMap S ℝ)

/-- A measurable policy `π` is greedy for `V` iff `T_π V = T* V`. -/
theorem isKernelGreedyPolicy_iff_kernelPolicyBellmanOp_eq {γ : ℝ} {V : BoundedBorelMap S ℝ}
    {π : S → A} (hπ : Measurable π) :
    IsKernelGreedyPolicy Q r γ V π ↔
      kernelPolicyBellmanOp Q r γ π hπ V = kernelOptBellmanOp Q r γ V := by
  rw [isKernelGreedyPolicy_iff, BoundedBorelMap.ext_iff]
  refine ⟨fun h s ↦ le_antisymm
      (kernelPolicyBellmanOp_le_kernelOptBellmanOp Q r γ π hπ V s) ?_, fun h s a ↦ ?_⟩
  · rw [kernelOptBellmanOp_apply, kernelPolicyBellmanOp_apply]
    exact Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ h s a
  · have hs : kernelBellmanActionVal Q r γ V (π s) s = kernelOptBellmanOp Q r γ V s := by
      simpa using h s
    rw [hs]; exact kernelBellmanActionVal_le_kernelOptBellmanOp Q r γ V a s

/-- Every measurable stationary policy has value bounded above pointwise by `kernelOptValue`. -/
theorem kernelPolicyValue_le_kernelOptValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → A) (hπ : Measurable π) (s : S) :
    kernelPolicyValue Q r hγ₀ hγ₁ π hπ s ≤ kernelOptValue Q r hγ₀ hγ₁ s :=
  kernelPolicyValue_le_of_kernelPolicyBellmanOp_le Q r hγ₀ hγ₁ π hπ (fun s' ↦
    (kernelPolicyBellmanOp_le_kernelOptBellmanOp Q r γ π hπ (kernelOptValue Q r hγ₀ hγ₁)
      s').trans_eq (DFunLike.congr_fun (kernelOptBellmanOp_kernelOptValue Q r hγ₀ hγ₁) s')) s

/-- Any measurable stationary policy greedy for `kernelOptValue` attains `kernelOptValue`. -/
theorem kernelPolicyValue_eq_kernelOptValue_of_isKernelGreedyPolicy {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → A} (hπ : Measurable π)
    (hgreedy : IsKernelGreedyPolicy Q r γ (kernelOptValue Q r hγ₀ hγ₁) π) :
    kernelPolicyValue Q r hγ₀ hγ₁ π hπ = kernelOptValue Q r hγ₀ hγ₁ := by
  symm; apply kernelPolicyValue_unique Q r hγ₀ hγ₁ π hπ
  rw [(isKernelGreedyPolicy_iff_kernelPolicyBellmanOp_eq Q r hπ).mp hgreedy]
  exact kernelOptBellmanOp_kernelOptValue Q r hγ₀ hγ₁
end GreedyPolicyComparison

section LeastMaximizerSelector
variable {S A : Type*} [MeasurableSpace S] [Fintype A] [LinearOrder A] [Nonempty A]
variable (Q : A → Kernel S S) [∀ a, IsMarkovKernel (Q a)] (r : A → BoundedBorelMap S ℝ)

/-- Canonical greedy policy selecting at each `s` the least action maximizing
`a ↦ kernelBellmanActionVal Q r γ V a s`. -/
def kernelGreedyPolicy (γ : ℝ) (V : BoundedBorelMap S ℝ) (s : S) : A :=
  have : DecidablePred fun a : A ↦
    ∀ b : A, kernelBellmanActionVal Q r γ V b s ≤ kernelBellmanActionVal Q r γ V a s :=
    Classical.decPred _
  (Finset.univ.filter fun a : A ↦
    ∀ b : A, kernelBellmanActionVal Q r γ V b s ≤ kernelBellmanActionVal Q r γ V a s).min'
    (by
      obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun c ↦ kernelBellmanActionVal Q r γ V c s)
      refine ⟨a, Finset.mem_filter.mpr ⟨ha, fun b ↦ ?_⟩⟩
      rw [← hsup]
      exact Finset.le_sup' (fun c ↦ kernelBellmanActionVal Q r γ V c s) (Finset.mem_univ b))

/-- Definitional unfolding of `ProbabilityTheory.kernelGreedyPolicy`. -/
lemma kernelGreedyPolicy_def (γ : ℝ) (V : BoundedBorelMap S ℝ) (s : S) :
    kernelGreedyPolicy Q r γ V s =
      (have : DecidablePred fun a : A ↦
        ∀ b : A, kernelBellmanActionVal Q r γ V b s ≤ kernelBellmanActionVal Q r γ V a s :=
        Classical.decPred _
      (Finset.univ.filter fun a : A ↦
        ∀ b : A, kernelBellmanActionVal Q r γ V b s ≤ kernelBellmanActionVal Q r γ V a s).min'
        (by
          obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
            (fun c ↦ kernelBellmanActionVal Q r γ V c s)
          refine ⟨a, Finset.mem_filter.mpr ⟨ha, fun b ↦ ?_⟩⟩
          rw [← hsup]
          exact Finset.le_sup' (fun c ↦ kernelBellmanActionVal Q r γ V c s)
            (Finset.mem_univ b))) := by
  rfl

/-- `kernelGreedyPolicy Q r γ V s = a` iff `a` maximizes the state-action Bellman value at `s` and
strictly beats every `b < a`. -/
theorem kernelGreedyPolicy_eq_iff (γ : ℝ) (V : BoundedBorelMap S ℝ) (s : S) (a : A) :
    kernelGreedyPolicy Q r γ V s = a ↔
      (∀ b : A, kernelBellmanActionVal Q r γ V b s ≤ kernelBellmanActionVal Q r γ V a s) ∧
        ∀ b : A, b < a →
          kernelBellmanActionVal Q r γ V b s < kernelBellmanActionVal Q r γ V a s := by
  rw [kernelGreedyPolicy_def]
  set dec : DecidablePred fun c : A ↦
    ∀ b : A, kernelBellmanActionVal Q r γ V b s ≤ kernelBellmanActionVal Q r γ V c s :=
    Classical.decPred _
  let u := @Finset.filter A _ dec Finset.univ
  have hu : u.Nonempty := by
    obtain ⟨c, hc, hsup⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun d ↦ kernelBellmanActionVal Q r γ V d s)
    refine ⟨c, Finset.mem_filter.mpr ⟨hc, fun b ↦ ?_⟩⟩
    rw [← hsup]
    exact Finset.le_sup' (fun d ↦ kernelBellmanActionVal Q r γ V d s) (Finset.mem_univ b)
  change u.min' hu = a ↔ _
  have hmem : ∀ c : A, c ∈ u ↔
      ∀ b : A, kernelBellmanActionVal Q r γ V b s ≤ kernelBellmanActionVal Q r γ V c s := fun c ↦ by
    simp [u]
  refine ⟨fun h ↦ ?_, fun ⟨hmax, hlt⟩ ↦ ?_⟩
  · subst h
    refine ⟨(hmem _).mp (Finset.min'_mem u hu), fun b hb ↦ lt_of_le_of_ne
      ((hmem _).mp (Finset.min'_mem u hu) b) fun heq ↦ ?_⟩
    have hbu : b ∈ u := (hmem b).mpr fun c ↦
      ((hmem _).mp (Finset.min'_mem u hu) c).trans heq.symm.le
    exact (not_le_of_gt hb) (Finset.min'_le u b hbu)
  · have hle : u.min' hu ≤ a := Finset.min'_le u a ((hmem a).mpr hmax)
    refine le_antisymm hle (not_lt.mp fun hmin_lt ↦ ?_)
    exact (not_lt_of_ge ((hmem _).mp (Finset.min'_mem u hu) a)) (hlt (u.min' hu) hmin_lt)

/-- `kernelGreedyPolicy Q r γ V` is greedy with respect to `V`. -/
theorem isKernelGreedyPolicy_kernelGreedyPolicy (γ : ℝ) (V : BoundedBorelMap S ℝ) :
    IsKernelGreedyPolicy Q r γ V (kernelGreedyPolicy Q r γ V) :=
  isKernelGreedyPolicy_iff.mpr fun s ↦
    ((kernelGreedyPolicy_eq_iff Q r γ V s (kernelGreedyPolicy Q r γ V s)).mp rfl).1

/-- Evaluating `kernelBellmanActionVal` at `kernelGreedyPolicy Q r γ V s` attains
`kernelOptBellmanOp Q r γ V s`. -/
theorem kernelBellmanActionVal_kernelGreedyPolicy (γ : ℝ) (V : BoundedBorelMap S ℝ) (s : S) :
    kernelBellmanActionVal Q r γ V (kernelGreedyPolicy Q r γ V s) s =
      kernelOptBellmanOp Q r γ V s := by
  refine le_antisymm
    (kernelBellmanActionVal_le_kernelOptBellmanOp Q r γ V (kernelGreedyPolicy Q r γ V s) s) ?_
  rw [kernelOptBellmanOp_apply]
  exact Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦
    isKernelGreedyPolicy_kernelGreedyPolicy Q r γ V s a

/-- The least-maximizer greedy policy `kernelGreedyPolicy Q r γ V : S → A` is measurable. -/
theorem measurable_kernelGreedyPolicy [MeasurableSpace A] (γ : ℝ) (V : BoundedBorelMap S ℝ) :
    Measurable (kernelGreedyPolicy Q r γ V) := by
  intro B _hB
  have hpre : kernelGreedyPolicy Q r γ V ⁻¹' B =
      ⋃ a : A, ⋃ (_ : a ∈ B), kernelGreedyPolicy Q r γ V ⁻¹' {a} := by ext s; simp
  rw [hpre]
  refine MeasurableSet.iUnion fun a ↦ ?_
  by_cases ha : a ∈ B
  · simp only [ha, Set.iUnion_true]
    have hsing : kernelGreedyPolicy Q r γ V ⁻¹' {a} =
        (⋂ b : A, {s | kernelBellmanActionVal Q r γ V b s ≤ kernelBellmanActionVal Q r γ V a s}) ∩
        ⋂ b : A, {s | b < a →
          kernelBellmanActionVal Q r γ V b s < kernelBellmanActionVal Q r γ V a s} := by
      ext s; simp [kernelGreedyPolicy_eq_iff]
    rw [hsing]
    refine (MeasurableSet.iInter fun b ↦
      measurableSet_le (kernelBellmanActionVal Q r γ V b).measurable
        (kernelBellmanActionVal Q r γ V a).measurable).inter (MeasurableSet.iInter fun b ↦ ?_)
    by_cases hba : b < a
    · simp only [hba, forall_const]
      exact measurableSet_lt (kernelBellmanActionVal Q r γ V b).measurable
        (kernelBellmanActionVal Q r γ V a).measurable
    · simp [hba]
  · simp [ha]
end LeastMaximizerSelector

section MeasurableGreedyOptimality
variable {S A : Type*} [MeasurableSpace S] [Fintype A] [LinearOrder A] [Nonempty A]
  [MeasurableSpace A] [DiscreteMeasurableSpace A]
variable (Q : A → Kernel S S) [∀ a, IsMarkovKernel (Q a)] (r : A → BoundedBorelMap S ℝ)

/-- Evaluating `kernelPolicyBellmanOp` along `kernelGreedyPolicy Q r γ V` yields `T* V`. -/
theorem kernelPolicyBellmanOp_kernelGreedyPolicy (γ : ℝ) (V : BoundedBorelMap S ℝ) :
    kernelPolicyBellmanOp Q r γ (kernelGreedyPolicy Q r γ V)
      (measurable_kernelGreedyPolicy Q r γ V) V = kernelOptBellmanOp Q r γ V :=
  (isKernelGreedyPolicy_iff_kernelPolicyBellmanOp_eq Q r
    (measurable_kernelGreedyPolicy Q r γ V)).mp (isKernelGreedyPolicy_kernelGreedyPolicy Q r γ V)

/-- The canonical measurable greedy policy for `kernelOptValue` attains `kernelOptValue`. -/
theorem kernelPolicyValue_kernelGreedyPolicy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    kernelPolicyValue Q r hγ₀ hγ₁ (kernelGreedyPolicy Q r γ (kernelOptValue Q r hγ₀ hγ₁))
      (measurable_kernelGreedyPolicy Q r γ (kernelOptValue Q r hγ₀ hγ₁)) =
      kernelOptValue Q r hγ₀ hγ₁ :=
  kernelPolicyValue_eq_kernelOptValue_of_isKernelGreedyPolicy Q r hγ₀ hγ₁
    (measurable_kernelGreedyPolicy Q r γ (kernelOptValue Q r hγ₀ hγ₁))
    (isKernelGreedyPolicy_kernelGreedyPolicy Q r γ (kernelOptValue Q r hγ₀ hγ₁))

/-- Existence of an optimal measurable stationary policy attaining `kernelOptValue`. -/
theorem exists_measurable_kernelPolicyValue_eq_kernelOptValue {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ (π : S → A) (hπ : Measurable π),
      kernelPolicyValue Q r hγ₀ hγ₁ π hπ = kernelOptValue Q r hγ₀ hγ₁ :=
  ⟨kernelGreedyPolicy Q r γ (kernelOptValue Q r hγ₀ hγ₁),
    measurable_kernelGreedyPolicy Q r γ (kernelOptValue Q r hγ₀ hγ₁),
    kernelPolicyValue_kernelGreedyPolicy Q r hγ₀ hγ₁⟩
end MeasurableGreedyOptimality

end ProbabilityTheory

end
end
