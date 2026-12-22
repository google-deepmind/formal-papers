module

public import PaperLib.Probability.Control.FellerBellman

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Vanishing-Discount Limits, Average-Reward Optimality Equations, and Canonical Verification

This module develops undiscounted Bellman operators, the average-reward optimality equation (ACOE),
stationary policy Poisson equations, canonical Bellman-maximizing policies, relative discounted
Bellman identities and uniform equicontinuity on pseudometric state spaces, Arzelà–Ascoli
vanishing-discount subsequence convergence and Lipschitz ACOE existence on compact pseudometric
spaces, finite-horizon telescoping and Cesàro average-gain convergence, ACOE verification bounds and
scalar gain uniqueness, and the `Bool` transient-state separation counterexample distinguishing pure
long-run average-gain optimality from canonical Bellman optimality.

## Main declarations

* `ProbabilityTheory.averageQValue`, `ProbabilityTheory.marginalAverageQValue`,
  `ProbabilityTheory.averageBellmanOp`: undiscounted action `Q`-value, binary (`Bool`) marginal
  average `Q`-value, and undiscounted Bellman operator $\mathcal{T}_\mu^{\mathrm{av}}$.
* `ProbabilityTheory.SatisfiesACOE`, `ProbabilityTheory.SatisfiesPolicyPoisson`,
  `ProbabilityTheory.IsCanonicalPolicy`: average-reward optimality equation, policy Poisson
  equation, and canonical Bellman-maximizing policy predicates.
* `ProbabilityTheory.relativeBellmanEq_of_sub_const`,
  `ProbabilityTheory.uniformEquicontinuous_relativeDiscountedValueInf`,
  `ProbabilityTheory.uniformEquicontinuous_relativeDiscountedValueRef`: relative Bellman identity
  and `L`-Lipschitz / `UniformEquicontinuous` bounds.
* `ProbabilityTheory.exists_subseq_tendsto_satisfiesACOE_inf`,
  `ProbabilityTheory.exists_subseq_tendsto_satisfiesACOE_ref`,
  `ProbabilityTheory.exists_satisfiesACOE_of_lipschitzWith`: vanishing-discount Arzelà–Ascoli
  subsequence convergence and Lipschitz ACOE existence.
* `ProbabilityTheory.sum_iterate_policyTransitionOp_of_satisfiesPolicyPoisson`,
  `ProbabilityTheory.abs_cesaro_sub_gain_le_of_satisfiesPolicyPoisson`,
  `ProbabilityTheory.tendsto_cesaro_of_satisfiesPolicyPoisson`: finite-horizon telescoping and
  `2 * B / N` Cesàro average-gain convergence.
* `ProbabilityTheory.sum_iterate_policyTransitionOp_le_of_satisfiesACOE`,
  `ProbabilityTheory.gain_le_of_satisfiesPolicyPoisson_of_satisfiesACOE`,
  `ProbabilityTheory.acoe_gain_unique_of_attained`,
  `ProbabilityTheory.acoe_gain_unique_finite`, `ProbabilityTheory.acoe_gain_unique_bcf`:
  verification bound, gain comparison, and scalar gain uniqueness `g₁ = g₂`.
* `ProbabilityTheory.exists_pure_gain_optimal_not_canonical`: `Bool` transient-state separation
  counterexample.

## References

* Saad Kriouile, Mohamad Assaad, *Minimizing the Age of Incorrect Information for Real-time
  Tracking of Markov Remote Sources*, arXiv:2102.03245 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

section AverageOptimalityDefinitions

namespace ProbabilityTheory

variable {X A : Type*}

/-- One-step average-reward $Q$-value
$Q_\mu^h(x, a) = r(x, a) - \mu\,c(x, a) + (K_a h)(x)$ at shadow price $\mu \in \mathbb{R}$. -/
def averageQValue (r c : X → A → ℝ) (K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (μ : ℝ) (h : X → ℝ) (x : X)
    (a : A) : ℝ :=
  netReward r c μ x a + K a h x

/-- Definitional formula for `averageQValue r c K μ h`. -/
lemma averageQValue_def (r c : X → A → ℝ) (K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (μ : ℝ) (h : X → ℝ) :
    averageQValue r c K μ h = fun x a ↦ netReward r c μ x a + K a h x := rfl

/-- Pointwise evaluation of `averageQValue r c K μ h` at state `x` and action `a`. -/
@[simp, grind =]
lemma averageQValue_apply (r c : X → A → ℝ) (K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (μ : ℝ) (h : X → ℝ)
    (x : X) (a : A) :
    averageQValue r c K μ h x a = r x a - μ * c x a + K a h x := rfl

/-- Shadow-price decomposition of average $Q$-values:
$Q_\mu^{h_F - \mu h_G}(x, a) = (r(x, a) + (K_a h_F)(x)) - \mu\,(c(x, a) + (K_a h_G)(x))$. -/
theorem averageQValue_netReward_sub (r c : X → A → ℝ) (K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (μ : ℝ)
    (hF hG : X → ℝ) (x : X) (a : A) :
    averageQValue r c K μ (fun y ↦ hF y - μ * hG y) x a =
      (r x a + K a hF x) - μ * (c x a + K a hG x) := by
  simp only [averageQValue_apply]
  have hsub : (fun y ↦ hF y - μ * hG y) = hF - μ • hG := rfl
  rw [hsub, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Binary-action marginal average $Q$-value
$v_\mu^h(x) = Q_\mu^h(x, \mathrm{true}) - Q_\mu^h(x, \mathrm{false})$ on action space `Bool`. -/
def marginalAverageQValue (r c : X → Bool → ℝ) (K : Bool → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (μ : ℝ)
    (h : X → ℝ) (x : X) : ℝ :=
  averageQValue r c K μ h x true - averageQValue r c K μ h x false

/-- Definitional formula for `marginalAverageQValue r c K μ h`. -/
lemma marginalAverageQValue_def (r c : X → Bool → ℝ) (K : Bool → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (μ : ℝ)
    (h : X → ℝ) :
    marginalAverageQValue r c K μ h =
      fun x ↦ averageQValue r c K μ h x true - averageQValue r c K μ h x false := rfl

/-- Pointwise evaluation of `marginalAverageQValue r c K μ h` at state `x`. -/
@[simp, grind =]
lemma marginalAverageQValue_apply (r c : X → Bool → ℝ) (K : Bool → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (μ : ℝ)
    (h : X → ℝ) (x : X) :
    marginalAverageQValue r c K μ h x =
      averageQValue r c K μ h x true - averageQValue r c K μ h x false := rfl

/-- Undiscounted Bellman optimality operator
$(\mathcal{T}_\mu^{\mathrm{av}} h)(x) = \sup_{a \in A} Q_\mu^h(x, a)$ on $X \to \mathbb{R}$. -/
noncomputable def averageBellmanOp (r c : X → A → ℝ) (K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (μ : ℝ)
    (h : X → ℝ) (x : X) : ℝ :=
  sSup (Set.range fun a : A ↦ averageQValue r c K μ h x a)

/-- Definitional formula for `averageBellmanOp r c K μ h`. -/
lemma averageBellmanOp_def (r c : X → A → ℝ) (K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (μ : ℝ)
    (h : X → ℝ) :
    averageBellmanOp r c K μ h =
      fun x ↦ sSup (Set.range fun a : A ↦ averageQValue r c K μ h x a) := rfl

/-- Pointwise evaluation of `averageBellmanOp r c K μ h` at state `x`. -/
@[simp, grind =]
lemma averageBellmanOp_apply (r c : X → A → ℝ) (K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (μ : ℝ) (h : X → ℝ)
    (x : X) :
    averageBellmanOp r c K μ h x = sSup (Set.range fun a : A ↦ averageQValue r c K μ h x a) := rfl

/-- On any finite action space $A$, the action range $a \mapsto Q_\mu^h(x, a)$ is automatically
bounded above (`BddAbove`). -/
theorem bddAbove_range_averageQValue_of_finite [Finite A] (r c : X → A → ℝ)
    (K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (μ : ℝ) (h : X → ℝ) (x : X) :
    BddAbove (Set.range fun a : A ↦ averageQValue r c K μ h x a) :=
  (Set.finite_range _).bddAbove

/-- Binary-action evaluation formula
$(\mathcal{T}_\mu^{\mathrm{av}} h)(x) = \max(Q_\mu^h(x, \mathrm{false}),
Q_\mu^h(x, \mathrm{true}))$. -/
theorem averageBellmanOp_bool_apply (r c : X → Bool → ℝ) (K : Bool → (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (μ : ℝ) (h : X → ℝ) (x : X) :
    averageBellmanOp r c K μ h x =
      max (averageQValue r c K μ h x false) (averageQValue r c K μ h x true) := by
  have hbdd := bddAbove_range_averageQValue_of_finite r c K μ h x
  rw [averageBellmanOp_apply]
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_)
    (max_le (le_csSup hbdd (Set.mem_range_self false)) (le_csSup hbdd (Set.mem_range_self true)))
  rintro _ ⟨a, rfl⟩
  cases a
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- A pair $(g, h) \in \mathbb{R} \times (X \to \mathbb{R})$ satisfies the average-reward optimality
equation (ACOE) at price $\mu$ if $g + h(x) = (\mathcal{T}_\mu^{\mathrm{av}} h)(x)$ for all
$x \in X$. -/
def SatisfiesACOE (r c : X → A → ℝ) (K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (μ g : ℝ) (h : X → ℝ) :
    Prop :=
  ∀ x : X, g + h x = averageBellmanOp r c K μ h x

/-- Pointwise characterization of `SatisfiesACOE`. -/
@[simp, grind =]
lemma satisfiesACOE_iff {r c : X → A → ℝ} {K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)} {μ g : ℝ}
    {h : X → ℝ} :
    SatisfiesACOE r c K μ g h ↔ ∀ x : X, g + h x = averageBellmanOp r c K μ h x := Iff.rfl

/-- Policy Poisson equation $g + h(x) = Q_\mu^h(x, \pi(x))$ for all $x \in X$. -/
def SatisfiesPolicyPoisson (r c : X → A → ℝ) (K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (μ : ℝ) (π : X → A)
    (g : ℝ) (h : X → ℝ) : Prop :=
  ∀ x : X, g + h x = averageQValue r c K μ h x (π x)

/-- Pointwise characterization of `SatisfiesPolicyPoisson`. -/
@[simp, grind =]
lemma satisfiesPolicyPoisson_iff {r c : X → A → ℝ} {K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)} {μ : ℝ}
    {π : X → A} {g : ℝ} {h : X → ℝ} :
    SatisfiesPolicyPoisson r c K μ π g h ↔ ∀ x : X, g + h x = averageQValue r c K μ h x (π x) :=
  Iff.rfl

/-- A stationary policy $\pi : X \to A$ is a canonical policy for $(g, h)$ if $(g, h)$ satisfies
both the ACOE and the policy Poisson equation for $\pi$. -/
def IsCanonicalPolicy (r c : X → A → ℝ) (K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (μ g : ℝ) (h : X → ℝ)
    (π : X → A) : Prop :=
  SatisfiesACOE r c K μ g h ∧ SatisfiesPolicyPoisson r c K μ π g h

/-- Conjunctive characterization of `IsCanonicalPolicy` as ACOE plus policy Poisson satisfaction. -/
@[simp, grind =]
lemma isCanonicalPolicy_iff {r c : X → A → ℝ} {K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)} {μ g : ℝ}
    {h : X → ℝ} {π : X → A} :
    IsCanonicalPolicy r c K μ g h π ↔
      SatisfiesACOE r c K μ g h ∧ SatisfiesPolicyPoisson r c K μ π g h := Iff.rfl

/-- On any finite nonempty action space $A$, the undiscounted Bellman maximum
$(\mathcal{T}_\mu^{\mathrm{av}} h)(x)$ is attained at some action $a \in A$. -/
theorem exists_averageQValue_eq_averageBellmanOp_of_finite [Finite A] [Nonempty A]
    (r c : X → A → ℝ) (K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (μ : ℝ) (h : X → ℝ) (x : X) :
    ∃ a : A, averageQValue r c K μ h x a = averageBellmanOp r c K μ h x := by
  have hfin : (Set.range fun b : A ↦ averageQValue r c K μ h x b).Finite := Set.finite_range _
  obtain ⟨a, ha⟩ :=
    hfin.isCompact.sSup_mem (Set.range_nonempty fun b : A ↦ averageQValue r c K μ h x b)
  exact ⟨a, ha⟩

/-- On any finite nonempty action space $A$, every ACOE solution $(g, h)$ admits a canonical
stationary policy $\pi : X \to A$. -/
theorem exists_isCanonicalPolicy_of_satisfiesACOE [Finite A] [Nonempty A] {r c : X → A → ℝ}
    {K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)} {μ g : ℝ} {h : X → ℝ} (hACOE : SatisfiesACOE r c K μ g h) :
    ∃ π : X → A, IsCanonicalPolicy r c K μ g h π := by
  choose π hπ using fun x : X ↦ exists_averageQValue_eq_averageBellmanOp_of_finite r c K μ h x
  exact ⟨π, hACOE, fun x ↦ (hACOE x).trans (hπ x).symm⟩

end ProbabilityTheory

end AverageOptimalityDefinitions

section ACOEWitnesses

namespace ProbabilityTheory

/-- Non-vacuity witness for `ProbabilityTheory.SatisfiesACOE` on nontrivial state and action spaces
(`Bool`). -/
theorem exists_nontrivial_satisfiesACOE :
    ∃ (X : Type) (_ : Nontrivial X) (r c : X → Bool → ℝ) (K : Bool → (X → ℝ) →ₗ[ℝ] (X → ℝ))
      (μ g : ℝ) (h : X → ℝ), SatisfiesACOE r c K μ g h ∧ g ≠ 0 := by
  refine ⟨Bool, inferInstance, (fun x a ↦ if x = true ∧ a = true then 2 else 0), (fun _ _ ↦ 0),
    (fun _ ↦ deterministicExpectationOp (fun x ↦ !x)), 0, 1,
    (fun x ↦ if x = true then 1 else 0), fun x ↦ ?_, one_ne_zero⟩
  rw [averageBellmanOp_bool_apply]
  cases x <;> norm_num [averageQValue_apply]

/-- Non-tautology witness: $(1, 0)$ fails `SatisfiesACOE` when rewards and costs vanish on `Bool`.
-/
theorem exists_not_satisfiesACOE :
    ∃ (r c : Bool → Bool → ℝ) (K : Bool → (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ)) (μ g : ℝ)
      (h : Bool → ℝ), ¬ SatisfiesACOE r c K μ g h := by
  refine ⟨(fun _ _ ↦ 0), (fun _ _ ↦ 0), (fun _ ↦ deterministicExpectationOp (fun x ↦ !x)),
    0, 1, (fun _ ↦ 0), fun H ↦ ?_⟩
  have h0 := H false
  rw [averageBellmanOp_bool_apply] at h0
  norm_num [averageQValue_apply] at h0

/-- Non-vacuity witness for `ProbabilityTheory.SatisfiesPolicyPoisson` on nontrivial `Bool`. -/
theorem exists_nontrivial_satisfiesPolicyPoisson :
    ∃ (X : Type) (_ : Nontrivial X) (r c : X → Bool → ℝ) (K : Bool → (X → ℝ) →ₗ[ℝ] (X → ℝ))
      (μ : ℝ) (π : X → Bool) (g : ℝ) (h : X → ℝ),
      SatisfiesPolicyPoisson r c K μ π g h ∧ g ≠ 0 := by
  refine ⟨Bool, inferInstance, (fun x a ↦ if x = true ∧ a = true then 2 else 0), (fun _ _ ↦ 0),
    (fun _ ↦ deterministicExpectationOp (fun x ↦ !x)), 0, id, 1,
    (fun x ↦ if x = true then 1 else 0), fun x ↦ ?_, one_ne_zero⟩
  cases x <;> norm_num [averageQValue_apply]

/-- Non-tautology witness for `ProbabilityTheory.SatisfiesPolicyPoisson` on `Bool`. -/
theorem exists_not_satisfiesPolicyPoisson :
    ∃ (r c : Bool → Bool → ℝ) (K : Bool → (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ)) (μ : ℝ)
      (π : Bool → Bool) (g : ℝ) (h : Bool → ℝ), ¬ SatisfiesPolicyPoisson r c K μ π g h := by
  refine ⟨(fun _ _ ↦ 0), (fun _ _ ↦ 0), (fun _ ↦ deterministicExpectationOp (fun x ↦ !x)),
    0, id, 1, (fun _ ↦ 0), fun H ↦ ?_⟩
  have h0 := H false
  norm_num [averageQValue_apply] at h0

/-- Non-vacuity witness for `ProbabilityTheory.IsCanonicalPolicy` on nontrivial `Bool`. -/
theorem exists_nontrivial_isCanonicalPolicy :
    ∃ (X : Type) (_ : Nontrivial X) (r c : X → Bool → ℝ) (K : Bool → (X → ℝ) →ₗ[ℝ] (X → ℝ))
      (μ g : ℝ) (h : X → ℝ) (π : X → Bool), IsCanonicalPolicy r c K μ g h π ∧ g ≠ 0 := by
  refine ⟨Bool, inferInstance, (fun x a ↦ if x = true ∧ a = true then 2 else 0), (fun _ _ ↦ 0),
    (fun _ ↦ deterministicExpectationOp (fun x ↦ !x)), 0, 1,
    (fun x ↦ if x = true then 1 else 0), id, ⟨fun x ↦ ?_, fun x ↦ ?_⟩, one_ne_zero⟩
  · rw [averageBellmanOp_bool_apply]
    cases x <;> norm_num [averageQValue_apply]
  · cases x <;> norm_num [averageQValue_apply]

/-- Non-tautology witness for `ProbabilityTheory.IsCanonicalPolicy` on `Bool`. -/
theorem exists_not_isCanonicalPolicy :
    ∃ (r c : Bool → Bool → ℝ) (K : Bool → (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ)) (μ g : ℝ)
      (h : Bool → ℝ) (π : Bool → Bool), ¬ IsCanonicalPolicy r c K μ g h π := by
  refine ⟨(fun _ _ ↦ 0), (fun _ _ ↦ 0), (fun _ ↦ deterministicExpectationOp (fun x ↦ !x)),
    0, 1, (fun _ ↦ 0), id, fun H ↦ ?_⟩
  have h0 := H.2 false
  norm_num [averageQValue_apply] at h0

end ProbabilityTheory

end ACOEWitnesses

section VanishingDiscountAndArzelaAscoli

open Filter Topology
open scoped BoundedContinuousFunction NNReal

namespace ProbabilityTheory

section RelativeEquicontinuity

variable {X A : Type*} [PseudoMetricSpace X] [TopologicalSpace A] [CompactSpace A] [Nonempty A]

/-- Relative Bellman identity: for any $0 \le \gamma < 1$, Feller Markov operator $T$, and scalar
$k \in \mathbb{R}$, the shifted function $h = V_{\gamma, \mu}^* - k \mathbf{1}_X$ satisfies
$(1 - \gamma) k + h(x) = (\mathcal{T}_{\gamma, \mu} h)(x)$ for every $x \in X$. -/
theorem relativeBellmanEq_of_sub_const (r c : X × A →ᵇ ℝ) {T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)}
    (hT : IsFellerMarkovOp T) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ k : ℝ) (x : X) :
    (1 - γ) * k + (optimalDiscountedValueBCF r c T γ μ - BoundedContinuousFunction.const X k) x =
      discountedBellmanOpBCF r c T γ μ
        (optimalDiscountedValueBCF r c T γ μ - BoundedContinuousFunction.const X k) x := by
  let V := optimalDiscountedValueBCF r c T γ μ
  let h := V - BoundedContinuousFunction.const X k
  have hfp := congr_arg (fun f : X →ᵇ ℝ ↦ f x)
    (discountedBellmanOpBCF_optimalDiscountedValueBCF r c hγ₀ hγ₁ hT.lipschitzWith_one μ)
  have hshift : ∀ a : A, discountedQOpBCF r c T γ μ h (x, a) =
      discountedQOpBCF r c T γ μ V (x, a) - γ * k := fun a ↦ by
    simp only [discountedQOpBCF_apply, h, hT.map_sub_const, sub_apply,
      BoundedContinuousFunction.const_apply]
    ring
  have hlhs : (1 - γ) * k + h x = V x - γ * k := by
    simp only [h, sub_apply, BoundedContinuousFunction.const_apply]
    ring
  rw [hlhs]
  refine le_antisymm ?_ ?_
  · obtain ⟨a₀, ha₀⟩ := exists_action_discountedQOpBCF_eq r c T γ μ V x
    have hle := discountedQOpBCF_le_discountedBellmanOpBCF r c T γ μ h x a₀
    rw [hshift a₀, ha₀, hfp] at hle
    exact hle
  · obtain ⟨a₀, ha₀⟩ := exists_action_discountedQOpBCF_eq r c T γ μ h x
    have hle := discountedQOpBCF_le_discountedBellmanOpBCF r c T γ μ V x a₀
    rw [← ha₀, hshift a₀, ← hfp]
    exact sub_le_sub_right hle _

/-- Relative Bellman identity for the infimum-normalized value $h_{\gamma, \mu}$. -/
theorem relativeDiscountedValueInf_bellman_eq (r c : X × A →ᵇ ℝ) {T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)}
    (hT : IsFellerMarkovOp T) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : ℝ) (x : X) :
    (1 - γ) * sInf (Set.range (optimalDiscountedValueBCF r c T γ μ)) +
        relativeDiscountedValueInf r c T γ μ x =
      discountedBellmanOpBCF r c T γ μ (relativeDiscountedValueInf r c T γ μ) x :=
  relativeBellmanEq_of_sub_const r c hT hγ₀ hγ₁ μ _ x

/-- Relative Bellman identity for the reference-state value $h_{\gamma, \mu}^{\mathrm{ref}}$. -/
theorem relativeDiscountedValueRef_bellman_eq (r c : X × A →ᵇ ℝ) {T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)}
    (hT : IsFellerMarkovOp T) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : ℝ) (x₀ x : X) :
    (1 - γ) * optimalDiscountedValueBCF r c T γ μ x₀ +
        relativeDiscountedValueRef r c T γ μ x₀ x =
      discountedBellmanOpBCF r c T γ μ (relativeDiscountedValueRef r c T γ μ x₀) x :=
  relativeBellmanEq_of_sub_const r c hT hγ₀ hγ₁ μ _ x

/-- Under $L$-Lipschitz invariance of $\mathcal{T}_{\gamma, \mu}$, the infimum-normalized relative
discounted value $h_{\gamma, \mu}$ is $L$-Lipschitz. -/
theorem lipschitzWith_relativeDiscountedValueInf (r c : X × A →ᵇ ℝ)
    {T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hT : LipschitzWith 1 T)
    (μ : ℝ) {L : ℝ≥0}
    (hInv : ∀ v : X →ᵇ ℝ, LipschitzWith L v →
      LipschitzWith L (discountedBellmanOpBCF r c T γ μ v)) :
    LipschitzWith L (relativeDiscountedValueInf r c T γ μ) := by
  change LipschitzWith L fun x ↦ optimalDiscountedValueBCF r c T γ μ x -
    sInf (Set.range (optimalDiscountedValueBCF r c T γ μ))
  simpa only [add_zero] using
    (lipschitzWith_optimalDiscountedValueBCF r c hγ₀ hγ₁ hT μ hInv).sub (LipschitzWith.const _)

/-- Under $L$-Lipschitz invariance of $\mathcal{T}_{\gamma, \mu}$, the reference-state relative
discounted value $h_{\gamma, \mu}^{\mathrm{ref}}$ is $L$-Lipschitz. -/
theorem lipschitzWith_relativeDiscountedValueRef (r c : X × A →ᵇ ℝ)
    {T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hT : LipschitzWith 1 T)
    (μ : ℝ) (x₀ : X) {L : ℝ≥0}
    (hInv : ∀ v : X →ᵇ ℝ, LipschitzWith L v →
      LipschitzWith L (discountedBellmanOpBCF r c T γ μ v)) :
    LipschitzWith L (relativeDiscountedValueRef r c T γ μ x₀) := by
  change LipschitzWith L fun x ↦
    optimalDiscountedValueBCF r c T γ μ x - optimalDiscountedValueBCF r c T γ μ x₀
  simpa only [add_zero] using
    (lipschitzWith_optimalDiscountedValueBCF r c hγ₀ hγ₁ hT μ hInv).sub (LipschitzWith.const _)

/-- Reference-state oscillation bound $|h_{\gamma, \mu}^{\mathrm{ref}}(x)| \le L\,d(x, x_0)$. -/
theorem abs_relativeDiscountedValueRef_le_mul_dist (r c : X × A →ᵇ ℝ)
    {T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hT : LipschitzWith 1 T)
    (μ : ℝ) (x₀ : X) {L : ℝ≥0}
    (hInv : ∀ v : X →ᵇ ℝ, LipschitzWith L v →
      LipschitzWith L (discountedBellmanOpBCF r c T γ μ v)) (x : X) :
    |relativeDiscountedValueRef r c T γ μ x₀ x| ≤ (L : ℝ) * dist x x₀ := by
  rw [relativeDiscountedValueRef_apply, ← Real.dist_eq]
  exact (lipschitzWith_optimalDiscountedValueBCF r c hγ₀ hγ₁ hT μ hInv).dist_le_mul x x₀

/-- Nonnegativity $0 \le h_{\gamma, \mu}(x)$ of the infimum-normalized relative value. -/
theorem relativeDiscountedValueInf_nonneg (r c : X × A →ᵇ ℝ) (T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ))
    (γ μ : ℝ) (x : X) :
    0 ≤ relativeDiscountedValueInf r c T γ μ x := by
  rw [relativeDiscountedValueInf_apply, sub_nonneg]
  exact csInf_le (optimalDiscountedValueBCF r c T γ μ).isBounded_range.bddBelow ⟨x, rfl⟩

/-- Attainment of $\inf_{y \in X} V_{\gamma, \mu}^*(y)$ on a nonempty compact space $X$. -/
theorem exists_optimalDiscountedValueBCF_eq_sInf [CompactSpace X] [Nonempty X] (r c : X × A →ᵇ ℝ)
    (T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)) (γ μ : ℝ) :
    ∃ y₀ : X, optimalDiscountedValueBCF r c T γ μ y₀ =
      sInf (Set.range (optimalDiscountedValueBCF r c T γ μ)) := by
  let v := optimalDiscountedValueBCF r c T γ μ
  obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty v.continuous.continuousOn
  refine ⟨y₀, le_antisymm (le_csInf (Set.range_nonempty v) ?_)
    (csInf_le v.isBounded_range.bddBelow ⟨y₀, rfl⟩)⟩
  rintro _ ⟨x, rfl⟩
  exact hy₀ (Set.mem_univ x)

/-- Diameter bound $h_{\gamma, \mu}(x) \le L\,\mathrm{diam}(X)$ on a nonempty compact pseudometric
space $X$. -/
theorem relativeDiscountedValueInf_le_mul_diam [CompactSpace X] [Nonempty X] (r c : X × A →ᵇ ℝ)
    {T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hT : LipschitzWith 1 T)
    (μ : ℝ) {L : ℝ≥0}
    (hInv : ∀ v : X →ᵇ ℝ, LipschitzWith L v →
      LipschitzWith L (discountedBellmanOpBCF r c T γ μ v)) (x : X) :
    relativeDiscountedValueInf r c T γ μ x ≤ (L : ℝ) * Metric.diam (Set.univ : Set X) := by
  obtain ⟨y₀, hy₀⟩ := exists_optimalDiscountedValueBCF_eq_sInf r c T γ μ
  have hLip := lipschitzWith_optimalDiscountedValueBCF r c hγ₀ hγ₁ hT μ hInv
  rw [relativeDiscountedValueInf_apply, ← hy₀]
  exact ((le_abs_self _).trans_eq (Real.dist_eq _ _).symm).trans
    ((hLip.dist_le_mul x y₀).trans (mul_le_mul_of_nonneg_left
      (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ x) (Set.mem_univ y₀))
      L.coe_nonneg))

/-- Uniform equicontinuity of any indexed family of infimum-normalized relative discounted values
$h_{\gamma_i, \mu}$ preserving a common Lipschitz modulus $L$. -/
theorem uniformEquicontinuous_relativeDiscountedValueInf {ι : Type*} (r c : X × A →ᵇ ℝ)
    {T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)} (γ : ι → ℝ) (hγ₀ : ∀ i, 0 ≤ γ i) (hγ₁ : ∀ i, γ i < 1)
    (hT : LipschitzWith 1 T) (μ : ℝ) {L : ℝ≥0}
    (hInv : ∀ (i : ι) (v : X →ᵇ ℝ), LipschitzWith L v →
      LipschitzWith L (discountedBellmanOpBCF r c T (γ i) μ v)) :
    UniformEquicontinuous (fun i x ↦ relativeDiscountedValueInf r c T (γ i) μ x) :=
  LipschitzWith.uniformEquicontinuous _ L fun i ↦
    lipschitzWith_relativeDiscountedValueInf r c (hγ₀ i) (hγ₁ i) hT μ (hInv i)

/-- Uniform equicontinuity of any indexed family of reference-state relative discounted values
$h_{\gamma_i, \mu}^{\mathrm{ref}}$ preserving a common Lipschitz modulus $L$. -/
theorem uniformEquicontinuous_relativeDiscountedValueRef {ι : Type*} (r c : X × A →ᵇ ℝ)
    {T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)} (γ : ι → ℝ) (hγ₀ : ∀ i, 0 ≤ γ i) (hγ₁ : ∀ i, γ i < 1)
    (hT : LipschitzWith 1 T) (μ : ℝ) (x₀ : X) {L : ℝ≥0}
    (hInv : ∀ (i : ι) (v : X →ᵇ ℝ), LipschitzWith L v →
      LipschitzWith L (discountedBellmanOpBCF r c T (γ i) μ v)) :
    UniformEquicontinuous (fun i x ↦ relativeDiscountedValueRef r c T (γ i) μ x₀ x) :=
  LipschitzWith.uniformEquicontinuous _ L fun i ↦
    lipschitzWith_relativeDiscountedValueRef r c (hγ₀ i) (hγ₁ i) hT μ x₀ (hInv i)

private lemma aCOEEq_of_tendsto_discountedBellmanOpBCF (r c : X × A →ᵇ ℝ)
    {T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)} (hT : LipschitzWith 1 T) (μ : ℝ) {γ g : ℕ → ℝ}
    {h : ℕ → (X →ᵇ ℝ)} {gstar : ℝ} {hstar : X →ᵇ ℝ} (hγ : Tendsto γ atTop (𝓝 1))
    (hg : Tendsto g atTop (𝓝 gstar)) (hh : Tendsto h atTop (𝓝 hstar))
    (heq : ∀ (n : ℕ) (x : X), g n + h n x = discountedBellmanOpBCF r c T (γ n) μ (h n) x)
    (x : X) :
    gstar + hstar x = sSup (Set.range fun a : A ↦ r (x, a) - μ * c (x, a) + T hstar (x, a)) := by
  have hx_lim : Tendsto (fun n : ℕ ↦ h n x) atTop (𝓝 (hstar x)) :=
    ((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto _).comp hh
  have hTh : Tendsto (fun n : ℕ ↦ T (h n)) atTop (𝓝 (T hstar)) :=
    (hT.continuous.tendsto _).comp hh
  have hQ_lim : Tendsto (fun n : ℕ ↦ discountedQOpBCF r c T (γ n) μ (h n)) atTop
      (𝓝 (discountedQOpBCF r c T 1 μ hstar)) := by
    simp only [discountedQOpBCF_def]
    exact tendsto_const_nhds.add (hγ.smul hTh)
  have hsup_lim : Tendsto (fun n : ℕ ↦ discountedBellmanOpBCF r c T (γ n) μ (h n) x) atTop
      (𝓝 (discountedBellmanOpBCF r c T 1 μ hstar x)) :=
    ((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto _).comp
      ((lipschitzWith_one_supActionBCF.continuous.tendsto _).comp hQ_lim)
  have hEqLim := tendsto_nhds_unique (hg.add hx_lim) (hsup_lim.congr fun n ↦ (heq n x).symm)
  simpa only [discountedBellmanOpBCF_apply, discountedQOpBCF_apply, one_mul] using hEqLim

private lemma exists_subseq_tendsto_arzela_ascoli [CompactSpace X] {g : ℕ → ℝ}
    {h : ℕ → (X →ᵇ ℝ)} {M a b : ℝ} {L : ℝ≥0} (hg : ∀ n, g n ∈ Set.Icc (-M) M)
    (hh_bdd : ∀ n x, h n x ∈ Set.Icc a b) (hh_lip : ∀ n, LipschitzWith L (h n)) :
    ∃ (gstar : ℝ) (hstar : X →ᵇ ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (g ∘ φ) atTop (𝓝 gstar) ∧ Tendsto (h ∘ φ) atTop (𝓝 hstar) ∧
        LipschitzWith L hstar ∧ ∀ x, hstar x ∈ Set.Icc a b := by
  have hc : Continuous (fun t : ℝ ↦ (L : ℝ) * t) := by fun_prop
  have hcomp_h : IsCompact (closure (Set.range h)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Set.Icc a b) isCompact_Icc (Set.range h) ?_ ?_
    · rintro _ x ⟨n, rfl⟩
      exact hh_bdd n x
    · refine Metric.equicontinuous_of_continuity_modulus (fun t : ℝ ↦ (L : ℝ) * t)
        (by simpa only [mul_zero] using hc.tendsto 0) _ ?_
      rintro x y ⟨_, ⟨n, rfl⟩⟩
      exact (hh_lip n).dist_le_mul x y
  obtain ⟨⟨gstar, hstar⟩, _, φ, hφ, hlim⟩ :=
    (isCompact_Icc.prod hcomp_h).tendsto_subseq (x := fun n ↦ (g n, h n))
      fun n ↦ ⟨hg n, subset_closure ⟨n, rfl⟩⟩
  rw [Prod.tendsto_iff] at hlim
  have hpt : ∀ x, Tendsto (fun k : ℕ ↦ h (φ k) x) atTop (𝓝 (hstar x)) := fun x ↦
    ((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto _).comp hlim.2
  refine ⟨gstar, hstar, φ, hφ, hlim.1, hlim.2,
    LipschitzWith.of_dist_le_mul fun x y ↦ le_of_tendsto ((hpt x).dist (hpt y))
      (Eventually.of_forall fun k ↦ (hh_lip (φ k)).dist_le_mul x y),
    fun x ↦ isClosed_Icc.mem_of_tendsto (hpt x) (Eventually.of_forall fun k ↦ hh_bdd (φ k) x)⟩

/-- Vanishing-discount Arzelà–Ascoli subsequence convergence for infimum-normalized relative
discounted values $h_{\gamma_n, \mu}$ on a nonempty compact pseudometric space $X$. -/
theorem exists_subseq_tendsto_satisfiesACOE_inf [CompactSpace X] [Nonempty X] (r c : X × A →ᵇ ℝ)
    {T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)} (K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (hT : IsFellerMarkovOp T)
    (hKT : ∀ (v : X →ᵇ ℝ) (x : X) (a : A), K a v x = T v (x, a)) (μ : ℝ) {γ : ℕ → ℝ}
    (hγ₀ : ∀ n, 0 ≤ γ n) (hγ₁ : ∀ n, γ n < 1) (hγ_lim : Tendsto γ atTop (𝓝 1)) {L : ℝ≥0}
    (hInv : ∀ (n : ℕ) (v : X →ᵇ ℝ), LipschitzWith L v →
      LipschitzWith L (discountedBellmanOpBCF r c T (γ n) μ v)) :
    ∃ (gstar : ℝ) (hstar : X →ᵇ ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
        Tendsto (fun k ↦ (1 - γ (φ k)) *
          sInf (Set.range (optimalDiscountedValueBCF r c T (γ (φ k)) μ))) atTop (𝓝 gstar) ∧
        Tendsto (fun k ↦ relativeDiscountedValueInf r c T (γ (φ k)) μ) atTop (𝓝 hstar) ∧
        LipschitzWith L hstar ∧
        (∀ x, 0 ≤ hstar x ∧ hstar x ≤ (L : ℝ) * Metric.diam (Set.univ : Set X)) ∧
        SatisfiesACOE (fun x a ↦ r (x, a)) (fun x a ↦ c (x, a)) K μ gstar hstar := by
  let M := ‖discountedNetRewardBCF r c μ‖
  let g : ℕ → ℝ := fun n ↦ (1 - γ n) * sInf (Set.range (optimalDiscountedValueBCF r c T (γ n) μ))
  let h : ℕ → (X →ᵇ ℝ) := fun n ↦ relativeDiscountedValueInf r c T (γ n) μ
  have hT_lip := hT.lipschitzWith_one
  have hg_bdd : ∀ n, g n ∈ Set.Icc (-M) M := fun n ↦ by
    obtain ⟨y₀, hy₀⟩ := exists_optimalDiscountedValueBCF_eq_sInf r c T (γ n) μ
    have hnorm := norm_optimalDiscountedValueBCF_le_netReward r c (hγ₀ n) (hγ₁ n) hT_lip
      hT.map_zero μ
    have h1γ : 0 < 1 - γ n := sub_pos.mpr (hγ₁ n)
    refine abs_le.mp ?_
    dsimp only [g]
    rw [← hy₀, abs_mul, abs_of_pos h1γ, ← le_div_iff₀' h1γ]
    exact (BoundedContinuousFunction.norm_coe_le_norm _ y₀).trans hnorm
  have hh_bdd : ∀ n x, h n x ∈ Set.Icc 0 ((L : ℝ) * Metric.diam (Set.univ : Set X)) := fun n x ↦
    ⟨relativeDiscountedValueInf_nonneg r c T (γ n) μ x,
      relativeDiscountedValueInf_le_mul_diam r c (hγ₀ n) (hγ₁ n) hT_lip μ (hInv n) x⟩
  have hh_lip : ∀ n, LipschitzWith L (h n) := fun n ↦
    lipschitzWith_relativeDiscountedValueInf r c (hγ₀ n) (hγ₁ n) hT_lip μ (hInv n)
  obtain ⟨gstar, hstar, φ, hφ, hg_lim, hh_lim, hstar_lip, hstar_bdd⟩ :=
    exists_subseq_tendsto_arzela_ascoli hg_bdd hh_bdd hh_lip
  refine ⟨gstar, hstar, φ, hφ, hg_lim, hh_lim, hstar_lip, hstar_bdd, fun x ↦ ?_⟩
  have heq := aCOEEq_of_tendsto_discountedBellmanOpBCF r c hT_lip μ
    (hγ_lim.comp hφ.tendsto_atTop) hg_lim hh_lim
    (fun k y ↦ relativeDiscountedValueInf_bellman_eq r c hT (hγ₀ (φ k)) (hγ₁ (φ k)) μ y) x
  rw [heq, averageBellmanOp_apply]
  congr 1; ext y; simp only [Set.mem_range, averageQValue_apply, hKT hstar x]

/-- Vanishing-discount Arzelà–Ascoli subsequence convergence for reference-state relative
discounted values $h_{\gamma_n, \mu}^{\mathrm{ref}}$ at $x_0 \in X$, yielding $h^*(x_0) = 0$. -/
theorem exists_subseq_tendsto_satisfiesACOE_ref [CompactSpace X] (r c : X × A →ᵇ ℝ)
    {T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)} (K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (hT : IsFellerMarkovOp T)
    (hKT : ∀ (v : X →ᵇ ℝ) (x : X) (a : A), K a v x = T v (x, a)) (μ : ℝ) (x₀ : X) {γ : ℕ → ℝ}
    (hγ₀ : ∀ n, 0 ≤ γ n) (hγ₁ : ∀ n, γ n < 1) (hγ_lim : Tendsto γ atTop (𝓝 1)) {L : ℝ≥0}
    (hInv : ∀ (n : ℕ) (v : X →ᵇ ℝ), LipschitzWith L v →
      LipschitzWith L (discountedBellmanOpBCF r c T (γ n) μ v)) :
    ∃ (gstar : ℝ) (hstar : X →ᵇ ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
        Tendsto (fun k ↦ (1 - γ (φ k)) * optimalDiscountedValueBCF r c T (γ (φ k)) μ x₀)
          atTop (𝓝 gstar) ∧
        Tendsto (fun k ↦ relativeDiscountedValueRef r c T (γ (φ k)) μ x₀) atTop (𝓝 hstar) ∧
        LipschitzWith L hstar ∧ hstar x₀ = 0 ∧
        SatisfiesACOE (fun x a ↦ r (x, a)) (fun x a ↦ c (x, a)) K μ gstar hstar := by
  let M := ‖discountedNetRewardBCF r c μ‖
  let B := (L : ℝ) * Metric.diam (Set.univ : Set X)
  let g : ℕ → ℝ := fun n ↦ (1 - γ n) * optimalDiscountedValueBCF r c T (γ n) μ x₀
  let h : ℕ → (X →ᵇ ℝ) := fun n ↦ relativeDiscountedValueRef r c T (γ n) μ x₀
  have hT_lip := hT.lipschitzWith_one
  have hg_bdd : ∀ n, g n ∈ Set.Icc (-M) M := fun n ↦ by
    have hnorm := norm_optimalDiscountedValueBCF_le_netReward r c (hγ₀ n) (hγ₁ n) hT_lip
      hT.map_zero μ
    have h1γ : 0 < 1 - γ n := sub_pos.mpr (hγ₁ n)
    refine abs_le.mp ?_
    dsimp only [g]
    rw [abs_mul, abs_of_pos h1γ, ← le_div_iff₀' h1γ]
    exact (BoundedContinuousFunction.norm_coe_le_norm _ x₀).trans hnorm
  have hh_bdd : ∀ n x, h n x ∈ Set.Icc (-B) B := fun n x ↦ by
    rw [Set.mem_Icc, ← abs_le]
    refine (abs_relativeDiscountedValueRef_le_mul_dist r c (hγ₀ n) (hγ₁ n) hT_lip μ x₀
      (hInv n) x).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ x) (Set.mem_univ x₀))
      L.coe_nonneg
  have hh_lip : ∀ n, LipschitzWith L (h n) := fun n ↦
    lipschitzWith_relativeDiscountedValueRef r c (hγ₀ n) (hγ₁ n) hT_lip μ x₀ (hInv n)
  obtain ⟨gstar, hstar, φ, hφ, hg_lim, hh_lim, hstar_lip, -⟩ :=
    exists_subseq_tendsto_arzela_ascoli hg_bdd hh_bdd hh_lip
  have hx0 : hstar x₀ = 0 := by
    have hpt : Tendsto (fun k : ℕ ↦ h (φ k) x₀) atTop (𝓝 (hstar x₀)) :=
      ((BoundedContinuousFunction.evalCLM ℝ x₀).continuous.tendsto _).comp hh_lim
    have h0 : Tendsto (fun k : ℕ ↦ h (φ k) x₀) atTop (𝓝 0) := by
      simp only [h, relativeDiscountedValueRef_self]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hpt h0
  refine ⟨gstar, hstar, φ, hφ, hg_lim, hh_lim, hstar_lip, hx0, fun x ↦ ?_⟩
  have heq := aCOEEq_of_tendsto_discountedBellmanOpBCF r c hT_lip μ
    (hγ_lim.comp hφ.tendsto_atTop) hg_lim hh_lim
    (fun k y ↦ relativeDiscountedValueRef_bellman_eq r c hT (hγ₀ (φ k)) (hγ₁ (φ k)) μ x₀ y) x
  rw [heq, averageBellmanOp_apply]
  congr 1; ext y; simp only [Set.mem_range, averageQValue_apply, hKT hstar x]

/-- Direct existence of an $L$-Lipschitz ACOE solution $(g^*, h^*)$ on a nonempty compact
pseudometric space $X$ whenever $\mathcal{T}_{\gamma, \mu}$ preserves $L$-Lipschitz functions for
all $\gamma \in (0, 1)$. -/
theorem exists_satisfiesACOE_of_lipschitzWith [CompactSpace X] [Nonempty X] (r c : X × A →ᵇ ℝ)
    {T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)} (K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (hT : IsFellerMarkovOp T)
    (hKT : ∀ (v : X →ᵇ ℝ) (x : X) (a : A), K a v x = T v (x, a)) (μ : ℝ) {L : ℝ≥0}
    (hInv : ∀ ⦃γ : ℝ⦄, 0 < γ → γ < 1 → ∀ v : X →ᵇ ℝ, LipschitzWith L v →
      LipschitzWith L (discountedBellmanOpBCF r c T γ μ v)) :
    ∃ (gstar : ℝ) (hstar : X →ᵇ ℝ),
      LipschitzWith L hstar ∧
        (∀ x, 0 ≤ hstar x ∧ hstar x ≤ (L : ℝ) * Metric.diam (Set.univ : Set X)) ∧
        SatisfiesACOE (fun x a ↦ r (x, a)) (fun x a ↦ c (x, a)) K μ gstar hstar := by
  let γ : ℕ → ℝ := fun n ↦ 1 - (1 / 2 : ℝ) ^ (n + 1)
  have hγ_pos : ∀ n, 0 < γ n := fun n ↦ by
    have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos n)
    dsimp only [γ]; linarith
  have hγ₁ : ∀ n, γ n < 1 := fun n ↦ by
    have hpos : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
    dsimp only [γ]; linarith
  have hγ_lim : Tendsto γ atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  obtain ⟨gstar, hstar, _, -, -, -, hLip, hBdd, hACOE⟩ :=
    exists_subseq_tendsto_satisfiesACOE_inf r c K hT hKT μ (fun n ↦ (hγ_pos n).le) hγ₁ hγ_lim
      (fun n ↦ hInv (hγ_pos n) (hγ₁ n))
  exact ⟨gstar, hstar, hLip, hBdd, hACOE⟩

end RelativeEquicontinuity

end ProbabilityTheory

end VanishingDiscountAndArzelaAscoli

section CanonicalVerificationAndUniqueness

open Filter Topology
open scoped BoundedContinuousFunction

namespace ProbabilityTheory

variable {X A : Type*}

/-- Finite-horizon $N$-step telescoping expectation identity under the policy Poisson equation:
$\sum_{t=0}^{N-1} (P_\pi^{[t]} r_{\mu, \pi})(x) = N g + h(x) - (P_\pi^{[N]} h)(x)$. -/
theorem sum_iterate_policyTransitionOp_of_satisfiesPolicyPoisson {r c : X → A → ℝ}
    {K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)} (hK : ∀ a, IsMarkovExpectationOp (K a)) {μ : ℝ} {π : X → A}
    {g : ℝ} {h : X → ℝ} (hPoiss : SatisfiesPolicyPoisson r c K μ π g h) (N : ℕ) (x : X) :
    ∑ t ∈ Finset.range N,
        ((policyTransitionOp K π)^[t] (fun y ↦ netReward r c μ y (π y))) x =
      (N : ℝ) * g + h x - ((policyTransitionOp K π)^[N] h) x := by
  let P := policyTransitionOp K π
  have hP : IsMarkovExpectationOp P := IsMarkovExpectationOp.policyTransitionOp hK π
  have hstep : (fun y ↦ netReward r c μ y (π y)) = (fun _ ↦ g) - (P h - h) := by
    ext y
    have hy := hPoiss y
    simp only [averageQValue_apply, netReward_apply, Pi.sub_apply, P,
      policyTransitionOp_apply] at hy ⊢
    linarith
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      Function.iterate_succ_apply']
    have hiter :
        (P^[N] (fun y ↦ netReward r c μ y (π y))) x = g - ((P (P^[N] h)) x - (P^[N] h) x) := by
      rw [hstep, ← pow_apply_eq_iterate, map_sub, map_sub, pow_apply_eq_iterate,
        pow_apply_eq_iterate, pow_apply_eq_iterate, Pi.sub_apply, Pi.sub_apply,
        hP.iterate_map_const g N, ← Function.iterate_succ_apply, Function.iterate_succ_apply']
    linarith

/-- Quantitative Cesàro average-gain bound $|N^{-1} \sum_{t=0}^{N-1} (P_\pi^{[t]} r_{\mu, \pi})(x)
- g| \le 2 B / N$ for $N \ge 1$ under a bounded policy Poisson solution $|h| \le B$. -/
theorem abs_cesaro_sub_gain_le_of_satisfiesPolicyPoisson {r c : X → A → ℝ}
    {K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)} (hK : ∀ a, IsMarkovExpectationOp (K a)) {μ : ℝ} {π : X → A}
    {g B : ℝ} {h : X → ℝ} (hPoiss : SatisfiesPolicyPoisson r c K μ π g h) (hB : ∀ y, |h y| ≤ B)
    {N : ℕ} (hN : 0 < N) (x : X) :
    |(∑ t ∈ Finset.range N,
        ((policyTransitionOp K π)^[t] (fun y ↦ netReward r c μ y (π y))) x) / (N : ℝ) - g| ≤
      2 * B / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [sum_iterate_policyTransitionOp_of_satisfiesPolicyPoisson hK hPoiss N x]
  have hsub : ((N : ℝ) * g + h x - ((policyTransitionOp K π)^[N] h) x) / (N : ℝ) - g =
      (h x - ((policyTransitionOp K π)^[N] h) x) / (N : ℝ) := by
    field_simp [hN_pos.ne']; ring
  rw [hsub, abs_div, abs_of_pos hN_pos]
  refine div_le_div_of_nonneg_right ?_ hN_pos.le
  have hP := IsMarkovExpectationOp.policyTransitionOp hK π
  exact ((abs_sub _ _).trans (add_le_add (hB x) (hP.iterate_abs_apply_le hB N x))).trans_eq
    (two_mul B).symm

/-- Cesàro long-run average-gain convergence to $g$ under a bounded policy Poisson solution. -/
theorem tendsto_cesaro_of_satisfiesPolicyPoisson {r c : X → A → ℝ}
    {K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)} (hK : ∀ a, IsMarkovExpectationOp (K a)) {μ : ℝ} {π : X → A}
    {g B : ℝ} {h : X → ℝ} (hPoiss : SatisfiesPolicyPoisson r c K μ π g h) (hB : ∀ y, |h y| ≤ B)
    (x : X) :
    Tendsto (fun N : ℕ ↦
        (∑ t ∈ Finset.range N,
          ((policyTransitionOp K π)^[t] (fun y ↦ netReward r c μ y (π y))) x) / (N : ℝ))
      atTop (𝓝 g) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun N : ℕ ↦ 2 * B / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [Real.norm_eq_abs]
  exact abs_cesaro_sub_gain_le_of_satisfiesPolicyPoisson hK hPoiss hB hN x

/-- ACOE finite-horizon verification bound: if $(g^*, h^*)$ solves the ACOE with
$a \mapsto Q_\mu^{h^*}(y, a)$ bounded above at every $y \in X$, then for every policy $\pi$,
horizon $N \in \mathbb{N}$, and state $x \in X$,
$\sum_{t=0}^{N-1} (P_\pi^{[t]} r_{\mu, \pi})(x) \le N g^* + h^*(x) - (P_\pi^{[N]} h^*)(x)$. -/
theorem sum_iterate_policyTransitionOp_le_of_satisfiesACOE {r c : X → A → ℝ}
    {K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)} (hK : ∀ a, IsMarkovExpectationOp (K a)) {μ gstar : ℝ}
    {hstar : X → ℝ} (hACOE : SatisfiesACOE r c K μ gstar hstar)
    (hbdd : ∀ y : X, BddAbove (Set.range fun a : A ↦ averageQValue r c K μ hstar y a))
    (π : X → A) (N : ℕ) (x : X) :
    ∑ t ∈ Finset.range N,
        ((policyTransitionOp K π)^[t] (fun y ↦ netReward r c μ y (π y))) x ≤
      (N : ℝ) * gstar + hstar x - ((policyTransitionOp K π)^[N] hstar) x := by
  let P := policyTransitionOp K π
  have hP : IsMarkovExpectationOp P := IsMarkovExpectationOp.policyTransitionOp hK π
  have hstep : (fun y ↦ netReward r c μ y (π y)) ≤ (fun _ ↦ gstar) - (P hstar - hstar) := by
    intro y
    have hle : averageQValue r c K μ hstar y (π y) ≤ averageBellmanOp r c K μ hstar y :=
      le_csSup (hbdd y) (Set.mem_range_self (π y))
    rw [← hACOE y] at hle
    simp only [averageQValue_apply, netReward_apply, Pi.sub_apply, P,
      policyTransitionOp_apply] at hle ⊢
    linarith
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      Function.iterate_succ_apply']
    have hmono := hP.iterate_mono N hstep x
    have hlin : (P^[N] ((fun _ ↦ gstar) - (P hstar - hstar))) x =
        gstar - ((P (P^[N] hstar)) x - (P^[N] hstar) x) := by
      rw [← pow_apply_eq_iterate, map_sub, map_sub, pow_apply_eq_iterate, pow_apply_eq_iterate,
        pow_apply_eq_iterate, Pi.sub_apply, Pi.sub_apply, hP.iterate_map_const gstar N,
        ← Function.iterate_succ_apply, Function.iterate_succ_apply']
    linarith

/-- Gain comparison $g \le g^*$ on a nonempty state space $X$ between any policy with bounded
Poisson solution $(g, h)$ and any bounded ACOE solution $(g^*, h^*)$ with bounded-above action
ranges. -/
theorem gain_le_of_satisfiesPolicyPoisson_of_satisfiesACOE [Nonempty X] {r c : X → A → ℝ}
    {K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)} (hK : ∀ a, IsMarkovExpectationOp (K a))
    {μ g gstar B Bstar : ℝ} {h hstar : X → ℝ} {π : X → A}
    (hPoiss : SatisfiesPolicyPoisson r c K μ π g h) (hB : ∀ y, |h y| ≤ B)
    (hACOE : SatisfiesACOE r c K μ gstar hstar)
    (hbdd : ∀ y : X, BddAbove (Set.range fun a : A ↦ averageQValue r c K μ hstar y a))
    (hBstar : ∀ y, |hstar y| ≤ Bstar) :
    g ≤ gstar := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hP := IsMarkovExpectationOp.policyTransitionOp hK π
  have hdiff : ∀ N : ℕ, (N : ℝ) * (g - gstar) ≤ 2 * (max B 0 + max Bstar 0) := fun N ↦ by
    have h1 := sum_iterate_policyTransitionOp_of_satisfiesPolicyPoisson hK hPoiss N x₀
    have h2 := sum_iterate_policyTransitionOp_le_of_satisfiesACOE hK hACOE hbdd π N x₀
    have hB0 : ∀ y, |h y| ≤ max B 0 := fun y ↦ (hB y).trans (le_max_left B 0)
    have hBs0 : ∀ y, |hstar y| ≤ max Bstar 0 := fun y ↦ (hBstar y).trans (le_max_left Bstar 0)
    have hh_bdd :=
      ((abs_sub _ _).trans (add_le_add (hB0 x₀) (hP.iterate_abs_apply_le hB0 N x₀))).trans_eq
        (two_mul _).symm
    have hhs_bdd :=
      ((abs_sub _ _).trans (add_le_add (hBs0 x₀) (hP.iterate_abs_apply_le hBs0 N x₀))).trans_eq
        (two_mul _).symm
    linarith [(abs_le.mp hh_bdd).1, (abs_le.mp hhs_bdd).2]
  have hlim : Tendsto (fun N : ℕ ↦ 2 * (max B 0 + max Bstar 0) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsub_le : g - gstar ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact (le_div_iff₀' (Nat.cast_pos.mpr hN)).mpr (hdiff N)
  linarith

/-- Scalar gain uniqueness $g_1 = g_2$ across any two bounded ACOE solutions with bounded-above
action ranges and attained maxima on a nonempty state space $X$. -/
theorem acoe_gain_unique_of_attained [Nonempty X] {r c : X → A → ℝ}
    {K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)} (hK : ∀ a, IsMarkovExpectationOp (K a))
    {μ g₁ g₂ B₁ B₂ : ℝ} {h₁ h₂ : X → ℝ}
    (hACOE₁ : SatisfiesACOE r c K μ g₁ h₁)
    (hbdd₁ : ∀ y, BddAbove (Set.range fun a : A ↦ averageQValue r c K μ h₁ y a))
    (hatt₁ : ∀ y, ∃ a : A, averageQValue r c K μ h₁ y a = averageBellmanOp r c K μ h₁ y)
    (hB₁ : ∀ y, |h₁ y| ≤ B₁)
    (hACOE₂ : SatisfiesACOE r c K μ g₂ h₂)
    (hbdd₂ : ∀ y, BddAbove (Set.range fun a : A ↦ averageQValue r c K μ h₂ y a))
    (hatt₂ : ∀ y, ∃ a : A, averageQValue r c K μ h₂ y a = averageBellmanOp r c K μ h₂ y)
    (hB₂ : ∀ y, |h₂ y| ≤ B₂) :
    g₁ = g₂ := by
  choose π₁ hπ₁ using hatt₁
  choose π₂ hπ₂ using hatt₂
  have hPoiss₁ : SatisfiesPolicyPoisson r c K μ π₁ g₁ h₁ := fun y ↦ (hACOE₁ y).trans (hπ₁ y).symm
  have hPoiss₂ : SatisfiesPolicyPoisson r c K μ π₂ g₂ h₂ := fun y ↦ (hACOE₂ y).trans (hπ₂ y).symm
  exact le_antisymm
    (gain_le_of_satisfiesPolicyPoisson_of_satisfiesACOE hK hPoiss₁ hB₁ hACOE₂ hbdd₂ hB₂)
    (gain_le_of_satisfiesPolicyPoisson_of_satisfiesACOE hK hPoiss₂ hB₂ hACOE₁ hbdd₁ hB₁)

/-- Scalar gain uniqueness $g_1 = g_2$ across any two bounded ACOE solutions on a nonempty state
space $X$ when the action space $A$ is finite and nonempty. -/
theorem acoe_gain_unique_finite [Nonempty X] [Finite A] [Nonempty A] {r c : X → A → ℝ}
    {K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)} (hK : ∀ a, IsMarkovExpectationOp (K a))
    {μ g₁ g₂ B₁ B₂ : ℝ} {h₁ h₂ : X → ℝ}
    (hACOE₁ : SatisfiesACOE r c K μ g₁ h₁) (hB₁ : ∀ y, |h₁ y| ≤ B₁)
    (hACOE₂ : SatisfiesACOE r c K μ g₂ h₂) (hB₂ : ∀ y, |h₂ y| ≤ B₂) :
    g₁ = g₂ := by
  exact acoe_gain_unique_of_attained hK hACOE₁
    (bddAbove_range_averageQValue_of_finite r c K μ h₁)
    (exists_averageQValue_eq_averageBellmanOp_of_finite r c K μ h₁) hB₁ hACOE₂
    (bddAbove_range_averageQValue_of_finite r c K μ h₂)
    (exists_averageQValue_eq_averageBellmanOp_of_finite r c K μ h₂) hB₂

/-- Scalar gain uniqueness $g_1 = g_2$ for bounded continuous ACOE solutions
$h_1, h_2 \in C_b(X, \mathbb{R})$ on a nonempty topological space $X$ with compact nonempty action
space $A$. -/
theorem acoe_gain_unique_bcf [TopologicalSpace X] [Nonempty X] [TopologicalSpace A]
    [CompactSpace A] [Nonempty A] (r c : X × A →ᵇ ℝ) (T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ))
    {K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)} (hK : ∀ a, IsMarkovExpectationOp (K a))
    (hKT : ∀ (v : X →ᵇ ℝ) (x : X) (a : A), K a v x = T v (x, a)) {μ g₁ g₂ : ℝ}
    {h₁ h₂ : X →ᵇ ℝ}
    (hACOE₁ : SatisfiesACOE (fun x a ↦ r (x, a)) (fun x a ↦ c (x, a)) K μ g₁ h₁)
    (hACOE₂ : SatisfiesACOE (fun x a ↦ r (x, a)) (fun x a ↦ c (x, a)) K μ g₂ h₂) :
    g₁ = g₂ := by
  have hQeq : ∀ (v : X →ᵇ ℝ) (y : X) (a : A),
      averageQValue (fun x b ↦ r (x, b)) (fun x b ↦ c (x, b)) K μ v y a =
        discountedQOpBCF r c T 1 μ v (y, a) := fun v y a ↦ by
    simp only [averageQValue_apply, discountedQOpBCF_apply, hKT v y a, one_mul]
  refine acoe_gain_unique_of_attained hK hACOE₁ (fun y ↦ ?_) (fun y ↦ ?_)
    (fun y ↦ Real.norm_eq_abs (h₁ y) ▸ h₁.norm_coe_le_norm y) hACOE₂ (fun y ↦ ?_) (fun y ↦ ?_)
    (fun y ↦ Real.norm_eq_abs (h₂ y) ▸ h₂.norm_coe_le_norm y)
  · simpa only [hQeq h₁ y] using bddAbove_action_range (discountedQOpBCF r c T 1 μ h₁) y
  · simpa only [averageBellmanOp_apply, ← discountedBellmanOpBCF_apply r c T 1 μ h₁ y, hQeq h₁ y]
      using exists_action_discountedQOpBCF_eq r c T 1 μ h₁ y
  · simpa only [hQeq h₂ y] using bddAbove_action_range (discountedQOpBCF r c T 1 μ h₂) y
  · simpa only [averageBellmanOp_apply, ← discountedBellmanOpBCF_apply r c T 1 μ h₂ y, hQeq h₂ y]
      using exists_action_discountedQOpBCF_eq r c T 1 μ h₂ y

end ProbabilityTheory

end CanonicalVerificationAndUniqueness

section TransientGainSeparation

open Filter Topology

namespace ProbabilityTheory

/-- Transient-state separation counterexample on `Bool`: there exist bounded rewards and Markov
expectation operators on `Bool` for which the optimal average gain is $g^* = 0$ (solved by
$h^*(x) = \mathbf{1}_{\{x = \mathrm{true}\}}$), and the constant policy $\pi \equiv \mathrm{false}$
achieves long-run Cesàro average gain $0 = g^*$ from every initial state with bounded Poisson
solution $(0, 0)$ while strictly failing canonical Bellman maximization at the transient state
`true`: $Q_0^0(\mathrm{true}, \pi(\mathrm{true})) = 0 < 1 = (\mathcal{T}_0^{\mathrm{av}} 0)
(\mathrm{true})$. -/
theorem exists_pure_gain_optimal_not_canonical :
    ∃ (r c : Bool → Bool → ℝ) (K : Bool → (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ)),
      (∀ a, IsMarkovExpectationOp (K a)) ∧
        ∃ (gstar : ℝ) (hstar hpi : Bool → ℝ) (π : Bool → Bool),
          gstar = 0 ∧
            SatisfiesACOE r c K 0 gstar hstar ∧
            SatisfiesPolicyPoisson r c K 0 π gstar hpi ∧
            (∀ x : Bool, Tendsto (fun N : ℕ ↦
              (∑ t ∈ Finset.range N,
                ((policyTransitionOp K π)^[t] (fun y ↦ netReward r c 0 y (π y))) x) / (N : ℝ))
              atTop (𝓝 gstar)) ∧
            averageQValue r c K 0 hpi true (π true) < averageBellmanOp r c K 0 hpi true := by
  let r : Bool → Bool → ℝ := fun x a ↦ if x = true ∧ a = true then 1 else 0
  let c : Bool → Bool → ℝ := fun _ _ ↦ 0
  let K : Bool → (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ) :=
    fun _ ↦ deterministicExpectationOp (fun _ ↦ false)
  have hK : ∀ a, IsMarkovExpectationOp (K a) :=
    fun _ ↦ isMarkovExpectationOp_deterministicExpectationOp _
  have hPoiss : SatisfiesPolicyPoisson r c K 0 (fun _ ↦ false) 0 (fun _ ↦ 0) := fun x ↦ by
    cases x <;> simp [r, c, K, averageQValue_apply]
  refine ⟨r, c, K, hK, 0, (fun x ↦ if x = true then 1 else 0), (fun _ ↦ 0), (fun _ ↦ false),
    rfl, ?_, hPoiss, fun x ↦ tendsto_cesaro_of_satisfiesPolicyPoisson hK hPoiss
      (B := 0) (fun _ ↦ by simp) x, ?_⟩
  · intro x
    rw [averageBellmanOp_bool_apply]
    cases x <;> simp [r, c, K, averageQValue_apply]
  · rw [averageBellmanOp_bool_apply]
    simp [r, c, K, averageQValue_apply]

end ProbabilityTheory

end TransientGainSeparation
