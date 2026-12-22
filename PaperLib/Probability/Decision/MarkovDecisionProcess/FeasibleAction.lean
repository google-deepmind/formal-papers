module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.UnichainAverageCost

/-!
# General Finite-State MDPs: State-Dependent Feasible Actions and Projection Bridge

Extends the finite-state discounted and unichain average-cost MDP framework (`BellmanDuality`,
`UnichainAverageCost`) to state-dependent nonempty feasible action sets `A : S → Finset Act`:

1. **Feasible rules, policies, and kernels**: `IsFeasibleRule`, `IsFeasibleStochasticPolicy`,
   and `IsFeasibleMDPKernel`, together with deterministic-to-stochastic and unconstrained-kernel
   compatibility lemmas.
2. **Canonical action projection bridge**: `defaultFeasibleAction` and `actionProjection` project
   arbitrary actions `a : Act` into `A s` while fixing `A s`, producing total-action extensions
   `feasibleKernel` and `feasibleCost` that preserve transition kernels (`IsMDPTransitionKernel`),
   policy transition matrices, and one-step policy costs for all feasible policies.
3. **Feasible Bellman operators and average-cost optimality**: `feasibleBellmanOp`,
   `feasibleOptValue`, `feasibleGreedyRule`, and the feasible Average-Cost Bellman Optimality
   Equation (`IsFeasibleAvgBellmanSol`), proved equivalent to the projected total-action theory.
4. **Feasible unichain MDPs, strict positivity, and uniqueness**: `IsFeasibleUnichainMDP` and its
   projection equivalence (`isFeasibleUnichainMDP_iff_isUnichainMDP`), irreducibility and
   `uniqueClosedClass = Set.univ` under strictly positive feasible transitions
   (`isFeasibleUnichainMDP_of_pos`), maximum-principle bias uniqueness modulo additive constants
   (`eq_const_add_of_isFeasibleAvgBellmanSol_of_pos`), and global stationary optimality
   characterization (`policyAverageCost_feasible_eq_optimal_iff_of_pos`).
5. **Concrete `Fin 2` witnesses**: positive and negative benchmarks separating genuinely
   state-dependent feasible unichain MDPs and feasible ACOE solutions from global kernels and
   non-unichain chains.

## Main declarations

* `ProbabilityTheory.IsFeasibleRule`, `ProbabilityTheory.IsFeasibleStochasticPolicy`,
  `ProbabilityTheory.IsFeasibleMDPKernel`, `ProbabilityTheory.defaultFeasibleAction`,
  `ProbabilityTheory.actionProjection`, `ProbabilityTheory.feasibleKernel`,
  `ProbabilityTheory.feasibleCost`, `ProbabilityTheory.isMDPTransitionKernel_feasibleKernel`.
* `ProbabilityTheory.feasibleBellmanOp`, `ProbabilityTheory.feasibleOptValue`,
  `ProbabilityTheory.feasibleBellmanOp_eq_mdpBellmanValueOp`,
  `ProbabilityTheory.feasibleBellmanOp_feasibleOptValue`, `ProbabilityTheory.feasibleGreedyRule`.
* `ProbabilityTheory.IsFeasibleAvgBellmanSol`,
  `ProbabilityTheory.isFeasibleAvgBellmanSol_iff_isAvgBellmanSol`,
  `ProbabilityTheory.IsFeasibleUnichainMDP`,
  `ProbabilityTheory.isFeasibleUnichainMDP_iff_isUnichainMDP`,
  `ProbabilityTheory.isFeasibleUnichainMDP_of_pos`,
  `ProbabilityTheory.eq_const_add_of_isFeasibleAvgBellmanSol_of_pos`,
  `ProbabilityTheory.policyAverageCost_feasible_eq_optimal_iff_of_pos`.

## References

* Oguzhan Alagoz, Sebastian A. Alvarez Avendaño, John Oruongo, Gabriel Zayas-Cabán, *Optimizing
  Patient Transitions to Skilled Nursing Facilities*, arXiv:2203.04335 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Matrix Topology
open scoped BigOperators Topology

namespace ProbabilityTheory

/-! ### 1. Feasible Rules, Stochastic Policies, and Kernels -/

section FeasibleDefs

variable {S Act : Type*}

/-- A deterministic decision rule `d : S → Act` is feasible for `A : S → Finset Act` if
`d s ∈ A s` at every state `s`. -/
def IsFeasibleRule (A : S → Finset Act) (d : S → Act) : Prop :=
  ∀ s : S, d s ∈ A s

/-- Definitional equality for `ProbabilityTheory.IsFeasibleRule`. -/
lemma isFeasibleRule_def (A : S → Finset Act) (d : S → Act) :
    IsFeasibleRule A d = (∀ s : S, d s ∈ A s) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsFeasibleRule`. -/
@[simp, grind =]
lemma isFeasibleRule_iff (A : S → Finset Act) (d : S → Act) :
    IsFeasibleRule A d ↔ ∀ s : S, d s ∈ A s :=
  Iff.rfl

/-- A stationary policy matrix `π : Matrix S Act ℝ` is feasible for `A : S → Finset Act` if it is
row-stochastic and assigns zero weight to every infeasible action `a ∉ A s`. -/
def IsFeasibleStochasticPolicy [Fintype Act] (A : S → Finset Act) (π : Matrix S Act ℝ) : Prop :=
  IsStochasticMatrix π ∧ ∀ s : S, ∀ a : Act, a ∉ A s → π s a = 0

/-- Definitional equality for `ProbabilityTheory.IsFeasibleStochasticPolicy`. -/
lemma isFeasibleStochasticPolicy_def [Fintype Act] (A : S → Finset Act) (π : Matrix S Act ℝ) :
    IsFeasibleStochasticPolicy A π =
      (IsStochasticMatrix π ∧ ∀ s : S, ∀ a : Act, a ∉ A s → π s a = 0) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsFeasibleStochasticPolicy`. -/
@[simp, grind =]
lemma isFeasibleStochasticPolicy_iff [Fintype Act] (A : S → Finset Act) (π : Matrix S Act ℝ) :
    IsFeasibleStochasticPolicy A π ↔
      IsStochasticMatrix π ∧ ∀ s : S, ∀ a : Act, a ∉ A s → π s a = 0 :=
  Iff.rfl

/-- Every feasible stochastic policy is row-stochastic. -/
lemma IsFeasibleStochasticPolicy.isStochasticMatrix [Fintype Act] {A : S → Finset Act}
    {π : Matrix S Act ℝ} (hπ : IsFeasibleStochasticPolicy A π) : IsStochasticMatrix π :=
  hπ.1

/-- A feasible stochastic policy assigns zero probability outside `A s`. -/
lemma IsFeasibleStochasticPolicy.eq_zero_of_notMem [Fintype Act] {A : S → Finset Act}
    {π : Matrix S Act ℝ} (hπ : IsFeasibleStochasticPolicy A π) {s : S} {a : Act}
    (ha : a ∉ A s) : π s a = 0 :=
  hπ.2 s a ha

/-- A deterministic stationary policy matrix is feasible iff its underlying rule is feasible. -/
theorem isFeasibleStochasticPolicy_deterministicPolicyMatrix [Fintype Act]
    (A : S → Finset Act) (d : S → Act) :
    IsFeasibleStochasticPolicy A (deterministicPolicyMatrix d) ↔ IsFeasibleRule A d := by
  refine ⟨fun h s ↦ ?_, fun hd ↦ ⟨isStochasticMatrix_deterministicPolicyMatrix d, fun s a ha ↦ ?_⟩⟩
  · by_contra hnot
    have h0 := h.eq_zero_of_notMem hnot
    rw [deterministicPolicyMatrix_apply_self] at h0
    exact one_ne_zero h0
  · exact deterministicPolicyMatrix_apply_of_ne d fun hEq ↦ ha (hEq ▸ hd s)

/-- Every feasible deterministic rule induces a feasible stochastic policy matrix. -/
lemma IsFeasibleRule.isFeasibleStochasticPolicy [Fintype Act] {A : S → Finset Act}
    {d : S → Act} (hd : IsFeasibleRule A d) :
    IsFeasibleStochasticPolicy A (deterministicPolicyMatrix d) :=
  (isFeasibleStochasticPolicy_deterministicPolicyMatrix A d).mpr hd

/-- A transition family `P : S → Act → S → ℝ` is a feasible MDP kernel for `A : S → Finset Act`
if `(P s a ·)` is a probability distribution on `S` for every state `s` and feasible action
`a ∈ A s`. -/
def IsFeasibleMDPKernel [Fintype S] (A : S → Finset Act) (P : S → Act → S → ℝ) : Prop :=
  ∀ s : S, ∀ a ∈ A s, (∀ s' : S, 0 ≤ P s a s') ∧ ∑ s' : S, P s a s' = 1

/-- Definitional equality for `ProbabilityTheory.IsFeasibleMDPKernel`. -/
lemma isFeasibleMDPKernel_def [Fintype S] (A : S → Finset Act) (P : S → Act → S → ℝ) :
    IsFeasibleMDPKernel A P =
      (∀ s : S, ∀ a ∈ A s, (∀ s' : S, 0 ≤ P s a s') ∧ ∑ s' : S, P s a s' = 1) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsFeasibleMDPKernel`. -/
@[simp, grind =]
lemma isFeasibleMDPKernel_iff [Fintype S] (A : S → Finset Act) (P : S → Act → S → ℝ) :
    IsFeasibleMDPKernel A P ↔
      ∀ s : S, ∀ a ∈ A s, (∀ s' : S, 0 ≤ P s a s') ∧ ∑ s' : S, P s a s' = 1 :=
  Iff.rfl

/-- Nonnegativity of feasible transition probabilities. -/
lemma IsFeasibleMDPKernel.nonneg [Fintype S] {A : S → Finset Act} {P : S → Act → S → ℝ}
    (hP : IsFeasibleMDPKernel A P) {s : S} {a : Act} (ha : a ∈ A s) (s' : S) :
    0 ≤ P s a s' :=
  (hP s a ha).1 s'

/-- Unit row sum for feasible transition probabilities. -/
lemma IsFeasibleMDPKernel.sum_eq_one [Fintype S] {A : S → Finset Act} {P : S → Act → S → ℝ}
    (hP : IsFeasibleMDPKernel A P) {s : S} {a : Act} (ha : a ∈ A s) :
    ∑ s' : S, P s a s' = 1 :=
  (hP s a ha).2

/-- Every unconstrained MDP transition kernel is feasible for any action constraint `A`. -/
lemma IsMDPTransitionKernel.isFeasibleMDPKernel [Fintype S] {P : S → Act → S → ℝ}
    (hP : IsMDPTransitionKernel P) (A : S → Finset Act) : IsFeasibleMDPKernel A P :=
  fun s a _ ↦ ⟨fun s' ↦ hP.nonneg s a s', hP.sum_eq_one s a⟩

end FeasibleDefs

/-! ### 2. Action Projection and Total-Action Kernel/Cost Bridge -/

section ActionProjection

variable {S Act : Type*}

/-- Canonical feasible fallback action at state `s` selected from `hA s : (A s).Nonempty`. -/
noncomputable def defaultFeasibleAction (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty)
    (s : S) : Act :=
  (hA s).choose

/-- Definitional equality for `ProbabilityTheory.defaultFeasibleAction`. -/
lemma defaultFeasibleAction_def (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty) (s : S) :
    defaultFeasibleAction A hA s = (hA s).choose :=
  rfl

/-- `defaultFeasibleAction A hA s` belongs to `A s`. -/
lemma defaultFeasibleAction_mem (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty) (s : S) :
    defaultFeasibleAction A hA s ∈ A s :=
  (hA s).choose_spec

/-- Action projection onto `A s`, fixing feasible actions `a ∈ A s` and mapping infeasible
actions to `defaultFeasibleAction A hA s`. -/
noncomputable def actionProjection (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty)
    (s : S) (a : Act) : Act := by
  classical
  exact if a ∈ A s then a else defaultFeasibleAction A hA s

/-- Definitional equality for `ProbabilityTheory.actionProjection`. -/
lemma actionProjection_def (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty) (s : S) (a : Act) :
    actionProjection A hA s a =
      by classical exact if a ∈ A s then a else defaultFeasibleAction A hA s :=
  rfl

/-- `actionProjection` acts as the identity on feasible actions `a ∈ A s`. -/
@[simp]
lemma actionProjection_of_mem (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty) {s : S} {a : Act}
    (ha : a ∈ A s) : actionProjection A hA s a = a := by
  classical
  simp [actionProjection_def, ha]

/-- `actionProjection` maps any infeasible action `a ∉ A s` to `defaultFeasibleAction A hA s`. -/
lemma actionProjection_of_notMem (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty) {s : S} {a : Act}
    (ha : a ∉ A s) : actionProjection A hA s a = defaultFeasibleAction A hA s := by
  classical
  simp [actionProjection_def, ha]

/-- The image of `actionProjection A hA s` always lies inside `A s`. -/
lemma actionProjection_mem (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty) (s : S) (a : Act) :
    actionProjection A hA s a ∈ A s := by
  classical
  rw [actionProjection_def]
  split_ifs with ha
  · exact ha
  · exact defaultFeasibleAction_mem A hA s

/-- Applying `actionProjection A hA` coordinatewise to any decision rule yields a feasible rule. -/
lemma isFeasibleRule_actionProjection (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty)
    (d : S → Act) : IsFeasibleRule A (fun s ↦ actionProjection A hA s (d s)) :=
  fun s ↦ actionProjection_mem A hA s (d s)

/-- Total-action extension of `P : S → Act → S → ℝ` via `actionProjection A hA`. -/
noncomputable def feasibleKernel (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty)
    (P : S → Act → S → ℝ) (s : S) (a : Act) (s' : S) : ℝ :=
  P s (actionProjection A hA s a) s'

/-- Definitional equality for `ProbabilityTheory.feasibleKernel`. -/
lemma feasibleKernel_def (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty)
    (P : S → Act → S → ℝ) :
    feasibleKernel A hA P = fun s a s' ↦ P s (actionProjection A hA s a) s' :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.feasibleKernel`. -/
@[simp, grind =]
lemma feasibleKernel_apply (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty)
    (P : S → Act → S → ℝ) (s : S) (a : Act) (s' : S) :
    feasibleKernel A hA P s a s' = P s (actionProjection A hA s a) s' :=
  rfl

/-- On feasible actions `a ∈ A s`, `feasibleKernel A hA P` agrees with `P`. -/
lemma feasibleKernel_of_mem (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty)
    (P : S → Act → S → ℝ) {s : S} {a : Act} (ha : a ∈ A s) (s' : S) :
    feasibleKernel A hA P s a s' = P s a s' := by
  rw [feasibleKernel_apply, actionProjection_of_mem A hA ha]

/-- Total-action extension of cost `c : S → Act → ℝ` via `actionProjection A hA`. -/
noncomputable def feasibleCost (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty)
    (c : S → Act → ℝ) (s : S) (a : Act) : ℝ :=
  c s (actionProjection A hA s a)

/-- Definitional equality for `ProbabilityTheory.feasibleCost`. -/
lemma feasibleCost_def (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty) (c : S → Act → ℝ) :
    feasibleCost A hA c = fun s a ↦ c s (actionProjection A hA s a) :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.feasibleCost`. -/
@[simp, grind =]
lemma feasibleCost_apply (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty) (c : S → Act → ℝ)
    (s : S) (a : Act) : feasibleCost A hA c s a = c s (actionProjection A hA s a) :=
  rfl

/-- On feasible actions `a ∈ A s`, `feasibleCost A hA c` agrees with `c`. -/
lemma feasibleCost_of_mem (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty) (c : S → Act → ℝ)
    {s : S} {a : Act} (ha : a ∈ A s) : feasibleCost A hA c s a = c s a := by
  rw [feasibleCost_apply, actionProjection_of_mem A hA ha]

/-- Extending a feasible MDP kernel via `actionProjection` yields a global
`IsMDPTransitionKernel`. -/
theorem isMDPTransitionKernel_feasibleKernel [Fintype S] {A : S → Finset Act}
    (hA : ∀ s, (A s).Nonempty) {P : S → Act → S → ℝ} (hP : IsFeasibleMDPKernel A P) :
    IsMDPTransitionKernel (feasibleKernel A hA P) := by
  rw [isMDPTransitionKernel_iff]
  intro a
  refine ⟨fun s s' ↦ hP.nonneg (actionProjection_mem A hA s a) s',
    fun s ↦ hP.sum_eq_one (actionProjection_mem A hA s a)⟩

/-- Any feasible stochastic policy induces the same transition matrix under `feasibleKernel` and
under `P`. -/
theorem mdpPolicyTransitionMatrix_feasibleKernel_eq [Fintype Act] (A : S → Finset Act)
    (hA : ∀ s, (A s).Nonempty) (P : S → Act → S → ℝ) {π : Matrix S Act ℝ}
    (hπ : IsFeasibleStochasticPolicy A π) :
    mdpPolicyTransitionMatrix (feasibleKernel A hA P) π = mdpPolicyTransitionMatrix P π := by
  ext s s'
  simp only [mdpPolicyTransitionMatrix_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ A s
  · rw [feasibleKernel_of_mem A hA P ha]
  · simp [hπ.eq_zero_of_notMem ha]

/-- Any feasible stochastic policy induces the same one-step expected cost under `feasibleCost`
and under `c`. -/
theorem mdpPolicyCost_feasibleCost_eq [Fintype Act] (A : S → Finset Act)
    (hA : ∀ s, (A s).Nonempty) (c : S → Act → ℝ) {π : Matrix S Act ℝ}
    (hπ : IsFeasibleStochasticPolicy A π) :
    mdpPolicyCost (feasibleCost A hA c) π = mdpPolicyCost c π := by
  ext s
  simp only [mdpPolicyCost_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ A s
  · rw [feasibleCost_of_mem A hA c ha]
  · simp [hπ.eq_zero_of_notMem ha]

/-- For a feasible deterministic rule `d`, `mdpPolicyTransitionMatrix` on `feasibleKernel`
agrees entrywise with `P s (d s) s'`. -/
lemma mdpPolicyTransitionMatrix_feasibleKernel_deterministic [Fintype Act] (A : S → Finset Act)
    (hA : ∀ s, (A s).Nonempty) (P : S → Act → S → ℝ) {d : S → Act} (hd : IsFeasibleRule A d) :
    mdpPolicyTransitionMatrix (feasibleKernel A hA P) (deterministicPolicyMatrix d) =
      Matrix.of fun s s' ↦ P s (d s) s' := by
  rw [mdpPolicyTransitionMatrix_feasibleKernel_eq A hA P hd.isFeasibleStochasticPolicy]
  ext s s'
  rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix, Matrix.of_apply]

/-- For a feasible deterministic rule `d`, `mdpPolicyCost` on `feasibleCost` equals `c s (d s)`. -/
lemma mdpPolicyCost_feasibleCost_deterministic [Fintype Act] (A : S → Finset Act)
    (hA : ∀ s, (A s).Nonempty) (c : S → Act → ℝ) {d : S → Act} (hd : IsFeasibleRule A d) :
    mdpPolicyCost (feasibleCost A hA c) (deterministicPolicyMatrix d) = fun s ↦ c s (d s) := by
  rw [mdpPolicyCost_feasibleCost_eq A hA c hd.isFeasibleStochasticPolicy]
  ext s
  exact mdpPolicyCost_deterministicPolicyMatrix c d s

end ActionProjection

/-! ### 3. Feasible Discounted Bellman Operator and Optimal Value -/

section FeasibleBellman

variable {S Act : Type*}

private lemma inf'_eq_univ_inf'_actionProjection [Fintype Act] [Nonempty Act]
    (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty) (s : S) (f : Act → ℝ) :
    Finset.inf' (A s) (hA s) f =
      Finset.univ.inf' Finset.univ_nonempty (fun a ↦ f (actionProjection A hA s a)) := by
  refine le_antisymm ?_ ?_
  · exact Finset.le_inf' _ _ fun a _ ↦ Finset.inf'_le f (actionProjection_mem A hA s a)
  · refine Finset.le_inf' _ _ fun a ha ↦ ?_
    simpa only [actionProjection_of_mem A hA ha] using
      Finset.inf'_le (fun b ↦ f (actionProjection A hA s b)) (Finset.mem_univ a)

/-- Cost-minimization Bellman operator restricted to state-dependent feasible actions `A s`. -/
noncomputable def feasibleBellmanOp [Fintype S] (P : S → Act → S → ℝ) (c : S → Act → ℝ)
    (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty) (α : ℝ) (V : S → ℝ) (s : S) : ℝ :=
  Finset.inf' (A s) (hA s) (fun a ↦ c s a + α * ∑ s' : S, P s a s' * V s')

/-- Definitional equality for `ProbabilityTheory.feasibleBellmanOp`. -/
lemma feasibleBellmanOp_def [Fintype S] (P : S → Act → S → ℝ) (c : S → Act → ℝ)
    (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty) (α : ℝ) (V : S → ℝ) :
    feasibleBellmanOp P c A hA α V = fun s ↦
      Finset.inf' (A s) (hA s) (fun a ↦ c s a + α * ∑ s' : S, P s a s' * V s') :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.feasibleBellmanOp`. -/
@[simp, grind =]
lemma feasibleBellmanOp_apply [Fintype S] (P : S → Act → S → ℝ) (c : S → Act → ℝ)
    (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty) (α : ℝ) (V : S → ℝ) (s : S) :
    feasibleBellmanOp P c A hA α V s =
      Finset.inf' (A s) (hA s) (fun a ↦ c s a + α * ∑ s' : S, P s a s' * V s') :=
  rfl

/-- Optimal discounted value function for a state-dependent feasible action MDP, defined via the
projected total-action MDP `(feasibleKernel A hA P, feasibleCost A hA c)`. -/
noncomputable def feasibleOptValue [Fintype S] [Fintype Act] [Nonempty Act]
    (P : S → Act → S → ℝ) (c : S → Act → ℝ) (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty)
    (α : ℝ) : S → ℝ :=
  mdpOptimalValue (feasibleKernel A hA P) (feasibleCost A hA c) α

/-- Definitional equality for `ProbabilityTheory.feasibleOptValue`. -/
lemma feasibleOptValue_def [Fintype S] [Fintype Act] [Nonempty Act]
    (P : S → Act → S → ℝ) (c : S → Act → ℝ) (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty)
    (α : ℝ) :
    feasibleOptValue P c A hA α =
      mdpOptimalValue (feasibleKernel A hA P) (feasibleCost A hA c) α :=
  rfl

/-- `feasibleBellmanOp` coincides with `mdpBellmanValueOp` on the projected kernel and cost. -/
theorem feasibleBellmanOp_eq_mdpBellmanValueOp [Fintype S] [Fintype Act] [Nonempty Act]
    (P : S → Act → S → ℝ) (c : S → Act → ℝ) (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty)
    (α : ℝ) (V : S → ℝ) :
    feasibleBellmanOp P c A hA α V =
      mdpBellmanValueOp (feasibleKernel A hA P) (feasibleCost A hA c) α V := by
  ext s
  exact inf'_eq_univ_inf'_actionProjection A hA s
    (fun a ↦ c s a + α * ∑ s' : S, P s a s' * V s')

/-- Discounted Bellman optimality equation `feasibleBellmanOp P c A hA α V* = V*` for
`0 ≤ α < 1`. -/
theorem feasibleBellmanOp_feasibleOptValue [Fintype S] [Fintype Act] [Nonempty Act]
    {P : S → Act → S → ℝ} (c : S → Act → ℝ) {A : S → Finset Act} (hA : ∀ s, (A s).Nonempty)
    (hP : IsFeasibleMDPKernel A P) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    feasibleBellmanOp P c A hA α (feasibleOptValue P c A hA α) =
      feasibleOptValue P c A hA α := by
  rw [feasibleBellmanOp_eq_mdpBellmanValueOp, feasibleOptValue_def]
  exact mdpBellmanValueOp_mdpOptimalValue (isMDPTransitionKernel_feasibleKernel hA hP)
    (feasibleCost A hA c) hα₀ hα₁

/-- Greedy feasible deterministic rule attaining `feasibleBellmanOp P c A hA α V s` at each
state `s`. -/
noncomputable def feasibleGreedyRule [Fintype S] (P : S → Act → S → ℝ) (c : S → Act → ℝ)
    (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty) (α : ℝ) (V : S → ℝ) (s : S) : Act :=
  (Finset.exists_mem_eq_inf' (hA s)
    (fun a ↦ c s a + α * ∑ s' : S, P s a s' * V s')).choose

/-- Definitional equality for `ProbabilityTheory.feasibleGreedyRule`. -/
lemma feasibleGreedyRule_def [Fintype S] (P : S → Act → S → ℝ) (c : S → Act → ℝ)
    (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty) (α : ℝ) (V : S → ℝ) :
    feasibleGreedyRule P c A hA α V = fun s ↦ (Finset.exists_mem_eq_inf' (hA s)
      (fun a ↦ c s a + α * ∑ s' : S, P s a s' * V s')).choose :=
  rfl

/-- `feasibleGreedyRule P c A hA α V` is a feasible deterministic decision rule for `A`. -/
lemma isFeasibleRule_feasibleGreedyRule [Fintype S] (P : S → Act → S → ℝ) (c : S → Act → ℝ)
    (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty) (α : ℝ) (V : S → ℝ) :
    IsFeasibleRule A (feasibleGreedyRule P c A hA α V) :=
  fun s ↦ (Finset.exists_mem_eq_inf' (hA s)
    (fun a ↦ c s a + α * ∑ s' : S, P s a s' * V s')).choose_spec.1

/-- At every state `s`, `feasibleGreedyRule P c A hA α V s` attains the feasible Bellman
infimum. -/
theorem feasibleGreedyRule_spec [Fintype S] (P : S → Act → S → ℝ) (c : S → Act → ℝ)
    (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty) (α : ℝ) (V : S → ℝ) (s : S) :
    c s (feasibleGreedyRule P c A hA α V s) +
        α * ∑ s' : S, P s (feasibleGreedyRule P c A hA α V s) s' * V s' =
      feasibleBellmanOp P c A hA α V s :=
  (Finset.exists_mem_eq_inf' (hA s)
    (fun a ↦ c s a + α * ∑ s' : S, P s a s' * V s')).choose_spec.2.symm

end FeasibleBellman

/-! ### 4. Feasible Average-Cost Optimality Equation and Unichain Theory -/

section FeasibleAverageAndUnichain

variable {S Act : Type*}

/-- State-dependent feasible Average-Cost Bellman Optimality Equation (ACOE). -/
def IsFeasibleAvgBellmanSol [Fintype S] (P : S → Act → S → ℝ) (c : S → Act → ℝ)
    (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty) (g : ℝ) (h : S → ℝ) : Prop :=
  ∀ s : S, g + h s = Finset.inf' (A s) (hA s) (fun a ↦ c s a + ∑ s' : S, P s a s' * h s')

/-- Definitional equality for `ProbabilityTheory.IsFeasibleAvgBellmanSol`. -/
lemma isFeasibleAvgBellmanSol_def [Fintype S] (P : S → Act → S → ℝ) (c : S → Act → ℝ)
    (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty) (g : ℝ) (h : S → ℝ) :
    IsFeasibleAvgBellmanSol P c A hA g h =
      (∀ s : S, g + h s =
        Finset.inf' (A s) (hA s) (fun a ↦ c s a + ∑ s' : S, P s a s' * h s')) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsFeasibleAvgBellmanSol`. -/
@[simp, grind =]
lemma isFeasibleAvgBellmanSol_iff [Fintype S] (P : S → Act → S → ℝ) (c : S → Act → ℝ)
    (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty) (g : ℝ) (h : S → ℝ) :
    IsFeasibleAvgBellmanSol P c A hA g h ↔
      ∀ s : S, g + h s =
        Finset.inf' (A s) (hA s) (fun a ↦ c s a + ∑ s' : S, P s a s' * h s') :=
  Iff.rfl

/-- Feasible actionwise inequality for `IsFeasibleAvgBellmanSol`. -/
lemma IsFeasibleAvgBellmanSol.le_action [Fintype S] {P : S → Act → S → ℝ} {c : S → Act → ℝ}
    {A : S → Finset Act} {hA : ∀ s, (A s).Nonempty} {g : ℝ} {h : S → ℝ}
    (hsol : IsFeasibleAvgBellmanSol P c A hA g h) {s : S} {a : Act} (ha : a ∈ A s) :
    g + h s ≤ c s a + ∑ s' : S, P s a s' * h s' :=
  (hsol s).symm ▸ Finset.inf'_le (fun b ↦ c s b + ∑ s' : S, P s b s' * h s') ha

/-- Equivalence between `IsFeasibleAvgBellmanSol` and `IsAvgBellmanSol` on the projected
kernel and cost. -/
theorem isFeasibleAvgBellmanSol_iff_isAvgBellmanSol [Fintype S] [Fintype Act] [Nonempty Act]
    (P : S → Act → S → ℝ) (c : S → Act → ℝ) (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty)
    (g : ℝ) (h : S → ℝ) :
    IsFeasibleAvgBellmanSol P c A hA g h ↔
      IsAvgBellmanSol (feasibleKernel A hA P) (feasibleCost A hA c) g h := by
  rw [isFeasibleAvgBellmanSol_iff, isAvgBellmanSol_iff]
  refine forall_congr' fun s ↦ ?_
  rw [inf'_eq_univ_inf'_actionProjection A hA s (fun a ↦ c s a + ∑ s' : S, P s a s' * h s')]
  rfl

/-- An MDP with state-dependent feasible action sets `A` is a **feasible unichain MDP** if `P` is a
feasible MDP kernel and every feasible deterministic rule induces a unichain Markov matrix. -/
def IsFeasibleUnichainMDP [Fintype S] [DecidableEq S] (P : S → Act → S → ℝ)
    (A : S → Finset Act) : Prop :=
  IsFeasibleMDPKernel A P ∧
    ∀ d : S → Act, IsFeasibleRule A d → (Matrix.of fun s s' ↦ P s (d s) s').IsUnichain

/-- Definitional equality for `ProbabilityTheory.IsFeasibleUnichainMDP`. -/
lemma isFeasibleUnichainMDP_def [Fintype S] [DecidableEq S] (P : S → Act → S → ℝ)
    (A : S → Finset Act) :
    IsFeasibleUnichainMDP P A = (IsFeasibleMDPKernel A P ∧
      ∀ d : S → Act, IsFeasibleRule A d → (Matrix.of fun s s' ↦ P s (d s) s').IsUnichain) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsFeasibleUnichainMDP`. -/
@[simp, grind =]
lemma isFeasibleUnichainMDP_iff [Fintype S] [DecidableEq S] (P : S → Act → S → ℝ)
    (A : S → Finset Act) :
    IsFeasibleUnichainMDP P A ↔ IsFeasibleMDPKernel A P ∧
      ∀ d : S → Act, IsFeasibleRule A d → (Matrix.of fun s s' ↦ P s (d s) s').IsUnichain :=
  Iff.rfl

/-- Equivalence between `IsFeasibleUnichainMDP P A` and `IsUnichainMDP (feasibleKernel A hA P)`. -/
theorem isFeasibleUnichainMDP_iff_isUnichainMDP [Fintype S] [DecidableEq S] [Fintype Act]
    (P : S → Act → S → ℝ) (A : S → Finset Act) (hA : ∀ s, (A s).Nonempty) :
    IsFeasibleUnichainMDP P A ↔ IsUnichainMDP (feasibleKernel A hA P) := by
  rw [isFeasibleUnichainMDP_iff, isUnichainMDP_iff]
  constructor
  · rintro ⟨hP, hUni⟩
    refine ⟨isMDPTransitionKernel_feasibleKernel hA hP, fun d ↦ ?_⟩
    have hMat : mdpPolicyTransitionMatrix (feasibleKernel A hA P) (deterministicPolicyMatrix d) =
        Matrix.of fun s s' ↦ P s (actionProjection A hA s (d s)) s' := by
      ext s s'
      rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix, feasibleKernel_apply,
        Matrix.of_apply]
    rw [hMat]
    exact hUni (fun s ↦ actionProjection A hA s (d s))
      (isFeasibleRule_actionProjection A hA d)
  · rintro ⟨hP, hUni⟩
    refine ⟨fun s a ha ↦ ?_, fun d hd ↦ ?_⟩
    · refine ⟨fun s' ↦ ?_, ?_⟩
      · simpa only [feasibleKernel_of_mem A hA P ha] using hP.nonneg s a s'
      · simpa only [feasibleKernel_of_mem A hA P ha] using hP.sum_eq_one s a
    · have hMat : (Matrix.of fun s s' ↦ P s (d s) s') =
          mdpPolicyTransitionMatrix (feasibleKernel A hA P) (deterministicPolicyMatrix d) :=
        (mdpPolicyTransitionMatrix_feasibleKernel_deterministic A hA P hd).symm
      rw [hMat]
      exact hUni d

/-- Existence of a feasible ACOE solution for any feasible unichain MDP. -/
theorem exists_isFeasibleAvgBellmanSol [Fintype S] [DecidableEq S] [Finite Act]
    {A : S → Finset Act} (hA : ∀ s, (A s).Nonempty) {P : S → Act → S → ℝ}
    (hU : IsFeasibleUnichainMDP P A) (c : S → Act → ℝ) :
    ∃ (g : ℝ) (h : S → ℝ), IsFeasibleAvgBellmanSol P c A hA g h := by
  have := Fintype.ofFinite Act
  have hU' := (isFeasibleUnichainMDP_iff_isUnichainMDP P A hA).mp hU
  have hS : Nonempty S := hU'.nonempty_state
  have : Nonempty Act := ⟨defaultFeasibleAction A hA hS.some⟩
  obtain ⟨g, h, hsol⟩ := exists_isAvgBellmanSol hU' (feasibleCost A hA c)
  exact ⟨g, h, (isFeasibleAvgBellmanSol_iff_isAvgBellmanSol P c A hA g h).mpr hsol⟩

/-- Under strictly positive feasible transitions, every feasible deterministic policy induces an
irreducible transition matrix. -/
theorem isIrreducible_feasible_deterministic_of_pos [Finite S] [Fintype Act]
    {A : S → Finset Act} (hA : ∀ s, (A s).Nonempty) {P : S → Act → S → ℝ}
    (hpos : ∀ s : S, ∀ a ∈ A s, ∀ s' : S, 0 < P s a s') {d : S → Act}
    (hd : IsFeasibleRule A d) :
    (mdpPolicyTransitionMatrix (feasibleKernel A hA P)
      (deterministicPolicyMatrix d)).IsIrreducible := by
  have := Fintype.ofFinite S
  classical
  have hnn : ∀ i j : S, 0 ≤ mdpPolicyTransitionMatrix (feasibleKernel A hA P)
      (deterministicPolicyMatrix d) i j := fun i j ↦ by
    rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix, feasibleKernel_of_mem A hA P (hd i)]
    exact (hpos i (d i) (hd i) j).le
  refine (Matrix.isIrreducible_iff_forall_hasAccess hnn).mpr fun i j ↦
    Matrix.hasAccess_of_pos ?_
  rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix, feasibleKernel_of_mem A hA P (hd i)]
  exact hpos i (d i) (hd i) j

/-- Strictly positive feasible MDP kernels are feasible unichain MDPs, with every feasible
deterministic policy inducing an irreducible transition matrix whose unique closed class is
`Set.univ`. -/
theorem isFeasibleUnichainMDP_of_pos [Fintype S] [DecidableEq S] [Fintype Act] [Nonempty S]
    {A : S → Finset Act} (hA : ∀ s, (A s).Nonempty) {P : S → Act → S → ℝ}
    (hP : IsFeasibleMDPKernel A P) (hpos : ∀ s : S, ∀ a ∈ A s, ∀ s' : S, 0 < P s a s') :
    IsFeasibleUnichainMDP P A ∧
      ∀ d : S → Act, IsFeasibleRule A d →
        (mdpPolicyTransitionMatrix (feasibleKernel A hA P)
          (deterministicPolicyMatrix d)).IsIrreducible ∧
        ∀ hUni : (mdpPolicyTransitionMatrix (feasibleKernel A hA P)
          (deterministicPolicyMatrix d)).IsUnichain, hUni.uniqueClosedClass = Set.univ := by
  refine ⟨⟨hP, fun d hd ↦ ?_⟩, fun d hd ↦ ?_⟩
  · have hIrr := isIrreducible_feasible_deterministic_of_pos hA hpos hd
    have hStoch := isStochasticMatrix_mdpPolicyTransitionMatrix
      (isMDPTransitionKernel_feasibleKernel hA hP) (isStochasticMatrix_deterministicPolicyMatrix d)
    rw [← mdpPolicyTransitionMatrix_feasibleKernel_deterministic A hA P hd]
    exact hIrr.isUnichain hStoch
  · have hIrr := isIrreducible_feasible_deterministic_of_pos hA hpos hd
    exact ⟨hIrr, fun hUni ↦ hIrr.uniqueClosedClass_eq_univ hUni⟩

private lemma gain_le_of_isFeasibleAvgBellmanSol [Fintype S] [Nonempty S]
    {A : S → Finset Act} {hA : ∀ s, (A s).Nonempty} {P : S → Act → S → ℝ}
    (hP : IsFeasibleMDPKernel A P) {c : S → Act → ℝ} {g₁ g₂ : ℝ} {h₁ h₂ : S → ℝ}
    (hsol₁ : IsFeasibleAvgBellmanSol P c A hA g₁ h₁)
    (hsol₂ : IsFeasibleAvgBellmanSol P c A hA g₂ h₂) : g₁ ≤ g₂ := by
  obtain ⟨sₘ, -, hsₘ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun s ↦ h₁ s - h₂ s)
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun s ↦ h₁ s - h₂ s)
  have hle_M : ∀ s' : S, h₁ s' - h₂ s' ≤ M :=
    fun s' ↦ Finset.le_sup' (fun s ↦ h₁ s - h₂ s) (Finset.mem_univ s')
  obtain ⟨a₂, ha₂, ha₂_eq⟩ := Finset.exists_mem_eq_inf' (hA sₘ)
    (fun a ↦ c sₘ a + ∑ s' : S, P sₘ a s' * h₂ s')
  have h1 := hsol₁.le_action ha₂
  have h2 : g₂ + h₂ sₘ = c sₘ a₂ + ∑ s' : S, P sₘ a₂ s' * h₂ s' :=
    (hsol₂ sₘ).trans ha₂_eq
  have hsum : ∑ s' : S, P sₘ a₂ s' * (h₁ s' - h₂ s') ≤ M := by
    calc ∑ s' : S, P sₘ a₂ s' * (h₁ s' - h₂ s')
        ≤ ∑ s' : S, P sₘ a₂ s' * M := Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left (hle_M s') (hP.nonneg ha₂ s')
      _ = M := by rw [← Finset.sum_mul, hP.sum_eq_one ha₂, one_mul]
  have hdiff : (g₁ - g₂) + M ≤ ∑ s' : S, P sₘ a₂ s' * (h₁ s' - h₂ s') := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    change (g₁ - g₂) + Finset.univ.sup' Finset.univ_nonempty (fun s ↦ h₁ s - h₂ s) ≤ _
    linarith [h1, h2, hsₘ]
  linarith

/-- **Maximum-principle uniqueness:** under strictly positive feasible transitions, any two
solutions `(g₁, h₁)` and `(g₂, h₂)` of `IsFeasibleAvgBellmanSol` have identical gain `g₁ = g₂`
and biases differing by a global constant. -/
theorem eq_const_add_of_isFeasibleAvgBellmanSol_of_pos [Fintype S] [Nonempty S]
    {A : S → Finset Act} (hA : ∀ s, (A s).Nonempty) {P : S → Act → S → ℝ}
    (hP : IsFeasibleMDPKernel A P) (hpos : ∀ s : S, ∀ a ∈ A s, ∀ s' : S, 0 < P s a s')
    {c : S → Act → ℝ} {g₁ g₂ : ℝ} {h₁ h₂ : S → ℝ}
    (hsol₁ : IsFeasibleAvgBellmanSol P c A hA g₁ h₁)
    (hsol₂ : IsFeasibleAvgBellmanSol P c A hA g₂ h₂) :
    g₁ = g₂ ∧ ∃ C : ℝ, ∀ s : S, h₁ s - h₂ s = C := by
  have hg : g₁ = g₂ := le_antisymm (gain_le_of_isFeasibleAvgBellmanSol hP hsol₁ hsol₂)
    (gain_le_of_isFeasibleAvgBellmanSol hP hsol₂ hsol₁)
  refine ⟨hg, ?_⟩
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun s ↦ h₁ s - h₂ s)
  obtain ⟨sₘ, -, hsₘ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun s ↦ h₁ s - h₂ s)
  have hle_M : ∀ s' : S, h₁ s' - h₂ s' ≤ M :=
    fun s' ↦ Finset.le_sup' (fun s ↦ h₁ s - h₂ s) (Finset.mem_univ s')
  obtain ⟨a₂, ha₂, ha₂_eq⟩ := Finset.exists_mem_eq_inf' (hA sₘ)
    (fun a ↦ c sₘ a + ∑ s' : S, P sₘ a s' * h₂ s')
  have h1 := hsol₁.le_action ha₂
  have h2 : g₂ + h₂ sₘ = c sₘ a₂ + ∑ s' : S, P sₘ a₂ s' * h₂ s' :=
    (hsol₂ sₘ).trans ha₂_eq
  have hsum_zero : ∑ s' : S, P sₘ a₂ s' * (M - (h₁ s' - h₂ s')) = 0 := by
    have hnn : 0 ≤ ∑ s' : S, P sₘ a₂ s' * (M - (h₁ s' - h₂ s')) :=
      Finset.sum_nonneg fun s' _ ↦
        mul_nonneg (hP.nonneg ha₂ s') (sub_nonneg.mpr (hle_M s'))
    have hle : ∑ s' : S, P sₘ a₂ s' * (M - (h₁ s' - h₂ s')) ≤ 0 := by
      have hM_eq : ∑ s' : S, P sₘ a₂ s' * M = M := by
        rw [← Finset.sum_mul, hP.sum_eq_one ha₂, one_mul]
      simp_rw [mul_sub, Finset.sum_sub_distrib, hM_eq]
      change M - ((∑ s' : S, P sₘ a₂ s' * h₁ s') - ∑ s' : S, P sₘ a₂ s' * h₂ s') ≤ 0
      linarith [h1, h2, hg, hsₘ]
    exact le_antisymm hle hnn
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦
    mul_nonneg (hP.nonneg ha₂ s') (sub_nonneg.mpr (hle_M s'))).mp hsum_zero
  refine ⟨M, fun s ↦ ?_⟩
  have hmul0 := hterm_zero s (Finset.mem_univ s)
  have hdiff0 : M - (h₁ s - h₂ s) = 0 :=
    (mul_eq_zero.mp hmul0).resolve_left (hpos sₘ a₂ ha₂ s).ne'
  linarith

/-- Under strictly positive feasible transitions and an `IsFeasibleAvgBellmanSol` `(g, h)`,
a feasible deterministic policy achieves `policyAverageCost = g` if and only if it attains the
feasible ACOE at every state `s : S`. -/
theorem policyAverageCost_feasible_eq_optimal_iff_of_pos [Fintype S] [DecidableEq S] [Fintype Act]
    {A : S → Finset Act} (hA : ∀ s, (A s).Nonempty) {P : S → Act → S → ℝ} {c : S → Act → ℝ}
    {g : ℝ} {h : S → ℝ} (hpos : ∀ s : S, ∀ a ∈ A s, ∀ s' : S, 0 < P s a s')
    (hsol : IsFeasibleAvgBellmanSol P c A hA g h) {d : S → Act} (hd : IsFeasibleRule A d)
    (hPd : (mdpPolicyTransitionMatrix (feasibleKernel A hA P)
      (deterministicPolicyMatrix d)).IsUnichain) :
    policyAverageCost (feasibleCost A hA c) hPd = g ↔
      ∀ s : S, g + h s = c s (d s) + ∑ s' : S, P s (d s) s' * h s' := by
  have : Nonempty S := hPd.nonempty
  have hIrr := isIrreducible_feasible_deterministic_of_pos hA hpos hd
  have hUniv : hPd.uniqueClosedClass = Set.univ := hIrr.uniqueClosedClass_eq_univ hPd
  let Δ : S → ℝ := fun s ↦ c s (d s) + ∑ s' : S, P s (d s) s' * h s' - (g + h s)
  have hΔ_nn : ∀ s : S, 0 ≤ Δ s := fun s ↦ sub_nonneg.mpr (hsol.le_action (hd s))
  have hsub : policyAverageCost (feasibleCost A hA c) hPd - g =
      ∑ s : S, policyStationary hPd s * Δ s := by
    rw [policyAverageCost_sub_eq_stationary_dotProduct (feasibleCost A hA c) hPd g h, dotProduct]
    refine Finset.sum_congr rfl fun s _ ↦ congrArg (policyStationary hPd s * ·) ?_
    have hcost : mdpPolicyCost (feasibleCost A hA c) (deterministicPolicyMatrix d) s = c s (d s) :=
      congrFun (mdpPolicyCost_feasibleCost_deterministic A hA c hd) s
    have htrans : (mdpPolicyTransitionMatrix (feasibleKernel A hA P)
        (deterministicPolicyMatrix d) *ᵥ h) s = ∑ s' : S, P s (d s) s' * h s' := by
      simp only [Matrix.mulVec, dotProduct, mdpPolicyTransitionMatrix_deterministicPolicyMatrix,
        feasibleKernel_of_mem A hA P (hd s)]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      hcost, htrans, Δ]
  have hterm_nn : ∀ s ∈ (Finset.univ : Finset S), 0 ≤ policyStationary hPd s * Δ s :=
    fun s _ ↦ mul_nonneg ((isProbDist_policyStationary hPd).nonneg s) (hΔ_nn s)
  rw [← sub_eq_zero, hsub, Finset.sum_eq_zero_iff_of_nonneg hterm_nn]
  refine ⟨fun hAll s ↦ ?_, fun hEq s _ ↦ by simp [Δ, (hEq s).symm]⟩
  have hpos_s : 0 < policyStationary hPd s :=
    (policyStationary_pos_iff_mem_uniqueClosedClass hPd s).mpr (by rw [hUniv]; trivial)
  have hΔ0 := (mul_eq_zero.mp (hAll s (Finset.mem_univ s))).resolve_left hpos_s.ne'
  linarith [show Δ s = 0 from hΔ0]

end FeasibleAverageAndUnichain

/-! ### 5. Concrete `Fin 2` Benchmark Witnesses -/

section FeasibleWitnesses

private def twoStateActionSets : Fin 2 → Finset (Fin 2)
  | 0 => Finset.univ
  | 1 => {0}

private lemma twoStateActionSets_nonempty (s : Fin 2) : (twoStateActionSets s).Nonempty := by
  fin_cases s <;> simp [twoStateActionSets]

private noncomputable def twoStateFeasibleKernel : Fin 2 → Fin 2 → Fin 2 → ℝ
  | 0, 0, _ => 1 / 2
  | 0, 1, s' => if s' = 0 then 1 / 4 else 3 / 4
  | 1, 0, _ => 1 / 2
  | 1, 1, _ => 0

private noncomputable def twoStateFeasibleCost : Fin 2 → Fin 2 → ℝ
  | 0, 0 => 5
  | 0, 1 => 1 / 2
  | 1, 0 => 3
  | 1, 1 => -100

/-- Positive `[Nontrivial]` `Fin 2` witness: a genuinely state-dependent feasible unichain MDP
whose transition family is not a global `IsMDPTransitionKernel` on infeasible `(1, 1)`. -/
theorem exists_nontrivial_isFeasibleUnichainMDP :
    ∃ (A : Fin 2 → Finset (Fin 2)) (P : Fin 2 → Fin 2 → Fin 2 → ℝ),
      (∀ s, (A s).Nonempty) ∧ A 0 ≠ A 1 ∧ IsFeasibleUnichainMDP P A ∧
        ¬ IsMDPTransitionKernel P := by
  refine ⟨twoStateActionSets, twoStateFeasibleKernel, twoStateActionSets_nonempty, ?_, ?_, ?_⟩
  · intro hEq
    have h1 : (1 : Fin 2) ∈ twoStateActionSets 1 := by
      rw [← hEq]; simp [twoStateActionSets]
    simp [twoStateActionSets] at h1
  · have hP : IsFeasibleMDPKernel twoStateActionSets twoStateFeasibleKernel := by
      intro s a ha
      fin_cases s <;> fin_cases a
      · exact ⟨fun _ ↦ by norm_num [twoStateFeasibleKernel],
          by norm_num [Fin.sum_univ_two, twoStateFeasibleKernel]⟩
      · exact ⟨fun s' ↦ by fin_cases s' <;> norm_num [twoStateFeasibleKernel],
          by norm_num [Fin.sum_univ_two, twoStateFeasibleKernel]⟩
      · exact ⟨fun _ ↦ by norm_num [twoStateFeasibleKernel],
          by norm_num [Fin.sum_univ_two, twoStateFeasibleKernel]⟩
      · simp [twoStateActionSets] at ha
    have hpos : ∀ s : Fin 2, ∀ a ∈ twoStateActionSets s, ∀ s' : Fin 2,
        0 < twoStateFeasibleKernel s a s' := by
      intro s a ha s'
      fin_cases s <;> fin_cases a <;> fin_cases s' <;>
        simp_all [twoStateActionSets, twoStateFeasibleKernel]
    exact (isFeasibleUnichainMDP_of_pos twoStateActionSets_nonempty hP hpos).1
  · intro hMDP
    have hsum := hMDP.sum_eq_one 1 1
    norm_num [Fin.sum_univ_two, twoStateFeasibleKernel] at hsum

/-- Negative `[Nontrivial]` `Fin 2` witness: `twoClassMDP` is not a feasible unichain MDP under
unconstrained action sets `Finset.univ`. -/
theorem exists_not_isFeasibleUnichainMDP :
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
      ¬ IsFeasibleUnichainMDP twoClassMDP (fun _ : Fin 2 ↦ Finset.univ) := by
  refine ⟨inferInstance, inferInstance, fun hU ↦ ?_⟩
  have hU' := (isFeasibleUnichainMDP_iff_isUnichainMDP twoClassMDP
    (fun _ : Fin 2 ↦ Finset.univ) (fun _ ↦ Finset.univ_nonempty)).mp hU
  have hKernel : feasibleKernel (fun _ : Fin 2 ↦ Finset.univ) (fun _ ↦ Finset.univ_nonempty)
      twoClassMDP = twoClassMDP := by
    ext s a s'; simp
  rw [hKernel] at hU'
  exact not_isUnichainMDP_twoClassMDP.2.2 hU'

/-- Positive `[Nontrivial]` `Fin 2` witness for `IsFeasibleAvgBellmanSol`: `(g = 2, h = (0, 2))`
solves the state-dependent ACOE despite the infeasible lure `c(1, 1) = -100`. -/
theorem exists_nontrivial_isFeasibleAvgBellmanSol :
    ∃ (A : Fin 2 → Finset (Fin 2)) (hA : ∀ s, (A s).Nonempty)
      (P : Fin 2 → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → Fin 2 → ℝ) (g : ℝ) (h : Fin 2 → ℝ),
      IsFeasibleMDPKernel A P ∧ IsFeasibleAvgBellmanSol P c A hA g h ∧ h 0 ≠ h 1 := by
  let h : Fin 2 → ℝ := fun s ↦ if s = 0 then 0 else 2
  refine ⟨twoStateActionSets, twoStateActionSets_nonempty, twoStateFeasibleKernel,
    twoStateFeasibleCost, 2, h, ?_, ?_, by norm_num [h]⟩
  · intro s a ha
    fin_cases s <;> fin_cases a
    · exact ⟨fun _ ↦ by norm_num [twoStateFeasibleKernel],
        by norm_num [Fin.sum_univ_two, twoStateFeasibleKernel]⟩
    · exact ⟨fun s' ↦ by fin_cases s' <;> norm_num [twoStateFeasibleKernel],
        by norm_num [Fin.sum_univ_two, twoStateFeasibleKernel]⟩
    · exact ⟨fun _ ↦ by norm_num [twoStateFeasibleKernel],
        by norm_num [Fin.sum_univ_two, twoStateFeasibleKernel]⟩
    · simp [twoStateActionSets] at ha
  · intro s
    fin_cases s
    · refine le_antisymm (Finset.le_inf' _ _ fun a _ ↦ ?_) ?_
      · fin_cases a <;>
          norm_num [Fin.sum_univ_two, twoStateFeasibleKernel, twoStateFeasibleCost, h]
      · exact (Finset.inf'_le (fun a ↦ twoStateFeasibleCost 0 a +
            ∑ s' : Fin 2, twoStateFeasibleKernel 0 a s' * h s')
          (by simp [twoStateActionSets] : (1 : Fin 2) ∈ twoStateActionSets 0)).trans_eq
          (by norm_num [Fin.sum_univ_two, twoStateFeasibleKernel, twoStateFeasibleCost, h])
    · refine le_antisymm (Finset.le_inf' _ _ fun a ha ↦ ?_) ?_
      · fin_cases a
        · norm_num [Fin.sum_univ_two, twoStateFeasibleKernel, twoStateFeasibleCost, h]
        · simp [twoStateActionSets] at ha
      · exact (Finset.inf'_le (fun a ↦ twoStateFeasibleCost 1 a +
            ∑ s' : Fin 2, twoStateFeasibleKernel 1 a s' * h s')
          (by simp [twoStateActionSets] : (0 : Fin 2) ∈ twoStateActionSets 1)).trans_eq
          (by norm_num [Fin.sum_univ_two, twoStateFeasibleKernel, twoStateFeasibleCost, h])

/-- Negative `[Nontrivial]` `Fin 2` witness: `(1, 0)` fails `IsFeasibleAvgBellmanSol` on
`twoClassMDP` with zero cost. -/
theorem exists_not_isFeasibleAvgBellmanSol :
    ¬ IsFeasibleAvgBellmanSol twoClassMDP (fun _ _ ↦ 0) (fun _ : Fin 2 ↦ Finset.univ)
      (fun _ ↦ Finset.univ_nonempty) 1 0 := by
  intro h
  have h0 := h 0
  simp [Finset.inf'_const] at h0

end FeasibleWitnesses

end ProbabilityTheory
