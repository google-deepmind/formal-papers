module

public import PaperLib.Probability.Control.NondeterministicMDP.Basic

import Mathlib.Algebra.Order.Group.Finset
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Discounted Nondeterministic MDPs: Optimal Bellman Operators and Greedy Policies

Optimal Bellman dynamic programming for infinite-horizon discounted nondeterministic Markov
decision processes (MDPs) on finite state spaces with transition correspondence
$\Delta : S \to A \to \mathcal{P}_{\mathrm{fin}}(S)$ and nonempty enabled-action sets
$E : S \to \mathcal{P}_{\mathrm{fin}}(A)$:

- Maximal (optimistic) and minimal (pessimistic/worst-case) optimal state Bellman operators
  (`ndMaxOptBellmanOp`, `ndMinOptBellmanOp`) on $S \to \mathbb{R}$ and optimal $Q$-Bellman
  operators (`ndMaxOptQBellmanOp`, `ndMinOptQBellmanOp`) on
  $(\Sigma s : S, \{a : A // a \in E(s)\}) \to \mathbb{R}$.
- Supremum-norm $\gamma$-contractions (`ContractingWith`) for $0 \le \gamma < 1$, unique Banach
  fixed-point value functions (`ndMaxOptValue`, `ndMinOptValue`) and $Q$-value functions
  (`ndMaxOptQValue`, `ndMinOptQValue`), Bellman optimality equations, uniqueness, geometric
  value-iteration error bounds, superharmonic/subharmonic verification principles, and exact
  state-action cross-equations.
- Deterministic greedy policies (`ndMaxGreedyPolicy`, `ndMinGreedyPolicy`), greediness predicates
  (`IsNdMaxGreedyPolicy`, `IsNdMinGreedyPolicy`), attainment of optimal values, policy dominance
  across all stationary deterministic policies, reward-interval order comparisons, trajectory
  optimality, and nontrivial witnesses on `Fin 2`.

## Main declarations

- `PaperLib.ProbabilityTheory.ndMaxOptBellmanOp`, `PaperLib.ProbabilityTheory.ndMinOptBellmanOp`,
  `PaperLib.ProbabilityTheory.ndMaxOptQBellmanOp`,
  `PaperLib.ProbabilityTheory.ndMinOptQBellmanOp`: maximal and minimal optimal state and
  $Q$-Bellman operators.
- `PaperLib.ProbabilityTheory.contractingWith_ndMaxOptBellmanOp`,
  `PaperLib.ProbabilityTheory.contractingWith_ndMinOptBellmanOp`,
  `PaperLib.ProbabilityTheory.contractingWith_ndMaxOptQBellmanOp`,
  `PaperLib.ProbabilityTheory.contractingWith_ndMinOptQBellmanOp`,
  `PaperLib.ProbabilityTheory.ndMaxOptValue`, `PaperLib.ProbabilityTheory.ndMinOptValue`,
  `PaperLib.ProbabilityTheory.ndMaxOptQValue`,
  `PaperLib.ProbabilityTheory.ndMinOptQValue`: Banach contractions, unique optimal value/$Q$-value
  functions, and geometric value-iteration convergence.
- `PaperLib.ProbabilityTheory.ndMaxOptValue_eq_sup'_ndMaxOptQValue`,
  `PaperLib.ProbabilityTheory.ndMaxOptQValue_apply_eq`,
  `PaperLib.ProbabilityTheory.ndMinOptValue_eq_sup'_ndMinOptQValue`,
  `PaperLib.ProbabilityTheory.ndMinOptQValue_apply_eq`: state-action Bellman optimality
  cross-equations.
- `PaperLib.ProbabilityTheory.IsNdMaxGreedyPolicy`,
  `PaperLib.ProbabilityTheory.IsNdMinGreedyPolicy`,
  `PaperLib.ProbabilityTheory.ndMaxGreedyPolicy`, `PaperLib.ProbabilityTheory.ndMinGreedyPolicy`,
  `PaperLib.ProbabilityTheory.ndMaxPolicyValue_ndMaxGreedyPolicy`,
  `PaperLib.ProbabilityTheory.ndMinPolicyValue_ndMinGreedyPolicy`,
  `PaperLib.ProbabilityTheory.ndMaxPolicyValue_le_ndMaxOptValue`,
  `PaperLib.ProbabilityTheory.ndMinPolicyValue_le_ndMinOptValue`,
  `PaperLib.ProbabilityTheory.ndMinOptValue_le_ndMaxOptValue`,
  `PaperLib.ProbabilityTheory.ndMinOptQValue_le_ndMaxOptQValue`: greedy optimal policies,
  attainment, policy dominance, and order comparisons.

## References

* Sadek Belamfedel Alaoui, Adnane Saoud, *How to discretize continuous state-action spaces in
  Q-learning: A symbolic control approach*, arXiv:2406.01548 (2024) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section
open scoped BigOperators NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Optimal State and Q Bellman Operators -/

section OptBellmanDefs
variable {S A : Type*} (E : S → Finset A) (hE : ∀ s, (E s).Nonempty)
  (Δ : S → A → Finset S) (hΔ : ∀ s, ∀ a ∈ E s, (Δ s a).Nonempty) (r : S → A → ℝ)

/-- Maximal optimal state Bellman operator
$(\overline{T}^* v)(s) = \max_{a \in E(s)} (r(s, a) + \gamma \max_{s' \in \Delta(s, a)} v(s'))$. -/
def ndMaxOptBellmanOp (γ : ℝ) (v : S → ℝ) : S → ℝ :=
  fun s ↦ (E s).attach.sup' (hE s).attach (fun a ↦ ndMaxActionVal E Δ hΔ r γ v s a)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.ndMaxOptBellmanOp`. -/
lemma ndMaxOptBellmanOp_def (γ : ℝ) (v : S → ℝ) :
    ndMaxOptBellmanOp E hE Δ hΔ r γ v =
      fun s ↦ (E s).attach.sup' (hE s).attach
        (fun a ↦ ndMaxActionVal E Δ hΔ r γ v s a) := (rfl)

/-- Evaluation formula for `PaperLib.ProbabilityTheory.ndMaxOptBellmanOp` at a state `s`. -/
@[simp, grind =]
lemma ndMaxOptBellmanOp_apply (γ : ℝ) (v : S → ℝ) (s : S) :
    ndMaxOptBellmanOp E hE Δ hΔ r γ v s =
      (E s).attach.sup' (hE s).attach
        (fun a ↦ r s a.val + γ * (Δ s a.val).sup' (hΔ s a.val a.property) v) := by
  simp only [ndMaxOptBellmanOp, ndMaxActionVal_def]

/-- Every enabled action's maximal Bellman value is bounded above by `ndMaxOptBellmanOp`. -/
lemma ndMaxActionVal_le_ndMaxOptBellmanOp (γ : ℝ) (v : S → ℝ) (s : S) (a : {a : A // a ∈ E s}) :
    ndMaxActionVal E Δ hΔ r γ v s a ≤ ndMaxOptBellmanOp E hE Δ hΔ r γ v s :=
  Finset.le_sup' (fun b ↦ ndMaxActionVal E Δ hΔ r γ v s b) ((E s).mem_attach a)

/-- Pointwise upper-bound characterization of `ndMaxOptBellmanOp`. -/
lemma ndMaxOptBellmanOp_le_iff (γ : ℝ) (v w : S → ℝ) :
    ndMaxOptBellmanOp E hE Δ hΔ r γ v ≤ w ↔
      ∀ s (a : {a : A // a ∈ E s}), ndMaxActionVal E Δ hΔ r γ v s a ≤ w s :=
  ⟨fun h s a ↦ (ndMaxActionVal_le_ndMaxOptBellmanOp E hE Δ hΔ r γ v s a).trans (h s),
    fun h s ↦ Finset.sup'_le (hE s).attach _ fun a _ ↦ h s a⟩

/-- Every deterministic policy's maximal Bellman operator is bounded above by
`ndMaxOptBellmanOp`. -/
lemma ndMaxPolicyBellmanOp_le_ndMaxOptBellmanOp (γ : ℝ) (π : ∀ s : S, {a : A // a ∈ E s})
    (v : S → ℝ) :
    ndMaxPolicyBellmanOp E Δ hΔ r γ π v ≤ ndMaxOptBellmanOp E hE Δ hΔ r γ v := fun s ↦ by
  rw [ndMaxPolicyBellmanOp_def]
  exact ndMaxActionVal_le_ndMaxOptBellmanOp E hE Δ hΔ r γ v s (π s)

/-- For $\gamma \ge 0$, `ndMaxOptBellmanOp` is monotone on $S \to \mathbb{R}$. -/
theorem ndMaxOptBellmanOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) :
    Monotone (ndMaxOptBellmanOp E hE Δ hΔ r γ) :=
  fun _ _ hvw s ↦ Finset.sup'_le (hE s).attach _ fun a _ ↦
    (ndMaxActionVal_mono E Δ hΔ r hγ₀ hvw s a).trans
      (ndMaxActionVal_le_ndMaxOptBellmanOp E hE Δ hΔ r γ _ s a)

/-- Constant-shift equivariance for `ndMaxOptBellmanOp`. -/
theorem ndMaxOptBellmanOp_add_const (γ : ℝ) (v : S → ℝ) (c : ℝ) :
    ndMaxOptBellmanOp E hE Δ hΔ r γ (v + Function.const S c) =
      ndMaxOptBellmanOp E hE Δ hΔ r γ v + Function.const S (γ * c) := by
  ext s
  rw [ndMaxOptBellmanOp_def, Pi.add_apply, Function.const_apply]
  dsimp only
  have hfun : (fun a : {a : A // a ∈ E s} ↦
      ndMaxActionVal E Δ hΔ r γ (v + Function.const S c) s a) =
      fun a : {a : A // a ∈ E s} ↦ ndMaxActionVal E Δ hΔ r γ v s a + γ * c :=
    funext fun a ↦ ndMaxActionVal_add_const E Δ hΔ r γ v c s a
  rw [hfun, ← Finset.sup'_add (E s).attach
    (fun a ↦ ndMaxActionVal E Δ hΔ r γ v s a) (γ * c) (hE s).attach]
  rfl

/-- Minimal (worst-case) optimal state Bellman operator
$(\underline{T}^* v)(s) = \max_{a \in E(s)} (r(s, a) + \gamma \min_{s' \in \Delta(s, a)} v(s'))$. -/
def ndMinOptBellmanOp (γ : ℝ) (v : S → ℝ) : S → ℝ :=
  fun s ↦ (E s).attach.sup' (hE s).attach (fun a ↦ ndMinActionVal E Δ hΔ r γ v s a)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.ndMinOptBellmanOp`. -/
lemma ndMinOptBellmanOp_def (γ : ℝ) (v : S → ℝ) :
    ndMinOptBellmanOp E hE Δ hΔ r γ v =
      fun s ↦ (E s).attach.sup' (hE s).attach
        (fun a ↦ ndMinActionVal E Δ hΔ r γ v s a) := (rfl)

/-- Evaluation formula for `PaperLib.ProbabilityTheory.ndMinOptBellmanOp` at a state `s`. -/
@[simp, grind =]
lemma ndMinOptBellmanOp_apply (γ : ℝ) (v : S → ℝ) (s : S) :
    ndMinOptBellmanOp E hE Δ hΔ r γ v s =
      (E s).attach.sup' (hE s).attach
        (fun a ↦ r s a.val + γ * (Δ s a.val).inf' (hΔ s a.val a.property) v) := by
  simp only [ndMinOptBellmanOp, ndMinActionVal_def]

/-- Every enabled action's minimal Bellman value is bounded above by `ndMinOptBellmanOp`. -/
lemma ndMinActionVal_le_ndMinOptBellmanOp (γ : ℝ) (v : S → ℝ) (s : S) (a : {a : A // a ∈ E s}) :
    ndMinActionVal E Δ hΔ r γ v s a ≤ ndMinOptBellmanOp E hE Δ hΔ r γ v s :=
  Finset.le_sup' (fun b ↦ ndMinActionVal E Δ hΔ r γ v s b) ((E s).mem_attach a)

/-- Pointwise upper-bound characterization of `ndMinOptBellmanOp`. -/
lemma ndMinOptBellmanOp_le_iff (γ : ℝ) (v w : S → ℝ) :
    ndMinOptBellmanOp E hE Δ hΔ r γ v ≤ w ↔
      ∀ s (a : {a : A // a ∈ E s}), ndMinActionVal E Δ hΔ r γ v s a ≤ w s :=
  ⟨fun h s a ↦ (ndMinActionVal_le_ndMinOptBellmanOp E hE Δ hΔ r γ v s a).trans (h s),
    fun h s ↦ Finset.sup'_le (hE s).attach _ fun a _ ↦ h s a⟩

/-- Every deterministic policy's minimal Bellman operator is bounded above by
`ndMinOptBellmanOp`. -/
lemma ndMinPolicyBellmanOp_le_ndMinOptBellmanOp (γ : ℝ) (π : ∀ s : S, {a : A // a ∈ E s})
    (v : S → ℝ) :
    ndMinPolicyBellmanOp E Δ hΔ r γ π v ≤ ndMinOptBellmanOp E hE Δ hΔ r γ v := fun s ↦ by
  rw [ndMinPolicyBellmanOp_def]
  exact ndMinActionVal_le_ndMinOptBellmanOp E hE Δ hΔ r γ v s (π s)

/-- For $\gamma \ge 0$, `ndMinOptBellmanOp` is monotone on $S \to \mathbb{R}$. -/
theorem ndMinOptBellmanOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) :
    Monotone (ndMinOptBellmanOp E hE Δ hΔ r γ) :=
  fun _ _ hvw s ↦ Finset.sup'_le (hE s).attach _ fun a _ ↦
    (ndMinActionVal_mono E Δ hΔ r hγ₀ hvw s a).trans
      (ndMinActionVal_le_ndMinOptBellmanOp E hE Δ hΔ r γ _ s a)

/-- Constant-shift equivariance for `ndMinOptBellmanOp`. -/
theorem ndMinOptBellmanOp_add_const (γ : ℝ) (v : S → ℝ) (c : ℝ) :
    ndMinOptBellmanOp E hE Δ hΔ r γ (v + Function.const S c) =
      ndMinOptBellmanOp E hE Δ hΔ r γ v + Function.const S (γ * c) := by
  ext s
  rw [ndMinOptBellmanOp_def, Pi.add_apply, Function.const_apply]
  dsimp only
  have hfun : (fun a : {a : A // a ∈ E s} ↦
      ndMinActionVal E Δ hΔ r γ (v + Function.const S c) s a) =
      fun a : {a : A // a ∈ E s} ↦ ndMinActionVal E Δ hΔ r γ v s a + γ * c :=
    funext fun a ↦ ndMinActionVal_add_const E Δ hΔ r γ v c s a
  rw [hfun, ← Finset.sup'_add (E s).attach
    (fun a ↦ ndMinActionVal E Δ hΔ r γ v s a) (γ * c) (hE s).attach]
  rfl

/-- Maximal optimal $Q$-Bellman operator on
$(\Sigma s : S, \{a : A // a \in E(s)\}) \to \mathbb{R}$. -/
def ndMaxOptQBellmanOp (γ : ℝ) (q : (Σ s : S, {a : A // a ∈ E s}) → ℝ) :
    (Σ s : S, {a : A // a ∈ E s}) → ℝ :=
  fun sa ↦ ndMaxActionVal E Δ hΔ r γ
    (fun s' ↦ (E s').attach.sup' (hE s').attach (fun b ↦ q ⟨s', b⟩)) sa.1 sa.2

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.ndMaxOptQBellmanOp`. -/
lemma ndMaxOptQBellmanOp_def (γ : ℝ) (q : (Σ s : S, {a : A // a ∈ E s}) → ℝ) :
    ndMaxOptQBellmanOp E hE Δ hΔ r γ q =
      fun sa ↦ ndMaxActionVal E Δ hΔ r γ
        (fun s' ↦ (E s').attach.sup' (hE s').attach (fun b ↦ q ⟨s', b⟩)) sa.1 sa.2 := (rfl)

/-- Evaluation formula for `PaperLib.ProbabilityTheory.ndMaxOptQBellmanOp` at a state-action
pair. -/
@[simp, grind =]
lemma ndMaxOptQBellmanOp_apply (γ : ℝ) (q : (Σ s : S, {a : A // a ∈ E s}) → ℝ)
    (sa : Σ s : S, {a : A // a ∈ E s}) :
    ndMaxOptQBellmanOp E hE Δ hΔ r γ q sa =
      r sa.1 sa.2.val + γ * (Δ sa.1 sa.2.val).sup' (hΔ sa.1 sa.2.val sa.2.property)
        (fun s' ↦ (E s').attach.sup' (hE s').attach (fun b ↦ q ⟨s', b⟩)) := by
  simp only [ndMaxOptQBellmanOp, ndMaxActionVal_def]

/-- Every deterministic policy's maximal $Q$-Bellman operator is bounded above by
`ndMaxOptQBellmanOp`. -/
lemma ndMaxPolicyQBellmanOp_le_ndMaxOptQBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (π : ∀ s : S, {a : A // a ∈ E s}) (q : (Σ s : S, {a : A // a ∈ E s}) → ℝ) :
    ndMaxPolicyQBellmanOp E Δ hΔ r γ π q ≤ ndMaxOptQBellmanOp E hE Δ hΔ r γ q := by
  intro sa
  rw [ndMaxPolicyQBellmanOp_def, ndMaxOptQBellmanOp_def]
  refine ndMaxActionVal_mono E Δ hΔ r hγ₀ (fun s' ↦ ?_) sa.1 sa.2
  exact Finset.le_sup' (fun b ↦ q ⟨s', b⟩) ((E s').mem_attach (π s'))

/-- For $\gamma \ge 0$, `ndMaxOptQBellmanOp` is monotone. -/
theorem ndMaxOptQBellmanOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) :
    Monotone (ndMaxOptQBellmanOp E hE Δ hΔ r γ) := by
  intro q₁ q₂ hq sa
  refine ndMaxActionVal_mono E Δ hΔ r hγ₀ (fun s' ↦ ?_) sa.1 sa.2
  exact Finset.sup'_mono_fun fun b _ ↦ hq ⟨s', b⟩

/-- Constant-shift equivariance for `ndMaxOptQBellmanOp`. -/
theorem ndMaxOptQBellmanOp_add_const (γ : ℝ) (q : (Σ s : S, {a : A // a ∈ E s}) → ℝ) (c : ℝ) :
    ndMaxOptQBellmanOp E hE Δ hΔ r γ (q + Function.const _ c) =
      ndMaxOptQBellmanOp E hE Δ hΔ r γ q + Function.const _ (γ * c) := by
  ext sa
  have hinner : (fun s' ↦ (E s').attach.sup' (hE s').attach
      (fun b ↦ (q + Function.const (Σ s : S, {a : A // a ∈ E s}) c) ⟨s', b⟩)) =
      (fun s' ↦ (E s').attach.sup' (hE s').attach (fun b ↦ q ⟨s', b⟩)) +
        Function.const S c := by
    ext s'
    simp only [Pi.add_apply, Function.const_apply]
    exact (Finset.sup'_add (E s').attach (fun b ↦ q ⟨s', b⟩) c (hE s').attach).symm
  rw [ndMaxOptQBellmanOp_def, hinner]
  exact ndMaxActionVal_add_const E Δ hΔ r γ
    (fun s' ↦ (E s').attach.sup' (hE s').attach (fun b ↦ q ⟨s', b⟩)) c sa.1 sa.2

/-- Minimal (worst-case) optimal $Q$-Bellman operator on
$(\Sigma s : S, \{a : A // a \in E(s)\}) \to \mathbb{R}$. -/
def ndMinOptQBellmanOp (γ : ℝ) (q : (Σ s : S, {a : A // a ∈ E s}) → ℝ) :
    (Σ s : S, {a : A // a ∈ E s}) → ℝ :=
  fun sa ↦ ndMinActionVal E Δ hΔ r γ
    (fun s' ↦ (E s').attach.sup' (hE s').attach (fun b ↦ q ⟨s', b⟩)) sa.1 sa.2

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.ndMinOptQBellmanOp`. -/
lemma ndMinOptQBellmanOp_def (γ : ℝ) (q : (Σ s : S, {a : A // a ∈ E s}) → ℝ) :
    ndMinOptQBellmanOp E hE Δ hΔ r γ q =
      fun sa ↦ ndMinActionVal E Δ hΔ r γ
        (fun s' ↦ (E s').attach.sup' (hE s').attach (fun b ↦ q ⟨s', b⟩)) sa.1 sa.2 := (rfl)

/-- Evaluation formula for `PaperLib.ProbabilityTheory.ndMinOptQBellmanOp` at a state-action
pair. -/
@[simp, grind =]
lemma ndMinOptQBellmanOp_apply (γ : ℝ) (q : (Σ s : S, {a : A // a ∈ E s}) → ℝ)
    (sa : Σ s : S, {a : A // a ∈ E s}) :
    ndMinOptQBellmanOp E hE Δ hΔ r γ q sa =
      r sa.1 sa.2.val + γ * (Δ sa.1 sa.2.val).inf' (hΔ sa.1 sa.2.val sa.2.property)
        (fun s' ↦ (E s').attach.sup' (hE s').attach (fun b ↦ q ⟨s', b⟩)) := by
  simp only [ndMinOptQBellmanOp, ndMinActionVal_def]

/-- Every deterministic policy's minimal $Q$-Bellman operator is bounded above by
`ndMinOptQBellmanOp`. -/
lemma ndMinPolicyQBellmanOp_le_ndMinOptQBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (π : ∀ s : S, {a : A // a ∈ E s}) (q : (Σ s : S, {a : A // a ∈ E s}) → ℝ) :
    ndMinPolicyQBellmanOp E Δ hΔ r γ π q ≤ ndMinOptQBellmanOp E hE Δ hΔ r γ q := by
  intro sa
  rw [ndMinPolicyQBellmanOp_def, ndMinOptQBellmanOp_def]
  refine ndMinActionVal_mono E Δ hΔ r hγ₀ (fun s' ↦ ?_) sa.1 sa.2
  exact Finset.le_sup' (fun b ↦ q ⟨s', b⟩) ((E s').mem_attach (π s'))

/-- For $\gamma \ge 0$, `ndMinOptQBellmanOp` is monotone. -/
theorem ndMinOptQBellmanOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) :
    Monotone (ndMinOptQBellmanOp E hE Δ hΔ r γ) := by
  intro q₁ q₂ hq sa
  refine ndMinActionVal_mono E Δ hΔ r hγ₀ (fun s' ↦ ?_) sa.1 sa.2
  exact Finset.sup'_mono_fun fun b _ ↦ hq ⟨s', b⟩

/-- Constant-shift equivariance for `ndMinOptQBellmanOp`. -/
theorem ndMinOptQBellmanOp_add_const (γ : ℝ) (q : (Σ s : S, {a : A // a ∈ E s}) → ℝ) (c : ℝ) :
    ndMinOptQBellmanOp E hE Δ hΔ r γ (q + Function.const _ c) =
      ndMinOptQBellmanOp E hE Δ hΔ r γ q + Function.const _ (γ * c) := by
  ext sa
  have hinner : (fun s' ↦ (E s').attach.sup' (hE s').attach
      (fun b ↦ (q + Function.const (Σ s : S, {a : A // a ∈ E s}) c) ⟨s', b⟩)) =
      (fun s' ↦ (E s').attach.sup' (hE s').attach (fun b ↦ q ⟨s', b⟩)) +
        Function.const S c := by
    ext s'
    simp only [Pi.add_apply, Function.const_apply]
    exact (Finset.sup'_add (E s').attach (fun b ↦ q ⟨s', b⟩) c (hE s').attach).symm
  rw [ndMinOptQBellmanOp_def, hinner]
  exact ndMinActionVal_add_const E Δ hΔ r γ
    (fun s' ↦ (E s').attach.sup' (hE s').attach (fun b ↦ q ⟨s', b⟩)) c sa.1 sa.2
end OptBellmanDefs

/-! ### Optimal Bellman Contractions, Value Iteration, and Cross-Equations -/

section OptContractionHelpers
variable {ι : Type*} [Fintype ι]

private lemma opt_norm_op_sub_le_of_mono_add_const {T : (ι → ℝ) → (ι → ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hmono : Monotone T)
    (hshift : ∀ (v : ι → ℝ) (c : ℝ), T (v + Function.const ι c) = T v + Function.const ι (γ * c))
    (v w : ι → ℝ) : ‖T v - T w‖ ≤ γ * ‖v - w‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (v - w)))).mpr fun i ↦ ?_
  have hvw : v ≤ w + Function.const ι ‖v - w‖ := fun i' ↦ by
    have hn : ‖(v - w) i'‖ ≤ ‖v - w‖ := norm_le_pi_norm (v - w) i'
    rw [Pi.sub_apply, Real.norm_eq_abs] at hn
    rw [Pi.add_apply, Function.const_apply]
    linarith [le_abs_self (v i' - w i')]
  have hwv : w ≤ v + Function.const ι ‖v - w‖ := fun i' ↦ by
    have hn : ‖(v - w) i'‖ ≤ ‖v - w‖ := norm_le_pi_norm (v - w) i'
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at hn
    rw [Pi.add_apply, Function.const_apply]
    linarith [le_abs_self (w i' - v i')]
  have hup := hmono hvw i
  have hlo := hmono hwv i
  rw [hshift, Pi.add_apply, Function.const_apply] at hup hlo
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma opt_contractingWith_of_norm_sub_le {T : (ι → ℝ) → (ι → ℝ)} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hnorm : ∀ v w : ι → ℝ, ‖T v - T w‖ ≤ γ * ‖v - w‖) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) T := by
  refine ⟨Nonneg.mk_lt_mk.mpr hγ₁, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  change dist (T v) (T w) ≤ γ * dist v w
  simpa only [dist_eq_norm] using hnorm v w

private lemma opt_norm_iterate_sub_fixedPoint_le {T : (ι → ℝ) → (ι → ℝ)} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hf : ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) T) (v₀ : ι → ℝ) (k : ℕ) :
    ‖T^[k] v₀ - hf.fixedPoint T‖ ≤ γ ^ k / (1 - γ) * ‖T v₀ - v₀‖ := by
  have h : dist (T^[k] v₀) (hf.fixedPoint T) ≤ dist v₀ (T v₀) * γ ^ k / (1 - γ) :=
    hf.apriori_dist_iterate_fixedPoint_le v₀ k
  rw [dist_eq_norm, dist_comm v₀ (T v₀), dist_eq_norm] at h
  exact h.trans_eq (by ring)

private lemma opt_fixedPoint_le_of_op_le {T : (ι → ℝ) → (ι → ℝ)} {K : ℝ≥0}
    (hmono : Monotone T) (hf : ContractingWith K T) {v : ι → ℝ} (hv : T v ≤ v) :
    hf.fixedPoint T ≤ v := by
  have hiter : ∀ n : ℕ, T^[n] v ≤ v := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact Function.iterate_succ_apply' T n v ▸ (hmono ih).trans hv
  exact fun i ↦ le_of_tendsto'
    ((continuous_apply i).tendsto _ |>.comp (hf.tendsto_iterate_fixedPoint v)) fun n ↦ hiter n i

private lemma opt_le_fixedPoint_of_le_op {T : (ι → ℝ) → (ι → ℝ)} {K : ℝ≥0}
    (hmono : Monotone T) (hf : ContractingWith K T) {v : ι → ℝ} (hv : v ≤ T v) :
    v ≤ hf.fixedPoint T := by
  have hiter : ∀ n : ℕ, v ≤ T^[n] v := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact Function.iterate_succ_apply' T n v ▸ hv.trans (hmono ih)
  exact fun i ↦ ge_of_tendsto'
    ((continuous_apply i).tendsto _ |>.comp (hf.tendsto_iterate_fixedPoint v)) fun n ↦ hiter n i
end OptContractionHelpers

section OptBellmanContraction
variable {S A : Type*} [Fintype S] (E : S → Finset A) (hE : ∀ s, (E s).Nonempty)
  (Δ : S → A → Finset S) (hΔ : ∀ s, ∀ a ∈ E s, (Δ s a).Nonempty) (r : S → A → ℝ)

/-- Supremum-norm Lipschitz bound for `ndMaxOptBellmanOp`. -/
theorem norm_ndMaxOptBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (v w : S → ℝ) :
    ‖ndMaxOptBellmanOp E hE Δ hΔ r γ v - ndMaxOptBellmanOp E hE Δ hΔ r γ w‖ ≤ γ * ‖v - w‖ :=
  opt_norm_op_sub_le_of_mono_add_const hγ₀ (ndMaxOptBellmanOp_mono E hE Δ hΔ r hγ₀)
    (ndMaxOptBellmanOp_add_const E hE Δ hΔ r γ) v w

/-- For $0 \le \gamma < 1$, `ndMaxOptBellmanOp` is a $\gamma$-contraction on
$S \to \mathbb{R}$. -/
theorem contractingWith_ndMaxOptBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (ndMaxOptBellmanOp E hE Δ hΔ r γ) :=
  opt_contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_ndMaxOptBellmanOp_sub_le E hE Δ hΔ r hγ₀)

/-- Unique maximal optimal state value vector $\overline{v}^* \in \mathbb{R}^S$ for
$0 \le \gamma < 1$. -/
def ndMaxOptValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : S → ℝ :=
  (contractingWith_ndMaxOptBellmanOp E hE Δ hΔ r hγ₀ hγ₁).fixedPoint
    (ndMaxOptBellmanOp E hE Δ hΔ r γ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.ndMaxOptValue`. -/
lemma ndMaxOptValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ndMaxOptValue E hE Δ hΔ r hγ₀ hγ₁ =
      (contractingWith_ndMaxOptBellmanOp E hE Δ hΔ r hγ₀ hγ₁).fixedPoint
        (ndMaxOptBellmanOp E hE Δ hΔ r γ) := (rfl)

/-- Bellman optimality equation for `ndMaxOptValue`. -/
@[simp, grind =]
theorem ndMaxOptBellmanOp_ndMaxOptValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ndMaxOptBellmanOp E hE Δ hΔ r γ (ndMaxOptValue E hE Δ hΔ r hγ₀ hγ₁) =
      ndMaxOptValue E hE Δ hΔ r hγ₀ hγ₁ :=
  (contractingWith_ndMaxOptBellmanOp E hE Δ hΔ r hγ₀ hγ₁).fixedPoint_isFixedPt

/-- Fixed-point uniqueness for `ndMaxOptValue`. -/
theorem ndMaxOptValue_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {v : S → ℝ}
    (hv : ndMaxOptBellmanOp E hE Δ hΔ r γ v = v) :
    v = ndMaxOptValue E hE Δ hΔ r hγ₀ hγ₁ :=
  (contractingWith_ndMaxOptBellmanOp E hE Δ hΔ r hγ₀ hγ₁).fixedPoint_unique hv

/-- Geometric value-iteration convergence rate for `ndMaxOptBellmanOp`. -/
theorem norm_iterate_ndMaxOptBellmanOp_sub_ndMaxOptValue_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (v₀ : S → ℝ) (k : ℕ) :
    ‖(ndMaxOptBellmanOp E hE Δ hΔ r γ)^[k] v₀ - ndMaxOptValue E hE Δ hΔ r hγ₀ hγ₁‖ ≤
      γ ^ k / (1 - γ) * ‖ndMaxOptBellmanOp E hE Δ hΔ r γ v₀ - v₀‖ :=
  opt_norm_iterate_sub_fixedPoint_le hγ₀
    (contractingWith_ndMaxOptBellmanOp E hE Δ hΔ r hγ₀ hγ₁) v₀ k

/-- Superharmonic verification principle for `ndMaxOptValue`. -/
theorem ndMaxOptValue_le_of_ndMaxOptBellmanOp_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {v : S → ℝ} (hv : ndMaxOptBellmanOp E hE Δ hΔ r γ v ≤ v) :
    ndMaxOptValue E hE Δ hΔ r hγ₀ hγ₁ ≤ v :=
  opt_fixedPoint_le_of_op_le (ndMaxOptBellmanOp_mono E hE Δ hΔ r hγ₀)
    (contractingWith_ndMaxOptBellmanOp E hE Δ hΔ r hγ₀ hγ₁) hv

/-- Subharmonic verification principle for `ndMaxOptValue`. -/
theorem le_ndMaxOptValue_of_le_ndMaxOptBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {v : S → ℝ} (hv : v ≤ ndMaxOptBellmanOp E hE Δ hΔ r γ v) :
    v ≤ ndMaxOptValue E hE Δ hΔ r hγ₀ hγ₁ :=
  opt_le_fixedPoint_of_le_op (ndMaxOptBellmanOp_mono E hE Δ hΔ r hγ₀)
    (contractingWith_ndMaxOptBellmanOp E hE Δ hΔ r hγ₀ hγ₁) hv

/-- Supremum-norm Lipschitz bound for `ndMinOptBellmanOp`. -/
theorem norm_ndMinOptBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (v w : S → ℝ) :
    ‖ndMinOptBellmanOp E hE Δ hΔ r γ v - ndMinOptBellmanOp E hE Δ hΔ r γ w‖ ≤ γ * ‖v - w‖ :=
  opt_norm_op_sub_le_of_mono_add_const hγ₀ (ndMinOptBellmanOp_mono E hE Δ hΔ r hγ₀)
    (ndMinOptBellmanOp_add_const E hE Δ hΔ r γ) v w

/-- For $0 \le \gamma < 1$, `ndMinOptBellmanOp` is a $\gamma$-contraction on
$S \to \mathbb{R}$. -/
theorem contractingWith_ndMinOptBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (ndMinOptBellmanOp E hE Δ hΔ r γ) :=
  opt_contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_ndMinOptBellmanOp_sub_le E hE Δ hΔ r hγ₀)

/-- Unique minimal optimal state value vector $\underline{v}^* \in \mathbb{R}^S$ for
$0 \le \gamma < 1$. -/
def ndMinOptValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : S → ℝ :=
  (contractingWith_ndMinOptBellmanOp E hE Δ hΔ r hγ₀ hγ₁).fixedPoint
    (ndMinOptBellmanOp E hE Δ hΔ r γ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.ndMinOptValue`. -/
lemma ndMinOptValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ndMinOptValue E hE Δ hΔ r hγ₀ hγ₁ =
      (contractingWith_ndMinOptBellmanOp E hE Δ hΔ r hγ₀ hγ₁).fixedPoint
        (ndMinOptBellmanOp E hE Δ hΔ r γ) := (rfl)

/-- Bellman optimality equation for `ndMinOptValue`. -/
@[simp, grind =]
theorem ndMinOptBellmanOp_ndMinOptValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ndMinOptBellmanOp E hE Δ hΔ r γ (ndMinOptValue E hE Δ hΔ r hγ₀ hγ₁) =
      ndMinOptValue E hE Δ hΔ r hγ₀ hγ₁ :=
  (contractingWith_ndMinOptBellmanOp E hE Δ hΔ r hγ₀ hγ₁).fixedPoint_isFixedPt

/-- Fixed-point uniqueness for `ndMinOptValue`. -/
theorem ndMinOptValue_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {v : S → ℝ}
    (hv : ndMinOptBellmanOp E hE Δ hΔ r γ v = v) :
    v = ndMinOptValue E hE Δ hΔ r hγ₀ hγ₁ :=
  (contractingWith_ndMinOptBellmanOp E hE Δ hΔ r hγ₀ hγ₁).fixedPoint_unique hv

/-- Geometric value-iteration convergence rate for `ndMinOptBellmanOp`. -/
theorem norm_iterate_ndMinOptBellmanOp_sub_ndMinOptValue_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (v₀ : S → ℝ) (k : ℕ) :
    ‖(ndMinOptBellmanOp E hE Δ hΔ r γ)^[k] v₀ - ndMinOptValue E hE Δ hΔ r hγ₀ hγ₁‖ ≤
      γ ^ k / (1 - γ) * ‖ndMinOptBellmanOp E hE Δ hΔ r γ v₀ - v₀‖ :=
  opt_norm_iterate_sub_fixedPoint_le hγ₀
    (contractingWith_ndMinOptBellmanOp E hE Δ hΔ r hγ₀ hγ₁) v₀ k

/-- Superharmonic verification principle for `ndMinOptValue`. -/
theorem ndMinOptValue_le_of_ndMinOptBellmanOp_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {v : S → ℝ} (hv : ndMinOptBellmanOp E hE Δ hΔ r γ v ≤ v) :
    ndMinOptValue E hE Δ hΔ r hγ₀ hγ₁ ≤ v :=
  opt_fixedPoint_le_of_op_le (ndMinOptBellmanOp_mono E hE Δ hΔ r hγ₀)
    (contractingWith_ndMinOptBellmanOp E hE Δ hΔ r hγ₀ hγ₁) hv

/-- Subharmonic verification principle for `ndMinOptValue`. -/
theorem le_ndMinOptValue_of_le_ndMinOptBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {v : S → ℝ} (hv : v ≤ ndMinOptBellmanOp E hE Δ hΔ r γ v) :
    v ≤ ndMinOptValue E hE Δ hΔ r hγ₀ hγ₁ :=
  opt_le_fixedPoint_of_le_op (ndMinOptBellmanOp_mono E hE Δ hΔ r hγ₀)
    (contractingWith_ndMinOptBellmanOp E hE Δ hΔ r hγ₀ hγ₁) hv

/-- Supremum-norm Lipschitz bound for `ndMaxOptQBellmanOp`. -/
theorem norm_ndMaxOptQBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (q₁ q₂ : (Σ s : S, {a : A // a ∈ E s}) → ℝ) :
    ‖ndMaxOptQBellmanOp E hE Δ hΔ r γ q₁ - ndMaxOptQBellmanOp E hE Δ hΔ r γ q₂‖ ≤
      γ * ‖q₁ - q₂‖ :=
  opt_norm_op_sub_le_of_mono_add_const hγ₀ (ndMaxOptQBellmanOp_mono E hE Δ hΔ r hγ₀)
    (ndMaxOptQBellmanOp_add_const E hE Δ hΔ r γ) q₁ q₂

/-- For $0 \le \gamma < 1$, `ndMaxOptQBellmanOp` is a $\gamma$-contraction. -/
theorem contractingWith_ndMaxOptQBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (ndMaxOptQBellmanOp E hE Δ hΔ r γ) :=
  opt_contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_ndMaxOptQBellmanOp_sub_le E hE Δ hΔ r hγ₀)

/-- Unique maximal optimal $Q$-value function $\overline{q}^*$ for $0 \le \gamma < 1$. -/
def ndMaxOptQValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (Σ s : S, {a : A // a ∈ E s}) → ℝ :=
  (contractingWith_ndMaxOptQBellmanOp E hE Δ hΔ r hγ₀ hγ₁).fixedPoint
    (ndMaxOptQBellmanOp E hE Δ hΔ r γ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.ndMaxOptQValue`. -/
lemma ndMaxOptQValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ndMaxOptQValue E hE Δ hΔ r hγ₀ hγ₁ =
      (contractingWith_ndMaxOptQBellmanOp E hE Δ hΔ r hγ₀ hγ₁).fixedPoint
        (ndMaxOptQBellmanOp E hE Δ hΔ r γ) := (rfl)

/-- Bellman optimality equation for `ndMaxOptQValue`. -/
@[simp, grind =]
theorem ndMaxOptQBellmanOp_ndMaxOptQValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ndMaxOptQBellmanOp E hE Δ hΔ r γ (ndMaxOptQValue E hE Δ hΔ r hγ₀ hγ₁) =
      ndMaxOptQValue E hE Δ hΔ r hγ₀ hγ₁ :=
  (contractingWith_ndMaxOptQBellmanOp E hE Δ hΔ r hγ₀ hγ₁).fixedPoint_isFixedPt

/-- Fixed-point uniqueness for `ndMaxOptQValue`. -/
theorem ndMaxOptQValue_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {q : (Σ s : S, {a : A // a ∈ E s}) → ℝ}
    (hq : ndMaxOptQBellmanOp E hE Δ hΔ r γ q = q) :
    q = ndMaxOptQValue E hE Δ hΔ r hγ₀ hγ₁ :=
  (contractingWith_ndMaxOptQBellmanOp E hE Δ hΔ r hγ₀ hγ₁).fixedPoint_unique hq

/-- Geometric value-iteration convergence rate for `ndMaxOptQBellmanOp`. -/
theorem norm_iterate_ndMaxOptQBellmanOp_sub_ndMaxOptQValue_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (q₀ : (Σ s : S, {a : A // a ∈ E s}) → ℝ) (k : ℕ) :
    ‖(ndMaxOptQBellmanOp E hE Δ hΔ r γ)^[k] q₀ - ndMaxOptQValue E hE Δ hΔ r hγ₀ hγ₁‖ ≤
      γ ^ k / (1 - γ) * ‖ndMaxOptQBellmanOp E hE Δ hΔ r γ q₀ - q₀‖ :=
  opt_norm_iterate_sub_fixedPoint_le hγ₀
    (contractingWith_ndMaxOptQBellmanOp E hE Δ hΔ r hγ₀ hγ₁) q₀ k

/-- Superharmonic verification principle for `ndMaxOptQValue`. -/
theorem ndMaxOptQValue_le_of_ndMaxOptQBellmanOp_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {q : (Σ s : S, {a : A // a ∈ E s}) → ℝ}
    (hq : ndMaxOptQBellmanOp E hE Δ hΔ r γ q ≤ q) :
    ndMaxOptQValue E hE Δ hΔ r hγ₀ hγ₁ ≤ q :=
  opt_fixedPoint_le_of_op_le (ndMaxOptQBellmanOp_mono E hE Δ hΔ r hγ₀)
    (contractingWith_ndMaxOptQBellmanOp E hE Δ hΔ r hγ₀ hγ₁) hq

/-- Subharmonic verification principle for `ndMaxOptQValue`. -/
theorem le_ndMaxOptQValue_of_le_ndMaxOptQBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {q : (Σ s : S, {a : A // a ∈ E s}) → ℝ}
    (hq : q ≤ ndMaxOptQBellmanOp E hE Δ hΔ r γ q) :
    q ≤ ndMaxOptQValue E hE Δ hΔ r hγ₀ hγ₁ :=
  opt_le_fixedPoint_of_le_op (ndMaxOptQBellmanOp_mono E hE Δ hΔ r hγ₀)
    (contractingWith_ndMaxOptQBellmanOp E hE Δ hΔ r hγ₀ hγ₁) hq

/-- Supremum-norm Lipschitz bound for `ndMinOptQBellmanOp`. -/
theorem norm_ndMinOptQBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (q₁ q₂ : (Σ s : S, {a : A // a ∈ E s}) → ℝ) :
    ‖ndMinOptQBellmanOp E hE Δ hΔ r γ q₁ - ndMinOptQBellmanOp E hE Δ hΔ r γ q₂‖ ≤
      γ * ‖q₁ - q₂‖ :=
  opt_norm_op_sub_le_of_mono_add_const hγ₀ (ndMinOptQBellmanOp_mono E hE Δ hΔ r hγ₀)
    (ndMinOptQBellmanOp_add_const E hE Δ hΔ r γ) q₁ q₂

/-- For $0 \le \gamma < 1$, `ndMinOptQBellmanOp` is a $\gamma$-contraction. -/
theorem contractingWith_ndMinOptQBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (ndMinOptQBellmanOp E hE Δ hΔ r γ) :=
  opt_contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_ndMinOptQBellmanOp_sub_le E hE Δ hΔ r hγ₀)

/-- Unique minimal optimal $Q$-value function $\underline{q}^*$ for $0 \le \gamma < 1$. -/
def ndMinOptQValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (Σ s : S, {a : A // a ∈ E s}) → ℝ :=
  (contractingWith_ndMinOptQBellmanOp E hE Δ hΔ r hγ₀ hγ₁).fixedPoint
    (ndMinOptQBellmanOp E hE Δ hΔ r γ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.ndMinOptQValue`. -/
lemma ndMinOptQValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ndMinOptQValue E hE Δ hΔ r hγ₀ hγ₁ =
      (contractingWith_ndMinOptQBellmanOp E hE Δ hΔ r hγ₀ hγ₁).fixedPoint
        (ndMinOptQBellmanOp E hE Δ hΔ r γ) := (rfl)

/-- Bellman optimality equation for `ndMinOptQValue`. -/
@[simp, grind =]
theorem ndMinOptQBellmanOp_ndMinOptQValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ndMinOptQBellmanOp E hE Δ hΔ r γ (ndMinOptQValue E hE Δ hΔ r hγ₀ hγ₁) =
      ndMinOptQValue E hE Δ hΔ r hγ₀ hγ₁ :=
  (contractingWith_ndMinOptQBellmanOp E hE Δ hΔ r hγ₀ hγ₁).fixedPoint_isFixedPt

/-- Fixed-point uniqueness for `ndMinOptQValue`. -/
theorem ndMinOptQValue_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {q : (Σ s : S, {a : A // a ∈ E s}) → ℝ}
    (hq : ndMinOptQBellmanOp E hE Δ hΔ r γ q = q) :
    q = ndMinOptQValue E hE Δ hΔ r hγ₀ hγ₁ :=
  (contractingWith_ndMinOptQBellmanOp E hE Δ hΔ r hγ₀ hγ₁).fixedPoint_unique hq

/-- Geometric value-iteration convergence rate for `ndMinOptQBellmanOp`. -/
theorem norm_iterate_ndMinOptQBellmanOp_sub_ndMinOptQValue_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (q₀ : (Σ s : S, {a : A // a ∈ E s}) → ℝ) (k : ℕ) :
    ‖(ndMinOptQBellmanOp E hE Δ hΔ r γ)^[k] q₀ - ndMinOptQValue E hE Δ hΔ r hγ₀ hγ₁‖ ≤
      γ ^ k / (1 - γ) * ‖ndMinOptQBellmanOp E hE Δ hΔ r γ q₀ - q₀‖ :=
  opt_norm_iterate_sub_fixedPoint_le hγ₀
    (contractingWith_ndMinOptQBellmanOp E hE Δ hΔ r hγ₀ hγ₁) q₀ k

/-- Superharmonic verification principle for `ndMinOptQValue`. -/
theorem ndMinOptQValue_le_of_ndMinOptQBellmanOp_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {q : (Σ s : S, {a : A // a ∈ E s}) → ℝ}
    (hq : ndMinOptQBellmanOp E hE Δ hΔ r γ q ≤ q) :
    ndMinOptQValue E hE Δ hΔ r hγ₀ hγ₁ ≤ q :=
  opt_fixedPoint_le_of_op_le (ndMinOptQBellmanOp_mono E hE Δ hΔ r hγ₀)
    (contractingWith_ndMinOptQBellmanOp E hE Δ hΔ r hγ₀ hγ₁) hq

/-- Subharmonic verification principle for `ndMinOptQValue`. -/
theorem le_ndMinOptQValue_of_le_ndMinOptQBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {q : (Σ s : S, {a : A // a ∈ E s}) → ℝ}
    (hq : q ≤ ndMinOptQBellmanOp E hE Δ hΔ r γ q) :
    q ≤ ndMinOptQValue E hE Δ hΔ r hγ₀ hγ₁ :=
  opt_le_fixedPoint_of_le_op (ndMinOptQBellmanOp_mono E hE Δ hΔ r hγ₀)
    (contractingWith_ndMinOptQBellmanOp E hE Δ hΔ r hγ₀ hγ₁) hq

/-- Cross-equation linking `ndMaxOptValue` and `ndMaxOptQValue`:
$\overline{v}^*(s) = \max_{a \in E(s)} \overline{q}^*(s, a)$. -/
theorem ndMaxOptValue_eq_sup'_ndMaxOptQValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    ndMaxOptValue E hE Δ hΔ r hγ₀ hγ₁ s =
      (E s).attach.sup' (hE s).attach
        (fun a ↦ ndMaxOptQValue E hE Δ hΔ r hγ₀ hγ₁ ⟨s, a⟩) := by
  let vQ : S → ℝ := fun u ↦
    (E u).attach.sup' (hE u).attach (fun a ↦ ndMaxOptQValue E hE Δ hΔ r hγ₀ hγ₁ ⟨u, a⟩)
  have hfp : ndMaxOptBellmanOp E hE Δ hΔ r γ vQ = vQ := by
    ext u
    rw [ndMaxOptBellmanOp_apply]
    refine Finset.sup'_congr (hE u).attach rfl fun a _ ↦ ?_
    simpa only [ndMaxOptQBellmanOp_apply, vQ] using
      congr_fun (ndMaxOptQBellmanOp_ndMaxOptQValue E hE Δ hΔ r hγ₀ hγ₁) ⟨u, a⟩
  exact (congr_fun (ndMaxOptValue_unique E hE Δ hΔ r hγ₀ hγ₁ hfp) s).symm

/-- Cross-equation linking `ndMaxOptQValue` and `ndMaxOptValue` in `ndMaxActionVal` form. -/
theorem ndMaxOptQValue_eq_ndMaxActionVal {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (sa : Σ s : S, {a : A // a ∈ E s}) :
    ndMaxOptQValue E hE Δ hΔ r hγ₀ hγ₁ sa =
      ndMaxActionVal E Δ hΔ r γ (ndMaxOptValue E hE Δ hΔ r hγ₀ hγ₁) sa.1 sa.2 := by
  rw [← congr_fun (ndMaxOptQBellmanOp_ndMaxOptQValue E hE Δ hΔ r hγ₀ hγ₁) sa,
    ndMaxOptQBellmanOp_apply, ndMaxActionVal_def]
  congr 2
  exact Finset.sup'_congr (hΔ sa.1 sa.2.val sa.2.property) rfl fun s' _ ↦
    (ndMaxOptValue_eq_sup'_ndMaxOptQValue E hE Δ hΔ r hγ₀ hγ₁ s').symm

/-- Cross-equation linking `ndMaxOptQValue` and `ndMaxOptValue`:
$\overline{q}^*(s, a) = r(s, a) + \gamma \max_{s' \in \Delta(s, a)} \overline{v}^*(s')$. -/
theorem ndMaxOptQValue_apply_eq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (s : S) (a : {a : A // a ∈ E s}) :
    ndMaxOptQValue E hE Δ hΔ r hγ₀ hγ₁ ⟨s, a⟩ =
      r s a.val + γ * (Δ s a.val).sup' (hΔ s a.val a.property)
          (ndMaxOptValue E hE Δ hΔ r hγ₀ hγ₁) := by
  have h := ndMaxOptQValue_eq_ndMaxActionVal E hE Δ hΔ r hγ₀ hγ₁ ⟨s, a⟩
  rw [ndMaxActionVal_def] at h
  exact h

/-- Cross-equation linking `ndMinOptValue` and `ndMinOptQValue`:
$\underline{v}^*(s) = \max_{a \in E(s)} \underline{q}^*(s, a)$. -/
theorem ndMinOptValue_eq_sup'_ndMinOptQValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    ndMinOptValue E hE Δ hΔ r hγ₀ hγ₁ s =
      (E s).attach.sup' (hE s).attach
        (fun a ↦ ndMinOptQValue E hE Δ hΔ r hγ₀ hγ₁ ⟨s, a⟩) := by
  let vQ : S → ℝ := fun u ↦
    (E u).attach.sup' (hE u).attach (fun a ↦ ndMinOptQValue E hE Δ hΔ r hγ₀ hγ₁ ⟨u, a⟩)
  have hfp : ndMinOptBellmanOp E hE Δ hΔ r γ vQ = vQ := by
    ext u
    rw [ndMinOptBellmanOp_apply]
    refine Finset.sup'_congr (hE u).attach rfl fun a _ ↦ ?_
    simpa only [ndMinOptQBellmanOp_apply, vQ] using
      congr_fun (ndMinOptQBellmanOp_ndMinOptQValue E hE Δ hΔ r hγ₀ hγ₁) ⟨u, a⟩
  exact (congr_fun (ndMinOptValue_unique E hE Δ hΔ r hγ₀ hγ₁ hfp) s).symm

/-- Cross-equation linking `ndMinOptQValue` and `ndMinOptValue` in `ndMinActionVal` form. -/
theorem ndMinOptQValue_eq_ndMinActionVal {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (sa : Σ s : S, {a : A // a ∈ E s}) :
    ndMinOptQValue E hE Δ hΔ r hγ₀ hγ₁ sa =
      ndMinActionVal E Δ hΔ r γ (ndMinOptValue E hE Δ hΔ r hγ₀ hγ₁) sa.1 sa.2 := by
  rw [← congr_fun (ndMinOptQBellmanOp_ndMinOptQValue E hE Δ hΔ r hγ₀ hγ₁) sa,
    ndMinOptQBellmanOp_apply, ndMinActionVal_def]
  congr 2
  exact Finset.inf'_congr (hΔ sa.1 sa.2.val sa.2.property) rfl fun s' _ ↦
    (ndMinOptValue_eq_sup'_ndMinOptQValue E hE Δ hΔ r hγ₀ hγ₁ s').symm

/-- Cross-equation linking `ndMinOptQValue` and `ndMinOptValue`:
$\underline{q}^*(s, a) = r(s, a) + \gamma \min_{s' \in \Delta(s, a)} \underline{v}^*(s')$. -/
theorem ndMinOptQValue_apply_eq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (s : S) (a : {a : A // a ∈ E s}) :
    ndMinOptQValue E hE Δ hΔ r hγ₀ hγ₁ ⟨s, a⟩ =
      r s a.val + γ * (Δ s a.val).inf' (hΔ s a.val a.property)
          (ndMinOptValue E hE Δ hΔ r hγ₀ hγ₁) := by
  have h := ndMinOptQValue_eq_ndMinActionVal E hE Δ hΔ r hγ₀ hγ₁ ⟨s, a⟩
  rw [ndMinActionVal_def] at h
  exact h
end OptBellmanContraction

/-! ### Greedy Optimal Policies, Attainment, Policy Dominance, and Order Comparisons -/

section GreedyPredicatesAndPolicies
variable {S A : Type*} (E : S → Finset A) (hE : ∀ s, (E s).Nonempty)
  (Δ : S → A → Finset S) (hΔ : ∀ s, ∀ a ∈ E s, (Δ s a).Nonempty) (r : S → A → ℝ)

/-- A deterministic policy $\pi : \forall s, \{a \in E(s)\}$ is maximally greedy with respect to
$v : S \to \mathbb{R}$ if $\overline{T}^\pi v = \overline{T}^* v$. -/
def IsNdMaxGreedyPolicy (γ : ℝ) (v : S → ℝ) (π : ∀ s : S, {a : A // a ∈ E s}) : Prop :=
  ndMaxPolicyBellmanOp E Δ hΔ r γ π v = ndMaxOptBellmanOp E hE Δ hΔ r γ v

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsNdMaxGreedyPolicy`. -/
lemma isNdMaxGreedyPolicy_def (γ : ℝ) (v : S → ℝ) (π : ∀ s : S, {a : A // a ∈ E s}) :
    IsNdMaxGreedyPolicy E hE Δ hΔ r γ v π =
      (ndMaxPolicyBellmanOp E Δ hΔ r γ π v = ndMaxOptBellmanOp E hE Δ hΔ r γ v) := (rfl)

/-- Characterization of `PaperLib.ProbabilityTheory.IsNdMaxGreedyPolicy`. -/
@[simp, grind =]
lemma isNdMaxGreedyPolicy_iff {γ : ℝ} {v : S → ℝ} {π : ∀ s : S, {a : A // a ∈ E s}} :
    IsNdMaxGreedyPolicy E hE Δ hΔ r γ v π ↔
      ndMaxPolicyBellmanOp E Δ hΔ r γ π v = ndMaxOptBellmanOp E hE Δ hΔ r γ v :=
  Iff.rfl

/-- Pointwise action-maximization characterization of `IsNdMaxGreedyPolicy`. -/
lemma isNdMaxGreedyPolicy_iff_forall {γ : ℝ} {v : S → ℝ} {π : ∀ s : S, {a : A // a ∈ E s}} :
    IsNdMaxGreedyPolicy E hE Δ hΔ r γ v π ↔
      ∀ s (a : {a : A // a ∈ E s}),
        ndMaxActionVal E Δ hΔ r γ v s a ≤ ndMaxActionVal E Δ hΔ r γ v s (π s) := by
  rw [isNdMaxGreedyPolicy_iff, funext_iff]
  refine ⟨fun h s a ↦ ?_, fun h s ↦ le_antisymm
    (ndMaxPolicyBellmanOp_le_ndMaxOptBellmanOp E hE Δ hΔ r γ π v s) ?_⟩
  · have hle := ndMaxActionVal_le_ndMaxOptBellmanOp E hE Δ hΔ r γ v s a
    rw [← h s, ndMaxPolicyBellmanOp_def] at hle
    exact hle
  · rw [ndMaxPolicyBellmanOp_def]
    exact Finset.sup'_le (hE s).attach _ fun a _ ↦ h s a

/-- A deterministic policy $\pi : \forall s, \{a \in E(s)\}$ is minimally greedy with respect to
$v : S \to \mathbb{R}$ if $\underline{T}^\pi v = \underline{T}^* v$. -/
def IsNdMinGreedyPolicy (γ : ℝ) (v : S → ℝ) (π : ∀ s : S, {a : A // a ∈ E s}) : Prop :=
  ndMinPolicyBellmanOp E Δ hΔ r γ π v = ndMinOptBellmanOp E hE Δ hΔ r γ v

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsNdMinGreedyPolicy`. -/
lemma isNdMinGreedyPolicy_def (γ : ℝ) (v : S → ℝ) (π : ∀ s : S, {a : A // a ∈ E s}) :
    IsNdMinGreedyPolicy E hE Δ hΔ r γ v π =
      (ndMinPolicyBellmanOp E Δ hΔ r γ π v = ndMinOptBellmanOp E hE Δ hΔ r γ v) := (rfl)

/-- Characterization of `PaperLib.ProbabilityTheory.IsNdMinGreedyPolicy`. -/
@[simp, grind =]
lemma isNdMinGreedyPolicy_iff {γ : ℝ} {v : S → ℝ} {π : ∀ s : S, {a : A // a ∈ E s}} :
    IsNdMinGreedyPolicy E hE Δ hΔ r γ v π ↔
      ndMinPolicyBellmanOp E Δ hΔ r γ π v = ndMinOptBellmanOp E hE Δ hΔ r γ v :=
  Iff.rfl

/-- Pointwise action-maximization characterization of `IsNdMinGreedyPolicy`. -/
lemma isNdMinGreedyPolicy_iff_forall {γ : ℝ} {v : S → ℝ} {π : ∀ s : S, {a : A // a ∈ E s}} :
    IsNdMinGreedyPolicy E hE Δ hΔ r γ v π ↔
      ∀ s (a : {a : A // a ∈ E s}),
        ndMinActionVal E Δ hΔ r γ v s a ≤ ndMinActionVal E Δ hΔ r γ v s (π s) := by
  rw [isNdMinGreedyPolicy_iff, funext_iff]
  refine ⟨fun h s a ↦ ?_, fun h s ↦ le_antisymm
    (ndMinPolicyBellmanOp_le_ndMinOptBellmanOp E hE Δ hΔ r γ π v s) ?_⟩
  · have hle := ndMinActionVal_le_ndMinOptBellmanOp E hE Δ hΔ r γ v s a
    rw [← h s, ndMinPolicyBellmanOp_def] at hle
    exact hle
  · rw [ndMinPolicyBellmanOp_def]
    exact Finset.sup'_le (hE s).attach _ fun a _ ↦ h s a

/-- Canonical deterministic maximally greedy policy selecting an enabled action maximizing
`ndMaxActionVal E Δ hΔ r γ v s` at each state $s \in S$. -/
def ndMaxGreedyPolicy (γ : ℝ) (v : S → ℝ) : ∀ s : S, {a : A // a ∈ E s} :=
  fun s ↦ (Finset.exists_mem_eq_sup' (hE s).attach
    (fun a ↦ ndMaxActionVal E Δ hΔ r γ v s a)).choose

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.ndMaxGreedyPolicy`. -/
lemma ndMaxGreedyPolicy_def (γ : ℝ) (v : S → ℝ) :
    ndMaxGreedyPolicy E hE Δ hΔ r γ v = fun s ↦ (Finset.exists_mem_eq_sup' (hE s).attach
      (fun a ↦ ndMaxActionVal E Δ hΔ r γ v s a)).choose := (rfl)

/-- Evaluating `ndMaxActionVal` at `ndMaxGreedyPolicy` attains `ndMaxOptBellmanOp`. -/
@[simp, grind =]
lemma ndMaxActionVal_ndMaxGreedyPolicy (γ : ℝ) (v : S → ℝ) (s : S) :
    ndMaxActionVal E Δ hΔ r γ v s (ndMaxGreedyPolicy E hE Δ hΔ r γ v s) =
      ndMaxOptBellmanOp E hE Δ hΔ r γ v s :=
  (Finset.exists_mem_eq_sup' (hE s).attach
    (fun a ↦ ndMaxActionVal E Δ hΔ r γ v s a)).choose_spec.2.symm

/-- `ndMaxGreedyPolicy E hE Δ hΔ r γ v` is maximally greedy with respect to $v$. -/
theorem isNdMaxGreedyPolicy_ndMaxGreedyPolicy (γ : ℝ) (v : S → ℝ) :
    IsNdMaxGreedyPolicy E hE Δ hΔ r γ v (ndMaxGreedyPolicy E hE Δ hΔ r γ v) := by
  rw [isNdMaxGreedyPolicy_iff]
  ext s
  rw [ndMaxPolicyBellmanOp_def]
  exact ndMaxActionVal_ndMaxGreedyPolicy E hE Δ hΔ r γ v s

/-- Existence of a deterministic maximally greedy policy. -/
theorem exists_isNdMaxGreedyPolicy (γ : ℝ) (v : S → ℝ) :
    ∃ π : ∀ s : S, {a : A // a ∈ E s}, IsNdMaxGreedyPolicy E hE Δ hΔ r γ v π :=
  ⟨ndMaxGreedyPolicy E hE Δ hΔ r γ v, isNdMaxGreedyPolicy_ndMaxGreedyPolicy E hE Δ hΔ r γ v⟩

/-- Canonical deterministic minimally greedy policy selecting an enabled action maximizing
`ndMinActionVal E Δ hΔ r γ v s` at each state $s \in S$. -/
def ndMinGreedyPolicy (γ : ℝ) (v : S → ℝ) : ∀ s : S, {a : A // a ∈ E s} :=
  fun s ↦ (Finset.exists_mem_eq_sup' (hE s).attach
    (fun a ↦ ndMinActionVal E Δ hΔ r γ v s a)).choose

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.ndMinGreedyPolicy`. -/
lemma ndMinGreedyPolicy_def (γ : ℝ) (v : S → ℝ) :
    ndMinGreedyPolicy E hE Δ hΔ r γ v = fun s ↦ (Finset.exists_mem_eq_sup' (hE s).attach
      (fun a ↦ ndMinActionVal E Δ hΔ r γ v s a)).choose := (rfl)

/-- Evaluating `ndMinActionVal` at `ndMinGreedyPolicy` attains `ndMinOptBellmanOp`. -/
@[simp, grind =]
lemma ndMinActionVal_ndMinGreedyPolicy (γ : ℝ) (v : S → ℝ) (s : S) :
    ndMinActionVal E Δ hΔ r γ v s (ndMinGreedyPolicy E hE Δ hΔ r γ v s) =
      ndMinOptBellmanOp E hE Δ hΔ r γ v s :=
  (Finset.exists_mem_eq_sup' (hE s).attach
    (fun a ↦ ndMinActionVal E Δ hΔ r γ v s a)).choose_spec.2.symm

/-- `ndMinGreedyPolicy E hE Δ hΔ r γ v` is minimally greedy with respect to $v$. -/
theorem isNdMinGreedyPolicy_ndMinGreedyPolicy (γ : ℝ) (v : S → ℝ) :
    IsNdMinGreedyPolicy E hE Δ hΔ r γ v (ndMinGreedyPolicy E hE Δ hΔ r γ v) := by
  rw [isNdMinGreedyPolicy_iff]
  ext s
  rw [ndMinPolicyBellmanOp_def]
  exact ndMinActionVal_ndMinGreedyPolicy E hE Δ hΔ r γ v s

/-- Existence of a deterministic minimally greedy policy. -/
theorem exists_isNdMinGreedyPolicy (γ : ℝ) (v : S → ℝ) :
    ∃ π : ∀ s : S, {a : A // a ∈ E s}, IsNdMinGreedyPolicy E hE Δ hΔ r γ v π :=
  ⟨ndMinGreedyPolicy E hE Δ hΔ r γ v, isNdMinGreedyPolicy_ndMinGreedyPolicy E hE Δ hΔ r γ v⟩
end GreedyPredicatesAndPolicies

section OptimalityAttainmentAndOrder
variable {S A : Type*} [Fintype S] (E : S → Finset A) (hE : ∀ s, (E s).Nonempty)
  (Δ : S → A → Finset S) (hΔ : ∀ s, ∀ a ∈ E s, (Δ s a).Nonempty)

/-- Characterization of maximal greediness at $\overline{v}^*$ via $\overline{q}^*$. -/
lemma isNdMaxGreedyPolicy_iff_optQValue (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : ∀ s : S, {a : A // a ∈ E s}} :
    IsNdMaxGreedyPolicy E hE Δ hΔ r γ (ndMaxOptValue E hE Δ hΔ r hγ₀ hγ₁) π ↔
      ∀ s (a : {a : A // a ∈ E s}),
        ndMaxOptQValue E hE Δ hΔ r hγ₀ hγ₁ ⟨s, a⟩ ≤
          ndMaxOptQValue E hE Δ hΔ r hγ₀ hγ₁ ⟨s, π s⟩ := by
  rw [isNdMaxGreedyPolicy_iff_forall]
  refine forall₂_congr fun s a ↦ ?_
  rw [ndMaxOptQValue_eq_ndMaxActionVal E hE Δ hΔ r hγ₀ hγ₁ ⟨s, a⟩,
    ndMaxOptQValue_eq_ndMaxActionVal E hE Δ hΔ r hγ₀ hγ₁ ⟨s, π s⟩]

/-- Characterization of minimal greediness at $\underline{v}^*$ via $\underline{q}^*$. -/
lemma isNdMinGreedyPolicy_iff_optQValue (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : ∀ s : S, {a : A // a ∈ E s}} :
    IsNdMinGreedyPolicy E hE Δ hΔ r γ (ndMinOptValue E hE Δ hΔ r hγ₀ hγ₁) π ↔
      ∀ s (a : {a : A // a ∈ E s}),
        ndMinOptQValue E hE Δ hΔ r hγ₀ hγ₁ ⟨s, a⟩ ≤
          ndMinOptQValue E hE Δ hΔ r hγ₀ hγ₁ ⟨s, π s⟩ := by
  rw [isNdMinGreedyPolicy_iff_forall]
  refine forall₂_congr fun s a ↦ ?_
  rw [ndMinOptQValue_eq_ndMinActionVal E hE Δ hΔ r hγ₀ hγ₁ ⟨s, a⟩,
    ndMinOptQValue_eq_ndMinActionVal E hE Δ hΔ r hγ₀ hγ₁ ⟨s, π s⟩]

/-- Any policy maximally greedy with respect to $\overline{v}^*$ attains
$\overline{v}^\pi = \overline{v}^*$. -/
theorem ndMaxPolicyValue_eq_ndMaxOptValue_of_isNdMaxGreedyPolicy (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : ∀ s : S, {a : A // a ∈ E s}}
    (hπ : IsNdMaxGreedyPolicy E hE Δ hΔ r γ (ndMaxOptValue E hE Δ hΔ r hγ₀ hγ₁) π) :
    ndMaxPolicyValue E Δ hΔ r hγ₀ hγ₁ π = ndMaxOptValue E hE Δ hΔ r hγ₀ hγ₁ := by
  symm
  apply ndMaxPolicyValue_unique
  rw [isNdMaxGreedyPolicy_iff] at hπ
  rw [hπ, ndMaxOptBellmanOp_ndMaxOptValue]

/-- The canonical maximal greedy policy at $\overline{v}^*$ attains $\overline{v}^*$. -/
theorem ndMaxPolicyValue_ndMaxGreedyPolicy (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ndMaxPolicyValue E Δ hΔ r hγ₀ hγ₁
        (ndMaxGreedyPolicy E hE Δ hΔ r γ (ndMaxOptValue E hE Δ hΔ r hγ₀ hγ₁)) =
      ndMaxOptValue E hE Δ hΔ r hγ₀ hγ₁ :=
  ndMaxPolicyValue_eq_ndMaxOptValue_of_isNdMaxGreedyPolicy E hE Δ hΔ r hγ₀ hγ₁
    (isNdMaxGreedyPolicy_ndMaxGreedyPolicy E hE Δ hΔ r γ (ndMaxOptValue E hE Δ hΔ r hγ₀ hγ₁))

/-- Existence of a deterministic stationary policy attaining $\overline{v}^*$. -/
theorem exists_ndMaxPolicyValue_eq_ndMaxOptValue (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ π : ∀ s : S, {a : A // a ∈ E s},
      ndMaxPolicyValue E Δ hΔ r hγ₀ hγ₁ π = ndMaxOptValue E hE Δ hΔ r hγ₀ hγ₁ :=
  ⟨ndMaxGreedyPolicy E hE Δ hΔ r γ (ndMaxOptValue E hE Δ hΔ r hγ₀ hγ₁),
    ndMaxPolicyValue_ndMaxGreedyPolicy E hE Δ hΔ r hγ₀ hγ₁⟩

/-- Any policy minimally greedy with respect to $\underline{v}^*$ attains
$\underline{v}^\pi = \underline{v}^*$. -/
theorem ndMinPolicyValue_eq_ndMinOptValue_of_isNdMinGreedyPolicy (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : ∀ s : S, {a : A // a ∈ E s}}
    (hπ : IsNdMinGreedyPolicy E hE Δ hΔ r γ (ndMinOptValue E hE Δ hΔ r hγ₀ hγ₁) π) :
    ndMinPolicyValue E Δ hΔ r hγ₀ hγ₁ π = ndMinOptValue E hE Δ hΔ r hγ₀ hγ₁ := by
  symm
  apply ndMinPolicyValue_unique
  rw [isNdMinGreedyPolicy_iff] at hπ
  rw [hπ, ndMinOptBellmanOp_ndMinOptValue]

/-- The canonical minimal greedy policy at $\underline{v}^*$ attains $\underline{v}^*$. -/
theorem ndMinPolicyValue_ndMinGreedyPolicy (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ndMinPolicyValue E Δ hΔ r hγ₀ hγ₁
        (ndMinGreedyPolicy E hE Δ hΔ r γ (ndMinOptValue E hE Δ hΔ r hγ₀ hγ₁)) =
      ndMinOptValue E hE Δ hΔ r hγ₀ hγ₁ :=
  ndMinPolicyValue_eq_ndMinOptValue_of_isNdMinGreedyPolicy E hE Δ hΔ r hγ₀ hγ₁
    (isNdMinGreedyPolicy_ndMinGreedyPolicy E hE Δ hΔ r γ (ndMinOptValue E hE Δ hΔ r hγ₀ hγ₁))

/-- Existence of a deterministic stationary policy attaining $\underline{v}^*$. -/
theorem exists_ndMinPolicyValue_eq_ndMinOptValue (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ π : ∀ s : S, {a : A // a ∈ E s},
      ndMinPolicyValue E Δ hΔ r hγ₀ hγ₁ π = ndMinOptValue E hE Δ hΔ r hγ₀ hγ₁ :=
  ⟨ndMinGreedyPolicy E hE Δ hΔ r γ (ndMinOptValue E hE Δ hΔ r hγ₀ hγ₁),
    ndMinPolicyValue_ndMinGreedyPolicy E hE Δ hΔ r hγ₀ hγ₁⟩

/-- Maximal policy dominance: every deterministic policy $\pi$ satisfies
$\overline{v}^\pi \le \overline{v}^*$. -/
theorem ndMaxPolicyValue_le_ndMaxOptValue (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) :
    ndMaxPolicyValue E Δ hΔ r hγ₀ hγ₁ π ≤ ndMaxOptValue E hE Δ hΔ r hγ₀ hγ₁ :=
  ndMaxPolicyValue_le_of_ndMaxPolicyBellmanOp_le E Δ hΔ r hγ₀ hγ₁ π
    ((ndMaxPolicyBellmanOp_le_ndMaxOptBellmanOp E hE Δ hΔ r γ π _).trans_eq
      (ndMaxOptBellmanOp_ndMaxOptValue E hE Δ hΔ r hγ₀ hγ₁))

/-- Minimal (worst-case) policy dominance: every deterministic policy $\pi$ satisfies
$\underline{v}^\pi \le \underline{v}^*$. -/
theorem ndMinPolicyValue_le_ndMinOptValue (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) :
    ndMinPolicyValue E Δ hΔ r hγ₀ hγ₁ π ≤ ndMinOptValue E hE Δ hΔ r hγ₀ hγ₁ :=
  ndMinPolicyValue_le_of_ndMinPolicyBellmanOp_le E Δ hΔ r hγ₀ hγ₁ π
    ((ndMinPolicyBellmanOp_le_ndMinOptBellmanOp E hE Δ hΔ r γ π _).trans_eq
      (ndMinOptBellmanOp_ndMinOptValue E hE Δ hΔ r hγ₀ hγ₁))

/-- Maximal $Q$-value dominance: every deterministic policy $\pi$ satisfies
$\overline{q}^\pi \le \overline{q}^*$. -/
theorem ndMaxPolicyQValue_le_ndMaxOptQValue (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) :
    ndMaxPolicyQValue E Δ hΔ r hγ₀ hγ₁ π ≤ ndMaxOptQValue E hE Δ hΔ r hγ₀ hγ₁ :=
  ndMaxPolicyQValue_le_of_ndMaxPolicyQBellmanOp_le E Δ hΔ r hγ₀ hγ₁ π
    ((ndMaxPolicyQBellmanOp_le_ndMaxOptQBellmanOp E hE Δ hΔ r hγ₀ π _).trans_eq
      (ndMaxOptQBellmanOp_ndMaxOptQValue E hE Δ hΔ r hγ₀ hγ₁))

/-- Minimal $Q$-value dominance: every deterministic policy $\pi$ satisfies
$\underline{q}^\pi \le \underline{q}^*$. -/
theorem ndMinPolicyQValue_le_ndMinOptQValue (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) :
    ndMinPolicyQValue E Δ hΔ r hγ₀ hγ₁ π ≤ ndMinOptQValue E hE Δ hΔ r hγ₀ hγ₁ :=
  ndMinPolicyQValue_le_of_ndMinPolicyQBellmanOp_le E Δ hΔ r hγ₀ hγ₁ π
    ((ndMinPolicyQBellmanOp_le_ndMinOptQBellmanOp E hE Δ hΔ r hγ₀ π _).trans_eq
      (ndMinOptQBellmanOp_ndMinOptQValue E hE Δ hΔ r hγ₀ hγ₁))

/-- Order comparison between minimal and maximal optimal state values: if $r_{\min} \le r_{\max}$,
then $\underline{v}^* \le \overline{v}^*$. -/
theorem ndMinOptValue_le_ndMaxOptValue {rMin rMax : S → A → ℝ} (hr : rMin ≤ rMax)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ndMinOptValue E hE Δ hΔ rMin hγ₀ hγ₁ ≤ ndMaxOptValue E hE Δ hΔ rMax hγ₀ hγ₁ := by
  refine ndMinOptValue_le_of_ndMinOptBellmanOp_le E hE Δ hΔ rMin hγ₀ hγ₁ fun s ↦ ?_
  calc
    ndMinOptBellmanOp E hE Δ hΔ rMin γ (ndMaxOptValue E hE Δ hΔ rMax hγ₀ hγ₁) s
      = (E s).attach.sup' (hE s).attach
          (fun a ↦ ndMinActionVal E Δ hΔ rMin γ
            (ndMaxOptValue E hE Δ hΔ rMax hγ₀ hγ₁) s a) := rfl
    _ ≤ (E s).attach.sup' (hE s).attach
          (fun a ↦ ndMaxActionVal E Δ hΔ rMax γ
            (ndMaxOptValue E hE Δ hΔ rMax hγ₀ hγ₁) s a) :=
        Finset.sup'_mono_fun fun a _ ↦
          ndMinActionVal_le_ndMaxActionVal E Δ hΔ hr hγ₀ _ s a
    _ = ndMaxOptValue E hE Δ hΔ rMax hγ₀ hγ₁ s :=
        congr_fun (ndMaxOptBellmanOp_ndMaxOptValue E hE Δ hΔ rMax hγ₀ hγ₁) s

/-- Order comparison between minimal and maximal optimal $Q$-values: if $r_{\min} \le r_{\max}$,
then $\underline{q}^* \le \overline{q}^*$. -/
theorem ndMinOptQValue_le_ndMaxOptQValue {rMin rMax : S → A → ℝ} (hr : rMin ≤ rMax)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ndMinOptQValue E hE Δ hΔ rMin hγ₀ hγ₁ ≤ ndMaxOptQValue E hE Δ hΔ rMax hγ₀ hγ₁ := by
  refine ndMinOptQValue_le_of_ndMinOptQBellmanOp_le E hE Δ hΔ rMin hγ₀ hγ₁ fun sa ↦ ?_
  calc
    ndMinOptQBellmanOp E hE Δ hΔ rMin γ (ndMaxOptQValue E hE Δ hΔ rMax hγ₀ hγ₁) sa
      = ndMinActionVal E Δ hΔ rMin γ
          (fun s' ↦ (E s').attach.sup' (hE s').attach
            (fun b ↦ ndMaxOptQValue E hE Δ hΔ rMax hγ₀ hγ₁ ⟨s', b⟩)) sa.1 sa.2 := rfl
    _ ≤ ndMaxActionVal E Δ hΔ rMax γ
          (fun s' ↦ (E s').attach.sup' (hE s').attach
            (fun b ↦ ndMaxOptQValue E hE Δ hΔ rMax hγ₀ hγ₁ ⟨s', b⟩)) sa.1 sa.2 :=
        ndMinActionVal_le_ndMaxActionVal E Δ hΔ hr hγ₀ _ sa.1 sa.2
    _ = ndMaxOptQValue E hE Δ hΔ rMax hγ₀ hγ₁ sa :=
        congr_fun (ndMaxOptQBellmanOp_ndMaxOptQValue E hE Δ hΔ rMax hγ₀ hγ₁) sa

/-- Monotonicity of `ndMaxOptValue` in the reward function $r$. -/
theorem ndMaxOptValue_mono_reward {r₁ r₂ : S → A → ℝ} (hr : r₁ ≤ r₂)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ndMaxOptValue E hE Δ hΔ r₁ hγ₀ hγ₁ ≤ ndMaxOptValue E hE Δ hΔ r₂ hγ₀ hγ₁ := by
  refine ndMaxOptValue_le_of_ndMaxOptBellmanOp_le E hE Δ hΔ r₁ hγ₀ hγ₁ fun s ↦ ?_
  calc
    ndMaxOptBellmanOp E hE Δ hΔ r₁ γ (ndMaxOptValue E hE Δ hΔ r₂ hγ₀ hγ₁) s
      ≤ ndMaxOptBellmanOp E hE Δ hΔ r₂ γ (ndMaxOptValue E hE Δ hΔ r₂ hγ₀ hγ₁) s :=
        Finset.sup'_mono_fun fun a _ ↦
          ndMaxActionVal_mono_reward E Δ hΔ hr γ _ s a
    _ = ndMaxOptValue E hE Δ hΔ r₂ hγ₀ hγ₁ s :=
        congr_fun (ndMaxOptBellmanOp_ndMaxOptValue E hE Δ hΔ r₂ hγ₀ hγ₁) s

/-- Monotonicity of `ndMinOptValue` in the reward function $r$. -/
theorem ndMinOptValue_mono_reward {r₁ r₂ : S → A → ℝ} (hr : r₁ ≤ r₂)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ndMinOptValue E hE Δ hΔ r₁ hγ₀ hγ₁ ≤ ndMinOptValue E hE Δ hΔ r₂ hγ₀ hγ₁ := by
  refine ndMinOptValue_le_of_ndMinOptBellmanOp_le E hE Δ hΔ r₁ hγ₀ hγ₁ fun s ↦ ?_
  calc
    ndMinOptBellmanOp E hE Δ hΔ r₁ γ (ndMinOptValue E hE Δ hΔ r₂ hγ₀ hγ₁) s
      ≤ ndMinOptBellmanOp E hE Δ hΔ r₂ γ (ndMinOptValue E hE Δ hΔ r₂ hγ₀ hγ₁) s :=
        Finset.sup'_mono_fun fun a _ ↦
          ndMinActionVal_mono_reward E Δ hΔ hr γ _ s a
    _ = ndMinOptValue E hE Δ hΔ r₂ hγ₀ hγ₁ s :=
        congr_fun (ndMinOptBellmanOp_ndMinOptValue E hE Δ hΔ r₂ hγ₀ hγ₁) s

/-- Global pathwise upper bound: for any admissible (possibly nonstationary) run $(s, a)$ on
finite state and action spaces, the discounted return from step $k$ is bounded above by
$\overline{v}^*(s_k)$. -/
theorem ndReturn_le_ndMaxOptValue [Finite A] (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {s : ℕ → S} {a : ℕ → A} (hrun : IsAdmissibleRun E Δ s a) (k : ℕ) :
    ndReturn r γ s a k ≤ ndMaxOptValue E hE Δ hΔ r hγ₀ hγ₁ (s k) := by
  let v := ndMaxOptValue E hE Δ hΔ r hγ₀ hγ₁
  have hstep : ∀ i : ℕ, r (s (k + i)) (a (k + i)) ≤ v (s (k + i)) - γ * v (s (k + i + 1)) := by
    intro i
    let act : {x : A // x ∈ E (s (k + i))} := ⟨a (k + i), (isAdmissibleRun_iff.mp hrun (k + i)).1⟩
    have hle : ndMaxActionVal E Δ hΔ r γ v (s (k + i)) act ≤ v (s (k + i)) := by
      have hfp := congr_fun (ndMaxOptBellmanOp_ndMaxOptValue E hE Δ hΔ r hγ₀ hγ₁) (s (k + i))
      exact (ndMaxActionVal_le_ndMaxOptBellmanOp E hE Δ hΔ r γ v (s (k + i)) act).trans_eq hfp
    have hsup : v (s (k + i + 1)) ≤
        (Δ (s (k + i)) act.val).sup' (hΔ (s (k + i)) act.val act.property) v :=
      Finset.le_sup' v (isAdmissibleRun_iff.mp hrun (k + i)).2
    have hmul : γ * v (s (k + i + 1)) ≤
        γ * (Δ (s (k + i)) act.val).sup' (hΔ (s (k + i)) act.val act.property) v :=
      mul_le_mul_of_nonneg_left hsup hγ₀
    rw [ndMaxActionVal_def] at hle
    linarith
  have hfin : ∀ N : ℕ,
      ∑ i ∈ Finset.range N, γ ^ i * r (s (k + i)) (a (k + i)) ≤
        v (s k) - γ ^ N * v (s (k + N)) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← Nat.add_assoc k N 1]
      have h1 : γ ^ N * r (s (k + N)) (a (k + N)) ≤
          γ ^ N * v (s (k + N)) - γ ^ (N + 1) * v (s (k + N + 1)) := by
        calc
          γ ^ N * r (s (k + N)) (a (k + N))
            ≤ γ ^ N * (v (s (k + N)) - γ * v (s (k + N + 1))) :=
              mul_le_mul_of_nonneg_left (hstep N) (pow_nonneg hγ₀ N)
          _ = γ ^ N * v (s (k + N)) - γ ^ (N + 1) * v (s (k + N + 1)) := by
              rw [pow_succ']; ring
      linarith
  have hγabs : |γ| < 1 := abs_lt.mpr ⟨by linarith, hγ₁⟩
  have hsum : Filter.Tendsto
      (fun N : ℕ ↦ ∑ i ∈ Finset.range N, γ ^ i * r (s (k + i)) (a (k + i)))
      Filter.atTop (𝓝 (ndReturn r γ s a k)) := by
    rw [ndReturn_def]
    exact (summable_ndReturn r hγabs s a k).hasSum.tendsto_sum_nat
  have hrem0 : Filter.Tendsto (fun N : ℕ ↦ γ ^ N * v (s (k + N))) Filter.atTop (𝓝 0) := by
    have hpow : Filter.Tendsto (fun N : ℕ ↦ γ ^ N * ‖v‖) Filter.atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const ‖v‖
    refine squeeze_zero_norm (fun N ↦ ?_) hpow
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ N)]
    exact mul_le_mul_of_nonneg_left
      (Real.norm_eq_abs (v (s (k + N))) ▸ norm_le_pi_norm v (s (k + N))) (pow_nonneg hγ₀ N)
  have hrhs : Filter.Tendsto (fun N : ℕ ↦ v (s k) - γ ^ N * v (s (k + N)))
      Filter.atTop (𝓝 (v (s k))) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hrem0
  exact le_of_tendsto_of_tendsto' hsum hrhs hfin

/-- Attainment of $\overline{v}^*$ along an admissible trajectory starting from any $s_0 \in S$. -/
theorem exists_ndReturn_eq_ndMaxOptValue (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (s₀ : S) :
    ∃ (s : ℕ → S) (a : ℕ → A), s 0 = s₀ ∧ IsAdmissibleRun E Δ s a ∧
      ∀ k : ℕ, ndReturn r γ s a k = ndMaxOptValue E hE Δ hΔ r hγ₀ hγ₁ (s k) := by
  let π := ndMaxGreedyPolicy E hE Δ hΔ r γ (ndMaxOptValue E hE Δ hΔ r hγ₀ hγ₁)
  obtain ⟨s, hs₀, hs_step, hret⟩ := exists_ndReturn_eq_ndMaxPolicyValue E Δ hΔ r hγ₀ hγ₁ π s₀
  refine ⟨s, fun t ↦ (π (s t)).val, hs₀, isAdmissibleRun_iff.mpr fun t ↦ ⟨(π
      (s t)).property, hs_step t⟩,
    fun k ↦ ?_⟩
  rw [hret k, ndMaxPolicyValue_ndMaxGreedyPolicy]

/-- Attainment of $\underline{v}^*$ along a worst-case trajectory of the minimax greedy policy
starting from any $s_0 \in S$. -/
theorem exists_ndReturn_eq_ndMinOptValue (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (s₀ : S) :
    ∃ (s : ℕ → S) (a : ℕ → A), s 0 = s₀ ∧ IsAdmissibleRun E Δ s a ∧
      ∀ k : ℕ, ndReturn r γ s a k = ndMinOptValue E hE Δ hΔ r hγ₀ hγ₁ (s k) := by
  let π := ndMinGreedyPolicy E hE Δ hΔ r γ (ndMinOptValue E hE Δ hΔ r hγ₀ hγ₁)
  obtain ⟨s, hs₀, hs_step, hret⟩ := exists_ndReturn_eq_ndMinPolicyValue E Δ hΔ r hγ₀ hγ₁ π s₀
  refine ⟨s, fun t ↦ (π (s t)).val, hs₀, isAdmissibleRun_iff.mpr fun t ↦ ⟨(π
      (s t)).property, hs_step t⟩,
    fun k ↦ ?_⟩
  rw [hret k, ndMinPolicyValue_ndMinGreedyPolicy]

/-- Worst-case trajectory lower bound for minimally greedy policies: any trajectory compatible
with a policy $\pi$ satisfying `IsNdMinGreedyPolicy` at $\underline{v}^*$ achieves discounted
return at least $\underline{v}^*(s_k)$. -/
theorem ndMinOptValue_le_ndReturn_of_isNdMinGreedyPolicy (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : ∀ s : S, {a : A // a ∈ E s}}
    (hπ : IsNdMinGreedyPolicy E hE Δ hΔ r γ (ndMinOptValue E hE Δ hΔ r hγ₀ hγ₁) π)
    {s : ℕ → S} (hs : ∀ t : ℕ, s (t + 1) ∈ Δ (s t) (π (s t)).val) (k : ℕ) :
    ndMinOptValue E hE Δ hΔ r hγ₀ hγ₁ (s k) ≤ ndReturn r γ s (fun t ↦ (π (s t)).val) k := by
  rw [← ndMinPolicyValue_eq_ndMinOptValue_of_isNdMinGreedyPolicy E hE Δ hΔ r hγ₀ hγ₁ hπ]
  exact ndMinPolicyValue_le_ndReturn E Δ hΔ r hγ₀ hγ₁ π hs k
end OptimalityAttainmentAndOrder

/-! ### Nontrivial Witnesses on `Fin 2` -/

section FinTwoWitnesses

private def finTwoDelta : Fin 2 → Fin 2 → Finset (Fin 2) :=
  fun _ a ↦ if a = 1 then Finset.univ else {0}

private lemma finTwoDelta_nonempty :
    ∀ s : Fin 2, ∀ a ∈ (fun _ : Fin 2 ↦ (Finset.univ : Finset (Fin 2))) s,
      (finTwoDelta s a).Nonempty := by
  intro _ a _
  fin_cases a <;> simp [finTwoDelta]

private def finTwoR : Fin 2 → Fin 2 → ℝ := fun _ a ↦ if a = 1 then 1 else 0

private def finTwoV : Fin 2 → ℝ := fun s ↦ if s = 1 then 2 else 0

private lemma finTwoV_sup' :
    (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty finTwoV = 2 := by
  refine le_antisymm (Finset.sup'_le _ _ fun y _ ↦ ?_)
    ((Finset.le_sup' finTwoV (Finset.mem_univ (1 : Fin 2))).trans_eq (by simp [finTwoV]))
  fin_cases y <;> norm_num [finTwoV]

private lemma finTwoV_inf' :
    (Finset.univ : Finset (Fin 2)).inf' Finset.univ_nonempty finTwoV = 0 := by
  refine le_antisymm
    ((Finset.inf'_le finTwoV (Finset.mem_univ (0 : Fin 2))).trans_eq (by simp [finTwoV]))
    (Finset.le_inf' _ _ fun y _ ↦ ?_)
  fin_cases y <;> norm_num [finTwoV]

/-- Nontrivial positive witness on `Fin 2` for `IsNdMaxGreedyPolicy` at $\gamma = 1/2$. -/
theorem exists_isNdMaxGreedyPolicy_fin_two :
    ∃ (E : Fin 2 → Finset (Fin 2)) (hE : ∀ s, (E s).Nonempty)
      (Δ : Fin 2 → Fin 2 → Finset (Fin 2)) (hΔ : ∀ s, ∀ a ∈ E s, (Δ s a).Nonempty)
      (r : Fin 2 → Fin 2 → ℝ) (v : Fin 2 → ℝ) (π : ∀ s : Fin 2, {a : Fin 2 // a ∈ E s}),
      IsNdMaxGreedyPolicy E hE Δ hΔ r (1 / 2) v π := by
  refine ⟨fun _ ↦ Finset.univ, fun _ ↦ Finset.univ_nonempty, finTwoDelta, finTwoDelta_nonempty,
    finTwoR, finTwoV, fun _ ↦ ⟨1, Finset.mem_univ 1⟩,
    (isNdMaxGreedyPolicy_iff_forall _ _ _ _ _).mpr fun s a ↦ ?_⟩
  rcases a with ⟨a, ha⟩
  fin_cases s <;> fin_cases a <;>
    simp [ndMaxActionVal_def, finTwoDelta, finTwoR, finTwoV, finTwoV_sup']

/-- Nontrivial negative witness on `Fin 2` violating `IsNdMaxGreedyPolicy` at $\gamma = 1/2$. -/
theorem exists_not_isNdMaxGreedyPolicy_fin_two :
    ∃ (E : Fin 2 → Finset (Fin 2)) (hE : ∀ s, (E s).Nonempty)
      (Δ : Fin 2 → Fin 2 → Finset (Fin 2)) (hΔ : ∀ s, ∀ a ∈ E s, (Δ s a).Nonempty)
      (r : Fin 2 → Fin 2 → ℝ) (v : Fin 2 → ℝ) (π : ∀ s : Fin 2, {a : Fin 2 // a ∈ E s}),
      ¬ IsNdMaxGreedyPolicy E hE Δ hΔ r (1 / 2) v π := by
  refine ⟨fun _ ↦ Finset.univ, fun _ ↦ Finset.univ_nonempty, finTwoDelta, finTwoDelta_nonempty,
    finTwoR, finTwoV, fun _ ↦ ⟨0, Finset.mem_univ 0⟩, fun h ↦ ?_⟩
  have hle := ((isNdMaxGreedyPolicy_iff_forall _ _ _ _ _).mp h) 0 ⟨1, Finset.mem_univ 1⟩
  simp [ndMaxActionVal_def, finTwoDelta, finTwoR, finTwoV, finTwoV_sup'] at hle
  norm_num at hle

/-- Nontrivial positive witness on `Fin 2` for `IsNdMinGreedyPolicy` at $\gamma = 1/2$. -/
theorem exists_isNdMinGreedyPolicy_fin_two :
    ∃ (E : Fin 2 → Finset (Fin 2)) (hE : ∀ s, (E s).Nonempty)
      (Δ : Fin 2 → Fin 2 → Finset (Fin 2)) (hΔ : ∀ s, ∀ a ∈ E s, (Δ s a).Nonempty)
      (r : Fin 2 → Fin 2 → ℝ) (v : Fin 2 → ℝ) (π : ∀ s : Fin 2, {a : Fin 2 // a ∈ E s}),
      IsNdMinGreedyPolicy E hE Δ hΔ r (1 / 2) v π := by
  refine ⟨fun _ ↦ Finset.univ, fun _ ↦ Finset.univ_nonempty, finTwoDelta, finTwoDelta_nonempty,
    finTwoR, finTwoV, fun _ ↦ ⟨1, Finset.mem_univ 1⟩,
    (isNdMinGreedyPolicy_iff_forall _ _ _ _ _).mpr fun s a ↦ ?_⟩
  rcases a with ⟨a, ha⟩
  fin_cases s <;> fin_cases a <;>
    simp [ndMinActionVal_def, finTwoDelta, finTwoR, finTwoV, finTwoV_inf']

/-- Nontrivial negative witness on `Fin 2` violating `IsNdMinGreedyPolicy` at $\gamma = 1/2$. -/
theorem exists_not_isNdMinGreedyPolicy_fin_two :
    ∃ (E : Fin 2 → Finset (Fin 2)) (hE : ∀ s, (E s).Nonempty)
      (Δ : Fin 2 → Fin 2 → Finset (Fin 2)) (hΔ : ∀ s, ∀ a ∈ E s, (Δ s a).Nonempty)
      (r : Fin 2 → Fin 2 → ℝ) (v : Fin 2 → ℝ) (π : ∀ s : Fin 2, {a : Fin 2 // a ∈ E s}),
      ¬ IsNdMinGreedyPolicy E hE Δ hΔ r (1 / 2) v π := by
  refine ⟨fun _ ↦ Finset.univ, fun _ ↦ Finset.univ_nonempty, finTwoDelta, finTwoDelta_nonempty,
    finTwoR, finTwoV, fun _ ↦ ⟨0, Finset.mem_univ 0⟩, fun h ↦ ?_⟩
  have hle := ((isNdMinGreedyPolicy_iff_forall _ _ _ _ _).mp h) 0 ⟨1, Finset.mem_univ 1⟩
  simp [ndMinActionVal_def, finTwoDelta, finTwoR, finTwoV, finTwoV_inf'] at hle
  norm_num at hle

/-- Nontrivial witness on `Fin 2` with state-dependent enabled actions and nondeterministic
transitions exhibiting strict separation $\underline{v}^*(s) < \overline{v}^*(s)$ at every
state $s$. -/
theorem exists_ndMinOptValue_lt_ndMaxOptValue_fin_two :
    ∃ (E : Fin 2 → Finset (Fin 2)) (hE : ∀ s, (E s).Nonempty)
      (Δ : Fin 2 → Fin 2 → Finset (Fin 2)) (hΔ : ∀ s, ∀ a ∈ E s, (Δ s a).Nonempty)
      (r : Fin 2 → Fin 2 → ℝ) (hγ₀ : (0 : ℝ) ≤ 1 / 2) (hγ₁ : (1 / 2 : ℝ) < 1),
      ∀ s : Fin 2,
        ndMinOptValue E hE Δ hΔ r hγ₀ hγ₁ s < ndMaxOptValue E hE Δ hΔ r hγ₀ hγ₁ s := by
  let E : Fin 2 → Finset (Fin 2) := fun s ↦ if s = 0 then Finset.univ else {0}
  have hE : ∀ s, (E s).Nonempty := fun s ↦ by fin_cases s <;> simp [E]
  let Δ : Fin 2 → Fin 2 → Finset (Fin 2) := fun s a ↦
    if s = 0 ∧ a = 0 then {0} else Finset.univ
  have hΔ : ∀ s, ∀ a ∈ E s, (Δ s a).Nonempty := fun s a _ ↦ by
    fin_cases s <;> fin_cases a <;> simp [Δ]
  let r : Fin 2 → Fin 2 → ℝ := fun s a ↦ if s = 1 then 2 else if a = 1 then 1 else 0
  have hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨E, hE, Δ, hΔ, r, hγ₀, hγ₁, fun s ↦ ?_⟩
  let vMax : Fin 2 → ℝ := fun x ↦ if x = 0 then 3 else 4
  have hsup : (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty vMax = 4 := by
    refine le_antisymm (Finset.sup'_le _ _ fun y _ ↦ ?_)
      ((Finset.le_sup' vMax (Finset.mem_univ (1 : Fin 2))).trans_eq (by simp [vMax]))
    fin_cases y <;> norm_num [vMax]
  have hvMax_fp : ndMaxOptBellmanOp E hE Δ hΔ r (1 / 2) vMax = vMax := by
    ext x
    fin_cases x
    · refine le_antisymm ?_ ?_
      · refine Finset.sup'_le (hE 0).attach _ fun ⟨a, ha⟩ _ ↦ ?_
        fin_cases a <;> simp [ndMaxActionVal_def, Δ, r, vMax, hsup] <;> norm_num
      · exact (Finset.le_sup' (fun a : {a : Fin 2 // a ∈ E 0} ↦
          ndMaxActionVal E Δ hΔ r (1 / 2) vMax 0 a)
          ((E 0).mem_attach ⟨1, by simp [E]⟩)).trans_eq'
          (by simp [ndMaxActionVal_def, Δ, r, vMax, hsup]; norm_num)
    · refine le_antisymm ?_ ?_
      · refine Finset.sup'_le (hE 1).attach _ fun ⟨a, ha⟩ _ ↦ ?_
        fin_cases a
        · simp [ndMaxActionVal_def, Δ, r, vMax, hsup]; norm_num
        · simp [E] at ha
      · exact (Finset.le_sup' (fun a : {a : Fin 2 // a ∈ E 1} ↦
          ndMaxActionVal E Δ hΔ r (1 / 2) vMax 1 a)
          ((E 1).mem_attach ⟨0, by simp [E]⟩)).trans_eq'
          (by simp [ndMaxActionVal_def, Δ, r, vMax, hsup]; norm_num)
  let vMin : Fin 2 → ℝ := fun x ↦ if x = 0 then 2 else 3
  have hinf : (Finset.univ : Finset (Fin 2)).inf' Finset.univ_nonempty vMin = 2 := by
    refine le_antisymm
      ((Finset.inf'_le vMin (Finset.mem_univ (0 : Fin 2))).trans_eq (by simp [vMin]))
      (Finset.le_inf' _ _ fun y _ ↦ ?_)
    fin_cases y <;> norm_num [vMin]
  have hvMin_fp : ndMinOptBellmanOp E hE Δ hΔ r (1 / 2) vMin = vMin := by
    ext x
    fin_cases x
    · refine le_antisymm ?_ ?_
      · refine Finset.sup'_le (hE 0).attach _ fun ⟨a, ha⟩ _ ↦ ?_
        fin_cases a
        · simp [ndMinActionVal_def, Δ, r, vMin]
        · simp [ndMinActionVal_def, Δ, r, vMin, hinf]; norm_num
      · exact (Finset.le_sup' (fun a : {a : Fin 2 // a ∈ E 0} ↦
          ndMinActionVal E Δ hΔ r (1 / 2) vMin 0 a)
          ((E 0).mem_attach ⟨1, by simp [E]⟩)).trans_eq'
          (by simp [ndMinActionVal_def, Δ, r, vMin, hinf]; norm_num)
    · refine le_antisymm ?_ ?_
      · refine Finset.sup'_le (hE 1).attach _ fun ⟨a, ha⟩ _ ↦ ?_
        fin_cases a
        · simp [ndMinActionVal_def, Δ, r, vMin, hinf]; norm_num
        · simp [E] at ha
      · exact (Finset.le_sup' (fun a : {a : Fin 2 // a ∈ E 1} ↦
          ndMinActionVal E Δ hΔ r (1 / 2) vMin 1 a)
          ((E 1).mem_attach ⟨0, by simp [E]⟩)).trans_eq'
          (by simp [ndMinActionVal_def, Δ, r, vMin, hinf]; norm_num)
  rw [← ndMaxOptValue_unique E hE Δ hΔ r hγ₀ hγ₁ hvMax_fp,
    ← ndMinOptValue_unique E hE Δ hΔ r hγ₀ hγ₁ hvMin_fp]
  fin_cases s <;> norm_num [vMin, vMax]
end FinTwoWitnesses

end PaperLib.ProbabilityTheory

end
end
