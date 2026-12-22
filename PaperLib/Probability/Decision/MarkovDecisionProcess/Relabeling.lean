module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Countable
public import PaperLib.Probability.Decision.MarkovDecisionProcess.VisibleSymmetry

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.ProbabilityMassFunction.Monad
import TauCeti.Probability.Process.MarkovChain

/-!
# Countable-State MDPs: Relabeling Equivalences and Policy-Invariant Reward Shaping

Structural invariance theory for countable-state infinite-horizon discounted Markov decision
processes (`ProbabilityTheory.CountableMDP`): same-transition-structure and policy-invariant reward
shaping predicates, state--action relabelings preserving joint state--reward transition
distributions, admissible-policy pullback and pushforward transport, trajectory-measure reward
invariance, optimal value and optimal policy preservation, compatibility bridges with
`ProbabilityTheory.CountableMDP.VisibleSymmetry`, and finite witnesses on `Bool` and `Fin 2`.

## Main declarations

- `ProbabilityTheory.CountableMDP.SameTransitionStructure`,
  `ProbabilityTheory.CountableMDP.IsPolicyInvariantShaping`: equality of admissible action sets and
  marginal state transition kernels, and policy-invariant reward shaping preserving the set of
  optimal stationary policies at discount factor $\gamma$.
- `ProbabilityTheory.CountableMDP.Relabeling`,
  `ProbabilityTheory.CountableMDP.Relabeling.refl`,
  `ProbabilityTheory.CountableMDP.Relabeling.symm`,
  `ProbabilityTheory.CountableMDP.Relabeling.trans`: bijective state--action relabelings
  preserving joint state--reward transition probability mass functions, together with extensionality
  and groupoid operations.
- `ProbabilityTheory.CountableMDP.Relabeling.relabelPullbackPolicy`,
  `ProbabilityTheory.CountableMDP.Relabeling.pullbackPolicy` (compatibility alias),
  `ProbabilityTheory.CountableMDP.Relabeling.pushforwardPolicy`: admissible-policy transport along
  a relabeling, mutually inverse on admissible policies and compatible with deterministic selectors.
- `ProbabilityTheory.CountableMDP.Relabeling.stateTrans_eq`,
  `ProbabilityTheory.CountableMDP.Relabeling.expectedReward_eq`,
  `ProbabilityTheory.CountableMDP.Relabeling.valueFn_pullbackPolicy`,
  `ProbabilityTheory.CountableMDP.Relabeling.valueFn_pushforwardPolicy`,
  `ProbabilityTheory.CountableMDP.Relabeling.optValueFn_eq_comp`,
  `ProbabilityTheory.CountableMDP.Relabeling.isOptimalPolicy_pullbackPolicy_iff`,
  `ProbabilityTheory.CountableMDP.Relabeling.isOptimalPolicy_pushforwardPolicy_iff`,
  `ProbabilityTheory.CountableMDP.Relabeling.optimalPolicyEquiv`: preservation of marginal
  transitions, expected immediate rewards, trajectory-measure value functions, optimal values, and
  optimal policy sets for $0 \le \gamma < 1$.
- `ProbabilityTheory.CountableMDP.Relabeling.ofDiscreteVisibleSymmetry`,
  `ProbabilityTheory.CountableMDP.Relabeling.relabelPullbackPolicy_ofDiscreteVisibleSymmetry_eq`,
  `ProbabilityTheory.CountableMDP.Relabeling.pullbackVisibleSymmetry`,
  `ProbabilityTheory.CountableMDP.Relabeling.quotientRelabeling`,
  `ProbabilityTheory.CountableMDP.Relabeling.relabelPullbackPolicy_visibleSymmetry_pullbackPolicy`:
  canonical relabeling induced by a discrete visible symmetry, identification of relabeling and
  visible-symmetry policy pullbacks on discrete symmetries, pullback of visible symmetries along
  relabelings, and functorial commutation with `VisibleSymmetry.pullbackPolicy`.
- `ProbabilityTheory.CountableMDP.exists_relabeling_optimalPolicyEquiv_witness`,
  `ProbabilityTheory.CountableMDP.exists_sameTransitionStructure_not_isPolicyInvariantShaping`:
  concrete positive relabeling witness between `Bool` and `Fin 2` and concrete negative witness
  showing reward negation preserves transition structure while failing policy-invariant shaping.

## References

* Tobias Joosten, Karl-Heinz Küfer, *Hidden Symmetries and Model Reduction in Markov Decision
  Processes: Explained and Applied to the Multi-period Newsvendor Problem*, arXiv:2209.10295
  (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

universe u v u' v' u'' v''

namespace ProbabilityTheory

namespace CountableMDP

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

section Shaping

variable {S : Type u} {A : Type v}

/-- Two countable-state MDPs on the same state and action types have the same transition
structure if they share identical admissible action sets and marginal state transition
probabilities. -/
def SameTransitionStructure (M M' : CountableMDP S A) : Prop :=
  (∀ s, M.admissible s = M'.admissible s) ∧
    ∀ (s : S) (a : A) (ha : a ∈ M.admissible s) (ha' : a ∈ M'.admissible s) (s' : S),
      M.stateTrans s a ha s' = M'.stateTrans s a ha' s'

/-- Definitional unfolding of `CountableMDP.SameTransitionStructure`. -/
lemma sameTransitionStructure_def (M M' : CountableMDP S A) :
    M.SameTransitionStructure M' =
      ((∀ s, M.admissible s = M'.admissible s) ∧
        ∀ (s : S) (a : A) (ha : a ∈ M.admissible s) (ha' : a ∈ M'.admissible s) (s' : S),
          M.stateTrans s a ha s' = M'.stateTrans s a ha' s') := by rfl

/-- Characterization of `CountableMDP.SameTransitionStructure`. -/
@[simp, grind =]
lemma sameTransitionStructure_iff {M M' : CountableMDP S A} :
    M.SameTransitionStructure M' ↔
      (∀ s, M.admissible s = M'.admissible s) ∧
        ∀ (s : S) (a : A) (ha : a ∈ M.admissible s) (ha' : a ∈ M'.admissible s) (s' : S),
          M.stateTrans s a ha s' = M'.stateTrans s a ha' s' := Iff.rfl

/-- Equal admissible action sets from `SameTransitionStructure`. -/
lemma SameTransitionStructure.admissible_eq {M M' : CountableMDP S A}
    (h : M.SameTransitionStructure M') (s : S) : M.admissible s = M'.admissible s := h.1 s

/-- Equal marginal state transition probabilities from `SameTransitionStructure`. -/
lemma SameTransitionStructure.stateTrans_eq {M M' : CountableMDP S A}
    (h : M.SameTransitionStructure M') (s : S) (a : A) (ha : a ∈ M.admissible s)
    (ha' : a ∈ M'.admissible s) (s' : S) :
    M.stateTrans s a ha s' = M'.stateTrans s a ha' s' := h.2 s a ha ha' s'

/-- MDPs with the same transition structure have the same admissible policies. -/
lemma SameTransitionStructure.isAdmissiblePolicy_iff {M M' : CountableMDP S A}
    (h : M.SameTransitionStructure M') {π : S → PMF A} :
    M.IsAdmissiblePolicy π ↔ M'.IsAdmissiblePolicy π := by
  simp only [CountableMDP.isAdmissiblePolicy_iff, h.admissible_eq]

/-- Reflexivity of `SameTransitionStructure`. -/
lemma SameTransitionStructure.refl (M : CountableMDP S A) : M.SameTransitionStructure M :=
  ⟨fun _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩

/-- Symmetry of `SameTransitionStructure`. -/
lemma SameTransitionStructure.symm {M M' : CountableMDP S A}
    (h : M.SameTransitionStructure M') : M'.SameTransitionStructure M :=
  ⟨fun s ↦ (h.1 s).symm, fun s a ha' ha s' ↦ (h.2 s a ha ha' s').symm⟩

/-- Transitivity of `SameTransitionStructure`. -/
lemma SameTransitionStructure.trans {M M' M'' : CountableMDP S A}
    (h₁ : M.SameTransitionStructure M') (h₂ : M'.SameTransitionStructure M'') :
    M.SameTransitionStructure M'' := by
  refine ⟨fun s ↦ (h₁.1 s).trans (h₂.1 s), fun s a ha ha'' s' ↦ ?_⟩
  have ha' : a ∈ M'.admissible s := h₁.1 s ▸ ha
  exact (h₁.2 s a ha ha' s').trans (h₂.2 s a ha' ha'' s')

/-- Two countable-state MDPs `M` and `M'` are related by policy-invariant reward shaping at
discount factor `γ` if they have the same transition structure and identical sets of optimal
stationary policies at discount `γ`. -/
def IsPolicyInvariantShaping (γ : ℝ) (M M' : CountableMDP S A) : Prop :=
  M.SameTransitionStructure M' ∧
    ∀ π : S → PMF A, M.IsOptimalPolicy γ π ↔ M'.IsOptimalPolicy γ π

/-- Definitional unfolding of `CountableMDP.IsPolicyInvariantShaping`. -/
lemma isPolicyInvariantShaping_def (γ : ℝ) (M M' : CountableMDP S A) :
    M.IsPolicyInvariantShaping γ M' =
      (M.SameTransitionStructure M' ∧
        ∀ π : S → PMF A, M.IsOptimalPolicy γ π ↔ M'.IsOptimalPolicy γ π) := by rfl

/-- Characterization of `CountableMDP.IsPolicyInvariantShaping`. -/
@[simp, grind =]
lemma isPolicyInvariantShaping_iff {γ : ℝ} {M M' : CountableMDP S A} :
    M.IsPolicyInvariantShaping γ M' ↔
      M.SameTransitionStructure M' ∧
        ∀ π : S → PMF A, M.IsOptimalPolicy γ π ↔ M'.IsOptimalPolicy γ π := Iff.rfl

/-- Underlying `SameTransitionStructure` relation from `IsPolicyInvariantShaping`. -/
lemma IsPolicyInvariantShaping.sameTransitionStructure {γ : ℝ} {M M' : CountableMDP S A}
    (h : M.IsPolicyInvariantShaping γ M') : M.SameTransitionStructure M' := h.1

/-- Equivalence of optimal policy predicates under `IsPolicyInvariantShaping`. -/
lemma IsPolicyInvariantShaping.isOptimalPolicy_iff {γ : ℝ} {M M' : CountableMDP S A}
    (h : M.IsPolicyInvariantShaping γ M') (π : S → PMF A) :
    M.IsOptimalPolicy γ π ↔ M'.IsOptimalPolicy γ π := h.2 π

/-- Equality of optimal policy sets under `IsPolicyInvariantShaping`. -/
lemma IsPolicyInvariantShaping.optimalPolicies_eq {γ : ℝ} {M M' : CountableMDP S A}
    (h : M.IsPolicyInvariantShaping γ M') :
    {π : S → PMF A | M.IsOptimalPolicy γ π} = {π : S → PMF A | M'.IsOptimalPolicy γ π} :=
  Set.ext h.isOptimalPolicy_iff

/-- Reflexivity of `IsPolicyInvariantShaping`. -/
lemma IsPolicyInvariantShaping.refl (γ : ℝ) (M : CountableMDP S A) :
    M.IsPolicyInvariantShaping γ M := ⟨SameTransitionStructure.refl M, fun _ ↦ Iff.rfl⟩

/-- Symmetry of `IsPolicyInvariantShaping`. -/
lemma IsPolicyInvariantShaping.symm {γ : ℝ} {M M' : CountableMDP S A}
    (h : M.IsPolicyInvariantShaping γ M') : M'.IsPolicyInvariantShaping γ M :=
  ⟨h.1.symm, fun π ↦ (h.2 π).symm⟩

/-- Transitivity of `IsPolicyInvariantShaping`. -/
lemma IsPolicyInvariantShaping.trans {γ : ℝ} {M M' M'' : CountableMDP S A}
    (h₁ : M.IsPolicyInvariantShaping γ M') (h₂ : M'.IsPolicyInvariantShaping γ M'') :
    M.IsPolicyInvariantShaping γ M'' := ⟨h₁.1.trans h₂.1, fun π ↦ (h₁.2 π).trans (h₂.2 π)⟩

end Shaping

section RelabelingDef

variable {S : Type u} {A : Type v} {S' : Type u'} {A' : Type v'}

/-- A relabeling from a countable-state MDP `M` to `M'` consists of a state bijection
`stateEquiv : S ≃ S'` and statewise bijections `actionEquiv` between admissible action fibers
that preserve all joint next-state and scalar-reward transition probability mass functions. -/
structure Relabeling (M : CountableMDP S A) (M' : CountableMDP S' A') where
  /-- Bijection between the state spaces `S` and `S'`. -/
  stateEquiv : S ≃ S'
  /-- Statewise bijection between admissible action fibers. -/
  actionEquiv :
    ∀ s : S, {a : A // a ∈ M.admissible s} ≃ {a' : A' // a' ∈ M'.admissible (stateEquiv s)}
  /-- Preservation of joint next-state and reward transition probabilities. -/
  dyn_eq :
    ∀ (s : S) (a : A) (ha : a ∈ M.admissible s) (s' : S) (r : ℝ),
      M.dyn s a ha (s', r) =
        M'.dyn (stateEquiv s) (actionEquiv s ⟨a, ha⟩).val (actionEquiv s ⟨a, ha⟩).property
          (stateEquiv s', r)

private lemma dyn_congr {M : CountableMDP S A} {s₁ s₂ : S} (hs : s₁ = s₂)
    {a₁ a₂ : A} (ha_eq : a₁ = a₂) (ha₁ : a₁ ∈ M.admissible s₁) (ha₂ : a₂ ∈ M.admissible s₂)
    {p₁ p₂ : S × ℝ} (hp : p₁ = p₂) : M.dyn s₁ a₁ ha₁ p₁ = M.dyn s₂ a₂ ha₂ p₂ := by
  subst hs ha_eq hp; rfl

/-- Extensionality for `CountableMDP.Relabeling` via equality of state bijections and underlying
action maps. -/
@[ext]
theorem Relabeling.ext {M : CountableMDP S A} {M' : CountableMDP S' A'} {h₁ h₂ : Relabeling M M'}
    (h_state : h₁.stateEquiv = h₂.stateEquiv)
    (h_action : ∀ (s : S) (a : {a : A // a ∈ M.admissible s}),
      (h₁.actionEquiv s a).val = (h₂.actionEquiv s a).val) : h₁ = h₂ := by
  cases h₁ with | mk s₁ a₁ d₁ =>
  cases h₂ with | mk s₂ a₂ d₂ =>
  dsimp only at h_state h_action; subst h_state
  have ha : a₁ = a₂ := funext fun s ↦ Equiv.ext fun x ↦ Subtype.ext (h_action s x)
  subst ha; rfl

/-- Identity relabeling on `M`. -/
def Relabeling.refl (M : CountableMDP S A) : Relabeling M M where
  stateEquiv := Equiv.refl S
  actionEquiv _ := Equiv.refl _
  dyn_eq _ _ _ _ _ := rfl

/-- State equivalence of the identity relabeling. -/
@[simp, grind =]
lemma Relabeling.refl_stateEquiv (M : CountableMDP S A) :
    (Relabeling.refl M).stateEquiv = Equiv.refl S := by rfl

/-- Inverse relabeling `M' → M` associated with `h : Relabeling M M'`. -/
def Relabeling.symm {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : Relabeling M M') : Relabeling M' M where
  stateEquiv := h.stateEquiv.symm
  actionEquiv s' :=
    (Equiv.subtypeEquivRight fun a' ↦ by rw [h.stateEquiv.apply_symm_apply s']).trans
      (h.actionEquiv (h.stateEquiv.symm s')).symm
  dyn_eq s' a' ha' t' r := by
    let e := h.actionEquiv (h.stateEquiv.symm s')
    have ha'_eq : a' ∈ M'.admissible (h.stateEquiv (h.stateEquiv.symm s')) := by
      rw [h.stateEquiv.apply_symm_apply s']; exact ha'
    let x := e.symm ⟨a', ha'_eq⟩
    have hact_val : (e ⟨x.val, x.property⟩).val = a' :=
      congrArg Subtype.val (e.apply_symm_apply ⟨a', ha'_eq⟩)
    calc
      M'.dyn s' a' ha' (t', r)
        = M'.dyn (h.stateEquiv (h.stateEquiv.symm s')) (e ⟨x.val, x.property⟩).val
            (e ⟨x.val, x.property⟩).property
            (h.stateEquiv (h.stateEquiv.symm t'), r) :=
          dyn_congr (h.stateEquiv.apply_symm_apply s').symm hact_val.symm ha'
              (e ⟨x.val, x.property⟩).property
            (Prod.ext (h.stateEquiv.apply_symm_apply t').symm rfl)
      _ = M.dyn (h.stateEquiv.symm s') x.val x.property (h.stateEquiv.symm t', r) :=
          (h.dyn_eq (h.stateEquiv.symm s') x.val x.property (h.stateEquiv.symm t') r).symm
      _ = M.dyn (h.stateEquiv.symm s')
            (((Equiv.subtypeEquivRight fun b ↦ by
              rw [h.stateEquiv.apply_symm_apply s']).trans e.symm) ⟨a', ha'⟩).val
            _ (h.stateEquiv.symm t', r) := dyn_congr rfl rfl x.property _ rfl

/-- State equivalence of `h.symm`. -/
@[simp, grind =]
lemma Relabeling.symm_stateEquiv {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : Relabeling M M') : h.symm.stateEquiv = h.stateEquiv.symm := by rfl

/-- Value of `(h.symm.actionEquiv s' a').1` in terms of `h.actionEquiv`. -/
lemma Relabeling.symm_actionEquiv_val {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : Relabeling M M') (s' : S') (a' : {a' : A' // a' ∈ M'.admissible s'}) :
    (h.symm.actionEquiv s' a').val =
      ((h.actionEquiv (h.stateEquiv.symm s')).symm
        ⟨a'.val, by rw [h.stateEquiv.apply_symm_apply s']; exact a'.property⟩).val := by rfl

/-- Double inversion of a relabeling recovers the original relabeling. -/
@[simp, grind =]
lemma Relabeling.symm_symm {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : Relabeling M M') : h.symm.symm = h := by
  ext s a
  · rfl
  · have hs : h.stateEquiv.symm (h.stateEquiv s) = s := h.stateEquiv.symm_apply_apply s
    have hsub :
        ∀ {s₁ s₂ : S} (heq : s₁ = s₂) {x₁ : {b : A // b ∈ M.admissible s₁}}
          {x₂ : {b : A // b ∈ M.admissible s₂}},
          x₁.val = x₂.val → (h.actionEquiv s₁ x₁).val = (h.actionEquiv s₂ x₂).val := by
      rintro _ _ rfl ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hval; dsimp only at hval; subst hval; rfl
    change ((h.symm.actionEquiv (h.stateEquiv s)).symm ⟨a.val, _⟩).val = (h.actionEquiv s a).val
    dsimp only [Relabeling.symm, Equiv.symm_trans_apply, Equiv.symm_symm]
    change (h.actionEquiv (h.stateEquiv.symm (h.stateEquiv s)) ⟨a.val, _⟩).val =
      (h.actionEquiv s a).val
    exact hsub hs rfl

/-- Composition of relabelings `M → M'` and `M' → M''`. -/
def Relabeling.trans {S'' : Type u''} {A'' : Type v''}
    {M : CountableMDP S A} {M' : CountableMDP S' A'} {M'' : CountableMDP S'' A''}
    (h₁ : Relabeling M M') (h₂ : Relabeling M' M'') : Relabeling M M'' where
  stateEquiv := h₁.stateEquiv.trans h₂.stateEquiv
  actionEquiv s := (h₁.actionEquiv s).trans (h₂.actionEquiv (h₁.stateEquiv s))
  dyn_eq s a ha s' r :=
    (h₁.dyn_eq s a ha s' r).trans (h₂.dyn_eq (h₁.stateEquiv s) _ _ (h₁.stateEquiv s') r)

/-- Marginal state transition probabilities are preserved along a relabeling. -/
lemma Relabeling.stateTrans_eq {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : Relabeling M M') (s : S) (a : A) (ha : a ∈ M.admissible s) (s' : S) :
    M.stateTrans s a ha s' =
      M'.stateTrans (h.stateEquiv s) (h.actionEquiv s ⟨a, ha⟩).val
        (h.actionEquiv s ⟨a, ha⟩).property (h.stateEquiv s') := by
  rw [M.stateTrans_eq_tsum, M'.stateTrans_eq_tsum]
  exact tsum_congr fun r ↦ h.dyn_eq s a ha s' r ▸ rfl

/-- Expected immediate rewards are preserved along a relabeling. -/
lemma Relabeling.expectedReward_eq {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : Relabeling M M') (s : S) (a : A) (ha : a ∈ M.admissible s) :
    M.expectedReward s a ha =
      M'.expectedReward (h.stateEquiv s) (h.actionEquiv s ⟨a, ha⟩).val
        (h.actionEquiv s ⟨a, ha⟩).property := by
  rw [M.expectedReward_def, M'.expectedReward_def]
  let e : S × ℝ ≃ S' × ℝ := Equiv.prodCongr h.stateEquiv (Equiv.refl ℝ)
  have hterm : ∀ p : S × ℝ,
      p.2 * (M.dyn s a ha p).toReal =
        (e p).2 * (M'.dyn (h.stateEquiv s) (h.actionEquiv s ⟨a, ha⟩).val
          (h.actionEquiv s ⟨a, ha⟩).property (e p)).toReal := fun ⟨s', r⟩ ↦ by
    simp only [e, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, h.dyn_eq s a ha s' r]
  simp_rw [hterm]
  exact e.tsum_eq fun q ↦
    q.2 * (M'.dyn (h.stateEquiv s) (h.actionEquiv s ⟨a, ha⟩).val
      (h.actionEquiv s ⟨a, ha⟩).property q).toReal

end RelabelingDef

section PolicyTransport

variable {S : Type u} {A : Type v} {S' : Type u'} {A' : Type v'}
variable {M : CountableMDP S A} {M' : CountableMDP S' A'}

/-- Pull back a stationary policy `π' : S' → PMF A'` along `h : Relabeling M M'` to a stationary
policy on `M`, sending any zero-mass non-admissible branches to a chosen admissible action of
`M`. Unlike `VisibleSymmetry.pullbackPolicy`, which lifts policies from a quotient MDP by
uniformly averaging over action-identification fibers, this transports policies bijectively across
a state--action relabeling. -/
def Relabeling.relabelPullbackPolicy (h : Relabeling M M') (π' : S' → PMF A') (s : S) : PMF A :=
  (π' (h.stateEquiv s)).bind fun a' ↦
    @dite (PMF A) (a' ∈ M'.admissible (h.stateEquiv s)) (Classical.propDecidable _)
      (fun ha' ↦ PMF.pure ((h.actionEquiv s).symm ⟨a', ha'⟩).val)
      (fun _ ↦ PMF.pure (M.admissible_nonempty s).choose)

/-- Definitional unfolding of `CountableMDP.Relabeling.relabelPullbackPolicy`. -/
lemma Relabeling.relabelPullbackPolicy_def (h : Relabeling M M') (π' : S' → PMF A') (s : S) :
    h.relabelPullbackPolicy π' s =
      (π' (h.stateEquiv s)).bind fun a' ↦
        @dite (PMF A) (a' ∈ M'.admissible (h.stateEquiv s)) (Classical.propDecidable _)
          (fun ha' ↦ PMF.pure ((h.actionEquiv s).symm ⟨a', ha'⟩).val)
          (fun _ ↦ PMF.pure (M.admissible_nonempty s).choose) := by rfl

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `CountableMDP.Relabeling.relabelPullbackPolicy`. -/
abbrev Relabeling.pullbackPolicy (h : Relabeling M M') (π' : S' → PMF A') (s : S) : PMF A :=
  h.relabelPullbackPolicy π' s

/-- Definitional unfolding of `CountableMDP.Relabeling.pullbackPolicy`. -/
lemma Relabeling.pullbackPolicy_def (h : Relabeling M M') (π' : S' → PMF A') (s : S) :
    h.pullbackPolicy π' s =
      (π' (h.stateEquiv s)).bind fun a' ↦
        @dite (PMF A) (a' ∈ M'.admissible (h.stateEquiv s)) (Classical.propDecidable _)
          (fun ha' ↦ PMF.pure ((h.actionEquiv s).symm ⟨a', ha'⟩).val)
          (fun _ ↦ PMF.pure (M.admissible_nonempty s).choose) := by rfl

/-- Push forward a stationary policy `π : S → PMF A` along `h : Relabeling M M'` by pulling it
back along `h.symm`. -/
def Relabeling.pushforwardPolicy (h : Relabeling M M') (π : S → PMF A) : S' → PMF A' :=
  h.symm.pullbackPolicy π

/-- Definitional unfolding of `CountableMDP.Relabeling.pushforwardPolicy`. -/
lemma Relabeling.pushforwardPolicy_def (h : Relabeling M M') (π : S → PMF A) :
    h.pushforwardPolicy π = h.symm.pullbackPolicy π := by rfl

/-- Every pulled-back policy `h.pullbackPolicy π'` is admissible for `M`. -/
lemma Relabeling.isAdmissiblePolicy_pullbackPolicy (h : Relabeling M M') (π' : S' → PMF A') :
    M.IsAdmissiblePolicy (h.pullbackPolicy π') := by
  rw [CountableMDP.isAdmissiblePolicy_iff]
  intro s a ha_nz
  have hmem : a ∈ (h.pullbackPolicy π' s).support := (PMF.mem_support_iff _ _).mpr ha_nz
  rw [h.pullbackPolicy_def, PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨a', _, ha_branch⟩
  by_cases ha' : a' ∈ M'.admissible (h.stateEquiv s)
  · rw [dite_eq_left ha', PMF.mem_support_pure_iff] at ha_branch
    rw [ha_branch]; exact ((h.actionEquiv s).symm ⟨a', ha'⟩).property
  · rw [dite_eq_right ha', PMF.mem_support_pure_iff] at ha_branch
    rw [ha_branch]; exact (M.admissible_nonempty s).choose_spec

/-- Every pushed-forward policy `h.pushforwardPolicy π` is admissible for `M'`. -/
lemma Relabeling.isAdmissiblePolicy_pushforwardPolicy (h : Relabeling M M') (π : S → PMF A) :
    M'.IsAdmissiblePolicy (h.pushforwardPolicy π) :=
  h.symm.isAdmissiblePolicy_pullbackPolicy π

/-- Pointwise evaluation of `h.pullbackPolicy π'` on an admissible policy `π'` at an admissible
action `a ∈ M.admissible s`. -/
lemma Relabeling.pullbackPolicy_apply_of_isAdmissible (h : Relabeling M M')
    {π' : S' → PMF A'} (hπ' : M'.IsAdmissiblePolicy π') {s : S} {a : A}
    (ha : a ∈ M.admissible s) :
    h.pullbackPolicy π' s a = π' (h.stateEquiv s) (h.actionEquiv s ⟨a, ha⟩).val := by
  classical
  rw [h.pullbackPolicy_def, PMF.bind_apply]
  let a'₀ : A' := (h.actionEquiv s ⟨a, ha⟩).val
  rw [tsum_eq_single a'₀]
  · rw [dite_eq_left (h.actionEquiv s ⟨a, ha⟩).property]
    have hsymm : ((h.actionEquiv s).symm ⟨a'₀, (h.actionEquiv s ⟨a, ha⟩).property⟩).val = a :=
      congrArg Subtype.val ((h.actionEquiv s).symm_apply_apply ⟨a, ha⟩)
    rw [hsymm, PMF.pure_apply_self, mul_one]
  · intro a' hne
    by_cases ha' : a' ∈ M'.admissible (h.stateEquiv s)
    · rw [dite_eq_left ha', PMF.pure_apply]
      have hne_val : a ≠ ((h.actionEquiv s).symm ⟨a', ha'⟩).val := fun heq ↦ hne <| by
        have hsub : (⟨a, ha⟩ : {x : A // x ∈ M.admissible s}) =
            (h.actionEquiv s).symm ⟨a', ha'⟩ := Subtype.ext heq
        exact congrArg Subtype.val ((h.actionEquiv s).eq_symm_apply.mp hsub).symm
      simp [hne_val]
    · simp [hπ'.apply_eq_zero ha']

/-- Pointwise evaluation of `h.pushforwardPolicy π` on an admissible policy `π` at an admissible
action `a' ∈ M'.admissible s'`. -/
lemma Relabeling.pushforwardPolicy_apply_of_isAdmissible (h : Relabeling M M')
    {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π) {s' : S'} {a' : A'}
    (ha' : a' ∈ M'.admissible s') :
    h.pushforwardPolicy π s' a' = π (h.symm.stateEquiv s') (h.symm.actionEquiv s' ⟨a', ha'⟩).val :=
  h.symm.pullbackPolicy_apply_of_isAdmissible hπ ha'

/-- Pulling back an admissible deterministic policy yields the transported deterministic policy. -/
lemma Relabeling.pullbackPolicy_deterministicPolicy (h : Relabeling M M') {d' : S' → A'}
    (hd' : ∀ s', d' s' ∈ M'.admissible s') :
    h.pullbackPolicy (deterministicPolicy d') =
      deterministicPolicy
        (fun s ↦ ((h.actionEquiv s).symm ⟨d' (h.stateEquiv s), hd' (h.stateEquiv s)⟩).val) := by
  ext s a
  rw [h.pullbackPolicy_def, deterministicPolicy_apply, PMF.pure_bind,
    dite_eq_left (hd' (h.stateEquiv s)), deterministicPolicy_apply]

/-- Pushing forward a pulled-back admissible policy recovers the original policy. -/
lemma Relabeling.pushforwardPolicy_pullbackPolicy (h : Relabeling M M') {π' : S' → PMF A'}
    (hπ' : M'.IsAdmissiblePolicy π') :
    h.pushforwardPolicy (h.pullbackPolicy π') = π' := by
  ext s' a'
  by_cases ha' : a' ∈ M'.admissible s'
  · rw [h.pushforwardPolicy_apply_of_isAdmissible (h.isAdmissiblePolicy_pullbackPolicy π') ha']
    have ha : (h.symm.actionEquiv s' ⟨a', ha'⟩).val ∈ M.admissible (h.symm.stateEquiv s') :=
      (h.symm.actionEquiv s' ⟨a', ha'⟩).property
    rw [h.pullbackPolicy_apply_of_isAdmissible hπ' ha]
    have hs : h.stateEquiv (h.symm.stateEquiv s') = s' := h.stateEquiv.apply_symm_apply s'
    let e := h.actionEquiv (h.stateEquiv.symm s')
    have ha'_eq : a' ∈ M'.admissible (h.stateEquiv (h.stateEquiv.symm s')) := by
      rw [h.stateEquiv.apply_symm_apply s']; exact ha'
    have ha_back :
        (h.actionEquiv (h.symm.stateEquiv s') ⟨(h.symm.actionEquiv s' ⟨a', ha'⟩).val, ha⟩).val =
          a' := by
      have hact :
          (⟨(h.symm.actionEquiv s' ⟨a', ha'⟩).val, ha⟩ :
            {x : A // x ∈ M.admissible (h.stateEquiv.symm s')}) =
            e.symm ⟨a', ha'_eq⟩ := Subtype.ext rfl
      change (e ⟨(h.symm.actionEquiv s' ⟨a', ha'⟩).val, ha⟩).val = a'
      rw [hact, e.apply_symm_apply]
    exact congrArg₂ (fun s₁ a₁ ↦ π' s₁ a₁) hs ha_back
  · rw [(h.isAdmissiblePolicy_pushforwardPolicy (h.pullbackPolicy π')).apply_eq_zero ha',
      hπ'.apply_eq_zero ha']

/-- Pulling back a pushed-forward admissible policy recovers the original policy. -/
lemma Relabeling.pullbackPolicy_pushforwardPolicy (h : Relabeling M M') {π : S → PMF A}
    (hπ : M.IsAdmissiblePolicy π) :
    h.pullbackPolicy (h.pushforwardPolicy π) = π := by
  have hback : h.symm.pushforwardPolicy (h.symm.pullbackPolicy π) = π :=
    h.symm.pushforwardPolicy_pullbackPolicy hπ
  rwa [h.symm.pushforwardPolicy_def, h.symm_symm, ← h.pushforwardPolicy_def] at hback

end PolicyTransport

section Invariance

variable {S : Type u} {A : Type v} {S' : Type u'} {A' : Type v'}
variable {M : CountableMDP S A} {M' : CountableMDP S' A'}

private lemma policyStepPMF_map_pullbackPolicy (h : Relabeling M M')
    {π' : S' → PMF A'} (hπ' : M'.IsAdmissiblePolicy π') (s : S) :
    (M.policyStepPMF (h.pullbackPolicy π') s).map (Prod.map h.stateEquiv id) =
      M'.policyStepPMF π' (h.stateEquiv s) := by
  classical
  ext ⟨s'', r⟩
  rw [PMF.map_apply, tsum_eq_single (h.stateEquiv.symm s'', r)]
  · have hpair : (s'', r) = Prod.map h.stateEquiv id (h.stateEquiv.symm s'', r) := by
      simp [Prod.map]
    split_ifs
    rw [M.policyStepPMF_apply_of_isAdmissible (h.isAdmissiblePolicy_pullbackPolicy π') s
        (h.stateEquiv.symm s'') r,
      M'.policyStepPMF_apply_of_isAdmissible hπ' (h.stateEquiv s) s'' r]
    refine Finset.sum_equiv (h.actionEquiv s) (by simp) fun ⟨a, ha⟩ _ ↦ ?_
    rw [h.pullbackPolicy_apply_of_isAdmissible hπ' ha,
      h.dyn_eq s a ha (h.stateEquiv.symm s'') r, h.stateEquiv.apply_symm_apply s'']
  · rintro ⟨s₁, r₁⟩ hne
    have hif : (s'', r) ≠ Prod.map h.stateEquiv id (s₁, r₁) := fun heq ↦ hne <| by
      rcases Prod.ext_iff.mp heq with ⟨hs₁, hr₁⟩
      dsimp only [Prod.map, id_eq] at hs₁ hr₁
      exact Prod.ext (h.stateEquiv.symm_apply_eq.mpr hs₁).symm hr₁.symm
    rw [ite_eq_right hif]

private lemma stepKernel_pow_map_pullbackPolicy (h : Relabeling M M')
    {π' : S' → PMF A'} (hπ' : M'.IsAdmissiblePolicy π') :
    ∀ (n : ℕ) (s : S) (r : ℝ),
      @Measure.map (S × ℝ) (S' × ℝ) (stateRewardMeasurableSpace S)
          (stateRewardMeasurableSpace S') (Prod.map h.stateEquiv id)
          (((M.stepKernel (h.pullbackPolicy π')) ^ n) (s, r)) =
        ((M'.stepKernel π') ^ n) (h.stateEquiv s, r)
  | 0, s, r => by
    let mS : MeasurableSpace S := discreteSpace S
    let mS' : MeasurableSpace S' := discreteSpace S'
    let mSR : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
    let mSR' : MeasurableSpace (S' × ℝ) := stateRewardMeasurableSpace S'
    have hf : Measurable (Prod.map h.stateEquiv (id : ℝ → ℝ)) :=
      measurable_from_top.prodMap measurable_id
    rw [pow_zero, pow_zero]
    change Measure.map (Prod.map h.stateEquiv id) (Kernel.id (s, r)) =
      Kernel.id (h.stateEquiv s, r)
    rw [Kernel.id_apply, Kernel.id_apply]
    exact Measure.map_dirac' hf (s, r)
  | n + 1, s, r => by
    let mS : MeasurableSpace S := discreteSpace S
    let mS' : MeasurableSpace S' := discreteSpace S'
    let mSR : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
    let mSR' : MeasurableSpace (S' × ℝ) := stateRewardMeasurableSpace S'
    have hf : Measurable (Prod.map h.stateEquiv (id : ℝ → ℝ)) :=
      measurable_from_top.prodMap measurable_id
    rw [Kernel.pow_add, Kernel.pow_add, pow_one, pow_one, Kernel.comp_apply, Kernel.comp_apply,
      M.stepKernel_apply, M'.stepKernel_apply,
      Measure.map_bind ((M.stepKernel (h.pullbackPolicy π')) ^ n).measurable.aemeasurable
        hf.aemeasurable]
    have hih :
        (fun sr : S × ℝ ↦
          Measure.map (Prod.map h.stateEquiv id)
            (((M.stepKernel (h.pullbackPolicy π')) ^ n) sr)) =
          fun sr : S × ℝ ↦ ((M'.stepKernel π') ^ n) (Prod.map h.stateEquiv id sr) := by
      ext1 ⟨s₁, r₁⟩; exact stepKernel_pow_map_pullbackPolicy h hπ' n s₁ r₁
    rw [hih, ← Measure.bind_map hf.aemeasurable ((M'.stepKernel π') ^ n).measurable.aemeasurable,
      PMF.toMeasure_map (M.policyStepPMF (h.pullbackPolicy π') s) (f := Prod.map h.stateEquiv id)
        hf,
      policyStepPMF_map_pullbackPolicy h hπ' s]

private lemma trajMeasure_map_rewardAt_pullbackPolicy (h : Relabeling M M')
    {π' : S' → PMF A'} (hπ' : M'.IsAdmissiblePolicy π') (k : ℕ) (s : S) :
    @Measure.map (ℕ → S × ℝ) ℝ (trajMeasurableSpace S) inferInstance
        (fun ω ↦ (ω (k + 1)).2) (M.trajMeasure (h.pullbackPolicy π') s) =
      @Measure.map (ℕ → S' × ℝ) ℝ (trajMeasurableSpace S') inferInstance
        (fun ω' ↦ (ω' (k + 1)).2) (M'.trajMeasure π' (h.stateEquiv s)) := by
  let mS : MeasurableSpace S := discreteSpace S
  let mS' : MeasurableSpace S' := discreteSpace S'
  let mSR : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
  let mSR' : MeasurableSpace (S' × ℝ) := stateRewardMeasurableSpace S'
  let mT : MeasurableSpace (ℕ → S × ℝ) := trajMeasurableSpace S
  let mT' : MeasurableSpace (ℕ → S' × ℝ) := trajMeasurableSpace S'
  let : IsMarkovKernel (M.stepKernel (h.pullbackPolicy π')) :=
    M.isMarkovKernel_stepKernel (h.pullbackPolicy π')
  let : IsMarkovKernel (M'.stepKernel π') := M'.isMarkovKernel_stepKernel π'
  have hf : Measurable (Prod.map h.stateEquiv (id : ℝ → ℝ)) :=
    measurable_from_top.prodMap measurable_id
  have hev : Measurable (fun ω : ℕ → S × ℝ ↦ ω (k + 1)) := measurable_pi_apply (k + 1)
  have hev' : Measurable (fun ω' : ℕ → S' × ℝ ↦ ω' (k + 1)) := measurable_pi_apply (k + 1)
  calc
    Measure.map (fun ω : ℕ → S × ℝ ↦ (ω (k + 1)).2) (M.trajMeasure (h.pullbackPolicy π') s)
      = Measure.map (Prod.snd : S × ℝ → ℝ)
          (Measure.map (fun ω ↦ ω (k + 1)) (M.trajMeasure (h.pullbackPolicy π') s)) :=
          (Measure.map_map measurable_snd hev).symm
    _ = Measure.map (Prod.snd : S × ℝ → ℝ)
          (((M.stepKernel (h.pullbackPolicy π')) ^ (k + 1)) (s, 0)) := by
          rw [M.trajMeasure_def, Measure.markovChainLaw_map_eval,
            Measure.dirac_bind ((M.stepKernel (h.pullbackPolicy π')) ^ (k + 1)).measurable]
    _ = Measure.map (Prod.snd : S' × ℝ → ℝ)
          (Measure.map (Prod.map h.stateEquiv id)
            (((M.stepKernel (h.pullbackPolicy π')) ^ (k + 1)) (s, 0))) :=
          (Measure.map_map measurable_snd hf).symm
    _ = Measure.map (Prod.snd : S' × ℝ → ℝ)
          (((M'.stepKernel π') ^ (k + 1)) (h.stateEquiv s, 0)) := by
          rw [stepKernel_pow_map_pullbackPolicy h hπ' (k + 1) s 0]
    _ = Measure.map (Prod.snd : S' × ℝ → ℝ)
          (Measure.map (fun ω' ↦ ω' (k + 1)) (M'.trajMeasure π' (h.stateEquiv s))) := by
          rw [M'.trajMeasure_def, Measure.markovChainLaw_map_eval,
            Measure.dirac_bind ((M'.stepKernel π') ^ (k + 1)).measurable]
    _ = Measure.map (fun ω' : ℕ → S' × ℝ ↦ (ω' (k + 1)).2)
          (M'.trajMeasure π' (h.stateEquiv s)) := Measure.map_map measurable_snd hev'

/-- Trajectory value invariance under policy pullback along a relabeling: for `0 ≤ γ < 1` and any
admissible policy `π'` on `M'`, `M.valueFn γ (h.pullbackPolicy π') s = M'.valueFn γ π'
(h.stateEquiv s)`. -/
theorem Relabeling.valueFn_pullbackPolicy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (h : Relabeling M M') {π' : S' → PMF A'} (hπ' : M'.IsAdmissiblePolicy π') (s : S) :
    M.valueFn γ (h.pullbackPolicy π') s = M'.valueFn γ π' (h.stateEquiv s) := by
  let mSR : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
  let mSR' : MeasurableSpace (S' × ℝ) := stateRewardMeasurableSpace S'
  let mT : MeasurableSpace (ℕ → S × ℝ) := trajMeasurableSpace S
  let mT' : MeasurableSpace (ℕ → S' × ℝ) := trajMeasurableSpace S'
  rw [M.valueFn_eq_tsum_integral hγ₀ hγ₁ (h.isAdmissiblePolicy_pullbackPolicy π') s,
    M'.valueFn_eq_tsum_integral hγ₀ hγ₁ hπ' (h.stateEquiv s)]
  refine tsum_congr fun k ↦ ?_
  have hm : Measurable (fun ω : ℕ → S × ℝ ↦ (ω (k + 1)).2) :=
    measurable_snd.comp (measurable_pi_apply (k + 1))
  have hm' : Measurable (fun ω' : ℕ → S' × ℝ ↦ (ω' (k + 1)).2) :=
    measurable_snd.comp (measurable_pi_apply (k + 1))
  have hint :
      (∫ ω : ℕ → S × ℝ, (ω (k + 1)).2 ∂(M.trajMeasure (h.pullbackPolicy π') s)) =
        ∫ ω' : ℕ → S' × ℝ, (ω' (k + 1)).2 ∂(M'.trajMeasure π' (h.stateEquiv s)) := by
    calc
      (∫ ω : ℕ → S × ℝ, (ω (k + 1)).2 ∂(M.trajMeasure (h.pullbackPolicy π') s))
        = ∫ r : ℝ, r ∂(Measure.map (fun ω : ℕ → S × ℝ ↦ (ω (k + 1)).2)
            (M.trajMeasure (h.pullbackPolicy π') s)) :=
          (MeasureTheory.integral_map hm.aemeasurable measurable_id.aestronglyMeasurable).symm
      _ = ∫ r : ℝ, r ∂(Measure.map (fun ω' : ℕ → S' × ℝ ↦ (ω' (k + 1)).2)
            (M'.trajMeasure π' (h.stateEquiv s))) := by
          rw [trajMeasure_map_rewardAt_pullbackPolicy h hπ' k s]
      _ = ∫ ω' : ℕ → S' × ℝ, (ω' (k + 1)).2 ∂(M'.trajMeasure π' (h.stateEquiv s)) :=
          MeasureTheory.integral_map hm'.aemeasurable measurable_id.aestronglyMeasurable
  rw [hint]

/-- Trajectory value invariance under policy pushforward along a relabeling: for `0 ≤ γ < 1` and
any admissible policy `π` on `M`, `M'.valueFn γ (h.pushforwardPolicy π) (h.stateEquiv s) =
M.valueFn γ π s`. -/
theorem Relabeling.valueFn_pushforwardPolicy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (h : Relabeling M M') {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π) (s : S) :
    M'.valueFn γ (h.pushforwardPolicy π) (h.stateEquiv s) = M.valueFn γ π s := by
  have hval :=
    (h.valueFn_pullbackPolicy hγ₀ hγ₁ (h.isAdmissiblePolicy_pushforwardPolicy π) s).symm
  rwa [h.pullbackPolicy_pushforwardPolicy hπ] at hval

/-- Optimal discounted value invariance along a relabeling: for `0 ≤ γ < 1` and `s : S`,
`M.optValueFn γ s = M'.optValueFn γ (h.stateEquiv s)`. -/
theorem Relabeling.optValueFn_eq_comp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (h : Relabeling M M') (s : S) : M.optValueFn γ s = M'.optValueFn γ (h.stateEquiv s) := by
  rw [M.optValueFn_def, M'.optValueFn_def]
  refine congrArg sSup (Set.ext fun v ↦ ?_)
  constructor
  · rintro ⟨⟨π, hπ⟩, rfl⟩
    exact ⟨⟨h.pushforwardPolicy π, h.isAdmissiblePolicy_pushforwardPolicy π⟩,
      h.valueFn_pushforwardPolicy hγ₀ hγ₁ hπ s⟩
  · rintro ⟨⟨π', hπ'⟩, rfl⟩
    exact ⟨⟨h.pullbackPolicy π', h.isAdmissiblePolicy_pullbackPolicy π'⟩,
      h.valueFn_pullbackPolicy hγ₀ hγ₁ hπ' s⟩

/-- For `0 ≤ γ < 1` and an admissible policy `π'` on `M'`, `h.pullbackPolicy π'` is optimal for
`M` if and only if `π'` is optimal for `M'`. -/
theorem Relabeling.isOptimalPolicy_pullbackPolicy_iff {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (h : Relabeling M M') {π' : S' → PMF A'} (hπ' : M'.IsAdmissiblePolicy π') :
    M.IsOptimalPolicy γ (h.pullbackPolicy π') ↔ M'.IsOptimalPolicy γ π' := by
  rw [M.isOptimalPolicy_iff, M'.isOptimalPolicy_iff]
  constructor
  · rintro ⟨_, hopt⟩
    refine ⟨hπ', fun s' ↦ ?_⟩
    have hs := hopt (h.stateEquiv.symm s')
    rw [h.valueFn_pullbackPolicy hγ₀ hγ₁ hπ' _, h.optValueFn_eq_comp hγ₀ hγ₁ _,
      h.stateEquiv.apply_symm_apply s'] at hs
    exact hs
  · rintro ⟨_, hopt'⟩
    refine ⟨h.isAdmissiblePolicy_pullbackPolicy π', fun s ↦ ?_⟩
    rw [h.valueFn_pullbackPolicy hγ₀ hγ₁ hπ' s, h.optValueFn_eq_comp hγ₀ hγ₁ s]
    exact hopt' (h.stateEquiv s)

/-- For `0 ≤ γ < 1` and an admissible policy `π` on `M`, `h.pushforwardPolicy π` is optimal for
`M'` if and only if `π` is optimal for `M`. -/
theorem Relabeling.isOptimalPolicy_pushforwardPolicy_iff {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (h : Relabeling M M') {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π) :
    M'.IsOptimalPolicy γ (h.pushforwardPolicy π) ↔ M.IsOptimalPolicy γ π := by
  have heq := (h.isOptimalPolicy_pullbackPolicy_iff hγ₀ hγ₁
    (h.isAdmissiblePolicy_pushforwardPolicy π)).symm
  rwa [h.pullbackPolicy_pushforwardPolicy hπ] at heq

/-- Canonical bijection between the optimal stationary policy sets of `M'` and `M` at discount
factor `0 ≤ γ < 1` induced by `h : Relabeling M M'`. -/
def Relabeling.optimalPolicyEquiv {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (h : Relabeling M M') :
    {π' : S' → PMF A' // M'.IsOptimalPolicy γ π'} ≃
      {π : S → PMF A // M.IsOptimalPolicy γ π} where
  toFun π' :=
    ⟨h.pullbackPolicy π'.val,
      (h.isOptimalPolicy_pullbackPolicy_iff hγ₀ hγ₁
        (M'.isOptimalPolicy_iff.mp π'.property).1).mpr π'.property⟩
  invFun π :=
    ⟨h.pushforwardPolicy π.val,
      (h.isOptimalPolicy_pushforwardPolicy_iff hγ₀ hγ₁
        (M.isOptimalPolicy_iff.mp π.property).1).mpr π.property⟩
  left_inv π' :=
    Subtype.ext (h.pushforwardPolicy_pullbackPolicy (M'.isOptimalPolicy_iff.mp π'.property).1)
  right_inv π :=
    Subtype.ext (h.pullbackPolicy_pushforwardPolicy (M.isOptimalPolicy_iff.mp π.property).1)

/-- Evaluation of `Relabeling.optimalPolicyEquiv` on an optimal policy of `M'`. -/
@[simp, grind =]
lemma Relabeling.optimalPolicyEquiv_apply {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (h : Relabeling M M') (π' : {π' : S' → PMF A' // M'.IsOptimalPolicy γ π'}) :
    (h.optimalPolicyEquiv hγ₀ hγ₁ π').val = h.pullbackPolicy π'.val := by rfl

/-- Evaluation of `(Relabeling.optimalPolicyEquiv).symm` on an optimal policy of `M`. -/
@[simp, grind =]
lemma Relabeling.optimalPolicyEquiv_symm_apply {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (h : Relabeling M M') (π : {π : S → PMF A // M.IsOptimalPolicy γ π}) :
    ((h.optimalPolicyEquiv hγ₀ hγ₁).symm π).val = h.pushforwardPolicy π.val := by rfl

end Invariance

section VisibleSymmetryBridge

variable {S : Type u} {A : Type v} {S' : Type u'} {A' : Type v'}

/-- A discrete visible symmetry (`stateRel` and `actionRel` both reduce to equality) induces a
canonical relabeling from `M` to its quotient MDP `sim.quotientMDP`. -/
def Relabeling.ofDiscreteVisibleSymmetry {M : CountableMDP S A} (sim : VisibleSymmetry M)
    (hstate : ∀ s₁ s₂ : S, sim.stateRel s₁ s₂ → s₁ = s₂)
    (hact : ∀ p₁ p₂ : Σ s : S, {a : A // a ∈ M.admissible s}, sim.actionRel p₁ p₂ → p₁ = p₂) :
    Relabeling M sim.quotientMDP where
  stateEquiv :=
    { toFun := Quotient.mk sim.stateRel
      invFun := Quotient.lift id fun _ _ hrel ↦ hstate _ _ hrel
      left_inv := fun _ ↦ rfl
      right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }
  actionEquiv s :=
    { toFun := fun a ↦
        ⟨Quotient.mk sim.actionRel ⟨s, a⟩,
          (sim.mem_quotientMDP_admissible_mk_iff s _).mpr ⟨a, rfl⟩⟩
      invFun := fun u ↦ ((sim.mem_quotientMDP_admissible_mk_iff s u.val).mp u.property).choose
      left_inv := fun a ↦ by
        have hspec :=
          ((sim.mem_quotientMDP_admissible_mk_iff s (Quotient.mk sim.actionRel ⟨s, a⟩)).mp
            ((sim.mem_quotientMDP_admissible_mk_iff s _).mpr ⟨a, rfl⟩)).choose_spec
        have hpair :
            (⟨s, ((sim.mem_quotientMDP_admissible_mk_iff s
              (Quotient.mk sim.actionRel ⟨s, a⟩)).mp
              ((sim.mem_quotientMDP_admissible_mk_iff s _).mpr ⟨a, rfl⟩)).choose⟩ :
              Σ t : S, {b : A // b ∈ M.admissible t}) = ⟨s, a⟩ :=
          hact _ _ (Quotient.exact hspec)
        exact eq_of_heq (Sigma.ext_iff.mp hpair).2
      right_inv := fun u ↦
        Subtype.ext ((sim.mem_quotientMDP_admissible_mk_iff s u.val).mp u.property).choose_spec }
  dyn_eq s a ha s' r := by
    have hu : Quotient.mk sim.actionRel ⟨s, ⟨a, ha⟩⟩ ∈
        sim.quotientMDP.admissible (Quotient.mk sim.stateRel s) :=
      (sim.mem_quotientMDP_admissible_mk_iff s _).mpr ⟨⟨a, ha⟩, rfl⟩
    change M.dyn s a ha (s', r) =
      sim.quotientMDP.dyn (Quotient.mk sim.stateRel s) (Quotient.mk sim.actionRel ⟨s, ⟨a, ha⟩⟩) hu
        (Quotient.mk sim.stateRel s', r)
    rw [sim.quotientMDP_dyn_mk_apply (Quotient.mk sim.stateRel s) ⟨s, ⟨a, ha⟩⟩ hu
      (Quotient.mk sim.stateRel s') r, sim.blockDyn_def]
    rw [tsum_eq_single s']
    · simp
    · intro t ht
      have hne : Quotient.mk sim.stateRel t ≠ Quotient.mk sim.stateRel s' := fun heq ↦
        ht (hstate t s' (Quotient.exact heq))
      simp [hne]

/-- The state bijection of `Relabeling.ofDiscreteVisibleSymmetry` is the quotient projection. -/
@[simp]
lemma Relabeling.ofDiscreteVisibleSymmetry_stateEquiv_apply {M : CountableMDP S A}
    (sim : VisibleSymmetry M)
    (hstate : ∀ s₁ s₂ : S, sim.stateRel s₁ s₂ → s₁ = s₂)
    (hact : ∀ p₁ p₂ : Σ s : S, {a : A // a ∈ M.admissible s}, sim.actionRel p₁ p₂ → p₁ = p₂)
    (s : S) :
    (Relabeling.ofDiscreteVisibleSymmetry sim hstate hact).stateEquiv s =
      Quotient.mk sim.stateRel s := by rfl

/-- The action bijection of `Relabeling.ofDiscreteVisibleSymmetry` sends `(s, a)` to its action
equivalence class. -/
@[simp]
lemma Relabeling.ofDiscreteVisibleSymmetry_actionEquiv_val {M : CountableMDP S A}
    (sim : VisibleSymmetry M)
    (hstate : ∀ s₁ s₂ : S, sim.stateRel s₁ s₂ → s₁ = s₂)
    (hact : ∀ p₁ p₂ : Σ s : S, {a : A // a ∈ M.admissible s}, sim.actionRel p₁ p₂ → p₁ = p₂)
    (s : S) (a : {a : A // a ∈ M.admissible s}) :
    ((Relabeling.ofDiscreteVisibleSymmetry sim hstate hact).actionEquiv s a).val =
      Quotient.mk sim.actionRel ⟨s, a⟩ := by rfl

/-- On a discrete visible symmetry, pulling back an admissible quotient policy along the induced
relabeling `Relabeling.ofDiscreteVisibleSymmetry` coincides identically with
`VisibleSymmetry.pullbackPolicy`. -/
theorem Relabeling.relabelPullbackPolicy_ofDiscreteVisibleSymmetry_eq
    {M : CountableMDP S A} (sim : VisibleSymmetry M)
    (hstate : ∀ s₁ s₂ : S, sim.stateRel s₁ s₂ → s₁ = s₂)
    (hact : ∀ p₁ p₂ : Σ s : S, {a : A // a ∈ M.admissible s}, sim.actionRel p₁ p₂ → p₁ = p₂)
    {πQ : Quotient sim.stateRel → PMF (Quotient sim.actionRel)}
    (hπQ : sim.quotientMDP.IsAdmissiblePolicy πQ) :
    (Relabeling.ofDiscreteVisibleSymmetry sim hstate hact).relabelPullbackPolicy πQ =
      sim.pullbackPolicy πQ := by
  ext s a
  by_cases ha : a ∈ M.admissible s
  · have hmult : sim.identMult s a ha = 1 := by
      rw [sim.identMult_def, Finset.card_eq_one]
      refine ⟨⟨a, ha⟩, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨sim.self_mem_identClass s a ha, fun a' ha' ↦ ?_⟩⟩
      have hpair := hact ⟨s, ⟨a, ha⟩⟩ ⟨s, a'⟩ ((sim.mem_identClass_iff).mp ha')
      exact (eq_of_heq (Sigma.ext_iff.mp hpair).2).symm
    rw [(Relabeling.ofDiscreteVisibleSymmetry sim hstate hact).pullbackPolicy_apply_of_isAdmissible
        hπQ ha,
      sim.pullbackPolicy_apply_of_isAdmissible hπQ ha, hmult]
    simp only [Nat.cast_one, div_one]
    rfl
  · rw [((Relabeling.ofDiscreteVisibleSymmetry sim hstate hact).isAdmissiblePolicy_pullbackPolicy
        πQ).apply_eq_zero ha,
      (sim.isAdmissiblePolicy_pullbackPolicy πQ).apply_eq_zero ha]

private def relabelPair {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : Relabeling M M') (p : Σ s : S, {a : A // a ∈ M.admissible s}) :
    Σ s' : S', {a' : A' // a' ∈ M'.admissible s'} :=
  ⟨h.stateEquiv p.1, h.actionEquiv p.1 p.2⟩

private lemma relabelPair_symm_relabelPair {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : Relabeling M M') (p : Σ s : S, {a : A // a ∈ M.admissible s}) :
    relabelPair h.symm (relabelPair h p) = p := by
  rcases p with ⟨s, a⟩
  have hs : h.stateEquiv.symm (h.stateEquiv s) = s := h.stateEquiv.symm_apply_apply s
  have hval : (h.symm.actionEquiv (h.stateEquiv s) (h.actionEquiv s a)).val = a.val := by
    rw [h.symm_actionEquiv_val]
    have hsub :
        ∀ {s₁ s₂ : S} (heq : s₁ = s₂) {x₁ : {b : A' // b ∈ M'.admissible (h.stateEquiv s₁)}}
          {x₂ : {b : A' // b ∈ M'.admissible (h.stateEquiv s₂)}},
          x₁.val = x₂.val →
              ((h.actionEquiv s₁).symm x₁).val = ((h.actionEquiv s₂).symm x₂).val := by
      rintro _ _ rfl ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hval; dsimp only at hval; subst hval; rfl
    calc
      ((h.actionEquiv (h.stateEquiv.symm (h.stateEquiv s))).symm ⟨(h.actionEquiv s a).val, _⟩).val
        = ((h.actionEquiv s).symm (h.actionEquiv s a)).val := hsub hs rfl
      _ = a.val := congrArg Subtype.val ((h.actionEquiv s).symm_apply_apply a)
  have hheq :
      ∀ {s₁ s₂ : S} (heq : s₁ = s₂) (x₁ : {b : A // b ∈ M.admissible s₁})
        (x₂ : {b : A // b ∈ M.admissible s₂}), x₁.val = x₂.val → HEq x₁ x₂ := by
    rintro _ _ rfl ⟨x₁, _⟩ ⟨x₂, _⟩ hx; dsimp only at hx; subst hx; rfl
  exact Sigma.ext hs (hheq hs _ _ hval)

private lemma relabelPair_relabelPair_symm {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : Relabeling M M') (p' : Σ s' : S', {a' : A' // a' ∈ M'.admissible s'}) :
    relabelPair h (relabelPair h.symm p') = p' := by
  simpa only [Relabeling.symm_symm] using relabelPair_symm_relabelPair h.symm p'

/-- Pull back a visible symmetry `sim'` on `M'` along a relabeling `h : Relabeling M M'` to a
visible symmetry on `M`. -/
def Relabeling.pullbackVisibleSymmetry {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : Relabeling M M') (sim' : VisibleSymmetry M') : VisibleSymmetry M where
  stateRel := Setoid.comap h.stateEquiv sim'.stateRel
  actionRel := Setoid.comap (relabelPair h) sim'.actionRel
  actionRel_state p₁ p₂ hrel := sim'.actionRel_state _ _ hrel
  lift_action p₁ s₂ hstate := by
    obtain ⟨a₂', ha₂'⟩ := sim'.lift_action (relabelPair h p₁) (h.stateEquiv s₂) hstate
    refine ⟨(h.actionEquiv s₂).symm a₂', ?_⟩
    change sim'.actionRel (relabelPair h p₁) ⟨h.stateEquiv s₂, h.actionEquiv s₂ _⟩
    simpa only [Equiv.apply_symm_apply] using ha₂'
  block_dyn_eq p₁ p₂ hrel q r := by
    refine Quotient.inductionOn q fun s₀ ↦ ?_
    have hterm :
        ∀ (p : Σ s : S, {a : A // a ∈ M.admissible s}),
          (∑' s' : S,
              @ite ℝ≥0∞
                (Quotient.mk (Setoid.comap h.stateEquiv sim'.stateRel) s' =
                  Quotient.mk (Setoid.comap h.stateEquiv sim'.stateRel) s₀)
                (Classical.propDecidable _) (M.dyn p.1 p.2.val p.2.property (s', r)) 0) =
            ∑' t' : S',
              @ite ℝ≥0∞
                (Quotient.mk sim'.stateRel t' = Quotient.mk sim'.stateRel (h.stateEquiv s₀))
                (Classical.propDecidable _)
                (M'.dyn (relabelPair h p).1 (relabelPair h p).2.val (relabelPair h p).2.property
                    (t', r))
                0 := fun p ↦ by
      have hcongr :
          ∀ s' : S,
            @ite ℝ≥0∞
                (Quotient.mk (Setoid.comap h.stateEquiv sim'.stateRel) s' =
                  Quotient.mk (Setoid.comap h.stateEquiv sim'.stateRel) s₀)
                (Classical.propDecidable _) (M.dyn p.1 p.2.val p.2.property (s', r)) 0 =
              @ite ℝ≥0∞
                (Quotient.mk sim'.stateRel (h.stateEquiv s') =
                  Quotient.mk sim'.stateRel (h.stateEquiv s₀))
                (Classical.propDecidable _)
                (M'.dyn (relabelPair h p).1 (relabelPair h p).2.val (relabelPair h p).2.property
                  (h.stateEquiv s', r)) 0 := fun s' ↦ by
        have hiff :
            (Quotient.mk (Setoid.comap h.stateEquiv sim'.stateRel) s' =
              Quotient.mk (Setoid.comap h.stateEquiv sim'.stateRel) s₀) ↔
            (Quotient.mk sim'.stateRel (h.stateEquiv s') =
              Quotient.mk sim'.stateRel (h.stateEquiv s₀)) := by
          simp only [Quotient.eq]; rfl
        by_cases hcond :
            Quotient.mk sim'.stateRel (h.stateEquiv s') =
              Quotient.mk sim'.stateRel (h.stateEquiv s₀)
        · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond]
          exact h.dyn_eq p.1 p.2.val p.2.property s' r
        · rw [ite_eq_right (fun h' ↦ hcond (hiff.mp h')), ite_eq_right hcond]
      simp_rw [hcongr]
      exact h.stateEquiv.tsum_eq fun t' ↦
        @ite ℝ≥0∞
          (Quotient.mk sim'.stateRel t' = Quotient.mk sim'.stateRel (h.stateEquiv s₀))
          (Classical.propDecidable _)
          (M'.dyn (relabelPair h p).1 (relabelPair h p).2.val (relabelPair h p).2.property
              (t', r)) 0
    rw [hterm p₁, hterm p₂]
    exact sim'.block_dyn_eq (relabelPair h p₁) (relabelPair h p₂) hrel
      (Quotient.mk sim'.stateRel (h.stateEquiv s₀)) r

/-- State relation characterization for `Relabeling.pullbackVisibleSymmetry`. -/
@[simp]
lemma Relabeling.pullbackVisibleSymmetry_stateRel_iff
    {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : Relabeling M M') (sim' : VisibleSymmetry M') (s₁ s₂ : S) :
    (h.pullbackVisibleSymmetry sim').stateRel s₁ s₂ ↔
      sim'.stateRel (h.stateEquiv s₁) (h.stateEquiv s₂) := Iff.rfl

/-- State--action relation characterization for `Relabeling.pullbackVisibleSymmetry`. -/
@[simp]
lemma Relabeling.pullbackVisibleSymmetry_actionRel_iff
    {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : Relabeling M M') (sim' : VisibleSymmetry M')
    (p₁ p₂ : Σ s : S, {a : A // a ∈ M.admissible s}) :
    (h.pullbackVisibleSymmetry sim').actionRel p₁ p₂ ↔
      sim'.actionRel ⟨h.stateEquiv p₁.1, h.actionEquiv p₁.1 p₁.2⟩
        ⟨h.stateEquiv p₂.1, h.actionEquiv p₂.1 p₂.2⟩ := Iff.rfl

private def quotientStateEquiv {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : Relabeling M M') (sim' : VisibleSymmetry M') :
    Quotient (h.pullbackVisibleSymmetry sim').stateRel ≃ Quotient sim'.stateRel where
  toFun := Quotient.lift (fun s ↦ Quotient.mk sim'.stateRel (h.stateEquiv s))
    fun _ _ hrel ↦ Quotient.sound hrel
  invFun := Quotient.lift (fun s' ↦ Quotient.mk (h.pullbackVisibleSymmetry sim').stateRel
    (h.stateEquiv.symm s')) fun _ _ hrel ↦ Quotient.sound (by
      change sim'.stateRel (h.stateEquiv (h.stateEquiv.symm _))
        (h.stateEquiv (h.stateEquiv.symm _))
      simpa only [Equiv.apply_symm_apply] using hrel)
  left_inv q := Quotient.inductionOn q fun s ↦ by
    change Quotient.mk _ (h.stateEquiv.symm (h.stateEquiv s)) = Quotient.mk _ s
    rw [h.stateEquiv.symm_apply_apply]
  right_inv q' := Quotient.inductionOn q' fun s' ↦ by
    change Quotient.mk _ (h.stateEquiv (h.stateEquiv.symm s')) = Quotient.mk _ s'
    rw [h.stateEquiv.apply_symm_apply]

private def quotientActionEquiv {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : Relabeling M M') (sim' : VisibleSymmetry M') :
    Quotient (h.pullbackVisibleSymmetry sim').actionRel ≃ Quotient sim'.actionRel where
  toFun := Quotient.lift (fun p ↦ Quotient.mk sim'.actionRel (relabelPair h p))
    fun _ _ hrel ↦ Quotient.sound hrel
  invFun := Quotient.lift (fun p' ↦ Quotient.mk (h.pullbackVisibleSymmetry sim').actionRel
    (relabelPair h.symm p')) fun p₁' p₂' hrel ↦ Quotient.sound (by
      change sim'.actionRel (relabelPair h (relabelPair h.symm p₁'))
        (relabelPair h (relabelPair h.symm p₂'))
      rw [relabelPair_relabelPair_symm, relabelPair_relabelPair_symm]
      exact hrel)
  left_inv u := Quotient.inductionOn u fun p ↦ by
    change Quotient.mk _ (relabelPair h.symm (relabelPair h p)) = Quotient.mk _ p
    rw [relabelPair_symm_relabelPair]
  right_inv u' := Quotient.inductionOn u' fun p' ↦ by
    change Quotient.mk _ (relabelPair h (relabelPair h.symm p')) = Quotient.mk _ p'
    rw [relabelPair_relabelPair_symm]

/-- Canonical relabeling between quotient MDPs induced by a relabeling `h : Relabeling M M'` and
a visible symmetry `sim' : VisibleSymmetry M'`. -/
def Relabeling.quotientRelabeling {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : Relabeling M M') (sim' : VisibleSymmetry M') :
    Relabeling (h.pullbackVisibleSymmetry sim').quotientMDP sim'.quotientMDP where
  stateEquiv := quotientStateEquiv h sim'
  actionEquiv q :=
    Equiv.subtypeEquiv (quotientActionEquiv h sim') fun u ↦ by
      refine Quotient.inductionOn q fun s ↦ ?_
      change u ∈ (h.pullbackVisibleSymmetry sim').quotientMDP.admissible (Quotient.mk _ s) ↔
        quotientActionEquiv h sim' u ∈
          sim'.quotientMDP.admissible (Quotient.mk sim'.stateRel (h.stateEquiv s))
      rw [(h.pullbackVisibleSymmetry sim').mem_quotientMDP_admissible_mk_iff,
        sim'.mem_quotientMDP_admissible_mk_iff]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨h.actionEquiv s a, rfl⟩
      · rintro ⟨a', ha'⟩
        refine ⟨(h.actionEquiv s).symm a', ?_⟩
        apply (quotientActionEquiv h sim').injective
        change Quotient.mk sim'.actionRel ⟨h.stateEquiv s, h.actionEquiv s _⟩ = _
        simpa only [Equiv.apply_symm_apply] using ha'
  dyn_eq q u hu q' r := by
    revert hu
    refine Quotient.inductionOn₂ q q' fun s s' hu ↦ ?_
    obtain ⟨a, rfl⟩ :=
      ((h.pullbackVisibleSymmetry sim').mem_quotientMDP_admissible_mk_iff s u).mp hu
    have hu' :
        Quotient.mk sim'.actionRel (relabelPair h ⟨s, a⟩) ∈
          sim'.quotientMDP.admissible (Quotient.mk sim'.stateRel (h.stateEquiv s)) :=
      (sim'.mem_quotientMDP_admissible_mk_iff (h.stateEquiv s) _).mpr ⟨h.actionEquiv s a, rfl⟩
    change (h.pullbackVisibleSymmetry sim').quotientMDP.dyn
        (Quotient.mk (h.pullbackVisibleSymmetry sim').stateRel s)
        (Quotient.mk (h.pullbackVisibleSymmetry sim').actionRel ⟨s, a⟩) hu
        (Quotient.mk (h.pullbackVisibleSymmetry sim').stateRel s', r) =
      sim'.quotientMDP.dyn (Quotient.mk sim'.stateRel (h.stateEquiv s))
        (Quotient.mk sim'.actionRel (relabelPair h ⟨s, a⟩)) hu'
        (Quotient.mk sim'.stateRel (h.stateEquiv s'), r)
    rw [(h.pullbackVisibleSymmetry sim').quotientMDP_dyn_mk_apply _ ⟨s, a⟩ hu _ r,
      sim'.quotientMDP_dyn_mk_apply _ (relabelPair h ⟨s, a⟩) hu' _ r,
      (h.pullbackVisibleSymmetry sim').blockDyn_def, sim'.blockDyn_def]
    have hcongr :
        ∀ t : S,
          @ite ℝ≥0∞
              (Quotient.mk (h.pullbackVisibleSymmetry sim').stateRel t =
                Quotient.mk (h.pullbackVisibleSymmetry sim').stateRel s')
              (Classical.propDecidable _) (M.dyn s a.val a.property (t, r)) 0 =
            @ite ℝ≥0∞
              (Quotient.mk sim'.stateRel (h.stateEquiv t) =
                Quotient.mk sim'.stateRel (h.stateEquiv s'))
              (Classical.propDecidable _)
              (M'.dyn (h.stateEquiv s) (h.actionEquiv s a).val (h.actionEquiv s a).property
                (h.stateEquiv t, r)) 0 := fun t ↦ by
      have hiff :
          (Quotient.mk (h.pullbackVisibleSymmetry sim').stateRel t =
            Quotient.mk (h.pullbackVisibleSymmetry sim').stateRel s') ↔
          (Quotient.mk sim'.stateRel (h.stateEquiv t) =
            Quotient.mk sim'.stateRel (h.stateEquiv s')) := by
        simp only [Quotient.eq]; rfl
      by_cases hcond :
          Quotient.mk sim'.stateRel (h.stateEquiv t) =
            Quotient.mk sim'.stateRel (h.stateEquiv s')
      · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond]
        exact h.dyn_eq s a.val a.property t r
      · rw [ite_eq_right (fun h' ↦ hcond (hiff.mp h')), ite_eq_right hcond]
    simp_rw [hcongr]
    exact h.stateEquiv.tsum_eq fun t' ↦
      @ite ℝ≥0∞
        (Quotient.mk sim'.stateRel t' = Quotient.mk sim'.stateRel (h.stateEquiv s'))
        (Classical.propDecidable _)
        (M'.dyn (h.stateEquiv s) (h.actionEquiv s a).val (h.actionEquiv s a).property (t', r)) 0

/-- The state bijection of `Relabeling.quotientRelabeling` sends `[s]` to `[h.stateEquiv s]`. -/
@[simp]
lemma Relabeling.quotientRelabeling_stateEquiv_mk
    {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : Relabeling M M') (sim' : VisibleSymmetry M') (s : S) :
    (h.quotientRelabeling sim').stateEquiv
        (Quotient.mk (h.pullbackVisibleSymmetry sim').stateRel s) =
      Quotient.mk sim'.stateRel (h.stateEquiv s) := by rfl

/-- The action bijection of `Relabeling.quotientRelabeling` sends `[(s, a)]` to
`[(h.stateEquiv s, h.actionEquiv s a)]`. -/
@[simp]
lemma Relabeling.quotientRelabeling_actionEquiv_mk_val
    {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : Relabeling M M') (sim' : VisibleSymmetry M')
    (s : S) (a : {a : A // a ∈ M.admissible s})
    (hu : Quotient.mk (h.pullbackVisibleSymmetry sim').actionRel ⟨s, a⟩ ∈
      (h.pullbackVisibleSymmetry sim').quotientMDP.admissible
        (Quotient.mk (h.pullbackVisibleSymmetry sim').stateRel s)) :
    ((h.quotientRelabeling sim').actionEquiv
        (Quotient.mk (h.pullbackVisibleSymmetry sim').stateRel s) ⟨_, hu⟩).val =
      Quotient.mk sim'.actionRel ⟨h.stateEquiv s, h.actionEquiv s a⟩ := by rfl

/-- Naturality of policy pullback across relabelings and visible symmetries: pulling back
`sim'.pullbackPolicy πQ'` along `h : Relabeling M M'` equals pulling back `πQ'` along the induced
quotient relabeling and then lifting along `h.pullbackVisibleSymmetry sim'`. -/
theorem Relabeling.relabelPullbackPolicy_visibleSymmetry_pullbackPolicy
    {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : Relabeling M M') (sim' : VisibleSymmetry M')
    {πQ' : Quotient sim'.stateRel → PMF (Quotient sim'.actionRel)}
    (hπQ' : sim'.quotientMDP.IsAdmissiblePolicy πQ') :
    h.relabelPullbackPolicy (sim'.pullbackPolicy πQ') =
      (h.pullbackVisibleSymmetry sim').pullbackPolicy
        ((h.quotientRelabeling sim').relabelPullbackPolicy πQ') := by
  ext s a
  by_cases ha : a ∈ M.admissible s
  · have hmult :
        (h.pullbackVisibleSymmetry sim').identMult s a ha =
          sim'.identMult (h.stateEquiv s) (h.actionEquiv s ⟨a, ha⟩).val
            (h.actionEquiv s ⟨a, ha⟩).property := by
      rw [(h.pullbackVisibleSymmetry sim').identMult_def, sim'.identMult_def]
      refine Finset.card_equiv (h.actionEquiv s) fun x ↦ ?_
      simp only [VisibleSymmetry.mem_identClass_iff]
      rfl
    have hu :
        Quotient.mk (h.pullbackVisibleSymmetry sim').actionRel ⟨s, ⟨a, ha⟩⟩ ∈
          (h.pullbackVisibleSymmetry sim').quotientMDP.admissible
            (Quotient.mk (h.pullbackVisibleSymmetry sim').stateRel s) :=
      ((h.pullbackVisibleSymmetry sim').mem_quotientMDP_admissible_mk_iff s _).mpr ⟨⟨a, ha⟩, rfl⟩
    rw [h.pullbackPolicy_apply_of_isAdmissible (sim'.isAdmissiblePolicy_pullbackPolicy πQ') ha,
      sim'.pullbackPolicy_apply_of_isAdmissible hπQ' (h.actionEquiv s ⟨a, ha⟩).property,
      (h.pullbackVisibleSymmetry sim').pullbackPolicy_apply_of_isAdmissible
        ((h.quotientRelabeling sim').isAdmissiblePolicy_pullbackPolicy πQ') ha,
      (h.quotientRelabeling sim').pullbackPolicy_apply_of_isAdmissible hπQ' hu, hmult]
    rfl
  · rw [(h.isAdmissiblePolicy_pullbackPolicy (sim'.pullbackPolicy πQ')).apply_eq_zero ha,
      ((h.pullbackVisibleSymmetry sim').isAdmissiblePolicy_pullbackPolicy _).apply_eq_zero ha]

end VisibleSymmetryBridge

section Witnesses

private lemma valueFn_le_of_expectedReward_le {S : Type u} {A : Type v} [Nonempty S]
    {M : CountableMDP S A} {γ B : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π)
    (hB : ∀ (s : S) (a : A) (ha : a ∈ M.admissible s), M.expectedReward s a ha ≤ B)
    (s : S) : M.valueFn γ π s ≤ B / (1 - γ) := by
  have hbdd : BddAbove (Set.range fun t : S ↦ M.valueFn γ π t) :=
    ⟨M.rewardBound / (1 - γ), by
      rintro _ ⟨t, rfl⟩
      exact (le_abs_self _).trans (M.abs_valueFn_le hγ₀ hγ₁ hπ t)⟩
  let D : ℝ := ⨆ t : S, M.valueFn γ π t
  have hstep : ∀ t : S, M.valueFn γ π t ≤ B + γ * D := fun t ↦ by
    rw [M.valueFn_bellman_step hγ₀ hγ₁ hπ t]
    have hsum_a :
        ∑ a ∈ (M.admissible t).attach, (π t a.val).toReal *
            (M.expectedReward t a.val a.property +
              γ * ∑' s' : S, M.stateTrans t a.val a.property s' * M.valueFn γ π s') ≤
          ∑ a ∈ (M.admissible t).attach, (π t a.val).toReal * (B + γ * D) := by
      refine Finset.sum_le_sum fun ⟨a, ha⟩ _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hsum_s' : Summable fun s' : S ↦ M.stateTrans t a ha s' * M.valueFn γ π s' := by
        refine Summable.of_norm_bounded
          (g := fun s' : S ↦ M.stateTrans t a ha s' * (M.rewardBound / (1 - γ)))
          ((M.summable_stateTrans t a ha).mul_right _) fun s' ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (M.stateTrans_nonneg t a ha s')]
        exact mul_le_mul_of_nonneg_left (M.abs_valueFn_le hγ₀ hγ₁ hπ s')
          (M.stateTrans_nonneg t a ha s')
      have htsum : (∑' s' : S, M.stateTrans t a ha s' * M.valueFn γ π s') ≤ D := calc
        ∑' s' : S, M.stateTrans t a ha s' * M.valueFn γ π s'
          ≤ ∑' s' : S, M.stateTrans t a ha s' * D :=
            hsum_s'.tsum_le_tsum (fun s' ↦ mul_le_mul_of_nonneg_left (le_ciSup hbdd s')
              (M.stateTrans_nonneg t a ha s')) ((M.summable_stateTrans t a ha).mul_right D)
        _ = D := by rw [tsum_mul_right, M.tsum_stateTrans_eq_one t a ha, one_mul]
      exact add_le_add (hB t a ha) (mul_le_mul_of_nonneg_left htsum hγ₀)
    refine hsum_a.trans_eq ?_
    rw [← Finset.sum_mul, Finset.sum_attach (M.admissible t) fun a ↦ (π t a).toReal,
      hπ.sum_toReal_eq_one t, one_mul]
  have hD : D ≤ B + γ * D := ciSup_le hstep
  have hD_div : D ≤ B / (1 - γ) := by rw [le_div_iff₀ (sub_pos.mpr hγ₁)]; linarith
  exact (le_ciSup hbdd s).trans hD_div

private def mkPureStepMDP {S : Type u} {A : Type v} [Fintype A] [Nonempty A]
    (r : A → ℝ) (B : ℝ) (hB : ∀ a : A, |r a| ≤ B) : CountableMDP S A where
  admissible _ := Finset.univ
  admissible_nonempty _ := Finset.univ_nonempty
  rewardSet := Metric.closedBall (0 : ℝ) B
  rewardSet_bdd := Metric.isBounded_closedBall
  dyn s a _ := PMF.pure (s, r a)
  dyn_reward_mem s a _ s' x hne := by
    have heq : (s', x) = (s, r a) :=
      (PMF.mem_support_pure_iff _ _).mp ((PMF.mem_support_iff _ _).mpr hne)
    rcases Prod.mk.inj heq with ⟨_, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hB a

private lemma expectedReward_mkPureStepMDP {S : Type u} {A : Type v} [Fintype A] [Nonempty A]
    (r : A → ℝ) (B : ℝ) (hB : ∀ a : A, |r a| ≤ B) (s : S) (a : A)
    (ha : a ∈ (mkPureStepMDP (S := S) r B hB).admissible s) :
    (mkPureStepMDP (S := S) r B hB).expectedReward s a ha = r a := by
  rw [expectedReward_def, tsum_eq_single (s, r a)]
  · simp [mkPureStepMDP]
  · intro p hp; simp [mkPureStepMDP, PMF.pure_apply, hp]

private lemma stepKernel_pow_mkPureStepMDP {S : Type u} {A : Type v} [Fintype A] [Nonempty A]
    (r : A → ℝ) (B : ℝ) (hB : ∀ a : A, |r a| ≤ B) (d : S → A) :
    let mSR : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
    ∀ (n : ℕ) (s : S) (r₀ : ℝ),
      (((mkPureStepMDP (S := S) r B hB).stepKernel (deterministicPolicy d)) ^ (n + 1)) (s, r₀) =
        Measure.dirac (s, r (d s))
  | 0, s, r₀ => by
    let mSR : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
    have hp : (mkPureStepMDP (S := S) r B hB).policyStepPMF (deterministicPolicy d) s =
        PMF.pure (s, r (d s)) := by
      rw [policyStepPMF_def, deterministicPolicy_apply, PMF.pure_bind]
      simp only [mkPureStepMDP, Finset.mem_univ, ↓reduceDIte]
    rw [zero_add, pow_one, stepKernel_apply, hp, PMF.toMeasure_pure]
  | n + 1, s, r₀ => by
    let mSR : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
    have h0 := stepKernel_pow_mkPureStepMDP r B hB d 0 s r₀
    rw [zero_add, pow_one] at h0
    rw [Kernel.pow_add, pow_one, Kernel.comp_apply, h0,
      Measure.dirac_bind ((mkPureStepMDP r B hB).stepKernel (deterministicPolicy d) ^ (n + 1)
        |>.measurable)]
    exact stepKernel_pow_mkPureStepMDP r B hB d n s (r (d s))

private lemma valueFn_mkPureStepMDP_deterministic {S : Type u} {A : Type v}
    [Fintype A] [Nonempty A] (r : A → ℝ) (B : ℝ) (hB : ∀ a : A, |r a| ≤ B)
    (d : S → A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    (mkPureStepMDP (S := S) r B hB).valueFn γ (deterministicPolicy d) s =
      r (d s) / (1 - γ) := by
  let mS : MeasurableSpace S := discreteSpace S
  let mSR : MeasurableSpace (S × ℝ) := stateRewardMeasurableSpace S
  let mT : MeasurableSpace (ℕ → S × ℝ) := trajMeasurableSpace S
  let M := mkPureStepMDP (S := S) r B hB
  let π := deterministicPolicy d
  have hπ : M.IsAdmissiblePolicy π :=
    (isAdmissiblePolicy_deterministicPolicy_iff (M := M)).mpr fun _ ↦ Finset.mem_univ _
  let : IsMarkovKernel (M.stepKernel π) := M.isMarkovKernel_stepKernel π
  rw [M.valueFn_eq_tsum_integral hγ₀ hγ₁ hπ s]
  have hint : ∀ k : ℕ, (∫ ω : ℕ → S × ℝ, (ω (k + 1)).2 ∂(M.trajMeasure π s)) = r (d s) := by
    intro k
    have hev : Measurable (fun ω : ℕ → S × ℝ ↦ ω (k + 1)) := measurable_pi_apply (k + 1)
    have hmap : Measure.map (fun ω : ℕ → S × ℝ ↦ ω (k + 1)) (M.trajMeasure π s) =
        Measure.dirac (s, r (d s)) := by
      rw [M.trajMeasure_def, Measure.markovChainLaw_map_eval,
        Measure.dirac_bind ((M.stepKernel π) ^ (k + 1)).measurable]
      exact stepKernel_pow_mkPureStepMDP r B hB d k s 0
    have h1 : (∫ ω : ℕ → S × ℝ, (ω (k + 1)).2 ∂(M.trajMeasure π s)) =
        ∫ sr : S × ℝ, sr.2 ∂(Measure.map (fun ω ↦ ω (k + 1)) (M.trajMeasure π s)) :=
      (MeasureTheory.integral_map hev.aemeasurable measurable_snd.aestronglyMeasurable).symm
    rw [h1, hmap, integral_dirac]
  simp_rw [hint, tsum_mul_right, tsum_geometric_of_lt_one hγ₀ hγ₁, inv_mul_eq_div]

/-- Concrete nontrivial relabeling witness between `Bool` and `Fin 2` preserving optimality
for every discount factor `0 ≤ γ < 1`. -/
theorem exists_relabeling_optimalPolicyEquiv_witness :
    ∃ (M₀ : CountableMDP Bool Bool) (M₁ : CountableMDP (Fin 2) (Fin 2))
      (h : Relabeling M₀ M₁) (π₁ : Fin 2 → PMF (Fin 2)),
      h.stateEquiv false = 1 ∧ h.stateEquiv true = 0 ∧
        ∀ {γ : ℝ}, 0 ≤ γ → γ < 1 →
          M₁.IsOptimalPolicy γ π₁ ∧ M₀.IsOptimalPolicy γ (h.pullbackPolicy π₁) := by
  let r₀ : Bool → ℝ := fun b ↦ if b then 1 else 0
  let r₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hr₀ : ∀ b : Bool, |r₀ b| ≤ 1 := by intro b; cases b <;> simp [r₀]
  have hr₁ : ∀ i : Fin 2, |r₁ i| ≤ 1 := by intro i; fin_cases i <;> simp [r₁]
  let M₀ : CountableMDP Bool Bool := mkPureStepMDP r₀ 1 hr₀
  let M₁ : CountableMDP (Fin 2) (Fin 2) := mkPureStepMDP r₁ 1 hr₁
  let e : Bool ≃ Fin 2 :=
    { toFun := fun b ↦ if b then 0 else 1, invFun := fun i ↦ i == 0
      left_inv := fun b ↦ by cases b <;> rfl, right_inv := fun i ↦ by fin_cases i <;> rfl }
  let h : Relabeling M₀ M₁ :=
    { stateEquiv := e
      actionEquiv := fun _ ↦
        Equiv.subtypeEquiv e (fun _ ↦ ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ Finset.mem_univ _⟩)
      dyn_eq := fun s a ha s' x ↦ by
        have hrew : r₀ a = r₁ (e a) := by cases a <;> rfl
        change PMF.pure (s, r₀ a) (s', x) = PMF.pure (e s, r₁ (e a)) (e s', x)
        rw [PMF.pure_apply, PMF.pure_apply, hrew]
        have hinj : (s', x) = (s, r₁ (e a)) ↔ (e s', x) = (e s, r₁ (e a)) := by
          simp [e.apply_eq_iff_eq]
        simp [hinj] }
  let d₁ : Fin 2 → Fin 2 := fun _ ↦ 0
  let π₁ : Fin 2 → PMF (Fin 2) := deterministicPolicy d₁
  refine ⟨M₀, M₁, h, π₁, rfl, rfl, fun {γ} hγ₀ hγ₁ ↦ ?_⟩
  have hπ₁_adm : M₁.IsAdmissiblePolicy π₁ :=
    (isAdmissiblePolicy_deterministicPolicy_iff (M := M₁)).mpr fun _ ↦ Finset.mem_univ _
  have hπ₁_val : ∀ s' : Fin 2, M₁.valueFn γ π₁ s' = 1 / (1 - γ) := fun s' ↦ by
    simpa [M₁, π₁, d₁, r₁] using valueFn_mkPureStepMDP_deterministic r₁ 1 hr₁ d₁ hγ₀ hγ₁ s'
  have hπ₁_opt : M₁.IsOptimalPolicy γ π₁ := by
    rw [M₁.isOptimalPolicy_iff]
    refine ⟨hπ₁_adm, fun s' ↦ ?_⟩
    rw [hπ₁_val s', M₁.optValueFn_def]
    refine le_antisymm (le_csSup ?_ ⟨⟨π₁, hπ₁_adm⟩, hπ₁_val s'⟩) (csSup_le ?_ ?_)
    · refine ⟨M₁.rewardBound / (1 - γ), ?_⟩
      rintro _ ⟨⟨π, hπ⟩, rfl⟩; exact (le_abs_self _).trans (M₁.abs_valueFn_le hγ₀ hγ₁ hπ s')
    · exact ⟨M₁.valueFn γ π₁ s', ⟨⟨π₁, hπ₁_adm⟩, rfl⟩⟩
    · rintro _ ⟨⟨π, hπ⟩, rfl⟩
      refine valueFn_le_of_expectedReward_le hγ₀ hγ₁ hπ (fun t a ha ↦ ?_) s'
      rw [show M₁.expectedReward t a ha = r₁ a from
        expectedReward_mkPureStepMDP r₁ 1 hr₁ t a ha]
      fin_cases a <;> norm_num [r₁]
  exact ⟨hπ₁_opt, (h.isOptimalPolicy_pullbackPolicy_iff hγ₀ hγ₁ hπ₁_adm).mpr hπ₁_opt⟩

/-- Concrete negative witness on `Bool`: negating immediate rewards preserves
`SameTransitionStructure` yet fails `IsPolicyInvariantShaping` for every `0 ≤ γ < 1`. -/
theorem exists_sameTransitionStructure_not_isPolicyInvariantShaping :
    ∃ (Mpos Mneg : CountableMDP Bool Bool),
      Mpos.SameTransitionStructure Mneg ∧
        ∀ {γ : ℝ}, 0 ≤ γ → γ < 1 → ¬ Mpos.IsPolicyInvariantShaping γ Mneg := by
  let rpos : Bool → ℝ := fun b ↦ if b then 1 else 0
  let rneg : Bool → ℝ := fun b ↦ if b then -1 else 0
  have hrpos : ∀ b : Bool, |rpos b| ≤ 1 := by intro b; cases b <;> simp [rpos]
  have hrneg : ∀ b : Bool, |rneg b| ≤ 1 := by intro b; cases b <;> simp [rneg]
  let Mpos : CountableMDP Bool Bool := mkPureStepMDP rpos 1 hrpos
  let Mneg : CountableMDP Bool Bool := mkPureStepMDP rneg 1 hrneg
  have hsame : Mpos.SameTransitionStructure Mneg := by
    refine ⟨fun _ ↦ rfl, fun s a ha ha' s' ↦ ?_⟩
    rw [Mpos.stateTrans_def, Mneg.stateTrans_def]
    simp only [Mpos, Mneg, mkPureStepMDP, PMF.pure_map]
  refine ⟨Mpos, Mneg, hsame, fun {γ} hγ₀ hγ₁ hsh ↦ ?_⟩
  let dpos : Bool → Bool := fun _ ↦ true
  let dneg : Bool → Bool := fun _ ↦ false
  let pipos : Bool → PMF Bool := deterministicPolicy dpos
  let pineg : Bool → PMF Bool := deterministicPolicy dneg
  have hpipos_adm : Mpos.IsAdmissiblePolicy pipos :=
    (isAdmissiblePolicy_deterministicPolicy_iff (M := Mpos)).mpr fun _ ↦ Finset.mem_univ _
  have hpineg_adm : Mneg.IsAdmissiblePolicy pineg :=
    (isAdmissiblePolicy_deterministicPolicy_iff (M := Mneg)).mpr fun _ ↦ Finset.mem_univ _
  have hpipos_val : ∀ s : Bool, Mpos.valueFn γ pipos s = 1 / (1 - γ) := fun s ↦ by
    simpa [Mpos, pipos, dpos, rpos] using
      valueFn_mkPureStepMDP_deterministic rpos 1 hrpos dpos hγ₀ hγ₁ s
  have hpipos_opt : Mpos.IsOptimalPolicy γ pipos := by
    rw [Mpos.isOptimalPolicy_iff]
    refine ⟨hpipos_adm, fun s ↦ ?_⟩
    rw [hpipos_val s, Mpos.optValueFn_def]
    refine le_antisymm (le_csSup ?_ ⟨⟨pipos, hpipos_adm⟩, hpipos_val s⟩) (csSup_le ?_ ?_)
    · refine ⟨Mpos.rewardBound / (1 - γ), ?_⟩
      rintro _ ⟨⟨π, hπ⟩, rfl⟩; exact (le_abs_self _).trans (Mpos.abs_valueFn_le hγ₀ hγ₁ hπ s)
    · exact ⟨Mpos.valueFn γ pipos s, ⟨⟨pipos, hpipos_adm⟩, rfl⟩⟩
    · rintro _ ⟨⟨π, hπ⟩, rfl⟩
      refine valueFn_le_of_expectedReward_le hγ₀ hγ₁ hπ (fun t a ha ↦ ?_) s
      rw [show Mpos.expectedReward t a ha = rpos a from
        expectedReward_mkPureStepMDP rpos 1 hrpos t a ha]
      cases a <;> norm_num [rpos]
  have hpipos_opt_neg : Mneg.IsOptimalPolicy γ pipos :=
    (hsh.isOptimalPolicy_iff pipos).mp hpipos_opt
  have hval_neg_pipos : Mneg.valueFn γ pipos true = (-1) / (1 - γ) := by
    simpa [Mneg, pipos, dpos, rneg] using
      valueFn_mkPureStepMDP_deterministic rneg 1 hrneg dpos hγ₀ hγ₁ true
  have hval_neg_pineg : Mneg.valueFn γ pineg true = 0 := by
    simpa [Mneg, pineg, dneg, rneg] using
      valueFn_mkPureStepMDP_deterministic rneg 1 hrneg dneg hγ₀ hγ₁ true
  have hle_opt : Mneg.valueFn γ pineg true ≤ Mneg.optValueFn γ true := by
    rw [Mneg.optValueFn_def]
    refine le_csSup ?_ ⟨⟨pineg, hpineg_adm⟩, rfl⟩
    refine ⟨Mneg.rewardBound / (1 - γ), ?_⟩
    rintro _ ⟨⟨π, hπ⟩, rfl⟩; exact (le_abs_self _).trans (Mneg.abs_valueFn_le hγ₀ hγ₁ hπ true)
  have heq_opt : Mneg.valueFn γ pipos true = Mneg.optValueFn γ true :=
    (Mneg.isOptimalPolicy_iff.mp hpipos_opt_neg).2 true
  have hneg_lt : (-1) / (1 - γ) < 0 := div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr hγ₁)
  linarith

end Witnesses

end CountableMDP

end ProbabilityTheory

end
