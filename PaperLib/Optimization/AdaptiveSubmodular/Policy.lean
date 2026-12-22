module

public import PaperLib.Optimization.AdaptiveSubmodular.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Adaptive Policies, Concatenation, Bernoulli Subsampling, and Convex Mixtures

This module formalizes deterministic and randomized adaptive policies over finite ground sets with
stochastic item observations, policy concatenation, Bernoulli subset sampling, and convex policy
mixtures:

* **Deterministic trees and reduced policies (`DetTree`, `DetPolicy`)**: pathwise selected sets
  `DetTree.selectedSet`, concatenation `DetTree.concat`, non-redundancy `DetTree.IsReduced`, tree
  pruning `DetTree.prune`, `Fintype (DetPolicy E O)`, final observation `DetPolicy.finalObs`, and
  leaf-consistency equivalence `DetPolicy.finalObs_eq_iff_consistentWith`.
* **Randomized policies (`AdaptivePolicy`), mixtures, and Bernoulli sampling**: expected utility
  `AdaptivePolicy.expectedUtility`, active range `AdaptivePolicy.policyRange`, feasibility
  `AdaptivePolicy.IsFeasiblePolicy`, optimal policies `AdaptivePolicy.exists_isOptimalPolicy`,
  product Bernoulli distribution `bernoulliSubsetPMF`, `AdaptivePolicy.bernoulliSample`, and convex
  mixtures `AdaptivePolicy.mix` and `AdaptivePolicy.mix3`.

## Main declarations

* `AdaptiveSubmodular.DetTree`, `AdaptiveSubmodular.DetTree.selectedSet`,
  `AdaptiveSubmodular.DetTree.concat`, `AdaptiveSubmodular.DetTree.IsReduced`,
  `AdaptiveSubmodular.DetTree.prune`, `AdaptiveSubmodular.DetPolicy`,
  `AdaptiveSubmodular.DetPolicy.selectedSet`, `AdaptiveSubmodular.DetPolicy.finalObs`,
  `AdaptiveSubmodular.DetPolicy.concat`,
  `AdaptiveSubmodular.DetPolicy.finalObs_eq_iff_consistentWith`.
* `AdaptiveSubmodular.AdaptivePolicy`, `AdaptiveSubmodular.AdaptivePolicy.expectedUtility`,
  `AdaptiveSubmodular.AdaptivePolicy.policyRange`,
  `AdaptiveSubmodular.AdaptivePolicy.IsFeasiblePolicy`,
  `AdaptiveSubmodular.AdaptivePolicy.IsOptimalPolicy`,
  `AdaptiveSubmodular.AdaptivePolicy.exists_isOptimalPolicy`,
  `AdaptiveSubmodular.bernoulliSubsetPMF`, `AdaptiveSubmodular.AdaptivePolicy.bernoulliSample`,
  `AdaptiveSubmodular.AdaptivePolicy.mix`, `AdaptiveSubmodular.AdaptivePolicy.mix3`.

## References

* Shaojie Tang, *Beyond Pointwise Submodularity: Non-Monotone Adaptive Submodular Maximization
  subject to Knapsack and $k$-System Constraints*, arXiv:2104.04853 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators NNReal ENNReal

namespace AdaptiveSubmodular

/-! ### Deterministic decision trees -/

/-- A deterministic adaptive decision tree over ground items `E` and observation alphabet `O`:
either `done` (terminate immediately) or `pick e next` (select item `e`, observe its outcome in
`O`, and continue according to `next`). -/
inductive DetTree (E O : Type*) : Type _ where
  /-- Terminate without selecting further items. -/
  | done : DetTree E O
  /-- Select item `e`, observe outcome `o : O`, and continue with `next o`. -/
  | pick (e : E) (next : O → DetTree E O) : DetTree E O

namespace DetTree

section Basic
variable {E O : Type*}

/-- Finite set of ground items selected by a decision tree `t` along full realization `φ`. -/
noncomputable def selectedSet : DetTree E O → (E → O) → Finset E
  | .done, _ => ∅
  | .pick e next, φ => by
      classical
      exact insert e ((next (φ e)).selectedSet φ)

/-- The terminal tree `done` selects no items. -/
@[simp] theorem selectedSet_done (φ : E → O) : (done : DetTree E O).selectedSet φ = ∅ := rfl

/-- Membership characterization for `(pick e next).selectedSet φ` without `[DecidableEq E]`. -/
theorem mem_selectedSet_pick_iff {e : E} {next : O → DetTree E O} {φ : E → O} {x : E} :
    x ∈ (pick e next).selectedSet φ ↔ x = e ∨ x ∈ (next (φ e)).selectedSet φ := by
  classical
  change x ∈ insert e ((next (φ e)).selectedSet φ) ↔ x = e ∨ x ∈ (next (φ e)).selectedSet φ
  exact Finset.mem_insert

/-- With `[DecidableEq E]`, `(pick e next).selectedSet φ` inserts `e` into the continuation's
selected set. -/
@[simp] theorem selectedSet_pick [DecidableEq E] (e : E) (next : O → DetTree E O) (φ : E → O) :
    (pick e next).selectedSet φ = insert e ((next (φ e)).selectedSet φ) := by
  ext x; rw [mem_selectedSet_pick_iff, Finset.mem_insert]

/-- Sequential concatenation of two deterministic decision trees: run `t₁` to termination, then run
`t₂` from that leaf. -/
def concat : DetTree E O → DetTree E O → DetTree E O
  | .done, t₂ => t₂
  | .pick e next, t₂ => .pick e (fun o ↦ concat (next o) t₂)

/-- Concatenating `done` on the left is the identity. -/
@[simp] theorem concat_done_left (t₂ : DetTree E O) : (done : DetTree E O).concat t₂ = t₂ := rfl

/-- Concatenating `pick e next` on the left pushes concatenation into every continuation branch. -/
@[simp] theorem concat_pick_left (e : E) (next : O → DetTree E O) (t₂ : DetTree E O) :
    (pick e next).concat t₂ = pick e (fun o ↦ (next o).concat t₂) := rfl

/-- Membership in `(t₁.concat t₂).selectedSet φ` holds iff membership holds in `t₁.selectedSet φ`
or `t₂.selectedSet φ`. -/
theorem mem_selectedSet_concat_iff {t₁ t₂ : DetTree E O} {φ : E → O} {x : E} :
    x ∈ (t₁.concat t₂).selectedSet φ ↔ x ∈ t₁.selectedSet φ ∨ x ∈ t₂.selectedSet φ := by
  induction t₁ with
  | done => simp
  | pick e next ih =>
    rw [concat_pick_left, mem_selectedSet_pick_iff, mem_selectedSet_pick_iff, ih, or_assoc]

/-- With `[DecidableEq E]`, concatenation takes the union of pathwise selected sets. -/
@[simp] theorem selectedSet_concat [DecidableEq E] (t₁ t₂ : DetTree E O) (φ : E → O) :
    (t₁.concat t₂).selectedSet φ = t₁.selectedSet φ ∪ t₂.selectedSet φ := by
  ext x; rw [mem_selectedSet_concat_iff, Finset.mem_union]

/-- A decision tree `t` is *reduced* relative to already-observed partial realization `ψ` when it
never re-selects an item in `ψ.dom` along any branch. -/
def IsReduced (ψ : PartialRealization E O) : DetTree E O → Prop
  | .done => True
  | .pick e next => e ∉ ψ.dom ∧ ∀ o : O, IsReduced (ψ.extend e o) (next o)

/-- `done` is reduced relative to every partial realization `ψ`. -/
@[simp] theorem isReduced_done (ψ : PartialRealization E O) :
    (done : DetTree E O).IsReduced ψ := trivial

/-- Characterization of `IsReduced` on `pick e next`. -/
@[simp] theorem isReduced_pick_iff {ψ : PartialRealization E O} {e : E} {next : O → DetTree E O} :
    (pick e next).IsReduced ψ ↔ e ∉ ψ.dom ∧ ∀ o : O, (next o).IsReduced (ψ.extend e o) := Iff.rfl

/-- Prune redundant re-selections from `t` given already-observed partial realization `ψ`: whenever
`t` attempts to pick `e ∈ ψ.dom`, follow the branch `ψ.val ⟨e, h⟩` immediately without re-picking
`e`. -/
noncomputable def prune (ψ : PartialRealization E O) : DetTree E O → DetTree E O
  | .done => .done
  | .pick e next => by
      classical
      exact if h : e ∈ ψ.dom then prune ψ (next (ψ.val ⟨e, h⟩))
        else .pick e (fun o ↦ prune (ψ.extend e o) (next o))

/-- Pruning `done` yields `done`. -/
@[simp] theorem prune_done (ψ : PartialRealization E O) :
    (done : DetTree E O).prune ψ = .done := rfl

private lemma prune_pick_of_mem {ψ : PartialRealization E O} {e : E} (he : e ∈ ψ.dom)
    (next : O → DetTree E O) : (pick e next).prune ψ = (next (ψ.val ⟨e, he⟩)).prune ψ := by
  classical
  change (if h : e ∈ ψ.dom then (next (ψ.val ⟨e, h⟩)).prune ψ else _) = _
  simp only [he, ↓reduceDIte]

private lemma prune_pick_of_notMem {ψ : PartialRealization E O} {e : E} (he : e ∉ ψ.dom)
    (next : O → DetTree E O) :
    (pick e next).prune ψ = .pick e (fun o ↦ (next o).prune (ψ.extend e o)) := by
  classical
  change (if h : e ∈ ψ.dom then (next (ψ.val ⟨e, h⟩)).prune ψ else _) = _
  simp only [he, ↓reduceDIte]

/-- Pruning any tree `t` relative to `ψ` produces a tree satisfying `IsReduced ψ`. -/
theorem isReduced_prune (ψ : PartialRealization E O) (t : DetTree E O) :
    (t.prune ψ).IsReduced ψ := by
  induction t generalizing ψ with
  | done => exact trivial
  | pick e next ih =>
    by_cases he : e ∈ ψ.dom
    · rw [prune_pick_of_mem he]; exact ih (ψ.val ⟨e, he⟩) ψ
    · rw [prune_pick_of_notMem he]; exact ⟨he, fun o ↦ ih o (ψ.extend e o)⟩

private lemma dom_union_selectedSet_prune [DecidableEq E] (t : DetTree E O)
    {ψ : PartialRealization E O} {φ : E → O} (hψ : ψ.ConsistentWith φ) :
    ψ.dom ∪ (t.prune ψ).selectedSet φ = ψ.dom ∪ t.selectedSet φ := by
  induction t generalizing ψ with
  | done => simp
  | pick e next ih =>
    by_cases he : e ∈ ψ.dom
    · have hval : ψ.val ⟨e, he⟩ = φ e := hψ ⟨e, he⟩
      rw [prune_pick_of_mem he, hval, ih (φ e) hψ, selectedSet_pick, Finset.union_insert,
        Finset.insert_eq_of_mem (Finset.mem_union_left _ he)]
    · have hext : (ψ.extend e (φ e)).ConsistentWith φ :=
        (PartialRealization.extend_consistentWith_iff he).mpr ⟨hψ, rfl⟩
      have step := ih (φ e) hext
      rw [PartialRealization.dom_extend] at step
      rw [prune_pick_of_notMem he, selectedSet_pick, selectedSet_pick, Finset.union_insert,
        Finset.union_insert, ← Finset.insert_union, step, Finset.insert_union]

/-- Pruning a tree relative to `⊥` preserves its selected set on every full realization `φ`. -/
@[simp]
theorem selectedSet_prune_bot (t : DetTree E O) (φ : E → O) :
    (t.prune ⊥).selectedSet φ = t.selectedSet φ := by
  classical
  simpa using dom_union_selectedSet_prune t (PartialRealization.bot_consistentWith φ)

private lemma ofRestrict_union_selectedSet_eq_iff_consistentWith [DecidableEq E]
    {t : DetTree E O} {ψ : PartialRealization E O} (ht : t.IsReduced ψ)
    {φ₁ φ₂ : E → O} (h₁ : ψ.ConsistentWith φ₁) (h₂ : ψ.ConsistentWith φ₂) :
    PartialRealization.ofRestrict (ψ.dom ∪ t.selectedSet φ₁) φ₁ =
        PartialRealization.ofRestrict (ψ.dom ∪ t.selectedSet φ₂) φ₂ ↔
      (PartialRealization.ofRestrict (ψ.dom ∪ t.selectedSet φ₁) φ₁).ConsistentWith φ₂ := by
  induction t generalizing ψ with
  | done =>
    simp only [selectedSet_done, Finset.union_empty]
    have hcons : (PartialRealization.ofRestrict ψ.dom φ₁).ConsistentWith φ₂ := by
      rw [PartialRealization.ofRestrict_consistentWith_iff]
      intro e he
      exact (h₁ ⟨e, he⟩).symm.trans (h₂ ⟨e, he⟩)
    have heq : PartialRealization.ofRestrict ψ.dom φ₁ = PartialRealization.ofRestrict ψ.dom φ₂ :=
      PartialRealization.eq_of_le_of_dom_subset
        (PartialRealization.le_of_dom_subset_of_consistentWith Finset.Subset.rfl hcons
          (PartialRealization.ofRestrict_consistentWith_self _ φ₂))
        Finset.Subset.rfl
    exact ⟨fun _ ↦ hcons, fun _ ↦ heq⟩
  | pick e next ih =>
    rcases ht with ⟨he, hnext⟩
    simp only [selectedSet_pick, Finset.union_insert]
    have he₁ : (ψ.extend e (φ₁ e)).ConsistentWith φ₁ :=
      (PartialRealization.extend_consistentWith_iff he).mpr ⟨h₁, rfl⟩
    constructor
    · intro heq
      rw [heq]
      exact PartialRealization.ofRestrict_consistentWith_self _ φ₂
    · intro hcons
      have he_eq : φ₁ e = φ₂ e :=
        PartialRealization.ofRestrict_consistentWith_iff.mp hcons e (Finset.mem_insert_self e _)
      have he₂ : (ψ.extend e (φ₁ e)).ConsistentWith φ₂ :=
        (PartialRealization.extend_consistentWith_iff he).mpr ⟨h₂, he_eq.symm⟩
      have step := ih (φ₁ e) (hnext (φ₁ e)) he₁ he₂
      rw [PartialRealization.dom_extend, Finset.insert_union] at step
      rw [← he_eq]
      have hres := step.mpr hcons
      rwa [Finset.insert_union] at hres

end Basic

end DetTree

/-! ### Reduced deterministic adaptive policies -/

/-- A reduced deterministic adaptive policy: a deterministic decision tree `tree` that never
re-selects an already-observed item starting from `⊥`. -/
@[ext]
structure DetPolicy (E O : Type*) where
  /-- Underlying adaptive decision tree. -/
  tree : DetTree E O
  /-- Non-redundancy invariant starting from the empty partial realization `⊥`. -/
  reduced : tree.IsReduced ⊥

namespace DetPolicy

section Basic
variable {E O : Type*}

private def isReducedEquivStep (ψ : PartialRealization E O) :
    {t : DetTree E O // t.IsReduced ψ} ≃
      Option (Σ e : {x : E // x ∉ ψ.dom},
        ∀ o : O, {t : DetTree E O // t.IsReduced (ψ.extend e.val o)}) where
  toFun
    | ⟨.done, _⟩ => none
    | ⟨.pick e next, ⟨he, hnext⟩⟩ => some ⟨⟨e, he⟩, fun o ↦ ⟨next o, hnext o⟩⟩
  invFun
    | none => ⟨.done, trivial⟩
    | some ⟨⟨e, he⟩, f⟩ => ⟨.pick e (fun o ↦ (f o).val), ⟨he, fun o ↦ (f o).property⟩⟩
  left_inv
    | ⟨.done, _⟩ => rfl
    | ⟨.pick _ _, ⟨_, _⟩⟩ => rfl
  right_inv
    | none => rfl
    | some ⟨⟨_, _⟩, _⟩ => rfl

private lemma finite_subtype_isReduced_aux [DecidableEq E] [Fintype E] [Finite O] :
    ∀ (n : ℕ) (ψ : PartialRealization E O),
      (Finset.univ \ ψ.dom).card ≤ n → Finite {t : DetTree E O // t.IsReduced ψ}
  | 0, ψ, hn => by
      have hempty : Finset.univ \ ψ.dom = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
      have hisEmpty : IsEmpty {x : E // x ∉ ψ.dom} :=
        ⟨fun ⟨x, hx⟩ ↦
          Finset.notMem_empty x (hempty ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)⟩
      exact Finite.of_equiv _ (isReducedEquivStep ψ).symm
  | n + 1, ψ, hn => by
      by_cases hle : (Finset.univ \ ψ.dom).card ≤ n
      · exact finite_subtype_isReduced_aux n ψ hle
      · have hsub : ∀ (e : {x : E // x ∉ ψ.dom}) (o : O),
            Finite {t : DetTree E O // t.IsReduced (ψ.extend e.val o)} := by
          intro ⟨e, he⟩ o
          have hmem : e ∈ Finset.univ \ ψ.dom := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he⟩
          have hsdiff : Finset.univ \ (ψ.extend e o).dom = (Finset.univ \ ψ.dom).erase e := by
            ext x
            simp only [PartialRealization.dom_extend, Finset.mem_sdiff, Finset.mem_univ, true_and,
              Finset.mem_insert, not_or, Finset.mem_erase, ne_eq]
          have hcard : (Finset.univ \ (ψ.extend e o).dom).card ≤ n := by
            rw [hsdiff, Finset.card_erase_of_mem hmem]
            omega
          exact finite_subtype_isReduced_aux n (ψ.extend e o) hcard
        exact Finite.of_equiv _ (isReducedEquivStep ψ).symm

/-- Over finite ground and observation types, the type `DetPolicy E O` is finite. -/
instance instFinite [Finite E] [Finite O] : Finite (DetPolicy E O) := by
  classical
  cases nonempty_fintype E
  have hfin : Finite {t : DetTree E O // t.IsReduced ⊥} :=
    finite_subtype_isReduced_aux (Fintype.card E) ⊥ (by simp)
  exact Finite.of_equiv {t : DetTree E O // t.IsReduced ⊥}
    { toFun := fun s ↦ ⟨s.val, s.property⟩
      invFun := fun d ↦ ⟨d.tree, d.reduced⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Over finite ground and observation types, `DetPolicy E O` carries a `Fintype` structure. -/
noncomputable instance instFintype [Fintype E] [Fintype O] : Fintype (DetPolicy E O) :=
  Fintype.ofFinite (DetPolicy E O)

/-- The trivial deterministic policy that terminates immediately without selecting any item. -/
def done : DetPolicy E O := ⟨.done, trivial⟩

/-- Deterministic policy that selects a single item `e` and then terminates. -/
def singleton (e : E) : DetPolicy E O :=
  ⟨.pick e (fun _ ↦ .done), ⟨Finset.notMem_empty e, fun _ ↦ trivial⟩⟩

/-- Set of items selected by deterministic policy `d` on full realization `φ`. -/
noncomputable def selectedSet (d : DetPolicy E O) (φ : E → O) : Finset E := d.tree.selectedSet φ

/-- Definitional formula for `DetPolicy.selectedSet`. -/
theorem selectedSet_def (d : DetPolicy E O) (φ : E → O) :
    d.selectedSet φ = d.tree.selectedSet φ := rfl

/-- `DetPolicy.done` selects the empty set on every realization. -/
@[simp] theorem selectedSet_done (φ : E → O) : (done : DetPolicy E O).selectedSet φ = ∅ := rfl

/-- `DetPolicy.singleton e` selects `{e}` on every realization. -/
@[simp] theorem selectedSet_singleton (e : E) (φ : E → O) :
    (singleton e : DetPolicy E O).selectedSet φ = {e} := by
  classical
  change (DetTree.pick e (fun _ ↦ DetTree.done)).selectedSet φ = {e}
  rw [DetTree.selectedSet_pick, DetTree.selectedSet_done, Finset.insert_empty]

/-- Final partial realization observed upon executing deterministic policy `d` on full realization
`φ`, equal to the restriction of `φ` to `d.selectedSet φ`. -/
noncomputable def finalObs (d : DetPolicy E O) (φ : E → O) : PartialRealization E O :=
  PartialRealization.ofRestrict (d.selectedSet φ) φ

/-- Definitional formula for `DetPolicy.finalObs`. -/
theorem finalObs_def (d : DetPolicy E O) (φ : E → O) :
    d.finalObs φ = PartialRealization.ofRestrict (d.selectedSet φ) φ := rfl

/-- The observed domain of `d.finalObs φ` is `d.selectedSet φ`. -/
@[simp] theorem dom_finalObs (d : DetPolicy E O) (φ : E → O) :
    (d.finalObs φ).dom = d.selectedSet φ := rfl

/-- `d.finalObs φ` is always consistent with the generating realization `φ`. -/
theorem finalObs_consistentWith_self (d : DetPolicy E O) (φ : E → O) :
    (d.finalObs φ).ConsistentWith φ := PartialRealization.ofRestrict_consistentWith_self _ φ

/-- Sequential concatenation of two reduced deterministic policies, pruned from `⊥` to preserve the
`IsReduced ⊥` invariant without changing pathwise selected sets. -/
noncomputable def concat (d₁ d₂ : DetPolicy E O) : DetPolicy E O :=
  ⟨(d₁.tree.concat d₂.tree).prune ⊥, DetTree.isReduced_prune ⊥ _⟩

/-- Membership in `(d₁.concat d₂).selectedSet φ` holds iff membership holds in `d₁.selectedSet φ`
or `d₂.selectedSet φ`. -/
theorem mem_selectedSet_concat_iff {d₁ d₂ : DetPolicy E O} {φ : E → O} {x : E} :
    x ∈ (d₁.concat d₂).selectedSet φ ↔ x ∈ d₁.selectedSet φ ∨ x ∈ d₂.selectedSet φ := by
  change x ∈ ((d₁.tree.concat d₂.tree).prune ⊥).selectedSet φ ↔ _
  rw [DetTree.selectedSet_prune_bot, DetTree.mem_selectedSet_concat_iff]; rfl

/-- With `[DecidableEq E]`, concatenating deterministic policies takes the union of their pathwise
selected sets. -/
@[simp] theorem selectedSet_concat [DecidableEq E] (d₁ d₂ : DetPolicy E O) (φ : E → O) :
    (d₁.concat d₂).selectedSet φ = d₁.selectedSet φ ∪ d₂.selectedSet φ := by
  ext x; rw [mem_selectedSet_concat_iff, Finset.mem_union]

/-- **Leaf-Consistency Equivalence**: for any reduced deterministic policy `d`, two full
realizations `φ₁` and `φ₂` induce the exact same final observed partial realization
`d.finalObs φ₁ = d.finalObs φ₂` if and only if `φ₂` is consistent with `d.finalObs φ₁`. -/
theorem finalObs_eq_iff_consistentWith {d : DetPolicy E O} {φ₁ φ₂ : E → O} :
    d.finalObs φ₁ = d.finalObs φ₂ ↔ (d.finalObs φ₁).ConsistentWith φ₂ := by
  classical
  simpa [finalObs_def, selectedSet_def] using
    DetTree.ofRestrict_union_selectedSet_eq_iff_consistentWith d.reduced
      (PartialRealization.bot_consistentWith φ₁) (PartialRealization.bot_consistentWith φ₂)

end Basic

end DetPolicy

/-! ### Randomized adaptive policies, feasibility, and optimal policies -/

/-- A randomized adaptive policy over ground set `E` and observation alphabet `O`, represented as a
probability mass function `law : PMF (DetPolicy E O)` over reduced deterministic policies. -/
@[ext]
structure AdaptivePolicy (E O : Type*) where
  /-- Probability distribution over reduced deterministic policies. -/
  law : PMF (DetPolicy E O)

namespace AdaptivePolicy

section Core
variable {E O : Type*}

/-- Embed a deterministic policy `d` as a Dirac randomized adaptive policy `PMF.pure d`. -/
noncomputable def ofDet (d : DetPolicy E O) : AdaptivePolicy E O := ⟨PMF.pure d⟩

/-- The law of `ofDet d` is `PMF.pure d`. -/
@[simp] theorem law_ofDet (d : DetPolicy E O) : (ofDet d).law = PMF.pure d := rfl

/-- Trivial adaptive policy that terminates immediately without selecting any item. -/
noncomputable def done : AdaptivePolicy E O := ofDet DetPolicy.done

/-- Adaptive policy that deterministically selects a single item `e` and terminates. -/
noncomputable def singleton (e : E) : AdaptivePolicy E O := ofDet (DetPolicy.singleton e)

/-- Independent sequential concatenation of two randomized adaptive policies `π₁` and `π₂`. -/
noncomputable def concat (π₁ π₂ : AdaptivePolicy E O) : AdaptivePolicy E O :=
  ⟨π₁.law.bind (fun d₁ ↦ π₂.law.map (fun d₂ ↦ d₁.concat d₂))⟩

/-- Definitional formula for `(π₁.concat π₂).law`. -/
theorem law_concat (π₁ π₂ : AdaptivePolicy E O) :
    (π₁.concat π₂).law = π₁.law.bind (fun d₁ ↦ π₂.law.map (fun d₂ ↦ d₁.concat d₂)) := rfl

/-- Support of `(π₁.concat π₂).law` consists of concatenations `d₁.concat d₂` from the supports of
`π₁.law` and `π₂.law`. -/
theorem mem_support_concat_iff {π₁ π₂ : AdaptivePolicy E O} {d : DetPolicy E O} :
    d ∈ (π₁.concat π₂).law.support ↔
      ∃ d₁ ∈ π₁.law.support, ∃ d₂ ∈ π₂.law.support, d₁.concat d₂ = d := by simp [concat]

/-- Expected utility `𝔼_{D ∼ π.law, Φ ∼ p}[f (D.selectedSet Φ) Φ]` of an adaptive policy `π` under
prior `p`. -/
noncomputable def expectedUtility [Fintype E] [Fintype O] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (π : AdaptivePolicy E O) : ℝ := by
  classical
  exact ∑ d : DetPolicy E O, (π.law d).toReal * ∑ φ : E → O, (p φ).toReal * f (d.selectedSet φ) φ

/-- Finite-sum formula for `expectedUtility` when `[DecidableEq E]` is available. -/
theorem expectedUtility_def [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (π : AdaptivePolicy E O) :
    π.expectedUtility f p = ∑ d : DetPolicy E O,
      (π.law d).toReal * ∑ φ : E → O, (p φ).toReal * f (d.selectedSet φ) φ := by
  unfold expectedUtility; convert rfl

/-- Expected utility of a deterministic policy `ofDet d` equals its prior expectation over `p`. -/
@[simp] theorem expectedUtility_ofDet [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (d : DetPolicy E O) :
    (ofDet d).expectedUtility f p = ∑ φ : E → O, (p φ).toReal * f (d.selectedSet φ) φ := by
  classical
  rw [expectedUtility_def]
  have hterm : ∀ d' : DetPolicy E O,
      ((PMF.pure d d').toReal * ∑ φ : E → O, (p φ).toReal * f (d'.selectedSet φ) φ) =
        if d' = d then ∑ φ : E → O, (p φ).toReal * f (d.selectedSet φ) φ else 0 := fun d' ↦ by
    by_cases hd : d' = d
    · subst hd; simp
    · simp [PMF.pure_apply, hd]
  simp only [law_ofDet, hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Decomposition of `π.expectedUtility f p` as a `π.law`-weighted average of deterministic
expected utilities `(ofDet d).expectedUtility f p` (without `[DecidableEq E]`). -/
theorem expectedUtility_eq_sum_ofDet [Fintype E] [Fintype O] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (π : AdaptivePolicy E O) :
    π.expectedUtility f p =
      ∑ d : DetPolicy E O, (π.law d).toReal * (ofDet d).expectedUtility f p := by
  classical
  rw [expectedUtility_def]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [expectedUtility_ofDet]

/-- The trivial policy `done` achieves expected utility `emptyExpected f p`. -/
@[simp] theorem expectedUtility_done [Fintype E] [Fintype O] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) : (done : AdaptivePolicy E O).expectedUtility f p = emptyExpected f p := by
  classical
  rw [done, expectedUtility_ofDet, emptyExpected_def]
  simp only [DetPolicy.selectedSet_done]

/-- The single-item policy `singleton e` achieves expected utility `singletonExpected f p e`. -/
@[simp] theorem expectedUtility_singleton [Fintype E] [Fintype O] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (e : E) :
    (singleton e).expectedUtility f p = singletonExpected f p e := by
  classical
  rw [singleton, expectedUtility_ofDet, singletonExpected_def]
  simp only [DetPolicy.selectedSet_singleton]

/-- Nonnegativity of `expectedUtility` whenever `f` is nonnegative on all subsets and
realizations. -/
theorem expectedUtility_nonneg [Fintype E] [Fintype O] {f : Finset E → (E → O) → ℝ}
    (hf : ∀ S φ, 0 ≤ f S φ) (p : PMF (E → O)) (π : AdaptivePolicy E O) :
    0 ≤ π.expectedUtility f p := by
  classical
  rw [expectedUtility_def]
  exact Finset.sum_nonneg fun d _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun φ _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf _ φ))

/-- Bilinear expansion of `(π₁.concat π₂).expectedUtility f p` over independent draws `(d₁, d₂)`
from `π₁.law` and `π₂.law`. -/
theorem expectedUtility_concat [Fintype E] [Fintype O] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (π₁ π₂ : AdaptivePolicy E O) :
    (π₁.concat π₂).expectedUtility f p =
      ∑ d₁ : DetPolicy E O, ∑ d₂ : DetPolicy E O,
        (π₁.law d₁).toReal * (π₂.law d₂).toReal * (ofDet (d₁.concat d₂)).expectedUtility f p := by
  classical
  rw [expectedUtility_eq_sum_ofDet]
  have hlaw : ∀ d : DetPolicy E O,
      ((π₁.concat π₂).law d).toReal =
        ∑ d₁ : DetPolicy E O, ∑ d₂ : DetPolicy E O,
          if d = d₁.concat d₂ then (π₁.law d₁).toReal * (π₂.law d₂).toReal else 0 := by
    intro d
    rw [law_concat, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun d₁ _ ↦ ENNReal.mul_ne_top (π₁.law.apply_ne_top d₁)
        ((π₂.law.map _).apply_ne_top d))]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_mul,
      ENNReal.toReal_sum (fun d₂ _ ↦ by
        by_cases h : d = d₁.concat d₂
        · simp [h, π₂.law.apply_ne_top d₂]
        · simp [h]),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
    by_cases h : d = d₁.concat d₂
    · simp [h]
    · simp [h]
  have hswap : ∀ d : DetPolicy E O,
      ((π₁.concat π₂).law d).toReal * (ofDet d).expectedUtility f p =
        ∑ d₁ : DetPolicy E O, ∑ d₂ : DetPolicy E O,
          if d = d₁.concat d₂ then
            (π₁.law d₁).toReal * (π₂.law d₂).toReal * (ofDet d).expectedUtility f p else 0 := by
    intro d
    rw [hlaw d, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Active ground-set support of an adaptive policy `π` under prior `p`: the finite set of items
selected with positive probability by `π` on `p.support`. -/
noncomputable def policyRange [Fintype E] [Fintype O] (p : PMF (E → O))
    (π : AdaptivePolicy E O) : Finset E := by
  classical
  exact Finset.univ.filter
    (fun e ↦ ∃ d ∈ π.law.support, ∃ φ ∈ p.support, e ∈ d.selectedSet φ)

/-- Characterization of membership in `π.policyRange p`. -/
@[simp, grind =]
theorem mem_policyRange_iff [Fintype E] [Fintype O] {p : PMF (E → O)} {π : AdaptivePolicy E O}
    {e : E} :
    e ∈ π.policyRange p ↔ ∃ d ∈ π.law.support, ∃ φ ∈ p.support, e ∈ d.selectedSet φ := by
  classical
  have hmem : e ∈ Finset.univ.filter
      (fun x ↦ ∃ d ∈ π.law.support, ∃ φ ∈ p.support, x ∈ d.selectedSet φ) ↔
      ∃ d ∈ π.law.support, ∃ φ ∈ p.support, e ∈ d.selectedSet φ := by
    simp
  unfold policyRange
  convert hmem

/-- `done` has empty `policyRange` under every prior `p`. -/
@[simp]
theorem policyRange_done [Fintype E] [Fintype O] (p : PMF (E → O)) :
    (done : AdaptivePolicy E O).policyRange p = ∅ := by
  ext e
  simp [done]

/-- If `d.selectedSet φ ⊆ S` for every `φ ∈ p.support`, then `(ofDet d).policyRange p ⊆ S`. -/
theorem policyRange_ofDet_subset [Fintype E] [Fintype O] {p : PMF (E → O)} {d : DetPolicy E O}
    {S : Finset E} (hS : ∀ φ ∈ p.support, d.selectedSet φ ⊆ S) :
    (ofDet d).policyRange p ⊆ S := by
  intro e he
  rcases mem_policyRange_iff.mp he with ⟨d', hd', φ, hφ, he_mem⟩
  rw [law_ofDet, PMF.support_pure, Set.mem_singleton_iff] at hd'
  subst hd'
  exact hS φ hφ he_mem

/-- Feasibility of an adaptive policy `π` with respect to a constraint family `ℱ : Set (Finset E)`
under prior `p`: every pathwise selected set on `π.law.support × p.support` belongs to `ℱ`. -/
def IsFeasiblePolicy (ℱ : Set (Finset E)) (p : PMF (E → O)) (π : AdaptivePolicy E O) : Prop :=
  ∀ d ∈ π.law.support, ∀ φ ∈ p.support, d.selectedSet φ ∈ ℱ

/-- Characterization of `IsFeasiblePolicy`. -/
@[simp, grind =]
theorem isFeasiblePolicy_iff {ℱ : Set (Finset E)} {p : PMF (E → O)} {π : AdaptivePolicy E O} :
    π.IsFeasiblePolicy ℱ p ↔ ∀ d ∈ π.law.support, ∀ φ ∈ p.support, d.selectedSet φ ∈ ℱ :=
  Iff.rfl

/-- Optimality of an adaptive policy `π_opt` over feasible policies in `ℱ`. -/
def IsOptimalPolicy [Fintype E] [Fintype O] (ℱ : Set (Finset E)) (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (π_opt : AdaptivePolicy E O) : Prop :=
  π_opt.IsFeasiblePolicy ℱ p ∧
    ∀ π : AdaptivePolicy E O, π.IsFeasiblePolicy ℱ p →
      π.expectedUtility f p ≤ π_opt.expectedUtility f p

/-- Characterization of `IsOptimalPolicy`. -/
@[simp, grind =]
theorem isOptimalPolicy_iff [Fintype E] [Fintype O] {ℱ : Set (Finset E)}
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} {π_opt : AdaptivePolicy E O} :
    π_opt.IsOptimalPolicy ℱ f p ↔
      π_opt.IsFeasiblePolicy ℱ p ∧
        ∀ π : AdaptivePolicy E O, π.IsFeasiblePolicy ℱ p →
          π.expectedUtility f p ≤ π_opt.expectedUtility f p :=
  Iff.rfl

/-- Whenever `∅ ∈ ℱ`, there exists an optimal adaptive policy (attained by a deterministic
policy `ofDet d_opt`) maximizing `expectedUtility f p` over all feasible randomized policies. -/
theorem exists_isOptimalPolicy [Fintype E] [Fintype O] {ℱ : Set (Finset E)} (hℱ : ∅ ∈ ℱ)
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    ∃ π_opt : AdaptivePolicy E O, π_opt.IsOptimalPolicy ℱ f p := by
  classical
  let feas : Finset (DetPolicy E O) :=
    Finset.univ.filter (fun d ↦ ∀ φ ∈ p.support, d.selectedSet φ ∈ ℱ)
  have hdone : DetPolicy.done ∈ feas := by
    simp [feas, hℱ]
  obtain ⟨d_opt, hd_mem, hd_max⟩ :=
    Finset.exists_max_image feas (fun d ↦ (ofDet d).expectedUtility f p) ⟨DetPolicy.done, hdone⟩
  refine ⟨ofDet d_opt, ?_, ?_⟩
  · intro d hd φ hφ
    rw [law_ofDet, PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    exact (Finset.mem_filter.mp hd_mem).2 φ hφ
  · intro π hπ
    rw [expectedUtility_eq_sum_ofDet]
    let M := (ofDet d_opt).expectedUtility f p
    calc
      ∑ d : DetPolicy E O, (π.law d).toReal * (ofDet d).expectedUtility f p
          ≤ ∑ d : DetPolicy E O, (π.law d).toReal * M := by
        refine Finset.sum_le_sum fun d _ ↦ ?_
        by_cases hsupp : d ∈ π.law.support
        · have hmem : d ∈ feas :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ d, fun φ hφ ↦ hπ d hsupp φ hφ⟩
          exact mul_le_mul_of_nonneg_left (hd_max d hmem) ENNReal.toReal_nonneg
        · have hz : π.law d = 0 := by
            rwa [PMF.mem_support_iff, not_not] at hsupp
          simp [hz]
      _ = (∑ d : DetPolicy E O, (π.law d).toReal) * M := by rw [← Finset.sum_mul]
      _ = M := by rw [PMF.sum_toReal_eq_one, one_mul]

end Core

end AdaptivePolicy

/-! ### Product Bernoulli subset distributions, subsampled policies, and mixtures -/

section BernoulliSubset
variable {E : Type*}

private lemma unitNNReal_le_one (σ : ℝ) :
    (⟨max 0 (min 1 σ), le_max_left 0 _⟩ : ℝ≥0) ≤ 1 := by
  change max 0 (min 1 σ) ≤ (1 : ℝ)
  exact max_le zero_le_one (min_le_left 1 σ)

private lemma coe_unitNNReal_of_mem {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    ((⟨max 0 (min 1 σ), le_max_left 0 _⟩ : ℝ≥0) : ℝ) = σ := by
  change max 0 (min 1 σ) = σ
  rw [min_eq_right h1, max_eq_right h0]

private lemma sum_powerset_bernoulliWeight (q : ℝ≥0) (hq : q ≤ 1) (U : Finset E) :
    ∑ S ∈ U.powerset, q ^ S.card * (1 - q) ^ (U.card - S.card) = 1 := by
  classical
  have hq1 : (1 - q) + q = 1 := tsub_add_cancel_of_le hq
  induction U using Finset.induction_on with
  | empty => simp
  | @insert e U he ih =>
    rw [Finset.sum_powerset_insert he, ← Finset.sum_add_distrib]
    have hstep : ∀ S ∈ U.powerset,
        q ^ S.card * (1 - q) ^ ((insert e U).card - S.card) +
          q ^ (insert e S).card * (1 - q) ^ ((insert e U).card - (insert e S).card) =
        q ^ S.card * (1 - q) ^ (U.card - S.card) := by
      intro S hS
      have hSU : S ⊆ U := Finset.mem_powerset.mp hS
      have heS : e ∉ S := fun h ↦ he (hSU h)
      have hcard : S.card ≤ U.card := Finset.card_le_card hSU
      have hsub1 : (insert e U).card - S.card = (U.card - S.card) + 1 := by
        rw [Finset.card_insert_of_notMem he]
        omega
      have hsub2 : (insert e U).card - (insert e S).card = U.card - S.card := by
        rw [Finset.card_insert_of_notMem he, Finset.card_insert_of_notMem heS]
        omega
      rw [hsub1, hsub2, Finset.card_insert_of_notMem heS, pow_succ, pow_succ]
      calc
        q ^ S.card * ((1 - q) ^ (U.card - S.card) * (1 - q)) +
            q ^ S.card * q * (1 - q) ^ (U.card - S.card)
          = q ^ S.card * (1 - q) ^ (U.card - S.card) * ((1 - q) + q) := by ring
        _ = q ^ S.card * (1 - q) ^ (U.card - S.card) := by rw [hq1, mul_one]
    rw [Finset.sum_congr rfl hstep, ih]

/-- Clamped product Bernoulli distribution on `Finset E` with inclusion parameter
`q = max 0 (min 1 σ)`, assigning probability `q ^ |S| * (1 - q) ^ (|E| - |S|)` to each subset
`S : Finset E`. -/
noncomputable def bernoulliSubsetPMF [Fintype E] (σ : ℝ) : PMF (Finset E) :=
  let q : ℝ≥0 := ⟨max 0 (min 1 σ), le_max_left 0 _⟩
  PMF.ofFintype (fun S : Finset E ↦
    (((q ^ S.card * (1 - q) ^ (Fintype.card E - S.card)) : ℝ≥0) : ℝ≥0∞)) (by
    rw [← Finset.powerset_univ]
    have hsum := sum_powerset_bernoulliWeight q (unitNNReal_le_one σ) (Finset.univ : Finset E)
    rw [Finset.card_univ] at hsum
    exact_mod_cast hsum)

/-- Real point mass of `bernoulliSubsetPMF σ` for `σ ∈ [0, 1]`. -/
theorem bernoulliSubsetPMF_toReal [Fintype E] {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (S : Finset E) :
    (bernoulliSubsetPMF σ S).toReal = σ ^ S.card * (1 - σ) ^ (Fintype.card E - S.card) := by
  let q : ℝ≥0 := ⟨max 0 (min 1 σ), le_max_left 0 _⟩
  have hq : (q : ℝ) = σ := coe_unitNNReal_of_mem h0 h1
  have hq_le : q ≤ 1 := unitNNReal_le_one σ
  have h1q : ((1 - q : ℝ≥0) : ℝ) = 1 - σ := by
    rw [NNReal.coe_sub hq_le, NNReal.coe_one, hq]
  change ((((q ^ S.card * (1 - q) ^ (Fintype.card E - S.card)) : ℝ≥0) : ℝ≥0∞)).toReal = _
  rw [ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_pow, hq, h1q]

/-- Pushing `bernoulliSubsetPMF σ` forward along set complement `S ↦ Finset.univ \ S` yields
`bernoulliSubsetPMF (1 - σ)` whenever `0 ≤ σ ≤ 1`. -/
theorem bernoulliSubsetPMF_map_compl [Fintype E] [DecidableEq E] {σ : ℝ} (h0 : 0 ≤ σ)
    (h1 : σ ≤ 1) :
    (bernoulliSubsetPMF σ).map (fun S : Finset E ↦ Finset.univ \ S) =
      bernoulliSubsetPMF (1 - σ) := by
  ext T
  rw [PMF.map_apply, tsum_fintype]
  have hinv : ∀ S : Finset E, T = Finset.univ \ S ↔ S = Finset.univ \ T := by
    intro S
    constructor <;> (rintro rfl; ext x; simp)
  simp_rw [hinv]
  rw [Finset.sum_ite_eq' Finset.univ (Finset.univ \ T)]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hnt1 : bernoulliSubsetPMF σ (Finset.univ \ T) ≠ ⊤ :=
    (bernoulliSubsetPMF σ).apply_ne_top (Finset.univ \ T)
  have hnt2 : bernoulliSubsetPMF (1 - σ) T ≠ ⊤ :=
    (bernoulliSubsetPMF (1 - σ)).apply_ne_top T
  rw [← ENNReal.toReal_eq_toReal_iff' hnt1 hnt2,
    bernoulliSubsetPMF_toReal h0 h1,
    bernoulliSubsetPMF_toReal (sub_nonneg.mpr h1) (sub_le_self _ h0)]
  have hcard1 : (Finset.univ \ T).card = Fintype.card E - T.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ]
  have hle : T.card ≤ Fintype.card E := Finset.card_le_univ T
  have hcard2 : Fintype.card E - (Finset.univ \ T).card = T.card := by omega
  rw [hcard2, hcard1, sub_sub_cancel, mul_comm]

/-- Symmetry of `bernoulliSubsetPMF` at parameter `1 / 2`. -/
theorem bernoulliSubsetPMF_one_sub_half [Fintype E] :
    bernoulliSubsetPMF (E := E) (1 - 1 / 2) = bernoulliSubsetPMF (1 / 2) := by
  congr 1
  norm_num

/-- Conditional independent-coin decomposition of any expectation under `bernoulliSubsetPMF σ`:
splitting on whether `e ∈ S` factors out the marginal `σ` vs `1 - σ` coin at `e` from the
product Bernoulli weight on `Finset.univ.erase e`. -/
theorem sum_bernoulliSubsetPMF_mul [Fintype E] [DecidableEq E] {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1)
    (e : E) (g : Finset E → ℝ) :
    ∑ S : Finset E, (bernoulliSubsetPMF σ S).toReal * g S =
      ∑ T ∈ (Finset.univ.erase e).powerset,
        (σ ^ T.card * (1 - σ) ^ ((Finset.univ.erase e).card - T.card)) *
          (σ * g (insert e T) + (1 - σ) * g T) := by
  have huniv : (Finset.univ : Finset (Finset E)) =
      (insert e (Finset.univ.erase e)).powerset := by
    rw [Finset.insert_erase (Finset.mem_univ e), Finset.powerset_univ]
  rw [huniv, Finset.sum_powerset_insert (Finset.notMem_erase e Finset.univ),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hTU : T ⊆ Finset.univ.erase e := Finset.mem_powerset.mp hT
  have heT : e ∉ T := fun h ↦ Finset.notMem_erase e Finset.univ (hTU h)
  have hcardU : (Finset.univ.erase e).card + 1 = Fintype.card E := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ e), ← Finset.card_univ]
    have hpos : 1 ≤ (Finset.univ : Finset E).card :=
      Finset.card_pos.mpr ⟨e, Finset.mem_univ e⟩
    omega
  have hcardT : T.card ≤ (Finset.univ.erase e).card := Finset.card_le_card hTU
  have hsub1 : Fintype.card E - T.card = ((Finset.univ.erase e).card - T.card) + 1 := by omega
  have hsub2 : Fintype.card E - (insert e T).card = (Finset.univ.erase e).card - T.card := by
    rw [Finset.card_insert_of_notMem heT]
    omega
  rw [bernoulliSubsetPMF_toReal h0 h1 T, bernoulliSubsetPMF_toReal h0 h1 (insert e T),
    hsub1, hsub2, Finset.card_insert_of_notMem heT, pow_succ, pow_succ]
  ring

end BernoulliSubset

namespace AdaptivePolicy

section SamplingAndMixtures
variable {E O : Type*}

private lemma toReal_map_eq_sum [DecidableEq (DetPolicy E O)] {α : Type*} [Fintype α]
    (μ : PMF α) (k : α → DetPolicy E O) (d : DetPolicy E O) :
    ((μ.map k) d).toReal = ∑ a : α, if d = k a then (μ a).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun a _ ↦ by
      by_cases h : d = k a
      · simp [h, μ.apply_ne_top a]
      · simp [h])]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs <;> rfl

private lemma map_expectedUtility_eq [Fintype E] [Fintype O] {α : Type*} [Fintype α]
    (μ : PMF α) (k : α → DetPolicy E O) (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    (⟨μ.map k⟩ : AdaptivePolicy E O).expectedUtility f p =
      ∑ a : α, (μ a).toReal * (ofDet (k a)).expectedUtility f p := by
  classical
  rw [expectedUtility_eq_sum_ofDet]
  simp_rw [toReal_map_eq_sum (μ := μ) (k := k), Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Randomized adaptive policy obtained by drawing `S ∼ bernoulliSubsetPMF σ` and executing the
deterministic policy `build S`. -/
noncomputable def bernoulliSample [Fintype E] (σ : ℝ) (build : Finset E → DetPolicy E O) :
    AdaptivePolicy E O :=
  ⟨(bernoulliSubsetPMF σ).map build⟩

/-- Expected utility of `bernoulliSample σ build` expands as a `bernoulliSubsetPMF σ`-weighted sum
over `S : Finset E`. -/
theorem expectedUtility_bernoulliSample [Fintype E] [Fintype O] (σ : ℝ)
    (build : Finset E → DetPolicy E O) (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    (bernoulliSample σ build).expectedUtility f p =
      ∑ S : Finset E, (bernoulliSubsetPMF σ S).toReal * (ofDet (build S)).expectedUtility f p :=
  map_expectedUtility_eq (bernoulliSubsetPMF σ) build f p

/-- `bernoulliSample σ build` is feasible in `ℱ` whenever every `build S` selects subsets in `ℱ` on
`p.support`. -/
theorem isFeasiblePolicy_bernoulliSample [Fintype E] {ℱ : Set (Finset E)} {p : PMF (E → O)}
    (σ : ℝ) {build : Finset E → DetPolicy E O}
    (hbuild : ∀ S : Finset E, ∀ φ ∈ p.support, (build S).selectedSet φ ∈ ℱ) :
    (bernoulliSample σ build).IsFeasiblePolicy ℱ p := by
  intro d hd φ hφ
  simp only [bernoulliSample, PMF.mem_support_map_iff] at hd
  rcases hd with ⟨S, _, rfl⟩
  exact hbuild S φ hφ

/-- If every `build S` only selects elements inside `U` on `p.support`, then
`(bernoulliSample σ build).policyRange p ⊆ U`. -/
theorem policyRange_bernoulliSample_subset [Fintype E] [Fintype O] {p : PMF (E → O)} (σ : ℝ)
    {build : Finset E → DetPolicy E O} {U : Finset E}
    (hU : ∀ S : Finset E, ∀ φ ∈ p.support, (build S).selectedSet φ ⊆ U) :
    (bernoulliSample σ build).policyRange p ⊆ U := by
  intro e he
  rcases mem_policyRange_iff.mp he with ⟨d, hd, φ, hφ, he_mem⟩
  simp only [bernoulliSample, PMF.mem_support_map_iff] at hd
  rcases hd with ⟨S, _, rfl⟩
  exact hU S φ hφ he_mem

/-- Complement symmetry for `bernoulliSample`: for `0 ≤ δ₀ ≤ 1`, sampling with parameter `1 - δ₀`
is equivalent to sampling `S ∼ bernoulliSubsetPMF δ₀` and building on the complement of `S`. -/
theorem bernoulliSample_one_sub_eq_map_compl [Fintype E] {δ₀ : ℝ} (h0 : 0 ≤ δ₀) (h1 : δ₀ ≤ 1)
    (build : Finset E → DetPolicy E O) :
    bernoulliSample (1 - δ₀) build =
      ⟨(bernoulliSubsetPMF δ₀).map (fun S ↦ build (by classical exact Finset.univ \ S))⟩ := by
  classical
  ext d : 2
  have hcompl := bernoulliSubsetPMF_map_compl (E := E) h0 h1
  have hlaw : (bernoulliSample (1 - δ₀) build).law =
      ((bernoulliSubsetPMF δ₀).map (fun S : Finset E ↦ Finset.univ \ S)).map build := by
    rw [bernoulliSample, hcompl]
  rw [hlaw, PMF.map_comp]
  rfl

private lemma expectedUtility_concat_map [Fintype E] [Fintype O] (πa : AdaptivePolicy E O)
    (μ : PMF (Finset E)) (k : Finset E → DetPolicy E O) (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) :
    (πa.concat ⟨μ.map k⟩).expectedUtility f p =
      ∑ S : Finset E, (μ S).toReal * (πa.concat (ofDet (k S))).expectedUtility f p := by
  classical
  have honce : ∀ S : Finset E, (πa.concat (ofDet (k S))).expectedUtility f p =
      ∑ d₁ : DetPolicy E O, (πa.law d₁).toReal * (ofDet (d₁.concat (k S))).expectedUtility f p := by
    intro S
    rw [expectedUtility_concat]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    have hterm : ∀ d₂ : DetPolicy E O,
        (πa.law d₁).toReal * ((ofDet (k S)).law d₂).toReal *
            (ofDet (d₁.concat d₂)).expectedUtility f p =
          if d₂ = k S then
            (πa.law d₁).toReal * (ofDet (d₁.concat (k S))).expectedUtility f p else 0 := by
      intro d₂
      by_cases hd : d₂ = k S
      · subst hd; simp
      · simp [PMF.pure_apply, hd]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hRHS : (∑ S : Finset E, (μ S).toReal * (πa.concat (ofDet (k S))).expectedUtility f p) =
      ∑ d₁ : DetPolicy E O, ∑ S : Finset E,
        (μ S).toReal * ((πa.law d₁).toReal * (ofDet (d₁.concat (k S))).expectedUtility f p) := by
    rw [← Finset.sum_comm]
    exact Finset.sum_congr rfl fun S _ ↦ by rw [honce S, Finset.mul_sum]
  rw [expectedUtility_concat, hRHS]
  refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
  have hstep : ∀ d₂ : DetPolicy E O,
      (πa.law d₁).toReal * ((μ.map k) d₂).toReal * (ofDet (d₁.concat d₂)).expectedUtility f p =
        ∑ S : Finset E, if d₂ = k S then
          (μ S).toReal * ((πa.law d₁).toReal * (ofDet (d₁.concat d₂)).expectedUtility f p)
        else 0 := fun d₂ ↦ by
    rw [toReal_map_eq_sum (μ := μ) (k := k), Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> ring
  have hsum_d2 : (∑ d₂ : DetPolicy E O,
      (πa.law d₁).toReal * ((μ.map k) d₂).toReal * (ofDet (d₁.concat d₂)).expectedUtility f p) =
      ∑ d₂ : DetPolicy E O, ∑ S : Finset E, if d₂ = k S then
        (μ S).toReal * ((πa.law d₁).toReal * (ofDet (d₁.concat d₂)).expectedUtility f p)
      else 0 := Finset.sum_congr rfl fun d₂ _ ↦ hstep d₂
  rw [hsum_d2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Paired complement identity for concatenated Bernoulli-sampled policies: for `0 ≤ δ₀ ≤ 1`, the
sum of expected utilities at parameters `δ₀` and `1 - δ₀` equals the `bernoulliSubsetPMF δ₀`
expectation of the paired deterministic concatenations on `S` and `Finset.univ \ S`. -/
theorem expectedUtility_concat_bernoulliSample_add_one_sub [Fintype E] [Fintype O] {δ₀ : ℝ}
    (h0 : 0 ≤ δ₀) (h1 : δ₀ ≤ 1) (πa : AdaptivePolicy E O) (build : Finset E → DetPolicy E O)
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    (πa.concat (bernoulliSample δ₀ build)).expectedUtility f p +
        (πa.concat (bernoulliSample (1 - δ₀) build)).expectedUtility f p =
      ∑ S : Finset E, (bernoulliSubsetPMF δ₀ S).toReal *
        ((πa.concat (ofDet (build S))).expectedUtility f p +
          (πa.concat (ofDet
            (build (by classical exact Finset.univ \ S)))).expectedUtility f p) := by
  rw [bernoulliSample_one_sub_eq_map_compl h0 h1 build]
  change (πa.concat ⟨(bernoulliSubsetPMF δ₀).map build⟩).expectedUtility f p +
      (πa.concat ⟨(bernoulliSubsetPMF δ₀).map _⟩).expectedUtility f p = _
  rw [expectedUtility_concat_map, expectedUtility_concat_map, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun S _ ↦ (mul_add _ _ _).symm

/-- Binary convex mixture `δ • π₁ + (1 - δ) • π₂` of two adaptive policies (clamping `δ` to
`[0, 1]` outside the unit interval). -/
noncomputable def mix (δ : ℝ) (π₁ π₂ : AdaptivePolicy E O) : AdaptivePolicy E O :=
  let q : ℝ≥0 := ⟨max 0 (min 1 δ), le_max_left 0 _⟩
  let w : PMF Bool := PMF.ofFintype
    (fun b : Bool ↦ (((if b then q else 1 - q) : ℝ≥0) : ℝ≥0∞)) (by
      have hq : q ≤ 1 := unitNNReal_le_one δ
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.coe_add, add_tsub_cancel_of_le hq, ENNReal.coe_one])
  ⟨w.bind (fun b ↦ if b then π₁.law else π₂.law)⟩

private lemma mix_law_toReal {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (π₁ π₂ : AdaptivePolicy E O) (d : DetPolicy E O) :
    ((mix δ π₁ π₂).law d).toReal = δ * (π₁.law d).toReal + (1 - δ) * (π₂.law d).toReal := by
  let q : ℝ≥0 := ⟨max 0 (min 1 δ), le_max_left 0 _⟩
  have hq : (q : ℝ) = δ := coe_unitNNReal_of_mem h0 h1
  have hq_le : q ≤ 1 := unitNNReal_le_one δ
  have h1q : ((1 - q : ℝ≥0) : ℝ) = 1 - δ := by
    rw [NNReal.coe_sub hq_le, NNReal.coe_one, hq]
  simp only [mix]
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  have hnt1 : (((q : ℝ≥0) : ℝ≥0∞)) * π₁.law d ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (π₁.law.apply_ne_top d)
  have hnt2 : (((1 - q : ℝ≥0) : ℝ≥0∞)) * π₂.law d ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (π₂.law.apply_ne_top d)
  simp only [PMF.ofFintype_apply, ↓reduceIte, Bool.false_eq_true]
  rw [ENNReal.toReal_add hnt1 hnt2, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, ENNReal.coe_toReal, hq, h1q]

/-- Expected utility of `mix δ π₁ π₂` for `0 ≤ δ ≤ 1` is the convex combination of the two
expected utilities. -/
@[simp]
theorem expectedUtility_mix [Fintype E] [Fintype O] {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (π₁ π₂ : AdaptivePolicy E O) (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    (mix δ π₁ π₂).expectedUtility f p =
      δ * π₁.expectedUtility f p + (1 - δ) * π₂.expectedUtility f p := by
  rw [expectedUtility_eq_sum_ofDet, expectedUtility_eq_sum_ofDet, expectedUtility_eq_sum_ofDet,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [mix_law_toReal h0 h1 π₁ π₂ d]
  ring

/-- Binary mixture `mix δ π₁ π₂` preserves feasibility in `ℱ`. -/
theorem isFeasiblePolicy_mix {ℱ : Set (Finset E)} {p : PMF (E → O)} (δ : ℝ)
    {π₁ π₂ : AdaptivePolicy E O} (h₁ : π₁.IsFeasiblePolicy ℱ p) (h₂ : π₂.IsFeasiblePolicy ℱ p) :
    (mix δ π₁ π₂).IsFeasiblePolicy ℱ p := by
  intro d hd φ hφ
  simp only [mix] at hd
  rw [PMF.mem_support_bind_iff] at hd
  rcases hd with ⟨b, _, hb⟩
  cases b
  · exact h₂ d hb φ hφ
  · exact h₁ d hb φ hφ

/-- Ternary convex mixture `δ₁ • π₁ + δ₂ • π₂ + (1 - δ₁ - δ₂) • π₃` of three adaptive policies
(clamped so weights always lie in the probability simplex). -/
noncomputable def mix3 (δ₁ δ₂ : ℝ) (π₁ π₂ π₃ : AdaptivePolicy E O) : AdaptivePolicy E O :=
  let q₁ : ℝ≥0 := ⟨max 0 (min 1 δ₁), le_max_left 0 _⟩
  let q₂ : ℝ≥0 := ⟨max 0 (min (1 - (q₁ : ℝ)) δ₂), le_max_left 0 _⟩
  let q₃ : ℝ≥0 := 1 - q₁ - q₂
  let w : PMF (Fin 3) := PMF.ofFintype (fun i : Fin 3 ↦
    match i with
    | ⟨0, _⟩ => (q₁ : ℝ≥0∞)
    | ⟨1, _⟩ => (q₂ : ℝ≥0∞)
    | ⟨2, _⟩ => (q₃ : ℝ≥0∞)) (by
    have hq₁ : q₁ ≤ 1 := unitNNReal_le_one δ₁
    have hq₂ : q₂ ≤ 1 - q₁ := by
      rw [← NNReal.coe_le_coe, NNReal.coe_sub hq₁, NNReal.coe_one]
      exact max_le (sub_nonneg.mpr hq₁) (min_le_left _ _)
    rw [Fin.sum_univ_three]
    change (q₁ : ℝ≥0∞) + (q₂ : ℝ≥0∞) + (q₃ : ℝ≥0∞) = 1
    rw [← ENNReal.coe_add, ← ENNReal.coe_add]
    have hsum : q₁ + q₂ + q₃ = 1 := by
      dsimp only [q₃]
      rw [add_assoc, add_tsub_cancel_of_le hq₂, add_tsub_cancel_of_le hq₁]
    rw [hsum, ENNReal.coe_one])
  ⟨w.bind (fun i ↦
    match i with
    | ⟨0, _⟩ => π₁.law
    | ⟨1, _⟩ => π₂.law
    | ⟨2, _⟩ => π₃.law)⟩

private lemma mix3_law_toReal {δ₁ δ₂ : ℝ} (h1 : 0 ≤ δ₁) (h2 : 0 ≤ δ₂) (h12 : δ₁ + δ₂ ≤ 1)
    (π₁ π₂ π₃ : AdaptivePolicy E O) (d : DetPolicy E O) :
    ((mix3 δ₁ δ₂ π₁ π₂ π₃).law d).toReal =
      δ₁ * (π₁.law d).toReal + δ₂ * (π₂.law d).toReal + (1 - δ₁ - δ₂) * (π₃.law d).toReal := by
  have hd1_le : δ₁ ≤ 1 := by linarith
  let q₁ : ℝ≥0 := ⟨max 0 (min 1 δ₁), le_max_left 0 _⟩
  have hq₁_coe : (q₁ : ℝ) = δ₁ := coe_unitNNReal_of_mem h1 hd1_le
  have hq₁ : q₁ ≤ 1 := unitNNReal_le_one δ₁
  have hd2_le : δ₂ ≤ 1 - (q₁ : ℝ) := by linarith [hq₁_coe]
  let q₂ : ℝ≥0 := ⟨max 0 (min (1 - (q₁ : ℝ)) δ₂), le_max_left 0 _⟩
  have hq₂_coe : (q₂ : ℝ) = δ₂ := by
    change max 0 (min (1 - (q₁ : ℝ)) δ₂) = δ₂
    rw [min_eq_right hd2_le, max_eq_right h2]
  have hq₂ : q₂ ≤ 1 - q₁ := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sub hq₁, NNReal.coe_one, hq₁_coe, hq₂_coe]
    linarith
  have hq₃_coe : ((1 - q₁ - q₂ : ℝ≥0) : ℝ) = 1 - δ₁ - δ₂ := by
    rw [NNReal.coe_sub hq₂, NNReal.coe_sub hq₁, NNReal.coe_one, hq₁_coe, hq₂_coe]
  simp only [mix3]
  rw [PMF.bind_apply, tsum_fintype, Fin.sum_univ_three]
  simp only [PMF.ofFintype_apply]
  have h0_nt : (q₁ : ℝ≥0∞) * π₁.law d ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (π₁.law.apply_ne_top d)
  have h1_nt : (q₂ : ℝ≥0∞) * π₂.law d ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (π₂.law.apply_ne_top d)
  have h2_nt : ((1 - q₁ - q₂ : ℝ≥0) : ℝ≥0∞) * π₃.law d ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (π₃.law.apply_ne_top d)
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h0_nt, h1_nt⟩) h2_nt,
    ENNReal.toReal_add h0_nt h1_nt, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, ENNReal.coe_toReal, ENNReal.coe_toReal, hq₁_coe, hq₂_coe, hq₃_coe]

/-- Expected utility of `mix3 δ₁ δ₂ π₁ π₂ π₃` for `0 ≤ δ₁`, `0 ≤ δ₂`, and `δ₁ + δ₂ ≤ 1`. -/
@[simp]
theorem expectedUtility_mix3 [Fintype E] [Fintype O] {δ₁ δ₂ : ℝ} (h1 : 0 ≤ δ₁) (h2 : 0 ≤ δ₂)
    (h12 : δ₁ + δ₂ ≤ 1) (π₁ π₂ π₃ : AdaptivePolicy E O) (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) :
    (mix3 δ₁ δ₂ π₁ π₂ π₃).expectedUtility f p =
      δ₁ * π₁.expectedUtility f p + δ₂ * π₂.expectedUtility f p +
        (1 - δ₁ - δ₂) * π₃.expectedUtility f p := by
  rw [expectedUtility_eq_sum_ofDet, expectedUtility_eq_sum_ofDet, expectedUtility_eq_sum_ofDet,
    expectedUtility_eq_sum_ofDet, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [mix3_law_toReal h1 h2 h12 π₁ π₂ π₃ d]
  ring

/-- Ternary mixture `mix3 δ₁ δ₂ π₁ π₂ π₃` preserves feasibility in `ℱ`. -/
theorem isFeasiblePolicy_mix3 {ℱ : Set (Finset E)} {p : PMF (E → O)} (δ₁ δ₂ : ℝ)
    {π₁ π₂ π₃ : AdaptivePolicy E O} (h₁ : π₁.IsFeasiblePolicy ℱ p)
    (h₂ : π₂.IsFeasiblePolicy ℱ p) (h₃ : π₃.IsFeasiblePolicy ℱ p) :
    (mix3 δ₁ δ₂ π₁ π₂ π₃).IsFeasiblePolicy ℱ p := by
  intro d hd φ hφ
  simp only [mix3] at hd
  rw [PMF.mem_support_bind_iff] at hd
  rcases hd with ⟨i, _, hi⟩
  match i with
  | ⟨0, _⟩ => exact h₁ d hi φ hφ
  | ⟨1, _⟩ => exact h₂ d hi φ hφ
  | ⟨2, _⟩ => exact h₃ d hi φ hφ

/-- When `π₂ = π₃` and `(δ₁, δ₂)` lies in the simplex (`0 ≤ δ₁`, `0 ≤ δ₂`, `δ₁ + δ₂ ≤ 1`),
`mix3 δ₁ δ₂ π₁ π₂ π₃` collapses to `mix δ₁ π₁ π₂`. -/
theorem mix3_eq_mix_of_eq {δ₁ δ₂ : ℝ} (h1 : 0 ≤ δ₁) (h2 : 0 ≤ δ₂) (h12 : δ₁ + δ₂ ≤ 1)
    (π₁ : AdaptivePolicy E O) {π₂ π₃ : AdaptivePolicy E O} (heq : π₂ = π₃) :
    mix3 δ₁ δ₂ π₁ π₂ π₃ = mix δ₁ π₁ π₂ := by
  subst heq
  have hd1_le : δ₁ ≤ 1 := by linarith
  ext d : 2
  have hne1 : ((mix3 δ₁ δ₂ π₁ π₂ π₂).law d) ≠ ⊤ := PMF.apply_ne_top _ d
  have hne2 : ((mix δ₁ π₁ π₂).law d) ≠ ⊤ := PMF.apply_ne_top _ d
  rw [← ENNReal.toReal_eq_toReal_iff' hne1 hne2, mix3_law_toReal h1 h2 h12 π₁ π₂ π₂ d,
    mix_law_toReal h1 hd1_le π₁ π₂ d]
  ring

end SamplingAndMixtures

end AdaptivePolicy

end AdaptiveSubmodular
