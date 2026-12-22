/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.LeftRightNhds

import Mathlib.Topology.Instances.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jump-Continuous (Regulated) Fluxes and Continuous Monotone Graph Parametrizations

This module develops the general theory of jump-continuous (regulated) vector-valued functions
$\varphi : \mathbb{R} \to E$ and continuous monotone parametrizations of their completed
multivalued graphs.

A function $\varphi : \mathbb{R} \to E$ is *jump-continuous* (`ConservationLaw.IsJumpContinuous`)
if it admits finite left and right limits at every point $u_0 \in \mathbb{R}$. We establish the
basic algebraic and topological closure properties, countability of the discontinuity set,
local boundedness on compact intervals, and strong Borel measurability (with no separability
assumption on $E$). For normed real vector spaces $E$, we prove the existence of a 1-Lipschitz,
monotone, coercive parametrization $(b, g) : \mathbb{R} \to \mathbb{R} \times E$ of the
completed graph $\overline{\varphi}(u) = [\varphi(u-), \varphi(u)] \cup [\varphi(u), \varphi(u+)]$
with explicit piecewise-affine interpolation on each jump fiber.

## Main declarations

* `ConservationLaw.IsJumpContinuous`, `ConservationLaw.leftLimit`, `ConservationLaw.rightLimit`,
  `ConservationLaw.jumpDiscontSet`: jump-continuity predicate, one-sided limits, and
  discontinuity set, with `_def`, `_iff`, and continuity characterization lemmas.
* `ConservationLaw.isJumpContinuous_of_continuous`, `ConservationLaw.IsJumpContinuous.neg`,
  `ConservationLaw.IsJumpContinuous.comp_neg`, `ConservationLaw.IsJumpContinuous.add`,
  `ConservationLaw.IsJumpContinuous.smul`, `ConservationLaw.IsJumpContinuous.add_shift`:
  closure properties of jump-continuous functions and their one-sided limits.
* `ConservationLaw.IsJumpContinuous.countable_jumpDiscontSet`: countability of the discontinuity
  set of a jump-continuous function into any metric space.
* `ConservationLaw.IsJumpContinuous.locallyBounded`: uniform norm bound on every compact
  interval $[a, b]$.
* `ConservationLaw.IsJumpContinuous.stronglyMeasurable`: strong Borel measurability via
  pointwise approximation by finite measurable step functions.
* `ConservationLaw.IsJumpGraphParam`: predicate characterizing a 1-Lipschitz monotone coercive
  continuous parametrization $(b, g)$ of the completed graph of $\varphi$, together with
  projection lemmas, surjectivity (`IsJumpGraphParam.surjective_b`), and reflection invariance
  (`IsJumpGraphParam.reflect`).
* `ConservationLaw.exists_continuous_monotone_graph_parametrization`: existence of a continuous
  monotone graph parametrization with $v - c \le b(v) \le v$, singleton fibers at continuity
  points, and explicit piecewise-affine interpolation on each jump interval $[a, d]$.
* `ConservationLaw.exists_isJumpContinuous_real`,
  `ConservationLaw.exists_isJumpContinuous_discontinuous_real`,
  `ConservationLaw.exists_not_isJumpContinuous_real`,
  `ConservationLaw.exists_isJumpGraphParam_real`,
  `ConservationLaw.exists_not_isJumpGraphParam_real`: positive and negative witnesses on
  $\mathbb{R}$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace ConservationLaw

/-! ### Finite fold order helpers -/

private lemma le_fold_max_of_mem {α : Type*} (s : Finset α) (f : α → ℝ)
    (init : ℝ) {x : α} (hx : x ∈ s) :
    f x ≤ s.fold max init f := by
  classical
  induction s using Finset.induction_on with
  | empty => cases hx
  | @insert y t hyt ih =>
    rw [Finset.fold_insert hyt]
    rcases Finset.mem_insert.1 hx with rfl | hxt
    · exact le_max_left _ _
    · exact (ih hxt).trans (le_max_right _ _)

private lemma init_le_fold_max {α : Type*} (s : Finset α) (f : α → ℝ) (init : ℝ) :
    init ≤ s.fold max init f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert y t hyt ih =>
    rw [Finset.fold_insert hyt]
    exact ih.trans (le_max_right _ _)

private lemma fold_max_lt {α : Type*} (s : Finset α) (f : α → ℝ)
    {init bound : ℝ} (hinit : init < bound) (hs : ∀ x ∈ s, f x < bound) :
    s.fold max init f < bound := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hinit
  | @insert y t hyt ih =>
    rw [Finset.fold_insert hyt]
    exact max_lt (hs y (Finset.mem_insert_self y t))
      (ih fun z hz ↦ hs z (Finset.mem_insert_of_mem hz))

private lemma fold_min_le_of_mem {α : Type*} (s : Finset α) (f : α → ℝ)
    (init : ℝ) {x : α} (hx : x ∈ s) :
    s.fold min init f ≤ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => cases hx
  | @insert y t hyt ih =>
    rw [Finset.fold_insert hyt]
    rcases Finset.mem_insert.1 hx with rfl | hxt
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hxt)

private lemma fold_min_le_init {α : Type*} (s : Finset α) (f : α → ℝ) (init : ℝ) :
    s.fold min init f ≤ init := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert y t hyt ih =>
    rw [Finset.fold_insert hyt]
    exact (min_le_right _ _).trans ih

private lemma lt_fold_min {α : Type*} (s : Finset α) (f : α → ℝ)
    {init bound : ℝ} (hinit : bound < init) (hs : ∀ x ∈ s, bound < f x) :
    bound < s.fold min init f := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hinit
  | @insert y t hyt ih =>
    rw [Finset.fold_insert hyt]
    exact lt_min (hs y (Finset.mem_insert_self y t))
      (ih fun z hz ↦ hs z (Finset.mem_insert_of_mem hz))

/-! ### Jump-continuous functions, one-sided limits, and discontinuity set -/

section Topological

variable {E : Type*} [TopologicalSpace E]

/-- A function `φ : ℝ → E` is jump-continuous (regulated) if it has finite left and right limits
at every point `u₀ : ℝ`. -/
def IsJumpContinuous (φ : ℝ → E) : Prop :=
  ∀ u₀ : ℝ, (∃ lL : E, Tendsto φ (𝓝[<] u₀) (𝓝 lL)) ∧
    (∃ lR : E, Tendsto φ (𝓝[>] u₀) (𝓝 lR))

/-- Unfolding lemma for `IsJumpContinuous`. -/
theorem isJumpContinuous_def (φ : ℝ → E) :
    IsJumpContinuous φ =
      (∀ u₀ : ℝ, (∃ lL : E, Tendsto φ (𝓝[<] u₀) (𝓝 lL)) ∧
        (∃ lR : E, Tendsto φ (𝓝[>] u₀) (𝓝 lR))) :=
  rfl

/-- Characterization of `IsJumpContinuous` in terms of existence of one-sided limits. -/
theorem isJumpContinuous_iff {φ : ℝ → E} :
    IsJumpContinuous φ ↔
      ∀ u₀ : ℝ, (∃ lL : E, Tendsto φ (𝓝[<] u₀) (𝓝 lL)) ∧
        (∃ lR : E, Tendsto φ (𝓝[>] u₀) (𝓝 lR)) :=
  Iff.rfl

/-- The left limit of `φ : ℝ → E` at `u₀ : ℝ`. -/
noncomputable def leftLimit [Nonempty E] (φ : ℝ → E) (u₀ : ℝ) : E :=
  limUnder (𝓝[<] u₀) φ

/-- The right limit of `φ : ℝ → E` at `u₀ : ℝ`. -/
noncomputable def rightLimit [Nonempty E] (φ : ℝ → E) (u₀ : ℝ) : E :=
  limUnder (𝓝[>] u₀) φ

/-- The set of points where `φ : ℝ → E` fails to be continuous. -/
def jumpDiscontSet (φ : ℝ → E) : Set ℝ :=
  {u₀ : ℝ | ¬ ContinuousAt φ u₀}

/-- Unfolding lemma for `leftLimit`. -/
theorem leftLimit_def [Nonempty E] (φ : ℝ → E) (u₀ : ℝ) :
    leftLimit φ u₀ = limUnder (𝓝[<] u₀) φ :=
  rfl

/-- Unfolding lemma for `rightLimit`. -/
theorem rightLimit_def [Nonempty E] (φ : ℝ → E) (u₀ : ℝ) :
    rightLimit φ u₀ = limUnder (𝓝[>] u₀) φ :=
  rfl

/-- Unfolding lemma for `jumpDiscontSet`. -/
theorem jumpDiscontSet_def (φ : ℝ → E) :
    jumpDiscontSet φ = {u₀ : ℝ | ¬ ContinuousAt φ u₀} :=
  rfl

@[simp, grind =]
theorem mem_jumpDiscontSet_iff_not_continuousAt {φ : ℝ → E} {u₀ : ℝ} :
    u₀ ∈ jumpDiscontSet φ ↔ ¬ ContinuousAt φ u₀ :=
  Iff.rfl

/-- Every jump-continuous function tends to its `leftLimit` from the left. -/
theorem IsJumpContinuous.tendsto_leftLimit [Nonempty E] {φ : ℝ → E}
    (hφ : IsJumpContinuous φ) (u₀ : ℝ) :
    Tendsto φ (𝓝[<] u₀) (𝓝 (leftLimit φ u₀)) :=
  tendsto_nhds_limUnder (hφ u₀).1

/-- Every jump-continuous function tends to its `rightLimit` from the right. -/
theorem IsJumpContinuous.tendsto_rightLimit [Nonempty E] {φ : ℝ → E}
    (hφ : IsJumpContinuous φ) (u₀ : ℝ) :
    Tendsto φ (𝓝[>] u₀) (𝓝 (rightLimit φ u₀)) :=
  tendsto_nhds_limUnder (hφ u₀).2

/-- In a Hausdorff space, `leftLimit φ u₀` equals any left limit `l` of `φ` at `u₀`. -/
theorem leftLimit_eq_of_tendsto [T2Space E] [Nonempty E] {φ : ℝ → E} {u₀ : ℝ} {l : E}
    (h : Tendsto φ (𝓝[<] u₀) (𝓝 l)) :
    leftLimit φ u₀ = l :=
  h.limUnder_eq

/-- In a Hausdorff space, `rightLimit φ u₀` equals any right limit `l` of `φ` at `u₀`. -/
theorem rightLimit_eq_of_tendsto [T2Space E] [Nonempty E] {φ : ℝ → E} {u₀ : ℝ} {l : E}
    (h : Tendsto φ (𝓝[>] u₀) (𝓝 l)) :
    rightLimit φ u₀ = l :=
  h.limUnder_eq

/-- At a continuity point in a Hausdorff space, `leftLimit` agrees with the function value. -/
theorem leftLimit_eq_of_continuousAt [T2Space E] [Nonempty E] {φ : ℝ → E} {u₀ : ℝ}
    (h : ContinuousAt φ u₀) :
    leftLimit φ u₀ = φ u₀ :=
  leftLimit_eq_of_tendsto (h.tendsto.mono_left nhdsWithin_le_nhds)

/-- At a continuity point in a Hausdorff space, `rightLimit` agrees with the function value. -/
theorem rightLimit_eq_of_continuousAt [T2Space E] [Nonempty E] {φ : ℝ → E} {u₀ : ℝ}
    (h : ContinuousAt φ u₀) :
    rightLimit φ u₀ = φ u₀ :=
  rightLimit_eq_of_tendsto (h.tendsto.mono_left nhdsWithin_le_nhds)

/-- A jump-continuous function into a Hausdorff space is continuous at `u₀` if and only if both
one-sided limits agree with `φ u₀`. -/
theorem IsJumpContinuous.continuousAt_iff [T2Space E] [Nonempty E] {φ : ℝ → E}
    (hφ : IsJumpContinuous φ) (u₀ : ℝ) :
    ContinuousAt φ u₀ ↔ leftLimit φ u₀ = φ u₀ ∧ rightLimit φ u₀ = φ u₀ := by
  refine ⟨fun h ↦ ⟨leftLimit_eq_of_continuousAt h, rightLimit_eq_of_continuousAt h⟩,
    fun ⟨hl, hr⟩ ↦ ?_⟩
  have h1 : Tendsto φ (𝓝[<] u₀) (𝓝 (φ u₀)) := hl ▸ hφ.tendsto_leftLimit u₀
  have h2 : Tendsto φ (𝓝[>] u₀) (𝓝 (φ u₀)) := hr ▸ hφ.tendsto_rightLimit u₀
  have h3 : Tendsto φ (𝓝[{u₀}] u₀) (𝓝 (φ u₀)) := by
    rw [nhdsWithin_singleton]
    exact tendsto_pure_nhds φ u₀
  have h13 : Tendsto φ (𝓝[Iio u₀ ∪ {u₀}] u₀) (𝓝 (φ u₀)) := by
    rw [nhdsWithin_union]
    exact h1.sup h3
  have hall : Tendsto φ (𝓝[(Iio u₀ ∪ {u₀}) ∪ Ioi u₀] u₀) (𝓝 (φ u₀)) := by
    rw [nhdsWithin_union]
    exact h13.sup h2
  have huniv : (Iio u₀ ∪ {u₀}) ∪ Ioi u₀ = Set.univ := by
    ext x
    simp only [mem_union, mem_Iio, mem_singleton_iff, mem_Ioi, mem_univ, iff_true]
    rcases lt_trichotomy x u₀ with h | h | h <;> simp [h]
  rw [huniv, nhdsWithin_univ] at hall
  exact hall

/-- A point belongs to `jumpDiscontSet φ` for a jump-continuous function into a Hausdorff space
if and only if at least one of its one-sided limits differs from `φ u₀`. -/
theorem IsJumpContinuous.mem_jumpDiscontSet_iff [T2Space E] [Nonempty E] {φ : ℝ → E}
    (hφ : IsJumpContinuous φ) (u₀ : ℝ) :
    u₀ ∈ jumpDiscontSet φ ↔ leftLimit φ u₀ ≠ φ u₀ ∨ rightLimit φ u₀ ≠ φ u₀ := by
  rw [mem_jumpDiscontSet_iff_not_continuousAt, hφ.continuousAt_iff u₀, not_and_or]

/-! ### Closure properties of jump-continuous functions -/

/-- Every continuous function on `ℝ` is jump-continuous. -/
theorem isJumpContinuous_of_continuous {φ : ℝ → E} (hφ : Continuous φ) :
    IsJumpContinuous φ := fun u₀ ↦
  ⟨⟨φ u₀, (hφ.continuousAt.tendsto).mono_left nhdsWithin_le_nhds⟩,
    ⟨φ u₀, (hφ.continuousAt.tendsto).mono_left nhdsWithin_le_nhds⟩⟩

/-- Every constant function on `ℝ` is jump-continuous. -/
theorem isJumpContinuous_const (c : E) : IsJumpContinuous (fun _ : ℝ ↦ c) :=
  isJumpContinuous_of_continuous continuous_const

/-- Post-composition of a jump-continuous function with a continuous map is jump-continuous. -/
theorem IsJumpContinuous.comp_continuous {F : Type*} [TopologicalSpace F]
    {φ : ℝ → E} (hφ : IsJumpContinuous φ) {f : E → F} (hf : Continuous f) :
    IsJumpContinuous (f ∘ φ) := fun u₀ ↦ by
  rcases hφ u₀ with ⟨⟨lL, hlL⟩, ⟨lR, hlR⟩⟩
  exact ⟨⟨f lL, (hf.continuousAt.tendsto).comp hlL⟩, ⟨f lR, (hf.continuousAt.tendsto).comp hlR⟩⟩

private lemma tendsto_neg_nhdsLT (u₀ : ℝ) :
    Tendsto (fun u : ℝ ↦ -u) (𝓝[<] u₀) (𝓝[>] (-u₀)) :=
  tendsto_nhdsWithin_iff.2 ⟨continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun _ hx ↦ neg_lt_neg hx⟩

private lemma tendsto_neg_nhdsGT (u₀ : ℝ) :
    Tendsto (fun u : ℝ ↦ -u) (𝓝[>] u₀) (𝓝[<] (-u₀)) :=
  tendsto_nhdsWithin_iff.2 ⟨continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun _ hx ↦ neg_lt_neg hx⟩

private lemma tendsto_add_shift_nhdsLT (c u₀ : ℝ) :
    Tendsto (fun u : ℝ ↦ c + u) (𝓝[<] u₀) (𝓝[<] (c + u₀)) :=
  tendsto_nhdsWithin_iff.2
    ⟨(continuous_const.add continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hx ↦ by
        change c + _ < c + u₀; linarith [mem_Iio.1 hx]⟩

private lemma tendsto_add_shift_nhdsGT (c u₀ : ℝ) :
    Tendsto (fun u : ℝ ↦ c + u) (𝓝[>] u₀) (𝓝[>] (c + u₀)) :=
  tendsto_nhdsWithin_iff.2
    ⟨(continuous_const.add continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hx ↦ by
        change c + u₀ < c + _; linarith [mem_Ioi.1 hx]⟩

/-- Reflection `u ↦ φ (-u)` preserves jump-continuity. -/
theorem IsJumpContinuous.comp_neg {φ : ℝ → E} (hφ : IsJumpContinuous φ) :
    IsJumpContinuous (fun u ↦ φ (-u)) := fun u₀ ↦ by
  rcases hφ (-u₀) with ⟨⟨lL, hlL⟩, ⟨lR, hlR⟩⟩
  exact ⟨⟨lR, hlR.comp (tendsto_neg_nhdsLT u₀)⟩, ⟨lL, hlL.comp (tendsto_neg_nhdsGT u₀)⟩⟩

/-- The left limit of `u ↦ φ (-u)` at `u₀` equals the right limit of `φ` at `-u₀`. -/
theorem IsJumpContinuous.leftLimit_comp_neg [T2Space E] [Nonempty E] {φ : ℝ → E}
    (hφ : IsJumpContinuous φ) (u₀ : ℝ) :
    leftLimit (fun u ↦ φ (-u)) u₀ = rightLimit φ (-u₀) :=
  leftLimit_eq_of_tendsto ((hφ.tendsto_rightLimit (-u₀)).comp (tendsto_neg_nhdsLT u₀))

/-- The right limit of `u ↦ φ (-u)` at `u₀` equals the left limit of `φ` at `-u₀`. -/
theorem IsJumpContinuous.rightLimit_comp_neg [T2Space E] [Nonempty E] {φ : ℝ → E}
    (hφ : IsJumpContinuous φ) (u₀ : ℝ) :
    rightLimit (fun u ↦ φ (-u)) u₀ = leftLimit φ (-u₀) :=
  rightLimit_eq_of_tendsto ((hφ.tendsto_leftLimit (-u₀)).comp (tendsto_neg_nhdsGT u₀))

/-- Translation `u ↦ φ (c + u)` preserves jump-continuity. -/
theorem IsJumpContinuous.add_shift {φ : ℝ → E} (hφ : IsJumpContinuous φ) (c : ℝ) :
    IsJumpContinuous (fun u ↦ φ (c + u)) := fun u₀ ↦ by
  rcases hφ (c + u₀) with ⟨⟨lL, hlL⟩, ⟨lR, hlR⟩⟩
  exact ⟨⟨lL, hlL.comp (tendsto_add_shift_nhdsLT c u₀)⟩,
    ⟨lR, hlR.comp (tendsto_add_shift_nhdsGT c u₀)⟩⟩

/-- The left limit of `u ↦ φ (c + u)` at `u₀` equals the left limit of `φ` at `c + u₀`. -/
theorem IsJumpContinuous.leftLimit_add_shift [T2Space E] [Nonempty E] {φ : ℝ → E}
    (hφ : IsJumpContinuous φ) (c u₀ : ℝ) :
    leftLimit (fun u ↦ φ (c + u)) u₀ = leftLimit φ (c + u₀) :=
  leftLimit_eq_of_tendsto ((hφ.tendsto_leftLimit (c + u₀)).comp (tendsto_add_shift_nhdsLT c u₀))

/-- The right limit of `u ↦ φ (c + u)` at `u₀` equals the right limit of `φ` at `c + u₀`. -/
theorem IsJumpContinuous.rightLimit_add_shift [T2Space E] [Nonempty E] {φ : ℝ → E}
    (hφ : IsJumpContinuous φ) (c u₀ : ℝ) :
    rightLimit (fun u ↦ φ (c + u)) u₀ = rightLimit φ (c + u₀) :=
  rightLimit_eq_of_tendsto ((hφ.tendsto_rightLimit (c + u₀)).comp (tendsto_add_shift_nhdsGT c u₀))

end Topological

section Algebraic

variable {E : Type*} [TopologicalSpace E]

/-- Negation preserves jump-continuity. -/
theorem IsJumpContinuous.neg [Neg E] [ContinuousNeg E] {φ : ℝ → E} (hφ : IsJumpContinuous φ) :
    IsJumpContinuous (fun u ↦ -φ u) :=
  hφ.comp_continuous continuous_neg

/-- The left limit of `-φ` is the negation of the left limit of `φ`. -/
theorem IsJumpContinuous.leftLimit_neg [Neg E] [ContinuousNeg E] [T2Space E] [Nonempty E]
    {φ : ℝ → E} (hφ : IsJumpContinuous φ) (u₀ : ℝ) :
    leftLimit (fun u ↦ -φ u) u₀ = -leftLimit φ u₀ :=
  leftLimit_eq_of_tendsto (hφ.tendsto_leftLimit u₀).neg

/-- The right limit of `-φ` is the negation of the right limit of `φ`. -/
theorem IsJumpContinuous.rightLimit_neg [Neg E] [ContinuousNeg E] [T2Space E] [Nonempty E]
    {φ : ℝ → E} (hφ : IsJumpContinuous φ) (u₀ : ℝ) :
    rightLimit (fun u ↦ -φ u) u₀ = -rightLimit φ u₀ :=
  rightLimit_eq_of_tendsto (hφ.tendsto_rightLimit u₀).neg

/-- Pointwise addition preserves jump-continuity. -/
theorem IsJumpContinuous.add [Add E] [ContinuousAdd E] {φ ψ : ℝ → E}
    (hφ : IsJumpContinuous φ) (hψ : IsJumpContinuous ψ) :
    IsJumpContinuous (fun u ↦ φ u + ψ u) := fun u₀ ↦ by
  rcases hφ u₀ with ⟨⟨lL, hlL⟩, ⟨lR, hlR⟩⟩
  rcases hψ u₀ with ⟨⟨mL, hmL⟩, ⟨mR, hmR⟩⟩
  exact ⟨⟨lL + mL, hlL.add hmL⟩, ⟨lR + mR, hlR.add hmR⟩⟩

/-- The left limit of `φ + ψ` is the sum of the left limits. -/
theorem IsJumpContinuous.leftLimit_add [Add E] [ContinuousAdd E] [T2Space E] [Nonempty E]
    {φ ψ : ℝ → E} (hφ : IsJumpContinuous φ) (hψ : IsJumpContinuous ψ) (u₀ : ℝ) :
    leftLimit (fun u ↦ φ u + ψ u) u₀ = leftLimit φ u₀ + leftLimit ψ u₀ :=
  leftLimit_eq_of_tendsto ((hφ.tendsto_leftLimit u₀).add (hψ.tendsto_leftLimit u₀))

/-- The right limit of `φ + ψ` is the sum of the right limits. -/
theorem IsJumpContinuous.rightLimit_add [Add E] [ContinuousAdd E] [T2Space E] [Nonempty E]
    {φ ψ : ℝ → E} (hφ : IsJumpContinuous φ) (hψ : IsJumpContinuous ψ) (u₀ : ℝ) :
    rightLimit (fun u ↦ φ u + ψ u) u₀ = rightLimit φ u₀ + rightLimit ψ u₀ :=
  rightLimit_eq_of_tendsto ((hφ.tendsto_rightLimit u₀).add (hψ.tendsto_rightLimit u₀))

/-- Constant scalar multiplication preserves jump-continuity. -/
theorem IsJumpContinuous.smul {𝕜 : Type*} [SMul 𝕜 E] [ContinuousConstSMul 𝕜 E]
    {φ : ℝ → E} (hφ : IsJumpContinuous φ) (c : 𝕜) :
    IsJumpContinuous (fun u ↦ c • φ u) :=
  hφ.comp_continuous (continuous_const_smul c)

/-- The left limit of `c • φ` is `c • leftLimit φ`. -/
theorem IsJumpContinuous.leftLimit_smul {𝕜 : Type*} [SMul 𝕜 E] [ContinuousConstSMul 𝕜 E]
    [T2Space E] [Nonempty E] {φ : ℝ → E} (hφ : IsJumpContinuous φ) (c : 𝕜) (u₀ : ℝ) :
    leftLimit (fun u ↦ c • φ u) u₀ = c • leftLimit φ u₀ :=
  leftLimit_eq_of_tendsto ((hφ.tendsto_leftLimit u₀).const_smul c)

/-- The right limit of `c • φ` is `c • rightLimit φ`. -/
theorem IsJumpContinuous.rightLimit_smul {𝕜 : Type*} [SMul 𝕜 E] [ContinuousConstSMul 𝕜 E]
    [T2Space E] [Nonempty E] {φ : ℝ → E} (hφ : IsJumpContinuous φ) (c : 𝕜) (u₀ : ℝ) :
    rightLimit (fun u ↦ c • φ u) u₀ = c • rightLimit φ u₀ :=
  rightLimit_eq_of_tendsto ((hφ.tendsto_rightLimit u₀).const_smul c)

end Algebraic

/-! ### Countability of discontinuities, local boundedness, and strong measurability -/

/-- Priority-ordered measurable step function defined by a finite list of `(set, value)` pairs. -/
private noncomputable def listStep {E : Type*} (default : E) : List (Set ℝ × E) → ℝ → E
  | [], _ => default
  | (A, v) :: rest, u => by
    classical
    exact if u ∈ A then v else listStep default rest u

private lemma stronglyMeasurable_listStep {E : Type*} [TopologicalSpace E] (default : E) :
    ∀ L : List (Set ℝ × E), (∀ p ∈ L, MeasurableSet p.1) → StronglyMeasurable (listStep default L)
  | [], _ => stronglyMeasurable_const
  | (A, v) :: rest, hL => by
    have hA : MeasurableSet A := hL (A, v) (List.mem_cons_self ..)
    have hrest : StronglyMeasurable (listStep default rest) :=
      stronglyMeasurable_listStep default rest (fun p hp ↦ hL p (List.mem_cons_of_mem _ hp))
    simpa [listStep] using StronglyMeasurable.ite hA stronglyMeasurable_const hrest

private lemma dist_listStep_lt {E : Type*} [MetricSpace E] (default : E) {φ : ℝ → E} {ε : ℝ} :
    ∀ L : List (Set ℝ × E),
      (∀ p ∈ L, ∀ u ∈ p.1, dist (φ u) p.2 < ε) →
      ∀ u : ℝ, (∃ p ∈ L, u ∈ p.1) → dist (listStep default L u) (φ u) < ε
  | [], _, _, ⟨_, hp, _⟩ => by cases hp
  | (A, v) :: rest, hL, u, ⟨p, hp, hu⟩ => by
    classical
    simp only [listStep]
    by_cases huA : u ∈ A
    · simp only [huA, ↓reduceIte]
      rw [dist_comm]
      exact hL (A, v) (List.mem_cons_self ..) u huA
    · simp only [huA, ↓reduceIte]
      have hp' : p ∈ rest := by
        rcases List.mem_cons.1 hp with rfl | hmem
        · exact (huA hu).elim
        · exact hmem
      exact dist_listStep_lt default rest (fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)) u
        ⟨p, hp', hu⟩

section Metric

variable {E : Type*} [MetricSpace E] [Nonempty E]

/-- If `dist (φ u) y ≤ r` for all `u ∈ Ioo a b`, then the left and right limits at any interior
point `x ∈ Ioo a b` also satisfy `dist (leftLimit φ x) y ≤ r` and `dist (rightLimit φ x) y ≤ r`. -/
private lemma IsJumpContinuous.dist_limits_le_of_Ioo {φ : ℝ → E} (hφ : IsJumpContinuous φ)
    {a b r : ℝ} {y : E} (hbound : ∀ u ∈ Ioo a b, dist (φ u) y ≤ r)
    {x : ℝ} (hx : x ∈ Ioo a b) :
    dist (leftLimit φ x) y ≤ r ∧ dist (rightLimit φ x) y ≤ r := by
  refine ⟨?_, ?_⟩
  · have ht : Tendsto (fun u ↦ dist (φ u) y) (𝓝[<] x) (𝓝 (dist (leftLimit φ x) y)) :=
      (hφ.tendsto_leftLimit x).dist tendsto_const_nhds
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT hx.1] with u hu
    exact hbound u ⟨hu.1, hu.2.trans hx.2⟩
  · have ht : Tendsto (fun u ↦ dist (φ u) y) (𝓝[>] x) (𝓝 (dist (rightLimit φ x) y)) :=
      (hφ.tendsto_rightLimit x).dist tendsto_const_nhds
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT hx.2] with u hu
    exact hbound u ⟨hx.1.trans hu.1, hu.2⟩

/-- A subset of `ℝ` whose every point is isolated in `S` is countable. -/
private lemma countable_of_isolated_real {S : Set ℝ}
    (hS : ∀ x ∈ S, ∃ a < x, ∃ b > x, Ioo a b ∩ S ⊆ {x}) :
    S.Countable := by
  have hrat : ∀ x : S, ∃ q : ℚ × ℚ, (q.1 : ℝ) < x.val ∧ (x.val : ℝ) < q.2 ∧
      Ioo (q.1 : ℝ) q.2 ∩ S ⊆ {x.val} := by
    intro ⟨x, hx⟩
    obtain ⟨a, ha, b, hb, hsub⟩ := hS x hx
    obtain ⟨q₁, hq₁a, hq₁x⟩ := exists_rat_btwn ha
    obtain ⟨q₂, hq₂x, hq₂b⟩ := exists_rat_btwn hb
    exact ⟨(q₁, q₂), hq₁x, hq₂x, fun y hy ↦ hsub ⟨⟨hq₁a.trans hy.1.1, hy.1.2.trans hq₂b⟩, hy.2⟩⟩
  choose f hf using hrat
  have hinj : Function.Injective f := by
    intro x y hxy
    have hy : y.val ∈ Ioo ((f x).1 : ℝ) (f x).2 ∩ S := by
      rw [hxy]
      exact ⟨⟨(hf y).1, (hf y).2.1⟩, y.property⟩
    exact Subtype.ext ((hf x).2.2 hy).symm
  exact hinj.countable

/-- The discontinuity set of a jump-continuous function into any metric space is countable. -/
theorem IsJumpContinuous.countable_jumpDiscontSet {φ : ℝ → E} (hφ : IsJumpContinuous φ) :
    (jumpDiscontSet φ).Countable := by
  let S : ℕ → Set ℝ := fun n ↦
    {u₀ : ℝ | (1 : ℝ) / ((n : ℝ) + 1) ≤
      max (dist (leftLimit φ u₀) (φ u₀)) (dist (rightLimit φ u₀) (φ u₀))}
  have hsub : jumpDiscontSet φ ⊆ ⋃ n : ℕ, S n := by
    intro u₀ hu₀
    rw [hφ.mem_jumpDiscontSet_iff] at hu₀
    have hpos : 0 < max (dist (leftLimit φ u₀) (φ u₀)) (dist (rightLimit φ u₀) (φ u₀)) := by
      rcases hu₀ with hl | hr
      · exact lt_max_of_lt_left (dist_pos.2 hl)
      · exact lt_max_of_lt_right (dist_pos.2 hr)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    exact mem_iUnion.2 ⟨n, le_of_lt hn⟩
  refine (Set.countable_iUnion fun n ↦ ?_).mono hsub
  refine countable_of_isolated_real fun u₀ _ ↦ ?_
  set r : ℝ := 1 / (4 * ((n : ℝ) + 1)) with hr_def
  have hr : 0 < r := by positivity
  have h2r : 2 * r < 1 / ((n : ℝ) + 1) := by
    rw [hr_def]
    have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    field_simp
    linarith
  obtain ⟨a, ha, ha_sub⟩ := (nhdsLT_basis u₀).mem_iff.1
    ((Metric.tendsto_nhds.1 (hφ.tendsto_leftLimit u₀)) r hr)
  obtain ⟨b, hb, hb_sub⟩ := (nhdsGT_basis u₀).mem_iff.1
    ((Metric.tendsto_nhds.1 (hφ.tendsto_rightLimit u₀)) r hr)
  have hosc : ∀ {p q : ℝ} {y : E}, (∀ u ∈ Ioo p q, dist (φ u) y < r) →
      ∀ x ∈ Ioo p q, x ∉ S n := by
    intro p q y hbd x hx hxS
    have hlim := hφ.dist_limits_le_of_Ioo (fun u hu ↦ le_of_lt (hbd u hu)) hx
    have hφx : dist (φ x) y < r := hbd x hx
    have h1 : dist (leftLimit φ x) (φ x) < 1 / ((n : ℝ) + 1) := by
      linarith [dist_triangle_right (leftLimit φ x) (φ x) y, hlim.1, hφx, h2r]
    have h2 : dist (rightLimit φ x) (φ x) < 1 / ((n : ℝ) + 1) := by
      linarith [dist_triangle_right (rightLimit φ x) (φ x) y, hlim.2, hφx, h2r]
    exact not_lt_of_ge hxS (max_lt h1 h2)
  refine ⟨a, ha, b, hb, fun x ⟨hx, hxS⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hosc ha_sub x ⟨hx.1, hlt⟩ hxS
  · exact hosc hb_sub x ⟨hgt, hx.2⟩ hxS

/-- On any compact interval `[a, b]`, a jump-continuous function admits a strongly measurable
uniform `ε`-approximation for every `ε > 0`. -/
private lemma IsJumpContinuous.exists_stronglyMeasurable_approx_on_Icc
    {φ : ℝ → E} (hφ : IsJumpContinuous φ) (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : ℝ → E, StronglyMeasurable ψ ∧ ∀ u ∈ Icc a b, dist (ψ u) (φ u) < ε := by
  classical
  have hnbhd : ∀ c : ℝ, ∃ l < c, ∃ r > c,
      (∀ u ∈ Ioo l c, dist (φ u) (leftLimit φ c) < ε) ∧
      (∀ u ∈ Ioo c r, dist (φ u) (rightLimit φ c) < ε) := by
    intro c
    obtain ⟨l, hl, hl_sub⟩ := (nhdsLT_basis c).mem_iff.1
      ((Metric.tendsto_nhds.1 (hφ.tendsto_leftLimit c)) ε hε)
    obtain ⟨r, hr, hr_sub⟩ := (nhdsGT_basis c).mem_iff.1
      ((Metric.tendsto_nhds.1 (hφ.tendsto_rightLimit c)) ε hε)
    exact ⟨l, hl, r, hr, hl_sub, hr_sub⟩
  choose l hl r hr hl_dist hr_dist using hnbhd
  have hcov : Icc a b ⊆ ⋃ c : ℝ, Ioo (l c) (r c) := fun u _ ↦
    mem_iUnion.2 ⟨u, hl u, hr u⟩
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover (fun c : ℝ ↦ Ioo (l c) (r c))
    (fun _ ↦ isOpen_Ioo) hcov
  let L : List (Set ℝ × E) :=
    F.toList.flatMap fun c ↦
      [(Ioo (l c) c, leftLimit φ c), ({c}, φ c), (Ioo c (r c), rightLimit φ c)]
  let default : E := Classical.arbitrary E
  refine ⟨listStep default L, ?_, ?_⟩
  · refine stronglyMeasurable_listStep default L fun p hp ↦ ?_
    simp only [L, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨c, _, rfl | rfl | rfl⟩
    · exact measurableSet_Ioo
    · exact measurableSet_singleton c
    · exact measurableSet_Ioo
  · intro u hu
    refine dist_listStep_lt default L ?_ u ?_
    · intro p hp x hx
      simp only [L, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with ⟨c, _, rfl | rfl | rfl⟩
      · exact hl_dist c x hx
      · rw [mem_singleton_iff.1 hx, dist_self]; exact hε
      · exact hr_dist c x hx
    · have huF := hF hu
      simp only [mem_iUnion] at huF
      rcases huF with ⟨c, hcF, huc⟩
      rcases lt_trichotomy u c with hlt | rfl | hgt
      · refine ⟨(Ioo (l c) c, leftLimit φ c), ?_, huc.1, hlt⟩
        simp only [L, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨c, Finset.mem_toList.2 hcF, Or.inl rfl⟩
      · refine ⟨({u}, φ u), ?_, mem_singleton u⟩
        simp only [L, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨u, Finset.mem_toList.2 hcF, Or.inr (Or.inl rfl)⟩
      · refine ⟨(Ioo c (r c), rightLimit φ c), ?_, hgt, huc.2⟩
        simp only [L, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨c, Finset.mem_toList.2 hcF, Or.inr (Or.inr rfl)⟩

/-- Every jump-continuous function into a metric space is strongly Borel measurable. -/
theorem IsJumpContinuous.stronglyMeasurable {φ : ℝ → E} (hφ : IsJumpContinuous φ) :
    StronglyMeasurable φ := by
  have happrox : ∀ n : ℕ, ∃ ψ : ℝ → E, StronglyMeasurable ψ ∧
      ∀ u ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1), dist (ψ u) (φ u) < 1 / ((n : ℝ) + 1) :=
    fun n ↦ hφ.exists_stronglyMeasurable_approx_on_Icc
      (-((n : ℝ) + 1)) ((n : ℝ) + 1) (by positivity)
  choose ψ hψ_meas hψ_dist using happrox
  refine stronglyMeasurable_of_tendsto atTop hψ_meas ?_
  rw [tendsto_pi_nhds]
  intro u
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt |u|
  refine Filter.eventually_atTop.2 ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_max_le_left hn
  have h2 : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_max_le_right hn
  have huIcc : u ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := abs_le.1 (by linarith)
  have hlt : dist (ψ n u) (φ u) < 1 / ((n : ℝ) + 1) := hψ_dist n u huIcc
  have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N₁ : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  exact hlt.trans_le (hdiv.trans (le_of_lt hN₁))

end Metric

section Normed

variable {E : Type*} [NormedAddCommGroup E]

/-- Every jump-continuous function into a normed additive group is bounded on every compact
interval `[a, b]`. -/
theorem IsJumpContinuous.locallyBounded {φ : ℝ → E} (hφ : IsJumpContinuous φ) (a b : ℝ) :
    ∃ M : ℝ, ∀ u ∈ Icc a b, ‖φ u‖ ≤ M := by
  classical
  have hloc : ∀ c : ℝ, ∃ l < c, ∃ r > c, ∃ M : ℝ, ∀ u ∈ Ioo l r, ‖φ u‖ ≤ M := by
    intro c
    obtain ⟨l, hl, hl_sub⟩ := (nhdsLT_basis c).mem_iff.1
      ((Metric.tendsto_nhds.1 (hφ.tendsto_leftLimit c)) 1 zero_lt_one)
    obtain ⟨r, hr, hr_sub⟩ := (nhdsGT_basis c).mem_iff.1
      ((Metric.tendsto_nhds.1 (hφ.tendsto_rightLimit c)) 1 zero_lt_one)
    refine ⟨l, hl, r, hr, max ‖φ c‖ (max (‖leftLimit φ c‖ + 1) (‖rightLimit φ c‖ + 1)), ?_⟩
    intro u hu
    rcases lt_trichotomy u c with hlt | rfl | hgt
    · have hd : ‖φ u - leftLimit φ c‖ < 1 := by
        simpa [dist_eq_norm] using hl_sub ⟨hu.1, hlt⟩
      have hnorm : ‖φ u‖ ≤ ‖leftLimit φ c‖ + 1 := by
        linarith [norm_sub_norm_le (φ u) (leftLimit φ c)]
      exact hnorm.trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact le_max_left _ _
    · have hd : ‖φ u - rightLimit φ c‖ < 1 := by
        simpa [dist_eq_norm] using hr_sub ⟨hgt, hu.2⟩
      have hnorm : ‖φ u‖ ≤ ‖rightLimit φ c‖ + 1 := by
        linarith [norm_sub_norm_le (φ u) (rightLimit φ c)]
      exact hnorm.trans ((le_max_right _ _).trans (le_max_right _ _))
  choose l hl r hr M hM using hloc
  have hcov : Icc a b ⊆ ⋃ c : ℝ, Ioo (l c) (r c) := fun u _ ↦
    mem_iUnion.2 ⟨u, hl u, hr u⟩
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover (fun c : ℝ ↦ Ioo (l c) (r c))
    (fun _ ↦ isOpen_Ioo) hcov
  refine ⟨F.fold max 0 M, fun u hu ↦ ?_⟩
  have huF := hF hu
  simp only [mem_iUnion] at huF
  rcases huF with ⟨c, hcF, huc⟩
  exact (hM c u huc).trans (le_fold_max_of_mem F M 0 hcF)

end Normed

/-! ### Continuous monotone graph parametrizations -/

section GraphParam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A pair `(b, g) : (ℝ → ℝ) × (ℝ → E)` is a continuous monotone graph parametrization of
`φ : ℝ → E` if `b` is continuous, 1-Lipschitz, monotone, and coercive at `±∞`, `g` is continuous,
`g v = φ (b v)` whenever `b v` is a continuity point of `φ`, `g v` lies on one of the two closed
segments `[leftLimit φ (b v), φ (b v)]` or `[φ (b v), rightLimit φ (b v)]` everywhere, and
`(b, g)` surjects onto both closed segments over every `u₀ : ℝ`. -/
def IsJumpGraphParam (φ : ℝ → E) (b : ℝ → ℝ) (g : ℝ → E) : Prop :=
  Continuous b ∧
  LipschitzWith 1 b ∧
  Monotone b ∧
  Tendsto b atBot atBot ∧
  Tendsto b atTop atTop ∧
  Continuous g ∧
  (∀ v, b v ∉ jumpDiscontSet φ → g v = φ (b v)) ∧
  (∀ v, ∃ t ∈ Icc (0 : ℝ) 1,
    g v = (1 - t) • leftLimit φ (b v) + t • φ (b v) ∨
    g v = (1 - t) • φ (b v) + t • rightLimit φ (b v)) ∧
  (∀ u₀ : ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
    (∃ v, b v = u₀ ∧ g v = (1 - t) • leftLimit φ u₀ + t • φ u₀) ∧
    (∃ v, b v = u₀ ∧ g v = (1 - t) • φ u₀ + t • rightLimit φ u₀))

/-- Unfolding lemma for `IsJumpGraphParam`. -/
theorem isJumpGraphParam_def (φ : ℝ → E) (b : ℝ → ℝ) (g : ℝ → E) :
    IsJumpGraphParam φ b g =
      (Continuous b ∧
        LipschitzWith 1 b ∧
        Monotone b ∧
        Tendsto b atBot atBot ∧
        Tendsto b atTop atTop ∧
        Continuous g ∧
        (∀ v, b v ∉ jumpDiscontSet φ → g v = φ (b v)) ∧
        (∀ v, ∃ t ∈ Icc (0 : ℝ) 1,
          g v = (1 - t) • leftLimit φ (b v) + t • φ (b v) ∨
          g v = (1 - t) • φ (b v) + t • rightLimit φ (b v)) ∧
        (∀ u₀ : ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
          (∃ v, b v = u₀ ∧ g v = (1 - t) • leftLimit φ u₀ + t • φ u₀) ∧
          (∃ v, b v = u₀ ∧ g v = (1 - t) • φ u₀ + t • rightLimit φ u₀))) :=
  rfl

/-- Characterization of `IsJumpGraphParam`. -/
theorem isJumpGraphParam_iff {φ : ℝ → E} {b : ℝ → ℝ} {g : ℝ → E} :
    IsJumpGraphParam φ b g ↔
      Continuous b ∧
      LipschitzWith 1 b ∧
      Monotone b ∧
      Tendsto b atBot atBot ∧
      Tendsto b atTop atTop ∧
      Continuous g ∧
      (∀ v, b v ∉ jumpDiscontSet φ → g v = φ (b v)) ∧
      (∀ v, ∃ t ∈ Icc (0 : ℝ) 1,
        g v = (1 - t) • leftLimit φ (b v) + t • φ (b v) ∨
        g v = (1 - t) • φ (b v) + t • rightLimit φ (b v)) ∧
      (∀ u₀ : ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
        (∃ v, b v = u₀ ∧ g v = (1 - t) • leftLimit φ u₀ + t • φ u₀) ∧
        (∃ v, b v = u₀ ∧ g v = (1 - t) • φ u₀ + t • rightLimit φ u₀)) :=
  Iff.rfl

theorem IsJumpGraphParam.continuous_b {φ : ℝ → E} {b : ℝ → ℝ} {g : ℝ → E}
    (h : IsJumpGraphParam φ b g) : Continuous b := h.1

theorem IsJumpGraphParam.lipschitzWith_b {φ : ℝ → E} {b : ℝ → ℝ} {g : ℝ → E}
    (h : IsJumpGraphParam φ b g) : LipschitzWith 1 b := h.2.1

theorem IsJumpGraphParam.monotone_b {φ : ℝ → E} {b : ℝ → ℝ} {g : ℝ → E}
    (h : IsJumpGraphParam φ b g) : Monotone b := h.2.2.1

theorem IsJumpGraphParam.tendsto_atBot_b {φ : ℝ → E} {b : ℝ → ℝ} {g : ℝ → E}
    (h : IsJumpGraphParam φ b g) : Tendsto b atBot atBot := h.2.2.2.1

theorem IsJumpGraphParam.tendsto_atTop_b {φ : ℝ → E} {b : ℝ → ℝ} {g : ℝ → E}
    (h : IsJumpGraphParam φ b g) : Tendsto b atTop atTop := h.2.2.2.2.1

theorem IsJumpGraphParam.continuous_g {φ : ℝ → E} {b : ℝ → ℝ} {g : ℝ → E}
    (h : IsJumpGraphParam φ b g) : Continuous g := h.2.2.2.2.2.1

theorem IsJumpGraphParam.eq_of_not_mem_jumpDiscontSet {φ : ℝ → E} {b : ℝ → ℝ} {g : ℝ → E}
    (h : IsJumpGraphParam φ b g) {v : ℝ} (hv : b v ∉ jumpDiscontSet φ) :
    g v = φ (b v) := h.2.2.2.2.2.2.1 v hv

theorem IsJumpGraphParam.mem_segments {φ : ℝ → E} {b : ℝ → ℝ} {g : ℝ → E}
    (h : IsJumpGraphParam φ b g) (v : ℝ) :
    ∃ t ∈ Icc (0 : ℝ) 1,
      g v = (1 - t) • leftLimit φ (b v) + t • φ (b v) ∨
      g v = (1 - t) • φ (b v) + t • rightLimit φ (b v) :=
  h.2.2.2.2.2.2.2.1 v

theorem IsJumpGraphParam.exists_eq_left_segment {φ : ℝ → E} {b : ℝ → ℝ} {g : ℝ → E}
    (h : IsJumpGraphParam φ b g) (u₀ : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ v, b v = u₀ ∧ g v = (1 - t) • leftLimit φ u₀ + t • φ u₀ :=
  (h.2.2.2.2.2.2.2.2 u₀ t ht).1

theorem IsJumpGraphParam.exists_eq_right_segment {φ : ℝ → E} {b : ℝ → ℝ} {g : ℝ → E}
    (h : IsJumpGraphParam φ b g) (u₀ : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ v, b v = u₀ ∧ g v = (1 - t) • φ u₀ + t • rightLimit φ u₀ :=
  (h.2.2.2.2.2.2.2.2 u₀ t ht).2

/-- Every point `(u₀, φ u₀)` on the graph of `φ` is attained by `(b, g)`. -/
theorem IsJumpGraphParam.exists_eq_at {φ : ℝ → E} {b : ℝ → ℝ} {g : ℝ → E}
    (h : IsJumpGraphParam φ b g) (u₀ : ℝ) :
    ∃ v, b v = u₀ ∧ g v = φ u₀ := by
  obtain ⟨v, hbv, hgv⟩ := h.exists_eq_left_segment u₀ ⟨zero_le_one, le_rfl⟩
  exact ⟨v, hbv, by simpa using hgv⟩

/-- The coordinate map `b` of any continuous monotone graph parametrization is surjective. -/
theorem IsJumpGraphParam.surjective_b {φ : ℝ → E} {b : ℝ → ℝ} {g : ℝ → E}
    (h : IsJumpGraphParam φ b g) : Function.Surjective b :=
  h.continuous_b.surjective h.tendsto_atTop_b h.tendsto_atBot_b

/-- Reflection invariance: if `(b, g)` parametrizes the completed graph of a jump-continuous
function `φ`, then `(v ↦ -b (-v), v ↦ -g (-v))` parametrizes `u ↦ -φ (-u)`. -/
theorem IsJumpGraphParam.reflect {φ : ℝ → E} (hφ : IsJumpContinuous φ)
    {b : ℝ → ℝ} {g : ℝ → E} (h : IsJumpGraphParam φ b g) :
    IsJumpGraphParam (fun u ↦ -φ (-u)) (fun v ↦ -b (-v)) (fun v ↦ -g (-v)) := by
  have hl_eq : ∀ u₀, leftLimit (fun u ↦ -φ (-u)) u₀ = -rightLimit φ (-u₀) := fun u₀ ↦
    ((hφ.comp_neg).leftLimit_neg u₀).trans (congrArg Neg.neg (hφ.leftLimit_comp_neg u₀))
  have hr_eq : ∀ u₀, rightLimit (fun u ↦ -φ (-u)) u₀ = -leftLimit φ (-u₀) := fun u₀ ↦
    ((hφ.comp_neg).rightLimit_neg u₀).trans (congrArg Neg.neg (hφ.rightLimit_comp_neg u₀))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (h.continuous_b.comp continuous_neg).neg
  · refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
    simpa [Real.dist_eq, neg_sub_neg] using h.lipschitzWith_b.dist_le_mul (-v₁) (-v₂)
  · intro v₁ v₂ hv
    exact neg_le_neg (h.monotone_b (neg_le_neg hv))
  · exact tendsto_neg_atTop_atBot.comp (h.tendsto_atTop_b.comp tendsto_neg_atBot_atTop)
  · exact tendsto_neg_atBot_atTop.comp (h.tendsto_atBot_b.comp tendsto_neg_atTop_atBot)
  · exact (h.continuous_g.comp continuous_neg).neg
  · intro v hv
    have hv' : b (-v) ∉ jumpDiscontSet φ := by
      intro hmem; apply hv
      rw [mem_jumpDiscontSet_iff_not_continuousAt] at hmem ⊢
      intro hcont; apply hmem
      have hcont' : ContinuousAt (fun u ↦ -(-(φ (-(-u))))) (b (-v)) :=
        (hcont.comp continuous_neg.continuousAt).neg
      simpa using hcont'
    simp [h.eq_of_not_mem_jumpDiscontSet hv']
  · intro v
    obtain ⟨t, ht, hseg⟩ := h.mem_segments (-v)
    refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    rcases hseg with hL | hR
    · right
      dsimp only
      rw [hr_eq (-b (-v)), neg_neg, hL]
      simp only [sub_sub_cancel, smul_neg, neg_add]; abel
    · left
      dsimp only
      rw [hl_eq (-b (-v)), neg_neg, hR]
      simp only [sub_sub_cancel, smul_neg, neg_add]; abel
  · intro u₀ t ht
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨w₁, hbw₁, hgw₁⟩ := h.exists_eq_right_segment (-u₀) ht'
    obtain ⟨w₂, hbw₂, hgw₂⟩ := h.exists_eq_left_segment (-u₀) ht'
    refine ⟨⟨-w₁, by simp [hbw₁], ?_⟩, ⟨-w₂, by simp [hbw₂], ?_⟩⟩
    · dsimp only; rw [neg_neg, hgw₁, hl_eq u₀]
      simp only [sub_sub_cancel, smul_neg, neg_add]; abel
    · dsimp only; rw [neg_neg, hgw₂, hr_eq u₀]
      simp only [sub_sub_cancel, smul_neg, neg_add]; abel

/-- Convex combination norm estimate used to prove continuity of the graph parametrization. -/
private lemma norm_convex_comb_sub_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x₁ x₂ y : E) :
    ‖((1 - t) • x₁ + t • x₂) - y‖ ≤ max ‖x₁ - y‖ ‖x₂ - y‖ := by
  have heq : ((1 - t) • x₁ + t • x₂) - y = (1 - t) • (x₁ - y) + t • (x₂ - y) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, sub_add_cancel, one_smul]
  rw [heq]
  have h1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have h2 : 0 ≤ t := ht.1
  calc
    ‖(1 - t) • (x₁ - y) + t • (x₂ - y)‖
        ≤ ‖(1 - t) • (x₁ - y)‖ + ‖t • (x₂ - y)‖ := norm_add_le _ _
    _ = (1 - t) * ‖x₁ - y‖ + t * ‖x₂ - y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
    _ ≤ (1 - t) * max ‖x₁ - y‖ ‖x₂ - y‖ + t * max ‖x₁ - y‖ ‖x₂ - y‖ := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = max ‖x₁ - y‖ ‖x₂ - y‖ := by ring

/-- Summable positive weight function supported on a countable set `D ⊆ ℝ`. -/
private lemma exists_summable_weights_of_countable {D : Set ℝ} (hD : D.Countable) :
    ∃ w : ℝ → ℝ, (∀ u, 0 ≤ w u) ∧ (∀ u, 0 < w u ↔ u ∈ D) ∧ Summable w := by
  classical
  have : Countable D := hD.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat D
  let w : ℝ → ℝ := fun u ↦ if hu : u ∈ D then ((1 / 2 : ℝ) ^ (e ⟨u, hu⟩ + 1)) else 0
  have hnonneg : ∀ u, 0 ≤ w u := fun u ↦ by
    dsimp only [w]; split_ifs <;> positivity
  have hpos : ∀ u, 0 < w u ↔ u ∈ D := fun u ↦ by
    dsimp only [w]
    split_ifs with hu
    · exact ⟨fun _ ↦ hu, fun _ ↦ by positivity⟩
    · exact ⟨fun h ↦ (lt_irrefl 0 h).elim, fun h ↦ (hu h).elim⟩
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
    summable_geometric_two.comp_injective Nat.succ_injective
  have hsub : Summable (fun x : D ↦ w x.val) := by
    have : (fun x : D ↦ w x.val) = (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) ∘ e := by
      ext ⟨u, hu⟩; simp [w, hu]
    rw [this]
    exact hgeom.comp_injective he
  have hsum : Summable w := by
    have hind : D.indicator w = w := by
      ext u; by_cases hu : u ∈ D <;> simp [w, hu]
    rw [← hind, ← summable_subtype_iff_indicator]
    exact hsub
  exact ⟨w, hnonneg, hpos, hsum⟩

private noncomputable def alphaLeft (w : ℝ → ℝ) (u : ℝ) : ℝ :=
  u + ∑' x : ℝ, (Iio u).indicator w x

private noncomputable def alphaRight (w : ℝ → ℝ) (u : ℝ) : ℝ :=
  u + ∑' x : ℝ, (Iic u).indicator w x

private noncomputable def alphaInv (w : ℝ → ℝ) (v : ℝ) : ℝ :=
  sSup {u : ℝ | alphaLeft w u ≤ v}

private lemma tsum_indicator_mono_of_nonneg {w : ℝ → ℝ} (hw : ∀ u, 0 ≤ w u)
    (hsum : Summable w) {S T : Set ℝ} (hST : S ⊆ T) :
    ∑' x : ℝ, S.indicator w x ≤ ∑' x : ℝ, T.indicator w x :=
  (hsum.indicator S).tsum_le_tsum
    (fun x ↦ Set.indicator_le_indicator_of_subset hST hw x) (hsum.indicator T)

private lemma alphaRight_eq_alphaLeft_add {w : ℝ → ℝ} (hsum : Summable w) (u : ℝ) :
    alphaRight w u = alphaLeft w u + w u := by
  have hsplit : ∀ x, (Iic u).indicator w x =
      (Iio u).indicator w x + ({u} : Set ℝ).indicator w x := by
    intro x
    by_cases hx : x = u
    · subst hx; simp
    · by_cases hlt : x < u
      · simp [le_of_lt hlt, hlt, hx]
      · have hnotle : ¬ x ≤ u := fun hle ↦ hlt (lt_of_le_of_ne hle hx)
        simp [hnotle, hlt, hx]
  have htsum : ∑' x : ℝ, (Iic u).indicator w x = ∑' x : ℝ, (Iio u).indicator w x + w u := by
    simp_rw [hsplit]
    rw [(hsum.indicator (Iio u)).tsum_add (hsum.indicator {u})]
    simp
  dsimp only [alphaRight, alphaLeft]
  linarith

private lemma alphaRight_add_le_alphaLeft {w : ℝ → ℝ} (hw : ∀ u, 0 ≤ w u)
    (hsum : Summable w) {u₁ u₂ : ℝ} (hlt : u₁ < u₂) :
    alphaRight w u₁ + (u₂ - u₁) ≤ alphaLeft w u₂ := by
  have hle := tsum_indicator_mono_of_nonneg hw hsum
    (show Iic u₁ ⊆ Iio u₂ from fun _ hx ↦ lt_of_le_of_lt hx hlt)
  dsimp only [alphaRight, alphaLeft]
  linarith

private lemma alphaLeft_bounds {w : ℝ → ℝ} (hw : ∀ u, 0 ≤ w u) (hsum : Summable w) (u : ℝ) :
    u ≤ alphaLeft w u ∧ alphaRight w u ≤ u + ∑' x : ℝ, w x := by
  refine ⟨?_, ?_⟩
  · have : 0 ≤ ∑' x : ℝ, (Iio u).indicator w x :=
      tsum_nonneg fun x ↦ Set.indicator_nonneg (fun _ _ ↦ hw _) x
    dsimp only [alphaLeft]; linarith
  · have : ∑' x : ℝ, (Iic u).indicator w x ≤ ∑' x : ℝ, w x :=
      (hsum.indicator (Iic u)).tsum_le_tsum
        (fun x ↦ by by_cases hx : x ∈ Iic u <;> simp [hx, hw x]) hsum
    dsimp only [alphaRight]; linarith

private lemma alphaLeft_left_cont {w : ℝ → ℝ} (hw : ∀ u, 0 ≤ w u) (hsum : Summable w)
    (u₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u' < u₀, alphaLeft w u₀ - alphaLeft w u' < ε := by
  classical
  have hhas := (hsum.indicator (Iio u₀)).hasSum
  rw [HasSum, Metric.tendsto_nhds] at hhas
  obtain ⟨F, hF⟩ := Filter.eventually_atTop.1 (hhas (ε / 2) (by positivity))
  have hF_close :
      ∑' x : ℝ, (Iio u₀).indicator w x - ∑ x ∈ F, (Iio u₀).indicator w x < ε / 2 := by
    have hd := hF F le_rfl
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.1 hd).1]
  let F' : Finset ℝ := F.filter (fun x ↦ x < u₀)
  have hF'_sum : ∑ x ∈ F', (Iio u₀).indicator w x = ∑ x ∈ F, (Iio u₀).indicator w x := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hx' ↦ ?_
    simp only [F', Finset.mem_filter, not_and] at hx'
    exact Set.indicator_of_notMem (hx' hx) w
  let m : ℝ := F'.fold max (u₀ - ε / 2) id
  have hm_lt : m < u₀ := fold_max_lt F' id (by linarith) fun x hx ↦ (Finset.mem_filter.1 hx).2
  have hm_ge : u₀ - ε / 2 ≤ m := init_le_fold_max F' id (u₀ - ε / 2)
  let u' : ℝ := (m + u₀) / 2
  have hu'_lt : u' < u₀ := by dsimp only [u']; linarith
  have hu'_gt : u₀ - ε / 2 < u' := by dsimp only [u']; linarith
  have hsum_le : ∑ x ∈ F', (Iio u₀).indicator w x ≤ ∑' x : ℝ, (Iio u').indicator w x := by
    have hterm : ∑ x ∈ F', (Iio u₀).indicator w x = ∑ x ∈ F', (Iio u').indicator w x := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx1 : x < u₀ := (Finset.mem_filter.1 hx).2
      have hx2 : x < u' := lt_of_le_of_lt (le_fold_max_of_mem F' id (u₀ - ε / 2) hx)
        (by dsimp only [u']; linarith)
      simp [hx1, hx2]
    rw [hterm]
    exact (hsum.indicator (Iio u')).sum_le_tsum F' (fun x _ ↦
      Set.indicator_nonneg (fun _ _ ↦ hw _) x)
  refine ⟨u', hu'_lt, ?_⟩
  dsimp only [alphaLeft]
  linarith

private lemma alphaLeft_right_cont {w : ℝ → ℝ} (hw : ∀ u, 0 ≤ w u) (hsum : Summable w)
    (u₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u' > u₀, alphaLeft w u' - alphaRight w u₀ < ε := by
  classical
  have hhas := (hsum.indicator (Ioi u₀)).hasSum
  rw [HasSum, Metric.tendsto_nhds] at hhas
  obtain ⟨F, hF⟩ := Filter.eventually_atTop.1 (hhas (ε / 2) (by positivity))
  have hF_close :
      ∑' x : ℝ, (Ioi u₀).indicator w x - ∑ x ∈ F, (Ioi u₀).indicator w x < ε / 2 := by
    have hd := hF F le_rfl
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.1 hd).1]
  let F' : Finset ℝ := F.filter (fun x ↦ u₀ < x)
  have hF'_sum : ∑ x ∈ F', (Ioi u₀).indicator w x = ∑ x ∈ F, (Ioi u₀).indicator w x := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hx' ↦ ?_
    simp only [F', Finset.mem_filter, not_and] at hx'
    exact Set.indicator_of_notMem (hx' hx) w
  let m : ℝ := F'.fold min (u₀ + ε / 2) id
  have hm_gt : u₀ < m := lt_fold_min F' id (by linarith) fun x hx ↦ (Finset.mem_filter.1 hx).2
  have hm_le : m ≤ u₀ + ε / 2 := fold_min_le_init F' id (u₀ + ε / 2)
  let u' : ℝ := (u₀ + m) / 2
  have hu'_gt : u₀ < u' := by dsimp only [u']; linarith
  have hu'_lt_m : u' < m := by dsimp only [u']; linarith
  have hu'_lt : u' < u₀ + ε / 2 := by dsimp only [u']; linarith
  have hsplit_u' : ∀ x, (Iio u').indicator w x =
      (Iic u₀).indicator w x + (Ioo u₀ u').indicator w x := by
    intro x
    by_cases hx : x ≤ u₀
    · simp [hx, lt_of_le_of_lt hx hu'_gt, not_lt.2 hx]
    · have hxgt : u₀ < x := lt_of_not_ge hx
      by_cases hxu' : x < u' <;> simp [hx, hxgt, hxu']
  have htsum_u' : ∑' x : ℝ, (Iio u').indicator w x =
      ∑' x : ℝ, (Iic u₀).indicator w x + ∑' x : ℝ, (Ioo u₀ u').indicator w x := by
    simp_rw [hsplit_u']
    exact (hsum.indicator (Iic u₀)).tsum_add (hsum.indicator (Ioo u₀ u'))
  have hsub_oo : Ioo u₀ u' ⊆ (Ioi u₀) \ (F' : Set ℝ) := fun x hx ↦ by
    refine ⟨hx.1, fun hxF ↦ ?_⟩
    have hmx : m ≤ x := fold_min_le_of_mem F' id (u₀ + ε / 2) hxF
    linarith [hx.2]
  have hsplit_oi : ∀ x, (Ioi u₀).indicator w x =
      (F' : Set ℝ).indicator ((Ioi u₀).indicator w) x +
      ((Ioi u₀) \ (F' : Set ℝ)).indicator w x := by
    intro x
    by_cases hxF : x ∈ F'
    · simp [hxF, (Finset.mem_filter.1 hxF).2]
    · by_cases hxgt : u₀ < x <;> simp [hxF, hxgt]
  have htsum_oi : ∑' x : ℝ, (Ioi u₀).indicator w x =
      ∑ x ∈ F', (Ioi u₀).indicator w x +
      ∑' x : ℝ, ((Ioi u₀) \ (F' : Set ℝ)).indicator w x := by
    simp_rw [hsplit_oi]
    rw [((hsum.indicator (Ioi u₀)).indicator (F' : Set ℝ)).tsum_add
      (hsum.indicator ((Ioi u₀) \ (F' : Set ℝ)))]
    congr 1
    rw [tsum_eq_sum (s := F')]
    · exact Finset.sum_congr rfl fun x hx ↦ by simp [hx]
    · intro x hx; simp [hx]
  have hle_oo := tsum_indicator_mono_of_nonneg hw hsum hsub_oo
  refine ⟨u', hu'_gt, ?_⟩
  dsimp only [alphaLeft, alphaRight]
  linarith

private lemma alphaInv_spec {w : ℝ → ℝ} (hw : ∀ u, 0 ≤ w u) (hsum : Summable w) :
    (∀ v, v - ∑' x : ℝ, w x ≤ alphaInv w v ∧ alphaInv w v ≤ v) ∧
    (∀ v, v ∈ Icc (alphaLeft w (alphaInv w v)) (alphaRight w (alphaInv w v))) ∧
    (∀ u v, alphaInv w v = u ↔ v ∈ Icc (alphaLeft w u) (alphaRight w u)) := by
  set c : ℝ := ∑' x : ℝ, w x
  have hα_mono : Monotone (alphaLeft w) := fun u₁ u₂ hle ↦ by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · linarith [alphaRight_add_le_alphaLeft hw hsum hlt, alphaRight_eq_alphaLeft_add hsum u₁, hw u₁]
  have hmem_vc : ∀ v, alphaLeft w (v - c) ≤ v := fun v ↦ by
    linarith [(alphaLeft_bounds hw hsum (v - c)).2, alphaRight_eq_alphaLeft_add hsum (v - c),
      hw (v - c)]
  have hS_ne : ∀ v, {u : ℝ | alphaLeft w u ≤ v}.Nonempty := fun v ↦ ⟨v - c, hmem_vc v⟩
  have hS_bdd : ∀ v, BddAbove {u : ℝ | alphaLeft w u ≤ v} := fun v ↦
    ⟨v, fun u hu ↦ (alphaLeft_bounds hw hsum u).1.trans hu⟩
  have hb_bounds : ∀ v, v - c ≤ alphaInv w v ∧ alphaInv w v ≤ v := fun v ↦
    ⟨le_csSup (hS_bdd v) (hmem_vc v),
      csSup_le (hS_ne v) fun u hu ↦ (alphaLeft_bounds hw hsum u).1.trans hu⟩
  have hb_mem : ∀ v, v ∈ Icc (alphaLeft w (alphaInv w v)) (alphaRight w (alphaInv w v)) := by
    intro v
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      obtain ⟨u', hu'_lt, hu'_close⟩ :=
        alphaLeft_left_cont hw hsum (alphaInv w v) (sub_pos.2 hlt)
      have hv_lt : v < alphaLeft w u' := by linarith
      have hub : alphaInv w v ≤ u' := csSup_le (hS_ne v) fun u hu ↦ by
        have hu' : alphaLeft w u ≤ v := hu
        by_contra hgt
        push Not at hgt
        linarith [hα_mono (le_of_lt hgt)]
      linarith
    · by_contra hlt
      push Not at hlt
      obtain ⟨u', hu'_gt, hu'_close⟩ :=
        alphaLeft_right_cont hw hsum (alphaInv w v) (sub_pos.2 hlt)
      have hu'_mem : u' ∈ {u : ℝ | alphaLeft w u ≤ v} := by
        change alphaLeft w u' ≤ v; linarith
      have hle : u' ≤ alphaInv w v := le_csSup (hS_bdd v) hu'_mem
      linarith
  have hb_fiber : ∀ u v, alphaInv w v = u ↔ v ∈ Icc (alphaLeft w u) (alphaRight w u) := by
    intro u v
    refine ⟨fun h ↦ h ▸ hb_mem v, fun hv ↦ ?_⟩
    have hbv := hb_mem v
    rcases lt_trichotomy (alphaInv w v) u with hlt | heq | hgt
    · linarith [alphaRight_add_le_alphaLeft hw hsum hlt, hbv.2, hv.1]
    · exact heq
    · linarith [alphaRight_add_le_alphaLeft hw hsum hgt, hv.2, hbv.1]
  exact ⟨hb_bounds, hb_mem, hb_fiber⟩

private noncomputable def graphInterp (φ : ℝ → E) (w : ℝ → ℝ) (u v : ℝ) : E :=
  let a := alphaLeft w u
  let d := alphaRight w u
  let m := (a + d) / 2
  if v ≤ m then
    ((m - v) / (m - a)) • leftLimit φ u + ((v - a) / (m - a)) • φ u
  else
    ((d - v) / (d - m)) • φ u + ((v - m) / (d - m)) • rightLimit φ u

private lemma continuous_graphInterp (φ : ℝ → E) {w : ℝ → ℝ} (hsum : Summable w)
    {u : ℝ} (hwu : 0 < w u) :
    Continuous (graphInterp φ w u) := by
  have had : alphaLeft w u < alphaRight w u := by
    linarith [alphaRight_eq_alphaLeft_add hsum u]
  have hma : (alphaLeft w u + alphaRight w u) / 2 - alphaLeft w u ≠ 0 := by linarith
  have hdm : alphaRight w u - (alphaLeft w u + alphaRight w u) / 2 ≠ 0 := by linarith
  refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
  · exact (((continuous_const.sub continuous_id).div_const _).smul continuous_const).add
      (((continuous_id.sub continuous_const).div_const _).smul continuous_const)
  · exact (((continuous_const.sub continuous_id).div_const _).smul continuous_const).add
      (((continuous_id.sub continuous_const).div_const _).smul continuous_const)
  · intro v hv
    subst hv
    simp [sub_self, div_self hma, div_self hdm]

/-- **Existence of a continuous monotone graph parametrization**: for every jump-continuous
function `φ : ℝ → E` into a real normed vector space, there exists a 1-Lipschitz, monotone,
coercive continuous parametrization `(b, g)` of the completed multivalued graph of `φ` with
`v - c ≤ b v ≤ v`, singleton fibers at continuity points, and explicit piecewise-affine
interpolation between `leftLimit φ u₀`, `φ u₀`, and `rightLimit φ u₀` on each jump fiber. -/
theorem exists_continuous_monotone_graph_parametrization {φ : ℝ → E} (hφ : IsJumpContinuous φ) :
    ∃ (b : ℝ → ℝ) (g : ℝ → E),
      IsJumpGraphParam φ b g ∧
      (∃ c : ℝ, 0 ≤ c ∧ ∀ v, v - c ≤ b v ∧ b v ≤ v) ∧
      (∀ u₀, u₀ ∉ jumpDiscontSet φ → ∃ v₀, {v | b v = u₀} = {v₀}) ∧
      (∀ u₀, u₀ ∈ jumpDiscontSet φ →
        ∃ a d : ℝ, a < d ∧ {v | b v = u₀} = Icc a d ∧
          g a = leftLimit φ u₀ ∧
          g ((a + d) / 2) = φ u₀ ∧
          g d = rightLimit φ u₀ ∧
          (∀ v ∈ Icc a ((a + d) / 2),
            g v = (((a + d) / 2 - v) / ((a + d) / 2 - a)) • leftLimit φ u₀ +
                  ((v - a) / ((a + d) / 2 - a)) • φ u₀) ∧
          (∀ v ∈ Icc ((a + d) / 2) d,
            g v = ((d - v) / (d - (a + d) / 2)) • φ u₀ +
                  ((v - (a + d) / 2) / (d - (a + d) / 2)) • rightLimit φ u₀)) := by
  classical
  obtain ⟨w, hw_nonneg, hw_pos, hw_sum⟩ :=
    exists_summable_weights_of_countable hφ.countable_jumpDiscontSet
  let b : ℝ → ℝ := alphaInv w
  let c : ℝ := ∑' x : ℝ, w x
  have hc_nonneg : 0 ≤ c := tsum_nonneg hw_nonneg
  obtain ⟨hb_bounds, hb_mem, hb_fiber⟩ := alphaInv_spec hw_nonneg hw_sum
  have hb_mono : Monotone b := fun v₁ v₂ hv ↦ by
    by_contra hlt
    push Not at hlt
    linarith [alphaRight_add_le_alphaLeft hw_nonneg hw_sum hlt, (hb_mem v₁).1, (hb_mem v₂).2]
  have hb_lip : LipschitzWith 1 b := by
    refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    wlog hle : v₁ ≤ v₂ generalizing v₁ v₂
    · rw [abs_sub_comm, abs_sub_comm v₁ v₂]
      exact this v₂ v₁ (le_of_not_ge hle)
    have hble : b v₁ ≤ b v₂ := hb_mono hle
    rw [abs_of_nonpos (sub_nonpos.2 hble), abs_of_nonpos (sub_nonpos.2 hle)]
    rcases eq_or_lt_of_le hble with heq | hlt
    · linarith
    · linarith [alphaRight_add_le_alphaLeft hw_nonneg hw_sum hlt, (hb_mem v₁).2, (hb_mem v₂).1]
  have hb_bot : Tendsto b atBot atBot :=
    tendsto_atBot_mono (fun v ↦ (hb_bounds v).2) tendsto_id
  have hb_top : Tendsto b atTop atTop :=
    tendsto_atTop.2 fun M ↦ eventually_atTop.2 ⟨M + c, fun v hv ↦ by linarith [(hb_bounds v).1]⟩
  let g : ℝ → E := fun v ↦
    if b v ∈ jumpDiscontSet φ then graphInterp φ w (b v) v else φ (b v)
  have hg_left_branch : ∀ u ∈ jumpDiscontSet φ,
      ∀ v ∈ Icc (alphaLeft w u) ((alphaLeft w u + alphaRight w u) / 2),
        g v = (((alphaLeft w u + alphaRight w u) / 2 - v) /
                ((alphaLeft w u + alphaRight w u) / 2 - alphaLeft w u)) • leftLimit φ u +
              ((v - alphaLeft w u) /
                ((alphaLeft w u + alphaRight w u) / 2 - alphaLeft w u)) • φ u := by
    intro u hu v hv
    have had : alphaLeft w u < alphaRight w u := by
      linarith [(hw_pos u).2 hu, alphaRight_eq_alphaLeft_add hw_sum u]
    have hbv : b v = u := (hb_fiber u v).2 ⟨hv.1, by linarith [hv.2]⟩
    simp only [g, hbv, hu, ↓reduceIte, graphInterp, hv.2]
  have hg_right_branch : ∀ u ∈ jumpDiscontSet φ,
      ∀ v ∈ Icc ((alphaLeft w u + alphaRight w u) / 2) (alphaRight w u),
        g v = ((alphaRight w u - v) /
                (alphaRight w u - (alphaLeft w u + alphaRight w u) / 2)) • φ u +
              ((v - (alphaLeft w u + alphaRight w u) / 2) /
                (alphaRight w u - (alphaLeft w u + alphaRight w u) / 2)) • rightLimit φ u := by
    intro u hu v hv
    have had : alphaLeft w u < alphaRight w u := by
      linarith [(hw_pos u).2 hu, alphaRight_eq_alphaLeft_add hw_sum u]
    have hbv : b v = u := (hb_fiber u v).2 ⟨by linarith [hv.1], hv.2⟩
    simp only [g, hbv, hu, ↓reduceIte, graphInterp]
    by_cases hvm : v ≤ (alphaLeft w u + alphaRight w u) / 2
    · have hveq : v = (alphaLeft w u + alphaRight w u) / 2 := le_antisymm hvm hv.1
      subst hveq
      have hma : (alphaLeft w u + alphaRight w u) / 2 - alphaLeft w u ≠ 0 := by linarith
      have hdm : alphaRight w u - (alphaLeft w u + alphaRight w u) / 2 ≠ 0 := by linarith
      simp [sub_self, div_self hma, div_self hdm]
    · simp [hvm]
  have hg_seg : ∀ v, ∃ t ∈ Icc (0 : ℝ) 1,
      g v = (1 - t) • leftLimit φ (b v) + t • φ (b v) ∨
      g v = (1 - t) • φ (b v) + t • rightLimit φ (b v) := by
    intro v
    by_cases hD : b v ∈ jumpDiscontSet φ
    · have hmem := hb_mem v
      have had : alphaLeft w (b v) < alphaRight w (b v) := by
        linarith [(hw_pos (b v)).2 hD, alphaRight_eq_alphaLeft_add hw_sum (b v)]
      let a := alphaLeft w (b v)
      let d := alphaRight w (b v)
      let m := (a + d) / 2
      have hma : 0 < m - a := by dsimp only [m, a, d]; linarith
      have hdm : 0 < d - m := by dsimp only [m, a, d]; linarith
      by_cases hvm : v ≤ m
      · refine ⟨(v - a) / (m - a),
          ⟨div_nonneg (sub_nonneg.2 hmem.1) (le_of_lt hma),
            (div_le_one hma).2 (sub_le_sub_right hvm a)⟩, Or.inl ?_⟩
        have hcoef : 1 - (v - a) / (m - a) = (m - v) / (m - a) := by
          field_simp [ne_of_gt hma]; ring
        rw [hcoef]
        exact hg_left_branch (b v) hD v ⟨hmem.1, hvm⟩
      · have hmv : m ≤ v := le_of_not_ge hvm
        refine ⟨(v - m) / (d - m),
          ⟨div_nonneg (sub_nonneg.2 hmv) (le_of_lt hdm),
            (div_le_one hdm).2 (sub_le_sub_right hmem.2 m)⟩, Or.inr ?_⟩
        have hcoef : 1 - (v - m) / (d - m) = (d - v) / (d - m) := by
          field_simp [ne_of_gt hdm]; ring
        rw [hcoef]
        exact hg_right_branch (b v) hD v ⟨hmv, hmem.2⟩
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, Or.inl ?_⟩
      simp only [g, hD, ↓reduceIte, sub_self, zero_smul, one_smul, zero_add]
  have hg_bound_of_Ioo : ∀ {p q r : ℝ} {y : E},
      (∀ u ∈ Ioo p q, ‖φ u - y‖ ≤ r) → ∀ v, b v ∈ Ioo p q → ‖g v - y‖ ≤ r := by
    intro p q r y hbound v hbv
    have hlim :=
      hφ.dist_limits_le_of_Ioo (fun u hu ↦ by simpa [dist_eq_norm] using hbound u hu) hbv
    obtain ⟨t, ht, hL | hR⟩ := hg_seg v
    · rw [hL]
      exact (norm_convex_comb_sub_le ht _ _ y).trans
        (max_le (by simpa [dist_eq_norm] using hlim.1) (hbound (b v) hbv))
    · rw [hR]
      exact (norm_convex_comb_sub_le ht _ _ y).trans
        (max_le (hbound (b v) hbv) (by simpa [dist_eq_norm] using hlim.2))
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro v₀
    set u₀ := b v₀
    have hv₀_mem : v₀ ∈ Icc (alphaLeft w u₀) (alphaRight w u₀) := hb_mem v₀
    by_cases hu₀ : u₀ ∈ jumpDiscontSet φ
    · have hwu : 0 < w u₀ := (hw_pos u₀).2 hu₀
      have had : alphaLeft w u₀ < alphaRight w u₀ := by
        linarith [alphaRight_eq_alphaLeft_add hw_sum u₀]
      have hagree : ∀ v ∈ Icc (alphaLeft w u₀) (alphaRight w u₀), g v = graphInterp φ w u₀ v :=
        fun v hv ↦ by
          have hbv : b v = u₀ := (hb_fiber u₀ v).2 hv
          simp only [g, hbv, hu₀, ↓reduceIte]
      have hci : Continuous (graphInterp φ w u₀) := continuous_graphInterp φ hw_sum hwu
      rcases eq_or_lt_of_le hv₀_mem.1 with hleft | hgt_a
      · rw [← hleft]
        have hright_c : ContinuousWithinAt g (Ici (alphaLeft w u₀)) (alphaLeft w u₀) := by
          have hev : g =ᶠ[𝓝[≥] (alphaLeft w u₀)] graphInterp φ w u₀ := by
            filter_upwards [Ico_mem_nhdsGE had] with v hv
            exact hagree v ⟨hv.1, le_of_lt hv.2⟩
          exact (hci.continuousAt.continuousWithinAt).congr_of_eventuallyEq hev
            (hagree (alphaLeft w u₀) ⟨le_rfl, le_of_lt had⟩)
        have hga : g (alphaLeft w u₀) = leftLimit φ u₀ := by
          have hma : (alphaLeft w u₀ + alphaRight w u₀) / 2 - alphaLeft w u₀ ≠ 0 := by linarith
          simpa [sub_self, div_self hma] using
            hg_left_branch u₀ hu₀ (alphaLeft w u₀) ⟨le_rfl, by linarith⟩
        have hlt_t : Tendsto g (𝓝[<] (alphaLeft w u₀)) (𝓝 (g (alphaLeft w u₀))) := by
          rw [hga, Metric.tendsto_nhds]
          intro ε hε
          obtain ⟨l, hl, hl_sub⟩ := (nhdsLT_basis u₀).mem_iff.1
            ((Metric.tendsto_nhds.1 (hφ.tendsto_leftLimit u₀)) (ε / 2) (by positivity))
          filter_upwards [Ioo_mem_nhdsLT (sub_lt_self (alphaLeft w u₀) (sub_pos.2 hl))] with v hv
          have hba : b (alphaLeft w u₀) = u₀ := (hb_fiber u₀ _).2 ⟨le_rfl, le_of_lt had⟩
          have hbv_lt : b v < u₀ := lt_of_le_of_ne (hba ▸ hb_mono (le_of_lt hv.2)) fun heq ↦ by
            linarith [hv.2, ((hb_fiber u₀ v).1 heq).1]
          have hbv_gt : l < b v := by
            have hlip := hb_lip.dist_le_mul v (alphaLeft w u₀)
            rw [hba] at hlip
            simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
            rw [abs_of_neg (sub_neg.2 hbv_lt), abs_of_neg (sub_neg.2 hv.2)] at hlip
            linarith [hv.1]
          have hnorm := hg_bound_of_Ioo
            (fun u hu ↦ le_of_lt (by simpa [dist_eq_norm] using hl_sub hu)) v ⟨hbv_gt, hbv_lt⟩
          rw [dist_eq_norm]; linarith
        have hleft_c : ContinuousWithinAt g (Iic (alphaLeft w u₀)) (alphaLeft w u₀) := by
          rw [ContinuousWithinAt, ← Iio_union_right, nhdsWithin_union]
          exact hlt_t.sup (by rw [nhdsWithin_singleton]; exact tendsto_pure_nhds g _)
        exact continuousAt_iff_continuous_left_right.2 ⟨hleft_c, hright_c⟩
      · rcases eq_or_lt_of_le hv₀_mem.2 with hright | hlt_d
        · rw [hright]
          have hleft_c : ContinuousWithinAt g (Iic (alphaRight w u₀)) (alphaRight w u₀) := by
            have hev : g =ᶠ[𝓝[≤] (alphaRight w u₀)] graphInterp φ w u₀ := by
              filter_upwards [Ioc_mem_nhdsLE had] with v hv
              exact hagree v ⟨le_of_lt hv.1, hv.2⟩
            exact (hci.continuousAt.continuousWithinAt).congr_of_eventuallyEq hev
              (hagree (alphaRight w u₀) ⟨le_of_lt had, le_rfl⟩)
          have hgd : g (alphaRight w u₀) = rightLimit φ u₀ := by
            have hdm : alphaRight w u₀ - (alphaLeft w u₀ + alphaRight w u₀) / 2 ≠ 0 := by linarith
            simpa [sub_self, div_self hdm] using
              hg_right_branch u₀ hu₀ (alphaRight w u₀) ⟨by linarith, le_rfl⟩
          have hgt_t : Tendsto g (𝓝[>] (alphaRight w u₀)) (𝓝 (g (alphaRight w u₀))) := by
            rw [hgd, Metric.tendsto_nhds]
            intro ε hε
            obtain ⟨r, hr, hr_sub⟩ := (nhdsGT_basis u₀).mem_iff.1
              ((Metric.tendsto_nhds.1 (hφ.tendsto_rightLimit u₀)) (ε / 2) (by positivity))
            filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right (alphaRight w u₀) (sub_pos.2 hr))]
              with v hv
            have hbd : b (alphaRight w u₀) = u₀ := (hb_fiber u₀ _).2 ⟨le_of_lt had, le_rfl⟩
            have hbv_gt : u₀ < b v := lt_of_le_of_ne (hbd ▸ hb_mono (le_of_lt hv.1)) fun heq ↦ by
              linarith [hv.1, ((hb_fiber u₀ v).1 heq.symm).2]
            have hbv_lt : b v < r := by
              have hlip := hb_lip.dist_le_mul (alphaRight w u₀) v
              rw [hbd] at hlip
              simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
              rw [abs_of_neg (sub_neg.2 hbv_gt), abs_of_neg (sub_neg.2 hv.1)] at hlip
              linarith [hv.2]
            have hnorm := hg_bound_of_Ioo
              (fun u hu ↦ le_of_lt (by simpa [dist_eq_norm] using hr_sub hu)) v ⟨hbv_gt, hbv_lt⟩
            rw [dist_eq_norm]; linarith
          have hright_c : ContinuousWithinAt g (Ici (alphaRight w u₀)) (alphaRight w u₀) := by
            rw [ContinuousWithinAt, ← Ioi_union_left, nhdsWithin_union]
            exact hgt_t.sup (by rw [nhdsWithin_singleton]; exact tendsto_pure_nhds g _)
          exact continuousAt_iff_continuous_left_right.2 ⟨hleft_c, hright_c⟩
        · have hev : g =ᶠ[𝓝 v₀] graphInterp φ w u₀ := by
            filter_upwards [Ioo_mem_nhds hgt_a hlt_d] with v hv
            exact hagree v ⟨le_of_lt hv.1, le_of_lt hv.2⟩
          exact hci.continuousAt.congr hev.symm
    · have hcont_u₀ : ContinuousAt φ u₀ := by
        simpa [mem_jumpDiscontSet_iff_not_continuousAt] using hu₀
      have hgv₀ : g v₀ = φ u₀ := by simp only [g, u₀, hu₀, ↓reduceIte]
      rw [ContinuousAt, hgv₀, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.1 hcont_u₀ (ε / 2) (by positivity)
      filter_upwards [Metric.ball_mem_nhds v₀ hδ] with v hv
      have hbv_ball : b v ∈ Ioo (u₀ - δ) (u₀ + δ) := by
        have hlip := hb_lip.dist_le_mul v v₀
        simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
        have hab := abs_lt.1 (hlip.trans_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hv))
        exact ⟨by linarith, by linarith⟩
      have hnorm := hg_bound_of_Ioo (p := u₀ - δ) (q := u₀ + δ) (r := ε / 2) (y := φ u₀)
        (fun u hu ↦ le_of_lt (by
          have hud : dist u u₀ < δ := by
            rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
          simpa [dist_eq_norm] using hδ_ball hud)) v hbv_ball
      rw [dist_eq_norm]; linarith
  have hg_surj : ∀ u₀ : ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
      (∃ v, b v = u₀ ∧ g v = (1 - t) • leftLimit φ u₀ + t • φ u₀) ∧
      (∃ v, b v = u₀ ∧ g v = (1 - t) • φ u₀ + t • rightLimit φ u₀) := by
    intro u₀ t ht
    by_cases hu₀ : u₀ ∈ jumpDiscontSet φ
    · have had : alphaLeft w u₀ < alphaRight w u₀ := by
        linarith [(hw_pos u₀).2 hu₀, alphaRight_eq_alphaLeft_add hw_sum u₀]
      set a := alphaLeft w u₀
      set d := alphaRight w u₀
      set m := (a + d) / 2
      have hma : 0 < m - a := by dsimp only [m, a, d]; linarith
      have hdm : 0 < d - m := by dsimp only [m, a, d]; linarith
      have hleft_mem :
          a + t * (m - a) ∈ Icc (alphaLeft w u₀) ((alphaLeft w u₀ + alphaRight w u₀) / 2) := by
        change a ≤ a + t * (m - a) ∧ a + t * (m - a) ≤ m
        exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      have hright_mem :
          m + t * (d - m) ∈ Icc ((alphaLeft w u₀ + alphaRight w u₀) / 2) (alphaRight w u₀) := by
        change m ≤ m + t * (d - m) ∧ m + t * (d - m) ≤ d
        exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      constructor
      · refine ⟨a + t * (m - a), (hb_fiber u₀ _).2
          ⟨hleft_mem.1, hleft_mem.2.trans (by linarith)⟩, ?_⟩
        rw [hg_left_branch u₀ hu₀ _ hleft_mem]
        have h1 : (m - (a + t * (m - a))) / (m - a) = 1 - t := by
          field_simp [ne_of_gt hma]; ring
        have h2 : (a + t * (m - a) - a) / (m - a) = t := by
          field_simp [ne_of_gt hma]; ring
        rw [h1, h2]
      · refine ⟨m + t * (d - m), (hb_fiber u₀ _).2
          ⟨(by dsimp only [m, a, d]; linarith : a ≤ m).trans hright_mem.1, hright_mem.2⟩, ?_⟩
        rw [hg_right_branch u₀ hu₀ _ hright_mem]
        have h1 : (d - (m + t * (d - m))) / (d - m) = 1 - t := by
          field_simp [ne_of_gt hdm]; ring
        have h2 : (m + t * (d - m) - m) / (d - m) = t := by
          field_simp [ne_of_gt hdm]; ring
        rw [h1, h2]
    · have hcont : ContinuousAt φ u₀ := by
        simpa [mem_jumpDiscontSet_iff_not_continuousAt] using hu₀
      have hba : b (alphaLeft w u₀) = u₀ :=
        (hb_fiber u₀ _).2
          ⟨le_rfl, by linarith [hw_nonneg u₀, alphaRight_eq_alphaLeft_add hw_sum u₀]⟩
      have hga : g (alphaLeft w u₀) = φ u₀ := by simp only [g, hba, hu₀, ↓reduceIte]
      have hcomb : (1 - t) • φ u₀ + t • φ u₀ = φ u₀ := by rw [← add_smul]; simp
      exact ⟨⟨alphaLeft w u₀, hba, by rw [hga, leftLimit_eq_of_continuousAt hcont, hcomb]⟩,
        ⟨alphaLeft w u₀, hba, by rw [hga, rightLimit_eq_of_continuousAt hcont, hcomb]⟩⟩
  refine ⟨b, g, ?_, ⟨c, hc_nonneg, hb_bounds⟩, ?_, ?_⟩
  · refine ⟨hb_lip.continuous, hb_lip, hb_mono, hb_bot, hb_top, hg_cont, ?_, hg_seg, hg_surj⟩
    intro v hv
    simp only [g, hv, ↓reduceIte]
  · intro u₀ hu₀
    have hw0 : w u₀ = 0 := by
      by_contra hne
      exact hu₀ ((hw_pos u₀).1 (lt_of_le_of_ne (hw_nonneg u₀) (Ne.symm hne)))
    have hae : alphaRight w u₀ = alphaLeft w u₀ := by
      linarith [alphaRight_eq_alphaLeft_add hw_sum u₀]
    refine ⟨alphaLeft w u₀, ?_⟩
    ext v
    have hbv : b v = u₀ ↔ v ∈ Icc (alphaLeft w u₀) (alphaRight w u₀) := hb_fiber u₀ v
    simp [hbv, hae]
  · intro u₀ hu₀
    have had : alphaLeft w u₀ < alphaRight w u₀ := by
      linarith [(hw_pos u₀).2 hu₀, alphaRight_eq_alphaLeft_add hw_sum u₀]
    have hma : (alphaLeft w u₀ + alphaRight w u₀) / 2 - alphaLeft w u₀ ≠ 0 := by linarith
    have hdm : alphaRight w u₀ - (alphaLeft w u₀ + alphaRight w u₀) / 2 ≠ 0 := by linarith
    refine ⟨alphaLeft w u₀, alphaRight w u₀, had,
      Set.ext fun v ↦ hb_fiber u₀ v, ?_, ?_, ?_,
      hg_left_branch u₀ hu₀, hg_right_branch u₀ hu₀⟩
    · simpa [sub_self, div_self hma] using
        hg_left_branch u₀ hu₀ (alphaLeft w u₀) ⟨le_rfl, by linarith⟩
    · simpa [sub_self, div_self hma] using
        hg_left_branch u₀ hu₀ ((alphaLeft w u₀ + alphaRight w u₀) / 2) ⟨by linarith, le_rfl⟩
    · simpa [sub_self, div_self hdm] using
        hg_right_branch u₀ hu₀ (alphaRight w u₀) ⟨by linarith, le_rfl⟩

end GraphParam

/-! ### Positive and negative witnesses on `ℝ` -/

/-- Witness that jump-continuous functions exist on `ℝ`. -/
theorem exists_isJumpContinuous_real : ∃ φ : ℝ → ℝ, IsJumpContinuous φ :=
  ⟨id, isJumpContinuous_of_continuous continuous_id⟩

/-- Witness that genuinely discontinuous jump-continuous functions exist on `ℝ` (the Heaviside
step function jumps at `0`). -/
theorem exists_isJumpContinuous_discontinuous_real :
    ∃ φ : ℝ → ℝ, IsJumpContinuous φ ∧ (jumpDiscontSet φ).Nonempty := by
  let φ : ℝ → ℝ := fun x ↦ if x < 0 then 0 else 1
  have hφ : IsJumpContinuous φ := by
    intro u₀
    rcases lt_trichotomy u₀ 0 with hlt | rfl | hgt
    · have hev : φ =ᶠ[𝓝 u₀] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt] with x hx
        simp only [φ, mem_Iio.1 hx, ↓reduceIte]
      have hc : ContinuousAt φ u₀ := continuousAt_const.congr hev.symm
      exact ⟨⟨φ u₀, hc.tendsto.mono_left nhdsWithin_le_nhds⟩,
        ⟨φ u₀, hc.tendsto.mono_left nhdsWithin_le_nhds⟩⟩
    · refine ⟨⟨0, ?_⟩, ⟨1, ?_⟩⟩
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp only [φ, mem_Iio.1 hx, ↓reduceIte]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp only [φ, not_lt.2 (le_of_lt (mem_Ioi.1 hx)), ↓reduceIte]
    · have hev : φ =ᶠ[𝓝 u₀] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt] with x hx
        simp only [φ, not_lt.2 (le_of_lt (mem_Ioi.1 hx)), ↓reduceIte]
      have hc : ContinuousAt φ u₀ := continuousAt_const.congr hev.symm
      exact ⟨⟨φ u₀, hc.tendsto.mono_left nhdsWithin_le_nhds⟩,
        ⟨φ u₀, hc.tendsto.mono_left nhdsWithin_le_nhds⟩⟩
  have hl0 : leftLimit φ 0 = 0 := by
    refine leftLimit_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [φ, mem_Iio.1 hx, ↓reduceIte]
  have hdisc : (0 : ℝ) ∈ jumpDiscontSet φ := by
    rw [hφ.mem_jumpDiscontSet_iff]
    left
    simp [hl0, φ]
  exact ⟨φ, hφ, ⟨0, hdisc⟩⟩

/-- Witness that not every function `ℝ → ℝ` is jump-continuous (the Dirichlet indicator of `ℚ`
admits no right limit at `0`). -/
theorem exists_not_isJumpContinuous_real : ∃ φ : ℝ → ℝ, ¬ IsJumpContinuous φ := by
  classical
  let φ : ℝ → ℝ := Set.indicator (Set.range ((↑) : ℚ → ℝ)) (fun _ ↦ (1 : ℝ))
  refine ⟨φ, fun hφ ↦ ?_⟩
  obtain ⟨l, hl⟩ := (hφ 0).2
  obtain ⟨r, hr, hr_sub⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.1
    ((Metric.tendsto_nhds.1 hl) (1 / 2) (by positivity))
  obtain ⟨q, hq0, hqr⟩ := exists_rat_btwn hr
  have hq_dist : |(1 : ℝ) - l| < 1 / 2 := by
    have := hr_sub ⟨hq0, hqr⟩
    simpa [φ, Real.dist_eq] using this
  obtain ⟨x, hx_irr, hx_mem⟩ := dense_irrational.exists_mem_open isOpen_Ioo ⟨(q : ℝ), hq0, hqr⟩
  have hx_not_rat : x ∉ Set.range ((↑) : ℚ → ℝ) := hx_irr
  have hx_dist : |(0 : ℝ) - l| < 1 / 2 := by
    have := hr_sub hx_mem
    simpa [φ, hx_not_rat, Real.dist_eq] using this
  linarith [(abs_lt.1 hq_dist).2, (abs_lt.1 hx_dist).1]

/-- Positive witness for `IsJumpGraphParam` on `ℝ`. -/
theorem exists_isJumpGraphParam_real :
    ∃ (φ b g : ℝ → ℝ), IsJumpGraphParam φ b g := by
  refine ⟨id, id, id, continuous_id, LipschitzWith.id, monotone_id,
    tendsto_id, tendsto_id, continuous_id, fun _ _ ↦ rfl, fun v ↦ ?_, fun u₀ t _ ↦ ?_⟩
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, Or.inl (by simp)⟩
  · have hl : leftLimit id u₀ = u₀ := leftLimit_eq_of_continuousAt continuous_id.continuousAt
    have hr : rightLimit id u₀ = u₀ := rightLimit_eq_of_continuousAt continuous_id.continuousAt
    exact ⟨⟨u₀, rfl, by rw [hl]; simp; ring⟩, ⟨u₀, rfl, by rw [hr]; simp; ring⟩⟩

/-- Negative witness for `IsJumpGraphParam` on `ℝ`. -/
theorem exists_not_isJumpGraphParam_real :
    ∃ (φ b g : ℝ → ℝ), ¬ IsJumpGraphParam φ b g := by
  refine ⟨id, fun _ ↦ 0, fun _ ↦ 0, fun h ↦ ?_⟩
  obtain ⟨v, hv⟩ := (Filter.tendsto_atTop.1 h.tendsto_atTop_b 1).exists
  linarith

end ConservationLaw
