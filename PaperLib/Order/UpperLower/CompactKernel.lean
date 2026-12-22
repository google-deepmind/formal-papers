/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Order.Basic
public import PaperLib.Order.UpperLower.CompactPoset

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Compact Topological Kernels and Chain-Upper-Bounded Kernels

This module establishes existence theorems for kernels of order relations and partial orders on
compact topological spaces and chain-upper-bounded partially ordered sets, extending
`PaperLib.Order.UpperLower.CompactPoset`. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Relation-parametric maximal sets (`Order.relMaximalElements`)**: for any binary relation
   `r : α → α → Prop` and subset `s : Set α`, the efficient set `{x ∈ s | ∀ y ∈ s, r y x → y = x}`
   coincides with `Order.maximalElements s` when `r y x` is `x ≤ y` on a partial order, and
   satisfies the localization inclusion `relMaximalElements r (s ∩ u) ⊆ relMaximalElements r s ∩ u`
   for transitive relations and upward-closed sections `u = {y | r y a}`.
2. **White's compact topological kernel theorem**: on a compact subset `s` of a topological space
   whose upper cones `{y ∈ s | r y x}` are closed in the subspace topology of `s`, every reflexive,
   transitive, antisymmetric relation `r` admits an `r`-maximal element dominating any given `x ∈ s`
   (`Order.exists_mem_relMaximalElements_of_isCompact_subtype`,
   `Order.exists_mem_maximalElements_of_isCompact`). In particular, any compact topological space
   with closed principal upper cones (`IsClosed (Set.Ici x)`) or `[OrderClosedTopology P]` is a
   compact poset (`Order.isCompactPoset_of_isClosed_Ici`), and every compact subset of a product
   order such as `Fin m → ℝ` admits Pareto-efficient upper bounds.
3. **Zorn chain-upper-bounded kernel theorem**: on any partially ordered set `P`, if every
   nonempty chain inside `s : Set P` admits an upper bound in `s`, then every `x ∈ s` lies below
   an element of `Order.maximalElements s`
   (`Order.exists_mem_maximalElements_of_chain_bddAbove`, `Order.isCompactPoset_of_chain_bddAbove`).
4. **Sharpness and non-vacuity witnesses**: explicit finite and real witnesses demonstrating the
   necessity of reflexivity (empty relation on `Unit`), transitivity (directed `3`-cycle on
   `Fin 3`), antisymmetry (total relation on `Bool`), and compactness (`Set.Ico (0 : ℝ) 1`),
   alongside a nontrivial Pareto-efficient witness in `Fin 2 → ℝ`.

## Main definitions

* `Order.relMaximalElements`: the set of `r`-maximal (efficient) elements of a subset `s : Set α`
  for a binary relation `r : α → α → Prop`.
* `Order.cycleFinThree`: reflexive directed `3`-cycle relation on `Fin 3`, witnessing sharpness of
  transitivity.

## Main results

* `Order.relMaximalElements_ge_eq_maximalElements`,
  `Order.relMaximalElements_inter_upper_subset`, `Order.maximalElements_inter_Ici_subset`:
  bridge to `Order.maximalElements` and localization to upper sections.
* `Order.exists_mem_relMaximalElements_of_isCompact_subtype`,
  `Order.exists_mem_relMaximalElements_of_isCompact`,
  `Order.exists_mem_relMaximalElements_compactSpace`,
  `Order.exists_mem_maximalElements_of_isCompact_subtype`,
  `Order.exists_mem_maximalElements_of_isCompact`,
  `Order.exists_mem_maximalElements_of_isCompact_orderClosed`,
  `Order.isCompactPoset_of_isClosed_Ici`, `Order.isCompactPoset_of_orderClosedTopology`:
  White's compact topological kernel theorem and compact-poset specializations.
* `Order.exists_mem_maximalElements_of_chain_bddAbove`,
  `Order.isCompactPoset_of_chain_bddAbove`:
  Zorn kernel theorem for chain-upper-bounded subsets and posets.
* `Order.not_exists_mem_relMaximalElements_empty_rel`,
  `Order.relMaximalElements_cycle_fin_three`, `Order.relMaximalElements_total_bool`,
  `Order.maximalElements_Ico_real_eq_empty`, `Order.maximalElements_fin_two_triangle_witness`:
  sharpness and non-vacuity witnesses.

## References

* D. J. White, *Kernels of Preference Structures*, Econometrica **45** (1977), 91–100,
  `doi:10.2307/1913288`.
* D. Schmeidler, *A Condition for the Completeness of Partial Preference Relations*,
  Econometrica **39** (1971), 403–404, `doi:10.2307/1913353`.
* G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. Mislove, and D. S. Scott,
  *A Compendium of Continuous Lattices*, Springer-Verlag, Berlin–New York, 1980,
  `doi:10.1007/978-3-642-67678-9`, ISBN 3-540-10111-X.
* B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed.,
  Cambridge University Press, New York, 2002, `doi:10.1017/cbo9780511809088`,
  ISBN 0-521-78451-4.
* T. Jech, *Set Theory*, 3rd millennium ed., Springer Monographs in Mathematics,
  Springer-Verlag, Berlin, 2003, `doi:10.1007/3-540-44761-x`, ISBN 978-3-540-44085-7.
* Anas Mifrani, *A Counterexample and a Corrective to the Vector Extension of the Bellman
  Equations of a Markov Decision Process*, arXiv:2306.16937 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Set

namespace Order

/-! ### Relation-parametric maximal elements -/

section RelMaximalElements

variable {α : Type*}

/-- The set of `r`-efficient (maximal) elements of a subset `s : Set α` for a binary relation
`r : α → α → Prop` (read `r y x` as `y` is at least as good as `x`): points `x ∈ s` such that no
distinct `y ∈ s` satisfies `r y x`. -/
@[expose] def relMaximalElements (r : α → α → Prop) (s : Set α) : Set α :=
  {x ∈ s | ∀ y ∈ s, r y x → y = x}

/-- Definitional unfolding of `Order.relMaximalElements`. -/
theorem relMaximalElements_def (r : α → α → Prop) (s : Set α) :
    relMaximalElements r s = {x ∈ s | ∀ y ∈ s, r y x → y = x} := rfl

/-- Membership characterization for `Order.relMaximalElements`. -/
@[simp, grind =]
lemma mem_relMaximalElements_iff {r : α → α → Prop} {s : Set α} {x : α} :
    x ∈ relMaximalElements r s ↔ x ∈ s ∧ ∀ y ∈ s, r y x → y = x := Iff.rfl

/-- Every `r`-maximal element of `s` belongs to `s`. -/
theorem relMaximalElements_subset (r : α → α → Prop) (s : Set α) :
    relMaximalElements r s ⊆ s := fun _ hx ↦ hx.1

/-- On a singleton `{a}`, `Order.relMaximalElements r {a} = {a}` for any relation `r`. -/
@[simp]
theorem relMaximalElements_singleton (r : α → α → Prop) (a : α) :
    relMaximalElements r {a} = {a} := by
  ext x
  simp only [mem_relMaximalElements_iff, mem_singleton_iff]
  exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, fun _ hy _ ↦ hx ▸ hy⟩⟩

/-- On the empty set, `Order.relMaximalElements r ∅ = ∅`. -/
@[simp]
theorem relMaximalElements_empty (r : α → α → Prop) :
    relMaximalElements r ∅ = ∅ := by
  ext x; simp

/-- For a transitive relation `r`, maximal elements of `s ∩ {y | r y u}` belong to
`Order.relMaximalElements r s ∩ {y | r y u}`. -/
theorem relMaximalElements_inter_upper_subset {r : α → α → Prop}
    (htrans : ∀ x y z, r x y → r y z → r x z) (s : Set α) (u : α) :
    relMaximalElements r (s ∩ {y | r y u}) ⊆ relMaximalElements r s ∩ {y | r y u} := by
  rintro x ⟨⟨hxs, hxu⟩, hmax⟩
  refine ⟨⟨hxs, fun y hys hyx ↦ hmax y ⟨hys, htrans y x u hyx hxu⟩ hyx⟩, hxu⟩

/-- On a partially ordered set, `Order.relMaximalElements (fun y x ↦ x ≤ y) s` coincides with
`Order.maximalElements s`. -/
theorem relMaximalElements_ge_eq_maximalElements {P : Type*} [PartialOrder P] (s : Set P) :
    relMaximalElements (fun y x ↦ x ≤ y) s = maximalElements s := rfl

/-- On a partially ordered set, maximal elements of `s ∩ Set.Ici u` belong to
`Order.maximalElements s ∩ Set.Ici u`. -/
theorem maximalElements_inter_Ici_subset {P : Type*} [PartialOrder P] (s : Set P) (u : P) :
    maximalElements (s ∩ Set.Ici u) ⊆ maximalElements s ∩ Set.Ici u :=
  relMaximalElements_inter_upper_subset (r := fun y x ↦ x ≤ y)
    (fun _ _ _ hab hbc ↦ le_trans hbc hab) s u

end RelMaximalElements

/-! ### White's compact topological kernel theorem -/

section TopologicalKernel

/-- **White's compact topological kernel theorem** (subspace-closed form): if `s` is a compact
subset of a topological space `α`, `r` is a reflexive, transitive, antisymmetric relation on `α`,
and `{y ∈ s | r y x}` is closed in the subspace topology on `s` for every `x ∈ s`, then every
`x ∈ s` is `r`-dominated by some element of `Order.relMaximalElements r s`. -/
theorem exists_mem_relMaximalElements_of_isCompact_subtype {α : Type*} [TopologicalSpace α]
    {r : α → α → Prop} (hrefl : ∀ x, r x x) (htrans : ∀ x y z, r x y → r y z → r x z)
    (hanti : ∀ x y, r x y → r y x → x = y) {s : Set α} (hs : IsCompact s)
    (hclosed : ∀ x ∈ s, IsClosed ((↑) ⁻¹' {y ∈ s | r y x} : Set s)) :
    ∀ x ∈ s, ∃ y ∈ relMaximalElements r s, r y x := by
  have hcomp : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let preSub : Preorder s :=
    { le := fun a b ↦ r b.val a.val
      lt := fun a b ↦ r b.val a.val ∧ ¬ r a.val b.val
      le_refl := fun a ↦ hrefl a.val
      le_trans := fun _ _ _ hab hbc ↦ htrans _ _ _ hbc hab
      lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl }
  intro x hx
  have hx_mem : (⟨x, hx⟩ : s) ∈ (Set.univ : Set s) := Set.mem_univ _
  have hzorn := @zorn_le_nonempty₀ s preSub Set.univ (by
    intro c _ hc z₀ hz₀
    let S : c → Set s := fun z ↦ (↑) ⁻¹' {w ∈ s | r w z.val.val}
    have hS_dir : Directed (· ⊇ ·) S := by
      intro z₁ z₂
      by_cases hne : z₁.val = z₂.val
      · exact ⟨z₁, Subset.rfl, by rw [Subtype.ext hne]⟩
      · rcases hc z₁.property z₂.property hne with h12 | h21
        · exact ⟨z₂, fun w hw ↦ ⟨w.property, htrans w.val z₂.val.val z₁.val.val hw.2 h12⟩,
            Subset.rfl⟩
        · exact ⟨z₁, Subset.rfl, fun w hw ↦ ⟨w.property, htrans w.val z₁.val.val z₂.val.val hw.2
            h21⟩⟩
    have hS_ne : ∀ z : c, (S z).Nonempty := fun z ↦ ⟨z.val, z.val.property, hrefl z.val.val⟩
    have hS_cl : ∀ z : c, IsClosed (S z) := fun z ↦ hclosed z.val.val z.val.property
    have hS_cp : ∀ z : c, IsCompact (S z) := fun z ↦ (hS_cl z).isCompact
    have : Nonempty c := ⟨⟨z₀, hz₀⟩⟩
    obtain ⟨ub, hub⟩ :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S hS_dir hS_ne hS_cp hS_cl
    exact ⟨ub, Set.mem_univ _, fun z hz ↦ (Set.mem_iInter.mp hub ⟨z, hz⟩).2⟩) (⟨x, hx⟩ : s) hx_mem
  obtain ⟨y, hxy, _, hy_max⟩ := hzorn
  refine ⟨y.val, ⟨y.property, fun z hzs hzy ↦ ?_⟩, hxy⟩
  have hyz_sub : preSub.le ⟨z, hzs⟩ y := hy_max (Set.mem_univ (⟨z, hzs⟩ : s)) hzy
  exact hanti z y.val hzy hyz_sub

/-- **White's compact topological kernel theorem** (ambient-closed subset form): if `s` is compact
and `{y ∈ s | r y x}` is closed in `α` for every `x ∈ s`, then for a reflexive, transitive,
antisymmetric relation `r`, every `x ∈ s` is `r`-dominated by an element of
`Order.relMaximalElements r s`. -/
theorem exists_mem_relMaximalElements_of_isCompact {α : Type*} [TopologicalSpace α]
    {r : α → α → Prop} (hrefl : ∀ x, r x x) (htrans : ∀ x y z, r x y → r y z → r x z)
    (hanti : ∀ x y, r x y → r y x → x = y) {s : Set α} (hs : IsCompact s)
    (hclosed : ∀ x ∈ s, IsClosed {y ∈ s | r y x}) :
    ∀ x ∈ s, ∃ y ∈ relMaximalElements r s, r y x :=
  exists_mem_relMaximalElements_of_isCompact_subtype hrefl htrans hanti hs
    fun x hx ↦ (hclosed x hx).preimage continuous_subtypeVal

/-- **White's compact topological kernel theorem** on a compact topological space `X`: if `r` is a
reflexive, transitive, antisymmetric relation such that `{y : X | r y x}` is closed for every
`x : X`, then every `x : X` is `r`-dominated by an element of
`Order.relMaximalElements r Set.univ`. -/
theorem exists_mem_relMaximalElements_compactSpace {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {r : X → X → Prop} (hrefl : ∀ x, r x x)
    (htrans : ∀ x y z, r x y → r y z → r x z) (hanti : ∀ x y, r x y → r y x → x = y)
    (hclosed : ∀ x : X, IsClosed {y : X | r y x}) (x : X) :
    ∃ y ∈ relMaximalElements r Set.univ, r y x :=
  exists_mem_relMaximalElements_of_isCompact hrefl htrans hanti isCompact_univ
    (fun z _ ↦ by simpa using hclosed z) x (Set.mem_univ x)

/-- Partial-order specialization of White's compact kernel theorem (subspace-closed form): on a
compact subset `s` of a partially ordered topological space `P`, if `s ∩ Set.Ici x` is closed in
`s` for every `x ∈ s`, then every `x ∈ s` lies below an element of `Order.maximalElements s`. -/
theorem exists_mem_maximalElements_of_isCompact_subtype {P : Type*} [TopologicalSpace P]
    [PartialOrder P] {s : Set P} (hs : IsCompact s)
    (hclosed : ∀ x ∈ s, IsClosed ((↑) ⁻¹' (s ∩ Set.Ici x) : Set s)) :
    ∀ x ∈ s, ∃ y ∈ maximalElements s, x ≤ y := by
  have hcl : ∀ x ∈ s, IsClosed ((↑) ⁻¹' {y ∈ s | x ≤ y} : Set s) := fun x hx ↦ by
    simpa [Set.inter_def, Set.mem_Ici] using hclosed x hx
  exact exists_mem_relMaximalElements_of_isCompact_subtype (r := fun y x ↦ x ≤ y)
    (fun _ ↦ le_rfl) (fun _ _ _ hab hbc ↦ le_trans hbc hab)
    (fun _ _ hab hba ↦ le_antisymm hba hab) hs hcl

/-- Partial-order specialization of White's compact kernel theorem (ambient-closed form): if `s` is
compact and `s ∩ Set.Ici x` is closed in `P` for every `x ∈ s`, then every `x ∈ s` lies below an
element of `Order.maximalElements s`. -/
theorem exists_mem_maximalElements_of_isCompact {P : Type*} [TopologicalSpace P] [PartialOrder P]
    {s : Set P} (hs : IsCompact s) (hclosed : ∀ x ∈ s, IsClosed (s ∩ Set.Ici x)) :
    ∀ x ∈ s, ∃ y ∈ maximalElements s, x ≤ y :=
  exists_mem_maximalElements_of_isCompact_subtype hs
    fun x hx ↦ (hclosed x hx).preimage continuous_subtypeVal

/-- In any partially ordered topological space with `[OrderClosedTopology P]` (such as `ℝ` or
`Fin m → ℝ`), every element `x` of a compact subset `s : Set P` lies below an element of
`Order.maximalElements s`. -/
theorem exists_mem_maximalElements_of_isCompact_orderClosed {P : Type*} [TopologicalSpace P]
    [PartialOrder P] [OrderClosedTopology P] {s : Set P} (hs : IsCompact s) :
    ∀ x ∈ s, ∃ y ∈ maximalElements s, x ≤ y :=
  exists_mem_maximalElements_of_isCompact_subtype hs fun x _ ↦ by
    have hpre : ((↑) ⁻¹' (s ∩ Set.Ici x) : Set s) = (↑) ⁻¹' Set.Ici x := by
      ext y; simp
    rw [hpre]
    exact isClosed_Ici.preimage continuous_subtypeVal

/-- A compact partially ordered topological space in which every upper ray `Set.Ici x` is closed
is a compact poset (`Order.IsCompactPoset P`). -/
theorem isCompactPoset_of_isClosed_Ici (P : Type*) [TopologicalSpace P] [PartialOrder P]
    [CompactSpace P] (hclosed : ∀ x : P, IsClosed (Set.Ici x)) : IsCompactPoset P := by
  rw [isCompactPoset_iff]
  intro x
  have h := exists_mem_maximalElements_of_isCompact (s := Set.univ) isCompact_univ
    (fun z _ ↦ by simpa using hclosed z) x (Set.mem_univ x)
  obtain ⟨y, hy, hxy⟩ := h
  rw [← maxElements_eq_maximalElements_univ] at hy
  exact ⟨y, hxy, hy⟩

/-- Every compact partially ordered space with `[OrderClosedTopology P]` is a compact poset. -/
theorem isCompactPoset_of_orderClosedTopology (P : Type*) [TopologicalSpace P] [PartialOrder P]
    [CompactSpace P] [OrderClosedTopology P] : IsCompactPoset P :=
  isCompactPoset_of_isClosed_Ici P fun _ ↦ isClosed_Ici

end TopologicalKernel

/-! ### Zorn chain-upper-bounded kernel theorem -/

section ZornKernel

/-- **Zorn kernel theorem for chain-upper-bounded subsets**: if every nonempty chain in `s : Set P`
has an upper bound in `s`, then every `x ∈ s` lies below an element of `Order.maximalElements s`. -/
theorem exists_mem_maximalElements_of_chain_bddAbove {P : Type*} [PartialOrder P] {s : Set P}
    (hchain : ∀ c ⊆ s, c.Nonempty → IsChain (· ≤ ·) c → ∃ b ∈ s, ∀ z ∈ c, z ≤ b) :
    ∀ x ∈ s, ∃ y ∈ maximalElements s, x ≤ y := by
  intro x hx
  obtain ⟨y, hxy, hy⟩ := zorn_le_nonempty₀ s (fun c hcs hc y hy ↦ hchain c hcs ⟨y, hy⟩ hc) x hx
  exact ⟨y, (mem_maximalElements_iff_maximal).mpr hy, hxy⟩

/-- Every partially ordered set in which every nonempty chain is bounded above is a compact poset
(`Order.IsCompactPoset P`). -/
theorem isCompactPoset_of_chain_bddAbove (P : Type*) [PartialOrder P]
    (hchain : ∀ c : Set P, c.Nonempty → IsChain (· ≤ ·) c → BddAbove c) : IsCompactPoset P := by
  rw [isCompactPoset_iff]
  intro x
  obtain ⟨y, hy, hxy⟩ := exists_mem_maximalElements_of_chain_bddAbove (s := Set.univ)
    (fun c _ hne hc ↦ let ⟨b, hb⟩ := hchain c hne hc; ⟨b, Set.mem_univ _, hb⟩) x (Set.mem_univ x)
  rw [← maxElements_eq_maximalElements_univ] at hy
  exact ⟨y, hxy, hy⟩

end ZornKernel

/-! ### Sharpness and non-vacuity witnesses -/

section KernelWitnesses

/-- Reflexivity cannot be dropped from `Order.exists_mem_relMaximalElements_compactSpace`: on the
compact space `Unit`, the empty relation has closed cones and `relMaximalElements` equal to
`Set.univ`, yet no element `y` satisfies `⊥ y ()`. -/
theorem not_exists_mem_relMaximalElements_empty_rel :
    ¬ (∃ y ∈ relMaximalElements (fun _ _ : Unit ↦ False) Set.univ, False) := by
  rintro ⟨_, _, h⟩; exact h

/-- Reflexive directed `3`-cycle relation on `Fin 3`, witnessing sharpness of transitivity in
`Order.exists_mem_relMaximalElements_compactSpace`. -/
@[expose] def cycleFinThree (y x : Fin 3) : Prop :=
  y = x ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 0)

/-- Definitional unfolding of `Order.cycleFinThree`. -/
theorem cycleFinThree_def (y x : Fin 3) :
    cycleFinThree y x = (y = x ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 0)) := rfl

/-- Logical characterization of `Order.cycleFinThree`. -/
@[simp, grind =]
lemma cycleFinThree_iff {y x : Fin 3} :
    cycleFinThree y x ↔ y = x ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 0) := Iff.rfl

/-- Transitivity cannot be dropped from `Order.exists_mem_relMaximalElements_compactSpace`: the
reflexive `3`-cycle on the finite discrete compact space `Fin 3` has closed cones yet an empty
efficient set. -/
theorem relMaximalElements_cycle_fin_three :
    relMaximalElements cycleFinThree Set.univ = ∅ := by
  ext x
  simp only [mem_relMaximalElements_iff, Set.mem_univ, true_and, Set.mem_empty_iff_false,
    iff_false]
  intro hx
  fin_cases x
  · exact absurd (hx 1 trivial (Or.inr (Or.inl ⟨rfl, rfl⟩))) (by decide)
  · exact absurd (hx 2 trivial (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (by decide)
  · exact absurd (hx 0 trivial (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) (by decide)

/-- Antisymmetry cannot be dropped from `Order.exists_mem_relMaximalElements_compactSpace`: the
universal preorder `fun _ _ ↦ True` on `Bool` is reflexive and transitive with closed cones, yet
its efficient set is empty. -/
theorem relMaximalElements_total_bool :
    relMaximalElements (fun _ _ : Bool ↦ True) Set.univ = ∅ := by
  ext x
  simp only [mem_relMaximalElements_iff, Set.mem_univ, true_and, Set.mem_empty_iff_false,
    iff_false]
  intro hx
  cases x
  · exact absurd (hx true trivial trivial) (by decide)
  · exact absurd (hx false trivial trivial) (by decide)

/-- Compactness cannot be dropped from `Order.exists_mem_maximalElements_of_isCompact_orderClosed`:
the half-open interval `Set.Ico (0 : ℝ) 1` has no maximal elements. -/
theorem maximalElements_Ico_real_eq_empty :
    maximalElements (Set.Ico (0 : ℝ) 1) = ∅ := by
  ext x
  simp only [mem_maximalElements_iff, Set.mem_Ico, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨hx0, hx1⟩, hmax⟩
  have hmid0 : 0 ≤ (x + 1) / 2 := by linarith
  have hmid1 : (x + 1) / 2 < 1 := by linarith
  have hle : x ≤ (x + 1) / 2 := by linarith
  have heq := hmax ((x + 1) / 2) ⟨hmid0, hmid1⟩ hle
  linarith

/-- Non-vacuity witness in `Fin 2 → ℝ`: on the three-point Pareto set `{(0, 0), (1, 0), (0, 1)}`,
the maximal elements are `{(1, 0), (0, 1)}`. -/
theorem maximalElements_fin_two_triangle_witness :
    maximalElements ({![(0 : ℝ), 0], ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)) =
      {![(1 : ℝ), 0], ![0, 1]} := by
  ext v
  simp only [mem_maximalElements_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl, hv⟩
    · have hle : (![(0 : ℝ), 0] : Fin 2 → ℝ) ≤ ![1, 0] := by
        intro i; fin_cases i <;> norm_num
      have heq := hv ![1, 0] (Or.inr (Or.inl rfl)) hle
      have h0 := congrFun heq 0; norm_num at h0
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨Or.inr (Or.inl rfl), fun w hw hle ↦ ?_⟩
      rcases hw with rfl | rfl | rfl
      · have h0 := hle 0; norm_num at h0
      · rfl
      · have h0 := hle 0; norm_num at h0
    · refine ⟨Or.inr (Or.inr rfl), fun w hw hle ↦ ?_⟩
      rcases hw with rfl | rfl | rfl
      · have h1 := hle 1; norm_num at h1
      · have h1 := hle 1; norm_num at h1
      · rfl

end KernelWitnesses

end Order
