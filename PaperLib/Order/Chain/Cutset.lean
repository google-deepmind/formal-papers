/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Order.Hom.CompleteLattice
public import Mathlib.Order.Preorder.Chain

import Mathlib.Order.CompleteLattice.Chain
import Mathlib.Order.Minimal

/-!
# Cutsets and Maximal-Chain Atoms in Posets and Power-Set Lattices

This module develops basic order-theoretic properties of cutsets (transversals of all maximal
chains) in preorders and bounded orders, together with the completeness and atomic covering
structure of maximal chains in power-set lattices. All results are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Order.IsCutset`: subsets of an ordered type that intersect every maximal chain.
* `Order.IsNontrivialCutset`: cutsets in a bounded order containing neither `⊤` nor `⊥`.
* `Set.maxChainAtom`: for a family `M` of subsets and a point `x`, the intersection
  `⋂₀ {A ∈ M | x ∈ A}` of all members of `M` containing `x`.
* `Set.maxChainPred`: for a family `M` of subsets and a point `x`, the union
  `⋃₀ {A ∈ M | x ∉ A}` of all members of `M` avoiding `x`.

## Main results

* `Order.IsCutset.mono`, `Order.isCutset_univ`, `Order.not_isCutset_empty`,
  `Order.isCutset_singleton_bot`, `Order.isCutset_singleton_top`, `Order.minimal_isCutset_iff`,
  `Order.minimal_isCutset_singleton_bot`, `Order.minimal_isCutset_singleton_top`: monotonicity,
  trivial examples, and inclusion-minimality for cutsets.
* `OrderIso.isCutset_image_iff`, `OrderIso.minimal_isCutset_image_iff`,
  `OrderIso.isNontrivialCutset_image_iff`, `Equiv.isCutset_image_toOrderIsoSet_iff`,
  `Equiv.minimal_isCutset_image_toOrderIsoSet_iff`,
  `Equiv.isNontrivialCutset_image_toOrderIsoSet_iff`: invariance of cutsets, minimal cutsets, and
  nontrivial cutsets under order isomorphisms and induced power-set bijections.
* `IsMaxChain.sSup_mem`, `IsMaxChain.sInf_mem`, `IsMaxChain.sUnion_mem`, `IsMaxChain.sInter_mem`:
  closure of maximal chains in complete lattices under arbitrary `sSup` and `sInf`, and in
  power-set lattices under `⋃₀` and `⋂₀`.
* `Set.maxChainPred_ssubset_maxChainAtom`, `Set.maxChainPred_eq_diff_singleton`,
  `Set.not_exists_mem_ssubset_between_maxChainPred_maxChainAtom`, `Set.maxChainAtom_injective`,
  `Set.not_denselyOrdered_of_isMaxChain`: the covering pair `Set.maxChainPred M x =
  Set.maxChainAtom M x \ {x}`, injectivity of `Set.maxChainAtom M`, and non-density of maximal
  chains in nonempty power-set lattices.

## References

* B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, doi:10.1017/cbo9780511809088, ISBN 0-521-78451-4.
* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge Studies in Advanced
  Mathematics 49, Cambridge University Press, 2012, ISBN 978-1-107-60262-5.
* J. Ginsburg, I. Rival, and B. Sands, *Antichains and Finite Sets that Meet all Maximal Chains*,
  Canadian Journal of Mathematics 38 (1986), doi:10.4153/cjm-1986-031-3.
* P. A. Grillet, *Maximal chains and antichains*, Fundamenta Mathematicae 65 (1969), 157–167,
  doi:10.4064/fm-65-2-157-167.
* John Ginsburg, Bill Sands, *Cutsets in ${\mathcal P}(X)$*, arXiv:2508.10221 (2025) (source
  licensed under CC BY 4.0).

## Tags

cutset, maximal chain, complete lattice, power set, covering pair
-/

public section

namespace Order

section LE

variable {P : Type*} [LE P] {C D : Set P}

/-- A subset `C` of an ordered type `P` is a *cutset* if it intersects every maximal chain of
`P`. -/
@[expose] def IsCutset (C : Set P) : Prop :=
  ∀ ⦃M : Set P⦄, IsMaxChain (· ≤ ·) M → (C ∩ M).Nonempty

/-- Definitional unfolding of `Order.IsCutset`. -/
theorem isCutset_def (C : Set P) :
    IsCutset C = ∀ ⦃M : Set P⦄, IsMaxChain (· ≤ ·) M → (C ∩ M).Nonempty :=
  rfl

/-- Characterization of `Order.IsCutset` by intersecting every maximal chain. -/
theorem isCutset_iff : IsCutset C ↔ ∀ ⦃M : Set P⦄, IsMaxChain (· ≤ ·) M → (C ∩ M).Nonempty :=
  Iff.rfl

/-- Any superset of a cutset is a cutset. -/
theorem IsCutset.mono (hC : IsCutset C) (hCD : C ⊆ D) : IsCutset D :=
  fun _ hM ↦ (hC hM).mono (Set.inter_subset_inter_left _ hCD)

/-- In a nonempty ordered type, `Set.univ` is a cutset. -/
theorem isCutset_univ [Nonempty P] : IsCutset (Set.univ : Set P) := by
  intro M hM
  rw [Set.univ_inter]
  exact hM.nonempty_iff.mp ‹Nonempty P›

/-- The empty set is never a cutset, as every ordered type admits a maximal chain. -/
theorem not_isCutset_empty : ¬ IsCutset (∅ : Set P) := by
  intro h
  obtain ⟨_, hmem, _⟩ := h (maxChain_spec (r := (· ≤ ·)))
  exact hmem

/-- In an order with bottom element `⊥`, the singleton `{⊥}` is a cutset. -/
theorem isCutset_singleton_bot [OrderBot P] : IsCutset ({⊥} : Set P) :=
  fun _ hM ↦ ⟨⊥, Set.mem_singleton ⊥, hM.bot_mem⟩

/-- In an order with top element `⊤`, the singleton `{⊤}` is a cutset. -/
theorem isCutset_singleton_top [OrderTop P] : IsCutset ({⊤} : Set P) :=
  fun _ hM ↦ ⟨⊤, Set.mem_singleton ⊤, hM.top_mem⟩

/-- A subset is an inclusion-minimal cutset if and only if it is a cutset and removing any single
element destroys the cutset property. -/
theorem minimal_isCutset_iff :
    Minimal IsCutset C ↔ IsCutset C ∧ ∀ x ∈ C, ¬ IsCutset (C \ {x}) :=
  Set.minimal_iff_forall_sdiff_singleton fun _ _ ht hts ↦ ht.mono hts

/-- The singleton `{⊥}` is an inclusion-minimal cutset. -/
@[simp]
theorem minimal_isCutset_singleton_bot [OrderBot P] : Minimal IsCutset ({⊥} : Set P) := by
  rw [minimal_isCutset_iff]
  refine ⟨isCutset_singleton_bot, ?_⟩
  rintro x rfl
  rw [Set.sdiff_self]
  exact not_isCutset_empty

/-- The singleton `{⊤}` is an inclusion-minimal cutset. -/
@[simp]
theorem minimal_isCutset_singleton_top [OrderTop P] : Minimal IsCutset ({⊤} : Set P) := by
  rw [minimal_isCutset_iff]
  refine ⟨isCutset_singleton_top, ?_⟩
  rintro x rfl
  rw [Set.sdiff_self]
  exact not_isCutset_empty

end LE

section BoundedOrder

variable {P : Type*} [LE P] [BoundedOrder P] {C : Set P}

/-- A cutset in a bounded order is *nontrivial* if it contains neither `⊤` nor `⊥`. -/
@[expose] def IsNontrivialCutset (C : Set P) : Prop :=
  IsCutset C ∧ ⊤ ∉ C ∧ ⊥ ∉ C

/-- Definitional unfolding of `Order.IsNontrivialCutset`. -/
theorem isNontrivialCutset_def (C : Set P) :
    IsNontrivialCutset C = (IsCutset C ∧ ⊤ ∉ C ∧ ⊥ ∉ C) :=
  rfl

/-- Characterization of `Order.IsNontrivialCutset`. -/
theorem isNontrivialCutset_iff : IsNontrivialCutset C ↔ IsCutset C ∧ ⊤ ∉ C ∧ ⊥ ∉ C :=
  Iff.rfl

/-- In a power-set lattice `Set α`, a family `F` is a nontrivial cutset if and only if it is a
cutset containing neither `Set.univ` nor `∅`. -/
theorem isNontrivialCutset_set_iff {α : Type*} {F : Set (Set α)} :
    IsNontrivialCutset F ↔ IsCutset F ∧ Set.univ ∉ F ∧ ∅ ∉ F :=
  Iff.rfl

end BoundedOrder

end Order

namespace OrderIso

/-- An order isomorphism preserves and reflects the cutset property on images. -/
theorem isCutset_image_iff {P Q : Type*} [LE P] [LE Q] (e : P ≃o Q) {C : Set P} :
    Order.IsCutset (e '' C) ↔ Order.IsCutset C := by
  refine ⟨fun h M hM ↦ ?_, fun h M hM ↦ ?_⟩
  · obtain ⟨y, ⟨x, hxC, rfl⟩, hyM⟩ := h (hM.image e)
    obtain ⟨x', hx'M, hxx'⟩ := hyM
    exact ⟨x, hxC, e.injective hxx' ▸ hx'M⟩
  · obtain ⟨x, hxC, hxM⟩ := h (hM.image e.symm)
    obtain ⟨y, hyM, hyx⟩ := hxM
    refine ⟨e x, Set.mem_image_of_mem e hxC, ?_⟩
    rw [← hyx, e.apply_symm_apply]
    exact hyM

/-- An order isomorphism preserves and reflects inclusion-minimal cutsets on images. -/
theorem minimal_isCutset_image_iff {P Q : Type*} [LE P] [LE Q] (e : P ≃o Q) {C : Set P} :
    Minimal Order.IsCutset (e '' C) ↔ Minimal Order.IsCutset C := by
  simp only [Order.minimal_isCutset_iff, e.isCutset_image_iff, Set.mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  rw [← Set.image_singleton, ← Set.image_sdiff e.injective, e.isCutset_image_iff]

/-- An order isomorphism between bounded partial orders preserves and reflects nontrivial cutsets
on images. -/
theorem isNontrivialCutset_image_iff {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [BoundedOrder P] [BoundedOrder Q] (e : P ≃o Q) {C : Set P} :
    Order.IsNontrivialCutset (e '' C) ↔ Order.IsNontrivialCutset C := by
  simp only [Order.isNontrivialCutset_iff, e.isCutset_image_iff]
  rw [← e.map_top, ← e.map_bot, e.injective.mem_set_image, e.injective.mem_set_image]

end OrderIso

namespace Equiv

/-- A bijection `α ≃ β` preserves and reflects cutsets in power-set lattices via
`Equiv.toOrderIsoSet`. -/
theorem isCutset_image_toOrderIsoSet_iff {α β : Type*} (e : α ≃ β) {F : Set (Set α)} :
    Order.IsCutset (e.toOrderIsoSet '' F) ↔ Order.IsCutset F :=
  e.toOrderIsoSet.isCutset_image_iff

/-- A bijection `α ≃ β` preserves and reflects inclusion-minimal cutsets in power-set lattices via
`Equiv.toOrderIsoSet`. -/
theorem minimal_isCutset_image_toOrderIsoSet_iff {α β : Type*} (e : α ≃ β) {F : Set (Set α)} :
    Minimal Order.IsCutset (e.toOrderIsoSet '' F) ↔ Minimal Order.IsCutset F :=
  e.toOrderIsoSet.minimal_isCutset_image_iff

/-- A bijection `α ≃ β` preserves and reflects nontrivial cutsets in power-set lattices via
`Equiv.toOrderIsoSet`. -/
theorem isNontrivialCutset_image_toOrderIsoSet_iff {α β : Type*} (e : α ≃ β) {F : Set (Set α)} :
    Order.IsNontrivialCutset (e.toOrderIsoSet '' F) ↔ Order.IsNontrivialCutset F :=
  e.toOrderIsoSet.isNontrivialCutset_image_iff

end Equiv

namespace IsMaxChain

/-- Any maximal chain in a complete lattice contains the supremum of each of its subsets. -/
theorem sSup_mem {P : Type*} [CompleteLattice P] {M : Set P} (hM : IsMaxChain (· ≤ ·) M)
    {S : Set P} (hS : S ⊆ M) : sSup S ∈ M := by
  have hchain : IsChain (· ≤ ·) (insert (sSup S) M) := by
    refine hM.isChain.insert fun x hxM _ ↦ ?_
    by_cases hex : ∃ y ∈ S, x ≤ y
    · obtain ⟨y, hyS, hxy⟩ := hex
      exact Or.inr (hxy.trans (le_sSup hyS))
    · push Not at hex
      refine Or.inl (sSup_le fun y hyS ↦ ?_)
      exact (hM.isChain.total hxM (hS hyS)).resolve_left (hex y hyS)
  have heq : M = insert (sSup S) M := hM.2 hchain (Set.subset_insert _ _)
  exact heq ▸ Set.mem_insert (sSup S) M

/-- Any maximal chain in a complete lattice contains the infimum of each of its subsets. -/
theorem sInf_mem {P : Type*} [CompleteLattice P] {M : Set P} (hM : IsMaxChain (· ≤ ·) M)
    {S : Set P} (hS : S ⊆ M) : sInf S ∈ M :=
  sSup_mem (P := Pᵒᵈ) hM.symm hS

/-- Any maximal chain in a power-set lattice contains the union of each of its subfamilies. -/
theorem sUnion_mem {α : Type*} {M : Set (Set α)} (hM : IsMaxChain (· ≤ ·) M)
    {S : Set (Set α)} (hS : S ⊆ M) : ⋃₀ S ∈ M := by
  rw [← Set.sSup_eq_sUnion]
  exact hM.sSup_mem hS

/-- Any maximal chain in a power-set lattice contains the intersection of each of its
subfamilies. -/
theorem sInter_mem {α : Type*} {M : Set (Set α)} (hM : IsMaxChain (· ≤ ·) M)
    {S : Set (Set α)} (hS : S ⊆ M) : ⋂₀ S ∈ M := by
  rw [← Set.sInf_eq_sInter]
  exact hM.sInf_mem hS

end IsMaxChain

namespace Set

section MaxChainAtom

variable {α : Type*} {M : Set (Set α)} {x y : α} {A : Set α}

/-- The smallest member of a maximal chain `M` of subsets containing `x`, defined as the
intersection of all members of `M` containing `x`. -/
@[expose] def maxChainAtom (M : Set (Set α)) (x : α) : Set α :=
  ⋂₀ {A ∈ M | x ∈ A}

/-- Definitional unfolding of `Set.maxChainAtom`. -/
theorem maxChainAtom_def (M : Set (Set α)) (x : α) :
    maxChainAtom M x = ⋂₀ {A ∈ M | x ∈ A} :=
  rfl

/-- Membership characterization for `Set.maxChainAtom`. -/
theorem mem_maxChainAtom_iff : y ∈ maxChainAtom M x ↔ ∀ A ∈ M, x ∈ A → y ∈ A := by
  simp [maxChainAtom]

/-- For a maximal chain `M`, `Set.maxChainAtom M x` belongs to `M`. -/
theorem maxChainAtom_mem (hM : IsMaxChain (· ≤ ·) M) (x : α) : maxChainAtom M x ∈ M :=
  hM.sInter_mem fun _ hA ↦ hA.1

/-- Every element `x` belongs to `Set.maxChainAtom M x`. -/
theorem mem_maxChainAtom_self (M : Set (Set α)) (x : α) : x ∈ maxChainAtom M x :=
  mem_maxChainAtom_iff.mpr fun _ _ hxA ↦ hxA

/-- For `A ∈ M`, `Set.maxChainAtom M x ⊆ A` if and only if `x ∈ A`. -/
theorem maxChainAtom_subset_iff (hA : A ∈ M) :
    maxChainAtom M x ⊆ A ↔ x ∈ A :=
  ⟨fun hsub ↦ hsub (mem_maxChainAtom_self M x),
    fun hxA ↦ Set.sInter_subset_of_mem ⟨hA, hxA⟩⟩

/-- The largest member of a maximal chain `M` of subsets not containing `x`, defined as the union
of all members of `M` avoiding `x`. -/
@[expose] def maxChainPred (M : Set (Set α)) (x : α) : Set α :=
  ⋃₀ {A ∈ M | x ∉ A}

/-- Definitional unfolding of `Set.maxChainPred`. -/
theorem maxChainPred_def (M : Set (Set α)) (x : α) :
    maxChainPred M x = ⋃₀ {A ∈ M | x ∉ A} :=
  rfl

/-- Membership characterization for `Set.maxChainPred`. -/
theorem mem_maxChainPred_iff : y ∈ maxChainPred M x ↔ ∃ A ∈ M, x ∉ A ∧ y ∈ A := by
  simp only [maxChainPred, Set.mem_sUnion, Set.mem_ofPred_eq, and_assoc]

/-- For a maximal chain `M`, `Set.maxChainPred M x` belongs to `M`. -/
theorem maxChainPred_mem (hM : IsMaxChain (· ≤ ·) M) (x : α) : maxChainPred M x ∈ M :=
  hM.sUnion_mem fun _ hA ↦ hA.1

/-- No element `x` belongs to `Set.maxChainPred M x`. -/
theorem notMem_maxChainPred_self (M : Set (Set α)) (x : α) : x ∉ maxChainPred M x := by
  rw [mem_maxChainPred_iff]
  rintro ⟨_, _, hxA, hxA'⟩
  exact hxA hxA'

/-- For `A ∈ M`, `A ⊆ Set.maxChainPred M x` if and only if `x ∉ A`. -/
theorem subset_maxChainPred_iff (hA : A ∈ M) :
    A ⊆ maxChainPred M x ↔ x ∉ A :=
  ⟨fun hsub hxA ↦ notMem_maxChainPred_self M x (hsub hxA),
    fun hxA ↦ Set.subset_sUnion_of_mem ⟨hA, hxA⟩⟩

/-- In a maximal chain `M` of subsets, `Set.maxChainPred M x` is strictly contained in
`Set.maxChainAtom M x`. -/
theorem maxChainPred_ssubset_maxChainAtom (hM : IsMaxChain (· ≤ ·) M) (x : α) :
    maxChainPred M x ⊂ maxChainAtom M x := by
  refine ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · refine (hM.isChain.total (maxChainPred_mem hM x) (maxChainAtom_mem hM x)).resolve_right ?_
    intro hsub
    exact notMem_maxChainPred_self M x (hsub (mem_maxChainAtom_self M x))
  · intro heq
    have hx : x ∈ maxChainPred M x := heq ▸ mem_maxChainAtom_self M x
    exact notMem_maxChainPred_self M x hx

/-- In a maximal chain `M` of subsets, `Set.maxChainPred M x` equals
`Set.maxChainAtom M x \ {x}`. -/
theorem maxChainPred_eq_diff_singleton (hM : IsMaxChain (· ≤ ·) M) (x : α) :
    maxChainPred M x = maxChainAtom M x \ {x} := by
  have hpred_sub : maxChainPred M x ⊆ maxChainAtom M x \ {x} :=
    subset_sdiff_singleton (maxChainPred_ssubset_maxChainAtom hM x).subset
      (notMem_maxChainPred_self M x)
  apply Subset.antisymm hpred_sub
  let A : Set α := maxChainAtom M x \ {x}
  have hchain : IsChain (· ≤ ·) (insert A M) := by
    refine hM.isChain.insert fun B hBM _ ↦ ?_
    by_cases hxB : x ∈ B
    · exact Or.inl (sdiff_subset.trans ((maxChainAtom_subset_iff hBM).mpr hxB))
    · exact Or.inr (((subset_maxChainPred_iff hBM).mpr hxB).trans hpred_sub)
  have hAM : A ∈ M := by
    have heq : M = insert A M := hM.2 hchain (subset_insert _ _)
    exact heq ▸ mem_insert A M
  exact (subset_maxChainPred_iff hAM).mpr fun hxA ↦ hxA.2 rfl

/-- No member of a family `M` of subsets lies strictly between `Set.maxChainPred M x` and
`Set.maxChainAtom M x`. -/
theorem not_exists_mem_ssubset_between_maxChainPred_maxChainAtom (M : Set (Set α)) (x : α) :
    ¬ ∃ A ∈ M, maxChainPred M x ⊂ A ∧ A ⊂ maxChainAtom M x := by
  rintro ⟨A, hAM, hlt1, hlt2⟩
  by_cases hxA : x ∈ A
  · exact hlt2.not_ge ((maxChainAtom_subset_iff hAM).mpr hxA)
  · exact hlt1.not_ge ((subset_maxChainPred_iff hAM).mpr hxA)

/-- The map `x ↦ Set.maxChainAtom M x` is injective for any maximal chain `M` of subsets. -/
theorem maxChainAtom_injective (hM : IsMaxChain (· ≤ ·) M) :
    Function.Injective (maxChainAtom M) := by
  intro x y heq
  by_contra hne
  have hy_atom : y ∈ maxChainAtom M x := heq ▸ mem_maxChainAtom_self M y
  have hy_pred : y ∈ maxChainPred M x := by
    rw [maxChainPred_eq_diff_singleton hM x]
    exact ⟨hy_atom, fun hxy ↦ hne hxy.symm⟩
  have hsub : maxChainAtom M y ⊆ maxChainPred M x :=
    (maxChainAtom_subset_iff (maxChainPred_mem hM x)).mpr hy_pred
  rw [← heq] at hsub
  exact (maxChainPred_ssubset_maxChainAtom hM x).not_ge hsub

/-- No maximal chain in a nonempty power-set lattice is densely ordered. -/
theorem not_denselyOrdered_of_isMaxChain [Nonempty α] {M : Set (Set α)}
    (hM : IsMaxChain (· ≤ ·) M) : ¬ DenselyOrdered M := by
  intro hdense
  let x : α := Classical.arbitrary α
  let a : M := ⟨maxChainPred M x, maxChainPred_mem hM x⟩
  let b : M := ⟨maxChainAtom M x, maxChainAtom_mem hM x⟩
  have hab : a < b := Subtype.mk_lt_mk.mpr (maxChainPred_ssubset_maxChainAtom hM x)
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  exact not_exists_mem_ssubset_between_maxChainPred_maxChainAtom M x
    ⟨c.val, c.property, Subtype.mk_lt_mk.mp hac, Subtype.mk_lt_mk.mp hcb⟩

end MaxChainAtom

end Set
