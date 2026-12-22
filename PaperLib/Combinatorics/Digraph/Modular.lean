module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.Modular

import Mathlib.Tactic.FinCases

/-!
# Directed Graph Modules, Strong and Weak Modules, Prime Digraphs, and Modular Quotients

This module develops directed graph modules (clans), prime (indecomposable) digraphs, overlapping
sets, strong and weak modules, directed modular partitions, and directed modular quotients over
arbitrary (possibly infinite or looped) vertex types, following Gallai (1967), Ehrenfeucht, Harju,
and Rozenberg (1999), McConnell and de Montgolfier (2005), and Habib and Paul (2010), under
standard Lean axioms.

## Main declarations

* `Digraph.IsModule`, `Digraph.isModule_iff_forall_or_forall_not`,
  `Digraph.IsModule.isModule_image_iff_induce`, `Digraph.IsModule.isModule_subset_iff`,
  `Digraph.IsModule.inter`, `Digraph.IsModule.union_of_nonempty_inter`,
  `Digraph.IsModule.sdiff_of_not_subset`, `Digraph.IsModule.symmDiff`
* `Digraph.IsPrimeDigraph`, `Digraph.not_isPrimeDigraph_iff`,
  `Digraph.isPrimeDigraph_of_ncard_le_two`, `Digraph.Iso.isPrimeDigraph_iff`
* `Digraph.ModulesOverlap`, `Digraph.IsStrongModule`, `Digraph.IsWeakModule`,
  `Digraph.IsStrongModule.subset_or_subset_of_nonempty_inter`,
  `Digraph.IsStrongModule.isStrongModule_image_iff_induce`,
  `Digraph.IsStrongModule.isStrongModule_subset_iff`
* `Digraph.IsModularPartition`, `Digraph.modularQuotient`,
  `Digraph.IsModularPartition.modularQuotient_adj_iff_forall`,
  `Digraph.IsModularPartition.quotientIsoInduce`,
  `Digraph.IsModularPartition.isModule_biUnion_iff`,
  `Digraph.IsModularPartition.isStrongModule_biUnion_iff`
* `SimpleGraph.isModule_toDigraph`, `SimpleGraph.isPrimeDigraph_toDigraph`,
  `SimpleGraph.isModularPartition_toDigraph`, `SimpleGraph.modularQuotient_toDigraph`

## References

* Henning Koehler, *Modular decomposition of transitive graphs and transitively orienting their
  complements*, arXiv:1710.04333 (2017) (source licensed under CC BY 4.0).
-/

public section

open Function

namespace Digraph

/-! ### 1. Directed Modules and Weakly Partitive Closure -/

section Modules
variable {V W : Type*} {D D₁ D₂ : Digraph V} {E : Digraph W} {M N A B : Set V}

/-- A vertex subset `M : Set V` is a *module* (or *clan*) of `D : Digraph V` if every external
vertex `x ∉ M` has uniform incoming and outgoing adjacency across `M`. -/
def IsModule (D : Digraph V) (M : Set V) : Prop :=
  ∀ ⦃x : V⦄, x ∉ M → ∀ ⦃u v : V⦄, u ∈ M → v ∈ M →
    (D.Adj x u ↔ D.Adj x v) ∧ (D.Adj u x ↔ D.Adj v x)

theorem isModule_def (D : Digraph V) (M : Set V) :
    D.IsModule M = (∀ ⦃x : V⦄, x ∉ M → ∀ ⦃u v : V⦄, u ∈ M → v ∈ M →
      (D.Adj x u ↔ D.Adj x v) ∧ (D.Adj u x ↔ D.Adj v x)) := by rfl

@[grind =] theorem isModule_iff :
    D.IsModule M ↔ ∀ ⦃x : V⦄, x ∉ M → ∀ ⦃u v : V⦄, u ∈ M → v ∈ M →
      (D.Adj x u ↔ D.Adj x v) ∧ (D.Adj u x ↔ D.Adj v x) := by rfl

theorem IsModule.adj_iff_right (hM : D.IsModule M) {x u v : V} (hx : x ∉ M) (hu : u ∈ M)
    (hv : v ∈ M) : D.Adj x u ↔ D.Adj x v := (hM hx hu hv).1

theorem IsModule.adj_iff_left (hM : D.IsModule M) {x u v : V} (hx : x ∉ M) (hu : u ∈ M)
    (hv : v ∈ M) : D.Adj u x ↔ D.Adj v x := (hM hx hu hv).2

/-- All-or-nothing characterization of `Digraph.IsModule` at each external vertex `x ∉ M`. -/
theorem isModule_iff_forall_or_forall_not :
    D.IsModule M ↔ ∀ ⦃x : V⦄, x ∉ M →
      ((∀ u ∈ M, D.Adj x u) ∨ (∀ u ∈ M, ¬ D.Adj x u)) ∧
      ((∀ u ∈ M, D.Adj u x) ∨ (∀ u ∈ M, ¬ D.Adj u x)) := by
  refine ⟨fun hM x hx ↦ ⟨?_, ?_⟩, fun h x hx u v hu hv ↦ ?_⟩
  · by_cases hex : ∃ u ∈ M, D.Adj x u
    · obtain ⟨u₀, hu₀, hadj⟩ := hex; exact .inl fun u hu ↦ (hM.adj_iff_right hx hu₀ hu).mp hadj
    · push Not at hex; exact .inr hex
  · by_cases hex : ∃ u ∈ M, D.Adj u x
    · obtain ⟨u₀, hu₀, hadj⟩ := hex; exact .inl fun u hu ↦ (hM.adj_iff_left hx hu₀ hu).mp hadj
    · push Not at hex; exact .inr hex
  · obtain ⟨hin, hout⟩ := h hx
    exact ⟨hin.elim (fun ha ↦ ⟨fun _ ↦ ha v hv, fun _ ↦ ha u hu⟩)
        (fun hn ↦ ⟨fun hxu ↦ (hn u hu hxu).elim, fun hxv ↦ (hn v hv hxv).elim⟩),
      hout.elim (fun ha ↦ ⟨fun _ ↦ ha v hv, fun _ ↦ ha u hu⟩)
        (fun hn ↦ ⟨fun hux ↦ (hn u hu hux).elim, fun hvx ↦ (hn v hv hvx).elim⟩)⟩

theorem isModule_of_subsingleton (hM : M.Subsingleton) : D.IsModule M :=
  fun _ _ _ _ hu hv ↦ by rw [hM hu hv]; exact ⟨Iff.rfl, Iff.rfl⟩

theorem IsTrivialModule.isModule (hM : SimpleGraph.IsTrivialModule M) : D.IsModule M :=
  hM.elim (fun h ↦ h ▸ fun x hx ↦ (hx (Set.mem_univ x)).elim) isModule_of_subsingleton

@[simp] theorem isModule_empty (D : Digraph V) : D.IsModule ∅ :=
  IsTrivialModule.isModule SimpleGraph.isTrivialModule_empty

@[simp] theorem isModule_univ (D : Digraph V) : D.IsModule Set.univ :=
  IsTrivialModule.isModule SimpleGraph.isTrivialModule_univ

@[simp] theorem isModule_singleton (D : Digraph V) (v : V) : D.IsModule {v} :=
  IsTrivialModule.isModule (SimpleGraph.isTrivialModule_singleton v)

@[simp] theorem isModule_bot (M : Set V) : (⊥ : Digraph V).IsModule M :=
  fun _ _ _ _ _ _ ↦ ⟨Iff.rfl, Iff.rfl⟩

@[simp] theorem isModule_top (M : Set V) : (⊤ : Digraph V).IsModule M :=
  fun _ _ _ _ _ _ ↦ ⟨Iff.rfl, Iff.rfl⟩

@[simp] theorem isModule_reverse_iff : D.reverse.IsModule M ↔ D.IsModule M :=
  ⟨fun h _ hx _ _ hu hv ↦ (h hx hu hv).symm, fun h _ hx _ _ hu hv ↦ (h hx hu hv).symm⟩

@[simp] theorem isModule_loopless_iff : D.loopless.IsModule M ↔ D.IsModule M := by
  refine ⟨fun h x hx u v hu hv ↦ ?_, fun h x hx u v hu hv ↦ ?_⟩ <;>
  · have hxu : x ≠ u := fun heq ↦ hx (heq ▸ hu); have hxv : x ≠ v := fun heq ↦ hx (heq ▸ hv)
    simpa [loopless_adj, hxu, hxv, hxu.symm, hxv.symm] using h hx hu hv

@[simp] theorem isModule_compl_iff : Dᶜ.IsModule M ↔ D.IsModule M := by
  simp only [isModule_iff, compl_adj, not_iff_not]

theorem IsModule.sup (h₁ : D₁.IsModule M) (h₂ : D₂.IsModule M) : (D₁ ⊔ D₂).IsModule M :=
  fun _ hx _ _ hu hv ↦ ⟨or_congr (h₁.adj_iff_right hx hu hv) (h₂.adj_iff_right hx hu hv),
    or_congr (h₁.adj_iff_left hx hu hv) (h₂.adj_iff_left hx hu hv)⟩

theorem IsModule.inf (h₁ : D₁.IsModule M) (h₂ : D₂.IsModule M) : (D₁ ⊓ D₂).IsModule M :=
  fun _ hx _ _ hu hv ↦ ⟨and_congr (h₁.adj_iff_right hx hu hv) (h₂.adj_iff_right hx hu hv),
    and_congr (h₁.adj_iff_left hx hu hv) (h₂.adj_iff_left hx hu hv)⟩

theorem IsModule.sdiff (h₁ : D₁.IsModule M) (h₂ : D₂.IsModule M) : (D₁ \ D₂).IsModule M :=
  h₁.inf (isModule_compl_iff.mpr h₂)

/-- Every module of `D` is a module of its inclusive underlying simple graph. -/
theorem IsModule.toSimpleGraphInclusive (hM : D.IsModule M) :
    D.toSimpleGraphInclusive.IsModule M := by
  intro x hx u v hu hv
  have hxu : x ≠ u := fun heq ↦ hx (heq ▸ hu); have hxv : x ≠ v := fun heq ↦ hx (heq ▸ hv)
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ne_eq, hxu, hxv,
    not_false_eq_true, true_and]
  exact or_congr (hM.adj_iff_right hx hu hv) (hM.adj_iff_left hx hu hv)

/-- Every module of `D` is a module of its strict underlying simple graph. -/
theorem IsModule.toSimpleGraphStrict (hM : D.IsModule M) : D.toSimpleGraphStrict.IsModule M := by
  intro x hx u v hu hv
  have hxu : x ≠ u := fun heq ↦ hx (heq ▸ hu); have hxv : x ≠ v := fun heq ↦ hx (heq ▸ hv)
  simp only [Digraph.toSimpleGraphStrict, ne_eq, hxu, hxv, not_false_eq_true, true_and]
  exact and_congr (hM.adj_iff_right hx hu hv) (hM.adj_iff_left hx hu hv)

theorem Embedding.isModule_preimage (f : D.Embedding E) {K : Set W} (hK : E.IsModule K) :
    D.IsModule (f ⁻¹' K) := fun _ hx _ _ hu hv ↦ by simpa only [f.map_rel_iff] using hK hx hu hv

theorem IsModule.induce (hM : D.IsModule M) (S : Set V) :
    (D.induce S).IsModule (Subtype.val ⁻¹' M) :=
  fun _ hx _ _ hu hv ↦ by simpa only [induce_adj] using hM hx hu hv

/-- Nested module transitivity on induced subdigraphs `D.induce M`. -/
theorem IsModule.isModule_image_iff_induce (hM : D.IsModule M) (S : Set M) :
    D.IsModule (Subtype.val '' S) ↔ (D.induce M).IsModule S := by
  refine ⟨fun h ↦ by simpa only [Subtype.val_injective.preimage_image] using h.induce M,
    fun hS x hx u v hu hv ↦ ?_⟩
  obtain ⟨u', hu', rfl⟩ := hu; obtain ⟨v', hv', rfl⟩ := hv
  by_cases hxM : x ∈ M
  · simpa only [induce_adj] using
      hS (fun hmem : (⟨x, hxM⟩ : M) ∈ S ↦ hx ⟨⟨x, hxM⟩, hmem, rfl⟩) hu' hv'
  · exact hM hxM u'.property v'.property

theorem IsModule.isModule_subset_iff (hM : D.IsModule M) (hNM : N ⊆ M) :
    D.IsModule N ↔ (D.induce M).IsModule (Subtype.val ⁻¹' N) := by
  rw [← hM.isModule_image_iff_induce, Subtype.image_preimage_coe,
    Set.inter_eq_self_of_subset_right hNM]

/-- The intersection `A ∩ B` of two modules of `D` is a module of `D`. -/
theorem IsModule.inter (hA : D.IsModule A) (hB : D.IsModule B) : D.IsModule (A ∩ B) :=
  fun _ hx _ _ hu hv ↦ (not_and_or.mp hx).elim (fun hxA ↦ hA hxA hu.1 hv.1)
    (fun hxB ↦ hB hxB hu.2 hv.2)

/-- The union `A ∪ B` of two intersecting modules of `D` is a module of `D`. -/
theorem IsModule.union_of_nonempty_inter (hA : D.IsModule A) (hB : D.IsModule B)
    (hAB : (A ∩ B).Nonempty) : D.IsModule (A ∪ B) := by
  obtain ⟨w, hwA, hwB⟩ := hAB; intro x hx u v hu hv; rw [Set.mem_union, not_or] at hx
  have haux (z) (hz : z ∈ A ∪ B) : (D.Adj x z ↔ D.Adj x w) ∧ (D.Adj z x ↔ D.Adj w x) :=
    hz.elim (fun hzA ↦ hA hx.1 hzA hwA) (fun hzB ↦ hB hx.2 hzB hwB)
  exact ⟨(haux u hu).1.trans (haux v hv).1.symm, (haux u hu).2.trans (haux v hv).2.symm⟩

/-- Set-difference closure: if `A` and `B` are modules of `D` with `¬ B ⊆ A`, then `A \ B` is a
module of `D`. -/
theorem IsModule.sdiff_of_not_subset (hA : D.IsModule A) (hB : D.IsModule B) (hBA : ¬ B ⊆ A) :
    D.IsModule (A \ B) := by
  obtain ⟨b₀, hb₀B, hb₀A⟩ := Set.not_subset.mp hBA; intro x hx u v hu hv
  by_cases hxA : x ∈ A
  · have hxB : x ∈ B := by by_contra hxB; exact hx ⟨hxA, hxB⟩
    exact ⟨(hB.adj_iff_left hu.2 hxB hb₀B).trans <|
        (hA.adj_iff_right hb₀A hu.1 hv.1).trans (hB.adj_iff_left hv.2 hb₀B hxB),
      (hB.adj_iff_right hu.2 hxB hb₀B).trans <|
        (hA.adj_iff_left hb₀A hu.1 hv.1).trans (hB.adj_iff_right hv.2 hb₀B hxB)⟩
  · exact hA hxA hu.1 hv.1

/-- On a symmetric digraph `D`, strictly overlapping modules `A` and `B` have symmetric difference
`symmDiff A B` also a module of `D`. -/
theorem IsModule.symmDiff (hsymm : D.IsSymmetric) (hA : D.IsModule A) (hB : D.IsModule B)
    (hAB : (A ∩ B).Nonempty) (hAB' : ¬ A ⊆ B) (hBA' : ¬ B ⊆ A) :
    D.IsModule (_root_.symmDiff A B) := by
  obtain ⟨a₀, ha₀A, ha₀B⟩ := Set.not_subset.mp hAB'
  obtain ⟨b₀, hb₀B, hb₀A⟩ := Set.not_subset.mp hBA'
  have hsymm_iff {p q : V} : D.Adj p q ↔ D.Adj q p := ⟨@hsymm _ _, @hsymm _ _⟩
  intro x hx u v hu hv
  by_cases hxU : x ∈ A ∪ B
  · have hxI : x ∈ A ∩ B := by
      rcases hxU with hxA | hxB
      · exact ⟨hxA, by by_contra hxB; exact hx (.inl ⟨hxA, hxB⟩)⟩
      · exact ⟨by by_contra hxA; exact hx (.inr ⟨hxB, hxA⟩), hxB⟩
    have haux : ∀ z ∈ _root_.symmDiff A B, D.Adj x z ↔ D.Adj a₀ b₀ := by
      rintro z (⟨hzA, hzB⟩ | ⟨hzB, hzA⟩)
      · exact (hB.adj_iff_left hzB hxI.2 hb₀B).trans
          ((hA.adj_iff_right hb₀A hzA ha₀A).trans hsymm_iff)
      · exact (hA.adj_iff_left hzA hxI.1 ha₀A).trans (hB.adj_iff_right ha₀B hzB hb₀B)
    have hright : D.Adj x u ↔ D.Adj x v := (haux u hu).trans (haux v hv).symm
    exact ⟨hright, hsymm_iff.trans (hright.trans hsymm_iff)⟩
  · exact (hA.union_of_nonempty_inter hB hAB) hxU
      (Set.symmDiff_subset_union hu) (Set.symmDiff_subset_union hv)

theorem Iso.isModule_image_iff (φ : D.Iso E) {M : Set V} : E.IsModule (φ '' M) ↔ D.IsModule M := by
  refine ⟨fun hM x hx u v hu hv ↦ ?_, fun hM y hy u' v' hu' hv' ↦ ?_⟩
  · have hx' : φ x ∉ φ '' M := fun ⟨z, hz, hzx⟩ ↦ hx (φ.injective hzx ▸ hz)
    simpa only [φ.map_rel_iff] using hM hx' ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
  · obtain ⟨u, hu, rfl⟩ := hu'; obtain ⟨v, hv, rfl⟩ := hv'; obtain ⟨x, rfl⟩ := φ.surjective y
    simpa only [φ.map_rel_iff] using hM (fun hx ↦ hy ⟨x, hx, rfl⟩) hu hv

theorem Iso.isModule_preimage_iff (φ : D.Iso E) {K : Set W} : D.IsModule (φ ⁻¹' K) ↔ E.IsModule K :=
  by rw [← φ.isModule_image_iff, φ.surjective.image_preimage]

end Modules

/-! ### 2. Prime Digraphs -/

section PrimeDigraphs
variable {V W : Type*} {D : Digraph V} {E : Digraph W}

/-- A digraph `D : Digraph V` is *prime* (indecomposable) if every module of `D` is trivial. -/
def IsPrimeDigraph (D : Digraph V) : Prop :=
  ∀ ⦃M : Set V⦄, D.IsModule M → SimpleGraph.IsTrivialModule M

theorem isPrimeDigraph_def (D : Digraph V) :
    D.IsPrimeDigraph = (∀ ⦃M : Set V⦄, D.IsModule M → SimpleGraph.IsTrivialModule M) := by rfl

@[grind =] theorem isPrimeDigraph_iff :
    D.IsPrimeDigraph ↔ ∀ ⦃M : Set V⦄, D.IsModule M → SimpleGraph.IsTrivialModule M := by rfl

/-- A digraph fails to be prime if and only if it admits a proper nontrivial module. -/
theorem not_isPrimeDigraph_iff :
    ¬ D.IsPrimeDigraph ↔ ∃ M : Set V, D.IsModule M ∧ M ≠ Set.univ ∧ M.Nontrivial := by
  simp only [isPrimeDigraph_iff, not_forall, SimpleGraph.not_isTrivialModule_iff, exists_prop]

theorem isPrimeDigraph_of_subsingleton [Subsingleton V] (D : Digraph V) : D.IsPrimeDigraph :=
  fun _ _ ↦ .inr Set.subsingleton_of_subsingleton

/-- Every digraph on a finite vertex type of `Set.ncard` at most `2` is prime. -/
theorem isPrimeDigraph_of_ncard_le_two [Finite V] (hV : (Set.univ : Set V).ncard ≤ 2) :
    D.IsPrimeDigraph := fun M _ ↦ by
  by_contra hntriv
  obtain ⟨hM_univ, u, hu, v, hv, huv⟩ := SimpleGraph.not_isTrivialModule_iff.mp hntriv
  have htwo : 2 ≤ M.ncard :=
    Set.ncard_pair huv ▸ Set.ncard_le_ncard (Set.pair_subset hu hv) M.toFinite
  exact hM_univ (Set.eq_of_subset_of_ncard_le (Set.subset_univ M) (hV.trans htwo) Set.univ.toFinite)

theorem isPrimeDigraph_of_natCard_le_two [Finite V] (hV : Nat.card V ≤ 2) : D.IsPrimeDigraph :=
  isPrimeDigraph_of_ncard_le_two (by rwa [Set.ncard_univ])

@[simp] theorem isPrimeDigraph_reverse_iff : D.reverse.IsPrimeDigraph ↔ D.IsPrimeDigraph := by
  simp only [isPrimeDigraph_iff, isModule_reverse_iff]

@[simp] theorem isPrimeDigraph_loopless_iff : D.loopless.IsPrimeDigraph ↔ D.IsPrimeDigraph := by
  simp only [isPrimeDigraph_iff, isModule_loopless_iff]

@[simp] theorem isPrimeDigraph_compl_iff : Dᶜ.IsPrimeDigraph ↔ D.IsPrimeDigraph := by
  simp only [isPrimeDigraph_iff, isModule_compl_iff]

/-- Digraph primality is invariant under digraph isomorphism. -/
theorem Iso.isPrimeDigraph_iff (φ : D.Iso E) : D.IsPrimeDigraph ↔ E.IsPrimeDigraph := by
  refine ⟨fun hD N hN ↦ ?_, fun hE M hM ↦ ?_⟩
  · rcases hD (φ.isModule_preimage_iff.mpr hN) with huniv | hsub
    · exact .inl (by rw [← φ.surjective.image_preimage N, huniv, Set.image_univ,
        φ.surjective.range_eq])
    · exact .inr (by rw [← φ.surjective.image_preimage N]; exact hsub.image φ)
  · rcases hE (φ.isModule_image_iff.mpr hM) with huniv | hsub
    · refine .inl (Set.eq_univ_of_forall fun v ↦ ?_)
      rcases (huniv ▸ Set.mem_univ (φ v) : φ v ∈ φ '' M) with ⟨u, hu, heq⟩
      exact φ.injective heq ▸ hu
    · exact .inr fun u hu v hv ↦ φ.injective (hsub ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩)

end PrimeDigraphs

/-! ### 3. Overlapping Sets, Strong Modules, and Weak Modules -/

section StrongAndWeakModules
variable {V W : Type*} {D : Digraph V} {E : Digraph W} {M N : Set V}

/-- Two subsets `M, N : Set V` *overlap* if they intersect and neither contains the other. -/
def ModulesOverlap (M N : Set V) : Prop := (M ∩ N).Nonempty ∧ ¬ M ⊆ N ∧ ¬ N ⊆ M

theorem modulesOverlap_def (M N : Set V) :
    ModulesOverlap M N = ((M ∩ N).Nonempty ∧ ¬ M ⊆ N ∧ ¬ N ⊆ M) := by rfl

@[grind =] theorem modulesOverlap_iff :
    ModulesOverlap M N ↔ (M ∩ N).Nonempty ∧ ¬ M ⊆ N ∧ ¬ N ⊆ M := by rfl

theorem ModulesOverlap.symm (h : ModulesOverlap M N) : ModulesOverlap N M :=
  ⟨Set.inter_comm M N ▸ h.1, h.2.2, h.2.1⟩

theorem modulesOverlap_comm : ModulesOverlap M N ↔ ModulesOverlap N M :=
  ⟨ModulesOverlap.symm, ModulesOverlap.symm⟩

/-- Two subsets fail to overlap if and only if they are disjoint or comparable under `⊆`. -/
theorem not_modulesOverlap_iff : ¬ ModulesOverlap M N ↔ Disjoint M N ∨ M ⊆ N ∨ N ⊆ M := by
  rw [modulesOverlap_iff, not_and_or, not_and_or, not_not, not_not,
    Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty]

theorem ModulesOverlap.nontrivial_left (h : ModulesOverlap M N) : M.Nontrivial := by
  obtain ⟨x, hxM, hxN⟩ := h.1; obtain ⟨y, hyM, hyN⟩ := Set.not_subset.mp h.2.1
  exact ⟨x, hxM, y, hyM, fun hxy ↦ hyN (hxy ▸ hxN)⟩

theorem ModulesOverlap.nontrivial_right (h : ModulesOverlap M N) : N.Nontrivial :=
  h.symm.nontrivial_left

theorem ModulesOverlap.ne_univ_left (h : ModulesOverlap M N) : M ≠ Set.univ :=
  fun huniv ↦ h.2.2 (huniv ▸ Set.subset_univ N)

theorem ModulesOverlap.ne_univ_right (h : ModulesOverlap M N) : N ≠ Set.univ :=
  h.symm.ne_univ_left

private lemma modulesOverlap_image_of_injective {α β : Type*} {f : α → β} (hf : Injective f)
    {A B : Set α} (h : ModulesOverlap A B) : ModulesOverlap (f '' A) (f '' B) :=
  ⟨let ⟨x, hxA, hxB⟩ := h.1; ⟨f x, ⟨x, hxA, rfl⟩, ⟨x, hxB, rfl⟩⟩,
    fun hsub ↦ h.2.1 ((Set.image_subset_image_iff hf).mp hsub),
    fun hsub ↦ h.2.2 ((Set.image_subset_image_iff hf).mp hsub)⟩

/-- A subset `M : Set V` is a *strong module* of `D : Digraph V` if `M` is nonempty, `M` is a
module of `D`, and `M` overlaps no module of `D`. -/
def IsStrongModule (D : Digraph V) (M : Set V) : Prop :=
  M.Nonempty ∧ D.IsModule M ∧ ∀ ⦃N : Set V⦄, D.IsModule N → ¬ ModulesOverlap M N

theorem isStrongModule_def (D : Digraph V) (M : Set V) :
    D.IsStrongModule M =
      (M.Nonempty ∧ D.IsModule M ∧ ∀ ⦃N : Set V⦄, D.IsModule N → ¬ ModulesOverlap M N) := by rfl

@[grind =] theorem isStrongModule_iff :
    D.IsStrongModule M ↔
      M.Nonempty ∧ D.IsModule M ∧ ∀ ⦃N : Set V⦄, D.IsModule N → ¬ ModulesOverlap M N := by rfl

theorem IsStrongModule.nonempty (h : D.IsStrongModule M) : M.Nonempty := h.1

theorem IsStrongModule.isModule (h : D.IsStrongModule M) : D.IsModule M := h.2.1

theorem IsStrongModule.not_modulesOverlap (h : D.IsStrongModule M) (hN : D.IsModule N) :
    ¬ ModulesOverlap M N := h.2.2 hN

/-- Disjoint-or-comparable characterization of strong modules. -/
theorem isStrongModule_iff_disjoint_or_subset :
    D.IsStrongModule M ↔ M.Nonempty ∧ D.IsModule M ∧
      ∀ ⦃N : Set V⦄, D.IsModule N → Disjoint M N ∨ M ⊆ N ∨ N ⊆ M := by
  simp only [isStrongModule_iff, not_modulesOverlap_iff]

/-- If a strong module `M` intersects a module `N`, then one contains the other. -/
theorem IsStrongModule.subset_or_subset_of_nonempty_inter (hM : D.IsStrongModule M)
    (hN : D.IsModule N) (hinter : (M ∩ N).Nonempty) : M ⊆ N ∨ N ⊆ M :=
  ((isStrongModule_iff_disjoint_or_subset.mp hM).2.2 hN).resolve_left
    (Set.not_disjoint_iff_nonempty_inter.mpr hinter)

@[simp] theorem isStrongModule_singleton (D : Digraph V) (v : V) : D.IsStrongModule {v} :=
  ⟨Set.singleton_nonempty v, D.isModule_singleton v,
    fun _ _ hov ↦ Set.subsingleton_singleton.not_nontrivial hov.nontrivial_left⟩

@[simp] theorem isStrongModule_univ [Nonempty V] (D : Digraph V) : D.IsStrongModule Set.univ :=
  ⟨Set.univ_nonempty, D.isModule_univ, fun _ _ hov ↦ hov.ne_univ_left rfl⟩

@[simp] theorem isStrongModule_reverse_iff : D.reverse.IsStrongModule M ↔ D.IsStrongModule M := by
  simp only [isStrongModule_iff, isModule_reverse_iff]

@[simp] theorem isStrongModule_loopless_iff : D.loopless.IsStrongModule M ↔ D.IsStrongModule M := by
  simp only [isStrongModule_iff, isModule_loopless_iff]

@[simp] theorem isStrongModule_compl_iff : Dᶜ.IsStrongModule M ↔ D.IsStrongModule M := by
  simp only [isStrongModule_iff, isModule_compl_iff]

private lemma Iso.isStrongModule_image (φ : D.Iso E) {M : Set V} (hM : D.IsStrongModule M) :
    E.IsStrongModule (φ '' M) := by
  refine ⟨hM.1.image φ, φ.isModule_image_iff.mpr hM.2.1, fun K hK hov ↦
    hM.2.2 (φ.isModule_preimage_iff.mpr hK) ?_⟩
  have hov' := modulesOverlap_image_of_injective φ.symm.injective hov
  have h1 : φ.symm '' (φ '' M) = M := by ext x; simp [RelIso.symm_apply_apply]
  have h2 : φ.symm '' K = φ ⁻¹' K := by
    ext x; exact ⟨fun ⟨y, hy, heq⟩ ↦ heq ▸ by simpa using hy, fun hx ↦ ⟨φ x, hx, by simp⟩⟩
  rwa [h1, h2] at hov'

/-- Digraph isomorphisms preserve and reflect strong modules under direct image. -/
theorem Iso.isStrongModule_image_iff (φ : D.Iso E) {M : Set V} :
    E.IsStrongModule (φ '' M) ↔ D.IsStrongModule M :=
  ⟨fun h ↦ by simpa [Set.image_image] using Iso.isStrongModule_image (D := E) (E := D) φ.symm h,
    Iso.isStrongModule_image φ⟩

theorem Iso.isStrongModule_preimage_iff (φ : D.Iso E) {K : Set W} :
    D.IsStrongModule (φ ⁻¹' K) ↔ E.IsStrongModule K := by
  rw [← φ.isStrongModule_image_iff, φ.surjective.image_preimage]

/-- Nested strong-module transitivity on `D.induce M` when `M` is a strong module of `D`. -/
theorem IsStrongModule.isStrongModule_image_iff_induce (hM : D.IsStrongModule M) (S : Set M) :
    D.IsStrongModule (Subtype.val '' S) ↔ (D.induce M).IsStrongModule S := by
  rw [isStrongModule_iff, isStrongModule_iff, Set.image_nonempty,
    hM.isModule.isModule_image_iff_induce]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h T hT hov ↦ h ((hM.isModule.isModule_image_iff_induce T).mpr hT)
      (modulesOverlap_image_of_injective Subtype.val_injective hov), fun h N hN hov ↦ ?_⟩
  have hMN : (M ∩ N).Nonempty :=
    hov.1.mono (Set.inter_subset_inter_left N (Subtype.coe_image_subset M S))
  rcases hM.subset_or_subset_of_nonempty_inter hN hMN with hMN_sub | hNM_sub
  · exact hov.2.1 ((Subtype.coe_image_subset M S).trans hMN_sub)
  · refine h ((hM.isModule.isModule_subset_iff hNM_sub).mp hN) ⟨?_, ?_, ?_⟩
    · obtain ⟨_, ⟨x, hxS, rfl⟩, hxN⟩ := hov.1; exact ⟨x, hxS, hxN⟩
    · exact fun hsub ↦ hov.2.1 (Set.image_subset_iff.mpr hsub)
    · exact fun hsub ↦ hov.2.2 fun y hy ↦ ⟨⟨y, hNM_sub hy⟩, hsub hy, rfl⟩

theorem IsStrongModule.isStrongModule_subset_iff (hM : D.IsStrongModule M) (hNM : N ⊆ M) :
    D.IsStrongModule N ↔ (D.induce M).IsStrongModule (Subtype.val ⁻¹' N) := by
  rw [← hM.isStrongModule_image_iff_induce, Subtype.image_preimage_coe,
    Set.inter_eq_self_of_subset_right hNM]

/-- A subset `M : Set V` is a *weak module* (fragile module) of `D` if `M` is a nonempty module
of `D` that is not strong. -/
def IsWeakModule (D : Digraph V) (M : Set V) : Prop :=
  M.Nonempty ∧ D.IsModule M ∧ ¬ D.IsStrongModule M

theorem isWeakModule_def (D : Digraph V) (M : Set V) :
    D.IsWeakModule M = (M.Nonempty ∧ D.IsModule M ∧ ¬ D.IsStrongModule M) := by rfl

@[grind =] theorem isWeakModule_iff :
    D.IsWeakModule M ↔ M.Nonempty ∧ D.IsModule M ∧ ¬ D.IsStrongModule M := by rfl

theorem IsWeakModule.nonempty (h : D.IsWeakModule M) : M.Nonempty := h.1

theorem IsWeakModule.isModule (h : D.IsWeakModule M) : D.IsModule M := h.2.1

theorem IsWeakModule.not_isStrongModule (h : D.IsWeakModule M) : ¬ D.IsStrongModule M := h.2.2

/-- A subset `M` is a weak module of `D` iff `M` is a module of `D` overlapping some module. -/
theorem isWeakModule_iff_exists_overlap :
    D.IsWeakModule M ↔ D.IsModule M ∧ ∃ N : Set V, D.IsModule N ∧ ModulesOverlap M N := by
  refine ⟨fun ⟨hMne, hMmod, hnstr⟩ ↦ ⟨hMmod, ?_⟩, fun ⟨hMmod, N, hNmod, hov⟩ ↦
    ⟨hov.1.mono Set.inter_subset_left, hMmod, fun hstr ↦ hstr.not_modulesOverlap hNmod hov⟩⟩
  by_contra hno; push Not at hno; exact hnstr ⟨hMne, hMmod, hno⟩

theorem IsWeakModule.nontrivial (h : D.IsWeakModule M) : M.Nontrivial :=
  let ⟨_, _, _, hov⟩ := isWeakModule_iff_exists_overlap.mp h; hov.nontrivial_left

theorem IsWeakModule.ne_univ (h : D.IsWeakModule M) : M ≠ Set.univ :=
  let ⟨_, _, _, hov⟩ := isWeakModule_iff_exists_overlap.mp h; hov.ne_univ_left

@[simp] theorem isWeakModule_reverse_iff : D.reverse.IsWeakModule M ↔ D.IsWeakModule M := by
  simp only [isWeakModule_iff, isModule_reverse_iff, isStrongModule_reverse_iff]

@[simp] theorem isWeakModule_loopless_iff : D.loopless.IsWeakModule M ↔ D.IsWeakModule M := by
  simp only [isWeakModule_iff, isModule_loopless_iff, isStrongModule_loopless_iff]

@[simp] theorem isWeakModule_compl_iff : Dᶜ.IsWeakModule M ↔ D.IsWeakModule M := by
  simp only [isWeakModule_iff, isModule_compl_iff, isStrongModule_compl_iff]

theorem Iso.isWeakModule_image_iff (φ : D.Iso E) {M : Set V} :
    E.IsWeakModule (φ '' M) ↔ D.IsWeakModule M := by
  rw [isWeakModule_iff, isWeakModule_iff, Set.image_nonempty, φ.isModule_image_iff,
    φ.isStrongModule_image_iff]

end StrongAndWeakModules

/-! ### 4. Directed Modular Partitions and Modular Quotients -/

section ModularPartitions
variable {I V : Type*} {D : Digraph V} {P : I → Set V}

/-- An indexed family `P : I → Set V` is a *modular partition* of `D : Digraph V` if its parts are
nonempty, pairwise disjoint, cover `V`, and are modules of `D`. -/
def IsModularPartition (D : Digraph V) (P : I → Set V) : Prop :=
  (∀ i, (P i).Nonempty) ∧ Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
    (⋃ i, P i) = Set.univ ∧ ∀ i, D.IsModule (P i)

theorem isModularPartition_def (D : Digraph V) (P : I → Set V) :
    D.IsModularPartition P = ((∀ i, (P i).Nonempty) ∧
      Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧ (⋃ i, P i) = Set.univ ∧
      ∀ i, D.IsModule (P i)) := by rfl

@[grind =] theorem isModularPartition_iff :
    D.IsModularPartition P ↔ (∀ i, (P i).Nonempty) ∧
      Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧ (⋃ i, P i) = Set.univ ∧
      ∀ i, D.IsModule (P i) := by rfl

theorem IsModularPartition.nonempty (hP : D.IsModularPartition P) (i : I) : (P i).Nonempty := hP.1 i

theorem IsModularPartition.pairwise_disjoint (hP : D.IsModularPartition P) :
    Pairwise (fun i j ↦ Disjoint (P i) (P j)) := hP.2.1

theorem IsModularPartition.disjoint (hP : D.IsModularPartition P) {i j : I} (hij : i ≠ j) :
    Disjoint (P i) (P j) := hP.2.1 hij

theorem IsModularPartition.iUnion_eq_univ (hP : D.IsModularPartition P) :
    (⋃ i, P i) = Set.univ := hP.2.2.1

theorem IsModularPartition.isModule (hP : D.IsModularPartition P) (i : I) : D.IsModule (P i) :=
  hP.2.2.2 i

theorem IsModularPartition.eq_of_mem (hP : D.IsModularPartition P) {i j : I} {v : V} (hi : v ∈ P i)
    (hj : v ∈ P j) : i = j := by
  by_contra hij; exact Set.disjoint_left.mp (hP.disjoint hij) hi hj

theorem IsModularPartition.exists_unique_mem (hP : D.IsModularPartition P) (v : V) :
    ∃! i : I, v ∈ P i := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hP.iUnion_eq_univ.symm ▸ Set.mem_univ v)
  exact ⟨i, hi, fun j hj ↦ hP.eq_of_mem hj hi⟩

theorem IsModularPartition.ne_of_mem_of_ne (hP : D.IsModularPartition P) {i j : I} {u v : V}
    (hij : i ≠ j) (hu : u ∈ P i) (hv : v ∈ P j) : u ≠ v :=
  fun huv ↦ hij (hP.eq_of_mem hu (huv ▸ hv))

@[simp] theorem isModularPartition_reverse_iff :
    D.reverse.IsModularPartition P ↔ D.IsModularPartition P := by
  simp only [isModularPartition_iff, isModule_reverse_iff]

@[simp] theorem isModularPartition_loopless_iff :
    D.loopless.IsModularPartition P ↔ D.IsModularPartition P := by
  simp only [isModularPartition_iff, isModule_loopless_iff]

@[simp] theorem isModularPartition_compl_iff :
    Dᶜ.IsModularPartition P ↔ D.IsModularPartition P := by
  simp only [isModularPartition_iff, isModule_compl_iff]

/-- The *modular quotient digraph* `D.modularQuotient P` on `I` has an arc `i → j` when `i ≠ j`
and at least one arc of `D` goes from `P i` to `P j`. -/
def modularQuotient (D : Digraph V) (P : I → Set V) : Digraph I where
  Adj i j := i ≠ j ∧ ∃ u ∈ P i, ∃ v ∈ P j, D.Adj u v

theorem modularQuotient_def (D : Digraph V) (P : I → Set V) :
    (D.modularQuotient P).Adj = fun i j ↦ i ≠ j ∧ ∃ u ∈ P i, ∃ v ∈ P j, D.Adj u v := by rfl

@[simp, grind =] theorem modularQuotient_adj {i j : I} :
    (D.modularQuotient P).Adj i j ↔ i ≠ j ∧ ∃ u ∈ P i, ∃ v ∈ P j, D.Adj u v := by rfl

@[simp] theorem isLoopless_modularQuotient (D : Digraph V) (P : I → Set V) :
    (D.modularQuotient P).IsLoopless := fun _ h ↦ h.1 rfl

@[simp] theorem modularQuotient_reverse (D : Digraph V) (P : I → Set V) :
    (D.modularQuotient P).reverse = D.reverse.modularQuotient P := by
  ext i j; simp only [reverse_adj, modularQuotient_adj, ne_comm]
  exact ⟨fun ⟨hne, u, hu, v, hv, hadj⟩ ↦ ⟨hne, v, hv, u, hu, hadj⟩,
    fun ⟨hne, v, hv, u, hu, hadj⟩ ↦ ⟨hne, u, hu, v, hv, hadj⟩⟩

theorem IsSymmetric.modularQuotient (h : D.IsSymmetric) (P : I → Set V) :
    (D.modularQuotient P).IsSymmetric :=
  fun _ _ ⟨hne, u, hu, v, hv, hadj⟩ ↦ ⟨hne.symm, v, hv, u, hu, h hadj⟩

/-- Complete-or-empty inter-part arc uniformity across distinct parts `i ≠ j` of a modular
partition. -/
theorem IsModularPartition.modularQuotient_adj_iff_forall (hP : D.IsModularPartition P) {i j : I}
    (hij : i ≠ j) : (D.modularQuotient P).Adj i j ↔ ∀ u ∈ P i, ∀ v ∈ P j, D.Adj u v := by
  refine ⟨fun ⟨_, u₀, hu₀, v₀, hv₀, hadj⟩ u hu v hv ↦ ?_, fun hall ↦ ?_⟩
  · have hv₀i : v₀ ∉ P i := Set.disjoint_right.mp (hP.disjoint hij) hv₀
    have huj : u ∉ P j := Set.disjoint_left.mp (hP.disjoint hij) hu
    exact ((hP.isModule j).adj_iff_right huj hv₀ hv).mp
      (((hP.isModule i).adj_iff_left hv₀i hu₀ hu).mp hadj)
  · obtain ⟨u, hu⟩ := hP.nonempty i; obtain ⟨v, hv⟩ := hP.nonempty j
    exact ⟨hij, u, hu, v, hv, hall u hu v hv⟩

theorem IsModularPartition.modularQuotient_adj_iff_of_mem (hP : D.IsModularPartition P) {i j : I}
    (hij : i ≠ j) {u v : V} (hu : u ∈ P i) (hv : v ∈ P j) :
    (D.modularQuotient P).Adj i j ↔ D.Adj u v :=
  ⟨fun h ↦ (hP.modularQuotient_adj_iff_forall hij).mp h u hu v hv,
    fun hadj ↦ ⟨hij, u, hu, v, hv, hadj⟩⟩

/-- Any transversal `r : I → V` (`∀ i, r i ∈ P i`) defines an induced embedding into a loopless
digraph `D`. -/
def IsModularPartition.quotientEmbedding (hP : D.IsModularPartition P) (hloop : D.IsLoopless)
    (r : I → V) (hr : ∀ i, r i ∈ P i) : (D.modularQuotient P).Embedding D where
  toFun := r
  inj' i j hij := hP.eq_of_mem (hr i) (hij ▸ hr j)
  map_rel_iff' {i j} := by
    rcases eq_or_ne i j with rfl | hij
    · exact ⟨fun hadj ↦ (hloop (r i) hadj).elim, fun hq ↦ (hq.1 rfl).elim⟩
    · exact (hP.modularQuotient_adj_iff_of_mem hij (hr i) (hr j)).symm

@[simp] theorem IsModularPartition.quotientEmbedding_apply (hP : D.IsModularPartition P)
    (hloop : D.IsLoopless) (r : I → V) (hr : ∀ i, r i ∈ P i) (i : I) :
    hP.quotientEmbedding hloop r hr i = r i := by rfl

/-- Any transversal `r : I → V` (`∀ i, r i ∈ P i`) identifies `D.modularQuotient P` isomorphically
with `D.induce (Set.range r)` when `D` is loopless. -/
noncomputable def IsModularPartition.quotientIsoInduce (hP : D.IsModularPartition P)
    (hloop : D.IsLoopless) (r : I → V) (hr : ∀ i, r i ∈ P i) :
    (D.modularQuotient P).Iso (D.induce (Set.range r)) :=
  let hinj : Injective r := fun i j hij ↦ hP.eq_of_mem (hr i) (hij ▸ hr j)
  { toEquiv := Equiv.ofInjective r hinj
    map_rel_iff' := fun {i j} ↦ by
      simp only [induce_adj, Equiv.ofInjective_apply]
      exact (hP.quotientEmbedding hloop r hr).map_rel_iff }

@[simp] theorem IsModularPartition.coe_quotientIsoInduce_apply (hP : D.IsModularPartition P)
    (hloop : D.IsLoopless) (r : I → V) (hr : ∀ i, r i ∈ P i) (i : I) :
    (hP.quotientIsoInduce hloop r hr i : V) = r i :=
  congrArg Subtype.val
    (Equiv.ofInjective_apply r (fun a b hab ↦ hP.eq_of_mem (hr a) (hab ▸ hr b)) i)

private lemma mem_biUnion_iff_of_isModularPartition (hP : D.IsModularPartition P) {S : Set I}
    {i : I} {v : V} (hv : v ∈ P i) : v ∈ ⋃ j ∈ S, P j ↔ i ∈ S :=
  ⟨fun hmem ↦ let ⟨_, hjS, hvj⟩ := Set.mem_iUnion₂.mp hmem; hP.eq_of_mem hv hvj ▸ hjS,
    fun hiS ↦ Set.mem_biUnion hiS hv⟩

/-- Quotient module correspondence: `⋃ i ∈ S, P i` is a module of `D` if and only if `S` is a
module of `D.modularQuotient P`. -/
theorem IsModularPartition.isModule_biUnion_iff (hP : D.IsModularPartition P) {S : Set I} :
    D.IsModule (⋃ i ∈ S, P i) ↔ (D.modularQuotient P).IsModule S := by
  refine ⟨fun hU k hk i j hi hj ↦ ?_, fun hS x hx u v hu hv ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hP.nonempty k
    obtain ⟨u, hu⟩ := hP.nonempty i; obtain ⟨v, hv⟩ := hP.nonempty j
    have hki : k ≠ i := fun h ↦ hk (h ▸ hi); have hkj : k ≠ j := fun h ↦ hk (h ▸ hj)
    have hxU : x ∉ ⋃ idx ∈ S, P idx :=
      fun h ↦ hk ((mem_biUnion_iff_of_isModularPartition hP hx).mp h)
    rw [hP.modularQuotient_adj_iff_of_mem hki hx hu, hP.modularQuotient_adj_iff_of_mem hkj hx hv,
      hP.modularQuotient_adj_iff_of_mem hki.symm hu hx,
      hP.modularQuotient_adj_iff_of_mem hkj.symm hv hx]
    exact hU hxU (Set.mem_biUnion hi hu) (Set.mem_biUnion hj hv)
  · obtain ⟨k, hxk, -⟩ := hP.exists_unique_mem x
    obtain ⟨i, hiS, hui⟩ := Set.mem_iUnion₂.mp hu; obtain ⟨j, hjS, hvj⟩ := Set.mem_iUnion₂.mp hv
    have hkS : k ∉ S := fun hk ↦ hx (Set.mem_biUnion hk hxk)
    have hki : k ≠ i := fun h ↦ hkS (h ▸ hiS); have hkj : k ≠ j := fun h ↦ hkS (h ▸ hjS)
    rw [← hP.modularQuotient_adj_iff_of_mem hki hxk hui,
      ← hP.modularQuotient_adj_iff_of_mem hkj hxk hvj,
      ← hP.modularQuotient_adj_iff_of_mem hki.symm hui hxk,
      ← hP.modularQuotient_adj_iff_of_mem hkj.symm hvj hxk]
    exact hS hkS hiS hjS

/-- Quotient strong-module correspondence: when every `P i` is a strong module of `D`,
`⋃ i ∈ S, P i` is a strong module of `D` if and only if `S` is a strong module of
`D.modularQuotient P`. -/
theorem IsModularPartition.isStrongModule_biUnion_iff (hP : D.IsModularPartition P)
    (hstr : ∀ i, D.IsStrongModule (P i)) {S : Set I} :
    D.IsStrongModule (⋃ i ∈ S, P i) ↔ (D.modularQuotient P).IsStrongModule S := by
  have hne_iff : (⋃ i ∈ S, P i).Nonempty ↔ S.Nonempty :=
    ⟨fun ⟨_, h⟩ ↦ let ⟨i, hi, _⟩ := Set.mem_iUnion₂.mp h; ⟨i, hi⟩,
      fun ⟨i, hi⟩ ↦ let ⟨u, hu⟩ := hP.nonempty i; ⟨u, Set.mem_biUnion hi hu⟩⟩
  rw [isStrongModule_iff, isStrongModule_iff, hne_iff, hP.isModule_biUnion_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h T hT hov ↦ ?_, fun h N hN hov ↦ ?_⟩
  · refine h (hP.isModule_biUnion_iff.mpr hT) ⟨?_, ?_, ?_⟩
    · obtain ⟨i, hiS, hiT⟩ := hov.1; obtain ⟨u, hu⟩ := hP.nonempty i
      exact ⟨u, Set.mem_biUnion hiS hu, Set.mem_biUnion hiT hu⟩
    · intro hsub; refine hov.2.1 fun i hiS ↦ ?_
      obtain ⟨u, hu⟩ := hP.nonempty i
      exact (mem_biUnion_iff_of_isModularPartition hP hu).mp (hsub (Set.mem_biUnion hiS hu))
    · intro hsub; refine hov.2.2 fun i hiT ↦ ?_
      obtain ⟨u, hu⟩ := hP.nonempty i
      exact (mem_biUnion_iff_of_isModularPartition hP hu).mp (hsub (Set.mem_biUnion hiT hu))
  · by_cases hex : ∃ i₀ : I, N ⊆ P i₀
    · obtain ⟨i₀, hNi₀⟩ := hex; obtain ⟨x, hxU, hxN⟩ := hov.1
      have hi₀S : i₀ ∈ S := (mem_biUnion_iff_of_isModularPartition hP (hNi₀ hxN)).mp hxU
      exact hov.2.2 fun y hy ↦ Set.mem_biUnion hi₀S (hNi₀ hy)
    · push Not at hex
      let T : Set I := {i : I | (P i ∩ N).Nonempty}
      have hN_eq : N = ⋃ i ∈ T, P i := by
        ext x; refine ⟨fun hxN ↦ ?_, fun hxT ↦ ?_⟩
        · obtain ⟨i, hxi, -⟩ := hP.exists_unique_mem x
          exact Set.mem_biUnion ⟨x, hxi, hxN⟩ hxi
        · obtain ⟨i, hiT, hxi⟩ := Set.mem_iUnion₂.mp hxT
          exact ((hstr i).subset_or_subset_of_nonempty_inter hN hiT).resolve_right (hex i) hxi
      refine h (hP.isModule_biUnion_iff.mp (hN_eq ▸ hN)) ⟨?_, ?_, ?_⟩
      · obtain ⟨x, hxU, hxN⟩ := hov.1; obtain ⟨i, hiS, hxi⟩ := Set.mem_iUnion₂.mp hxU
        exact ⟨i, hiS, ⟨x, hxi, hxN⟩⟩
      · exact fun hST ↦ hov.2.1 (hN_eq ▸ Set.biUnion_subset_biUnion_left hST)
      · exact fun hTS ↦ hov.2.2 (hN_eq ▸ Set.biUnion_subset_biUnion_left hTS)

end ModularPartitions
end Digraph

/-! ### 5. Bridge to `SimpleGraph` Modules and Quotients -/

namespace SimpleGraph
variable {I V : Type*}

@[simp] theorem isModule_toDigraph {G : SimpleGraph V} {M : Set V} :
    G.toDigraph.IsModule M ↔ G.IsModule M :=
  ⟨fun h _ hx _ _ hu hv ↦ (h hx hu hv).1,
    fun h _ hx _ _ hu hv ↦ ⟨h hx hu hv, h.adj_iff_left hx hu hv⟩⟩

@[simp] theorem isPrimeDigraph_toDigraph {G : SimpleGraph V} :
    G.toDigraph.IsPrimeDigraph ↔ G.IsPrimeGraph := by
  simp only [Digraph.isPrimeDigraph_iff, isPrimeGraph_iff, isModule_toDigraph]

@[simp] theorem isModularPartition_toDigraph {G : SimpleGraph V} {P : I → Set V} :
    G.toDigraph.IsModularPartition P ↔ G.IsModularPartition P := by
  simp only [Digraph.isModularPartition_iff, isModularPartition_iff, isModule_toDigraph]

@[simp] theorem modularQuotient_toDigraph (G : SimpleGraph V) (P : I → Set V) :
    G.toDigraph.modularQuotient P = (G.modularQuotient P).toDigraph := by rfl

end SimpleGraph

/-! ### 6. Separating Witnesses on `Fin 3` -/

namespace Digraph

/-- The directed `3`-cycle `0 → 1 → 2 → 0` on `Fin 3` is loopless, oriented, and prime as a
digraph, whereas its inclusive underlying simple graph `⊤ : SimpleGraph (Fin 3)` is not prime. -/
theorem exists_fin_three_isPrimeDigraph_not_isPrimeGraph :
    ∃ D : Digraph (Fin 3), D.IsLoopless ∧ D.IsOriented ∧ D.IsPrimeDigraph ∧
      ¬ D.toSimpleGraphInclusive.IsPrimeGraph := by
  refine ⟨⟨fun u v ↦ v = u + 1⟩, fun u h ↦ by fin_cases u <;> revert h <;> decide,
    fun u v huv hvu ↦ by fin_cases u <;> fin_cases v <;> revert huv hvu <;> decide, ?_, ?_⟩
  · intro M hM; rw [SimpleGraph.isTrivialModule_iff]; by_contra hntriv
    obtain ⟨hMuniv, u, hu, v, hv, huv⟩ := SimpleGraph.not_isTrivialModule_iff.mp hntriv
    obtain ⟨x, hx⟩ := Set.nonempty_compl.mpr hMuniv
    have hmod := hM (hx : x ∉ M) hu hv
    fin_cases x <;> fin_cases u <;> fin_cases v <;> simp_all
  · rw [SimpleGraph.not_isPrimeGraph_iff]
    refine ⟨{0, 1}, ?_, fun h ↦ by
        have : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := h ▸ trivial; simp at this,
      ⟨0, by simp, 1, by simp, by decide⟩⟩
    intro x hx u v hu hv
    have hx2 : x = 2 := by fin_cases x <;> simp_all
    subst hx2; rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      simp [toSimpleGraphInclusive, SimpleGraph.fromRel_adj]

/-- In the transitive `3`-tournament `0 → 1 → 2` (`0 → 2`) on `Fin 3`, `{0, 1}` and `{1, 2}` are
overlapping weak modules whose symmetric difference `{0, 2}` is *not* a module, showing that
`D.IsSymmetric` in `Digraph.IsModule.symmDiff` cannot be dropped. -/
theorem exists_fin_three_isWeakModule_overlap_not_symmDiff :
    ∃ D : Digraph (Fin 3), D.IsOriented ∧
      D.IsWeakModule {0, 1} ∧ D.IsWeakModule {1, 2} ∧
      ModulesOverlap ({0, 1} : Set (Fin 3)) {1, 2} ∧
      ¬ D.IsModule (_root_.symmDiff ({0, 1} : Set (Fin 3)) {1, 2}) := by
  let D : Digraph (Fin 3) := ⟨(· < ·)⟩
  have h01 : D.IsModule {0, 1} := by
    intro x hx u v hu hv; have hx2 : x = 2 := by fin_cases x <;> simp_all
    subst hx2; rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
  have h12 : D.IsModule {1, 2} := by
    intro x hx u v hu hv; have hx0 : x = 0 := by fin_cases x <;> simp_all
    subst hx0; rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
  have hov : ModulesOverlap ({0, 1} : Set (Fin 3)) {1, 2} :=
    ⟨⟨1, by simp, by simp⟩, fun h ↦ by have := h (.inl rfl); simp at this,
      fun h ↦ by have := h (.inr rfl); simp at this⟩
  refine ⟨D, fun _ _ ↦ lt_asymm, isWeakModule_iff_exists_overlap.mpr ⟨h01, {1, 2}, h12, hov⟩,
    isWeakModule_iff_exists_overlap.mpr ⟨h12, {0, 1}, h01, hov.symm⟩, hov, fun hsymm ↦ ?_⟩
  have h1 : (1 : Fin 3) ∉ _root_.symmDiff ({0, 1} : Set (Fin 3)) {1, 2} := by
    simp [_root_.symmDiff]
  have h0 : (0 : Fin 3) ∈ _root_.symmDiff ({0, 1} : Set (Fin 3)) {1, 2} := .inl ⟨by simp, by simp⟩
  have h2 : (2 : Fin 3) ∈ _root_.symmDiff ({0, 1} : Set (Fin 3)) {1, 2} := .inr ⟨by simp, by simp⟩
  exact absurd ((hsymm h1 h0 h2).1.mpr (by decide : D.Adj 1 2)) (by decide)

end Digraph
