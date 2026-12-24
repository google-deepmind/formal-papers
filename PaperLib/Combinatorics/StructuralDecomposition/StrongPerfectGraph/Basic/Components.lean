/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.SimpleGraph.VertexCritical
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import Mathlib.Tactic.TypeStar

/-!
# Components of a set of vertices

A component of a set `A` is a maximal connected subset of `A`. This file proves the basic facts.
Every vertex of `A` lies in a component. Components of a nonempty set are nonempty. Distinct
components are disjoint and have no edges between them. A nonempty set that is not connected has two
distinct components. Applied in the complement, these give the same facts for anticomponents.

## Main results

* `exists_isComponent_mem`: every vertex lies in a component
* `anticomplete_of_isComponent`: distinct components are anticomplete
* `exists_two_isComponent`: a set that is not connected has two components

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Two components that are *linked* (they meet, or there is an edge between them)
coincide: their union is a connected subset of `A` containing each of them, so
maximality collapses it onto both. -/
private theorem union_eq_of_isComponent {V : Type*} (G : SimpleGraph V)
    {A P Q : Set V} (hP : IsComponent G A P) (hQ : IsComponent G A Q)
    (hlink : (P ∩ Q).Nonempty ∨ ∃ p ∈ P, ∃ q ∈ Q, G.Adj p q) : P = Q := by
  have hcon : ConnectedSet G (P ∪ Q) :=
    connectedSet_union hP.2.1 hQ.2.1 hlink
  have h1 : P ∪ Q = P :=
    hP.2.2 (P ∪ Q) Set.subset_union_left (Set.union_subset hP.1 hQ.1) hcon
  have h2 : P ∪ Q = Q :=
    hQ.2.2 (P ∪ Q) Set.subset_union_right (Set.union_subset hP.1 hQ.1) hcon
  exact h1.symm.trans h2

/-- **(i)** Every vertex of `A` lies in a component of `A`.

Applied in `Gᶜ` this is the existence of an anticomponent of a nonempty set. -/
theorem exists_isComponent_mem {V : Type*} [Finite V] (G : SimpleGraph V)
    (A : Set V) {v : V} (hv : v ∈ A) :
    ∃ C : Set V, IsComponent G A C ∧ v ∈ C := by
  classical
  -- `Set V` is finite, so the family of connected subsets of `A` has a maximal
  -- member above the connected set `{v}`.
  have hmem : ({v} : Set V) ∈ {C : Set V | ConnectedSet G C ∧ C ⊆ A} :=
    ⟨connectedSet_singleton G v, by simpa using hv⟩
  obtain ⟨C, hsub, hmax⟩ :=
    Set.Finite.exists_le_maximal (Set.toFinite {C : Set V | ConnectedSet G C ∧ C ⊆ A}) hmem
  refine ⟨C, ⟨hmax.1.2, hmax.1.1, ?_⟩, hsub rfl⟩
  intro D hCD hDA hDcon
  exact Set.Subset.antisymm (hmax.2 ⟨hDcon, hDA⟩ hCD) hCD

/-- **(ii)** A component of a nonempty set is nonempty. -/
theorem nonempty_of_isComponent {V : Type*} (G : SimpleGraph V)
    {A C : Set V} (hA : A.Nonempty) (hC : IsComponent G A C) :
    C.Nonempty := by
  obtain ⟨v, hv⟩ := hA
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  subst hne
  -- `{v}` is a connected subset of `A` containing `∅`, so maximality forces `{v} = ∅`
  have := hC.2.2 {v} (Set.empty_subset _) (Set.singleton_subset_iff.mpr hv)
    (connectedSet_singleton G v)
  exact absurd (this ▸ (rfl : v ∈ ({v} : Set V))) (Set.notMem_empty v)

/-- **(iii), first half** Two distinct components of `A` are disjoint. -/
theorem disjoint_of_isComponent {V : Type*} (G : SimpleGraph V)
    {A P Q : Set V} (hP : IsComponent G A P) (hQ : IsComponent G A Q) (hPQ : P ≠ Q) :
    Disjoint P Q := by
  by_contra hd
  rw [Set.not_disjoint_iff] at hd
  obtain ⟨x, hxP, hxQ⟩ := hd
  exact hPQ (union_eq_of_isComponent G hP hQ (Or.inl ⟨x, hxP, hxQ⟩))

/-- **(iii), second half** There is no edge between two distinct components of `A`. -/
theorem anticomplete_of_isComponent {V : Type*} (G : SimpleGraph V)
    {A P Q : Set V} (hP : IsComponent G A P) (hQ : IsComponent G A Q) (hPQ : P ≠ Q) :
    G.IsAntiCompleteBetween P Q := by
  intro x hx y hy hadj
  exact hPQ (union_eq_of_isComponent G hP hQ (Or.inr ⟨x, hx, y, hy, hadj⟩))

/-- **(iv)** `A` is the union of its components. -/
private theorem eq_iUnion_isComponent {V : Type*} [Finite V] (G : SimpleGraph V) (A : Set V) :
    A = ⋃ C ∈ {D : Set V | IsComponent G A D}, C := by
  ext v
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · intro hv
    obtain ⟨C, hC, hvC⟩ := exists_isComponent_mem G A hv
    exact ⟨C, hC, hvC⟩
  · rintro ⟨C, hC, hvC⟩
    exact hC.1 hvC

/-- A set that is not connected has two distinct components. -/
theorem exists_two_isComponent {V : Type*} [Finite V] (G : SimpleGraph V) {A : Set V}
    (hcon : ¬ ConnectedSet G A) :
    ∃ P Q : Set V, IsComponent G A P ∧ IsComponent G A Q ∧ P ≠ Q := by
  -- `A` not connected gives two vertices of `A` not joined inside `A`
  simp only [ConnectedSet, SimpleGraph.Preconnected] at hcon
  push Not at hcon
  obtain ⟨u, v, huv⟩ := hcon
  obtain ⟨P, hP, huP⟩ := exists_isComponent_mem G A u.property
  obtain ⟨Q, hQ, hvQ⟩ := exists_isComponent_mem G A v.property
  refine ⟨P, Q, hP, hQ, ?_⟩
  rintro rfl
  -- if the two components coincided, the walk inside them would lift to `A`
  refine huv ?_
  obtain ⟨w⟩ := hP.2.1 ⟨(u : V), huP⟩ ⟨(v : V), hvQ⟩
  exact ⟨SimpleGraph.Walk.map
    (⟨fun z => ⟨z.val, hP.1 z.property⟩, fun {_ _} hab => hab⟩ : (G.induce P) →g (G.induce A)) w⟩

/-- Every component of `X` meets `A` if every vertex of `X` lies in a connected subset of `X`
meeting `A`. -/
theorem inter_nonempty_of_isComponent_of_link
    {V : Type*} {G : SimpleGraph V} {X A : Set V}
    (hAX : A ⊆ X) (hAne : A.Nonempty)
    (hlink : ∀ v ∈ X, ∃ S : Set V, S ⊆ X ∧ ConnectedSet G S ∧ v ∈ S ∧ (S ∩ A).Nonempty)
    {Cc : Set V} (hC : IsComponent G X Cc) : (Cc ∩ A).Nonempty := by
  obtain ⟨a₀, ha₀⟩ := hAne
  have hCne : Cc.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    have hsing := hC.2.2 ({a₀} : Set V) (Set.empty_subset _)
      (Set.singleton_subset_iff.mpr (hAX ha₀))
      (connectedSet_singleton G a₀)
    exact Set.notMem_empty a₀ (hsing.subset (Set.mem_singleton a₀))
  obtain ⟨v, hv⟩ := hCne
  obtain ⟨S, hSX, hScon, hvS, hSA⟩ := hlink v (hC.1 hv)
  have hun : ConnectedSet G (Cc ∪ S) :=
    connectedSet_union hC.2.1 hScon (Or.inl ⟨v, hv, hvS⟩)
  have heq : Cc ∪ S = Cc :=
    hC.2.2 (Cc ∪ S) Set.subset_union_left (Set.union_subset hC.1 hSX) hun
  obtain ⟨x, hxS, hxA⟩ := hSA
  have hxC : x ∈ Cc := by rw [← heq]; exact Or.inr hxS
  exact ⟨x, hxC, hxA⟩

/-- A connected subset of `A` meeting a component `C` of `A` is contained in `C`. -/
theorem subset_component {V : Type*} {G : SimpleGraph V} {A S C : Set V}
    (hS : ConnectedSet G S) (hSA : S ⊆ A) (hC : IsComponent G A C)
    {x : V} (hxS : x ∈ S) (hxC : x ∈ C) : S ⊆ C := by
  have hcon : ConnectedSet G (C ∪ S) :=
    connectedSet_union hC.2.1 hS (Or.inl ⟨x, hxC, hxS⟩)
  have heq : C ∪ S = C :=
    hC.2.2 (C ∪ S) Set.subset_union_left (Set.union_subset hC.1 hSA) hcon
  intro y hy
  have hy' : y ∈ C ∪ S := Or.inr hy
  rwa [heq] at hy'

/-- Removing a vertex from a connected set yields a strictly smaller connected component adjacent
to the removed vertex. -/
theorem exists_connected_subset_avoiding {V : Type*} [Finite V] {G : SimpleGraph V} {F : Set V} {v
    w : V}
    (hFconn : ConnectedSet G F) (hvF : v ∈ F) (hwF : w ∈ F) (hwv : w ≠ v) :
    ∃ D : Set V, D ⊆ F ∧ v ∉ D ∧ w ∈ D ∧ ConnectedSet G D ∧
      (∃ d ∈ D, G.Adj v d) ∧ D.ncard < F.ncard := by
  classical
  have hwmem : w ∈ F \ ({v} : Set V) := ⟨hwF, hwv⟩
  obtain ⟨D, hD, hwD⟩ :=
    exists_isComponent_mem G (F \ ({v} : Set V)) hwmem
  have hDsub : D ⊆ F := fun z hz => (hD.1 hz).1
  have hvD : v ∉ D := fun hz => (hD.1 hz).2 rfl
  refine ⟨D, hDsub, hvD, hwD, hD.2.1, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    have hclosed : ∀ a ∈ D, ∀ b ∈ F, G.Adj a b → b ∈ D := by
      intro a haD b hbF hab
      have hbv : b ≠ v := fun hbe => hcon a haD (hbe ▸ hab.symm)
      have hconn : ConnectedSet G (D ∪ ({b} : Set V)) :=
        connectedSet_union_singleton hD.2.1 ⟨a, haD, hab.symm⟩
      have hsub : D ∪ ({b} : Set V) ⊆ F \ ({v} : Set V) := by
        rintro z (hz | hz)
        · exact hD.1 hz
        · have hzb : z = b := hz
          rw [hzb]
          exact ⟨hbF, hbv⟩
      have heq := hD.2.2 (D ∪ ({b} : Set V)) Set.subset_union_left hsub hconn
      have hbin : b ∈ D ∪ ({b} : Set V) := Set.mem_union_right _ rfl
      rw [heq] at hbin
      exact hbin
    obtain ⟨walk⟩ := hFconn ⟨w, hwF⟩ ⟨v, hvF⟩
    exact hvD (mem_of_walk_of_closed hclosed walk hwD)
  · exact Set.ncard_lt_ncard ⟨hDsub, fun hc => hvD (hc hvF)⟩ (Set.toFinite _)

end PaperLib.PerfectGraph
