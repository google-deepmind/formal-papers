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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import Mathlib.Tactic.TypeStar

/-!
# Components of a set of vertices

A component of a set `A` is a maximal connected subset of `A`. This file proves the basic facts.
Every vertex of `A` lies in a component. Components of a nonempty set are nonempty. Distinct
components are disjoint and have no edges between them. A nonempty set that is not connected has two
distinct components, and a set that splits into two nonempty parts with no edges between them is not
connected. Applied in the complement, these give the same facts for anticomponents.

## Main results

* `exists_isComponent_mem`, `ConnectedSet.exists_isComponent_superset`: every vertex and every
  connected subset lies in a component
* `IsComponent.subset_of_connectedSet_of_mem`: a connected subset of `A` that meets a component lies
  in it
* `IsComponent.mem_of_adj`: a component contains every neighbour in `A` of its vertices
* `ConnectedSet.exists_adj_of_isComponent_sdiff_singleton`: every component of a connected set minus
  a vertex `b` has a neighbour of `b`
* `IsComponent.anticomplete`: distinct components are anticomplete
* `exists_isComponent_sdiff_nonempty`, `exists_isComponent_ne`: a set that is not connected has a
  component that is not the whole set, and one different from a given component
* `IsComponent.of_subset`, `IsComponent.insert`: components of a smaller and of a larger set
* `IsComponent.of_split`, `not_connectedSet_of_anticomplete_split`: the components of a set that
  splits into two parts with no edges between them

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A connected subset of `A` meeting a component `C` of `A` is contained in `C`. -/
theorem IsComponent.subset_of_connectedSet_of_mem {A S C : Set V} (hS : ConnectedSet G S)
    (hSA : S ⊆ A) (hC : IsComponent G A C) {x : V} (hxS : x ∈ S) (hxC : x ∈ C) : S ⊆ C := by
  have h := hC.maximal (C ∪ S) Set.subset_union_left (Set.union_subset hC.subset hSA)
    (hC.connectedSet.union hS (Or.inl ⟨x, hxC, hxS⟩))
  exact fun y hy => h ▸ Or.inr hy

/-- A vertex of `A` with a neighbour in a component `C` of `A` lies in `C`. -/
theorem IsComponent.mem_of_adj {A C : Set V} (hC : IsComponent G A C) {x y : V} (hx : x ∈ C)
    (hy : y ∈ A) (hxy : G.Adj x y) : y ∈ C := by
  have h := hC.maximal (C ∪ {y}) Set.subset_union_left
    (Set.union_subset hC.subset (Set.singleton_subset_iff.mpr hy))
    (hC.connectedSet.union_singleton ⟨x, hx, hxy.symm⟩)
  exact h ▸ Or.inr rfl

/-- Every nonempty component of `F \ {b}` in a connected set `F` has a neighbour of `b`. -/
theorem ConnectedSet.exists_adj_of_isComponent_sdiff_singleton {F C : Set V} {b : V}
    (hF : ConnectedSet G F) (hb : b ∈ F) (hC : IsComponent G (F \ {b}) C) (hne : C.Nonempty) :
    ∃ c ∈ C, G.Adj b c := by
  obtain ⟨c, hcC⟩ := hne
  obtain ⟨y, -, hyC, x, hxF, hxC, hyx⟩ := (hF.reachableIn subset_rfl (hC.subset hcC).1
    hb).exists_adj_of_mem_of_notMem hcC fun hbC => (hC.subset hbC).2 rfl
  obtain rfl : x = b := by_contra fun hxb => hxC (hC.mem_of_adj hyC ⟨hxF, hxb⟩ hyx)
  exact ⟨y, hyC, hyx.symm⟩

/-- Every vertex of `A` lies in a component of `A`, which consists of the vertices that it reaches
inside `A`. -/
theorem exists_isComponent_mem (G : SimpleGraph V) (A : Set V) {v : V} (hv : v ∈ A) :
    ∃ C : Set V, IsComponent G A C ∧ v ∈ C := by
  refine ⟨{w | ReachableIn G A v w}, ⟨fun _ hw => hw.mem_right,
    connectedSet_of_reachableIn (b := v) fun w hw => .symm ?_, fun D hCD hDA hD =>
      Set.Subset.antisymm (fun d hd => hD.reachableIn hDA (hCD (.refl hv)) hd) hCD⟩, .refl hv⟩
  refine ReachableIn.mem_of_closed (C := {w | ReachableIn G {w | ReachableIn G A v w} v w}) hw
    (fun c hc d hd hcd => ?_) (.refl (.refl hv))
  exact hc.trans (.of_adj hc.mem_right (hc.mem_right.trans (.of_adj hc.mem_right.mem_right hd hcd))
    hcd)

/-- Every connected subset of `A` is contained in a component of `A`. -/
theorem ConnectedSet.exists_isComponent_superset {A S : Set V} (hS : ConnectedSet G S)
    (hSA : S ⊆ A) : ∃ C : Set V, IsComponent G A C ∧ S ⊆ C := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨∅, ⟨subset_rfl, hS, fun _ h h' _ => h'.antisymm h⟩, subset_rfl⟩
    · exact (exists_isComponent_mem G A ha).imp fun _ h => ⟨h.1, Set.empty_subset _⟩
  · obtain ⟨C, hC, hsC⟩ := exists_isComponent_mem G A (hSA hs)
    exact ⟨C, hC, hC.subset_of_connectedSet_of_mem hS hSA hs hsC⟩

/-- A component of a nonempty set is nonempty. -/
theorem nonempty_of_isComponent {A C : Set V} (hA : A.Nonempty) (hC : IsComponent G A C) :
    C.Nonempty := by
  obtain ⟨v, hv⟩ := hA
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  subst hne
  -- the connected subset `{v}` of `A` contains `∅`, so maximality gives `{v} = ∅`
  exact (Set.singleton_nonempty v).ne_empty (hC.maximal {v} (Set.empty_subset _)
    (Set.singleton_subset_iff.mpr hv) (connectedSet_singleton G v))

/-- Two distinct components of `A` are disjoint. -/
theorem IsComponent.disjoint {A P Q : Set V} (hP : IsComponent G A P) (hQ : IsComponent G A Q)
    (hPQ : P ≠ Q) : Disjoint P Q := by
  by_contra hd
  rw [Set.not_disjoint_iff] at hd
  obtain ⟨x, hxP, hxQ⟩ := hd
  exact hPQ ((hQ.subset_of_connectedSet_of_mem hP.connectedSet hP.subset hxP hxQ).antisymm
    (hP.subset_of_connectedSet_of_mem hQ.connectedSet hQ.subset hxQ hxP))

/-- There is no edge between two distinct components of `A`. -/
theorem IsComponent.anticomplete {A P Q : Set V} (hP : IsComponent G A P)
    (hQ : IsComponent G A Q) (hPQ : P ≠ Q) : G.IsAntiCompleteBetween P Q := by
  intro x hx y hy hadj
  exact Set.disjoint_left.mp (hP.disjoint hQ hPQ) (hP.mem_of_adj hx (hQ.subset hy) hadj) hy

/-- A component `C` of `A` is anticomplete to the rest of `A`. -/
theorem IsComponent.anticomplete_sdiff {A C : Set V} (hC : IsComponent G A C) :
    G.IsAntiCompleteBetween C (A \ C) :=
  fun _ hx _ hy hadj => hy.2 (hC.mem_of_adj hx hy.1 hadj)

/-! ### Sets that split into two parts with no edges between them -/

/-- Any connected set is a component of itself. -/
theorem ConnectedSet.isComponent_self {C : Set V} (h : ConnectedSet G C) : IsComponent G C C :=
  ⟨subset_rfl, h, fun _ h1 h2 _ => Set.Subset.antisymm h2 h1⟩

/-- A component of `A` is a component of every smaller set that contains it. -/
theorem IsComponent.of_subset {A A' C : Set V} (hC : IsComponent G A C) (hCA' : C ⊆ A')
    (hA' : A' ⊆ A) : IsComponent G A' C :=
  ⟨hCA', hC.connectedSet, fun D hCD hDA' => hC.maximal D hCD (hDA'.trans hA')⟩

/-- A nonempty connected subset of `A` with no edges to the rest of `A` is a component of `A`. -/
private theorem isComponent_of_anticomplete_sdiff {A C : Set V} (hC : ConnectedSet G C)
    (hne : C.Nonempty) (hCA : C ⊆ A) (hanti : G.IsAntiCompleteBetween C (A \ C)) :
    IsComponent G A C := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨hCA, hC, fun D hCD hDA hD => (connectedSet_subset_of_anticomplete hanti hD
    (hDA.trans (Set.union_sdiff_cancel hCA).ge) (hCD hx) hx).antisymm hCD⟩

/-- A vertex of `X` with no neighbours in `X` forms a singleton component of `X`. -/
theorem isComponent_singleton_of_isolated {H : SimpleGraph V} {X : Set V} {z : V} (hzX : z ∈ X)
    (hiso : ∀ x ∈ X, ¬ H.Adj z x) : IsComponent H X ({z} : Set V) :=
  isComponent_of_anticomplete_sdiff (connectedSet_singleton H z) (Set.singleton_nonempty z)
    (Set.singleton_subset_iff.mpr hzX) fun _ hz x hx => by
      rw [Set.mem_singleton_iff.mp hz]
      exact hiso x hx.1

/-- A nonempty component `C` of `A` stays a component when a vertex with no neighbour in `C` is
added to `A`. -/
protected theorem IsComponent.insert {A C : Set V} {v : V} (hC : IsComponent G A C)
    (hne : C.Nonempty) (hv : VertexAnticomplete G v C) : IsComponent G (insert v A) C :=
  isComponent_of_anticomplete_sdiff hC.connectedSet hne (hC.subset.trans (Set.subset_insert v A))
      <| by
    rintro c hc y ⟨rfl | hy, hyC⟩ hadj
    exacts [hv c hc hadj.symm, hyC (hC.mem_of_adj hc hy hadj)]

/-- If some component of `A` is not all of `A`, then `A` is not connected. -/
theorem IsComponent.not_connectedSet {A C : Set V} (hC : IsComponent G A C) (hne : C ≠ A) :
    ¬ ConnectedSet G A :=
  fun h => hne (hC.maximal A hC.subset subset_rfl h).symm

/-- If `A` is not connected, then every component of `A` misses part of `A`. -/
theorem IsComponent.sdiff_nonempty {A C : Set V} (hC : IsComponent G A C)
    (hA : ¬ ConnectedSet G A) : (A \ C).Nonempty :=
  Set.sdiff_nonempty.mpr fun h => hA (h.antisymm hC.subset ▸ hC.connectedSet)

/-- A component of `S` is a component of any `A = S ∪ T` with `S` anticomplete to `T`. -/
theorem IsComponent.of_split {A S C T : Set V} (hC : IsComponent G S C) (hCne : C.Nonempty)
    (hA : A = S ∪ T) (hanti : G.IsAntiCompleteBetween S T) : IsComponent G A C := by
  subst hA
  refine isComponent_of_anticomplete_sdiff hC.connectedSet hCne
    (hC.subset.trans Set.subset_union_left) ?_
  rintro c hc y ⟨hy | hy, hyC⟩
  exacts [hC.anticomplete_sdiff hc ⟨hy, hyC⟩, hanti (hC.subset hc) hy]

/-- A set that splits into two nonempty disjoint parts with no edges between them is not connected.
-/
theorem not_connectedSet_of_anticomplete_split {A S T : Set V} (hA : A = S ∪ T) (hS : S.Nonempty)
    (hT : T.Nonempty) (hdisj : Disjoint S T) (hanti : G.IsAntiCompleteBetween S T) :
    ¬ ConnectedSet G A := by
  subst hA
  obtain ⟨s, hs⟩ := hS
  obtain ⟨t, ht⟩ := hT
  exact fun h => Set.disjoint_left.mp hdisj
    (connectedSet_subset_of_anticomplete hanti h subset_rfl (Or.inl hs) hs (Or.inr ht)) ht

/-- If `S` is nonempty and anticomplete to `T`, then `S ∪ T` has a component inside `S`. -/
theorem exists_isComponent_subset_of_anticomplete {S T : Set V} (hS : S.Nonempty)
    (hanti : G.IsAntiCompleteBetween S T) : ∃ C : Set V, IsComponent G (S ∪ T) C ∧ C ⊆ S := by
  obtain ⟨s, hs⟩ := hS
  obtain ⟨C, hC, hsC⟩ := exists_isComponent_mem G S hs
  exact ⟨C, hC.of_split ⟨s, hsC⟩ rfl hanti, hC.subset⟩

/-- A set that is not connected has a component that is nonempty and misses part of the set. -/
theorem exists_isComponent_sdiff_nonempty {A : Set V} (hcon : ¬ ConnectedSet G A) :
    ∃ C : Set V, IsComponent G A C ∧ C.Nonempty ∧ (A \ C).Nonempty := by
  obtain ⟨v, hv⟩ := nonempty_of_not_connected hcon
  obtain ⟨C, hC, hvC⟩ := exists_isComponent_mem G A hv
  exact ⟨C, hC, ⟨v, hvC⟩, hC.sdiff_nonempty hcon⟩

/-- A set that is not connected has a component different from any given set. -/
theorem exists_isComponent_ne {A : Set V} (hcon : ¬ ConnectedSet G A) (D : Set V) :
    ∃ C : Set V, IsComponent G A C ∧ C ≠ D := by
  obtain ⟨C, hC, -, v, hvA, hvC⟩ := exists_isComponent_sdiff_nonempty hcon
  obtain ⟨C', hC', hvC'⟩ := exists_isComponent_mem G A hvA
  rcases eq_or_ne C D with rfl | hne
  · exact ⟨C', hC', fun h => hvC (h ▸ hvC')⟩
  · exact ⟨C, hC, hne⟩

/-- If every vertex of a nonempty set `X` reaches a vertex of `A` inside `X`, then every component
of `X` meets `A`. -/
theorem IsComponent.inter_nonempty {X A C : Set V} (hC : IsComponent G X C) (hX : X.Nonempty)
    (h : ∀ v ∈ X, ∃ a ∈ A, ReachableIn G X v a) : (C ∩ A).Nonempty := by
  obtain ⟨v, hv⟩ := nonempty_of_isComponent hX hC
  obtain ⟨a, ha, hva⟩ := h v (hC.subset hv)
  exact ⟨a, hva.mem_of_closed (fun c hc d hd => hC.mem_of_adj hc hd) hv, ha⟩

end PaperLib.PerfectGraph
