/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Defs
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.TypeStar

/-!
# Dominant vertices for a branch

This file defines the clique of `L(H)` at a vertex of `H` and dominant vertices, which miss at most
one vertex of each of two cliques. It also shows that a dominant vertex lies in a maximal
anticonnected set of dominant vertices.

## Main definitions

* `NSet`: the clique of `L(H)` at a vertex of `H`
* `IsDominantFor`: a vertex missing at most one vertex of each of two cliques

## Main results

* `exists_maximal_anticonnected`: a maximal anticonnected set of vertices with a given property

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The clique of `L(H)` formed by the edges of `H` at `c`, as a set of vertices of `G`. -/
@[expose] def NSet {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) (c : W) : Set V :=
  {x : V | ∃ (e : Sym2 W) (he : e ∈ H.edgeSet),
    e ∈ incidentEdges H c ∧ x = (↑(φ ⟨e, he⟩) : V)}

/-- The vertex `v` is nonadjacent to at most one vertex of `N₁` and to at most one vertex of `N₂`.
-/
@[expose] def IsDominantFor {V : Type*} (G : SimpleGraph V) (N₁ N₂ : Set V) (v : V) : Prop :=
  (N₁ \ G.neighborSet v).Subsingleton ∧ (N₂ \ G.neighborSet v).Subsingleton

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- If some vertex `v` has the property `P`, then some maximal anticonnected set of vertices with
property `P` contains `v`. -/
theorem exists_maximal_anticonnected [Finite V] {G : SimpleGraph V} (P : V → Prop) (v : V)
    (hv : P v) :
    ∃ Y : Set V, v ∈ Y ∧ AnticonnectedSet G Y ∧ (∀ y ∈ Y, P y) ∧
      ∀ Y' : Set V, Y ⊆ Y' → AnticonnectedSet G Y' → (∀ y ∈ Y', P y) → Y' = Y := by
  have := Fintype.ofFinite V
  classical
  set 𝒞 : Set (Set V) :=
    {Z : Set V | v ∈ Z ∧ AnticonnectedSet G Z ∧ ∀ y ∈ Z, P y} with h𝒞
  have hsingle : ({v} : Set V) ∈ 𝒞 := by
    refine ⟨rfl, ?_, ?_⟩
    · -- a singleton is (anti)connected
      intro a b
      have : a = b := Subtype.ext (by
        have ha : (a : V) = v := a.2
        have hb : (b : V) = v := b.2
        rw [ha, hb])
      exact this ▸ SimpleGraph.Reachable.refl a
    · intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact hv
  have hfin : 𝒞.Finite := Set.toFinite _
  obtain ⟨Y, hYmax⟩ := Set.Finite.exists_maximal hfin ⟨{v}, hsingle⟩
  obtain ⟨hvY, hYanti, hYP⟩ := hYmax.1
  refine ⟨Y, hvY, hYanti, hYP, ?_⟩
  intro Y' hsub hanti hP
  have hY'𝒞 : Y' ∈ 𝒞 := ⟨hsub hvY, hanti, hP⟩
  exact Set.Subset.antisymm (hYmax.2 hY'𝒞 hsub) hsub

end PaperLib.PerfectGraph
