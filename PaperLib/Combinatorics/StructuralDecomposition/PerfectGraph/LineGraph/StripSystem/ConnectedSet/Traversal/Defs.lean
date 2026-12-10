/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.RungChoices
import Mathlib.Tactic.TypeStar

/-!
# Broad, optimal and traversed choices of rungs

The last steps of the proof of the attachment theorem for strip systems use a few notions about
choices of rungs, defined in this file. A choice of rungs picks a `uv`-rung for each edge `uv` of
`J`, with the rung for `vu` the reverse of the rung for `uv`. It is broad for a set `X` if two edges
of `J` with no common end have chosen rungs that meet `X`. It is optimal for `X` if its rung meets
`X` on every edge whose strip meets `X`. Now let `F` be the vertex set of a path from `f₁` to `fn`.
An edge `ij` of `J` is a traversal of the choice if three conditions hold. For every neighbour `w ≠
j` of `i`, the only edge between `R i w` and `F` joins the end of `R i w` in `N i` to `f₁`. The same
holds at `j`, with `fn` in place of `f₁`. Rungs of edges with no end in `{i, j}` have no neighbours
in `F`. The file also shows that a broad choice exists when two edges with no common end have strips
meeting `X`.

## Main definitions

* `RungChoice`: a symmetric choice of rungs
* `BroadChoice`: a broad choice
* `UniqueEdgeBetween`: the only edge between two sets
* `IsTraversal`: a traversal of a choice
* `HasUniqueTraversal`: exactly one traversal
* `HasDifferentTraversals`: two choices with different traversals
* `OptimalChoice`: an optimal choice

## Main results

* `exists_broad_choice`: a broad choice exists

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- A choice of one rung for every unoriented edge.  The second conjunct says that changing
the orientation reverses the list. -/
@[expose] def RungChoice {V U : Type*} (G : SimpleGraph V) (J : SimpleGraph U)
    (S : U → U → Set V) (N : U → Set V) (R : U → U → List V) : Prop :=
  (∀ u v : U, J.Adj u v → IsUVRung G J S N u v (R u v)) ∧
    ∀ u v : U, J.Adj u v → R v u = (R u v).reverse

/-- The choice of rungs `R` is broad for `X`: it is a symmetric choice of rungs, and two edges of
`J` with four distinct ends have chosen rungs that meet `X`. -/
@[expose] def BroadChoice {V U : Type*} (G : SimpleGraph V) (J : SimpleGraph U)
    (S : U → U → Set V) (N : U → Set V) (X : Set V)
    (R : U → U → List V) : Prop :=
  RungChoice G J S N R ∧
    ∃ i j h k : U, J.Adj i j ∧ J.Adj h k ∧ [i, j, h, k].Nodup ∧
      (∃ x ∈ X, x ∈ R i j) ∧ ∃ x ∈ X, x ∈ R h k

/-- The edge `xy` is the only edge of `G` between `A` and `B`. So `x ∈ A`, `y ∈ B`, the two are
adjacent, and every edge from `A` to `B` is `xy`. -/
@[expose] def UniqueEdgeBetween {V : Type*} (G : SimpleGraph V) (A B : Set V) (x y : V) : Prop :=
  x ∈ A ∧ y ∈ B ∧ G.Adj x y ∧
    ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a = x ∧ b = y

/-- The edge `ij` is a traversal of the choice of rungs `R`. For every neighbour `w ≠ j` of `i`, the
only edge between `R i w` and `F` joins the end of `R i w` in `N i` to `f₁`. For every neighbour `w
≠ i` of `j`, the only edge between `R j w` and `F` joins the end of `R j w` in `N j` to `fn`. For
every edge `uv` with `u, v, i, j` distinct, the rung `R u v` is anticomplete to `F`. -/
@[expose] def IsTraversal {V U : Type*} (G : SimpleGraph V) (J : SimpleGraph U)
    (N : U → Set V) (F : Set V) (f₁ fn : V) (R : U → U → List V) (i j : U) : Prop :=
  J.Adj i j ∧
    (∀ w : U, w ≠ j → J.Adj i w →
      ∃ r : V, r ∈ R i w ∧ r ∈ N i ∧
        UniqueEdgeBetween G {x : V | x ∈ R i w} F r f₁) ∧
    (∀ w : U, w ≠ i → J.Adj j w →
      ∃ r : V, r ∈ R j w ∧ r ∈ N j ∧
        UniqueEdgeBetween G {x : V | x ∈ R j w} F r fn) ∧
    ∀ u v : U, J.Adj u v → [u, v, i, j].Nodup →
      G.IsAntiCompleteBetween {x : V | x ∈ R u v} F

/-- A selected family has one and only one oriented traversal. -/
@[expose] def HasUniqueTraversal {V U : Type*} (G : SimpleGraph V) (J : SimpleGraph U)
    (N : U → Set V) (F : Set V) (f₁ fn : V) (R : U → U → List V) : Prop :=
  ∃ i j : U, IsTraversal G J N F f₁ fn R i j ∧
    ∀ i' j' : U, IsTraversal G J N F f₁ fn R i' j' → i' = i ∧ j' = j

/-- Two choices of rungs have traversals on different edges of `J`. -/
@[expose] def HasDifferentTraversals {V U : Type*} (G : SimpleGraph V) (J : SimpleGraph U)
    (S : U → U → Set V) (N : U → Set V) (F : Set V) (f₁ fn : V) : Prop :=
  ∃ R R' : U → U → List V, ∃ i j i' j' : U,
    RungChoice G J S N R ∧ RungChoice G J S N R' ∧
      IsTraversal G J N F f₁ fn R i j ∧ IsTraversal G J N F f₁ fn R' i' j' ∧
      s(i, j) ≠ s(i', j')

/-- The choice of rungs `R` is optimal for `X`: it is a symmetric choice of rungs, and on every edge
`uv` whose strip meets `X`, the rung `R u v` meets `X`. -/
@[expose] def OptimalChoice {V U : Type*} (G : SimpleGraph V) (J : SimpleGraph U)
    (S : U → U → Set V) (N : U → Set V) (X : Set V)
    (R : U → U → List V) : Prop :=
  RungChoice G J S N R ∧
    ∀ u v : U, J.Adj u v → (X ∩ S u v).Nonempty → ∃ x ∈ X, x ∈ R u v

/-- If two edges of `J` with four distinct ends have strips meeting `X`, then some choice of rungs
is broad for `X`. On every strip that meets `X`, take a rung through a vertex of `X`. -/
theorem exists_broad_choice {V U : Type*} [Finite U]
    {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V}
    (hSN : IsJStripSystem G J S N) (X : Set V)
    (hdisjActive : ∃ u v u' v' : U, J.Adj u v ∧ J.Adj u' v' ∧
      [u, v, u', v'].Nodup ∧ (X ∩ S u v).Nonempty ∧ (X ∩ S u' v').Nonempty) :
    ∃ R : U → U → List V, BroadChoice G J S N X R := by
  have := Fintype.ofFinite U
  classical
  obtain ⟨u, v, u', v', huv, hu'v', hdisjoint, huvX, hu'v'X⟩ := hdisjActive
  obtain ⟨R, hR, hRsymm, hmeet⟩ :=
    exists_rung_family_meeting hSN X
  refine ⟨R, ⟨⟨hR, hRsymm⟩, u, v, u', v', huv, hu'v', hdisjoint, ?_, ?_⟩⟩
  · exact hmeet u v huv huvX
  · exact hmeet u' v' hu'v' hu'v'X

end PaperLib.PerfectGraph
