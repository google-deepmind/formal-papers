/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import Mathlib.Tactic.TypeStar

/-!
# The situation of the last-term theorem

The last-term theorem is about a wheel system `x₀, …, x_{t+1}` with hub `Y`. Its proof only uses the
sets `A = A_{t−1}`, `B = A_t` and `X = X_{t−1}`, the centre `z`, and the last two terms `c = x_t`
and `d = x_{t+1}`. This file collects the facts about them that the proof needs in one structure, so
that the proof does not mention the other terms and sets of the wheel system. The terms up to `x_t`
are the vertices of `X ∪ {c}`.

## Main definitions

* `LastTermSetup`: the sets and vertices of the last-term theorem

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {Y X A B : Set V} {z c d v y : V}

/-- This structure collects the hypotheses of the last-term theorem. The set `Y` is the hub, `X`
contains the terms before the last two terms `c` and `d`, and `z` is the centre. The sets `A ⊆ B`
are connected and contain no neighbour of `z`. No vertex of `A` is `X`-complete, and no vertex of
`B` is complete to `X ∪ {c}`. The term `d` has a neighbour in `B`, but none in `A`. -/
structure LastTermSetup (G : SimpleGraph V) (Y X A B : Set V) (z c d : V) : Prop where
  /-- The graph is in `F₇`. -/
  inF7 : InF7 G
  /-- There is no pseudowheel with hub `Y`. -/
  not_isPseudowheel (X : Set V) (P : List V) (p₁ pₙ : V) : ¬ IsPseudowheel G X Y P p₁ pₙ
  /-- The hub is anticonnected. -/
  hub_anticonnected : AnticonnectedSet G Y
  /-- The centre is `Y`-complete. -/
  center_hub : VertexComplete G z Y
  /-- All terms but the last one are `Y`-complete. -/
  term_hub : ∀ v ∈ X ∪ {c}, VertexComplete G v Y
  /-- The last term is not `Y`-complete. -/
  not_last_hub : ¬ VertexComplete G d Y
  /-- The set `X` is anticonnected. -/
  anticonnected : AnticonnectedSet G X
  /-- The term `c` is not in `X`. -/
  notMem : c ∉ X
  /-- The term `c` is not complete to the terms before it. -/
  not_vertexComplete : ¬ VertexComplete G c X
  /-- The term `d` is not complete to the terms before it. -/
  not_vertexComplete_last : ¬ VertexComplete G d (X ∪ {c})
  /-- The centre is adjacent to all terms but the last one. -/
  adj_term : ∀ v ∈ X ∪ {c}, G.Adj z v
  /-- The centre is adjacent to the last term. -/
  adj_last : G.Adj z d
  /-- The set `A` is connected. -/
  connectedSet_left : ConnectedSet G A
  /-- The set `B` is connected. -/
  connectedSet_right : ConnectedSet G B
  /-- The set `B` contains `A`. -/
  subset : A ⊆ B
  /-- The centre has no neighbour in `B`. -/
  not_adj : ∀ b ∈ B, ¬ G.Adj z b
  /-- No vertex of `A` is `X`-complete. -/
  not_vertexComplete_left : ∀ a ∈ A, ¬ VertexComplete G a X
  /-- No vertex of `B` is complete to `X ∪ {c}`. -/
  not_vertexComplete_right : ∀ b ∈ B, ¬ VertexComplete G b (X ∪ {c})
  /-- The vertices of `B` outside `A` with a neighbour in `A` are `X`-complete. -/
  vertexComplete_of_adj : ∀ b ∈ B, b ∉ A → (∃ a ∈ A, G.Adj b a) → VertexComplete G b X
  /-- Every term but the last one has a neighbour in `A`. -/
  exists_adj_term : ∀ v ∈ X ∪ {c}, ∃ a ∈ A, G.Adj v a
  /-- The last term has no neighbour in `A`. -/
  not_adj_last : ∀ a ∈ A, ¬ G.Adj d a
  /-- The last term has a neighbour in `B`. -/
  exists_adj_last : ∃ b ∈ B, G.Adj d b
  /-- At most one member of `Y` has no neighbour in `A ∪ {d}`. -/
  subsingleton : Set.Subsingleton {y ∈ Y | VertexAnticomplete G y (A ∪ {d})}
  /-- A member of `Y` with no neighbour in `A ∪ {d}` has a neighbour in `B`. -/
  exists_adj_hub : ∀ y ∈ Y, VertexAnticomplete G y (A ∪ {d}) → ∃ b ∈ B, G.Adj y b
  /-- If `c` and `d` are adjacent, and some vertex of `B` is adjacent to `d` and has a neighbour in
  `A`, then there is a wheel with hub `Y`. -/
  exists_wheel : G.Adj c d → (∃ b ∈ B, G.Adj b d ∧ ∃ a ∈ A, G.Adj b a) → ∃ C, IsWheel G C Y

namespace LastTermSetup

/-- The hub is nonempty, since the last term is not `Y`-complete. -/
theorem hub_nonempty (h : LastTermSetup G Y X A B z c d) : Y.Nonempty :=
  nonempty_of_not_vertexComplete h.not_last_hub

/-- There are at least three terms, since `c` is not complete to the terms before it. -/
theorem nonempty (h : LastTermSetup G Y X A B z c d) : X.Nonempty :=
  nonempty_of_not_vertexComplete h.not_vertexComplete

/-- The set of all terms but the last one is anticonnected. -/
theorem anticonnected_union (h : LastTermSetup G Y X A B z c d) : AnticonnectedSet G (X ∪ {c}) :=
  h.anticonnected.union_singleton h.not_vertexComplete

/-- The centre is adjacent to `c`. -/
theorem adj_center (h : LastTermSetup G Y X A B z c d) : G.Adj z c := h.adj_term c (Or.inr rfl)

/-- The centre is not in `B`. -/
theorem center_notMem (h : LastTermSetup G Y X A B z c d) : z ∉ B := fun hz =>
  h.not_vertexComplete_right z hz h.adj_term

/-- No term but the last one is in `B`. -/
theorem term_notMem (h : LastTermSetup G Y X A B z c d) (hv : v ∈ X ∪ {c}) : v ∉ B := fun hvB =>
  h.not_adj v hvB (h.adj_term v hv)

/-- The last term is not in `B`. -/
theorem last_notMem (h : LastTermSetup G Y X A B z c d) : d ∉ B := fun hd =>
  h.not_adj d hd h.adj_last

/-- The members of `Y` are complete to all terms but the last one. -/
theorem vertexComplete_of_mem_hub (h : LastTermSetup G Y X A B z c d) (hy : y ∈ Y) :
    VertexComplete G y (X ∪ {c}) := fun v hv => (h.term_hub v hv y hy).symm

/-- No member of `Y` is in `B`. -/
theorem hub_notMem (h : LastTermSetup G Y X A B z c d) (hy : y ∈ Y) : y ∉ B := fun hyB =>
  h.not_vertexComplete_right y hyB (h.vertexComplete_of_mem_hub hy)

/-- The centre is not in `Y`. -/
theorem center_notMem_hub (h : LastTermSetup G Y X A B z c d) : z ∉ Y := fun hz =>
  G.irrefl (h.center_hub z hz)

/-- No term but the last one is in `Y`. -/
theorem term_notMem_hub (h : LastTermSetup G Y X A B z c d) (hv : v ∈ X ∪ {c}) : v ∉ Y :=
  fun hvY => G.irrefl (h.term_hub v hv v hvY)

/-- The last term is not in `Y`. -/
theorem last_notMem_hub (h : LastTermSetup G Y X A B z c d) : d ∉ Y := fun hd =>
  h.not_vertexComplete_last (h.vertexComplete_of_mem_hub hd)

/-- The last term differs from the other terms. -/
theorem last_ne (h : LastTermSetup G Y X A B z c d) (hv : v ∈ X ∪ {c}) : d ≠ v := fun hdv =>
  h.not_last_hub (hdv ▸ h.term_hub v hv)

/-- The term `c` is not adjacent to an `X`-complete vertex of `B`. -/
theorem not_adj_of_vertexComplete (h : LastTermSetup G Y X A B z c d) (hv : v ∈ B)
    (hvX : VertexComplete G v X) : ¬ G.Adj c v := fun hcv =>
  h.not_vertexComplete_right v hv fun u hu => hu.elim (hvX u) fun huc => huc ▸ hcv.symm

end LastTermSetup

end PaperLib.PerfectGraph
