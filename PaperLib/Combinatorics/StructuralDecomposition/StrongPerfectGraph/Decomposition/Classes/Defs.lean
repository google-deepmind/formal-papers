/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Berge
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.K4AppearanceCount
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import Mathlib.Tactic.TypeStar

/-!
# Classes of Berge graphs

The proof of the decomposition theorem for Berge graphs works through classes `F₁, …, F₁₁` of Berge
graphs. From `F₄` on, each class is the previous one with one more kind of induced subgraph
forbidden, in the graph or in its complement. The forbidden shapes are line graphs of bipartite
subdivisions of `K₄`, prisms, double diamonds, odd wheels, pseudowheels and wheels, which are
defined in other files.

This file defines the classes `F₃, …, F₁₁` as the predicates `InF3` to `InF11`. Each one extends the
one before, so a graph in a later class has all the properties of the earlier ones. For example
`h.isBerge` works for `h : InF9 G`. The classes `F₁` and `F₂` are not defined, because they only
serve the steps that exclude appearances of `K₄`. The results of these steps are stated for all
Berge graphs instead.

## Main definitions

* `InF3`: Berge graphs with no appearance of `K₄` in the graph or its complement
* `InF4`: graphs in `F₃` with no even prism
* `InF5`: graphs in `F₄` with no long prism in the graph or its complement
* `InF6`: graphs in `F₅` with no double diamond
* `InF7`: graphs in `F₆` with no odd wheel in the graph or its complement
* `InF8`: graphs in `F₇` with no pseudowheel in the graph or its complement
* `InF9`: graphs in `F₈` with no wheel in the graph or its complement
* `InF10`: graphs in `F₉` where no vertex sees three consecutive vertices of a long hole, in the
  graph or its complement
* `InF11`: graphs in `F₁₀` whose antiholes all have length four

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- `G` is in `F₃` if `G` is Berge and neither `G` nor `Ḡ` has an appearance of `K₄`: no induced
subgraph of either one is the line graph of a bipartite subdivision of `K₄`. -/
structure InF3 (G : SimpleGraph V) : Prop where
  /-- The graph is Berge. -/
  isBerge : IsBerge G
  /-- `K₄` does not appear in the graph. -/
  not_appears : ¬ Appears G (⊤ : SimpleGraph (Fin 4))
  /-- `K₄` does not appear in the complement. -/
  not_appears_compl : ¬ Appears Gᶜ (⊤ : SimpleGraph (Fin 4))

/-- `G` is in `F₄` if `G` is in `F₃` and no induced subgraph of `G` is an even prism. -/
structure InF4 (G : SimpleGraph V) : Prop extends InF3 G where
  /-- The graph has no even prism. -/
  not_isEvenPrism : ¬ ∃ a b R, IsEvenPrism G a b R

/-- `G` is in `F₅` if `G` is in `F₄` and no induced subgraph of `G` or of `Ḡ` is a long prism. A
prism is long if at least one of its three paths has length more than one. -/
structure InF5 (G : SimpleGraph V) : Prop extends InF4 G where
  /-- The graph has no long prism. -/
  not_isLongPrism : ¬ ∃ a b R, IsLongPrism G a b R
  /-- The complement has no long prism. -/
  not_isLongPrism_compl : ¬ ∃ a b R, IsLongPrism Gᶜ a b R

/-- `G` is in `F₆` if `G` is in `F₅` and no induced subgraph of `G` is isomorphic to a double
diamond. -/
structure InF6 (G : SimpleGraph V) : Prop extends InF5 G where
  /-- The graph has no double diamond. -/
  not_isDoubleDiamond : ¬ ∃ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : V, IsDoubleDiamond G a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄

/-- `G` is in `F₇` if `G` is in `F₆` and neither `G` nor `Ḡ` contains an odd wheel. -/
structure InF7 (G : SimpleGraph V) : Prop extends InF6 G where
  /-- The graph has no odd wheel. -/
  not_isOddWheel : ¬ ∃ (C : List V) (Y : Set V), IsOddWheel G C Y
  /-- The complement has no odd wheel. -/
  not_isOddWheel_compl : ¬ ∃ (C : List V) (Y : Set V), IsOddWheel Gᶜ C Y

/-- `G` is in `F₈` if `G` is in `F₇` and neither `G` nor `Ḡ` contains a pseudowheel. -/
structure InF8 (G : SimpleGraph V) : Prop extends InF7 G where
  /-- The graph has no pseudowheel. -/
  not_isPseudowheel (X Y : Set V) (P : List V) (p₁ pₙ : V) : ¬ IsPseudowheel G X Y P p₁ pₙ
  /-- The complement has no pseudowheel. -/
  not_isPseudowheel_compl (X Y : Set V) (P : List V) (p₁ pₙ : V) :
    ¬ IsPseudowheel Gᶜ X Y P p₁ pₙ

/-- `G` is in `F₉` if `G` is in `F₈` and neither `G` nor `Ḡ` contains a wheel. -/
structure InF9 (G : SimpleGraph V) : Prop extends InF8 G where
  /-- The graph has no wheel. -/
  not_isWheel : ¬ ∃ (C : List V) (Y : Set V), IsWheel G C Y
  /-- The complement has no wheel. -/
  not_isWheel_compl : ¬ ∃ (C : List V) (Y : Set V), IsWheel Gᶜ C Y

/-- `G` is in `F₁₀` if `G` is in `F₉` and, for every hole `C` of length at least six in `G`, no
vertex of `G` is adjacent to three consecutive vertices of `C`. The same must hold in `Ḡ`. -/
structure InF10 (G : SimpleGraph V) : Prop extends InF9 G where
  /-- No vertex is adjacent to three consecutive vertices of a hole of length at least six. -/
  not_exists_adj_consecutive {C : List V} (hC : IsHoleList G C) (h6 : 6 ≤ C.length) :
    ¬ ∃ v x y z : V, IsRimNeighbours G C y x z ∧ G.Adj v x ∧ G.Adj v y ∧ G.Adj v z
  /-- In the complement, no vertex is adjacent to three consecutive vertices of a hole of length at
  least six. -/
  not_exists_adj_consecutive_compl {C : List V} (hC : IsHoleList Gᶜ C) (h6 : 6 ≤ C.length) :
    ¬ ∃ v x y z : V, IsRimNeighbours Gᶜ C y x z ∧ Gᶜ.Adj v x ∧ Gᶜ.Adj v y ∧ Gᶜ.Adj v z

/-- `G` is in `F₁₁` if `G` is in `F₁₀` and every antihole of `G` has length four. -/
structure InF11 (G : SimpleGraph V) : Prop extends InF10 G where
  /-- Every antihole has length four. -/
  length_eq_four {c : List V} (hc : IsAntiholeList G c) : c.length = 4

/-! ### Example -/

section Examples

/-- The graph with two vertices and one edge is in `F₁₁`, since each excluded configuration has more
than two vertices. -/
private theorem inF11_top_fin_two : InF11 (⊤ : SimpleGraph (Fin 2)) := by
  have hlen {l : List (Fin 2)} (hl : l.Nodup) : l.length ≤ 2 := by simpa using hl.length_le_card
  have happ (G : SimpleGraph (Fin 2)) : ¬ Appears G (⊤ : SimpleGraph (Fin 4)) := by
    rintro ⟨n, H, K, hH, ⟨φ⟩⟩
    have h := hH.eight_le_edgeSet_ncard
    rw [Set.ncard_congr' φ.toEquiv] at h
    have hK := Set.ncard_le_card K
    rw [Nat.card_fin] at hK
    omega
  have hprism {G : SimpleGraph (Fin 2)} {a b : Fin 3 → Fin 2} {R : Fin 3 → List (Fin 2)}
      (h : IsPrism G a b R) : False := by
    have ha : Function.Injective a := fun i j hij => by_contra fun hne => (h.adj_a hne).ne hij
    simpa using Fintype.card_le_of_injective a ha
  have hhole {G : SimpleGraph (Fin 2)} {C : List (Fin 2)} (hC : IsHoleList G C) : False := by
    have := hlen hC.nodup
    have := hC.four_le_length
    omega
  have hwheel {G : SimpleGraph (Fin 2)} {C : List (Fin 2)} {Y : Set (Fin 2)} (h : IsWheel G C Y) :
      False := hhole h.isHoleList
  have hpseudo {G : SimpleGraph (Fin 2)} {X Y : Set (Fin 2)} {P : List (Fin 2)} {p q : Fin 2}
      (h : IsPseudowheel G X Y P p q) : False := by
    have := hlen h.isPathFrom.nodup
    have := h.five_le_length
    omega
  exact
    { isBerge := PaperLib.SimpleGraph.isBerge_top
      not_appears := happ _
      not_appears_compl := happ _
      not_isEvenPrism := fun ⟨_, _, _, h⟩ => hprism h.toIsPrism
      not_isLongPrism := fun ⟨_, _, _, h⟩ => hprism h.toIsPrism
      not_isLongPrism_compl := fun ⟨_, _, _, h⟩ => hprism h.toIsPrism
      not_isDoubleDiamond := fun ⟨_, _, _, _, _, _, _, _, h⟩ => absurd (hlen h.nodup) (by simp)
      not_isOddWheel := fun ⟨_, _, h⟩ => hwheel h.toIsWheel
      not_isOddWheel_compl := fun ⟨_, _, h⟩ => hwheel h.toIsWheel
      not_isPseudowheel := fun _ _ _ _ _ => hpseudo
      not_isPseudowheel_compl := fun _ _ _ _ _ => hpseudo
      not_isWheel := fun ⟨_, _, h⟩ => hwheel h
      not_isWheel_compl := fun ⟨_, _, h⟩ => hwheel h
      not_exists_adj_consecutive := fun hC _ => (hhole hC).elim
      not_exists_adj_consecutive_compl := fun hC _ => (hhole hC).elim
      length_eq_four := fun hc => (hhole hc).elim }

/-- The graph with two vertices and one edge is in all the classes. -/
example : let G := (⊤ : SimpleGraph (Fin 2))
    InF3 G ∧ InF4 G ∧ InF5 G ∧ InF6 G ∧ InF7 G ∧ InF8 G ∧ InF9 G ∧ InF10 G ∧ InF11 G :=
  have h := inF11_top_fin_two
  ⟨h.toInF3, h.toInF4, h.toInF5, h.toInF6, h.toInF7, h.toInF8, h.toInF9, h.toInF10, h⟩

end Examples

end PaperLib.PerfectGraph
