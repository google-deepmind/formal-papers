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
import Mathlib.Tactic.TypeStar

/-!
# Eleven classes of Berge graphs

The proof of the decomposition theorem for Berge graphs works through eleven classes `F₁, …, F₁₁` of
Berge graphs. Most classes are defined from an earlier one by forbidding one more kind of induced
subgraph, in the graph or in its complement. The forbidden shapes include line graphs of bipartite
subdivisions of `K₄`, the line graph of `K₃,₃`, prisms, double diamonds, wheels and pseudowheels,
which are defined in other files. This file defines the eleven classes as the predicates `InF1` to
`InF11`.

## Main definitions

* `InF1`: Berge graphs whose appearances of `K₄` are all degenerate
* `InF2`: graphs in `F₁` with complement in `F₁` and no line graph of `K₃,₃`
* `InF3`: Berge graphs with no appearance of `K₄` in the graph or its complement
* `InF4`: graphs in `F₃` with no even prism
* `InF5`: graphs in `F₄` with no long prism in the graph or its complement
* `InF6`: graphs in `F₅` with no double diamond
* `InF7`: graphs in `F₆` with no odd wheel in the graph or its complement
* `InF8`: graphs in `F₇` with no pseudowheel in the graph or its complement
* `InF9`: graphs in `F₈` with no wheel in the graph or its complement
* `InF10`: graphs in `F₉` with no vertex seeing three consecutive vertices of a long hole
* `InF11`: graphs in `F₁₀` whose antiholes all have length four

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/
public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `G` is in `F₁` if `G` is Berge and every induced subgraph of `G` that is isomorphic to
the line graph `L(H)` of a bipartite subdivision `H` of `K₄` is degenerate. Being degenerate is a
property of `H`: some cycle of length four in `H` contains the four vertices of degree three. -/
@[expose] def InF1 (G : SimpleGraph V) : Prop :=
  IsBerge G ∧
    ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
      IsBipartiteSubdivision (⊤ : SimpleGraph (Fin 4)) H →
        (∃ K : Set V, Nonempty (G.induce K ≃g H.lineGraph)) →
          DegenerateK4Appearance H

/-- `G` is in `F₂` if `G` is Berge, both `G` and `Ḡ` are in `F₁`, and no induced
subgraph of `G` is isomorphic to the line graph of `K₃,₃`. -/
@[expose] def InF2 (G : SimpleGraph V) : Prop :=
  IsBerge G ∧ InF1 G ∧ InF1 Gᶜ ∧
    ¬ ∃ K : Set V,
        Nonempty (G.induce K ≃g (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph)

/-- `G` is in `F₃` if `G` is Berge and, for every bipartite subdivision `H` of `K₄`, no
induced subgraph of `G` or of `Ḡ` is isomorphic to the line graph `L(H)`. -/
@[expose] def InF3 (G : SimpleGraph V) : Prop :=
  IsBerge G ∧
    ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
      IsBipartiteSubdivision (⊤ : SimpleGraph (Fin 4)) H →
        (¬ ∃ K : Set V, Nonempty (G.induce K ≃g H.lineGraph)) ∧
          (¬ ∃ K : Set V, Nonempty (Gᶜ.induce K ≃g H.lineGraph))

/-- `G` is in `F₄` if `G` is in `F₃` and no induced subgraph of `G` is an even prism. -/
@[expose] def InF4 (G : SimpleGraph V) : Prop :=
  InF3 G ∧
    ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃

/-- `G` is in `F₅` if `G` is in `F₄` and no induced subgraph of `G` or of `Ḡ` is a long
prism. A prism is long if at least one of its three paths has length more than one. -/
@[expose] def InF5 (G : SimpleGraph V) : Prop :=
  InF4 G ∧
    (¬ ∃ (a b : Fin 3 → V) (P₁ P₂ P₃ : List V), IsLongPrism G a b P₁ P₂ P₃) ∧
      (¬ ∃ (a b : Fin 3 → V) (P₁ P₂ P₃ : List V), IsLongPrism Gᶜ a b P₁ P₂ P₃)

/-- `G` is in `F₆` if `G` is in `F₅` and no induced subgraph of `G` is isomorphic to a
double diamond. -/
@[expose] def InF6 (G : SimpleGraph V) : Prop :=
  InF5 G ∧
    ¬ ∃ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : V,
        IsDoubleDiamond G a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄

/-- `G` is in `F₇` if `G` is in `F₆` and neither `G` nor `Ḡ` contains an odd wheel. -/
@[expose] def InF7 (G : SimpleGraph V) : Prop :=
  InF6 G ∧
    (¬ ∃ (C : List V) (Y : Set V), IsOddWheel G C Y) ∧
      (¬ ∃ (C : List V) (Y : Set V), IsOddWheel Gᶜ C Y)

/-- `G` is in `F₈` if `G` is in `F₇` and neither `G` nor `Ḡ` contains a pseudowheel. -/
@[expose] def InF8 (G : SimpleGraph V) : Prop :=
  InF7 G ∧
    (¬ ∃ (X Y : Set V) (P : List V), IsPseudowheel G X Y P) ∧
      (¬ ∃ (X Y : Set V) (P : List V), IsPseudowheel Gᶜ X Y P)

/-- `G` is in `F₉` if `G` is in `F₈` and neither `G` nor `Ḡ` contains a wheel. -/
@[expose] def InF9 (G : SimpleGraph V) : Prop :=
  InF8 G ∧
    (¬ ∃ (C : List V) (Y : Set V), IsWheel G C Y) ∧
      (¬ ∃ (C : List V) (Y : Set V), IsWheel Gᶜ C Y)

/-- `G` is in `F₁₀` if `G` is in `F₉` and, for every hole `C` of length at least six in
`G`, no vertex of `G` is adjacent to three consecutive vertices of `C`. The same must hold in
`Ḡ`. -/
@[expose] def InF10 (G : SimpleGraph V) : Prop :=
  InF9 G ∧
    (∀ C : List V, IsHoleList G C → 6 ≤ holeLength C →
        ¬ ∃ v x y z : V,
            (∃ k : ℕ, [x, y, z] <+: C.rotate k) ∧
              G.Adj v x ∧ G.Adj v y ∧ G.Adj v z) ∧
      (∀ C : List V, IsHoleList Gᶜ C → 6 ≤ holeLength C →
          ¬ ∃ v x y z : V,
              (∃ k : ℕ, [x, y, z] <+: C.rotate k) ∧
                Gᶜ.Adj v x ∧ Gᶜ.Adj v y ∧ Gᶜ.Adj v z)

/-- `G` is in `F₁₁` if `G` is in `F₁₀` and every antihole of `G` has length four. -/
@[expose] def InF11 (G : SimpleGraph V) : Prop :=
  InF10 G ∧ ∀ c : List V, IsAntiholeList G c → holeLength c = 4

end PaperLib.PerfectGraph

namespace PaperLib.PerfectGraph

/-! ### The parts of the definitions

Each class is defined as the previous class together with one more condition. These lemmas name
the parts, so that proofs can write `hG.isBerge` or `hG.inF6` instead of chains of projections. -/

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V}

/-- A graph in `F₁` is Berge. -/
theorem InF1.isBerge (h : InF1 G) : IsBerge G := h.1

/-- A graph in `F₂` is Berge. -/
theorem InF2.isBerge (h : InF2 G) : IsBerge G := h.1

/-- A graph in `F₂` is in `F₁`. -/
theorem InF2.inF1 (h : InF2 G) : InF1 G := h.2.1

/-- The complement of a graph in `F₂` is in `F₁`. -/
theorem InF2.inF1_compl (h : InF2 G) : InF1 Gᶜ := by
  obtain ⟨-, -, hF1c, -⟩ := h
  exact hF1c

/-- A graph in `F₃` is Berge. -/
theorem InF3.isBerge (h : InF3 G) : IsBerge G := h.1

/-- A graph in `F₄` is in `F₃`. -/
theorem InF4.inF3 (h : InF4 G) : InF3 G := h.1

/-- A graph in `F₄` is Berge. -/
theorem InF4.isBerge (h : InF4 G) : IsBerge G := h.1.1

/-- A graph in `F₄` has no even prism. -/
theorem InF4.not_isEvenPrism (h : InF4 G) :
    ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃ := h.2

/-- A graph in `F₅` is in `F₄`. -/
theorem InF5.inF4 (h : InF5 G) : InF4 G := h.1

/-- A graph in `F₅` is Berge. -/
theorem InF5.isBerge (h : InF5 G) : IsBerge G := h.inF4.isBerge

/-- A graph in `F₅` has no long prism. -/
theorem InF5.not_isLongPrism (h : InF5 G) :
    ¬ ∃ (a b : Fin 3 → V) (P₁ P₂ P₃ : List V), IsLongPrism G a b P₁ P₂ P₃ := h.2.1

/-- The complement of a graph in `F₅` has no long prism. -/
theorem InF5.not_isLongPrism_compl (h : InF5 G) :
    ¬ ∃ (a b : Fin 3 → V) (P₁ P₂ P₃ : List V), IsLongPrism Gᶜ a b P₁ P₂ P₃ := h.2.2

/-- A graph in `F₆` is in `F₅`. -/
theorem InF6.inF5 (h : InF6 G) : InF5 G := h.1

/-- A graph in `F₆` is Berge. -/
theorem InF6.isBerge (h : InF6 G) : IsBerge G := h.1.isBerge

/-- A graph in `F₆` has no double diamond. -/
theorem InF6.not_isDoubleDiamond (h : InF6 G) :
    ¬ ∃ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : V, IsDoubleDiamond G a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ := h.2

/-- A graph in `F₇` is in `F₆`. -/
theorem InF7.inF6 (h : InF7 G) : InF6 G := h.1

/-- A graph in `F₇` is Berge. -/
theorem InF7.isBerge (h : InF7 G) : IsBerge G := h.1.isBerge

/-- A graph in `F₇` has no odd wheel. -/
theorem InF7.not_isOddWheel (h : InF7 G) : ¬ ∃ (C : List V) (Y : Set V), IsOddWheel G C Y :=
  h.2.1

/-- The complement of a graph in `F₇` has no odd wheel. -/
theorem InF7.not_isOddWheel_compl (h : InF7 G) :
    ¬ ∃ (C : List V) (Y : Set V), IsOddWheel Gᶜ C Y := h.2.2

/-- A graph in `F₈` is in `F₇`. -/
theorem InF8.inF7 (h : InF8 G) : InF7 G := h.1

/-- A graph in `F₈` is Berge. -/
theorem InF8.isBerge (h : InF8 G) : IsBerge G := h.1.isBerge

/-- A graph in `F₈` has no pseudowheel. -/
theorem InF8.not_isPseudowheel (h : InF8 G) :
    ¬ ∃ (X Y : Set V) (P : List V), IsPseudowheel G X Y P := h.2.1

/-- The complement of a graph in `F₈` has no pseudowheel. -/
theorem InF8.not_isPseudowheel_compl (h : InF8 G) :
    ¬ ∃ (X Y : Set V) (P : List V), IsPseudowheel Gᶜ X Y P := h.2.2

/-- A graph in `F₉` is in `F₈`. -/
theorem InF9.inF8 (h : InF9 G) : InF8 G := h.1

/-- A graph in `F₉` is Berge. -/
theorem InF9.isBerge (h : InF9 G) : IsBerge G := h.1.isBerge

/-- A graph in `F₉` has no wheel. -/
theorem InF9.not_isWheel (h : InF9 G) : ¬ ∃ (C : List V) (Y : Set V), IsWheel G C Y := h.2.1

/-- The complement of a graph in `F₉` has no wheel. -/
theorem InF9.not_isWheel_compl (h : InF9 G) : ¬ ∃ (C : List V) (Y : Set V), IsWheel Gᶜ C Y :=
  h.2.2

/-- A graph in `F₁₀` is in `F₉`. -/
theorem InF10.inF9 (h : InF10 G) : InF9 G := h.1

/-- A graph in `F₁₀` is Berge. -/
theorem InF10.isBerge (h : InF10 G) : IsBerge G := h.1.isBerge

/-- In a graph in `F₁₀`, no vertex is adjacent to three consecutive vertices of a hole of length at
least six. -/
theorem InF10.not_exists_adj_consecutive (h : InF10 G) {C : List V} (hC : IsHoleList G C)
    (h6 : 6 ≤ holeLength C) :
    ¬ ∃ v x y z : V, (∃ k : ℕ, [x, y, z] <+: C.rotate k) ∧ G.Adj v x ∧ G.Adj v y ∧ G.Adj v z :=
  h.2.1 C hC h6

/-- In the complement of a graph in `F₁₀`, no vertex is adjacent to three consecutive vertices of a
hole of length at least six. -/
theorem InF10.not_exists_adj_consecutive_compl (h : InF10 G) {C : List V}
    (hC : IsHoleList Gᶜ C) (h6 : 6 ≤ holeLength C) :
    ¬ ∃ v x y z : V, (∃ k : ℕ, [x, y, z] <+: C.rotate k) ∧ Gᶜ.Adj v x ∧ Gᶜ.Adj v y ∧ Gᶜ.Adj v z :=
  h.2.2 C hC h6

/-- A graph in `F₁₁` is in `F₁₀`. -/
theorem InF11.inF10 (h : InF11 G) : InF10 G := h.1

/-- A graph in `F₁₁` is Berge. -/
theorem InF11.isBerge (h : InF11 G) : IsBerge G := h.1.isBerge

/-- Every antihole of a graph in `F₁₁` has length four. -/
theorem InF11.holeLength_eq_four (h : InF11 G) {c : List V} (hc : IsAntiholeList G c) :
    holeLength c = 4 := h.2 c hc

end PaperLib.PerfectGraph
