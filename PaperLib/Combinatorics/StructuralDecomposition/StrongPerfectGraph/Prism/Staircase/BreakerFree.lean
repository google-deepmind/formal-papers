/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.K4AppearanceCount

/-!
# Berge graphs without breakers

The theorems on staircases are about Berge graphs in which `K₄` does not appear and which have no
even prism. Later theorems also exclude 1-breakers, and then 2-breakers, since a graph with one of
these has a balanced skew partition. This file names the three classes of graphs. Each class extends
the one before.

## Main definitions

* `EvenPrismFree`: Berge graphs with no appearance of `K₄` and no even prism
* `OneBreakerFree`: graphs of the first class with no 1-breaker
* `TwoBreakerFree`: graphs of the second class with no 2-breaker

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- The graph `G` is Berge, `K₄` does not appear in it, and it has no even prism. -/
structure EvenPrismFree (G : SimpleGraph V) : Prop where
  /-- The graph is Berge. -/
  isBerge : IsBerge G
  /-- `K₄` does not appear in the graph. -/
  not_appears : ¬ Appears G (⊤ : SimpleGraph (Fin 4))
  /-- The graph has no even prism. -/
  not_isEvenPrism : ¬ ∃ a b R, IsEvenPrism G a b R

/-- The graph `G` is Berge, `K₄` does not appear in it, and it has no even prism and no
1-breaker. -/
structure OneBreakerFree (G : SimpleGraph V) : Prop extends EvenPrismFree G where
  /-- The graph has no 1-breaker. -/
  not_isOneBreaker : ¬ ∃ A C B F Q : Set V, IsOneBreaker G A C B F Q

/-- The graph `G` is Berge, `K₄` does not appear in it, and it has no even prism, no 1-breaker and
no 2-breaker. -/
structure TwoBreakerFree (G : SimpleGraph V) : Prop extends OneBreakerFree G where
  /-- The graph has no 2-breaker. -/
  not_isTwoBreaker : ¬ ∃ (A C B : Set V) (a₀ : V) (R₀ : List V) (b₀ : V) (Q : Set V),
    IsTwoBreaker G A C B a₀ R₀ b₀ Q

/-! ### Example -/

/-- A graph with one vertex is in all three classes, since each excluded configuration has at least
two vertices. -/
example : let G := (⊥ : SimpleGraph (Fin 1))
    EvenPrismFree G ∧ OneBreakerFree G ∧ TwoBreakerFree G := by
  have h : TwoBreakerFree (⊥ : SimpleGraph (Fin 1)) :=
    { isBerge := PaperLib.SimpleGraph.isBerge_bot
      not_appears := by
        rintro ⟨n, H, K, hH, ⟨φ⟩⟩
        have h := hH.eight_le_edgeSet_ncard
        rw [Set.ncard_congr' φ.toEquiv] at h
        have := Set.ncard_le_card K
        rw [Nat.card_fin] at this
        omega
      not_isEvenPrism := fun ⟨_, _, _, h⟩ => h.ne 0 (Subsingleton.elim _ _)
      not_isOneBreaker := fun ⟨_, _, _, _, _, h⟩ => by
        obtain ⟨a, ha, -⟩ := h.exists_not_adj_left
        obtain ⟨b, hb, -⟩ := h.exists_not_adj_right
        exact Set.disjoint_left.mp h.stepConnected.disjoint_left_right ha
          (Subsingleton.elim b a ▸ hb)
      not_isTwoBreaker := fun ⟨_, _, _, _, _, _, _, h⟩ => by
        obtain ⟨a, ha, -⟩ := h.exists_left_complete
        obtain ⟨b, hb, -⟩ := h.exists_right_complete
        exact Set.disjoint_left.mp h.stepConnected.disjoint_left_right ha
          (Subsingleton.elim b a ▸ hb) }
  exact ⟨h.toEvenPrismFree, h.toOneBreakerFree, h⟩

end PaperLib.PerfectGraph
