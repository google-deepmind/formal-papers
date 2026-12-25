/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Berge
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.EvenPrism.SpanningPrism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Rungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.StripMap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.RungParity
import Mathlib.Tactic.TypeStar

/-!
# Berge graphs with an even prism

A Berge graph with an even prism and with no nondegenerate appearance of `K₄` is an even prism with
nine vertices, or admits a proper 2-join, or admits a balanced skew partition.

The proof takes a maximal hyperprism and assumes that there is no balanced skew partition. Then the
vertices of the graph can be divided into three sets that contain the three strips, such that the
only edges between them are those of the hyperprism. Each of the three sets gives a proper 2-join,
unless it is the vertex set of a path. If all three sets are paths, then they form an even prism
that covers the graph.

## Main results

* `evenPrism_or_proper2Join_or_balancedSkewPartition`: the three outcomes for a graph with an even
  prism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 10.6)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Let `G` be Berge such that there is no nondegenerate appearance of `K₄` in `G`. If `G` has an
even prism, then `G` is an even prism on nine vertices, or `G` admits a proper 2-join, or `G` admits
a balanced skew partition. This is statement 10.6 of Chudnovsky, Robertson, Seymour and Thomas
(2006). -/
theorem evenPrism_or_proper2Join_or_balancedSkewPartition [Finite V] (G : SimpleGraph V)
    (hG : IsBerge G) (hK4 : NoNondegenerateK4Appearance G)
    (heven : ∃ a b R, IsEvenPrism G a b R) :
    IsNineVertexEvenPrism G ∨ AdmitsProper2Join G ∨ AdmitsBalancedSkewPartition G := by
  obtain ⟨a, b, R, h⟩ := heven
  obtain ⟨S, A, B, h⟩ := h.exists_isMaximalHyperprism
  by_cases hbal : AdmitsBalancedSkewPartition G
  · exact Or.inr (Or.inr hbal)
  by_cases hjoin : AdmitsProper2Join G
  · exact Or.inr (Or.inl hjoin)
  obtain ⟨c, hc⟩ := HyperprismSetup.exists_isStripMap ⟨h, hG, hK4, hbal⟩
  choose P a b hP hall using fun i =>
    (hc.admitsProper2Join_or_exists_isRung h.toIsHyperprism i).resolve_left hjoin
  have hadj : ∀ ⦃i j⦄, i ≠ j → ∀ u ∈ {v | c v = i}, ∀ v ∈ {v | c v = j},
      (G.Adj u v ↔ (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) := fun i j hij u hu v hv =>
    hc.adj_iff h.toIsHyperprism fun he => hij (hu.symm.trans (he.trans hv))
  -- replacing one path by a rung of the hyperprism shows that the others have even length
  obtain ⟨R, a', b', hR⟩ := h.exists_rungs
  have hodd : ∀ i, Odd (P i).length := fun i => by
    obtain ⟨j, hj⟩ := exists_ne i
    have hRj : IsRung G {v | c v = j} A B (R j) (a' j) (b' j) :=
      ⟨(hR j).isPathFrom, fun hz => hc.eq_of_mem ((hR j).subset hz), (hR j).mem_a_iff,
        (hR j).mem_b_iff⟩
    have hpar :=
      (isPrism_of_isRung h.disjoint_ends hadj (isRung_update hP hRj)).even_length_iff hG i j
    simp only [Function.update_self, Function.update_of_ne hj.symm] at hpar
    rw [← Nat.not_even_iff_odd, hpar, Nat.not_even_iff_odd]
    exact h.odd_length hG (hR j)
  exact ((isPrism_of_isRung h.disjoint_ends hadj hP).isNineVertexEvenPrism_or_admitsProper2Join hodd
    fun v => ⟨c v, hall _ v rfl⟩).imp_right Or.inl

end PaperLib.PerfectGraph
