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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Anticomponent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Loose
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.NotLoose
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.PathPairs
import Mathlib.Tactic.TypeStar

/-!
# A partition into four sets

Let the vertices be split into nonempty sets `X, Y, L, R`, with no edges between `L` and `R` and `X`
complete to `Y`. Then `(L ∪ R, X ∪ Y)` is a skew partition. If some vertex of `X ∪ Y` misses `L` or
`R`, or some vertex of `L ∪ R` is complete to `X` or `Y`, then it is loose. If `(L, Y)` is balanced,
then a component of `L ∪ R` inside `L` and an anticomponent of `X ∪ Y` inside `Y` form neither a
path pair nor an antipath pair. In all three cases the graph admits a balanced skew partition.

## Main results

* `balancedSkewPartition_of_four_sets`: a balanced skew partition from four sets
* `balancedSkewPartition_of_cutset`: a balanced skew partition from a cutset

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 4.5)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Let `G` be Berge, and let `X, Y, L, R` be nonempty pairwise disjoint sets covering the vertices,
with no edges between `L` and `R` and with `X` complete to `Y`. Suppose some vertex of `X ∪ Y` is
anticomplete to `L` or to `R`, or some vertex of `L ∪ R` is complete to `X` or to `Y`, or `(L, Y)`
is balanced. Then `G` admits a balanced skew partition. This is statement 4.5 of Chudnovsky,
Robertson, Seymour and Thomas (2006). -/
theorem balancedSkewPartition_of_four_sets [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (X Y L R : Set V)
    (hcover : X ∪ Y ∪ L ∪ R = Set.univ)
    (hXL : Disjoint X L) (hXR : Disjoint X R)
    (hYL : Disjoint Y L) (hYR : Disjoint Y R) (hLR : Disjoint L R)
    (hXne : X.Nonempty) (hYne : Y.Nonempty) (hLne : L.Nonempty) (hRne : R.Nonempty)
    (hnoedge : G.IsAntiCompleteBetween L R) (hcomplete : G.IsCompleteBetween X Y)
    (h : (∃ v ∈ X ∪ Y, VertexAnticomplete G v L ∨ VertexAnticomplete G v R) ∨
         (∃ v ∈ L ∪ R, VertexComplete G v X ∨ VertexComplete G v Y) ∨
         IsBalanced G L Y) :
    AdmitsBalancedSkewPartition G := by
  have hAB : IsSkewPartition G (L ∪ R) (X ∪ Y) :=
    ⟨⟨by
      simp only [Set.disjoint_union_left, Set.disjoint_union_right]
      exact ⟨⟨hXL.symm, hXR.symm⟩, hYL.symm, hYR.symm⟩,
      codisjoint_iff.mpr ((Set.union_comm _ _).trans ((Set.union_assoc _ _ _).symm.trans hcover))⟩,
      not_connectedSet_of_anticomplete_split rfl hLne hRne hLR hnoedge,
      not_anticonnectedSet_union_of_complete hcomplete hXne hYne⟩
  by_cases hnl : IsLooseSkewPartition G (L ∪ R) (X ∪ Y)
  · exact balancedSkewPartition_of_loose hG hnl
  have hantiC := anticomplete_compl_of_complete hcomplete
  -- components of `L ∪ R` inside `L` and `R`, and anticomponents of `X ∪ Y` inside `X` and `Y`
  obtain ⟨L', hL', hL'L⟩ := exists_isComponent_subset_of_anticomplete hLne hnoedge
  obtain ⟨R', hR', hR'R⟩ := exists_isComponent_subset_of_anticomplete hRne hnoedge.symm
  obtain ⟨X', hX', hX'X⟩ := exists_isComponent_subset_of_anticomplete hXne hantiC
  obtain ⟨Y', hY', hY'Y⟩ := exists_isComponent_subset_of_anticomplete hYne hantiC.symm
  rw [Set.union_comm] at hR' hY'
  rcases h with ⟨v, hv, h | h⟩ | ⟨v, hv, h | h⟩ | hbal
  · obtain ⟨a, ha, hva⟩ := hAB.exists_adj_of_not_loose hnl hv hL'
    exact absurd hva (h a (hL'L ha))
  · obtain ⟨a, ha, hva⟩ := hAB.exists_adj_of_not_loose hnl hv hR'
    exact absurd hva (h a (hR'R ha))
  · exact absurd (h.mono hX'X) (hAB.not_vertexComplete_of_not_loose hnl hv hX')
  · exact absurd (h.mono hY'Y) (hAB.not_vertexComplete_of_not_loose hnl hv hY')
  rcases loose_or_balanced_or_pairs G hG _ _ hAB with (h | h) | h | h
  · exact absurd h hnl
  · exact ⟨_, _, h⟩
  · obtain ⟨-, -, -, p, u, v, hu, hv, huv, hp, hint, hodd⟩ := h L' Y' hL' hY'
    exact absurd hodd (hbal.1 u v p (hY'Y hu) (hY'Y hv) huv hp fun x hx => hL'L (hint x hx))
  · obtain ⟨-, -, -, q, u, v, hu, hv, huv, hq, hint, hodd⟩ := h L' Y' hL' hY'
    exact absurd hodd (hbal.2 u v q (hL'L hu) (hL'L hv) huv hq fun x hx => hY'Y (hint x hx))

/-- Let `G` be Berge, let `X` and `Y` be nonempty sets with `X` complete to `Y`, and let `F` be a
nonempty set disjoint from both such that every neighbour of `F` lies in `X ∪ Y ∪ F`. Suppose this
union is not the whole vertex set. Suppose also that some vertex of `X ∪ Y` is anticomplete to `F`,
or some vertex outside `X ∪ Y` is complete to `X` or to `Y`, or `(F, Y)` is balanced. Then `G`
admits a balanced skew partition. -/
theorem balancedSkewPartition_of_cutset [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {X Y F : Set V} (hX : X.Nonempty) (hY : Y.Nonempty) (hF : F.Nonempty) (hXF : Disjoint X F)
    (hYF : Disjoint Y F) (hout : ∃ v, v ∉ X ∪ Y ∪ F) (hXY : G.IsCompleteBetween X Y)
    (hnbr : ∀ f ∈ F, ∀ v, G.Adj f v → v ∈ X ∪ Y ∪ F)
    (h : (∃ v ∈ X ∪ Y, VertexAnticomplete G v F) ∨
      (∃ v ∉ X ∪ Y, VertexComplete G v X ∨ VertexComplete G v Y) ∨ IsBalanced G F Y) :
    AdmitsBalancedSkewPartition G := by
  refine balancedSkewPartition_of_four_sets G hG X Y F (X ∪ Y ∪ F)ᶜ (Set.union_compl_self _) hXF
    (Set.disjoint_left.mpr fun v hv hv' => hv' (Or.inl (Or.inl hv))) hYF
    (Set.disjoint_left.mpr fun v hv hv' => hv' (Or.inl (Or.inr hv)))
    (Set.disjoint_left.mpr fun v hv hv' => hv' (Or.inr hv)) hX hY hF hout
    (fun f hf v hv hadj => hv (hnbr f hf v hadj)) hXY
    (h.imp (fun ⟨v, hv, h⟩ => ⟨v, hv, Or.inl h⟩) (Or.imp_left fun ⟨v, hv, h⟩ => ⟨v, ?_, h⟩))
  by_cases hvF : v ∈ F
  · exact Or.inl hvF
  · exact Or.inr fun hv' => hv'.elim hv hvF

end PaperLib.PerfectGraph
