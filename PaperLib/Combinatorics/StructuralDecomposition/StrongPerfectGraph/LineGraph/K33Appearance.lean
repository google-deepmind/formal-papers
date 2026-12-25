/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Enlargement.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Generalized.LineGraphOrDecomposition
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.K33
import Mathlib.Tactic.TypeStar

/-!
# Induced line graphs of `K₃,₃`

If a Berge graph contains the line graph of `K₃,₃` as an induced subgraph, then it is that line
graph, or it or its complement contains a nondegenerate appearance of `K₄`, or it admits a balanced
skew partition.

## Main results

* `k33_lineGraph_or_k4_appearance_or_balancedSkewPartition`: the outcomes for an induced line graph
  of `K₃,₃`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 5.2)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- If `G` contains no nondegenerate appearance of `K₄`, then no enlargement of a graph isomorphic
to `K₃,₃` appears in `G`. Such an enlargement could only appear through a copy of `K₃,₃`, which has
too few edges. -/
private theorem no_k33_enlargement_of_no_k4_appearance {U : Type*} [Finite U] {J : SimpleGraph U}
    (e : completeBipartiteGraph (Fin 3) (Fin 3) ≃g J) (G : SimpleGraph V)
    (hno : NoNondegenerateK4Appearance G) :
    ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧ Appears G J' := by
  rintro ⟨m, J', henl, n, H, K, happ⟩
  obtain ⟨eH⟩ := henl.nonempty_iso_k33 (e.isVertexConnected_iff.mpr k33_three_connected) hno happ
  have hle := happ.isBipartiteSubdivision.1.edgeSet_ncard_le
  rw [Set.ncard_congr' (SimpleGraph.Iso.mapEdgeSet (eH.trans e))] at hle
  exact henl.ncard_edgeSet_lt.not_ge hle

/-- Let `G` be Berge and contain the line graph of `K₃,₃` as an induced subgraph. Then `G` is
isomorphic to that line graph, or `G` or its complement contains a nondegenerate appearance of `K₄`,
or `G` admits a balanced skew partition. This is statement 5.2 of Chudnovsky, Robertson, Seymour and
Thomas (2006). -/
theorem k33_lineGraph_or_k4_appearance_or_balancedSkewPartition [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G) (K : Set V)
    (hK : Nonempty ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ≃g G.induce K)) :
    Nonempty (G ≃g (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph) ∨
    (∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V),
      (IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∨
        IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K') ∧
      NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H) ∨
    AdmitsBalancedSkewPartition G := by
  refine or_iff_not_imp_right.mpr fun h => ?_
  rw [not_or] at h
  obtain ⟨hno, hnoskew⟩ := h
  -- a copy of `K₃,₃` on a type `Fin n`
  let J := SimpleGraph.map (Finite.equivFin (Fin 3 ⊕ Fin 3)).toEmbedding
    (completeBipartiteGraph (Fin 3) (Fin 3))
  let e : completeBipartiteGraph (Fin 3) (Fin 3) ≃g J := SimpleGraph.Iso.map _ _
  have happ : IsAppearance G J J K :=
    ⟨⟨isSubdivision_self J, SimpleGraph.Colorable.of_hom e.symm.toHom
      (SimpleGraph.IsBipartite.completeBipartiteGraph _ _)⟩, ⟨e.lineGraph.symm.trans hK.some⟩⟩
  rcases lineGraph_or_proper2Join_or_balancedSkewPartition G hG J
    (e.isVertexConnected_iff.mpr k33_three_connected)
    (fun ⟨m, J', henl, n, H, K', happ', _⟩ => no_k33_enlargement_of_no_k4_appearance e G
      (fun ⟨n, H, K', h, hnd⟩ => hno ⟨n, H, K', Or.inl h, hnd⟩) ⟨m, J', henl, n, H, K', happ'⟩)
    _ J K happ (fun _ => ⟨⟨e.symm⟩, ⟨e.symm⟩, no_k33_enlargement_of_no_k4_appearance e Gᶜ
      fun ⟨n, H, K', h, hnd⟩ => hno ⟨n, H, K', Or.inr h, hnd⟩⟩) with hG' | ⟨hne, -⟩ | hskew
  · exact hG'.map fun eG => eG.trans e.lineGraph.symm
  · exact absurd ⟨e.symm⟩ hne
  · exact absurd hskew hnoskew

end PaperLib.PerfectGraph
