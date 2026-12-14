/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.AttachmentOutcome
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.Model.Dictionary
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.Model.LineGraphIso
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.Model.Reindex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.Model.Subdivision
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.Model.Transport
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.OddLengths
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The appearance carried by a knot with short antipaths

Let a knot in a Berge graph have antipaths of length one. This file builds the degenerate appearance
of `K₄` carried by its vertex set, together with its dictionary. By the result on knots in Berge
graphs, both paths have odd length, so each has an even number of vertices. The model knot with
these numbers of vertices is the line graph of the host graph, which is a bipartite subdivision of
`K₄`. The labelling map carries the model onto the knot, and the appearance is moved along it and
then onto a graph on `Fin n`.

## Main results

* `knotAppearanceData_of_short_antipaths`: the appearance and its dictionary

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph
open PaperLib.SimpleGraph (IsBerge)

/-- Here all vertices and adjacencies are fixed by the two numbers `m,n`. The graph `H`
consists of disjoint chains with `m,n` edges, joined by all four edges between their ends.
The even chain lengths give a bipartite graph. The four cross edges form the degenerate
four-cycle, and the chain edges give `knotLeftPath` and `knotRightPath` in the line graph. -/
private theorem canonical_appearance_gap (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hem : Even m) (hen : Even n) :
    KnotAppearanceData (knotGraph m n) (knotLeftPath m n) (knotRightPath m n)
      (.inl ⟨0, by omega⟩) (.inl ⟨m - 1, by omega⟩)
      (.inr (.inl ⟨0, by omega⟩)) (.inr (.inl ⟨n - 1, by omega⟩))
      (knotCross 0) (knotCross 2) (knotCross 1) (knotCross 3) Set.univ := by
  have hmm : 0 < m := by omega
  have hnn : 0 < n := by omega
  refine knotAppearanceData_of_dictionary (knotLineGraphIso hm hn) (knotLeftPath m n)
      (knotRightPath m n)
    (.inl ⟨0, by omega⟩) (.inl ⟨m - 1, by omega⟩)
    (.inr (.inl ⟨0, by omega⟩)) (.inr (.inl ⟨n - 1, by omega⟩))
    (knotCross 0) (knotCross 2) (knotCross 1) (knotCross 3)
    (knotC₁ m n) (knotC₂ m n) (knotC₃ m n) (knotC₄ m n)
    (fun c => {u : KnotVertex m n | knotEdgeOf m n u ∈ incidentEdges (knotHost m n) c})
    ⟨knotHost_isSubdivision hm hn, knotHost_isBipartite hem hen⟩ (knotHost_degenerate hm hn)
    (fun c => (knotLineGraphIso_image_eq hm hn _).symm) (knotCorners_nodup hm hn)
    (by simp [knotC₁, knotC₂]) (by simp [knotC₂, knotC₃, Fin.val_last]) (by
        simp [knotC₃, knotC₄, Fin.val_last])
    (by simp [knotC₄, knotC₁, Fin.val_last]) (branchVertices_knotHost hm hn)
    ⟨knotEdgeOf_mem_edgeSet (knotCross 0), knotLineGraphIso_knotEdgeOf hm hn (knotCross
        0) _⟩ ?_
    ⟨knotEdgeOf_mem_edgeSet (knotCross 2), knotLineGraphIso_knotEdgeOf hm hn (knotCross
        2) _⟩ ?_
    ?_ ?_ ?_ ?_ ?_ ?_
  · -- the edge `c₂c₃` is `y₂ = cross 3`
    have hmem : s(knotC₂ m n, knotC₃ m n) ∈ (knotHost m n).edgeSet := by
      simp [knotC₂, knotC₃, Fin.val_last]
    refine ⟨hmem, ?_⟩
    have hswap : (⟨s(knotC₂ m n, knotC₃ m n), hmem⟩ : (knotHost m n).edgeSet)
        = ⟨knotEdgeOf m n (knotCross 3), knotEdgeOf_mem_edgeSet (knotCross 3)⟩ :=
      Subtype.ext (Sym2.eq_swap)
    rw [hswap, knotLineGraphIso_knotEdgeOf hm hn (knotCross 3)]
  · -- the edge `c₄c₁` is `x₂ = cross 1`
    have hmem : s(knotC₄ m n, knotC₁ m n) ∈ (knotHost m n).edgeSet := by
      simp [knotC₄, knotC₁, Fin.val_last]
    refine ⟨hmem, ?_⟩
    have hswap : (⟨s(knotC₄ m n, knotC₁ m n), hmem⟩ : (knotHost m n).edgeSet)
        = ⟨knotEdgeOf m n (knotCross 1), knotEdgeOf_mem_edgeSet (knotCross 1)⟩ :=
      Subtype.ext (Sym2.eq_swap)
    rw [hswap, knotLineGraphIso_knotEdgeOf hm hn (knotCross 1)]
  · ext u
    simp only [Set.mem_ofPred_eq, knotEdgeOf_mem_incidentEdges_iff, knotC₁_mem_knotEdgeOf
        hm,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · ext u
    simp only [Set.mem_ofPred_eq, knotEdgeOf_mem_incidentEdges_iff, knotC₂_mem_knotEdgeOf
        hn,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · ext u
    simp only [Set.mem_ofPred_eq, knotEdgeOf_mem_incidentEdges_iff, knotC₃_mem_knotEdgeOf
        hm,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · ext u
    simp only [Set.mem_ofPred_eq, knotEdgeOf_mem_incidentEdges_iff, knotC₄_mem_knotEdgeOf
        hn,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · refine ⟨knotChainA m n, knotChainA_isBranch hm hn, knotChainA_isTrackFrom, ?_⟩
    rw [knotLineGraphIso_image_eq hm hn]
    ext u
    simp only [Set.mem_ofPred_eq, knotEdgeOf_mem_trackEdges_knotChainA hm hn, knotLeftPath,
      List.mem_ofFn]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩
  · refine ⟨knotChainB m n, knotChainB_isBranch hm hn, knotChainB_isTrackFrom, ?_⟩
    rw [knotLineGraphIso_image_eq hm hn]
    ext u
    simp only [Set.mem_ofPred_eq, knotEdgeOf_mem_trackEdges_knotChainB hm hn, knotRightPath,
      List.mem_ofFn]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩

/-- Let `G` be Berge, and let a knot have antipaths of length one, with vertex set `K`. Then
`KnotAppearanceData` holds: `K` carries a degenerate appearance of `K₄` whose corners carry the
triangles `{x₁, x₂, a₁}`, `{x₁, y₂, a₂}`, `{y₁, y₂, b₁}` and `{y₁, x₂, b₂}`, and two of whose
branches carry `P₁` and `P₂`. -/
theorem knotAppearanceData_of_short_antipaths {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (P₁ P₂ Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (hlen₁ : pathLength Q₁ = 1) (hlen₂ : pathLength Q₂ = 1) :
    KnotAppearanceData G P₁ P₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ K := by
  classical
  obtain ⟨ho₁, ho₂, _, _⟩ := (odd_and_short_of_isKnot G hG P₁ P₂ Q₁ Q₂
      hknot).1
  have hp₁ : 0 < P₁.length := List.length_pos_of_ne_nil hP₁.1.1
  have hp₂ : 0 < P₂.length := List.length_pos_of_ne_nil hP₂.1.1
  have hl₁ : 2 ≤ P₁.length := by obtain ⟨k, hk⟩ := ho₁; unfold pathLength at hk; omega
  have hl₂ : 2 ≤ P₂.length := by obtain ⟨k, hk⟩ := ho₂; unfold pathLength at hk; omega
  have he₁ : Even P₁.length := by
    obtain ⟨k, hk⟩ := ho₁
    exact ⟨k + 1, by unfold pathLength at hk; omega⟩
  have he₂ : Even P₂.length := by
    obtain ⟨k, hk⟩ := ho₂
    exact ⟨k + 1, by unfold pathLength at hk; omega⟩
  obtain ⟨hi, hcover, ha⟩ := knotLabel_spec G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂
    hknot hP₁ hP₂ hQ₁ hQ₂ hlen₁ hlen₂ K hK
  have h := knotAppearanceData_map (knotGraph P₁.length P₂.length) G
    (knotLabel P₁ P₂ x₁ x₂ y₁ y₂) hi ha K hcover _ _ _ _ _ _ _ _ _ _
    (canonical_appearance_gap P₁.length P₂.length hl₁ hl₂ he₁ he₂)
  simpa only [knotLeftPath_map_knotLabel, knotRightPath_map_knotLabel, knotLabel, knotCross,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons,
    getElem_zero_of_head? hP₁.2.1 hp₁,
    getElem_last_of_getLast? hP₁.2.2 hp₁,
    getElem_zero_of_head? hP₂.2.1 hp₂,
    getElem_last_of_getLast? hP₂.2.2 hp₂] using h

end PaperLib.PerfectGraph
