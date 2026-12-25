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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.CompletePairOutside
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.CompleteRange
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.ConnectedSet.Combined
import Mathlib.Tactic.TypeStar

/-!
# Pseudowheels give balanced skew partitions

This file proves that a graph of the class `F₇` that contains a pseudowheel admits a balanced skew
partition. Suppose it does not. Take an optimal pseudowheel `(X, Y, P)`, where `P` runs from `p₁`,
and let `Z` be the set of all `Y`-complete vertices. Since there is no balanced skew partition, the
set of vertices outside `Y ∪ Z` is connected, and every vertex of `Z` has a neighbour in it.

Let the `Y`-complete vertices of `P` other than `p₁` be between the positions `i` and `j`. The
vertices `p₁` and `P[j]` are in `Z`, so there is a path between them whose internal vertices are
outside `Y ∪ Z`. Take a shortest piece of it that joins a vertex of `P` before position `i` to a
vertex of `P` after position `i`. Its internal vertices are not on `P`, so they form an attaching
set. This set has a covering subpath, but it has neighbours on both sides of the `Y`-complete vertex
at position `i`. This is a contradiction.

## Main results

* `balancedSkewPartition_of_pseudowheel`: a pseudowheel gives a balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 18.7)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {X Y : Set V} {P : List V} {p₁ pₙ : V}

/-- If `G` contains a pseudowheel, then it contains an optimal one. -/
private theorem IsPseudowheel.exists_optimalPseudowheel (h : IsPseudowheel G X Y P p₁ pₙ) :
    ∃ (X' Y' : Set V) (P' : List V) (q₁ qₙ : V), OptimalPseudowheel G X' Y' P' q₁ qₙ := by
  obtain ⟨⟨X₀, Y₀, P₀, q₁, qₙ⟩, h₀, hmin⟩ := exists_min_nat
    (fun (A, B, Q, r₁, rₙ) => IsPseudowheel G A B Q r₁ rₙ)
    (fun (_, B, Q, _, _) => {v : V | v ∈ Q ∧ VertexComplete G v B}.ncard) ⟨(X, Y, P, p₁, pₙ), h⟩
  -- A larger second set has at most as many complete vertices on the path.
  obtain ⟨Y₁, hY, h₁, hmax⟩ := Finite.exists_le_maximal
    (p := fun Y' => IsPseudowheel G X₀ Y' P₀ q₁ qₙ) h₀
  have hsub : {v | v ∈ P₀ ∧ VertexComplete G v Y₁} ⊆ {v | v ∈ P₀ ∧ VertexComplete G v Y₀} :=
    fun v hv => ⟨hv.1, fun y hy => hv.2 y (hY hy)⟩
  exact ⟨X₀, Y₁, P₀, q₁, qₙ, h₁,
    fun X' Y' P' r₁ rₙ h' => (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (hmin (X', Y', P', r₁, rₙ) h'), fun Y' h' hss => hss.2 (hmax h' hss.1)⟩

/-- Let `G` be in `F₇`. If `G` contains a pseudowheel, then `G` admits a balanced skew partition.
This is statement 18.7 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem balancedSkewPartition_of_pseudowheel (hG : InF7 G) (hpw : IsPseudowheel G X Y P p₁ pₙ) :
    AdmitsBalancedSkewPartition G := by
  by_contra hno
  obtain ⟨X, Y, P, p₁, pₙ, h⟩ := hpw.exists_optimalPseudowheel
  obtain ⟨i, j, hr⟩ := h.exists_isCompleteRange hG
  have hP := h.isPathList
  have hi2 := hr.two_le
  have hij := hr.add_three_le
  have hn := hr.succ_lt_length
  have hiY := hr.vertexComplete_left
  have hjY := hr.vertexComplete_right
  have hP0 := h.isPathFrom.getElem_zero
  -- The vertices outside `Y ∪ Z` form a connected set, and every vertex of `Z` has a neighbour
  -- there.
  obtain ⟨hconn, hnbr⟩ := (connectedSet_outside_complete_pair G hG.toInF6 hno
    {v | VertexComplete G v Y} Y ⟨p₁, h.vertexComplete_first⟩ h.right_nonempty
    fun _ hv => hv).2 fun huniv => by
      have hmem : pₙ ∈ {v | VertexComplete G v Y} ∪ Y := huniv ▸ Set.mem_univ pₙ
      exact hmem.elim h.not_vertexComplete_last (h.notMem pₙ h.last_mem).2
  have hnbr := hnbr ⟨P[i], hiY, P[j], hjY, hP.ne_of_ne_index _ _ (by omega)⟩
  obtain ⟨W, hW, hWint⟩ := hconn.exists_path_interior_in (hnbr p₁ h.vertexComplete_first)
    (hnbr P[j] hjY)
  -- Take a shortest piece of the path that crosses position `i`.
  obtain ⟨a, b, hab, hb, ⟨r, hr', hri, hra⟩, ⟨s, hs, his, hsb⟩, hclean⟩ :=
    exists_slice_between hW.head?_eq hW.getLast?_eq
      (A := {v | ∃ (t : ℕ) (ht : t < P.length), t < i ∧ P[t] = v})
      (B := {v | ∃ (t : ℕ) (ht : t < P.length), i < t ∧ P[t] = v})
      ⟨0, by omega, by omega, hP0⟩ ⟨j, by omega, by omega, rfl⟩
      (Set.disjoint_left.mpr fun v ⟨t, ht, hti, he⟩ ⟨r, hr, hir, he'⟩ =>
        hP.ne_of_ne_index ht hr (by omega) (he.trans he'.symm))
  have hS := hW.isPathList.isPathFrom_slice hab.le hb
  rw [← hra, ← hsb] at hS
  have h3 := hS.three_le_length_of_not_adj (hP.ne_of_ne_index hr' hs (by omega))
    (hP.not_adj_of_gap hr' hs (by omega) (by omega))
  have hout : ∀ u ∈ interior ((W.drop a).take (b - a + 1)),
      ¬ VertexComplete G u Y ∧ u ∉ Y := fun u hu => by
    obtain ⟨t, ht, hat, htb, rfl⟩ := (mem_interior_slice_iff W hab.le hb).mp hu
    have := hWint _ (getElem_mem_interior (k := t) (by omega) (by omega))
    exact ⟨fun hY => this (Or.inl hY), fun hY => this (Or.inr hY)⟩
  have hcov := h.hasCoveringSubpath hG (F := {u | u ∈ interior ((W.drop a).take (b - a + 1))})
    { notMem_sets := fun u hu => ⟨fun hX => (hout u hu).1 (h.isCompleteBetween hX), (hout u hu).2⟩
      notMem_path := fun u hu huP => by
        obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem huP
        rcases lt_trichotomy t i with hlt | rfl | hgt
        · exact (hclean _ hu).1 ⟨t, ht, hlt, rfl⟩
        · exact (hout _ hu).1 hiY
        · exact (hclean _ hu).2 ⟨t, ht, hgt, rfl⟩
      connectedSet := hS.isPathList.connectedSet_interior
      not_vertexComplete := fun u hu => (hout u hu).1 }
  obtain ⟨u, hu, hru⟩ := hS.exists_interior_adj_head h3
  obtain ⟨w, hw, hsw⟩ := hS.exists_interior_adj_last h3
  exact his.not_ge (hcov.le_of_lt ⟨_, hiY⟩ hri hu ⟨hr', hru.symm⟩ hw ⟨hs, hsw.symm⟩)

end PaperLib.PerfectGraph
