/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.MinimalWindow
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.WindowRemoved
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.MixedTrackParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackThroughEdgeParts
import Mathlib.Tactic.TypeStar

/-!
# Edges at the window ends are in `X`

This file applies the theorem on partitioned edge stars to the graph with a window removed. When the
two window ends lie on different sides of the bipartition, it shows that every edge at a window end
that is not in the window is in `X`.

## Main results

* `exhaustion_of_connectivity`: every edge at a window end outside the window is in `X`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*}

/-- Deleting two vertices after taking an induced graph gives the same connectivity condition. -/
private theorem connected_pair_induce {G : SimpleGraph W} {S : Set W} (u v : S)
    (h : ConnectedSet G (S \ {u.val, v.val})) :
    ConnectedSet (G.induce S) (({u, v} : Set S)ᶜ) := by
  intro a b
  have hmem : ∀ x : ↑(({u, v} : Set S)ᶜ), x.val.val ∈ S \ {u.val, v.val} := by
    intro x
    refine ⟨x.val.property, ?_⟩
    simpa only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff] using
        x.property
  have hrev : ∀ x : ↑(S \ {u.val, v.val}),
      (⟨x.val, x.property.1⟩ : S) ∈ ({u, v} : Set S)ᶜ := by
    intro x
    simpa only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Subtype.ext_iff] using x.property.2
  exact (h ⟨a.val.val, hmem a⟩ ⟨b.val.val, hmem b⟩).map
    ({ toFun := fun x => ⟨⟨x.val, x.property.1⟩, hrev x⟩
       map_rel' := fun h => h } :
      G.induce (S \ {u.val, v.val}) →g
        (G.induce S).induce (({u, v} : Set S)ᶜ))

/-- No track in the outside graph has marked first and last edges at `a, b` and unmarked second
edge at `a` when `a` and `b` have different biparity. -/
private theorem not_exists_first_second_last_outside {H : SimpleGraph W}
    {X : Set (Sym2 W)} {C : List W} (hnotrack : NoEvenTrackBetweenEdges H X) {a b : trackExterior C}
    (hdiff : DifferentBiparity H a.val b.val)
    (hout : X \ trackEdges C ⊆ H.incidenceSet a.val ∪ H.incidenceSet b.val) :
    ¬ ∃ (q : List (trackExterior C)) (_hlen : 3 ≤ q.length),
      IsTrackList (outsideGraph H C) q ∧
      Sym2.map (Subtype.val : trackExterior C → W) s(q[0], q[1]) ∈ markedEdgesOffTrack H X C a.val ∧
      Sym2.map (Subtype.val : trackExterior C → W) s(q[1], q[2]) ∈ unmarkedEdgesOffTrack H X C
          a.val ∧
      q.getLast? = some b ∧
      Sym2.map (Subtype.val : trackExterior C → W) s(q[q.length - 2], q[q.length - 1]) ∈
          markedEdgesOffTrack H X C b.val := by
  classical
  rintro ⟨q, hlen, hq, hf, hs, hl, he⟩
  obtain ⟨hqt, havoid⟩ := lift_track hq
  apply no_first_second_last_track hnotrack hdiff hout (by simpa using hlen) hqt havoid
  · simpa only [List.getElem_map, Sym2.map_mk] using hf
  · simpa only [List.getElem_map, Sym2.map_mk] using hs
  · rw [List.getLast?_map, hl]
    rfl
  · simpa only [List.length_map, List.getElem_map, Sym2.map_mk] using he

/-- Suppose the ends of the window `C` lie on different sides of the bipartition, every edge of `X`
outside `C` is at an end of `C`, and both ends have an edge of `X` outside `C`. Given the two
connectivity facts for the graph with `C` removed, every edge at an end of `C` that is not in `C` is
in `X`. -/
theorem exhaustion_of_connectivity [Finite W] (H : SimpleGraph W) (hbip : H.IsBipartite)
    (hc3 : CyclicallyThreeConnected H) (X : Set (Sym2 W))
    (hnotrack : NoEvenTrackBetweenEdges H X) {B : List W} (hB : IsBranch H B) {i j : ℕ}
    (hij : i < j) (hj : j < B.length)
    (hA₁ : (markedEdgesOffTrack H X ((B.drop i).take (j - i + 1)) B[i]).Nonempty)
    (hA₂ : (markedEdgesOffTrack H X ((B.drop i).take (j - i + 1)) B[j]).Nonempty)
    (houtside : X \ trackEdges ((B.drop i).take (j - i + 1)) ⊆
      H.incidenceSet B[i] ∪ H.incidenceSet B[j])
    (hdiff : DifferentBiparity H B[i] B[j])
    (hconn : ConnectedSet (H.deleteEdges (trackEdges ((B.drop i).take (j - i + 1))))
      (trackExterior ((B.drop i).take (j - i + 1)) \ {B[i], B[j]}))
    (hAconn : ∀ e ∈ markedEdgesOffTrack H X ((B.drop i).take (j - i + 1)) B[i] ∪
        markedEdgesOffTrack H X
        ((B.drop i).take (j - i + 1)) B[j],
      ∀ u v : W, e = s(u, v) →
        ConnectedSet (H.deleteEdges (trackEdges ((B.drop i).take (j - i + 1))))
          (trackExterior ((B.drop i).take (j - i + 1)) \ {u, v})) :
    unmarkedEdgesOffTrack H X ((B.drop i).take (j - i + 1)) B[i] ∪ unmarkedEdgesOffTrack H X
        ((B.drop i).take (j - i + 1)) B[j] = ∅ := by
  classical
  let C := (B.drop i).take (j - i + 1)
  have hC : IsTrackFrom H C B[i] B[j] := isTrackFrom_slice hB.1 hj (by omega)
  let u : trackExterior C := ⟨B[i], (ends_outside hC).1⟩
  let v : trackExterior C := ⟨B[j], (ends_outside hC).2⟩
  let A₁ : Set (Sym2 (trackExterior C)) :=
      Sym2.map (Subtype.val : trackExterior C → W) ⁻¹' markedEdgesOffTrack
      H X C u.val
  let A₂ : Set (Sym2 (trackExterior C)) :=
      Sym2.map (Subtype.val : trackExterior C → W) ⁻¹' markedEdgesOffTrack
      H X C v.val
  let B₁ : Set (Sym2 (trackExterior C)) := Sym2.map (Subtype.val : trackExterior C → W) ⁻¹'
      unmarkedEdgesOffTrack H X C u.val
  let B₂ : Set (Sym2 (trackExterior C)) := Sym2.map (Subtype.val : trackExterior C → W) ⁻¹'
      unmarkedEdgesOffTrack H X C v.val
  have hpart : ∀ c : trackExterior C,
      (Sym2.map (Subtype.val : trackExterior C → W) ⁻¹' markedEdgesOffTrack H X C c.val) ∪
        (Sym2.map (Subtype.val : trackExterior C → W) ⁻¹' unmarkedEdgesOffTrack H X C c.val) =
            (outsideGraph H C).incidenceSet c := by
    intro c
    ext e
    rw [incident_lift_iff]
    simp only [Set.mem_union, Set.mem_preimage, markedEdgesOffTrack, unmarkedEdgesOffTrack,
      Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have hdisjoint : ∀ c : trackExterior C,
      Disjoint (Sym2.map (Subtype.val : trackExterior C → W) ⁻¹' markedEdgesOffTrack H X C c.val)
        (Sym2.map (Subtype.val : trackExterior C → W) ⁻¹' unmarkedEdgesOffTrack H X C c.val) := by
    intro c
    exact Set.disjoint_left.mpr (fun _ ha hb => hb.1.2 ha.1.2)
  have hAlift : ∀ c : trackExterior C, (markedEdgesOffTrack H X C c.val).Nonempty →
      (Sym2.map (Subtype.val : trackExterior C → W) ⁻¹' markedEdgesOffTrack H X C
          c.val).Nonempty := by
    rintro c ⟨e, he⟩
    obtain ⟨⟨⟨heE, _⟩, _⟩, heC⟩ := id he
    obtain ⟨e', he'⟩ := lift_edge (outside_edge_ends hB hij hj heE heC)
    exact ⟨e', by rw [Set.mem_preimage, he']; exact he⟩
  have huA : A₁.Nonempty := hAlift u hA₁
  have hvA : A₂.Nonempty := hAlift v hA₂
  have hnadj : ¬ (outsideGraph H C).Adj u v := by
    intro h
    have h' := SimpleGraph.deleteEdges_adj.mp h
    exact h'.2 (end_edge_in_window hc3 hB hij hj h'.1)
  obtain ⟨col⟩ := exists_boolColoring_of_isBipartite hbip
  let col' : (outsideGraph H C).Coloring Bool :=
    { toFun := fun x => col x.val
      map_rel' := fun h => col.valid (SimpleGraph.deleteEdges_adj.mp h).1 }
  have hcols : col' u ≠ col' v := by
    intro h
    have heven := (even_pathLength_iff col hC).2 h
    exact (Nat.not_even_iff_odd.mpr (hdiff C hC)) heven
  have hnocover := no_common_end col' hnadj hcols huA hvA
    (fun _ h => (incident_lift_iff u _).2 ⟨h.1.1, h.2⟩)
    (fun _ h => (incident_lift_iff v _).2 ⟨h.1.1, h.2⟩)
  have hconn' : ConnectedSet (outsideGraph H C) (({u, v} : Set (trackExterior C))ᶜ) :=
    connected_pair_induce u v hconn
  have hAconn' : ∀ e ∈ A₁ ∪ A₂, ∀ a b : trackExterior C, e = s(a, b) →
      ConnectedSet (outsideGraph H C) (({a, b} : Set (trackExterior C))ᶜ) := by
    intro e he a b hab
    apply connected_pair_induce
    apply hAconn (Sym2.map (Subtype.val : trackExterior C → W) e)
    · exact he
    · rw [hab]
      rfl
  have hdiffrev : DifferentBiparity H v.val u.val := by
    intro q hq
    simpa only [pathLength, List.length_reverse] using hdiff q.reverse (isTrackFrom_reverse hq)
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro e he
  have heE : e ∈ H.edgeSet ∧ e ∉ trackEdges C := by
    rcases he with ⟨⟨⟨heE, _⟩, _⟩, heC⟩ | ⟨⟨⟨heE, _⟩, _⟩, heC⟩ <;> exact ⟨heE, heC⟩
  obtain ⟨e', he'⟩ := lift_edge (outside_edge_ends hB hij hj heE.1 heE.2)
  have hBne : B₁.Nonempty ∨ B₂.Nonempty := by
    rcases he with he | he
    · exact Or.inl ⟨e', by rw [Set.mem_preimage, he']; exact he⟩
    · exact Or.inr ⟨e', by rw [Set.mem_preimage, he']; exact he⟩
  rcases exists_track_through_edge_parts (outsideGraph H C) u v hnadj hconn'
      A₁ B₁ A₂ B₂ (hpart u) (hdisjoint u) (hpart v) (hdisjoint v)
      huA hvA hBne hAconn' hnocover with h | h
  · exact not_exists_first_second_last_outside hnotrack hdiff houtside h
  · exact not_exists_first_second_last_outside hnotrack hdiffrev
      (by simpa only [Set.union_comm] using houtside) h

end PaperLib.PerfectGraph
