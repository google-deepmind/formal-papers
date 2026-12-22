/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar

/-!
# The four short tracks of a degenerate subdivision

In a subdivision of `K₄`, an edge between two branch-vertices is a whole track. So in a degenerate
subdivision the four tracks along the four-cycle are single edges. This file proves these facts,
which identify which of the six tracks are short when a degenerate subdivision has been built from
given tracks.

## Main results

* `short_track_of_mem_trackEdges`: an edge between branch-vertices on a track is a whole track
* `adj_branch_forces_short_track`: an edge between branch-vertices is a whole track

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {X : Type*}

/-- Let four branch-vertices and six tracks form a subdivision of `K₄`. If the edge between the
branch-vertices `ι p` and `ι q` lies on some track, then the track joining `ι p` and `ι q` has
exactly two vertices. -/
theorem short_track_of_mem_trackEdges {D : SimpleGraph X}
    {ι : Fin 4 → X} {T : Fin 4 → Fin 4 → List X}
    (hι : Function.Injective ι)
    (htrack : ∀ u v : Fin 4, u ≠ v → IsTrackFrom D (T u v) (ι u) (ι v))
    (hrev : ∀ u v : Fin 4, u ≠ v → T v u = (T u v).reverse)
    (hnew : ∀ u v : Fin 4, u ≠ v → ∀ w ∈ interior (T u v), w ∉ Set.range ι)
    {p q u v : Fin 4} (huv : u ≠ v) (hmem : s(ι p, ι q) ∈ trackEdges (T u v)) :
    (T p q).length = 2 := by
  obtain ⟨i, hi, heq⟩ := hmem
  have hrng : (T u v)[i]'(by omega) ∈ Set.range ι ∧ (T u v)[i + 1]'hi ∈ Set.range ι := by
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨p, h1⟩, ⟨q, h2⟩⟩
    · exact ⟨⟨q, h2⟩, ⟨p, h1⟩⟩
  have hlen2 : (T u v).length = 2 :=
    track_edge_len_two (T u v) i hi (fun hc => hnew u v huv _ hc hrng.1)
      (fun hc => hnew u v huv _ hc hrng.2)
  have hieq : i = 0 := by omega
  have hA : (T u v)[i]'(by omega) = ι u :=
    (getElem_eq_of_index_eq (T u v) hieq (by omega) (by omega)).trans
      (track_head (htrack u v huv) (by omega))
  have hB : (T u v)[i + 1]'hi = ι v :=
    (getElem_eq_of_index_eq (T u v) (show i + 1 = 1 from by omega) hi (by omega)).trans
      (track_last (htrack u v huv) hlen2)
  have heq2 : s(ι p, ι q) = s(ι u, ι v) := by rw [heq, hA, hB]
  rcases Sym2.eq_iff.mp heq2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨rfl, rfl⟩ : p = u ∧ q = v := ⟨hι h1, hι h2⟩
    exact hlen2
  · obtain ⟨rfl, rfl⟩ : p = v ∧ q = u := ⟨hι h1, hι h2⟩
    rw [hrev q p huv, List.length_reverse]
    exact hlen2

/-- In a subdivision of `K₄`, an edge between two branch-vertices `ι p` and `ι q` is a whole
track: the track `T p q` joining them has exactly two vertices. -/
theorem adj_branch_forces_short_track {D : SimpleGraph X}
    {ι : Fin 4 → X} {T : Fin 4 → Fin 4 → List X}
    (hι : Function.Injective ι)
    (htrack : ∀ u v : Fin 4, (⊤ : SimpleGraph (Fin 4)).Adj u v →
      IsTrackFrom D (T u v) (ι u) (ι v))
    (hrev : ∀ u v : Fin 4, (⊤ : SimpleGraph (Fin 4)).Adj u v → T v u = (T u v).reverse)
    (hnew : ∀ u v : Fin 4, (⊤ : SimpleGraph (Fin 4)).Adj u v →
      ∀ w ∈ interior (T u v), w ∉ Set.range ι)
    (hedges : D.edgeSet =
      ⋃ (u : Fin 4) (v : Fin 4) (_ : (⊤ : SimpleGraph (Fin 4)).Adj u v), trackEdges (T u v))
    {p q : Fin 4} (hadj : D.Adj (ι p) (ι q)) :
    (T p q).length = 2 := by
  have hmem : s(ι p, ι q) ∈ D.edgeSet := hadj
  rw [hedges] at hmem
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨u, v, huv, hmem⟩ := hmem
  -- adjacency in `⊤` is inequality, so `short_track_of_mem_trackEdges` applies
  exact short_track_of_mem_trackEdges hι htrack hrev hnew huv hmem

end PaperLib.PerfectGraph
