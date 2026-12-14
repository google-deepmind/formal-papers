/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The graph with a branch deleted

The graph obtained from `H` by deleting the edges and internal vertices of a branch is
`deleteEdgesInduce H E S`, where `E` is the set of edges of the branch and `S` is the set of
vertices that are not internal to it. This file passes connected sets, incident edges and tracks
between that graph and `H`.

## Main definitions

* `deleteEdgesInduce`: `H` with the edges in `E` and the vertices outside `S` deleted

## Main results

* `connectedSet_deleteEdgesInduce`: connected sets that survive the deletion stay connected
* `isTrackList_map_val_of_deleteEdgesInduce`: tracks of the smaller graph are tracks of `H`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*}

/-- The graph obtained from `H` by deleting the edges in `E` and the vertices outside `S`. -/
abbrev deleteEdgesInduce (H : SimpleGraph W) (E : Set (Sym2 W)) (S : Set W) : SimpleGraph ↥S :=
  (H.deleteEdges E).induce S

variable {H : SimpleGraph W} {E : Set (Sym2 W)} {S : Set W}

/-- Two vertices are adjacent in the smaller graph exactly when they are adjacent in `H` and their
edge is not in `E`. -/
theorem deleteEdgesInduce_adj {x y : ↥S} :
    (deleteEdgesInduce H E S).Adj x y ↔ H.Adj (x : W) (y : W) ∧ s((x : W), (y : W)) ∉ E := by
  simp [deleteEdgesInduce, SimpleGraph.deleteEdges_adj]

/-! ## Connected sets -/

/-- A connected set of `H` whose vertices all survive, with no deleted edge between two of its
vertices, is a connected set of the smaller graph. -/
theorem connectedSet_deleteEdgesInduce {T : Set ↥S} {Y : Set W}
    (hYT : ∀ x : W, x ∈ Y ↔ ∃ hx : x ∈ S, (⟨x, hx⟩ : ↥S) ∈ T)
    (hE : ∀ x ∈ Y, ∀ y ∈ Y, s(x, y) ∉ E)
    (hconn : ConnectedSet H Y) :
    ConnectedSet (deleteEdgesInduce H E S) T := by
  classical
  intro u v
  set GB := (deleteEdgesInduce H E S).induce T with hGB
  have hmemY : ∀ w : ↥T, ((w : ↥S) : W) ∈ Y := fun w => (hYT _).mpr ⟨(w : ↥S).2, w.2⟩
  let f : ↥Y → ↥T := fun x =>
    ⟨⟨(x : W), ((hYT (x : W)).mp x.2).choose⟩, ((hYT (x : W)).mp x.2).choose_spec⟩
  have hf : ∀ {x y : ↥Y}, (H.induce Y).Adj x y → GB.Adj (f x) (f y) := by
    intro x y hxy
    have hadj : H.Adj (x : W) (y : W) := hxy
    refine deleteEdgesInduce_adj.mpr ⟨hadj, hE _ x.2 _ y.2⟩
  have hmap : GB.Reachable (f ⟨((u : ↥S) : W), hmemY u⟩) (f ⟨((v : ↥S) : W), hmemY v⟩) :=
    (hconn ⟨((u : ↥S) : W), hmemY u⟩ ⟨((v : ↥S) : W), hmemY v⟩).map
      (⟨f, hf⟩ : (H.induce Y) →g GB)
  have hu : f ⟨((u : ↥S) : W), hmemY u⟩ = u := Subtype.ext (Subtype.ext rfl)
  have hv : f ⟨((v : ↥S) : W), hmemY v⟩ = v := Subtype.ext (Subtype.ext rfl)
  rwa [hu, hv] at hmap

/-! ## Incident edges -/

/-- The edges at a surviving vertex `c` are the edges of `H` at `c` that are not in `E`. -/
theorem incidentEdges_deleteEdgesInduce {c : W} (hc : c ∈ S) :
    incidentEdges (deleteEdgesInduce H E S) ⟨c, hc⟩
      = Sym2.map Subtype.val ⁻¹' (incidentEdges H c \ E) := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [incidentEdges, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_sdiff,
      Sym2.map_mk, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨hadj, hmem⟩
      rw [deleteEdgesInduce_adj] at hadj
      refine ⟨⟨hadj.1, ?_⟩, hadj.2⟩
      rcases Sym2.mem_iff.mp hmem with h | h
      · exact h ▸ Sym2.mem_mk_left _ _
      · exact h ▸ Sym2.mem_mk_right _ _
    · rintro ⟨⟨hadj, hmem⟩, hE⟩
      refine ⟨deleteEdgesInduce_adj.mpr ⟨hadj, hE⟩, ?_⟩
      rcases Sym2.mem_iff.mp hmem with h | h
      · exact (Subtype.ext h : (⟨c, hc⟩ : ↥S) = x) ▸ Sym2.mem_mk_left _ _
      · exact (Subtype.ext h : (⟨c, hc⟩ : ↥S) = y) ▸ Sym2.mem_mk_right _ _

/-! ## Tracks -/

/-- A track of the smaller graph is a track of `H`. -/
theorem isTrackList_map_val_of_deleteEdgesInduce {t : List ↥S} (ht : IsTrackList (deleteEdgesInduce
    H E S) t) :
    IsTrackList H (t.map Subtype.val) := by
  refine ⟨fun hcon => ht.ne_nil (List.map_eq_nil_iff.mp hcon), ht.nodup.map Subtype.val_injective,
      ?_⟩
  intro i hi
  rw [List.length_map] at hi
  have hadj := ht.adj i hi
  rw [deleteEdgesInduce_adj] at hadj
  simpa [List.getElem_map] using hadj.1

/-- No edge of a track of the smaller graph lies in `E`. -/
theorem trackEdges_map_notMem {t : List ↥S} (ht : IsTrackList (deleteEdgesInduce H E S) t) :
    ∀ e ∈ trackEdges (t.map Subtype.val), e ∉ E := by
  rintro e ⟨i, hi, rfl⟩
  rw [List.length_map] at hi
  have hadj := ht.adj i hi
  rw [deleteEdgesInduce_adj] at hadj
  simpa [List.getElem_map] using hadj.2

end PaperLib.PerfectGraph
