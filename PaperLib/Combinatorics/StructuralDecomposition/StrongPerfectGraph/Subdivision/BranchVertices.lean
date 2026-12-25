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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessTracks
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.TypeStar

/-!
# Degrees and branch-vertices of a subdivision

Let `H` be a subdivision of `J`. A vertex of `J` has the same degree as its image in `H`, and an
internal vertex of a track has degree two. So if `J` has minimum degree at least three, then the
branch-vertices of `H` are exactly the images of the vertices of `J`.

## Main results

* `IsSubdivisionWith.ncard_neighborSet`: a vertex and its image have the same degree
* `SubdivWitness.range_subset_branchVertices`, `IsSubdivisionWith.branchVertices_subset_range`: the
  two inclusions
* `branch_eq_range`: the branch-vertices of a subdivision of a 3-connected graph
* `CyclicallyThreeConnected.two_le_ncard_neighborSet`, `CyclicallyThreeConnected.exists_adj`: every
  vertex of a cyclically 3-connected graph has degree at least two, so it has a neighbour

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {U W : Type*} {J : SimpleGraph U} {H : SimpleGraph W} {ι : U → W} {T : U → U → List W}

/-- The image `ι u` of a vertex `u` of `J` has at least as many neighbours in `H` as `u` has in `J`,
since the tracks at `u` have different first edges. -/
private theorem SubdivWitness.encard_neighborSet_le (hS : SubdivWitness J H ι T) (u : U) :
    (J.neighborSet u).encard ≤ (H.neighborSet (ι u)).encard := by
  have key : ∀ v, J.Adj u v → ∃ x, s(ι u, x) ∈ trackEdges (T u v) := fun v huv => by
    obtain ⟨e, he, hue⟩ := exists_mem_trackEdges_of_mem (hS.two_le_track_length huv)
      (List.mem_of_mem_head? (hS.track u v huv).head?_eq)
    obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp hue
    exact ⟨x, he⟩
  have : Nonempty W := ⟨ι u⟩
  choose! g hg using key
  exact Set.encard_le_encard_of_injOn (f := g)
    (fun v hv => (hS.track u v hv).isTrackList.trackEdges_subset_edgeSet (hg v hv))
    fun v hv v' hv' h => Sym2.congr_right.mp
      (hS.trackEdges_disjoint u v u v' hv hv' _ (hg v hv) (h ▸ hg v' hv'))

/-- The image `ι u` of a vertex `u` of `J` has as many neighbours in a subdivision of `J` as `u` has
in `J`. Each edge at `ι u` lies on the track of an edge of `J` at `u`, and it is the only edge of
this track at `ι u`. -/
private theorem IsSubdivisionWith.encard_neighborSet (hS : IsSubdivisionWith J H ι T) (u : U) :
    (H.neighborSet (ι u)).encard = (J.neighborSet u).encard := by
  refine le_antisymm ?_ (hS.toSubdivWitness.encard_neighborSet_le u)
  have : Nonempty U := ⟨u⟩
  choose! g hg using fun (x : W) (hx : H.Adj (ι u) x) =>
    hS.edge_at_embedded_vertex (e := s(ι u, x)) hx (Sym2.mem_mk_left _ _)
  exact Set.encard_le_encard_of_injOn (f := g) (fun x hx => (hg x hx).1) fun x hx y hy h =>
    Sym2.congr_right.mp ((hS.track u _ (hg x hx).1).edge_eq_of_first_mem (hg x hx).2
      (h ▸ (hg y hy).2) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _))

/-- The image of a vertex of `J` has the same degree in a subdivision of `J` as the vertex has in
`J`. -/
theorem IsSubdivisionWith.ncard_neighborSet (hS : IsSubdivisionWith J H ι T) (u : U) :
    (H.neighborSet (ι u)).ncard = (J.neighborSet u).ncard :=
  congrArg ENat.toNat (hS.encard_neighborSet u)

/-- An internal vertex of a track of a subdivision has only the two neighbours that it has on that
track. -/
private theorem IsSubdivisionWith.encard_neighborSet_of_mem_interior
    (hS : IsSubdivisionWith J H ι T)
    {u v : U} (huv : J.Adj u v) {w : W} (hw : w ∈ interior (T u v)) :
    (H.neighborSet w).encard = 2 := by
  obtain ⟨x, y, hxy, h⟩ := exists_two_neighbours_of_mem_interior (hS.track u v huv).nodup hw
  rw [← Set.encard_pair hxy]
  congr 1
  ext z
  exact ⟨fun hz => (h z).mp (hS.mem_trackEdges_of_mem_interior huv hw hz (Sym2.mem_mk_left _ _)),
    fun hz => (hS.track u v huv).isTrackList.trackEdges_subset_edgeSet ((h z).mpr hz)⟩

/-- If every vertex of `J` has degree at least three, then every vertex of `J` becomes a
branch-vertex of the subdivision. -/
theorem SubdivWitness.range_subset_branchVertices (hS : SubdivWitness J H ι T)
    (hdeg : ∀ u : U, 3 ≤ (J.neighborSet u).ncard) : Set.range ι ⊆ branchVertices H := by
  rintro _ ⟨u, rfl⟩
  exact ((Nat.cast_le.mpr (hdeg u)).trans (Set.ncard_le_encard _)).trans
    (hS.encard_neighborSet_le u)

/-- Every branch-vertex of a subdivision is the image of a vertex of the graph subdivided, since an
internal vertex of a track has only two neighbours. -/
theorem IsSubdivisionWith.branchVertices_subset_range (hS : IsSubdivisionWith J H ι T) :
    branchVertices H ⊆ Set.range ι := by
  intro w hw
  rcases hS.cover w with ⟨u, rfl⟩ | ⟨u, v, huv, hint⟩
  · exact ⟨u, rfl⟩
  · rw [branchVertices, Set.mem_ofPred_eq, hS.encard_neighborSet_of_mem_interior huv hint] at hw
    exact absurd hw (by norm_num)

/-- The branch-vertices of a subdivision of a 3-connected graph are the images of `ι`. -/
theorem branch_eq_range [Finite U] (hJ : J.IsVertexConnected 3) (hS : IsSubdivisionWith J H ι T) :
    branchVertices H = Set.range ι :=
  hS.branchVertices_subset_range.antisymm
    (hS.toSubdivWitness.range_subset_branchVertices hJ.three_le_ncard_neighborSet)

/-- A cyclically 3-connected graph has a vertex. -/
theorem CyclicallyThreeConnected.nonempty (hc3 : CyclicallyThreeConnected H) : Nonempty W :=
  have ⟨_, _, hJ, ι, _⟩ := hc3
  (Nat.card_pos_iff.mp ((Nat.succ_pos 3).trans_le hJ.add_one_le_natCard)).1.map ι

/-- Every vertex of a cyclically 3-connected graph has at least two neighbours. -/
theorem CyclicallyThreeConnected.two_le_ncard_neighborSet (hc3 : CyclicallyThreeConnected H)
    (w : W) : 2 ≤ (H.neighborSet w).ncard := by
  obtain ⟨n, J, hJ, ι, T, hS⟩ := hc3
  rcases hS.cover w with ⟨u, rfl⟩ | ⟨u, v, huv, hw⟩
  · have := hJ.three_le_ncard_neighborSet u
    rw [hS.ncard_neighborSet]
    omega
  · rw [Set.ncard, hS.encard_neighborSet_of_mem_interior huv hw]
    rfl

/-- Every vertex of a cyclically 3-connected graph has a neighbour. -/
theorem CyclicallyThreeConnected.exists_adj (hc3 : CyclicallyThreeConnected H) (w : W) :
    ∃ x, H.Adj w x :=
  Set.nonempty_of_ncard_ne_zero (s := H.neighborSet w)
    (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.two_pos (hc3.two_le_ncard_neighborSet w)))

/-- An isomorphism maps the branch-vertices of one graph onto those of the other. -/
theorem branchVertices_image_of_iso {Vx Wx : Type*} {A : SimpleGraph Vx} {B : SimpleGraph Wx}
    (ψ : A ≃g B) : branchVertices B = ψ '' branchVertices A := by
  have key : ∀ z, ψ z ∈ branchVertices B ↔ z ∈ branchVertices A := fun z => by
    rw [branchVertices, branchVertices, Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← ψ.image_neighborSet,
      ψ.injective.encard_image]
  ext w
  obtain ⟨z, rfl⟩ := ψ.surjective w
  rw [key, ψ.injective.mem_set_image]

end PaperLib.PerfectGraph
