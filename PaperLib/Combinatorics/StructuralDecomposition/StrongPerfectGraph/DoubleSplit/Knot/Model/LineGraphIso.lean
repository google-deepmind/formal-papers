/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.Model.Host
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

/-!
# The model knot is a line graph

For `m, n ≥ 2`, the map `knotEdgeOf` is a bijection from the vertices of `knotGraph m n` to the
edges of the host graph. It turns adjacency into sharing an end, so it gives an isomorphism from the
model knot to the line graph of the host graph. This file builds this isomorphism and its inverse
`knotLineGraphIso`, which is the appearance isomorphism for the model knot.

## Main definitions

* `knotToEdge`: a vertex read as an edge
* `knotGraphLineGraphIso`: the model knot is a line graph
* `knotLineGraphIso`: the appearance isomorphism

## Main results

* `knotLineGraphIso_image_eq`: images of edge sets

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {m n : ℕ}

/-- The vertices of `knotGraph m n`, read as edges of the host graph through `knotEdgeOf`. -/
def knotToEdge (u : (Set.univ : Set (KnotVertex m n))) :
    (knotHost m n).edgeSet :=
  ⟨knotEdgeOf m n u.val, knotEdgeOf_mem_edgeSet u.val⟩

/-- For `m, n ≥ 2`, the map `knotToEdge` is a bijection onto the edges of the host graph. -/
theorem knotToEdge_bijective (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Function.Bijective (knotToEdge (m := m) (n := n)) := by
  constructor
  · intro a b h
    exact Subtype.ext (knotEdgeOf_injective hm hn (congrArg Subtype.val h))
  · rintro ⟨e, he⟩
    obtain ⟨u, rfl⟩ := knotEdgeOf_surjective e he
    exact ⟨⟨u, Set.mem_univ u⟩, rfl⟩

/-- For `m, n ≥ 2`, the model knot is isomorphic to the line graph of the host graph. -/
@[expose] noncomputable def knotGraphLineGraphIso (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (knotGraph m n).induce (Set.univ : Set (KnotVertex m n)) ≃g (knotHost m n).lineGraph :=
  { Equiv.ofBijective knotToEdge (knotToEdge_bijective hm hn) with
    map_rel_iff' := by
      intro a b
      simp only [SimpleGraph.comap_adj, Equiv.ofBijective_apply]
      rw [SimpleGraph.lineGraph_adj_iff_exists, ← knotEdgeOf_meet_iff hm hn]
      constructor
      · rintro ⟨hne, hw⟩
        exact ⟨fun h => hne (Subtype.ext (congrArg (knotEdgeOf m n) h)), hw⟩
      · rintro ⟨hne, hw⟩
        exact ⟨fun h => hne (knotEdgeOf_injective hm hn (congrArg Subtype.val h)), hw⟩ }

/-- For `m, n ≥ 2`, the isomorphism from the line graph of the host graph onto the model knot. It is
the inverse of `knotGraphLineGraphIso`. -/
@[expose] noncomputable def knotLineGraphIso (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (knotHost m n).lineGraph ≃g (knotGraph m n).induce (Set.univ : Set (KnotVertex m n)) :=
  (knotGraphLineGraphIso hm hn).symm

/-- The isomorphism `knotLineGraphIso` sends the edge `knotEdgeOf m n u` back to `u`. -/
theorem knotLineGraphIso_knotEdgeOf (hm : 2 ≤ m) (hn : 2 ≤ n) (u : KnotVertex m n)
    (he : knotEdgeOf m n u ∈ (knotHost m n).edgeSet) :
    (↑(knotLineGraphIso hm hn ⟨knotEdgeOf m n u, he⟩) : KnotVertex m n) = u := by
  have hrw : (⟨knotEdgeOf m n u, he⟩ : (knotHost m n).edgeSet)
      = knotGraphLineGraphIso hm hn ⟨u, Set.mem_univ u⟩ := rfl
  rw [knotLineGraphIso, hrw, RelIso.symm_apply_apply]

/-- The image under `knotLineGraphIso` of a set `S` of edges of the host graph is the set of
vertices `u` whose edge lies in `S`. -/
theorem knotLineGraphIso_image_eq (hm : 2 ≤ m) (hn : 2 ≤ n) (S : Set (Sym2 (KnotHost m n))) :
    {v : KnotVertex m n | ∃ (e : Sym2 (KnotHost m n)) (he : e ∈ (knotHost m n).edgeSet),
        e ∈ S ∧ v = (↑(knotLineGraphIso hm hn ⟨e, he⟩) : KnotVertex m n)}
      = {u : KnotVertex m n | knotEdgeOf m n u ∈ S} := by
  ext v
  constructor
  · rintro ⟨e, he, hS, rfl⟩
    obtain ⟨u, rfl⟩ := knotEdgeOf_surjective e he
    rw [Set.mem_ofPred_eq, knotLineGraphIso_knotEdgeOf hm hn u he]
    exact hS
  · intro hv
    exact ⟨knotEdgeOf m n v, knotEdgeOf_mem_edgeSet v, hv,
      (knotLineGraphIso_knotEdgeOf hm hn v _).symm⟩

end PaperLib.PerfectGraph
