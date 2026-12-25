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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import Mathlib.Tactic.TypeStar

/-!
# A path through a connected set

Let `F` be connected and let `u, v ∉ F` each have a neighbour in `F`. This file finds a path from
`u` to `v` whose interior lies in `F`. When `u` and `v` are different and nonadjacent, the interior
is itself a connected subset of `F` attached to both.

The last result is about a vertex `q` of `F` without neighbours in a nonempty connected set `B ⊆ F`.
Then `q` has a neighbour `c` in `F` that sees a connected set `S` with `B ⊆ S ⊆ F`, and `q` has no
neighbour in `S`. For the proof take a path in `F` from `q` to `B`. The vertex `c` is its second
vertex, and `S` consists of `B` and the later vertices.

## Main results

* `ConnectedSet.exists_path_interior_in`, `ConnectedSet.exists_path_interior_in_of_mem_or_adj`: a
  path with interior in `F`
* `ConnectedSet.exists_path_interior_attached`: for nonadjacent ends, the interior is connected and
  has neighbours of both ends
* `ConnectedSet.exists_adj_and_superset_of_not_adj`: a neighbour of `q` that sees a connected set
  around `B`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- If `F` is connected and each of `u, v` lies in `F` or has a neighbour in `F`, then there is a
path from `u` to `v` with interior in `F`. -/
theorem ConnectedSet.exists_path_interior_in_of_mem_or_adj {F : Set V} (hF : ConnectedSet G F)
    {u v : V} (hu : u ∈ F ∨ ∃ f ∈ F, G.Adj u f) (hv : v ∈ F ∨ ∃ f ∈ F, G.Adj v f) :
    ∃ p : List V, IsPathFrom G p u v ∧ ∀ z ∈ interior p, z ∈ F := by
  have key : ∀ {S : Set V} {x : V}, ConnectedSet G S → (x ∈ S ∨ ∃ f ∈ S, G.Adj x f) →
      ConnectedSet G (S ∪ {x}) := by
    rintro S x hS (hx | hx)
    · rwa [Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hx)]
    · exact hS.union_singleton hx
  exact ConnectedSet.exists_path_interior_in_of_union
    (key (key hF hu) (hv.imp Or.inl fun ⟨f, hf, hvf⟩ => ⟨f, Or.inl hf, hvf⟩))

/-- If `F` is connected and `u, v` each have a neighbour in `F`, then there is a path from `u`
to `v` with interior in `F`. -/
theorem ConnectedSet.exists_path_interior_in {F : Set V} (hF : ConnectedSet G F) {u v : V}
    (hu : ∃ f ∈ F, G.Adj u f) (hv : ∃ f ∈ F, G.Adj v f) :
    ∃ p : List V, IsPathFrom G p u v ∧ ∀ z ∈ interior p, z ∈ F :=
  hF.exists_path_interior_in_of_mem_or_adj (Or.inr hu) (Or.inr hv)

/-- Let `F` be connected and let `u ≠ v` be nonadjacent vertices, each with a neighbour in `F`.
Then there is a path from `u` to `v` with at least three vertices, whose interior lies in
`F`, is connected, and contains a neighbour of `u` and a neighbour of `v`. -/
theorem ConnectedSet.exists_path_interior_attached {F : Set V} (hF : ConnectedSet G F) {u v : V}
    (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hu : ∃ f ∈ F, G.Adj u f) (hv : ∃ f ∈ F, G.Adj v f) :
    ∃ p : List V, IsPathFrom G p u v ∧ 3 ≤ p.length ∧
      (∀ z ∈ interior p, z ∈ F) ∧
      ConnectedSet G {z : V | z ∈ interior p} ∧
      (∃ d ∈ interior p, G.Adj u d) ∧ (∃ d ∈ interior p, G.Adj v d) := by
  obtain ⟨p, hp, hint⟩ := hF.exists_path_interior_in hu hv
  have h3 : 3 ≤ p.length := hp.three_le_length_of_not_adj huv hnadj
  exact ⟨p, hp, h3, hint, hp.isPathList.connectedSet_interior, hp.exists_interior_adj_head h3,
    hp.exists_interior_adj_last h3⟩

/-- Let `F` be connected, and let `B ⊆ F` be connected and nonempty. Let `q ∈ F \ B` have no
neighbour in `B`. Then `q` has a neighbour `c ∈ F`, and there is a connected set `S` with
`B ⊆ S ⊆ F` such that `q ∉ S`, `q` has no neighbour in `S`, and `c` has one. On a path in `F` from
`q` to `B`, the vertex `c` is the second vertex, and `S` consists of `B` and the later vertices. -/
theorem ConnectedSet.exists_adj_and_superset_of_not_adj {F B : Set V} (hF : ConnectedSet G F)
    (hBF : B ⊆ F) (hB : ConnectedSet G B) (hBne : B.Nonempty) {q : V} (hqF : q ∈ F) (hqB : q ∉ B)
    (hno : ∀ b ∈ B, ¬ G.Adj q b) :
    ∃ c ∈ F, G.Adj q c ∧ ∃ S : Set V, ConnectedSet G S ∧ B ⊆ S ∧ S ⊆ F ∧ q ∉ S ∧
      (∀ s ∈ S, ¬ G.Adj q s) ∧ ∃ s ∈ S, G.Adj c s := by
  obtain ⟨b, hb⟩ := hBne
  obtain ⟨R, hR, hRF⟩ := hF.exists_isPathFrom hqF (hBF hb)
  have h3 := hR.three_le_length_of_not_adj (fun h => hqB (h ▸ hb)) (hno b hb)
  have h0 := hR.getElem_zero
  have hfar : ∀ v ∈ R.drop 2, v ≠ q ∧ ¬ G.Adj q v := by
    intro v hv
    obtain ⟨i, hi, h2, rfl⟩ := mem_drop_iff_exists_le_getElem.mp hv
    rw [← h0]
    exact ⟨hR.isPathList.ne_of_ne_index hi _ (by omega),
      hR.isPathList.not_adj_of_gap _ hi (by omega) (by omega)⟩
  refine ⟨R[1]'(by omega), hRF _ (List.getElem_mem _), ?_, B ∪ {v | v ∈ R.drop 2},
    hB.union (IsPathList.connectedSet_setOf_mem
      (hR.isPathList.drop (by omega))) (Or.inl ⟨b, hb, ?_⟩), Set.subset_union_left,
    Set.union_subset hBF fun v hv => hRF v (List.mem_of_mem_drop hv), ?_, ?_, R[2]'(by omega),
    Or.inr ?_, hR.isPathList.adj_succ (by omega)⟩
  · rw [← h0]
    exact hR.isPathList.adj_succ (i := 0) (by omega)
  · exact mem_drop_iff_exists_le_getElem.mpr
      ⟨R.length - 1, by omega, by omega, hR.getElem_last⟩
  · exact fun h => h.elim hqB fun h => (hfar q h).1 rfl
  · exact fun s hs => hs.elim (hno s) fun h => (hfar s h).2
  · exact mem_drop_iff_exists_le_getElem.mpr ⟨2, by omega, le_rfl, rfl⟩

end PaperLib.PerfectGraph
