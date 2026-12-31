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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchFreeSide
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.CyclicallyThreeConnected
import Mathlib.Tactic.TypeStar

/-!
# Separations of order two

In a cyclically 3-connected graph, if two subgraphs cover the graph, share at most two vertices, and
neither contains every vertex, then one of them lies in a branch.

The vertices of one side that are not shared have no neighbours among the vertices of the other
side that are not shared. Any two branch-vertices are still joined after the shared vertices are
deleted, so one of the two sides has no branch-vertex except shared ones. Such a side lies in one
branch.

## Main results

* `CyclicallyThreeConnected.exists_branch_of_closed`: the statement for a set of vertices with no
  edge to the other side
* `subgraph_le_branch_of_small_separation`: the statement for two subgraphs

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 5.5)
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} {H : SimpleGraph W}

/-- Let `H` be cyclically 3-connected, and delete a set `S` of at most two vertices. Let `P` be a
nonempty set of remaining vertices, not all of them, with no edge to the other remaining vertices.
Then `P ∪ S` or the complement of `P` lies in a branch. The branch-vertices outside `S` still reach
each other, so they are all in `P` or all outside `P`. -/
theorem CyclicallyThreeConnected.exists_branch_of_closed [Finite W]
    (hc3 : CyclicallyThreeConnected H) {S P : Set W} (hS : S.encard ≤ 2) (hPS : P ⊆ Sᶜ)
    (hP : P.Nonempty) (hQ : (P ∪ S)ᶜ.Nonempty) (hcl : ∀ x ∈ P, ∀ y ∈ Sᶜ, H.Adj x y → y ∈ P) :
    (∃ q : List W, IsBranch H q ∧ P ∪ S ⊆ {v | v ∈ q} ∧
      {e ∈ H.edgeSet | ∀ w ∈ e, w ∈ P ∪ S} ⊆ trackEdges q) ∨
    ∃ q : List W, IsBranch H q ∧ Pᶜ ⊆ {v | v ∈ q} ∧
      {e ∈ H.edgeSet | ∀ w ∈ e, w ∈ Pᶜ} ⊆ trackEdges q := by
  have hS' : S.ncard ≤ 2 := (Set.encard_le_coe_iff_finite_ncard_le.mp hS).2
  by_cases hnb : ∀ v ∈ P, v ∉ branchVertices H
  · exact Or.inl (branchless_side_contained H hc3 S P hS' hP hPS hcl hnb)
  push Not at hnb
  obtain ⟨b, hb, hbb⟩ := hnb
  have hPc : Pᶜ = (P ∪ S)ᶜ ∪ S := by
    ext x
    have := @hPS x
    simp only [Set.mem_compl_iff, Set.mem_union] at this ⊢
    tauto
  rw [hPc]
  refine Or.inr (branchless_side_contained H hc3 S _ hS' hQ (fun x hx h => hx (Or.inr h))
    (fun x hx y hy hxy h => hx (Or.inl ?_)) fun r hr hrb => hr (Or.inl ?_))
  · exact h.elim (fun h => hcl y h x (fun h => hx (Or.inr h)) hxy.symm) fun h => absurd h hy
  · exact (hc3.reachableIn_compl hS hbb hrb (hPS hb) fun h => hr (Or.inr h)).mem_of_closed hcl hb

/-- Let `H` be cyclically 3-connected, and let `C, D` be subgraphs with `C ⊔ D = ⊤`, at most two
common vertices, and neither containing every vertex. Then the vertices and edges of `C` or of `D`
lie in a branch of `H`. This is statement 5.5 of Chudnovsky, Robertson, Seymour and Thomas (2006).
-/
theorem subgraph_le_branch_of_small_separation [Finite W] (H : SimpleGraph W)
    (hc3 : CyclicallyThreeConnected H) (C D : H.Subgraph)
    (hunion : C ⊔ D = ⊤) (hcap : (C ⊓ D).verts.ncard ≤ 2)
    (hCne : C.verts ≠ Set.univ) (hDne : D.verts ≠ Set.univ) :
    (∃ q : List W, IsBranch H q ∧ C.verts ⊆ {v : W | v ∈ q} ∧ C.edgeSet ⊆ trackEdges q) ∨
    (∃ q : List W, IsBranch H q ∧ D.verts ⊆ {v : W | v ∈ q} ∧ D.edgeSet ⊆ trackEdges q) := by
  have hverts : ∀ v, v ∈ C.verts ∨ v ∈ D.verts := fun v =>
    show v ∈ (C ⊔ D).verts from hunion ▸ Set.mem_univ v
  have hC : C.verts \ D.verts ∪ (C ⊓ D).verts = C.verts := Set.sdiff_union_inter _ _
  have hD : (C.verts \ D.verts)ᶜ = D.verts := by
    ext v
    have := hverts v
    simp only [Set.mem_compl_iff, Set.mem_sdiff]
    tauto
  obtain ⟨c, hc⟩ := (Set.ne_univ_iff_exists_notMem _).mp hCne
  obtain ⟨d, hd⟩ := (Set.ne_univ_iff_exists_notMem _).mp hDne
  have h := hc3.exists_branch_of_closed (S := (C ⊓ D).verts)
    (Set.encard_le_coe_iff_finite_ncard_le.mpr ⟨Set.toFinite _, hcap⟩) (P := C.verts \ D.verts)
    (fun v hv h => hv.2 h.2)
    ⟨d, (hverts d).resolve_right hd, hd⟩ ⟨c, by rwa [hC]⟩ fun x hx y hy hxy => by
      have h : (C ⊔ D).Adj x y := hunion ▸ hxy
      rcases SimpleGraph.Subgraph.sup_adj.mp h with h | h
      · exact ⟨h.snd_mem, fun hyD => hy ⟨h.snd_mem, hyD⟩⟩
      · exact absurd h.fst_mem hx.2
  rw [hC, hD] at h
  exact h.imp
    (fun ⟨q, hq, hV, hE⟩ => ⟨q, hq, hV, fun e he =>
      hE ⟨C.edgeSet_subset he, fun _ hw => C.mem_verts_of_mem_edge he hw⟩⟩)
    fun ⟨q, hq, hV, hE⟩ => ⟨q, hq, hV, fun e he =>
      hE ⟨D.edgeSet_subset he, fun _ hw => D.mem_verts_of_mem_edge he hw⟩⟩

end PaperLib.PerfectGraph
