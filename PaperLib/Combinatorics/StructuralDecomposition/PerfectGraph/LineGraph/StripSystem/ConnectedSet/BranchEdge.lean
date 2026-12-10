/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Dictionary.Branches
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar

/-!
# The branch of the outcome is the branch of an edge

The result on paths with nonlocal attachments speaks of a branch of `H` with ends `b₁` and `b₂`, of
the cliques of line-graph vertices at `b₁` and `b₂`, and of the rung carried by the branch. This
file reads these data in the strip system, for a symmetric choice of rungs. The branch belongs to an
edge `ij` of `J`. The clique at `b₁` lies in `N i` and contains the first end of every chosen rung
at `i`, the clique at `b₂` does the same at `j`, and the rung carried by the branch has the vertex
set of `R i j`.

## Main results

* `exists_edge_of_branch_outcome`: the edge of the branch

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U W : Type*} [Fintype V] [DecidableEq V] [Fintype U] [Fintype W]

omit [Fintype U] [Fintype W] [Fintype V] [DecidableEq V] in
/-- Every vertex of the subdivision `H` has a neighbour. -/
private theorem exists_adj_in_subdivision [Finite U] [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V)
    (H : SimpleGraph W) (Rchoice : U → U → List V)
    (hForms : FormsLineGraph G J S N Rchoice H) :
    ∀ w : W, ∃ x : W, H.Adj w x := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite W
  classical
  obtain ⟨-, ⟨hsub, -⟩, -⟩ := hForms
  obtain ⟨ι₀, T, hι₀, htrack, hlen, -, hdisjint, hnew, hcover, -⟩ := hsub
  have hdeg : ∀ u : U, 3 ≤ (J.neighborSet u).ncard :=
    fun u => three_le_degree_of_three_connected J hJ u
  intro w
  rcases hcover w with ⟨a, rfl⟩ | ⟨a, b, hab, hw⟩
  · have hb : ι₀ a ∈ branchVertices H :=
      range_subset_branchVertices hι₀ htrack hlen hdisjint hnew hdeg
        ⟨a, rfl⟩
    have h3 : 3 ≤ (H.neighborSet (ι₀ a)).ncard := mem_branchVertices_iff.mp hb
    obtain ⟨x, hx⟩ : (H.neighborSet (ι₀ a)).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]; omega
    exact ⟨x, hx⟩
  · rw [mem_trackInterior_iff] at hw
    obtain ⟨k, hk, hkw⟩ := hw
    refine ⟨(T a b)[k + 2]'(by omega), ?_⟩
    rw [← hkw]
    exact (htrack a b hab).adj (k + 1) (by omega)

omit [Fintype U] [DecidableEq V] [Fintype V] [Fintype W] in
/-- The two ends of a branch are different. -/
private theorem ends_ne_of_branch [Finite U] [Finite V] [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V)
    (H : SimpleGraph W) (Rchoice : U → U → List V)
    (hForms : FormsLineGraph G J S N Rchoice H)
    {b1 b2 : W} {q : List W} (hq : IsBranch H q) (hqfrom : IsTrackFrom H q b1 b2) :
    b1 ≠ b2 := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  classical
  have hnbr := exists_adj_in_subdivision G J hJ S N H Rchoice hForms
  have hq2 :=
    two_le_length_of_isBranch_of_forall_exists_adj hnbr hq
  intro heq
  have hhead : q[0]'(by omega) = b1 :=
    track_head hqfrom (by omega)
  have hlast : q[q.length - 1]'(by omega) = b2 := by
    have h := hqfrom.getLast?_eq
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
    exact Option.some_injective _ h
  have he : q[0]'(by omega) = q[q.length - 1]'(by omega) := by rw [hhead, hlast, heq]
  have hi := hq.1.nodup.getElem_inj_iff.mp he
  omega

omit [Fintype U] [DecidableEq V] [Fintype V] [Fintype W] in
/-- Let a symmetric choice of rungs `Rchoice` form `L(H)` through `φ`, where `J` is 3-connected. Let
`q` be a branch of `H` from `b1` to `b2` whose edges `φ` sends onto the vertices of `Rline`, where
`r1` and `r2` are the only vertices of `Rline` in the cliques `Nc b1` and `Nc b2`. Then there is an
edge `ij` of `J` with these properties. The clique `Nc b1` lies in `N i`, and `Nc b2` lies in `N j`.
Every rung at `i` has its end in `N i` inside `Nc b1`, and every rung at `j` has its end in `N j`
inside `Nc b2`. The list `Rline` has the same vertices as `Rchoice i j`. -/
theorem exists_edge_of_branch_outcome [Finite U] [Finite V] [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (H : SimpleGraph W) (Rchoice : U → U → List V)
    (hForms : FormsLineGraph G J S N Rchoice H)
    (hRsymm : ∀ u v : U, J.Adj u v → Rchoice v u = (Rchoice u v).reverse)
    (φ : H.lineGraph ≃g
      G.induce (⋃ (a : U) (b : U) (_ : J.Adj a b), {x : V | x ∈ Rchoice a b}))
    (Nc : W → Set V)
    (hNc : ∀ c : W, Nc c =
      {x : V | ∃ (e : Sym2 W) (he : e ∈ H.edgeSet),
        e ∈ incidentEdges H c ∧ x = (↑(φ ⟨e, he⟩) : V)})
    (b1 b2 : W) (q : List W) (Rline : List V) (r1 r2 : V)
    (hb1 : b1 ∈ branchVertices H) (hb2 : b2 ∈ branchVertices H)
    (hq : IsBranch H q) (hqfrom : IsTrackFrom H q b1 b2)
    (hRimage : {x : V | x ∈ Rline} =
      {x : V | ∃ (e : Sym2 W) (he : e ∈ H.edgeSet),
        e ∈ trackEdges q ∧ x = (↑(φ ⟨e, he⟩) : V)})
    (hr1 : Nc b1 ∩ {x : V | x ∈ Rline} = {r1})
    (hr2 : Nc b2 ∩ {x : V | x ∈ Rline} = {r2}) :
    ∃ i j : U, J.Adj i j ∧
      (Nc b1 ⊆ N i) ∧ (Nc b2 ⊆ N j) ∧
      (∀ w : U, J.Adj i w → ∃ r : V, r ∈ Rchoice i w ∧ r ∈ N i ∧ r ∈ Nc b1) ∧
      (∀ w : U, J.Adj j w → ∃ r : V, r ∈ Rchoice j w ∧ r ∈ N j ∧ r ∈ Nc b2) ∧
      {x : V | x ∈ Rline} = {x : V | x ∈ Rchoice i j} := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  classical
  obtain ⟨ι, E, -, hrange, hEedge, hincid, -, hEφ⟩ :=
    exists_rung_end_dictionary_of_iso G J hJ S N hSN H Rchoice hForms φ
  obtain ⟨i, hi⟩ : b1 ∈ Set.range ι := by rw [hrange]; exact hb1
  obtain ⟨j, hj⟩ : b2 ∈ Set.range ι := by rw [hrange]; exact hb2
  have hend : ∀ (a w : U) (haw : J.Adj a w),
      ∃ r : V, r ∈ Rchoice a w ∧ r ∈ N a ∧ (↑(φ ⟨E a w, hEedge a w haw⟩) : V) = r := by
    intro a w haw
    obtain ⟨-, s, t, hpath, -, hs, -⟩ := hForms.1 a w haw
    have hsR : s ∈ Rchoice a w := List.mem_of_mem_head? hpath.head?_eq
    exact ⟨s, hsR, (hs s hsR).mpr rfl, hEφ a w haw (hEedge a w haw) s t hpath⟩
  have hNcmem : ∀ (a : U) (z : V), z ∈ Nc (ι a) →
      ∃ w : U, J.Adj a w ∧ z ∈ Rchoice a w ∧ z ∈ N a := by
    intro a z hz
    rw [hNc (ι a)] at hz
    obtain ⟨e, _, hinc, hze⟩ := hz
    rw [hincid a] at hinc
    obtain ⟨w, haw, rfl⟩ := hinc
    obtain ⟨r, hrR, hrN, hrφ⟩ := hend a w haw
    rw [hrφ] at hze
    exact ⟨w, haw, hze ▸ hrR, hze ▸ hrN⟩
  have hNcin : ∀ (a w : U), J.Adj a w →
      ∃ r : V, r ∈ Rchoice a w ∧ r ∈ N a ∧ r ∈ Nc (ι a) := by
    intro a w haw
    obtain ⟨r, hrR, hrN, hrφ⟩ := hend a w haw
    refine ⟨r, hrR, hrN, ?_⟩
    rw [hNc (ι a)]
    exact ⟨E a w, hEedge a w haw, by rw [hincid a]; exact ⟨w, haw, rfl⟩, hrφ.symm⟩
  obtain ⟨-, B, -, -, -, hBrung, hsurj⟩ :=
    exists_branch_dictionary_of_iso G J hJ S N hSN H Rchoice hForms φ
  obtain ⟨u, v, huv, hqB⟩ := hsurj q hq
  have hRlineuv : {x : V | x ∈ Rline} = {x : V | x ∈ Rchoice u v} := by
    rw [hRimage, ← hBrung u v huv, hqB]
  have hend_uv : ∀ (a : U) (r : V), r ∈ Nc (ι a) → r ∈ {x : V | x ∈ Rline} → a = u ∨ a = v := by
    intro a r hrNc hrR
    obtain ⟨w, haw, hrRw, -⟩ := hNcmem a r hrNc
    have h1 : r ∈ S a w := rung_subset_strip (hForms.1 a w haw) r hrRw
    have hrRab : r ∈ {x : V | x ∈ Rchoice u v} := hRlineuv ▸ hrR
    have h2 : r ∈ S u v := rung_subset_strip (hForms.1 u v huv) r hrRab
    rcases Sym2.eq_iff.mp (edge_eq_of_mem_strips hSN haw huv h1 h2) with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hr1mem : r1 ∈ Nc b1 ∩ {x : V | x ∈ Rline} := hr1.symm.subset rfl
  have hr2mem : r2 ∈ Nc b2 ∩ {x : V | x ∈ Rline} := hr2.symm.subset rfl
  have hiuv : i = u ∨ i = v := hend_uv i r1 (hi ▸ hr1mem.1) hr1mem.2
  have hjuv : j = u ∨ j = v := hend_uv j r2 (hj ▸ hr2mem.1) hr2mem.2
  have hbne : b1 ≠ b2 := ends_ne_of_branch G J hJ S N H Rchoice hForms hq hqfrom
  have hij : i ≠ j := fun h => hbne (by rw [← hi, ← hj, h])
  have hkey : (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
    rcases hiuv with h1 | h1 <;> rcases hjuv with h2 | h2
    · exact absurd (h1.trans h2.symm) hij
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hij
  refine ⟨i, j, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hkey with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huv
    · exact huv.symm
  · exact fun z hz => (hNcmem i z (hi ▸ hz)).choose_spec.2.2
  · exact fun z hz => (hNcmem j z (hj ▸ hz)).choose_spec.2.2
  · exact fun w hiw => hi ▸ hNcin i w hiw
  · exact fun w hjw => hj ▸ hNcin j w hjw
  · rcases hkey with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hRlineuv
    · rw [hRlineuv, hRsymm j i huv]
      ext z
      simp

end PaperLib.PerfectGraph
