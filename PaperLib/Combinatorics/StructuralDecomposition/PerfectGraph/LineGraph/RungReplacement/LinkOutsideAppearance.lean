/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.SimpleGraph.VertexCritical
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import Mathlib.Tactic.TypeStar

/-!
# A minimal link avoids the line graph

This file shows that a minimal connected set linking the two sides is disjoint from `L(H)`. A vertex
of the link inside `L(H)` would lie on one side, and the link could be shortened.

## Main results

* `minimal_link_disjoint_lineGraph`: a minimal link avoids the appearance

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- If `F` is inclusion-minimal among connected sets attached to two anticomplete sides, then
`F` misses the first side.  Starting at a hypothetical vertex of the first side and following
an induced path in `F` to a neighbour of the second side, deleting the first vertex of that
path gives a smaller admissible connected set. -/
private theorem minimal_connected_avoids_left {V : Type*} (G : SimpleGraph V)
    (A B F Z : Set V) (hFconn : ConnectedSet G F) (hanti : G.IsAntiCompleteBetween A B)
    (hFZ : ∀ x ∈ F, x ∉ Z)
    (hB : ∃ b ∈ B, ∃ f ∈ F, G.Adj b f)
    (hmin : ∀ F' : Set V, F' ⊆ F → F' ≠ F → ConnectedSet G F' →
      (∀ x ∈ F', x ∉ Z) → (∃ a ∈ A, ∃ f ∈ F', G.Adj a f) →
      (∃ b ∈ B, ∃ f ∈ F', G.Adj b f) → False) :
    ∀ x ∈ F, x ∉ A := by
  classical
  intro x hxF hxA
  obtain ⟨b, hbB, f, hfF, hbf⟩ := hB
  have hxf : x ≠ f := by
    intro h
    subst f
    exact hanti hxA hbB hbf.symm
  obtain ⟨p, hp, hpF⟩ :=
    exists_isPathFrom_of_connected
      hFconn hxF hfF
  have hpos : 0 < p.length := path_length_pos hp.1
  have hzero : p[0]'hpos = x :=
    getElem_zero_of_head? hp.2.1 hpos
  have hlast : p[p.length - 1]'(by omega) = f :=
    getElem_last_of_getLast? hp.2.2 hpos
  have hlen₂ : 2 ≤ p.length := by
    by_contra hnot
    apply hxf
    rw [← hzero, ← hlast]
    exact hp.1.2.1.getElem_inj_iff.mpr (by omega)
  have htailPath : IsPathList G p.tail := by
    rw [← List.drop_one]
    exact isPathList_drop hp.1 (by omega)
  let F' : Set V := {z : V | z ∈ p.tail}
  have hF'sub : F' ⊆ F := by
    intro z hz
    exact hpF z (List.mem_of_mem_tail hz)
  have hcons : x :: p.tail = p := List.cons_head?_tail hp.2.1
  have hxTail : x ∉ p.tail := by
    have hnd := hp.1.2.1
    rw [← hcons, List.nodup_cons] at hnd
    exact hnd.1
  have hF'ne : F' ≠ F := by
    intro heq
    have hxF' : x ∈ F' := by rw [heq]; exact hxF
    exact hxTail hxF'
  have hF'conn : ConnectedSet G F' :=
    connectedSet_setOf_mem_of_isPathList
        htailPath
  have hp₁Tail : p[1]'(by omega) ∈ p.tail := by
    have htpos : 0 < p.tail.length := by simp only [List.length_tail, tsub_pos_iff_lt]; omega
    have heq : p.tail[0]'htpos = p[1]'(by omega) := by simp
    rw [← heq]
    exact List.getElem_mem _
  have hxp₁ : G.Adj x (p[1]'(by omega)) := by
    have hadj := path_adj_succ hp.1
      (show 0 + 1 < p.length by omega)
    rw [hzero] at hadj
    exact hadj
  have hfTail : f ∈ p.tail := by
    have hfp : f ∈ p := by rw [← hlast]; exact List.getElem_mem _
    rw [← hcons] at hfp
    simp only [List.mem_cons] at hfp
    exact hfp.resolve_left hxf.symm
  exact hmin F' hF'sub hF'ne hF'conn
    (fun z hz => hFZ z (hF'sub hz))
    ⟨x, hxA, p[1]'(by omega), hp₁Tail, hxp₁⟩
    ⟨b, hbB, f, hfTail, hbf⟩

/-- If `F` is a minimal connected set linking `S` and `T`, then `F` is disjoint from `K`. -/
theorem minimal_link_disjoint_lineGraph {V : Type*} [Finite V] (G : SimpleGraph V) (K : Set V)
    (Y X₀ X₁ Rset S T : Set V)
    (hS : S = Rset \ X₁) (hT : T = (K \ Rset) \ X₁)
    (F : Set V) (hFconn : ConnectedSet G F) (hFdisj : ∀ x ∈ F, x ∉ X₀ ∪ X₁ ∪ Y)
    (hSF : ∃ s ∈ S, ∃ f ∈ F, G.Adj s f) (hTF : ∃ t ∈ T, ∃ f ∈ F, G.Adj t f)
    (hSTanti : G.IsAntiCompleteBetween S T)
    (hmin : ∀ F' : Set V, F' ⊆ F → F' ≠ F → ConnectedSet G F' →
      (∀ x ∈ F', x ∉ X₀ ∪ X₁ ∪ Y) → (∃ s ∈ S, ∃ f ∈ F', G.Adj s f) →
      (∃ t ∈ T, ∃ f ∈ F', G.Adj t f) → False) :
    ∀ x ∈ F, x ∉ K := by
  classical
  have := Fintype.ofFinite V
  have hnoS : ∀ x ∈ F, x ∉ S :=
    minimal_connected_avoids_left G S T F (X₀ ∪ X₁ ∪ Y) hFconn hSTanti hFdisj hTF hmin
  have hTSanti : G.IsAntiCompleteBetween T S := by
    intro t ht s hs hts
    exact hSTanti hs ht hts.symm
  have hnoT : ∀ x ∈ F, x ∉ T :=
    minimal_connected_avoids_left G T S F (X₀ ∪ X₁ ∪ Y) hFconn hTSanti hFdisj hSF
      (fun F' hsub hne hconn hdisj hTF' hSF' => hmin F' hsub hne hconn hdisj hSF' hTF')
  intro x hxF hxK
  have hxX₁ : x ∉ X₁ := fun hx => hFdisj x hxF (Or.inl (Or.inr hx))
  by_cases hxR : x ∈ Rset
  · exact hnoS x hxF (by rw [hS]; exact ⟨hxR, hxX₁⟩)
  · exact hnoT x hxF (by rw [hT]; exact ⟨⟨hxK, hxR⟩, hxX₁⟩)

end PaperLib.PerfectGraph
