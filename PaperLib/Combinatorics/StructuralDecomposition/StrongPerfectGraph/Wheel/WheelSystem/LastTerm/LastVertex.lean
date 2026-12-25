/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.LastTerm.AttachingPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.AntipathOverConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.EvenPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.HoleAntiholeMeet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.LastTerm.CenterPath
import Mathlib.Tactic.TypeStar

/-!
# The neighbours of the last vertex of an attaching path

In the situation of the last-term theorem, let `d-f-⋯-l` be an attaching path such that some term is
adjacent to neither `d` nor `f`. This file shows that no vertex of `A` or of the attaching path is
adjacent to both `c` and `l`.

Suppose `b` is such a vertex. The vertex `l` is `X`-complete, so the path `z-c-b-l` gives an odd
antipath from `c` to `b` through `X`. With `l` at the end it is an even antipath from `b` to `l` of
length at least four. If `b` is on the attaching path, then the two connected sets `A` and
`{z, d, f, …} \ {b, l}` show that this antipath has length two. If `b` is in `A`, then a hole and an
antihole of length more than four share the vertices `c`, `b` and `l`. Both are impossible.

## Main results

* `IsAttachingPath.not_adj_last_of_adj`: no such vertex is adjacent to both `c` and `l`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {Y X A B : Set V} {z c d f l b : V} {p : List V}

namespace IsAttachingPath

/-- Let `b ∈ B` be adjacent to both `c` and the last vertex `l` of an attaching path. Then there is
an even antipath from `b` to `l` of length at least four that passes through `c` and has its
internal vertices in `X ∪ {c}`. There is an odd antipath from `c` to `b` through `X`, and `l`
extends it. -/
private theorem exists_antipath_to_last [Finite V]
    (hp : IsAttachingPath G A B d p f l) (h : LastTermSetup G Y X A B z c d) (hb : b ∈ B)
    (hcb : G.Adj c b) (hbl : G.Adj b l) :
    ∃ W, IsAntipathFrom G W b l ∧ Even (pathLength W) ∧ 4 ≤ pathLength W ∧ c ∈ W ∧
      ∀ w ∈ interior W, w ∈ X ∪ {c} := by
  have hlB := hp.mem l hp.last_mem
  have hlX := hp.vertexComplete_last h
  obtain ⟨Q, hQ, hQodd, hQX⟩ := h.exists_odd_antipath hb hlB hcb hbl hlX
  obtain ⟨hW, hWX, hWlen⟩ := hQ.reverse.concat_of_vertexComplete
    (fun y hy => hQX y (mem_interior_reverse.mp hy)) hbl.symm hlX
    (ne_of_mem_of_not_mem hlB (h.term_notMem (Or.inr rfl)))
    fun hlc => h.not_adj_of_vertexComplete hlB hlX hlc.symm
  rw [pathLength_reverse] at hWlen
  have h3 := hQ.three_le_length_of_adj hcb
  refine ⟨_, hW, hWlen ▸ hQodd.add_one, ?_,
    List.mem_append_left _ (List.mem_reverse.mpr hQ.ends_mem.1), hWX⟩
  obtain ⟨k, hk⟩ := hQodd
  simp only [pathLength] at hWlen hk ⊢
  omega

/-- On the path `z-d-f-⋯-l`, the vertex `b` next to `l` is not adjacent to `c`. If `b = d`, then
`l = f`, and the term that misses `d` and `f` is `c` because `l` is `X`-complete. Otherwise there is
an even antipath from `b` to `l` of length at least four through the terms. It has length two by the
result on even antipaths, for `A` and the set of the vertices before `b`. -/
private theorem not_adj_of_adj_last [Finite V] (hp : IsAttachingPath G A B d p f l)
    (h : LastTermSetup G Y X A B z c d) (hs : ∃ s ∈ X ∪ {c}, ¬ G.Adj s d ∧ ¬ G.Adj s f)
    (hb : b ∈ z :: d :: p) (hbl : G.Adj b l) : ¬ G.Adj c b := by
  intro hcb
  have hP := hp.isPathFrom_cons_cons h
  rcases (by simpa using hb : b = z ∨ b = d ∨ b ∈ p) with rfl | rfl | hbp
  · exact h.not_adj l (hp.mem l hp.last_mem) hbl
  · obtain rfl : l = f := (hp.adj_iff l hp.last_mem).mp hbl
    obtain ⟨s, hs, hsd, hsl⟩ := hs
    exact hs.elim (fun hs => hsl (hp.vertexComplete_last h s hs).symm) fun hs => hsd (hs ▸ hcb)
  have hbB := hp.mem b hbp
  obtain ⟨W, hW, hWeven, hW4, -, hWX⟩ := hp.exists_antipath_to_last h hbB hcb hbl
  -- The vertices before `l` form a path `L` from `z` to `b`.
  obtain ⟨L, hPL⟩ : ∃ L, z :: d :: p = L ++ [l] := List.getLast?_eq_some_iff.mp hP.getLast?_eq
  have hbL : b ∈ L := (List.mem_append.mp (hPL ▸ hb)).resolve_right fun hb =>
    hbl.ne (List.mem_singleton.mp hb)
  obtain ⟨b', hL, hlL, hlb⟩ := (hPL ▸ hP).exists_of_concat (List.ne_nil_of_mem hbL)
  obtain rfl : b = b' := (hlb b hbL).mp hbl.symm
  have hLA : ∀ v ∈ L, VertexComplete Gᶜ v A := fun v hv a ha => by
    obtain ⟨hvA, hvl⟩ := hp.notMem_and_eq_last_of_adj h (hPL ▸ List.mem_append_left [l] hv)
    exact ⟨(ne_of_mem_of_not_mem ha hvA).symm, fun hva => hlL (hvl a ha hva ▸ hv)⟩
  have hzb : z ≠ b := (ne_of_mem_of_not_mem hbB h.center_notMem).symm
  have h2 := length_two_of_even_antipath h.inF7.toInF5 h.connectedSet_left
    hL.connectedSet_sdiff_last (fun a ha v hv => (hLA v hv.1 a ha).symm) hW hWeven hbl.ne
    (hLA b hbL) (fun v hv => ⟨(ne_of_mem_of_not_mem hv.1 hlL).symm,
      fun hlv => hv.2 ((hlb v hv.1).mp hlv)⟩)
    ((hL.isPathList.exists_adj_mem (hL.two_le_length_of_ends_ne hzb) hbL).imp
      fun v hv => ⟨⟨hv.1, hv.2.ne'⟩, hv.2⟩) hp.exists_adj_last
    fun w hw => ⟨h.exists_adj_term w (hWX w hw), z, ⟨hL.ends_mem.1, hzb⟩,
      (h.adj_term w (hWX w hw)).symm⟩
  omega

/-- Suppose some term is adjacent to neither `d` nor `f`. Then no vertex `b` of `A` or of the
attaching path is adjacent to both `c` and `l`. If `b ∈ A` were, then `b` would close the part of
`z-d-f-⋯-l` from the last neighbour of `c` on, together with `c`, to a hole of length at least five.
There is also an antihole of length at least six with `c`, `b` and `l`. -/
theorem not_adj_last_of_adj [Finite V] (hp : IsAttachingPath G A B d p f l)
    (h : LastTermSetup G Y X A B z c d) (hs : ∃ s ∈ X ∪ {c}, ¬ G.Adj s d ∧ ¬ G.Adj s f)
    (hb : b ∈ A ∪ {v | v ∈ p}) (hcb : G.Adj c b) : ¬ G.Adj b l := by
  intro hbl
  rcases hb with hb | hb
  swap
  · exact hp.not_adj_of_adj_last h hs (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) hbl hcb
  have hP := hp.isPathFrom_cons_cons h
  have hbB := h.subset hb
  have hlB := hp.mem l hp.last_mem
  have hlX := hp.vertexComplete_last h
  have hcl := h.not_adj_of_vertexComplete hlB hlX
  have hcB : c ∉ B := h.term_notMem (Or.inr rfl)
  have hcP : c ∉ z :: d :: p := fun hc => by
    rcases (by simpa using hc : c = z ∨ c = d ∨ c ∈ p) with rfl | rfl | hc
    exacts [G.irrefl h.adj_center, h.last_ne (Or.inr rfl) rfl, hcB (hp.mem c hc)]
  -- The part `T` of the path from the last neighbour `u` of `c` on has at least three vertices.
  obtain ⟨T, u, hTP, hT, hcT⟩ := hP.exists_suffix_from_last (Q := G.Adj c)
    ⟨z, List.mem_cons_self, h.adj_center.symm⟩
  have huT := hT.ends_mem.1
  have hcu := (hcT u huT).mpr rfl
  have hT3 : 3 ≤ T.length := hT.three_le_length_of_not_adj (fun hul => hcl (hul ▸ hcu))
    fun hul => hp.not_adj_of_adj_last h hs (hTP.subset huT) hul hcu
  have hR := hT.cons_of_seesOnly ⟨fun hc => hcP (hTP.subset hc), hcT⟩
  have hhole : IsHoleList G (b :: c :: T) := by
    refine hR.isHoleList_cons ?_ hcb.symm hbl (fun hm => ?_) fun v hv hbv => ?_
    · rw [pathLength_cons]
      omega
    · exact (List.mem_cons.mp hm).elim hcb.ne' fun hm =>
        (hp.notMem_and_eq_last_of_adj h (hTP.subset hm)).1 hb
    · obtain ⟨hvR, hvc, hvl⟩ := hR.mem_interior_iff.mp hv
      exact hvl ((hp.notMem_and_eq_last_of_adj h
        (hTP.subset ((List.mem_cons.mp hvR).resolve_left hvc))).2 b hb hbv.symm)
  obtain ⟨W, hW, -, hW4, hcW, hWX⟩ := hp.exists_antipath_to_last h hbB hcb hbl
  have hanti := isAntiholeList_of_witness hbl h.adj_term (h.not_adj b hbB) (h.not_adj l hlB)
    hW hWX
  have h4 := length_antihole_le_four_of_three_shared h.inF7.toInF6 hhole
    (by rw [List.length_cons, List.length_cons]; omega) hanti hcb.ne
    (ne_of_mem_of_not_mem hlB hcB).symm hbl.ne ⟨by simp, List.mem_cons_of_mem _ hcW⟩
    ⟨by simp, List.mem_cons_of_mem _ hW.ends_mem.1⟩
    ⟨List.mem_cons_of_mem _ hR.ends_mem.2, List.mem_cons_of_mem _ hW.ends_mem.2⟩
  rw [List.length_cons] at h4
  rw [pathLength] at hW4
  omega

end IsAttachingPath

end PaperLib.PerfectGraph
