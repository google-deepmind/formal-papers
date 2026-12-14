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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import Mathlib.Tactic.TypeStar

/-!
# A smaller link

This file shows that after a rung replacement the link `F` contains a smaller connected set that
still links the two new sides. This gives the strict decrease needed for the induction on the size
of the link.

## Main results

* `smaller_connected_of_meets_either`: a proper connected subset still links the two sides

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

private theorem smaller_connected_of_meets_left {V : Type*} (G : SimpleGraph V)
    (A B F : Set V) (hconn : ConnectedSet G F) (hanti : G.IsAntiCompleteBetween A B)
    (hmeet : (F ∩ A).Nonempty) (hattach : ∃ b ∈ B, ∃ f ∈ F, G.Adj b f) :
    ∃ F' : Set V, F' ⊂ F ∧ ConnectedSet G F' ∧
      (∃ a ∈ A, ∃ f ∈ F', G.Adj a f) ∧ (∃ b ∈ B, ∃ f ∈ F', G.Adj b f) := by
  classical
  obtain ⟨x, hxF, hxA⟩ := hmeet
  obtain ⟨b, hbB, f, hfF, hbf⟩ := hattach
  have hxf : x ≠ f := by
    intro h
    exact hanti hxA hbB (h ▸ hbf.symm)
  obtain ⟨p, hp, hpF⟩ := exists_isPathFrom_of_connected hconn hxF hfF
  have hpos := path_length_pos hp.1
  have hzero : p[0]'hpos = x := getElem_zero_of_head? hp.2.1 hpos
  have hlast : p[p.length - 1]'(by omega) = f :=
    getElem_last_of_getLast? hp.2.2 hpos
  have hlen : 2 ≤ p.length := by
    by_contra hnot
    apply hxf
    rw [← hzero, ← hlast]
    exact hp.1.2.1.getElem_inj_iff.mpr (by omega)
  have htail : IsPathList G p.tail := by
    rw [← List.drop_one]
    exact isPathList_drop hp.1 (by omega)
  let F' : Set V := {z | z ∈ p.tail}
  have hsub : F' ⊆ F := fun z hz => hpF z (List.mem_of_mem_tail hz)
  have hcons : x :: p.tail = p := List.cons_head?_tail hp.2.1
  have hxTail : x ∉ p.tail := by
    have hnd := hp.1.2.1
    rw [← hcons, List.nodup_cons] at hnd
    exact hnd.1
  have hproper : F' ⊂ F := hsub.ssubset_of_ne (by
    intro heq
    exact hxTail (show x ∈ F' from heq ▸ hxF))
  have hp₁Tail : p[1]'(by omega) ∈ p.tail := by
    have htpos : 0 < p.tail.length := by simp only [List.length_tail, tsub_pos_iff_lt]; omega
    have heq : p.tail[0]'htpos = p[1]'(by omega) := by simp
    rw [← heq]
    exact List.getElem_mem _
  have hxp₁ : G.Adj x (p[1]'(by omega)) := by
    have hadj := path_adj_succ hp.1 (show 0 + 1 < p.length by omega)
    rwa [hzero] at hadj
  have hfTail : f ∈ p.tail := by
    have hfp := (isPathFrom_ends_mem hp).2
    rw [← hcons, List.mem_cons] at hfp
    exact hfp.resolve_left hxf.symm
  exact ⟨F', hproper, connectedSet_setOf_mem_of_isPathList htail,
    ⟨x, hxA, p[1]'(by omega), hp₁Tail, hxp₁⟩, ⟨b, hbB, f, hfTail, hbf⟩⟩

/-- Let `S` and `T` be anticomplete and let `F` be connected. If `F` meets `S` and some vertex of
`T` has a neighbour in `F`, or the same with `S` and `T` exchanged, then a proper connected subset
of `F` has neighbours in both `S` and `T`. -/
theorem smaller_connected_of_meets_either {V : Type*} (G : SimpleGraph V)
    (S T F : Set V) (hconn : ConnectedSet G F) (hanti : G.IsAntiCompleteBetween S T)
    (hbridge : ((F ∩ S).Nonempty ∧ ∃ t ∈ T, ∃ f ∈ F, G.Adj t f) ∨
      ((F ∩ T).Nonempty ∧ ∃ s ∈ S, ∃ f ∈ F, G.Adj s f)) :
    ∃ F' : Set V, F' ⊂ F ∧ ConnectedSet G F' ∧
      (∃ s ∈ S, ∃ f ∈ F', G.Adj s f) ∧ (∃ t ∈ T, ∃ f ∈ F', G.Adj t f) := by
  rcases hbridge with ⟨hmeet, hattach⟩ | ⟨hmeet, hattach⟩
  · exact smaller_connected_of_meets_left G S T F hconn hanti hmeet hattach
  · have hanti' : G.IsAntiCompleteBetween T S := fun t ht s hs hts => hanti hs ht hts.symm
    obtain ⟨F', hproper, hconn', hTF', hSF'⟩ :=
      smaller_connected_of_meets_left G T S F hconn hanti' hmeet hattach
    exact ⟨F', hproper, hconn', hSF', hTF'⟩

/-- A proper subset of a finite set of size `n + 1` has size at most `n`. -/
theorem ncard_le_of_ssubset {V : Type*} [Finite V] {F F' : Set V} {n : ℕ}
    (hcard : F.ncard = n + 1) (hproper : F' ⊂ F) : F'.ncard ≤ n := by
  have hlt := Set.ncard_lt_ncard hproper (Set.toFinite F)
  omega

end PaperLib.PerfectGraph
