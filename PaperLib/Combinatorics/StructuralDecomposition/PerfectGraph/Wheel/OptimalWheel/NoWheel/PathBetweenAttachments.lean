/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.Attachment.OppositeAttachments
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.NoWheel.FirstRimPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.NoWheel.SharedEndTriples
import Mathlib.Tactic.TypeStar

/-!
# A clean path between two attachments

This step applies the attachment theorem for odd wheels in the last part of the no-wheel argument.
The initial part of the path `T` outside the rim either has only two attachments and is already the
required path, or the attachment theorem gives such a path.

## Main results

* `exists_clean_path_of_initial_path`: the clean path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Decode a consecutive rim triple in either cyclic orientation into rim-neighbour data. -/
private theorem triple_neighbours [Finite V] {G : SimpleGraph V} {C : List V} (hC : IsHoleList G C)
    {a b c : V} (hblock : ∃ k, [a, b, c] <+: C.rotate k ∨ [c, b, a] <+: C.rotate k) :
    a ∈ C ∧ b ∈ C ∧ c ∈ C ∧ IsRimNeighbours G C b a c := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨k, h | h⟩ := hblock
  · exact hole_triple hC ⟨k, h⟩
  · obtain ⟨hc, hb, ha, hn⟩ := hole_triple hC ⟨k, h⟩
    exact ⟨ha, hb, hc, isRimNeighbours_symm hn⟩

/-- Extract a clean path from `p` to `q` through a connected set `F` with opposite-parity and
nonadjacent rim attachments that avoids neighbours of `x`. -/
private theorem path_from_attachments [Finite V] {G : SimpleGraph V} (hG : InF6 G)
    {C : List V} {Y F : Set V} (hopt : OptimalWheel G C Y)
    {x p q u v : V} (hnd : [u, p, x, q, v].Nodup)
    (hexh : ∀ a b : V, a ∈ C → b ∈ C → EdgeComplete G Y a b →
      ({a,b} : Set V) = {x,p} ∨ ({a,b} : Set V) = {p,u} ∨
      ({a,b} : Set V) = {v,q} ∨ ({a,b} : Set V) = {q,x})
    (hFC : ∀ f ∈ F, f ∉ C) (hFY : ∀ f ∈ F, f ∉ Y)
    (hFconn : ConnectedSet G F) (hFnc : ∀ f ∈ F, ¬ VertexComplete G f Y)
    (hxF : VertexAnticomplete G x F)
    (hopp : ∃ a ∈ attachments G F {c : V | c ∈ C},
      ∃ b ∈ attachments G F {c : V | c ∈ C}, OppositeWheelParity G C Y a b)
    (hnadj : ∃ a ∈ attachments G F {c : V | c ∈ C},
      ∃ b ∈ attachments G F {c : V | c ∈ C}, a ≠ b ∧ ¬ G.Adj a b) :
    ∃ Q : List V, IsPathFrom G Q p q ∧ (∀ f ∈ interior Q, f ∈ F) ∧
      (∀ c ∈ C, ∀ f ∈ interior Q, G.Adj c f → c = p ∨ c = q) := by
  classical
  have := Fintype.ofFinite V
  have hw := hopt.1
  have hshape : ∀ a b c : V,
      (∃ k, [a,b,c] <+: C.rotate k ∨ [c,b,a] <+: C.rotate k) →
      VertexComplete G a Y → VertexComplete G b Y → VertexComplete G c Y →
      a = x ∨ c = x ∨ (b = x ∧ ((a = p ∧ c = q) ∨ (a = q ∧ c = p))) := by
    intro a b c hblock haY hbY hcY
    obtain ⟨haC, hbC, hcC, hn⟩ := triple_neighbours hw.isHoleList hblock
    obtain ⟨hac, -, -, hba, hbc, -⟩ := hn
    exact triple_shape hnd hac
      (hexh a b haC hbC ⟨hba.symm, haY, hbY⟩)
      (hexh b c hbC hcC ⟨hbc, hbY, hcY⟩)
  rcases wheel_or_triple_of_opposite_attachments G hG C Y hw F hFC hFY hFconn hFnc
      _ rfl hopp hnadj with ⟨f, hf, hnew⟩ | hsecond | hthird
  · exact (hopt.2 ⟨C, Y ∪ {f}, hnew, Set.subset_union_left,
      fun hsub => hFY f hf (hsub (Or.inr rfl))⟩).elim
  · obtain ⟨f, hf, _, a, b, c, _, hblock, ha, hb, hc, _⟩ := hsecond
    have haY : VertexComplete G a Y := fun t ht => ha t (Or.inl ht)
    have hbY : VertexComplete G b Y := fun t ht => hb t (Or.inl ht)
    have hcY : VertexComplete G c Y := fun t ht => hc t (Or.inl ht)
    rcases hshape a b c hblock haY hbY hcY with he | he | ⟨he, _⟩
    · exact (hxF f hf (he ▸ ha f (Or.inr rfl))).elim
    · exact (hxF f hf (he ▸ hc f (Or.inr rfl))).elim
    · exact (hxF f hf (he ▸ hb f (Or.inr rfl))).elim
  · obtain ⟨a, b, c, hblock, haY, hbY, hcY, P, hP, hPF, hiso⟩ := hthird
    obtain ⟨haC, hbC, hcC, hn⟩ := triple_neighbours hw.isHoleList hblock
    have hPpos := path_length_pos hP.1
    have hP2 : 2 ≤ P.length := by
      by_contra hh
      have hfirst := getElem_zero_of_head? hP.2.1 hPpos
      have hlast := getElem_last_of_getLast? hP.2.2 hPpos
      exact hn.1
        (hfirst.symm.trans (((path_nodup hP.1).getElem_inj_iff.mpr (by omega)).trans hlast))
    have hP3 : 3 ≤ P.length := by
      by_contra hh
      exact rimNeighbours_not_adj hw.isHoleList hbC hn
        (isPathFrom_ends_adj_of_length_one hP (by rw [pathLength.eq_1]; omega))
    have hax : a ≠ x := by
      intro he
      obtain ⟨f, hf, haf⟩ := exists_interior_adj_head hP hP3
      exact hxF f (hPF f hf) (he ▸ haf)
    have hcx : c ≠ x := by
      intro he
      obtain ⟨f, hf, hcf⟩ := exists_interior_adj_head
        (isPathFrom_reverse hP) (by simpa using hP3)
      exact hxF f (hPF f (mem_interior_reverse.mp hf)) (he ▸ hcf)
    have hclean : ∀ d ∈ C, ∀ f ∈ interior P, G.Adj d f → d = a ∨ d = c := by
      intro d hd f hf hadj
      have hbx : b = x :=
        ((hshape a b c hblock haY hbY hcY).resolve_left hax).resolve_left hcx |>.1
      by_cases hda : d = a
      · exact Or.inl hda
      by_cases hdc : d = c
      · exact Or.inr hdc
      have hdb : d ≠ b := fun he => hxF f (hPF f hf) ((he.trans hbx) ▸ hadj)
      exact (hiso f hf d hd hda hdb hdc hadj.symm).elim
    have hends := (((hshape a b c hblock haY hbY hcY).resolve_left hax).resolve_left hcx).2
    rcases hends with ⟨ha, hc⟩ | ⟨ha, hc⟩
    · refine ⟨P, ?_, hPF, ?_⟩
      · simpa only [ha, hc] using hP
      · simpa only [ha, hc] using hclean
    · refine ⟨P.reverse, ?_, ?_, ?_⟩
      · simpa only [ha, hc] using isPathFrom_reverse hP
      · exact fun f hf => hPF f (mem_interior_reverse.mp hf)
      · intro d hd f hf hadj
        simpa only [ha, hc, or_comm] using hclean d hd f (mem_interior_reverse.mp hf) hadj

/-- Let `G` be in `F₆` and let `(C, Y)` be an optimal wheel. Let `u-p-x-q-v` be distinct, with `p`
and `q` the rim neighbours of `x`, and suppose every rim vertex other than `p`, `q` has wheel parity
opposite to `p`. Let `T` be a path from `p` to another rim vertex, avoiding `x` and `u`, whose
interior has no vertex in `Y` or `Y`-complete and no neighbour of `x`. Then there is a path `Q` from
`p` to `q` with interior in the interior of `T`, such that no rim vertex other than `p` and `q` has
a neighbour in the interior of `Q`. -/
theorem exists_clean_path_of_initial_path [Finite V] {G : SimpleGraph V} (hG : InF6 G)
    {C T : List V} {Y : Set V} (hopt : OptimalWheel G C Y)
    {x p q u v w : V} (hnd : [u, p, x, q, v].Nodup)
    (hpC : p ∈ C) (hp : IsRimNeighbours G C p x u)
    (hexh : ∀ a b : V, a ∈ C → b ∈ C → EdgeComplete G Y a b →
      ({a,b} : Set V) = {x,p} ∨ ({a,b} : Set V) = {p,u} ∨
      ({a,b} : Set V) = {v,q} ∨ ({a,b} : Set V) = {q,x})
    (hpar : ∀ c ∈ C, c ≠ p → c ≠ q → OppositeWheelParity G C Y c p)
    (hT : IsPathFrom G T p w) (hwC : w ∈ C) (hwp : w ≠ p)
    (havoid : ∀ a ∈ T, a ≠ x ∧ a ≠ u)
    (hint : ∀ a ∈ interior T, a ∉ Y ∧ ¬ VertexComplete G a Y)
    (hxF : VertexAnticomplete G x {a : V | a ∈ interior T}) :
    ∃ Q : List V, IsPathFrom G Q p q ∧
      (∀ a ∈ interior Q, a ∈ interior T) ∧
      (∀ c ∈ C, ∀ a ∈ interior Q, G.Adj c a → c = p ∨ c = q) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨P, b, hP, hP3, hbC, hbp, hpb, hPT, hPC⟩ :=
    exists_first_rim_path hp hT hwC hwp havoid
  let F : Set V := {a : V | a ∈ interior P}
  have hpF : p ∈ attachments G F {c : V | c ∈ C} :=
    ⟨hpC, exists_interior_adj_head hP hP3⟩
  have hbF : b ∈ attachments G F {c : V | c ∈ C} := by
    obtain ⟨a, ha, hba⟩ := exists_interior_adj_head
      (isPathFrom_reverse hP) (by simpa using hP3)
    exact ⟨hbC, a, mem_interior_reverse.mp ha, hba⟩
  by_cases hall : ∀ c ∈ attachments G F {c : V | c ∈ C}, c = p ∨ c = q
  · have hbq : b = q := (hall b hbF).resolve_left hbp
    refine ⟨P, ?_, hPT, ?_⟩
    · simpa only [hbq] using hP
    · exact fun c hc a ha hca => hall c ⟨hc, a, ha, hca⟩
  · push Not at hall
    obtain ⟨c, hc, hcp, hcq⟩ := hall
    have hconn : ConnectedSet G F := by
      dsimp only [F]
      rw [interior_eq_drop_take]
      exact connectedSet_setOf_mem_of_isChain
        (((isChain_of_isPathList hP.1).drop 1).take (P.length - 2))
    obtain ⟨Q, hQ, hQF, hQiso⟩ := path_from_attachments hG hopt hnd hexh hPC
      (fun a ha => (hint a (hPT a ha)).1) hconn
      (fun a ha => (hint a (hPT a ha)).2) (fun a ha => hxF a (hPT a ha))
      ⟨c, hc, p, hpF, hpar c hc.1 hcp hcq⟩ ⟨p, hpF, b, hbF, hbp.symm, hpb⟩
    exact ⟨Q, hQ, fun a ha => hPT a (hQF a ha), hQiso⟩

end PaperLib.PerfectGraph
