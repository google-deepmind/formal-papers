/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.DiagonalAntipath.AntipathFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.AntipathAcrossPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import Mathlib.Tactic.TypeStar

/-!
# Interior vertices of the banister and a diagonal antipath

Let `q₁-⋯-q_k` be a diagonal antipath such that `q₁` sees `a₀` and `q_k` misses `b₀`. The vertices
`b₀` and `a₀` and a vertex of `B` that misses `q₁` close the antipath to an antihole, so its length
is even. By the theorem of Roussel and Rubio some interior vertex of the banister is complete to it.
If moreover `q₁` is a left-star and `q_k` sees the left end of some rung, then the theorem on an
antipath across a path gives an interior vertex of the banister that misses only `q₁`.

## Main results

* `IsDiagonalAntipath.even_and_exists_complete_interior`: the length is even and some interior
  vertex is complete to the antipath
* `IsDiagonalAntipath.exists_interior_missing_first`: some interior vertex misses only `q₁`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 12.5)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

namespace IsDiagonalAntipath

variable {V : Type*} [Finite V] {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ q₁ qk : V}
  {R₀ q : List V}

/-- Let `G` be Berge with no even prism, and let `q₁-⋯-q_k` be a diagonal antipath of a staircase.
If `a₀` sees `q₁` and `b₀` misses `q_k`, then the antipath has even length and some interior vertex
of the banister is complete to it. -/
theorem even_and_exists_complete_interior (hG : IsBerge G)
    (hprism : ¬ ∃ a b R, IsEvenPrism G a b R)
    (hK : IsStaircase G A C B a₀ R₀ b₀) (h : IsDiagonalAntipath G A C B a₀ R₀ b₀ q q₁ qk)
    (ha₀ : G.Adj a₀ q₁) (hb₀ : ¬ G.Adj b₀ qk) :
    Even (pathLength q) ∧ ∃ t ∈ interior R₀, VertexComplete G t {z | z ∈ q} := by
  have hban := hK.isBanister
  have h3 := hK.three_le_length
  obtain ⟨a, ha⟩ := hK.stepConnected.left_nonempty
  obtain ⟨b, hb, hbq⟩ := h.exists_not_adj_first ha₀
  have hbR : b ∈ staircaseVertices A C B R₀ := Or.inr (Or.inl (Or.inr hb))
  have ha₀Q := h.vertexComplete_of_adj_first (Or.inr rfl) ha₀
  have hbQ := h.complete_right (Or.inl hb)
  have heven : Even (pathLength q) := h.even_pathLength hG
    hbQ (h.complete_left (Or.inr rfl)) hbq hb₀
    (hban.isRightStar.complete b hb).symm ha₀Q (hban.isLeftStar.anticomplete b (Or.inl hb))
    (hban.isPathFrom.not_adj_of_two_le_pathLength (by omega))
  obtain ⟨t, ht, htQ⟩ := exists_vertexComplete_interior_of_no_interior_adj hG hban.isPathFrom
    (odd_rungs_and_odd_banister G hG hprism A C B hK.stepConnected a₀ b₀ R₀ hban).2 (by omega)
    h.isAntipathFrom.connectedSet_sdiff_last (fun z hz => ha₀Q z hz.1)
    (h.complete_left (Or.inr rfl)) (h.complete_left (Or.inl ha)) fun w hw haw =>
      hban.interior_anticomplete hw (Or.inl (Or.inl ha)) haw.symm
  refine ⟨heven, t, ht, fun z hz => ?_⟩
  by_cases hzk : z = qk
  · by_contra htz
    exact Nat.not_even_iff_odd.mpr (h.odd_pathLength hG hbQ htQ
      hbq (hzk ▸ htz) (fun hbt => hban.interior_anticomplete ht (Or.inl (Or.inr hb)) hbt.symm))
      heven
  · exact htQ z ⟨hz, hzk⟩

/-- Let `q₁-⋯-q_k` be a diagonal antipath of even length in a Berge graph, where `q₁` is a left-star
and `b₀` misses `q_k`. Suppose some interior vertex `t` of the banister is complete to the antipath,
and `q_k` sees the left end `a` of a rung `a-R-b`. Then some interior vertex of the banister is
complete to the antipath except for `q₁`, which it misses. Apply the theorem on an antipath across a
path to the path from `t` along the banister through `b₀` and `b` along the rung to `a`. The other
outcome of that theorem gives two vertices of `A` on the rung. -/
theorem exists_interior_missing_first (hG : IsBerge G) (hban : IsBanister G A C B a₀ R₀ b₀)
    (h : IsDiagonalAntipath G A C B a₀ R₀ b₀ q q₁ qk)
    (hleft : IsLeftStar G A C B q₁) (heven : Even (pathLength q)) (hb₀ : ¬ G.Adj b₀ qk) {t : V}
    (ht : t ∈ interior R₀) (htq : VertexComplete G t {z | z ∈ q}) {a b : V} {R : List V}
    (hR : IsRungOfStrip G A C B a R b) (ha : G.Adj a qk) :
    ∃ u ∈ interior R₀, VertexComplete G u ({z | z ∈ q} \ {q₁}) ∧ ¬ G.Adj u q₁ := by
  have hAB := hban.disjoint
  obtain ⟨-, hta₀, htb₀⟩ := hban.isPathFrom.mem_interior_iff.mp ht
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (interior_subset ht)
  have hT := hban.isPathFrom.drop hk
  have ha₀T := hban.isPathFrom.notMem_drop_head (hban.isPathFrom.pos_of_getElem_ne hk hta₀)
  have hRrev := hR.isPathFrom.reverse
  have hpath := hT.append hRrev
    (fun x hx hx' => hban.notMem x (List.mem_of_mem_drop hx)
      (hR.mem_strip x (List.mem_reverse.mp hx')))
    fun x hx y hy => (hban.adj_rung_iff hR x (List.mem_of_mem_drop hx) y
      (List.mem_reverse.mp hy)).trans (or_iff_right fun h => ha₀T (h.1 ▸ hx))
  -- Write the path as `P-b₀-b-S`, where `t ∈ P` and `a ∈ S`.
  obtain ⟨P, hP⟩ : ∃ P, R₀.drop k = P ++ [b₀] :=
    ⟨_, (List.dropLast_append_getLast? b₀ hT.getLast?_eq).symm⟩
  obtain ⟨S, hS⟩ : ∃ S, R.reverse = b :: S := ⟨_, (List.cons_head?_tail hRrev.head?_eq).symm⟩
  have htP := (List.mem_append.mp (hP ▸ hT.ends_mem.1)).resolve_right fun h =>
    htb₀ (List.mem_singleton.mp h)
  have haS := (List.mem_cons.mp (hS ▸ hRrev.ends_mem.2)).resolve_left (hR.ends_ne hAB)
  have hPint : ∀ x ∈ P, x ∈ interior R₀ := fun x hx => by
    have hx' : x ∈ R₀.drop k := hP ▸ List.mem_append_left _ hx
    refine hban.isPathFrom.mem_interior_iff.mpr
      ⟨List.mem_of_mem_drop hx', fun he => ha₀T (he ▸ hx'), fun he => ?_⟩
    exact (List.nodup_append.mp (hP ▸ hT.nodup)).2.2 x hx b₀ (by simp) he
  have hSa : ∀ x ∈ S, G.Adj x q₁ → x = a := fun x hx hxq => by_contra fun hxa =>
    hleft.anticomplete x (hR.mem_right_or_middle
      (List.mem_reverse.mp (hS ▸ List.mem_cons_of_mem b hx)) hxa) hxq.symm
  have hSnd : S.Nodup := (List.nodup_cons.mp (hS ▸ hRrev.nodup)).2
  rw [hP, hS, List.append_assoc, List.singleton_append] at hpath
  have hbq : ¬ G.Adj b q₁ := fun h => hleft.anticomplete b (Or.inl hR.right_mem) h.symm
  have haQ := h.vertexComplete_of_adj_last (Or.inl hR.left_mem) ha
  rcases antipath_across_path_split hG hpath.isPathList h.isAntipathFrom.reverse
    h.ne.symm (by rw [List.length_reverse, h.isAntipathFrom.isPathList.length_eq_pathLength_add_one]
                  exact heven.add_one)
    (fun he => h.notMem h.last_mem (he ▸ Or.inl hban.last_mem))
    (fun he => h.notMem h.first_mem (he ▸ Or.inr (Or.inl (Or.inr hR.right_mem))))
    (fun z hz => ⟨fun hn => by_contra fun hzk =>
      hn (h.complete_left (Or.inr rfl) z ⟨List.mem_reverse.mp hz, hzk⟩), fun he => he ▸ hb₀⟩)
    (fun z hz => ⟨fun hn => by_contra fun hz₁ =>
      hn (h.complete_right (Or.inl hR.right_mem) z ⟨List.mem_reverse.mp hz, hz₁⟩),
      fun he => he ▸ hbq⟩)
    (fun z hz => ⟨_, htP, (htq z (List.mem_reverse.mp hz)).symm⟩)
    (fun z hz => ⟨a, haS, (haQ z (List.mem_reverse.mp hz)).symm⟩)
    with ⟨P', p₂, p₁, r, R', rfl, -, hrel⟩ | ⟨P', p, r₁, r₂, R', -, rfl, hrel⟩
  · exact ⟨p₁, hPint p₁ (by simp), fun z hz => by_contra fun hn =>
      hz.2 ((hrel z (List.mem_reverse.mpr hz.1)).2.2.mp hn),
      (hrel q₁ (List.mem_reverse.mpr h.first_mem)).2.2.mpr rfl⟩
  · obtain ⟨-, h₂, h₁⟩ := hrel q₁ (List.mem_reverse.mpr h.first_mem)
    have hr₁ := hSa r₁ (by simp) (by_contra fun hn => h.ne (h₁.mp hn))
    have hr₂ := hSa r₂ (by simp) h₂
    exact absurd (hr₁.trans hr₂.symm) fun he => (List.nodup_cons.mp hSnd).1 (he ▸ by simp)

end IsDiagonalAntipath

end PaperLib.PerfectGraph
