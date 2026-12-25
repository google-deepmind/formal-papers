/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.OutsideComponents
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.MinorOrMajor
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.Squares
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.BalancedOfVertex
import Mathlib.Tactic.TypeStar

/-!
# Where the components outside a cube attach

Let `(A, B, C, D)` be a maximal cube in a graph `G` in `F₅`, and suppose `G` admits no balanced skew
partition. This file shows that every component of the minor vertices sees both `A` and `B` and
nothing in `C ∪ D`, or it sees both `C` and `D` and nothing in `A ∪ B`. In the complement this says
that every anticomponent of the major vertices is complete to `A ∪ B` or to `C ∪ D`.

The main step is that no anticomponent `Y₁` of the major vertices is complete to `A ∪ D`. Suppose
one is, and let `L` consist of `C` and the components of minor vertices that `C` sees. By statement
14.2, no vertex of `B` sees `L`. So `Y₁`, the other major vertices and `A ∪ D` separate `L` from
`B`. We show that `(L, Y₁)` is balanced. For an antipath between vertices `u, v ∈ L` there are two
cases. If both have a nonneighbour in `D`, then we compare it with an antipath through `D`. If `u`
is complete to `D`, then `u` and `v` lie in a component that no vertex of `A` sees, and any vertex
of `A` closes the antipath to an antihole. An odd path between vertices of `Y₁` would have length
three, since its ends are complete to `A ∪ D` and its other vertices are not. Such a path is also an
antipath between vertices of `L`.

## Main results

* `IsMajorAnticomponent.not_isCompleteBetween_ad`: no anticomponent is complete to `A ∪ D`
* `IsMinorComponent.sides`: where a component of the minor vertices attaches
* `IsMajorAnticomponent.sides`: every anticomponent of the major vertices is complete to `A ∪ B` or
  to `C ∪ D`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A B C D F₁ Y₁ : Set V} {u v x : V} {q : List V}

/-! ### The set `C` and the components that it sees -/

/-- No vertex of `B` has a neighbour in `C` or in a minor component that `C` sees. -/
private theorem not_adj_of_mem_withMinors (hG : InF5 G) (hcube : MaximalCube G A B C D) {b : V}
    (hb : b ∈ B) (hx : x ∈ withMinors G A B C D C) : ¬ G.Adj b x := by
  rcases hx with hx | ⟨F₁, hF₁, hxF₁, c, hc, hcF₁⟩
  · exact hcube.toIsCube.anticomplete_B_C hb hx
  · exact fun hbx => hcube.toIsCube.anticomplete_B_C hb hc
      (hF₁.adj hG hcube (Or.inr hc) (Or.inl hb) hcF₁ ⟨x, hxF₁, hbx⟩).symm

/-- A vertex of `C`, or of a minor component that `C` sees, is not complete to `A ∪ D`. -/
private theorem not_vertexComplete_of_mem_withMinors (hcube : IsCube G A B C D)
    (hx : x ∈ withMinors G A B C D C) : ¬ VertexComplete G x (A ∪ D) := fun h => by
  rcases mem_or_minor_of_mem_withMinors hx with hx | hx
  · obtain ⟨d, hd, hxd⟩ := hcube.antisquareConnected.exists_not_adj hx
    exact hxd (h d (Or.inr hd))
  · obtain ⟨a, ha⟩ := hcube.nonempty_A
    obtain ⟨d, hd⟩ := hcube.nonempty_D
    exact hcube.anticomplete_A_D ha hd ((hcube.minorForCube_iff.mp hx).2 a (Or.inl ha) d
      (Or.inr hd) (h a (Or.inl ha)) (h d (Or.inr hd)))

/-- Let `u` and `v` be adjacent vertices of `C` or of minor components that `C` sees. If `u` is
complete to `D`, then no odd antipath joins them through a set complete to `A ∪ D`. -/
private theorem not_odd_antipath_of_complete (hG : InF5 G) (hcube : MaximalCube G A B C D)
    (hcomp : G.IsCompleteBetween (A ∪ D) Y₁) (hu : u ∈ withMinors G A B C D C)
    (hv : v ∈ withMinors G A B C D C) (huv : G.Adj u v) (hq : IsAntipathFrom G q u v)
    (hint : ∀ x ∈ interior q, x ∈ Y₁) (huD : VertexComplete G u D) : ¬ Odd (pathLength q) := by
  have hK := hcube.toIsCube
  obtain ⟨a, ha⟩ := hK.nonempty_A
  obtain ⟨d, hd⟩ := hK.nonempty_D
  have hCD : ∀ c ∈ C, ¬ VertexComplete G c D := fun c hc h => by
    obtain ⟨d, hd, hcd⟩ := hK.antisquareConnected.exists_not_adj hc
    exact hcd (h d hd)
  rcases hu with hu | ⟨F₁, hF₁, huF₁, -⟩
  · exact (hCD u hu huD).elim
  have hvF₁ : v ∈ F₁ := by
    rcases mem_or_minor_of_mem_withMinors hv with hv | hv
    · exact (hCD v hv fun d hd => (hK.minorForCube_iff.mp (hF₁.minor huF₁)).2 v (Or.inr hv) d
        (Or.inr hd) huv (huD d hd)).elim
    · exact hF₁.mem_of_adj huF₁ hv huv
  -- the component of `u` and `v` sees `d`, so it does not see `a`
  have haF₁ : ∀ x ∈ F₁, ¬ G.Adj a x := fun x hx hax => hK.anticomplete_A_D ha hd
    (hF₁.adj hG hcube (Or.inl ha) (Or.inr hd) ⟨x, hx, hax⟩ ⟨u, huF₁, (huD d hd).symm⟩)
  refine (balanced_of_complete_anticomplete_vertex G hG.isBerge {u, v} Y₁ a
    (fun y hy => hcomp (Or.inl ha) hy) ?_).2 u v q (Or.inl rfl) (Or.inr rfl) huv hq hint
  rintro x (rfl | rfl)
  exacts [haF₁ x huF₁, haF₁ x hvF₁]

/-- Let `L` consist of `C` and of the minor components that `C` sees. If `Y₁` is complete to `A ∪
D`, then `(L, Y₁)` is balanced. -/
private theorem isBalanced_withMinors [Finite V] (hG : InF5 G) (hcube : MaximalCube G A B C D)
    (hcomp : G.IsCompleteBetween (A ∪ D) Y₁) : IsBalanced G (withMinors G A B C D C) Y₁ := by
  have hK := hcube.toIsCube
  obtain ⟨b, hb⟩ := hK.nonempty_B
  have hantipath : ∀ (u v : V) (q : List V), u ∈ withMinors G A B C D C →
      v ∈ withMinors G A B C D C → G.Adj u v → IsAntipathFrom G q u v →
      (∀ x ∈ interior q, x ∈ Y₁) → ¬ Odd (pathLength q) := by
    intro u v q hu hv huv hq hint
    by_cases huD : VertexComplete G u D
    · exact not_odd_antipath_of_complete hG hcube hcomp hu hv huv hq hint huD
    by_cases hvD : VertexComplete G v D
    · rw [← pathLength_reverse]
      exact not_odd_antipath_of_complete hG hcube hcomp hv hu huv.symm hq.reverse
        (fun x hx => hint x (mem_interior_reverse.mp hx)) hvD
    -- `u` and `v` are also joined by an antipath through `D`, and `(L, D)` is balanced
    obtain ⟨r, hr, hrD⟩ := AnticonnectedSet.exists_antipath_interior_in
      (SquareConnected.connectedSet_right hK.antisquareConnected) huD hvD
    have heven := even_add_pathLength_of_two_antipaths hG.isBerge
      (fun y hy d hd => (hcomp (Or.inr hd) hy).symm) huv hr hrD hq hint
    have hr' := (balanced_of_complete_anticomplete_vertex G hG.isBerge (withMinors G A B C D C) D b
      (fun d hd => hK.complete_B_D hb hd)
      fun x hx => not_adj_of_mem_withMinors hG hcube hb hx).2 u v r hu hv huv hr hrD
    rw [Nat.not_odd_iff_even] at hr' ⊢
    exact (Nat.even_add.mp heven).mp hr'
  refine ⟨fun u v p hu hv huv hp hint hodd => ?_, hantipath⟩
  -- an odd path has the form `u-c-d-v`, and then `c-v-u-d` is an antipath
  obtain ⟨c, d, rfl, -⟩ := exists_odd_antipath_of_odd_path hG hp hodd
    (hp.two_le_pathLength_of_odd_of_not_adj hodd huv)
    (anticonnectedSet_union_of_anticomplete hK.anticomplete_A_D hK.nonempty_A hK.nonempty_D)
    (fun w hw => not_vertexComplete_of_mem_withMinors hK (hint w hw))
    (fun x hx => (hcomp hx hu).symm) fun x hx => (hcomp hx hv).symm
  exact hantipath c d [c, v, u, d] (hint c (by simp [interior])) (hint d (by simp [interior]))
    (isPathList_four_iff.mp hp.isPathList).2.1 ⟨hp.isPathList.compl_four, rfl, rfl⟩
    (by simp [interior, hu, hv]) ⟨1, rfl⟩

/-! ### The sides that a component sees -/

/-- Let `(A, B, C, D)` be a maximal cube in a graph `G` in `F₅` that admits no balanced skew
partition. Then no anticomponent of the major vertices is complete to `A ∪ D`. -/
theorem IsMajorAnticomponent.not_isCompleteBetween_ad [Finite V]
    (hY₁ : IsMajorAnticomponent G A B C D Y₁) (h : CubeSetup G A B C D) :
    ¬ G.IsCompleteBetween (A ∪ D) Y₁ := by
  intro hcomp
  have hG := h.toInF5
  have hcube := h.toMaximalCube
  have hK := h.toIsCube
  obtain ⟨b, hb⟩ := hK.nonempty_B
  have hbK : b ∈ A ∪ B ∪ C ∪ D := Or.inl (Or.inl (Or.inr hb))
  refine h.not_admitsBalancedSkewPartition (balancedSkewPartition_of_anticomponent hG hcube hY₁
    (S := A ∪ D) (L := withMinors G A B C D C) (hK.nonempty_A.mono Set.subset_union_left) hcomp
    (hK.nonempty_C.mono Set.subset_union_left) (Set.disjoint_left.mpr fun x hx hxL => ?_)
    (fun x hx hxmajor => ?_) (fun x hx v hv => mem_withMinors_of_adj hx hv)
    (fun x hx v hv hxv => ?_)
    ⟨b, hbK, ?_⟩ (Or.inr (isBalanced_withMinors hG hcube hcomp)))
  · rcases mem_or_minor_of_mem_withMinors hxL with hxC | hxF
    · exact hx.elim (fun hx => Set.disjoint_left.mp hK.disjoint_A_C hx hxC)
        fun hx => Set.disjoint_left.mp hK.disjoint_C_D hxC hx
    · exact hxF.notMem (hx.elim (fun hx => Or.inl (Or.inl (Or.inl hx))) Or.inr)
  · rcases mem_or_minor_of_mem_withMinors hx with hxC | hxF
    exacts [hxmajor.notMem (Or.inl (Or.inr hxC)), hK.not_minorForCube_of_majorForCube hxmajor hxF]
  · rcases hv with ((hv | hv) | hv) | hv
    exacts [Or.inl (Or.inl hv), (not_adj_of_mem_withMinors hG hcube hv hx hxv.symm).elim,
      Or.inr (Or.inl hv), Or.inl (Or.inr hv)]
  · rintro ((hbA | hbD) | hbL)
    · exact Set.disjoint_left.mp hK.disjoint_A_B hbA hb
    · exact Set.disjoint_left.mp hK.disjoint_B_D hb hbD
    · rcases mem_or_minor_of_mem_withMinors hbL with hbC | hbF
      exacts [Set.disjoint_left.mp hK.disjoint_B_C hb hbC, hbF.notMem hbK]

/-- Under the same assumptions, every component of the minor vertices sees some vertex of `B ∪ D`.
By taking complements, this follows from the result on anticomponents. -/
private theorem IsMinorComponent.exists_adj_bd [Finite V] (hF₁ : IsMinorComponent G A B C D F₁)
    (h : CubeSetup G A B C D) : ∃ v ∈ B ∪ D, ∃ x ∈ F₁, G.Adj v x := by
  by_contra! hBD
  refine (h.toIsCube.isMajorAnticomponent_compl_iff.mpr hF₁).not_isCompleteBetween_ad h.compl
    fun v hv x hx => ⟨fun hvx => ?_, hBD v hv.symm x hx⟩
  exact (hF₁.minor hx).notMem (hvx ▸ hv.elim Or.inr fun hv => Or.inl (Or.inl (Or.inr hv)))

/-- Let `(A, B, C, D)` be a maximal cube in a graph `G` in `F₅` that admits no balanced skew
partition, and let `F₁` be a component of the minor vertices. Then `F₁` sees both `A` and `B` and no
vertex of `C ∪ D`, or it sees both `C` and `D` and no vertex of `A ∪ B`. -/
theorem IsMinorComponent.sides [Finite V] (hF₁ : IsMinorComponent G A B C D F₁)
    (h : CubeSetup G A B C D) :
    (G.IsAntiCompleteBetween (C ∪ D) F₁ ∧ (∃ a ∈ A, ∃ x ∈ F₁, G.Adj a x) ∧
        ∃ b ∈ B, ∃ x ∈ F₁, G.Adj b x) ∨
      (G.IsAntiCompleteBetween (A ∪ B) F₁ ∧ (∃ c ∈ C, ∃ x ∈ F₁, G.Adj c x) ∧
        ∃ d ∈ D, ∃ x ∈ F₁, G.Adj d x) := by
  have hK := h.toIsCube
  -- some `p ∈ A ∪ C` and some `q ∈ B ∪ D` see `F₁`, and all such pairs are adjacent
  obtain ⟨q, hq, hqF₁⟩ := hF₁.exists_adj_bd h
  obtain ⟨p, hp, hpF₁⟩ := (hK.isMinorComponent_swap_iff.mpr hF₁).exists_adj_bd h.swap
  have hadj : ∀ p ∈ A ∪ C, ∀ q ∈ B ∪ D, (∃ x ∈ F₁, G.Adj p x) → (∃ x ∈ F₁, G.Adj q x) →
      G.Adj p q := fun p hp q hq => hF₁.adj h.toInF5 h.toMaximalCube hp hq
  have hAD := hK.anticomplete_A_D
  have hCB := hK.anticomplete_B_C.symm
  rcases hp with ha | hc <;> rcases hq with hb | hd
  · refine Or.inl ⟨?_, ⟨p, ha, hpF₁⟩, q, hb, hqF₁⟩
    rintro v (hv | hv) x hx hvx
    · exact hCB hv hb (hadj v (Or.inr hv) q (Or.inl hb) ⟨x, hx, hvx⟩ hqF₁)
    · exact hAD ha hv (hadj p (Or.inl ha) v (Or.inr hv) hpF₁ ⟨x, hx, hvx⟩)
  · exact (hAD ha hd (hadj p (Or.inl ha) q (Or.inr hd) hpF₁ hqF₁)).elim
  · exact (hCB hc hb (hadj p (Or.inr hc) q (Or.inl hb) hpF₁ hqF₁)).elim
  · refine Or.inr ⟨?_, ⟨p, hc, hpF₁⟩, q, hd, hqF₁⟩
    rintro v (hv | hv) x hx hvx
    · exact hAD hv hd (hadj v (Or.inl hv) q (Or.inr hd) ⟨x, hx, hvx⟩ hqF₁)
    · exact hCB hc hv (hadj p (Or.inr hc) v (Or.inl hv) hpF₁ ⟨x, hx, hvx⟩)

/-- Let `(A, B, C, D)` be a maximal cube in a graph `G` in `F₅` that admits no balanced skew
partition. Then every anticomponent of the major vertices is complete to `A ∪ B` or to `C ∪ D`. -/
theorem IsMajorAnticomponent.sides [Finite V] (hY₁ : IsMajorAnticomponent G A B C D Y₁)
    (h : CubeSetup G A B C D) :
    G.IsCompleteBetween (A ∪ B) Y₁ ∨ G.IsCompleteBetween (C ∪ D) Y₁ := by
  have hcompl : ∀ v ∈ A ∪ B ∪ C ∪ D, ∀ y ∈ Y₁, ¬ Gᶜ.Adj v y → G.Adj v y := fun v hv y hy h =>
    not_not.mp fun h' => h ⟨fun hvy => (hY₁.major hy).notMem (hvy ▸ hv), h'⟩
  refine ((h.toIsCube.isMinorComponent_compl_iff.mpr hY₁).sides h.compl).imp
    (fun h v hv y hy => hcompl v (Or.inl (Or.inl hv)) y hy (h.1 hv hy))
    fun h v hv y hy => hcompl v ?_ y hy (h.1 hv.symm hy)
  exact hv.elim (fun hv => Or.inl (Or.inr hv)) Or.inr

end PaperLib.PerfectGraph
