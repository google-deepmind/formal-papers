/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominantVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominanceViaTriangles
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominantOutsideLineGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.PrismThroughBranch
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.MajorAnticonnectedSaturates
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# The end cliques are nearly complete

This file starts the proof of the overshadowed appearance theorem. For an odd branch of length at
least three and an anticonnected set `Y` of dominant vertices, at most one vertex of each end clique
is not `Y`-complete.

## Main results

* `endCliques_not_complete_subsingleton`: each end clique has at most one vertex outside `X`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

private theorem isBranch_reverse {W : Type*} {H : SimpleGraph W} {q : List W}
    (hq : IsBranch H q) : IsBranch H q.reverse := by
  refine ⟨isTrackList_reverse hq.1, ?_, ?_⟩
  · intro v hv
    exact hq.2.1 v (mem_interior_reverse.mp hv)
  · intro q' hq' hq'int hsub hverts
    have hsub' : trackEdges q ⊆ trackEdges q' := by
      simpa [trackEdges_reverse] using hsub
    have hverts' : ∀ v ∈ q, v ∈ q' := by
      intro v hv
      exact hverts v (by simpa using hv)
    have heq := hq.2.2 q' hq' hq'int hsub' hverts'
    simpa [trackEdges_reverse] using heq

private theorem two_missing_contradicts_saturation {V : Type*} [Finite V]
    {a b c x z : V} {X : Set V}
    (hsat : 2 ≤ (({a, b, c} : Set V) ∩ X).ncard)
    (hx : x ∈ ({a, b, c} : Set V)) (hz : z ∈ ({a, b, c} : Set V))
    (hxz : x ≠ z) (hxX : x ∉ X) (hzX : z ∉ X) : False := by
  classical
  have hpairsub : ({x, z} : Set V) ⊆ ({a, b, c} : Set V) := by
    rintro u (rfl | rfl)
    · exact hx
    · exact hz
  have hdiff := Set.ncard_sdiff hpairsub
  have hpaircard := Set.ncard_pair hxz
  have hbc := Set.ncard_insert_le b ({c} : Set V)
  have habc := Set.ncard_insert_le a ({b, c} : Set V)
  have hrestcard : (({a, b, c} : Set V) \ {x, z}).ncard ≤ 1 := by
    simp only [Set.ncard_singleton] at hbc
    omega
  have hsub : ({a, b, c} : Set V) ∩ X ⊆ ({a, b, c} : Set V) \ {x, z} := by
    rintro u ⟨hu, huX⟩
    refine ⟨hu, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor
    · intro hux
      exact hxX (hux ▸ huX)
    · intro huz
      exact hzX (huz ▸ huX)
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

/-- Let `B` be an odd branch of length at least three with ends `c₁` and `c₂`, and let `Y` be a
nonempty anticonnected set of vertices dominant for the two end cliques. Then in each end clique at
most one vertex is not `Y`-complete. -/
theorem endCliques_not_complete_subsingleton {V U W : Type*} [Finite V] [Finite U] [Finite W]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (H : SimpleGraph W) (K : Set V) (φ : H.lineGraph ≃g G.induce K)
    (happ : IsAppearance G J H K)
    (B : List W) (c₁ c₂ : W)
    (hbranch : IsBranch H B) (hfrom : IsTrackFrom H B c₁ c₂)
    (hodd : Odd (pathLength B)) (hlen : 3 ≤ pathLength B)
    (Y : Set V) (hYanti : AnticonnectedSet G Y)
    (hYdom : ∀ y ∈ Y, IsDominantFor G (vertexStar G H K φ c₁) (vertexStar G H K φ c₂) y) :
    (vertexStar G H K φ c₁ \ {x : V | VertexComplete G x Y}).Subsingleton ∧
      (vertexStar G H K φ c₂ \ {x : V | VertexComplete G x Y}).Subsingleton := by
  classical
  have side : ∀ (D : List W) (d₁ d₂ : W),
      IsBranch H D → IsTrackFrom H D d₁ d₂ → Odd (pathLength D) →
      3 ≤ pathLength D →
      (∀ y ∈ Y, IsDominantFor G (vertexStar G H K φ d₁) (vertexStar G H K φ d₂) y) →
      (vertexStar G H K φ d₁ \ {x : V | VertexComplete G x Y}).Subsingleton := by
    intro D d₁ d₂ hD hDf hDodd hDlen hdom
    obtain ⟨hdne, hd₁, hd₂, -⟩ :=
      branchEnds_ne_and_not_adj
        J hJ H happ.isBipartiteSubdivision.1 D d₁ d₂ hD hDf (by omega)
    obtain ⟨r₁, r₂, hr₁, hr₂, _hr₁R, _hr₂R, hprisms⟩ :=
      exists_prism_through_branch
        G J hJ H K φ happ D d₁ d₂ hD hDf hDodd hDlen
    have hYoutside : ∀ y ∈ Y, y ∉ K := by
      intro y hy
      exact dominant_not_mem_appearance
        G J hJ H K φ happ D d₁ d₂ hD hDf hDlen y (hdom y hy)
    rintro x ⟨hxN, hxX⟩ z ⟨hzN, hzX⟩
    by_contra hxz
    have hextra (u : V) (huN : u ∈ vertexStar G H K φ d₁) (hur : u ≠ r₁) :
        ∃ w ∈ vertexStar G H K φ d₁, w ≠ r₁ ∧ w ≠ u := by
      by_contra hno
      have hsub : vertexStar G H K φ d₁ ⊆ ({r₁, u} : Set V) := by
        intro w hw
        by_cases hwr : w = r₁
        · exact Or.inl hwr
        by_cases hwu : w = u
        · exact Or.inr hwu
        · exact (hno ⟨w, hw, hwr, hwu⟩).elim
      have hncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      have hthree := three_le_nset_ncard G H K φ d₁
          hd₁
      rw [Set.ncard_pair (Ne.symm hur)] at hncard
      omega
    obtain ⟨a₁, a₂, ha₁, ha₂, ha₁r, ha₂r, ha₁a₂, hxtri, hztri⟩ :
        ∃ a₁ a₂ : V,
          a₁ ∈ vertexStar G H K φ d₁ ∧ a₂ ∈ vertexStar G H K φ d₁ ∧
          a₁ ≠ r₁ ∧ a₂ ≠ r₁ ∧ a₁ ≠ a₂ ∧
          x ∈ ({a₁, a₂, r₁} : Set V) ∧ z ∈ ({a₁, a₂, r₁} : Set V) := by
      by_cases hxr : x = r₁
      · have hzr : z ≠ r₁ := by
          intro h
          exact hxz (hxr.trans h.symm)
        obtain ⟨w, hwN, hwr, hwz⟩ := hextra z hzN hzr
        exact ⟨z, w, hzN, hwN, hzr, hwr, Ne.symm hwz, by simp [hxr], by simp⟩
      · by_cases hzr : z = r₁
        · obtain ⟨w, hwN, hwr, hwx⟩ := hextra x hxN hxr
          exact ⟨x, w, hxN, hwN, hxr, hwr, Ne.symm hwx, by simp, by simp [hzr]⟩
        · exact ⟨x, z, hxN, hzN, hxr, hzr, hxz, by simp, by simp⟩
    obtain ⟨b₁, b₂, P₁, P₂, R, hb₁, hb₂, hform,
        hP₁even, hP₂even, hReven, hP₁len, hP₂len, hRlen,
        hP₁K, hP₂K, hRK⟩ :=
      hprisms a₁ a₂ ha₁ ha₂ ha₁r ha₂r ha₁a₂
    have hP₁out : ∀ v ∈ P₁, v ∉ Y := by
      intro v hv hvY
      exact hYoutside v hvY (hP₁K v hv)
    have hP₂out : ∀ v ∈ P₂, v ∉ Y := by
      intro v hv hvY
      exact hYoutside v hvY (hP₂K v hv)
    have hRout : ∀ v ∈ R, v ∉ Y := by
      intro v hv hvY
      exact hYoutside v hvY (hRK v hv)
    have hmajor : ∀ y ∈ Y, MajorForPrism G ![a₁, a₂, r₁] ![b₁, b₂, r₂] y := by
      intro y hy
      have htri := (isDominantFor_iff_triangles
        φ hd₁ hd₂ y).mp (hdom y hy)
      unfold MajorForPrism SaturatesPrism
      constructor
      · simpa using htri.1 a₁ ha₁ a₂ ha₂ r₁ hr₁
          ha₁a₂ ha₁r ha₂r
      · have hb₁b₂ : b₁ ≠ b₂ := (hform.2.1 0 1 (by decide)).ne
        have hb₁r₂ : b₁ ≠ r₂ := (hform.2.1 0 2 (by decide)).ne
        have hb₂r₂ : b₂ ≠ r₂ := (hform.2.1 1 2 (by decide)).ne
        simpa using htri.2 b₁ hb₁ b₂ hb₂ r₂ hr₂
          hb₁b₂ hb₁r₂ hb₂r₂
    have hsat := saturatesPrism_of_major_anticonnected
      G hG Y hYanti ![a₁, a₂, r₁] ![b₁, b₂, r₂] P₁ P₂ R hform
      hP₁out hP₂out hRout (by omega) (by omega) (by omega) hmajor
    exact two_missing_contradicts_saturation hsat.1 hxtri hztri hxz hxX hzX
  refine ⟨side B c₁ c₂ hbranch hfrom hodd hlen hYdom, ?_⟩
  have hbranchRev : IsBranch H B.reverse := isBranch_reverse hbranch
  have hfromRev : IsTrackFrom H B.reverse c₂ c₁ :=
    isTrackFrom_reverse hfrom
  have hoddRev : Odd (pathLength B.reverse) := by
    simpa [pathLength] using hodd
  have hlenRev : 3 ≤ pathLength B.reverse := by
    simpa [pathLength] using hlen
  apply side B.reverse c₂ c₁ hbranchRev hfromRev hoddRev hlenRev
  intro y hy
  exact ⟨(hYdom y hy).2, (hYdom y hy).1⟩

end PaperLib.PerfectGraph
