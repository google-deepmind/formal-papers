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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominantVertices
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.RungSystem
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.EvenPrisms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.RungPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungChoices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.RungReplacement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.ThreeTracksFromEdge
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import Mathlib.Tactic.TypeStar

/-!
# Dominance does not change with one rung

Let `R` and `R'` be two rung systems of a 3-connected graph `J` in a Berge graph `G` that differ
only in the rung of one edge of `J`. Let `c₁c₂` be an edge of `J` whose rungs in both systems have
positive even length. If the set at `c₁` or the set at `c₂` is the same in both systems, then the
two systems have the same dominant vertices for these sets. Suppose that the set at `c₂` is the
same, and that a dominant vertex `y` for `R` is not adjacent to two vertices `x` and `z` in the new
set at `c₁`. Then `x` is on the new rung. Three tracks of `J` give an even prism for each of the two
systems, and these prisms differ in one path only. The theorem on rung replacement in an even prism
says that `y` is adjacent to `x` or `z`.

## Main results

* `IsEvenRung.isDominantFor_of_rung_changed`: dominant vertices stay dominant

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 7.5)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U : Type*} [Finite U] {G : SimpleGraph V} {J : SimpleGraph U}
  {R R' : U → U → List V} {c₁ c₂ i j : U} {y : V}

/-- Suppose that two rung systems `R` and `R'` differ only in the rung of `ij`, and have the same
set at `c₂`. If `y` is dominant for the sets at `c₁` and `c₂` in `R`, then `y` is adjacent to all
but at most one vertex in the set at `c₁` in `R'`. -/
private theorem subsingleton_diff_of_rung_changed (hG : IsBerge G) (hJ : J.IsVertexConnected 3)
    (hR : IsEvenRung G J R c₁ c₂) (hR' : IsRungSystem G J R') (hpos' : 1 ≤ pathLength (R' c₁ c₂))
    (hsame : ∀ a b, J.Adj a b → s(a, b) ≠ s(i, j) → R' a b = R a b)
    (hN : rungHeads J R' c₂ = rungHeads J R c₂)
    (hy : IsDominantFor G (rungHeads J R c₁) (rungHeads J R c₂) y) :
    (rungHeads J R' c₁ \ G.neighborSet y).Subsingleton := by
  have hc := hR.adj
  -- it is enough to treat a vertex on the changed rung and a vertex on another rung
  have key : ∀ {x z x' z'}, J.Adj c₁ x' → (R' c₁ x').head? = some x → J.Adj c₁ z' →
      (R' c₁ z').head? = some z → x ≠ z → s(c₁, x') = s(i, j) → G.Adj y x ∨ G.Adj y z := by
    intro x z x' z' hx' hx hz' hz hxz he
    have hxN : x ∈ rungHeads J R' c₁ := ⟨x', hx', hx⟩
    have hzN : z ∈ rungHeads J R' c₁ := ⟨z', hz', hz⟩
    have hxR := List.mem_of_mem_head? hx
    obtain ⟨p, hp, hedges, hmeet, hpx, hpz, hedge⟩ := exists_three_tracks_of_two_edges hJ hc hx' hz'
      (hR'.ne_of_mem_rungHeads hx' hxN hzN hxz hxR (List.mem_of_mem_head? hz))
    obtain ⟨a, b, a', b', h, hpar, h', ha, hb, ha', hb', hends⟩ :=
      hR.exists_two_isPrism_of_tracks hR' hG hpos' hsame hp hedges hmeet hedge
        (he ▸ hpx)
    -- the ends of the first paths in the set at `c₂` agree as well
    have hb0 : b' 0 = b 0 := by
      refine hR'.eq_of_mem_rungPath (hp 0) hc.ne (Or.inr rfl) (h'.b_mem 0) ?_
        (hb' 0) (hN ▸ hb 0)
      obtain ⟨w, hw, hbw⟩ := exists_mem_of_mem_rungHeads (hN ▸ hb 0)
      refine (hR'.mem_rungPath_iff (hp 0).isTrackList).mpr ⟨c₂, w, ?_, hbw⟩
      by_cases hew : s(c₂, w) = s(i, j)
      · exact hew.trans he.symm ▸ hpx
      · obtain ⟨e, f, hef, hbR⟩ :=
          (hR.mem_rungPath_iff (hp 0).isTrackList).mp (h.b_mem 0)
        exact hR.edge_eq ((hp 0).isTrackList.trackEdges_subset_edgeSet hef) hw hbR
          (hsame c₂ w hw hew ▸ hbw) ▸ hef
    have ha0 : a' 0 = x := hR'.eq_of_mem_rungPath (hp 0) hc.ne (Or.inl rfl)
      (h'.a_mem 0)
      ((hR'.mem_rungPath_iff (hp 0).isTrackList).mpr ⟨c₁, x', hpx, hxR⟩) (ha' 0) hxN
    have ha1 : a 1 = z := by
      have hz₀ : (R c₁ z').head? = some z := hsame c₁ z' hz' (fun h =>
        Set.disjoint_left.mp (hedges 0 1 (by decide)) hpx (he.trans h.symm ▸ hpz)) ▸ hz
      exact hR.eq_of_mem_rungPath (hp 1) hc.ne (Or.inl rfl) (h.a_mem 1)
        ((hR.mem_rungPath_iff (hp 1).isTrackList).mpr ⟨c₁, z', hpz, List.mem_of_mem_head? hz₀⟩)
        (ha 1) ⟨z', hz', hz₀⟩
    have hbb : b' = b := funext fun k => by
      by_cases hk : k = 0
      exacts [hk ▸ hb0, (hends k hk).2.1]
    rw [hbb] at h'
    have hy' := IsEvenPrism.majorForPrism_of_replaced ⟨h, hpar⟩ h' hG (m := 0)
      (fun l hl => (hends l hl).1)
      (fun l hl => (hends l hl).2.2) (hy.majorForPrism h ha hb)
    exact (hy'.adj_a (i := 0) (j := 1) (by decide)).imp (ha0 ▸ ·) fun h =>
      ha1 ▸ (hends 1 (by decide)).1 ▸ h
  rintro x ⟨⟨x', hx', hx⟩, hxy⟩ z ⟨⟨z', hz', hz⟩, hzy⟩
  by_contra hxz
  by_cases hex : s(c₁, x') = s(i, j)
  · exact (key hx' hx hz' hz hxz hex).elim hxy hzy
  by_cases hez : s(c₁, z') = s(i, j)
  · exact (key hz' hz hx' hx (Ne.symm hxz) hez).elim hzy hxy
  exact hxz (hy.1 ⟨⟨x', hx', hsame c₁ x' hx' hex ▸ hx⟩, hxy⟩
    ⟨⟨z', hz', hsame c₁ z' hz' hez ▸ hz⟩, hzy⟩)

/-- Let `R` and `R'` be rung systems of a 3-connected graph `J` in a Berge graph `G` that differ
only in the rung of `ij`. Let the rung of the edge `c₁c₂` have positive length in both systems and
even length in `R`, and let the set at `c₁` or the set at `c₂` be the same in both systems. Then
every dominant vertex for the sets at `c₁` and `c₂` in `R` is dominant for these sets in `R'`. -/
theorem IsEvenRung.isDominantFor_of_rung_changed (hG : IsBerge G) (hJ : J.IsVertexConnected 3)
    (hR : IsEvenRung G J R c₁ c₂) (hR' : IsRungSystem G J R') (hpos' : 1 ≤ pathLength (R' c₁ c₂))
    (hsame : ∀ a b, J.Adj a b → s(a, b) ≠ s(i, j) → R' a b = R a b)
    (hN : rungHeads J R' c₁ = rungHeads J R c₁ ∨ rungHeads J R' c₂ = rungHeads J R c₂)
    (hy : IsDominantFor G (rungHeads J R c₁) (rungHeads J R c₂) y) :
    IsDominantFor G (rungHeads J R' c₁) (rungHeads J R' c₂) y := by
  rcases hN with hN | hN
  · exact ⟨hN ▸ hy.1, subsingleton_diff_of_rung_changed hG hJ hR.symm hR'
      (hR'.rungChoice.pathLength_symm hR.adj ▸ hpos') hsame hN hy.symm⟩
  · exact ⟨subsingleton_diff_of_rung_changed hG hJ hR hR' hpos' hsame hN hy, hN ▸ hy.2⟩

end PaperLib.PerfectGraph
