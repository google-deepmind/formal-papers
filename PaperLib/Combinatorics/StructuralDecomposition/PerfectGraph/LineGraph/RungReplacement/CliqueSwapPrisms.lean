/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.RungReplacement.BranchDeletion
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.RungReplacement.DominanceUnderCliqueSwap
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.TrackRung
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.RungReplacement.AppearanceCliqueFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.RungReplacement.ReplacementPathParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.RungReplacement.ReplacementPrismPair
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.RungReplacement.SharedEndCliqueSwap
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.WindowEdgeStructure
import Mathlib.Tactic.TypeStar

/-!
# Parity and matched prisms for a rung replacement

This file gives the two geometric inputs of a rung replacement in the overshadowed appearance
argument. The replacing path has the parity of the old rung, so the new host graph is still
bipartite. Each changed end clique comes with two prisms related by rung replacement.

## Main results

* `rung_replacement_parity_of_berge`: the replacing path has the parity of the old rung
* `distinguished_branch_single_clique_swap`: matched prisms when the distinguished rung is replaced
* `shared_end_single_clique_swap`: matched prisms when a branch with a shared end is replaced

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- A path that replaces the rung of a branch, attached as in the first replacement pattern, has the
parity of that rung. A second track between the ends of the branch closes the path into a hole,
which is even since `G` is Berge. -/
theorem rung_replacement_parity_of_berge {V U W : Type*} [Finite V] [Finite U] [Finite W]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (H : SimpleGraph W) (K : Set V) (φ : H.lineGraph ≃g G.induce K)
    (happ : IsAppearance G J H K)
    (t : List W) (b₁ b₂ : W) (hb₁ : b₁ ∈ branchVertices H) (hb₂ : b₂ ∈ branchVertices H)
    (ht : IsBranch H t) (htf : IsTrackFrom H t b₁ b₂) (h2 : 2 ≤ t.length)
    (r₁ r₂ : V)
    (hr₁ : NSet G H K φ b₁ ∩ {x : V | x ∈ trackRung φ t ht.1} = {r₁})
    (hr₂ : NSet G H K φ b₂ ∩ {x : V | x ∈ trackRung φ t ht.1} = {r₂})
    (R' : List V) (r₁' r₂' : V) (hR' : IsPathFrom G R' r₁' r₂') (hne : r₁' ≠ r₂')
    (hdisj : ∀ x ∈ R', x ∈ K → x ∈ trackRung φ t ht.1)
    (hboundary : ∀ x ∈ R', ∀ y ∈ K, y ∉ trackRung φ t ht.1 →
      (G.Adj x y ↔ (x = r₁' ∧ y ∈ NSet G H K φ b₁ \ {r₁}) ∨
        (x = r₂' ∧ y ∈ NSet G H K φ b₂ \ {r₂}))) :
    Even (pathLength R') ↔ Even (pathLength (trackRung φ t ht.1)) :=
  haveI := Fintype.ofFinite V
  haveI := Fintype.ofFinite W
  open scoped Classical in
  parity_from_return_track
    G hG hJ K φ happ t b₁ b₂ hb₁ hb₂ ht htf h2 r₁ r₂ hr₁ hr₂ R' r₁' r₂' hR' hne hdisj hboundary

/-- When the replaced branch is the distinguished branch, the clique at `c₁` loses the rung end `r₁`
and gains the end `p₁` of the new path. For each pair of other vertices of the clique there are two
prisms, one through the old rung and one through the new path, related by rung replacement. -/
theorem distinguished_branch_single_clique_swap {V U W : Type*} [Finite V] [Finite U]
    [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (H : SimpleGraph W) (K : Set V) (φ : H.lineGraph ≃g G.induce K)
    (happ : IsAppearance G J H K)
    (B : List W) (c₁ c₂ : W) (hbranch : IsBranch H B) (hfrom : IsTrackFrom H B c₁ c₂)
    (hodd : Odd (trackLength B)) (hlen : 3 ≤ trackLength B)
    (r₁ r₂ p₁ : V)
    (hr₁ : NSet G H K φ c₁ ∩ {x : V | x ∈ trackRung φ B hbranch.1} = {r₁})
    (hr₂ : NSet G H K φ c₂ ∩ {x : V | x ∈ trackRung φ B hbranch.1} = {r₂})
    (hp₁K : p₁ ∉ K)
    (R' : List V) (hR' : IsPathFrom G R' p₁ r₂)
    (hboundary : ∀ x ∈ R', ∀ y ∈ K, y ∉ trackRung φ B hbranch.1 →
      (G.Adj x y ↔ (x = p₁ ∧ y ∈ NSet G H K φ c₁ \ {r₁}) ∨
        (x = r₂ ∧ y ∈ NSet G H K φ c₂ \ {r₂})))
    (hR'even : Even (pathLength R')) (hR'len : 2 ≤ pathLength R') :
    SingleCliqueSwap G (NSet G H K φ c₁) (NSet G H K φ c₂)
      ((NSet G H K φ c₁ \ {r₁}) ∪ {p₁}) := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  classical
  have hr₁N : r₁ ∈ NSet G H K φ c₁ := by
    have : r₁ ∈ NSet G H K φ c₁ ∩ {v : V | v ∈ trackRung φ B hbranch.1} := by rw [hr₁]; rfl
    exact this.1
  have hr₂N : r₂ ∈ NSet G H K φ c₂ := by
    have : r₂ ∈ NSet G H K φ c₂ ∩ {v : V | v ∈ trackRung φ B hbranch.1} := by rw [hr₂]; rfl
    exact this.1
  have hp₁N₁ : p₁ ∉ NSet G H K φ c₁ := fun h =>
    hp₁K (nset_subset_K G H K φ c₁ h)
  have hpair := swap_prism_pair
    G J hJ H K φ happ B c₁ c₂ hbranch hfrom hodd hlen r₁ r₂ p₁ hr₁ hr₂ hp₁K
    R' hR' hboundary
  refine ⟨r₁, p₁, r₁, p₁, hr₁N, Or.inr rfl, hr₁N, Or.inr rfl, rfl, ?_, ?_, ?_⟩
  · ext v
    constructor
    · intro hv
      by_cases hvr : v = r₁
      · exact Or.inr hvr
      · exact Or.inl ⟨Or.inl ⟨hv, hvr⟩, fun hc => hp₁N₁ ((show v = p₁ from hc) ▸ hv)⟩
    · rintro (⟨hv, hvp⟩ | hv)
      · rcases hv with h | h
        · exact h.1
        · exact absurd h hvp
      · exact (show v = r₁ from hv) ▸ hr₁N
  · intro x hx z hz hxz _
    obtain ⟨bb, Rg, P₁, P₂, hbb0, hbb1, hbb2, hne01, hne02, hne12, hprism1,
      hevRg, hevP₁, hevP₂, hlRg, hlP₁, hlP₂, hRgfrom, hprism2⟩ := hpair x z hx hz hxz
    exact ⟨bb, Rg, P₁, P₂, R', hbb0 ▸ hr₂N, hbb1, hbb2, hne01, hne02, hne12, hprism1,
      hevRg, hevP₁, hevP₂, hlRg, hlP₁, hlP₂, hbb0 ▸ hR', hprism2⟩
  · intro x hx z hz hxz _
    have hconv : ∀ w : V, w ∈ ((NSet G H K φ c₁ \ {r₁}) ∪ {p₁}) \ {p₁} →
        w ∈ NSet G H K φ c₁ \ {r₁} := by
      rintro w ⟨hw, hwp⟩
      rcases hw with h | h
      · exact h
      · exact absurd h hwp
    obtain ⟨bb, Rg, P₁, P₂, hbb0, hbb1, hbb2, hne01, hne02, hne12, hprism1,
      hevRg, hevP₁, hevP₂, hlRg, hlP₁, hlP₂, hRgfrom, hprism2⟩ :=
      hpair x z (hconv x hx) (hconv z hz) hxz
    exact ⟨bb, R', P₁, P₂, Rg, hbb0 ▸ hr₂N, hbb1, hbb2, hne01, hne02, hne12, hprism2,
      hR'even, hevP₁, hevP₂, hR'len, hlP₁, hlP₂, hbb0 ▸ hRgfrom, hprism1⟩

/-- When the replaced branch is a different branch that shares the end `c₁` with the distinguished
branch, only the clique at `c₁` changes. It loses the rung end `r` and gains `p`, and the two
changes come with prisms related by rung replacement. -/
theorem shared_end_single_clique_swap {V U W : Type*} [Finite V] [Finite U]
    [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (H : SimpleGraph W) (K : Set V) (φ : H.lineGraph ≃g G.induce K)
    (happ : IsAppearance G J H K)
    (B : List W) (c₁ c₂ : W) (hbranch : IsBranch H B) (hfrom : IsTrackFrom H B c₁ c₂)
    (hodd : Odd (trackLength B)) (hlen : 3 ≤ trackLength B)
    (t : List W) (b₁ b₂ : W) (ht : IsBranch H t) (htf : IsTrackFrom H t b₁ b₂)
    (hne : trackEdges t ≠ trackEdges B)
    (Rt : List V) (hRt : IsPathList G Rt) (hRtset : {x : V | x ∈ Rt} = rungSet G H K φ t)
    (r₁ r₂ s₁ s₂ : V)
    (hr₁ : NSet G H K φ b₁ ∩ {x : V | x ∈ Rt} = {r₁})
    (hr₂ : NSet G H K φ b₂ ∩ {x : V | x ∈ Rt} = {r₂})
    (R' : List V) (hR' : IsPathFrom G R' s₁ s₂)
    (hdisj : ∀ x ∈ R', x ∈ K → x ∈ Rt)
    (hbdry : ∀ x ∈ R', ∀ y ∈ K, y ∉ Rt →
      (G.Adj x y ↔ (x = s₁ ∧ y ∈ NSet G H K φ b₁ \ {r₁}) ∨
        (x = s₂ ∧ y ∈ NSet G H K φ b₂ \ {r₂})))
    (hpar : Even (pathLength R') ↔ Even (pathLength Rt))
    (r p : V) (hpK : p ∉ K)
    (hshared : (c₁ = b₁ ∧ r = r₁ ∧ p = s₁) ∨ (c₁ = b₂ ∧ r = r₂ ∧ p = s₂)) :
    SingleCliqueSwap G (NSet G H K φ c₁) (NSet G H K φ c₂)
      ((NSet G H K φ c₁ \ {r}) ∪ {p}) := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  classical
  rcases hshared with ⟨hc, hrr, hpp⟩ | ⟨hc, hrr, hpp⟩
  · subst hc; subst hrr; subst hpp
    exact shared_end_swap_normalized
      G J hJ H K φ happ B c₁ c₂ hbranch hfrom hodd hlen t b₂ ht htf hne
      Rt hRt hRtset r r₂ hr₁ hr₂ R' p s₂ hR' hpK hdisj hbdry hpar
  · subst hc; subst hrr; subst hpp
    have ht' : IsBranch H t.reverse := isBranch_list_reverse ht
    have htf' : IsTrackFrom H t.reverse c₁ b₁ := isTrackFrom_reverse htf
    have hne' : trackEdges t.reverse ≠ trackEdges B := by
      rw [trackEdges_reverse]; exact hne
    have hRtset' : {x : V | x ∈ Rt} = rungSet G H K φ t.reverse := by
      rw [hRtset]
      simp only [rungSet, trackEdges_reverse]
    have hR'' : IsPathFrom G R'.reverse p s₁ := isPathFrom_reverse hR'
    have hdisj' : ∀ x ∈ R'.reverse, x ∈ K → x ∈ Rt := fun x hx =>
      hdisj x (List.mem_reverse.mp hx)
    have hbdry' : ∀ x ∈ R'.reverse, ∀ y ∈ K, y ∉ Rt →
        (G.Adj x y ↔ (x = p ∧ y ∈ NSet G H K φ c₁ \ {r}) ∨
          (x = s₁ ∧ y ∈ NSet G H K φ b₁ \ {r₁})) := by
      intro x hx y hy hyR
      rw [hbdry x (List.mem_reverse.mp hx) y hy hyR]
      tauto
    have hpar' : Even (pathLength R'.reverse) ↔ Even (pathLength Rt) := by
      rw [pathLength_reverse]; exact hpar
    exact shared_end_swap_normalized
      G J hJ H K φ happ B c₁ c₂ hbranch hfrom hodd hlen t.reverse b₁ ht' htf' hne'
      Rt hRt hRtset' r r₁ hr₂ hr₁ R'.reverse p s₁ hR'' hpK hdisj' hbdry' hpar'

end PaperLib.PerfectGraph
