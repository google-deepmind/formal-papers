/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.LastTerm.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.HatOrLeap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.HoleLeap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleCatching
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleReflection
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.LastTerm.CenterPath
import Mathlib.Tactic.TypeStar

/-!
# No odd leap path

In the situation of the last-term theorem, this file shows that there is no odd path `u-d-⋯-w` of
length at least five from a term `u ≠ d` to a term `w ≠ d` whose vertices between `d` and `w` are in
`B`. Leaps give such paths. So a path of at least four vertices from `d` through `B` to a member `y`
of `Y` closes to a hole with `z`, and this hole has a hat. The hat is a term that is adjacent to no
vertex of the path except `y`.

## Main results

* `LastTermSetup.exists_not_adj_of_path_to_hub`: some term misses a path to the hub

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {Y X A B : Set V} {z c d u w y : V} {P : List V}

/-- Let `u-d-P` be an odd path of length at least five from the term `u` to the term `w`. Then some
vertex of `P` other than `w` is not in `A` and has a neighbour in `A`. To see this, take a path from
`u` to `w` through `A`. It is even, since `z` closes it to a hole. So an internal vertex of the odd
path is in `A` or has a neighbour in `A`. The internal vertices of the odd path form a connected set
that contains `d`, and `d` is not in `A`. -/
private theorem LastTermSetup.exists_adj_of_odd_path (h : LastTermSetup G Y X A B z c d)
    (hu : u ∈ X ∪ {c}) (hw : w ∈ X ∪ {c}) (hP : IsPathFrom G (u :: d :: P) u w)
    (h4 : 4 ≤ P.length) (hodd : Odd (pathLength (u :: d :: P))) :
    ∃ v ∈ P, v ≠ w ∧ v ∉ A ∧ ∃ a ∈ A, G.Adj v a := by
  have hlen : 2 ≤ pathLength (u :: d :: P) := by rw [pathLength_cons, List.length_cons]; omega
  have hnadj : ¬ G.Adj u w := hP.not_adj_of_two_le_pathLength hlen
  obtain ⟨S, hS, hSA⟩ :=
    h.connectedSet_left.exists_path_interior_in (h.exists_adj_term u hu) (h.exists_adj_term w hw)
  have hSeven : Even (pathLength S) := even_pathLength_of_common_neighbour h.inF7.isBerge hS hnadj
    (h.adj_term u hu) (h.adj_term w hw) fun v hv => h.not_adj v (h.subset (hSA v hv))
  have hd : d ∈ interior (u :: d :: P) :=
    hP.mem_interior_iff.mpr ⟨by simp, h.last_ne hu, h.last_ne hw⟩
  -- The odd path and the even path `S` do not form an odd hole.
  obtain ⟨v, hv, hvA⟩ :
      ∃ v ∈ interior (u :: d :: P), v ∈ A ∨ ∃ a ∈ A, G.Adj v a := by
    rcases exists_mem_interior_or_adj_of_odd_add_pathLength h.inF7.isBerge hP hS
        (fun he => Nat.not_even_iff_odd.mpr hodd ((Nat.even_add.mp he).mpr hSeven)) with
      ⟨v, hv, hvS⟩ | ⟨v, hv, a, haS, hva⟩
    exacts [⟨v, hv, Or.inl (hSA v hvS)⟩, ⟨v, hv, Or.inr ⟨a, hSA a haS, hva⟩⟩]
  obtain ⟨v, hv, hvA, a, ha, hva⟩ :
      ∃ v ∈ interior (u :: d :: P), v ∉ A ∧ ∃ a ∈ A, G.Adj v a := by
    by_cases hvA' : v ∈ A
    · obtain ⟨a, -, ha, b, hb, hbA, hab⟩ :=
        (hP.isPathList.connectedSet_interior.reachableIn subset_rfl hv
          hd).exists_adj_of_mem_of_notMem hvA' fun hdA => h.last_notMem (h.subset hdA)
      exact ⟨b, hb, hbA, a, ha, hab.symm⟩
    · exact ⟨v, hv, hvA', hvA.resolve_left hvA'⟩
  obtain ⟨hvm, hvu, hvw⟩ := hP.mem_interior_iff.mp hv
  have hvd : v ≠ d := fun he => h.not_adj_last a ha (he ▸ hva)
  exact ⟨v, by simpa [hvu, hvd] using hvm, hvw, hvA, a, ha, hva⟩

/-- There is no odd path `u-d-P` of length at least five from a term `u` to a term `w` such that all
vertices of `P` other than `w` are in `B`. Suppose there is one. Some vertex of `P` other than `w`
has a neighbour in `A` and is not in `A`. It is `X`-complete, so `u = c`. Now `P` and `A` catch the
triangle `{z, d, c}`, where `w` is the only neighbour of `z` and the first vertex of `P` is the only
neighbour of `d`. -/
private theorem LastTermSetup.false_of_odd_leap_path [Finite V] (h : LastTermSetup G Y X A B z c d)
    (hu : u ∈ X ∪ {c}) (hw : w ∈ X ∪ {c}) (hP : IsPathFrom G (u :: d :: P) u w)
    (h4 : 4 ≤ P.length) (hodd : Odd (pathLength (u :: d :: P))) (hPB : ∀ v ∈ P, v ≠ w → v ∈ B) :
    False := by
  obtain ⟨v, hvP, hvw, hvA, a, ha, hva⟩ := h.exists_adj_of_odd_path hu hw hP h4 hodd
  obtain ⟨d', hdP, huP, hud⟩ := hP.exists_of_cons (by simp)
  obtain rfl : d = d' := by simpa using hdP.head?_eq
  obtain ⟨f, hfP, hdnP, hdf⟩ := hdP.exists_of_cons (by rintro rfl; simp at h4)
  have hwP : w ∈ P := hfP.ends_mem.2
  have hnP : ∀ v ∈ P, ¬ G.Adj u v := fun v hv huv =>
    ne_of_mem_of_not_mem hv hdnP ((hud v (List.mem_cons_of_mem _ hv)).mp huv)
  obtain rfl : u = c := hu.resolve_left fun huX =>
    hnP v hvP (h.vertexComplete_of_adj v (hPB v hvP hvw) hvA ⟨a, ha, hva⟩ u huX).symm
  have hF : ConnectedSet G ({v | v ∈ P} ∪ A) :=
    hfP.isPathList.connectedSet_setOf_mem.union h.connectedSet_left (Or.inr ⟨v, hvP, a, ha, hva⟩)
  have hzF : ∀ g ∈ {v | v ∈ P} ∪ A, G.Adj z g → g = w := fun g hg hzg => by
    by_contra hgw
    exact h.not_adj g (hg.elim (fun hg => hPB g hg hgw) fun hg => h.subset hg) hzg
  have hdF : ∀ g ∈ {v | v ∈ P} ∪ A, G.Adj d g → g = f := fun g hg hdg =>
    hg.elim (fun hg => (hdf g hg).mp hdg) fun hg => (h.not_adj_last g hg hdg).elim
  have hzF' : z ∉ {v | v ∈ P} ∪ A := fun hz => h.center_notMem
    (hz.elim (fun hz => hPB z hz (h.adj_term w hw).ne) fun hz => h.subset hz)
  have hcatch := catches_of_adj h.adj_last h.adj_center ((hud d (by simp)).mpr rfl).symm hF hzF'
    (fun hd => hd.elim hdnP fun hd => h.last_notMem (h.subset hd))
    (fun hu' => hu'.elim (fun hu' => huP (List.mem_cons_of_mem _ hu')) fun hu' =>
      h.term_notMem hu (h.subset hu'))
    ⟨w, Or.inl hwP, h.adj_term w hw⟩
    ⟨f, Or.inl hfP.ends_mem.1, (hdf f hfP.ends_mem.1).mpr rfl⟩
    ((h.exists_adj_term u hu).imp fun a ha => ⟨Or.inr ha.1, ha.2⟩)
  have hlen : 2 ≤ pathLength P := by unfold pathLength; omega
  rcases cases_of_catches_of_two_unique_neighbours h.inF7 hcatch hzF hdF
      (hfP.ends_ne (one_le_two.trans hlen)).symm with hq | hq | ⟨g, -, hr⟩
  exacts [hnP _ hwP hq, hnP _ hfP.ends_mem.1 hq,
    hfP.not_adj_of_two_le_pathLength hlen hr.reflection_adj₁₂.symm]

/-- Let `L` be a path with at least four vertices from `d` to a member `y` of `Y` whose internal
vertices are in `B`. Then some term is adjacent to no vertex of `L` except possibly `y`. The vertex
`z` closes `L` to a hole, in which `z` and `y` are the only vertices complete to `X ∪ {c}`. So
`X ∪ {c}` has a hat or a leap at the edge `zy`. A leap gives an odd path that does not exist. -/
theorem LastTermSetup.exists_not_adj_of_path_to_hub [Finite V] (h : LastTermSetup G Y X A B z c d)
    (hy : y ∈ Y) {L : List V} (hL : IsPathFrom G L d y) (hLB : ∀ v ∈ interior L, v ∈ B)
    (h4 : 4 ≤ L.length) : ∃ u ∈ X ∪ {c}, ∀ v ∈ L, v ≠ y → ¬ G.Adj u v := by
  obtain ⟨I, rfl⟩ : ∃ I, L = d :: (I ++ [y]) :=
    ⟨_, hL.eq_cons_interior_append fun hd => h.last_notMem_hub (hd ▸ hy)⟩
  rw [interior_cons_append_singleton] at hLB
  simp only [List.length_cons, List.length_append, List.length_nil] at h4
  have hrev : (d :: (I ++ [y])).reverse = y :: (I.reverse ++ [d]) := by simp
  have hC : IsHoleList G (z :: y :: (I.reverse ++ [d])) :=
    hrev ▸ h.isHoleList_cons hL.reverse
      (by rw [pathLength_reverse, pathLength_cons_append_singleton]; omega) (h.center_hub y hy)
      h.adj_last fun v hv => hLB v (by
        rwa [mem_interior_reverse, interior_cons_append_singleton] at hv)
  have hzL : z ∉ d :: (I ++ [y]) := fun hz =>
    (List.nodup_cons.mp hC.nodup).1 (hrev ▸ List.mem_reverse.mpr hz)
  have hmem : ∀ v ∈ z :: y :: (I.reverse ++ [d]), v = z ∨ v = y ∨ v ∈ I ∨ v = d := fun v hv => by
    simpa only [List.mem_cons, List.mem_append, List.mem_reverse, List.not_mem_nil, or_false]
      using hv
  have hCX : ∀ v ∈ z :: y :: (I.reverse ++ [d]), v ∉ X ∪ {c} := fun v hv hvX => by
    rcases hmem v hv with rfl | rfl | hv | rfl
    exacts [G.irrefl (h.adj_term v hvX), h.term_notMem_hub hvX hy, h.term_notMem hvX (hLB v hv),
      h.last_ne hvX rfl]
  have honly : ∀ v ∈ z :: y :: (I.reverse ++ [d]), VertexComplete G v (X ∪ {c}) → v = z ∨ v = y :=
    fun v hv hvX => by
      rcases hmem v hv with hv | hv | hv | rfl
      exacts [Or.inl hv, Or.inr hv, (h.not_vertexComplete_right v (hLB v hv) hvX).elim,
        (h.not_vertexComplete_last hvX).elim]
  have heven := h.inF7.isBerge.even_of_isHoleList hC
  simp only [List.length_cons, List.length_append, List.length_reverse, List.length_nil,
    Nat.even_iff] at heven
  rcases hat_or_leap_of_complete_edge G h.inF7.isBerge _ h.anticonnected_union _ hC hCX
      (by simp only [List.length_cons, List.length_append, List.length_reverse]; omega)
      z y (by simp) (by simp) (h.center_hub y hy) h.adj_term (h.vertexComplete_of_mem_hub hy) honly
    with ⟨u, hu, hhat⟩ | ⟨a, ha, b, hb, hleap | hleap⟩
  · obtain ⟨-, -, -, -, -, -, hno⟩ := hhat
    refine ⟨u, hu, fun v hv hvy => hno v ?_ (ne_of_mem_of_not_mem hv hzL) hvy⟩
    rw [← hrev]
    exact List.mem_cons_of_mem _ (List.mem_reverse.mpr hv)
  · -- The path `b-d-⋯-a` given by a leap is odd.
    have hpath := hleap.isPathFrom.reverse
    rw [show (a :: ((I.reverse ++ [d]) ++ [b])).reverse = b :: d :: (I ++ [a]) by simp] at hpath
    refine (h.false_of_odd_leap_path hb ha hpath ?_ ?_ fun v hv hva =>
      hLB v (by simpa [hva] using hv)).elim
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · rw [pathLength_cons, Nat.odd_iff]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  · exact absurd hleap not_isLeapForHole_swap

end PaperLib.PerfectGraph
