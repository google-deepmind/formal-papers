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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.InducedMap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Subpaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompletePair.AuxiliaryGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompletePair.OddHoleOrAntihole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.HatOrLeap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.HoleLeap
import Mathlib.Tactic.TypeStar

/-!
# An even path seen twice by one set

Let `X` and `Y` be anticonnected sets of a Berge graph that are complete to each other, and let `P`
be an even path of length at least four. Suppose `p₁` is the only `X`-complete vertex of `P`, and
`p₁` and `pₙ` are the only `Y`-complete vertices. Then some vertex of `X` misses `p₂, …, pₙ`, or two
nonadjacent vertices of `X` extend `p₂-⋯-pₙ` to a path.

Delete the vertices outside `V(P) ∪ X` and add a new vertex `y` adjacent exactly to `X ∪ {p₁, pₙ}`.
The new graph is Berge. An odd antihole or an odd hole of it would lead to an antipath or a path
through `Y`, and this contradicts that both `p₁` and `pₙ` are `Y`-complete. So the hole `y-p₁-⋯-pₙ`
of the new graph has a hat or a leap in `X`, and these are the two outcomes.

## Main results

* `anticomplete_or_path_of_complete_pair`: the two outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 2.11)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {X Y : Set V} {p : List V} {p₁ pn : V}

/-- The auxiliary graph of `P` and `X` with the new vertex adjacent exactly to `X ∪ {p₁, pₙ}` has no
odd antihole. -/
private theorem even_length_of_antihole (hG : IsBerge G) (hYa : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y) (hp : IsPathFrom G p p₁ pn) (hn5 : 5 ≤ p.length)
    (hYuniq : ∀ w ∈ p, (VertexComplete G w Y ↔ (w = p₁ ∨ w = pn))) {D : List (Option V)}
    (hD : IsHoleList (completePairAuxGraph G p X (X ∪ {p₁, pn}))ᶜ D) : Even D.length := by
  by_contra hne
  obtain ⟨_, u, v, -, -, -, ⟨hup, -⟩, ⟨hvp, -⟩, hadj, hT⟩ :=
    exists_antipath_of_odd_antihole_auxGraph hG hYa hcompl (T := {p₁, pn})
      (by rintro w (rfl | rfl); exacts [hp.ends_mem.1, hp.ends_mem.2])
      hYuniq hD (Nat.not_even_iff_odd.mp hne)
  exact hp.not_both_ends_adj_edge hn5 hup hvp hadj ⟨hT p₁ (Or.inl rfl), hT pn (Or.inr rfl)⟩

/-- If `P` has even length, then the same auxiliary graph has no odd hole. -/
private theorem even_length_of_hole [Finite V] (hG : IsBerge G)
    (hYa : AnticonnectedSet G Y) (hcompl : G.IsCompleteBetween X Y) (hp : IsPathFrom G p p₁ pn)
    (heven : Even (pathLength p)) (hn5 : 5 ≤ p.length)
    (hYuniq : ∀ w ∈ p, (VertexComplete G w Y ↔ (w = p₁ ∨ w = pn))) {C : List (Option V)}
    (hC : IsHoleList (completePairAuxGraph G p X (X ∪ {p₁, pn})) C) : Even C.length := by
  by_contra hne
  have hodd : Odd C.length := Nat.not_even_iff_odd.mp hne
  obtain ⟨M, _, _, -, -, -, hM, hMeven, hMp, hT⟩ :=
    exists_path_of_odd_hole_auxGraph hG hYa hcompl (T := {p₁, pn})
      (by rintro w (rfl | rfl); exacts [hp.ends_mem.1, hp.ends_mem.2])
      hYuniq hC hodd (seven_le_length_of_odd_hole
        (fun _ hD => even_length_of_antihole hG hYa hcompl hp hn5 hYuniq hD) hC hodd)
  -- `M` is a block of `P` that contains `p₂` and `pₙ₋₁` but neither `p₁` nor `pₙ`
  obtain ⟨r, -, hrmem, -⟩ := hp.isPathList.exists_index_of_subpath hM fun z hz => (hMp z hz).1
  have hp0 : p[0]'(by omega) = p₁ := hp.getElem_zero
  have hplast : p[p.length - 1]'(by omega) = pn :=
    hp.getElem_last
  obtain ⟨a, haM, hadja⟩ := hT p₁ (Or.inl rfl)
  obtain ⟨b, hbM, hadjb⟩ := hT pn (Or.inr rfl)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hMp a haM).1
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hMp b hbM).1
  have hi1 := (hp.adj_iff (i := 0) (j := i) (by omega) hi).mp (by rwa [hp0])
  have hj1 := (hp.adj_iff (i := p.length - 1) (j := j) (by omega) hj).mp
    (by rwa [hplast])
  have hir := (hrmem i hi).mp haM
  have hjr := (hrmem j hj).mp hbM
  have h0 := mt (hrmem 0 (by omega)).mpr fun h => (hMp _ h).2 (Or.inl hp0)
  have hlast := mt (hrmem (p.length - 1) (by omega)).mpr fun h => (hMp _ h).2 (Or.inr hplast)
  -- so `M` has `n - 2` vertices, which is an odd number
  have hplen := hp.isPathList.length_eq_pathLength_add_one
  rw [Nat.even_iff] at heven hMeven
  omega

/-- Let `G` be Berge, let `X` and `Y` be anticonnected sets complete to each other, and let
`P = p₁-⋯-pₙ` be a path with even length at least four. Suppose `p₁` is
the only `X`-complete vertex of `P`, and `p₁` and `pₙ` are the only `Y`-complete vertices of `P`.
Then some `x ∈ X` is adjacent to none of `p₂, …, pₙ`, or there are nonadjacent `x₁, x₂ ∈ X` such
that `x₁-p₂-⋯-pₙ-x₂` is a path. This is statement 2.11 of Chudnovsky, Robertson, Seymour and Thomas
(2006). -/
theorem anticomplete_or_path_of_complete_pair [Finite V] (hG : IsBerge G)
    (hXa : AnticonnectedSet G X) (hYa : AnticonnectedSet G Y) (hcompl : G.IsCompleteBetween X Y)
    (hP : IsPathFrom G p p₁ pn) (heven : Even (pathLength p)) (hlen : 4 ≤ pathLength p)
    (hXuniq : ∀ w ∈ p, (VertexComplete G w X ↔ w = p₁))
    (hYuniq : ∀ w ∈ p, (VertexComplete G w Y ↔ (w = p₁ ∨ w = pn))) :
    (∃ x ∈ X, ∀ w ∈ p.tail, ¬ G.Adj x w) ∨
    (∃ x₁ ∈ X, ∃ x₂ ∈ X, ¬ G.Adj x₁ x₂ ∧ IsPathList G (x₁ :: (p.tail ++ [x₂]))) := by
  have hn5 : 5 ≤ p.length := by have := hP.isPathList.length_eq_pathLength_add_one; omega
  obtain ⟨hp₁, hpn⟩ := hP.ends_mem
  have hpX : ∀ w ∈ p, w ∉ X := fun w hw hwX => by
    rcases (hYuniq w hw).mp fun y hy => hcompl hwX hy with h | h <;> rw [h] at hwX
    · exact G.irrefl ((hXuniq p₁ hp₁).mpr rfl p₁ hwX)
    · exact hP.not_adj_of_two_le_pathLength (by omega) ((hXuniq p₁ hp₁).mpr rfl pn hwX)
  have hBerge : IsBerge (completePairAuxGraph G p X (X ∪ {p₁, pn})) := .of_forall_isHoleList
    (fun _ hC => even_length_of_hole hG hYa hcompl hP heven hn5 hYuniq hC)
    fun _ hD => even_length_of_antihole hG hYa hcompl hP hn5 hYuniq hD
  -- `y-p₁-⋯-pₙ` is a hole of the auxiliary graph, where `y` is the new vertex
  have hy₁ : (completePairAuxGraph G p X (X ∪ {p₁, pn})).Adj none (some p₁) :=
    (completePairAuxGraph_adj_none_some p₁).mpr (Or.inr (Or.inl rfl))
  have hhole : IsHoleList (completePairAuxGraph G p X (X ∪ {p₁, pn})) (none :: p.map some) := by
    refine hP.auxGraph_map.isHoleList_cons
      (by rw [pathLength_map]; omega) hy₁
      ((completePairAuxGraph_adj_none_some pn).mpr (Or.inr (Or.inr rfl))) (by simp)
      fun z hz hadj => ?_
    rw [interior_map] at hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    obtain ⟨hwp, hw1, hwn⟩ := hP.mem_interior_iff.mp hw
    rcases (completePairAuxGraph_adj_none_some w).mp hadj with h | h | h
    exacts [hpX w hwp h, hw1 h, hwn h]
  have hoff : ∀ z ∈ none :: p.map some, z ∉ some '' X := by
    rintro _ hz ⟨x, hx, rfl⟩
    exact hpX x (by simpa using hz) hx
  have honly : ∀ z ∈ none :: p.map some,
      VertexComplete (completePairAuxGraph G p X (X ∪ {p₁, pn})) z (some '' X) →
        z = none ∨ z = some p₁ := by
    rintro (_ | w) hz hzX
    · exact Or.inl rfl
    · have hw : w ∈ p := by simpa using hz
      exact Or.inr (congrArg some ((hXuniq w hw).mp ((vertexComplete_auxGraph_some_iff hw).mp hzX)))
  -- the edge `yp₁` is its only edge complete to `X`, so there is a hat or a leap
  rcases hat_or_leap_of_complete_edge _ hBerge (some '' X) hXa.auxGraph _ hhole
    hoff (by rw [List.length_cons, List.length_map]; omega) none (some p₁) List.mem_cons_self
    (List.mem_cons_of_mem _ (List.mem_map_of_mem hp₁)) hy₁
    (vertexComplete_auxGraph_none Set.subset_union_left)
    ((vertexComplete_auxGraph_some_iff hp₁).mpr ((hXuniq p₁ hp₁).mpr rfl)) honly with
    ⟨_, ⟨x, hx, rfl⟩, -, -, -, -, -, -, hhat⟩ |
    ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hleap⟩
  · refine Or.inl ⟨x, hx, fun w hw hadj => ?_⟩
    have hwp : w ∈ p := List.tail_subset p hw
    exact hhat (some w) (List.mem_cons_of_mem _ (List.mem_map_of_mem hwp)) (Option.some_ne_none w)
      (fun h => (hP.mem_tail_iff.mp hw).2 (Option.some_injective _ h))
      ((completePairAuxGraph_adj_some_some x w).mpr ⟨hadj, Or.inr hx, Or.inl hwp⟩)
  · obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hP.head?_eq
    rcases hleap with hleap | hleap
    · have hR : IsPathFrom (completePairAuxGraph G (p₁ :: l) X (X ∪ {p₁, pn}))
          ((a :: (l ++ [b])).map some) (some a) (some b) := by
        rw [List.map_cons, List.map_append]
        exact IsLeapForHole.isPathFrom (M := l.map some) hleap
      have hQ := hR.of_auxGraph (by simp)
      rw [List.length_cons] at hn5
      exact Or.inr ⟨a, ha, b, hb, hQ.not_adj_of_two_le_pathLength (by
        rw [pathLength_cons_append_singleton]; omega), hQ.isPathList⟩
    · exact absurd hleap not_isLeapForHole_swap

end PaperLib.PerfectGraph
