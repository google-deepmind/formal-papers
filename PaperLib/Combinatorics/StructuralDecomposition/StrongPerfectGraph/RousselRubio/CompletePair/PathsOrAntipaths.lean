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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Subpaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompletePair.AuxiliaryGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompletePair.OddHoleOrAntihole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.LeapPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddPathLeap
import Mathlib.Tactic.TypeStar

/-!
# Paths between two complete sets

Let `X` and `Y` be anticonnected sets of a Berge graph that are complete to each other, and let `P`
be an even path of positive length whose first vertex is its only `X`-complete vertex and whose last
vertex is its only `Y`-complete vertex. Then two nonadjacent vertices of `X` or of `Y` extend part
of `P` to a path, or `P` has length two and there are two antipaths through `X` and `Y`, exactly one
of them odd. In each case one of two pairs is not balanced.

If `P` has length two, the two antipaths together form an antihole. Otherwise look at the auxiliary
graph, where the vertices outside `V(P) ∪ X` are deleted and a new vertex adjacent to `X ∪ {pₙ}` is
added. It has no odd antihole. If it is Berge, the Roussel–Rubio lemma gives a leap in `X`. If it
has an odd hole, then the rest of this hole leads to a path between two vertices of `Y`.

## Main results

* `paths_or_antipaths_of_complete_pair`: the three outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 2.9)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {X Y : Set V} {p : List V} {p₁ pn : V}

/-! ### The setting -/

/-- The setting of this file. The sets `X` and `Y` are anticonnected and complete to each other, and
`P` is a path from `p₁` to `pₙ` of positive even length. The only `X`-complete vertex of `P` is
`p₁`, and the only `Y`-complete vertex of `P` is `pₙ`. -/
private structure CompletePairPath (G : SimpleGraph V) (X Y : Set V) (p : List V) (p₁ pn : V) :
    Prop where
  /-- The set `X` is anticonnected. -/
  anticonnectedSet_left : AnticonnectedSet G X
  /-- The set `Y` is anticonnected. -/
  anticonnectedSet_right : AnticonnectedSet G Y
  /-- The sets `X` and `Y` are complete to each other. -/
  isCompleteBetween : G.IsCompleteBetween X Y
  /-- The list `P` is a path from `p₁` to `pₙ`. -/
  isPathFrom : IsPathFrom G p p₁ pn
  /-- The length of `P` is even. -/
  even : Even (pathLength p)
  /-- The length of `P` is positive. -/
  pos : 0 < pathLength p
  /-- The only `X`-complete vertex of `P` is `p₁`. -/
  left_iff : ∀ w ∈ p, (VertexComplete G w X ↔ w = p₁)
  /-- The only `Y`-complete vertex of `P` is `pₙ`. -/
  right_iff : ∀ w ∈ p, (VertexComplete G w Y ↔ w = pn)

/-- The path `P` is off `X`: a vertex of `X` on `P` is `Y`-complete, so it is `pₙ`, but `pₙ` is not
adjacent to the `X`-complete vertex `p₁`. -/
private theorem CompletePairPath.notMem_left (h : CompletePairPath G X Y p p₁ pn) {w : V}
    (hw : w ∈ p) : w ∉ X := fun hwX => by
  obtain rfl := (h.right_iff w hw).mp fun y hy => h.isCompleteBetween hwX hy
  obtain ⟨k, hk⟩ := h.even
  have := h.pos
  exact h.isPathFrom.not_adj_of_two_le_pathLength (by omega)
    ((h.left_iff p₁ h.isPathFrom.ends_mem.1).mpr rfl w hwX)

/-! ### Balance -/

/-- Let `x₁-M-x₂` be a path between nonadjacent vertices of `B`, where `M` lies in `A` and has an
even number of vertices. Then `(A, B)` is not balanced. -/
private theorem not_isBalanced_of_isPathList {A B : Set V} {M : List V} {x₁ x₂ : V} (h₁ : x₁ ∈ B)
    (h₂ : x₂ ∈ B) (hnadj : ¬ G.Adj x₁ x₂) (hpath : IsPathList G (x₁ :: (M ++ [x₂])))
    (hM : ∀ w ∈ M, w ∈ A) (heven : Even M.length) : ¬ IsBalanced G A B := fun hbal =>
  hbal.1 x₁ x₂ (x₁ :: (M ++ [x₂])) h₁ h₂ hnadj ⟨hpath, rfl, List.getLast?_concat (l := x₁ :: M)⟩
    (fun w hw => hM w (by simpa [interior] using hw))
    (by rw [pathLength_cons_append_singleton]; exact heven.add_one)

/-! ### Length two -/

/-- Suppose `P` has length two, say `P = p₁-c-pₙ`. Then there are an antipath from `c` to `pₙ` with
interior in `X` and an antipath from `p₁` to `c` with interior in `Y`, exactly one of which is odd.
Together they form an antihole. -/
private theorem antipaths_of_length_two (hG : IsBerge G) (h : CompletePairPath G X Y p p₁ pn)
    (h2 : pathLength p = 2) :
    ∃ c : V, p = [p₁, c, pn] ∧ ∃ Q R : List V,
      (IsAntipathFrom G Q c pn ∧ ∀ w ∈ interior Q, w ∈ X) ∧
      (IsAntipathFrom G R p₁ c ∧ ∀ w ∈ interior R, w ∈ Y) ∧
      Xor (Odd (pathLength Q)) (Odd (pathLength R)) := by
  have hp := h.isPathFrom
  obtain ⟨c, hpdef, h1c, hcn⟩ := hp.exists_eq_triple_of_length_two h2
  refine ⟨c, hpdef, ?_⟩
  obtain ⟨hp₁p, hpnp⟩ := hp.ends_mem
  have hcp : c ∈ p := by rw [hpdef]; simp
  have h1n : p₁ ≠ pn := hp.ends_ne (by omega)
  have hn1n : ¬ G.Adj p₁ pn := hp.not_adj_of_two_le_pathLength h2.ge
  have hp₁X : VertexComplete G p₁ X := (h.left_iff p₁ hp₁p).mpr rfl
  obtain ⟨Q, hQ, hQint⟩ := h.anticonnectedSet_left.exists_antipath_interior_in
    (mt (h.left_iff c hcp).mp h1c.ne') (mt (h.left_iff pn hpnp).mp h1n.symm)
  obtain ⟨R, hR, hRint⟩ := h.anticonnectedSet_right.exists_antipath_interior_in
    (mt (h.right_iff p₁ hp₁p).mp h1n) (mt (h.right_iff c hcp).mp hcn.ne)
  refine ⟨Q, R, ⟨hQ, hQint⟩, ⟨hR, hRint⟩, ?_⟩
  -- `p₁` followed by the reversed `Q` is another antipath from `p₁` to `c`
  have hQ' : IsAntipathFrom G (p₁ :: Q.reverse) p₁ c := by
    refine IsPathFrom.cons (IsPathFrom.reverse hQ) ⟨h1n, hn1n⟩ (fun h' => ?_)
      fun z hz hzn hadj => ?_
    · rcases IsPathFrom.eq_or_eq_or_mem_interior hQ (List.mem_reverse.mp h') with h' | h' | h'
      · exact h1c.ne h'
      · exact h1n h'
      · exact h.notMem_left hp₁p (hQint p₁ h')
    · rcases hQ.eq_or_eq_or_mem_interior (List.mem_reverse.mp hz) with h | h | h
      · exact hadj.2 (h ▸ h1c)
      · exact hzn h
      · exact hadj.2 (hp₁X z (hQint z h))
  have hQ'int : ∀ w ∈ interior (p₁ :: Q.reverse), w ∈ X ∪ {pn} := by
    intro w hw
    obtain ⟨hwQ, hw1, hwc⟩ := hQ'.mem_interior_iff.mp hw
    rcases hQ.eq_or_eq_or_mem_interior
      (List.mem_reverse.mp ((List.mem_cons.mp hwQ).resolve_left hw1)) with h | h | h
    · exact absurd h hwc
    · exact Or.inr h
    · exact Or.inl (hQint w h)
  have hcompl' : G.IsCompleteBetween (X ∪ {pn}) Y := by
    intro w hw y hy
    rcases hw with hw | hw
    · exact h.isCompleteBetween hw hy
    · rw [Set.mem_singleton_iff.mp hw]
      exact (h.right_iff pn hpnp).mpr rfl y hy
  have hsum := even_add_pathLength_of_two_antipaths hG hcompl' h1c hR hRint hQ' hQ'int
  rw [pathLength_cons, List.length_reverse, hQ.isPathList.length_eq_pathLength_add_one,
    Nat.even_iff] at hsum
  rcases Nat.even_or_odd (pathLength Q) with hq | hq
  · rw [Nat.even_iff] at hq
    exact Or.inr ⟨by rw [Nat.odd_iff]; omega, by rw [Nat.not_odd_iff_even, Nat.even_iff]; omega⟩
  · rw [Nat.odd_iff] at hq
    exact Or.inl ⟨by rw [Nat.odd_iff]; omega, by rw [Nat.not_odd_iff_even, Nat.even_iff]; omega⟩

/-! ### The auxiliary graph is Berge -/

/-- Suppose the auxiliary graph is Berge and `P` has even length at least four. Then there are
nonadjacent `x₁, x₂ ∈ X` such that `x₁-p₂-⋯-pₙ-x₂` is a path. Indeed the path `p₁-⋯-pₙ-y` of the
auxiliary graph is odd, where `y` is the new vertex, and the Roussel–Rubio lemma gives a leap for it
in `X`. -/
private theorem exists_path_of_auxGraph_berge [Finite V] (h : CompletePairPath G X Y p p₁ pn)
    (h4 : 4 ≤ pathLength p) (hBerge : IsBerge (completePairAuxGraph G p X (X ∪ {pn}))) :
    ∃ x₁ ∈ X, ∃ x₂ ∈ X, ¬ G.Adj x₁ x₂ ∧ IsPathList G (x₁ :: (p.tail ++ [x₂])) := by
  have hp := h.isPathFrom
  have hplen := hp.isPathList.length_eq_pathLength_add_one
  have hp₁ : p₁ ∈ p := hp.ends_mem.1
  have hlen : (p.map some ++ [none]).length = p.length + 1 := by simp
  have hP : IsPathFrom (completePairAuxGraph G p X (X ∪ {pn})) (p.map some ++ [none])
      (some p₁) none := by
    refine hp.auxGraph_map.concat
      ((completePairAuxGraph_adj_none_some pn).mpr (Or.inr rfl)) (by simp) fun z hz hzn hadj => ?_
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    exact ((completePairAuxGraph_adj_none_some w).mp hadj).elim (h.notMem_left hw)
      fun h => hzn (congrArg some (Set.mem_singleton_iff.mp h))
  have hodd : Odd (pathLength (p.map some ++ [none])) := by
    rw [pathLength.eq_1, hlen, Nat.add_sub_cancel, hplen]
    exact h.even.add_one
  have honly : ∀ z ∈ p.map some ++ [none],
      VertexComplete (completePairAuxGraph G p X (X ∪ {pn})) z (some '' X) →
        z = some p₁ ∨ z = none := by
    rintro (_ | w) hz hzX
    · exact Or.inr rfl
    · have hw : w ∈ p := by simpa using hz
      exact Or.inl (congrArg some
        ((h.left_iff w hw).mp ((vertexComplete_auxGraph_some_iff hw).mp hzX)))
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hleap⟩ := exists_leap_of_long_odd_path hBerge hP hodd
    (by rw [pathLength.eq_1, hlen]; omega) h.anticonnectedSet_left.auxGraph
    (hP.not_vertexComplete_interior_of_only_ends honly)
    ((vertexComplete_auxGraph_some_iff hp₁).mpr ((h.left_iff p₁ hp₁).mpr rfl))
    (vertexComplete_auxGraph_none Set.subset_union_left)
  have hint : interior (p.map some ++ [none]) = p.tail.map some := by
    cases p with
    | nil => rfl
    | cons x l => simp [interior]
  have hR : IsPathFrom (completePairAuxGraph G p X (X ∪ {pn})) ((a :: (p.tail ++ [b])).map some)
      (some a) (some b) := by
    rw [List.map_cons, List.map_append, ← hint]
    exact hleap.isPathFrom
  have hQ := hR.of_auxGraph (by simp)
  exact ⟨a, ha, b, hb, hQ.not_adj_of_two_le_pathLength (by
    rw [pathLength_cons_append_singleton, List.length_tail]; omega), hQ.isPathList⟩

/-! ### Odd antiholes and odd holes of the auxiliary graph -/

/-- If `P` has at least five vertices, then the auxiliary graph has no odd antihole. -/
private theorem false_of_odd_antihole_auxGraph (hG : IsBerge G) (h : CompletePairPath G X Y p p₁ pn)
    (h4 : 4 ≤ pathLength p) {D : List (Option V)}
    (hD : IsHoleList (completePairAuxGraph G p X (X ∪ {pn}))ᶜ D) (hodd : Odd D.length) :
    False := by
  have hplen := h.isPathFrom.isPathList.length_eq_pathLength_add_one
  obtain ⟨hp₁, hpn⟩ := h.isPathFrom.ends_mem
  -- two adjacent vertices `u, v` of `P` are joined by an odd antipath `R` through `Y`
  obtain ⟨R, u, v, hR, hRint, hRodd, ⟨hup, -⟩, ⟨hvp, -⟩, hadj, hT⟩ :=
    exists_antipath_of_odd_antihole_auxGraph hG h.anticonnectedSet_right h.isCompleteBetween
      (T := {pn}) (fun w hw => Set.mem_singleton_iff.mp hw ▸ hpn) h.right_iff hD hodd
  -- one of them sees `pₙ`, so none of them sees `p₁`
  have hfar : ¬ (G.Adj p₁ u ∨ G.Adj p₁ v) := fun h' =>
    h.isPathFrom.not_both_ends_adj_edge (by omega) hup hvp hadj ⟨h', hT pn rfl⟩
  have hu₁ : u ≠ p₁ := by
    rintro rfl
    exact hfar (Or.inr hadj)
  have hv₁ : v ≠ p₁ := by
    rintro rfl
    exact hfar (Or.inl hadj.symm)
  -- an antipath through `X` has the parity of `R`, but `p₁` closes it to an antihole
  obtain ⟨S, hS, hSint⟩ := h.anticonnectedSet_left.exists_antipath_interior_in
    (mt (h.left_iff u hup).mp hu₁) (mt (h.left_iff v hvp).mp hv₁)
  have hSeven := even_pathLength_of_witness hG hadj ((h.left_iff p₁ hp₁).mpr rfl)
    (fun h => hfar (Or.inl h)) (fun h => hfar (Or.inr h)) hS hSint
  have hsum := even_add_pathLength_of_two_antipaths hG h.isCompleteBetween hadj hR hRint hS hSint
  exact Nat.not_even_iff_odd.mpr hRodd ((Nat.even_add.mp hsum).mpr hSeven)

/-- Let `y₁-M-y₂` be a path with `y₁, y₂ ∈ Y`, where `M` lies on `P`, avoids `p₁` and has an even
number of vertices. Then `p₁` has a neighbour on `M`. -/
private theorem exists_adj_first [Finite V] (hG : IsBerge G) (h : CompletePairPath G X Y p p₁ pn)
    {M : List V} {y₁ y₂ : V} (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y)
    (hR : IsPathFrom G (y₁ :: (M ++ [y₂])) y₁ y₂) (hnadj : ¬ G.Adj y₁ y₂) (hMp : ∀ z ∈ M, z ∈ p)
    (hMeven : Even M.length) (hp₁M : p₁ ∉ M) : ∃ z ∈ M, G.Adj p₁ z := by
  have hodd : Odd (pathLength (y₁ :: (M ++ [y₂]))) := by
    rw [pathLength_cons_append_singleton]; exact hMeven.add_one
  have hadj := exists_interior_adj_of_odd_path hG hR hodd
    (hR.two_le_pathLength_of_odd_of_not_adj hodd hnadj) h.anticonnectedSet_left (by
      rw [interior_cons_append_singleton]
      exact fun z hz hzX => hp₁M ((h.left_iff z (hMp z hz)).mp hzX ▸ hz))
    (fun x hx => (h.isCompleteBetween hx hy₁).symm) (fun x hx => (h.isCompleteBetween hx hy₂).symm)
    ((h.left_iff p₁ h.isPathFrom.ends_mem.1).mpr rfl)
  rwa [interior_cons_append_singleton] at hadj

/-- Suppose `P` has even length at least four and the auxiliary graph has an odd hole of length at
least seven. Then there are nonadjacent `y₁, y₂ ∈ Y` such that `y₁-p₁-⋯-pₙ₋₁-y₂` is a path. -/
private theorem exists_path_of_odd_hole [Finite V] (hG : IsBerge G)
    (h : CompletePairPath G X Y p p₁ pn) (h4 : 4 ≤ pathLength p) {C : List (Option V)}
    (hC : IsHoleList (completePairAuxGraph G p X (X ∪ {pn})) C) (hodd : Odd C.length)
    (h7 : 7 ≤ C.length) :
    ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, ¬ G.Adj y₁ y₂ ∧ IsPathList G (y₁ :: (p.dropLast ++ [y₂])) := by
  have hp := h.isPathFrom
  have hplen := hp.isPathList.length_eq_pathLength_add_one
  obtain ⟨M, y₁, y₂, hy₁, hy₂, hR, hM, hMeven, hMp, hT⟩ :=
    exists_path_of_odd_hole_auxGraph hG h.anticonnectedSet_right h.isCompleteBetween (T := {pn})
      (fun w hw => Set.mem_singleton_iff.mp hw ▸ hp.ends_mem.2) h.right_iff hC hodd h7
  obtain ⟨w, hwM, hadjw⟩ := hT pn rfl
  have hMpos : 0 < M.length := List.length_pos_of_mem hwM
  have hnadj : ¬ G.Adj y₁ y₂ := hR.not_adj_of_two_le_pathLength (by
    rw [pathLength_cons_append_singleton]; omega)
  -- `M` is a block `P[r], …, P[r + |M| - 1]` of `P`, and it ends at `pₙ₋₁`
  obtain ⟨r, hrle, hrmem, hror⟩ := hp.isPathList.exists_index_of_subpath hM fun z hz => (hMp z hz).1
  have hp0 : p[0]'(by omega) = p₁ := hp.getElem_zero
  have hplast : p[p.length - 1]'(by omega) = pn := hp.getElem_last
  have hrend : r + M.length = p.length - 1 := by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hMp w hwM).1
    have hk1 := (hp.adj_iff (i := p.length - 1) (j := k) (by omega) hk).mp
      (by rwa [hplast])
    have hk2 := (hrmem k hk).mp hwM
    have hlast := mt (hrmem (p.length - 1) (by omega)).mpr fun h => (hMp _ h).2 hplast
    omega
  by_cases hr0 : r = 0
  · subst hr0
    have hslice : (p.drop 0).take M.length = p.dropLast := by
      rw [List.drop_zero, show M.length = p.length - 1 by omega, ← List.dropLast_eq_take]
    rw [hslice] at hror
    rcases hror with he | he
    · exact ⟨y₁, hy₁, y₂, hy₂, hnadj, he ▸ hR.isPathList⟩
    · have hrev := hR.isPathList.reverse
      rw [show (y₁ :: (M ++ [y₂])).reverse = y₂ :: (M.reverse ++ [y₁]) by simp, he] at hrev
      exact ⟨y₂, hy₂, y₁, hy₁, fun h => hnadj h.symm, hrev⟩
  · -- otherwise `p₂` is in `M`, so `M` has `n - 2` vertices, which is odd
    exfalso
    have hp₁M : p₁ ∉ M := fun h => by
      have := (hrmem 0 (by omega)).mp (by rwa [hp0])
      omega
    obtain ⟨z, hz, hadjz⟩ := exists_adj_first hG h hy₁ hy₂ hR hnadj (fun z hz => (hMp z hz).1)
      hMeven hp₁M
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hMp z hz).1
    have hk1 := (hp.adj_iff (i := 0) (j := k) (by omega) hk).mp (by rwa [hp0])
    have hk2 := (hrmem k hk).mp hz
    have heven := h.even
    rw [Nat.even_iff] at heven hMeven
    omega

/-! ### The main result -/

/-- Let `G` be Berge, let `X` and `Y` be anticonnected sets complete to each other, and let
`P = p₁-⋯-pₙ` be a path of positive even length, such that `p₁` is the only
`X`-complete vertex of `P` and `pₙ` is the only `Y`-complete vertex of `P`. Then one of the
following holds. `P` has length at least four and there are nonadjacent `x₁, x₂ ∈ X` such that
`x₁-p₂-⋯-pₙ-x₂` is a path. Or `P` has length at least four and there are nonadjacent `y₁, y₂ ∈ Y`
such that `y₁-p₁-⋯-pₙ₋₁-y₂` is a path. Or `P = p₁-c-pₙ` and there are an antipath from `c` to `pₙ`
with interior in `X` and an antipath from `p₁` to `c` with interior in `Y`, exactly one of which is
odd. Moreover `(V(P) \ {p₁}, X)` or `(V(P) \ {pₙ}, Y)` is not balanced. This is statement 2.9 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem paths_or_antipaths_of_complete_pair [Finite V] (hG : IsBerge G) (hXa : AnticonnectedSet G X)
    (hYa : AnticonnectedSet G Y) (hcompl : G.IsCompleteBetween X Y) (hp : IsPathFrom G p p₁ pn)
    (heven : Even (pathLength p)) (hpos : 0 < pathLength p)
    (hXuniq : ∀ w ∈ p, (VertexComplete G w X ↔ w = p₁))
    (hYuniq : ∀ w ∈ p, (VertexComplete G w Y ↔ w = pn)) :
    ((4 ≤ pathLength p ∧ ∃ x₁ ∈ X, ∃ x₂ ∈ X, ¬ G.Adj x₁ x₂ ∧
        IsPathList G (x₁ :: (p.tail ++ [x₂]))) ∨
      (4 ≤ pathLength p ∧ ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, ¬ G.Adj y₁ y₂ ∧
        IsPathList G (y₁ :: (p.dropLast ++ [y₂]))) ∨
      (pathLength p = 2 ∧ ∃ c : V, p = [p₁, c, pn] ∧
        ∃ Q R : List V,
          (IsAntipathFrom G Q c pn ∧ ∀ w ∈ interior Q, w ∈ X) ∧
          (IsAntipathFrom G R p₁ c ∧ ∀ w ∈ interior R, w ∈ Y) ∧
          Xor (Odd (pathLength Q)) (Odd (pathLength R)))) ∧
    (¬ IsBalanced G ({w : V | w ∈ p} \ {p₁}) X ∨
      ¬ IsBalanced G ({w : V | w ∈ p} \ {pn}) Y) := by
  refine (and_iff_left_of_imp ?_).mpr ?_
  · -- each outcome gives an odd path or an odd antipath with interior in one of the sets
    rintro (⟨-, x₁, hx₁, x₂, hx₂, hnadj, hpath⟩ | ⟨-, y₁, hy₁, y₂, hy₂, hnadj, hpath⟩ |
      ⟨-, c, rfl, Q, R, ⟨hQ, hQint⟩, ⟨hR, hRint⟩, hxor⟩)
    · exact Or.inl (not_isBalanced_of_isPathList hx₁ hx₂ hnadj hpath
        (fun w hw => hp.mem_tail_iff.mp hw)
        (by rwa [List.length_tail, ← pathLength.eq_1]))
    · exact Or.inr (not_isBalanced_of_isPathList hy₁ hy₂ hnadj hpath
        (fun w hw => hp.mem_dropLast_iff.mp hw)
        (by rwa [List.length_dropLast, ← pathLength.eq_1]))
    · have hne : p₁ ≠ pn := hp.ends_ne hpos
      have h1c : G.Adj p₁ c := hp.isPathList.adj_succ (i := 0) (by simp)
      have hcn : G.Adj c pn := hp.isPathList.adj_succ (i := 1) (by simp)
      exact Or.imp
        (fun h hbal => hbal.2 c pn Q ⟨by simp, h1c.ne'⟩ ⟨by simp, hne.symm⟩ hcn hQ hQint h.1)
        (fun h hbal => hbal.2 p₁ c R ⟨by simp, hne⟩ ⟨by simp, hcn.ne⟩ h1c hR hRint h.1) hxor
  have h : CompletePairPath G X Y p p₁ pn :=
    ⟨hXa, hYa, hcompl, hp, heven, hpos, hXuniq, hYuniq⟩
  rcases Nat.lt_or_ge (pathLength p) 4 with hlt | h4
  · -- `P` is even, positive and shorter than four, so it has length two
    have h2 : pathLength p = 2 := by
      obtain ⟨k, hk⟩ := heven
      omega
    exact Or.inr (Or.inr ⟨h2, antipaths_of_length_two hG h h2⟩)
  have hanti : ∀ D, IsHoleList (completePairAuxGraph G p X (X ∪ {pn}))ᶜ D → Even D.length :=
    fun D hD => Nat.not_odd_iff_even.mp (false_of_odd_antihole_auxGraph hG h h4 hD)
  by_cases hhole : ∀ C, IsHoleList (completePairAuxGraph G p X (X ∪ {pn})) C → Even C.length
  · exact Or.inl ⟨h4, exists_path_of_auxGraph_berge h h4 (.of_forall_isHoleList hhole hanti)⟩
  · push Not at hhole
    obtain ⟨C, hC, hCodd⟩ := hhole
    exact Or.inr (Or.inl ⟨h4, exists_path_of_odd_hole hG h h4 hC hCodd
      (seven_le_length_of_odd_hole hanti hC hCodd)⟩)

end PaperLib.PerfectGraph
