/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/

module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.HoleWithAntipath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.AntipathAcrossPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.EvenPathOnHole
import Mathlib.Tactic.TypeStar

/-!
# Antipaths between consecutive vertices of a hole

Let `G` be in `F₆`, let `C` be a hole of length at least six, let `uv` be an edge of `C`, and let
`u-q-v` be an antipath of even length at least four. This file shows that at most one vertex of `C`
other than `u` and `v` is complete to `q` without one of its ends, and that such a vertex is
adjacent to `u` or `v`. The version for Berge graphs also needs a vertex that is complete to the
antipath and has no neighbour among the other vertices of `C`. In `F₆` the results on paths of a
hole between complete vertices replace this vertex.

If an internal vertex of the antipath is on `C`, it is an end of `q` and a neighbour of `u` or `v`.
Suppose that another vertex of `C` is complete to `q` without an end. Since there is no odd
antihole, it is complete to `q`, and then it starts a path of length three in `C` that contradicts
the result on paths between complete vertices. If no internal vertex of the antipath is on `C`, then
the setting `EvenHoleWithAntipath` applies.

## Main results

* `unique_complete_vertex_of_antipath_across_hole`: at most one such vertex, and it is adjacent to
  an end of the antipath

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 15.6)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {P q : List V} {u v a b r s : V}

/-- Let `x-I-y` be a path of the hole such that `x` and `y` are complete to an anticonnected set
`Z`. If `I` is nonempty and has an even number of vertices, then some vertex of `I` is complete to
`Z`. -/
private theorem exists_complete_of_even [Finite V] (hG : InF6 G)
    (h : HoleWithAntipath G P u v a b q r s) {Z : Set V} (hZ : AnticonnectedSet G Z) {x y : V}
    {I : List V} (hI : IsPathFrom G (x :: (I ++ [y])) x y)
    (hIC : ∀ w ∈ x :: (I ++ [y]), w ∈ u :: v :: P) (hne : I ≠ []) (heven : Even I.length)
    (hx : VertexComplete G x Z) (hy : VertexComplete G y Z) : ∃ w ∈ I, VertexComplete G w Z := by
  by_contra! hno
  have hpos := List.length_pos_iff.mpr hne
  have := even_pathLength_of_complete_ends_on_hole hG h.isHoleList hZ hI hIC
    (by rw [pathLength_cons_append_singleton]; omega) hx hy
    (by rwa [interior_cons_append_singleton])
  rw [pathLength_cons_append_singleton] at this
  exact Nat.not_even_iff_odd.mpr heven.add_one this

/-- In `F₆`, the path `P` contains no complete pair. -/
private theorem false_of_completePair [Finite V] (hG : InF6 G)
    (h : EvenHoleWithAntipath G P u v a b q r s) (hQ : IsAntipathFrom G (u :: (q ++ [v])) u v)
    {A B D : List V} {x y : V}
    (hp : CompletePair G P q r s A x B y D) : False := by
  obtain ⟨haA, -⟩ := hp.mem_and_notMem h.isPathFrom
  obtain ⟨rfl, hodd, hx, hy, hA, hD⟩ := hp
  obtain ⟨hrq, hsq⟩ := h.isAntipathFrom.ends_mem
  have hX₁ := h.isAntipathFrom.connectedSet_sdiff_first
  have hX₂ := h.isAntipathFrom.connectedSet_sdiff_last
  -- the only vertex of `A` that can be complete to `q` without `r` is `a`
  have hAa : ∀ w ∈ A, VertexComplete G w ({z | z ∈ q} \ {r}) → w = a := fun w hw hc => by
    have hwP : w ∈ A ++ x :: (B ++ y :: D) := List.mem_append_left _ hw
    by_contra hwa
    exact hA w hw ((h.complete_of_ne_first hwP hwa hc).mono Set.sdiff_subset)
  -- `a` is one, by the odd path `u-v-A-x`
  have ha : VertexComplete G a ({z | z ∈ q} \ {r}) := by
    obtain ⟨w, hw, hwc⟩ := exists_complete_of_even hG h.toHoleWithAntipath hX₁ (I := v :: A)
      ⟨IsHoleList.isPathList_of_append (l' := B ++ y :: D) (by simpa using h.isHoleList)
        (by simp) (by simp), rfl, List.getLast?_concat (l := u :: v :: A)⟩
      (by simp; tauto) (by simp) (by simpa using hodd.add_one) h.left_complete
      (hx.mono Set.sdiff_subset)
    rcases List.mem_cons.mp hw with rfl | hw
    · exact absurd (hwc s ⟨hsq, h.ends_ne.symm⟩) h.right_compl_adj.2
    · exact hAa w hw hwc ▸ hwc
  -- `a` is the only vertex of `A`, by the path `A-x`
  obtain rfl : A = [a] := by
    obtain ⟨c, A, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem haA)
    obtain rfl : c = a := by simpa using h.isPathFrom.head?_eq
    by_contra hne
    have hhole := h.isHoleList.append_comm (l := [u, v])
    obtain ⟨w, hw, hwc⟩ := exists_complete_of_even hG h.toHoleWithAntipath hX₁ (x := c) (I := A)
      ⟨IsHoleList.isPathList_of_append (l' := B ++ y :: D ++ [u, v]) (by simpa using hhole)
        (by simp) (by simp), rfl, List.getLast?_concat (l := c :: A)⟩
      (by simp; tauto) (by simpa using hne) (by simpa [Nat.odd_add_one] using hodd) ha
      (hx.mono Set.sdiff_subset)
    have hnd := h.isPathFrom.nodup
    simp only [List.cons_append, List.nodup_cons, List.mem_append] at hnd
    exact hnd.1 (.inl (hAa w (List.mem_cons_of_mem _ hw) hwc ▸ hw))
  -- `x` and `y` are consecutive, by 15.4 for the path `y-D-u-v-a-x`
  obtain rfl : B = [] := by
    by_contra hne
    have hhole := IsHoleList.append_comm (l := [u, v, a, x] ++ B) (l' := y :: D)
      (by simpa using h.isHoleList)
    have hpath : IsPathFrom G (y :: (D ++ [u, v, a] ++ [x])) y x :=
      ⟨IsHoleList.isPathList_of_append (l' := B) (by simpa using hhole) (by simp) hne, rfl,
        List.getLast?_concat (l := y :: (D ++ [u, v, a]))⟩
    have hq := h.two_le_pathLength
    have := (odd_and_eq_four_of_antipath_across_path hG hpath
      (by rw [interior_cons_append_singleton]; simp) (by rw [interior_cons_append_singleton]; simp)
      h.adj hQ
      (by rw [pathLength_cons_append_singleton]; rw [pathLength] at hq; omega)
      (by simpa [interior_cons_append_singleton] using fun z hz => ⟨hy z hz, hx z hz⟩)).2
    simp at this
  -- `b` is complete to `q` without `s`, by the odd path `y-D-u-v`
  have hhole := IsHoleList.append_comm (l := [u, v, a, x]) (l' := y :: D)
    (by simpa using h.isHoleList)
  have hPodd := h.odd_pathLength
  simp only [pathLength, List.length_append, List.length_cons, List.length_nil] at hPodd
  obtain ⟨w, hw, hwc⟩ := exists_complete_of_even hG h.toHoleWithAntipath hX₂ (x := y)
    (I := D ++ [u]) (y := v)
    ⟨IsHoleList.isPathList_of_append (l' := [a, x]) (by simpa using hhole) (by simp) (by simp),
      rfl, List.getLast?_concat (l := y :: (D ++ [u]))⟩ (by simp; tauto) (by simp)
    (by rw [Nat.odd_iff] at hPodd; rw [Nat.even_iff, List.length_append, List.length_singleton]
        omega) (hy.mono Set.sdiff_subset) h.right_complete
  rcases List.mem_append.mp hw with hw | hw
  · have hwP : w ∈ [a] ++ x :: ([] ++ y :: D) := by simp [hw]
    have hwq := fun hc : VertexComplete G w {z | z ∈ q} => hD w hw (hc.mono Set.sdiff_subset)
    obtain rfl : w = b := by_contra fun hwb =>
      hwq (h.complete_of_ne_last hwP hwb hwc)
    exact h.false_of_complete_ends ha hwc
      (fun hc => hA a haA (hc.mono Set.sdiff_subset)) hwq
  · obtain rfl := List.mem_singleton.mp hw
    exact h.left_compl_adj.2 (hwc r ⟨hrq, h.ends_ne⟩)

/-- Suppose that `b` is on `q`. Then no other vertex of `P` is complete to `q` without one of its
ends. Such a vertex `w` would be complete to `q` without `s`, and adjacent to `b`. This contradicts
the result on paths of the hole, applied to `w-b-u-v`. -/
private theorem eq_last_of_mem_antipath [Finite V] (hG : InF6 G)
    (h : HoleWithAntipath G P u v a b q r s) (hbq : b ∈ q) {w : V} (hw : w ∈ P)
    (hc : VertexComplete G w ({z | z ∈ q} \ {s}) ∨ VertexComplete G w ({z | z ∈ q} \ {r})) :
    w = b := by
  by_contra hwb
  have hab := h.compl_adj_ends
  obtain ⟨hrq, hsq⟩ := h.isAntipathFrom.ends_mem
  obtain ⟨haP, hbP⟩ := h.isPathFrom.ends_mem
  obtain rfl : s = b := by_contra fun hsb =>
    hab.1 ((h.right_adj_iff b hbP).mp (h.right_complete b ⟨hbq, Ne.symm hsb⟩)).symm
  have hwa : VertexComplete G w ({z | z ∈ q} \ {r}) → w ≠ a := fun hc he =>
    hab.2 (he ▸ hc s ⟨hsq, h.ends_ne.symm⟩)
  have hwq : w ∉ q := fun hwq => by
    rcases hc with hc | hc
    · exact G.irrefl (hc w ⟨hwq, hwb⟩)
    · exact hwa hc ((h.right_adj_iff w hw).mp (h.right_complete w ⟨hwq, hwb⟩))
  have hc : VertexComplete G w {z | z ∈ q} := hc.elim (h.complete_of_ne_last hw hwb)
    fun hc => h.complete_of_ne_first hw (hwa hc) hc
  have hws := hc s hsq
  have hus := (h.left_adj_iff s hbP).mpr rfl
  have hwu : ¬ G.Adj w u := fun he => hwb ((h.left_adj_iff w hw).mp he.symm)
  have hwv : ¬ G.Adj w v := fun he =>
    hwa (hc.mono Set.sdiff_subset) ((h.right_adj_iff w hw).mp he.symm)
  have hsv : ¬ G.Adj s v := fun he => h.right_compl_adj.2 he.symm
  have hpath : IsPathList G [w, s, u, v] := isPathList_four_iff.mpr
      ⟨hws, hus.symm, h.adj, hwu, hwv, hsv⟩
  obtain ⟨z, hz, hzc⟩ := exists_complete_of_even hG h h.isAntipathFrom.connectedSet_sdiff_last
    (I := [s, u]) ⟨hpath, rfl, rfl⟩ (by simp [hw, hbP]) (by simp) (by simp)
    (hc.mono Set.sdiff_subset) h.right_complete
  rcases List.mem_pair.mp hz with rfl | rfl
  · have hq2 := h.two_le_pathLength
    rw [pathLength] at hq2
    have hadj := IsPathFrom.adj_penultimate (G := Gᶜ) h.isAntipathFrom (by omega)
    exact hadj.2 (hzc _ ⟨List.getElem_mem _, hadj.ne'⟩)
  · exact h.left_compl_adj.2 (hzc r ⟨hrq, h.ends_ne⟩)

/-- Let `G` be in `F₆`, let `C` be a hole of length at least six, let `uv` be an edge of `C`, and
let `u-q-v` be an antipath of even length at least four. Then at most one vertex of `C` other than
`u` and `v` is complete to `q` without its last vertex or to `q` without its first vertex, and such
a vertex is adjacent to `u` or `v`. This is statement 15.6 of Chudnovsky, Robertson, Seymour and
Thomas (2006). -/
theorem unique_complete_vertex_of_antipath_across_hole [Finite V] (hG : InF6 G) {C : List V}
    (hC : IsHoleList G C) (h6 : 6 ≤ C.length) (hu : u ∈ C) (hv : v ∈ C) (huv : G.Adj u v)
    (hQ : IsAntipathFrom G (u :: (q ++ [v])) u v) (h4 : 4 ≤ pathLength (u :: (q ++ [v])))
    (heven : Even (pathLength (u :: (q ++ [v])))) :
    {w | w ∈ C ∧ w ≠ u ∧ w ≠ v ∧ CompleteToEither G q w}.Subsingleton ∧
      ∀ w ∈ C, w ≠ u → w ≠ v → CompleteToEither G q w → G.Adj w u ∨ G.Adj w v := by
  obtain ⟨P, a, b, r, s, h, hP, hq⟩ :=
    exists_holeWithAntipath hG.isBerge hC h6 hu hv huv hQ h4 heven
  suffices hP' : {w | w ∈ P ∧ (VertexComplete G w ({z | z ∈ q} \ {s}) ∨
      VertexComplete G w ({z | z ∈ q} \ {r}))}.Subsingleton ∧
      ∀ w ∈ P, (VertexComplete G w ({z | z ∈ q} \ {s}) ∨ VertexComplete G w ({z | z ∈ q} \ {r})) →
        G.Adj w u ∨ G.Adj w v by
    simpa only [hP, hq, and_assoc, and_imp] using hP'
  obtain ⟨haP, hbP⟩ := h.isPathFrom.ends_mem
  by_cases hbq : b ∈ q
  · have hb := fun w hw => eq_last_of_mem_antipath hG h hbq (w := w) hw
    exact ⟨fun x hx y hy => (hb x hx.1 hx.2).trans (hb y hy.1 hy.2).symm,
      fun w hw hc => .inl ((h.left_adj_iff w hw).mpr (hb w hw hc)).symm⟩
  by_cases haq : a ∈ q
  · have ha := fun w hw hc => eq_last_of_mem_antipath hG h.reverse (by simpa using haq) (w := w)
      (List.mem_reverse.mpr hw) (by simpa using Or.symm hc)
    exact ⟨fun x hx y hy => (ha x hx.1 hx.2).trans (ha y hy.1 hy.2).symm,
      fun w hw hc => .inr ((h.right_adj_iff w hw).mpr (ha w hw hc)).symm⟩
  have h' : EvenHoleWithAntipath G P u v a b q r s :=
    { h with
      notMem := fun w hw hwq => by
        by_cases hwr : w = r
        · exact haq ((h.right_adj_iff w hw).mp
            (h.right_complete w ⟨hwq, hwr ▸ h.ends_ne⟩) ▸ hwq)
        · exact hbq ((h.left_adj_iff w hw).mp (h.left_complete w ⟨hwq, hwr⟩) ▸ hwq)
      odd_length := fun Z _ hZ x I y hI hne hx hy hIP hxZ hyZ hno => by
        by_contra hodd
        obtain ⟨w, hw, hwZ⟩ := exists_complete_of_even hG h hZ
          ⟨hI, rfl, List.getLast?_concat (l := x :: I)⟩ (fun w hw => by
            rcases mem_cons_append_singleton.mp hw with rfl | hw | rfl
            exacts [hx, by simp [hIP w hw], hy]) hne (Nat.not_odd_iff_even.mp hodd) hxZ hyZ
        exact hno w hw hwZ }
  exact h'.subsingleton_of_no_completePair (fun A x B y D => false_of_completePair hG h' hQ)
    fun A x B y D => false_of_completePair hG h'.reverse
      (show IsPathFrom Gᶜ _ v u by simpa using IsPathFrom.reverse hQ)

end PaperLib.PerfectGraph
