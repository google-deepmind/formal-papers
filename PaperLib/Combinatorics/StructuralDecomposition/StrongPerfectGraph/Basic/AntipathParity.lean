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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import Mathlib.Tactic.TypeStar

/-!
# Closing an antipath into an antihole

In a Berge graph, closing an antipath into an antihole gives the parity of its length. This file has
four ways to close it. If the ends of the antipath are adjacent, then one vertex that is complete
to the interior and misses both ends closes it. If two nonadjacent vertices are complete to the
interior, and each of them misses one end and sees the other one, then the two together close it.
Two antipaths with the same ends, adjacent in `G`, close into one antihole when their interiors lie
in two sets that are complete to each other. Two antipaths also close into one antihole when each
end of one misses exactly one end of the other, and there are no other nonadjacent pairs between
them.

## Main results

* `isAntiholeList_of_witness`, `even_pathLength_of_witness`: closing an antipath with one vertex
* `IsAntipathFrom.isAntiholeList_of_two_witnesses`, `odd_pathLength_of_two_witnesses`: closing an
  antipath with two nonadjacent vertices
* `isAntiholeList_of_two_antipaths`, `even_add_pathLength_of_two_antipaths`: two antipaths with the
  same ends
* `even_add_pathLength_of_antipaths_missing_ends`: two antipaths whose ends miss each other, with
  the special cases `odd_pathLength_of_nonadjacent_missing_ends` and
  `even_pathLength_of_adjacent_missing_ends`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V}

/-- An antipath whose two ends are adjacent in `G` has at least three vertices. -/
theorem IsAntipathFrom.three_le_length_of_adj {Q : List V} {u v : V} (hQ : IsAntipathFrom G Q u v)
    (hadj : G.Adj u v) : 3 ≤ Q.length :=
  hQ.three_le_length_of_not_adj hadj.ne fun h => h.2 hadj

/-- An `X`-complete vertex is not on an antipath with interior in `X`, unless it is an end. -/
private theorem notMem_of_vertexComplete {X : Set V} {u v z : V} {Q : List V}
    (hQ : IsAntipathFrom G Q u v) (hQint : ∀ w ∈ interior Q, w ∈ X) (hzX : VertexComplete G z X)
    (hzu : z ≠ u) (hzv : z ≠ v) : z ∉ Q := fun hz =>
  G.irrefl (hzX z (hQint z (hQ.mem_interior_iff.mpr ⟨hz, hzu, hzv⟩)))

/-- Let `Q` be an antipath between adjacent vertices `u` and `v` with interior in `X`. If a vertex
`z` is `X`-complete and adjacent to neither `u` nor `v`, then `z :: Q` is an antihole. -/
theorem isAntiholeList_of_witness {X : Set V} {u v z : V} (hadjuv : G.Adj u v)
    (hzX : VertexComplete G z X) (hzu : ¬ G.Adj z u) (hzv : ¬ G.Adj z v) {Q : List V}
    (hQ : IsAntipathFrom G Q u v) (hQint : ∀ w ∈ interior Q, w ∈ X) : IsAntiholeList G (z :: Q) :=
  have hzneu : z ≠ u := fun h => hzv (h ▸ hadjuv)
  have hznev : z ≠ v := fun h => hzu (h ▸ hadjuv.symm)
  hQ.isHoleList_cons
    (Nat.le_sub_one_of_lt (hQ.three_le_length_of_adj hadjuv)) ⟨hzneu, hzu⟩ ⟨hznev, hzv⟩
    (notMem_of_vertexComplete hQ hQint hzX hzneu hznev) fun x hx h => h.2 (hzX x (hQint x hx))

/-- In a Berge graph, the antipath `Q` of `isAntiholeList_of_witness` is even. -/
theorem even_pathLength_of_witness (hBerge : IsBerge G) {X : Set V} {u v z : V}
    (hadjuv : G.Adj u v) (hzX : VertexComplete G z X) (hzu : ¬ G.Adj z u) (hzv : ¬ G.Adj z v)
    {Q : List V} (hQ : IsAntipathFrom G Q u v) (hQint : ∀ w ∈ interior Q, w ∈ X) :
    Even (pathLength Q) :=
  have hzneu : z ≠ u := fun h => hzv (h ▸ hadjuv)
  have hznev : z ≠ v := fun h => hzu (h ▸ hadjuv.symm)
  even_pathLength_of_common_neighbour hBerge.compl hQ (fun h => h.2 hadjuv) ⟨hzneu, hzu⟩
    ⟨hznev, hzv⟩ fun x hx h => h.2 (hzX x (hQint x hx))

/-- Let `Q` be an antipath from `u` to `v` with interior in `X`. Let `s` and `t` be nonadjacent and
`X`-complete. If `s` is adjacent to `v` but not to `u`, and `t` is adjacent to `u` but not to `v`,
then `t :: s :: Q` is an antihole. -/
theorem IsAntipathFrom.isAntiholeList_of_two_witnesses {X : Set V} {u v s t : V} {Q : List V}
    (hQ : IsAntipathFrom G Q u v) (hQint : ∀ w ∈ interior Q, w ∈ X)
    (hsX : VertexComplete G s X) (htX : VertexComplete G t X) (hst : ¬ G.Adj s t)
    (hsu : ¬ G.Adj s u) (hsv : G.Adj s v) (htv : ¬ G.Adj t v) (htu : G.Adj t u) :
    IsAntiholeList G (t :: s :: Q) :=
  have hsneu : s ≠ u := fun h => hst (h ▸ htu.symm)
  have htnev : t ≠ v := fun h => hst (h ▸ hsv)
  have huv : u ≠ v := fun h => hsu (h ▸ hsv)
  hQ.isHoleList_of_two_attachments (hQ.one_le_pathLength_of_ends_ne huv)
    ⟨fun h => htv (h ▸ hsv), hst⟩
    ⟨notMem_of_vertexComplete hQ hQint hsX hsneu hsv.ne,
      hQ.adj_iff_eq_first ⟨hsneu, hsu⟩ (fun h => h.2 hsv) fun x hx h => h.2 (hsX x (hQint x hx))⟩
    ⟨notMem_of_vertexComplete hQ hQint htX htu.ne htnev,
      hQ.adj_iff_eq_last (fun h => h.2 htu) ⟨htnev, htv⟩ fun x hx h => h.2 (htX x (hQint x hx))⟩

/-- The antipath `Q` of `IsAntipathFrom.isAntiholeList_of_two_witnesses` is odd in a Berge graph. -/
theorem odd_pathLength_of_two_witnesses (hBerge : IsBerge G) {X : Set V} {u v s t : V}
    {Q : List V} (hQ : IsAntipathFrom G Q u v) (hQint : ∀ w ∈ interior Q, w ∈ X)
    (hsX : VertexComplete G s X) (htX : VertexComplete G t X) (hst : ¬ G.Adj s t)
    (hsu : ¬ G.Adj s u) (hsv : G.Adj s v) (htv : ¬ G.Adj t v) (htu : G.Adj t u) :
    Odd (pathLength Q) :=
  odd_pathLength_of_isHoleList_cons_cons hBerge.compl
    (hQ.isAntiholeList_of_two_witnesses hQint hsX htX hst hsu hsv htv htu)

/-- Let `X` and `Y` be sets complete to each other, and let `u` and `v` be adjacent. If `Q` and `R`
are antipaths from `u` to `v` with interiors in `Y` and in `X`, then `Q` followed by the reversed
interior of `R` is an antihole of length `pathLength Q + pathLength R`. -/
theorem isAntiholeList_of_two_antipaths {X Y : Set V} (hcompl : G.IsCompleteBetween X Y) {u v : V}
    (hadjuv : G.Adj u v) {Q R : List V} (hQ : IsAntipathFrom G Q u v)
    (hQint : ∀ w ∈ interior Q, w ∈ Y) (hR : IsAntipathFrom G R u v)
    (hRint : ∀ w ∈ interior R, w ∈ X) :
    IsAntiholeList G (Q ++ (interior R).reverse) ∧
      (Q ++ (interior R).reverse).length = pathLength Q + pathLength R :=
  hQ.isHoleList_append_interior_reverse hR (hQ.three_le_length_of_adj hadjuv)
    (fun x hx hx' => G.irrefl (hcompl (hRint x hx') (hQint x hx)))
    fun x hx y hy h => h.2 (hcompl (hRint y hy) (hQint x hx)).symm

/-- In a Berge graph, the lengths of the antipaths `Q` and `R` of `isAntiholeList_of_two_antipaths`
have the same parity. -/
theorem even_add_pathLength_of_two_antipaths (hBerge : IsBerge G) {X Y : Set V}
    (hcompl : G.IsCompleteBetween X Y) {u v : V} (hadjuv : G.Adj u v) {Q R : List V}
    (hQ : IsAntipathFrom G Q u v) (hQint : ∀ w ∈ interior Q, w ∈ Y) (hR : IsAntipathFrom G R u v)
    (hRint : ∀ w ∈ interior R, w ∈ X) : Even (pathLength Q + pathLength R) :=
  have ⟨hhole, hlen⟩ := isAntiholeList_of_two_antipaths hcompl hadjuv hQ hQint hR hRint
  hlen ▸ hBerge.even_of_isHoleList_compl hhole

/-- Let `Q` be an antipath from `y₁` in `Y`, and let `R` be an antipath to `z₁` whose internal
vertices are `Y`-complete. If `Q` and `R` have at least four vertices together, and `z₁` is adjacent
to all of `Y` except possibly `y₁`, then `z₁ ≠ y₁`. Otherwise `y₁` would miss no vertex of `Y`, so
`Q` is a single vertex, and it would also be adjacent to the vertex before `z₁` on `R`. -/
private theorem ne_of_vertexComplete_sdiff {Y : Set V} {Q R : List V} {y₁ y₂ z₁ z₂ : V}
    (hQ : IsAntipathFrom G Q y₁ y₂) (hQY : ∀ x ∈ Q, x ∈ Y) (hR : IsAntipathFrom G R z₂ z₁)
    (hRint : ∀ z ∈ interior R, VertexComplete G z Y) (hz₁ : VertexComplete G z₁ (Y \ {y₁}))
    (hlen : 4 ≤ Q.length + R.length) : z₁ ≠ y₁ := by
  rintro rfl
  rcases lt_or_ge Q.length 2 with h | h
  · obtain ⟨x, hx, hzx⟩ := hR.exists_interior_adj_last (by omega)
    exact hzx.2 (hRint x hx z₁ (hQY z₁ hQ.ends_mem.1)).symm
  · have hadj := hQ.adj_second h
    exact hadj.2 (hz₁ _ ⟨hQY _ (List.getElem_mem _), hadj.ne'⟩)

/-- Let `G` be Berge, let `Q` be an antipath from `y₁` to `y₂` in `Y`, and let `R` be an antipath
from `z₂` to `z₁` whose internal vertices are `Y`-complete. If `z₁` misses only `y₁` in `Y` and `z₂`
misses only `y₂`, then `Q` and `R` have lengths of the same parity. Indeed `Q` followed by `R` is an
antihole. -/
theorem even_add_pathLength_of_antipaths_missing_ends (hBerge : IsBerge G) {Y : Set V}
    {Q R : List V} {y₁ y₂ z₁ z₂ : V} (hQ : IsAntipathFrom G Q y₁ y₂) (hQY : ∀ x ∈ Q, x ∈ Y)
    (hR : IsAntipathFrom G R z₂ z₁) (hRint : ∀ z ∈ interior R, VertexComplete G z Y)
    (hz₁ : VertexComplete G z₁ (Y \ {y₁})) (hz₂ : VertexComplete G z₂ (Y \ {y₂}))
    (hn₁ : ¬ G.Adj z₁ y₁) (hn₂ : ¬ G.Adj z₂ y₂) (hlen : 4 ≤ Q.length + R.length) :
    Even (pathLength Q + pathLength R) := by
  have hne₁ := ne_of_vertexComplete_sdiff hQ hQY hR hRint hz₁ hlen
  have hne₂ := ne_of_vertexComplete_sdiff hQ.reverse
    (fun x hx => hQY x (List.mem_reverse.mp hx)) hR.reverse
    (fun z hz => hRint z (mem_interior_reverse.mp hz)) hz₂ (by simpa using hlen)
  have hz : z₂ ≠ z₁ := by
    rintro rfl
    rw [hR.eq_singleton_of_self, List.length_singleton] at hlen
    exact hn₂ (hz₁ y₂ ⟨hQY y₂ hQ.ends_mem.2,
      (hQ.ends_ne (by unfold pathLength; omega)).symm⟩)
  have hhole : IsHoleList Gᶜ (Q ++ R) := by
    refine hQ.isHoleList_append hR (fun x hx hxR => ?_) (fun x hx y hy => ?_) hlen
    · rcases hR.eq_or_eq_or_mem_interior hxR with rfl | rfl | h
      · exact G.irrefl (hz₂ x ⟨hQY x hx, hne₂⟩)
      · exact G.irrefl (hz₁ x ⟨hQY x hx, hne₁⟩)
      · exact G.irrefl (hRint x h x (hQY x hx))
    · rcases hR.eq_or_eq_or_mem_interior hy with rfl | rfl | h
      · by_cases hxy : x = y₂
        · simp [hxy, hne₂.symm, G.adj_comm y₂, hn₂]
        · simp [hxy, hz, (hz₂ x ⟨hQY x hx, hxy⟩).symm]
      · by_cases hxy : x = y₁
        · simp [hxy, hne₁.symm, G.adj_comm y₁, hn₁]
        · simp [hxy, hz.symm, (hz₁ x ⟨hQY x hx, hxy⟩).symm]
      · obtain ⟨-, h₂, h₁⟩ := hR.mem_interior_iff.mp h
        simp [h₁, h₂, (hRint y h x (hQY x hx)).symm]
  have heven := hBerge.even_of_isHoleList_compl hhole
  rw [List.length_append, Nat.even_iff] at heven
  have := hQ.isPathList.length_pos
  have := hR.isPathList.length_pos
  rw [pathLength, pathLength, Nat.even_iff]
  omega

/-- Let `G` be Berge and let `Q` be an antipath in `Y` from `y₁` to `y₂`, with `y₁ ≠ y₂`. If `z₁`
and `z₂` are nonadjacent, `z₁` misses only `y₁` in `Y` and `z₂` misses only `y₂`, then `Q` is odd.
-/
theorem odd_pathLength_of_nonadjacent_missing_ends (hBerge : IsBerge G) {Y : Set V} {Q : List V}
    {y₁ y₂ z₁ z₂ : V} (hQ : IsAntipathFrom G Q y₁ y₂) (hQY : ∀ x ∈ Q, x ∈ Y) (hne : y₁ ≠ y₂)
    (hz₁ : VertexComplete G z₁ (Y \ {y₁})) (hz₂ : VertexComplete G z₂ (Y \ {y₂}))
    (hn₁ : ¬ G.Adj z₁ y₁) (hn₂ : ¬ G.Adj z₂ y₂) (hz : ¬ G.Adj z₁ z₂) : Odd (pathLength Q) := by
  have h2 := hQ.two_le_length_of_ends_ne hne
  have hzne : z₂ ≠ z₁ := fun h =>
    hn₂ (h ▸ hz₁ y₂ ⟨hQY y₂ hQ.ends_mem.2, hne.symm⟩)
  have h := even_add_pathLength_of_antipaths_missing_ends hBerge hQ hQY
    (isPathFrom_pair ⟨hzne, fun h => hz h.symm⟩) (fun _ h => absurd h List.not_mem_nil)
    hz₁ hz₂ hn₁ hn₂ (by simp only [List.length_cons, List.length_nil]; omega)
  exact Nat.not_even_iff_odd.mp fun he => absurd ((Nat.even_add.mp h).mp he) (by decide : ¬ Even 1)

/-- Let `G` be Berge and let `Q` be an antipath in `Y` from `y₁` to `y₂`. Let `z₁` and `z₂` be
adjacent, where `z₁` misses only `y₁` in `Y` and `z₂` misses only `y₂`. If a `Y`-complete vertex is
adjacent to neither of `z₁` and `z₂`, then `Q` is even. -/
theorem even_pathLength_of_adjacent_missing_ends (hBerge : IsBerge G) {Y : Set V} {Q : List V}
    {y₁ y₂ z₁ z₂ w : V} (hQ : IsAntipathFrom G Q y₁ y₂) (hQY : ∀ x ∈ Q, x ∈ Y)
    (hz₁ : VertexComplete G z₁ (Y \ {y₁})) (hz₂ : VertexComplete G z₂ (Y \ {y₂}))
    (hn₁ : ¬ G.Adj z₁ y₁) (hn₂ : ¬ G.Adj z₂ y₂) (hz : G.Adj z₁ z₂) (hwY : VertexComplete G w Y)
    (hw₁ : ¬ G.Adj w z₁) (hw₂ : ¬ G.Adj w z₂) : Even (pathLength Q) := by
  have hpos := hQ.isPathList.length_pos
  have hR : IsAntipathFrom G [z₂, w, z₁] z₂ z₁ :=
    ⟨isPathList_of_two_edges hz.ne' ⟨fun h => hw₁ (h ▸ hz.symm), fun h => hw₂ h.symm⟩
      ⟨fun h => hw₂ (h ▸ hz), hw₁⟩ fun h => h.2 hz.symm, rfl, rfl⟩
  have h := even_add_pathLength_of_antipaths_missing_ends hBerge hQ hQY hR
    (fun x hx => (List.mem_singleton.mp hx : x = w) ▸ hwY) hz₁ hz₂ hn₁ hn₂
    (by simp only [List.length_cons, List.length_nil]; omega)
  exact (Nat.even_add.mp h).mpr even_two

end PaperLib.PerfectGraph
