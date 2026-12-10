/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import Mathlib.Tactic.TypeStar

/-!
# An odd antipath through the hub

Let `z-y-v₁-u` be a path where `z` and `u` are `Y`-complete and `y`, `v₁` are not. An antipath
between `y` and `v₁` through `Y` closes an antihole with `z` and `u`, so it is odd. So every
`Y`-complete vertex is adjacent to `y` or to `v₁`.

## Main results

* `adj_left_or_right_of_vertexComplete`: every complete vertex sees `y` or `v₁`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V}

/-- If `z-y-v₁-u` is a path where `z` and `u` are `Y`-complete and `y`, `v₁` are not, then there
is an odd antipath between `y` and `v₁` with interior in `Y`. -/
private theorem exists_odd_antipath (hBerge : IsBerge G) (Y : Set V) (hYanti : AnticonnectedSet G Y)
    (y v₁ z u : V)
    (hyv : G.Adj y v₁) (hzy : G.Adj z y) (hvu : G.Adj v₁ u)
    (hzv : ¬ G.Adj z v₁) (hzu : ¬ G.Adj z u) (huy : ¬ G.Adj u y)
    (hzune : z ≠ u) (hzvne : z ≠ v₁) (huyne : u ≠ y) (huvne : u ≠ v₁)
    (hyY : y ∉ Y) (hvY : v₁ ∉ Y) (hzYm : z ∉ Y) (huYm : u ∉ Y)
    (hyNC : ¬ VertexComplete G y Y) (hvNC : ¬ VertexComplete G v₁ Y)
    (hzC : VertexComplete G z Y) (huC : VertexComplete G u Y) :
    ∃ Q : List V, IsAntipathFrom G Q y v₁ ∧ (∀ w ∈ interior Q, w ∈ Y) ∧
      ¬ Even (pathLength Q) := by
  classical
  have hy' : ∃ x ∈ Y, ¬ G.Adj y x := by
    by_contra h
    push Not at h
    exact hyNC h
  have hv' : ∃ x ∈ Y, ¬ G.Adj v₁ x := by
    by_contra h
    push Not at h
    exact hvNC h
  obtain ⟨Q, hQ, hQint⟩ :=
    exists_antipath_interior_in hYanti hyY hvY hy' hv'
  refine ⟨Q, hQ, hQint, ?_⟩
  have hQ3 : 3 ≤ Q.length := three_le_length_of_antipath hQ hyv
  -- every vertex of `Q` is an end or lies in `Y`
  have hQmem : ∀ x ∈ Q, x = y ∨ x = v₁ ∨ x ∈ Y := by
    intro x hx
    by_cases h1 : x = y
    · exact Or.inl h1
    by_cases h2 : x = v₁
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (hQint x ((mem_interior_iff_of_pathFrom hQ).mpr ⟨hx, h1, h2⟩)))
  have hzQ : z ∉ Q := by
    intro hz
    rcases hQmem z hz with h | h | h
    · exact hzy.ne h
    · exact hzvne h
    · exact hzYm h
  have huQ : u ∉ Q := by
    intro hu
    rcases hQmem u hu with h | h | h
    · exact huyne h
    · exact huvne h
    · exact huYm h
  -- the antihole `y-Q-v₁-z-u-y`
  have hpair : IsPathFrom Gᶜ [z, u] z u :=
    ⟨isPathList_pair (G := Gᶜ) ⟨hzune, hzu⟩, rfl, rfl⟩
  have hdisj : ∀ x ∈ Q, x ∉ ([z, u] : List V) := by
    intro x hx hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact hzQ hx
    · exact huQ hx
  have hcross : ∀ x ∈ Q, ∀ w ∈ ([z, u] : List V),
      (Gᶜ.Adj x w ↔ (x = v₁ ∧ w = z) ∨ (x = y ∧ w = u)) := by
    intro x hx w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · constructor
      · intro hadj
        refine Or.inl ⟨?_, rfl⟩
        rcases hQmem x hx with h | h | h
        · exact absurd (h ▸ hzy.symm) hadj.2
        · exact h
        · exact absurd (hzC x h).symm hadj.2
      · rintro (⟨rfl, -⟩ | ⟨-, h⟩)
        · exact ⟨fun hh => hzvne hh.symm, fun hh => hzv hh.symm⟩
        · exact absurd h hzune
    · constructor
      · intro hadj
        refine Or.inr ⟨?_, rfl⟩
        rcases hQmem x hx with h | h | h
        · exact h
        · exact absurd (h ▸ hvu) hadj.2
        · exact absurd (huC x h).symm hadj.2
      · rintro (⟨-, h⟩ | ⟨rfl, -⟩)
        · exact absurd h.symm hzune
        · exact ⟨fun hh => huyne hh.symm, fun hh => huy hh.symm⟩
  have hhole : IsHoleList Gᶜ (Q ++ [z, u]) :=
    glue_hole hQ hpair hdisj hcross
      (by simp only [List.length_cons, List.length_nil]; omega)
  have heven := hBerge.even_of_isHoleList_compl hhole
  simp only [holeLength, List.length_append, List.length_cons, List.length_nil] at heven
  have hple := pathLength.eq_1 Q
  rw [Nat.even_iff] at heven
  rw [Nat.even_iff]
  omega

/-- Let `G` be Berge and `Y` anticonnected. Let `z-y-v₁-u` be a path with `z` and `u` outside `Y`
and `Y`-complete, and `y`, `v₁` outside `Y` and not `Y`-complete. Then every `Y`-complete vertex is
adjacent to `y` or to `v₁`. -/
theorem adj_left_or_right_of_vertexComplete [Finite V] (hBerge : IsBerge G) (Y : Set V)
    (hYanti : AnticonnectedSet G Y)
    (y v₁ z u : V)
    (hyv : G.Adj y v₁) (hzy : G.Adj z y) (hvu : G.Adj v₁ u)
    (hzv : ¬ G.Adj z v₁) (hzu : ¬ G.Adj z u) (huy : ¬ G.Adj u y)
    (hzune : z ≠ u) (hzvne : z ≠ v₁) (huyne : u ≠ y) (huvne : u ≠ v₁)
    (hyY : y ∉ Y) (hvY : v₁ ∉ Y) (hzYm : z ∉ Y) (huYm : u ∉ Y)
    (hyNC : ¬ VertexComplete G y Y) (hvNC : ¬ VertexComplete G v₁ Y)
    (hzC : VertexComplete G z Y) (huC : VertexComplete G u Y)
    (t : V) (htC : VertexComplete G t Y) :
    G.Adj t y ∨ G.Adj t v₁ := by
  classical
  have := Fintype.ofFinite V
  by_contra hcon
  push Not at hcon
  obtain ⟨hty, htv⟩ := hcon
  obtain ⟨Q, hQ, hQint, hodd⟩ :=
    exists_odd_antipath hBerge Y hYanti y v₁ z u hyv hzy hvu hzv hzu huy hzune hzvne
      huyne huvne hyY hvY hzYm huYm hyNC hvNC hzC huC
  exact hodd (even_pathLength_of_witness hBerge hyv htC hty htv
    (fun h => hyNC (h ▸ htC)) (fun h => hvNC (h ▸ htC)) hQ hQint)

end PaperLib.PerfectGraph
