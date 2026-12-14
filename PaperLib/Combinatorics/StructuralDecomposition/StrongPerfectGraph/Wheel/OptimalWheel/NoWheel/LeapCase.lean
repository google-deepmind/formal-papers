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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.RightSequence.NoLeap
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# No leap in the closing step

In the closing step of the no-wheel argument, a leap for the new hole would give two vertices of `Y`
joined by an odd path of length at least five. Its ends are complete to `{x₀, x₁}` and its internal
vertices are not. This contradicts the result on odd paths with complete ends.

## Main results

* `false_of_leap_on_closing_hole`: no leap

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₅`, let `X` be anticonnected, and let `D` be a hole of length at least six off
`Y`, all of whose vertices other than `u` and `v` lie in `B`. Suppose every vertex of `Y` is
`X`-complete, `Y` and `B` are disjoint from `X`, and no vertex of `B` is `X`-complete. Then no two
vertices of `Y` form a leap for `D` at `uv`. -/
theorem false_of_leap_on_closing_hole [Finite V] {G : SimpleGraph V} (hG : InF5 G)
    {D : List V} (hD : IsHoleList G D) (hD6 : 6 ≤ D.length)
    {u v : V} {X Y B : Set V} (hX : AnticonnectedSet G X)
    (hDY : ∀ w ∈ D, w ∉ Y)
    (hDB : ∀ w ∈ D, w ≠ u → w ≠ v → w ∈ B)
    (hYX : ∀ a ∈ Y, VertexComplete G a X)
    (hYout : ∀ a ∈ Y, a ∉ X) (hBout : ∀ a ∈ B, a ∉ X)
    (hBnc : ∀ a ∈ B, ¬ VertexComplete G a X)
    {a b : V} (ha : a ∈ Y) (hb : b ∈ Y)
    (hleap : IsLeapForHole G D u v a b) : False := by
  have ⟨⟨⟨hBerge, _⟩, _⟩, _⟩ := hG
  obtain ⟨_, i, hhead, hlast, hL⟩ := hleap
  let P := D.rotate i
  have hP : IsPathFrom (G.deleteEdges {s(u,v)}) P v u :=
    isPathFrom_hole_deleteEdges hD hhead hlast
  have hPlen : P.length = D.length := List.length_rotate _ _
  have hPY : ∀ w ∈ P, w ∉ Y := fun w hw => hDY w (List.mem_rotate.mp hw)
  have hIB : ∀ w ∈ interior P, w ∈ B := by
    intro w hw
    obtain ⟨hwP, hwv, hwu⟩ := (mem_interior_iff_of_pathFrom hP).mp hw
    exact hDB w (List.mem_rotate.mp hwP) hwu hwv
  have huD : u ∈ D := List.mem_rotate.mp (mem_of_getLast?_eq_some hlast)
  have hvD : v ∈ D := List.mem_rotate.mp (mem_of_head?_eq_some hhead)
  let K := a :: (interior P ++ [b])
  obtain ⟨hKdel, hKlen⟩ := leap_path hP
    (by rw [pathLength.eq_1]; omega) hPY ha hb hL
  have hKavoid : ∀ w ∈ K, w ≠ u ∧ w ≠ v := by
    intro w hw
    simp only [K, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
    rcases hw with he | hw | he
    · subst w
      exact ⟨fun he => hDY u huD (he ▸ ha), fun he => hDY v hvD (he ▸ ha)⟩
    · have hh := (mem_interior_iff_of_pathFrom hP).mp hw
      exact ⟨hh.2.2, hh.2.1⟩
    · subst w
      exact ⟨fun he => hDY u huD (he ▸ hb), fun he => hDY v hvD (he ▸ hb)⟩
  have hadj : ∀ w ∈ K, ∀ t : V,
      (G.deleteEdges {s(u,v)}).Adj w t ↔ G.Adj w t := by
    intro w hw t
    simp [SimpleGraph.deleteEdges_adj, (hKavoid w hw).1, (hKavoid w hw).2]
  have hK : IsPathFrom G K a b := by
    refine ⟨⟨hKdel.1.1, hKdel.1.2.1, ?_⟩, hKdel.2.1, hKdel.2.2⟩
    intro j k hj hk
    rw [← hadj _ (List.getElem_mem hj) _]
    exact hKdel.1.2.2 j k hj hk
  have hK5 : 5 ≤ pathLength K := by
    rw [hKlen, pathLength.eq_1]
    omega
  have hKodd : Odd (pathLength K) := by
    have heven := hBerge.even_of_isHoleList hD
    rw [holeLength, Nat.even_iff] at heven
    rw [hKlen, pathLength.eq_1, hPlen, Nat.odd_iff]
    omega
  have hKout : ∀ w ∈ K, w ∉ X := by
    intro w hw
    simp only [K, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
    rcases hw with he | hw | he
    · exact he ▸ hYout a ha
    · exact hBout w (hIB w hw)
    · exact he ▸ hYout b hb
  have hcomplete : ∀ w ∈ K, VertexComplete G w X → w = a ∨ w = b := by
    intro w hw hc
    simp only [K, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
    rcases hw with he | hw | he
    · exact Or.inl he
    · exact (hBnc w (hIB w hw) hc).elim
    · exact Or.inr he
  have hnab : ¬ G.Adj a b := by
    have hn : 3 ≤ K.length := by rw [pathLength.eq_1] at hK5; omega
    have hh := path_ends_not_adj hK.1 hn
    rwa [getElem_zero_of_head? hK.2.1 (by omega),
      getElem_last_of_getLast? hK.2.2 (by omega)] at hh
  rcases complete_edge_or_short_of_odd_path G hG K a b hK hKodd X
      (fun w hwX hwK => hKout w hwK hwX) hX (hYX a ha) (hYX b hb) with
      ⟨c, hc, d, hd, he⟩ | hthree
  · rcases hcomplete c hc he.2.1 with rfl | rfl <;>
      rcases hcomplete d hd he.2.2 with rfl | rfl
    · exact G.irrefl he.1
    · exact hnab he.1
    · exact hnab he.1.symm
    · exact G.irrefl he.1
  · omega

end PaperLib.PerfectGraph
