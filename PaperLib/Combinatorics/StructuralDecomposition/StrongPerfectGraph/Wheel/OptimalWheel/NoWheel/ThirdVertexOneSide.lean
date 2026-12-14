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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.AntipathThroughHub
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.MiddleNeighbourHoles
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.RimNeighboursOfPair
import Mathlib.Tactic.TypeStar

/-!
# The third vertex of the path, on one side

Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel. Suppose
the `Y`-complete edges of the rim are exactly the edges of two triples `x₀-z-x₁` and `c₁-c₂-c₃` of
consecutive rim vertices. Let `z-y-v₁-u` be a path where `u` is a `Y`-complete rim vertex. This file
does the argument for one arc of `C \ z`. It uses an odd antipath between `y` and `v₁`, the result
on a vertex with neighbours of opposite parity, the absence of kites, and an odd hole at the end.

## Main results

* `false_of_complete_neighbour_one_side`: the configuration cannot occur

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V}

/-- Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel.
Suppose the `Y`-complete edges of the rim are exactly the edges of two triples `x₀-z-x₁` and
`c₁-c₂-c₃` of consecutive rim vertices. Here `a-z-b` and `f-c₂-e` are consecutive on the rim, and
`Q` is the arc of `C \ z` from `f` to `a`. Let `z-y-v₁` be a path off the rim, with `y` and `v₁` not
`Y`-complete and `y` having no rim neighbour other than `z`, `a` and `b`. If `v₁` is adjacent to a
`Y`-complete rim vertex `u` outside `{z, a, b}`, then we get a contradiction. -/
theorem false_of_complete_neighbour_one_side [Finite V] (hG : InF8 G) (hbsp :
    ¬ AdmitsBalancedSkewPartition G)
    (C : List V) (Y : Set V) (hopt : OptimalWheel G C Y)
    (a z b e c₂ f y v₁ u : V) (Q : List V)
    (hQ : IsPathFrom G Q f a) (hQsub : ∀ w ∈ Q, w ∈ C)
    (hQeven : Even (pathLength Q)) (hQpos : 0 < pathLength Q)
    (hzQ : z ∉ Q) (hbQ : b ∉ Q) (heQ : e ∉ Q) (hc2Q : c₂ ∉ Q)
    (hzmem : z ∈ C) (hc2mem : c₂ ∈ C)
    (hnb : IsRimNeighbours G C z a b) (hnbc : IsRimNeighbours G C c₂ f e)
    (hae : a ≠ e) (haf : a ≠ f) (hac2 : a ≠ c₂)
    (hzf : z ≠ f) (hzc2 : z ≠ c₂)
    (hbf : b ≠ f) (hbc2 : b ≠ c₂)
    (haY : VertexComplete G a Y) (hzY : VertexComplete G z Y)
    (hc2Y : VertexComplete G c₂ Y) (hfY : VertexComplete G f Y)
    (hexh : ∀ p q : V, p ∈ C → q ∈ C → EdgeComplete G Y p q →
      ({p, q} : Set V) = {a, z} ∨ ({p, q} : Set V) = {z, b} ∨
      ({p, q} : Set V) = {e, c₂} ∨ ({p, q} : Set V) = {c₂, f})
    (hyC : y ∉ C) (hvC : v₁ ∉ C)
    (hyY : y ∉ Y) (hvY : v₁ ∉ Y)
    (hyNC : ¬ VertexComplete G y Y) (hvNC : ¬ VertexComplete G v₁ Y)
    (hzy : G.Adj z y) (hyv : G.Adj y v₁) (hzv : ¬ G.Adj z v₁)
    (huC : u ∈ C) (huz : u ≠ z) (hua : u ≠ a) (hub : u ≠ b)
    (huY : VertexComplete G u Y) (hvu : G.Adj v₁ u)
    (hyanti : ∀ c ∈ C, c ≠ z → c ≠ a → c ≠ b → ¬ G.Adj y c) :
    False := by
  classical
  have hCY : ∀ w ∈ C, w ∉ Y := hopt.1.notMem
  have hYanti : AnticonnectedSet G Y := hopt.1.anticonnected
  have ⟨⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have hfQ : f ∈ Q := mem_of_head?_eq_some hQ.2.1
  have haQ : a ∈ Q := mem_of_getLast?_eq_some hQ.2.2
  obtain ⟨-, haC, -, -, -, hnbOnly⟩ := hnb
  obtain ⟨hfe, hfC, -, hc2f, -, -⟩ := id hnbc
  have hQ2 : 2 ≤ pathLength Q := by
    obtain ⟨r, hr⟩ := hQeven
    omega
  have hzu : ¬ G.Adj z u := fun h => (hnbOnly u huC h).elim hua hub
  have huy : ¬ G.Adj u y := fun h => hyanti u huC huz hua hub h.symm
  have hzune : z ≠ u := fun h => huz h.symm
  have hzvne : z ≠ v₁ := fun h => hvC (h ▸ hzmem)
  have huyne : u ≠ y := fun h => hyC (h ▸ huC)
  have huvne : u ≠ v₁ := fun h => hvC (h ▸ huC)
  have hkey : ∀ t : V, VertexComplete G t Y → G.Adj t y ∨ G.Adj t v₁ := fun t ht =>
    adj_left_or_right_of_vertexComplete hBerge Y hYanti y v₁ z u hyv hzy hvu hzv hzu huy
      hzune hzvne huyne huvne hyY hvY (hCY z hzmem) (hCY u huC) hyNC hvNC hzY huY t ht
  have hvc2 : G.Adj v₁ c₂ := by
    rcases hkey c₂ hc2Y with h | h
    · exact absurd h.symm (hyanti c₂ hc2mem hzc2.symm hac2.symm hbc2.symm)
    · exact h.symm
  have hvf : G.Adj v₁ f := by
    rcases hkey f hfY with h | h
    · exact absurd h.symm (hyanti f hfC hzf.symm haf.symm hbf.symm)
    · exact h.symm
  have hfedge : ∀ x ∈ C, G.Adj f x → VertexComplete G x Y → x = c₂ := by
    intro x hxC hfx hxY
    rcases hexh f x hfC hxC ⟨hfx, hfY, hxY⟩ with h | h | h | h <;>
      rcases Set.pair_eq_pair_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h1.symm haf
    · exact absurd h1.symm hzf
    · exact absurd h1.symm hzf
    · exact absurd h1.symm hbf
    · exact absurd h1 hfe
    · exact absurd h1 hc2f.ne'
    · exact absurd h1 hc2f.ne'
    · exact h2
  have hnbrs : ∀ w ∈ C, G.Adj v₁ w → w = e ∨ w = c₂ ∨ w = f :=
    rim_neighbours_subset_of_adj_complete_pair hG hbsp C Y hopt v₁ e c₂ f hvC hvY hvNC hc2mem hnbc
      hc2Y hfY hvc2 hvf hfedge
  have hnva : ¬ G.Adj v₁ a := by
    intro h
    rcases hnbrs a haC h with h' | h' | h'
    · exact hae h'
    · exact hac2 h'
    · exact haf h'
  have hya : G.Adj y a := by
    rcases hkey a haY with h | h
    · exact h.symm
    · exact absurd h.symm hnva
  refine not_adj_far_end_of_even_arc hBerge Q f a y v₁ hQ hQeven hQ2
    (fun h => hyC (hQsub y h)) (fun h => hvC (hQsub v₁ h)) hyv ?_ ?_ hya
  · intro w hw hwa
    exact hyanti w (hQsub w hw) (fun he => hzQ (he ▸ hw)) hwa (fun he => hbQ (he ▸ hw))
  · intro w hw
    constructor
    · intro h
      rcases hnbrs w (hQsub w hw) h with h' | h' | h'
      · exact absurd (h' ▸ hw) heQ
      · exact absurd (h' ▸ hw) hc2Q
      · exact h'
    · rintro rfl
      exact hvf

end PaperLib.PerfectGraph
