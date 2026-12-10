/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.NoWheel.SharedEndRim
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.NoWheel.TwoTriples
import Mathlib.Tactic.TypeStar

/-!
# The final odd wheel

In the last step of the no-wheel argument, the two triples share an end, and there is a path `Q`
from `z` to `c₂` whose interior has no other rim neighbours. Replacing the shared end by `Q` gives a
hole that is the rim of an odd wheel with hub `Y`. This contradicts membership in `F₈`.

## Main results

* `false_of_clean_path_to_middle`: the contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₈` and let `(C, Y)` be a wheel whose `Y`-complete rim edges are exactly the
edges of the triples `x₀-z-x₁` and `c₁-c₂-c₃`. Suppose `x₀ = c₃` or `x₁ = c₁`. Let `Q` be a path
from `z` to `c₂` whose interior is off `Y`, has no `Y`-complete vertex, and has no rim neighbour
other than `z` and `c₂`. Then we get a contradiction. -/
theorem false_of_clean_path_to_middle [Finite V] (G : SimpleGraph V) (hG : InF8 G) (C : List V) (Y
    : Set V)
    (hw : IsWheel G C Y)
    (x₀ z x₁ c₁ c₂ c₃ : V) (k d : ℕ)
    (hd2 : 2 ≤ d) (hdn : d + 2 ≤ C.length)
    (hpre1 : [x₀, z, x₁] <+: C.rotate k)
    (hpre2 : [c₁, c₂, c₃] <+: C.rotate (k + d))
    (h0Y : VertexComplete G x₀ Y) (hzY : VertexComplete G z Y)
    (h1Y : VertexComplete G x₁ Y) (hc1Y : VertexComplete G c₁ Y)
    (hc2Y : VertexComplete G c₂ Y) (hc3Y : VertexComplete G c₃ Y)
    (hexh : ∀ u v : V, u ∈ C → v ∈ C → EdgeComplete G Y u v →
      ({u, v} : Set V) = {x₀, z} ∨ ({u, v} : Set V) = {z, x₁} ∨
      ({u, v} : Set V) = {c₁, c₂} ∨ ({u, v} : Set V) = {c₂, c₃})
    (hnb : IsRimNeighbours G C z x₀ x₁)
    (hnbc : IsRimNeighbours G C c₂ c₁ c₃)
    (horient : x₀ = c₃ ∨ x₁ = c₁)
    (Q : List V) (hQ : IsPathFrom G Q z c₂)
    (hQY : ∀ v ∈ interior Q, v ∉ Y)
    (hQnc : ∀ v ∈ interior Q, ¬ VertexComplete G v Y)
    (hQiso : ∀ c ∈ C, ∀ v ∈ interior Q, G.Adj c v → c = z ∨ c = c₂) :
    False := by
  classical
  have := Fintype.ofFinite V
  have hzC := (hole_triple hw.isHoleList ⟨k, hpre1⟩).2.1
  have hcC := (hole_triple hw.isHoleList ⟨k + d, hpre2⟩).2.1
  have hzc := middle_ne_of_two_triples hw.isHoleList hd2 hdn hpre1 hpre2
  rcases horient with he | he
  · -- `x₀ = c₃`: the deleted vertex is `x₀`, and the four complete edges are
    -- `x₀z`, `zx₁`, `c₁c₂`, `c₂x₀`.
    subst he
    exact false_of_shared_end_triples hG hw hzC hcC hzc hnb hnbc
      h0Y hzY hc2Y h1Y hc1Y (fun a ha b hb hE => hexh a b ha hb hE) hQ hQY hQnc hQiso
  · -- `x₁ = c₁`: the same with the two sides of the rim exchanged.
    subst he
    refine false_of_shared_end_triples hG hw hzC hcC hzc
      (isRimNeighbours_symm hnb) (isRimNeighbours_symm hnbc) h1Y hzY hc2Y h0Y hc3Y
      ?_ hQ hQY hQnc hQiso
    intro a ha b hb hE
    rcases hexh a b ha hb hE with h | h | h | h
    · exact Or.inr (Or.inl (h.trans (Set.pair_comm x₀ z)))
    · exact Or.inl (h.trans (Set.pair_comm z x₁))
    · exact Or.inr (Or.inr (Or.inr (h.trans (Set.pair_comm x₁ c₂))))
    · exact Or.inr (Or.inr (Or.inl (h.trans (Set.pair_comm c₂ c₃))))

end PaperLib.PerfectGraph
