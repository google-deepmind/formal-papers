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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.PathBetweenAttachments
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.SecondVertexMissesRim
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.SharedEndTriples
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.TwoTriples
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.ParityFunction
import Mathlib.Tactic.TypeStar

/-!
# A path from `z` to `c₂`

Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel. Suppose
the `Y`-complete edges of the rim are exactly the edges of two triples `x₀-z-x₁` and `c₁-c₂-c₃` of
consecutive rim vertices. In the last part of the no-wheel argument there is a path `R` from `z` to
`c₂` with interior in the interior of `T`, whose interior has no rim neighbour other than `z` and
`c₂`. The two cases exchange the ends of the two triples.

## Main results

* `exists_clean_path_to_middle`: the path from `z` to `c₂`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel.
Suppose the `Y`-complete edges of the rim are exactly the edges of two triples `x₀-z-x₁` and
`c₁-c₂-c₃` of consecutive rim vertices. Let `T = z-y-⋯-w` be a path from `z` to a rim vertex `w`
other than `x₀, x₁`, avoiding `x₀` and `x₁`, whose internal vertices are not in `Y` and not
`Y`-complete. Suppose `x₀ = c₃` and `x₀` has no neighbour in the interior of `T`, or `x₁ = c₁` and
`x₁` has no neighbour in the interior of `T`. Then there is a path `Q` from `z` to `c₂` with
interior in the interior of `T`, such that no rim vertex other than `z` and `c₂` has a neighbour in
the interior of `Q`. -/
theorem exists_clean_path_to_middle [Finite V] (G : SimpleGraph V) (hG : InF8 G)
    (C : List V) (Y : Set V) (hopt : OptimalWheel G C Y)
    (x₀ z x₁ c₁ c₂ c₃ : V) (k d : ℕ)
    (hd2 : 2 ≤ d) (hdn : d + 2 ≤ C.length)
    (hpre1 : [x₀, z, x₁] <+: C.rotate k)
    (hpre2 : [c₁, c₂, c₃] <+: C.rotate (k + d))
    (h0Y : VertexComplete G x₀ Y) (hzY : VertexComplete G z Y)
    (h1Y : VertexComplete G x₁ Y) (hc1Y : VertexComplete G c₁ Y)
    (hc2Y : VertexComplete G c₂ Y) (hc3Y : VertexComplete G c₃ Y)
    (hnb : IsRimNeighbours G C z x₀ x₁)
    (hnbc : IsRimNeighbours G C c₂ c₁ c₃)
    (hexh : ∀ a b : V, a ∈ C → b ∈ C → EdgeComplete G Y a b →
      ({a,b} : Set V) = {x₀,z} ∨ ({a,b} : Set V) = {z,x₁} ∨
      ({a,b} : Set V) = {c₁,c₂} ∨ ({a,b} : Set V) = {c₂,c₃})
    (T : List V) (w : V) (hT : IsPathFrom G T z w) (hwC : w ∈ C) (hwz : w ≠ z)
    (havoid : ∀ a ∈ T, a ≠ x₀ ∧ a ≠ x₁)
    (hint : ∀ a ∈ interior T, a ∉ Y ∧ ¬ VertexComplete G a Y)
    (horient :
      (VertexAnticomplete G x₀ {a : V | a ∈ interior T} ∧ x₀ = c₃) ∨
      (VertexAnticomplete G x₁ {a : V | a ∈ interior T} ∧ x₁ = c₁)) :
    ∃ Q : List V, IsPathFrom G Q z c₂ ∧
      (∀ a ∈ interior Q, a ∈ interior T) ∧
      (∀ c ∈ C, ∀ a ∈ interior Q, G.Adj c a → c = z ∨ c = c₂) := by
  classical
  have hC := hopt.1.isHoleList
  have hn6 : 6 ≤ C.length := hopt.1.six_le_holeLength
  have hzC := (hole_triple hC ⟨k, hpre1⟩).2.1
  have hcC := (hole_triple hC ⟨k + d, hpre2⟩).2.1
  have hzc := middle_ne_of_two_triples hC hd2 hdn hpre1 hpre2
  have ⟨⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have heven := even_cycCount_of_wheel hBerge hopt.1
  obtain ⟨-, hx₀C, hx₁C, hzx₀, hzx₁, -⟩ := id hnb
  have hpar : ∀ c ∈ C, c ≠ z → c ≠ c₂ → OppositeWheelParity G C Y c z := by
    intro c hc hcz hcc
    by_cases h0 : c = x₀
    · subst c
      exact ⟨hzx₀.ne', hx₀C, hzC,
        not_sameWheelParity_of_edgeComplete hC heven hx₀C hzC ⟨hzx₀.symm, h0Y, hzY⟩⟩
    by_cases h1 : c = x₁
    · subst c
      exact ⟨hzx₁.ne', hx₁C, hzC,
        not_sameWheelParity_of_edgeComplete hC heven hx₁C hzC ⟨hzx₁.symm, h1Y, hzY⟩⟩
    exact oppositeWheelParity_of_four_edge_layout G C Y hC heven x₀ z x₁ c₁ c₂ c₃ k d hd2 hdn
      hpre1 hpre2 h0Y hzY h1Y hc1Y hc2Y hc3Y hexh c hc hcz h0 h1 hcc
  rcases horient with ⟨hanti, he⟩ | ⟨hanti, he⟩
  · have hnbc' : IsRimNeighbours G C c₂ c₁ x₀ := by rwa [he]
    have hnd := nodup_of_shared_end_triples hC hn6 hzC hcC hzc hnb hnbc'
    apply exists_clean_path_of_initial_path hG.1.1 hopt hnd hzC hnb
      ?_ hpar hT hwC hwz havoid hint hanti
    intro a b ha hb hab
    simpa only [← he] using hexh a b ha hb hab
  · have hnb' := isRimNeighbours_symm hnb
    have hnbc' : IsRimNeighbours G C c₂ c₃ x₁ := by
      rw [he]
      exact isRimNeighbours_symm hnbc
    have hnd := nodup_of_shared_end_triples hC hn6 hzC hcC hzc hnb' hnbc'
    apply exists_clean_path_of_initial_path hG.1.1 hopt hnd hzC hnb'
      ?_ hpar hT hwC hwz (fun a ha => (havoid a ha).symm) hint hanti
    intro a b ha hb hab
    rcases hexh a b ha hb hab with hh | hh | hh | hh
    · exact Or.inr (Or.inl (hh.trans (Set.pair_comm _ _)))
    · exact Or.inl (hh.trans (Set.pair_comm _ _))
    · right; right; right
      rw [← he] at hh
      exact hh.trans (Set.pair_comm _ _)
    · exact Or.inr (Or.inr (Or.inl (hh.trans (Set.pair_comm _ _))))

end PaperLib.PerfectGraph
