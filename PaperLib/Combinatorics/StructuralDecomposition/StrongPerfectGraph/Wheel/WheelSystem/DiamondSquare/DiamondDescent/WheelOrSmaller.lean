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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.CommonNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondDescent.NoCommonNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondDescent.NoNeighbourCase
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondDescent.SecondVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.IntermediateSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.Reindexing
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Tactic.TypeStar

/-!
# Descent for diamonds

This file shows that a `Y`-diamond of height `t ≥ 4` gives a wheel with hub `Y`, unless some
anticonnected hub containing `Y` has a diamond or square of height `t − 1` or a polished diamond of
height `t`. With `t = n + 4`, the proof takes a minimal connected set `F` with
`A_{n+1} ⊆ F ⊆ A_{n+2}` that has neighbours of `x_{n+4}` and of `x_{n+3}`. If no vertex of `F` is
adjacent to both, there is a wheel. Otherwise let `q ∈ F` be adjacent to both. If `q` has a
neighbour in `A_{n+1}`, the outcome depends on whether `x_{n+3}` also has one. If `q` has none, the
proof looks at a path in `F` from `q` to `A_{n+1}`. By the choice of `F`, the later vertices of this
path together with `A_{n+1}` miss the neighbours of `x_{n+4}` or those of `x_{n+3}`.

## Main results

* `exists_wheel_of_yDiamond_of_no_smaller`: the wheel

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 20.3)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₇`, let `(z, A₀)` be a frame, and let `x₀, …, x_{n+4}` be a `Y`-diamond such
that no `Y' ⊇ Y` has a smaller system. Let `F` be a minimal connected set with
`A_{n+1} ⊆ F ⊆ A_{n+2}` that has neighbours of `x_{n+4}` and of `x_{n+3}`, and let `q ∈ F` be
adjacent to both. If `q` has no neighbour in `A_{n+1}`, then `z` is `Y`-complete and there is a
wheel with hub `Y`. Let `c` be the second vertex of a path in `F` from `q` to `A_{n+1}`, and let `S`
be the union of `A_{n+1}` and the later vertices. The set `S ∪ {c}` does not contain `q`, so by the
choice of `F` it misses the neighbours of `x_{n+4}` or those of `x_{n+3}`. In fact it always misses
those of `x_{n+3}`. -/
private theorem IsYDiamond.exists_isWheel_of_minimal [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀) {x : ℕ → V} {n : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x (n + 4) Y)
    (hnone : ∀ Y' : Set V, Y ⊆ Y' → ¬ HasSmallerSystem G z A₀ (n + 4) Y') {F : Set V}
    (hF : Minimal (fun F => IsIntermediateSet G z A₀ x n F ∧ (∃ f ∈ F, G.Adj (x (n + 4)) f) ∧
      ∃ f ∈ F, G.Adj (x (n + 3)) f) F) {q : V} (hqF : q ∈ F) (hq4 : G.Adj q (x (n + 4)))
    (hq3 : G.Adj q (x (n + 3))) (hqA : ∀ b ∈ wheelSystemA G z A₀ x (n + 1), ¬ G.Adj q b) :
    VertexComplete G z Y ∧ ∃ C : List V, IsWheel G C Y := by
  have hFA := hF.prop.1
  have hq := hFA.subset_upper hqF
  have hA := hframe.isIntermediateSet_lower x n
  have hqA' : q ∉ wheelSystemA G z A₀ x (n + 1) := fun h => by
    obtain ⟨Y', hY', h'⟩ :=
      hd.exists_hasSmallerSystem ⟨q, h, hq3.symm⟩ (Or.inl ⟨q, h, hq4.symm⟩)
    exact hnone Y' hY' h'
  obtain ⟨c, hcF, hqc, S, hS, hAS, hSF, hqS, hqnoS, hcS⟩ :=
    hFA.connectedSet.exists_adj_and_superset_of_not_adj hFA.lower_subset hA.connectedSet
      (hframe.nonempty.mono
        (hd.isWheelSystem.subset_wheelSystemA_of_one_le hframe (Nat.succ_pos n))) hqF hqA' hqA
  have hS' : IsIntermediateSet G z A₀ x n S := ⟨hS, hAS, hSF.trans hFA.subset_upper⟩
  have hc := hFA.subset_upper hcF
  have hSc := hS'.union_singleton hc hcS
  have hnotboth : ¬ ((∃ f ∈ S ∪ {c}, G.Adj (x (n + 4)) f) ∧ ∃ f ∈ S ∪ {c}, G.Adj (x (n + 3)) f) :=
    fun h => (hF.le_of_le ⟨hSc, h⟩ (Set.union_subset hSF (Set.singleton_subset_iff.mpr hcF))
      hqF).elim hqS hqc.ne
  have h3A : ∀ a ∈ wheelSystemA G z A₀ x (n + 1), ¬ G.Adj (x (n + 3)) a := fun a ha h =>
    have ⟨b, hb, hqb⟩ := hd.exists_adj_wheelSystemA_of_common_neighbour hG.toInF5 hframe hq hq4 hq3
      hSc ⟨c, Or.inr rfl, hqc⟩ (fun s hs h' => hnotboth ⟨⟨s, hs, h'⟩, a, hSc.lower_subset ha, h⟩)
      ⟨a, ha, h⟩
    hqA b hb hqb
  exact hd.exists_isWheel_of_no_adj_set hG hframe hnone hq hq4 hq3 hSc ⟨c, Or.inr rfl, hqc⟩
    fun a ha h => hd.not_adj_of_mem_union_singleton hG hframe hnone h3A hq hq4 hq3 hS' hqnoS hc hqc
      hcS (fun b hb h' => hnotboth ⟨⟨b, hb, h'⟩, a, ha, h⟩) a ha h

/-- Let `G` be in `F₇`, let `(z, A₀)` be a frame, and let `x₀, …, x_t` be a `Y`-diamond with
`t ≥ 4`. Suppose no anticonnected `Y' ⊇ Y` has a `Y'`-diamond or `Y'`-square of height `t − 1` or a
polished `Y'`-diamond of height `t`. (The hub of such a system is always anticonnected.) Then `z` is
`Y`-complete and there is a wheel with hub `Y`. This is statement 20.3 of Chudnovsky, Robertson,
Seymour and Thomas (2006). -/
theorem exists_wheel_of_yDiamond_of_no_smaller [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (z : V) (A₀ : Set V) (hframe : IsFrame G z A₀)
    (Y : Set V)
    (x : ℕ → V) (t : ℕ) (hdiam : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    (hnone : ∀ Y' : Set V, Y ⊆ Y' → ¬ HasSmallerSystem G z A₀ t Y') :
    VertexComplete G z Y ∧ ∃ C : List V, IsWheel G C Y := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hA := hframe.isIntermediateSet_lower x n
  obtain ⟨F, hF⟩ := exists_minimal_of_wellFoundedLT
    (fun F => IsIntermediateSet G z A₀ x n F ∧ (∃ f ∈ F, G.Adj (x (n + 4)) f) ∧
      ∃ f ∈ F, G.Adj (x (n + 3)) f)
    ⟨_, hframe.isIntermediateSet_upper x n, hdiam.exists_adj,
      hdiam.isWheelSystem.exists_nbr_wheelSystemA hframe (Nat.le_succ _) (by omega) le_rfl⟩
  obtain ⟨hFA, h4F, h3F⟩ := hF.prop
  by_cases hq : ∃ f ∈ F, G.Adj (x (n + 4)) f ∧ G.Adj (x (n + 3)) f
  swap
  · exact hdiam.exists_isWheel_of_no_common_neighbour hG hframe hFA h4F h3F hq
  obtain ⟨q, hqF, h4q, h3q⟩ := hq
  by_cases hqA : ∃ b ∈ wheelSystemA G z A₀ x (n + 1), G.Adj q b
  swap
  · exact hdiam.exists_isWheel_of_minimal hG hframe hnone hF hqF h4q.symm h3q.symm
      fun b hb h => hqA ⟨b, hb, h⟩
  have hqA2 := hFA.subset_upper hqF
  by_cases h3A : ∃ a ∈ wheelSystemA G z A₀ x (n + 1), G.Adj (x (n + 3)) a
  · obtain ⟨Y', hY', h⟩ :=
      hdiam.exists_hasSmallerSystem h3A (Or.inr ⟨q, hqA2, h4q.symm, h3q.symm, hqA⟩)
    exact (hnone Y' hY' h).elim
  · exact hdiam.exists_isWheel_of_no_adj_set hG hframe hnone hqA2 h4q.symm h3q.symm hA hqA
      fun a ha h => h3A ⟨a, ha, h⟩

end PaperLib.PerfectGraph
