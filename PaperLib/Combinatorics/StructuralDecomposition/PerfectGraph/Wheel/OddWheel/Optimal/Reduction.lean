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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.FewestCompleteEdges
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.Optimal.CompleteTriple
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.Optimal.Lines
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.Optimal.NoOddSegment
import Mathlib.Tactic.TypeStar

/-!
# Reducing the odd wheel theorem to its last step

Let `(C, Y)` be an odd wheel in a graph in `F₆`, chosen with `Y` maximal and then with as few
`Y`-complete rim edges as possible. The first step of the proof that `G` has a balanced skew
partition shows that no vertex `v` off `C ∪ Y`, not `Y`-complete, has nonadjacent rim neighbours of
opposite wheel parity. This file puts together the steps of the proof that a graph in `F₆` with an
odd wheel has a balanced skew partition. Take an optimal odd wheel, prove the first step, and use
the attachment theorem to find three consecutive `Y`-complete rim vertices `p₁, p₂, p₃` and a path
`p₁-f₁-⋯-f_k-p₃` with no other edges to the rim. The last step rebuilds the hole through this path
and contradicts optimality. Here it is a hypothesis.

## Main definitions

* `NoRebuildConfig`: the last step of the proof

## Main results

* `admitsBalancedSkewPartition_of_noRebuildConfig`: the theorem from its last step

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- For every odd wheel `(C, Y)` with the fewest `Y`-complete rim edges among odd wheels with hub
`Y`, there is no connected set `F` off `C ∪ Y` with no `Y`-complete vertex, together with three
consecutive `Y`-complete rim vertices `p₁, p₂, p₃` and a path from `p₁` to `p₃` with interior in `F`
and no edges from its interior to the rest of the rim. -/
@[expose] def NoRebuildConfig (G : SimpleGraph V) : Prop :=
  ∀ (C : List V) (Y : Set V), IsWheel G C Y → IsOddWheel G C Y →
    (∀ C' : List V, IsOddWheel G C' Y →
      yEdgeCount G Y C ≤ yEdgeCount G Y C') →
    ∀ F : Set V, (∀ f ∈ F, f ∉ C) → (∀ f ∈ F, f ∉ Y) → ConnectedSet G F →
      (∀ f ∈ F, ¬ VertexComplete G f Y) →
      ∀ p₁ p₂ p₃ : V,
        (∃ k : ℕ, [p₁, p₂, p₃] <+: C.rotate k ∨ [p₃, p₂, p₁] <+: C.rotate k) →
        VertexComplete G p₁ Y → VertexComplete G p₂ Y → VertexComplete G p₃ Y →
        ∀ P : List V, IsPathFrom G P p₁ p₃ → (∀ x ∈ interior P, x ∈ F) →
          (∀ x ∈ interior P, ∀ u ∈ C, u ≠ p₁ → u ≠ p₂ → u ≠ p₃ → ¬ G.Adj x u) → False

/-- No vertex outside `C ∪ Y` that is not `Y`-complete has nonadjacent rim neighbours of opposite
wheel parity. -/
private theorem not_oppositeWheelParity_of_nonadj_nbrs [Finite V] (G : SimpleGraph V) (hG : InF6 G)
    {C : List V} {Y : Set V} (hodd : IsOddWheel G C Y)
    (hYmax : ¬ ∃ (C' : List V) (Y' : Set V), IsOddWheel G C' Y' ∧ Y ⊂ Y')
    (hmin : ∀ C' : List V, IsOddWheel G C' Y →
      yEdgeCount G Y C ≤ yEdgeCount G Y C') :
    ∀ z : V, z ∉ C → z ∉ Y → ¬ VertexComplete G z Y →
      ∀ x y : V, G.Adj z x → G.Adj z y → ¬ G.Adj x y → ¬ OppositeWheelParity G C Y x y := by
  classical
  have := Fintype.ofFinite V
  intro z hzC hzY hznc x y hzx hzy hnadj hopp
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hG
  have hw : IsWheel G C Y := hodd.1
  exact no_bad_vertex_of_no_odd_ext_segment hBerge hG hw hodd hmin
    hzC hzY hznc hzx hzy hnadj hopp
    (no_odd_ext_segment hBerge hw hYmax hzC hzY hznc
      hopp.left_mem hopp.right_mem hopp.ne hzx hzy hnadj)

/-- Let `G` be in `F₆` and suppose `NoRebuildConfig G` holds. If `G` contains an odd wheel, then `G`
admits a balanced skew partition. -/
theorem admitsBalancedSkewPartition_of_noRebuildConfig [Finite V] (G : SimpleGraph V) (hG : InF6 G)
    (hstep : NoRebuildConfig G) :
    (∃ (C : List V) (Y : Set V), IsOddWheel G C Y) → AdmitsBalancedSkewPartition G := by
  classical
  have := Fintype.ofFinite V
  intro hex
  by_contra hno
  obtain ⟨C, Y, hodd, hYmax, hmin0⟩ := exists_optimal_odd_wheel G hex
  have hw : IsWheel G C Y := hodd.1
  have hmin : ∀ C' : List V, IsOddWheel G C' Y →
      yEdgeCount G Y C ≤ yEdgeCount G Y C' := by
    intro C' h
    rw [yEdgeCount_def, yEdgeCount_def]
    exact hmin0 C' h
  obtain ⟨F, p₁, p₂, p₃, P, hFC, hFY, hFconn, hFnc, hblock, hY1, hY2, hY3, hP, hPF, hPno⟩ :=
    exists_complete_triple_path hG hno hodd
      (not_oppositeWheelParity_of_nonadj_nbrs G hG hodd hYmax hmin)
  exact hstep C Y hw hodd hmin F hFC hFY hFconn hFnc p₁ p₂ p₃ hblock hY1 hY2 hY3 P hP hPF hPno

end PaperLib.PerfectGraph
