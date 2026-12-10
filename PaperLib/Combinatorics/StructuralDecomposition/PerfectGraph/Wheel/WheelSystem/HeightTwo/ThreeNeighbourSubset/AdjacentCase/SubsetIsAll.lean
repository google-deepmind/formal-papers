/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.NonCutVertices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.CommonFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SecondHubCase
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.ThreeNeighbourSubset.AdjacentCase.OtherHubVertex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.ThreeNeighbourSubset.AdjacentCase.TwoCompleteVertices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.ThreeNeighbourSubset.RemovableVertex
import Mathlib.Tactic.TypeStar

/-!
# The case where `x₂` sees `y`

Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y` satisfy
the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub, also
inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y₀ = Y \ {y}` empty or anticonnected,
and let `A ⊆ A₁` be a good set of minimum size. Suppose the conclusion of the theorem fails for `Y`.
This file shows that the only connected subset of `A` that contains neighbours of `x₀`, `x₁` and
`x₂` is `A` itself, in the case where `x₂` is adjacent to `y`. The minimality of `A` gives a
removable vertex `f`. A vertex of `Y₀` cannot be the reason `A \ {f}` fails to be good, and `y`
cannot be either, since it is adjacent to `x₂`. So `f` is the only neighbour of `y` in `A`, and this
leads to a contradiction.

## Main results

* `eq_of_connected_subset_of_adj_third_term`: the subset is `A`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Derives a contradiction when `x 2` is adjacent to `y` and no proper anticonnected subset of `Y`
containing `y` still has a vertex nonadjacent to `x 2`. -/
private theorem minimalHubContradiction [Finite V] (G : SimpleGraph V) (hG : InF7 G) (z : V)
    (A₀ : Set V)
    (hframe : IsFrame G z A₀) (x : ℕ → V) (hws : IsWheelSystem G z A₀ x 2)
    (Y : Set V) (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    (y : V) (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    (A : Set V) (hA : IsGoodSet G z A₀ x Y y A)
    (hcex : ¬ HeightTwoConclusion G z A₀ x Y)
    (h2y : G.Adj (x 2) y)
    (hminhub : ∀ Y₀ : Set V, Y₀ ⊆ Y → y ∈ Y₀ → AnticonnectedSet G Y₀ →
      (∃ v ∈ Y₀, ¬ G.Adj v (x 2)) → Y₀ = Y) : False := by
  have := Fintype.ofFinite V
  classical
  have ⟨_, hYanti, _, _, hYx2, hYn2⟩ := hHyp
  -- Since `x 2` is not `Y`-complete, some `v ∈ Y` is nonadjacent to `x 2`, and `v ≠ y`.
  obtain ⟨v, hvY, hv2⟩ : ∃ v ∈ Y, ¬ G.Adj v (x 2) := by
    by_contra hcon
    refine hYx2 fun q hq => ?_
    by_contra hnadj
    exact hcon ⟨q, hq, fun hc => hnadj hc.symm⟩
  have hvy : v ≠ y := fun he => hv2 (he ▸ h2y.symm)
  -- Since `Y` has at least two elements, two vertices can be deleted without losing
  -- anticonnectedness.
  have hns : ¬ Y.Subsingleton := fun hsub => hvy (hsub hvY hyY)
  obtain ⟨a, haY, b, hbY, hab, hAa, hAb⟩ := exists_two_nonanticut hYanti hns
  -- Any such vertex other than `y` must equal `v` by `hminhub`.
  have hforced : ∀ u ∈ Y, u ≠ y → AnticonnectedSet G (Y \ {u}) → u = v := by
    intro u huY huy hanti
    by_contra hne
    have heq : Y \ {u} = Y :=
      hminhub (Y \ {u}) (fun _ hq => hq.1) ⟨hyY, huy.symm⟩ hanti ⟨v, ⟨hvY, Ne.symm hne⟩, hv2⟩
    exact (heq.symm ▸ huY).2 rfl
  -- At most one of `a, b` equals `y`, so `Y \ {v}` is anticonnected.
  have hvanti : AnticonnectedSet G (Y \ {v}) := by
    by_cases hay : a = y
    · have hby : b ≠ y := fun h => hab (hay.trans h.symm)
      rw [← hforced b hbY hby hAb]
      exact hAb
    · rw [← hforced a haY hay hAa]
      exact hAa
  obtain ⟨hvA1, hvz⟩ := hYn2 v hvY hv2
  obtain ⟨A', hA', hA'min⟩ := exists_minimal_isGoodSet hframe hws hHyp hvA1
  have hznot : ¬ VertexComplete G z (Y \ {v}) :=
    not_vertexComplete_z_of_not_adj_third_term hG hframe hws hHyp ih hvY hvz
      (Or.inr hvanti) hA' hA'min hcex (fun hc => hv2 hc.symm)
  rcases third_term_complete_or_rim_path G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0 A hA
      with hleft | ⟨hzY, -⟩
  · exact hleft.2 h2y
  · exact hznot (fun q hq => hzY q hq.1)

omit [DecidableEq V] [Fintype V] in
/-- Derives a contradiction when `y` has a unique neighbour `f` in `A` and `x 2` is adjacent to `y`.
-/
private theorem uniqueNeighbourContradiction [Finite V] (G : SimpleGraph V) (hG : InF7 G) (z : V)
    (A₀ : Set V)
    (hframe : IsFrame G z A₀) (x : ℕ → V) (hws : IsWheelSystem G z A₀ x 2)
    (Y : Set V) (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    (y : V) (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    (A : Set V) (hA : IsGoodSet G z A₀ x Y y A)
    (hcex : ¬ HeightTwoConclusion G z A₀ x Y)
    (h2y : G.Adj (x 2) y)
    {f : V} (hyuniq : ∀ a ∈ A, G.Adj y a → a = f) : False := by
  have := Fintype.ofFinite V
  classical
  refine minimalHubContradiction G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0 A hA
    hcex h2y ?_
  rintro Y₀ hsub hyY₀ hanti ⟨v, hvY₀, hv2⟩
  by_contra hneq
  have hcard0 : Y₀.ncard < Y.ncard :=
    Set.ncard_lt_ncard (LE.le.ssubset_of_ne hsub hneq) (Set.toFinite Y)
  have hx2c : ¬ VertexComplete G (x 2) Y₀ := fun hc => hv2 (hc v hvY₀).symm
  obtain ⟨c, hcA, d, hdA, hcd, hcY, hdY⟩ :=
    exists_two_complete_mem_goodSet G hG z A₀ hframe x hws Y hHyp ih y A hA
      Y₀ hsub hanti hx2c hcard0
  exact hcd ((hyuniq c hcA (hcY y hyY₀).symm).trans (hyuniq d hdA (hdY y hyY₀).symm).symm)

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y`
satisfy the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub,
also inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y₀ = Y \ {y}` empty or
anticonnected, and let `A ⊆ A₁` be a good set of minimum size. Suppose the conclusion of the theorem
fails for `Y`. Suppose `x₂` is adjacent to `y`. If `F ⊆ A` is connected and contains neighbours of
`x₀`, `x₁` and `x₂`, then `F = A`. -/
theorem eq_of_connected_subset_of_adj_third_term [Finite V] (G : SimpleGraph V) (hG : InF7 G) (z :
    V) (A₀ : Set V)
    (hframe : IsFrame G z A₀) (x : ℕ → V) (hws : IsWheelSystem G z A₀ x 2)
    (Y : Set V) (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    (y : V) (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    (A : Set V) (hA : IsGoodSet G z A₀ x Y y A)
    (hAmin : ∀ B : Set V, IsGoodSet G z A₀ x Y y B → A.ncard ≤ B.ncard)
    (hcex : ¬ HeightTwoConclusion G z A₀ x Y)
    (h2y : G.Adj (x 2) y) :
    ∀ F : Set V, F ⊆ A → ConnectedSet G F →
      (∃ a ∈ F, G.Adj (x 0) a) → (∃ a ∈ F, G.Adj (x 1) a) → (∃ a ∈ F, G.Adj (x 2) a) →
      F = A := by
  have := Fintype.ofFinite V
  classical
  intro F hFA hFconn hF0 hF1 hF2
  by_contra hFne
  have ⟨hAA1, _, _, _, _, _, _⟩ := hA
  -- Choose `f ∈ A \ F` with `A \ {f}` connected and identify which neighbour clause fails.
  obtain ⟨f, _, _, hdisj⟩ :=
    exists_removable_vertex_of_minimal G z A₀ x Y y A hA hAmin
      F hFA hFconn hFne hF0 hF1 hF2
  have hy0 : ¬ (∃ y₀ ∈ Y, ¬ G.Adj y₀ (x 2) ∧ VertexAnticomplete G y₀ (A \ {f})) := by
    rintro ⟨y₀, hy₀Y, hy₀2, hy₀anti⟩
    have hy₀uniq : ∀ a ∈ A, G.Adj y₀ a → a = f := fun a haA hadj =>
      by_contra fun hne => hy₀anti a ⟨haA, hne⟩ hadj
    have hne : y₀ ≠ y := by
      rintro rfl
      exact hy₀2 h2y.symm
    have hy₀Y0 : y₀ ∈ Y \ {y} := ⟨hy₀Y, hne⟩
    -- Since `y₀ ∈ Y \ {y}` misses `x 2`, `A` contains two `Y \ {y}`-complete vertices.
    rcases third_term_complete_or_rim_path G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0 A hA
        with hleft | ⟨-, P, hP, hPint, hcard⟩
    · exact hy₀2 (hleft.1 y₀ hy₀Y0).symm
    · obtain ⟨c, hcI, d, hdI, hcd, hcY, hdY⟩ :=
        exists_two_complete_interior hws hAA1 hP hPint hcard
      exact hcd ((hy₀uniq c (hPint c hcI) (hcY y₀ hy₀Y0).symm).trans
        (hy₀uniq d (hPint d hdI) (hdY y₀ hy₀Y0).symm).symm)
  -- Therefore `f` is the unique neighbour of `y` in `A`.
  have hanti : VertexAnticomplete G y (A \ {f}) := hdisj.resolve_left hy0
  refine uniqueNeighbourContradiction G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0 A hA
    hcex h2y fun b hbA hadj => by_contra fun hne => hanti b ⟨hbA, hne⟩ hadj

end PaperLib.PerfectGraph
