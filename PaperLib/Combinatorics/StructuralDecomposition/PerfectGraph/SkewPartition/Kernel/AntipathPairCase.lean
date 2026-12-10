/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.MixedParity
import Mathlib.Tactic.TypeStar

/-!
# The antipath pair case

In the proof of the kernel theorem, a component of `A` that forms an antipath pair with an
anticomponent of `B` gives a balanced skew partition. So this case cannot occur when there is none.

## Main results

* `false_of_antipathPair_balanced`: this case is impossible

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
/-- Let `G` be Berge with no balanced skew partition, let `(A, B)` be a skew partition, and let `W ⊆
B` be anticonnected. Let `A₁` be a component of `A` with no `W`-complete vertex such that `(A₁, W)`
is balanced. Then `A₁` and an anticomponent of `B` do not form an antipath pair. -/
theorem false_of_antipathPair_balanced [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {A B W A₁ B₂ : Set V}
    (hAB : IsSkewPartition G A B) (hWB : W ⊆ B) (hWanti : AnticonnectedSet G W)
    (hA₁ : IsComponent G A A₁)
    (hnoWcomp : ∀ v ∈ A₁, ¬ VertexComplete G v W)
    (hbal1 : Balanced G A₁ W)
    (hpair : IsAntipathPair G A B A₁ B₂)
    (hcon : ¬ AdmitsBalancedSkewPartition G) :
    False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨-, -, hB₂, q₁, u, v, hu, hv, huv, hq₁, hq₁int, hq₁odd⟩ := hpair
  have huW : u ∉ W := by
    intro hu'
    exact Set.disjoint_left.mp hAB.2.1 (hA₁.1 hu) (hWB hu')
  have hvW : v ∉ W := by
    intro hv'
    exact Set.disjoint_left.mp hAB.2.1 (hA₁.1 hv) (hWB hv')
  have hunon : ∃ w ∈ W, ¬ G.Adj u w := by
    have hn := hnoWcomp u hu
    simp only [VertexComplete, not_forall] at hn
    obtain ⟨w, hw, hnw⟩ := hn
    exact ⟨w, hw, hnw⟩
  have hvnon : ∃ w ∈ W, ¬ G.Adj v w := by
    have hn := hnoWcomp v hv
    simp only [VertexComplete, not_forall] at hn
    obtain ⟨w, hw, hnw⟩ := hn
    exact ⟨w, hw, hnw⟩
  obtain ⟨q₂, hq₂, hq₂int⟩ :=
    exists_antipath_interior_in
      hWanti huW hvW hunon hvnon
  rcases Nat.even_or_odd (pathLength q₂) with hq₂even | hq₂odd
  · exact hcon (isLoose_and_balanced_of_mixed_parity G hG A B hAB
      (Or.inr ⟨u, v, q₁, q₂, hA₁.1 hu, hA₁.1 hv, hq₁,
        (fun x hx => hB₂.1 (hq₁int x hx)), hq₁odd, hq₂,
        (fun x hx => hWB (hq₂int x hx)), hq₂even⟩)).2
  · exact hbal1.2 u v q₂ hu hv huv hq₂ hq₂int hq₂odd

end PaperLib.PerfectGraph
