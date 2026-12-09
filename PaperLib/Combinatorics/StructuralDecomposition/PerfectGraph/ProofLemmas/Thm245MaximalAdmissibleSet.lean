/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core

@[expose] public section


namespace PaperLib.PerfectGraph.Types.Thm245MaximalAdmissibleSet

open PaperLib.PerfectGraph.Types.Core.SPGT

theorem thm245MaximalAdmissibleSet
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (X Y : Set V) (p : List V) (p₁ z : V)
    (hX : AnticonnectedSet G X)
    (hXY : Disjoint X Y) (hcomp : Complete G X Y)
    (hpXY : ∀ w ∈ p, w ∉ X ∪ Y)
    (hXuniq : ∀ w ∈ p, (VertexComplete G w X ↔ w = p₁))
    (hzX : z ∉ X) (hzcomp : VertexComplete G z (X ∪ Y)) :
    ∃ S : Set V,
      AnticonnectedSet G S ∧
      Disjoint S Y ∧ Complete G S Y ∧
      (∀ w ∈ p, w ∉ S ∪ Y) ∧
      (∀ w ∈ p, (VertexComplete G w S ↔ w = p₁)) ∧
      z ∉ S ∧ VertexComplete G z (S ∪ Y) ∧
      ∀ T : Set V, S ⊆ T →
        AnticonnectedSet G T →
        Disjoint T Y → Complete G T Y →
        (∀ w ∈ p, w ∉ T ∪ Y) →
        (∀ w ∈ p, (VertexComplete G w T ↔ w = p₁)) →
        z ∉ T → VertexComplete G z (T ∪ Y) →
        T = S := by
  have := Fintype.ofFinite V
  classical
  let admissible : Set (Set V) :=
    {S |
      AnticonnectedSet G S ∧
      Disjoint S Y ∧ Complete G S Y ∧
      (∀ w ∈ p, w ∉ S ∪ Y) ∧
      (∀ w ∈ p, (VertexComplete G w S ↔ w = p₁)) ∧
      z ∉ S ∧ VertexComplete G z (S ∪ Y)}
  have hXmem : X ∈ admissible := by
    exact ⟨hX, hXY, hcomp, hpXY, hXuniq, hzX, hzcomp⟩
  obtain ⟨S, hXS, hmax⟩ :=
    Set.Finite.exists_le_maximal (Set.toFinite admissible) hXmem
  rcases hmax.1 with ⟨hSanti, hSY, hScomp, hpS, hSuniq, hzS, hzScomp⟩
  refine ⟨S, hSanti, hSY, hScomp, hpS, hSuniq, hzS, hzScomp, ?_⟩
  intro T hST hTanti hTY hTcomp hpT hTuniq hzT hzTcomp
  have hTmem : T ∈ admissible :=
    ⟨hTanti, hTY, hTcomp, hpT, hTuniq, hzT, hzTcomp⟩
  exact Set.Subset.antisymm (hmax.2 hTmem hST) hST

end PaperLib.PerfectGraph.Types.Thm245MaximalAdmissibleSet
