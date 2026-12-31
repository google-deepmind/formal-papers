/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathCompleteEdges
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.EdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.WheelFromPath.CompleteEndsWheel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar

/-!
# The number of complete edges in a pseudowheel

Let `(X, Y, P)` be a pseudowheel in the class `F₇`, where `P = p₁-⋯-pₙ`. The vertex `p₁` is
`Y`-complete and `pₙ` is not, so the number of `Y`-complete edges of `P` is odd. This file shows
that it is at least three. Suppose that `pᵢ-pᵢ₊₁` is the only one. The second and the last vertex of
`P` are not `Y`-complete, so `pᵢ₋₁` and `pᵢ₊₂` exist, and they are not `Y`-complete. But two
consecutive `Y`-complete vertices of `P` always have such a vertex next to them.

## Main results

* `IsPseudowheel.odd_ncard_completeEdges`: the number of complete edges is odd
* `IsPseudowheel.three_le_ncard_completeEdges`: there are at least three complete edges

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 18.4)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {X Y : Set V} {P : List V} {p₁ pₙ : V}

namespace IsPseudowheel

/-- Let `G` be in `F₇` and let `(X, Y, P)` be a pseudowheel. Then `P` has an odd number of
`Y`-complete edges. This is part of statement 18.4 of Chudnovsky, Robertson, Seymour and Thomas
(2006). -/
theorem odd_ncard_completeEdges (h : IsPseudowheel G X Y P p₁ pₙ) (hG : InF7 G) :
    Odd (listCompleteEdges G Y P).ncard := by
  obtain ⟨v, hv, hne, hvY⟩ := h.exists_vertexComplete_ne_first
  rw [h.odd_ncard_completeEdges_iff hG.toInF5
    ⟨v, ⟨hv, hvY⟩, p₁, ⟨h.first_mem, h.vertexComplete_first⟩, hne⟩]
  exact fun he => h.not_vertexComplete_last (he.mp h.vertexComplete_first)

omit [Finite V] in
/-- The `Y`-complete edges of the path of a pseudowheel miss the first two and the last vertex. -/
private theorem edgeCompleteIndices_subset (h : IsPseudowheel G X Y P p₁ pₙ) :
    edgeCompleteIndices G Y P ⊆ Set.Ico 2 (P.length - 2) := by
  intro i hi
  have hi1 := edgeCompleteIndices_lt hi
  obtain ⟨hiY, hi1Y⟩ := (h.isPathList.mem_edgeCompleteIndices_iff hi1).mp hi
  have h1 := h.eq_zero_or_of_vertexComplete _ hiY
  have h2 := h.eq_zero_or_of_vertexComplete _ hi1Y
  exact ⟨by omega, by omega⟩

/-- Let `G` be in `F₇` and let `(X, Y, P)` be a pseudowheel. Then `P` has at least three
`Y`-complete edges. This is part of statement 18.4 of Chudnovsky, Robertson, Seymour and Thomas
(2006). -/
theorem three_le_ncard_completeEdges (h : IsPseudowheel G X Y P p₁ pₙ) (hG : InF7 G) :
    3 ≤ (listCompleteEdges G Y P).ncard := by
  by_contra hlt
  have hP := h.isPathList
  have hone : (edgeCompleteIndices G Y P).ncard = 1 := by
    obtain ⟨k, hk⟩ := h.odd_ncard_completeEdges hG
    rw [hP.ncard_edgeCompleteIndices]
    omega
  obtain ⟨i, hi⟩ := Set.ncard_eq_one.mp hone
  have himem : i ∈ edgeCompleteIndices G Y P := hi ▸ Set.mem_singleton i
  have hi1 := edgeCompleteIndices_lt himem
  obtain ⟨hiY, hi1Y⟩ := (hP.mem_edgeCompleteIndices_iff hi1).mp himem
  obtain ⟨hi2, hin⟩ := h.edgeCompleteIndices_subset himem
  have huniq : ∀ (k : ℕ) (hk : k + 1 < P.length), VertexComplete G P[k] Y →
      VertexComplete G P[k + 1] Y → k = i := fun k hk hkY hk1Y => by
    have : k ∈ edgeCompleteIndices G Y P := (hP.mem_edgeCompleteIndices_iff hk).mpr ⟨hkY, hk1Y⟩
    rwa [hi] at this
  -- By uniqueness, the vertices before and after this edge are not `Y`-complete.
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hinf : [P[k], P[k + 1], P[k + 2], P[k + 3]] <:+: P :=
    List.infix_iff_getElem?.mpr ⟨k, by simp only [List.length_cons, List.length_nil]; omega,
      fun t ht => by
        simp only [List.length_cons, List.length_nil] at ht
        interval_cases t <;> simp [Nat.add_comm]⟩
  rcases h.vertexComplete_or hG hinf hiY hi1Y with hkY | hkY
  · have := huniq k _ hkY hiY
    omega
  · have := huniq (k + 2) _ hi1Y hkY
    omega

end IsPseudowheel

end PaperLib.PerfectGraph
