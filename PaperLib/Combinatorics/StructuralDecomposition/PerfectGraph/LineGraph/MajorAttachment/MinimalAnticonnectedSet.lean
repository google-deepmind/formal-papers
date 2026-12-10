/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.TypeStar

/-!
# A minimal anticonnected set

This file shows that one may assume `Y` is minimal in the major attachment theorem. Any
anticonnected `Y` whose complete edges do not saturate `L(H)` contains a minimal subset with the
same two properties.

## Main results

* `exists_minimal_anticonnected_nonsaturating`: a minimal anticonnected set whose complete edges do
  not saturate

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- If `Y` is anticonnected and its `Y`-complete edges do not saturate `L(H)`, then some subset `Y₀`
of `Y` has the same two properties and is minimal: every anticonnected proper subset of `Y₀` has
complete edges that saturate `L(H)`. -/
theorem exists_minimal_anticonnected_nonsaturating
    {V : Type*} [Finite V] (G : SimpleGraph V)
    {n : ℕ} (H : SimpleGraph (Fin n)) (K : Set V) (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V) (hYanti : AnticonnectedSet G Y)
    (hnotsat : ¬ SaturatesLineGraph H
      {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, VertexComplete G (↑(φ ⟨e, he⟩) : V) Y}) :
    ∃ Y₀ : Set V, Y₀ ⊆ Y ∧ AnticonnectedSet G Y₀ ∧
      (¬ SaturatesLineGraph H
        {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, VertexComplete G (↑(φ ⟨e, he⟩) : V) Y₀}) ∧
      ∀ Y₁ : Set V, Y₁ ⊂ Y₀ → AnticonnectedSet G Y₁ →
        SaturatesLineGraph H
          {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
            VertexComplete G (↑(φ ⟨e, he⟩) : V) Y₁} := by
  have := Fintype.ofFinite V
  classical
  -- The property "`Z` is a subset of `Y`, anticonnected, and its common neighbours in `L(H)`
  -- do not saturate `L(H)`".
  set P : Set V → Prop := fun Z => Z ⊆ Y ∧ AnticonnectedSet G Z ∧
    ¬ SaturatesLineGraph H
      {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, VertexComplete G (↑(φ ⟨e, he⟩) : V) Z} with hP
  have hex : ∃ k : ℕ, ∃ Z : Set V, P Z ∧ Z.ncard = k :=
    ⟨Y.ncard, Y, ⟨subset_rfl, hYanti, hnotsat⟩, rfl⟩
  obtain ⟨Z, hZ, hZcard⟩ := Nat.find_spec hex
  refine ⟨Z, hZ.1, hZ.2.1, hZ.2.2, ?_⟩
  intro Y₁ hlt hanti
  by_contra hns
  have hPY₁ : P Y₁ := ⟨hlt.subset.trans hZ.1, hanti, hns⟩
  have hle : Nat.find hex ≤ Y₁.ncard := Nat.find_le ⟨Y₁, hPY₁, rfl⟩
  have hlt' : Y₁.ncard < Z.ncard := Set.ncard_lt_ncard hlt (Set.toFinite Z)
  omega

end PaperLib.PerfectGraph
