/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.NoEvenTrackOutcomes
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.EndColours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.PairComplementConnected
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackThroughEdgeParts
import Mathlib.Tactic.TypeStar

/-!
# All edges at two vertices lie in `X`

Let `X` be a set of edges of a cyclically 3-connected bipartite graph `H` such that no even track of
length at least four has its two end edges in `X` and no other edge in `X`. Let `D` be a set of
vertices whose only members with neighbours outside `D` are `c₁` and `c₂`, let the other vertices
form a connected set with no edge of `X` inside, and let `c₁` and `c₂` have different colours. If
both `c₁` and `c₂` are ends of edges of `X` that leave `D`, then every edge at `c₁` or `c₂` that
leaves `D` is in `X`. Otherwise there is a track that starts with an edge `x₁c₁` of `X` and an edge
`c₁y` not in `X` and ends with an edge `x₂c₂` of `X`, by the argument for tracks through prescribed
edge parts. Since `c₁` and `x₂` have the same colour, this track is even.

## Main results

* `NoEvenTrackBetweenEdges.mem_of_color_ne`: every edge at `c₁` or `c₂` that leaves `D` is in `X`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} {H : SimpleGraph W} {X : Set (Sym2 W)}

/-- Suppose there is no even track between edges of `X`. Let `x₁c₁` and `c₂x₂` be edges of `X`, and
let a neighbour `y` of `c₁` reach `x₂` by edges outside `X` in a set that does not contain `x₁` and
`c₂`. If `c₁y` is not in `X`, then `c₁` and `c₂` have the same colour. -/
private theorem color_eq_of_reachableIn (hX : NoEvenTrackBetweenEdges H X) (hXE : X ⊆ H.edgeSet)
    (col : H.Coloring Bool) {S : Set W} {c₁ c₂ x₁ x₂ y : W} (h₁ : s(c₁, x₁) ∈ X)
    (h₂ : s(c₂, x₂) ∈ X) (hy : H.Adj c₁ y) (hyX : s(c₁, y) ∉ X)
    (h : ReachableIn (H.deleteEdges X) S y x₂) (hc₁ : c₁ ∉ S) (hc₂ : c₂ ∉ S) (hx₁ : x₁ ∉ S)
    (hx₁c₂ : x₁ ≠ c₂) (hne : c₁ ≠ c₂) : col c₁ = col c₂ := by
  by_contra hcol
  have hy' : (H.deleteEdges X).Adj c₁ y := SimpleGraph.deleteEdges_adj.mpr ⟨hy, hyX⟩
  have h' := h.mono le_rfl (Set.subset_insert c₁ S)
  exact false_of_ne (hX.color_ne hXE col h₁ (Sym2.eq_swap ▸ h₂) (fun h' => hc₁ (h' ▸ h.mem_right))
    hx₁c₂ ((ReachableIn.of_adj (Set.mem_insert _ _) h'.mem_left hy').trans h')
    (by simp [hx₁, (H.mem_edgeSet.mp (hXE h₁)).ne']) (by simp [hc₂, hne.symm])) hcol
    (col.valid (hXE h₂)).symm

/-- Let `H` be cyclically 3-connected and suppose there is no even track between edges of `X`. Let
`D` be a set of vertices whose only members with neighbours outside `D` are `c₁` and `c₂`, let the
other vertices form a connected set with no edge of `X` inside, and let `c₁` and `c₂` have different
colours. If `X` contains an edge at `c₁` that leaves `D` and one at `c₂`, then `X` contains every
edge at `c₁` or `c₂` that leaves `D`. -/
theorem NoEvenTrackBetweenEdges.mem_of_color_ne [Finite W] (hX : NoEvenTrackBetweenEdges H X)
    (hc3 : CyclicallyThreeConnected H) (hXE : X ⊆ H.edgeSet) (col : H.Coloring Bool) {D : Set W}
    {c₁ c₂ : W} (hD : ∀ d ∈ D, ∀ v ∉ D, H.Adj d v → d = c₁ ∨ d = c₂) (hconn : ConnectedSet H Dᶜ)
    (hDX : ∀ x ∉ D, ∀ y ∉ D, s(x, y) ∉ X) (hcol : col c₁ ≠ col c₂) {x₁ x₂ : W} (hx₁ : x₁ ∉ D)
    (h₁ : s(c₁, x₁) ∈ X) (hx₂ : x₂ ∉ D) (h₂ : s(c₂, x₂) ∈ X) {y : W} (hy : y ∉ D) :
    (H.Adj c₁ y → s(c₁, y) ∈ X) ∧ (H.Adj c₂ y → s(c₂, y) ∈ X) := by
  have hne : c₁ ≠ c₂ := fun h => hcol (congrArg col h)
  have hc₁ : c₁ ∈ D := by_contra fun h => hDX c₁ h x₁ hx₁ h₁
  have hc₂ : c₂ ∈ D := by_contra fun h => hDX c₂ h x₂ hx₂ h₂
  have hx : x₁ ≠ x₂ := by
    rintro rfl
    exact false_of_ne hcol (col.valid (hXE h₁)) (col.valid (hXE h₂))
  by_contra hcon
  have hreach : ∀ {a u v}, ReachableIn H (Dᶜ \ {a}) u v →
      ReachableIn (H.deleteEdges X) (Dᶜ \ {a}) u v :=
    fun h => h.deleteEdges fun u hu v hv => hDX u hu.1 v hv.1
  rcases exists_reachableIn_through_parts (X₁ := {x | x ∉ D ∧ s(c₁, x) ∈ X})
    (X₂ := {x | x ∉ D ∧ s(c₂, x) ∈ X}) hD hc₁ hc₂ hne hconn (fun _ h => h.1) (fun _ h => h.1)
    ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩ ⟨x₁, Or.inl ⟨hx₁, h₁⟩, x₂, Or.inr ⟨hx₂, h₂⟩, hx⟩
    (fun x hx => hc3.connectedSet_compl_pair_of_adj (hXE hx.2))
    (fun x hx => hc3.connectedSet_compl_pair_of_adj (hXE hx.2)) ⟨y, hy, by grind⟩ with
    ⟨x₁, hx₁, x₂, hx₂, y, hy, hyX, h⟩ | ⟨x₂, hx₂, x₁, hx₁, y, hy, hyX, h⟩
  · exact hcol (color_eq_of_reachableIn hX hXE col hx₁.2 hx₂.2 hy
      (fun h' => hyX ⟨h.mem_left.1, h'⟩) (hreach h) (fun h => h.1 hc₁) (fun h => h.1 hc₂)
      (fun h => h.2 rfl) (fun h => hx₁.1 (h ▸ hc₂)) hne)
  · exact hcol (color_eq_of_reachableIn hX hXE col hx₂.2 hx₁.2 hy
      (fun h' => hyX ⟨h.mem_left.1, h'⟩) (hreach h) (fun h => h.1 hc₂) (fun h => h.1 hc₁)
      (fun h => h.2 rfl) (fun h => hx₂.1 (h ▸ hc₁)) hne.symm).symm

end PaperLib.PerfectGraph
