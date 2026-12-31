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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Anticomponent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Indices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.OddClosedWalk
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.NoLongAntihole.ThreeSets.NeighbourCover
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.CompletePairOutside
import Mathlib.Tactic.TypeStar

/-!
# Graphs in `F₁₁` are complete, bipartite or decomposable

This file shows that every graph in `F₁₁` is complete or bipartite, or admits a balanced skew
partition. This is the last step of the proof of the decomposition theorem for Berge graphs. Suppose
`G` is none of these. Since `G` is Berge and not bipartite, it has a triangle. The vertex set of a
triangle has three anticomponents, so we can choose a largest set `U` with at least three
anticomponents `X₁, X₂, X₃`. If `U` contained every vertex, the complement of `G` would have at
least three components, which the result on complete pairs forbids. So the vertices outside `U` form
a connected set by the same result, and every vertex of `X₁` and `X₂` has a neighbour in it. The
result on connected sets seen by two of three complete sets gives a vertex `v` outside `U` that is
complete to two of the sets `X₁, X₂, X₃`. These two are still anticomponents of `U ∪ {v}`, and `v`
lies in another one. So `U ∪ {v}` is a larger set with at least three anticomponents, which is
impossible.

## Main results

* `eq_top_or_isBipartite_or_admitsBalancedSkewPartition`: the three outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 24.1)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The set `U` has at least three anticomponents, listed as `X 0, X 1, X 2`. -/
private def HasThreeAnticomponents (G : SimpleGraph V) (U : Set V) (X : Fin 3 → Set V) : Prop :=
  (∀ i j, i ≠ j → X i ≠ X j) ∧ ∀ i, IsAnticomponent G U (X i)

/-- Different anticomponents of a set are complete to each other. -/
private theorem HasThreeAnticomponents.complete {U : Set V} {X : Fin 3 → Set V}
    (h : HasThreeAnticomponents G U X) {i j : Fin 3} (hij : i ≠ j) :
    G.IsCompleteBetween (X i) (X j) := fun _ hu _ hw =>
  (h.2 i).complete_sdiff hu ⟨(h.2 j).subset hw, Set.disjoint_right.mp
    ((h.2 i).disjoint (h.2 j) (h.1 i j hij)) hw⟩

/-- The vertex set of a triangle has three anticomponents, its single vertices. -/
private theorem hasThreeAnticomponents_of_triangle {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hca : G.Adj c a) : HasThreeAnticomponents G {a, b, c} ![{a}, {b}, {c}] := by
  have hanti : ∀ x ∈ ({a, b, c} : Set V), IsAnticomponent G {a, b, c} {x} := by
    refine fun x hx => isComponent_singleton_of_isolated hx fun y hy hxy => ?_
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp [hab, hbc, hca, hab.symm, hbc.symm, hca.symm] at hxy
  exact ⟨fin3_pairs (fun _ _ h => h.symm) (by simpa using hab.ne) (by simpa using hca.ne')
    (by simpa using hbc.ne), by simp [Fin.forall_fin_succ, hanti]⟩

/-- Let `X 0, X 1, X 2` be anticomponents of `U`, and let `v` be a vertex outside `U` that is
complete to two of them. Then `U ∪ {v}` has three anticomponents, namely these two and the one
that contains `v`. -/
private theorem HasThreeAnticomponents.union_singleton {U : Set V} {X : Fin 3 → Set V}
    (h : HasThreeAnticomponents G U X) (hXne : ∀ i, (X i).Nonempty) {v : V} (hv : v ∉ U)
    {i j : Fin 3} (hij : i ≠ j) (hi : VertexComplete G v (X i)) (hj : VertexComplete G v (X j)) :
    ∃ Y, HasThreeAnticomponents G (U ∪ {v}) Y := by
  have hanti : ∀ l, VertexComplete G v (X l) → IsAnticomponent G (U ∪ {v}) (X l) := by
    intro l hl
    have := AnticonnectedSet.isAnticomponent_union (T := (U \ X l) ∪ {v}) (h.2 l).connectedSet
      (hXne l) (by
      rintro x hx y (hy | rfl)
      exacts [(h.2 l).complete_sdiff hx hy, (hl x hx).symm])
    rwa [← Set.union_assoc, Set.union_sdiff_cancel (h.2 l).subset] at this
  obtain ⟨C, hC, hvC⟩ := exists_isComponent_mem Gᶜ (U ∪ {v}) (Or.inr rfl : v ∈ U ∪ {v})
  have hCX : ∀ l, C ≠ X l := fun l hl => hv ((h.2 l).subset (hl ▸ hvC))
  exact ⟨![X i, X j, C], fin3_pairs (fun _ _ h => h.symm) (h.1 i j hij) (hCX i).symm (hCX j).symm,
    Fin.forall_fin_succ.mpr ⟨hanti i hi, Fin.forall_fin_two.mpr ⟨hanti j hj, hC⟩⟩⟩

/-- Every finite graph in `F₁₁` is complete or bipartite, or admits a balanced skew partition. This
is statement 24.1 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem eq_top_or_isBipartite_or_admitsBalancedSkewPartition [Finite V] (hG : InF11 G) :
    G = ⊤ ∨ G.IsBipartite ∨ AdmitsBalancedSkewPartition G := by
  by_contra! ⟨htop, hbip, hbsp⟩
  -- a largest set with at least three anticomponents
  obtain ⟨a, b, c, hab, hbc, hca⟩ := exists_triangle_of_not_isBipartite hG.isBerge hbip
  obtain ⟨U, habc, ⟨X, hX⟩, hmax⟩ := exists_maximal_ge_of_wellFoundedGT
    (fun U => ∃ X, HasThreeAnticomponents G U X) _
    ⟨_, hasThreeAnticomponents_of_triangle hab hbc hca⟩
  have hXne : ∀ i, (X i).Nonempty := fun i =>
    nonempty_of_isComponent ⟨a, habc (Or.inl rfl)⟩ (hX.2 i)
  have hU : (U \ X 2) ∪ X 2 = U := Set.sdiff_union_of_subset (hX.2 2).subset
  have hsub : ∀ i, i ≠ 2 → X i ⊆ U \ X 2 := fun i hi =>
    Set.subset_sdiff.mpr ⟨(hX.2 i).subset, (hX.complete hi).disjoint⟩
  obtain ⟨x₀, hx₀⟩ := hXne 0
  obtain ⟨x₁, hx₁⟩ := hXne 1
  obtain ⟨hcover, houtside⟩ := connectedSet_outside_complete_pair G hG.toInF6 hbsp (U \ X 2) (X 2)
    ⟨x₀, hsub 0 (by decide) hx₀⟩ (hXne 2) (hX.2 2).complete_sdiff.symm
  rw [hU] at hcover houtside
  by_cases hUuniv : U = Set.univ
  · -- the complement of `G` would have at least three components
    obtain ⟨⟨B₁, B₂, -, -, -, hB⟩, -⟩ := (hcover hUuniv).resolve_left htop
    have hB := fun i => hB (X i) (hUuniv ▸ hX.2 i)
    grind [hX.1 0 1 (by decide), hX.1 0 2 (by decide), hX.1 1 2 (by decide), hB 0, hB 1, hB 2]
  · -- a vertex outside `U` that is complete to two of the sets gives a larger set
    obtain ⟨hconn, hattach⟩ := houtside hUuniv
    have hattach := hattach ⟨x₀, hsub 0 (by decide) hx₀, x₁, hsub 1 (by decide) hx₁,
      (hX.complete (by decide) hx₀ hx₁).ne⟩
    obtain ⟨v, hv, i, j, hij, hi, hj⟩ := exists_vertex_complete_to_two_of_neighbours hG hbsp hXne
      (fun i => (hX.2 i).connectedSet) (fun i j => hX.complete) hconn
      ⟨0, 1, by decide, fun x hx => hattach x (hsub 0 (by decide) hx),
        fun x hx => hattach x (hsub 1 (by decide) hx)⟩
    exact hv (hmax (hX.union_singleton hXne hv hij hi hj) Set.subset_union_left (Or.inr rfl))

end PaperLib.PerfectGraph
