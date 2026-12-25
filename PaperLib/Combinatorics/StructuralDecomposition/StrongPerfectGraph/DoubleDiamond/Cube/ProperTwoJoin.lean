/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.OutsideComponents
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.ComponentSides
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.MinorOrMajor
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.Squares
import Mathlib.Tactic.TypeStar

/-!
# A proper 2-join from a cube with no major vertex

Let `(A, B, C, D)` be a maximal cube in a graph `G` in `F₅` that admits no balanced skew partition,
and suppose no vertex is major for it. Then all vertices outside the cube are minor, and every
component of the minor vertices sees both `A` and `B` and nothing in `C ∪ D`, or the other way
round. Let `X₁` be `A ∪ B` with the components of the first kind, and let `X₂` be the set of all
other vertices. The edges between `X₁` and `X₂` are those between `A` and `C` and those between `B`
and `D`. So `X₁` and `X₂` form a proper 2-join.

## Main results

* `CubeSetup.admitsProper2Join_of_no_major`: the proper 2-join

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A B C D X S T : Set V}

/-- Let `S` and `T` be subsets of `X` such that every vertex of `S` has a neighbour in `T` and every
vertex of `T` has one in `S`. Suppose every other vertex of `X` lies in a connected subset of `X`
that sees `S`. Then every vertex of `X` reaches both `S` and `T` inside `X`. -/
private theorem exists_reachableIn (hSX : S ⊆ X) (hTX : T ⊆ X) (hST : ∀ s ∈ S, ∃ t ∈ T, G.Adj s t)
    (hTS : ∀ t ∈ T, ∃ s ∈ S, G.Adj t s)
    (hX : ∀ v ∈ X, v ∉ S → v ∉ T → ∃ P ⊆ X, ConnectedSet G P ∧ v ∈ P ∧ ∃ s ∈ S, ∃ x ∈ P, G.Adj s x)
    (v : V) (hv : v ∈ X) : (∃ s ∈ S, ReachableIn G X v s) ∧ ∃ t ∈ T, ReachableIn G X v t := by
  have hvS : ∃ s ∈ S, ReachableIn G X v s := by
    by_cases hvS : v ∈ S
    · exact ⟨v, hvS, .refl hv⟩
    by_cases hvT : v ∈ T
    · obtain ⟨s, hs, hvs⟩ := hTS v hvT
      exact ⟨s, hs, .of_adj hv (hSX hs) hvs⟩
    · obtain ⟨P, hPX, hP, hvP, s, hs, x, hx, hsx⟩ := hX v hv hvS hvT
      exact ⟨s, hs, (hP.reachableIn hPX hvP hx).trans (.of_adj (hPX hx) (hSX hs) hsx.symm)⟩
  refine ⟨hvS, ?_⟩
  obtain ⟨s, hs, hvs⟩ := hvS
  obtain ⟨t, ht, hst⟩ := hST s hs
  exact ⟨t, ht, hvs.trans (.of_adj (hSX hs) (hTX ht) hst)⟩

/-- Let `(A, B, C, D)` be a maximal cube in a graph `G` in `F₅` that admits no balanced skew
partition. If no vertex is major for the cube, then `G` admits a proper 2-join. -/
theorem CubeSetup.admitsProper2Join_of_no_major [Finite V] (h : CubeSetup G A B C D)
    (hmajor : ∀ v, ¬ MajorForCube G A B C D v) : AdmitsProper2Join G := by
  have hK := h.toIsCube
  have hminor : ∀ v ∉ A ∪ B ∪ C ∪ D, MinorForCube G A B C D v := fun v hv =>
    (minor_or_major h.toInF5 h.toMaximalCube hv).resolve_right (hmajor v)
  set X₁ := withMinors G A B C D (A ∪ B) with hX₁
  have hABX₁ : A ∪ B ⊆ X₁ := Set.subset_union_left
  have hCDX₁ : ∀ v ∈ C ∪ D, v ∉ X₁ := fun v hv hvX₁ => by
    rcases mem_or_minor_of_mem_withMinors hvX₁ with hv' | hv'
    · have hAC := Set.disjoint_left.mp hK.disjoint_A_C
      have hAD := Set.disjoint_left.mp hK.disjoint_A_D
      have hBC := Set.disjoint_left.mp hK.disjoint_B_C
      have hBD := Set.disjoint_left.mp hK.disjoint_B_D
      rcases hv with hv | hv <;> rcases hv' with hv' | hv'
      exacts [hAC hv' hv, hBC hv' hv, hAD hv' hv, hBD hv' hv]
    · exact hv'.notMem (hv.elim (fun hv => Or.inl (Or.inr hv)) Or.inr)
  -- a vertex of `X₁` outside `A ∪ B` lies in a component of the first kind
  have hcomp₁ : ∀ v ∈ X₁, v ∉ A ∪ B → ∃ P, IsMinorComponent G A B C D P ∧ v ∈ P ∧
      P ⊆ X₁ ∧ G.IsAntiCompleteBetween (C ∪ D) P ∧ ∃ a ∈ A, ∃ x ∈ P, G.Adj a x := by
    rintro v (hv | ⟨P, hP, hvP, n, hn, x, hx, hnx⟩) hv'
    · exact (hv' hv).elim
    · rcases hP.sides h with ⟨hCD, hA, -⟩ | ⟨hAB, -, -⟩
      · exact ⟨P, hP, hvP, fun y hy => Or.inr ⟨P, hP, hy, n, hn, x, hx, hnx⟩, hCD, hA⟩
      · exact (hAB hn hx hnx).elim
  -- a vertex outside `X₁` and outside `C ∪ D` lies in a component of the second kind
  have hcomp₂ : ∀ v ∉ X₁, v ∉ C ∪ D → ∃ P, IsMinorComponent G A B C D P ∧ v ∈ P ∧
      P ⊆ X₁ᶜ ∧ G.IsAntiCompleteBetween (A ∪ B) P ∧ ∃ c ∈ C, ∃ x ∈ P, G.Adj c x := by
    intro v hv hv'
    obtain ⟨P, hP, hvP⟩ := MinorForCube.exists_isMinorComponent_mem (hminor v (by
      rintro ((hvAB | hvC) | hvD)
      exacts [hv (hABX₁ hvAB), hv' (Or.inl hvC), hv' (Or.inr hvD)]))
    rcases hP.sides h with ⟨-, ⟨a, ha, haP⟩, -⟩ | ⟨hAB, hC, -⟩
    · exact (hv (Or.inr ⟨P, hP, hvP, a, Or.inl ha, haP⟩)).elim
    · refine ⟨P, hP, hvP, fun y hy hyX₁ => ?_, hAB, hC⟩
      rcases hyX₁ with hyAB | ⟨Q, hQ, hyQ, n, hn, x, hx, hnx⟩
      · exact (hP.minor hy).notMem (Or.inl (Or.inl hyAB))
      · exact hAB hn (hP.isComponent.subset_of_connectedSet_of_mem hQ.isComponent.connectedSet
          hQ.isComponent.subset hyQ hy hx) hnx
  have hcross : ∀ u ∈ X₁, ∀ v ∈ X₁ᶜ, (G.Adj u v ↔ (u ∈ A ∧ v ∈ C) ∨ (u ∈ B ∧ v ∈ D)) := by
    refine fun u hu v hv => ⟨fun huv => ?_, ?_⟩
    · by_cases hvCD : v ∈ C ∪ D
      · by_cases huAB : u ∈ A ∪ B
        · rcases huAB with hu | hu <;> rcases hvCD with hv | hv
          exacts [Or.inl ⟨hu, hv⟩, (hK.anticomplete_A_D hu hv huv).elim,
            (hK.anticomplete_B_C hu hv huv).elim, Or.inr ⟨hu, hv⟩]
        · obtain ⟨P, -, huP, -, hCD, -⟩ := hcomp₁ u hu huAB
          exact (hCD hvCD huP huv.symm).elim
      · obtain ⟨P, hP, hvP, -⟩ := hcomp₂ v hv hvCD
        exact (hv (mem_withMinors_of_adj hu (hP.minor hvP) huv)).elim
    · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
      exacts [hK.complete_A_C hu hv, hK.complete_B_D hu hv]
  have hA : A ⊆ X₁ := Set.subset_union_left.trans hABX₁
  have hB : B ⊆ X₁ := Set.subset_union_right.trans hABX₁
  have hC : C ⊆ X₁ᶜ := fun c hc => hCDX₁ c (Or.inl hc)
  have hD : D ⊆ X₁ᶜ := fun d hd => hCDX₁ d (Or.inr hd)
  -- `A` and `C` have more than one vertex, so the conditions on single vertices hold
  refine ⟨X₁, A, B, X₁ᶜ, C, D, isCompl_compl,
    .of_reachableIn hA hB hK.nonempty_A hK.nonempty_B hK.disjoint_A_B
      (exists_reachableIn hA hB (fun a ha => hK.squareConnected.exists_adj ha)
        (fun b hb => hK.squareConnected.symm.exists_adj hb) fun v hv hvA hvB => ?_)
      fun a b ha => (hK.squareConnected.nontrivial_left.ne_singleton ha).elim,
    .of_reachableIn hC hD hK.nonempty_C hK.nonempty_D hK.disjoint_C_D
      (exists_reachableIn hC hD (fun c hc => hK.antisquareConnected.exists_adj hc)
        (fun d hd => hK.antisquareConnected.symm.exists_adj hd) fun v hv hvC hvD => ?_)
      fun a b ha => (hK.antisquareConnected.nontrivial_left.ne_singleton ha).elim, hcross⟩
  · obtain ⟨P, hP, hvP, hPX, -, hPA⟩ := hcomp₁ v hv fun h => h.elim hvA hvB
    exact ⟨P, hPX, hP.isComponent.connectedSet, hvP, hPA⟩
  · obtain ⟨P, hP, hvP, hPX, -, hPC⟩ := hcomp₂ v hv fun h => h.elim hvC hvD
    exact ⟨P, hPX, hP.isComponent.connectedSet, hvP, hPC⟩

end PaperLib.PerfectGraph
