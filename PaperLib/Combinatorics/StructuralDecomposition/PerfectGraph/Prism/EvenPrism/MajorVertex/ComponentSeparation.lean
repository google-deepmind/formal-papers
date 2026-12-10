/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.SimpleGraph.VertexCritical
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Components
import Mathlib.Tactic.TypeStar

/-!
# Separating two anticomplete sets by components

Let `K \ Z` split into two anticomplete sets `S` and `T`. If no component outside `K ∪ Z` attaches
to both, then the vertices outside `Z` split into two anticomplete sets, one containing `S` and the
other `T`. Each component that attaches to `S` goes to the side of `S`.

## Main results

* `exists_anticomplete_split_of_components`: the complement of `Z` splits into two anticomplete
  sides

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V]

omit [Fintype V] in
/-- Let `K \ Z = S ∪ T` with `S` and `T` disjoint and anticomplete. If no component outside `K ∪ Z`
attaches to both `S` and `T`, then there are disjoint anticomplete sets `L ⊇ S` and `M ⊇ T` whose
union is the complement of `Z`. -/
theorem exists_anticomplete_split_of_components [Finite V] (G : SimpleGraph V) (K Z S T : Set V)
    (hKZ : K \ Z = S ∪ T) (hSZ : ∀ x ∈ S, x ∉ Z) (hTZ : ∀ x ∈ T, x ∉ Z)
    (hSTdisj : Disjoint S T) (hSTanti : G.IsAntiCompleteBetween S T)
    (hno : ∀ C : Set V, IsComponent G (K ∪ Z)ᶜ C →
      (∃ s ∈ S, ∃ c ∈ C, G.Adj s c) →
      (∃ t ∈ T, ∃ c ∈ C, G.Adj t c) → False) :
    ∃ L M : Set V, L ∪ M = Zᶜ ∧ Disjoint L M ∧ G.IsAntiCompleteBetween L M ∧
      S ⊆ L ∧ T ⊆ M := by
  have := Fintype.ofFinite V
  classical
  let L : Set V := S ∪ {x : V | ∃ C : Set V, IsComponent G (K ∪ Z)ᶜ C ∧
    (∃ s ∈ S, ∃ c ∈ C, G.Adj s c) ∧ x ∈ C}
  let M : Set V := Zᶜ \ L
  have hSsubK : S ⊆ K := by
    intro x hx
    have hxST : x ∈ S ∪ T := Or.inl hx
    rw [← hKZ] at hxST
    exact hxST.1
  have hTsubK : T ⊆ K := by
    intro x hx
    have hxST : x ∈ S ∪ T := Or.inr hx
    rw [← hKZ] at hxST
    exact hxST.1
  have hLsubZc : L ⊆ Zᶜ := by
    rintro x (hxS | ⟨C, hC, -, hxC⟩)
    · exact hSZ x hxS
    · exact fun hxZ ↦ hC.1 hxC (Or.inr hxZ)
  have hTsubM : T ⊆ M := by
    intro t ht
    refine ⟨hTZ t ht, ?_⟩
    rintro (htS | ⟨C, hC, -, htC⟩)
    · exact Set.disjoint_left.mp hSTdisj htS ht
    · exact hC.1 htC (Or.inl (hTsubK ht))
  have hMcases : ∀ y ∈ M, y ∈ T ∨ ∃ D : Set V, IsComponent G (K ∪ Z)ᶜ D ∧ y ∈ D := by
    rintro y ⟨hyZ, hyL⟩
    by_cases hyK : y ∈ K
    · have hyKZ : y ∈ K \ Z := ⟨hyK, hyZ⟩
      rw [hKZ] at hyKZ
      rcases hyKZ with hyS | hyT
      · exact False.elim (hyL (Or.inl hyS))
      · exact Or.inl hyT
    · have hyO : y ∈ (K ∪ Z)ᶜ := by
        rintro (h | h)
        · exact hyK h
        · exact hyZ h
      exact Or.inr (exists_isComponent_mem G (K ∪ Z)ᶜ hyO)
  refine ⟨L, M, Set.union_sdiff_cancel' (le_refl L) hLsubZc, Set.disjoint_sdiff_right, ?_,
    Set.subset_union_left, hTsubM⟩
  rintro x (hxS | ⟨C, hC, hCS, hxC⟩) y hyM hxy
  · rcases hMcases y hyM with hyT | ⟨D, hD, hyD⟩
    · exact hSTanti hxS hyT hxy
    · exact hyM.2 (Or.inr ⟨D, hD, ⟨x, hxS, y, hyD, hxy⟩, hyD⟩)
  · rcases hMcases y hyM with hyT | ⟨D, hD, hyD⟩
    · exact hno C hC hCS ⟨y, hyT, x, hxC, hxy.symm⟩
    · by_cases hCD : C = D
      · subst D
        exact hyM.2 (Or.inr ⟨C, hC, hCS, hyD⟩)
      · exact anticomplete_of_isComponent G hC hD hCD hxC hyD hxy

end PaperLib.PerfectGraph
