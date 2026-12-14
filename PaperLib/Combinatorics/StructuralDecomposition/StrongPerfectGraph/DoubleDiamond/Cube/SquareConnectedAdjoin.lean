/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import Mathlib.Tactic.TypeStar

/-!
# Adding a vertex to a square-connected pair

A pair `(S, T)` is square-connected if every partition of `S` into two nonempty parts is crossed by
a square with two vertices in each set. This file shows that adding a vertex `x` to `S` keeps the
pair square-connected when some square through `x` meets both `S` and `T`. A partition that isolates
`x` is crossed by the new square, and any other partition restricts to a partition of `S` that is
already crossed.

## Main results

* `squareConnected_union_singleton_of_square`: adding a vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- A square of `(S, T)` is a square of `(S', T)` for any larger first side. -/
private theorem isSquare_mono {V : Type*} {G : SimpleGraph V} {S S' T : Set V}
    (hSS' : S ⊆ S') {a₁ b₁ b₂ a₂ : V} (h : IsSquare G S T a₁ b₁ b₂ a₂) :
    IsSquare G S' T a₁ b₁ b₂ a₂ := by
  obtain ⟨hhole, ha₁, ha₂, hb₁, hb₂⟩ := h
  exact ⟨hhole, hSS' ha₁, hSS' ha₂, hb₁, hb₂⟩

/-- Reading a square backwards exchanges the roles of its two first-side vertices. -/
private theorem isSquare_rev {V : Type*} {G : SimpleGraph V} {S T : Set V}
    {a₁ b₁ b₂ a₂ : V} (h : IsSquare G S T a₁ b₁ b₂ a₂) : IsSquare G S T a₂ b₂ b₁ a₁ := by
  obtain ⟨hhole, ha₁, ha₂, hb₁, hb₂⟩ := h
  exact ⟨by simpa using isHoleList_reverse hhole, ha₂, ha₁, hb₂, hb₁⟩

/-- A partition `(Y, Z)` of `S ∪ {x}` with `x ∈ Y` is crossed by a square of `(S ∪ {x}, T)`. -/
private theorem exists_square_of_mem_left {V : Type*} {G : SimpleGraph V} {S T Y Z : Set V}
    {x s t₁ t₂ : V}
    (hS : ∀ X W : Set V, X ∪ W = S → Disjoint X W → X.Nonempty → W.Nonempty →
      ∃ a₁ b₁ b₂ a₂ : V, IsSquare G S T a₁ b₁ b₂ a₂ ∧ a₁ ∈ X ∧ a₂ ∈ W)
    (hs : s ∈ S) (hsq : IsSquare G (S ∪ {x}) T x t₁ t₂ s)
    (hYZ : Y ∪ Z = S ∪ {x}) (hd : Disjoint Y Z) (hZ : Z.Nonempty) (hxY : x ∈ Y) :
    ∃ a₁ b₁ b₂ a₂ : V, IsSquare G (S ∪ {x}) T a₁ b₁ b₂ a₂ ∧ a₁ ∈ Y ∧ a₂ ∈ Z := by
  have hSS' : S ⊆ S ∪ {x} := Set.subset_union_left
  have hZS : Z ⊆ S := fun z hz => by
    rcases (hYZ.symm ▸ Or.inr hz : z ∈ S ∪ {x}) with h | h
    · exact h
    · exact absurd ((Set.mem_singleton_iff.mp h) ▸ hz) (Set.disjoint_left.mp hd hxY)
  by_cases hYS : (Y ∩ S).Nonempty
  · have hpart : (Y ∩ S) ∪ Z = S := by
      ext u
      constructor
      · rintro (⟨-, hu⟩ | hu)
        exacts [hu, hZS hu]
      · intro hu
        rcases (hYZ.symm ▸ hSS' hu : u ∈ Y ∪ Z) with h | h
        exacts [Or.inl ⟨h, hu⟩, Or.inr h]
    obtain ⟨a₁, b₁, b₂, a₂, hsq', hm1, hm2⟩ :=
      hS (Y ∩ S) Z hpart (Set.disjoint_of_subset_left Set.inter_subset_left hd) hYS hZ
    exact ⟨a₁, b₁, b₂, a₂, isSquare_mono hSS' hsq', hm1.1, hm2⟩
  · have hZeqS : S ⊆ Z := fun u hu => by
      rcases (hYZ.symm ▸ hSS' hu : u ∈ Y ∪ Z) with h | h
      · exact absurd ⟨u, h, hu⟩ hYS
      · exact h
    exact ⟨x, t₁, t₂, s, hsq, hxY, hZeqS hs⟩

/-- If `(S, T)` is square-connected, `x ∉ S`, and there is a square `x-t₁-t₂-s` of `(S ∪ {x}, T)`
with `s ∈ S` and `t₁, t₂ ∈ T`, then `(S ∪ {x}, T)` is square-connected. -/
theorem squareConnected_union_singleton_of_square {V : Type*} {G : SimpleGraph V}
    {S T : Set V} {x : V} (hST : SquareConnected G S T)
    (hcross : ∃ s ∈ S, ∃ t₁ ∈ T, ∃ t₂ ∈ T,
      IsSquare G (S ∪ {x}) T x t₁ t₂ s) :
    SquareConnected G (S ∪ {x}) T := by
  obtain ⟨⟨hSnt, hTnt⟩, hS, hT⟩ := hST
  obtain ⟨s, hs, t₁, -, t₂, -, hsq⟩ := hcross
  have hSS' : S ⊆ S ∪ {x} := Set.subset_union_left
  refine ⟨⟨hSnt.mono hSS', hTnt⟩, ?_, ?_⟩
  · intro Y Z hYZ hd hY hZ
    rcases (hYZ.symm ▸ (Or.inr rfl : x ∈ S ∪ {x}) : x ∈ Y ∪ Z) with hxY | hxZ
    · exact exists_square_of_mem_left hS hs hsq hYZ hd hZ hxY
    · obtain ⟨a₁, b₁, b₂, a₂, hsq', hm1, hm2⟩ :=
        exists_square_of_mem_left hS hs hsq (Set.union_comm Z Y ▸ hYZ) hd.symm hY hxZ
      exact ⟨a₂, b₂, b₁, a₁, isSquare_rev hsq', hm2, hm1⟩
  · intro Y Z hYZ hd hY hZ
    obtain ⟨a₁, b₁, b₂, a₂, hsq', hm1, hm2⟩ := hT Y Z hYZ hd hY hZ
    exact ⟨a₁, b₁, b₂, a₂, isSquare_mono hSS' hsq', hm1, hm2⟩

end PaperLib.PerfectGraph
