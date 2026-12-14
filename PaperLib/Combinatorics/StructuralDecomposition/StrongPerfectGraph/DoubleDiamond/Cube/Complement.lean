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
import Cslib.Tactic.Membership

/-!
# Cubes under complementation

This file shows that the complement of a cube `(A, B, C, D)` is the cube `(D, C, A, B)`, that
maximality is kept, and that a minor vertex of a cube is a major vertex of the complementary cube.
Several steps of the proof that there is no maximal cube follow from earlier steps by taking
complements, and they use these facts.

## Main results

* `isCube_compl`: the complement of a cube is a cube
* `maximalCube_compl`: the complement of a maximal cube is maximal
* `majorForCube_compl`: minor vertices become major

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### Complete / anticomplete under complementation -/

/-- Complete sets in `G` are anticomplete in `Gᶜ`. -/
private theorem anticomplete_compl_of_complete {S T : Set V} (h : G.IsCompleteBetween S T) :
    Gᶜ.IsAntiCompleteBetween S T := fun _ hs _ ht hadj => hadj.2 (h hs ht)

/-! ### Squares -/

/-- Reversing the orientation of a square swaps its two sides `A` and `B`. -/
private theorem isSquare_swap {A B : Set V} {a₁ b₁ b₂ a₂ : V} (h : IsSquare G A B a₁ b₁ b₂ a₂) :
    IsSquare G B A b₁ a₁ a₂ b₂ := by
  obtain ⟨hhole, ha₁, ha₂, hb₁, hb₂⟩ := h
  refine ⟨?_, hb₁, hb₂, ha₁, ha₂⟩
  have h1 : IsHoleList G [a₂, b₂, b₁, a₁] := by
    have hr := isHoleList_reverse hhole
    simpa using hr
  have h2 := isHoleList_rotate h1 2
  simpa using h2

/-- Square-connectivity is symmetric in its two sides. -/
private theorem squareConnected_symm {A B : Set V} (h : SquareConnected G A B) :
    SquareConnected G B A := by
  obtain ⟨⟨hA, hB⟩, h1, h2⟩ := h
  refine ⟨⟨hB, hA⟩, ?_, ?_⟩
  · intro X Y hXY hd hX hY
    obtain ⟨a₁, b₁, b₂, a₂, hsq, hm1, hm2⟩ := h2 X Y hXY hd hX hY
    exact ⟨b₁, a₁, a₂, b₂, isSquare_swap hsq, hm1, hm2⟩
  · intro X Y hXY hd hX hY
    obtain ⟨a₁, b₁, b₂, a₂, hsq, hm1, hm2⟩ := h1 X Y hXY hd hX hY
    exact ⟨b₁, a₁, a₂, b₂, isSquare_swap hsq, hm1, hm2⟩

/-- Antisquare-connectivity is symmetric in its two sides. -/
private theorem antisquareConnected_symm {A B : Set V} (h : AntisquareConnected G A B) :
    AntisquareConnected G B A := squareConnected_symm h

/-! ### Cubes -/

/-- `IsCube` is invariant under simultaneously swapping the two "square" sets and the two
"antisquare" sets. -/
theorem isCube_swap {A B C D : Set V} (h : IsCube G A B C D) : IsCube G B A D C := by
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, nA, nB, nC, nD⟩,
    ⟨cAC, cBD, aAD, aBC⟩, sAB, sCD⟩ := h
  exact ⟨⟨⟨dAB.symm, dBD, dBC, dAD, dAC, dCD.symm⟩, nB, nA, nD, nC⟩,
    ⟨cBD, cAC, aBC, aAD⟩,
    squareConnected_symm sAB, antisquareConnected_symm sCD⟩

/-- **The complement of a cube is a cube**, with the quadruple re-ordered as `(D, C, A, B)`. -/
theorem isCube_compl {A B C D : Set V} (h : IsCube G A B C D) : IsCube Gᶜ D C A B := by
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, nA, nB, nC, nD⟩,
    ⟨cAC, cBD, aAD, aBC⟩, sAB, sCD⟩ := h
  refine ⟨⟨⟨dCD.symm, dAD.symm, dBD.symm, dAC.symm, dBC.symm, dAB⟩, nD, nC, nA, nB⟩,
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact SimpleGraph.isCompleteBetween_compl_iff.mpr ⟨dAD.symm, aAD.symm⟩
  · exact SimpleGraph.isCompleteBetween_compl_iff.mpr ⟨dBC.symm, aBC.symm⟩
  · exact (anticomplete_compl_of_complete cBD).symm
  · exact (anticomplete_compl_of_complete cAC).symm
  · exact squareConnected_symm sCD
  · unfold AntisquareConnected
    rw [compl_compl]
    exact sAB

/-- The inverse transport, obtained by composing `isCube_compl` in `Gᶜ` with `isCube_swap`. -/
private theorem isCube_of_compl {A' B' C' D' : Set V} (h : IsCube Gᶜ A' B' C' D') :
    IsCube G C' D' B' A' := by
  have h1 : IsCube Gᶜᶜ D' C' A' B' := isCube_compl h
  rw [compl_compl] at h1
  exact isCube_swap h1

/-- **The complement of a maximal cube is a maximal cube.** -/
theorem maximalCube_compl {A B C D : Set V} (h : MaximalCube G A B C D) :
    MaximalCube Gᶜ D C A B := by
  refine ⟨isCube_compl h.1, ?_⟩
  intro A' B' C' D' hcube hDA' hCB' hAC' hBD'
  obtain ⟨e1, e2, e3, e4⟩ := h.2 C' D' B' A' (isCube_of_compl hcube) hAC' hBD' hCB' hDA'
  exact ⟨e4, e3, e1, e2⟩

/-! ### Minor and major vertices -/

section MinorMajor

variable {A B C D : Set V} {v : V}

/-- A vertex of the cube is adjacent to an outside vertex `v` in `Gᶜ` iff it is not adjacent in `G`.
-/
private theorem mem_compl_nbr (hv : v ∉ A ∪ B ∪ C ∪ D) {u : V} (hu : u ∈ A ∪ B ∪ C ∪ D) :
    (u ∈ Gᶜ.neighborSet v ∩ (A ∪ B ∪ C ∪ D) ↔ u ∉ G.neighborSet v ∩ (A ∪ B ∪ C ∪ D)) := by
  constructor
  · rintro ⟨hadj, -⟩ ⟨hadj', -⟩
    exact hadj.2 hadj'
  · intro hcon
    refine ⟨⟨fun he => hv (by rw [he]; exact hu), fun hadj => hcon ⟨hadj, hu⟩⟩, hu⟩

/-- **A minor vertex of a cube is a major vertex of the complementary cube.** -/
theorem majorForCube_compl (hcube : IsCube G A B C D)
    (h : MinorForCube G A B C D v) : MajorForCube Gᶜ D C A B v := by
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, -⟩, -, -⟩ := hcube
  obtain ⟨hv, hsub, hcompl⟩ := h
  have hKeq : D ∪ C ∪ A ∪ B = A ∪ B ∪ C ∪ D := by
    ext u; simp only [Set.mem_union]; tauto
  have hv' : v ∉ D ∪ C ∪ A ∪ B := by rw [hKeq]; exact hv
  have hnb : ∀ u : V, u ∈ A ∪ B ∪ C ∪ D →
      (u ∈ Gᶜ.neighborSet v ∩ (D ∪ C ∪ A ∪ B) ↔ u ∉ G.neighborSet v ∩ (A ∪ B ∪ C ∪ D)) := by
    intro u hu
    rw [hKeq]
    exact mem_compl_nbr hv hu
  refine ⟨hv', ?_, ?_⟩
  · -- the four "includes" clauses are the four "is included in" clauses of `MinorForCube`
    have key : ∀ S T : Set V, S ⊆ A ∪ B ∪ C ∪ D →
        (∀ u : V, u ∈ S → u ∉ T) →
        G.neighborSet v ∩ (A ∪ B ∪ C ∪ D) ⊆ T →
        S ⊆ Gᶜ.neighborSet v ∩ (D ∪ C ∪ A ∪ B) := by
      intro S T hSK hST hXT u hu
      exact (hnb u (hSK hu)).mpr (fun hx => hST u hu (hXT hx))
    rcases hsub with hs | hs | hs | hs
    · exact Or.inl (key (D ∪ C) (A ∪ B) (by intro u hu; rcases hu with h | h <;> simp [h])
        (by
          rintro u (hu | hu) (h | h)
          · exact (Set.disjoint_left.mp dAD.symm hu) h
          · exact (Set.disjoint_left.mp dBD.symm hu) h
          · exact (Set.disjoint_left.mp dAC.symm hu) h
          · exact (Set.disjoint_left.mp dBC.symm hu) h) hs)
    · exact Or.inr (Or.inl (key (A ∪ B) (C ∪ D) (by intro u hu; rcases hu with h | h <;> simp [h])
        (by
          rintro u (hu | hu) (h | h)
          · exact (Set.disjoint_left.mp dAC hu) h
          · exact (Set.disjoint_left.mp dAD hu) h
          · exact (Set.disjoint_left.mp dBC hu) h
          · exact (Set.disjoint_left.mp dBD hu) h) hs))
    · exact Or.inr (Or.inr (Or.inl
        (key (D ∪ B) (A ∪ C) (by intro u hu; rcases hu with h | h <;> simp [h])
        (by
          rintro u (hu | hu) (h | h)
          · exact (Set.disjoint_left.mp dAD.symm hu) h
          · exact (Set.disjoint_left.mp dCD.symm hu) h
          · exact (Set.disjoint_left.mp dAB.symm hu) h
          · exact (Set.disjoint_left.mp dBC hu) h) hs)))
    · exact Or.inr (Or.inr (Or.inr
        (key (C ∪ A) (B ∪ D) (by intro u hu; rcases hu with h | h <;> simp [h])
        (by
          rintro u (hu | hu) (h | h)
          · exact (Set.disjoint_left.mp dBC.symm hu) h
          · exact (Set.disjoint_left.mp dCD hu) h
          · exact (Set.disjoint_left.mp dAB hu) h
          · exact (Set.disjoint_left.mp dAD hu) h) hs)))
  · -- the anticomplete clause is the complete clause of `MinorForCube`
    intro s hs t ht hadj
    have hsK : s ∈ A ∪ B ∪ C ∪ D := by
      rcases hs.1 with h | h
      · exact Or.inr h
      · exact Or.inl (Or.inl (Or.inr h))
    have htK : t ∈ A ∪ B ∪ C ∪ D := by
      rcases ht.1 with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl (Or.inl h))
    have hsX : s ∈ G.neighborSet v ∩ (A ∪ B ∪ C ∪ D) := by
      by_contra hcon
      exact hs.2 ((hnb s hsK).mpr hcon)
    have htX : t ∈ G.neighborSet v ∩ (A ∪ B ∪ C ∪ D) := by
      by_contra hcon
      exact ht.2 ((hnb t htK).mpr hcon)
    have hsAC : s ∈ G.neighborSet v ∩ (A ∪ B ∪ C ∪ D) ∩ (B ∪ D) := by
      refine ⟨hsX, ?_⟩
      rcases hs.1 with h | h
      · exact Or.inr h
      · exact Or.inl h
    have htBD : t ∈ G.neighborSet v ∩ (A ∪ B ∪ C ∪ D) ∩ (A ∪ C) := by
      refine ⟨htX, ?_⟩
      rcases ht.1 with h | h
      · exact Or.inr h
      · exact Or.inl h
    exact hadj.2 (hcompl htBD hsAC).symm

end MinorMajor

end PaperLib.PerfectGraph
