/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleDiamond.Cube.MajorNeighbourhood
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Attachments inside `C ∪ D` are complete across

Let `(A, B, C, D)` be a cube in a graph in `F₅`, and let `F` be a connected set outside the cube
whose attachments `X` lie in `C ∪ D`. This file shows that `X ∩ C` is complete to `X ∩ D`. Otherwise
a nonadjacent pair `c ∈ X ∩ C`, `d ∈ X ∩ D` joined through `F`, with a square of `(A, B)`, would
form a long prism.

## Main results

* `complete_attachments_of_subset_cd`: `X ∩ C` is complete to `X ∩ D`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Build a prism from explicit triangle adjacencies, distinctness, paths, and cross-adjacencies. -/
private theorem formPrism_of_data {V : Type*} {G : SimpleGraph V}
    {a₁ a₂ a₃ b₁ b₂ b₃ : V} {P₁ P₂ P₃ : List V}
    (ha12 : G.Adj a₁ a₂) (ha13 : G.Adj a₁ a₃) (ha23 : G.Adj a₂ a₃)
    (hb12 : G.Adj b₁ b₂) (hb13 : G.Adj b₁ b₃) (hb23 : G.Adj b₂ b₃)
    (n11 : a₁ ≠ b₁) (n12 : a₁ ≠ b₂) (n13 : a₁ ≠ b₃)
    (n21 : a₂ ≠ b₁) (n22 : a₂ ≠ b₂) (n23 : a₂ ≠ b₃)
    (n31 : a₃ ≠ b₁) (n32 : a₃ ≠ b₂) (n33 : a₃ ≠ b₃)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂) (hP₃ : IsPathFrom G P₃ a₃ b₃)
    (h12 : ∀ u ∈ P₁, ∀ v ∈ P₂, (G.Adj u v ↔ (u = a₁ ∧ v = a₂) ∨ (u = b₁ ∧ v = b₂)))
    (h13 : ∀ u ∈ P₁, ∀ v ∈ P₃, (G.Adj u v ↔ (u = a₁ ∧ v = a₃) ∨ (u = b₁ ∧ v = b₃)))
    (h23 : ∀ u ∈ P₂, ∀ v ∈ P₃, (G.Adj u v ↔ (u = a₂ ∧ v = a₃) ∨ (u = b₂ ∧ v = b₃))) :
    FormPrism G ![a₁, a₂, a₃] ![b₁, b₂, b₃] P₁ P₂ P₃ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ha12.symm, ha13.symm, ha23.symm]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [hb12.symm, hb13.symm, hb23.symm]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp_all
  · simpa using hP₁
  · simpa using hP₂
  · simpa using hP₃
  · simpa using h12
  · simpa using h13
  · simpa using h23

/-- A square in `(A, B)` and a path `P` from nonadjacent `c ∈ C` to `d ∈ D` whose interior lies in
`F` (outside the cube and anticomplete to `A ∪ B`) give a long prism, contradicting `InF5 G`. -/
private theorem false_of_square_and_cd_path {V : Type*} {G : SimpleGraph V} (hG : InF5 G)
    {A B C D F : Set V} (hcube : IsCube G A B C D)
    (hF : F ⊆ (A ∪ B ∪ C ∪ D)ᶜ)
    (hFnoA : ∀ u ∈ A, ∀ f ∈ F, ¬ G.Adj u f) (hFnoB : ∀ u ∈ B, ∀ f ∈ F, ¬ G.Adj u f)
    {a₁ b₁ b₂ a₂ c d : V} (hsq : IsSquare G A B a₁ b₁ b₂ a₂)
    (hcC : c ∈ C) (hdD : d ∈ D) (hcd : ¬ G.Adj c d)
    {P : List V} (hP : IsPathFrom G P c d) (hPcase : ∀ z ∈ P, z = c ∨ z = d ∨ z ∈ F) :
    False := by
  obtain ⟨⟨⟨-, -, dAD, dBC, -, dCD⟩, -⟩, ⟨cAC, cBD, aAD, aBC⟩, -, -⟩ := hcube
  obtain ⟨-, ha₁A, ha₂A, hb₁B, hb₂B⟩ := id hsq
  obtain ⟨e01, e12, e23, e30, n02, n13, ne01, ne02, -, -, ne13, ne23⟩ := square_adj hsq
  have hcd' : c ≠ d := fun he => Set.disjoint_left.mp dCD hcC (he ▸ hdD)
  have hcrossA : ∀ u ∈ A, G.Adj u c → ∀ v ∈ P, (G.Adj u v ↔ v = c) := by
    intro u huA huc v hv
    rcases hPcase v hv with rfl | rfl | hvF
    · exact ⟨fun _ => rfl, fun _ => huc⟩
    · exact ⟨fun hadj => absurd hadj (aAD huA hdD), fun he => absurd he hcd'.symm⟩
    · exact ⟨fun hadj => absurd hadj (hFnoA u huA v hvF),
        fun he => absurd (he ▸ Or.inl (Or.inr hcC)) (hF hvF)⟩
  have hcrossB : ∀ u ∈ B, G.Adj u d → ∀ v ∈ P, (G.Adj u v ↔ v = d) := by
    intro u huB hud v hv
    rcases hPcase v hv with rfl | rfl | hvF
    · exact ⟨fun hadj => absurd hadj (aBC huB hcC), fun he => absurd he hcd'⟩
    · exact ⟨fun _ => rfl, fun _ => hud⟩
    · exact ⟨fun hadj => absurd hadj (hFnoB u huB v hvF),
        fun he => absurd (he ▸ Or.inr hdD) (hF hvF)⟩
  have hcrossPair : ∀ a b, a ∈ A → b ∈ B → a ≠ b →
      ∀ u ∈ [a, b], ∀ v ∈ P, (G.Adj u v ↔ (u = a ∧ v = c) ∨ (u = b ∧ v = d)) := by
    intro a b haA hbB hab u hu v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · rw [hcrossA u haA (cAC haA hcC) v hv]
      exact ⟨fun h => Or.inl ⟨rfl, h⟩, by rintro (⟨-, h⟩ | ⟨h, -⟩); exacts [h, absurd h hab]⟩
    · rw [hcrossB u hbB (cBD hbB hdD) v hv]
      exact ⟨fun h => Or.inr ⟨rfl, h⟩, by rintro (⟨h, -⟩ | ⟨-, h⟩); exacts [absurd h hab.symm, h]⟩
  have hprism : FormPrism G ![a₁, a₂, c] ![b₁, b₂, d] [a₁, b₁] [a₂, b₂] P := by
    refine formPrism_of_data (G := G) e30.symm (cAC ha₁A hcC) (cAC ha₂A hcC)
      e12 (cBD hb₁B hdD) (cBD hb₂B hdD) ne01 ne02
      (fun he => Set.disjoint_left.mp dAD ha₁A (he ▸ hdD)) ne13.symm ne23.symm
      (fun he => Set.disjoint_left.mp dAD ha₂A (he ▸ hdD))
      (fun he => Set.disjoint_left.mp dBC hb₁B (he ▸ hcC))
      (fun he => Set.disjoint_left.mp dBC hb₂B (he ▸ hcC)) hcd'
      ⟨isPathList_pair e01, rfl, rfl⟩ ⟨isPathList_pair e23.symm, rfl, rfl⟩ hP
      ?_ (hcrossPair a₁ b₁ ha₁A hb₁B ne01) (hcrossPair a₂ b₂ ha₂A hb₂B ne23.symm)
    intro u hu v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact ⟨fun _ => Or.inl ⟨rfl, rfl⟩, fun _ => e30.symm⟩
    · exact ⟨fun hadj => absurd hadj n02,
        by rintro (⟨-, h⟩ | ⟨h, -⟩); exacts [absurd h ne23, absurd h ne01]⟩
    · exact ⟨fun hadj => absurd hadj n13,
        by rintro (⟨h, -⟩ | ⟨-, h⟩); exacts [absurd h ne01.symm, absurd h ne23.symm]⟩
    · exact ⟨fun _ => Or.inr ⟨rfl, rfl⟩, fun _ => e12⟩
  have hlong : 1 < pathLength P := by
    by_contra hcon
    push Not at hcon
    interval_cases h : pathLength P
    · have hlen : P.length = 1 := by
        have := length_eq_pathLength_add_one hP.1
        omega
      obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp hlen
      rw [hz] at hP
      have hc' : z = c := by simpa using hP.2.1
      have hd' : z = d := by simpa using hP.2.2
      exact hcd' (hc'.symm.trans hd')
    · exact hcd (isPathFrom_ends_adj_of_length_one hP h)
  exact hG.2.1 ⟨![a₁, a₂, c], ![b₁, b₂, d], [a₁, b₁], [a₂, b₂], P, hprism, Or.inr (Or.inr hlong)⟩

/-- Let `(A, B, C, D)` be a cube in a graph in `F₅`, and let `F` be a connected set outside the cube
whose set `X` of attachments lies in `C ∪ D`. Then `X ∩ C` is complete to `X ∩ D`. -/
theorem complete_attachments_of_subset_cd {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : InF5 G)
    (A B C D : Set V) (hcube : IsCube G A B C D)
    (F : Set V) (hF : F ⊆ (A ∪ B ∪ C ∪ D)ᶜ) (hFconn : ConnectedSet G F)
    (X : Set V) (hX : X = attachments G F (A ∪ B ∪ C ∪ D))
    (hXCD : X ⊆ C ∪ D) :
    G.IsCompleteBetween (X ∩ C) (X ∩ D) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨⟨⟨-, dAC, dAD, dBC, dBD, -⟩, -⟩, -, sAB, -⟩ := id hcube
  -- No vertex of `F` has a neighbour in `A ∪ B`, since every attachment lies in `C ∪ D`.
  have hFnoA : ∀ u ∈ A, ∀ f ∈ F, ¬ G.Adj u f := by
    intro u hu f hf hadj
    have : u ∈ X := hX.symm ▸ ⟨Or.inl (Or.inl (Or.inl hu)), f, hf, hadj⟩
    rcases hXCD this with h | h
    · exact Set.disjoint_left.mp dAC hu h
    · exact Set.disjoint_left.mp dAD hu h
  have hFnoB : ∀ u ∈ B, ∀ f ∈ F, ¬ G.Adj u f := by
    intro u hu f hf hadj
    have : u ∈ X := hX.symm ▸ ⟨Or.inl (Or.inl (Or.inr hu)), f, hf, hadj⟩
    rcases hXCD this with h | h
    · exact Set.disjoint_left.mp dBC hu h
    · exact Set.disjoint_left.mp dBD hu h
  -- Suppose `c ∈ X ∩ C` and `d ∈ X ∩ D` are nonadjacent, and join them through `F`.
  rintro c ⟨hcX, hcC⟩ d ⟨hdX, hdD⟩
  by_contra hcd
  rw [hX] at hcX hdX
  obtain ⟨-, fc, hfcF, hcfc⟩ := hcX
  obtain ⟨-, fd, hfdF, hdfd⟩ := hdX
  have hconn1 : ConnectedSet G (F ∪ {c}) :=
    connectedSet_union_singleton hFconn ⟨fc, hfcF, hcfc⟩
  have hconn2 : ConnectedSet G ((F ∪ {c}) ∪ {d}) :=
    connectedSet_union_singleton hconn1 ⟨fd, Or.inl hfdF, hdfd⟩
  obtain ⟨P, hP, hPmem⟩ := exists_isPathFrom_of_connected hconn2
    (Or.inl (Or.inr rfl) : c ∈ (F ∪ {c}) ∪ {d}) (Or.inr rfl : d ∈ (F ∪ {c}) ∪ {d})
  have hPcase : ∀ z ∈ P, z = c ∨ z = d ∨ z ∈ F := by
    intro z hz
    rcases hPmem z hz with (h | h) | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Set.mem_singleton_iff.mp h)
    · exact Or.inr (Or.inl (Set.mem_singleton_iff.mp h))
  -- Pick any square in `(A, B)` to complete a long prism with `P`.
  obtain ⟨⟨⟨x, hxA, y, hyA, hxy⟩, -⟩, hsq1, -⟩ := sAB
  obtain ⟨a₁, b₁, b₂, a₂, hsq, -, -⟩ :=
    hsq1 {x} (A \ {x}) (by
        ext u
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff]
        constructor
        · rintro (rfl | ⟨hu, -⟩)
          · exact hxA
          · exact hu
        · intro hu
          by_cases h : u = x
          · exact Or.inl h
          · exact Or.inr ⟨hu, h⟩)
      (by rw [Set.disjoint_left]; rintro u rfl hu; exact hu.2 rfl)
      ⟨x, rfl⟩ ⟨y, hyA, hxy.symm⟩
  exact false_of_square_and_cd_path hG hcube hF hFnoA hFnoB hsq hcC hdD hcd hP hPcase

end PaperLib.PerfectGraph
