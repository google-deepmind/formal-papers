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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.AttachmentSides
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.MaximalCube
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.FourSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.NotLoose
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.TypeStar

/-!
# No component and anticomponent on the side `A ∪ B`

Let `(A, B, C, D)` be a maximal cube in a graph `G` in `F₅`, where `G` admits no balanced skew
partition. Let `F` be the set of minor vertices and `Y` the set of major vertices outside the cube.
This file shows that no component of `F` has all its attachments in `A ∪ B` while some anticomponent
of `Y` is complete to `A ∪ B`. Such a pair would give a skew partition into four sets that is
balanced, which is impossible.

## Main results

* `false_of_component_and_anticomponent_ab`: no such pair

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-! ### What a square gives -/

/-- In a square `a₁-b₁-b₂-a₂-a₁`, the vertices `a₁` and `b₂` are not adjacent. -/
theorem not_adj_of_isSquare {G : SimpleGraph V} {A B : Set V} {a₁ b₁ b₂ a₂ : V}
    (h : IsSquare G A B a₁ b₁ b₂ a₂) : ¬ G.Adj a₁ b₂ := by
  obtain ⟨hhole, -, -, -, -⟩ := h
  simpa using hhole.adj_iff (i := 0) (j := 2) (by simp) (by simp)

/-- In a square `a₁-b₁-b₂-a₂-a₁`, the vertices `a₁` and `b₁` are adjacent. -/
theorem adj_of_isSquare {G : SimpleGraph V} {A B : Set V} {a₁ b₁ b₂ a₂ : V}
    (h : IsSquare G A B a₁ b₁ b₂ a₂) : G.Adj a₁ b₁ := by
  obtain ⟨hhole, -, -, -, -⟩ := h
  have h2 := hhole.adj_iff (i := 0) (j := 1) (by simp) (by simp)
  simpa using h2.mpr (Or.inl (by simp))

/-- A square-connected pair contains a non-adjacent cross pair. -/
private theorem exists_nonadj_of_squareConnected {G : SimpleGraph V} {A B : Set V}
    (h : SquareConnected G A B) : ∃ a ∈ A, ∃ b ∈ B, ¬ G.Adj a b := by
  obtain ⟨⟨hAnt, -⟩, h1, -⟩ := h
  obtain ⟨a₀, ha₀⟩ := hAnt.nonempty
  obtain ⟨a', ha', hne⟩ := hAnt.exists_ne a₀
  obtain ⟨a₁, b₁, b₂, a₂, hsq, -, -⟩ :=
    h1 {a₀} (A \ {a₀}) (Set.union_sdiff_cancel (Set.singleton_subset_iff.mpr ha₀))
      (Set.disjoint_left.mpr fun _ hx hy => hy.2 hx) ⟨a₀, rfl⟩ ⟨a', ha', hne⟩
  obtain ⟨-, ha₁, -, -, hb₂⟩ := id hsq
  exact ⟨a₁, ha₁, b₂, hb₂, not_adj_of_isSquare hsq⟩

/-- If `(C, D)` is antisquare-connected, then some `c ∈ C` and `d ∈ D` are not adjacent. They are
the two ends of an edge of an antisquare. -/
theorem exists_nonadj_of_antisquareConnected {G : SimpleGraph V} {C D : Set V}
    (h : AntisquareConnected G C D) : ∃ c ∈ C, ∃ d ∈ D, ¬ G.Adj c d := by
  obtain ⟨⟨hCnt, -⟩, h1, -⟩ := h
  obtain ⟨c₀, hc₀⟩ := hCnt.nonempty
  obtain ⟨c', hc', hne⟩ := hCnt.exists_ne c₀
  obtain ⟨a₁, b₁, b₂, a₂, hsq, -, -⟩ :=
    h1 {c₀} (C \ {c₀}) (Set.union_sdiff_cancel (Set.singleton_subset_iff.mpr hc₀))
      (Set.disjoint_left.mpr fun _ hx hy => hy.2 hx) ⟨c₀, rfl⟩ ⟨c', hc', hne⟩
  obtain ⟨-, ha₁, -, hb₁, -⟩ := id hsq
  exact ⟨a₁, ha₁, b₁, hb₁, (adj_of_isSquare hsq).2⟩

/-! ### No vertex is both minor and major -/

/-- No vertex is both minor and major for a cube. -/
theorem not_minor_major {G : SimpleGraph V} {A B C D : Set V} (hcube : IsCube G A B C D)
    {v : V} (hmin : MinorForCube G A B C D v) (hmaj : MajorForCube G A B C D v) : False := by
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, ⟨c₀, hc₀⟩, ⟨d₀, hd₀⟩⟩,
    ⟨-, -, -, -⟩, hsqAB, hsqCD⟩ := hcube
  obtain ⟨-, hminsub, hmincomp⟩ := hmin
  obtain ⟨-, hmajsup, -⟩ := hmaj
  have naCD : a₀ ∉ C ∪ D := fun h => h.elim (Set.disjoint_left.mp dAC ha₀)
    (Set.disjoint_left.mp dAD ha₀)
  have naBD : a₀ ∉ B ∪ D := fun h => h.elim (Set.disjoint_left.mp dAB ha₀)
    (Set.disjoint_left.mp dAD ha₀)
  have nbCD : b₀ ∉ C ∪ D := fun h => h.elim (Set.disjoint_left.mp dBC hb₀)
    (Set.disjoint_left.mp dBD hb₀)
  have nbAC : b₀ ∉ A ∪ C := fun h => h.elim (fun hh => Set.disjoint_left.mp dAB hh hb₀)
    (Set.disjoint_left.mp dBC hb₀)
  have ncAB : c₀ ∉ A ∪ B := fun h => h.elim (fun hh => Set.disjoint_left.mp dAC hh hc₀)
    (fun hh => Set.disjoint_left.mp dBC hh hc₀)
  have ncBD : c₀ ∉ B ∪ D := fun h => h.elim (fun hh => Set.disjoint_left.mp dBC hh hc₀)
    (fun hh => Set.disjoint_left.mp dCD hc₀ hh)
  have ndAB : d₀ ∉ A ∪ B := fun h => h.elim (fun hh => Set.disjoint_left.mp dAD hh hd₀)
    (fun hh => Set.disjoint_left.mp dBD hh hd₀)
  have ndAC : d₀ ∉ A ∪ C := fun h => h.elim (fun hh => Set.disjoint_left.mp dAD hh hd₀)
    (fun hh => Set.disjoint_left.mp dCD hh hd₀)
  have hnotAB : ¬ G.IsCompleteBetween A B := by
    obtain ⟨a, ha, b, hb, hnadj⟩ := exists_nonadj_of_squareConnected hsqAB
    exact fun hc => hnadj (hc ha hb)
  have hnotCD : ¬ G.IsCompleteBetween C D := by
    obtain ⟨c, hc, d, hd, hnadj⟩ := exists_nonadj_of_antisquareConnected hsqCD
    exact fun hcp => hnadj (hcp hc hd)
  rcases hmajsup with hsup | hsup | hsup | hsup
  · rcases hminsub with hsub | hsub | hsub | hsub
    · exact hnotAB fun x hx y hy =>
        hmincomp ⟨hsup (Or.inl hx), Or.inl hx⟩ ⟨hsup (Or.inr hy), Or.inl hy⟩
    · exact nbCD (hsub (hsup (Or.inr hb₀)))
    · exact nbAC (hsub (hsup (Or.inr hb₀)))
    · exact naBD (hsub (hsup (Or.inl ha₀)))
  · rcases hminsub with hsub | hsub | hsub | hsub
    · exact ncAB (hsub (hsup (Or.inl hc₀)))
    · exact hnotCD fun x hx y hy =>
        hmincomp ⟨hsup (Or.inl hx), Or.inr hx⟩ ⟨hsup (Or.inr hy), Or.inr hy⟩
    · exact ndAC (hsub (hsup (Or.inr hd₀)))
    · exact ncBD (hsub (hsup (Or.inl hc₀)))
  · rcases hminsub with hsub | hsub | hsub | hsub
    · exact ndAB (hsub (hsup (Or.inr hd₀)))
    · exact naCD (hsub (hsup (Or.inl ha₀)))
    · exact ndAC (hsub (hsup (Or.inr hd₀)))
    · exact naBD (hsub (hsup (Or.inl ha₀)))
  · rcases hminsub with hsub | hsub | hsub | hsub
    · exact ncAB (hsub (hsup (Or.inr hc₀)))
    · exact nbCD (hsub (hsup (Or.inl hb₀)))
    · exact nbAC (hsub (hsup (Or.inl hb₀)))
    · exact ncBD (hsub (hsup (Or.inr hc₀)))

/-! ### No component and anticomponent on `A ∪ B` -/

/-- Let `(A, B, C, D)` be a maximal cube in a graph `G` in `F₅`, where `G` admits no balanced skew
partition. Let `F` be the set of minor vertices and `Y` the set of major vertices outside the cube.
Then there are not both a nonempty component of `F` whose attachments lie in `A ∪ B` and a nonempty
anticomponent of `Y` complete to `A ∪ B`. -/
theorem false_of_component_and_anticomponent_ab [Finite V] {G : SimpleGraph V} {A B C D F Y : Set V}
    (hG : InF5 G) (hno : ¬ AdmitsBalancedSkewPartition G)
    (hcube : MaximalCube G A B C D)
    (hFdef : F = {v : V | MinorForCube G A B C D v})
    (hYdef : Y = {v : V | MajorForCube G A B C D v})
    (F₁ : Set V) (hF₁ : IsComponent G F F₁) (hF₁ne : F₁.Nonempty)
    (hF₁att : ∀ w ∈ attachments G F₁ (A ∪ B ∪ C ∪ D), w ∈ A ∪ B)
    (Y₁ : Set V) (hY₁ : IsAnticomponent G Y Y₁) (hY₁ne : Y₁.Nonempty)
    (hcomp : G.IsCompleteBetween Y₁ (A ∪ B)) :
    False := by
  classical
  obtain ⟨⟨⟨hBerge, -⟩, -⟩, -⟩ := id hG
  obtain ⟨⟨⟨-, dAC, dAD, dBC, dBD, -⟩, ⟨a', ha'⟩, -, ⟨c', hc'⟩, -⟩, -, hsqAB, -⟩ := hcube.1
  let M : Set V := C ∪ D ∪ (F \ F₁)
  let Xs : Set V := {v : V | v ∉ M ∪ F₁ ∧ VertexComplete G v Y₁}
  have hFmin : ∀ v ∈ F, MinorForCube G A B C D v := by intro v hv; rw [hFdef] at hv; exact hv
  have hYmaj : ∀ v ∈ Y, MajorForCube G A B C D v := by intro v hv; rw [hYdef] at hv; exact hv
  have hFK : ∀ v ∈ F, v ∉ A ∪ B ∪ C ∪ D := fun v hv => (hFmin v hv).1
  have hYK : ∀ v ∈ Y, v ∉ A ∪ B ∪ C ∪ D := fun v hv => (hYmaj v hv).1
  have hFYd : ∀ v, v ∈ F → v ∈ Y → False :=
    fun v hvF hvY => not_minor_major hcube.1 (hFmin v hvF) (hYmaj v hvY)
  have hF₁F : F₁ ⊆ F := hF₁.1
  have hY₁Y : Y₁ ⊆ Y := hY₁.1
  have hABX : ∀ v ∈ A ∪ B, v ∈ Xs := by
    intro v hv
    have hvF : v ∉ F := fun hc => hFK v hc (Or.inl (Or.inl hv))
    refine ⟨?_, fun y hy => (hcomp hy hv).symm⟩
    rintro (((hvC | hvD) | hvFd) | hvF₁)
    · exact hv.elim (fun h => Set.disjoint_left.mp dAC h hvC)
        (fun h => Set.disjoint_left.mp dBC h hvC)
    · exact hv.elim (fun h => Set.disjoint_left.mp dAD h hvD)
        (fun h => Set.disjoint_left.mp dBD h hvD)
    · exact hvF hvFd.1
    · exact hvF (hF₁F hvF₁)
  have hF₁M : G.IsAntiCompleteBetween F₁ M := by
    rintro f hf m ((hmC | hmD) | hmF) hadj
    · rcases hF₁att _ ⟨Or.inl (Or.inr hmC), f, hf, hadj.symm⟩ with h | h
      exacts [Set.disjoint_left.mp dAC h hmC, Set.disjoint_left.mp dBC h hmC]
    · rcases hF₁att _ ⟨Or.inr hmD, f, hf, hadj.symm⟩ with h | h
      exacts [Set.disjoint_left.mp dAD h hmD, Set.disjoint_left.mp dBD h hmD]
    · obtain ⟨P, hP, hmP⟩ := exists_isComponent_mem G F hmF.1
      exact anticomplete_of_isComponent G hP hF₁ (fun he => hmF.2 (he ▸ hmP)) hmP hf hadj.symm
  obtain ⟨a, ha, b, hb, hnadjab⟩ := exists_nonadj_of_squareConnected hsqAB
  have h142 := attachments_two_sides_and_complete_of_minor G hG A B C D hcube F₁
    (fun v hv => hFK v (hF₁F hv)) hF₁.2.1 (fun v hv => hFmin v (hF₁F hv))
    (attachments G F₁ (A ∪ B ∪ C ∪ D)) rfl
  have hloose : ∃ v ∈ Xs ∪ Y₁, VertexAnticomplete G v F₁ ∨ VertexAnticomplete G v M := by
    by_cases hA' : a ∈ attachments G F₁ (A ∪ B ∪ C ∪ D)
    · have hB' : b ∉ attachments G F₁ (A ∪ B ∪ C ∪ D) :=
        fun hc => hnadjab (h142.2 ⟨hA', Or.inl ha⟩ ⟨hc, Or.inl hb⟩)
      exact ⟨b, Or.inl (hABX b (Or.inr hb)),
        Or.inl fun f hf hadj => hB' ⟨Or.inl (Or.inl (Or.inr hb)), f, hf, hadj⟩⟩
    · exact ⟨a, Or.inl (hABX a (Or.inl ha)),
        Or.inl fun f hf hadj => hA' ⟨Or.inl (Or.inl (Or.inl ha)), f, hf, hadj⟩⟩
  refine hno (balancedSkewPartition_of_four_sets G hBerge Xs Y₁ F₁ M
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨a', hABX a' (Or.inl ha')⟩ hY₁ne hF₁ne ⟨c', Or.inl (Or.inl hc')⟩
    hF₁M (fun _ hv => hv.2) (Or.inl hloose))
  · refine Set.eq_univ_of_forall fun v => ?_
    by_cases hvK : v ∈ A ∪ B ∪ C ∪ D
    · rcases hvK with ((hvA | hvB) | hvC) | hvD
      · exact Or.inl (Or.inl (Or.inl (hABX v (Or.inl hvA))))
      · exact Or.inl (Or.inl (Or.inl (hABX v (Or.inr hvB))))
      · exact Or.inr (Or.inl (Or.inl hvC))
      · exact Or.inr (Or.inl (Or.inr hvD))
    · rcases minor_or_major G hG hcube hvK with h | h
      · have hvF : v ∈ F := by rw [hFdef]; exact h
        by_cases hvF₁ : v ∈ F₁
        · exact Or.inl (Or.inr hvF₁)
        · exact Or.inr (Or.inr ⟨hvF, hvF₁⟩)
      · have hvY : v ∈ Y := by rw [hYdef]; exact h
        by_cases hvY₁ : v ∈ Y₁
        · exact Or.inl (Or.inl (Or.inr hvY₁))
        · refine Or.inl (Or.inl (Or.inl ⟨?_, vertexComplete_of_notMem_anticomponent hY₁ hvY hvY₁⟩))
          rintro (((hvC | hvD) | hvFd) | hvF₁)
          · exact hYK v hvY (Or.inl (Or.inr hvC))
          · exact hYK v hvY (Or.inr hvD)
          · exact hFYd v hvFd.1 hvY
          · exact hFYd v (hF₁F hvF₁) hvY
  · exact Set.disjoint_left.mpr fun x hxX hxY => G.irrefl (hxX.2 x hxY)
  · exact Set.disjoint_left.mpr fun _ hxX hxF => hxX.1 (Or.inr hxF)
  · exact Set.disjoint_left.mpr fun _ hxX hxM => hxX.1 (Or.inl hxM)
  · exact Set.disjoint_left.mpr fun x hxY hxF => hFYd x (hF₁F hxF) (hY₁Y hxY)
  · exact Set.disjoint_left.mpr (by
      rintro x hxY ((hxC | hxD) | hxF)
      exacts [hYK x (hY₁Y hxY) (Or.inl (Or.inr hxC)), hYK x (hY₁Y hxY) (Or.inr hxD),
        hFYd x hxF.1 (hY₁Y hxY)])
  · exact Set.disjoint_left.mpr (by
      rintro x hxF ((hxC | hxD) | hxFd)
      exacts [hFK x (hF₁F hxF) (Or.inl (Or.inr hxC)), hFK x (hF₁F hxF) (Or.inr hxD), hxFd.2 hxF])

end PaperLib.PerfectGraph
