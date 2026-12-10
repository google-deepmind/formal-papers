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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleDiamond.Cube.ABPath.BothSidesFull
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleDiamond.Cube.ABPath.LeftSideNotFull
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleDiamond.Cube.MinorAttachments.PathConfiguration
import Mathlib.Tactic.TypeStar

/-!
# Attachments inside `A ∪ B` are complete across

Let `(A, B, C, D)` be a maximal cube in a graph in `F₅`, and let `F` be a connected set of minor
vertices outside it whose attachments `X` lie in `A ∪ B`. This file shows that `X ∩ A` is complete
to `X ∩ B`. Suppose not, and take a shortest path `a-f₁-⋯-f_k-b` with `a ∈ A` and `b ∈ B`
nonadjacent and all `fᵢ` in `F`. Let `A₀` be the set of vertices of `A` that are adjacent to `f₁`
and have a nonneighbour in `B` adjacent to `f_k`, and define `B₀` in the same way. No vertex of the
path has a neighbour in `C ∪ D`. The case `A₀ = A` and `B₀ = B` and the case `A₀ ≠ A` are ruled out
in the files on the shortest path, and the case `B₀ ≠ B` follows by symmetry.

## Main results

* `complete_attachments_of_subset_ab`: `X ∩ A` is complete to `X ∩ B`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- A minimal path whose endpoints satisfy both fullness conditions leads to a contradiction. -/
private theorem both_full_false {V : Type*} [Finite V]
    {G : SimpleGraph V} {A B C D F : Set V} (hG : InF5 G)
    (hcube : MaximalCube G A B C D) {f : List V} {a b : V}
    (hcfg : ABPathConfig G A B C D F f a b)
    (hleft : ∀ a' ∈ A, G.Adj a' (f[0]'(by have := hcfg.len; omega)) ∧
      ∃ b' ∈ B, ¬ G.Adj a' b' ∧
        G.Adj b' (f[f.length - 1]'(by have := hcfg.len; omega)))
    (hright : ∀ b' ∈ B, G.Adj b' (f[f.length - 1]'(by have := hcfg.len; omega)) ∧
      ∃ a' ∈ A, ¬ G.Adj a' b' ∧ G.Adj a' (f[0]'(by have := hcfg.len; omega)))
    (hCD : G.IsAntiCompleteBetween (C ∪ D) {z : V | z ∈ f}) : False := by
  classical
  have := Fintype.ofFinite V
  exact false_of_path_ends_complete_ab G hG A B C D hcube hcfg.path hcfg.len hcfg.outside
    (fun a' ha' _ => (hleft a' ha').1.symm)
    (fun b' hb' _ => (hright b' hb').1.symm)
    (no_B_before_last_of_right_full hcfg hright)
    (no_A_after_first_of_left_full hcfg hleft) hCD

/-- Let `(A, B, C, D)` be a maximal cube in a graph in `F₅`, and let `F` be a connected set of minor
vertices outside it. If the attachments `X` of `F` in the cube lie in `A ∪ B`, then `X ∩ A` is
complete to `X ∩ B`. -/
theorem complete_attachments_of_subset_ab {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : InF5 G)
    (A B C D : Set V) (hcube : MaximalCube G A B C D)
    (F : Set V) (hF : F ⊆ (A ∪ B ∪ C ∪ D)ᶜ) (hFconn : ConnectedSet G F)
    (hFminor : ∀ v ∈ F, MinorForCube G A B C D v)
    (X : Set V) (hX : X = attachments G F (A ∪ B ∪ C ∪ D))
    (hXAB : X ⊆ A ∪ B) :
    G.IsCompleteBetween (X ∩ A) (X ∩ B) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨⟨⟨dAB, -, -, -, -, -⟩, -, -, -, -⟩, -, -, -⟩ := hcube.1
  intro a₀ ha₀ b₀ hb₀
  by_contra ha₀b₀
  have ha₀att : a₀ ∈ attachments G F (A ∪ B ∪ C ∪ D) := by
    rw [← hX]
    exact ha₀.1
  have hb₀att : b₀ ∈ attachments G F (A ∪ B ∪ C ∪ D) := by
    rw [← hX]
    exact hb₀.1
  obtain ⟨-, x, hxF, ha₀x⟩ := ha₀att
  obtain ⟨-, y, hyF, hb₀y⟩ := hb₀att
  obtain ⟨f, a, b, hcfg⟩ := exists_minimal_ab_path G A B C D F dAB hF hFconn hFminor
    a₀ b₀ ha₀.2 hb₀.2 ha₀b₀ ⟨x, hxF, ha₀x⟩ ⟨y, hyF, hb₀y⟩
  have hCD : G.IsAntiCompleteBetween (C ∪ D) {z : V | z ∈ f} :=
    path_anticomplete_cd hcube.1 hcfg hX hXAB
  by_cases hleft : ∀ a' ∈ A,
      G.Adj a' (f[0]'(by have := hcfg.len; omega)) ∧
        ∃ b' ∈ B, ¬ G.Adj a' b' ∧
          G.Adj b' (f[f.length - 1]'(by have := hcfg.len; omega))
  · by_cases hright : ∀ b' ∈ B,
        G.Adj b' (f[f.length - 1]'(by have := hcfg.len; omega)) ∧
          ∃ a' ∈ A, ¬ G.Adj a' b' ∧
            G.Adj a' (f[0]'(by have := hcfg.len; omega))
    · exact both_full_false hG hcube hcfg hleft hright hCD
    · have hcfg' := ABPathConfig.swap_reverse hcfg
      have hCD' : G.IsAntiCompleteBetween (D ∪ C) {z : V | z ∈ f.reverse} := by
        intro z hz w hw
        exact hCD (hz.elim Or.inr Or.inl) (List.mem_reverse.mp hw)
      have hrevFirst :
          (f.reverse[0]'(by have := hcfg'.len; omega)) =
            f[f.length - 1]'(by have := hcfg.len; omega) := by
        simp only [List.getElem_reverse, Nat.sub_zero]
      have hrevLast :
          (f.reverse[f.reverse.length - 1]'(by have := hcfg'.len; omega)) =
            f[0]'(by have := hcfg.len; omega) := by
        simp only [List.getElem_reverse, List.length_reverse]
        congr 1
        have := hcfg.len
        omega
      have hnonfull : ∃ b' ∈ B,
          ¬ (G.Adj b' (f[f.length - 1]'(by have := hcfg.len; omega)) ∧
            ∃ a' ∈ A, ¬ G.Adj a' b' ∧
              G.Adj a' (f[0]'(by have := hcfg.len; omega))) := by
        simpa [not_forall] using hright
      have hnonfull' : ∃ b' ∈ B,
          ¬ (G.Adj b' (f.reverse[0]'(by have := hcfg'.len; omega)) ∧
            ∃ a' ∈ A, ¬ G.Adj b' a' ∧
              G.Adj a' (f.reverse[f.reverse.length - 1]'(by
                have := hcfg'.len
                omega))) := by
        obtain ⟨b', hb'B, hb'⟩ := hnonfull
        refine ⟨b', hb'B, ?_⟩
        rintro ⟨hb'first, a', ha'A, hb'a', ha'last⟩
        apply hb'
        refine ⟨?_, a', ha'A, ?_, ?_⟩
        · rwa [hrevFirst] at hb'first
        · exact fun ha'b' => hb'a' ha'b'.symm
        · rwa [hrevLast] at ha'last
      exact false_of_A_side_not_full G hG B A D C F
        (maximalCube_swap_pairs hcube) hcfg' hCD' hnonfull'
  · have hnonfull : ∃ a' ∈ A,
        ¬ (G.Adj a' (f[0]'(by have := hcfg.len; omega)) ∧
          ∃ b' ∈ B, ¬ G.Adj a' b' ∧
            G.Adj b' (f[f.length - 1]'(by have := hcfg.len; omega))) := by
      simpa [not_forall] using hleft
    exact false_of_A_side_not_full G hG A B C D F hcube hcfg hCD hnonfull

end PaperLib.PerfectGraph
