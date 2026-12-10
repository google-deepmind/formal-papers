/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.VertexClassification.LeftEndRightDiagonal
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.VertexOntoTriangle
import Mathlib.Tactic.TypeStar

/-!
# No vertex sees one end of each kind

Take a banister `a₀-R₀-b₀` with interior in a connected set `F`, and a step. No vertex outside the
strip and `F`, with a neighbour in `F`, can see `a₀` and `b₁` while missing `b₀` and `b₂`. Such a
vertex would give an even prism or an appearance of `K₄`.

## Main results

* `false_of_mixed_step_neighbour`: no such vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Given a path `P` from `q` to `b₀` with interior in `F` and a neighbour of `q` on `R₂`, `q` can
be linked onto the right triangle `{b₀, b₁, b₂}`. -/
private theorem linked_onto_right_triangle_of_second_rung_nbr {G : SimpleGraph V}
    {A C B F : Set V} (hFout : ∀ v ∈ F, v ∉ A ∪ B ∪ C)
    (hFanti : G.IsAntiCompleteBetween F (A ∪ B ∪ C))
    {a₀ b₀ : V} {R₀ : List V} (hban : IsBanister G A C B a₀ R₀ b₀)
    {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V} (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    {q : V} (hqb₀ : q ≠ b₀) (hb₁q : G.Adj b₁ q) (hb₀q : ¬ G.Adj b₀ q)
    {P : List V} (hP : IsPathFrom G P q b₀) (hPint : ∀ w ∈ interior P, w ∈ F)
    {y₂ : V} (hy₂R₂ : y₂ ∈ R₂) (hqy₂ : G.Adj q y₂) :
    VertexCanBeLinkedOntoTriangle G q b₀ b₁ b₂ := by
  classical
  obtain ⟨hR₁, hR₂, hRdisj, hRcross⟩ := hstep
  have ha₁A : a₁ ∈ A := hR₁.left_mem
  have hb₁B : b₁ ∈ B := hR₁.right_mem
  have hb₂B : b₂ ∈ B := hR₂.right_mem
  have hb₁R₁ : b₁ ∈ R₁ := (isPathFrom_ends_mem hR₁.isPathFrom).2
  have hb₂R₂ : b₂ ∈ R₂ := (isPathFrom_ends_mem hR₂.isPathFrom).2
  have hR₂S : ∀ x ∈ R₂, x ∈ A ∪ B ∪ C := fun x hx => forall_mem_rung_mem_strip hR₂ x hx
  have ha₁b₁ : a₁ ≠ b₁ := fun he =>
    hban.isLeftStar.anticomplete b₁ (Or.inl hb₁B) (he ▸ hban.isLeftStar.complete a₁ ha₁A)
  have hP3 : 3 ≤ P.length := three_le_length_of_not_adj hP hqb₀ (fun h => hb₀q h.symm)
  have hP0 : IsPathFrom G (P.drop 1) (P[1]'(by omega)) b₀ := by
    refine ⟨isPathList_drop hP.1 (by omega), ?_, ?_⟩
    · rw [List.head?_drop, List.getElem?_eq_getElem (by omega)]
    · rw [List.getLast?_drop, ite_eq_right (by omega)]
      exact hP.2.2
  have hPzero : P[0]'(by omega) = q := getElem_zero_of_head? hP.2.1 (by omega)
  have hqP0 : q ∉ P.drop 1 := by
    intro hmem
    obtain ⟨i, hi, hieq⟩ := List.mem_iff_getElem.mp hmem
    have hiP : 1 + i < P.length := by rw [List.length_drop] at hi; omega
    have hget : (P.drop 1)[i]'hi = P[1 + i]'hiP := List.getElem_drop
    have heq : P[1 + i]'hiP = P[0]'(by omega) := by rw [← hget, hieq, hPzero]
    exact path_ne_of_ne_index hP.1 hiP (by omega) (by omega) heq
  have hP0sub : ∀ x ∈ P.drop 1, x ∈ F ∪ {b₀} := by
    intro x hx
    by_cases hxb : x = b₀
    · exact Or.inr hxb
    · exact Or.inl (hPint x ((mem_interior_iff_of_pathFrom hP).mpr
        ⟨List.mem_of_mem_drop hx, fun he => hqP0 (he ▸ hx), hxb⟩))
  have hqP0nbr : ∃ x ∈ P.drop 1, G.Adj q x := by
    refine ⟨P[1]'(by omega), mem_of_head?_eq_some hP0.2.1, ?_⟩
    rw [← hPzero]
    exact path_adj_succ hP.1 (by omega)
  obtain ⟨i₂, hi₂, hi₂y⟩ := List.mem_iff_getElem.mp hy₂R₂
  have hP2 : IsPathFrom G (R₂.drop i₂) (R₂[i₂]'hi₂) b₂ := by
    refine ⟨isPathList_drop hR₂.isPathFrom.1 hi₂, ?_, ?_⟩
    · rw [List.head?_drop, List.getElem?_eq_getElem hi₂]
    · rw [List.getLast?_drop, ite_eq_right (by omega)]
      exact hR₂.isPathFrom.2.2
  have hP2sub : ∀ x ∈ R₂.drop i₂, x ∈ R₂ := fun x hx => List.mem_of_mem_drop hx
  have hqP2nbr : ∃ x ∈ R₂.drop i₂, G.Adj q x :=
    ⟨R₂[i₂]'hi₂, mem_of_head?_eq_some hP2.2.1, hi₂y ▸ hqy₂⟩
  have hb₀b₁ : G.Adj b₀ b₁ := hban.isRightStar.complete b₁ hb₁B
  have hb₀b₂ : G.Adj b₀ b₂ := hban.isRightStar.complete b₂ hb₂B
  have hb₁b₂ : G.Adj b₁ b₂ := (hRcross b₁ hb₁R₁ b₂ hb₂R₂).mpr (Or.inr ⟨rfl, rfl⟩)
  refine ⟨P.drop 1, [b₁], R₂.drop i₂,
    ⟨hP0.1, isPathList_singleton G b₁, hP2.1⟩, ⟨?_, ?_, ?_⟩,
    ⟨Or.inr hP0.2.2, Or.inl rfl, Or.inr hP2.2.2⟩, ⟨?_, ?_, ?_⟩,
    ⟨hqP0nbr, ⟨b₁, List.mem_singleton_self b₁, hb₁q.symm⟩, hqP2nbr⟩⟩
  · intro x hx hx'
    rw [List.mem_singleton] at hx'
    subst x
    rcases hP0sub b₁ hx with h | h
    · exact hFout b₁ h (Or.inl (Or.inr hb₁B))
    · exact hban.isRightStar.notMem (h ▸ Or.inl (Or.inr hb₁B))
  · intro x hx hx'
    have hxS := hR₂S x (hP2sub x hx')
    rcases hP0sub x hx with h | h
    · exact hFout x h hxS
    · exact hban.isRightStar.notMem (h ▸ hxS)
  · intro x hx hx'
    rw [List.mem_singleton] at hx
    subst x
    exact hRdisj b₁ hb₁R₁ (hP2sub b₁ hx')
  · intro x hx y hy
    rw [List.mem_singleton] at hy
    subst y
    constructor
    · intro hadj
      rcases hP0sub x hx with h | h
      · exact absurd hadj (hFanti h (Or.inl (Or.inr hb₁B)))
      · exact ⟨h, rfl⟩
    · rintro ⟨rfl, -⟩
      exact hb₀b₁
  · intro x hx y hy
    have hyR₂ := hP2sub y hy
    constructor
    · intro hadj
      rcases hP0sub x hx with h | h
      · exact absurd hadj (hFanti h (hR₂S y hyR₂))
      · subst x
        refine ⟨rfl, ?_⟩
        rcases hR₂S y hyR₂ with (hyA | hyB) | hyC
        · exact absurd hadj (hban.isRightStar.anticomplete y (Or.inl hyA))
        · exact hR₂.eq_right y hyR₂ hyB
        · exact absurd hadj (hban.isRightStar.anticomplete y (Or.inr hyC))
    · rintro ⟨rfl, rfl⟩
      exact hb₀b₂
  · intro x hx y hy
    rw [List.mem_singleton] at hx
    subst x
    have hyR₂ := hP2sub y hy
    constructor
    · intro hadj
      rcases (hRcross b₁ hb₁R₁ y hyR₂).mp hadj with h | h
      · exact absurd h.1.symm ha₁b₁
      · exact ⟨rfl, h.2⟩
    · rintro ⟨-, rfl⟩
      exact hb₁b₂

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with no appearance of `K₄` and no even prism. Let `a₀-R₀-b₀` be a banister with
interior in a connected set `F` anticomplete to the strip, and let `a₁-R₁-b₁`, `a₂-R₂-b₂` be a step.
Then no vertex `q` outside the strip and `F`, with a neighbour in `F`, is adjacent to `a₀` and `b₁`
and not adjacent to `b₀` and `b₂`. -/
theorem false_of_mixed_step_neighbour [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (P₁ P₂ P₃ : List V), IsEvenPrism G a b P₁ P₂ P₃)
    (A C B F : Set V)
    (hFout : ∀ v ∈ F, v ∉ A ∪ B ∪ C)
    (hFconn : ConnectedSet G F)
    (hFanti : G.IsAntiCompleteBetween F (A ∪ B ∪ C))
    (a₀ b₀ : V) (R₀ : List V) (hban : IsBanister G A C B a₀ R₀ b₀)
    (hR₀F : ∀ w ∈ interior R₀, w ∈ F)
    (hb₀Fnbr : ∃ f ∈ F, G.Adj b₀ f)
    (a₁ b₁ a₂ b₂ : V) (R₁ R₂ : List V) (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (q : V) (hqS : q ∉ A ∪ B ∪ C) (hqF : q ∉ F)
    (hqFnbr : ∃ f ∈ F, G.Adj q f)
    (ha₀q : G.Adj a₀ q) (hb₁q : G.Adj b₁ q)
    (hb₀q : ¬ G.Adj b₀ q) (hb₂q : ¬ G.Adj b₂ q) :
    False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hR₁, hR₂, -, -⟩ := id hstep
  have ha₁b₁ : a₁ ≠ b₁ := fun he =>
    hban.isLeftStar.anticomplete b₁ (Or.inl hR₁.right_mem)
      (he ▸ hban.isLeftStar.complete a₁ hR₁.left_mem)
  have hqb₀ : q ≠ b₀ := fun he =>
    hb₂q (he ▸ (hban.isRightStar.complete b₂ hR₂.right_mem).symm)
  have hqR₀ : q ∉ R₀ := by
    intro hq
    by_cases ha : q = a₀
    · exact ha₀q.ne.symm ha
    by_cases hb : q = b₀
    · exact hqb₀ hb
    exact hqF (hR₀F q ((mem_interior_iff_of_pathFrom hban.isPathFrom).mpr ⟨hq, ha, hb⟩))
  have hqstairs : q ∉ staircaseVertices A C B R₀ := by
    rintro (hq | hq)
    · exact hqR₀ hq
    · exact hqS hq
  obtain ⟨y₂, hy₂R₂, hqy₂⟩ :=
    exists_neighbour_on_second_rung G hG hK4 hprism A C B a₀ b₀ R₀ hban q
      hqstairs ha₀q.symm a₁ b₁ a₂ b₂ R₁ R₂ hstep b₁
      (isPathFrom_ends_mem hR₁.isPathFrom).2 ha₁b₁.symm hb₁q.symm
  have hb₀F : b₀ ∉ F :=
    not_mem_of_adj_strip hFanti (Or.inl (Or.inr hR₁.right_mem))
      (hban.isRightStar.complete b₁ hR₁.right_mem)
  obtain ⟨P, hP, hPint⟩ := exists_path_interior_in hFconn hqFnbr hb₀Fnbr
  have hlink := linked_onto_right_triangle_of_second_rung_nbr hFout hFanti hban hstep
    hqb₀ hb₁q hb₀q hP hPint hy₂R₂ hqy₂
  rcases adj_two_of_linked_onto_triangle G hG q b₀ b₁ b₂ hlink with h | h | h
  · exact hb₀q h.1.symm
  · exact hb₀q h.1.symm
  · exact hb₂q h.2.symm

end PaperLib.PerfectGraph
