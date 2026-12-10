/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar

/-!
# A staircase gives a proper homogeneous pair

A staircase consists of a strip `(A, C, B)` and a banister path `a₀-R₀-b₀` attached to its ends.
Take a strongly maximal staircase and sort the vertices outside its strip into left-stars `A₀`,
right-stars `B₀`, `(A ∪ B)`-complete vertices `N`, and the components of the rest, split into those
with attachments to the strip `D` and those without `M`. This file shows that if these classes
partition the vertices, `N` is nonempty, the interior of the banister lies in `M`, and `C ∪ D` is
empty, then `(A, B)` is a proper homogeneous pair.

## Main results

* `isProperHomogeneousPair_of_staircase_classes`: the homogeneous pair

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- When `C` is empty, every rung of the strip is a single edge between its ends. -/
private theorem adj_of_isRungOfStrip_empty_C {V : Type*} {H : SimpleGraph V} {A C B : Set V}
    (hAB : Disjoint A B) (hCempty : C = ∅) {a' b' : V} {p : List V}
    (hr : IsRungOfStrip H A C B a' p b') : H.Adj a' b' := by
  obtain ⟨hp, ha', hb', -, -, hC'⟩ := hr
  have hlen2 : p.length ≤ 2 := by
    by_contra hcon
    push Not at hcon
    have hIL := length_interior p
    have hpos : 0 < (interior p).length := by omega
    have hmemC := hC' _ (List.getElem_mem hpos)
    rw [hCempty] at hmemC
    exact hmemC
  have hpos : 0 < p.length := path_length_pos hp.isPathList
  have hne1 : p.length ≠ 1 := by
    intro h1
    obtain ⟨x, hxe⟩ := List.length_eq_one_iff.mp h1
    subst hxe
    have h1' : x = a' := by simpa using hp.head?_eq
    have h2' : x = b' := by simpa using hp.getLast?_eq
    exact Set.disjoint_left.mp hAB ha' (h1' ▸ h2' ▸ hb')
  exact isPathFrom_ends_adj_of_length_one hp (by simp only [pathLength]; omega)

/-- In a step-connected strip, no vertex of `B` is complete to `A`. -/
private theorem not_vertexComplete_left_of_mem_right {V : Type*} {H : SimpleGraph V}
    {A C B : Set V} (hsc : StepConnected H A C B) {b : V} (hb : b ∈ B) :
    ¬ VertexComplete H b A := by
  intro hcomp
  have hnAB : ∀ x : V, x ∈ A → x ∈ B → False := fun x hx => Set.disjoint_left.mp hsc.disjoint.1 hx
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hs, hmem⟩ := hsc.exists_step b (Or.inl (Or.inr hb))
  obtain ⟨hr1, hr2, -, hadj⟩ := hs
  have ha₁mem : a₁ ∈ R₁ := mem_of_head?_eq_some hr1.isPathFrom.head?_eq
  have ha₂mem : a₂ ∈ R₂ := mem_of_head?_eq_some hr2.isPathFrom.head?_eq
  rcases hmem with h | h
  · rcases (hadj b h a₂ ha₂mem).mp (hcomp a₂ hr2.left_mem) with ⟨he, -⟩ | ⟨-, he⟩
    · exact hnAB b (he ▸ hr1.left_mem) hb
    · exact hnAB a₂ hr2.left_mem (he ▸ hr2.right_mem)
  · rcases (hadj a₁ ha₁mem b h).mp (hcomp a₁ hr1.left_mem).symm with ⟨-, he⟩ | ⟨he, -⟩
    · exact hnAB b (he ▸ hr2.left_mem) hb
    · exact hnAB a₁ hr1.left_mem (he ▸ hr1.right_mem)

/-- In a step-connected strip, no vertex of `A` is complete to `B`. -/
private theorem not_vertexComplete_right_of_mem_left {V : Type*} {H : SimpleGraph V}
    {A C B : Set V} (hsc : StepConnected H A C B) {a : V} (ha : a ∈ A) :
    ¬ VertexComplete H a B := by
  intro hcomp
  have hnAB : ∀ x : V, x ∈ A → x ∈ B → False := fun x hx => Set.disjoint_left.mp hsc.disjoint.1 hx
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hs, hmem⟩ := hsc.exists_step a (Or.inl (Or.inl ha))
  obtain ⟨hr1, hr2, -, hadj⟩ := hs
  have hb₁mem : b₁ ∈ R₁ := mem_of_getLast?_eq_some hr1.isPathFrom.getLast?_eq
  have hb₂mem : b₂ ∈ R₂ := mem_of_getLast?_eq_some hr2.isPathFrom.getLast?_eq
  rcases hmem with h | h
  · rcases (hadj a h b₂ hb₂mem).mp (hcomp b₂ hr2.right_mem) with ⟨-, he⟩ | ⟨he, -⟩
    · exact hnAB a₂ hr2.left_mem (he.symm ▸ hr2.right_mem)
    · exact hnAB a ha (he ▸ hr1.right_mem)
  · rcases (hadj b₁ hb₁mem a h).mp (hcomp b₁ hr1.right_mem).symm with ⟨he, -⟩ | ⟨-, he⟩
    · exact hnAB a₁ hr1.left_mem (he.symm ▸ hr1.right_mem)
    · exact hnAB a ha (he ▸ hr2.right_mem)

/-- When `C` is empty, no vertex of `A` is anticomplete to `B` and no vertex of `B` is anticomplete
to `A`. -/
private theorem not_vertexAnticomplete_of_empty_C {V : Type*} {H : SimpleGraph V}
    {A C B : Set V} (hsc : StepConnected H A C B) (hCempty : C = ∅) :
    (∀ a ∈ A, ¬ VertexAnticomplete H a B) ∧ (∀ b ∈ B, ¬ VertexAnticomplete H b A) := by
  refine ⟨fun a ha hanti => ?_, fun b hb hanti => ?_⟩
  · obtain ⟨a', p, b', hr, hmem⟩ := hsc.exists_rung a (Or.inl (Or.inl ha))
    have haa : a = a' := hr.eq_left a hmem ha
    exact hanti b' hr.right_mem (haa ▸ adj_of_isRungOfStrip_empty_C hsc.disjoint.1 hCempty hr)
  · obtain ⟨a', p, b', hr, hmem⟩ := hsc.exists_rung b (Or.inl (Or.inr hb))
    have hbb : b = b' := hr.eq_right b hmem hb
    exact hanti a' hr.left_mem
      (hbb ▸ (adj_of_isRungOfStrip_empty_C hsc.disjoint.1 hCempty hr).symm)

/-- A vertex outside `A ∪ B` is complete or anticomplete to `S` (either `A` or `B`) when the
staircase classes with `C = D = ∅` cover the graph. -/
private theorem complete_union_anticomplete_eq_compl {V : Type*} {H : SimpleGraph V}
    {A B S T : Set V}
    (hS : ∀ v, v ∈ A ∪ B ↔ v ∈ S ∨ v ∈ T)
    (hnoComp : ∀ t ∈ T, ¬ VertexComplete H t S)
    (hnoAnti : ∀ t ∈ T, ¬ VertexAnticomplete H t S)
    (hcover : ∀ v, v ∉ A → v ∉ B → VertexComplete H v S ∨ VertexAnticomplete H v S) :
    {v : V | VertexComplete H v S} ∪ {v : V | v ∉ S ∧ VertexAnticomplete H v S} =
      (A ∪ B)ᶜ := by
  apply Set.eq_of_subset_of_subset
  · rintro v (hc | ⟨hnS, hanti⟩) hvAB
    · rcases (hS v).mp hvAB with hvS | hvT
      · exact H.irrefl (hc v hvS)
      · exact hnoComp v hvT hc
    · rcases (hS v).mp hvAB with hvS | hvT
      · exact hnS hvS
      · exact hnoAnti v hvT hanti
  · intro v hv
    have hvA : v ∉ A := fun h => hv (Or.inl h)
    have hvB : v ∉ B := fun h => hv (Or.inr h)
    have hvS : v ∉ S := fun h => hv ((hS v).mpr (Or.inl h))
    exact (hcover v hvA hvB).imp id fun h => ⟨hvS, h⟩

/-- Let `(A, C, B)` with banister `a₀-R₀-b₀` be a strongly maximal staircase, and define the classes
`A₀`, `B₀`, `N`, `M` and `D` of the other vertices. If all eight classes `A, B, C, D, A₀, B₀, N, M`
are pairwise disjoint and cover the vertices, every component inside `M` has no attachment to the
strip, the interior of `R₀` is nonempty and lies in `M`, `N` is nonempty, and `C ∪ D` is empty, then
`(A, B)` is a proper homogeneous pair. -/
theorem isProperHomogeneousPair_of_staircase_classes
    {V : Type*} [Finite V]
    (H : SimpleGraph V) (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hstairs : StronglyMaximalStaircase H A C B a₀ R₀ b₀) :
    let VS : Set V := A ∪ B ∪ C
    let A₀ : Set V := {v : V | IsLeftStar H A C B v}
    let B₀ : Set V := {v : V | IsRightStar H A C B v}
    let N : Set V := {v : V | VertexComplete H v (A ∪ B)}
    let H₀ : Set V := Set.univ \ (VS ∪ A₀ ∪ B₀ ∪ N)
    let M : Set V := {v : V | ∃ F : Set V, IsComponent H H₀ F ∧ v ∈ F ∧
      attachments H F VS = ∅}
    let D : Set V := {v : V | ∃ F : Set V, IsComponent H H₀ F ∧ v ∈ F ∧
      (attachments H F VS).Nonempty}
    Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧ Disjoint A A₀ ∧ Disjoint A B₀ ∧
      Disjoint A N ∧ Disjoint A M ∧ Disjoint B C ∧ Disjoint B D ∧ Disjoint B A₀ ∧
      Disjoint B B₀ ∧ Disjoint B N ∧ Disjoint B M ∧ Disjoint C D ∧ Disjoint C A₀ ∧
      Disjoint C B₀ ∧ Disjoint C N ∧ Disjoint C M ∧ Disjoint D A₀ ∧ Disjoint D B₀ ∧
      Disjoint D N ∧ Disjoint D M ∧ Disjoint A₀ B₀ ∧ Disjoint A₀ N ∧ Disjoint A₀ M ∧
      Disjoint B₀ N ∧ Disjoint B₀ M ∧ Disjoint N M ∧
      A ∪ B ∪ C ∪ D ∪ A₀ ∪ B₀ ∪ N ∪ M = Set.univ →
    (∀ F : Set V, F.Nonempty → IsComponent H H₀ F → F ⊆ M →
      attachments H F VS = ∅) →
    ({v : V | v ∈ interior R₀}).Nonempty → {v : V | v ∈ interior R₀} ⊆ M →
    N.Nonempty → C ∪ D = ∅ →
    IsProperHomogeneousPair H A B := by
  classical
  have := Fintype.ofFinite V
  intro VS A₀ B₀ N H₀ M D hpart _hMatt hRne hRsub hN hCD
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    huniv⟩ := hpart
  obtain ⟨hCempty, hDempty⟩ := Set.union_empty_iff.mp hCD
  have hsc : StepConnected H A C B := hstairs.1.1.stepConnected
  have hban : IsBanister H A C B a₀ R₀ b₀ := hstairs.1.1.isBanister
  obtain ⟨hAnbr, hBnbr⟩ := not_vertexAnticomplete_of_empty_C hsc hCempty
  have hMnbr : ∀ v ∈ M, ∀ x ∈ VS, ¬ H.Adj v x := by
    rintro v ⟨F, -, hvF, hFatt⟩ x hx hadjvx
    have hxatt : x ∈ attachments H F VS := ⟨hx, v, hvF, hadjvx.symm⟩
    rw [hFatt] at hxatt
    exact hxatt
  have hMnbrA : ∀ v ∈ M, VertexAnticomplete H v A := fun v hv x hx =>
    hMnbr v hv x (Or.inl (Or.inl hx))
  have hMnbrB : ∀ v ∈ M, VertexAnticomplete H v B := fun v hv x hx =>
    hMnbr v hv x (Or.inl (Or.inr hx))
  have hmemuniv : ∀ v : V, v ∈ A ∪ B ∪ C ∪ D ∪ A₀ ∪ B₀ ∪ N ∪ M := fun v => by
    rw [huniv]; trivial
  have hEqA := complete_union_anticomplete_eq_compl (H := H) (A := A) (B := B) (S := A) (T := B)
    (fun _ => Iff.rfl) (fun b hb => not_vertexComplete_left_of_mem_right hsc hb) hBnbr
    (fun v hvA hvB => by
      rcases hmemuniv v with (((((((h | h) | h) | h) | h) | h) | h) | h)
      · exact absurd h hvA
      · exact absurd h hvB
      · rw [hCempty] at h; exact absurd h (Set.notMem_empty v)
      · rw [hDempty] at h; exact absurd h (Set.notMem_empty v)
      · exact Or.inl h.complete
      · exact Or.inr fun x hx => h.anticomplete x (Or.inl hx)
      · exact Or.inl fun x hx => h x (Or.inl hx)
      · exact Or.inr (hMnbrA v h))
  have hEqB := complete_union_anticomplete_eq_compl (H := H) (A := A) (B := B) (S := B) (T := A)
    (fun _ => or_comm) (fun a ha => not_vertexComplete_right_of_mem_left hsc ha) hAnbr
    (fun v hvA hvB => by
      rcases hmemuniv v with (((((((h | h) | h) | h) | h) | h) | h) | h)
      · exact absurd h hvA
      · exact absurd h hvB
      · rw [hCempty] at h; exact absurd h (Set.notMem_empty v)
      · rw [hDempty] at h; exact absurd h (Set.notMem_empty v)
      · exact Or.inr fun x hx => h.anticomplete x (Or.inl hx)
      · exact Or.inl h.complete
      · exact Or.inl fun x hx => h x (Or.inr hx)
      · exact Or.inr (hMnbrB v h))
  obtain ⟨n, hn⟩ := hN
  obtain ⟨w, hw⟩ := hRne
  exact ⟨hsc.disjoint.1, hsc.nonempty.1, hsc.nonempty.2, hEqA, hEqB,
    ⟨n, fun x hx => hn x (Or.inl hx), fun x hx => hn x (Or.inr hx)⟩,
    ⟨a₀, hban.isLeftStar.complete, fun x hx => hban.isLeftStar.anticomplete x (Or.inl hx)⟩,
    ⟨b₀, fun x hx => hban.isRightStar.anticomplete x (Or.inl hx), hban.isRightStar.complete⟩,
    ⟨w, hMnbrA w (hRsub hw), hMnbrB w (hRsub hw)⟩⟩

end PaperLib.PerfectGraph
