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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.CrossedPairExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddPathLeap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Loose
import Mathlib.Tactic.TypeStar

/-!
# The middle region is empty or splits the graph

Let `(A, C, B)` with banister `a₀-R₀-b₀` be a strongly maximal staircase in a Berge graph `H`. Let
`A₀` be the left-stars, `B₀` the right-stars, `N` the `(A ∪ B)`-complete vertices, and `H₀` the
remaining vertices outside the strip. Let `M` be the union of the components of `H₀` with no
attachment in the strip and `D` the union of the others. This file shows that if the classes `A, B,
C, D, A₀, B₀, N, M` partition the vertices, the interior of `R₀` lies in `M`, the components behave
as described in the structure of the components, and `N` is nonempty, then either `H` admits a
balanced skew partition or `C` and `D` are both empty. In the second case the staircase gives a
proper homogeneous pair.

## Main results

* `balancedSkew_or_empty_middle_of_staircase`: the dichotomy

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- The middle classes `C ∪ D` are anticomplete to the outer classes `(A₀ ∪ B₀) ∪ M`. -/
private theorem isAntiCompleteBetween_middle_outer
    {V : Type*} (H : SimpleGraph V) (A C B : Set V)
    (hDatt : ∀ F : Set V, F.Nonempty →
      IsComponent H (Set.univ \ ((A ∪ B ∪ C) ∪ {v : V | IsLeftStar H A C B v} ∪
        {v : V | IsRightStar H A C B v} ∪ {v : V | VertexComplete H v (A ∪ B)})) F →
      F ⊆ {v : V | ∃ F' : Set V,
        IsComponent H (Set.univ \ ((A ∪ B ∪ C) ∪ {v : V | IsLeftStar H A C B v} ∪
          {v : V | IsRightStar H A C B v} ∪ {v : V | VertexComplete H v (A ∪ B)})) F' ∧
        v ∈ F' ∧ (attachments H F' (A ∪ B ∪ C)).Nonempty} →
      attachments H F ({v : V | IsLeftStar H A C B v} ∪ {v : V | IsRightStar H A C B v}) = ∅ ∧
        (attachments H F (A ∪ C)).Nonempty ∧ (attachments H F (B ∪ C)).Nonempty) :
    let VS : Set V := A ∪ B ∪ C
    let A₀ : Set V := {v : V | IsLeftStar H A C B v}
    let B₀ : Set V := {v : V | IsRightStar H A C B v}
    let N : Set V := {v : V | VertexComplete H v (A ∪ B)}
    let H₀ : Set V := Set.univ \ (VS ∪ A₀ ∪ B₀ ∪ N)
    let M : Set V := {v : V | ∃ F : Set V, IsComponent H H₀ F ∧ v ∈ F ∧
      attachments H F VS = ∅}
    let D : Set V := {v : V | ∃ F : Set V, IsComponent H H₀ F ∧ v ∈ F ∧
      (attachments H F VS).Nonempty}
    H.IsAntiCompleteBetween (C ∪ D) ((A₀ ∪ B₀) ∪ M) := by
  intro VS A₀ B₀ N H₀ M D p hp q hq hpq
  rcases hp with hpC | ⟨F, hF, hpF, hFatt⟩
  · rcases hq with (hqA₀ | hqB₀) | ⟨F, hF, hqF, hFnone⟩
    · exact hqA₀.anticomplete p (Or.inr hpC) hpq.symm
    · exact hqB₀.anticomplete p (Or.inr hpC) hpq.symm
    · have hpatt : p ∈ attachments H F VS := ⟨Or.inr hpC, q, hqF, hpq⟩
      rw [hFnone] at hpatt
      exact hpatt
  · rcases hq with (hqA₀ | hqB₀) | ⟨F', hF', hqF', hF'none⟩
    · have hempty := (hDatt F ⟨p, hpF⟩ hF fun z hz => ⟨F, hF, hz, hFatt⟩).1
      have hqatt : q ∈ attachments H F (A₀ ∪ B₀) := ⟨Or.inl hqA₀, p, hpF, hpq.symm⟩
      rw [hempty] at hqatt
      exact hqatt
    · have hempty := (hDatt F ⟨p, hpF⟩ hF fun z hz => ⟨F, hF, hz, hFatt⟩).1
      have hqatt : q ∈ attachments H F (A₀ ∪ B₀) := ⟨Or.inr hqB₀, p, hpF, hpq.symm⟩
      rw [hempty] at hqatt
      exact hqatt
    · have hne : F ≠ F' := fun he => by
        rw [he, hF'none] at hFatt
        exact Set.not_nonempty_empty hFatt
      exact anticomplete_of_isComponent H hF hF' hne hpF hqF' hpq

/-- Attaching opposite ends `a₁` and `b₂` of a step to the banister `a₀-R₀-b₀` produces an induced
path `a₁-a₀-R₀-b₀-b₂` with `a₁` nonadjacent to `b₂`. -/
private theorem isPathFrom_step_ends_banister
    {V : Type*} {H : SimpleGraph V} {A C B : Set V} {a₀ b₀ a₁ b₁ a₂ b₂ : V} {R₀ R₁ R₂ : List V}
    (hAB : Disjoint A B) (hban : IsBanister H A C B a₀ R₀ b₀)
    (hstep : IsStep H A C B a₁ R₁ b₁ a₂ R₂ b₂) :
    IsPathFrom H (a₁ :: (R₀ ++ [b₂])) a₁ b₂ ∧ ¬ H.Adj a₁ b₂ := by
  have hpath := hban.isPathFrom
  have ha₁A : a₁ ∈ A := hstep.rung₁.left_mem
  have hb₁B : b₁ ∈ B := hstep.rung₁.right_mem
  have ha₂A : a₂ ∈ A := hstep.rung₂.left_mem
  have hb₂B : b₂ ∈ B := hstep.rung₂.right_mem
  have ha₁b₂ : ¬ H.Adj a₁ b₂ := by
    intro hadj
    rcases (hstep.adj_iff a₁ (List.mem_of_mem_head? hstep.rung₁.isPathFrom.head?_eq) b₂
        (List.mem_of_mem_getLast? hstep.rung₂.isPathFrom.getLast?_eq)).mp hadj with h | h
    · exact Set.disjoint_left.mp hAB ha₂A (h.2.symm ▸ hb₂B)
    · exact Set.disjoint_left.mp hAB ha₁A (h.1 ▸ hb₁B)
  have ha₁b₂ne : a₁ ≠ b₂ := fun h => Set.disjoint_left.mp hAB ha₁A (h ▸ hb₂B)
  have ha₁R₀ : a₁ ∉ R₀ := fun hmem => hban.notMem a₁ hmem (Or.inl (Or.inl ha₁A))
  have hb₂R₀ : b₂ ∉ R₀ := fun hmem => hban.notMem b₂ hmem (Or.inl (Or.inr hb₂B))
  have ha₁other : ∀ z ∈ R₀, z ≠ a₀ → ¬ H.Adj a₁ z := by
    intro z hz hza hadj
    by_cases hzb : z = b₀
    · subst z
      exact hban.isRightStar.anticomplete a₁ (Or.inl ha₁A) hadj.symm
    · exact hban.interior_anticomplete
        ((mem_interior_iff_of_pathFrom hpath).mpr ⟨hz, hza, hzb⟩)
        (Or.inl (Or.inl ha₁A)) hadj.symm
  have hb₂other : ∀ z ∈ R₀, z ≠ b₀ → ¬ H.Adj b₂ z := by
    intro z hz hzb hadj
    by_cases hza : z = a₀
    · subst z
      exact hban.isLeftStar.anticomplete b₂ (Or.inl hb₂B) hadj.symm
    · exact hban.interior_anticomplete
        ((mem_interior_iff_of_pathFrom hpath).mpr ⟨hz, hza, hzb⟩)
        (Or.inl (Or.inr hb₂B)) hadj.symm
  exact ⟨isPathFrom_cons_concat hpath (hban.isLeftStar.complete a₁ ha₁A).symm
    (hban.isRightStar.complete b₂ hb₂B).symm ha₁b₂ ha₁b₂ne ha₁R₀ hb₂R₀ ha₁other hb₂other, ha₁b₂⟩

/-- A leap vertex for the extended banister `a₁-R₀-b₂` has no neighbour in the interior of `R₀`. -/
private theorem not_adj_interior_of_leap_adj
    {V : Type*} {H : SimpleGraph V} {a₀ b₀ a₁ b₂ v : V} {R₀ : List V}
    (hpath : IsPathFrom H R₀ a₀ b₀) (hRlen : 4 ≤ R₀.length)
    (hvadj : ∀ (i : ℕ) (hi : i < (a₁ :: (R₀ ++ [b₂])).length),
      H.Adj v ((a₁ :: (R₀ ++ [b₂]))[i]'hi) →
        i = 0 ∨ i = 1 ∨ i = (a₁ :: (R₀ ++ [b₂])).length - 1 ∨
        i = (a₁ :: (R₀ ++ [b₂])).length - 2) :
    ∀ z ∈ interior R₀, ¬ H.Adj v z := by
  intro z hz hadj
  have hRpos : 0 < R₀.length := by omega
  have hRzero : R₀[0]'hRpos = a₀ := getElem_zero_of_head? hpath.head?_eq hRpos
  have hRlast : R₀[R₀.length - 1]'(by omega) = b₀ :=
    getElem_last_of_getLast? hpath.getLast?_eq hRpos
  obtain ⟨j, hj, hzj⟩ := List.mem_iff_getElem.mp (interior_subset hz)
  have hzends := (mem_interior_iff_of_pathFrom hpath).mp hz
  have hj0 : j ≠ 0 := fun he => by subst j; exact hzends.2.1 (hzj.symm.trans hRzero)
  have hjlast : j ≠ R₀.length - 1 := fun he => by subst j; exact hzends.2.2 (hzj.symm.trans hRlast)
  have hlen : (a₁ :: (R₀ ++ [b₂])).length = R₀.length + 2 := by
    simp only [List.length_cons, List.length_append, List.length_nil]
  have hi : j + 1 < (a₁ :: (R₀ ++ [b₂])).length := by omega
  have hadj' : H.Adj v ((a₁ :: (R₀ ++ [b₂]))[j + 1]'hi) := by
    rw [List.getElem_cons_succ, List.getElem_append_left hj, hzj]
    exact hadj
  rcases hvadj (j + 1) hi hadj' with h | h | h | h <;> omega

/-- A leap in `N'` across the extended banister `a₁-R₀-b₂` enlarges the staircase, contradicting
strong maximality. -/
private theorem false_of_leap_on_extended_banister
    {V : Type*} {H : SimpleGraph V} {A C B N' : Set V} {a₀ b₀ a₁ b₂ x y : V} {R₀ : List V}
    (hstairs : StronglyMaximalStaircase H A C B a₀ R₀ b₀)
    (hN'sub : N' ⊆ {v : V | VertexComplete H v (A ∪ B)})
    (hNVS : Disjoint {v : V | VertexComplete H v (A ∪ B)} (A ∪ B ∪ C))
    (hPN' : ∀ z ∈ a₁ :: (R₀ ++ [b₂]), z ∉ N')
    (hxN' : x ∈ N') (hyN' : y ∈ N') (hleap : IsLeapForPath H (a₁ :: (R₀ ++ [b₂])) x y) :
    False := by
  have hstair := hstairs.1.1
  have hpath := hstair.isBanister.isPathFrom
  have hRlenEq : R₀.length = pathLength R₀ + 1 := length_eq_pathLength_add_one hpath.isPathList
  have hRlen : 4 ≤ R₀.length := by have := hstair.three_le_length; omega
  have hRpos : 0 < R₀.length := by omega
  have hlen : (a₁ :: (R₀ ++ [b₂])).length = R₀.length + 2 := by
    simp only [List.length_cons, List.length_append, List.length_nil]
  obtain ⟨-, -, hxyne, hxy, hxadj, hyadj⟩ := hleap
  have hget : ∀ (j : ℕ) (hj : j < R₀.length),
      (a₁ :: (R₀ ++ [b₂]))[j + 1]'(by omega) = R₀[j]'hj := fun j hj => by
    rw [List.getElem_cons_succ, List.getElem_append_left hj]
  have hRzero : R₀[0]'hRpos = a₀ := getElem_zero_of_head? hpath.head?_eq hRpos
  have hRlast : R₀[R₀.length - 1]'(by omega) = b₀ :=
    getElem_last_of_getLast? hpath.getLast?_eq hRpos
  have hxa₀ : H.Adj x a₀ := by
    have h := (hxadj 1 (by omega)).mpr (Or.inr (Or.inl rfl))
    rwa [hget 0 hRpos, hRzero] at h
  have hya₀ : ¬ H.Adj y a₀ := fun hadj => by
    have h : H.Adj y ((a₁ :: (R₀ ++ [b₂]))[1]'(by omega)) := by
      rw [hget 0 hRpos, hRzero]; exact hadj
    rcases (hyadj 1 (by omega)).mp h with h | h | h <;> omega
  have hj : R₀.length - 1 < R₀.length := by omega
  have hi : R₀.length - 1 + 1 < (a₁ :: (R₀ ++ [b₂])).length := by omega
  have hxb₀ : ¬ H.Adj x b₀ := fun hadj => by
    have h : H.Adj x ((a₁ :: (R₀ ++ [b₂]))[R₀.length - 1 + 1]'hi) := by
      rw [hget (R₀.length - 1) hj, hRlast]; exact hadj
    rcases (hxadj (R₀.length - 1 + 1) hi).mp h with h | h | h <;> omega
  have hyb₀ : H.Adj y b₀ := by
    have h := (hyadj (R₀.length - 1 + 1) hi).mpr (Or.inr (Or.inl (by omega)))
    rwa [hget (R₀.length - 1) hj, hRlast] at h
  have hxint : ∀ z ∈ interior R₀, ¬ H.Adj x z :=
    not_adj_interior_of_leap_adj hpath hRlen fun i hi' hadj => by
      have h := (hxadj i hi').mp hadj; tauto
  have hyint : ∀ z ∈ interior R₀, ¬ H.Adj y z :=
    not_adj_interior_of_leap_adj hpath hRlen fun i hi' hadj => by
      have h := (hyadj i hi').mp hadj; tauto
  have hnotK : ∀ v ∈ N', v ∉ staircaseVertices A C B R₀ := by
    rintro v hvN' (hvR | hvVS)
    · exact hPN' v (List.mem_cons_of_mem a₁ (List.mem_append_left [b₂] hvR)) hvN'
    · exact Set.disjoint_left.mp hNVS (hN'sub hvN') hvVS
  have hxK := hnotK x hxN'
  have hnew := isStaircase_adjoin_complete_pair H A C B a₀ b₀ R₀ x y hstair hxK (hnotK y hyN')
    hxyne hxy (hN'sub hxN') (hN'sub hyN') hxa₀ hxb₀ hya₀ hyb₀ hxint hyint
  refine hstairs.1.2 ⟨A ∪ {x}, C, B ∪ {y}, a₀, R₀, b₀, hnew,
    Set.subset_union_left, Set.subset_union_left, Set.Subset.rfl, ?_, fun hback =>
      hxK (Or.inr (hback (Or.inl (Or.inl (Or.inr rfl)))))⟩
  rintro z ((hzA | hzB) | hzC)
  · exact Or.inl (Or.inl (Or.inl hzA))
  · exact Or.inl (Or.inr (Or.inl hzB))
  · exact Or.inr hzC

/-- When `C ∪ D` and `N` are nonempty, `(C ∪ D ∪ A₀ ∪ B₀ ∪ M, N ∪ A ∪ B)` is a skew partition. -/
private theorem isSkewPartition_middle_outer {V : Type*} [Finite V]
    {H : SimpleGraph V} {A C B : Set V} {R₀ : List V} (hS : StepConnected H A C B) :
    let VS : Set V := A ∪ B ∪ C
    let A₀ : Set V := {v : V | IsLeftStar H A C B v}
    let B₀ : Set V := {v : V | IsRightStar H A C B v}
    let N : Set V := {v : V | VertexComplete H v (A ∪ B)}
    let H₀ : Set V := Set.univ \ (VS ∪ A₀ ∪ B₀ ∪ N)
    let M : Set V := {v : V | ∃ F : Set V, IsComponent H H₀ F ∧ v ∈ F ∧
      attachments H F VS = ∅}
    let D : Set V := {v : V | ∃ F : Set V, IsComponent H H₀ F ∧ v ∈ F ∧
      (attachments H F VS).Nonempty}
    Disjoint A C → Disjoint A D → Disjoint A A₀ → Disjoint A B₀ → Disjoint A N → Disjoint A M →
    Disjoint B C → Disjoint B D → Disjoint B A₀ → Disjoint B B₀ → Disjoint B N → Disjoint B M →
    Disjoint C A₀ → Disjoint C B₀ → Disjoint C N → Disjoint C M →
    Disjoint D A₀ → Disjoint D B₀ → Disjoint D N → Disjoint D M →
    Disjoint A₀ N → Disjoint B₀ N → Disjoint N M →
    A ∪ B ∪ C ∪ D ∪ A₀ ∪ B₀ ∪ N ∪ M = Set.univ →
    ({v : V | v ∈ interior R₀}).Nonempty → {v : V | v ∈ interior R₀} ⊆ M →
    (∀ F : Set V, F.Nonempty → IsComponent H H₀ F → F ⊆ D →
      attachments H F (A₀ ∪ B₀) = ∅ ∧
        (attachments H F (A ∪ C)).Nonempty ∧ (attachments H F (B ∪ C)).Nonempty) →
    N.Nonempty → C ∪ D ≠ ∅ →
    IsSkewPartition H ((C ∪ D) ∪ ((A₀ ∪ B₀) ∪ M)) (N ∪ (A ∪ B)) ∧
      Hᶜ.IsAntiCompleteBetween N (A ∪ B) := by
  intro VS A₀ B₀ N H₀ M D hAC hAD hAA₀ hAB₀ hAN hAM hBC hBD hBA₀ hBB₀ hBN hBM
    hCA₀ hCB₀ hCN hCM hDA₀ hDB₀ hDN hDM hA₀N hB₀N hNM hcover hintne hintM hDatt hNne hCD
  have hNanti : Hᶜ.IsAntiCompleteBetween N (A ∪ B) := fun n hn z hz hadj =>
    ((SimpleGraph.compl_adj H n z).mp hadj).2 (hn z hz)
  have hNdisj : Disjoint N (A ∪ B) := Set.disjoint_left.mpr fun z hzN hzAB =>
    hzAB.elim (Set.disjoint_right.mp hAN hzN) (Set.disjoint_right.mp hBN hzN)
  have hPQdisj : Disjoint (C ∪ D) ((A₀ ∪ B₀) ∪ M) := Set.disjoint_left.mpr fun z hzP hzQ => by
    rcases hzP with hzC | hzD <;> rcases hzQ with (hzA₀ | hzB₀) | hzM
    · exact Set.disjoint_left.mp hCA₀ hzC hzA₀
    · exact Set.disjoint_left.mp hCB₀ hzC hzB₀
    · exact Set.disjoint_left.mp hCM hzC hzM
    · exact Set.disjoint_left.mp hDA₀ hzD hzA₀
    · exact Set.disjoint_left.mp hDB₀ hzD hzB₀
    · exact Set.disjoint_left.mp hDM hzD hzM
  have hQne : ((A₀ ∪ B₀) ∪ M).Nonempty := let ⟨r, hr⟩ := hintne; ⟨r, Or.inr (hintM hr)⟩
  have hXnotcon := not_connectedSet_of_anticomplete_split (G := H) (A := (C ∪ D) ∪ ((A₀ ∪ B₀) ∪ M))
    (S := C ∪ D) (T := (A₀ ∪ B₀) ∪ M) rfl (Set.ne_empty_iff_nonempty.mp hCD) hQne hPQdisj
    (isAntiCompleteBetween_middle_outer H A C B hDatt)
  have hYnotanti : ¬ AnticonnectedSet H (N ∪ (A ∪ B)) :=
    not_connectedSet_of_anticomplete_split (G := Hᶜ) (A := N ∪ (A ∪ B)) (S := N) (T := A ∪ B) rfl
      hNne (hS.nonempty.1.mono Set.subset_union_left) hNdisj hNanti
  have hXYcover : ((C ∪ D) ∪ ((A₀ ∪ B₀) ∪ M)) ∪ (N ∪ (A ∪ B)) = Set.univ :=
    Set.eq_univ_of_forall fun z => by
      have hz : z ∈ A ∪ B ∪ C ∪ D ∪ A₀ ∪ B₀ ∪ N ∪ M := hcover.symm ▸ Set.mem_univ z
      rcases hz with (((((((hzA | hzB) | hzC) | hzD) | hzA₀) | hzB₀) | hzN) | hzM)
      · exact Or.inr (Or.inr (Or.inl hzA))
      · exact Or.inr (Or.inr (Or.inr hzB))
      · exact Or.inl (Or.inl (Or.inl hzC))
      · exact Or.inl (Or.inl (Or.inr hzD))
      · exact Or.inl (Or.inr (Or.inl (Or.inl hzA₀)))
      · exact Or.inl (Or.inr (Or.inl (Or.inr hzB₀)))
      · exact Or.inr (Or.inl hzN)
      · exact Or.inl (Or.inr (Or.inr hzM))
  have hXYdisj : Disjoint ((C ∪ D) ∪ ((A₀ ∪ B₀) ∪ M)) (N ∪ (A ∪ B)) :=
    Set.disjoint_left.mpr fun z hzX hzY => by
      rcases hzX with (hzC | hzD) | ((hzA₀ | hzB₀) | hzM) <;> rcases hzY with hzN | (hzA | hzB)
      · exact Set.disjoint_left.mp hCN hzC hzN
      · exact Set.disjoint_left.mp hAC hzA hzC
      · exact Set.disjoint_left.mp hBC hzB hzC
      · exact Set.disjoint_left.mp hDN hzD hzN
      · exact Set.disjoint_left.mp hAD hzA hzD
      · exact Set.disjoint_left.mp hBD hzB hzD
      · exact Set.disjoint_left.mp hA₀N hzA₀ hzN
      · exact Set.disjoint_left.mp hAA₀ hzA hzA₀
      · exact Set.disjoint_left.mp hBA₀ hzB hzA₀
      · exact Set.disjoint_left.mp hB₀N hzB₀ hzN
      · exact Set.disjoint_left.mp hAB₀ hzA hzB₀
      · exact Set.disjoint_left.mp hBB₀ hzB hzB₀
      · exact Set.disjoint_right.mp hNM hzM hzN
      · exact Set.disjoint_left.mp hAM hzA hzM
      · exact Set.disjoint_left.mp hBM hzB hzM
  exact ⟨⟨hXYcover, hXYdisj, hXnotcon, hYnotanti⟩, hNanti⟩

/-- Let `H` be Berge and `(A, C, B)` with odd banister `a₀-R₀-b₀` a strongly maximal staircase.
Suppose the classes `A, B, C, D, A₀, B₀, N, M` are pairwise disjoint and cover the vertices, the
interior of `R₀` is nonempty and lies in `M`, components in `M` have no attachment in the strip,
components in `D` have no attachment in `A₀ ∪ B₀` and some in both `A ∪ C` and `B ∪ C`, and `N` is
nonempty. Then `H` admits a balanced skew partition or `C ∪ D` is empty. -/
theorem balancedSkew_or_empty_middle_of_staircase
    {V : Type*} [Finite V]
    (H : SimpleGraph V) (hBerge : IsBerge H)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hstairs : StronglyMaximalStaircase H A C B a₀ R₀ b₀)
    (hodd : Odd (pathLength R₀)) :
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
    ({v : V | v ∈ interior R₀}).Nonempty → {v : V | v ∈ interior R₀} ⊆ M →
    (∀ F : Set V, F.Nonempty → IsComponent H H₀ F → F ⊆ M →
      attachments H F VS = ∅) →
    (∀ F : Set V, F.Nonempty → IsComponent H H₀ F → F ⊆ D →
      attachments H F (A₀ ∪ B₀) = ∅ ∧
        (attachments H F (A ∪ C)).Nonempty ∧ (attachments H F (B ∪ C)).Nonempty) →
    N.Nonempty → AdmitsBalancedSkewPartition H ∨ C ∪ D = ∅ := by
  classical
  intro VS A₀ B₀ N H₀ M D hpart hintne hintM _hMno hDatt hNne
  by_cases hCD : C ∪ D = ∅
  · exact Or.inr hCD
  left
  rcases hpart with ⟨hAB, hAC, hAD, hAA₀, hAB₀, hAN, hAM, hBC, hBD, hBA₀,
    hBB₀, hBN, hBM, _hCDdisj, hCA₀, hCB₀, hCN, hCM, hDA₀, hDB₀, hDN, hDM,
    _hA₀B₀, hA₀N, _hA₀M, hB₀N, _hB₀M, hNM, hcover⟩
  have hstair := hstairs.1.1
  have hS := hstair.stepConnected
  have hban := hstair.isBanister
  have hpath := hban.isPathFrom
  let X : Set V := (C ∪ D) ∪ ((A₀ ∪ B₀) ∪ M)
  let Y : Set V := N ∪ (A ∪ B)
  obtain ⟨hskew, hNanti⟩ := isSkewPartition_middle_outer (R₀ := R₀) hS hAC hAD hAA₀ hAB₀ hAN hAM
    hBC hBD hBA₀ hBB₀ hBN hBM hCA₀ hCB₀ hCN hCM hDA₀ hDB₀ hDN hDM hA₀N hB₀N hNM hcover hintne
    hintM hDatt hNne hCD
  by_cases hloose : IsLooseSkewPartition H X Y
  · exact balancedSkewPartition_of_loose H hBerge ⟨X, Y, hloose⟩
  obtain ⟨n, hnN⟩ := hNne
  obtain ⟨N', hN'comp, hnN'⟩ := exists_isComponent_mem Hᶜ N hnN
  have hN'anti : IsAnticomponent H Y N' := isComponent_of_split hN'comp ⟨n, hnN'⟩ rfl hNanti
  have hR₀X : ∀ z ∈ R₀, z ∈ X := fun z hz => by
    by_cases hza : z = a₀
    · exact Or.inr (Or.inl (Or.inl (hza ▸ hban.isLeftStar)))
    by_cases hzb : z = b₀
    · exact Or.inr (Or.inl (Or.inr (hzb ▸ hban.isRightStar)))
    · exact Or.inr (Or.inr (hintM ((mem_interior_iff_of_pathFrom hpath).mpr ⟨hz, hza, hzb⟩)))
  have hR₀notComplete : ∀ z ∈ R₀, ¬ VertexComplete H z N' := fun z hz hzcomp =>
    hloose ⟨hskew, Or.inr ⟨z, hR₀X z hz, N', hN'anti, hzcomp⟩⟩
  obtain ⟨a, haA⟩ := hS.nonempty.1
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, -⟩ := hS.exists_step a (Or.inl (Or.inl haA))
  obtain ⟨hPpath, ha₁b₂⟩ := isPathFrom_step_ends_banister hAB hban hstep
  have hPlen : pathLength (a₁ :: (R₀ ++ [b₂])) = pathLength R₀ + 2 := by
    rw [pathLength_cons_append_singleton, length_eq_pathLength_add_one hpath.isPathList]
  have hPodd : Odd (pathLength (a₁ :: (R₀ ++ [b₂]))) := by
    rw [hPlen]; obtain ⟨k, hk⟩ := hodd; exact ⟨k + 1, by omega⟩
  have hPN' : ∀ z ∈ a₁ :: (R₀ ++ [b₂]), z ∉ N' := fun z hz hzN' => by
    rcases (mem_cons_append_singleton (p := R₀) (s := a₁) (t := b₂)).mp hz with rfl | hzR | rfl
    · exact Set.disjoint_left.mp hAN hstep.rung₁.left_mem (hN'comp.1 hzN')
    · exact Set.disjoint_left.mp hskew.2.1 (hR₀X z hzR) (Or.inl (hN'comp.1 hzN'))
    · exact Set.disjoint_left.mp hBN hstep.rung₂.right_mem (hN'comp.1 hzN')
  have ha₁comp : VertexComplete H a₁ N' := fun z hz =>
    (hN'comp.1 hz a₁ (Or.inl hstep.rung₁.left_mem)).symm
  have hb₂comp : VertexComplete H b₂ N' := fun z hz =>
    (hN'comp.1 hz b₂ (Or.inr hstep.rung₂.right_mem)).symm
  exfalso
  rcases completeEdge_or_leap_or_short_antipath H hBerge N' hN'comp.2.1
      (a₁ :: (R₀ ++ [b₂])) a₁ b₂ hPpath hPN' hPodd ha₁comp hb₂comp with
    ⟨u, huP, v, hvP, huv, hucomp, hvcomp⟩ | ⟨-, x, hxN', y, hyN', hleap⟩ | hthree
  · have hend : ∀ z ∈ a₁ :: (R₀ ++ [b₂]), VertexComplete H z N' → z = a₁ ∨ z = b₂ := by
      intro z hz hzcomp
      by_cases hza : z = a₁
      · exact Or.inl hza
      by_cases hzb : z = b₂
      · exact Or.inr hzb
      have hzR₀ : z ∈ R₀ := by
        simpa [interior] using (mem_interior_iff_of_pathFrom hPpath).mpr ⟨hz, hza, hzb⟩
      exact absurd hzcomp (hR₀notComplete z hzR₀)
    rcases hend u huP hucomp with rfl | rfl <;> rcases hend v hvP hvcomp with rfl | rfl
    · exact H.irrefl huv
    · exact ha₁b₂ huv
    · exact ha₁b₂ huv.symm
    · exact H.irrefl huv
  · have hNVS : Disjoint N VS := Set.disjoint_left.mpr fun z hzN hzVS => by
      rcases hzVS with (hzA | hzB) | hzC
      · exact Set.disjoint_right.mp hAN hzN hzA
      · exact Set.disjoint_right.mp hBN hzN hzB
      · exact Set.disjoint_right.mp hCN hzN hzC
    exact false_of_leap_on_extended_banister hstairs hN'comp.1 hNVS hPN' hxN' hyN' hleap
  · have := hstair.three_le_length
    have := hthree.1
    omega

end PaperLib.PerfectGraph
