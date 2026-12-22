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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Regions.StripConnectivity
import Mathlib.Tactic.TypeStar

/-!
# No complete vertices give a proper 2-join

Let `H` have a strongly maximal staircase with an odd rung `R₀`. The vertices outside the staircase
fall into classes: left stars, right stars, vertices complete to `A ∪ B`, and the rest. This file
shows that when these classes satisfy the expected separation conditions and the class of complete
vertices is empty, `H` admits a proper 2-join. It is used in the proof of the result on long odd
prisms.

## Main results

* `admitsProper2Join_of_no_complete_vertex`: the proper 2-join

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- A walk inside `P ∪ Q` starting in `P` stays in `P` when `P` and `Q` are anticomplete. -/
private theorem mem_of_walk {V : Type*} {G : SimpleGraph V} {P Q C : Set V}
    (hPQ : G.IsAntiCompleteBetween P Q) (hsub : C ⊆ P ∪ Q) :
    ∀ {a b : ↥C}, (G.induce C).Walk a b → (a : V) ∈ P → (b : V) ∈ P := by
  intro a b w
  induction w with
  | nil => exact id
  | @cons x y _ hadj _ ih =>
      intro hx
      refine ih ?_
      have hadj' : G.Adj (x : V) (y : V) := hadj
      rcases hsub y.property with hy | hy
      · exact hy
      · exact absurd hadj' (hPQ hx hy)

/-- A connected subset of `P ∪ Q` meeting `P` lies inside `P` when `P` and `Q` are anticomplete. -/
private theorem connectedSet_subset_of_anticomplete'
    {V : Type*} {G : SimpleGraph V} {P Q C : Set V}
    (hPQ : G.IsAntiCompleteBetween P Q) (hC : ConnectedSet G C) (hsub : C ⊆ P ∪ Q)
    {x : V} (hx : x ∈ C) (hxP : x ∈ P) : C ⊆ P :=
  fun _ hy => mem_of_walk hPQ hsub (hC ⟨x, hx⟩ ⟨_, hy⟩).some hxP

/-- A connected subset of a path containing both endpoints contains the entire path. -/
private theorem path_subset_of_connected
    {V : Type*} {G : SimpleGraph V} {p : List V} {a₁ a₂ : V}
    (hp : IsPathFrom G p a₁ a₂) {C : Set V} (hCsub : C ⊆ {v : V | v ∈ p})
    (hC : ConnectedSet G C) (h₁ : a₁ ∈ C) (h₂ : a₂ ∈ C) :
    {v : V | v ∈ p} ⊆ C := by
  classical
  have hlen : 0 < p.length := path_length_pos hp.isPathList
  have hzero : p[0]'hlen = a₁ := getElem_zero_of_head? hp.head?_eq hlen
  have hlast : p[p.length - 1]'(by omega) = a₂ :=
    getElem_last_of_getLast? hp.getLast?_eq hlen
  intro x hx
  by_contra hxC
  obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx
  subst hxi
  have hi0 : 0 < i := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · exact absurd (hzero ▸ h₁) hxC
    · exact h
  have hilast : i < p.length - 1 := by
    rcases Nat.lt_or_ge i (p.length - 1) with h | h
    · exact h
    · have : i = p.length - 1 := by omega
      subst this
      exact absurd (hlast ▸ h₂) hxC
  set P : Set V := {v : V | ∃ j, ∃ _ : j < p.length, j < i ∧ v = p[j]} with hP
  set Q : Set V := {v : V | ∃ j, ∃ _ : j < p.length, i < j ∧ v = p[j]} with hQ
  have hPQ : G.IsAntiCompleteBetween P Q := by
    rintro a ⟨j, hj, hji, rfl⟩ b ⟨k, hk, hik, rfl⟩
    exact path_not_adj_of_gap hp.isPathList hj hk (by omega) (by omega)
  have hsub : C ⊆ P ∪ Q := by
    intro c hc
    obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.mp (hCsub hc)
    have hji : j ≠ i := fun he => hxC (he ▸ hcj ▸ hc)
    rcases Nat.lt_or_ge j i with h | h
    · exact Or.inl ⟨j, hj, h, hcj.symm⟩
    · exact Or.inr ⟨j, hj, by omega, hcj.symm⟩
  have ha₁P : a₁ ∈ P := ⟨0, hlen, hi0, hzero.symm⟩
  have hCP : C ⊆ P := connectedSet_subset_of_anticomplete' hPQ hC hsub h₁ ha₁P
  obtain ⟨k, hk, hki, hak⟩ := hCP h₂
  have : k = p.length - 1 := by
    have hnd := hp.isPathList.nodup
    have heq : p[k]'hk = p[p.length - 1]'(by omega) := by rw [← hak, hlast]
    exact hnd.getElem_inj_iff.mp heq
  omega

/-- Every component of `X` meets `A` if every vertex of `X` lies in a connected subset of `X`
meeting `A`. -/
private theorem meet_of_link
    {V : Type*} {G : SimpleGraph V} {X A : Set V}
    (hAX : A ⊆ X) (hAne : A.Nonempty)
    (hlink : ∀ v ∈ X, ∃ S : Set V, S ⊆ X ∧ ConnectedSet G S ∧ v ∈ S ∧ (S ∩ A).Nonempty)
    {Cc : Set V} (hC : IsComponent G X Cc) : (Cc ∩ A).Nonempty := by
  obtain ⟨a₀, ha₀⟩ := hAne
  have hCne : Cc.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    have hsing := hC.2.2 ({a₀} : Set V) (Set.empty_subset _)
      (Set.singleton_subset_iff.mpr (hAX ha₀))
      (connectedSet_singleton G a₀)
    exact Set.notMem_empty a₀ (hsing.subset (Set.mem_singleton a₀))
  obtain ⟨v, hv⟩ := hCne
  obtain ⟨S, hSX, hScon, hvS, hSA⟩ := hlink v (hC.1 hv)
  have hun : ConnectedSet G (Cc ∪ S) :=
    connectedSet_union hC.2.1 hScon (Or.inl ⟨v, hv, hvS⟩)
  have heq : Cc ∪ S = Cc :=
    hC.2.2 (Cc ∪ S) Set.subset_union_left (Set.union_subset hC.1 hSX) hun
  obtain ⟨x, hxS, hxA⟩ := hSA
  have hxC : x ∈ Cc := by rw [← heq]; exact Or.inr hxS
  exact ⟨x, hxC, hxA⟩

/-- Edges between `X₁ = univ \ X₂` and the component `X₂` of `A₀ ∪ B₀ ∪ M` go only between `A` and
`A₀ ∩ X₂` or between `B` and `B₀ ∩ X₂`. -/
private theorem cross_adj_iff_of_no_complete_vertex {V : Type*} {H : SimpleGraph V}
    {A C B A₀ B₀ N H₀ M D X₂ : Set V}
    (hA₀ : A₀ = {v : V | IsLeftStar H A C B v}) (hB₀ : B₀ = {v : V | IsRightStar H A C B v})
    (hM : M = {v : V | ∃ F : Set V, IsComponent H H₀ F ∧ v ∈ F ∧
      attachments H F (A ∪ B ∪ C) = ∅})
    (hD : D = {v : V | ∃ F : Set V, IsComponent H H₀ F ∧ v ∈ F ∧
      (attachments H F (A ∪ B ∪ C)).Nonempty})
    (hN : N = ∅)
    (hclasses : ∀ v : V, v ∈ A ∨ v ∈ B ∨ v ∈ C ∨ v ∈ D ∨ v ∈ A₀ ∨ v ∈ B₀ ∨ v ∈ N ∨ v ∈ M)
    (hX₂ : IsComponent H (A₀ ∪ B₀ ∪ M) X₂)
    (hDatt : ∀ F : Set V, F.Nonempty → IsComponent H H₀ F → F ⊆ D →
      attachments H F (A₀ ∪ B₀) = ∅ ∧
        (attachments H F (A ∪ C)).Nonempty ∧ (attachments H F (B ∪ C)).Nonempty) :
    ∀ u ∈ Set.univ \ X₂, ∀ v ∈ X₂,
      H.Adj u v ↔ ((u ∈ A ∧ v ∈ A₀ ∩ X₂) ∨ (u ∈ B ∧ v ∈ B₀ ∩ X₂)) := by
  intro u hu v hv
  have hA₀' : ∀ z ∈ A₀, IsLeftStar H A C B z := fun _ hz => hA₀.subset hz
  have hB₀' : ∀ z ∈ B₀, IsRightStar H A C B z := fun _ hz => hB₀.subset hz
  have hQout : ∀ q ∈ A₀ ∪ B₀ ∪ M, q ∉ X₂ → ∀ x ∈ X₂, ¬ H.Adj q x :=
    fun q hq hqx => component_no_outside_neighbour hX₂ hq hqx
  constructor
  · intro huv
    have hvQ := hX₂.1 hv
    rcases hclasses u with huA | huB | huC | huD | huA₀ | huB₀ | huN | huM
    · rcases hvQ with (hvA₀ | hvB₀) | hvM
      · exact Or.inl ⟨huA, hvA₀, hv⟩
      · exact absurd huv.symm ((hB₀' v hvB₀).anticomplete u (Or.inl huA))
      · obtain ⟨F, _, hvF, hatt⟩ := hM ▸ hvM
        have huatt : u ∈ attachments H F (A ∪ B ∪ C) := ⟨Or.inl (Or.inl huA), v, hvF, huv⟩
        rw [hatt] at huatt
        exact absurd huatt (Set.notMem_empty u)
    · rcases hvQ with (hvA₀ | hvB₀) | hvM
      · exact absurd huv.symm ((hA₀' v hvA₀).anticomplete u (Or.inl huB))
      · exact Or.inr ⟨huB, hvB₀, hv⟩
      · obtain ⟨F, _, hvF, hatt⟩ := hM ▸ hvM
        have huatt : u ∈ attachments H F (A ∪ B ∪ C) := ⟨Or.inl (Or.inr huB), v, hvF, huv⟩
        rw [hatt] at huatt
        exact absurd huatt (Set.notMem_empty u)
    · rcases hvQ with (hvA₀ | hvB₀) | hvM
      · exact absurd huv.symm ((hA₀' v hvA₀).anticomplete u (Or.inr huC))
      · exact absurd huv.symm ((hB₀' v hvB₀).anticomplete u (Or.inr huC))
      · obtain ⟨F, _, hvF, hatt⟩ := hM ▸ hvM
        have huatt : u ∈ attachments H F (A ∪ B ∪ C) := ⟨Or.inr huC, v, hvF, huv⟩
        rw [hatt] at huatt
        exact absurd huatt (Set.notMem_empty u)
    · obtain ⟨F, hF, huF, hFatt⟩ := hD ▸ huD
      have hFD : F ⊆ D := fun z hz => hD ▸ ⟨F, hF, hz, hFatt⟩
      obtain ⟨hstar, -, -⟩ := hDatt F ⟨u, huF⟩ hF hFD
      rcases hvQ with (hvA₀ | hvB₀) | hvM
      · have : v ∈ attachments H F (A₀ ∪ B₀) := ⟨Or.inl hvA₀, u, huF, huv.symm⟩
        rw [hstar] at this
        exact absurd this (Set.notMem_empty v)
      · have : v ∈ attachments H F (A₀ ∪ B₀) := ⟨Or.inr hvB₀, u, huF, huv.symm⟩
        rw [hstar] at this
        exact absurd this (Set.notMem_empty v)
      · obtain ⟨F', hF', hvF', hF'att⟩ := hM ▸ hvM
        by_cases heq : F = F'
        · subst heq
          rw [hF'att] at hFatt
          exact absurd hFatt Set.not_nonempty_empty
        · exact absurd huv (anticomplete_of_isComponent H hF hF' heq huF hvF')
    · exact absurd huv (hQout u (Or.inl (Or.inl huA₀)) hu.2 v hv)
    · exact absurd huv (hQout u (Or.inl (Or.inr huB₀)) hu.2 v hv)
    · rw [hN] at huN
      exact absurd huN (Set.notMem_empty u)
    · exact absurd huv (hQout u (Or.inr huM) hu.2 v hv)
  · rintro (⟨huA, hvA₀, _⟩ | ⟨huB, hvB₀, _⟩)
    · exact ((hA₀' v hvA₀).complete u huA).symm
    · exact ((hB₀' v hvB₀).complete u huB).symm

/-- Every vertex of `X₁ = univ \ X₂` lies in a connected subset of `X₁` meeting both `A` and `B`. -/
private theorem exists_link_in_left_side {V : Type*} {H : SimpleGraph V}
    {A C B A₀ B₀ N H₀ M D X₂ : Set V}
    (hstep : StepConnected H A C B)
    (hA₀ : A₀ = {v : V | IsLeftStar H A C B v}) (hB₀ : B₀ = {v : V | IsRightStar H A C B v})
    (hM : M = {v : V | ∃ F : Set V, IsComponent H H₀ F ∧ v ∈ F ∧
      attachments H F (A ∪ B ∪ C) = ∅})
    (hD : D = {v : V | ∃ F : Set V, IsComponent H H₀ F ∧ v ∈ F ∧
      (attachments H F (A ∪ B ∪ C)).Nonempty})
    (hN : N = ∅)
    (hclasses : ∀ v : V, v ∈ A ∨ v ∈ B ∨ v ∈ C ∨ v ∈ D ∨ v ∈ A₀ ∨ v ∈ B₀ ∨ v ∈ N ∨ v ∈ M)
    (hX₂ : IsComponent H (A₀ ∪ B₀ ∪ M) X₂)
    (hA_X₁ : A ⊆ Set.univ \ X₂) (hB_X₁ : B ⊆ Set.univ \ X₂)
    (hC_X₁ : C ⊆ Set.univ \ X₂) (hD_X₁ : D ⊆ Set.univ \ X₂)
    (hMatt : ∀ F : Set V, F.Nonempty → IsComponent H H₀ F → F ⊆ M →
      (attachments H F A₀).Nonempty ∧ (attachments H F B₀).Nonempty)
    (hDatt : ∀ F : Set V, F.Nonempty → IsComponent H H₀ F → F ⊆ D →
      attachments H F (A₀ ∪ B₀) = ∅ ∧
        (attachments H F (A ∪ C)).Nonempty ∧ (attachments H F (B ∪ C)).Nonempty) :
    ∀ u ∈ Set.univ \ X₂, ∃ S : Set V, S ⊆ Set.univ \ X₂ ∧ ConnectedSet H S ∧ u ∈ S ∧
      (S ∩ A).Nonempty ∧ (S ∩ B).Nonempty := by
  have hRungLink : ∀ x ∈ A ∪ B ∪ C, ∃ S : Set V, S ⊆ Set.univ \ X₂ ∧ ConnectedSet H S ∧ x ∈ S ∧
      (S ∩ A).Nonempty ∧ (S ∩ B).Nonempty := by
    intro x hx
    obtain ⟨a, p, b, hr, hxp⟩ := hstep.exists_rung x hx
    refine ⟨{z : V | z ∈ p}, fun z hz => ?_,
      connectedSet_setOf_mem_of_isPathList hr.isPathFrom.isPathList, hxp,
      ⟨a, (isPathFrom_ends_mem hr.isPathFrom).1, hr.left_mem⟩,
      ⟨b, (isPathFrom_ends_mem hr.isPathFrom).2, hr.right_mem⟩⟩
    by_cases hza : z = a
    · exact hA_X₁ (hza ▸ hr.left_mem)
    by_cases hzb : z = b
    · exact hB_X₁ (hzb ▸ hr.right_mem)
    · exact hC_X₁ (hr.interior_mem z ((mem_interior_iff_of_pathFrom hr.isPathFrom).2
        ⟨hz, hza, hzb⟩))
  intro u hu
  rcases hclasses u with huA | huB | huC | huD | huA₀ | huB₀ | huN | huM
  · exact hRungLink u (Or.inl (Or.inl huA))
  · exact hRungLink u (Or.inl (Or.inr huB))
  · exact hRungLink u (Or.inr huC)
  · obtain ⟨F, hF, huF, hFatt⟩ := hD ▸ huD
    have hFD : F ⊆ D := fun z hz => hD ▸ ⟨F, hF, hz, hFatt⟩
    obtain ⟨-, ⟨x, hxAC, f, hfF, hxf⟩, -⟩ := hDatt F ⟨u, huF⟩ hF hFD
    obtain ⟨P, hPX, hPcon, hxP, ⟨a, haP, haA⟩, ⟨b, hbP, hbB⟩⟩ := hRungLink x
      (hxAC.elim (fun hxA => Or.inl (Or.inl hxA)) Or.inr)
    exact ⟨F ∪ P, Set.union_subset (fun z hz => hD_X₁ (hFD hz)) hPX,
      connectedSet_union hF.2.1 hPcon (Or.inr ⟨f, hfF, x, hxP, hxf.symm⟩),
      Or.inl huF, ⟨a, Or.inr haP, haA⟩, ⟨b, Or.inr hbP, hbB⟩⟩
  · obtain ⟨a, haA⟩ := hstep.nonempty.1
    obtain ⟨P, hPX, hPcon, haP, ⟨z₁, hz₁P, hz₁A⟩, ⟨z₂, hz₂P, hz₂B⟩⟩ :=
      hRungLink a (Or.inl (Or.inl haA))
    exact ⟨P ∪ {u}, Set.union_subset hPX (Set.singleton_subset_iff.mpr hu),
      connectedSet_union_singleton hPcon
        ⟨a, haP, (hA₀.subset huA₀).complete a haA⟩,
      Or.inr rfl, ⟨z₁, Or.inl hz₁P, hz₁A⟩, ⟨z₂, Or.inl hz₂P, hz₂B⟩⟩
  · obtain ⟨b, hbB⟩ := hstep.nonempty.2
    obtain ⟨P, hPX, hPcon, hbP, ⟨z₁, hz₁P, hz₁A⟩, ⟨z₂, hz₂P, hz₂B⟩⟩ :=
      hRungLink b (Or.inl (Or.inr hbB))
    exact ⟨P ∪ {u}, Set.union_subset hPX (Set.singleton_subset_iff.mpr hu),
      connectedSet_union_singleton hPcon
        ⟨b, hbP, (hB₀.subset huB₀).complete b hbB⟩,
      Or.inr rfl, ⟨z₁, Or.inl hz₁P, hz₁A⟩, ⟨z₂, Or.inl hz₂P, hz₂B⟩⟩
  · rw [hN] at huN
    exact absurd huN (Set.notMem_empty u)
  · obtain ⟨F, hF, huF, hFatt⟩ := hM ▸ huM
    have hFM : F ⊆ M := fun z hz => hM ▸ ⟨F, hF, hz, hFatt⟩
    have hFQ : F ⊆ A₀ ∪ B₀ ∪ M := fun z hz => Or.inr (hFM hz)
    have hFX₁ : F ⊆ Set.univ \ X₂ := fun z hz => ⟨trivial, fun hzX => by
      have hc := connectedSet_union hX₂.2.1 hF.2.1 (Or.inl ⟨z, hzX, hz⟩)
      have heq := hX₂.2.2 (X₂ ∪ F) Set.subset_union_left (Set.union_subset hX₂.1 hFQ) hc
      exact hu.2 (heq ▸ Or.inr huF)⟩
    obtain ⟨⟨alpha, haA₀', f, hfF, haf⟩, -⟩ := hMatt F ⟨u, huF⟩ hF hFM
    have haX₁ : alpha ∈ Set.univ \ X₂ := ⟨trivial, fun haX =>
      component_no_outside_neighbour hX₂ (hFQ hfF) (hFX₁ hfF).2 alpha haX haf.symm⟩
    obtain ⟨a, haA⟩ := hstep.nonempty.1
    obtain ⟨P, hPX, hPcon, haP, ⟨z₁, hz₁P, hz₁A⟩, ⟨z₂, hz₂P, hz₂B⟩⟩ :=
      hRungLink a (Or.inl (Or.inl haA))
    have hFaCon := connectedSet_union_singleton hF.2.1 ⟨f, hfF, haf⟩
    have haa := (hA₀.subset haA₀').complete a haA
    exact ⟨(F ∪ {alpha}) ∪ P,
      Set.union_subset (Set.union_subset hFX₁ (Set.singleton_subset_iff.mpr haX₁)) hPX,
      connectedSet_union hFaCon hPcon (Or.inr ⟨alpha, Or.inr rfl, a, haP, haa⟩),
      Or.inl (Or.inl huF), ⟨z₁, Or.inr hz₁P, hz₁A⟩, ⟨z₂, Or.inr hz₂P, hz₂B⟩⟩

/-- Any path spanning `X₂` between singleton `A₂` and `B₂` has the same length as `R₀`. -/
private theorem odd_length_of_right_side_path {V : Type*} {H : SimpleGraph V}
    {R₀ : List V} {a₀ b₀ : V} {A₂ B₂ X₂ : Set V}
    (hpath : IsPathFrom H R₀ a₀ b₀) (hodd : Odd (pathLength R₀)) (hlen : 3 ≤ pathLength R₀)
    (hRsubX₂ : {v : V | v ∈ R₀} ⊆ X₂) (haA₂ : a₀ ∈ A₂) (hbB₂ : b₀ ∈ B₂)
    {a b : V} (hAeq : A₂ = {a}) (hBeq : B₂ = {b})
    {p : List V} (hp : IsPathFrom H p a b) (hpX : {v : V | v ∈ p} = X₂) :
    Odd (pathLength p) ∧ 3 ≤ pathLength p := by
  classical
  have haa : a₀ = a := by simpa using (hAeq ▸ haA₂ : a₀ ∈ ({a} : Set V))
  have hbb : b₀ = b := by simpa using (hBeq ▸ hbB₂ : b₀ ∈ ({b} : Set V))
  have hp' : IsPathFrom H p a₀ b₀ := haa.symm ▸ hbb.symm ▸ hp
  have hRp : {v : V | v ∈ R₀} ⊆ {v : V | v ∈ p} := hpX.symm ▸ hRsubX₂
  have hpR : {v : V | v ∈ p} ⊆ {v : V | v ∈ R₀} :=
    path_subset_of_connected hp' hRp (connectedSet_setOf_mem_of_isPathList hpath.isPathList)
      (isPathFrom_ends_mem hpath).1 (isPathFrom_ends_mem hpath).2
  have hfin : R₀.toFinset = p.toFinset := by
    ext z; simp only [List.mem_toFinset]; exact ⟨fun hz => hRp hz, fun hz => hpR hz⟩
  have hlens : R₀.length = p.length := by
    calc R₀.length = R₀.toFinset.card := (List.toFinset_card_of_nodup hpath.nodup).symm
      _ = p.toFinset.card := congrArg Finset.card hfin
      _ = p.length := List.toFinset_card_of_nodup hp.nodup
  have hpl : pathLength p = pathLength R₀ := by simp [pathLength, hlens]
  exact hpl ▸ ⟨hodd, hlen⟩

/-- Let `H` have a strongly maximal staircase `(A, C, B)` with rung `R₀` of odd length. Let `A₀` and
`B₀` be the left and right stars, `N` the vertices complete to `A ∪ B`, and `M` and `D` the other
two classes of remaining vertices. Suppose these classes partition the vertex set, the interior of
`R₀` is nonempty and lies in `M`, and the components of the remaining vertices attach as stated. If
`N` is empty, then `H` admits a proper 2-join. -/
theorem admitsProper2Join_of_no_complete_vertex
    {V : Type*} [Finite V]
    (H : SimpleGraph V) (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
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
      (attachments H F A₀).Nonempty ∧ (attachments H F B₀).Nonempty) →
    (∀ F : Set V, F.Nonempty → IsComponent H H₀ F → F ⊆ D →
      attachments H F (A₀ ∪ B₀) = ∅ ∧
        (attachments H F (A ∪ C)).Nonempty ∧ (attachments H F (B ∪ C)).Nonempty) →
    N = ∅ → AdmitsProper2Join H := by
  classical
  intro VS A₀ B₀ N H₀ M D hpart hintNe hintM hMatt hDatt hN
  rcases hpart with ⟨hAB, hAC, hAD, hAA₀, hAB₀, hAN, hAM, hBC, hBD, hBA₀,
    hBB₀, hBN, hBM, hCD, hCA₀, hCB₀, hCN, hCM, hDA₀, hDB₀, hDN, hDM,
    hA₀B₀, hA₀N, hA₀M, hB₀N, hB₀M, hNM, hcover⟩
  have hstep : StepConnected H A C B := hstairs.1.1.stepConnected
  have hban : IsBanister H A C B a₀ R₀ b₀ := hstairs.1.1.isBanister
  have hpath : IsPathFrom H R₀ a₀ b₀ := hban.isPathFrom
  have hlen : 3 ≤ pathLength R₀ := hstairs.1.1.three_le_length
  have haA₀ : a₀ ∈ A₀ := hban.isLeftStar
  have hbB₀ : b₀ ∈ B₀ := hban.isRightStar
  let Q : Set V := A₀ ∪ B₀ ∪ M
  have hRQ : {v : V | v ∈ R₀} ⊆ Q := by
    intro v hv
    by_cases hva : v = a₀
    · exact Or.inl (Or.inl (hva ▸ haA₀))
    by_cases hvb : v = b₀
    · exact Or.inl (Or.inr (hvb ▸ hbB₀))
    · exact Or.inr (hintM ((mem_interior_iff_of_pathFrom hpath).2 ⟨hv, hva, hvb⟩))
  have hRcon : ConnectedSet H {v : V | v ∈ R₀} :=
    connectedSet_setOf_mem_of_isPathList hpath.isPathList
  obtain ⟨X₂, hX₂, haX₂⟩ := exists_isComponent_mem H Q (Or.inl (Or.inl haA₀))
  have hRsubX₂ : {v : V | v ∈ R₀} ⊆ X₂ := by
    have hc := connectedSet_union hX₂.2.1 hRcon (Or.inl ⟨a₀, haX₂, (isPathFrom_ends_mem hpath).1⟩)
    have heq := hX₂.2.2 (X₂ ∪ {v : V | v ∈ R₀}) Set.subset_union_left
      (Set.union_subset hX₂.1 hRQ) hc
    exact fun v hv => heq ▸ Or.inr hv
  have hbX₂ : b₀ ∈ X₂ := hRsubX₂ (isPathFrom_ends_mem hpath).2
  let X₁ : Set V := Set.univ \ X₂
  let A₂ : Set V := A₀ ∩ X₂
  let B₂ : Set V := B₀ ∩ X₂
  have hclasses : ∀ v : V, v ∈ A ∨ v ∈ B ∨ v ∈ C ∨ v ∈ D ∨ v ∈ A₀ ∨
      v ∈ B₀ ∨ v ∈ N ∨ v ∈ M := fun v => by
    have hv : v ∈ A ∪ B ∪ C ∪ D ∪ A₀ ∪ B₀ ∪ N ∪ M := by rw [hcover]; trivial
    simp only [Set.mem_union] at hv
    tauto
  have hsubX₁ : ∀ {S : Set V}, Disjoint S A₀ → Disjoint S B₀ → Disjoint S M → S ⊆ X₁ :=
    fun h1 h2 h3 v hv => ⟨trivial, fun hvX => by
      rcases hX₂.1 hvX with (h | h) | h
      · exact Set.disjoint_left.mp h1 hv h
      · exact Set.disjoint_left.mp h2 hv h
      · exact Set.disjoint_left.mp h3 hv h⟩
  have hA_X₁ : A ⊆ X₁ := hsubX₁ hAA₀ hAB₀ hAM
  have hB_X₁ : B ⊆ X₁ := hsubX₁ hBA₀ hBB₀ hBM
  have hC_X₁ : C ⊆ X₁ := hsubX₁ hCA₀ hCB₀ hCM
  have hD_X₁ : D ⊆ X₁ := hsubX₁ hDA₀ hDB₀ hDM
  have hAne : A.Nonempty := hstep.nonempty.1
  have hBne : B.Nonempty := hstep.nonempty.2
  have hA2ne : A₂.Nonempty := ⟨a₀, haA₀, haX₂⟩
  have hB2ne : B₂.Nonempty := ⟨b₀, hbB₀, hbX₂⟩
  have hcross := cross_adj_iff_of_no_complete_vertex rfl rfl rfl rfl hN hclasses hX₂ hDatt
  have hlink₁ := exists_link_in_left_side hstep rfl rfl rfl rfl hN hclasses hX₂
    hA_X₁ hB_X₁ hC_X₁ hD_X₁ hMatt hDatt
  have hAnt : A.Nontrivial := by
    obtain ⟨a, haA⟩ := hAne
    obtain ⟨a₁, P₁, b₁, a₂, P₂, b₂, hs, -⟩ := hstep.exists_step a (Or.inl (Or.inl haA))
    exact ⟨a₁, hs.rung₁.left_mem, a₂, hs.rung₂.left_mem, fun heq =>
      hs.disjoint a₁ (isPathFrom_ends_mem hs.rung₁.isPathFrom).1
        (heq ▸ (isPathFrom_ends_mem hs.rung₂.isPathFrom).1)⟩
  have hpath₁ : ∀ a b : V, A = {a} → B = {b} → ∀ p : List V, IsPathFrom H p a b →
      {v : V | v ∈ p} = X₁ → Odd (pathLength p) ∧ 3 ≤ pathLength p := fun a _ hAeq _ _ _ _ => by
    obtain ⟨x, hx, y, hy, hxy⟩ := hAnt
    rw [hAeq] at hx hy
    exact absurd ((hx : x = a).trans (hy : y = a).symm) hxy
  have hpath₂ : ∀ a b : V, A₂ = {a} → B₂ = {b} → ∀ p : List V, IsPathFrom H p a b →
      {v : V | v ∈ p} = X₂ → Odd (pathLength p) ∧ 3 ≤ pathLength p :=
    fun _ _ hAeq hBeq _ hp hpX =>
      odd_length_of_right_side_path hpath hodd hlen hRsubX₂ (⟨haA₀, haX₂⟩ : a₀ ∈ A₂)
        (⟨hbB₀, hbX₂⟩ : b₀ ∈ B₂) hAeq hBeq hp hpX
  have hcomp₁ : ∀ Cc : Set V, IsComponent H X₁ Cc →
      (Cc ∩ A).Nonempty ∧ (Cc ∩ B).Nonempty := fun Cc hCc =>
    ⟨meet_of_link hA_X₁ hAne (fun v hv => by
        obtain ⟨S, hSX, hSc, hvS, hSA, _⟩ := hlink₁ v hv; exact ⟨S, hSX, hSc, hvS, hSA⟩) hCc,
     meet_of_link hB_X₁ hBne (fun v hv => by
        obtain ⟨S, hSX, hSc, hvS, _, hSB⟩ := hlink₁ v hv; exact ⟨S, hSX, hSc, hvS, hSB⟩) hCc⟩
  have hcomp₂ : ∀ Cc : Set V, IsComponent H X₂ Cc →
      (Cc ∩ A₂).Nonempty ∧ (Cc ∩ B₂).Nonempty := fun Cc hCc =>
    ⟨meet_of_link Set.inter_subset_right hA2ne
        (fun v hv => ⟨X₂, Set.Subset.rfl, hX₂.2.1, hv, ⟨a₀, haX₂, haA₀, haX₂⟩⟩) hCc,
     meet_of_link Set.inter_subset_right hB2ne
        (fun v hv => ⟨X₂, Set.Subset.rfl, hX₂.2.1, hv, ⟨b₀, hbX₂, hbB₀, hbX₂⟩⟩) hCc⟩
  exact ⟨X₁, X₂, by ext v; simp [X₁], Set.disjoint_left.mpr (fun _ hv h => hv.2 h),
    A, B, A₂, B₂, hA_X₁, hB_X₁, Set.inter_subset_right, Set.inter_subset_right,
    hAne, hBne, hA2ne, hB2ne, hAB, hA₀B₀.mono Set.inter_subset_left Set.inter_subset_left,
    hcross, hcomp₁, hcomp₂, hpath₁, hpath₂⟩

end PaperLib.PerfectGraph
