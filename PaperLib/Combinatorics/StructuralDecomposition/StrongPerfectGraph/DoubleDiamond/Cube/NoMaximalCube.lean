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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.MinorAttachments.PathConfiguration
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.AttachmentSides
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.MajorsCompleteCD
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.NoAnticomponentAD
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.NoComponentAC
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.ProperTwoJoin
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.SidePairAB
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.SidePairCD
import Mathlib.Tactic.TypeStar

/-!
# A maximal cube gives a decomposition

This file finishes the proof that a graph in `F₅` with no decomposition contains no double diamond.
Suppose `G` and `Gᶜ` have no proper 2-join, `G` has no balanced skew partition, and `(A, B, C,
D)` is a maximal cube. The proof splits the vertices outside the cube into minor and major ones, and
the facts about their components and anticomponents lead to a contradiction.

## Main results

* `false_of_maximalCube`: no maximal cube

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-! ### Complement bookkeeping -/

/-- The converse of `CubeClaimThree.minorForCube_compl`: a minor vertex of the complementary
cube is a major vertex of the original one. -/
private theorem majorForCube_of_compl {G : SimpleGraph V} {A B C D : Set V}
    (hcube : IsCube G A B C D)
    {v : V} (h : MinorForCube Gᶜ D C A B v) : MajorForCube G A B C D v := by
  have hcube' : IsCube Gᶜ D C A B := isCube_compl hcube
  have h1 : MajorForCube Gᶜᶜ B A D C v := majorForCube_compl hcube' h
  rw [compl_compl] at h1
  exact majorForCube_swap h1

/-- If every `Gᶜ`-attachment of `Y₁` in the complementary cube lies in `S`, then `Y₁` is complete in
`G` to any subset `T` of the cube disjoint from `S`. -/
private theorem complete_of_att_compl {G : SimpleGraph V} {A B C D Y Y₁ S T : Set V}
    (hYdef : Y = {v : V | MajorForCube G A B C D v}) (hY₁Y : Y₁ ⊆ Y)
    (hsub : attachments Gᶜ Y₁ (D ∪ C ∪ A ∪ B) ⊆ S)
    (hTK : ∀ t ∈ T, t ∈ A ∪ B ∪ C ∪ D) (hTS : ∀ t ∈ T, t ∉ S) :
    G.IsCompleteBetween Y₁ T := by
  have hKeq : D ∪ C ∪ A ∪ B = A ∪ B ∪ C ∪ D := by
    ext u; simp only [Set.mem_union]; tauto
  have hYK : ∀ v ∈ Y, v ∉ A ∪ B ∪ C ∪ D := by
    intro v hv
    rw [hYdef] at hv
    exact hv.1
  intro y hy t ht
  by_contra hnadj
  refine hTS t ht (hsub ⟨by rw [hKeq]; exact hTK t ht, y, hy, ?_, ?_⟩)
  · intro he
    exact hYK y (hY₁Y hy) (by rw [← he]; exact hTK t ht)
  · exact fun hadj => hnadj hadj.symm

/-! ### Completeness of an anticomponent of major vertices -/

/-- Every anticomponent of major vertices is complete to one of `A ∪ B`, `C ∪ D`, `A ∪ D`, or
`B ∪ C`. -/
private theorem complete_two_sides_of_anticomponent [Finite V] {G : SimpleGraph V}
    {A B C D Y : Set V}
    (hG : InF5 G) (hcube : MaximalCube G A B C D)
    (hYdef : Y = {v : V | MajorForCube G A B C D v})
    (Y₁ : Set V) (hY₁ : IsAnticomponent G Y Y₁) :
    G.IsCompleteBetween Y₁ (A ∪ B) ∨ G.IsCompleteBetween Y₁ (C ∪ D) ∨
      G.IsCompleteBetween Y₁ (A ∪ D) ∨ G.IsCompleteBetween Y₁ (B ∪ C) := by
  classical
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, -⟩, -, -⟩ := hcube.1
  have hYmaj : ∀ v ∈ Y, MajorForCube G A B C D v := by intro v hv; rw [hYdef] at hv; exact hv
  have hYK : ∀ v ∈ Y, v ∉ A ∪ B ∪ C ∪ D := fun v hv => (hYmaj v hv).1
  have hY₁Y : Y₁ ⊆ Y := hY₁.1
  have hKeq : D ∪ C ∪ A ∪ B = A ∪ B ∪ C ∪ D := by
    ext u; simp only [Set.mem_union]; tauto
  have hG' : InF5 Gᶜ := inF5_compl.mpr hG
  have hcube' : MaximalCube Gᶜ D C A B := maximalCube_compl hcube
  have hY₁sub : Y₁ ⊆ (D ∪ C ∪ A ∪ B)ᶜ := by
    intro y hy hmem
    rw [hKeq] at hmem
    exact hYK y (hY₁Y hy) hmem
  have hY₁minor : ∀ y ∈ Y₁, MinorForCube Gᶜ D C A B y :=
    fun y hy => minorForCube_compl hcube.1 (hYmaj y (hY₁Y hy))
  have h142 := attachments_two_sides_and_complete_of_minor Gᶜ hG' D C A B hcube' Y₁
    hY₁sub hY₁.2.1 hY₁minor (attachments Gᶜ Y₁ (D ∪ C ∪ A ∪ B)) rfl
  rcases h142.1 with h | h | h | h
  · -- attachments in `D ∪ C`, so `Y₁` is complete to `A ∪ B`
    refine Or.inl (complete_of_att_compl hYdef hY₁Y h ?_ ?_)
    · rintro t (ht | ht)
      · exact Or.inl (Or.inl (Or.inl ht))
      · exact Or.inl (Or.inl (Or.inr ht))
    · rintro t (ht | ht) (hs | hs)
      · exact Set.disjoint_left.mp dAD ht hs
      · exact Set.disjoint_left.mp dAC ht hs
      · exact Set.disjoint_left.mp dBD ht hs
      · exact Set.disjoint_left.mp dBC ht hs
  · -- attachments in `A ∪ B`, so `Y₁` is complete to `C ∪ D`
    refine Or.inr (Or.inl (complete_of_att_compl hYdef hY₁Y h ?_ ?_))
    · rintro t (ht | ht)
      · exact Or.inl (Or.inr ht)
      · exact Or.inr ht
    · rintro t (ht | ht) (hs | hs)
      · exact Set.disjoint_left.mp dAC hs ht
      · exact Set.disjoint_left.mp dBC hs ht
      · exact Set.disjoint_left.mp dAD hs ht
      · exact Set.disjoint_left.mp dBD hs ht
  · -- attachments in `D ∪ A`, so `Y₁` is complete to `B ∪ C`
    refine Or.inr (Or.inr (Or.inr (complete_of_att_compl hYdef hY₁Y h ?_ ?_)))
    · rintro t (ht | ht)
      · exact Or.inl (Or.inl (Or.inr ht))
      · exact Or.inl (Or.inr ht)
    · rintro t (ht | ht) (hs | hs)
      · exact Set.disjoint_left.mp dBD ht hs
      · exact Set.disjoint_left.mp dAB hs ht
      · exact Set.disjoint_left.mp dCD ht hs
      · exact Set.disjoint_left.mp dAC hs ht
  · -- attachments in `C ∪ B`, so `Y₁` is complete to `A ∪ D`
    refine Or.inr (Or.inr (Or.inl (complete_of_att_compl hYdef hY₁Y h ?_ ?_)))
    · rintro t (ht | ht)
      · exact Or.inl (Or.inl (Or.inl ht))
      · exact Or.inr ht
    · rintro t (ht | ht) (hs | hs)
      · exact Set.disjoint_left.mp dAC ht hs
      · exact Set.disjoint_left.mp dAB ht hs
      · exact Set.disjoint_left.mp dCD hs ht
      · exact Set.disjoint_left.mp dBD hs ht

/-! ### Finishing when no anticomponent of major vertices is complete to `A ∪ B` -/

/-- No anticomponent of the major vertices is complete to `A ∪ D` or to `B ∪ C`. -/
private theorem not_complete_ad_or_bc [Finite V] {G : SimpleGraph V} {A B C D Y : Set V}
    (hG : InF5 G) (hno : ¬ AdmitsBalancedSkewPartition G) (hcube : MaximalCube G A B C D)
    (hYdef : Y = {v : V | MajorForCube G A B C D v}) (hYne : Y.Nonempty)
    (Y₁ : Set V) (hY₁ : IsAnticomponent G Y Y₁) :
    ¬ G.IsCompleteBetween Y₁ (A ∪ D) ∧ ¬ G.IsCompleteBetween Y₁ (B ∪ C) := by
  constructor
  · exact fun hcomp => false_of_anticomponent_complete_ad hG hno hcube hYdef hYne Y₁ hY₁ hcomp
  · intro hcomp
    -- Apply the `A ∪ D` result to the swapped cube `(B, A, D, C)`.
    have hYdef' : Y = {v : V | MajorForCube G B A D C v} := by
      rw [hYdef]
      ext v
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun h => majorForCube_swap h, fun h => majorForCube_swap h⟩
    exact false_of_anticomponent_complete_ad hG hno (maximalCube_swap_pairs hcube) hYdef'
      hYne Y₁ hY₁ hcomp

/-- When both `F` and `Y` are nonempty and no anticomponent of `Y` is complete to `A ∪ B`, every
vertex of `Y` is complete to `C ∪ D` and every component of `F` attaches only to `A ∪ B`, yielding
a contradiction. -/
private theorem cube_tail [Finite V] {G : SimpleGraph V} {A B C D F Y : Set V}
    (hG : InF5 G) (hno : ¬ AdmitsBalancedSkewPartition G)
    (hcube : MaximalCube G A B C D)
    (hFdef : F = {v : V | MinorForCube G A B C D v})
    (hYdef : Y = {v : V | MajorForCube G A B C D v})
    (hFne : F.Nonempty) (hYne : Y.Nonempty)
    (hnoAB : ∀ Y₁ : Set V, IsAnticomponent G Y Y₁ → Y₁.Nonempty →
      ¬ G.IsCompleteBetween Y₁ (A ∪ B)) :
    False := by
  classical
  have hFmin : ∀ v ∈ F, MinorForCube G A B C D v := by intro v hv; rw [hFdef] at hv; exact hv
  have hFK : ∀ v ∈ F, v ∉ A ∪ B ∪ C ∪ D := fun v hv => (hFmin v hv).1
  -- Every anticomponent of `Y` must be complete to `C ∪ D`, so `Y` itself is complete to `C ∪ D`.
  have hYCD : G.IsCompleteBetween Y (C ∪ D) := by
    intro y hy z hz
    obtain ⟨Y₁, hY₁, hyY₁⟩ := exists_isComponent_mem Gᶜ Y hy
    have hY₁a : IsAnticomponent G Y Y₁ := hY₁
    have hY₁ne : Y₁.Nonempty := ⟨y, hyY₁⟩
    have h2 := not_complete_ad_or_bc hG hno hcube hYdef hYne Y₁ hY₁a
    rcases complete_two_sides_of_anticomponent hG hcube hYdef Y₁ hY₁a with h | h | h | h
    · exact absurd h (hnoAB Y₁ hY₁a hY₁ne)
    · exact h hyY₁ hz
    · exact absurd h h2.1
    · exact absurd h h2.2
  -- Since `Y` is nonempty and complete to `C ∪ D`, no component of `F` attaches only to `C ∪ D`.
  obtain ⟨y₀, hy₀⟩ := hYne
  obtain ⟨Y₀, hY₀, hy₀Y₀⟩ := exists_isComponent_mem Gᶜ Y hy₀
  have hY₀a : IsAnticomponent G Y Y₀ := hY₀
  have hY₀ne : Y₀.Nonempty := ⟨y₀, hy₀Y₀⟩
  have hY₀CD : G.IsCompleteBetween Y₀ (C ∪ D) := fun y hy z hz => hYCD (hY₀.1 hy) hz
  have hnoCD : ∀ F₁ : Set V, IsComponent G F F₁ → F₁.Nonempty →
      ¬ (∀ w ∈ attachments G F₁ (A ∪ B ∪ C ∪ D), w ∈ C ∪ D) := by
    intro F₁ hF₁ hF₁ne hatt
    exact false_of_component_and_anticomponent_cd hG hno hcube hFdef hYdef F₁ hF₁ hF₁ne hatt
      Y₀ hY₀a hY₀ne hY₀CD
  -- Therefore every component of `F` has all its attachments in `A ∪ B`.
  have hFatt : ∀ F₁ : Set V, IsComponent G F F₁ →
      ∀ w ∈ attachments G F₁ (A ∪ B ∪ C ∪ D), w ∈ A ∪ B := by
    intro F₁ hF₁ w hw
    have hF₁ne : F₁.Nonempty := nonempty_of_isComponent G hFne hF₁
    have h142 := attachments_two_sides_and_complete_of_minor G hG A B C D hcube F₁
      (fun v hv => hFK v (hF₁.1 hv)) hF₁.2.1 (fun v hv => hFmin v (hF₁.1 hv))
      (attachments G F₁ (A ∪ B ∪ C ∪ D)) rfl
    rcases h142.1 with h | h | h | h
    · exact h hw
    · exact absurd (fun u hu => h hu) (hnoCD F₁ hF₁ hF₁ne)
    · exact (false_of_component_attachments_ac_or_bd hG hno hcube hFdef hFne F₁ hF₁
        (Or.inl (fun u hu => h hu))).elim
    · exact (false_of_component_attachments_ac_or_bd hG hno hcube hFdef hFne F₁ hF₁
        (Or.inr (fun u hu => h hu))).elim
  exact false_of_majors_complete_cd hG hno hcube hFdef hYdef ⟨y₀, hy₀⟩ hYCD hFatt

/-! ### Main theorem -/

/-- Let `G` be in `F₅`, suppose `G` and `Gᶜ` have no proper 2-join, and suppose `G` has no
balanced skew partition. Then `G` has no maximal cube. -/
theorem false_of_maximalCube [Finite V] {G : SimpleGraph V} {A B C D : Set V}
    (hG : InF5 G) (h2G : ¬ AdmitsProper2Join G) (h2Gc : ¬ AdmitsProper2Join Gᶜ)
    (hno : ¬ AdmitsBalancedSkewPartition G) (hcube : MaximalCube G A B C D) :
    False := by
  classical
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, -⟩, -, -⟩ := hcube.1
  -- Partition the outside vertices into minor vertices `F` and major vertices `Y`.
  obtain ⟨F, hFdef⟩ : ∃ S : Set V, S = {v : V | MinorForCube G A B C D v} := ⟨_, rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ S : Set V, S = {v : V | MajorForCube G A B C D v} := ⟨_, rfl⟩
  -- The complementary cube `(D, C, A, B)` in `Gᶜ` swaps the roles of `F` and `Y`.
  have hG' : InF5 Gᶜ := inF5_compl.mpr hG
  have hno' : ¬ AdmitsBalancedSkewPartition Gᶜ := fun hc =>
    hno (admitsBalancedSkewPartition_compl.mp hc)
  have hcube' : MaximalCube Gᶜ D C A B := maximalCube_compl hcube
  have hFdef' : Y = {v : V | MinorForCube Gᶜ D C A B v} := by
    rw [hYdef]
    ext v
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h => minorForCube_compl hcube.1 h,
      fun h => majorForCube_of_compl hcube.1 h⟩
  have hYdef' : F = {v : V | MajorForCube Gᶜ D C A B v} := by
    rw [hFdef]
    ext v
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h => majorForCube_compl hcube.1 h,
      fun h => minorForCube_of_compl hcube.1 h⟩
  -- If `Y` were empty, `G` would have a proper 2-join.
  have hYne : Y.Nonempty := by
    rcases Set.eq_empty_or_nonempty Y with hY | hY
    · exfalso
      refine h2G (cube_admitsProper2Join_of_no_major hG hcube hFdef hYdef hY ?_)
      intro F₁ hF₁ hF₁ne
      obtain ⟨x, hx⟩ := hF₁ne
      have hFne : F.Nonempty := ⟨x, hF₁.1 hx⟩
      exact ⟨fun hsub => false_of_component_attachments_ac_or_bd hG hno hcube hFdef hFne F₁ hF₁
          (Or.inl (fun u hu => hsub hu)),
        fun hsub => false_of_component_attachments_ac_or_bd hG hno hcube hFdef hFne F₁ hF₁
          (Or.inr (fun u hu => hsub hu))⟩
    · exact hY
  -- Symmetrically, in `Gᶜ`, if `F` were empty then `Gᶜ` would have a proper 2-join.
  have hFne : F.Nonempty := by
    rcases Set.eq_empty_or_nonempty F with hF | hF
    · exfalso
      refine h2Gc (cube_admitsProper2Join_of_no_major hG' hcube' hFdef' hYdef' hF ?_)
      intro Y₁ hY₁ hY₁ne
      have hY₁a : IsAnticomponent G Y Y₁ := hY₁
      have h2 := not_complete_ad_or_bc hG hno hcube hYdef hYne Y₁ hY₁a
      constructor
      · intro hsub
        refine h2.2 (complete_of_att_compl hYdef hY₁a.1 hsub ?_ ?_)
        · rintro t (ht | ht)
          · exact Or.inl (Or.inl (Or.inr ht))
          · exact Or.inl (Or.inr ht)
        · rintro t (ht | ht) (hs | hs)
          · exact Set.disjoint_left.mp dBD ht hs
          · exact Set.disjoint_left.mp dAB hs ht
          · exact Set.disjoint_left.mp dCD ht hs
          · exact Set.disjoint_left.mp dAC hs ht
      · intro hsub
        refine h2.1 (complete_of_att_compl hYdef hY₁a.1 hsub ?_ ?_)
        · rintro t (ht | ht)
          · exact Or.inl (Or.inl (Or.inl ht))
          · exact Or.inr ht
        · rintro t (ht | ht) (hs | hs)
          · exact Set.disjoint_left.mp dAC ht hs
          · exact Set.disjoint_left.mp dAB ht hs
          · exact Set.disjoint_left.mp dCD hs ht
          · exact Set.disjoint_left.mp dBD hs ht
    · exact hF
  -- Either no anticomponent of `Y` is complete to `A ∪ B`, or the dual property holds in `Gᶜ`.
  by_cases hAB : ∀ Y₁ : Set V, IsAnticomponent G Y Y₁ → Y₁.Nonempty →
      ¬ G.IsCompleteBetween Y₁ (A ∪ B)
  · exact cube_tail hG hno hcube hFdef hYdef hFne hYne hAB
  · have hex : ∃ Y₁ : Set V, IsAnticomponent G Y Y₁ ∧ Y₁.Nonempty ∧
        G.IsCompleteBetween Y₁ (A ∪ B) := by
      by_contra hcon
      exact hAB (fun Y₁ h1 h2 h3 => hcon ⟨Y₁, h1, h2, h3⟩)
    obtain ⟨Y₁, hY₁, hY₁ne, hY₁AB⟩ := hex
    -- In `Gᶜ`, no anticomponent of `F` is complete to `D ∪ C`.
    refine cube_tail hG' hno' hcube' hFdef' hYdef' hYne hFne ?_
    intro Z hZ hZne hZcomp
    have hZc : IsComponent G F Z := by
      have hZ' : IsComponent Gᶜᶜ F Z := hZ
      rwa [compl_compl] at hZ'
    have hatt : ∀ w ∈ attachments G Z (A ∪ B ∪ C ∪ D), w ∈ A ∪ B := by
      intro w hw
      obtain ⟨hwK, f, hf, hadj⟩ := hw
      rcases hwK with ((h | h) | h) | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd hadj.symm (hZcomp hf (Or.inr h)).2
      · exact absurd hadj.symm (hZcomp hf (Or.inl h)).2
    exact false_of_component_and_anticomponent_ab hG hno hcube hFdef hYdef Z hZc hZne hatt
      Y₁ hY₁ hY₁ne hY₁AB

end PaperLib.PerfectGraph
