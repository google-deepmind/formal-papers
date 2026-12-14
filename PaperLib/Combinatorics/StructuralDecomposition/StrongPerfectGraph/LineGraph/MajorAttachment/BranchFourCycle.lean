/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.CompleteExtraEdges
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.MajorAttachmentOutcome
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.BranchFourCycleLeaps
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.MissingCycleEdge
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.SubdivisionBranchFacts
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Branch-vertices on a four-cycle

This file treats the case of the major attachment theorem where the branch-vertices of `H` form a
four-cycle `C` and at most three edges of `C` are `Y`-complete. Then `J` is `K₄` and the theorem
holds. Later cases reduce to this one.

## Main results

* `majorAttachmentOutcome_of_branch_four_cycle`: the outcome holds when the branches form a
  four-cycle

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Rotating a four-cycle preserves nodupness, its vertex set, and its edge set. -/
private theorem rotate_four_cycle {α : Type*} {w₁ w₂ w₃ w₄ : α}
    (hnd : [w₁, w₂, w₃, w₄].Nodup) :
    [w₂, w₃, w₄, w₁].Nodup ∧
      ({w₁, w₂, w₃, w₄} : Set α) = {w₂, w₃, w₄, w₁} ∧
      ({s(w₂, w₃), s(w₃, w₄), s(w₄, w₁), s(w₁, w₂)} : Set (Sym2 α)) =
        {s(w₁, w₂), s(w₂, w₃), s(w₃, w₄), s(w₄, w₁)} := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd ⊢
  refine ⟨?_, ?_, ?_⟩
  · rcases hnd with ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩
    exact ⟨⟨h23, h24, Ne.symm h12⟩, ⟨h34, Ne.symm h13⟩, Ne.symm h14⟩
  · ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · ext e
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

/-- The four edges of a four-cycle on pairwise distinct vertices have cardinality `4`. -/
private theorem ncard_four_cycle_edges {α : Type*} {w₁ w₂ w₃ w₄ : α}
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h14 : w₁ ≠ w₄)
    (h23 : w₂ ≠ w₃) (h24 : w₂ ≠ w₄) (h34 : w₃ ≠ w₄) :
    ({s(w₁, w₂), s(w₂, w₃), s(w₃, w₄), s(w₄, w₁)} : Set (Sym2 α)).ncard = 4 := by
  have hne : ∀ {x y u v : α}, (x ≠ u ∧ x ≠ v) ∨ (y ≠ u ∧ y ≠ v) → s(x, y) ≠ s(u, v) := by
    intro x y u v h heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have hab : s(w₁, w₂) ≠ s(w₂, w₃) := hne (Or.inl ⟨h12, h13⟩)
  have hac : s(w₁, w₂) ≠ s(w₃, w₄) := hne (Or.inl ⟨h13, h14⟩)
  have had : s(w₁, w₂) ≠ s(w₄, w₁) := hne (Or.inr ⟨h24, h12.symm⟩)
  have hbc : s(w₂, w₃) ≠ s(w₃, w₄) := hne (Or.inl ⟨h23, h24⟩)
  have hbd : s(w₂, w₃) ≠ s(w₄, w₁) := hne (Or.inl ⟨h24, h12.symm⟩)
  have hcd : s(w₃, w₄) ≠ s(w₄, w₁) := hne (Or.inl ⟨h34, h13.symm⟩)
  have h1 : s(w₁, w₂) ∉ ({s(w₂, w₃), s(w₃, w₄), s(w₄, w₁)} : Set (Sym2 α)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hab, hac, had⟩
  have h2 : s(w₂, w₃) ∉ ({s(w₃, w₄), s(w₄, w₁)} : Set (Sym2 α)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hbc, hbd⟩
  have h3 : s(w₃, w₄) ∉ ({s(w₄, w₁)} : Set (Sym2 α)) := by
    simp only [Set.mem_singleton_iff]
    exact hcd
  rw [Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2,
      Set.ncard_insert_of_notMem h3, Set.ncard_singleton]

/-- On a four-cycle whose edges contain all of `X`, an edge of `X` incident to `w₁` must be one of
the two cycle edges at `w₁`. -/
private theorem mem_adj_cycle_edges_of_incident {α : Type*} {w₁ w₂ w₃ w₄ : α}
    (hnd : [w₁, w₂, w₃, w₄].Nodup) {X : Set (Sym2 α)}
    (hXC : X ⊆ ({s(w₁, w₂), s(w₂, w₃), s(w₃, w₄), s(w₄, w₁)} : Set (Sym2 α)))
    {e : Sym2 α} (he : w₁ ∈ e) (heX : e ∈ X) :
    s(w₁, w₂) ∈ X ∨ s(w₄, w₁) ∈ X := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨h12, h13, h14⟩, -, -⟩ := hnd
  have heC := hXC heX
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heC
  rcases heC with rfl | rfl | rfl | rfl
  · exact Or.inl heX
  · rcases Sym2.mem_iff.mp he with h | h
    · exact absurd h h12
    · exact absurd h h13
  · rcases Sym2.mem_iff.mp he with h | h
    · exact absurd h h13
    · exact absurd h h14
  · exact Or.inr heX

/-- If the branch-vertices of `H` form a four-cycle `C` and the `Y`-complete edges are at most three
edges of `C`, then `MajorAttachmentOutcome` holds. -/
theorem majorAttachmentOutcome_of_branch_four_cycle
    {V : Type*} [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H)
    (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V) (hYanti : AnticonnectedSet G Y)
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y) (hy : y₁ ≠ y₂)
    -- The branch-vertices of `H` form a 4-cycle `C`.
    (w₁ w₂ w₃ w₄ : Fin n) (hnd : [w₁, w₂, w₃, w₄].Nodup)
    (hbv : branchVertices H = ({w₁, w₂, w₃, w₄} : Set (Fin n)))
    (hc₁ : H.Adj w₁ w₂) (hc₂ : H.Adj w₂ w₃) (hc₃ : H.Adj w₃ w₄) (hc₄ : H.Adj w₄ w₁)
    -- `X` consists of at most three edges of `C`.
    (hXC : completeEdges G H K φ Y ⊆
      ({s(w₁, w₂), s(w₂, w₃), s(w₃, w₄), s(w₄, w₁)} : Set (Sym2 (Fin n))))
    (hXcard : (completeEdges G H K φ Y).ncard ≤ 3) :
    MajorAttachmentOutcome G m J n H K φ Y := by
  classical
  obtain ⟨hJiso, hsub4⟩ := source_is_k4 m J hJ H hsub.1 w₁ w₂ w₃ w₄ hnd hbv
  set X := completeEdges G H K φ Y
  let a := s(w₁, w₂)
  let b := s(w₂, w₃)
  let c := s(w₃, w₄)
  let d := s(w₄, w₁)
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd'
  obtain ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩ := hnd'
  obtain ⟨hnd2, hv2, hs2⟩ := rotate_four_cycle hnd
  obtain ⟨hnd3, hv3, hs3⟩ := rotate_four_cycle hnd2
  obtain ⟨hnd4, hv4, hs4⟩ := rotate_four_cycle hnd3
  have hAt : ∀ w ∈ branchVertices H,
      ∃ e : Sym2 (Fin n), e ∈ incidentEdges H w ∧ e ∈ X := fun w hw =>
    exists_complete_incident G n H K φ Y hmin y₁ y₂ Q hQ hQY hy w hw
  have hw1 : a ∈ X ∨ d ∈ X := by
    obtain ⟨e, heI, heX⟩ := hAt w₁ (by rw [hbv]; exact Set.mem_insert _ _)
    exact mem_adj_cycle_edges_of_incident hnd hXC heI.2 heX
  have hw2 : b ∈ X ∨ a ∈ X := by
    obtain ⟨e, heI, heX⟩ := hAt w₂ (by rw [hbv, hv2]; exact Set.mem_insert _ _)
    exact mem_adj_cycle_edges_of_incident hnd2 (hs2.symm ▸ hXC) heI.2 heX
  have hw3 : c ∈ X ∨ b ∈ X := by
    obtain ⟨e, heI, heX⟩ := hAt w₃ (by rw [hbv, hv2, hv3]; exact Set.mem_insert _ _)
    exact mem_adj_cycle_edges_of_incident hnd3 ((hs3.trans hs2).symm ▸ hXC) heI.2 heX
  have hw4 : d ∈ X ∨ c ∈ X := by
    obtain ⟨e, heI, heX⟩ := hAt w₄ (by rw [hbv, hv2, hv3, hv4]; exact Set.mem_insert _ _)
    exact mem_adj_cycle_edges_of_incident hnd4 (((hs4.trans hs3).trans hs2).symm ▸ hXC) heI.2 heX
  have hcycleCard : ({a, b, c, d} : Set (Sym2 (Fin n))).ncard = 4 :=
    ncard_four_cycle_edges h12 h13 h14 h23 h24 h34
  have hmissing : a ∉ X ∨ b ∉ X ∨ c ∉ X ∨ d ∉ X := by
    by_contra h
    push Not at h
    obtain ⟨ha, hb, hc, hd⟩ := h
    have hsubC : ({a, b, c, d} : Set (Sym2 (Fin n))) ⊆ X := by
      intro e he
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
      · exact hd
    have hle := Set.ncard_le_ncard hsubC (Set.toFinite X)
    rw [hcycleCard] at hle
    omega
  rcases hmissing with ha | hb | hc | hd
  · have hb' : b ∈ X := hw2.resolve_right ha
    have hd' : d ∈ X := hw1.resolve_left ha
    exact majorAttachmentOutcome_of_missing_cycle_edge G hG m J n H K φ Y hYanti hYmajor hmin y₁ y₂
        Q hQ hQY hy
      hJiso hsub4 hsub.2 w₁ w₂ w₃ w₄ hnd hbv hc₁ hc₂ hc₃ hc₄ hXC ha hb' hd'
  · have ha' : a ∈ X := hw2.resolve_left hb
    have hc' : c ∈ X := hw3.resolve_right hb
    exact majorAttachmentOutcome_of_missing_cycle_edge G hG m J n H K φ Y hYanti hYmajor hmin y₁ y₂
        Q hQ hQY hy
      hJiso hsub4 hsub.2 w₂ w₃ w₄ w₁ hnd2 (hbv.trans hv2) hc₂ hc₃ hc₄ hc₁
      (hs2.symm ▸ hXC) hb hc' ha'
  · have hb' : b ∈ X := hw3.resolve_left hc
    have hd' : d ∈ X := hw4.resolve_right hc
    exact majorAttachmentOutcome_of_missing_cycle_edge G hG m J n H K φ Y hYanti hYmajor hmin y₁ y₂
        Q hQ hQY hy
      hJiso hsub4 hsub.2 w₃ w₄ w₁ w₂ hnd3 ((hbv.trans hv2).trans hv3) hc₃ hc₄ hc₁ hc₂
      ((hs3.trans hs2).symm ▸ hXC) hc hd' hb'
  · have hc' : c ∈ X := hw4.resolve_left hd
    have ha' : a ∈ X := hw1.resolve_right hd
    exact majorAttachmentOutcome_of_missing_cycle_edge G hG m J n H K φ Y hYanti hYmajor hmin y₁ y₂
        Q hQ hQY hy
      hJiso hsub4 hsub.2 w₄ w₁ w₂ w₃ hnd4 (((hbv.trans hv2).trans hv3).trans hv4)
      hc₄ hc₁ hc₂ hc₃ (((hs4.trans hs3).trans hs2).symm ▸ hXC) hd ha' hc'

end PaperLib.PerfectGraph
