/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackParity
import Mathlib.Tactic.TypeStar

/-!
# A six-vertex subdivision of `K₄` is degenerate

A bipartite subdivision of `K₄` needs at least six vertices, since each triangle of `K₄` must have a
subdivided edge. With six vertices, two edges of `K₄` are subdivided once each, and they must be
disjoint so that every triangle becomes an even cycle. This file shows that such a subdivision is a
degenerate appearance.

## Main results

* `degenerateAppearance_of_six_vertices`: the degenerate case

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- If `J` is isomorphic to `K₄` and `H` is a bipartite subdivision of `J` with exactly six
vertices, then `(J, H)` is a degenerate appearance. A branch-vertex has three neighbours of the
other colour. So each colour class has three vertices, and a branch-vertex is adjacent to the whole
other class. If one class had three branch-vertices, then all vertices of the other class would also
be branch-vertices. So each class has two branch-vertices, and these form the four-cycle. -/
theorem degenerateAppearance_of_six_vertices {U W : Type*} (J : SimpleGraph U) (H : SimpleGraph W)
    (hJ : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4)))) (hH : IsBipartiteSubdivision J H)
    (hcard : Nat.card W = 6) : DegenerateAppearance J H := by
  have : Finite U := Finite.of_equiv _ hJ.some.symm.toEquiv
  have : Finite W := Nat.finite_of_card_ne_zero (hcard ▸ by decide)
  obtain ⟨⟨ι, T, hS⟩, hbip⟩ := hH
  obtain ⟨col⟩ := exists_boolColoring_of_isBipartite hbip
  have hB : (branchVertices H).ncard = 4 := by
    rw [branch_eq_range (hJ.some.symm.isVertexConnected_iff.mpr (by norm_num)) hS,
      Set.ncard_range_of_injective hS.inj, Nat.card_congr hJ.some.toEquiv, Nat.card_fin]
  -- the colour classes
  let C : Bool → Set W := fun b => {w | col w = b}
  have hcompl : ∀ b, C (!b) = (C b)ᶜ := fun b => Set.ext fun w => Bool.eq_not
  have hsum : ∀ b, (C b).ncard + (C (!b)).ncard = 6 := fun b => by
    rw [hcompl, Set.ncard_add_ncard_compl, hcard]
  have hnb : ∀ v, H.neighborSet v ⊆ C (!col v) := fun v w hw => Bool.eq_not.mpr (col.valid hw).symm
  -- a branch-vertex has three neighbours of the other colour
  have h3 : ∀ v ∈ branchVertices H, 3 ≤ (C (!col v)).ncard := fun v hv =>
    (mem_branchVertices_iff.mp hv).trans (Set.ncard_le_ncard (hnb v))
  -- both classes contain a branch-vertex, so both have three vertices
  have hboth : ∀ b, ∃ v ∈ branchVertices H, col v = b := by
    intro b
    by_contra! h
    have hsub : branchVertices H ⊆ C (!b) := fun v hv => Bool.eq_not.mpr (h v hv)
    obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero (hB ▸ by decide : (branchVertices H).ncard ≠ 0)
    have h₁ := h3 v hv
    rw [Bool.eq_not.mpr (h v hv), Bool.not_not] at h₁
    have h₂ := Set.ncard_le_ncard hsub
    have := hsum b
    omega
  have hC : ∀ b, (C b).ncard = 3 := by
    have h3' : ∀ b, 3 ≤ (C b).ncard := fun b => by
      obtain ⟨v, hv, hvb⟩ := hboth (!b)
      simpa [hvb] using h3 v hv
    intro b
    have := h3' b
    have := h3' (!b)
    have := hsum b
    omega
  -- a branch-vertex is adjacent to the whole other class
  have hfull : ∀ v ∈ branchVertices H, H.neighborSet v = C (!col v) := fun v hv =>
    Set.eq_of_subset_of_ncard_le (hnb v) (hC _ ▸ mem_branchVertices_iff.mp hv)
  have hadj : ∀ v ∈ branchVertices H, ∀ w, col w ≠ col v → H.Adj v w := fun v hv w hw =>
    (hfull v hv).superset (Bool.eq_not.mpr hw)
  -- a class of three branch-vertices would make all six vertices branch-vertices
  have htwo : ∀ b, (branchVertices H ∩ C b).ncard ≤ 2 := by
    intro b
    by_contra! h
    have hsub : C b ⊆ branchVertices H := Set.inter_eq_right.mp
      (Set.eq_of_subset_of_ncard_le Set.inter_subset_right (hC b ▸ h))
    have hne : ∀ {v w}, v ∈ C b → w ∈ C (!b) → col w ≠ col v := fun hv hw h =>
      Bool.not_ne_self b (hw.symm.trans (h.trans hv))
    have hsub' : C (!b) ⊆ branchVertices H := fun w hw => mem_branchVertices_iff.mpr <|
      hC b ▸ Set.ncard_le_ncard fun v hv => (hadj v (hsub hv) w (hne hv hw)).symm
    have hle := Set.ncard_le_ncard (Set.union_subset hsub hsub')
    rw [hcompl, Set.union_compl_self, Set.ncard_univ, hcard, hB] at hle
    omega
  -- so each class has two branch-vertices, and these form the four-cycle
  have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard (branchVertices H) (C true)
  rw [Set.sdiff_eq, ← hcompl, hB, Bool.not_true] at hsplit
  have h₁ := htwo true
  have h₂ := htwo false
  obtain ⟨a, c, hac, hs⟩ := Set.ncard_eq_two.mp (by omega : (branchVertices H ∩ C true).ncard = 2)
  obtain ⟨b, d, hbd, ht⟩ := Set.ncard_eq_two.mp (by omega : (branchVertices H ∩ C false).ncard = 2)
  have ha := hs.superset (Or.inl rfl)
  have hc := hs.superset (Or.inr rfl)
  have hb := ht.superset (Or.inl rfl)
  have hd := ht.superset (Or.inr rfl)
  have hdiff : ∀ {v w}, v ∈ C true → w ∈ C false → col v ≠ col w := fun hv hw => by
    rw [hv, hw]; decide
  refine Or.inl ⟨hJ, a, b, c, d, ?_, hadj a ha.1 b (hdiff ha.2 hb.2).symm,
    hadj b hb.1 c (hdiff hc.2 hb.2), hadj c hc.1 d (hdiff hc.2 hd.2).symm,
    hadj d hd.1 a (hdiff ha.2 hd.2), fun v hv => ?_⟩
  · have hne : ∀ {v w}, v ∈ C true → w ∈ C false → v ≠ w := fun hv hw =>
      ne_of_apply_ne col (hdiff hv hw)
    simp [hac, hbd, hne ha.2 hb.2, hne ha.2 hd.2, (hne hc.2 hb.2).symm, hne hc.2 hd.2]
  · cases hcol : col v with
    | true => rcases hs.subset ⟨hv, hcol⟩ with rfl | rfl <;> simp
    | false => rcases ht.subset ⟨hv, hcol⟩ with rfl | rfl <;> simp

end PaperLib.PerfectGraph
