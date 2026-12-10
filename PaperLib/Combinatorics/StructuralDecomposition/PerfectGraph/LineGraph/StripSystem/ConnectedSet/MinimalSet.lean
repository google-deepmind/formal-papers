/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Defs
import Mathlib.Tactic.TypeStar

/-!
# A minimal connected set with nonlocal attachments

The proof of the attachment theorem for strip systems assumes, for a contradiction, that the
attachments of a connected set `F` are not local. It then replaces `F` by a smallest connected
subset whose attachments are not local. This file shows that such a subset exists, by taking one of
smallest size. Every connected subset of it whose attachments are not local is then equal to it.

## Main results

* `exists_minimal_subset_not_localForStripSystem`: the minimal subset

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `(S, N)` be a `J`-strip system, and let `F` be a connected set whose attachments are not
local. Then there is a nonempty connected subset `F₀` of `F` whose attachments are not local, such
that every connected subset of `F₀` whose attachments are not local equals `F₀`. -/
theorem exists_minimal_subset_not_localForStripSystem {V U : Type*} [Finite V] [Finite U]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V)
    (F : Set V) (hFconn : ConnectedSet G F)
    (hFnotlocal :
      ¬ LocalForStripSystem J S N (attachments G F (stripSystemVertices J S))) :
    ∃ F₀ : Set V, F₀ ⊆ F ∧ F₀.Nonempty ∧ ConnectedSet G F₀ ∧
      ¬ LocalForStripSystem J S N (attachments G F₀ (stripSystemVertices J S)) ∧
      ∀ F₁ : Set V, F₁ ⊆ F₀ → ConnectedSet G F₁ →
        ¬ LocalForStripSystem J S N (attachments G F₁ (stripSystemVertices J S)) →
        F₁ = F₀ := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  set 𝒮 : Set (Set V) :=
    {F' : Set V | F' ⊆ F ∧ ConnectedSet G F' ∧
      ¬ LocalForStripSystem J S N (attachments G F' (stripSystemVertices J S))} with h𝒮
  have hne : 𝒮.Nonempty := ⟨F, subset_rfl, hFconn, hFnotlocal⟩
  obtain ⟨F₀, hF₀, hmin⟩ := Set.exists_min_image 𝒮 Set.ncard (Set.toFinite _) hne
  refine ⟨F₀, hF₀.1, ?_, hF₀.2.1, hF₀.2.2, ?_⟩
  · rcases Set.eq_empty_or_nonempty F₀ with h | h
    · exfalso
      apply hF₀.2.2
      have hcard : 3 < Nat.card U := hJ.1
      have hU : Nonempty U := (Nat.card_pos_iff.mp (by omega)).1
      refine Or.inl ⟨Classical.arbitrary U, ?_⟩
      intro x hx
      simp only [h, attachments, IsAttachment, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        false_and, exists_false, and_false] at hx
    · exact h
  · intro F₁ h1 h2 h3
    exact Set.eq_of_subset_of_ncard_le h1 (hmin F₁ ⟨h1.trans hF₀.1, h2, h3⟩) (Set.toFinite _)

end PaperLib.PerfectGraph
