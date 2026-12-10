/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.TypeStar

/-!
# A minimal connected set with nonlocal attachments

This file shows that a connected set whose attachments are not local contains a minimal nonempty
connected subset with the same property.

## Main results

* `exists_minimal_nonlocal_connected_subset`: a minimal connected subset with nonlocal attachments

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- If `F` is connected and its attachments are not local, then `F` contains a nonempty connected
set `F₀` whose attachments are not local and which is minimal with this property. -/
theorem exists_minimal_nonlocal_connected_subset [Finite V]
    (G : SimpleGraph V) (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsSubdivision J H)
    (φ : H.lineGraph ≃g G.induce K)
    (F : Set V) (hFconn : ConnectedSet G F)
    (hnotlocal : ¬ LocalForLineGraph H
      {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
        (↑(φ ⟨e, he⟩) : V) ∈ attachments G F K}) :
    ∃ F₀ : Set V, F₀ ⊆ F ∧ F₀.Nonempty ∧ ConnectedSet G F₀ ∧
      ¬ LocalForLineGraph H
        {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
          (↑(φ ⟨e, he⟩) : V) ∈ attachments G F₀ K} ∧
      ∀ F₁ : Set V, F₁ ⊆ F₀ → ConnectedSet G F₁ →
        ¬ LocalForLineGraph H
          {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
            (↑(φ ⟨e, he⟩) : V) ∈ attachments G F₁ K} →
        F₁ = F₀ := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨ι, T, hι, htrack, hlen, hrev, hdisj, hnew, hcover, hedges⟩ := hsub
  have hdegree : ∀ u : Fin m, 3 ≤ (J.neighborSet u).ncard := fun u =>
    three_le_degree_of_three_connected J hJ u
  have hrange : Set.range ι ⊆ branchVertices H :=
    range_subset_branchVertices hι htrack hlen hdisj hnew hdegree
  set families : Set (Set V) :=
    {F' : Set V | F' ⊆ F ∧ ConnectedSet G F' ∧
      ¬ LocalForLineGraph H
        {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
          (↑(φ ⟨e, he⟩) : V) ∈ attachments G F' K}} with hfamilies
  have hnonempty : families.Nonempty := ⟨F, subset_rfl, hFconn, hnotlocal⟩
  obtain ⟨F₀, hF₀, hmin⟩ :=
    Set.exists_min_image families Set.ncard (Set.toFinite _) hnonempty
  refine ⟨F₀, hF₀.1, ?_, hF₀.2.1, hF₀.2.2, ?_⟩
  · rcases Set.eq_empty_or_nonempty F₀ with hempty | hne
    · exfalso
      apply hF₀.2.2
      have hcard : 3 < m := by simpa using hJ.1
      let u : Fin m := ⟨0, by omega⟩
      refine Or.inl ⟨ι u, hrange ⟨u, rfl⟩, ?_⟩
      · intro e he
        simp only [hempty, attachments, IsAttachment, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, false_and, exists_false, and_false] at he
    · exact hne
  · intro F₁ hsub hconn hbad
    exact Set.eq_of_subset_of_ncard_le hsub
      (hmin F₁ ⟨hsub.trans hF₀.1, hconn, hbad⟩) (Set.toFinite _)

end PaperLib.PerfectGraph
