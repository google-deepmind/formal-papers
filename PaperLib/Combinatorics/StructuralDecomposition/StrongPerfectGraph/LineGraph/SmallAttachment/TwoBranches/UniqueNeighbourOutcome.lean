/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.AttachmentOutcomes
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.SingleVertexCase
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoBranches.DistinctBranches
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar

/-!
# An end with one neighbour cannot give the outcome

Every vertex of `H` has degree at least two, and every branch-vertex has degree at least three. So
neither the clique at a vertex nor such a clique minus one vertex is a single vertex. This file uses
this to show that an end of the path with only one neighbour in the appearance cannot satisfy any
alternative of `PathAttachmentOutcome` with the current order of ends.

## Main results

* `not_outcome_of_unique_neighbor`: an end with one neighbour cannot give the outcome

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
variable {G : SimpleGraph V} {m n : ℕ} {J : SimpleGraph (Fin m)}
variable {H : SimpleGraph (Fin n)} {K : Set V}
variable {φ : H.lineGraph ≃g G.induce K} {N : Fin n → Set V}
variable {F : Set V} {P : List V} {p₁ p₂ : V}

/-- The appearance isomorphism preserves the size of every vertex star. -/
private theorem star_ncard (hN : ∀ c, N c =
    {x | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ H.incidenceSet c ∧ x = (↑(φ ⟨e, he⟩) : V)}) (c : Fin n) :
    (N c).ncard = (H.neighborSet c).ncard := by
  let f : ↥(H.incidenceSet c) → ↥(N c) := fun e =>
    ⟨(↑(φ ⟨e.val, e.property.1⟩) : V), by rw [hN]; exact ⟨e.val, e.property.1, e.property, rfl⟩⟩
  have hinj : Function.Injective f := by
    intro e d hed
    have hval : (↑(φ ⟨e.val, e.property.1⟩) : V) = (↑(φ ⟨d.val, d.property.1⟩) : V) :=
      congrArg (fun y : ↥(N c) => (y : V)) hed
    exact Subtype.ext (congrArg (fun d : H.edgeSet => d.val) (φ.injective (Subtype.ext hval)))
  have hsurj : Function.Surjective f := by
    intro y
    have hy := Eq.mp (congrArg (fun S : Set V => y.val ∈ S) (hN c)) y.property
    obtain ⟨e, he, hec, hye⟩ := hy
    exact ⟨⟨e, hec⟩, Subtype.ext hye.symm⟩
  have hcard := Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    incidenceSet_ncard] at hcard
  exact hcard.symm

/-- Subdividing a graph of minimum degree three leaves minimum degree at least two. -/
private theorem two_le_degree (hJ : IsKConnected J 3) (hsub : IsSubdivision J H) (c : Fin n) :
    2 ≤ (H.neighborSet c).ncard := by
  obtain ⟨ι, T, hι, ht, hl, _, hd, hnew, hcover, _⟩ := hsub
  have hdeg := three_le_degree_of_three_connected J hJ
  have hbv := range_subset_branchVertices hι ht hl hd hnew hdeg
  rcases hcover c with ⟨u, rfl⟩ | ⟨u, v, huv, hc⟩
  · have h3 : 3 ≤ (H.neighborSet (ι u)).ncard := mem_branchVertices_iff.mp (hbv ⟨u, rfl⟩)
    omega
  · obtain ⟨e, f, he, hf, hef, hce, hcf⟩ :=
      two_edges_at_interior (ht u v huv).1 hc
    have hmem : ∀ e ∈ trackEdges (T u v), e ∈ H.edgeSet := by
      rintro g ⟨i, hi, rfl⟩
      exact (ht u v huv).1.2.2 i hi
    have hsubpair : ({e, f} : Set (Sym2 (Fin n))) ⊆ H.incidenceSet c := by
      rintro g (rfl | rfl)
      · exact ⟨hmem _ he, hce⟩
      · exact ⟨hmem _ hf, hcf⟩
    have hle := Set.ncard_le_ncard hsubpair (Set.toFinite _)
    rwa [Set.ncard_pair hef, incidenceSet_ncard] at hle

/-- An end with just one neighbor cannot meet any alternative with its current name. -/
theorem not_outcome_of_unique_neighbor
    (h : IsNonlocalAttachmentPath G m J n H K φ N F P p₁ p₂)
    {r : V} (hunique : ∀ y ∈ K, G.Adj p₁ y → y = r) :
    ¬ PathAttachmentOutcome G n H K φ N P p₁ p₂ := by
  have hNK : ∀ c, N c ⊆ K := by
    intro c y hy
    rw [h.star_eq c] at hy
    obtain ⟨e, he, _, rfl⟩ := hy
    exact (φ ⟨e, he⟩).property
  have hfull : ∀ c, ¬ (∀ y ∈ N c, G.Adj p₁ y) := by
    intro c hc
    have hsub : N c ⊆ {r} := fun y hy => hunique y (hNK c hy) (hc y hy)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [star_ncard h.star_eq c, Set.ncard_singleton] at hle
    have htwo := two_le_degree h.isKConnected h.isSubdivision c
    omega
  have hmissing : ∀ c ∈ branchVertices H, ∀ s : V,
      ¬ (∀ y ∈ N c \ {s}, G.Adj p₁ y) := by
    intro c hc s hcomp
    have hsub : N c ⊆ {r, s} := by
      intro y hy
      by_cases hys : y = s
      · exact Or.inr hys
      · exact Or.inl (hunique y (hNK c hy) (hcomp y ⟨hy, hys⟩))
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hpair : ({r, s} : Set V).ncard ≤ 2 := by
      by_cases hrs : r = s
      · simp [hrs]
      · rw [Set.ncard_pair hrs]
    rw [star_ncard h.star_eq c] at hle
    rw [mem_branchVertices_iff] at hc
    omega
  rintro (⟨c₁, _, _, hcomp, _⟩ |
    ⟨b₁, _, _, _, r₁, _, hb₁, _, _, _, _, _, _, _, halt⟩)
  · exact hfull c₁ hcomp
  · rcases halt with ha | hb | hc | hd
    · exact hmissing b₁ hb₁ r₁ ha.1
    · exact hmissing b₁ hb₁ r₁ hb.1
    · exact IsNonlocalAttachmentPath.ends_ne h hc.1
    · exact hmissing b₁ hb₁ r₁ hd.2.1

end PaperLib.PerfectGraph
