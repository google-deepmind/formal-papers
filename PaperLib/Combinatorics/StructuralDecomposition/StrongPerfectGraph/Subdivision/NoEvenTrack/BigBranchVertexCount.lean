/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.NoEvenTrackOutcomes
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Sets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Branches
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.EndColours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackParity
import Mathlib.Tactic.TypeStar

/-!
# Counting branch-vertices with two edges in `X`

This file derives the count of branch-vertices meeting more than one edge of `X` from the six
outcomes of the theorem on edge sets with no even track. If `X` lies at one branch-vertex, inside
one branch, or at one or both ends of a branch, then at most two branch-vertices meet more than one
edge of `X`. Exactly two do only when `X` sits at both ends of an odd branch.

## Main results

* `noEvenTrackFinalOutcome_of_noEvenTrackOutcome`: the count of branch-vertices from the six
  outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} {H : SimpleGraph W} {X : Set (Sym2 W)}

/-- If every edge of `X` contains `b`, then only `b` can meet two edges of `X`. -/
private theorem bigBranchVertices_subset_of_incident {b : W} (hX : X ⊆ H.incidenceSet b) :
    bigBranchVertices H X ⊆ {b} := by
  rintro c ⟨-, e, he, f, hf, hef⟩
  by_contra hcb
  exact hef (Sym2.eq_of_ne_mem hcb he.1.2 (hX he.2).2 hf.1.2 (hX hf.2).2)

/-- If every edge of `X` lies on one branch, then no branch-vertex meets two edges of `X`. -/
private theorem bigBranchVertices_eq_empty_of_branch {q : List W} (hq : IsBranch H q)
    (hX : X ⊆ trackEdges q) : bigBranchVertices H X = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro c ⟨hc, e, he, f, hf, hef⟩
  exact hq.notMem_branchVertices c (mem_interior_of_two_edges hq.isTrackList.nodup
    (hX he.2) (hX hf.2) hef he.1.2 hf.1.2) hc

/-- If every edge of `X` outside a branch contains the vertex `b` of the branch, then only `b` can
meet two edges of `X`. -/
private theorem bigBranchVertices_subset_of_branchEnd (hc3 : CyclicallyThreeConnected H)
    {q : List W} (hq : IsBranch H q) {b : W} (hb : b ∈ q)
    (hX : ∀ e ∈ X, e ∉ trackEdges q → b ∈ e) : bigBranchVertices H X ⊆ {b} := by
  rintro c ⟨hc, e, he, f, hf, hef⟩
  by_contra hcb
  by_cases hcq : c ∈ q
  · have hon : ∀ {g : Sym2 W}, g ∈ H.incidenceSet c → g ∈ X → g ∈ trackEdges q := by
      intro g hg hgX
      by_contra hgq
      obtain rfl := (Sym2.mem_and_mem_iff hcb).mp ⟨hg.2, hX g hgX hgq⟩
      exact hgq (hc3.mem_trackEdges_of_adj hq hcq hb hg.1)
    exact hq.notMem_branchVertices c (mem_interior_of_two_edges hq.isTrackList.nodup
      (hon he.1 he.2) (hon hf.1 hf.2) hef he.1.2 hf.1.2) hc
  · have hoff : ∀ {g : Sym2 W}, c ∈ g → g ∉ trackEdges q := fun hcg hg =>
      hcq (ends_mem_of_mem_trackEdges hg hcg)
    exact hef (Sym2.eq_of_ne_mem hcb he.1.2 (hX e he.2 (hoff he.1.2)) hf.1.2
      (hX f hf.2 (hoff hf.1.2)))

/-- Suppose every edge of `X` outside a branch contains an end of the branch. Then a branch-vertex
that meets two edges of `X` is an end of the branch or is joined to both ends by edges of `X`. -/
private theorem eq_or_eq_or_mem_of_mem_bigBranchVertices {q : List W} {b₁ b₂ : W}
    (hq : IsBranch H q) (hfrom : IsTrackFrom H q b₁ b₂)
    (hX : ∀ e ∈ X, e ∉ trackEdges q → b₁ ∈ e ∨ b₂ ∈ e) {c : W} (hc : c ∈ bigBranchVertices H X) :
    c = b₁ ∨ c = b₂ ∨ s(c, b₁) ∈ X \ trackEdges q ∧ s(c, b₂) ∈ X \ trackEdges q := by
  obtain ⟨hc, e, he, f, hf, hef⟩ := hc
  by_cases hcq : c ∈ q
  · exact (hfrom.eq_or_eq_of_notMem_interior hcq fun h =>
      hq.notMem_branchVertices c h hc).imp_right Or.inl
  refine or_iff_not_imp_left.mpr fun h₁ => or_iff_not_imp_left.mpr fun h₂ => ?_
  have hoff : ∀ {g : Sym2 W}, c ∈ g → g ∉ trackEdges q := fun hcg hg =>
    hcq (ends_mem_of_mem_trackEdges hg hcg)
  have hmem : ∀ {g : Sym2 W} {b : W}, c ≠ b → g ∈ X → c ∈ g → b ∈ g → s(c, b) ∈ X \ trackEdges q :=
    fun hcb hg hcg hbg => (Sym2.mem_and_mem_iff hcb).mp ⟨hcg, hbg⟩ ▸ ⟨hg, hoff hcg⟩
  rcases hX e he.2 (hoff he.1.2) with he' | he' <;> rcases hX f hf.2 (hoff hf.1.2) with hf' | hf'
  · exact absurd (Sym2.eq_of_ne_mem h₁ he.1.2 he' hf.1.2 hf') hef
  · exact ⟨hmem h₁ he.2 he.1.2 he', hmem h₂ hf.2 hf.1.2 hf'⟩
  · exact ⟨hmem h₁ hf.2 hf.1.2 hf', hmem h₂ he.2 he.1.2 he'⟩
  · exact absurd (Sym2.eq_of_ne_mem h₂ he.1.2 he' hf.1.2 hf') hef

/-- If one of the outcomes in `NoEvenTrackOutcome` holds, then `NoEvenTrackFinalOutcome` holds. -/
theorem noEvenTrackFinalOutcome_of_noEvenTrackOutcome (hbip : H.IsBipartite)
    (hc3 : CyclicallyThreeConnected H) (h : NoEvenTrackOutcome H X) :
    NoEvenTrackFinalOutcome H X := by
  have hsmall : ∀ b, bigBranchVertices H X ⊆ {b} → NoEvenTrackFinalOutcome H X := fun b hb => by
    have h1 := (Set.encard_le_encard hb).trans (Set.encard_singleton b).le
    exact Or.inr ⟨h1.trans (by norm_num), fun h2 => absurd (h2 ▸ h1) (by norm_num)⟩
  rcases h with h | ⟨b, -, hX⟩ | ⟨q, hq, hX⟩ | ⟨q, b₁, b₂, hq, hfrom, hEq⟩ |
    ⟨q, b₁, b₂, hq, hfrom, hodd, hEq⟩ | h
  · exact Or.inl (Or.inl h)
  · exact hsmall b (bigBranchVertices_subset_of_incident hX)
  · exact Or.inr (by simp [bigBranchVertices_eq_empty_of_branch hq hX])
  · exact hsmall b₁ (bigBranchVertices_subset_of_branchEnd hc3 hq
      (List.mem_of_head? hfrom.head?_eq) fun e he heq => (hEq.subset ⟨he, heq⟩).1.2)
  · obtain ⟨col⟩ := exists_boolColoring_of_isBipartite hbip
    have hsub : bigBranchVertices H X ⊆ {b₁, b₂} := fun c hc => by
      rcases eq_or_eq_or_mem_of_mem_bigBranchVertices hq hfrom (fun e he heq =>
        (hEq.subset ⟨he, heq⟩).1.imp And.right And.right) hc with h | h | ⟨h₁, h₂⟩
      · exact Or.inl h
      · exact Or.inr h
      · rw [hEq] at h₁ h₂
        have hadj : ∀ {b}, s(c, b) ∈ (H.incidenceSet b₁ ∪ H.incidenceSet b₂) \ trackEdges q →
          H.Adj c b := fun h => h.1.elim (fun h => h.1) fun h => h.1
        exact (false_of_ne (col.valid (hadj h₁)) (col.valid (hadj h₂)) fun h =>
          Nat.not_even_iff_odd.mpr hodd ((hfrom.even_pathLength_iff col).mpr h)).elim
    exact Or.inr ⟨(Set.encard_le_encard hsub).trans (encard_pair_le_two b₁ b₂),
      fun _ => ⟨q, b₁, b₂, hq, hfrom, hodd, hEq⟩⟩
  · exact Or.inl (Or.inr h)

end PaperLib.PerfectGraph
