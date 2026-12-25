/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.PathCopies
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.CrossingPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.StripReplacement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Strips
import Mathlib.Tactic.TypeStar

/-!
# Adding a path that copies one rung end

Let `(S, T)` be a striation of a Berge graph, and let `F` lie off it with no neighbours in strips
other than `Sᵢ`. Let `P` be a rung of `Sᵢ`, and let `c` be one of its ends. Suppose `F` is the
vertex set of a path `R` from `r` to `s` that copies `c` on the antistrips and attaches at `s` to
the rest of `P`. This file shows that `F` can be added to the striation. Reversing `Sᵢ` if needed,
we may let `c` be the first end of `P`. Adding `r` to the end set of `c` and the rest of `R` to the
middle set of `Sᵢ` gives a larger strip. Its new rungs run from `r` along `R` and then along part of
`P`.

## Main results

* `hasStriationOn_union_of_copied_end`: the enlarged striation

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V}

/-- The triple `S` with `r` added to its first end set and the other vertices of `R` added to its
middle set. -/
private def addPath (S : StripTriple V) (R : List V) (r : V) : StripTriple V :=
  ⟨insert r S.left, S.middle ∪ ({v | v ∈ R} \ {r}), S.right⟩

/-- Let `P` be a rung of the strip `(A, C, B)` from `a` to `b`, and let `R` be a path from `r` to
`s` off the strip that attaches to `P` minus `a` only at `s`. Then the triple with `r` added to `A`
and the rest of `R` added to `C` has a rung through all vertices of `R`. -/
private theorem covering_rung {S : StripTriple V} (hS : IsStrip G S) {P R : List V} {a b r s : V}
    (hP : IsSRung G S P) (hPend : IsPathFrom G P a b) (hR : IsPathFrom G R r s)
    (hout : ∀ v ∈ R, v ∉ S.vertices)
    (hattach : ∃ w ∈ P, w ≠ a ∧ G.Adj s w)
    (hanti : ∀ v ∈ R, v ≠ s → ∀ w ∈ P, w ≠ a → ¬ G.Adj v w) :
    ∃ Q : List V, IsSRung G (addPath S R r) Q ∧ ∀ v ∈ R, v ∈ Q := by
  have hab : a ≠ b := hS.ends_ne_of_isSRung hP hPend
  have hbB := (hP.ends_mem hPend).2
  have hPa := (hP.eq_ends hPend).1
  have hPtail : ∀ v, v ∈ P.tail ↔ v ∈ P ∧ v ≠ a := fun _ => hPend.mem_tail_iff
  have hsR := hR.ends_mem.2
  -- follow `P` from `s` to the first vertex in the last end set
  obtain ⟨t, ⟨-, htB⟩, Q, hQ, hQpos, hQmem, hQB⟩ :=
    ConnectedSet.exists_path_to_first_target (B := S.right)
      (IsPathList.connectedSet_setOf_mem
        (hPend.isPathList.tail (hPend.two_le_length_of_ends_ne hab)))
      (by obtain ⟨w, hw, hwa, hadj⟩ := hattach; exact ⟨w, (hPtail w).mpr ⟨hw, hwa⟩, hadj⟩)
      ⟨b, (hPtail b).mpr ⟨hPend.ends_mem.2, hab.symm⟩, hbB⟩
      fun h => hout s hsR (Or.inl (Or.inr h))
  have hQlen : 2 ≤ Q.length := by unfold pathLength at hQpos; omega
  have hQtail : ∀ v, v ∈ Q.tail ↔ v ∈ Q ∧ v ≠ s := fun _ => hQ.mem_tail_iff
  have hQP : ∀ v ∈ Q.tail, v ∈ P ∧ v ≠ a := fun v hv =>
    (hPtail v).mp (hQmem v ((hQtail v).mp hv).1 ((hQtail v).mp hv).2)
  have hcross : ∀ v ∈ R, ∀ w ∈ Q.tail, G.Adj v w ↔ v = s ∧ w = Q[1]'(by omega) := by
    intro v hv w hw
    constructor
    · intro hadj
      by_cases hvs : v = s
      · rw [hvs] at hadj
        exact ⟨hvs, hQ.eq_of_adj_head ((hQtail w).mp hw).1 hadj (List.getElem_mem _)
          (hQ.adj_second hQlen)⟩
      · exact absurd hadj (hanti v hv hvs w (hQP w hw).1 (hQP w hw).2)
    · rintro ⟨hvs, hwx⟩
      rw [hvs, hwx]
      exact hQ.adj_second hQlen
  have hglue := hR.append (hQ.tail hQlen)
    (fun v hv hvQ => hout v hv (hP.mem_vertices (hQP v hvQ).1)) hcross
  refine ⟨R ++ Q.tail, ⟨r, t, hglue, Or.inl rfl, htB, ?_, ?_, ?_⟩,
    fun v hv => List.mem_append_left _ hv⟩
  · rintro v hv (hvr | hvA)
    · exact hvr
    · rcases List.mem_append.mp hv with hvR | hvQ
      · exact absurd (Or.inl (Or.inl hvA)) (hout v hvR)
      · exact absurd (hPa v (hQP v hvQ).1 hvA) (hQP v hvQ).2
  · intro v hv hvB
    rcases List.mem_append.mp hv with hvR | hvQ
    · exact absurd (Or.inl (Or.inr hvB)) (hout v hvR)
    · exact (hQB v ((hQtail v).mp hvQ).1).mp hvB
  · intro v hv
    obtain ⟨hv, hvr, hvt⟩ := hglue.mem_interior_iff.mp hv
    rcases List.mem_append.mp hv with hvR | hvQ
    · exact Or.inr ⟨hvR, hvr⟩
    · refine Or.inl (hP.mem_middle_of_mem_interior v
        (hPend.mem_interior_iff.mpr ⟨(hQP v hvQ).1, (hQP v hvQ).2, fun hvb => ?_⟩))
      exact hvt ((hQB v ((hQtail v).mp hvQ).1).mp (by rw [hvb]; exact hbB))

/-- Let `P` be a rung of the strip `(A, C, B)` from `a` to `b`, and let `R` be a path from `r` to
`s` off the strip that attaches to `P` minus `a` only at `s`. Then adding `r` to `A` and the rest of
`R` to `C` gives a strip. -/
private theorem isStrip_addPath {S : StripTriple V} (hS : IsStrip G S) {P R : List V} {a b r s : V}
    (hP : IsSRung G S P) (hPend : IsPathFrom G P a b) (hR : IsPathFrom G R r s)
    (hout : ∀ v ∈ R, v ∉ S.vertices) (hattach : ∃ w ∈ P, w ≠ a ∧ G.Adj s w)
    (hanti : ∀ v ∈ R, v ≠ s → ∀ w ∈ P, w ≠ a → ¬ G.Adj v w) : IsStrip G (addPath S R r) := by
  obtain ⟨Q, hQ, hRQ⟩ := covering_rung hS hP hPend hR hout hattach hanti
  have hr := hR.ends_mem.1
  have hrout := hout r hr
  simp only [StripTriple.vertices, Set.mem_union, not_or] at hout hrout
  refine ⟨Set.disjoint_insert_left.mpr ⟨hrout.1.2, hS.disjoint_left_right⟩,
    Set.disjoint_insert_left.mpr ⟨fun h => h.elim hrout.2 fun h => h.2 rfl,
      Set.disjoint_union_right.mpr ⟨hS.disjoint_left_middle, ?_⟩⟩,
    Set.disjoint_union_right.mpr ⟨hS.disjoint_right_middle, ?_⟩, ⟨r, Or.inl rfl⟩,
    hS.right_nonempty, fun {v} hv => ?_⟩
  · exact Set.disjoint_right.mpr fun v hv => (hout v hv.1).1.1
  · exact Set.disjoint_right.mpr fun v hv => (hout v hv.1).1.2
  by_cases hvold : v ∈ S.vertices
  · obtain ⟨p, hp, hvp⟩ := hS.exists_isSRung_mem hvold
    refine ⟨p, hp.of_subset (Set.subset_insert _ _) Set.subset_union_left subset_rfl
      (fun w hw h => h.resolve_left fun h => ?_) (fun _ _ => id), hvp⟩
    simp_all [StripTriple.vertices]
  · refine ⟨Q, hQ, hRQ v ?_⟩
    rcases hv with ((rfl | hv) | hv) | (hv | hv)
    exacts [hr, (hvold (S.left_subset hv)).elim, (hvold (S.right_subset hv)).elim,
      (hvold (S.middle_subset hv)).elim, hv.1]

/-- Let `G` be Berge with a striation `(S, T)`, and let `F` lie off it with no neighbours in strips
other than `Sᵢ`. Let `P` be a rung of `Sᵢ` with end `c`. If a path with vertex set `F` copies the
end `c` of `P` on the antistrips, then `G` has a striation on the vertex set of `(S, T)` together
with `F`. -/
theorem hasStriationOn_union_of_copied_end {m n : ℕ} {S : Fin m → StripTriple V}
    {T : Fin n → StripTriple V} {F : Set V} {i : Fin m} (hG : IsBerge G)
    (hL : IsStriation G S T) (hF : F ⊆ (striationVertices S T)ᶜ)
    (hanti : ∀ k, k ≠ i → G.IsAntiCompleteBetween F (S k).vertices)
    {P R : List V} {c d r s : V} (hP : IsSRung G (S i) P)
    (hcd : IsPathFrom G P c d ∨ IsPathFrom G P d c)
    (hR : IsPathCopyingEnd G F P c (⋃ j, (T j).vertices) R r s) :
    HasStriationOn G (striationVertices S T ∪ F) := by
  -- reverse the strip and the rung if `c` is the last end
  obtain ⟨S₀, P₀, hS₀, hstrip, hvert, hmem, hP₀, hcd⟩ : ∃ (S₀ : StripTriple V) (P₀ : List V),
      (S₀ = S i ∨ S₀ = (S i).reverse) ∧ IsStrip G S₀ ∧ S₀.vertices = (S i).vertices ∧
        (∀ v, v ∈ P₀ ↔ v ∈ P) ∧ IsSRung G S₀ P₀ ∧ IsPathFrom G P₀ c d := by
    rcases hcd with hcd | hcd
    · exact ⟨S i, P, Or.inl rfl, hL.isStrip i, rfl, fun _ => Iff.rfl, hP, hcd⟩
    · exact ⟨(S i).reverse, P.reverse, Or.inr rfl, (hL.isStrip i).reverse,
        (S i).vertices_reverse, fun _ => List.mem_reverse, hP.reverse, hcd.reverse⟩
  have hRF : ∀ v, v ∈ R ↔ v ∈ F := Set.ext_iff.mp hR.vertices_eq
  have hout : ∀ v ∈ R, v ∉ S₀.vertices := fun v hv hvS =>
    hF ((hRF v).mp hv) (strip_subset_striationVertices S T i (hvert.subset hvS))
  refine hasStriationOn_union_of_larger_strip hG hL hF hanti hS₀
    (isStrip_addPath hstrip hP₀ hcd hR.isPathFrom hout
      (hR.exists_adj.imp fun v hv => ⟨(hmem v).mpr hv.1, hv.2⟩)
      fun f hf hfs v hv => hR.not_adj_path f ((hRF f).mp hf) hfs v ((hmem v).mp hv))
    (Set.ext fun v => ⟨?_, ?_⟩) ?_ (fun v hv => ⟨v, hv, fun _ _ => Iff.rfl⟩)
    fun v hv => hv.imp_right fun hv => hR.not_adj v ((hRF v).mp hv.1) hv.2
  · rintro (((rfl | hv) | hv) | (hv | hv))
    exacts [Or.inr hR.ends_mem.1, Or.inl (S₀.left_subset hv), Or.inl (S₀.right_subset hv),
      Or.inl (S₀.middle_subset hv), Or.inr ((hRF v).mp hv.1)]
  · rintro (((hv | hv) | hv) | hv)
    · exact Or.inl (Or.inl (Or.inr hv))
    · exact Or.inl (Or.inr hv)
    · exact Or.inr (Or.inl hv)
    · by_cases hvr : v = r
      · exact Or.inl (Or.inl (Or.inl hvr))
      · exact Or.inr (Or.inr ⟨(hRF v).mpr hv, hvr⟩)
  · rintro v (rfl | hv)
    exacts [⟨c, (hP₀.ends_mem hcd).1, hR.adj_iff⟩, ⟨v, hv, fun _ _ => Iff.rfl⟩]

end PaperLib.PerfectGraph
