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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.StripReplacement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.StriationComplement
import Mathlib.Tactic.TypeStar

/-!
# Adding a path to a strip

Let `R` be a path from `r` to `s ≠ r` with vertex set `F`, off a striation of a Berge graph, such
that `F` has no neighbours on the strips and the interior of `R` has no neighbours on the
antistrips. Suppose that on every antistrip `r` has the same neighbours as a vertex `a` of the first
end set of the strip `Sᵢ`, and `s` the same neighbours as a vertex `b` of its last end set. This
file shows that adding `r` to the first end set, the interior of `R` to the middle set, and `s` to
the last end set of `Sᵢ` gives a striation. Its vertex set is the old one together with `F`.

## Main results

* `exists_striation_on_union_of_copied_ends`: the enlarged striation

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V}

/-- Replacing the `i`-th strip by a strip containing it and covered by it together with `F`,
where `F` is inside the new strip, adds exactly `F` to the vertex set of the striation. -/
private theorem vertices_update {m n : ℕ} (S : Fin m → Set V × Set V × Set V)
    (T : Fin n → Set V × Set V × Set V) (i : Fin m) (U : Set V × Set V × Set V) {F : Set V}
    (hsub : stripVertices (S i) ⊆ stripVertices U)
    (hsupport : stripVertices U ⊆ stripVertices (S i) ∪ F)
    (hFU : F ⊆ stripVertices U) :
    striationVertices (Function.update S i U) T = striationVertices S T ∪ F := by
  classical
  refine Set.ext (fun v => ⟨?_, ?_⟩)
  · rintro (hv | hv)
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv
      by_cases hki : k = i
      · subst k
        rcases hsupport (by simpa using hk) with h | h
        · exact Or.inl (Or.inl (Set.mem_iUnion_of_mem i h))
        · exact Or.inr h
      · exact Or.inl (Or.inl (Set.mem_iUnion_of_mem k (by
          simpa [Function.update_of_ne hki] using hk)))
    · exact Or.inl (Or.inr hv)
  · rintro ((hv | hv) | hv)
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv
      by_cases hki : k = i
      · subst k
        exact Or.inl (Set.mem_iUnion_of_mem i (by simpa using hsub hk))
      · exact Or.inl (Set.mem_iUnion_of_mem k (by simpa [Function.update_of_ne hki] using hk))
    · exact Or.inr hv
    · exact Or.inl (Set.mem_iUnion_of_mem i (by simpa using hFU hv))

/-- Let `G` be Berge with a striation `(S, T)`, and let `F` lie off it with no neighbours on the
strips. Let `R` be a path from `r` to `s ≠ r` with vertex set `F`, let `a` lie in the first end set
of `Sᵢ`, and let `b` lie in its last end set. Suppose that on every antistrip `r` has the same
neighbours as `a` and `s` has the same neighbours as `b`, and the interior of `R` has no neighbours
on the antistrips. Then some striation has as its vertex set the vertex set of `(S, T)` together
with `F`. -/
theorem exists_striation_on_union_of_copied_ends {m n : ℕ} {S : Fin m → Set V × Set V × Set V}
    {T : Fin n → Set V × Set V × Set V} (hG : IsBerge G) (hL : IsStriation G S T) {F : Set V}
    (hF : F ⊆ (striationVertices S T)ᶜ) (i : Fin m)
    (hantiS : ∀ k, G.IsAntiCompleteBetween F (stripVertices (S k)))
    {R : List V} {r s a b : V} (hR : IsPathFrom G R r s) (hrs : r ≠ s)
    (hRset : {v : V | v ∈ R} = F) (ha : a ∈ (S i).1) (hb : b ∈ (S i).2.2)
    (hra : ∀ (j : Fin n) (w : V), w ∈ stripVertices (T j) → (G.Adj r w ↔ G.Adj a w))
    (hsb : ∀ (j : Fin n) (w : V), w ∈ stripVertices (T j) → (G.Adj s w ↔ G.Adj b w))
    (hantiT : ∀ j : Fin n,
      G.IsAntiCompleteBetween {v : V | v ∈ interior R} (stripVertices (T j))) :
    ∃ (m' n' : ℕ) (S' : Fin m' → Set V × Set V × Set V)
      (T' : Fin n' → Set V × Set V × Set V), IsStriation G S' T' ∧
      striationVertices S' T' = striationVertices S T ∪ F := by
  classical
  obtain ⟨hstrips, -, hdisjS, -, hdisjST, -, -, -, -, hantiS_L, -⟩ := id hL
  have hRF : ∀ v ∈ R, v ∈ F := fun v hv => hRset ▸ hv
  rcases hSi : S i with ⟨A, C, B⟩
  have haA : a ∈ A := by simpa only [hSi] using ha
  have hbB : b ∈ B := by simpa only [hSi] using hb
  have hS : IsStrip G (A, C, B) := by simpa only [hSi] using hstrips i
  have hout : ∀ v ∈ R, v ∉ A ∪ B ∪ C := by
    intro v hv hvS
    exact hF (hRF v hv)
      (stripVertices_S_subset S T i (by rw [hSi]; exact hvS))
  let U : Set V × Set V × Set V := (insert r A, C ∪ {v | v ∈ interior R}, insert s B)
  have hU : IsStrip G U := isStrip_insert_path_ends hS hR hrs hout
  have hsub : stripVertices (S i) ⊆ stripVertices U := by
    rw [hSi]
    rintro v ((hv | hv) | hv)
    · exact Or.inl (Or.inl (Or.inr hv))
    · exact Or.inl (Or.inr (Or.inr hv))
    · exact Or.inr (Or.inl hv)
  have hsupport : stripVertices U ⊆ stripVertices (S i) ∪ F := by
    rw [hSi]
    rintro v (((hv | hv) | (hv | hv)) | (hv | hv))
    · exact Or.inr (hv ▸ hRF r (List.mem_of_mem_head? hR.2.1))
    · exact Or.inl (Or.inl (Or.inl hv))
    · exact Or.inr (hv ▸ hRF s (List.mem_of_mem_getLast? hR.2.2))
    · exact Or.inl (Or.inl (Or.inr hv))
    · exact Or.inl (Or.inr hv)
    · exact Or.inr (hRF v (interior_subset hv))
  have hFU : F ⊆ stripVertices U := by
    intro v hv
    have hvR : v ∈ R := by rw [← hRset] at hv; exact hv
    by_cases hvr : v = r
    · exact Or.inl (Or.inl (Or.inl hvr))
    by_cases hvs : v = s
    · exact Or.inl (Or.inr (Or.inl hvs))
    · exact Or.inr (Or.inr
        ((mem_interior_iff_of_pathFrom hR).mpr ⟨hvR, hvr, hvs⟩))
  have hdS : ∀ k, k ≠ i → Disjoint (stripVertices U) (stripVertices (S k)) := by
    intro k hki
    refine Set.disjoint_left.mpr (fun v hv hk => ?_)
    rcases hsupport hv with hi | hf
    · exact Set.disjoint_left.mp (hdisjS i k hki.symm) hi hk
    · exact hF hf (stripVertices_S_subset S T k hk)
  have hdT : ∀ j, Disjoint (stripVertices U) (stripVertices (T j)) := by
    intro j
    refine Set.disjoint_left.mpr (fun v hv hj => ?_)
    rcases hsupport hv with hi | hf
    · exact Set.disjoint_left.mp (hdisjST i j) hi hj
    · exact hF hf (stripVertices_T_subset S T j hj)
  have haSk : ∀ k, k ≠ i → G.IsAntiCompleteBetween (stripVertices U) (stripVertices (S k)) := by
    intro k hki v hv w hw hadj
    rcases hsupport hv with hi | hf
    · rcases lt_or_gt_of_ne hki with hlt | hlt
      · exact hantiS_L k i hlt hw hi hadj.symm
      · exact hantiS_L i k hlt hi hw hadj
    · exact hantiS k hf hw hadj
  have hcopyA : ∀ j v, v ∈ U.1 →
      ∃ a' ∈ A, ∀ w ∈ stripVertices (T j), G.Adj v w ↔ G.Adj a' w := by
    rintro j v (rfl | hv)
    · exact ⟨a, haA, hra j⟩
    · exact ⟨v, hv, fun _ _ => Iff.rfl⟩
  have hcopyB : ∀ j v, v ∈ U.2.2 →
      ∃ b' ∈ B, ∀ w ∈ stripVertices (T j), G.Adj v w ↔ G.Adj b' w := by
    rintro j v (rfl | hv)
    · exact ⟨b, hbB, hsb j⟩
    · exact ⟨v, hv, fun _ _ => Iff.rfl⟩
  have hcopyC : ∀ j v, v ∈ U.2.1 → v ∈ C ∨ VertexAnticomplete G v (stripVertices (T j)) :=
    fun j v hv => hv.imp id (fun hv => hantiT j hv)
  refine ⟨m, n, Function.update S i U, T,
    isStriation_update_strip hG hL i U hU hdS hdT haSk ?_ ?_,
    vertices_update S T i U hsub hsupport hFU⟩
  · intro j hp
    rw [hSi] at hp
    exact parallelStripAntistrip_of_copied_ends hp (hcopyA j) (hcopyB j) (hcopyC j)
  · intro j hc
    rw [hSi] at hc
    exact coParallel_of_copied_ends hc (hcopyA j) (hcopyB j) (hcopyC j)

end PaperLib.PerfectGraph
