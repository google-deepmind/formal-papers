/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.AllRungEndsAttach
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.NoMajorVertex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.RungEndAttachments
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Attachments that avoid one path

Assume there is no nondegenerate appearance of `K₄`. If a connected set has nonlocal attachments to
a prism, none on the third path, then it has at least two vertices and its attachments are exactly
the four ends of the other two paths.

## Main results

* `attachments_eq_rung_ends_of_none_in_third`: the attachments are the four ends

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 10.4)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- A vertex adjacent to two distinct vertices of a triangle has at least two neighbors in it. -/
private theorem two_le_ncard_triangle_inter_neighborSet [Finite V] {G : SimpleGraph V}
    {t : Fin 3 → V} {v : V} (hne : t 0 ≠ t 1) (h0 : G.Adj (t 0) v) (h1 : G.Adj (t 1) v) :
    2 ≤ (({t 0, t 1, t 2} : Set V) ∩ G.neighborSet v).ncard := by
  have hsub : ({t 0, t 1} : Set V) ⊆ ({t 0, t 1, t 2} : Set V) ∩ G.neighborSet v := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨by simp, h0.symm⟩
    · exact ⟨by simp, h1.symm⟩
  have h2 : ({t 0, t 1} : Set V).ncard = 2 := Set.ncard_pair hne
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

omit [DecidableEq V] [Fintype V] in
/-- Suppose there is no nondegenerate appearance of `K₄` in `G`. Let `F` be a connected set off a
prism, with no major vertex if the prism is even, whose attachments are not local and avoid the
third path. Then `F` has at least two vertices, and its attachments are exactly `a 0, b 0, a 1, b
1`. This is statement 10.4 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem attachments_eq_rung_ends_of_none_in_third [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (a b : Fin 3 → V) (R : Fin 3 → List V) (K F : Set V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hFK : F ⊆ Kᶜ) (hFconn : ConnectedSet G F)
    (hFmaj : IsEvenPrism G a b (R 0) (R 1) (R 2) → ∀ v ∈ F, ¬ MajorForPrism G a b v)
    (hFloc : ¬ LocalForPrism a b (R 0) (R 1) (R 2) (attachments G F K))
    (hR₃ : ∀ v ∈ attachments G F K, v ∉ R 2) :
    F.Nontrivial ∧ attachments G F K = ({a 0, b 0, a 1, b 1} : Set V) := by
  classical
  have := Fintype.ofFinite V
  have hnomaj : ∀ v ∈ F, ¬ MajorForPrism G a b v :=
    not_major_of_no_attachment_in_third G hG a b R K F hprism hK hFK hFmaj hR₃
  have hsubset :=
    attachments_rung_ends_of_none_in_third G hG hK4 a b R K F
      hprism hK hFK hFconn hnomaj hFloc hR₃
  have hsup :=
    rung_ends_subset_attachments G hG a b R K F hprism hK hFK hFconn
      hnomaj hFloc hR₃ hsubset.2.2
  have hatt : attachments G F K = ({a 0, b 0, a 1, b 1} : Set V) := by
    refine Set.Subset.antisymm ?_ hsup
    intro x hx
    rcases hsubset.2.2 x hx with rfl | rfl | rfl | rfl <;> simp
  refine ⟨?_, hatt⟩
  by_contra hnt
  rw [Set.not_nontrivial_iff] at hnt
  obtain ⟨htA, htB, -⟩ := id hprism
  obtain ⟨-, f0, hf0F, -⟩ : IsAttachment G F K (a 0) := hsup (by simp)
  -- Every attachment has its unique `F`-neighbor equal to `f0`.
  have getf : ∀ x : V, x ∈ attachments G F K → G.Adj x f0 := by
    intro x hx
    obtain ⟨-, g, hgF, hadj⟩ := hx
    rw [hnt hgF hf0F] at hadj
    exact hadj
  exact hnomaj f0 hf0F
    ⟨two_le_ncard_triangle_inter_neighborSet (htA 0 1 (by decide)).ne
        (getf (a 0) (hsup (by simp))) (getf (a 1) (hsup (by simp))),
     two_le_ncard_triangle_inter_neighborSet (htB 0 1 (by decide)).ne
        (getf (b 0) (hsup (by simp))) (getf (b 1) (hsup (by simp)))⟩

end PaperLib.PerfectGraph
