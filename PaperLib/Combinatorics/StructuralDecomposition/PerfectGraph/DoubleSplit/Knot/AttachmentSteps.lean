/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.AttachmentOutcome
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Overshadowed
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.Model.Appearance
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.ShortAntipaths.Outcome
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.ShortPaths.AllMajor
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.ShortPaths.NonmajorVertex
import Mathlib.Tactic.TypeStar

/-!
# The main steps of the attachment theorem for knots

This file states the main steps of the proof of the attachment theorem for knots, one result for
each, so that the proof can be read step by step. Each is a direct use of a result proved elsewhere.
When the antipaths have length one, the knot carries a degenerate appearance of `K₄`, and the
outcome of the result on paths with nonlocal attachments gives one of the four outcomes. When the
paths have length one, the same holds for a vertex of `F` that is not major in the complement, and
also when every vertex of `F` is major in the complement.

## Main results

* `knotAppearanceData_of_knot`: the appearance carried by the knot
* `knotAttachmentOutcome_of_nonlocalPathOutcome`: short antipaths
* `knotAttachmentOutcome_of_nonmajor_vertex`: short paths, a vertex that is not major
* `knotAttachmentOutcome_of_major_vertices`: short paths, all vertices major

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge and let a knot have antipaths of length one, with vertex set `K`. Then
`KnotAppearanceData` holds: `K` carries a degenerate appearance of `K₄` matched to the knot. This
restates `knotAppearanceData_of_short_antipaths`. -/
theorem knotAppearanceData_of_knot [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (P₁ P₂ Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (hlen₁ : pathLength Q₁ = 1) (hlen₂ : pathLength Q₂ = 1) :
    KnotAppearanceData G P₁ P₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ K := by
  classical
  have := Fintype.ofFinite V
  exact knotAppearanceData_of_short_antipaths G hG P₁ P₂ Q₁ Q₂
    a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hP₁ hP₂ hQ₁ hQ₂ K hK hlen₁ hlen₂

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in `G`. Let a knot have antipaths of length one and paths of odd
length. If `NonlocalPathOutcome` holds for `F` and the appearance carried by the knot, then
`KnotAttachmentOutcome` holds for `F`. This restates `knotAttachmentOutcome_of_short_antipaths`. -/
theorem knotAttachmentOutcome_of_nonlocalPathOutcome [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (P₁ P₂ Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hQ₁len : pathLength Q₁ = 1) (hQ₂len : pathLength Q₂ = 1)
    (hoddP₁ : Odd (pathLength P₁)) (hoddP₂ : Odd (pathLength P₂))
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (hnoenl : ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ (Appears G J' ∨ Appears Gᶜ J'))
    (hnoover : ¬ ∃ (n' : ℕ) (H' : SimpleGraph (Fin n')) (K' : Set V)
      (psi : H'.lineGraph ≃g G.induce K'),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H' K' ∧ IsOvershadowedAppearance G H' K' psi)
    (F : Set V)
    {n : ℕ} (H : SimpleGraph (Fin n)) (phi : H.lineGraph ≃g G.induce K)
    (happ : IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K)
    (c₁ c₂ c₃ c₄ : Fin n) (N : Fin n → Set V)
    (hdict : KnotAppearanceDictionary G H K phi P₁ P₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂
      c₁ c₂ c₃ c₄ N)
    (h58 : NonlocalPathOutcome G H K phi N F) :
    KnotAttachmentOutcome G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ K F := by
  classical
  have := Fintype.ofFinite V
  exact knotAttachmentOutcome_of_short_antipaths G hG P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂
    hknot hP₁ hP₂ hQ₁ hQ₂ hQ₁len hQ₂len hoddP₁ hoddP₂ K hK hnoenl hnoover F
    H phi happ c₁ c₂ c₃ c₄ N hdict h58

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either. Let a knot have paths of length one, and let `f ∈ F` lie
outside its vertex set `K`, with neighbours that do not resolve the knot. If `NonlocalPathOutcome`
holds in the complement for `{f}`, then `KnotAttachmentOutcome` holds for `F`. This restates
`knotAttachmentOutcome_of_nonmajor_compl`. -/
theorem knotAttachmentOutcome_of_nonmajor_vertex [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (P₁ P₂ Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hP₁len : pathLength P₁ = 1) (hP₂len : pathLength P₂ = 1)
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (hnoenl : ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ (Appears G J' ∨ Appears Gᶜ J'))
    (F : Set V) (f : V) (hfF : f ∈ F) (hfK : f ∉ K)
    {n : ℕ} (H : SimpleGraph (Fin n)) (phi : H.lineGraph ≃g Gᶜ.induce K)
    (happ : IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K)
    (c₁ c₂ c₃ c₄ : Fin n) (N : Fin n → Set V)
    (hdict : KnotAppearanceDictionary Gᶜ H K phi Q₁ Q₂ x₁ y₁ x₂ y₂ b₁ a₁ b₂ a₂
      c₁ c₂ c₃ c₄ N)
    (h58 : NonlocalPathOutcome Gᶜ H K phi N ({f} : Set V)) :
    KnotAttachmentOutcome G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ K F := by
  classical
  have := Fintype.ofFinite V
  exact knotAttachmentOutcome_of_nonmajor_compl G hG P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂
    hknot hP₁ hP₂ hQ₁ hQ₂ hP₁len hP₂len K hK hnoenl F f hfF hfK
    H phi happ c₁ c₂ c₃ c₄ N hdict h58

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either. Let a knot have paths of length one and antipaths not
both of length one, and let `F` be a connected set outside its vertex set with nonlocal attachments.
If every vertex of `F` is major in the complement, then `KnotAttachmentOutcome` holds for `F`. This
restates `knotAttachmentOutcome_of_all_major`. -/
theorem knotAttachmentOutcome_of_major_vertices [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (P₁ P₂ Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hP₁len : pathLength P₁ = 1) (hP₂len : pathLength P₂ = 1)
    (hQlong : ¬ (pathLength Q₁ = 1 ∧ pathLength Q₂ = 1))
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (hnoover : ¬ ∃ (n' : ℕ) (H' : SimpleGraph (Fin n')) (K' : Set V)
      (psi : H'.lineGraph ≃g G.induce K'),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H' K' ∧ IsOvershadowedAppearance G H' K' psi)
    (hnoovercompl : ¬ ∃ (n' : ℕ) (H' : SimpleGraph (Fin n')) (K' : Set V)
      (psi : H'.lineGraph ≃g Gᶜ.induce K'),
      IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H' K' ∧ IsOvershadowedAppearance Gᶜ H' K' psi)
    (F : Set V) (hFsub : F ⊆ Kᶜ) (hFconn : ConnectedSet G F)
    (hFattach : ¬ LocalForKnot G P₁ P₂ Q₁ Q₂ (attachments G F K))
    {n : ℕ} (H : SimpleGraph (Fin n)) (phi : H.lineGraph ≃g Gᶜ.induce K)
    (happ : IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K)
    (c₁ c₂ c₃ c₄ : Fin n) (N : Fin n → Set V)
    (hdict : KnotAppearanceDictionary Gᶜ H K phi Q₁ Q₂ x₁ y₁ x₂ y₂ b₁ a₁ b₂ a₂
      c₁ c₂ c₃ c₄ N)
    (hallmajor : ∀ f ∈ F, MajorForLineGraph Gᶜ H K phi f) :
    KnotAttachmentOutcome G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ K F := by
  classical
  have := Fintype.ofFinite V
  exact knotAttachmentOutcome_of_all_major G hG P₁ P₂ Q₁ Q₂ a₁ b₁ a₂
      b₂ x₁ y₁ x₂ y₂ hknot hP₁ hP₂ hQ₁ hQ₂
    hP₁len hP₂len hQlong K hK hnoover hnoovercompl F hFsub hFconn hFattach
    H phi happ c₁ c₂ c₃ c₄ N hdict hallmajor

end PaperLib.PerfectGraph
