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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.AttachmentCases
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.AttachmentSteps
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.Complement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.Dictionary.SetCorrespondence
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.OddLengths
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.ShortAntipaths.AttachmentPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.NonlocalAttachmentPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The proof of the attachment theorem for knots

This file proves the attachment theorem for knots in the form `KnotAttachmentOutcome`. By the
reduction to two cases, it is enough to treat a knot with antipaths of length one and a knot with
paths of length one. In the first case the knot carries a degenerate appearance of `K₄`, and the
result on paths with nonlocal attachments is applied to `F`. In the second case the knot carries
such an appearance in the complement. If some vertex `f` of `F` is not major there, the result is
applied in the complement to `{f}`. Otherwise every vertex of `F` is major.

## Main results

* `knotAttachmentOutcome_of_nonlocal`: the attachment theorem for knots

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- The attachment theorem for knots in the case where both antipaths have length one and no
vertex of `F` saturates all four corner triangles. -/
private theorem case_one_lane [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (P₁ P₂ Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hQ₁len : pathLength Q₁ = 1) (hQ₂len : pathLength Q₂ = 1)
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (hnoenl : ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ (Appears G J' ∨ Appears Gᶜ J'))
    (hnoover : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V)
      (phi : H.lineGraph ≃g G.induce K'),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance G H K' phi)
    (F : Set V) (hFsub : F ⊆ Kᶜ) (hFconn : ConnectedSet G F)
    (hFattach : ¬ LocalForKnot G P₁ P₂ Q₁ Q₂ (attachments G F K))
    (hnomajor : ∀ f ∈ F, ¬ ((({x₁, x₂, a₁} : Set V) \ G.neighborSet f).Subsingleton ∧
      (({x₁, y₂, a₂} : Set V) \ G.neighborSet f).Subsingleton ∧
      (({y₁, y₂, b₁} : Set V) \ G.neighborSet f).Subsingleton ∧
      (({y₁, x₂, b₂} : Set V) \ G.neighborSet f).Subsingleton)) :
    KnotAttachmentOutcome G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ K F := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨⟨hoddP₁, hoddP₂, -, -⟩, -⟩ :=
    odd_and_short_of_isKnot G hG P₁ P₂ Q₁ Q₂ hknot
  obtain ⟨n, H, phi, happ, hdeg, c₁, c₂, c₃, c₄, N, hdict⟩ :=
    knotAppearanceData_of_knot G hG P₁ P₂ Q₁ Q₂
      a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hP₁ hP₂ hQ₁ hQ₂ K hK hQ₁len hQ₂len
  have hdict' := hdict
  rcases hdict' with
    ⟨hN, hnd, hc₁c₂, hc₂c₃, hc₃c₄, hc₄c₁, hbv,
      hex₁, hey₂, hey₁, hex₂, hNc₁, hNc₂, hNc₃, hNc₄, hbranch₁, hbranch₂⟩
  have h58 : NonlocalPathOutcome G H K phi N F :=
    exists_attachment_path_of_short_antipaths G hG P₁ P₂ Q₁ Q₂
      a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hQ₁len hQ₂len K hK n H phi happ N hN
      c₁ c₂ c₃ c₄ hbv hNc₁ hNc₂ hNc₃ hNc₄ F hFsub hFconn hFattach hnomajor
  exact knotAttachmentOutcome_of_nonlocalPathOutcome G hG P₁ P₂ Q₁ Q₂
    a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hP₁ hP₂ hQ₁ hQ₂ hQ₁len hQ₂len
    hoddP₁ hoddP₂ K hK hnoenl hnoover F H phi happ c₁ c₂ c₃ c₄ N hdict h58

omit [Fintype V] [DecidableEq V] in
/-- The attachments of the singleton `{f}` in the complement are the vertices of `K` missed
by the `G`-neighbour set of `f`. -/
private theorem attachments_compl_singleton (G : SimpleGraph V) (K : Set V) (f : V) (hfK : f ∉ K) :
    attachments Gᶜ ({f} : Set V) K = K \ (G.neighborSet f ∩ K) := by
  ext v
  constructor
  · rintro ⟨hvK, w, hw, hadj⟩
    have hwf : w = f := by simpa using hw
    subst w
    refine ⟨hvK, ?_⟩
    rintro ⟨hvN, -⟩
    exact hadj.2 hvN.symm
  · rintro ⟨hvK, hvnot⟩
    refine ⟨hvK, f, by simp, ?_⟩
    have hvf : v ≠ f := by
      intro hvf
      exact hfK (hvf ▸ hvK)
    refine (SimpleGraph.compl_adj G v f).mpr ⟨hvf, ?_⟩
    intro hadj
    exact hvnot ⟨hadj.symm, hvK⟩

omit [Fintype V] [DecidableEq V] in
/-- A singleton is connected in every graph. -/
private theorem connectedSet_singleton (G : SimpleGraph V) (f : V) :
    ConnectedSet G ({f} : Set V) := by
  intro a b
  exact Subtype.ext (a.2.trans b.2.symm) ▸ SimpleGraph.Reachable.refl a

omit [DecidableEq V] [Fintype V] in
/-- The attachment theorem for knots in the case where both paths have length one and the
antipaths do not both have length one. -/
private theorem case_two_lane [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (P₁ P₂ Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hP₁len : pathLength P₁ = 1) (hP₂len : pathLength P₂ = 1)
    (hQlong : ¬ (pathLength Q₁ = 1 ∧ pathLength Q₂ = 1))
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (hnoenl : ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ (Appears G J' ∨ Appears Gᶜ J'))
    (hnoover : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V)
      (phi : H.lineGraph ≃g G.induce K'),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance G H K' phi)
    (hnoovercompl : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V)
      (phi : H.lineGraph ≃g Gᶜ.induce K'),
      IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance Gᶜ H K' phi)
    (F : Set V) (hFsub : F ⊆ Kᶜ) (hFconn : ConnectedSet G F)
    (hFattach : ¬ LocalForKnot G P₁ P₂ Q₁ Q₂ (attachments G F K)) :
    KnotAttachmentOutcome G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ K F := by
  classical
  have := Fintype.ofFinite V
  have hGc : IsBerge Gᶜ := hG.compl
  have hknotc : IsKnot Gᶜ Q₁ Q₂ P₁.reverse P₂.reverse :=
    isKnot_compl hknot
  have hP₁c : IsPathFrom Gᶜ Q₁ x₁ y₁ := hQ₁
  have hP₂c : IsPathFrom Gᶜ Q₂ x₂ y₂ := hQ₂
  have hQ₁c : IsAntipathFrom Gᶜ P₁.reverse b₁ a₁ := by
    unfold IsAntipathFrom
    rw [compl_compl]
    exact isPathFrom_reverse hP₁
  have hQ₂c : IsAntipathFrom Gᶜ P₂.reverse b₂ a₂ := by
    unfold IsAntipathFrom
    rw [compl_compl]
    exact isPathFrom_reverse hP₂
  have hQ₁clen : pathLength P₁.reverse = 1 := by
    rw [pathLength_reverse]
    exact hP₁len
  have hQ₂clen : pathLength P₂.reverse = 1 := by
    rw [pathLength_reverse]
    exact hP₂len
  have hKc : KnotInduces Q₁ Q₂ P₁.reverse P₂.reverse K :=
    knotInduces_compl hK
  obtain ⟨n, H, phi, happ, hdeg, c₁, c₂, c₃, c₄, N, hdict⟩ :=
    knotAppearanceData_of_knot Gᶜ hGc Q₁ Q₂ P₁.reverse P₂.reverse
      x₁ y₁ x₂ y₂ b₁ a₁ b₂ a₂ hknotc hP₁c hP₂c hQ₁c hQ₂c K hKc hQ₁clen hQ₂clen
  have hdict' := hdict
  rcases hdict' with
    ⟨hN, hnd, hc₁c₂, hc₂c₃, hc₃c₄, hc₄c₁, hbv,
      heb₁, hea₂, hea₁, heb₂, hNc₁, hNc₂, hNc₃, hNc₄, hbranch₁, hbranch₂⟩
  by_cases hnonmajor : ∃ f ∈ F, ¬ MajorForLineGraph Gᶜ H K phi f
  · obtain ⟨f, hfF, hfnotmajor⟩ := hnonmajor
    by_cases hres : ResolvesKnot G P₁ P₂ Q₁ Q₂ (G.neighborSet f ∩ K)
    · exact Or.inl ⟨f, hfF, hres⟩
    · have hfK : f ∉ K := hFsub hfF
      have hatteq : attachments Gᶜ ({f} : Set V) K = K \ (G.neighborSet f ∩ K) :=
        attachments_compl_singleton G K f hfK
      have hnotlocalKnot :
          ¬ LocalForKnot Gᶜ Q₁ Q₂ P₁.reverse P₂.reverse (attachments Gᶜ ({f} : Set V) K) := by
        intro hlocal
        apply hres
        apply (resolvesKnot_iff_localForKnot_compl hknot
            hK).mpr
        rwa [hatteq] at hlocal
      have hnotlocalLine : ¬ LocalForLineGraph H
          {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
            (↑(phi ⟨e, he⟩) : V) ∈ attachments Gᶜ ({f} : Set V) K} := by
        intro hlocal
        apply hnotlocalKnot
        exact ((knot_local_iff_and_resolves_iff Gᶜ Q₁ Q₂ P₁.reverse
            P₂.reverse
          hknotc K hKc hQ₁clen hQ₂clen n H phi happ (attachments Gᶜ ({f} : Set V) K)
          (attachments_subset Gᶜ ({f} : Set V) K)).1).mpr hlocal
      have h58 : NonlocalPathOutcome Gᶜ H K phi N ({f} : Set V) := by
        refine exists_path_of_nonlocal_attachments Gᶜ hGc 4
          (⊤ : SimpleGraph (Fin 4)) k4_three_connected n H K happ.isBipartiteSubdivision phi N hN
          ({f} : Set V) ?_ (connectedSet_singleton Gᶜ f) hnotlocalLine ?_
        · intro z hz
          have hzf : z = f := by simpa using hz
          subst z
          exact hfK
        · intro z hz hmajor
          have hzf : z = f := by simpa using hz
          subst z
          exact hfnotmajor hmajor
      exact knotAttachmentOutcome_of_nonmajor_vertex G hG P₁ P₂ Q₁ Q₂
        a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hP₁ hP₂ hQ₁ hQ₂ hP₁len hP₂len K hK hnoenl
        F f hfF hfK H phi happ c₁ c₂ c₃ c₄ N hdict h58
  · have hallmajor : ∀ f ∈ F, MajorForLineGraph Gᶜ H K phi f := by
      intro f hfF
      by_contra hnot
      exact hnonmajor ⟨f, hfF, hnot⟩
    exact knotAttachmentOutcome_of_major_vertices G hG P₁ P₂ Q₁ Q₂
      a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hP₁ hP₂ hQ₁ hQ₂ hP₁len hP₂len hQlong
      K hK hnoover hnoovercompl F hFsub hFconn hFattach H phi happ c₁ c₂ c₃ c₄ N hdict
          hallmajor

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either. Let `F` be a connected set outside the vertex set `K` of
a knot, whose attachments are not local for the knot. Then `KnotAttachmentOutcome` holds for `F`. -/
theorem knotAttachmentOutcome_of_nonlocal [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (P₁ P₂ Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (hnoenl : ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ (Appears G J' ∨ Appears Gᶜ J'))
    (hnoover : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V)
      (phi : H.lineGraph ≃g G.induce K'),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance G H K' phi)
    (hnoovercompl : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V)
      (phi : H.lineGraph ≃g Gᶜ.induce K'),
      IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance Gᶜ H K' phi)
    (F : Set V) (hFsub : F ⊆ Kᶜ) (hFconn : ConnectedSet G F)
    (hFattach : ¬ LocalForKnot G P₁ P₂ Q₁ Q₂ (attachments G F K)) :
    KnotAttachmentOutcome G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ K F := by
  classical
  have := Fintype.ofFinite V
  refine knot_attachment_outcomes_of_cases G hG P₁ P₂ Q₁ Q₂
    a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hP₁ hP₂ hQ₁ hQ₂ K hK F hFsub ?_ ?_
  · intro hQ₁len hQ₂len hnomajor
    exact case_one_lane G hG P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂
      hknot hP₁ hP₂ hQ₁ hQ₂ hQ₁len hQ₂len K hK hnoenl hnoover F hFsub hFconn hFattach hnomajor
  · intro hP₁len hP₂len hQlong
    exact case_two_lane G hG P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂
      hknot hP₁ hP₂ hQ₁ hQ₂ hP₁len hP₂len hQlong K hK hnoenl hnoover hnoovercompl
      F hFsub hFconn hFattach

end PaperLib.PerfectGraph
