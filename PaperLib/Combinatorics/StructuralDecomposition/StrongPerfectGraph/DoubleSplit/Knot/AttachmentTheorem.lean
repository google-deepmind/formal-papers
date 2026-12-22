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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Overshadowed
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.AttachmentCases
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.Model.Appearance
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.ShortAntipaths.Outcome
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.ShortPaths.AllMajor
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.ShortPaths.NonmajorVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.Dictionary.SetCorrespondence
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.OddLengths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.ShortAntipaths.AttachmentPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.NonlocalAttachmentPath
import Mathlib.Tactic.TypeStar

/-!
# The attachment theorem for knots

Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either. Let `(P₁, P₂, Q₁, Q₂)` be a knot with vertex set `K`, and
let `F` be a connected set outside `K` whose attachments are not local for the knot. This file
states that one of four outcomes holds. A vertex of `F` has neighbours that resolve the knot. Or a
path in `F` has one end copying an end of a path of the knot on the rest of the knot, and its other
end attaches to that path. Or an odd path in `F` has ends copying the two ends of a path of the
knot. Or a vertex of `F` copies an end of an antipath and misses another vertex of that antipath.
By the reduction to two cases, it is enough to treat a knot with antipaths of length one and a knot
with paths of length one. In the first case the knot carries a degenerate appearance of `K₄`, and
the result on paths with nonlocal attachments is applied to `F`. In the second case the knot carries
such an appearance in the complement. If some vertex `f` of `F` is not major there, the result is
applied in the complement to `{f}`. Otherwise every vertex of `F` is major.

## Main results

* `attachment_outcomes_of_nonlocal_knot`: the attachment theorem for knots

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 9.3)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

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
  obtain ⟨⟨hoddP₁, hoddP₂, -, -⟩, -⟩ :=
    odd_and_short_of_isKnot G hG P₁ P₂ Q₁ Q₂ hknot
  obtain ⟨n, H, phi, happ, hdeg, c₁, c₂, c₃, c₄, N, hdict⟩ :=
    knotAppearanceData_of_short_antipaths G hG P₁ P₂ Q₁ Q₂
      a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hP₁ hP₂ hQ₁ hQ₂ K hK hQ₁len hQ₂len
  have hdict' := hdict
  rcases hdict' with
    ⟨hN, hnd, hc₁c₂, hc₂c₃, hc₃c₄, hc₄c₁, hbv,
      hex₁, hey₂, hey₁, hex₂, hNc₁, hNc₂, hNc₃, hNc₄, hbranch₁, hbranch₂⟩
  have h58 : NonlocalPathOutcome G H K phi N F :=
    exists_attachment_path_of_short_antipaths G hG P₁ P₂ Q₁ Q₂
      a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hQ₁len hQ₂len K hK n H phi happ N hN
      c₁ c₂ c₃ c₄ hbv hNc₁ hNc₂ hNc₃ hNc₄ F hFsub hFconn hFattach hnomajor
  exact knotAttachmentOutcome_of_short_antipaths G hG P₁ P₂ Q₁ Q₂
    a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hP₁ hP₂ hQ₁ hQ₂ hQ₁len hQ₂len
    hoddP₁ hoddP₂ K hK hnoenl hnoover F H phi happ c₁ c₂ c₃ c₄ N hdict h58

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

/-- A singleton is connected in every graph. -/
private theorem connectedSet_singleton (G : SimpleGraph V) (f : V) :
    ConnectedSet G ({f} : Set V) := by
  intro a b
  exact Subtype.ext (a.property.trans b.property.symm) ▸ SimpleGraph.Reachable.refl a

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
    knotAppearanceData_of_short_antipaths Gᶜ hGc Q₁ Q₂ P₁.reverse P₂.reverse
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
      exact knotAttachmentOutcome_of_nonmajor_compl G hG P₁ P₂ Q₁ Q₂
        a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hP₁ hP₂ hQ₁ hQ₂ hP₁len hP₂len K hK hnoenl
        F f hfF hfK H phi happ c₁ c₂ c₃ c₄ N hdict h58
  · have hallmajor : ∀ f ∈ F, MajorForLineGraph Gᶜ H K phi f := by
      intro f hfF
      by_contra hnot
      exact hnonmajor ⟨f, hfF, hnot⟩
    exact knotAttachmentOutcome_of_all_major G hG P₁ P₂ Q₁ Q₂
      a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hP₁ hP₂ hQ₁ hQ₂ hP₁len hP₂len hQlong
      K hK hnoover hnoovercompl F hFsub hFconn hFattach H phi happ c₁ c₂ c₃ c₄ N hdict
          hallmajor

/-- Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either. Let `F` be a connected set outside the vertex set `K` of
a knot, whose attachments are not local for the knot. Then `KnotAttachmentOutcome` holds for `F`. -/
private theorem knotAttachmentOutcome_of_nonlocal [Finite V]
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
  refine knot_attachment_outcomes_of_cases G hG P₁ P₂ Q₁ Q₂
    a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hP₁ hP₂ hQ₁ hQ₂ K hK F hFsub ?_ ?_
  · intro hQ₁len hQ₂len hnomajor
    exact case_one_lane G hG P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂
      hknot hP₁ hP₂ hQ₁ hQ₂ hQ₁len hQ₂len K hK hnoenl hnoover F hFsub hFconn hFattach hnomajor
  · intro hP₁len hP₂len hQlong
    exact case_two_lane G hG P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂
      hknot hP₁ hP₂ hQ₁ hQ₂ hP₁len hP₂len hQlong K hK hnoenl hnoover hnoovercompl
      F hFsub hFconn hFattach

/-- Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either. Let `(P₁, P₂, Q₁, Q₂)` be a knot with vertex set `K`,
where `P₁` runs from `a₁` to `b₁`, `P₂` from `a₂` to `b₂`, `Q₁` from `x₁` to `y₁` and `Q₂` from `x₂`
to `y₂`. Let `F` be a connected set outside `K` whose attachments in `K` are not local for the knot.
Then one of four things holds. First, some vertex of `F` has neighbours in `K` that resolve the
knot. Second, up to symmetry, there is a path `R` in `F` from `r₁` to `r₂` such that `r₁` has the
same neighbours as `a₁` in `P₂ ∪ Q₁ ∪ Q₂` and the rest of `R` has none there, while `r₂` has a
neighbour in `P₁` other than `a₁` and the rest of `R` has none there. Third, up to symmetry, there
is an odd path `R` in `F` from `r₁` to `r₂` such that `r₁` and `r₂` have the same neighbours as `a₁`
and `b₁` in `P₂ ∪ Q₁ ∪ Q₂`, the interior of `R` has no neighbours there, and the only edges between
`R` and `P₁` are `r₁a₁` and `r₂b₁`. Fourth, up to symmetry, some vertex of `F` has the same
neighbours as `x₁` in `P₁ ∪ P₂ ∪ Q₂` and is not adjacent to some vertex of `Q₁` other than `x₁`.
This is statement 9.3 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem attachment_outcomes_of_nonlocal_knot [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (P₁ P₂ Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (hnoenl : ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ (Appears G J' ∨ Appears Gᶜ J'))
    (hnoover : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V)
      (φ : H.lineGraph ≃g G.induce K'),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance G H K' φ)
    (hnoovercompl : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V)
      (φ : H.lineGraph ≃g Gᶜ.induce K'),
      IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance Gᶜ H K' φ)
    (F : Set V) (hFsub : F ⊆ Kᶜ) (hFconn : ConnectedSet G F)
    (hFattach : ¬ LocalForKnot G P₁ P₂ Q₁ Q₂ (attachments G F K)) :
    (∃ f ∈ F, ResolvesKnot G P₁ P₂ Q₁ Q₂ (G.neighborSet f ∩ K)) ∨
    (∃ (a : V) (P P' : List V),
      ((a, P, P') = (a₁, P₁, P₂) ∨ (a, P, P') = (b₁, P₁, P₂) ∨
        (a, P, P') = (a₂, P₂, P₁) ∨ (a, P, P') = (b₂, P₂, P₁)) ∧
      ∃ (R : List V) (r₁ r₂ : V),
        IsPathFrom G R r₁ r₂ ∧ (∀ v ∈ R, v ∈ F) ∧
        (∀ w ∈ ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
          (G.Adj r₁ w ↔ G.Adj a w)) ∧
        G.IsAntiCompleteBetween ({v : V | v ∈ R} \ {r₁})
          ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂}) ∧
        (∃ w ∈ ({v : V | v ∈ P} \ {a} : Set V), G.Adj r₂ w) ∧
        G.IsAntiCompleteBetween ({v : V | v ∈ R} \ {r₂}) ({v : V | v ∈ P} \ {a})) ∨
    (∃ (a b : V) (P P' : List V),
      ((a, b, P, P') = (a₁, b₁, P₁, P₂) ∨ (a, b, P, P') = (b₁, a₁, P₁, P₂) ∨
        (a, b, P, P') = (a₂, b₂, P₂, P₁) ∨ (a, b, P, P') = (b₂, a₂, P₂, P₁)) ∧
      ∃ (R : List V) (r₁ r₂ : V),
        IsPathFrom G R r₁ r₂ ∧ (∀ v ∈ R, v ∈ F) ∧ Odd (pathLength R) ∧
        (∀ w ∈ ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
          (G.Adj r₁ w ↔ G.Adj a w)) ∧
        (∀ w ∈ ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
          (G.Adj r₂ w ↔ G.Adj b w)) ∧
        G.IsAntiCompleteBetween {v : V | v ∈ interior R}
          ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂}) ∧
        (∀ u ∈ R, ∀ w ∈ P, G.Adj u w → ((u = r₁ ∧ w = a) ∨ (u = r₂ ∧ w = b)))) ∨
    (∃ (x y : V) (Q' : List V),
      ((x, y, Q') = (x₁, y₁, Q₂) ∨ (x, y, Q') = (y₁, x₁, Q₂) ∨
        (x, y, Q') = (x₂, y₂, Q₁) ∨ (x, y, Q') = (y₂, x₂, Q₁)) ∧
      ∃ f ∈ F,
        (∀ w ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q'} : Set V),
          (G.Adj f w ↔ G.Adj x w)) ∧
        (∃ w, (w ∈ Q₁ ∨ w ∈ Q₂) ∧ w ∉ Q' ∧ w ≠ x ∧ ¬ G.Adj f w)) := by
  classical
  exact knotAttachmentOutcome_of_nonlocal G hG P₁ P₂ Q₁ Q₂
    a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hP₁ hP₂ hQ₁ hQ₂ K hK hnoenl hnoover
    hnoovercompl F hFsub hFconn hFattach

end PaperLib.PerfectGraph
