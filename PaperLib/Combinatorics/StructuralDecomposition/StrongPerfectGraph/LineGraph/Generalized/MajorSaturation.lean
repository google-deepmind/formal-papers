/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Overshadowed
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.MajorAttachmentTheorem
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.OvershadowedAppearance
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ChoiceFormsLineGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Dictionary.Incidence
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungChoices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.DegenerateK4.SixVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.K33
import Mathlib.Tactic.TypeStar

/-!
# Major vertices saturate a strip system

Let `(S, N)` be a `J`-strip system in a Berge graph `G` with no balanced skew partition and no
overshadowed appearance of `J`, where `J` is 3-connected. Suppose that a choice of rungs forms a
degenerate appearance of `J` only if `J` is `K₃,₃` and no `J`-enlargement appears in `Gᶜ`. Let `Y`
be an anticonnected set of major vertices. This file shows that the vertices complete to `Y`
saturate the strip system.

It is enough to show this for the line graph formed by any choice of rungs. If it fails there, then
the theorem on major vertices of an appearance gives an overshadowed appearance of `J` in `G`, or a
degenerate appearance. In the degenerate case `J` is `K₃,₃`, and the theorem gives a `J`-enlargement
that appears in `Gᶜ`, or an overshadowed appearance of `J` in `Gᶜ`. The latter leads to such an
enlargement or to a balanced skew partition. So the hypotheses exclude every case.

## Main results

* `saturatesStripSystem_of_anticonnected_major`: the saturation

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 8.6)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Let `G` be Berge with no balanced skew partition and no overshadowed appearance of a 3-connected
graph `J`, and let `(S, N)` be a `J`-strip system in `G`. Suppose that if some choice of rungs forms
a degenerate appearance of `J`, then `J` is `K₃,₃` and no `J`-enlargement appears in `Gᶜ`. If `Y` is
an anticonnected set of major vertices, then the vertices complete to `Y` saturate the strip
system. -/
theorem saturatesStripSystem_of_anticonnected_major {V U : Type*} [Finite V] [Finite U]
    {G : SimpleGraph V} (hG : IsBerge G) {J : SimpleGraph U} (hJ : J.IsVertexConnected 3)
    {S : U → U → Set V} {N : U → Set V} (hS : IsJStripSystem G J S N)
    (hnoSkew : ¬ AdmitsBalancedSkewPartition G) (hnoover : ¬ HasOvershadowedAppearance G J)
    (hdeg : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (R : U → U → List V), FormsLineGraph G J S N R H →
      DegenerateAppearance J H → Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧
        ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧ Appears Gᶜ J')
    {Y : Set V} (hY : AnticonnectedSet G Y) (hmajor : ∀ y ∈ Y, MajorForStripSystem G J S N y) :
    SaturatesStripSystem J S N {x | VertexComplete G x Y} := by
  -- it is enough to check every choice of rungs
  refine hS.saturatesStripSystem_iff_rungChoice.mpr fun R hR => ?_
  obtain ⟨n, H, hForms⟩ := exists_formsLineGraph_of_rungs G hG J hJ S N hS hR
  obtain ⟨φ⟩ := hForms.isAppearance.nonempty_iso
  rw [← saturatesLineGraph_iff_subsingleton hJ hS hForms φ]
  by_contra hnot
  have hsub := hForms.isAppearance.isBipartiteSubdivision
  have hdeg' := hdeg n H R hForms
  have hK₄ : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → ¬ DegenerateAppearance J H :=
    fun h₄ h => not_nonempty_iso_top_four_of_iso_k33 (hdeg' h).1 h₄
  have hmajor' := fun y hy => majorForLineGraph_of_majorForStripSystem hJ hS hForms φ (hmajor y hy)
  rcases majorAttachmentOutcome_of_not_saturates hG hJ hsub φ hY hmajor' hnot with
    ⟨-, h⟩ | ⟨-, h, hover⟩ | ⟨-, h, happ⟩ | ⟨h₄, hcard⟩ | ⟨h₄, h, -⟩
  · exact hnoover h
  · -- an overshadowed appearance in the complement gives an enlargement or a skew partition there
    rcases enlargement_or_balancedSkewPartition_of_overshadowed hG.compl hJ hover with
      ⟨m, L, hL, q, A, K, happ, -⟩ | hskew
    · exact (hdeg' h).2 ⟨m, L, hL, q, A, K, happ⟩
    · exact hnoSkew (admitsBalancedSkewPartition_compl.mp hskew)
  · exact (hdeg' h).2 happ
  · exact hK₄ h₄ (degenerateAppearance_of_six_vertices J H h₄ hsub
      ((Nat.card_fin n).trans hcard))
  · exact hK₄ h₄ h

end PaperLib.PerfectGraph
